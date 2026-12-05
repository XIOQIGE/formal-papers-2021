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

public import Papers.arxiv_2109_01635.OrliczAlgorithm
public import Papers.arxiv_2109_01635.OrliczDefs
public import Papers.arxiv_2109_01635.OrliczNet
public import Papers.arxiv_2109_01635.OrliczSensitivities
public import Papers.arxiv_2109_01635.OrliczSubspace
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Coreset Framework and Bentley–Saxe Sliding-Window Reduction (`thm:coreset:framework`)

Formalizes scale-free Orlicz modular concentration (`weightedOrlicz_fixed_vec_rel_prob_le`),
arbitrary-accuracy `L₁` prefix coresets (`weightedOrliczProcess_l1_prefix_coreset_eps`),
reverse-chronological block sensitivity bounds (`sum_weightedOnlineL1Sensitivity_revSlice_le`),
the **Online Coreset** definition (`main.tex:559-561`), and the Bentley–Saxe binary merge-and-reduce
framework **Theorem `thm:coreset:framework`** (`main.tex:564-569`) of Braverman–Wei–Zhou
(`arXiv:2109.01635`).

## Main definitions

- `Papers.arxiv_2109_01635.OrliczFunction.smul`: positive scaling `t ↦ c * G t`.
- `Papers.arxiv_2109_01635.revRowSlice`: contiguous matrix slice in reverse chronological order.
- `Papers.arxiv_2109_01635.windowWeights`: indicator weights of the last `W` rows `[n - W, n)`.
- `Papers.arxiv_2109_01635.IsWeightedOnlineCoreset`: weighted online coreset generalization of
  `IsOnlineCoreset` (`main.tex:559-561`).
- `Papers.arxiv_2109_01635.SWBlock`, `swStateWindowWeights`, `swStateRowCount`, `swMergeReduce`:
  dyadic Bentley–Saxe sliding-window state and merge-and-reduce construction.

## Main results

- `Papers.arxiv_2109_01635.weightedOrlicz_fixed_vec_rel_prob_le`: scale-free fixed-vector modular
  concentration for repaired weighted Algorithm 1.
- `Papers.arxiv_2109_01635.sum_weightedOnlineL1Sensitivity_revSlice_le`: online `L₁` sensitivity
  sum bound on reverse-chronological `(1 ± 1/2)`-approximated blocks.
- `Papers.arxiv_2109_01635.thm_coreset_framework`: **Theorem `thm:coreset:framework`**
  (`main.tex:564-569`).
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Probability Finset
open scoped BigOperators ENNReal Matrix RealInnerProductSpace

/-! ### Positive scaling of Orlicz functions and scale-free modular concentration -/

/-- Positive scalar multiple `t ↦ c * G t` (`c > 0`) of an `OrliczFunction`. -/
@[expose]
def OrliczFunction.smul (c : ℝ) (hc : 0 < c) (G : OrliczFunction) : OrliczFunction where
  toFun t := c * G t
  strictMonoOn a ha b hb hab := mul_lt_mul_of_pos_left (G.strictMonoOn ha hb hab) hc
  convexOn := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := G.convexOn.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    exact (mul_le_mul_of_nonneg_left h hc.le).trans_eq
      (by change c * (a * G x + b * G y) = _; ring)
  map_zero := by simp
  even t := congrArg (c * ·) (G.even t)
  quadGrowth := by
    obtain ⟨C, hC, hq⟩ := G.quadGrowth
    refine ⟨C, hC, fun {x y} hx hxy ↦ ?_⟩
    have h1 : G y / G x ≤ C * (y / x) ^ 2 := hq hx hxy
    change (c * G y) / (c * G x) ≤ C * (y / x) ^ 2
    rwa [mul_div_mul_left _ _ hc.ne']

@[simp]
theorem OrliczFunction.smul_apply (c : ℝ) (hc : 0 < c) (G : OrliczFunction) (t : ℝ) :
    (G.smul c hc) t = c * G t :=
  rfl

/-- Scale-free fixed-vector modular concentration for repaired weighted Algorithm 1:
without assuming `∑ w₀ k * G |a_kᵀ x| = 1`, the relative modular error on prefix `m ≤ n` exceeds
`δ` (`δ ∈ (0, 1/2]`) with probability at most `2 * exp (-α * δ² / 3)`. -/
theorem weightedOrlicz_fixed_vec_rel_prob_le {n d m : ℕ} (hm : m ≤ n) (G : OrliczFunction)
    (A : Matrix (Fin n) (Fin d) ℝ) {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    {Δ Δ₁ Δ₂ α δ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ : (G Δ₂ * Δ₁) / (G Δ₁ * Δ₂) ≤ Δ)
    (hΔ_nn : 0 ≤ Δ) (hα : 1 ≤ α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (x : Fin d → ℝ)
    (hx_bdd : ∀ k : Fin n, k.val < m → (∑ c : Fin d, A k c * x c) ≠ 0 →
      Δ₁ ≤ |∑ c : Fin d, A k c * x c| ∧ |∑ c : Fin d, A k c * x c| ≤ Δ₂) :
    ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure
        {h : Fin n → Bool | ¬(|(∑ k : Fin m,
          (weightedOrliczWeights A w₀ Δ α h ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ -
            w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) *
            G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * x c|)| ≤
          δ * (∑ k : Fin m, w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ *
            G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * x c|))}).toReal ≤
      2 * Real.exp (-α * δ ^ 2 / 3) := by
  set s : ℝ := ∑ k : Fin m, w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ *
    G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * x c|
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw₀ _) (G.apply_nonneg _)
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hemp : {h : Fin n → Bool | ¬(|(∑ k : Fin m,
        (weightedOrliczWeights A w₀ Δ α h ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ -
          w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) *
          G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * x c|)| ≤ δ * s)} = ∅ := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      have hterm0 : ∀ k : Fin m,
          (weightedOrliczWeights A w₀ Δ α h ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ -
            w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) *
            G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * x c| = 0 := by
        intro k
        have hsingle : w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ *
            G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * x c| = 0 :=
          le_antisymm
            ((Finset.single_le_sum
                (f := fun j : Fin m ↦ w₀ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ *
                  G |∑ c : Fin d, A ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ c * x c|)
                (fun j _ ↦ mul_nonneg (hw₀ _) (G.apply_nonneg _))
                (Finset.mem_univ k)).trans_eq hs0.symm)
            (mul_nonneg (hw₀ _) (G.apply_nonneg _))
        rcases mul_eq_zero.mp hsingle with hw0 | hG0
        · have hwk0 := weightedOrliczWeightsPrefix_zero_of_w0_zero A w₀ Δ α n le_rfl h
            ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ hw0
          simp [weightedOrliczWeights_eq, hwk0, hw0]
        · simp [hG0]
      rw [Finset.sum_eq_zero fun k _ ↦ hterm0 k, abs_zero, ← hs0, mul_zero]
    rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  · let Gs : OrliczFunction := G.smul s⁻¹ (inv_pos.mpr hs_pos)
    have hunit : ∑ k : Fin m, w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ *
        Gs |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * x c| = 1 := by
      have h1 : ∑ k : Fin m, w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ *
          (s⁻¹ * G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * x c|) =
          s⁻¹ * s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      simpa [Gs, h1] using inv_mul_cancel₀ hs_pos.ne'
    have hΔ_s : (Gs Δ₂ * Δ₁) / (Gs Δ₁ * Δ₂) ≤ Δ := by
      have heq : (Gs Δ₂ * Δ₁) / (Gs Δ₁ * Δ₂) = (G Δ₂ * Δ₁) / (G Δ₁ * Δ₂) := by
        simp only [Gs, OrliczFunction.smul_apply]
        field_simp [hs_pos.ne']
      rwa [heq]
    have hfix := weightedOrlicz_fixed_vec_prob_le hm Gs A hw₀ hΔ_nn hα hδ0 hδ1 x hunit
      (fun t ht w_prev hw_prev hτ_lt hwt_pos hax ↦
        weightedOrliczTau_ge_of_slope Gs A w₀ hΔ₁ hΔ_s (lt_of_lt_of_le ht hm) hw_prev hτ_lt
          (fun k hk hne ↦ hx_bdd k (Nat.lt_of_le_of_lt hk ht) hne) hwt_pos hax)
    have hsub : {h : Fin n → Bool | ¬(|(∑ k : Fin m,
          (weightedOrliczWeights A w₀ Δ α h ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ -
            w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) *
            G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * x c|)| ≤ δ * s)} ⊆
        {h : Fin n → Bool | δ ≤ |(∑ k : Fin m,
          (weightedOrliczWeights A w₀ Δ α h ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ -
            w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) *
            Gs |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * x c|)|} := by
      intro h hh
      simp only [Set.mem_ofPred_eq, not_le] at hh ⊢
      have hpull : ∑ k : Fin m,
          (weightedOrliczWeights A w₀ Δ α h ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ -
            w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) *
            Gs |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * x c| =
          s⁻¹ * ∑ k : Fin m,
            (weightedOrliczWeights A w₀ Δ α h ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ -
              w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) *
              G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * x c| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by simp only [Gs, OrliczFunction.smul_apply]; ring
      rw [hpull, abs_mul, abs_of_pos (inv_pos.mpr hs_pos), le_inv_mul_iff₀ hs_pos]
      linarith
    exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure.mono hsub)).trans hfix

/-- `L₁` prefix coreset for arbitrary accuracy `η ∈ (0, 1/2]` (corollary of
`weightedOrliczProcess_online_coreset` at `G = OrliczFunction.abs`). -/
theorem weightedOrliczProcess_l1_prefix_coreset_eps {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    {Δ α η δ_fail : ℝ} (hΔ : 1 ≤ Δ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hδf : 0 < δ_fail) (hα1 : 1 ≤ α)
    (hα : 48 * ((d : ℝ) * Real.log (18 / η) + Real.log (2 * max 1 (n : ℝ) / δ_fail)) / η ^ 2 ≤ α) :
    ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure
        {h : Fin n → Bool | ¬∀ (m : Fin n) (x : Fin d → ℝ),
          (1 - η) * (∑ j ∈ Finset.univ.filter (· ≤ m), w₀ j * |∑ c : Fin d, A j c * x c|) ≤
            ∑ j ∈ Finset.univ.filter (· ≤ m),
              weightedOrliczWeights A w₀ Δ α h j * |∑ c : Fin d, A j c * x c| ∧
          ∑ j ∈ Finset.univ.filter (· ≤ m),
              weightedOrliczWeights A w₀ Δ α h j * |∑ c : Fin d, A j c * x c| ≤
            (1 + η) * (∑ j ∈ Finset.univ.filter (· ≤ m), w₀ j * |∑ c : Fin d, A j c * x c|)}).toReal
      ≤ δ_fail := by
  classical
  have hasp : ∀ m : Fin n, ∃ 𝒩 : Finset (Fin d → ℝ),
      (𝒩.card : ℝ) ≤ (18 / η) ^ d ∧
      IsOrliczEpsNet OrliczFunction.abs (prefixWeights (m.val + 1) w₀) A (η / 6) 𝒩 ∧
      HasNetAspectRatio OrliczFunction.abs A (m.val + 1) Δ 𝒩 := by
    intro m
    have hpu : ∀ i, 0 ≤ prefixWeights (m.val + 1) w₀ i := prefixWeights_nonneg (m.val + 1) hw₀
    obtain ⟨𝒩, hcard, hnet⟩ := exists_orlicz_epsNet OrliczFunction.abs hpu A
      (γ := η / 6) (by positivity) (by linarith)
    have hcard' : (𝒩.card : ℝ) ≤ (18 / η) ^ d := by
      simpa [show (3 : ℝ) / (η / 6) = 18 / η by ring] using hcard
    refine ⟨𝒩, hcard', hnet, ?_⟩
    let vals : Finset ℝ :=
      ((𝒩 ×ˢ (Finset.univ.filter fun j : Fin n ↦ j.val < m.val + 1)).image
        (fun p ↦ |∑ c : Fin d, A p.2 c * p.1 c|)).filter (0 < ·)
    by_cases hne : vals.Nonempty
    · refine ⟨vals.min' hne, vals.max' hne, (Finset.mem_filter.mp (Finset.min'_mem vals hne)).2,
        Finset.min'_le vals _ (Finset.max'_mem vals hne), ?_, ?_⟩
      · have hmin_pos : 0 < vals.min' hne := (Finset.mem_filter.mp (Finset.min'_mem vals hne)).2
        have hmax_pos : 0 < vals.max' hne := (Finset.mem_filter.mp (Finset.max'_mem vals hne)).2
        simp only [OrliczFunction.abs_apply, abs_of_pos hmin_pos, abs_of_pos hmax_pos]
        rw [mul_comm (vals.max' hne) (vals.min' hne),
          div_self (mul_pos hmin_pos hmax_pos).ne']
        exact hΔ
      · intro x hx j hj hnz
        have hmem : |∑ c : Fin d, A j c * x c| ∈ vals := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x, j), ?_, rfl⟩, abs_pos.mpr hnz⟩
          exact Finset.mem_product.mpr ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        exact ⟨Finset.min'_le vals _ hmem, Finset.le_max' vals _ hmem⟩
    · refine ⟨1, 1, zero_lt_one, le_rfl, ?_, ?_⟩
      · simp only [OrliczFunction.abs_apply, abs_one, mul_one, div_one]; exact hΔ
      · intro x hx j hj hnz
        exfalso
        refine hne ⟨|∑ c : Fin d, A j c * x c|, Finset.mem_filter.mpr ⟨?_, abs_pos.mpr hnz⟩⟩
        exact Finset.mem_image.mpr ⟨(x, j),
          Finset.mem_product.mpr ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩, rfl⟩
  have hco := weightedOrliczProcess_online_coreset OrliczFunction.abs A hw₀ (by linarith)
    hη0 hη1 hδf hα1 hα hasp
  have hsum_eq : ∀ (m : Fin n) (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) (x : Fin d → ℝ),
      weightedOrliczNorm OrliczFunction.abs (prefixWeights (m.val + 1) u) (A *ᵥ x) =
        ∑ j ∈ Finset.univ.filter (· ≤ m), u j * |∑ c : Fin d, A j c * x c| := by
    intro m u hu x
    have hpu : ∀ i, 0 ≤ prefixWeights (m.val + 1) u i := prefixWeights_nonneg (m.val + 1) hu
    rw [weightedOrliczNorm_abs hpu,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ≤ m)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬j ≤ m),
        prefixWeights (m.val + 1) u j * |(A *ᵥ x) j| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hnot : ¬j.val < m.val + 1 := by
          have := (Finset.mem_filter.mp hj).2
          rw [Fin.le_iff_val_le_val] at this; omega
        simp [prefixWeights_apply, hnot]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j.val < m.val + 1 := Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2
    simp [prefixWeights_apply, hlt, Matrix.mulVec, dotProduct]
  have hsub :
      {h : Fin n → Bool | ¬∀ (m : Fin n) (x : Fin d → ℝ),
        (1 - η) * (∑ j ∈ Finset.univ.filter (· ≤ m), w₀ j * |∑ c : Fin d, A j c * x c|) ≤
          ∑ j ∈ Finset.univ.filter (· ≤ m),
            weightedOrliczWeights A w₀ Δ α h j * |∑ c : Fin d, A j c * x c| ∧
        ∑ j ∈ Finset.univ.filter (· ≤ m),
            weightedOrliczWeights A w₀ Δ α h j * |∑ c : Fin d, A j c * x c| ≤
          (1 + η) * (∑ j ∈ Finset.univ.filter (· ≤ m), w₀ j * |∑ c : Fin d, A j c * x c|)} ⊆
      {h : Fin n → Bool | ¬∀ (m : Fin n) (x : Fin d → ℝ),
        |weightedOrliczNorm OrliczFunction.abs
            (prefixWeights (m.val + 1) (weightedOrliczWeights A w₀ Δ α h)) (A *ᵥ x) -
          weightedOrliczNorm OrliczFunction.abs (prefixWeights (m.val + 1) w₀) (A *ᵥ x)| ≤
          η * weightedOrliczNorm OrliczFunction.abs (prefixWeights (m.val + 1) w₀) (A *ᵥ x)} := by
    intro h hh hall
    apply hh
    intro m x
    have h1 := hall m x
    rw [hsum_eq m (weightedOrliczWeights A w₀ Δ α h)
        (weightedOrliczWeightsPrefix_nonneg A hw₀ Δ α n h) x,
      hsum_eq m w₀ hw₀ x, abs_le] at h1
    exact ⟨by linarith, by linarith⟩
  exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure.mono hsub)).trans hco

/-! ### Reversed matrix slices and weighted sensitivity bound on approximated blocks -/

/-- Reverse-chronological slice of `len` rows starting at `start` (`start + len ≤ n`):
row `k` of `revRowSlice A start len h` is row `start + len - 1 - k` of `A`. -/
@[expose]
def revRowSlice {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (start len : ℕ) (h : start + len ≤ n) :
    Matrix (Fin len) (Fin d) ℝ :=
  A.submatrix (fun k : Fin len ↦ ⟨start + len - 1 - k.val, by omega⟩) id

theorem revRowSlice_apply {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (start len : ℕ)
    (h : start + len ≤ n) (k : Fin len) (c : Fin d) :
    revRowSlice A start len h k c = A ⟨start + len - 1 - k.val, by omega⟩ c := rfl

/-- Indicator weight vector for the sliding window `[n - W, n)` of the last `W` rows. -/
@[expose]
def windowWeights (n W : ℕ) : Fin n → ℝ :=
  fun i ↦ if n - W ≤ i.val then 1 else 0

theorem windowWeights_apply (n W : ℕ) (i : Fin n) :
    windowWeights n W i = if n - W ≤ i.val then 1 else 0 := rfl

theorem windowWeights_nonneg (n W : ℕ) (i : Fin n) : 0 ≤ windowWeights n W i := by
  dsimp only [windowWeights]; split_ifs <;> norm_num

/-- Weighted online `L₁` sensitivity sum bound on any reversed slice `revRowSlice A s len h`
whose input weights `w_in` preserve all prefix `L₁` norms of the true reversed slice within
`[1/2, 3/2]`, when `A` has stream condition number `≤ κ` and integer entries of magnitude `≤ M`. -/
theorem sum_weightedOnlineL1Sensitivity_revSlice_le {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {κ M : ℝ} (hκ : HasStreamConditionNumberLE A κ) (hM : 0 ≤ M)
    (hint : ∀ i c, ∃ z : ℤ, A i c = (z : ℝ) ∧ |A i c| ≤ M)
    {s len : ℕ} (h : s + len ≤ n)
    {w_in : Fin len → ℝ} (hw_in : ∀ k, 0 ≤ w_in k)
    (hl1_lo : ∀ (i : Fin len) (x : Fin d → ℝ),
      (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (· ≤ i),
          |∑ c : Fin d, revRowSlice A s len h j c * x c|) ≤
        ∑ j ∈ Finset.univ.filter (· ≤ i),
          w_in j * |∑ c : Fin d, revRowSlice A s len h j c * x c|)
    (hl1_hi : ∀ x : Fin d → ℝ,
      ∑ j : Fin len, w_in j * |∑ c : Fin d, revRowSlice A s len h j c * x c| ≤
        (3 / 2 : ℝ) * ∑ j : Fin len, |∑ c : Fin d, revRowSlice A s len h j c * x c|) :
    ∑ i : Fin len, weightedOnlineL1Sensitivity w_in (revRowSlice A s len h) i ≤
      4 * (d : ℝ) * Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) := by
  have hκ1 : 1 ≤ κ := hκ.1
  have hσ_pos : 0 < 1 / (2 * κ) := by positivity
  have hR_nn : 0 ≤ (3 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ) * M) := by positivity
  have hratio_eq : ((3 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) / (1 / (2 * κ)) =
      3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M) := by
    field_simp [show κ ≠ 0 by linarith]
  rw [← hratio_eq]
  refine sum_weightedOnlineL1Sensitivity_le w_in hw_in (revRowSlice A s len h) hσ_pos hR_nn ?_ ?_
  · intro i x
    -- The prefix `j ≤ i` of `revRowSlice A s len h` is the contiguous slice
    -- `A[s + len - 1 - i .. s + len)` in reverse order.
    let lo : ℕ := s + len - 1 - i.val
    let hi : ℕ := s + len
    have hlo_le : lo ≤ hi := by omega
    have hhi_le : hi ≤ n := h
    let B : Matrix (Fin (hi - lo)) (Fin d) ℝ := rowSlice A hlo_le hhi_le
    let T := B.toEuclideanLin
    let xe : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    let xp_e : EuclideanSpace ℝ (Fin d) := (LinearMap.ker T)ᗮ.starProjection xe
    have hB_coord : ∀ (v : EuclideanSpace ℝ (Fin d)) (k : Fin (hi - lo)),
        (T v) k = ∑ c : Fin d, B k c * v c := fun v k ↦ by
      simp [T, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec,
        dotProduct, Pi.single_apply]
    have hT_eq : T xp_e = T xe := by
      have hdiff : xe - xp_e ∈ LinearMap.ker T := by
        have := Submodule.sub_starProjection_mem_orthogonal (K := (LinearMap.ker T)ᗮ) xe
        rwa [Submodule.orthogonal_orthogonal] at this
      have h0 : T (xe - xp_e) = 0 := LinearMap.mem_ker.mp hdiff
      rw [map_sub, sub_eq_zero] at h0; exact h0.symm
    refine ⟨fun c ↦ xp_e c, ?_, ?_⟩
    · intro j hj
      have hjle : j.val ≤ i.val := Fin.le_iff_val_le_val.mp hj
      let k : Fin (hi - lo) := ⟨i.val - j.val, by omega⟩
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (hi - lo)) ↦ v k) hT_eq
      rw [hB_coord xp_e k, hB_coord xe k] at hcoord
      have hrow_eq : ∀ c, B k c = revRowSlice A s len h j c := fun c ↦ by
        simp only [B, rowSlice_apply, revRowSlice_apply]
        congr 1; apply Fin.ext; dsimp only [k, lo, hi]; omega
      simp only [hrow_eq] at hcoord
      have hxe_eq : ∀ c, xe c = x c := fun _ ↦ rfl
      simp only [hxe_eq] at hcoord
      rw [hcoord]
    · refine le_trans ?_ (hl1_lo i (fun c ↦ xp_e c))
      by_cases hzero : ∀ k : Fin (hi - lo), ∀ c : Fin d, B k c = 0
      · have hT0 : T = 0 := by
          ext v k
          rw [LinearMap.zero_apply, PiLp.zero_apply, hB_coord v k]
          exact Finset.sum_eq_zero fun c _ ↦ by rw [hzero k c, zero_mul]
        have hker_top : LinearMap.ker T = ⊤ := LinearMap.ker_eq_top.mpr hT0
        have hxp0 : xp_e = 0 := by
          have hmem : xp_e ∈ (LinearMap.ker T)ᗮ :=
            Submodule.starProjection_apply_mem (LinearMap.ker T)ᗮ xe
          rw [hker_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
          exact hmem
        simp only [hxp0, PiLp.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero,
          Real.sqrt_zero, mul_zero]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      · push Not at hzero
        obtain ⟨k₀, c₀, hk₀_ne⟩ := hzero
        have hrow_ex : ∃ k : Fin (hi - lo), 1 ≤ Real.sqrt (∑ c : Fin d, (B k c) ^ 2) := by
          refine ⟨k₀, ?_⟩
          have hB_int : ∃ z : ℤ, B k₀ c₀ = (z : ℝ) := by
            obtain ⟨z, hz, _⟩ := hint ⟨lo + k₀.val, by omega⟩ c₀
            exact ⟨z, hz⟩
          obtain ⟨z, hz⟩ := hB_int
          have hz_ne : z ≠ 0 := fun h0 ↦ hk₀_ne (by rw [hz, h0, Int.cast_zero])
          have hge1 : (1 : ℝ) ≤ |B k₀ c₀| := by
            rw [hz, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz_ne
          have hsq1 : (1 : ℝ) ≤ ∑ c : Fin d, (B k₀ c) ^ 2 := by
            calc (1 : ℝ) ≤ (B k₀ c₀) ^ 2 := by nlinarith [sq_abs (B k₀ c₀)]
              _ ≤ ∑ c : Fin d, (B k₀ c) ^ 2 :=
                  Finset.single_le_sum (fun c _ ↦ sq_nonneg (B k₀ c)) (Finset.mem_univ c₀)
          exact Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt hsq1
        have hcondB := hκ.2 lo hi hlo_le hhi_le
        have hnorm_ge := norm_toEuclideanLin_ge_of_cond B hκ1 zero_lt_one hcondB hrow_ex
          (Submodule.starProjection_apply_mem (LinearMap.ker T)ᗮ xe)
        have hl2_le_l1 : ‖T xp_e‖ ≤ ∑ j ∈ Finset.univ.filter (· ≤ i),
            |∑ c : Fin d, revRowSlice A s len h j c * xp_e c| := by
          have hsq_le : ‖T xp_e‖ ^ 2 ≤
              (∑ j ∈ Finset.univ.filter (· ≤ i),
                |∑ c : Fin d, revRowSlice A s len h j c * xp_e c|) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hsum_eq : ∑ k : Fin (hi - lo), ‖(T xp_e) k‖ ^ 2 =
                ∑ j ∈ Finset.univ.filter (· ≤ i),
                  |∑ c : Fin d, revRowSlice A s len h j c * xp_e c| ^ 2 := by
              refine Finset.sum_bij (fun k _ ↦ ⟨i.val - k.val, by omega⟩) ?_ ?_ ?_ ?_
              · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Fin.le_iff_val_le_val]; omega
              · intro a _ b _ heq
                have hv := congrArg Fin.val heq
                dsimp only at hv; apply Fin.ext; omega
              · intro j hj
                have hjle : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
                exact ⟨⟨i.val - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
              · intro k _
                rw [Real.norm_eq_abs, hB_coord xp_e k]
                congr 1; congr 1
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                simp only [B, rowSlice_apply, revRowSlice_apply]
                congr 2; apply Fin.ext; dsimp only [lo, hi]; omega
            rw [hsum_eq]
            exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
          have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (· ≤ i),
              |∑ c : Fin d, revRowSlice A s len h j c * xp_e c| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          nlinarith [norm_nonneg (T xp_e)]
        have hnorm_xp : ‖xp_e‖ = Real.sqrt (∑ c : Fin d, (xp_e c) ^ 2) := by
          rw [EuclideanSpace.norm_eq]
          congr 1; refine Finset.sum_congr rfl fun c _ ↦ by simp
        rw [← hnorm_xp, show 1 / (2 * κ) * ‖xp_e‖ = (1 / 2) * ((1 / κ) * ‖xp_e‖) by ring]
        exact mul_le_mul_of_nonneg_left (hnorm_ge.trans hl2_le_l1) (by norm_num)
  · intro x
    refine (hl1_hi x).trans ?_
    have hrow_hi : ∀ j : Fin len,
        |∑ c : Fin d, revRowSlice A s len h j c * x c| ≤
          Real.sqrt (d : ℝ) * M * Real.sqrt (∑ c : Fin d, (x c) ^ 2) := by
      intro j
      have hcs := abs_real_inner_le_norm
        (WithLp.toLp 2 (fun c ↦ revRowSlice A s len h j c) : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 x)
      have hinner : ⟪(WithLp.toLp 2 (fun c ↦ revRowSlice A s len h j c) : EuclideanSpace ℝ (Fin d)),
          WithLp.toLp 2 x⟫ = ∑ c : Fin d, revRowSlice A s len h j c * x c := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hnA : ‖(WithLp.toLp 2 (fun c ↦ revRowSlice A s len h j c) :
          EuclideanSpace ℝ (Fin d))‖ ≤ Real.sqrt (d : ℝ) * M := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ c : Fin d, ‖revRowSlice A s len h j c‖ ^ 2 ≤ (d : ℝ) * M ^ 2 := by
          calc ∑ c : Fin d, ‖revRowSlice A s len h j c‖ ^ 2
              ≤ ∑ _c : Fin d, M ^ 2 := Finset.sum_le_sum fun c _ ↦ by
                obtain ⟨_, _, hle⟩ := hint ⟨s + len - 1 - j.val, by omega⟩ c
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) hle 2
            _ = (d : ℝ) * M ^ 2 := by simp [Finset.sum_const, Finset.card_univ]
        exact (Real.sqrt_le_sqrt hsum).trans_eq
          (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM])
      have hnx : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ =
          Real.sqrt (∑ c : Fin d, (x c) ^ 2) := by
        rw [EuclideanSpace.norm_eq]; congr 1
        exact Finset.sum_congr rfl fun c _ ↦ by simp
      rw [hinner, hnx] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hnA (Real.sqrt_nonneg _))
    have hsum_le : ∑ j : Fin len, |∑ c : Fin d, revRowSlice A s len h j c * x c| ≤
        (n : ℝ) * (Real.sqrt (d : ℝ) * M * Real.sqrt (∑ c : Fin d, (x c) ^ 2)) := by
      have hlen_le : (len : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : len ≤ n)
      calc ∑ j : Fin len, |∑ c : Fin d, revRowSlice A s len h j c * x c|
          ≤ ∑ _j : Fin len, (Real.sqrt (d : ℝ) * M * Real.sqrt (∑ c : Fin d, (x c) ^ 2)) :=
            Finset.sum_le_sum fun j _ ↦ hrow_hi j
        _ = (len : ℝ) * (Real.sqrt (d : ℝ) * M * Real.sqrt (∑ c : Fin d, (x c) ^ 2)) := by
            simp [Finset.sum_const, Finset.card_univ]
        _ ≤ (n : ℝ) * (Real.sqrt (d : ℝ) * M * Real.sqrt (∑ c : Fin d, (x c) ^ 2)) :=
            mul_le_mul_of_nonneg_right hlen_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith

/-! ### Online Coreset & Bentley–Saxe merge-and-reduce (`thm:coreset:framework`) -/

/-- **Weighted Online Coreset** (weighted generalization of `IsOnlineCoreset`, `main.tex:559-561`):
`w` is a `(1 ± ε)` weighted online coreset for weighted objective `f` on `(w₀, A)` if every prefix
`m < n` satisfies
`|f (prefixWeights (m + 1) w) A - f (prefixWeights (m + 1) w₀) A| ≤
  ε * f (prefixWeights (m + 1) w₀) A`. -/
@[expose]
def IsWeightedOnlineCoreset {n d : ℕ} (f : (Fin n → ℝ) → Matrix (Fin n) (Fin d) ℝ → ℝ)
    (ε : ℝ) (w₀ w : Fin n → ℝ) (A : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  ∀ m : Fin n,
    |f (prefixWeights (m.val + 1) w) A - f (prefixWeights (m.val + 1) w₀) A| ≤
      ε * f (prefixWeights (m.val + 1) w₀) A

/-- At `w₀ = 1` with nonnegative `w`, `IsOnlineCoreset` agrees with `IsWeightedOnlineCoreset`. -/
theorem isOnlineCoreset_iff_weighted {n d : ℕ} (f : (Fin n → ℝ) → Matrix (Fin n) (Fin d) ℝ → ℝ)
    (ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ) (w : Fin n → ℝ) :
    IsOnlineCoreset f ε A w ↔ (∀ i : Fin n, 0 ≤ w i) ∧
      IsWeightedOnlineCoreset f ε (fun _ ↦ 1) w A := by
  have hpref : ∀ (m : Fin n) (u : Fin n → ℝ),
      (fun j : Fin n ↦ if j ≤ m then u j else 0) = prefixWeights (m.val + 1) u := by
    intro m u; ext j
    simp only [prefixWeights_apply, Fin.le_iff_val_le_val, Nat.lt_succ_iff]
  simp only [isOnlineCoreset_iff, IsWeightedOnlineCoreset, hpref]

/-- A single dyadic block in the Bentley–Saxe sliding-window state, covering original rows
`[start, start + 2 ^ level)` with reverse-chronological weights `weights : Fin (2 ^ level) → ℝ`. -/
structure SWBlock (n : ℕ) where
  /-- Dyadic level `j` (`block length = 2 ^ j`). -/
  level : ℕ
  /-- Starting stream index of the dyadic block. -/
  start : ℕ
  /-- Proof that the block ends within the stream length `n`. -/
  hbound : start + 2 ^ level ≤ n
  /-- Reverse-chronological coreset weights on the `2 ^ level` rows of the block. -/
  weights : Fin (2 ^ level) → ℝ

/-- Map a reverse-ordered block `b` to its contribution on `Fin n` restricted to the sliding
window `[n - W, n)`. -/
@[expose]
def swBlockWindowWeights {n : ℕ} (W : ℕ) (b : SWBlock n) : Fin n → ℝ :=
  fun i ↦
    if h : b.start ≤ i.val ∧ i.val < b.start + 2 ^ b.level ∧ n - W ≤ i.val then
      b.weights ⟨b.start + 2 ^ b.level - 1 - i.val, by omega⟩
    else 0

theorem swBlockWindowWeights_apply {n : ℕ} (W : ℕ) (b : SWBlock n) (i : Fin n) :
    swBlockWindowWeights W b i =
      if h : b.start ≤ i.val ∧ i.val < b.start + 2 ^ b.level ∧ n - W ≤ i.val then
        b.weights ⟨b.start + 2 ^ b.level - 1 - i.val, by omega⟩
      else 0 := rfl

/-- Combined window weights extracted from all active dyadic blocks in a sliding-window state. -/
@[expose]
def swStateWindowWeights {n : ℕ} (W : ℕ) (blocks : List (SWBlock n)) : Fin n → ℝ :=
  fun i ↦ (blocks.map fun b ↦ swBlockWindowWeights W b i).sum

theorem swStateWindowWeights_apply {n : ℕ} (W : ℕ) (blocks : List (SWBlock n)) (i : Fin n) :
    swStateWindowWeights W blocks i = (blocks.map fun b ↦ swBlockWindowWeights W b i).sum := rfl

/-- Total number of nonzero weighted rows stored across all active dyadic blocks. -/
@[expose]
noncomputable def swStateRowCount {n : ℕ} (blocks : List (SWBlock n)) : ℕ := by
  classical
  exact (blocks.map fun b ↦ (Finset.univ.filter fun k : Fin (2 ^ b.level) ↦ b.weights k ≠
    0).card).sum

/-- Concatenate reverse-ordered weights of `b_new` (covering `[s + 2^j, s + 2^(j+1))`) followed by
`b_old` (covering `[s, s + 2^j)`) into a reverse-ordered weight vector of length `2^(j+1)`. -/
@[expose]
def mergeBlockWeights {j : ℕ} (w_new w_old : Fin (2 ^ j) → ℝ) : Fin (2 ^ (j + 1)) → ℝ :=
  fun k ↦
    if hk : k.val < 2 ^ j then w_new ⟨k.val, hk⟩
    else w_old ⟨k.val - 2 ^ j, by rw [pow_succ, mul_two] at k; omega⟩

theorem mergeBlockWeights_apply {j : ℕ} (w_new w_old : Fin (2 ^ j) → ℝ)
    (k : Fin (2 ^ (j + 1))) :
    mergeBlockWeights w_new w_old k =
      if hk : k.val < 2 ^ j then w_new ⟨k.val, hk⟩
      else w_old ⟨k.val - 2 ^ j, by rw [pow_succ, mul_two] at k; omega⟩ := rfl

/-- Structural binary-counter invariant on a list of active blocks (ordered newest-first, with
strictly increasing levels whose powers of `2` partition `[0, t)`). -/
@[expose]
def SWStateValid {n : ℕ} : ℕ → List (SWBlock n) → Prop
  | t, [] => t = 0
  | t, b :: rest =>
    b.start + 2 ^ b.level = t ∧
    (∀ b' ∈ rest, b.level < b'.level) ∧
    SWStateValid b.start rest

theorem swStateValid_level_le {n : ℕ} :
    ∀ {t : ℕ} {blocks : List (SWBlock n)}, SWStateValid t blocks →
      ∀ b ∈ blocks, 2 ^ b.level ≤ t := by
  intro t blocks hv
  induction blocks generalizing t with
  | nil => intro _ hb; simp at hb
  | cons b rest ih =>
    obtain ⟨hend, _, hrest⟩ := hv
    intro b' hb'
    rcases List.mem_cons.mp hb' with rfl | hmem
    · omega
    · have hpos : 0 < 2 ^ b.level := Nat.two_pow_pos _
      exact (ih hrest b' hmem).trans (by omega)

theorem swStateValid_length_le {n : ℕ} {t : ℕ} {blocks : List (SWBlock n)}
    (hv : SWStateValid t blocks) (_ht : 1 ≤ t) :
    blocks.length ≤ Nat.log 2 t + 1 := by
  have hstrict_gen : ∀ {u : ℕ} {bs : List (SWBlock n)}, SWStateValid u bs →
      bs.Pairwise (fun a b ↦ a.level < b.level) := by
    intro u bs
    induction bs generalizing u with
    | nil => intro _; exact List.Pairwise.nil
    | cons b rest ih =>
      intro hbs
      obtain ⟨_, hlt, hrest⟩ := hbs
      exact List.pairwise_cons.mpr ⟨hlt, ih hrest⟩
  have hstrict := hstrict_gen hv
  have hnodup : (blocks.map SWBlock.level).Nodup :=
    List.Pairwise.nodup (List.pairwise_map.mpr (hstrict.imp fun h ↦ ne_of_lt h))
  have hsub : (blocks.map SWBlock.level).toFinset ⊆ Finset.range (Nat.log 2 t + 1) := by
    intro j hj
    rw [List.mem_toFinset, List.mem_map] at hj
    obtain ⟨b, hb, rfl⟩ := hj
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_log_of_pow_le one_lt_two (swStateValid_level_le hv b hb)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup, List.length_map, Finset.card_range] at hcard
  exact hcard

/-- Exact partition of any additive row function `φ : Fin n → ℝ` on `[n - W, n)` across the
dyadic blocks of a valid state at `t = n` (each block's window contribution equals a prefix sum
of its reversed slice!). -/
theorem swStateValid_sum_eq {n : ℕ} {blocks : List (SWBlock n)} (hv : SWStateValid n blocks)
    (W : ℕ) (φ : Fin n → ℝ) :
    ∑ i : Fin n, swStateWindowWeights W blocks i * φ i =
      (blocks.map fun b ↦
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
          n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
          b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val,
            by have := b.hbound; omega⟩).sum := by
  have hgeneral : ∀ (t : ℕ) (bs : List (SWBlock n)), SWStateValid t bs →
      ∑ i : Fin n, swStateWindowWeights W bs i * φ i =
        (bs.map fun b ↦
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
            n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
            b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val,
              by have := b.hbound; omega⟩).sum := by
    intro t bs hbs
    induction bs generalizing t with
    | nil => simp [swStateWindowWeights]
    | cons b rest ih =>
      obtain ⟨_, _, hrest⟩ := hbs
      have hsplit : ∀ i : Fin n, swStateWindowWeights W (b :: rest) i * φ i =
          swBlockWindowWeights W b i * φ i + swStateWindowWeights W rest i * φ i := fun i ↦ by
        simp [swStateWindowWeights, add_mul]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [ih b.start hrest]
      simp only [List.map_cons, List.sum_cons]
      congr 1
      -- Match the single block's contribution on `Fin n` to its reversed-index filter sum.
      have hzero : ∀ i : Fin n,
          ¬(b.start ≤ i.val ∧ i.val < b.start + 2 ^ b.level ∧ n - W ≤ i.val) →
          swBlockWindowWeights W b i * φ i = 0 := fun i hi ↦ by
        dsimp only [swBlockWindowWeights]
        split_ifs
        exact zero_mul _
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n ↦ b.start ≤ i.val ∧ i.val < b.start + 2 ^ b.level ∧ n - W ≤ i.val)]
      have hrest0 : ∑ i ∈ Finset.univ.filter
          (fun i : Fin n ↦ ¬(b.start ≤ i.val ∧ i.val < b.start + 2 ^ b.level ∧ n - W ≤ i.val)),
          swBlockWindowWeights W b i * φ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2
      rw [hrest0, add_zero]
      refine Finset.sum_bij (fun i hi ↦
          ⟨b.start + 2 ^ b.level - 1 - i.val, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
      · intro i hi
        have hmem := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro a ha b' hb' heq
        have ha' := (Finset.mem_filter.mp ha).2
        have hb'' := (Finset.mem_filter.mp hb').2
        have hv := congrArg Fin.val heq
        dsimp only at hv; apply Fin.ext; omega
      · intro k hk
        have hkw := (Finset.mem_filter.mp hk).2
        refine ⟨⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Fin.ext; dsimp only; omega
      · intro i hi
        have hmem := (Finset.mem_filter.mp hi).2
        dsimp only [swBlockWindowWeights]
        split_ifs
        congr 2; apply Fin.ext; dsimp only; omega
  exact hgeneral n blocks hv

/-- Exact partition of the true unweighted window `[n - W, n)` across the dyadic blocks of a valid
state at `t = n`. -/
theorem swStateValid_true_sum_eq {n : ℕ} {blocks : List (SWBlock n)} (hv : SWStateValid n blocks)
    (W : ℕ) (φ : Fin n → ℝ) :
    ∑ i : Fin n, windowWeights n W i * φ i =
      (blocks.map fun b ↦
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
          n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
          φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩).sum := by
  let onesBlocks : List (SWBlock n) :=
    blocks.map fun b ↦ { b with weights := fun _ ↦ 1 }
  have hv1 : SWStateValid n onesBlocks := by
    have hgen : ∀ (t : ℕ) (bs : List (SWBlock n)), SWStateValid t bs →
        SWStateValid t (bs.map fun b ↦ { b with weights := fun _ ↦ 1 }) := by
      intro t bs hbs
      induction bs generalizing t with
      | nil => exact hbs
      | cons b rest ih =>
        obtain ⟨hend, hlt, hrest⟩ := hbs
        refine ⟨hend, ?_, ih b.start hrest⟩
        intro b' hb'
        rw [List.mem_map] at hb'
        obtain ⟨b₀, hb₀, rfl⟩ := hb'
        exact hlt b₀ hb₀
    exact hgen n blocks hv
  have h1 := swStateValid_sum_eq hv1 W φ
  have hwin : ∀ i : Fin n, swStateWindowWeights W onesBlocks i = windowWeights n W i := by
    have hgen : ∀ (t : ℕ) (bs : List (SWBlock n)), SWStateValid t bs → ∀ i : Fin n,
        swStateWindowWeights W (bs.map fun b ↦ { b with weights := fun _ ↦ 1 }) i =
          if i.val < t ∧ n - W ≤ i.val then 1 else 0 := by
      intro t bs hbs
      induction bs generalizing t with
      | nil =>
        intro i; cases hbs; simp [swStateWindowWeights]
      | cons b rest ih =>
        obtain ⟨hend, _, hrest⟩ := hbs
        intro i
        simp only [List.map_cons, swStateWindowWeights, List.sum_cons]
        have ihr := ih b.start hrest i
        simp only [swStateWindowWeights] at ihr
        rw [ihr]
        simp only [swBlockWindowWeights]
        subst hend
        by_cases hW : n - W ≤ i.val
        · by_cases hlt : i.val < b.start
          · have hlt2 : i.val < b.start + 2 ^ b.level :=
              lt_of_lt_of_le hlt (Nat.le_add_right _ _)
            have hge : ¬ b.start ≤ i.val := not_le.mpr hlt
            simp [hW, hlt, hlt2, hge]
          · have hge : b.start ≤ i.val := le_of_not_gt hlt
            by_cases hlt2 : i.val < b.start + 2 ^ b.level <;> simp [hW, hlt, hge, hlt2]
        · simp [hW]
    intro i
    rw [hgen n blocks hv i]
    simp [windowWeights, i.isLt]
  simp_rw [hwin] at h1
  rw [h1]
  simp only [onesBlocks, List.map_map, Function.comp_def, one_mul]

/-- Helper inequality: for `L ≥ 1`, `ε ∈ [0, 1/2]`, and `δ = ε / (4 * L)`, every `j ≤ L` satisfies
`1 - ε ≤ (1 - δ) ^ j` and `(1 + δ) ^ j ≤ 1 + ε`. -/
theorem pow_one_pm_bounds {L j : ℕ} (hL : 1 ≤ L) (hj : j ≤ L) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    let δ := ε / (4 * (L : ℝ))
    1 - ε ≤ (1 - δ) ^ j ∧ (1 + δ) ^ j ≤ 1 + ε := by
  dsimp only
  set δ := ε / (4 * (L : ℝ))
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hj_le : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj
  constructor
  · have hbern : 1 - (j : ℝ) * δ ≤ (1 - δ) ^ j := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) j
      simpa [sub_eq_add_neg, mul_neg] using h
    have hmul : (j : ℝ) * δ ≤ ε / 4 := by
      have h1 := mul_le_mul_of_nonneg_right hj_le hδ_nn
      have h2 : (L : ℝ) * δ = ε / 4 := by dsimp only [δ]; field_simp [hLpos.ne']
      linarith
    linarith
  · have hexp1 : (1 + δ) ^ j ≤ Real.exp ((j : ℝ) * δ) := by
      have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
      have h2 := pow_le_pow_left₀ (by linarith) h1 j
      rwa [← Real.exp_nat_mul] at h2
    have hmul : (j : ℝ) * δ ≤ ε / 4 := by
      have h1 := mul_le_mul_of_nonneg_right hj_le hδ_nn
      have h2 : (L : ℝ) * δ = ε / 4 := by dsimp only [δ]; field_simp [hLpos.ne']
      linarith
    have hexp2 : Real.exp ((j : ℝ) * δ) ≤ Real.exp (ε / 4) := Real.exp_le_exp.mpr hmul
    have hexp3 : Real.exp (ε / 4) ≤ 1 + ε := by
      have h := Real.exp_bound (x := ε / 4) (n :=
        2) (by rw [abs_of_nonneg (by positivity)]; linarith)
        (by norm_num)
      have hsum : ∑ m ∈ Finset.range 2, (ε / 4) ^ m / (m.factorial : ℝ) = 1 + ε / 4 := by
        simp [Finset.sum_range_succ]
      rw [hsum, abs_le] at h
      have hrem : |ε / 4| ^ 2 * ((2 + 1 : ℕ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ)) ≤ ε / 2 := by
        rw [abs_of_nonneg (by positivity)]
        norm_num
        nlinarith
      linarith [h.2, hrem]
    exact hexp1.trans (hexp2.trans hexp3)

/-- Evaluation of an `Eq.rec`-cast function on `Fin (F a)`. -/
theorem eqRec_fin_apply {F : ℕ → ℕ} {a b : ℕ} (h : a = b) (f : Fin (F a) → ℝ) (k : Fin (F b)) :
    (h ▸ f) k = f ⟨k.val, h.symm ▸ k.isLt⟩ := by
  subst h; rfl

/-- Deterministic binary carry-insert step for **Theorem `thm:coreset:framework`**. -/
def carryInsertDet {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (reduce : ∀ (s len : ℕ) (_h : s + len ≤ n),
      (Fin len → ℝ) → Matrix (Fin len) (Fin d) ℝ → (Fin len → ℝ)) :
    SWBlock n → List (SWBlock n) → List (SWBlock n)
  | b_new, [] => [b_new]
  | b_new, b_old :: rest =>
    if heq : b_new.level = b_old.level then
      if hstart : b_old.start + 2 ^ b_old.level = b_new.start then
        let w_in : Fin (2 ^ (b_old.level + 1)) → ℝ :=
          mergeBlockWeights (heq ▸ b_new.weights) b_old.weights
        have hbound' : b_old.start + 2 ^ (b_old.level + 1) ≤ n := by
          have hb := b_new.hbound
          rw [heq, ← hstart] at hb
          rw [pow_succ, mul_two]
          omega
        let b_merged : SWBlock n :=
          { level := b_old.level + 1
            start := b_old.start
            hbound := hbound'
            weights := reduce b_old.start (2 ^ (b_old.level + 1)) hbound' w_in
              (revRowSlice A b_old.start (2 ^ (b_old.level + 1)) hbound') }
        carryInsertDet A reduce b_merged rest
      else b_new :: b_old :: rest
    else b_new :: b_old :: rest
termination_by _ bs => bs.length

/-- Deterministic Bentley–Saxe binary merge-and-reduce over the first `t ≤ n` rows of `A`. -/
def swMergeReduce {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (reduce : ∀ (s len : ℕ) (_h : s + len ≤ n),
      (Fin len → ℝ) → Matrix (Fin len) (Fin d) ℝ → (Fin len → ℝ)) :
    (t : ℕ) → t ≤ n → List (SWBlock n)
  | 0, _ => []
  | t + 1, ht =>
    let b₀ : SWBlock n :=
      { level := 0
        start := t
        hbound := by simpa using ht
        weights := fun _ ↦ 1 }
    carryInsertDet A reduce b₀ (swMergeReduce A reduce t (Nat.le_of_succ_le ht))

/-- **Theorem `thm:coreset:framework` (`main.tex:564-569`, Braverman–Drineas–Musco–Musco–Upadhyay–
Woodruff–Zhou)**:
For any additive row-function objective `F(w) = ∑_i w_i * φ_i` (`φ_i ≥ 0`), if an online coreset
algorithm `reduce` at accuracy `ε' = ε / (4 * (Nat.log 2 n + 1))` preserves every prefix within
`(1 ± ε')` and stores at most `S` nonzero weighted rows per block, then the Bentley–Saxe binary
merge-and-reduce algorithm `swMergeReduce A reduce n le_rfl` stores at most
`(Nat.log 2 n + 1) * max 1 S` weighted rows and outputs a `(1 ± ε)`-approximation simultaneously
for **every** sliding window `[n - W, n)` (`1 ≤ W ≤ n`). -/
theorem thm_coreset_framework {n d S : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin d) ℝ)
    (φ : Fin n → ℝ) (hφ : ∀ i, 0 ≤ φ i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (reduce : ∀ (s len : ℕ), s + len ≤ n →
      (Fin len → ℝ) → Matrix (Fin len) (Fin d) ℝ → (Fin len → ℝ))
    (hred_nn : ∀ s len h w₀, (∀ k, 0 ≤ w₀ k) → ∀ k, 0 ≤ reduce s len h w₀ (revRowSlice A s len h) k)
    (hred_acc : ∀ s len h w₀, (∀ k, 0 ≤ w₀ k) →
      let δ := ε / (4 * ((Nat.log 2 n + 1 : ℕ) : ℝ))
      IsWeightedOnlineCoreset
        (fun w _ ↦ ∑ k : Fin len, w k * φ ⟨s + len - 1 - k.val, by omega⟩)
        δ w₀ (reduce s len h w₀ (revRowSlice A s len h)) (revRowSlice A s len h))
    (hred_size : ∀ s len h w₀, (∀ k, 0 ≤ w₀ k) →
      (Finset.univ.filter fun k : Fin len ↦
        reduce s len h w₀ (revRowSlice A s len h) k ≠ 0).card ≤ S) :
    let blocks := swMergeReduce A reduce n le_rfl
    swStateRowCount blocks ≤ (Nat.log 2 n + 1) * max 1 S ∧
    ∀ W : ℕ,
      |∑ i : Fin n, swStateWindowWeights W blocks i * φ i -
        ∑ i : Fin n, windowWeights n W i * φ i| ≤
        ε * ∑ i : Fin n, windowWeights n W i * φ i := by
  classical
  dsimp only
  set L : ℕ := Nat.log 2 n + 1
  set δ : ℝ := ε / (4 * (L : ℝ))
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hδ_nn : 0 ≤ δ := by positivity
  -- Block invariant: nonneg weights, support ≤ max 1 S, and every prefix approximates true prefix
  -- within `[(1 - δ)^level, (1 + δ)^level]`.
  let GoodBlk (b : SWBlock n) : Prop :=
    (∀ k, 0 ≤ b.weights k) ∧
    (Finset.univ.filter fun k : Fin (2 ^ b.level) ↦ b.weights k ≠ 0).card ≤ max 1 S ∧
    ∀ m : ℕ, m ≤ 2 ^ b.level →
      (1 - δ) ^ b.level * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
          φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
          b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩ ∧
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
          b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩ ≤
        (1 + δ) ^ b.level * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
          φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩)
  -- Carry-insert preserves `SWStateValid` and `∀ b ∈ bs, GoodBlk b`.
  have hcarry : ∀ (rest : List (SWBlock n)) (b_new : SWBlock n) (t : ℕ),
      SWStateValid b_new.start rest →
      b_new.start + 2 ^ b_new.level = t →
      (∀ b' ∈ rest, b_new.level ≤ b'.level) →
      GoodBlk b_new → (∀ b' ∈ rest, GoodBlk b') →
      SWStateValid t (carryInsertDet A reduce b_new rest) ∧
      ∀ b' ∈ carryInsertDet A reduce b_new rest, GoodBlk b' := by
    intro rest
    induction rest with
    | nil =>
      intro b_new t hrest hend _ hgb _
      simp only [carryInsertDet]
      refine ⟨⟨hend, fun _ h ↦ by simp at h, hrest⟩, ?_⟩
      intro b' hb'; simp only [List.mem_singleton] at hb'; rwa [hb']
    | cons b_old rest ih =>
      intro b_new t hrest hend hle hgb_new hgb_all
      have hgb_old : GoodBlk b_old := hgb_all b_old (List.mem_cons_self ..)
      have hgb_rest : ∀ b' ∈ rest, GoodBlk b' :=
        fun b' hb' ↦ hgb_all b' (List.mem_cons_of_mem _ hb')
      obtain ⟨hstart_old, hlt_old, hvalid_rest⟩ := hrest
      unfold carryInsertDet
      by_cases heq : b_new.level = b_old.level
      · simp only [heq, hstart_old, ↓reduceDIte]
        set j := b_old.level
        set s := b_old.start
        have hbound' : s + 2 ^ (j + 1) ≤ n := by
          have hb := b_new.hbound
          rw [heq, ← hstart_old] at hb
          rw [pow_succ, mul_two]
          omega
        set w_in : Fin (2 ^ (j + 1)) → ℝ := mergeBlockWeights (heq ▸ b_new.weights) b_old.weights
        have hw_in_nn : ∀ k, 0 ≤ w_in k := fun k ↦ by
          dsimp only [w_in, mergeBlockWeights]
          split_ifs with hk
          · rw [eqRec_fin_apply (F := (2 ^ ·)) heq b_new.weights]
            exact hgb_new.1 _
          · exact hgb_old.1 _
        let b_m : SWBlock n :=
          { level := j + 1
            start := s
            hbound := hbound'
            weights := reduce s (2 ^ (j + 1)) hbound' w_in
              (revRowSlice A s (2 ^ (j + 1)) hbound') }
        have hgb_m : GoodBlk b_m := by
          refine ⟨hred_nn s (2 ^ (j + 1)) hbound' w_in hw_in_nn,
            (hred_size s (2 ^ (j + 1)) hbound' w_in hw_in_nn).trans (le_max_right 1 S), ?_⟩
          intro m hm
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simp
          · -- First show `w_in` preserves the `m`-prefix within `(1 ± δ)^j` of true slice.
            have hin_approx :
                (1 - δ) ^ j * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (j + 1)) ↦ k.val < m),
                    φ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩) ≤
                  ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (j + 1)) ↦ k.val < m),
                    w_in k * φ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ ∧
                ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (j + 1)) ↦ k.val < m),
                    w_in k * φ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ ≤
                  (1 + δ) ^ j * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (j + 1)) ↦ k.val < m),
                    φ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩) := by
              -- Split filter `k.val < m` into `k.val < 2^j` (inside `b_new`) and `k.val ≥ 2^j`
              -- (inside `b_old`).
              have hsplit_sum : ∀ (u : Fin (2 ^ (j + 1)) → ℝ),
                  ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (j + 1)) ↦ k.val < m),
                    u k * φ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ =
                  (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < min m (2 ^ j)),
                    u ⟨k.val, by rw [pow_succ, mul_two]; omega⟩ *
                      φ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩) +
                  (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m - 2 ^ j),
                    u ⟨2 ^ j + k.val, by rw [pow_succ, mul_two]; omega⟩ *
                      φ ⟨s + 2 ^ j - 1 - k.val, by omega⟩) := by
                intro u
                rw [← Finset.sum_filter_add_sum_filter_not
                  (Finset.univ.filter fun k : Fin (2 ^ (j + 1)) ↦ k.val < m)
                  (fun k : Fin (2 ^ (j + 1)) ↦ k.val < 2 ^ j)]
                congr 1
                · refine Finset.sum_bij (fun k hk ↦
                      ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
                  · intro k hk
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
                  · intro a _ b _ h; apply Fin.ext; simpa using congrArg Fin.val h
                  · intro k hk
                    have hkm : k.val < min m (2 ^ j) := (Finset.mem_filter.mp hk).2
                    refine ⟨⟨k.val, by rw [pow_succ, mul_two]; omega⟩, ?_, Fin.ext rfl⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                  · intro k _; rfl
                · refine Finset.sum_bij (fun k hk ↦
                      ⟨k.val - 2 ^ j, by
                        have := (Finset.mem_filter.mp hk).2
                        rw [pow_succ, mul_two] at k; omega⟩) ?_ ?_ ?_ ?_
                  · intro k hk
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
                  · intro a ha b hb heq
                    have ha' := (Finset.mem_filter.mp ha).2
                    have hb' := (Finset.mem_filter.mp hb).2
                    have hv := congrArg Fin.val heq; dsimp only at hv; apply Fin.ext; omega
                  · intro k hk
                    have hkm : k.val < m - 2 ^ j := (Finset.mem_filter.mp hk).2
                    refine ⟨⟨2 ^ j + k.val, by rw [pow_succ, mul_two]; omega⟩, ?_,
                      Fin.ext (by dsimp only; omega)⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                  · intro k hk
                    have hge := (Finset.mem_filter.mp hk).2
                    have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
                    congr 1
                    · congr 1; apply Fin.ext; dsimp only; omega
                    · congr 1; apply Fin.ext; dsimp only; omega
              rw [hsplit_sum w_in]
              have htrue_split := hsplit_sum (fun _ ↦ 1)
              simp only [one_mul] at htrue_split
              rw [htrue_split]
              -- Apply `hgb_new.2.2` to `min m (2^j)` and `hgb_old.2.2` to `m - 2^j`.
              have hnew := hgb_new.2.2 (min m (2 ^ j)) (by rw [heq]; exact min_le_right _ _)
              have hpow2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
              have hm' : m ≤ 2 ^ (j + 1) := hm
              have hold := hgb_old.2.2 (m - 2 ^ j) (by change m - 2 ^ j ≤ 2 ^ j; omega)
              have hbn : b_new.start + 2 ^ b_new.level ≤ n := b_new.hbound
              have hrew_new : ∀ (g : Fin (2 ^ j) → ℝ),
                  ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < min m (2 ^ j)),
                    g k * φ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ =
                  ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b_new.level) ↦ k.val < min m (2 ^ j)),
                    g ⟨k.val, by rw [← heq]; exact k.isLt⟩ *
                      φ ⟨b_new.start + 2 ^ b_new.level - 1 - k.val, by omega⟩ := by
                intro g
                refine Finset.sum_bij (fun k _ ↦ ⟨k.val, by rw [heq]; exact k.isLt⟩) ?_ ?_ ?_ ?_
                · intro k hk; simpa using hk
                · intro a _ b _ h; apply Fin.ext; simpa using congrArg Fin.val h
                · intro k hk
                  exact ⟨⟨k.val, by rw [← heq]; exact k.isLt⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩,
                    Fin.ext rfl⟩
                · intro k _
                  congr 2; apply Fin.ext; dsimp only; rw [heq, ← hstart_old, hpow2]; omega
              have h1w : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < min m (2 ^ j)),
                    w_in ⟨k.val, by rw [pow_succ, mul_two]; omega⟩ *
                      φ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ =
                  ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b_new.level) ↦ k.val < min m (2 ^ j)),
                    b_new.weights k *
                      φ ⟨b_new.start + 2 ^ b_new.level - 1 - k.val, by omega⟩ := by
                have hw1 : ∀ k : Fin (2 ^ j),
                    w_in ⟨k.val, by rw [pow_succ, mul_two]; omega⟩ = (heq ▸ b_new.weights) k :=
                      fun k ↦ by
                  simp [w_in, mergeBlockWeights, k.isLt]
                simp_rw [hw1]
                rw [hrew_new]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [eqRec_fin_apply (F := (2 ^ ·)) heq b_new.weights]
              have h1t : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < min m (2 ^ j)),
                    φ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ =
                  ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b_new.level) ↦ k.val < min m (2 ^ j)),
                    φ ⟨b_new.start + 2 ^ b_new.level - 1 - k.val, by omega⟩ := by
                simpa [one_mul] using hrew_new (fun _ ↦ 1)
              have h2w : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m - 2 ^ j),
                    w_in ⟨2 ^ j + k.val, by rw [pow_succ, mul_two]; omega⟩ *
                      φ ⟨s + 2 ^ j - 1 - k.val, by omega⟩ =
                  ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m - 2 ^ j),
                    b_old.weights k * φ ⟨s + 2 ^ j - 1 - k.val, by omega⟩ := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hnot : ¬(2 ^ j + k.val < 2 ^ j) := by omega
                simp [w_in, mergeBlockWeights, hnot]
              rw [h1w, h1t, h2w]
              have hpow1 : (1 - δ) ^ b_new.level = (1 - δ) ^ j := by rw [heq]
              have hpow2' : (1 + δ) ^ b_new.level = (1 + δ) ^ j := by rw [heq]
              rw [hpow1, hpow2'] at hnew
              constructor <;> linarith [hnew.1, hnew.2, hold.1, hold.2]
            -- Now compose with `hred_acc` at `m - 1 < 2 ^ (j + 1)`.
            have hco := hred_acc s (2 ^ (j + 1)) hbound' w_in hw_in_nn
              ⟨m - 1, by change m ≤ 2 ^ (j + 1) at hm; omega⟩
            have hpref_sum : ∀ u : Fin (2 ^ (j + 1)) → ℝ,
                ∑ k : Fin (2 ^ (j + 1)), prefixWeights (m - 1 + 1) u k *
                    φ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ =
                ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (j + 1)) ↦ k.val < m),
                    u k * φ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ := by
              intro u
              rw [Nat.sub_add_cancel hm_pos,
                ← Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun k : Fin (2 ^ (j + 1)) ↦ k.val < m)]
              have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (j + 1)) ↦ ¬k.val < m),
                  prefixWeights m u k * φ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ = 0 :=
                Finset.sum_eq_zero fun k hk ↦ by
                  simp [prefixWeights_apply, (Finset.mem_filter.mp hk).2]
              rw [h0, add_zero]
              refine Finset.sum_congr rfl fun k hk ↦ by
                simp [prefixWeights_apply, (Finset.mem_filter.mp hk).2]
            dsimp only at hco
            rw [hpref_sum, hpref_sum, abs_le] at hco
            have hδ_le1 : δ ≤ 1 := by
              have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
              rw [show δ = ε / (4 * (L : ℝ)) from rfl, div_le_one (by positivity)]; nlinarith
            have h1 := mul_le_mul_of_nonneg_left hin_approx.1 (show 0 ≤ 1 - δ by linarith)
            have h2 := mul_le_mul_of_nonneg_left hin_approx.2 (show 0 ≤ 1 + δ by linarith)
            dsimp only [b_m]
            rw [pow_succ' (1 - δ) j, pow_succ' (1 + δ) j]
            constructor <;> linarith [hco.1, hco.2, h1, h2]
        exact ih b_m t hvalid_rest
          (by dsimp only [b_m]; rw [pow_succ, mul_two]; rw [heq] at hend; omega)
          (fun b' hb' ↦ hlt_old b' hb') hgb_m hgb_rest
      · simp only [heq, ↓reduceDIte]
        have hlt_new : b_new.level < b_old.level :=
          lt_of_le_of_ne (hle b_old (List.mem_cons_self ..)) heq
        refine ⟨⟨hend, fun b' hb' ↦ ?_, ⟨hstart_old, hlt_old, hvalid_rest⟩⟩, ?_⟩
        · rcases List.mem_cons.mp hb' with rfl | hmem
          · exact hlt_new
          · exact lt_trans hlt_new (hlt_old b' hmem)
        · intro b' hb'
          rcases List.mem_cons.mp hb' with rfl | hmem
          · exact hgb_new
          · exact hgb_all b' hmem
  -- Induct on `t ≤ n`.
  have hmain : ∀ (t : ℕ) (ht : t ≤ n),
      SWStateValid t (swMergeReduce A reduce t ht) ∧
      ∀ b ∈ swMergeReduce A reduce t ht, GoodBlk b := by
    intro t
    induction t with
    | zero => intro _; exact ⟨rfl, fun _ h ↦ by simp [swMergeReduce] at h⟩
    | succ t ih =>
      intro ht
      obtain ⟨hv_t, hgb_t⟩ := ih (Nat.le_of_succ_le ht)
      let b₀ : SWBlock n :=
        { level := 0, start := t, hbound := by simpa using ht, weights := fun _ ↦ 1 }
      have hgb0 : GoodBlk b₀ := by
        refine ⟨fun _ ↦ zero_le_one, ?_, fun m _ ↦ ?_⟩
        · calc (Finset.univ.filter fun k : Fin (2 ^ 0) ↦ (1 : ℝ) ≠ 0).card
              ≤ (Finset.univ : Finset (Fin (2 ^ 0))).card := Finset.card_filter_le _ _
            _ = 1 := by simp
            _ ≤ max 1 S := le_max_left 1 S
        · dsimp only [b₀]; simp
      exact hcarry (swMergeReduce A reduce t (Nat.le_of_succ_le ht)) b₀ (t + 1)
        hv_t (by simp [b₀]) (fun _ _ ↦ Nat.zero_le _) hgb0 hgb_t
  obtain ⟨hv_n, hgb_n⟩ := hmain n le_rfl
  constructor
  · -- Row count bound `≤ (Nat.log 2 n + 1) * max 1 S`.
    have hlen := swStateValid_length_le hv_n hn
    have hsum_le : ∀ bs : List (SWBlock n), (∀ b ∈ bs, GoodBlk b) →
        swStateRowCount bs ≤ bs.length * max 1 S := by
      intro bs hbs
      induction bs with
      | nil => simp [swStateRowCount]
      | cons b rest ih =>
        have h1 := (hbs b (List.mem_cons_self ..)).2.1
        have h2 := ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb')
        simp only [swStateRowCount, List.map_cons, List.sum_cons, List.length_cons,
          Nat.succ_mul] at h2 ⊢
        omega
    exact (hsum_le _ hgb_n).trans (Nat.mul_le_mul_right _ hlen)
  · -- Sliding-window `(1 ± ε)` approximation for EVERY `W : ℕ`!
    intro W
    rw [swStateValid_sum_eq hv_n W φ, swStateValid_true_sum_eq hv_n W φ, abs_le]
    have hblk_bounds : ∀ b ∈ swMergeReduce A reduce n le_rfl,
        (1 - ε) * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
            n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
            φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩) ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
            n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
            b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩ ∧
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
            n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
            b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩ ≤
          (1 + ε) * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
            n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
            φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩) := by
      intro b hb
      let m : ℕ := min (2 ^ b.level) (b.start + 2 ^ b.level - (n - W))
      have hfilt : (Finset.univ.filter fun k : Fin (2 ^ b.level) ↦
            n - W ≤ b.start + 2 ^ b.level - 1 - k.val) =
          Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, m]; omega
      rw [hfilt]
      have hgb := (hgb_n b hb).2.2 m (min_le_left _ _)
      have hlev : b.level ≤ L := by
        have hpow := swStateValid_level_le hv_n b hb
        exact (Nat.le_log_of_pow_le one_lt_two hpow).trans (Nat.le_succ _)
      have hpm := pow_one_pm_bounds hL1 hlev hε0.le hε1
      have hnn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
          φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩ :=
        Finset.sum_nonneg fun k _ ↦ hφ _
      exact ⟨(mul_le_mul_of_nonneg_right hpm.1 hnn).trans hgb.1,
        hgb.2.trans (mul_le_mul_of_nonneg_right hpm.2 hnn)⟩
    have hlist : ∀ bs : List (SWBlock n),
        (∀ b ∈ bs,
          (1 - ε) * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
              n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
              φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩) ≤
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
              n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
              b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩ ∧
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
              n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
              b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩ ≤
            (1 + ε) * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
              n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
              φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩)) →
        (1 - ε) * (bs.map fun b ↦
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
              n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
              φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩).sum ≤
          (bs.map fun b ↦
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
              n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
              b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩).sum ∧
        (bs.map fun b ↦
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
              n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
              b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩).sum ≤
          (1 + ε) * (bs.map fun b ↦
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
              n - W ≤ b.start + 2 ^ b.level - 1 - k.val),
              φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩).sum := by
      intro bs hbs
      induction bs with
      | nil => simp
      | cons b rest ih =>
        have h1 := hbs b (List.mem_cons_self ..)
        have h2 := ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb')
        simp only [List.map_cons, List.sum_cons, mul_add]
        exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    have hres := hlist _ hblk_bounds
    exact ⟨by linarith [hres.1], by linarith [hres.2]⟩


end Papers.arxiv_2109_01635
