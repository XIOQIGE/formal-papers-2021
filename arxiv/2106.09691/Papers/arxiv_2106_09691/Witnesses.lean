module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Gedda, Larisa Beilina, and Ruomu
   Tan, "Interactive Change Point Detection using optimisation approach and Bayesian statistics
   applied to real world applications", arXiv:2106.09691v1 (submitted 2021-06-17),
   https://arxiv.org/abs/2106.09691v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09691.Bayesian
public import Papers.arxiv_2106_09691.CostFunctions
public import Papers.arxiv_2106_09691.Metrics
public import Papers.arxiv_2106_09691.Optimisation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Change Point Detection Bridges, Concrete Witnesses, and Signal Aggregation

Integration module connecting parametric cost functions, PELT dynamic programming, window-sliding
discrepancy, Fearnhead's backward recursion, and evaluation metrics (`arXiv:2106.09691v1`,
submitted 2021-06-17).

## Main declarations

- `ChangePoint.isSuperadditive_costL2`, `ChangePoint.isSuperadditive_costL1`,
  `ChangePoint.isSuperadditive_costLinReg`, `ChangePoint.isSuperadditive_costAR`,
  `ChangePoint.isSuperadditive_costRidge_lengthScaled`,
  `ChangePoint.isSuperadditive_costLasso_lengthScaled`, `peltDP_*_eq_optVal`: PELT bridges.
- `ChangePoint.winDiscrepancy_costL2_nonneg`, `ChangePoint.winDiscrepancy_costL1_nonneg`,
  `ChangePoint.winDiscrepancy_costL2_eq_zero_of_eq_segMean`,
  `ChangePoint.winDiscrepancy_costNormal_pos_of_ne_segVar`: WIN bounds and $c_{L2}$ vs.
  $c_{\mathrm{Normal}}$ separation.
- `ChangePoint.piecewiseConstSignal`, `ChangePoint.piecewiseConstSeg`,
  `ChangePoint.piecewiseLinearSignal`, `ChangePoint.changingVarSignal`: regime witnesses.
- `ChangePoint.gaussianSegLikelihood`, `ChangePoint.bayesian_gaussian_sum_jointPost_eq_one`,
  `ChangePoint.bayesian_gaussian_jointPost_factorized`: Gaussian-kernel Bayesian witness.
- `ChangePoint.aggregateChangePoints`, `ChangePoint.recallScore_le_aggregateChangePoints`:
  PRONTO multi-variable union aggregation and recall monotonicity.

## Source correspondence

Sections 2.2.1–2.4, 3.1–3.2, 4.1.1–4.1.3, and 5.3.1 of `arXiv:2106.09691v1` (submitted
2021-06-17).
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2106_09691

namespace ChangePoint

/-! ### Section 1: PELT Exactness Bridges and Window-Discrepancy Separation -/

/-- `costL2 y` is superadditive with pruning threshold `K = 0` for every signal `y`. -/
theorem isSuperadditive_costL2 (y : ℕ → ℝ) : IsSuperadditive (costL2 y) 0 :=
  (isSuperadditive_iff _ _).mpr fun _ _ _ h1 h2 ↦ by simpa using costL2_superadditive y h1.le h2.le
/-- `costL1 y` is superadditive with pruning threshold `K = 0` for every signal `y`. -/
theorem isSuperadditive_costL1 (y : ℕ → ℝ) : IsSuperadditive (costL1 y) 0 :=
  (isSuperadditive_iff _ _).mpr fun _ _ _ h1 h2 ↦ by simpa using costL1_superadditive y h1.le h2.le
/-- `costLinReg y x` is superadditive with pruning threshold `K = 0`. -/
theorem isSuperadditive_costLinReg {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ) :
    IsSuperadditive (costLinReg y x) 0 :=
  (isSuperadditive_iff _ _).mpr fun _ _ _ h1 h2 ↦ by
    simpa using costLinReg_superadditive y x h1.le h2.le
/-- `costAR p y` is superadditive with pruning threshold `K = 0`. -/
theorem isSuperadditive_costAR (p : ℕ) (y : ℕ → ℝ) : IsSuperadditive (costAR p y) 0 :=
  (isSuperadditive_iff _ _).mpr fun _ _ _ h1 h2 ↦ by
    simpa using costAR_superadditive p y h1.le h2.le
/-- Length-scaled Ridge cost is superadditive with `K = 0` for `0 ≤ γ₀`. -/
theorem isSuperadditive_costRidge_lengthScaled {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ)
    {γ₀ : ℝ} (hγ : 0 ≤ γ₀) :
    IsSuperadditive (fun a b ↦ costRidge y x a b ((b - a : ℕ) * γ₀)) 0 :=
  (isSuperadditive_iff _ _).mpr fun _ _ _ h1 h2 ↦ by
    simpa using costRidge_lengthScaled_superadditive y x h1.le h2.le hγ
/-- Length-scaled Lasso cost is superadditive with `K = 0` for `0 ≤ γ₀`. -/
theorem isSuperadditive_costLasso_lengthScaled {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ)
    {γ₀ : ℝ} (hγ : 0 ≤ γ₀) :
    IsSuperadditive (fun a b ↦ costLasso y x a b ((b - a : ℕ) * γ₀)) 0 :=
  (isSuperadditive_iff _ _).mpr fun _ _ _ h1 h2 ↦ by
    simpa using costLasso_lengthScaled_superadditive y x h1.le h2.le hγ

/-- Exactness of PELT dynamic programming with $L_2$ cost for `t ≥ 1`. -/
theorem peltDP_costL2_eq_optVal (y : ℕ → ℝ) (β : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    peltDP (costL2 y) β 0 t = optVal (costL2 y) β t :=
  peltDP_eq_optVal (isSuperadditive_costL2 y) ht
/-- Exactness of PELT dynamic programming with $L_1$ cost for `t ≥ 1`. -/
theorem peltDP_costL1_eq_optVal (y : ℕ → ℝ) (β : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    peltDP (costL1 y) β 0 t = optVal (costL1 y) β t :=
  peltDP_eq_optVal (isSuperadditive_costL1 y) ht
/-- Exactness of PELT dynamic programming with linear regression cost for `t ≥ 1`. -/
theorem peltDP_costLinReg_eq_optVal {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ)
    (β : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    peltDP (costLinReg y x) β 0 t = optVal (costLinReg y x) β t :=
  peltDP_eq_optVal (isSuperadditive_costLinReg y x) ht
/-- Exactness of PELT dynamic programming with $\mathrm{AR}(p)$ cost for `t ≥ 1`. -/
theorem peltDP_costAR_eq_optVal (p : ℕ) (y : ℕ → ℝ) (β : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    peltDP (costAR p y) β 0 t = optVal (costAR p y) β t :=
  peltDP_eq_optVal (isSuperadditive_costAR p y) ht
/-- Exactness of PELT dynamic programming with length-scaled Ridge cost (`0 ≤ γ₀`) for `t ≥ 1`. -/
theorem peltDP_costRidge_lengthScaled_eq_optVal {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ)
    {γ₀ : ℝ} (hγ : 0 ≤ γ₀) (β : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    peltDP (fun a b ↦ costRidge y x a b ((b - a : ℕ) * γ₀)) β 0 t =
      optVal (fun a b ↦ costRidge y x a b ((b - a : ℕ) * γ₀)) β t :=
  peltDP_eq_optVal (isSuperadditive_costRidge_lengthScaled y x hγ) ht
/-- Exactness of PELT dynamic programming with length-scaled Lasso cost (`0 ≤ γ₀`) for `t ≥ 1`. -/
theorem peltDP_costLasso_lengthScaled_eq_optVal {p : ℕ} (y : ℕ → ℝ) (x : ℕ → Fin p → ℝ)
    {γ₀ : ℝ} (hγ : 0 ≤ γ₀) (β : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    peltDP (fun a b ↦ costLasso y x a b ((b - a : ℕ) * γ₀)) β 0 t =
      optVal (fun a b ↦ costLasso y x a b ((b - a : ℕ) * γ₀)) β t :=
  peltDP_eq_optVal (isSuperadditive_costLasso_lengthScaled y x hγ) ht

/-- Nonnegativity of the window-sliding discrepancy for `costL2` whenever `0 < w ≤ t`. -/
theorem winDiscrepancy_costL2_nonneg (y : ℕ → ℝ) {w t : ℕ} (hw : 0 < w) (hwt : w ≤ t) :
    0 ≤ winDiscrepancy (costL2 y) w t :=
  winDiscrepancy_nonneg_of_superadditive (isSuperadditive_costL2 y) hw hwt
/-- Nonnegativity of the window-sliding discrepancy for `costL1` whenever `0 < w ≤ t`. -/
theorem winDiscrepancy_costL1_nonneg (y : ℕ → ℝ) {w t : ℕ} (hw : 0 < w) (hwt : w ≤ t) :
    0 ≤ winDiscrepancy (costL1 y) w t :=
  winDiscrepancy_nonneg_of_superadditive (isSuperadditive_costL1 y) hw hwt

/-- Blindness of `costL2` window discrepancy to pure variance shifts: whenever `0 < w ≤ t` and
`segMean y (t - w) t = segMean y t (t + w)`, `winDiscrepancy (costL2 y) w t = 0`. -/
theorem winDiscrepancy_costL2_eq_zero_of_eq_segMean (y : ℕ → ℝ) {w t : ℕ}
    (hw : 0 < w) (hwt : w ≤ t) (hmean : segMean y (t - w) t = segMean y t (t + w)) :
    winDiscrepancy (costL2 y) w t = 0 := by
  rw [winDiscrepancy_def,
    costL2_split_eq y (a := t - w) (c := t) (b := t + w) (by omega) (by omega), hmean]
  ring

private lemma costL2_eq_len_mul_segVar (y : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    costL2 y a b = ((b - a : ℕ) : ℝ) * segVar y a b := by
  rw [segVar_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Strict sensitivity of `costNormal` window discrepancy to variance changes: whenever `0 < w ≤ t`
and `segVar y (t - w) t`, `segVar y t (t + w)` are positive and unequal,
`0 < winDiscrepancy (costNormal y) w t`. -/
theorem winDiscrepancy_costNormal_pos_of_ne_segVar (y : ℕ → ℝ) {w t : ℕ}
    (hw : 0 < w) (hwt : w ≤ t)
    (hv₁ : 0 < segVar y (t - w) t) (hv₂ : 0 < segVar y t (t + w))
    (hne : segVar y (t - w) t ≠ segVar y t (t + w)) :
    0 < winDiscrepancy (costNormal y) w t := by
  set a := t - w; set b := t + w
  set v₁ := segVar y a t; set v₂ := segVar y t b; set v := segVar y a b
  have hl1 : ((t - a : ℕ) : ℝ) = w := by exact_mod_cast (by omega : t - a = w)
  have hl2 : ((b - t : ℕ) : ℝ) = w := by exact_mod_cast (by omega : b - t = w)
  have hl : ((b - a : ℕ) : ℝ) = 2 * w := by exact_mod_cast (by omega : b - a = 2 * w)
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hsup : (w : ℝ) * v₁ + w * v₂ ≤ 2 * w * v := by
    have hs := costL2_superadditive y (a := a) (c := t) (b := b) (by omega) (by omega)
    rwa [costL2_eq_len_mul_segVar y (by omega : a < t),
      costL2_eq_len_mul_segVar y (by omega : t < b),
      costL2_eq_len_mul_segVar y (by omega : a < b), hl1, hl2, hl] at hs
  have hv_pos : 0 < v := by nlinarith
  have havg : v₁ / v + v₂ / v ≤ 2 := by rw [← add_div, div_le_iff₀ hv_pos]; nlinarith
  have hlog_sum : Real.log (v₁ / v) + Real.log (v₂ / v) < 0 := by
    rcases eq_or_ne v₁ v with h1eq | hne₁
    · linarith [Real.log_le_sub_one_of_pos (div_pos hv₁ hv_pos),
        Real.log_lt_sub_one_of_pos (div_pos hv₂ hv_pos)
          (fun hd ↦ hne (h1eq.trans ((div_eq_one_iff_eq hv_pos.ne').mp hd).symm))]
    · linarith [Real.log_lt_sub_one_of_pos (div_pos hv₁ hv_pos)
          (fun hd ↦ hne₁ ((div_eq_one_iff_eq hv_pos.ne').mp hd)),
        Real.log_le_sub_one_of_pos (div_pos hv₂ hv_pos)]
  rw [Real.log_div hv₁.ne' hv_pos.ne', Real.log_div hv₂.ne' hv_pos.ne'] at hlog_sum
  rw [winDiscrepancy_def, costNormal_eq_mul_log_add_len y a b hv_pos,
    costNormal_eq_mul_log_add_len y a t hv₁, costNormal_eq_mul_log_add_len y t b hv₂]
  change ((b - a : ℕ) : ℝ) * (Real.log v + 1) -
      (((t - a : ℕ) : ℝ) * (Real.log v₁ + 1) + ((b - t : ℕ) : ℝ) * (Real.log v₂ + 1)) > 0
  rw [hl, hl1, hl2]
  nlinarith [mul_pos hw_pos (by linarith : 0 < 2 * Real.log v - Real.log v₁ - Real.log v₂)]

/-! ### Section 2: Piecewise-Constant 3-Segment Witness (`n = 6`, `𝒯* = {2, 4}`) -/

/-- Three-segment piecewise-constant witness on `[0, 6]` jumping from `0` to `10` at `t = 2`
and back to `0` at `t = 4`. -/
@[expose] def piecewiseConstSignal (t : ℕ) : ℝ :=
  if t ≤ 2 then 0 else if t ≤ 4 then 10 else 0
lemma piecewiseConstSignal_def (t : ℕ) :
    piecewiseConstSignal t = if t ≤ 2 then 0 else if t ≤ 4 then 10 else 0 := rfl

/-- True change-point segmentation on `[0, 6]` with interior change points `{2, 4}`. -/
@[expose] def piecewiseConstSeg : Segmentation 6 where
  pts := {2, 4}
  subset_Ioo := by decide
lemma piecewiseConstSeg_pts : piecewiseConstSeg.pts = {2, 4} := rfl

private lemma segIndices_eq_of_ioc {a b : ℕ} {s : Finset ℕ} (h : Finset.Ioc a b = s) :
    segIndices a b = s := by rw [segIndices_def, h]

private lemma costL2_pc_const {a b : ℕ} (hab : a < b) (c : ℝ)
    (hc : ∀ t, a < t → t ≤ b → piecewiseConstSignal t = c) :
    costL2 piecewiseConstSignal a b = 0 :=
  (costL2_eq_zero_iff_const _ hab).mpr fun s hs t ht ↦ by
    rw [mem_segIndices] at hs ht; exact (hc s hs.1 hs.2).trans (hc t ht.1 ht.2).symm

private lemma costL2_pc_02 : costL2 piecewiseConstSignal 0 2 = 0 :=
  costL2_pc_const (by omega) 0 fun _ _ h2 ↦ by simp [piecewiseConstSignal_def, h2]
private lemma costL2_pc_24 : costL2 piecewiseConstSignal 2 4 = 0 :=
  costL2_pc_const (by omega) 10 fun t h2 h4 ↦ by
    simp [piecewiseConstSignal_def, show ¬ t ≤ 2 by omega, h4]
private lemma costL2_pc_46 : costL2 piecewiseConstSignal 4 6 = 0 :=
  costL2_pc_const (by omega) 0 fun t h4 _ ↦ by
    simp [piecewiseConstSignal_def, show ¬ t ≤ 2 by omega, show ¬ t ≤ 4 by omega]

private lemma costL2_pc_pair_ge_50 {a b t : ℕ} (ha : a < t) (hb : t + 1 ≤ b) (ht : t = 2 ∨ t = 4) :
    50 ≤ costL2 piecewiseConstSignal a b := by
  rw [costL2_def]
  have hsub : {t, t + 1} ⊆ segIndices a b := fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> exact mem_segIndices.mpr ⟨by omega, by omega⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun u _ _ ↦ sq_nonneg (piecewiseConstSignal u - segMean piecewiseConstSignal a b))
  rw [Finset.sum_pair (by omega)] at hsum
  have h50 : (piecewiseConstSignal t - piecewiseConstSignal (t + 1)) ^ 2 / 2 = 50 := by
    rcases ht with rfl | rfl <;> (simp [piecewiseConstSignal_def]; norm_num)
  nlinarith [sq_nonneg (piecewiseConstSignal t + piecewiseConstSignal (t + 1) -
    2 * segMean piecewiseConstSignal a b)]

private lemma exists_seg_cover_pair {n : ℕ} (hn : 0 < n) (𝒯 : Segmentation n) {t : ℕ}
    (h1 : 1 ≤ t) (htn : t < n) (hnot : t ∉ 𝒯.pts) :
    ∃ p ∈ 𝒯.segments, p.1 < t ∧ t + 1 ≤ p.2 := by
  obtain ⟨p, ⟨hp, hpt1, hpt2⟩, _⟩ := 𝒯.segments_disjoint_cover hn t h1 (le_of_lt htn)
  have hne : p.2 ≠ t := fun heq ↦ by
    rw [Segmentation.segments_def] at hp
    have hmem_b : t ∈ 𝒯.boundaries := heq ▸ List.mem_of_mem_tail (List.of_mem_zip hp).2
    rw [Segmentation.boundaries_def] at hmem_b
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_sort] at hmem_b
    rcases hmem_b with (rfl | hpts) | rfl <;> first | omega | exact absurd hpts hnot
  exact ⟨p, hp, hpt1, by omega⟩

/-- The total $L_2$ cost of `piecewiseConstSignal` under `piecewiseConstSeg` vanishes. -/
theorem segCost_costL2_piecewiseConstSeg :
    segCost (costL2 piecewiseConstSignal) piecewiseConstSeg = 0 := by
  have heq : piecewiseConstSeg = ((Segmentation.empty 2).extend (by omega)
      (by omega : 2 < 4)).extend (by omega) (by omega : 4 < 6) := by
    ext x; simp [piecewiseConstSeg_pts, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [heq, segCost_extend, segCost_extend, segCost_empty, costL2_pc_02, costL2_pc_24, costL2_pc_46]
  ring

/-- Under linear penalty `β = 1`, `piecewiseConstSeg` achieves objective value `2`. -/
theorem penalizedObj_costL2_piecewiseConstSeg :
    penalizedObj (costL2 piecewiseConstSignal) 1 piecewiseConstSeg = 2 := by
  rw [penalizedObj_def, segCost_costL2_piecewiseConstSeg, piecewiseConstSeg_pts]; norm_num

/-- Any segmentation of `[0, 6]` different from `piecewiseConstSeg` has strictly greater penalized
$L_2$ objective at `β = 1`. -/
theorem lt_penalizedObj_costL2_piecewiseConstSignal {𝒯 : Segmentation 6}
    (hne : 𝒯 ≠ piecewiseConstSeg) :
    2 < penalizedObj (costL2 piecewiseConstSignal) 1 𝒯 := by
  have hnn : ∀ r ∈ 𝒯.segments.map (fun q ↦ costL2 piecewiseConstSignal q.1 q.2), 0 ≤ r := by
    rintro r hr; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr; exact costL2_nonneg _ q.1 q.2
  by_cases hcard : 3 ≤ 𝒯.pts.card
  · have hseg_nn : 0 ≤ segCost (costL2 piecewiseConstSignal) 𝒯 := by
      rw [segCost_def]; exact List.sum_nonneg hnn
    have hcard_r : (3 : ℝ) ≤ (𝒯.pts.card : ℝ) := by exact_mod_cast hcard
    rw [penalizedObj_def]; linarith
  · push Not at hcard
    have hnot : 2 ∉ 𝒯.pts ∨ 4 ∉ 𝒯.pts := by
      by_contra hall; push Not at hall
      have hsub : ({2, 4} : Finset ℕ) ⊆ 𝒯.pts := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx.elim (fun h ↦ h ▸ hall.1) (fun h ↦ h ▸ hall.2)
      have hcard_eq : ({2, 4} : Finset ℕ).card = 2 := by decide
      exact hne (Segmentation.ext
        (by rw [piecewiseConstSeg_pts, Finset.eq_of_subset_of_card_le hsub (by omega)]))
    obtain ⟨t, ht_eq, h1, h6, hnt⟩ : ∃ t, (t = 2 ∨ t = 4) ∧ 1 ≤ t ∧ t < 6 ∧ t ∉ 𝒯.pts := by
      rcases hnot with h2 | h4
      · exact ⟨2, Or.inl rfl, by omega, by omega, h2⟩
      · exact ⟨4, Or.inr rfl, by omega, by omega, h4⟩
    obtain ⟨p, hp_seg, hp1, hp2⟩ := exists_seg_cover_pair (by omega) 𝒯 h1 h6 hnt
    have hseg_ge : 50 ≤ segCost (costL2 piecewiseConstSignal) 𝒯 := by
      rw [segCost_def]
      exact le_trans (costL2_pc_pair_ge_50 hp1 hp2 ht_eq)
        (List.single_le_sum hnn _ (List.mem_map.mpr ⟨p, hp_seg, rfl⟩))
    rw [penalizedObj_def]; linarith [show (0 : ℝ) ≤ (𝒯.pts.card : ℝ) from Nat.cast_nonneg _]

/-- On `piecewiseConstSignal`, `optVal (costL2 piecewiseConstSignal) 1 6 = 2`. -/
theorem optVal_costL2_piecewiseConstSignal : optVal (costL2 piecewiseConstSignal) 1 6 = 2 := by
  refine le_antisymm (penalizedObj_costL2_piecewiseConstSeg ▸ optVal_le _ 1 piecewiseConstSeg) ?_
  obtain ⟨𝒯, h𝒯⟩ := exists_optimal_segmentation (costL2 piecewiseConstSignal) 1 6
  rw [← h𝒯]
  exact if heq : 𝒯 = piecewiseConstSeg then by rw [heq, penalizedObj_costL2_piecewiseConstSeg]
    else le_of_lt (lt_penalizedObj_costL2_piecewiseConstSignal heq)

/-- PELT exactness on `piecewiseConstSignal` evaluates to `2` at horizon `n = 6` and `β = 1`. -/
theorem peltDP_costL2_piecewiseConstSignal : peltDP (costL2 piecewiseConstSignal) 1 0 6 = 2 := by
  rw [peltDP_costL2_eq_optVal piecewiseConstSignal 1 (by omega), optVal_costL2_piecewiseConstSignal]

/-- `piecewiseConstSeg` is the unique minimizer of `penalizedObj (costL2 piecewiseConstSignal) 1`
on `Segmentation 6`. -/
theorem penalizedObj_costL2_piecewiseConstSignal_eq_optVal_iff (𝒯 : Segmentation 6) :
    penalizedObj (costL2 piecewiseConstSignal) 1 𝒯 =
        optVal (costL2 piecewiseConstSignal) 1 6 ↔ 𝒯 = piecewiseConstSeg := by
  rw [optVal_costL2_piecewiseConstSignal]
  exact ⟨fun h ↦ by_contra fun hne ↦ by linarith [lt_penalizedObj_costL2_piecewiseConstSignal hne],
    fun h ↦ h ▸ penalizedObj_costL2_piecewiseConstSeg⟩

private lemma winDiscrepancy_costL2_of_split_zero {y : ℕ → ℝ} {w t : ℕ}
    (hw : 0 < w) (hwt : w ≤ t) (hc1 : costL2 y (t - w) t = 0) (hc2 : costL2 y t (t + w) = 0) :
    winDiscrepancy (costL2 y) w t =
      (w : ℝ) / 2 * (segMean y (t - w) t - segMean y t (t + w)) ^ 2 := by
  have hsplit := costL2_split_eq y (a := t - w) (c := t) (b := t + w) (by omega) (by omega)
  have h1 : ((t - (t - w) : ℕ) : ℝ) = w := by exact_mod_cast (by omega : t - (t - w) = w)
  have h2 : ((t + w - t : ℕ) : ℝ) = w := by exact_mod_cast (by omega : t + w - t = w)
  have h3 : ((t + w - (t - w) : ℕ) : ℝ) = 2 * w := by
    exact_mod_cast (by omega : t + w - (t - w) = 2 * w)
  rw [winDiscrepancy_def, hsplit, hc1, hc2, h1, h2, h3]; field_simp [Nat.cast_ne_zero.mpr hw.ne']
  ring

private lemma segMean_pc_24 : segMean piecewiseConstSignal 2 4 = 10 := by
  rw [segMean_apply, segIndices_eq_of_ioc (by decide : Finset.Ioc 2 4 = {3, 4})]
  simp [piecewiseConstSignal_def]

/-- `winDiscrepancy (costL2 piecewiseConstSignal) 2 2 = 100` at the first change point `t = 2`. -/
theorem winDiscrepancy_costL2_piecewiseConstSignal_two :
    winDiscrepancy (costL2 piecewiseConstSignal) 2 2 = 100 := by
  have hdisc := winDiscrepancy_costL2_of_split_zero (y := piecewiseConstSignal) (w := 2) (t := 2)
    (by omega) (by omega) costL2_pc_02 costL2_pc_24
  have hm02 : segMean piecewiseConstSignal 0 2 = 0 := by
    rw [segMean_apply, segIndices_eq_of_ioc (by decide : Finset.Ioc 0 2 = {1, 2})]
    simp [piecewiseConstSignal_def]
  rw [hdisc, show (2 - 2 : ℕ) = 0 from rfl, show (2 + 2 : ℕ) = 4 from rfl, hm02, segMean_pc_24]
  norm_num

/-- `winDiscrepancy (costL2 piecewiseConstSignal) 2 4 = 100` at the second change point `t = 4`. -/
theorem winDiscrepancy_costL2_piecewiseConstSignal_four :
    winDiscrepancy (costL2 piecewiseConstSignal) 2 4 = 100 := by
  have hdisc := winDiscrepancy_costL2_of_split_zero (y := piecewiseConstSignal) (w := 2) (t := 4)
    (by omega) (by omega) costL2_pc_24 costL2_pc_46
  have hm46 : segMean piecewiseConstSignal 4 6 = 0 := by
    rw [segMean_apply, segIndices_eq_of_ioc (by decide : Finset.Ioc 4 6 = {5, 6})]
    simp [piecewiseConstSignal_def]
  rw [hdisc, show (4 - 2 : ℕ) = 2 from rfl, show (4 + 2 : ℕ) = 6 from rfl, segMean_pc_24, hm46]
  norm_num

private lemma winDiscrepancy_pc_three_lt :
    winDiscrepancy (costL2 piecewiseConstSignal) 2 3 < 100 := by
  rw [winDiscrepancy_def]
  have h1 := costL2_le_sum_sq_sub_const piecewiseConstSignal 1 5 5
  rw [segIndices_eq_of_ioc (by decide : Finset.Ioc 1 5 = {2, 3, 4, 5})] at h1
  simp [piecewiseConstSignal_def] at h1
  have h13 := costL2_pc_pair_ge_50 (a := 1) (b := 3) (by omega) (by omega) (Or.inl rfl)
  have h35 := costL2_pc_pair_ge_50 (a := 3) (b := 5) (by omega) (by omega) (Or.inr rfl)
  rw [show (3 - 2 : ℕ) = 1 from rfl, show (3 + 2 : ℕ) = 5 from rfl]; linarith

private lemma winDiscrepancy_pc_le_sum {t : ℕ} (μ : ℝ) {s : Finset ℕ}
    (hs : Finset.Ioc (t - 2) (t + 2) = s) :
    winDiscrepancy (costL2 piecewiseConstSignal) 2 t ≤
      ∑ u ∈ s, (piecewiseConstSignal u - μ) ^ 2 := by
  rw [winDiscrepancy_def]
  have h1 := costL2_le_sum_sq_sub_const piecewiseConstSignal (t - 2) (t + 2) μ
  rw [segIndices_eq_of_ioc hs] at h1
  linarith [costL2_nonneg piecewiseConstSignal (t - 2) t,
    costL2_nonneg piecewiseConstSignal t (t + 2)]

/-- `t = 2` is a strict thresholded local peak (threshold `0`, radius `2`) of `winDiscrepancy`. -/
theorem isStrictThresholdPeak_winDiscrepancy_piecewiseConstSignal_two :
    IsStrictThresholdPeak (winDiscrepancy (costL2 piecewiseConstSignal) 2) 0 2 2 := by
  rw [isStrictThresholdPeak_iff, winDiscrepancy_costL2_piecewiseConstSignal_two]
  refine ⟨by norm_num, fun s _ _ ↦ ?_⟩
  rcases (by omega : s = 1 ∨ s = 3) with rfl | rfl
  · have hle := winDiscrepancy_pc_le_sum (t := 1) 3
      (by decide : Finset.Ioc (1 - 2) (1 + 2) = {1, 2, 3})
    simp [piecewiseConstSignal_def] at hle; linarith
  · exact winDiscrepancy_pc_three_lt

/-- `t = 4` is a strict thresholded local peak (threshold `0`, radius `2`) of `winDiscrepancy`. -/
theorem isStrictThresholdPeak_winDiscrepancy_piecewiseConstSignal_four :
    IsStrictThresholdPeak (winDiscrepancy (costL2 piecewiseConstSignal) 2) 0 2 4 := by
  rw [isStrictThresholdPeak_iff, winDiscrepancy_costL2_piecewiseConstSignal_four]
  refine ⟨by norm_num, fun s _ _ ↦ ?_⟩
  rcases (by omega : s = 3 ∨ s = 5) with rfl | rfl
  · exact winDiscrepancy_pc_three_lt
  · have hle := winDiscrepancy_pc_le_sum (t := 5) 2
      (by decide : Finset.Ioc (5 - 2) (5 + 2) = {4, 5, 6, 7})
    simp [piecewiseConstSignal_def] at hle; linarith

/-- All six evaluation metrics on `piecewiseConstSeg.pts` vs. `{2, 4}` equal `(0,0,1,1,1,1)`. -/
theorem piecewiseConstSeg_perfect_metrics {ε : ℝ} (hε : 0 < ε) :
    annotationError piecewiseConstSeg.pts {2, 4} = 0 ∧
      meantimeError piecewiseConstSeg.pts {2, 4} = 0 ∧
      precision ε piecewiseConstSeg.pts {2, 4} = 1 ∧
      recallScore ε piecewiseConstSeg.pts {2, 4} = 1 ∧
      f1Score (precision ε piecewiseConstSeg.pts {2, 4})
        (recallScore ε piecewiseConstSeg.pts {2, 4}) = 1 ∧
      randIndex 6 piecewiseConstSeg.pts {2, 4} = 1 :=
  piecewiseConstSeg_pts ▸ perfect_prediction_metrics (T := 6) (𝒯 := {2, 4}) (by omega) (by simp) hε

/-! ### Section 3: Piecewise-Linear 2-Segment Witness (`n = 6`, `τ = 3`) -/

/-- Piecewise-linear witness on `[0, 6]` with slope `+1` on `(0, 3]` and `-1` on `(3, 6]`. -/
@[expose] def piecewiseLinearSignal (t : ℕ) : ℝ := if t ≤ 3 then (t : ℝ) else 6 - (t : ℝ)
lemma piecewiseLinearSignal_def (t : ℕ) :
    piecewiseLinearSignal t = if t ≤ 3 then (t : ℝ) else 6 - (t : ℝ) := rfl

/-- On `(0, 3]`, `costLinReg` vanishes identically for `piecewiseLinearSignal`. -/
theorem costLinReg_piecewiseLinearSignal_left :
    costLinReg piecewiseLinearSignal (fun t (_ : Fin 1) ↦ (t : ℝ)) 0 3 = 0 :=
  costLinReg_eq_zero_of_affine piecewiseLinearSignal (fun t (_ : Fin 1) ↦ (t : ℝ)) 0 3 0
    (fun _ ↦ 1) fun t ht ↦ by rw [mem_segIndices] at ht; simp [piecewiseLinearSignal_def, ht.2]
/-- On `(3, 6]`, `costLinReg` vanishes identically for `piecewiseLinearSignal`. -/
theorem costLinReg_piecewiseLinearSignal_right :
    costLinReg piecewiseLinearSignal (fun t (_ : Fin 1) ↦ (t : ℝ)) 3 6 = 0 :=
  costLinReg_eq_zero_of_affine piecewiseLinearSignal (fun t (_ : Fin 1) ↦ (t : ℝ)) 3 6 6
    (fun _ ↦ -1) fun t ht ↦ by
      rw [mem_segIndices] at ht; simp [piecewiseLinearSignal_def, show ¬ t ≤ 3 by omega]; ring

/-- On the pooled interval `(0, 6]`, `costLinReg` of `piecewiseLinearSignal` is positive. -/
theorem costLinReg_piecewiseLinearSignal_pos :
    0 < costLinReg piecewiseLinearSignal (fun t (_ : Fin 1) ↦ (t : ℝ)) 0 6 := by
  let x : ℕ → Fin 1 → ℝ := fun t _ ↦ (t : ℝ)
  have hbound : (8 / 3 : ℝ) ≤ costLinReg piecewiseLinearSignal x 0 6 := by
    rw [costLinReg_def]; refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩; dsimp only
    rw [linearRegObj_def, segIndices_eq_of_ioc (by decide : Finset.Ioc 0 6 = {1, 2, 3, 4, 5, 6})]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Fin.sum_univ_one,
      x, piecewiseLinearSignal_def]
    norm_num
    set r1 := 1 - (θ.1 + θ.2 0 * 1); set r3 := 3 - (θ.1 + θ.2 0 * 3)
    set r5 := 1 - (θ.1 + θ.2 0 * 5)
    have hid : 6 * (r1 ^ 2 + r3 ^ 2 + r5 ^ 2) - (r1 - 2 * r3 + r5) ^ 2 =
        (2 * r1 + r3) ^ 2 + (r1 - r5) ^ 2 + (r3 + 2 * r5) ^ 2 := by ring
    rw [show r1 - 2 * r3 + r5 = -4 by dsimp [r1, r3, r5]; ring] at hid
    nlinarith [sq_nonneg (2 * r1 + r3), sq_nonneg (r1 - r5), sq_nonneg (r3 + 2 * r5),
      sq_nonneg (2 - (θ.1 + θ.2 0 * 2)), sq_nonneg (2 - (θ.1 + θ.2 0 * 4)),
      sq_nonneg (-(θ.1 + θ.2 0 * 6))]
  linarith

/-- At `τ = 3` with `w = 3`, `winDiscrepancy` for `costLinReg` on `piecewiseLinearSignal` > 0. -/
theorem winDiscrepancy_costLinReg_piecewiseLinearSignal_pos :
    0 < winDiscrepancy (costLinReg piecewiseLinearSignal (fun t (_ : Fin 1) ↦ (t : ℝ))) 3 3 := by
  rw [winDiscrepancy_def, show (3 - 3 : ℕ) = 0 from rfl, show (3 + 3 : ℕ) = 6 from rfl,
    costLinReg_piecewiseLinearSignal_left, costLinReg_piecewiseLinearSignal_right]
  linarith [costLinReg_piecewiseLinearSignal_pos]

private lemma costL2_pos_of_ne (y : ℕ → ℝ) {a b : ℕ} (s t : ℕ)
    (hs : s ∈ segIndices a b) (ht : t ∈ segIndices a b) (hne : y s ≠ y t) :
    0 < costL2 y a b := by
  have hab : a < b := by rw [mem_segIndices] at hs; omega
  exact lt_of_le_of_ne (costL2_nonneg y a b) fun h0 ↦
    hne ((costL2_eq_zero_iff_const y hab).mp h0.symm s hs t ht)

/-- By contrast, `costL2` is strictly positive on the left linear segment `(0, 3]`. -/
theorem costL2_piecewiseLinearSignal_left_pos : 0 < costL2 piecewiseLinearSignal 0 3 :=
  costL2_pos_of_ne piecewiseLinearSignal 1 2 (mem_segIndices.mpr ⟨by omega, by omega⟩)
    (mem_segIndices.mpr ⟨by omega, by omega⟩) (by simp [piecewiseLinearSignal_def])
/-- Similarly, `costL2` is strictly positive on the right linear segment `(3, 6]`. -/
theorem costL2_piecewiseLinearSignal_right_pos : 0 < costL2 piecewiseLinearSignal 3 6 :=
  costL2_pos_of_ne piecewiseLinearSignal 4 5 (mem_segIndices.mpr ⟨by omega, by omega⟩)
    (mem_segIndices.mpr ⟨by omega, by omega⟩) (by simp [piecewiseLinearSignal_def])

/-! ### Section 4: Constant-Mean, Changing-Variance Witness (`n = 8`, `τ = 4`) -/

/-- Two-segment signal on `[0, 8]` with zero mean on `(0, 4]` (variance `1`) and `(4, 8]`
(variance `16`). -/
@[expose] def changingVarSignal (t : ℕ) : ℝ :=
  if t ≤ 4 then (if t % 2 = 0 then 1 else -1) else (if t % 2 = 0 then 4 else -4)
lemma changingVarSignal_def (t : ℕ) :
    changingVarSignal t =
      if t ≤ 4 then (if t % 2 = 0 then 1 else -1) else (if t % 2 = 0 then 4 else -4) := rfl

/-- The empirical mean of `changingVarSignal` on `(0, 4]` equals `0`. -/
theorem segMean_changingVarSignal_left : segMean changingVarSignal 0 4 = 0 := by
  rw [segMean_apply, segIndices_eq_of_ioc (by decide : Finset.Ioc 0 4 = {1, 2, 3, 4})]
  simp [changingVarSignal_def]
/-- The empirical mean of `changingVarSignal` on `(4, 8]` equals `0`. -/
theorem segMean_changingVarSignal_right : segMean changingVarSignal 4 8 = 0 := by
  rw [segMean_apply, segIndices_eq_of_ioc (by decide : Finset.Ioc 4 8 = {5, 6, 7, 8})]
  simp [changingVarSignal_def]
/-- The empirical variance of `changingVarSignal` on `(0, 4]` equals `1`. -/
theorem segVar_changingVarSignal_left : segVar changingVarSignal 0 4 = 1 := by
  rw [segVar_def, costL2_def, segMean_changingVarSignal_left,
    segIndices_eq_of_ioc (by decide : Finset.Ioc 0 4 = {1, 2, 3, 4})]
  simp [changingVarSignal_def]; norm_num
/-- The empirical variance of `changingVarSignal` on `(4, 8]` equals `16`. -/
theorem segVar_changingVarSignal_right : segVar changingVarSignal 4 8 = 16 := by
  rw [segVar_def, costL2_def, segMean_changingVarSignal_right,
    segIndices_eq_of_ioc (by decide : Finset.Ioc 4 8 = {5, 6, 7, 8})]
  simp [changingVarSignal_def]; norm_num

/-- Because both segments share zero mean, `winDiscrepancy (costL2 changingVarSignal) 4 4 = 0`. -/
theorem winDiscrepancy_costL2_changingVarSignal :
    winDiscrepancy (costL2 changingVarSignal) 4 4 = 0 :=
  winDiscrepancy_costL2_eq_zero_of_eq_segMean changingVarSignal (by omega) (by omega)
    (by rw [show (4 - 4 : ℕ) = 0 from rfl, show (4 + 4 : ℕ) = 8 from rfl,
      segMean_changingVarSignal_left, segMean_changingVarSignal_right])

/-- By contrast, `costNormal` strictly detects the variance jump from `1` to `16` at `τ = 4`. -/
theorem winDiscrepancy_costNormal_changingVarSignal_pos :
    0 < winDiscrepancy (costNormal changingVarSignal) 4 4 :=
  winDiscrepancy_costNormal_pos_of_ne_segVar changingVarSignal (by omega) (by omega)
    (by rw [show (4 - 4 : ℕ) = 0 from rfl, segVar_changingVarSignal_left]; norm_num)
    (by rw [show (4 + 4 : ℕ) = 8 from rfl, segVar_changingVarSignal_right]; norm_num)
    (by rw [show (4 - 4 : ℕ) = 0 from rfl, show (4 + 4 : ℕ) = 8 from rfl,
      segVar_changingVarSignal_left, segVar_changingVarSignal_right]; norm_num)

/-! ### Section 5: Bayesian Gaussian-Kernel Multi-Change-Point Witness (`n = 4, k = 2`) -/

/-- Marginal segment likelihood `P(t, s)` for the Gaussian kernel `exp(-(x - θ)^2 / 2)`
integrated against Lebesgue measure `volume` on `ℝ`. -/
@[expose] noncomputable def gaussianSegLikelihood (y : ℕ → ℝ) (t s : ℕ) : ℝ :=
  segLikelihood (fun x θ ↦ Real.exp (-(x - θ) ^ 2 / 2)) volume y t s
lemma gaussianSegLikelihood_def (y : ℕ → ℝ) (t s : ℕ) :
    gaussianSegLikelihood y t s =
      segLikelihood (fun x θ ↦ Real.exp (-(x - θ) ^ 2 / 2)) volume y t s := rfl

private lemma backwardQRem_pos_of_le {P π_step : ℕ → ℕ → ℝ}
    (hP : ∀ t s, t ≤ s → 0 < P t s) (hπ : ∀ t s, 0 < π_step t s)
    {n r i : ℕ} (hir : i + r ≤ n) : 0 < backwardQRem P π_step n r i := by
  induction r generalizing i with
  | zero => rw [backwardQRem_zero]; exact hP i n (by omega)
  | succ r ih =>
    rw [backwardQRem_succ]
    refine Finset.sum_pos (fun s hs ↦ ?_) ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hsm := Finset.mem_Icc.mp hs
    exact mul_pos (mul_pos (hP i s hsm.1) (ih (by omega))) (hπ i s)

private lemma gaussianSegLikelihood_pos (y : ℕ → ℝ) {t s : ℕ} (hts : t ≤ s) :
    0 < gaussianSegLikelihood y t s := by
  rw [gaussianSegLikelihood_def]; exact segLikelihood_gaussianKernel_pos y hts

private lemma bayesian_gaussian_backwardQ_pos (m i : ℕ) (hmi : i + (2 - m) ≤ 4) :
    0 < backwardQ (gaussianSegLikelihood piecewiseConstSignal) (fun _ _ ↦ 1 / 4) 4 2 m i := by
  rw [backwardQ_def]
  exact backwardQRem_pos_of_le (fun _ _ hts ↦ gaussianSegLikelihood_pos piecewiseConstSignal hts)
    (fun _ _ ↦ by norm_num) hmi

/-- On `piecewiseConstSignal` with `n = 4, k = 2`, constant prior `1 / 4`, and Gaussian observation
kernel, Fearnhead's normalizing constant `backwardQ0` is strictly positive. -/
theorem bayesian_gaussian_backwardQ0_pos :
    0 < backwardQ0 (gaussianSegLikelihood piecewiseConstSignal)
      (fun _ ↦ 1 / 4) (fun _ _ ↦ 1 / 4) 4 2 := by
  rw [backwardQ0_of_ne_zero _ _ _ 4 (by omega)]
  refine Finset.sum_pos (fun s hs ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hsm := Finset.mem_Icc.mp hs
  exact mul_pos (mul_pos (gaussianSegLikelihood_pos piecewiseConstSignal hsm.1)
    (bayesian_gaussian_backwardQ_pos 1 (s + 1) (by omega))) (by norm_num)

/-- The factorized joint posterior over all valid 2-change-point chains in `[1, 3]` sums to `1`. -/
theorem bayesian_gaussian_sum_jointPost_eq_one :
    ∑ L ∈ validChains 1 4 2,
      jointPostFactorized (gaussianSegLikelihood piecewiseConstSignal)
        (fun _ ↦ 1 / 4) (fun _ _ ↦ 1 / 4) 4 2 L = 1 :=
  sum_jointPost_eq_one _ _ _ bayesian_gaussian_backwardQ0_pos.ne'
    fun m i _ _ hmi ↦ (bayesian_gaussian_backwardQ_pos m i hmi).ne'

/-- Exact posterior factorization on `[1, 2]`: `jointPostFactorized = chainWeight / backwardQ0`. -/
theorem bayesian_gaussian_jointPost_factorized :
    jointPostFactorized (gaussianSegLikelihood piecewiseConstSignal)
        (fun _ ↦ 1 / 4) (fun _ _ ↦ 1 / 4) 4 2 [1, 2] =
      chainWeight (gaussianSegLikelihood piecewiseConstSignal)
          (fun _ ↦ 1 / 4) (fun _ _ ↦ 1 / 4) 4 [1, 2] /
        backwardQ0 (gaussianSegLikelihood piecewiseConstSignal)
          (fun _ ↦ 1 / 4) (fun _ _ ↦ 1 / 4) 4 2 := by
  have hmem : [1, 2] ∈ validChains 1 4 2 := (mem_validChains_iff le_rfl).mpr
    ⟨rfl, by decide, fun s hs ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> omega⟩
  exact jointPostFactorized_eq_chainWeight_div_backwardQ0 _ _ _ hmem
    bayesian_gaussian_backwardQ0_pos.ne'
    fun m i _ _ hmi ↦ (bayesian_gaussian_backwardQ_pos m i hmi).ne'

/-! ### Section 6: Multi-Variable Signal Aggregation (PRONTO §3.2) -/

/-- Aggregated change-point set obtained by taking the union across univariate process variables. -/
@[expose] def aggregateChangePoints (S : Finset (Finset ℕ)) : Finset ℕ := S.biUnion id
lemma aggregateChangePoints_def (S : Finset (Finset ℕ)) :
    aggregateChangePoints S = S.biUnion id := rfl

@[simp, grind =]
lemma mem_aggregateChangePoints {S : Finset (Finset ℕ)} {τ : ℕ} :
    τ ∈ aggregateChangePoints S ↔ ∃ s ∈ S, τ ∈ s := by simp [aggregateChangePoints_def]

/-- Aggregating univariate change points across process variables cannot decrease recall relative
to any individual variable `s ∈ S`. -/
theorem recallScore_le_aggregateChangePoints (ε : ℝ) {S : Finset (Finset ℕ)}
    {s : Finset ℕ} (hs : s ∈ S) (T_star : Finset ℕ) :
    recallScore ε s T_star ≤ recallScore ε (aggregateChangePoints S) T_star := by
  have hsub : truePositives ε s T_star ⊆ truePositives ε (aggregateChangePoints S) T_star :=
    fun τ hτ ↦ mem_truePositives.mpr <| let ⟨hmem, τ_h, hτ_h, hd⟩ := mem_truePositives.mp hτ
      ⟨hmem, τ_h, mem_aggregateChangePoints.mpr ⟨s, hs, hτ_h⟩, hd⟩
  rw [recallScore_def, recallScore_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)

end ChangePoint

end Papers.arxiv_2106_09691
