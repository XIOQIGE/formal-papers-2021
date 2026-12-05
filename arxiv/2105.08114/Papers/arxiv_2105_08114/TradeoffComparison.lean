module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Woo Tak, Sang-Hyo Kim, Yongjune Kim,
   Jong-Seon No, "Weakly Private Information Retrieval Under R\'enyi Divergence",
   arXiv:2105.08114 (v1), https://arxiv.org/abs/2105.08114. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08114.AlternativeScheme
public import Papers.arxiv_2105_08114.SymmetricTradeoff

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Tradeoff Monotonicity and Comparison Between Alternative and Symmetric TSC PIR Schemes

Strict monotonicity of optimal Rényi leakage and maximal leakage with respect to target download
cost $D$ and low-cost option probability $\tau_1$, low-download-cost superiority of the
alternative PIR scheme over `symmetricTSCProtocol` across unnormalized Rényi divergence,
normalized Rényi divergence $\bar{\rho}_\alpha$, and maximal leakage $\mathcal{L}$, and strict
monotonicity in message length $L$ (`arXiv:2105.08114v1`, Section III.D, Figures 2–3, and
Section IV.C, Figures 4–6), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_08114.twoLevelLowProb_strictAnti_D`,
  `Papers.arxiv_2105_08114.twoLevelOptimalLeakage_strictAnti_D`,
  `Papers.arxiv_2105_08114.twoLevel_cost_strictAnti_lowProb`,
  `Papers.arxiv_2105_08114.twoLevelOptimalLeakage_strictMono_lowProb`: strict tradeoff
  monotonicity with respect to download cost $D \in [1, D_{\mathrm{unif}}]$ and low-cost option
  probability $\tau_1 \in [M^{-1}, N^{-1}]$.
- `Papers.arxiv_2105_08114.tsc_tradeoff_strictAnti_D`,
  `Papers.arxiv_2105_08114.tsc_maximalLeakage_strictAnti_D`,
  `Papers.arxiv_2105_08114.alt_tradeoff_strictAnti_D`,
  `Papers.arxiv_2105_08114.alt_maximalLeakage_strictAnti_D`: scheme-level monotonicity in $D$ for
  both Rényi leakage and maximal leakage.
- `Papers.arxiv_2105_08114.alt_lt_tsc_renyiLeakage_at_one_ofReal`,
  `Papers.arxiv_2105_08114.alt_lt_tsc_renyiLeakage_at_one_top`,
  `Papers.arxiv_2105_08114.alt_lt_tsc_normalizedRenyiLeakage_at_one_ofReal`,
  `Papers.arxiv_2105_08114.alt_lt_tsc_normalizedRenyiLeakage_at_one_top`,
  `Papers.arxiv_2105_08114.alt_lt_tsc_maximalLeakage_at_one`: strict $D = 1$ superiority of the
  alternative scheme over `symmetricTSCProtocol`.
- `Papers.arxiv_2105_08114.alt_lt_tsc_renyiLeakage_near_one_ofReal`,
  `Papers.arxiv_2105_08114.alt_lt_tsc_renyiLeakage_near_one_top`,
  `Papers.arxiv_2105_08114.alt_lt_tsc_normalizedRenyiLeakage_near_one_ofReal`,
  `Papers.arxiv_2105_08114.alt_lt_tsc_normalizedRenyiLeakage_near_one_top`,
  `Papers.arxiv_2105_08114.alt_lt_tsc_maximalLeakage_near_one`: existence of a nontrivial
  low-download-cost interval $[1, 1 + \delta) \subseteq [1, 1 / C)$ where the alternative scheme
  strictly outperforms `symmetricTSCProtocol`.
- `Papers.arxiv_2105_08114.alt_renyiLeakage_at_one_strictMono_L_ofReal`,
  `Papers.arxiv_2105_08114.alt_renyiLeakage_at_one_strictMono_L_top`,
  `Papers.arxiv_2105_08114.alt_normalizedRenyiLeakage_at_one_strictMono_L_ofReal`,
  `Papers.arxiv_2105_08114.alt_normalizedRenyiLeakage_at_one_strictMono_L_top`,
  `Papers.arxiv_2105_08114.alt_maximalLeakage_at_one_strictMono_L`,
  `Papers.arxiv_2105_08114.alt_lt_alt_renyiLeakage_near_one_ofReal`,
  `Papers.arxiv_2105_08114.alt_lt_alt_normalizedRenyiLeakage_near_one_ofReal`: strict
  monotonicity and low-download-cost superiority with respect to shorter message length $L_1 < L_2$.

## Source correspondence

In `PIR.tex` (`arXiv:2105.08114v1`):
- Section III.D (`\label{graphN34K2}`, `PIR.tex:1006–1055`):
  `twoLevelLowProb_strictAnti_D`, `twoLevelOptimalLeakage_strictAnti_D`,
  `twoLevel_cost_strictAnti_lowProb`, `twoLevelOptimalLeakage_strictMono_lowProb`,
  `tsc_tradeoff_strictAnti_D`, `tsc_maximalLeakage_strictAnti_D`.
- Section IV.C (`\label{graphN3K2_alt_nor}`, `PIR.tex:1323–1388`):
  `alt_lt_tsc_renyiLeakage_*`, `alt_lt_tsc_normalizedRenyiLeakage_*`,
  `alt_lt_tsc_maximalLeakage_*`, `alt_*_strictMono_L_*`, `alt_lt_alt_*_near_one_ofReal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_08114

/-! ### Monotonicity of optimal tradeoffs in download cost and low-cost probability -/

/-- The optimal low-cost block probability $\tau_1(D) = \frac{1 - L (D - 1)}{N}$ is strictly
decreasing in $D$ for $N > 0$ and $L \ge 1$. -/
theorem twoLevelLowProb_strictAnti_D {N L : ℕ} (hN : 0 < N) (hL : 1 ≤ L) {D₁ D₂ : ℝ}
    (hD : D₁ < D₂) :
    twoLevelLowProb N L D₂ < twoLevelLowProb N L D₁ := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hLpos : (0 : ℝ) < L := by positivity
  rw [twoLevelLowProb_def, twoLevelLowProb_def]
  exact div_lt_div_of_pos_right (by nlinarith) hNpos

/-- Across $1 \le D \le D_{\mathrm{unif}}$, the low-cost block probability $\tau_1(D)$ ranges
over $[M^{-1}, N^{-1}]$, attaining $N^{-1}$ at $D = 1$ and $M^{-1}$ at $D = D_{\mathrm{unif}}$. -/
theorem twoLevelLowProb_mem_Icc {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L) {D : ℝ}
    (hD₁ : 1 ≤ D) (hDu : D ≤ twoLevelUnifCost N M L) :
    (M : ℝ)⁻¹ ≤ twoLevelLowProb N L D ∧ twoLevelLowProb N L D ≤ (N : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hLpos : (0 : ℝ) < L := by positivity
  constructor
  · rw [← twoLevelLowProb_twoLevelUnifCost hN hNM hL, twoLevelLowProb_def, twoLevelLowProb_def]
    exact div_le_div_of_nonneg_right (by nlinarith) hNpos.le
  · rw [twoLevelLowProb_def]
    exact (div_le_iff₀ hNpos).2 (by
      rw [inv_mul_cancel₀ hNpos.ne']
      nlinarith [mul_nonneg hLpos.le (sub_nonneg.2 hD₁)])

/-- Given low-cost block probability $\tau_1 \in [M^{-1}, N^{-1}]$, the corresponding normalized
download cost $D(\tau_1) = 1 + (1 - N \tau_1) / L$ lies in $[1, D_{\mathrm{unif}}]$, recovers
`twoLevelLowProb N L (D(τ₁)) = τ₁`, and strictly decreases as $\tau_1$ increases. -/
theorem twoLevel_cost_strictAnti_lowProb {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L) :
    (∀ τ₁ : ℝ, (M : ℝ)⁻¹ ≤ τ₁ → τ₁ ≤ (N : ℝ)⁻¹ →
      1 ≤ 1 + (1 - (N : ℝ) * τ₁) / (L : ℝ) ∧
      1 + (1 - (N : ℝ) * τ₁) / (L : ℝ) ≤ twoLevelUnifCost N M L ∧
      twoLevelLowProb N L (1 + (1 - (N : ℝ) * τ₁) / (L : ℝ)) = τ₁) ∧
    ∀ {τ₁ τ₁' : ℝ}, τ₁ < τ₁' →
      1 + (1 - (N : ℝ) * τ₁') / (L : ℝ) < 1 + (1 - (N : ℝ) * τ₁) / (L : ℝ) := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hN.trans hNM
  have hLpos : (0 : ℝ) < L := by positivity
  refine ⟨fun τ₁ hτM hτN ↦ ⟨?_, ?_, ?_⟩, fun {τ₁ τ₁'} hlt ↦ ?_⟩
  · have hNτ : (N : ℝ) * τ₁ ≤ 1 := by
      calc (N : ℝ) * τ₁ ≤ (N : ℝ) * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hτN hNpos.le
        _ = 1 := mul_inv_cancel₀ hNpos.ne'
    linarith [div_nonneg (sub_nonneg.2 hNτ) hLpos.le]
  · rw [twoLevelUnifCost_def]
    have hMτ : (N : ℝ) / (M : ℝ) ≤ (N : ℝ) * τ₁ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hτM hNpos.le
    linarith [div_le_div_of_nonneg_right (sub_le_sub_left hMτ 1) hLpos.le]
  · rw [twoLevelLowProb_def]
    field_simp [hNpos.ne', hLpos.ne']
    ring
  · have hsub : 1 - (N : ℝ) * τ₁' < 1 - (N : ℝ) * τ₁ := by nlinarith
    linarith [div_lt_div_of_pos_right hsub hLpos]

private lemma strictConvexOn_neg_rpow' {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    StrictConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ -x ^ α) := by
  have hc := Real.strictConcaveOn_rpow hα₀ hα₁
  refine ⟨hc.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := hc.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith

private lemma sum_strictConvexOn_uniform_lt {M : ℕ} (hM : 0 < M) {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ici 0) f) {p : PMF (Fin M)}
    (hne : p ≠ uniformFinPMF M hM) :
    ∑ _m : Fin M, f ((M : ℝ)⁻¹) < ∑ m : Fin M, f (p m).toReal := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  let w : Fin M → ℝ := fun _ ↦ (M : ℝ)⁻¹
  have hw_pos : ∀ m ∈ (Finset.univ : Finset (Fin M)), 0 < w m := fun _ _ ↦ inv_pos.2 hMpos
  have hw_sum : ∑ m : Fin M, w m = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hMne]
  have hw_x : ∑ m : Fin M, w m • (p m).toReal = (M : ℝ)⁻¹ := by
    simp [w, smul_eq_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one p]
  have hw_f : ∑ m : Fin M, w m • f (p m).toReal = (M : ℝ)⁻¹ * ∑ m : Fin M, f (p m).toReal := by
    simp [w, smul_eq_mul, ← Finset.mul_sum]
  have hx : ∀ m ∈ (Finset.univ : Finset (Fin M)), (p m).toReal ∈ Set.Ici (0 : ℝ) :=
    fun _ _ ↦ ENNReal.toReal_nonneg
  have hle : f ((M : ℝ)⁻¹) ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, f (p m).toReal := by
    have hj := hf.convexOn.map_sum_le (fun m hm ↦ (hw_pos m hm).le) hw_sum hx
    rwa [hw_x, hw_f] at hj
  have hlt : f ((M : ℝ)⁻¹) < (M : ℝ)⁻¹ * ∑ m : Fin M, f (p m).toReal := by
    refine lt_of_le_of_ne hle fun hEq ↦ hne ?_
    have heq_iff := hf.map_sum_eq_iff hw_pos hw_sum hx
    rw [hw_x, hw_f] at heq_iff
    have hall := heq_iff.1 hEq
    ext m
    rw [← ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top m) ((uniformFinPMF M hM).apply_ne_top m),
      uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact hall m (Finset.mem_univ m)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (M : ℝ) * f ((M : ℝ)⁻¹)
      < (M : ℝ) * ((M : ℝ)⁻¹ * ∑ m : Fin M, f (p m).toReal) := mul_lt_mul_of_pos_left hlt hMpos
    _ = ∑ m : Fin M, f (p m).toReal := mul_inv_cancel_left₀ hMne _

private lemma sum_twoLevelPMF_strictConvexOn_lt {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {D₁ D₂ : ℝ} (hD₁ : 1 ≤ D₁) (hDlt : D₁ < D₂)
    (hDu : D₂ ≤ twoLevelUnifCost N M L) {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f) :
    let hD₁₂ : D₁ ≤ 1 + (L : ℝ)⁻¹ :=
      hDlt.le.trans (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le)
    let hD₂₁ : 1 ≤ D₂ := hD₁.trans hDlt.le
    let hD₂₂ : D₂ ≤ 1 + (L : ℝ)⁻¹ := hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le
    ∑ m : Fin M, f (twoLevelPMF N M L hN hNM hL D₂ hD₂₁ hD₂₂ m).toReal <
      ∑ m : Fin M, f (twoLevelPMF N M L hN hNM hL D₁ hD₁ hD₁₂ m).toReal := by
  intro hD₁₂ hD₂₁ hD₂₂
  have hM : 0 < M := hN.trans hNM
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hMN : 0 < M - N := by omega
  have hMNne : ((M - N : ℕ) : ℝ) ≠ 0 := by positivity
  let D_u := twoLevelUnifCost N M L
  let p₁ := twoLevelPMF N M L hN hNM hL D₁ hD₁ hD₁₂
  let p₂ := twoLevelPMF N M L hN hNM hL D₂ hD₂₁ hD₂₂
  have hDu_diff : 0 < D_u - D₁ := sub_pos.2 (hDlt.trans_le hDu)
  let t : ℝ := (D_u - D₂) / (D_u - D₁)
  have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.2 hDu) hDu_diff.le
  have h1t_pos : 0 < 1 - t := by
    have : 1 - t = (D₂ - D₁) / (D_u - D₁) := by dsimp [t]; field_simp [hDu_diff.ne']; ring
    rw [this]; exact div_pos (sub_pos.2 hDlt) hDu_diff
  have hD₂_comb : D₂ = t * D₁ + (1 - t) * D_u := by
    dsimp [t]; field_simp [hDu_diff.ne']; ring
  have hpoint : ∀ m : Fin M,
      (p₂ m).toReal = t * (p₁ m).toReal + (1 - t) * (M : ℝ)⁻¹ := fun m ↦ by
    rw [toReal_twoLevelPMF_apply, toReal_twoLevelPMF_apply]
    by_cases hm : m.1 < N
    · simp only [hm, ↓reduceIte]
      have hu := twoLevelLowProb_twoLevelUnifCost hN hNM hL
      rw [← hu, twoLevelLowProb_def, twoLevelLowProb_def, twoLevelLowProb_def, hD₂_comb]
      field_simp [hNne]; ring
    · simp only [hm, ↓reduceIte]
      have hu := twoLevelHighProb_twoLevelUnifCost hN hNM hL
      rw [← hu, twoLevelHighProb_def, twoLevelHighProb_def, twoLevelHighProb_def, hD₂_comb]
      field_simp [hMNne]; ring
  have hconv : ∑ m : Fin M, f (p₂ m).toReal ≤
      t * ∑ m : Fin M, f (p₁ m).toReal + (1 - t) * ∑ _m : Fin M, f ((M : ℝ)⁻¹) := by
    calc ∑ m : Fin M, f (p₂ m).toReal
        = ∑ m : Fin M, f (t * (p₁ m).toReal + (1 - t) * (M : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl fun m _ ↦ by rw [hpoint m]
      _ ≤ ∑ m : Fin M, (t * f (p₁ m).toReal + (1 - t) * f ((M : ℝ)⁻¹)) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have h := hf.convexOn.2 (Set.mem_Ici.2 (ENNReal.toReal_nonneg : 0 ≤ (p₁ m).toReal))
            (Set.mem_Ici.2 (inv_nonneg.2 (Nat.cast_nonneg M))) ht_nn h1t_pos.le (by ring)
          simpa [smul_eq_mul] using h
      _ = t * ∑ m : Fin M, f (p₁ m).toReal + (1 - t) * ∑ _m : Fin M, f ((M : ℝ)⁻¹) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hp₁_ne : p₁ ≠ uniformFinPMF M hM := by
    intro hEq
    let m₀ : Fin M := ⟨0, hM⟩
    let mN : Fin M := ⟨N, hNM⟩
    have h0 := congrArg (fun q : PMF (Fin M) ↦ (q m₀).toReal) hEq
    have hN' := congrArg (fun q : PMF (Fin M) ↦ (q mN).toReal) hEq
    rw [toReal_twoLevelPMF_of_lt hN hNM hL hD₁ hD₁₂ hN] at h0
    rw [toReal_twoLevelPMF_of_le hN hNM hL hD₁ hD₁₂ (le_refl N)] at hN'
    rw [uniformFinPMF_apply] at h0 hN'
    have hτ := h0.trans hN'.symm
    exact ((twoLevelHighProb_lt_twoLevelLowProb_iff hN hNM hL D₁).2
      (hDlt.trans_le hDu)).ne hτ.symm
  have hstrict := sum_strictConvexOn_uniform_lt hM hf hp₁_ne
  have hm := mul_lt_mul_of_pos_left hstrict h1t_pos
  linarith

private lemma sum_rpow_pos_of_pmf' {M : ℕ} (p : PMF (Fin M)) (α : ℝ) :
    0 < ∑ m : Fin M, (p m).toReal ^ α := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos ((p.mem_support_iff a).1 ha) (p.apply_ne_top a))
    α).trans_le (Finset.single_le_sum (fun m _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α)
      (Finset.mem_univ a))

/-- Strict decrease of finite-order optimal Rényi leakage `renyiLeakage (ENNReal.ofReal α)`
($0 < \alpha < \infty$) as the target download cost strictly increases in $[1, D_{\mathrm{unif}}]$.
-/
theorem twoLevelOptimalLeakage_strictAnti_D_ofReal {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {D₁ D₂ α : ℝ} (hD₁ : 1 ≤ D₁) (hDlt : D₁ < D₂)
    (hDu : D₂ ≤ twoLevelUnifCost N M L) (hα : 0 < α) :
    let hD₁₂ : D₁ ≤ 1 + (L : ℝ)⁻¹ :=
      hDlt.le.trans (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le)
    let hD₂₁ : 1 ≤ D₂ := hD₁.trans hDlt.le
    let hD₂₂ : D₂ ≤ 1 + (L : ℝ)⁻¹ := hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le
    let U := uniformFinPMF M (hN.trans hNM)
    renyiLeakage (ENNReal.ofReal α) (twoLevelPMF N M L hN hNM hL D₂ hD₂₁ hD₂₂) U <
      renyiLeakage (ENNReal.ofReal α) (twoLevelPMF N M L hN hNM hL D₁ hD₁ hD₁₂) U := by
  intro hD₁₂ hD₂₁ hD₂₂ U
  have hM : 0 < M := hN.trans hNM
  rcases eq_or_ne α 1 with rfl | hα₁
  · rw [ENNReal.ofReal_one, renyiLeakage_uniform_one_eq hM, renyiLeakage_uniform_one_eq hM]
    have h := sum_twoLevelPMF_strictConvexOn_lt hN hNM hL hD₁ hDlt hDu Real.strictConvexOn_mul_log
    linarith
  · rw [renyiLeakage_uniform_ofReal_eq hM hα hα₁, renyiLeakage_uniform_ofReal_eq hM hα hα₁]
    have hpos₁ := sum_rpow_pos_of_pmf' (twoLevelPMF N M L hN hNM hL D₁ hD₁ hD₁₂) α
    have hpos₂ := sum_rpow_pos_of_pmf' (twoLevelPMF N M L hN hNM hL D₂ hD₂₁ hD₂₂) α
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · have h := sum_twoLevelPMF_strictConvexOn_lt hN hNM hL hD₁ hDlt hDu
        (strictConvexOn_neg_rpow' hα hlt)
      simp only [Finset.sum_neg_distrib, neg_lt_neg_iff] at h
      have hlog := Real.log_lt_log hpos₁ h
      have hinv : (α - 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
      linarith [mul_lt_mul_of_neg_left hlog hinv]
    · have h := sum_twoLevelPMF_strictConvexOn_lt hN hNM hL hD₁ hDlt hDu
        (strictConvexOn_rpow hgt)
      have hlog := Real.log_lt_log hpos₂ h
      have hinv : 0 < (α - 1)⁻¹ := inv_pos.2 (by linarith)
      linarith [mul_lt_mul_of_pos_left hlog hinv]

/-- Strict decrease of max-divergence ($\alpha = \infty$) optimal leakage as $D$ strictly increases
in $[1, D_{\mathrm{unif}}]$. -/
theorem twoLevelOptimalLeakage_strictAnti_D_top {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {D₁ D₂ : ℝ} (hD₁ : 1 ≤ D₁) (hDlt : D₁ < D₂)
    (hDu : D₂ ≤ twoLevelUnifCost N M L) :
    let hD₁₂ : D₁ ≤ 1 + (L : ℝ)⁻¹ :=
      hDlt.le.trans (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le)
    let hD₂₁ : 1 ≤ D₂ := hD₁.trans hDlt.le
    let hD₂₂ : D₂ ≤ 1 + (L : ℝ)⁻¹ := hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le
    let U := uniformFinPMF M (hN.trans hNM)
    renyiLeakage ∞ (twoLevelPMF N M L hN hNM hL D₂ hD₂₁ hD₂₂) U <
      renyiLeakage ∞ (twoLevelPMF N M L hN hNM hL D₁ hD₁ hD₁₂) U := by
  intro hD₁₂ hD₂₁ hD₂₂ U
  rw [twoLevelOptimalLeakage_top hN hNM hL hD₂₁ hDu,
    twoLevelOptimalLeakage_top hN hNM hL hD₁ (hDlt.le.trans hDu)]
  have hτ₂_pos : 0 < twoLevelLowProb N L D₂ :=
    twoLevelLowProb_pos hN hL (lt_of_le_of_lt hDu (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2)
  linarith [Real.log_lt_log hτ₂_pos (twoLevelLowProb_strictAnti_D hN hL hDlt)]

/-- Strict decrease of optimal Rényi leakage across all positive extended orders $0 < \alpha \le
\infty$ as target download cost $D$ strictly increases in $[1, D_{\mathrm{unif}}]$. -/
theorem twoLevelOptimalLeakage_strictAnti_D {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {D₁ D₂ : ℝ} (hD₁ : 1 ≤ D₁) (hDlt : D₁ < D₂)
    (hDu : D₂ ≤ twoLevelUnifCost N M L) {α : ℝ≥0∞} (hα : 0 < α) :
    let hD₁₂ : D₁ ≤ 1 + (L : ℝ)⁻¹ :=
      hDlt.le.trans (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le)
    let hD₂₁ : 1 ≤ D₂ := hD₁.trans hDlt.le
    let hD₂₂ : D₂ ≤ 1 + (L : ℝ)⁻¹ := hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le
    let U := uniformFinPMF M (hN.trans hNM)
    renyiLeakage α (twoLevelPMF N M L hN hNM hL D₂ hD₂₁ hD₂₂) U <
      renyiLeakage α (twoLevelPMF N M L hN hNM hL D₁ hD₁ hD₁₂) U := by
  intro hD₁₂ hD₂₁ hD₂₂ U
  by_cases htop : α = ∞
  · subst htop
    exact twoLevelOptimalLeakage_strictAnti_D_top hN hNM hL hD₁ hDlt hDu
  · have h := twoLevelOptimalLeakage_strictAnti_D_ofReal hN hNM hL hD₁ hDlt hDu
      (ENNReal.toReal_pos hα.ne' htop)
    dsimp only at h
    rwa [ENNReal.ofReal_toReal htop] at h

/-- As the low-cost option probability $\tau_1 \in [M^{-1}, N^{-1}]$ strictly increases, the
corresponding download cost $D(\tau_1)$ strictly decreases and the optimal Rényi leakage strictly
increases for every $0 < \alpha \le \infty$. -/
theorem twoLevelOptimalLeakage_strictMono_lowProb {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {τ₁ τ₁' : ℝ} (hτM : (M : ℝ)⁻¹ ≤ τ₁) (hτlt : τ₁ < τ₁')
    (hτN : τ₁' ≤ (N : ℝ)⁻¹) {α : ℝ≥0∞} (hα : 0 < α) :
    let D₁ : ℝ := 1 + (1 - (N : ℝ) * τ₁') / (L : ℝ)
    let D₂ : ℝ := 1 + (1 - (N : ℝ) * τ₁) / (L : ℝ)
    D₁ < D₂ ∧
      ∀ (hD₁ : 1 ≤ D₁) (hD₂₁ : 1 ≤ D₂) (hD₁₂ : D₁ ≤ 1 + (L : ℝ)⁻¹)
        (hD₂₂ : D₂ ≤ 1 + (L : ℝ)⁻¹),
        renyiLeakage α (twoLevelPMF N M L hN hNM hL D₂ hD₂₁ hD₂₂)
            (uniformFinPMF M (hN.trans hNM)) <
          renyiLeakage α (twoLevelPMF N M L hN hNM hL D₁ hD₁ hD₁₂)
            (uniformFinPMF M (hN.trans hNM)) := by
  intro D₁ D₂
  have hcost := twoLevel_cost_strictAnti_lowProb hN hNM hL
  have hDlt : D₁ < D₂ := hcost.2 hτlt
  have hDu : D₂ ≤ twoLevelUnifCost N M L := (hcost.1 τ₁ hτM (hτlt.le.trans hτN)).2.1
  refine ⟨hDlt, fun hD₁ hD₂₁ hD₁₂ hD₂₂ ↦ ?_⟩
  exact twoLevelOptimalLeakage_strictAnti_D hN hNM hL hD₁ hDlt hDu hα

/-- Strict decrease of symmetric TSC optimal Rényi leakage for every $0 < \alpha \le \infty$ as
download cost strictly increases across $[1, 1 / C]$. -/
theorem tsc_tradeoff_strictAnti_D {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) {D₁ D₂ : ℝ}
    (hD₁ : 1 ≤ D₁) (hDlt : D₁ < D₂) (hDC : D₂ ≤ (pirCapacity N K)⁻¹) {α : ℝ≥0∞} (hα : 0 < α) :
    let hD₁₂ : D₁ ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ :=
      hDlt.le.trans (hDC.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le)
    let hD₂₁ : 1 ≤ D₂ := hD₁.trans hDlt.le
    let hD₂₂ : D₂ ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ :=
      hDC.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le
    renyiLeakage α (tscOptimalPMF N K hN hK D₂ hD₂₁ hD₂₂) (tscUniformRef N K hN) <
      renyiLeakage α (tscOptimalPMF N K hN hK D₁ hD₁ hD₁₂) (tscUniformRef N K hN) := by
  intro hD₁₂ hD₂₁ hD₂₂
  rw [tscOptimalPMF_def, tscOptimalPMF_def, tscUniformRef_def]
  rw [← twoLevelUnifCost_tsc hN hK] at hDC
  exact twoLevelOptimalLeakage_strictAnti_D (by omega) (lt_pow_of_two_le hN hK) (by omega) hD₁
    hDlt hDC hα

/-- Strict decrease of alternative-scheme optimal Rényi leakage for every $0 < \alpha \le \infty$
as download cost strictly increases across $[1, D_{\mathrm{unif}}^{alt}]$. -/
theorem alt_tradeoff_strictAnti_D {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL : 1 ≤ L)
    {D₁ D₂ : ℝ} (hD₁ : 1 ≤ D₁) (hDlt : D₁ < D₂) (hDu : D₂ ≤ altUniformDownloadCost L K)
    {α : ℝ≥0∞} (hα : 0 < α) :
    let hD₁₂ : D₁ ≤ 1 + (L : ℝ)⁻¹ :=
      hDlt.le.trans (hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL).2.le)
    let hD₂₁ : 1 ≤ D₂ := hD₁.trans hDlt.le
    let hD₂₂ : D₂ ≤ 1 + (L : ℝ)⁻¹ := hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL).2.le
    renyiLeakage α (altOptimalPMF N K L hN hK hL D₂ hD₂₁ hD₂₂) (altUniformRef N K L hN) <
      renyiLeakage α (altOptimalPMF N K L hN hK hL D₁ hD₁ hD₁₂) (altUniformRef N K L hN) := by
  intro hD₁₂ hD₂₁ hD₂₂
  rw [altOptimalPMF_def, altOptimalPMF_def, altUniformRef_def]
  rw [← twoLevelUnifCost_alt hN] at hDu
  exact twoLevelOptimalLeakage_strictAnti_D (by omega) (lt_mul_succ_pow_of_pos (by omega) hK hL)
    hL hD₁ hDlt hDu hα

/-- Strict decrease of optimal maximal leakage in download cost $D \in [1, D_{\mathrm{unif}}^{alt}]$
on `subsetSumPIRProtocol` ($1 \le L \le N - 1$, $K \ge 2$). -/
theorem alt_maximalLeakage_strictAnti_D {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] {D₁ D₂ : ℝ} (hD₁ : 1 ≤ D₁) (hDlt : D₁ < D₂)
    (hDu : D₂ ≤ altUniformDownloadCost L K) (n₁ n₂ : Fin N) :
    let hD₁₂ : D₁ ≤ 1 + (L : ℝ)⁻¹ :=
      hDlt.le.trans (hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL).2.le)
    let hD₂₁ : 1 ≤ D₂ := hD₁.trans hDlt.le
    let hD₂₂ : D₂ ≤ 1 + (L : ℝ)⁻¹ := hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL).2.le
    (subsetSumPIRProtocol K N L hN (by omega) A).maximalLeakage
        (altOptimalPMF N K L hN hK hL D₂ hD₂₁ hD₂₂) n₂ <
      (subsetSumPIRProtocol K N L hN (by omega) A).maximalLeakage
        (altOptimalPMF N K L hN hK hL D₁ hD₁ hD₁₂) n₁ := by
  intro hD₁₂ hD₂₁ hD₂₂
  let M := N * (L + 1) ^ (K - 1)
  let C := N + (K - 1) * L
  have hNM : N < M := lt_mul_succ_pow_of_pos (by omega) hK hL
  have hNpos : (0 : ℝ) < N := by positivity
  have hLpos : (0 : ℝ) < L := by positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast lt_trans (by omega : 0 < N) hNM
  have hMNpos : (0 : ℝ) < ((M - N : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hNM)
  have h1 : 1 + (K - 1) * L ≤ (L + 1) ^ (K - 1) := by
    have hpow : (1 + (K - 1) * L : ℕ) ≤ (1 + L) ^ (K - 1) := by
      induction (K - 1) with
      | zero => simp
      | succ m ih =>
        calc 1 + (m + 1) * L = (1 + m * L) + L := by ring
          _ ≤ (1 + L) ^ m + L * (1 + L) ^ m :=
            Nat.add_le_add ih (Nat.le_mul_of_pos_right L (pow_pos (by omega) m))
          _ = (1 + L) ^ (m + 1) := by rw [pow_succ']; ring
    simpa [Nat.add_comm] using hpow
  have hKL_pos : 1 ≤ (K - 1) * L := Nat.mul_pos (by omega) hL
  have hCM_lt : C < M := by
    calc C = N + (K - 1) * L := rfl
      _ < N + N * ((K - 1) * L) := by nlinarith
      _ = N * (1 + (K - 1) * L) := by ring
      _ ≤ N * (L + 1) ^ (K - 1) := Nat.mul_le_mul_left N h1
  have hCM : C ≤ M := hCM_lt.le
  have hX_pos : ∀ {D : ℝ}, 1 ≤ D → D ≤ altUniformDownloadCost L K →
      0 < (C : ℝ) * ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) +
        ((M - C : ℕ) : ℝ) * ((L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ)) := fun {D} hD₁' hDu' ↦ by
    have hD₂' : D ≤ 1 + (L : ℝ)⁻¹ :=
      hDu'.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL).2.le
    have hlow : 0 ≤ (1 - (L : ℝ) * (D - 1)) / (N : ℝ) := by
      rw [← twoLevelLowProb_def]; exact twoLevelLowProb_nonneg hL hD₂'
    have hhigh : 0 ≤ (L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ) := by
      rw [← twoLevelHighProb_def]; exact twoLevelHighProb_nonneg N M L hD₁'
    have hCpos : (0 : ℝ) < C := by dsimp [C]; positivity
    have hMCpos : (0 : ℝ) < ((M - C : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hCM_lt)
    by_cases hhalf : (L : ℝ) * (D - 1) ≤ 1 / 2
    · have ht1 : 0 < (1 - (L : ℝ) * (D - 1)) / (N : ℝ) := div_pos (by linarith) hNpos
      nlinarith
    · have ht2 : 0 < (L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ) := div_pos (by linarith) hMNpos
      nlinarith
  rw [alt_maximalLeakage_eq hN hK hL hLN A hD₂₁ hDu n₂,
    alt_maximalLeakage_eq hN hK hL hLN A hD₁ (hDlt.le.trans hDu) n₁]
  refine Real.log_lt_log (hX_pos hD₂₁ hDu) ?_
  have hcast : ((M - C : ℕ) : ℝ) = (M : ℝ) - (C : ℝ) := Nat.cast_sub hCM
  change (C : ℝ) * ((1 - (L : ℝ) * (D₂ - 1)) / (N : ℝ)) +
      ((M - C : ℕ) : ℝ) * ((L : ℝ) * (D₂ - 1) / ((M - N : ℕ) : ℝ)) <
    (C : ℝ) * ((1 - (L : ℝ) * (D₁ - 1)) / (N : ℝ)) +
      ((M - C : ℕ) : ℝ) * ((L : ℝ) * (D₁ - 1) / ((M - N : ℕ) : ℝ))
  have hdiff : ((C : ℝ) * ((1 - (L : ℝ) * (D₁ - 1)) / (N : ℝ)) +
        ((M - C : ℕ) : ℝ) * ((L : ℝ) * (D₁ - 1) / ((M - N : ℕ) : ℝ))) -
      ((C : ℝ) * ((1 - (L : ℝ) * (D₂ - 1)) / (N : ℝ)) +
        ((M - C : ℕ) : ℝ) * ((L : ℝ) * (D₂ - 1) / ((M - N : ℕ) : ℝ))) =
      (L : ℝ) * (D₂ - D₁) * (M : ℝ) * (((C : ℝ) - (N : ℝ)) / ((N : ℝ) * ((M - N : ℕ) : ℝ))) := by
    have hMNsub : (M : ℝ) - (N : ℝ) ≠ 0 := by
      rw [← Nat.cast_sub hNM.le]; exact hMNpos.ne'
    rw [hcast, Nat.cast_sub hNM.le]
    field_simp [hNpos.ne', hMNsub]
    ring
  have hCN : (0 : ℝ) < (C : ℝ) - (N : ℝ) := by
    dsimp [C]; push_cast
    have hKL : 0 < ((K - 1) * L : ℕ) := Nat.mul_pos (by omega) hL
    have : (0 : ℝ) < (((K - 1) * L : ℕ) : ℝ) := Nat.cast_pos.2 hKL
    push_cast at this; linarith
  have hpos_diff : 0 < (L : ℝ) * (D₂ - D₁) * (M : ℝ) *
      (((C : ℝ) - (N : ℝ)) / ((N : ℝ) * ((M - N : ℕ) : ℝ))) :=
    mul_pos (mul_pos (mul_pos hLpos (sub_pos.2 hDlt)) hMpos)
      (div_pos hCN (mul_pos hNpos hMNpos))
  linarith

/-- Strict decrease of symmetric TSC optimal maximal leakage in download cost $D \in [1, 1 / C]$.
-/
theorem tsc_maximalLeakage_strictAnti_D {K N : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] {D₁ D₂ : ℝ} (hD₁ : 1 ≤ D₁) (hDlt : D₁ < D₂)
    (hDC : D₂ ≤ (pirCapacity N K)⁻¹) (n₁ n₂ : Fin N) :
    let hD₁₂ : D₁ ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ :=
      hDlt.le.trans (hDC.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le)
    let hD₂₁ : 1 ≤ D₂ := hD₁.trans hDlt.le
    let hD₂₂ : D₂ ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ :=
      hDC.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le
    (symmetricTSCProtocol K N hN (by omega) A).maximalLeakage
        (tscOptimalPMF N K hN hK D₂ hD₂₁ hD₂₂) n₂ <
      (symmetricTSCProtocol K N hN (by omega) A).maximalLeakage
        (tscOptimalPMF N K hN hK D₁ hD₁ hD₁₂) n₁ := by
  intro hD₁₂ hD₂₁ hD₂₂
  have hM : N ^ K = N * (N - 1 + 1) ^ (K - 1) := (tscOptionCount_eq (by omega) (by omega)).symm
  have hDu : D₂ ≤ altUniformDownloadCost (N - 1) K := by
    rwa [altUniformDownloadCost_pred_eq_inv_pirCapacity hN (by omega)]
  have halt := alt_maximalLeakage_strictAnti_D (K := K) (N := N) (L := N - 1) hN hK (by omega)
    (le_refl _) A hD₁ hDlt hDu n₁ n₂
  dsimp only at halt
  rw [alt_maximalLeakage_eq hN hK (by omega) (le_refl _) A hD₂₁ hDu n₂,
    alt_maximalLeakage_eq hN hK (by omega) (le_refl _) A hD₁ (hDlt.le.trans hDu) n₁] at halt
  rw [tscOptimalPMF_maximalLeakage hN hK A hD₂₁ hDC n₂,
    tscOptimalPMF_maximalLeakage hN hK A hD₁ (hDlt.le.trans hDC) n₁]
  simpa [← hM] using halt

/-! ### Low-download-cost superiority over symmetric TSC and monotonicity in message length -/

/-- For $N \ge 2$ and $K \ge 2$, the reciprocal PIR capacity satisfies
$1 / C < 1 + (N - 1)^{-1}$. -/
lemma inv_pirCapacity_lt_one_add_inv {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) :
    (pirCapacity N K)⁻¹ < 1 + ((N - 1 : ℕ) : ℝ)⁻¹ :=
  (one_lt_inv_pirCapacity_and_lt hN hK).2

private noncomputable def twoLevelCurveOfReal (N M L : ℕ) (α D : ℝ) : ℝ :=
  (α - 1)⁻¹ * Real.log ((N : ℝ) * ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) ^ α +
    ((M - N : ℕ) : ℝ) * ((L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ)) ^ α) + Real.log (M : ℝ)

private noncomputable def twoLevelCurveKL (N M L : ℕ) (D : ℝ) : ℝ :=
  (1 - (L : ℝ) * (D - 1)) * Real.log ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) +
    ((L : ℝ) * (D - 1) * Real.log ((L : ℝ) * (D - 1)) -
      (L : ℝ) * (D - 1) * Real.log ((M - N : ℕ) : ℝ)) + Real.log (M : ℝ)

private noncomputable def twoLevelCurveTop (N M L : ℕ) (D : ℝ) : ℝ :=
  Real.log ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) + Real.log (M : ℝ)

private noncomputable def twoLevelMaxLCurve (N M C L : ℕ) (D : ℝ) : ℝ :=
  Real.log ((C : ℝ) * ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) +
    ((M - C : ℕ) : ℝ) * ((L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ)))

private lemma twoLevelCurve_ofReal_eq {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {α D : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) :
    renyiLeakage (ENNReal.ofReal α) (twoLevelPMF N M L hN hNM hL D hD₁ hD₂)
        (uniformFinPMF M (hN.trans hNM)) = twoLevelCurveOfReal N M L α D := by
  rw [twoLevelOptimalLeakage_ofReal hN hNM hL hD₁ hD₂ hα₀ hα₁, twoLevelLowProb_def,
    twoLevelHighProb_def, twoLevelCurveOfReal]

private lemma twoLevelCurve_kl_eq {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) :
    renyiLeakage 1 (twoLevelPMF N M L hN hNM hL D hD₁ hD₂) (uniformFinPMF M (hN.trans hNM)) =
      twoLevelCurveKL N M L D := by
  rw [twoLevelOptimalLeakage_one hN hNM hL hD₁ hD₂, twoLevelLowProb_def, twoLevelHighProb_def,
    twoLevelCurveKL]
  have hMNpos : (0 : ℝ) < ((M - N : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hNM)
  rcases eq_or_lt_of_le hD₁ with rfl | hDgt
  · simp
  · rw [Real.log_div (mul_pos (Nat.cast_pos.2 hL) (sub_pos.2 hDgt)).ne' hMNpos.ne']; ring

private lemma twoLevelCurve_top_eq {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ twoLevelUnifCost N M L) :
    renyiLeakage ∞ (twoLevelPMF N M L hN hNM hL D hD₁
        (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le))
        (uniformFinPMF M (hN.trans hNM)) = twoLevelCurveTop N M L D := by
  rw [twoLevelOptimalLeakage_top hN hNM hL hD₁ hDu, twoLevelLowProb_def, twoLevelCurveTop]

private lemma tsc_renyiLeakage_one {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) {α : ℝ≥0∞} (hα : 0 < α) :
    let hD₂ : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    renyiLeakage α (tscOptimalPMF N K hN hK 1 le_rfl hD₂) (tscUniformRef N K hN) =
      Real.log ((N ^ (K - 1) : ℕ) : ℝ) := by
  intro hD₂
  have hpow : N ^ K = N * N ^ (K - 1) := by
    nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ K), pow_succ']
  have hq : 2 ≤ N ^ (K - 1) := by
    calc 2 ≤ N := hN
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [tscOptimalPMF_def, tscUniformRef_def]
  exact twoLevel_renyiLeakage_at_one (by omega) hq (by omega) hpow hα

private lemma tsc_normalizedRenyiLeakage_one {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    {α : ℝ≥0∞} (hα : 0 < α) :
    let hD₂ : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    normalizedRenyiLeakage α (tscOptimalPMF N K hN hK 1 le_rfl hD₂) (tscUniformRef N K hN) =
      ((K - 1 : ℕ) : ℝ) * Real.log N / (Real.log N + ((K - 1 : ℕ) : ℝ) * Real.log N) := by
  intro hD₂
  have hM : 0 < N ^ K := pow_pos (by omega) K
  have hNpos : (0 : ℝ) < N := by positivity
  have hpow : N ^ K = N * N ^ (K - 1) := by
    nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ K), pow_succ']
  have hpowpos : (0 : ℝ) < (N ^ (K - 1) : ℕ) := by positivity
  rw [tscUniformRef_def, normalizedRenyiLeakage_uniform_eq hM, ← tscUniformRef_def N K hN,
    tsc_renyiLeakage_one hN hK hα, hpow, Nat.cast_mul, Real.log_mul hNpos.ne' hpowpos.ne']
  simp [Real.log_pow]

private lemma frac_div_add_strictMono {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hxy : x < y) :
    x / (c + x) < y / (c + y) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma alt_lt_tsc_at_one_aux {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L < N - 1) {α : ℝ≥0∞} (hα : 0 < α) :
    let hD₂_alt : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_tsc : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    renyiLeakage α (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂_alt) (altUniformRef N K L hN) <
      renyiLeakage α (tscOptimalPMF N K hN hK 1 le_rfl hD₂_tsc) (tscUniformRef N K hN) := by
  intro hD₂_alt hD₂_tsc
  rw [alt_renyiLeakage_one hN hK hL1 hα, tsc_renyiLeakage_one hN hK hα]
  exact Real.log_lt_log (by positivity)
    (by exact_mod_cast Nat.pow_lt_pow_left (by omega : L + 1 < N) (by omega : K - 1 ≠ 0))

private lemma alt_lt_tsc_norm_at_one_aux {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L < N - 1) {α : ℝ≥0∞} (hα : 0 < α) :
    let hD₂_alt : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_tsc : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    normalizedRenyiLeakage α (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂_alt)
        (altUniformRef N K L hN) <
      normalizedRenyiLeakage α (tscOptimalPMF N K hN hK 1 le_rfl hD₂_tsc)
        (tscUniformRef N K hN) := by
  intro hD₂_alt hD₂_tsc
  rw [alt_normalizedRenyiLeakage_one hN hK hL1 hα, tsc_normalizedRenyiLeakage_one hN hK hα]
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hKpos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hlogL : 0 < Real.log (L + 1 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L + 1))
  have hlt : Real.log (L + 1 : ℝ) < Real.log (N : ℝ) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast (by omega : L + 1 < N))
  exact frac_div_add_strictMono hlogN (mul_pos hKpos hlogL) (mul_lt_mul_of_pos_left hlt hKpos)

/-- At $D = 1$, for any $1 \le L < N - 1$ and $K \ge 2$, the alternative PIR scheme achieves
strictly lower unnormalized Rényi leakage than the symmetric TSC scheme for all finite orders
$0 < \alpha < \infty$. -/
theorem alt_lt_tsc_renyiLeakage_at_one_ofReal {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L < N - 1) {α : ℝ} (hα : 0 < α) :
    let hD₂_alt : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_tsc : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    renyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂_alt)
        (altUniformRef N K L hN) <
      renyiLeakage (ENNReal.ofReal α) (tscOptimalPMF N K hN hK 1 le_rfl hD₂_tsc)
        (tscUniformRef N K hN) :=
  alt_lt_tsc_at_one_aux hN hK hL1 hLN (by simpa)

/-- At $D = 1$, for any $1 \le L < N - 1$ and $K \ge 2$, the alternative PIR scheme achieves
strictly lower max-divergence leakage ($\alpha = \infty$) than the symmetric TSC scheme. -/
theorem alt_lt_tsc_renyiLeakage_at_one_top {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L < N - 1) :
    let hD₂_alt : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_tsc : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    renyiLeakage ∞ (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂_alt) (altUniformRef N K L hN) <
      renyiLeakage ∞ (tscOptimalPMF N K hN hK 1 le_rfl hD₂_tsc) (tscUniformRef N K hN) :=
  alt_lt_tsc_at_one_aux hN hK hL1 hLN (by simp)

/-- At $D = 1$, for any $1 \le L < N - 1$ and $K \ge 2$, the alternative PIR scheme achieves
strictly lower normalized Rényi leakage than the symmetric TSC scheme for all finite orders
$0 < \alpha < \infty$. -/
theorem alt_lt_tsc_normalizedRenyiLeakage_at_one_ofReal {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L < N - 1) {α : ℝ} (hα : 0 < α) :
    let hD₂_alt : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_tsc : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    normalizedRenyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂_alt)
        (altUniformRef N K L hN) <
      normalizedRenyiLeakage (ENNReal.ofReal α) (tscOptimalPMF N K hN hK 1 le_rfl hD₂_tsc)
        (tscUniformRef N K hN) :=
  alt_lt_tsc_norm_at_one_aux hN hK hL1 hLN (by simpa)

/-- At $D = 1$, for any $1 \le L < N - 1$ and $K \ge 2$, the alternative PIR scheme achieves
strictly lower normalized max-divergence leakage ($\alpha = \infty$) than the symmetric TSC scheme.
-/
theorem alt_lt_tsc_normalizedRenyiLeakage_at_one_top {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L < N - 1) :
    let hD₂_alt : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_tsc : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    normalizedRenyiLeakage ∞ (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂_alt)
        (altUniformRef N K L hN) <
      normalizedRenyiLeakage ∞ (tscOptimalPMF N K hN hK 1 le_rfl hD₂_tsc)
        (tscUniformRef N K hN) :=
  alt_lt_tsc_norm_at_one_aux hN hK hL1 hLN (by simp)

/-- At $D = 1$, for any $1 \le L < N - 1$ and $K \ge 2$, the alternative PIR scheme achieves
strictly lower maximal leakage than the symmetric TSC scheme at every database. -/
theorem alt_lt_tsc_maximalLeakage_at_one {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L < N - 1) (A : Type*) [AddCommGroup A] (n n' : Fin N) :
    let hD₂_alt : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_tsc : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    (subsetSumPIRProtocol K N L hN (by omega) A).maximalLeakage
        (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂_alt) n <
      (symmetricTSCProtocol K N hN (by omega) A).maximalLeakage
        (tscOptimalPMF N K hN hK 1 le_rfl hD₂_tsc) n' := by
  intro hD₂_alt hD₂_tsc
  have hDu_alt := (one_lt_altUniformDownloadCost_and_lt hN hK hL1).1.le
  rw [alt_maximalLeakage_eq hN hK hL1 hLN.le A le_rfl hDu_alt n,
    tscOptimalPMF_maximalLeakage hN hK A le_rfl (one_le_inv_pirCapacity (by omega)) n']
  simp only [sub_self, mul_zero, zero_div, add_zero, sub_zero, one_div]
  refine Real.log_lt_log (by positivity) (mul_lt_mul_of_pos_right ?_ (inv_pos.2 (by positivity)))
  exact_mod_cast Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hLN (by omega)) N

private lemma exists_Ico_lt_of_continuousAt_one {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    {f g : ℝ → ℝ} (hf : ContinuousAt f 1) (hg : ContinuousAt g 1) (hlt : f 1 < g 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (pirCapacity N K)⁻¹ - 1 ∧
      ∀ D ∈ Set.Ico (1 : ℝ) (1 + δ), f D < g D := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hf.tendsto.eventually_lt hg.tendsto hlt)
  have hC : 0 < (pirCapacity N K)⁻¹ - 1 := sub_pos.2 (one_lt_inv_pirCapacity hN hK)
  refine ⟨min ε ((pirCapacity N K)⁻¹ - 1), lt_min hε hC, min_le_right _ _, fun D hD ↦ hball ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (by linarith [hD.1])]
  linarith [hD.2, min_le_left ε ((pirCapacity N K)⁻¹ - 1)]

private lemma twoLevelCurve_continuousAt_one_ne_one {N M L : ℕ} (hN : 0 < N) {α : ℝ}
    (hα : 0 < α) : ContinuousAt (twoLevelCurveOfReal N M L α) 1 := by
  have harg : Continuous fun D : ℝ ↦ (N : ℝ) * ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) ^ α +
      ((M - N : ℕ) : ℝ) * ((L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ)) ^ α :=
    (continuous_const.mul ((Real.continuous_rpow_const hα.le).comp (by fun_prop))).add
      (continuous_const.mul ((Real.continuous_rpow_const hα.le).comp (by fun_prop)))
  have hne0 : (N : ℝ) * ((1 - (L : ℝ) * ((1 : ℝ) - 1)) / (N : ℝ)) ^ α +
      ((M - N : ℕ) : ℝ) * ((L : ℝ) * ((1 : ℝ) - 1) / ((M - N : ℕ) : ℝ)) ^ α ≠ 0 := by
    simp only [sub_self, mul_zero, sub_zero, zero_div, Real.zero_rpow hα.ne', add_zero]; positivity
  exact (continuousAt_const.mul ((harg.continuousAt (x := (1 : ℝ))).log hne0)).add
    continuousAt_const

private lemma twoLevelCurve_continuousAt_one_kl {N M L : ℕ} (hN : 0 < N) :
    ContinuousAt (twoLevelCurveKL N M L) 1 := by
  have hlin₁ : Continuous fun D : ℝ ↦ 1 - (L : ℝ) * (D - 1) := by fun_prop
  have hdiv₁ : Continuous fun D : ℝ ↦ (1 - (L : ℝ) * (D - 1)) / (N : ℝ) := by fun_prop
  have hne0 : (1 - (L : ℝ) * ((1 : ℝ) - 1)) / (N : ℝ) ≠ 0 := by
    simp only [sub_self, mul_zero, sub_zero, one_div]; positivity
  have hlin₂ : Continuous fun D : ℝ ↦ (L : ℝ) * (D - 1) := by fun_prop
  have h2 : Continuous fun D : ℝ ↦ (L : ℝ) * (D - 1) * Real.log ((L : ℝ) * (D - 1)) -
      (L : ℝ) * (D - 1) * Real.log ((M - N : ℕ) : ℝ) :=
    (Real.continuous_mul_log.comp hlin₂).sub (hlin₂.mul continuous_const)
  exact (((hlin₁.continuousAt (x := (1 : ℝ))).mul
    ((hdiv₁.continuousAt (x := (1 : ℝ))).log hne0)).add h2.continuousAt).add continuousAt_const

private lemma twoLevelCurve_continuousAt_one_top {N M L : ℕ} (hN : 0 < N) :
    ContinuousAt (twoLevelCurveTop N M L) 1 := by
  have hdiv : Continuous fun D : ℝ ↦ (1 - (L : ℝ) * (D - 1)) / (N : ℝ) := by fun_prop
  have hne0 : (1 - (L : ℝ) * ((1 : ℝ) - 1)) / (N : ℝ) ≠ 0 := by
    simp only [sub_self, mul_zero, sub_zero, one_div]; positivity
  exact ((hdiv.continuousAt (x := (1 : ℝ))).log hne0).add continuousAt_const

private lemma twoLevelMaxLCurve_continuousAt_one {N M C L : ℕ} (hN : 0 < N) (hC : 0 < C) :
    ContinuousAt (twoLevelMaxLCurve N M C L) 1 := by
  have harg : Continuous fun D : ℝ ↦ (C : ℝ) * ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) +
      ((M - C : ℕ) : ℝ) * ((L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ)) := by fun_prop
  have hne0 : (C : ℝ) * ((1 - (L : ℝ) * ((1 : ℝ) - 1)) / (N : ℝ)) +
      ((M - C : ℕ) : ℝ) * ((L : ℝ) * ((1 : ℝ) - 1) / ((M - N : ℕ) : ℝ)) ≠ 0 := by
    simp only [sub_self, mul_zero, zero_div, add_zero, sub_zero]; positivity
  exact (harg.continuousAt (x := (1 : ℝ))).log hne0

private lemma twoLevel_scaled_near_one_ofReal {N K L₁ L₂ M₁ M₂ : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hM₁ : N < M₁) (hM₂ : N < M₂) {α c₁ c₂ : ℝ} (hα : 0 < α)
    (hlt : c₁ * renyiLeakage (ENNReal.ofReal α) (twoLevelPMF N M₁ L₁ (by omega) hM₁ hL₁ 1 le_rfl
        (le_add_of_nonneg_right (by positivity))) (uniformFinPMF M₁ (lt_trans (by omega) hM₁)) <
      c₂ * renyiLeakage (ENNReal.ofReal α) (twoLevelPMF N M₂ L₂ (by omega) hM₂ hL₂ 1 le_rfl
        (le_add_of_nonneg_right (by positivity))) (uniformFinPMF M₂ (lt_trans (by omega) hM₂))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (pirCapacity N K)⁻¹ - 1 ∧
      ∀ D (hD : D ∈ Set.Ico (1 : ℝ) (1 + δ))
        (hD₂a : D ≤ 1 + (L₁ : ℝ)⁻¹) (hD₂b : D ≤ 1 + (L₂ : ℝ)⁻¹),
        c₁ * renyiLeakage (ENNReal.ofReal α) (twoLevelPMF N M₁ L₁ (by omega) hM₁ hL₁ D hD.1 hD₂a)
            (uniformFinPMF M₁ (lt_trans (by omega) hM₁)) <
          c₂ * renyiLeakage (ENNReal.ofReal α) (twoLevelPMF N M₂ L₂ (by omega) hM₂ hL₂ D hD.1 hD₂b)
            (uniformFinPMF M₂ (lt_trans (by omega) hM₂)) := by
  have hNpos : 0 < N := by omega
  rcases eq_or_ne α 1 with rfl | hα₁
  · rw [ENNReal.ofReal_one,
      twoLevelCurve_kl_eq hNpos hM₁ hL₁ le_rfl (le_add_of_nonneg_right (by positivity)),
      twoLevelCurve_kl_eq hNpos hM₂ hL₂ le_rfl (le_add_of_nonneg_right (by positivity))] at hlt
    obtain ⟨δ, hδ, hδC, hfg⟩ := exists_Ico_lt_of_continuousAt_one hN hK
      (continuousAt_const.mul (twoLevelCurve_continuousAt_one_kl (M := M₁) (L := L₁) hNpos))
      (continuousAt_const.mul (twoLevelCurve_continuousAt_one_kl (M := M₂) (L := L₂) hNpos)) hlt
    refine ⟨δ, hδ, hδC, fun D hD hD₂a hD₂b ↦ ?_⟩
    rw [ENNReal.ofReal_one, twoLevelCurve_kl_eq hNpos hM₁ hL₁ hD.1 hD₂a,
      twoLevelCurve_kl_eq hNpos hM₂ hL₂ hD.1 hD₂b]
    exact hfg D hD
  · rw [twoLevelCurve_ofReal_eq hNpos hM₁ hL₁ hα hα₁ le_rfl
        (le_add_of_nonneg_right (by positivity)),
      twoLevelCurve_ofReal_eq hNpos hM₂ hL₂ hα hα₁ le_rfl
        (le_add_of_nonneg_right (by positivity))] at hlt
    obtain ⟨δ, hδ, hδC, hfg⟩ := exists_Ico_lt_of_continuousAt_one hN hK
      (continuousAt_const.mul
        (twoLevelCurve_continuousAt_one_ne_one (M := M₁) (L := L₁) hNpos hα))
      (continuousAt_const.mul
        (twoLevelCurve_continuousAt_one_ne_one (M := M₂) (L := L₂) hNpos hα)) hlt
    refine ⟨δ, hδ, hδC, fun D hD hD₂a hD₂b ↦ ?_⟩
    rw [twoLevelCurve_ofReal_eq hNpos hM₁ hL₁ hα hα₁ hD.1 hD₂a,
      twoLevelCurve_ofReal_eq hNpos hM₂ hL₂ hα hα₁ hD.1 hD₂b]
    exact hfg D hD

private lemma alt_lt_tsc_scaled_near_one_ofReal {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L < N - 1) {α c₁ c₂ : ℝ} (hα : 0 < α)
    (hlt : c₁ * renyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 1 le_rfl
        (le_add_of_nonneg_right (by positivity))) (altUniformRef N K L hN) <
      c₂ * renyiLeakage (ENNReal.ofReal α)
        (tscOptimalPMF N K hN hK 1 le_rfl (le_add_of_nonneg_right (by positivity)))
        (tscUniformRef N K hN)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (pirCapacity N K)⁻¹ - 1 ∧
      ∀ D (hD : D ∈ Set.Ico (1 : ℝ) (1 + δ))
        (hD₂a : D ≤ 1 + (L : ℝ)⁻¹) (hD₂t : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹),
        c₁ * renyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 D hD.1 hD₂a)
            (altUniformRef N K L hN) <
          c₂ * renyiLeakage (ENNReal.ofReal α) (tscOptimalPMF N K hN hK D hD.1 hD₂t)
            (tscUniformRef N K hN) := by
  have hM₁ := lt_mul_succ_pow_of_pos (by omega : 0 < N) hK hL1
  have hM₂ := lt_pow_of_two_le hN hK
  rw [altOptimalPMF_def, altUniformRef_def, tscOptimalPMF_def, tscUniformRef_def] at hlt
  obtain ⟨δ, hδ, hδC, hfg⟩ :=
    twoLevel_scaled_near_one_ofReal hN hK hL1 (by omega : 1 ≤ N - 1) hM₁ hM₂ hα hlt
  refine ⟨δ, hδ, hδC, fun D hD hD₂a hD₂t ↦ ?_⟩
  rw [altOptimalPMF_def, altUniformRef_def, tscOptimalPMF_def, tscUniformRef_def]
  exact hfg D hD hD₂a hD₂t

private lemma alt_lt_tsc_scaled_near_one_top {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L < N - 1) {c₁ c₂ : ℝ}
    (hlt : c₁ * renyiLeakage ∞ (altOptimalPMF N K L hN hK hL1 1 le_rfl
        (le_add_of_nonneg_right (by positivity))) (altUniformRef N K L hN) <
      c₂ * renyiLeakage ∞
        (tscOptimalPMF N K hN hK 1 le_rfl (le_add_of_nonneg_right (by positivity)))
        (tscUniformRef N K hN)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (pirCapacity N K)⁻¹ - 1 ∧
      ∀ D (hD : D ∈ Set.Ico (1 : ℝ) (1 + δ))
        (hD₂a : D ≤ 1 + (L : ℝ)⁻¹) (hD₂t : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹),
        c₁ * renyiLeakage ∞ (altOptimalPMF N K L hN hK hL1 D hD.1 hD₂a)
            (altUniformRef N K L hN) <
          c₂ * renyiLeakage ∞ (tscOptimalPMF N K hN hK D hD.1 hD₂t)
            (tscUniformRef N K hN) := by
  have hNpos : 0 < N := by omega
  have hL' : 1 ≤ N - 1 := by omega
  have hM₁ := lt_mul_succ_pow_of_pos hNpos hK hL1
  have hM₂ := lt_pow_of_two_le hN hK
  have hDu_alt1 : (1 : ℝ) ≤ twoLevelUnifCost N (N * (L + 1) ^ (K - 1)) L := by
    rw [twoLevelUnifCost_alt hN]; exact (one_lt_altUniformDownloadCost_and_lt hN hK hL1).1.le
  have hDu_tsc1 : (1 : ℝ) ≤ twoLevelUnifCost N (N ^ K) (N - 1) := by
    rw [twoLevelUnifCost_tsc hN hK]; exact one_le_inv_pirCapacity (by omega)
  rw [altOptimalPMF_def, altUniformRef_def, tscOptimalPMF_def, tscUniformRef_def,
    twoLevelCurve_top_eq hNpos hM₁ hL1 le_rfl hDu_alt1,
    twoLevelCurve_top_eq hNpos hM₂ hL' le_rfl hDu_tsc1] at hlt
  obtain ⟨δ, hδ, hδC, hfg⟩ := exists_Ico_lt_of_continuousAt_one hN hK
    (continuousAt_const.mul (twoLevelCurve_continuousAt_one_top
      (M := N * (L + 1) ^ (K - 1)) (L := L) hNpos))
    (continuousAt_const.mul (twoLevelCurve_continuousAt_one_top
      (M := N ^ K) (L := N - 1) hNpos)) hlt
  refine ⟨δ, hδ, hδC, fun D hD hD₂a hD₂t ↦ ?_⟩
  have hDC : D ≤ (pirCapacity N K)⁻¹ := hD.2.le.trans (by linarith)
  have hDu_alt : D ≤ twoLevelUnifCost N (N * (L + 1) ^ (K - 1)) L := by
    rw [twoLevelUnifCost_alt hN]
    exact hDC.trans (inv_pirCapacity_lt_altUniformDownloadCost hL1 hLN hK).1.le
  have hDu_tsc : D ≤ twoLevelUnifCost N (N ^ K) (N - 1) := by
    rwa [twoLevelUnifCost_tsc hN hK]
  rw [altOptimalPMF_def, altUniformRef_def, tscOptimalPMF_def, tscUniformRef_def,
    twoLevelCurve_top_eq hNpos hM₁ hL1 hD.1 hDu_alt,
    twoLevelCurve_top_eq hNpos hM₂ hL' hD.1 hDu_tsc]
  exact hfg D hD

/-- Unnormalized Rényi-divergence superiority in the low-download-cost regime: for every
$1 \le L < N - 1$, $K \ge 2$, and finite order $0 < \alpha < \infty$, there exists $\delta > 0$
such that for all $D \in [1, 1 + \delta) \subseteq [1, 1 / C)$, the alternative PIR scheme incurs
strictly less Rényi leakage than the symmetric TSC scheme. -/
theorem alt_lt_tsc_renyiLeakage_near_one_ofReal {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L < N - 1) {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (pirCapacity N K)⁻¹ - 1 ∧
      ∀ D (hD : D ∈ Set.Ico (1 : ℝ) (1 + δ))
        (hD₂a : D ≤ 1 + (L : ℝ)⁻¹) (hD₂t : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹),
        renyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 D hD.1 hD₂a)
            (altUniformRef N K L hN) <
          renyiLeakage (ENNReal.ofReal α) (tscOptimalPMF N K hN hK D hD.1 hD₂t)
            (tscUniformRef N K hN) := by
  simpa using alt_lt_tsc_scaled_near_one_ofReal hN hK hL1 hLN (c₁ := 1) (c₂ := 1) hα
    (by simpa using alt_lt_tsc_renyiLeakage_at_one_ofReal hN hK hL1 hLN hα)

/-- Max-divergence ($\alpha = \infty$) superiority in the low-download-cost regime: for every
$1 \le L < N - 1$ and $K \ge 2$, there exists $\delta > 0$ such that on $[1, 1 + \delta)$, the
alternative PIR scheme incurs strictly less max-divergence leakage than symmetric TSC. -/
theorem alt_lt_tsc_renyiLeakage_near_one_top {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L < N - 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (pirCapacity N K)⁻¹ - 1 ∧
      ∀ D (hD : D ∈ Set.Ico (1 : ℝ) (1 + δ))
        (hD₂a : D ≤ 1 + (L : ℝ)⁻¹) (hD₂t : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹),
        renyiLeakage ∞ (altOptimalPMF N K L hN hK hL1 D hD.1 hD₂a) (altUniformRef N K L hN) <
          renyiLeakage ∞ (tscOptimalPMF N K hN hK D hD.1 hD₂t) (tscUniformRef N K hN) := by
  simpa using alt_lt_tsc_scaled_near_one_top hN hK hL1 hLN (c₁ := 1) (c₂ := 1)
    (by simpa using alt_lt_tsc_renyiLeakage_at_one_top hN hK hL1 hLN)

/-- Normalized Rényi-divergence superiority in the low-download-cost regime: for every
$1 \le L < N - 1$, $K \ge 2$, and finite order $0 < \alpha < \infty$, there exists $\delta > 0$
such that for all $D \in [1, 1 + \delta)$, the alternative PIR scheme achieves strictly lower
normalized Rényi leakage $\bar{\rho}_\alpha$ than symmetric TSC. -/
theorem alt_lt_tsc_normalizedRenyiLeakage_near_one_ofReal {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L < N - 1) {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (pirCapacity N K)⁻¹ - 1 ∧
      ∀ D (hD : D ∈ Set.Ico (1 : ℝ) (1 + δ))
        (hD₂a : D ≤ 1 + (L : ℝ)⁻¹) (hD₂t : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹),
        normalizedRenyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 D hD.1 hD₂a)
            (altUniformRef N K L hN) <
          normalizedRenyiLeakage (ENNReal.ofReal α) (tscOptimalPMF N K hN hK D hD.1 hD₂t)
            (tscUniformRef N K hN) := by
  have hM_alt : 0 < N * (L + 1) ^ (K - 1) := Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L) _)
  have hM_tsc : 0 < N ^ K := pow_pos (by omega) K
  have h1 := alt_lt_tsc_normalizedRenyiLeakage_at_one_ofReal hN hK hL1 hLN hα
  dsimp only at h1
  rw [altUniformRef_def, normalizedRenyiLeakage_uniform_eq hM_alt, ← altUniformRef_def N K L hN,
    tscUniformRef_def, normalizedRenyiLeakage_uniform_eq hM_tsc, ← tscUniformRef_def N K hN] at h1
  obtain ⟨δ, hδ, hδC, hfg⟩ := alt_lt_tsc_scaled_near_one_ofReal hN hK hL1 hLN
    (c₁ := (Real.log ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ))⁻¹)
    (c₂ := (Real.log ((N ^ K : ℕ) : ℝ))⁻¹) hα (by simpa [div_eq_inv_mul] using h1)
  refine ⟨δ, hδ, hδC, fun D hD hD₂a hD₂t ↦ ?_⟩
  rw [altUniformRef_def, normalizedRenyiLeakage_uniform_eq hM_alt, ← altUniformRef_def N K L hN,
    tscUniformRef_def, normalizedRenyiLeakage_uniform_eq hM_tsc, ← tscUniformRef_def N K hN]
  simpa [div_eq_inv_mul] using hfg D hD hD₂a hD₂t

/-- Normalized max-divergence ($\alpha = \infty$) superiority in the low-download-cost regime:
for every $1 \le L < N - 1$ and $K \ge 2$, there exists $\delta > 0$ such that on $[1, 1 + \delta)$,
the alternative PIR scheme achieves strictly lower normalized max-divergence leakage
$\bar{\rho}_\infty$ than symmetric TSC. -/
theorem alt_lt_tsc_normalizedRenyiLeakage_near_one_top {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L < N - 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (pirCapacity N K)⁻¹ - 1 ∧
      ∀ D (hD : D ∈ Set.Ico (1 : ℝ) (1 + δ))
        (hD₂a : D ≤ 1 + (L : ℝ)⁻¹) (hD₂t : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹),
        normalizedRenyiLeakage ∞ (altOptimalPMF N K L hN hK hL1 D hD.1 hD₂a)
            (altUniformRef N K L hN) <
          normalizedRenyiLeakage ∞ (tscOptimalPMF N K hN hK D hD.1 hD₂t)
            (tscUniformRef N K hN) := by
  have hM_alt : 0 < N * (L + 1) ^ (K - 1) := Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L) _)
  have hM_tsc : 0 < N ^ K := pow_pos (by omega) K
  have h1 := alt_lt_tsc_normalizedRenyiLeakage_at_one_top hN hK hL1 hLN
  dsimp only at h1
  rw [altUniformRef_def, normalizedRenyiLeakage_uniform_eq hM_alt, ← altUniformRef_def N K L hN,
    tscUniformRef_def, normalizedRenyiLeakage_uniform_eq hM_tsc, ← tscUniformRef_def N K hN] at h1
  obtain ⟨δ, hδ, hδC, hfg⟩ := alt_lt_tsc_scaled_near_one_top hN hK hL1 hLN
    (c₁ := (Real.log ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ))⁻¹)
    (c₂ := (Real.log ((N ^ K : ℕ) : ℝ))⁻¹) (by simpa [div_eq_inv_mul] using h1)
  refine ⟨δ, hδ, hδC, fun D hD hD₂a hD₂t ↦ ?_⟩
  rw [altUniformRef_def, normalizedRenyiLeakage_uniform_eq hM_alt, ← altUniformRef_def N K L hN,
    tscUniformRef_def, normalizedRenyiLeakage_uniform_eq hM_tsc, ← tscUniformRef_def N K hN]
  simpa [div_eq_inv_mul] using hfg D hD hD₂a hD₂t

/-- Maximal-leakage superiority in the low-download-cost regime: for every $1 \le L < N - 1$ and
$K \ge 2$, there exists $\delta > 0$ such that on $[1, 1 + \delta)$, the alternative PIR scheme
incurs strictly less maximal leakage than the symmetric TSC scheme at every database. -/
theorem alt_lt_tsc_maximalLeakage_near_one {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L < N - 1) (A : Type*) [AddCommGroup A] :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (pirCapacity N K)⁻¹ - 1 ∧
      ∀ D (hD : D ∈ Set.Ico (1 : ℝ) (1 + δ))
        (hD₂a : D ≤ 1 + (L : ℝ)⁻¹) (hD₂t : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹) (n n' : Fin N),
        (subsetSumPIRProtocol K N L hN (by omega) A).maximalLeakage
            (altOptimalPMF N K L hN hK hL1 D hD.1 hD₂a) n <
          (symmetricTSCProtocol K N hN (by omega) A).maximalLeakage
            (tscOptimalPMF N K hN hK D hD.1 hD₂t) n' := by
  let n₀ : Fin N := ⟨0, by omega⟩
  have h1 := alt_lt_tsc_maximalLeakage_at_one hN hK hL1 hLN A n₀ n₀
  have hDu_alt1 : (1 : ℝ) ≤ altUniformDownloadCost L K :=
    (one_lt_altUniformDownloadCost_and_lt hN hK hL1).1.le
  dsimp only at h1
  rw [alt_maximalLeakage_eq hN hK hL1 hLN.le A le_rfl hDu_alt1 n₀,
    tscOptimalPMF_maximalLeakage hN hK A le_rfl (one_le_inv_pirCapacity (by omega)) n₀] at h1
  obtain ⟨δ, hδ, hδC, hfg⟩ := exists_Ico_lt_of_continuousAt_one hN hK
    (twoLevelMaxLCurve_continuousAt_one (N := N) (M := N * (L + 1) ^ (K - 1))
      (C := N + (K - 1) * L) (L := L) (by omega) (Nat.add_pos_left (by omega) _))
    (twoLevelMaxLCurve_continuousAt_one (N := N) (M := N ^ K) (C := N + (K - 1) * (N - 1))
      (L := N - 1) (by omega) (Nat.add_pos_left (by omega) _))
    (by simpa [twoLevelMaxLCurve] using h1)
  refine ⟨δ, hδ, hδC, fun D hD hD₂a hD₂t n n' ↦ ?_⟩
  have hDC : D ≤ (pirCapacity N K)⁻¹ := hD.2.le.trans (by linarith)
  have hDu_alt : D ≤ altUniformDownloadCost L K :=
    hDC.trans (inv_pirCapacity_lt_altUniformDownloadCost hL1 hLN hK).1.le
  rw [show (subsetSumPIRProtocol K N L hN (by omega) A).maximalLeakage _ n =
        twoLevelMaxLCurve N (N * (L + 1) ^ (K - 1)) (N + (K - 1) * L) L D by
      simpa [twoLevelMaxLCurve] using alt_maximalLeakage_eq hN hK hL1 hLN.le A hD.1 hDu_alt n,
    show (symmetricTSCProtocol K N hN (by omega) A).maximalLeakage _ n' =
        twoLevelMaxLCurve N (N ^ K) (N + (K - 1) * (N - 1)) (N - 1) D by
      simpa [twoLevelMaxLCurve] using tscOptimalPMF_maximalLeakage hN hK A hD.1 hDC n']
  exact hfg D hD

private lemma alt_strictMono_L_aux {N K L₁ L₂ : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL₁ : 1 ≤ L₁)
    (hL₁₂ : L₁ < L₂) {α : ℝ≥0∞} (hα : 0 < α) :
    let hD₂_1 : (1 : ℝ) ≤ 1 + (L₁ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_2 : (1 : ℝ) ≤ 1 + (L₂ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    renyiLeakage α (altOptimalPMF N K L₁ hN hK hL₁ 1 le_rfl hD₂_1) (altUniformRef N K L₁ hN) <
      renyiLeakage α (altOptimalPMF N K L₂ hN hK (by omega) 1 le_rfl hD₂_2)
        (altUniformRef N K L₂ hN) := by
  intro hD₂_1 hD₂_2
  rw [alt_renyiLeakage_one hN hK hL₁ hα, alt_renyiLeakage_one hN hK (by omega) hα]
  exact Real.log_lt_log (by positivity)
    (by exact_mod_cast Nat.pow_lt_pow_left (by omega : L₁ + 1 < L₂ + 1) (by omega : K - 1 ≠ 0))

private lemma alt_norm_strictMono_L_aux {N K L₁ L₂ : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL₁ : 1 ≤ L₁)
    (hL₁₂ : L₁ < L₂) {α : ℝ≥0∞} (hα : 0 < α) :
    let hD₂_1 : (1 : ℝ) ≤ 1 + (L₁ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_2 : (1 : ℝ) ≤ 1 + (L₂ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    normalizedRenyiLeakage α (altOptimalPMF N K L₁ hN hK hL₁ 1 le_rfl hD₂_1)
        (altUniformRef N K L₁ hN) <
      normalizedRenyiLeakage α (altOptimalPMF N K L₂ hN hK (by omega) 1 le_rfl hD₂_2)
        (altUniformRef N K L₂ hN) := by
  intro hD₂_1 hD₂_2
  rw [alt_normalizedRenyiLeakage_one hN hK hL₁ hα,
    alt_normalizedRenyiLeakage_one hN hK (by omega) hα]
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hKpos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hlogL : 0 < Real.log (L₁ + 1 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L₁ + 1))
  have hlt : Real.log (L₁ + 1 : ℝ) < Real.log (L₂ + 1 : ℝ) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast (by omega : L₁ + 1 < L₂ + 1))
  exact frac_div_add_strictMono hlogN (mul_pos hKpos hlogL) (mul_lt_mul_of_pos_left hlt hKpos)

/-- At $D = 1$, for $K \ge 2$, the unnormalized Rényi leakage of the alternative PIR scheme
strictly increases with message length $1 \le L_1 < L_2$ for all finite orders
$0 < \alpha < \infty$. -/
theorem alt_renyiLeakage_at_one_strictMono_L_ofReal {N K L₁ L₂ : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL₁ : 1 ≤ L₁) (hL₁₂ : L₁ < L₂) {α : ℝ} (hα : 0 < α) :
    let hD₂_1 : (1 : ℝ) ≤ 1 + (L₁ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_2 : (1 : ℝ) ≤ 1 + (L₂ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    renyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L₁ hN hK hL₁ 1 le_rfl hD₂_1)
        (altUniformRef N K L₁ hN) <
      renyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L₂ hN hK (by omega) 1 le_rfl hD₂_2)
        (altUniformRef N K L₂ hN) :=
  alt_strictMono_L_aux hN hK hL₁ hL₁₂ (by simpa)

/-- At $D = 1$, for $K \ge 2$, the max-divergence leakage ($\alpha = \infty$) of the alternative
PIR scheme strictly increases with message length $1 \le L_1 < L_2$. -/
theorem alt_renyiLeakage_at_one_strictMono_L_top {N K L₁ L₂ : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL₁ : 1 ≤ L₁) (hL₁₂ : L₁ < L₂) :
    let hD₂_1 : (1 : ℝ) ≤ 1 + (L₁ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_2 : (1 : ℝ) ≤ 1 + (L₂ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    renyiLeakage ∞ (altOptimalPMF N K L₁ hN hK hL₁ 1 le_rfl hD₂_1) (altUniformRef N K L₁ hN) <
      renyiLeakage ∞ (altOptimalPMF N K L₂ hN hK (by omega) 1 le_rfl hD₂_2)
        (altUniformRef N K L₂ hN) :=
  alt_strictMono_L_aux hN hK hL₁ hL₁₂ (by simp)

/-- At $D = 1$, for $K \ge 2$, the normalized Rényi leakage of the alternative PIR scheme strictly
increases with message length $1 \le L_1 < L_2$ for all finite orders $0 < \alpha < \infty$. -/
theorem alt_normalizedRenyiLeakage_at_one_strictMono_L_ofReal {N K L₁ L₂ : ℕ} (hN : 2 ≤ N)
    (hK : 2 ≤ K) (hL₁ : 1 ≤ L₁) (hL₁₂ : L₁ < L₂) {α : ℝ} (hα : 0 < α) :
    let hD₂_1 : (1 : ℝ) ≤ 1 + (L₁ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_2 : (1 : ℝ) ≤ 1 + (L₂ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    normalizedRenyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L₁ hN hK hL₁ 1 le_rfl hD₂_1)
        (altUniformRef N K L₁ hN) <
      normalizedRenyiLeakage (ENNReal.ofReal α)
        (altOptimalPMF N K L₂ hN hK (by omega) 1 le_rfl hD₂_2) (altUniformRef N K L₂ hN) :=
  alt_norm_strictMono_L_aux hN hK hL₁ hL₁₂ (by simpa)

/-- At $D = 1$, for $K \ge 2$, the normalized max-divergence leakage ($\alpha = \infty$) of the
alternative PIR scheme strictly increases with message length $1 \le L_1 < L_2$. -/
theorem alt_normalizedRenyiLeakage_at_one_strictMono_L_top {N K L₁ L₂ : ℕ} (hN : 2 ≤ N)
    (hK : 2 ≤ K) (hL₁ : 1 ≤ L₁) (hL₁₂ : L₁ < L₂) :
    let hD₂_1 : (1 : ℝ) ≤ 1 + (L₁ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_2 : (1 : ℝ) ≤ 1 + (L₂ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    normalizedRenyiLeakage ∞ (altOptimalPMF N K L₁ hN hK hL₁ 1 le_rfl hD₂_1)
        (altUniformRef N K L₁ hN) <
      normalizedRenyiLeakage ∞
        (altOptimalPMF N K L₂ hN hK (by omega) 1 le_rfl hD₂_2) (altUniformRef N K L₂ hN) :=
  alt_norm_strictMono_L_aux hN hK hL₁ hL₁₂ (by simp)

/-- At $D = 1$, for $K \ge 2$ and $1 \le L_1 < L_2 \le N - 1$, the maximal leakage of the
alternative PIR scheme strictly increases with message length. -/
theorem alt_maximalLeakage_at_one_strictMono_L {K N L₁ L₂ : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL₁ : 1 ≤ L₁) (hL₁₂ : L₁ < L₂) (hL₂ : L₂ ≤ N - 1) (A : Type*) [AddCommGroup A]
    (n₁ n₂ : Fin N) :
    let hD₂_1 : (1 : ℝ) ≤ 1 + (L₁ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let hD₂_2 : (1 : ℝ) ≤ 1 + (L₂ : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    (subsetSumPIRProtocol K N L₁ hN (by omega) A).maximalLeakage
        (altOptimalPMF N K L₁ hN hK hL₁ 1 le_rfl hD₂_1) n₁ <
      (subsetSumPIRProtocol K N L₂ hN (by omega) A).maximalLeakage
        (altOptimalPMF N K L₂ hN hK (by omega) 1 le_rfl hD₂_2) n₂ := by
  intro hD₂_1 hD₂_2
  rw [alt_maximalLeakage_eq hN hK hL₁ (by omega) A le_rfl
      (one_lt_altUniformDownloadCost_and_lt hN hK hL₁).1.le n₁,
    alt_maximalLeakage_eq hN hK (by omega) hL₂ A le_rfl
      (one_lt_altUniformDownloadCost_and_lt hN hK (by omega)).1.le n₂]
  simp only [sub_self, mul_zero, zero_div, add_zero, sub_zero, one_div]
  refine Real.log_lt_log (by positivity) (mul_lt_mul_of_pos_right ?_ (inv_pos.2 (by positivity)))
  exact_mod_cast Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hL₁₂ (by omega)) N

/-- As the message length shortens ($1 \le L_1 < L_2$), there exists a low-download-cost window
$[1, 1 + \delta) \subseteq [1, 1 / C)$ on which the shorter-$L_1$ alternative scheme achieves
strictly lower unnormalized Rényi leakage for finite $0 < \alpha < \infty$. -/
theorem alt_lt_alt_renyiLeakage_near_one_ofReal {N K L₁ L₂ : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL₁ : 1 ≤ L₁) (hL₁₂ : L₁ < L₂) {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (pirCapacity N K)⁻¹ - 1 ∧
      ∀ D (hD : D ∈ Set.Ico (1 : ℝ) (1 + δ))
        (hD₂a : D ≤ 1 + (L₁ : ℝ)⁻¹) (hD₂b : D ≤ 1 + (L₂ : ℝ)⁻¹),
        renyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L₁ hN hK hL₁ D hD.1 hD₂a)
            (altUniformRef N K L₁ hN) <
          renyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L₂ hN hK (by omega) D hD.1 hD₂b)
            (altUniformRef N K L₂ hN) := by
  have hM₁ := lt_mul_succ_pow_of_pos (by omega : 0 < N) hK hL₁
  have hM₂ := lt_mul_succ_pow_of_pos (by omega : 0 < N) hK (by omega : 1 ≤ L₂)
  have h1 := alt_renyiLeakage_at_one_strictMono_L_ofReal hN hK hL₁ hL₁₂ hα
  dsimp only at h1
  rw [altOptimalPMF_def, altUniformRef_def, altOptimalPMF_def, altUniformRef_def] at h1
  obtain ⟨δ, hδ, hδC, hfg⟩ := twoLevel_scaled_near_one_ofReal hN hK hL₁ (by omega : 1 ≤ L₂)
    hM₁ hM₂ (c₁ := 1) (c₂ := 1) hα (by simpa using h1)
  refine ⟨δ, hδ, hδC, fun D hD hD₂a hD₂b ↦ ?_⟩
  rw [altOptimalPMF_def, altUniformRef_def, altOptimalPMF_def, altUniformRef_def]
  simpa using hfg D hD hD₂a hD₂b

/-- As the message length shortens ($1 \le L_1 < L_2$), there exists a low-download-cost window
$[1, 1 + \delta) \subseteq [1, 1 / C)$ on which the shorter-$L_1$ alternative scheme achieves
strictly lower normalized Rényi leakage $\bar{\rho}_\alpha$ for finite $0 < \alpha < \infty$. -/
theorem alt_lt_alt_normalizedRenyiLeakage_near_one_ofReal {N K L₁ L₂ : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL₁ : 1 ≤ L₁) (hL₁₂ : L₁ < L₂) {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (pirCapacity N K)⁻¹ - 1 ∧
      ∀ D (hD : D ∈ Set.Ico (1 : ℝ) (1 + δ))
        (hD₂a : D ≤ 1 + (L₁ : ℝ)⁻¹) (hD₂b : D ≤ 1 + (L₂ : ℝ)⁻¹),
        normalizedRenyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L₁ hN hK hL₁ D hD.1 hD₂a)
            (altUniformRef N K L₁ hN) <
          normalizedRenyiLeakage (ENNReal.ofReal α)
            (altOptimalPMF N K L₂ hN hK (by omega) D hD.1 hD₂b) (altUniformRef N K L₂ hN) := by
  have hM₁_pos : 0 < N * (L₁ + 1) ^ (K - 1) := Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L₁) _)
  have hM₂_pos : 0 < N * (L₂ + 1) ^ (K - 1) := Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L₂) _)
  have hM₁ := lt_mul_succ_pow_of_pos (by omega : 0 < N) hK hL₁
  have hM₂ := lt_mul_succ_pow_of_pos (by omega : 0 < N) hK (by omega : 1 ≤ L₂)
  have h1 := alt_normalizedRenyiLeakage_at_one_strictMono_L_ofReal hN hK hL₁ hL₁₂ hα
  dsimp only at h1
  rw [altUniformRef_def N K L₁ hN, normalizedRenyiLeakage_uniform_eq hM₁_pos,
    altUniformRef_def N K L₂ hN, normalizedRenyiLeakage_uniform_eq hM₂_pos,
    altOptimalPMF_def, altOptimalPMF_def] at h1
  obtain ⟨δ, hδ, hδC, hfg⟩ := twoLevel_scaled_near_one_ofReal hN hK hL₁ (by omega : 1 ≤ L₂)
    hM₁ hM₂ (c₁ := (Real.log ((N * (L₁ + 1) ^ (K - 1) : ℕ) : ℝ))⁻¹)
    (c₂ := (Real.log ((N * (L₂ + 1) ^ (K - 1) : ℕ) : ℝ))⁻¹) hα
    (by simpa [div_eq_inv_mul] using h1)
  refine ⟨δ, hδ, hδC, fun D hD hD₂a hD₂b ↦ ?_⟩
  rw [altUniformRef_def N K L₁ hN, normalizedRenyiLeakage_uniform_eq hM₁_pos,
    altUniformRef_def N K L₂ hN, normalizedRenyiLeakage_uniform_eq hM₂_pos,
    altOptimalPMF_def, altOptimalPMF_def]
  simpa [div_eq_inv_mul] using hfg D hD hD₂a hD₂b

end Papers.arxiv_2105_08114
