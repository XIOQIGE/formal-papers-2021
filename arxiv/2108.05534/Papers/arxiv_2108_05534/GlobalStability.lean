module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Nam Phong, "Global behavior of positive
   solutions of a third order difference equations system", arXiv:2108.05534,
   https://arxiv.org/abs/2108.05534. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2108_05534.Boundedness
public import Papers.arxiv_2108_05534.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global Behavior and Asymptotic Stability of the Positive Equilibrium

This module formalizes Section 4 of Mai Nam Phong, *Global behavior of positive solutions of a
third order difference equations system* (`arXiv:2108.05534`), establishing global attractivity,
local asymptotic stability via diagonal similarity scaling of the Jacobian, and global asymptotic
stability of the unique positive equilibrium $(\bar{x}, \bar{y}) = (\alpha + 1, \alpha + 1)$ for
$\alpha > 1$ and $0 < p, q \le 1$:

- **Theorem 4.1**: every positive solution $\{(x_n, y_n)\}_{n=-2}^\infty$ of
  `\eqref{E:pt1}` converges to $(\alpha + 1, \alpha + 1)$ as $n \to \infty$, proved via the
  $\liminf$/$\limsup$ inequalities `\eqref{E:pt35}`–`\eqref{E:pt43}`
  (`theorem_4_1_global_attractor`).
- **Diagonal similarity spectral bound (`\eqref{E:pt440}`–`\eqref{E:pt50}`)**: conjugating
  $A = \mathrm{jacobianAtEquilibrium}\,\alpha\,p\,q$ by
  $D = \mathrm{diag}(1, 1 - 2\epsilon, 1 - 3\epsilon, 1, 1 - 2\epsilon, 1 - 3\epsilon)$ for
  $0 < \epsilon < \min\{\frac{\alpha+1-2p}{3(\alpha+1)}, \frac{\alpha+1-2q}{3(\alpha+1)}\}$
  yields $\|D A D^{-1}\|_\infty < 1$ (`row_abs_sum_diagSimilarJacobian_lt_one`), showing every
  complex eigenvalue $\lambda$ of $A$ satisfies $\|\lambda\| < 1$
  (`jacobianAtEquilibrium_eigenvalue_norm_lt_one`) and $A$ is Schur stable
  (`jacobianAtEquilibrium_isSchurStable`).
- **Fréchet differentiability and Theorem 4.2**: `stateStepMap α p q` is
  Fréchet differentiable at `equilibriumVec α` with derivative `jacobianAtEquilibrium α p q`
  (`hasFDerivAt_stateStepMap_equilibriumVec`), so `equilibriumVec α` is discrete-time locally
  asymptotically stable (`theorem_4_2_locally_asymptotically_stable`).
- **Theorem 4.3**: combining Theorems 4.1 and 4.2, `equilibriumVec α` is
  discrete-time globally asymptotically stable in `positiveStateSet`
  (`theorem_4_3_globally_asymptotically_stable`).

## Main declarations

- `Papers.arxiv_2108_05534.theorem_4_1_global_attractor`
- `Papers.arxiv_2108_05534.diagWeights`, `Papers.arxiv_2108_05534.diagSimilarJacobian`
- `Papers.arxiv_2108_05534.jacobianAtEquilibrium_eigenvalue_norm_lt_one`
- `Papers.arxiv_2108_05534.jacobianAtEquilibrium_isSchurStable`
- `Papers.arxiv_2108_05534.hasFDerivAt_stateStepMap_equilibriumVec`
- `Papers.arxiv_2108_05534.theorem_4_2_locally_asymptotically_stable`
- `Papers.arxiv_2108_05534.theorem_4_3_globally_asymptotically_stable`

## Source correspondence

Corresponds to `Phonghptspht08_8_2021.tex`, Section 4:
- Theorem 4.1 (`\label{T:dl2}`, `\eqref{E:pt35}`–`\eqref{E:pt43}`):
  `theorem_4_1_global_attractor`.
- Theorem 4.2 (`\label{T:dl3}`, `\eqref{E:pt440}`–`\eqref{E:pt50}`):
  `diagWeights`, `diagSimilarJacobian`, `row_abs_sum_diagSimilarJacobian_lt_one`,
  `jacobianAtEquilibrium_eigenvalue_norm_lt_one`, `jacobianAtEquilibrium_isSchurStable`,
  `hasFDerivAt_stateStepMap_equilibriumVec`, `theorem_4_2_locally_asymptotically_stable`.
- Theorem 4.3: `theorem_4_3_globally_asymptotically_stable`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Papers.arxiv_2108_05534

/-! ### 1. Theorem 4.1: Global attractivity of the equilibrium -/

private lemma isBoundedUnder_le_of_eventually_le {u : ℕ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᶠ n in atTop, u n ≤ M) :
    IsBoundedUnder (· ≤ ·) atTop u := by
  rw [eventually_atTop] at hM
  obtain ⟨N, hN⟩ := hM
  refine ⟨M + ∑ i ∈ Finset.range N, |u i|, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, |u i| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hn : N ≤ n
  · linarith [hN n hn]
  · push Not at hn
    have hle : |u n| ≤ ∑ i ∈ Finset.range N, |u i| :=
      Finset.single_le_sum (f := fun i ↦ |u i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hn)
    linarith [le_abs_self (u n)]

private lemma isBoundedUnder_ge_of_nonneg {u : ℕ → ℝ} (hu : ∀ n : ℕ, 0 ≤ u n) :
    IsBoundedUnder (· ≥ ·) atTop u :=
  ⟨0, eventually_map.mpr (Eventually.of_forall hu)⟩

private lemma liminf_ge_alpha_add_rpow_div {α p : ℝ} (hp : 0 < p)
    {u w : ℕ → ℝ}
    (hu_eq : ∀ n : ℕ, u (n + 3) = α + (w (n + 2)) ^ p / (w n) ^ p)
    (hu_cobdd : IsCoboundedUnder (· ≥ ·) atTop u)
    (hw_pos : ∀ n : ℕ, 0 < w n)
    (hw_bdd_le : IsBoundedUnder (· ≤ ·) atTop w)
    (hw_bdd_ge : IsBoundedUnder (· ≥ ·) atTop w)
    (hl_pos : 0 < Filter.liminf w atTop) :
    α + (Filter.liminf w atTop) ^ p / (Filter.limsup w atTop) ^ p ≤ Filter.liminf u atTop := by
  set l : ℝ := Filter.liminf w atTop
  set L : ℝ := Filter.limsup w atTop
  have hlL : l ≤ L := Filter.liminf_le_limsup hw_bdd_le hw_bdd_ge
  have hL_pos : 0 < L := hl_pos.trans_le hlL
  have hab_bound :
      ∀ a b : ℝ, 0 < a → a < l → L < b → α + a ^ p / b ^ p ≤ Filter.liminf u atTop := by
    intro a b ha hal hLb
    have hb_pos : 0 < b := ha.trans (hal.trans (hlL.trans_lt hLb))
    have ev_lo : ∀ᶠ n in atTop, a < w n := eventually_lt_of_lt_liminf hal hw_bdd_ge
    have ev_hi : ∀ᶠ n in atTop, w n < b := eventually_lt_of_limsup_lt hLb hw_bdd_le
    have ev_lo2 : ∀ᶠ n in atTop, a < w (n + 2) := (tendsto_add_atTop_nat 2).eventually ev_lo
    have ev_u3 : ∀ᶠ n in atTop, α + a ^ p / b ^ p ≤ u (n + 3) := by
      filter_upwards [ev_lo2, ev_hi] with n hwn2 hwn
      rw [hu_eq n]
      have hnum : a ^ p < (w (n + 2)) ^ p := Real.rpow_lt_rpow ha.le hwn2 hp
      have hden : (w n) ^ p < b ^ p := Real.rpow_lt_rpow (hw_pos n).le hwn hp
      have hdiv : a ^ p / b ^ p ≤ (w (n + 2)) ^ p / (w n) ^ p := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hb_pos p) (Real.rpow_pos_of_pos (hw_pos n) p)]
        exact mul_le_mul hnum.le hden.le (Real.rpow_nonneg (hw_pos n).le p)
          (Real.rpow_nonneg (ha.trans hwn2).le p)
      linarith
    have ev_u : ∀ᶠ n in atTop, α + a ^ p / b ^ p ≤ u n := by
      rw [eventually_atTop] at ev_u3 ⊢
      obtain ⟨N, hN⟩ := ev_u3
      refine ⟨N + 3, fun m hm ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      exact hN k (by omega)
    exact Filter.le_liminf_of_le hu_cobdd ev_u
  let aSeq : ℕ → ℝ := fun k ↦ l - (l / 2) * (1 / 2 : ℝ) ^ k
  let bSeq : ℕ → ℝ := fun k ↦ L + (1 / 2 : ℝ) ^ k
  have ha_tendsto : Tendsto aSeq atTop (𝓝 l) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [aSeq] using tendsto_const_nhds.sub (hpow.const_mul (l / 2))
  have hb_tendsto : Tendsto bSeq atTop (𝓝 L) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [bSeq] using tendsto_const_nhds.add hpow
  have hlim : Tendsto (fun k : ℕ ↦ α + (aSeq k) ^ p / (bSeq k) ^ p) atTop
      (𝓝 (α + l ^ p / L ^ p)) := by
    refine tendsto_const_nhds.add (Tendsto.div ?_ ?_ (Real.rpow_pos_of_pos hL_pos p).ne')
    · exact (Real.continuousAt_rpow_const _ _ (Or.inl hl_pos.ne')).tendsto.comp ha_tendsto
    · exact (Real.continuousAt_rpow_const _ _ (Or.inl hL_pos.ne')).tendsto.comp hb_tendsto
  refine le_of_tendsto' hlim fun k ↦ ?_
  have hhalf_pos : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have hhalf_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha_pos : 0 < aSeq k := by dsimp [aSeq]; nlinarith
  have ha_lt : aSeq k < l := by dsimp [aSeq]; nlinarith
  have hb_gt : L < bSeq k := by dsimp [bSeq]; linarith
  exact hab_bound (aSeq k) (bSeq k) ha_pos ha_lt hb_gt

private lemma limsup_le_alpha_add_rpow_div {α p : ℝ} (hp : 0 < p)
    {u w : ℕ → ℝ}
    (hu_eq : ∀ n : ℕ, u (n + 3) = α + (w (n + 2)) ^ p / (w n) ^ p)
    (hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u)
    (hw_pos : ∀ n : ℕ, 0 < w n)
    (hw_bdd_le : IsBoundedUnder (· ≤ ·) atTop w)
    (hw_bdd_ge : IsBoundedUnder (· ≥ ·) atTop w)
    (hl_pos : 0 < Filter.liminf w atTop) :
    Filter.limsup u atTop ≤ α + (Filter.limsup w atTop) ^ p / (Filter.liminf w atTop) ^ p := by
  set l : ℝ := Filter.liminf w atTop
  set L : ℝ := Filter.limsup w atTop
  have hlL : l ≤ L := Filter.liminf_le_limsup hw_bdd_le hw_bdd_ge
  have hL_pos : 0 < L := hl_pos.trans_le hlL
  have hab_bound :
      ∀ a b : ℝ, 0 < a → a < l → L < b → Filter.limsup u atTop ≤ α + b ^ p / a ^ p := by
    intro a b ha hal hLb
    have hb_pos : 0 < b := ha.trans (hal.trans (hlL.trans_lt hLb))
    have ev_lo : ∀ᶠ n in atTop, a < w n := eventually_lt_of_lt_liminf hal hw_bdd_ge
    have ev_hi : ∀ᶠ n in atTop, w n < b := eventually_lt_of_limsup_lt hLb hw_bdd_le
    have ev_hi2 : ∀ᶠ n in atTop, w (n + 2) < b := (tendsto_add_atTop_nat 2).eventually ev_hi
    have ev_u3 : ∀ᶠ n in atTop, u (n + 3) ≤ α + b ^ p / a ^ p := by
      filter_upwards [ev_lo, ev_hi2] with n hwn hwn2
      rw [hu_eq n]
      have hnum : (w (n + 2)) ^ p < b ^ p := Real.rpow_lt_rpow (hw_pos (n + 2)).le hwn2 hp
      have hden : a ^ p < (w n) ^ p := Real.rpow_lt_rpow ha.le hwn hp
      have hdiv : (w (n + 2)) ^ p / (w n) ^ p ≤ b ^ p / a ^ p := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (hw_pos n) p) (Real.rpow_pos_of_pos ha p)]
        exact mul_le_mul hnum.le hden.le (Real.rpow_nonneg ha.le p)
          (Real.rpow_nonneg hb_pos.le p)
      linarith
    have ev_u : ∀ᶠ n in atTop, u n ≤ α + b ^ p / a ^ p := by
      rw [eventually_atTop] at ev_u3 ⊢
      obtain ⟨N, hN⟩ := ev_u3
      refine ⟨N + 3, fun m hm ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      exact hN k (by omega)
    exact Filter.limsup_le_of_le hu_cobdd ev_u
  let aSeq : ℕ → ℝ := fun k ↦ l - (l / 2) * (1 / 2 : ℝ) ^ k
  let bSeq : ℕ → ℝ := fun k ↦ L + (1 / 2 : ℝ) ^ k
  have ha_tendsto : Tendsto aSeq atTop (𝓝 l) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [aSeq] using tendsto_const_nhds.sub (hpow.const_mul (l / 2))
  have hb_tendsto : Tendsto bSeq atTop (𝓝 L) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [bSeq] using tendsto_const_nhds.add hpow
  have hlim : Tendsto (fun k : ℕ ↦ α + (bSeq k) ^ p / (aSeq k) ^ p) atTop
      (𝓝 (α + L ^ p / l ^ p)) := by
    refine tendsto_const_nhds.add (Tendsto.div ?_ ?_ (Real.rpow_pos_of_pos hl_pos p).ne')
    · exact (Real.continuousAt_rpow_const _ _ (Or.inl hL_pos.ne')).tendsto.comp hb_tendsto
    · exact (Real.continuousAt_rpow_const _ _ (Or.inl hl_pos.ne')).tendsto.comp ha_tendsto
  refine ge_of_tendsto' hlim fun k ↦ ?_
  have hhalf_pos : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have hhalf_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha_pos : 0 < aSeq k := by dsimp [aSeq]; nlinarith
  have ha_lt : aSeq k < l := by dsimp [aSeq]; nlinarith
  have hb_gt : L < bSeq k := by dsimp [bSeq]; linarith
  exact hab_bound (aSeq k) (bSeq k) ha_pos ha_lt hb_gt

private lemma liminf_limsup_eq_alpha_add_one {α p q l₁ L₁ l₂ L₂ : ℝ}
    (hα : 1 < α) (hp1 : p ≤ 1) (hq1 : q ≤ 1)
    (hl₁_pos : 0 < l₁) (hl₂_pos : 0 < l₂) (hl₁_le_L₁ : l₁ ≤ L₁) (hl₂_le_L₂ : l₂ ≤ L₂)
    (hl₁_pow : α + l₂ ^ p / L₂ ^ p ≤ l₁) (hl₂_pow : α + l₁ ^ q / L₁ ^ q ≤ l₂)
    (hL₁_pow : L₁ ≤ α + L₂ ^ p / l₂ ^ p) (hL₂_pow : L₂ ≤ α + L₁ ^ q / l₁ ^ q) :
    l₁ = α + 1 ∧ L₁ = α + 1 ∧ l₂ = α + 1 ∧ L₂ = α + 1 := by
  have hL₁_pos : 0 < L₁ := hl₁_pos.trans_le hl₁_le_L₁
  have hL₂_pos : 0 < L₂ := hl₂_pos.trans_le hl₂_le_L₂
  have hl₂_div : l₂ / L₂ ≤ l₂ ^ p / L₂ ^ p := by
    rw [← Real.div_rpow hl₂_pos.le hL₂_pos.le]
    have hle1 : l₂ / L₂ ≤ 1 := (div_le_one hL₂_pos).mpr hl₂_le_L₂
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hl₂_pos hL₂_pos) hle1 hp1
  have hl₁_div : l₁ / L₁ ≤ l₁ ^ q / L₁ ^ q := by
    rw [← Real.div_rpow hl₁_pos.le hL₁_pos.le]
    have hle1 : l₁ / L₁ ≤ 1 := (div_le_one hL₁_pos).mpr hl₁_le_L₁
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hl₁_pos hL₁_pos) hle1 hq1
  have hL₂_div : L₂ ^ p / l₂ ^ p ≤ L₂ / l₂ := by
    rw [← Real.div_rpow hL₂_pos.le hl₂_pos.le]
    have hge1 : 1 ≤ L₂ / l₂ := (one_le_div hl₂_pos).mpr hl₂_le_L₂
    simpa using Real.rpow_le_rpow_of_exponent_le hge1 hp1
  have hL₁_div : L₁ ^ q / l₁ ^ q ≤ L₁ / l₁ := by
    rw [← Real.div_rpow hL₁_pos.le hl₁_pos.le]
    have hge1 : 1 ≤ L₁ / l₁ := (one_le_div hl₁_pos).mpr hl₁_le_L₁
    simpa using Real.rpow_le_rpow_of_exponent_le hge1 hq1
  have heq36 : α * L₂ + l₂ ≤ l₁ * L₂ := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith : α + l₂ / L₂ ≤ l₁) hL₂_pos.le
    have hsimp : (α + l₂ / L₂) * L₂ = α * L₂ + l₂ := by field_simp [hL₂_pos.ne']
    linarith
  have heq37 : α * L₁ + l₁ ≤ l₂ * L₁ := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith : α + l₁ / L₁ ≤ l₂) hL₁_pos.le
    have hsimp : (α + l₁ / L₁) * L₁ = α * L₁ + l₁ := by field_simp [hL₁_pos.ne']
    linarith
  have heq38 : l₂ * L₁ ≤ α * l₂ + L₂ := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith : L₁ ≤ α + L₂ / l₂) hl₂_pos.le
    have hsimp : (α + L₂ / l₂) * l₂ = α * l₂ + L₂ := by field_simp [hl₂_pos.ne']
    linarith
  have heq39 : l₁ * L₂ ≤ α * l₁ + L₁ := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith : L₂ ≤ α + L₁ / l₁) hl₁_pos.le
    have hsimp : (α + L₁ / l₁) * l₁ = α * l₁ + L₁ := by field_simp [hl₁_pos.ne']
    linarith
  have heq43 : (α - 1) * ((L₂ - l₂) + (L₁ - l₁)) ≤ 0 := by nlinarith
  have hd₂_nn : 0 ≤ L₂ - l₂ := sub_nonneg.mpr hl₂_le_L₂
  have hd₁_nn : 0 ≤ L₁ - l₁ := sub_nonneg.mpr hl₁_le_L₁
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hsum_eq : (L₂ - l₂) + (L₁ - l₁) = 0 := by nlinarith
  have hL₂_eq : L₂ = l₂ := by linarith
  have hL₁_eq : L₁ = l₁ := by linarith
  have hl₁_eq : l₁ = α + 1 := by
    have h1 : α * l₂ + l₂ ≤ l₁ * l₂ := by simpa [hL₂_eq] using heq36
    have h2 : l₁ * l₂ ≤ α * l₁ + l₁ := by simpa [hL₂_eq, hL₁_eq] using heq39
    have h3 : (α + 1) * l₂ ≤ l₁ * l₂ := by linarith
    have h4 : l₁ * l₂ ≤ (α + 1) * l₁ := by linarith
    nlinarith
  have hl₂_eq : l₂ = α + 1 := by
    have h1 : α * l₁ + l₁ ≤ l₂ * l₁ := by simpa [hL₁_eq] using heq37
    have h2 : l₂ * l₁ ≤ α * l₂ + l₂ := by simpa [hL₁_eq, hL₂_eq] using heq38
    have h3 : (α + 1) * l₁ ≤ l₂ * l₁ := by linarith
    have h4 : l₂ * l₁ ≤ (α + 1) * l₂ := by linarith
    nlinarith
  exact ⟨hl₁_eq, hL₁_eq.trans hl₁_eq, hl₂_eq, hL₂_eq.trans hl₂_eq⟩

/-- **Theorem 4.1**: when `1 < α`, `0 < p ≤ 1`, and `0 < q ≤ 1`, every positive
solution `{(x_n, y_n)}_{n=-2}^∞` of `\eqref{E:pt1}` converges to the unique positive equilibrium
`(α + 1, α + 1)` as `n → ∞`. -/
theorem theorem_4_1_global_attractor {α p q : ℝ}
    (hα : 1 < α) (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y) :
    Tendsto (fun n : ℕ ↦ x n) atTop (𝓝 (α + 1)) ∧
      Tendsto (fun n : ℕ ↦ y n) atTop (𝓝 (α + 1)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  obtain ⟨M_x, M_y, hM⟩ := positive_solution_bddAbove_and_persists hα hp0 hp1 hq0 hq1 hsol
  let u : ℕ → ℝ := fun n ↦ x n
  let v : ℕ → ℝ := fun n ↦ y n
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ (hsol.1 n (by omega)).1
  have hv_pos : ∀ n : ℕ, 0 < v n := fun n ↦ (hsol.1 n (by omega)).2
  have hMx0 : 0 ≤ M_x := by linarith [(hM 1 le_rfl).1, (hM 1 le_rfl).2.1]
  have hMy0 : 0 ≤ M_y := by linarith [(hM 1 le_rfl).2.2.1, (hM 1 le_rfl).2.2.2]
  have hu_bdd_le : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_le_of_eventually_le hMx0
      (Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ (hM n (by exact_mod_cast hn)).2.1)
  have hv_bdd_le : IsBoundedUnder (· ≤ ·) atTop v :=
    isBoundedUnder_le_of_eventually_le hMy0
      (Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ (hM n (by exact_mod_cast hn)).2.2.2)
  have hu_bdd_ge : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_ge_of_nonneg fun n ↦ (hu_pos n).le
  have hv_bdd_ge : IsBoundedUnder (· ≥ ·) atTop v :=
    isBoundedUnder_ge_of_nonneg fun n ↦ (hv_pos n).le
  have hu_cobdd_ge : IsCoboundedUnder (· ≥ ·) atTop u := hu_bdd_le.isCoboundedUnder_ge
  have hu_cobdd_le : IsCoboundedUnder (· ≤ ·) atTop u := hu_bdd_ge.isCoboundedUnder_le
  have hv_cobdd_ge : IsCoboundedUnder (· ≥ ·) atTop v := hv_bdd_le.isCoboundedUnder_ge
  have hv_cobdd_le : IsCoboundedUnder (· ≤ ·) atTop v := hv_bdd_ge.isCoboundedUnder_le
  have hu_rec : ∀ n : ℕ, u (n + 3) = α + (v (n + 2)) ^ p / (v n) ^ p := fun n ↦ by
    have h := (hsol.2 ((n : ℤ) + 2) (by omega)).1
    have hidx3 : (n : ℤ) + 2 + 1 = ((n + 3 : ℕ) : ℤ) := by push_cast; ring
    have hidx0 : (n : ℤ) + 2 - 2 = (n : ℤ) := by ring
    dsimp [u, v]
    rw [hidx3, hidx0] at h
    exact h
  have hv_rec : ∀ n : ℕ, v (n + 3) = α + (u (n + 2)) ^ q / (u n) ^ q := fun n ↦ by
    have h := (hsol.2 ((n : ℤ) + 2) (by omega)).2
    have hidx3 : (n : ℤ) + 2 + 1 = ((n + 3 : ℕ) : ℤ) := by push_cast; ring
    have hidx0 : (n : ℤ) + 2 - 2 = (n : ℤ) := by ring
    dsimp [u, v]
    rw [hidx3, hidx0] at h
    exact h
  have hl₁_ge : α ≤ Filter.liminf u atTop := Filter.le_liminf_of_le hu_cobdd_ge
    (Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ (hM n (by exact_mod_cast hn)).1.le)
  have hl₂_ge : α ≤ Filter.liminf v atTop := Filter.le_liminf_of_le hv_cobdd_ge
    (Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ (hM n (by exact_mod_cast hn)).2.2.1.le)
  have hl₁_le_L₁ : Filter.liminf u atTop ≤ Filter.limsup u atTop :=
    Filter.liminf_le_limsup hu_bdd_le hu_bdd_ge
  have hl₂_le_L₂ : Filter.liminf v atTop ≤ Filter.limsup v atTop :=
    Filter.liminf_le_limsup hv_bdd_le hv_bdd_ge
  have hl₁_pos : 0 < Filter.liminf u atTop := hα_pos.trans_le hl₁_ge
  have hl₂_pos : 0 < Filter.liminf v atTop := hα_pos.trans_le hl₂_ge
  have hl₁_pow :=
    liminf_ge_alpha_add_rpow_div hp0 hu_rec hu_cobdd_ge hv_pos hv_bdd_le hv_bdd_ge hl₂_pos
  have hl₂_pow :=
    liminf_ge_alpha_add_rpow_div hq0 hv_rec hv_cobdd_ge hu_pos hu_bdd_le hu_bdd_ge hl₁_pos
  have hL₁_pow :=
    limsup_le_alpha_add_rpow_div hp0 hu_rec hu_cobdd_le hv_pos hv_bdd_le hv_bdd_ge hl₂_pos
  have hL₂_pow :=
    limsup_le_alpha_add_rpow_div hq0 hv_rec hv_cobdd_le hu_pos hu_bdd_le hu_bdd_ge hl₁_pos
  obtain ⟨hl₁_eq, hL₁_eq, hl₂_eq, hL₂_eq⟩ := liminf_limsup_eq_alpha_add_one hα hp1 hq1
    hl₁_pos hl₂_pos hl₁_le_L₁ hl₂_le_L₂ hl₁_pow hl₂_pow hL₁_pow hL₂_pow
  exact ⟨tendsto_of_liminf_eq_limsup hl₁_eq hL₁_eq hu_bdd_le hu_bdd_ge,
    tendsto_of_liminf_eq_limsup hl₂_eq hL₂_eq hv_bdd_le hv_bdd_ge⟩

/-! ### 2. Diagonal similarity spectral radius and Schur stability of the Jacobian -/

/-- Diagonal scaling entries `d = (1, 1 - 2ε, 1 - 3ε, 1, 1 - 2ε, 1 - 3ε)` from
`\eqref{E:pt440}`. -/
def diagWeights (ε : ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1 - 2 * ε
  | ⟨2, _⟩ => 1 - 3 * ε
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1 - 2 * ε
  | ⟨5, _⟩ => 1 - 3 * ε

/-- Conjugated Jacobian matrix `D A D⁻¹` (`(D A D⁻¹)_{ij} = d_i A_{ij} d_j⁻¹`). -/
noncomputable def diagSimilarJacobian (α p q ε : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦
    diagWeights ε i * jacobianAtEquilibrium α p q i j * (diagWeights ε j)⁻¹

private lemma diagSimilarJacobian_row_sum_0 (α p q ε : ℝ) :
    ∑ j : Fin 6, |diagSimilarJacobian α p q ε ⟨0, by omega⟩ j| =
      |p / (α + 1)| + |-(p / (α + 1)) * (1 - 3 * ε)⁻¹| := by
  simp only [Fin.sum_univ_six, diagSimilarJacobian, diagWeights, Matrix.of_apply]
  change |1 * 0 * 1⁻¹| + |1 * 0 * (1 - 2 * ε)⁻¹| + |1 * 0 * (1 - 3 * ε)⁻¹| +
    |1 * (p / (α + 1)) * 1⁻¹| + |1 * 0 * (1 - 2 * ε)⁻¹| +
    |1 * (-(p / (α + 1))) * (1 - 3 * ε)⁻¹| = _
  norm_num

private lemma diagSimilarJacobian_row_sum_1 (α p q ε : ℝ) :
    ∑ j : Fin 6, |diagSimilarJacobian α p q ε ⟨1, by omega⟩ j| = |1 - 2 * ε| := by
  simp only [Fin.sum_univ_six, diagSimilarJacobian, diagWeights, Matrix.of_apply]
  change |(1 - 2 * ε) * 1 * 1⁻¹| + |(1 - 2 * ε) * 0 * (1 - 2 * ε)⁻¹| +
    |(1 - 2 * ε) * 0 * (1 - 3 * ε)⁻¹| + |(1 - 2 * ε) * 0 * 1⁻¹| +
    |(1 - 2 * ε) * 0 * (1 - 2 * ε)⁻¹| + |(1 - 2 * ε) * 0 * (1 - 3 * ε)⁻¹| = _
  norm_num

private lemma diagSimilarJacobian_row_sum_2 (α p q ε : ℝ) :
    ∑ j : Fin 6, |diagSimilarJacobian α p q ε ⟨2, by omega⟩ j| = |1 - 3 * ε| * |1 - 2 * ε|⁻¹ := by
  simp only [Fin.sum_univ_six, diagSimilarJacobian, diagWeights, Matrix.of_apply]
  change |(1 - 3 * ε) * 0 * 1⁻¹| + |(1 - 3 * ε) * 1 * (1 - 2 * ε)⁻¹| +
    |(1 - 3 * ε) * 0 * (1 - 3 * ε)⁻¹| + |(1 - 3 * ε) * 0 * 1⁻¹| +
    |(1 - 3 * ε) * 0 * (1 - 2 * ε)⁻¹| + |(1 - 3 * ε) * 0 * (1 - 3 * ε)⁻¹| = _
  norm_num

private lemma diagSimilarJacobian_row_sum_3 (α p q ε : ℝ) :
    ∑ j : Fin 6, |diagSimilarJacobian α p q ε ⟨3, by omega⟩ j| =
      |q / (α + 1)| + |-(q / (α + 1)) * (1 - 3 * ε)⁻¹| := by
  simp only [Fin.sum_univ_six, diagSimilarJacobian, diagWeights, Matrix.of_apply]
  change |1 * (q / (α + 1)) * 1⁻¹| + |1 * 0 * (1 - 2 * ε)⁻¹| +
    |1 * (-(q / (α + 1))) * (1 - 3 * ε)⁻¹| + |1 * 0 * 1⁻¹| +
    |1 * 0 * (1 - 2 * ε)⁻¹| + |1 * 0 * (1 - 3 * ε)⁻¹| = _
  norm_num

private lemma diagSimilarJacobian_row_sum_4 (α p q ε : ℝ) :
    ∑ j : Fin 6, |diagSimilarJacobian α p q ε ⟨4, by omega⟩ j| = |1 - 2 * ε| := by
  simp only [Fin.sum_univ_six, diagSimilarJacobian, diagWeights, Matrix.of_apply]
  change |(1 - 2 * ε) * 0 * 1⁻¹| + |(1 - 2 * ε) * 0 * (1 - 2 * ε)⁻¹| +
    |(1 - 2 * ε) * 0 * (1 - 3 * ε)⁻¹| + |(1 - 2 * ε) * 1 * 1⁻¹| +
    |(1 - 2 * ε) * 0 * (1 - 2 * ε)⁻¹| + |(1 - 2 * ε) * 0 * (1 - 3 * ε)⁻¹| = _
  norm_num

private lemma diagSimilarJacobian_row_sum_5 (α p q ε : ℝ) :
    ∑ j : Fin 6, |diagSimilarJacobian α p q ε ⟨5, by omega⟩ j| = |1 - 3 * ε| * |1 - 2 * ε|⁻¹ := by
  simp only [Fin.sum_univ_six, diagSimilarJacobian, diagWeights, Matrix.of_apply]
  change |(1 - 3 * ε) * 0 * 1⁻¹| + |(1 - 3 * ε) * 0 * (1 - 2 * ε)⁻¹| +
    |(1 - 3 * ε) * 0 * (1 - 3 * ε)⁻¹| + |(1 - 3 * ε) * 0 * 1⁻¹| +
    |(1 - 3 * ε) * 1 * (1 - 2 * ε)⁻¹| + |(1 - 3 * ε) * 0 * (1 - 3 * ε)⁻¹| = _
  norm_num

/-- Row-sum infinity norm bound `\eqref{E:pt45}`–`\eqref{E:pt50}`: for `1 < α`, `0 < p, q ≤ 1`,
and `0 < ε < min ((α + 1 - 2p) / (3(α + 1))) ((α + 1 - 2q) / (3(α + 1)))`, every row sum of
`|D A D⁻¹|` is strictly less than `1`. -/
theorem row_abs_sum_diagSimilarJacobian_lt_one {α p q ε : ℝ}
    (hα : 1 < α) (hp0 : 0 < p) (hq0 : 0 < q) (hε0 : 0 < ε)
    (hε_lt : ε < min ((α + 1 - 2 * p) / (3 * (α + 1))) ((α + 1 - 2 * q) / (3 * (α + 1))))
    (i : Fin 6) :
    ∑ j : Fin 6, |diagSimilarJacobian α p q ε i j| < 1 := by
  have hα1 : 0 < α + 1 := by linarith
  have hεp : ε < (α + 1 - 2 * p) / (3 * (α + 1)) := hε_lt.trans_le (min_le_left _ _)
  have hεq : ε < (α + 1 - 2 * q) / (3 * (α + 1)) := hε_lt.trans_le (min_le_right _ _)
  have hε_third : ε < 1 / 3 := by
    have hlt1 : (α + 1 - 2 * p) / (3 * (α + 1)) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hεp.trans hlt1
  have h13 : 0 < 1 - 3 * ε := by linarith
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hp_div : 0 < p / (α + 1) := div_pos hp0 hα1
  have hq_div : 0 < q / (α + 1) := div_pos hq0 hα1
  fin_cases i
  · rw [diagSimilarJacobian_row_sum_0, abs_mul, abs_neg, abs_inv,
      abs_of_pos hp_div, abs_of_pos h13]
    have hinv_gt : 1 < (1 - 3 * ε)⁻¹ := (one_lt_inv₀ h13).mpr (by linarith)
    have hlt_twice : p / (α + 1) + p / (α + 1) * (1 - 3 * ε)⁻¹ <
        2 * (p / (α + 1)) * (1 - 3 * ε)⁻¹ := by
      nlinarith
    have h2p_lt : 2 * p < (α + 1) * (1 - 3 * ε) := by
      have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (α + 1))).mp hεp
      linarith
    have htwice_lt : 2 * (p / (α + 1)) * (1 - 3 * ε)⁻¹ < 1 := by
      have heq : 2 * (p / (α + 1)) * (1 - 3 * ε)⁻¹ = (2 * p) / ((α + 1) * (1 - 3 * ε)) := by
        field_simp [hα1.ne', h13.ne']
      rw [heq, div_lt_one (mul_pos hα1 h13)]
      exact h2p_lt
    linarith
  · rw [diagSimilarJacobian_row_sum_1, abs_of_pos h12]
    linarith
  · rw [diagSimilarJacobian_row_sum_2, abs_of_pos h13, abs_of_pos h12,
      ← div_eq_mul_inv, div_lt_one h12]
    linarith
  · rw [diagSimilarJacobian_row_sum_3, abs_mul, abs_neg, abs_inv,
      abs_of_pos hq_div, abs_of_pos h13]
    have hinv_gt : 1 < (1 - 3 * ε)⁻¹ := (one_lt_inv₀ h13).mpr (by linarith)
    have hlt_twice : q / (α + 1) + q / (α + 1) * (1 - 3 * ε)⁻¹ <
        2 * (q / (α + 1)) * (1 - 3 * ε)⁻¹ := by
      nlinarith
    have h2q_lt : 2 * q < (α + 1) * (1 - 3 * ε) := by
      have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (α + 1))).mp hεq
      linarith
    have htwice_lt : 2 * (q / (α + 1)) * (1 - 3 * ε)⁻¹ < 1 := by
      have heq : 2 * (q / (α + 1)) * (1 - 3 * ε)⁻¹ = (2 * q) / ((α + 1) * (1 - 3 * ε)) := by
        field_simp [hα1.ne', h13.ne']
      rw [heq, div_lt_one (mul_pos hα1 h13)]
      exact h2q_lt
    linarith
  · rw [diagSimilarJacobian_row_sum_4, abs_of_pos h12]
    linarith
  · rw [diagSimilarJacobian_row_sum_5, abs_of_pos h13, abs_of_pos h12,
      ← div_eq_mul_inv, div_lt_one h12]
    linarith

/-- For `1 < α` and `0 < p, q ≤ 1`, every complex eigenvalue `lam` of `jacobianAtEquilibrium α p q`
lies strictly inside the open unit disk (`‖lam‖ < 1`). -/
theorem jacobianAtEquilibrium_eigenvalue_norm_lt_one {α p q : ℝ}
    (hα : 1 < α) (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ ((jacobianAtEquilibrium α p q).map Complex.ofRealHom)) :
    ‖lam‖ < 1 := by
  let ε : ℝ := (1 / 2) * min ((α + 1 - 2 * p) / (3 * (α + 1))) ((α + 1 - 2 * q) / (3 * (α + 1)))
  have hα1 : 0 < α + 1 := by linarith
  have hmin_pos : 0 < min ((α + 1 - 2 * p) / (3 * (α + 1))) ((α + 1 - 2 * q) / (3 * (α + 1))) :=
    lt_min (div_pos (by linarith) (by positivity)) (div_pos (by linarith) (by positivity))
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε_lt : ε < min ((α + 1 - 2 * p) / (3 * (α + 1))) ((α + 1 - 2 * q) / (3 * (α + 1))) := by
    dsimp [ε]; linarith
  have hε_third : ε < 1 / 3 := by
    have hlt1 : (α + 1 - 2 * p) / (3 * (α + 1)) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact (hε_lt.trans_le (min_le_left _ _)).trans hlt1
  have hd_pos : ∀ i : Fin 6, 0 < diagWeights ε i := fun i ↦ by
    fin_cases i <;> simp only [diagWeights] <;> linarith
  let B : Matrix (Fin 6) (Fin 6) ℝ := diagSimilarJacobian α p q ε
  have hrow : ∀ i : Fin 6, ∑ j : Fin 6, |B i j| < 1 :=
    row_abs_sum_diagSimilarJacobian_lt_one hα hp0 hq0 hε0 hε_lt
  let r : ℝ := max (∑ j, |B 0 j|) (max (∑ j, |B 1 j|)
    (max (∑ j, |B 2 j|) (max (∑ j, |B 3 j|) (max (∑ j, |B 4 j|) (∑ j, |B 5 j|)))))
  have hr_lt : r < 1 := by
    dsimp [r]
    refine max_lt (hrow 0) (max_lt (hrow 1) (max_lt (hrow 2)
      (max_lt (hrow 3) (max_lt (hrow 4) (hrow 5)))))
  have hrow_le_r : ∀ i : Fin 6, ∑ j : Fin 6, |B i j| ≤ r := fun i ↦ by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))
    · exact (le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hlam
  obtain ⟨v, hv_ne, hAv⟩ := hlam
  let w : Fin 6 → ℂ := fun i ↦ (diagWeights ε i : ℂ) * v i
  have hw_ne : w ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
    refine Function.ne_iff.mpr ⟨i, ?_⟩
    dsimp [w]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hd_pos i).ne') hi
  have hBw : (B.map Complex.ofRealHom) *ᵥ w = lam • w := by
    ext i
    have hAvi : ∑ j : Fin 6, (jacobianAtEquilibrium α p q i j : ℂ) * v j = lam * v i := by
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] using
        congr_fun hAv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : Fin 6, (B i j : ℂ) * w j
        = ∑ j : Fin 6, (diagWeights ε i : ℂ) *
            ((jacobianAtEquilibrium α p q i j : ℂ) * v j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hdj : (diagWeights ε j : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (hd_pos j).ne'
          dsimp [B, diagSimilarJacobian, w]
          push_cast
          field_simp [hdj]
      _ = (diagWeights ε i : ℂ) *
            ∑ j : Fin 6, (jacobianAtEquilibrium α p q i j : ℂ) * v j := by
          rw [Finset.mul_sum]
      _ = (diagWeights ε i : ℂ) * (lam * v i) := by rw [hAvi]
      _ = lam * w i := by dsimp [w]; ring
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin 6 ↦ ‖w i‖) Finset.univ_nonempty
  have hwi₀_pos : 0 < ‖w i₀‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
    exact (norm_pos_iff.mpr hi).trans_le (hi₀_max i (Finset.mem_univ i))
  have hnorm_le : ‖lam‖ * ‖w i₀‖ ≤ r * ‖w i₀‖ := by
    have hBwi₀ := congr_fun hBw i₀
    calc ‖lam‖ * ‖w i₀‖
        = ‖lam * w i₀‖ := (norm_mul lam (w i₀)).symm
      _ = ‖((B.map Complex.ofRealHom) *ᵥ w) i₀‖ := by
          simpa [Pi.smul_apply, smul_eq_mul] using congr_arg norm hBwi₀.symm
      _ = ‖∑ j : Fin 6, (B i₀ j : ℂ) * w j‖ := by
          simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin 6, ‖(B i₀ j : ℂ) * w j‖ := norm_sum_le _ _
      _ = ∑ j : Fin 6, |B i₀ j| * ‖w j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin 6, |B i₀ j| * ‖w i₀‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : Fin 6, |B i₀ j|) * ‖w i₀‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ r * ‖w i₀‖ := mul_le_mul_of_nonneg_right (hrow_le_r i₀) (norm_nonneg _)
  have hlam_le_r : ‖lam‖ ≤ r := le_of_mul_le_mul_right hnorm_le hwi₀_pos
  exact hlam_le_r.trans_lt hr_lt

/-- For `1 < α` and `0 < p, q ≤ 1`, `jacobianAtEquilibrium α p q` is Schur stable
(`(jacobianAtEquilibrium α p q) ^ n → 0` as `n → ∞`). -/
theorem jacobianAtEquilibrium_isSchurStable {α p q : ℝ}
    (hα : 1 < α) (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (jacobianAtEquilibrium α p q).IsSchurStable :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr
    fun _ hlam ↦ jacobianAtEquilibrium_eigenvalue_norm_lt_one hα hp0 hp1 hq0 hq1 hlam

/-! ### 3. Fréchet differentiability and Theorems 4.2 and 4.3 -/

private lemma equilibriumVec_apply' (α : ℝ) (i : Fin 6) : equilibriumVec α i = α + 1 := rfl

private lemma jacobianAtEquilibrium_mulVec_03 (α p q : ℝ) (h : Fin 6 → ℝ) :
    (jacobianAtEquilibrium α p q *ᵥ h) ⟨0, by omega⟩ =
      (p / (α + 1)) * h 3 - (p / (α + 1)) * h 5 ∧
    (jacobianAtEquilibrium α p q *ᵥ h) ⟨3, by omega⟩ =
      (q / (α + 1)) * h 0 - (q / (α + 1)) * h 2 := by
  refine ⟨?_, ?_⟩
  · simp only [Fin.sum_univ_six, Matrix.mulVec, dotProduct]
    change 0 * h 0 + 0 * h 1 + 0 * h 2 + (p / (α + 1)) * h 3 + 0 * h 4 +
      (-(p / (α + 1))) * h 5 = _
    ring
  · simp only [Fin.sum_univ_six, Matrix.mulVec, dotProduct]
    change (q / (α + 1)) * h 0 + 0 * h 1 + (-(q / (α + 1))) * h 2 + 0 * h 3 + 0 * h 4 +
      0 * h 5 = _
    ring

private lemma jacobianAtEquilibrium_mulVec_shift (α p q : ℝ) (h : Fin 6 → ℝ) :
    (jacobianAtEquilibrium α p q *ᵥ h) ⟨1, by omega⟩ = h 0 ∧
    (jacobianAtEquilibrium α p q *ᵥ h) ⟨2, by omega⟩ = h 1 ∧
    (jacobianAtEquilibrium α p q *ᵥ h) ⟨4, by omega⟩ = h 3 ∧
    (jacobianAtEquilibrium α p q *ᵥ h) ⟨5, by omega⟩ = h 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Fin.sum_univ_six, Matrix.mulVec, dotProduct];
     first
     | change 1 * h 0 + 0 * h 1 + 0 * h 2 + 0 * h 3 + 0 * h 4 + 0 * h 5 = _
     | change 0 * h 0 + 1 * h 1 + 0 * h 2 + 0 * h 3 + 0 * h 4 + 0 * h 5 = _
     | change 0 * h 0 + 0 * h 1 + 0 * h 2 + 1 * h 3 + 0 * h 4 + 0 * h 5 = _
     | change 0 * h 0 + 0 * h 1 + 0 * h 2 + 0 * h 3 + 1 * h 4 + 0 * h 5 = _;
     ring)

private lemma hasFDerivAt_ratio_rpow_equilibrium {α r : ℝ} (hα : 0 < α) (i j : Fin 6) :
    HasFDerivAt (fun u : Fin 6 → ℝ ↦ α + u i ^ r / u j ^ r)
      ((r / (α + 1)) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) i -
        (r / (α + 1)) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) j)
      (equilibriumVec α) := by
  have hpos : 0 < α + 1 := by linarith
  have hpow_ne : (α + 1) ^ r ≠ 0 := (Real.rpow_pos_of_pos hpos r).ne'
  have hrpow_deriv : HasDerivAt (fun t : ℝ ↦ t ^ r) (r * (α + 1) ^ (r - 1)) (α + 1) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hfi : HasFDerivAt (fun u : Fin 6 → ℝ ↦ u i ^ r)
      ((r * (α + 1) ^ (r - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) i)
      (equilibriumVec α) := by
    simpa [equilibriumVec_apply', Function.comp_def] using
      hrpow_deriv.comp_hasFDerivAt (equilibriumVec α)
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) i).hasFDerivAt
  have hfj : HasFDerivAt (fun u : Fin 6 → ℝ ↦ u j ^ r)
      ((r * (α + 1) ^ (r - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) j)
      (equilibriumVec α) := by
    simpa [equilibriumVec_apply', Function.comp_def] using
      hrpow_deriv.comp_hasFDerivAt (equilibriumVec α)
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) j).hasFDerivAt
  have hfj_inv : HasFDerivAt (fun u : Fin 6 → ℝ ↦ (u j ^ r)⁻¹)
      ((-(((α + 1) ^ r) ^ 2)⁻¹) •
        ((r * (α + 1) ^ (r - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) j))
      (equilibriumVec α) := by
    simpa [equilibriumVec_apply', Function.comp_def] using
      (hasDerivAt_inv (by simpa [equilibriumVec_apply'] using hpow_ne)).comp_hasFDerivAt
        (equilibriumVec α) hfj
  have hdiv := (hfi.mul hfj_inv).const_add α
  have hcoeff : (r * (α + 1) ^ (r - 1)) / (α + 1) ^ r = r / (α + 1) := by
    have hsub : (α + 1) ^ (r - 1) = (α + 1) ^ r / (α + 1) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
    rw [hsub]
    field_simp [hpow_ne, hpos.ne']
  have hlin :
      ((fun _ : Fin 6 → ℝ ↦ (α + 1) ^ r) (equilibriumVec α) •
          (-(((α + 1) ^ r) ^ 2)⁻¹ •
            ((r * (α + 1) ^ (r - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) j)) +
        ((fun _ : Fin 6 → ℝ ↦ (α + 1) ^ r) (equilibriumVec α))⁻¹ •
          ((r * (α + 1) ^ (r - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) i)) =
      ((r / (α + 1)) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) i -
        (r / (α + 1)) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) j) := by
    ext h
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hstep :
        (α + 1) ^ r * (-(((α + 1) ^ r) ^ 2)⁻¹ * (r * (α + 1) ^ (r - 1) * h j)) +
          ((α + 1) ^ r)⁻¹ * (r * (α + 1) ^ (r - 1) * h i) =
        ((r * (α + 1) ^ (r - 1)) / (α + 1) ^ r) * h i -
          ((r * (α + 1) ^ (r - 1)) / (α + 1) ^ r) * h j := by
      field_simp [hpow_ne]
      ring
    rw [hstep, hcoeff]
  simp only [equilibriumVec_apply'] at hdiv
  rw [hlin] at hdiv
  simpa [div_eq_mul_inv] using hdiv

/-- For `0 < α`, `stateStepMap α p q` is Fréchet differentiable at `equilibriumVec α` with
derivative `Matrix.mulVecLin (jacobianAtEquilibrium α p q)`. -/
theorem hasFDerivAt_stateStepMap_equilibriumVec {α p q : ℝ} (hα : 0 < α) :
    HasFDerivAt (stateStepMap α p q)
      (Matrix.mulVecLin (jacobianAtEquilibrium α p q)).toContinuousLinearMap
      (equilibriumVec α) := by
  change HasFDerivAt (fun u i ↦ stateStepMap α p q u i)
    (ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) i ∘L
        (Matrix.mulVecLin (jacobianAtEquilibrium α p q)).toContinuousLinearMap)
    (equilibriumVec α)
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i <;> dsimp only
  · have hproj :
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) ⟨0, by omega⟩ ∘L
          (Matrix.mulVecLin (jacobianAtEquilibrium α p q)).toContinuousLinearMap =
        (p / (α + 1)) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 3 -
          (p / (α + 1)) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 5 := by
      ext h; exact (jacobianAtEquilibrium_mulVec_03 α p q h).1
    rw [hproj]; exact hasFDerivAt_ratio_rpow_equilibrium (r := p) hα 3 5
  · have hproj :
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) ⟨1, by omega⟩ ∘L
          (Matrix.mulVecLin (jacobianAtEquilibrium α p q)).toContinuousLinearMap =
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 0 := by
      ext h; exact (jacobianAtEquilibrium_mulVec_shift α p q h).1
    rw [hproj]
    exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
  · have hproj :
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) ⟨2, by omega⟩ ∘L
          (Matrix.mulVecLin (jacobianAtEquilibrium α p q)).toContinuousLinearMap =
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 1 := by
      ext h; exact (jacobianAtEquilibrium_mulVec_shift α p q h).2.1
    rw [hproj]
    exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 1).hasFDerivAt
  · have hproj :
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) ⟨3, by omega⟩ ∘L
          (Matrix.mulVecLin (jacobianAtEquilibrium α p q)).toContinuousLinearMap =
        (q / (α + 1)) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 0 -
          (q / (α + 1)) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 2 := by
      ext h; exact (jacobianAtEquilibrium_mulVec_03 α p q h).2
    rw [hproj]; exact hasFDerivAt_ratio_rpow_equilibrium (r := q) hα 0 2
  · have hproj :
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) ⟨4, by omega⟩ ∘L
          (Matrix.mulVecLin (jacobianAtEquilibrium α p q)).toContinuousLinearMap =
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 3 := by
      ext h; exact (jacobianAtEquilibrium_mulVec_shift α p q h).2.2.1
    rw [hproj]
    exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 3).hasFDerivAt
  · have hproj :
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) ⟨5, by omega⟩ ∘L
          (Matrix.mulVecLin (jacobianAtEquilibrium α p q)).toContinuousLinearMap =
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 4 := by
      ext h; exact (jacobianAtEquilibrium_mulVec_shift α p q h).2.2.2
    rw [hproj]
    exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 4).hasFDerivAt

/-- **Theorem 4.2**: when `1 < α` and `0 < p, q ≤ 1`, the unique positive
equilibrium `equilibriumVec α` of `\eqref{E:pt1}` is discrete-time locally asymptotically stable. -/
theorem theorem_4_2_locally_asymptotically_stable {α p q : ℝ}
    (hα : 1 < α) (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (stateStepMap α p q) (equilibriumVec α) :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    (stateStepMap_equilibriumVec (zero_lt_one.trans hα))
    (hasFDerivAt_stateStepMap_equilibriumVec (zero_lt_one.trans hα))
    (jacobianAtEquilibrium_isSchurStable hα hp0 hp1 hq0 hq1)

private lemma tendsto_shift_sub_int {z : ℤ → ℝ} {L : ℝ}
    (hz : Tendsto (fun n : ℕ ↦ z n) atTop (𝓝 L)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ z ((n : ℤ) - (k : ℤ))) atTop (𝓝 L) := by
  rw [← tendsto_add_atTop_iff_nat k]
  refine hz.congr fun n ↦ ?_
  have hidx : ((n + k : ℕ) : ℤ) - (k : ℤ) = (n : ℤ) := by push_cast; ring
  rw [hidx]

/-- **Theorem 4.3**: when `1 < α` and `0 < p, q ≤ 1`, the unique positive
equilibrium `equilibriumVec α` of `\eqref{E:pt1}` is discrete-time globally asymptotically stable
in `positiveStateSet`. -/
theorem theorem_4_3_globally_asymptotically_stable {α p q : ℝ}
    (hα : 1 < α) (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (stateStepMap α p q) positiveStateSet (equilibriumVec α) := by
  refine ⟨(theorem_4_2_locally_asymptotically_stable hα hp0 hp1 hq0 hq1).isDiscreteLyapunovStable
    |>.isDiscreteLyapunovStableIn positiveStateSet, fun u hu ↦ ?_⟩
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let x := solX α p q (u 2) (u 1) (u 0) (u 5) (u 4) (u 3)
  let y := solY α p q (u 2) (u 1) (u 0) (u 5) (u 4) (u 3)
  have hsol : IsPositiveSolution α p q x y :=
    isPositiveSolution_sol hα_pos (hu 2) (hu 1) (hu 0) (hu 5) (hu 4) (hu 3)
  have hu0 : stateVecAt x y 0 = u := by
    ext i
    fin_cases i
    · exact solX_zero α p q (u 2) (u 1) (u 0) (u 5) (u 4) (u 3)
    · exact solX_neg_one α p q (u 2) (u 1) (u 0) (u 5) (u 4) (u 3)
    · exact solX_neg_two α p q (u 2) (u 1) (u 0) (u 5) (u 4) (u 3)
    · exact solY_zero α p q (u 2) (u 1) (u 0) (u 5) (u 4) (u 3)
    · exact solY_neg_one α p q (u 2) (u 1) (u 0) (u 5) (u 4) (u 3)
    · exact solY_neg_two α p q (u 2) (u 1) (u 0) (u 5) (u 4) (u 3)
  obtain ⟨hx_tend, hy_tend⟩ := theorem_4_1_global_attractor hα hp0 hp1 hq0 hq1 hsol
  have hvec : Tendsto (fun n : ℕ ↦ stateVecAt x y n) atTop (𝓝 (equilibriumVec α)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact hx_tend
    · exact tendsto_shift_sub_int hx_tend 1
    · exact tendsto_shift_sub_int hx_tend 2
    · exact hy_tend
    · exact tendsto_shift_sub_int hy_tend 1
    · exact tendsto_shift_sub_int hy_tend 2
  exact hvec.congr fun n ↦ by rw [← hu0, iterate_stateStepMap_eq_stateVecAt hsol n]

end Papers.arxiv_2108_05534
