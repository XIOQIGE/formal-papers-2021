module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Muthukumar, Ajay K. Sharma, Vivek Kumar,
   "Weighted composition operators between weighted Hardy spaces on rooted trees",
   arXiv:2112.08323v1, https://arxiv.org/abs/2112.08323. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Basic
public import Papers.arxiv_2112_08323.Metric

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Completeness and Linear Operators Between Weighted Hardy Spaces

This module proves metric completeness of `Papers.arxiv_2112_08323.WeightedTreeHardy` for all
$0 < p \le \infty$ (supplying the `CompleteSpace` Banach-space instance for $1 \le p \le \infty$)
and develops the operator API for weighted composition operators $W_{\psi,\varphi}$, composition
operators $C_\varphi$, and multiplication operators $M_\psi$ between $\mathbb{T}_{\sigma_1,p}$ and
$\mathbb{T}_{\sigma_2,q}$.

## Main declarations

* `Papers.arxiv_2112_08323.completeSpace_of_pos`, `Papers.arxiv_2112_08323.instCompleteSpace`:
  completeness of $\mathbb{T}_{\sigma,p}$ for $0 < p \le \infty$ and Banach-space instance for
  $1 \le p \le \infty$.
* `Papers.arxiv_2112_08323.invWeightFun`, `Papers.arxiv_2112_08323.tailInvWeightFun`:
  reciprocal-weight function $1/\sigma$ and its radial tail truncations $g_m$.
* `Papers.arxiv_2112_08323.weightedCompMap`, `Papers.arxiv_2112_08323.compMap`,
  `Papers.arxiv_2112_08323.mulMap`: raw $\mathbb{C}$-linear operators $W_{\psi,\varphi}$,
  $C_\varphi$, and $M_\psi$ on $V \to \mathbb{C}$.
* `Papers.arxiv_2112_08323.IsBoundedHardyOp`, `Papers.arxiv_2112_08323.quasiOpNorm`,
  `Papers.arxiv_2112_08323.IsNormPreserving`: boundedness predicate, operator norm/quasi-norm
  $\|A\|$ (matching `ContinuousLinearMap.opNorm` when $1 \le p, q \le \infty$), and norm-preserving
  operator predicate (matching `Isometry` when $1 \le p, q \le \infty$).

## Source correspondence

* `main.tex`,  (lines 294–302),
   (lines 384–386),  (lines 513–520), and
   (lines 1236–1248).

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set SimpleGraph
open scoped ENNReal NNReal Topology Uniformity

namespace Papers.arxiv_2112_08323

/-! ### Reciprocal-weight and radial tail test functions -/

section WeightTestFunctions

variable {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (hT : T.IsTree) (o : V)
  (σ : V → ℝ) (hσ : IsWeight σ)

/-- Reciprocal-weight function $x \mapsto 1 / \sigma(x)$, bundled in $\mathbb{T}_{\sigma,p}$ for
$0 < p \le \infty$. -/
noncomputable def invWeightFun {p : ℝ≥0∞} (hp : 0 < p) : WeightedTreeHardy T hT o σ hσ p where
  toFun x := (1 : ℂ) / (σ x : ℂ)
  mem_hardy' := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [memWeightedTreeHardy_top_iff]
      refine ⟨1, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hpos := hσ.pos x
      simp [Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
    · rw [memWeightedTreeHardy_iff_bddAbove T o σ hp.ne' hp_top]
      have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [levelMean_def]
      by_cases hne : (levelSphere T o n).Nonempty
      · have hc_pos : 0 < (levelCard T o n : ℝ) := by
          rw [levelCard_def]
          exact_mod_cast Finset.card_pos.mpr hne
        have hsum : (∑ x ∈ levelSphere T o n,
            σ x ^ p.toReal * ‖(1 : ℂ) / (σ x : ℂ)‖ ^ p.toReal) = levelCard T o n := by
          have hterm : ∀ x ∈ levelSphere T o n,
              σ x ^ p.toReal * ‖(1 : ℂ) / (σ x : ℂ)‖ ^ p.toReal = 1 := by
            intro x _
            have hpos := hσ.pos x
            rw [← Real.mul_rpow hpos.le (norm_nonneg _)]
            simp [Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, ← levelCard_def]
        rw [hsum, one_div_mul_cancel hc_pos.ne', Real.one_rpow]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne, Real.zero_rpow (inv_ne_zero hpr.ne')]

@[simp]
theorem invWeightFun_apply {p : ℝ≥0∞} (hp : 0 < p) (x : V) :
    invWeightFun T hT o σ hσ hp x = (1 : ℂ) / (σ x : ℂ) := by rfl

@[simp]
theorem norm_invWeightFun [Infinite V] {p : ℝ≥0∞} (hp : 0 < p) :
    ‖invWeightFun T hT o σ hσ hp‖ = 1 := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine le_antisymm ?_ ?_
    · rw [norm_top_le_iff zero_le_one]
      intro x
      have hpos := hσ.pos x
      simp [Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
    · have h0 := mul_norm_apply_le_norm_top (invWeightFun T hT o σ hσ (p := ∞) hp) o
      have hpos := hσ.pos o
      simpa [Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne'] using h0
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hmean_one : ∀ n : ℕ, levelMean T o σ p.toReal n (invWeightFun T hT o σ hσ hp) = 1 := by
      intro n
      have hc_pos : 0 < (levelCard T o n : ℝ) := by
        exact_mod_cast levelCard_pos hT o n
      rw [levelMean_def]
      have hterm : ∀ x ∈ levelSphere T o n,
          σ x ^ p.toReal * ‖invWeightFun T hT o σ hσ hp x‖ ^ p.toReal = 1 := by
        intro x _
        have hpos := hσ.pos x
        rw [invWeightFun_apply, ← Real.mul_rpow hpos.le (norm_nonneg _)]
        simp [Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, ← levelCard_def,
        one_div_mul_cancel hc_pos.ne', Real.one_rpow]
    refine le_antisymm ?_ ?_
    · rw [norm_le_iff_levelMean_le hp.ne' hp_top]
      intro n; rw [hmean_one n]
    · simpa [hmean_one 0] using levelMean_le_norm hp.ne' hp_top (invWeightFun T hT o σ hσ hp) 0

/-- Radial tail test function $g_m(x) = 1/\sigma(x)$ if $\mathrm{dist}_T(o, x) \ge m$ and $0$
otherwise, bundled in $\mathbb{T}_{\sigma,p}$ ($0 < p \le \infty$). -/
noncomputable def tailInvWeightFun {p : ℝ≥0∞} (hp : 0 < p) (m : ℕ) :
    WeightedTreeHardy T hT o σ hσ p where
  toFun x := if m ≤ T.dist o x then (1 : ℂ) / (σ x : ℂ) else 0
  mem_hardy' := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [memWeightedTreeHardy_top_iff]
      refine ⟨1, ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp only
      split_ifs
      · have hpos := hσ.pos x
        simp [Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
      · simp
    · rw [memWeightedTreeHardy_iff_bddAbove T o σ hp.ne' hp_top]
      have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [levelMean_def]
      by_cases hmn : m ≤ n
      · by_cases hne : (levelSphere T o n).Nonempty
        · have hc_pos : 0 < (levelCard T o n : ℝ) := by
            rw [levelCard_def]
            exact_mod_cast Finset.card_pos.mpr hne
          have hterm : ∀ x ∈ levelSphere T o n,
              σ x ^ p.toReal *
                ‖(if m ≤ T.dist o x then (1 : ℂ) / (σ x : ℂ) else 0)‖ ^ p.toReal = 1 := by
            intro x hx
            have hdist : T.dist o x = n := (mem_levelSphere hT o n).mp hx
            have hpos := hσ.pos x
            rw [hdist, ite_eq_left hmn, ← Real.mul_rpow hpos.le (norm_nonneg _)]
            simp [Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, ← levelCard_def,
            one_div_mul_cancel hc_pos.ne', Real.one_rpow]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          simp [hne, Real.zero_rpow (inv_ne_zero hpr.ne')]
      · have hsum : (∑ x ∈ levelSphere T o n,
            σ x ^ p.toReal *
              ‖(if m ≤ T.dist o x then (1 : ℂ) / (σ x : ℂ) else 0)‖ ^ p.toReal) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hdist : T.dist o x = n := (mem_levelSphere hT o n).mp hx
          simp [hdist, hmn, Real.zero_rpow hpr.ne']
        rw [hsum, mul_zero, Real.zero_rpow (one_div_ne_zero hpr.ne')]
        exact zero_le_one

theorem tailInvWeightFun_apply {p : ℝ≥0∞} (hp : 0 < p) (m : ℕ) (x : V) :
    tailInvWeightFun T hT o σ hσ hp m x =
      if m ≤ T.dist o x then (1 : ℂ) / (σ x : ℂ) else 0 := by rfl

@[simp]
theorem norm_tailInvWeightFun [Infinite V] {p : ℝ≥0∞} (hp : 0 < p) (m : ℕ) :
    ‖tailInvWeightFun T hT o σ hσ hp m‖ = 1 := by
  obtain ⟨xm, hxm⟩ := levelSphere_nonempty hT o m
  have hdist_xm : T.dist o xm = m := (mem_levelSphere hT o m).mp hxm
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine le_antisymm ?_ ?_
    · rw [norm_top_le_iff zero_le_one]
      intro x
      rw [tailInvWeightFun_apply]
      split_ifs
      · have hpos := hσ.pos x
        simp [Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
      · simp
    · have h0 := mul_norm_apply_le_norm_top (tailInvWeightFun T hT o σ hσ (p := ∞) hp m) xm
      have hpos := hσ.pos xm
      simpa [tailInvWeightFun_apply, hdist_xm, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        mul_inv_cancel₀ hpos.ne'] using h0
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hmean_m : levelMean T o σ p.toReal m (tailInvWeightFun T hT o σ hσ hp m) = 1 := by
      have hc_pos : 0 < (levelCard T o m : ℝ) := by
        exact_mod_cast levelCard_pos hT o m
      rw [levelMean_def]
      have hterm : ∀ x ∈ levelSphere T o m,
          σ x ^ p.toReal * ‖tailInvWeightFun T hT o σ hσ hp m x‖ ^ p.toReal = 1 := by
        intro x hx
        have hdist : T.dist o x = m := (mem_levelSphere hT o m).mp hx
        have hpos := hσ.pos x
        rw [tailInvWeightFun_apply, hdist, ite_eq_left le_rfl,
          ← Real.mul_rpow hpos.le (norm_nonneg _)]
        simp [Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, ← levelCard_def,
        one_div_mul_cancel hc_pos.ne', Real.one_rpow]
    refine le_antisymm ?_ (hmean_m ▸ levelMean_le_norm hp.ne' hp_top _ m)
    rw [norm_le_iff_levelMean_le hp.ne' hp_top]
    intro n
    by_cases hmn : m ≤ n
    · have hc_pos : 0 < (levelCard T o n : ℝ) := by
        exact_mod_cast levelCard_pos hT o n
      rw [levelMean_def]
      have hterm : ∀ x ∈ levelSphere T o n,
          σ x ^ p.toReal * ‖tailInvWeightFun T hT o σ hσ hp m x‖ ^ p.toReal = 1 := by
        intro x hx
        have hdist : T.dist o x = n := (mem_levelSphere hT o n).mp hx
        have hpos := hσ.pos x
        rw [tailInvWeightFun_apply, hdist, ite_eq_left hmn,
          ← Real.mul_rpow hpos.le (norm_nonneg _)]
        simp [Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, ← levelCard_def,
        one_div_mul_cancel hc_pos.ne', Real.one_rpow]
    · rw [levelMean_def]
      have hsum : (∑ x ∈ levelSphere T o n,
          σ x ^ p.toReal * ‖tailInvWeightFun T hT o σ hσ hp m x‖ ^ p.toReal) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hdist : T.dist o x = n := (mem_levelSphere hT o n).mp hx
        simp [tailInvWeightFun_apply, hdist, hmn, Real.zero_rpow hpr.ne']
      rw [hsum, mul_zero, Real.zero_rpow (one_div_ne_zero hpr.ne')]
      exact zero_le_one

theorem tendsto_tailInvWeightFun_apply {p : ℝ≥0∞} (hp : 0 < p) (x : V) :
    Tendsto (fun m : ℕ ↦ tailInvWeightFun T hT o σ hσ hp m x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (T.dist o x)] with m hm
  rw [tailInvWeightFun_apply]
  split_ifs with hle
  · exact absurd (hm.trans_le hle) (lt_irrefl _)
  · rfl

end WeightTestFunctions

/-! ### Metric completeness and Banach-space instance -/

private theorem tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 (g x))) :
    Tendsto (fun j : ℕ ↦ ∑ x ∈ s, f x j) atTop (𝓝 (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- For every $0 < p \le \infty$, the discrete weighted Hardy space $\mathbb{T}_{\sigma,p}$ is
complete in its quasi-norm/norm metric. -/
theorem completeSpace_of_pos {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree}
    {o : V} {σ : V → ℝ} {hσ : IsWeight σ} {p : ℝ≥0∞} (hp : 0 < p) :
    CompleteSpace (WeightedTreeHardy T hT o σ hσ p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  have hnorm_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N, ‖F k - F j‖ < ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hF
    rcases le_or_gt 1 p with hp1 | hp1
    · obtain ⟨N, hN⟩ := hF ε hε
      exact ⟨N, fun k hk j hj ↦ by simpa [dist_eq_norm_of_one_le hp1] using hN k hk j hj⟩
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' (hp1.trans ENNReal.one_lt_top).ne
      obtain ⟨N, hN⟩ := hF (ε ^ p.toReal) (Real.rpow_pos_of_pos hε _)
      refine ⟨N, fun k hk j hj ↦ ?_⟩
      have hd := hN k hk j hj
      rw [dist_eq_norm_rpow_of_lt_one hp.ne' hp1] at hd
      have hlhs_nn : 0 ≤ ‖F k - F j‖ ^ p.toReal := Real.rpow_nonneg (norm_nonneg' _) _
      calc
        ‖F k - F j‖ = (‖F k - F j‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (norm_nonneg' _), mul_one_div_cancel hpr.ne', Real.rpow_one]
        _ < (ε ^ p.toReal) ^ (1 / p.toReal) := Real.rpow_lt_rpow hlhs_nn hd (by positivity)
        _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hpr.ne', Real.rpow_one]
  have hpt_cauchy : ∀ x : V, CauchySeq (fun k : ℕ ↦ F k x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let Cx : ℝ := (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ x
    have hx_mem : x ∈ levelSphere T o (T.dist o x) := (mem_levelSphere hT o _).mpr rfl
    have hc_pos : 0 < (levelCard T o (T.dist o x) : ℝ) := by
      rw [levelCard_def]
      exact_mod_cast Finset.card_pos.mpr ⟨x, hx_mem⟩
    have hCx : 0 < Cx := div_pos (Real.rpow_pos_of_pos hc_pos _) (hσ.pos x)
    obtain ⟨N, hN⟩ := hnorm_cauchy (ε / Cx) (div_pos hε hCx)
    refine ⟨N, fun k hk j hj ↦ ?_⟩
    rw [dist_eq_norm, ← sub_apply]
    calc
      ‖(F k - F j) x‖ ≤ Cx * ‖F k - F j‖ := norm_apply_le hp (F k - F j) x
      _ < Cx * (ε / Cx) := mul_lt_mul_of_pos_left (hN k hk j hj) hCx
      _ = ε := mul_div_cancel₀ ε hCx.ne'
  have hpt_conv : ∀ x : V, ∃ z : ℂ, Tendsto (fun k : ℕ ↦ F k x) atTop (𝓝 z) :=
    fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  choose g hg using hpt_conv
  have htail_bound : ∀ {ε : ℝ}, 0 < ε → ∀ {N : ℕ},
      (∀ k ≥ N, ∀ j ≥ N, ‖F k - F j‖ < ε) → ∀ k ≥ N,
        MemWeightedTreeHardy T o σ p (⇑(F k) - g) ∧ hardyNorm T o σ p (⇑(F k) - g) ≤ ε := by
    intro ε hε N hN k hk
    rcases eq_or_ne p ∞ with rfl | hp_top
    · have hpt_le : ∀ x : V, σ x * ‖(⇑(F k) - g) x‖ ≤ ε := by
        intro x
        have htend : Tendsto (fun j : ℕ ↦ σ x * ‖F k x - F j x‖) atTop
            (𝓝 (σ x * ‖F k x - g x‖)) :=
          ((tendsto_const_nhds.sub (hg x)).norm).const_mul (σ x)
        refine le_of_tendsto htend ?_
        filter_upwards [Filter.eventually_ge_atTop N] with j hj
        exact (mul_norm_apply_le_norm_top (F k - F j) x).trans (hN k hk j hj).le
      have hmem : MemWeightedTreeHardy T o σ ∞ (⇑(F k) - g) :=
        (memWeightedTreeHardy_top_iff T o σ).mpr ⟨ε, by rintro _ ⟨x, rfl⟩; exact hpt_le x⟩
      refine ⟨hmem, ?_⟩
      have : Nonempty V := hT.connected.nonempty
      rw [hardyNorm_top]
      exact ciSup_le hpt_le
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
      have hmean_le : ∀ n : ℕ, levelMean T o σ p.toReal n (⇑(F k) - g) ≤ ε := by
        intro n
        have hcont_sum : Tendsto
            (fun j : ℕ ↦ levelMean T o σ p.toReal n (⇑(F k - F j))) atTop
            (𝓝 (levelMean T o σ p.toReal n (⇑(F k) - g))) := by
          simp_rw [levelMean_def, coe_sub]
          refine Tendsto.rpow_const ?_ (Or.inr (by positivity))
          refine Tendsto.const_mul _ (tendsto_sum_atTop (levelSphere T o n) fun x _ ↦ ?_)
          refine Tendsto.const_mul _ ?_
          exact ((tendsto_const_nhds.sub (hg x)).norm).rpow_const (Or.inr hpr.le)
        refine le_of_tendsto hcont_sum ?_
        filter_upwards [Filter.eventually_ge_atTop N] with j hj
        exact (levelMean_le_norm hp.ne' hp_top (F k - F j) n).trans (hN k hk j hj).le
      have hmem : MemWeightedTreeHardy T o σ p (⇑(F k) - g) :=
        (memWeightedTreeHardy_iff_bddAbove T o σ hp.ne' hp_top).mpr
          ⟨ε, by rintro _ ⟨n, rfl⟩; exact hmean_le n⟩
      refine ⟨hmem, ?_⟩
      rw [hardyNorm_of_ne_zero_of_ne_top T o σ hp.ne' hp_top]
      exact ciSup_le hmean_le
  obtain ⟨N₁, hN₁⟩ := hnorm_cauchy 1 zero_lt_one
  have hg_mem : MemWeightedTreeHardy T o σ p g := by
    have hdiff := (htail_bound zero_lt_one hN₁ N₁ le_rfl).1
    have hsplit : g = ⇑(F N₁) + -(⇑(F N₁) - g) := by ext x; simp
    rw [hsplit]
    exact memWeightedTreeHardy_add T o hσ p (mem_hardy (F N₁))
      (memWeightedTreeHardy_neg T o σ p hdiff)
  refine ⟨⟨g, hg_mem⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero hp, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hnorm_cauchy (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg' _)]
  have hle := (htail_bound (half_pos hε) hN k hk).2
  have hcoe : ⇑(F k - ⟨g, hg_mem⟩) = ⇑(F k) - g := by rfl
  rw [norm_def, hcoe]
  exact hle.trans_lt (half_lt_self hε)

/-- For $1 \le p \le \infty$, $\mathbb{T}_{\sigma,p}$ is a Banach space (`CompleteSpace`). -/
instance instCompleteSpace {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree}
    {o : V} {σ : V → ℝ} {hσ : IsWeight σ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] :
    CompleteSpace (WeightedTreeHardy T hT o σ hσ p) :=
  completeSpace_of_pos (zero_lt_one.trans_le hp.out)

/-! ### Weighted composition, composition, and multiplication linear maps -/

/-- Weighted composition linear map $W_{\psi,\varphi}(f) = \psi \cdot (f \circ \varphi)$ on all
complex-valued functions $V \to \mathbb{C}$. -/
def weightedCompMap {V : Type*} (ψ : V → ℂ) (φ : V → V) : (V → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun f x := ψ x * f (φ x)
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

@[simp]
theorem weightedCompMap_apply {V : Type*} (ψ : V → ℂ) (φ : V → V) (f : V → ℂ) (x : V) :
    weightedCompMap ψ φ f x = ψ x * f (φ x) := by rfl

/-- Composition linear map $C_\varphi(f) = f \circ \varphi$ on $V \to \mathbb{C}$. -/
def compMap {V : Type*} (φ : V → V) : (V → ℂ) →ₗ[ℂ] (V → ℂ) :=
  weightedCompMap 1 φ

@[simp]
theorem compMap_apply {V : Type*} (φ : V → V) (f : V → ℂ) (x : V) :
    compMap φ f x = f (φ x) := by
  simp [compMap]

theorem compMap_eq_weightedCompMap {V : Type*} (φ : V → V) :
    compMap φ = weightedCompMap 1 φ := by rfl

/-- Multiplication linear map $M_\psi(f) = \psi f$ on $V \to \mathbb{C}$. -/
def mulMap {V : Type*} (ψ : V → ℂ) : (V → ℂ) →ₗ[ℂ] (V → ℂ) :=
  weightedCompMap ψ id

@[simp]
theorem mulMap_apply {V : Type*} (ψ : V → ℂ) (f : V → ℂ) (x : V) :
    mulMap ψ f x = ψ x * f x := by
  simp [mulMap]

theorem mulMap_eq_weightedCompMap {V : Type*} (ψ : V → ℂ) :
    mulMap ψ = weightedCompMap ψ id := by rfl

@[simp]
theorem mulMap_one {V : Type*} : mulMap (1 : V → ℂ) = LinearMap.id := by
  ext f x; simp

/-- Factorization $W_{\psi,\varphi} = M_\psi \circ C_\varphi$ on $V \to \mathbb{C}$. -/
theorem weightedCompMap_eq_mulMap_comp_compMap {V : Type*} (ψ : V → ℂ) (φ : V → V) :
    weightedCompMap ψ φ = (mulMap ψ).comp (compMap φ) := by
  ext f x; simp

/-! ### Bounded operators, operator quasi-norm, and norm-preserving operators -/

section BoundedOperators

variable {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (hT : T.IsTree) (o : V)
  (σ₁ : V → ℝ) (hσ₁ : IsWeight σ₁) (p : ℝ≥0∞)
  (σ₂ : V → ℝ) (hσ₂ : IsWeight σ₂) (q : ℝ≥0∞)

/-- Predicate stating that a linear map $L : (V \to \mathbb{C}) \toₗ[\mathbb{C}] (V \to \mathbb{C})$
maps $\mathbb{T}_{\sigma_1,p}$ continuously into $\mathbb{T}_{\sigma_2,q}$, i.e., defines a bounded
linear operator $\mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,q}$. -/
def IsBoundedHardyOp (L : (V → ℂ) →ₗ[ℂ] (V → ℂ)) : Prop :=
  ∃ W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q,
    ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p, ⇑(W f) = L ⇑f

theorem isBoundedHardyOp_def (L : (V → ℂ) →ₗ[ℂ] (V → ℂ)) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L =
      (∃ W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q,
        ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p, ⇑(W f) = L ⇑f) := by rfl

variable {T hT o σ₁ hσ₁ p σ₂ hσ₂ q}

/-- Every continuous linear operator between $\mathbb{T}_{\sigma_1,p}$ and
$\mathbb{T}_{\sigma_2,q}$ ($0 < p, q \le \infty$) admits a finite quasi-operator bound. -/
theorem exists_bound_of_clm (hp : 0 < p) (hq : 0 < q)
    (W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p, ‖W f‖ ≤ C * ‖f‖ := by
  have hpre : W ⁻¹' {g : WeightedTreeHardy T hT o σ₂ hσ₂ q | ‖g‖ < 1} ∈
      𝓝 (0 : WeightedTreeHardy T hT o σ₁ hσ₁ p) := by
    have h0 : Tendsto W (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt] using (W.continuous.continuousAt (x := 0))
    exact h0
      ((nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ₂) (hσ := hσ₂) hq).mem_of_mem
        zero_lt_one)
  obtain ⟨δ, hδ, hsub⟩ :=
    ((nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ₁) (hσ := hσ₁) hp).mem_iff).mp
      hpre
  refine ⟨2 / δ, by positivity, fun f ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  · have hfnorm : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg' f)
      (Ne.symm (mt (norm_eq_zero_iff' f).mp hf0))
    let c : ℂ := ((δ / (2 * ‖f‖) : ℝ) : ℂ)
    have hc_pos : 0 < δ / (2 * ‖f‖) := div_pos hδ (mul_pos zero_lt_two hfnorm)
    have hnorm_cf : ‖c • f‖ < δ := by
      rw [norm_smul' hp, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      calc
        δ / (2 * ‖f‖) * ‖f‖ = δ / 2 := by field_simp [hfnorm.ne']
        _ < δ := half_lt_self hδ
    have hWcf : ‖W (c • f)‖ < 1 := hsub hnorm_cf
    rw [map_smul, norm_smul' hq, Complex.norm_real, Real.norm_of_nonneg hc_pos.le] at hWcf
    have hle : δ / (2 * ‖f‖) * ‖W f‖ ≤ 1 := hWcf.le
    calc
      ‖W f‖ = (2 * ‖f‖ / δ) * (δ / (2 * ‖f‖) * ‖W f‖) := by
        field_simp [hδ.ne', hfnorm.ne']
      _ ≤ (2 * ‖f‖ / δ) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 / δ * ‖f‖ := by ring

/-- Construct a continuous linear operator $\mathbb{T}_{\sigma_1,p} \toL[\mathbb{C}]
\mathbb{T}_{\sigma_2,q}$ from a norm/quasi-norm bound ($0 < p, q \le \infty$). -/
noncomputable def mkHardyCLM (hp : 0 < p) (hq : 0 < q)
    (L : WeightedTreeHardy T hT o σ₁ hσ₁ p →ₗ[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ f, ‖L f‖ ≤ C * ‖f‖) :
    WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q where
  toLinearMap := L
  cont := by
    refine continuous_of_continuousAt_zero L.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero,
      (nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ₂) (hσ := hσ₂)
        hq).tendsto_right_iff]
    intro ε hε
    let δ : ℝ := ε / (C + 1)
    have hC1 : 0 < C + 1 := by linarith
    have hδ : 0 < δ := div_pos hε hC1
    filter_upwards [
      (nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ₁) (hσ := hσ₁) hp).mem_of_mem
        hδ] with f hf
    calc
      ‖L f‖ ≤ C * ‖f‖ := hbound f
      _ ≤ (C + 1) * ‖f‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg' f)
      _ < (C + 1) * δ := mul_lt_mul_of_pos_left hf hC1
      _ = ε := mul_div_cancel₀ ε hC1.ne'

@[simp]
theorem mkHardyCLM_apply (hp : 0 < p) (hq : 0 < q)
    (L : WeightedTreeHardy T hT o σ₁ hσ₁ p →ₗ[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ f, ‖L f‖ ≤ C * ‖f‖)
    (f : WeightedTreeHardy T hT o σ₁ hσ₁ p) :
    mkHardyCLM hp hq L hC hbound f = L f := by rfl

/-- Norm-bound characterization of `IsBoundedHardyOp` for $0 < p, q \le \infty$. -/
theorem isBoundedHardyOp_iff_exists_bound (hp : 0 < p) (hq : 0 < q)
    {L : (V → ℂ) →ₗ[ℂ] (V → ℂ)} :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L ↔
      (∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p, MemWeightedTreeHardy T o σ₂ q (L ⇑f)) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p, hardyNorm T o σ₂ q (L ⇑f) ≤ C * ‖f‖ := by
  constructor
  · rintro ⟨W, hW⟩
    obtain ⟨C, hC, hb⟩ := exists_bound_of_clm hp hq W
    refine ⟨fun f ↦ hW f ▸ mem_hardy (W f), C, hC, fun f ↦ ?_⟩
    simpa [norm_def, hW f] using hb f
  · rintro ⟨hmem, C, hC, hb⟩
    let L₀ : WeightedTreeHardy T hT o σ₁ hσ₁ p →ₗ[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q :=
      { toFun := fun f ↦ ⟨L ⇑f, hmem f⟩
        map_add' := fun f g ↦ DFunLike.coe_injective (by simp)
        map_smul' := fun c f ↦ DFunLike.coe_injective (by simp) }
    exact ⟨mkHardyCLM hp hq L₀ hC (fun f ↦ hb f), fun _ ↦ rfl⟩

/-- The unique continuous linear operator associated with `h : IsBoundedHardyOp ... L`. -/
noncomputable def IsBoundedHardyOp.clm {L : (V → ℂ) →ₗ[ℂ] (V → ℂ)}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L) :
    WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q :=
  h.choose

@[simp]
theorem IsBoundedHardyOp.coe_clm_apply {L : (V → ℂ) →ₗ[ℂ] (V → ℂ)}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L)
    (f : WeightedTreeHardy T hT o σ₁ hσ₁ p) :
    ⇑(h.clm f) = L ⇑f :=
  h.choose_spec f

theorem IsBoundedHardyOp.clm_apply {L : (V → ℂ) →ₗ[ℂ] (V → ℂ)}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L)
    (f : WeightedTreeHardy T hT o σ₁ hσ₁ p) (x : V) :
    h.clm f x = L ⇑f x :=
  congr_fun (h.coe_clm_apply f) x

theorem IsBoundedHardyOp.clm_unique {L : (V → ℂ) →ₗ[ℂ] (V → ℂ)}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L)
    {W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q}
    (hW : ∀ f, ⇑(W f) = L ⇑f) :
    W = h.clm := by
  ext f : 1
  exact DFunLike.coe_injective ((hW f).trans (h.coe_clm_apply f).symm)

/-- Operator norm/quasi-norm $\|W\| = \inf\{c \ge 0 \mid \forall f,\; \|Wf\| \le c \|f\|\}$ for a
continuous linear operator between weighted Hardy spaces ($0 < p, q \le \infty$). -/
noncomputable def quasiOpNorm
    (W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p, ‖W f‖ ≤ c * ‖f‖}

theorem quasiOpNorm_def
    (W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q) :
    quasiOpNorm W =
      sInf {c : ℝ | 0 ≤ c ∧ ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p, ‖W f‖ ≤ c * ‖f‖} := by rfl

theorem quasiOpNorm_nonneg
    (W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q) :
    0 ≤ quasiOpNorm W :=
  Real.sInf_nonneg fun _ hc ↦ hc.1

theorem quasiOpNorm_le_bound (hp : 0 < p) (hq : 0 < q)
    (W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ f, ‖W f‖ ≤ C * ‖f‖) :
    quasiOpNorm W ≤ C := by
  let _ := hp; let _ := hq
  exact csInf_le ⟨0, fun _ hc ↦ hc.1⟩ ⟨hC, hb⟩

theorem le_quasiOpNorm (hp : 0 < p) (hq : 0 < q)
    (W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q)
    (f : WeightedTreeHardy T hT o σ₁ hσ₁ p) :
    ‖W f‖ ≤ quasiOpNorm W * ‖f‖ := by
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_bound_of_clm hp hq W
  have hne : {c : ℝ | 0 ≤ c ∧ ∀ g, ‖W g‖ ≤ c * ‖g‖}.Nonempty := ⟨C₀, hC₀, hb₀⟩
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  · have hfn : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg' f)
      (Ne.symm (mt (norm_eq_zero_iff' f).mp hf0))
    rw [← div_le_iff₀ hfn]
    refine le_csInf hne fun c hc ↦ ?_
    exact (div_le_iff₀ hfn).mpr (hc.2 f)

theorem quasiOpNorm_eq_of_bounds (hp : 0 < p) (hq : 0 < q)
    (W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q)
    {M : ℝ} (hM : 0 ≤ M) (hub : ∀ f, ‖W f‖ ≤ M * ‖f‖) (hlb : M ≤ quasiOpNorm W) :
    quasiOpNorm W = M :=
  le_antisymm (quasiOpNorm_le_bound hp hq W hM hub) hlb

/-- In the Banach regime $1 \le p, q \le \infty$, `quasiOpNorm W` coincides with Mathlib's
canonical `ContinuousLinearMap` operator norm `‖W‖`. -/
@[simp]
theorem quasiOpNorm_eq_norm [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)]
    (W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q) :
    quasiOpNorm W = ‖W‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  have hq0 : 0 < q := zero_lt_one.trans_le hq.out
  refine le_antisymm
    (quasiOpNorm_le_bound hp0 hq0 W (norm_nonneg W) W.le_opNorm)
    (W.opNorm_le_bound (quasiOpNorm_nonneg W) (le_quasiOpNorm hp0 hq0 W))

/-- Submultiplicativity of `quasiOpNorm` under composition of bounded operators. -/
theorem quasiOpNorm_comp_le {σ₃ : V → ℝ} {hσ₃ : IsWeight σ₃} {r : ℝ≥0∞}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (W₂ : WeightedTreeHardy T hT o σ₂ hσ₂ q →L[ℂ] WeightedTreeHardy T hT o σ₃ hσ₃ r)
    (W₁ : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q) :
    quasiOpNorm (W₂.comp W₁) ≤ quasiOpNorm W₂ * quasiOpNorm W₁ := by
  refine quasiOpNorm_le_bound hp hr (W₂.comp W₁)
    (mul_nonneg (quasiOpNorm_nonneg W₂) (quasiOpNorm_nonneg W₁)) fun f ↦ ?_
  calc
    ‖W₂ (W₁ f)‖ ≤ quasiOpNorm W₂ * ‖W₁ f‖ := le_quasiOpNorm hq hr W₂ (W₁ f)
    _ ≤ quasiOpNorm W₂ * (quasiOpNorm W₁ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (le_quasiOpNorm hp hq W₁ f) (quasiOpNorm_nonneg W₂)
    _ = (quasiOpNorm W₂ * quasiOpNorm W₁) * ‖f‖ := (mul_assoc _ _ _).symm

/-- Predicate stating that an operator $W : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,q}$
preserves the Hardy norm/quasi-norm ($\|W f\|_{\sigma_2,q} = \|f\|_{\sigma_1,p}$ for all $f$). -/
def IsNormPreserving
    (W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q) : Prop :=
  ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p, ‖W f‖ = ‖f‖

@[simp]
theorem isNormPreserving_iff
    (W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q) :
    IsNormPreserving W ↔ ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p, ‖W f‖ = ‖f‖ := Iff.rfl

/-- In the Banach regime $1 \le p, q \le \infty$, `IsNormPreserving W` is equivalent to Mathlib's
metric `Isometry W`. -/
theorem isNormPreserving_iff_isometry [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)]
    (W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q) :
    IsNormPreserving W ↔ Isometry W := by
  rw [isometry_iff_dist_eq]
  constructor
  · intro h f g
    rw [dist_eq_norm_of_one_le hq.out, dist_eq_norm_of_one_le hp.out, ← map_sub, h (f - g)]
  · intro h f
    simpa [dist_eq_norm_of_one_le hq.out, dist_eq_norm_of_one_le hp.out] using h f 0

end BoundedOperators

end Papers.arxiv_2112_08323
