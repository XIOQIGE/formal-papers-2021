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

public import Mathlib.Analysis.Normed.Module.Basic
public import Papers.arxiv_2112_08323.Defs

/-!
# Metric, Normed, and Test-Function Structure on $\mathbb{T}_{\sigma,p}$

This module equips `Papers.arxiv_2112_08323.WeightedTreeHardy` ($\mathbb{T}_{\sigma,p}$) with
its norm/quasi-norm, translation-invariant metric, topological vector space instances for
$0 < p \le \infty$, Banach-space norm instances for $1 \le p \le \infty$, pointwise growth bound,
and canonical test functions ($\chi_y$, normalized point masses $f_y$, and reciprocal-weight
functions $1/\sigma$).

## Main declarations

* `Papers.arxiv_2112_08323.instMetricSpace`: translation-invariant metric on
  $\mathbb{T}_{\sigma,p}$ for all $p \in [0, \infty]$.
* `Papers.arxiv_2112_08323.instNormedAddCommGroup`, `Papers.arxiv_2112_08323.instNormedSpace`:
  normed space structure on $\mathbb{T}_{\sigma,p}$ for $1 \le p \le \infty$.
* `Papers.arxiv_2112_08323.norm_apply_le`: pointwise growth estimate
  $\|f(x)\| \le \frac{c_{|x|}^{1/p}}{\sigma(x)} \|f\|_{\sigma,p}$.
* `Papers.arxiv_2112_08323.pointIndicator`, `Papers.arxiv_2112_08323.normalizedPoint`:
  characteristic function $\chi_y$ and unit-norm point mass $f_y$.

## Source correspondence

* `main.tex`,  (lines 339–366) and
   (lines 384–403).

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set SimpleGraph
open scoped ENNReal NNReal Topology Uniformity

namespace Papers.arxiv_2112_08323

section SpaceAPI

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ : V → ℝ} {hσ : IsWeight σ} {p : ℝ≥0∞}

/-- The norm/quasi-norm $\|f\|_{\sigma,p}$ on `WeightedTreeHardy T hT o σ hσ p`. -/
noncomputable instance : Norm (WeightedTreeHardy T hT o σ hσ p) where
  norm f := hardyNorm T o σ p f

theorem norm_def (f : WeightedTreeHardy T hT o σ hσ p) : ‖f‖ = hardyNorm T o σ p f := by rfl

theorem norm_eq_ciSup_top (f : WeightedTreeHardy T hT o σ hσ ∞) :
    ‖f‖ = ⨆ x : V, σ x * ‖f x‖ := by
  rw [norm_def, hardyNorm_top]

theorem norm_eq_ciSup_levelMean (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (f : WeightedTreeHardy T hT o σ hσ p) :
    ‖f‖ = ⨆ n : ℕ, levelMean T o σ p.toReal n f := by
  rw [norm_def, hardyNorm_of_ne_zero_of_ne_top T o σ hp0 hp_top]

theorem mul_norm_apply_le_norm_top (f : WeightedTreeHardy T hT o σ hσ ∞) (x : V) :
    σ x * ‖f x‖ ≤ ‖f‖ := by
  rw [norm_eq_ciSup_top]
  exact le_ciSup ((memWeightedTreeHardy_top_iff T o σ).mp (mem_hardy f)) x

theorem levelMean_le_norm (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (f : WeightedTreeHardy T hT o σ hσ p) (n : ℕ) :
    levelMean T o σ p.toReal n f ≤ ‖f‖ := by
  rw [norm_eq_ciSup_levelMean hp0 hp_top]
  exact le_ciSup ((memWeightedTreeHardy_iff_bddAbove T o σ hp0 hp_top).mp (mem_hardy f)) n

theorem norm_nonneg' (f : WeightedTreeHardy T hT o σ hσ p) : 0 ≤ ‖f‖ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have hf := (memWeightedTreeHardy_zero_iff T o σ).mp (mem_hardy f)
    rw [norm_def, hardyNorm_zero_of_finite T o σ hf]
    positivity
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact (mul_nonneg (hσ.nonneg o) (norm_nonneg (f o))).trans (mul_norm_apply_le_norm_top f o)
  · exact (levelMean_nonneg T o hσ p.toReal 0 f).trans (levelMean_le_norm hp0 hp_top f 0)

theorem norm_top_le_iff {C : ℝ} (_hC : 0 ≤ C) {f : WeightedTreeHardy T hT o σ hσ ∞} :
    ‖f‖ ≤ C ↔ ∀ x : V, σ x * ‖f x‖ ≤ C := by
  have : Nonempty V := hT.connected.nonempty
  rw [norm_eq_ciSup_top]
  exact ciSup_le_iff ((memWeightedTreeHardy_top_iff T o σ).mp (mem_hardy f))

theorem norm_le_iff_levelMean_le (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {C : ℝ}
    {f : WeightedTreeHardy T hT o σ hσ p} :
    ‖f‖ ≤ C ↔ ∀ n : ℕ, levelMean T o σ p.toReal n f ≤ C := by
  rw [norm_eq_ciSup_levelMean hp0 hp_top]
  exact ciSup_le_iff ((memWeightedTreeHardy_iff_bddAbove T o σ hp0 hp_top).mp (mem_hardy f))

@[simp]
theorem norm_zero' : ‖(0 : WeightedTreeHardy T hT o σ hσ p)‖ = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have h0 : {x : V | (0 : WeightedTreeHardy T hT o σ hσ 0) x ≠ 0}.Finite := by simp
    rw [norm_def, hardyNorm_zero_of_finite T o σ h0]
    simp
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine le_antisymm ?_ (norm_nonneg' 0)
    rw [norm_top_le_iff le_rfl]
    intro x; simp
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    refine le_antisymm ?_ (norm_nonneg' 0)
    rw [norm_le_iff_levelMean_le hp0 hp_top]
    intro n; simp [levelMean_zero T o σ hpr n]

@[simp]
theorem norm_neg' (f : WeightedTreeHardy T hT o σ hσ p) : ‖-f‖ = ‖f‖ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have hf := (memWeightedTreeHardy_zero_iff T o σ).mp (mem_hardy f)
    have hnf := (memWeightedTreeHardy_zero_iff T o σ).mp (mem_hardy (-f))
    rw [norm_def, norm_def, hardyNorm_zero_of_finite T o σ hnf, hardyNorm_zero_of_finite T o σ hf]
    have hset : hnf.toFinset = hf.toFinset := by ext x; simp
    rw [hset]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp [norm_eq_ciSup_top]
  · simp [norm_eq_ciSup_levelMean hp0 hp_top]

theorem norm_smul' (hp : 0 < p) (c : ℂ) (f : WeightedTreeHardy T hT o σ hσ p) :
    ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hub : ∀ (a : ℂ) (g : WeightedTreeHardy T hT o σ hσ p), ‖a • g‖ ≤ ‖a‖ * ‖g‖ := by
    intro a g
    rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [norm_top_le_iff (mul_nonneg (norm_nonneg a) (norm_nonneg' g))]
      intro x
      calc
        σ x * ‖(a • g) x‖ = ‖a‖ * (σ x * ‖g x‖) := by simp; ring
        _ ≤ ‖a‖ * ‖g‖ := mul_le_mul_of_nonneg_left (mul_norm_apply_le_norm_top g x) (norm_nonneg a)
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
      rw [norm_le_iff_levelMean_le hp.ne' hp_top]
      intro n
      rw [coe_smul, levelMean_smul T o hσ hpr n a g]
      exact mul_le_mul_of_nonneg_left (levelMean_le_norm hp.ne' hp_top g n) (norm_nonneg a)
  refine le_antisymm (hub c f) ?_
  have hinv := hub c⁻¹ (c • f)
  rw [inv_smul_smul₀ hc, norm_inv] at hinv
  calc
    ‖c‖ * ‖f‖ ≤ ‖c‖ * (‖c‖⁻¹ * ‖c • f‖) := mul_le_mul_of_nonneg_left hinv hpos.le
    _ = ‖c • f‖ := by field_simp [hpos.ne']

/-- Pointwise growth estimate for $f \in \mathbb{T}_{\sigma,p}$ ($0 < p \le \infty$):
$\|f(x)\| \le \frac{c_{|x|}^{1/p}}{\sigma(x)} \|f\|_{\sigma,p}$ (with $1/\infty = 0$ so
$c_{|x|}^0 = 1$ at $p = \infty$). -/
theorem norm_apply_le (hp : 0 < p) (f : WeightedTreeHardy T hT o σ hσ p) (x : V) :
    ‖f x‖ ≤ (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ x * ‖f‖ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, one_div]
    rw [inv_mul_eq_div, le_div_iff₀' (hσ.pos x)]
    exact mul_norm_apply_le_norm_top f x
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hx_mem : x ∈ levelSphere T o (T.dist o x) := (mem_levelSphere hT o _).mpr rfl
    have hc_pos : 0 < (levelCard T o (T.dist o x) : ℝ) := by
      rw [levelCard_def]
      exact_mod_cast Finset.card_pos.mpr ⟨x, hx_mem⟩
    have hsingle : σ x ^ p.toReal * ‖f x‖ ^ p.toReal ≤
        ∑ y ∈ levelSphere T o (T.dist o x), σ y ^ p.toReal * ‖f y‖ ^ p.toReal :=
      Finset.single_le_sum (fun y _ ↦
        mul_nonneg (Real.rpow_nonneg (hσ.nonneg y) _) (Real.rpow_nonneg (norm_nonneg _) _)) hx_mem
    have hmean : σ x * ‖f x‖ ≤
        (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) *
          levelMean T o σ p.toReal (T.dist o x) f := by
      have hrpow : (σ x * ‖f x‖) ^ p.toReal ≤
          (levelCard T o (T.dist o x) : ℝ) *
            levelMean T o σ p.toReal (T.dist o x) f ^ p.toReal := by
        rw [levelMean_rpow T o hσ hpr (T.dist o x) f, ← mul_assoc,
          mul_one_div_cancel hc_pos.ne', one_mul, Real.mul_rpow (hσ.nonneg x) (norm_nonneg (f x))]
        exact hsingle
      have hlhs_nn : 0 ≤ (σ x * ‖f x‖) ^ p.toReal :=
        Real.rpow_nonneg (mul_nonneg (hσ.nonneg x) (norm_nonneg _)) _
      have hm_nn : 0 ≤ levelMean T o σ p.toReal (T.dist o x) f ^ p.toReal :=
        Real.rpow_nonneg (levelMean_nonneg T o hσ _ _ f) _
      calc
        σ x * ‖f x‖ = ((σ x * ‖f x‖) ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (mul_nonneg (hσ.nonneg x) (norm_nonneg _)),
            mul_one_div_cancel hpr.ne', Real.rpow_one]
        _ ≤ ((levelCard T o (T.dist o x) : ℝ) *
              levelMean T o σ p.toReal (T.dist o x) f ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow hlhs_nn hrpow (by positivity)
        _ = (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) *
              levelMean T o σ p.toReal (T.dist o x) f := by
          rw [Real.mul_rpow hc_pos.le hm_nn,
            ← Real.rpow_mul (levelMean_nonneg T o hσ _ _ f), mul_one_div_cancel hpr.ne',
            Real.rpow_one]
    have hcr_nn : 0 ≤ (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) :=
      Real.rpow_nonneg hc_pos.le _
    have hbound : σ x * ‖f x‖ ≤ (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) * ‖f‖ :=
      hmean.trans (mul_le_mul_of_nonneg_left (levelMean_le_norm hp.ne' hp_top f _) hcr_nn)
    rw [div_mul_eq_mul_div, le_div_iff₀' (hσ.pos x)]
    exact hbound

theorem norm_eq_zero_iff' (f : WeightedTreeHardy T hT o σ hσ p) : ‖f‖ = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ by simp [hf]⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · ext x
    have hf_fin := (memWeightedTreeHardy_zero_iff T o σ).mp (mem_hardy f)
    have hcard : hf_fin.toFinset.card = 0 := by
      have : (hf_fin.toFinset.card : ℝ) = 0 := by
        rwa [norm_def, hardyNorm_zero_of_finite T o σ hf_fin] at h0
      exact_mod_cast this
    have hempty : hf_fin.toFinset = ∅ := Finset.card_eq_zero.mp hcard
    by_contra hx
    have : x ∈ hf_fin.toFinset := hf_fin.mem_toFinset.mpr hx
    simp [hempty] at this
  · ext x
    have hle := norm_apply_le (pos_iff_ne_zero.mpr hp0) f x
    rw [h0, mul_zero] at hle
    exact norm_le_zero_iff.mp hle

theorem norm_add_le_of_one_le (hp : 1 ≤ p) (f g : WeightedTreeHardy T hT o σ hσ p) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [norm_top_le_iff (add_nonneg (norm_nonneg' f) (norm_nonneg' g))]
    intro x
    calc
      σ x * ‖(f + g) x‖ ≤ σ x * ‖f x‖ + σ x * ‖g x‖ := by
        simpa [mul_add] using mul_le_mul_of_nonneg_left (norm_add_le (f x) (g x)) (hσ.nonneg x)
      _ ≤ ‖f‖ + ‖g‖ :=
        add_le_add (mul_norm_apply_le_norm_top f x) (mul_norm_apply_le_norm_top g x)
  · have hp1 : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top hp
    rw [norm_le_iff_levelMean_le hp0 hp_top]
    intro n
    exact (levelMean_add_le_of_one_le T o hσ hp1 n f g).trans
      (add_le_add (levelMean_le_norm hp0 hp_top f n) (levelMean_le_norm hp0 hp_top g n))

theorem norm_rpow_add_le_of_le_one (hp0 : p ≠ 0) (hp1 : p ≤ 1)
    (f g : WeightedTreeHardy T hT o σ hσ p) :
    ‖f + g‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal := by
  have hp_top : p ≠ ∞ := (hp1.trans_lt ENNReal.one_lt_top).ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpr1 : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp1
  have hfg_nn : 0 ≤ ‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg' f) _) (Real.rpow_nonneg (norm_nonneg' g) _)
  have hle : ‖f + g‖ ≤ (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) ^ (1 / p.toReal) := by
    rw [norm_le_iff_levelMean_le hp0 hp_top]
    intro n
    have hn : levelMean T o σ p.toReal n (f + g) ^ p.toReal ≤
        ‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal :=
      (levelMean_rpow_add_le_of_le_one T o hσ hpr hpr1 n f g).trans
        (add_le_add
          (Real.rpow_le_rpow (levelMean_nonneg T o hσ _ n f)
            (levelMean_le_norm hp0 hp_top f n) hpr.le)
          (Real.rpow_le_rpow (levelMean_nonneg T o hσ _ n g)
            (levelMean_le_norm hp0 hp_top g n) hpr.le))
    have hlhs_nn : 0 ≤ levelMean T o σ p.toReal n (f + g) ^ p.toReal :=
      Real.rpow_nonneg (levelMean_nonneg T o hσ _ n (f + g)) _
    calc
      levelMean T o σ p.toReal n (f + g)
        = (levelMean T o σ p.toReal n (f + g) ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (levelMean_nonneg T o hσ _ n (f + g)),
            mul_one_div_cancel hpr.ne', Real.rpow_one]
      _ ≤ (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow hlhs_nn hn (by positivity)
  calc
    ‖f + g‖ ^ p.toReal ≤ ((‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal :=
      Real.rpow_le_rpow (norm_nonneg' (f + g)) hle hpr.le
    _ = ‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal := by
      rw [← Real.rpow_mul hfg_nn, one_div_mul_cancel hpr.ne', Real.rpow_one]

/-! ### Metric, topological vector space, and Banach-space instances -/

/-- Translation-invariant metric on $\mathbb{T}_{\sigma,p}$: equal to $\|f - g\|_{\sigma,p}$ when
$1 \le p \le \infty$ (or $p = 0$) and $\|f - g\|_{\sigma,p}^p$ when $0 < p < 1$. -/
noncomputable def hardyDist (f g : WeightedTreeHardy T hT o σ hσ p) : ℝ := by
  classical
  exact if p = 0 ∨ 1 ≤ p then ‖-f + g‖ else ‖-f + g‖ ^ p.toReal

noncomputable instance instMetricSpace : MetricSpace (WeightedTreeHardy T hT o σ hσ p) where
  dist := hardyDist
  dist_self f := by
    dsimp [hardyDist]
    split_ifs with h
    · simp
    · push Not at h
      have hp_top : p ≠ ∞ := (h.2.trans ENNReal.one_lt_top).ne
      have hpr : 0 < p.toReal := ENNReal.toReal_pos h.1 hp_top
      simp [Real.zero_rpow hpr.ne']
  dist_comm f g := by
    dsimp [hardyDist]
    have hneg : ‖-f + g‖ = ‖-g + f‖ := by
      rw [← norm_neg' (-f + g)]
      congr 1
      abel
    rw [hneg]
  dist_triangle f g h := by
    dsimp [hardyDist]
    have hsplit : -f + h = (-f + g) + (-g + h) := by abel
    split_ifs with hp_case
    · rcases hp_case with rfl | hp1
      · classical
        have hfin_fh := (memWeightedTreeHardy_zero_iff T o σ).mp (mem_hardy (-f + h))
        have hfin_fg := (memWeightedTreeHardy_zero_iff T o σ).mp (mem_hardy (-f + g))
        have hfin_gh := (memWeightedTreeHardy_zero_iff T o σ).mp (mem_hardy (-g + h))
        have hsub : hfin_fh.toFinset ⊆ hfin_fg.toFinset ∪ hfin_gh.toFinset := by
          intro x hx
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
          rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
            Set.mem_ofPred_eq, Set.mem_ofPred_eq]
          by_contra hnot
          push Not at hnot
          apply hx
          rw [show (-f + h) x = (-f + g) x + (-g + h) x by simp, hnot.1, hnot.2, add_zero]
        rw [norm_def, norm_def, norm_def,
          hardyNorm_zero_of_finite T o σ hfin_fh,
          hardyNorm_zero_of_finite T o σ hfin_fg,
          hardyNorm_zero_of_finite T o σ hfin_gh]
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      · rw [hsplit]
        exact norm_add_le_of_one_le hp1 (-f + g) (-g + h)
    · push Not at hp_case
      rw [hsplit]
      exact norm_rpow_add_le_of_le_one hp_case.1 hp_case.2.le (-f + g) (-g + h)
  eq_of_dist_eq_zero {f g} hd := by
    dsimp [hardyDist] at hd
    split_ifs at hd with hp_case
    · have h0 : -f + g = 0 := (norm_eq_zero_iff' (-f + g)).mp hd
      exact neg_add_eq_zero.mp h0
    · push Not at hp_case
      have hp_top : p ≠ ∞ := (hp_case.2.trans ENNReal.one_lt_top).ne
      have hpr : 0 < p.toReal := ENNReal.toReal_pos hp_case.1 hp_top
      have hn : ‖-f + g‖ = 0 :=
        (Real.rpow_eq_zero (norm_nonneg' _) hpr.ne').mp hd
      exact neg_add_eq_zero.mp ((norm_eq_zero_iff' (-f + g)).mp hn)

private theorem dist_eq_hardyDist (f g : WeightedTreeHardy T hT o σ hσ p) :
    dist f g = hardyDist f g := by rfl

theorem dist_eq_norm_of_one_le (hp : 1 ≤ p) (f g : WeightedTreeHardy T hT o σ hσ p) :
    dist f g = ‖f - g‖ := by
  rw [dist_eq_hardyDist]
  dsimp [hardyDist]
  rw [ite_eq_left (Or.inr hp), show -f + g = -(f - g) by abel, norm_neg']

theorem dist_eq_norm_rpow_of_lt_one (hp0 : p ≠ 0) (hp1 : p < 1)
    (f g : WeightedTreeHardy T hT o σ hσ p) :
    dist f g = ‖f - g‖ ^ p.toReal := by
  rw [dist_eq_hardyDist]
  dsimp [hardyDist]
  split_ifs with h
  · exfalso
    rcases h with rfl | h1
    · exact hp0 rfl
    · exact hp1.not_ge h1
  · rw [show -f + g = -(f - g) by abel, norm_neg']

noncomputable instance instNormedAddCommGroup [hp : Fact (1 ≤ p)] :
    NormedAddCommGroup (WeightedTreeHardy T hT o σ hσ p) where
  toMetricSpace := instMetricSpace
  dist_eq f g := by
    rw [dist_eq_hardyDist]
    dsimp [hardyDist]
    exact ite_eq_left (Or.inr hp.out)

noncomputable instance instNormedSpace [hp : Fact (1 ≤ p)] :
    NormedSpace ℂ (WeightedTreeHardy T hT o σ hσ p) where
  norm_smul_le c f := (norm_smul' (zero_lt_one.trans_le hp.out) c f).le

instance instIsUniformAddGroup : IsUniformAddGroup (WeightedTreeHardy T hT o σ hσ p) := by
  refine IsUniformAddGroup.mk ?_
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, ?_⟩
  rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ hdist
  have hf : dist f₁ f₂ < ε / 2 := (le_max_left _ _).trans_lt hdist
  have hg : dist g₁ g₂ < ε / 2 := (le_max_right _ _).trans_lt hdist
  have hmid : dist (f₁ - g₁) (f₂ - g₁) = dist f₁ f₂ := by
    rw [dist_eq_hardyDist, dist_eq_hardyDist]
    dsimp [hardyDist]
    rw [show -(f₁ - g₁) + (f₂ - g₁) = -f₁ + f₂ by abel]
  have hmid2 : dist (f₂ - g₁) (f₂ - g₂) = dist g₁ g₂ := by
    rw [dist_eq_hardyDist, dist_eq_hardyDist]
    dsimp [hardyDist]
    rw [show -(f₂ - g₁) + (f₂ - g₂) = -(-g₁ + g₂) by abel, norm_neg']
  calc
    dist (f₁ - g₁) (f₂ - g₂) ≤ dist (f₁ - g₁) (f₂ - g₁) + dist (f₂ - g₁) (f₂ - g₂) :=
      dist_triangle _ _ _
    _ = dist f₁ f₂ + dist g₁ g₂ := by rw [hmid, hmid2]
    _ < ε / 2 + ε / 2 := add_lt_add hf hg
    _ = ε := add_halves ε

theorem nhds_zero_hasBasis_norm (hp : 0 < p) :
    (𝓝 (0 : WeightedTreeHardy T hT o σ hσ p)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {f : WeightedTreeHardy T hT o σ hσ p | ‖f‖ < ε}) := by
  rcases le_or_gt 1 p with hp1 | hp1
  · refine Metric.nhds_basis_ball.congr (fun _ ↦ Iff.rfl) fun ε _ ↦ ?_
    ext f
    simp [Metric.mem_ball, dist_eq_norm_of_one_le hp1]
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' (hp1.trans ENNReal.one_lt_top).ne
    refine ⟨fun s ↦ ?_⟩
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨δ, hδ, hsub⟩
      refine ⟨δ ^ (1 / p.toReal), Real.rpow_pos_of_pos hδ _, fun f hf ↦ hsub ?_⟩
      rw [Metric.mem_ball, dist_eq_norm_rpow_of_lt_one hp.ne' hp1, sub_zero]
      calc
        ‖f‖ ^ p.toReal < (δ ^ (1 / p.toReal)) ^ p.toReal :=
          Real.rpow_lt_rpow (norm_nonneg' f) hf hpr
        _ = δ := by rw [← Real.rpow_mul hδ.le, one_div_mul_cancel hpr.ne', Real.rpow_one]
    · rintro ⟨ε, hε, hsub⟩
      refine ⟨ε ^ p.toReal, Real.rpow_pos_of_pos hε _, fun f hf ↦ hsub ?_⟩
      rw [Metric.mem_ball, dist_eq_norm_rpow_of_lt_one hp.ne' hp1, sub_zero] at hf
      change ‖f‖ < ε
      have hlhs_nn : 0 ≤ ‖f‖ ^ p.toReal := Real.rpow_nonneg (norm_nonneg' f) _
      calc
        ‖f‖ = (‖f‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (norm_nonneg' f), mul_one_div_cancel hpr.ne', Real.rpow_one]
        _ < (ε ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_lt_rpow hlhs_nn hf (by positivity)
        _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hpr.ne', Real.rpow_one]

theorem tendsto_iff_norm_sub_tendsto_zero {ι : Type*} {l : Filter ι} (hp : 0 < p)
    {u : ι → WeightedTreeHardy T hT o σ hσ p} {f : WeightedTreeHardy T hT o σ hσ p} :
    Tendsto u l (𝓝 f) ↔ Tendsto (fun i ↦ ‖u i - f‖) l (𝓝 0) := by
  have hshift : Tendsto u l (𝓝 f) ↔ Tendsto (fun i ↦ u i - f) l (𝓝 0) := by
    constructor <;> intro h
    · simpa using h.sub_const f
    · simpa using h.add_const f
  rw [hshift,
    (nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ) (hσ := hσ) hp).tendsto_right_iff,
    Metric.nhds_basis_ball.tendsto_right_iff]
  refine forall₂_congr fun ε _ ↦ Filter.eventually_congr (Eventually.of_forall fun i ↦ ?_)
  simp [Metric.mem_ball, abs_of_nonneg (norm_nonneg' _)]

theorem continuous_smul_of_pos (hp : 0 < p) :
    Continuous (fun q : ℂ × WeightedTreeHardy T hT o σ hσ p ↦ q.1 • q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨c₀, f₀⟩
  rw [ContinuousAt]
  have hshift : Tendsto (fun q : ℂ × WeightedTreeHardy T hT o σ hσ p ↦ q.1 • q.2 - c₀ • f₀)
      (𝓝 (c₀, f₀)) (𝓝 0) ↔
      Tendsto (fun q : ℂ × WeightedTreeHardy T hT o σ hσ p ↦ q.1 • q.2)
        (𝓝 (c₀, f₀)) (𝓝 (c₀ • f₀)) := by
    constructor <;> intro h
    · simpa using h.add_const (c₀ • f₀)
    · simpa using h.sub_const (c₀ • f₀)
  rw [← hshift,
    (nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ) (hσ := hσ) hp).tendsto_right_iff]
  intro ε hε
  rcases le_or_gt 1 p with hp1 | hp1
  · let K : ℝ := ‖c₀‖ + 1 + ‖f₀‖ + 1
    have hK : 0 < K := by
      have : 0 ≤ ‖c₀‖ := norm_nonneg c₀
      have : 0 ≤ ‖f₀‖ := norm_nonneg' f₀
      dsimp [K]; linarith
    let δ : ℝ := min 1 (ε / (2 * K))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (mul_pos zero_lt_two hK))
    have hc_mem : Metric.ball c₀ δ ∈ 𝓝 c₀ := Metric.ball_mem_nhds c₀ hδ
    have hf_mem : {f : WeightedTreeHardy T hT o σ hσ p | ‖f - f₀‖ < δ} ∈ 𝓝 f₀ := by
      have h0 : {g : WeightedTreeHardy T hT o σ hσ p | ‖g‖ < δ} ∈ 𝓝 0 :=
        (nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ) (hσ := hσ) hp).mem_of_mem hδ
      have hsub_tendsto :
          Tendsto (fun f : WeightedTreeHardy T hT o σ hσ p ↦ f - f₀) (𝓝 f₀) (𝓝 0) := by
        simpa using ((continuous_sub_right f₀).continuousAt (x := f₀)).tendsto
      exact hsub_tendsto h0
    filter_upwards [prod_mem_nhds hc_mem hf_mem] with ⟨c, f⟩ ⟨hc, hf⟩
    rw [Metric.mem_ball, dist_eq_norm] at hc
    have hc1 : ‖c - c₀‖ < 1 := hc.trans_le (min_le_left _ _)
    have hc_bound : ‖c‖ ≤ ‖c₀‖ + 1 := by
      calc
        ‖c‖ = ‖(c - c₀) + c₀‖ := by ring_nf
        _ ≤ ‖c - c₀‖ + ‖c₀‖ := norm_add_le _ _
        _ ≤ ‖c₀‖ + 1 := by linarith
    have hsplit : c • f - c₀ • f₀ = c • (f - f₀) + (c - c₀) • f₀ := by module
    have hf0_nn : 0 ≤ ‖f₀‖ := norm_nonneg' f₀
    calc
      ‖c • f - c₀ • f₀‖ ≤ ‖c • (f - f₀)‖ + ‖(c - c₀) • f₀‖ := by
        rw [hsplit]; exact norm_add_le_of_one_le hp1 _ _
      _ = ‖c‖ * ‖f - f₀‖ + ‖c - c₀‖ * ‖f₀‖ := by rw [norm_smul' hp, norm_smul' hp]
      _ ≤ (‖c₀‖ + 1) * δ + δ * (‖f₀‖ + 1) := by
        refine add_le_add
          (mul_le_mul hc_bound hf.le (norm_nonneg' _) (by linarith [norm_nonneg c₀])) ?_
        exact mul_le_mul hc.le (by linarith) hf0_nn hδ.le
      _ = δ * K := by dsimp [K]; ring
      _ ≤ (ε / (2 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      _ = ε / 2 := by field_simp [hK.ne']
      _ < ε := half_lt_self hε
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' (hp1.trans ENNReal.one_lt_top).ne
    have hc0_pos : 0 < ‖c₀‖ + 1 := by linarith [norm_nonneg c₀]
    have hf0_pos : 0 < ‖f₀‖ + 1 := by linarith [norm_nonneg' f₀]
    let M : ℝ := (‖c₀‖ + 1) ^ p.toReal + (‖f₀‖ + 1) ^ p.toReal
    have hM : 0 < M := add_pos (Real.rpow_pos_of_pos hc0_pos _) (Real.rpow_pos_of_pos hf0_pos _)
    have hquot_pos : 0 < ε ^ p.toReal / (2 * M) :=
      div_pos (Real.rpow_pos_of_pos hε _) (mul_pos zero_lt_two hM)
    let δ : ℝ := min 1 ((ε ^ p.toReal / (2 * M)) ^ (1 / p.toReal))
    have hδ : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos hquot_pos _)
    have hc_mem : Metric.ball c₀ δ ∈ 𝓝 c₀ := Metric.ball_mem_nhds c₀ hδ
    have hf_mem : {f : WeightedTreeHardy T hT o σ hσ p | ‖f - f₀‖ < δ} ∈ 𝓝 f₀ := by
      have h0 : {g : WeightedTreeHardy T hT o σ hσ p | ‖g‖ < δ} ∈ 𝓝 0 :=
        (nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ) (hσ := hσ) hp).mem_of_mem hδ
      have hsub_tendsto :
          Tendsto (fun f : WeightedTreeHardy T hT o σ hσ p ↦ f - f₀) (𝓝 f₀) (𝓝 0) := by
        simpa using ((continuous_sub_right f₀).continuousAt (x := f₀)).tendsto
      exact hsub_tendsto h0
    filter_upwards [prod_mem_nhds hc_mem hf_mem] with ⟨c, f⟩ ⟨hc, hf⟩
    rw [Metric.mem_ball, dist_eq_norm] at hc
    have hc1 : ‖c - c₀‖ < 1 := hc.trans_le (min_le_left _ _)
    have hc_bound : ‖c‖ ≤ ‖c₀‖ + 1 := by
      calc
        ‖c‖ = ‖(c - c₀) + c₀‖ := by ring_nf
        _ ≤ ‖c - c₀‖ + ‖c₀‖ := norm_add_le _ _
        _ ≤ ‖c₀‖ + 1 := by linarith
    have hsplit : c • f - c₀ • f₀ = c • (f - f₀) + (c - c₀) • f₀ := by module
    have hrpow : ‖c • f - c₀ • f₀‖ ^ p.toReal < ε ^ p.toReal := by
      calc
        ‖c • f - c₀ • f₀‖ ^ p.toReal
          ≤ ‖c • (f - f₀)‖ ^ p.toReal + ‖(c - c₀) • f₀‖ ^ p.toReal := by
            rw [hsplit]; exact norm_rpow_add_le_of_le_one hp.ne' hp1.le _ _
        _ = (‖c‖ * ‖f - f₀‖) ^ p.toReal + (‖c - c₀‖ * ‖f₀‖) ^ p.toReal := by
            rw [norm_smul' hp, norm_smul' hp]
        _ = ‖c‖ ^ p.toReal * ‖f - f₀‖ ^ p.toReal +
              ‖c - c₀‖ ^ p.toReal * ‖f₀‖ ^ p.toReal := by
            rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg' _),
              Real.mul_rpow (norm_nonneg _) (norm_nonneg' _)]
        _ ≤ (‖c₀‖ + 1) ^ p.toReal * δ ^ p.toReal +
              δ ^ p.toReal * (‖f₀‖ + 1) ^ p.toReal := by
            refine add_le_add
              (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hc_bound hpr.le)
                (Real.rpow_le_rpow (norm_nonneg' _) hf.le hpr.le)
                (Real.rpow_nonneg (norm_nonneg' _) _) (Real.rpow_nonneg hc0_pos.le _))
              (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hc.le hpr.le)
                (Real.rpow_le_rpow (norm_nonneg' _) (by linarith [norm_nonneg' f₀]) hpr.le)
                (Real.rpow_nonneg (norm_nonneg' _) _) (Real.rpow_nonneg hδ.le _))
        _ = δ ^ p.toReal * M := by dsimp [M]; ring
        _ ≤ (ε ^ p.toReal / (2 * M)) * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM.le
            calc
              δ ^ p.toReal ≤ (((ε ^ p.toReal / (2 * M)) ^ (1 / p.toReal))) ^ p.toReal :=
                Real.rpow_le_rpow hδ.le (min_le_right _ _) hpr.le
              _ = ε ^ p.toReal / (2 * M) := by
                rw [← Real.rpow_mul hquot_pos.le, one_div_mul_cancel hpr.ne', Real.rpow_one]
        _ = ε ^ p.toReal / 2 := by field_simp [hM.ne']
        _ < ε ^ p.toReal := half_lt_self (Real.rpow_pos_of_pos hε _)
    have hlhs_nn : 0 ≤ ‖c • f - c₀ • f₀‖ ^ p.toReal :=
      Real.rpow_nonneg (norm_nonneg' _) _
    calc
      ‖c • f - c₀ • f₀‖ = (‖c • f - c₀ • f₀‖ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← Real.rpow_mul (norm_nonneg' _), mul_one_div_cancel hpr.ne', Real.rpow_one]
      _ < (ε ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_lt_rpow hlhs_nn hrpow (by positivity)
      _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hpr.ne', Real.rpow_one]

instance instContinuousConstSMul : ContinuousConstSMul ℂ (WeightedTreeHardy T hT o σ hσ p) where
  continuous_const_smul c := by
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [Metric.continuous_iff]
      intro f ε hε
      refine ⟨ε, hε, fun g hg ↦ ?_⟩
      have hf_sub := (memWeightedTreeHardy_zero_iff T o σ).mp (mem_hardy (-f + g))
      have hcf_sub := (memWeightedTreeHardy_zero_iff T o σ).mp (mem_hardy (-(c • f) + c • g))
      have hsub : hcf_sub.toFinset ⊆ hf_sub.toFinset := by
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        intro hfg
        apply hx
        have hmul : (-(c • f) + c • g) x = c * ((-f + g) x) := by
          simp only [add_apply, neg_apply, smul_apply]
          ring
        rw [hmul, hfg, mul_zero]
      have hle : dist (c • g) (c • f) ≤ dist g f := by
        rw [dist_eq_hardyDist, dist_eq_hardyDist]
        dsimp [hardyDist]
        rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inl rfl)]
        have hfg_eq : ‖-g + f‖ = ‖-f + g‖ := by
          rw [← norm_neg' (-g + f)]; congr 1; abel
        have hcfg_eq : ‖-(c • g) + c • f‖ = ‖-(c • f) + c • g‖ := by
          rw [← norm_neg' (-(c • g) + c • f)]; congr 1; abel
        rw [hfg_eq, hcfg_eq, norm_def, norm_def,
          hardyNorm_zero_of_finite T o σ hcf_sub, hardyNorm_zero_of_finite T o σ hf_sub]
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans_lt hg
    · exact (continuous_smul_of_pos (pos_iff_ne_zero.mpr hp0)).comp
        (continuous_const.prodMk continuous_id)

end SpaceAPI

/-! ### Point-indicator, normalized point-mass, and reciprocal-weight test functions -/

section TestFunctions

variable {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (hT : T.IsTree) (o : V)
  (σ : V → ℝ) (hσ : IsWeight σ) (p : ℝ≥0∞)

/-- Characteristic (indicator) function $\chi_y : V \to \mathbb{C}$ at a vertex $y \in V$, bundled
as an element of $\mathbb{T}_{\sigma,p}$. -/
noncomputable def pointIndicator (y : V) : WeightedTreeHardy T hT o σ hσ p where
  toFun := by classical exact fun x ↦ if x = y then 1 else 0
  mem_hardy' := by
    classical
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [memWeightedTreeHardy_zero_iff]
      refine (Set.finite_singleton y).subset fun x hx ↦ ?_
      rw [Set.mem_singleton_iff]
      dsimp only [Set.mem_ofPred_eq] at hx
      split_ifs at hx with hxy
      · exact hxy
      · exact absurd rfl hx
    rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [memWeightedTreeHardy_top_iff]
      refine ⟨σ y, ?_⟩
      rintro _ ⟨x, rfl⟩
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, hσ.nonneg y]
    · rw [memWeightedTreeHardy_iff_bddAbove T o σ hp0 hp_top]
      have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      refine ⟨σ y, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [levelMean_def]
      by_cases hyn : y ∈ levelSphere T o n
      · have hc_ge : (1 : ℝ) ≤ levelCard T o n := by
          rw [levelCard_def]
          exact_mod_cast Finset.card_pos.mpr ⟨y, hyn⟩
        have hsum : (∑ x ∈ levelSphere T o n,
            σ x ^ p.toReal * ‖(if x = y then (1 : ℂ) else 0)‖ ^ p.toReal) = σ y ^ p.toReal := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro x _ hxy; simp [hxy, Real.zero_rpow hpr.ne']
          · intro hy; exact absurd hyn hy
        have hσ_nn : 0 ≤ σ y ^ p.toReal := Real.rpow_nonneg (hσ.nonneg y) _
        rw [hsum]
        calc
          (1 / (levelCard T o n : ℝ) * σ y ^ p.toReal) ^ (1 / p.toReal)
            ≤ (1 * σ y ^ p.toReal) ^ (1 / p.toReal) := by
              refine Real.rpow_le_rpow (mul_nonneg (by positivity) hσ_nn) ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hc_ge (by positivity)) hσ_nn
          _ = σ y := by
              rw [one_mul, ← Real.rpow_mul (hσ.nonneg y), mul_one_div_cancel hpr.ne', Real.rpow_one]
      · have hsum : (∑ x ∈ levelSphere T o n,
            σ x ^ p.toReal * ‖(if x = y then (1 : ℂ) else 0)‖ ^ p.toReal) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxy : x ≠ y := fun h ↦ hyn (h ▸ hx)
          simp [hxy, Real.zero_rpow hpr.ne']
        rw [hsum, mul_zero, Real.zero_rpow (one_div_ne_zero hpr.ne')]
        exact hσ.nonneg y

@[simp]
theorem pointIndicator_apply_self (y : V) :
    pointIndicator T hT o σ hσ p y y = 1 := by
  classical
  simp [pointIndicator]

theorem pointIndicator_apply_of_ne {y x : V} (hxy : x ≠ y) :
    pointIndicator T hT o σ hσ p y x = 0 := by
  classical
  simp [pointIndicator, hxy]

theorem pointIndicator_apply [DecidableEq V] (y x : V) :
    pointIndicator T hT o σ hσ p y x = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [pointIndicator_apply_of_ne T hT o σ hσ p hxy, hxy]

theorem norm_pointIndicator {p : ℝ≥0∞} (hp : 0 < p) (y : V) :
    ‖pointIndicator T hT o σ hσ p y‖ =
      σ y / (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) := by
  have hy_mem : y ∈ levelSphere T o (T.dist o y) := (mem_levelSphere hT o _).mpr rfl
  have hc_pos : 0 < (levelCard T o (T.dist o y) : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨y, hy_mem⟩
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, div_one]
    refine le_antisymm ?_ ?_
    · rw [norm_top_le_iff (hσ.nonneg y)]
      intro x
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [pointIndicator_apply_of_ne T hT o σ hσ ∞ hxy, hσ.nonneg y]
    · simpa using mul_norm_apply_le_norm_top (pointIndicator T hT o σ hσ ∞ y) y
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hmean_eq : levelMean T o σ p.toReal (T.dist o y) (pointIndicator T hT o σ hσ p y) =
        σ y / (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) := by
      rw [levelMean_def]
      have hsum : (∑ x ∈ levelSphere T o (T.dist o y),
          σ x ^ p.toReal * ‖pointIndicator T hT o σ hσ p y x‖ ^ p.toReal) = σ y ^ p.toReal := by
        rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hxy
          simp [pointIndicator_apply_of_ne T hT o σ hσ p hxy, Real.zero_rpow hpr.ne']
        · intro hy; exact absurd hy_mem hy
      rw [hsum, Real.mul_rpow (by positivity) (Real.rpow_nonneg (hσ.nonneg y) _),
        one_div, Real.inv_rpow hc_pos.le, ← Real.rpow_mul (hσ.nonneg y),
        mul_one_div_cancel hpr.ne', Real.rpow_one, inv_mul_eq_div]
    refine le_antisymm ?_ (hmean_eq ▸ levelMean_le_norm hp.ne' hp_top _ (T.dist o y))
    rw [norm_le_iff_levelMean_le hp.ne' hp_top]
    intro n
    by_cases hny : n = T.dist o y
    · subst hny; exact hmean_eq.le
    · have hyn : y ∉ levelSphere T o n := by
        rw [mem_levelSphere hT o n]
        exact Ne.symm hny
      have hsum0 : levelMean T o σ p.toReal n (pointIndicator T hT o σ hσ p y) = 0 := by
        rw [levelMean_def]
        have hs : (∑ x ∈ levelSphere T o n,
            σ x ^ p.toReal * ‖pointIndicator T hT o σ hσ p y x‖ ^ p.toReal) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxy : x ≠ y := fun h ↦ hyn (h ▸ hx)
          simp [pointIndicator_apply_of_ne T hT o σ hσ p hxy, Real.zero_rpow hpr.ne']
        rw [hs, mul_zero, Real.zero_rpow (one_div_ne_zero hpr.ne')]
      rw [hsum0]
      exact div_nonneg (hσ.nonneg y) (Real.rpow_nonneg hc_pos.le _)

/-- The unit-norm test function $f_y = \frac{c_{|y|}^{1/p}}{\sigma(y)} \chi_y \in
\mathbb{T}_{\sigma,p}$ supported at a single vertex $y \in V$. -/
noncomputable def normalizedPoint (y : V) : WeightedTreeHardy T hT o σ hσ p :=
  (((levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) / σ y : ℝ) : ℂ) •
    pointIndicator T hT o σ hσ p y

@[simp]
theorem normalizedPoint_apply_self (y : V) :
    normalizedPoint T hT o σ hσ p y y =
      (((levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) / σ y : ℝ) : ℂ) := by
  simp [normalizedPoint]

theorem normalizedPoint_apply_of_ne {y x : V} (hxy : x ≠ y) :
    normalizedPoint T hT o σ hσ p y x = 0 := by
  simp [normalizedPoint, pointIndicator_apply_of_ne T hT o σ hσ p hxy]

@[simp]
theorem norm_normalizedPoint {p : ℝ≥0∞} (hp : 0 < p) (y : V) :
    ‖normalizedPoint T hT o σ hσ p y‖ = 1 := by
  have hy_mem : y ∈ levelSphere T o (T.dist o y) := (mem_levelSphere hT o _).mpr rfl
  have hc_pos : 0 < (levelCard T o (T.dist o y) : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨y, hy_mem⟩
  have hcr_pos : 0 < (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos hc_pos _
  rw [normalizedPoint, norm_smul' hp, norm_pointIndicator T hT o σ hσ hp, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hcr_pos.le (hσ.nonneg y))]
  field_simp [hcr_pos.ne', hσ.ne_zero y]

end TestFunctions

end Papers.arxiv_2112_08323
