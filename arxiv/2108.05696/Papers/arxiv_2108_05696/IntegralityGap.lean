module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jafar Jafarov, Sanchit Kalhan, Konstantin
   Makarychev, Yury Makarychev, "Correlation Clustering with Asymmetric Classification Errors",
   arXiv:2108.05696, https://arxiv.org/abs/2108.05696. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05696.Analysis
public import Papers.arxiv_2108_05696.Bipartite
public import Papers.arxiv_2108_05696.Expanders

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrality Gaps for Asymmetric Correlation Clustering (Section 6)

This module formalizes Section 6 (`main.tex:1200-1249`) and the integrality-gap theorems and
remarks from Section 1 (`main.tex:245`, `267-284`) of Jafarov, Kalhan, Makarychev, and Makarychev,
*Correlation Clustering with Asymmetric Classification Errors* (`arXiv:2108.05696`).

## Main definitions

* `disjointCopies`: Construction combining `k` disjoint copies of an instance via negative
  cross-copy edges (`main.tex:1240`), yielding arbitrarily large vertex counts `k · n` with
  identical integrality gap.

## Main results

* `lemma_gap_computation` (Lemma `lemma:gap-computation`, `main.tex:1209-1212`): For any
  `(D, h)`-edge expander (`D ≥ 1`, `h > 0`) on `n` vertices with
  `1 / α ≤ n ≤ c₂ / (α² log²(1 / α))` and `4 (D + 1) ≤ n`, the integrality gap of `expanderCC`
  is `Θ(log(1 / α))` (both lower and upper bounds).
* `lemma_gap_computation_bipartite`: Bipartite counterpart of Lemma `lemma:gap-computation`
  (`main.tex:1244-1248`).
* `theorem_int_gap` (Theorem `thm:intGap`, `main.tex:267-271`): Unconditional `Ω(log(1 / α))`
  (and matching `Θ(log(1 / α))`) LP integrality gap for Correlation Clustering with Asymmetric
  Classification Errors on complete graphs.
* `theorem_int_gap_bipartite` (Theorem `thm:intGapBipartite`, `main.tex:280-284`): Unconditional
  `Ω(log(1 / α))` (and matching `Θ(log(1 / α))`) LP integrality gap on complete bipartite graphs.
* `disjointCopies_optCost`, `disjointCopies_lpOpt`, `disjointCopies_preserves_gap`: Exact
  scaling of `OPT` and `LP*` under `k` disjoint copies (`main.tex:1240`).
* `unbounded_gap_without_pos_upper_bound`: Without the positive-edge upper bound, the LP gap is
  unbounded for every fixed `α ∈ (0, 1]`, even when all negative edges have exact weight `α`
  (`main.tex:245`).
-/

namespace Papers.arxiv_2108_05696

open scoped BigOperators

public section

/-! ### Elementary Helpers -/

/-- For every `t ≥ 1`, `(log t)² ≤ t`. -/
theorem sq_log_le_self {t : ℝ} (ht : 1 ≤ t) : (Real.log t) ^ 2 ≤ t := by
  have ht0 : 0 < t := by linarith
  let u := Real.sqrt t
  have hu0 : 0 < u := Real.sqrt_pos.mpr ht0
  have hlog2 : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h := Real.log_lt_log (by norm_num) h2e
    rwa [Real.log_exp] at h
  have hlogu : Real.log u ≤ u / 2 := by
    have h1 : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log u = Real.log (u / 2) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1; ring
    linarith only [h1, h2, hlog2]
  have hlogt : Real.log t ≤ u := by
    have hsq : u ^ 2 = t := Real.sq_sqrt ht0.le
    rw [← hsq, Real.log_pow]
    push_cast
    linarith only [hlogu]
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  calc (Real.log t) ^ 2 ≤ u ^ 2 := by nlinarith only [hlogt, hlogt_nn]
    _ = t := Real.sq_sqrt ht0.le

private theorem isAsymmetric_scale {V : Type*} {G : CCInstance V} {α w : ℝ}
    (hG : G.IsAsymmetric α 1) (hw : 0 < w) :
    (G.scale w hw.le).IsAsymmetric α w where
  alpha_pos := hG.alpha_pos
  alpha_le_one := hG.alpha_le_one
  scale_pos := hw
  pos_weight_ge {u v} huv hpos := by
    simp only [CCInstance.scale_weight]
    have h := hG.pos_weight_ge huv (by simpa using hpos)
    have hm := mul_le_mul_of_nonneg_left h hw.le
    linarith only [hm]
  pos_weight_le {u v} huv hpos := by
    simp only [CCInstance.scale_weight]
    have h := hG.pos_weight_le huv (by simpa using hpos)
    have hm := mul_le_mul_of_nonneg_left h hw.le
    linarith only [hm]
  neg_weight_ge {u v} huv hneg := by
    simp only [CCInstance.scale_weight]
    have h := hG.neg_weight_ge huv (by simpa using hneg)
    have hm := mul_le_mul_of_nonneg_left h hw.le
    linarith only [hm]

private theorem isAsymmetricBipartite_scale {L R : Type*} {G : CCInstance (L ⊕ R)} {α w : ℝ}
    (hG : G.IsAsymmetricBipartite α 1) (hw : 0 < w) :
    (G.scale w hw.le).IsAsymmetricBipartite α w where
  alpha_pos := hG.alpha_pos
  alpha_le_one := hG.alpha_le_one
  scale_pos := hw
  same_left_zero u v := by simp [hG.same_left_zero u v]
  same_right_zero u v := by simp [hG.same_right_zero u v]
  cross_pos_ge u v hpos := by
    simp only [CCInstance.scale_weight]
    have h := hG.cross_pos_ge u v (by simpa using hpos)
    have hm := mul_le_mul_of_nonneg_left h hw.le
    linarith only [hm]
  cross_pos_le u v hpos := by
    simp only [CCInstance.scale_weight]
    have h := hG.cross_pos_le u v (by simpa using hpos)
    have hm := mul_le_mul_of_nonneg_left h hw.le
    linarith only [hm]
  cross_neg_ge u v hneg := by
    simp only [CCInstance.scale_weight]
    have h := hG.cross_neg_ge u v (by simpa using hneg)
    have hm := mul_le_mul_of_nonneg_left h hw.le
    linarith only [hm]

/-! ### Lemma `lemma:gap-computation` (General and Bipartite) -/

/-- **Lemma `lemma:gap-computation`** (`main.tex:1209-1212`): For any `(D, h)`-edge expander `G`
(`D ≥ 1`, `h > 0`) on `n = |V|` vertices satisfying `4 (D + 1) ≤ n` and
`1 / α ≤ n ≤ c₂ / (α² log²(1 / α))` (with `0 < α < 1`, `c₂ > 0`), the Correlation Clustering
instance `expanderCC G α` has strictly positive LP optimum and integrality gap `Θ(log(1 / α))`:
both `C_lo · log(1 / α) ≤ OPT / LP*` and `OPT / LP* ≤ 3 + 2 log(1 / α)`. -/
theorem lemma_gap_computation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} {h α c₂ : ℝ}
    (hD1 : 1 ≤ D) (hh : 0 < h) (hexp : IsEdgeExpander G D h)
    (hα0 : 0 < α) (hα1 : α < 1) (hc₂ : 0 < c₂)
    (hnD : 4 * ((D : ℝ) + 1) ≤ (Fintype.card V : ℝ))
    (hn_inv : 1 / α ≤ (Fintype.card V : ℝ))
    (hn_hi : (Fintype.card V : ℝ) ≤ c₂ / (α ^ 2 * (Real.log (1 / α)) ^ 2)) :
    let Gcc := expanderCC G α hα0.le
    let Clo := min (h / 10) (1 / 4) / ((D : ℝ) * Real.log ((D : ℝ) + 1) + Real.sqrt c₂ / 2)
    0 < Clo ∧ 0 < Gcc.lpOpt ∧
      Clo * Real.log (1 / α) ≤ Gcc.optCost / Gcc.lpOpt ∧
      Gcc.optCost / Gcc.lpOpt ≤ 3 + 2 * Real.log (1 / α) := by
  intro Gcc Clo
  let n : ℝ := (Fintype.card V : ℝ)
  have hD1_r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hn8 : (8 : ℝ) ≤ n := by dsimp only [n]; linarith only [hnD, hD1_r]
  have hn2 : 2 ≤ Fintype.card V := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by dsimp only [n] at hn8; linarith only [hn8]
    exact_mod_cast this
  have hn_pos : 0 < n := by linarith only [hn8]
  have h1α_gt1 : 1 < 1 / α := by
    rw [one_lt_div hα0]; exact hα1
  have hlogα_pos : 0 < Real.log (1 / α) := Real.log_pos h1α_gt1
  have hlogD_pos : 0 < Real.log ((D : ℝ) + 1) := Real.log_pos (by linarith only [hD1_r])
  have hdenom_pos : 0 < (D : ℝ) * Real.log ((D : ℝ) + 1) + Real.sqrt c₂ / 2 := by positivity
  have hnum_pos : 0 < min (h / 10) (1 / 4) := lt_min (by positivity) (by norm_num)
  have hClo_pos : 0 < Clo := div_pos hnum_pos hdenom_pos
  -- Lower bound on `OPT`: `min (h / 10) (1 / 4) * n ≤ Gcc.optCost`
  have hαn : 1 ≤ α * n := by
    have h := mul_le_mul_of_nonneg_left hn_inv hα0.le
    have hc : α * (1 / α) = 1 := by field_simp
    dsimp only [n]; linarith only [h, hc]
  have hopt_ge : min (h / 10) (1 / 4) * n ≤ Gcc.optCost := by
    obtain ⟨C₀, hC₀, _⟩ := Gcc.exists_optimal_clustering
    rw [← hC₀]
    have hbound := clusteringCost_expanderCC_ge G hexp hh.le hα0.le hnD C₀
    have hq : (1 / 4 : ℝ) * n ≤ (1 / 4 : ℝ) * α * n ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hαn hn_pos.le
      nlinarith only [hm]
    have hmin : min (h / 10) (1 / 4) * n ≤
        min (h / 10 * n) (1 / 4 * α * n ^ 2) := by
      apply le_min
      · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le).trans hq
    exact hmin.trans hbound
  have hopt_pos : 0 < Gcc.optCost := lt_of_lt_of_le (mul_pos hnum_pos hn_pos) hopt_ge
  -- Upper bound on `OPT / LP*` via `theorem_main_opt` (which also forces `0 < Gcc.lpOpt`)
  obtain ⟨_, _, _, _, hopt_le⟩ := theorem_main_opt Gcc (isAsymmetric_expanderCC G hα0 hα1.le)
  have hA_pos : 0 < 3 + 2 * Real.log (1 / α) := by linarith only [hlogα_pos]
  have hlp_pos : 0 < Gcc.lpOpt := by
    by_contra hle
    push Not at hle
    have hle0 : (3 + 2 * Real.log (1 / α)) * Gcc.lpOpt ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA_pos.le hle
    linarith only [hopt_pos, hopt_le, hle0]
  have hupper : Gcc.optCost / Gcc.lpOpt ≤ 3 + 2 * Real.log (1 / α) :=
    (div_le_iff₀ hlp_pos).mpr (by linarith only [hopt_le])
  -- Upper bound on `LP*` via `distLP`
  let ε : ℝ := 2 * Real.log ((D : ℝ) + 1) / Real.log n
  have hlogn_ge : Real.log (1 / α) ≤ Real.log n :=
    Real.log_le_log (one_div_pos.mpr hα0) hn_inv
  have hlogn_pos : 0 < Real.log n := lt_of_lt_of_le hlogα_pos hlogn_ge
  have hε_pos : 0 < ε := by positivity
  have hlp_le : Gcc.lpOpt ≤
      ((D : ℝ) * Real.log ((D : ℝ) + 1) + Real.sqrt c₂ / 2) * n / Real.log (1 / α) := by
    have h1 : Gcc.lpOpt ≤ Gcc.lpCost (distLP G ε) :=
      Gcc.lpOpt_le_lpCost (isFeasibleLP_distLP G hε_pos.le)
    have h2 := lpCost_expanderCC_distLP_le G hD1 hexp.degree_le hα0.le hn2
    have ht1 : (D : ℝ) * Real.log ((D : ℝ) + 1) * n / Real.log n ≤
        (D : ℝ) * Real.log ((D : ℝ) + 1) * n / Real.log (1 / α) :=
      div_le_div_of_nonneg_left (by positivity) hlogα_pos hlogn_ge
    have hsqrt_le : Real.sqrt n ≤ Real.sqrt c₂ / (α * Real.log (1 / α)) := by
      calc Real.sqrt n
          ≤ Real.sqrt (c₂ / (α ^ 2 * (Real.log (1 / α)) ^ 2)) := Real.sqrt_le_sqrt hn_hi
        _ = Real.sqrt c₂ / Real.sqrt ((α * Real.log (1 / α)) ^ 2) := by
            rw [Real.sqrt_div hc₂.le]; congr 2; ring
        _ = Real.sqrt c₂ / (α * Real.log (1 / α)) := by
            rw [Real.sqrt_sq (mul_nonneg hα0.le hlogα_pos.le)]
    have ht2 : (1 / 2) * α * n * Real.sqrt n ≤
        (Real.sqrt c₂ / 2) * n / Real.log (1 / α) := by
      have hm := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ (1 / 2) * α * n)
      have hEq : (1 / 2) * α * n * (Real.sqrt c₂ / (α * Real.log (1 / α))) =
          (Real.sqrt c₂ / 2) * n / Real.log (1 / α) := by field_simp
      linarith only [hm, hEq]
    have hcombine : (D : ℝ) * Real.log ((D : ℝ) + 1) * n / Real.log (1 / α) +
        (Real.sqrt c₂ / 2) * n / Real.log (1 / α) =
        ((D : ℝ) * Real.log ((D : ℝ) + 1) + Real.sqrt c₂ / 2) * n / Real.log (1 / α) := by
      ring
    exact h1.trans (h2.trans (by linarith only [ht1, ht2, hcombine]))
  -- Combine `OPT ≥ min(h/10, 1/4) * n` and `LP* ≤ denom * n / log(1/α)`
  have hlower : Clo * Real.log (1 / α) ≤ Gcc.optCost / Gcc.lpOpt := by
    rw [le_div_iff₀ hlp_pos]
    have hm := mul_le_mul_of_nonneg_left hlp_le (mul_nonneg hClo_pos.le hlogα_pos.le)
    have hEq : Clo * Real.log (1 / α) *
        (((D : ℝ) * Real.log ((D : ℝ) + 1) + Real.sqrt c₂ / 2) * n / Real.log (1 / α)) =
        min (h / 10) (1 / 4) * n := by
      simp only [Clo]
      field_simp
    linarith only [hm, hEq, hopt_ge]
  exact ⟨hClo_pos, hlp_pos, hlower, hupper⟩

/-- Bipartite counterpart of Lemma `lemma:gap-computation` (`main.tex:1244-1248`):
for any bipartite `(D, h)`-edge expander `G` on `V ⊕ V` (`D ≥ 1`, `h > 0`) with `4 D ≤ |V|`
and `1 / α ≤ 2 |V| ≤ c₂ / (α² log²(1 / α))`, the integrality gap of `bipartiteExpanderCC G α` is
`Θ(log(1 / α))` (bounded below by `Clo · log(1 / α)` and above by `5 + 2 log(1 / α)`). -/
theorem lemma_gap_computation_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph (V ⊕ V)) [DecidableRel G.Adj]
    (hbip : ∀ u v, G.Adj u v → u.isLeft ≠ v.isLeft)
    {D : ℕ} {h α c₂ : ℝ} (hD1 : 1 ≤ D) (hh : 0 < h) (hexp : IsEdgeExpander G D h)
    (hα0 : 0 < α) (hα1 : α < 1) (hc₂ : 0 < c₂)
    (hmD : 4 * (D : ℝ) ≤ (Fintype.card V : ℝ))
    (hn_inv : 1 / α ≤ (Fintype.card (V ⊕ V) : ℝ))
    (hn_hi : (Fintype.card (V ⊕ V) : ℝ) ≤ c₂ / (α ^ 2 * (Real.log (1 / α)) ^ 2)) :
    let Gcc := bipartiteExpanderCC G α hα0.le
    let Clo := min (h / 10) (1 / 10) / ((D : ℝ) * Real.log ((D : ℝ) + 1) + Real.sqrt c₂ / 2)
    0 < Clo ∧ 0 < Gcc.lpOpt ∧
      Clo * Real.log (1 / α) ≤ Gcc.optCost / Gcc.lpOpt ∧
      Gcc.optCost / Gcc.lpOpt ≤ 5 + 2 * Real.log (1 / α) := by
  intro Gcc Clo
  let n : ℝ := (Fintype.card (V ⊕ V) : ℝ)
  have hD1_r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hn_eq : n = 2 * (Fintype.card V : ℝ) := by
    simp only [n, Fintype.card_sum]; push_cast; ring
  have hn8 : (8 : ℝ) ≤ n := by linarith only [hn_eq, hmD, hD1_r]
  have hn2 : 2 ≤ Fintype.card (V ⊕ V) := by
    have : (2 : ℝ) ≤ (Fintype.card (V ⊕ V) : ℝ) := by dsimp only [n] at hn8; linarith only [hn8]
    exact_mod_cast this
  have hn_pos : 0 < n := by linarith only [hn8]
  have h1α_gt1 : 1 < 1 / α := by rw [one_lt_div hα0]; exact hα1
  have hlogα_pos : 0 < Real.log (1 / α) := Real.log_pos h1α_gt1
  have hlogD_pos : 0 < Real.log ((D : ℝ) + 1) := Real.log_pos (by linarith only [hD1_r])
  have hdenom_pos : 0 < (D : ℝ) * Real.log ((D : ℝ) + 1) + Real.sqrt c₂ / 2 := by positivity
  have hnum_pos : 0 < min (h / 10) (1 / 10) := lt_min (by positivity) (by norm_num)
  have hClo_pos : 0 < Clo := div_pos hnum_pos hdenom_pos
  have hαn : 1 ≤ α * n := by
    have h := mul_le_mul_of_nonneg_left hn_inv hα0.le
    have hc : α * (1 / α) = 1 := by field_simp
    dsimp only [n]; linarith only [h, hc]
  have hopt_ge : min (h / 10) (1 / 10) * n ≤ Gcc.optCost := by
    obtain ⟨C₀, hC₀, _⟩ := Gcc.exists_optimal_clustering
    rw [← hC₀]
    have hbound := clusteringCost_bipartiteExpanderCC_ge G hbip hexp hh.le hα0.le hmD C₀
    have hq : (1 / 10 : ℝ) * n ≤ (1 / 10 : ℝ) * α * n ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hαn hn_pos.le
      nlinarith only [hm]
    have hmin : min (h / 10) (1 / 10) * n ≤
        min (h / 10 * n) (1 / 10 * α * n ^ 2) := by
      apply le_min
      · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le).trans hq
    exact hmin.trans hbound
  have hopt_pos : 0 < Gcc.optCost := lt_of_lt_of_le (mul_pos hnum_pos hn_pos) hopt_ge
  obtain ⟨_, _, _, _, hopt_le⟩ := theorem_main_bipartite_opt Gcc
    (isAsymmetricBipartite_bipartiteExpanderCC G hα0 hα1.le)
  have hA_pos : 0 < 5 + 2 * Real.log (1 / α) := by linarith only [hlogα_pos]
  have hlp_pos : 0 < Gcc.lpOpt := by
    by_contra hle
    push Not at hle
    have hle0 : (5 + 2 * Real.log (1 / α)) * Gcc.lpOpt ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA_pos.le hle
    linarith only [hopt_pos, hopt_le, hle0]
  have hupper : Gcc.optCost / Gcc.lpOpt ≤ 5 + 2 * Real.log (1 / α) :=
    (div_le_iff₀ hlp_pos).mpr (by linarith only [hopt_le])
  let ε : ℝ := 2 * Real.log ((D : ℝ) + 1) / Real.log n
  have hlogn_ge : Real.log (1 / α) ≤ Real.log n :=
    Real.log_le_log (one_div_pos.mpr hα0) hn_inv
  have hlogn_pos : 0 < Real.log n := lt_of_lt_of_le hlogα_pos hlogn_ge
  have hε_pos : 0 < ε := by positivity
  have hlp_le : Gcc.lpOpt ≤
      ((D : ℝ) * Real.log ((D : ℝ) + 1) + Real.sqrt c₂ / 2) * n / Real.log (1 / α) := by
    have hfeas := isFeasibleLP_distLP G hε_pos.le
    have h1 : Gcc.lpOpt ≤ Gcc.lpCost (distLP G ε) := Gcc.lpOpt_le_lpCost hfeas
    have h1b : Gcc.lpCost (distLP G ε) ≤ (expanderCC G α hα0.le).lpCost (distLP G ε) :=
      lpCost_bipartiteExpanderCC_le G hbip hα0.le hfeas
    have h2 := lpCost_expanderCC_distLP_le G hD1 hexp.degree_le hα0.le hn2
    have ht1 : (D : ℝ) * Real.log ((D : ℝ) + 1) * n / Real.log n ≤
        (D : ℝ) * Real.log ((D : ℝ) + 1) * n / Real.log (1 / α) :=
      div_le_div_of_nonneg_left (by positivity) hlogα_pos hlogn_ge
    have hsqrt_le : Real.sqrt n ≤ Real.sqrt c₂ / (α * Real.log (1 / α)) := by
      calc Real.sqrt n
          ≤ Real.sqrt (c₂ / (α ^ 2 * (Real.log (1 / α)) ^ 2)) := Real.sqrt_le_sqrt hn_hi
        _ = Real.sqrt c₂ / Real.sqrt ((α * Real.log (1 / α)) ^ 2) := by
            rw [Real.sqrt_div hc₂.le]; congr 2; ring
        _ = Real.sqrt c₂ / (α * Real.log (1 / α)) := by
            rw [Real.sqrt_sq (mul_nonneg hα0.le hlogα_pos.le)]
    have ht2 : (1 / 2) * α * n * Real.sqrt n ≤
        (Real.sqrt c₂ / 2) * n / Real.log (1 / α) := by
      have hm := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ (1 / 2) * α * n)
      have hEq : (1 / 2) * α * n * (Real.sqrt c₂ / (α * Real.log (1 / α))) =
          (Real.sqrt c₂ / 2) * n / Real.log (1 / α) := by field_simp
      linarith only [hm, hEq]
    have hcombine : (D : ℝ) * Real.log ((D : ℝ) + 1) * n / Real.log (1 / α) +
        (Real.sqrt c₂ / 2) * n / Real.log (1 / α) =
        ((D : ℝ) * Real.log ((D : ℝ) + 1) + Real.sqrt c₂ / 2) * n / Real.log (1 / α) := by
      ring
    exact h1.trans (h1b.trans (h2.trans (by linarith only [ht1, ht2, hcombine])))
  have hlower : Clo * Real.log (1 / α) ≤ Gcc.optCost / Gcc.lpOpt := by
    rw [le_div_iff₀ hlp_pos]
    have hm := mul_le_mul_of_nonneg_left hlp_le (mul_nonneg hClo_pos.le hlogα_pos.le)
    have hEq : Clo * Real.log (1 / α) *
        (((D : ℝ) * Real.log ((D : ℝ) + 1) + Real.sqrt c₂ / 2) * n / Real.log (1 / α)) =
        min (h / 10) (1 / 10) * n := by
      simp only [Clo]
      field_simp
    linarith only [hm, hEq, hopt_ge]
  exact ⟨hClo_pos, hlp_pos, hlower, hupper⟩

/-! ### Main Integrality Gap Theorems (`thm:intGap`, `thm:intGapBipartite`) -/

/-- **Theorem `thm:intGap`** (`main.tex:267-271`, Section 6 `main.tex:1203-1241`):
The natural LP relaxation for Correlation Clustering with Asymmetric Classification Errors has an
integrality gap of `Ω(log(1 / α))` (matching `Θ(log(1 / α))` up to constants) across all
sufficiently small `α ∈ (0, α₀]` and all scaling parameters `w > 0`. -/
theorem theorem_int_gap :
    ∃ C : ℝ, 0 < C ∧ ∃ α₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ α ∈ Set.Ioc 0 α₀, ∀ w : ℝ, 0 < w →
        ∃ (n : ℕ) (G : CCInstance (Fin n)),
          G.IsAsymmetric α w ∧
          0 < G.lpOpt ∧
          C * Real.log (1 / α) ≤ G.optCost / G.lpOpt ∧
          G.optCost / G.lpOpt ≤ 3 + 2 * Real.log (1 / α) := by
  let C : ℝ :=
    min ((1 / 10 : ℝ) / 10) (1 / 4) / ((60 : ℝ) * Real.log ((60 : ℝ) + 1) + Real.sqrt 2 / 2)
  have hlog61 : 0 < Real.log ((60 : ℝ) + 1) := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by
    dsimp only [C]
    apply div_pos
    · exact lt_min (by norm_num) (by norm_num)
    · positivity
  refine ⟨C, hC_pos, 1 / 500, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro α ⟨hα0, hα500⟩ w hw
  have hα1 : α < 1 := lt_of_le_of_lt hα500 (by norm_num)
  have h1α_ge : (500 : ℝ) ≤ 1 / α := by
    rw [le_div_iff₀ hα0]
    linarith only [hα500]
  have hlogα_pos : 0 < Real.log (1 / α) := Real.log_pos (by linarith only [h1α_ge])
  let target : ℝ := 1 / (α ^ 2 * (Real.log (1 / α)) ^ 2)
  have htarget_ge : 1 / α ≤ target := by
    have hsq := sq_log_le_self (by linarith only [h1α_ge] : 1 ≤ 1 / α)
    have hden : α ^ 2 * (Real.log (1 / α)) ^ 2 ≤ α := by
      have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg α)
      have hEq : α ^ 2 * (1 / α) = α := by field_simp
      linarith only [hm, hEq]
    dsimp only [target]
    exact one_div_le_one_div_of_le (by positivity) hden
  have htarget_500 : (500 : ℝ) ≤ target := h1α_ge.trans htarget_ge
  let n : ℕ := Nat.ceil target
  have hn_ge_target : target ≤ (n : ℝ) := Nat.le_ceil target
  have hn_lt : (n : ℝ) < target + 1 := Nat.ceil_lt_add_one (by linarith only [htarget_500])
  have hn_inv : 1 / α ≤ (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]; exact htarget_ge.trans hn_ge_target
  have hnD : 4 * ((60 : ℝ) + 1) ≤ (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]; linarith only [htarget_500, hn_ge_target]
  have hn_hi : (Fintype.card (Fin n) : ℝ) ≤ 2 / (α ^ 2 * (Real.log (1 / α)) ^ 2) := by
    rw [Fintype.card_fin]
    have : 2 / (α ^ 2 * (Real.log (1 / α)) ^ 2) = 2 * target := by simp only [target]; ring
    linarith only [hn_lt, htarget_500, this]
  obtain ⟨G, instDec, hexp⟩ := exists_simple_expander (Fin n)
  let _ := instDec
  have hgap := lemma_gap_computation G (by norm_num : 1 ≤ 60) (by norm_num : (0 : ℝ) < 1 / 10)
    hexp hα0 hα1 (by norm_num : (0 : ℝ) < 2) hnD hn_inv hn_hi
  let Gbase := expanderCC G α hα0.le
  let Gw := Gbase.scale w hw.le
  refine ⟨n, Gw, isAsymmetric_scale (isAsymmetric_expanderCC G hα0 hα1.le) hw, ?_, ?_, ?_⟩
  · rw [CCInstance.lpOpt_scale]; exact mul_pos hw hgap.2.1
  · rw [CCInstance.optCost_scale, CCInstance.lpOpt_scale, mul_div_mul_left _ _ hw.ne']
    exact hgap.2.2.1
  · rw [CCInstance.optCost_scale, CCInstance.lpOpt_scale, mul_div_mul_left _ _ hw.ne']
    exact hgap.2.2.2

/-- **Theorem `thm:intGapBipartite`** (`main.tex:280-284`, Section 6 `main.tex:1242-1249`):
The natural LP relaxation for Correlation Clustering with Asymmetric Classification Errors on
complete bipartite graphs has an integrality gap of `Ω(log(1 / α))` (matching `Θ(log(1 / α))`
up to constants) across all sufficiently small `α ∈ (0, α₀]` and all scaling parameters `w > 0`. -/
theorem theorem_int_gap_bipartite :
    ∃ C : ℝ, 0 < C ∧ ∃ α₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ α ∈ Set.Ioc 0 α₀, ∀ w : ℝ, 0 < w →
        ∃ (m : ℕ) (G : CCInstance (Fin m ⊕ Fin m)),
          G.IsAsymmetricBipartite α w ∧
          0 < G.lpOpt ∧
          C * Real.log (1 / α) ≤ G.optCost / G.lpOpt ∧
          G.optCost / G.lpOpt ≤ 5 + 2 * Real.log (1 / α) := by
  let C : ℝ :=
    min ((1 / 41 : ℝ) / 10) (1 / 10) / ((61 : ℝ) * Real.log ((61 : ℝ) + 1) + Real.sqrt 2 / 2)
  have hlog62 : 0 < Real.log ((61 : ℝ) + 1) := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by
    dsimp only [C]
    apply div_pos
    · exact lt_min (by norm_num) (by norm_num)
    · positivity
  refine ⟨C, hC_pos, 1 / 1000, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro α ⟨hα0, hα1000⟩ w hw
  have hα1 : α < 1 := lt_of_le_of_lt hα1000 (by norm_num)
  have h1α_ge : (1000 : ℝ) ≤ 1 / α := by
    rw [le_div_iff₀ hα0]
    linarith only [hα1000]
  have hlogα_pos : 0 < Real.log (1 / α) := Real.log_pos (by linarith only [h1α_ge])
  let target : ℝ := 1 / (2 * α ^ 2 * (Real.log (1 / α)) ^ 2)
  have htarget_ge : 1 / (2 * α) ≤ target := by
    have hsq := sq_log_le_self (by linarith only [h1α_ge] : 1 ≤ 1 / α)
    have hden : 2 * α ^ 2 * (Real.log (1 / α)) ^ 2 ≤ 2 * α := by
      have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * α ^ 2)
      have hEq : 2 * α ^ 2 * (1 / α) = 2 * α := by field_simp
      linarith only [hm, hEq]
    dsimp only [target]
    exact one_div_le_one_div_of_le (by positivity) hden
  have htarget_500 : (500 : ℝ) ≤ target := by
    have h500 : (500 : ℝ) ≤ 1 / (2 * α) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hα1000]
    exact h500.trans htarget_ge
  let m : ℕ := Nat.ceil target
  have hm_ge_target : target ≤ (m : ℝ) := Nat.le_ceil target
  have hm_lt : (m : ℝ) < target + 1 := Nat.ceil_lt_add_one (by linarith only [htarget_500])
  have hcard_sum : (Fintype.card (Fin m ⊕ Fin m) : ℝ) = 2 * (m : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  have hmD : 4 * (61 : ℝ) ≤ (Fintype.card (Fin m) : ℝ) := by
    rw [Fintype.card_fin]; linarith only [htarget_500, hm_ge_target]
  have hn_inv : 1 / α ≤ (Fintype.card (Fin m ⊕ Fin m) : ℝ) := by
    rw [hcard_sum]
    have h2 : 1 / α = 2 * (1 / (2 * α)) := by field_simp
    linarith only [htarget_ge, hm_ge_target, h2]
  have hn_hi : (Fintype.card (Fin m ⊕ Fin m) : ℝ) ≤ 2 / (α ^ 2 * (Real.log (1 / α)) ^ 2) := by
    rw [hcard_sum]
    have h4 : 2 / (α ^ 2 * (Real.log (1 / α)) ^ 2) = 4 * target := by simp only [target]; ring
    linarith only [hm_lt, htarget_500, h4]
  obtain ⟨G, instDec, hbip, hexp⟩ := exists_bipartite_expander (Fin m)
  let _ := instDec
  have hgap := lemma_gap_computation_bipartite G hbip (by norm_num : 1 ≤ 61)
    (by norm_num : (0 : ℝ) < 1 / 41) hexp hα0 hα1 (by norm_num : (0 : ℝ) < 2) hmD hn_inv hn_hi
  let Gbase := bipartiteExpanderCC G α hα0.le
  let Gw := Gbase.scale w hw.le
  refine ⟨m, Gw, isAsymmetricBipartite_scale
    (isAsymmetricBipartite_bipartiteExpanderCC G hα0 hα1.le) hw, ?_, ?_, ?_⟩
  · rw [CCInstance.lpOpt_scale]; exact mul_pos hw hgap.2.1
  · rw [CCInstance.optCost_scale, CCInstance.lpOpt_scale, mul_div_mul_left _ _ hw.ne']
    exact hgap.2.2.1
  · rw [CCInstance.optCost_scale, CCInstance.lpOpt_scale, mul_div_mul_left _ _ hw.ne']
    exact hgap.2.2.2

/-! ### Disjoint Copies (`main.tex:1240`) and Unbounded Positive-Weight Gap (`main.tex:245`) -/

/-- Taking `k` disjoint copies of an instance `G` joined across distinct copies by negative edges
of weight `wNeg ≥ 0` (`main.tex:1240`). -/
def disjointCopies {V : Type*} (G : CCInstance V) (k : ℕ) (wNeg : ℝ) (hwNeg : 0 ≤ wNeg) :
    CCInstance (Fin k × V) where
  sign p q := if p.1 = q.1 then G.sign p.2 q.2 else false
  sign_symm p q := by
    by_cases h : p.1 = q.1
    · simp [h, G.sign_symm]
    · have h' : q.1 ≠ p.1 := Ne.symm h
      simp [h, h']
  weight p q := if p.1 = q.1 then G.weight p.2 q.2 else wNeg
  weight_symm p q := by
    by_cases h : p.1 = q.1
    · simp [h, G.weight_symm]
    · have h' : q.1 ≠ p.1 := Ne.symm h
      simp [h, h']
  weight_nonneg p q := by
    split_ifs
    · exact G.weight_nonneg _ _
    · exact hwNeg

theorem isAsymmetric_disjointCopies {V : Type*} {G : CCInstance V} {α w : ℝ}
    (hG : G.IsAsymmetric α w) (k : ℕ) :
    (disjointCopies G k (α * w) (mul_nonneg hG.alpha_pos.le hG.scale_pos.le)).IsAsymmetric α w where
  alpha_pos := hG.alpha_pos
  alpha_le_one := hG.alpha_le_one
  scale_pos := hG.scale_pos
  pos_weight_ge {p q} hpq hpos := by
    by_cases h : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h h2)
      simp only [disjointCopies, h, ↓reduceIte] at hpos ⊢
      exact hG.pos_weight_ge h2 hpos
    · simp [disjointCopies, h] at hpos
  pos_weight_le {p q} hpq hpos := by
    by_cases h : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h h2)
      simp only [disjointCopies, h, ↓reduceIte] at hpos ⊢
      exact hG.pos_weight_le h2 hpos
    · simp [disjointCopies, h] at hpos
  neg_weight_ge {p q} hpq hneg := by
    by_cases h : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h h2)
      simp only [disjointCopies, h, ↓reduceIte] at hneg ⊢
      exact hG.neg_weight_ge h2 hneg
    · simp [disjointCopies, h]

/-- Exact scaling of `OPT` under `k` disjoint copies (`main.tex:1240`):
`OPT(disjointCopies G k wNeg) = k · OPT(G)`. -/
theorem disjointCopies_optCost {V : Type*} [Fintype V]
    (G : CCInstance V) (k : ℕ) (wNeg : ℝ) (hwNeg : 0 ≤ wNeg) :
    (disjointCopies G k wNeg hwNeg).optCost = (k : ℝ) * G.optCost := by
  classical
  let Gk := disjointCopies G k wNeg hwNeg
  apply le_antisymm
  · obtain ⟨C₀, hC₀, _⟩ := G.exists_optimal_clustering
    let Ck : Setoid (Fin k × V) :=
      { r p q := p.1 = q.1 ∧ C₀.r p.2 q.2
        iseqv :=
          { refl p := ⟨rfl, C₀.refl p.2⟩
            symm h := ⟨h.1.symm, C₀.symm h.2⟩
            trans h1 h2 := ⟨h1.1.trans h2.1, C₀.trans h1.2 h2.2⟩ } }
    have hCk_iff : ∀ p q, Ck.r p q ↔ p.1 = q.1 ∧ C₀.r p.2 q.2 := fun _ _ ↦ Iff.rfl
    have hcost : Gk.clusteringCost Ck = (k : ℝ) * G.clusteringCost C₀ := by
      rw [← CCInstance.clusteringCostOn_univ, ← CCInstance.clusteringCostOn_univ,
        CCInstance.clusteringCostOn_eq, CCInstance.clusteringCostOn_eq]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin k,
          (∑ u : V, ∑ q : Fin k × V,
            if (i, u) ≠ q then
              if Gk.sign (i, u) q then (if ¬ Ck.r (i, u) q then Gk.weight (i, u) q else 0)
              else (if Ck.r (i, u) q then Gk.weight (i, u) q else 0)
            else 0) =
          ∑ u : V, ∑ v : V,
            if u ≠ v then
              if G.sign u v then (if ¬ C₀.r u v then G.weight u v else 0)
              else (if C₀.r u v then G.weight u v else 0)
            else 0 := by
        intro i
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases huv : u = v
          · subst huv; simp
          · have hne : (i, u) ≠ (i, v) := fun h ↦ huv (congrArg Prod.snd h)
            have hr : Ck.r (i, u) (i, v) ↔ C₀.r u v := by simp [hCk_iff]
            simp [Gk, disjointCopies, huv, hne, hr]
        · intro j _ hji
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hij : i ≠ j := hji.symm
          have hne : (i, u) ≠ (j, v) := fun h ↦ hij (congrArg Prod.fst h)
          have hnr : ¬ Ck.r (i, u) (j, v) := fun h ↦ hij ((hCk_iff _ _).mp h).1
          simp [Gk, disjointCopies, hij, hne, hnr]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hinner]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    calc Gk.optCost ≤ Gk.clusteringCost Ck := Gk.optCost_le_clusteringCost Ck
      _ = (k : ℝ) * G.clusteringCost C₀ := hcost
      _ = (k : ℝ) * G.optCost := by rw [hC₀]
  · obtain ⟨Ck, hCk, _⟩ := Gk.exists_optimal_clustering
    rw [← hCk, ← CCInstance.clusteringCostOn_univ, CCInstance.clusteringCostOn_eq]
    have hge : ∑ i : Fin k, G.optCost ≤
        (1 / 2 : ℝ) * ∑ p : Fin k × V, ∑ q : Fin k × V,
          if p ≠ q then
            if Gk.sign p q then (if ¬ Ck.r p q then Gk.weight p q else 0)
            else (if Ck.r p q then Gk.weight p q else 0)
          else 0 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      let Ci : Setoid V :=
        { r u v := Ck.r (i, u) (i, v)
          iseqv :=
            { refl u := Ck.refl _
              symm h := Ck.symm h
              trans h1 h2 := Ck.trans h1 h2 } }
      have hCi_iff : ∀ u v, Ci.r u v ↔ Ck.r (i, u) (i, v) := fun _ _ ↦ Iff.rfl
      calc G.optCost ≤ G.clusteringCost Ci := G.optCost_le_clusteringCost Ci
        _ = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
              if u ≠ v then
                if G.sign u v then (if ¬ Ci.r u v then G.weight u v else 0)
                else (if Ci.r u v then G.weight u v else 0)
              else 0 := by rw [← CCInstance.clusteringCostOn_univ, CCInstance.clusteringCostOn_eq]
        _ ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ q : Fin k × V,
              if (i, u) ≠ q then
                if Gk.sign (i, u) q then (if ¬ Ck.r (i, u) q then Gk.weight (i, u) q else 0)
                else (if Ck.r (i, u) q then Gk.weight (i, u) q else 0)
              else 0 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [Fintype.sum_prod_type]
            have hsingle : (∑ v : V,
                if (i, u) ≠ (i, v) then
                  if Gk.sign (i, u) (i, v) then
                    (if ¬ Ck.r (i, u) (i, v) then Gk.weight (i, u) (i, v) else 0)
                  else (if Ck.r (i, u) (i, v) then Gk.weight (i, u) (i, v) else 0)
                else 0) ≤
                ∑ j : Fin k, ∑ v : V,
                  if (i, u) ≠ (j, v) then
                    if Gk.sign (i, u) (j, v) then
                      (if ¬ Ck.r (i, u) (j, v) then Gk.weight (i, u) (j, v) else 0)
                    else (if Ck.r (i, u) (j, v) then Gk.weight (i, u) (j, v) else 0)
                  else 0 :=
              Finset.single_le_sum (f := fun j ↦ ∑ v : V,
                if (i, u) ≠ (j, v) then
                  if Gk.sign (i, u) (j, v) then
                    (if ¬ Ck.r (i, u) (j, v) then Gk.weight (i, u) (j, v) else 0)
                  else (if Ck.r (i, u) (j, v) then Gk.weight (i, u) (j, v) else 0)
                else 0)
                (fun j _ ↦ Finset.sum_nonneg fun v _ ↦ by
                  split_ifs <;> linarith [Gk.weight_nonneg (i, u) (j, v)])
                (Finset.mem_univ i)
            refine hsingle.trans' (le_of_eq ?_)
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases huv : u = v
            · subst huv; simp
            · have hne : (i, u) ≠ (i, v) := fun h ↦ huv (congrArg Prod.snd h)
              simp [Gk, disjointCopies, huv, hne, hCi_iff]
    simpa [Finset.sum_const, nsmul_eq_mul] using hge

/-- Exact scaling of `LP*` under `k` disjoint copies (`main.tex:1240`):
`LP*(disjointCopies G k wNeg) = k · LP*(G)`. -/
theorem disjointCopies_lpOpt {V : Type*} [Fintype V]
    (G : CCInstance V) (k : ℕ) (wNeg : ℝ) (hwNeg : 0 ≤ wNeg) :
    (disjointCopies G k wNeg hwNeg).lpOpt = (k : ℝ) * G.lpOpt := by
  classical
  let Gk := disjointCopies G k wNeg hwNeg
  apply le_antisymm
  · obtain ⟨x₀, hx₀, hv₀, _⟩ := G.exists_optimal_lp
    let xk : (Fin k × V) → (Fin k × V) → ℝ := fun p q ↦ if p.1 = q.1 then x₀ p.2 q.2 else 1
    have hxk : IsFeasibleLP xk :=
      { triangle p q r := by
          simp only [xk]
          by_cases h1 : p.1 = q.1
          · by_cases h2 : q.1 = r.1
            · simp [h1, h2, hx₀.triangle]
            · simp only [h1, h2, ↓reduceIte]
              linarith [hx₀.nonneg p.2 q.2]
          · by_cases h2 : q.1 = r.1
            · have h3 : p.1 ≠ r.1 := fun h ↦ h1 (h.trans h2.symm)
              simp only [h2, h3, ↓reduceIte]
              linarith [hx₀.nonneg q.2 r.2]
            · simp only [h1, h2, ↓reduceIte]
              split_ifs
              · linarith [hx₀.le_one p.2 r.2]
              · norm_num
        symm p q := by
          simp only [xk]
          by_cases h : p.1 = q.1
          · simp [h, hx₀.symm]
          · have h' : q.1 ≠ p.1 := Ne.symm h
            simp [h, h']
        diag p := by simp [xk, hx₀.diag]
        nonneg p q := by
          simp only [xk]
          split_ifs
          · exact hx₀.nonneg _ _
          · norm_num
        le_one p q := by
          simp only [xk]
          split_ifs
          · exact hx₀.le_one _ _
          · norm_num }
    have hcost : Gk.lpCost xk = (k : ℝ) * G.lpCost x₀ := by
      rw [← CCInstance.lpCostOn_univ, ← CCInstance.lpCostOn_univ,
        CCInstance.lpCostOn_eq, CCInstance.lpCostOn_eq]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin k,
          (∑ u : V, ∑ q : Fin k × V,
            if (i, u) ≠ q then
              if Gk.sign (i, u) q then Gk.weight (i, u) q * xk (i, u) q
              else Gk.weight (i, u) q * (1 - xk (i, u) q)
            else 0) =
          ∑ u : V, ∑ v : V,
            if u ≠ v then
              if G.sign u v then G.weight u v * x₀ u v
              else G.weight u v * (1 - x₀ u v)
            else 0 := by
        intro i
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases huv : u = v
          · subst huv; simp
          · have hne : (i, u) ≠ (i, v) := fun h ↦ huv (congrArg Prod.snd h)
            simp [Gk, xk, disjointCopies, huv, hne]
        · intro j _ hji
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hij : i ≠ j := hji.symm
          have hne : (i, u) ≠ (j, v) := fun h ↦ hij (congrArg Prod.fst h)
          simp [Gk, xk, disjointCopies, hij, hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hinner]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    calc Gk.lpOpt ≤ Gk.lpCost xk := Gk.lpOpt_le_lpCost hxk
      _ = (k : ℝ) * G.lpCost x₀ := hcost
      _ = (k : ℝ) * G.lpOpt := by rw [hv₀]
  · obtain ⟨xk, hxk, hvk, _⟩ := Gk.exists_optimal_lp
    rw [← hvk, ← CCInstance.lpCostOn_univ, CCInstance.lpCostOn_eq]
    have hge : ∑ i : Fin k, G.lpOpt ≤
        (1 / 2 : ℝ) * ∑ p : Fin k × V, ∑ q : Fin k × V,
          if p ≠ q then
            if Gk.sign p q then Gk.weight p q * xk p q
            else Gk.weight p q * (1 - xk p q)
          else 0 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      let xi : V → V → ℝ := fun u v ↦ xk (i, u) (i, v)
      have hxi : IsFeasibleLP xi :=
        { triangle u v w := hxk.triangle _ _ _
          symm u v := hxk.symm _ _
          diag u := hxk.diag _
          nonneg u v := hxk.nonneg _ _
          le_one u v := hxk.le_one _ _ }
      calc G.lpOpt ≤ G.lpCost xi := G.lpOpt_le_lpCost hxi
        _ = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
              if u ≠ v then
                if G.sign u v then G.weight u v * xi u v
                else G.weight u v * (1 - xi u v)
              else 0 := by rw [← CCInstance.lpCostOn_univ, CCInstance.lpCostOn_eq]
        _ ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ q : Fin k × V,
              if (i, u) ≠ q then
                if Gk.sign (i, u) q then Gk.weight (i, u) q * xk (i, u) q
                else Gk.weight (i, u) q * (1 - xk (i, u) q)
              else 0 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [Fintype.sum_prod_type]
            have hsingle : (∑ v : V,
                if (i, u) ≠ (i, v) then
                  if Gk.sign (i, u) (i, v) then Gk.weight (i, u) (i, v) * xk (i, u) (i, v)
                  else Gk.weight (i, u) (i, v) * (1 - xk (i, u) (i, v))
                else 0) ≤
                ∑ j : Fin k, ∑ v : V,
                  if (i, u) ≠ (j, v) then
                    if Gk.sign (i, u) (j, v) then Gk.weight (i, u) (j, v) * xk (i, u) (j, v)
                    else Gk.weight (i, u) (j, v) * (1 - xk (i, u) (j, v))
                  else 0 :=
              Finset.single_le_sum (f := fun j ↦ ∑ v : V,
                if (i, u) ≠ (j, v) then
                  if Gk.sign (i, u) (j, v) then Gk.weight (i, u) (j, v) * xk (i, u) (j, v)
                  else Gk.weight (i, u) (j, v) * (1 - xk (i, u) (j, v))
                else 0)
                (fun j _ ↦ Finset.sum_nonneg fun v _ ↦ by
                  split_ifs
                  · exact mul_nonneg (Gk.weight_nonneg _ _) (hxk.nonneg _ _)
                  · exact mul_nonneg (Gk.weight_nonneg _ _) (sub_nonneg.mpr (hxk.le_one _ _))
                  · exact le_rfl)
                (Finset.mem_univ i)
            refine hsingle.trans' (le_of_eq ?_)
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases huv : u = v
            · subst huv; simp
            · have hne : (i, u) ≠ (i, v) := fun h ↦ huv (congrArg Prod.snd h)
              simp [Gk, xi, disjointCopies, huv, hne]
    simpa [Finset.sum_const, nsmul_eq_mul] using hge

/-- Taking `k ≥ 1` disjoint copies preserves the exact integrality gap `OPT / LP*` while scaling
the number of vertices to `k · |V|` (`main.tex:1240`). -/
theorem disjointCopies_preserves_gap {V : Type*} [Fintype V]
    (G : CCInstance V) {k : ℕ} (hk : 1 ≤ k) (wNeg : ℝ) (hwNeg : 0 ≤ wNeg) :
    (disjointCopies G k wNeg hwNeg).optCost / (disjointCopies G k wNeg hwNeg).lpOpt =
      G.optCost / G.lpOpt := by
  rw [disjointCopies_optCost, disjointCopies_lpOpt]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  exact mul_div_mul_left _ _ hk0

/-- **Remark on Necessity of the Positive-Weight Upper Bound** (`main.tex:245`):
Without the upper bound on positive edge weights, even if every negative edge has exact weight
`α` (bounded both above and below) and every positive edge has weight at least `α`, the LP
integrality gap is unbounded for every fixed `α > 0` (in particular, every `α ∈ (0, 1]`). -/
theorem unbounded_gap_without_pos_upper_bound {α : ℝ} (hα0 : 0 < α) (M : ℝ) :
    ∃ (n : ℕ) (G : CCInstance (Fin n)),
      (∀ u v : Fin n, u ≠ v → G.sign u v = true → α ≤ G.weight u v) ∧
      (∀ u v : Fin n, u ≠ v → G.sign u v = false → G.weight u v = α) ∧
      0 < G.lpOpt ∧
      M ≤ G.optCost / G.lpOpt := by
  let C0 : ℝ :=
    min ((1 / 10 : ℝ) / 10) (1 / 4) / ((60 : ℝ) * Real.log ((60 : ℝ) + 1) + Real.sqrt 2 / 2)
  have hlog61 : 0 < Real.log ((60 : ℝ) + 1) := Real.log_pos (by norm_num)
  have hC0_pos : 0 < C0 := by
    dsimp only [C0]; apply div_pos (lt_min (by norm_num) (by norm_num)) (by positivity)
  let β : ℝ := min (1 / 500) (Real.exp (-(max M 1) / C0))
  have hβ_pos : 0 < β := lt_min (by norm_num) (Real.exp_pos _)
  have hβ_le_500 : β ≤ 1 / 500 := min_le_left _ _
  have hβ_le_exp : β ≤ Real.exp (-(max M 1) / C0) := min_le_right _ _
  have hβ_lt1 : β < 1 := lt_of_le_of_lt hβ_le_500 (by norm_num)
  have h1β_ge : (500 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ_pos]; linarith only [hβ_le_500]
  have hlogβ_pos : 0 < Real.log (1 / β) := Real.log_pos (by linarith only [h1β_ge])
  let tgt : ℝ := 1 / (β ^ 2 * (Real.log (1 / β)) ^ 2)
  have htgt_ge : 1 / β ≤ tgt := by
    have hsq := sq_log_le_self (by linarith only [h1β_ge] : 1 ≤ 1 / β)
    have hden : β ^ 2 * (Real.log (1 / β)) ^ 2 ≤ β := by
      have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg β)
      have hEq : β ^ 2 * (1 / β) = β := by field_simp
      linarith only [hm, hEq]
    exact one_div_le_one_div_of_le (by positivity) hden
  have htgt_500 : (500 : ℝ) ≤ tgt := h1β_ge.trans htgt_ge
  let n : ℕ := Nat.ceil tgt
  have hn_ge : tgt ≤ (n : ℝ) := Nat.le_ceil tgt
  have hn_lt : (n : ℝ) < tgt + 1 := Nat.ceil_lt_add_one (by linarith only [htgt_500])
  have hn_inv : 1 / β ≤ (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]; exact htgt_ge.trans hn_ge
  have hnD : 4 * ((60 : ℝ) + 1) ≤ (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]; linarith only [htgt_500, hn_ge]
  have hn_hi : (Fintype.card (Fin n) : ℝ) ≤ 2 / (β ^ 2 * (Real.log (1 / β)) ^ 2) := by
    rw [Fintype.card_fin]
    have : 2 / (β ^ 2 * (Real.log (1 / β)) ^ 2) = 2 * tgt := by simp only [tgt]; ring
    linarith only [hn_lt, htgt_500, this]
  obtain ⟨G, instDec, hexp⟩ := exists_simple_expander (Fin n)
  let _ := instDec
  have hgap := lemma_gap_computation G (by norm_num : 1 ≤ 60) (by norm_num : (0 : ℝ) < 1 / 10)
    hexp hβ_pos hβ_lt1 (by norm_num : (0 : ℝ) < 2) hnD hn_inv hn_hi
  let w' : ℝ := α / β
  have hw'_pos : 0 < w' := div_pos hα0 hβ_pos
  have hw'_ge_α : α ≤ w' := by
    have h := (one_le_div hβ_pos).mpr hβ_lt1.le
    have hm := mul_le_mul_of_nonneg_left h hα0.le
    dsimp only [w']; linarith only [hm, show α * (1 / β) = α / β by ring]
  let Gbase := expanderCC G β hβ_pos.le
  let Gw := Gbase.scale w' hw'_pos.le
  refine ⟨n, Gw, ?_, ?_, ?_, ?_⟩
  · intro u v huv hpos
    have hadj : G.Adj u v := by
      simp only [Gw, Gbase, CCInstance.scale_sign, expanderCC_sign, decide_eq_true_eq] at hpos
      exact hpos
    simp only [Gw, Gbase, CCInstance.scale_weight, expanderCC_weight, huv, ↓reduceIte, hadj,
      mul_one]
    exact hw'_ge_α
  · intro u v huv hneg
    have hnadj : ¬ G.Adj u v := by
      simp only [Gw, Gbase, CCInstance.scale_sign, expanderCC_sign, decide_eq_false_iff_not] at hneg
      exact hneg
    simp only [Gw, Gbase, CCInstance.scale_weight, expanderCC_weight, huv, ↓reduceIte, hnadj, w']
    field_simp
  · rw [CCInstance.lpOpt_scale]; exact mul_pos hw'_pos hgap.2.1
  · rw [CCInstance.optCost_scale, CCInstance.lpOpt_scale, mul_div_mul_left _ _ hw'_pos.ne']
    have hlog_ge : max M 1 / C0 ≤ Real.log (1 / β) := by
      have h1 : Real.exp (max M 1 / C0) ≤ 1 / β := by
        rw [le_div_iff₀ hβ_pos]
        have hm := mul_le_mul_of_nonneg_left hβ_le_exp (Real.exp_pos (max M 1 / C0)).le
        have hc : Real.exp (max M 1 / C0) * Real.exp (-(max M 1) / C0) = 1 := by
          rw [← Real.exp_add]; simp [neg_div]
        linarith only [hm, hc]
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hC0_log : max M 1 ≤ C0 * Real.log (1 / β) := by
      have hm := mul_le_mul_of_nonneg_left hlog_ge hC0_pos.le
      have hc : C0 * (max M 1 / C0) = max M 1 := by field_simp
      linarith only [hm, hc]
    exact (le_max_left M 1).trans (hC0_log.trans hgap.2.2.1)

end

end Papers.arxiv_2108_05696
