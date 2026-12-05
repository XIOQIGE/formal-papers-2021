module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.AllNorm

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing $L_p$-TSP to Segmented-TSP (`main.tex:401-404, 512-630`)

This module formalizes Section 2 of Farhadi–Toriello–Tetali (`arXiv:2107.10454`):

* `four_rpow_sub_one_le`, `rpow_one_add_three_mul_sub_one_le`: elementary convexity bound
  $(1 + 3x)^p - 1 \le (4^p - 1)x \le (3p)^p x$ for $p \ge 1$ and $x \in [0, 1]$ (`main.tex:583`).
* `lossK`, `lemma_loss_expectation` (`Lemma \ref{lem:loss}`, `main.tex:540-595`): random-shift
  prefix-subtour routing $\mathrm{Opt}'_j$ ($j : \mathrm{Fin}\, k$, $k = O_p(1 + \varepsilon^{-2})$)
  giving $\mathbb{E}_j[\|T^{\mathrm{Opt}'_j}\|_p^p] \le (1 + \varepsilon)\|T^{\mathrm{Opt}}\|_p^p$.
* `activeStageSet`, `card_activeStageSet_le`: strongly polynomial active scale set of size at most
  $n (\lceil \log_3(2n) \rceil_+ + 5) = O(n \log n)$, independent of the metric aspect ratio.
* `reductionRoute`, `theorem_reduction_approx`, `theorem_reduction_query_count`
  (`Theorem \ref{thm:reduction}`, `main.tex:401-404, 598-630`): constructive dynamic programming
  reduction from $L_p$-TSP (for all $1 \le p \le \infty$) to any $\alpha$-approximate
  segmented-TSP solver with $M(p, \varepsilon) = O_p(1 + \varepsilon^{-2})$ segments, achieving
  approximation factor $(1 + \varepsilon) \cdot \alpha$ using strongly polynomially many queries,
  with strictly positive deadlines and constant ratio $t_{\max} / t_{\min} \le C(p,\varepsilon)$.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped ENNReal BigOperators

/-! ### Elementary Convexity and Geometric Averaging (`main.tex:583-594`) -/

section AnalyticReduction

/-- For every real `p ≥ 1`, `4 ^ p - 1 ≤ (3 * p) ^ p`. -/
theorem four_rpow_sub_one_le {p : ℝ} (hp : 1 ≤ p) : 4 ^ p - 1 ≤ (3 * p) ^ p := by
  let h : ℝ → ℝ := fun x ↦ (3 * x) ^ x - 4 ^ x + 1
  have hh1 : h 1 = 0 := by simp [h]; norm_num
  have hq_ge : ∀ x : ℝ, 1 ≤ x → (3 / 4 : ℝ) ≤ (3 * x / 4) ^ x := by
    intro x hx
    let q : ℝ → ℝ := fun t ↦ t * Real.log (3 * t / 4)
    have hq_deriv : ∀ t ∈ Set.Ici (1 : ℝ),
        HasDerivAt q (Real.log (3 * t / 4) + 1) t := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have h1 : HasDerivAt (fun s : ℝ ↦ 3 * s / 4) (3 / 4) t := by
        simpa using ((hasDerivAt_id t).const_mul 3).div_const 4
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (3 * s / 4))
          ((3 / 4) / (3 * t / 4)) t := h1.log (by positivity)
      have hmul := (hasDerivAt_id t).fun_mul hlog
      have hsimp : Real.log (3 * t / 4) + t * ((3 / 4) / (3 * t / 4)) =
          Real.log (3 * t / 4) + 1 := by
        field_simp
      simpa [q, hsimp] using hmul
    have hq_mono : MonotoneOn q (Set.Ici (1 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · exact fun t ht ↦ (hq_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht ↦
          (hq_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht1 : (1 : ℝ) ≤ t := interior_subset ht
        rw [(hq_deriv t ht1).deriv]
        have h34e : (1 : ℝ) < (3 * t / 4) * Real.exp 1 := by
          have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          nlinarith
        have hlog_pos : 0 < Real.log ((3 * t / 4) * Real.exp 1) := Real.log_pos h34e
        rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at hlog_pos
        exact hlog_pos.le
    have hle : q 1 ≤ q x := hq_mono (Set.mem_Ici.mpr le_rfl) hx hx
    have hexp := Real.exp_le_exp.mpr hle
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [show q 1 = Real.log (3 / 4) by simp [q], Real.exp_log (by norm_num)] at hexp
    rw [Real.rpow_def_of_pos (by positivity), mul_comm (Real.log _)]
    exact hexp
  have hlog_const : Real.log 4 < (3 / 4 : ℝ) * (Real.log 3 + 1) := by
    have he3 : (256 : ℝ) < 27 * Real.exp 3 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      nlinarith [sq_nonneg (Real.exp 1 - 2.7)]
    have hlog := Real.log_lt_log (by norm_num) he3
    have h256 : Real.log (256 : ℝ) = 4 * Real.log 4 := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
    have h27 : Real.log (27 * Real.exp 3) = 3 * (Real.log 3 + 1) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 3).ne',
        show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_exp]
      ring
    rw [h256, h27] at hlog
    linarith
  have hh_deriv : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivAt h ((3 * t) ^ t * (Real.log (3 * t) + 1) - 4 ^ t * Real.log 4) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.log (3 * s)) (Real.log (3 * t) + 1) t := by
      have h3s : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
        simpa using (hasDerivAt_id t).const_mul 3
      have hlog := h3s.log (by positivity)
      have hmul := (hasDerivAt_id t).fun_mul hlog
      have hsimp : Real.log (3 * t) + t * (3 / (3 * t)) = Real.log (3 * t) + 1 := by
        field_simp
      simpa [hsimp] using hmul
    have hterm1 : HasDerivAt (fun s : ℝ ↦ (3 * s) ^ s)
        ((3 * t) ^ t * (Real.log (3 * t) + 1)) t := by
      have heq :
          (fun s : ℝ ↦ (3 * s) ^ s) =ᶠ[nhds t] (fun s ↦ Real.exp (s * Real.log (3 * s))) := by
        filter_upwards [eventually_gt_nhds ht_pos] with s hs
        rw [Real.rpow_def_of_pos (by positivity), mul_comm]
      have hd' : HasDerivAt (fun s : ℝ ↦ Real.exp (s * Real.log (3 * s)))
          ((3 * t) ^ t * (Real.log (3 * t) + 1)) t := by
        simpa [Real.rpow_def_of_pos (by positivity : 0 < 3 * t), mul_comm t] using h1.exp
      exact hd'.congr_of_eventuallyEq heq
    have hterm2 : HasDerivAt (fun s : ℝ ↦ (4 : ℝ) ^ s) (4 ^ t * Real.log 4) t := by
      simpa using (hasDerivAt_const t (4 : ℝ)).rpow (hasDerivAt_id t) (by norm_num)
    simpa [h] using (hterm1.sub hterm2).add_const 1
  have hh_mono : MonotoneOn h (Set.Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦
        (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht1 : 1 ≤ t := interior_subset ht
      rw [(hh_deriv t ht1).deriv]
      have h4pos : (0 : ℝ) < 4 ^ t := Real.rpow_pos_of_pos (by norm_num) t
      have h3t : (3 * t) ^ t = 4 ^ t * (3 * t / 4) ^ t := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        congr 1; ring
      have hlog3 : Real.log 3 + 1 ≤ Real.log (3 * t) + 1 := by
        have := Real.log_le_log (by norm_num) (by linarith : (3 : ℝ) ≤ 3 * t)
        linarith
      have hlog3_nn : 0 ≤ Real.log 3 + 1 := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
        linarith
      have hprod : (3 / 4 : ℝ) * (Real.log 3 + 1) ≤ (3 * t / 4) ^ t * (Real.log (3 * t) + 1) :=
        mul_le_mul (hq_ge t ht1) hlog3 hlog3_nn (by positivity)
      rw [h3t]
      nlinarith
  have hle : h 1 ≤ h p := hh_mono (Set.mem_Ici.mpr le_rfl) hp hp
  rw [hh1] at hle
  dsimp only [h] at hle
  linarith

/-- Key convexity estimate in `Lemma \ref{lem:loss}` (`main.tex:583`):
for all `p ≥ 1` and `x ∈ [0, 1]`, `(1 + 3 * x) ^ p - 1 ≤ (3 * p) ^ p * x`. -/
theorem rpow_one_add_three_mul_sub_one_le {p x : ℝ} (hp : 1 ≤ p) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + 3 * x) ^ p - 1 ≤ (3 * p) ^ p * x := by
  have hconv := convexOn_rpow hp
  have hcomb := hconv.2 (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (show (4 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num) (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at hcomb
  have heq : (1 - x) + x * 4 = 1 + 3 * x := by ring
  rw [heq] at hcomb
  have h4 := four_rpow_sub_one_le hp
  nlinarith

/-- Number of geometric sub-intervals `k = O_p(1 + ε⁻²)` in `Lemma \ref{lem:loss}`
(`main.tex:522, 593`). -/
noncomputable def lossK (p ε : ℝ) : ℕ :=
  max ⌈Real.log 3 / Real.log (1 + ε)⌉₊ ⌈(3 * p) ^ p * (1 + ε) / ε ^ 2⌉₊ + 1

theorem lossK_pos (p ε : ℝ) : 0 < lossK p ε := Nat.succ_pos _

theorem three_le_one_add_pow_lossK {p ε : ℝ} (hε : 0 < ε) :
    3 ≤ (1 + ε) ^ lossK p ε := by
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hk_ge : Real.log 3 / Real.log (1 + ε) ≤ (lossK p ε : ℝ) := by
    have h1 := Nat.le_ceil (Real.log 3 / Real.log (1 + ε))
    have h2 : ⌈Real.log 3 / Real.log (1 + ε)⌉₊ ≤ lossK p ε := by
      unfold lossK; omega
    exact h1.trans (by exact_mod_cast h2)
  have hmul : Real.log 3 ≤ (lossK p ε : ℝ) * Real.log (1 + ε) :=
    (div_le_iff₀ hlog_pos).mp hk_ge
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log (by norm_num), mul_comm (lossK p ε : ℝ),
    ← Real.rpow_def_of_pos (by linarith), Real.rpow_natCast] at hexp
  exact hexp

/-- Core averaging estimate of `Lemma \ref{lem:loss}` (`main.tex:574-594`):
`(1 / k) * ∑ j : Fin k, (1 + 3 * (1 + ε)^(-j)) ^ p ≤ 1 + ε`. -/
theorem lossK_avg_bound {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) :
    (∑ j : Fin (lossK p ε), (1 + 3 * (1 + ε) ^ (-(j.val : ℤ))) ^ p) / (lossK p ε : ℝ) ≤
      1 + ε := by
  set k := lossK p ε
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast lossK_pos p ε
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hterm : ∀ j : Fin k,
      (1 + 3 * (1 + ε) ^ (-(j.val : ℤ))) ^ p ≤
        1 + (3 * p) ^ p * ((1 + ε)⁻¹ ^ j.val) := fun j ↦ by
    have hpow_eq : (1 + ε) ^ (-(j.val : ℤ)) = (1 + ε)⁻¹ ^ j.val := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hpow_eq]
    have hx0 : 0 ≤ (1 + ε)⁻¹ ^ j.val := by positivity
    have hx1 : (1 + ε)⁻¹ ^ j.val ≤ 1 := pow_le_one₀ (by positivity)
      ((inv_le_one_iff₀.mpr (Or.inr (by linarith))))
    linarith [rpow_one_add_three_mul_sub_one_le hp hx0 hx1]
  have hgeom : ∑ j : Fin k, (1 + ε)⁻¹ ^ j.val ≤ (1 + ε) / ε := by
    rw [Fin.sum_univ_eq_sum_range]
    have hne : (1 + ε)⁻¹ ≠ 1 := ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith))
    rw [geom_sum_eq hne]
    have hden_neg : (1 + ε)⁻¹ - 1 = -(ε / (1 + ε)) := by field_simp; ring
    have hpow_nn : 0 ≤ (1 + ε)⁻¹ ^ k := by positivity
    rw [hden_neg, div_neg, neg_div', div_div_eq_mul_div,
      show -((1 + ε)⁻¹ ^ k - 1) = 1 - (1 + ε)⁻¹ ^ k by ring]
    have hle1 : (1 - (1 + ε)⁻¹ ^ k) * (1 + ε) ≤ 1 * (1 + ε) :=
      mul_le_mul_of_nonneg_right (by linarith) h1ε_pos.le
    calc (1 - (1 + ε)⁻¹ ^ k) * (1 + ε) / ε ≤ 1 * (1 + ε) / ε :=
          div_le_div_of_nonneg_right hle1 hε.le
      _ = (1 + ε) / ε := by ring
  have hk_ge : (3 * p) ^ p * (1 + ε) / ε ^ 2 ≤ (k : ℝ) := by
    have h1 := Nat.le_ceil ((3 * p) ^ p * (1 + ε) / ε ^ 2)
    have h2 : ⌈(3 * p) ^ p * (1 + ε) / ε ^ 2⌉₊ ≤ k := by
      dsimp only [k, lossK]; omega
    exact h1.trans (by exact_mod_cast h2)
  have hsum : ∑ j : Fin k, (1 + 3 * (1 + ε) ^ (-(j.val : ℤ))) ^ p ≤
      (k : ℝ) + (3 * p) ^ p * ((1 + ε) / ε) := by
    calc ∑ j : Fin k, (1 + 3 * (1 + ε) ^ (-(j.val : ℤ))) ^ p
        ≤ ∑ j : Fin k, (1 + (3 * p) ^ p * ((1 + ε)⁻¹ ^ j.val)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (k : ℝ) + (3 * p) ^ p * ∑ j : Fin k, (1 + ε)⁻¹ ^ j.val := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      _ ≤ (k : ℝ) + (3 * p) ^ p * ((1 + ε) / ε) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom (by positivity))
  rw [div_le_iff₀ hk_pos]
  have hcross : (3 * p) ^ p * ((1 + ε) / ε) ≤ ε * (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hk_ge hε.le
    have heq : ε * ((3 * p) ^ p * (1 + ε) / ε ^ 2) = (3 * p) ^ p * ((1 + ε) / ε) := by
      field_simp
    linarith
  linarith

end AnalyticReduction

/-! ### Prefix Closed Subtours and Walk-Prefix Arrival Bounds -/

section PrefixSubtours

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

/-- Helper: first-occurrence split for any element of a list. -/
private theorem exists_first_split_red {α : Type*} (l : List α) {v : α} (hv : v ∈ l) :
    ∃ p q : List α, l = p ++ v :: q ∧ v ∉ p := by
  induction l with
  | nil => cases hv
  | cons a tl ih =>
    by_cases hva : v = a
    · exact ⟨[], tl, by simp [hva], by simp⟩
    · obtain ⟨p, q, rfl, hvp⟩ := ih ((List.mem_cons.mp hv).resolve_left hva)
      exact ⟨a :: p, q, rfl, by simp [hva, hvp]⟩

/-- If `w = pre ++ suf` starts at `s` and `pre` contains at least `k` distinct vertices, then
for every rank `a < k`, `stepTime (shortcutWalk w hw) a ≤ walkLen pre`. -/
theorem stepTime_shortcutWalk_le_of_prefix_card [DecidableEq V] {s : V}
    {w pre suf : List V} (hw : w.head? = some s) (hsplit : w = pre ++ suf)
    {k : ℕ} (hk : k ≤ pre.toFinset.card) (a : Fin (Fintype.card V)) (ha : a.val < k) :
    stepTime (shortcutWalk w hw) a ≤ walkLen pre := by
  have hmem_le : ∀ v ∈ pre.toFinset, visitTime (shortcutWalk w hw) v ≤ walkLen pre := by
    intro v hv
    obtain ⟨p, q, hpq, hvp⟩ := exists_first_split_red pre (List.mem_toFinset.mp hv)
    have hw_v : w = p ++ v :: (q ++ suf) := by rw [hsplit, hpq]; simp [List.append_assoc]
    calc visitTime (shortcutWalk w hw) v
        ≤ walkLen (p ++ [v]) := visitTime_shortcutWalk_le_of_prefix hw hw_v hvp
      _ ≤ walkLen (p ++ v :: q) := by
          rw [walkLen_append_cons p v q]; linarith [walkLen_nonneg (v :: q)]
      _ = walkLen pre := by rw [← hpq]
  by_contra hgt
  push Not at hgt
  have hsub : pre.toFinset ⊆
      Finset.univ.image (fun j : Fin a.val ↦ (shortcutWalk w hw).order ⟨j.val, by omega⟩) := by
    intro v hv
    have hlt : stepTime (shortcutWalk w hw) ((shortcutWalk w hw).order.symm v) <
        stepTime (shortcutWalk w hw) a := by
      rw [← visitTime_eq_stepTime_symm]
      exact lt_of_le_of_lt (hmem_le v hv) hgt
    have hidx : ((shortcutWalk w hw).order.symm v).val < a.val := by
      by_contra hge
      push Not at hge
      exact not_le.mpr hlt (stepTime_mono _ (Fin.mk_le_mk.mpr hge))
    exact Finset.mem_image.mpr
      ⟨⟨((shortcutWalk w hw).order.symm v).val, hidx⟩, Finset.mem_univ _, by simp⟩
  have hc1 := hk.trans (Finset.card_le_card hsub)
  have hc2 : (Finset.univ.image (fun j : Fin a.val ↦
      (shortcutWalk w hw).order ⟨j.val, by omega⟩)).card ≤ a.val :=
    Finset.card_image_le.trans (by simp)
  omega

/-- Closed walk traversing the first `d` vertices of route `σ` and returning to `s`. -/
def routePrefixClosedWalk {s : V} (σ : Route V s) (d : ℕ) (hd : d ≤ Fintype.card V) : List V :=
  if d = 0 then [s]
  else ((List.finRange d).map fun i ↦ σ.order ⟨i.val, lt_of_lt_of_le i.isLt hd⟩) ++ [s]

/-- Prefix of `routePrefixClosedWalk σ d hd` consisting of the first `m` vertices (`0 < m ≤ d`). -/
def routePrefixOpenWalk {s : V} (σ : Route V s) (m : ℕ) (hm : m ≤ Fintype.card V) : List V :=
  (List.finRange m).map fun i ↦ σ.order ⟨i.val, lt_of_lt_of_le i.isLt hm⟩

omit [PseudoMetricSpace V] in
theorem routePrefixOpenWalk_head {s : V} (σ : Route V s) {m : ℕ} (hm0 : 0 < m)
    (hm : m ≤ Fintype.card V) :
    (routePrefixOpenWalk σ m hm).head? = some s := by
  unfold routePrefixOpenWalk
  cases m with
  | zero => omega
  | succ m' =>
    rw [List.finRange_succ, List.map_cons, List.head?_cons]
    have h0 : (⟨0, lt_of_lt_of_le (Nat.zero_lt_succ m') hm⟩ : Fin (Fintype.card V)) =
        ⟨0, Fintype.card_pos_iff.mpr ⟨s⟩⟩ := Fin.ext rfl
    simp [h0, σ.start_eq]

theorem routePrefixOpenWalk_walkLen {s : V} (σ : Route V s) {m : ℕ} (hm0 : 0 < m)
    (hm : m ≤ Fintype.card V) :
    walkLen (routePrefixOpenWalk σ m hm) =
      stepTime σ ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm0 Nat.zero_lt_one) hm⟩ := by
  have hwalk : ∀ (k : ℕ) (hk0 : 0 < k) (hk : k ≤ Fintype.card V),
      walkLen (routePrefixOpenWalk σ k hk) =
        stepTime σ ⟨k - 1, lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hk⟩ := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hk
      cases k with
      | zero =>
        unfold routePrefixOpenWalk
        simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons,
          walkLen_singleton]
        rw [stepTime_eq_sum]
        simp
      | succ k' =>
        have hk_eq : routePrefixOpenWalk σ (k' + 2) hk =
            routePrefixOpenWalk σ (k' + 1) (by omega) ++
              [σ.order ⟨k' + 1, by omega⟩] := by
          refine List.ext_getElem (by simp [routePrefixOpenWalk]) fun i hi1 hi2 ↦ ?_
          simp only [routePrefixOpenWalk, List.getElem_map, List.getElem_finRange]
          by_cases hlt : i < k' + 1
          · rw [List.getElem_append_left (by simp; omega)]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            have hi : i = k' + 1 := by simp [routePrefixOpenWalk] at hi1; omega
            subst hi; simp
        have hlast_eq : routePrefixOpenWalk σ (k' + 1) (by omega) =
            (routePrefixOpenWalk σ (k' + 1) (by omega)).dropLast ++
              [σ.order ⟨k', by omega⟩] := by
          have hne : routePrefixOpenWalk σ (k' + 1) (by omega) ≠ [] := by
            simp [routePrefixOpenWalk]
          have hgl : (routePrefixOpenWalk σ (k' + 1) (by omega)).getLast hne =
              σ.order ⟨k', by omega⟩ := by
            rw [List.getLast_eq_getElem]
            simp [routePrefixOpenWalk]
          rw [← hgl]
          exact (List.dropLast_append_getLast hne).symm
        rw [hk_eq]
        conv_lhs => rw [hlast_eq, List.append_assoc]
        have hcons : [σ.order ⟨k', by omega⟩] ++ [σ.order ⟨k' + 1, by omega⟩] =
            σ.order ⟨k', by omega⟩ :: [σ.order ⟨k' + 1, by omega⟩] := rfl
        rw [hcons, walkLen_append_cons, ← hlast_eq, ih (Nat.succ_pos k') (by omega),
          walkLen_cons_cons, walkLen_singleton, add_zero]
        have hfin1 : (⟨k' + 1 - 1, by omega⟩ : Fin (Fintype.card V)) = ⟨k', by omega⟩ :=
          Fin.ext rfl
        have hfin2 : (⟨k' + 1 + 1 - 1, by omega⟩ : Fin (Fintype.card V)) = ⟨k' + 1, by omega⟩ :=
          Fin.ext rfl
        rw [hfin1, hfin2, stepTime_eq_sum, stepTime_eq_sum]
        exact (Fin.sum_univ_castSucc (n := k') (f := fun i : Fin (k' + 1) ↦
          dist (σ.order ⟨i.val, by omega⟩) (σ.order ⟨i.val + 1, by omega⟩))).symm
  exact hwalk m hm0 hm

omit [PseudoMetricSpace V] in
theorem routePrefixOpenWalk_card [DecidableEq V] {s : V} (σ : Route V s) {m : ℕ}
    (hm : m ≤ Fintype.card V) :
    (routePrefixOpenWalk σ m hm).toFinset.card = m := by
  have hnd : (routePrefixOpenWalk σ m hm).Nodup := by
    unfold routePrefixOpenWalk
    refine (List.nodup_finRange m).map ?_
    intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val (σ.order.injective hab))
  rw [List.toFinset_card_of_nodup hnd]
  simp [routePrefixOpenWalk]

omit [PseudoMetricSpace V] in
theorem routePrefixClosedWalk_prefix_open {s : V} (σ : Route V s) {m d : ℕ}
    (hm0 : 0 < m) (hmd : m ≤ d) (hd : d ≤ Fintype.card V) :
    ∃ suf : List V,
      routePrefixClosedWalk σ d hd = routePrefixOpenWalk σ m (hmd.trans hd) ++ suf := by
  have hd_ne : d ≠ 0 := by omega
  have hdef : routePrefixClosedWalk σ d hd = routePrefixOpenWalk σ d hd ++ [s] := by
    simp [routePrefixClosedWalk, routePrefixOpenWalk, hd_ne]
  have htake : (routePrefixOpenWalk σ d hd).take m = routePrefixOpenWalk σ m (hmd.trans hd) := by
    refine List.ext_getElem (by simp [routePrefixOpenWalk]; omega) fun t _ _ ↦ by
      simp [routePrefixOpenWalk]
  refine ⟨(routePrefixOpenWalk σ d hd).drop m ++ [s], ?_⟩
  rw [hdef, ← List.append_assoc, ← htake, List.take_append_drop]

theorem routePrefixClosedWalk_spec {s : V} (σ : Route V s) (d : ℕ) (hd : d ≤ Fintype.card V) :
    let w := routePrefixClosedWalk σ d hd
    w.head? = some s ∧ w.getLast? = some s ∧
    (∀ h0 : 0 < d, walkLen w ≤
      2 * stepTime σ ⟨d - 1, lt_of_lt_of_le (Nat.sub_lt h0 Nat.zero_lt_one) hd⟩) ∧
    (d = 0 → walkLen w = 0) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [routePrefixClosedWalk]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hdef : routePrefixClosedWalk σ d hd = routePrefixOpenWalk σ d hd ++ [s] := by
      simp [routePrefixClosedWalk, routePrefixOpenWalk, hd0]
    refine ⟨?_, ?_, ?_, fun h ↦ absurd h hd0⟩
    · rw [hdef]
      cases hop : routePrefixOpenWalk σ d hd with
      | nil =>
        have := routePrefixOpenWalk_head σ hd_pos hd
        rw [hop] at this; simp at this
      | cons a tl =>
        have := routePrefixOpenWalk_head σ hd_pos hd
        rw [hop] at this; simpa using this
    · rw [hdef, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil s [])]
      simp
    · intro _
      rw [hdef]
      have hne : routePrefixOpenWalk σ d hd ≠ [] := by
        intro hnil
        have := routePrefixOpenWalk_head σ hd_pos hd
        rw [hnil] at this; simp at this
      have hgl : (routePrefixOpenWalk σ d hd).getLast hne =
          σ.order ⟨d - 1, by omega⟩ := by
        rw [List.getLast_eq_getElem]
        simp [routePrefixOpenWalk]
      have hsplit : routePrefixOpenWalk σ d hd =
          (routePrefixOpenWalk σ d hd).dropLast ++ [σ.order ⟨d - 1, by omega⟩] := by
        rw [← hgl]; exact (List.dropLast_append_getLast hne).symm
      conv_lhs => rw [hsplit, List.append_assoc]
      have hcons : [σ.order ⟨d - 1, by omega⟩] ++ [s] = σ.order ⟨d - 1, by omega⟩ :: [s] := rfl
      rw [hcons, walkLen_append_cons, ← hsplit, routePrefixOpenWalk_walkLen σ hd_pos hd,
        walkLen_cons_cons, walkLen_singleton, add_zero, dist_comm]
      have hret := dist_start_le_stepTime σ ⟨d - 1, by omega⟩
      linarith

end PrefixSubtours

/-! ### Active Scale Set and `Lemma \ref{lem:loss}` (`main.tex:522-595`) -/

section LemmaLoss

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

/-- Geometric stage threshold $\lambda(j, i) = b_0 \cdot (1 + \varepsilon)^{k \cdot i - j}$. -/
noncomputable def stageThreshold (b₀ ε : ℝ) (k : ℕ) (j : Fin k) (i : ℤ) : ℝ :=
  b₀ * (1 + ε) ^ ((k : ℤ) * i - (j.val : ℤ))

theorem stageThreshold_eq (b₀ ε : ℝ) (k : ℕ) (j : Fin k) (i : ℤ) :
    stageThreshold b₀ ε k j i = b₀ * (1 + ε) ^ ((k : ℤ) * i - (j.val : ℤ)) := by
  unfold stageThreshold; rfl

theorem stageThreshold_pos {b₀ ε : ℝ} (hb₀ : 0 < b₀) (hε : 0 < ε) {k : ℕ}
    (j : Fin k) (i : ℤ) : 0 < stageThreshold b₀ ε k j i := by
  unfold stageThreshold
  exact mul_pos hb₀ (zpow_pos (by linarith) _)

theorem stageThreshold_succ {b₀ ε : ℝ} (hε : 0 < ε) {k : ℕ} (j : Fin k) (i : ℤ) :
    stageThreshold b₀ ε k j (i + 1) = (1 + ε) ^ k * stageThreshold b₀ ε k j i := by
  unfold stageThreshold
  have hexp : (k : ℤ) * (i + 1) - (j.val : ℤ) = (k : ℤ) + ((k : ℤ) * i - (j.val : ℤ)) := by ring
  rw [hexp, zpow_add₀ (by linarith : (1 + ε) ≠ 0), zpow_natCast]
  ring

theorem stageThreshold_mono {b₀ ε : ℝ} (hb₀ : 0 < b₀) (hε : 0 < ε) {k : ℕ} (j : Fin k) :
    Monotone (stageThreshold b₀ ε k j) := fun i₁ i₂ hi ↦ by
  unfold stageThreshold
  refine mul_le_mul_of_nonneg_left ?_ hb₀.le
  exact zpow_le_zpow_right₀ (by linarith) (by nlinarith)

/-- Every positive `stepTime σ a` satisfies `dist s v ≤ stepTime σ a ≤ 2 * n * dist s v` for
some vertex `v` with `0 < dist s v`. -/
theorem exists_dist_sandwich_stepTime {s : V} (σ : Route V s)
    (a : Fin (Fintype.card V)) (hpos : 0 < stepTime σ a) :
    ∃ v : V, 0 < dist s v ∧
      dist s v ≤ stepTime σ a ∧ stepTime σ a ≤ 2 * (Fintype.card V : ℝ) * dist s v := by
  have hne : (Finset.univ : Finset (Fin (a.val + 1))).Nonempty :=
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  obtain ⟨bmax, _, hbmax⟩ := Finset.exists_max_image Finset.univ
    (fun b : Fin (a.val + 1) ↦ dist s (σ.order ⟨b.val, by omega⟩)) hne
  set v := σ.order ⟨bmax.val, by omega⟩
  have hle_st : dist s v ≤ stepTime σ a :=
    (dist_start_le_stepTime σ ⟨bmax.val, by omega⟩).trans
      (stepTime_mono σ (Fin.mk_le_mk.mpr (by omega)))
  have hst_le : stepTime σ a ≤ 2 * (Fintype.card V : ℝ) * dist s v := by
    rw [stepTime_eq_sum]
    have hterm : ∀ j : Fin a.val,
        dist (σ.order ⟨j.val, by omega⟩) (σ.order ⟨j.val + 1, by omega⟩) ≤
          2 * dist s v := fun j ↦ by
      have htri := dist_triangle (σ.order ⟨j.val, by omega⟩) s (σ.order ⟨j.val + 1, by omega⟩)
      rw [dist_comm _ s] at htri
      have h1 := hbmax ⟨j.val, by omega⟩ (Finset.mem_univ _)
      have h2 := hbmax ⟨j.val + 1, by omega⟩ (Finset.mem_univ _)
      linarith
    calc ∑ j : Fin a.val,
            dist (σ.order ⟨j.val, by omega⟩) (σ.order ⟨j.val + 1, by omega⟩)
        ≤ ∑ _j : Fin a.val, (2 * dist s v) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (a.val : ℝ) * (2 * dist s v) := by simp
      _ ≤ (Fintype.card V : ℝ) * (2 * dist s v) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (by positivity)
      _ = 2 * (Fintype.card V : ℝ) * dist s v := by ring
  have hv_pos : 0 < dist s v := by
    by_contra hle0
    push Not at hle0
    have hd0 : dist s v = 0 := le_antisymm hle0 dist_nonneg
    rw [hd0, mul_zero] at hst_le
    linarith
  exact ⟨v, hv_pos, hle_st, hst_le⟩

/-- Strongly polynomial active stage set `I_active(j) ⊆ ℤ` covering every stage `i` that can
contain a positive visit time of ANY route on `(V, s)`. -/
noncomputable def activeStageSet (s : V) (b₀ ε : ℝ) (k : ℕ) (j : Fin k) : Finset ℤ := by
  classical
  let span : ℕ := ⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 4
  let base := b₀ * (1 + ε) ^ (-(j.val : ℤ))
  let c := (1 + ε) ^ k
  exact (Finset.univ.filter fun v : V ↦ 0 < dist s v).biUnion fun v ↦
    let i0 : ℤ := ⌊Real.log (dist s v / base) / Real.log c⌋
    Finset.Icc i0 (i0 + (span : ℤ))

/-- Strongly polynomial size bound on `activeStageSet`: at most `n * (⌈log_3 (2n)⌉₊ + 5)`. -/
theorem card_activeStageSet_le (s : V) (b₀ ε : ℝ) (k : ℕ) (j : Fin k) :
    (activeStageSet s b₀ ε k j).card ≤
      Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 5) := by
  classical
  unfold activeStageSet
  set span : ℕ := ⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 4
  calc ((Finset.univ.filter fun v : V ↦ 0 < dist s v).biUnion _).card
      ≤ ∑ _v ∈ Finset.univ.filter (fun v : V ↦ 0 < dist s v), (span + 1) := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ ↦ ?_)
        rw [Int.card_Icc]
        omega
    _ = (Finset.univ.filter fun v : V ↦ 0 < dist s v).card * (span + 1) := by simp
    _ ≤ Fintype.card V * (span + 1) :=
        Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

/-- Every positive visit time `T` sandwiched by `dist s v ≤ T ≤ 2 * n * dist s v` (for some `v`
with `dist s v > 0`) lies in `(λ(j, i - 1), λ(j, i)]` for a UNIQUE `i ∈ activeStageSet`. -/
theorem exists_stage_mem_activeStageSet {s : V} {b₀ ε : ℝ} (hb₀ : 0 < b₀) (hε : 0 < ε)
    {k : ℕ} (hc3 : 3 ≤ (1 + ε) ^ k) (j : Fin k) {v : V} (hv : 0 < dist s v) {T : ℝ}
    (hlo : dist s v ≤ T) (hhi : T ≤ 2 * (Fintype.card V : ℝ) * dist s v) :
    ∃ i ∈ activeStageSet s b₀ ε k j,
      stageThreshold b₀ ε k j (i - 1) < T ∧ T ≤ stageThreshold b₀ ε k j i := by
  classical
  set base := b₀ * (1 + ε) ^ (-(j.val : ℤ))
  set c := (1 + ε) ^ k
  have hbase_pos : 0 < base := mul_pos hb₀ (zpow_pos (by linarith) _)
  have hc_gt1 : 1 < c := by linarith
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc_gt1
  have hlog3_le : Real.log 3 ≤ Real.log c := Real.log_le_log (by norm_num) hc3
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hT_pos : 0 < T := lt_of_lt_of_le hv hlo
  have hst_eq : ∀ m : ℤ, stageThreshold b₀ ε k j m = base * c ^ m := fun m ↦ by
    unfold stageThreshold
    dsimp only [base, c]
    rw [sub_eq_add_neg, zpow_add₀ (by linarith : (1 + ε) ≠ 0), zpow_mul, zpow_natCast]
    ring
  set i : ℤ := ⌈Real.log (T / base) / Real.log c⌉
  have hi_ge : Real.log (T / base) / Real.log c ≤ (i : ℝ) := Int.le_ceil _
  have hi_lt : (i : ℝ) - 1 < Real.log (T / base) / Real.log c := by
    have := Int.ceil_lt_add_one (Real.log (T / base) / Real.log c)
    linarith
  have hT_le : T ≤ stageThreshold b₀ ε k j i := by
    rw [hst_eq]
    have hmul := (div_le_iff₀ hlogc_pos).mp hi_ge
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by positivity), mul_comm (i : ℝ),
      ← Real.rpow_def_of_pos (by linarith : 0 < c), Real.rpow_intCast] at hexp
    rw [mul_comm]; exact (div_le_iff₀ hbase_pos).mp hexp
  have hT_gt : stageThreshold b₀ ε k j (i - 1) < T := by
    rw [hst_eq]
    have hmul := (lt_div_iff₀ hlogc_pos).mp hi_lt
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (by positivity), ← Int.cast_one, ← Int.cast_sub, mul_comm ((i - 1 : ℤ) : ℝ),
      ← Real.rpow_def_of_pos (by linarith : 0 < c), Real.rpow_intCast] at hexp
    rw [mul_comm]; exact (lt_div_iff₀ hbase_pos).mp hexp
  -- Show `i ∈ activeStageSet s b₀ ε k j`.
  set i0 : ℤ := ⌊Real.log (dist s v / base) / Real.log c⌋
  set span : ℕ := ⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 4
  have hi0_le_i : i0 ≤ i := by
    have hlog_le : Real.log (dist s v / base) / Real.log c ≤ Real.log (T / base) / Real.log c :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hlo hbase_pos.le))
        hlogc_pos.le
    have h1 : (i0 : ℝ) ≤ (i : ℝ) := (Int.floor_le _).trans (hlog_le.trans hi_ge)
    exact_mod_cast h1
  have hi_le_hi : i ≤ i0 + (span : ℤ) := by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨s⟩
    have hlog_2n_nn : 0 ≤ Real.log (2 * (Fintype.card V : ℝ)) :=
      Real.log_nonneg (by
        have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast Fintype.card_pos_iff.mpr ⟨s⟩
        linarith)
    have hlog_hi : Real.log (T / base) ≤
        Real.log (2 * (Fintype.card V : ℝ)) + Real.log (dist s v / base) := by
      have h1 : T / base ≤ 2 * (Fintype.card V : ℝ) * (dist s v / base) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hhi hbase_pos.le
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by positivity) (by positivity)] at h2
      exact h2
    have hdiv_le : Real.log (2 * (Fintype.card V : ℝ)) / Real.log c ≤
        Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3 :=
      div_le_div_of_nonneg_left hlog_2n_nn hlog3_pos hlog3_le
    have hceil_le : Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3 ≤
        (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ : ℝ) := Nat.le_ceil _
    have hfl_lt : Real.log (dist s v / base) / Real.log c < (i0 : ℝ) + 1 := Int.lt_floor_add_one _
    have hi_real : (i : ℝ) < (i0 : ℝ) + (span : ℝ) := by
      have h1 : Real.log (T / base) / Real.log c ≤
          Real.log (2 * (Fintype.card V : ℝ)) / Real.log c +
            Real.log (dist s v / base) / Real.log c := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hlog_hi hlogc_pos.le
      dsimp only [span]; push_cast; linarith
    have hi_int : (i : ℝ) < ((i0 + (span : ℤ) : ℤ) : ℝ) := by push_cast; exact hi_real
    exact le_of_lt (by exact_mod_cast hi_int)
  refine ⟨i, ?_, hT_gt, hT_le⟩
  unfold activeStageSet
  exact Finset.mem_biUnion.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, Finset.mem_Icc.mpr ⟨hi0_le_i, hi_le_hi⟩⟩

/-- Key random-shift per-number bound for `Lemma \ref{lem:loss}` (`main.tex:546-594`):
for any `T > 0`, `b₀ > 0`, `ε > 0`, `p ≥ 1`, and `k = lossK p ε`, letting `i(j)` be the unique
stage with `λ(j, i(j) - 1) < T ≤ λ(j, i(j))`, we have
`(1 / k) * ∑ j : Fin k, (T + 3 * λ(j, i(j) - 1)) ^ p ≤ (1 + ε) * T ^ p`. -/
theorem randomShift_perValue_bound {b₀ ε p T : ℝ} (hb₀ : 0 < b₀) (hε : 0 < ε) (hp : 1 ≤ p)
    (hT : 0 < T) (iOf : Fin (lossK p ε) → ℤ)
    (hi_lt : ∀ j, stageThreshold b₀ ε (lossK p ε) j (iOf j - 1) < T) :
    (∑ j : Fin (lossK p ε),
      (T + 3 * stageThreshold b₀ ε (lossK p ε) j (iOf j - 1)) ^ p) / (lossK p ε : ℝ) ≤
      (1 + ε) * T ^ p := by
  let k := lossK p ε
  have hk_pos : 0 < k := lossK_pos p ε
  have h1ε_gt1 : 1 < 1 + ε := by linarith
  have hlog1ε_pos : 0 < Real.log (1 + ε) := Real.log_pos h1ε_gt1
  -- Write `b₀ * (1 + ε)^δ ≤ T < b₀ * (1 + ε)^(δ + 1)` with `δ : ℤ`.
  set δ : ℤ := ⌊Real.log (T / b₀) / Real.log (1 + ε)⌋
  have hδ_le : b₀ * (1 + ε) ^ δ ≤ T := by
    have h1 : (δ : ℝ) ≤ Real.log (T / b₀) / Real.log (1 + ε) := Int.floor_le _
    have hmul := (le_div_iff₀ hlog1ε_pos).mp h1
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by positivity), mul_comm (δ : ℝ),
      ← Real.rpow_def_of_pos (by linarith : 0 < 1 + ε), Real.rpow_intCast] at hexp
    rw [mul_comm]; exact (le_div_iff₀ hb₀).mp hexp
  have hδ_lt : T < b₀ * (1 + ε) ^ (δ + 1) := by
    have h1 : Real.log (T / b₀) / Real.log (1 + ε) < (δ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := (div_lt_iff₀ hlog1ε_pos).mp h1
    have hexp := Real.exp_lt_exp.mpr hmul
    have hcast : ((δ : ℝ) + 1) = ((δ + 1 : ℤ) : ℝ) := by push_cast; rfl
    rw [Real.exp_log (by positivity), hcast, mul_comm ((δ + 1 : ℤ) : ℝ),
      ← Real.rpow_def_of_pos (by linarith : 0 < 1 + ε), Real.rpow_intCast] at hexp
    rw [mul_comm]; exact (div_lt_iff₀ hb₀).mp hexp
  -- Define the bijection `π : Fin k ≃ Fin k` by `π j = ((δ + j) mod k)`.
  let modK (z : ℤ) : Fin k := ⟨(z % (k : ℤ)).toNat, by
    have h1 : 0 ≤ z % (k : ℤ) := Int.emod_nonneg z (by omega)
    have h2 : z % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos z (by omega)
    omega⟩
  let π : Equiv.Perm (Fin k) :=
    { toFun := fun j ↦ modK (δ + (j.val : ℤ))
      invFun := fun r ↦ modK ((r.val : ℤ) - δ)
      left_inv := fun j ↦ by
        apply Fin.ext
        dsimp only [modK]
        have h1 : 0 ≤ (δ + (j.val : ℤ)) % (k : ℤ) := Int.emod_nonneg _ (by omega)
        have h2 : ((δ + (j.val : ℤ)) % (k : ℤ)).toNat = (δ + (j.val : ℤ)) % (k : ℤ) :=
          Int.toNat_of_nonneg h1
        have h3 : (((((δ + (j.val : ℤ)) % (k : ℤ)).toNat : ℤ) - δ) % (k : ℤ)) =
            (j.val : ℤ) % (k : ℤ) := by
          rw [h2, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_left]
        have hjmod : (j.val : ℤ) % (k : ℤ) = (j.val : ℤ) :=
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)
        rw [h3, hjmod]
        omega
      right_inv := fun r ↦ by
        apply Fin.ext
        dsimp only [modK]
        have h1 : 0 ≤ ((r.val : ℤ) - δ) % (k : ℤ) := Int.emod_nonneg _ (by omega)
        have h2 : (((r.val : ℤ) - δ) % (k : ℤ)).toNat = ((r.val : ℤ) - δ) % (k : ℤ) :=
          Int.toNat_of_nonneg h1
        have h3 : (δ + ((((r.val : ℤ) - δ) % (k : ℤ)).toNat : ℤ)) % (k : ℤ) =
            (r.val : ℤ) % (k : ℤ) := by
          rw [h2, Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel]
        have hrmod : (r.val : ℤ) % (k : ℤ) = (r.val : ℤ) :=
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.isLt)
        rw [h3, hrmod]
        omega }
  -- For every `j`, `λ(j, iOf j - 1) ≤ T * (1 + ε)^(-(π j))`.
  have hlam_le : ∀ j : Fin k,
      stageThreshold b₀ ε k j (iOf j - 1) ≤ T * (1 + ε) ^ (-((π j).val : ℤ)) := fun j ↦ by
    set m : ℤ := (k : ℤ) * (iOf j - 1) - (j.val : ℤ)
    have hm_lt : m < δ + 1 := by
      have h1 : b₀ * (1 + ε) ^ m < b₀ * (1 + ε) ^ (δ + 1) := by
        have := (hi_lt j).trans hδ_lt
        simpa only [stageThreshold, m] using this
      have h2 : (1 + ε) ^ m < (1 + ε) ^ (δ + 1) := lt_of_mul_lt_mul_left h1 hb₀.le
      by_contra hge
      push Not at hge
      exact not_le.mpr h2 (zpow_le_zpow_right₀ h1ε_gt1.le hge)
    have hm_le_δ : m ≤ δ := by omega
    have hrem : (δ - m) % (k : ℤ) = ((π j).val : ℤ) := by
      have h1 : 0 ≤ (δ + (j.val : ℤ)) % (k : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : (((π j).val : ℤ)) = (δ + (j.val : ℤ)) % (k : ℤ) := by
        dsimp only [π, modK]; exact Int.toNat_of_nonneg h1
      rw [h2]
      have hdiff : δ - m = (δ + (j.val : ℤ)) - (k : ℤ) * (iOf j - 1) := by dsimp [m]; ring
      rw [hdiff, Int.sub_mul_emod_self_left]
    have hπ_le : ((π j).val : ℤ) ≤ δ - m := by
      rw [← hrem]
      set d : ℕ := (δ - m).toNat
      have hd : (d : ℤ) = δ - m := Int.toNat_of_nonneg (by omega)
      rw [← hd, ← Int.natCast_emod]
      exact_mod_cast Nat.mod_le d k
    have hm_le : m ≤ δ - ((π j).val : ℤ) := by omega
    calc stageThreshold b₀ ε k j (iOf j - 1)
        = b₀ * (1 + ε) ^ m := by unfold stageThreshold; rfl
      _ ≤ b₀ * (1 + ε) ^ (δ - ((π j).val : ℤ)) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ h1ε_gt1.le hm_le) hb₀.le
      _ = (b₀ * (1 + ε) ^ δ) * (1 + ε) ^ (-((π j).val : ℤ)) := by
          rw [sub_eq_add_neg, zpow_add₀ (by linarith : (1 + ε) ≠ 0), mul_assoc]
      _ ≤ T * (1 + ε) ^ (-((π j).val : ℤ)) :=
          mul_le_mul_of_nonneg_right hδ_le (zpow_nonneg (by linarith) _)
  -- Raise to power `p` and average via bijection `π`.
  have hsum_le : ∑ j : Fin k, (T + 3 * stageThreshold b₀ ε k j (iOf j - 1)) ^ p ≤
      T ^ p * ∑ j' : Fin k, (1 + 3 * (1 + ε) ^ (-(j'.val : ℤ))) ^ p := by
    rw [← Equiv.sum_comp π (fun j' : Fin k ↦ (1 + 3 * (1 + ε) ^ (-(j'.val : ℤ))) ^ p),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnn : 0 ≤ T + 3 * stageThreshold b₀ ε k j (iOf j - 1) := by
      linarith [stageThreshold_pos hb₀ hε j (iOf j - 1)]
    have hbase : T + 3 * stageThreshold b₀ ε k j (iOf j - 1) ≤
        T * (1 + 3 * (1 + ε) ^ (-((π j).val : ℤ))) := by
      linarith [hlam_le j]
    calc (T + 3 * stageThreshold b₀ ε k j (iOf j - 1)) ^ p
        ≤ (T * (1 + 3 * (1 + ε) ^ (-((π j).val : ℤ)))) ^ p :=
          Real.rpow_le_rpow hnn hbase (by linarith)
      _ = T ^ p * (1 + 3 * (1 + ε) ^ (-((π j).val : ℤ))) ^ p :=
          Real.mul_rpow hT.le (by positivity)
  calc (∑ j : Fin k, (T + 3 * stageThreshold b₀ ε k j (iOf j - 1)) ^ p) / (k : ℝ)
      ≤ (T ^ p * ∑ j' : Fin k, (1 + 3 * (1 + ε) ^ (-(j'.val : ℤ))) ^ p) / (k : ℝ) :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = T ^ p * ((∑ j' : Fin k, (1 + 3 * (1 + ε) ^ (-(j'.val : ℤ))) ^ p) / (k : ℝ)) := by ring
    _ ≤ T ^ p * (1 + ε) :=
        mul_le_mul_of_nonneg_left (lossK_avg_bound hp hε) (Real.rpow_nonneg hT.le p)
    _ = (1 + ε) * T ^ p := by ring

/-- **Lemma `lem:loss` (`main.tex:540-595`)**: For any route `σ : Route V s`, `1 ≤ p < ∞`, and
`ε > 0`, letting `k = lossK p.toReal ε = O_p(1 + ε⁻²)`, the family of prefix-subtour routes
`σ' : Fin k → Route V s` (concatenating `Opt^{λ_i}` with returns to `s`) satisfies
`(1 / k) * ∑ j, (lpCost p (σ' j)) ^ p.toReal ≤ (1 + ε) * (lpCost p σ) ^ p.toReal`. -/
theorem lemma_loss_expectation {s : V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) (σ : Route V s) :
    let k := lossK p.toReal ε
    ∃ σ' : Fin k → Route V s,
      (∑ j : Fin k, (lpCost p (σ' j)) ^ p.toReal) / (k : ℝ) ≤
        (1 + ε) * (lpCost p σ) ^ p.toReal := by
  classical
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp_top Fact.out
  have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
  let k := lossK p.toReal ε
  have hc3 : 3 ≤ (1 + ε) ^ k := three_le_one_add_pow_lossK hε
  by_cases hpos : ∃ v : V, 0 < dist s v
  · -- Non-degenerate case: choose `b₀ = 1` (works uniformly with `activeStageSet`!)
    set b₀ : ℝ := 1
    have hb₀ : (0 : ℝ) < b₀ := zero_lt_one
    -- For each shift `j`, build `σ' j` by concatenating prefix subtours over `activeStageSet`.
    let stages : Fin k → List ℤ := fun j ↦ (activeStageSet s b₀ ε k j).sort (· ≤ ·)
    let countBy (j : Fin k) (i : ℤ) : ℕ :=
      (Finset.univ.filter fun a : Fin (Fintype.card V) ↦
        stepTime σ a ≤ stageThreshold b₀ ε k j i).card
    have hcount_le : ∀ j i, countBy j i ≤ Fintype.card V := fun j i ↦
      (Finset.card_filter_le _ _).trans (by simp)
    let subtours (j : Fin k) : List (List V) :=
      zeroClusterWalk s ::
        (stages j).map fun i ↦ routePrefixClosedWalk σ (countBy j i) (hcount_le j i)
    have hall : ∀ (j : Fin k), ∀ u ∈ subtours j, u.head? = some s ∧ u.getLast? = some s := by
      intro j u hu
      rcases List.mem_cons.mp hu with rfl | hm
      · exact ⟨(zeroClusterWalk_spec s).1, (zeroClusterWalk_spec s).2.1⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
        have hs := routePrefixClosedWalk_spec σ (countBy j i) (hcount_le j i)
        exact ⟨hs.1, hs.2.1⟩
    let σ' : Fin k → Route V s := fun j ↦
      shortcutWalk (joinClosedWalks s (subtours j))
        (joinClosedWalks_head s (subtours j) fun u hu ↦ (hall j u hu).1)
    refine ⟨σ', ?_⟩
    -- Rewrite in terms of `stepTime` and bound per rank `a : Fin n`.
    have hcost_eq : ∀ j : Fin k,
        (lpCost p (σ' j)) ^ p.toReal =
          ∑ a : Fin (Fintype.card V), (stepTime (σ' j) a) ^ p.toReal := by
      intro j
      rw [lpCost_rpow_eq_sum hp0, sum_visitTime_eq_sum_stepTime _ (fun x ↦ x ^ p.toReal)]
    have hσ_eq : (lpCost p σ) ^ p.toReal =
        ∑ a : Fin (Fintype.card V), (stepTime σ a) ^ p.toReal := by
      rw [lpCost_rpow_eq_sum hp0, sum_visitTime_eq_sum_stepTime _ (fun x ↦ x ^ p.toReal)]
    simp_rw [hcost_eq]
    rw [Finset.sum_comm, Finset.sum_div, hσ_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rcases (stepTime_nonneg σ a).eq_or_lt with hst0 | hst_pos
    · -- `stepTime σ a = 0`: `zeroClusterWalk s` covers `≥ a + 1` vertices at cost `0`.
      have hzero_le : ∀ j : Fin k, stepTime (σ' j) a = 0 := by
        intro j
        have hsub : (Finset.univ.image fun b : Fin (a.val + 1) ↦ σ.order ⟨b.val, by omega⟩) ⊆
            (zeroClusterWalk s).toFinset := by
          intro v hv
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
          have hd0 : dist s (σ.order ⟨b.val, by omega⟩) = 0 := by
            have h1 := dist_start_le_stepTime σ ⟨b.val, by omega⟩
            have h2 := stepTime_mono σ
              (Fin.le_def.mpr (show (⟨b.val, by omega⟩ : Fin (Fintype.card V)).val ≤ a.val by
                dsimp; omega))
            linarith [dist_nonneg (x := s) (y := σ.order ⟨b.val, by omega⟩)]
          exact List.mem_toFinset.mpr ((zeroClusterWalk_spec s).2.2.1 _ hd0)
        have hcard : a.val + 1 ≤ (zeroClusterWalk s).toFinset.card := by
          have hinj : Function.Injective (fun b : Fin (a.val + 1) ↦ σ.order ⟨b.val, by omega⟩) :=
            fun x y hxy ↦ Fin.ext (by simpa using congrArg Fin.val (σ.order.injective hxy))
          calc a.val + 1 = (Finset.univ.image fun b : Fin (a.val + 1) ↦
                  σ.order ⟨b.val, by omega⟩).card := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
            _ ≤ _ := Finset.card_le_card hsub
        have hzc_all : ∀ u ∈ [zeroClusterWalk s], u.head? = some s ∧ u.getLast? = some s := by
          intro u hu; simp only [List.mem_singleton] at hu; subst hu
          exact ⟨(zeroClusterWalk_spec s).1, (zeroClusterWalk_spec s).2.1⟩
        obtain ⟨suf, hsuf, hlen⟩ := walkLen_joinClosedWalks_take_prefix s [zeroClusterWalk s]
          ((stages j).map fun i ↦ routePrefixClosedWalk σ (countBy j i) (hcount_le j i))
          hzc_all (fun u hu ↦ hall j u (List.mem_cons_of_mem _ hu))
        have hcard_j : a.val + 1 ≤ (joinClosedWalks s [zeroClusterWalk s]).toFinset.card := by
          refine hcard.trans (Finset.card_le_card fun v hv ↦ List.mem_toFinset.mpr ?_)
          exact mem_joinClosedWalks_of_mem s [zeroClusterWalk s] hzc_all
            List.mem_cons_self (List.mem_toFinset.mp hv)
        have hle := stepTime_shortcutWalk_le_of_prefix_card
          (joinClosedWalks_head s (subtours j) fun u hu ↦ (hall j u hu).1)
          hsuf hcard_j a (Nat.lt_succ_self a.val)
        rw [hlen] at hle
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          (zeroClusterWalk_spec s).2.2.2] at hle
        exact le_antisymm hle (stepTime_nonneg _ _)
      simp [hzero_le, ← hst0, Real.zero_rpow hp0.ne']
    · -- `stepTime σ a > 0`: for every `j`, find the unique active stage `iOf j`.
      obtain ⟨v, hv_pos, hlo, hhi⟩ := exists_dist_sandwich_stepTime σ a hst_pos
      have hex_i : ∀ j : Fin k, ∃ i ∈ activeStageSet s b₀ ε k j,
          stageThreshold b₀ ε k j (i - 1) < stepTime σ a ∧
          stepTime σ a ≤ stageThreshold b₀ ε k j i := fun j ↦
        exists_stage_mem_activeStageSet hb₀ hε hc3 j hv_pos hlo hhi
      let iOf : Fin k → ℤ := fun j ↦ (hex_i j).choose
      have hi_mem : ∀ j, iOf j ∈ activeStageSet s b₀ ε k j := fun j ↦ (hex_i j).choose_spec.1
      have hi_gt : ∀ j, stageThreshold b₀ ε k j (iOf j - 1) < stepTime σ a :=
        fun j ↦ (hex_i j).choose_spec.2.1
      have hi_le : ∀ j, stepTime σ a ≤ stageThreshold b₀ ε k j (iOf j) :=
        fun j ↦ (hex_i j).choose_spec.2.2
      -- Bound `stepTime (σ' j) a ≤ stepTime σ a + 3 * λ(j, iOf j - 1)` for every `j`.
      have hst_bound : ∀ j : Fin k,
          stepTime (σ' j) a ≤
            stepTime σ a + 3 * stageThreshold b₀ ε k j (iOf j - 1) := by
        intro j
        -- Find the position of `iOf j` in `stages j`.
        have hmem_st : iOf j ∈ stages j := (Finset.mem_sort (· ≤ ·)).mpr (hi_mem j)
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_st
        have hst_lt : (stages j).Pairwise (· < ·) :=
          ((Finset.pairwise_sort (activeStageSet s b₀ ε k j) (· ≤ ·)).and
            (Finset.sort_nodup (activeStageSet s b₀ ε k j) (· ≤ ·))).imp fun h ↦
              lt_of_le_of_ne h.1 h.2
        -- Split `subtours j = wsPref ++ [wI] ++ wsSuf`.
        set wI := routePrefixClosedWalk σ (countBy j (iOf j)) (hcount_le j (iOf j))
        set mapped := (stages j).map fun i ↦ routePrefixClosedWalk σ (countBy j i) (hcount_le j i)
        set wsPref := zeroClusterWalk s :: mapped.take idx
        set wsSuf := mapped.drop (idx + 1)
        have hsub_split : subtours j = (wsPref ++ [wI]) ++ wsSuf := by
          have hmlen : mapped.length = (stages j).length := List.length_map _
          have hmget : mapped[idx]'(by omega) = wI := by
            simp [mapped, wI, hidx_eq]
          have h1 := List.take_append_drop idx mapped
          have h2 : mapped.drop idx = mapped[idx]'(by omega) :: mapped.drop (idx + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [h2, hmget] at h1
          simp only [subtours, wsPref, wsSuf, List.cons_append, List.append_assoc]
          congr 1; exact h1.symm
        have hpref_all : ∀ u ∈ wsPref, u.head? = some s ∧ u.getLast? = some s := fun u hu ↦
          hall j u (hsub_split ▸ List.mem_append_left _ (List.mem_append_left _ hu))
        have hwI_all : wI.head? = some s ∧ wI.getLast? = some s :=
          hall j wI (hsub_split ▸
            List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
        have hsuf_all : ∀ u ∈ wsSuf, u.head? = some s ∧ u.getLast? = some s := fun u hu ↦
          hall j u (hsub_split ▸ List.mem_append_right _ hu)
        -- Geometric bound on `(wsPref.map walkLen).sum ≤ 3 * λ(j, iOf j - 1)`.
        have hpref_sum_le : (wsPref.map walkLen).sum ≤
            3 * stageThreshold b₀ ε k j (iOf j - 1) := by
          rw [List.map_cons, List.sum_cons, (zeroClusterWalk_spec s).2.2.2, zero_add]
          have htake_eq : mapped.take idx =
              ((stages j).take idx).map fun i ↦
                routePrefixClosedWalk σ (countBy j i) (hcount_le j i) := by
            simp [mapped, List.map_take]
          rw [htake_eq, List.map_map]
          have hlt_take : ∀ m ∈ (stages j).take idx, m ≤ iOf j - 1 := by
            intro m hm
            obtain ⟨t, ht_lt, ht_eq⟩ := List.getElem_of_mem hm
            rw [List.length_take, min_eq_left hidx_lt.le] at ht_lt
            rw [List.getElem_take] at ht_eq
            have hlt_m : (stages j)[t]'(by omega) < (stages j)[idx]'hidx_lt :=
              List.pairwise_iff_getElem.mp hst_lt t idx (by omega) hidx_lt ht_lt
            rw [ht_eq, hidx_eq] at hlt_m
            omega
          -- Bound each term by `2 * λ(j, m)` and sum over distinct integers `≤ iOf j - 1`.
          have hterm_le : ∀ m ∈ (stages j).take idx,
              walkLen (routePrefixClosedWalk σ (countBy j m) (hcount_le j m)) ≤
                2 * stageThreshold b₀ ε k j m := by
            intro m _
            have hsp := routePrefixClosedWalk_spec σ (countBy j m) (hcount_le j m)
            by_cases hc0 : countBy j m = 0
            · rw [hsp.2.2.2 hc0]; linarith [stageThreshold_pos hb₀ hε j m]
            · have hcpos : 0 < countBy j m := Nat.pos_of_ne_zero hc0
              have hstep_le : stepTime σ ⟨countBy j m - 1, by
                  have := hcount_le j m; omega⟩ ≤ stageThreshold b₀ ε k j m := by
                by_contra hgt
                push Not at hgt
                let imgSet : Finset (Fin (Fintype.card V)) :=
                  Finset.univ.image (fun t : Fin (countBy j m - 1) ↦
                    (⟨t.val, by have := hcount_le j m; omega⟩ : Fin (Fintype.card V)))
                have hsub_f : (Finset.univ.filter fun b : Fin (Fintype.card V) ↦
                    stepTime σ b ≤ stageThreshold b₀ ε k j m) ⊆ imgSet := by
                  intro b hb
                  have hble := (Finset.mem_filter.mp hb).2
                  have hblt : b.val < countBy j m - 1 := by
                    by_contra hge; push Not at hge
                    exact not_le.mpr (lt_of_le_of_lt hble hgt)
                      (stepTime_mono σ (Fin.mk_le_mk.mpr hge))
                  exact Finset.mem_image.mpr ⟨⟨b.val, hblt⟩, Finset.mem_univ _, Fin.ext rfl⟩
                have hc1 : countBy j m ≤ imgSet.card := Finset.card_le_card hsub_f
                have hc2 : imgSet.card ≤ countBy j m - 1 :=
                  Finset.card_image_le.trans (by simp)
                omega
              linarith [hsp.2.2.1 hcpos]
          -- Sum over `t : Fin L`: `((stages j).take idx)[t] ≤ iOf j - 1 - (L - 1 - t)`.
          set L := ((stages j).take idx).length
          have hlist_sum : (((stages j).take idx).map (fun i ↦
              walkLen (routePrefixClosedWalk σ (countBy j i) (hcount_le j i)))).sum ≤
              ∑ t : Fin L, 2 * stageThreshold b₀ ε k j (iOf j - 1 - (t.val : ℤ)) := by
            have h1 : (((stages j).take idx).map (fun i ↦
                walkLen (routePrefixClosedWalk σ (countBy j i) (hcount_le j i)))).sum =
                ∑ t : Fin L, walkLen (routePrefixClosedWalk σ
                  (countBy j (((stages j).take idx)[t.val]'t.isLt))
                  (hcount_le j _)) := by
              rw [← List.sum_ofFn]
              congr 1
              refine List.ext_getElem (by simp [L]) fun i hi1 hi2 ↦ by simp
            rw [h1]
            let rev : Equiv.Perm (Fin L) := Fin.revPerm
            rw [← Equiv.sum_comp rev (fun t : Fin L ↦
              2 * stageThreshold b₀ ε k j (iOf j - 1 - (t.val : ℤ)))]
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have hmem_t : ((stages j).take idx)[t.val]'t.isLt ∈ (stages j).take idx :=
              List.getElem_mem t.isLt
            refine (hterm_le _ hmem_t).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            refine stageThreshold_mono hb₀ hε j ?_
            -- Strictly increasing integers satisfy `a[t] ≤ iOf j - 1 - (L - 1 - t)`.
            have hgap : ∀ (q : ℕ) (hq : t.val + q < L),
                ((stages j).take idx)[t.val]'t.isLt + (q : ℤ) ≤
                  ((stages j).take idx)[t.val + q]'hq := by
              intro q
              induction q with
              | zero => intro _; simp
              | succ q ih =>
                intro hq
                have hprev := ih (by omega)
                have hstep_lt : ((stages j).take idx)[t.val + q]'(by omega) <
                    ((stages j).take idx)[t.val + (q + 1)]'hq := by
                  have hpw_take : ((stages j).take idx).Pairwise (· < ·) :=
                    hst_lt.sublist (List.take_sublist _ _)
                  exact List.pairwise_iff_getElem.mp hpw_take (t.val + q) (t.val + (q + 1))
                    (by omega) hq (by omega)
                omega
            have hL_pos : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
            have hlast_le := hlt_take (((stages j).take idx)[L - 1]'(by omega))
              (List.getElem_mem (by omega))
            have hg := hgap (L - 1 - t.val) (by omega)
            have hidx_sum : t.val + (L - 1 - t.val) = L - 1 := by omega
            simp only [hidx_sum] at hg
            have hrev_val : (rev t).val = L - 1 - t.val := by
              rw [show rev t = t.rev from rfl, Fin.val_rev]; omega
            rw [hrev_val]
            omega
          -- Geometric series bound: `∑ t : Fin L, 2 * λ(j, iOf j - 1 - t) ≤ 3 * λ(j, iOf j - 1)`.
          refine hlist_sum.trans ?_
          set c := (1 + ε) ^ k
          have hc_pos : 0 < c := by linarith
          have hgeom_eq : ∀ t : Fin L,
              stageThreshold b₀ ε k j (iOf j - 1 - (t.val : ℤ)) =
                stageThreshold b₀ ε k j (iOf j - 1) * (c⁻¹ ^ t.val) := by
            intro t
            unfold stageThreshold
            dsimp only [c]
            have hexp : (k : ℤ) * (iOf j - 1 - (t.val : ℤ)) - (j.val : ℤ) =
                ((k : ℤ) * (iOf j - 1) - (j.val : ℤ)) + -((k : ℤ) * (t.val : ℤ)) := by ring
            rw [hexp, zpow_add₀ (by linarith : (1 + ε) ≠ 0), zpow_neg, zpow_mul, zpow_natCast,
              zpow_natCast, inv_pow]
            ring
          simp_rw [hgeom_eq, ← mul_assoc, ← Finset.mul_sum]
          have hgs : ∑ t : Fin L, c⁻¹ ^ t.val ≤ 3 / 2 := by
            rw [Fin.sum_univ_eq_sum_range]
            have hne : c⁻¹ ≠ 1 := ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith))
            rw [geom_sum_eq hne]
            have hden : 1 - c⁻¹ ≥ 2 / 3 := by
              have : c⁻¹ ≤ 1 / 3 := by
                rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hc3
              linarith
            have hpow_nn : 0 ≤ c⁻¹ ^ L := by positivity
            rw [show (c⁻¹ ^ L - 1) / (c⁻¹ - 1) = (1 - c⁻¹ ^ L) / (1 - c⁻¹) by
              rw [← neg_div_neg_eq]; ring_nf]
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          have hlam_nn := (stageThreshold_pos hb₀ hε j (iOf j - 1)).le
          have hmul := mul_le_mul_of_nonneg_left hgs
            (show 0 ≤ 2 * stageThreshold b₀ ε k j (iOf j - 1) by linarith)
          linarith
        -- `countBy j (iOf j) ≥ a.val + 1`, so `routePrefixOpenWalk` is a prefix of `wI`.
        have ha_le_cnt : a.val + 1 ≤ countBy j (iOf j) := by
          have hsub_a : (Finset.univ.image fun b : Fin (a.val + 1) ↦
              (⟨b.val, by omega⟩ : Fin (Fintype.card V))) ⊆
              Finset.univ.filter fun b : Fin (Fintype.card V) ↦
                stepTime σ b ≤ stageThreshold b₀ ε k j (iOf j) := by
            intro b hb
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (stepTime_mono σ (Fin.mk_le_mk.mpr (by omega))).trans (hi_le j)⟩
          have hinj : Function.Injective (fun b : Fin (a.val + 1) ↦
              (⟨b.val, by omega⟩ : Fin (Fintype.card V))) :=
            fun x y hxy ↦ Fin.ext (by simpa using congrArg Fin.val hxy)
          calc a.val + 1 = (Finset.univ.image _).card := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
            _ ≤ countBy j (iOf j) := Finset.card_le_card hsub_a
        have ha1_le : a.val + 1 ≤ Fintype.card V := Nat.succ_le_of_lt a.isLt
        have hwI_split : ∃ sufI, wI = routePrefixOpenWalk σ (a.val + 1) ha1_le ++ sufI := by
          have hcnt_ne : countBy j (iOf j) ≠ 0 := by omega
          have hdef : wI =
              routePrefixOpenWalk σ (countBy j (iOf j)) (hcount_le j (iOf j)) ++ [s] := by
            simp [wI, routePrefixClosedWalk, routePrefixOpenWalk, hcnt_ne]
          have htake_open : (routePrefixOpenWalk σ (countBy j (iOf j)) (hcount_le j (iOf j))).take
              (a.val + 1) = routePrefixOpenWalk σ (a.val + 1) ha1_le := by
            refine List.ext_getElem (by simp [routePrefixOpenWalk]; omega) fun t ht1 ht2 ↦ by
              simp [routePrefixOpenWalk]
          refine ⟨(routePrefixOpenWalk σ (countBy j (iOf j)) (hcount_le j (iOf j))).drop (a.val + 1)
            ++ [s], ?_⟩
          rw [hdef, ← List.append_assoc, ← htake_open, List.take_append_drop]
        obtain ⟨sufI, hwI_eq⟩ := hwI_split
        obtain ⟨sufOuter, houter_eq, _⟩ := walkLen_joinClosedWalks_take_prefix s (wsPref ++ [wI])
          wsSuf (fun u hu ↦ by
            rcases List.mem_append.mp hu with h1 | h2
            · exact hpref_all u h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hwI_all) hsuf_all
        obtain ⟨tailI, hinner_eq, hlen_inner⟩ := exists_prefix_joinClosedWalks_append wsPref wI
          (routePrefixOpenWalk σ (a.val + 1) ha1_le) sufI hpref_all hwI_all
          (routePrefixOpenWalk_head σ (Nat.succ_pos _) ha1_le) hwI_eq
        have hfull_split : joinClosedWalks s (subtours j) =
            ((joinClosedWalks s wsPref).dropLast ++ routePrefixOpenWalk σ (a.val + 1) ha1_le) ++
              (tailI ++ sufOuter) := by
          rw [hsub_split, houter_eq, hinner_eq, List.append_assoc]
        have hcard_pre : a.val + 1 ≤
            ((joinClosedWalks s wsPref).dropLast ++
              routePrefixOpenWalk σ (a.val + 1) ha1_le).toFinset.card := by
          calc a.val + 1 = (routePrefixOpenWalk σ (a.val + 1) ha1_le).toFinset.card :=
                (routePrefixOpenWalk_card σ ha1_le).symm
            _ ≤ _ := Finset.card_le_card fun v hv ↦
                List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hv))
        have hstep_le := stepTime_shortcutWalk_le_of_prefix_card
          (joinClosedWalks_head s (subtours j) fun u hu ↦ (hall j u hu).1)
          hfull_split hcard_pre a (Nat.lt_succ_self a.val)
        rw [hlen_inner, routePrefixOpenWalk_walkLen σ (Nat.succ_pos _) ha1_le] at hstep_le
        have ha_eq : (⟨a.val + 1 - 1, by omega⟩ : Fin (Fintype.card V)) = a := Fin.ext (by simp)
        rw [ha_eq] at hstep_le
        linarith
      -- Apply `randomShift_perValue_bound` to `stepTime σ a`.
      have hsum_le : ∑ j : Fin k, (stepTime (σ' j) a) ^ p.toReal ≤
          ∑ j : Fin k, (stepTime σ a + 3 * stageThreshold b₀ ε k j (iOf j - 1)) ^ p.toReal :=
        Finset.sum_le_sum fun j _ ↦
          Real.rpow_le_rpow (stepTime_nonneg _ _) (hst_bound j) hp0.le
      exact (div_le_div_of_nonneg_right hsum_le (by positivity)).trans
        (randomShift_perValue_bound hb₀ hε hp1 hst_pos iOf hi_gt)
  · -- Degenerate case: all distances from `s` are `0`, so `σ' := fun _ ↦ σ` trivially works.
    refine ⟨fun _ ↦ σ, ?_⟩
    have hzero : ∀ v : V, dist s v = 0 := fun v ↦ by
      by_contra hne; exact hpos ⟨v, lt_of_le_of_ne dist_nonneg (Ne.symm hne)⟩
    have hcost0 : lpCost p σ = 0 := by
      have hr : (lpCost p σ) ^ p.toReal = 0 := by
        rw [lpCost_rpow_eq_sum hp0]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hvt0 : visitTime σ v = 0 := by
          rw [visitTime_eq_stepTime_symm, stepTime_eq_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have htri := dist_triangle (σ.order ⟨j.val, by omega⟩) s (σ.order ⟨j.val + 1, by omega⟩)
          rw [dist_comm _ s, hzero, hzero, add_zero] at htri
          exact le_antisymm htri dist_nonneg
        rw [hvt0, Real.zero_rpow hp0.ne']
      exact (Real.rpow_eq_zero (lpCost_nonneg p σ) hp0.ne').mp hr
    simp [hcost0, Real.zero_rpow hp0.ne']

end LemmaLoss

end Papers.arxiv_2107_10454
