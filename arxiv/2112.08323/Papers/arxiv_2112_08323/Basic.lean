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

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Papers.arxiv_2112_08323.Operators

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Basic Properties of Discrete Weighted Hardy Spaces on Rooted Trees

This module formalizes Section 3 (`Basic Properties`) of P. Muthukumar, Ajay K. Sharma, and Vivek
Kumar, *Weighted composition operators between weighted Hardy spaces on rooted trees*
(`arXiv:2112.08323v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_08323.levelMean_le_of_le`, `Papers.arxiv_2112_08323.hardyNorm_le_of_le`,
  `Papers.arxiv_2112_08323.memWeightedTreeHardy_of_le`: monotonicity of level means, norms, and
  membership across $0 < p \le q \le \infty$.
* `Papers.arxiv_2112_08323.exists_memWeightedTreeHardy_not_mem_of_not_bddAbove`,
  `Papers.arxiv_2112_08323.memWeightedTreeHardy_of_lt_of_not_bddAbove`,
  `Papers.arxiv_2112_08323.memWeightedTreeHardy_iff_top_of_bddAbove`: strict inclusion
  $\mathbb{T}_{\sigma,q} \subsetneq \mathbb{T}_{\sigma,p}$ when $\sup_n c_n = \infty$ vs. collapse
  $\mathbb{T}_{\sigma,p} = \mathbb{T}_{\sigma,\infty}$ when $\sup_n c_n < \infty$.
* `Papers.arxiv_2112_08323.weightMulLinearIsometryEquiv`: canonical linear isometric equivalence
  $\mathbb{T}_{\sigma,p} \simeq_{\mathrm{li}} \mathbb{T}_p$ ($f \mapsto \sigma f$) for
  $1 \le p \le \infty$ complementing the Banach-space instances `instNormedAddCommGroup`,
  `instNormedSpace`, and `instCompleteSpace`.
* `Papers.arxiv_2112_08323.norm_apply_pointIndicator_eq`,
  `Papers.arxiv_2112_08323.exists_ne_zero_norm_apply_eq`: sharpness of the pointwise growth
  estimate attained by characteristic functions $\chi_x$.
* `Papers.arxiv_2112_08323.evalCLM`, `Papers.arxiv_2112_08323.norm_evalCLM`: continuous linear
  point evaluation $ev_x : \mathbb{T}_{\sigma,p} \toL[\mathbb{C}] \mathbb{C}$ ($0 < p \le \infty$)
  and its operator norm $c_{|x|}^{1/p} / \sigma(x)$ ($1 \le p \le \infty$).
* `Papers.arxiv_2112_08323.IsFunctionalBanachSpace`,
  `Papers.arxiv_2112_08323.isFunctionalBanachSpace_weightedTreeHardy`: functional Banach-space
  structure on $\mathbb{T}_{\sigma,p}$ for $1 \le p \le \infty$.
* `Papers.arxiv_2112_08323.treeHardy_subset_weightedTreeHardy_iff`,
  `Papers.arxiv_2112_08323.weightedTreeHardy_subset_treeHardy_iff`,
  `Papers.arxiv_2112_08323.treeHardy_eq_weightedTreeHardy_iff`,
  `Papers.arxiv_2112_08323.hardyNorm_le_and_le_of_bounds`,
  `Papers.arxiv_2112_08323.treeHardy_subset_iff_mulMap_mapsTo`,
  `Papers.arxiv_2112_08323.weightedTreeHardy_subset_iff_inv_mulMap_mapsTo`: characterizations of
  $\mathbb{T}_p \subseteq \mathbb{T}_{\sigma,p}$, $\mathbb{T}_{\sigma,p} \subseteq \mathbb{T}_p$,
  $\mathbb{T}_p = \mathbb{T}_{\sigma,p}$ (with norm equivalence), and invariant-domain
  reformulations via $M_\sigma$ and $M_{1/\sigma}$.

## Source correspondence

* `main.tex`,  (lines 369–511), including
   (lines 371–377) and  (lines 397–403).

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_08323

/-! ### Exponent monotonicity and inclusion properties -/

/-- Level $p$-means are monotone increasing in the exponent $p$: for $0 < p \le q < \infty$,
$M_{\sigma,p}(n, f) \le M_{\sigma,q}(n, f)$. -/
theorem levelMean_le_of_le {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (n : ℕ) (f : V → ℂ) :
    levelMean T o σ p n f ≤ levelMean T o σ q n f := by
  have hq : 0 < q := hp.trans_le hpq
  by_cases hne : (levelSphere T o n).Nonempty
  · have hc_pos : 0 < (levelCard T o n : ℝ) := by
      rw [levelCard_def]
      exact_mod_cast Finset.card_pos.mpr hne
    have hw_nn : ∀ x ∈ levelSphere T o n, (0 : ℝ) ≤ 1 / (levelCard T o n : ℝ) :=
      fun _ _ ↦ by positivity
    have hw_sum : ∑ _x ∈ levelSphere T o n, (1 / (levelCard T o n : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← levelCard_def, mul_one_div_cancel hc_pos.ne']
    have hz_nn : ∀ x ∈ levelSphere T o n, 0 ≤ σ x ^ p * ‖f x‖ ^ p := fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (hσ.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hr : 1 ≤ q / p := (one_le_div hp).mpr hpq
    have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow (levelSphere T o n)
      (fun _ ↦ 1 / (levelCard T o n : ℝ)) (fun x ↦ σ x ^ p * ‖f x‖ ^ p) hw_nn hw_sum hz_nn hr
    rw [← Finset.mul_sum, ← levelMean_rpow T o hσ hp n f,
      ← Real.rpow_mul (levelMean_nonneg T o hσ p n f), mul_div_cancel₀ _ hp.ne'] at hjensen
    have hrhs : (∑ x ∈ levelSphere T o n,
        1 / (levelCard T o n : ℝ) * (σ x ^ p * ‖f x‖ ^ p) ^ (q / p)) =
          levelMean T o σ q n f ^ q := by
      rw [← Finset.mul_sum, levelMean_rpow T o hσ hq n f]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (hσ.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (hσ.nonneg x), ← Real.rpow_mul (norm_nonneg (f x)),
        mul_div_cancel₀ _ hp.ne']
    rw [hrhs] at hjensen
    have hlhs_nn : 0 ≤ levelMean T o σ p n f ^ q :=
      Real.rpow_nonneg (levelMean_nonneg T o hσ p n f) _
    calc
      levelMean T o σ p n f = (levelMean T o σ p n f ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul (levelMean_nonneg T o hσ p n f), mul_one_div_cancel hq.ne',
          Real.rpow_one]
      _ ≤ (levelMean T o σ q n f ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow hlhs_nn hjensen (by positivity)
      _ = levelMean T o σ q n f := by
        rw [← Real.rpow_mul (levelMean_nonneg T o hσ q n f), mul_one_div_cancel hq.ne',
          Real.rpow_one]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [levelMean_def, levelMean_def, hne]
    simp [Real.zero_rpow (inv_ne_zero hp.ne'), Real.zero_rpow (inv_ne_zero hq.ne')]

private theorem levelMean_le_hardyNorm_top {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ} (hp : 0 < p) (n : ℕ) {f : V → ℂ}
    (hf : MemWeightedTreeHardy T o σ ∞ f) :
    levelMean T o σ p n f ≤ hardyNorm T o σ ∞ f := by
  have hb : BddAbove (Set.range fun x : V ↦ σ x * ‖f x‖) :=
    (memWeightedTreeHardy_top_iff T o σ).mp hf
  have hM_nn : 0 ≤ hardyNorm T o σ ∞ f := by
    rw [hardyNorm_top]
    exact (mul_nonneg (hσ.nonneg o) (norm_nonneg (f o))).trans (le_ciSup hb o)
  by_cases hne : (levelSphere T o n).Nonempty
  · have hc_pos : 0 < (levelCard T o n : ℝ) := by
      rw [levelCard_def]
      exact_mod_cast Finset.card_pos.mpr hne
    have hsum_le : ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p ≤
        (levelCard T o n : ℝ) * hardyNorm T o σ ∞ f ^ p := by
      calc
        ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p
          ≤ ∑ _x ∈ levelSphere T o n, hardyNorm T o σ ∞ f ^ p := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [← Real.mul_rpow (hσ.nonneg x) (norm_nonneg (f x))]
            refine Real.rpow_le_rpow (mul_nonneg (hσ.nonneg x) (norm_nonneg (f x))) ?_ hp.le
            rw [hardyNorm_top]
            exact le_ciSup hb x
        _ = (levelCard T o n : ℝ) * hardyNorm T o σ ∞ f ^ p := by
          rw [Finset.sum_const, nsmul_eq_mul, ← levelCard_def]
    have hlhs_nn : 0 ≤ (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (hσ.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))
    rw [levelMean_def]
    calc
      ((1 / (levelCard T o n : ℝ)) * ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p) ^ (1 / p)
        ≤ ((1 / (levelCard T o n : ℝ)) *
            ((levelCard T o n : ℝ) * hardyNorm T o σ ∞ f ^ p)) ^ (1 / p) := by
          refine Real.rpow_le_rpow hlhs_nn ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = hardyNorm T o σ ∞ f := by
        rw [← mul_assoc, one_div_mul_cancel hc_pos.ne', one_mul, ← Real.rpow_mul hM_nn,
          mul_one_div_cancel hp.ne', Real.rpow_one]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [levelMean_def, hne]
    simpa [Real.zero_rpow (inv_ne_zero hp.ne')] using hM_nn

/-- Monotonicity of Hardy-space membership: for $0 < p \le q \le \infty$,
$\mathbb{T}_{\sigma,q} \subseteq \mathbb{T}_{\sigma,p}$. -/
theorem memWeightedTreeHardy_of_le {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) {f : V → ℂ}
    (hf : MemWeightedTreeHardy T o σ q f) :
    MemWeightedTreeHardy T o σ p f := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · exact hf
    · rw [memWeightedTreeHardy_iff_bddAbove T o σ hp.ne' hp_top]
      have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
      exact ⟨hardyNorm T o σ ∞ f, by
        rintro _ ⟨n, rfl⟩; exact levelMean_le_hardyNorm_top T o hσ hpr n hf⟩
  · have hp_top : p ≠ ∞ := (hpq.trans_lt hq_top.lt_top).ne
    have hq0 : q ≠ 0 := (hp.trans_le hpq).ne'
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hpqr : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
    rw [memWeightedTreeHardy_iff_bddAbove T o σ hq0 hq_top] at hf
    rw [memWeightedTreeHardy_iff_bddAbove T o σ hp.ne' hp_top]
    obtain ⟨M, hM⟩ := hf
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (levelMean_le_of_le T o hσ hpr hpqr n f).trans (hM ⟨n, rfl⟩)

/-- Monotonicity of the Hardy norm/quasi-norm across exponents: for $0 < p \le q \le \infty$ and
$f \in \mathbb{T}_{\sigma,q}$, $\|f\|_{\sigma,p} \le \|f\|_{\sigma,q}$. -/
theorem hardyNorm_le_of_le {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) {f : V → ℂ}
    (hf : MemWeightedTreeHardy T o σ q f) :
    hardyNorm T o σ p f ≤ hardyNorm T o σ q f := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · exact le_rfl
    · rw [hardyNorm_of_ne_zero_of_ne_top T o σ hp.ne' hp_top]
      refine ciSup_le fun n ↦ ?_
      exact levelMean_le_hardyNorm_top T o hσ (ENNReal.toReal_pos hp.ne' hp_top) n hf
  · have hp_top : p ≠ ∞ := (hpq.trans_lt hq_top.lt_top).ne
    have hq0 : q ≠ 0 := (hp.trans_le hpq).ne'
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hpqr : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
    have hbq : BddAbove (Set.range fun n : ℕ ↦ levelMean T o σ q.toReal n f) :=
      (memWeightedTreeHardy_iff_bddAbove T o σ hq0 hq_top).mp hf
    rw [hardyNorm_of_ne_zero_of_ne_top T o σ hp.ne' hp_top,
      hardyNorm_of_ne_zero_of_ne_top T o σ hq0 hq_top]
    exact ciSup_le fun n ↦ (levelMean_le_of_le T o hσ hpr hpqr n f).trans (le_ciSup hbq n)

/-- When $\sup_{n \in \mathbb{N}} c_n = \infty$ and $0 < p < q \le \infty$, there exists a
function in $\mathbb{T}_{\sigma,p}$ that does not belong to $\mathbb{T}_{\sigma,q}$. -/
theorem exists_memWeightedTreeHardy_not_mem_of_not_bddAbove {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (o : V) {σ : V → ℝ} (hσ : IsWeight σ) {p q : ℝ≥0∞}
    (hp : 0 < p) (hpq : p < q) (hunb : ¬ BddAbove (Set.range (levelCard T o))) :
    ∃ f : V → ℂ, MemWeightedTreeHardy T o σ p f ∧ ¬ MemWeightedTreeHardy T o σ q f := by
  classical
  have : Infinite V := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    cases nonempty_fintype V
    exact hunb ⟨Fintype.card V, by
      rintro _ ⟨n, rfl⟩
      rw [levelCard_def]
      exact Finset.card_le_univ (levelSphere T o n)⟩
  have hp_top : p ≠ ∞ := hpq.ne_top
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  let r : ℝ := if q = ∞ then 2 * p.toReal else (p.toReal + q.toReal) / 2
  have hpr_lt : p.toReal < r := by
    dsimp [r]
    split_ifs with hq_top
    · linarith
    · have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
      linarith
  have hr_pos : 0 < r := hpr.trans hpr_lt
  let xn : ℕ → V := fun n ↦ (levelSphere_nonempty hT o n).choose
  have hxn_mem : ∀ n : ℕ, xn n ∈ levelSphere T o n := fun n ↦
    (levelSphere_nonempty hT o n).choose_spec
  have hxn_dist : ∀ n : ℕ, T.dist o (xn n) = n := fun n ↦
    (mem_levelSphere hT o n).mp (hxn_mem n)
  let f : V → ℂ := fun x ↦
    if x = xn (T.dist o x) then
      (((levelCard T o (T.dist o x) : ℝ) ^ (1 / r) / σ x : ℝ) : ℂ)
    else 0
  have hmean : ∀ {s : ℝ}, 0 < s → ∀ n : ℕ,
      levelMean T o σ s n f = (levelCard T o n : ℝ) ^ (1 / r - 1 / s) := by
    intro s hs n
    have hc_pos : 0 < (levelCard T o n : ℝ) := by exact_mod_cast levelCard_pos hT o n
    have hcr_pos : 0 < (levelCard T o n : ℝ) ^ (1 / r) := Real.rpow_pos_of_pos hc_pos _
    have hsum : (∑ x ∈ levelSphere T o n, σ x ^ s * ‖f x‖ ^ s) =
        (levelCard T o n : ℝ) ^ (s / r) := by
      rw [Finset.sum_eq_single (xn n)]
      · have hfxn : f (xn n) = (((levelCard T o n : ℝ) ^ (1 / r) / σ (xn n) : ℝ) : ℂ) := by
          dsimp [f]; rw [hxn_dist n, ite_eq_left rfl]
        rw [hfxn, ← Real.mul_rpow (hσ.nonneg (xn n)) (norm_nonneg _), Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hcr_pos.le (hσ.nonneg (xn n))),
          mul_div_cancel₀ _ (hσ.ne_zero (xn n)), ← Real.rpow_mul hc_pos.le, one_div_mul_eq_div]
      · intro x hx hne
        have hdist : T.dist o x = n := (mem_levelSphere hT o n).mp hx
        have hfx0 : f x = 0 := by dsimp [f]; rw [hdist, ite_eq_right hne]
        simp [hfx0, Real.zero_rpow hs.ne']
      · intro hnot; exact absurd (hxn_mem n) hnot
    rw [levelMean_def, hsum, one_div, ← Real.rpow_neg_one (levelCard T o n : ℝ),
      ← Real.rpow_add hc_pos, ← Real.rpow_mul hc_pos.le]
    congr 1
    field_simp [hs.ne', hr_pos.ne']
    ring
  have hfp : MemWeightedTreeHardy T o σ p f := by
    rw [memWeightedTreeHardy_iff_bddAbove T o σ hp.ne' hp_top]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [hmean hpr n]
    have hc_ge : (1 : ℝ) ≤ levelCard T o n := by
      exact_mod_cast Nat.succ_le_of_lt (levelCard_pos hT o n)
    have hexp_le : 1 / r - 1 / p.toReal ≤ 0 :=
      sub_nonpos.mpr (one_div_le_one_div_of_le hpr hpr_lt.le)
    exact Real.rpow_le_one_of_one_le_of_nonpos hc_ge hexp_le
  refine ⟨f, hfp, fun hfq ↦ ?_⟩
  rcases eq_or_ne q ∞ with rfl | hq_top
  · obtain ⟨B, hB⟩ := (memWeightedTreeHardy_top_iff T o σ).mp hfq
    obtain ⟨K, hK⟩ := exists_nat_ge (max B 0 ^ r)
    refine hunb ⟨K, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hc_pos : 0 < (levelCard T o n : ℝ) := by exact_mod_cast levelCard_pos hT o n
    have hcr_pos : 0 < (levelCard T o n : ℝ) ^ (1 / r) := Real.rpow_pos_of_pos hc_pos _
    have hfxn : σ (xn n) * ‖f (xn n)‖ = (levelCard T o n : ℝ) ^ (1 / r) := by
      have hfval : f (xn n) = (((levelCard T o n : ℝ) ^ (1 / r) / σ (xn n) : ℝ) : ℂ) := by
        dsimp [f]; rw [hxn_dist n, ite_eq_left rfl]
      rw [hfval, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hcr_pos.le (hσ.nonneg (xn n))),
        mul_div_cancel₀ _ (hσ.ne_zero (xn n))]
    have hB_xn : σ (xn n) * ‖f (xn n)‖ ≤ B := hB ⟨xn n, rfl⟩
    rw [hfxn] at hB_xn
    have hle_B : (levelCard T o n : ℝ) ^ (1 / r) ≤ max B 0 := hB_xn.trans (le_max_left B 0)
    have hc_le : (levelCard T o n : ℝ) ≤ (K : ℝ) := by
      calc
        (levelCard T o n : ℝ) = ((levelCard T o n : ℝ) ^ (1 / r)) ^ r := by
          rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
        _ ≤ max B 0 ^ r := Real.rpow_le_rpow hcr_pos.le hle_B hr_pos.le
        _ ≤ (K : ℝ) := hK
    exact_mod_cast hc_le
  · have hq0 : q ≠ 0 := (hp.trans hpq).ne'
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
    have hr_lt_q : r < q.toReal := by
      dsimp [r]; rw [ite_eq_right hq_top]; linarith
    let α : ℝ := 1 / r - 1 / q.toReal
    have hα : 0 < α := sub_pos.mpr (one_div_lt_one_div_of_lt hr_pos hr_lt_q)
    obtain ⟨B, hB⟩ := (memWeightedTreeHardy_iff_bddAbove T o σ hq0 hq_top).mp hfq
    obtain ⟨K, hK⟩ := exists_nat_ge (max B 0 ^ (1 / α))
    refine hunb ⟨K, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hc_pos : 0 < (levelCard T o n : ℝ) := by exact_mod_cast levelCard_pos hT o n
    have hle_B : (levelCard T o n : ℝ) ^ α ≤ max B 0 := by
      have hn := hB ⟨n, rfl⟩
      dsimp only at hn
      rw [hmean hqr n] at hn
      exact hn.trans (le_max_left B 0)
    have hc_le : (levelCard T o n : ℝ) ≤ (K : ℝ) := by
      calc
        (levelCard T o n : ℝ) = ((levelCard T o n : ℝ) ^ α) ^ (1 / α) := by
          rw [← Real.rpow_mul hc_pos.le, mul_one_div_cancel hα.ne', Real.rpow_one]
        _ ≤ max B 0 ^ (1 / α) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hc_pos.le _) hle_B (by positivity)
        _ ≤ (K : ℝ) := hK
    exact_mod_cast hc_le

/-- When $\sup_{n \in \mathbb{N}} c_n = \infty$, the discrete weighted Hardy spaces satisfy the
strict inclusion $\mathbb{T}_{\sigma,q} \subsetneq \mathbb{T}_{\sigma,p}$ for $0 < p < q \le
\infty$. -/
theorem memWeightedTreeHardy_of_lt_of_not_bddAbove {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (o : V) {σ : V → ℝ} (hσ : IsWeight σ) {p q : ℝ≥0∞}
    (hp : 0 < p) (hpq : p < q) (hunb : ¬ BddAbove (Set.range (levelCard T o))) :
    {f : V → ℂ | MemWeightedTreeHardy T o σ q f} ⊂
      {f : V → ℂ | MemWeightedTreeHardy T o σ p f} := by
  refine ⟨fun f hf ↦ memWeightedTreeHardy_of_le T o hσ hp hpq.le hf, fun hsub ↦ ?_⟩
  obtain ⟨f, hfp, hfq⟩ :=
    exists_memWeightedTreeHardy_not_mem_of_not_bddAbove hT o hσ hp hpq hunb
  exact hfq (hsub hfp)

/-- When $\sup_{n \in \mathbb{N}} c_n < \infty$,
$\mathbb{T}_{\sigma,p} = \mathbb{T}_{\sigma,\infty}$ for every $0 < p \le \infty$. -/
theorem memWeightedTreeHardy_iff_top_of_bddAbove {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (o : V) {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ≥0∞}
    (hp : 0 < p) (hbdd : BddAbove (Set.range (levelCard T o))) (f : V → ℂ) :
    MemWeightedTreeHardy T o σ p f ↔ MemWeightedTreeHardy T o σ ∞ f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ memWeightedTreeHardy_of_le T o hσ hp le_top hf⟩
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact hf
  · obtain ⟨K, hK⟩ := hbdd
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    let F : WeightedTreeHardy T hT o σ hσ p := ⟨f, hf⟩
    rw [memWeightedTreeHardy_top_iff]
    refine ⟨(K : ℝ) ^ (1 / p.toReal) * ‖F‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hgrow := norm_apply_le hp F x
    have hmul : σ x * ‖f x‖ ≤ (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) * ‖F‖ := by
      have hpos := hσ.pos x
      calc
        σ x * ‖f x‖ = σ x * ‖F x‖ := rfl
        _ ≤ σ x * ((levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ x * ‖F‖) :=
          mul_le_mul_of_nonneg_left hgrow hpos.le
        _ = (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) * ‖F‖ := by
          field_simp [hpos.ne']
    have hc_le : (levelCard T o (T.dist o x) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast hK ⟨T.dist o x, rfl⟩
    exact hmul.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hc_le (by positivity)) (norm_nonneg' F))

/-! ### Banach-space weight-reduction isometry -/

/-- For $1 \le p \le \infty$, multiplication by $\sigma$ defines a linear isometric equivalence
$\mathbb{T}_{\sigma,p} \simeq_{\mathrm{li}} \mathbb{T}_p$, complementing the Banach-space
instances `instNormedAddCommGroup`, `instNormedSpace`, and `instCompleteSpace`. -/
noncomputable def weightMulLinearIsometryEquiv {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hT : T.IsTree) (o : V) (σ : V → ℝ) (hσ : IsWeight σ) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    WeightedTreeHardy T hT o σ hσ p ≃ₗᵢ[ℂ] TreeHardy T hT o p where
  toFun f :=
    ⟨fun x ↦ (σ x : ℂ) * f x, (memWeightedTreeHardy_iff_one_mul T o hσ p f).mp (mem_hardy f)⟩
  invFun g := ⟨fun x ↦ ((σ x)⁻¹ : ℂ) * g x, by
    rw [memWeightedTreeHardy_iff_one_mul T o hσ p]
    have hcancel : (fun x ↦ (σ x : ℂ) * (((σ x)⁻¹ : ℂ) * g x)) = ⇑g := by
      ext x
      have hne : (σ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ.ne_zero x)
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hcancel]
    exact mem_hardy g⟩
  left_inv f := by
    refine DFunLike.coe_injective ?_
    ext x
    have hne : (σ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ.ne_zero x)
    simp [← mul_assoc, inv_mul_cancel₀ hne]
  right_inv g := by
    refine DFunLike.coe_injective ?_
    ext x
    have hne : (σ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ.ne_zero x)
    simp [← mul_assoc, mul_inv_cancel₀ hne]
  map_add' f g := DFunLike.coe_injective (by ext x; simp [mul_add])
  map_smul' c f := DFunLike.coe_injective (by ext x; simp [mul_left_comm])
  norm_map' f := by
    have hp0 : 0 < p := zero_lt_one.trans_le hp.out
    exact (hardyNorm_eq_one_mul T o hσ hp0 f).symm

@[simp]
theorem weightMulLinearIsometryEquiv_apply {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ : V → ℝ} {hσ : IsWeight σ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : WeightedTreeHardy T hT o σ hσ p) (x : V) :
    weightMulLinearIsometryEquiv T hT o σ hσ p f x = (σ x : ℂ) * f x := by rfl

@[simp]
theorem weightMulLinearIsometryEquiv_symm_apply {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ : V → ℝ} {hσ : IsWeight σ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : TreeHardy T hT o p) (x : V) :
    (weightMulLinearIsometryEquiv T hT o σ hσ p).symm g x = ((σ x)⁻¹ : ℂ) * g x := by rfl

/-! ### Sharpness of the pointwise growth estimate and point evaluation functionals -/

section PointEvaluation

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ : V → ℝ} {hσ : IsWeight σ} {p : ℝ≥0∞}

/-- Every characteristic function $\chi_x \in \mathbb{T}_{\sigma,p}$ is nonzero. -/
theorem pointIndicator_ne_zero (x : V) :
    pointIndicator T hT o σ hσ p x ≠ 0 := by
  intro h0
  have hx := congr_arg (fun f : WeightedTreeHardy T hT o σ hσ p ↦ f x) h0
  simp at hx

/-- The characteristic function $\chi_x$ attains equality in the pointwise growth bound
$\|\chi_x(x)\| = \frac{c_{|x|}^{1/p}}{\sigma(x)} \|\chi_x\|_{\sigma,p}$ for $0 < p \le \infty$. -/
theorem norm_apply_pointIndicator_eq (hp : 0 < p) (x : V) :
    ‖pointIndicator T hT o σ hσ p x x‖ =
      (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ x *
        ‖pointIndicator T hT o σ hσ p x‖ := by
  have hx_mem : x ∈ levelSphere T o (T.dist o x) := (mem_levelSphere hT o _).mpr rfl
  have hc_pos : 0 < (levelCard T o (T.dist o x) : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨x, hx_mem⟩
  have hcr_pos : 0 < (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos hc_pos _
  rw [pointIndicator_apply_self, norm_one, norm_pointIndicator T hT o σ hσ hp x]
  field_simp [hcr_pos.ne', hσ.ne_zero x]

/-- The unit-norm point mass $f_x$ attains the value $c_{|x|}^{1/p} / \sigma(x)$ at $x$. -/
theorem norm_apply_normalizedPoint_eq (hp : 0 < p) (x : V) :
    ‖normalizedPoint T hT o σ hσ p x x‖ =
      (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ x *
        ‖normalizedPoint T hT o σ hσ p x‖ := by
  have hx_mem : x ∈ levelSphere T o (T.dist o x) := (mem_levelSphere hT o _).mpr rfl
  have hc_pos : 0 < (levelCard T o (T.dist o x) : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨x, hx_mem⟩
  have hcr_pos : 0 < (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos hc_pos _
  rw [normalizedPoint_apply_self, norm_normalizedPoint T hT o σ hσ hp x, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (div_nonneg hcr_pos.le (hσ.nonneg x))]

/-- Sharpness of the pointwise growth estimate: for every $0 < p \le \infty$ and every $x \in V$,
there exists a nonzero $f \in \mathbb{T}_{\sigma,p}$ satisfying
$\|f(x)\| = \frac{c_{|x|}^{1/p}}{\sigma(x)} \|f\|_{\sigma,p}$. -/
theorem exists_ne_zero_norm_apply_eq (hp : 0 < p) (x : V) :
    ∃ f : WeightedTreeHardy T hT o σ hσ p, f ≠ 0 ∧
      ‖f x‖ = (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ x * ‖f‖ :=
  ⟨pointIndicator T hT o σ hσ p x, pointIndicator_ne_zero x, norm_apply_pointIndicator_eq hp x⟩

/-- Continuous linear point-evaluation functional $ev_x : \mathbb{T}_{\sigma,p} \toL[\mathbb{C}]
\mathbb{C}$ ($f \mapsto f(x)$) for $0 < p \le \infty$. -/
noncomputable def evalCLM (hp : 0 < p) (x : V) : WeightedTreeHardy T hT o σ hσ p →L[ℂ] ℂ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    let L : WeightedTreeHardy T hT o σ hσ p →+ ℂ :=
      { toFun := fun f ↦ f x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    refine continuous_of_continuousAt_zero L ?_
    change Tendsto (fun f : WeightedTreeHardy T hT o σ hσ p ↦ f x) (𝓝 0) (𝓝 0)
    rw [Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    have hx_mem : x ∈ levelSphere T o (T.dist o x) := (mem_levelSphere hT o _).mpr rfl
    have hc_pos : 0 < (levelCard T o (T.dist o x) : ℝ) := by
      rw [levelCard_def]
      exact_mod_cast Finset.card_pos.mpr ⟨x, hx_mem⟩
    let Cx : ℝ := (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ x
    have hCx : 0 < Cx := div_pos (Real.rpow_pos_of_pos hc_pos _) (hσ.pos x)
    filter_upwards [
      (nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ) (hσ := hσ) hp).mem_of_mem
        (div_pos hε hCx)] with f hf
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖f x‖ ≤ Cx * ‖f‖ := norm_apply_le hp f x
      _ < Cx * (ε / Cx) := mul_lt_mul_of_pos_left hf hCx
      _ = ε := mul_div_cancel₀ ε hCx.ne'

@[simp]
theorem evalCLM_apply (hp : 0 < p) (x : V) (f : WeightedTreeHardy T hT o σ hσ p) :
    evalCLM hp x f = f x := by rfl

/-- In the Banach regime $1 \le p \le \infty$, the operator norm of the point-evaluation
functional $ev_x$ on $\mathbb{T}_{\sigma,p}$ equals $c_{|x|}^{1/p} / \sigma(x)$. -/
theorem norm_evalCLM [hp : Fact (1 ≤ p)] (x : V) :
    ‖evalCLM (T := T) (hT := hT) (o := o) (σ := σ) (hσ := hσ)
        (zero_lt_one.trans_le hp.out) x‖ =
      (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  let Cx : ℝ := (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ x
  have hx_mem : x ∈ levelSphere T o (T.dist o x) := (mem_levelSphere hT o _).mpr rfl
  have hc_pos : 0 < (levelCard T o (T.dist o x) : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨x, hx_mem⟩
  have hCx_nn : 0 ≤ Cx := div_nonneg (Real.rpow_nonneg hc_pos.le _) (hσ.nonneg x)
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ hCx_nn fun f ↦ norm_apply_le hp0 f x) ?_
  let fx := normalizedPoint T hT o σ hσ p x
  have hle := (evalCLM (T := T) (hT := hT) (o := o) (σ := σ) (hσ := hσ) hp0 x).le_opNorm fx
  rw [evalCLM_apply, norm_apply_normalizedPoint_eq hp0 x, norm_normalizedPoint T hT o σ hσ hp0 x,
    mul_one, mul_one] at hle
  exact hle

end PointEvaluation

/-! ### Functional Banach space property -/

/-- A normed space $X$ of complex-valued functions on $\Omega$ is a *functional Banach space* if
$X$ is complete, every point evaluation $f \mapsto f(x)$ is a bounded $\mathbb{C}$-linear
functional on $X$, and elements of $X$ separate points of $\Omega$. -/
def IsFunctionalBanachSpace (Ω : Type*) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FunLike X Ω ℂ] : Prop :=
  CompleteSpace X ∧
    (∀ x : Ω, IsBoundedLinearMap ℂ (fun f : X ↦ f x)) ∧
    (∀ x y : Ω, (∀ f : X, f x = f y) → x = y)

theorem isFunctionalBanachSpace_def (Ω : Type*) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FunLike X Ω ℂ] :
    IsFunctionalBanachSpace Ω X =
      (CompleteSpace X ∧
        (∀ x : Ω, IsBoundedLinearMap ℂ (fun f : X ↦ f x)) ∧
        (∀ x y : Ω, (∀ f : X, f x = f y) → x = y)) := by rfl

@[simp]
theorem isFunctionalBanachSpace_iff {Ω : Type*} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FunLike X Ω ℂ] :
    IsFunctionalBanachSpace Ω X ↔
      CompleteSpace X ∧
        (∀ x : Ω, IsBoundedLinearMap ℂ (fun f : X ↦ f x)) ∧
        (∀ x y : Ω, (∀ f : X, f x = f y) → x = y) := Iff.rfl

/-- For $1 \le p \le \infty$, the discrete weighted Hardy space $\mathbb{T}_{\sigma,p}$ is a
functional Banach space on the vertex set $V$. -/
theorem isFunctionalBanachSpace_weightedTreeHardy {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ : V → ℝ} {hσ : IsWeight σ} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] :
    IsFunctionalBanachSpace V (WeightedTreeHardy T hT o σ hσ p) := by
  refine ⟨inferInstance, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · exact (evalCLM (T := T) (hT := hT) (o := o) (σ := σ) (hσ := hσ)
      (zero_lt_one.trans_le hp.out) x).isBoundedLinearMap
  · by_contra hne
    have heq := hxy (pointIndicator T hT o σ hσ p x)
    rw [pointIndicator_apply_self, pointIndicator_apply_of_ne T hT o σ hσ p (Ne.symm hne)] at heq
    exact one_ne_zero heq

/-! ### Weight inclusions, equality with $\mathbb{T}_p$, and multiplication-operator criteria -/

/-- The inclusion $\mathbb{T}_p \subseteq \mathbb{T}_{\sigma,p}$ holds if and only if the
multiplication operator $M_\sigma$ maps $\mathbb{T}_p$ into $\mathbb{T}_p$. -/
theorem treeHardy_subset_iff_mulMap_mapsTo {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) {σ : V → ℝ} (hσ : IsWeight σ) (p : ℝ≥0∞) :
    (∀ f : V → ℂ, MemWeightedTreeHardy T o 1 p f → MemWeightedTreeHardy T o σ p f) ↔
      Set.MapsTo (mulMap (fun x ↦ (σ x : ℂ)))
        {f : V → ℂ | MemWeightedTreeHardy T o 1 p f}
        {f : V → ℂ | MemWeightedTreeHardy T o 1 p f} := by
  refine forall_congr' fun f ↦ imp_congr_right fun _ ↦ ?_
  have hmul : mulMap (fun x ↦ (σ x : ℂ)) f = fun x ↦ (σ x : ℂ) * f x := by ext x; simp
  rw [Set.mem_ofPred_eq, hmul]
  exact memWeightedTreeHardy_iff_one_mul T o hσ p f

/-- The inclusion $\mathbb{T}_{\sigma,p} \subseteq \mathbb{T}_p$ holds if and only if the
multiplication operator $M_{1/\sigma}$ maps $\mathbb{T}_p$ into $\mathbb{T}_p$. -/
theorem weightedTreeHardy_subset_iff_inv_mulMap_mapsTo {V : Type*} (T : SimpleGraph V)
    [T.LocallyFinite] (o : V) {σ : V → ℝ} (hσ : IsWeight σ) (p : ℝ≥0∞) :
    (∀ f : V → ℂ, MemWeightedTreeHardy T o σ p f → MemWeightedTreeHardy T o 1 p f) ↔
      Set.MapsTo (mulMap (fun x ↦ ((σ x)⁻¹ : ℂ)))
        {f : V → ℂ | MemWeightedTreeHardy T o 1 p f}
        {f : V → ℂ | MemWeightedTreeHardy T o 1 p f} := by
  constructor
  · intro h g hg
    refine h _ ((memWeightedTreeHardy_iff_one_mul T o hσ p _).mpr ?_)
    have hcancel : (fun x ↦ (σ x : ℂ) * mulMap (fun y ↦ ((σ y)⁻¹ : ℂ)) g x) = g := by
      ext x
      have hne : (σ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ.ne_zero x)
      simp [← mul_assoc, mul_inv_cancel₀ hne]
    rwa [hcancel]
  · intro hmaps f hf
    have hg : MemWeightedTreeHardy T o 1 p (fun x ↦ (σ x : ℂ) * f x) :=
      (memWeightedTreeHardy_iff_one_mul T o hσ p f).mp hf
    have hinv := hmaps hg
    have hcancel : mulMap (fun x ↦ ((σ x)⁻¹ : ℂ)) (fun x ↦ (σ x : ℂ) * f x) = f := by
      ext x
      have hne : (σ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ.ne_zero x)
      simp [← mul_assoc, inv_mul_cancel₀ hne]
    rwa [hcancel] at hinv

private theorem mem_and_hardyNorm_le_of_weight_le {V : Type*} (T : SimpleGraph V)
    [T.LocallyFinite] (o : V) {σ₁ σ₂ : V → ℝ} (hσ₁ : IsWeight σ₁) (hσ₂ : IsWeight σ₂)
    {p : ℝ≥0∞} (hp : 0 < p) {C : ℝ} (hC : ∀ x : V, σ₂ x ≤ C * σ₁ x) {f : V → ℂ}
    (hf : MemWeightedTreeHardy T o σ₁ p f) :
    MemWeightedTreeHardy T o σ₂ p f ∧ hardyNorm T o σ₂ p f ≤ C * hardyNorm T o σ₁ p f := by
  have hC_pos : 0 < C := pos_of_mul_pos_left ((hσ₂.pos o).trans_le (hC o)) (hσ₁.nonneg o)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hb₁ : BddAbove (Set.range fun x : V ↦ σ₁ x * ‖f x‖) :=
      (memWeightedTreeHardy_top_iff T o σ₁).mp hf
    have hpt : ∀ x : V, σ₂ x * ‖f x‖ ≤ C * hardyNorm T o σ₁ ∞ f := by
      intro x
      calc
        σ₂ x * ‖f x‖ ≤ (C * σ₁ x) * ‖f x‖ :=
          mul_le_mul_of_nonneg_right (hC x) (norm_nonneg (f x))
        _ = C * (σ₁ x * ‖f x‖) := mul_assoc _ _ _
        _ ≤ C * hardyNorm T o σ₁ ∞ f := by
          rw [hardyNorm_top]
          exact mul_le_mul_of_nonneg_left (le_ciSup hb₁ x) hC_pos.le
    have hmem₂ : MemWeightedTreeHardy T o σ₂ ∞ f :=
      (memWeightedTreeHardy_top_iff T o σ₂).mpr ⟨C * hardyNorm T o σ₁ ∞ f,
        by rintro _ ⟨x, rfl⟩; exact hpt x⟩
    have : Nonempty V := ⟨o⟩
    rw [hardyNorm_top]
    exact ⟨hmem₂, ciSup_le hpt⟩
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hb₁ : BddAbove (Set.range fun n : ℕ ↦ levelMean T o σ₁ p.toReal n f) :=
      (memWeightedTreeHardy_iff_bddAbove T o σ₁ hp.ne' hp_top).mp hf
    have hmean_le : ∀ n : ℕ, levelMean T o σ₂ p.toReal n f ≤ C * hardyNorm T o σ₁ p f := by
      intro n
      have hsum_nn₂ : 0 ≤ (1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n, σ₂ x ^ p.toReal * ‖f x‖ ^ p.toReal :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
          mul_nonneg (Real.rpow_nonneg (hσ₂.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))
      have hsum_nn₁ : 0 ≤ (1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n, σ₁ x ^ p.toReal * ‖f x‖ ^ p.toReal :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
          mul_nonneg (Real.rpow_nonneg (hσ₁.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))
      have hsum_le : ∑ x ∈ levelSphere T o n, σ₂ x ^ p.toReal * ‖f x‖ ^ p.toReal ≤
          C ^ p.toReal * ∑ x ∈ levelSphere T o n, σ₁ x ^ p.toReal * ‖f x‖ ^ p.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        calc
          σ₂ x ^ p.toReal * ‖f x‖ ^ p.toReal
            ≤ (C * σ₁ x) ^ p.toReal * ‖f x‖ ^ p.toReal :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hσ₂.nonneg x) (hC x) hpr.le)
                (Real.rpow_nonneg (norm_nonneg _) _)
          _ = C ^ p.toReal * (σ₁ x ^ p.toReal * ‖f x‖ ^ p.toReal) := by
              rw [Real.mul_rpow hC_pos.le (hσ₁.nonneg x), mul_assoc]
      calc
        levelMean T o σ₂ p.toReal n f
          ≤ ((1 / (levelCard T o n : ℝ)) * (C ^ p.toReal *
              ∑ x ∈ levelSphere T o n, σ₁ x ^ p.toReal * ‖f x‖ ^ p.toReal)) ^ (1 / p.toReal) := by
            rw [levelMean_def]
            refine Real.rpow_le_rpow hsum_nn₂ ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (C ^ p.toReal) ^ (1 / p.toReal) * levelMean T o σ₁ p.toReal n f := by
            rw [← mul_left_comm, Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) hsum_nn₁,
              levelMean_def]
        _ = C * levelMean T o σ₁ p.toReal n f := by
            rw [← Real.rpow_mul hC_pos.le, mul_one_div_cancel hpr.ne', Real.rpow_one]
        _ ≤ C * hardyNorm T o σ₁ p f := by
            rw [hardyNorm_of_ne_zero_of_ne_top T o σ₁ hp.ne' hp_top]
            exact mul_le_mul_of_nonneg_left (le_ciSup hb₁ n) hC_pos.le
    have hmem₂ : MemWeightedTreeHardy T o σ₂ p f :=
      (memWeightedTreeHardy_iff_bddAbove T o σ₂ hp.ne' hp_top).mpr
        ⟨C * hardyNorm T o σ₁ p f, by rintro _ ⟨n, rfl⟩; exact hmean_le n⟩
    rw [hardyNorm_of_ne_zero_of_ne_top T o σ₂ hp.ne' hp_top]
    exact ⟨hmem₂, ciSup_le hmean_le⟩

private theorem exists_dist_gt_and_weight_gt {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (o : V) {σ : V → ℝ} (hunb : ¬ BddAbove (Set.range σ)) (D : ℕ) (C : ℝ) :
    ∃ v : V, D < T.dist o v ∧ C < σ v := by
  by_contra hnot
  push Not at hnot
  obtain ⟨B₀, hB₀⟩ := ((finite_dist_le hT o D).image σ).bddAbove
  refine hunb ⟨max B₀ C, ?_⟩
  rintro _ ⟨v, rfl⟩
  rcases le_or_gt (T.dist o v) D with hle | hgt
  · exact (hB₀ ⟨v, hle, rfl⟩).trans (le_max_left B₀ C)
  · exact (hnot v hgt).trans (le_max_right B₀ C)

/-- For $0 < p \le \infty$, $\mathbb{T}_p \subseteq \mathbb{T}_{\sigma,p}$ if and only if the
weight $\sigma$ is bounded above. -/
theorem treeHardy_subset_weightedTreeHardy_iff {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (o : V) {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ≥0∞} (hp : 0 < p) :
    (∀ f : V → ℂ, MemWeightedTreeHardy T o 1 p f → MemWeightedTreeHardy T o σ p f) ↔
      BddAbove (Set.range σ) := by
  constructor
  · intro hsub
    by_contra hunb
    rcases eq_or_ne p ∞ with rfl | hp_top
    · have hf1 : MemWeightedTreeHardy T o 1 ∞ (fun _ ↦ (1 : ℂ)) := by
        rw [memWeightedTreeHardy_top_iff]
        exact ⟨1, by rintro _ ⟨x, rfl⟩; simp⟩
      obtain ⟨B, hB⟩ := (memWeightedTreeHardy_top_iff T o σ).mp (hsub _ hf1)
      exact hunb ⟨B, by rintro _ ⟨x, rfl⟩; simpa using hB ⟨x, rfl⟩⟩
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
      let v : ℕ → V := fun k ↦
        Nat.recOn k (exists_dist_gt_and_weight_gt hT o hunb 0 0).choose
          (fun j vj ↦ (exists_dist_gt_and_weight_gt hT o hunb (T.dist o vj) (j + 1 : ℝ)).choose)
      have hv_step : ∀ k : ℕ, T.dist o (v k) < T.dist o (v (k + 1)) := fun k ↦
        (exists_dist_gt_and_weight_gt hT o hunb (T.dist o (v k)) (k + 1 : ℝ)).choose_spec.1
      have hv_mono : StrictMono (fun k : ℕ ↦ T.dist o (v k)) :=
        strictMono_nat_of_lt_succ hv_step
      have hv_gt : ∀ k : ℕ, (k : ℝ) < σ (v k) := by
        intro k
        cases k with
        | zero =>
          dsimp [v]
          simpa using (exists_dist_gt_and_weight_gt hT o hunb 0 0).choose_spec.2
        | succ j =>
          dsimp [v]
          simpa using
            (exists_dist_gt_and_weight_gt hT o hunb (T.dist o (v j)) (j + 1 : ℝ)).choose_spec.2
      let f : V → ℂ := fun (x : V) ↦
        @ite _ (∃ k : ℕ, x = v k) (Classical.propDecidable _)
          (((levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) : ℝ) : ℂ) 0
      have hf1 : MemWeightedTreeHardy T o 1 p f := by
        rw [memWeightedTreeHardy_iff_bddAbove T o 1 hp.ne' hp_top]
        refine ⟨1, ?_⟩
        rintro _ ⟨m, rfl⟩
        dsimp only
        by_cases hm : ∃ k : ℕ, T.dist o (v k) = m
        · obtain ⟨k, hk⟩ := hm
          have hvk_mem : v k ∈ levelSphere T o m := (mem_levelSphere hT o m).mpr hk
          have hc_pos : 0 < (levelCard T o m : ℝ) := by
            rw [levelCard_def]; exact_mod_cast Finset.card_pos.mpr ⟨v k, hvk_mem⟩
          have hcr_pos : 0 < (levelCard T o m : ℝ) ^ (1 / p.toReal) :=
            Real.rpow_pos_of_pos hc_pos _
          have hsum : (∑ x ∈ levelSphere T o m,
              (1 : V → ℝ) x ^ p.toReal * ‖f x‖ ^ p.toReal) = levelCard T o m := by
            rw [Finset.sum_eq_single (v k)]
            · have hfvk : f (v k) = (((levelCard T o m : ℝ) ^ (1 / p.toReal) : ℝ) : ℂ) := by
                dsimp [f]; simp [hk]
              rw [Pi.one_apply, Real.one_rpow, one_mul, hfvk, Complex.norm_real,
                Real.norm_of_nonneg hcr_pos.le, ← Real.rpow_mul hc_pos.le,
                one_div_mul_cancel hpr.ne', Real.rpow_one]
            · intro x hx hne
              have hx_dist : T.dist o x = m := (mem_levelSphere hT o m).mp hx
              have hnot : ¬ ∃ j : ℕ, x = v j := by
                rintro ⟨j, rfl⟩
                exact hne (congr_arg v (hv_mono.injective (hx_dist.trans hk.symm)))
              have hfx0 : f x = 0 := by
                dsimp [f]; exact ite_eq_right hnot
              simp [hfx0, Real.zero_rpow hpr.ne']
            · intro hnot; exact absurd hvk_mem hnot
          rw [levelMean_def, hsum, one_div_mul_cancel hc_pos.ne', Real.one_rpow]
        · have hsum : (∑ x ∈ levelSphere T o m,
              (1 : V → ℝ) x ^ p.toReal * ‖f x‖ ^ p.toReal) = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hx_dist : T.dist o x = m := (mem_levelSphere hT o m).mp hx
            have hnot : ¬ ∃ j : ℕ, x = v j := by
              rintro ⟨j, rfl⟩; exact hm ⟨j, hx_dist⟩
            have hfx0 : f x = 0 := by
              dsimp [f]; exact ite_eq_right hnot
            simp [hfx0, Real.zero_rpow hpr.ne']
          rw [levelMean_def, hsum, mul_zero, Real.zero_rpow (one_div_ne_zero hpr.ne')]
          exact zero_le_one
      have hfσ_mean : ∀ k : ℕ, levelMean T o σ p.toReal (T.dist o (v k)) f = σ (v k) := by
        intro k
        set m := T.dist o (v k)
        have hvk_mem : v k ∈ levelSphere T o m := (mem_levelSphere hT o m).mpr rfl
        have hc_pos : 0 < (levelCard T o m : ℝ) := by
          rw [levelCard_def]; exact_mod_cast Finset.card_pos.mpr ⟨v k, hvk_mem⟩
        have hcr_pos : 0 < (levelCard T o m : ℝ) ^ (1 / p.toReal) :=
          Real.rpow_pos_of_pos hc_pos _
        have hsum : (∑ x ∈ levelSphere T o m, σ x ^ p.toReal * ‖f x‖ ^ p.toReal) =
            σ (v k) ^ p.toReal * levelCard T o m := by
          rw [Finset.sum_eq_single (v k)]
          · have hfvk : f (v k) = (((levelCard T o m : ℝ) ^ (1 / p.toReal) : ℝ) : ℂ) := by
              dsimp [f]; simp [m]
            rw [hfvk, Complex.norm_real, Real.norm_of_nonneg hcr_pos.le,
              ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hpr.ne', Real.rpow_one]
          · intro x hx hne
            have hx_dist : T.dist o x = m := (mem_levelSphere hT o m).mp hx
            have hnot : ¬ ∃ j : ℕ, x = v j := by
              rintro ⟨j, rfl⟩
              exact hne (congr_arg v (hv_mono.injective hx_dist))
            have hfx0 : f x = 0 := by
              dsimp [f]; exact ite_eq_right hnot
            simp [hfx0, Real.zero_rpow hpr.ne']
          · intro hnot; exact absurd hvk_mem hnot
        rw [levelMean_def, hsum, mul_comm (σ (v k) ^ p.toReal), ← mul_assoc,
          one_div_mul_cancel hc_pos.ne', one_mul, ← Real.rpow_mul (hσ.nonneg (v k)),
          mul_one_div_cancel hpr.ne', Real.rpow_one]
      obtain ⟨B, hB⟩ := (memWeightedTreeHardy_iff_bddAbove T o σ hp.ne' hp_top).mp (hsub f hf1)
      obtain ⟨k, hk⟩ := exists_nat_ge B
      have hle : σ (v k) ≤ B := by
        simpa [hfσ_mean k] using hB ⟨T.dist o (v k), rfl⟩
      linarith [hv_gt k]
  · rintro ⟨M, hM⟩ f hf
    exact (mem_and_hardyNorm_le_of_weight_le T o isWeight_one hσ hp
      (fun x ↦ by simpa using hM ⟨x, rfl⟩) hf).1

/-- For $0 < p \le \infty$, $\mathbb{T}_{\sigma,p} \subseteq \mathbb{T}_p$ if and only if $\sigma$
is bounded away from zero ($\exists m > 0,\; \forall x \in V,\; m \le \sigma(x)$). -/
theorem weightedTreeHardy_subset_treeHardy_iff {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (o : V) {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ≥0∞} (hp : 0 < p) :
    (∀ f : V → ℂ, MemWeightedTreeHardy T o σ p f → MemWeightedTreeHardy T o 1 p f) ↔
      ∃ m : ℝ, 0 < m ∧ ∀ x : V, m ≤ σ x := by
  have hcast : (fun x : V ↦ ((σ x)⁻¹ : ℂ)) = (fun x : V ↦ (((σ x)⁻¹ : ℝ) : ℂ)) := by
    ext x; simp
  rw [weightedTreeHardy_subset_iff_inv_mulMap_mapsTo T o hσ p, hcast,
    ← treeHardy_subset_iff_mulMap_mapsTo T o hσ.inv p,
    treeHardy_subset_weightedTreeHardy_iff hT o hσ.inv hp]
  constructor
  · rintro ⟨B, hB⟩
    have hB_pos : 0 < B := (inv_pos.mpr (hσ.pos o)).trans_le (hB ⟨o, rfl⟩)
    refine ⟨B⁻¹, inv_pos.mpr hB_pos, fun x ↦ ?_⟩
    have hxB : (σ x)⁻¹ ≤ B := hB ⟨x, rfl⟩
    exact (inv_le_comm₀ (hσ.pos x) hB_pos).mp hxB
  · rintro ⟨m, hm, hm_le⟩
    refine ⟨m⁻¹, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact inv_anti₀ hm (hm_le x)

/-- For $0 < p \le \infty$, $\mathbb{T}_p = \mathbb{T}_{\sigma,p}$ if and only if there exist
constants $m, M > 0$ such that $m \le \sigma(x) \le M$ for all $x \in V$. -/
theorem treeHardy_eq_weightedTreeHardy_iff {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (o : V) {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ≥0∞} (hp : 0 < p) :
    (∀ f : V → ℂ, MemWeightedTreeHardy T o 1 p f ↔ MemWeightedTreeHardy T o σ p f) ↔
      ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x : V, m ≤ σ x ∧ σ x ≤ M := by
  have hsplit :
      (∀ f : V → ℂ, MemWeightedTreeHardy T o 1 p f ↔ MemWeightedTreeHardy T o σ p f) ↔
        (∀ f : V → ℂ, MemWeightedTreeHardy T o 1 p f → MemWeightedTreeHardy T o σ p f) ∧
        (∀ f : V → ℂ, MemWeightedTreeHardy T o σ p f → MemWeightedTreeHardy T o 1 p f) :=
    ⟨fun h ↦ ⟨fun f hf ↦ (h f).mp hf, fun f hf ↦ (h f).mpr hf⟩,
     fun h f ↦ ⟨h.1 f, h.2 f⟩⟩
  rw [hsplit, treeHardy_subset_weightedTreeHardy_iff hT o hσ hp,
    weightedTreeHardy_subset_treeHardy_iff hT o hσ hp]
  constructor
  · rintro ⟨⟨M, hM⟩, ⟨m, hm, hm_le⟩⟩
    exact ⟨m, M, hm, (hσ.pos o).trans_le (hM ⟨o, rfl⟩), fun x ↦ ⟨hm_le x, hM ⟨x, rfl⟩⟩⟩
  · rintro ⟨m, M, hm, _, hbounds⟩
    exact ⟨⟨M, by rintro _ ⟨x, rfl⟩; exact (hbounds x).2⟩, ⟨m, hm, fun x ↦ (hbounds x).1⟩⟩

/-- When $0 < m \le \sigma(x) \le M$ for all $x \in V$, the weighted and unweighted Hardy
norms/quasi-norms satisfy $m \|f\|_p \le \|f\|_{\sigma,p} \le M \|f\|_p$ for every
$f \in \mathbb{T}_p$. -/
theorem hardyNorm_le_and_le_of_bounds {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ≥0∞} (hp : 0 < p) {m M : ℝ} (hm : 0 < m)
    (hbounds : ∀ x : V, m ≤ σ x ∧ σ x ≤ M) {f : V → ℂ}
    (hf : MemWeightedTreeHardy T o 1 p f) :
    m * hardyNorm T o 1 p f ≤ hardyNorm T o σ p f ∧
      hardyNorm T o σ p f ≤ M * hardyNorm T o 1 p f := by
  have hub := mem_and_hardyNorm_le_of_weight_le T o isWeight_one hσ hp
    (fun x ↦ by simpa using (hbounds x).2) hf
  have hlb := mem_and_hardyNorm_le_of_weight_le T o hσ isWeight_one hp
    (C := m⁻¹) (fun x ↦ by
      rw [Pi.one_apply, le_inv_mul_iff₀ hm, mul_one]; exact (hbounds x).1) hub.1
  refine ⟨?_, hub.2⟩
  calc
    m * hardyNorm T o 1 p f ≤ m * (m⁻¹ * hardyNorm T o σ p f) :=
      mul_le_mul_of_nonneg_left hlb.2 hm.le
    _ = hardyNorm T o σ p f := by field_simp [hm.ne']

end Papers.arxiv_2112_08323
