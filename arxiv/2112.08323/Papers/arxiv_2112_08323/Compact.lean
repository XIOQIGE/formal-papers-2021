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

public import Papers.arxiv_2112_08323.CompactCriteria

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Compact Weighted Composition and Multiplication Operators into $\mathbb{T}_{\sigma_2,p}$

This module completes Section 5 of P. Muthukumar, Ajay K. Sharma, and Vivek
Kumar, *Weighted composition operators between weighted Hardy spaces on rooted trees*
(`arXiv:2112.08323v1`), characterizing compact operators into $\mathbb{T}_{\sigma_2,p}$ for
$0 < p < \infty$ and compact multiplication and identity operators between $\mathbb{T}_{\sigma_1,p}$
and $\mathbb{T}_{\sigma_2,p}$ for all $0 < p \le \infty$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_08323.isCompactOperator_weightedComp_from_top_iff`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_weightedComp_from_top_iff`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_mul_from_top_iff`: compactness of
  $W_{\psi,\varphi}, M_\psi : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,p}$ for
  $0 < p < \infty$.
* `Papers.arxiv_2112_08323.isCompactOperator_weightedComp_of_tailWeightedSum_tendsto_zero`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_weightedComp_of_tailWeightedSum_tendsto_zero`,
  `Papers.arxiv_2112_08323.tendsto_tailSum_zero_of_isCompactOperator_weightedComp`,
  `Papers.arxiv_2112_08323.tendsto_tailSum_zero_of_isCompactHardyOp_weightedComp`: sufficient
  and necessary compactness conditions for
  $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ with $0 < p < \infty$.
* `Papers.arxiv_2112_08323.truncMulSymbol`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_mul_truncMulSymbol`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_mul_iff`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_id_iff`: finite-rank radial truncations and full
  compactness characterizations of $M_\psi, I : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$
  for $0 < p \le \infty$.

## Source correspondence

* `main.tex`,  (lines 1031–1235), including
   (lines 1189–1228).

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_08323

private theorem eventually_all_finset {ι α : Type*} {l : Filter ι} {p : α → ι → Prop}
    (s : Finset α) (hs : ∀ x ∈ s, ∀ᶠ n in l, p x n) :
    ∀ᶠ n in l, ∀ x ∈ s, p x n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    filter_upwards [hs a (Finset.mem_insert_self a t),
      ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)] with n ha ht x hx
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · exact ha
    · exact ht x hxt

/-! ### Compact operators into $\mathbb{T}_{\sigma_2,p}$ for $0 < p < \infty$ -/

private theorem fullLevelSum_le_quasiOpNorm_rpow {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {q : ℝ≥0∞} (hq : 0 < q) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ q σ₂ hσ₂ p (weightedCompMap ψ φ)) (n : ℕ) :
    (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n, (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal ≤
      quasiOpNorm hW.clm ^ p.toReal := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  let u := invWeightFun T hT o σ₁ hσ₁ hq
  have hmean_rpow : levelMean T o σ₂ p.toReal n (hW.clm u) ^ p.toReal =
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n, (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal := by
    rw [levelMean_rpow T o hσ₂ hpr n]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpos := hσ₁.pos (φ x)
    have hnorm : σ₂ x * ‖hW.clm u x‖ = σ₂ x * ‖ψ x‖ / σ₁ (φ x) := by
      dsimp [u]
      rw [hW.clm_apply, weightedCompMap_apply, invWeightFun_apply, norm_mul, norm_div, norm_one,
        Complex.norm_real, Real.norm_of_nonneg hpos.le]
      ring
    rw [← Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _), hnorm]
  have hle : levelMean T o σ₂ p.toReal n (hW.clm u) ≤ quasiOpNorm hW.clm := by
    calc
      levelMean T o σ₂ p.toReal n (hW.clm u) ≤ ‖hW.clm u‖ :=
        levelMean_le_norm hp.ne' hp_top (hW.clm u) n
      _ ≤ quasiOpNorm hW.clm * ‖u‖ := le_quasiOpNorm hq hp hW.clm u
      _ = quasiOpNorm hW.clm := by rw [norm_invWeightFun T hT o σ₁ hσ₁ hq, mul_one]
  rw [← hmean_rpow]
  exact Real.rpow_le_rpow (levelMean_nonneg T o hσ₂ _ n _) hle hpr.le

private theorem tailLevelSum_le_fullLevelSum {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) {σ₁ σ₂ : V → ℝ} (hσ₁ : IsWeight σ₁) (hσ₂ : IsWeight σ₂)
    (ψ : V → ℂ) (φ : V → V) (r : ℝ) (m n : ℕ) :
    (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x), (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ r ≤
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n, (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ r := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦
    Real.rpow_nonneg (div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) (hσ₁.nonneg (φ x))) _

/-- Boundedness above of the levelwise radial-tail sums for a bounded operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,p}$ ($0 < p < \infty$).
-/
theorem bddAbove_tailLevelSum_from_top {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (weightedCompMap ψ φ)) (m : ℕ) :
    BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) :=
  ⟨quasiOpNorm hW.clm ^ p.toReal, by
    rintro _ ⟨n, rfl⟩
    exact (tailLevelSum_le_fullLevelSum T o hσ₁ hσ₂ ψ φ p.toReal m n).trans
      (fullLevelSum_le_quasiOpNorm_rpow ENNReal.zero_lt_top hp hp_top hW n)⟩

/-- Boundedness above of the levelwise radial-tail sums for a bounded operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ ($0 < p < \infty$). -/
theorem bddAbove_tailLevelSum {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ)) (m : ℕ) :
    BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) :=
  ⟨quasiOpNorm hW.clm ^ p.toReal, by
    rintro _ ⟨n, rfl⟩
    exact (tailLevelSum_le_fullLevelSum T o hσ₁ hσ₂ ψ φ p.toReal m n).trans
      (fullLevelSum_le_quasiOpNorm_rpow hp hp hp_top hW n)⟩

private theorem norm_clm_tailInvWeightFun_rpow {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {q : ℝ≥0∞} (hq : 0 < q) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ q σ₂ hσ₂ p (weightedCompMap ψ φ)) (m : ℕ) :
    ‖hW.clm (tailInvWeightFun T hT o σ₁ hσ₁ hq m)‖ ^ p.toReal =
      ⨆ n : ℕ, (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  let gm := tailInvWeightFun T hT o σ₁ hσ₁ hq m
  have hmean_eq : ∀ n : ℕ,
      levelMean T o σ₂ p.toReal n (hW.clm gm) ^ p.toReal =
        (1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal := by
    intro n
    rw [levelMean_rpow T o hσ₂ hpr n]
    congr 1
    rw [← Finset.sum_subset (Finset.filter_subset (fun x ↦ m ≤ T.dist o (φ x)) (levelSphere T o n))]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hge : m ≤ T.dist o (φ x) := (Finset.mem_filter.mp hx).2
      have hpos := hσ₁.pos (φ x)
      have hnorm : σ₂ x * ‖hW.clm gm x‖ = σ₂ x * ‖ψ x‖ / σ₁ (φ x) := by
        dsimp [gm]
        rw [hW.clm_apply, weightedCompMap_apply, tailInvWeightFun_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd hge h, norm_mul, norm_div, norm_one,
          Complex.norm_real, Real.norm_of_nonneg hpos.le]
        ring
      rw [← Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _), hnorm]
    · intro x hx hnot
      have hlt : ¬ m ≤ T.dist o (φ x) := fun hge ↦ hnot (Finset.mem_filter.mpr ⟨hx, hge⟩)
      have h0 : hW.clm gm x = 0 := by
        dsimp [gm]
        rw [hW.clm_apply, weightedCompMap_apply, tailInvWeightFun_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hlt, mul_zero]
      simp [h0, Real.zero_rpow hpr.ne']
  have hbdd : BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) :=
    ⟨quasiOpNorm hW.clm ^ p.toReal, by
      rintro _ ⟨n, rfl⟩
      exact (tailLevelSum_le_fullLevelSum T o hσ₁ hσ₂ ψ φ p.toReal m n).trans
        (fullLevelSum_le_quasiOpNorm_rpow hq hp hp_top hW n)⟩
  have hsup_nn : 0 ≤ ⨆ n : ℕ,
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal := by
    have h0 : 0 ≤ (1 / (levelCard T o 0 : ℝ)) *
        ∑ x ∈ levelSphere T o 0 with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
        Real.rpow_nonneg
          (div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) (hσ₁.nonneg (φ x))) _)
    exact h0.trans (le_ciSup hbdd 0)
  refine le_antisymm ?_ ?_
  · have hle_norm : ‖hW.clm gm‖ ≤
        (⨆ n : ℕ, (1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) ^ (1 / p.toReal) := by
      rw [norm_le_iff_levelMean_le hp.ne' hp_top]
      intro n
      have hn : levelMean T o σ₂ p.toReal n (hW.clm gm) ^ p.toReal ≤
          ⨆ k : ℕ, (1 / (levelCard T o k : ℝ)) *
            ∑ x ∈ levelSphere T o k with m ≤ T.dist o (φ x),
              (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal := by
        rw [hmean_eq n]
        exact le_ciSup hbdd n
      have hlhs_nn : 0 ≤ levelMean T o σ₂ p.toReal n (hW.clm gm) ^ p.toReal :=
        Real.rpow_nonneg (levelMean_nonneg T o hσ₂ _ n _) _
      calc
        levelMean T o σ₂ p.toReal n (hW.clm gm)
          = (levelMean T o σ₂ p.toReal n (hW.clm gm) ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← Real.rpow_mul (levelMean_nonneg T o hσ₂ _ n _), mul_one_div_cancel hpr.ne',
              Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow hlhs_nn hn (by positivity)
    calc
      ‖hW.clm gm‖ ^ p.toReal
        ≤ (((⨆ n : ℕ, (1 / (levelCard T o n : ℝ)) *
            ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
              (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) ^ (1 / p.toReal))) ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg' _) hle_norm hpr.le
      _ = _ := by rw [← Real.rpow_mul hsup_nn, one_div_mul_cancel hpr.ne', Real.rpow_one]
  · refine ciSup_le fun n ↦ ?_
    rw [← hmean_eq n]
    exact Real.rpow_le_rpow (levelMean_nonneg T o hσ₂ _ n _)
      (levelMean_le_norm hp.ne' hp_top (hW.clm gm) n) hpr.le

private theorem tendsto_tailLevelSum_of_isCompact {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {q : ℝ≥0∞} (hq : 0 < q) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ q σ₂ hσ₂ p (weightedCompMap ψ φ))
    (hc : IsCompactOperator hW.clm) :
    Tendsto (fun m : ℕ ↦ ⨆ n : ℕ,
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) atTop (𝓝 0) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  have hseq := (isCompactOperator_weightedComp_iff_tendsto_zero hq hp hW).mp hc
  let u : ℕ → WeightedTreeHardy T hT o σ₁ hσ₁ q := fun m ↦ tailInvWeightFun T hT o σ₁ hσ₁ hq m
  have hu_bdd : ∃ B : ℝ, ∀ m : ℕ, ‖u m‖ ≤ B :=
    ⟨1, fun m ↦ (norm_tailInvWeightFun T hT o σ₁ hσ₁ hq m).le⟩
  have hu_pt : ∀ x : V, Tendsto (fun m : ℕ ↦ u m x) atTop (𝓝 0) :=
    tendsto_tailInvWeightFun_apply T hT o σ₁ hσ₁ hq
  have hnorm_tend := hseq u hu_bdd hu_pt
  have hrpow_tend : Tendsto (fun m : ℕ ↦ ‖hW.clm (u m)‖ ^ p.toReal) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hpr.ne'] using hnorm_tend.rpow_const (Or.inr hpr.le)
  simpa only [u, norm_clm_tailInvWeightFun_rpow hq hp hp_top hW] using hrpow_tend

/-- Shared sufficiency engine for `q = ∞` and `0 < q < ∞`: given a bounded
operator $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,q} \to \mathbb{T}_{\sigma_2,p}$ ($0 < p < \infty$,
$0 < q \le \infty$) whose radial-tail weighted sums vanish in supremum over $n$ as $m \to \infty$,
$W_{\psi,\varphi}$ is compact. -/
private theorem isCompactOperator_weightedComp_into_finite_of_tail {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {q : ℝ≥0∞} (hq : 0 < q) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ q σ₂ hσ₂ p (weightedCompMap ψ φ))
    (hbdd : ∀ᶠ m : ℕ in atTop, BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
            ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal)) ^ p.toReal))
    (htend : Tendsto (fun m : ℕ ↦ ⨆ n : ℕ,
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
            ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal)) ^ p.toReal)
      atTop (𝓝 0)) :
    IsCompactOperator hW.clm := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  rw [isCompactOperator_weightedComp_iff_tendsto_zero hq hp hW]
  intro u ⟨B, hB⟩ hpt
  let B' : ℝ := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hBp : 0 < B' ^ p.toReal := Real.rpow_pos_of_pos hB' _
  let C : ℝ := quasiOpNorm hW.clm ^ p.toReal + 1
  have hC : 0 < C := by
    have : 0 ≤ quasiOpNorm hW.clm ^ p.toReal := Real.rpow_nonneg (quasiOpNorm_nonneg hW.clm) _
    dsimp [C]; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hεp : 0 < ε ^ p.toReal := Real.rpow_pos_of_pos hε _
  obtain ⟨M₀, hM₀_bdd⟩ := Filter.eventually_atTop.mp hbdd
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M₁, hM₁⟩ := htend (ε ^ p.toReal / (3 * B' ^ p.toReal)) (div_pos hεp (by positivity))
  let M : ℕ := max M₀ M₁
  have hM_bdd := hM₀_bdd M (le_max_left M₀ M₁)
  have hM_lt : (⨆ n : ℕ,
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with M ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
            ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal)) ^ p.toReal) <
      ε ^ p.toReal / (3 * B' ^ p.toReal) := by
    have h := hM₁ M (le_max_right M₀ M₁)
    have h0 : 0 ≤ (1 / (levelCard T o 0 : ℝ)) *
        ∑ x ∈ levelSphere T o 0 with M ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
            ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal)) ^ p.toReal :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
        mul_nonneg
          (Real.rpow_nonneg
            (div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) (hσ₁.nonneg (φ x))) _)
          (by positivity))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (h0.trans (le_ciSup hM_bdd 0))] at h
  let S : Finset V := (finite_dist_lt hT o M).toFinset
  have hδ_pos : 0 < ε ^ p.toReal / (3 * C) := div_pos hεp (mul_pos (by norm_num) hC)
  have hfin_ev : ∀ y ∈ S, ∀ᶠ k : ℕ in atTop,
      (σ₁ y * ‖u k y‖) ^ p.toReal < ε ^ p.toReal / (3 * C) := by
    intro y _
    have htend_y : Tendsto (fun k : ℕ ↦ (σ₁ y * ‖u k y‖) ^ p.toReal) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hpr.ne'] using
        (((hpt y).norm.const_mul (σ₁ y)).rpow_const (Or.inr hpr.le))
    filter_upwards [htend_y (Metric.ball_mem_nhds 0 hδ_pos)] with k hk
    change (σ₁ y * ‖u k y‖) ^ p.toReal ∈ Metric.ball (0 : ℝ) (ε ^ p.toReal / (3 * C)) at hk
    have hnn : 0 ≤ (σ₁ y * ‖u k y‖) ^ p.toReal :=
      Real.rpow_nonneg (mul_nonneg (hσ₁.nonneg y) (norm_nonneg _)) _
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_all_finset S hfin_ev)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg' _)]
  have hmean_rpow_le : ∀ n : ℕ,
      levelMean T o σ₂ p.toReal n (hW.clm (u k)) ^ p.toReal ≤ 2 * ε ^ p.toReal / 3 := by
    intro n
    classical
    rw [levelMean_rpow T o hσ₂ hpr n,
      ← Finset.sum_filter_add_sum_filter_not (levelSphere T o n)
        (fun x ↦ M ≤ T.dist o (φ x)), mul_add]
    have htail_part : (1 / (levelCard T o n : ℝ)) *
        (∑ x ∈ levelSphere T o n with M ≤ T.dist o (φ x),
          σ₂ x ^ p.toReal * ‖hW.clm (u k) x‖ ^ p.toReal) ≤ ε ^ p.toReal / 3 := by
      have huk_le : ‖u k‖ ^ p.toReal ≤ B' ^ p.toReal :=
        Real.rpow_le_rpow (norm_nonneg' _) ((hB k).trans (le_max_left B 1)) hpr.le
      have hterm : ∀ x ∈ ({x ∈ levelSphere T o n | M ≤ T.dist o (φ x)} : Finset V),
          σ₂ x ^ p.toReal * ‖hW.clm (u k) x‖ ^ p.toReal ≤
            ((σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
              ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal)) ^ p.toReal) *
              B' ^ p.toReal := by
        intro x _
        have hgrow := norm_apply_le hq (u k) (φ x)
        have hpt_x : σ₂ x * ‖hW.clm (u k) x‖ ≤
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) *
              (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal) * ‖u k‖ := by
          calc
            σ₂ x * ‖hW.clm (u k) x‖ = (σ₂ x * ‖ψ x‖) * ‖u k (φ x)‖ := by
              rw [hW.clm_apply, weightedCompMap_apply, norm_mul, mul_assoc]
            _ ≤ (σ₂ x * ‖ψ x‖) *
                  ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal) / σ₁ (φ x) * ‖u k‖) :=
              mul_le_mul_of_nonneg_left hgrow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _))
            _ = (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) *
                  (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal) * ‖u k‖ := by ring
        have ha_nn : 0 ≤ σ₂ x * ‖ψ x‖ / σ₁ (φ x) :=
          div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) (hσ₁.nonneg (φ x))
        have hc_nn : 0 ≤ (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal) := by positivity
        calc
          σ₂ x ^ p.toReal * ‖hW.clm (u k) x‖ ^ p.toReal
            = (σ₂ x * ‖hW.clm (u k) x‖) ^ p.toReal :=
              (Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _)).symm
          _ ≤ ((σ₂ x * ‖ψ x‖ / σ₁ (φ x)) *
                (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal) * ‖u k‖) ^ p.toReal :=
              Real.rpow_le_rpow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) hpt_x hpr.le
          _ = ((σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
                ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal)) ^ p.toReal) *
                ‖u k‖ ^ p.toReal := by
              rw [Real.mul_rpow (mul_nonneg ha_nn hc_nn) (norm_nonneg' _),
                Real.mul_rpow ha_nn hc_nn]
          _ ≤ _ := mul_le_mul_of_nonneg_left huk_le
              (mul_nonneg (Real.rpow_nonneg ha_nn _) (by positivity))
      calc
        (1 / (levelCard T o n : ℝ)) *
            (∑ x ∈ levelSphere T o n with M ≤ T.dist o (φ x),
              σ₂ x ^ p.toReal * ‖hW.clm (u k) x‖ ^ p.toReal)
          ≤ (1 / (levelCard T o n : ℝ)) *
              (∑ x ∈ levelSphere T o n with M ≤ T.dist o (φ x),
                ((σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
                  ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal)) ^ p.toReal) *
                  B' ^ p.toReal) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = ((1 / (levelCard T o n : ℝ)) *
              ∑ x ∈ levelSphere T o n with M ≤ T.dist o (φ x),
                (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
                  ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / q.toReal)) ^ p.toReal) *
              B' ^ p.toReal := by rw [← Finset.sum_mul, mul_assoc]
        _ ≤ (ε ^ p.toReal / (3 * B' ^ p.toReal)) * B' ^ p.toReal :=
            mul_le_mul_of_nonneg_right ((le_ciSup hM_bdd n).trans hM_lt.le) hBp.le
        _ = ε ^ p.toReal / 3 := by field_simp [hBp.ne']
    have hhead_part : (1 / (levelCard T o n : ℝ)) *
        (∑ x ∈ levelSphere T o n with ¬ M ≤ T.dist o (φ x),
          σ₂ x ^ p.toReal * ‖hW.clm (u k) x‖ ^ p.toReal) ≤ ε ^ p.toReal / 3 := by
      have hterm : ∀ x ∈ ({x ∈ levelSphere T o n | ¬ M ≤ T.dist o (φ x)} : Finset V),
          σ₂ x ^ p.toReal * ‖hW.clm (u k) x‖ ^ p.toReal ≤
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (ε ^ p.toReal / (3 * C)) := by
        intro x hx
        have hlt : T.dist o (φ x) < M := Nat.lt_of_not_le (Finset.mem_filter.mp hx).2
        have hφS : φ x ∈ S := (finite_dist_lt hT o M).mem_toFinset.mpr hlt
        have hsmall := (hN k hk (φ x) hφS).le
        have hpos := hσ₁.pos (φ x)
        have hsplit : σ₂ x * ‖hW.clm (u k) x‖ =
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) * (σ₁ (φ x) * ‖u k (φ x)‖) := by
          rw [hW.clm_apply, weightedCompMap_apply, norm_mul]
          field_simp [hpos.ne']
        rw [← Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _), hsplit,
          Real.mul_rpow (div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) hpos.le)
            (mul_nonneg hpos.le (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left hsmall
          (Real.rpow_nonneg (div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) hpos.le) _)
      have hfull_le : (1 / (levelCard T o n : ℝ)) *
          (∑ x ∈ levelSphere T o n with ¬ M ≤ T.dist o (φ x),
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) ≤ C := by
        have h1 : (1 / (levelCard T o n : ℝ)) *
            (∑ x ∈ levelSphere T o n with ¬ M ≤ T.dist o (φ x),
              (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) ≤
            (1 / (levelCard T o n : ℝ)) *
              ∑ x ∈ levelSphere T o n, (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦
              Real.rpow_nonneg
                (div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) (hσ₁.nonneg (φ x))) _)
            (by positivity)
        exact (h1.trans (fullLevelSum_le_quasiOpNorm_rpow hq hp hp_top hW n)).trans
          (by dsimp [C]; linarith)
      calc
        (1 / (levelCard T o n : ℝ)) *
            (∑ x ∈ levelSphere T o n with ¬ M ≤ T.dist o (φ x),
              σ₂ x ^ p.toReal * ‖hW.clm (u k) x‖ ^ p.toReal)
          ≤ (1 / (levelCard T o n : ℝ)) *
              (∑ x ∈ levelSphere T o n with ¬ M ≤ T.dist o (φ x),
                (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (ε ^ p.toReal / (3 * C))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = ((1 / (levelCard T o n : ℝ)) *
              ∑ x ∈ levelSphere T o n with ¬ M ≤ T.dist o (φ x),
                (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) * (ε ^ p.toReal / (3 * C)) := by
            rw [← Finset.sum_mul, mul_assoc]
        _ ≤ C * (ε ^ p.toReal / (3 * C)) :=
            mul_le_mul_of_nonneg_right hfull_le (by positivity)
        _ = ε ^ p.toReal / 3 := by field_simp [hC.ne']
    linarith
  have hnorm_le : ‖hW.clm (u k)‖ ≤ (2 * ε ^ p.toReal / 3) ^ (1 / p.toReal) := by
    rw [norm_le_iff_levelMean_le hp.ne' hp_top]
    intro n
    have hlhs_nn : 0 ≤ levelMean T o σ₂ p.toReal n (hW.clm (u k)) ^ p.toReal :=
      Real.rpow_nonneg (levelMean_nonneg T o hσ₂ _ n _) _
    calc
      levelMean T o σ₂ p.toReal n (hW.clm (u k))
        = (levelMean T o σ₂ p.toReal n (hW.clm (u k)) ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (levelMean_nonneg T o hσ₂ _ n _), mul_one_div_cancel hpr.ne',
            Real.rpow_one]
      _ ≤ (2 * ε ^ p.toReal / 3) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow hlhs_nn (hmean_rpow_le n) (by positivity)
  calc
    ‖hW.clm (u k)‖ ≤ (2 * ε ^ p.toReal / 3) ^ (1 / p.toReal) := hnorm_le
    _ < (ε ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_lt_rpow (by positivity) (by linarith) (by positivity)
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hpr.ne', Real.rpow_one]

/-- On an infinite locally finite rooted tree, for $0 < p < \infty$, a bounded
weighted composition operator $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,\infty} \to
\mathbb{T}_{\sigma_2,p}$ is compact if and only if
$\sup_{n \in \mathbb{N}} \frac{1}{c_n} \sum_{|x|=n,\, |\varphi(x)| \ge m}
\left(\frac{\sigma_2(x)\|\psi(x)\|}{\sigma_1(\varphi(x))}\right)^p \to 0$ as $m \to \infty$. -/
theorem isCompactOperator_weightedComp_from_top_iff {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (weightedCompMap ψ φ)) :
    IsCompactOperator hW.clm ↔
      Tendsto (fun m : ℕ ↦ ⨆ n : ℕ,
        (1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) atTop (𝓝 0) := by
  constructor
  · exact tendsto_tailLevelSum_of_isCompact ENNReal.zero_lt_top hp hp_top hW
  · intro htail
    refine isCompactOperator_weightedComp_into_finite_of_tail ENNReal.zero_lt_top hp hp_top hW ?_ ?_
    · refine Eventually.of_forall fun m ↦ ?_
      simpa using bddAbove_tailLevelSum_from_top hp hp_top hW m
    · simpa using htail

private theorem isBoundedHardyOp_weightedComp_from_top_of_mem {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V}
    (hΨ : MemWeightedTreeHardy T o σ₂ p (fun x ↦ ψ x / (σ₁ (φ x) : ℂ))) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (weightedCompMap ψ φ) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  rw [isBoundedHardyOp_iff_exists_bound ENNReal.zero_lt_top hp]
  let g : WeightedTreeHardy T hT o σ₂ hσ₂ p := ⟨fun x ↦ ψ x / (σ₁ (φ x) : ℂ), hΨ⟩
  have hmean_le : ∀ (f : WeightedTreeHardy T hT o σ₁ hσ₁ ∞) (n : ℕ),
      levelMean T o σ₂ p.toReal n (weightedCompMap ψ φ ⇑f) ≤ ‖g‖ * ‖f‖ := by
    intro f n
    have hsum_nn₁ : 0 ≤ (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n, σ₂ x ^ p.toReal * ‖g x‖ ^ p.toReal :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (hσ₂.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))
    have hsum_nn₂ : 0 ≤ (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n, σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (hσ₂.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))
    have hsum_le : (1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n, σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal ≤
        ‖f‖ ^ p.toReal * ((1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n, σ₂ x ^ p.toReal * ‖g x‖ ^ p.toReal) := by
      rw [mul_left_comm (‖f‖ ^ p.toReal),
        Finset.mul_sum (levelSphere T o n) _ (‖f‖ ^ p.toReal)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_)
        (show (0 : ℝ) ≤ 1 / (levelCard T o n : ℝ) by positivity)
      have hpos := hσ₁.pos (φ x)
      have hpt : σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖ ≤ ‖f‖ * (σ₂ x * ‖g x‖) := by
        have hfx := mul_norm_apply_le_norm_top f (φ x)
        have hgx : ‖g x‖ = ‖ψ x‖ / σ₁ (φ x) := by
          simp [g, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        calc
          σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖
            = (σ₂ x * (‖ψ x‖ / σ₁ (φ x))) * (σ₁ (φ x) * ‖f (φ x)‖) := by
              rw [weightedCompMap_apply, norm_mul]
              field_simp [hpos.ne']
          _ ≤ (σ₂ x * (‖ψ x‖ / σ₁ (φ x))) * ‖f‖ :=
              mul_le_mul_of_nonneg_left hfx (mul_nonneg (hσ₂.nonneg x) (by positivity))
          _ = ‖f‖ * (σ₂ x * ‖g x‖) := by rw [hgx, mul_comm]
      calc
        σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal
          = (σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖) ^ p.toReal :=
            (Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _)).symm
        _ ≤ (‖f‖ * (σ₂ x * ‖g x‖)) ^ p.toReal :=
            Real.rpow_le_rpow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) hpt hpr.le
        _ = ‖f‖ ^ p.toReal * (σ₂ x ^ p.toReal * ‖g x‖ ^ p.toReal) := by
            rw [Real.mul_rpow (norm_nonneg' f) (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)),
              Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _)]
    calc
      levelMean T o σ₂ p.toReal n (weightedCompMap ψ φ ⇑f)
        ≤ (‖f‖ ^ p.toReal * ((1 / (levelCard T o n : ℝ)) *
            ∑ x ∈ levelSphere T o n, σ₂ x ^ p.toReal * ‖g x‖ ^ p.toReal)) ^ (1 / p.toReal) := by
          rw [levelMean_def]
          exact Real.rpow_le_rpow hsum_nn₂ hsum_le (by positivity)
      _ = ‖f‖ * levelMean T o σ₂ p.toReal n g := by
          rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg' f) _) hsum_nn₁,
            ← Real.rpow_mul (norm_nonneg' f), mul_one_div_cancel hpr.ne', Real.rpow_one,
            levelMean_def]
      _ ≤ ‖f‖ * ‖g‖ := mul_le_mul_of_nonneg_left (levelMean_le_norm hp.ne' hp_top g n)
          (norm_nonneg' f)
      _ = ‖g‖ * ‖f‖ := mul_comm _ _
  refine ⟨fun f ↦ (memWeightedTreeHardy_iff_bddAbove T o σ₂ hp.ne' hp_top).mpr
    ⟨‖g‖ * ‖f‖, by rintro _ ⟨n, rfl⟩; exact hmean_le f n⟩, ‖g‖, norm_nonneg' g, fun f ↦ ?_⟩
  rw [hardyNorm_of_ne_zero_of_ne_top T o σ₂ hp.ne' hp_top]
  exact ciSup_le (hmean_le f)

private theorem isBoundedHardyOp_mul_from_top_of_mem {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ}
    (hΨ : MemWeightedTreeHardy T o σ₂ p (fun x ↦ ψ x / (σ₁ x : ℂ))) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (mulMap ψ) := by
  rw [mulMap_eq_weightedCompMap]
  exact isBoundedHardyOp_weightedComp_from_top_of_mem hp hp_top hΨ

/-- On an infinite locally finite rooted tree, for $0 < p < \infty$, a weighted composition map
$W_{\psi,\varphi}$ mapping $\mathbb{T}_{\sigma_1,\infty}$ into $\mathbb{T}_{\sigma_2,p}$ defines a
compact operator if and only if
$\sup_{n \in \mathbb{N}} \frac{1}{c_n} \sum_{|x|=n,\, |\varphi(x)| \ge m}
\left(\frac{\sigma_2(x)\|\psi(x)\|}{\sigma_1(\varphi(x))}\right)^p \to 0$ as $m \to \infty$. -/
theorem isCompactHardyOp_weightedComp_from_top_iff {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V}
    (hmaps : ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ ∞,
      MemWeightedTreeHardy T o σ₂ p (weightedCompMap ψ φ ⇑f)) :
    IsCompactHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (weightedCompMap ψ φ) ↔
      Tendsto (fun m : ℕ ↦ ⨆ n : ℕ,
        (1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) atTop (𝓝 0) := by
  have hΨ : MemWeightedTreeHardy T o σ₂ p (fun x ↦ ψ x / (σ₁ (φ x) : ℂ)) := by
    have hfun : weightedCompMap ψ φ ⇑(invWeightFun T hT o σ₁ hσ₁ ENNReal.zero_lt_top) =
        fun x ↦ ψ x / (σ₁ (φ x) : ℂ) := by
      ext x
      rw [weightedCompMap_apply, invWeightFun_apply, mul_one_div]
    exact hfun ▸ hmaps (invWeightFun T hT o σ₁ hσ₁ ENNReal.zero_lt_top)
  have hW := isBoundedHardyOp_weightedComp_from_top_of_mem
    (hT := hT) (hσ₁ := hσ₁) (hσ₂ := hσ₂) hp hp_top hΨ
  rw [isCompactHardyOp_iff_of_isBounded hW]
  exact isCompactOperator_weightedComp_from_top_iff hp hp_top hW

/-- On an infinite locally finite rooted tree, for $0 < p < \infty$, the
multiplication operator $M_\psi : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,p}$ is
compact if and only if $M_{\sigma_2,p}(n, \psi / \sigma_1) \to 0$ as $n \to \infty$. -/
theorem isCompactHardyOp_mul_from_top_iff {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} :
    IsCompactHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (mulMap ψ) ↔
      Tendsto (fun n : ℕ ↦ levelMean T o σ₂ p.toReal n (fun x ↦ ψ x / (σ₁ x : ℂ)))
        atTop (𝓝 0) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  have htail_eq : ∀ m n : ℕ,
      (1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n with m ≤ T.dist o x,
            (σ₂ x * ‖ψ x‖ / σ₁ x) ^ p.toReal =
        if m ≤ n then levelMean T o σ₂ p.toReal n (fun x ↦ ψ x / (σ₁ x : ℂ)) ^ p.toReal
        else 0 := by
    intro m n
    by_cases hmn : m ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmn h, levelMean_rpow T o hσ₂ hpr n]
      congr 1
      have hfilt : ({x ∈ levelSphere T o n | m ≤ T.dist o x} : Finset V) = levelSphere T o n :=
        Finset.filter_true_of_mem fun x hx ↦ by rw [(mem_levelSphere hT o n).mp hx]; exact hmn
      rw [hfilt]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hpos := hσ₁.pos x
      rw [← Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _), norm_div, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, mul_div_assoc]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
      have hfilt : ({x ∈ levelSphere T o n | m ≤ T.dist o x} : Finset V) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        rw [(mem_levelSphere hT o n).mp hx]
        exact hmn
      simp [hfilt]
  constructor
  · intro hc
    have hb : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (weightedCompMap ψ id) :=
      mulMap_eq_weightedCompMap ψ ▸ hc.isBoundedHardyOp
    have hcomp : IsCompactOperator hb.clm := by
      rwa [← isCompactHardyOp_iff_of_isBounded hb, ← mulMap_eq_weightedCompMap]
    have htail := (isCompactOperator_weightedComp_from_top_iff hp hp_top hb).mp hcomp
    have hrpow_tend : Tendsto
        (fun m : ℕ ↦ levelMean T o σ₂ p.toReal m (fun x ↦ ψ x / (σ₁ x : ℂ)) ^ p.toReal)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun m ↦ Real.rpow_nonneg (levelMean_nonneg T o hσ₂ _ m _) _)
        (fun m ↦ ?_) htail
      have hbdd := bddAbove_tailLevelSum_from_top hp hp_top hb m
      have hval := le_ciSup hbdd m
      dsimp only [id_eq] at hval
      rwa [htail_eq m m, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h] at hval
    have h1 := hrpow_tend.rpow_const (Or.inr (one_div_nonneg.mpr hpr.le))
    rw [Real.zero_rpow (one_div_ne_zero hpr.ne')] at h1
    refine h1.congr fun m ↦ ?_
    rw [← Real.rpow_mul (levelMean_nonneg T o hσ₂ _ m _), mul_one_div_cancel hpr.ne',
      Real.rpow_one]
  · intro ht
    have hbdd_mean : BddAbove
        (Set.range fun n : ℕ ↦ levelMean T o σ₂ p.toReal n (fun x ↦ ψ x / (σ₁ x : ℂ))) := by
      rw [Metric.tendsto_atTop] at ht
      obtain ⟨M, hM⟩ := ht 1 zero_lt_one
      have hfin : ((fun n : ℕ ↦ levelMean T o σ₂ p.toReal n (fun x ↦ ψ x / (σ₁ x : ℂ))) ''
          {n : ℕ | n < M}).Finite := (Set.finite_lt_nat M).image _
      obtain ⟨B, hB⟩ := hfin.bddAbove
      refine ⟨max B 1, ?_⟩
      rintro _ ⟨n, rfl⟩
      by_cases hlt : n < M
      · exact (hB ⟨n, hlt, rfl⟩).trans (le_max_left B 1)
      · have hdist := hM n (Nat.le_of_not_lt hlt)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (levelMean_nonneg T o hσ₂ _ n _)] at hdist
        exact hdist.le.trans (le_max_right B 1)
    have hΨ : MemWeightedTreeHardy T o σ₂ p (fun x ↦ ψ x / (σ₁ x : ℂ)) :=
      (memWeightedTreeHardy_iff_bddAbove T o σ₂ hp.ne' hp_top).mpr hbdd_mean
    have hb := isBoundedHardyOp_mul_from_top_of_mem (hT := hT) (hσ₁ := hσ₁) (hσ₂ := hσ₂)
      hp hp_top hΨ
    rw [isCompactHardyOp_iff_of_isBounded hb]
    have hb' : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (weightedCompMap ψ id) :=
      mulMap_eq_weightedCompMap ψ ▸ hb
    have heq : hb.clm = hb'.clm :=
      hb'.clm_unique fun f ↦ by rw [hb.coe_clm_apply, mulMap_eq_weightedCompMap]
    rw [heq, isCompactOperator_weightedComp_from_top_iff hp hp_top hb', Metric.tendsto_atTop]
    intro ε hε
    have hrpow_tend : Tendsto
        (fun n : ℕ ↦ levelMean T o σ₂ p.toReal n (fun x ↦ ψ x / (σ₁ x : ℂ)) ^ p.toReal)
        atTop (𝓝 0) := by
      simpa [Real.zero_rpow hpr.ne'] using ht.rpow_const (Or.inr hpr.le)
    rw [Metric.tendsto_atTop] at hrpow_tend
    obtain ⟨N, hN⟩ := hrpow_tend (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hnn : 0 ≤ ⨆ n : ℕ,
        (1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n with m ≤ T.dist o (id x),
            (σ₂ x * ‖ψ x‖ / σ₁ (id x)) ^ p.toReal := by
      rw [← norm_clm_tailInvWeightFun_rpow ENNReal.zero_lt_top hp hp_top hb' m]
      exact Real.rpow_nonneg (norm_nonneg' _) _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hub : (⨆ n : ℕ,
        (1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n with m ≤ T.dist o (id x),
            (σ₂ x * ‖ψ x‖ / σ₁ (id x)) ^ p.toReal) ≤ ε / 2 := by
      refine ciSup_le fun n ↦ ?_
      dsimp only [id_eq]
      rw [htail_eq m n]
      split_ifs with hmn
      · have hdist := hN n (hm.trans hmn)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (Real.rpow_nonneg (levelMean_nonneg T o hσ₂ _ n _) _)] at hdist
        exact hdist.le
      · positivity
    exact hub.trans_lt (half_lt_self hε)

/-- Sufficient compactness condition: on an infinite locally finite rooted tree, for
$0 < p < \infty$, a bounded weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ is compact if the
levelwise weighted radial-tail sums are eventually bounded above in $n$ and their suprema converge
to $0$ as $m \to \infty$. -/
theorem isCompactOperator_weightedComp_of_tailWeightedSum_tendsto_zero {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V}
    {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂}
    {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ))
    (hbdd : ∀ᶠ m : ℕ in atTop, BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o (T.dist o (φ x)) : ℝ)))
    (htend : Tendsto (fun m : ℕ ↦ ⨆ n : ℕ,
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o (T.dist o (φ x)) : ℝ))
      atTop (𝓝 0)) :
    IsCompactOperator hW.clm := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  have hcard : ∀ x : V, ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)) ^ p.toReal =
      (levelCard T o (T.dist o (φ x)) : ℝ) := fun x ↦ by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hpr.ne', Real.rpow_one]
  refine isCompactOperator_weightedComp_into_finite_of_tail hp hp hp_top hW ?_ ?_
  · simpa only [hcard] using hbdd
  · simpa only [hcard] using htend

/-- Necessary compactness condition: on an infinite locally finite rooted tree, for
$0 < p < \infty$, if a bounded weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ is compact, then
$\sup_{n \in \mathbb{N}} \frac{1}{c_n} \sum_{|x|=n,\, |\varphi(x)| \ge m}
\left(\frac{\sigma_2(x)\|\psi(x)\|}{\sigma_1(\varphi(x))}\right)^p \to 0$ as $m \to \infty$. -/
theorem tendsto_tailSum_zero_of_isCompactOperator_weightedComp {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ))
    (hc : IsCompactOperator hW.clm) :
    Tendsto (fun m : ℕ ↦ ⨆ n : ℕ,
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) atTop (𝓝 0) :=
  tendsto_tailLevelSum_of_isCompact hp hp hp_top hW hc

private theorem isBoundedHardyOp_weightedComp_of_mapsTo_of_tailWeightedSum {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
    {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂}
    {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V}
    (hmaps : ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p,
      MemWeightedTreeHardy T o σ₂ p (weightedCompMap ψ φ ⇑f))
    (hbdd : ∀ᶠ m : ℕ in atTop, BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o (T.dist o (φ x)) : ℝ))) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  obtain ⟨M, ⟨B_tail, hB_tail⟩⟩ := hbdd.exists
  let Bt : ℝ := max B_tail 0
  have hBt_nn : 0 ≤ Bt := le_max_right B_tail 0
  let u₁ := invWeightFun T hT o σ₁ hσ₁ hp
  let g : WeightedTreeHardy T hT o σ₂ hσ₂ p := ⟨weightedCompMap ψ φ ⇑u₁, hmaps u₁⟩
  have hg_sum : ∀ n : ℕ,
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n, (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal ≤ ‖g‖ ^ p.toReal := by
    intro n
    have hmean : (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n, (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal =
        levelMean T o σ₂ p.toReal n g ^ p.toReal := by
      rw [levelMean_rpow T o hσ₂ hpr n]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hpos := hσ₁.pos (φ x)
      have hnorm : σ₂ x * ‖g x‖ = σ₂ x * ‖ψ x‖ / σ₁ (φ x) := by
        change σ₂ x * ‖weightedCompMap ψ φ ⇑u₁ x‖ = _
        rw [weightedCompMap_apply, invWeightFun_apply, norm_mul, norm_div, norm_one,
          Complex.norm_real, Real.norm_of_nonneg hpos.le]
        ring
      rw [← Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _), hnorm]
    rw [hmean]
    exact Real.rpow_le_rpow (levelMean_nonneg T o hσ₂ _ n g)
      (levelMean_le_norm hp.ne' hp_top g n) hpr.le
  let C_card : ℝ := ∑ k ∈ Finset.range M, (levelCard T o k : ℝ)
  have hC_nn : 0 ≤ C_card := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let K : ℝ := Bt + ‖g‖ ^ p.toReal * C_card
  have hK_nn : 0 ≤ K := add_nonneg hBt_nn (mul_nonneg (Real.rpow_nonneg (norm_nonneg' g) _) hC_nn)
  have hfull_le : ∀ n : ℕ,
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n,
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o (T.dist o (φ x)) : ℝ) ≤ K := by
    intro n
    classical
    rw [← Finset.sum_filter_add_sum_filter_not (levelSphere T o n)
      (fun x ↦ M ≤ T.dist o (φ x)), mul_add]
    have htail_le : (1 / (levelCard T o n : ℝ)) *
        (∑ x ∈ levelSphere T o n with M ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o (T.dist o (φ x)) : ℝ)) ≤ Bt :=
      (hB_tail ⟨n, rfl⟩).trans (le_max_left B_tail 0)
    have hhead_le : (1 / (levelCard T o n : ℝ)) *
        (∑ x ∈ levelSphere T o n with ¬ M ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o (T.dist o (φ x)) : ℝ)) ≤
        ‖g‖ ^ p.toReal * C_card := by
      have hterm : ∀ x ∈ ({x ∈ levelSphere T o n | ¬ M ≤ T.dist o (φ x)} : Finset V),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o (T.dist o (φ x)) : ℝ) ≤
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * C_card := by
        intro x hx
        have hlt : T.dist o (φ x) < M := Nat.lt_of_not_le (Finset.mem_filter.mp hx).2
        have hc_le : (levelCard T o (T.dist o (φ x)) : ℝ) ≤ C_card :=
          Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr hlt)
        exact mul_le_mul_of_nonneg_left hc_le
          (Real.rpow_nonneg
            (div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) (hσ₁.nonneg (φ x))) _)
      have hsub_le : (1 / (levelCard T o n : ℝ)) *
          (∑ x ∈ levelSphere T o n with ¬ M ≤ T.dist o (φ x),
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) ≤ ‖g‖ ^ p.toReal :=
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦
            Real.rpow_nonneg
              (div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) (hσ₁.nonneg (φ x))) _)
          (by positivity)).trans (hg_sum n)
      calc
        (1 / (levelCard T o n : ℝ)) *
            (∑ x ∈ levelSphere T o n with ¬ M ≤ T.dist o (φ x),
              (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o (T.dist o (φ x)) : ℝ))
          ≤ (1 / (levelCard T o n : ℝ)) *
              (∑ x ∈ levelSphere T o n with ¬ M ≤ T.dist o (φ x),
                (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * C_card) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = ((1 / (levelCard T o n : ℝ)) *
              ∑ x ∈ levelSphere T o n with ¬ M ≤ T.dist o (φ x),
                (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) * C_card := by
            rw [← Finset.sum_mul, mul_assoc]
        _ ≤ ‖g‖ ^ p.toReal * C_card := mul_le_mul_of_nonneg_right hsub_le hC_nn
    exact add_le_add htail_le hhead_le
  rw [isBoundedHardyOp_iff_exists_bound hp hp]
  refine ⟨hmaps, K ^ (1 / p.toReal), Real.rpow_nonneg hK_nn _, fun f ↦ ?_⟩
  rw [hardyNorm_of_ne_zero_of_ne_top T o σ₂ hp.ne' hp_top]
  refine ciSup_le fun n ↦ ?_
  have hrpow : levelMean T o σ₂ p.toReal n (weightedCompMap ψ φ ⇑f) ^ p.toReal ≤
      K * ‖f‖ ^ p.toReal := by
    rw [levelMean_rpow T o hσ₂ hpr n]
    have hterm : ∀ x ∈ levelSphere T o n,
        σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal ≤
          ((σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
            (levelCard T o (T.dist o (φ x)) : ℝ)) * ‖f‖ ^ p.toReal := by
      intro x _
      have hgrow := norm_apply_le hp f (φ x)
      have hpt : σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖ ≤
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) *
            (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) * ‖f‖ := by
        calc
          σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖
            = (σ₂ x * ‖ψ x‖) * ‖f (φ x)‖ := by rw [weightedCompMap_apply, norm_mul, mul_assoc]
          _ ≤ (σ₂ x * ‖ψ x‖) *
                ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) / σ₁ (φ x) * ‖f‖) :=
              mul_le_mul_of_nonneg_left hgrow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _))
          _ = (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) *
                (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) * ‖f‖ := by ring
      have ha_nn : 0 ≤ σ₂ x * ‖ψ x‖ / σ₁ (φ x) :=
        div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) (hσ₁.nonneg (φ x))
      have hc_nn : 0 ≤ (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) := by positivity
      calc
        σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal
          = (σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖) ^ p.toReal :=
            (Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _)).symm
        _ ≤ ((σ₂ x * ‖ψ x‖ / σ₁ (φ x)) *
              (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) * ‖f‖) ^ p.toReal :=
            Real.rpow_le_rpow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) hpt hpr.le
        _ = ((σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
              (levelCard T o (T.dist o (φ x)) : ℝ)) * ‖f‖ ^ p.toReal := by
            rw [Real.mul_rpow (mul_nonneg ha_nn hc_nn) (norm_nonneg' f),
              Real.mul_rpow ha_nn hc_nn, ← Real.rpow_mul (Nat.cast_nonneg _),
              one_div_mul_cancel hpr.ne', Real.rpow_one]
    calc
      (1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n, σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal
        ≤ (1 / (levelCard T o n : ℝ)) *
            ∑ x ∈ levelSphere T o n,
              ((σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
                (levelCard T o (T.dist o (φ x)) : ℝ)) * ‖f‖ ^ p.toReal :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = ((1 / (levelCard T o n : ℝ)) *
            ∑ x ∈ levelSphere T o n,
              (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
                (levelCard T o (T.dist o (φ x)) : ℝ)) * ‖f‖ ^ p.toReal := by
          rw [← Finset.sum_mul, mul_assoc]
      _ ≤ K * ‖f‖ ^ p.toReal :=
          mul_le_mul_of_nonneg_right (hfull_le n) (Real.rpow_nonneg (norm_nonneg' f) _)
  have hlhs_nn : 0 ≤ levelMean T o σ₂ p.toReal n (weightedCompMap ψ φ ⇑f) ^ p.toReal :=
    Real.rpow_nonneg (levelMean_nonneg T o hσ₂ _ n _) _
  calc
    levelMean T o σ₂ p.toReal n (weightedCompMap ψ φ ⇑f)
      = (levelMean T o σ₂ p.toReal n (weightedCompMap ψ φ ⇑f) ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← Real.rpow_mul (levelMean_nonneg T o hσ₂ _ n _), mul_one_div_cancel hpr.ne',
          Real.rpow_one]
    _ ≤ (K * ‖f‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow hlhs_nn hrpow (by positivity)
    _ = K ^ (1 / p.toReal) * ‖f‖ := by
        rw [Real.mul_rpow hK_nn (Real.rpow_nonneg (norm_nonneg' f) _),
          ← Real.rpow_mul (norm_nonneg' f), mul_one_div_cancel hpr.ne', Real.rpow_one]

/-- Sufficient compactness condition on `IsCompactHardyOp`: on an infinite locally finite rooted
tree, for $0 < p < \infty$, a weighted composition map $W_{\psi,\varphi}$ mapping
$\mathbb{T}_{\sigma_1,p}$ into $\mathbb{T}_{\sigma_2,p}$ defines a compact operator if the
levelwise weighted radial-tail sums are eventually bounded above in $n$ and their suprema converge
to $0$ as $m \to \infty$. -/
theorem isCompactHardyOp_weightedComp_of_tailWeightedSum_tendsto_zero {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V}
    {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂}
    {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V}
    (hmaps : ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p,
      MemWeightedTreeHardy T o σ₂ p (weightedCompMap ψ φ ⇑f))
    (hbdd : ∀ᶠ m : ℕ in atTop, BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o (T.dist o (φ x)) : ℝ)))
    (htend : Tendsto (fun m : ℕ ↦ ⨆ n : ℕ,
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o (T.dist o (φ x)) : ℝ))
      atTop (𝓝 0)) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ) := by
  have hW := isBoundedHardyOp_weightedComp_of_mapsTo_of_tailWeightedSum
    (hσ₂ := hσ₂) hp hp_top hmaps hbdd
  rw [isCompactHardyOp_iff_of_isBounded hW]
  exact isCompactOperator_weightedComp_of_tailWeightedSum_tendsto_zero hp hp_top hW hbdd htend

/-- Necessary compactness condition on `IsCompactHardyOp`: on an infinite locally finite rooted
tree, for $0 < p < \infty$, if $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to
\mathbb{T}_{\sigma_2,p}$ is compact, then
$\sup_{n \in \mathbb{N}} \frac{1}{c_n} \sum_{|x|=n,\, |\varphi(x)| \ge m}
\left(\frac{\sigma_2(x)\|\psi(x)\|}{\sigma_1(\varphi(x))}\right)^p \to 0$ as $m \to \infty$. -/
theorem tendsto_tailSum_zero_of_isCompactHardyOp_weightedComp {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V}
    (hc : IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ)) :
    Tendsto (fun m : ℕ ↦ ⨆ n : ℕ,
      (1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n with m ≤ T.dist o (φ x),
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal) atTop (𝓝 0) :=
  tendsto_tailSum_zero_of_isCompactOperator_weightedComp hp hp_top hc.isBoundedHardyOp
    ((isCompactHardyOp_iff_of_isBounded hc.isBoundedHardyOp).mp hc)

/-! ### Compact multiplication and identity operators on $\mathbb{T}_{\sigma,p}$ -/

/-- Radial finite-support truncation $\psi_n(x) = \psi(x)$ for $|x| < n$ and $0$ otherwise. -/
noncomputable def truncMulSymbol {V : Type*} (T : SimpleGraph V) (o : V) (ψ : V → ℂ) (n : ℕ)
    (x : V) : ℂ :=
  if T.dist o x < n then ψ x else 0

theorem truncMulSymbol_def {V : Type*} (T : SimpleGraph V) (o : V) (ψ : V → ℂ) (n : ℕ) :
    truncMulSymbol T o ψ n = fun x ↦ if T.dist o x < n then ψ x else 0 := by rfl

@[simp]
theorem truncMulSymbol_apply {V : Type*} (T : SimpleGraph V) (o : V) (ψ : V → ℂ) (n : ℕ)
    (x : V) :
    truncMulSymbol T o ψ n x = if T.dist o x < n then ψ x else 0 := by rfl

private theorem isBoundedHardyOp_mul_of_bddAbove {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂}
    {p : ℝ≥0∞} (hp : 0 < p) {ψ : V → ℂ}
    (hB : BddAbove (Set.range fun x : V ↦ σ₂ x / σ₁ x * ‖ψ x‖)) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (mulMap ψ) ∧
      ∀ (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (mulMap ψ)),
        quasiOpNorm h.clm ≤ ⨆ x : V, σ₂ x / σ₁ x * ‖ψ x‖ := by
  let M : ℝ := ⨆ x : V, σ₂ x / σ₁ x * ‖ψ x‖
  have hM_nn : 0 ≤ M :=
    (mul_nonneg (div_nonneg (hσ₂.nonneg o) (hσ₁.nonneg o)) (norm_nonneg _)).trans (le_ciSup hB o)
  have hpt : ∀ (f : WeightedTreeHardy T hT o σ₁ hσ₁ p) (x : V),
      σ₂ x * ‖mulMap ψ ⇑f x‖ ≤ M * (σ₁ x * ‖f x‖) := by
    intro f x
    have hpos := hσ₁.pos x
    calc
      σ₂ x * ‖mulMap ψ ⇑f x‖ = (σ₂ x / σ₁ x * ‖ψ x‖) * (σ₁ x * ‖f x‖) := by
        rw [mulMap_apply, norm_mul]
        field_simp [hpos.ne']
      _ ≤ M * (σ₁ x * ‖f x‖) :=
        mul_le_mul_of_nonneg_right (le_ciSup hB x) (mul_nonneg hpos.le (norm_nonneg _))
  have hbound : ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p,
      MemWeightedTreeHardy T o σ₂ p (mulMap ψ ⇑f) ∧ hardyNorm T o σ₂ p (mulMap ψ ⇑f) ≤ M * ‖f‖ := by
    intro f
    rcases eq_or_ne p ∞ with rfl | hp_top
    · have hub : ∀ x : V, σ₂ x * ‖mulMap ψ ⇑f x‖ ≤ M * ‖f‖ := fun x ↦
        (hpt f x).trans (mul_le_mul_of_nonneg_left (mul_norm_apply_le_norm_top f x) hM_nn)
      refine ⟨(memWeightedTreeHardy_top_iff T o σ₂).mpr
        ⟨M * ‖f‖, by rintro _ ⟨x, rfl⟩; exact hub x⟩, ?_⟩
      have : Nonempty V := ⟨o⟩
      rw [hardyNorm_top]
      exact ciSup_le hub
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
      have hub : ∀ n : ℕ, levelMean T o σ₂ p.toReal n (mulMap ψ ⇑f) ≤ M * ‖f‖ := by
        intro n
        have hsum_nn₁ : 0 ≤ (1 / (levelCard T o n : ℝ)) *
            ∑ x ∈ levelSphere T o n, σ₁ x ^ p.toReal * ‖f x‖ ^ p.toReal :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
            mul_nonneg (Real.rpow_nonneg (hσ₁.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))
        have hsum_nn₂ : 0 ≤ (1 / (levelCard T o n : ℝ)) *
            ∑ x ∈ levelSphere T o n, σ₂ x ^ p.toReal * ‖mulMap ψ ⇑f x‖ ^ p.toReal :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
            mul_nonneg (Real.rpow_nonneg (hσ₂.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))
        have hsum_le : (1 / (levelCard T o n : ℝ)) *
              ∑ x ∈ levelSphere T o n, σ₂ x ^ p.toReal * ‖mulMap ψ ⇑f x‖ ^ p.toReal ≤
            M ^ p.toReal * ((1 / (levelCard T o n : ℝ)) *
              ∑ x ∈ levelSphere T o n, σ₁ x ^ p.toReal * ‖f x‖ ^ p.toReal) := by
          rw [mul_left_comm (M ^ p.toReal),
            Finset.mul_sum (levelSphere T o n) _ (M ^ p.toReal)]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_)
            (show (0 : ℝ) ≤ 1 / (levelCard T o n : ℝ) by positivity)
          calc
            σ₂ x ^ p.toReal * ‖mulMap ψ ⇑f x‖ ^ p.toReal
              = (σ₂ x * ‖mulMap ψ ⇑f x‖) ^ p.toReal :=
                (Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _)).symm
            _ ≤ (M * (σ₁ x * ‖f x‖)) ^ p.toReal :=
                Real.rpow_le_rpow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) (hpt f x) hpr.le
            _ = M ^ p.toReal * (σ₁ x ^ p.toReal * ‖f x‖ ^ p.toReal) := by
                rw [Real.mul_rpow hM_nn (mul_nonneg (hσ₁.nonneg x) (norm_nonneg _)),
                  Real.mul_rpow (hσ₁.nonneg x) (norm_nonneg _)]
        calc
          levelMean T o σ₂ p.toReal n (mulMap ψ ⇑f)
            ≤ (M ^ p.toReal * ((1 / (levelCard T o n : ℝ)) *
                ∑ x ∈ levelSphere T o n, σ₁ x ^ p.toReal * ‖f x‖ ^ p.toReal)) ^ (1 / p.toReal) := by
              rw [levelMean_def]
              exact Real.rpow_le_rpow hsum_nn₂ hsum_le (by positivity)
          _ = M * levelMean T o σ₁ p.toReal n f := by
              rw [Real.mul_rpow (Real.rpow_nonneg hM_nn _) hsum_nn₁, ← Real.rpow_mul hM_nn,
                mul_one_div_cancel hpr.ne', Real.rpow_one, levelMean_def]
          _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_left (levelMean_le_norm hp.ne' hp_top f n) hM_nn
      refine ⟨(memWeightedTreeHardy_iff_bddAbove T o σ₂ hp.ne' hp_top).mpr
        ⟨M * ‖f‖, by rintro _ ⟨n, rfl⟩; exact hub n⟩, ?_⟩
      rw [hardyNorm_of_ne_zero_of_ne_top T o σ₂ hp.ne' hp_top]
      exact ciSup_le hub
  refine ⟨(isBoundedHardyOp_iff_exists_bound hp hp).mpr
    ⟨fun f ↦ (hbound f).1, M, hM_nn, fun f ↦ (hbound f).2⟩, fun h ↦ ?_⟩
  refine quasiOpNorm_le_bound hp hp h.clm hM_nn fun f ↦ ?_
  rw [norm_def, h.coe_clm_apply]
  exact (hbound f).2

/-- Rank-one point-evaluation continuous linear map $f \mapsto f(x) \in \mathbb{C}$. -/
private noncomputable def evalPointCLM {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ : V → ℝ} {hσ : IsWeight σ} {p : ℝ≥0∞} (hp : 0 < p) (x : V) :
    WeightedTreeHardy T hT o σ hσ p →L[ℂ] ℂ where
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

private noncomputable def smulConstCLM {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ : V → ℝ} {hσ : IsWeight σ} {p : ℝ≥0∞} (hp : 0 < p)
    (g : WeightedTreeHardy T hT o σ hσ p) :
    ℂ →L[ℂ] WeightedTreeHardy T hT o σ hσ p where
  toFun c := c • g
  map_add' a b := add_smul a b g
  map_smul' a b := mul_smul a b g
  cont := by
    let L : ℂ →+ WeightedTreeHardy T hT o σ hσ p :=
      { toFun := fun c ↦ c • g, map_zero' := zero_smul ℂ g,
        map_add' := fun a b ↦ add_smul a b g }
    refine continuous_of_continuousAt_zero L ?_
    rw [ContinuousAt, map_zero]
    change Tendsto (fun c : ℂ ↦ c • g) (𝓝 0) (𝓝 0)
    rw [(nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ) (hσ := hσ)
      hp).tendsto_right_iff]
    intro ε hε
    have hg_lt : ‖g‖ < ‖g‖ + 1 := lt_add_one ‖g‖
    have hden : 0 < ‖g‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg' g) zero_lt_one
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (div_pos hε hden)] with c hc
    rw [Metric.mem_ball, dist_zero_right] at hc
    calc
      ‖c • g‖ = ‖c‖ * ‖g‖ := norm_smul' hp c g
      _ ≤ ‖c‖ * (‖g‖ + 1) := mul_le_mul_of_nonneg_left hg_lt.le (norm_nonneg c)
      _ < (ε / (‖g‖ + 1)) * (‖g‖ + 1) := mul_lt_mul_of_pos_right hc hden
      _ = ε := div_mul_cancel₀ ε hden.ne'

/-- Each radially truncated multiplication operator $M_{\psi_n} : \mathbb{T}_{\sigma_1,p} \to
\mathbb{T}_{\sigma_2,p}$ ($0 < p \le \infty$) is a finite-rank compact operator. -/
theorem isCompactHardyOp_mul_truncMulSymbol {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂}
    {p : ℝ≥0∞} (hp : 0 < p) (ψ : V → ℂ) (n : ℕ) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (mulMap (truncMulSymbol T o ψ n)) := by
  let S : Finset V := (finite_dist_lt hT o n).toFinset
  let rk1 : V → WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ p :=
    fun y ↦ (smulConstCLM hp (ψ y • pointIndicator T hT o σ₂ hσ₂ p y)).comp (evalPointCLM hp y)
  have hrk1_comp : ∀ y : V, IsCompactOperator (rk1 y) := fun y ↦
    (isCompactOperator_of_locallyCompactSpace_dom (evalPointCLM hp y)).clm_comp
      (smulConstCLM hp (ψ y • pointIndicator T hT o σ₂ hσ₂ p y))
  let W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ p :=
    ∑ y ∈ S, rk1 y
  have hW_comp : IsCompactOperator W := by
    change IsCompactOperator (⇑(∑ y ∈ S, rk1 y))
    have hsum_comp : ∀ t : Finset V, IsCompactOperator (⇑(∑ y ∈ t, rk1 y)) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using isCompactOperator_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hrk1_comp a).add ih
    exact hsum_comp S
  rw [isCompactHardyOp_def]
  refine ⟨W, fun f ↦ ?_, hW_comp⟩
  ext x
  have hsum_apply : ∀ (t : Finset V) (x : V),
      (∑ y ∈ t, rk1 y) f x = ∑ y ∈ t, rk1 y f x := by
    classical
    intro t x
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, _root_.add_apply, add_apply, ih]
  rw [hsum_apply S x, mulMap_apply, truncMulSymbol_apply]
  by_cases hlt : T.dist o x < n
  · have hxS : x ∈ S := (finite_dist_lt hT o n).mem_toFinset.mpr hlt
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Finset.sum_eq_single x]
    · simp [rk1, smulConstCLM, evalPointCLM, mul_comm]
    · intro y _ hyx
      have hne : x ≠ y := Ne.symm hyx
      simp [rk1, smulConstCLM, evalPointCLM, pointIndicator_apply_of_ne T hT o σ₂ hσ₂ p hne]
    · intro hx; exact absurd hxS hx
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, zero_mul]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hy_lt : T.dist o y < n := (finite_dist_lt hT o n).mem_toFinset.mp hy
    have hne : x ≠ y := fun hxy ↦ hlt (hxy ▸ hy_lt)
    simp [rk1, smulConstCLM, evalPointCLM, pointIndicator_apply_of_ne T hT o σ₂ hσ₂ p hne]

/-- For $0 < p \le \infty$, the multiplication operator
$M_\psi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ is compact if and only if
$\frac{\sigma_2(x)}{\sigma_1(x)} \|\psi(x)\| \to 0$ as $|x| \to \infty$. -/
theorem isCompactHardyOp_mul_iff {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂}
    {p : ℝ≥0∞} (hp : 0 < p) {ψ : V → ℂ} :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (mulMap ψ) ↔
      Tendsto (fun x : V ↦ σ₂ x / σ₁ x * ‖ψ x‖) (Filter.comap (T.dist o) atTop) (𝓝 0) := by
  constructor
  · intro hc
    have hb : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ id) :=
      mulMap_eq_weightedCompMap ψ ▸ hc.isBoundedHardyOp
    have hcomp : IsCompactOperator hb.clm := by
      rwa [← isCompactHardyOp_iff_of_isBounded hb, ← mulMap_eq_weightedCompMap]
    have hseq := (isCompactOperator_weightedComp_iff_tendsto_zero hp hp hb).mp hcomp
    rw [tendsto_zero_comap_dist_iff T o
      (fun x ↦ mul_nonneg (div_nonneg (hσ₂.nonneg x) (hσ₁.nonneg x)) (norm_nonneg _))]
    intro ε hε
    by_contra hnot
    push Not at hnot
    choose y hy_dist hy_ge using hnot
    let u : ℕ → WeightedTreeHardy T hT o σ₁ hσ₁ p := fun k ↦
      normalizedPoint T hT o σ₁ hσ₁ p (y k)
    have hu_bdd : ∃ B : ℝ, ∀ k : ℕ, ‖u k‖ ≤ B :=
      ⟨1, fun k ↦ (norm_normalizedPoint T hT o σ₁ hσ₁ hp (y k)).le⟩
    have hu_pt : ∀ x : V, Tendsto (fun k ↦ u k x) atTop (𝓝 0) := by
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (T.dist o x)] with k hk
      have hne : x ≠ y k := fun hxy ↦ (hk.trans_le (hy_dist k)).ne (congrArg (T.dist o) hxy)
      exact (normalizedPoint_apply_of_ne T hT o σ₁ hσ₁ p hne).symm
    have hlim := hseq u hu_bdd hu_pt
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim ε hε
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg' _)] at hlt
    have hnorm_eq : ‖hb.clm (u N)‖ = σ₂ (y N) / σ₁ (y N) * ‖ψ (y N)‖ := by
      let c : ℂ := ψ (y N) *
        (((levelCard T o (T.dist o (y N)) : ℝ) ^ (1 / p.toReal) / σ₁ (y N) : ℝ) : ℂ)
      have heq : hb.clm (u N) = c • pointIndicator T hT o σ₂ hσ₂ p (y N) := by
        apply DFunLike.ext
        intro x
        rw [hb.clm_apply, weightedCompMap_apply, id_eq, smul_apply]
        by_cases hxy : x = y N
        · subst hxy; simp [u, c]
        · simp [u, normalizedPoint_apply_of_ne T hT o σ₁ hσ₁ p hxy,
            pointIndicator_apply_of_ne T hT o σ₂ hσ₂ p hxy]
      have hy_mem : y N ∈ levelSphere T o (T.dist o (y N)) := (mem_levelSphere hT o _).mpr rfl
      have hc_pos : 0 < (levelCard T o (T.dist o (y N)) : ℝ) := by
        rw [levelCard_def]
        exact_mod_cast Finset.card_pos.mpr ⟨y N, hy_mem⟩
      have hcr_pos : 0 < (levelCard T o (T.dist o (y N)) : ℝ) ^ (1 / p.toReal) :=
        Real.rpow_pos_of_pos hc_pos _
      have hpos₁ := hσ₁.pos (y N)
      rw [heq, norm_smul' hp, norm_pointIndicator T hT o σ₂ hσ₂ hp (y N)]
      simp only [c, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hcr_pos.le hpos₁.le)]
      field_simp [hcr_pos.ne', hpos₁.ne']
    rw [hnorm_eq] at hlt
    exact hlt.not_ge (hy_ge N)
  · intro ht
    have hnn : ∀ x : V, 0 ≤ σ₂ x / σ₁ x * ‖ψ x‖ := fun x ↦
      mul_nonneg (div_nonneg (hσ₂.nonneg x) (hσ₁.nonneg x)) (norm_nonneg _)
    have hbdd := bddAbove_of_tendsto_comap_dist hT o hnn ht
    have hM :=
      (isBoundedHardyOp_mul_of_bddAbove (hT := hT) (o := o) (hσ₁ := hσ₁) (hσ₂ := hσ₂) hp hbdd).1
    rw [isCompactHardyOp_iff_of_isBounded hM]
    let hMn_comp : ∀ n : ℕ,
        IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (mulMap (truncMulSymbol T o ψ n)) :=
      isCompactHardyOp_mul_truncMulSymbol hp ψ
    let Wn : ℕ → WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ p :=
      fun n ↦ (hMn_comp n).isBoundedHardyOp.clm
    have hWn_comp : ∀ n : ℕ, IsCompactOperator (Wn n) := fun n ↦
      (isCompactHardyOp_iff_of_isBounded (hMn_comp n).isBoundedHardyOp).mp (hMn_comp n)
    refine isCompactOperator_of_quasiOpNorm_tendsto hp hp hWn_comp ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (tendsto_zero_comap_dist_iff T o hnn).mp ht (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (quasiOpNorm_nonneg _)]
    let δψ : V → ℂ := fun x ↦ ψ x - truncMulSymbol T o ψ n x
    have hδ_bdd : BddAbove (Set.range fun x : V ↦ σ₂ x / σ₁ x * ‖δψ x‖) := by
      refine ⟨ε / 2, ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp [δψ]
      rw [truncMulSymbol_apply]
      split_ifs with hlt
      · simp only [sub_self, norm_zero, mul_zero]; positivity
      · rw [sub_zero]
        exact (hN x (hn.trans (Nat.le_of_not_lt hlt))).le
    have hdiff_op :=
      isBoundedHardyOp_mul_of_bddAbove (hT := hT) (o := o) (hσ₁ := hσ₁) (hσ₂ := hσ₂) hp hδ_bdd
    have heq_clm : hM.clm - Wn n = hdiff_op.1.clm := by
      refine hdiff_op.1.clm_unique fun f ↦ ?_
      ext x
      rw [_root_.sub_apply, sub_apply, hM.clm_apply,
        (hMn_comp n).isBoundedHardyOp.clm_apply, mulMap_apply, mulMap_apply, mulMap_apply]
      dsimp [δψ]
      ring
    have hsup_le : (⨆ x : V, σ₂ x / σ₁ x * ‖δψ x‖) ≤ ε / 2 := by
      have : Nonempty V := ⟨o⟩
      refine ciSup_le fun x ↦ ?_
      dsimp [δψ]
      rw [truncMulSymbol_apply]
      split_ifs with hlt
      · simp only [sub_self, norm_zero, mul_zero]; positivity
      · rw [sub_zero]
        exact (hN x (hn.trans (Nat.le_of_not_lt hlt))).le
    calc
      quasiOpNorm (hM.clm - Wn n) = quasiOpNorm hdiff_op.1.clm := by rw [heq_clm]
      _ ≤ ⨆ x : V, σ₂ x / σ₁ x * ‖δψ x‖ := hdiff_op.2 hdiff_op.1
      _ ≤ ε / 2 := hsup_le
      _ < ε := half_lt_self hε

/-- For $0 < p \le \infty$, the identity operator
$I : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ is compact if and only if
$\frac{\sigma_2(x)}{\sigma_1(x)} \to 0$ as $|x| \to \infty$. -/
theorem isCompactHardyOp_id_iff {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂}
    {p : ℝ≥0∞} (hp : 0 < p) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p LinearMap.id ↔
      Tendsto (fun x : V ↦ σ₂ x / σ₁ x) (Filter.comap (T.dist o) atTop) (𝓝 0) := by
  rw [← mulMap_one, isCompactHardyOp_mul_iff hp]
  simp

end Papers.arxiv_2112_08323
