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
import CslibFrontier.Probability.Freedman
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Subspace Embedding for Orlicz Norms (`lem:subspace`, `thm:orlicz:se`)

Formalizes repaired **Lemma `lem:subspace`** (`main.tex:464-534`), its all-prefix online coreset
and unconditional `L₁` prefix-coreset counterparts, the sampled-row concentration bound, and
**Theorem `thm:orlicz:se`** (`main.tex:543-554`) of Braverman–Wei–Zhou (`arXiv:2109.01635`).

## Main definitions

- `Papers.arxiv_2109_01635.prefixWeights`: prefix mask restricting a weight vector to `j < m`.
- `Papers.arxiv_2109_01635.HasNetAspectRatio`: repaired aspect-ratio hypothesis
  `Δ ≥ (G(Δ₂) * Δ₁) / (G(Δ₁) * Δ₂)` on an `ε`-net.

## Main results

- `Papers.arxiv_2109_01635.lem_subspace`: repaired **Lemma `lem:subspace`**.
- `Papers.arxiv_2109_01635.weightedOrliczProcess_online_coreset`: all-prefix online coreset.
- `Papers.arxiv_2109_01635.weightedOrliczProcess_l1_prefix_coreset`: unconditional `(1 ± 1/2)`
  `L₁` prefix coreset.
- `Papers.arxiv_2109_01635.weightedOrliczProcess_rowCount_le`: martingale bound on sampled rows.
- `Papers.arxiv_2109_01635.thm_orlicz_se`: **Theorem `thm:orlicz:se`** (`(1 + ε)` streaming
  Orlicz online coreset storing `O((d² Δ / ε²) log² n log κ)` weighted rows).
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Probability Finset MeasureTheory
open scoped BigOperators ENNReal Matrix

/-! ### Prefix helper & repaired Lemma `lem:subspace` (`main.tex:464-534`) -/

/-- Prefix mask restricting a weight vector `w : Fin n → ℝ` to the first `m` rows (`j.val < m`). -/
@[expose]
def prefixWeights {n : ℕ} (m : ℕ) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ if j.val < m then w j else 0

theorem prefixWeights_apply {n : ℕ} (m : ℕ) (w : Fin n → ℝ) (j : Fin n) :
    prefixWeights m w j = if j.val < m then w j else 0 := rfl

theorem prefixWeights_nonneg {n : ℕ} (m : ℕ) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (j : Fin n) :
    0 ≤ prefixWeights m w j := by
  simp only [prefixWeights]; split_ifs
  · exact hw j
  · exact le_rfl

/-- Repaired **aspect-ratio hypothesis** (`main.tex:467-468`): on an `ε`-net `𝒩`, nonzero
coordinates `|a_jᵀ x|` (`j < m`) lie in `[Δ₁, Δ₂]` and `Δ ≥ (G(Δ₂) * Δ₁) / (G(Δ₁) * Δ₂)`. -/
@[expose]
def HasNetAspectRatio {n d : ℕ} (G : OrliczFunction) (A : Matrix (Fin n) (Fin d) ℝ)
    (m : ℕ) (Δ : ℝ) (𝒩 : Finset (Fin d → ℝ)) : Prop :=
  ∃ Δ₁ Δ₂ : ℝ, 0 < Δ₁ ∧ Δ₁ ≤ Δ₂ ∧ (G Δ₂ * Δ₁) / (G Δ₁ * Δ₂) ≤ Δ ∧
    ∀ x ∈ 𝒩, ∀ j : Fin n, j.val < m → (∑ c : Fin d, A j c * x c) ≠ 0 →
      Δ₁ ≤ |∑ c : Fin d, A j c * x c| ∧ |∑ c : Fin d, A j c * x c| ≤ Δ₂

/-- Core single-prefix subspace embedding theorem (unifies both `lem:subspace` and `L₁` prefix
coreset): given an `(ε / 6)`-net `𝒩` for prefix `m ≤ n` on which the `τ` lower bound holds,
repaired Algorithm 1 fails to `(1 ± ε)`-preserve `weightedOrliczNorm G (prefixWeights m w₀)` with
probability at most `2 * 𝒩.card * exp (-α * ε² / 48)`. -/
private theorem weightedOrliczProcess_prefix_fail_le {n d m : ℕ} (hm : m ≤ n) (G : OrliczFunction)
    (A : Matrix (Fin n) (Fin d) ℝ) {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    {Δ α ε : ℝ} (hΔ : 0 ≤ Δ) (hα : 1 ≤ α) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {𝒩 : Finset (Fin d → ℝ)} (hnet : IsOrliczEpsNet G (prefixWeights m w₀) A (ε / 6) 𝒩)
    (hτ_net : ∀ x ∈ 𝒩, ∀ (t : ℕ) (ht : t < m) (w_prev : Fin t → ℝ), (∀ k, 0 ≤ w_prev k) →
      weightedOrliczTau A w₀ Δ t w_prev < 1 →
      0 < w₀ ⟨t, lt_of_lt_of_le ht hm⟩ →
      (∑ c : Fin d, A ⟨t, lt_of_lt_of_le ht hm⟩ c * x c) ≠ 0 →
      2 * w₀ ⟨t, lt_of_lt_of_le ht hm⟩ *
          G |∑ c : Fin d, A ⟨t, lt_of_lt_of_le ht hm⟩ c * x c| /
        ((∑ k : Fin t, w_prev k *
            G |∑ c : Fin d, A ⟨k.val, lt_trans k.isLt (lt_of_lt_of_le ht hm)⟩ c * x c|) +
          w₀ ⟨t, lt_of_lt_of_le ht hm⟩ *
            G |∑ c : Fin d, A ⟨t, lt_of_lt_of_le ht hm⟩ c * x c|) ≤
        weightedOrliczTau A w₀ Δ t w_prev) :
    ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure
        {h : Fin n → Bool | ¬∀ x : Fin d → ℝ,
          |weightedOrliczNorm G (prefixWeights m (weightedOrliczWeights A w₀ Δ α h)) (A *ᵥ x) -
            weightedOrliczNorm G (prefixWeights m w₀) (A *ᵥ x)| ≤
            ε * weightedOrliczNorm G (prefixWeights m w₀) (A *ᵥ x)}).toReal ≤
      2 * (𝒩.card : ℝ) * Real.exp (-α * ε ^ 2 / 48) := by
  let E_x (y : Fin d → ℝ) : Set (Fin n → Bool) :=
    {h | ε / 4 ≤ |(∑ k : Fin m,
      (weightedOrliczWeights A w₀ Δ α h ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ -
        w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) *
        G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * y c|)|}
  have hsub :
      {h : Fin n → Bool | ¬∀ x : Fin d → ℝ,
        |weightedOrliczNorm G (prefixWeights m (weightedOrliczWeights A w₀ Δ α h)) (A *ᵥ x) -
          weightedOrliczNorm G (prefixWeights m w₀) (A *ᵥ x)| ≤
          ε * weightedOrliczNorm G (prefixWeights m w₀) (A *ᵥ x)} ⊆
      ⋃ y ∈ 𝒩, E_x y := by
    intro h hh
    simp only [Set.mem_ofPred_eq] at hh
    by_contra hnot
    rw [Set.mem_iUnion₂] at hnot
    push Not at hnot
    apply hh
    intro x
    have hpw0_nn : ∀ i, 0 ≤ prefixWeights m w₀ i := fun i ↦ by
      dsimp only [prefixWeights]; split_ifs
      · exact hw₀ i
      · exact le_rfl
    have hpw_nn : ∀ i, 0 ≤ prefixWeights m (weightedOrliczWeights A w₀ Δ α h) i := fun i ↦ by
      dsimp only [prefixWeights]; split_ifs
      · exact weightedOrliczWeightsPrefix_nonneg A hw₀ Δ α n h i
      · exact le_rfl
    have hsupp : ∀ i, prefixWeights m w₀ i = 0 →
        prefixWeights m (weightedOrliczWeights A w₀ Δ α h) i = 0 := fun i hi ↦ by
      dsimp only [prefixWeights] at hi ⊢
      split_ifs with hlt
      · simp only [hlt, ↓reduceIte] at hi
        exact weightedOrliczWeightsPrefix_zero_of_w0_zero A w₀ Δ α n le_rfl h i hi
      · rfl
    have hacc : ∀ y ∈ 𝒩, |weightedOrliczNorm G (prefixWeights m (weightedOrliczWeights A w₀ Δ α h))
        (A *ᵥ y) - 1| ≤ ε / 4 := by
      intro y hy
      have hlt_y : |(∑ k : Fin m,
          (weightedOrliczWeights A w₀ Δ α h ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ -
            w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) *
            G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * y c|)| < ε / 4 := by
        simpa only [E_x, Set.mem_ofPred_eq, not_le] using hnot y hy
      have hmod_eq :
          weightedOrliczModular G (prefixWeights m (weightedOrliczWeights A w₀ Δ α h)) (A *ᵥ y) 1 -
          weightedOrliczModular G (prefixWeights m w₀) (A *ᵥ y) 1 =
          ∑ k : Fin m, (weightedOrliczWeights A w₀ Δ α h ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ -
            w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) *
            G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * y c| := by
        rw [weightedOrliczModular_eq, weightedOrliczModular_eq, ← Finset.sum_sub_distrib,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < m)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬j.val < m),
            (prefixWeights m (weightedOrliczWeights A w₀ Δ α h) j * G (|(A *ᵥ y) j| / 1) -
              prefixWeights m w₀ j * G (|(A *ᵥ y) j| / 1)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [prefixWeights, (Finset.mem_filter.mp hj).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
          (fun j hj ↦ ?_)
        have hjm : j.val < m := (Finset.mem_filter.mp hj).2
        simp only [prefixWeights, hjm, ↓reduceIte, div_one, Matrix.mulVec, dotProduct]
        ring
      exact weightedOrliczNorm_approx_of_modular G hpw0_nn hpw_nn (hnet.1 y hy) (by positivity)
        (by linarith) (hmod_eq.symm ▸ hlt_y.le)
    have hch := orlicz_subspace_of_net G hpw0_nn hpw_nn hsupp A (by positivity : 0 < ε / 6)
      (by linarith) (by positivity : 0 ≤ ε / 4) hnet hacc x
    have hhi_coef : (1 + ε / 4) / (1 - ε / 6) ≤ 1 + ε := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg ε]
    have hlo_coef : 1 - ε ≤ (1 - ε / 4) - (ε / 6) * ((1 + ε / 4) / (1 - ε / 6)) := by
      have h1 : (ε / 6) * ((1 + ε / 4) / (1 - ε / 6)) ≤ (ε / 6) * (1 + ε) :=
        mul_le_mul_of_nonneg_left hhi_coef (by positivity)
      nlinarith
    have hnn := weightedOrliczNorm_nonneg G hpw0_nn (y := A *ᵥ x)
    rw [abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_right hlo_coef hnn; linarith [hch.1]
    · have := mul_le_mul_of_nonneg_right hhi_coef hnn; linarith [hch.2]
  have heach : ∀ y ∈ 𝒩, ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure (E_x y)).toReal ≤
      2 * Real.exp (-α * ε ^ 2 / 48) := by
    intro y hy
    have hpw0_nn : ∀ i, 0 ≤ prefixWeights m w₀ i := fun i ↦ by
      dsimp only [prefixWeights]; split_ifs
      · exact hw₀ i
      · exact le_rfl
    have hunit : ∑ k : Fin m, w₀ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ *
        G |∑ c : Fin d, A ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ c * y c| = 1 := by
      have hnorm1 := hnet.1 y hy
      have hne : ∃ i : Fin n, 0 < prefixWeights m w₀ i ∧ (A *ᵥ y) i ≠ 0 := by
        by_contra h
        have hz := weightedOrliczNorm_eq_zero_of_not_exists G h
        linarith
      have hmod1 := (weightedOrliczNorm_spec G hpw0_nn hne).2.1
      rw [hnorm1] at hmod1
      rw [← hmod1, weightedOrliczModular_eq]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < m)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬j.val < m),
          prefixWeights m w₀ j * G (|(A *ᵥ y) j| / 1) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [prefixWeights, (Finset.mem_filter.mp hj).2]
      rw [h0, add_zero]
      symm
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
        (fun j hj ↦ ?_)
      simp [prefixWeights, (Finset.mem_filter.mp hj).2, Matrix.mulVec, dotProduct]
    have hfix := weightedOrlicz_fixed_vec_prob_le hm G A hw₀ hΔ hα (by positivity : 0 < ε / 4)
      (by linarith) y hunit (hτ_net y hy)
    have hexp_eq : -α * (ε / 4) ^ 2 / 3 = -α * ε ^ 2 / 48 := by ring
    simpa only [E_x, hexp_eq] using hfix
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure.mono hsub)
  calc ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure _).toReal
      ≤ ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure (⋃ y ∈ 𝒩, E_x y)).toReal := hmono
    _ ≤ ∑ y ∈ 𝒩, ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure (E_x y)).toReal :=
        toOuterMeasure_biUnion_toReal_le _ 𝒩 E_x
    _ ≤ ∑ _y ∈ 𝒩, (2 * Real.exp (-α * ε ^ 2 / 48)) := Finset.sum_le_sum heach
    _ = 2 * (𝒩.card : ℝ) * Real.exp (-α * ε ^ 2 / 48) := by simp [Finset.sum_const]; ring

/-- **Repaired Lemma `lem:subspace` (`main.tex:464-472`)**:
Given `ε ∈ (0, 1/2]`, `δ_fail > 0`, an `(ε / 6)`-net `𝒩` of cardinality `≤ (18 / ε) ^ d`
satisfying the repaired aspect-ratio bound `Δ ≥ (G(Δ₂) * Δ₁) / (G(Δ₁) * Δ₂)`, and
`α ≥ max 1 (48 * (d * log (18 / ε) + log (2 / δ_fail)) / ε²)`, repaired weighted Algorithm 1
outputs row weights `w` preserving `‖A *ᵥ x‖_{G, w}` within `(1 ± ε)` of `‖A *ᵥ x‖_{G, w₀}` for
all `x : Fin d → ℝ` with failure probability at most `δ_fail`. -/
theorem lem_subspace {n d : ℕ} (G : OrliczFunction) (A : Matrix (Fin n) (Fin d) ℝ)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    {Δ α ε δ_fail : ℝ} (hΔ : 0 ≤ Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hδf : 0 < δ_fail)
    (hα1 : 1 ≤ α)
    (hα : 48 * ((d : ℝ) * Real.log (18 / ε) + Real.log (2 / δ_fail)) / ε ^ 2 ≤ α)
    {𝒩 : Finset (Fin d → ℝ)}
    (hnet_card : (𝒩.card : ℝ) ≤ (18 / ε) ^ d)
    (hnet : IsOrliczEpsNet G w₀ A (ε / 6) 𝒩)
    (hasp : HasNetAspectRatio G A n Δ 𝒩) :
    ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure
        {h : Fin n → Bool | ¬∀ x : Fin d → ℝ,
          |weightedOrliczNorm G (weightedOrliczWeights A w₀ Δ α h) (A *ᵥ x) -
            weightedOrliczNorm G w₀ (A *ᵥ x)| ≤
            ε * weightedOrliczNorm G w₀ (A *ᵥ x)}).toReal ≤ δ_fail := by
  have hpref_eq : ∀ u : Fin n → ℝ, prefixWeights n u = u := fun u ↦ by
    ext j; simp [prefixWeights, j.isLt]
  obtain ⟨Δ₁, Δ₂, hΔ₁, _, hΔ_ge, hbdd⟩ := hasp
  have hfail := weightedOrliczProcess_prefix_fail_le (m := n) le_rfl G A hw₀ hΔ hα1 hε0 hε1
    (by simpa [hpref_eq] using hnet)
    (fun y hy t ht w_prev hw_prev hτ_lt hwt_pos hax ↦
      weightedOrliczTau_ge_of_slope G A w₀ hΔ₁ hΔ_ge ht hw_prev hτ_lt
        (fun k _ hne ↦ hbdd y hy k k.isLt hne) hwt_pos hax)
  simp only [hpref_eq] at hfail
  refine hfail.trans ?_
  have h18_pos : 0 < 18 / ε := by positivity
  have hexp_le : 2 * (18 / ε) ^ d * Real.exp (-α * ε ^ 2 / 48) ≤ δ_fail := by
    have hlog_ineq : Real.log (2 / δ_fail) + (d : ℝ) * Real.log (18 / ε) ≤ α * ε ^ 2 / 48 := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hα
      linarith
    have h2 : Real.exp (-α * ε ^ 2 / 48) ≤ (δ_fail / 2) * (18 / ε) ^ (-(d : ℝ)) := by
      have heq : (δ_fail / 2) * (18 / ε) ^ (-(d : ℝ)) =
          Real.exp (-(Real.log (2 / δ_fail) + (d : ℝ) * Real.log (18 / ε))) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity : 0 < 2 / δ_fail),
          inv_div, ← neg_mul, Real.rpow_def_of_pos h18_pos, mul_comm (Real.log _)]
      rw [heq]
      exact Real.exp_le_exp.mpr (by linarith)
    have hpow_mul : (18 / ε) ^ d * (18 / ε) ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add h18_pos, add_neg_cancel, Real.rpow_zero]
    calc 2 * (18 / ε) ^ d * Real.exp (-α * ε ^ 2 / 48)
        ≤ 2 * (18 / ε) ^ d * ((δ_fail / 2) * (18 / ε) ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ_fail * ((18 / ε) ^ d * (18 / ε) ^ (-(d : ℝ))) := by ring
      _ = δ_fail := by rw [hpow_mul, mul_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnet_card zero_le_two)
    (Real.exp_pos _).le).trans hexp_le

/-- **All-prefix online coreset version of repaired Lemma `lem:subspace`** (`main.tex:464-472`,
`562`): simultaneously preserves every prefix `m ∈ {1, ..., n}` of `(w₀, A)` within `(1 ± ε)`
with failure probability at most `δ_fail` whenever
`α ≥ 48 * (d * log (18 / ε) + log (2 * max 1 n / δ_fail)) / ε²`. -/
theorem weightedOrliczProcess_online_coreset {n d : ℕ} (G : OrliczFunction)
    (A : Matrix (Fin n) (Fin d) ℝ) {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    {Δ α ε δ_fail : ℝ} (hΔ : 0 ≤ Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hδf : 0 < δ_fail) (hα1 : 1 ≤ α)
    (hα : 48 * ((d : ℝ) * Real.log (18 / ε) + Real.log (2 * max 1 (n : ℝ) / δ_fail)) / ε ^ 2 ≤ α)
    (hasp : ∀ m : Fin n, ∃ 𝒩 : Finset (Fin d → ℝ),
      (𝒩.card : ℝ) ≤ (18 / ε) ^ d ∧
      IsOrliczEpsNet G (prefixWeights (m.val + 1) w₀) A (ε / 6) 𝒩 ∧
      HasNetAspectRatio G A (m.val + 1) Δ 𝒩) :
    ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure
        {h : Fin n → Bool | ¬∀ (m : Fin n) (x : Fin d → ℝ),
          |weightedOrliczNorm G (prefixWeights (m.val + 1) (weightedOrliczWeights A w₀ Δ α h))
              (A *ᵥ x) -
            weightedOrliczNorm G (prefixWeights (m.val + 1) w₀) (A *ᵥ x)| ≤
            ε * weightedOrliczNorm G (prefixWeights (m.val + 1) w₀) (A *ᵥ x)}).toReal ≤
      δ_fail := by
  let E (m : Fin n) : Set (Fin n → Bool) :=
    {h | ¬∀ x : Fin d → ℝ,
      |weightedOrliczNorm G (prefixWeights (m.val + 1) (weightedOrliczWeights A w₀ Δ α h))
          (A *ᵥ x) -
        weightedOrliczNorm G (prefixWeights (m.val + 1) w₀) (A *ᵥ x)| ≤
        ε * weightedOrliczNorm G (prefixWeights (m.val + 1) w₀) (A *ᵥ x)}
  have hsub : {h : Fin n → Bool | ¬∀ (m : Fin n) (x : Fin d → ℝ),
      |weightedOrliczNorm G (prefixWeights (m.val + 1) (weightedOrliczWeights A w₀ Δ α h))
          (A *ᵥ x) -
        weightedOrliczNorm G (prefixWeights (m.val + 1) w₀) (A *ᵥ x)| ≤
        ε * weightedOrliczNorm G (prefixWeights (m.val + 1) w₀) (A *ᵥ x)} ⊆
      ⋃ m ∈ (Finset.univ : Finset (Fin n)), E m := by
    intro h hh
    simp only [Set.mem_ofPred_eq, not_forall] at hh
    obtain ⟨m, x, hx⟩ := hh
    exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_univ m, fun hall ↦ hx (hall x)⟩
  have hn_pos_le : (n : ℝ) ≤ max 1 (n : ℝ) := le_max_right 1 _
  have hmax_pos : (0 : ℝ) < max 1 (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have heach : ∀ m : Fin n, ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure (E m)).toReal ≤
      δ_fail / max 1 (n : ℝ) := by
    intro m
    obtain ⟨𝒩, hcard, hnet, Δ₁, Δ₂, hΔ₁, _, hΔ_ge, hbdd⟩ := hasp m
    have hfail := weightedOrliczProcess_prefix_fail_le m.isLt G A hw₀ hΔ hα1 hε0 hε1 hnet
      (fun y hy t ht w_prev hw_prev hτ_lt hwt_pos hax ↦
        weightedOrliczTau_ge_of_slope G A w₀ hΔ₁ hΔ_ge (lt_of_lt_of_le ht m.isLt) hw_prev hτ_lt
          (fun k hk hne ↦ hbdd y hy k (by omega) hne) hwt_pos hax)
    refine hfail.trans ?_
    have h18_pos : 0 < 18 / ε := by positivity
    have hlog_ineq : Real.log (2 * max 1 (n : ℝ) / δ_fail) + (d : ℝ) * Real.log (18 / ε) ≤
        α * ε ^ 2 / 48 := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hα
      linarith
    have h2 : Real.exp (-α * ε ^ 2 / 48) ≤
        (δ_fail / (2 * max 1 (n : ℝ))) * (18 / ε) ^ (-(d : ℝ)) := by
      have heq : (δ_fail / (2 * max 1 (n : ℝ))) * (18 / ε) ^ (-(d : ℝ)) =
          Real.exp (-(Real.log (2 * max 1 (n : ℝ) / δ_fail) + (d : ℝ) * Real.log (18 / ε))) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div, ← neg_mul,
          Real.rpow_def_of_pos h18_pos, mul_comm (Real.log _)]
      rw [heq]; exact Real.exp_le_exp.mpr (by linarith)
    have hpow_mul : (18 / ε) ^ d * (18 / ε) ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add h18_pos, add_neg_cancel, Real.rpow_zero]
    calc 2 * (𝒩.card : ℝ) * Real.exp (-α * ε ^ 2 / 48)
        ≤ 2 * (18 / ε) ^ d * ((δ_fail / (2 * max 1 (n : ℝ))) * (18 / ε) ^ (-(d : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcard zero_le_two) h2 (Real.exp_pos _).le
            (by positivity)
      _ = (δ_fail / max 1 (n : ℝ)) * ((18 / ε) ^ d * (18 / ε) ^ (-(d : ℝ))) := by ring
      _ = δ_fail / max 1 (n : ℝ) := by rw [hpow_mul, mul_one]
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure.mono hsub)
  calc ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure _).toReal
      ≤ ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure
          (⋃ m ∈ (Finset.univ : Finset (Fin n)), E m)).toReal := hmono
    _ ≤ ∑ m : Fin n, ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure (E m)).toReal :=
        toOuterMeasure_biUnion_toReal_le _ Finset.univ E
    _ ≤ ∑ _m : Fin n, (δ_fail / max 1 (n : ℝ)) := Finset.sum_le_sum fun m _ ↦ heach m
    _ = (n : ℝ) * (δ_fail / max 1 (n : ℝ)) := by simp [Finset.sum_const, Finset.card_univ]
    _ ≤ max 1 (n : ℝ) * (δ_fail / max 1 (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hn_pos_le (by positivity)
    _ = δ_fail := mul_div_cancel₀ _ hmax_pos.ne'

/-- **`L₁` prefix coreset (unconditional on `Δ₁, Δ₂`)**:
for any `Δ ≥ 1`, `δ_fail > 0`, and `α ≥ 192 * (d * log 36 + log (2 * max 1 n / δ_fail))`, repaired
Algorithm 1 simultaneously preserves ALL prefix `L₁` norms within `(1 ± 1/2)` with failure
probability at most `δ_fail`. -/
theorem weightedOrliczProcess_l1_prefix_coreset {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    {Δ α δ_fail : ℝ} (hΔ : 1 ≤ Δ) (hδf : 0 < δ_fail) (hα1 : 1 ≤ α)
    (hα : 192 * ((d : ℝ) * Real.log 36 + Real.log (2 * max 1 (n : ℝ) / δ_fail)) ≤ α) :
    ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure
        {h : Fin n → Bool | ¬∀ (m : Fin n) (x : Fin d → ℝ),
          (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (· ≤ m),
              w₀ j * |∑ c : Fin d, A j c * x c|) ≤
            ∑ j ∈ Finset.univ.filter (· ≤ m),
              weightedOrliczWeights A w₀ Δ α h j * |∑ c : Fin d, A j c * x c| ∧
          ∑ j ∈ Finset.univ.filter (· ≤ m),
              weightedOrliczWeights A w₀ Δ α h j * |∑ c : Fin d, A j c * x c| ≤
            (3 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (· ≤ m),
              w₀ j * |∑ c : Fin d, A j c * x c|)}).toReal ≤ δ_fail := by
  let E (m : Fin n) : Set (Fin n → Bool) :=
    {h | ¬∀ x : Fin d → ℝ,
      |weightedOrliczNorm OrliczFunction.abs
          (prefixWeights (m.val + 1) (weightedOrliczWeights A w₀ Δ α h)) (A *ᵥ x) -
        weightedOrliczNorm OrliczFunction.abs (prefixWeights (m.val + 1) w₀) (A *ᵥ x)| ≤
        (1 / 2 : ℝ) * weightedOrliczNorm OrliczFunction.abs (prefixWeights (m.val + 1) w₀) (A *ᵥ x)}
  have hsum_eq : ∀ (m : Fin n) (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) (x : Fin d → ℝ),
      weightedOrliczNorm OrliczFunction.abs (prefixWeights (m.val + 1) u) (A *ᵥ x) =
        ∑ j ∈ Finset.univ.filter (· ≤ m), u j * |∑ c : Fin d, A j c * x c| := by
    intro m u hu x
    have hpu : ∀ i, 0 ≤ prefixWeights (m.val + 1) u i := fun i ↦ by
      dsimp only [prefixWeights]; split_ifs
      · exact hu i
      · exact le_rfl
    rw [weightedOrliczNorm_abs hpu,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ≤ m)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬j ≤ m),
        prefixWeights (m.val + 1) u j * |(A *ᵥ x) j| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hnot : ¬j.val < m.val + 1 := by
          have := (Finset.mem_filter.mp hj).2
          rw [Fin.le_iff_val_le_val] at this; omega
        simp [prefixWeights, hnot]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j.val < m.val + 1 := Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2
    simp [prefixWeights, hlt, Matrix.mulVec, dotProduct]
  have hsub :
      {h : Fin n → Bool | ¬∀ (m : Fin n) (x : Fin d → ℝ),
        (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (· ≤ m), w₀ j * |∑ c : Fin d, A j c * x c|) ≤
          ∑ j ∈ Finset.univ.filter (· ≤ m),
            weightedOrliczWeights A w₀ Δ α h j * |∑ c : Fin d, A j c * x c| ∧
        ∑ j ∈ Finset.univ.filter (· ≤ m),
            weightedOrliczWeights A w₀ Δ α h j * |∑ c : Fin d, A j c * x c| ≤
          (3 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (· ≤ m), w₀ j * |∑ c : Fin d, A j c * x c|)} ⊆
      ⋃ m ∈ (Finset.univ : Finset (Fin n)), E m := by
    intro h hh
    simp only [Set.mem_ofPred_eq, not_forall] at hh
    obtain ⟨m, x, hx⟩ := hh
    refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_univ m, fun hall ↦ hx ?_⟩
    have h1 := hall x
    rw [hsum_eq m (weightedOrliczWeights A w₀ Δ α h)
        (weightedOrliczWeightsPrefix_nonneg A hw₀ Δ α n h) x,
      hsum_eq m w₀ hw₀ x, abs_le] at h1
    exact ⟨by linarith, by linarith⟩
  have hn_pos_le : (n : ℝ) ≤ max 1 (n : ℝ) := le_max_right 1 _
  have hmax_pos : (0 : ℝ) < max 1 (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have heach : ∀ m : Fin n, ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure (E m)).toReal ≤
      δ_fail / max 1 (n : ℝ) := by
    intro m
    have hpu : ∀ i, 0 ≤ prefixWeights (m.val + 1) w₀ i := fun i ↦ by
      dsimp only [prefixWeights]; split_ifs
      · exact hw₀ i
      · exact le_rfl
    obtain ⟨𝒩, hcard, hnet⟩ := exists_orlicz_epsNet OrliczFunction.abs hpu A
      (γ := (1 / 2 : ℝ) / 6) (by norm_num) (by norm_num)
    have hfail := weightedOrliczProcess_prefix_fail_le m.isLt OrliczFunction.abs A hw₀
      (by linarith) hα1 (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hnet
      (fun _ _ t ht w_prev hw_prev hτ_lt hwt_pos hax ↦
        weightedOrliczTau_ge_abs A hΔ (lt_of_lt_of_le ht m.isLt) hw_prev hτ_lt hwt_pos hax)
    refine hfail.trans ?_
    have hcard36 : (𝒩.card : ℝ) ≤ (36 : ℝ) ^ d := by
      have h36 : (3 : ℝ) / ((1 / 2 : ℝ) / 6) = 36 := by norm_num
      rwa [h36] at hcard
    have hlog_ineq : Real.log (2 * max 1 (n : ℝ) / δ_fail) + (d : ℝ) * Real.log 36 ≤
        α * (1 / 2 : ℝ) ^ 2 / 48 := by linarith
    have h2 : Real.exp (-α * (1 / 2 : ℝ) ^ 2 / 48) ≤
        (δ_fail / (2 * max 1 (n : ℝ))) * (36 : ℝ) ^ (-(d : ℝ)) := by
      have heq : (δ_fail / (2 * max 1 (n : ℝ))) * (36 : ℝ) ^ (-(d : ℝ)) =
          Real.exp (-(Real.log (2 * max 1 (n : ℝ) / δ_fail) + (d : ℝ) * Real.log 36)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div, ← neg_mul,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 36), mul_comm (Real.log _)]
      rw [heq]; exact Real.exp_le_exp.mpr (by linarith)
    have hpow_mul : (36 : ℝ) ^ d * (36 : ℝ) ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 36), add_neg_cancel,
        Real.rpow_zero]
    calc 2 * (𝒩.card : ℝ) * Real.exp (-α * (1 / 2 : ℝ) ^ 2 / 48)
        ≤ 2 * (36 : ℝ) ^ d * ((δ_fail / (2 * max 1 (n : ℝ))) * (36 : ℝ) ^ (-(d : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcard36 zero_le_two) h2 (Real.exp_pos _).le
            (by positivity)
      _ = (δ_fail / max 1 (n : ℝ)) * ((36 : ℝ) ^ d * (36 : ℝ) ^ (-(d : ℝ))) := by ring
      _ = δ_fail / max 1 (n : ℝ) := by rw [hpow_mul, mul_one]
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure.mono hsub)
  calc ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure _).toReal
      ≤ ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure
          (⋃ m ∈ (Finset.univ : Finset (Fin n)), E m)).toReal := hmono
    _ ≤ ∑ m : Fin n, ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure (E m)).toReal :=
        toOuterMeasure_biUnion_toReal_le _ Finset.univ E
    _ ≤ ∑ _m : Fin n, (δ_fail / max 1 (n : ℝ)) := Finset.sum_le_sum fun m _ ↦ heach m
    _ = (n : ℝ) * (δ_fail / max 1 (n : ℝ)) := by simp [Finset.sum_const, Finset.card_univ]
    _ ≤ max 1 (n : ℝ) * (δ_fail / max 1 (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hn_pos_le (by positivity)
    _ = δ_fail := mul_div_cancel₀ _ hmax_pos.ne'

/-! ### Row-count concentration and Theorem `thm:orlicz:se` (`main.tex:543-554`) -/

/-- **Row-count concentration bound**: on the event that all prefix `L₁` norms are preserved within
`(1 / 2)` (which holds with probability `≥ 1 - δ_fail`), the number of rows sampled by repaired
Algorithm 1 exceeds `8 * α * Δ * (∑ i, weightedOnlineL1Sensitivity w₀ A i) + 3 * log (1 / δ_fail)`
with probability at most `δ_fail`. -/
theorem weightedOrliczProcess_rowCount_le {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    {Δ α δ_fail : ℝ} (hΔ : 1 ≤ Δ) (hα : 0 ≤ α) (hδf : 0 < δ_fail) (hδf1 : δ_fail ≤ 1) :
    let S_sens := ∑ i : Fin n, weightedOnlineL1Sensitivity w₀ A i
    ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure
        {h : Fin n → Bool |
          (∀ (m : Fin n) (x : Fin d → ℝ),
            (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (· ≤ m), w₀ j * |∑ c : Fin d, A j c * x c|) ≤
              ∑ j ∈ Finset.univ.filter (· ≤ m),
                weightedOrliczWeights A w₀ Δ α h j * |∑ c : Fin d, A j c * x c|) ∧
          8 * α * Δ * S_sens + 3 * Real.log (1 / δ_fail) ≤
            ((Finset.univ.filter fun i : Fin n ↦ h i = true).card : ℝ)}).toReal ≤ δ_fail := by
  classical
  dsimp only
  set S_sens := ∑ i : Fin n, weightedOnlineL1Sensitivity w₀ A i
  have hS_nn : 0 ≤ S_sens := Finset.sum_nonneg fun i _ ↦ weightedOnlineL1Sensitivity_nonneg hw₀ A i
  let goodL1 (t : ℕ) (h : Fin t → Bool) : Prop :=
    ∀ x : Fin d → ℝ,
      (1 / 2 : ℝ) * (∑ k : Fin t, if hk : k.val < n then
          w₀ ⟨k.val, hk⟩ * |∑ c : Fin d, A ⟨k.val, hk⟩ c * x c| else 0) ≤
        ∑ k : Fin t, if hk : k.val < n then
          weightedOrliczWeightsPrefix A w₀ Δ α t h k * |∑ c : Fin d, A ⟨k.val, hk⟩ c * x c| else 0
  let C : ∀ t : ℕ, (Fin t → Bool) → ℝ :=
    Nat.rec (fun _ ↦ 0) fun t prevC h ↦
      let prev := Fin.init h
      let p := weightedOrliczProb A w₀ Δ α t (weightedOrliczWeightsPrefix A w₀ Δ α t prev)
      prevC prev + if goodL1 t prev then (if h (Fin.last t) then (1 : ℝ) else 0) - p else 0
  let V (t : ℕ) (_h : Fin t → Bool) : ℝ :=
    if ht : t < n then 4 * α * Δ * weightedOnlineL1Sensitivity w₀ A ⟨t, ht⟩ else 0
  have hdiff : ∀ (t : ℕ) (h : Fin t → Bool) (b : Bool),
      C (t + 1) (Fin.snoc h b) - C t h =
        if goodL1 t h then
          (if b then (1 : ℝ) else 0) -
            weightedOrliczProb A w₀ Δ α t (weightedOrliczWeightsPrefix A w₀ Δ α t h)
        else 0 := by
    intro t h b
    change C t (Fin.init (Fin.snoc (α := fun _ ↦ Bool) h b)) + _ - C t h = _
    rw [Fin.init_snoc, Fin.snoc_last, add_sub_cancel_left]
  have hmean : ∀ k, k < n → ∀ h ∈ (PMF.seqProcess (weightedOrliczStep A w₀ Δ α) k).support,
      ∑' b : Bool, ((weightedOrliczStep A w₀ Δ α k h) b).toReal *
        (C (k + 1) (Fin.snoc h b) - C k h) ≤ 0 := by
    intro k _ h _
    rw [tsum_fintype, Fintype.sum_bool]
    simp_rw [hdiff k h]
    by_cases hg : goodL1 k h
    · set p := weightedOrliczProb A w₀ Δ α k (weightedOrliczWeightsPrefix A w₀ Δ α k h)
      have hst : ((weightedOrliczStep A w₀ Δ α k h) true).toReal = p :=
        weightedOrliczStep_toReal_true A w₀ Δ α k h
      have hsf : ((weightedOrliczStep A w₀ Δ α k h) false).toReal = 1 - p :=
        weightedOrliczStep_toReal_false A w₀ Δ α k h
      simp only [hg, ↓reduceIte, Bool.false_eq_true, hst, hsf]
      linarith
    · simp [hg]
  have hbdd : ∀ k, k < n → ∀ h ∈ (PMF.seqProcess (weightedOrliczStep A w₀ Δ α) k).support,
      ∀ b ∈ (weightedOrliczStep A w₀ Δ α k h).support,
        |C (k + 1) (Fin.snoc h b) - C k h| ≤ 1 := by
    intro k _ h _ b _
    rw [hdiff k h b]
    by_cases hg : goodL1 k h
    · simp only [hg, ↓reduceIte]
      set p := weightedOrliczProb A w₀ Δ α k (weightedOrliczWeightsPrefix A w₀ Δ α k h)
      have hp0 : 0 ≤ p := weightedOrliczProb_nonneg A w₀ Δ α k _
      have hp1 : p ≤ 1 := weightedOrliczProb_le_one A w₀ Δ α k _
      cases b <;> simp [abs_le] <;> constructor <;> linarith
    · simp [hg]
  have hvar : ∀ k, k < n → ∀ h ∈ (PMF.seqProcess (weightedOrliczStep A w₀ Δ α) k).support,
      ∑' b : Bool, ((weightedOrliczStep A w₀ Δ α k h) b).toReal *
        (C (k + 1) (Fin.snoc h b) - C k h) ^ 2 ≤ V k h := by
    intro k hk h _
    rw [tsum_fintype, Fintype.sum_bool]
    simp_rw [hdiff k h]
    by_cases hg : goodL1 k h
    · set p := weightedOrliczProb A w₀ Δ α k (weightedOrliczWeightsPrefix A w₀ Δ α k h)
      have hp0 : 0 ≤ p := weightedOrliczProb_nonneg A w₀ Δ α k _
      have hp1 : p ≤ 1 := weightedOrliczProb_le_one A w₀ Δ α k _
      have hst : ((weightedOrliczStep A w₀ Δ α k h) true).toReal = p :=
        weightedOrliczStep_toReal_true A w₀ Δ α k h
      have hsf : ((weightedOrliczStep A w₀ Δ α k h) false).toReal = 1 - p :=
        weightedOrliczStep_toReal_false A w₀ Δ α k h
      simp only [hg, ↓reduceIte, Bool.false_eq_true, hst, hsf, V, hk, ↓reduceDIte]
      have hvar_le : p * (1 - p) ^ 2 + (1 - p) * (0 - p) ^ 2 ≤ p := by nlinarith [sq_nonneg p]
      have hp_le := weightedOrliczProb_le_four_mul_sens A hw₀ hΔ hα hk
        (weightedOrliczWeightsPrefix_nonneg A hw₀ Δ α k h)
        (fun x ↦ by
          have hx := hg x
          have h1 : ∀ j : Fin k, j.val < n := fun j ↦ lt_trans j.isLt hk
          simpa [h1] using hx)
      exact hvar_le.trans hp_le
    · simp only [hg, ↓reduceIte, zero_pow two_ne_zero, mul_zero, add_zero, V, hk, ↓reduceDIte]
      exact mul_nonneg (by positivity) (weightedOnlineL1Sensitivity_nonneg hw₀ A ⟨k, hk⟩)
  set v : ℝ := 4 * α * Δ * S_sens
  set t_dev : ℝ := 4 * α * Δ * S_sens + 3 * Real.log (1 / δ_fail)
  have hlog_nn : 0 ≤ Real.log (1 / δ_fail) := Real.log_nonneg ((one_le_div hδf).mpr hδf1)
  have hv_nn : 0 ≤ v := by positivity
  have ht_nn : 0 ≤ t_dev := by positivity
  have hpred_n : ∀ h : Fin n → Bool, PMF.seqPredVar V n h = v := by
    intro h
    change ∑ k : Fin n, V k.val (Fin.take k.val k.isLt.le h) = 4 * α * Δ * S_sens
    simp only [V, Fin.is_lt, ↓reduceDIte, Fin.eta, ← Finset.mul_sum, S_sens]
  have hsub :
      {h : Fin n → Bool |
        (∀ (m : Fin n) (x : Fin d → ℝ),
          (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (· ≤ m), w₀ j * |∑ c : Fin d, A j c * x c|) ≤
            ∑ j ∈ Finset.univ.filter (· ≤ m),
              weightedOrliczWeights A w₀ Δ α h j * |∑ c : Fin d, A j c * x c|) ∧
        8 * α * Δ * S_sens + 3 * Real.log (1 / δ_fail) ≤
          ((Finset.univ.filter fun i : Fin n ↦ h i = true).card : ℝ)} ⊆
      {h : Fin n → Bool | ∃ (k : ℕ) (hk : k ≤ n),
        C 0 Fin.elim0 + t_dev ≤ C k (Fin.take k hk h) ∧
          PMF.seqPredVar V k (Fin.take k hk h) ≤ v} := by
    rintro h ⟨hl1_all, hcard_ge⟩
    refine ⟨n, le_rfl, ?_, by rw [show Fin.take n le_rfl h = h from funext fun _ ↦ rfl, hpred_n h]⟩
    have htake_id : Fin.take n le_rfl h = h := funext fun _ ↦ rfl
    rw [htake_id]
    have hgood_all : ∀ (t : ℕ) (ht : t ≤ n), goodL1 t (Fin.take t ht h) := by
      intro t ht x
      rcases t with _ | t
      · simp
      · have htm : t < n := Nat.lt_of_succ_le ht
        have hl1 := hl1_all ⟨t, htm⟩ x
        have heq1 : ∑ k : Fin (t + 1), (if hk : k.val < n then
              w₀ ⟨k.val, hk⟩ * |∑ c : Fin d, A ⟨k.val, hk⟩ c * x c| else 0) =
            ∑ j ∈ Finset.univ.filter (· ≤ (⟨t, htm⟩ : Fin n)),
              w₀ j * |∑ c : Fin d, A j c * x c| := by
          refine Finset.sum_bij (fun k _ ↦ ⟨k.val, lt_of_lt_of_le k.isLt ht⟩)
            (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr
              (Nat.lt_succ_iff.mp k.isLt)⟩)
            (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj ↦ ⟨⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩,
              Finset.mem_univ _, Fin.ext rfl⟩)
            (fun k _ ↦ by simp [lt_of_lt_of_le k.isLt ht])
        have heq2 : ∑ k : Fin (t + 1), (if hk : k.val < n then
              weightedOrliczWeightsPrefix A w₀ Δ α (t + 1) (Fin.take (t + 1) ht h) k *
                |∑ c : Fin d, A ⟨k.val, hk⟩ c * x c| else 0) =
            ∑ j ∈ Finset.univ.filter (· ≤ (⟨t, htm⟩ : Fin n)),
              weightedOrliczWeights A w₀ Δ α h j * |∑ c : Fin d, A j c * x c| := by
          refine Finset.sum_bij (fun k _ ↦ ⟨k.val, lt_of_lt_of_le k.isLt ht⟩)
            (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr
              (Nat.lt_succ_iff.mp k.isLt)⟩)
            (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj ↦ ⟨⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩,
              Finset.mem_univ _, Fin.ext rfl⟩)
            (fun k _ ↦ by
              simp only [lt_of_lt_of_le k.isLt ht, ↓reduceDIte]
              rw [weightedOrliczWeightsPrefix_take A w₀ Δ α ht h k, weightedOrliczWeights_eq])
        rw [heq1, heq2]; exact hl1
    have hC_ge : ∀ (t : ℕ) (ht : t ≤ n),
        (∑ k : Fin t, if h ⟨k.val, lt_of_lt_of_le k.isLt ht⟩ then (1 : ℝ) else 0) -
          ∑ k : Fin t, 4 * α * Δ *
            weightedOnlineL1Sensitivity w₀ A ⟨k.val, lt_of_lt_of_le k.isLt ht⟩ ≤
          C t (Fin.take t ht h) := by
      intro t
      induction t with
      | zero => intro _; change (0 : ℝ) - 0 ≤ 0; norm_num
      | succ t ih =>
        intro ht
        have ht' : t ≤ n := Nat.le_of_succ_le ht
        have hlt : t < n := Nat.lt_of_succ_le ht
        have hinit : Fin.init (Fin.take (t + 1) ht h) = Fin.take t ht' h := funext fun _ ↦ rfl
        have hlast : Fin.take (t + 1) ht h (Fin.last t) = h ⟨t, hlt⟩ := rfl
        change _ ≤ C t (Fin.init (Fin.take (t + 1) ht h)) + _
        simp only [hinit, hlast, hgood_all t ht', ↓reduceIte]
        have hp_le := weightedOrliczProb_le_four_mul_sens A hw₀ hΔ hα hlt
          (weightedOrliczWeightsPrefix_nonneg A hw₀ Δ α t (Fin.take t ht' h))
          (fun x ↦ by
            have hx := hgood_all t ht' x
            have h1 : ∀ j : Fin t, j.val < n := fun j ↦ lt_trans j.isLt hlt
            simpa [h1] using hx)
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have ih' := ih ht'
        linarith
    have hCn := hC_ge n le_rfl
    rw [htake_id] at hCn
    have hcard_eq : (∑ k : Fin n, if h k then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i : Fin n ↦ h i = true).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    have hsum_v : ∑ k : Fin n, 4 * α * Δ * weightedOnlineL1Sensitivity w₀ A k =
        4 * α * Δ * S_sens := by rw [← Finset.mul_sum]
    have hC0 : C 0 Fin.elim0 = 0 := rfl
    simp only [hcard_eq, hsum_v] at hCn
    rw [hC0, zero_add]
    linarith
  have hbern := PMF.seqProcess_bernstein_maximal_ge_le (weightedOrliczStep A w₀ Δ α) C V
    zero_le_one hv_nn ht_nn n hmean hbdd hvar
  have hexp_le : Real.exp (-t_dev ^ 2 / (2 * (v + 1 * t_dev / 3))) ≤ δ_fail := by
    have hlog_le : Real.log (1 / δ_fail) ≤ t_dev ^ 2 / (2 * (v + 1 * t_dev / 3)) := by
      rcases eq_or_lt_of_le hlog_nn with h0 | hpos_l
      · rw [← h0]; exact div_nonneg (sq_nonneg _) (by positivity)
      · have hden_pos : 0 < 2 * (v + 1 * t_dev / 3) := by positivity
        rw [le_div_iff₀ hden_pos]
        dsimp only [t_dev, v]
        nlinarith [sq_nonneg (4 * α * Δ * S_sens), sq_nonneg (Real.log (1 / δ_fail))]
    have h1 : Real.exp (-t_dev ^ 2 / (2 * (v + 1 * t_dev / 3))) ≤
        Real.exp (-Real.log (1 / δ_fail)) :=
      Real.exp_le_exp.mpr (by
        rw [show -t_dev ^ 2 / (2 * (v + 1 * t_dev / 3)) =
          -(t_dev ^ 2 / (2 * (v + 1 * t_dev / 3))) by ring]; linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / δ_fail), inv_div, div_one] at h1
    exact h1
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((weightedOrliczProcess A w₀ Δ α).toOuterMeasure.mono hsub)
  exact hmono.trans (hbern.trans hexp_le)

/-- **Theorem `thm:orlicz:se` (`main.tex:543-554`, Streaming Subspace Embedding for Orlicz Norms)**:
Given `A ∈ ℝ^{n × d}` with integer entries of magnitude `≤ M` (`main.tex:419`) and stream condition
number `≤ κ`, accuracy `ε ∈ (0, 1/2]`, failure budget `3 * δ_fail`, aspect ratio `Δ ≥ 1` valid on
each prefix `(ε / 6)`-net, and `α ≥ max 1 (max (48 (d log (18/ε) + log (2 n / δ_fail)) / ε²)
(192 (d log 36 + log (2 n / δ_fail))))`:
repaired Algorithm 1 (`orliczStreamingProcess A Δ α`) outputs with probability `≥ 1 - 3 * δ_fail`
an **online `(1 ± ε)` Orlicz subspace embedding** storing at most
`32 * α * Δ * d * log (1 + κ * n * √d * M) + 3 * log (1 / δ_fail)` weighted rows
(`O((d² Δ / ε²) log² n log κ)` for `ε > 1 / n`, `δ_fail = 1 / poly(n)`, `M = poly(n)`). -/
theorem thm_orlicz_se {n d : ℕ} (G : OrliczFunction) (A : Matrix (Fin n) (Fin d) ℝ)
    {κ M Δ α ε δ_fail : ℝ} (hκ : HasStreamConditionNumberLE A κ) (hM : 0 ≤ M)
    (hint : ∀ i c, ∃ z : ℤ, A i c = (z : ℝ) ∧ |A i c| ≤ M)
    (hΔ : 1 ≤ Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδf : 0 < δ_fail) (hδf1 : δ_fail ≤ 1)
    (hα1 : 1 ≤ α)
    (hα_orlicz : 48 * ((d : ℝ) * Real.log (18 / ε) + Real.log (2 * max 1 (n : ℝ) / δ_fail)) /
      ε ^ 2 ≤ α)
    (hα_l1 : 192 * ((d : ℝ) * Real.log 36 + Real.log (2 * max 1 (n : ℝ) / δ_fail)) ≤ α)
    (hasp : ∀ m : Fin n, ∃ 𝒩 : Finset (Fin d → ℝ),
      (𝒩.card : ℝ) ≤ (18 / ε) ^ d ∧
      IsOrliczEpsNet G (prefixWeights (m.val + 1) (fun _ ↦ 1)) A (ε / 6) 𝒩 ∧
      HasNetAspectRatio G A (m.val + 1) Δ 𝒩) :
    ((orliczStreamingProcess A Δ α).toOuterMeasure
        {h : Fin n → Bool | ¬(
          (∀ (m : Fin n) (x : Fin d → ℝ),
            |weightedOrliczNorm G (prefixWeights (m.val + 1)
                (weightedOrliczWeights A (fun _ ↦ 1) Δ α h)) (A *ᵥ x) -
              weightedOrliczNorm G (prefixWeights (m.val + 1) (fun _ ↦ 1)) (A *ᵥ x)| ≤
              ε * weightedOrliczNorm G (prefixWeights (m.val + 1) (fun _ ↦ 1)) (A *ᵥ x)) ∧
          ((Finset.univ.filter fun i : Fin n ↦
              weightedOrliczWeights A (fun _ ↦ 1) Δ α h i ≠ 0).card : ℝ) ≤
            32 * α * Δ * (d : ℝ) * Real.log (1 + κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
              3 * Real.log (1 / δ_fail))}).toReal ≤ 3 * δ_fail := by
  classical
  set w1 : Fin n → ℝ := fun _ ↦ 1
  have hw1 : ∀ i : Fin n, 0 ≤ w1 i := fun _ ↦ zero_le_one
  let E₁ : Set (Fin n → Bool) :=
    {h | ¬∀ (m : Fin n) (x : Fin d → ℝ),
      |weightedOrliczNorm G (prefixWeights (m.val + 1)
          (weightedOrliczWeights A w1 Δ α h)) (A *ᵥ x) -
        weightedOrliczNorm G (prefixWeights (m.val + 1) w1) (A *ᵥ x)| ≤
        ε * weightedOrliczNorm G (prefixWeights (m.val + 1) w1) (A *ᵥ x)}
  let E₂ : Set (Fin n → Bool) :=
    {h | ¬∀ (m : Fin n) (x : Fin d → ℝ),
      (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (· ≤ m), w1 j * |∑ c : Fin d, A j c * x c|) ≤
        ∑ j ∈ Finset.univ.filter (· ≤ m),
          weightedOrliczWeights A w1 Δ α h j * |∑ c : Fin d, A j c * x c| ∧
      ∑ j ∈ Finset.univ.filter (· ≤ m),
          weightedOrliczWeights A w1 Δ α h j * |∑ c : Fin d, A j c * x c| ≤
        (3 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (· ≤ m), w1 j * |∑ c : Fin d, A j c * x c|)}
  let S_sens := ∑ i : Fin n, weightedOnlineL1Sensitivity w1 A i
  let E₃ : Set (Fin n → Bool) :=
    {h | (∀ (m : Fin n) (x : Fin d → ℝ),
          (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (· ≤ m), w1 j * |∑ c : Fin d, A j c * x c|) ≤
            ∑ j ∈ Finset.univ.filter (· ≤ m),
              weightedOrliczWeights A w1 Δ α h j * |∑ c : Fin d, A j c * x c|) ∧
        8 * α * Δ * S_sens + 3 * Real.log (1 / δ_fail) ≤
          ((Finset.univ.filter fun i : Fin n ↦ h i = true).card : ℝ)}
  have hsens_bound : S_sens ≤
      4 * (d : ℝ) * Real.log (1 + κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) := by
    dsimp only [S_sens, w1]
    simp_rw [weightedOnlineL1Sensitivity_one_eq]
    exact sum_onlineL1Sensitivity_le_of_int A hκ hM hint
  have hsub : {h : Fin n → Bool | ¬(
      (∀ (m : Fin n) (x : Fin d → ℝ),
        |weightedOrliczNorm G (prefixWeights (m.val + 1)
            (weightedOrliczWeights A w1 Δ α h)) (A *ᵥ x) -
          weightedOrliczNorm G (prefixWeights (m.val + 1) w1) (A *ᵥ x)| ≤
          ε * weightedOrliczNorm G (prefixWeights (m.val + 1) w1) (A *ᵥ x)) ∧
      ((Finset.univ.filter fun i : Fin n ↦
          weightedOrliczWeights A w1 Δ α h i ≠ 0).card : ℝ) ≤
        32 * α * Δ * (d : ℝ) * Real.log (1 + κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
          3 * Real.log (1 / δ_fail))} ⊆ E₁ ∪ (E₂ ∪ E₃) := by
    intro h hh
    simp only [Set.mem_ofPred_eq] at hh
    by_cases h1 : h ∈ E₁
    · exact Or.inl h1
    · by_cases h2 : h ∈ E₂
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ⟨fun m x ↦ (not_not.mp h2 m x).1, ?_⟩)
        have hnot_card : ¬(((Finset.univ.filter fun i : Fin n ↦
            weightedOrliczWeights A w1 Δ α h i ≠ 0).card : ℝ) ≤
          32 * α * Δ * (d : ℝ) * Real.log (1 + κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
            3 * Real.log (1 / δ_fail)) := fun hle ↦ hh ⟨not_not.mp h1, hle⟩
        push Not at hnot_card
        have hsupp_le : (Finset.univ.filter fun i : Fin n ↦
            weightedOrliczWeights A w1 Δ α h i ≠ 0).card ≤
            (Finset.univ.filter fun i : Fin n ↦ h i = true).card := by
          refine Finset.card_le_card fun i hi ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_contra hf
          have hfalse : h i = false := Bool.eq_false_iff.mpr hf
          exact hi (weightedOrliczWeights_zero_of_false A w1 Δ α h i hfalse)
        have hsupp_r : ((Finset.univ.filter fun i : Fin n ↦
            weightedOrliczWeights A w1 Δ α h i ≠ 0).card : ℝ) ≤
            ((Finset.univ.filter fun i : Fin n ↦ h i = true).card : ℝ) := by
          exact_mod_cast hsupp_le
        have h8 : 8 * α * Δ * S_sens ≤
            32 * α * Δ * (d : ℝ) * Real.log (1 + κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) := by
          have := mul_le_mul_of_nonneg_left hsens_bound (show 0 ≤ 8 * α * Δ by positivity)
          linarith
        linarith
  have hP1 : ((orliczStreamingProcess A Δ α).toOuterMeasure E₁).toReal ≤ δ_fail :=
    weightedOrliczProcess_online_coreset G A hw1 (by linarith) hε0 hε1 hδf hα1 hα_orlicz hasp
  have hP2 : ((orliczStreamingProcess A Δ α).toOuterMeasure E₂).toReal ≤ δ_fail :=
    weightedOrliczProcess_l1_prefix_coreset A hw1 hΔ hδf hα1 hα_l1
  have hP3 : ((orliczStreamingProcess A Δ α).toOuterMeasure E₃).toReal ≤ δ_fail :=
    weightedOrliczProcess_rowCount_le A hw1 hΔ (by linarith) hδf hδf1
  have hμ := ((orliczStreamingProcess A Δ α).toOuterMeasure.mono hsub).trans
    ((measure_union_le (μ := (orliczStreamingProcess A Δ α).toOuterMeasure) E₁ (E₂ ∪ E₃)).trans
      (add_le_add le_rfl
        (measure_union_le (μ := (orliczStreamingProcess A Δ α).toOuterMeasure) E₂ E₃)))
  have htop23 : (orliczStreamingProcess A Δ α).toOuterMeasure E₂ +
      (orliczStreamingProcess A Δ α).toOuterMeasure E₃ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩
  have htop123 : (orliczStreamingProcess A Δ α).toOuterMeasure E₁ +
      ((orliczStreamingProcess A Δ α).toOuterMeasure E₂ +
        (orliczStreamingProcess A Δ α).toOuterMeasure E₃) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, htop23⟩
  have htot := (ENNReal.toReal_mono htop123 hμ).trans_eq <| by
    rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) htop23,
      ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)]
  exact htot.trans (by linarith)

end Papers.arxiv_2109_01635
