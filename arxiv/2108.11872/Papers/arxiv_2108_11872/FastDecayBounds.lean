module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.IndividualGD
public import Papers.arxiv_2108_11872.IndividualRidge
public import Papers.arxiv_2108_11872.Setup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Fast Eigenvalue Decay Bounds and Decreasing Gradient Descent Iterates

Formalization of the decreasing-error threshold `fastDecayUMin` ($u_{\min}(\eta)$), the
monotone gradient descent lemma (`expectedLoss_gdIterate_succ_le`), and the parametric/canonical
fast-decay gradient descent excess-risk lower bound (`gd_fast_decay_lower`).

## Main declarations

- `Papers.arxiv_2108_11872.fastDecayB`, `Papers.arxiv_2108_11872.fastDecayDenom`,
  `Papers.arxiv_2108_11872.fastDecayA`, `Papers.arxiv_2108_11872.fastDecayUMinWith`,
  `Papers.arxiv_2108_11872.fastDecayUMin`: ridge shrinkage weights $b_i$, spectral
  dominance ratio $A(u, \eta)$, and parametric/canonical threshold $u_{\min}(\eta)$.
- `Papers.arxiv_2108_11872.expectedLoss_gdIterate_succ_le_with`,
  `Papers.arxiv_2108_11872.expectedLoss_gdIterate_succ_le`: gradient descent expected loss
  decreases for $t \le t^{\star}(u_{\min}(\eta))$ under fine stepsize and nonemptiness.
- `Papers.arxiv_2108_11872.gd_fast_decay_lower_with`,
  `Papers.arxiv_2108_11872.gd_fast_decay_lower`: gradient descent excess-risk lower bound
  integrated over $(2 u_{\min}(\eta), s_1]$.

## Source correspondence

- Threshold $u_{\min}(\eta)$, Lemma `lem:DecreasingGradientDescent`, and Theorem `thm:GDLower2`:
  Appendix B.8, lines 4–34 and 276–465.

## Formalization Notes

- None for `lem:DecreasingGradientDescent` and `thm:GDLower2` once the feasible set below
  $s_1$ is assumed nonempty (so $u_{\min}(\eta)$ exists).
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2108_11872

/-! ### Definitions and Structural Properties of `fastDecayA` and `fastDecayUMin` -/

section Definitions

variable {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]

/-- Ridge shrinkage factor $b(s) = \lambda_{\star} / (\lambda_{\star} + s)$. -/
@[expose] def fastDecayB (lamStar s : ℝ) : ℝ :=
  lamStar / (lamStar + s)

theorem fastDecayB_def (lamStar s : ℝ) :
    fastDecayB lamStar s = lamStar / (lamStar + s) :=
  rfl

@[simp, grind =]
theorem fastDecayB_apply (lamStar s : ℝ) :
    fastDecayB lamStar s = lamStar / (lamStar + s) :=
  rfl

/-- Spectral denominator $\sum_{i : \lambda_{\star} < s_i \le u / 2} b_i$ in `fastDecayA`. -/
@[expose] def fastDecayDenom (M : LinearRegressionModel n d Ω) (u : ℝ) : ℝ :=
  ∑ i : Fin M.sampleCov.rank,
    if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u / 2 then
      fastDecayB M.optLam (M.posEigenvalues i)
    else 0

theorem fastDecayDenom_def (M : LinearRegressionModel n d Ω) (u : ℝ) :
    fastDecayDenom M u =
      ∑ i : Fin M.sampleCov.rank,
        if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u / 2 then
          fastDecayB M.optLam (M.posEigenvalues i)
        else 0 :=
  rfl

@[simp, grind =]
theorem fastDecayDenom_apply (M : LinearRegressionModel n d Ω) (u : ℝ) :
    fastDecayDenom M u =
      ∑ i : Fin M.sampleCov.rank,
        if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u / 2 then
          fastDecayB M.optLam (M.posEigenvalues i)
        else 0 :=
  rfl

/-- Dominance ratio $A(u, \eta)$ controlling the monotonicity of gradient descent loss. -/
@[expose] def fastDecayA (M : LinearRegressionModel n d Ω) (u η : ℝ) : ℝ :=
  ((∑ i : Fin M.sampleCov.rank,
      if u < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0) +
    (η / 2) * ∑ i : Fin M.sampleCov.rank,
      fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
        (1 + M.posEigenvalues i / M.optLam) ^ 2) / fastDecayDenom M u

theorem fastDecayA_def (M : LinearRegressionModel n d Ω) (u η : ℝ) :
    fastDecayA M u η =
      ((∑ i : Fin M.sampleCov.rank,
          if u < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0) +
        (η / 2) * ∑ i : Fin M.sampleCov.rank,
          fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
            (1 + M.posEigenvalues i / M.optLam) ^ 2) / fastDecayDenom M u :=
  rfl

@[simp, grind =]
theorem fastDecayA_apply (M : LinearRegressionModel n d Ω) (u η : ℝ) :
    fastDecayA M u η =
      ((∑ i : Fin M.sampleCov.rank,
          if u < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0) +
        (η / 2) * ∑ i : Fin M.sampleCov.rank,
          fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
            (1 + M.posEigenvalues i / M.optLam) ^ 2) / fastDecayDenom M u :=
  rfl

/-- Parametric infimum threshold
$u_{\min, c}(\eta) = \inf \{u > 2 \lambda_{\star} : \mathrm{denom}(u) > 0,\
A(u, \eta) \le 1 - e^{-c}\}$. -/
@[expose] def fastDecayUMinWith (c : ℝ) (M : LinearRegressionModel n d Ω) (η : ℝ) : ℝ :=
  sInf {u : ℝ | 2 * M.optLam < u ∧ 0 < fastDecayDenom M u ∧
    fastDecayA M u η ≤ 1 - Real.exp (-c)}

theorem fastDecayUMinWith_def (c : ℝ) (M : LinearRegressionModel n d Ω) (η : ℝ) :
    fastDecayUMinWith c M η =
      sInf {u : ℝ | 2 * M.optLam < u ∧ 0 < fastDecayDenom M u ∧
        fastDecayA M u η ≤ 1 - Real.exp (-c)} :=
  rfl

@[simp, grind =]
theorem fastDecayUMinWith_apply (c : ℝ) (M : LinearRegressionModel n d Ω) (η : ℝ) :
    fastDecayUMinWith c M η =
      sInf {u : ℝ | 2 * M.optLam < u ∧ 0 < fastDecayDenom M u ∧
        fastDecayA M u η ≤ 1 - Real.exp (-c)} :=
  rfl

/-- Canonical threshold $u_{\min}(\eta) = u_{\min, 1/64}(\eta)$ from Lemma
`lem:DecreasingGradientDescent`. -/
@[expose] def fastDecayUMin (M : LinearRegressionModel n d Ω) (η : ℝ) : ℝ :=
  fastDecayUMinWith (1 / 64) M η

theorem fastDecayUMin_def (M : LinearRegressionModel n d Ω) (η : ℝ) :
    fastDecayUMin M η = fastDecayUMinWith (1 / 64) M η :=
  rfl

@[simp, grind =]
theorem fastDecayUMin_apply (M : LinearRegressionModel n d Ω) (η : ℝ) :
    fastDecayUMin M η = fastDecayUMinWith (1 / 64) M η :=
  rfl

private lemma fastDecayB_pos {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    0 < fastDecayB lam s := by
  rw [fastDecayB_apply]
  positivity

private lemma fastDecayB_le_div {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    fastDecayB lam s ≤ lam / s := by
  rw [fastDecayB_apply]
  exact div_le_div_of_nonneg_left hlam.le hs (by linarith)

private lemma div_le_fastDecayB {lam s : ℝ} (hlam : 0 < lam) (hls : lam ≤ s) :
    lam / (2 * s) ≤ fastDecayB lam s := by
  rw [fastDecayB_apply]
  have hs : 0 < s := hlam.trans_le hls
  exact div_le_div_of_nonneg_left hlam.le (by positivity) (by linarith)

theorem fastDecayDenom_nonneg (M : LinearRegressionModel n d Ω) (u : ℝ) :
    0 ≤ fastDecayDenom M u := by
  rw [fastDecayDenom_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact (fastDecayB_pos M.optLam_pos (M.posEigenvalues_pos i)).le
  · exact le_rfl

theorem fastDecayDenom_monotone (M : LinearRegressionModel n d Ω) :
    Monotone (fastDecayDenom M) := by
  intro u v huv
  rw [fastDecayDenom_apply, fastDecayDenom_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hu hv hv
  · exact le_rfl
  · exfalso
    exact hv ⟨hu.1, hu.2.trans (div_le_div_of_nonneg_right huv zero_le_two)⟩
  · exact (fastDecayB_pos M.optLam_pos (M.posEigenvalues_pos i)).le
  · exact le_rfl

private lemma fastDecayNum_antitone (M : LinearRegressionModel n d Ω) {η : ℝ} (_hη : 0 ≤ η) :
    Antitone (fun u =>
      (∑ i : Fin M.sampleCov.rank,
        if u < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0) +
      (η / 2) * ∑ i : Fin M.sampleCov.rank,
        fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
          (1 + M.posEigenvalues i / M.optLam) ^ 2) := by
  intro u v huv
  refine add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
  by_cases hv : v < M.posEigenvalues i
  · have hu : u < M.posEigenvalues i := lt_of_le_of_lt huv hv
    rw [ite_eq_left hv, ite_eq_left hu]
  · rw [ite_eq_right hv]
    split_ifs
    · exact (fastDecayB_pos M.optLam_pos (M.posEigenvalues_pos i)).le
    · exact le_rfl

private lemma fastDecayNum_nonneg (M : LinearRegressionModel n d Ω) {η : ℝ} (hη : 0 ≤ η)
    (u : ℝ) :
    0 ≤ (∑ i : Fin M.sampleCov.rank,
        if u < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0) +
      (η / 2) * ∑ i : Fin M.sampleCov.rank,
        fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
          (1 + M.posEigenvalues i / M.optLam) ^ 2 := by
  have h1 : 0 ≤ ∑ i : Fin M.sampleCov.rank,
      if u < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0 :=
    Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact (fastDecayB_pos M.optLam_pos (M.posEigenvalues_pos i)).le
      · exact le_rfl
  have hlam : 0 < M.optLam := M.optLam_pos
  have h2 : 0 ≤ ∑ i : Fin M.sampleCov.rank,
      fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
        (1 + M.posEigenvalues i / M.optLam) ^ 2 :=
    Finset.sum_nonneg fun i _ => by
      have hsi : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
      have hb : 0 ≤ fastDecayB M.optLam (M.posEigenvalues i) := (fastDecayB_pos hlam hsi).le
      positivity
  positivity

theorem fastDecayA_antitoneOn (M : LinearRegressionModel n d Ω) {η : ℝ} (hη : 0 ≤ η) :
    AntitoneOn (fun u => fastDecayA M u η) {u : ℝ | 0 < fastDecayDenom M u} := by
  intro u hu v _ huv
  dsimp only
  rw [fastDecayA_apply, fastDecayA_apply]
  have hnum :
      (∑ i : Fin M.sampleCov.rank,
          if v < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0) +
        (η / 2) * ∑ i : Fin M.sampleCov.rank,
          fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
            (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
      (∑ i : Fin M.sampleCov.rank,
          if u < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0) +
        (η / 2) * ∑ i : Fin M.sampleCov.rank,
          fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
            (1 + M.posEigenvalues i / M.optLam) ^ 2 :=
    fastDecayNum_antitone M hη huv
  exact div_le_div₀ (fastDecayNum_nonneg M hη u) hnum hu (fastDecayDenom_monotone M huv)

private lemma fastDecay_right_const (M : LinearRegressionModel n d Ω) (u₀ η : ℝ) :
    ∃ δ > 0, ∀ u ∈ Set.Ico u₀ (u₀ + δ),
      fastDecayDenom M u = fastDecayDenom M u₀ ∧ fastDecayA M u η = fastDecayA M u₀ η := by
  classical
  let S₁ : Finset (Fin M.sampleCov.rank) :=
    Finset.univ.filter fun i => u₀ < 2 * M.posEigenvalues i
  let S₂ : Finset (Fin M.sampleCov.rank) :=
    Finset.univ.filter fun i => u₀ < M.posEigenvalues i
  let d₁ : ℝ := if h₁ : S₁.Nonempty then S₁.inf' h₁ (fun i => 2 * M.posEigenvalues i - u₀) else 1
  let d₂ : ℝ := if h₂ : S₂.Nonempty then S₂.inf' h₂ (fun i => M.posEigenvalues i - u₀) else 1
  have hd₁ : 0 < d₁ := by
    dsimp [d₁]
    split_ifs with h₁
    · rw [Finset.lt_inf'_iff]
      intro i hi
      linarith [(Finset.mem_filter.mp hi).2]
    · exact zero_lt_one
  have hd₂ : 0 < d₂ := by
    dsimp [d₂]
    split_ifs with h₂
    · rw [Finset.lt_inf'_iff]
      intro i hi
      linarith [(Finset.mem_filter.mp hi).2]
    · exact zero_lt_one
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun u hu => ?_⟩
  have hu_ge : u₀ ≤ u := hu.1
  have hu_lt₁ : u < u₀ + d₁ := by linarith [hu.2, min_le_left d₁ d₂]
  have hu_lt₂ : u < u₀ + d₂ := by linarith [hu.2, min_le_right d₁ d₂]
  have hden : fastDecayDenom M u = fastDecayDenom M u₀ := by
    rw [fastDecayDenom_apply, fastDecayDenom_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : u₀ < 2 * M.posEigenvalues i
    · have him : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hmin : d₁ ≤ 2 * M.posEigenvalues i - u₀ := by
        dsimp [d₁]
        rw [dite_eq_left ⟨i, him⟩]
        exact Finset.inf'_le _ him
      have hnot_u : ¬ M.posEigenvalues i ≤ u / 2 := by linarith
      have hnot_u₀ : ¬ M.posEigenvalues i ≤ u₀ / 2 := by linarith
      simp [hnot_u, hnot_u₀]
    · have hle_u₀ : M.posEigenvalues i ≤ u₀ / 2 := by linarith
      have hle_u : M.posEigenvalues i ≤ u / 2 := by linarith
      simp [hle_u, hle_u₀]
  have hnum :
      (∑ i : Fin M.sampleCov.rank,
        if u < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0) =
      ∑ i : Fin M.sampleCov.rank,
        if u₀ < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : u₀ < M.posEigenvalues i
    · have him : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hmin : d₂ ≤ M.posEigenvalues i - u₀ := by
        dsimp [d₂]
        rw [dite_eq_left ⟨i, him⟩]
        exact Finset.inf'_le _ him
      have hlt_u : u < M.posEigenvalues i := by linarith
      simp [hi, hlt_u]
    · have hnot_u : ¬ u < M.posEigenvalues i := by linarith
      simp [hi, hnot_u]
  refine ⟨hden, ?_⟩
  rw [fastDecayA_apply, fastDecayA_apply, hden, hnum]

theorem fastDecayUMinWith_mem {c : ℝ} (M : LinearRegressionModel n d Ω) (η : ℝ)
    (hS : ∃ u : ℝ, 2 * M.optLam < u ∧ 0 < fastDecayDenom M u ∧
      fastDecayA M u η ≤ 1 - Real.exp (-c)) :
    2 * M.optLam < fastDecayUMinWith c M η ∧
      0 < fastDecayDenom M (fastDecayUMinWith c M η) ∧
      fastDecayA M (fastDecayUMinWith c M η) η ≤ 1 - Real.exp (-c) := by
  classical
  let S : Set ℝ :=
    {u : ℝ | 2 * M.optLam < u ∧ 0 < fastDecayDenom M u ∧ fastDecayA M u η ≤ 1 - Real.exp (-c)}
  have hSne : S.Nonempty := hS
  have hSbdd : BddBelow S := ⟨2 * M.optLam, fun _ hu => hu.1.le⟩
  obtain ⟨u₁, hu₁⟩ := hS
  let T : Finset (Fin M.sampleCov.rank) :=
    Finset.univ.filter fun i => M.optLam < M.posEigenvalues i
  have hTne : T.Nonempty := by
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty] at hTe
    have hzero : fastDecayDenom M u₁ = 0 := by
      rw [fastDecayDenom_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ M.optLam < M.posEigenvalues i := by
        intro hlt
        have : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        rw [hTe] at this
        exact Finset.notMem_empty i this
      simp [hnot]
    linarith [hu₁.2.1]
  let ulb : ℝ := T.inf' hTne (fun i => 2 * M.posEigenvalues i)
  have hulb_gt : 2 * M.optLam < ulb := by
    dsimp [ulb]
    rw [Finset.lt_inf'_iff]
    intro i hi
    linarith [(Finset.mem_filter.mp hi).2]
  have hulb_le : ulb ≤ sInf S := by
    refine le_csInf hSne fun u hu => ?_
    by_contra hlt
    push Not at hlt
    have hzero : fastDecayDenom M u = 0 := by
      rw [fastDecayDenom_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hi
      · exfalso
        have him : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.1⟩
        have hle : ulb ≤ 2 * M.posEigenvalues i := Finset.inf'_le _ him
        linarith [hi.2]
      · rfl
    linarith [hu.2.1]
  change 2 * M.optLam < sInf S ∧ 0 < fastDecayDenom M (sInf S) ∧
    fastDecayA M (sInf S) η ≤ 1 - Real.exp (-c)
  have humin_gt : 2 * M.optLam < sInf S := hulb_gt.trans_le hulb_le
  obtain ⟨δ, hδ, hconst⟩ := fastDecay_right_const M (sInf S) η
  obtain ⟨u, huS, hu_lt⟩ := (csInf_lt_iff hSbdd hSne).mp (lt_add_of_pos_right (sInf S) hδ)
  have hu_mem : u ∈ Set.Ico (sInf S) (sInf S + δ) := ⟨csInf_le hSbdd huS, hu_lt⟩
  obtain ⟨hden_eq, hA_eq⟩ := hconst u hu_mem
  exact ⟨humin_gt, hden_eq ▸ huS.2.1, hA_eq ▸ huS.2.2⟩

theorem fastDecayUMinWith_le_of_mem {c : ℝ} (M : LinearRegressionModel n d Ω) {η u : ℝ}
    (h1 : 2 * M.optLam < u) (h2 : 0 < fastDecayDenom M u)
    (h3 : fastDecayA M u η ≤ 1 - Real.exp (-c)) :
    fastDecayUMinWith c M η ≤ u :=
  csInf_le ⟨2 * M.optLam, fun _ hv => hv.1.le⟩ ⟨h1, h2, h3⟩

end Definitions

/-! ### Decreasing Gradient Descent and Fast-Decay Lower Bound -/

section DecreasingAndLower

variable {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]

private lemma mul_lt_one_of_lt_inv {a b : ℝ} (ha : 0 < a) (hb : b < a⁻¹) : a * b < 1 := by
  calc
    a * b < a * a⁻¹ := mul_lt_mul_of_pos_left hb ha
    _ = 1 := mul_inv_cancel₀ ha.ne'

private lemma lt_inv_of_mul_lt_one {a b : ℝ} (ha : 0 < a) (hab : a * b < 1) : b < a⁻¹ := by
  calc
    b = a⁻¹ * (a * b) := by field_simp
    _ < a⁻¹ * 1 := mul_lt_mul_of_pos_left hab (inv_pos.mpr ha)
    _ = a⁻¹ := mul_one _

private lemma one_add_div_sqrt_ge {x : ℝ} (hx : 0 ≤ x) :
    1 + (1 / 3 : ℝ) * min x 1 ≤ (1 + x) / Real.sqrt (1 + x + x ^ 2 / 6) := by
  have hrad_pos : 0 < 1 + x + x ^ 2 / 6 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + x + x ^ 2 / 6) := Real.sqrt_pos.mpr hrad_pos
  have hlhs_nn : 0 ≤ 1 + (1 / 3 : ℝ) * min x 1 := by
    have : 0 ≤ min x 1 := le_min hx zero_le_one
    positivity
  rw [le_div_iff₀ hsqrt_pos]
  have hsq : ((1 + (1 / 3 : ℝ) * min x 1) * Real.sqrt (1 + x + x ^ 2 / 6)) ^ 2 ≤
      (1 + x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [min_eq_left hx1]
      have hdiff : (1 + x) ^ 2 - (1 + (1 / 3 : ℝ) * x) ^ 2 * (1 + x + x ^ 2 / 6) =
          x * (18 + 3 * x - 12 * x ^ 2 - x ^ 3) / 54 := by ring
      have hx2 : x ^ 2 ≤ 1 := by nlinarith
      have hx3 : x ^ 3 ≤ 1 := by nlinarith
      have hpoly : 0 ≤ x * (18 + 3 * x - 12 * x ^ 2 - x ^ 3) / 54 := by
        refine div_nonneg (mul_nonneg hx ?_) (by norm_num)
        linarith
      linarith
    · rw [min_eq_right hx1.le]
      have hdiff : (1 + x) ^ 2 - (1 + (1 / 3 : ℝ) * 1) ^ 2 * (1 + x + x ^ 2 / 6) =
          (38 * (x - 1) ^ 2 + 88 * (x - 1) + 8) / 54 := by ring
      have hpoly : 0 ≤ (38 * (x - 1) ^ 2 + 88 * (x - 1) + 8) / 54 := by
        have hx1' : 0 ≤ x - 1 := sub_nonneg.mpr hx1.le
        have hsq' : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
        positivity
      linarith
  nlinarith

private lemma log_one_add_div_sub_ge {lam s u : ℝ} (hlam : 0 < lam) (hls : lam < s)
    (hsu : s ≤ u) :
    (1 / 6 : ℝ) * (s⁻¹ - u⁻¹) ≤
      Real.log (1 + s / lam) / s - Real.log (1 + u / lam) / u := by
  let h : ℝ → ℝ := fun z => Real.log (1 + z / lam) / z - (1 / 6 : ℝ) * z⁻¹
  let h' : ℝ → ℝ := fun z =>
    (z / (z + lam) - Real.log (1 + z / lam) + 1 / 6) / z ^ 2
  have h1p : Continuous fun z : ℝ => 1 + z / lam := by fun_prop
  have hid : Continuous fun z : ℝ => z := by fun_prop
  have hcont : ContinuousOn h (Set.Ioi lam) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div ?_ hid.continuousOn fun z hz => (hlam.trans (Set.mem_Ioi.mp hz)).ne'
      exact h1p.continuousOn.log fun z hz =>
        (by linarith [div_pos (hlam.trans (Set.mem_Ioi.mp hz)) hlam] : (1 + z / lam) ≠ 0)
    · exact continuousOn_const.mul
        (hid.continuousOn.inv₀ fun z hz => (hlam.trans (Set.mem_Ioi.mp hz)).ne')
  have hderiv : ∀ z ∈ interior (Set.Ioi lam),
      HasDerivWithinAt h (h' z) (interior (Set.Ioi lam)) z := by
    intro z hz
    rw [interior_Ioi] at hz
    have hz_pos : 0 < z := hlam.trans (Set.mem_Ioi.mp hz)
    have h1p_pos : 0 < 1 + z / lam := by positivity
    have hhid : HasDerivAt (fun y : ℝ => y) 1 z := hasDerivAt_id' z
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y / lam))
        ((1 / lam) / (1 + z / lam)) z := by
      have hlin : HasDerivAt (fun y : ℝ => 1 + y / lam) (1 / lam) z := by
        convert (hhid.div_const lam).const_add 1 using 1
      exact hlin.log h1p_pos.ne'
    have hdiv : HasDerivAt (fun y : ℝ => Real.log (1 + y / lam) / y)
        (((1 / lam) / (1 + z / lam) * z - Real.log (1 + z / lam) * 1) / z ^ 2) z :=
      hlog.div hhid hz_pos.ne'
    have hinv : HasDerivAt (fun y : ℝ => (1 / 6 : ℝ) * y⁻¹)
        ((1 / 6 : ℝ) * (-1 / z ^ 2)) z := by
      have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-1 / z ^ 2) z := by
        convert hhid.inv hz_pos.ne' using 1
      exact hi.const_mul (1 / 6 : ℝ)
    have heq : h' z = ((1 / lam) / (1 + z / lam) * z - Real.log (1 + z / lam) * 1) / z ^ 2 -
        (1 / 6 : ℝ) * (-1 / z ^ 2) := by
      dsimp [h']
      have hrat : z / (z + lam) = (1 / lam) / (1 + z / lam) * z := by
        field_simp
        ring
      rw [hrat]
      ring
    rw [heq]
    exact (hdiv.sub hinv).hasDerivWithinAt
  have hnonpos : ∀ z ∈ interior (Set.Ioi lam), h' z ≤ 0 := by
    intro z hz
    rw [interior_Ioi] at hz
    have hlam_lt_z : lam < z := Set.mem_Ioi.mp hz
    have hz_pos : 0 < z := hlam.trans hlam_lt_z
    let x : ℝ := z / lam
    have hx_gt : 1 < x := (one_lt_div hlam).mpr hlam_lt_z
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt
    have hsqrt_lb := inv_sqrt_le_log_one_add_div hx_pos
    have hineq := one_add_div_sqrt_ge hx_pos.le
    rw [min_eq_right hx_gt.le] at hineq
    have hrad_pos : 0 < 1 + x + x ^ 2 / 6 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (1 + x + x ^ 2 / 6) := Real.sqrt_pos.mpr hrad_pos
    have hlog_lb : (1 + (1 / 3 : ℝ)) * (z / (z + lam)) ≤ Real.log (1 + z / lam) := by
      have h1 : x * (Real.sqrt (1 + x + x ^ 2 / 6))⁻¹ ≤ Real.log (1 + x) := by
        rwa [le_div_iff₀ hx_pos, mul_comm] at hsqrt_lb
      have h2 : (1 + (1 / 3 : ℝ) * 1) * (x / (1 + x)) ≤
          x * (Real.sqrt (1 + x + x ^ 2 / 6))⁻¹ := by
        have hmul := mul_le_mul_of_nonneg_left hineq (show 0 ≤ x / (1 + x) by positivity)
        have hleft : (x / (1 + x)) * ((1 + x) / Real.sqrt (1 + x + x ^ 2 / 6)) =
            x * (Real.sqrt (1 + x + x ^ 2 / 6))⁻¹ := by
          field_simp
        nlinarith
      have hx_eq : x / (1 + x) = z / (z + lam) := by
        dsimp [x]
        field_simp
        ring
      rw [hx_eq] at h2
      linarith
    have hnum_le : z / (z + lam) - Real.log (1 + z / lam) ≤ -(1 / 6 : ℝ) := by
      have hhalf : (1 / 2 : ℝ) ≤ z / (z + lam) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    dsimp [h']
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg z)
  have hanti : AntitoneOn h (Set.Ioi lam) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi lam) hcont hderiv hnonpos
  have hle : h u ≤ h s := hanti hls (hls.trans_le hsu) hsu
  have hle' : Real.log (1 + u / lam) / u - (1 / 6 : ℝ) * u⁻¹ ≤
      Real.log (1 + s / lam) / s - (1 / 6 : ℝ) * s⁻¹ := hle
  linarith [show (1 / 6 : ℝ) * (s⁻¹ - u⁻¹) = (1 / 6 : ℝ) * s⁻¹ - (1 / 6 : ℝ) * u⁻¹ by ring]

/-- Lower bound on the scaled difference of optimal gradient descent iteration counts between two
eigenvalues satisfying $2 s \le u$. -/
theorem optIterCount_sub_mul_ge {lam η s₁ s u : ℝ} (hlam : 0 < lam) (hη : 0 < η)
    (hls₁ : lam < s₁) (hls : lam < s) (hss₁ : s ≤ s₁) (h2su : 2 * s ≤ u)
    (hu_inv : u < η⁻¹) (hη₁ : η ≤ (64 * s₁ * Real.log (1 + s₁ / lam))⁻¹) :
    (13 / 192 : ℝ) ≤ η * s * (optIterCount lam η s - optIterCount lam η u) := by
  have hs_pos : 0 < s := hlam.trans hls
  have hu_pos : 0 < u := by linarith
  have hs₁_pos : 0 < s₁ := hlam.trans hls₁
  have hlog₁_pos : 0 < Real.log (1 + s₁ / lam) := Real.log_pos (by linarith [div_pos hs₁_pos hlam])
  have hη_bound : η * s₁ * Real.log (1 + s₁ / lam) ≤ 1 / 64 := by
    have h1 : η ≤ (64 * (s₁ * Real.log (1 + s₁ / lam)))⁻¹ := by
      simpa only [mul_assoc] using hη₁
    have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 64 * (s₁ * Real.log (1 + s₁ / lam)) by
      positivity)
    rw [inv_mul_cancel₀ (by positivity)] at hmul
    linarith
  have hηs_pos : 0 < η * s := mul_pos hη hs_pos
  have hηu_pos : 0 < η * u := mul_pos hη hu_pos
  have hηu_lt : η * u < 1 := by
    calc
      η * u < η * η⁻¹ := mul_lt_mul_of_pos_left hu_inv hη
      _ = 1 := mul_inv_cancel₀ hη.ne'
  have hηs_lt : η * s < 1 := lt_of_le_of_lt (by nlinarith) hηu_lt
  have h1ms_pos : 0 < 1 - η * s := sub_pos.mpr hηs_lt
  have h1mu_pos : 0 < 1 - η * u := sub_pos.mpr hηu_lt
  have hlog_s_pos : 0 < Real.log (1 + s / lam) := Real.log_pos (by linarith [div_pos hs_pos hlam])
  have hlog_u_pos : 0 < Real.log (1 + u / lam) := Real.log_pos (by linarith [div_pos hu_pos hlam])
  have hden_s_pos : 0 < -Real.log (1 - η * s) :=
    neg_pos.mpr (Real.log_neg h1ms_pos (sub_lt_self 1 hηs_pos))
  have hden_u_pos : 0 < -Real.log (1 - η * u) :=
    neg_pos.mpr (Real.log_neg h1mu_pos (sub_lt_self 1 hηu_pos))
  have hden_s_ub : -Real.log (1 - η * s) ≤ (η * s) / (1 - η * s) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1ms_pos
    have h2 : (1 - η * s)⁻¹ - 1 = (η * s) / (1 - η * s) := by
      field_simp
      ring
    linarith
  have hden_u_lb : η * u ≤ -Real.log (1 - η * u) := by
    linarith [Real.log_le_sub_one_of_pos h1mu_pos]
  have htstar_s_lb :
      ((1 - η * s) / (η * s)) * Real.log (1 + s / lam) ≤ optIterCount lam η s := by
    rw [optIterCount_of_ne_zero hs_pos.ne']
    have hinv : (1 - η * s) / (η * s) ≤ (-Real.log (1 - η * s))⁻¹ := by
      have h := inv_anti₀ hden_s_pos hden_s_ub
      rwa [inv_div] at h
    rw [div_eq_mul_inv (Real.log (1 + s / lam)) (-Real.log (1 - η * s)),
      mul_comm ((1 - η * s) / (η * s)) (Real.log (1 + s / lam))]
    exact mul_le_mul_of_nonneg_left hinv hlog_s_pos.le
  have htstar_u_ub :
      optIterCount lam η u ≤ Real.log (1 + u / lam) / (η * u) := by
    rw [optIterCount_of_ne_zero hu_pos.ne']
    exact div_le_div_of_nonneg_left hlog_u_pos.le hηu_pos hden_u_lb
  have hdiff_lb :
      (η⁻¹ * (Real.log (1 + s / lam) / s - Real.log (1 + u / lam) / u) -
        Real.log (1 + s / lam)) ≤ optIterCount lam η s - optIterCount lam η u := by
    have heq : ((1 - η * s) / (η * s)) * Real.log (1 + s / lam) -
        Real.log (1 + u / lam) / (η * u) =
        η⁻¹ * (Real.log (1 + s / lam) / s - Real.log (1 + u / lam) / u) -
          Real.log (1 + s / lam) := by
      field_simp
      ring
    linarith
  have hlog_diff := log_one_add_div_sub_ge hlam hls (by linarith : s ≤ u)
  have hmul_lb : (1 / 12 : ℝ) - η * s * Real.log (1 + s / lam) ≤
      η * s * (optIterCount lam η s - optIterCount lam η u) := by
    have h1 : (1 / 6 : ℝ) * (s * (s⁻¹ - u⁻¹)) ≤
        s * (Real.log (1 + s / lam) / s - Real.log (1 + u / lam) / u) := by
      have := mul_le_mul_of_nonneg_left hlog_diff hs_pos.le
      linarith
    have h2 : (1 / 2 : ℝ) ≤ s * (s⁻¹ - u⁻¹) := by
      have heq : s * (s⁻¹ - u⁻¹) = 1 - s / u := by
        field_simp
      have hsu : s / u ≤ 1 / 2 := (div_le_iff₀ hu_pos).mpr (by linarith)
      linarith
    have h3 : (1 / 12 : ℝ) ≤
        η * s * (η⁻¹ * (Real.log (1 + s / lam) / s - Real.log (1 + u / lam) / u)) := by
      have heq : η * s * (η⁻¹ * (Real.log (1 + s / lam) / s - Real.log (1 + u / lam) / u)) =
          s * (Real.log (1 + s / lam) / s - Real.log (1 + u / lam) / u) := by
        field_simp
      linarith
    have h4 := mul_le_mul_of_nonneg_left hdiff_lb hηs_pos.le
    linarith
  have hlog_mono : η * s * Real.log (1 + s / lam) ≤ η * s₁ * Real.log (1 + s₁ / lam) := by
    have hlog_le : Real.log (1 + s / lam) ≤ Real.log (1 + s₁ / lam) := by
      refine Real.log_le_log (by positivity) ?_
      have := div_le_div_of_nonneg_right hss₁ hlam.le
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hss₁ hη.le) hlog_le hlog_s_pos.le (by positivity)
  linarith

/-- Upper bound $\eta s_1 < 1$ implied by the fine stepsize condition
$\eta \le (64 s_1 \log(1 + s_1 / \lambda_{\star}))^{-1}$ when $\lambda_{\star} < s_1$. -/
theorem eta_s1_lt_inv_of_hη₁ {lam η s₁ : ℝ} (hlam : 0 < lam) (hη : 0 < η)
    (hls₁ : lam < s₁) (hη₁ : η ≤ (64 * s₁ * Real.log (1 + s₁ / lam))⁻¹) :
    η * s₁ < 1 := by
  have hs₁_pos : 0 < s₁ := hlam.trans hls₁
  have h2_lt : 2 < 1 + s₁ / lam := by
    have : 1 < s₁ / lam := (one_lt_div hlam).mpr hls₁
    linarith
  have hlog_gt : 1 / 2 < Real.log (1 + s₁ / lam) := by
    have hlog2 : 1 / 2 < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt two_pos]
      have hexp :=
        Real.exp_bound' (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num) (by norm_num : 0 < 3)
      rw [show (∑ m ∈ Finset.range 3, (1 / 2 : ℝ) ^ m / m.factorial) = 13 / 8 by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num] at hexp
      norm_num [Nat.factorial] at hexp
      linarith
    exact hlog2.trans (Real.log_lt_log two_pos h2_lt)
  have hmul_le : η * (64 * s₁ * Real.log (1 + s₁ / lam)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hη₁
      (show 0 ≤ 64 * s₁ * Real.log (1 + s₁ / lam) by positivity)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have : 32 * (η * s₁) < η * (64 * s₁ * Real.log (1 + s₁ / lam)) := by
    nlinarith [mul_pos hη hs₁_pos]
  linarith

private lemma rank_pos_and_lam_lt_s1_of_denom_pos {M : LinearRegressionModel n d Ω} {u : ℝ}
    (hden : 0 < fastDecayDenom M u) :
    0 < M.sampleCov.rank ∧ M.optLam < M.eigenvalues ⟨0, NeZero.pos d⟩ := by
  have hex : ∃ i : Fin M.sampleCov.rank,
      M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u / 2 := by
    by_contra hnone
    push Not at hnone
    have hzero : fastDecayDenom M u = 0 := by
      rw [fastDecayDenom_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hi
      · exfalso
        exact (hnone i hi.1).not_ge hi.2
      · rfl
    linarith
  obtain ⟨i, hi1, _⟩ := hex
  have hr : 0 < M.sampleCov.rank := Fin.pos i
  have hle : M.posEigenvalues i ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ :=
    M.eigenvalues_antitone (Fin.zero_le _)
  exact ⟨hr, hi1.trans_le hle⟩

private lemma expectedLoss_gdIterate_succ_le_zero {M : LinearRegressionModel n d Ω} {η : ℝ}
    (hη0 : 0 < η) (hηs₁ : η * M.eigenvalues ⟨0, NeZero.pos d⟩ < 1)
    (hlams₁ : M.optLam < M.eigenvalues ⟨0, NeZero.pos d⟩) :
    M.expectedLoss (M.gdIterate η 1) ≤ M.expectedLoss (M.gdIterate η 0) := by
  have hdiff : M.expectedLoss (M.gdIterate η 1) - M.expectedLoss (M.gdIterate η 0) =
      M.excessRisk (M.gdIterate η 1) - M.excessRisk (M.gdIterate η 0) := by
    rw [LinearRegressionModel.excessRisk_apply, LinearRegressionModel.excessRisk_apply]
    ring
  rw [← sub_nonpos, hdiff, M.gdIterate_eq_spectralShrinker, M.gdIterate_eq_spectralShrinker,
    excessRisk_gdShrinker, excessRisk_gdShrinker, ← mul_sub, ← Finset.sum_sub_distrib]
  have hlam : 0 < M.optLam := M.optLam_pos
  have hψ : 0 < M.ψ := M.hψ
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun i _ => ?_)
  have hsi : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
  have hsi_le : M.posEigenvalues i ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ :=
    M.eigenvalues_antitone (Fin.zero_le _)
  have hηsi : η * (M.optLam + M.posEigenvalues i) < 2 := by
    have h1 : M.optLam + M.posEigenvalues i ≤ 2 * M.eigenvalues ⟨0, NeZero.pos d⟩ := by linarith
    have h2 : η * (M.optLam + M.posEigenvalues i) ≤ 2 * (η * M.eigenvalues ⟨0, NeZero.pos d⟩) := by
      nlinarith
    linarith
  have halg :
      (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
          ((1 - η * M.posEigenvalues i) ^ 1 - M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 -
        (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
          ((1 - η * M.posEigenvalues i) ^ 0 - M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 =
      (η * M.posEigenvalues i / M.optLam) * (η * (M.optLam + M.posEigenvalues i) - 2) := by
    field_simp
    ring
  rw [halg]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

private lemma optIterCount_continuousOn_Ioo {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) :
    ContinuousOn (optIterCount lam η) (Set.Ioo 0 η⁻¹) := by
  have heq : Set.EqOn (optIterCount lam η)
      (fun u => Real.log (1 + u / lam) / (-Real.log (1 - η * u))) (Set.Ioo 0 η⁻¹) :=
    fun u hu => optIterCount_of_ne_zero hu.1.ne'
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.div ?_ ?_ fun u hu => ?_
  · exact (by fun_prop : Continuous fun u : ℝ => 1 + u / lam).continuousOn.log fun u hu =>
      ne_of_gt (by linarith [div_pos hu.1 hlam])
  · exact ContinuousOn.neg
      ((by fun_prop : Continuous fun u : ℝ => 1 - η * u).continuousOn.log fun u hu =>
        ne_of_gt (sub_pos.mpr (mul_lt_one_of_lt_inv hη hu.2)))
  · have hηu_pos : 0 < η * u := mul_pos hη hu.1
    have hηu_lt : η * u < 1 := mul_lt_one_of_lt_inv hη hu.2
    linarith [Real.log_neg (sub_pos.mpr hηu_lt) (sub_lt_self 1 hηu_pos)]

private lemma exists_u_optIterCount_eq {lam η u_min : ℝ} {t : ℕ} (hlam : 0 < lam) (hη : 0 < η)
    (hu_min : 0 < u_min) (hu_inv : u_min < η⁻¹) (ht1 : 1 ≤ t)
    (ht : (t : ℝ) ≤ optIterCount lam η u_min) :
    ∃ u ∈ Set.Ico u_min η⁻¹, optIterCount lam η u = (t : ℝ) := by
  let a : ℝ := (1 - η * u_min) / 2
  let b : ℝ := (2 + (η * lam)⁻¹)⁻¹
  let eps : ℝ := min a b
  have h1mu : 0 < 1 - η * u_min := sub_pos.mpr (mul_lt_one_of_lt_inv hη hu_inv)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have heps_pos : 0 < eps := lt_min ha_pos hb_pos
  have heps_lt_1mu : eps < 1 - η * u_min :=
    (min_le_left a b).trans_lt (by dsimp [a]; linarith)
  have heps_lt_1 : eps < 1 := by
    have h1mu_le : 1 - η * u_min ≤ 1 := sub_le_self 1 (mul_pos hη hu_min).le
    exact heps_lt_1mu.trans_le h1mu_le
  let v : ℝ := (1 - eps) * η⁻¹
  have hu_lt_v : u_min < v := by
    dsimp [v]
    calc
      u_min = (1 - (1 - η * u_min)) * η⁻¹ := by field_simp; ring
      _ < (1 - eps) * η⁻¹ := mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hη)
  have hv_lt_inv : v < η⁻¹ := by
    dsimp [v]
    calc
      (1 - eps) * η⁻¹ < 1 * η⁻¹ := mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hη)
      _ = η⁻¹ := one_mul _
  have hv_pos : 0 < v := hu_min.trans hu_lt_v
  have hv_eval : optIterCount lam η v < (t : ℝ) := by
    rw [optIterCount_of_ne_zero hv_pos.ne']
    have h1mv : 1 - η * v = eps := by
      dsimp [v]
      field_simp
      ring
    rw [h1mv]
    have hlog_eps : 0 < -Real.log eps := neg_pos.mpr (Real.log_neg heps_pos heps_lt_1)
    have hnum_lt : Real.log (1 + v / lam) < -Real.log eps := by
      rw [← Real.log_inv]
      refine Real.log_lt_log (by positivity) ?_
      have hv_ub : v < η⁻¹ := hv_lt_inv
      have h1 : 1 + v / lam < 1 + (η * lam)⁻¹ := by
        have : v / lam < (η * lam)⁻¹ := by
          rw [show (η * lam)⁻¹ = η⁻¹ / lam by field_simp]
          exact div_lt_div_of_pos_right hv_ub hlam
        linarith
      have h2 : 1 + (η * lam)⁻¹ < eps⁻¹ := by
        have hle_b : eps ≤ b := min_le_right a b
        have hb_inv : b⁻¹ ≤ eps⁻¹ := inv_anti₀ heps_pos hle_b
        have hbeq : b⁻¹ = 2 + (η * lam)⁻¹ := inv_inv _
        linarith
      exact h1.trans h2
    have hlt1 : Real.log (1 + v / lam) / (-Real.log eps) < 1 := (div_lt_one hlog_eps).mpr hnum_lt
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    linarith
  have hsub_Ioo : Set.Icc u_min v ⊆ Set.Ioo 0 η⁻¹ := fun x hx =>
    ⟨hu_min.trans_le hx.1, hx.2.trans_lt hv_lt_inv⟩
  have hcont : ContinuousOn (optIterCount lam η) (Set.Icc u_min v) :=
    (optIterCount_continuousOn_Ioo hlam hη).mono hsub_Ioo
  have hmem_Icc : (t : ℝ) ∈ Set.Icc (optIterCount lam η v) (optIterCount lam η u_min) :=
    ⟨hv_eval.le, ht⟩
  obtain ⟨u, huIcc, hu_eq⟩ := intermediate_value_Icc' hu_lt_v.le hcont hmem_Icc
  exact ⟨u, ⟨huIcc.1, huIcc.2.trans_lt hv_lt_inv⟩, hu_eq⟩

/-- Parametric Lemma `lem:DecreasingGradientDescent`: for $0 < c \le 1/16$, if
$\eta \le (64 s_1 \log(1 + s_1 / \lambda_{\star}))^{-1}$ and the threshold set for
`fastDecayUMinWith c M η` is nonempty below $s_1$, then the expected loss decreases at every
iteration $t \le t^{\star}(u_{\min, c}(\eta))$. -/
theorem expectedLoss_gdIterate_succ_le_with {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 16)
    (M : LinearRegressionModel n d Ω) {η : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ (64 * M.eigenvalues ⟨0, NeZero.pos d⟩ *
      Real.log (1 + M.eigenvalues ⟨0, NeZero.pos d⟩ / M.optLam))⁻¹)
    (hfeas : ∃ u : ℝ, 2 * M.optLam < u ∧ u ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ ∧
      0 < fastDecayDenom M u ∧ fastDecayA M u η ≤ 1 - Real.exp (-c))
    (t : ℕ) (ht : (t : ℝ) ≤ optIterCount M.optLam η (fastDecayUMinWith c M η)) :
    M.expectedLoss (M.gdIterate η (t + 1)) ≤ M.expectedLoss (M.gdIterate η t) := by
  obtain ⟨u₀, hu₀1, hu₀s₁, hu₀den, hu₀A⟩ := hfeas
  obtain ⟨_, hlams₁⟩ := rank_pos_and_lam_lt_s1_of_denom_pos hu₀den
  have hlam : 0 < M.optLam := M.optLam_pos
  have hηs₁ : η * M.eigenvalues ⟨0, NeZero.pos d⟩ < 1 :=
    eta_s1_lt_inv_of_hη₁ hlam hη0 hlams₁ hη1
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact expectedLoss_gdIterate_succ_le_zero hη0 hηs₁ hlams₁
  · obtain ⟨humin_gt, humin_den, humin_A⟩ :=
      fastDecayUMinWith_mem M η ⟨u₀, hu₀1, hu₀den, hu₀A⟩
    have humin_le_s₁ : fastDecayUMinWith c M η ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ :=
      (fastDecayUMinWith_le_of_mem M hu₀1 hu₀den hu₀A).trans hu₀s₁
    have humin_pos : 0 < fastDecayUMinWith c M η := by linarith
    have humin_inv : fastDecayUMinWith c M η < η⁻¹ := by
      have h1 : η * fastDecayUMinWith c M η ≤ η * M.eigenvalues ⟨0, NeZero.pos d⟩ :=
        mul_le_mul_of_nonneg_left humin_le_s₁ hη0.le
      exact lt_inv_of_mul_lt_one hη0 (h1.trans_lt hηs₁)
    obtain ⟨u, ⟨humin_le_u, hu_inv⟩, hu_eq⟩ :=
      exists_u_optIterCount_eq hlam hη0 humin_pos humin_inv ht_pos ht
    have hden_u : 0 < fastDecayDenom M u :=
      humin_den.trans_le (fastDecayDenom_monotone M humin_le_u)
    have hA_u : fastDecayA M u η ≤ 1 - Real.exp (-c) :=
      (fastDecayA_antitoneOn M hη0.le humin_den hden_u humin_le_u).trans humin_A
    have hdiff : M.expectedLoss (M.gdIterate η (t + 1)) - M.expectedLoss (M.gdIterate η t) =
        M.excessRisk (M.gdIterate η (t + 1)) - M.excessRisk (M.gdIterate η t) := by
      rw [LinearRegressionModel.excessRisk_apply, LinearRegressionModel.excessRisk_apply]
      ring
    rw [← sub_nonpos, hdiff, M.gdIterate_eq_spectralShrinker, M.gdIterate_eq_spectralShrinker,
      excessRisk_gdShrinker, excessRisk_gdShrinker, ← mul_sub, ← Finset.sum_sub_distrib]
    have hψ : 0 < M.ψ := M.hψ
    have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    let a : Fin M.sampleCov.rank → ℝ := fun i => (1 - η * M.posEigenvalues i) ^ t
    let b : Fin M.sampleCov.rank → ℝ := fun i => fastDecayB M.optLam (M.posEigenvalues i)
    have hterm_id : ∀ i : Fin M.sampleCov.rank,
        (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
            (((1 - η * M.posEigenvalues i) ^ (t + 1) -
                M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 -
              ((1 - η * M.posEigenvalues i) ^ t -
                M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2) =
          2 * η * (a i * (1 - a i / b i)) +
            η ^ 2 * (a i ^ 2 * M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam)) := by
      intro i
      have hsi : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
      have hb0 : b i = M.optLam / (M.optLam + M.posEigenvalues i) := fastDecayB_apply _ _
      have ha0 : a i = (1 - η * M.posEigenvalues i) ^ t := rfl
      rw [ha0, hb0, pow_succ]
      field_simp
      ring
    have hterm_le : ∀ i : Fin M.sampleCov.rank,
        2 * η * (a i * (1 - a i / b i)) +
            η ^ 2 * (a i ^ 2 * M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam)) ≤
          2 * η * ((if u < M.posEigenvalues i then b i else 0) +
            (Real.exp (-c) - 1) *
              (if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u / 2 then b i else 0) +
            (η / 2) * (b i * M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2)) := by
      intro i
      have hsi : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
      have hsi_le : M.posEigenvalues i ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ :=
        M.eigenvalues_antitone (Fin.zero_le _)
      have hηsi_lt : η * M.posEigenvalues i < 1 :=
        (mul_le_mul_of_nonneg_left hsi_le hη0.le).trans_lt hηs₁
      have h1m_pos : 0 < 1 - η * M.posEigenvalues i := sub_pos.mpr hηsi_lt
      have h1m_le : 1 - η * M.posEigenvalues i ≤ 1 := sub_le_self 1 (mul_pos hη0 hsi).le
      have hsi_inv : M.posEigenvalues i < η⁻¹ := lt_inv_of_mul_lt_one hη0 hηsi_lt
      have ha_nn : 0 ≤ a i := pow_nonneg h1m_pos.le t
      have ha_le1 : a i ≤ 1 := pow_le_one₀ h1m_pos.le h1m_le
      have hb_pos : 0 < b i := fastDecayB_pos hlam hsi
      have ha_eq : a i = (1 - η * M.posEigenvalues i) ^ optIterCount M.optLam η u := by
        have ha0 : a i = (1 - η * M.posEigenvalues i) ^ (t : ℝ) := by
          dsimp [a]; rw [Real.rpow_natCast]
        rw [ha0, hu_eq]
      have hb_eq : b i =
          (1 - η * M.posEigenvalues i) ^ optIterCount M.optLam η (M.posEigenvalues i) := by
        have hb0 : b i = fastDecayB M.optLam (M.posEigenvalues i) := rfl
        rw [hb0, fastDecayB_apply, rpow_optIterCount_eq hlam hη0 hsi hηsi_lt]
      have hquad_le :
          η ^ 2 * (a i ^ 2 * M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam)) ≤
            2 * η * ((η / 2) *
              (b i * M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2)) := by
        have hid : b i * M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 =
            M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) := by
          have hb0 : b i = fastDecayB M.optLam (M.posEigenvalues i) := rfl
          rw [hb0, fastDecayB_apply]
          field_simp
        rw [hid]
        have ha2 : a i ^ 2 ≤ 1 := by nlinarith
        have hcore : a i ^ 2 * M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ≤
            M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) := by
          have : 0 ≤ M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) := by positivity
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hcore (show 0 ≤ η ^ 2 by positivity)
        linarith
      have hmain_le :
          a i * (1 - a i / b i) ≤
            (if u < M.posEigenvalues i then b i else 0) +
              (Real.exp (-c) - 1) *
                (if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u / 2 then b i
                else 0) := by
        by_cases hgt : u < M.posEigenvalues i
        · have hnot_le : ¬ (M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u / 2) := by
            intro h
            linarith [h.2, hu₀1, humin_le_u]
          rw [ite_eq_left hgt, ite_eq_right hnot_le, mul_zero, add_zero]
          have ht_le : optIterCount M.optLam η (M.posEigenvalues i) ≤
              optIterCount M.optLam η u :=
            optIterCount_antitoneOn hlam hη0 ⟨by linarith, hu_inv⟩ ⟨hsi.le, hsi_inv⟩ hgt.le
          have ha_le_b : a i ≤ b i := by
            rw [ha_eq, hb_eq]
            exact Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le ht_le
          have h1m_le1 : 1 - a i / b i ≤ 1 := by linarith [div_nonneg ha_nn hb_pos.le]
          calc
            a i * (1 - a i / b i) ≤ a i * 1 := mul_le_mul_of_nonneg_left h1m_le1 ha_nn
            _ = a i := mul_one _
            _ ≤ b i := ha_le_b
        · have hle_u : M.posEigenvalues i ≤ u := not_lt.mp hgt
          have ht_ge : optIterCount M.optLam η u ≤
              optIterCount M.optLam η (M.posEigenvalues i) :=
            optIterCount_antitoneOn hlam hη0 ⟨hsi.le, hsi_inv⟩ ⟨by linarith, hu_inv⟩ hle_u
          have hb_le_a : b i ≤ a i := by
            rw [ha_eq, hb_eq]
            exact Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le ht_ge
          rw [ite_eq_right hgt, zero_add]
          by_cases hmid : M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u / 2
          · rw [ite_eq_left hmid]
            have hsub_ge : c ≤
                η * M.posEigenvalues i *
                  (optIterCount M.optLam η (M.posEigenvalues i) - optIterCount M.optLam η u) :=
              have h13 := optIterCount_sub_mul_ge hlam hη0 hlams₁ hmid.1 hsi_le
                (by linarith [hmid.2]) hu_inv hη1
              (hc.trans (by norm_num)).trans h13
            have hpow_le : (1 - η * M.posEigenvalues i) ^
                (optIterCount M.optLam η (M.posEigenvalues i) - optIterCount M.optLam η u) ≤
                Real.exp (-c) := by
              have hbase : 1 - η * M.posEigenvalues i ≤ Real.exp (-(η * M.posEigenvalues i)) := by
                linarith [Real.add_one_le_exp (-(η * M.posEigenvalues i))]
              have hexp_nn : 0 ≤ optIterCount M.optLam η (M.posEigenvalues i) -
                  optIterCount M.optLam η u := sub_nonneg.mpr ht_ge
              calc
                (1 - η * M.posEigenvalues i) ^
                    (optIterCount M.optLam η (M.posEigenvalues i) - optIterCount M.optLam η u)
                  ≤ (Real.exp (-(η * M.posEigenvalues i))) ^
                      (optIterCount M.optLam η (M.posEigenvalues i) - optIterCount M.optLam η u) :=
                    Real.rpow_le_rpow h1m_pos.le hbase hexp_nn
                _ = Real.exp (-(η * M.posEigenvalues i *
                      (optIterCount M.optLam η (M.posEigenvalues i) -
                        optIterCount M.optLam η u))) := by
                    rw [← Real.exp_mul]
                    ring_nf
                _ ≤ Real.exp (-c) := Real.exp_le_exp.mpr (by linarith)
            have hdiff_b : b i - a i ≤ b i * (Real.exp (-c) - 1) := by
              have hba_eq : b i - a i = a i * ((1 - η * M.posEigenvalues i) ^
                  (optIterCount M.optLam η (M.posEigenvalues i) - optIterCount M.optLam η u) -
                  1) := by
                rw [ha_eq, hb_eq, mul_sub, mul_one, ← Real.rpow_add h1m_pos, add_sub_cancel]
              have hexp_le0 : Real.exp (-c) - 1 ≤ 0 := by
                linarith [Real.exp_le_one_iff.mpr (by linarith : -c ≤ 0)]
              have h1 : b i - a i ≤ a i * (Real.exp (-c) - 1) := by
                rw [hba_eq]
                exact mul_le_mul_of_nonneg_left (by linarith) ha_nn
              have h2 : a i * (Real.exp (-c) - 1) ≤ b i * (Real.exp (-c) - 1) :=
                mul_le_mul_of_nonpos_right hb_le_a hexp_le0
              exact h1.trans h2
            have hdiv_le : 1 - a i / b i ≤ Real.exp (-c) - 1 := by
              have h1 : 1 - a i / b i = (b i - a i) / b i := by
                field_simp
              rw [h1, div_le_iff₀ hb_pos]
              linarith
            have hexp_le0 : Real.exp (-c) - 1 ≤ 0 := by
              linarith [Real.exp_le_one_iff.mpr (by linarith : -c ≤ 0)]
            calc
              a i * (1 - a i / b i) ≤ a i * (Real.exp (-c) - 1) :=
                mul_le_mul_of_nonneg_left hdiv_le ha_nn
              _ ≤ b i * (Real.exp (-c) - 1) := mul_le_mul_of_nonpos_right hb_le_a hexp_le0
              _ = (Real.exp (-c) - 1) * b i := mul_comm _ _
          · rw [ite_eq_right hmid, mul_zero]
            have h1 : 1 ≤ a i / b i := (one_le_div hb_pos).mpr hb_le_a
            exact mul_nonpos_of_nonneg_of_nonpos ha_nn (by linarith)
      have hmain := mul_le_mul_of_nonneg_left hmain_le (show 0 ≤ 2 * η by positivity)
      linarith
    have hsum_step := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm_le i
    have hsum_id :
        ∑ i : Fin M.sampleCov.rank,
            ((M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
                ((1 - η * M.posEigenvalues i) ^ (t + 1) -
                  M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 -
              (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
                ((1 - η * M.posEigenvalues i) ^ t -
                  M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2) =
          ∑ i : Fin M.sampleCov.rank,
            (2 * η * (a i * (1 - a i / b i)) +
              η ^ 2 * (a i ^ 2 * M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam))) :=
      Finset.sum_congr rfl fun i _ => by rw [← mul_sub, hterm_id i]
    have hsum_rhs :
        ∑ i : Fin M.sampleCov.rank,
            2 * η * ((if u < M.posEigenvalues i then b i else 0) +
              (Real.exp (-c) - 1) *
                (if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u / 2 then b i else 0) +
              (η / 2) * (b i * M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2)) =
          2 * η * (fastDecayDenom M u * (fastDecayA M u η - (1 - Real.exp (-c)))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      have hne : fastDecayDenom M u ≠ 0 := hden_u.ne'
      have hA_mul : fastDecayDenom M u * fastDecayA M u η =
          (∑ i : Fin M.sampleCov.rank,
            if u < M.posEigenvalues i then b i else 0) +
          (η / 2) * ∑ i : Fin M.sampleCov.rank,
            b i * M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 := by
        rw [fastDecayA_apply]
        dsimp [b]
        exact mul_div_cancel₀ _ hne
      have hden_eq : fastDecayDenom M u = ∑ i : Fin M.sampleCov.rank,
          if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u / 2 then b i else 0 := by
        rw [fastDecayDenom_apply]
      rw [mul_sub, hA_mul, ← hden_eq]
      ring
    have hle0 : 2 * η * (fastDecayDenom M u * (fastDecayA M u η - (1 - Real.exp (-c)))) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      exact mul_nonpos_of_nonneg_of_nonpos hden_u.le (sub_nonpos.mpr hA_u)
    exact (hsum_id.trans_le hsum_step).trans (hsum_rhs.trans_le hle0)

/-- Canonical Lemma `lem:DecreasingGradientDescent`: if
$\eta \le (64 s_1 \log(1 + s_1 / \lambda_{\star}))^{-1}$ and the threshold set for
`fastDecayUMin M η` is nonempty below $s_1$, then the expected loss decreases at every
iteration $t \le t^{\star}(u_{\min}(\eta))$. -/
theorem expectedLoss_gdIterate_succ_le (M : LinearRegressionModel n d Ω) {η : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ (64 * M.eigenvalues ⟨0, NeZero.pos d⟩ *
      Real.log (1 + M.eigenvalues ⟨0, NeZero.pos d⟩ / M.optLam))⁻¹)
    (hfeas : ∃ u : ℝ, 2 * M.optLam < u ∧ u ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ ∧
      0 < fastDecayDenom M u ∧ fastDecayA M u η ≤ 1 - Real.exp (-(1 / 64 : ℝ)))
    (t : ℕ) (ht : (t : ℝ) ≤ optIterCount M.optLam η (fastDecayUMin M η)) :
    M.expectedLoss (M.gdIterate η (t + 1)) ≤ M.expectedLoss (M.gdIterate η t) :=
  expectedLoss_gdIterate_succ_le_with (by norm_num) (by norm_num) M hη0 hη1 hfeas t
    (by rwa [← fastDecayUMin_apply])

private lemma gd_fast_decay_lower_step {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 16)
    (M : LinearRegressionModel n d Ω) {η : ℝ} {t : ℕ}
    (hη0 : 0 < η)
    (hη1 : η ≤ (64 * M.eigenvalues ⟨0, NeZero.pos d⟩ *
      Real.log (1 + M.eigenvalues ⟨0, NeZero.pos d⟩ / M.optLam))⁻¹)
    (ht : (η * M.optLam)⁻¹ ≤ (t : ℝ))
    (hfeas : ∃ u : ℝ, 2 * M.optLam < u ∧ u ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ ∧
      0 < fastDecayDenom M u ∧ fastDecayA M u η ≤ 1 - Real.exp (-c))
    (_humin : fastDecayUMinWith c M η < M.eigenvalues ⟨0, NeZero.pos d⟩ / 2) :
    ∃ m : ℕ, optIterCount M.optLam η (fastDecayUMinWith c M η) ≤ (m : ℝ) ∧
      M.excessRisk (M.gdIterate η m) ≤ M.classExcessRisk (gdGrid η t) := by
  have hlam : 0 < M.optLam := M.optLam_pos
  have ht_pos : 1 ≤ t := by
    have : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (inv_pos.mpr (mul_pos hη0 hlam)) ht
    exact Nat.cast_pos.mp this
  obtain ⟨Φ, hΦ, hmin_eq⟩ := M.exists_mem_classExcessRisk_eq (gdGrid η t) (gdGrid_nonempty η ht_pos)
  change Φ ∈ @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
    (fun j : ℕ => gdShrinker η (j + 1)) (Finset.range t) at hΦ
  rw [@Finset.mem_image ℕ (ℝ → ℝ) (Classical.decEq _)] at hΦ
  obtain ⟨j₀, _, rfl⟩ := hΦ
  let k₀ : ℕ := Nat.ceil (optIterCount M.optLam η (fastDecayUMinWith c M η))
  have hk₀_le : optIterCount M.optLam η (fastDecayUMinWith c M η) ≤ (k₀ : ℝ) := Nat.le_ceil _
  rcases le_or_gt k₀ (j₀ + 1) with hk_le | hk_gt
  · refine ⟨j₀ + 1, ?_, ?_⟩
    · exact hk₀_le.trans (by exact_mod_cast hk_le)
    · rw [← hmin_eq, M.gdIterate_eq_spectralShrinker]
  · have hmono : ∀ a b : ℕ, a ≤ b → b ≤ k₀ →
        M.expectedLoss (M.gdIterate η b) ≤ M.expectedLoss (M.gdIterate η a) := by
      intro a b hab hbk
      induction b with
      | zero =>
          have ha0 : a = 0 := by omega
          subst ha0
          exact le_rfl
      | succ b ih =>
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
            have hbk' : b ≤ k₀ := Nat.le_of_succ_le hbk
            have hb_lt_ceil : (b : ℝ) < optIterCount M.optLam η (fastDecayUMinWith c M η) := by
              by_contra hge
              push Not at hge
              have hceil : k₀ ≤ b := Nat.ceil_le.mpr hge
              omega
            have hstep := expectedLoss_gdIterate_succ_le_with hc0 hc M hη0 hη1 hfeas b hb_lt_ceil.le
            exact hstep.trans (ih hab' hbk')
    refine ⟨k₀, hk₀_le, ?_⟩
    rw [← hmin_eq, ← M.gdIterate_eq_spectralShrinker, LinearRegressionModel.excessRisk_apply,
      LinearRegressionModel.excessRisk_apply]
    exact sub_le_sub_right (hmono (j₀ + 1) k₀ hk_gt.le le_rfl) _

/-- Parametric Theorem `thm:GDLower2`: for $0 < c \le 1/16$, if
$\eta \le (64 s_1 \log(1 + s_1 / \lambda_{\star}))^{-1}$, $t \ge (\eta \lambda_{\star})^{-1}$,
and $u_{\min, c}(\eta) < s_1 / 2$ (with nonempty feasible set below $s_1$), then
$$\frac{1}{4} (1 - \exp(-2 c))^2 \psi \lambda_{\star}
  \int_{(2 u_{\min, c}(\eta), s_1]} G^{\mathrm{GD}}(s)\, d\widehat{H}(s)
  \le \mathcal{E}(\mathcal{C}^{\mathrm{GD}}(\eta, t)).$$ -/
theorem gd_fast_decay_lower_with {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 16)
    (M : LinearRegressionModel n d Ω) {η : ℝ} {t : ℕ}
    (hη0 : 0 < η)
    (hη1 : η ≤ (64 * M.eigenvalues ⟨0, NeZero.pos d⟩ *
      Real.log (1 + M.eigenvalues ⟨0, NeZero.pos d⟩ / M.optLam))⁻¹)
    (ht : (η * M.optLam)⁻¹ ≤ (t : ℝ))
    (hfeas : ∃ u : ℝ, 2 * M.optLam < u ∧ u ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ ∧
      0 < fastDecayDenom M u ∧ fastDecayA M u η ≤ 1 - Real.exp (-c))
    (humin : fastDecayUMinWith c M η < M.eigenvalues ⟨0, NeZero.pos d⟩ / 2) :
    (1 / 4 : ℝ) * (1 - Real.exp (-2 * c)) ^ 2 * M.ψ * M.optLam *
        ∫ s in Set.Ioc (2 * fastDecayUMinWith c M η) (M.eigenvalues ⟨0, NeZero.pos d⟩),
          gdErrorFun M.optLam η s ∂(M.spectralMeasure : Measure ℝ) ≤
      M.classExcessRisk (gdGrid η t) := by
  rcases hfeas with ⟨u₀, hu₀1, hu₀s₁, hu₀den, hu₀A⟩
  obtain ⟨_, hlams₁⟩ := rank_pos_and_lam_lt_s1_of_denom_pos hu₀den
  obtain ⟨humin_gt, _, _⟩ := fastDecayUMinWith_mem M η ⟨u₀, hu₀1, hu₀den, hu₀A⟩
  have hlam : 0 < M.optLam := M.optLam_pos
  have hηs₁ : η * M.eigenvalues ⟨0, NeZero.pos d⟩ < 1 :=
    eta_s1_lt_inv_of_hη₁ hlam hη0 hlams₁ hη1
  obtain ⟨m, hm_ge, hm_risk⟩ := gd_fast_decay_lower_step hc0 hc M hη0 hη1 ht
    ⟨u₀, hu₀1, hu₀s₁, hu₀den, hu₀A⟩ humin
  refine le_trans ?_ hm_risk
  let umin := fastDecayUMinWith c M η
  let s₁ := M.eigenvalues ⟨0, NeZero.pos d⟩
  let A : Set ℝ := Set.Ioc (2 * umin) s₁
  have humin_pos : 0 < umin := by linarith
  have humin_lt_s₁ : umin < s₁ := by linarith [M.eigenvalues_nonneg ⟨0, NeZero.pos d⟩]
  have hzeroA : A.indicator (gdErrorFun M.optLam η) 0 = 0 :=
    Set.indicator_of_notMem (Set.notMem_Ioc_of_le (by linarith)) _
  have hind : ∫ s in A, gdErrorFun M.optLam η s ∂(M.spectralMeasure : Measure ℝ) =
      (d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
        A.indicator (gdErrorFun M.optLam η) (M.posEigenvalues i) := by
    rw [← integral_indicator measurableSet_Ioc]
    exact M.integral_spectralMeasure_of_zero_eq_zero hzeroA
  rw [hind, M.gdIterate_eq_spectralShrinker, excessRisk_gdShrinker]
  have hψ : 0 < M.ψ := M.hψ
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsum_le :
      ∑ i : Fin M.sampleCov.rank,
          (1 / 4 : ℝ) * (1 - Real.exp (-2 * c)) ^ 2 *
            A.indicator (gdErrorFun M.optLam η) (M.posEigenvalues i) ≤
        ∑ i : Fin M.sampleCov.rank,
          (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
            ((1 - η * M.posEigenvalues i) ^ m -
              M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hsi : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
    have hsi_le : M.posEigenvalues i ≤ s₁ := M.eigenvalues_antitone (Fin.zero_le _)
    by_cases hmem : M.posEigenvalues i ∈ A
    · rw [Set.indicator_of_mem hmem]
      have h2umin_lt : 2 * umin < M.posEigenvalues i := hmem.1
      have humin_lt_si : umin < M.posEigenvalues i := by linarith
      have hlam_lt_si : M.optLam < M.posEigenvalues i := by linarith
      rw [gdErrorFun_of_gt hlam_lt_si]
      have hηsi_lt : η * M.posEigenvalues i < 1 :=
        (mul_le_mul_of_nonneg_left hsi_le hη0.le).trans_lt hηs₁
      have h1m_pos : 0 < 1 - η * M.posEigenvalues i := sub_pos.mpr hηsi_lt
      have h1m_le : 1 - η * M.posEigenvalues i ≤ 1 := sub_le_self 1 (mul_pos hη0 hsi).le
      have hsi_inv : M.posEigenvalues i < η⁻¹ := lt_inv_of_mul_lt_one hη0 hηsi_lt
      have humin_inv : umin < η⁻¹ := humin_lt_si.trans hsi_inv
      have ht_umin : optIterCount M.optLam η umin ≤ (m : ℝ) := hm_ge
      have ht_si_le : optIterCount M.optLam η (M.posEigenvalues i) ≤
          optIterCount M.optLam η umin :=
        optIterCount_antitoneOn hlam hη0 ⟨humin_pos.le, humin_inv⟩ ⟨hsi.le, hsi_inv⟩
          humin_lt_si.le
      have hpow_le : (1 - η * M.posEigenvalues i) ^ m ≤
          (1 - η * M.posEigenvalues i) ^ optIterCount M.optLam η umin := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le ht_umin
      have h13 := optIterCount_sub_mul_ge hlam hη0 hlams₁ (by linarith : M.optLam < umin)
        humin_lt_s₁.le h2umin_lt.le hsi_inv hη1
      have hc_umin : c ≤ η * umin *
          (optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i)) :=
        (hc.trans (by norm_num)).trans h13
      have hdiff_nn : 0 ≤
          optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i) :=
        sub_nonneg.mpr ht_si_le
      have hc2_si : 2 * c ≤ η * M.posEigenvalues i *
          (optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i)) := by
        calc
          2 * c ≤ 2 * (η * umin *
              (optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i))) := by
            linarith
          _ = (η * (2 * umin)) *
              (optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i)) := by
            ring
          _ ≤ (η * M.posEigenvalues i) *
              (optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2umin_lt.le hη0.le) hdiff_nn
          _ = η * M.posEigenvalues i *
              (optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i)) := by
            ring
      have hrpow_ub : (1 - η * M.posEigenvalues i) ^
          (optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i)) ≤
          Real.exp (-2 * c) := by
        have hbase : 1 - η * M.posEigenvalues i ≤ Real.exp (-(η * M.posEigenvalues i)) := by
          linarith [Real.add_one_le_exp (-(η * M.posEigenvalues i))]
        calc
          (1 - η * M.posEigenvalues i) ^
              (optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i))
            ≤ (Real.exp (-(η * M.posEigenvalues i))) ^
                (optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i)) :=
              Real.rpow_le_rpow h1m_pos.le hbase hdiff_nn
          _ = Real.exp (-(η * M.posEigenvalues i *
                (optIterCount M.optLam η umin -
                  optIterCount M.optLam η (M.posEigenvalues i)))) := by
              rw [← Real.exp_mul]
              ring_nf
          _ ≤ Real.exp (-2 * c) := Real.exp_le_exp.mpr (by linarith)
      have hlam_eq := (rpow_optIterCount_eq hlam hη0 hsi hηsi_lt).symm
      have hgap_lb :
          (1 / 2 : ℝ) * (M.optLam / M.posEigenvalues i) * (1 - Real.exp (-2 * c)) ≤
            M.optLam / (M.optLam + M.posEigenvalues i) - (1 - η * M.posEigenvalues i) ^ m := by
        have h1 : M.optLam / (M.optLam + M.posEigenvalues i) -
              (1 - η * M.posEigenvalues i) ^ optIterCount M.optLam η umin =
            (M.optLam / (M.optLam + M.posEigenvalues i)) *
              (1 - (1 - η * M.posEigenvalues i) ^
                (optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i))) := by
          rw [hlam_eq]
          conv_lhs =>
            arg 2
            rw [show optIterCount M.optLam η umin =
              optIterCount M.optLam η (M.posEigenvalues i) +
                (optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i)) by
              ring]
            rw [Real.rpow_add h1m_pos]
          ring
        have h2 : (1 / 2 : ℝ) * (M.optLam / M.posEigenvalues i) ≤
            M.optLam / (M.optLam + M.posEigenvalues i) := by
          rw [show (1 / 2 : ℝ) * (M.optLam / M.posEigenvalues i) =
            M.optLam / (2 * M.posEigenvalues i) by ring]
          exact div_le_div_of_nonneg_left hlam.le (by positivity) (by linarith)
        have h3 : 1 - Real.exp (-2 * c) ≤ 1 - (1 - η * M.posEigenvalues i) ^
            (optIterCount M.optLam η umin - optIterCount M.optLam η (M.posEigenvalues i)) := by
          linarith
        have hexp_nn : 0 ≤ 1 - Real.exp (-2 * c) := by
          linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * c ≤ 0)]
        have hmul := mul_le_mul h2 h3 hexp_nn (by positivity)
        linarith
      have hsq_lb :
          (1 / 4 : ℝ) * (M.optLam ^ 2 / M.posEigenvalues i ^ 2) * (1 - Real.exp (-2 * c)) ^ 2 ≤
            ((1 - η * M.posEigenvalues i) ^ m -
              M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := by
        have hlhs : ((1 / 2 : ℝ) * (M.optLam / M.posEigenvalues i) *
            (1 - Real.exp (-2 * c))) ^ 2 =
            (1 / 4 : ℝ) * (M.optLam ^ 2 / M.posEigenvalues i ^ 2) *
              (1 - Real.exp (-2 * c)) ^ 2 := by ring
        have heq : ((1 - η * M.posEigenvalues i) ^ m -
              M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 =
            (M.optLam / (M.optLam + M.posEigenvalues i) -
              (1 - η * M.posEigenvalues i) ^ m) ^ 2 := by ring
        have hexp_nn : 0 ≤ 1 - Real.exp (-2 * c) := by
          linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * c ≤ 0)]
        rw [heq, ← hlhs]
        exact pow_le_pow_left₀ (by positivity) hgap_lb 2
      calc
        (1 / 4 : ℝ) * (1 - Real.exp (-2 * c)) ^ 2 * (M.optLam / M.posEigenvalues i ^ 2)
          = M.optLam⁻¹ * ((1 / 4 : ℝ) * (M.optLam ^ 2 / M.posEigenvalues i ^ 2) *
              (1 - Real.exp (-2 * c)) ^ 2) := by
            field_simp
        _ ≤ (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
              ((1 - η * M.posEigenvalues i) ^ m - M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 :=
            mul_le_mul (le_add_of_nonneg_right (inv_nonneg.mpr hsi.le)) hsq_lb
              (by positivity) (by positivity)
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      positivity
  calc
    (1 / 4 : ℝ) * (1 - Real.exp (-2 * c)) ^ 2 * M.ψ * M.optLam *
        ((d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
          A.indicator (gdErrorFun M.optLam η) (M.posEigenvalues i))
      = (M.ψ * M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
          (1 / 4 : ℝ) * (1 - Real.exp (-2 * c)) ^ 2 *
            A.indicator (gdErrorFun M.optLam η) (M.posEigenvalues i) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ (M.ψ * M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
          (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
            ((1 - η * M.posEigenvalues i) ^ m -
              M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- Canonical Theorem `thm:GDLower2`: if
$\eta \le (64 s_1 \log(1 + s_1 / \lambda_{\star}))^{-1}$, $t \ge (\eta \lambda_{\star})^{-1}$,
and $u_{\min}(\eta) < s_1 / 2$ (with nonempty feasible set below $s_1$), then
$$\frac{1}{4} (1 - \exp(-1/32))^2 \psi \lambda_{\star}
  \int_{(2 u_{\min}(\eta), s_1]} G^{\mathrm{GD}}(s)\, d\widehat{H}(s)
  \le \mathcal{E}(\mathcal{C}^{\mathrm{GD}}(\eta, t)).$$ -/
theorem gd_fast_decay_lower (M : LinearRegressionModel n d Ω) {η : ℝ} {t : ℕ}
    (hη0 : 0 < η)
    (hη1 : η ≤ (64 * M.eigenvalues ⟨0, NeZero.pos d⟩ *
      Real.log (1 + M.eigenvalues ⟨0, NeZero.pos d⟩ / M.optLam))⁻¹)
    (ht : (η * M.optLam)⁻¹ ≤ (t : ℝ))
    (hfeas : ∃ u : ℝ, 2 * M.optLam < u ∧ u ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ ∧
      0 < fastDecayDenom M u ∧ fastDecayA M u η ≤ 1 - Real.exp (-(1 / 64 : ℝ)))
    (humin : fastDecayUMin M η < M.eigenvalues ⟨0, NeZero.pos d⟩ / 2) :
    (1 / 4 : ℝ) * (1 - Real.exp (-(1 / 32 : ℝ))) ^ 2 * M.ψ * M.optLam *
        ∫ s in Set.Ioc (2 * fastDecayUMin M η) (M.eigenvalues ⟨0, NeZero.pos d⟩),
          gdErrorFun M.optLam η s ∂(M.spectralMeasure : Measure ℝ) ≤
      M.classExcessRisk (gdGrid η t) := by
  have h := gd_fast_decay_lower_with (c := 1 / 64) (by norm_num) (by norm_num)
    M hη0 hη1 ht hfeas (by rwa [← fastDecayUMin_apply])
  rw [← fastDecayUMin_apply] at h
  rwa [show (-2 * (1 / 64 : ℝ)) = -(1 / 32 : ℝ) by norm_num] at h

end DecreasingAndLower

end Papers.arxiv_2108_11872
