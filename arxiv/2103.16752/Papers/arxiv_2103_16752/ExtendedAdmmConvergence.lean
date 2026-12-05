module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Bai, Yuxue Ma, Hao Sun, Miao
   Zhang, "Iteration complexity analysis of a partial LQP-based alternating direction method of
   multipliers", arXiv:2103.16752, https://arxiv.org/abs/2103.16752. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16752.ExtendedAdmmErgodic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Positivity

/-!
# Global Convergence and Nonergodic Rate Analysis for `eADMM-LQP` (`arXiv:2103.16752` §4)

Establishes global iterate convergence and `O(1/k)` nonergodic primal step-size convergence rates
for the linearized proximal extension `eADMM-LQP`.

## Main declarations

- `eadmm_global_convergence`: global iterate convergence to a solution `\mathbf{w}^\infty \in
  \mathcal{W}^*`.
- `eadmm_nonergodic_convergence_rate`: `O(1/k)` nonergodic primal step-size bound.

## Source correspondence

- `main.tex` Section 4 (lines 1400–1402) and Section 3.3.
-/

namespace Papers.arxiv_2103_16752

open scoped InnerProductSpace Matrix
open Filter Topology

public section

private lemma continuous_extOpN {p n d : ℕ} {m : Fin p → ℕ}
    (r : Fin p → ℝ) (μ Lg : ℝ) :
    Continuous (extOpN (n := n) (d := d) (m := m) r μ Lg) :=
  (extOpN (n := n) (d := d) (m := m) r μ Lg).continuous_of_finiteDimensional

private lemma continuous_extOpQ {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α : ℝ) :
    Continuous (extOpQ A B D r μ β α) :=
  (extOpQ A B D r μ β α).continuous_of_finiteDimensional

private noncomputable def eadmmLyapFn {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (D Dplus : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ ξ₃ ξ₄ : ℝ)
    (w : ℕ → VarW p n d m) (ws : VarW p n d m) (k : ℕ) : ℝ :=
  innerW (w k - ws) (extOpH A B D r μ β α τ (w k - ws)) +
    ξ₃ * ‖resE A B b w k‖ ^ 2 +
    ξ₄ * inner ℝ (resEySucc w (k - 1))
      (Matrix.toEuclideanLin Dplus (resEySucc w (k - 1)))

private noncomputable def eadmmStepDec {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (ξ₁ ξ₂ : ℝ) (w : ℕ → VarW p n d m) (k : ℕ) : ℝ :=
  ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc w k i)‖ ^ 2) +
    ξ₂ * ‖resE A B b w (k + 1)‖ ^ 2

private lemma eadmmLyapFn_nonneg {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {D Dplus : Matrix (Fin d) (Fin d) ℝ}
    {r : Fin p → ℝ} {μ β α τ ξ₃ ξ₄ cH : ℝ}
    (hcH_pos : 0 < cH)
    (hcH : ∀ v : VarW p n d m, cH * normSqW v ≤ innerW v (extOpH A B D r μ β α τ v))
    (hξ₃ : 0 ≤ ξ₃) (hξ₄ : 0 < ξ₄)
    (hDplus_psd : ∀ u : EuclideanSpace ℝ (Fin d), 0 ≤ inner ℝ u (Matrix.toEuclideanLin Dplus u))
    (w : ℕ → VarW p n d m) (ws : VarW p n d m) (k : ℕ) :
    0 ≤ eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w ws k := by
  dsimp only [eadmmLyapFn]
  have h1 : 0 ≤ innerW (w k - ws) (extOpH A B D r μ β α τ (w k - ws)) :=
    le_trans (mul_nonneg (le_of_lt hcH_pos) (normSqW_nonneg _)) (hcH _)
  have h2 := hDplus_psd (resEySucc w (k - 1))
  positivity

private lemma eadmmStepDec_nonneg {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {ξ₁ ξ₂ : ℝ}
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (w : ℕ → VarW p n d m) (k : ℕ) :
    0 ≤ eadmmStepDec A B b ξ₁ ξ₂ w k := by
  dsimp only [eadmmStepDec]
  have : 0 ≤ ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc w k i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

private lemma eadmmLyapFn_step_le {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {gh : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Matrix (Fin d) (Fin d) ℝ}
    {r : Fin p → ℝ} {μ β α τ Lg ξ₁ ξ₂ ξ₃ ξ₄ : ℝ}
    {w : ℕ → VarW p n d m}
    (hlyap : ∀ k : ℕ, 1 ≤ k → ∀ ws : VarW p n d m,
      IsVISol A B b f gh Set.univ ws →
      innerW (w (k + 1) - ws) (extOpH A B D r μ β α τ (w (k + 1) - ws)) +
        ξ₃ * ‖resE A B b w (k + 1)‖ ^ 2 +
        ξ₄ * inner ℝ (resEySucc w k)
          (Matrix.toEuclideanLin (D + Lg • (1 : Matrix (Fin d) (Fin d) ℝ)) (resEySucc w k)) ≤
      innerW (w k - ws) (extOpH A B D r μ β α τ (w k - ws)) +
        ξ₃ * ‖resE A B b w k‖ ^ 2 +
        ξ₄ * inner ℝ (resEySucc w (k - 1))
          (Matrix.toEuclideanLin (D + Lg • (1 : Matrix (Fin d) (Fin d) ℝ))
            (resEySucc w (k - 1))) -
        ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc w k i)‖ ^ 2) -
        ξ₂ * ‖resE A B b w (k + 1)‖ ^ 2)
    {ws : VarW p n d m} (hws : IsVISol A B b f gh Set.univ ws) {k : ℕ} (hk : 1 ≤ k) :
    eadmmLyapFn A B b D (D + Lg • 1) r μ β α τ ξ₃ ξ₄ w ws (k + 1) +
      eadmmStepDec A B b ξ₁ ξ₂ w k ≤
    eadmmLyapFn A B b D (D + Lg • 1) r μ β α τ ξ₃ ξ₄ w ws k := by
  have h0 := hlyap k hk ws hws
  dsimp only [eadmmLyapFn, eadmmStepDec]
  simp only [Nat.add_sub_cancel]
  linarith

private lemma eadmmLyapFn_antitone {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {D Dplus : Matrix (Fin d) (Fin d) ℝ}
    {r : Fin p → ℝ} {μ β α τ ξ₁ ξ₂ ξ₃ ξ₄ : ℝ}
    {w : ℕ → VarW p n d m} {ws : VarW p n d m}
    (hstep_nn : ∀ k, 0 ≤ eadmmStepDec A B b ξ₁ ξ₂ w k)
    (hstep_le : ∀ k, 1 ≤ k →
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w ws (k + 1) +
        eadmmStepDec A B b ξ₁ ξ₂ w k ≤
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w ws k)
    {k₀ l : ℕ} (hk₀ : 1 ≤ k₀) (hl : k₀ ≤ l) :
    eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w ws l ≤
    eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w ws k₀ := by
  induction l, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ m0 hm ih =>
    have hstep := hstep_le m0 (le_trans hk₀ hm)
    linarith [hstep_nn m0]

private lemma eadmm_part1_tendsto_zero {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {D Dplus : Matrix (Fin d) (Fin d) ℝ}
    {r : Fin p → ℝ} {μ β α τ ξ₁ ξ₂ ξ₃ ξ₄ : ℝ}
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (w : ℕ → VarW p n d m) (wStar0 : VarW p n d m)
    (hlyap_nn : ∀ k, 0 ≤ eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 k)
    (hstep_nn : ∀ k, 0 ≤ eadmmStepDec A B b ξ₁ ξ₂ w k)
    (hstep_le : ∀ k, 1 ≤ k →
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 (k + 1) +
        eadmmStepDec A B b ξ₁ ξ₂ w k ≤
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 k) :
    Tendsto (fun k : ℕ ↦
        ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((w k).1 i - (w (k + 1)).1 i)‖ ^ 2)
      atTop (nhds 0) ∧
    Tendsto (fun k : ℕ ↦
        ‖blockMul A (w (k + 1)).1 + Matrix.toEuclideanLin B (w (k + 1)).2.1 - b‖ ^ 2)
      atTop (nhds 0) := by
  have h_sum_le : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, eadmmStepDec A B b ξ₁ ξ₂ w (k + 1) ≤
        eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 1 := by
    intro K
    have hind : ∀ M : ℕ,
        (∑ k ∈ Finset.range M, eadmmStepDec A B b ξ₁ ξ₂ w (k + 1)) +
          eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 (M + 1) ≤
        eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 1 := by
      intro M
      induction M with
      | zero => simp
      | succ M ihM =>
        rw [Finset.sum_range_succ]
        have hm := hstep_le (M + 1) (by omega)
        linarith
    have hrec := hind K
    linarith [hlyap_nn (K + 1)]
  have h_summable : Summable (fun k : ℕ ↦ eadmmStepDec A B b ξ₁ ξ₂ w (k + 1)) :=
    summable_of_sum_range_le (fun k ↦ hstep_nn (k + 1)) h_sum_le
  have h_stepDec_lim : Tendsto (eadmmStepDec A B b ξ₁ ξ₂ w) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp h_summable.tendsto_atTop_zero
  have h_part1_A : Tendsto (fun k : ℕ ↦
      ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((w k).1 i - (w (k + 1)).1 i)‖ ^ 2)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using h_stepDec_lim.div_const ξ₁)
      (fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun k ↦ ?_
    dsimp only
    have hrew :
        (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((w k).1 i - (w (k + 1)).1 i)‖ ^ 2) =
        ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc w k i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : (w k).1 i - (w (k + 1)).1 i = -resExSucc w k i := by
        simp [resExSucc_apply]
      rw [this, map_neg, norm_neg]
    rw [hrew, le_div_iff₀ hξ₁]
    have hnonneg2 : 0 ≤ ξ₂ * ‖resE A B b w (k + 1)‖ ^ 2 := by positivity
    dsimp only [eadmmStepDec]
    linarith
  have h_part1_E : Tendsto (fun k : ℕ ↦
      ‖blockMul A (w (k + 1)).1 + Matrix.toEuclideanLin B (w (k + 1)).2.1 - b‖ ^ 2)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using h_stepDec_lim.div_const ξ₂)
      (fun k ↦ sq_nonneg _) fun k ↦ ?_
    dsimp only
    rw [le_div_iff₀ hξ₂]
    have hnonneg1 : 0 ≤ ξ₁ * (∑ i : Fin p,
        ‖Matrix.toEuclideanLin (A i) (resExSucc w k i)‖ ^ 2) := by
      have : 0 ≤ ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc w k i)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    rw [← resE_def]
    dsimp only [eadmmStepDec]
    linarith
  exact ⟨h_part1_A, h_part1_E⟩

private lemma eadmm_diff_tendsto_zero {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    (hA_inj : ∀ i : Fin p, Function.Injective (Matrix.toEuclideanLin (A i)))
    (hB_inj : Function.Injective (Matrix.toEuclideanLin B))
    {b : EuclideanSpace ℝ (Fin n)} {β : ℝ} (hβ : 0 < β)
    (w : ℕ → VarW p n d m)
    (h_part1_A : Tendsto (fun k : ℕ ↦
        ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((w k).1 i - (w (k + 1)).1 i)‖ ^ 2)
      atTop (nhds 0))
    (h_part1_E : Tendsto (fun k : ℕ ↦
        ‖blockMul A (w (k + 1)).1 + Matrix.toEuclideanLin B (w (k + 1)).2.1 - b‖ ^ 2)
      atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ w k - wTilde A B b β w k) atTop (nhds 0) := by
  choose cA hcA_pos hcA using fun i ↦ injective_rect_coercive (A i) (hA_inj i)
  obtain ⟨cB, hcB_pos, hcB⟩ := injective_rect_coercive B hB_inj
  have hx_diff_zero : Tendsto (fun k : ℕ ↦ (w k).1 -
      (wTilde A B b β w k).1) atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro i
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_sq_zero : Tendsto (fun k : ℕ ↦ ‖(w k).1 i - (wTilde A B b β w k).1 i‖ ^ 2)
        atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_div] using h_part1_A.div_const (cA i))
        (fun k ↦ sq_nonneg _) fun k ↦ ?_
      dsimp only
      rw [le_div_iff₀ (hcA_pos i)]
      have h1 := hcA i ((w k).1 i - (w (k + 1)).1 i)
      have h2 : ‖Matrix.toEuclideanLin (A i) ((w k).1 i - (w (k + 1)).1 i)‖ ^ 2 ≤
          ∑ j : Fin p, ‖Matrix.toEuclideanLin (A j) ((w k).1 j - (w (k + 1)).1 j)‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun j ↦
            ‖Matrix.toEuclideanLin (A j) ((w k).1 j - (w (k + 1)).1 j)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have h3 : (w k).1 i - (wTilde A B b β w k).1 i =
          (w k).1 i - (w (k + 1)).1 i := rfl
      rw [h3]
      linarith
    simpa using Filter.Tendsto.sqrt h_sq_zero
  have hE_norm_zero : Tendsto (fun k : ℕ ↦ ‖resE A B b w k‖) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa [resE_def] using Filter.Tendsto.sqrt h_part1_E)
  have hE_zero : Tendsto (fun k : ℕ ↦ resE A B b w k) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hE_norm_zero
  have hlam_zero : Tendsto (fun k : ℕ ↦ (w k).2.2 -
      (wTilde A B b β w k).2.2) atTop (nhds 0) := by
    have heq : (fun k : ℕ ↦ (w k).2.2 - (wTilde A B b β w k).2.2) =
        fun k ↦ β • (resE A B b w k -
          blockMul A ((w k).1 - (wTilde A B b β w k).1)) := by
      ext1 k
      simp only [wTilde_snd_snd, wTilde_fst, resE_def, blockMul_sub]
      module
    rw [heq]
    have hAx : Tendsto (fun k : ℕ ↦ blockMul A ((w k).1 - (wTilde A B b β w k).1))
        atTop (nhds 0) := by
      let blkLin : PrimalX p m →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
        { toFun := blockMul A
          map_add' := blockMul_add A
          map_smul' := fun c x ↦ by simp [blockMul_def, Finset.smul_sum, map_smul] }
      have hlin := blkLin.continuous_of_finiteDimensional.tendsto 0
      rw [map_zero] at hlin
      exact hlin.comp hx_diff_zero
    simpa using (tendsto_const_nhds (x := β)).smul (hE_zero.sub hAx)
  have hy_zero : Tendsto (fun k : ℕ ↦ (w k).2.1 -
      (wTilde A B b β w k).2.1) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hBy_zero : Tendsto (fun k : ℕ ↦ Matrix.toEuclideanLin B ((w k).2.1 -
        (wTilde A B b β w k).2.1)) atTop (nhds 0) := by
      have heq : (fun k : ℕ ↦
          Matrix.toEuclideanLin B ((w k).2.1 - (wTilde A B b β w k).2.1)) =
          fun k ↦ β⁻¹ • ((w k).2.2 - (wTilde A B b β w k).2.2) -
            resE A B b w (k + 1) := by
        ext1 k
        have h1 : (w k).2.2 - (wTilde A B b β w k).2.2 =
            β • (resE A B b w (k + 1) -
              Matrix.toEuclideanLin B ((w (k + 1)).2.1 - (w k).2.1)) := by
          simp only [wTilde_snd_snd, resE_def, map_sub]
          module
        have h2 : (w k).2.1 - (wTilde A B b β w k).2.1 =
            -((w (k + 1)).2.1 - (w k).2.1) := by
          simp only [wTilde_snd_fst]
          abel
        rw [h1, h2, smul_smul, inv_mul_cancel₀ (ne_of_gt hβ), one_smul, map_neg]
        abel
      rw [heq]
      have hE_succ : Tendsto (fun k : ℕ ↦ resE A B b w (k + 1)) atTop (nhds 0) :=
        hE_zero.comp (tendsto_add_atTop_nat 1)
      simpa using ((tendsto_const_nhds (x := β⁻¹)).smul hlam_zero).sub hE_succ
    have hBy_sq : Tendsto (fun k : ℕ ↦
        ‖Matrix.toEuclideanLin B ((w k).2.1 - (wTilde A B b β w k).2.1)‖ ^ 2)
        atTop (nhds 0) := by
      simpa only [zero_pow (by omega : 2 ≠ 0)] using
        (tendsto_zero_iff_norm_tendsto_zero.mp hBy_zero).pow 2
    have hy_sq : Tendsto (fun k : ℕ ↦ ‖(w k).2.1 - (wTilde A B b β w k).2.1‖ ^ 2)
        atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_div] using hBy_sq.div_const cB)
        (fun k ↦ sq_nonneg _) fun k ↦ ?_
      dsimp only
      rw [le_div_iff₀ hcB_pos, mul_comm]
      exact hcB _
    simpa using Filter.Tendsto.sqrt hy_sq
  exact hx_diff_zero.prodMk_nhds (hy_zero.prodMk_nhds hlam_zero)

private lemma eadmm_cluster_isVISol {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lsc : ∀ i : Fin p, LowerSemicontinuousOn (f i) (nonnegOrthant (m i)))
    (hg : ConvexOn ℝ Set.univ g)
    (hh_lsc : LowerSemicontinuousOn h Set.univ)
    (hgrad : ∀ y : EuclideanSpace ℝ (Fin d), HasGradientAt g (gradG y) y)
    {Lg : ℝ} (hLg : 0 ≤ Lg)
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ Lg * ‖y - yBar‖)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ β α τ : ℝ} (hμ0 : 0 < μ) (hβ : 0 < β)
    {D : Matrix (Fin d) (Fin d) ℝ}
    (iter : EAdmmLqpIterates A B b f gradG h D r μ β α τ)
    (h_diff_zero : Tendsto (fun k : ℕ ↦ iter.w k - wTilde A B b β iter.w k) atTop (nhds 0)) :
    ∀ wHat : VarW p n d m,
      MapClusterPt wHat atTop iter.w → IsVISol A B b f (fun y ↦ g y + h y) Set.univ wHat := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun y ↦ (hgrad y).continuousAt
  have hgh_lsc : LowerSemicontinuousOn (fun y ↦ g y + h y) Set.univ := by
    intro y _ c hc
    let δ : ℝ := (g y + h y - c) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hg_ev : ∀ᶠ z in nhdsWithin y Set.univ, g y - δ < g z :=
      (hg_cont.continuousAt.eventually (lt_mem_nhds (by linarith : g y - δ < g y))).filter_mono
        nhdsWithin_le_nhds
    have hh_ev : ∀ᶠ z in nhdsWithin y Set.univ, h y - δ < h z :=
      hh_lsc y (Set.mem_univ y) (h y - δ) (by linarith)
    filter_upwards [hg_ev, hh_ev] with z hgz hhz
    have : c = (g y - δ) + (h y - δ) := by dsimp [δ]; ring
    linarith
  intro wHat hcluster
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := subseq_tendsto_of_neBot hcluster
  have htilde_lim : Tendsto (fun j ↦ wTilde A B b β iter.w (φ j)) atTop (nhds wHat) := by
    have heq : (fun j ↦ wTilde A B b β iter.w (φ j)) =
        fun j ↦ iter.w (φ j) - (iter.w (φ j) - wTilde A B b β iter.w (φ j)) := by
      ext1 j; abel
    rw [heq]
    simpa using hφ_lim.sub (h_diff_zero.comp hφ_mono.tendsto_atTop)
  have h_feas_closed :
      IsClosed (feasibleSet (n := n) m (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
    have h1 : IsClosed {w : VarW p n d m | ∀ i, w.1 i ∈ nonnegOrthant (m i)} := by
      have heq : {w : VarW p n d m | ∀ i, w.1 i ∈ nonnegOrthant (m i)} =
          ⋂ i : Fin p, {w : VarW p n d m | w.1 i ∈ nonnegOrthant (m i)} := by
        ext w; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ (isClosed_nonnegOrthant (m i)).preimage
        ((continuous_apply i : Continuous fun x : PrimalX p m ↦ x i).comp continuous_fst)
    exact h1.inter (isClosed_univ.preimage (continuous_fst.comp continuous_snd))
  have hwHat_mem : wHat ∈ feasibleSet m Set.univ :=
    h_feas_closed.mem_of_tendsto htilde_lim (Filter.Eventually.of_forall fun j ↦
      ⟨fun i ↦ posOrthant_subset_nonnegOrthant _ (iter.x_succ_pos (φ j) i), Set.mem_univ _⟩)
  rw [isVISol_iff]
  refine ⟨hwHat_mem, fun w hw ↦ ?_⟩
  have htheta_lsc := lowerSemicontinuousOn_thetaObj (n := n) hf_lsc hgh_lsc
  let rhsSeq : ℕ → ℝ := fun j ↦
    thetaObj f (fun y ↦ g y + h y) w +
      innerW (w - wTilde A B b β iter.w (φ j))
        (viOp A B b (wTilde A B b β iter.w (φ j)) +
          extOpQ A B D r μ β α (wTilde A B b β iter.w (φ j) - iter.w (φ j))) +
      innerW (iter.w (φ j) - wTilde A B b β iter.w (φ j))
        (extOpN r μ Lg (iter.w (φ j) - wTilde A B b β iter.w (φ j)))
  have hrhs_lim : Tendsto rhsSeq atTop
      (nhds (thetaObj f (fun y ↦ g y + h y) w + innerW (w - wHat) (viOp A B b wHat))) := by
    have hvi_cont : Continuous (viOp A B b) := continuous_viOp A B b
    have hQ_cont := continuous_extOpQ A B D r μ β α
    have hN_cont := continuous_extOpN (n := n) (d := d) (m := m) r μ Lg
    have hdiff_sub : Tendsto (fun j ↦ wTilde A B b β iter.w (φ j) -
        iter.w (φ j)) atTop (nhds 0) := by
      have heq : (fun j ↦ wTilde A B b β iter.w (φ j) - iter.w (φ j)) =
          fun j ↦ -(iter.w (φ j) - wTilde A B b β iter.w (φ j)) := by
        ext1 j; abel
      rw [heq]
      simpa using (h_diff_zero.comp hφ_mono.tendsto_atTop).neg
    have h1 : Tendsto (fun j ↦ innerW (w - wTilde A B b β iter.w (φ j))
        (viOp A B b (wTilde A B b β iter.w (φ j)) +
          extOpQ A B D r μ β α (wTilde A B b β iter.w (φ j) - iter.w (φ j))))
        atTop (nhds (innerW (w - wHat) (viOp A B b wHat))) := by
      have harg1 := (tendsto_const_nhds (x := w)).sub htilde_lim
      have harg2 := (hvi_cont.tendsto wHat).comp htilde_lim |>.add ((hQ_cont.tendsto 0).comp
        hdiff_sub)
      rw [map_zero, add_zero] at harg2
      exact tendsto_innerW harg1 harg2
    have h2 : Tendsto (fun j ↦ innerW (iter.w (φ j) - wTilde A B b β iter.w (φ j))
        (extOpN r μ Lg (iter.w (φ j) - wTilde A B b β iter.w (φ j))))
        atTop (nhds 0) := by
      have harg1 := h_diff_zero.comp hφ_mono.tendsto_atTop
      have harg2 := (hN_cont.tendsto 0).comp harg1
      rw [map_zero] at harg2
      simpa using tendsto_innerW harg1 harg2
    simpa [rhsSeq] using
      ((tendsto_const_nhds (x := thetaObj f (fun y ↦ g y + h y) w)).add h1).add h2
  have h_theta_le : ∀ j,
      thetaObj f (fun y ↦ g y + h y) (wTilde A B b β iter.w (φ j)) ≤ rhsSeq j := by
    intro j
    have hp := eadmm_prediction_step_vi hg hgrad hLg hlip hr hμ0 (ne_of_gt hβ) iter (φ j) w hw
    dsimp only [rhsSeq]
    linarith
  by_contra hlt
  push Not at hlt
  let L : ℝ := thetaObj f (fun y ↦ g y + h y) w + innerW (w - wHat) (viOp A B b wHat)
  have hL_def :
      L = thetaObj f (fun y ↦ g y + h y) w + innerW (w - wHat) (viOp A B b wHat) := rfl
  have hL_lt : L < thetaObj f (fun y ↦ g y + h y) wHat := by linarith [hL_def, hlt]
  let mid : ℝ := (L + thetaObj f (fun y ↦ g y + h y) wHat) / 2
  have hmid_def : mid = (L + thetaObj f (fun y ↦ g y + h y) wHat) / 2 := rfl
  have hmid_gt : L < mid := by linarith [hmid_def, hL_lt]
  have hmid_lt : mid < thetaObj f (fun y ↦ g y + h y) wHat := by linarith [hmid_def, hL_lt]
  have hev_le : ∀ᶠ j in atTop,
      thetaObj f (fun y ↦ g y + h y) (wTilde A B b β iter.w (φ j)) ≤ mid := by
    filter_upwards [hrhs_lim.eventually (gt_mem_nhds hmid_gt)] with j hj
    exact le_trans (h_theta_le j) (le_of_lt hj)
  have htilde_within : Tendsto (fun j ↦ wTilde A B b β iter.w (φ j))
      atTop (nhdsWithin wHat (feasibleSet m Set.univ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htilde_lim
      (Filter.Eventually.of_forall fun j ↦
        ⟨fun i ↦ posOrthant_subset_nonnegOrthant _ (iter.x_succ_pos (φ j) i), Set.mem_univ _⟩)
  have hev_gt : ∀ᶠ j in atTop,
      mid < thetaObj f (fun y ↦ g y + h y) (wTilde A B b β iter.w (φ j)) :=
    htilde_within.eventually (htheta_lsc wHat hwHat_mem mid hmid_lt)
  obtain ⟨j, hj1, hj2⟩ := (hev_le.and hev_gt).exists
  linarith

private lemma eadmm_full_seq_tendsto {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    {D Dplus : Matrix (Fin d) (Fin d) ℝ}
    {r : Fin p → ℝ} {μ β α τ ξ₃ ξ₄ cH : ℝ}
    (hcH_pos : 0 < cH)
    (hcH : ∀ v : VarW p n d m, cH * normSqW v ≤ innerW v (extOpH A B D r μ β α τ v))
    (hξ₃ : 0 ≤ ξ₃) (hξ₄ : 0 < ξ₄)
    (hDplus_psd : ∀ u : EuclideanSpace ℝ (Fin d), 0 ≤ inner ℝ u (Matrix.toEuclideanLin Dplus u))
    (w : ℕ → VarW p n d m)
    {wStar0 : VarW p n d m} (hwStar0 : IsVISol A B b f (fun y ↦ g y + h y) Set.univ wStar0)
    (hlyap_nn : ∀ ws k, 0 ≤ eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w ws k)
    (h_anti : ∀ ws, IsVISol A B b f (fun y ↦ g y + h y) Set.univ ws →
      ∀ {k₀ l : ℕ}, 1 ≤ k₀ → k₀ ≤ l →
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w ws l ≤
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w ws k₀)
    (h_part1_E : Tendsto (fun k : ℕ ↦
        ‖blockMul A (w (k + 1)).1 + Matrix.toEuclideanLin B (w (k + 1)).2.1 - b‖ ^ 2)
      atTop (nhds 0))
    (h_diff_zero : Tendsto (fun k : ℕ ↦ w k - wTilde A B b β w k) atTop (nhds 0))
    (h_part2 : ∀ wHat : VarW p n d m,
      MapClusterPt wHat atTop w → IsVISol A B b f (fun y ↦ g y + h y) Set.univ wHat) :
    ∃ wInf : VarW p n d m,
      IsVISol A B b f (fun y ↦ g y + h y) Set.univ wInf ∧ Tendsto w atTop (nhds wInf) := by
  let R0 : ℝ := Real.sqrt (eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 1 / cH) + 1
  have h_in_ball : ∀ k : ℕ, 1 ≤ k → w k ∈ Metric.closedBall wStar0 R0 := by
    intro k hk
    have hlyap_k := h_anti wStar0 hwStar0 le_rfl hk
    have hnorm_sq : cH * ‖w k - wStar0‖ ^ 2 ≤
        eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 1 := by
      have h1 := hcH (w k - wStar0)
      have hnorm_eq := varW_norm_sq_le_normSqW (w k - wStar0)
      have h2 := mul_le_mul_of_nonneg_left hnorm_eq (le_of_lt hcH_pos)
      dsimp only [eadmmLyapFn] at hlyap_k ⊢
      have hE_nn : 0 ≤ ξ₃ * ‖resE A B b w k‖ ^ 2 := by positivity
      have hD_nn : 0 ≤ ξ₄ * inner ℝ (resEySucc w (k - 1))
          (Matrix.toEuclideanLin Dplus (resEySucc w (k - 1))) :=
        mul_nonneg (le_of_lt hξ₄) (hDplus_psd _)
      linarith
    have hdiv : ‖w k - wStar0‖ ^ 2 ≤
        eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 1 / cH :=
      (le_div_iff₀ hcH_pos).mpr (by linarith)
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsqrt := Real.le_sqrt_of_sq_le hdiv
    dsimp [R0]
    linarith
  obtain ⟨wInf, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall wStar0 R0).tendsto_subseq
    (fun j ↦ h_in_ball (j + 1) (by omega))
  have hwInf_cluster : MapClusterPt wInf atTop w := by
    rw [mapClusterPt_iff_frequently]
    intro s hs
    rw [Filter.frequently_atTop]
    intro N0
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hφ_lim hs)
    exact ⟨φ (max N0 J) + 1,
      le_trans (le_max_left N0 J) (Nat.le_succ_of_le (hφ_mono.id_le _)),
      hJ _ (le_max_right N0 J)⟩
  have hwInf_sol := h_part2 wInf hwInf_cluster
  have hE_norm_zero : Tendsto (fun k : ℕ ↦ ‖resE A B b w k‖) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa [resE_def] using Filter.Tendsto.sqrt h_part1_E)
  have hey_zero : Tendsto (fun k : ℕ ↦ resEySucc w k) atTop (nhds 0) := by
    have heq : (fun k : ℕ ↦ resEySucc w k) =
        fun k ↦ -((w k - wTilde A B b β w k).2.1) := by
      ext1 k
      simp only [resEySucc_def, Prod.snd_sub, Prod.fst_sub, wTilde_snd_fst]
      abel
    rw [heq]
    have hprojY : Continuous (fun v : VarW p n d m ↦ v.2.1) :=
      continuous_fst.comp continuous_snd
    simpa using ((hprojY.tendsto 0).comp h_diff_zero).neg
  have hΨ_sub_zero : Tendsto
      (fun j ↦ eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wInf (φ j + 1)) atTop (nhds 0) := by
    dsimp only [eadmmLyapFn]
    have hH_cont := continuous_extOpH A B D r μ β α τ
    have hdiff_lim : Tendsto (fun j ↦ w (φ j + 1) - wInf) atTop (nhds 0) := by
      simpa using hφ_lim.sub (tendsto_const_nhds (x := wInf))
    have h1 : Tendsto (fun j ↦ innerW (w (φ j + 1) - wInf)
        (extOpH A B D r μ β α τ (w (φ j + 1) - wInf))) atTop (nhds 0) := by
      have harg := (hH_cont.tendsto 0).comp hdiff_lim
      rw [map_zero] at harg
      simpa using tendsto_innerW hdiff_lim harg
    have h2 : Tendsto (fun j ↦ ξ₃ * ‖resE A B b w (φ j + 1)‖ ^ 2) atTop (nhds 0) := by
      have hsq := (hE_norm_zero.comp
        ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)).pow 2
      simpa using (tendsto_const_nhds (x := ξ₃)).mul hsq
    have h3 : Tendsto (fun j ↦ ξ₄ * inner ℝ (resEySucc w (φ j))
        (Matrix.toEuclideanLin Dplus (resEySucc w (φ j)))) atTop (nhds 0) := by
      have hey_sub := hey_zero.comp hφ_mono.tendsto_atTop
      have hDp_sub :=
        ((Matrix.toEuclideanLin Dplus).continuous_of_finiteDimensional.tendsto 0).comp hey_sub
      rw [map_zero] at hDp_sub
      simpa using (tendsto_const_nhds (x := ξ₄)).mul (hey_sub.inner hDp_sub)
    simpa using (h1.add h2).add h3
  have hΨ_zero : Tendsto (eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wInf) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hΨ_sub_zero) ε hε
    refine ⟨φ J + 1, fun l hl ↦ ?_⟩
    have hmono_l := h_anti wInf hwInf_sol (by omega : 1 ≤ φ J + 1) hl
    have hJ0 := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlyap_nn wInf (φ J + 1))] at hJ0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlyap_nn wInf l)]
    linarith
  have hw_lim : Tendsto w atTop (nhds wInf) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun k ↦ ‖w k - wInf‖ ^ 2) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_div] using hΨ_zero.div_const cH)
        (fun k ↦ sq_nonneg _) fun k ↦ ?_
      dsimp only
      rw [le_div_iff₀ hcH_pos]
      have h1 := hcH (w k - wInf)
      have hnorm_eq := varW_norm_sq_le_normSqW (w k - wInf)
      have h2 := mul_le_mul_of_nonneg_left hnorm_eq (le_of_lt hcH_pos)
      dsimp only [eadmmLyapFn]
      have hE_nn : 0 ≤ ξ₃ * ‖resE A B b w k‖ ^ 2 := by positivity
      have hD_nn : 0 ≤ ξ₄ * inner ℝ (resEySucc w (k - 1))
          (Matrix.toEuclideanLin Dplus (resEySucc w (k - 1))) :=
        mul_nonneg (le_of_lt hξ₄) (hDplus_psd _)
      linarith
    simpa using Filter.Tendsto.sqrt hsq_lim
  exact ⟨wInf, hwInf_sol, hw_lim⟩

/-- Global convergence of `eADMM-LQP` (Section 4, lines 1400–1402):
(i) primal block differences `A_i(x_i^k - x_i^{k+1})` and feasibility residuals
`A\mathbf{x}^{k+1} + By^{k+1} - b` converge to zero;
(ii) every accumulation point of `\{\mathbf{w}^k\}` solves `\mathrm{VI}(\Theta, \mathcal{J},
  \mathcal{W})`;
(iii) the full sequence `\{\mathbf{w}^k\}` converges to a solution `\mathbf{w}^\infty \in
  \mathcal{W}^*`. -/
theorem eadmm_global_convergence {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    (hA_inj : ∀ i : Fin p, Function.Injective (Matrix.toEuclideanLin (A i)))
    (hB_inj : Function.Injective (Matrix.toEuclideanLin B))
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lsc : ∀ i : Fin p, LowerSemicontinuousOn (f i) (nonnegOrthant (m i)))
    (hg : ConvexOn ℝ Set.univ g)
    (hh_lsc : LowerSemicontinuousOn h Set.univ)
    (hgrad : ∀ y : EuclideanSpace ℝ (Fin d), HasGradientAt g (gradG y) y)
    {Lg : ℝ} (hLg : 0 ≤ Lg)
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ Lg * ‖y - yBar‖)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ γ β α τ σ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (hσ : β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ + ((3 - α) / (1 + α)) * Lg ≤ σ) :
    let D : Matrix (Fin d) (Fin d) ℝ := σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)
    (∃ wStar : VarW p n d m, IsVISol A B b f (fun y ↦ g y + h y) Set.univ wStar) →
    ∀ (iter : EAdmmLqpIterates A B b f gradG h D r μ β α τ),
    (Tendsto (fun k : ℕ ↦
        ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w k).1 i - (iter.w (k + 1)).1 i)‖ ^ 2)
      atTop (nhds 0) ∧
      Tendsto (fun k : ℕ ↦
        ‖blockMul A (iter.w (k + 1)).1 + Matrix.toEuclideanLin B (iter.w (k + 1)).2.1 - b‖ ^ 2)
      atTop (nhds 0)) ∧
    (∀ wHat : VarW p n d m,
      MapClusterPt wHat atTop iter.w → IsVISol A B b f (fun y ↦ g y + h y) Set.univ wHat) ∧
    (∃ wInf : VarW p n d m,
      IsVISol A B b f (fun y ↦ g y + h y) Set.univ wInf ∧ Tendsto iter.w atTop (nhds wInf)) := by
  intro D hsol_ne iter
  let Dplus : Matrix (Fin d) (Fin d) ℝ := D + Lg • (1 : Matrix (Fin d) (Fin d) ℝ)
  obtain ⟨_, hα_lt, hat, _⟩ := mem_stepsizeRegionK_iff.mp hK
  have hσ_base := sigma_base_of_sigma_extc hLg hK hσ
  obtain ⟨cH, hcH_pos, hcH⟩ :=
    extOpH_coercive_of_sub1 hA_inj hB_inj hμ0 hμ1 hγ hβ hr_bound hα_lt hat hσ_base
  obtain ⟨ξ₁, ξ₂, ξ₃, ξ₄, hξ₁, hξ₂, hξ₃, hξ₄, hlyap, _⟩ :=
    eadmm_lyapunov_contraction_and_telescoping
      hg hgrad hLg hlip hr hμ0 hμ1 hγ hβ hr_bound hK hσ iter
  obtain ⟨wStar0, hwStar0⟩ := hsol_ne
  have hDplus_psd : ∀ u : EuclideanSpace ℝ (Fin d),
      0 ≤ inner ℝ u (Matrix.toEuclideanLin Dplus u) :=
    fun u ↦ dplus_psd_extc B hβ hLg hσ_base u
  have hlyap_nn : ∀ ws k,
      0 ≤ eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ iter.w ws k :=
    eadmmLyapFn_nonneg hcH_pos hcH hξ₃ hξ₄ hDplus_psd iter.w
  have hstep_nn : ∀ k, 0 ≤ eadmmStepDec A B b ξ₁ ξ₂ iter.w k :=
    eadmmStepDec_nonneg hξ₁ hξ₂ iter.w
  have hstep_le : ∀ ws, IsVISol A B b f (fun y ↦ g y + h y) Set.univ ws → ∀ k, 1 ≤ k →
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ iter.w ws (k + 1) +
        eadmmStepDec A B b ξ₁ ξ₂ iter.w k ≤
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ iter.w ws k :=
    fun ws hws _ hk ↦ eadmmLyapFn_step_le hlyap hws hk
  have h_anti : ∀ ws, IsVISol A B b f (fun y ↦ g y + h y) Set.univ ws →
      ∀ {k₀ l : ℕ}, 1 ≤ k₀ → k₀ ≤ l →
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ iter.w ws l ≤
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ iter.w ws k₀ :=
    fun ws hws {k₀ l} hk₀ hl ↦ eadmmLyapFn_antitone hstep_nn (hstep_le ws hws) hk₀ hl
  have h_part1 := eadmm_part1_tendsto_zero hξ₁ hξ₂ iter.w wStar0
    (hlyap_nn wStar0) hstep_nn (hstep_le wStar0 hwStar0)
  have h_diff_zero := eadmm_diff_tendsto_zero hA_inj hB_inj hβ iter.w h_part1.1 h_part1.2
  have h_part2 := eadmm_cluster_isVISol hf_lsc hg hh_lsc hgrad hLg hlip hr hμ0 hβ iter h_diff_zero
  have h_part3 := eadmm_full_seq_tendsto hcH_pos hcH hξ₃ hξ₄ hDplus_psd iter.w hwStar0
    hlyap_nn h_anti h_part1.2 h_diff_zero h_part2
  exact ⟨h_part1, h_part2, h_part3⟩

private noncomputable def eadmmNonergodicPsi {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (ξ₁ ξ₂ : ℝ) (w : ℕ → VarW p n d m) (l : ℕ) : ℝ :=
  ξ₁ * (∑ i : Fin p,
      ‖Matrix.toEuclideanLin (A i) ((w l).1 i - (w (l - 1)).1 i)‖ ^ 2) +
    ξ₂ * ‖resE A B b w l‖ ^ 2

private lemma eadmmNonergodicPsi_nonneg {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {ξ₁ ξ₂ : ℝ}
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (w : ℕ → VarW p n d m) (l : ℕ) :
    0 ≤ eadmmNonergodicPsi A B b ξ₁ ξ₂ w l := by
  dsimp only [eadmmNonergodicPsi]
  have : 0 ≤ ∑ i : Fin p,
      ‖Matrix.toEuclideanLin (A i) ((w l).1 i - (w (l - 1)).1 i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

private lemma eadmmNonergodic_sum_psi_le {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {D Dplus : Matrix (Fin d) (Fin d) ℝ}
    {r : Fin p → ℝ} {μ β α τ ξ₁ ξ₂ ξ₃ ξ₄ : ℝ}
    (w : ℕ → VarW p n d m) (wStar0 : VarW p n d m)
    (hΦ_nonneg : ∀ l, 0 ≤ eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 l)
    (hstep_le : ∀ k : ℕ, 1 ≤ k →
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 (k + 1) +
        eadmmStepDec A B b ξ₁ ξ₂ w k ≤
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 k)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ l ∈ Finset.Icc 1 k, eadmmNonergodicPsi A B b ξ₁ ξ₂ w l ≤
      eadmmNonergodicPsi A B b ξ₁ ξ₂ w 1 +
        eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 1 + 1 := by
  have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have htail : ∑ l ∈ Finset.Icc 2 k, eadmmNonergodicPsi A B b ξ₁ ξ₂ w l ≤
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 1 := by
    by_cases hk2 : k < 2
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact hΦ_nonneg 1
    · have hstep_tail : ∀ l ∈ Finset.Icc 2 k,
          eadmmNonergodicPsi A B b ξ₁ ξ₂ w l ≤
            eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 (l - 1) -
              eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 l := by
        intro l hl
        have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
        obtain ⟨l0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
        have hst := hstep_le l0 (by omega)
        have heq : eadmmNonergodicPsi A B b ξ₁ ξ₂ w l0.succ =
            eadmmStepDec A B b ξ₁ ξ₂ w l0 := by
          dsimp only [eadmmNonergodicPsi, eadmmStepDec]
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, resExSucc_apply]
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        linarith
      have hsum_le := Finset.sum_le_sum hstep_tail
      have htele_sum :
          (∑ l ∈ Finset.Icc 2 k,
            (eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 (l - 1) -
              eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 l)) =
          eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 1 -
            eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 k := by
        have hreindex :
            (∑ l ∈ Finset.Icc 2 k,
              (eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 (l - 1) -
                eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 l)) =
            ∑ j ∈ Finset.Icc 1 (1 + (k - 2)),
              (eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 j -
                eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 (j + 1)) := by
          refine Finset.sum_bij (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_
          · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
          · intro l1 hl1 l2 hl2 h; simp only [Finset.mem_Icc] at hl1 hl2; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro l hl
            have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
            obtain ⟨l0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
            rfl
        rw [hreindex]
        have hneg :
            (∑ j ∈ Finset.Icc 1 (1 + (k - 2)),
              (eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 j -
                eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 (j + 1))) =
            -(∑ j ∈ Finset.Icc 1 (1 + (k - 2)),
              (eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 (j + 1) -
                eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0 j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hneg, sum_Icc_sub_succ (eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ w wStar0)
            1 (k - 2), show 1 + (k - 2) + 1 = k by omega]
        ring
      linarith [hΦ_nonneg k]
  linarith

private lemma sum_Icc_add_pred_le (psi : ℕ → ℝ) (hpsi_nn : ∀ l, 0 ≤ psi l)
    {M1 : ℝ} {k : ℕ} (hk : 1 ≤ k) (hsum_psi : ∑ l ∈ Finset.Icc 1 k, psi l ≤ M1) :
    ∑ l ∈ Finset.Icc 1 k, (psi l + psi (l - 1)) ≤ 2 * M1 + psi 0 := by
  rw [Finset.sum_add_distrib]
  have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hshift : ∑ l ∈ Finset.Icc 1 k, psi (l - 1) ≤ psi 0 + ∑ l ∈ Finset.Icc 1 k, psi l := by
    conv_lhs => rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self]
    have hsub_le : ∑ l ∈ Finset.Icc 2 k, psi (l - 1) ≤ ∑ l ∈ Finset.Icc 1 k, psi l := by
      have hreindex :
          (∑ l ∈ Finset.Icc 2 k, psi (l - 1)) = ∑ j ∈ Finset.Icc 1 (k - 1), psi j := by
        refine Finset.sum_bij (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_
        · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
        · intro l1 hl1 l2 hl2 h; simp only [Finset.mem_Icc] at hl1 hl2; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hreindex]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun j _ _ ↦ hpsi_nn j
    linarith
  linarith

private lemma eadmmNonergodic_exists_min_step {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {ξ₁ ξ₂ M2 : ℝ}
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (w : ℕ → VarW p n d m)
    {k : ℕ} (hk : 1 ≤ k)
    (hsum_chi : ∑ l ∈ Finset.Icc 1 k,
      (eadmmNonergodicPsi A B b ξ₁ ξ₂ w l + eadmmNonergodicPsi A B b ξ₁ ξ₂ w (l - 1)) ≤ M2) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧
      (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((w t).1 i - (w (t - 1)).1 i)‖ ^ 2) ≤
        (M2 / ξ₁) / (k : ℝ) ∧
      ‖resE A B b w t‖ ^ 2 ≤ (M2 / ξ₂) / (k : ℝ) ∧
      ‖resE A B b w (t - 1)‖ ^ 2 ≤ (M2 / ξ₂) / (k : ℝ) := by
  let chi : ℕ → ℝ := fun l ↦
    eadmmNonergodicPsi A B b ξ₁ ξ₂ w l + eadmmNonergodicPsi A B b ξ₁ ξ₂ w (l - 1)
  obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_min_image (Finset.Icc 1 k) chi
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht_mem
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hchi_t : chi t ≤ M2 / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have hcard : ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) := by
      rw [Nat.card_Icc, show k + 1 - 1 = k by omega]
    calc
      chi t * (k : ℝ) = ∑ _l ∈ Finset.Icc 1 k, chi t := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
      _ ≤ ∑ l ∈ Finset.Icc 1 k, chi l := Finset.sum_le_sum fun l hl ↦ ht_min l hl
      _ ≤ M2 := hsum_chi
  have hpsi_nn := eadmmNonergodicPsi_nonneg (A := A) (B := B) (b := b) hξ₁ hξ₂ w
  have hpsi_t : eadmmNonergodicPsi A B b ξ₁ ξ₂ w t ≤ M2 / (k : ℝ) := by
    dsimp [chi] at hchi_t; linarith [hpsi_nn (t - 1)]
  have hpsi_tm1 : eadmmNonergodicPsi A B b ξ₁ ξ₂ w (t - 1) ≤ M2 / (k : ℝ) := by
    dsimp [chi] at hchi_t; linarith [hpsi_nn t]
  have hA_sum_t :
      (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((w t).1 i - (w (t - 1)).1 i)‖ ^ 2) ≤
      (M2 / ξ₁) / (k : ℝ) := by
    rw [div_div, mul_comm ξ₁, ← div_div, le_div_iff₀ hξ₁]
    have hnonneg2 : 0 ≤ ξ₂ * ‖resE A B b w t‖ ^ 2 := by positivity
    dsimp only [eadmmNonergodicPsi] at hpsi_t
    linarith
  have hE_t : ‖resE A B b w t‖ ^ 2 ≤ (M2 / ξ₂) / (k : ℝ) := by
    rw [div_div, mul_comm ξ₂, ← div_div, le_div_iff₀ hξ₂]
    have hnonneg1 : 0 ≤ ξ₁ *
        (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((w t).1 i - (w (t - 1)).1 i)‖ ^ 2) := by
      have : 0 ≤ ∑ i : Fin p,
          ‖Matrix.toEuclideanLin (A i) ((w t).1 i - (w (t - 1)).1 i)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    dsimp only [eadmmNonergodicPsi] at hpsi_t
    linarith
  have hE_tm1 : ‖resE A B b w (t - 1)‖ ^ 2 ≤ (M2 / ξ₂) / (k : ℝ) := by
    rw [div_div, mul_comm ξ₂, ← div_div, le_div_iff₀ hξ₂]
    have hnonneg1 : 0 ≤ ξ₁ *
        (∑ i : Fin p,
          ‖Matrix.toEuclideanLin (A i) ((w (t - 1)).1 i - (w (t - 1 - 1)).1 i)‖ ^ 2) := by
      have : 0 ≤ ∑ i : Fin p,
          ‖Matrix.toEuclideanLin (A i) ((w (t - 1)).1 i - (w (t - 1 - 1)).1 i)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    dsimp only [eadmmNonergodicPsi] at hpsi_tm1
    linarith
  exact ⟨t, ht1, htk, hA_sum_t, hE_t, hE_tm1⟩

private lemma eadmmNonergodic_primal_bounds {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {ξ₁ ξ₂ M2 cAmin cB : ℝ}
    {cA : Fin p → ℝ}
    (hcA : ∀ i : Fin p, ∀ v : EuclideanSpace ℝ (Fin (m i)),
      cA i * ‖v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (A i) v‖ ^ 2)
    (hcB : ∀ u : EuclideanSpace ℝ (Fin d), cB * ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin B u‖ ^ 2)
    (hcAmin_pos : 0 < cAmin) (hcAmin_le : ∀ i : Fin p, cAmin ≤ cA i)
    (hcB_pos : 0 < cB) (hξ₁ : 0 < ξ₁)
    (w : ℕ → VarW p n d m) {t k : ℕ} (hk_pos : (0 : ℝ) < (k : ℝ))
    (hA_sum_t :
      (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((w t).1 i - (w (t - 1)).1 i)‖ ^ 2) ≤
        (M2 / ξ₁) / (k : ℝ))
    (hE_t : ‖resE A B b w t‖ ^ 2 ≤ (M2 / ξ₂) / (k : ℝ))
    (hE_tm1 : ‖resE A B b w (t - 1)‖ ^ 2 ≤ (M2 / ξ₂) / (k : ℝ)) :
    (∑ i : Fin p, ‖(w t).1 i - (w (t - 1)).1 i‖ ^ 2) ≤ (M2 / (ξ₁ * cAmin)) / (k : ℝ) ∧
    ‖(w t).2.1 - (w (t - 1)).2.1‖ ^ 2 ≤
      (3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁)) / cB) / (k : ℝ) := by
  refine ⟨?_, ?_⟩
  · have hc_sum :
        cAmin * (∑ i : Fin p, ‖(w t).1 i - (w (t - 1)).1 i‖ ^ 2) ≤
          ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((w t).1 i - (w (t - 1)).1 i)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact le_trans (mul_le_mul_of_nonneg_right (hcAmin_le i) (sq_nonneg _))
        (hcA i ((w t).1 i - (w (t - 1)).1 i))
    have hdiv_c :
        (∑ i : Fin p, ‖(w t).1 i - (w (t - 1)).1 i‖ ^ 2) ≤
          ((M2 / ξ₁) / (k : ℝ)) / cAmin := by
      rw [le_div_iff₀ hcAmin_pos, mul_comm]
      exact le_trans hc_sum hA_sum_t
    have heq : ((M2 / ξ₁) / (k : ℝ)) / cAmin = (M2 / (ξ₁ * cAmin)) / (k : ℝ) := by
      field_simp [ne_of_gt hξ₁, ne_of_gt hcAmin_pos, ne_of_gt hk_pos]
    rw [← heq]
    exact hdiv_c
  · have hBy_id :
        Matrix.toEuclideanLin B ((w t).2.1 - (w (t - 1)).2.1) =
          resE A B b w t - resE A B b w (t - 1) -
            ∑ i : Fin p, Matrix.toEuclideanLin (A i) ((w t).1 i - (w (t - 1)).1 i) := by
      simp only [resE_def, blockMul_def, map_sub, Finset.sum_sub_distrib]
      abel
    have hsum_A_norm :
        ‖∑ i : Fin p, Matrix.toEuclideanLin (A i) ((w t).1 i - (w (t - 1)).1 i)‖ ^ 2 ≤
          (p : ℝ) * ∑ i : Fin p,
            ‖Matrix.toEuclideanLin (A i) ((w t).1 i - (w (t - 1)).1 i)‖ ^ 2 :=
      norm_finset_sum_sq_le
        (fun i ↦ Matrix.toEuclideanLin (A i) ((w t).1 i - (w (t - 1)).1 i))
    have hBy_sq :
        ‖Matrix.toEuclideanLin B ((w t).2.1 - (w (t - 1)).2.1)‖ ^ 2 ≤
          (3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁))) / (k : ℝ) := by
      rw [hBy_id]
      have h1 := norm_sub_sub_sq_le (resE A B b w t) (resE A B b w (t - 1))
        (∑ i : Fin p, Matrix.toEuclideanLin (A i) ((w t).1 i - (w (t - 1)).1 i))
      have hp_mul :
          (p : ℝ) * ∑ i : Fin p,
            ‖Matrix.toEuclideanLin (A i) ((w t).1 i - (w (t - 1)).1 i)‖ ^ 2 ≤
          ((p : ℝ) * (M2 / ξ₁)) / (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hA_sum_t (Nat.cast_nonneg p)
        simpa [mul_div_assoc] using this
      have hsum_rhs :
          3 * ((M2 / ξ₂) / (k : ℝ) + (M2 / ξ₂) / (k : ℝ) + ((p : ℝ) * (M2 / ξ₁)) / (k : ℝ)) =
          (3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁))) / (k : ℝ) := by ring
      linarith
    have h1 := hcB ((w t).2.1 - (w (t - 1)).2.1)
    have hdiv : ‖(w t).2.1 - (w (t - 1)).2.1‖ ^ 2 ≤
        ((3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁))) / (k : ℝ)) / cB := by
      rw [le_div_iff₀ hcB_pos]
      linarith
    have heq : ((3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁))) / (k : ℝ)) / cB =
        (3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁)) / cB) / (k : ℝ) := by
      field_simp [ne_of_gt hcB_pos, ne_of_gt hk_pos]
    linarith

/-- Nonergodic `O(1/k)` convergence rate for primal step residuals of `eADMM-LQP`
(Section 4, lines 1400–1402). -/
theorem eadmm_nonergodic_convergence_rate {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    (hA_inj : ∀ i : Fin p, Function.Injective (Matrix.toEuclideanLin (A i)))
    (hB_inj : Function.Injective (Matrix.toEuclideanLin B))
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ConvexOn ℝ Set.univ g)
    (hgrad : ∀ y : EuclideanSpace ℝ (Fin d), HasGradientAt g (gradG y) y)
    {Lg : ℝ} (hLg : 0 ≤ Lg)
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ Lg * ‖y - yBar‖)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ γ β α τ σ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (hσ : β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ + ((3 - α) / (1 + α)) * Lg ≤ σ) :
    let D : Matrix (Fin d) (Fin d) ℝ := σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)
    (∃ wStar : VarW p n d m, IsVISol A B b f (fun y ↦ g y + h y) Set.univ wStar) →
    ∀ (iter : EAdmmLqpIterates A B b f gradG h D r μ β α τ),
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∀ k : ℕ, 1 ≤ k →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧
        (∑ i : Fin p, ‖(iter.w t).1 i - (iter.w (t - 1)).1 i‖ ^ 2) ≤ ϑ / (k : ℝ) ∧
        ‖(iter.w t).2.1 - (iter.w (t - 1)).2.1‖ ^ 2 ≤ ϑ / (k : ℝ) := by
  intro D hsol_ne iter
  let Dplus : Matrix (Fin d) (Fin d) ℝ := D + Lg • (1 : Matrix (Fin d) (Fin d) ℝ)
  obtain ⟨_, hα_lt, hat, _⟩ := mem_stepsizeRegionK_iff.mp hK
  have hσ_base := sigma_base_of_sigma_extc hLg hK hσ
  obtain ⟨cH, hcH_pos, hcH⟩ :=
    extOpH_coercive_of_sub1 hA_inj hB_inj hμ0 hμ1 hγ hβ hr_bound hα_lt hat hσ_base
  obtain ⟨ξ₁, ξ₂, ξ₃, ξ₄, hξ₁, hξ₂, hξ₃, hξ₄, hlyap, _⟩ :=
    eadmm_lyapunov_contraction_and_telescoping
      hg hgrad hLg hlip hr hμ0 hμ1 hγ hβ hr_bound hK hσ iter
  obtain ⟨wStar0, hwStar0⟩ := hsol_ne
  choose cA hcA_pos hcA using fun i ↦ injective_rect_coercive (A i) (hA_inj i)
  obtain ⟨cB, hcB_pos, hcB⟩ := injective_rect_coercive B hB_inj
  let cAmin : ℝ := by
    by_cases hp0 : p = 0
    · exact 1
    · have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hp0)
      exact Finset.univ.inf' Finset.univ_nonempty cA
  have hcAmin_pos : 0 < cAmin := by
    dsimp [cAmin]
    split_ifs with hp0
    · exact zero_lt_one
    · have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hp0)
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hcA_pos i
  have hcAmin_le : ∀ i : Fin p, cAmin ≤ cA i := fun i ↦ by
    dsimp [cAmin]
    split_ifs with hp0
    · subst hp0; exact Fin.elim0 i
    · exact Finset.inf'_le cA (Finset.mem_univ i)
  have hDplus_psd : ∀ u : EuclideanSpace ℝ (Fin d),
      0 ≤ inner ℝ u (Matrix.toEuclideanLin Dplus u) :=
    fun u ↦ dplus_psd_extc B hβ hLg hσ_base u
  have hΦ_nonneg : ∀ l, 0 ≤ eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ iter.w wStar0 l :=
    eadmmLyapFn_nonneg hcH_pos hcH hξ₃ hξ₄ hDplus_psd iter.w wStar0
  have hpsi_nn : ∀ l, 0 ≤ eadmmNonergodicPsi A B b ξ₁ ξ₂ iter.w l :=
    eadmmNonergodicPsi_nonneg hξ₁ hξ₂ iter.w
  have hstep_le : ∀ k : ℕ, 1 ≤ k →
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ iter.w wStar0 (k + 1) +
        eadmmStepDec A B b ξ₁ ξ₂ iter.w k ≤
      eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ iter.w wStar0 k :=
    fun _ hk ↦ eadmmLyapFn_step_le hlyap hwStar0 hk
  let M1 : ℝ := eadmmNonergodicPsi A B b ξ₁ ξ₂ iter.w 1 +
    eadmmLyapFn A B b D Dplus r μ β α τ ξ₃ ξ₄ iter.w wStar0 1 + 1
  let M2 : ℝ := 2 * M1 + eadmmNonergodicPsi A B b ξ₁ ξ₂ iter.w 0
  let ϑ : ℝ := max (M2 / (ξ₁ * cAmin))
    (3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁)) / cB)
  have hM2_pos : 0 < M2 := by
    have := hpsi_nn 1
    have := hΦ_nonneg 1
    have := hpsi_nn 0
    dsimp [M2, M1]
    linarith
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨ϑ, hϑ_pos, fun k hk ↦ ?_⟩
  have hsum_psi : ∑ l ∈ Finset.Icc 1 k, eadmmNonergodicPsi A B b ξ₁ ξ₂ iter.w l ≤ M1 :=
    eadmmNonergodic_sum_psi_le iter.w wStar0 hΦ_nonneg hstep_le hk
  have hsum_chi : ∑ l ∈ Finset.Icc 1 k,
      (eadmmNonergodicPsi A B b ξ₁ ξ₂ iter.w l +
        eadmmNonergodicPsi A B b ξ₁ ξ₂ iter.w (l - 1)) ≤ M2 :=
    sum_Icc_add_pred_le (eadmmNonergodicPsi A B b ξ₁ ξ₂ iter.w) hpsi_nn hk hsum_psi
  obtain ⟨t, ht1, htk, hA_sum_t, hE_t, hE_tm1⟩ :=
    eadmmNonergodic_exists_min_step hξ₁ hξ₂ iter.w hk hsum_chi
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  obtain ⟨hx_sq, hy_sq⟩ := eadmmNonergodic_primal_bounds hcA hcB hcAmin_pos hcAmin_le hcB_pos
    hξ₁ iter.w hk_pos hA_sum_t hE_t hE_tm1
  refine ⟨t, ht1, htk, ?_, ?_⟩
  · exact le_trans hx_sq (div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hk_pos))
  · exact le_trans hy_sq (div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hk_pos))

end

end Papers.arxiv_2103_16752
