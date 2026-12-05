module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03451.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Global Well-Posedness of the Delayed Lohe Hermitian Sphere System

This module establishes global uniqueness and existence of solutions for the homogeneous Lohe
Hermitian sphere (LHS) system with constant time delay (`arXiv:2101.03451v1`, Sections 1–2.1)
under standard Lean axioms:

1. **Radial cutoff Lipschitz truncation**: radial projection onto balls of radius `M > 0` in
   `HS d` yields a globally step-Lipschitz delayed vector field (`ODE.IsStepLipschitz` from
   `PaperLib.Analysis.ODE.ConstantDelay`) agreeing with `lhsRHS` on bounded trajectories.
2. **Uniqueness (`eqOn_of_isGlobalLHSSol`)**: for `0 < τ`, any two global solutions sharing the
   same initial history `φ` coincide on `[-τ, ∞)`.
3. **Global existence and uniqueness (`existsUnique_isGlobalLHSSol`)**: for `0 < τ`,
   skew-Hermitian free-flow matrices `Ω_j`, and continuous initial history `φ` on `[-τ, 0]`,
   a priori conservation of particle norms prevents finite-time escape from the cutoff ball and
   yields a unique global solution on `[-τ, ∞)`.

## Main declarations

* `eqOn_of_isGlobalLHSSol`
* `existsUnique_isGlobalLHSSol`

## Source correspondence

* `arXiv:2101.03451v1`, Sections 1–2.1 (`\eqref{A-1}`, `Lemma L2.1`, `Lemma L2.2` uniqueness
  step): `eqOn_of_isGlobalLHSSol`, `existsUnique_isGlobalLHSSol`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Function Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451

private noncomputable def radialScale (M : ℝ) {d : ℕ} (w : HS d) : ℝ :=
  if ‖w‖ ≤ M then 1 else M / ‖w‖

private noncomputable def cutoff (M : ℝ) {d : ℕ} (w : HS d) : HS d :=
  radialScale M w • w

private lemma radialScale_pos {M : ℝ} (hM : 0 < M) {d : ℕ} (w : HS d) :
    0 < radialScale M w := by
  rw [radialScale]; split_ifs with h
  · exact zero_lt_one
  · exact div_pos hM (lt_of_lt_of_le hM (not_le.mp h).le)

private lemma cutoff_eq_self_of_norm_le {M : ℝ} {d : ℕ} {w : HS d} (hw : ‖w‖ ≤ M) :
    cutoff M w = w := by simp [cutoff, radialScale, hw]

private lemma norm_cutoff_le {M : ℝ} (hM : 0 ≤ M) {d : ℕ} (w : HS d) :
    ‖cutoff M w‖ ≤ M := by
  rw [cutoff, radialScale]; split_ifs with hw
  · simpa using hw
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt hM (not_le.mp hw)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']

private lemma norm_cutoff_sub_cutoff_le_ordered {M : ℝ} (hM : 0 < M) {d : ℕ} {x y : HS d}
    (hxy : ‖x‖ ≤ ‖y‖) :
    ‖cutoff M x - cutoff M y‖ ≤ 2 * ‖x - y‖ := by
  by_cases hx : ‖x‖ ≤ M
  · rw [cutoff_eq_self_of_norm_le hx]
    by_cases hy : ‖y‖ ≤ M
    · rw [cutoff_eq_self_of_norm_le hy]; linarith [norm_nonneg (x - y)]
    · have hy_pos : 0 < ‖y‖ := lt_trans hM (not_le.mp hy)
      have hcut_y : cutoff M y - y = (M / ‖y‖ - 1) • y := by
        simp [cutoff, radialScale, hy, sub_smul]
      have hnorm_y : ‖cutoff M y - y‖ = ‖y‖ - M := by
        rw [hcut_y, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr
          ((div_le_one hy_pos).mpr (not_le.mp hy).le)), neg_sub, sub_mul, one_mul,
          div_mul_cancel₀ _ hy_pos.ne']
      have hsub : x - cutoff M y = (x - y) - (cutoff M y - y) := by abel
      have h1 := norm_sub_le (x - y) (cutoff M y - y)
      have h2 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := norm_sub_rev y x ▸ norm_sub_norm_le y x
      rw [hsub]; linarith
  · have hx_lt : M < ‖x‖ := not_le.mp hx
    have hy_lt : M < ‖y‖ := lt_of_lt_of_le hx_lt hxy
    have hy_not : ¬ ‖y‖ ≤ M := not_le.mpr hy_lt
    have hx_pos : 0 < ‖x‖ := lt_trans hM hx_lt
    have hy_pos : 0 < ‖y‖ := lt_trans hM hy_lt
    have hdecomp : cutoff M x - cutoff M y =
        (M / ‖x‖) • (x - y) + (M / ‖x‖ - M / ‖y‖) • y := by
      simp only [cutoff, radialScale, hx, hy_not, ↓reduceIte, smul_sub, sub_smul]; abel
    have h1 : ‖(M / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM.le hx_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx_pos).mpr hx_lt.le)
    have h2 : ‖(M / ‖x‖ - M / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left hM.le hx_pos hxy)),
        show (M / ‖x‖ - M / ‖y‖) * ‖y‖ = (M / ‖x‖) * (‖y‖ - ‖x‖) by
          field_simp [hx_pos.ne', hy_pos.ne']]
      calc
        (M / ‖x‖) * (‖y‖ - ‖x‖) ≤ 1 * (‖y‖ - ‖x‖) :=
          mul_le_mul_of_nonneg_right ((div_le_one hx_pos).mpr hx_lt.le) (sub_nonneg.mpr hxy)
        _ = ‖y‖ - ‖x‖ := one_mul _
        _ ≤ ‖y - x‖ := norm_sub_norm_le y x
        _ = ‖x - y‖ := norm_sub_rev y x
    rw [hdecomp]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)

private lemma norm_cutoff_sub_cutoff_le {M : ℝ} (hM : 0 < M) {d : ℕ} (x y : HS d) :
    ‖cutoff M x - cutoff M y‖ ≤ 2 * ‖x - y‖ := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact norm_cutoff_sub_cutoff_le_ordered hM hxy
  · rw [norm_sub_rev x y, norm_sub_rev (cutoff M x) (cutoff M y)]
    exact norm_cutoff_sub_cutoff_le_ordered hM hyx

private lemma lipschitzWith_cutoff {M : ℝ} (hM : 0 < M) (d : ℕ) :
    LipschitzWith 2 (cutoff M (d := d)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using norm_cutoff_sub_cutoff_le hM x y

private noncomputable def truncatedLHS (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (M : ℝ) (z zτ : Ensemble d N) : Ensemble d N :=
  lhsRHS κ₀ κ₁ a Ω (fun k ↦ cutoff M (z k)) (fun k ↦ cutoff M (zτ k))

private lemma continuous_finsetSum {ι X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_lhsRHS (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    Continuous (fun p : Ensemble d N × Ensemble d N ↦ lhsRHS κ₀ κ₁ a Ω p.1 p.2) := by
  refine continuous_pi fun j ↦ ?_
  simp only [lhsRHS_apply]
  have h1 : ∀ k : Fin N, Continuous (fun p : Ensemble d N × Ensemble d N ↦ p.1 k) :=
    fun k ↦ (continuous_apply k).comp continuous_fst
  have h2 : ∀ k : Fin N, Continuous (fun p : Ensemble d N × Ensemble d N ↦ p.2 k) :=
    fun k ↦ (continuous_apply k).comp continuous_snd
  have hΩ_cont : Continuous (fun p : Ensemble d N × Ensemble d N ↦
      (Ω j).toEuclideanLin (p.1 j)) :=
    ((Ω j).toEuclideanLin.toContinuousLinearMap.restrictScalars ℝ).continuous.comp (h1 j)
  have hs1 : Continuous (fun p : Ensemble d N × Ensemble d N ↦
      ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
        (inner ℂ (p.1 j) (p.1 j) • p.2 k - inner ℂ (p.2 k) (p.1 j) • p.1 j)) :=
    continuous_finsetSum _ _ fun k _ ↦
      (continuous_const : Continuous fun _ : Ensemble d N × Ensemble d N ↦ ((a j k : ℝ) : ℂ)).smul
        (((Continuous.inner (𝕜 := ℂ) (h1 j) (h1 j)).smul (h2 k)).sub
          ((Continuous.inner (𝕜 := ℂ) (h2 k) (h1 j)).smul (h1 j)))
  have hs2 : Continuous (fun p : Ensemble d N × Ensemble d N ↦
      ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
        (inner ℂ (p.1 j) (p.2 k) - inner ℂ (p.2 k) (p.1 j)) • p.1 j) :=
    continuous_finsetSum _ _ fun k _ ↦
      (continuous_const : Continuous fun _ : Ensemble d N × Ensemble d N ↦ ((a j k : ℝ) : ℂ)).smul
        (((Continuous.inner (𝕜 := ℂ) (h1 j) (h2 k)).sub
          (Continuous.inner (𝕜 := ℂ) (h2 k) (h1 j))).smul (h1 j))
  exact (hΩ_cont.add (hs1.const_smul (((κ₀ / (N : ℝ) : ℝ) : ℂ)))).add
    (hs2.const_smul (((κ₁ / (N : ℝ) : ℝ) : ℂ)))

private lemma norm_smul_sub_smul_le {d : ℕ} (c₁ c₂ : ℂ) (x₁ x₂ : HS d) :
    ‖c₁ • x₁ - c₂ • x₂‖ ≤ ‖c₁‖ * ‖x₁ - x₂‖ + ‖c₁ - c₂‖ * ‖x₂‖ := by
  have h : c₁ • x₁ - c₂ • x₂ = c₁ • (x₁ - x₂) + (c₁ - c₂) • x₂ := by module
  rw [h, ← norm_smul c₁ (x₁ - x₂), ← norm_smul (c₁ - c₂) x₂]
  exact norm_add_le _ _

private noncomputable def lhsLipConst (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (M : ℝ) : ℝ :=
  ((Finset.univ.sup (fun j : Fin N ↦
    ‖((Ω j).toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ‖₊) : ℝ≥0) : ℝ) +
    (|κ₀| + |κ₁|) * Matrix.entryMaxNorm (Matrix.of a) * (4 * M ^ 2)

private lemma lhsLipConst_nonneg (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (M : ℝ) :
    0 ≤ lhsLipConst κ₀ κ₁ a Ω M :=
  add_nonneg (NNReal.coe_nonneg _)
    (mul_nonneg (mul_nonneg (add_nonneg (abs_nonneg κ₀) (abs_nonneg κ₁))
      (Matrix.entryMaxNorm_nonneg (Matrix.of a))) (by positivity))

private lemma norm_lhsRHS_sub_le_of_norm_le (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) {M : ℝ} (hM : 0 ≤ M)
    {u v w : Ensemble d N} (hu : ∀ k, ‖u k‖ ≤ M) (hv : ∀ k, ‖v k‖ ≤ M)
    (hw : ∀ k, ‖w k‖ ≤ M) :
    ‖lhsRHS κ₀ κ₁ a Ω u w - lhsRHS κ₀ κ₁ a Ω v w‖ ≤
      lhsLipConst κ₀ κ₁ a Ω M * ‖u - v‖ := by
  let fΩ : Fin N → ℝ≥0 := fun j ↦
    ‖((Ω j).toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ‖₊
  let CΩ : ℝ := (Finset.univ.sup fΩ : ℝ≥0)
  have hCΩ_nonneg : 0 ≤ CΩ := NNReal.coe_nonneg _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (lhsLipConst_nonneg κ₀ κ₁ a Ω M) (norm_nonneg _))]
  intro j
  simp only [Pi.sub_apply, lhsRHS_apply]
  have huv_j : ‖u j - v j‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) j
  have h1 : ‖(Ω j).toEuclideanLin (u j) - (Ω j).toEuclideanLin (v j)‖ ≤ CΩ * ‖u - v‖ := by
    rw [← map_sub]
    have hle := (((Ω j).toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ).le_opNorm
      (u j - v j)
    have hCΩ : ‖((Ω j).toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ‖ ≤ CΩ :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fΩ) (Finset.mem_univ j))
    exact hle.trans ((mul_le_mul_of_nonneg_right hCΩ (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left huv_j hCΩ_nonneg))
  have hin_uv : ∀ x : HS d, ‖x‖ ≤ M → ‖inner ℂ (u j - v j) x‖ ≤ M * ‖u - v‖ := fun x hx ↦
    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (by
      rw [mul_comm]; exact mul_le_mul hx huv_j (norm_nonneg _) hM)
  have hin_xu : ∀ x : HS d, ‖x‖ ≤ M → ‖inner ℂ x (u j - v j)‖ ≤ M * ‖u - v‖ := fun x hx ↦
    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul hx huv_j (norm_nonneg _) hM)
  have hterm1 : ∀ k : Fin N,
      ‖((inner ℂ (u j) (u j) • w k - inner ℂ (w k) (u j) • u j) -
        (inner ℂ (v j) (v j) • w k - inner ℂ (w k) (v j) • v j))‖ ≤
        4 * M ^ 2 * ‖u - v‖ := fun k ↦ by
    have hsplit :
        (inner ℂ (u j) (u j) • w k - inner ℂ (w k) (u j) • u j) -
          (inner ℂ (v j) (v j) • w k - inner ℂ (w k) (v j) • v j) =
          (inner ℂ (u j - v j) (u j) + inner ℂ (v j) (u j - v j)) • w k -
            (inner ℂ (w k) (u j) • u j - inner ℂ (w k) (v j) • v j) := by
      simp only [inner_sub_left, inner_sub_right]; module
    rw [hsplit]
    have ha : ‖(inner ℂ (u j - v j) (u j) + inner ℂ (v j) (u j - v j)) • w k‖ ≤
        2 * M ^ 2 * ‖u - v‖ := by
      rw [norm_smul]
      have hsum_in : ‖inner ℂ (u j - v j) (u j) + inner ℂ (v j) (u j - v j)‖ ≤
          2 * M * ‖u - v‖ :=
        (norm_add_le _ _).trans (by linarith only [hin_uv (u j) (hu j), hin_xu (v j) (hv j)])
      exact (mul_le_mul hsum_in (hw k) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hb : ‖inner ℂ (w k) (u j) • u j - inner ℂ (w k) (v j) • v j‖ ≤
        2 * M ^ 2 * ‖u - v‖ := by
      refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
      have hn1 : ‖inner ℂ (w k) (u j)‖ ≤ M * M :=
        (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul (hw k) (hu j) (norm_nonneg _) hM)
      have hn2 : ‖inner ℂ (w k) (u j) - inner ℂ (w k) (v j)‖ ≤ M * ‖u - v‖ := by
        rw [← inner_sub_right]; exact hin_xu (w k) (hw k)
      exact (add_le_add (mul_le_mul hn1 huv_j (norm_nonneg _) (by positivity))
        (mul_le_mul hn2 (hv j) (norm_nonneg _) (by positivity))).trans_eq (by ring)
    exact (norm_sub_le _ _).trans (by linarith)
  have hterm2 : ∀ k : Fin N,
      ‖(inner ℂ (u j) (w k) - inner ℂ (w k) (u j)) • u j -
        (inner ℂ (v j) (w k) - inner ℂ (w k) (v j)) • v j‖ ≤
        4 * M ^ 2 * ‖u - v‖ := fun k ↦ by
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    have hn1 : ‖inner ℂ (u j) (w k) - inner ℂ (w k) (u j)‖ ≤ 2 * M * M := by
      have ha := (norm_inner_le_norm (𝕜 := ℂ) (u j) (w k)).trans
        (mul_le_mul (hu j) (hw k) (norm_nonneg _) hM)
      have hb := (norm_inner_le_norm (𝕜 := ℂ) (w k) (u j)).trans
        (mul_le_mul (hw k) (hu j) (norm_nonneg _) hM)
      exact (norm_sub_le _ _).trans (by linarith)
    have hn2 : ‖(inner ℂ (u j) (w k) - inner ℂ (w k) (u j)) -
        (inner ℂ (v j) (w k) - inner ℂ (w k) (v j))‖ ≤ 2 * M * ‖u - v‖ := by
      have heq : (inner ℂ (u j) (w k) - inner ℂ (w k) (u j)) -
          (inner ℂ (v j) (w k) - inner ℂ (w k) (v j)) =
          inner ℂ (u j - v j) (w k) - inner ℂ (w k) (u j - v j) := by
        simp only [inner_sub_left, inner_sub_right]; ring
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith [hin_uv (w k) (hw k), hin_xu (w k) (hw k)])
    exact (add_le_add (mul_le_mul hn1 huv_j (norm_nonneg _) (by positivity))
      (mul_le_mul hn2 (hv j) (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hsum_bound : ∀ κ : ℝ, ∀ g₁ g₂ : Fin N → HS d,
      (∀ k, ‖g₁ k - g₂ k‖ ≤ 4 * M ^ 2 * ‖u - v‖) →
      ‖((κ / (N : ℝ) : ℝ) : ℂ) •
        (∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) • g₁ k -
         ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) • g₂ k)‖ ≤
        |κ| * Matrix.entryMaxNorm (Matrix.of a) * (4 * M ^ 2 * ‖u - v‖) := fun κ g₁ g₂ hg ↦ by
    by_cases hN0 : N = 0
    · subst hN0
      simp only [Nat.cast_zero, div_zero, Complex.ofReal_zero, zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg κ)
        (Matrix.entryMaxNorm_nonneg (Matrix.of a))) (by positivity)
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hsub_eq : ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) • g₁ k -
          ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) • g₂ k =
          ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) • (g₁ k - g₂ k) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub]
      rw [hsub_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
      have hs_le : ‖∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) • (g₁ k - g₂ k)‖ ≤
          (N : ℝ) * Matrix.entryMaxNorm (Matrix.of a) * (4 * M ^ 2 * ‖u - v‖) := by
        calc
          ‖∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) • (g₁ k - g₂ k)‖
              ≤ ∑ k ∈ Finset.univ.erase j, ‖((a j k : ℝ) : ℂ) • (g₁ k - g₂ k)‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.univ.erase j,
                Matrix.entryMaxNorm (Matrix.of a) * (4 * M ^ 2 * ‖u - v‖) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (Matrix.abs_entry_le_entryMaxNorm (Matrix.of a) j k) (hg k)
                (norm_nonneg _) (Matrix.entryMaxNorm_nonneg (Matrix.of a))
          _ = ((Finset.univ.erase j).card : ℝ) *
                (Matrix.entryMaxNorm (Matrix.of a) * (4 * M ^ 2 * ‖u - v‖)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * (Matrix.entryMaxNorm (Matrix.of a) * (4 * M ^ 2 * ‖u - v‖)) := by
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (Matrix.entryMaxNorm_nonneg (Matrix.of a)) (by positivity))
              exact_mod_cast Finset.card_erase_le.trans_eq (Finset.card_fin N)
          _ = (N : ℝ) * Matrix.entryMaxNorm (Matrix.of a) * (4 * M ^ 2 * ‖u - v‖) := by ring
      exact (mul_le_mul_of_nonneg_left hs_le (div_nonneg (abs_nonneg κ) hN_pos.le)).trans_eq
        (by field_simp [hN_pos.ne'])
  have h2 := hsum_bound κ₀
    (fun k ↦ inner ℂ (u j) (u j) • w k - inner ℂ (w k) (u j) • u j)
    (fun k ↦ inner ℂ (v j) (v j) • w k - inner ℂ (w k) (v j) • v j) hterm1
  have h3 := hsum_bound κ₁
    (fun k ↦ (inner ℂ (u j) (w k) - inner ℂ (w k) (u j)) • u j)
    (fun k ↦ (inner ℂ (v j) (w k) - inner ℂ (w k) (v j)) • v j) hterm2
  have hdiff_eq :
      ((Ω j).toEuclideanLin (u j) +
        ((κ₀ / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase j,
          ((a j k : ℝ) : ℂ) • (inner ℂ (u j) (u j) • w k - inner ℂ (w k) (u j) • u j) +
        ((κ₁ / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase j,
          ((a j k : ℝ) : ℂ) • (inner ℂ (u j) (w k) - inner ℂ (w k) (u j)) • u j) -
      ((Ω j).toEuclideanLin (v j) +
        ((κ₀ / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase j,
          ((a j k : ℝ) : ℂ) • (inner ℂ (v j) (v j) • w k - inner ℂ (w k) (v j) • v j) +
        ((κ₁ / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase j,
          ((a j k : ℝ) : ℂ) • (inner ℂ (v j) (w k) - inner ℂ (w k) (v j)) • v j) =
      ((Ω j).toEuclideanLin (u j) - (Ω j).toEuclideanLin (v j)) +
        ((κ₀ / (N : ℝ) : ℝ) : ℂ) •
          (∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
            (inner ℂ (u j) (u j) • w k - inner ℂ (w k) (u j) • u j) -
           ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
            (inner ℂ (v j) (v j) • w k - inner ℂ (w k) (v j) • v j)) +
        ((κ₁ / (N : ℝ) : ℝ) : ℂ) •
          (∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
            (inner ℂ (u j) (w k) - inner ℂ (w k) (u j)) • u j -
           ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
            (inner ℂ (v j) (w k) - inner ℂ (w k) (v j)) • v j) := by
    simp only [smul_sub]; abel
  rw [hdiff_eq]
  calc
    ‖(Ω j).toEuclideanLin (u j) - (Ω j).toEuclideanLin (v j) +
        ((κ₀ / (N : ℝ) : ℝ) : ℂ) •
          (∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
            (inner ℂ (u j) (u j) • w k - inner ℂ (w k) (u j) • u j) -
           ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
            (inner ℂ (v j) (v j) • w k - inner ℂ (w k) (v j) • v j)) +
        ((κ₁ / (N : ℝ) : ℝ) : ℂ) •
          (∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
            (inner ℂ (u j) (w k) - inner ℂ (w k) (u j)) • u j -
           ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
            (inner ℂ (v j) (w k) - inner ℂ (w k) (v j)) • v j)‖
        ≤ ‖(Ω j).toEuclideanLin (u j) - (Ω j).toEuclideanLin (v j)‖ +
            ‖((κ₀ / (N : ℝ) : ℝ) : ℂ) •
              (∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
                (inner ℂ (u j) (u j) • w k - inner ℂ (w k) (u j) • u j) -
               ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
                (inner ℂ (v j) (v j) • w k - inner ℂ (w k) (v j) • v j))‖ +
            ‖((κ₁ / (N : ℝ) : ℝ) : ℂ) •
              (∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
                (inner ℂ (u j) (w k) - inner ℂ (w k) (u j)) • u j -
               ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) •
                (inner ℂ (v j) (w k) - inner ℂ (w k) (v j)) • v j)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ CΩ * ‖u - v‖ + |κ₀| * Matrix.entryMaxNorm (Matrix.of a) * (4 * M ^ 2 * ‖u - v‖) +
          |κ₁| * Matrix.entryMaxNorm (Matrix.of a) * (4 * M ^ 2 * ‖u - v‖) :=
      add_le_add (add_le_add h1 h2) h3
    _ = lhsLipConst κ₀ κ₁ a Ω M * ‖u - v‖ := by dsimp [lhsLipConst, CΩ, fΩ]; ring

private lemma isStepLipschitz_truncatedLHS (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) {M : ℝ} (hM : 0 < M) :
    ODE.IsStepLipschitz (fun _ : ℝ ↦ truncatedLHS κ₀ κ₁ a Ω M) := by
  rw [ODE.isStepLipschitz_iff]
  refine ODE.isStepLipschitzOn_of_lipschitz (K := 2 * lhsLipConst κ₀ κ₁ a Ω M)
    ?_ fun _ _ zτ x y ↦ ?_
  · have hcut : Continuous (fun z : Ensemble d N ↦ fun k ↦ cutoff M (z k)) :=
      continuous_pi fun k ↦ (lipschitzWith_cutoff hM d).continuous.comp (continuous_apply k)
    exact ((continuous_lhsRHS κ₀ κ₁ a Ω).comp
      ((hcut.comp (continuous_fst.comp continuous_snd)).prodMk
        (hcut.comp (continuous_snd.comp continuous_snd)))).continuousOn
  · have hK := norm_lhsRHS_sub_le_of_norm_le κ₀ κ₁ a Ω hM.le
      (u := fun k ↦ cutoff M (x k)) (v := fun k ↦ cutoff M (y k))
      (w := fun k ↦ cutoff M (zτ k))
      (fun k ↦ norm_cutoff_le hM.le (x k)) (fun k ↦ norm_cutoff_le hM.le (y k))
      (fun k ↦ norm_cutoff_le hM.le (zτ k))
    have hxy : ‖(fun k ↦ cutoff M (x k)) - (fun k ↦ cutoff M (y k))‖ ≤ 2 * ‖x - y‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦
        (norm_cutoff_sub_cutoff_le hM (x k) (y k)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) k) zero_le_two)
    exact (hK.trans (mul_le_mul_of_nonneg_left hxy
      (lhsLipConst_nonneg κ₀ κ₁ a Ω M))).trans_eq (by ring)

private lemma re_inner_truncatedLHS_eq_zero (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    {M : ℝ} (hM : 0 < M) (z zτ : Ensemble d N) (j : Fin N) :
    (inner ℂ (z j) (truncatedLHS κ₀ κ₁ a Ω M z zτ j)).re = 0 := by
  let c : ℝ := radialScale M (z j)
  have hc_pos : 0 < c := radialScale_pos hM (z j)
  have hz_eq : z j = c⁻¹ • cutoff M (z j) := by
    dsimp [cutoff, c]
    rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  rw [hz_eq, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
  have hzero := re_inner_lhsRHS_eq_zero κ₀ κ₁ a Ω hΩ
    (fun k ↦ cutoff M (z k)) (fun k ↦ cutoff M (zτ k)) j
  change (inner ℂ (cutoff M (z j))
    (lhsRHS κ₀ κ₁ a Ω (fun k ↦ cutoff M (z k)) (fun k ↦ cutoff M (zτ k)) j)).re * c⁻¹ = 0
  rw [hzero, zero_mul]

private lemma norm_sq_const_of_deriv_zero {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hcont : ContinuousOn f (Set.Ici 0))
    (hderiv : ∀ s ∈ Set.Ioi 0, HasDerivAt (fun u ↦ ‖f u‖ ^ 2) 0 s) :
    ∀ t ≥ 0, ‖f t‖ = ‖f 0‖ := by
  intro t ht
  have hcont_sq : ContinuousOn (fun u ↦ ‖f u‖ ^ 2) (Set.Ici 0) := hcont.norm.pow 2
  have hanti : AntitoneOn (fun u ↦ ‖f u‖ ^ 2) (Set.Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hcont_sq.mono Icc_subset_Ici_self)
      (fun u hu ↦ by
        rw [interior_Icc] at hu; exact (hderiv u hu.1).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Icc] at hu; rw [(hderiv u hu.1).deriv])
  have hmono : MonotoneOn (fun u ↦ ‖f u‖ ^ 2) (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (hcont_sq.mono Icc_subset_Ici_self)
      (fun u hu ↦ by
        rw [interior_Icc] at hu; exact (hderiv u hu.1).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Icc] at hu; rw [(hderiv u hu.1).deriv])
  have hsq : ‖f t‖ ^ 2 = ‖f 0‖ ^ 2 :=
    le_antisymm (hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht)
      (hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht)
  have hmul : (‖f t‖ - ‖f 0‖) * (‖f t‖ + ‖f 0‖) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h1 | h2 <;> linarith [norm_nonneg (f t), norm_nonneg (f 0)]

/-- Uniqueness of global solutions to the delayed LHS system: for `0 < τ`, any two global
solutions `z₁, z₂` sharing initial history `φ` coincide on `Set.Ici (-τ)`. -/
theorem eqOn_of_isGlobalLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → Ensemble d N)
    {τ : ℝ} (hτ : 0 < τ) {z₁ z₂ : ℝ → Ensemble d N}
    (hz₁ : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z₁) (hz₂ : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z₂) :
    Set.EqOn z₁ z₂ (Set.Ici (-τ)) := by
  intro t ht
  let T : ℝ := max t 0
  have hT : 0 ≤ T := le_max_right t 0
  have hz₁_on := (isGlobalLHSSol_def κ₀ κ₁ a Ω φ τ z₁ ▸ hz₁).isConstantDelaySolOn T
  have hz₂_on := (isGlobalLHSSol_def κ₀ κ₁ a Ω φ τ z₂ ▸ hz₂).isConstantDelaySolOn T
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hz₁_on.continuousOn
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hz₂_on.continuousOn
  let M : ℝ := max (max R₁ R₂) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcut₁ : ∀ s ∈ Set.Icc (-τ) T, ∀ k : Fin N, cutoff M (z₁ s k) = z₁ s k := fun s hs k ↦
    cutoff_eq_self_of_norm_le ((norm_le_pi_norm (z₁ s) k).trans
      ((hR₁ s hs).trans ((le_max_left R₁ R₂).trans (le_max_left _ 1))))
  have hcut₂ : ∀ s ∈ Set.Icc (-τ) T, ∀ k : Fin N, cutoff M (z₂ s k) = z₂ s k := fun s hs k ↦
    cutoff_eq_self_of_norm_le ((norm_le_pi_norm (z₂ s) k).trans
      ((hR₂ s hs).trans ((le_max_right R₁ R₂).trans (le_max_left _ 1))))
  have hsol₁ : ODE.IsConstantDelaySolOn τ T (fun _ ↦ truncatedLHS κ₀ κ₁ a Ω M) φ z₁ := by
    refine ⟨hz₁_on.eqOn, hz₁_on.continuousOn, fun s hs ↦ ?_⟩
    have hs_mem : s ∈ Set.Icc (-τ) T := ⟨by linarith [hτ, hs.1], hs.2⟩
    have hdel_mem : s - τ ∈ Set.Icc (-τ) T := ⟨by linarith [hs.1], by linarith [hτ, hs.2]⟩
    have htrunc : truncatedLHS κ₀ κ₁ a Ω M (z₁ s) (z₁ (s - τ)) =
        lhsRHS κ₀ κ₁ a Ω (z₁ s) (z₁ (s - τ)) := by
      simp only [truncatedLHS]
      congr 1 <;> funext k <;> [exact hcut₁ s hs_mem k; exact hcut₁ (s - τ) hdel_mem k]
    dsimp only; rw [htrunc]; exact hz₁_on.hasDerivWithinAt hs
  have hsol₂ : ODE.IsConstantDelaySolOn τ T (fun _ ↦ truncatedLHS κ₀ κ₁ a Ω M) φ z₂ := by
    refine ⟨hz₂_on.eqOn, hz₂_on.continuousOn, fun s hs ↦ ?_⟩
    have hs_mem : s ∈ Set.Icc (-τ) T := ⟨by linarith [hτ, hs.1], hs.2⟩
    have hdel_mem : s - τ ∈ Set.Icc (-τ) T := ⟨by linarith [hs.1], by linarith [hτ, hs.2]⟩
    have htrunc : truncatedLHS κ₀ κ₁ a Ω M (z₂ s) (z₂ (s - τ)) =
        lhsRHS κ₀ κ₁ a Ω (z₂ s) (z₂ (s - τ)) := by
      simp only [truncatedLHS]
      congr 1 <;> funext k <;> [exact hcut₂ s hs_mem k; exact hcut₂ (s - τ) hdel_mem k]
    dsimp only; rw [htrunc]; exact hz₂_on.hasDerivWithinAt hs
  exact ODE.eqOn_of_isConstantDelaySolOn hτ hT
    ((isStepLipschitz_truncatedLHS κ₀ κ₁ a Ω hM).isStepLipschitzOn (S := Set.Icc 0 T)
      Icc_subset_Ici_self)
    hsol₁ hsol₂ ⟨ht, le_max_left t 0⟩

/-- Global existence and uniqueness for the delayed LHS system: for `0 < τ`, skew-Hermitian
free-flow matrices `Ω_j`, and continuous initial history `φ` on `[-τ, 0]`, there exists a global
solution `z` to `IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z`, unique on `Set.Ici (-τ)`. -/
theorem existsUnique_isGlobalLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) {τ : ℝ} (hτ : 0 < τ) (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) :
    ∃ z : ℝ → Ensemble d N, IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z ∧
      ∀ w : ℝ → Ensemble d N, IsGlobalLHSSol κ₀ κ₁ a Ω φ τ w → Set.EqOn w z (Set.Ici (-τ)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let f := fun _ : ℝ ↦ truncatedLHS κ₀ κ₁ a Ω M
  let z : ℝ → Ensemble d N := ODE.constantDelaySol τ f φ
  have hz_sol : ODE.IsGlobalConstantDelaySol τ f φ z :=
    ODE.isGlobalConstantDelaySol_constantDelaySol hτ hφ
      (isStepLipschitz_truncatedLHS κ₀ κ₁ a Ω hM)
  have hz_norm : ∀ t ≥ 0, ∀ j : Fin N, ‖z t j‖ = ‖φ 0 j‖ := fun t ht j ↦ by
    have hcont_j := ((continuousOn_pi.mp hz_sol.continuousOn) j).mono
      (Set.Ici_subset_Ici.mpr (neg_nonpos.mpr hτ.le))
    have hderiv_sq : ∀ s ∈ Set.Ioi 0, HasDerivAt (fun u ↦ ‖z u j‖ ^ 2) 0 s := fun s hs ↦ by
      have hd := hasDerivAt_norm_sq ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin N ↦ HS d) j).hasFDerivAt.comp_hasDerivAt s (hz_sol.hasDerivAt hs))
      change HasDerivAt (fun u ↦ ‖z u j‖ ^ 2)
        (2 * (inner ℂ (z s j) (truncatedLHS κ₀ κ₁ a Ω M (z s) (z (s - τ)) j)).re) s at hd
      rwa [re_inner_truncatedLHS_eq_zero κ₀ κ₁ a Ω hΩ hM (z s) (z (s - τ)) j, mul_zero] at hd
    rw [norm_sq_const_of_deriv_zero hcont_j hderiv_sq t ht,
      congr_fun (hz_sol.apply_zero hτ.le) j]
  have hcut_all : ∀ s ∈ Set.Ici (-τ), ∀ k : Fin N, cutoff M (z s k) = z s k := fun s hs k ↦ by
    refine cutoff_eq_self_of_norm_le ?_
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [hz_sol.eqOn ⟨hs, hs0⟩]
      exact (norm_le_pi_norm (φ s) k).trans ((hR s ⟨hs, hs0⟩).trans (le_max_left R 1))
    · rw [hz_norm s hs0.le k]
      exact (norm_le_pi_norm (φ 0) k).trans
        ((hR 0 ⟨neg_nonpos.mpr hτ.le, le_rfl⟩).trans (le_max_left R 1))
  have hz_lhs : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z := by
    rw [isGlobalLHSSol_def]
    refine ⟨hz_sol.eqOn, hz_sol.continuousOn, fun t ht ↦ ?_⟩
    have ht_mem : t ∈ Set.Ici (-τ) := mem_Ici.mpr (by linarith [hτ, mem_Ioi.mp ht])
    have hdel_mem : t - τ ∈ Set.Ici (-τ) := mem_Ici.mpr (by linarith [mem_Ioi.mp ht])
    have htrunc : truncatedLHS κ₀ κ₁ a Ω M (z t) (z (t - τ)) =
        lhsRHS κ₀ κ₁ a Ω (z t) (z (t - τ)) := by
      simp only [truncatedLHS]
      congr 1 <;> funext k <;> [exact hcut_all t ht_mem k; exact hcut_all (t - τ) hdel_mem k]
    have hd := hz_sol.hasDerivAt ht
    dsimp only [f] at hd; rwa [htrunc] at hd
  exact ⟨z, hz_lhs, fun w hw ↦ eqOn_of_isGlobalLHSSol κ₀ κ₁ a Ω φ hτ hw hz_lhs⟩

end Papers.arxiv_2101_03451
