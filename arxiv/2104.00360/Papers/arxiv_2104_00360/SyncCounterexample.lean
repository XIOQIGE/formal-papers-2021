module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, "Distributed synchronous and asynchronous algorithms for semi-definite programming with
   diagonal constraints", arXiv:2104.00360, https://arxiv.org/abs/2104.00360. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00360.SyncCounterexampleModel
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Support

/-!
# Counterexample Trap, Uniform Measure, and Case-2 Refutation of `Theorem \ref{syn_theo}`

Gauss–Seidel PL contraction trap, uniform sphere-product probability measure, and formal Case-2
refutation of `Theorem \ref{syn_theo}` (`bare_jrnl.tex:820-822`) on the `m = 4, n = 10, p = 5`
instance from `Papers.arxiv_2104_00360.SyncCounterexampleModel`, under standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2104_00360.validSyncStepSize_M_ce`,
  `Papers.arxiv_2104_00360.hSM_ball_trap`.
- `Papers.arxiv_2104_00360.uniformSphereConfigMeasure`.
- `Papers.arxiv_2104_00360.syn_theo_disproof_open_ball`,
  `Papers.arxiv_2104_00360.syn_theo_disproof`,
  `Papers.arxiv_2104_00360.syn_theo_ce_hypotheses_inhabited`,
  `Papers.arxiv_2104_00360.syn_theo_literal_init_disproof`.

## Source correspondence

- `bare_jrnl.tex`:
  `Theorem \ref{syn_theo}` (`bare_jrnl.tex:820-822`), `Algorithm \ref{algo_sum}` (`DSA`).

## Formalization Notes

- Formally refutes `Theorem \ref{syn_theo}` (`bare_jrnl.tex:820-822`) under all standing and
  local hypotheses (`syn_theo_disproof`, `syn_theo_disproof_open_ball`,
  `syn_theo_literal_init_disproof`) under standard Lean axioms only; see
  `README.md#formalization-notes`.
-/

public section

open Matrix Set MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace

namespace Papers.arxiv_2104_00360

section GaussSeidelContractionAndTrap

private lemma weighted_sq_sum_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {B : ℝ} (hB : ∑ i ∈ s, w i ≤ B) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ B * ∑ i ∈ s, w i * a i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * a i)
  rw [show ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = ∑ i ∈ s, w i * a i from
      Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)],
    show ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i from
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi),
    show ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ s, w i * a i ^ 2 from
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hB
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)))

private lemma norm_tangentProj_le {p : ℕ} (v : SphereVec p) (u : EuclideanSpace ℝ (Fin p)) :
    ‖tangentProj (v : EuclideanSpace ℝ (Fin p)) u‖ ≤ ‖u‖ := by
  have hsq : ‖tangentProj (v : EuclideanSpace ℝ (Fin p)) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [tangentProj_def, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_coe_sphereVec,
      mul_one, sq_abs, real_inner_smul_right, real_inner_comm]
    nlinarith only [sq_nonneg ⟪(v : EuclideanSpace ℝ (Fin p)), u⟫_ℝ]
  nlinarith only [hsq, norm_nonneg (tangentProj (v : EuclideanSpace ℝ (Fin p)) u), norm_nonneg u]

private lemma hSM_iterate_congr_matrix {p n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM : M₁ = M₂) (θ : Fin n → ℝ)
    (h₁ : ∀ j, 0 < θ j ∧ θ j * ∑ l : Fin n with l ≠ j, |M₁ j l| < 1)
    (h₂ : ∀ j, 0 < θ j ∧ θ j * ∑ l : Fin n with l ≠ j, |M₂ j l| < 1)
    (V : SphereConfig p n) (t : ℕ) : (hSM M₁ θ h₁)^[t] V = (hSM M₂ θ h₂)^[t] V := by
  subst hM; exact congrArg (·^[t] V) (funext fun W ↦ funext fun _ ↦ Subtype.ext rfl)

theorem validSyncStepSize_M_ce {θ : Fin 10 → ℝ} (hθ : ValidSyncStepSize decomp_ce θ) :
    ∀ j : Fin 10, 0 < θ j ∧ θ j * ∑ l : Fin 10 with l ≠ j, |M_ce j l| < 1 := fun j ↦ by
  simpa only [decomp_ce_globalMatrix] using validSyncStepSize_globalRow_lt_one' hθ j

private lemma sum_lt_add_sum_gt_eq_sum_ne {n : ℕ} {α : Type*} [AddCommMonoid α]
    (j : Fin n) (f : Fin n → α) :
    (∑ l : Fin n with l < j, f l) + ∑ l : Fin n with j < l, f l =
      ∑ l : Fin n with l ≠ j, f l := by
  have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) :=
    Finset.disjoint_left.mpr fun l h1 h2 ↦ lt_asymm (Finset.mem_filter.mp h1).2
      (Finset.mem_filter.mp h2).2
  have hunion : Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) =
      Finset.univ.filter (· ≠ j) := by
    ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩
  rw [← hunion, Finset.sum_union hdisj]

private lemma gradVec_M_ce_filter_ne (V : SphereConfig 5 10) (j : Fin 10) :
    gradVec M_ce (configVecs V) j =
      ∑ l : Fin 10 with l ≠ j, M_ce j l • (V l : EuclideanSpace ℝ (Fin 5)) := by
  rw [gradVec_apply, Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlj : l = j <;> simp [hlj, M_ce_diag_zero, configVecs_apply]

private lemma grad_gs_vs_riemannian {θ : Fin 10 → ℝ} (hθ : ValidSyncStepSize decomp_ce θ)
    (V : SphereConfig 5 10) :
    let hθM := validSyncStepSize_M_ce hθ
    let V' := hSM M_ce θ hθM V
    let θmin := Finset.univ.inf' Finset.univ_nonempty θ
    ∑ j : Fin 10, ‖riemannianGrad M_ce V j‖ ^ 2 ≤ 4 * (8 / θmin ^ 2 + 72) *
      ∑ j : Fin 10, ‖(V' j : EuclideanSpace ℝ (Fin 5)) - (V j : EuclideanSpace ℝ (Fin 5))‖ ^ 2 := by
  intro hθM V' θmin
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 10)).Nonempty) θ
  have hθmin_pos : 0 < θmin := by dsimp [θmin]; rw [hj₀]; exact (hθM j₀).1
  have hθmin_le : ∀ j : Fin 10, θmin ≤ θ j := fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  let gGS : Fin 10 → EuclideanSpace ℝ (Fin 5) := fun j ↦
    ∑ l : Fin 10 with l < j, M_ce j l • (V' l : EuclideanSpace ℝ (Fin 5)) +
      ∑ l : Fin 10 with j < l, M_ce j l • (V l : EuclideanSpace ℝ (Fin 5))
  let d : Fin 10 → ℝ := fun j ↦
    ‖(V' j : EuclideanSpace ℝ (Fin 5)) - (V j : EuclideanSpace ℝ (Fin 5))‖
  have hgs_bound : ∀ j : Fin 10,
      ‖tangentProj (V j : EuclideanSpace ℝ (Fin 5)) (gGS j)‖ ≤ (2 / θmin) * d j := fun j ↦ by
    let v := (V j : EuclideanSpace ℝ (Fin 5)); let y := ‖v - θ j • gGS j‖
    have hgGS_norm : ‖gGS j‖ ≤ ∑ l : Fin 10 with l ≠ j, |M_ce j l| := by
      have hb : ∀ (p : Fin 10 → Prop) [DecidablePred p] (W : SphereConfig 5 10),
          ‖∑ l : Fin 10 with p l, M_ce j l • (W l : EuclideanSpace ℝ (Fin 5))‖ ≤
            ∑ l : Fin 10 with p l, |M_ce j l| := fun _ _ W ↦
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one])
      rw [← sum_lt_add_sum_gt_eq_sum_ne j (fun l ↦ |M_ce j l|)]
      exact (norm_add_le _ _).trans (add_le_add (hb _ V') (hb _ V))
    have hsm : ‖θ j • gGS j‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hθM j).1]
      exact (mul_le_mul_of_nonneg_left hgGS_norm (hθM j).1.le).trans_lt (hθM j).2
    have hy_pos : 0 < y := by
      have ht := norm_sub_norm_le v (θ j • gGS j); rw [norm_coe_sphereVec] at ht
      linarith only [ht, hsm]
    have hy_le : y ≤ 2 := by
      have ht := norm_sub_le v (θ j • gGS j); rw [norm_coe_sphereVec] at ht
      linarith only [ht, hsm]
    have hproj_eq : tangentProj v ((V' j : EuclideanSpace ℝ (Fin 5)) - v) =
        -(θ j / y) • tangentProj v (gGS j) := by
      rw [show (V' j : EuclideanSpace ℝ (Fin 5)) = y⁻¹ • (v - θ j • gGS j) by
        rw [coe_hSM_eq_normalizeVec, normalizeVec_def]]
      simp only [tangentProj_def, inner_sub_right, inner_smul_right, real_inner_self_sphereVec, v]
      module
    have hnorm_eq : (θ j / y) * ‖tangentProj v (gGS j)‖ ≤ d j := by
      calc _ = ‖-(θ j / y) • tangentProj v (gGS j)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (hθM j).1 hy_pos)]
        _ = ‖tangentProj v ((V' j : EuclideanSpace ℝ (Fin 5)) - v)‖ := by rw [← hproj_eq]
        _ ≤ d j := norm_tangentProj_le (V j) _
    calc ‖tangentProj v (gGS j)‖
        = (y / θ j) * ((θ j / y) * ‖tangentProj v (gGS j)‖) := by
          field_simp [(hθM j).1.ne', hy_pos.ne']
      _ ≤ (y / θ j) * d j := mul_le_mul_of_nonneg_left hnorm_eq (div_pos hy_pos (hθM j).1).le
      _ ≤ (2 / θmin) * d j := mul_le_mul_of_nonneg_right
          (div_le_div₀ (by norm_num) hy_le hθmin_pos (hθmin_le j)) (norm_nonneg _)
  have hgrad_le : ∀ j : Fin 10,
      ‖tangentProj (V j : EuclideanSpace ℝ (Fin 5)) (gradVec M_ce (configVecs V) j)‖ ≤
        (2 / θmin) * d j + ∑ l : Fin 10, M_ce j l * d l := fun j ↦ by
    have hsub : gradVec M_ce (configVecs V) j - gGS j = ∑ l : Fin 10 with l < j,
        M_ce j l • ((V l : EuclideanSpace ℝ (Fin 5)) - (V' l : EuclideanSpace ℝ (Fin 5))) := by
      rw [gradVec_M_ce_filter_ne, ← sum_lt_add_sum_gt_eq_sum_ne j
        (fun l ↦ M_ce j l • (V l : EuclideanSpace ℝ (Fin 5)))]
      simp only [gGS, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub]
    have hnorm_sub : ‖gradVec M_ce (configVecs V) j - gGS j‖ ≤ ∑ l : Fin 10, M_ce j l * d l := by
      rw [hsub]; exact (norm_sum_le _ _).trans ((Finset.sum_congr rfl fun l _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (M_ce_nonneg j l),
          norm_sub_rev]).le.trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (· < j) Finset.univ)
            fun l _ _ ↦ mul_nonneg (M_ce_nonneg j l) (norm_nonneg _)))
    have hdecomp : tangentProj (V j : EuclideanSpace ℝ (Fin 5)) (gradVec M_ce (configVecs V) j) =
        tangentProj (V j : EuclideanSpace ℝ (Fin 5)) (gGS j) +
        tangentProj (V j : EuclideanSpace ℝ (Fin 5)) (gradVec M_ce (configVecs V) j - gGS j) := by
      simp only [tangentProj_def, inner_sub_right, sub_smul]; abel
    rw [hdecomp]; exact (norm_add_le _ _).trans
      (add_le_add (hgs_bound j) ((norm_tangentProj_le (V j) _).trans hnorm_sub))
  have hM_row : ∀ j : Fin 10, ∑ l : Fin 10, M_ce j l ≤ (6 : ℝ) := fun j ↦ by
    linarith only [sum_abs_M_ce_ne_eq j, M_ce_row_sum_le j]
  have hcs_sum : ∑ j : Fin 10, (∑ l : Fin 10, M_ce j l * d l) ^ 2 ≤
      36 * ∑ l : Fin 10, d l ^ 2 := by
    calc _ ≤ ∑ j : Fin 10, 6 * ∑ l : Fin 10, M_ce j l * d l ^ 2 := Finset.sum_le_sum fun j _ ↦
          weighted_sq_sum_le Finset.univ (M_ce j) d (fun l _ ↦ M_ce_nonneg j l) (hM_row j)
      _ = 6 * ∑ l : Fin 10, (∑ j : Fin 10, M_ce l j) * d l ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun l _ ↦ by
            rw [← Finset.sum_mul]; congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by rw [M_ce_isSymm.apply j l]
      _ ≤ 36 * ∑ l : Fin 10, d l ^ 2 := by
          have hle := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦
            mul_le_mul_of_nonneg_right (hM_row l) (sq_nonneg (d l))
          rw [← Finset.mul_sum] at hle; linarith only [hle]
  calc ∑ j : Fin 10, ‖riemannianGrad M_ce V j‖ ^ 2
      = 4 * ∑ j : Fin 10,
          ‖tangentProj (V j : EuclideanSpace ℝ (Fin 5)) (gradVec M_ce (configVecs V) j)‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [riemannianGrad_def, norm_smul, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num]; ring
    _ ≤ 4 * ((8 / θmin ^ 2) * (∑ j : Fin 10, d j ^ 2) +
          2 * ∑ j : Fin 10, (∑ l : Fin 10, M_ce j l * d l) ^ 2) := by
        rw [show (8 / θmin ^ 2) * (∑ j : Fin 10, d j ^ 2) =
            ∑ j : Fin 10, 2 * ((2 / θmin) * d j) ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
        rw [Finset.mul_sum (s := Finset.univ) (a := (2 : ℝ)), ← Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hgrad_le j) 2,
          sq_nonneg ((2 / θmin) * d j - ∑ l : Fin 10, M_ce j l * d l)]
    _ ≤ 4 * (8 / θmin ^ 2 + 72) * ∑ j : Fin 10, d j ^ 2 := by linarith only [hcs_sum]

private lemma f_decrease_ge_three_sum_sq {θ : Fin 10 → ℝ} (hθ : ValidSyncStepSize decomp_ce θ)
    (V : SphereConfig 5 10) :
    let V' := hSM M_ce θ (validSyncStepSize_M_ce hθ) V
    3 * ∑ j : Fin 10,
        ‖(V' j : EuclideanSpace ℝ (Fin 5)) - (V j : EuclideanSpace ℝ (Fin 5))‖ ^ 2 ≤
      bmObjective M_ce (configVecs V) - bmObjective M_ce (configVecs V') := by
  intro V'; rw [f_decrease M_ce_isSymm M_ce_diag_zero (validSyncStepSize_M_ce hθ) V, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨hpos, hlt⟩ := validSyncStepSize_decomp_ce_lt_third hθ j
  let g := ∑ l : Fin 10 with l < j, M_ce j l • (V' l : EuclideanSpace ℝ (Fin 5)) +
    ∑ l : Fin 10 with j < l, M_ce j l • (V l : EuclideanSpace ℝ (Fin 5))
  have hcoeff : (3 : ℝ) ≤ (1 + ‖(V j : EuclideanSpace ℝ (Fin 5)) - θ j • g‖) / θ j := by
    rw [le_div_iff₀ hpos]
    linarith only [hlt, norm_nonneg ((V j : EuclideanSpace ℝ (Fin 5)) - θ j • g)]
  rw [norm_sub_rev (V' j : EuclideanSpace ℝ (Fin 5)) (V j : EuclideanSpace ℝ (Fin 5))]
  exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

private lemma norm_normalizeVec_sub_le {p : ℕ} (v : SphereVec p) (θ : ℝ)
    (hθ : 0 < θ ∧ θ < (1 / 3 : ℝ)) (g : EuclideanSpace ℝ (Fin p))
    (hg : ⟪(v : EuclideanSpace ℝ (Fin p)), g⟫_ℝ ≤ 0) :
    ‖normalizeVec ((v : EuclideanSpace ℝ (Fin p)) - θ • g) -
        (v : EuclideanSpace ℝ (Fin p))‖ ≤ ‖tangentProj (v : EuclideanSpace ℝ (Fin p)) g‖ := by
  let vv := (v : EuclideanSpace ℝ (Fin p)); let c := 1 - θ * ⟪vv, g⟫_ℝ
  let w := tangentProj vv g; let y := ‖vv - θ • g‖
  have hc_ge : 1 ≤ c := by nlinarith only [hθ.1, hg]
  have hw_perp : ⟪vv, w⟫_ℝ = 0 := inner_tangentProj g
  have hu_eq : vv - θ • g = c • vv - θ • w := by simp only [c, w, tangentProj_def]; module
  have hy_sq : y ^ 2 = c ^ 2 + (θ * ‖w‖) ^ 2 := by
    change ‖vv - θ • g‖ ^ 2 = _
    rw [hu_eq, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le zero_lt_one hc_ge), abs_of_pos hθ.1, norm_coe_sphereVec, mul_one,
      inner_smul_left, inner_smul_right, hw_perp, mul_zero, mul_zero, mul_zero, sub_zero]
  have hc_le_y : c ≤ y := by
    nlinarith only [hy_sq, hc_ge, norm_nonneg (vv - θ • g), sq_nonneg (θ * ‖w‖)]
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (hc_ge.trans hc_le_y)
  have hy_le : y ≤ c + θ * ‖w‖ := by
    nlinarith only [hy_sq, hc_ge, norm_nonneg (vv - θ • g), mul_nonneg hθ.1.le (norm_nonneg w)]
  have hsub : normalizeVec (vv - θ • g) - vv = y⁻¹ • ((c - y) • vv - θ • w) := by
    rw [normalizeVec_def]; change y⁻¹ • (vv - θ • g) - vv = _; rw [hu_eq]
    nth_rw 2 [← one_smul ℝ vv]; rw [← inv_mul_cancel₀ hy_pos.ne', mul_smul]; module
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos)]
  have htri : ‖(c - y) • vv - θ • w‖ ≤ 2 * θ * ‖w‖ := (norm_sub_le _ _).trans (by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_coe_sphereVec, mul_one,
      abs_of_nonpos (sub_nonpos.mpr hc_le_y), abs_of_pos hθ.1]; linarith only [hy_le])
  exact (mul_le_mul (inv_le_one_of_one_le₀ (hc_ge.trans hc_le_y)) htri (norm_nonneg _)
    zero_le_one).trans (by nlinarith only [hθ.2, norm_nonneg w])

private lemma hSM_step_norm_le {θ : Fin 10 → ℝ} (hθ : ValidSyncStepSize decomp_ce θ)
    {V : SphereConfig 5 10}
    (hS : (7 : ℝ) ^ 10 * Real.sqrt (∑ k : Fin 5, ‖pairSum V k‖ ^ 2) ≤ 1) (j : Fin 10) :
    let V' := hSM M_ce θ (validSyncStepSize_M_ce hθ) V
    ‖(V' j : EuclideanSpace ℝ (Fin 5)) - (V j : EuclideanSpace ℝ (Fin 5))‖ ≤
      (7 : ℝ) ^ 10 * Real.sqrt (∑ k : Fin 5, ‖pairSum V k‖ ^ 2) := by
  intro V'; let S := Real.sqrt (∑ k : Fin 5, ‖pairSum V k‖ ^ 2)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hG_bd : ∀ k : Fin 5, ‖∑ m : Fin 5, A_ce k m • pairSum V m‖ ≤ 3 * S := fun k ↦ by
    have h1 : ‖∑ m : Fin 5, A_ce k m • pairSum V m‖ ≤ ∑ m : Fin 5, A_ce k m * ‖pairSum V m‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (A_ce_nonneg k m)])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A_ce k) (fun m ↦ ‖pairSum V m‖)
    have hsq : ‖∑ m : Fin 5, A_ce k m • pairSum V m‖ ^ 2 ≤ (3 * S) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2, hcs, A_ce_row_sq_sum_le k,
        Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦ sq_nonneg ‖pairSum V m‖]
    exact le_of_sq_le_sq hsq (by positivity)
  have hcoord : ∀ (k : ℕ) (l : Fin 10), l.val < k →
      ‖(V' l : EuclideanSpace ℝ (Fin 5)) - (V l : EuclideanSpace ℝ (Fin 5))‖ ≤
        (7 : ℝ) ^ (l.val + 1) * S := by
    intro k; induction k with
    | zero => intro l hl; omega
    | succ k ih =>
      intro l hl; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hlt | _
      · exact ih l hlt
      · rw [coe_hSM_eq_normalizeVec]
        let gGS := ∑ q : Fin 10 with q < l, M_ce l q • (V' q : EuclideanSpace ℝ (Fin 5)) +
          ∑ q : Fin 10 with l < q, M_ce l q • (V q : EuclideanSpace ℝ (Fin 5))
        let u := ∑ m : Fin 5, A_ce (pairIdx l) m • pairSum V m
        let rem := u + (gGS - gradVec M_ce (configVecs V) l)
        let C_tail : ℝ := if l.val = 0 then 0 else 6 * (7 : ℝ) ^ l.val
        have htail : ‖gGS - gradVec M_ce (configVecs V) l‖ ≤ C_tail * S := by
          have hdiff_g : gGS - gradVec M_ce (configVecs V) l = ∑ q : Fin 10 with q < l, M_ce l q •
              ((V' q : EuclideanSpace ℝ (Fin 5)) - (V q : EuclideanSpace ℝ (Fin 5))) := by
            rw [gradVec_M_ce_filter_ne, ← sum_lt_add_sum_gt_eq_sum_ne l
              (fun q ↦ M_ce l q • (V q : EuclideanSpace ℝ (Fin 5)))]
            simp only [gGS, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub]
          rw [hdiff_g]; by_cases hl0 : l.val = 0
          · have hlt_e : (Finset.univ.filter (· < l)) = ∅ := Finset.filter_eq_empty_iff.mpr
              fun q _ hq ↦ by have : q.val < l.val := hq; omega
            simp [C_tail, hl0, hlt_e]
          · simp only [C_tail, hl0, ↓reduceIte]
            have hrow : ∑ q : Fin 10 with q < l, M_ce l q ≤ 6 := by
              have hsub := Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset (· < l) Finset.univ) (fun (q : Fin 10) _ _ ↦ M_ce_nonneg l q)
              linarith only [hsub, sum_abs_M_ce_ne_eq l, M_ce_row_sum_le l]
            calc _ ≤ ∑ q : Fin 10 with q < l, M_ce l q * ‖(V' q : EuclideanSpace ℝ (Fin 5)) -
                    (V q : EuclideanSpace ℝ (Fin 5))‖ :=
                  (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun q _ ↦ by
                    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (M_ce_nonneg l q)])
              _ ≤ ∑ q : Fin 10 with q < l, M_ce l q * ((7 : ℝ) ^ l.val * S) :=
                  Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
                    ((ih q (by have := (Finset.mem_filter.mp hq).2; omega)).trans
                      (mul_le_mul_of_nonneg_right
                        (pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hq).2) hS_nn))
                    (M_ce_nonneg l q)
              _ = (∑ q : Fin 10 with q < l, M_ce l q) * ((7 : ℝ) ^ l.val * S) :=
                  (Finset.sum_mul _ _ _).symm
              _ ≤ 6 * (7 : ℝ) ^ l.val * S :=
                  (mul_le_mul_of_nonneg_right hrow (by positivity)).trans_eq (by ring)
        have hrem_eq : gGS = rem - (17 / 10 : ℝ) • (V l : EuclideanSpace ℝ (Fin 5)) := by
          dsimp only [rem]; rw [gradVec_M_ce_eq]; change gGS = (u + (gGS - (u - _))) - _; abel
        have hrem_norm : ‖rem‖ ≤ (3 + C_tail) * S :=
          (norm_add_le _ _).trans ((add_le_add (hG_bd (pairIdx l)) htail).trans_eq (by ring))
        have hC_le : 3 + C_tail ≤ (7 : ℝ) ^ (l.val + 1) := by
          by_cases hl0 : l.val = 0
          · simp only [C_tail, hl0, ↓reduceIte, add_zero]; norm_num
          · simp only [C_tail, hl0, ↓reduceIte]
            have h1 : (7 : ℝ) ^ 1 ≤ (7 : ℝ) ^ l.val := pow_le_pow_right₀ (by norm_num) (by omega)
            rw [pow_succ]; linarith only [h1, show (7 : ℝ) ^ 1 = 7 by norm_num]
        have hinner_le : ⟪(V l : EuclideanSpace ℝ (Fin 5)), gGS⟫_ℝ ≤ 0 := by
          rw [hrem_eq, inner_sub_right, inner_smul_right, real_inner_self_sphereVec, mul_one]
          have h1 := (real_inner_le_norm (V l : EuclideanSpace ℝ (Fin 5)) rem).trans_eq
            (by rw [norm_coe_sphereVec, one_mul])
          have hbd := (mul_le_mul_of_nonneg_right
            (hC_le.trans (pow_le_pow_right₀ (by norm_num) l.isLt)) hS_nn).trans hS
          linarith only [h1, hrem_norm, hbd]
        have hproj := norm_tangentProj_le (V l) rem
        rw [show tangentProj (V l : EuclideanSpace ℝ (Fin 5)) rem =
          tangentProj (V l : EuclideanSpace ℝ (Fin 5)) gGS by rw [hrem_eq, tangentProj_sub_smul]]
          at hproj
        exact (norm_normalizeVec_sub_le (V l) (θ l) (validSyncStepSize_decomp_ce_lt_third hθ l)
          gGS hinner_le).trans (hproj.trans (hrem_norm.trans
            (mul_le_mul_of_nonneg_right hC_le hS_nn)))
  exact (hcoord 10 j j.isLt).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) j.isLt) hS_nn)

private lemma dist_config_lt_iff {V W : SphereConfig 5 10} {r : ℝ} (hr : 0 < r) :
    dist V W < r ↔ ∀ j : Fin 10,
      ‖(V j : EuclideanSpace ℝ (Fin 5)) - (W j : EuclideanSpace ℝ (Fin 5))‖ < r := by
  rw [dist_pi_lt_iff hr]; exact forall_congr' fun j ↦ by rw [Subtype.dist_eq, dist_eq_norm]

private lemma dist_config_le_iff {V W : SphereConfig 5 10} {r : ℝ} (hr : 0 ≤ r) :
    dist V W ≤ r ↔ ∀ j : Fin 10,
      ‖(V j : EuclideanSpace ℝ (Fin 5)) - (W j : EuclideanSpace ℝ (Fin 5))‖ ≤ r := by
  rw [dist_pi_le_iff hr]; exact forall_congr' fun j ↦ by rw [Subtype.dist_eq, dist_eq_norm]

private lemma ball_obj_nonneg {V : SphereConfig 5 10}
    (hV : ∀ j : Fin 10, ‖(V j : EuclideanSpace ℝ (Fin 5)) -
      (V_star_ce j : EuclideanSpace ℝ (Fin 5))‖ ≤ (1 / 1000 : ℝ)) :
    0 ≤ bmObjective M_ce (configVecs V) + 17 ∧
      ∑ k : Fin 5, ‖pairSum V k‖ ^ 2 ≤ 25 * (bmObjective M_ce (configVecs V) + 17) := by
  have hlo := bmObjective_M_ce_lower_of_ball hV
  have hS : 0 ≤ ∑ k : Fin 5, ‖pairSum V k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨by linarith only [hlo, hS], by linarith only [hlo]⟩

/-- Open-ball trap and geometric PL decay around `V_star_ce` for any `ValidSyncStepSize`. -/
theorem hSM_ball_trap {θ : Fin 10 → ℝ} (hθ : ValidSyncStepSize decomp_ce θ) :
    let θmin := Finset.univ.inf' Finset.univ_nonempty θ
    let γ := (3 : ℝ) / (4 * 370 * (8 / θmin ^ 2 + 72))
    let ρ := 1 - γ
    ∃ δ₀ > (0 : ℝ), 0 < ρ ∧ ρ < 1 ∧
      ∀ V₀ ∈ Metric.ball V_star_ce δ₀,
        let Vt := fun t ↦ (hSM M_ce θ (validSyncStepSize_M_ce hθ))^[t] V₀
        (∀ t : ℕ,
          Vt t ∈ Metric.ball V_star_ce (1 / 2000 : ℝ) ∧
          (-17 : ℝ) ≤ bmObjective M_ce (configVecs (Vt t)) ∧
          bmObjective M_ce (configVecs (Vt (t + 1))) + 17 ≤
            ρ * (bmObjective M_ce (configVecs (Vt t)) + 17) ∧
          dist (Vt t) (Vt (t + 1)) ≤
            (Real.sqrt ρ) ^ t * ((1 - Real.sqrt ρ) * (1 / 4000 : ℝ))) ∧
        Summable (fun t ↦ dist (Vt t) (Vt (t + 1))) ∧
        ∑' t : ℕ, dist (Vt t) (Vt (t + 1)) < (1 / 2000 : ℝ) := by
  intro θmin γ ρ
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 10)).Nonempty) θ
  have hθmin_pos : 0 < θmin := by dsimp [θmin]; rw [hj₀]; exact (validSyncStepSize_M_ce hθ j₀).1
  have hθmin_lt : θmin < (1 / 3 : ℝ) := (Finset.inf'_le θ (Finset.mem_univ (0 : Fin 10))).trans_lt
    (validSyncStepSize_decomp_ce_lt_third hθ 0).2
  have hdenom_pos : 0 < 4 * 370 * (8 / θmin ^ 2 + 72) := by positivity
  have hdenom_gt : (3 : ℝ) < 4 * 370 * (8 / θmin ^ 2 + 72) := by
    have h1 : (72 : ℝ) < 8 / θmin ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hθmin_pos)]; nlinarith only [hθmin_pos, hθmin_lt]
    linarith only [h1]
  have hγ_pos : 0 < γ := div_pos (by norm_num) hdenom_pos
  have hγ_lt : γ < 1 := (div_lt_one hdenom_pos).mpr hdenom_gt
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith only [hγ_pos, hγ_lt]
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith only [hγ_pos, hγ_lt]
  have hr_nn : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  have hr_lt : Real.sqrt ρ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hρ_lt
  let δ₀ : ℝ := min (1 / 4000 : ℝ) (min (1 / (2001 * 45 * (7 : ℝ) ^ 10)) (γ / 40000))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨δ₀, hδ₀_pos, hρ_pos, hρ_lt, fun V₀ hV₀ ↦ ?_⟩; intro Vt
  let F : SphereConfig 5 10 → ℝ := fun V ↦ bmObjective M_ce (configVecs V) + 17
  have hδ₀_1 : δ₀ ≤ 1 / 4000 := min_le_left _ _
  have hδ₀_2 : δ₀ ≤ 1 / (2001 * 45 * (7 : ℝ) ^ 10) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_3 : δ₀ ≤ γ / 40000 := (min_le_right _ _).trans (min_le_right _ _)
  have hV₀_ball : ∀ j : Fin 10,
      ‖(V₀ j : EuclideanSpace ℝ (Fin 5)) - (V_star_ce j : EuclideanSpace ℝ (Fin 5))‖ < δ₀ :=
    (dist_config_lt_iff hδ₀_pos).mp (Metric.mem_ball.mp hV₀)
  have hV₀_obj : F V₀ ≤ 74 * δ₀ ^ 2 := by
    have hk : ∀ k : Fin 5, ‖pairSum V₀ k‖ ≤ 2 * δ₀ := fun k ↦ by
      have ha := (hV₀_ball (evenFin k)).le; have hb := (hV₀_ball (oddFin k)).le
      rw [V_star_ce_even] at ha; rw [V_star_ce_odd, sub_neg_eq_add] at hb
      rw [pairSum_def, show (V₀ (evenFin k) : EuclideanSpace ℝ (Fin 5)) +
          (V₀ (oddFin k) : EuclideanSpace ℝ (Fin 5)) =
          ((V₀ (evenFin k) : EuclideanSpace ℝ (Fin 5)) - eVec k) +
          ((V₀ (oddFin k) : EuclideanSpace ℝ (Fin 5)) + eVec k) by abel]
      exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
    have hS0 : ∑ k : Fin 5, ‖pairSum V₀ k‖ ^ 2 ≤ 20 * δ₀ ^ 2 := (Finset.sum_le_sum
      (g := fun _ ↦ (2 * δ₀) ^ 2) fun k _ ↦ by
        nlinarith only [hk k, norm_nonneg (pairSum V₀ k)]).trans_eq (by simp; ring)
    dsimp only [F]; linarith only [bmObjective_M_ce_add_17_le V₀, hS0]
  have hV₀_nn : 0 ≤ F V₀ :=
    (ball_obj_nonneg fun j ↦ (hV₀_ball j).le.trans (hδ₀_1.trans (by norm_num))).1
  have hstep_from : ∀ t : ℕ, dist (Vt t) V₀ ≤ (1 - (Real.sqrt ρ) ^ t) * (1 / 4000 : ℝ) →
      F (Vt t) ≤ ρ ^ t * F V₀ →
      dist (Vt (t + 1)) V₀ ≤ (1 - (Real.sqrt ρ) ^ (t + 1)) * (1 / 4000 : ℝ) ∧
      F (Vt (t + 1)) ≤ ρ ^ (t + 1) * F V₀ ∧ 0 ≤ F (Vt (t + 1)) ∧ F (Vt (t + 1)) ≤ ρ * F (Vt t) ∧
      dist (Vt t) (Vt (t + 1)) ≤ (Real.sqrt ρ) ^ t * ((1 - Real.sqrt ρ) * (1 / 4000 : ℝ)) := by
    intro t hdist_t hobj_t
    have hVt_star : dist (Vt t) V_star_ce < (1 / 2000 : ℝ) := by
      linarith only [dist_triangle (Vt t) V₀ V_star_ce, Metric.mem_ball.mp hV₀,
        pow_nonneg hr_nn t, hdist_t, hδ₀_1]
    have hVt_ball : ∀ j : Fin 10, ‖(Vt t j : EuclideanSpace ℝ (Fin 5)) -
        (V_star_ce j : EuclideanSpace ℝ (Fin 5))‖ ≤ (1 / 1000 : ℝ) :=
      fun j ↦ ((dist_config_lt_iff (by norm_num)).mp hVt_star j).le.trans (by norm_num)
    have hS_le : Real.sqrt (∑ k : Fin 5, ‖pairSum (Vt t) k‖ ^ 2) ≤ 45 * δ₀ := by
      have h2 : F (Vt t) ≤ 74 * δ₀ ^ 2 := hobj_t.trans
        ((mul_le_mul_of_nonneg_left hV₀_obj (pow_nonneg hρ_pos.le t)).trans
          (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hρ_pos.le hρ_lt.le)))
      exact Real.sqrt_le_iff.mpr
        ⟨by positivity, by nlinarith only [(ball_obj_nonneg hVt_ball).2, h2, sq_nonneg δ₀]⟩
    have hS_bd : (7 : ℝ) ^ 10 * Real.sqrt (∑ k : Fin 5, ‖pairSum (Vt t) k‖ ^ 2) ≤ 1 / 2001 :=
      (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans (by
        rw [show (7 : ℝ) ^ 10 * (45 * δ₀) = (45 * (7 : ℝ) ^ 10) * δ₀ by ring]
        exact (mul_le_mul_of_nonneg_left hδ₀_2 (by positivity)).trans (by field_simp; norm_num))
    have hVt1_eq : Vt (t + 1) = hSM M_ce θ (validSyncStepSize_M_ce hθ) (Vt t) := by
      simp [Vt, Function.iterate_succ_apply']
    have hstep_dist : dist (Vt (t + 1)) (Vt t) < (1 / 2000 : ℝ) := by
      rw [dist_config_lt_iff (by norm_num)]; intro j; rw [hVt1_eq]
      exact (hSM_step_norm_le hθ (hS_bd.trans (by norm_num)) j).trans_lt
        (hS_bd.trans_lt (by norm_num))
    have hnn_t1 : 0 ≤ F (Vt (t + 1)) := by
      have htri : dist (Vt (t + 1)) V_star_ce < (1 / 1000 : ℝ) := by
        linarith only [dist_triangle (Vt (t + 1)) (Vt t) V_star_ce, hstep_dist,
          Metric.mem_ball.mp hVt_star]
      exact (ball_obj_nonneg fun j ↦ ((dist_config_lt_iff (by norm_num)).mp htri j).le).1
    have hpl := pl_inequality_ball hVt_ball
    have hgs := grad_gs_vs_riemannian hθ (Vt t)
    have hdec := f_decrease_ge_three_sum_sq hθ (Vt t)
    dsimp only at hgs hdec; rw [← hVt1_eq] at hgs hdec
    rw [show Finset.univ.inf' Finset.univ_nonempty θ = θmin from rfl] at hgs
    have hdecay_step : F (Vt t) - F (Vt (t + 1)) ≥ γ * F (Vt t) := by
      have hmul : (1 / 370 : ℝ) * F (Vt t) ≤
          (4 * (8 / θmin ^ 2 + 72) / 3) * (F (Vt t) - F (Vt (t + 1))) := by
        have hdec' := mul_le_mul_of_nonneg_left hdec
          (by positivity : (0 : ℝ) ≤ 4 * (8 / θmin ^ 2 + 72) / 3)
        dsimp only [F]
        linarith only [hpl.trans hgs, hdec']
      have hprod := mul_le_mul_of_nonneg_left hmul hγ_pos.le
      have hγid : γ * (4 * (8 / θmin ^ 2 + 72) / 3) = 1 / 370 := by
        dsimp only [γ]; field_simp [hdenom_pos.ne']
      calc γ * F (Vt t)
          = 370 * (γ * ((1 / 370 : ℝ) * F (Vt t))) := by ring
        _ ≤ 370 * (γ * ((4 * (8 / θmin ^ 2 + 72) / 3) * (F (Vt t) - F (Vt (t + 1))))) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 370 * ((γ * (4 * (8 / θmin ^ 2 + 72) / 3)) * (F (Vt t) - F (Vt (t + 1)))) := by ring
        _ = F (Vt t) - F (Vt (t + 1)) := by rw [hγid]; ring
    have hstep_obj : F (Vt (t + 1)) ≤ ρ * F (Vt t) := by dsimp only [ρ]; linarith only [hdecay_step]
    have hobj_t1 : F (Vt (t + 1)) ≤ ρ ^ (t + 1) * F V₀ :=
      hstep_obj.trans ((mul_le_mul_of_nonneg_left hobj_t hρ_pos.le).trans_eq
        (by rw [pow_succ']; ring))
    have hstep_geom : dist (Vt (t + 1)) (Vt t) ≤
        (Real.sqrt ρ) ^ t * ((1 - Real.sqrt ρ) * (1 / 4000 : ℝ)) := by
      have hsum_sq : ∑ j : Fin 10, ‖(Vt (t + 1) j : EuclideanSpace ℝ (Fin 5)) -
          (Vt t j : EuclideanSpace ℝ (Fin 5))‖ ^ 2 ≤ F (Vt t) / 3 := by
        dsimp only [F] at hnn_t1 ⊢; linarith only [hdec, hnn_t1]
      have h1m_sq : γ / 2 ≤ 1 - Real.sqrt ρ := by
        have hsq : (1 - Real.sqrt ρ) * (1 + Real.sqrt ρ) = γ := by
          dsimp only [ρ]; nlinarith only [Real.sq_sqrt hρ_pos.le]
        nlinarith only [hsq, hr_lt, hr_nn]
      have hpow_sqrt : ((Real.sqrt ρ) ^ t) ^ 2 = ρ ^ t := by
        rw [← pow_mul, mul_comm t 2, pow_mul, Real.sq_sqrt hρ_pos.le]
      have hsr_nn : 0 ≤ (Real.sqrt ρ) ^ t * ((1 - Real.sqrt ρ) * (1 / 4000 : ℝ)) :=
        mul_nonneg (pow_nonneg hr_nn t)
          (mul_nonneg (by linarith only [hγ_pos, h1m_sq]) (by norm_num))
      rw [dist_config_le_iff hsr_nn]; intro j
      have h1 : ρ ^ t * (74 * δ₀ ^ 2) / 3 ≤ ((Real.sqrt ρ) ^ t) ^ 2 * (5 * δ₀) ^ 2 := by
        have hnn : 0 ≤ ρ ^ t * δ₀ ^ 2 := mul_nonneg (pow_nonneg hρ_pos.le t) (sq_nonneg δ₀)
        rw [hpow_sqrt]; linarith only [hnn]
      have h5d : 5 * δ₀ ≤ (1 - Real.sqrt ρ) * (1 / 4000 : ℝ) := by
        linarith only [hδ₀_3, h1m_sq]
      have h5d_sq : (5 * δ₀) ^ 2 ≤ ((1 - Real.sqrt ρ) * (1 / 4000 : ℝ)) ^ 2 := by
        nlinarith only [h5d, hδ₀_pos]
      have h2 : ((Real.sqrt ρ) ^ t) ^ 2 * (5 * δ₀) ^ 2 ≤
          ((Real.sqrt ρ) ^ t * ((1 - Real.sqrt ρ) * (1 / 4000 : ℝ))) ^ 2 := by
        rw [mul_pow ((Real.sqrt ρ) ^ t)]
        exact mul_le_mul_of_nonneg_left h5d_sq (sq_nonneg _)
      exact le_of_sq_le_sq (((Finset.single_le_sum (fun (_ : Fin 10) _ ↦ sq_nonneg _)
        (Finset.mem_univ j)).trans hsum_sq).trans (by
          linarith only [hobj_t.trans (mul_le_mul_of_nonneg_left hV₀_obj (pow_nonneg hρ_pos.le t)),
            h1, h2])) hsr_nn
    have hdist_t1 : dist (Vt (t + 1)) V₀ ≤ (1 - (Real.sqrt ρ) ^ (t + 1)) * (1 / 4000 : ℝ) :=
      (dist_triangle _ (Vt t) V₀).trans
        ((add_le_add hstep_geom hdist_t).trans_eq (by rw [pow_succ]; ring))
    exact ⟨hdist_t1, hobj_t1, hnn_t1, hstep_obj, by simpa only [dist_comm] using hstep_geom⟩
  have hinv : ∀ t : ℕ, dist (Vt t) V₀ ≤ (1 - (Real.sqrt ρ) ^ t) * (1 / 4000 : ℝ) ∧
      F (Vt t) ≤ ρ ^ t * F V₀ ∧ 0 ≤ F (Vt t) := fun t ↦ by
    induction t with
    | zero => simp only [Vt, Function.iterate_zero, id_eq, dist_self, pow_zero, sub_self,
        zero_mul, le_refl, one_mul, hV₀_nn, and_self]
    | succ t ih => have hs := hstep_from t ih.1 ih.2.1; exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hstep : ∀ t : ℕ, Vt t ∈ Metric.ball V_star_ce (1 / 2000 : ℝ) ∧
      (-17 : ℝ) ≤ bmObjective M_ce (configVecs (Vt t)) ∧ F (Vt (t + 1)) ≤ ρ * F (Vt t) ∧
      dist (Vt t) (Vt (t + 1)) ≤ (Real.sqrt ρ) ^ t * ((1 - Real.sqrt ρ) * (1 / 4000 : ℝ)) :=
    fun t ↦ by
      have ht := hinv t; have hs := hstep_from t ht.1 ht.2.1
      refine ⟨?_, by dsimp only [F] at ht; linarith only [ht.2.2], hs.2.2.2.1, hs.2.2.2.2⟩
      rw [Metric.mem_ball]; linarith only [dist_triangle (Vt t) V₀ V_star_ce,
        Metric.mem_ball.mp hV₀, pow_nonneg hr_nn t, ht.1, hδ₀_1]
  have hgs : Summable fun t : ℕ ↦ (Real.sqrt ρ) ^ t * ((1 - Real.sqrt ρ) * (1 / 4000 : ℝ)) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_right _
  have hsumm : Summable fun t : ℕ ↦ dist (Vt t) (Vt (t + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun t ↦ (hstep t).2.2.2) hgs
  exact ⟨hstep, hsumm, (hsumm.tsum_le_tsum (fun t ↦ (hstep t).2.2.2) hgs).trans_lt (by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr_nn hr_lt,
      inv_mul_cancel_left₀ (sub_ne_zero.mpr hr_lt.ne')]; norm_num)⟩

end GaussSeidelContractionAndTrap

section UniformConfigMeasure

/-- Product uniform probability measure on `SphereConfig (p' + 1) n = Fin n → SphereVec (p' + 1)`.
-/
noncomputable def uniformSphereConfigMeasure (p' n : ℕ) : Measure (SphereConfig (p' + 1) n) :=
  Measure.pi fun _ ↦ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (p' + 1)))

theorem uniformSphereConfigMeasure_def (p' n : ℕ) :
    uniformSphereConfigMeasure p' n = Measure.pi fun _ ↦
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (p' + 1))) := by rfl

instance isProbabilityMeasure_uniformSphereConfigMeasure (p' n : ℕ) :
    IsProbabilityMeasure (uniformSphereConfigMeasure p' n) := by
  rw [uniformSphereConfigMeasure_def]; infer_instance

@[simp]
theorem support_uniformSphereConfigMeasure (p' n : ℕ) :
    (uniformSphereConfigMeasure p' n).support = Set.univ := by
  rw [uniformSphereConfigMeasure_def, Measure.support_pi]
  simp only [TauCeti.Probability.support_uniformSphereMeasure, Set.pi_univ]

instance isOpenPosMeasure_uniformSphereConfigMeasure (p' n : ℕ) :
    IsOpenPosMeasure (uniformSphereConfigMeasure p' n) where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    have hsup : x ∈ (uniformSphereConfigMeasure p' n).support := by
      rw [support_uniformSphereConfigMeasure]; trivial
    exact ((Measure.mem_support_iff_forall x).mp hsup U (hU.mem_nhds hx)).ne'

end UniformConfigMeasure

section Disproofs

open scoped Topology

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    have hsum : (fun x ↦ ∑ c ∈ insert b s, f c x) = fun x ↦ f b x + ∑ c ∈ s, f c x := by
      ext x; exact Finset.sum_insert hbs
    rw [hsum]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma bmObjective_M_ce_continuous :
    Continuous (fun W : Fin 10 → EuclideanSpace ℝ (Fin 5) ↦ bmObjective M_ce W) := by
  simp_rw [bmObjective_def]
  exact continuous_sum_finset _ _ fun j _ ↦ continuous_sum_finset _ _ fun l _ ↦
    continuous_const.mul ((continuous_apply j).inner (continuous_apply l))

private lemma dsa_no_global_conv {θ : Fin 10 → ℝ} (hθ : ValidSyncStepSize decomp_ce θ)
    {V₀ : SphereConfig 5 10} {Vloc₀ : Fin 4 → Fin 10 → EuclideanSpace ℝ (Fin 5)}
    (hagree : ∀ i : Fin 4, ∀ j ∈ decomp_ce.J i, Vloc₀ i j = (V₀ j : EuclideanSpace ℝ (Fin 5)))
    (hlb : ∀ t : ℕ, (-17 : ℝ) ≤
      bmObjective M_ce (configVecs ((hSM M_ce θ (validSyncStepSize_M_ce hθ))^[t] V₀))) :
    (∀ t : ℕ, (-17 : ℝ) ≤
      ∑ i : Fin 4, localObjective decomp_ce i (((dsaStep decomp_ce θ)^[t] Vloc₀) i)) ∧
    ∀ Vopt : SphereConfig 5 10,
      IsMinOn (fun V ↦ bmObjective M_ce (configVecs V)) Set.univ Vopt →
      (¬ Filter.Tendsto
        (fun t ↦ ∑ i : Fin 4,
          localObjective decomp_ce i (((dsaStep decomp_ce θ)^[t] Vloc₀) i))
        Filter.atTop (𝓝 (bmObjective M_ce (configVecs Vopt)))) ∧
      (¬ ∀ i : Fin 4, ∀ j ∈ decomp_ce.J i,
        Filter.Tendsto (fun t ↦ ((dsaStep decomp_ce θ)^[t] Vloc₀) i j)
          Filter.atTop (𝓝 (Vopt j : EuclideanSpace ℝ (Fin 5)))) := by
  have hcongr := hSM_iterate_congr_matrix decomp_ce_globalMatrix θ
    (validSyncStepSize_globalRow_lt_one' hθ) (validSyncStepSize_M_ce hθ) V₀
  have hsum_lb : ∀ t : ℕ, (-17 : ℝ) ≤
      ∑ i : Fin 4, localObjective decomp_ce i (((dsaStep decomp_ce θ)^[t] Vloc₀) i) := fun t ↦ by
    rw [ques_equal decomp_ce_uniqueParent decomp_ce_srIndice decomp_ce_twoShare
      decomp_ce_Mbar_diag hθ hagree t, hcongr t, decomp_ce_globalMatrix]; exact hlb t
  refine ⟨hsum_lb, fun Vopt hopt ↦ ?_⟩
  have hopt_le := (hopt (Set.mem_univ V_better_ce)).trans_eq bmObjective_V_better_ce
  refine ⟨fun hten ↦ ?_, fun hten ↦ ?_⟩
  · have hlim :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hten (Filter.Eventually.of_forall hsum_lb)
    linarith only [hlim, hopt_le]
  · have hten_vec : Filter.Tendsto
        (fun t ↦ configVecs ((hSM M_ce θ (validSyncStepSize_M_ce hθ))^[t] V₀))
        Filter.atTop (𝓝 (configVecs Vopt)) := by
      rw [tendsto_pi_nhds]; intro j; obtain ⟨i, hij⟩ := decomp_ce.cover j
      have hcmp (t : ℕ) : ((dsaStep decomp_ce θ)^[t] Vloc₀) i j =
          configVecs ((hSM M_ce θ (validSyncStepSize_M_ce hθ))^[t] V₀) j := by
        have h1 := (cmp_lem_iterate decomp_ce_uniqueParent decomp_ce_srIndice decomp_ce_twoShare
          decomp_ce_Mbar_diag hθ hagree t).2 i j hij
        rw [hcongr t] at h1; simpa only [configVecs_apply] using h1
      rw [configVecs_apply]; simp_rw [← hcmp]; exact hten i j hij
    have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds
      (bmObjective_M_ce_continuous.continuousAt.tendsto.comp hten_vec)
      (Filter.Eventually.of_forall hlb)
    linarith only [hlim, hopt_le]

/-- **Open-ball failure of `Theorem \ref{syn_theo}`**: for ANY valid step size `θ` and ANY
`[IsOpenPosMeasure μ]`, the ball `Metric.ball V_star_ce δ₀` has positive `μ`-measure and traps
all DSA iterates inside `Metric.ball V_star_ce (1 / 2000)` with objective `≥ -17 > -2163 / 125`,
preventing almost-sure convergence to global optimal solutions. -/
theorem syn_theo_disproof_open_ball {θ : Fin 10 → ℝ} (hθ : ValidSyncStepSize decomp_ce θ)
    (μ : Measure (SphereConfig 5 10)) [IsOpenPosMeasure μ] :
    ∃ δ₀ > (0 : ℝ),
      0 < μ (Metric.ball V_star_ce δ₀) ∧
      (∀ V₀ ∈ Metric.ball V_star_ce δ₀,
        ∀ Vloc₀ : Fin 4 → Fin 10 → EuclideanSpace ℝ (Fin 5),
          (∀ i : Fin 4, ∀ j ∈ decomp_ce.J i,
            Vloc₀ i j = (V₀ j : EuclideanSpace ℝ (Fin 5))) →
          (∀ t : ℕ,
            (hSM M_ce θ (validSyncStepSize_M_ce hθ))^[t] V₀ ∈
              Metric.ball V_star_ce (1 / 2000 : ℝ) ∧
            (-17 : ℝ) ≤ ∑ i : Fin 4,
              localObjective decomp_ce i (((dsaStep decomp_ce θ)^[t] Vloc₀) i) ∧
            (-17 : ℝ) ≤ bmObjective M_ce
              (configVecs ((hSM M_ce θ (validSyncStepSize_M_ce hθ))^[t] V₀))) ∧
          (∀ Vopt : SphereConfig 5 10,
            IsMinOn (fun V ↦ bmObjective M_ce (configVecs V)) Set.univ Vopt →
            (¬ Filter.Tendsto
              (fun t ↦ ∑ i : Fin 4,
                localObjective decomp_ce i (((dsaStep decomp_ce θ)^[t] Vloc₀) i))
              Filter.atTop (𝓝 (bmObjective M_ce (configVecs Vopt)))) ∧
            (¬ ∀ i : Fin 4, ∀ j ∈ decomp_ce.J i,
              Filter.Tendsto (fun t ↦ ((dsaStep decomp_ce θ)^[t] Vloc₀) i j)
                Filter.atTop (𝓝 (Vopt j : EuclideanSpace ℝ (Fin 5)))))) ∧
      ¬ (∀ᵐ V₀ ∂μ, ∀ Vloc₀ : Fin 4 → Fin 10 → EuclideanSpace ℝ (Fin 5),
          (∀ i : Fin 4, ∀ j ∈ decomp_ce.J i,
            Vloc₀ i j = (V₀ j : EuclideanSpace ℝ (Fin 5))) →
          ∃ Vopt : SphereConfig 5 10,
            IsMinOn (fun V ↦ bmObjective M_ce (configVecs V)) Set.univ Vopt ∧
            ((∀ i : Fin 4, ∀ j ∈ decomp_ce.J i,
              Filter.Tendsto (fun t ↦ ((dsaStep decomp_ce θ)^[t] Vloc₀) i j)
                Filter.atTop (𝓝 (Vopt j : EuclideanSpace ℝ (Fin 5)))) ∨
            Filter.Tendsto
              (fun t ↦ ∑ i : Fin 4,
                localObjective decomp_ce i (((dsaStep decomp_ce θ)^[t] Vloc₀) i))
              Filter.atTop (𝓝 (bmObjective M_ce (configVecs Vopt))))) := by
  obtain ⟨δ₀, hδ₀_pos, _, _, htrap⟩ := hSM_ball_trap hθ
  have hball_pos := Metric.measure_ball_pos μ V_star_ce hδ₀_pos
  refine ⟨δ₀, hδ₀_pos, hball_pos, fun V₀ hV₀ Vloc₀ hagree ↦ ?_, fun hae ↦ ?_⟩
  · have hnc := dsa_no_global_conv hθ hagree fun t ↦ ((htrap V₀ hV₀).1 t).2.1
    exact ⟨fun t ↦ ⟨((htrap V₀ hV₀).1 t).1, hnc.1 t, ((htrap V₀ hV₀).1 t).2.1⟩, hnc.2⟩
  · rw [ae_iff] at hae
    refine hball_pos.not_ge ((measure_mono (s := Metric.ball V_star_ce δ₀) ?_).trans hae.le)
    intro V₀ hV₀ hgood
    obtain ⟨Vopt, hopt, hor⟩ := hgood (fun _ j ↦ (V₀ j : EuclideanSpace ℝ (Fin 5))) fun _ _ _ ↦ rfl
    have hfail := (dsa_no_global_conv hθ (fun _ _ _ ↦ rfl)
      fun t ↦ ((htrap V₀ hV₀).1 t).2.1).2 Vopt hopt
    exact hor.elim hfail.2 hfail.1

/-- **Case-2 formal negation of `Theorem \ref{syn_theo}` (`bare_jrnl.tex:820-822`)**:
retaining ALL standing and local hypotheses (`AgentDecomposition`, `AssumptionPro`,
`UniqueParentTree`, `SRIndice`, `TwoShare`, `∀ i j, d.Mbar i j j = 0`, `ValidSyncStepSize`,
`[IsProbabilityMeasure μ]`, `[IsOpenPosMeasure μ]`), almost-sure convergence to global
optima fails. -/
theorem syn_theo_disproof :
    ¬ (∀ (m n p' : ℕ) (d : AgentDecomposition m n) (θ : Fin n → ℝ)
      (μ : Measure (SphereConfig (p' + 1) n)) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ],
      AssumptionPro d (p' + 1) →
      UniqueParentTree d →
      SRIndice d →
      TwoShare d →
      (∀ i : Fin m, ∀ j : Fin n, d.Mbar i j j = 0) →
      ValidSyncStepSize d θ →
      ∀ᵐ V₀ ∂μ, ∀ Vloc₀ : Fin m → Fin n → EuclideanSpace ℝ (Fin (p' + 1)),
        (∀ i : Fin m, ∀ j ∈ d.J i,
          Vloc₀ i j = (V₀ j : EuclideanSpace ℝ (Fin (p' + 1)))) →
        ∃ Vopt : SphereConfig (p' + 1) n,
          IsMinOn (fun V ↦ bmObjective d.globalMatrix (configVecs V)) Set.univ Vopt ∧
          ((∀ i : Fin m, ∀ j ∈ d.J i,
            Filter.Tendsto (fun t ↦ ((dsaStep d θ)^[t] Vloc₀) i j)
              Filter.atTop (𝓝 (Vopt j : EuclideanSpace ℝ (Fin (p' + 1))))) ∨
          Filter.Tendsto
            (fun t ↦ ∑ i : Fin m, localObjective d i (((dsaStep d θ)^[t] Vloc₀) i))
            Filter.atTop (𝓝 (bmObjective d.globalMatrix (configVecs Vopt))))) := by
  intro h
  obtain ⟨_, _, _, _, hnot⟩ := syn_theo_disproof_open_ball validSyncStepSize_theta_ce
    (uniformSphereConfigMeasure 4 10)
  have h' := h 4 10 4 decomp_ce θ_ce (uniformSphereConfigMeasure 4 10) decomp_ce_assumptionPro
    decomp_ce_uniqueParent decomp_ce_srIndice decomp_ce_twoShare decomp_ce_Mbar_diag
    validSyncStepSize_theta_ce
  rw [decomp_ce_globalMatrix] at h'; exact hnot h'

/-- Joint non-vacuity witness showing that all standing, structural, step-size, and probability-
measure hypotheses in `syn_theo_disproof` are jointly inhabited by the `m = 4, n = 10, p = 5`
counterexample instance `(decomp_ce, θ_ce, uniformSphereConfigMeasure 4 10)`. -/
theorem syn_theo_ce_hypotheses_inhabited :
    ∃ (m n p' : ℕ) (d : AgentDecomposition m n) (θ : Fin n → ℝ)
      (μ : Measure (SphereConfig (p' + 1) n)),
      IsProbabilityMeasure μ ∧
      IsOpenPosMeasure μ ∧
      AssumptionPro d (p' + 1) ∧
      UniqueParentTree d ∧
      SRIndice d ∧
      TwoShare d ∧
      (∀ i : Fin m, ∀ j : Fin n, d.Mbar i j j = 0) ∧
      ValidSyncStepSize d θ ∧
      (∃ V₀ : SphereConfig (p' + 1) n,
        ∃ Vloc₀ : Fin m → Fin n → EuclideanSpace ℝ (Fin (p' + 1)),
        ∀ i : Fin m, ∀ j ∈ d.J i,
          Vloc₀ i j = (V₀ j : EuclideanSpace ℝ (Fin (p' + 1)))) :=
  ⟨4, 10, 4, decomp_ce, θ_ce, uniformSphereConfigMeasure 4 10,
    isProbabilityMeasure_uniformSphereConfigMeasure 4 10,
    isOpenPosMeasure_uniformSphereConfigMeasure 4 10,
    decomp_ce_assumptionPro, decomp_ce_uniqueParent, decomp_ce_srIndice,
    decomp_ce_twoShare, decomp_ce_Mbar_diag, validSyncStepSize_theta_ce,
    V_star_ce, fun _ j ↦ (V_star_ce j : EuclideanSpace ℝ (Fin 5)), fun _ _ _ ↦ rfl⟩

/-- **Literal Algorithm 1 constant-initialization refutation**: initializing every local vector
to the same unit vector `v_j^i(0) = v₀` (`bare_jrnl.tex:778`) produces a fixed point of `dsaStep`
for every `ValidSyncStepSize decomp_ce θ` with objective `49 > -17 > -2163 / 125`. -/
theorem syn_theo_literal_init_disproof {θ : Fin 10 → ℝ} (hθ : ValidSyncStepSize decomp_ce θ)
    (v₀ : SphereVec 5) :
    let V₀ : SphereConfig 5 10 := fun _ ↦ v₀
    let Vloc₀ : Fin 4 → Fin 10 → EuclideanSpace ℝ (Fin 5) :=
      fun _ _ ↦ (v₀ : EuclideanSpace ℝ (Fin 5))
    IsCriticalPoint M_ce V₀ ∧
    bmObjective M_ce (configVecs V₀) = (49 : ℝ) ∧
    (∀ t : ℕ,
      (∀ i : Fin 4, ∀ j ∈ decomp_ce.J i,
        ((dsaStep decomp_ce θ)^[t] Vloc₀) i j = (v₀ : EuclideanSpace ℝ (Fin 5))) ∧
      ∑ i : Fin 4, localObjective decomp_ce i (((dsaStep decomp_ce θ)^[t] Vloc₀) i) = (49 : ℝ)) ∧
    ∀ Vopt : SphereConfig 5 10,
      IsMinOn (fun V ↦ bmObjective M_ce (configVecs V)) Set.univ Vopt →
      bmObjective M_ce (configVecs Vopt) < (-17 : ℝ) ∧ (-17 : ℝ) < (49 : ℝ) ∧
      (¬ Filter.Tendsto
        (fun t ↦ ∑ i : Fin 4, localObjective decomp_ce i (((dsaStep decomp_ce θ)^[t] Vloc₀) i))
        Filter.atTop (𝓝 (bmObjective M_ce (configVecs Vopt)))) ∧
      (¬ ∀ i : Fin 4, ∀ j ∈ decomp_ce.J i,
        Filter.Tendsto (fun t ↦ ((dsaStep decomp_ce θ)^[t] Vloc₀) i j)
          Filter.atTop (𝓝 (Vopt j : EuclideanSpace ℝ (Fin 5)))) := by
  intro V₀ Vloc₀
  have hcrit : IsCriticalPoint M_ce V₀ := by
    rw [isCriticalPoint_iff]; intro j
    have hg : gradVec M_ce (configVecs V₀) j =
        (∑ l : Fin 10, M_ce j l) • (v₀ : EuclideanSpace ℝ (Fin 5)) := by
      simp_rw [gradVec_apply, configVecs_apply]; dsimp only [V₀]; rw [← Finset.sum_smul]
    rw [hg, tangentProj_def, real_inner_smul_right, real_inner_self_sphereVec, mul_one, sub_self]
  have hfix1 :=
    (isCriticalPoint_iff_hSM_eq_self M_ce_diag_zero (validSyncStepSize_M_ce hθ) V₀).mp hcrit
  have hfix : ∀ t : ℕ, (hSM M_ce θ (validSyncStepSize_M_ce hθ))^[t] V₀ = V₀ := fun t ↦ by
    induction t with | zero => rfl | succ t ih => rw [Function.iterate_succ_apply', ih, hfix1]
  have hobjV₀ : bmObjective M_ce (configVecs V₀) = (49 : ℝ) := by
    have h1 := bmObjective_M_ce_add_17 V₀
    have hin : ∀ k l : Fin 5, ⟪pairSum V₀ k, pairSum V₀ l⟫_ℝ = 4 := fun _ _ ↦ by
      simp only [pairSum_def, V₀, ← two_smul ℝ, inner_smul_left, inner_smul_right,
        real_inner_self_sphereVec]; norm_num
    have hA : ∑ k : Fin 5, ∑ l : Fin 5, A_ce k l = (33 / 2 : ℝ) := by
      have hr : ∀ k : Fin 5, ∑ l : Fin 5, A_ce k l =
          if k = 0 ∨ k = 4 then (27 / 10 : ℝ) else (37 / 10 : ℝ) := fun k ↦ by
        fin_cases k <;> simp only [Fin.sum_univ_five, A_ce_apply] <;> norm_num
      rw [Fin.sum_univ_five]; simp only [hr]; norm_num
    simp_rw [hin, ← Finset.sum_mul] at h1; rw [hA] at h1; linarith only [h1]
  have hagree : ∀ i : Fin 4, ∀ j ∈ decomp_ce.J i,
      Vloc₀ i j = (V₀ j : EuclideanSpace ℝ (Fin 5)) := fun _ _ _ ↦ rfl
  have hcongr := hSM_iterate_congr_matrix decomp_ce_globalMatrix θ
    (validSyncStepSize_globalRow_lt_one' hθ) (validSyncStepSize_M_ce hθ) V₀
  have hall : ∀ t : ℕ,
      (∀ i : Fin 4, ∀ j ∈ decomp_ce.J i,
        ((dsaStep decomp_ce θ)^[t] Vloc₀) i j = (v₀ : EuclideanSpace ℝ (Fin 5))) ∧
      ∑ i : Fin 4, localObjective decomp_ce i (((dsaStep decomp_ce θ)^[t] Vloc₀) i) =
        (49 : ℝ) := fun t ↦ ⟨fun i j hj ↦ by
      have h1 := (cmp_lem_iterate decomp_ce_uniqueParent decomp_ce_srIndice decomp_ce_twoShare
        decomp_ce_Mbar_diag hθ hagree t).2 i j hj
      rw [hcongr t, hfix t] at h1; exact h1, by
      rw [ques_equal decomp_ce_uniqueParent decomp_ce_srIndice decomp_ce_twoShare
        decomp_ce_Mbar_diag hθ hagree t, hcongr t, decomp_ce_globalMatrix, hfix t, hobjV₀]⟩
  have hnc := (dsa_no_global_conv hθ hagree fun t ↦ by rw [hfix t, hobjV₀]; norm_num).2
  refine ⟨hcrit, hobjV₀, hall, fun Vopt hopt ↦ ?_⟩
  have hopt_le := (hopt (Set.mem_univ V_better_ce)).trans_eq bmObjective_V_better_ce
  exact ⟨by linarith only [hopt_le], by norm_num, (hnc Vopt hopt).1, (hnc Vopt hopt).2⟩

end Disproofs

end Papers.arxiv_2104_00360
