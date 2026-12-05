module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Garg, Ryan K. Cosner, Ugo Rosolia,
   Aaron D. Ames, Dimitra Panagou, "Multi-rate Control Design under Input Constraints via
   Fixed-Time Barrier Functions", arXiv:2103.03695 (v1), https://arxiv.org/abs/2103.03695, DOI:
   https://doi.org/10.1109/LCSYS.2021.3084322. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03695.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Errata Counterexamples for Multi-Rate Control via Fixed-Time Barrier Functions

Concrete counterexamples on canonical `ControlAffinePlant 2 2`, `MpcProblem 2 2 1`, and
`EuclideanSpace ℝ (Fin 2)` instances demonstrating each mathematical discrepancy in
`arXiv:2103.03695v1` (`Papers.arxiv_2103_03695.Defs`), with every standing assumption
explicitly verified.

## Main declarations

1. **Erratum 1 (Fixed-Time Barrier definition and literal QP slack sign)**:
   - `erratum1_literal_fxtBarrier_sign_fails`
   - `erratum1_literal_settling_branch_fails`
   - `erratum1_literal_qp_negative_slack_fails`
   - `erratum1_literal_alpha_missing_sqrt`
2. **Erratum 2 (Assumption 2 and Lemma 1 above `k^μ`)**:
   - `erratum2_lemma1_fails_above_k_pow_mu`
3. **Erratum 3 (Assumption 3 and Theorem 1 without `XF ⊆ XT ⊖ C` and `0 ∈ Um`)**:
   - `erratum3_theorem1_terminal_erosion_fails`
   - `erratum3_theorem1_zero_not_in_Um_fails`
-/

@[expose] public section

namespace Papers.arxiv_2103_03695

open scoped InnerProductSpace Matrix Pointwise RealInnerProductSpace

section Helpers

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev M22 := Matrix (Fin 2) (Fin 2) ℝ
private abbrev M42 := Matrix (Fin 4) (Fin 2) ℝ

private lemma e2_norm_sq (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma e2_inner (u v : E2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

private lemma gMulVec_smul_one (a : ℝ) (x : E2) : gMulVec (a • (1 : M22)) x = a • x := by
  ext i; simp [gMulVec_def, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma hasDerivAt_fin2 (f₀ f₁ : ℝ → ℝ) {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s]) (WithLp.toLp 2 ![d₀, d₁]) t := by
  have heq : (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s]) =
      fun s ↦ f₀ s • (WithLp.toLp 2 ![1, 0] : E2) +
        f₁ s • (WithLp.toLp 2 ![0, 1] : E2) := by
    ext s i
    fin_cases i <;> simp
  have hd : HasDerivAt
      (fun s ↦ f₀ s • (WithLp.toLp 2 ![1, 0] : E2) +
        f₁ s • (WithLp.toLp 2 ![0, 1] : E2))
      (d₀ • (WithLp.toLp 2 ![1, 0] : E2) + d₁ • (WithLp.toLp 2 ![0, 1] : E2)) t :=
    (h₀.smul_const _).add (h₁.smul_const _)
  rw [← heq] at hd
  convert hd using 1
  ext i
  fin_cases i <;> simp

private lemma locallyLipschitz_smul {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {g : E → F}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x • g x) := by
  intro x₀
  obtain ⟨Kf, t₁, ht₁, hfL⟩ := hf x₀
  obtain ⟨Kg, t₂, ht₂, hgL⟩ := hg x₀
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.mp ht₁
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.mp ht₂
  set ε : ℝ := min 1 (min ε₁ ε₂)
  have hε : 0 < ε := lt_min zero_lt_one (lt_min hε₁ hε₂)
  have hsub₁ : Metric.ball x₀ ε ⊆ t₁ :=
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hb₁
  have hsub₂ : Metric.ball x₀ ε ⊆ t₂ :=
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hb₂
  set Mf : NNReal := ‖f x₀‖₊ + Kf
  set Mg : NNReal := ‖g x₀‖₊ + Kg
  refine ⟨Kf * Mg + Mf * Kg, Metric.ball x₀ ε, Metric.ball_mem_nhds x₀ hε,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hx₀ : x₀ ∈ Metric.ball x₀ ε := Metric.mem_ball_self hε
  have hdx : dist x x₀ ≤ 1 := ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _)).le
  have hdy : dist y x₀ ≤ 1 := ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _)).le
  have hfx : |f x| ≤ Mf := by
    have h1 := hfL.dist_le_mul x (hsub₁ hx) x₀ (hsub₁ hx₀)
    have h2 : |f x| ≤ |f x₀| + |f x - f x₀| := by
      simpa [add_sub_cancel] using abs_add_le (f x₀) (f x - f x₀)
    rw [Real.dist_eq] at h1
    have h3 : |f x - f x₀| ≤ Kf :=
      (h1.trans (mul_le_mul_of_nonneg_left hdx Kf.2)).trans_eq (mul_one _)
    have hmf : (Mf : ℝ) = |f x₀| + Kf := by
      simp [Mf, NNReal.coe_add, Real.norm_eq_abs]
    linarith
  have hgy : ‖g y‖ ≤ Mg := by
    have h1 := hgL.dist_le_mul y (hsub₂ hy) x₀ (hsub₂ hx₀)
    have h2 : ‖g y‖ ≤ ‖g x₀‖ + ‖g y - g x₀‖ := by
      simpa [add_sub_cancel] using norm_add_le (g x₀) (g y - g x₀)
    rw [dist_eq_norm] at h1
    have h3 : ‖g y - g x₀‖ ≤ Kg :=
      (h1.trans (mul_le_mul_of_nonneg_left hdy Kg.2)).trans_eq (mul_one _)
    have hmg : (Mg : ℝ) = ‖g x₀‖ + Kg := by simp [Mg, NNReal.coe_add]
    linarith
  have hdf := hfL.dist_le_mul x (hsub₁ hx) y (hsub₁ hy)
  have hdg := hgL.dist_le_mul x (hsub₂ hx) y (hsub₂ hy)
  rw [Real.dist_eq] at hdf
  rw [dist_eq_norm] at hdg ⊢
  have hsp : f x • g x - f y • g y = (f x - f y) • g y + f x • (g x - g y) := by
    rw [sub_smul, smul_sub]; abel
  rw [hsp]
  have htri : ‖(f x - f y) • g y + f x • (g x - g y)‖ ≤
      |f x - f y| * ‖g y‖ + |f x| * ‖g x - g y‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using
      norm_add_le ((f x - f y) • g y) (f x • (g x - g y))
  have hm1 := mul_le_mul hdf hgy (norm_nonneg _) (by positivity)
  have hm2 := mul_le_mul hfx hdg (norm_nonneg _) (by positivity)
  push_cast; linarith

private lemma locallyLipschitz_mul_real {E : Type*} [PseudoMetricSpace E]
    {f g : E → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x * g x) :=
  locallyLipschitz_smul hf hg

private lemma locallyLipschitz_smul_const {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} (hf : LocallyLipschitz f) (c : F) :
    LocallyLipschitz (fun x ↦ f x • c) :=
  locallyLipschitz_smul hf (LocallyLipschitz.const c)

private lemma locallyLipschitz_max_zero {E : Type*} [PseudoMetricSpace E]
    {f : E → ℝ} (hf : LocallyLipschitz f) : LocallyLipschitz (fun x ↦ max 0 (f x)) := by
  have hmax : LipschitzWith 1 (fun t : ℝ ↦ max 0 t) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, max_def, max_def]
      split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  exact hmax.locallyLipschitz.comp hf

private lemma locallyLipschitz_smul_id (f : E2 → ℝ) (hf : LocallyLipschitz f) :
    LocallyLipschitz (fun x : E2 ↦ f x • x) :=
  locallyLipschitz_smul hf (LipschitzWith.id.locallyLipschitz)

private def boxAu : M42 := !![1, 0; -1, 0; 0, 1; 0, -1]
private def boxBu (M : ℝ) : Fin 4 → ℝ := ![M, M, M, M]

private lemma mem_polytopicInputSet_box_iff (M : ℝ) (u : E2) :
    u ∈ polytopicInputSet boxAu (boxBu M) ↔ |u 0| ≤ M ∧ |u 1| ≤ M := by
  rw [mem_polytopicInputSet_iff]
  have h : (boxAu *ᵥ u.ofLp) 0 = u 0 ∧ (boxAu *ᵥ u.ofLp) 1 = -u 0 ∧
      (boxAu *ᵥ u.ofLp) 2 = u 1 ∧ (boxAu *ᵥ u.ofLp) 3 = -u 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [boxAu, Matrix.mulVec, dotProduct]
  have hb : ∀ j : Fin 4, boxBu M j = M := fun j ↦ by fin_cases j <;> rfl
  constructor
  · intro hf
    refine ⟨abs_le.mpr ⟨by linarith [hf 1, h.2.1, hb 1], by linarith [hf 0, h.1, hb 0]⟩,
      abs_le.mpr ⟨by linarith [hf 3, h.2.2.2, hb 3], by linarith [hf 2, h.2.2.1, hb 2]⟩⟩
  · rintro ⟨hu0, hu1⟩ j
    rw [abs_le] at hu0 hu1
    fin_cases j <;> dsimp <;> rw [hb] <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

private lemma e2_qpObj_eq (cPen : ℝ) (ul : E2) (δ : ℝ) :
    Optimization.qpObj (1 : Matrix (Sum (Fin 2) Unit) (Sum (Fin 2) Unit) ℝ)
      (lowLevelQPGrad cPen) (qpVarPack ul δ) =
      cPen * δ + (1 / 2 : ℝ) * (ul 0 ^ 2 + ul 1 ^ 2 + δ ^ 2) := by
  rw [Optimization.qpObj_def, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fintype.sum_unique, lowLevelQPGrad_def, qpVarPack_def]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, add_zero, zero_add]
  rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique]
  simp only [Matrix.one_mulVec, Sum.elim_inl, Sum.elim_inr]
  ring

private lemma not_isFxTDoA_of_neg_on {fcl : ℝ → E2 → E2} {h : E2 → ℝ} {T : ℝ}
    {DC : Set E2} {x₀ : E2} {x : ℝ → E2} (hx₀ : x₀ ∈ DC)
    (hsol : IsClosedLoopSol fcl x₀ x)
    (hneg : ∀ t ∈ Set.Icc 0 T, h (x t) < 0) :
    ¬ IsFxTDoA fcl (fxtSuperlevelSet h) T DC := by
  intro hdoa
  rw [isFxTDoA_iff] at hdoa
  obtain ⟨TC, hTC, y, hy, hlim⟩ := (hdoa.2 x₀ hx₀ x hsol).2
  have hcont : ContinuousWithinAt x (Set.Icc 0 T) TC :=
    (hsol.continuousOn TC hTC.1).mono fun _ hs ↦ hs.1
  have : (nhdsWithin TC (Set.Icc 0 T)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hTC)
  have hy_eq : y = x TC := tendsto_nhds_unique hlim hcont.tendsto
  rw [mem_fxtSuperlevelSet_iff, hy_eq] at hy
  linarith [hneg TC hTC]

private def rot90 : M22 := !![0, -1; 1, 0]

private noncomputable def rotLin : E2 →L[ℝ] E2 where
  toFun y := WithLp.toLp 2 (rot90 *ᵥ y.ofLp)
  map_add' y₁ y₂ := by ext i; simp [Matrix.mulVec_add]
  map_smul' a y := by ext i; simp [Matrix.mulVec_smul]
  cont := by
    have heq : (fun y : E2 ↦ WithLp.toLp 2 (rot90 *ᵥ y.ofLp)) = fun y ↦
        (-y 1) • (WithLp.toLp 2 ![1, 0] : E2) + (y 0) • (WithLp.toLp 2 ![0, 1] : E2) := by
      ext y i; fin_cases i <;> simp [rot90, Matrix.mulVec, dotProduct]
    rw [heq]
    have hc0 : Continuous (fun y : E2 ↦ y 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun y : E2 ↦ y 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (hc1.neg.smul continuous_const).add (hc0.smul continuous_const)

private noncomputable def rotPlant (R : ℝ) : ControlAffinePlant 2 2 :=
  let gScale : E2 → ℝ := fun y ↦ ‖y‖ ^ 2 * (R ^ 2 - ‖y‖ ^ 2)
  have hnormsq_lip : LocallyLipschitz (fun y : E2 ↦ ‖y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).locallyLipschitz
  { drift := rotLin
    inputMat := fun y ↦ gScale y • (1 : M22)
    drift_locLip := rotLin.contDiff.locallyLipschitz
    inputMat_locLip := open scoped Matrix.Norms.L2Operator in
      locallyLipschitz_smul_const
        (locallyLipschitz_mul_real hnormsq_lip ((LocallyLipschitz.const _).sub hnormsq_lip))
        (1 : M22)
    drift_zero := rotLin.map_zero
    inputMat_zero := by simp [gScale] }

private lemma rotPlant_lieDerivDrift_zero (R : ℝ) (y : E2) :
    lieDerivDrift (rotPlant R) 0 y = 0 := by
  rw [lieDerivDrift_def, sub_zero, e2_inner]
  simp only [rotPlant, rotLin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    rot90, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, neg_mul, one_mul, zero_add, add_zero]
  ring

private lemma rotPlant_circle_norm_sq (R t : ℝ) :
    ‖(WithLp.toLp 2 ![R * Real.cos t, R * Real.sin t] : E2)‖ ^ 2 = R ^ 2 := by
  rw [e2_norm_sq]; simp; nlinarith [Real.sin_sq_add_cos_sq t]

private lemma rotPlant_circle_inputMat_zero (R t : ℝ) :
    (rotPlant R).inputMat (WithLp.toLp 2 ![R * Real.cos t, R * Real.sin t]) = 0 := by
  change (‖(WithLp.toLp 2 ![R * Real.cos t, R * Real.sin t] : E2)‖ ^ 2 *
    (R ^ 2 - ‖(WithLp.toLp 2 ![R * Real.cos t, R * Real.sin t] : E2)‖ ^ 2)) • (1 : M22) = 0
  rw [rotPlant_circle_norm_sq, sub_self, mul_zero, zero_smul]

private lemma alpha_eq_two_max :
    (2 : ℝ) = max (2 * (1 / 2) / ((1 - 1 / 2) * Real.pi)) (2 * Real.pi / Real.pi) := by
  have hle : (2 : ℝ) * (1 / 2) / ((1 - 1 / 2) * Real.pi) ≤ 2 * Real.pi / Real.pi := by
    have h1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    rw [div_le_div_iff₀ (by positivity [Real.pi_pos]) Real.pi_pos]; nlinarith
  rw [max_eq_right hle]; field_simp [Real.pi_ne_zero]

private lemma rotPlant_assumQPFeasBd {R c : ℝ} (hc0 : 0 < c) (hc2 : c ≤ 2) (hR : c < R)
    (zSeq : ℕ → E2) (hz : ∀ i, zSeq i = 0) :
    AssumQPFeasBd (rotPlant R) boxAu (boxBu 2) {u : E2 | |u 0| ≤ 1 ∧ |u 1| ≤ 1} zSeq c := by
  intro i _ y hy um _
  rw [hz i, Metric.mem_sphere, dist_zero_right] at hy
  refine ⟨-y - um, ?_, ?_⟩
  · rw [mem_polytopicInputSet_box_iff]
    have hy0 : |y 0| ≤ c := by simpa [hy] using PiLp.norm_apply_le y 0
    have hy1 : |y 1| ≤ c := by simpa [hy] using PiLp.norm_apply_le y 1
    have hsum : -y - um + um = -y := by abel
    rw [hsum]
    exact ⟨by simpa using hy0.trans hc2, by simpa using hy1.trans hc2⟩
  · have hsum : um + (-y - um) = -y := by abel
    rw [hz i, rotPlant_lieDerivDrift_zero, zero_add, hsum, sub_zero]
    change 0 ≤ -⟪y, gMulVec ((‖y‖ ^ 2 * (R ^ 2 - ‖y‖ ^ 2)) • (1 : M22)) (-y)⟫_ℝ
    rw [gMulVec_smul_one, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, hy]
    have hsq : 0 < R ^ 2 - c ^ 2 := by nlinarith
    have heq : -(c ^ 2 * (R ^ 2 - c ^ 2) * -c ^ 2) = c ^ 2 * c ^ 2 * (R ^ 2 - c ^ 2) := by ring
    rw [heq]; positivity

private lemma rotPlant_isIntervalSol_circle (R T : ℝ) (u : ℝ → E2 → E2) :
    IsIntervalSol (closedLoopField (rotPlant R) u) 0 T (WithLp.toLp 2 ![R, 0])
      (fun t ↦ WithLp.toLp 2 ![R * Real.cos t, R * Real.sin t]) := by
  rw [isIntervalSol_iff]
  refine ⟨by ext i; fin_cases i <;> simp, ?_, fun t _ ↦ ?_⟩
  · have hc0 : Continuous (fun s ↦ R * Real.cos s) := continuous_const.mul Real.continuous_cos
    have hc1 : Continuous (fun s ↦ R * Real.sin s) := continuous_const.mul Real.continuous_sin
    have heq : (fun s ↦ (WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s] : E2)) = fun s ↦
        (R * Real.cos s) • (WithLp.toLp 2 ![1, 0] : E2) +
          (R * Real.sin s) • (WithLp.toLp 2 ![0, 1] : E2) := by
      ext s i; fin_cases i <;> simp
    rw [heq]
    exact ((hc0.smul continuous_const).add (hc1.smul continuous_const)).continuousOn
  · have hdx : HasDerivAt (fun s ↦ (WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s] : E2))
        (WithLp.toLp 2 ![-(R * Real.sin t), R * Real.cos t]) t :=
      hasDerivAt_fin2 (fun s ↦ R * Real.cos s) (fun s ↦ R * Real.sin s)
        (by simpa [mul_neg] using (Real.hasDerivAt_cos t).const_mul R)
        (by simpa using (Real.hasDerivAt_sin t).const_mul R)
    refine hdx.hasDerivWithinAt.congr_deriv ?_
    rw [closedLoopField_def, rotPlant_circle_inputMat_zero, gMulVec_zero_mat, add_zero]
    ext i; fin_cases i <;> simp [rotPlant, rotLin, rot90, dotProduct]

private lemma e2_qp_min_ge_neg_one {m : ℕ} {plant : ControlAffinePlant 2 2}
    {Au : Matrix (Fin m) (Fin 2) ℝ} {bu : Fin m → ℝ} {zNext x um : E2} {c α μ L : ℝ}
    (hfeas_iff : ∀ ul' δ',
      IsLowLevelQPFeasible plant Au bu zNext x um c α μ ul' δ' ↔
        ul' + um ∈ polytopicInputSet Au bu ∧ L ≤ δ')
    (h0_mem : 0 + um ∈ polytopicInputSet Au bu) :
    IsLowLevelQPOpt plant Au bu zNext x um c 1 α μ 0 (max (-1) L) ∧
      ∀ ul' δ', IsLowLevelQPOpt plant Au bu zNext x um c 1 α μ ul' δ' →
        ul' = 0 ∧ δ' = max (-1) L := by
  set δStar : ℝ := max (-1) L
  have hfeas_star : IsLowLevelQPFeasible plant Au bu zNext x um c α μ 0 δStar :=
    (hfeas_iff 0 δStar).mpr ⟨h0_mem, le_max_right _ _⟩
  have hlin : ∀ δ', L ≤ δ' → 0 ≤ (δStar + 1) * (δ' - δStar) := fun δ' hL ↦ by
    dsimp [δStar]
    rcases le_total (-1 : ℝ) L with h1L | hL1
    · rw [max_eq_right h1L]; exact mul_nonneg (by linarith) (by linarith)
    · rw [max_eq_left hL1]; norm_num
  have hopt_star : IsLowLevelQPOpt plant Au bu zNext x um c 1 α μ 0 δStar := by
    rw [isLowLevelQPOpt_def, Optimization.isQPPrimalOpt_iff]
    refine ⟨(isQPFeasible_lowLevelQP_iff _ _ _ _ _ _ _ _ _ _ _).mpr
      (isLowLevelQPFeasible_iff.mp hfeas_star), fun q hq ↦ ?_⟩
    rw [← qpVarPack_eta q] at hq ⊢
    have hL : L ≤ qpVarDelta q :=
      ((hfeas_iff _ _).mp (isLowLevelQPFeasible_iff.mpr ((isQPFeasible_lowLevelQP_iff
        _ _ _ _ _ _ _ _ _ _ _).mp hq))).2
    rw [e2_qpObj_eq, e2_qpObj_eq]
    have hu0 : (0 : E2) 0 = 0 := rfl; have hu1 : (0 : E2) 1 = 0 := rfl
    rw [hu0, hu1]
    nlinarith [hlin _ hL, sq_nonneg (qpVarInput q 0), sq_nonneg (qpVarInput q 1),
      sq_nonneg (qpVarDelta q - δStar)]
  refine ⟨hopt_star, fun ul' δ' hopt' ↦ ?_⟩
  rw [isLowLevelQPOpt_def, Optimization.isQPPrimalOpt_iff] at hopt'
  have hL : L ≤ δ' := ((hfeas_iff ul' δ').mp
    (isLowLevelQPFeasible_iff.mpr ((isQPFeasible_lowLevelQP_iff _ _ _ _ _ _ _ _ _ _ _).mp
      hopt'.1))).2
  have hle := hopt'.2 (qpVarPack 0 δStar)
    ((isQPFeasible_lowLevelQP_iff _ _ _ _ _ _ _ _ _ _ _).mpr
      (isLowLevelQPFeasible_iff.mp hfeas_star))
  rw [e2_qpObj_eq, e2_qpObj_eq] at hle
  have hu0 : (0 : E2) 0 = 0 := rfl; have hu1 : (0 : E2) 1 = 0 := rfl
  rw [hu0, hu1] at hle
  have hlin' := hlin δ' hL
  have hdelta_eq : δ' = δStar := by
    nlinarith [sq_nonneg (ul' 0), sq_nonneg (ul' 1), sq_nonneg (δ' - δStar)]
  have hul0 : ul' 0 = 0 := by nlinarith [sq_nonneg (ul' 1), sq_nonneg (δ' - δStar)]
  have hul1 : ul' 1 = 0 := by nlinarith [sq_nonneg (ul' 0), sq_nonneg (δ' - δStar)]
  exact ⟨by ext i; fin_cases i <;> assumption, hdelta_eq⟩

private lemma zohA_zero_one : zohA (0 : M22) 1 = 1 := by
  rw [zohA_def, Dynamics.zohStateMat_zero_mat]

private lemma zohB_zero_one : zohB (0 : M22) (1 : M22) 1 = 1 := by
  rw [zohB_def]
  open scoped Matrix.Norms.L2Operator in
  rw [Dynamics.zohInputMat_eq_integral_exp_mul]
  have hint : (∫ τ in (0 : ℝ)..1, NormedSpace.exp (τ • (0 : M22))) = (1 : M22) := by
    have heq : (fun τ : ℝ ↦ NormedSpace.exp (τ • (0 : M22))) = fun _ ↦ (1 : M22) := by
      ext τ i j; simp [smul_zero, NormedSpace.exp_zero]
    rw [heq, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hint, Matrix.mul_one]

private lemma e2_mpcStateSeq_zero (z0 : E2) (v : Fin 1 → E2) :
    mpcStateSeq (1 : M22) (1 : M22) z0 v 0 = z0 := by
  simp [mpcStateSeq_zero]

private lemma e2_mpcStateSeq_one (z0 : E2) (v : Fin 1 → E2) :
    mpcStateSeq (1 : M22) (1 : M22) z0 v 1 = z0 + v 0 := by
  rw [show (1 : Fin 2) = Fin.succ 0 by decide, mpcStateSeq_succ, Fin.castSucc_zero,
    mpcStateSeq_zero]
  ext i; simp [Matrix.one_mulVec]

private lemma e2_mpcCost_one {rScale : ℝ} (P : MpcProblem 2 2 1)
    (hAbar : zohA P.A P.T = 1) (hBbar : zohB P.A P.B P.T = 1)
    (hQ : P.Q = 1) (hQf : P.Qf = 1) (hR : P.R = rScale • 1)
    (z0 : E2) (v : Fin 1 → E2) :
    mpcCost P z0 v = ‖z0‖ ^ 2 + rScale * ‖v 0‖ ^ 2 + ‖z0 + v 0‖ ^ 2 := by
  rw [mpcCost_def]
  dsimp only
  rw [hAbar, hBbar, hQ, hQf, hR, Fin.sum_univ_one, Fin.castSucc_zero, e2_mpcStateSeq_zero,
    show Fin.last 1 = (1 : Fin 2) by rfl, e2_mpcStateSeq_one]
  simp only [Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : ∀ w : E2, w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := fun w ↦ by
    rw [dotProduct, Fin.sum_univ_two, e2_norm_sq]; ring
  rw [hdot z0, hdot (v 0), hdot (z0 + v 0)]

private lemma exp_axis_isClosedLoopSol (plant : ControlAffinePlant 2 2) (u : ℝ → E2 → E2)
    (c₀ r : ℝ)
    (hdrift : ∀ t, 0 ≤ t →
      plant.drift (WithLp.toLp 2 ![c₀ * Real.exp (r * t), 0]) =
        r • WithLp.toLp 2 ![c₀ * Real.exp (r * t), 0])
    (hg : ∀ t, 0 ≤ t →
      gMulVec (plant.inputMat (WithLp.toLp 2 ![c₀ * Real.exp (r * t), 0]))
        (u t (WithLp.toLp 2 ![c₀ * Real.exp (r * t), 0])) = 0) :
    IsClosedLoopSol (closedLoopField plant u) (WithLp.toLp 2 ![c₀, 0])
      (fun t ↦ WithLp.toLp 2 ![c₀ * Real.exp (r * t), 0]) := by
  let x : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![c₀ * Real.exp (r * t), 0]
  rw [isClosedLoopSol_iff]
  refine ⟨by ext j; fin_cases j <;> simp, ?_, fun t ht ↦ ?_⟩
  · have hc : Continuous x := by
      have heq : x = fun s ↦ (c₀ * Real.exp (r * s)) • (WithLp.toLp 2 ![1, 0] : E2) := by
        ext s j; fin_cases j <;> simp [x]
      rw [heq]
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).smul continuous_const
    exact hc.continuousOn
  · have hdx : HasDerivAt x (WithLp.toLp 2 ![c₀ * Real.exp (r * t) * r, 0]) t :=
      hasDerivAt_fin2 (fun s ↦ c₀ * Real.exp (r * s)) (fun _ ↦ 0)
        (by simpa [mul_assoc] using ((hasDerivAt_id' t).const_mul r).exp.const_mul c₀)
        (hasDerivAt_const t 0)
    refine hdx.hasDerivWithinAt.congr_deriv ?_
    rw [closedLoopField_def, hdrift t ht, hg t ht, add_zero]
    ext j; fin_cases j
    · simp; ring
    · simp

private lemma not_isPeriodicallySafe_of_not_mem {fcl : ℝ → E2 → E2} {XT : Set E2} {T : ℝ}
    {x₀ : E2} {x : ℝ → E2} (hx₀ : x₀ ∈ XT) (hsol : IsClosedLoopSol fcl x₀ x)
    (hnot : x (1 * T) ∉ XT) : ∀ X, ¬ IsPeriodicallySafe fcl XT X T :=
  fun _ hsafe ↦ hnot (by simpa using (hsafe.2.2 x₀ hx₀ x hsol).1 1 Nat.one_pos)

private lemma e2_qp_drift_only {plant : ControlAffinePlant 2 2} {Au : M42} {bu : Fin 4 → ℝ}
    {zNext x um : E2} {c α μ : ℝ} (hμ : 1 < μ) (hg0 : plant.inputMat x = 0)
    (hh0 : 0 < candidateBarrierH c zNext x) (hum : um ∈ polytopicInputSet Au bu) :
    IsLowLevelQPOpt plant Au bu zNext x um c 1 α μ 0
      (max (-1) (-lieDerivDrift plant zNext x / candidateBarrierH c zNext x)) ∧
    ∀ ul' δ', IsLowLevelQPOpt plant Au bu zNext x um c 1 α μ ul' δ' →
      ul' = 0 ∧ δ' = max (-1) (-lieDerivDrift plant zNext x / candidateBarrierH c zNext x) := by
  refine e2_qp_min_ge_neg_one (fun ul' δ' ↦ ?_) (by simpa using hum)
  rw [isLowLevelQPFeasible_iff, hg0, gMulVec_zero_mat, inner_zero_right, neg_zero, add_zero,
    ODE.fxtBarrierRHS_of_nonneg δ' α hμ hh0.le]
  exact ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, (div_le_iff₀ hh0).mpr (by linarith)⟩,
    fun ⟨hu, hle⟩ ↦ ⟨hu, by have := (div_le_iff₀ hh0).mp hle; linarith⟩⟩

end Helpers

/-! ## 1. Erratum 1 Counterexamples -/

section Erratum1

/-- **Erratum 1a**: With the literal-sign right-hand side `signedLiteralFxtBarrierRHS`, a smooth
`ControlAffinePlant 2 2` can satisfy `IsSignedLiteralFxtBarrier` on the entire plane while the
equilibrium trajectory `x(t) = 0` starts in `literalFxtDoA` and remains strictly inside `{h < 0}`
for all `t ≥ 0`. -/
theorem erratum1_literal_fxtBarrier_sign_fails :
    ∃ (plant : ControlAffinePlant 2 2)
      (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ) (δ α μ k rBar : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      let T := literalFxtSettlingTime α (δ / (2 * α)) μ k rBar
      IsClosedLoopSol (closedLoopField plant u) x₀ x ∧
        IsSignedLiteralFxtBarrier (closedLoopField plant u) h δ α μ k rBar ∧
        x₀ ∈ literalFxtDoA h (δ / (2 * α)) k μ ∧
        0 < T ∧
        (∀ t, 0 ≤ t → h (x t) < 0) ∧
        ¬ IsFxTDoA (closedLoopField plant u) (fxtSuperlevelSet h) T
          (literalFxtDoA h (δ / (2 * α)) k μ) := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let e0 : E2 := WithLp.toLp 2 ![1, 0]
  have hdrift_smooth : ContDiff ℝ 1 (fun y : E2 ↦ (10 * y 0 + 2 * (y 0) ^ 2) • e0) :=
    ((contDiff_const.mul p0.contDiff).add
      (contDiff_const.mul (p0.contDiff.pow 2))).smul contDiff_const
  let plant : ControlAffinePlant 2 2 :=
    { drift := fun y ↦ (10 * y 0 + 2 * (y 0) ^ 2) • e0
      inputMat := fun _ ↦ 0
      drift_locLip := hdrift_smooth.locallyLipschitz
      inputMat_locLip := open scoped Matrix.Norms.L2Operator in LocallyLipschitz.const (0 : M22)
      drift_zero := by simp
      inputMat_zero := rfl }
  let u : ℝ → E2 → E2 := fun _ _ ↦ 0
  let h : E2 → ℝ := fun y ↦ y 0 - 1
  let δ : ℝ := -10
  let α : ℝ := 1
  let μ : ℝ := 2
  let k : ℝ := 1 / 2
  let rBar : ℝ := 1 / 2
  let x₀ : E2 := 0
  let x : ℝ → E2 := fun _ ↦ 0
  refine ⟨plant, u, h, δ, α, μ, k, rBar, x₀, x, ?_⟩
  dsimp only
  have hsol : IsClosedLoopSol (closedLoopField plant u) x₀ x := by
    rw [isClosedLoopSol_iff]
    refine ⟨rfl, continuousOn_const, fun t _ ↦ ?_⟩
    have hf0 : closedLoopField plant u t (x t) = 0 := by
      rw [closedLoopField_def]; simp [plant, u, x]
    rw [hf0]
    exact (hasDerivAt_const t (0 : E2)).hasDerivWithinAt
  have hdoa_univ : literalFxtDoA h (δ / (2 * α)) k μ = Set.univ := by
    rw [literalFxtDoA_def, ite_eq_left_iff]
    intro hlt; exfalso; exact hlt (by norm_num [δ, α])
  have hh_fderiv : ∀ y v : E2, fderiv ℝ h y v = v 0 := fun y v ↦ by
    have hd : HasFDerivAt h p0 y := p0.hasFDerivAt.sub_const 1
    rw [hd.fderiv]; rfl
  have hbar : IsSignedLiteralFxtBarrier (closedLoopField plant u) h δ α μ k rBar := by
    rw [isSignedLiteralFxtBarrier_iff]
    refine ⟨p0.contDiff.sub contDiff_const, by norm_num [α], by norm_num [μ], by norm_num [k],
      by norm_num [k], by norm_num [rBar], by norm_num [rBar], fun t _ y _ ↦ ?_⟩
    rw [closedLoopField_def]; simp only [plant, u, gMulVec_zero_mat, add_zero]
    rw [hh_fderiv]
    have he0 : ((10 * y 0 + 2 * (y 0) ^ 2) • e0) 0 = 10 * y 0 + 2 * (y 0) ^ 2 := by
      simp [e0]
    rw [he0, signedLiteralFxtBarrierRHS_def]
    by_cases hy : 0 ≤ h y
    · have hmax : max 0 (-h y) = 0 := max_eq_left (by linarith)
      rw [hmax, Real.zero_rpow (by norm_num [μ]), Real.zero_rpow (by norm_num [μ])]
      dsimp [h, δ, α]
      nlinarith [sq_nonneg (y 0)]
    · push Not at hy
      set V : ℝ := 1 - y 0
      have hV : 0 < V := by dsimp [V, h] at hy ⊢; linarith
      have hhy : h y = -V := by dsimp [V, h]; ring
      have hy0 : y 0 = 1 - V := by dsimp [V]; ring
      have hmax : max 0 (-h y) = V := by rw [hhy, neg_neg, max_eq_right hV.le]
      rw [hmax, hhy, hy0, show (1 + 1 / μ) = (1 + 1 / (2 : ℝ)) by norm_num [μ],
        show (1 - 1 / μ) = (1 / 2 : ℝ) by norm_num [μ], Real.rpow_add hV, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hsq_rt : 2 * Real.sqrt V ≤ V + 1 := by
        nlinarith [sq_nonneg (Real.sqrt V - 1), Real.sq_sqrt hV.le]
      have hmul_rt : V * Real.sqrt V ≤ V * ((V + 1) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hV.le
      dsimp [δ, α]
      nlinarith [sq_nonneg (V - 5 / 3)]
  have hT_pos : 0 < literalFxtSettlingTime α (δ / (2 * α)) μ k rBar := by
    rw [literalFxtSettlingTime_def, ite_eq_left_iff.mpr (fun hlt ↦ (hlt (by norm_num [δ, α,
      rBar])).elim)]
    have hsq : 0 < Real.sqrt (1 - rBar ^ 2) := Real.sqrt_pos.mpr (by norm_num [rBar])
    positivity [Real.pi_pos]
  have hneg : ∀ t, 0 ≤ t → h (x t) < 0 := fun _ _ ↦ by
    change (0 : E2) 0 - 1 < 0; norm_num
  refine ⟨hsol, hbar, hdoa_univ ▸ Set.mem_univ _, hT_pos, hneg,
    not_isFxTDoA_of_neg_on (hdoa_univ ▸ Set.mem_univ _) hsol fun t ht ↦ hneg t ht.1⟩

/-- **Erratum 1b**: Even when the repaired barrier condition `IsRepairedFxtBarrier` holds, the
literal settling-time branch `r < rBar` vs `r ≥ rBar` in `literalFxtSettlingTime` fails when
`rBar ≤ r < 1` (`r = 3/4`, `rBar = 1/2`, `x₀ ∉ {h ≥ -k^μ}`). -/
theorem erratum1_literal_settling_branch_fails :
    ∃ (plant : ControlAffinePlant 2 2)
      (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ) (δ α μ k rBar : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      h = candidateBarrierH 1 0 ∧ δ = 3 / 2 ∧ α = 1 ∧ μ = 2 ∧ k = 1 / 10 ∧ rBar = 1 / 2 ∧
      let T := literalFxtSettlingTime α (δ / (2 * α)) μ k rBar
      IsClosedLoopSol (closedLoopField plant u) x₀ x ∧
        IsRepairedFxtBarrier (closedLoopField plant u) h δ α μ k ∧
        (∀ t, 0 ≤ t → ∀ y ∈ literalFxtDoA h (δ / (2 * α)) k μ,
          ODE.fxtBarrierRHS δ α μ (h y) ≤ fderiv ℝ h y (closedLoopField plant u t y)) ∧
        x₀ ∈ literalFxtDoA h (δ / (2 * α)) k μ ∧
        0 < T ∧ T < 1 / 4 ∧
        (∀ t ∈ Set.Icc 0 (1 / 4 : ℝ), h (x t) < 0) ∧
        ¬ IsFxTDoA (closedLoopField plant u) (fxtSuperlevelSet h) T
          (literalFxtDoA h (δ / (2 * α)) k μ) := by
  have hnormsq_lip : LocallyLipschitz (fun y : E2 ↦ ‖y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).locallyLipschitz
  let plant : ControlAffinePlant 2 2 :=
    { drift := fun y ↦ -(‖y‖ ^ 2) • y
      inputMat := fun _ ↦ 0
      drift_locLip := locallyLipschitz_smul_id (fun y ↦ -(‖y‖ ^ 2)) hnormsq_lip.neg
      inputMat_locLip := open scoped Matrix.Norms.L2Operator in LocallyLipschitz.const (0 : M22)
      drift_zero := by simp
      inputMat_zero := rfl }
  let u : ℝ → E2 → E2 := fun _ _ ↦ 0
  let h := candidateBarrierH (nx := 2) 1 0
  let δ : ℝ := 3 / 2; let α : ℝ := 1; let μ : ℝ := 2; let k : ℝ := 1 / 10; let rBar : ℝ := 1 / 2
  let x₀ : E2 := WithLp.toLp 2 ![11, 0]
  let φ : ℝ → ℝ := fun t ↦ 1 / 121 + 2 * t
  let x : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![1 / Real.sqrt (φ t), 0]
  refine ⟨plant, u, h, δ, α, μ, k, rBar, x₀, x, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only
  have hφ_pos : ∀ t, 0 ≤ t → 0 < φ t := fun t ht ↦ by dsimp [φ]; linarith
  have hx0 : x 0 = x₀ := by
    ext i; fin_cases i
    · simp only [x, x₀, φ, mul_zero, add_zero, one_div]
      have hsq : Real.sqrt (121 : ℝ)⁻¹ = (11 : ℝ)⁻¹ := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11⁻¹)]; ring_nf
      simp [hsq]
    · simp [x, x₀]
  have hx_norm_sq : ∀ t, 0 ≤ t → ‖x t‖ ^ 2 = 1 / φ t := fun t ht ↦ by
    rw [e2_norm_sq]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, one_div, inv_pow, Real.sq_sqrt (hφ_pos t ht).le]
  have hsol : IsClosedLoopSol (closedLoopField plant u) x₀ x := by
    rw [isClosedLoopSol_iff]
    refine ⟨hx0, ?_, fun t ht ↦ ?_⟩
    · have hcont : ContinuousOn (fun s ↦ 1 / Real.sqrt (φ s)) (Set.Ici 0) :=
        continuousOn_const.div
          ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sqrt)
          fun s hs ↦ (Real.sqrt_pos.mpr (hφ_pos s hs)).ne'
      have heq : Set.EqOn x (fun s ↦ (1 / Real.sqrt (φ s)) • (WithLp.toLp 2 ![1, 0] : E2))
          (Set.Ici 0) := fun s _ ↦ by ext i; fin_cases i <;> simp [x]
      exact (hcont.smul continuousOn_const).congr heq
    · have hφt : 0 < φ t := hφ_pos t ht
      have hsq_ne : Real.sqrt (φ t) ≠ 0 := (Real.sqrt_pos.mpr hφt).ne'
      have hdφ : HasDerivAt φ 2 t := by
        simpa [φ] using (((hasDerivAt_id' t).const_mul 2).const_add (1 / 121 : ℝ)).congr_deriv
          (by ring)
      have hds := (Real.hasDerivAt_sqrt hφt.ne').comp t hdφ
      have hdr : HasDerivAt (fun s ↦ 1 / Real.sqrt (φ s)) (-(1 / Real.sqrt (φ t) ^ 3)) t := by
        have hderiv : -(1 / (2 * Real.sqrt (φ t)) * 2) / Real.sqrt (φ t) ^ 2 =
            -(1 / Real.sqrt (φ t) ^ 3) := by field_simp [hsq_ne]
        exact ((hds.inv hsq_ne).congr_deriv hderiv).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ one_div _)
      refine (hasDerivAt_fin2 (fun s ↦ 1 / Real.sqrt (φ s)) (fun _ ↦ 0) hdr
        (hasDerivAt_const t 0)).hasDerivWithinAt.congr_deriv ?_
      rw [closedLoopField_def]; simp only [plant, u, gMulVec_zero_mat, add_zero, hx_norm_sq t ht]
      ext i; fin_cases i
      · simp [x]; field_simp [hsq_ne]; rw [Real.sq_sqrt hφt.le]
      · simp [x]
  have hineq_all : ∀ t, 0 ≤ t → ∀ y : E2,
      ODE.fxtBarrierRHS δ α μ (h y) ≤ fderiv ℝ h y (closedLoopField plant u t y) := by
    intro t _ y
    rw [closedLoopField_def]; simp only [plant, u, gMulVec_zero_mat, add_zero]
    rw [fderiv_candidateBarrierH_apply, sub_zero, neg_smul, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq, neg_neg]
    have hhy : h y = (1 - ‖y‖ ^ 2) / 2 := by simp [h, candidateBarrierH_def, sub_zero]; ring
    by_cases hy1 : ‖y‖ ^ 2 ≤ 1
    · have hh_nn : 0 ≤ h y := by rw [hhy]; linarith
      rw [ODE.fxtBarrierRHS_of_nonneg δ α (by norm_num [μ]) hh_nn]
      nlinarith [mul_nonneg (by norm_num [δ] : 0 ≤ δ) hh_nn, sq_nonneg (‖y‖ ^ 2)]
    · push Not at hy1
      set V : ℝ := (‖y‖ ^ 2 - 1) / 2
      have hV : 0 < V := by dsimp [V]; linarith
      rw [ODE.fxtBarrierRHS_of_neg δ α μ (by rw [hhy]; linarith), show h y = -V by
        rw [hhy]; dsimp [V]; ring, neg_neg, show (1 + 1 / μ) = (1 + 1 / (2 : ℝ)) by norm_num [μ],
        show (1 - 1 / μ) = (1 - 1 / (2 : ℝ)) by norm_num [μ],
        Real.rpow_add hV, Real.rpow_one, ← Real.sqrt_eq_rpow,
        show (1 - 1 / (2 : ℝ)) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
      have hsq_rt : 2 * Real.sqrt V ≤ V + 1 := by
        nlinarith [sq_nonneg (Real.sqrt V - 1), Real.sq_sqrt hV.le]
      have hmul_rt : V * Real.sqrt V ≤ V * ((V + 1) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hV.le
      rw [show ‖y‖ ^ 2 * ‖y‖ ^ 2 = (2 * V + 1) ^ 2 by dsimp [V]; ring]
      dsimp [δ, α]; nlinarith [sq_nonneg V]
  have hbar : IsRepairedFxtBarrier (closedLoopField plant u) h δ α μ k := by
    rw [isRepairedFxtBarrier_iff]
    exact ⟨contDiff_candidateBarrierH 1 0, by norm_num [α], by norm_num [μ], by norm_num [k],
      by norm_num [k], fun t ht y _ ↦ hineq_all t ht y⟩
  have hdoa_univ : literalFxtDoA h (δ / (2 * α)) k μ = Set.univ := by
    rw [literalFxtDoA_def, ite_eq_left (by norm_num [δ, α])]
  have hT_eq : literalFxtSettlingTime α (δ / (2 * α)) μ k rBar = 2 / 9 := by
    rw [literalFxtSettlingTime_def, ite_eq_right (by norm_num [δ, α, rBar])]; norm_num [α, μ, k]
  have hneg : ∀ t ∈ Set.Icc 0 (1 / 4 : ℝ), h (x t) < 0 := fun t ht ↦ by
    simp only [h, candidateBarrierH_def, sub_zero]; rw [hx_norm_sq t ht.1]
    have hgt1 : 1 < 1 / φ t := (one_lt_div (hφ_pos t ht.1)).mpr (by dsimp [φ]; linarith [ht.2])
    linarith
  have hT_lt : literalFxtSettlingTime α (δ / (2 * α)) μ k rBar < 1 / 4 := by rw [hT_eq]; norm_num
  refine ⟨hsol, hbar, fun t ht y _ ↦ hineq_all t ht y, hdoa_univ ▸ Set.mem_univ _,
    by rw [hT_eq]; norm_num, hT_lt, hneg,
    not_isFxTDoA_of_neg_on (hdoa_univ ▸ Set.mem_univ _) hsol
      fun t ht ↦ hneg t ⟨ht.1, ht.2.trans hT_lt.le⟩⟩

/-- **Erratum 1c**: Allowing negative slack `δ < 0` in the literal-sign QP `(17)` makes
`(0, -17/2)` the unique global minimizer along a circle of radius `d = 9/16 > 7/16 = c` (with
`cPen = c = 7/16`) even though `AssumQPFeasBd`, `AssumLowLevelLiteral`, and
`(d^2 - c^2)/2 ≤ k^μ` all hold. -/
theorem erratum1_literal_qp_negative_slack_fails :
    ∃ (plant : ControlAffinePlant 2 2)
      (Au : Matrix (Fin 4) (Fin 2) ℝ) (bu : Fin 4 → ℝ)
      (Um : Set (EuclideanSpace ℝ (Fin 2))) (zSeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (umSeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (c d α μ k T cPen : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 2))
      (ulStar : ℝ → EuclideanSpace ℝ (Fin 2)) (δStar : ℝ → ℝ),
      cPen = c ∧
      zSeq 1 = 0 ∧
      umSeq 0 ∈ Um ∧
      Um ⊆ polytopicInputSet Au bu ∧
      (d ^ 2 - c ^ 2) / 2 ≤ k ^ μ ∧
      AssumQPFeasBd plant Au bu Um zSeq c ∧
      AssumLowLevelLiteral T c d α μ k ulStar δStar ∧
      x₀ ∈ tubeD 0 d ∧
      (∀ t ∈ Set.Icc 0 T,
        IsSignedLiteralLowLevelQPFeasible plant Au bu 0 (x t) (umSeq 0) c α μ (ulStar t)
          (δStar t) ∧
        ∀ ul' δ',
          IsSignedLiteralLowLevelQPFeasible plant Au bu 0 (x t) (umSeq 0) c α μ ul' δ' →
          Optimization.qpObj 1 (lowLevelQPGrad cPen) (qpVarPack (ulStar t) (δStar t)) ≤
            Optimization.qpObj 1 (lowLevelQPGrad cPen) (qpVarPack ul' δ') ∧
          (Optimization.qpObj 1 (lowLevelQPGrad cPen) (qpVarPack ul' δ') ≤
              Optimization.qpObj 1 (lowLevelQPGrad cPen) (qpVarPack (ulStar t) (δStar t)) →
            ul' = ulStar t ∧ δ' = δStar t)) ∧
      IsIntervalSol (closedLoopField plant (fun t _ ↦ umSeq 0 + ulStar t)) 0 T x₀ x ∧
      x T ∉ tubeC 0 c := by
  let Um : Set E2 := {u | |u 0| ≤ 1 ∧ |u 1| ≤ 1}
  let zSeq : ℕ → E2 := fun _ ↦ 0
  let umSeq : ℕ → E2 := fun _ ↦ 0
  let c : ℝ := 7 / 16
  let d : ℝ := 9 / 16
  let α : ℝ := 2
  let μ : ℝ := 2
  let k : ℝ := 1 / 2
  let T : ℝ := Real.pi
  let cPen : ℝ := 7 / 16
  let x₀ : E2 := WithLp.toLp 2 ![9 / 16, 0]
  let x : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![9 / 16 * Real.cos t, 9 / 16 * Real.sin t]
  let ulStar : ℝ → E2 := fun _ ↦ 0
  let δStar : ℝ → ℝ := fun _ ↦ -(17 / 2)
  refine ⟨rotPlant d, boxAu, boxBu 2, Um, zSeq, umSeq, c, d, α, μ, k, T, cPen, x₀, x, ulStar,
    δStar, rfl, rfl, ⟨by simp [umSeq], by simp [umSeq]⟩,
    fun w hw ↦ (mem_polytopicInputSet_box_iff 2 w).mpr
      ⟨hw.1.trans (by norm_num), hw.2.trans (by norm_num)⟩,
    by norm_num [c, d, k, μ],
    rotPlant_assumQPFeasBd (by norm_num [c]) (by norm_num [c]) (by norm_num [c, d]) zSeq
      (fun _ ↦ rfl),
    ?_, ?_, ?_, rotPlant_isIntervalSol_circle d T (fun t _ ↦ umSeq 0 + ulStar t), ?_⟩
  · rw [assumLowLevelLiteral_def]
    refine ⟨Real.pi_pos, by norm_num [c], by norm_num [c, d], by norm_num [μ], by norm_num [k],
      by norm_num [k], alpha_eq_two_max, fun i _ ↦
        ⟨continuousOn_const, continuousOn_const, fun t _ ↦ ?_⟩⟩
    have hbar : 1 ≤ ODE.fxtBarR ((d ^ 2 - c ^ 2) / 2) k μ :=
      ODE.fxtBarR_ge_one (by norm_num [c, d]) (by norm_num [k]) (by norm_num [μ])
    have hneg : δStar t / (2 * α) < 0 := by norm_num [δStar, α]
    linarith
  · rw [mem_tubeD_iff, sub_zero, ← sq_le_sq₀ (norm_nonneg _) (by norm_num [d]), e2_norm_sq]
    simp [x₀, d]
  · intro t _
    have hx_nsq : ‖x t‖ ^ 2 = (9 / 16 : ℝ) ^ 2 := rotPlant_circle_norm_sq (9 / 16) t
    have hg0 : (rotPlant d).inputMat (x t) = 0 := rotPlant_circle_inputMat_zero (9 / 16) t
    have hdrift0 : lieDerivDrift (rotPlant d) 0 (x t) = 0 := rotPlant_lieDerivDrift_zero d (x t)
    have hH_val : candidateBarrierH c 0 (x t) = -(1 / 16) := by
      rw [candidateBarrierH_def, sub_zero, hx_nsq]; norm_num [c]
    have hrhs_eq : ∀ δ',
        signedLiteralFxtBarrierRHS δ' α μ (-(1 / 16)) = (1 / 16 : ℝ) * δ' + 17 / 32 := fun δ' ↦ by
      rw [signedLiteralFxtBarrierRHS_def, neg_neg, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      have h16_1 : (1 / 16 : ℝ) ^ (1 + 1 / μ) = 1 / 64 := by
        rw [show (1 + 1 / μ) = (1 + 1 / (2 : ℝ)) by norm_num [μ],
          Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
          show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      have h16_2 : (1 / 16 : ℝ) ^ (1 - 1 / μ) = 1 / 4 := by
        rw [show (1 - 1 / μ) = (1 / 2 : ℝ) by norm_num [μ], ← Real.sqrt_eq_rpow,
          show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h16_1, h16_2]; dsimp [α]; ring
    refine ⟨?_, fun ul' δ' hfeas ↦ ?_⟩
    · have hul : ulStar t = 0 := rfl
      have hum : umSeq 0 = 0 := rfl
      rw [isSignedLiteralLowLevelQPFeasible_iff, hul, hum, add_zero, mem_polytopicInputSet_box_iff,
        hg0, gMulVec_zero_mat, inner_zero_right, neg_zero, add_zero, hdrift0, hH_val, hrhs_eq]
      refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [δStar]⟩
    · rw [isSignedLiteralLowLevelQPFeasible_iff, hg0, gMulVec_zero_mat, inner_zero_right, neg_zero,
        add_zero, hdrift0, hH_val, hrhs_eq] at hfeas
      have hδ_le : δ' ≤ -(17 / 2) := by linarith [hfeas.2]
      have hprod : 0 ≤ (δ' + 17 / 2) * ((δ' - 17 / 2) / 2 + 7 / 16) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      rw [e2_qpObj_eq, e2_qpObj_eq]
      have hu0 : (ulStar t) 0 = 0 := rfl
      have hu1 : (ulStar t) 1 = 0 := rfl
      have hd0 : δStar t = -(17 / 2) := rfl
      have hcp : cPen = 7 / 16 := rfl
      rw [hu0, hu1, hd0, hcp]
      refine ⟨by nlinarith [sq_nonneg (ul' 0), sq_nonneg (ul' 1)], fun hle ↦ ?_⟩
      have hprod0 : (δ' + 17 / 2) * ((δ' - 17 / 2) / 2 + 7 / 16) ≤ 0 := by
        nlinarith [sq_nonneg (ul' 0), sq_nonneg (ul' 1)]
      have hδ_eq : δ' = -(17 / 2) := by nlinarith
      rw [hδ_eq] at hle
      have hul0 : ul' 0 = 0 := by nlinarith [sq_nonneg (ul' 1)]
      have hul1 : ul' 1 = 0 := by nlinarith [sq_nonneg (ul' 0)]
      refine ⟨?_, hδ_eq⟩
      ext i; fin_cases i
      · exact hul0
      · exact hul1
  · rw [mem_tubeC_iff, sub_zero, not_le, ← sq_lt_sq₀ (by norm_num [c]) (norm_nonneg _),
      e2_norm_sq]
    simp [x, T, c]; norm_num

/-- **Erratum 1d**: The literal gain formula `max (μ * k / ((1 - k) * T)) (μ * π / T)` omits
the `√(1 - r^2)` denominator factor needed in the subcritical settling bound: for `r = 4/5 <
rBar = 9/10 < 1`, `μ = 2`, `k = 1/10`, `T = 1`, the literal `α = 2 * π` yields
`ODE.fxtSettlingSubcritical (2 * π) (4/5) 2 > 1 = T`. -/
theorem erratum1_literal_alpha_missing_sqrt :
    let r : ℝ := 4 / 5
    let rBar : ℝ := 9 / 10
    let μ : ℝ := 2
    let k : ℝ := 1 / 10
    let T : ℝ := 1
    let α := max (μ * k / ((1 - k) * T)) (μ * Real.pi / T)
    0 < r ∧ r < rBar ∧ rBar < 1 ∧ 1 < μ ∧ 0 < k ∧ k < 1 ∧ 0 < T ∧
      α = 2 * Real.pi ∧ T < ODE.fxtSettlingSubcritical α r μ := by
  intro r rBar μ k T α
  have hα : α = 2 * Real.pi := by
    dsimp [α, μ, k, T]
    have h1 : (2 : ℝ) * (1 / 10) / ((1 - 1 / 10) * 1) ≤ 2 * Real.pi / 1 := by
      linarith [Real.two_le_pi]
    rw [max_eq_right h1]; ring
  refine ⟨by norm_num [r], by norm_num [r, rBar], by norm_num [rBar], by norm_num [μ],
    by norm_num [k], by norm_num [k], by norm_num [T], hα, ?_⟩
  rw [hα, ODE.fxtSettlingSubcritical_def]
  have hsqrt : Real.sqrt (1 - r ^ 2) = 3 / 5 := by
    rw [show 1 - r ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num [r], Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  have harc : Real.pi / 4 < Real.arctan (4 / 3) := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  have harc_neg : -r / (3 / 5) = -(4 / 3) := by norm_num [r]
  rw [harc_neg, Real.arctan_neg, sub_neg_eq_add]
  have h53 : (0 : ℝ) < μ / (2 * Real.pi * (3 / 5)) := by positivity [Real.pi_pos]
  have hmul := mul_lt_mul_of_pos_left (by linarith : 3 * Real.pi / 4 < Real.pi / 2 +
    Real.arctan (4 / 3)) h53
  have hid : μ / (2 * Real.pi * (3 / 5)) * (3 * Real.pi / 4) = 5 / 4 := by
    dsimp [μ]; field_simp [Real.pi_ne_zero]
  linarith [show (T : ℝ) = 1 by rfl]

end Erratum1

/-! ## 2. Erratum 2 Counterexample -/

section Erratum2

/-- **Erratum 2**: When `(d^2 - c^2) / 2 > k^μ` (`d = 3`, `c = 1`, `k = 1/2`, `μ = 2`,
so `4 > 1/4`), Assumption 2 (`AssumLowLevelLiteral` with `α = 2` and `δ / (2 * α) ≤ fxtBarR`) can
hold along a trajectory while the unique optimal solution `(0, 5)` of the repaired low-level QP
`(17)` satisfies `δ / (2 * α) = 5/4 > 1` and fails to steer `x(t)` from `tubeD 0 3` into
`tubeC 0 1` by `T = π`. -/
theorem erratum2_lemma1_fails_above_k_pow_mu :
    ∃ (plant : ControlAffinePlant 2 2)
      (Au : Matrix (Fin 4) (Fin 2) ℝ) (bu : Fin 4 → ℝ)
      (Um : Set (EuclideanSpace ℝ (Fin 2))) (zSeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (umSeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (c d α μ k T cPen : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 2))
      (ulStar : ℝ → EuclideanSpace ℝ (Fin 2)) (δStar : ℝ → ℝ),
      cPen = c ∧
      zSeq 1 = 0 ∧
      umSeq 0 ∈ Um ∧
      Um ⊆ polytopicInputSet Au bu ∧
      k ^ μ < (d ^ 2 - c ^ 2) / 2 ∧
      0 < T ∧ 0 < c ∧ c < d ∧ 1 < μ ∧ 0 < k ∧ k < 1 ∧ 0 < α ∧
      μ * k / ((1 - k) * T) ≤ α ∧
      AssumQPFeasBd plant Au bu Um zSeq c ∧
      AssumLowLevelLiteral T c d α μ k ulStar δStar ∧
      x₀ ∈ tubeD 0 d ∧
      (∀ i : ℕ, 0 < i →
        ContinuousOn ulStar (Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T)) ∧
        ContinuousOn δStar (Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T)) ∧
        ∀ t ∈ Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T),
          δStar t / (2 * α) ≤ ODE.fxtBarR ((d ^ 2 - c ^ 2) / 2) k μ) ∧
      (∀ t ∈ Set.Icc 0 T,
        IsLowLevelQPOpt plant Au bu 0 (x t) (umSeq 0) c cPen α μ (ulStar t) (δStar t) ∧
        ∀ ul' δ', IsLowLevelQPOpt plant Au bu 0 (x t) (umSeq 0) c cPen α μ ul' δ' →
          ul' = ulStar t ∧ δ' = δStar t) ∧
      IsIntervalSol (closedLoopField plant (fun t _ ↦ umSeq 0 + ulStar t)) 0 T x₀ x ∧
      x T ∉ tubeC 0 c := by
  let Um : Set E2 := {u | |u 0| ≤ 1 ∧ |u 1| ≤ 1}
  let zSeq : ℕ → E2 := fun _ ↦ 0
  let umSeq : ℕ → E2 := fun _ ↦ 0
  let c : ℝ := 1
  let d : ℝ := 3
  let α : ℝ := 2
  let μ : ℝ := 2
  let k : ℝ := 1 / 2
  let T : ℝ := Real.pi
  let cPen : ℝ := 1
  let x₀ : E2 := WithLp.toLp 2 ![3, 0]
  let x : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![3 * Real.cos t, 3 * Real.sin t]
  let ulStar : ℝ → E2 := fun _ ↦ 0
  let δStar : ℝ → ℝ := fun _ ↦ 5 * α / 2
  have hα_pos : 0 < α := by norm_num [α]
  have hfxtBarR_eq : ODE.fxtBarR ((d ^ 2 - c ^ 2) / 2) k μ = 17 / 8 := by
    rw [ODE.fxtBarR_def]
    have hv_eq : (d ^ 2 - c ^ 2) / 2 = 4 := by norm_num [c, d]
    have h4 : (4 : ℝ) ^ (1 / μ) = 2 := by
      rw [show (1 / μ) = (1 / 2 : ℝ) by norm_num [μ], ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hv_eq, h4]
    norm_num [k]
  have hcont_bd : ∀ i : ℕ, 0 < i →
      ContinuousOn ulStar (Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T)) ∧
      ContinuousOn δStar (Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T)) ∧
      ∀ t ∈ Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T),
        δStar t / (2 * α) ≤ ODE.fxtBarR ((d ^ 2 - c ^ 2) / 2) k μ := fun _ _ ↦ by
    refine ⟨continuousOn_const, continuousOn_const, fun t _ ↦ ?_⟩
    rw [hfxtBarR_eq]
    have hd_eq : δStar t / (2 * α) = 5 / 4 := by
      dsimp [δStar]; field_simp [hα_pos.ne']; ring
    linarith
  refine ⟨rotPlant d, boxAu, boxBu 2, Um, zSeq, umSeq, c, d, α, μ, k, T, cPen, x₀, x, ulStar,
    δStar, rfl, rfl, ⟨by simp [umSeq], by simp [umSeq]⟩,
    fun w hw ↦ (mem_polytopicInputSet_box_iff 2 w).mpr
      ⟨hw.1.trans (by norm_num), hw.2.trans (by norm_num)⟩,
    by norm_num [c, d, k, μ], Real.pi_pos, by norm_num [c], by norm_num [c, d],
    by norm_num [μ], by norm_num [k], by norm_num [k], hα_pos, ?_,
    rotPlant_assumQPFeasBd (by norm_num [c]) (by norm_num [c]) (by norm_num [c, d]) zSeq
      (fun _ ↦ rfl),
    by rw [assumLowLevelLiteral_def]; exact ⟨Real.pi_pos, by norm_num [c], by norm_num [c, d],
      by norm_num [μ], by norm_num [k], by norm_num [k], alpha_eq_two_max, hcont_bd⟩,
    ?_, hcont_bd, ?_, rotPlant_isIntervalSol_circle d T (fun t _ ↦ umSeq 0 + ulStar t), ?_⟩
  · dsimp [α, μ, k, T]; exact (le_max_left _ _).trans_eq alpha_eq_two_max.symm
  · rw [mem_tubeD_iff, sub_zero, ← sq_le_sq₀ (norm_nonneg _) (by norm_num [d]), e2_norm_sq]
    simp [x₀, d]
  · intro t _
    have hx_nsq : ‖x t‖ ^ 2 = 9 := by rw [rotPlant_circle_norm_sq]; norm_num
    have hg0 : (rotPlant d).inputMat (x t) = 0 := rotPlant_circle_inputMat_zero 3 t
    have hdrift0 : lieDerivDrift (rotPlant d) 0 (x t) = 0 := rotPlant_lieDerivDrift_zero d (x t)
    have hH_val : candidateBarrierH c 0 (x t) = -4 := by
      rw [candidateBarrierH_def, sub_zero, hx_nsq]; norm_num [c]
    have hrhs_eq : ∀ δ', ODE.fxtBarrierRHS δ' α μ (-4) = 10 * α - 4 * δ' := fun δ' ↦ by
      rw [ODE.fxtBarrierRHS_of_neg δ' α μ (by norm_num), neg_neg]
      have h4_1 : (4 : ℝ) ^ (1 + 1 / μ) = 8 := by
        rw [show (1 + 1 / μ) = (3 / 2 : ℝ) by norm_num [μ],
          show (3 / 2 : ℝ) = (1 + 1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        norm_num
      have h4_2 : (4 : ℝ) ^ (1 - 1 / μ) = 2 := by
        rw [show (1 - 1 / μ) = (1 / 2 : ℝ) by norm_num [μ], ← Real.sqrt_eq_rpow,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4_1, h4_2]; ring
    have hfeas_iff : ∀ ul' δ',
        IsLowLevelQPFeasible (rotPlant d) boxAu (boxBu 2) 0 (x t) (umSeq 0) c α μ ul' δ' ↔
          ul' + umSeq 0 ∈ polytopicInputSet boxAu (boxBu 2) ∧ 5 * α / 2 ≤ δ' := fun ul' δ' ↦ by
      rw [isLowLevelQPFeasible_iff, hg0, gMulVec_zero_mat, inner_zero_right, neg_zero, add_zero,
        hdrift0, hH_val, hrhs_eq]
      exact ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, by linarith⟩, fun ⟨hu, hle⟩ ↦ ⟨hu, by linarith⟩⟩
    have h0_mem : 0 + umSeq 0 ∈ polytopicInputSet boxAu (boxBu 2) := by
      rw [show umSeq 0 = 0 by rfl, add_zero, mem_polytopicInputSet_box_iff]
      norm_num
    have hmax : max (-1) (5 * α / 2) = 5 * α / 2 := max_eq_right (by linarith)
    simpa [cPen, ulStar, δStar, hmax] using e2_qp_min_ge_neg_one hfeas_iff h0_mem
  · rw [mem_tubeC_iff, sub_zero, not_le, ← sq_lt_sq₀ (by norm_num [c]) (norm_nonneg _),
      e2_norm_sq]
    simp [x, T, c]

end Erratum2

/-! ## 3. Erratum 3 Counterexamples -/

section Erratum3

/-- **Erratum 3a**: Under `AssumInvarianceLiteral P` without `P.XF ⊆ P.XT ⊖ closedBall 0 P.c`
(`P.XF = P.XT = closedBall ![3, 0] 2`), MPC feasibility, MPC optimality (`v0* = ![-5/44, 0]`),
`AssumQPFeasBd`, `AssumLowLevelRepaired`, and low-level QP optimality all hold while
`x (1 * P.T) = ![10/11, 0] ∉ P.XT`, refuting periodic safety of `P.XT`. -/
theorem erratum3_theorem1_terminal_erosion_fails :
    ∃ (plant : ControlAffinePlant 2 2) (P : MpcProblem 2 2 1)
      (Au : Matrix (Fin 4) (Fin 2) ℝ) (bu : Fin 4 → ℝ)
      (zSeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (α μ k cPen : ℝ) (x₀ z0Star : EuclideanSpace ℝ (Fin 2))
      (vStar : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (ulStar : ℝ → EuclideanSpace ℝ (Fin 2)) (δStar : ℝ → ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < P.T ∧ 0 < P.c ∧ P.c < P.d ∧ 0 < cPen ∧
      P.XF ⊆ P.XT ∧ P.Q.PosSemidef ∧ P.Qf.PosSemidef ∧ P.R.PosDef ∧
      P.Um ⊆ polytopicInputSet Au bu ∧
      0 ∈ P.Um ∧ AssumQPFeasBd plant Au bu P.Um zSeq P.c ∧
      AssumLowLevelRepaired P.T P.c P.d α μ k ulStar δStar ∧
      AssumInvarianceLiteral P ∧
      x₀ ∈ P.XT ∧
      IsMpcOptimal P x₀ z0Star vStar ∧
      zSeq 1 = mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) z0Star vStar 1 ∧
      (∀ t ∈ Set.Ico 0 P.T,
        IsLowLevelQPOpt plant Au bu (zSeq 1) (x t) (vStar 0) P.c cPen α μ (ulStar t) (δStar t) ∧
        ∀ ul' δ', IsLowLevelQPOpt plant Au bu (zSeq 1) (x t) (vStar 0) P.c cPen α μ ul' δ' →
          ul' = ulStar t ∧ δ' = δStar t) ∧
      (∀ t ∈ Set.Ico 0 P.T, ∀ y, u t y = vStar 0 + ulStar t) ∧
      IsClosedLoopSol (closedLoopField plant u) x₀ x ∧
      x (1 * P.T) ∉ P.XT ∧
      ∀ X, ¬ IsPeriodicallySafe (closedLoopField plant u) P.XT X P.T := by
  let z1 : E2 := WithLp.toLp 2 ![25 / 22, 0]
  let ctr : E2 := WithLp.toLp 2 ![3, 0]
  let x₀ : E2 := WithLp.toLp 2 ![5 / 4, 0]
  let v0Star : E2 := WithLp.toLp 2 ![-5 / 44, 0]
  let rate : ℝ := Real.log (11 / 8)
  have hnormsq_lip : LocallyLipschitz (fun y : E2 ↦ ‖y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).locallyLipschitz
  have hdiffsq_lip : LocallyLipschitz (fun y : E2 ↦ ‖y - z1‖ ^ 2 - (23 / 100 : ℝ) ^ 2) :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).locallyLipschitz).sub
      (LocallyLipschitz.const _)
  let gAmp : E2 → ℝ := fun y ↦ 10 ^ 4 * ‖y‖ ^ 2 * max 0 (‖y - z1‖ ^ 2 - (23 / 100 : ℝ) ^ 2)
  have hgAmp_lip : LocallyLipschitz gAmp :=
    locallyLipschitz_mul_real (locallyLipschitz_mul_real (LocallyLipschitz.const _) hnormsq_lip)
      (locallyLipschitz_max_zero hdiffsq_lip)
  let plant : ControlAffinePlant 2 2 :=
    { drift := fun y ↦ (-rate) • y
      inputMat := fun y ↦ gAmp y • (1 : M22)
      drift_locLip := locallyLipschitz_smul_id (fun _ ↦ -rate) (LocallyLipschitz.const _)
      inputMat_locLip := open scoped Matrix.Norms.L2Operator in
        locallyLipschitz_smul_const hgAmp_lip (1 : M22)
      drift_zero := by simp
      inputMat_zero := by simp [gAmp] }
  let P : MpcProblem 2 2 1 :=
    { A := 0, B := 1, T := 1, c := 1 / 4, d := 1, Q := 1, Qf := 1, R := (10 : ℝ) • 1
      XT := Metric.closedBall ctr 2, XF := Metric.closedBall ctr 2, Um := Metric.closedBall 0 1 }
  let zSeq : ℕ → E2 := fun _ ↦ z1
  let α : ℝ := 38
  let μ : ℝ := 2
  let k : ℝ := 19 / 20
  let cPen : ℝ := 1
  let vStar : Fin 1 → E2 := fun _ ↦ v0Star
  let ulStar : ℝ → E2 := fun _ ↦ 0
  let x : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![5 / 4 * Real.exp (-rate * t), 0]
  let δStar : ℝ → ℝ := fun t ↦ if t < 1 then
    max (-1) (-lieDerivDrift plant z1 (x t) / candidateBarrierH (1 / 4) z1 (x t)) else 0
  let u : ℝ → E2 → E2 := fun t _ ↦ if t < 1 then v0Star + ulStar t else 0
  have hrate_pos : 0 < rate := Real.log_pos (by norm_num)
  have hrate_le : rate ≤ 3 / 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 8)
    linarith [show rate = Real.log (11 / 8) by rfl]
  have hAbar : zohA P.A P.T = 1 := zohA_zero_one
  have hBbar : zohB P.A P.B P.T = 1 := zohB_zero_one
  have hx_dist : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t - z1‖ ≤ 5 / 22 := fun t ht ↦ by
    have hexp_le : Real.exp (-rate * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hexp_ge : (8 / 11 : ℝ) ≤ Real.exp (-rate * t) := by
      have hge : -rate ≤ -rate * t := by nlinarith [ht.2]
      have h1 : Real.exp (-rate) = 8 / 11 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      linarith [Real.exp_le_exp.mpr hge]
    have hdx : ‖x t - z1‖ = |5 / 4 * Real.exp (-rate * t) - 25 / 22| := by
      have hsq : ‖x t - z1‖ ^ 2 = (5 / 4 * Real.exp (-rate * t) - 25 / 22) ^ 2 := by
        rw [e2_norm_sq]; simp [x, z1]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
    rw [hdx, abs_le]
    constructor <;> linarith
  have hx_h_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 21 / 3872 ≤ candidateBarrierH (1 / 4) z1 (x t) :=
    fun t ht ↦ by
      rw [candidateBarrierH_def]
      have hbd := hx_dist t ht
      have hsq : ‖x t - z1‖ ^ 2 ≤ (5 / 22) ^ 2 := by
        nlinarith [norm_nonneg (x t - z1)]
      linarith
  have hx_g0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, plant.inputMat (x t) = 0 := fun t ht ↦ by
    change gAmp (x t) • (1 : M22) = 0
    have hbd := hx_dist t ht
    have hsq : ‖x t - z1‖ ^ 2 ≤ (23 / 100 : ℝ) ^ 2 := by
      have : (5 / 22 : ℝ) ≤ 23 / 100 := by norm_num
      nlinarith [norm_nonneg (x t - z1)]
    have hmax : max 0 (‖x t - z1‖ ^ 2 - (23 / 100 : ℝ) ^ 2) = 0 := max_eq_left (by linarith)
    simp [gAmp, hmax]
  have hx0_in : x₀ ∈ P.XT := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num [P]),
      e2_norm_sq]
    simp [x₀, ctr]; norm_num
  have hsol : IsClosedLoopSol (closedLoopField plant u) x₀ x :=
    exp_axis_isClosedLoopSol plant u (5 / 4) (-rate) (fun _ _ ↦ rfl) fun t ht ↦ by
      by_cases ht1 : t ≤ 1
      · rw [hx_g0 t ⟨ht, ht1⟩, gMulVec_zero_mat]
      · push Not at ht1
        have hu0 : u t (x t) = 0 := by dsimp [u]; rw [ite_eq_right (not_lt.mpr ht1.le)]
        rw [hu0]; ext j; simp [gMulVec_def]
  have hx1_not : x (1 * P.T) ∉ P.XT := by
    have hx1 : x (1 * P.T) = WithLp.toLp 2 ![10 / 11, 0] := by
      ext j; fin_cases j
      · dsimp only [x, P, rate]; rw [mul_one, mul_one, Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      · simp [x]
    rw [hx1, Metric.mem_closedBall, dist_eq_norm, not_le,
      ← sq_lt_sq₀ (by norm_num [P]) (norm_nonneg _), e2_norm_sq]
    simp [ctr]; norm_num
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  refine ⟨plant, P, boxAu, boxBu 10, zSeq, α, μ, k, cPen, x₀, x₀, vStar, ulStar, δStar, u, x,
    by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [cPen],
    Set.Subset.rfl, Matrix.PosSemidef.one, Matrix.PosSemidef.one,
    Matrix.PosDef.one.smul (by norm_num), ?_, by simp [P], ?_, ?_, ?_, hx0_in,
    ?_, ?_, ?_, fun t ht _ ↦ by dsimp [u]; rw [ite_eq_left ht.2],
    hsol, hx1_not, not_isPeriodicallySafe_of_not_mem hx0_in hsol hx1_not⟩
  · intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [mem_polytopicInputSet_box_iff]
    exact ⟨(PiLp.norm_apply_le w 0).trans (hw.trans (by norm_num)),
      (PiLp.norm_apply_le w 1).trans (hw.trans (by norm_num))⟩
  · intro i _ y hy um _
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    have hz1 : zSeq i = z1 := rfl
    rw [hz1] at hy ⊢
    refine ⟨(-8 : ℝ) • (y - z1) - um, ?_, ?_⟩
    · rw [mem_polytopicInputSet_box_iff]
      have hsum : (-8 : ℝ) • (y - z1) - um + um = (-8 : ℝ) • (y - z1) := by abel
      rw [hsum]
      have hbd : ∀ j : Fin 2, |((-8 : ℝ) • (y - z1)) j| ≤ 2 := fun j ↦ by
        have hpc : P.c = 1 / 4 := rfl
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
        have hle : |(y - z1) j| ≤ 1 / 4 := by
          simpa only [Real.norm_eq_abs, hpc] using (PiLp.norm_apply_le (y - z1) j).trans_eq hy
        linarith
      exact ⟨(hbd 0).trans (by norm_num), (hbd 1).trans (by norm_num)⟩
    · have hz_n : ‖z1‖ = 25 / 22 := by
        rw [← Real.sqrt_sq (norm_nonneg z1), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25 / 22)]
        congr 1; rw [e2_norm_sq]; simp [z1]
      have hhy : ‖y - z1‖ = 1 / 4 := hy
      have hy_le : ‖y‖ ≤ 61 / 44 := by
        have htri : ‖y‖ ≤ ‖y - z1‖ + ‖z1‖ := by simpa using norm_add_le (y - z1) z1
        linarith
      have hy_ge : 39 / 44 ≤ ‖y‖ := by
        have htri : ‖z1‖ ≤ ‖y - z1‖ + ‖y‖ := by
          simpa [sub_add_cancel] using (norm_add_le (z1 - y) y).trans_eq (by rw [norm_sub_rev])
        linarith
      have hdrift_bd : |lieDerivDrift plant z1 y| ≤ 1 / 2 := by
        have hd : lieDerivDrift plant z1 y = rate * ⟪y - z1, y⟫_ℝ := by
          rw [lieDerivDrift_def]; change -⟪y - z1, (-rate) • y⟫_ℝ = _; rw [inner_smul_right]; ring
        rw [hd, abs_mul, abs_of_pos hrate_pos]
        have hcs := abs_real_inner_le_norm (y - z1) y
        rw [hhy] at hcs
        have hprod : (1 / 4 : ℝ) * ‖y‖ ≤ (1 / 4) * (61 / 44) := by linarith
        nlinarith [mul_le_mul hrate_le (hcs.trans hprod) (abs_nonneg _) (by norm_num)]
      have hg_pos : gAmp y = 96 * ‖y‖ ^ 2 := by
        dsimp [gAmp]; rw [hhy, show (1 / 4 : ℝ) ^ 2 - (23 / 100 : ℝ) ^ 2 = 96 / 10000 by norm_num,
          max_eq_right (by norm_num)]; ring
      have hsum : um + ((-8 : ℝ) • (y - z1) - um) = (-8 : ℝ) • (y - z1) := by abel
      rw [hsum]
      change 0 ≤ lieDerivDrift plant z1 y +
        (-⟪y - z1, gMulVec (gAmp y • (1 : M22)) ((-8 : ℝ) • (y - z1))⟫_ℝ)
      rw [gMulVec_smul_one, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hhy,
        hg_pos]
      have hbd1 : -(1 / 2 : ℝ) ≤ lieDerivDrift plant z1 y := (abs_le.mp hdrift_bd).1
      nlinarith
  · rw [assumLowLevelRepaired_def]
    refine ⟨by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [μ], by norm_num [k],
      by norm_num [k], by norm_num [α], by norm_num [P, α, μ, k], by norm_num [P, k, μ],
      fun i hi ↦ ⟨continuousOn_const, ?_, fun t ht ↦ ?_⟩⟩
    · by_cases hi1 : i = 1
      · subst hi1
        have hEq : Set.EqOn δStar (fun t ↦
            max (-1) (-lieDerivDrift plant z1 (x t) / candidateBarrierH (1 / 4) z1 (x t)))
            (Set.Ico (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ)) := fun t ht ↦ by
          dsimp [δStar]; rw [ite_eq_left (by simpa using ht.2)]
        have hx_cont : Continuous x := by
          have heq : x = fun t ↦ (5 / 4 * Real.exp (-rate * t)) • (WithLp.toLp 2 ![1, 0] : E2) := by
            ext t j; fin_cases j <;> simp [x]
          rw [heq]
          exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
            continuous_id))).smul continuous_const
        have hl_cont : Continuous (fun t ↦ -lieDerivDrift plant z1 (x t)) := by
          have heq : (fun t ↦ -lieDerivDrift plant z1 (x t)) = fun t ↦
              ⟪x t - z1, (-rate) • x t⟫_ℝ := funext fun t ↦ by rw [lieDerivDrift_def, neg_neg]
          rw [heq]
          exact (hx_cont.sub continuous_const).inner
            ((continuous_const : Continuous (fun _ ↦ (-rate : ℝ))).smul hx_cont)
        have hh_cont : Continuous (fun t ↦ candidateBarrierH (1 / 4) z1 (x t)) :=
          (contDiff_candidateBarrierH (1 / 4) z1).continuous.comp hx_cont
        have hdiv : ContinuousOn
            (fun t ↦ -lieDerivDrift plant z1 (x t) / candidateBarrierH (1 / 4) z1 (x t))
            (Set.Ico 0 1) :=
          hl_cont.continuousOn.div hh_cont.continuousOn fun t ht ↦
            ne_of_gt (by linarith [hx_h_pos t ⟨ht.1, ht.2.le⟩])
        simpa [P] using (ContinuousOn.sup continuousOn_const hdiv).congr (by simpa using hEq)
      · have hi2 : (2 : ℕ) ≤ i := by omega
        exact continuousOn_const.congr fun t ht ↦ by
          have : (2 : ℝ) ≤ i := by exact_mod_cast hi2
          dsimp [P] at ht; dsimp [δStar]; rw [ite_eq_right (not_lt.mpr (by linarith [ht.1]))]
    · have hbar : 1 ≤ ODE.fxtBarR ((P.d ^ 2 - P.c ^ 2) / 2) k μ :=
        ODE.fxtBarR_ge_one (by norm_num [P]) (by norm_num [k]) (by norm_num [μ])
      have hle_one : δStar t / (2 * α) ≤ 1 := by
        dsimp [δStar]; split_ifs with ht1
        · have ht0 : 0 ≤ t := by
            have : (1 : ℝ) ≤ i := by exact_mod_cast hi
            dsimp [P] at ht; nlinarith [ht.1]
          have hh := hx_h_pos t ⟨ht0, ht1.le⟩
          have hx_norm : ‖x t‖ ≤ 5 / 4 := by
            have h1 : Real.exp (-rate * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            have hpos : 0 ≤ 5 / 4 * Real.exp (-rate * t) := by positivity
            rw [← Real.sqrt_sq (norm_nonneg _), show ‖x t‖ ^ 2 = (5 / 4 * Real.exp (-rate * t)) ^ 2
              by rw [e2_norm_sq]; simp [x], Real.sqrt_sq hpos]; nlinarith
          have hl : |lieDerivDrift plant z1 (x t)| ≤ 3 / 10 := by
            have hd : lieDerivDrift plant z1 (x t) = rate * ⟪x t - z1, x t⟫_ℝ := by
              rw [lieDerivDrift_def]; change -⟪x t - z1, (-rate) • x t⟫_ℝ = _
              rw [inner_smul_right]; ring
            rw [hd, abs_mul, abs_of_pos hrate_pos]
            have hcs := abs_real_inner_le_norm (x t - z1) (x t)
            have hp : ‖x t - z1‖ * ‖x t‖ ≤ (5 / 22) * (5 / 4) :=
              mul_le_mul (hx_dist t ⟨ht0, ht1.le⟩) hx_norm (norm_nonneg _) (by norm_num)
            nlinarith [mul_le_mul hrate_le (hcs.trans hp) (abs_nonneg _) (by norm_num)]
          have hneg_le : -lieDerivDrift plant z1 (x t) ≤ 3 / 10 := by linarith [(abs_le.mp hl).1]
          have hdiv_le := div_le_div₀ (by norm_num) hneg_le (by norm_num) hh
          exact (div_le_one (by norm_num [α])).mpr (max_le (by norm_num [α])
            (hdiv_le.trans (by norm_num [α] : (3 / 10 : ℝ) / (21 / 3872) ≤ 2 * α)))
        · norm_num [α]
      linarith
  · refine ⟨⟨Set.subset_univ _, fun z hz ↦ ?_⟩, fun z _ ↦ ?_⟩
    · convert hz using 2; ext j; simp [P, hAbar, Matrix.one_mulVec]
    · have hzx : WithLp.toLp 2 (zohA P.A P.T *ᵥ z.ofLp) = z := by
        ext j; simp [P, hAbar, Matrix.one_mulVec]
      rw [hzx, sub_self, norm_zero]; norm_num [P]
  · have hfeas0 : IsMpcFeasible P x₀ x₀ vStar := by
      rw [isMpcFeasible_iff, hAbar, hBbar]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, by simp [P], ?_⟩
      · fin_cases j; dsimp
        rw [e2_mpcStateSeq_zero, e2_mpcStateSeq_one, add_sub_cancel_left,
          ← sq_le_sq₀ (norm_nonneg _) (by norm_num [P]), e2_norm_sq]
        simp [P, vStar, v0Star]; norm_num
      · fin_cases j; dsimp
        rw [e2_mpcStateSeq_zero,
          Set.closedBall_pontryaginDiff_closedBall ctr (by norm_num [P]) (by norm_num [P]),
          Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num [P]),
          e2_norm_sq]
        simp [x₀, ctr, P]; norm_num
      · fin_cases j
        rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
          e2_norm_sq]
        simp [vStar, v0Star]; norm_num
      · rw [show Fin.last 1 = (1 : Fin 2) by rfl, e2_mpcStateSeq_one,
          Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num [P]),
          e2_norm_sq]
        simp [x₀, vStar, v0Star, ctr]; norm_num
    refine ⟨hfeas0, fun z0' v' hfeas' ↦ ?_⟩
    rw [isMpcFeasible_iff, hAbar, hBbar] at hfeas'
    have hz0'_xt : z0' ∈ Metric.closedBall ctr (7 / 4) := by
      have hpd : P.XT.pontryaginDiff (Metric.closedBall 0 P.c) =
          Metric.closedBall ctr (7 / 4) := by
        rw [show P.XT = Metric.closedBall ctr 2 by rfl, show P.c = 1 / 4 by rfl,
          Set.closedBall_pontryaginDiff_closedBall ctr (by norm_num) (by norm_num)]
        norm_num
      have := hfeas'.2.1 0
      rwa [Fin.castSucc_zero, e2_mpcStateSeq_zero, hpd] at this
    have hz0'_coord : 5 / 4 ≤ z0' 0 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz0'_xt
      have h0 := (abs_le.mp ((PiLp.norm_apply_le (z0' - ctr) 0).trans hz0'_xt)).1
      simp only [PiLp.sub_apply, ctr, Matrix.cons_val_zero] at h0; linarith
    have hz0'_nsq : 25 / 16 ≤ ‖z0'‖ ^ 2 := by rw [e2_norm_sq]; nlinarith [sq_nonneg (z0' 1)]
    rw [e2_mpcCost_one P hAbar hBbar rfl rfl rfl, e2_mpcCost_one P hAbar hBbar rfl rfl rfl]
    have hopt_val : ‖x₀‖ ^ 2 + 10 * ‖vStar 0‖ ^ 2 + ‖x₀ + vStar 0‖ ^ 2 =
        (21 / 11 : ℝ) * (25 / 16) := by
      rw [e2_norm_sq, e2_norm_sq, e2_norm_sq]; simp [x₀, vStar, v0Star]; norm_num
    have hcomp : (21 / 11 : ℝ) * ‖z0'‖ ^ 2 ≤ ‖z0'‖ ^ 2 + 10 * ‖v' 0‖ ^ 2 + ‖z0' + v' 0‖ ^ 2 := by
      rw [e2_norm_sq, e2_norm_sq, e2_norm_sq]; simp only [PiLp.add_apply]
      nlinarith [sq_nonneg (11 * (v' 0 0) + z0' 0), sq_nonneg (11 * (v' 0 1) + z0' 1)]
    linarith
  · rw [hAbar, hBbar, e2_mpcStateSeq_one]
    ext j; fin_cases j
    · simp [zSeq, vStar, x₀, v0Star, z1]; norm_num
    · simp [zSeq, vStar, x₀, v0Star, z1]
  · intro t ht
    have hds : δStar t =
        max (-1) (-lieDerivDrift plant z1 (x t) / candidateBarrierH (1 / 4) z1 (x t)) := by
      dsimp [δStar]; rw [ite_eq_left ht.2]
    have hq := e2_qp_drift_only (Au := boxAu) (bu := boxBu 10) (zNext := z1) (x := x t)
      (um := vStar 0) (c := 1 / 4) (α := α) (μ := μ) (by norm_num [μ])
      (hx_g0 t ⟨ht.1, ht.2.le⟩) (by linarith [hx_h_pos t ⟨ht.1, ht.2.le⟩])
      (by rw [mem_polytopicInputSet_box_iff]; simp [vStar, v0Star]; norm_num)
    simpa [cPen, ulStar, hds, show zSeq 1 = z1 by rfl, show P.c = 1 / 4 by rfl] using hq

/-- **Erratum 3b**: When `0 ∉ P.Um` (`P.Um = {w | |w 0 - 9/20| ≤ 1/10 ∧ |w 1| ≤ 1/10}`),
all other hypotheses of Theorem 1 (including `P.XF ⊆ P.XT ⊖ closedBall 0 P.c`) hold at step 0
(`x₀ = ![-1/8, 0]`, `z0* = ![-7/20, 0]`, `v0* = ![7/20, 0]`), yet at `t = 1 * P.T` the trajectory
reaches `x(P.T) = ![-(1/8) * exp(-1), 0]` where the high-level MPC FTOCP is infeasible. -/
theorem erratum3_theorem1_zero_not_in_Um_fails :
    ∃ (plant : ControlAffinePlant 2 2) (P : MpcProblem 2 2 1)
      (Au : Matrix (Fin 4) (Fin 2) ℝ) (bu : Fin 4 → ℝ)
      (zSeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (α μ k cPen : ℝ) (x₀ z0Star : EuclideanSpace ℝ (Fin 2))
      (vStar : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (ulStar : ℝ → EuclideanSpace ℝ (Fin 2)) (δStar : ℝ → ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < P.T ∧ 0 < P.c ∧ P.c < P.d ∧ 0 < cPen ∧
      P.Q.PosSemidef ∧ P.Qf.PosSemidef ∧ P.R.PosDef ∧
      P.Um ⊆ polytopicInputSet Au bu ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ P.Um ∧
      AssumQPFeasBd plant Au bu P.Um zSeq P.c ∧
      AssumLowLevelRepaired P.T P.c P.d α μ k ulStar δStar ∧
      Dynamics.IsPositiveInvariantSet (fun z ↦ WithLp.toLp 2 (zohA P.A P.T *ᵥ z.ofLp))
        (P.XT.pontryaginDiff (Metric.closedBall 0 P.c)) P.XF ∧
      (∀ z ∈ P.XF, ‖z - WithLp.toLp 2 (zohA P.A P.T *ᵥ z.ofLp)‖ ≤ P.d - P.c) ∧
      x₀ ∈ P.XT ∧ IsMpcOptimal P x₀ z0Star vStar ∧
      zSeq 1 = mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) z0Star vStar 1 ∧
      (∀ t ∈ Set.Ico 0 P.T,
        IsLowLevelQPOpt plant Au bu (zSeq 1) (x t) (vStar 0) P.c cPen α μ (ulStar t) (δStar t) ∧
        ∀ ul' δ', IsLowLevelQPOpt plant Au bu (zSeq 1) (x t) (vStar 0) P.c cPen α μ ul' δ' →
          ul' = ulStar t ∧ δ' = δStar t) ∧
      (∀ t ∈ Set.Ico 0 P.T, ∀ y, u t y = vStar 0 + ulStar t) ∧
      IsClosedLoopSol (closedLoopField plant u) x₀ x ∧
      ∀ z0' v', ¬ IsMpcFeasible P (x (1 * P.T)) z0' v' := by
  let x₀ : E2 := WithLp.toLp 2 ![-(1 / 8), 0]
  let z0Star : E2 := WithLp.toLp 2 ![-(7 / 20), 0]
  let v0Star : E2 := WithLp.toLp 2 ![7 / 20, 0]
  have hnormsq_lip : LocallyLipschitz (fun y : E2 ↦ ‖y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).locallyLipschitz
  let gAmp : E2 → ℝ := fun y ↦ 10 ^ 4 * max 0 (‖y‖ ^ 2 - (3 / 16 : ℝ) ^ 2)
  have hgAmp_lip : LocallyLipschitz gAmp :=
    locallyLipschitz_mul_real (LocallyLipschitz.const _)
      (locallyLipschitz_max_zero (hnormsq_lip.sub (LocallyLipschitz.const _)))
  let plant : ControlAffinePlant 2 2 :=
    { drift := fun y ↦ (-1 : ℝ) • y
      inputMat := fun y ↦ gAmp y • (1 : M22)
      drift_locLip := locallyLipschitz_smul_id (fun _ ↦ -1) (LocallyLipschitz.const _)
      inputMat_locLip := open scoped Matrix.Norms.L2Operator in
        locallyLipschitz_smul_const hgAmp_lip (1 : M22)
      drift_zero := by simp
      inputMat_zero := by simp [gAmp]; norm_num }
  let P : MpcProblem 2 2 1 :=
    { A := 0, B := 1, T := 1, c := 1 / 4, d := 1, Q := 1, Qf := 1, R := (10 : ℝ) • 1
      XT := Metric.closedBall 0 1, XF := {0}
      Um := {w : E2 | |w 0 - 9 / 20| ≤ 1 / 10 ∧ |w 1| ≤ 1 / 10} }
  let zSeq : ℕ → E2 := fun _ ↦ 0
  let α : ℝ := 8; let μ : ℝ := 2; let k : ℝ := 4 / 5; let cPen : ℝ := 1
  let vStar : Fin 1 → E2 := fun _ ↦ v0Star; let ulStar : ℝ → E2 := fun _ ↦ 0
  let x : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![-(1 / 8) * Real.exp (-1 * t), 0]
  let δStar : ℝ → ℝ := fun t ↦ if t < 1 then
    max (-1) (-lieDerivDrift plant 0 (x t) / candidateBarrierH (1 / 4) 0 (x t)) else 0
  let u : ℝ → E2 → E2 := fun t _ ↦ if t < 1 then v0Star + ulStar t else 0
  have hAbar : zohA P.A P.T = 1 := zohA_zero_one
  have hBbar : zohB P.A P.B P.T = 1 := zohB_zero_one
  have hx_nsq : ∀ t : ℝ, 0 ≤ t → ‖x t‖ ^ 2 ≤ 1 / 64 := fun t ht ↦ by
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    rw [e2_norm_sq]; simp [x]; nlinarith [mul_le_mul he he h0 (by norm_num)]
  have hx_h_pos : ∀ t : ℝ, 0 ≤ t → 3 / 128 ≤ candidateBarrierH (1 / 4) 0 (x t) := fun t ht ↦ by
    rw [candidateBarrierH_def, sub_zero]; linarith [hx_nsq t ht]
  have hx_g0 : ∀ t : ℝ, 0 ≤ t → plant.inputMat (x t) = 0 := fun t ht ↦ by
    change gAmp (x t) • (1 : M22) = 0
    have hm : max 0 (‖x t‖ ^ 2 - (3 / 16 : ℝ) ^ 2) = 0 := max_eq_left (by linarith [hx_nsq t ht])
    simp [gAmp, hm]
  have hdrift_nn : ∀ y : E2, lieDerivDrift plant 0 y = ‖y‖ ^ 2 := fun y ↦ by
    rw [lieDerivDrift_def, sub_zero]; change -⟪y, (-1 : ℝ) • y⟫_ℝ = _
    rw [inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hsol : IsClosedLoopSol (closedLoopField plant u) x₀ x :=
    exp_axis_isClosedLoopSol plant u (-(1 / 8)) (-1) (fun _ _ ↦ rfl) fun t ht ↦ by
      rw [hx_g0 t ht, gMulVec_zero_mat]
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  refine ⟨plant, P, boxAu, boxBu 10, zSeq, α, μ, k, cPen, x₀, z0Star, vStar, ulStar, δStar, u, x,
    by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [cPen],
    Matrix.PosSemidef.one, Matrix.PosSemidef.one, Matrix.PosDef.one.smul (by norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hAbar, hBbar, e2_mpcStateSeq_one]; ext j; fin_cases j <;> simp [zSeq, vStar, z0Star,
      v0Star], ?_, fun t ht _ ↦ by dsimp [u]; rw [ite_eq_left ht.2], hsol, ?_⟩
  · intro w hw; rw [mem_polytopicInputSet_box_iff]; dsimp [P] at hw
    have h0 := abs_le.mp hw.1
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hw.2.trans (by norm_num)⟩
  · intro h0; dsimp [P] at h0; norm_num at h0
  · intro i _ y hy um _
    rw [Metric.mem_sphere, dist_zero_right] at hy
    refine ⟨(-2 : ℝ) • y - um, ?_, ?_⟩
    · rw [mem_polytopicInputSet_box_iff, show (-2 : ℝ) • y - um + um = (-2 : ℝ) • y by abel]
      have hb : ∀ j : Fin 2, |((-2 : ℝ) • y) j| ≤ 1 := fun j ↦ by
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
        have hle : |y j| ≤ 1 / 4 := by
          simpa only [Real.norm_eq_abs, show P.c = 1 / 4 by rfl] using
            (PiLp.norm_apply_le y j).trans_eq hy
        linarith
      exact ⟨(hb 0).trans (by norm_num), (hb 1).trans (by norm_num)⟩
    · have hg : gAmp y = 10 ^ 4 * (7 / 256) := by
        dsimp [gAmp]; rw [hy, show P.c = 1 / 4 by rfl, show (1 / 4 : ℝ) ^ 2 - (3 / 16 : ℝ) ^ 2 =
          7 / 256 by norm_num, max_eq_right (by norm_num)]
      rw [show zSeq i = 0 by rfl, show um + ((-2 : ℝ) • y - um) = (-2 : ℝ) • y by abel, hdrift_nn,
        sub_zero, hy, show P.c = 1 / 4 by rfl]
      change 0 ≤ _ + (-⟪y, gMulVec (gAmp y • (1 : M22)) ((-2 : ℝ) • y)⟫_ℝ)
      rw [gMulVec_smul_one, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hy, hg,
        show P.c = 1 / 4 by rfl]; norm_num
  · rw [assumLowLevelRepaired_def]
    refine ⟨by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [μ], by norm_num [k],
      by norm_num [k], by norm_num [α], by norm_num [P, α, μ, k], by norm_num [P, k, μ],
      fun i hi ↦ ⟨continuousOn_const, ?_, fun t ht ↦ ?_⟩⟩
    · by_cases hi1 : i = 1
      · subst hi1
        have hEq : Set.EqOn δStar (fun t ↦
            max (-1) (-lieDerivDrift plant 0 (x t) / candidateBarrierH (1 / 4) 0 (x t)))
            (Set.Ico (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ)) := fun t ht ↦ by
          dsimp [δStar]; rw [ite_eq_left (by simpa using ht.2)]
        have hx_cont : Continuous x := by
          have heq : x = fun t ↦ (-(1 / 8) * Real.exp (-1 * t)) • (WithLp.toLp 2 ![1, 0] : E2) := by
            ext t j; fin_cases j <;> simp [x]
          rw [heq]
          exact (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).smul continuous_const
        have hl_cont : Continuous (fun t ↦ -lieDerivDrift plant 0 (x t)) := by
          have heq : (fun t ↦ -lieDerivDrift plant 0 (x t)) = fun t ↦ -(‖x t‖ ^ 2) :=
            funext fun t ↦ by rw [hdrift_nn]
          rw [heq]; exact ((continuous_norm.pow 2).comp hx_cont).neg
        have hh_cont : Continuous (fun t ↦ candidateBarrierH (1 / 4) 0 (x t)) :=
          (contDiff_candidateBarrierH (1 / 4) 0).continuous.comp hx_cont
        have hdiv : ContinuousOn
            (fun t ↦ -lieDerivDrift plant 0 (x t) / candidateBarrierH (1 / 4) 0 (x t))
            (Set.Ico 0 1) :=
          hl_cont.continuousOn.div hh_cont.continuousOn fun t ht ↦
            ne_of_gt (by linarith [hx_h_pos t ht.1])
        simpa [P] using (ContinuousOn.sup continuousOn_const hdiv).congr (by simpa using hEq)
      · have hi2 : (2 : ℕ) ≤ i := by omega
        exact continuousOn_const.congr fun t ht ↦ by
          have : (2 : ℝ) ≤ i := by exact_mod_cast hi2
          dsimp [P] at ht; dsimp [δStar]; rw [ite_eq_right (not_lt.mpr (by linarith [ht.1]))]
    · have hbar : 1 ≤ ODE.fxtBarR ((P.d ^ 2 - P.c ^ 2) / 2) k μ :=
        ODE.fxtBarR_ge_one (by norm_num [P]) (by norm_num [k]) (by norm_num [μ])
      have hle_zero : δStar t ≤ 0 := by
        dsimp [δStar]; split_ifs with ht1
        · have ht0 : 0 ≤ t := by
            have : (1 : ℝ) ≤ i := by exact_mod_cast hi
            dsimp [P] at ht; nlinarith [ht.1]
          have hnum : -lieDerivDrift plant 0 (x t) ≤ 0 := by
            rw [hdrift_nn]; exact neg_nonpos.mpr (sq_nonneg _)
          exact max_le (by norm_num) (div_nonpos_of_nonpos_of_nonneg hnum
            (by linarith [hx_h_pos t ht0]))
        · rfl
      have : δStar t / (2 * α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle_zero (by norm_num [α])
      linarith
  · refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · dsimp [P] at hz ⊢; subst hz
      rw [Set.closedBall_pontryaginDiff_closedBall 0 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) ≤ 1), Metric.mem_closedBall, dist_zero_right, norm_zero]
      norm_num
    · dsimp [P] at hz ⊢; subst hz
      change WithLp.toLp 2 (zohA 0 1 *ᵥ (0 : E2).ofLp) ∈ ({0} : Set E2)
      simp [Matrix.mulVec_zero]
  · intro z hz; dsimp [P] at hz; subst hz; simp [P, hAbar]; norm_num
  · rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num [P]),
      e2_norm_sq]
    simp [x₀]; norm_num
  · have hfeas0 : IsMpcFeasible P x₀ z0Star vStar := by
      rw [isMpcFeasible_iff, hAbar, hBbar]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
      · fin_cases j; dsimp
        rw [e2_mpcStateSeq_zero, e2_mpcStateSeq_one, add_sub_cancel_left,
          ← sq_le_sq₀ (norm_nonneg _) (by norm_num [P]), e2_norm_sq]
        simp [P, vStar, v0Star]; norm_num
      · fin_cases j; dsimp
        rw [e2_mpcStateSeq_zero, show P.XT = Metric.closedBall 0 1 by rfl,
          show P.c = 1 / 4 by rfl,
          Set.closedBall_pontryaginDiff_closedBall 0 (by norm_num) (by norm_num),
          Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
          e2_norm_sq]
        simp [z0Star]; norm_num
      · fin_cases j; dsimp [P, vStar, v0Star]; norm_num
      · rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num [P]),
          e2_norm_sq]
        simp [z0Star, x₀, P]; norm_num
      · rw [show Fin.last 1 = (1 : Fin 2) by rfl, e2_mpcStateSeq_one]
        ext j; fin_cases j <;> simp [z0Star, vStar, v0Star]
    refine ⟨hfeas0, fun z0' v' hfeas' ↦ ?_⟩
    rw [isMpcFeasible_iff, hAbar, hBbar] at hfeas'
    have hxf : z0' + v' 0 = 0 := by
      have := hfeas'.2.2.2.2; rwa [show Fin.last 1 = (1 : Fin 2) by rfl, e2_mpcStateSeq_one] at this
    have hz_eq : z0' = -v' 0 := eq_neg_of_add_eq_zero_left hxf
    have hv_lb : 7 / 20 ≤ v' 0 0 := by
      have hv := (hfeas'.2.2.1 0).1; dsimp [P] at hv; linarith [(abs_le.mp hv).1]
    have hv_nsq : (7 / 20 : ℝ) ^ 2 ≤ ‖v' 0‖ ^ 2 := by
      rw [e2_norm_sq]; nlinarith [sq_nonneg (v' 0 1)]
    rw [e2_mpcCost_one P hAbar hBbar rfl rfl rfl, e2_mpcCost_one P hAbar hBbar rfl rfl rfl,
      hz_eq, norm_neg, neg_add_cancel, norm_zero]
    have hv0_nsq : ‖vStar 0‖ ^ 2 = (7 / 20 : ℝ) ^ 2 := by
      rw [e2_norm_sq]; simp [vStar, v0Star]
    have hopt_val : ‖z0Star‖ ^ 2 + 10 * ‖vStar 0‖ ^ 2 + ‖z0Star + vStar 0‖ ^ 2 =
        11 * (7 / 20 : ℝ) ^ 2 := by
      rw [e2_norm_sq, e2_norm_sq, e2_norm_sq]; simp [z0Star, vStar, v0Star]; norm_num
    nlinarith
  · intro t ht
    have hds : δStar t =
        max (-1) (-lieDerivDrift plant 0 (x t) / candidateBarrierH (1 / 4) 0 (x t)) := by
      dsimp [δStar]; rw [ite_eq_left ht.2]
    simpa [cPen, ulStar, hds, show zSeq 1 = 0 by rfl, show P.c = 1 / 4 by rfl] using
      e2_qp_drift_only (by norm_num [μ]) (hx_g0 t ht.1)
        (by linarith [hx_h_pos t ht.1])
        (by rw [mem_polytopicInputSet_box_iff]; simp [vStar, v0Star]; norm_num)
  · intro z0' v' hfeas'
    rw [isMpcFeasible_iff, hAbar, hBbar] at hfeas'
    have hxf : z0' + v' 0 = 0 := by
      have := hfeas'.2.2.2.2; rwa [show Fin.last 1 = (1 : Fin 2) by rfl, e2_mpcStateSeq_one] at this
    have hz0 : z0' 0 ≤ -(7 / 20) := by
      have hv := (hfeas'.2.2.1 0).1; dsimp [P] at hv
      have h0 : z0' 0 + v' 0 0 = 0 := congr_fun (congrArg WithLp.ofLp hxf) 0
      linarith [(abs_le.mp hv).1]
    have hexp1 : Real.exp (-1) < 1 / 2 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    have hx1_coord : -(1 / 16 : ℝ) < (x (1 * P.T)) 0 := by
      dsimp only [x, P]; rw [mul_one]; simp only [Matrix.cons_val_zero]; linarith
    have hdist : ‖z0' - x (1 * P.T)‖ ≤ 1 / 4 := by
      simpa [P, dist_zero_right] using Metric.mem_closedBall.mp hfeas'.2.2.2.1
    have hcomp : |(z0' - x (1 * P.T)) 0| ≤ 1 / 4 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (z0' - x (1 * P.T)) 0).trans hdist
    rw [PiLp.sub_apply, abs_le] at hcomp; linarith [hcomp.1]

end Erratum3

end Papers.arxiv_2103_03695
