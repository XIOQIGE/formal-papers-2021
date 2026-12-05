module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.Transposition

import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Boundary Null and Exact Controllability (`Section 4`, Part 2: `Theorems 5.5` & `5.6`)

This module completes Section 4 (`main.tex:1096-1106, 1188-1244`) of `arXiv:2103.08260`:
* Reachable state set `reachableSet`, `Definition 5.1` (`IsBoundaryNullControllable`),
  `Definition 5.1a` (`IsBoundaryExactlyControllable`), and the equivalence `Remark`
  (`isBoundaryExactlyControllable_iff_isBoundaryNullControllable`, `main.tex:1104-1106`) via
  linearity and time-reversibility of the homogeneous wave group.
* Hilbert Uniqueness Method (HUM) bilinear form `humBilin` (`main.tex:1198-1201`), its continuity
  and coercivity (`isCoercive_humBilin_of_observable`, `isCoercive_humBilin_of_gt_criticalTime`),
  explicit HUM controls `f_c = -w_x(·, c)` and `f_d = w_x(·, d)` (`(5.8)`–`(5.9)`), and
  `Theorem 5.5` (`isBoundaryNullControllable_of_gt_criticalTime`,
  `isBoundaryExactlyControllable_of_gt_criticalTime`, `main.tex:1189-1225`).
* One-sided boundary controllability at `x = d` (`f_c ≡ 0`), right-side HUM bilinear form
  `rightHumBilin`, and `Theorem 5.6` (`isRightSideBoundaryNullControllable_of_coercive` and its
  `H¹_{a,0}(Ω)` specialization, `main.tex:1229-1242`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter Function MeasureTheory Set TopologicalSpace TauCeti TauCeti.Semigroups
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### `Definitions 5.1`, `5.1a` and Equivalence `Remark` (`main.tex:1096-1106`) -/

section ControllabilityDefs

variable {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)

/-- Set of terminal states `(y(T), y_t(T)) ∈ L²(Ω) × V⁻¹_a(Ω)` reachable in time `T > 0` from
initial data `(y₀, y₁)` by controls `f_c, f_d ∈ L²(0, T)` (`main.tex:1098, 1102`). -/
@[expose] def reachableSet {T : ℝ} (hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V) :
    Set (Lp ℝ 2 (volume.restrict D.omega) × V1aDual V) :=
  { p | ∃ (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T)))
      (y : ℝ → Lp ℝ 2 (volume.restrict D.omega)) (y' : ℝ → V1aDual V),
      IsTranspositionSolution V hT y₀ y₁ fc fd y y' ∧ y T = p.1 ∧ y' T = p.2 }

/-- `Definition 5.1` (`main.tex:1096-1099`): `(5.1.a)`–`(5.1.d)` is boundary null controllable in
time `T > 0` if for every `(y₀, y₁) ∈ L²(Ω) × V⁻¹_a(Ω)`, `(0, 0)` belongs to the reachable set. -/
@[expose] def IsBoundaryNullControllable {T : ℝ} (hT : 0 < T) : Prop :=
  ∀ (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V),
    (0, 0) ∈ reachableSet V hT y₀ y₁

/-- `Definition 5.1a` (`main.tex:1100-1103`): `(5.1.a)`–`(5.1.d)` is boundary exactly controllable
in time `T > 0` if for every `(y₀, y₁) ∈ L²(Ω) × V⁻¹_a(Ω)`, the reachable set coincides with
`L²(Ω) × V⁻¹_a(Ω)`. -/
@[expose] def IsBoundaryExactlyControllable {T : ℝ} (hT : 0 < T) : Prop :=
  ∀ (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V),
    reachableSet V hT y₀ y₁ = Set.univ

/-- Uncontrolled (`f_c = 0, f_d = 0`) backward-reversibility lemma: every target state
`(y_T, y'_T) ∈ L²(Ω) × V⁻¹_a(Ω)` at time `T` is reached with zero controls from a unique initial
state `(ỹ₀, ỹ₁) ∈ L²(Ω) × V⁻¹_a(Ω)`. -/
lemma exists_zero_control_reaching {T : ℝ} (hT : 0 < T)
    (y_T : Lp ℝ 2 (volume.restrict D.omega)) (y'_T : V1aDual V) :
    ∃ (y₀_rev : Lp ℝ 2 (volume.restrict D.omega)) (y₁_rev : V1aDual V),
      transpositionState V hT y₀_rev y₁_rev 0 0 T = y_T ∧
        transpositionVel V hT y₀_rev y₁_rev 0 0 T = y'_T := by
  let Z_T : StateSpace V := StateSpace.mk ((ellipticDualIso V).symm y'_T) (-y_T)
  let Z₀ : StateSpace V := waveGroup V (-T) Z_T
  let y₀_rev : Lp ℝ 2 (volume.restrict D.omega) := -Z₀.vel
  let y₁_rev : V1aDual V := ellipticDualIso V Z₀.disp
  refine ⟨y₀_rev, y₁_rev, ?_, ?_⟩
  · apply ext_inner_right ℝ
    intro w
    have hsol := isTranspositionSolution_transposition V hT y₀_rev y₁_rev 0 0
    have hterm := hsol.terminal_eq (StateSpace.mk 0 w)
    rw [StateSpace.disp_mk, StateSpace.vel_mk, map_zero, zero_sub] at hterm
    have hint_R : ∫ t in Ioo 0 T, (0 : Lp ℝ 2 (volume.restrict (Ioo 0 T))) t *
        backwardTraceRightCLM V hT (StateSpace.mk 0 w) t = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 T))] with t ht
      dsimp only [Pi.zero_apply] at ht ⊢
      rw [ht, zero_mul]
    have hint_L : ∫ t in Ioo 0 T, (0 : Lp ℝ 2 (volume.restrict (Ioo 0 T))) t *
        backwardTraceLeftCLM V hT (StateSpace.mk 0 w) t = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 T))] with t ht
      dsimp only [Pi.zero_apply] at ht ⊢
      rw [ht, zero_mul]
    rw [hint_R, hint_L, mul_zero, mul_zero, sub_zero, add_zero, backwardOrbit_zero] at hterm
    have hZ_eq : StateSpace.mk ((ellipticDualIso V).symm y₁_rev) (-y₀_rev) = Z₀ := by
      dsimp only [y₁_rev, y₀_rev]
      rw [LinearIsometryEquiv.symm_apply_apply, neg_neg, StateSpace.mk_disp_vel]
    have hip : y₁_rev (waveGroup V (-T) (StateSpace.mk 0 w)).disp -
        ⟪y₀_rev, (waveGroup V (-T) (StateSpace.mk 0 w)).vel⟫_ℝ = -⟪y_T, w⟫_ℝ := by
      calc
        y₁_rev (waveGroup V (-T) (StateSpace.mk 0 w)).disp -
            ⟪y₀_rev, (waveGroup V (-T) (StateSpace.mk 0 w)).vel⟫_ℝ
            = ⟪StateSpace.mk ((ellipticDualIso V).symm y₁_rev) (-y₀_rev),
                waveGroup V (-T) (StateSpace.mk 0 w)⟫_ℝ := by
              rw [StateSpace.inner_eq, StateSpace.disp_mk, StateSpace.vel_mk,
                inner_ellipticDualIso_symm]
              dsimp only [y₀_rev]; rw [neg_neg, inner_neg_left]; ring
        _ = ⟪Z₀, waveGroup V (-T) (StateSpace.mk 0 w)⟫_ℝ := by rw [hZ_eq]
        _ = ⟪waveGroup V T Z₀, StateSpace.mk 0 w⟫_ℝ := (inner_waveGroup_eq_neg V T Z₀ _).symm
        _ = ⟪Z_T, StateSpace.mk 0 w⟫_ℝ := by
              dsimp only [Z₀]; rw [(waveGroup V).map_apply_map_neg_apply]
        _ = -⟪y_T, w⟫_ℝ := by
              dsimp only [Z_T]
              rw [StateSpace.inner_eq, StateSpace.disp_mk, StateSpace.disp_mk,
                StateSpace.vel_mk, StateSpace.vel_mk, inner_zero_right, zero_add, inner_neg_left]
    linarith
  · ext v
    have hsol := isTranspositionSolution_transposition V hT y₀_rev y₁_rev 0 0
    have hterm := hsol.terminal_eq (StateSpace.mk v 0)
    rw [StateSpace.disp_mk, StateSpace.vel_mk, inner_zero_right, sub_zero] at hterm
    have hint_R : ∫ t in Ioo 0 T, (0 : Lp ℝ 2 (volume.restrict (Ioo 0 T))) t *
        backwardTraceRightCLM V hT (StateSpace.mk v 0) t = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 T))] with t ht
      dsimp only [Pi.zero_apply] at ht ⊢
      rw [ht, zero_mul]
    have hint_L : ∫ t in Ioo 0 T, (0 : Lp ℝ 2 (volume.restrict (Ioo 0 T))) t *
        backwardTraceLeftCLM V hT (StateSpace.mk v 0) t = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 T))] with t ht
      dsimp only [Pi.zero_apply] at ht ⊢
      rw [ht, zero_mul]
    rw [hint_R, hint_L, mul_zero, mul_zero, sub_zero, add_zero, backwardOrbit_zero] at hterm
    have hZ_eq : StateSpace.mk ((ellipticDualIso V).symm y₁_rev) (-y₀_rev) = Z₀ := by
      dsimp only [y₁_rev, y₀_rev]
      rw [LinearIsometryEquiv.symm_apply_apply, neg_neg, StateSpace.mk_disp_vel]
    rw [hterm]
    calc
      y₁_rev (waveGroup V (-T) (StateSpace.mk v 0)).disp -
          ⟪y₀_rev, (waveGroup V (-T) (StateSpace.mk v 0)).vel⟫_ℝ
          = ⟪Z₀, waveGroup V (-T) (StateSpace.mk v 0)⟫_ℝ := by
            rw [← hZ_eq, StateSpace.inner_eq, StateSpace.disp_mk, StateSpace.vel_mk,
              inner_ellipticDualIso_symm]
            dsimp only [y₀_rev]; rw [neg_neg, inner_neg_left]; ring
      _ = ⟪waveGroup V T Z₀, StateSpace.mk v 0⟫_ℝ := (inner_waveGroup_eq_neg V T Z₀ _).symm
      _ = ⟪Z_T, StateSpace.mk v 0⟫_ℝ := by
            dsimp only [Z₀]; rw [(waveGroup V).map_apply_map_neg_apply]
      _ = y'_T v := by
            dsimp only [Z_T]
            rw [StateSpace.inner_eq, StateSpace.disp_mk, StateSpace.disp_mk,
              StateSpace.vel_mk, StateSpace.vel_mk,
              inner_zero_right, add_zero, inner_ellipticDualIso_symm]

/-- `Remark` (`main.tex:1104-1106`): by linearity and time-reversibility of `(5.1.a)`–`(5.1.d)`,
boundary exact controllability in time `T > 0` is equivalent to boundary null controllability in
time `T > 0`. -/
theorem isBoundaryExactlyControllable_iff_isBoundaryNullControllable {T : ℝ} (hT : 0 < T) :
    IsBoundaryExactlyControllable V hT ↔ IsBoundaryNullControllable V hT := by
  refine ⟨fun hex y₀ y₁ ↦ ?_, fun hnull y₀ y₁ ↦ ?_⟩
  · rw [hex y₀ y₁]; exact mem_univ (0, 0)
  · ext ⟨y_T, y'_T⟩
    simp only [mem_univ, iff_true]
    obtain ⟨y₀_rev, y₁_rev, hy_rev, hy'_rev⟩ := exists_zero_control_reaching V hT y_T y'_T
    obtain ⟨fc, fd, y_n, y'_n, hsol_n, hy_n0, hy'_n0⟩ := hnull (y₀ - y₀_rev) (y₁ - y₁_rev)
    have huniq_n := hsol_n.unique
      (isTranspositionSolution_transposition V hT (y₀ - y₀_rev) (y₁ - y₁_rev) fc fd)
    have hT_mem : T ∈ Icc 0 T := right_mem_Icc.2 hT.le
    have hstate_n : transpositionState V hT (y₀ - y₀_rev) (y₁ - y₁_rev) fc fd T = 0 :=
      (huniq_n.1 hT_mem).symm.trans hy_n0
    have hvel_n : transpositionVel V hT (y₀ - y₀_rev) (y₁ - y₁_rev) fc fd T = 0 :=
      (huniq_n.2 hT_mem).symm.trans hy'_n0
    have hlin := transposition_linear V hT 1 1 (y₀ - y₀_rev) y₀_rev (y₁ - y₁_rev) y₁_rev
      fc 0 fd 0 T
    simp only [one_smul, sub_add_cancel, add_zero] at hlin
    refine ⟨fc, fd, transpositionState V hT y₀ y₁ fc fd, transpositionVel V hT y₀ y₁ fc fd,
      isTranspositionSolution_transposition V hT y₀ y₁ fc fd, ?_, ?_⟩
    · rw [hlin.1, hstate_n, hy_rev, zero_add]
    · rw [hlin.2, hvel_n, hy'_rev, zero_add]

end ControllabilityDefs

/-! ### HUM operator `Λ`, `Theorem 5.5` (two-sided), and `Theorem 5.6` (one-sided) -/

section HUMAndMainTheorems

variable {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)

/-- Two-sided HUM continuous bilinear form `Λ` on `\mathcal{H}_a = V¹_{a,0}(Ω) ×₂ L²(Ω)`
(`main.tex:1198-1201`):
`Λ(W_T, W'_T) = a(c) ∫_0^T w_x(t, c) w'_x(t, c) dt + a(d) ∫_0^T w_x(t, d) w'_x(t, d) dt`. -/
def humBilin {T : ℝ} (hT : 0 < T) : StateSpace V →L[ℝ] StateSpace V →L[ℝ] ℝ :=
  let trL := backwardTraceLeftCLM V hT
  let trR := backwardTraceRightCLM V hT
  let B₀ : StateSpace V →ₗ[ℝ] StateSpace V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun U Z ↦ W.a D.c * ⟪trL U, trL Z⟫_ℝ + W.a D.d * ⟪trR U, trR Z⟫_ℝ)
      (fun U₁ U₂ Z ↦ by rw [map_add, inner_add_left, map_add, inner_add_left]; ring)
      (fun k U Z ↦ by
        rw [map_smul, real_inner_smul_left, map_smul, real_inner_smul_left, smul_eq_mul]; ring)
      (fun U Z₁ Z₂ ↦ by rw [map_add, inner_add_right, map_add, inner_add_right]; ring)
      (fun k U Z ↦ by
        rw [map_smul, real_inner_smul_right, map_smul, real_inner_smul_right, smul_eq_mul]; ring)
  B₀.mkContinuous₂ (W.a D.c * ‖trL‖ ^ 2 + W.a D.d * ‖trR‖ ^ 2) fun U Z ↦ by
    dsimp only [B₀, LinearMap.mk₂_apply]
    have hac : 0 ≤ W.a D.c := (W.a_pos D.c (left_mem_Icc.2 D.c_le_d) D.hc_lt_one.ne).le
    have had : 0 ≤ W.a D.d := (W.a_pos D.d (right_mem_Icc.2 D.c_le_d) D.one_lt_hd.ne').le
    have h1 : |W.a D.c * ⟪trL U, trL Z⟫_ℝ| ≤ (W.a D.c * ‖trL‖ ^ 2) * ‖U‖ * ‖Z‖ := by
      rw [abs_mul, abs_of_nonneg hac]
      have hcs := (abs_real_inner_le_norm (trL U) (trL Z)).trans
        (mul_le_mul (trL.le_opNorm U) (trL.le_opNorm Z) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      calc
        W.a D.c * |⟪trL U, trL Z⟫_ℝ|
            ≤ W.a D.c * ((‖trL‖ * ‖U‖) * (‖trL‖ * ‖Z‖)) := mul_le_mul_of_nonneg_left hcs hac
        _ = (W.a D.c * ‖trL‖ ^ 2) * ‖U‖ * ‖Z‖ := by ring
    have h2 : |W.a D.d * ⟪trR U, trR Z⟫_ℝ| ≤ (W.a D.d * ‖trR‖ ^ 2) * ‖U‖ * ‖Z‖ := by
      rw [abs_mul, abs_of_nonneg had]
      have hcs := (abs_real_inner_le_norm (trR U) (trR Z)).trans
        (mul_le_mul (trR.le_opNorm U) (trR.le_opNorm Z) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      calc
        W.a D.d * |⟪trR U, trR Z⟫_ℝ|
            ≤ W.a D.d * ((‖trR‖ * ‖U‖) * (‖trR‖ * ‖Z‖)) := mul_le_mul_of_nonneg_left hcs had
        _ = (W.a D.d * ‖trR‖ ^ 2) * ‖U‖ * ‖Z‖ := by ring
    rw [Real.norm_eq_abs]
    calc
      |W.a D.c * ⟪trL U, trL Z⟫_ℝ + W.a D.d * ⟪trR U, trR Z⟫_ℝ|
          ≤ |W.a D.c * ⟪trL U, trL Z⟫_ℝ| + |W.a D.d * ⟪trR U, trR Z⟫_ℝ| := abs_add_le _ _
      _ ≤ (W.a D.c * ‖trL‖ ^ 2) * ‖U‖ * ‖Z‖ + (W.a D.d * ‖trR‖ ^ 2) * ‖U‖ * ‖Z‖ := add_le_add h1 h2
      _ = (W.a D.c * ‖trL‖ ^ 2 + W.a D.d * ‖trR‖ ^ 2) * ‖U‖ * ‖Z‖ := by ring

lemma humBilin_apply {T : ℝ} (hT : 0 < T) (U Z : StateSpace V) :
    humBilin V hT U Z =
      W.a D.c * (∫ t in Ioo 0 T, backwardTraceLeftCLM V hT U t * backwardTraceLeftCLM V hT Z t) +
        W.a D.d * ∫ t in Ioo 0 T, backwardTraceRightCLM V hT U t * backwardTraceRightCLM V hT Z t :=
  by
    unfold humBilin
    rw [LinearMap.mkContinuous₂_apply]
    dsimp only [LinearMap.mk₂_apply]
    rw [L2.inner_def, L2.inner_def]
    congr 2 <;> refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_) <;>
      · dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Coercivity of `humBilin V hT` whenever `(2.5.a)`–`(2.5.d)` is boundary `V¹_a`-observable in
time `T` (`main.tex:1202-1203`). -/
theorem isCoercive_humBilin_of_observable {T : ℝ} (hT : 0 < T)
    (hobs : IsBoundaryObservable V hT) : IsCoercive (humBilin V hT) := by
  obtain ⟨C, hC_pos, hC⟩ := hobs
  let m : ℝ := min (W.a D.c) (W.a D.d)
  have hm_pos : 0 < m := lt_min
    (W.a_pos D.c (left_mem_Icc.2 D.c_le_d) D.hc_lt_one.ne)
    (W.a_pos D.d (right_mem_Icc.2 D.c_le_d) D.one_lt_hd.ne')
  refine ⟨m * C / 2, by positivity, fun W_T ↦ ?_⟩
  rw [humBilin_apply]
  have hsqL : ∫ t in Ioo 0 T, backwardTraceLeftCLM V hT W_T t * backwardTraceLeftCLM V hT W_T t =
      ∫ t in Ioo 0 T, (backwardTraceLeftCLM V hT W_T t) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ (sq _).symm)
  have hsqR : ∫ t in Ioo 0 T, backwardTraceRightCLM V hT W_T t * backwardTraceRightCLM V hT W_T t =
      ∫ t in Ioo 0 T, (backwardTraceRightCLM V hT W_T t) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ (sq _).symm)
  rw [hsqL, hsqR]
  have hb := backward_observability_of_constant V hT hC W_T
  rw [waveEnergy_eq_half_norm_sq] at hb
  have hm_le : m * ((∫ t in Ioo 0 T, (backwardTraceLeftCLM V hT W_T t) ^ 2) +
        ∫ t in Ioo 0 T, (backwardTraceRightCLM V hT W_T t) ^ 2) ≤
      W.a D.c * (∫ t in Ioo 0 T, (backwardTraceLeftCLM V hT W_T t) ^ 2) +
        W.a D.d * ∫ t in Ioo 0 T, (backwardTraceRightCLM V hT W_T t) ^ 2 := by
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hb hm_pos.le
  calc
    m * C / 2 * ‖W_T‖ * ‖W_T‖ = m * (C * ((1 / 2 : ℝ) * ‖W_T‖ ^ 2)) := by ring
    _ ≤ W.a D.c * (∫ t in Ioo 0 T, (backwardTraceLeftCLM V hT W_T t) ^ 2) +
          W.a D.d * ∫ t in Ioo 0 T, (backwardTraceRightCLM V hT W_T t) ^ 2 := hmul.trans hm_le

/-- Target linear functional `Ŵ_T ↦ ⟨y₁, ŵ(0)⟩ - ∫_Ω y₀ ŵ_t(0) dx` on `\mathcal{H}_a` in the HUM
variational equation (`main.tex:1204`). -/
def humTargetFunctional (T : ℝ) (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V) :
    StrongDual ℝ (StateSpace V) :=
  (y₁.comp ((StateSpace.dispL V).comp (waveGroup V (-T)))) -
    ((innerSL ℝ y₀).comp ((StateSpace.velL V).comp (waveGroup V (-T))))

lemma humTargetFunctional_apply (T : ℝ)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V) (W_T : StateSpace V) :
    humTargetFunctional V T y₀ y₁ W_T =
      y₁ (backwardOrbit V T W_T 0).disp - ⟪y₀, (backwardOrbit V T W_T 0).vel⟫_ℝ := by
  dsimp only [humTargetFunctional]
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, StateSpace.dispL_apply, StateSpace.velL_apply,
    innerSL_apply_apply, backwardOrbit_zero]

/-- Explicit HUM control synthesis from coercivity of `humBilin V hT` (`(5.8)`–`(5.9)`,
`main.tex:1203-1225`): solving `humBilin V hT W_T Ŵ_T = humTargetFunctional V T y₀ y₁ Ŵ_T` via
Lax–Milgram and setting `f_c = -w_x(·, c)`, `f_d = w_x(·, d)` steers `(y₀, y₁)` to `(0, 0)` at
time `T`. -/
theorem exists_hum_controls_of_coercive {T : ℝ} (hT : 0 < T)
    (hcoer : IsCoercive (humBilin V hT))
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V) :
    ∃! W_T : StateSpace V,
      (∀ Z : StateSpace V, humBilin V hT W_T Z = humTargetFunctional V T y₀ y₁ Z) ∧
      transpositionState V hT y₀ y₁ (-backwardTraceLeftCLM V hT W_T)
        (backwardTraceRightCLM V hT W_T) T = 0 ∧
      transpositionVel V hT y₀ y₁ (-backwardTraceLeftCLM V hT W_T)
        (backwardTraceRightCLM V hT W_T) T = 0 := by
  obtain ⟨W_T, hW_T, hW_uniq⟩ := hcoer.existsUnique_forall_eq (humTargetFunctional V T y₀ y₁)
  let fc := -backwardTraceLeftCLM V hT W_T
  let fd := backwardTraceRightCLM V hT W_T
  have hzero_pair : ∀ Z : StateSpace V,
      transpositionVel V hT y₀ y₁ fc fd T Z.disp -
        ⟪transpositionState V hT y₀ y₁ fc fd T, Z.vel⟫_ℝ = 0 := fun Z ↦ by
    have h59 := (isTranspositionSolution_transposition V hT y₀ y₁ fc fd).terminal_eq Z
    have h58 := hW_T Z
    rw [humBilin_apply, humTargetFunctional_apply] at h58
    have hfc_int : ∫ t in Ioo 0 T, fc t * backwardTraceLeftCLM V hT Z t =
        -∫ t in Ioo 0 T, backwardTraceLeftCLM V hT W_T t * backwardTraceLeftCLM V hT Z t := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (backwardTraceLeftCLM V hT W_T)] with t ht
      dsimp only [fc, Pi.neg_apply] at ht ⊢
      rw [ht]; ring
    dsimp only [fd] at h59
    rw [hfc_int] at h59
    linarith
  have hst0 : transpositionState V hT y₀ y₁ fc fd T = 0 := by
    apply ext_inner_right ℝ
    intro w
    have h := hzero_pair (StateSpace.mk 0 w)
    rw [StateSpace.disp_mk, StateSpace.vel_mk, map_zero, zero_sub] at h
    rw [inner_zero_left]; linarith
  have hvl0 : transpositionVel V hT y₀ y₁ fc fd T = 0 := by
    ext v
    have h := hzero_pair (StateSpace.mk v 0)
    rw [StateSpace.disp_mk, StateSpace.vel_mk, inner_zero_right, sub_zero] at h
    exact h
  refine ⟨W_T, ⟨hW_T, hst0, hvl0⟩, fun W' hW' ↦ hW_uniq W' hW'.1⟩

/-- Boundary `V¹_a`-observability in time `T > 0` implies boundary null controllability in time
`T > 0`. -/
theorem isBoundaryNullControllable_of_observable {T : ℝ} (hT : 0 < T)
    (hobs : IsBoundaryObservable V hT) : IsBoundaryNullControllable V hT := by
  have hcoer := isCoercive_humBilin_of_observable V hT hobs
  intro y₀ y₁
  obtain ⟨W_T, ⟨-, hst0, hvl0⟩, -⟩ := exists_hum_controls_of_coercive V hT hcoer y₀ y₁
  exact ⟨-backwardTraceLeftCLM V hT W_T, backwardTraceRightCLM V hT W_T,
    transpositionState V hT y₀ y₁ (-backwardTraceLeftCLM V hT W_T)
      (backwardTraceRightCLM V hT W_T),
    transpositionVel V hT y₀ y₁ (-backwardTraceLeftCLM V hT W_T)
      (backwardTraceRightCLM V hT W_T),
    isTranspositionSolution_transposition V hT y₀ y₁ _ _, hst0, hvl0⟩

/-- **`Theorem 5.5`** (`main.tex:1189-1192`): under `(i)`–`(iii)`, `μ_{1,a}, μ_{2,a} < 2`, and the
outer log-derivative bounds `(4.0.1)`–`(4.0.2)`, for every `T > T_a`
(`criticalObservabilityTime W`), the degenerate system `(5.1.a)`–`(5.1.d)` is boundary null
controllable in time `T`. -/
theorem isBoundaryNullControllable_of_gt_criticalTime
    (hμ1 : W.mu1 < 2) (hμ2 : W.mu2 < 2) (hlog : HasOuterLogDerivBounds W)
    {T : ℝ} (hT_gt : criticalObservabilityTime W < T) :
    let hT : 0 < T := (criticalObservabilityTime_pos hμ1 hμ2).trans hT_gt
    IsBoundaryNullControllable V hT := by
  dsimp only
  let hT : 0 < T := (criticalObservabilityTime_pos hμ1 hμ2).trans hT_gt
  exact isBoundaryNullControllable_of_observable V hT
    (isBoundaryObservable_of_gt_criticalTime V hμ1 hμ2 hlog hT_gt).1

/-- Boundary exact controllability corollary of **`Theorem 5.5`** and the Equivalence `Remark`
(`main.tex:1104-1106, 1189-1192`): for every `T > T_a`, `(5.1.a)`–`(5.1.d)` is boundary exactly
controllable in time `T`. -/
theorem isBoundaryExactlyControllable_of_gt_criticalTime
    (hμ1 : W.mu1 < 2) (hμ2 : W.mu2 < 2) (hlog : HasOuterLogDerivBounds W)
    {T : ℝ} (hT_gt : criticalObservabilityTime W < T) :
    let hT : 0 < T := (criticalObservabilityTime_pos hμ1 hμ2).trans hT_gt
    IsBoundaryExactlyControllable V hT := by
  dsimp only
  let hT : 0 < T := (criticalObservabilityTime_pos hμ1 hμ2).trans hT_gt
  exact (isBoundaryExactlyControllable_iff_isBoundaryNullControllable V hT).2
    (isBoundaryNullControllable_of_gt_criticalTime V hμ1 hμ2 hlog hT_gt)

/-! ### One-sided boundary controllability at `x = d` (`Theorem 5.6`, `main.tex:1229-1242`) -/

/-- One-sided boundary null controllability at `x = d` (`f_c ≡ 0`, `main.tex:1228, 1241`). -/
@[expose] def IsRightSideBoundaryNullControllable {T : ℝ} (hT : 0 < T) : Prop :=
  ∀ (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V),
    ∃ (fd : Lp ℝ 2 (volume.restrict (Ioo 0 T)))
      (y : ℝ → Lp ℝ 2 (volume.restrict D.omega)) (y' : ℝ → V1aDual V),
      IsTranspositionSolution V hT y₀ y₁ 0 fd y y' ∧ y T = 0 ∧ y' T = 0

/-- Right-side HUM continuous bilinear form
`Λ(W_T, W'_T) = a(d) ∫_0^T w_x(t, d) w'_x(t, d) dt` (`main.tex:1233-1234`). -/
def rightHumBilin {T : ℝ} (hT : 0 < T) : StateSpace V →L[ℝ] StateSpace V →L[ℝ] ℝ :=
  let trR := backwardTraceRightCLM V hT
  let B₀ : StateSpace V →ₗ[ℝ] StateSpace V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun U Z ↦ W.a D.d * ⟪trR U, trR Z⟫_ℝ)
      (fun U₁ U₂ Z ↦ by rw [map_add, inner_add_left]; ring)
      (fun k U Z ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul]; ring)
      (fun U Z₁ Z₂ ↦ by rw [map_add, inner_add_right]; ring)
      (fun k U Z ↦ by rw [map_smul, real_inner_smul_right, smul_eq_mul]; ring)
  B₀.mkContinuous₂ (W.a D.d * ‖trR‖ ^ 2) fun U Z ↦ by
    dsimp only [B₀, LinearMap.mk₂_apply]
    have had : 0 ≤ W.a D.d := (W.a_pos D.d (right_mem_Icc.2 D.c_le_d) D.one_lt_hd.ne').le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg had]
    have hcs := (abs_real_inner_le_norm (trR U) (trR Z)).trans
      (mul_le_mul (trR.le_opNorm U) (trR.le_opNorm Z) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    calc
      W.a D.d * |⟪trR U, trR Z⟫_ℝ|
          ≤ W.a D.d * ((‖trR‖ * ‖U‖) * (‖trR‖ * ‖Z‖)) := mul_le_mul_of_nonneg_left hcs had
      _ = (W.a D.d * ‖trR‖ ^ 2) * ‖U‖ * ‖Z‖ := by ring

lemma rightHumBilin_apply {T : ℝ} (hT : 0 < T) (U Z : StateSpace V) :
    rightHumBilin V hT U Z =
      W.a D.d * ∫ t in Ioo 0 T, backwardTraceRightCLM V hT U t * backwardTraceRightCLM V hT Z t :=
  by
    unfold rightHumBilin
    rw [LinearMap.mkContinuous₂_apply]
    dsimp only [LinearMap.mk₂_apply]
    rw [L2.inner_def]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- **`Theorem 5.6`** (`main.tex:1230-1242`): if the one-sided HUM bilinear form
`rightHumBilin V hT` satisfies the coercivity inequality `main.tex:1238-1239` on
`V¹_{a,0}(Ω) × L²(Ω)`, then the system `(5.1.a)`–`(5.1.d)` with `f_c ≡ 0` is one-side boundary null
controllable at `x = d` in time `T`. -/
theorem isRightSideBoundaryNullControllable_of_coercive {T : ℝ} (hT : 0 < T)
    (hcoer : ∃ C₁ > 0, ∀ W_T : StateSpace V,
      C₁ * (‖W_T.disp‖ ^ 2 + ‖W_T.vel‖ ^ 2) ≤ rightHumBilin V hT W_T W_T) :
    IsRightSideBoundaryNullControllable V hT := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hcoer
  have hB_coer : IsCoercive (rightHumBilin V hT) := by
    refine ⟨C₁, hC₁_pos, fun W_T ↦ ?_⟩
    calc
      C₁ * ‖W_T‖ * ‖W_T‖ = C₁ * ‖W_T‖ ^ 2 := by ring
      _ = C₁ * (‖W_T.disp‖ ^ 2 + ‖W_T.vel‖ ^ 2) := by rw [StateSpace.norm_sq_eq]
      _ ≤ rightHumBilin V hT W_T W_T := hC₁ W_T
  intro y₀ y₁
  obtain ⟨W_T, hW_T, -⟩ := hB_coer.existsUnique_forall_eq (humTargetFunctional V T y₀ y₁)
  let fd := backwardTraceRightCLM V hT W_T
  have hzero_pair : ∀ Z : StateSpace V,
      transpositionVel V hT y₀ y₁ 0 fd T Z.disp -
        ⟪transpositionState V hT y₀ y₁ 0 fd T, Z.vel⟫_ℝ = 0 := fun Z ↦ by
    have h59 := (isTranspositionSolution_transposition V hT y₀ y₁ 0 fd).terminal_eq Z
    have h58 := hW_T Z
    rw [rightHumBilin_apply, humTargetFunctional_apply] at h58
    have hfc0 : ∫ t in Ioo 0 T, (0 : Lp ℝ 2 (volume.restrict (Ioo 0 T))) t *
        backwardTraceLeftCLM V hT Z t = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 T))] with t ht
      dsimp only [Pi.zero_apply] at ht ⊢
      rw [ht, zero_mul]
    dsimp only [fd] at h59
    rw [hfc0, mul_zero, add_zero] at h59
    linarith
  have hst0 : transpositionState V hT y₀ y₁ 0 fd T = 0 := by
    apply ext_inner_right ℝ
    intro w
    have h := hzero_pair (StateSpace.mk 0 w)
    rw [StateSpace.disp_mk, StateSpace.vel_mk, map_zero, zero_sub] at h
    rw [inner_zero_left]; linarith
  have hvl0 : transpositionVel V hT y₀ y₁ 0 fd T = 0 := by
    ext v
    have h := hzero_pair (StateSpace.mk v 0)
    rw [StateSpace.disp_mk, StateSpace.vel_mk, inner_zero_right, sub_zero] at h
    exact h
  exact ⟨fd, transpositionState V hT y₀ y₁ 0 fd, transpositionVel V hT y₀ y₁ 0 fd,
    isTranspositionSolution_transposition V hT y₀ y₁ 0 fd, hst0, hvl0⟩

/-- Specialization of **`Theorem 5.6`** to `V¹_{a,0}(Ω) = H¹_{a,0}(Ω)` (`V1a0Space.ofH1a0 D W`,
matching `main.tex:1236`). -/
theorem isRightSideBoundaryNullControllable_ofH1a0 {T : ℝ} (hT : 0 < T)
    (hcoer : ∃ C₁ > 0, ∀ W_T : StateSpace (V1a0Space.ofH1a0 D W),
      C₁ * (‖W_T.disp‖ ^ 2 + ‖W_T.vel‖ ^ 2) ≤
        rightHumBilin (V1a0Space.ofH1a0 D W) hT W_T W_T) :
    IsRightSideBoundaryNullControllable (V1a0Space.ofH1a0 D W) hT :=
  isRightSideBoundaryNullControllable_of_coercive (V1a0Space.ofH1a0 D W) hT hcoer

end HUMAndMainTheorems

end Papers.arxiv_2103_08260
