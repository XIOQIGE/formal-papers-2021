module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.NonlinearBridge

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Biot–Savart $L^\infty$ Interpolation, Nonlinear Skew-Symmetry, Reynolds Stress, and Bounds

Global Biot–Savart $L^\infty$ interpolation from $H^1$, skew-symmetry of shear and non-shear
advection on `StripL2`, the weak Reynolds-stress divergence identity
$\mathbb{P}_0(\tilde{u}\cdot\nabla\omega)=-\partial_y^2\mathbb{P}_0(\tilde{u}_1\tilde{u}_2)$,
and Lipschitz difference estimates for nonlinear advection and forcing under standard Lean axioms
(`arXiv:2108.11602`).

## Source correspondence

- `\eqref{seconda stima grad psi}` (ll. 416–429): `biotSavartLinftyConst`,
  `stripPairLinfty_stripVelNonzero_ne_top_of_memStripH1`,
  `stripPairLinfty_stripVelNonzero_le_of_memStripH1`
- Skew-symmetry in enstrophy estimates (ll. 520–565, 608–618):
  `inner_stripMulLinftyL2_stripPartialX_self`, `div_stripVelNonzero_eq_zero`,
  `inner_stripAdvectNonzero_self`, `inner_stripTotalNonlinearForcing_self`
- Reynolds-stress divergence `(467)` (ll. 460–467): `stripReynoldsStress`,
  `inner_stripModeCLM_zero_stripAdvectNonzero_eq`
- Section 4 nonlinear difference estimates: `norm_stripMulLinftyL2_sub_le`,
  `norm_stripAdvectNonzero_sub_le`, `norm_stripTotalNonlinearForcing_sub_le`,
  `norm_stripNonlinearForcing_sub_le`, `norm_stripReynoldsStress_sub_le`
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace FourierTransform

/-! ### 1. Biot–Savart $L^\infty$ Interpolation from $H^1$ -/

private lemma summable_succ_rpow_neg_three_halves :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2)) :=
  (((Real.summable_nat_rpow_inv (p := (3 : ℝ) / 2)).mpr (by norm_num)).comp_injective
    (add_left_injective 1)).congr fun k ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one,
        ← Real.rpow_neg (by positivity : 0 ≤ (k : ℝ) + 1)]; congr 1; ring

/-- Explicit constant $\sqrt{\frac{2}{\pi} \sum_{k=1}^\infty k^{-3/2}}$ in the global
Biot–Savart $L^\infty$ interpolation inequality from $H^1$. -/
def biotSavartLinftyConst : ℝ :=
  Real.sqrt ((2 / Real.pi) * ∑' k : ℕ, ((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2))

/-- Positivity of `biotSavartLinftyConst`. -/
theorem biotSavartLinftyConst_pos : 0 < biotSavartLinftyConst :=
  Real.sqrt_pos.mpr (mul_pos (by positivity)
    (summable_succ_rpow_neg_three_halves.tsum_pos (fun _ ↦ by positivity) 0 (by norm_num)))

private lemma rpow_three_quarters_mul_one_quarter_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ ((3 : ℝ) / 4) * y ^ ((1 : ℝ) / 4) ≤ x + y := by
  rcases eq_or_lt_of_le (hx.trans (le_max_left x y)) with hm0 | hmpos
  · have hxy : x = 0 ∧ y = 0 := ⟨le_antisymm ((le_max_left x y).trans hm0.symm.le) hx,
      le_antisymm ((le_max_right x y).trans hm0.symm.le) hy⟩
    simp [hxy.1, hxy.2]
  · exact ((mul_le_mul (Real.rpow_le_rpow hx (le_max_left x y) (by norm_num))
      (Real.rpow_le_rpow hy (le_max_right x y) (by norm_num)) (by positivity)
      (by positivity)).trans_eq (by rw [← Real.rpow_add hmpos]; norm_num)).trans
      (max_le (le_add_of_nonneg_right hy) (le_add_of_nonneg_left hx))

private lemma biotSavartLinfty_finset_pow8_le {s : Finset ℕ} {L A N B : ℕ → ℝ} {S_N S_B S_A : ℝ}
    (hL0 : ∀ k, 0 ≤ L k) (hN0 : ∀ k, 0 ≤ N k) (hB0 : ∀ k, 0 ≤ B k)
    (hN_fin : ∑ k ∈ s, N k ≤ S_N) (hB_fin : ∑ k ∈ s, B k ≤ S_B)
    (hA_fin : ∑ k ∈ s, A k ^ 2 ≤ S_A ^ 2) (hS_A : 0 ≤ S_A) (hS_N : 0 ≤ S_N) (hS_B : 0 ≤ S_B)
    (hL_le : ∀ k, L k ≤ A k * Real.sqrt (N k ^ ((3 : ℝ) / 4) * B k ^ ((1 : ℝ) / 4))) :
    ∑ k ∈ s, L k ≤ S_A * S_N ^ ((3 : ℝ) / 8) * S_B ^ ((1 : ℝ) / 8) := by
  let C : ℕ → ℝ := fun k ↦ Real.sqrt (N k ^ ((3 : ℝ) / 4) * B k ^ ((1 : ℝ) / 4))
  have hrp : ∀ {x p : ℝ}, 0 ≤ x → (x ^ p) ^ 2 = x ^ (2 * p) := fun hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Nat.cast_ofNat]
  have hcs1 : (∑ k ∈ s, L k) ^ 2 ≤ (∑ k ∈ s, A k ^ 2) * (∑ k ∈ s, C k ^ 2) :=
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ hL0 _)
      (Finset.sum_le_sum fun k _ ↦ hL_le k) 2).trans (Finset.sum_mul_sq_le_sq_mul_sq s A C)
  have hcs_half : (∑ k ∈ s, N k ^ ((1 : ℝ) / 2) * B k ^ ((1 : ℝ) / 2)) ^ 2 ≤
      (∑ k ∈ s, N k) * (∑ k ∈ s, B k) :=
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ N k ^ ((1 : ℝ) / 2))
      (fun k ↦ B k ^ ((1 : ℝ) / 2))).trans_eq <| by
      congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hrp (by first | exact hN0 k | exact hB0 k)]; norm_num
  have hcs_three : (∑ k ∈ s, C k ^ 2) ^ 2 ≤
      (∑ k ∈ s, N k) * (∑ k ∈ s, N k ^ ((1 : ℝ) / 2) * B k ^ ((1 : ℝ) / 2)) := by
    rw [show ∑ k ∈ s, C k ^ 2 = ∑ k ∈ s,
        N k ^ ((1 : ℝ) / 2) * (N k ^ ((1 : ℝ) / 4) * B k ^ ((1 : ℝ) / 4)) from
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg (hN0 k) _) (Real.rpow_nonneg (hB0 k) _)),
          ← mul_assoc]; rcases eq_or_lt_of_le (hN0 k) with hk0 | hkpos
        · simp [← hk0]
        · rw [← Real.rpow_add hkpos]; norm_num]
    refine (Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ N k ^ ((1 : ℝ) / 2))
      (fun k ↦ N k ^ ((1 : ℝ) / 4) * B k ^ ((1 : ℝ) / 4))).trans_eq ?_; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [hrp (hN0 k)]; norm_num
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, hrp (hN0 k), hrp (hB0 k)]; norm_num
  have hpow4 : (∑ k ∈ s, C k ^ 2) ^ 4 ≤ S_N ^ 3 * S_B := by
    have hsN : 0 ≤ ∑ k ∈ s, N k := Finset.sum_nonneg fun k _ ↦ hN0 k
    have hsB : 0 ≤ ∑ k ∈ s, B k := Finset.sum_nonneg fun k _ ↦ hB0 k
    have hp := ((pow_le_pow_left₀ (sq_nonneg _) hcs_three 2).trans_eq (mul_pow _ _ 2)).trans
      (mul_le_mul_of_nonneg_left hcs_half (sq_nonneg _))
    rw [← pow_mul, ← mul_assoc, ← pow_succ] at hp; exact hp.trans (by gcongr)
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ hL0 _) (by positivity)
    (by norm_num : 8 ≠ 0)).mp ?_
  rw [mul_pow, mul_pow, show (S_N ^ ((3 : ℝ) / 8)) ^ 8 = S_N ^ 3 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS_N]; norm_num,
    show (S_B ^ ((1 : ℝ) / 8)) ^ 8 =
      S_B by rw [← Real.rpow_natCast, ← Real.rpow_mul hS_B]; norm_num]
  have hp8 := pow_le_pow_left₀ (sq_nonneg _) hcs1 4; rw [← pow_mul, mul_pow] at hp8
  exact hp8.trans ((mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    hA_fin 4) hpow4 (by positivity) (by positivity)).trans_eq (by ring))

private lemma biotSavartLinfty_ennreal_le {ω : StripL2} (hω : MemStripH1 (projNonzeroL2 ω)) :
    stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) ≤
      ENNReal.ofReal (biotSavartLinftyConst * ‖projNonzeroL2 ω‖ ^ ((3 : ℝ) / 4) *
        (stripGradNormSq (projNonzeroL2 ω)) ^ ((1 : ℝ) / 8)) := by
  let L : ℕ → ℝ := fun k ↦ (stripPairLinfty (stripStreamDx (projModeL2 (k + 1) ω))
    (stripStreamDy (projModeL2 (k + 1) ω))).toReal
  let N : ℕ → ℝ := fun k ↦ ‖projModeL2 (k + 1) ω‖ ^ 2
  let B : ℕ → ℝ := fun k ↦ stripGradNormSq (projModeL2 (k + 1) ω)
  let A : ℕ → ℝ := fun k ↦ Real.sqrt (2 / Real.pi) * ((k + 1 : ℝ)) ^ (-(3 : ℝ) / 4)
  have hN0 : ∀ k, 0 ≤ N k := fun _ ↦ sq_nonneg _
  have hB0 : ∀ k, 0 ≤ B k := fun _ ↦ stripGradNormSq_nonneg _
  have hN_sum : Summable N :=
    (summable_norm_projModeL2_sq ω).comp_injective (add_left_injective 1)
  have hsum0 : Summable (fun k : ℕ ↦ stripGradNormSq (projModeL2 k (projNonzeroL2 ω))) :=
    ((summable_norm_projModeL2_sq (stripPartialX (projNonzeroL2 ω))).add
      (summable_norm_projModeL2_sq (stripPartialY (projNonzeroL2 ω)))).congr fun k ↦ by
      rw [stripGradNormSq_def, projModeL2_stripPartialX (memStripH1x_of_memStripH1 hω),
        projModeL2_stripPartialY hω]
  have hB_sum : Summable B := (hsum0.comp_injective (add_left_injective 1)).congr fun k ↦
    congrArg stripGradNormSq (projModeL2_projNonzeroL2_of_ne_zero (Nat.add_one_ne_zero k) ω)
  have hB_tsum : ∑' k : ℕ, B k = stripGradNormSq (projNonzeroL2 ω) := by
    have hgrad := stripGradNormSq_eq_tsum_projModeL2 hω
    rw [hsum0.tsum_eq_zero_add, projModeL2_zero, projZeroL2_projNonzeroL2, stripGradNormSq_zero,
      zero_add] at hgrad
    exact hgrad.symm ▸ tsum_congr fun k ↦ by
      dsimp only [B]; rw [projModeL2_projNonzeroL2_of_ne_zero (Nat.add_one_ne_zero k) ω]
  have hAsq : ∀ k, A k ^ 2 = (2 / Real.pi) * ((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2) := fun k ↦ by
    dsimp only [A]; rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]; norm_num
  have hL_le : ∀ k, L k ≤ A k * Real.sqrt (N k ^ ((3 : ℝ) / 4) * B k ^ ((1 : ℝ) / 4)) :=
    fun k ↦ by
      let E :=
        ‖stripStreamDx (projModeL2 (k + 1) ω)‖ ^ 2 + ‖stripStreamDy (projModeL2 (k + 1) ω)‖ ^ 2
      have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hE_le : E ≤ ((k + 1 : ℝ)) ^ (-(2 : ℝ)) * N k :=
        ((le_inv_mul_iff₀ (sq_pos_of_pos hkpos)).mpr (by
          simpa only [Nat.cast_add, Nat.cast_one, E, N] using
            mul_sq_norm_stripStreamGrad_projModeL2_le (k + 1) ω)).trans_eq
          (by rw [Real.rpow_neg hkpos.le, Real.rpow_two])
      have hE_rpow : E ^ ((3 : ℝ) / 4) ≤ ((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2) * N k ^ ((3 : ℝ) / 4) :=
        (Real.rpow_le_rpow (by positivity) hE_le (by norm_num)).trans_eq <| by
          rw [Real.mul_rpow (by positivity) (hN0 k), ← Real.rpow_mul hkpos.le]; norm_num
      refine (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mp ?_
      rw [mul_pow, hAsq k, Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg (hN0 k) _)
        (Real.rpow_nonneg (hB0 k) _))]
      have hk_h1 := (memStripH1_iff.mp hω).1 ((k + 1 : ℕ) : ℤ)
      rw [stripModeCLM_projNonzeroL2,
        ite_eq_right (Int.natCast_ne_zero.mpr (Nat.add_one_ne_zero k))] at hk_h1
      exact (stripPairLinfty_streamGrad_projModeL2_sq_le_of_memModeH1 (Nat.add_one_ne_zero k)
        hk_h1).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_rpow
          (by positivity)) (Real.rpow_nonneg (hB0 k) _)).trans_eq (by ring))
  have hL_sum : Summable L :=
    ((((summable_succ_rpow_neg_three_halves.mul_left (2 / Real.pi)).congr fun k ↦
      (hAsq k).symm).add ((hN_sum.add hB_sum).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
        rw [Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg (hN0 k) _) (Real.rpow_nonneg (hB0 k) _))]
        exact rpow_three_quarters_mul_one_quarter_le (hN0 k) (hB0 k))).mul_left (1 / 2 : ℝ)
      ).of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) fun k ↦ by
        have h1 := two_mul_le_add_sq (A k) (Real.sqrt (N k ^ ((3 : ℝ) / 4) * B k ^ ((1 : ℝ) / 4)))
        exact (hL_le k).trans (by linarith)
  have htsum_le : ∑' k : ℕ, L k ≤ biotSavartLinftyConst * ‖projNonzeroL2 ω‖ ^ ((3 : ℝ) / 4) *
      (stripGradNormSq (projNonzeroL2 ω)) ^ ((1 : ℝ) / 8) := by
    rw [← show (‖projNonzeroL2 ω‖ ^ 2) ^ ((3 : ℝ) / 8) = ‖projNonzeroL2 ω‖ ^ ((3 : ℝ) / 4) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num]
    refine le_of_tendsto hL_sum.hasSum.tendsto_sum_nat (Eventually.of_forall fun M ↦ ?_)
    refine biotSavartLinfty_finset_pow8_le (fun _ ↦ ENNReal.toReal_nonneg) hN0 hB0
      ((norm_projNonzeroL2_sq_eq_tsum_projModeL2_succ ω).symm ▸ hN_sum.sum_le_tsum _ fun k _ ↦
        hN0 k) (hB_tsum ▸ hB_sum.sum_le_tsum _ fun k _ ↦ hB0 k) ?_ biotSavartLinftyConst_pos.le
      (sq_nonneg _) (stripGradNormSq_nonneg _) hL_le
    rw [biotSavartLinftyConst, Real.sq_sqrt (by positivity)]; simp_rw [hAsq, ← tsum_mul_left]
    exact (summable_succ_rpow_neg_three_halves.mul_left (2 / Real.pi)).sum_le_tsum _
      fun _ _ ↦ by positivity
  refine (le_trans ?_ (ENNReal.ofReal_le_ofReal htsum_le))
  rw [stripPairLinfty_stripVelNonzero]; refine (stripPairLinfty_streamGrad_le_tsum ω).trans_eq ?_
  rw [show (fun k : ℕ ↦ stripPairLinfty (stripStreamDx (projModeL2 (k + 1) ω))
        (stripStreamDy (projModeL2 (k + 1) ω))) = fun k : ℕ ↦ ENNReal.ofReal (L k) from
      funext fun k ↦ (ENNReal.ofReal_toReal
        (stripPairLinfty_streamGrad_projModeL2_ne_top (Nat.add_one_ne_zero k) ω)).symm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hL_sum]

/-- Global Biot–Savart $L^\infty$ finiteness when $\mathbb{P}_{\neq} \omega \in H^1$. -/
theorem stripPairLinfty_stripVelNonzero_ne_top_of_memStripH1 {ω : StripL2}
    (hω : MemStripH1 (projNonzeroL2 ω)) :
    stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) ≠ ⊤ :=
  ((biotSavartLinfty_ennreal_le hω).trans_lt ENNReal.ofReal_lt_top).ne

/-- Global Biot–Savart $L^\infty$ interpolation bound from $H^1$:
$\|\tilde{u}\|_{L^\infty} \le C_{\mathrm{BS}} \|\mathbb{P}_{\neq} \omega\|_{L^2}^{3/4}
\|\nabla \mathbb{P}_{\neq} \omega\|_{L^2}^{1/4}$. -/
theorem stripPairLinfty_stripVelNonzero_le_of_memStripH1 {ω : StripL2}
    (hω : MemStripH1 (projNonzeroL2 ω)) :
    (stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω)).toReal ≤
      biotSavartLinftyConst * ‖projNonzeroL2 ω‖ ^ ((3 : ℝ) / 4) *
        (stripGradNormSq (projNonzeroL2 ω)) ^ ((1 : ℝ) / 8) := by
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (biotSavartLinfty_ennreal_le hω)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg biotSavartLinftyConst_pos.le
    (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (stripGradNormSq_nonneg _) _))] at hto

/-! ### 2. Integration by Parts, Incompressibility, and Nonlinear Skew-Symmetry -/

private lemma ae_slice_of_ae_strip {P : PeriodicStrip → Prop}
    (h : ∀ᵐ z ∂(volume : Measure PeriodicStrip), P z) :
    ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure Torus2Pi), P (x, y) := by
  rw [Measure.volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod ((QuasiMeasurePreserving.tendsto_ae
    Measure.measurePreserving_swap.quasiMeasurePreserving).eventually h)

private lemma ae_strip_of_ae_y {P : ℝ → Prop} (h : ∀ᵐ y ∂(volume : Measure ℝ), P y) :
    ∀ᵐ z : PeriodicStrip ∂(volume : Measure PeriodicStrip), P z.2 := by
  rw [Measure.volume_eq_prod]
  exact (QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_snd).eventually h

private lemma stripMulLinftyL2_add_right {a : StripL2} (ha : eLpNorm a ⊤ volume ≠ ⊤)
    (f g : StripL2) :
    stripMulLinftyL2 a (f + g) = stripMulLinftyL2 a f + stripMulLinftyL2 a g :=
  Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_stripMulLinftyL2 ha, coeFn_stripMulLinftyL2 ha,
      coeFn_stripMulLinftyL2 ha, Lp.coeFn_add (stripMulLinftyL2 a f) (stripMulLinftyL2 a g),
      Lp.coeFn_add f g] with z hm h1 h2 ha1 ha2
    rw [hm, ha1, Pi.add_apply, h1, h2, ha2, Pi.add_apply, mul_add]

private lemma stripMulLinftyL2_neg_right {a : StripL2} (ha : eLpNorm a ⊤ volume ≠ ⊤)
    (f : StripL2) : stripMulLinftyL2 a (-f) = -stripMulLinftyL2 a f := Lp.ext_iff.mpr <| by
  filter_upwards [coeFn_stripMulLinftyL2 ha, coeFn_stripMulLinftyL2 ha,
    Lp.coeFn_neg (stripMulLinftyL2 a f), Lp.coeFn_neg f] with z h1 h2 hn1 hn2
  rw [h1, hn1, Pi.neg_apply, h2, hn2, Pi.neg_apply, mul_neg]

private lemma stripMulLinftyL2_sub_right {a : StripL2} (ha : eLpNorm a ⊤ volume ≠ ⊤)
    (f g : StripL2) : stripMulLinftyL2 a (f - g) = stripMulLinftyL2 a f - stripMulLinftyL2 a g := by
  rw [sub_eq_add_neg, stripMulLinftyL2_add_right ha, stripMulLinftyL2_neg_right ha, sub_eq_add_neg]

/-- Integration by parts in the periodic horizontal direction:
$\langle \partial_x f, g \rangle = -\langle f, \partial_x g \rangle$ for $f, g \in H^1_x$. -/
theorem inner_stripPartialX_left {f g : StripL2} (hf : MemStripH1x f) (hg : MemStripH1x g) :
    ⟪stripPartialX f, g⟫_ℝ = -⟪f, stripPartialX g⟫_ℝ := by
  rw [inner_stripL2_eq_tsum, inner_stripL2_eq_tsum, ← mul_neg]; congr 1; rw [← tsum_neg]
  refine tsum_congr fun j ↦ ?_
  rw [stripModeCLM_stripPartialX hf j, stripModeCLM_stripPartialX hg j,
    inner_smul_left, inner_smul_right, map_mul, Complex.conj_I, map_intCast]
  simp only [neg_mul, Complex.neg_re]

/-- Integration by parts in the vertical direction:
$\langle \partial_y f, g \rangle = -\langle f, \partial_y g \rangle$ for $f, g \in H^1$. -/
theorem inner_stripPartialY_left {f g : StripL2} (hf : MemStripH1 f) (hg : MemStripH1 g) :
    ⟪stripPartialY f, g⟫_ℝ = -⟪f, stripPartialY g⟫_ℝ := by
  rw [inner_stripL2_eq_tsum, inner_stripL2_eq_tsum, ← mul_neg]; congr 1; rw [← tsum_neg]
  refine tsum_congr fun j ↦ ?_
  rw [stripModeCLM_stripPartialY hf j, stripModeCLM_stripPartialY hg j, inner_modeDerivY_left
    ((memStripH1_iff.mp hf).1 j) ((memStripH1_iff.mp hg).1 j), Complex.neg_re]

/-- Self-adjointness of bounded pointwise multiplication in `StripL2`:
$\langle a f, g \rangle = \langle f, a g \rangle$ whenever $a \in L^\infty$. -/
theorem inner_stripMulLinftyL2_left {a : StripL2} (ha : eLpNorm a ⊤ volume ≠ ⊤)
    (f g : StripL2) : ⟪stripMulLinftyL2 a f, g⟫_ℝ = ⟪f, stripMulLinftyL2 a g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_stripMulLinftyL2 (f := f) ha, coeFn_stripMulLinftyL2 (f := g) ha] with
    z h1 h2; rw [h1, h2]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Commutativity of `stripMulLinftyL2` when both factors belong to $L^\infty$. -/
theorem stripMulLinftyL2_comm {a b : StripL2} (ha : eLpNorm a ⊤ volume ≠ ⊤)
    (hb : eLpNorm b ⊤ volume ≠ ⊤) : stripMulLinftyL2 a b = stripMulLinftyL2 b a :=
  Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_stripMulLinftyL2 (f := b) ha, coeFn_stripMulLinftyL2 (f := a) hb]
      with z h1 h2; rw [h1, h2, mul_comm]

/-- Horizontal Fourier mode extraction of a shear-multiplied field $u_s f$:
when $\mathbb{P}_{\neq} u_s = 0$ and $u_s \in L^\infty$,
$\widehat{(u_s f)}_j(y) = \mathrm{Re}((u_s)_0(y)) \hat{f}_j(y)$ a.e. -/
theorem coeFn_stripModeCLM_stripMulLinftyL2_of_shear {u_s : StripL2}
    (hus : projNonzeroL2 u_s = 0) (hu_inf : eLpNorm u_s ⊤ volume ≠ ⊤) (f : StripL2) (j : ℤ) :
    (stripModeCLM j (stripMulLinftyL2 u_s f) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ ((stripModeCLM 0 u_s y).re : ℂ) * stripModeCLM j f y := by
  have hus_eq : u_s = embedModeZeroCLM (stripModeCLM 0 u_s) := by
    have h := projZeroL2_add_projNonzeroL2 u_s
    rw [hus, add_zero, projZeroL2_def, ContinuousLinearMap.comp_apply] at h; exact h.symm
  have hae_prod : (stripMulLinftyL2 u_s f : PeriodicStrip → ℝ) =ᵐ[volume]
      fun z : PeriodicStrip ↦ (stripModeCLM 0 u_s z.2).re * f z := by
    filter_upwards [coeFn_stripMulLinftyL2 hu_inf, hus_eq ▸ coeFn_embedModeZeroCLM _] with z h1 h2
    rw [h1, h2]
  filter_upwards [coeFn_stripModeCLM j (stripMulLinftyL2 u_s f), coeFn_stripModeCLM j f,
    ae_slice_of_ae_strip hae_prod] with y hL hR hslice
  rw [hL, hR, xFourierCoeff_eq_integral, xFourierCoeff_eq_integral,
    show (∫ x : Torus2Pi, ((stripMulLinftyL2 u_s f (x, y) : ℝ) : ℂ) * fourier (-j) x) =
      ((stripModeCLM 0 u_s y).re : ℂ) * ∫ x : Torus2Pi, ((f (x, y) : ℝ) : ℂ) * fourier (-j) x by
      rw [← integral_const_mul]
      exact integral_congr_ae (hslice.mono fun x hx ↦ by dsimp only; rw [hx]; push_cast; ring)]
  ring

/-- Shear multiplication preserves zero horizontal mean: if $\mathbb{P}_{\neq} u_s = 0$,
$u_s \in L^\infty$, and $\mathbb{P}_0 f = 0$, then $\mathbb{P}_0 (u_s f) = 0$. -/
theorem projZeroL2_stripMulLinftyL2_shear_eq_zero {u_s f : StripL2}
    (hus : projNonzeroL2 u_s = 0) (hu_inf : eLpNorm u_s ⊤ volume ≠ ⊤) (hf : projZeroL2 f = 0) :
    projZeroL2 (stripMulLinftyL2 u_s f) = 0 := by
  refine stripL2_ext_modes fun j ↦ ?_
  rw [stripModeCLM_projZeroL2, map_zero]; split_ifs with hj
  · subst hj
    have h0 : stripModeCLM 0 f = 0 := by
      simpa [stripModeCLM_projZeroL2] using congrArg (stripModeCLM 0) hf
    refine Lp.ext_iff.mpr ?_
    filter_upwards [coeFn_stripModeCLM_stripMulLinftyL2_of_shear hus hu_inf f 0,
      h0 ▸ Lp.coeFn_zero ℂ 2 volume, Lp.coeFn_zero ℂ 2 volume] with y hy hz1 hz2
    rw [hy, hz1, hz2, Pi.zero_apply, mul_zero]
  · rfl

/-- Shear advection skew-symmetry against $\omega$:
$\langle u_s \partial_x \tilde{\omega}, \omega \rangle = 0$ when $\mathbb{P}_{\neq} u_s = 0$,
$u_s \in L^\infty$, and $\tilde{\omega} \in H^1_x$. -/
theorem inner_stripMulLinftyL2_stripPartialX_self {u_s ω : StripL2}
    (hus : projNonzeroL2 u_s = 0) (hu_inf : eLpNorm u_s ⊤ volume ≠ ⊤)
    (hω : MemStripH1x (projNonzeroL2 ω)) :
    ⟪stripMulLinftyL2 u_s (stripPartialX (projNonzeroL2 ω)), ω⟫_ℝ = 0 := by
  rw [inner_stripL2_eq_tsum]
  have hterm : ∀ j : ℤ, (⟪stripModeCLM j (stripMulLinftyL2 u_s (stripPartialX (projNonzeroL2 ω))),
        stripModeCLM j ω⟫_ℂ).re = 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj
      rw [show stripModeCLM 0 (stripMulLinftyL2 u_s (stripPartialX (projNonzeroL2 ω))) = 0 by
        simpa [stripModeCLM_projZeroL2] using congrArg (stripModeCLM 0)
          (projZeroL2_stripMulLinftyL2_shear_eq_zero hus hu_inf (projZeroL2_stripPartialX _)),
        inner_zero_left, Complex.zero_re]
    · rw [L2.inner_def]
      change Complex.reCLM (∫ y : ℝ,
        ⟪stripModeCLM j (stripMulLinftyL2 u_s (stripPartialX (projNonzeroL2 ω))) y,
          stripModeCLM j ω y⟫_ℂ) = 0
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      have hpx : stripModeCLM j (stripPartialX (projNonzeroL2 ω)) =
          (Complex.I * (j : ℂ)) • stripModeCLM j ω := by
        rw [stripModeCLM_stripPartialX hω j, stripModeCLM_projNonzeroL2, ite_eq_right hj]
      refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
      filter_upwards [coeFn_stripModeCLM_stripMulLinftyL2_of_shear hus hu_inf
          (stripPartialX (projNonzeroL2 ω)) j,
        hpx ▸ Lp.coeFn_smul (Complex.I * (j : ℂ)) (stripModeCLM j ω)] with y hy hsm
      rw [Complex.reCLM_apply, hy, hsm, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply,
        map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.conj_re, Complex.conj_im]; ring
  simp only [hterm, tsum_zero, mul_zero]

/-- Shear advection skew-symmetry against $\tilde{\omega} = \mathbb{P}_{\neq} \omega$:
$\langle u_s \partial_x \tilde{\omega}, \tilde{\omega} \rangle = 0$. -/
theorem inner_stripMulLinftyL2_stripPartialX_projNonzeroL2_self {u_s ω : StripL2}
    (hus : projNonzeroL2 u_s = 0) (hu_inf : eLpNorm u_s ⊤ volume ≠ ⊤)
    (hω : MemStripH1x (projNonzeroL2 ω)) :
    ⟪stripMulLinftyL2 u_s (stripPartialX (projNonzeroL2 ω)), projNonzeroL2 ω⟫_ℝ = 0 := by
  simpa only [projNonzeroL2_projNonzeroL2] using @inner_stripMulLinftyL2_stripPartialX_self u_s
    (projNonzeroL2 ω) hus hu_inf (by simpa only [projNonzeroL2_projNonzeroL2] using hω)

/-- Global $H^1$ regularity of the horizontal Biot–Savart velocity $\tilde{u}_1$ for all
$\omega \in L^2$. -/
theorem memStripH1_stripVelNonzeroX (ω : StripL2) : MemStripH1 (stripVelNonzeroX ω) := by
  rw [memStripH1_iff]
  refine ⟨fun j ↦ ?_, ((summable_norm_stripModeCLM_sq ω).mul_left 5).of_nonneg_of_le
      (fun _ ↦ by positivity) fun j ↦ ?_⟩
  · rw [stripModeCLM_stripVelNonzeroX]; by_cases hj : j = 0
    · subst hj; simp [modeStreamDy_zero_mode]
    · exact memModeH1_neg (memModeH1_modeStreamDy hj _)
  · rw [stripModeCLM_stripVelNonzeroX]; by_cases hj : j = 0
    · subst hj; simp
    · set a := stripModeCLM j ω
      rw [norm_neg, modeDerivY_neg (memModeH1_modeStreamDy hj a), norm_neg]
      have h1 : (j : ℝ) ^ 2 * ‖modeStreamDy j a‖ ^ 2 ≤ ‖a‖ ^ 2 :=
        (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
          (by rw [← mul_add]; exact norm_modeStreamGrad_sq_le hj a)
      have hdx_bd : ‖(Complex.I * (j : ℂ)) • modeStreamDx j a‖ ≤ ‖a‖ := by
        have hj_abs : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
        exact (mul_le_mul_of_nonneg_left (((modeStreamDx j).le_opNorm a).trans
          (mul_le_mul_of_nonneg_right (norm_modeStreamDx_le hj) (norm_nonneg a)))
          hj_abs.le).trans_eq (by rw [← mul_assoc, mul_inv_cancel₀ hj_abs.ne', one_mul])
      have h2 : ‖modeDerivY (modeStreamDy j a)‖ ≤ 2 * ‖a‖ := by
        rw [eq_sub_of_add_eq' (modeDerivY_modeStreamDy_add_eq hj a)]
        exact (norm_sub_le _ _).trans (by linarith)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2]

/-- Global $H^1$ regularity of the vertical Biot–Savart velocity $\tilde{u}_2$ for all
$\omega \in L^2$. -/
theorem memStripH1_stripVelNonzeroY (ω : StripL2) : MemStripH1 (stripVelNonzeroY ω) := by
  rw [memStripH1_iff]
  refine ⟨fun j ↦ ?_, (summable_norm_stripModeCLM_sq ω).of_nonneg_of_le
      (fun _ ↦ by positivity) fun j ↦ ?_⟩
  · rw [stripModeCLM_stripVelNonzeroY]; by_cases hj : j = 0
    · subst hj; simp [modeStreamDx_zero_mode]
    · exact memModeH1_modeStreamDx hj _
  · rw [stripModeCLM_stripVelNonzeroY]; by_cases hj : j = 0
    · subst hj; simp
    · set a := stripModeCLM j ω
      rw [modeDerivY_modeStreamDx_eq hj a, norm_smul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_intCast, mul_pow, sq_abs, ← mul_add]; exact norm_modeStreamGrad_sq_le hj a

/-- Zero horizontal mean of $\tilde{u}_1$: $\mathbb{P}_0 \tilde{u}_1 = 0$. -/
@[grind =] theorem projZeroL2_stripVelNonzeroX (ω : StripL2) :
    projZeroL2 (stripVelNonzeroX ω) = 0 := by
  rw [stripVelNonzeroX_apply, map_neg, projZeroL2_stripStreamDy, neg_zero]

/-- Zero horizontal mean of $\tilde{u}_2$: $\mathbb{P}_0 \tilde{u}_2 = 0$. -/
@[grind =] theorem projZeroL2_stripVelNonzeroY (ω : StripL2) :
    projZeroL2 (stripVelNonzeroY ω) = 0 := by
  rw [stripVelNonzeroY_apply, projZeroL2_stripStreamDx]

/-- Incompressibility of the non-shear Biot–Savart velocity:
$\partial_x \tilde{u}_1 + \partial_y \tilde{u}_2 = 0$ in `StripL2`. -/
theorem div_stripVelNonzero_eq_zero (ω : StripL2) :
    stripPartialX (stripVelNonzeroX ω) + stripPartialY (stripVelNonzeroY ω) = 0 := by
  refine stripL2_ext_modes fun j ↦ ?_
  rw [map_add, map_zero,
    stripModeCLM_stripPartialX (memStripH1x_of_memStripH1 (memStripH1_stripVelNonzeroX ω)) j,
    stripModeCLM_stripPartialY (memStripH1_stripVelNonzeroY ω) j,
    stripModeCLM_stripVelNonzeroX, stripModeCLM_stripVelNonzeroY]
  by_cases hj : j = 0
  · subst hj; simp
  · rw [modeDerivY_modeStreamDx_eq hj, smul_neg, neg_add_cancel]

/-- Curl identity for the non-shear Biot–Savart velocity:
$\partial_x \tilde{u}_2 - \partial_y \tilde{u}_1 = \mathbb{P}_{\neq} \omega$ in `StripL2`. -/
theorem curl_stripVelNonzero_eq_projNonzeroL2 (ω : StripL2) :
    stripPartialX (stripVelNonzeroY ω) - stripPartialY (stripVelNonzeroX ω) =
      projNonzeroL2 ω := by
  refine stripL2_ext_modes fun j ↦ ?_
  rw [map_sub,
    stripModeCLM_stripPartialX (memStripH1x_of_memStripH1 (memStripH1_stripVelNonzeroY ω)) j,
    stripModeCLM_stripPartialY (memStripH1_stripVelNonzeroX ω) j,
    stripModeCLM_stripVelNonzeroY, stripModeCLM_stripVelNonzeroX, stripModeCLM_projNonzeroL2]
  by_cases hj : j = 0
  · subst hj; simp
  · rw [ite_eq_right hj, modeDerivY_neg (memModeH1_modeStreamDy hj _), sub_neg_eq_add,
      modeDerivY_modeStreamDy_add_eq hj]

private lemma norm_mul_fourier_schwartz_sub_le {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    (m k : ℝ → ℂ) (hm_tg : m.HasTemperateGrowth) {M : ℝ} (hM : 0 ≤ M)
    (hm_bd : ∀ ξ, ‖k ξ * m ξ‖ ≤ M) (ψ : SchwartzMap ℝ ℂ) (u v : ModeL2)
    (hu : (modeFourier u : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ k ξ * SchwartzMap.smulLeftCLM ℂ m ψ ξ)
    (hv : (modeFourier v : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ k ξ * (m ξ * g ξ)) :
    ‖u - v‖ ≤ M * ‖ψ.toLp 2 volume - hg.toLp g‖ := by
  have he : eLpNorm (modeFourier u - modeFourier v) 2 volume ≤
      ENNReal.ofReal M * eLpNorm (ψ.toLp 2 volume - hg.toLp g) 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) (by
      filter_upwards [Lp.coeFn_sub (modeFourier u) (modeFourier v), hu, hv,
        Lp.coeFn_sub (ψ.toLp 2 volume) (hg.toLp g), ψ.coeFn_toLp 2 volume, hg.coeFn_toLp] with
        ξ hs1 h1 h2 hs2 hψ hgeq
      rw [hs1, Pi.sub_apply, h1, h2, SchwartzMap.smulLeftCLM_apply_apply hm_tg, smul_eq_mul,
        ← mul_assoc, ← mul_assoc, ← mul_sub, norm_mul, hs2, Pi.sub_apply, hψ, hgeq]
      exact mul_le_mul_of_nonneg_right (hm_bd ξ) (norm_nonneg _)) 2
  rw [← modeFourier.norm_map (u - v), map_sub, Lp.norm_def, Lp.norm_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.eLpNorm_ne_top _)) he).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM])

private lemma exists_schwartz_fourier_multiplier {w : ModeL2} (hw1 : MemModeH1 w)
    {d : ℝ → ℝ} (hd_pos : ∀ ξ, 0 < d ξ) (hd_bd : ∀ ξ, |ξ| ≤ d ξ) (hd_one : ∀ ξ, 1 ≤ d ξ)
    {m : ℝ → ℂ} (hm_tg : m.HasTemperateGrowth) (hm_eq : ∀ ξ, m ξ = (((d ξ)⁻¹ : ℝ) : ℂ))
    (hg_mem : MemLp (fun ξ ↦ ((d ξ : ℝ) : ℂ) * modeFourier w ξ) 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ ψ : SchwartzMap ℝ ℂ,
      ((modeFourier (φ.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ SchwartzMap.smulLeftCLM ℂ m ψ ξ) ∧
      ((modeFourier w : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ m ξ * (((d ξ : ℝ) : ℂ) * modeFourier w ξ)) ∧
      ‖ψ.toLp 2 volume - hg_mem.toLp _‖ < δ ∧ ‖φ.toLp 2 volume - w‖ < δ ∧
      ‖modeDerivY (φ.toLp 2 volume) - modeDerivY w‖ < 2 * Real.pi * δ := by
  have hw_eq : (modeFourier w : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * (((d ξ : ℝ) : ℂ) * modeFourier w ξ) := .of_forall fun ξ ↦ by
    dsimp only; rw [hm_eq ξ, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hd_pos ξ).ne',
      Complex.ofReal_one, one_mul]
  obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
    ((SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
      (μ := (volume : Measure ℝ))).closure_range ▸ Set.mem_univ (hg_mem.toLp _)) δ hδ
  rw [SchwartzMap.toLpCLM_apply, dist_comm, dist_eq_norm] at hdist
  set φ : SchwartzMap ℝ ℂ := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ m ψ)
  have hφ_f : (modeFourier (φ.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ SchwartzMap.smulLeftCLM ℂ m ψ ξ :=
    (show modeFourier (φ.toLp 2 volume) = (SchwartzMap.smulLeftCLM ℂ m ψ).toLp 2 volume by
      change 𝓕 ((𝓕⁻ (SchwartzMap.smulLeftCLM ℂ m ψ)).toLp 2 volume) = _
      rw [SchwartzMap.toLp_fourier_eq, FourierInvPair.fourier_fourierInv_eq]) ▸
      (SchwartzMap.smulLeftCLM ℂ m ψ).coeFn_toLp 2 volume
  have hle0 := norm_mul_fourier_schwartz_sub_le hg_mem m (fun _ ↦ 1) hm_tg zero_le_one
    (fun ξ ↦ by rw [one_mul, hm_eq ξ, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos ξ).le)]; exact inv_le_one_of_one_le₀ (hd_one ξ))
    ψ (φ.toLp 2 volume) w (hφ_f.mono fun ξ hξ ↦ by dsimp only; rw [one_mul, hξ])
    (hw_eq.mono fun ξ hξ ↦ by dsimp only; rw [one_mul]; exact hξ)
  have hm1 : ∀ ξ : ℝ, ‖(2 * Real.pi * Complex.I * (ξ : ℂ)) * m ξ‖ ≤ 2 * Real.pi := fun ξ ↦ by
    rw [hm_eq ξ, show 2 * Real.pi * Complex.I * (ξ : ℂ) * (((d ξ)⁻¹ : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * (ξ / d ξ) : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos Real.two_pi_pos, abs_div, abs_of_pos (hd_pos ξ)]
    exact mul_le_of_le_one_right Real.two_pi_pos.le ((div_le_one (hd_pos ξ)).mpr (hd_bd ξ))
  have hle1 := norm_mul_fourier_schwartz_sub_le hg_mem m
    (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ)) hm_tg Real.two_pi_pos.le hm1 ψ
    (modeDerivY (φ.toLp 2 volume)) (modeDerivY w)
    ((coeFn_modeFourier_modeDerivY (memModeH1_of_memModeH2 (memModeH2_schwartz φ))).trans
      (hφ_f.mono fun _ ↦ congrArg _))
    ((coeFn_modeFourier_modeDerivY hw1).trans (hw_eq.mono fun _ ↦ congrArg _))
  exact ⟨φ, ψ, hφ_f, hw_eq, hdist, hle0.trans_lt (by simpa using hdist),
    hle1.trans_lt (mul_lt_mul_of_pos_left hdist Real.two_pi_pos)⟩

/-- Density of Schwartz functions in $H^1(\mathbb{R}; \mathbb{C})$ (`ModeL2`). -/
theorem exists_schwartz_modeH1_close {w : ModeL2} (hw : MemModeH1 w) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : SchwartzMap ℝ ℂ,
      ‖φ.toLp 2 volume - w‖ < ε ∧ ‖modeDerivY (φ.toLp 2 volume) - modeDerivY w‖ < ε := by
  have hg_mem : MemLp (fun ξ ↦ ((Real.sqrt (1 + ξ ^ 2) : ℝ) : ℂ) * modeFourier w ξ) 2 volume :=
    ((Lp.memLp (modeFourier w)).norm.add hw.norm).mono' (((Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_id.pow 2)).sqrt).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (modeFourier w))) (.of_forall fun ξ ↦ by
        have hsq : Real.sqrt (1 + ξ ^ 2) ≤ 1 + |ξ| :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs ξ, abs_nonneg ξ]⟩
        dsimp only [Pi.add_apply]; rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans_eq (by ring))
  let m : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
  have hm_tg : m.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-(1 : ℝ) / 2))
  have hm_eq : ∀ ξ, m ξ = (((Real.sqrt (1 + ξ ^ 2))⁻¹ : ℝ) : ℂ) := fun ξ ↦ by
    dsimp only [m]; rw [Real.norm_eq_abs, sq_abs, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  let δ : ℝ := ε / (2 * Real.pi + 1)
  obtain ⟨φ, _, _, _, _, h0, h1⟩ := exists_schwartz_fourier_multiplier hw
    (fun _ ↦ Real.sqrt_pos.mpr (by positivity))
    (fun x ↦ (Real.sqrt_sq_eq_abs x).symm.le.trans (Real.sqrt_le_sqrt (by linarith)))
    (fun ξ ↦ Real.one_le_sqrt.mpr (by linarith [sq_nonneg ξ])) hm_tg hm_eq hg_mem
    (by positivity : 0 < δ)
  refine ⟨φ, h0.trans (div_lt_self hε (by linarith [Real.pi_pos])), h1.trans ?_⟩
  dsimp only [δ]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith

/-- Density of Schwartz functions in $H^2(\mathbb{R}; \mathbb{C})$ (`ModeL2`). -/
theorem exists_schwartz_modeH2_close {w : ModeL2} (hw : MemModeH2 w) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : SchwartzMap ℝ ℂ,
      ‖φ.toLp 2 volume - w‖ < ε ∧ ‖modeDerivY (φ.toLp 2 volume) - modeDerivY w‖ < ε ∧
      ‖modeDerivY2 (φ.toLp 2 volume) - modeDerivY2 w‖ < ε := by
  have hg_mem : MemLp (fun ξ ↦ ((1 + ξ ^ 2 : ℝ) : ℂ) * modeFourier w ξ) 2 volume :=
    ((Lp.memLp (modeFourier w)).norm.add hw.norm).mono' (((Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_id.pow 2))).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (modeFourier w))) (.of_forall fun ξ ↦ by
        dsimp only [Pi.add_apply]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (by positivity), norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact le_of_eq (by ring))
  let m : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)
  have hm_tg : m.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1))
  have hm_eq : ∀ ξ, m ξ = (((1 + ξ ^ 2)⁻¹ : ℝ) : ℂ) := fun ξ ↦ by
    dsimp only [m]; rw [Real.norm_eq_abs, sq_abs, Real.rpow_neg_one]
  let δ : ℝ := ε / ((2 * Real.pi) ^ 2 + 2 * Real.pi + 1)
  obtain ⟨φ, ψ, hφ_f, hw_eq, hdist, h0, h1⟩ := exists_schwartz_fourier_multiplier
    (memModeH1_of_memModeH2 hw) (fun _ ↦ by positivity)
    (fun x ↦ by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]) (fun ξ ↦ by linarith [sq_nonneg ξ])
    hm_tg hm_eq hg_mem (by positivity : 0 < δ)
  have hbd2 : ∀ ξ, ‖-(((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) * m ξ‖ ≤ (2 * Real.pi) ^ 2 := fun ξ ↦ by
    rw [hm_eq ξ, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      (by rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith [sq_nonneg ξ])
  have hle2 := norm_mul_fourier_schwartz_sub_le hg_mem m
    (fun ξ : ℝ ↦ -(((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2)) hm_tg (by positivity) hbd2 ψ
    (modeDerivY2 (φ.toLp 2 volume)) (modeDerivY2 w)
    ((coeFn_modeFourier_modeDerivY2 (memModeH2_schwartz φ)).trans (hφ_f.mono fun _ ↦ congrArg _))
    ((coeFn_modeFourier_modeDerivY2 hw).trans (hw_eq.mono fun _ ↦ congrArg _))
  refine ⟨φ, h0.trans (div_lt_self hε (by nlinarith [Real.pi_pos])), h1.trans ?_,
    (hle2.trans_lt (mul_lt_mul_of_pos_left hdist (by positivity))).trans ?_⟩ <;>
    (dsimp only [δ]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])

private lemma stripModeCLM_embedModePosCLM_any (k : ℕ) (j : ℤ) (a : ModeL2) :
    stripModeCLM j (embedModePosCLM k a) = if j.natAbs = k then
      (if k = 0 then (1 / 2 : ℝ) • (a + modeConj a) else if j = (k : ℤ) then a else modeConj a)
    else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [embedModePosCLM_zero]; simp only [↓reduceIte]; split_ifs with hjk
    · have hj0 : j = 0 := Int.natAbs_eq_zero.mp hjk; subst hj0; refine Lp.ext_iff.mpr ?_
      filter_upwards [coeFn_stripModeCLM 0 (embedModeZeroCLM a),
        ae_slice_of_ae_strip (coeFn_embedModeZeroCLM a),
        Lp.coeFn_smul (1 / 2 : ℝ) (a + modeConj a), Lp.coeFn_add a (modeConj a),
        coeFn_modeConj a] with y hy hslice hsm hadd hc
      rw [hy, xFourierCoeff_eq_integral, hsm, Pi.smul_apply, Complex.real_smul, hadd,
        Pi.add_apply, hc, Complex.add_conj, show (∫ x : Torus2Pi,
          ((embedModeZeroCLM a (x, y) : ℝ) : ℂ) * fourier (-0) x) =
          ∫ _ : Torus2Pi, ((a y).re : ℂ) from integral_congr_ae (hslice.mono fun x hx ↦ by
            dsimp only; rw [hx, neg_zero, fourier_zero, mul_one]),
        integral_torus2Pi_const, Complex.real_smul]
      have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast; field_simp [hpi]
    · exact stripModeCLM_embedModeZeroCLM_ne_zero (Int.natAbs_ne_zero.mp hjk) a
  · split_ifs with hjk hjp
    · subst hjp; exact stripModeCLM_embedModePosCLM_pos hk a
    · have hj_neg : j = -(k : ℤ) := (Int.natAbs_eq_iff.mp hjk).resolve_left hjp; subst hj_neg
      exact Lp.ext_iff.mpr ((stripModeCLM_embedModePosCLM_neg hk a).trans (coeFn_modeConj a).symm)
    · exact stripModeCLM_embedModePosCLM_other hk hjk a

private lemma memStripH1_embedModePosCLM (k : ℕ) {a : ModeL2} (ha : MemModeH1 a) :
    MemStripH1 (embedModePosCLM k a) := by
  rw [memStripH1_iff]
  refine ⟨fun j ↦ ?_, summable_of_ne_finset_zero (s := {(k : ℤ), -(k : ℤ)}) fun j hj ↦ ?_⟩
  · rw [stripModeCLM_embedModePosCLM_any]; split_ifs
    exacts [memModeH1_smul_real _ (memModeH1_add ha (memModeH1_modeConj ha)),
      ha, memModeH1_modeConj ha, memModeH1_zero]
  · rw [stripModeCLM_embedModePosCLM_any,
      ite_eq_right (fun h ↦ by rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp at hj)]; simp

private lemma stripPartialX_embedModePosCLM (k : ℕ) (a : ModeL2) :
    stripPartialX (embedModePosCLM k a) = embedModePosCLM k ((Complex.I * (k : ℂ)) • a) := by
  have hx : MemStripH1x (embedModePosCLM k a) := memStripH1x_iff.mpr <|
    summable_of_ne_finset_zero (s := {(k : ℤ), -(k : ℤ)}) fun j hj ↦ by
      rw [stripModeCLM_embedModePosCLM_any,
        ite_eq_right (fun h ↦ by rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp at hj)]; simp
  refine stripL2_ext_modes fun j ↦ ?_
  rw [stripModeCLM_stripPartialX hx j, stripModeCLM_embedModePosCLM_any,
    stripModeCLM_embedModePosCLM_any]
  split_ifs with hjk hk0 hjp
  · subst hk0; simp [Int.natAbs_eq_zero.mp hjk]
  · subst hjp; rfl
  · have hj_neg : j = -(k : ℤ) := (Int.natAbs_eq_iff.mp hjk).resolve_left hjp
    subst hj_neg; rw [modeConj_smul_complex, map_mul, Complex.conj_I, map_natCast]
    simp only [Int.cast_neg, Int.cast_natCast, mul_neg, neg_mul]
  · simp

private lemma modeDerivY_smul_real (r : ℝ) {w : ModeL2} (hw : MemModeH1 w) :
    modeDerivY (r • w) = r • modeDerivY w := by
  rw [← algebraMap_smul ℂ r w, modeDerivY_smul _ hw, algebraMap_smul]

private lemma modeDerivY2_smul_real (r : ℝ) {w : ModeL2} (hw : MemModeH2 w) :
    modeDerivY2 (r • w) = r • modeDerivY2 w := by
  rw [← algebraMap_smul ℂ r w, modeDerivY2_smul _ hw, algebraMap_smul]

private lemma stripPartialY_embedModePosCLM (k : ℕ) {a : ModeL2} (ha : MemModeH1 a) :
    stripPartialY (embedModePosCLM k a) = embedModePosCLM k (modeDerivY a) := by
  refine stripL2_ext_modes fun j ↦ ?_
  rw [stripModeCLM_stripPartialY (memStripH1_embedModePosCLM k ha) j,
    stripModeCLM_embedModePosCLM_any, stripModeCLM_embedModePosCLM_any]
  split_ifs
  · rw [modeDerivY_smul_real _ (memModeH1_add ha (memModeH1_modeConj ha)),
      modeDerivY_add ha (memModeH1_modeConj ha), modeDerivY_modeConj ha]
  · rfl
  · exact modeDerivY_modeConj ha
  · simp

private lemma norm_embedModePosCLM_le (k : ℕ) (a : ModeL2) :
    ‖embedModePosCLM k a‖ ≤ Real.sqrt (4 * Real.pi) * ‖a‖ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [embedModePosCLM_zero]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_stripL2_sq_eq_tsum (embedModeZeroCLM a),
      tsum_eq_single 0 fun j hj ↦ by simp [stripModeCLM_embedModeZeroCLM_ne_zero hj a]]
    have h0 : ‖stripModeCLM 0 (embedModeZeroCLM a)‖ ≤ ‖a‖ := by
      have heq : stripModeCLM 0 (embedModeZeroCLM a) = (1 / 2 : ℝ) • (a + modeConj a) := by
        simpa [embedModePosCLM_zero] using stripModeCLM_embedModePosCLM_any 0 0 a
      rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans_eq
        (by rw [norm_modeConj]; ring)
    nlinarith [Real.pi_pos, sq_nonneg ‖a‖, pow_le_pow_left₀ (norm_nonneg _) h0 2]
  · rw [← Real.sqrt_sq (norm_nonneg (embedModePosCLM k a)), norm_embedModePosCLM_sq hk a,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg a)]

private lemma memLp_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α} (M : ℕ)
    (g : ℕ → α → ℝ) (hg : ∀ k ∈ Finset.range M, MemLp (g k) 2 μ) :
    MemLp (fun z ↦ ∑ k ∈ Finset.range M, g k z) 2 μ := by
  induction M with
  | zero => simp only [Finset.sum_range_zero]; exact MemLp.zero
  | succ m ih =>
    exact ((ih fun k hk ↦ hg k (Finset.mem_range.mpr (Nat.lt_succ_of_lt
      (Finset.mem_range.mp hk)))).add (hg m (Finset.mem_range.mpr (Nat.lt_succ_self m)))).ae_eq
      (.of_forall fun z ↦ by simp [Finset.sum_range_succ])

private lemma sum_range_deriv_pair {S : StripL2 → Prop} (h0 : S 0)
    (hadd : ∀ {f g}, S f → S g → S (f + g)) (D : StripL2 → StripL2) (hd0 : D 0 = 0)
    (hdadd : ∀ {f g}, S f → S g → D (f + g) = D f + D g) (N : ℕ) (g : ℕ → StripL2)
    (hg : ∀ k, S (g k)) :
    S (∑ k ∈ Finset.range N, g k) ∧
      D (∑ k ∈ Finset.range N, g k) = ∑ k ∈ Finset.range N, D (g k) := by
  induction N with
  | zero => simp [h0, hd0]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hdadd ih.1 (hg m), ih.2]
    exact ⟨hadd ih.1 (hg m), rfl⟩

private lemma coeFn_sum_range_stripL2 (M : ℕ) (g : ℕ → StripL2) :
    ((∑ k ∈ Finset.range M, g k : StripL2) : PeriodicStrip → ℝ) =ᵐ[volume]
      fun z ↦ ∑ k ∈ Finset.range M, g k z := by
  induction M with
  | zero => filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure PeriodicStrip)] with z hz
            simp only [Finset.sum_range_zero, hz, Pi.zero_apply]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range m, g k) (g m), ih] with z hadd hm
    rw [hadd, Pi.add_apply, hm, Finset.sum_range_succ]

private lemma schwartz_bounded_and_memLp (ψ : SchwartzMap ℝ ℂ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, ‖ψ y‖ ≤ C) ∧
      MemLp (fun z : PeriodicStrip ↦ ‖ψ z.2‖) 2 (volume : Measure PeriodicStrip) := by
  obtain ⟨C, hC_pos, hC⟩ := ψ.decay 0 0
  refine ⟨⟨C, hC_pos.le, fun y ↦ by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hC y⟩, ?_⟩
  rw [Measure.volume_eq_prod]; exact (ψ.memLp 2 volume).norm.comp_snd (volume : Measure Torus2Pi)

private def finiteModeTerm (k : ℕ) (ψ : SchwartzMap ℝ ℂ) (z : PeriodicStrip) : ℝ :=
  if k = 0 then (ψ z.2).re else 2 * (ψ z.2 * fourier (k : ℤ) z.1).re

private def finiteModeSchwartzFun (N : ℕ) (φ : ℕ → SchwartzMap ℝ ℂ) (z : PeriodicStrip) : ℝ :=
  ∑ k ∈ Finset.range N, finiteModeTerm k (φ k) z

private lemma finiteModeTerm_props (k : ℕ) (ψ : SchwartzMap ℝ ℂ) :
    ContDiff ℝ 1 (liftStrip (finiteModeTerm k ψ)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z : PeriodicStrip, |finiteModeTerm k ψ z| ≤ C) ∧
      (∃ ht : MemLp (finiteModeTerm k ψ) 2 volume,
        ht.toLp (finiteModeTerm k ψ) = embedModePosCLM k (ψ.toLp 2 volume)) ∧
      MemLp (partialX (finiteModeTerm k ψ)) 2 volume ∧
      MemLp (partialY (finiteModeTerm k ψ)) 2 volume := by
  obtain ⟨⟨C0, _, hC0⟩, hψ_lp⟩ := schwartz_bounded_and_memLp ψ
  obtain ⟨_, hdψ_lp⟩ := schwartz_bounded_and_memLp (SchwartzMap.derivCLM ℂ ℂ ψ)
  let c : ℝ := if k = 0 then 1 else 2
  have hc_le : |c| ≤ 2 := by dsimp only [c]; split_ifs <;> norm_num
  have hterm_eq : ∀ z, finiteModeTerm k ψ z = c * (ψ z.2 * fourier (k : ℤ) z.1).re :=
    fun z ↦ by by_cases hk : k = 0 <;> simp [finiteModeTerm, c, hk]
  have hcd : ContDiff ℝ 1 (liftStrip (finiteModeTerm k ψ)) := by
    rw [show liftStrip (finiteModeTerm k ψ) = fun p : ℝ × ℝ ↦ c * Complex.reCLM
        (ψ p.2 * Complex.exp (Complex.I * (k : ℂ) * (p.1 : ℂ))) from funext fun p ↦ by
      change finiteModeTerm k ψ ((p.1 : Torus2Pi), p.2) = _
      rw [hterm_eq, fourier_torus2Pi_coe]; simp [Complex.reCLM_apply]]
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp (((ψ.smooth 1).comp contDiff_snd).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        contDiff_fst)))))
  have hae : (embedModePosCLM k (ψ.toLp 2 volume) : PeriodicStrip → ℝ) =ᵐ[volume]
      finiteModeTerm k ψ := by
    by_cases hk : k = 0
    · subst hk; filter_upwards [coeFn_embedModeZeroCLM (ψ.toLp 2 volume),
        ae_strip_of_ae_y (ψ.coeFn_toLp 2 volume)] with z hz hψz
      rw [embedModePosCLM_zero, hz, hψz]; simp [finiteModeTerm]
    · filter_upwards [coeFn_embedModePosCLM hk (ψ.toLp 2 volume),
        ae_strip_of_ae_y (ψ.coeFn_toLp 2 volume)] with z hz hψz
      rw [hz, hψz]; simp [finiteModeTerm, hk]
  have hmem_re : ∀ {M : ℝ} {φ : SchwartzMap ℝ ℂ} {G : PeriodicStrip → ℂ},
      MemLp (fun z : PeriodicStrip ↦ ‖φ z.2‖) 2 volume → Continuous G →
      (∀ z, ‖G z‖ ≤ M * ‖φ z.2‖) → MemLp (fun z ↦ c * (G z).re) 2 volume :=
    fun {M} _ _ hL hG hle ↦ (hL.const_mul (2 * M)).mono' (Continuous.aestronglyMeasurable
      (continuous_const.mul (Complex.continuous_re.comp hG))) (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul hc_le ((Complex.abs_re_le_norm _).trans (hle z)) (abs_nonneg _)
          zero_le_two).trans_eq (by ring))
  refine ⟨hcd, ⟨2 * C0, by positivity, fun z ↦ by
    rw [hterm_eq, abs_mul]; exact mul_le_mul hc_le ((Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]; exact hC0 z.2))
      (abs_nonneg _) zero_le_two⟩, ⟨(Lp.memLp _).ae_eq hae,
    Lp.ext_iff.mpr ((MemLp.coeFn_toLp _).trans hae.symm)⟩, ?_, ?_⟩
  · rw [show partialX (finiteModeTerm k ψ) = fun z ↦
        c * (ψ z.2 * (Complex.I * (k : ℂ) * fourier (k : ℤ) z.1)).re from funext fun ⟨θ, y⟩ ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [partialX_coe, show (fun x' : ℝ ↦ finiteModeTerm k ψ ((x' : Torus2Pi), y)) =
          fun x' : ℝ ↦ c * Complex.reCLM (ψ y * Complex.exp (Complex.I * (k : ℂ) * (x' : ℂ)))
        from funext fun x' ↦ by
          rw [hterm_eq, fourier_torus2Pi_coe]; simp [Complex.reCLM_apply]]
      exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((((hasDerivAt_id' x).ofReal_comp
        ).const_mul (Complex.I * (k : ℂ))).cexp.const_mul (ψ y))).const_mul c).congr_deriv
        (by simp only [fourier_torus2Pi_coe, Int.cast_natCast, Complex.reCLM_apply]
            exact congrArg (c * ·) (congrArg Complex.re (by push_cast; ring)))).deriv]
    exact hmem_re hψ_lp ((ψ.continuous.comp continuous_snd).mul
      (continuous_const.mul ((map_continuous (fourier (k : ℤ))).comp continuous_fst))) fun z ↦ by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast,
          fourier_apply, Circle.norm_coe, mul_one]; exact le_of_eq (by ring)
  · rw [show partialY (finiteModeTerm k ψ) = fun z ↦
        c * (SchwartzMap.derivCLM ℂ ℂ ψ z.2 * fourier (k : ℤ) z.1).re from funext fun z ↦ by
      rw [partialY_def, show (fun y' : ℝ ↦ finiteModeTerm k ψ (z.1, y')) = fun y' : ℝ ↦
          c * Complex.reCLM (ψ y' * fourier (k : ℤ) z.1) from funext fun y' ↦ by rw [hterm_eq]; rfl]
      exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.2
        ((ψ.hasDerivAt z.2).mul_const (fourier (k : ℤ) z.1))).const_mul c).congr_deriv
        (by simp [SchwartzMap.derivCLM_apply])).deriv]
    exact hmem_re hdψ_lp (((SchwartzMap.derivCLM ℂ ℂ ψ).continuous.comp
      continuous_snd).mul ((map_continuous (fourier (k : ℤ))).comp continuous_fst)) fun z ↦ by
        rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, one_mul]

private lemma finiteModeSchwartz_props (N : ℕ) (φ : ℕ → SchwartzMap ℝ ℂ) :
    let V : PeriodicStrip → ℝ := finiteModeSchwartzFun N φ
    let v : StripL2 := ∑ k ∈ Finset.range N, embedModePosCLM k ((φ k).toLp 2 volume)
    ContDiff ℝ 1 (liftStrip V) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ z : PeriodicStrip, |V z| ≤ C) ∧
      ∃ (hV : MemLp V 2 volume) (_hVx : MemLp (partialX V) 2 volume)
        (_hVy : MemLp (partialY V) 2 volume), hV.toLp V = v := by
  intro V v; have hterm := fun k ↦ finiteModeTerm_props k (φ k)
  have hV_cd : ContDiff ℝ 1 (liftStrip V) := (show liftStrip V = fun p : ℝ × ℝ ↦
      ∑ k ∈ Finset.range N, liftStrip (finiteModeTerm k (φ k)) p from rfl) ▸
    ContDiff.sum fun k _ ↦ (hterm k).1
  have hV_mem : MemLp V 2 volume := memLp_sum_range N _ fun k _ ↦ (hterm k).2.2.1.1
  have hpx_eq : partialX V = fun z ↦ ∑ k ∈ Finset.range N, partialX (finiteModeTerm k (φ k)) z :=
    funext fun ⟨θ, y⟩ ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ; rw [partialX_coe]
      rw [show (fun x' : ℝ ↦ V ((x' : Torus2Pi), y)) = fun x' ↦ ∑ k ∈ Finset.range N,
          (liftStrip (finiteModeTerm k (φ k)) ∘ fun x'' : ℝ ↦ (x'', y)) x' from rfl,
        (HasDerivAt.fun_sum fun k _ ↦ ((hterm k).1.differentiable one_ne_zero (x, y)).comp
          (f := fun x' : ℝ ↦ (x', y)) x (differentiableAt_id.prodMk (differentiableAt_const y))
          |>.hasDerivAt).deriv]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [partialX_coe]; rfl
  have hpy_eq : partialY V = fun z ↦ ∑ k ∈ Finset.range N, partialY (finiteModeTerm k (φ k)) z :=
    funext fun ⟨θ, y⟩ ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ; rw [partialY_def]
      rw [show (fun y' : ℝ ↦ V ((x : Torus2Pi), y')) = fun y' ↦ ∑ k ∈ Finset.range N,
          (liftStrip (finiteModeTerm k (φ k)) ∘ fun y'' : ℝ ↦ (x, y'')) y' from rfl,
        (HasDerivAt.fun_sum fun k _ ↦ ((hterm k).1.differentiable one_ne_zero (x, y)).comp
          (f := fun y' : ℝ ↦ (x, y')) y ((differentiableAt_const x).prodMk differentiableAt_id)
          |>.hasDerivAt).deriv]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [partialY_def]; rfl
  choose C_fun hC_nonneg hC_fun using fun k ↦ (hterm k).2.1
  refine ⟨hV_cd, ⟨∑ k ∈ Finset.range N, C_fun k, Finset.sum_nonneg fun k _ ↦ hC_nonneg k,
    fun z ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hC_fun k z)⟩,
    hV_mem, hpx_eq ▸ memLp_sum_range N _ fun k _ ↦ (hterm k).2.2.2.1,
    hpy_eq ▸ memLp_sum_range N _ fun k _ ↦ (hterm k).2.2.2.2, (Lp.ext_iff.mpr ?_).trans
      (Finset.sum_congr rfl fun k _ ↦ (hterm k).2.2.1.2)⟩
  filter_upwards [hV_mem.coeFn_toLp, coeFn_sum_range_stripL2 N
    (fun k ↦ (hterm k).2.2.1.1.toLp (finiteModeTerm k (φ k))),
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ (hterm k).2.2.1.1.coeFn_toLp] with
    z h1 h2 h3; rw [h1, h2]; exact Finset.sum_congr rfl fun k hk ↦ (h3 k hk).symm

private lemma inner_divFree_advect_finiteModeSchwartz {u₁ u₂ : StripL2}
    (hu₁_h1 : MemStripH1 u₁) (hu₂_h1 : MemStripH1 u₂)
    (hdiv : stripPartialX u₁ + stripPartialY u₂ = 0)
    (hu₁_inf : eLpNorm u₁ ⊤ volume ≠ ⊤) (hu₂_inf : eLpNorm u₂ ⊤ volume ≠ ⊤)
    (N : ℕ) (φ : ℕ → SchwartzMap ℝ ℂ) :
    let v : StripL2 := ∑ k ∈ Finset.range N, embedModePosCLM k ((φ k).toLp 2 volume)
    ⟪stripMulLinftyL2 u₁ (stripPartialX v) + stripMulLinftyL2 u₂ (stripPartialY v), v⟫_ℝ = 0 := by
  intro v; obtain ⟨hV_cd, ⟨C, _, hC⟩, hV, hVx, hVy, hV_eq⟩ := finiteModeSchwartz_props N φ
  set V : PeriodicStrip → ℝ := finiteModeSchwartzFun N φ
  let V2 : PeriodicStrip → ℝ := fun z ↦ V z ^ 2
  have hV2_mem : MemLp V2 2 volume := (hV.norm.const_mul C).mono' (hV.aestronglyMeasurable.pow 2)
    (.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, sq]
                           exact mul_le_mul_of_nonneg_right (hC z) (abs_nonneg _))
  have hpx_V2 : partialX V2 = fun z ↦ 2 * V z * partialX V z := funext fun ⟨θ, y⟩ ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ; rw [partialX_coe, partialX_coe]
    rw [show (fun x' : ℝ ↦ V2 ((x' : Torus2Pi), y)) =
        (liftStrip V ∘ fun x' : ℝ ↦ (x', y)) ^ 2 from rfl,
      (((hV_cd.differentiable one_ne_zero (x, y)).comp (f := fun x' : ℝ ↦ (x', y)) x
        (differentiableAt_id.prodMk (differentiableAt_const y))).hasDerivAt.pow 2).deriv]
    change (2 : ℝ) * V ((x : Torus2Pi), y) ^ (2 - 1) *
      deriv (fun x' : ℝ ↦ V ((x' : Torus2Pi), y)) x = _; ring
  have hpy_V2 : partialY V2 = fun z ↦ 2 * V z * partialY V z := funext fun ⟨θ, y⟩ ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ; rw [partialY_def, partialY_def]
    rw [show (fun y' : ℝ ↦ V2 ((x : Torus2Pi), y')) =
        (liftStrip V ∘ fun y' : ℝ ↦ (x, y')) ^ 2 from rfl,
      (((hV_cd.differentiable one_ne_zero (x, y)).comp (f := fun y' : ℝ ↦ (x, y')) y
        ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt.pow 2).deriv]
    change (2 : ℝ) * V ((x : Torus2Pi), y) ^ (2 - 1) *
      deriv (fun y' : ℝ ↦ V ((x : Torus2Pi), y')) y = _; ring
  have hmul_bd : ∀ {W : PeriodicStrip → ℝ}, MemLp W 2 volume →
      MemLp (fun z ↦ 2 * V z * W z) 2 volume := fun {W} hW ↦ (hW.norm.const_mul (2 * C)).mono'
    ((aestronglyMeasurable_const.mul hV.aestronglyMeasurable).mul hW.aestronglyMeasurable)
    (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC z) zero_le_two)
        (abs_nonneg _))
  have hV2x_mem : MemLp (partialX V2) 2 volume := hpx_V2 ▸ hmul_bd hVx
  have hV2y_mem : MemLp (partialY V2) 2 volume := hpy_V2 ▸ hmul_bd hVy
  have hV2_h1 := memStripH1_toLp (hV_cd.pow 2) hV2_mem hV2x_mem hV2y_mem
  have hmul_inner : ∀ {u : StripL2} (_ : eLpNorm u ⊤ volume ≠ ⊤) {dV dV2 : StripL2}
      {W W2 : PeriodicStrip → ℝ} (hW : MemLp W 2 volume) (hW2 : MemLp W2 2 volume),
      dV = hW.toLp W → dV2 = hW2.toLp W2 → (∀ z, W2 z = 2 * V z * W z) →
      2 * ⟪stripMulLinftyL2 u dV, v⟫_ℝ = ⟪u, dV2⟫_ℝ :=
    fun {u} hu {dV dV2 W W2} hW hW2 hd1 hd2 hW2eq ↦ by
      rw [L2.inner_def, L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [coeFn_stripMulLinftyL2 hu, hd1 ▸ hW.coeFn_toLp, hV_eq ▸ hV.coeFn_toLp,
        hd2 ▸ hW2.coeFn_toLp] with z hm hx hv hv2
      rw [hm, hx, hv, hv2, hW2eq z]; simp only [RCLike.inner_apply, conj_trivial]; ring
  have h1 := hmul_inner hu₁_inf hVx hV2x_mem (hV_eq ▸ stripPartialX_toLp hV_cd hV hVx)
    (stripPartialX_toLp (hV_cd.pow 2) hV2_mem hV2x_mem) (congrFun hpx_V2)
  have h2 := hmul_inner hu₂_inf hVy hV2y_mem (hV_eq ▸ stripPartialY_toLp hV_cd hV hVx hVy)
    (stripPartialY_toLp (hV_cd.pow 2) hV2_mem hV2x_mem hV2y_mem) (congrFun hpy_V2)
  have hdiv_i := congrArg (⟪·, hV2_mem.toLp V2⟫_ℝ) hdiv
  rw [inner_add_left, inner_zero_left] at hdiv_i; rw [inner_add_left]
  linarith [inner_stripPartialX_left (memStripH1x_of_memStripH1 hu₁_h1)
    (memStripH1x_of_memStripH1 hV2_h1), inner_stripPartialY_left hu₂_h1 hV2_h1]

private lemma exists_finiteModeSchwartz_stripH1_close {ω : StripL2} (hω : MemStripH1 ω)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (φ : ℕ → SchwartzMap ℝ ℂ),
      let v : StripL2 := ∑ k ∈ Finset.range N, embedModePosCLM k ((φ k).toLp 2 volume)
      ‖v - ω‖ < δ ∧ ‖stripPartialX v - stripPartialX ω‖ < δ ∧
        ‖stripPartialY v - stripPartialY ω‖ < δ := by
  have hx := memStripH1x_of_memStripH1 hω
  have htend : ∀ f : StripL2, ∃ M, ∀ n ≥ M,
      ‖(∑ k ∈ Finset.range n, projModeL2 k f) - f‖ < δ / 2 := fun f ↦ by
    simpa only [dist_eq_norm] using Metric.tendsto_atTop.mp
      (hasSum_projModeL2 f).tendsto_sum_nat (δ / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := htend ω; obtain ⟨Nx, hNx⟩ := htend (stripPartialX ω)
  obtain ⟨Ny, hNy⟩ := htend (stripPartialY ω); set N : ℕ := max N0 (max Nx Ny)
  let η : ℝ := δ / (2 * ((N : ℝ) + 1) * (Real.sqrt (4 * Real.pi) * ((N : ℝ) + 1) + 1))
  have hη : 0 < η := by positivity
  choose φ hφ0 hφy using fun k : ℕ ↦
    exists_schwartz_modeH1_close ((memStripH1_iff.mp hω).1 (k : ℤ)) hη
  have htri_sum : ∀ {f : StripL2} {a b : ℕ → ModeL2},
      ‖(∑ k ∈ Finset.range N, projModeL2 k f) - f‖ < δ / 2 →
      (∀ k, projModeL2 k f = embedModePosCLM k (b k)) →
      (∀ k ∈ Finset.range N, ‖a k - b k‖ ≤ ((N : ℝ) + 1) * η) →
      ‖(∑ k ∈ Finset.range N, embedModePosCLM k (a k)) - f‖ < δ := fun {f a b} hf hp hab ↦ by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ k ∈ Finset.range N, projModeL2 k f) _
      ).trans_lt ((add_lt_add ?_ hf).trans_eq (add_halves δ))
    rw [← Finset.sum_sub_distrib, show (∑ k ∈ Finset.range N, (embedModePosCLM k (a k) -
      projModeL2 k f)) = ∑ k ∈ Finset.range N, embedModePosCLM k (a k - b k) from
      Finset.sum_congr rfl fun k _ ↦ by rw [hp k, ← map_sub]]
    refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum fun k hk ↦
      (norm_embedModePosCLM_le k _).trans (mul_le_mul_of_nonneg_left (hab k hk)
        (Real.sqrt_nonneg _))).trans_lt ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hdn : (N : ℝ) * (Real.sqrt (4 * Real.pi) * ((N : ℝ) + 1)) <
        ((N : ℝ) + 1) * (Real.sqrt (4 * Real.pi) * ((N : ℝ) + 1) + 1) := by
      nlinarith [Real.sqrt_nonneg (4 * Real.pi), (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
        mul_nonneg (Nat.cast_nonneg N) (Real.sqrt_nonneg (4 * Real.pi))]
    dsimp only [η]; simp only [← mul_div_assoc]; rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  refine ⟨N, φ, htri_sum (hN0 N (le_max_left _ _)) (fun k ↦ by rw [projModeL2_def]; rfl)
      fun k _ ↦ (hφ0 k).le.trans (le_mul_of_one_le_left hη.le (by linarith)), ?_, ?_⟩
  · rw [(sum_range_deriv_pair memStripH1x_zero memStripH1x_add stripPartialX (by simp)
      stripPartialX_add N _ fun k ↦ memStripH1x_of_memStripH1 (memStripH1_embedModePosCLM k
        (memModeH1_of_memModeH2 (memModeH2_schwartz (φ k))))).2]
    simp_rw [stripPartialX_embedModePosCLM]
    refine htri_sum (hNx N (le_trans (le_max_left _ _) (le_max_right _ _)))
      (fun k ↦ by rw [projModeL2_stripPartialX hx, projModeL2_def, ContinuousLinearMap.comp_apply,
        stripPartialX_embedModePosCLM]) fun k hk ↦ ?_
    rw [← smul_sub, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast (Finset.mem_range.mp hk).le.trans (Nat.le_succ N))
      (hφ0 k).le (norm_nonneg _) (by positivity)
  · rw [(sum_range_deriv_pair memStripH1_zero memStripH1_add stripPartialY (by simp)
        stripPartialY_add N _ fun k ↦ memStripH1_embedModePosCLM k (memModeH1_of_memModeH2
          (memModeH2_schwartz (φ k)))).2, Finset.sum_congr rfl fun k _ ↦
      stripPartialY_embedModePosCLM k (memModeH1_of_memModeH2 (memModeH2_schwartz (φ k)))]
    exact htri_sum (hNy N (le_trans (le_max_right _ _) (le_max_right _ _)))
      (fun k ↦ by rw [projModeL2_stripPartialY hω, projModeL2_def, ContinuousLinearMap.comp_apply,
        stripPartialY_embedModePosCLM k ((memStripH1_iff.mp hω).1 (k : ℤ))])
      fun k _ ↦ (hφy k).le.trans (le_mul_of_one_le_left hη.le (by linarith))

/-- Skew-symmetry of non-shear advection $\langle \tilde{u}\cdot\nabla\omega, \omega \rangle = 0$
for all $\omega \in H^1$ with $\tilde{u} \in L^\infty$. -/
theorem inner_stripAdvectNonzero_self {ω : StripL2} (hω : MemStripH1 ω)
    (hinf : stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) ≠ ⊤) :
    ⟪stripAdvectNonzero ω, ω⟫_ℝ = 0 := by
  set u₁ := stripVelNonzeroX ω; set u₂ := stripVelNonzeroY ω
  have hu₁_inf := ne_top_of_le_ne_top hinf (eLpNorm_fst_le_stripPairLinfty u₁ u₂)
  have hu₂_inf := ne_top_of_le_ne_top hinf (eLpNorm_snd_le_stripPairLinfty u₁ u₂)
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  let C1 : ℝ := (eLpNorm u₁ ⊤ volume).toReal + (eLpNorm u₂ ⊤ volume).toReal
  let δ : ℝ := min 1 (ε / (2 * (C1 * (‖ω‖ + 1) + ‖stripAdvectNonzero ω‖ + 1)))
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨N, φ, hv0, hvx, hvy⟩ := exists_finiteModeSchwartz_stripH1_close hω hδ0
  set v : StripL2 := ∑ k ∈ Finset.range N, embedModePosCLM k ((φ k).toLp 2 volume)
  let adv : StripL2 := stripMulLinftyL2 u₁ (stripPartialX v) + stripMulLinftyL2 u₂ (stripPartialY v)
  have hv_h1 : MemStripH1 v := (sum_range_deriv_pair memStripH1_zero memStripH1_add stripPartialY
    (by simp) stripPartialY_add N _ fun k ↦ memStripH1_embedModePosCLM k
      (memModeH1_of_memModeH2 (memModeH2_schwartz (φ k)))).1
  have hv_zero := inner_divFree_advect_finiteModeSchwartz (memStripH1_stripVelNonzeroX ω)
    (memStripH1_stripVelNonzeroY ω) (div_stripVelNonzero_eq_zero ω) hu₁_inf hu₂_inf N φ
  have hpx := stripPartialX_sub (memStripH1x_of_memStripH1 hv_h1) (memStripH1x_of_memStripH1 hω)
  have hpy := stripPartialY_sub hv_h1 hω
  have hnorm_diff : ‖adv - stripAdvectNonzero ω‖ ≤ C1 * δ := by
    rw [show adv - stripAdvectNonzero ω =
        stripMulLinftyL2 u₁ (stripPartialX (v - ω)) + stripMulLinftyL2 u₂ (stripPartialY (v - ω))
      by dsimp only [adv]; rw [stripAdvectNonzero_def, hpx, hpy,
        stripMulLinftyL2_sub_right hu₁_inf, stripMulLinftyL2_sub_right hu₂_inf]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (norm_stripMulLinftyL2_le hu₁_inf)
      (norm_stripMulLinftyL2_le hu₂_inf)).trans ?_)
    rw [hpx, hpy]; dsimp only [C1]; nlinarith [ENNReal.toReal_nonneg (a := eLpNorm u₁ ⊤ volume),
      ENNReal.toReal_nonneg (a := eLpNorm u₂ ⊤ volume)]
  have hv_norm : ‖v‖ ≤ ‖ω‖ + 1 := by
    have hδ1 : δ ≤ 1 := min_le_left _ _; have := norm_add_le (v - ω) ω
    rw [sub_add_cancel] at this; linarith [hv0.le]
  rw [zero_add, show ⟪stripAdvectNonzero ω, ω⟫_ℝ =
      -⟪adv - stripAdvectNonzero ω, v⟫_ℝ - ⟪stripAdvectNonzero ω, v - ω⟫_ℝ by
      rw [inner_sub_left, inner_sub_right, show ⟪adv, v⟫_ℝ = 0 from hv_zero]; ring]
  have hpos : 0 < C1 * (‖ω‖ + 1) + ‖stripAdvectNonzero ω‖ + 1 := by positivity
  have hle : (C1 * (‖ω‖ + 1) + ‖stripAdvectNonzero ω‖ + 1) * δ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le).trans_eq (by field_simp [hpos.ne'])
  rw [add_mul, add_mul, one_mul] at hle
  have hbd1 : |-⟪adv - stripAdvectNonzero ω, v⟫_ℝ - ⟪stripAdvectNonzero ω, v - ω⟫_ℝ| ≤
      ‖adv - stripAdvectNonzero ω‖ * ‖v‖ + ‖stripAdvectNonzero ω‖ * ‖v - ω‖ :=
    (abs_sub _ _).trans (add_le_add ((abs_neg _).trans_le (abs_real_inner_le_norm _ _))
      (abs_real_inner_le_norm _ _))
  have hbd := hbd1.trans (add_le_add (mul_le_mul hnorm_diff hv_norm (norm_nonneg _)
    (mul_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hδ0.le))
    (mul_le_mul_of_nonneg_left hv0.le (norm_nonneg _)))
  linarith [hδ0]

/-- Full nonlinear forcing $-(u_s \partial_x \tilde{\omega} + \tilde{u} \cdot \nabla \omega)$
combining the shear and non-shear channels `(467)`–`(468)` on `StripL2`. -/
def stripTotalNonlinearForcing (u_s ω : StripL2) : StripL2 :=
  -(stripMulLinftyL2 u_s (stripPartialX (projNonzeroL2 ω)) + stripAdvectNonzero ω)

/-- Definitional formula for `stripTotalNonlinearForcing`. -/
lemma stripTotalNonlinearForcing_def (u_s ω : StripL2) :
    stripTotalNonlinearForcing u_s ω =
      -(stripMulLinftyL2 u_s (stripPartialX (projNonzeroL2 ω)) + stripAdvectNonzero ω) := by rfl

/-- Non-shear projection of `stripTotalNonlinearForcing` recovers `stripNonlinearForcing`. -/
@[simp, grind =] theorem projNonzeroL2_stripTotalNonlinearForcing (u_s ω : StripL2) :
    projNonzeroL2 (stripTotalNonlinearForcing u_s ω) = stripNonlinearForcing u_s ω := by
  rw [stripTotalNonlinearForcing_def, map_neg, stripNonlinearForcing_def]

/-- Zero-mode projection of `stripTotalNonlinearForcing` equals
$-\mathbb{P}_0(\tilde{u} \cdot \nabla \omega)$ when $\mathbb{P}_{\neq} u_s = 0$ and
$u_s \in L^\infty$. -/
theorem projZeroL2_stripTotalNonlinearForcing_eq {u_s ω : StripL2}
    (hus : projNonzeroL2 u_s = 0) (hu_inf : eLpNorm u_s ⊤ volume ≠ ⊤) :
    projZeroL2 (stripTotalNonlinearForcing u_s ω) = -projZeroL2 (stripAdvectNonzero ω) := by
  rw [stripTotalNonlinearForcing_def, map_neg, map_add,
    projZeroL2_stripMulLinftyL2_shear_eq_zero hus hu_inf (projZeroL2_stripPartialX _), zero_add]

/-- Total nonlinear skew-symmetry:
$\langle \mathrm{stripTotalNonlinearForcing}\;u_s\;\omega, \omega \rangle = 0$ when
$\mathbb{P}_{\neq} u_s = 0$, $u_s \in L^\infty$, $\omega \in H^1$, and $\tilde{u} \in L^\infty$. -/
theorem inner_stripTotalNonlinearForcing_self {u_s ω : StripL2}
    (hus : projNonzeroL2 u_s = 0) (hu_inf : eLpNorm u_s ⊤ volume ≠ ⊤)
    (hω : MemStripH1 ω) (hinf : stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) ≠ ⊤) :
    ⟪stripTotalNonlinearForcing u_s ω, ω⟫_ℝ = 0 := by
  rw [stripTotalNonlinearForcing_def, inner_neg_left, inner_add_left,
    inner_stripMulLinftyL2_stripPartialX_self hus hu_inf
      (memStripH1x_of_memStripH1 (memStripH1_projNonzeroL2 hω)),
    inner_stripAdvectNonzero_self hω hinf, add_zero, neg_zero]

/-! ### 3. Reynolds Stress and Weak Divergence Identity -/

/-- Reynolds stress shear profile $\mathbb{P}_0(\tilde{u}_1 \tilde{u}_2)$ on `StripL2`. -/
def stripReynoldsStress (ω : StripL2) : StripL2 :=
  projZeroL2 (stripMulLinftyL2 (stripVelNonzeroX ω) (stripVelNonzeroY ω))

/-- Definitional formula for `stripReynoldsStress`. -/
lemma stripReynoldsStress_def (ω : StripL2) :
    stripReynoldsStress ω =
      projZeroL2 (stripMulLinftyL2 (stripVelNonzeroX ω) (stripVelNonzeroY ω)) := by rfl

/-- `stripReynoldsStress` lies in the shear subspace $\mathbb{P}_0 L^2$. -/
@[simp, grind =] theorem projZeroL2_stripReynoldsStress (ω : StripL2) :
    projZeroL2 (stripReynoldsStress ω) = stripReynoldsStress ω := by
  rw [stripReynoldsStress_def, projZeroL2_projZeroL2]

/-- `stripReynoldsStress` has zero non-shear part ($\mathbb{P}_{\neq} R = 0$). -/
@[simp, grind =] theorem projNonzeroL2_stripReynoldsStress (ω : StripL2) :
    projNonzeroL2 (stripReynoldsStress ω) = 0 := by
  rw [stripReynoldsStress_def, projNonzeroL2_projZeroL2]

private lemma norm_stripVelNonzeroY_le (ω : StripL2) :
    ‖stripVelNonzeroY ω‖ ≤ ‖projNonzeroL2 ω‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [stripVelNonzeroY_apply]
    exact (le_add_of_nonneg_right (sq_nonneg ‖stripStreamDy ω‖)).trans
      (norm_stripStreamGrad_sq_le_projNonzeroL2 ω)

/-- $L^2$ bound for `stripReynoldsStress`:
$\|\mathbb{P}_0(\tilde{u}_1 \tilde{u}_2)\|_{L^2} \le
\|\tilde{u}\|_{L^\infty} \|\mathbb{P}_{\neq} \omega\|_{L^2}$. -/
theorem norm_stripReynoldsStress_le {ω : StripL2}
    (hinf : stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) ≠ ⊤) :
    ‖stripReynoldsStress ω‖ ≤
      (stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω)).toReal * ‖projNonzeroL2 ω‖ :=
  (norm_projZeroL2_apply_le _).trans ((norm_stripMulLinftyL2_le (ne_top_of_le_ne_top hinf
    (eLpNorm_fst_le_stripPairLinfty _ _))).trans (mul_le_mul (ENNReal.toReal_mono hinf
    (eLpNorm_fst_le_stripPairLinfty _ _)) (norm_stripVelNonzeroY_le ω) (norm_nonneg _)
    ENNReal.toReal_nonneg))

private def schwartzRealPartL2 (η : SchwartzMap ℝ ℂ) : ModeL2 :=
  (1 / 2 : ℝ) • (η.toLp 2 volume + modeConj (η.toLp 2 volume))

private lemma coeFn_schwartzRealPartL2 (η : SchwartzMap ℝ ℂ) :
    (schwartzRealPartL2 η : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ ((η y).re : ℂ) := by
  dsimp only [schwartzRealPartL2]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (η.toLp 2 volume + modeConj (η.toLp 2 volume)),
    Lp.coeFn_add (η.toLp 2 volume) (modeConj (η.toLp 2 volume)), coeFn_modeConj (η.toLp 2 volume),
    η.coeFn_toLp 2 volume] with y hsm hadd hc hη
  rw [hsm, Pi.smul_apply, Complex.real_smul, hadd, Pi.add_apply, hc, hη, Complex.add_conj]
  push_cast; ring

private lemma modeConj_schwartzRealPartL2 (η : SchwartzMap ℝ ℂ) :
    modeConj (schwartzRealPartL2 η) = schwartzRealPartL2 η := by
  rw [schwartzRealPartL2, map_smul, map_add, modeConj_modeConj, add_comm]

private lemma memModeH2_schwartzRealPartL2 (η : SchwartzMap ℝ ℂ) :
    MemModeH2 (schwartzRealPartL2 η) :=
  memModeH2_smul_real _
    (memModeH2_add (memModeH2_schwartz η) (memModeH2_modeConj (memModeH2_schwartz η)))

private lemma modeDerivY_schwartzRealPartL2 (η : SchwartzMap ℝ ℂ) :
    modeDerivY (schwartzRealPartL2 η) = schwartzRealPartL2 (SchwartzMap.derivCLM ℂ ℂ η) := by
  have h1 := memModeH1_of_memModeH2 (memModeH2_schwartz η)
  rw [schwartzRealPartL2, modeDerivY_smul_real _ (memModeH1_add h1 (memModeH1_modeConj h1)),
    modeDerivY_add h1 (memModeH1_modeConj h1), modeDerivY_modeConj h1, modeDerivY_schwartz]; rfl

private lemma shear_schwartzRealPart_props (η : SchwartzMap ℝ ℂ) :
    let ψ := embedModeZeroCLM (schwartzRealPartL2 η)
    projNonzeroL2 ψ = 0 ∧ projZeroL2 ψ = ψ ∧ MemStripH1 ψ ∧ eLpNorm ψ ⊤ volume ≠ ⊤ := by
  intro ψ
  have h0 : projNonzeroL2 ψ = 0 := stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_projNonzeroL2, map_zero]; split_ifs with hj
    exacts [rfl, stripModeCLM_embedModeZeroCLM_ne_zero hj _]
  have hp0 : projZeroL2 ψ = ψ := stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_projZeroL2]; split_ifs with hj
    · subst hj; rfl
    · exact (stripModeCLM_embedModeZeroCLM_ne_zero hj _).symm
  have hh1 := memStripH1_embedModePosCLM 0
    (memModeH1_of_memModeH2 (memModeH2_schwartzRealPartL2 η))
  exact ⟨h0, hp0, hh1, eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero h0 hh1⟩

private lemma inner_stripModeCLM_zero_eq_of_modeConj (g : StripL2) {w : ModeL2}
    (hw : modeConj w = w) :
    ⟪stripModeCLM 0 g, w⟫_ℂ = (((2 * Real.pi)⁻¹ * ⟪g, embedModeZeroCLM w⟫_ℝ : ℝ) : ℂ) := by
  have hw_im : ∀ᵐ y ∂volume, (w y).im = 0 := by
    filter_upwards [hw ▸ coeFn_modeConj w] with y hy; exact Complex.conj_eq_iff_im.mp hy.symm
  have him : (⟪stripModeCLM 0 g, w⟫_ℂ).im = 0 := by
    rw [L2.inner_def]; change Complex.imCLM (∫ y : ℝ, ⟪stripModeCLM 0 g y, w y⟫_ℂ) = 0
    rw [← Complex.imCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
    filter_upwards [im_stripModeCLM_zero g, hw_im] with y hg hw0
    rw [Complex.imCLM_apply, RCLike.inner_apply, ← Complex.re_add_im (stripModeCLM 0 g y),
      hg, ← Complex.re_add_im (w y), hw0]; simp
  have hre : ⟪g, embedModeZeroCLM w⟫_ℝ = 2 * Real.pi * (⟪stripModeCLM 0 g, w⟫_ℂ).re := by
    rw [inner_stripL2_eq_tsum, tsum_eq_single 0 fun j hj ↦ by
      simp [stripModeCLM_embedModeZeroCLM_ne_zero hj w],
      stripModeCLM_embedModeZeroCLM_zero_of_im_zero hw_im]
  rw [show ⟪stripModeCLM 0 g, w⟫_ℂ = ((⟪stripModeCLM 0 g, w⟫_ℂ).re : ℂ) from Complex.ext rfl him,
    hre]; congr 1; field_simp [Real.two_pi_pos.ne']

private lemma mul_schwartz_real_memStripH1 (η : SchwartzMap ℝ ℂ) {f : StripL2}
    (hf : MemStripH1 f) :
    let ψ := embedModeZeroCLM (schwartzRealPartL2 η)
    let ψ' := embedModeZeroCLM (schwartzRealPartL2 (SchwartzMap.derivCLM ℂ ℂ η))
    MemStripH1 (stripMulLinftyL2 ψ f) ∧
      stripPartialX (stripMulLinftyL2 ψ f) = stripMulLinftyL2 ψ (stripPartialX f) ∧
      stripPartialY (stripMulLinftyL2 ψ f) =
        stripMulLinftyL2 ψ' f + stripMulLinftyL2 ψ (stripPartialY f) := by
  intro ψ ψ'; let η' := SchwartzMap.derivCLM ℂ ℂ η
  obtain ⟨hψ0, _, _, hψ_inf⟩ := shear_schwartzRealPart_props η
  obtain ⟨hψ'0, _, _, hψ'_inf⟩ := shear_schwartzRealPart_props η'
  let χ : ℝ → ℝ := Complex.reCLM ∘ η
  have hdχ : ∀ y, deriv χ y = (η' y).re := fun y ↦ by
    simpa [χ, η', Function.comp_apply, Complex.reCLM_apply, SchwartzMap.derivCLM_apply] using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (η.hasDerivAt y)).deriv
  have hχ_bdd : ∃ M : ℝ, ∀ y, |χ y| ≤ M ∧ |deriv χ y| ≤ M := by
    obtain ⟨⟨C0, _, hC0⟩, _⟩ := schwartz_bounded_and_memLp η
    obtain ⟨⟨C1, _, hC1⟩, _⟩ := schwartz_bounded_and_memLp η'
    exact ⟨max C0 C1, fun y ↦ ⟨(Complex.abs_re_le_norm _).trans ((hC0 y).trans (le_max_left _ _)),
      hdχ y ▸ (Complex.abs_re_le_norm _).trans ((hC1 y).trans (le_max_right _ _))⟩⟩
  have hmode0 : ∀ φ : SchwartzMap ℝ ℂ,
      stripModeCLM 0 (embedModeZeroCLM (schwartzRealPartL2 φ)) = schwartzRealPartL2 φ := fun φ ↦
    stripModeCLM_embedModeZeroCLM_zero_of_im_zero <|
      (coeFn_schwartzRealPartL2 φ).mono fun y hy ↦ by rw [hy]; simp
  have hmode_prod : ∀ j : ℤ, MemModeH1 (stripModeCLM j (stripMulLinftyL2 ψ f)) ∧
      modeDerivY (stripModeCLM j (stripMulLinftyL2 ψ f)) =
        stripModeCLM j (stripMulLinftyL2 ψ' f + stripMulLinftyL2 ψ (stripPartialY f)) := fun j ↦ by
    obtain ⟨hm1, hdy⟩ := memModeH1_mul_of_contDiff_bounded (Complex.reCLM.contDiff.comp
      (η.smooth 1)) hχ_bdd ((memStripH1_iff.mp hf).1 j) (by
        filter_upwards [coeFn_stripModeCLM_stripMulLinftyL2_of_shear hψ0 hψ_inf f j,
          hmode0 η ▸ coeFn_schwartzRealPartL2 η] with y h1 h2
        rw [h1, h2]; simp [Complex.ofReal_re, Function.comp_apply, Complex.reCLM_apply])
    refine ⟨hm1, Lp.ext_iff.mpr ?_⟩
    filter_upwards [hdy, map_add (stripModeCLM j) (stripMulLinftyL2 ψ' f)
        (stripMulLinftyL2 ψ (stripPartialY f)) ▸ Lp.coeFn_add _ _,
      coeFn_stripModeCLM_stripMulLinftyL2_of_shear hψ'0 hψ'_inf f j,
      coeFn_stripModeCLM_stripMulLinftyL2_of_shear hψ0 hψ_inf (stripPartialY f) j,
      hmode0 η' ▸ coeFn_schwartzRealPartL2 η', hmode0 η ▸ coeFn_schwartzRealPartL2 η] with
      y hL hadd hR1 hR2 hχ1 hχ0
    rw [hL, hadd, Pi.add_apply, hR1, hR2, hχ1, hχ0, hdχ y, stripModeCLM_stripPartialY hf j]
    simp [Complex.ofReal_re, Function.comp_apply, Complex.reCLM_apply]
  have hpx_mode : ∀ j : ℤ, (Complex.I * (j : ℂ)) • stripModeCLM j (stripMulLinftyL2 ψ f) =
      stripModeCLM j (stripMulLinftyL2 ψ (stripPartialX f)) := fun j ↦ Lp.ext_iff.mpr <| by
    filter_upwards [Lp.coeFn_smul (Complex.I * (j : ℂ)) (stripModeCLM j (stripMulLinftyL2 ψ f)),
      coeFn_stripModeCLM_stripMulLinftyL2_of_shear hψ0 hψ_inf f j,
      coeFn_stripModeCLM_stripMulLinftyL2_of_shear hψ0 hψ_inf (stripPartialX f) j,
      stripModeCLM_stripPartialX (memStripH1x_of_memStripH1 hf) j ▸
        Lp.coeFn_smul (Complex.I * (j : ℂ)) (stripModeCLM j f)] with y hsm h1 h2 h3
    rw [hsm, Pi.smul_apply, smul_eq_mul, h1, h2, h3, Pi.smul_apply, smul_eq_mul]; ring
  have hmem : MemStripH1 (stripMulLinftyL2 ψ f) := memStripH1_iff.mpr ⟨fun j ↦ (hmode_prod j).1,
    ((summable_norm_stripModeCLM_sq (stripMulLinftyL2 ψ (stripPartialX f))).add
      (summable_norm_stripModeCLM_sq (stripMulLinftyL2 ψ' f +
        stripMulLinftyL2 ψ (stripPartialY f)))).congr fun j ↦ by
      rw [← hpx_mode j, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
        mul_pow, sq_abs, (hmode_prod j).2]⟩
  exact ⟨hmem, stripL2_ext_modes fun j ↦ (stripModeCLM_stripPartialX
    (memStripH1x_of_memStripH1 hmem) j).trans (hpx_mode j),
    stripL2_ext_modes fun j ↦ (stripModeCLM_stripPartialY hmem j).trans (hmode_prod j).2⟩

private lemma inner_stripModeCLM_zero_stripAdvectNonzero_schwartz {ω : StripL2}
    (hω : MemStripH1 ω) (hinf : stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) ≠ ⊤)
    (η : SchwartzMap ℝ ℂ) :
    ⟪stripModeCLM 0 (stripAdvectNonzero ω), schwartzRealPartL2 η⟫_ℂ =
      -⟪stripModeCLM 0 (stripReynoldsStress ω), modeDerivY2 (schwartzRealPartL2 η)⟫_ℂ := by
  let η' := SchwartzMap.derivCLM ℂ ℂ η; let η'' := SchwartzMap.derivCLM ℂ ℂ η'
  let ψ := embedModeZeroCLM (schwartzRealPartL2 η)
  let ψ' := embedModeZeroCLM (schwartzRealPartL2 η')
  let ψ'' := embedModeZeroCLM (schwartzRealPartL2 η'')
  set u₁ := stripVelNonzeroX ω; set u₂ := stripVelNonzeroY ω
  have hu₁_inf := ne_top_of_le_ne_top hinf (eLpNorm_fst_le_stripPairLinfty u₁ u₂)
  have hu₂_inf := ne_top_of_le_ne_top hinf (eLpNorm_snd_le_stripPairLinfty u₁ u₂)
  obtain ⟨_, _, _, hψ_inf⟩ := shear_schwartzRealPart_props η
  obtain ⟨hψ'_0, _, _, hψ'_inf⟩ := shear_schwartzRealPart_props η'
  obtain ⟨_, hψ''_p0, _, hψ''_inf⟩ := shear_schwartzRealPart_props η''
  obtain ⟨hψu₁_h1, hψu₁_px, _⟩ := mul_schwartz_real_memStripH1 η (memStripH1_stripVelNonzeroX ω)
  obtain ⟨hψu₂_h1, _, hψu₂_py⟩ := mul_schwartz_real_memStripH1 η (memStripH1_stripVelNonzeroY ω)
  obtain ⟨hψ'u₂_h1, _, hψ'u₂_py⟩ :=
    mul_schwartz_real_memStripH1 η' (memStripH1_stripVelNonzeroY ω)
  have hskew : ∀ {f : StripL2}, MemStripH1 f → ⟪stripPartialX f, stripMulLinftyL2 ψ' f⟫_ℝ = 0 :=
    fun {f} hf ↦ by
      have hm := mul_schwartz_real_memStripH1 η' hf
      have hsym := inner_stripPartialX_left (memStripH1x_of_memStripH1 hf)
        (memStripH1x_of_memStripH1 hm.1)
      rw [hm.2.1, (real_inner_comm _ _).trans
        (inner_stripMulLinftyL2_left hψ'_inf (stripPartialX f) f)] at hsym
      linarith
  have hstep1 : ⟪stripAdvectNonzero ω, ψ⟫_ℝ = -⟪ω, stripMulLinftyL2 ψ' u₂⟫_ℝ := by
    rw [stripAdvectNonzero_def, inner_add_left, inner_stripMulLinftyL2_left hu₁_inf,
      inner_stripMulLinftyL2_left hu₂_inf, stripMulLinftyL2_comm hu₁_inf hψ_inf,
      stripMulLinftyL2_comm hu₂_inf hψ_inf, inner_stripPartialX_left (memStripH1x_of_memStripH1 hω)
        (memStripH1x_of_memStripH1 hψu₁_h1), inner_stripPartialY_left hω hψu₂_h1, hψu₁_px,
      hψu₂_py, inner_add_right]
    have hsum : ⟪ω, stripMulLinftyL2 ψ (stripPartialX u₁)⟫_ℝ +
        ⟪ω, stripMulLinftyL2 ψ (stripPartialY u₂)⟫_ℝ = 0 := by
      rw [← inner_add_right, ← stripMulLinftyL2_add_right hψ_inf, div_stripVelNonzero_eq_zero ω,
        stripMulLinftyL2_zero_right, inner_zero_right]
    linarith
  have hstep2 : ⟪ω, stripMulLinftyL2 ψ' u₂⟫_ℝ = ⟪projNonzeroL2 ω, stripMulLinftyL2 ψ' u₂⟫_ℝ := by
    conv_lhs => rw [← projZeroL2_add_projNonzeroL2 ω]
    rw [inner_add_left, inner_projZeroL2_left, projZeroL2_stripMulLinftyL2_shear_eq_zero hψ'_0
      hψ'_inf (projZeroL2_stripVelNonzeroY ω), inner_zero_right, zero_add]
  have hstep3 : -⟪projNonzeroL2 ω, stripMulLinftyL2 ψ' u₂⟫_ℝ =
      -⟪stripMulLinftyL2 u₁ u₂, ψ''⟫_ℝ := by
    rw [← curl_stripVelNonzero_eq_projNonzeroL2 ω, inner_sub_left,
      hskew (memStripH1_stripVelNonzeroY ω), zero_sub, neg_neg,
      inner_stripPartialY_left (memStripH1_stripVelNonzeroX ω) hψ'u₂_h1, hψ'u₂_py, inner_add_right]
    have hdz : ⟪u₁, stripMulLinftyL2 ψ' (stripPartialY u₂)⟫_ℝ = 0 := by
      rw [eq_neg_of_add_eq_zero_right (div_stripVelNonzero_eq_zero ω), stripMulLinftyL2_neg_right
        hψ'_inf, inner_neg_right, ← inner_stripMulLinftyL2_left hψ'_inf, real_inner_comm,
        hskew (memStripH1_stripVelNonzeroX ω), neg_zero]
    rw [hdz, add_zero, neg_inj, L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_stripMulLinftyL2 hψ''_inf, coeFn_stripMulLinftyL2 hu₁_inf] with z h1 h2
    simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]; ring
  rw [inner_stripModeCLM_zero_eq_of_modeConj _ (modeConj_schwartzRealPartL2 η),
    modeDerivY2_eq_modeDerivY_modeDerivY (memModeH2_schwartzRealPartL2 η),
    modeDerivY_schwartzRealPartL2, modeDerivY_schwartzRealPartL2,
    inner_stripModeCLM_zero_eq_of_modeConj _ (modeConj_schwartzRealPartL2 η''), hstep1, hstep2,
    hstep3, show ⟪stripReynoldsStress ω, ψ''⟫_ℝ = ⟪stripMulLinftyL2 u₁ u₂, ψ''⟫_ℝ by
      rw [stripReynoldsStress_def, inner_projZeroL2_left, hψ''_p0]]; push_cast; ring

private lemma norm_realPart_sub_le {u v : ModeL2} (hv : modeConj v = v) :
    ‖(1 / 2 : ℝ) • (u + modeConj u) - v‖ ≤ ‖u - v‖ := by
  rw [show (1 / 2 : ℝ) • (u + modeConj u) - v = (1 / 2 : ℝ) • ((u - v) + modeConj (u - v))
      by rw [map_sub, hv]; module, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans_eq
    (by rw [norm_modeConj]; ring)

/-- Weak Reynolds-stress divergence identity on `StripL2`:
for $\omega \in H^1$ with $\tilde{u} \in L^\infty$ and any real $\varphi \in H^2(\mathbb{R})$,
$\langle \mathbb{P}_0(\tilde{u} \cdot \nabla \omega), \varphi \rangle =
-\langle \mathbb{P}_0(\tilde{u}_1 \tilde{u}_2), \partial_y^2 \varphi \rangle$. -/
theorem inner_stripModeCLM_zero_stripAdvectNonzero_eq {ω : StripL2} (hω : MemStripH1 ω)
    (hinf : stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) ≠ ⊤)
    {φ : ModeL2} (hφ : MemModeH2 φ) (hφ_conj : modeConj φ = φ) :
    ⟪stripModeCLM 0 (stripAdvectNonzero ω), φ⟫_ℂ =
      -⟪stripModeCLM 0 (stripReynoldsStress ω), modeDerivY2 φ⟫_ℂ := by
  refine norm_sub_eq_zero_iff.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (norm_nonneg _))
  let C := ‖stripModeCLM 0 (stripAdvectNonzero ω)‖ + ‖stripModeCLM 0 (stripReynoldsStress ω)‖
  let δ := ε / (2 * (C + 1))
  obtain ⟨η, hη0, _, hη2⟩ := exists_schwartz_modeH2_close hφ (show 0 < δ by positivity)
  have hw2 := memModeH2_schwartz η
  have h1 : modeDerivY2 (schwartzRealPartL2 η) = (1 / 2 : ℝ) •
      (modeDerivY2 (η.toLp 2 volume) + modeConj (modeDerivY2 (η.toLp 2 volume))) := by
    rw [schwartzRealPartL2, modeDerivY2_smul_real _ (memModeH2_add hw2 (memModeH2_modeConj hw2)),
      modeDerivY2_add hw2 (memModeH2_modeConj hw2), modeDerivY2_modeConj hw2]
  have ha : ‖φ - schwartzRealPartL2 η‖ ≤ δ :=
    (norm_sub_rev _ _).trans_le ((norm_realPart_sub_le hφ_conj).trans hη0.le)
  have hb : ‖modeDerivY2 φ - modeDerivY2 (schwartzRealPartL2 η)‖ ≤ δ :=
    (norm_sub_rev _ _).trans_le <|
      h1 ▸ (norm_realPart_sub_le (by rw [← modeDerivY2_modeConj hφ, hφ_conj])).trans hη2.le
  rw [zero_add, show ⟪stripModeCLM 0 (stripAdvectNonzero ω), φ⟫_ℂ -
      (-⟪stripModeCLM 0 (stripReynoldsStress ω), modeDerivY2 φ⟫_ℂ) =
      ⟪stripModeCLM 0 (stripAdvectNonzero ω), φ - schwartzRealPartL2 η⟫_ℂ +
        ⟪stripModeCLM 0 (stripReynoldsStress ω), modeDerivY2 φ -
          modeDerivY2 (schwartzRealPartL2 η)⟫_ℂ by
      rw [inner_sub_right, inner_sub_right,
        inner_stripModeCLM_zero_stripAdvectNonzero_schwartz hω hinf η]; ring]
  have hle : C * δ + δ = ε / 2 := by
    dsimp only [δ]; field_simp [(by positivity : 0 < C + 1).ne']
  refine ((norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _))).trans ((add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))).trans ?_)
  linarith [show 0 ≤ δ by positivity]

/-! ### 4. Lipschitz Difference Estimates -/

private lemma eLpNorm_sub_top_le (a₁ a₂ : StripL2) :
    eLpNorm (a₁ - a₂) ⊤ volume ≤ eLpNorm a₁ ⊤ volume + eLpNorm a₂ ⊤ volume := by
  have ha : ((a₁ - a₂ : StripL2) : PeriodicStrip → ℝ) =ᵐ[volume]
      fun z ↦ a₁ z + (-(a₂ : PeriodicStrip → ℝ)) z := (Lp.coeFn_sub a₁ a₂).mono fun z hz ↦ by
    dsimp only; rw [hz, Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg]
  exact (eLpNorm_congr_ae ha).le.trans ((eLpNorm_add_le le_top).trans_eq (by rw [eLpNorm_neg]))

private lemma stripMulLinftyL2_sub_left {a b : StripL2} (ha : eLpNorm a ⊤ volume ≠ ⊤)
    (hb : eLpNorm b ⊤ volume ≠ ⊤) (f : StripL2) :
    stripMulLinftyL2 (a - b) f = stripMulLinftyL2 a f - stripMulLinftyL2 b f := by
  have hd := ((eLpNorm_sub_top_le a b).trans_lt (ENNReal.add_lt_top.mpr ⟨ha.lt_top, hb.lt_top⟩)).ne
  exact Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_stripMulLinftyL2 hd, Lp.coeFn_sub (stripMulLinftyL2 a f)
      (stripMulLinftyL2 b f), coeFn_stripMulLinftyL2 ha, coeFn_stripMulLinftyL2 hb,
      Lp.coeFn_sub a b] with z hhd hs h1 h2 hab
    rw [hhd, hs, Pi.sub_apply, h1, h2, hab, Pi.sub_apply, sub_mul]

private lemma norm_stripMulPair_le (u v f g : StripL2) (huv : stripPairLinfty u v ≠ ⊤) :
    ‖stripMulLinftyL2 u f + stripMulLinftyL2 v g‖ ≤
      (stripPairLinfty u v).toReal * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
  set M := (stripPairLinfty u v).toReal; have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let S : PeriodicStrip → ℝ := fun z ↦ Real.sqrt (u z ^ 2 + v z ^ 2)
  have hae_u : ∀ᵐ z ∂volume, u z ^ 2 + v z ^ 2 ≤ M ^ 2 := by
    have hp : stripPairLinfty u v = eLpNormEssSup S volume := by
      rw [stripPairLinfty_def, eLpNorm_exponent_top (Continuous.comp_aestronglyMeasurable
        (g := fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
        ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _)))]
    filter_upwards [ae_le_eLpNormEssSup (f := S) (μ := volume)] with z hz
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((ENNReal.ofReal_le_ofReal_iff hM).mp
      (by rwa [← Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.ofReal_toReal huv, hp])) 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hint_sq : ∀ w : StripL2, ∫ z : PeriodicStrip, w z ^ 2 = ‖w‖ ^ 2 := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun z ↦ sq (w z))
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (Real.sqrt_nonneg _))).mp ?_
  rw [← hint_sq, mul_pow, Real.sq_sqrt (by positivity), ← hint_sq f, ← hint_sq g,
    ← integral_add (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq, ← integral_const_mul]
  refine integral_mono_ae (Lp.memLp _).integrable_sq
    (((Lp.memLp _).integrable_sq.add (Lp.memLp _).integrable_sq).const_mul _) ?_
  filter_upwards [Lp.coeFn_add (stripMulLinftyL2 u f) (stripMulLinftyL2 v g),
    coeFn_stripMulLinftyL2 (ne_top_of_le_ne_top huv (eLpNorm_fst_le_stripPairLinfty u v)),
    coeFn_stripMulLinftyL2 (ne_top_of_le_ne_top huv (eLpNorm_snd_le_stripPairLinfty u v)),
    hae_u] with z hadd h1 h2 hu
  rw [hadd, Pi.add_apply, h1, h2]
  exact (show (u z * f z + v z * g z) ^ 2 ≤ (u z ^ 2 + v z ^ 2) * (f z ^ 2 + g z ^ 2) by
    nlinarith [sq_nonneg (u z * g z - v z * f z)]).trans (mul_le_mul_of_nonneg_right hu
      (by positivity))

/-- Lipschitz difference bound for `stripMulLinftyL2`:
$\|a_1 f_1 - a_2 f_2\|_{L^2} \le \|a_1 - a_2\|_{L^\infty} \|f_1\|_{L^2} +
\|a_2\|_{L^\infty} \|f_1 - f_2\|_{L^2}$. -/
theorem norm_stripMulLinftyL2_sub_le {a₁ a₂ : StripL2}
    (ha₁ : eLpNorm a₁ ⊤ volume ≠ ⊤) (ha₂ : eLpNorm a₂ ⊤ volume ≠ ⊤) (f₁ f₂ : StripL2) :
    ‖stripMulLinftyL2 a₁ f₁ - stripMulLinftyL2 a₂ f₂‖ ≤
      (eLpNorm (a₁ - a₂) ⊤ volume).toReal * ‖f₁‖ +
        (eLpNorm a₂ ⊤ volume).toReal * ‖f₁ - f₂‖ := by
  have hd := ((eLpNorm_sub_top_le a₁ a₂).trans_lt (ENNReal.add_lt_top.mpr ⟨ha₁.lt_top,
    ha₂.lt_top⟩)).ne
  rw [show stripMulLinftyL2 a₁ f₁ - stripMulLinftyL2 a₂ f₂ =
      stripMulLinftyL2 (a₁ - a₂) f₁ + stripMulLinftyL2 a₂ (f₁ - f₂) by
    rw [stripMulLinftyL2_sub_left ha₁ ha₂, stripMulLinftyL2_sub_right ha₂]; abel]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_stripMulLinftyL2_le hd) (norm_stripMulLinftyL2_le ha₂))

/-- Triangle inequality for `stripPairLinfty`:
$\|(u_1 - u_2, v_1 - v_2)\|_{L^\infty} \le \|(u_1, v_1)\|_{L^\infty} +
  \|(u_2, v_2)\|_{L^\infty}$. -/
theorem stripPairLinfty_sub_le (u₁ v₁ u₂ v₂ : StripL2) :
    stripPairLinfty (u₁ - u₂) (v₁ - v₂) ≤ stripPairLinfty u₁ v₁ + stripPairLinfty u₂ v₂ := by
  have hm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun z ↦
      Real.sqrt (u₁ z ^ 2 + v₁ z ^ 2) + Real.sqrt (u₂ z ^ 2 + v₂ z ^ 2))
    (Continuous.comp_aestronglyMeasurable
      (g := fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
      ((Lp.aestronglyMeasurable (u₁ - u₂)).prodMk (Lp.aestronglyMeasurable (v₁ - v₂)))) (by
    filter_upwards [Lp.coeFn_sub u₁ u₂, Lp.coeFn_sub v₁ v₂] with z hu hv
    rw [one_mul, hu, hv, Pi.sub_apply, Pi.sub_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    have hcs : (-u₂ z) * u₁ z + (-v₂ z) * v₁ z ≤
        Real.sqrt (u₁ z ^ 2 + v₁ z ^ 2) * Real.sqrt (u₂ z ^ 2 + v₂ z ^ 2) :=
      (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt
        (by nlinarith [sq_nonneg (u₁ z * v₂ z - v₁ z * u₂ z)])).trans_eq
        (Real.sqrt_mul (by positivity) _)))
    have h1 := Real.sq_sqrt (by positivity : 0 ≤ (u₁ z - u₂ z) ^ 2 + (v₁ z - v₂ z) ^ 2)
    have h2 := add_sq (Real.sqrt (u₁ z ^ 2 + v₁ z ^ 2)) (Real.sqrt (u₂ z ^ 2 + v₂ z ^ 2))
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
    exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2) ⊤
  rw [ENNReal.ofReal_one, one_mul] at hm; simp only [stripPairLinfty_def]
  exact hm.trans (eLpNorm_add_le le_top)

/-- Sharp Lipschitz difference bound for `stripAdvectNonzero`:
$\|\tilde{u}(\omega_1) \cdot \nabla \omega_1 - \tilde{u}(\omega_2) \cdot \nabla \omega_2\|_{L^2}
\le \|\tilde{u}(\omega_1 - \omega_2)\|_{L^\infty} \|\nabla \omega_1\|_{L^2} +
\|\tilde{u}(\omega_2)\|_{L^\infty} \|\nabla (\omega_1 - \omega_2)\|_{L^2}$. -/
theorem norm_stripAdvectNonzero_sub_le {ω₁ ω₂ : StripL2}
    (h₁ : MemStripH1 ω₁) (h₂ : MemStripH1 ω₂) :
    ‖stripAdvectNonzero ω₁ - stripAdvectNonzero ω₂‖ ≤
      (stripPairLinfty (stripVelNonzeroX (ω₁ - ω₂)) (stripVelNonzeroY (ω₁ - ω₂))).toReal *
          Real.sqrt (stripGradNormSq ω₁) +
        (stripPairLinfty (stripVelNonzeroX ω₂) (stripVelNonzeroY ω₂)).toReal *
          Real.sqrt (stripGradNormSq (ω₁ - ω₂)) := by
  have hi1 := stripPairLinfty_stripVelNonzero_ne_top_of_memStripH1 (memStripH1_projNonzeroL2 h₁)
  have hi2 := stripPairLinfty_stripVelNonzero_ne_top_of_memStripH1 (memStripH1_projNonzeroL2 h₂)
  have hid := stripPairLinfty_stripVelNonzero_ne_top_of_memStripH1
    (memStripH1_projNonzeroL2 (memStripH1_sub h₁ h₂))
  rw [show stripAdvectNonzero ω₁ - stripAdvectNonzero ω₂ =
      (stripMulLinftyL2 (stripVelNonzeroX (ω₁ - ω₂)) (stripPartialX ω₁) +
        stripMulLinftyL2 (stripVelNonzeroY (ω₁ - ω₂)) (stripPartialY ω₁)) +
      (stripMulLinftyL2 (stripVelNonzeroX ω₂) (stripPartialX (ω₁ - ω₂)) +
        stripMulLinftyL2 (stripVelNonzeroY ω₂) (stripPartialY (ω₁ - ω₂))) by
    rw [stripAdvectNonzero_def, stripAdvectNonzero_def, map_sub stripVelNonzeroX,
      map_sub stripVelNonzeroY, stripPartialX_sub (memStripH1x_of_memStripH1 h₁)
        (memStripH1x_of_memStripH1 h₂), stripPartialY_sub h₁ h₂,
      stripMulLinftyL2_sub_left (ne_top_of_le_ne_top hi1 (eLpNorm_fst_le_stripPairLinfty _ _))
        (ne_top_of_le_ne_top hi2 (eLpNorm_fst_le_stripPairLinfty _ _)),
      stripMulLinftyL2_sub_left (ne_top_of_le_ne_top hi1 (eLpNorm_snd_le_stripPairLinfty _ _))
        (ne_top_of_le_ne_top hi2 (eLpNorm_snd_le_stripPairLinfty _ _)),
      stripMulLinftyL2_sub_right (ne_top_of_le_ne_top hi2 (eLpNorm_fst_le_stripPairLinfty _ _)),
      stripMulLinftyL2_sub_right (ne_top_of_le_ne_top hi2 (eLpNorm_snd_le_stripPairLinfty _ _))]
    abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_stripMulPair_le _ _ _ _ hid).trans_eq (by rw [stripGradNormSq_def]))
    ((norm_stripMulPair_le _ _ _ _ hi2).trans_eq (by rw [stripGradNormSq_def])))

/-- Lipschitz difference bound for `stripTotalNonlinearForcing`. -/
theorem norm_stripTotalNonlinearForcing_sub_le {u_s₁ u_s₂ ω₁ ω₂ : StripL2}
    (hu₁ : eLpNorm u_s₁ ⊤ volume ≠ ⊤) (hu₂ : eLpNorm u_s₂ ⊤ volume ≠ ⊤)
    (h₁ : MemStripH1 ω₁) (h₂ : MemStripH1 ω₂) :
    ‖stripTotalNonlinearForcing u_s₁ ω₁ - stripTotalNonlinearForcing u_s₂ ω₂‖ ≤
      (eLpNorm (u_s₁ - u_s₂) ⊤ volume).toReal * ‖stripPartialX (projNonzeroL2 ω₁)‖ +
        (eLpNorm u_s₂ ⊤ volume).toReal * ‖stripPartialX (projNonzeroL2 (ω₁ - ω₂))‖ +
        (stripPairLinfty (stripVelNonzeroX (ω₁ - ω₂)) (stripVelNonzeroY (ω₁ - ω₂))).toReal *
          Real.sqrt (stripGradNormSq ω₁) +
        (stripPairLinfty (stripVelNonzeroX ω₂) (stripVelNonzeroY ω₂)).toReal *
          Real.sqrt (stripGradNormSq (ω₁ - ω₂)) := by
  rw [show stripTotalNonlinearForcing u_s₁ ω₁ - stripTotalNonlinearForcing u_s₂ ω₂ =
      -((stripMulLinftyL2 u_s₁ (stripPartialX (projNonzeroL2 ω₁)) -
          stripMulLinftyL2 u_s₂ (stripPartialX (projNonzeroL2 ω₂))) +
        (stripAdvectNonzero ω₁ - stripAdvectNonzero ω₂)) by
      simp only [stripTotalNonlinearForcing_def]; abel, norm_neg]
  have hle := (norm_add_le _ _).trans (add_le_add (norm_stripMulLinftyL2_sub_le hu₁ hu₂
    (stripPartialX (projNonzeroL2 ω₁)) (stripPartialX (projNonzeroL2 ω₂)))
    (norm_stripAdvectNonzero_sub_le h₁ h₂))
  rw [← stripPartialX_sub (memStripH1x_of_memStripH1 (memStripH1_projNonzeroL2 h₁))
    (memStripH1x_of_memStripH1 (memStripH1_projNonzeroL2 h₂)), ← map_sub] at hle; linarith

/-- Lipschitz difference bound for `stripNonlinearForcing`. -/
theorem norm_stripNonlinearForcing_sub_le {u_s₁ u_s₂ ω₁ ω₂ : StripL2}
    (hu₁ : eLpNorm u_s₁ ⊤ volume ≠ ⊤) (hu₂ : eLpNorm u_s₂ ⊤ volume ≠ ⊤)
    (h₁ : MemStripH1 ω₁) (h₂ : MemStripH1 ω₂) :
    ‖stripNonlinearForcing u_s₁ ω₁ - stripNonlinearForcing u_s₂ ω₂‖ ≤
      (eLpNorm (u_s₁ - u_s₂) ⊤ volume).toReal * ‖stripPartialX (projNonzeroL2 ω₁)‖ +
        (eLpNorm u_s₂ ⊤ volume).toReal * ‖stripPartialX (projNonzeroL2 (ω₁ - ω₂))‖ +
        (stripPairLinfty (stripVelNonzeroX (ω₁ - ω₂)) (stripVelNonzeroY (ω₁ - ω₂))).toReal *
          Real.sqrt (stripGradNormSq ω₁) +
        (stripPairLinfty (stripVelNonzeroX ω₂) (stripVelNonzeroY ω₂)).toReal *
          Real.sqrt (stripGradNormSq (ω₁ - ω₂)) := by
  rw [← projNonzeroL2_stripTotalNonlinearForcing u_s₁ ω₁,
    ← projNonzeroL2_stripTotalNonlinearForcing u_s₂ ω₂, ← map_sub]
  exact (norm_projNonzeroL2_apply_le _).trans (norm_stripTotalNonlinearForcing_sub_le hu₁ hu₂ h₁ h₂)

/-- Lipschitz difference bound for `stripReynoldsStress`:
$\|R(\omega_1) - R(\omega_2)\|_{L^2} \le
\|\tilde{u}(\omega_1 - \omega_2)\|_{L^\infty} \|\mathbb{P}_{\neq} \omega_1\|_{L^2} +
\|\tilde{u}(\omega_2)\|_{L^\infty} \|\mathbb{P}_{\neq} (\omega_1 - \omega_2)\|_{L^2}$. -/
theorem norm_stripReynoldsStress_sub_le {ω₁ ω₂ : StripL2}
    (hinf₁ : stripPairLinfty (stripVelNonzeroX ω₁) (stripVelNonzeroY ω₁) ≠ ⊤)
    (hinf₂ : stripPairLinfty (stripVelNonzeroX ω₂) (stripVelNonzeroY ω₂) ≠ ⊤) :
    ‖stripReynoldsStress ω₁ - stripReynoldsStress ω₂‖ ≤
      (stripPairLinfty (stripVelNonzeroX (ω₁ - ω₂)) (stripVelNonzeroY (ω₁ - ω₂))).toReal *
          ‖projNonzeroL2 ω₁‖ +
        (stripPairLinfty (stripVelNonzeroX ω₂) (stripVelNonzeroY ω₂)).toReal *
          ‖projNonzeroL2 (ω₁ - ω₂)‖ := by
  have hinfd : stripPairLinfty (stripVelNonzeroX (ω₁ - ω₂)) (stripVelNonzeroY (ω₁ - ω₂)) ≠ ⊤ :=
    by rw [map_sub, map_sub]; exact ((stripPairLinfty_sub_le _ _ _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hinf₁.lt_top, hinf₂.lt_top⟩)).ne
  rw [stripReynoldsStress_def, stripReynoldsStress_def, ← map_sub]
  refine (norm_projZeroL2_apply_le _).trans ((norm_stripMulLinftyL2_sub_le
    (ne_top_of_le_ne_top hinf₁ (eLpNorm_fst_le_stripPairLinfty _ _))
    (ne_top_of_le_ne_top hinf₂ (eLpNorm_fst_le_stripPairLinfty _ _)) _ _).trans ?_)
  rw [← map_sub stripVelNonzeroX ω₁ ω₂, ← map_sub stripVelNonzeroY ω₁ ω₂]
  exact add_le_add (mul_le_mul (ENNReal.toReal_mono hinfd (eLpNorm_fst_le_stripPairLinfty _ _))
      (norm_stripVelNonzeroY_le ω₁) (norm_nonneg _) ENNReal.toReal_nonneg)
    (mul_le_mul (ENNReal.toReal_mono hinf₂ (eLpNorm_fst_le_stripPairLinfty _ _))
      (norm_stripVelNonzeroY_le (ω₁ - ω₂)) (norm_nonneg _) ENNReal.toReal_nonneg)

end Papers.arxiv_2108_11602
