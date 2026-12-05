module

/- Source paper attribution (adapted work):
Adapted by AI-generated Lean 4 formalization from: Ryo Ikehata,
"$L^{2}$-blowup estimates of the plate equation", arXiv:2112.07142
(https://arxiv.org/abs/2112.07142). Copyright © 2021 Ryo Ikehata.
Source distributed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
This adapted formalization is provided without warranties of any kind
(Section 5, Disclaimer of Warranties, CC BY 4.0) and does not imply
endorsement by the original author. -/

public import PaperLib.Analysis.PDE.BiharmonicWave.Basic
public import PaperLib.Analysis.PDE.BiharmonicWave.Energy
public import PaperLib.Analysis.PDE.BiharmonicWave.Multiplier
public import PaperLib.Analysis.PDE.BiharmonicWave.Solution
import PaperLib.Analysis.Fourier.WeightedMoment.Oscillatory
import PaperLib.Analysis.Fourier.WeightedMoment.Witnesses
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sharp Lower Bounds and Gaussian Non-Vacuity Witnesses for the Plate Equation

Formalization of Section 5 (Theorem 1.5) and active Gaussian / odd-moment non-vacuity witnesses
for $u_{tt} + \Delta^2 u = 0$ on $\mathbb{R}^n$ (`theorem_one_five_part_one`,
`Papers.arxiv_2112_07142.theorem_one_five_part_two`, `Papers.arxiv_2112_07142.theorem_one_five`,
`Papers.arxiv_2112_07142.exists_gaussian_blowup_witness_dim`, and
`Papers.arxiv_2112_07142.exists_odd_moment_blowup_witness_dim_one_two`).

## Main declarations

* `Papers.arxiv_2112_07142.theorem_one_five_part_one`,
  `Papers.arxiv_2112_07142.theorem_one_five_part_two`,
  `Papers.arxiv_2112_07142.theorem_one_five`,
  `Papers.arxiv_2112_07142.exists_gaussian_blowup_witness_dim`,
  `Papers.arxiv_2112_07142.exists_odd_moment_blowup_witness_dim_one_two`.

## Source correspondence

* `main.tex`: Section 1, Theorem 1.5 and Section 5 proof,
  plus non-vacuity witnesses for Theorems 1.1, 1.2, and 1.5.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2112_07142

open MeasureTheory Metric Real Set Filter TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace SchwartzMap

/-! ### Helper Lemmas -/

section Helpers

private lemma half_norm_sq_sub_norm_sq_le_norm_sq_add (a b : ℂ) :
    (1 / 2 : ℝ) * ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg a) (by simpa using norm_sub_le (a + b) b : ‖a‖ ≤
    ‖a + b‖ + ‖b‖) 2, sq_nonneg (‖a + b‖ - ‖b‖)]

private lemma norm_sq_ofReal_sub_I_mul_ofReal (a b : ℝ) :
    ‖(a : ℂ) - Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]; ring

private lemma sq_sum_le_two_mul_sum_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma toSphere_real_univ_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ := by
  rw [measureReal_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  have hg : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpos : 0 < 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by positivity
  rwa [ENNReal.toReal_ofReal hpos.le]

private lemma mul_sinc_mul_norm_sq_sq_mul_norm_pow_four (t : ℝ) {E : Type*}
    [NormedAddCommGroup E] (ξ : E) :
    (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ‖ξ‖ ^ 4 = (Real.sin (t * ‖ξ‖ ^ 2)) ^ 2 := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · have hmul : (t * Real.sinc (t * ‖ξ‖ ^ 2)) * ‖ξ‖ ^ 2 = Real.sin (t * ‖ξ‖ ^ 2) := by
      rw [mul_comm, mul_sinc_mul_norm_sq_eq_sin_div_norm_sq hξ]
      field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)]
    rw [← hmul]; ring

private lemma angFourierL2_toComplexLp_ae_eq_angFourier {n : ℕ}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))}
    (hu₁ : Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)) :
    (angFourierL2 (toComplexLp u₁) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) := by
  have hf₂ : MemLp (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) 2 volume :=
    (Lp.memLp (toComplexLp u₁)).ae_eq (coeFn_toComplexLp u₁)
  rw [← Lp.ext (hf₂.coeFn_toLp.trans (coeFn_toComplexLp u₁).symm)]; exact
    angFourierL2_toLp_ae_eq hu₁.ofReal hf₂

private lemma integral_smul_id_apply {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemWeightedL1 2 f) (j : Fin n) :
    (∫ x : EuclideanSpace ℝ (Fin n), f x • x) j = ∫ x : EuclideanSpace ℝ (Fin n), x j * f x := by
  refine ((EuclideanSpace.proj j).integral_comp_comm
    (integrable_smul_id_of_memWeightedL1 one_le_two hf)).symm.trans
    (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  simp [EuclideanSpace.proj, smul_eq_mul, mul_comm]

private lemma angFourier_second_order_sq_lower_bound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemWeightedL1 2 f) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
        ((∫ x, f x) ^ 2 + ⟪ξ, ∫ x, f x • x⟫_ℝ ^ 2) - (1 / 4 : ℝ) * weightedL1Norm 2 f ^ 2 ≤
      (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ‖angFourier (fun x ↦ (f x : ℂ)) ξ‖ ^ 2 := by
  let Z : ℂ := ((∫ x, f x : ℝ) : ℂ) - Complex.I * (⟪ξ, ∫ x, f x • x⟫_ℝ : ℂ); let err : ℂ :=
    angFourier (fun x ↦ (f x : ℂ)) ξ - Z
  have hnorm_Z := norm_sq_ofReal_sub_I_mul_ofReal (∫ x, f x) ⟪ξ, ∫ x, f x • x⟫_ℝ
  have herr_sq : ‖err‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖ξ‖ ^ 4 * weightedL1Norm 2 f ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg err) (norm_angFourier_sub_firstMoment_two_le hf ξ) 2).trans_eq
      (by ring)
  have hbase : (1 / 2 : ℝ) * ((∫ x, f x) ^ 2 + ⟪ξ, ∫ x, f x • x⟫_ℝ ^ 2) -
      (1 / 4 : ℝ) * ‖ξ‖ ^ 4 * weightedL1Norm 2 f ^ 2 ≤ ‖angFourier (fun x ↦ (f x : ℂ)) ξ‖ ^ 2 := by
    rw [show angFourier (fun x ↦ (f x : ℂ)) ξ = Z + err by dsimp [err]; ring, ← hnorm_Z]
    linarith [half_norm_sq_sub_norm_sq_le_norm_sq_add Z err]
  have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg (t * Real.sinc (t * ‖ξ‖ ^ 2)))
  have herr_sin : (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
      ((1 / 4 : ℝ) * ‖ξ‖ ^ 4 * weightedL1Norm 2 f volume ^ 2) ≤
      (1 / 4 : ℝ) * weightedL1Norm 2 f volume ^ 2 := by
    rw [show (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
        ((1 / 4 : ℝ) * ‖ξ‖ ^ 4 * weightedL1Norm 2 f volume ^ 2) = ((t * Real.sinc
        (t * ‖ξ‖ ^ 2)) ^ 2 * ‖ξ‖ ^ 4) * ((1 / 4 : ℝ) * weightedL1Norm 2 f volume ^ 2) by ring,
      mul_sinc_mul_norm_sq_sq_mul_norm_pow_four]
    exact (mul_le_mul_of_nonneg_right (Real.sin_sq_le_one _)
      (mul_nonneg (by norm_num) (sq_nonneg _))).trans_eq (one_mul _)
  linarith

private lemma plateSolution_norm_sq_mul_two_pi_pow {n : ℕ}
    (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2) (t : ℝ) :
    (2 * π) ^ n * ‖Wkp.value 2 (u t)‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(angFourierL2 (toComplexLp (Wkp.value 2 (u t))) :
        EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := by
  rw [Lp.integral_norm_sq_eq_norm_sq, norm_sq_angFourierL2, finrank_euclideanSpace_fin,
    norm_toComplexLp]

private lemma integrable_norm_sq_angFourierL2 {n : ℕ}
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖(angFourierL2 (toComplexLp f) : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) volume :=
  (Lp.memLp (angFourierL2 (toComplexLp f))).integrable_norm_pow two_ne_zero

private lemma plateSolution_angFourier_lower_ae {n : ℕ}
    {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))}
    {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    (hu : IsPlateEnergySolution u u₀ u₁)
    (hu₁ : Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)) (t : ℝ) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume,
      (1 / 2 : ℝ) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
          ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2 -
        ‖(angFourierL2 (toComplexLp (Wkp.value 2 u₀)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 ≤
        ‖(angFourierL2 (toComplexLp (Wkp.value 2 (u t))) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := by
  filter_upwards [angFourierL2_plateSolution_ae_eq hu t,
    angFourierL2_toComplexLp_ae_eq_angFourier hu₁] with ξ hsol hfou
  rw [hsol, hfou]
  have hbase := half_norm_sq_sub_norm_sq_le_norm_sq_add
    (((t * Real.sinc (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ)
    (((Real.cos (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      (angFourierL2 (toComplexLp (Wkp.value 2 u₀)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ)
  rw [add_comm] at hbase
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hbase
  linarith [mul_le_of_le_one_left (sq_nonneg ‖(angFourierL2 (toComplexLp (Wkp.value 2 u₀)) :
    EuclideanSpace ℝ (Fin n) → ℂ) ξ‖) (Real.cos_sq_le_one (t * ‖ξ‖ ^ 2))]

private lemma t_mul_sinc_sq_ge_on_closedBall {E : Type*} [NormedAddCommGroup E]
    {t : ℝ} (ht : 0 < t) {ξ : E} (hξ : ξ ∈ closedBall (0 : E) (1 / (2 * Real.sqrt t))) :
    t ^ 2 / 4 ≤ (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 := by
  have harg_nn : 0 ≤ t * ‖ξ‖ ^ 2 := by positivity
  have harg_le : t * ‖ξ‖ ^ 2 ≤ 1 / 4 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg ξ) (mem_closedBall_zero_iff.mp hξ) 2
    calc _ ≤ t * (1 / (2 * Real.sqrt t)) ^ 2 := by gcongr
      _ = 1 / 4 := by rw [div_pow, one_pow, mul_pow, Real.sq_sqrt ht.le]; field_simp [ht.ne']; ring
  have hcos_le : Real.cos (π / 3) ≤ Real.cos (t * ‖ξ‖ ^ 2) := Real.cos_le_cos_of_nonneg_of_le_pi
    harg_nn (by linarith [Real.pi_pos]) (harg_le.trans (by linarith [Real.pi_gt_three]))
  rw [Real.cos_pi_div_three] at hcos_le
  have hsinc := hcos_le.trans (Real.cos_le_sinc (by rw [abs_of_nonneg harg_nn]; linarith
    [Real.pi_pos, Real.pi_gt_three]))
  linarith [pow_le_pow_left₀ (by positivity) (by nlinarith : t / 2 ≤ t * Real.sinc (t * ‖ξ‖ ^ 2))
    2, show (t / 2) ^ 2 = t ^ 2 / 4 by ring]

private lemma integrable_exp_neg_norm_sq {n : ℕ} :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖ξ‖ ^ 2)) volume := by
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin n))
    (b := 1) (by simp) 0 0).norm.congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only; rw [zero_mul, add_zero, show -(1 : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-‖ξ‖ ^ 2 : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_ofReal]

private lemma integrable_weight_finDim {n : ℕ} (t : ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2) volume := by
  refine (integrable_exp_neg_norm_sq.const_mul (t ^ 2)).mono'
    (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hsinc : (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 ≤ t ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg t)
      ((sq_abs _).symm.trans_le (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)))
  exact (mul_le_mul_of_nonneg_left hsinc (Real.exp_pos _).le).trans_eq (by ring)

end Helpers

/-! ### Section 5 / Theorem 1.5: 1D Sharp Lower Bound -/

section TheoremOneFivePartOne

private lemma theorem_one_five_part_one_step
    {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 1))) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))))}
    {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 1))) ⊤ 2 2}
    (hu : IsPlateEnergySolution u u₀ u₁) (hu₁ : MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ))
    {t : ℝ} (ht : 0 < t) :
    ((volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.real Set.univ / 32) *
        (∫ x : EuclideanSpace ℝ (Fin 1), u₁ x) ^ 2 * (t * Real.sqrt t) +
      ((volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.real Set.univ / 384) *
        (∫ x : EuclideanSpace ℝ (Fin 1), x 0 * u₁ x) ^ 2 * Real.sqrt t -
      (((volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.real Set.univ / 16) *
          weightedL1Norm 2 (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ) ^ 2 / Real.sqrt t +
        ‖angFourierL2 (toComplexLp (Wkp.value 2 u₀))‖ ^ 2) ≤
      (2 * π) * ‖Wkp.value 2 (u t)‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin 1); let ω₁ : ℝ := (volume : Measure E).toSphere.real Set.univ
  let P : ℝ := ∫ x : E, u₁ x; let p₀ : ℝ := ∫ x : E, x 0 * u₁ x
  let R : ℝ := 1 / (2 * Real.sqrt t); have hR : 0 < R := by positivity
  let B : Set E := closedBall 0 R; let wₜ : E → ℂ := angFourierL2 (toComplexLp (Wkp.value 2 (u t)))
  let w₀ : E → ℂ := angFourierL2 (toComplexLp (Wkp.value 2 u₀))
  let f₁ : E → ℝ := (u₁ : E → ℝ); let P₁ : E := ∫ x, f₁ x • x
  have hinner_sq : ∀ ξ : E, ⟪ξ, P₁⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 * p₀ ^ 2 := fun ξ ↦ by
    have hP1 : P₁ 0 = p₀ := integral_smul_id_apply hu₁ 0
    have hin : ⟪ξ, P₁⟫_ℝ = ξ 0 * p₀ := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp only [RCLike.inner_apply, conj_trivial, hP1,
        mul_comm]
    have hnorm_sq : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp
    rw [hin, hnorm_sq]; ring
  have hwₜ_int := integrable_norm_sq_angFourierL2 (Wkp.value 2 (u t)); have hw₀_int :=
    integrable_norm_sq_angFourierL2 (Wkp.value 2 u₀)
  have hbi2 : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ 2) B volume := by
    simpa only [Real.rpow_two] using
      integrableOn_closedBall_norm_rpow (n := 1) le_rfl (α := 2) (by norm_num) R
  have hv0 : ∫ _ in B, (1 : ℝ) = ω₁ / (2 * Real.sqrt t) := by
    have h := integral_closedBall_norm_rpow (n := 1) le_rfl hR (α := 0) (by norm_num)
    simp only [Real.rpow_zero, Nat.cast_one, add_zero, Real.rpow_one, div_one] at h; rw [h]
    dsimp [R, ω₁]; ring
  have hv2 : ∫ ξ in B, ‖ξ‖ ^ 2 = ω₁ / (24 * t * Real.sqrt t) := by
    have h := integral_closedBall_norm_rpow (n := 1) le_rfl hR (α := 2) (by norm_num)
    simp only [Real.rpow_two, Nat.cast_one] at h; rw [h]
    have hR3 : R ^ (1 + 2 : ℝ) = 1 / (8 * t * Real.sqrt t) := by
      rw [show (1 + 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; dsimp [R]
      calc _ = 1 / (8 * (Real.sqrt t) ^ 2 * Real.sqrt t) := by ring
        _ = 1 / (8 * t * Real.sqrt t) := by rw [Real.sq_sqrt ht.le]
    rw [hR3]; change ω₁ * (1 / (8 * t * Real.sqrt t)) / (1 + 2) = _; ring
  let c₁ : ℝ := (t ^ 2 / 16) * P ^ 2 - (1 / 8 : ℝ) * weightedL1Norm 2 f₁ ^ 2
  let c₂ : ℝ := (t ^ 2 / 16) * p₀ ^ 2; let L : E → ℝ := fun ξ ↦ c₁ + c₂ * ‖ξ‖ ^ 2
  have hc1_int : IntegrableOn (fun _ : E ↦ c₁) B volume := integrableOn_const
    measure_closedBall_lt_top.ne; have hc2_int := hbi2.const_mul c₂
  have hL_eval : ∫ ξ in B, L ξ = (ω₁ / 32) * P ^ 2 * (t * Real.sqrt t) +
      (ω₁ / 384) * p₀ ^ 2 * Real.sqrt t - (ω₁ / 16) * weightedL1Norm 2 f₁ ^ 2 / Real.sqrt t := by
    have hadd := integral_add hc1_int hc2_int; change ∫ ξ in B, (c₁ + c₂ * ‖ξ‖ ^ 2) =
      (∫ _ in B, c₁) + ∫ ξ in B, c₂ * ‖ξ‖ ^ 2 at hadd
    have hc1_eval : ∫ _ in B, c₁ = c₁ * (ω₁ / (2 * Real.sqrt t)) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, show volume.real B = ∫ _ in B, (1 : ℝ) by
        rw [setIntegral_const, smul_eq_mul, mul_one], hv0]
    change ∫ ξ in B, c₁ + c₂ * ‖ξ‖ ^ 2 = _; rw [hadd, hc1_eval, integral_const_mul, hv2]
    dsimp [c₁, c₂]; field_simp [(Real.sqrt_pos.mpr ht).ne', ht.ne']; rw [Real.sq_sqrt ht.le]; ring
  have hpt_ae : ∀ᵐ ξ ∂(volume.restrict B), L ξ - ‖w₀ ξ‖ ^ 2 ≤ ‖wₜ ξ‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae (plateSolution_angFourier_lower_ae hu hu₁.integrable t),
      ae_restrict_mem measurableSet_closedBall] with ξ hsol hξB
    have hfou := angFourier_second_order_sq_lower_bound hu₁ t ξ; rw [hinner_sq ξ] at hfou
    have hsinc := t_mul_sinc_sq_ge_on_closedBall ht hξB
    have hP_le : (t ^ 2 / 16) * P ^ 2 + (t ^ 2 / 16) * p₀ ^ 2 * ‖ξ‖ ^ 2 ≤
        (1 / 4 : ℝ) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * (P ^ 2 + ‖ξ‖ ^ 2 * p₀ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hsinc (by positivity : 0 ≤ P ^ 2 + ‖ξ‖ ^ 2 * p₀ ^ 2)]
    dsimp [L, c₁, c₂, P, P₁, f₁, wₜ, w₀] at hsol hP_le ⊢; linarith
  have hRHS_ge : ∫ ξ in B, (L ξ - ‖w₀ ξ‖ ^ 2) ≤ ∫ ξ, ‖wₜ ξ‖ ^ 2 :=
    (integral_mono_ae ((hc1_int.add hc2_int).sub hw₀_int.integrableOn)
      hwₜ_int.integrableOn hpt_ae).trans (setIntegral_le_integral hwₜ_int
        (ae_of_all _ fun _ ↦ sq_nonneg _))
  have hLHS_ge : (∫ ξ in B, L ξ) - ‖angFourierL2 (toComplexLp (Wkp.value 2 u₀))‖ ^ 2 ≤
      ∫ ξ in B, (L ξ - ‖w₀ ξ‖ ^ 2) := by
    have hsub := integral_sub (hc1_int.add hc2_int) hw₀_int.integrableOn
    change ∫ ξ in B, (L ξ - ‖w₀ ξ‖ ^ 2) = (∫ ξ in B, L ξ) - ∫ ξ in B, ‖w₀ ξ‖ ^ 2 at hsub
    have h0 : ∫ ξ in B, ‖w₀ ξ‖ ^ 2 ≤ ‖angFourierL2 (toComplexLp (Wkp.value 2 u₀))‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (angFourierL2 (toComplexLp (Wkp.value 2 u₀)))]
      exact setIntegral_le_integral hw₀_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    linarith
  have hpl := plateSolution_norm_sq_mul_two_pi_pow u t; simp only [pow_one] at hpl
  rw [hpl]; change _ ≤ ∫ ξ : E, ‖wₜ ξ‖ ^ 2; linarith [hLHS_ge.trans hRHS_ge, hL_eval]

/-- **1D sharp $L^2$-blowup lower bound**: there exists an absolute constant $C > 0$ such that
for every energy solution on $\mathbb{R}$ with $u_1 \in L^{1,2}(\mathbb{R})$ and
$|\int u_1| + |\int x_0 u_1| > 0$, there exists $t_0 > 0$ with
$C \bigl(|\int x_0 u_1|\, t^{1/4} + |\int u_1|\, t^{3/4}\bigr) \le \|u(t)\|_{L^2}$
for all $t \ge t_0$. -/
theorem theorem_one_five_part_one :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 1))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))))
        (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 1))) ⊤ 2 2),
        IsPlateEnergySolution u u₀ u₁ → MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ) →
        0 < |∫ x : EuclideanSpace ℝ (Fin 1), u₁ x| +
            |∫ x : EuclideanSpace ℝ (Fin 1), x 0 * u₁ x| →
        ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
          C * (|∫ x : EuclideanSpace ℝ (Fin 1), x 0 * u₁ x| * t ^ (1 / 4 : ℝ) +
              |∫ x : EuclideanSpace ℝ (Fin 1), u₁ x| * t ^ (3 / 4 : ℝ)) ≤
            ‖Wkp.value 2 (u t)‖ := by
  let ω₁ : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.real Set.univ
  have hω₁ : 0 < ω₁ := toSphere_real_univ_pos le_rfl
  let C : ℝ := Real.sqrt (ω₁ / (3072 * π))
  refine ⟨C, Real.sqrt_pos.mpr (by positivity), fun u₀ u₁ u hu hu₁ hmom ↦ ?_⟩
  let P : ℝ := ∫ x : EuclideanSpace ℝ (Fin 1), u₁ x; let p₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 1),
    x 0 * u₁ x
  let M : ℝ := weightedL1Norm 2 (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ)
  let Err : ℝ := (ω₁ / 16) * M ^ 2 + ‖angFourierL2 (toComplexLp (Wkp.value 2 u₀))‖ ^ 2
  have hErr_nn : 0 ≤ Err := by positivity
  have hfinish : ∀ {t : ℝ}, 0 < t →
      (ω₁ / 768) * (P ^ 2 * (t * Real.sqrt t) + p₀ ^ 2 * Real.sqrt t) ≤
        (2 * π) * ‖Wkp.value 2 (u t)‖ ^ 2 →
      C * (|p₀| * t ^ (1 / 4 : ℝ) + |P| * t ^ (3 / 4 : ℝ)) ≤ ‖Wkp.value 2 (u t)‖ := by
    intro t ht h2pi
    have hdiv := (div_le_iff₀' (by positivity : (0 : ℝ) < 2 * π)).mpr h2pi
    have ht14 : (t ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt t := by rw [← Real.rpow_natCast
      (t ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul ht.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    have ht34 : (t ^ (3 / 4 : ℝ)) ^ 2 = t * Real.sqrt t := by rw [← Real.rpow_natCast
      (t ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul ht.le, show (3 / 4 : ℝ) * (2 : ℕ) = 1 + 1 / 2 by
      norm_num, Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hcs := sq_sum_le_two_mul_sum_sq (|p₀| * t ^ (1 / 4 : ℝ)) (|P| * t ^ (3 / 4 : ℝ))
    rw [mul_pow, mul_pow, sq_abs, sq_abs, ht14, ht34] at hcs
    have hsq_le : (C * (|p₀| * t ^ (1 / 4 : ℝ) + |P| * t ^ (3 / 4 : ℝ))) ^ 2 ≤
        ‖Wkp.value 2 (u t)‖ ^ 2 := by
      calc _ = C ^ 2 * (|p₀| * t ^ (1 / 4 : ℝ) + |P| * t ^ (3 / 4 : ℝ)) ^ 2 := by ring
        _ ≤ (ω₁ / (3072 * π)) * (2 * (p₀ ^ 2 * Real.sqrt t + P ^ 2 * (t * Real.sqrt t))) := by
            rw [Real.sq_sqrt (by positivity)]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((ω₁ / 768) * (P ^ 2 * (t * Real.sqrt t) + p₀ ^ 2 * Real.sqrt t)) / (2 * π) := by ring
        _ ≤ ‖Wkp.value 2 (u t)‖ ^ 2 := hdiv
    exact le_of_sq_le_sq hsq_le (norm_nonneg _)
  have herr_le : ∀ {t : ℝ}, 1 ≤ t → (ω₁ / 16) * M ^ 2 / Real.sqrt t +
      ‖angFourierL2 (toComplexLp (Wkp.value 2 u₀))‖ ^ 2 ≤ Err := fun {t} ht1 ↦ by
    have := div_le_self (by positivity : 0 ≤ (ω₁ / 16) * M ^ 2)
      (by simpa using Real.sqrt_le_sqrt ht1 : 1 ≤ Real.sqrt t); dsimp [Err]; linarith
  by_cases hp₀ : p₀ = 0
  · have hP_ne : P ≠ 0 := fun hP0 ↦ by
      change 0 < |P| + |p₀| at hmom; rw [hP0, hp₀, abs_zero, add_zero] at hmom; linarith
    let A : ℝ := (ω₁ / 64) * P ^ 2
    have hA : 0 < A := mul_pos (by positivity) (sq_pos_iff.mpr hP_ne)
    refine ⟨max 1 (Err / A), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht; have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hstep := theorem_one_five_part_one_step hu hu₁ ht_pos
    have hErr_dom : Err ≤ A * (t * Real.sqrt t) :=
      ((div_le_iff₀' hA).mp ((le_max_right _ _).trans ht)).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right ht_pos.le (by simpa using Real.sqrt_le_sqrt ht1)) hA.le)
    have hErr_t := herr_le ht1; have hp0_nn : 0 ≤ ω₁ / 384 * p₀ ^ 2 * Real.sqrt t := by positivity
    have h1 : (ω₁ / 768) * (P ^ 2 * (t * Real.sqrt t) + p₀ ^ 2 * Real.sqrt t) ≤
        (ω₁ / 64) * P ^ 2 * (t * Real.sqrt t) := by
      have hnn : 0 ≤ P ^ 2 * (t * Real.sqrt t) := by positivity
      rw [hp₀, zero_pow two_ne_zero, zero_mul, add_zero]; nlinarith
    dsimp [A] at hErr_dom; dsimp [ω₁, P, p₀, M] at hstep hErr_t hErr_dom h1 hp0_nn ⊢; exact
      hfinish ht_pos (by linarith)
  · let B : ℝ := (ω₁ / 768) * p₀ ^ 2
    have hB : 0 < B := mul_pos (by positivity) (sq_pos_iff.mpr hp₀)
    refine ⟨max 1 ((Err / B) ^ 2), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht; have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hstep := theorem_one_five_part_one_step hu hu₁ ht_pos
    have hErr_dom : Err ≤ B * Real.sqrt t := by
      have hsqrt := Real.sqrt_le_sqrt ((le_max_right _ _).trans ht)
      rw [Real.sqrt_sq (div_nonneg hErr_nn hB.le)] at hsqrt; exact (div_le_iff₀' hB).mp hsqrt
    have hErr_t := herr_le ht1
    have h1 : (ω₁ / 768) * P ^ 2 * (t * Real.sqrt t) ≤ (ω₁ / 32) * P ^ 2 * (t * Real.sqrt t) := by
      have hnn : 0 ≤ P ^ 2 * (t * Real.sqrt t) := by positivity
      nlinarith
    dsimp [B] at hErr_dom; dsimp [ω₁, P, p₀, M] at hstep hErr_t hErr_dom ⊢; exact
      hfinish ht_pos (by linarith)

end TheoremOneFivePartOne

/-! ### Section 5 / Theorem 1.5: 2D Sharp Lower Bound -/

section TheoremOneFivePartTwo

private lemma integrable_weight_inner_sq_finTwo (t : ℝ) (P₁ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ⟪ξ, P₁⟫_ℝ ^ 2) volume := by
  refine (integrable_exp_neg_norm_sq.const_mul (max (t ^ 2) 1 * ‖P₁‖ ^ 2)).mono'
    (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ⟪ξ, P₁⟫_ℝ ^ 2).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hcs : ⟪ξ, P₁⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖P₁‖ ^ 2 :=
    (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ξ P₁)
      2).trans_eq (mul_pow _ _ _))
  have hmid : (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ‖ξ‖ ^ 2 ≤ max (t ^ 2) 1 := by
    rcases le_total ‖ξ‖ 1 with hξ | hξ
    · have hsinc : (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 ≤ t ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg t)
          ((sq_abs _).symm.trans_le (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)))
      exact ((mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg ξ] : ‖ξ‖ ^ 2 ≤ 1)
        (sq_nonneg _)).trans_eq (mul_one _)).trans (hsinc.trans (le_max_left _ _))
    · have hpow : ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 4 := by
        have h1 : 1 ≤ ‖ξ‖ ^ 2 := one_le_pow₀ hξ; nlinarith [sq_nonneg ‖ξ‖]
      calc _ ≤ (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ‖ξ‖ ^ 4 := by gcongr
        _ = (Real.sin (t * ‖ξ‖ ^ 2)) ^ 2 := mul_sinc_mul_norm_sq_sq_mul_norm_pow_four t ξ
        _ ≤ max (t ^ 2) 1 := (Real.sin_sq_le_one _).trans (le_max_right _ _)
  have h1 : Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ⟪ξ, P₁⟫_ℝ ^ 2 ≤
      Real.exp (-‖ξ‖ ^ 2) * ((t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ‖ξ‖ ^ 2) * ‖P₁‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
  exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (Real.exp_pos _).le)
    (sq_nonneg _)).trans_eq (by ring))

private lemma integral_weight_finTwo_ge {t : ℝ} (ht : Real.exp 1 ≤ t) :
    ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ *
        (Real.exp (-1) / (4 * π))) * t ≤
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin 2); have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ (integrable_weight_finDim t),
    finrank_euclideanSpace_fin]
  have hinner : ∀ r ∈ Ioi (0 : ℝ), r ^ (2 - 1) • ∫ ω : sphere (0 : E) 1,
      Real.exp (-‖r • (ω : E)‖ ^ 2) * (t * Real.sinc (t * ‖r • (ω : E)‖ ^ 2)) ^ 2
      ∂(volume : Measure E).toSphere = (volume : Measure E).toSphere.real Set.univ *
        (Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ 3) := by
    intro r (hr : 0 < r)
    have hnorm : ∀ ω : sphere (0 : E) 1, ‖r • (ω : E)‖ = r := fun ω ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
    have hsinc : t * Real.sinc (t * r ^ 2) = Real.sin (t * r ^ 2) / r ^ 2 := by
      rw [Real.sinc_of_ne_zero (mul_ne_zero ht_pos.ne' (pow_ne_zero 2 hr.ne'))]
      field_simp [ht_pos.ne', hr.ne']
    simp_rw [hnorm, hsinc, integral_const, smul_eq_mul]
    rw [Nat.sub_one, Nat.pred_succ, pow_one]; field_simp [hr.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_exp_neg_sq_mul_sin_sq_div_cube_ge_mul ht)
    measureReal_nonneg).trans_eq' (by ring)

private lemma integral_toSphere_inner_sq_finTwo_ge (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    π / 6 ≤
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ⟪(ω : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  let E := EuclideanSpace ℝ (Fin 2)
  let μs : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  let _ : IsFiniteMeasure μs := ⟨by
    change (volume : Measure E).toSphere Set.univ < ⊤
    rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  let S : Set (sphere (0 : E) 1) := {ω | (1 / 2 : ℝ) ≤ |⟪(ω : E), u⟫_ℝ|}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    ((continuous_subtype_val.inner continuous_const).abs.measurable)
  have hint : Integrable (fun ω : sphere (0 : E) 1 ↦ ⟪(ω : E), u⟫_ℝ ^ 2) μs := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun ω : sphere (0 : E) 1 ↦
      ⟪(ω : E), u⟫_ℝ ^ 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs : |⟪(ω : E), u⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm _ _).trans_eq
      (by rw [norm_eq_of_mem_sphere ω, hu, mul_one])
    nlinarith [sq_abs ⟪(ω : E), u⟫_ℝ, abs_nonneg ⟪(ω : E), u⟫_ℝ]
  have hS_ge : π / 6 ≤ ∫ _ in S, (1 / 4 : ℝ) ∂μs := by
    rw [setIntegral_const, smul_eq_mul]; have hcone := toSphere_abs_inner_ge_half_finTwo_ge u hu
    change 2 * π / 3 ≤ μs.real S at hcone; linarith
  have hmono : ∫ _ in S, (1 / 4 : ℝ) ∂μs ≤ ∫ ω in S, ⟪(ω : E), u⟫_ℝ ^ 2 ∂μs := by
    refine setIntegral_mono_on (integrableOn_const (measure_lt_top _ S).ne) hint.integrableOn
      hS_meas fun ω hω ↦ ?_
    change (1 / 2 : ℝ) ≤ |⟪(ω : E), u⟫_ℝ| at hω
    linarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / 2) hω 2, sq_abs ⟪(ω : E), u⟫_ℝ]
  exact hS_ge.trans (hmono.trans (setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _)))

private lemma integral_weight_inner_sq_finTwo_ge {t : ℝ} (ht : Real.exp 1 ≤ t)
    (P₁ : EuclideanSpace ℝ (Fin 2)) :
    (π * Real.exp (-1) / 48) * ‖P₁‖ ^ 2 * Real.log t ≤
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ⟪ξ, P₁⟫_ℝ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin 2)
  by_cases hP₁ : P₁ = 0
  · subst hP₁; simp
  · have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht; let u : E := ‖P₁‖⁻¹ • P₁
    have hu : ‖u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hP₁)]
    have hP₁_eq : P₁ = ‖P₁‖ • u := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hP₁), one_smul]
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _
        (integrable_weight_inner_sq_finTwo t P₁), finrank_euclideanSpace_fin]
    let I_sph : ℝ := ∫ ω : sphere (0 : E) 1, ⟪(ω : E), u⟫_ℝ ^ 2 ∂(volume : Measure E).toSphere
    have hinner : ∀ r ∈ Ioi (0 : ℝ), r ^ (2 - 1) • ∫ ω : sphere (0 : E) 1,
        Real.exp (-‖r • (ω : E)‖ ^ 2) * (t * Real.sinc (t * ‖r • (ω : E)‖ ^ 2)) ^ 2 *
          ⟪r • (ω : E), P₁⟫_ℝ ^ 2 ∂(volume : Measure E).toSphere =
        (‖P₁‖ ^ 2 * I_sph) * (Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r) := by
      intro r (hr : 0 < r)
      have hsinc : t * Real.sinc (t * r ^ 2) = Real.sin (t * r ^ 2) / r ^ 2 := by
        rw [Real.sinc_of_ne_zero (mul_ne_zero ht_pos.ne' (pow_ne_zero 2 hr.ne'))]
        field_simp [ht_pos.ne', hr.ne']
      have hcongr : ∀ ω : sphere (0 : E) 1,
          Real.exp (-‖r • (ω : E)‖ ^ 2) * (t * Real.sinc (t * ‖r • (ω : E)‖ ^ 2)) ^ 2 *
              ⟪r • (ω : E), P₁⟫_ℝ ^ 2 =
            (Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2) / r ^ 2) ^ 2 * (r ^ 2 * ‖P₁‖ ^ 2)) *
              ⟪(ω : E), u⟫_ℝ ^ 2 := fun ω ↦ by
        have hnorm : ‖r • (ω : E)‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
        have hin : ⟪r • (ω : E), P₁⟫_ℝ = r * ‖P₁‖ * ⟪(ω : E), u⟫_ℝ := by
          conv_lhs => rw [hP₁_eq]; rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
          ring
        rw [hnorm, hsinc, hin]; ring
      simp_rw [hcongr, integral_const_mul, smul_eq_mul]
      rw [Nat.sub_one, Nat.pred_succ, pow_one]; dsimp only [I_sph]; field_simp [hr.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
    have hrad := integral_exp_neg_sq_mul_sin_sq_div_ge_log ht
    have hsph := integral_toSphere_inner_sq_finTwo_ge u hu
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith [Real.one_le_exp zero_le_one, ht])
    have hI_sph_nn : 0 ≤ I_sph := by linarith [Real.pi_pos]
    calc _ = ‖P₁‖ ^ 2 * (π / 6) * ((Real.exp (-1) / 8) * Real.log t) := by ring
      _ ≤ ‖P₁‖ ^ 2 * I_sph * ((Real.exp (-1) / 8) * Real.log t) := by gcongr
      _ ≤ _ := by gcongr

private lemma theorem_one_five_part_two_step
    {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))))}
    {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 2}
    (hu : IsPlateEnergySolution u u₀ u₁) (hu₁ : MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ))
    {t : ℝ} (ht : Real.exp 1 ≤ t) :
    ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ *
        Real.exp (-1) / (16 * π)) * (∫ x : EuclideanSpace ℝ (Fin 2), u₁ x) ^ 2 * t +
      (π * Real.exp (-1) / 192) *
        ((∫ x : EuclideanSpace ℝ (Fin 2), x 0 * u₁ x) ^ 2 +
          (∫ x : EuclideanSpace ℝ (Fin 2), x 1 * u₁ x) ^ 2) * Real.log t -
      ((π / 8) * weightedL1Norm 2 (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ) ^ 2 +
        ‖angFourierL2 (toComplexLp (Wkp.value 2 u₀))‖ ^ 2) ≤
      (2 * π) ^ 2 * ‖Wkp.value 2 (u t)‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin 2); let ω₂ : ℝ := (volume : Measure E).toSphere.real Set.univ
  let P : ℝ := ∫ x : E, u₁ x; let p₀ : ℝ := ∫ x : E, x 0 * u₁ x; let p₁ : ℝ := ∫ x : E, x 1 * u₁ x
  let wₜ : E → ℂ := angFourierL2 (toComplexLp (Wkp.value 2 (u t)))
  let w₀ : E → ℂ := angFourierL2 (toComplexLp (Wkp.value 2 u₀))
  let f₁ : E → ℝ := (u₁ : E → ℝ); let P₁ : E := ∫ x, f₁ x • x
  have hP1_norm : ‖P₁‖ ^ 2 = p₀ ^ 2 + p₁ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    dsimp [P₁, p₀, p₁]; rw [integral_smul_id_apply hu₁ 0, integral_smul_id_apply hu₁ 1]
  have hwₜ_int := integrable_norm_sq_angFourierL2 (Wkp.value 2 (u t)); have hw₀_int :=
    integrable_norm_sq_angFourierL2 (Wkp.value 2 u₀)
  have hwt_int := integrable_weight_finDim (n := 2) t; have hwt_in_int :=
    integrable_weight_inner_sq_finTwo t P₁
  have hexp_int : Integrable (fun ξ : E ↦ Real.exp (-‖ξ‖ ^ 2)) volume := integrable_exp_neg_norm_sq
  have hexp_eval : ∫ ξ : E, Real.exp (-‖ξ‖ ^ 2) = π := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1) one_pos
    dsimp only [E] at h; rw [finrank_euclideanSpace_fin] at h; simpa [neg_one_mul, div_one] using h
  let LHS_pt : E → ℝ := fun ξ ↦
    (1 / 4 : ℝ) * P ^ 2 * (Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2) +
      (1 / 4 : ℝ) * (Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ⟪ξ, P₁⟫_ℝ ^ 2) -
      (1 / 8 : ℝ) * weightedL1Norm 2 f₁ ^ 2 * Real.exp (-‖ξ‖ ^ 2)
  have hLHS_int : Integrable LHS_pt volume := ((hwt_int.const_mul _).add
    (hwt_in_int.const_mul _)).sub (hexp_int.const_mul _)
  have hpt_ae : ∀ᵐ ξ : E ∂volume, LHS_pt ξ ≤ ‖wₜ ξ‖ ^ 2 + ‖w₀ ξ‖ ^ 2 := by
    filter_upwards [plateSolution_angFourier_lower_ae hu hu₁.integrable t] with ξ hsol
    have hfou := mul_le_mul_of_nonneg_left (angFourier_second_order_sq_lower_bound hu₁ t ξ)
      (Real.exp_pos (-‖ξ‖ ^ 2)).le
    have hexp_le : Real.exp (-‖ξ‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖ξ‖])
    have hmul := (mul_le_mul_of_nonneg_right hexp_le (by positivity :
      0 ≤ (1 / 2 : ℝ) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
        ‖angFourier (fun x ↦ (f₁ x : ℂ)) ξ‖ ^ 2)).trans_eq (one_mul _)
    have h1 : (1 / 2 : ℝ) * (Real.exp (-‖ξ‖ ^ 2) * ((t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
        ‖angFourier (fun x ↦ (f₁ x : ℂ)) ξ‖ ^ 2)) ≤ ‖wₜ ξ‖ ^ 2 + ‖w₀ ξ‖ ^ 2 :=
      (show _ = Real.exp (-‖ξ‖ ^ 2) * ((1 / 2 : ℝ) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
          ‖angFourier (fun x ↦ (f₁ x : ℂ)) ξ‖ ^ 2) by ring).le.trans
        (hmul.trans (sub_le_iff_le_add.mp hsol))
    have h2 : LHS_pt ξ ≤ (1 / 2 : ℝ) * (Real.exp (-‖ξ‖ ^ 2) *
        ((t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ‖angFourier (fun x ↦ (f₁ x : ℂ)) ξ‖ ^ 2)) :=
      (show LHS_pt ξ = (1 / 2 : ℝ) * (Real.exp (-‖ξ‖ ^ 2) * ((1 / 2 : ℝ) *
          (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ((∫ x, f₁ x) ^ 2 + ⟪ξ, ∫ x, f₁ x • x⟫_ℝ ^ 2) -
          1 / 4 * weightedL1Norm 2 f₁ ^ 2)) by dsimp [LHS_pt, P, P₁, f₁]; ring).le.trans
        (mul_le_mul_of_nonneg_left hfou (by norm_num))
    exact h2.trans h1
  have hint_mono := integral_mono_ae hLHS_int (hwₜ_int.add hw₀_int) hpt_ae
  change ∫ ξ : E, LHS_pt ξ ≤ ∫ ξ : E, ‖wₜ ξ‖ ^ 2 + ‖w₀ ξ‖ ^ 2 at hint_mono
  rw [integral_add hwₜ_int hw₀_int,
    Lp.integral_norm_sq_eq_norm_sq (angFourierL2 (toComplexLp (Wkp.value 2 u₀)))] at hint_mono
  have hLHS_eval : ∫ ξ : E, LHS_pt ξ = (1 / 4 : ℝ) * P ^ 2 *
      (∫ ξ : E, Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2) + (1 / 4 : ℝ) *
        (∫ ξ : E, Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ⟪ξ, P₁⟫_ℝ ^ 2) -
      (π / 8) * weightedL1Norm 2 f₁ ^ 2 := by
    have h_sub := integral_sub ((hwt_int.const_mul ((1 / 4 : ℝ) * P ^ 2)).add
      (hwt_in_int.const_mul (1 / 4 : ℝ))) (hexp_int.const_mul ((1 / 8 : ℝ) *
        weightedL1Norm 2 f₁ ^ 2))
    have h_add := integral_add (hwt_int.const_mul ((1 / 4 : ℝ) * P ^ 2)) (hwt_in_int.const_mul
      (1 / 4 : ℝ))
    dsimp only [Pi.sub_apply, Pi.add_apply] at h_sub h_add; change ∫ ξ : E, _ + _ - _ = _
    rw [h_sub, h_add, integral_const_mul, integral_const_mul, integral_const_mul, hexp_eval]; ring
  rw [hLHS_eval] at hint_mono; have h1_ge := integral_weight_finTwo_ge ht
  have h2 := integral_weight_inner_sq_finTwo_ge ht P₁; rw [hP1_norm] at h2
  rw [plateSolution_norm_sq_mul_two_pi_pow u t]
  have hP_mul : (ω₂ * Real.exp (-1) / (16 * π)) * P ^ 2 * t ≤ (1 / 4 : ℝ) * P ^ 2 *
      (∫ ξ : E, Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2) :=
    (mul_le_mul_of_nonneg_left h1_ge (by positivity)).trans_eq' (by dsimp [ω₂]; ring)
  change _ ≤ ∫ ξ : E, ‖wₜ ξ‖ ^ 2; linarith

/-- **2D sharp $L^2$-blowup lower bound**: there exists an absolute constant $C > 0$ such that
for every energy solution on $\mathbb{R}^2$ with $u_1 \in L^{1,2}(\mathbb{R}^2)$ and
$|\int u_1| + |\int x_0 u_1| + |\int x_1 u_1| > 0$, there exists $t_0 \ge e$ with
$C \bigl(|\int x_0 u_1| + |\int x_1 u_1|\bigr)\sqrt{\log t} + C|\int u_1|\sqrt{t} \le
\|u(t)\|_{L^2}$ for all $t \ge t_0$. -/
theorem theorem_one_five_part_two :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))))
        (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 2),
        IsPlateEnergySolution u u₀ u₁ → MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ) →
        0 < |∫ x : EuclideanSpace ℝ (Fin 2), u₁ x| +
            |∫ x : EuclideanSpace ℝ (Fin 2), x 0 * u₁ x| +
            |∫ x : EuclideanSpace ℝ (Fin 2), x 1 * u₁ x| →
        ∃ t₀ : ℝ, Real.exp 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
          C * (|∫ x : EuclideanSpace ℝ (Fin 2), x 0 * u₁ x| +
                |∫ x : EuclideanSpace ℝ (Fin 2), x 1 * u₁ x|) * Real.sqrt (Real.log t) +
              C * |∫ x : EuclideanSpace ℝ (Fin 2), u₁ x| * Real.sqrt t ≤
            ‖Wkp.value 2 (u t)‖ := by
  let ω₂ : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ
  have hω₂ : 0 < ω₂ := toSphere_real_univ_pos (by norm_num)
  let cP : ℝ := ω₂ * Real.exp (-1) / (16 * π); let cP1 : ℝ := π * Real.exp (-1) / 192
  let c₀ : ℝ := min (cP / 2) (cP1 / 4); have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  let C : ℝ := Real.sqrt (c₀ / (2 * (2 * π) ^ 2))
  refine ⟨C, Real.sqrt_pos.mpr (by positivity), fun u₀ u₁ u hu hu₁ hmom ↦ ?_⟩
  let P : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), u₁ x; let p₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2),
    x 0 * u₁ x
  let p₁ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), x 1 * u₁ x
  let Err : ℝ := (π / 8) * weightedL1Norm 2 (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ) ^ 2 +
    ‖angFourierL2 (toComplexLp (Wkp.value 2 u₀))‖ ^ 2
  have hfinish : ∀ {t : ℝ}, Real.exp 1 ≤ t →
      (cP / 2) * P ^ 2 * t + (cP1 / 2) * (p₀ ^ 2 + p₁ ^ 2) * Real.log t ≤
        (2 * π) ^ 2 * ‖Wkp.value 2 (u t)‖ ^ 2 →
      C * (|p₀| + |p₁|) * Real.sqrt (Real.log t) + C * |P| * Real.sqrt t ≤ ‖Wkp.value 2 (u t)‖ := by
    intro t ht hquad
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith [Real.one_le_exp zero_le_one, ht])
    have ht_nn : 0 ≤ t := (Real.exp_pos 1).le.trans ht
    have hsum_sq : (|p₀| + |p₁|) ^ 2 ≤ 2 * (p₀ ^ 2 + p₁ ^ 2) := by
      simpa only [sq_abs] using sq_sum_le_two_mul_sum_sq |p₀| |p₁|
    have hcs2 := sq_sum_le_two_mul_sum_sq ((|p₀| + |p₁|) * Real.sqrt (Real.log t))
      (|P| * Real.sqrt t)
    rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nn, Real.sq_sqrt ht_nn, sq_abs] at hcs2
    have hsq_rhs : ((|p₀| + |p₁|) * Real.sqrt (Real.log t) + |P| * Real.sqrt t) ^ 2 ≤
        2 * (2 * (p₀ ^ 2 + p₁ ^ 2) * Real.log t + P ^ 2 * t) := by nlinarith
    have hc₀_le : c₀ * (2 * (p₀ ^ 2 + p₁ ^ 2) * Real.log t + P ^ 2 * t) ≤
        (cP / 2) * P ^ 2 * t + (cP1 / 2) * (p₀ ^ 2 + p₁ ^ 2) * Real.log t := by
      have h1 : c₀ ≤ cP / 2 := min_le_left _ _; have h2 : c₀ ≤ cP1 / 4 := min_le_right _ _
      nlinarith [mul_nonneg (sq_nonneg P) ht_nn, mul_nonneg (by positivity : 0 ≤ p₀ ^ 2 + p₁ ^ 2)
        hlog_nn]
    have hdiv := (div_le_iff₀' (by positivity : (0 : ℝ) < (2 * π) ^ 2)).mpr hquad
    have hsq_le : (C * (|p₀| + |p₁|) * Real.sqrt (Real.log t) + C * |P| * Real.sqrt t) ^ 2 ≤
        ‖Wkp.value 2 (u t)‖ ^ 2 := by
      calc _ = C ^ 2 * ((|p₀| + |p₁|) * Real.sqrt (Real.log t) + |P| * Real.sqrt t) ^ 2 := by ring
        _ ≤ C ^ 2 * (2 * (2 * (p₀ ^ 2 + p₁ ^ 2) * Real.log t + P ^ 2 * t)) :=
            mul_le_mul_of_nonneg_left hsq_rhs (sq_nonneg _)
        _ = (c₀ * (2 * (p₀ ^ 2 + p₁ ^ 2) * Real.log t + P ^ 2 * t)) / ((2 * π) ^ 2) := by
            rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_ne_zero]
        _ ≤ ((cP / 2) * P ^ 2 * t + (cP1 / 2) * (p₀ ^ 2 + p₁ ^ 2) * Real.log t) /
              ((2 * π) ^ 2) := div_le_div_of_nonneg_right hc₀_le (by positivity)
        _ ≤ ‖Wkp.value 2 (u t)‖ ^ 2 := hdiv
    exact le_of_sq_le_sq hsq_le (norm_nonneg _)
  by_cases hP1_zero : p₀ ^ 2 + p₁ ^ 2 = 0
  · have hp0 : p₀ = 0 := by nlinarith [sq_nonneg p₀, sq_nonneg p₁]
    have hp1 : p₁ = 0 := by nlinarith [sq_nonneg p₀, sq_nonneg p₁]
    have hP_ne : P ≠ 0 := fun hP0 ↦ by
      change 0 < |P| + |p₀| + |p₁| at hmom; rw [hP0, hp0, hp1, abs_zero] at hmom; linarith
    let A : ℝ := (cP / 2) * P ^ 2; have hA : 0 < A := mul_pos (by positivity) (sq_pos_iff.mpr hP_ne)
    refine ⟨max (Real.exp 1) (Err / A), le_max_left _ _, fun t ht ↦ ?_⟩
    have ht_exp : Real.exp 1 ≤ t := (le_max_left _ _).trans ht; have hstep :=
      theorem_one_five_part_two_step hu hu₁ ht_exp; have hErr_dom : Err ≤ A * t :=
        (div_le_iff₀' hA).mp ((le_max_right _ _).trans ht)
    change (cP * P ^ 2 * t + cP1 * (p₀ ^ 2 + p₁ ^ 2) * Real.log t) - Err ≤ _ at hstep
    rw [hP1_zero, mul_zero, zero_mul, add_zero] at hstep; dsimp [A] at hErr_dom; exact hfinish
      ht_exp (by rw [hP1_zero, mul_zero, zero_mul, add_zero]; linarith)
  · have hP1_pos : 0 < p₀ ^ 2 + p₁ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hP1_zero)
    let B : ℝ := (cP1 / 2) * (p₀ ^ 2 + p₁ ^ 2); have hB : 0 < B := by positivity
    let t₀ : ℝ := Real.exp (max 1 (Err / B))
    have ht₀ : Real.exp 1 ≤ t₀ := Real.exp_le_exp.mpr (le_max_left _ _)
    refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
    have ht_exp : Real.exp 1 ≤ t := ht₀.trans ht; have hstep :=
      theorem_one_five_part_two_step hu hu₁ ht_exp
    have hErr_dom : Err ≤ B * Real.log t := (div_le_iff₀' hB).mp ((le_max_right _ _).trans
      (by rw [← Real.log_exp (max 1 (Err / B))]; exact Real.log_le_log (Real.exp_pos _) ht))
    have h1 : (cP / 2) * P ^ 2 * t ≤ cP * P ^ 2 * t := by
      have hcP_nn : 0 ≤ cP := by dsimp [cP]; positivity
      nlinarith [mul_nonneg (sq_nonneg P) ((Real.exp_pos 1).le.trans ht_exp)]
    change (cP * P ^ 2 * t + cP1 * (p₀ ^ 2 + p₁ ^ 2) * Real.log t) - Err ≤ _ at hstep; dsimp [B]
      at hErr_dom; exact hfinish ht_exp (by linarith)

/-- **Sharp 1D and 2D $L^2$-blowup lower bounds**:
combines the 1D sharp lower bound (`Papers.arxiv_2112_07142.theorem_one_five_part_one`) and the 2D
sharp lower bound (`Papers.arxiv_2112_07142.theorem_one_five_part_two`). -/
theorem theorem_one_five :
    (∃ C : ℝ, 0 < C ∧ ∀ (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 1))) ⊤ 2 2)
      (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))))
      (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 1))) ⊤ 2 2),
      IsPlateEnergySolution u u₀ u₁ → MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ) →
      0 < |∫ x : EuclideanSpace ℝ (Fin 1), u₁ x| + |∫ x : EuclideanSpace ℝ (Fin 1), x 0 * u₁ x| →
      ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
        C * (|∫ x : EuclideanSpace ℝ (Fin 1), x 0 * u₁ x| * t ^ (1 / 4 : ℝ) +
            |∫ x : EuclideanSpace ℝ (Fin 1), u₁ x| * t ^ (3 / 4 : ℝ)) ≤ ‖Wkp.value 2 (u t)‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 2)
      (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))))
      (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 2),
      IsPlateEnergySolution u u₀ u₁ → MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ) →
      0 < |∫ x : EuclideanSpace ℝ (Fin 2), u₁ x| + |∫ x : EuclideanSpace ℝ (Fin 2), x 0 * u₁ x| +
          |∫ x : EuclideanSpace ℝ (Fin 2), x 1 * u₁ x| →
      ∃ t₀ : ℝ, Real.exp 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
        C * (|∫ x : EuclideanSpace ℝ (Fin 2), x 0 * u₁ x| +
              |∫ x : EuclideanSpace ℝ (Fin 2), x 1 * u₁ x|) * Real.sqrt (Real.log t) +
            C * |∫ x : EuclideanSpace ℝ (Fin 2), u₁ x| * Real.sqrt t ≤ ‖Wkp.value 2 (u t)‖) :=
  ⟨theorem_one_five_part_one, theorem_one_five_part_two⟩

end TheoremOneFivePartTwo

/-! ### Active Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private lemma toLp_restrict_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 volume) :
    ∃ u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))),
      (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] f := by
  let E := EuclideanSpace ℝ (Fin n); have hvol : (volume : Measure E).restrict
      ((⊤ : Opens E) : Set E) = volume := by rw [Opens.coe_top, Measure.restrict_univ]
  let u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
    (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) hvol).symm (hf.toLp f)
  refine ⟨u₁, Filter.EventuallyEq.trans ?_ hf.coeFn_toLp⟩
  filter_upwards [ae_of_all volume (coeFn_castLpₗᵢ (𝕜 := ℝ) hvol.symm (hf.toLp f))] with x hx
  dsimp [u₁]; rw [castLpₗᵢ_symm]; exact hx

private lemma memWeightedL1_of_ae_eq {n : ℕ} {γ : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemWeightedL1 γ f)
    (hae : g =ᵐ[volume] f) : MemWeightedL1 γ g := by
  rw [memWeightedL1_iff] at hf ⊢
  exact ⟨hf.1.congr hae.symm, hf.2.congr (hae.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])⟩

private lemma exists_nonzero_wkp_gaussian (n : ℕ) :
    ∃ u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2, u₀ ≠ 0 ∧
      ((Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] fun x ↦ Real.exp (-‖x‖ ^ 2)) := by
  let E := EuclideanSpace ℝ (Fin n); let gℂ := SchwartzMap.gaussian (V := E) (b := (1 : ℂ))
    (by simp); let g : 𝓢(E, ℝ) := SchwartzMap.postcompCLM Complex.reCLM gℂ
  have hg_val : ∀ x : E, g x = Real.exp (-‖x‖ ^ 2) := fun x ↦ by
    simp only [g, gℂ, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
      SchwartzMap.gaussian_apply]; rw [show -(1 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
  have heq : Complex.ofRealCLM.compLp (g.toLp 2 volume) = gℂ.toLp 2 volume := Lp.ext (by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (g.toLp 2 volume), g.coeFn_toLp 2 volume,
      gℂ.coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, Complex.ofRealCLM_apply, h2, h3, hg_val x]; simp only [gℂ, SchwartzMap.gaussian_apply]
    rw [show -(1 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp])
  obtain ⟨u₀, hu₀⟩ := (Lp.memSobolev_natCast_iff_exists_wkp_value_eq
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top 2 (g.toLp 2 volume)).1 (by
      rw [heq, Lp.toTemperedDistribution_toLp_eq]; exact gℂ.memSobolev)
  have hwae : (Wkp.value 2 u₀ : E → ℝ) =ᵐ[volume] fun x ↦ Real.exp (-‖x‖ ^ 2) := by
    filter_upwards [hu₀, g.coeFn_toLp 2 volume] with x hx1 hx2; rw [hx1, hx2, hg_val x]
  refine ⟨u₀, fun h0 ↦ ?_, hwae⟩
  have hzero : (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) =ᵐ[volume] (0 : E → ℝ) := by
    have hv0 : Wkp.value 2 u₀ = 0 := by rw [h0, ← Wkp.valueL_apply, map_zero]
    have hz_restr : ((0 : Lp ℝ 2 ((volume : Measure E).restrict
        ((⊤ : Opens E) : Set E))) : E → ℝ) =ᵐ[volume] (0 : E → ℝ) := by
      have heq_ae : ae (volume : Measure E) = ae ((volume : Measure E).restrict
          ((⊤ : Opens E) : Set E)) := by rw [Opens.coe_top, Measure.restrict_univ]
      rw [Filter.EventuallyEq, heq_ae]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [hwae, hz_restr] with x hx1 hx2; rw [← hx1, hv0, hx2]
  have hval := congrFun ((Continuous.ae_eq_iff_eq volume
    (Real.continuous_exp.comp (continuous_norm.pow 2).neg) continuous_const).1 hzero) 0
  change Real.exp (-‖(0 : E)‖ ^ 2) = 0 at hval; norm_num at hval

private lemma lp_ne_zero_of_ae_zero_contradiction {n : ℕ}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))}
    (hcontra : (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin n) → ℝ) →
      False) : u₁ ≠ 0 := by
  intro h0; apply hcontra
  have heq_ae : ae (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ae ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  rw [h0, Filter.EventuallyEq, heq_ae]; exact Lp.coeFn_zero ℝ 2 _

private lemma plateEnergy_pos_of_u1_ne_zero {n : ℕ}
    {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))}
    {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    (hsol : IsPlateEnergySolution u u₀ u₁) (hu₁ : u₁ ≠ 0) : 0 < plateEnergy u 0 := by
  rw [plateEnergy_zero_of_isPlateEnergySolution hsol]; have hu1_pos : 0 < ‖u₁‖ :=
    norm_pos_iff.mpr hu₁; positivity

private lemma blowup_dim_one_mass_and_moment
    {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 1))) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))))}
    {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 1))) ⊤ 2 2}
    (hsol : IsPlateEnergySolution u u₀ u₁)
    (hmem2 : MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ))
    (hmom : 0 < |∫ x : EuclideanSpace ℝ (Fin 1), u₁ x| +
        |∫ x : EuclideanSpace ℝ (Fin 1), x 0 * u₁ x|) :
    (∀ _ : ∫ x : EuclideanSpace ℝ (Fin 1), u₁ x ≠ 0,
      ∃ c > 0, ∃ t₀ > 0, ∀ t ≥ t₀, c * t ^ (3 / 4 : ℝ) ≤ ‖Wkp.value 2 (u t)‖) ∧
    (∀ _ : ∫ x : EuclideanSpace ℝ (Fin 1), x 0 * u₁ x ≠ 0,
      ∃ c > 0, ∃ t₀ > 0, ∀ t ≥ t₀, c * t ^ (1 / 4 : ℝ) ≤ ‖Wkp.value 2 (u t)‖) := by
  obtain ⟨C, hC, hthm⟩ := theorem_one_five_part_one; obtain ⟨t₀, ht₀, hbound⟩ := hthm u₀ u₁ u hsol
    hmem2 hmom
  refine ⟨fun hP ↦ ⟨C * |∫ x : EuclideanSpace ℝ (Fin 1), u₁ x|, mul_pos hC (abs_pos.mpr hP),
      t₀, ht₀, fun t ht ↦ ?_⟩, fun hp ↦ ⟨C * |∫ x : EuclideanSpace ℝ (Fin 1), x 0 * u₁ x|,
      mul_pos hC (abs_pos.mpr hp), t₀, ht₀, fun t ht ↦ ?_⟩⟩
  · have ht_pos : 0 < t := ht₀.trans_le ht; have h1 := hbound t ht; rw [mul_add] at h1; linarith
      [show 0 ≤ C * (|∫ x : EuclideanSpace ℝ (Fin 1), x 0 * u₁ x| * t ^ (1 / 4 : ℝ)) by positivity]
  · have ht_pos : 0 < t := ht₀.trans_le ht; have h1 := hbound t ht; rw [mul_add] at h1; linarith
      [show 0 ≤ C * (|∫ x : EuclideanSpace ℝ (Fin 1), u₁ x| * t ^ (3 / 4 : ℝ)) by positivity]

private lemma blowup_dim_two_mass_and_moment
    {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))))}
    {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 2}
    (hsol : IsPlateEnergySolution u u₀ u₁)
    (hmem2 : MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hmom : 0 < |∫ x : EuclideanSpace ℝ (Fin 2), u₁ x| +
        |∫ x : EuclideanSpace ℝ (Fin 2), x 0 * u₁ x| +
        |∫ x : EuclideanSpace ℝ (Fin 2), x 1 * u₁ x|) :
    (∀ _ : ∫ x : EuclideanSpace ℝ (Fin 2), u₁ x ≠ 0,
      ∃ c > 0, ∃ t₀ ≥ Real.exp 1, ∀ t ≥ t₀, c * Real.sqrt t ≤ ‖Wkp.value 2 (u t)‖) ∧
    (∀ _ : ∫ x : EuclideanSpace ℝ (Fin 2), x 0 * u₁ x ≠ 0,
      ∃ c > 0, ∃ t₀ ≥ Real.exp 1, ∀ t ≥ t₀, c * Real.sqrt (Real.log t) ≤ ‖Wkp.value 2 (u t)‖) := by
  obtain ⟨C, hC, hthm⟩ := theorem_one_five_part_two; obtain ⟨t₀, ht₀, hbound⟩ := hthm u₀ u₁ u hsol
    hmem2 hmom
  refine ⟨fun hP ↦ ⟨C * |∫ x : EuclideanSpace ℝ (Fin 2), u₁ x|, mul_pos hC (abs_pos.mpr hP),
      t₀, ht₀, fun t ht ↦ ?_⟩, fun hp ↦ ⟨C * |∫ x : EuclideanSpace ℝ (Fin 2), x 0 * u₁ x|,
      mul_pos hC (abs_pos.mpr hp), t₀, ht₀, fun t ht ↦ ?_⟩⟩
  · linarith [hbound t ht, show 0 ≤ C * (|∫ x : EuclideanSpace ℝ (Fin 2), x 0 * u₁ x| +
      |∫ x : EuclideanSpace ℝ (Fin 2), x 1 * u₁ x|) * Real.sqrt (Real.log t) by positivity]
  · linarith [hbound t ht, show 0 ≤ C * |∫ x : EuclideanSpace ℝ (Fin 2), x 1 * u₁ x| *
      Real.sqrt (Real.log t) by positivity, show 0 ≤ C * |∫ x : EuclideanSpace ℝ (Fin 2), u₁ x| *
      Real.sqrt t by positivity]

/-- **Active intended-domain Gaussian witness for dimensions `1 ≤ n ≤ 4`**:
the Gaussian Cauchy datum `x ↦ Real.exp (-‖x‖ ^ 2)` yields a nontrivial global plate energy
solution `(u, u₀, u₁)` with strictly positive energy `0 < plateEnergy u 0`, `u₀ ∈ L¹`,
`u₁ ∈ L^{1,1} ∩ L^{1,2}`, `0 < ∫ u₁`, and `t ^ (3 / 4)` (`n = 1`) / `√t` (`n = 2`) blowup lower
bounds. -/
theorem exists_gaussian_blowup_witness_dim (n : ℕ) (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    ∃ (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
      (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))))
      (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2),
      IsPlateEnergySolution u u₀ u₁ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ 0 < plateEnergy u 0 ∧
      Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      0 < ∫ x : EuclideanSpace ℝ (Fin n), u₁ x ∧
      (n = 1 → ∃ c > 0, ∃ t₀ > 0, ∀ t ≥ t₀, c * t ^ (3 / 4 : ℝ) ≤ ‖Wkp.value 2 (u t)‖) ∧
      (n = 2 → ∃ c > 0, ∃ t₀ ≥ Real.exp 1, ∀ t ≥ t₀, c * Real.sqrt t ≤ ‖Wkp.value 2 (u t)‖) := by
  let E := EuclideanSpace ℝ (Fin n); obtain ⟨u₀, hu₀_ne, hu₀_ae⟩ := exists_nonzero_wkp_gaussian n
  have hmem2_g := memWeightedL1_gaussian_euclideanSpace n (by norm_num : (0 : ℝ) ≤ 2)
  have hlp_g : MemLp (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) 2 volume := by
    have hcont : Continuous (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) := by fun_prop
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    refine hmem2_g.integrable.mono' (hcont.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]; exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x‖])) (Real.exp_pos _).le).trans_eq
      (mul_one _)
  obtain ⟨u₁, hu₁_ae⟩ := toLp_restrict_top hlp_g; let u := plateSolution u₀ u₁
  have hsol := plateSolution_isPlateEnergySolution u₀ u₁; have hmem2 := memWeightedL1_of_ae_eq
    hmem2_g hu₁_ae; have hmem1 : MemWeightedL1 1 (u₁ : E → ℝ) := hmem2.mono zero_le_one (by
      norm_num); have hint_u0 : Integrable (Wkp.value 2 u₀ : E → ℝ) :=
      hmem2_g.integrable.congr hu₀_ae.symm
  have hP_pos : 0 < ∫ x : E, u₁ x := by
    rw [integral_congr_ae hu₁_ae]
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1) one_pos
    simp only [neg_one_mul, div_one] at h; rw [h]; positivity
  have hu₁_ne : u₁ ≠ 0 := lp_ne_zero_of_ae_zero_contradiction fun hz ↦ absurd
    (integral_eq_zero_of_ae hz) hP_pos.ne'
  refine ⟨u₀, u₁, u, hsol, hu₀_ne, hu₁_ne, plateEnergy_pos_of_u1_ne_zero hsol hu₁_ne,
    hint_u0, hmem1, hmem2, hP_pos, ?_, ?_⟩
  · intro hn1'; subst hn1'; dsimp only [E] at hP_pos; exact (blowup_dim_one_mass_and_moment hsol
      hmem2 (lt_of_lt_of_le (abs_pos.mpr hP_pos.ne') (le_add_of_nonneg_right
        (abs_nonneg _)))).1 hP_pos.ne'
  · intro hn2'; subst hn2'; dsimp only [E] at hP_pos
    refine (blowup_dim_two_mass_and_moment hsol hmem2 ?_).1 hP_pos.ne'
    have h0 : 0 < |∫ x : EuclideanSpace ℝ (Fin 2), u₁ x| := abs_pos.mpr hP_pos.ne'
    linarith [abs_nonneg (∫ x : EuclideanSpace ℝ (Fin 2), x 0 * u₁ x),
      abs_nonneg (∫ x : EuclideanSpace ℝ (Fin 2), x 1 * u₁ x)]

/-- **Active intended-domain vanishing-mass witness in dimensions `n = 1, 2`**:
taking `u₁(x) = x₀ * Real.exp (-‖x‖ ^ 2)` together with Gaussian `u₀` produces a nontrivial
energy solution with `MemWeightedL1 2 u₁`, `∫ u₁ = 0`, `∫ x₀ u₁ ≠ 0`, and explicit `t ^ (1 / 4)`
(`n = 1`) and `√(log t)` (`n = 2`) blowup lower bounds. -/
theorem exists_odd_moment_blowup_witness_dim_one_two (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    ∃ (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
      (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))))
      (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2),
      IsPlateEnergySolution u u₀ u₁ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ 0 < plateEnergy u 0 ∧
      MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      (∫ x : EuclideanSpace ℝ (Fin n), u₁ x = 0) ∧
      (∫ x : EuclideanSpace ℝ (Fin n), x ⟨0, hn1⟩ * u₁ x ≠ 0) ∧
      (n = 1 → ∃ c > 0, ∃ t₀ > 0, ∀ t ≥ t₀, c * t ^ (1 / 4 : ℝ) ≤ ‖Wkp.value 2 (u t)‖) ∧
      (n = 2 → ∃ c > 0, ∃ t₀ ≥ Real.exp 1, ∀ t ≥ t₀, c * Real.sqrt (Real.log t) ≤
        ‖Wkp.value 2 (u t)‖) := by
  let E := EuclideanSpace ℝ (Fin n); let i₀ : Fin n := ⟨0, hn1⟩
  obtain ⟨u₀, hu₀_ne, _⟩ := exists_nonzero_wkp_gaussian n
  let f₁ : E → ℝ := fun x ↦ x i₀ * Real.exp (-‖x‖ ^ 2)
  have hf₁_cont : Continuous f₁ := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀).mul
    (Real.continuous_exp.comp (continuous_norm.pow 2).neg)
  have hmem3_g := memWeightedL1_gaussian_euclideanSpace n (by norm_num : (0 : ℝ) ≤ 3)
  have hmem2_g := memWeightedL1_gaussian_euclideanSpace n (by norm_num : (0 : ℝ) ≤ 2)
  have hf₁_mem2 : MemWeightedL1 2 f₁ := by
    have hmeas : AEStronglyMeasurable (fun x : E ↦ (1 + ‖x‖ ^ (2 : ℝ)) * ‖f₁ x‖) volume :=
      ((continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num))).mul
        hf₁_cont.norm).aestronglyMeasurable
    refine ⟨(hmem3_g.1.const_mul 2).mono' hmeas (ae_of_all _ fun x ↦ ?_),
      hf₁_cont.aestronglyMeasurable⟩
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_two, show (3 : ℝ) = (3 : ℕ) by rfl,
      Real.rpow_natCast]
    have hcoord : ‖f₁ x‖ ≤ ‖x‖ * ‖Real.exp (-‖x‖ ^ 2)‖ := by
      dsimp [f₁]; simp only [abs_mul]; exact mul_le_mul_of_nonneg_right (by
        have h := PiLp.norm_apply_le x i₀; simpa [Real.norm_eq_abs] using h) (abs_nonneg _)
    have hpoly : (1 + ‖x‖ ^ 2) * ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 3) := by
      rcases le_total ‖x‖ 1 with hx | hx
      · have h1 : ‖x‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx; nlinarith [norm_nonneg x,
          sq_nonneg ‖x‖]
      · have h1 : ‖x‖ ≤ ‖x‖ ^ 3 := by nlinarith
        nlinarith [sq_nonneg (‖x‖ - 1)]
    have hmul_c : (1 + ‖x‖ ^ 2) * ‖f₁ x‖ ≤ (1 + ‖x‖ ^ 2) * (‖x‖ * ‖Real.exp (-‖x‖ ^ 2)‖) := by
      gcongr
    linarith [hmul_c, mul_le_mul_of_nonneg_right hpoly (norm_nonneg (Real.exp (-‖x‖ ^ 2)))]
  have hm1_int : Integrable (fun x : E ↦ x i₀ * f₁ x) volume := by
    refine hmem2_g.1.mono' (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀).mul
      hf₁_cont).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [show x i₀ * f₁ x = (x i₀) ^ 2 * Real.exp (-‖x‖ ^ 2) by dsimp [f₁]; ring,
      Real.norm_of_nonneg (by positivity), Real.rpow_two, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hcoord : (x i₀) ^ 2 ≤ ‖x‖ ^ 2 := by
      have h := PiLp.norm_apply_le x i₀; rw [Real.norm_eq_abs] at h
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h 2)
    gcongr; linarith
  have hf₁_lp : MemLp f₁ 2 volume := by
    rw [memLp_two_iff_integrable_sq hf₁_cont.aestronglyMeasurable]
    refine hm1_int.mono' (hf₁_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hnn_m : 0 ≤ x i₀ * f₁ x := by dsimp [f₁]; rw [show x i₀ * (x i₀ * Real.exp (-‖x‖ ^ 2)) =
      (x i₀) ^ 2 * Real.exp (-‖x‖ ^ 2) by ring]; positivity
    rw [Real.norm_of_nonneg (sq_nonneg _)]; have hexp1 : Real.exp (-‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x‖]); exact ((mul_le_mul_of_nonneg_left
      hexp1 hnn_m).trans_eq (mul_one _)).trans_eq' (by dsimp [f₁]; ring)
  obtain ⟨u₁, hu₁_ae⟩ := toLp_restrict_top hf₁_lp; let u := plateSolution u₀ u₁
  have hsol := plateSolution_isPlateEnergySolution u₀ u₁; have hmem2 := memWeightedL1_of_ae_eq
    hf₁_mem2 hu₁_ae
  have hP0 : ∫ x : E, u₁ x = 0 := by
    rw [integral_congr_ae hu₁_ae]; have hneg : ∫ x : E, f₁ (-x) = ∫ x : E, f₁ x :=
      integral_neg_eq_self f₁ volume
    have hodd : ∫ x : E, f₁ (-x) = - ∫ x : E, f₁ x := by rw [show (fun x : E ↦ f₁ (-x)) = fun x ↦
      -f₁ x by ext x; dsimp [f₁]; rw [PiLp.neg_apply, norm_neg]; ring, integral_neg]
    linarith
  have hm1_pos : 0 < ∫ x : E, x i₀ * u₁ x := by
    have heq : ∫ x : E, x i₀ * u₁ x = ∫ x : E, x i₀ * f₁ x := integral_congr_ae
      (hu₁_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hnn_int : ∀ x : E, 0 ≤ x i₀ * f₁ x := fun x ↦ by
      rw [show x i₀ * f₁ x = (x i₀) ^ 2 * Real.exp (-‖x‖ ^ 2) by dsimp [f₁]; ring]; positivity
    rw [heq, integral_pos_iff_support_of_nonneg hnn_int hm1_int]
    let x_pt : E := EuclideanSpace.single i₀ 1
    have hsub : ball x_pt (1 / 2) ⊆ Function.support (fun x : E ↦ x i₀ * f₁ x) := fun x hx ↦ by
      have hcoord : |x i₀ - 1| ≤ ‖x - x_pt‖ := by
        have h := PiLp.norm_apply_le (x - x_pt) i₀
        rw [PiLp.sub_apply] at h; dsimp only [x_pt, EuclideanSpace.single] at h
        simp only [PiLp.single_apply, Real.norm_eq_abs] at h ⊢; simpa using h
      have hxi_pos : 0 < x i₀ := by linarith [(abs_lt.mp (hcoord.trans_lt (mem_ball.mp hx))).1]
      exact (show 0 < x i₀ * f₁ x by
        dsimp [f₁]; exact mul_pos hxi_pos (mul_pos hxi_pos (Real.exp_pos _))).ne'
    exact lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨x_pt, mem_ball_self (by norm_num)⟩)
      (measure_mono hsub)
  have hu₁_ne : u₁ ≠ 0 := lp_ne_zero_of_ae_zero_contradiction fun hz ↦ absurd
    (integral_eq_zero_of_ae (hz.mono fun x hx ↦ by simp [hx])) hm1_pos.ne'
  refine ⟨u₀, u₁, u, hsol, hu₀_ne, hu₁_ne, plateEnergy_pos_of_u1_ne_zero hsol hu₁_ne,
    hmem2, hP0, hm1_pos.ne', ?_, ?_⟩
  · intro hn1'; subst hn1'; dsimp only [E, i₀] at hm1_pos; exact (blowup_dim_one_mass_and_moment
      hsol hmem2 (lt_of_lt_of_le (abs_pos.mpr hm1_pos.ne') (le_add_of_nonneg_left
        (abs_nonneg _)))).2 hm1_pos.ne'
  · intro hn2'; subst hn2'; dsimp only [E, i₀] at hm1_pos
    refine (blowup_dim_two_mass_and_moment hsol hmem2 ?_).2 hm1_pos.ne'
    have h0 : 0 < |∫ x : EuclideanSpace ℝ (Fin 2), x 0 * u₁ x| := abs_pos.mpr hm1_pos.ne'
    linarith [abs_nonneg (∫ x : EuclideanSpace ℝ (Fin 2), u₁ x),
      abs_nonneg (∫ x : EuclideanSpace ℝ (Fin 2), x 1 * u₁ x)]

end Witnesses

end Papers.arxiv_2112_07142
