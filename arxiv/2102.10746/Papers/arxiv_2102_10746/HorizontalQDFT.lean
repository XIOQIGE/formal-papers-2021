module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Lin, Tiejun Lv, Wei Ni, J. Andrew
   Zhang, Jie Zeng, Ren Ping Liu, "Joint Estimation of Multipath Angles and Delays for
   Millimeter-Wave Cylindrical Arrays with Hybrid Front-ends", arXiv:2102.10746 (v1),
   https://arxiv.org/abs/2102.10746, DOI: https://doi.org/10.1109/TWC.2021.3061159. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10746.Defs
public import PaperLib.Analysis.SpecialFunctions.BesselKapteynExt

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Basic.Real.Basic

/-!
# Horizontal Q-DFT Beamforming, Lemma 1, and Theorem 1 (`arXiv:2102.10746v1`)

Section III.B, Lemma 1, Theorem 1, and Appendices I–II of Lin et al. (`arXiv:2102.10746v1`)
under standard Lean axioms: cosine Jacobi–Anger series (`hasSum_jacobiAnger_cos`,
`hasSum_horizSteering`, `summable_besselJ_int`), discrete Q-DFT orthogonality and aliasing
(`sum_exp_ucaAngle_mul_int`, `aliasingTerm`, `qDFTPhaseMode`, `qDFTPhaseMode_eq_tsum_aliasing`,
`horizTransformedSteering_eq_tsum_aliasing`), Lemma 1 / Appendix I (`bessel_order_exceeds_arg_*`),
and Theorem 1 / Appendix II (`qDFTPhaseMode_sub_principal_*`, `horizTransformedSteering_*`,
`appendixII_order_gt_arg`, `tsum_abs_besselJ_aliasing_le_*`, `qDFTPhaseMode_div_sqrt_*`).
-/

public section

namespace Papers.arxiv_2102_10746

open Matrix Filter
open scoped Topology

/-! ### 1. Cosine Jacobi–Anger Series and Integer-Order Bessel Summability -/

/-- Factorial upper bound `|J_m(x)| ≤ (|x| / 2)^m / m!` for natural-number order `m : ℕ`. -/
theorem abs_besselJ_natCast_le_pow_div_factorial (m : ℕ) (x : ℝ) :
    |Real.besselJ (m : ℝ) x| ≤ (|x| / 2) ^ m / (m.factorial : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Real.besselJ_zero, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.cast_ne_zero.mpr hm.ne'),
        abs_zero]; positivity
  · have habs : |Real.besselJ (m : ℝ) x| = |Real.besselJ (m : ℝ) (|x|)| := by
      rcases le_total 0 x with hx | hx <;>
        [rw [abs_of_nonneg hx]; simp [abs_of_nonpos hx, Real.besselJ_natCast_neg]]
    have hgam := Real.abs_besselJ_le_div_Gamma (ν := (m : ℝ)) (x := |x|)
      (by linarith [m.cast_nonneg (α := ℝ)]) (abs_pos.mpr hx0)
    rwa [← habs, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hgam

/-- Factorial upper bound `|J_q(x)| ≤ (|x| / 2)^|q| / |q|!` for every integer order `q : ℤ`. -/
theorem abs_besselJ_int_le_pow_div_factorial (q : ℤ) (x : ℝ) :
    |Real.besselJ (q : ℝ) x| ≤ (|x| / 2) ^ q.natAbs / (q.natAbs.factorial : ℝ) := by
  obtain ⟨m, rfl | rfl⟩ := q.eq_nat_or_neg
  · simpa using abs_besselJ_natCast_le_pow_div_factorial m x
  · rw [Int.natAbs_neg, Int.natAbs_natCast, Real.besselJ_neg_int, abs_mul, abs_zpow, abs_neg,
      abs_one, _root_.one_zpow, one_mul, Int.cast_natCast]
    exact abs_besselJ_natCast_le_pow_div_factorial m x

/-- Absolute summability `∑' q : ℤ, |J_q(ϖ)| < ∞` for every real argument `ϖ`. -/
theorem summable_besselJ_int (ϖ : ℝ) : Summable (fun q : ℤ ↦ |Real.besselJ (q : ℝ) ϖ|) := by
  have hnat : Summable (fun m : ℕ ↦ |Real.besselJ (m : ℝ) ϖ|) :=
    (Real.summable_pow_div_factorial (|ϖ| / 2)).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      fun m ↦ abs_besselJ_natCast_le_pow_div_factorial m ϖ
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun m ↦ ?_⟩
  rw [Real.besselJ_neg_int (m : ℤ) ϖ, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow,
    one_mul, Int.cast_natCast]

private theorem exp_I_mul_int_mul_add_pi_div_two (q : ℤ) (ψ : ℝ) :
    Complex.exp (Complex.I * (q : ℂ) * ((ψ + Real.pi / 2 : ℝ) : ℂ)) =
      Complex.I ^ q * Complex.exp (Complex.I * (q : ℂ) * (ψ : ℂ)) := by
  have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
  rw [show Complex.I * (q : ℂ) * ((ψ + Real.pi / 2 : ℝ) : ℂ) = (q : ℤ) *
    (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) + Complex.I * (q : ℂ) * (ψ : ℂ) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul, hpi2]

/-- **Cosine Jacobi–Anger expansion** (eq. (547)): `∑_q j^q J_q(ϖ) e^{jqψ} = e^{jϖ cos ψ}`. -/
theorem hasSum_jacobiAnger_cos (ϖ ψ : ℝ) :
    HasSum (fun q : ℤ ↦ Complex.I ^ q * (Real.besselJ (q : ℝ) ϖ : ℂ) *
      Complex.exp (Complex.I * (q : ℂ) * (ψ : ℂ)))
      (Complex.exp (Complex.I * (ϖ : ℂ) * (Real.cos ψ : ℂ))) := by
  have h := Complex.hasSum_jacobiAnger (ϖ : ℂ) (ψ + Real.pi / 2)
  rw [Real.sin_add_pi_div_two] at h
  refine h.congr_fun fun q ↦ ?_
  rw [← Real.ofReal_besselJ_intCast q ϖ, exp_I_mul_int_mul_add_pi_div_two]; ring

/-- Cosine Jacobi–Anger expansion for entry `n_H` of `horizSteering` (eq. (547)). -/
theorem hasSum_horizSteering (N_H : ℕ) (f r c φ θ : ℝ) (n_H : Fin N_H) :
    HasSum (fun q : ℤ ↦ (Real.sqrt N_H : ℂ)⁻¹ * (Complex.I ^ q *
      (Real.besselJ (q : ℝ) (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
      Complex.exp (Complex.I * (q : ℂ) * ((φ - ucaAzimuthAngle N_H n_H : ℝ) : ℂ))))
      (horizSteering N_H f r c φ θ n_H) := by
  have h := (hasSum_jacobiAnger_cos (2 * Real.pi * f * r * Real.sin θ / c)
    (φ - ucaAzimuthAngle N_H n_H)).mul_left (Real.sqrt N_H : ℂ)⁻¹
  convert h using 2; rw [horizSteering_def, mul_div_right_comm]; push_cast; ring

/-! ### 2. Discrete Q-DFT Orthogonality and Exact Aliasing Decomposition -/

/-- Discrete DFT orthogonality over the UCA aperture angles (eqs. (564)–(568)). -/
theorem sum_exp_ucaAngle_mul_int {N_H : ℕ} (hN_H : 0 < N_H) (k : ℤ) :
    ∑ n_H : Fin N_H,
      Complex.exp (-Complex.I * ↑(2 * Real.pi * (n_H : ℝ) / (N_H : ℝ) : ℝ) * (k : ℂ)) =
      if (N_H : ℤ) ∣ k then (N_H : ℂ) else 0 := by
  set z : ℂ := Complex.exp (-Complex.I * ↑(2 * Real.pi / (N_H : ℝ) : ℝ) * (k : ℂ))
  have hpow : ∀ n_H : Fin N_H, Complex.exp (-Complex.I * ↑(2 * Real.pi * (n_H : ℝ) /
      (N_H : ℝ) : ℝ) * (k : ℂ)) = z ^ (n_H : ℕ) := fun n_H ↦ by
    dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow, Fin.sum_univ_eq_sum_range]
  have hN_ne : (N_H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_H.ne'
  split_ifs with hdvd
  · obtain ⟨m, hm⟩ := hdvd
    have hk : (k : ℂ) = (N_H : ℂ) * (m : ℂ) := by exact_mod_cast hm
    have hz1 : z = 1 := by
      dsimp [z]; rw [show -Complex.I * ↑(2 * Real.pi / (N_H : ℝ) : ℝ) * (k : ℂ) =
        ↑(-m) * (2 * ↑Real.pi * Complex.I) by rw [hk]; push_cast; field_simp [hN_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    simp [hz1]
  · have hzN : z ^ N_H = 1 := by
      dsimp [z]; rw [← Complex.exp_nat_mul, show (N_H : ℂ) *
        (-Complex.I * ↑(2 * Real.pi / (N_H : ℝ) : ℝ) * (k : ℂ)) =
        ↑(-k) * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp [hN_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    have hz_ne : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have him := congr_arg Complex.im (show -Complex.I * ↑(2 * Real.pi / (N_H : ℝ) : ℝ) *
          (k : ℂ) = Complex.I * ↑((m : ℝ) * (2 * Real.pi)) by rw [hm]; push_cast; ring)
      simp only [Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        mul_zero, zero_add, one_mul, neg_mul] at him
      have h1 : -(2 * Real.pi * (k : ℝ)) = (m : ℝ) * (2 * Real.pi) * (N_H : ℝ) := by
        rw [← him]; field_simp [(Nat.cast_pos.mpr hN_H : (0 : ℝ) < N_H).ne']
      have hk_neg : -k = m * (N_H : ℤ) :=
        Int.cast_injective (α := ℝ) (by push_cast; nlinarith [Real.pi_pos])
      exact hdvd ⟨-m, by linarith⟩
    rw [geom_sum_eq hz_ne, hzN, sub_self, zero_div]

/-- Q-DFT aliasing term `ε_{p, Q}(ϖ, φ)` (eq. (575)). -/
noncomputable def aliasingTerm (N_H : ℕ) (p : ℤ) (ϖ φ : ℝ) (Q : ℤ) : ℂ :=
  Complex.I ^ (Q * (N_H : ℤ) - p) * (Real.besselJ ((Q * (N_H : ℤ) - p : ℤ) : ℝ) ϖ : ℂ) *
    Complex.exp (Complex.I * ↑(Q * (N_H : ℤ) - p) * (φ : ℂ))

/-- Definitional expansion of `aliasingTerm`. -/
theorem aliasingTerm_def (N_H : ℕ) (p : ℤ) (ϖ φ : ℝ) :
    aliasingTerm N_H p ϖ φ = fun Q : ℤ ↦ Complex.I ^ (Q * (N_H : ℤ) - p) *
      (Real.besselJ ((Q * (N_H : ℤ) - p : ℤ) : ℝ) ϖ : ℂ) *
      Complex.exp (Complex.I * ↑(Q * (N_H : ℤ) - p) * (φ : ℂ)) := by rfl

/-- Evaluation formula for `aliasingTerm`. -/
@[simp] theorem aliasingTerm_apply (N_H : ℕ) (p : ℤ) (ϖ φ : ℝ) (Q : ℤ) :
    aliasingTerm N_H p ϖ φ Q = Complex.I ^ (Q * (N_H : ℤ) - p) *
      (Real.besselJ ((Q * (N_H : ℤ) - p : ℤ) : ℝ) ϖ : ℂ) *
      Complex.exp (Complex.I * ↑(Q * (N_H : ℤ) - p) * (φ : ℂ)) := by rfl

/-- Reduction of `Q = 0` principal term `ε_{p, 0}(ϖ, φ) = j^p J_p(ϖ) e^{-j p φ}` (eq. (570)). -/
theorem aliasingTerm_zero (N_H : ℕ) (p : ℤ) (ϖ φ : ℝ) :
    aliasingTerm N_H p ϖ φ 0 = Complex.I ^ p * (Real.besselJ (p : ℝ) ϖ : ℂ) *
      Complex.exp (-Complex.I * (p : ℂ) * (φ : ℂ)) := by
  rw [aliasingTerm_apply, zero_mul, zero_sub]
  have hI : Complex.I ^ (-p) = (-1 : ℂ) ^ p * Complex.I ^ p := by
    rw [_root_.zpow_neg, ← _root_.inv_zpow, Complex.inv_I, neg_eq_neg_one_mul, mul_zpow]
  have hJ : (Real.besselJ ((-p : ℤ) : ℝ) ϖ : ℂ) =
      (-1 : ℂ) ^ p * (Real.besselJ (p : ℝ) ϖ : ℂ) := by
    rw [Real.besselJ_neg_int p ϖ]; push_cast; rfl
  have hsign : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by rw [← mul_zpow]; norm_num
  rw [hI, hJ, show Complex.exp (Complex.I * ↑(-p) * (φ : ℂ)) =
    Complex.exp (-Complex.I * (p : ℂ) * (φ : ℂ)) by congr 1; push_cast; ring]
  linear_combination (Complex.I ^ p * (Real.besselJ (p : ℝ) ϖ : ℂ) *
    Complex.exp (-Complex.I * (p : ℂ) * (φ : ℂ))) * hsign

/-- Modulus of an aliasing term `‖ε_{p, Q}(ϖ, φ)‖ = |J_{Q N_H - p}(ϖ)|` (eq. (1364)). -/
theorem norm_aliasingTerm (N_H : ℕ) (p : ℤ) (ϖ φ : ℝ) (Q : ℤ) :
    ‖aliasingTerm N_H p ϖ φ Q‖ = |Real.besselJ ((Q * (N_H : ℤ) - p : ℤ) : ℝ) ϖ| := by
  rw [aliasingTerm_apply, norm_mul, norm_mul, norm_zpow, Complex.norm_I, _root_.one_zpow,
    one_mul, Complex.norm_real, Real.norm_eq_abs, show Complex.I * ↑(Q * (N_H : ℤ) - p) *
      (φ : ℂ) = ((↑(Q * (N_H : ℤ) - p) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Unnormalized Q-DFT phase-mode vector `A_PM = U_{sH}^H a_H(φ, θ)` (eq. (561)). -/
noncomputable def qDFTPhaseMode (N_H P : ℕ) (f r c φ θ : ℝ) : Fin (2 * P + 1) → ℂ :=
  (horizModeMat N_H P)ᴴ *ᵥ horizSteering N_H f r c φ θ

/-- Definitional expansion of `qDFTPhaseMode`. -/
theorem qDFTPhaseMode_def (N_H P : ℕ) (f r c φ θ : ℝ) :
    qDFTPhaseMode N_H P f r c φ θ =
      (horizModeMat N_H P)ᴴ *ᵥ horizSteering N_H f r c φ θ := by rfl

/-- Summation formula for `qDFTPhaseMode`. -/
theorem qDFTPhaseMode_eq_sum (N_H P : ℕ) (f r c φ θ : ℝ) (p : Fin (2 * P + 1)) :
    qDFTPhaseMode N_H P f r c φ θ p =
      ∑ n_H : Fin N_H, star (horizModeMat N_H P n_H p) * horizSteering N_H f r c φ θ n_H := by
  rw [qDFTPhaseMode_def]; simp [Matrix.mulVec, dotProduct]

/-- Entrywise evaluation formula for `qDFTPhaseMode`. -/
@[simp] theorem qDFTPhaseMode_apply (N_H P : ℕ) (f r c φ θ : ℝ) (p : Fin (2 * P + 1)) :
    qDFTPhaseMode N_H P f r c φ θ p =
      ∑ n_H : Fin N_H, Complex.exp (-Complex.I * ↑(2 * Real.pi * (n_H : ℝ) *
        ((p : ℝ) - (P : ℝ)) / (N_H : ℝ) : ℝ)) * ((Real.sqrt N_H : ℂ)⁻¹ *
          Complex.exp (Complex.I * ↑(2 * Real.pi * f * r * Real.sin θ *
            Real.cos (φ - 2 * Real.pi * (n_H : ℝ) / (N_H : ℝ)) / c : ℝ))) := by
  rw [qDFTPhaseMode_eq_sum]; refine Finset.sum_congr rfl fun n_H _ ↦ ?_
  rw [horizModeMat_apply, horizSteering_apply, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-- Exact scaling relation `ã_H = (√N_H)⁻¹ * A_PM` (eq. (679)). -/
theorem horizTransformedSteering_eq_inv_sqrt_mul_qDFTPhaseMode (N_H P : ℕ) (f r c φ θ : ℝ)
    (p : Fin (2 * P + 1)) :
    horizTransformedSteering N_H P f r c φ θ p =
      (Real.sqrt N_H : ℂ)⁻¹ * qDFTPhaseMode N_H P f r c φ θ p := by
  rw [horizTransformedSteering_def, qDFTPhaseMode_def, Pi.smul_apply, smul_eq_mul]

/-- Summability of the Bessel aliasing series `|J_{Q N_H - p}(ϖ)|` when `0 < N_H`. -/
theorem summable_abs_besselJ_aliasing {N_H : ℕ} (hN_H : 0 < N_H) (p : ℤ) (ϖ : ℝ) :
    Summable (fun Q : ℤ ↦ |Real.besselJ ((Q * (N_H : ℤ) - p : ℤ) : ℝ) ϖ|) :=
  (summable_besselJ_int ϖ).comp_injective fun _ _ h ↦
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr hN_H.ne') (sub_left_injective h)

/-- Summability of the complex aliasing series `ε_{p, Q}(ϖ, φ)` when `0 < N_H`. -/
theorem summable_aliasingTerm {N_H : ℕ} (hN_H : 0 < N_H) (p : ℤ) (ϖ φ : ℝ) :
    Summable (aliasingTerm N_H p ϖ φ) :=
  Summable.of_norm
    (by simpa only [norm_aliasingTerm] using summable_abs_besselJ_aliasing hN_H p ϖ)

private lemma star_horizModeMat_eq (N_H P : ℕ) (n_H : Fin N_H) (p : Fin (2 * P + 1)) :
    star (horizModeMat N_H P n_H p) =
      Complex.exp (-Complex.I * ↑(ucaAzimuthAngle N_H n_H) * (phaseModeOrder P p : ℂ)) := by
  rw [horizModeMat_def, Matrix.of_apply, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal, ucaAzimuthAngle_apply]
  congr 1; push_cast; ring

private lemma tsum_int_eq_zero_add_subtype {α : Type*} [AddCommGroup α] [TopologicalSpace α]
    [IsTopologicalAddGroup α] [T2Space α] {f : ℤ → α} (hf : Summable f) :
    ∑' Q : ℤ, f Q = f 0 + ∑' Q : {Q : ℤ // Q ≠ 0}, f Q.1 := by
  have hcomp := (hf.sum_add_tsum_compl (s := ({0} : Finset ℤ))).symm
  let e : {Q : ℤ // Q ∈ (({0} : Finset ℤ) : Set ℤ)ᶜ} ≃ {Q : ℤ // Q ≠ 0} :=
    Equiv.subtypeEquivRight fun Q ↦ by simp
  rw [hcomp, Finset.sum_singleton, ← e.tsum_eq (fun Q : {Q : ℤ // Q ≠ 0} ↦ f Q.1)]; rfl

/-- **Exact Q-DFT aliasing decomposition for `A_{PM, p}`** (eqs. (567)–(572)): for any
`0 < N_H`, `A_{PM, p} = √N_H * (j^{p₀} J_{p₀}(ϖ) e^{-j p₀ φ} + ∑_{Q ≠ 0} ε_{p₀, Q}(ϖ, φ))`. -/
theorem qDFTPhaseMode_eq_tsum_aliasing {N_H : ℕ} (hN_H : 0 < N_H) (P : ℕ) (f r c φ θ : ℝ)
    (p : Fin (2 * P + 1)) :
    qDFTPhaseMode N_H P f r c φ θ p = (Real.sqrt N_H : ℂ) *
      (Complex.I ^ (phaseModeOrder P p) * (Real.besselJ (phaseModeOrder P p : ℝ)
          (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
        Complex.exp (-Complex.I * ↑(phaseModeOrder P p) * (φ : ℂ)) +
      ∑' Q : {Q : ℤ // Q ≠ 0}, aliasingTerm N_H (phaseModeOrder P p)
        (2 * Real.pi * f * r * Real.sin θ / c) φ Q.1) := by
  set p₀ : ℤ := phaseModeOrder P p; set ϖ : ℝ := 2 * Real.pi * f * r * Real.sin θ / c
  have hterm : ∀ n_H : Fin N_H, HasSum (fun q : ℤ ↦ (Real.sqrt N_H : ℂ)⁻¹ *
      (Complex.I ^ q * (Real.besselJ (q : ℝ) ϖ : ℂ) * Complex.exp (Complex.I * q * φ)) *
      Complex.exp (-Complex.I * ↑(2 * Real.pi * (n_H : ℝ) / (N_H : ℝ) : ℝ) *
        ((p₀ + q : ℤ) : ℂ)))
      (star (horizModeMat N_H P n_H p) * horizSteering N_H f r c φ θ n_H) := fun n_H ↦ by
    refine ((hasSum_horizSteering N_H f r c φ θ n_H).mul_left _).congr_fun fun q ↦ ?_
    rw [star_horizModeMat_eq, ucaAzimuthAngle_apply]
    have hexp : Complex.exp (-Complex.I * ↑(2 * Real.pi * (n_H : ℝ) / (N_H : ℝ) : ℝ) * (p₀ : ℂ)) *
        Complex.exp (Complex.I * (q : ℂ) * ((φ - 2 * Real.pi * (n_H : ℝ) / (N_H : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)) * Complex.exp (-Complex.I *
          ↑(2 * Real.pi * (n_H : ℝ) / (N_H : ℝ) : ℝ) * ((p₀ + q : ℤ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    change _ = Complex.exp (-Complex.I * ↑(2 * Real.pi * (n_H : ℝ) / (N_H : ℝ) : ℝ) * (p₀ : ℂ)) *
      ((Real.sqrt N_H : ℂ)⁻¹ * (Complex.I ^ q * (Real.besselJ (q : ℝ) ϖ : ℂ) * Complex.exp
        (Complex.I * (q : ℂ) * ((φ - 2 * Real.pi * (n_H : ℝ) / (N_H : ℝ) : ℝ) : ℂ))))
    linear_combination
      -(Real.sqrt N_H : ℂ)⁻¹ * (Complex.I ^ q * (Real.besselJ (q : ℝ) ϖ : ℂ)) * hexp
  have hsum_q : HasSum (fun q : ℤ ↦ (Real.sqrt N_H : ℂ)⁻¹ * (Complex.I ^ q *
      (Real.besselJ (q : ℝ) ϖ : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ))) *
      (if (N_H : ℤ) ∣ p₀ + q then (N_H : ℂ) else 0)) (qDFTPhaseMode N_H P f r c φ θ p) := by
    rw [qDFTPhaseMode_eq_sum]
    refine (hasSum_sum fun n_H _ ↦ hterm n_H).congr_fun fun q ↦ ?_
    simp_rw [← Finset.mul_sum, sum_exp_ucaAngle_mul_int hN_H (p₀ + q)]
  let fQ : ℤ → ℤ := fun Q ↦ Q * (N_H : ℤ) - p₀
  have hinj : Function.Injective fQ := fun _ _ h ↦
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr hN_H.ne') (sub_left_injective h)
  have hoff : ∀ q : ℤ, q ∉ Set.range fQ → (Real.sqrt N_H : ℂ)⁻¹ * (Complex.I ^ q *
      (Real.besselJ (q : ℝ) ϖ : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ))) *
      (if (N_H : ℤ) ∣ p₀ + q then (N_H : ℂ) else 0) = 0 := fun q hq ↦ by
    simp [show ¬ ((N_H : ℤ) ∣ p₀ + q) from fun ⟨Q, hQ⟩ ↦ hq ⟨Q, by dsimp [fQ]; linarith⟩]
  have hsqrt_ne : (Real.sqrt N_H : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN_H))
  have hsqrt_mul : (Real.sqrt N_H : ℂ)⁻¹ * (N_H : ℂ) = (Real.sqrt N_H : ℂ) := by
    rw [show (N_H : ℂ) = (Real.sqrt N_H : ℂ) * (Real.sqrt N_H : ℂ) by
      exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg N_H)).symm,
      inv_mul_cancel_left₀ hsqrt_ne]
  have hQ_clean : HasSum (fun Q : ℤ ↦ (Real.sqrt N_H : ℂ) * aliasingTerm N_H p₀ ϖ φ Q)
      (qDFTPhaseMode N_H P f r c φ θ p) := by
    refine ((hinj.hasSum_iff hoff).mpr hsum_q).congr_fun fun Q ↦ ?_
    have hdvd : (N_H : ℤ) ∣ p₀ + fQ Q := ⟨Q, by dsimp [fQ]; ring⟩
    simp only [Function.comp_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), fQ]
    (conv_lhs => rw [← hsqrt_mul]); rw [aliasingTerm_apply]; ring
  rw [← hQ_clean.tsum_eq, tsum_mul_left,
    tsum_int_eq_zero_add_subtype (summable_aliasingTerm hN_H p₀ ϖ φ), aliasingTerm_zero]

/-- **Exact Q-DFT aliasing decomposition for `ã_H`** (eq. (679)): for any `0 < N_H`,
`[ã_H]_{p+P+1} = j^{p₀} J_{p₀}(ϖ) e^{-j p₀ φ} + ∑_{Q ≠ 0} ε_{p₀, Q}(ϖ, φ)`. -/
theorem horizTransformedSteering_eq_tsum_aliasing {N_H : ℕ} (hN_H : 0 < N_H) (P : ℕ)
    (f r c φ θ : ℝ) (p : Fin (2 * P + 1)) :
    horizTransformedSteering N_H P f r c φ θ p = Complex.I ^ (phaseModeOrder P p) *
      (Real.besselJ (phaseModeOrder P p : ℝ) (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
      Complex.exp (-Complex.I * ↑(phaseModeOrder P p) * (φ : ℂ)) +
      ∑' Q : {Q : ℤ // Q ≠ 0}, aliasingTerm N_H (phaseModeOrder P p)
        (2 * Real.pi * f * r * Real.sin θ / c) φ Q.1 := by
  rw [horizTransformedSteering_eq_inv_sqrt_mul_qDFTPhaseMode,
    qDFTPhaseMode_eq_tsum_aliasing hN_H, inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN_H)))]

/-! ### 3. Lemma 1 and Appendix I Bessel Order-Decay Bounds -/

/-- **Appendix I monotonicity in argument** (eqs. (1325)–(1330)): `J_n(n ρ) < J_n(n)`. -/
theorem bessel_order_exceeds_arg_monotone_rho {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : Real.besselJ (n : ℝ) ((n : ℝ) * ρ) < Real.besselJ (n : ℝ) (n : ℝ) :=
  Real.besselJ_mul_lt_besselJ_self hn ⟨hρ0, hρ1⟩

/-- **Appendix I antitonicity in order** (eqs. (1344)–(1346)):
`J_n(n ρ) ≤ J_1(ρ) ≤ J_1(1) < 1 / 2` for `1 ≤ n` and `ρ ∈ (0, 1]`. -/
theorem bessel_order_exceeds_arg_antitone_order {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc 0 1) :
    Real.besselJ (n : ℝ) ((n : ℝ) * ρ) ≤ Real.besselJ 1 ρ ∧
      Real.besselJ (n : ℝ) ((n : ℝ) * ρ) ≤ Real.besselJ 1 1 ∧ Real.besselJ 1 1 < 1 / 2 :=
  ⟨Real.besselJ_mul_le_besselJ_one hn hρ, Real.besselJ_mul_le_besselJ_one_one hn hρ,
    Real.besselJ_one_one_lt_half⟩

/-- **Kapteyn and factorial bounds when `|v| ≥ |x|`** (`v ≠ 0`). -/
theorem bessel_order_exceeds_arg_kapteyn {v : ℤ} {x : ℝ} (hv : v ≠ 0) (hx : |x| ≤ |(v : ℝ)|) :
    |Real.besselJ (v : ℝ) x| ≤
        Real.exp (-(|(v : ℝ)|) * Real.watsonExponentZero (|x| / |(v : ℝ)|)) ∧
      |Real.besselJ (v : ℝ) x| ≤ (|x| / 2) ^ v.natAbs / (v.natAbs.factorial : ℝ) :=
  ⟨Real.abs_besselJ_int_le_kapteyn hv hx, abs_besselJ_int_le_pow_div_factorial v x⟩

/-- **Lemma 1 (rigorous asymptotic form)**: `|J_v(x)| → 0` as `|v| → ∞`. -/
theorem bessel_order_exceeds_arg_tendsto_zero (x : ℝ) :
    Tendsto (fun v : ℕ ↦ |Real.besselJ (v : ℝ) x|) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, |x| < (N : ℝ) ∧ ∀ v : ℤ, (N : ℤ) ≤ |v| →
        |Real.besselJ (v : ℝ) x| < ε :=
  ⟨Real.tendsto_besselJ_int_order x, fun _ hε ↦ Real.exists_nat_abs_besselJ_int_lt x hε⟩

/-! ### 4. Theorem 1 and Appendix II Aliasing Tail Bounds and Vanishing Error -/

/-- Exact aliasing error bound for `qDFTPhaseMode` (`A_{PM, p}`) for every `0 < N_H`. -/
theorem qDFTPhaseMode_sub_principal_norm_le {N_H : ℕ} (hN_H : 0 < N_H) (P : ℕ)
    (f r c φ θ : ℝ) (p : Fin (2 * P + 1)) :
    ‖qDFTPhaseMode N_H P f r c φ θ p -
      (Real.sqrt N_H : ℂ) * (Complex.I ^ (phaseModeOrder P p) *
        (Real.besselJ (phaseModeOrder P p : ℝ) (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
        Complex.exp (-Complex.I * ↑(phaseModeOrder P p) * (φ : ℂ)))‖ ≤
      Real.sqrt N_H * ∑' Q : {Q : ℤ // Q ≠ 0},
        |Real.besselJ ((Q.1 * (N_H : ℤ) - phaseModeOrder P p : ℤ) : ℝ)
          (2 * Real.pi * f * r * Real.sin θ / c)| := by
  set p₀ : ℤ := phaseModeOrder P p; set ϖ : ℝ := 2 * Real.pi * f * r * Real.sin θ / c
  rw [qDFTPhaseMode_eq_tsum_aliasing hN_H, mul_add, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  simpa only [Function.comp_apply, norm_aliasingTerm] using norm_tsum_le_tsum_norm
    (((summable_aliasingTerm hN_H p₀ ϖ φ).subtype (fun Q : ℤ ↦ Q ≠ 0)).norm)

private lemma norm_horizTransformedSteering_sub_eq {N_H : ℕ} (hN_H : 0 < N_H) (P : ℕ)
    (f r c φ θ : ℝ) (p : Fin (2 * P + 1)) (z₀ : ℂ) :
    ‖horizTransformedSteering N_H P f r c φ θ p - z₀‖ =
      (Real.sqrt N_H)⁻¹ * ‖qDFTPhaseMode N_H P f r c φ θ p - (Real.sqrt N_H : ℂ) * z₀‖ := by
  have hsqrt_pos : 0 < Real.sqrt N_H := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_H)
  rw [horizTransformedSteering_eq_inv_sqrt_mul_qDFTPhaseMode, show (Real.sqrt N_H : ℂ)⁻¹ *
    qDFTPhaseMode N_H P f r c φ θ p - z₀ = (Real.sqrt N_H : ℂ)⁻¹ *
    (qDFTPhaseMode N_H P f r c φ θ p - (Real.sqrt N_H : ℂ) * z₀) by
      rw [mul_sub, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne')],
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]

/-- Exact aliasing error bound for `horizTransformedSteering` (`ã_{H, m}`) for every `0 < N_H`. -/
theorem horizTransformedSteering_sub_principal_norm_le {N_H : ℕ} (hN_H : 0 < N_H) (P : ℕ)
    (f r c φ θ : ℝ) (p : Fin (2 * P + 1)) :
    ‖horizTransformedSteering N_H P f r c φ θ p -
      Complex.I ^ (phaseModeOrder P p) *
        (Real.besselJ (phaseModeOrder P p : ℝ) (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
        Complex.exp (-Complex.I * ↑(phaseModeOrder P p) * (φ : ℂ))‖ ≤
      ∑' Q : {Q : ℤ // Q ≠ 0},
        |Real.besselJ ((Q.1 * (N_H : ℤ) - phaseModeOrder P p : ℤ) : ℝ)
          (2 * Real.pi * f * r * Real.sin θ / c)| := by
  have hsqrt_pos : 0 < Real.sqrt N_H := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_H)
  rw [norm_horizTransformedSteering_sub_eq hN_H]
  exact (mul_le_mul_of_nonneg_left (qDFTPhaseMode_sub_principal_norm_le hN_H P f r c φ θ p)
    (inv_nonneg.mpr hsqrt_pos.le)).trans_eq (inv_mul_cancel_left₀ hsqrt_pos.ne' _)

private lemma natAbs_aliasing_order_ge {N_H P : ℕ} (hPN : P ≤ N_H) (p : Fin (2 * P + 1))
    {Q : ℤ} (hQ : Q ≠ 0) :
    (Q.natAbs - 1) * N_H + (N_H - P) ≤ (Q * (N_H : ℤ) - phaseModeOrder P p).natAbs := by
  have hQ1 : 1 ≤ Q.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hQ)
  have hZ : ((Q.natAbs : ℤ) * (N_H : ℤ)) - (P : ℤ) ≤ |Q * (N_H : ℤ) - phaseModeOrder P p| := by
    have hrev := abs_sub_abs_le_abs_sub (Q * (N_H : ℤ)) (phaseModeOrder P p)
    have h1 : |Q * (N_H : ℤ)| = (Q.natAbs : ℤ) * (N_H : ℤ) := by simp [abs_mul]
    linarith [abs_phaseModeOrder_le P p]
  have hlin : (((Q.natAbs - 1) * N_H + (N_H - P) : ℕ) : ℤ) =
      (Q.natAbs : ℤ) * (N_H : ℤ) - (P : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hQ1, Nat.cast_sub hPN]; ring
  exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs, hlin]; exact hZ)

/-- **Appendix II order-beats-argument inequality** (repaired eq. (1359)): under `P + |ϖ| < N_H`,
every nonzero aliasing order satisfies `|ϖ| < |Q N_H - p₀|`. -/
theorem appendixII_order_gt_arg {N_H P : ℕ} {ϖ : ℝ} (hcond : (P : ℝ) + |ϖ| < (N_H : ℝ))
    (p : Fin (2 * P + 1)) {Q : ℤ} (hQ : Q ≠ 0) :
    |ϖ| < |((Q * (N_H : ℤ) - phaseModeOrder P p : ℤ) : ℝ)| := by
  have hPN : P < N_H := Nat.cast_lt.mp (by linarith [abs_nonneg ϖ] : (P : ℝ) < N_H)
  have hle_cast : ((N_H - P : ℕ) : ℝ) ≤ |((Q * (N_H : ℤ) - phaseModeOrder P p : ℤ) : ℝ)| := by
    simpa [Int.cast_abs, Int.natCast_natAbs] using (Nat.cast_le.mpr
      ((Nat.le_add_left _ _).trans (natAbs_aliasing_order_ge hPN.le p hQ)) :
      ((N_H - P : ℕ) : ℝ) ≤ ((Q * (N_H : ℤ) - phaseModeOrder P p).natAbs : ℝ))
  exact (by rw [Nat.cast_sub hPN.le]; linarith : |ϖ| < ((N_H - P : ℕ) : ℝ)).trans_le hle_cast

/-- Sufficient condition `N_H ≥ 2 P_max + 1` with `P ≤ P_max` and `|ϖ| ≤ P_max` implies
`P + |ϖ| < N_H` and hence `|ϖ| < |Q N_H - p₀|` for every `Q ≠ 0`. -/
theorem appendixII_order_gt_arg_of_two_mul_add_one {N_H P P_max : ℕ} {ϖ : ℝ}
    (hP : P ≤ P_max) (hϖ : |ϖ| ≤ (P_max : ℝ)) (hN_H : 2 * P_max + 1 ≤ N_H)
    (p : Fin (2 * P + 1)) {Q : ℤ} (hQ : Q ≠ 0) :
    |ϖ| < |((Q * (N_H : ℤ) - phaseModeOrder P p : ℤ) : ℝ)| :=
  appendixII_order_gt_arg (by
    have : (P : ℝ) ≤ P_max := Nat.cast_le.mpr hP
    linarith [show (2 * (P_max : ℝ) + 1) ≤ N_H by exact_mod_cast hN_H]) p hQ

private lemma pow_div_factorial_le_half_pow {a : ℝ} (ha : 0 ≤ a) {M : ℕ}
    (haM : 2 * a ≤ (M : ℝ) + 1) (d : ℕ) :
    a ^ (M + d) / ((M + d).factorial : ℝ) ≤ (a ^ M / (M.factorial : ℝ)) * (1 / 2 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      show (a ^ (M + d) * a) / ((((M + d + 1 : ℕ) : ℝ) * ((M + d).factorial : ℝ))) =
        (a ^ (M + d) / ((M + d).factorial : ℝ)) * (a / ((M + d + 1 : ℕ) : ℝ)) by ring]
    have hden : (0 : ℝ) < ((M + d + 1 : ℕ) : ℝ) := by positivity
    have hratio : a / ((M + d + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden two_pos]; push_cast; linarith
    exact (mul_le_mul ih hratio (div_nonneg ha (by positivity)) (by positivity)).trans_eq
      (by ring)

private lemma tsum_abs_besselJ_aliasing_le_of_geom {N_H P : ℕ} (hN_H : 0 < N_H)
    (p : Fin (2 * P + 1)) (ϖ B r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hle : ∀ Q : ℤ, Q ≠ 0 →
      |Real.besselJ ((Q * (N_H : ℤ) - phaseModeOrder P p : ℤ) : ℝ) ϖ| ≤
        B * r ^ (Q.natAbs - 1)) :
    ∑' Q : {Q : ℤ // Q ≠ 0},
      |Real.besselJ ((Q.1 * (N_H : ℤ) - phaseModeOrder P p : ℤ) : ℝ) ϖ| ≤ 2 * B / (1 - r) := by
  have hnat_add (k : ℕ) : ((k : ℤ) + 1).natAbs = k + 1 := by omega
  let e : ℕ ⊕ ℕ ≃ {Q : ℤ // Q ≠ 0} :=
    { toFun := Sum.elim (fun k ↦ ⟨((k + 1 : ℕ) : ℤ), by positivity⟩)
        (fun k ↦ ⟨-((k + 1 : ℕ) : ℤ), by omega⟩)
      invFun := fun Q ↦ if 0 < Q.1 then Sum.inl (Q.1.natAbs - 1) else Sum.inr (Q.1.natAbs - 1)
      left_inv := fun x ↦ by
        rcases x with k | k <;> dsimp
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by positivity) h), hnat_add]; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Int.natAbs_neg, hnat_add]; simp
      right_inv := fun ⟨Q, hQ⟩ ↦ by
        by_cases hpos : 0 < Q <;> apply Subtype.ext <;> dsimp <;> simp [hpos] <;> omega }
  have hs_sum : Summable (fun x : ℕ ⊕ ℕ ↦
      |Real.besselJ (((e x).1 * (N_H : ℤ) - phaseModeOrder P p : ℤ) : ℝ) ϖ|) :=
    (e.summable_iff).mpr ((summable_abs_besselJ_aliasing hN_H (phaseModeOrder P p) ϖ).subtype _)
  rw [← e.tsum_eq (fun Q : {Q : ℤ // Q ≠ 0} ↦
    |Real.besselJ ((Q.1 * (N_H : ℤ) - phaseModeOrder P p : ℤ) : ℝ) ϖ|),
    Summable.tsum_sum (hs_sum.comp_injective Sum.inl_injective)
      (hs_sum.comp_injective Sum.inr_injective)]
  have hs_nat := (summable_geometric_of_lt_one hr0 hr1).mul_left B
  have hgeom : (∑' k : ℕ, B * r ^ k) = B / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
  have hpos := ((hs_sum.comp_injective Sum.inl_injective).tsum_le_tsum (fun k ↦
    (hle ((k + 1 : ℕ) : ℤ) (by positivity)).trans_eq (by rw [Int.natAbs_natCast]; simp))
    hs_nat).trans_eq hgeom
  have hneg := ((hs_sum.comp_injective Sum.inr_injective).tsum_le_tsum (fun k ↦
    (hle (-((k + 1 : ℕ) : ℤ)) (by omega)).trans_eq
      (by rw [Int.natAbs_neg, Int.natAbs_natCast]; simp)) hs_nat).trans_eq hgeom
  exact (add_le_add hpos hneg).trans_eq (by ring)

/-- Explicit factorial upper bound on the aliasing tail when `P + |ϖ| ≤ N_H` and `P < N_H`. -/
theorem tsum_abs_besselJ_aliasing_le_factorial {N_H P : ℕ} {ϖ : ℝ}
    (hPN : P < N_H) (hcond : (P : ℝ) + |ϖ| ≤ (N_H : ℝ)) (p : Fin (2 * P + 1)) :
    ∑' Q : {Q : ℤ // Q ≠ 0},
      |Real.besselJ ((Q.1 * (N_H : ℤ) - phaseModeOrder P p : ℤ) : ℝ) ϖ| ≤
      4 * ((|ϖ| / 2) ^ (N_H - P) / (((N_H - P).factorial : ℕ) : ℝ)) := by
  have hN_H : 0 < N_H := Nat.zero_lt_of_lt hPN
  set M : ℕ := N_H - P; set a : ℝ := |ϖ| / 2
  have haM : 2 * a ≤ (M : ℝ) + 1 := by dsimp [a, M]; rw [Nat.cast_sub hPN.le]; linarith
  refine (tsum_abs_besselJ_aliasing_le_of_geom hN_H p ϖ (a ^ M / (M.factorial : ℝ)) (1 / 2)
    (by norm_num) (by norm_num) fun Q hQ ↦ ?_).trans_eq (by ring)
  have hk_le : M + (Q.natAbs - 1) ≤ (Q * (N_H : ℤ) - phaseModeOrder P p).natAbs := by
    have := natAbs_aliasing_order_ge hPN.le p hQ
    have := Nat.mul_le_mul_left (Q.natAbs - 1) hN_H; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk_le
  have hfac := abs_besselJ_int_le_pow_div_factorial (Q * (N_H : ℤ) - phaseModeOrder P p) ϖ
  rw [hd, add_assoc] at hfac
  exact hfac.trans ((pow_div_factorial_le_half_pow (by positivity) haM _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_add_right _ _)) (by positivity)))

/-- Explicit Kapteyn geometric-series upper bound on the aliasing tail when `P + |ϖ| < N_H` and
`ϖ ≠ 0`. -/
theorem tsum_abs_besselJ_aliasing_le_kapteyn {N_H P : ℕ} {ϖ : ℝ} (hϖ : ϖ ≠ 0)
    (hcond : (P : ℝ) + |ϖ| < (N_H : ℝ)) (p : Fin (2 * P + 1)) :
    ∑' Q : {Q : ℤ // Q ≠ 0},
      |Real.besselJ ((Q.1 * (N_H : ℤ) - phaseModeOrder P p : ℤ) : ℝ) ϖ| ≤
      2 * Real.exp (-((N_H - P : ℕ) : ℝ) * Real.watsonExponentZero (|ϖ| / ((N_H : ℝ) - P))) /
        (1 - Real.exp (-(N_H : ℝ) * Real.watsonExponentZero (|ϖ| / ((N_H : ℝ) - P)))) := by
  have hPN : P < N_H := Nat.cast_lt.mp (by linarith [abs_nonneg ϖ] : (P : ℝ) < N_H)
  have hN_H : 0 < N_H := Nat.zero_lt_of_lt hPN; set M : ℕ := N_H - P
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hPN)
  have hM_eq : (M : ℝ) = (N_H : ℝ) - (P : ℝ) := Nat.cast_sub hPN.le
  set ρ : ℝ := |ϖ| / (M : ℝ); set Φ₀ : ℝ := Real.watsonExponentZero ρ
  have hρ_mem : ρ ∈ Set.Ioo 0 1 :=
    ⟨div_pos (abs_pos.mpr hϖ) hM_pos, (div_lt_one hM_pos).mpr (by rw [hM_eq]; linarith)⟩
  have hΦ₀_pos : 0 < Φ₀ := Real.watsonExponentZero_pos hρ_mem
  set r : ℝ := Real.exp (-(N_H : ℝ) * Φ₀)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Nat.cast_pos.mpr hN_H)) hΦ₀_pos)
  have hle := tsum_abs_besselJ_aliasing_le_of_geom hN_H p ϖ (Real.exp (-(M : ℝ) * Φ₀)) r
    (Real.exp_pos _).le hr1 fun Q hQ ↦ by
    set v : ℤ := Q * (N_H : ℤ) - phaseModeOrder P p
    have hv_gt : |ϖ| < |(v : ℝ)| := appendixII_order_gt_arg hcond p hQ
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      rw [hv0, Int.cast_zero, abs_zero] at hv_gt; linarith [abs_pos.mpr hϖ]
    have hv_ge : (M : ℝ) + ((Q.natAbs - 1 : ℕ) : ℝ) * (N_H : ℝ) ≤ |(v : ℝ)| := by
      simpa [M, Int.cast_abs, Int.natCast_natAbs] using
        (by exact_mod_cast (show M + (Q.natAbs - 1) * N_H ≤ v.natAbs by
          have := natAbs_aliasing_order_ge hPN.le p hQ; omega) :
          ((M + (Q.natAbs - 1) * N_H : ℕ) : ℝ) ≤ (v.natAbs : ℝ))
    have hM_le_v : (M : ℝ) ≤ |(v : ℝ)| := le_trans (le_add_of_nonneg_right (by positivity)) hv_ge
    have hρv_mem : |ϖ| / |(v : ℝ)| ∈ Set.Ioc 0 1 :=
      ⟨div_pos (abs_pos.mpr hϖ) (abs_pos.mpr (Int.cast_ne_zero.mpr hv_ne)),
        (div_le_one (abs_pos.mpr (Int.cast_ne_zero.mpr hv_ne))).mpr hv_gt.le⟩
    have hρ_anti : Φ₀ ≤ Real.watsonExponentZero (|ϖ| / |(v : ℝ)|) := by
      rcases hM_le_v.eq_or_lt with hEq | hLt
      · simp [Φ₀, ρ, hEq]
      · exact (Real.strictAntiOn_watsonExponentZero hρv_mem ⟨hρ_mem.1, hρ_mem.2.le⟩
          (div_lt_div_of_pos_left (abs_pos.mpr hϖ) hM_pos hLt)).le
    have hexp_le : -|(v : ℝ)| * Real.watsonExponentZero (|ϖ| / |(v : ℝ)|) ≤
        -((M : ℝ) * Φ₀ + ((Q.natAbs - 1 : ℕ) : ℝ) * ((N_H : ℝ) * Φ₀)) := by
      have := mul_le_mul_of_nonneg_left hρ_anti (abs_nonneg (v : ℝ))
      have := mul_le_mul_of_nonneg_right hv_ge hΦ₀_pos.le; linarith
    have hprod : Real.exp (-((M : ℝ) * Φ₀ + ((Q.natAbs - 1 : ℕ) : ℝ) * ((N_H : ℝ) * Φ₀))) =
        Real.exp (-(M : ℝ) * Φ₀) * r ^ (Q.natAbs - 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    exact (Real.abs_besselJ_int_le_kapteyn hv_ne hv_gt.le).trans
      ((Real.exp_le_exp.mpr hexp_le).trans_eq hprod)
  simpa only [← hM_eq, r, Φ₀, ρ] using hle

/-- Explicit factorial bound on `‖qDFTPhaseMode - √N_H * principal‖` when `P + |ϖ| ≤ N_H`
and `P < N_H`. -/
theorem qDFTPhaseMode_sub_principal_norm_le_factorial {N_H P : ℕ} (hPN : P < N_H)
    (f r c φ θ : ℝ)
    (hcond : (P : ℝ) + |2 * Real.pi * f * r * Real.sin θ / c| ≤ (N_H : ℝ))
    (p : Fin (2 * P + 1)) :
    ‖qDFTPhaseMode N_H P f r c φ θ p -
      (Real.sqrt N_H : ℂ) * (Complex.I ^ (phaseModeOrder P p) *
        (Real.besselJ (phaseModeOrder P p : ℝ) (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
        Complex.exp (-Complex.I * ↑(phaseModeOrder P p) * (φ : ℂ)))‖ ≤
      4 * Real.sqrt N_H * ((|2 * Real.pi * f * r * Real.sin θ / c| / 2) ^ (N_H - P) /
        (((N_H - P).factorial : ℕ) : ℝ)) :=
  ((qDFTPhaseMode_sub_principal_norm_le (Nat.zero_lt_of_lt hPN) P f r c φ θ p).trans
    (mul_le_mul_of_nonneg_left (tsum_abs_besselJ_aliasing_le_factorial hPN hcond p)
      (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- Explicit factorial bound on `‖horizTransformedSteering - principal‖` when `P + |ϖ| ≤ N_H`
and `P < N_H`. -/
theorem horizTransformedSteering_sub_principal_norm_le_factorial {N_H P : ℕ} (hPN : P < N_H)
    (f r c φ θ : ℝ)
    (hcond : (P : ℝ) + |2 * Real.pi * f * r * Real.sin θ / c| ≤ (N_H : ℝ))
    (p : Fin (2 * P + 1)) :
    ‖horizTransformedSteering N_H P f r c φ θ p -
      Complex.I ^ (phaseModeOrder P p) *
        (Real.besselJ (phaseModeOrder P p : ℝ) (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
        Complex.exp (-Complex.I * ↑(phaseModeOrder P p) * (φ : ℂ))‖ ≤
      4 * ((|2 * Real.pi * f * r * Real.sin θ / c| / 2) ^ (N_H - P) /
        (((N_H - P).factorial : ℕ) : ℝ)) :=
  (horizTransformedSteering_sub_principal_norm_le (Nat.zero_lt_of_lt hPN) P f r c φ θ p).trans
    (tsum_abs_besselJ_aliasing_le_factorial hPN hcond p)

/-- **Theorem 1 (vanishing raw Q-DFT aliasing error)**: as `N_H → ∞`, the unnormalized error
`‖A_{PM, p} - √N_H * j^{p₀} J_{p₀}(ϖ) e^{-j p₀ φ}‖` vanishes uniformly in `p : Fin (2P + 1)`. -/
theorem qDFTPhaseMode_sub_principal_tendsto_zero (P : ℕ) (f r c φ θ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N_H : ℕ, N₀ ≤ N_H → ∀ p : Fin (2 * P + 1),
      ‖qDFTPhaseMode N_H P f r c φ θ p -
        (Real.sqrt N_H : ℂ) * (Complex.I ^ (phaseModeOrder P p) *
          (Real.besselJ (phaseModeOrder P p : ℝ) (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
          Complex.exp (-Complex.I * ↑(phaseModeOrder P p) * (φ : ℂ)))‖ < ε := by
  intro ε hε
  set ϖ : ℝ := 2 * Real.pi * f * r * Real.sin θ / c
  set a : ℝ := |ϖ| / 2; set C : ℝ := 4 * ((P : ℝ) + 1) * a
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (by simpa using
    (FloorSemiring.tendsto_pow_div_factorial_atTop a).const_mul C)) ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge |ϖ|
  refine ⟨P + 1 + max K M₀, by omega, fun N_H hN_H p ↦ ?_⟩
  have hPN : P < N_H := by omega
  have hcond : (P : ℝ) + |ϖ| ≤ (N_H : ℝ) := by
    have : (M₀ : ℝ) ≤ ((N_H - P : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_sub hPN.le] at this; linarith
  have hfac := qDFTPhaseMode_sub_principal_norm_le_factorial hPN f r c φ θ hcond p
  set k : ℕ := N_H - (P + 1)
  have hN_eq : (N_H : ℝ) = (P : ℝ) + (k : ℝ) + 1 := by exact_mod_cast (by omega : N_H = P + k + 1)
  have hsqrt_le : Real.sqrt N_H ≤ ((P : ℝ) + 1) * ((k : ℝ) + 1) := by
    have hsq : Real.sqrt N_H ≤ (N_H : ℝ) := by
      nlinarith [Real.sqrt_nonneg (N_H : ℝ), Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ N_H)]
    nlinarith [Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) k, hN_eq]
  have hbound : 4 * Real.sqrt N_H * (a ^ (N_H - P) / (((N_H - P).factorial : ℕ) : ℝ)) ≤
      C * (a ^ k / (k.factorial : ℝ)) := by
    rw [show N_H - P = k + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
      (by positivity)).trans_eq (by dsimp [C]; push_cast; field_simp [hk1_ne])
  have hK_lt : C * (a ^ k / (k.factorial : ℝ)) < ε := by
    have h := hK k (by omega); rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  exact hfac.trans_lt (hbound.trans_lt hK_lt)

/-- **Theorem 1 (vanishing error for `ã_H`)**: as `N_H → ∞`, `horizTransformedSteering` converges
uniformly in `p : Fin (2P + 1)` to `j^{p₀} J_{p₀}(ϖ) e^{-j p₀ φ}`. -/
theorem horizTransformedSteering_tendsto_principal (P : ℕ) (f r c φ θ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N_H : ℕ, N₀ ≤ N_H → ∀ p : Fin (2 * P + 1),
      ‖horizTransformedSteering N_H P f r c φ θ p -
        Complex.I ^ (phaseModeOrder P p) *
          (Real.besselJ (phaseModeOrder P p : ℝ) (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
          Complex.exp (-Complex.I * ↑(phaseModeOrder P p) * (φ : ℂ))‖ < ε := by
  intro ε hε
  obtain ⟨N₀, hN₀, hbound⟩ := qDFTPhaseMode_sub_principal_tendsto_zero P f r c φ θ ε hε
  refine ⟨N₀, hN₀, fun N_H hNH p ↦ ?_⟩
  have hN_H : 0 < N_H := lt_of_lt_of_le hN₀ hNH
  have hsqrt_ge : 1 ≤ Real.sqrt N_H := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hN_H : (1 : ℝ) ≤ N_H)
  rw [norm_horizTransformedSteering_sub_eq hN_H]
  exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hsqrt_ge) (norm_nonneg _)).trans_lt
    (by simpa only [one_mul] using hbound N_H hNH p)

/-- **Theorem 1 (per-antenna normalized `A_{PM, p} / √N_H` form)** (eq. (594)): as `N_H → ∞`,
`(√N_H)⁻¹ A_{PM, p}` converges uniformly in `p : Fin (2P + 1)` to
`j^{p₀} J_{p₀}(ϖ) e^{-j p₀ φ}`. -/
theorem qDFTPhaseMode_div_sqrt_tendsto_principal (P : ℕ) (f r c φ θ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N_H : ℕ, N₀ ≤ N_H → ∀ p : Fin (2 * P + 1),
      ‖(Real.sqrt N_H : ℂ)⁻¹ * qDFTPhaseMode N_H P f r c φ θ p -
        Complex.I ^ (phaseModeOrder P p) *
          (Real.besselJ (phaseModeOrder P p : ℝ) (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
          Complex.exp (-Complex.I * ↑(phaseModeOrder P p) * (φ : ℂ))‖ < ε := by
  intro ε hε
  obtain ⟨N₀, hN₀, h⟩ := horizTransformedSteering_tendsto_principal P f r c φ θ ε hε
  exact ⟨N₀, hN₀, fun N_H hNH p ↦ by
    simpa only [← horizTransformedSteering_eq_inv_sqrt_mul_qDFTPhaseMode] using h N_H hNH p⟩

end Papers.arxiv_2102_10746
