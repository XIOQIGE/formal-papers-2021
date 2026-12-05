module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13307.GroundState
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Spectral Remainder Bounds and Interior Cone Asymptotics (Theorem 1(a))

Formalizes the spectral remainder `dysonBeta` (`\label{betaeq}`), its global exponential gap
decay `abs_dysonBeta_le` (`\label{betaeq1}`), the tail remainder bound
`abs_v_mul_dysonBetaTail_le` (`\label{estpa}`), the weighted global kernel bound
`abs_v_mul_dysonKernel_le` (`\label{estp}`), Theorem 1(a) `interiorLimit_theorem` (`\label{tt}`),
and its directional far-field corollary `interiorLimit_farField` (`\label{pc}`) from Sections 1–2
of Koralov and Vainberg, *Global Limit Theorem for Parabolic Equations with a Potential*
(`arXiv:2106.13307v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped RealInnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Spectral Remainder `dysonBeta`, Exponential Gap Decay, and Weighted Estimates -/

section SpectralRemainderBounds

variable {d : ℕ}

/-- Spectral remainder `β(t, x, y) = p(t, x, y) - exp(λ₀ t) ψ(x) ψ(y)` (`\label{betaeq}`,
`main.tex` line 392). -/
def dysonBeta [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dysonKernel v t x y -
    Real.exp (principalEigenvalue hv_cont hv_supp * t) *
      groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y

/-- Defining formula for `dysonBeta`. -/
theorem dysonBeta_def [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    dysonBeta hv_cont hv_supp hpos t x y =
      dysonKernel v t x y -
        Real.exp (principalEigenvalue hv_cont hv_supp * t) *
          groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y := by
  rfl

/-- Time-tail spectral remainder `β₂(s, z, y) = (1 - χ_{(0,1)}(s)) β(s, z, y)`
(`\label{betaeqa}`, `main.tex` line 624). -/
def dysonBetaTail [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    (s : ℝ) (z y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if s ∈ Set.Ioo (0 : ℝ) 1 then 0 else dysonBeta hv_cont hv_supp hpos s z y

/-- Defining formula for `dysonBetaTail`. -/
theorem dysonBetaTail_def [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    (s : ℝ) (z y : EuclideanSpace ℝ (Fin d)) :
    dysonBetaTail hv_cont hv_supp hpos s z y =
      if s ∈ Set.Ioo (0 : ℝ) 1 then 0 else dysonBeta hv_cont hv_supp hpos s z y := by
  rfl

private lemma pow_le_factorial_div_pow_mul_exp {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (d : ℕ) :
    t ^ d ≤ ((Nat.factorial d : ℝ) / a ^ d) * Real.exp (a * t) := by
  have hfac := Real.pow_div_factorial_le_exp (a * t) (mul_nonneg ha.le ht) d
  have hfp : (0 : ℝ) < Nat.factorial d := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [mul_pow, div_le_iff₀ hfp] at hfac
  rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos ha d)]
  linarith [mul_comm (Real.exp (a * t)) (Nat.factorial d : ℝ)]

private lemma one_le_mul_p0_mul_exp {R delta s : ℝ} {z y : Space d}
    (hdelta : 0 < delta) (hs : 1 ≤ s) (hz : ‖z‖ ≤ R) (hy : ‖y‖ ≤ R) :
    1 ≤ ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (2 * R ^ 2) *
      ((Nat.factorial d : ℝ) / delta ^ d)) * p0 s (z - y) * Real.exp (delta * s) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hzy_norm : ‖z - y‖ ≤ 2 * R := (norm_sub_le z y).trans (by linarith)
  have hzy_sq : ‖z - y‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg (a := z - y)]
  have hexp_p0 : Real.exp (-2 * R ^ 2) ≤ Real.exp (-‖z - y‖ ^ 2 / (2 * s)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv := div_le_div₀ (by positivity) hzy_sq zero_lt_two (by linarith : (2 : ℝ) ≤ 2 * s)
    rw [neg_div]; linarith
  have hp0_lb : (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2 * R ^ 2) *
      s ^ (-(d : ℝ) / 2) ≤ p0 s (z - y) := by
    rw [p0_eq, Real.mul_rpow (by positivity) hs_pos.le]
    calc _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * Real.exp (-2 * R ^ 2) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp_p0 (by positivity)
  have hs_rpow : s ^ ((d : ℝ) / 2) ≤ ((Nat.factorial d : ℝ) / delta ^ d) * Real.exp (delta * s) :=
    ((Real.rpow_le_rpow_of_exponent_le hs (half_le_self (Nat.cast_nonneg d))).trans_eq
      (Real.rpow_natCast s d)).trans (pow_le_factorial_div_pow_mul_exp hdelta hs_pos.le d)
  have hprod := mul_le_mul hp0_lb hs_rpow (Real.rpow_pos_of_pos hs_pos _).le (p0_pos hs_pos _).le
  have hmul : ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (2 * R ^ 2)) *
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2 * R ^ 2) * s ^ (-(d : ℝ) / 2) *
        s ^ ((d : ℝ) / 2)) = 1 := by
    rw [show (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (2 * R ^ 2) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2 * R ^ 2) * s ^ (-(d : ℝ) / 2) *
          s ^ ((d : ℝ) / 2)) =
        ((2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
          (Real.exp (2 * R ^ 2) * Real.exp (-2 * R ^ 2)) *
          (s ^ (-(d : ℝ) / 2) * s ^ ((d : ℝ) / 2)) by ring,
      ← Real.rpow_add (by positivity), ← Real.rpow_add hs_pos, ← Real.exp_add]
    simp [show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
      show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring]
  calc (1 : ℝ) = ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (2 * R ^ 2)) * _ := hmul.symm
    _ ≤ ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (2 * R ^ 2)) *
          (p0 s (z - y) * (((Nat.factorial d : ℝ) / delta ^ d) * Real.exp (delta * s))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring

/-- Global spectral-gap decay of the remainder `dysonBeta` (`\label{betaeq1}`, `main.tex` line
396): `|β(t, x, y)| ≤ C_β exp((λ₀ - ϰ) t)` for all `t ≥ 1` and all `x, y ∈ ℝᵈ`. -/
theorem abs_dysonBeta_le [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ C_β > 0, ∀ {t : ℝ}, 1 ≤ t → ∀ x y : EuclideanSpace ℝ (Fin d),
      |dysonBeta hv_cont hv_supp hpos t x y| ≤
        C_β * Real.exp ((principalEigenvalue hv_cont hv_supp -
          spectralGap hv_cont hv_supp) * t) := by
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, _, hM, _, hvM⟩ := exists_strict_support_radius_and_bound hv_cont hR hv_supp
  obtain ⟨B, hB, hψB⟩ := bounded_groundState hv_cont hv_supp hpos
  let lam₀ := principalEigenvalue hv_cont hv_supp
  let gap := spectralGap hv_cont hv_supp
  let ψ := groundState hv_cont hv_supp hpos
  let φ_g := groundStateL2 hv_cont hv_supp hpos
  have hgap_le : gap ≤ lam₀ := spectralGap_le_principalEigenvalue hv_cont hv_supp hpos
  let C_short : ℝ :=
    Real.exp (2 * M) * (2 * Real.pi) ^ (-(d : ℝ) / 2) + Real.exp (2 * lam₀) * B ^ 2
  let C_k : ℝ := Real.exp M * Real.sqrt (p0 2 (0 : Space d))
  let C_long : ℝ := C_k ^ 2 * Real.exp (-2 * (lam₀ - gap))
  have hC_short : 0 < C_short := add_pos_of_pos_of_nonneg
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)) (by positivity)
  refine ⟨max C_short C_long, lt_max_of_lt_left hC_short, fun {t} ht x y ↦ ?_⟩
  by_cases ht2 : t ≤ 2
  · have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hk_bd : |dysonKernel v t x y| ≤ Real.exp (2 * M) * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
      have hp0_bd : p0 t (x - y) ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
        rw [p0_eq]
        have h1 : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
        have h2 : Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        exact (mul_le_of_le_one_right (by positivity) h2).trans h1
      exact (abs_dysonKernel_le_exp_mul_p0 hv_cont.measurable hM hvM ht_pos x y).trans
        (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hp0_bd (p0_pos ht_pos _).le
          (Real.exp_pos _).le)
    have hψ_bd : |Real.exp (lam₀ * t) * ψ x * ψ y| ≤ Real.exp (2 * lam₀) * B ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
      have hlam_pos : 0 < lam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
      exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht2 hlam_pos.le))
        (mul_le_mul (hψB x) (hψB y) (abs_nonneg _) hB) (by positivity)
        (Real.exp_pos _).le).trans_eq (by ring)
    have hexp_ge1 : 1 ≤ Real.exp ((lam₀ - gap) * t) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hgap_le) ht_pos.le)
    rw [dysonBeta_def]
    calc |dysonKernel v t x y - Real.exp (lam₀ * t) * ψ x * ψ y|
        ≤ |dysonKernel v t x y| + |Real.exp (lam₀ * t) * ψ x * ψ y| := abs_sub _ _
      _ ≤ C_short * 1 := by rw [mul_one]; exact add_le_add hk_bd hψ_bd
      _ ≤ max C_short C_long * Real.exp ((lam₀ - gap) * t) :=
          mul_le_mul (le_max_left _ _) hexp_ge1 zero_le_one (lt_max_of_lt_left hC_short).le
  · push Not at ht2
    let s : ℝ := t - 2
    have hs : 0 < s := sub_pos.mpr ht2
    let P_s := dysonOp hv_cont.measurable hM hvM s hs
    let k : Space d → Lp ℝ 2 (volume : Measure (Space d)) := fun w ↦
      (memLp_dysonKernel_right hv_cont.measurable hM hvM zero_lt_one w).toLp
        (fun z ↦ dysonKernel v 1 w z)
    let c : Space d → ℝ := fun w ↦ ⟪φ_g, k w⟫_ℝ
    let r : Space d → Lp ℝ 2 (volume : Measure (Space d)) := fun w ↦ k w - c w • φ_g
    have hc_eq : ∀ w, c w = Real.exp lam₀ * ψ w := fun w ↦ by
      dsimp only [c]; rw [L2.inner_def]
      have hint : (∫ z, inner ℝ (φ_g z) ((k w) z)) = ∫ z, dysonKernel v 1 w z * ψ z := by
        refine integral_congr_ae ?_
        filter_upwards [groundStateL2_ae_eq_groundState hv_cont hv_supp hpos,
          (memLp_dysonKernel_right hv_cont.measurable hM hvM zero_lt_one w).coeFn_toLp]
          with z hz1 hz2
        rw [hz1, hz2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hint, integral_dysonKernel_mul_groundState hv_cont hv_supp hpos zero_lt_one w, mul_one]
    have hr_orth : ∀ w, ⟪φ_g, r w⟫_ℝ = 0 := fun w ↦ by
      dsimp only [r, c]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        norm_groundStateL2 hv_cont hv_supp hpos, one_pow, mul_one, sub_self]
    have hr_norm : ∀ w, ‖r w‖ ≤ C_k := fun w ↦ by
      have hk_norm : ‖k w‖ ≤ C_k :=
        (norm_toLp_dysonKernel_right_le hv_cont.measurable hM hvM zero_lt_one w).trans_eq
          (by dsimp [C_k]; ring_nf)
      have hsq : ‖k w‖ ^ 2 = ‖c w • φ_g‖ ^ 2 + ‖r w‖ ^ 2 := by
        rw [show k w = c w • φ_g + r w by dsimp only [r]; abel, norm_add_sq_real,
          inner_smul_left, hr_orth w, mul_zero, mul_zero, add_zero]
      exact ((sq_le_sq₀ (norm_nonneg (a := r w)) (norm_nonneg (a := k w))).mp
        (by linarith [sq_nonneg ‖c w • φ_g‖])).trans hk_norm
    have hPs_ky_ae : (P_s (k y) : Space d → ℝ) =ᵐ[volume]
        fun w ↦ dysonKernel v (s + 1) w y := by
      filter_upwards [dysonOp_ae_eq hv_cont.measurable hM hvM hs (k y)] with w hw
      rw [hw]
      have hrew : (∫ z, dysonKernel v s w z * (k y) z) =
          ∫ z, dysonKernel v s w z * dysonKernel v 1 z y := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_dysonKernel_right hv_cont.measurable hM hvM
          zero_lt_one y).coeFn_toLp] with z hz
        rw [hz, dysonKernel_symm hv_cont.measurable hM hvM zero_lt_one y z]
      rw [hrew, dysonKernel_chapman_kolmogorov hv_cont.measurable hM hvM hs zero_lt_one w y]
    have hkern_inner : ⟪k x, P_s (k y)⟫_ℝ = dysonKernel v t x y := by
      rw [L2.inner_def]
      have hint : (∫ w, inner ℝ ((k x) w) (P_s (k y) w)) =
          ∫ w, dysonKernel v 1 x w * dysonKernel v (s + 1) w y := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_dysonKernel_right hv_cont.measurable hM hvM
          zero_lt_one x).coeFn_toLp, hPs_ky_ae] with w hw1 hw2
        rw [hw1, hw2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hint, dysonKernel_chapman_kolmogorov hv_cont.measurable hM hvM zero_lt_one
        (by positivity : 0 < s + 1) x y, show 1 + (s + 1) = t by dsimp only [s]; ring]
    have hPs_φ : P_s φ_g = Real.exp (lam₀ * s) • φ_g :=
      dysonOp_groundStateL2 hv_cont hv_supp hpos hM hvM hs
    have hbeta_eq : dysonBeta hv_cont hv_supp hpos t x y = ⟪r x, P_s (r y)⟫_ℝ := by
      have hkx : k x = c x • φ_g + r x := by dsimp only [r]; abel
      have hPsy : P_s (k y) = (c y * Real.exp (lam₀ * s)) • φ_g + P_s (r y) := by
        conv_lhs => rw [show k y = c y • φ_g + r y by dsimp only [r]; abel]
        rw [map_add, map_smul, hPs_φ, smul_smul, mul_comm]
      have h1 : ⟪c x • φ_g, (c y * Real.exp (lam₀ * s)) • φ_g⟫_ℝ =
          Real.exp (lam₀ * t) * ψ x * ψ y := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_groundStateL2 hv_cont hv_supp hpos, one_pow, mul_one, hc_eq x, hc_eq y]
        have hexp_t : Real.exp lam₀ * (Real.exp lam₀ * Real.exp (lam₀ * s)) =
            Real.exp (lam₀ * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [s]; ring
        linear_combination (ψ x * ψ y) * hexp_t
      have h2 : ⟪c x • φ_g, P_s (r y)⟫_ℝ = 0 := by
        rw [real_inner_smul_left, inner_dysonOp hv_cont.measurable hM hvM hs φ_g (r y),
          hPs_φ, real_inner_smul_left, hr_orth y, mul_zero, mul_zero]
      have h3 : ⟪r x, (c y * Real.exp (lam₀ * s)) • φ_g⟫_ℝ = 0 := by
        rw [real_inner_smul_right, real_inner_comm, hr_orth x, mul_zero]
      rw [dysonBeta_def, ← hkern_inner, hkx, hPsy, inner_add_left, inner_add_right,
        inner_add_right, h1, h2, h3, add_zero, zero_add]; ring
    have hPs_r : ‖P_s (r y)‖ ≤ Real.exp ((lam₀ - gap) * s) * C_k :=
      (norm_dysonOp_le_of_orthogonal hv_cont hv_supp hpos hM hvM hs (hr_orth y)).trans
        (mul_le_mul_of_nonneg_left (hr_norm y) (Real.exp_pos _).le)
    have hcs : |dysonBeta hv_cont hv_supp hpos t x y| ≤
        C_k * (Real.exp ((lam₀ - gap) * s) * C_k) :=
      hbeta_eq ▸ (abs_real_inner_le_norm (r x) (P_s (r y))).trans
        (mul_le_mul (hr_norm x) hPs_r (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le
          (Real.sqrt_nonneg _)))
    have hexp_split : Real.exp ((lam₀ - gap) * s) =
        Real.exp (-2 * (lam₀ - gap)) * Real.exp ((lam₀ - gap) * t) := by
      rw [← Real.exp_add]; congr 1; dsimp only [s]; ring
    calc |dysonBeta hv_cont hv_supp hpos t x y|
        ≤ C_long * Real.exp ((lam₀ - gap) * t) := hcs.trans_eq (by
          rw [hexp_split]; dsimp [C_long]; ring)
      _ ≤ max C_short C_long * Real.exp ((lam₀ - gap) * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Weighted tail remainder estimate (`\label{estpa}`, `main.tex` line 635): for any
`μ > λ₀ - ϰ`, `|v(z) β₂(s, z, y)| ≤ C |v(z)| p₀(s, z - y) exp(μ s)` for all `s > 0`, `z`, and
`‖y‖ ≤ R`. -/
theorem abs_v_mul_dysonBetaTail_le [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    {mu : ℝ} (hmu : principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp < mu) :
    ∃ C > 0, ∀ s > 0, ∀ z y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ R →
      |v z * dysonBetaTail hv_cont hv_supp hpos s z y| ≤
        C * |v z| * p0 s (z - y) * Real.exp (mu * s) := by
  obtain ⟨C_β, hC_β, hbeta⟩ := abs_dysonBeta_le hv_cont hv_supp hpos
  let lam₀ := principalEigenvalue hv_cont hv_supp
  let gap := spectralGap hv_cont hv_supp
  let delta : ℝ := mu - (lam₀ - gap)
  have hdelta : 0 < delta := sub_pos.mpr hmu
  let K : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (2 * R ^ 2) *
    ((Nat.factorial d : ℝ) / delta ^ d)
  refine ⟨C_β * K, mul_pos hC_β (by positivity), fun s hs z y hy ↦ ?_⟩
  rw [dysonBetaTail_def]
  split_ifs with hs1
  · rw [mul_zero, abs_zero]; positivity [(p0_pos hs (z - y)).le]
  · by_cases hvz : v z = 0
    · simp only [hvz, zero_mul, abs_zero, mul_zero, le_refl]
    · have hs1' : 1 ≤ s := not_lt.mp fun h ↦ hs1 ⟨hs, h⟩
      have hz : ‖z‖ ≤ R := (mem_ball_zero_iff.mp (hv_supp (subset_tsupport v hvz))).le
      have h1 := one_le_mul_p0_mul_exp (d := d) hdelta hs1' hz hy
      rw [abs_mul]
      calc |v z| * |dysonBeta hv_cont hv_supp hpos s z y|
          ≤ (|v z| * (C_β * Real.exp ((lam₀ - gap) * s))) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (hbeta hs1' z y) (abs_nonneg _)
        _ ≤ (|v z| * (C_β * Real.exp ((lam₀ - gap) * s))) *
              (K * p0 s (z - y) * Real.exp (delta * s)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (C_β * K) * |v z| * p0 s (z - y) * Real.exp (mu * s) := by
            rw [show mu * s = (lam₀ - gap) * s + delta * s by dsimp [delta]; ring,
              Real.exp_add]; ring

/-- Weighted global kernel bound (`\label{estp}`, `main.tex` line 449): for any `λ̃ > λ₀`,
`|v(z) p(s, z, y)| ≤ C |v(z)| p₀(s, z - y) exp(λ̃ s)` for all `s > 0`, `z`, and `‖y‖ ≤ R`. -/
theorem abs_v_mul_dysonKernel_le [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    {lam_tilde : ℝ} (hlam : principalEigenvalue hv_cont hv_supp < lam_tilde) :
    ∃ C > 0, ∀ s > 0, ∀ z y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ R →
      |v z * dysonKernel v s z y| ≤
        C * |v z| * p0 s (z - y) * Real.exp (lam_tilde * s) := by
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, _, hM, _, hvM⟩ := exists_strict_support_radius_and_bound hv_cont hR hv_supp
  obtain ⟨B, hB, hψB⟩ := bounded_groundState hv_cont hv_supp hpos
  obtain ⟨C_β, hC_β, hbeta⟩ := abs_dysonBeta_le hv_cont hv_supp hpos
  let lam₀ := principalEigenvalue hv_cont hv_supp
  have hlam_pos : 0 < lam_tilde := (principalEigenvalue_pos hv_cont hv_supp hpos).trans hlam
  let delta : ℝ := lam_tilde - lam₀
  have hdelta : 0 < delta := sub_pos.mpr hlam
  let K : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (2 * R ^ 2) *
    ((Nat.factorial d : ℝ) / delta ^ d)
  let C₁ : ℝ := Real.exp M
  let C₂ : ℝ := (C_β + B ^ 2) * K
  refine ⟨max C₁ C₂, lt_max_of_lt_left (Real.exp_pos M), fun s hs z y hy ↦ ?_⟩
  have hp0_nn : 0 ≤ p0 s (z - y) := (p0_pos hs _).le
  by_cases hs1 : s ≤ 1
  · have hk := abs_dysonKernel_le_exp_mul_p0 hv_cont.measurable hM hvM hs z y
    have hexp_M : Real.exp (M * s) ≤ Real.exp M :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hM hs1)
    have hexp_lam : 1 ≤ Real.exp (lam_tilde * s) := Real.one_le_exp (mul_pos hlam_pos hs).le
    rw [abs_mul]
    calc |v z| * |dysonKernel v s z y|
        ≤ (C₁ * |v z| * p0 s (z - y)) * 1 := by
          rw [mul_one, show C₁ * |v z| * p0 s (z - y) = |v z| * (C₁ * p0 s (z - y)) by ring]
          exact mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hexp_M hp0_nn))
            (abs_nonneg _)
      _ ≤ (C₁ * |v z| * p0 s (z - y)) * Real.exp (lam_tilde * s) := by gcongr
      _ ≤ max C₁ C₂ * |v z| * p0 s (z - y) * Real.exp (lam_tilde * s) := by
          gcongr; exact le_max_left _ _
  · push Not at hs1
    by_cases hvz : v z = 0
    · simp only [hvz, zero_mul, abs_zero, mul_zero, le_refl]
    · have hz : ‖z‖ ≤ R := (mem_ball_zero_iff.mp (hv_supp (subset_tsupport v hvz))).le
      have h1 := one_le_mul_p0_mul_exp (d := d) hdelta hs1.le hz hy
      have hgap_pos : 0 < spectralGap hv_cont hv_supp := spectralGap_pos hv_cont hv_supp hpos
      have hk_bd : |dysonKernel v s z y| ≤ (C_β + B ^ 2) * Real.exp (lam₀ * s) := by
        rw [show dysonKernel v s z y = dysonBeta hv_cont hv_supp hpos s z y +
            Real.exp (lam₀ * s) * groundState hv_cont hv_supp hpos z *
              groundState hv_cont hv_supp hpos y by rw [dysonBeta_def]; ring]
        have hbeta_bd : |dysonBeta hv_cont hv_supp hpos s z y| ≤ C_β * Real.exp (lam₀ * s) :=
          (hbeta hs1.le z y).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith)) hC_β.le)
        have hψ_bd : |Real.exp (lam₀ * s) * groundState hv_cont hv_supp hpos z *
            groundState hv_cont hv_supp hpos y| ≤ B ^ 2 * Real.exp (lam₀ * s) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (lam₀ * s) * |groundState hv_cont hv_supp hpos z| *
                |groundState hv_cont hv_supp hpos y|
              ≤ Real.exp (lam₀ * s) * B * B := by gcongr; exacts [hψB z, hψB y]
            _ = B ^ 2 * Real.exp (lam₀ * s) := by ring
        exact (abs_add_le _ _).trans (by linarith)
      rw [abs_mul]
      calc |v z| * |dysonKernel v s z y|
          ≤ (|v z| * ((C_β + B ^ 2) * Real.exp (lam₀ * s))) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hk_bd (abs_nonneg _)
        _ ≤ (|v z| * ((C_β + B ^ 2) * Real.exp (lam₀ * s))) *
              (K * p0 s (z - y) * Real.exp (delta * s)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C₂ * |v z| * p0 s (z - y) * Real.exp (lam_tilde * s) := by
            rw [show lam_tilde * s = lam₀ * s + delta * s by dsimp [delta]; ring,
              Real.exp_add]; dsimp [C₂]; ring
        _ ≤ max C₁ C₂ * |v z| * p0 s (z - y) * Real.exp (lam_tilde * s) := by
            gcongr; exact le_max_right _ _

end SpectralRemainderBounds

/-! ### 2. Duhamel–Helmholtz Decomposition and Cone Estimates -/

section InteriorLimitHelpers

variable {d : ℕ}

private lemma measurable_p0_pair : Measurable fun q : ℝ × Space d ↦ p0 q.1 q.2 := by
  rw [show (fun q : ℝ × Space d ↦ p0 q.1 q.2) =
      fun q ↦ (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖q.2‖ ^ 2 / (2 * q.1)) by
    ext q; exact p0_eq q.1 q.2]
  fun_prop

private lemma ae_Ioo_of_Ioc {t : ℝ} :
    ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), s ∈ Set.Ioo 0 t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hs1 hs2
  exact ⟨hs2.1, lt_of_le_of_ne hs2.2 fun h ↦ hs1 (Set.mem_singleton_iff.mpr h)⟩

private lemma integrable_abs_v_mul_helmholtzKernel {v : Space d → ℝ} {M mu : ℝ}
    (_hM : 0 ≤ M) (hmu : 0 < mu) (hv_cont : Continuous v) (hvM : ∀ z, |v z| ≤ M) (x : Space d) :
    Integrable (fun z ↦ |v z| * helmholtzKernel mu (x - z)) volume :=
  (((integrable_helmholtzKernel hmu).comp_sub_left x).const_mul M).mono'
    (hv_cont.abs.measurable.aestronglyMeasurable.mul
      ((measurable_helmholtzKernel mu).comp (measurable_const.sub measurable_id)
        |>.aestronglyMeasurable))
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (helmholtzKernel_nonneg mu _)]
      exact mul_le_mul_of_nonneg_right (hvM z) (helmholtzKernel_nonneg mu _))

private lemma integrable_p0_sub_mul_on_Ioc {t C : ℝ} (_hC : 0 ≤ C) {x : Space d}
    {f : ℝ × Space d → ℝ}
    (hf_aesm : AEStronglyMeasurable f ((volume.restrict (Set.Ioc 0 t)).prod volume))
    (hf_bd : ∀ s ∈ Set.Ioo 0 t, ∀ z, ‖f (s, z)‖ ≤ C) :
    Integrable (fun q : ℝ × Space d ↦ p0 (t - q.1) (x - q.2) * f q)
      ((volume.restrict (Set.Ioc 0 t)).prod volume) := by
  have hp_meas : Measurable fun q : ℝ × Space d ↦ p0 (t - q.1) (x - q.2) :=
    measurable_p0_pair.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd))
  have haesm : AEStronglyMeasurable (fun q : ℝ × Space d ↦ p0 (t - q.1) (x - q.2) * f q)
      ((volume.restrict (Set.Ioc 0 t)).prod volume) :=
    hp_meas.aestronglyMeasurable.mul hf_aesm
  rw [integrable_prod_iff haesm]
  refine ⟨?_, (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono'
      haesm.norm.integral_prod_right' ?_⟩
  · filter_upwards [ae_Ioo_of_Ioc, haesm.prodMk_left] with s hs hs_m
    have hts : 0 < t - s := sub_pos.mpr hs.2
    refine ((TauCeti.integrable_heatKernel (half_pos hts)).comp_sub_left x |>.const_mul C).mono'
      hs_m (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos hts _), mul_comm C]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm ▸ hf_bd s hs z) (p0_pos hts _).le
  · filter_upwards [ae_Ioo_of_Ioc] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hp0 : Integrable (fun z ↦ p0 (t - s) (x - z)) volume :=
      (TauCeti.integrable_heatKernel (half_pos hts)).comp_sub_left x
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc ∫ z, ‖p0 (t - s) (x - z) * f (s, z)‖
        ≤ ∫ z, C * p0 (t - s) (x - z) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hp0.const_mul C)
            (ae_of_all _ fun z ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos hts _), mul_comm C]
          exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm ▸ hf_bd s hs z)
            (p0_pos hts _).le
      _ = C := by
          rw [integral_const_mul, integral_sub_left_eq_self (μ := volume) (p0 (t - s)) x,
            integral_p0 hts, mul_one]

private lemma integrable_p0_mul_p0_Ioc {t : ℝ} (_ht : 0 < t) (x y : Space d) :
    Integrable (fun q : ℝ × Space d ↦ p0 (t - q.1) (x - q.2) * p0 q.1 (q.2 - y))
      ((volume.restrict (Set.Ioc 0 t)).prod volume) := by
  have hm : Measurable fun q : ℝ × Space d ↦ p0 (t - q.1) (x - q.2) * p0 q.1 (q.2 - y) :=
    (measurable_p0_pair.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd))).mul
      (measurable_p0_pair.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const)))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨?_, (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := p0 t (x - y))).mono'
    hm.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
  · filter_upwards [ae_Ioo_of_Ioc] with s hs
    exact integrable_p0_mul_p0_add (sub_pos.mpr hs.2) hs.1 x y
  · filter_upwards [ae_Ioo_of_Ioc] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnn : ∀ z, ‖p0 (t - s) (x - z) * p0 s (z - y)‖ = p0 (t - s) (x - z) * p0 s (z - y) :=
      fun z ↦ Real.norm_of_nonneg (mul_nonneg (p0_pos (sub_pos.mpr hs.2) _).le (p0_pos hs.1 _).le)
    simp_rw [hnn]
    rw [integral_p0_mul_p0_add (sub_pos.mpr hs.2) hs.1, sub_add_cancel]

private lemma dysonBeta_eq_interior_decomp [NeZero d] {v : Space d → ℝ} {R M R₀ B mu : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (hR₀ : 0 ≤ R₀) (hR₀R : R₀ < R)
    (hM : 0 ≤ M) (hv_supp₀ : ∀ z, R₀ < ‖z‖ → v z = 0) (hvM : ∀ z, |v z| ≤ M)
    (hB : 0 ≤ B) (hψB : ∀ z, |groundState hv_cont hv_supp hpos z| ≤ B)
    (hmu_pos : 0 < mu) (hmu_le : mu ≤ principalEigenvalue hv_cont hv_supp)
    (hmu_gap : principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp ≤ mu)
    {C_β : ℝ} (hC_β : 0 < C_β)
    (hbeta : ∀ {s : ℝ}, 1 ≤ s → ∀ z y, |dysonBeta hv_cont hv_supp hpos s z y| ≤
      C_β * Real.exp ((principalEigenvalue hv_cont hv_supp -
        spectralGap hv_cont hv_supp) * s))
    {t : ℝ} (ht : 1 ≤ t) {x y : Space d} (hx : 2 * R + 1 ≤ ‖x‖) :
    |dysonBeta hv_cont hv_supp hpos t x y| ≤
      (1 + M * Real.exp M) * p0 t (x - y) +
        (max (Real.exp (principalEigenvalue hv_cont hv_supp) * B ^ 2) C_β + B ^ 2) *
          Real.exp (mu * t) * ∫ z, |v z| * helmholtzKernel mu (x - z) := by
  let lam₀ := principalEigenvalue hv_cont hv_supp
  let gap := spectralGap hv_cont hv_supp
  let ψ := groundState hv_cont hv_supp hpos
  let C_exp : ℝ := max (Real.exp lam₀ * B ^ 2) C_β
  have hC_exp : 0 < C_exp := lt_max_of_lt_right hC_β
  have hlam₀_pos : 0 < lam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hxz_ne : ∀ z, v z ≠ 0 → x - z ≠ 0 := fun z hvz ↦ by
    have hz : ‖z‖ ≤ R₀ := by by_contra! hlt; exact hvz (hv_supp₀ z hlt)
    exact norm_pos_iff.mp (by linarith [norm_sub_norm_le x z])
  let K_le : Space d → ℝ := fun z ↦ ∫ u in Set.Ioc 0 t, Real.exp (-lam₀ * u) * p0 u (x - z)
  let K_gt : Space d → ℝ := fun z ↦ ∫ u in Set.Ioi t, Real.exp (-lam₀ * u) * p0 u (x - z)
  have hKer_meas : Measurable fun q : ℝ × Space d ↦ Real.exp (-lam₀ * q.1) * p0 q.1 (x - q.2) :=
    ((measurable_fst.const_mul (-lam₀)).exp).mul
      (measurable_p0_pair.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd)))
  have hψ_meas : Measurable ψ := (continuous_groundState hv_cont hv_supp hpos).measurable
  have hK_sub_int : ∀ {S : Set ℝ} (hS_m : MeasurableSet S) (hS : S ⊆ Set.Ioi 0),
      Integrable (fun z ↦ (∫ u in S, Real.exp (-lam₀ * u) * p0 u (x - z)) * (v z * ψ z))
        volume := by
    intro S hS_m hS
    refine (((integrable_helmholtzKernel hlam₀_pos).comp_sub_left x).const_mul (M * B)).mono'
      ((hKer_meas.stronglyMeasurable.integral_prod_left
        (μ := volume.restrict S)).measurable.mul (hv_cont.measurable.mul hψ_meas)
        |>.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    by_cases hvz : v z = 0
    · simp only [hvz, zero_mul, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hM hB) (helmholtzKernel_nonneg lam₀ _)
    · have hint := integrableOn_exp_neg_mul_p0 (d := d) hlam₀_pos (hxz_ne z hvz)
      have hnn : 0 ≤ ∫ u in S, Real.exp (-lam₀ * u) * p0 u (x - z) :=
        setIntegral_nonneg hS_m fun u hu ↦ mul_nonneg (Real.exp_pos _).le (p0_pos (hS hu) _).le
      have hle : (∫ u in S, Real.exp (-lam₀ * u) * p0 u (x - z)) ≤
          helmholtzKernel lam₀ (x - z) := by
        rw [helmholtzKernel_of_pos hlam₀_pos]
        exact setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
          mul_nonneg (Real.exp_pos _).le (p0_pos hu _).le) hS.eventuallySubset
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnn]
      calc _ ≤ helmholtzKernel lam₀ (x - z) * (M * B) :=
            mul_le_mul hle (mul_le_mul (hvM z) (hψB z) (abs_nonneg _) hM)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (helmholtzKernel_nonneg lam₀ _)
        _ = M * B * helmholtzKernel lam₀ (x - z) := by ring
  let ν : Measure (ℝ × Space d) := (volume.restrict (Set.Ioc 0 t)).prod volume
  let f_p : ℝ × Space d → ℝ := fun q ↦ v q.2 * dysonKernel v q.1 q.2 y
  let f_ψ : ℝ × Space d → ℝ := fun q ↦ v q.2 * (Real.exp (lam₀ * q.1) * ψ q.2 * ψ y)
  let S_1 : Set (ℝ × Space d) := Prod.fst ⁻¹' Set.Ioc (0 : ℝ) 1
  have hS_1 : MeasurableSet S_1 := measurableSet_Ioc.preimage measurable_fst
  let H_p : ℝ × Space d → ℝ := fun q ↦ p0 (t - q.1) (x - q.2) * f_p q
  let H_ψ : ℝ × Space d → ℝ := fun q ↦ p0 (t - q.1) (x - q.2) * f_ψ q
  let H_Fp : ℝ × Space d → ℝ := S_1.indicator H_p
  let H_Gb : ℝ × Space d → ℝ := fun q ↦ H_p q - H_ψ q - H_Fp q
  have hq_pos : ∀ᵐ q ∂ν, 0 < q.1 := (Measure.quasiMeasurePreserving_fst.ae ae_Ioo_of_Ioc).mono
    fun _ h ↦ h.1
  have hH_p_aesm : AEStronglyMeasurable H_p ν :=
    (measurable_p0_pair.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd))).aestronglyMeasurable.mul
      ((hv_cont.measurable.comp measurable_snd).aestronglyMeasurable.mul
        (aestronglyMeasurable_dysonKernel_of_pos hv_cont.measurable (f := fun q : ℝ × Space d ↦
          (q.1, q.2, y)) (by fun_prop) hq_pos))
  have hH_p_int : Integrable H_p ν := by
    refine ((integrable_p0_mul_p0_Ioc ht_pos x y).const_mul (M * Real.exp (M * t))).mono'
      hH_p_aesm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_Ioo_of_Ioc] with q hq
    have hts : 0 < t - q.1 := sub_pos.mpr hq.2
    dsimp only [H_p, f_p]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos hts _)]
    have h1 : |v q.2| * |dysonKernel v q.1 q.2 y| ≤ M * (Real.exp (M * t) * p0 q.1 (q.2 - y)) :=
      mul_le_mul (hvM q.2) ((abs_dysonKernel_le_exp_mul_p0 hv_cont.measurable hM hvM hq.1 q.2 y
        ).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hq.2.le hM)) (p0_pos hq.1 _).le)) (abs_nonneg _) hM
    exact (mul_le_mul_of_nonneg_left h1 (p0_pos hts _).le).trans_eq (by ring)
  have hH_ψ_int : Integrable H_ψ ν := by
    refine integrable_p0_sub_mul_on_Ioc (C := M * (Real.exp (lam₀ * t) * B * B)) (by positivity)
      ((hv_cont.measurable.comp measurable_snd).mul
        ((((measurable_fst.const_mul lam₀).exp).mul (hψ_meas.comp measurable_snd)).mul
          measurable_const)).aestronglyMeasurable fun s hs z ↦ ?_
    dsimp only [f_ψ]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (lam₀ * s) ≤ Real.exp (lam₀ * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hlam₀_pos.le)
    gcongr; exacts [hvM z, hψB z, hψB y]
  have hH_Fp_int : Integrable H_Fp ν := hH_p_int.indicator hS_1
  have hH_Gb_int : Integrable H_Gb ν := (hH_p_int.sub hH_ψ_int).sub hH_Fp_int
  have hp_eq : dysonKernel v t x y - p0 t (x - y) = ∫ q, H_p q ∂ν := by
    rw [dysonKernel_eq_p0_add_duhamel hv_cont.measurable hM hvM ht_pos x y,
      intervalIntegral.integral_of_le ht_pos.le, integral_prod _ hH_p_int]
    have heq : (∫ s in Set.Ioc 0 t, ∫ z, p0 (t - s) (x - z) * v z * dysonKernel v s z y) =
        ∫ s in Set.Ioc 0 t, ∫ z, H_p (s, z) := setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [H_p, f_p]; ring)
    linarith [heq]
  have hψ_split : Real.exp (lam₀ * t) * ψ x * ψ y =
      ∫ q, H_ψ q ∂ν + Real.exp (lam₀ * t) * ψ y * ∫ z, K_gt z * (v z * ψ z) := by
    have hconv : ψ x = ∫ z, (K_le z + K_gt z) * (v z * ψ z) := by
      have h1 := groundState_eq_helmholtzConv hv_cont hv_supp hpos x
      rw [helmholtzConv_def] at h1
      dsimp only [ψ]; rw [h1]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hvz : v z = 0
      · simp [hvz]
      · have hint := integrableOn_exp_neg_mul_p0 (d := d) hlam₀_pos (hxz_ne z hvz)
        dsimp only
        rw [show principalEigenvalue hv_cont hv_supp = lam₀ from rfl,
          helmholtzKernel_of_pos hlam₀_pos, ← Set.Ioc_union_Ioi_eq_Ioi ht_pos.le,
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi ht_pos.le))]
    have hK_le_sub : ∀ z, K_le z =
        ∫ s in Set.Ioc 0 t, Real.exp (-lam₀ * (t - s)) * p0 (t - s) (x - z) := fun z ↦ by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u ↦ Real.exp (-lam₀ * u) * p0 u (x - z)) t (a := 0) (b := t)
      rw [sub_self, sub_zero] at hsub
      rw [show K_le z = ∫ u in (0 : ℝ)..t, Real.exp (-lam₀ * u) * p0 u (x - z) from
          (intervalIntegral.integral_of_le ht_pos.le).symm,
        ← hsub, intervalIntegral.integral_of_le ht_pos.le]
    have hFub_ψ : (∫ q, H_ψ q ∂ν) = Real.exp (lam₀ * t) * ψ y * ∫ z, K_le z * (v z * ψ z) := by
      rw [integral_prod_symm _ hH_ψ_int, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [hK_le_sub z, show Real.exp (lam₀ * t) * ψ y * ((∫ s in Set.Ioc 0 t,
          Real.exp (-lam₀ * (t - s)) * p0 (t - s) (x - z)) * (v z * ψ z)) =
          (Real.exp (lam₀ * t) * ψ y * (v z * ψ z)) *
            ∫ s in Set.Ioc 0 t, Real.exp (-lam₀ * (t - s)) * p0 (t - s) (x - z) by ring,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      have hexp : Real.exp (lam₀ * t) * Real.exp (-lam₀ * (t - s)) = Real.exp (lam₀ * s) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [H_ψ, f_ψ]
      linear_combination (p0 (t - s) (x - z) * v z * ψ z * ψ y) * hexp.symm
    have hadd : (∫ z, (K_le z + K_gt z) * (v z * ψ z)) =
        (∫ z, K_le z * (v z * ψ z)) + ∫ z, K_gt z * (v z * ψ z) := by
      simp_rw [add_mul]
      exact integral_add (hK_sub_int measurableSet_Ioc Set.Ioc_subset_Ioi_self)
        (hK_sub_int measurableSet_Ioi (Set.Ioi_subset_Ioi ht_pos.le))
    rw [hconv, hadd, hFub_ψ]; ring
  have hbeta_repr : dysonBeta hv_cont hv_supp hpos t x y =
      p0 t (x - y) + ∫ q, H_Fp q ∂ν + ∫ q, H_Gb q ∂ν -
        Real.exp (lam₀ * t) * ψ y * ∫ z, K_gt z * (v z * ψ z) := by
    have hsum_int : (∫ q, H_p q ∂ν) - ∫ q, H_ψ q ∂ν = ∫ q, H_Fp q ∂ν + ∫ q, H_Gb q ∂ν := by
      rw [← integral_sub hH_p_int hH_ψ_int, ← integral_add hH_Fp_int hH_Gb_int]
      congr 1 with q; dsimp only [H_Gb]; ring
    rw [dysonBeta_def]
    change dysonKernel v t x y - Real.exp (lam₀ * t) * ψ x * ψ y = _
    linarith [hp_eq, hψ_split, hsum_int]
  have hFp_bd : |∫ q, H_Fp q ∂ν| ≤ (M * Real.exp M) * p0 t (x - y) := by
    let D_1 : ℝ × Space d → ℝ := S_1.indicator fun q ↦
      (M * Real.exp M) * (p0 (t - q.1) (x - q.2) * p0 q.1 (q.2 - y))
    have hD_int : Integrable D_1 ν :=
      ((integrable_p0_mul_p0_Ioc ht_pos x y).const_mul (M * Real.exp M)).indicator hS_1
    have hnorm_le : ∀ᵐ q ∂ν, ‖H_Fp q‖ ≤ D_1 q := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_Ioo_of_Ioc] with q hq
      dsimp only [H_Fp, D_1]
      by_cases hq1 : q ∈ S_1
      · rw [Set.indicator_of_mem hq1, Set.indicator_of_mem hq1]
        have hts : 0 < t - q.1 := sub_pos.mpr hq.2
        dsimp only [H_p, f_p]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos hts _)]
        have h1 : |v q.2| * |dysonKernel v q.1 q.2 y| ≤ M * (Real.exp M * p0 q.1 (q.2 - y)) :=
          mul_le_mul (hvM q.2) ((abs_dysonKernel_le_exp_mul_p0 hv_cont.measurable hM hvM hq.1
            q.2 y).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (mul_le_of_le_one_right hM (Set.mem_preimage.mp hq1).2)) (p0_pos hq.1 _).le))
            (abs_nonneg _) hM
        exact (mul_le_mul_of_nonneg_left h1 (p0_pos hts _).le).trans_eq (by ring)
      · rw [Set.indicator_of_notMem hq1, Set.indicator_of_notMem hq1, norm_zero]
    have hD_eval : ∫ q, D_1 q ∂ν = (M * Real.exp M) * p0 t (x - y) := by
      rw [integral_prod _ hD_int]
      have hae_s : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), (∫ z, D_1 (s, z)) =
          (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (M * Real.exp M) * p0 t (x - y)) s := by
        filter_upwards [ae_Ioo_of_Ioc] with s hs
        by_cases hs1 : s ∈ Set.Ioc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hs1, show (fun z ↦ D_1 (s, z)) =
              fun z ↦ (M * Real.exp M) * (p0 (t - s) (x - z) * p0 s (z - y)) from
              funext fun z ↦ Set.indicator_of_mem (show (s, z) ∈ S_1 from hs1) _,
            integral_const_mul, integral_p0_mul_p0_add (sub_pos.mpr hs.2) hs.1, sub_add_cancel]
        · rw [Set.indicator_of_notMem hs1, show (fun z ↦ D_1 (s, z)) = fun _ ↦ 0 from
              funext fun z ↦ Set.indicator_of_notMem (show (s, z) ∉ S_1 from hs1) _,
            integral_zero]
      rw [integral_congr_ae hae_s, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right ht), setIntegral_const,
        smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one,
        one_mul]
    exact (norm_integral_le_of_norm_le hD_int hnorm_le).trans_eq hD_eval
  have hv_helm_int := integrable_abs_v_mul_helmholtzKernel hM hmu_pos hv_cont hvM x
  have hGb_bd : |∫ q, H_Gb q ∂ν| ≤ C_exp * Real.exp (mu * t) *
      ∫ z, |v z| * helmholtzKernel mu (x - z) := by
    let g_2 : ℝ × Space d → ℝ := fun q ↦
      C_exp * Real.exp (mu * t) * Real.exp (-mu * (t - q.1)) * |v q.2|
    let D_2 : ℝ × Space d → ℝ := fun q ↦ p0 (t - q.1) (x - q.2) * g_2 q
    have hD2_int : Integrable D_2 ν := by
      refine integrable_p0_sub_mul_on_Ioc (C := C_exp * Real.exp (mu * t) * M) (by positivity)
        ((((measurable_const.mul ((measurable_const.sub measurable_fst).const_mul (-mu)).exp)).mul
          (hv_cont.abs.measurable.comp measurable_snd))).aestronglyMeasurable fun s hs z ↦ ?_
      dsimp only [g_2]
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp1 : Real.exp (-mu * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmu_pos.le) (sub_pos.mpr hs.2).le)
      calc C_exp * Real.exp (mu * t) * Real.exp (-mu * (t - s)) * |v z|
          ≤ C_exp * Real.exp (mu * t) * 1 * M := by gcongr; exact hvM z
        _ = C_exp * Real.exp (mu * t) * M := by ring
    have hnorm_le : ∀ᵐ q ∂ν, ‖H_Gb q‖ ≤ D_2 q := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_Ioo_of_Ioc] with q hq
      have hts : 0 < t - q.1 := sub_pos.mpr hq.2
      have hexp_eq : Real.exp (mu * t) * Real.exp (-mu * (t - q.1)) = Real.exp (mu * q.1) := by
        rw [← Real.exp_add]; congr 1; ring
      have hgb_le : |H_Gb q| ≤
          p0 (t - q.1) (x - q.2) * (C_exp * Real.exp (mu * q.1) * |v q.2|) := by
        by_cases hq1 : q ∈ S_1
        · rw [show H_Gb q = -H_ψ q by dsimp only [H_Gb, H_Fp]; rw [Set.indicator_of_mem hq1]; ring,
            abs_neg]
          dsimp only [H_ψ, f_ψ]
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (p0_pos hts _),
            abs_of_pos (Real.exp_pos _)]
          have hexp_lam : Real.exp (lam₀ * q.1) ≤ Real.exp lam₀ :=
            Real.exp_le_exp.mpr (mul_le_of_le_one_right hlam₀_pos.le (Set.mem_preimage.mp hq1).2)
          have hexp_mu : 1 ≤ Real.exp (mu * q.1) := Real.one_le_exp (mul_pos hmu_pos hq.1).le
          refine mul_le_mul_of_nonneg_left ?_ (p0_pos hts _).le
          calc |v q.2| * (Real.exp (lam₀ * q.1) * |ψ q.2| * |ψ y|)
              ≤ |v q.2| * (Real.exp lam₀ * B * B) := by gcongr; exacts [hψB q.2, hψB y]
            _ = (Real.exp lam₀ * B ^ 2) * 1 * |v q.2| := by ring
            _ ≤ C_exp * Real.exp (mu * q.1) * |v q.2| := by gcongr; exact le_max_left _ _
        · have hq1_ge : 1 ≤ q.1 := not_lt.mp fun hlt ↦ hq1 (⟨hq.1, hlt.le⟩ : q.1 ∈ Set.Ioc 0 1)
          rw [show H_Gb q = p0 (t - q.1) (x - q.2) *
              (v q.2 * dysonBeta hv_cont hv_supp hpos q.1 q.2 y) by
              dsimp only [H_Gb, H_Fp, H_p, H_ψ, f_p, f_ψ]
              rw [Set.indicator_of_notMem hq1, dysonBeta_def]; ring,
            abs_mul, abs_mul, abs_of_pos (p0_pos hts _)]
          have hb := hbeta hq1_ge q.2 y
          have hexp_mu : Real.exp ((lam₀ - gap) * q.1) ≤ Real.exp (mu * q.1) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmu_gap hq.1.le)
          refine mul_le_mul_of_nonneg_left ?_ (p0_pos hts _).le
          calc |v q.2| * |dysonBeta hv_cont hv_supp hpos q.1 q.2 y|
              ≤ |v q.2| * (C_β * Real.exp ((lam₀ - gap) * q.1)) := by gcongr
            _ ≤ |v q.2| * (C_exp * Real.exp (mu * q.1)) := by gcongr; exact le_max_right _ _
            _ = C_exp * Real.exp (mu * q.1) * |v q.2| := by ring
      rw [Real.norm_eq_abs]
      exact hgb_le.trans_eq (by dsimp only [D_2, g_2]; rw [← hexp_eq]; ring)
    have hD2_eval : ∫ q, D_2 q ∂ν ≤ C_exp * Real.exp (mu * t) *
        ∫ z, |v z| * helmholtzKernel mu (x - z) := by
      rw [integral_prod_symm _ hD2_int, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ setIntegral_nonneg measurableSet_Ioc
        fun s hs ↦ by dsimp only [D_2, g_2]; rw [p0_eq]; exact mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)) _)
          (Real.exp_pos _).le) (by positivity)) (hv_helm_int.const_mul _)
        (ae_of_all _ fun z ↦ ?_)
      have hrew : (∫ s in Set.Ioc 0 t, D_2 (s, z)) = (C_exp * Real.exp (mu * t) * |v z|) *
          ∫ s in Set.Ioc 0 t, Real.exp (-mu * (t - s)) * p0 (t - s) (x - z) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by dsimp only [D_2, g_2]; ring
      dsimp only
      rw [hrew, ← intervalIntegral.integral_of_le ht_pos.le,
        (intervalIntegral.integral_comp_sub_left
          (fun r ↦ Real.exp (-mu * r) * p0 r (x - z)) t).trans (by rw [sub_self, sub_zero])]
      by_cases hvz : v z = 0
      · simp [hvz]
      · have hle := intervalIntegral_exp_neg_mul_p0_le_helmholtzKernel (d := d) hmu_pos
          ht_pos.le (hxz_ne z hvz)
        calc (C_exp * Real.exp (mu * t) * |v z|) *
              ∫ r in (0 : ℝ)..t, Real.exp (-mu * r) * p0 r (x - z)
            ≤ (C_exp * Real.exp (mu * t) * |v z|) * helmholtzKernel mu (x - z) := by gcongr
          _ = C_exp * Real.exp (mu * t) * (|v z| * helmholtzKernel mu (x - z)) := by ring
    exact (norm_integral_le_of_norm_le hD2_int hnorm_le).trans hD2_eval
  have hKgt_bd : |Real.exp (lam₀ * t) * ψ y * ∫ z, K_gt z * (v z * ψ z)| ≤
      B ^ 2 * Real.exp (mu * t) * ∫ z, |v z| * helmholtzKernel mu (x - z) := by
    rw [show Real.exp (lam₀ * t) * ψ y * ∫ z, K_gt z * (v z * ψ z) =
        ψ y * ∫ z, (Real.exp (lam₀ * t) * K_gt z) * (v z * ψ z) by
      rw [mul_comm (Real.exp (lam₀ * t)), mul_assoc, ← integral_const_mul]
      refine congrArg (ψ y * ·) (integral_congr_ae (ae_of_all _ fun z ↦ by ring)), abs_mul]
    have hzk : ∫ z, ‖(Real.exp (lam₀ * t) * K_gt z) * (v z * ψ z)‖ ≤
        B * Real.exp (mu * t) * ∫ z, |v z| * helmholtzKernel mu (x - z) := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hv_helm_int.const_mul _) (ae_of_all _ fun z ↦ ?_)
      by_cases hvz : v z = 0
      · simp [hvz]
      · have hint_mu : IntegrableOn (fun u ↦ Real.exp (-mu * u) * p0 u (x - z)) (Set.Ioi t) :=
          (integrableOn_exp_neg_mul_p0 (d := d) hmu_pos (hxz_ne z hvz)).mono_set
            (Set.Ioi_subset_Ioi ht_pos.le)
        have hint_lam : IntegrableOn (fun u ↦ Real.exp (-lam₀ * u) * p0 u (x - z)) (Set.Ioi t) :=
          (integrableOn_exp_neg_mul_p0 (d := d) hlam₀_pos (hxz_ne z hvz)).mono_set
            (Set.Ioi_subset_Ioi ht_pos.le)
        have hKgt_nn : 0 ≤ K_gt z := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
          mul_nonneg (Real.exp_pos _).le (p0_pos (ht_pos.trans hu) _).le
        have hKgt_le : Real.exp (lam₀ * t) * K_gt z ≤
            Real.exp (mu * t) * helmholtzKernel mu (x - z) := by
          dsimp only [K_gt]; rw [← integral_const_mul]
          calc ∫ u in Set.Ioi t, Real.exp (lam₀ * t) * (Real.exp (-lam₀ * u) * p0 u (x - z))
              ≤ ∫ u in Set.Ioi t, Real.exp (mu * t) * (Real.exp (-mu * u) * p0 u (x - z)) := by
                refine setIntegral_mono_on (hint_lam.const_mul _) (hint_mu.const_mul _)
                  measurableSet_Ioi fun u hu ↦ ?_
                rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
                refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
                  (p0_pos (ht_pos.trans hu) _).le
                have hu' : t < u := hu; nlinarith
            _ = Real.exp (mu * t) * ∫ u in Set.Ioi t, Real.exp (-mu * u) * p0 u (x - z) :=
                integral_const_mul _ _
            _ ≤ Real.exp (mu * t) * helmholtzKernel mu (x - z) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                rw [helmholtzKernel_of_pos hmu_pos]
                exact setIntegral_mono_set
                  (integrableOn_exp_neg_mul_p0 (d := d) hmu_pos (hxz_ne z hvz))
                  (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
                    mul_nonneg (Real.exp_pos _).le (p0_pos hu _).le)
                  (Set.Ioi_subset_Ioi ht_pos.le).eventuallySubset
        have h_nn : 0 ≤ Real.exp (mu * t) * helmholtzKernel mu (x - z) :=
          mul_nonneg (Real.exp_pos _).le (helmholtzKernel_nonneg _ _)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg hKgt_nn]
        calc Real.exp (lam₀ * t) * K_gt z * (|v z| * |ψ z|)
            ≤ (Real.exp (mu * t) * helmholtzKernel mu (x - z)) * (|v z| * B) := by
              gcongr; exact hψB z
          _ = B * Real.exp (mu * t) * (|v z| * helmholtzKernel mu (x - z)) := by ring
    have hint_n : |∫ z, (Real.exp (lam₀ * t) * K_gt z) * (v z * ψ z)| ≤
        ∫ z, ‖(Real.exp (lam₀ * t) * K_gt z) * (v z * ψ z)‖ :=
      (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    calc |ψ y| * |∫ z, (Real.exp (lam₀ * t) * K_gt z) * (v z * ψ z)|
        ≤ B * (B * Real.exp (mu * t) * ∫ z, |v z| * helmholtzKernel mu (x - z)) :=
          mul_le_mul (hψB y) (hint_n.trans hzk) (abs_nonneg _) hB
      _ = B ^ 2 * Real.exp (mu * t) * ∫ z, |v z| * helmholtzKernel mu (x - z) := by ring
  rw [hbeta_repr]
  have htri : |p0 t (x - y) + ∫ q, H_Fp q ∂ν + ∫ q, H_Gb q ∂ν -
      Real.exp (lam₀ * t) * ψ y * ∫ z, K_gt z * (v z * ψ z)| ≤
      |p0 t (x - y)| + |∫ q, H_Fp q ∂ν| + |∫ q, H_Gb q ∂ν| +
        |Real.exp (lam₀ * t) * ψ y * ∫ z, K_gt z * (v z * ψ z)| :=
    (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  calc _ ≤ |p0 t (x - y)| + |∫ q, H_Fp q ∂ν| + |∫ q, H_Gb q ∂ν| +
          |Real.exp (lam₀ * t) * ψ y * ∫ z, K_gt z * (v z * ψ z)| := htri
    _ ≤ p0 t (x - y) + (M * Real.exp M) * p0 t (x - y) +
          C_exp * Real.exp (mu * t) * (∫ z, |v z| * helmholtzKernel mu (x - z)) +
          B ^ 2 * Real.exp (mu * t) * (∫ z, |v z| * helmholtzKernel mu (x - z)) := by
        rw [abs_of_pos (p0_pos ht_pos _)]
        exact add_le_add (add_le_add (add_le_add le_rfl hFp_bd) hGb_bd) hKgt_bd
    _ = _ := by ring

private lemma p0_le_interiorCone [NeZero d] {lam₀ eps r_max : ℝ}
    (hlam : 0 < lam₀) (heps : 0 < eps) (heps_le : eps ≤ Real.sqrt (2 * lam₀)) (hr : 0 ≤ r_max) :
    ∃ C_p > 0, ∀ {t : ℝ} {x y : Space d}, 1 ≤ t → 1 ≤ ‖x‖ →
      (t, x) ∈ interiorCone lam₀ eps y → ‖y‖ ≤ r_max →
      p0 t (x - y) ≤ C_p * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
        Real.exp ((lam₀ - eps ^ 2 / 4) * t - Real.sqrt (2 * lam₀) * ‖x‖) := by
  let s : ℝ := Real.sqrt (2 * lam₀)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = 2 * lam₀ := Real.sq_sqrt (by positivity)
  let C_p : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (s * r_max) *
    (s + r_max) ^ (((d : ℝ) - 1) / 2) * ((Nat.factorial d : ℝ) / (eps ^ 2 / 4) ^ d)
  refine ⟨C_p, by positivity, fun {t} {x y} ht hx1 hcone hy ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
  have hpi : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
  have hxy_le : ‖x - y‖ ≤ (s - eps) * t := (div_le_iff₀ ht_pos).mp hcone.2
  have hdiff_ge : eps * t ≤ s * t - ‖x - y‖ := by linarith
  have hsq_ge : eps ^ 2 * t ^ 2 ≤ (‖x - y‖ - s * t) ^ 2 := by
    rw [← neg_sub (s * t) ‖x - y‖, neg_sq]
    calc eps ^ 2 * t ^ 2 = (eps * t) ^ 2 := by ring
      _ ≤ (s * t - ‖x - y‖) ^ 2 := sq_le_sq' (by linarith [mul_nonneg heps.le ht_pos.le]) hdiff_ge
  have hquad_le : -(‖x - y‖ - s * t) ^ 2 / (2 * t) ≤ -(eps ^ 2 / 2) * t := by
    have hdiv := div_le_div_of_nonneg_right hsq_ge (by positivity : 0 ≤ 2 * t)
    have h1 : eps ^ 2 * t ^ 2 / (2 * t) = (eps ^ 2 / 2) * t := by field_simp [ht_pos.ne']
    rw [neg_div]; linarith
  have hid : -‖x - y‖ ^ 2 / (2 * t) =
      -(‖x - y‖ - s * t) ^ 2 / (2 * t) + (lam₀ * t - s * ‖x - y‖) := by
    field_simp [ht_pos.ne']; ring_nf; rw [hsq]; ring
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
  have hx_bd : ‖x‖ ≤ (s + r_max) * t := by nlinarith [ht, hr, heps.le]
  have hexp_main : Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ≤
      Real.exp (s * r_max) * Real.exp ((lam₀ - eps ^ 2 / 2) * t - s * ‖x‖) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 : -s * ‖x - y‖ ≤ s * r_max - s * ‖x‖ := by nlinarith [hs.le]
    linarith [hid, hquad_le, h1]
  have hd1 : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    linarith
  have hd2 : ((d : ℝ) - 1) / 2 ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have htd := pow_le_factorial_div_pow_mul_exp (by positivity : 0 < eps ^ 2 / 4) ht_pos.le d
  have hrpow_x : (1 : ℝ) = ‖x‖ ^ ((1 - (d : ℝ)) / 2) * ‖x‖ ^ (((d : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hx_pos, show (1 - (d : ℝ)) / 2 + ((d : ℝ) - 1) / 2 = 0 by ring,
      Real.rpow_zero]
  have hx_pow_bd : ‖x‖ ^ (((d : ℝ) - 1) / 2) ≤ (s + r_max) ^ (((d : ℝ) - 1) / 2) *
      (((Nat.factorial d : ℝ) / (eps ^ 2 / 4) ^ d) * Real.exp ((eps ^ 2 / 4) * t)) := by
    calc ‖x‖ ^ (((d : ℝ) - 1) / 2) ≤ ((s + r_max) * t) ^ (((d : ℝ) - 1) / 2) :=
          Real.rpow_le_rpow hx_pos.le hx_bd hd1
      _ = (s + r_max) ^ (((d : ℝ) - 1) / 2) * t ^ (((d : ℝ) - 1) / 2) :=
          Real.mul_rpow (by positivity) ht_pos.le
      _ ≤ (s + r_max) ^ (((d : ℝ) - 1) / 2) * t ^ d := by
          gcongr; exact (Real.rpow_le_rpow_of_exponent_le ht hd2).trans_eq (Real.rpow_natCast t d)
      _ ≤ _ := by gcongr
  rw [p0_eq]
  calc (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * t))
      ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (Real.exp (s * r_max) * Real.exp ((lam₀ - eps ^ 2 / 2) * t - s * ‖x‖)) * 1 := by
        rw [mul_one]; exact mul_le_mul hpi hexp_main (Real.exp_pos _).le (by positivity)
    _ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (Real.exp (s * r_max) * Real.exp ((lam₀ - eps ^ 2 / 2) * t - s * ‖x‖)) *
          (‖x‖ ^ ((1 - (d : ℝ)) / 2) * ((s + r_max) ^ (((d : ℝ) - 1) / 2) *
            (((Nat.factorial d : ℝ) / (eps ^ 2 / 4) ^ d) * Real.exp ((eps ^ 2 / 4) * t)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (1 : ℝ) = ‖x‖ ^ ((1 - (d : ℝ)) / 2) * ‖x‖ ^ (((d : ℝ) - 1) / 2) := hrpow_x
          _ ≤ _ := mul_le_mul_of_nonneg_left hx_pow_bd (Real.rpow_pos_of_pos hx_pos _).le
    _ = C_p * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
          (Real.exp ((lam₀ - eps ^ 2 / 2) * t - s * ‖x‖) * Real.exp ((eps ^ 2 / 4) * t)) := by
        dsimp only [C_p]; ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

private lemma integral_abs_v_mul_helmholtzKernel_le [NeZero d] {v : Space d → ℝ} {R₀ M mu : ℝ}
    (hR₀ : 0 ≤ R₀) (hM : 0 ≤ M) (hmu : 0 < mu) (hv_cont : Continuous v)
    (hv_supp₀ : ∀ z, R₀ < ‖z‖ → v z = 0) (hvM : ∀ z, |v z| ≤ M) :
    ∃ C_h > 0, ∀ x : Space d, 2 * R₀ + 1 ≤ ‖x‖ →
      ∫ z, |v z| * helmholtzKernel mu (x - z) ≤
        C_h * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-Real.sqrt (2 * mu) * ‖x‖) := by
  obtain ⟨C_k, hC_k, hk_bd⟩ := exists_helmholtzKernel_le_of_norm_ge (d := d) hmu (by norm_num :
    (0 : ℝ) < 1 / 2)
  let B_ball : Set (Space d) := Metric.closedBall 0 R₀
  let C_h : ℝ := C_k * (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * Real.exp (Real.sqrt (2 * mu) * R₀) *
    max M 1 * (volume.real B_ball + 1)
  have hvol : 0 ≤ volume.real B_ball := ENNReal.toReal_nonneg
  refine ⟨C_h, by positivity, fun x hx ↦ ?_⟩
  have hnx : 0 < ‖x‖ := by linarith
  have hd_le : (1 - (d : ℝ)) / 2 ≤ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    linarith
  let A : ℝ := C_k * (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * Real.exp (Real.sqrt (2 * mu) * R₀) *
    max M 1 * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-Real.sqrt (2 * mu) * ‖x‖)
  have hint_ind : Integrable (B_ball.indicator fun _ ↦ A) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hpt : ∀ z, |v z| * helmholtzKernel mu (x - z) ≤ B_ball.indicator (fun _ ↦ A) z := fun z ↦ by
    by_cases hz : z ∈ B_ball
    · have hzR : ‖z‖ ≤ R₀ := by simpa [B_ball, Metric.mem_closedBall, dist_zero_right] using hz
      have hxz_ge_half_x : ‖x‖ / 2 ≤ ‖x - z‖ := by linarith [norm_sub_norm_le x z]
      have hk := hk_bd (x - z) (by linarith : 1 / 2 ≤ ‖x - z‖)
      have hrpow_le : ‖x - z‖ ^ ((1 - (d : ℝ)) / 2) ≤
          (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) := by
        refine (Real.rpow_le_rpow_of_nonpos (half_pos hnx) hxz_ge_half_x hd_le).trans_eq ?_
        rw [Real.div_rpow hnx.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
          show -((1 - (d : ℝ)) / 2) = ((d : ℝ) - 1) / 2 by ring, mul_comm]
      have hexp_le : Real.exp (-Real.sqrt (2 * mu) * ‖x - z‖) ≤
          Real.exp (Real.sqrt (2 * mu) * R₀) * Real.exp (-Real.sqrt (2 * mu) * ‖x‖) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have htri : ‖x‖ - R₀ ≤ ‖x - z‖ := by linarith [norm_sub_norm_le x z]
        nlinarith [Real.sqrt_nonneg (2 * mu)]
      rw [Set.indicator_of_mem hz]
      calc |v z| * helmholtzKernel mu (x - z)
          ≤ max M 1 * (C_k * (2 ^ (((d : ℝ) - 1) / 2) * ‖x‖ ^ ((1 - (d : ℝ)) / 2)) *
              (Real.exp (Real.sqrt (2 * mu) * R₀) * Real.exp (-Real.sqrt (2 * mu) * ‖x‖))) :=
            mul_le_mul ((hvM z).trans (le_max_left _ _))
              (hk.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hC_k.le) hexp_le
                (Real.exp_pos _).le (by positivity))) (helmholtzKernel_nonneg _ _) (by positivity)
        _ = A := by dsimp only [A]; ring
    · have hzR : R₀ < ‖z‖ := by simpa [B_ball, Metric.mem_closedBall, dist_zero_right] using hz
      rw [Set.indicator_of_notMem hz, hv_supp₀ z hzR, abs_zero, zero_mul]
  calc ∫ z, |v z| * helmholtzKernel mu (x - z)
      ≤ ∫ z, B_ball.indicator (fun _ ↦ A) z :=
        integral_mono (integrable_abs_v_mul_helmholtzKernel hM hmu hv_cont hvM x) hint_ind hpt
    _ = volume.real B_ball * A := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
    _ ≤ (volume.real B_ball + 1) * A :=
        mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [A]; positivity)
    _ = _ := by dsimp only [C_h, A]; ring

private lemma exp_mu_interiorCone_le {lam₀ eps₁ nu delta₂ delta t x_norm xy_norm R : ℝ}
    (hlam₀ : 0 < lam₀) (heps₁ : 0 < eps₁) (heps₁_half : eps₁ ≤ Real.sqrt (2 * lam₀) / 2)
    (hnu : 0 < nu) (hnu_lam : nu ≤ lam₀ / 2) (hnu_eps : nu ≤ Real.sqrt (2 * lam₀) * eps₁ / 4)
    (hdelta₂ : delta₂ = nu * (eps₁ / (4 * Real.sqrt (2 * lam₀) - eps₁)))
    (hdelta_nu : delta ≤ delta₂) (ht1 : 1 ≤ t) (h2R_t : 2 * R ≤ eps₁ * t)
    (hxy : xy_norm ≤ (Real.sqrt (2 * lam₀) - eps₁) * t) (hnx_tri : x_norm ≤ xy_norm + R)
    (hnx_nn : 0 ≤ x_norm) :
    Real.exp ((lam₀ - nu) * t) * Real.exp (-Real.sqrt (2 * (lam₀ - nu)) * x_norm) ≤
      Real.exp ((lam₀ - delta) * t - Real.sqrt (2 * lam₀) * x_norm) := by
  let s₀ : ℝ := Real.sqrt (2 * lam₀)
  let mu : ℝ := lam₀ - nu
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have hsq₀ : s₀ ^ 2 = 2 * lam₀ := Real.sq_sqrt (by positivity)
  have hmu_pos : 0 < mu := by dsimp only [mu]; linarith
  have hden_pos : 0 < 4 * s₀ - eps₁ := by linarith
  have hpos_den : 0 < 2 * s₀ - eps₁ / 2 := by linarith
  have hsq_mu : (s₀ - eps₁ / 2) ^ 2 ≤ 2 * mu := by
    have h1 : eps₁ ^ 2 / 4 ≤ s₀ * eps₁ / 2 := by nlinarith [heps₁.le, heps₁_half]
    have h2 : (s₀ - eps₁ / 2) ^ 2 = 2 * lam₀ - s₀ * eps₁ + eps₁ ^ 2 / 4 := by
      linear_combination hsq₀
    dsimp only [mu]; linarith
  have hsqrt_mu : s₀ - eps₁ / 2 ≤ Real.sqrt (2 * mu) := Real.le_sqrt_of_sq_le hsq_mu
  have hprod_diff : (s₀ - Real.sqrt (2 * mu)) * (s₀ + Real.sqrt (2 * mu)) = 2 * nu := by
    have hsqm : (Real.sqrt (2 * mu)) ^ 2 = 2 * mu := Real.sq_sqrt (by positivity)
    dsimp only [mu] at hsqm; linear_combination hsq₀ - hsqm
  have hdiff_le : s₀ - Real.sqrt (2 * mu) ≤ 2 * nu / (2 * s₀ - eps₁ / 2) := by
    calc s₀ - Real.sqrt (2 * mu) = 2 * nu / (s₀ + Real.sqrt (2 * mu)) := by
          rw [eq_div_iff (by positivity : 0 < s₀ + Real.sqrt (2 * mu)).ne']; exact hprod_diff
      _ ≤ 2 * nu / (2 * s₀ - eps₁ / 2) :=
          div_le_div_of_nonneg_left (by positivity) hpos_den (by linarith)
  have halg : (2 * nu / (2 * s₀ - eps₁ / 2)) * (s₀ - eps₁ / 2) = nu - delta₂ := by
    rw [show 2 * s₀ - eps₁ / 2 = (4 * s₀ - eps₁) / 2 by ring, div_div_eq_mul_div,
      hdelta₂, show Real.sqrt (2 * lam₀) = s₀ from rfl]
    calc (2 * nu * 2 / (4 * s₀ - eps₁)) * (s₀ - eps₁ / 2)
        = nu * (((4 * s₀ - eps₁) - eps₁) / (4 * s₀ - eps₁)) := by ring
      _ = nu * (1 - eps₁ / (4 * s₀ - eps₁)) := by rw [sub_div, div_self hden_pos.ne']
      _ = nu - nu * (eps₁ / (4 * s₀ - eps₁)) := by ring
  have hkey : (s₀ - Real.sqrt (2 * mu)) * x_norm ≤ (nu - delta) * t := by
    calc (s₀ - Real.sqrt (2 * mu)) * x_norm
        ≤ (2 * nu / (2 * s₀ - eps₁ / 2)) * ((s₀ - eps₁ / 2) * t) :=
          mul_le_mul hdiff_le (by linarith) hnx_nn (div_nonneg (by positivity) hpos_den.le)
      _ = (nu - delta₂) * t := by rw [← mul_assoc, halg]
      _ ≤ (nu - delta) * t := mul_le_mul_of_nonneg_right (sub_le_sub_left hdelta_nu _) (by linarith)
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  dsimp only [mu, s₀] at hkey ⊢; linarith

end InteriorLimitHelpers

/-! ### 3. Main Interior Cone Limit Theorem (`\label{tt}`) and Far-Field Corollary (`\label{pc}`) -/

section MainTheorems

variable {d : ℕ}

/-- **Theorem 1(a) (Interior Cone Limit)** (`\label{tt}`, `main.tex` lines 168–172): for every
`ε > 0`, there exist `δ > 0`, `T₀ ≥ 1`, and `C > 0` such that for all `t ≥ T₀`,
`(t, x) ∈ interiorCone λ₀ ε y`, and `‖y‖ ≤ R`,
`|p(t, x, y) - exp(λ₀ t) ψ(x) ψ(y)| ≤ C exp((λ₀ - δ) t) ψ(x) ψ(y)`. -/
theorem interiorLimit_theorem [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∀ {eps : ℝ}, 0 < eps → ∃ delta > 0, ∃ T₀ ≥ (1 : ℝ), ∃ C > 0,
      ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
        T₀ ≤ t →
        (t, x) ∈ interiorCone (principalEigenvalue hv_cont hv_supp) eps y →
        ‖y‖ ≤ R →
        |dysonKernel v t x y -
            Real.exp (principalEigenvalue hv_cont hv_supp * t) *
              groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y| ≤
          C * Real.exp ((principalEigenvalue hv_cont hv_supp - delta) * t) *
            groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y := by
  intro eps heps
  let lam₀ := principalEigenvalue hv_cont hv_supp
  let gap := spectralGap hv_cont hv_supp
  let ψ := groundState hv_cont hv_supp hpos
  let s₀ := Real.sqrt (2 * lam₀)
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  have hlam₀ : 0 < lam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  have hgap : 0 < gap := spectralGap_pos hv_cont hv_supp hpos
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨R₀, M, hR₀, hR₀R, hM, hv_supp₀, hvM⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  obtain ⟨B, hB, hψB⟩ := bounded_groundState hv_cont hv_supp hpos
  obtain ⟨C_β, hC_β, hbeta⟩ := abs_dysonBeta_le hv_cont hv_supp hpos
  obtain ⟨c_min, hc_min, hfar_min⟩ := exists_le_groundStateFarField hv_cont hv_supp hpos
  obtain ⟨X_as, hX_as, C_as, hC_as, hasymp⟩ := groundState_asymptotic_atInfty hv_cont hv_supp hpos
  let eps₁ : ℝ := min eps (s₀ / 2)
  have heps₁ : 0 < eps₁ := lt_min heps (half_pos hs₀)
  have heps₁_half : eps₁ ≤ s₀ / 2 := min_le_right _ _
  let nu : ℝ := min (gap / 2) (min (lam₀ / 2) (s₀ * eps₁ / 4))
  have hnu : 0 < nu := lt_min (half_pos hgap) (lt_min (half_pos hlam₀) (by positivity))
  let mu : ℝ := lam₀ - nu
  have hnu_gap : nu ≤ gap / 2 := min_le_left _ _
  have hnu_lam : nu ≤ lam₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hnu_eps : nu ≤ s₀ * eps₁ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hmu_pos : 0 < mu := by linarith
  let delta₂ : ℝ := nu * (eps₁ / (4 * s₀ - eps₁))
  have hdelta₂ : 0 < delta₂ := mul_pos hnu (div_pos heps₁ (by linarith))
  let delta : ℝ := min (gap / 2) (min (eps₁ ^ 2 / 4) delta₂)
  have hdelta : 0 < delta := lt_min (half_pos hgap) (lt_min (by positivity) hdelta₂)
  obtain ⟨C_p, hC_p, hp0_bd⟩ := p0_le_interiorCone (d := d) hlam₀ heps₁
    (heps₁_half.trans (half_le_self hs₀.le)) hR.le
  obtain ⟨C_h, hC_h, hh_bd⟩ := integral_abs_v_mul_helmholtzKernel_le (d := d)
    hR₀ hM hmu_pos hv_cont hv_supp₀ hvM
  let X₀ : ℝ := max (2 * R + 1) (max X_as (2 * C_as / c_min))
  obtain ⟨x_m, _, hmin_X₀⟩ := (isCompact_closedBall (0 : Space d) X₀).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (le_max_of_le_left (by positivity))⟩
    (continuous_groundState hv_cont hv_supp hpos).continuousOn
  obtain ⟨y_m, _, hmin_R⟩ := (isCompact_closedBall (0 : Space d) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩
    (continuous_groundState hv_cont hv_supp hpos).continuousOn
  let ψ_min : ℝ := ψ x_m
  let ψ_minR : ℝ := ψ y_m
  have hψ_min : 0 < ψ_min := groundState_pos hv_cont hv_supp hpos x_m
  have hψ_minR : 0 < ψ_minR := groundState_pos hv_cont hv_supp hpos y_m
  let T₀ : ℝ := max 1 (2 * R / eps₁)
  let C_1 : ℝ := C_β / (ψ_min * ψ_minR)
  let C_2 : ℝ := ((1 + M * Real.exp M) * C_p +
    (max (Real.exp lam₀ * B ^ 2) C_β + B ^ 2) * C_h) / ((c_min / 2) * ψ_minR)
  refine ⟨delta, hdelta, T₀, le_max_left _ _, max C_1 C_2, lt_max_of_lt_left (by positivity),
    fun {t} {x y} ht hcone hy ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have hψy_ge : ψ_minR ≤ ψ y := hmin_R (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
  rw [← dysonBeta_def hv_cont hv_supp hpos t x y]
  by_cases hx_le : ‖x‖ ≤ X₀
  · have hψx_ge : ψ_min ≤ ψ x :=
      hmin_X₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_le)
    have hexp : Real.exp ((lam₀ - gap) * t) ≤ Real.exp ((lam₀ - delta) * t) :=
      Real.exp_le_exp.mpr (by nlinarith [ht1, (min_le_left _ _ : delta ≤ gap / 2)])
    calc |dysonBeta hv_cont hv_supp hpos t x y|
        ≤ C_β * Real.exp ((lam₀ - gap) * t) := hbeta ht1 x y
      _ = (C_1 * Real.exp ((lam₀ - gap) * t)) * (ψ_min * ψ_minR) := by
          dsimp only [C_1]; field_simp [hψ_min.ne', hψ_minR.ne']
      _ ≤ (max C_1 C_2 * Real.exp ((lam₀ - delta) * t)) * (ψ x * ψ y) :=
          mul_le_mul (mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le (by positivity))
            (mul_le_mul hψx_ge hψy_ge hψ_minR.le (groundState_pos hv_cont hv_supp hpos x).le)
            (mul_pos hψ_min hψ_minR).le (by positivity)
      _ = max C_1 C_2 * Real.exp ((lam₀ - delta) * t) * ψ x * ψ y := by ring
  · push Not at hx_le
    have hx_2R1 : 2 * R + 1 ≤ ‖x‖ := (le_max_left _ _).trans hx_le.le
    have hx_as : X_as ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_le.le
    have hx_cas : 2 * C_as / c_min ≤ ‖x‖ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hx_le.le
    have hx1 : 1 ≤ ‖x‖ := by linarith
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
    have hrp_nn : 0 ≤ ‖x‖ ^ ((1 - (d : ℝ)) / 2) := Real.rpow_nonneg (norm_nonneg x) _
    have hcone₁ : (t, x) ∈ interiorCone lam₀ eps₁ y := interiorCone_mono (min_le_left _ _) y hcone
    have hdec := dysonBeta_eq_interior_decomp hv_cont hv_supp hpos hR₀ hR₀R hM hv_supp₀ hvM
      hB hψB hmu_pos (by linarith) (by linarith) hC_β hbeta ht1 hx_2R1 (y := y)
    have hp0_c := hp0_bd ht1 hx1 hcone₁ hy
    have hh_c := hh_bd x (by linarith : 2 * R₀ + 1 ≤ ‖x‖)
    have hdelta_eps : delta ≤ eps₁ ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hexp_eps : Real.exp ((lam₀ - eps₁ ^ 2 / 4) * t - s₀ * ‖x‖) ≤
        Real.exp ((lam₀ - delta) * t - s₀ * ‖x‖) := Real.exp_le_exp.mpr (by nlinarith [ht1])
    have hexp_mu : Real.exp (mu * t) * Real.exp (-Real.sqrt (2 * mu) * ‖x‖) ≤
        Real.exp ((lam₀ - delta) * t - s₀ * ‖x‖) := by
      have h2R_t : 2 * R ≤ eps₁ * t :=
        ((div_le_iff₀ heps₁).mp ((le_max_right (1 : ℝ) (2 * R / eps₁)).trans ht)).trans_eq
          (mul_comm t eps₁)
      have htri : ‖x‖ ≤ ‖x - y‖ + R := by
        calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ ‖x - y‖ + R := by gcongr
      exact exp_mu_interiorCone_le hlam₀ heps₁ heps₁_half hnu hnu_lam hnu_eps rfl
        ((min_le_right _ _).trans (min_le_right _ _)) ht1 h2R_t
        ((div_le_iff₀ (zero_lt_one.trans_le ht1)).mp hcone₁.2) htri (norm_nonneg x)
    have hψx_lb : (c_min / 2) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖) ≤ ψ x := by
      have has := (abs_le.mp (hasymp x hx_as)).1
      have hfar := hfar_min (unitDir x) (norm_unitDir (norm_pos_iff.mp hx_pos))
      have hcas : C_as * ‖x‖⁻¹ ≤ c_min / 2 := by
        rw [div_le_iff₀ hc_min] at hx_cas
        rw [← div_eq_mul_inv, div_le_iff₀ hx_pos]; linarith only [hx_cas]
      rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_neg_one] at has
      have h1 : (c_min / 2) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖) ≤
          (groundStateFarField hv_cont hv_supp hpos (unitDir x) - C_as * ‖x‖⁻¹) *
            ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖) := by
        gcongr; linarith only [hfar, hcas]
      dsimp only [ψ, s₀]; linarith only [has, h1]
    have h1 : (1 + M * Real.exp M) * p0 t (x - y) ≤ ((1 + M * Real.exp M) * C_p) *
        ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp ((lam₀ - delta) * t - s₀ * ‖x‖) :=
      calc (1 + M * Real.exp M) * p0 t (x - y)
          ≤ (1 + M * Real.exp M) * (C_p * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
              Real.exp ((lam₀ - eps₁ ^ 2 / 4) * t - s₀ * ‖x‖)) := by gcongr
        _ ≤ _ := by
          calc (1 + M * Real.exp M) * (C_p * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
                  Real.exp ((lam₀ - eps₁ ^ 2 / 4) * t - s₀ * ‖x‖))
              ≤ (1 + M * Real.exp M) * (C_p * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
                  Real.exp ((lam₀ - delta) * t - s₀ * ‖x‖)) := by gcongr
            _ = _ := by ring
    have h2 : (max (Real.exp lam₀ * B ^ 2) C_β + B ^ 2) * Real.exp (mu * t) *
          (∫ z, |v z| * helmholtzKernel mu (x - z)) ≤
        ((max (Real.exp lam₀ * B ^ 2) C_β + B ^ 2) * C_h) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
          Real.exp ((lam₀ - delta) * t - s₀ * ‖x‖) :=
      calc _ ≤ (max (Real.exp lam₀ * B ^ 2) C_β + B ^ 2) * Real.exp (mu * t) *
              (C_h * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-Real.sqrt (2 * mu) * ‖x‖)) := by
            have : 0 ≤ Real.exp (mu * t) := (Real.exp_pos _).le
            have : 0 ≤ max (Real.exp lam₀ * B ^ 2) C_β + B ^ 2 := by positivity
            gcongr
        _ = ((max (Real.exp lam₀ * B ^ 2) C_β + B ^ 2) * C_h) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
              (Real.exp (mu * t) * Real.exp (-Real.sqrt (2 * mu) * ‖x‖)) := by ring
        _ ≤ _ := by
            have : 0 ≤ max (Real.exp lam₀ * B ^ 2) C_β + B ^ 2 := by positivity
            gcongr
    calc |dysonBeta hv_cont hv_supp hpos t x y|
        ≤ ((1 + M * Real.exp M) * C_p + (max (Real.exp lam₀ * B ^ 2) C_β + B ^ 2) * C_h) *
            ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp ((lam₀ - delta) * t - s₀ * ‖x‖) := by linarith
      _ = C_2 * Real.exp ((lam₀ - delta) * t) *
            (((c_min / 2) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖)) * ψ_minR) := by
          rw [show Real.exp ((lam₀ - delta) * t - s₀ * ‖x‖) =
            Real.exp ((lam₀ - delta) * t) * Real.exp (-s₀ * ‖x‖) by
            rw [sub_eq_add_neg, Real.exp_add, neg_mul]]
          dsimp only [C_2]; field_simp [hc_min.ne', hψ_minR.ne']
      _ ≤ max C_1 C_2 * Real.exp ((lam₀ - delta) * t) * (ψ x * ψ y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
            (mul_le_mul hψx_lb hψy_ge hψ_minR.le (groundState_pos hv_cont hv_supp hpos x).le)
            (by positivity) (by positivity)
      _ = max C_1 C_2 * Real.exp ((lam₀ - delta) * t) * ψ x * ψ y := by ring

/-- **Remark 1 (Far-Field Interior Cone Expansion)** (`\label{pc}`, `main.tex` lines 220–223):
for every `ε > 0`, there exist `X₀ ≥ R + 1` and `C > 0` such that whenever `X₀ ≤ ‖x‖`,
`(t, x) ∈ interiorCone λ₀ ε y`, and `‖y‖ ≤ R`,
`|p(t, x, y) - exp(λ₀ t - √(2λ₀) ‖x‖) ψ(y) C(x̂) ‖x‖^{(1-d)/2}|` is bounded by
`C exp(λ₀ t - √(2λ₀) ‖x‖) C(x̂) ‖x‖^{(1-d)/2 - 1}`. -/
theorem interiorLimit_farField [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∀ eps > 0, ∃ X₀ ≥ R + 1, ∃ C > 0, ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
      X₀ ≤ ‖x‖ →
      (t, x) ∈ interiorCone (principalEigenvalue hv_cont hv_supp) eps y →
      ‖y‖ ≤ R →
      |dysonKernel v t x y -
          Real.exp (principalEigenvalue hv_cont hv_supp * t -
              Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) * ‖x‖) *
            groundState hv_cont hv_supp hpos y *
            groundStateFarField hv_cont hv_supp hpos (unitDir x) *
            ‖x‖ ^ ((1 - (d : ℝ)) / 2)| ≤
        C * Real.exp (principalEigenvalue hv_cont hv_supp * t -
            Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) * ‖x‖) *
          groundStateFarField hv_cont hv_supp hpos (unitDir x) *
          ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) := by
  intro eps heps
  let lam₀ := principalEigenvalue hv_cont hv_supp
  let ψ := groundState hv_cont hv_supp hpos
  let ψ_far := groundStateFarField hv_cont hv_supp hpos
  let s₀ := Real.sqrt (2 * lam₀)
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  have hs₀ : 0 < s₀ :=
    Real.sqrt_pos.mpr (mul_pos two_pos (principalEigenvalue_pos hv_cont hv_supp hpos))
  obtain ⟨B, hB, hψB⟩ := bounded_groundState hv_cont hv_supp hpos
  have hB_pos : 0 < B := (groundState_pos hv_cont hv_supp hpos 0).trans_le
    ((le_abs_self _).trans (hψB 0))
  obtain ⟨c_min, hc_min, hfar_min⟩ := exists_le_groundStateFarField hv_cont hv_supp hpos
  obtain ⟨X_as, hX_as, C_as, hC_as, hasymp⟩ := groundState_asymptotic_atInfty hv_cont hv_supp hpos
  obtain ⟨delta, hdelta, T₀, _, C_thm, hC_thm, hthm⟩ :=
    interiorLimit_theorem hv_cont hv_supp hpos heps
  let X₀ : ℝ := max (max X_as (2 * R)) (R + s₀ * T₀)
  let C : ℝ := C_thm * (1 + C_as / c_min) * B * (2 * s₀ / delta) + B * C_as / c_min
  refine ⟨X₀, (hX_as.trans (le_max_left _ _)).trans (le_max_left _ _), C, by positivity,
    fun {t} {x y} hx hcone hy ↦ ?_⟩
  have hx_as : X_as ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_2R : 2 * R ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_T₀ : R + s₀ * T₀ ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ ‖x‖ := by linarith [hX_as]
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hc_far : c_min ≤ ψ_far (unitDir x) := hfar_min (unitDir x) (norm_unitDir hx_ne)
  have hxy : ‖x - y‖ ≤ s₀ * t := by
    have h1 : ‖x - y‖ ≤ (s₀ - eps) * t := (div_le_iff₀ hcone.1).mp hcone.2
    nlinarith [hcone.1.le, heps.le]
  have hx_st : ‖x‖ - R ≤ s₀ * t := by linarith [norm_sub_norm_le x y]
  have ht_ge : T₀ ≤ t := by nlinarith
  have hx_2st : ‖x‖ ≤ 2 * s₀ * t := by linarith
  have hexp_neg_delta : Real.exp (-delta * t) ≤ (2 * s₀ / delta) * ‖x‖⁻¹ := by
    have h1 : delta * ‖x‖ / (2 * s₀) ≤ Real.exp (delta * t) := by
      have h2 : delta * ‖x‖ / (2 * s₀) ≤ delta * t := by
        rw [div_le_iff₀ (by positivity)]
        calc delta * ‖x‖ ≤ delta * (2 * s₀ * t) := mul_le_mul_of_nonneg_left hx_2st hdelta.le
          _ = delta * t * (2 * s₀) := by ring
      linarith [Real.add_one_le_exp (delta * t)]
    rw [neg_mul, Real.exp_neg]
    exact (inv_anti₀ (by positivity : 0 < delta * ‖x‖ / (2 * s₀)) h1).trans_eq
      (by field_simp [hdelta.ne', hs₀.ne', hx_pos.ne'])
  have h1_le_far : 1 ≤ ψ_far (unitDir x) / c_min := (one_le_div hc_min).mpr hc_far
  have hrpow_split : ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) = ‖x‖ ^ ((1 - (d : ℝ)) / 2) * ‖x‖⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_neg_one]
  have hasymp' := hasymp x hx_as
  have hψx_ub : ψ x ≤ (1 + C_as / c_min) * ψ_far (unitDir x) *
      ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖) := by
    have hsub := (abs_le.mp hasymp').2
    rw [hrpow_split] at hsub
    have hcas_le : C_as * ‖x‖⁻¹ ≤ (C_as / c_min) * ψ_far (unitDir x) :=
      calc C_as * ‖x‖⁻¹ ≤ C_as * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hx1) hC_as.le
        _ = C_as := mul_one _
        _ ≤ C_as * (ψ_far (unitDir x) / c_min) := le_mul_of_one_le_right hC_as.le h1_le_far
        _ = _ := by ring
    have hrp_nn : 0 ≤ ‖x‖ ^ ((1 - (d : ℝ)) / 2) := Real.rpow_nonneg hx_pos.le _
    calc ψ x ≤ ψ_far (unitDir x) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖) +
            C_as * (‖x‖ ^ ((1 - (d : ℝ)) / 2) * ‖x‖⁻¹) * Real.exp (-s₀ * ‖x‖) := by
          dsimp only [ψ, ψ_far, s₀] at *; linarith
      _ = (ψ_far (unitDir x) + C_as * ‖x‖⁻¹) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
            Real.exp (-s₀ * ‖x‖) := by ring
      _ ≤ (ψ_far (unitDir x) + (C_as / c_min) * ψ_far (unitDir x)) *
            ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖) := by gcongr
      _ = _ := by ring
  have hexp_diff : Real.exp (lam₀ * t - s₀ * ‖x‖) = Real.exp (lam₀ * t) * Real.exp (-s₀ * ‖x‖) := by
    rw [sub_eq_add_neg, Real.exp_add, neg_mul]
  have hψx_nn : 0 ≤ ψ x := (groundState_pos hv_cont hv_supp hpos x).le
  have hψy_nn : 0 ≤ ψ y := (groundState_pos hv_cont hv_supp hpos y).le
  have hψy_le : ψ y ≤ B := (le_abs_self _).trans (hψB y)
  have hfar_nn : 0 ≤ ψ_far (unitDir x) := hc_min.le.trans hc_far
  have hterm1 : |dysonKernel v t x y - Real.exp (lam₀ * t) * ψ x * ψ y| ≤
      (C_thm * (1 + C_as / c_min) * B * (2 * s₀ / delta)) *
        Real.exp (lam₀ * t - s₀ * ‖x‖) * ψ_far (unitDir x) * ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) := by
    have hm := hthm ht_ge hcone hy
    have hexp_split :
        Real.exp ((lam₀ - delta) * t) = Real.exp (lam₀ * t) * Real.exp (-delta * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrp_nn : 0 ≤ ‖x‖ ^ ((1 - (d : ℝ)) / 2) := Real.rpow_nonneg hx_pos.le _
    calc |dysonKernel v t x y - Real.exp (lam₀ * t) * ψ x * ψ y|
        ≤ C_thm * (Real.exp (lam₀ * t) * Real.exp (-delta * t)) * ψ x * ψ y := by
          rw [← hexp_split]; exact hm
      _ ≤ C_thm * (Real.exp (lam₀ * t) * ((2 * s₀ / delta) * ‖x‖⁻¹)) *
            ((1 + C_as / c_min) * ψ_far (unitDir x) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
              Real.exp (-s₀ * ‖x‖)) * B := by gcongr
      _ = (C_thm * (1 + C_as / c_min) * B * (2 * s₀ / delta)) *
            (Real.exp (lam₀ * t) * Real.exp (-s₀ * ‖x‖)) * ψ_far (unitDir x) *
            (‖x‖ ^ ((1 - (d : ℝ)) / 2) * ‖x‖⁻¹) := by ring
      _ = _ := by rw [← hexp_diff, ← hrpow_split]
  have hterm2 : Real.exp (lam₀ * t) * ψ y *
        |ψ x - ψ_far (unitDir x) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖)| ≤
      (B * C_as / c_min) * Real.exp (lam₀ * t - s₀ * ‖x‖) * ψ_far (unitDir x) *
        ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) := by
    have hrp_nn : 0 ≤ ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) := Real.rpow_nonneg hx_pos.le _
    calc Real.exp (lam₀ * t) * ψ y *
            |ψ x - ψ_far (unitDir x) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖)|
        ≤ Real.exp (lam₀ * t) * B *
            (C_as * ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) * Real.exp (-s₀ * ‖x‖)) := by gcongr
      _ = (B * C_as) * 1 * (Real.exp (lam₀ * t) * Real.exp (-s₀ * ‖x‖)) *
            ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) := by ring
      _ ≤ (B * C_as) * (ψ_far (unitDir x) / c_min) * (Real.exp (lam₀ * t) * Real.exp (-s₀ * ‖x‖)) *
            ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) := by gcongr
      _ = _ := by rw [← hexp_diff]; ring
  have htri : |dysonKernel v t x y - Real.exp (lam₀ * t - s₀ * ‖x‖) * ψ y *
        ψ_far (unitDir x) * ‖x‖ ^ ((1 - (d : ℝ)) / 2)| ≤
      |dysonKernel v t x y - Real.exp (lam₀ * t) * ψ x * ψ y| +
        Real.exp (lam₀ * t) * ψ y *
          |ψ x - ψ_far (unitDir x) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖)| := by
    rw [show dysonKernel v t x y - Real.exp (lam₀ * t - s₀ * ‖x‖) * ψ y *
          ψ_far (unitDir x) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) =
        (dysonKernel v t x y - Real.exp (lam₀ * t) * ψ x * ψ y) +
          Real.exp (lam₀ * t) * ψ y *
            (ψ x - ψ_far (unitDir x) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖)) by
      rw [hexp_diff]; ring]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hψy_nn]
  calc _ ≤ (C_thm * (1 + C_as / c_min) * B * (2 * s₀ / delta)) *
            Real.exp (lam₀ * t - s₀ * ‖x‖) * ψ_far (unitDir x) * ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) +
          (B * C_as / c_min) * Real.exp (lam₀ * t - s₀ * ‖x‖) * ψ_far (unitDir x) *
            ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) := htri.trans (add_le_add hterm1 hterm2)
    _ = C * Real.exp (lam₀ * t - s₀ * ‖x‖) * ψ_far (unitDir x) *
          ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) := by dsimp only [C]; ring

end MainTheorems

end Papers.arxiv_2106_13307
