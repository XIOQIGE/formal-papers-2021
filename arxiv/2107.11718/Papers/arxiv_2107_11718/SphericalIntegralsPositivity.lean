module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11718.SphericalIntegrals

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Positivity and Endpoint Nonnegativity of Spherical Integrals

Proves the `\alpha = 2` endpoint nonnegativity and zero-locus characterizations (`n = 2, |r| < 1`,
and `n \ge 3` positivity by `\sin^{n-2}` monotonicity) and the `\alpha > 2` scaling comparison
positivity `0 < sphIntG n \alpha r` and `0 < sphIntCapG n \alpha r` for all `n \ge 2, r > 0`.

## Main declarations

* `Papers.«arxiv-2107.11718».sphIntG_two_eq_zero_iff`,
  `Papers.«arxiv-2107.11718».sphIntCapG_two_eq_zero_iff`,
  `Papers.«arxiv-2107.11718».sphIntG_two_nonneg`,
  `Papers.«arxiv-2107.11718».sphIntCapG_two_nonneg`,
  `Papers.«arxiv-2107.11718».sphIntG_two_eq_zero_iff_ne_zero`,
  `Papers.«arxiv-2107.11718».sphIntCapG_two_eq_zero_iff_ne_zero`,
  `Papers.«arxiv-2107.11718».sphIntG_pos`, `Papers.«arxiv-2107.11718».sphIntCapG_pos`.

## Source correspondence

* `main.tex` (`\label{positive}`, Remark 3.2, lines 711–834).

## Formalization notes

None (all `\alpha = 2` statements hold unconditionally at `|r| = 1, n = 2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real
open scoped ENNReal InnerProductSpace Topology Interval

namespace Papers.arxiv_2107_11718

private lemma norm_single_zero_fin (n : ℕ) [NeZero n] :
    ‖(EuclideanSpace.single (0 : Fin n) (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [EuclideanSpace.single]

private lemma norm_sub_single_sq {n : ℕ} [NeZero n] (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      r ^ 2 - 2 * r * (y : EuclideanSpace ℝ (Fin n)) 0 + 1 := by
  have hin : ⟪(EuclideanSpace.single (0 : Fin n) (1 : ℝ) : EuclideanSpace ℝ (Fin n)),
      (y : EuclideanSpace ℝ (Fin n))⟫_ℝ = (y : EuclideanSpace ℝ (Fin n)) 0 := by
    simp [EuclideanSpace.inner_single_left]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_single_zero_fin,
    one_pow, mul_one, inner_smul_left, hin, norm_eq_of_mem_sphere y, one_pow]
  simp only [starRingEnd_apply, star_trivial]; ring

private lemma abs_coord_zero_le_one {n : ℕ} [NeZero n]
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : |(y : EuclideanSpace ℝ (Fin n)) 0| ≤ 1 := by
  simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere y] using
    PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin n)) (0 : Fin n)

private lemma one_sub_coord_zero_sq_nonneg {n : ℕ} [NeZero n]
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 ≤ 1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 := by
  have h := abs_le.mp (abs_coord_zero_le_one y); nlinarith

private lemma one_sub_sq_le_norm_sub_single_sq {n : ℕ} [NeZero n] (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 ≤
      ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  rw [norm_sub_single_sq]; linarith [sq_nonneg (r - (y : EuclideanSpace ℝ (Fin n)) 0)]

private lemma norm_sub_single_ge_abs_abs_sub_one {n : ℕ} [NeZero n] (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |(|r| - 1)| ≤ ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ := by
  simpa [norm_smul, Real.norm_eq_abs, norm_single_zero_fin, norm_eq_of_mem_sphere y] using
    abs_norm_sub_norm_le (r • EuclideanSpace.single (0 : Fin n) 1) (y : EuclideanSpace ℝ (Fin n))

private lemma norm_sub_single_pos_of_abs_lt_one {n : ℕ} [NeZero n] {r : ℝ} (hr : |r| < 1)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ :=
  lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hr.ne)) (norm_sub_single_ge_abs_abs_sub_one r y)

private lemma norm_sub_single_pos_of_abs_coord_lt_one {n : ℕ} [NeZero n] (r : ℝ)
    {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hy : |(y : EuclideanSpace ℝ (Fin n)) 0| < 1) :
    0 < ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ := by
  have hsq := lt_of_lt_of_le (by nlinarith [abs_lt.mp hy] : 0 < 1 - (y.1 0) ^ 2)
    (one_sub_sq_le_norm_sub_single_sq r y)
  exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by simp [← h] at hsq)

private lemma beta_half_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < ProbabilityTheory.beta (1 / 2) (((n : ℝ) - 1) / 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact ProbabilityTheory.beta_pos (by norm_num) (by linarith)

private lemma quad_cos_pos_of_abs_lt_one {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < r ^ 2 - 2 * r * Real.cos θ + 1 := by
  have h1 : |r * Real.cos θ| ≤ |r| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one θ)
  nlinarith [abs_le.mp h1, sq_abs r, sq_pos_of_pos (sub_pos.mpr hr)]

private lemma quad_cos_neg_pos_of_abs_lt_one {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < r ^ 2 - 2 * r * (-Real.cos θ) + 1 := by
  simpa [Real.cos_pi_sub] using quad_cos_pos_of_abs_lt_one hr (Real.pi - θ)

/-! ### Section 4: Positivity at `α = 2` (Remark 3.2) and for `α > 2` (Lemma 3.1) -/

private lemma integral_pos_of_continuousOn_nonneg_pos {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_nn : ∀ x ∈ Icc a b, 0 ≤ f x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) (hfx₀ : 0 < f x₀) :
    0 < ∫ x in a..b, f x := by
  have hint : IntervalIntegrable f volume a b := by
    rw [← uIcc_of_le hab.le] at hf_cont; exact hf_cont.intervalIntegrable
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae'
    (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ by
      rw [uIoc_of_le hab.le] at hx; exact hf_nn x (Ioc_subset_Icc_self hx)) hint]
  have hopen : IsOpen ((Ioo a b) ∩ {x | 0 < f x}) := by
    rcases isOpen_induced_iff.mp (isOpen_Ioi.preimage hf_cont.domRestrict) with ⟨U, hU_open, hU_eq⟩
    have heq : (Ioo a b) ∩ {x | 0 < f x} = (Ioo a b) ∩ U := by
      ext x; refine ⟨fun ⟨hx, hfx⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxU⟩ ↦ ⟨hx, ?_⟩⟩
      · exact (Set.ext_iff.mp hU_eq ⟨x, Ioo_subset_Icc_self hx⟩).mpr hfx
      · exact (Set.ext_iff.mp hU_eq ⟨x, Ioo_subset_Icc_self hx⟩).mp hxU
    rw [heq]; exact isOpen_Ioo.inter hU_open
  have hpos_meas := hopen.measure_pos volume ⟨x₀, hx₀, hfx₀⟩
  have hsub : Ioo a b ∩ {x | 0 < f x} ⊆ Function.support f ∩ Ioc a b := fun x ⟨hx, hfx⟩ ↦
    ⟨ne_of_gt hfx, Ioo_subset_Ioc_self hx⟩
  exact ⟨hab, lt_of_lt_of_le hpos_meas (measure_mono hsub)⟩

private lemma integral_mul_sin_pow_pos_of_single_crossing {ψ : ℝ → ℝ} {θ₀ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hθ₀ : θ₀ ∈ Ioo 0 (Real.pi / 2))
    (hψ_cont : ContinuousOn ψ (Icc 0 (Real.pi / 2)))
    (hψ_neg : ∀ θ ∈ Icc 0 θ₀, ψ θ ≤ 0)
    (hψ_pos : ∀ θ ∈ Ioo θ₀ (Real.pi / 2), 0 < ψ θ)
    (hψ_int : ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ θ = 0) :
    0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ θ * Real.sin θ ^ k := by
  let w : ℝ → ℝ := fun θ ↦ Real.sin θ ^ k
  have hw_cont : ContinuousOn w (Icc 0 (Real.pi / 2)) := (by fun_prop : Continuous w).continuousOn
  have hw_mono : MonotoneOn w (Icc 0 (Real.pi / 2)) := fun θ₁ hθ₁ θ₂ hθ₂ hle ↦ by
    have hs₁ : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₁.1
      (hθ₁.2.trans (by linarith [Real.pi_pos]))
    have hs_le : Real.sin θ₁ ≤ Real.sin θ₂ := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, hθ₁.1], hθ₁.2⟩ ⟨by linarith [Real.pi_pos, hθ₂.1], hθ₂.2⟩ hle
    exact pow_le_pow_left₀ hs₁ hs_le k
  have hw_strict : ∀ θ ∈ Ioo θ₀ (Real.pi / 2), w θ₀ < w θ := fun θ hθ ↦ by
    have hs₀ : 0 < Real.sin θ₀ :=
      Real.sin_pos_of_pos_of_lt_pi hθ₀.1 (hθ₀.2.trans (by linarith [Real.pi_pos]))
    have hs_lt : Real.sin θ₀ < Real.sin θ := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos, hθ₀.1], hθ₀.2.le⟩
      ⟨by linarith [Real.pi_pos, hθ₀.1, hθ.1], hθ.2.le⟩ hθ.1
    exact pow_lt_pow_left₀ hs_lt hs₀.le (by omega)
  let m := w θ₀
  have hIcc : uIcc (0 : ℝ) (Real.pi / 2) = Icc 0 (Real.pi / 2) :=
    uIcc_of_le Real.pi_div_two_pos.le
  have hint_ψ : IntervalIntegrable ψ volume 0 (Real.pi / 2) :=
    (hIcc ▸ hψ_cont).intervalIntegrable
  have hnn : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ ψ θ * (w θ - m) := fun θ hθ ↦ by
    rcases le_or_gt θ θ₀ with hle | hlt
    · exact mul_nonneg_of_nonpos_of_nonpos (hψ_neg θ ⟨hθ.1, hle⟩)
        (sub_nonpos.mpr (hw_mono hθ (Ioo_subset_Icc_self hθ₀) hle))
    · rcases eq_or_lt_of_le hθ.2 with rfl | hlt_pi
      · have hwle : m ≤ w (Real.pi / 2) := hw_mono (Ioo_subset_Icc_self hθ₀) hθ hθ₀.2.le
        have hsub : Ioo θ₀ (Real.pi / 2) ⊆ Icc 0 (Real.pi / 2) :=
          fun _ hx ↦ ⟨(hθ₀.1.trans hx.1).le, hx.2.le⟩
        have : (𝓝[Ioo θ₀ (Real.pi / 2)] (Real.pi / 2)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by
            rw [closure_Ioo hθ₀.2.ne]; exact right_mem_Icc.mpr hθ₀.2.le)
        have hψ_pi : 0 ≤ ψ (Real.pi / 2) :=
          ge_of_tendsto ((hψ_cont (Real.pi / 2)
            (right_mem_Icc.mpr Real.pi_div_two_pos.le)).mono_left (nhdsWithin_mono _ hsub))
            (eventually_nhdsWithin_of_forall fun t ht ↦ (hψ_pos t ht).le)
        exact mul_nonneg hψ_pi (sub_nonneg.mpr hwle)
      · exact mul_nonneg (hψ_pos θ ⟨hlt, hlt_pi⟩).le
          (sub_nonneg.mpr (hw_strict θ ⟨hlt, hlt_pi⟩).le)
  let θ₁ := (θ₀ + Real.pi / 2) / 2
  have hθ₁ : θ₁ ∈ Ioo θ₀ (Real.pi / 2) := by dsimp [θ₁]; constructor <;> linarith [hθ₀.2]
  have hpos_int : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ θ * (w θ - m) :=
    integral_pos_of_continuousOn_nonneg_pos Real.pi_div_two_pos
      (hψ_cont.mul (hw_cont.sub continuousOn_const)) hnn ⟨hθ₀.1.trans hθ₁.1, hθ₁.2⟩
      (mul_pos (hψ_pos θ₁ hθ₁) (sub_pos.mpr (hw_strict θ₁ hθ₁)))
  have hid : (fun θ ↦ ψ θ * (w θ - m)) = fun θ ↦ ψ θ * w θ - m * ψ θ := funext fun _ ↦ by ring
  have hint_w : IntervalIntegrable (fun θ ↦ ψ θ * w θ) volume 0 (Real.pi / 2) :=
    (hIcc ▸ (hψ_cont.mul hw_cont)).intervalIntegrable
  rwa [hid, intervalIntegral.integral_sub hint_w (hint_ψ.const_mul m),
    intervalIntegral.integral_const_mul, hψ_int, mul_zero, sub_zero] at hpos_int

private lemma integral_symmetrize_zero_pi {A : ℝ → ℝ}
    (hA : ContinuousOn A (Icc (-1 : ℝ) 1)) (n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, A (Real.cos θ) * (Real.sin θ) ^ n =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (A (Real.cos θ) + A (-Real.cos θ)) * (Real.sin θ) ^ n := by
  have hcont : ContinuousOn (fun θ ↦ A (Real.cos θ) * (Real.sin θ) ^ n) (Icc 0 Real.pi) :=
    (hA.comp continuous_cos.continuousOn fun θ _ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).mul
      (by fun_prop : Continuous fun θ ↦ Real.sin θ ^ n).continuousOn
  have h1i : IntervalIntegrable (fun θ ↦ A (Real.cos θ) * (Real.sin θ) ^ n)
      volume 0 (Real.pi / 2) :=
    (uIcc_of_le Real.pi_div_two_pos.le ▸
      hcont.mono (Icc_subset_Icc_right (half_le_self Real.pi_pos.le))).intervalIntegrable
  have h2i : IntervalIntegrable (fun θ ↦ A (Real.cos θ) * (Real.sin θ) ^ n)
      volume (Real.pi / 2) Real.pi :=
    (uIcc_of_le (half_le_self Real.pi_pos.le) ▸
      hcont.mono (Icc_subset_Icc_left Real.pi_div_two_pos.le)).intervalIntegrable
  have hcomp : ∫ θ in (Real.pi / 2)..Real.pi, A (Real.cos θ) * (Real.sin θ) ^ n =
      ∫ u in (0 : ℝ)..(Real.pi / 2), A (-Real.cos u) * (Real.sin u) ^ n := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun u ↦ A (Real.cos u) * (Real.sin u) ^ n) Real.pi (a := 0) (b := Real.pi / 2)
    simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub] at hc; exact hc.symm
  have h2' : IntervalIntegrable (fun u ↦ A (-Real.cos u) * (Real.sin u) ^ n)
      volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le]
    exact (hA.comp continuous_cos.neg.continuousOn fun θ _ ↦
      ⟨neg_le_neg (Real.cos_le_one θ), neg_le.mpr (Real.neg_one_le_cos θ)⟩).mul
      (by fun_prop : Continuous fun θ ↦ Real.sin θ ^ n).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals h1i h2i, hcomp,
    ← intervalIntegral.integral_add h1i h2']
  exact intervalIntegral.integral_congr fun θ _ ↦ by ring

private lemma cos_ge_of_mem_Icc_zero {θ₀ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Icc 0 θ₀) : Real.cos θ₀ ≤ Real.cos θ :=
  Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, hθ.2.trans (hθ₀.2.le.trans (by linarith [Real.pi_pos]))⟩
    ⟨hθ₀.1.le, hθ₀.2.le.trans (by linarith [Real.pi_pos])⟩ hθ.2

private lemma cos_lt_of_mem_Ioo_pi_div_two {θ₀ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo θ₀ (Real.pi / 2)) : Real.cos θ < Real.cos θ₀ :=
  Real.strictAntiOn_cos ⟨hθ₀.1.le, hθ₀.2.le.trans (by linarith [Real.pi_pos])⟩
    ⟨(hθ₀.1.trans hθ.1).le, hθ.2.le.trans (by linarith [Real.pi_pos])⟩ hθ.1

private lemma quad_cos_pos_of_Icc {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < r ^ 2 - 2 * r * t + 1 := by
  have h1 : |r * t| ≤ r := by
    rw [abs_mul, abs_of_pos hr0]; exact mul_le_of_le_one_right hr0.le (abs_le.mpr ht)
  nlinarith [abs_le.mp h1, sq_pos_of_pos (sub_pos.mpr hr1)]

private lemma sphIntG_two_pos_of_three_le_of_lt_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < sphIntG n 2 r := by
  have hn2 : 2 ≤ n := by omega
  rw [sphIntG_eq_inv_beta_mul_integral_cos hn2 2 r]
  refine mul_pos (inv_pos.mpr (beta_half_pos hn2)) ?_
  have hneg1 : ((2 : ℝ) - 4) / 2 = -1 := by norm_num
  simp_rw [hneg1, Real.rpow_neg_one, ← div_eq_mul_inv]
  let A : ℝ → ℝ := fun t ↦ (r - t) / (r ^ 2 - 2 * r * t + 1)
  have hA_cont : ContinuousOn A (Icc (-1 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun _ ht ↦ (quad_cos_pos_of_Icc hr0 hr1 ht).ne'
  rw [show (fun θ ↦ (r - Real.cos θ) / (r ^ 2 - 2 * r * Real.cos θ + 1) *
        Real.sin θ ^ (n - 2)) = fun θ ↦ A (Real.cos θ) * Real.sin θ ^ (n - 2) from rfl,
    integral_symmetrize_zero_pi hA_cont (n - 2)]
  let ψ : ℝ → ℝ := fun θ ↦
    (r ^ 2 + 1 - 2 * Real.cos θ ^ 2) / ((r ^ 2 + 1) ^ 2 - 4 * r ^ 2 * Real.cos θ ^ 2)
  have hsym_eq : ∀ θ : ℝ, A (Real.cos θ) + A (-Real.cos θ) = 2 * r * ψ θ := fun θ ↦ by
    dsimp [A, ψ]
    have hq1 := quad_cos_pos_of_abs_lt_one (by rwa [abs_of_pos hr0]) θ
    have hq2 := quad_cos_neg_pos_of_abs_lt_one (by rwa [abs_of_pos hr0]) θ
    have hq3 : (r ^ 2 + 1) ^ 2 - 4 * r ^ 2 * Real.cos θ ^ 2 =
        (r ^ 2 - 2 * r * Real.cos θ + 1) * (r ^ 2 - 2 * r * (-Real.cos θ) + 1) := by ring
    rw [div_add_div _ _ hq1.ne' hq2.ne', hq3, ← mul_div_assoc,
      div_eq_div_iff (mul_ne_zero hq1.ne' hq2.ne') (mul_ne_zero hq1.ne' hq2.ne')]; ring
  simp_rw [hsym_eq, show ∀ θ : ℝ, 2 * r * ψ θ * Real.sin θ ^ (n - 2) =
      (2 * r) * (ψ θ * Real.sin θ ^ (n - 2)) from fun θ ↦ by ring,
    intervalIntegral.integral_const_mul]
  refine mul_pos (by positivity) ?_
  have hc_mem : √((r ^ 2 + 1) / 2) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩; rw [Real.sqrt_lt' one_pos, one_pow]; nlinarith
  let θ₀ := Real.arccos (√((r ^ 2 + 1) / 2))
  have hθ₀ : θ₀ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arccos_pos.mpr hc_mem.2, Real.arccos_lt_pi_div_two.mpr hc_mem.1⟩
  have hcos_θ₀ : Real.cos θ₀ = √((r ^ 2 + 1) / 2) :=
    Real.cos_arccos (by linarith [hc_mem.1]) hc_mem.2.le
  have hcos_sq_θ₀ : Real.cos θ₀ ^ 2 = (r ^ 2 + 1) / 2 := by
    rw [hcos_θ₀, Real.sq_sqrt (by positivity)]
  have hdenom_pos : ∀ θ : ℝ, 0 < (r ^ 2 + 1) ^ 2 - 4 * r ^ 2 * Real.cos θ ^ 2 := fun θ ↦ by
    nlinarith [Real.cos_sq_le_one θ, sq_pos_of_pos (by nlinarith : 0 < 1 - r ^ 2)]
  have hψ_int : ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ θ = 0 := by
    have hg2 := sphIntG_two_two_of_abs_lt_one (r := r) (by rwa [abs_of_pos hr0])
    rw [sphIntG_eq_inv_beta_mul_integral_cos (n := 2) (by omega) 2 r] at hg2
    have hI0 := (mul_eq_zero.mp hg2).resolve_left
      (inv_ne_zero (beta_half_pos (n := 2) (by omega)).ne')
    simp_rw [hneg1, Real.rpow_neg_one, ← div_eq_mul_inv, Nat.sub_self, pow_zero, mul_one] at hI0
    rw [show (fun θ ↦ (r - Real.cos θ) / (r ^ 2 - 2 * r * Real.cos θ + 1)) =
        fun θ ↦ A (Real.cos θ) * Real.sin θ ^ 0 from funext fun θ ↦ by simp [A],
      integral_symmetrize_zero_pi hA_cont 0] at hI0
    simp_rw [hsym_eq, pow_zero, mul_one, intervalIntegral.integral_const_mul] at hI0
    exact (mul_eq_zero.mp hI0).resolve_left (by positivity)
  refine integral_mul_sin_pow_pos_of_single_crossing (by omega : 1 ≤ n - 2) hθ₀
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun θ _ ↦ (hdenom_pos θ).ne')
    (fun θ hθ ↦ ?_) (fun θ hθ ↦ ?_) hψ_int
  · have hcos_ge := cos_ge_of_mem_Icc_zero hθ₀ hθ
    have h0 : 0 ≤ Real.cos θ₀ := by rw [hcos_θ₀]; positivity
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hcos_sq_θ₀]) (hdenom_pos θ).le
  · have hcos_lt := cos_lt_of_mem_Ioo_pi_div_two hθ₀ hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ₀.1, hθ.1, Real.pi_pos], hθ.2.le⟩
    exact div_pos (by nlinarith [hcos_sq_θ₀]) (hdenom_pos θ)

private lemma sphIntCapG_two_pos_of_three_le_of_lt_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < sphIntCapG n 2 r := by
  have hn2 : 2 ≤ n := by omega
  rw [sphIntCapG_eq_inv_beta_mul_integral_cos hn2 2 r]
  refine mul_pos (inv_pos.mpr (beta_half_pos hn2)) ?_
  have hneg2 : ((2 : ℝ) - 6) / 2 = (-2 : ℤ) := by norm_num
  have hrew1 : (fun θ ↦ (r ^ 2 - 2 * r * Real.cos θ + 1) ^ (((2 : ℝ) - 6) / 2) *
        (r - Real.cos θ) * Real.sin θ ^ n) =
      fun θ ↦ ((r - Real.cos θ) * (1 - Real.cos θ ^ 2) / (r ^ 2 - 2 * r * Real.cos θ + 1) ^ 2) *
        Real.sin θ ^ (n - 2) := funext fun θ ↦ by
    have hsc : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hsn : Real.sin θ ^ 2 * Real.sin θ ^ (n - 2) = Real.sin θ ^ n := by
      rw [← pow_add, show 2 + (n - 2) = n by omega]
    rw [hneg2, Real.rpow_intCast, zpow_neg, zpow_two, hsc, mul_assoc, div_mul_eq_mul_div,
      mul_assoc, mul_assoc, hsn, inv_eq_one_div, one_div_mul_eq_div]; ring
  rw [hrew1]
  let A : ℝ → ℝ := fun t ↦ (r - t) * (1 - t ^ 2) / (r ^ 2 - 2 * r * t + 1) ^ 2
  have hA_cont : ContinuousOn A (Icc (-1 : ℝ) 1) := ContinuousOn.div (by fun_prop) (by fun_prop)
    fun _ ht ↦ pow_ne_zero 2 (quad_cos_pos_of_Icc hr0 hr1 ht).ne'
  rw [show (fun θ ↦ (r - Real.cos θ) * (1 - Real.cos θ ^ 2) /
        (r ^ 2 - 2 * r * Real.cos θ + 1) ^ 2 * Real.sin θ ^ (n - 2)) =
      fun θ ↦ A (Real.cos θ) * Real.sin θ ^ (n - 2) from rfl,
    integral_symmetrize_zero_pi hA_cont (n - 2)]
  let ψ : ℝ → ℝ := fun θ ↦
    ((1 + r ^ 2) ^ 2 - 4 * Real.cos θ ^ 2) * Real.sin θ ^ 2 /
      ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * Real.cos θ ^ 2) ^ 2
  have hsym_eq : ∀ θ : ℝ, A (Real.cos θ) + A (-Real.cos θ) = 2 * r * ψ θ := fun θ ↦ by
    dsimp [A, ψ]
    have hq1 := quad_cos_pos_of_abs_lt_one (by rwa [abs_of_pos hr0]) θ
    have hq2 := quad_cos_neg_pos_of_abs_lt_one (by rwa [abs_of_pos hr0]) θ
    have hsc : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hq3 : (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * Real.cos θ ^ 2 =
        (r ^ 2 - 2 * r * Real.cos θ + 1) * (r ^ 2 - 2 * r * (-Real.cos θ) + 1) := by ring
    rw [neg_sq, hsc, hq3, mul_pow,
      div_add_div _ _ (pow_ne_zero 2 hq1.ne') (pow_ne_zero 2 hq2.ne'), ← mul_div_assoc,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hq1.ne') (pow_ne_zero 2 hq2.ne'))
        (mul_ne_zero (pow_ne_zero 2 hq1.ne') (pow_ne_zero 2 hq2.ne'))]; ring
  simp_rw [hsym_eq, show ∀ θ : ℝ, 2 * r * ψ θ * Real.sin θ ^ (n - 2) =
      (2 * r) * (ψ θ * Real.sin θ ^ (n - 2)) from fun θ ↦ by ring,
    intervalIntegral.integral_const_mul]
  refine mul_pos (by positivity) ?_
  have hc_mem : (1 + r ^ 2) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
  let θ₀ := Real.arccos ((1 + r ^ 2) / 2)
  have hθ₀ : θ₀ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arccos_pos.mpr hc_mem.2, Real.arccos_lt_pi_div_two.mpr hc_mem.1⟩
  have hcos_θ₀ : Real.cos θ₀ = (1 + r ^ 2) / 2 :=
    Real.cos_arccos (by linarith [hc_mem.1]) hc_mem.2.le
  have hdenom_pos : ∀ θ : ℝ, 0 < ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * Real.cos θ ^ 2) ^ 2 := fun θ ↦ by
    have hr2 : 0 < 1 - r ^ 2 := by nlinarith
    exact sq_pos_of_pos (by nlinarith [Real.cos_sq_le_one θ, sq_pos_of_pos hr2])
  have hψ_int : ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ θ = 0 := by
    have hG2 := sphIntCapG_two_two_of_abs_lt_one (r := r) (by rwa [abs_of_pos hr0])
    rw [sphIntCapG_eq_inv_beta_mul_integral_cos (n := 2) (by omega) 2 r] at hG2
    have hI0 := (mul_eq_zero.mp hG2).resolve_left
      (inv_ne_zero (beta_half_pos (n := 2) (by omega)).ne')
    have hrew2 : (fun θ ↦ (r ^ 2 - 2 * r * Real.cos θ + 1) ^ (((2 : ℝ) - 6) / 2) *
          (r - Real.cos θ) * Real.sin θ ^ 2) =
        fun θ ↦ A (Real.cos θ) * Real.sin θ ^ 0 := funext fun θ ↦ by
      have hsc : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      dsimp [A]; rw [hneg2, Real.rpow_intCast, zpow_neg, zpow_two, hsc, pow_zero, mul_one]; ring
    rw [hrew2, integral_symmetrize_zero_pi hA_cont 0] at hI0
    simp_rw [hsym_eq, pow_zero, mul_one, intervalIntegral.integral_const_mul] at hI0
    exact (mul_eq_zero.mp hI0).resolve_left (by positivity)
  refine integral_mul_sin_pow_pos_of_single_crossing (by omega : 1 ≤ n - 2) hθ₀
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun θ _ ↦ (hdenom_pos θ).ne')
    (fun θ hθ ↦ ?_) (fun θ hθ ↦ ?_) hψ_int
  · have hcos_ge := cos_ge_of_mem_Icc_zero hθ₀ hθ
    have h0 : 0 ≤ Real.cos θ₀ := by rw [hcos_θ₀]; positivity
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hcos_θ₀]) (sq_nonneg _)) (hdenom_pos θ).le
  · have hcos_lt := cos_lt_of_mem_Ioo_pi_div_two hθ₀ hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ₀.1, hθ.1, Real.pi_pos], hθ.2.le⟩
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (hθ₀.1.trans hθ.1) (hθ.2.trans (by linarith [Real.pi_pos]))
    exact div_pos (mul_pos (by nlinarith [hcos_θ₀]) (sq_pos_of_pos hsin_pos)) (hdenom_pos θ)

private lemma integral_pos_of_ae_pos {n : ℕ} (hn : 2 ≤ n)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf_int : Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hf_pos : ∀ᵐ y
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))), 0 < f y) :
    0 < ∫ y, f y ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hf_int]
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hcomp : σ (Function.support f)ᶜ = 0 := ae_iff.mp (hf_pos.mono fun _ hy ↦ by simp [hy.ne'])
  have huniv : σ univ = 1 := measure_univ
  have hle : (1 : ℝ≥0∞) ≤ σ (Function.support f) := by
    calc (1 : ℝ≥0∞) = σ univ := huniv.symm
      _ ≤ σ (Function.support f ∪ (Function.support f)ᶜ) := by simp
      _ ≤ σ (Function.support f) + σ (Function.support f)ᶜ := measure_union_le _ _
      _ = σ (Function.support f) := by rw [hcomp, add_zero]
  exact lt_of_lt_of_le zero_lt_one hle

private lemma sphIntG_pos_of_one_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α r : ℝ} (hα : 2 ≤ α)
    (hr : 1 ≤ r) : 0 < sphIntG n α r := by
  rw [sphIntG_def]; refine integral_pos_of_ae_pos hn (integrable_sphIntG_integrand hα r) ?_
  filter_upwards [ae_abs_coord_zero_lt_one hn] with y hy
  exact mul_pos (by linarith [(abs_lt.mp hy).2])
    (Real.rpow_pos_of_pos (norm_sub_single_pos_of_abs_coord_lt_one r hy) _)

private lemma sphIntCapG_pos_of_one_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α r : ℝ} (hα : 2 ≤ α)
    (hr : 1 ≤ r) : 0 < sphIntCapG n α r := by
  rw [sphIntCapG_def]; refine integral_pos_of_ae_pos hn (integrable_sphIntCapG_integrand hα r) ?_
  filter_upwards [ae_abs_coord_zero_lt_one hn] with y hy
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (norm_sub_single_pos_of_abs_coord_lt_one r hy) _)
    (by linarith [(abs_lt.mp hy).2])) (by nlinarith [abs_lt.mp hy])

/-- **Endpoint `α = 2` zero characterization for `g_2`, `r > 0`**: for `n ≥ 2` and `r > 0`,
`sphIntG n 2 r = 0 ↔ n = 2 ∧ r < 1`. -/
theorem sphIntG_two_eq_zero_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    sphIntG n 2 r = 0 ↔ n = 2 ∧ r < 1 := by
  constructor
  · intro hz; by_contra hnot; push Not at hnot
    by_cases hn2 : n = 2
    · exact (sphIntG_pos_of_one_le hn le_rfl (hnot hn2)).ne' hz
    · rcases lt_or_ge r 1 with hr1 | hr1
      · exact (sphIntG_two_pos_of_three_le_of_lt_one (by omega) hr hr1).ne' hz
      · exact (sphIntG_pos_of_one_le hn le_rfl hr1).ne' hz
  · rintro ⟨rfl, hr1⟩; exact sphIntG_two_two_of_abs_lt_one (by rwa [abs_of_pos hr])

/-- **Endpoint `α = 2` zero characterization for `G_2`, `r > 0`**: for `n ≥ 2` and `r > 0`,
`sphIntCapG n 2 r = 0 ↔ n = 2 ∧ r < 1`. -/
theorem sphIntCapG_two_eq_zero_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    sphIntCapG n 2 r = 0 ↔ n = 2 ∧ r < 1 := by
  constructor
  · intro hz; by_contra hnot; push Not at hnot
    by_cases hn2 : n = 2
    · exact (sphIntCapG_pos_of_one_le hn le_rfl (hnot hn2)).ne' hz
    · rcases lt_or_ge r 1 with hr1 | hr1
      · exact (sphIntCapG_two_pos_of_three_le_of_lt_one (by omega) hr hr1).ne' hz
      · exact (sphIntCapG_pos_of_one_le hn le_rfl hr1).ne' hz
  · rintro ⟨rfl, hr1⟩; exact sphIntCapG_two_two_of_abs_lt_one (by rwa [abs_of_pos hr])

/-- **Endpoint `α = 2` nonnegativity for `g_2`**: for all `n ≥ 2` and `r ≥ 0`,
`0 ≤ sphIntG n 2 r` (unconditionally, including `n = 2, r = 1`). -/
theorem sphIntG_two_nonneg {n : ℕ} [NeZero n] (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ sphIntG n 2 r := by
  rcases eq_or_lt_of_le hr with rfl | hr0; · simp
  rcases lt_or_ge r 1 with hr1 | hr1
  · by_cases hn2 : n = 2
    · rw [(sphIntG_two_eq_zero_iff hn hr0).mpr ⟨hn2, hr1⟩]
    · exact (sphIntG_two_pos_of_three_le_of_lt_one (by omega) hr0 hr1).le
  · exact (sphIntG_pos_of_one_le hn le_rfl hr1).le

/-- **Endpoint `α = 2` nonnegativity for `G_2`**: for all `n ≥ 2` and `r ≥ 0`,
`0 ≤ sphIntCapG n 2 r` (unconditionally, including `n = 2, r = 1`). -/
theorem sphIntCapG_two_nonneg {n : ℕ} [NeZero n] (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ sphIntCapG n 2 r := by
  rcases eq_or_lt_of_le hr with rfl | hr0; · simp
  rcases lt_or_ge r 1 with hr1 | hr1
  · by_cases hn2 : n = 2
    · rw [(sphIntCapG_two_eq_zero_iff hn hr0).mpr ⟨hn2, hr1⟩]
    · exact (sphIntCapG_two_pos_of_three_le_of_lt_one (by omega) hr0 hr1).le
  · exact (sphIntCapG_pos_of_one_le hn le_rfl hr1).le

/-- **Two-sided `r ≠ 0` zero characterization for `g_2`**: for `n ≥ 2` and `r ≠ 0`,
`sphIntG n 2 r = 0 ↔ n = 2 ∧ |r| < 1`. -/
theorem sphIntG_two_eq_zero_iff_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) {r : ℝ} (hr : r ≠ 0) :
    sphIntG n 2 r = 0 ↔ n = 2 ∧ |r| < 1 := by
  rcases lt_or_gt_of_ne hr with hrn | hrp
  · rw [show r = -(-r) by ring, sphIntG_neg, neg_eq_zero, abs_neg, abs_of_pos (neg_pos.mpr hrn)]
    exact sphIntG_two_eq_zero_iff hn (neg_pos.mpr hrn)
  · rw [abs_of_pos hrp]; exact sphIntG_two_eq_zero_iff hn hrp

/-- **Two-sided `r ≠ 0` zero characterization for `G_2`**: for `n ≥ 2` and `r ≠ 0`,
`sphIntCapG n 2 r = 0 ↔ n = 2 ∧ |r| < 1`. -/
theorem sphIntCapG_two_eq_zero_iff_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) {r : ℝ} (hr : r ≠ 0) :
    sphIntCapG n 2 r = 0 ↔ n = 2 ∧ |r| < 1 := by
  rcases lt_or_gt_of_ne hr with hrn | hrp
  · rw [show r = -(-r) by ring, sphIntCapG_neg, neg_eq_zero, abs_neg, abs_of_pos (neg_pos.mpr hrn)]
    exact sphIntCapG_two_eq_zero_iff hn (neg_pos.mpr hrn)
  · rw [abs_of_pos hrp]; exact sphIntCapG_two_eq_zero_iff hn hrp

private lemma scaling_factor_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < (√(1 - r ^ 2))⁻¹ ∧ ((√(1 - r ^ 2))⁻¹) ^ 2 * (1 - r ^ 2) = 1 := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr h1r2),
    by rw [inv_pow, Real.sq_sqrt h1r2.le, inv_mul_cancel₀ h1r2.ne']⟩

private lemma scaling_sign_mul_nonneg {n : ℕ} [NeZero n] {α r : ℝ} (hα : 2 < α)
    (hr0 : 0 < r) (hr1 : r < 1) (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let s := (√(1 - r ^ 2))⁻¹
    let D := s * ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖
    let A := s * (r - (y : EuclideanSpace ℝ (Fin n)) 0)
    0 ≤ A * (D ^ (α - 2) - 1) := by
  intro s D A
  obtain ⟨hs_pos, hs2⟩ := scaling_factor_sq hr0 hr1
  have hD_pos := mul_pos hs_pos (norm_sub_single_pos_of_abs_lt_one (by rwa [abs_of_pos hr0]) y)
  have hD2_sub : D ^ 2 - 1 = 2 * s * r * A := by
    dsimp [D, A]; rw [mul_pow, norm_sub_single_sq]; linear_combination hs2
  have hsr : 0 < 2 * s * r := by positivity
  rcases le_or_gt 0 A with hA | hA
  · have hD2_ge : 1 ≤ D ^ 2 := by nlinarith
    exact mul_nonneg hA (sub_nonneg.mpr (Real.one_le_rpow (by nlinarith) (sub_nonneg.mpr hα.le)))
  · have hD2_lt : D ^ 2 < 1 := by nlinarith
    exact mul_nonneg_of_nonpos_of_nonpos hA.le
      (sub_nonpos.mpr (Real.rpow_lt_one hD_pos.le (by nlinarith) (sub_pos.mpr hα)).le)

private def sphereUnitVecOne (n : ℕ) (hn : 2 ≤ n) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨EuclideanSpace.single ⟨1, by omega⟩ 1, by simp [EuclideanSpace.single]⟩

private lemma sphereUnitVecOne_coord_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (sphereUnitVecOne n hn : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  have hne : (⟨1, by omega⟩ : Fin n) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
  simp [sphereUnitVecOne, EuclideanSpace.single, hne.symm]

private lemma sphereUnitVecOne_D_gt_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    let s := (√(1 - r ^ 2))⁻¹
    1 < s * ‖r • EuclideanSpace.single (0 : Fin n) 1 -
      (sphereUnitVecOne n hn : EuclideanSpace ℝ (Fin n))‖ := by
  intro s
  obtain ⟨hs_pos, hs2⟩ := scaling_factor_sq hr hr1
  have hD2 : (s * ‖r • EuclideanSpace.single (0 : Fin n) 1 -
      (sphereUnitVecOne n hn : EuclideanSpace ℝ (Fin n))‖) ^ 2 = 1 + 2 * s ^ 2 * r ^ 2 := by
    rw [mul_pow, norm_sub_single_sq, sphereUnitVecOne_coord_zero hn, mul_zero, sub_zero]
    linear_combination hs2
  have hnn : 0 ≤ s * ‖r • EuclideanSpace.single (0 : Fin n) 1 -
      (sphereUnitVecOne n hn : EuclideanSpace ℝ (Fin n))‖ := mul_nonneg hs_pos.le (norm_nonneg _)
  nlinarith [mul_pos (sq_pos_of_pos hs_pos) (sq_pos_of_pos hr)]

private lemma scaling_diff_identity {s d r t α k : ℝ} (hs : 0 < s) (hd : 0 < d) :
    s ^ (α - (k + 1)) * ((r - t) * d ^ (α - (k + 2))) -
        s ^ ((2 : ℝ) - (k + 1)) * ((r - t) * d ^ ((2 : ℝ) - (k + 2))) =
      (s * d) ^ (-k) * (s * (r - t)) * ((s * d) ^ (α - 2) - 1) := by
  have h1 : s ^ (α - (k + 1)) * ((r - t) * d ^ (α - (k + 2))) =
      (s * (r - t)) * (s * d) ^ (α - (k + 2)) := by
    have hs_eq : s ^ (α - (k + 1)) = s * s ^ (α - (k + 2)) := by
      conv_lhs => rw [show α - (k + 1) = 1 + (α - (k + 2)) by ring, Real.rpow_add hs,
        Real.rpow_one]
    rw [hs_eq, Real.mul_rpow hs.le hd.le]; ring
  have h2 : s ^ ((2 : ℝ) - (k + 1)) * ((r - t) * d ^ ((2 : ℝ) - (k + 2))) =
      (s * (r - t)) * (s * d) ^ (-k) := by
    have hs_eq : s ^ ((2 : ℝ) - (k + 1)) = s * s ^ (-k) := by
      conv_lhs => rw [show (2 : ℝ) - (k + 1) = 1 + (-k) by ring, Real.rpow_add hs, Real.rpow_one]
    rw [show (2 : ℝ) - (k + 2) = -k by ring, hs_eq, Real.mul_rpow hs.le hd.le]; ring
  have hcomb : (s * d) ^ (-k) * (s * d) ^ (α - 2) = (s * d) ^ (α - (k + 2)) := by
    rw [← Real.rpow_add (mul_pos hs hd), show (-k) + (α - 2) = α - (k + 2) by ring]
  rw [h1, h2]; linear_combination -(s * (r - t)) * hcomb

private lemma pos_of_scaling_comparison {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α r : ℝ} (hα : 2 < α)
    (hr : 0 < r) (hr1 : r < 1) (k : ℝ) (w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (hw_cont : Continuous w) (hw_nn : ∀ y, 0 ≤ w y) (hw_e1 : 0 < w (sphereUnitVecOne n hn))
    (hint_α : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
        ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^
          (α - (k + 2)) * w y)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hint_2 : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
        ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^
          ((2 : ℝ) - (k + 2)) * w y)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (h2_nn : 0 ≤ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
        ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^
          ((2 : ℝ) - (k + 2)) * w y
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    0 < ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
        ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^
          (α - (k + 2)) * w y
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let s : ℝ := (√(1 - r ^ 2))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))
  let g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun p y ↦
    (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
      ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^
        (p - (k + 2)) * w y
  let Δ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun y ↦ s ^ (α - (k + 1)) * g α y - s ^ ((2 : ℝ) - (k + 1)) * g 2 y
  have hΔ_eq : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      let D := s * ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖
      let A := s * (r - (y : EuclideanSpace ℝ (Fin n)) 0)
      Δ y = D ^ (-k) * w y * (A * (D ^ (α - 2) - 1)) := fun y ↦ by
    have hid := scaling_diff_identity (r := r) (t := (y : EuclideanSpace ℝ (Fin n)) 0)
      (α := α) (k := k) hs_pos (norm_sub_single_pos_of_abs_lt_one (by rwa [abs_of_pos hr]) y)
    have hid' := congrArg (· * w y) hid
    dsimp only [Δ, g]; linear_combination hid'
  have hΔ_nn : ∀ y, 0 ≤ Δ y := fun y ↦ by
    rw [hΔ_eq y]; exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hw_nn y))
      (scaling_sign_mul_nonneg hα hr hr1 y)
  have hne : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := fun y ↦
    (norm_sub_single_pos_of_abs_lt_one (by rwa [abs_of_pos hr]) y).ne'
  have hΔ_cont : Continuous Δ := by
    have hg : ∀ p : ℝ, Continuous (g p) := fun p ↦
      ((continuous_const.sub ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).mul
        (Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (hne y))).mul hw_cont
    exact (continuous_const.mul (hg α)).sub (continuous_const.mul (hg 2))
  have hΔ_e1 : 0 < Δ (sphereUnitVecOne n hn) := by
    rw [hΔ_eq (sphereUnitVecOne n hn)]
    have hD_pos := mul_pos hs_pos (norm_sub_single_pos_of_abs_lt_one (by rwa [abs_of_pos hr])
      (sphereUnitVecOne n hn))
    have hpow_gt := Real.one_lt_rpow (sphereUnitVecOne_D_gt_one hn hr hr1) (sub_pos.mpr hα)
    have hA_pos : 0 < s * (r - (sphereUnitVecOne n hn : EuclideanSpace ℝ (Fin n)) 0) := by
      rw [sphereUnitVecOne_coord_zero hn, sub_zero]; exact mul_pos hs_pos hr
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hD_pos _) hw_e1)
      (mul_pos hA_pos (sub_pos.mpr hpow_gt))
  have hΔ_int_pos : 0 < ∫ y, Δ y ∂σ := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    rw [integral_pos_iff_support_of_nonneg hΔ_nn ((hint_α.const_mul _).sub (hint_2.const_mul _))]
    have hopen : IsOpen (Function.support Δ) :=
      (isClosed_singleton.isOpen_compl.preimage hΔ_cont : IsOpen (Δ ⁻¹' {0}ᶜ))
    exact (Measure.mem_support_iff_forall (sphereUnitVecOne n hn)).mp (by simp)
      (Function.support Δ) (hopen.mem_nhds hΔ_e1.ne')
  have hΔ_split : ∫ y, Δ y ∂σ =
      s ^ (α - (k + 1)) * ∫ y, g α y ∂σ - s ^ ((2 : ℝ) - (k + 1)) * ∫ y, g 2 y ∂σ := by
    dsimp only [Δ]; rw [integral_sub (hint_α.const_mul _) (hint_2.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hΔ_split] at hΔ_int_pos
  have hscaled_pos : 0 < s ^ (α - (k + 1)) * ∫ y, g α y ∂σ := by
    have : 0 ≤ s ^ ((2 : ℝ) - (k + 1)) * ∫ y, g 2 y ∂σ :=
      mul_nonneg (Real.rpow_nonneg hs_pos.le _) h2_nn
    linarith
  exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hs_pos _)).mp hscaled_pos

/-- **Positivity of `g_α`**: for `n ≥ 2`, `α > 2`, and `r > 0`,
`0 < sphIntG n α r`. -/
theorem sphIntG_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α r : ℝ} (hα : 2 < α) (hr : 0 < r) :
    0 < sphIntG n α r := by
  rcases lt_or_ge r 1 with hr1 | hr1
  · have hrew : ∀ p : ℝ, (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
            ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^
              (p - (2 + 2)) * (1 : ℝ)) =
        fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
            ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^
              (p - 4) := fun p ↦ funext fun _ ↦ by norm_num
    have hres := pos_of_scaling_comparison hn hα hr hr1 2 (fun _ ↦ (1 : ℝ)) continuous_const
      (fun _ ↦ zero_le_one) zero_lt_one
      (by rw [hrew]; exact integrable_sphIntG_integrand hα.le r)
      (by rw [hrew]; exact integrable_sphIntG_integrand le_rfl r)
      (by rw [hrew, ← sphIntG_def]; exact sphIntG_two_nonneg hn hr.le)
    rwa [hrew, ← sphIntG_def] at hres
  · exact sphIntG_pos_of_one_le hn hα.le hr1

/-- **Positivity of `G_α`**: for `n ≥ 2`, `α > 2`, and `r > 0`,
`0 < sphIntCapG n α r`. -/
theorem sphIntCapG_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α r : ℝ} (hα : 2 < α) (hr : 0 < r) :
    0 < sphIntCapG n α r := by
  rcases lt_or_ge r 1 with hr1 | hr1
  · let w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun y ↦ 1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2
    have hw_cont : Continuous w := continuous_const.sub
      (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).pow 2)
    have hrew : ∀ p : ℝ, (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
            ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^
              (p - (4 + 2)) * w y) =
        fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^
              (p - 6) * (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
            (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2) := fun p ↦ funext fun y ↦ by
      dsimp [w]; rw [show (4 : ℝ) + 2 = 6 by norm_num]; ring
    have hres := pos_of_scaling_comparison hn hα hr hr1 4 w hw_cont one_sub_coord_zero_sq_nonneg
      (by dsimp [w]; rw [sphereUnitVecOne_coord_zero hn]; norm_num)
      (by rw [hrew]; exact integrable_sphIntCapG_integrand hα.le r)
      (by rw [hrew]; exact integrable_sphIntCapG_integrand le_rfl r)
      (by rw [hrew, ← sphIntCapG_def]; exact sphIntCapG_two_nonneg hn hr.le)
    rwa [hrew, ← sphIntCapG_def] at hres
  · exact sphIntCapG_pos_of_one_le hn hα.le hr1


end Papers.arxiv_2107_11718
