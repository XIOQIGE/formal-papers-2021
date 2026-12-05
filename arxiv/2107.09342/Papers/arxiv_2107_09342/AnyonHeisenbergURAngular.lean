module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Majhi, Subir Ghosh, "Uncertainty
   Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation",
   arXiv:2107.09342 (v2), https://arxiv.org/abs/2107.09342, DOI:
   https://doi.org/10.1209/0295-5075/ad0670. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09342.AnyonHeisenbergUR

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Angular-Mode Counterexamples to the Radial Minimization Claims

Refutes `arXiv:2107.09342v2` (`EPL_clean.tex:246, 302`): for all `0 ≤ λ` and `0 < m`, the smooth
compactly supported `k = -1` angular mode `v₁(p) = ((p_x - i p_y) / r) φ(r)` strictly lowers both
the spatial uncertainty product `Δx² Δy²` (`EPL_clean.tex:246`) and the Heisenberg uncertainty
product `γ(v)` (`EPL_clean.tex:302`) below the radial mode `v₀(p) = φ(r)` at identical norm and
momentum dispersion.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_09342

open Complex Real MeasureTheory Set Filter
open scoped Topology ContDiff

/-! ## Pointwise Derivative Algebra and Berry-Connection Dispersion Difference -/

private lemma sq_add_sq_ne_zero {px py : ℝ} (hp : (px, py) ≠ (0, 0)) : px ^ 2 + py ^ 2 ≠ 0 :=
  fun h ↦ hp (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg px, sq_nonneg py]))
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg px, sq_nonneg py])))

private lemma rad_pos {px py : ℝ} (hp : (px, py) ≠ (0, 0)) : 0 < √(px ^ 2 + py ^ 2) :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (sq_add_sq_ne_zero hp).symm)

private lemma complex_rad_ne_zero {px py : ℝ} (hp : (px, py) ≠ (0, 0)) :
    (√(px ^ 2 + py ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rad_pos hp).ne'

private lemma hasDerivAt_rad_x {px py : ℝ} (hp : (px, py) ≠ (0, 0)) :
    HasDerivAt (fun x : ℝ ↦ √(x ^ 2 + py ^ 2)) (px / √(px ^ 2 + py ^ 2)) px := by
  convert ((hasDerivAt_pow 2 px).add_const (py ^ 2)).sqrt (sq_add_sq_ne_zero hp) using 1
  simp only [Nat.reduceSub, pow_one]; field_simp; ring

private lemma hasDerivAt_rad_y {px py : ℝ} (hp : (px, py) ≠ (0, 0)) :
    HasDerivAt (fun y : ℝ ↦ √(px ^ 2 + y ^ 2)) (py / √(px ^ 2 + py ^ 2)) py := by
  convert ((hasDerivAt_pow 2 py).const_add (px ^ 2)).sqrt (sq_add_sq_ne_zero hp) using 1
  simp only [Nat.reduceSub, pow_one]; field_simp; ring

private lemma hasDerivAt_phase_x {px py : ℝ} (hp : (px, py) ≠ (0, 0)) :
    HasDerivAt (fun x : ℝ ↦ ((x : ℂ) - I * (py : ℂ)) / (√(x ^ 2 + py ^ 2) : ℂ))
      ((I * (py : ℂ) / (√(px ^ 2 + py ^ 2) : ℂ) ^ 2) *
        (((px : ℂ) - I * (py : ℂ)) / (√(px ^ 2 + py ^ 2) : ℂ))) px := by
  have hnum : HasDerivAt (fun x : ℝ ↦ (x : ℂ) - I * (py : ℂ)) 1 px :=
    (hasDerivAt_id px).ofReal_comp.sub_const _
  refine (hnum.div (hasDerivAt_rad_x hp).ofReal_comp (complex_rad_ne_zero hp)).congr_deriv ?_
  have hr := complex_rad_ne_zero hp; push_cast; field_simp
  apply Complex.ext <;> simp [pow_two] <;>
    nlinarith [Real.mul_self_sqrt (add_nonneg (mul_self_nonneg px) (mul_self_nonneg py))]

private lemma hasDerivAt_phase_y {px py : ℝ} (hp : (px, py) ≠ (0, 0)) :
    HasDerivAt (fun y : ℝ ↦ ((px : ℂ) - I * (y : ℂ)) / (√(px ^ 2 + y ^ 2) : ℂ))
      ((-I * (px : ℂ) / (√(px ^ 2 + py ^ 2) : ℂ) ^ 2) *
        (((px : ℂ) - I * (py : ℂ)) / (√(px ^ 2 + py ^ 2) : ℂ))) py := by
  have hnum : HasDerivAt (fun y : ℝ ↦ (px : ℂ) - I * (y : ℂ)) (-I) py := by
    rw [show (fun y : ℝ ↦ (px : ℂ) - I * (y : ℂ)) = fun y : ℝ ↦ (px : ℂ) + (-I) * (y : ℂ) from
      funext fun y ↦ by ring]
    simpa using ((hasDerivAt_id py).ofReal_comp.const_mul (-I)).const_add (px : ℂ)
  refine (hnum.div (hasDerivAt_rad_y hp).ofReal_comp (complex_rad_ne_zero hp)).congr_deriv ?_
  have hr := complex_rad_ne_zero hp; push_cast; field_simp
  apply Complex.ext <;> simp [pow_two] <;>
    nlinarith [Real.mul_self_sqrt (add_nonneg (mul_self_nonneg px) (mul_self_nonneg py))]

private lemma norm_sq_phase {px py : ℝ} (hp : (px, py) ≠ (0, 0)) :
    ‖(((px : ℂ) - I * (py : ℂ)) / (√(px ^ 2 + py ^ 2) : ℂ))‖ ^ 2 = 1 := by
  rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_ofReal]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, zero_mul, one_mul, zero_sub]
  rw [Real.mul_self_sqrt (by positivity)]; have hpp := sq_add_sq_ne_zero hp; field_simp; ring

private lemma norm_sq_unit_mul_ri {u : ℂ} (hu : ‖u‖ ^ 2 = 1) (a b : ℝ) :
    ‖u * ((a : ℂ) + I * (b : ℂ))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_mul, mul_pow, hu, one_mul, Complex.sq_norm, Complex.normSq_apply]; simp; ring

private lemma norm_sq_real_covar {a b c : ℝ} :
    ‖(a : ℂ) + I * (b : ℂ) * (c : ℂ)‖ ^ 2 = a ^ 2 + (b * c) ^ 2 := by
  have h := norm_sq_unit_mul_ri (u := 1) (by norm_num) a (b * c)
  rwa [one_mul, Complex.ofReal_mul, ← mul_assoc] at h

/-- Pointwise covariant dispersion difference between the `k = -1` angular mode
`v₁(p) = ((p_x - i p_y) / r) φ(r)` and the purely radial mode `v₀(p) = φ(r)` away from `0`. -/
theorem angular_mode_covarDispersion_diff {lam m : ℝ}
    {φ : ℝ → ℝ} {px py : ℝ} (hp : (px, py) ≠ (0, 0))
    (hφ : DifferentiableAt ℝ φ √(px ^ 2 + py ^ 2)) :
    let r := √(px ^ 2 + py ^ 2)
    let E := energy2D m px py
    let B := (E * lam + m) / (E * m * (E + m))
    let v₀ : ℝ × ℝ → ℂ := fun p ↦ ((φ √(p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ)
    let v₁ : ℝ × ℝ → ℂ := fun p ↦
      (((p.1 : ℂ) - I * (p.2 : ℂ)) / (√(p.1 ^ 2 + p.2 ^ 2) : ℂ)) * v₀ p
    (covarDispersionX lam m px py (v₁ (px, py)) (deriv (fun x ↦ v₁ (x, py)) px) +
      covarDispersionY lam m px py (v₁ (px, py)) (deriv (fun y ↦ v₁ (px, y)) py)) -
    (covarDispersionX lam m px py (v₀ (px, py)) (deriv (fun x ↦ v₀ (x, py)) px) +
      covarDispersionY lam m px py (v₀ (px, py)) (deriv (fun y ↦ v₀ (px, y)) py)) =
      (1 / r ^ 2 - 2 * B) * φ r ^ 2 := by
  intro r E B v₀ v₁
  set φ' := deriv φ r; set u₀ : ℂ := ((px : ℂ) - I * (py : ℂ)) / (r : ℂ)
  have hφd : HasDerivAt φ φ' r := hφ.hasDerivAt
  have hv0x : HasDerivAt (fun x ↦ v₀ (x, py)) ((px / r * φ' : ℝ) : ℂ) px :=
    ((hφd.comp px (hasDerivAt_rad_x hp)).ofReal_comp).congr_deriv (by push_cast; ring)
  have hv0y : HasDerivAt (fun y ↦ v₀ (px, y)) ((py / r * φ' : ℝ) : ℂ) py :=
    ((hφd.comp py (hasDerivAt_rad_y hp)).ofReal_comp).congr_deriv (by push_cast; ring)
  have hv1x : HasDerivAt (fun x ↦ v₁ (x, py))
      (u₀ * ((px / r * φ' : ℝ) : ℂ) + (I * (py : ℂ) / (r : ℂ) ^ 2 * u₀) * (φ r : ℂ)) px :=
    ((hasDerivAt_phase_x hp).mul hv0x).congr_deriv (by dsimp only [v₀, u₀, r]; ring)
  have hv1y : HasDerivAt (fun y ↦ v₁ (px, y))
      (u₀ * ((py / r * φ' : ℝ) : ℂ) + (-I * (px : ℂ) / (r : ℂ) ^ 2 * u₀) * (φ r : ℂ)) py :=
    ((hasDerivAt_phase_y hp).mul hv0y).congr_deriv (by dsimp only [v₀, u₀, r]; ring)
  have hr0 : r ≠ 0 := (rad_pos hp).ne'; have hrC : (r : ℂ) ≠ 0 := complex_rad_ne_zero hp
  have hu2 : ‖u₀‖ ^ 2 = 1 := norm_sq_phase hp
  have hv1_norm : ‖v₁ (px, py)‖ ^ 2 = φ r ^ 2 := by
    change ‖u₀ * (φ r : ℂ)‖ ^ 2 = φ r ^ 2
    rw [norm_mul, mul_pow, hu2, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hv0_norm : ‖v₀ (px, py)‖ ^ 2 = φ r ^ 2 := by
    change ‖(φ r : ℂ)‖ ^ 2 = φ r ^ 2; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hAx : berryConnX lam m px py = -B * py := by rw [berryConnX_apply]; dsimp [B, E]; ring
  have hAy : berryConnY lam m px py = B * px := by rw [berryConnY_apply]; dsimp [B, E]; ring
  have hdx1 : ‖deriv (fun x ↦ v₁ (x, py)) px + I * (berryConnX lam m px py : ℂ) * v₁ (px, py)‖ ^ 2 =
      (px / r * φ') ^ 2 + (py * (1 / r ^ 2 - B) * φ r) ^ 2 := by
    rw [hv1x.deriv, hAx, show u₀ * ((px / r * φ' : ℝ) : ℂ) +
      (I * (py : ℂ) / (r : ℂ) ^ 2 * u₀) * (φ r : ℂ) + I * ((-B * py : ℝ) : ℂ) *
      (u₀ * (φ r : ℂ)) = u₀ * (((px / r * φ' : ℝ) : ℂ) +
      I * ((py * (1 / r ^ 2 - B) * φ r : ℝ) : ℂ)) by push_cast; field_simp; ring]
    exact norm_sq_unit_mul_ri hu2 _ _
  have hdy1 : ‖deriv (fun y ↦ v₁ (px, y)) py + I * (berryConnY lam m px py : ℂ) * v₁ (px, py)‖ ^ 2 =
      (py / r * φ') ^ 2 + (-(px * (1 / r ^ 2 - B) * φ r)) ^ 2 := by
    rw [hv1y.deriv, hAy, show u₀ * ((py / r * φ' : ℝ) : ℂ) +
      (-I * (px : ℂ) / (r : ℂ) ^ 2 * u₀) * (φ r : ℂ) + I * ((B * px : ℝ) : ℂ) *
      (u₀ * (φ r : ℂ)) = u₀ * (((py / r * φ' : ℝ) : ℂ) +
      I * ((-(px * (1 / r ^ 2 - B) * φ r) : ℝ) : ℂ)) by push_cast; field_simp; ring]
    exact norm_sq_unit_mul_ri hu2 _ _
  have hdx0 : ‖deriv (fun x ↦ v₀ (x, py)) px + I * (berryConnX lam m px py : ℂ) * v₀ (px, py)‖ ^ 2 =
      (px / r * φ') ^ 2 + (-B * py * φ r) ^ 2 := by rw [hv0x.deriv, hAx]; exact norm_sq_real_covar
  have hdy0 : ‖deriv (fun y ↦ v₀ (px, y)) py + I * (berryConnY lam m px py : ℂ) * v₀ (px, py)‖ ^ 2 =
      (py / r * φ') ^ 2 + (B * px * φ r) ^ 2 := by rw [hv0y.deriv, hAy]; exact norm_sq_real_covar
  rw [covarDispersionX_eq_metric, covarDispersionY_eq_metric, covarDispersionX_eq_metric,
    covarDispersionY_eq_metric, hdx1, hdy1, hdx0, hdy0, hv1_norm, hv0_norm]
  have hsq : px ^ 2 + py ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  calc _ = ((px ^ 2 + py ^ 2) * ((1 / r ^ 2 - B) ^ 2 - B ^ 2)) * φ r ^ 2 := by ring
    _ = r ^ 2 * ((1 / r ^ 2 - B) ^ 2 - B ^ 2) * φ r ^ 2 := by rw [hsq]
    _ = (1 / r ^ 2 - 2 * B) * φ r ^ 2 := by field_simp; ring

/-! ## Smoothness, Support, and Strict HUR Reduction for the `k = -1` Angular Mode -/

private lemma continuous_berry_metric_prod {lam m : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ ↦ berryConnX lam m p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ berryConnY lam m p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ quantumMetricXX lam m p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ quantumMetricYY lam m p.1 p.2) := by
  have hE : Continuous (fun p : ℝ × ℝ ↦ energy2D m p.1 p.2) := by simp_rw [energy2D_def]; fun_prop
  have hE0 : ∀ p : ℝ × ℝ, 0 < energy2D m p.1 p.2 := fun p ↦ energy2D_pos hm p.1 p.2
  have hEa : ∀ p : ℝ × ℝ, 0 < energy2D m p.1 p.2 + m := fun p ↦ energy2D_add_pos hm p.1 p.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    [simp_rw [berryConnX_def]; simp_rw [berryConnY_def];
      simp_rw [quantumMetricXX_def]; simp_rw [quantumMetricYY_def]] <;>
    refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_ <;>
    (have := hE0 p; have := hEa p; positivity)

private lemma partial_deriv_cont {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ ∞ v) :
    (Continuous fun p : ℝ × ℝ ↦ deriv (fun x ↦ v (x, p.2)) p.1) ∧
    Continuous fun p : ℝ × ℝ ↦ deriv (fun y ↦ v (p.1, y)) p.2 := by
  have hdf := hv.differentiable (by simp); have hc := hv.continuous_fderiv (by simp)
  refine ⟨?_, ?_⟩
  · rw [show (fun p : ℝ × ℝ ↦ deriv (fun x ↦ v (x, p.2)) p.1) = fun p ↦ fderiv ℝ v p (1, 0) from
      funext fun (p : ℝ × ℝ) ↦ ((hdf p).hasFDerivAt.comp_hasDerivAt p.1
        (show HasDerivAt (fun x : ℝ ↦ (x, p.2)) (1, 0) p.1 from
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv]
    exact hc.clm_apply continuous_const
  · rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ v (p.1, y)) p.2) = fun p ↦ fderiv ℝ v p (0, 1) from
      funext fun (p : ℝ × ℝ) ↦ ((hdf p).hasFDerivAt.comp_hasDerivAt p.2
        (show HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 from
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv]
    exact hc.clm_apply continuous_const

private lemma partial_deriv_zero_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {v : ℝ × ℝ → ℂ}
    (hv : ∀ p ∈ U, v p = 0) {p : ℝ × ℝ} (hp : p ∈ U) :
    deriv (fun x ↦ v (x, p.2)) p.1 = 0 ∧ deriv (fun y ↦ v (p.1, y)) p.2 = 0 :=
  ⟨((hasDerivAt_const p.1 (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem
    ((by fun_prop : ContinuousAt (fun x : ℝ ↦ (x, p.2)) p.1) (hU.mem_nhds hp))
    fun x hx ↦ hv (x, p.2) hx)).deriv,
  ((hasDerivAt_const p.2 (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem
    ((by fun_prop : ContinuousAt (fun y : ℝ ↦ (p.1, y)) p.2) (hU.mem_nhds hp))
    fun y hy ↦ hv (p.1, y) hy)).deriv⟩

private lemma covarDispersion_bundle {lam m R : ℝ} (hm : 0 < m) {v : ℝ × ℝ → ℂ}
    (hv_cd : ContDiff ℝ ∞ v) (hv_box : ∀ p ∉ Icc (-R) R ×ˢ Icc (-R) R, v p = 0) :
    let X := fun p : ℝ × ℝ ↦ covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1)
    let Y := fun p : ℝ × ℝ ↦ covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2)
    Integrable X ∧ Integrable Y ∧ Continuous (fun p ↦ X p + Y p) ∧
      HasCompactSupport (fun p ↦ X p + Y p) := by
  intro X Y
  obtain ⟨hAx, hAy, hgxx, hgyy⟩ := continuous_berry_metric_prod (lam := lam) hm
  obtain ⟨hvx, hvy⟩ := partial_deriv_cont hv_cd; have hv_cont := hv_cd.continuous
  have hopen : IsOpen (Icc (-R) R ×ˢ Icc (-R) R)ᶜ := (isClosed_Icc.prod isClosed_Icc).isOpen_compl
  have hK : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  have hXc : Continuous X := by dsimp [X]; simp only [covarDispersionX_eq_metric]; fun_prop
  have hYc : Continuous Y := by dsimp [Y]; simp only [covarDispersionY_eq_metric]; fun_prop
  have hXcs : HasCompactSupport X := HasCompactSupport.of_support_subset_isCompact hK fun p hp ↦ by
    by_contra hn; obtain ⟨hdx, _⟩ := partial_deriv_zero_on hopen hv_box hn
    exact hp (by simp [X, hv_box p hn, hdx])
  have hYcs : HasCompactSupport Y := HasCompactSupport.of_support_subset_isCompact hK fun p hp ↦ by
    by_contra hn; obtain ⟨_, hdy⟩ := partial_deriv_zero_on hopen hv_box hn
    exact hp (by simp [Y, hv_box p hn, hdy])
  exact ⟨hXc.integrable_of_hasCompactSupport hXcs, hYc.integrable_of_hasCompactSupport hYcs,
    hXc.add hYc, hXcs.add hYcs⟩

private lemma two_mul_berry_sub_inv_sq_pos {lam m r : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (hr : 2 * m < r) :
    let E := energy2D m r 0; let B := (E * lam + m) / (E * m * (E + m))
    0 < 2 * B - 1 / r ^ 2 := by
  intro E B
  have hE : 0 < E := energy2D_pos hm r 0; have hEadd : 0 < E + m := energy2D_add_pos hm r 0
  have hE2 : E ^ 2 = m ^ 2 + r ^ 2 := by rw [energy2D_sq]; ring
  have hE_gt : 2 * m < E := by nlinarith
  have hr2 : r ^ 2 = (E - m) * (E + m) := by nlinarith
  have hid : 2 * B - 1 / r ^ 2 =
      (2 * E * lam * (E - m) + m * (E - 2 * m)) / (E * m * r ^ 2) := by
    dsimp [B]; have hr0 : r ≠ 0 := by linarith
    field_simp; rw [hr2]; ring
  rw [hid]
  have h1 : 0 ≤ 2 * E * lam * (E - m) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE.le) hlam) (by linarith)
  have hnum : 0 < 2 * E * lam * (E - m) + m * (E - 2 * m) := by
    linarith [mul_pos hm (show 0 < E - 2 * m by linarith)]
  have hr0 : 0 < r := by linarith
  positivity

/-- Explicit smooth compactly supported `k = -1` angular mode `v₁` strictly lowering the
Jackiw-Nair anyon HUR product `γ(v)` below the radial mode `v₀` at fixed norm and momentum
dispersion, refuting the claim in `arXiv:2107.09342v2` (`EPL_clean.tex:302`). -/
theorem exists_angular_mode_hur_lt {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) :
    ∃ (v₀ v₁ : ℝ × ℝ → ℂ) (v_rad : ℝ → ℂ),
      ContDiff ℝ ∞ v₀ ∧ HasCompactSupport v₀ ∧
      ContDiff ℝ ∞ v₁ ∧ HasCompactSupport v₁ ∧
      (∀ px py : ℝ, v₀ (px, py) = v_rad √(px ^ 2 + py ^ 2)) ∧
      (∀ r : ℝ, (v_rad r).im = 0) ∧
      (∀ px py : ℝ, (px, py) ≠ (0, 0) →
        v₁ (px, py) =
          (((px : ℂ) - I * (py : ℂ)) / (√(px ^ 2 + py ^ 2) : ℂ)) * v₀ (px, py)) ∧
      0 < anyonNormSq v₀ ∧ anyonNormSq v₁ = anyonNormSq v₀ ∧
      0 < anyonMomDispersionSq v₀ ∧ anyonMomDispersionSq v₁ = anyonMomDispersionSq v₀ ∧
      anyonDispersionR lam m v₁ < anyonDispersionR lam m v₀ ∧
      anyonHURProduct lam m v₁ < anyonHURProduct lam m v₀ := by
  let b : ContDiffBump (5 * m / 2) := ⟨m / 4, m / 2, by positivity, by linarith⟩
  let φ : ℝ → ℝ := b; let v_rad : ℝ → ℂ := fun r ↦ ((φ r : ℝ) : ℂ)
  let v₀ : ℝ × ℝ → ℂ := fun p ↦ ((φ √(p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ)
  let v₁ : ℝ × ℝ → ℂ := fun p ↦
    (((p.1 : ℂ) - I * (p.2 : ℂ)) / (√(p.1 ^ 2 + p.2 ^ 2) : ℂ)) * v₀ p
  have hφ_out : ∀ r, r ≤ 2 * m ∨ 3 * m ≤ r → φ r = 0 := fun r hr ↦ by
    refine b.zero_of_le_dist ?_; rw [show b.rOut = m / 2 from rfl, Real.dist_eq]
    rcases hr with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hφ_mid : φ (5 * m / 2) = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hball0 : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) m, v₀ p = 0 ∧ v₁ p = 0 := fun p hp ↦ by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hp
    have h1 := abs_lt.mp ((le_max_left _ _).trans_lt hp)
    have h2 := abs_lt.mp ((le_max_right _ _).trans_lt hp)
    have hrad : √(p.1 ^ 2 + p.2 ^ 2) ≤ 2 * m := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
    have hv0p : v₀ p = 0 := by simp [v₀, hφ_out _ (Or.inl hrad)]
    exact ⟨hv0p, by simp [v₁, hv0p]⟩
  have hbox_out : ∀ p : ℝ × ℝ, p ∉ Icc (-(3 * m)) (3 * m) ×ˢ Icc (-(3 * m)) (3 * m) →
      v₀ p = 0 ∧ v₁ p = 0 := fun p hp ↦ by
    have hrad : 3 * m ≤ √(p.1 ^ 2 + p.2 ^ 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      simp only [mem_prod, mem_Icc, not_and_or, not_le] at hp
      rcases hp with (h | h) | (h | h) <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have hv0p : v₀ p = 0 := by simp [v₀, hφ_out _ (Or.inr hrad)]
    exact ⟨hv0p, by simp [v₁, hv0p]⟩
  have hrad_cd : ∀ p : ℝ × ℝ, p ∉ Metric.ball (0 : ℝ × ℝ) m →
      p ≠ (0, 0) ∧ ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ √(q.1 ^ 2 + q.2 ^ 2)) p := fun p hp ↦
    let hp0 : p ≠ (0, 0) := fun h ↦ hp (by simpa [h] using hm)
    ⟨hp0, ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt.sqrt (sq_add_sq_ne_zero hp0)⟩
  have hcd_ball {w : ℝ × ℝ → ℂ} (hw0 : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) m, w p = 0)
      (hw1 : ∀ p ∉ Metric.ball (0 : ℝ × ℝ) m, ContDiffAt ℝ ∞ w p) : ContDiff ℝ ∞ w :=
    contDiff_iff_contDiffAt.mpr fun p ↦ by
      by_cases hp : p ∈ Metric.ball (0 : ℝ × ℝ) m
      · exact contDiffAt_const.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) hw0)
      · exact hw1 p hp
  have hv₀_cd : ContDiff ℝ ∞ v₀ := hcd_ball (fun q hq ↦ (hball0 q hq).1) fun p hp ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (b.contDiff.contDiffAt.comp p (hrad_cd p hp).2)
  have hv₁_cd : ContDiff ℝ ∞ v₁ := hcd_ball (fun q hq ↦ (hball0 q hq).2) fun p hp ↦ by
    obtain ⟨hp0, hrad⟩ := hrad_cd p hp
    have hnum : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ (q.1 : ℂ) - I * (q.2 : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffAt.sub
        (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffAt)
    dsimp only [v₁]; simp_rw [div_eq_mul_inv]
    exact (hnum.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hrad).inv
      (complex_rad_ne_zero hp0))).mul hv₀_cd.contDiffAt
  have hK : IsCompact (Icc (-(3 * m)) (3 * m) ×ˢ Icc (-(3 * m)) (3 * m)) :=
    isCompact_Icc.prod isCompact_Icc
  have hcs_box {α : Type} [Zero α] (f : ℝ × ℝ → α)
      (hf : ∀ p ∉ Icc (-(3 * m)) (3 * m) ×ˢ Icc (-(3 * m)) (3 * m), f p = 0) :
      HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hK fun p hp ↦ by by_contra hn; exact hp (hf p hn)
  have hv₀_cs := hcs_box v₀ fun p hn ↦ (hbox_out p hn).1
  have hv₁_cs := hcs_box v₁ fun p hn ↦ (hbox_out p hn).2
  have hnorm_pt : ∀ p : ℝ × ℝ, ‖v₁ p‖ ^ 2 = ‖v₀ p‖ ^ 2 := fun p ↦ by
    by_cases hp : p = (0, 0)
    · subst hp; have h0 := hball0 (0, 0) (by simpa using hm); rw [h0.1, h0.2]
    · change ‖(((p.1 : ℂ) - I * (p.2 : ℂ)) / (√(p.1 ^ 2 + p.2 ^ 2) : ℂ)) * v₀ p‖ ^ 2 = ‖v₀ p‖ ^ 2
      rw [norm_mul, mul_pow, norm_sq_phase hp, one_mul]
  have hnorm_eq : anyonNormSq v₁ = anyonNormSq v₀ := by simp only [anyonNormSq_apply, hnorm_pt]
  have hmom_eq : anyonMomDispersionSq v₁ = anyonMomDispersionSq v₀ := by
    simp only [anyonMomDispersionSq_apply, hnorm_pt, hnorm_eq]
  let p₀ : ℝ × ℝ := (5 * m / 2, 0)
  have hrp₀ : √(p₀.1 ^ 2 + p₀.2 ^ 2) = 5 * m / 2 := by
    simp [p₀, Real.sqrt_sq (by positivity : 0 ≤ 5 * m / 2)]
  have hp₀_norm : ‖v₀ p₀‖ ^ 2 = 1 := by
    simp only [v₀, hrp₀, hφ_mid, Complex.ofReal_one, norm_one, one_pow]
  have hcs_norm := hcs_box (fun p ↦ ‖v₀ p‖ ^ 2) fun p hn ↦ by simp [(hbox_out p hn).1]
  have hv₀_cont := hv₀_cd.continuous
  have hnorm_pos : 0 < anyonNormSq v₀ := anyonNormSq_apply v₀ ▸
    Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := p₀)
      (by fun_prop) hcs_norm (fun _ ↦ by positivity) (by rw [hp₀_norm]; norm_num)
  have hmom_pos : 0 < anyonMomDispersionSq v₀ := anyonMomDispersionSq_apply v₀ ▸
    div_pos (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := p₀)
      (by fun_prop) hcs_norm.mul_left (fun _ ↦ by positivity)
      (by rw [hp₀_norm, mul_one]; dsimp only [p₀]; positivity)) hnorm_pos
  obtain ⟨hi_X₀, hi_Y₀, hD₀_cont, hD₀_cs⟩ := covarDispersion_bundle (lam := lam) (R := 3 * m) hm
    hv₀_cd fun p hp ↦ (hbox_out p hp).1
  obtain ⟨hi_X₁, hi_Y₁, hD₁_cont, hD₁_cs⟩ := covarDispersion_bundle (lam := lam) (R := 3 * m) hm
    hv₁_cd fun p hp ↦ (hbox_out p hp).2
  let D₀ : ℝ × ℝ → ℝ := fun p ↦
    covarDispersionX lam m p.1 p.2 (v₀ p) (deriv (fun x ↦ v₀ (x, p.2)) p.1) +
    covarDispersionY lam m p.1 p.2 (v₀ p) (deriv (fun y ↦ v₀ (p.1, y)) p.2)
  let D₁ : ℝ × ℝ → ℝ := fun p ↦
    covarDispersionX lam m p.1 p.2 (v₁ p) (deriv (fun x ↦ v₁ (x, p.2)) p.1) +
    covarDispersionY lam m p.1 p.2 (v₁ p) (deriv (fun y ↦ v₁ (p.1, y)) p.2)
  have hdiff_pt : ∀ p ≠ (0, 0), D₀ p - D₁ p =
      (2 * ((energy2D m p.1 p.2 * lam + m) /
        (energy2D m p.1 p.2 * m * (energy2D m p.1 p.2 + m))) -
        1 / √(p.1 ^ 2 + p.2 ^ 2) ^ 2) * φ √(p.1 ^ 2 + p.2 ^ 2) ^ 2 := fun p hp0 ↦ by
    have hdiff := angular_mode_covarDispersion_diff (lam := lam) (m := m) (φ := φ) hp0
      ((b.contDiff (n := 1)).differentiable one_ne_zero _)
    dsimp only at hdiff; dsimp only [D₀, D₁]; linarith
  have hdiff_nn : ∀ p : ℝ × ℝ, 0 ≤ D₀ p - D₁ p := fun p ↦ by
    by_cases hp : p ∈ Metric.ball (0 : ℝ × ℝ) m
    · obtain ⟨hdx0, hdy0⟩ := partial_deriv_zero_on Metric.isOpen_ball (fun q h ↦ (hball0 q h).1) hp
      obtain ⟨hdx1, hdy1⟩ := partial_deriv_zero_on Metric.isOpen_ball (fun q h ↦ (hball0 q h).2) hp
      simp [D₀, D₁, (hball0 p hp).1, (hball0 p hp).2, hdx0, hdy0, hdx1, hdy1]
    · rw [hdiff_pt p (hrad_cd p hp).1]
      rcases le_or_gt √(p.1 ^ 2 + p.2 ^ 2) (2 * m) with hrle | hrgt
      · simp [hφ_out _ (Or.inl hrle)]
      · have hpos := two_mul_berry_sub_inv_sq_pos hlam hm hrgt
        dsimp only at hpos; rw [energy2D_rad_norm] at hpos; exact mul_nonneg hpos.le (sq_nonneg _)
  have hp₀_diff : D₀ p₀ - D₁ p₀ ≠ 0 := by
    rw [hdiff_pt p₀ (by simp [p₀, hm.ne']), hrp₀, hφ_mid, one_pow, mul_one]
    have hpos := two_mul_berry_sub_inv_sq_pos hlam hm (r := 5 * m / 2) (by linarith)
    dsimp only at hpos; exact hpos.ne'
  have hD₁_lt_D₀ : ∫ p : ℝ × ℝ, D₁ p < ∫ p : ℝ × ℝ, D₀ p := by
    have hint : 0 < ∫ p : ℝ × ℝ, (D₀ p - D₁ p) :=
      (hD₀_cont.sub hD₁_cont).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (hD₀_cs.sub hD₁_cs) hdiff_nn hp₀_diff
    have hsub : ∫ p : ℝ × ℝ, (D₀ p - D₁ p) = (∫ p : ℝ × ℝ, D₀ p) - ∫ p : ℝ × ℝ, D₁ p :=
      integral_sub (hi_X₀.add hi_Y₀) (hi_X₁.add hi_Y₁)
    linarith
  have hR₁_nn : 0 ≤ anyonDispersionR lam m v₁ := by
    rw [anyonDispersionR_apply, anyonDispersionX_apply, anyonDispersionY_apply, hnorm_eq]
    refine add_nonneg (div_nonneg (integral_nonneg fun p ↦ ?_) hnorm_pos.le)
      (div_nonneg (integral_nonneg fun p ↦ ?_) hnorm_pos.le) <;>
      [rw [covarDispersionX_eq_metric]; rw [covarDispersionY_eq_metric]] <;>
      [have := (quantumMetricXX_pos hlam hm p.1 p.2).le;
       have := (quantumMetricYY_pos hlam hm p.1 p.2).le] <;> positivity
  have hR_lt : anyonDispersionR lam m v₁ < anyonDispersionR lam m v₀ := by
    simp only [anyonDispersionR_apply, anyonDispersionX_apply, anyonDispersionY_apply, hnorm_eq,
      ← add_div, ← integral_add hi_X₁ hi_Y₁, ← integral_add hi_X₀ hi_Y₀]
    exact div_lt_div_of_pos_right hD₁_lt_D₀ hnorm_pos
  have hHUR_lt : anyonHURProduct lam m v₁ < anyonHURProduct lam m v₀ := by
    rw [anyonHURProduct_apply, anyonHURProduct_apply, hmom_eq]
    exact Real.sqrt_lt_sqrt (mul_nonneg hR₁_nn hmom_pos.le) (mul_lt_mul_of_pos_right hR_lt hmom_pos)
  exact ⟨v₀, v₁, v_rad, hv₀_cd, hv₀_cs, hv₁_cd, hv₁_cs, fun _ _ ↦ rfl,
    fun _ ↦ Complex.ofReal_im _, fun _ _ _ ↦ rfl,
    hnorm_pos, hnorm_eq, hmom_pos, hmom_eq, hR_lt, hHUR_lt⟩

/-- Explicit smooth compactly supported `k = -1` angular mode `v₁` strictly lowering the
Jackiw-Nair anyon spatial uncertainty product `Δx² Δy²` below the radial mode `v₀` at fixed norm
and momentum dispersion, refuting the angular minimization claim in `arXiv:2107.09342v2`
(`EPL_clean.tex:246`). -/
theorem exists_angular_mode_nc_prod_lt {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) :
    ∃ (v₀ v₁ : ℝ × ℝ → ℂ) (v_rad : ℝ → ℂ),
      ContDiff ℝ ∞ v₀ ∧ HasCompactSupport v₀ ∧
      ContDiff ℝ ∞ v₁ ∧ HasCompactSupport v₁ ∧
      (∀ px py : ℝ, v₀ (px, py) = v_rad √(px ^ 2 + py ^ 2)) ∧
      (∀ r : ℝ, (v_rad r).im = 0) ∧
      (∀ px py : ℝ, (px, py) ≠ (0, 0) →
        v₁ (px, py) =
          (((px : ℂ) - I * (py : ℂ)) / (√(px ^ 2 + py ^ 2) : ℂ)) * v₀ (px, py)) ∧
      0 < anyonNormSq v₀ ∧ anyonNormSq v₁ = anyonNormSq v₀ ∧
      0 < anyonMomDispersionSq v₀ ∧ anyonMomDispersionSq v₁ = anyonMomDispersionSq v₀ ∧
      anyonDispersionX lam m v₁ * anyonDispersionY lam m v₁ <
        anyonDispersionX lam m v₀ * anyonDispersionY lam m v₀ := by
  obtain ⟨v₀, v₁, v_rad, hv₀_cd, hv₀_cs, hv₁_cd, hv₁_cs, hv₀_eq, hv_rad_im, hv₁_eq, hnorm_pos,
    hnorm_eq, hmom_pos, hmom_eq, hR_lt, _⟩ := exists_angular_mode_hur_lt hlam hm
  let w_rad : ℝ → ℂ := fun r ↦ v₀ (r, 0)
  have hw_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v₀ (px, py) = w_rad √(px ^ 2 + py ^ 2) := by
    intro px py _
    dsimp only [w_rad]
    rw [hv₀_eq px py, hv₀_eq √(px ^ 2 + py ^ 2) 0, zero_pow (by norm_num), add_zero,
      Real.sq_sqrt (add_nonneg (sq_nonneg px) (sq_nonneg py))]
  have hw_cd : ContDiff ℝ ∞ w_rad := hv₀_cd.comp (contDiff_id.prodMk contDiff_const)
  have hw_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt w_rad (deriv w_rad r) r := fun r _ ↦
    (hw_cd.differentiable (by simp) r).hasDerivAt
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp
    hv₀_cs.isCompact.isBounded
  have hw_supp : ∀ r : ℝ, r ∉ Metric.closedBall (0 : ℝ) R → w_rad r = 0 := fun r hr ↦ by
    refine image_eq_zero_of_notMem_tsupport (f := v₀) (x := (r, 0)) fun hmem ↦ ?_
    have hball := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg r)] at hball
    exact hr (by simpa [Metric.mem_closedBall, dist_zero_right] using hball)
  have hw_tsupp : tsupport w_rad ⊆ Metric.closedBall (0 : ℝ) R :=
    closure_minimal (fun r hr ↦ by by_contra hnot; exact hr (hw_supp r hnot))
      Metric.isClosed_closedBall
  have hdw_tsupp : tsupport (deriv w_rad) ⊆ Metric.closedBall (0 : ℝ) R :=
    tsupport_deriv_subset.trans hw_tsupp
  have hw0 : IntegrableOn (fun r ↦ r * ‖w_rad r‖ ^ 2) (Ioi 0) :=
    (Continuous.integrable_of_hasCompactSupport
      (continuous_id.mul (hw_cd.continuous.norm.pow 2))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
        fun r hr ↦ by by_contra hnot; exact hr (by simp [hw_supp r hnot]))).integrableOn
  have hw1_cont : Continuous (deriv w_rad) := (hw_cd.of_le (by simp)).continuous_deriv_one
  have hw1 : IntegrableOn (fun r ↦ r * ‖deriv w_rad r‖ ^ 2) (Ioi 0) :=
    (Continuous.integrable_of_hasCompactSupport
      (continuous_id.mul (hw1_cont.norm.pow 2))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
        fun r hr ↦ by
          by_contra hnot
          have hd0 : deriv w_rad r = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hdw_tsupp h)
          exact hr (by simp [hd0]))).integrableOn
  obtain ⟨_, hy_eq, _⟩ := anyonDispersion_radial hlam hm hw_eq hw_deriv hw0 hw1
  have hR₁_nn : 0 ≤ anyonDispersionR lam m v₁ := by
    rw [anyonDispersionR_apply, anyonDispersionX_apply, anyonDispersionY_apply, hnorm_eq]
    refine add_nonneg (div_nonneg (integral_nonneg fun p ↦ ?_) hnorm_pos.le)
      (div_nonneg (integral_nonneg fun p ↦ ?_) hnorm_pos.le) <;>
      [rw [covarDispersionX_eq_metric]; rw [covarDispersionY_eq_metric]] <;>
      [have := (quantumMetricXX_pos hlam hm p.1 p.2).le;
       have := (quantumMetricYY_pos hlam hm p.1 p.2).le] <;> positivity
  have hprod_lt :
      anyonDispersionX lam m v₁ * anyonDispersionY lam m v₁ <
        anyonDispersionX lam m v₀ * anyonDispersionY lam m v₀ := by
    have hR0 : anyonDispersionR lam m v₀ = 2 * anyonDispersionX lam m v₀ := by
      rw [anyonDispersionR_apply, hy_eq]; ring
    have hR1 : anyonDispersionR lam m v₁ =
        anyonDispersionX lam m v₁ + anyonDispersionY lam m v₁ := anyonDispersionR_apply lam m v₁
    have hsum_sq :
        (anyonDispersionX lam m v₁ + anyonDispersionY lam m v₁) ^ 2 <
          (2 * anyonDispersionX lam m v₀) ^ 2 := by
      have hsub : 0 < 2 * anyonDispersionX lam m v₀ -
          (anyonDispersionX lam m v₁ + anyonDispersionY lam m v₁) := by linarith
      have hadd : 0 < 2 * anyonDispersionX lam m v₀ +
          (anyonDispersionX lam m v₁ + anyonDispersionY lam m v₁) := by linarith
      nlinarith [mul_pos hsub hadd]
    have hamgm : 4 * (anyonDispersionX lam m v₁ * anyonDispersionY lam m v₁) ≤
        (anyonDispersionX lam m v₁ + anyonDispersionY lam m v₁) ^ 2 := by
      nlinarith [sq_nonneg (anyonDispersionX lam m v₁ - anyonDispersionY lam m v₁)]
    rw [hy_eq]; linarith
  exact ⟨v₀, v₁, v_rad, hv₀_cd, hv₀_cs, hv₁_cd, hv₁_cs, hv₀_eq, hv_rad_im, hv₁_eq,
    hnorm_pos, hnorm_eq, hmom_pos, hmom_eq, hprod_lt⟩

end Papers.arxiv_2107_09342

end

end
