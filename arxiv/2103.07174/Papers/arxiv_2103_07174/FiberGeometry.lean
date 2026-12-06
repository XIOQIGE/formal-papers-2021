module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Zhang, Zhiqing Han, "Normalized
   ground states for Kirchhoff equations in R3 with a critical nonlinearity", arXiv:2103.07174,
   https://arxiv.org/abs/2103.07174, DOI: https://doi.org/10.1063/5.0067520. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07174.Defs

/-!
# Algebraic Threshold System and 1D Fiber Geometry

Establishes the algebraic threshold system (Lemma 2.4, Eq. (4.9)), Pohozaev
characterization of fiber critical points (Lemma 2.2), unique strict global fiber maxima, and
asymptotic fiber geometry as $s \to \pm \infty$ (Lemma 3.1).

## Main declarations

* `system_unique_and_ge`, `gammaStar_eq_system_val`, `gammaStar_eq_vanishing_val`: unique positive
  solution (Lemma 2.4, Eq. (4.9)) and $\gamma^*_c$ evaluations.
* `gradNormSq_pos_of_mem_massSphereS`, `exists_mem_radialMassSphere`,
  `fiberEnergyPhi_deriv_eq_zero_iff_mem_pohozaevManifold`, `existsUnique_fiberMaxTime`,
  `fiberMaxTime`, `fiberMaxTime_spec`, `kirchhoffP_neg_of_kirchhoffEnergy_nonpos`: mass-sphere
  nonemptiness, Lemma 2.2, unique fiber maxima, and $P < 0$ on $E^0$.
* `lemma_3_1`: fiber asymptotics as $s \to \pm \infty$ (Lemma 3.1).

## Source correspondence

Corresponds to Lemma 2.2, Lemma 2.4, Lemma 3.1, and Eq. (4.9).

## Formalization notes

* `main.tex:196` (Lemma 2.1): $V(c)$ omits $u \in S(c)$; repaired via `pohozaevManifold`.
* `main.tex:224` (Lemma 2.4): prints `$t \geq t_0, t \geq t_0$`; meant $t \geq t_0, s \geq s_0$.
-/

public section
noncomputable section
namespace Papers.arxiv_2103_07174
open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
local instance instFactOneLeTwoFG : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance instFactOneLeSixFG : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
private lemma ae_eq_top_iff {F : Type*} {f g : R3 → F} :
    (f =ᵐ[(volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)] g) ↔ (f =ᵐ[volume] g) := by
  simp only [Opens.coe_top, Measure.restrict_univ]
section PrivateHelpers
private lemma continuous_lpIntegral_fg {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    Continuous (lpIntegral p) := by
  have hp0 : 0 < p := by linarith
  have hF : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨by rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
        exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  obtain ⟨C, _, hC⟩ := TauCeti.exists_eLpNorm_value_le_of_two_le_le_six hp2 hp6
  let toLpP (u : H1R3) : Lp ℝ (ENNReal.ofReal p) volume :=
    (memLp_value_of_two_le_six hp2 hp6 u).toLp (TauCeti.W1p.value u.1 : R3 → ℝ)
  have hlip : LipschitzWith C (fun u : H1R3 ↦ ‖toLpP u‖) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have hsub : toLpP u - toLpP v = toLpP (u - v) := Lp.ext (by
      filter_upwards [(memLp_value_of_two_le_six hp2 hp6 u).coeFn_toLp,
        (memLp_value_of_two_le_six hp2 hp6 v).coeFn_toLp,
        (memLp_value_of_two_le_six hp2 hp6 (u - v)).coeFn_toLp,
        Lp.coeFn_sub (toLpP u) (toLpP v),
        ae_eq_top_iff.mp (TauCeti.W1p.value_sub_ae u.1 v.1)] with x h1 h2 h3 h4 h5
      rw [h4, Pi.sub_apply, h1, h2, h3, Submodule.coe_sub, h5, Pi.sub_apply])
    have hbd := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top)
      (hC (u - v).1)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg (u - v).1)] at hbd
    exact (abs_norm_sub_norm_le _ _).trans (by rw [hsub, Lp.norm_toLp]; exact hbd)
  have heq : lpIntegral p = fun u : H1R3 ↦ ‖toLpP u‖ ^ p := funext fun u ↦ by
    have hI := lpIntegral_nonneg p u
    have he := (memLp_value_of_two_le_six hp2 hp6 u).eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, ← lpIntegral_def] at he
    rw [Lp.norm_toLp, he, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _),
      Real.rpow_inv_rpow hI hp0.ne']
  rw [heq]; exact hlip.continuous.rpow_const (fun _ ↦ Or.inr hp0.le)
/-- Continuity of the Kirchhoff energy $E$ on $H^1(\mathbb{R}^3)$ for $2 \le p \le 6$. -/
theorem continuous_kirchhoffEnergy {a b p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    Continuous (kirchhoffEnergy a b p) := by
  rw [show kirchhoffEnergy a b p = fun u ↦ (a / 2) * gradNormSq u + (b / 4) * (gradNormSq u) ^ 2 -
    (1 / p) * lpIntegral p u - (1 / 6) * lpIntegral 6 u from funext (kirchhoffEnergy_def a b p)]
  exact (((continuous_const.mul continuous_gradNormSq).add (continuous_const.mul
    (continuous_gradNormSq.pow 2))).sub
      (continuous_const.mul (continuous_lpIntegral_fg hp2 hp6))).sub
    (continuous_const.mul (continuous_lpIntegral_fg (by norm_num) le_rfl))
/-- Continuity of the Pohozaev functional $P$ on $H^1(\mathbb{R}^3)$ for $2 \le p \le 6$. -/
theorem continuous_kirchhoffP {a b p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    Continuous (kirchhoffP a b p) := by
  rw [show kirchhoffP a b p = fun u ↦ a * gradNormSq u + b * (gradNormSq u) ^ 2 -
    betaP p * lpIntegral p u - lpIntegral 6 u from funext (kirchhoffP_def a b p)]
  exact (((continuous_const.mul continuous_gradNormSq).add (continuous_const.mul
    (continuous_gradNormSq.pow 2))).sub
      (continuous_const.mul (continuous_lpIntegral_fg hp2 hp6))).sub
    (continuous_lpIntegral_fg (by norm_num) le_rfl)
/-- Continuity of the auxiliary functional $I$ on $\mathbb{H}$ for $2 \le p \le 6$. -/
theorem continuous_auxiliaryFunctionalI {a b p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    Continuous (auxiliaryFunctionalI a b p) := by
  have hp0 : p ≠ 0 := by linarith
  rw [show auxiliaryFunctionalI a b p = fun z : ProductH ↦ kirchhoffEnergy a b p
    (fiberMap z.fst z.snd) from funext (auxiliaryFunctionalI_eq_kirchhoffEnergy_fiberMap a b hp0)]
  exact (continuous_kirchhoffEnergy hp2 hp6).comp continuous_fiberMap
private lemma tendsto_exp_mul_atBot {k : ℝ} (hk : 0 < k) :
    Tendsto (fun s : ℝ ↦ Real.exp (k * s)) atBot (𝓝 0) := by
  simpa only [Function.comp_def, id_eq] using
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hk)
private lemma tendsto_exp_mul_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun s : ℝ ↦ Real.exp (k * s)) atTop atTop := by
  simpa only [Function.comp_def, id_eq] using
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk)
private lemma tendsto_exp_mul_atTop_of_neg {k : ℝ} (hk : k < 0) :
    Tendsto (fun s : ℝ ↦ Real.exp (k * s)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq] using
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hk)
/-- Cubic gradient bound $\|u\|_6^6 \le S^{-3} \|\nabla u\|_2^6$ on $H^1(\mathbb{R}^3)$. -/
theorem lpIntegral_six_le_sobolev (u : H1R3) :
    lpIntegral 6 u ≤ sobolevBestConstS ^ (-3 : ℝ) * (gradNormSq u) ^ 3 := by
  have hS := sobolevBestConstS_pos
  have hpow := Real.rpow_le_rpow
    (mul_nonneg hS.le (Real.rpow_nonneg (lpIntegral_nonneg 6 u) _))
    (sobolev_h1_integral_ineq u) (by norm_num : (0 : ℝ) ≤ 3)
  rw [Real.mul_rpow hS.le (Real.rpow_nonneg (lpIntegral_nonneg 6 u) _),
    ← Real.rpow_mul (lpIntegral_nonneg 6 u), show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one,
    show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast] at hpow
  have hdiv := div_le_div_of_nonneg_right hpow (pow_pos hS 3).le
  rw [mul_div_cancel_left₀ _ (pow_pos hS 3).ne', div_eq_inv_mul,
    ← Real.rpow_natCast sobolevBestConstS 3, ← Real.rpow_neg hS.le,
    show (-(3 : ℕ) : ℝ) = (-3 : ℝ) by norm_num] at hdiv
  exact hdiv
end PrivateHelpers
section AlgebraicSystem
/-- Unique positive solution and comparison principle for the Sobolev splitting system. -/
theorem system_unique_and_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let t₀ : ℝ := (a * b * sobolevBestConstS ^ 3 +
      a * √(b ^ 2 * sobolevBestConstS ^ 6 + 4 * a * sobolevBestConstS ^ 3)) / 2
    let s₀ : ℝ := a * b * sobolevBestConstS ^ 3 +
      (b ^ 3 * sobolevBestConstS ^ 6 +
        b ^ 2 * sobolevBestConstS ^ 3 *
          √(b ^ 2 * sobolevBestConstS ^ 6 + 4 * a * sobolevBestConstS ^ 3)) / 2
    0 < t₀ ∧ 0 < s₀ ∧
    t₀ - a * sobolevBestConstS * (t₀ + s₀) ^ (1 / 3 : ℝ) = 0 ∧
    s₀ - b * sobolevBestConstS ^ 2 * (t₀ + s₀) ^ (2 / 3 : ℝ) = 0 ∧
    (∀ t s : ℝ, 0 < t → 0 < s →
      t - a * sobolevBestConstS * (t + s) ^ (1 / 3 : ℝ) = 0 →
      s - b * sobolevBestConstS ^ 2 * (t + s) ^ (2 / 3 : ℝ) = 0 → t = t₀ ∧ s = s₀) ∧
    (∀ t s : ℝ, 0 < t → 0 < s →
      0 ≤ t - a * sobolevBestConstS * (t + s) ^ (1 / 3 : ℝ) →
      0 ≤ s - b * sobolevBestConstS ^ 2 * (t + s) ^ (2 / 3 : ℝ) → t₀ ≤ t ∧ s₀ ≤ s) := by
  intro t₀ s₀
  set S := sobolevBestConstS; have hS := sobolevBestConstS_pos
  set R := √(b ^ 2 * S ^ 4 + 4 * a * S)
  have hR_sq : R ^ 2 = b ^ 2 * S ^ 4 + 4 * a * S := Real.sq_sqrt (by positivity)
  have hSR : √(b ^ 2 * S ^ 6 + 4 * a * S ^ 3) = S * R := by
    rw [show b ^ 2 * S ^ 6 + 4 * a * S ^ 3 = S ^ 2 * (b ^ 2 * S ^ 4 + 4 * a * S) by ring,
      Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS.le]
  set z₀ := (b * S ^ 2 + R) / 2; set z₁ := (b * S ^ 2 - R) / 2
  have hz₀_pos : 0 < z₀ :=
    div_pos (add_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))) two_pos
  have hz₁_neg : z₁ < 0 := by
    have hlt : b * S ^ 2 < R := by
      nlinarith [hR_sq, Real.sqrt_nonneg (b ^ 2 * S ^ 4 + 4 * a * S), pow_pos hS 4]
    dsimp only [z₁]; linarith
  have hz₀_sq : z₀ ^ 2 = b * S ^ 2 * z₀ + a * S := by dsimp only [z₀]; nlinarith [hR_sq]
  have ht₀_eq : t₀ = a * S * z₀ := by dsimp only [t₀, z₀]; rw [hSR]; ring
  have hs₀_eq : s₀ = b * S ^ 2 * z₀ ^ 2 := by
    dsimp only [s₀]; rw [hSR, hz₀_sq]; dsimp only [z₀]; ring
  have hsum₀ : t₀ + s₀ = z₀ ^ (3 : ℕ) := by
    rw [ht₀_eq, hs₀_eq]
    calc a * S * z₀ + b * S ^ 2 * z₀ ^ 2 = z₀ * (b * S ^ 2 * z₀ + a * S) := by ring
      _ = z₀ * z₀ ^ 2 := by rw [← hz₀_sq]
      _ = z₀ ^ (3 : ℕ) := by ring
  have hrpow1 : (t₀ + s₀) ^ (1 / 3 : ℝ) = z₀ := by
    rw [hsum₀, ← Real.rpow_natCast z₀ 3, ← Real.rpow_mul hz₀_pos.le]; norm_num
  have hrpow2 : (t₀ + s₀) ^ (2 / 3 : ℝ) = z₀ ^ 2 := by
    rw [hsum₀, ← Real.rpow_natCast z₀ 3, ← Real.rpow_mul hz₀_pos.le,
      show (3 : ℕ) * (2 / 3 : ℝ) = (2 : ℝ) by norm_num, Real.rpow_two]
  have hsys : ∀ t s : ℝ, 0 < t → 0 < s → let z := (t + s) ^ (1 / 3 : ℝ)
      0 < z ∧ z ^ 3 = t + s ∧ z ^ 2 = (t + s) ^ (2 / 3 : ℝ) ∧
        (z - z₀) * (z - z₁) = z ^ 2 - b * S ^ 2 * z - a * S := fun t s ht hs ↦
    ⟨Real.rpow_pos_of_pos (add_pos ht hs) _,
      by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (add_pos ht hs).le]; norm_num,
      by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (add_pos ht hs).le]; norm_num,
      by dsimp only [z₀, z₁]; linarith [hR_sq]⟩
  refine ⟨ht₀_eq ▸ by positivity, hs₀_eq ▸ by positivity,
    by rw [hrpow1, ht₀_eq, sub_self], by rw [hrpow2, hs₀_eq, sub_self], ?_, ?_⟩
  · intro t s ht hs hx0 hy0
    obtain ⟨hz_pos, hz_cu, hz_sq, hfac⟩ := hsys t s ht hs
    set z := (t + s) ^ (1 / 3 : ℝ)
    have htz : t = a * S * z := by linarith
    have hsz : s = b * S ^ 2 * z ^ 2 := by rw [← hz_sq] at hy0; linarith
    have hmul : z * (z ^ 2 - b * S ^ 2 * z - a * S) = 0 := by linarith
    have hz_eq : z = z₀ := sub_eq_zero.mp ((mul_eq_zero.mp
      (hfac ▸ (mul_eq_zero.mp hmul).resolve_left hz_pos.ne')).resolve_right (by linarith))
    exact ⟨by rw [htz, hz_eq, ht₀_eq], by rw [hsz, hz_eq, hs₀_eq]⟩
  · intro t s ht hs hxt hys
    obtain ⟨hz_pos, hz_cu, hz_sq, hfac⟩ := hsys t s ht hs
    set z := (t + s) ^ (1 / 3 : ℝ)
    have hpoly' : 0 ≤ (z - z₀) * (z - z₁) := hfac ▸ nonneg_of_mul_nonneg_right
      (by rw [← hz_sq] at hys; linarith : 0 ≤ z * (z ^ 2 - b * S ^ 2 * z - a * S)) hz_pos
    have hz_ge : z₀ ≤ z := by
      have := nonneg_of_mul_nonneg_left hpoly' (by linarith : 0 < z - z₁); linarith
    exact ⟨(ht₀_eq ▸ mul_le_mul_of_nonneg_left hz_ge (by positivity)).trans (by linarith),
      (hs₀_eq ▸ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀_pos.le hz_ge 2)
        (by positivity)).trans (by rw [← hz_sq] at hys; linarith)⟩
/-- Exact evaluation of $\frac{1}{3} t_0 + \frac{1}{12} s_0 = \gamma^*_c$. -/
theorem gammaStar_eq_system_val {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 / 3 : ℝ) * ((a * b * sobolevBestConstS ^ 3 +
        a * √(b ^ 2 * sobolevBestConstS ^ 6 + 4 * a * sobolevBestConstS ^ 3)) / 2) +
      (1 / 12 : ℝ) * (a * b * sobolevBestConstS ^ 3 + (b ^ 3 * sobolevBestConstS ^ 6 +
        b ^ 2 * sobolevBestConstS ^ 3 *
          √(b ^ 2 * sobolevBestConstS ^ 6 + 4 * a * sobolevBestConstS ^ 3)) / 2) =
      gammaStar a b := by
  set S := sobolevBestConstS
  have hS := sobolevBestConstS_pos
  set R := √(4 * a * S + b ^ 2 * S ^ 4)
  have hR_sq : R ^ 2 = 4 * a * S + b ^ 2 * S ^ 4 := Real.sq_sqrt (by positivity)
  have hSR : √(b ^ 2 * S ^ 6 + 4 * a * S ^ 3) = S * R := by
    rw [show b ^ 2 * S ^ 6 + 4 * a * S ^ 3 = S ^ 2 * (4 * a * S + b ^ 2 * S ^ 4) by ring,
      Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS.le]
  have hR3 : (4 * a * S + b ^ 2 * S ^ 4) ^ (3 / 2 : ℝ) = (4 * a * S + b ^ 2 * S ^ 4) * R := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.rpow_add_one (by positivity : (4 * a * S + b ^ 2 * S ^ 4) ≠ 0),
      ← Real.sqrt_eq_rpow]
    ring
  rw [gammaStar_def]
  change (1 / 3 : ℝ) * ((a * b * S ^ 3 + a * √(b ^ 2 * S ^ 6 + 4 * a * S ^ 3)) / 2) +
      (1 / 12 : ℝ) * (a * b * S ^ 3 + (b ^ 3 * S ^ 6 +
        b ^ 2 * S ^ 3 * √(b ^ 2 * S ^ 6 + 4 * a * S ^ 3)) / 2) =
    a * b * S ^ 3 / 4 + b ^ 3 * S ^ 6 / 24 + (4 * a * S + b ^ 2 * S ^ 4) ^ (3 / 2 : ℝ) / 24
  rw [hSR, hR3]; ring
/-- Vanishing-case energy threshold identity $\frac{a}{3} l_0 + \frac{b}{12} l_0^2 = \gamma^*_c$
at $l_0 = \frac{b S^3}{2} + \sqrt{\frac{b^2 S^6}{4} + a S^3}$. -/
theorem gammaStar_eq_vanishing_val {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / 3) * (b * sobolevBestConstS ^ 3 / 2 +
        √(b ^ 2 * sobolevBestConstS ^ 6 / 4 + a * sobolevBestConstS ^ 3)) +
      (b / 12) * (b * sobolevBestConstS ^ 3 / 2 +
        √(b ^ 2 * sobolevBestConstS ^ 6 / 4 + a * sobolevBestConstS ^ 3)) ^ 2 =
      gammaStar a b := by
  set S := sobolevBestConstS
  have hS := sobolevBestConstS_pos
  set R₂ := √(b ^ 2 * S ^ 6 + 4 * a * S ^ 3)
  have hR₂_sq : R₂ ^ 2 = b ^ 2 * S ^ 6 + 4 * a * S ^ 3 := Real.sq_sqrt (by positivity)
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhalf : √(b ^ 2 * S ^ 6 / 4 + a * S ^ 3) = R₂ / 2 := by
    rw [show b ^ 2 * S ^ 6 / 4 + a * S ^ 3 = (b ^ 2 * S ^ 6 + 4 * a * S ^ 3) / 4 by ring,
      Real.sqrt_div (by positivity), h4]
  rw [← gammaStar_eq_system_val ha hb]
  change (a / 3) * (b * S ^ 3 / 2 + √(b ^ 2 * S ^ 6 / 4 + a * S ^ 3)) +
      (b / 12) * (b * S ^ 3 / 2 + √(b ^ 2 * S ^ 6 / 4 + a * S ^ 3)) ^ 2 =
    (1 / 3 : ℝ) * ((a * b * S ^ 3 + a * R₂) / 2) +
      (1 / 12 : ℝ) * (a * b * S ^ 3 + (b ^ 3 * S ^ 6 + b ^ 2 * S ^ 3 * R₂) / 2)
  rw [hhalf]
  calc (a / 3) * (b * S ^ 3 / 2 + R₂ / 2) + (b / 12) * (b * S ^ 3 / 2 + R₂ / 2) ^ 2
      = a * b * S ^ 3 / 6 + a * R₂ / 6 + b ^ 3 * S ^ 6 / 48 + b ^ 2 * S ^ 3 * R₂ / 24 +
          b * R₂ ^ 2 / 48 := by ring
    _ = _ := by rw [hR₂_sq]; ring
end AlgebraicSystem
section FiberAndMassSphere
/-- Every element of $S(c)$ ($c > 0$) has strictly positive $L^6$ integral. -/
theorem lpIntegral_six_pos_of_mem_massSphereS {c : ℝ} (hc : 0 < c) {u : H1R3}
    (hu : u ∈ massSphereS c) : 0 < lpIntegral 6 u := by
  by_contra hle
  have h0 : lpIntegral 6 u = 0 := le_antisymm (not_lt.mp hle) (lpIntegral_nonneg 6 u)
  have hpow := norm_value6OfH1R3_rpow_six u; rw [h0] at hpow
  have hv6 : value6OfH1R3 u = 0 := norm_eq_zero.mp
    ((Real.rpow_eq_zero (norm_nonneg (value6OfH1R3 u)) (by norm_num : (6 : ℝ) ≠ 0)).mp hpow)
  have hae0 : (TauCeti.W1p.value u.1 : R3 → ℝ) =ᵐ[volume] 0 :=
    (value6OfH1R3_ae_eq u).symm.trans (by rw [hv6]; exact ae_eq_top_iff.mp (Lp.coeFn_zero ℝ 6 _))
  have hval0 : TauCeti.W1p.value u.1 = 0 :=
    Lp.ext (ae_eq_top_iff.mpr (hae0.trans (ae_eq_top_iff.mp (Lp.coeFn_zero ℝ 2 _)).symm))
  have hl2 : l2NormSq u = 0 := by rw [l2NormSq_def, hval0, norm_zero, zero_pow two_ne_zero]
  rw [mem_massSphereS_iff_l2NormSq] at hu
  exact (pow_ne_zero 2 hc.ne') (by linarith)
/-- Every element of $S(c)$ ($c > 0$) has strictly positive gradient $L^2$ norm. -/
theorem gradNormSq_pos_of_mem_massSphereS {c : ℝ} (hc : 0 < c) {u : H1R3}
    (hu : u ∈ massSphereS c) : 0 < gradNormSq u :=
  (mul_pos sobolevBestConstS_pos (Real.rpow_pos_of_pos
    (lpIntegral_six_pos_of_mem_massSphereS hc hu) (1 / 3 : ℝ))).trans_le
    (sobolev_h1_integral_ineq u)
/-- For every $c > 0$, the radial mass sphere $S_r(c) = S(c) \cap H^1_r(\mathbb{R}^3)$ is
nonempty. -/
theorem exists_mem_radialMassSphere {c : ℝ} (hc : 0 < c) : ∃ u : H1R3, u ∈ radialMassSphere c := by
  obtain ⟨v, hv_rad, hv_ne⟩ := TauCeti.exists_isRadialW1p_ne_zero
  let u₀ : H1R3 := h1R3EquivW1p.symm v
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hv_ne (by
    simpa only [u₀, LinearIsometryEquiv.apply_symm_apply, map_zero] using congrArg h1R3EquivW1p h0)
  have hval_ne : TauCeti.W1p.value u₀.1 ≠ 0 := fun h0 ↦ hu₀_ne (TauCeti.W1p0.ext_value (p := 2) (by
    simpa only [Submodule.coe_zero, TauCeti.W1p.value_zero] using h0))
  have hval_pos : 0 < ‖TauCeti.W1p.value u₀.1‖ := norm_pos_iff.mpr hval_ne
  let α : ℝ := c / ‖TauCeti.W1p.value u₀.1‖
  refine ⟨α • u₀, ?_⟩
  rw [mem_radialMassSphere_iff, mem_massSphereS_iff_norm hc.le]
  refine ⟨?_, by rw [Submodule.coe_smul, h1R3EquivW1p_symm_coe]; exact hv_rad.smul α⟩
  rw [Submodule.coe_smul, TauCeti.W1p.value_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact div_mul_cancel₀ c hval_pos.ne'
/-- Characterization of critical points of $\Phi_u$ via membership in $V(c)$. -/
theorem fiberEnergyPhi_deriv_eq_zero_iff_mem_pohozaevManifold {a b p c : ℝ} (hp : p ≠ 0)
    {u : H1R3} (hu : u ∈ massSphereS c) (s : ℝ) :
    deriv (fiberEnergyPhi a b p u) s = 0 ↔ fiberMap u s ∈ pohozaevManifold a b p c := by
  rw [(hasDerivAt_fiberEnergyPhi a b hp u s).deriv, mem_pohozaevManifold_iff]
  exact ⟨fun h ↦ ⟨fiberMap_mem_massSphereS_iff.mpr hu, h⟩, fun h ↦ h.2⟩
/-- Asymptotic behavior of $\|\nabla H(u, s)\|_2^2$ and $I(u, s)$ as $s \to \pm\infty$. -/
theorem lemma_3_1 {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6)
    (hc : 0 < c) {u : H1R3} (hu : u ∈ massSphereS c) :
    (Tendsto (fun s ↦ gradNormSq (fiberMap u s)) atBot (𝓝 0) ∧
     Tendsto (fun s ↦ auxiliaryFunctionalI a b p (WithLp.toLp 2 (u, s))) atBot (𝓝[>] 0)) ∧
    (Tendsto (fun s ↦ gradNormSq (fiberMap u s)) atTop atTop ∧
     Tendsto (fun s ↦ auxiliaryFunctionalI a b p (WithLp.toLp 2 (u, s))) atTop atBot) := by
  have _ := hb
  have hg_pos := gradNormSq_pos_of_mem_massSphereS hc hu
  have hl6_pos := lpIntegral_six_pos_of_mem_massSphereS hc hu
  have hp0 : 0 < p := by linarith
  have hpb_gt2 : 0 < p * betaP p - 2 := by linarith [p_mul_betaP_gt_two hp14]
  have hpb_lt6 : p * betaP p - 6 < 0 := by
    have hpb : p * betaP p = 3 * (p - 2) / 2 := by rw [betaP_def]; field_simp [hp0.ne']
    linarith
  have hI_eq_bot : (fun s ↦ auxiliaryFunctionalI a b p (WithLp.toLp 2 (u, s))) = fun s ↦
      Real.exp (2 * s) * ((a / 2) * gradNormSq u + (b / 4) * Real.exp (2 * s) * (gradNormSq u) ^ 2 -
        (Real.exp ((p * betaP p - 2) * s) / p) * lpIntegral p u -
        (Real.exp (4 * s) / 6) * lpIntegral 6 u) := by
    ext s; rw [auxiliaryFunctionalI_def, WithLp.toLp_fst, WithLp.toLp_snd]
    simp only [mul_sub, mul_add, ← mul_assoc]
    rw [show Real.exp (2 * s) * (b / 4) * Real.exp (2 * s) = (b / 4) * Real.exp (4 * s) by
        rw [mul_right_comm, ← Real.exp_add]; ring_nf,
      show Real.exp (2 * s) * (Real.exp ((p * betaP p - 2) * s) / p) =
        Real.exp (p * betaP p * s) / p by rw [mul_div_assoc', ← Real.exp_add]; ring_nf,
      show Real.exp (2 * s) * (Real.exp (4 * s) / 6) = Real.exp (6 * s) / 6 by
        rw [mul_div_assoc', ← Real.exp_add]; ring_nf]; ring
  have hbr_bot : Tendsto (fun s ↦ (a / 2) * gradNormSq u +
      (b / 4) * Real.exp (2 * s) * (gradNormSq u) ^ 2 -
      (Real.exp ((p * betaP p - 2) * s) / p) * lpIntegral p u -
      (Real.exp (4 * s) / 6) * lpIntegral 6 u) atBot (𝓝 ((a / 2) * gradNormSq u)) := by
    have he2 := tendsto_exp_mul_atBot zero_lt_two
    simpa only [mul_zero, zero_mul, zero_div, add_zero, sub_zero] using
      ((tendsto_const_nhds.add ((tendsto_const_nhds.mul he2).mul_const
        ((gradNormSq u) ^ 2))).sub (((tendsto_exp_mul_atBot hpb_gt2).div_const p).mul_const
        (lpIntegral p u))).sub (((tendsto_exp_mul_atBot (by norm_num : (0 : ℝ) < 4)).div_const
        6).mul_const (lpIntegral 6 u))
  have hI_bot : Tendsto (fun s ↦ auxiliaryFunctionalI a b p (WithLp.toLp 2 (u, s)))
      atBot (𝓝[>] 0) := by
    rw [hI_eq_bot, tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [zero_mul] using (tendsto_exp_mul_atBot zero_lt_two).mul hbr_bot, ?_⟩
    filter_upwards [hbr_bot.eventually (Ioi_mem_nhds (by positivity : 0 < (a / 2) * gradNormSq u))]
      with s hs using mul_pos (Real.exp_pos _) hs
  have hI_eq_top : (fun s ↦ auxiliaryFunctionalI a b p (WithLp.toLp 2 (u, s))) = fun s ↦
      Real.exp (6 * s) * ((a / 2) * Real.exp (-4 * s) * gradNormSq u +
        (b / 4) * Real.exp (-2 * s) * (gradNormSq u) ^ 2 -
        (Real.exp ((p * betaP p - 6) * s) / p) * lpIntegral p u -
        (1 / 6 : ℝ) * lpIntegral 6 u) := by
    ext s; rw [auxiliaryFunctionalI_def, WithLp.toLp_fst, WithLp.toLp_snd]
    simp only [mul_sub, mul_add, ← mul_assoc]
    rw [show Real.exp (6 * s) * (a / 2) * Real.exp (-4 * s) = (a / 2) * Real.exp (2 * s) by
        rw [mul_right_comm, ← Real.exp_add]; ring_nf,
      show Real.exp (6 * s) * (b / 4) * Real.exp (-2 * s) = (b / 4) * Real.exp (4 * s) by
        rw [mul_right_comm, ← Real.exp_add]; ring_nf,
      show Real.exp (6 * s) * (Real.exp ((p * betaP p - 6) * s) / p) =
        Real.exp (p * betaP p * s) / p by rw [mul_div_assoc', ← Real.exp_add]; ring_nf]; ring
  have hbr_top : Tendsto (fun s ↦ (a / 2) * Real.exp (-4 * s) * gradNormSq u +
      (b / 4) * Real.exp (-2 * s) * (gradNormSq u) ^ 2 -
      (Real.exp ((p * betaP p - 6) * s) / p) * lpIntegral p u -
      (1 / 6 : ℝ) * lpIntegral 6 u) atTop (𝓝 (-(1 / 6 : ℝ) * lpIntegral 6 u)) := by
    simpa only [mul_zero, zero_mul, zero_div, add_zero, sub_zero, zero_sub, neg_mul] using
      ((((tendsto_const_nhds.mul (tendsto_exp_mul_atTop_of_neg
        (by norm_num : (-4 : ℝ) < 0))).mul_const (gradNormSq u)).add ((tendsto_const_nhds.mul
        (tendsto_exp_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).mul_const
        ((gradNormSq u) ^ 2))).sub (((tendsto_exp_mul_atTop_of_neg hpb_lt6).div_const p).mul_const
        (lpIntegral p u))).sub tendsto_const_nhds
  have hgrad_bot : Tendsto (fun s ↦ gradNormSq (fiberMap u s)) atBot (𝓝 0) := by
    simp_rw [fiberMap_gradNormSq]
    simpa only [zero_mul] using (tendsto_exp_mul_atBot zero_lt_two).mul_const (gradNormSq u)
  have hgrad_top : Tendsto (fun s ↦ gradNormSq (fiberMap u s)) atTop atTop := by
    simp_rw [fiberMap_gradNormSq]
    exact (tendsto_exp_mul_atTop zero_lt_two).atTop_mul_const hg_pos
  have hI_top : Tendsto (fun s ↦ auxiliaryFunctionalI a b p (WithLp.toLp 2 (u, s)))
      atTop atBot := by
    rw [hI_eq_top]
    exact (tendsto_exp_mul_atTop (by norm_num : (0 : ℝ) < 6)).atTop_mul_neg (by linarith) hbr_top
  exact ⟨⟨hgrad_bot, hI_bot⟩, ⟨hgrad_top, hI_top⟩⟩
private lemma kirchhoffP_fiberMap_factor (a b p : ℝ) (u : H1R3) (s : ℝ) (hp : p ≠ 0) :
    kirchhoffP a b p (fiberMap u s) = Real.exp (4 * s) *
      (a * Real.exp (-2 * s) * gradNormSq u + b * (gradNormSq u) ^ 2 -
        betaP p * Real.exp ((p * betaP p - 4) * s) * lpIntegral p u -
        Real.exp (2 * s) * lpIntegral 6 u) := by
  rw [kirchhoffP_def, fiberMap_gradNormSq, fiberMap_lpIntegral p u s, fiberMap_lpIntegral 6 u s]
  have hp_exp : 3 * (p - 2) / 2 * s = p * betaP p * s := by rw [betaP_def]; field_simp [hp]
  have h4_exp : (Real.exp (2 * s) * gradNormSq u) ^ 2 = Real.exp (4 * s) * (gradNormSq u) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (Real.exp (2 * s)) 2, ← Real.exp_mul]; congr 2; push_cast; ring
  rw [hp_exp, show 3 * ((6 : ℝ) - 2) / 2 * s = 6 * s by ring, h4_exp]
  simp only [mul_sub, mul_add, ← mul_assoc]
  rw [show Real.exp (4 * s) * a * Real.exp (-2 * s) = a * Real.exp (2 * s) by
      rw [mul_right_comm, ← Real.exp_add]; ring_nf,
    show Real.exp (4 * s) * betaP p * Real.exp ((p * betaP p - 4) * s) =
      betaP p * Real.exp (p * betaP p * s) by rw [mul_right_comm, ← Real.exp_add]; ring_nf,
    show Real.exp (4 * s) * Real.exp (2 * s) = Real.exp (6 * s) by
      rw [← Real.exp_add]; ring_nf]; ring
private lemma strictAnti_rescaled_fiberDeriv (a b p c : ℝ) (ha : 0 < a) (hp14 : 14 / 3 ≤ p)
    (hc : 0 < c) {u : H1R3} (hu : u ∈ massSphereS c) :
    StrictAnti (fun s : ℝ ↦
      a * Real.exp (-2 * s) * gradNormSq u + b * (gradNormSq u) ^ 2 -
        betaP p * Real.exp ((p * betaP p - 4) * s) * lpIntegral p u -
        Real.exp (2 * s) * lpIntegral 6 u) := by
  intro s₁ s₂ hs
  have h1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (by linarith : -2 * s₂ < -2 * s₁)) ha)
    (gradNormSq_pos_of_mem_massSphereS hc hu)
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.le
      (sub_nonneg.mpr (p_mul_betaP_ge_four hp14)))) (betaP_pos (p := p) (by linarith)).le)
    (lpIntegral_nonneg p u)
  have h4 := mul_lt_mul_of_pos_right
    (Real.exp_lt_exp.mpr (by linarith : 2 * s₁ < 2 * s₂))
    (lpIntegral_six_pos_of_mem_massSphereS hc hu)
  linarith
/-- Energy lower bound $\frac{a}{4} \|\nabla v\|_2^2 \le E(v)$ whenever $P(v) = 0$. -/
theorem energy_sub_quarter_p_of_nonneg {a b p : ℝ} (ha : 0 < a) (hp14 : 14 / 3 ≤ p)
    {v : H1R3} (hv_p : kirchhoffP a b p v = 0) (hg_pos : 0 < gradNormSq v) :
    (a / 4) * gradNormSq v ≤ kirchhoffEnergy a b p v := by
  have hp0 : 0 < p := by linarith
  have hdiff : kirchhoffEnergy a b p v =
      kirchhoffEnergy a b p v - (1 / 4 : ℝ) * kirchhoffP a b p v := by rw [hv_p, mul_zero, sub_zero]
  rw [hdiff, kirchhoffEnergy_def, kirchhoffP_def]
  have hc_eq : betaP p / 4 - 1 / p = (3 * p - 14) / (8 * p) := by
    rw [betaP_def]; field_simp [hp0.ne']; ring
  have halg : (a / 2 * gradNormSq v + b / 4 * (gradNormSq v) ^ 2 - 1 / p * lpIntegral p v -
        1 / 6 * lpIntegral 6 v) -
      1 / 4 * (a * gradNormSq v + b * (gradNormSq v) ^ 2 - betaP p * lpIntegral p v -
        lpIntegral 6 v) =
      (a / 4) * gradNormSq v + (betaP p / 4 - 1 / p) * lpIntegral p v +
        (1 / 12 : ℝ) * lpIntegral 6 v := by ring
  rw [halg, hc_eq]
  have h1 : 0 ≤ (3 * p - 14) / (8 * p) * lpIntegral p v :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (lpIntegral_nonneg p v)
  have h2 : 0 ≤ (1 / 12 : ℝ) * lpIntegral 6 v := mul_nonneg (by norm_num) (lpIntegral_nonneg 6 v)
  have _ := ha
  have _ := hg_pos
  linarith
/-- For each $u \in S(c)$ ($c > 0$), there exists a unique fiber time $t_u \in \mathbb{R}$ such
that $H(u, t_u) \in V(c)$. -/
theorem existsUnique_fiberMaxTime {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hc : 0 < c) {u : H1R3} (hu : u ∈ massSphereS c) :
    ∃! t : ℝ, fiberMap u t ∈ pohozaevManifold a b p c := by
  have _ := hp6
  have hp0 : p ≠ 0 := by linarith
  have hg_pos := gradNormSq_pos_of_mem_massSphereS hc hu
  have hl6_pos := lpIntegral_six_pos_of_mem_massSphereS hc hu
  have hbp_pos := betaP_pos (p := p) (by linarith)
  have hpb_ge : 0 ≤ p * betaP p - 4 := sub_nonneg.mpr (p_mul_betaP_ge_four hp14)
  let g : ℝ → ℝ := fun s ↦ a * Real.exp (-2 * s) * gradNormSq u + b * (gradNormSq u) ^ 2 -
    betaP p * Real.exp ((p * betaP p - 4) * s) * lpIntegral p u - Real.exp (2 * s) * lpIntegral 6 u
  have hg_anti := strictAnti_rescaled_fiberDeriv a b p c ha hp14 hc hu
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  let M₁ := (betaP p * lpIntegral p u + lpIntegral 6 u + 1) / (a * gradNormSq u)
  let s₁ := min (-1) (-(1 / 2 : ℝ) * Real.log (max M₁ 1))
  have hs₁_neg : s₁ ≤ 0 := (min_le_left _ _).trans (by norm_num)
  have hgs₁_pos : 0 < g s₁ := by
    have hexp : M₁ ≤ Real.exp (-2 * s₁) := (le_max_left M₁ 1).trans <|
      (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm.trans_le
        (Real.exp_le_exp.mpr
          (by linarith [min_le_right (-1) (-(1 / 2 : ℝ) * Real.log (max M₁ 1))]))
    have ha_mul : betaP p * lpIntegral p u + lpIntegral 6 u + 1 ≤
        a * Real.exp (-2 * s₁) * gradNormSq u := by
      have hdiv : betaP p * lpIntegral p u + lpIntegral 6 u + 1 = M₁ * (a * gradNormSq u) := by
        dsimp only [M₁]; rw [div_mul_cancel₀ _ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ a * gradNormSq u)]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hpb_ge hs₁_neg)) hbp_pos.le)
      (lpIntegral_nonneg p u)
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith : 2 * s₁ ≤ 0))
      hl6_pos.le
    have hb_nn : 0 ≤ b * (gradNormSq u) ^ 2 := by positivity
    dsimp only [g]; linarith
  let M₂ := (a * gradNormSq u + b * (gradNormSq u) ^ 2 + 1) / lpIntegral 6 u
  let s₂ := max 1 ((1 / 2 : ℝ) * Real.log (max M₂ 1))
  have hs₂_pos : 0 ≤ s₂ := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hgs₂_neg : g s₂ < 0 := by
    have hexp : M₂ ≤ Real.exp (2 * s₂) := (le_max_left M₂ 1).trans <|
      (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm.trans_le
        (Real.exp_le_exp.mpr
          (by linarith [le_max_right (1 : ℝ) ((1 / 2 : ℝ) * Real.log (max M₂ 1))]))
    have hl6_mul : a * gradNormSq u + b * (gradNormSq u) ^ 2 + 1 ≤
        Real.exp (2 * s₂) * lpIntegral 6 u := by
      have hdiv : a * gradNormSq u + b * (gradNormSq u) ^ 2 + 1 = M₂ * lpIntegral 6 u := by
        dsimp only [M₂]; rw [div_mul_cancel₀ _ hl6_pos.ne']
      linarith [mul_le_mul_of_nonneg_right hexp hl6_pos.le]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by linarith : -2 * s₂ ≤ 0)) ha.le) hg_pos.le
    have h3_nn : 0 ≤ betaP p * Real.exp ((p * betaP p - 4) * s₂) * lpIntegral p u :=
      mul_nonneg (mul_nonneg hbp_pos.le (Real.exp_pos _).le) (lpIntegral_nonneg p u)
    dsimp only [g]; linarith
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' (hs₁_neg.trans hs₂_pos) hg_cont.continuousOn
    ⟨hgs₂_neg.le, hgs₁_pos.le⟩
  refine ⟨t₀, ?_, ?_⟩
  · dsimp only; rw [mem_pohozaevManifold_iff, kirchhoffP_fiberMap_factor a b p u t₀ hp0]
    exact ⟨fiberMap_mem_massSphereS_iff.mpr hu, mul_eq_zero_of_right _ ht₀⟩
  · intro t ht; rw [mem_pohozaevManifold_iff, kirchhoffP_fiberMap_factor a b p u t hp0] at ht
    exact hg_anti.injective (((mul_eq_zero.mp ht.2).resolve_left (Real.exp_pos _).ne').trans
      ht₀.symm)
/-- Canonical fiber maximum time $t_u \in \mathbb{R}$ solving $P(H(u, t_u)) = 0$. -/
def fiberMaxTime (a b p : ℝ) (u : H1R3) : ℝ :=
  sInf {t : ℝ | kirchhoffP a b p (fiberMap u t) = 0}
theorem fiberMaxTime_def (a b p : ℝ) (u : H1R3) :
    fiberMaxTime a b p u = sInf {t : ℝ | kirchhoffP a b p (fiberMap u t) = 0} := by rfl
/-- Uniqueness characterization of `fiberMaxTime`: any time $s$ with
$H(u, s) \in V(c)$ equals `fiberMaxTime a b p u`. -/
theorem fiberMaxTime_eq {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hc : 0 < c) {u : H1R3} (hu : u ∈ massSphereS c) {s : ℝ}
    (hs : fiberMap u s ∈ pohozaevManifold a b p c) : s = fiberMaxTime a b p u := by
  obtain ⟨t₀, _, ht₀_uniq⟩ := existsUnique_fiberMaxTime ha hb hp14 hp6 hc hu
  have hset : {t : ℝ | kirchhoffP a b p (fiberMap u t) = 0} = {s} := by
    ext t; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ht ↦ (ht₀_uniq t (mem_pohozaevManifold_iff.mpr
        ⟨fiberMap_mem_massSphereS_iff.mpr hu, ht⟩)).trans (ht₀_uniq s hs).symm,
      fun ht ↦ ht ▸ (mem_pohozaevManifold_iff.mp hs).2⟩
  rw [fiberMaxTime_def, hset, csInf_singleton]
private lemma fiberEnergyPhi_strictMono_anti {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) {u : H1R3} (hu : u ∈ massSphereS c) :
    let t := fiberMaxTime a b p u
    StrictMonoOn (fiberEnergyPhi a b p u) (Iic t) ∧
    StrictAntiOn (fiberEnergyPhi a b p u) (Ici t) ∧
    fiberMap u t ∈ pohozaevManifold a b p c ∧
    (a * Real.exp (-2 * t) * gradNormSq u + b * (gradNormSq u) ^ 2 -
      betaP p * Real.exp ((p * betaP p - 4) * t) * lpIntegral p u -
      Real.exp (2 * t) * lpIntegral 6 u = 0) := by
  intro t
  have hp0 : p ≠ 0 := by linarith
  obtain ⟨t₀, ht₀_mem, _⟩ := existsUnique_fiberMaxTime ha hb hp14 hp6 hc hu
  have ht_mem : fiberMap u (fiberMaxTime a b p u) ∈ pohozaevManifold a b p c := by
    rwa [← fiberMaxTime_eq ha hb hp14 hp6 hc hu ht₀_mem]
  have hgt : (a * Real.exp (-2 * t) * gradNormSq u + b * (gradNormSq u) ^ 2 -
      betaP p * Real.exp ((p * betaP p - 4) * t) * lpIntegral p u -
      Real.exp (2 * t) * lpIntegral 6 u) = 0 := by
    have hpz := (mem_pohozaevManifold_iff.mp ht_mem).2
    rw [kirchhoffP_fiberMap_factor a b p u t hp0] at hpz
    exact (mul_eq_zero.mp hpz).resolve_left (Real.exp_pos _).ne'
  have hg_anti := strictAnti_rescaled_fiberDeriv a b p c ha hp14 hc hu
  have hcont : Continuous (fiberEnergyPhi a b p u) := by
    rw [show fiberEnergyPhi a b p u = fun s ↦ auxiliaryFunctionalI a b p (WithLp.toLp 2 (u, s))
      from funext (fiberEnergyPhi_def a b p u)]
    exact (continuous_auxiliaryFunctionalI (a := a) (b := b) (by linarith) hp6.le).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H1R3 ℝ).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
  refine ⟨strictMonoOn_of_deriv_pos (convex_Iic t) hcont.continuousOn fun s hs ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Ici t) hcont.continuousOn fun s hs ↦ ?_, ht_mem, hgt⟩
  · rw [interior_Iic, mem_Iio] at hs
    rw [(hasDerivAt_fiberEnergyPhi a b hp0 u s).deriv, kirchhoffP_fiberMap_factor a b p u s hp0]
    exact mul_pos (Real.exp_pos _) (by simpa only [hgt] using hg_anti hs)
  · rw [interior_Ici, mem_Ioi] at hs
    rw [(hasDerivAt_fiberEnergyPhi a b hp0 u s).deriv, kirchhoffP_fiberMap_factor a b p u s hp0]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by simpa only [hgt] using hg_anti hs)
/-- Specification of `fiberMaxTime`: for $u \in S(c)$ ($c > 0$), $H(u, t_u) \in V(c)$,
$t_u$ is the strict global maximizer of $\Phi_u$, and $\Phi_u(t_u) > 0$. -/
theorem fiberMaxTime_spec {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hc : 0 < c) {u : H1R3} (hu : u ∈ massSphereS c) :
    fiberMap u (fiberMaxTime a b p u) ∈ pohozaevManifold a b p c ∧
    (∀ s : ℝ, s ≠ fiberMaxTime a b p u →
      fiberEnergyPhi a b p u s < fiberEnergyPhi a b p u (fiberMaxTime a b p u)) ∧
    0 < fiberEnergyPhi a b p u (fiberMaxTime a b p u) := by
  have hp0 : p ≠ 0 := by linarith
  obtain ⟨hmono, hanti, ht_mem, _⟩ := fiberEnergyPhi_strictMono_anti ha hb hp14 hp6 hc hu
  refine ⟨ht_mem, fun s hs ↦ ?_, ?_⟩
  · rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact hmono hlt.le le_rfl hlt
    · exact hanti le_rfl hgt.le hgt
  · rw [fiberEnergyPhi_eq_kirchhoffEnergy_fiberMap a b hp0]
    have hgp := gradNormSq_pos_of_mem_massSphereS hc (u := fiberMap u (fiberMaxTime a b p u))
      (fiberMap_mem_massSphereS_iff.mpr hu)
    exact (mul_pos (by positivity : 0 < a / 4) hgp).trans_le
      (energy_sub_quarter_p_of_nonneg ha hp14 (mem_pohozaevManifold_iff.mp ht_mem).2 hgp)
/-- Global non-strict bound $\Phi_u(s) \le \Phi_u(t_u)$ for $u \in S(c)$ ($c > 0$). -/
theorem fiberEnergyPhi_le_fiberMaxTime {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) {u : H1R3} (hu : u ∈ massSphereS c)
    (s : ℝ) : fiberEnergyPhi a b p u s ≤ fiberEnergyPhi a b p u (fiberMaxTime a b p u) := by
  rcases eq_or_ne s (fiberMaxTime a b p u) with rfl | hne
  · exact le_rfl
  · exact (fiberMaxTime_spec ha hb hp14 hp6 hc hu).2.1 s hne |>.le
/-- On $S(c)$ ($c > 0$), $E(u) \le 0$ implies $P(u) < 0$. -/
theorem kirchhoffP_neg_of_kirchhoffEnergy_nonpos {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) {u : H1R3} (hu : u ∈ massSphereS c)
    (hE : kirchhoffEnergy a b p u ≤ 0) : kirchhoffP a b p u < 0 := by
  have hp0 : p ≠ 0 := by linarith
  set t := fiberMaxTime a b p u
  obtain ⟨hmono, _, _, hgt⟩ := fiberEnergyPhi_strictMono_anti ha hb hp14 hp6 hc hu
  have hlim_bot := (lemma_3_1 ha hb hp14 hp6 hc hu).1.2
  rw [tendsto_nhdsWithin_iff] at hlim_bot
  obtain ⟨s₀, hs₀⟩ := (hlim_bot.2.and (eventually_lt_atBot (min 0 t))).exists
  have hs₀_pos : 0 < auxiliaryFunctionalI a b p (WithLp.toLp 2 (u, s₀)) := hs₀.1
  have hs₀_lt_0 : s₀ < 0 := lt_of_lt_of_le hs₀.2 (min_le_left _ _)
  have ht_lt_zero : t < 0 := by
    by_contra hle; push Not at hle
    have hlt0 := hmono (hs₀_lt_0.trans_le hle).le hle hs₀_lt_0
    have h0 : fiberEnergyPhi a b p u 0 = kirchhoffEnergy a b p u := by
      rw [fiberEnergyPhi_eq_kirchhoffEnergy_fiberMap a b hp0, fiberMap_zero_s]
    rw [h0, fiberEnergyPhi_def a b p u s₀] at hlt0; linarith [hs₀_pos]
  rw [← fiberMap_zero_s u, kirchhoffP_fiberMap_factor a b p u 0 hp0]
  have hlt := strictAnti_rescaled_fiberDeriv a b p c ha hp14 hc hu ht_lt_zero
  change _ < a * Real.exp (-2 * t) * gradNormSq u + b * (gradNormSq u) ^ 2 -
    betaP p * Real.exp ((p * betaP p - 4) * t) * lpIntegral p u -
    Real.exp (2 * t) * lpIntegral 6 u at hlt
  rw [hgt] at hlt; exact mul_neg_of_pos_of_neg (Real.exp_pos _) hlt
end FiberAndMassSphere
end Papers.arxiv_2103_07174
