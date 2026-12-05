module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.KoenigsLinearization
public import Papers.arxiv_2106_03935.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Period-Disk Koenigs Lifts and Schwarz Bounds (`arXiv:2106.03935v1`, Section 5)

This module develops the general complex-analytic machinery needed to analyze higher hyper-operator
chains (`IsHyperOpTailChain`) in Section 5 of James David Nixon, *A Family of Bounded and Analytic
Hyper-Operators* (`arXiv:2106.03935v1`):

1. **Strict monotonicity promotion**: any holomorphic map on `rightHalfPlane` that is real-valued,
   monotone, and nonconstant on `(0, ∞)` is strictly monotone on `(0, ∞)`.
2. **Period-disk Koenigs lift** (`period_disk_lift`): any periodic holomorphic self-map `g` of
   `rightHalfPlane` solving `f (g z) = g (z + 1)` and approaching an attracting fixed point `w` of
   `f` with multiplier `λ ∈ (0, 1)` along `(0, ∞)` factors globally as `g z = G (λ ^ z)` for a
   holomorphic `G : ball 0 1 → rightHalfPlane` satisfying `G 0 = w`, `G (λ u) = f (G u)`, and
   `G' 0 ≠ 0`.
3. **Global Koenigs linearization and concavity inheritance**: extension of `Dynamics.koenigsCoord`
   along attracting real orbits and along `G` on `ball 0 1`, plus preservation of `ConcaveOn` by
   pointwise Koenigs limits.
4. **Schwarz-lemma even-part and Cayley bounds**: `‖h u + h (-u)‖ ≤ 2 * ‖u‖ ^ 2` for holomorphic
   self-maps `h : ball 0 1 → closedBall 0 1` fixing `0`, and Cayley map bounds on `rightHalfPlane`.

## Source correspondence

* `arXiv:2106.03935v1`, Section 5 (`main.tex` lines 572–669): `\label{ALGBND}`.
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2106_03935

/-! ### 1. Strict monotonicity promotion and elementary analytic helpers -/

/-- A holomorphic map on `rightHalfPlane` that is real-valued, monotone nondecreasing, and
nonconstant on `(0, ∞)` is strictly monotone on `(0, ∞)`. -/
theorem strictMonoOn_of_monotoneOn_nonconst {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g rightHalfPlane)
    (hg_real : ∀ x : ℝ, 0 < x → (g (x : ℂ)).im = 0)
    (hg_mono : MonotoneOn (fun x : ℝ ↦ (g (x : ℂ)).re) (Ioi 0))
    (hg_nonconst : ∃ x₁ ∈ Ioi (0 : ℝ), ∃ x₂ ∈ Ioi (0 : ℝ), g (x₁ : ℂ) ≠ g (x₂ : ℂ)) :
    StrictMonoOn (fun x : ℝ ↦ (g (x : ℂ)).re) (Ioi 0) := by
  intro a ha b hb hab
  have hle : (g (a : ℂ)).re ≤ (g (b : ℂ)).re := hg_mono ha hb hab.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hg_const_Icc : ∀ x ∈ Icc a b, g (x : ℂ) = g (a : ℂ) := fun x hx ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le (ha : 0 < a) hx.1
    have h1 : (g (a : ℂ)).re ≤ (g (x : ℂ)).re := hg_mono ha (hx0 : x ∈ Ioi 0) hx.1
    have h2 : (g (x : ℂ)).re ≤ (g (b : ℂ)).re := hg_mono (hx0 : x ∈ Ioi 0) hb hx.2
    exact Complex.ext (by linarith) (by rw [hg_real x hx0, hg_real a ha])
  let m : ℝ := (a + b) / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith [show 0 < a from ha]
  have hm_mem : (m : ℂ) ∈ rightHalfPlane := by
    rw [mem_rightHalfPlane_iff]; simpa using hm_pos
  have hfreq : ∃ᶠ z in 𝓝[≠] (m : ℂ), g z = g (a : ℂ) := by
    rw [Filter.Frequently]; intro hev
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    let δ : ℝ := min (ε / 2) ((b - a) / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
    let z : ℂ := ((m + δ : ℝ) : ℂ)
    have hz_ball : z ∈ ball (m : ℂ) ε := by
      rw [mem_ball, dist_eq_norm,
        show z - (m : ℂ) = (δ : ℂ) by dsimp [z]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hz_ne : z ≠ (m : ℂ) := fun h ↦ hδ_pos.ne' (by
      have h1 := Complex.ofReal_inj.mp h; linarith)
    have hmδ_mem : m + δ ∈ Icc a b := ⟨by dsimp [m]; linarith [hδ_pos], by
      have : δ ≤ (b - a) / 4 := min_le_right _ _
      dsimp [m]; linarith⟩
    exact hball hz_ball hz_ne (hg_const_Icc (m + δ) hmδ_mem)
  have hEqOn := (hg_diff.analyticOnNhd isOpen_rightHalfPlane).eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const isPreconnected_rightHalfPlane hm_mem hfreq
  rcases hg_nonconst with ⟨x₁, hx₁, x₂, hx₂, hne⟩
  have h1 := hEqOn (show (x₁ : ℂ) ∈ rightHalfPlane by
    rw [mem_rightHalfPlane_iff]; simpa using hx₁)
  have h2 := hEqOn (show (x₂ : ℂ) ∈ rightHalfPlane by
    rw [mem_rightHalfPlane_iff]; simpa using hx₂)
  exact hne (h1.trans h2.symm)

private lemma iteratedDeriv_comp_const_mul {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (c : ℂ) : ∀ k : ℕ, iteratedDeriv k (fun z ↦ f (c * z)) 0 = c ^ k * iteratedDeriv k f 0 := by
  intro k
  have hd_ev : ∀ r : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ ball (0 : ℂ) δ,
        iteratedDeriv r (fun w ↦ f (c * w)) z = c ^ r * iteratedDeriv r f (c * z) := fun r ↦ by
    induction r with
    | zero => exact ⟨1, zero_lt_one, fun z _ ↦ by simp⟩
    | succ r ih =>
      obtain ⟨δ, hδ, hrec⟩ := ih
      let δ' : ℝ := if ‖c‖ = 0 then min δ 1 else min δ ((1 / 2) / ‖c‖)
      have hδ' : 0 < δ' := by
        dsimp [δ']; split_ifs with hc0
        · exact lt_min hδ zero_lt_one
        · exact lt_min hδ (div_pos (by norm_num) (lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc0)))
      refine ⟨δ', hδ', fun z hz ↦ ?_⟩
      have hzδ : z ∈ ball (0 : ℂ) δ :=
        ball_subset_ball (by dsimp [δ']; split_ifs <;> exact min_le_left _ _) hz
      have hcz_ball : c * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right, norm_mul]
        by_cases hc0 : ‖c‖ = 0
        · simp [hc0]
        · have hz_lt : ‖z‖ < (1 / 2) / ‖c‖ := (mem_ball_zero_iff.mp hz).trans_le
            (by dsimp [δ']; simp only [hc0, ↓reduceIte]; exact min_le_right _ _)
          have hpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc0)
          calc ‖c‖ * ‖z‖ < ‖c‖ * ((1 / 2) / ‖c‖) := mul_lt_mul_of_pos_left hz_lt hpos
            _ = 1 / 2 := mul_div_cancel₀ _ hc0
            _ < 1 := by norm_num
      have hcd : ContDiffOn ℂ ((r + 1 : ℕ) : WithTop ℕ∞) f (ball (0 : ℂ) 1) :=
        (hf.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
      have hdiffW : DifferentiableAt ℂ (iteratedDerivWithin r f (ball (0 : ℂ) 1)) (c * z) :=
        (hcd.differentiableOn_iteratedDerivWithin (by norm_cast; omega)
          isOpen_ball.uniqueDiffOn).differentiableAt (isOpen_ball.mem_nhds hcz_ball)
      have hevW : iteratedDerivWithin r f (ball (0 : ℂ) 1) =ᶠ[𝓝 (c * z)] iteratedDeriv r f := by
        filter_upwards [isOpen_ball.mem_nhds hcz_ball] with w hw
        exact iteratedDerivWithin_eq_iteratedDeriv isOpen_ball.uniqueDiffOn
          (((hcd w hw).contDiffAt (isOpen_ball.mem_nhds hw)).of_le (by norm_cast; omega)) hw
      have hfr_diff : DifferentiableAt ℂ (iteratedDeriv r f) (c * z) :=
        hdiffW.congr_of_eventuallyEq hevW.symm
      have hev : (fun w ↦ iteratedDeriv r (fun y ↦ f (c * y)) w) =ᶠ[𝓝 z]
          fun w ↦ c ^ r * iteratedDeriv r f (c * w) := by
        filter_upwards [isOpen_ball.mem_nhds hzδ] with w hw
        exact hrec w hw
      have hcomp : HasDerivAt (fun w ↦ c ^ r * iteratedDeriv r f (c * w))
          (c ^ r * (deriv (iteratedDeriv r f) (c * z) * c)) z := by
        have hm : HasDerivAt (fun w : ℂ ↦ c * w) c z := by
          simpa using (hasDerivAt_id z).const_mul c
        exact (hfr_diff.hasDerivAt.comp z hm).const_mul (c ^ r)
      rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv, iteratedDeriv_succ, pow_succ]
      ring
  obtain ⟨δ, hδ, hrec⟩ := hd_ev k
  simpa using hrec 0 (mem_ball_self hδ)

private lemma real_im_zero_of_ball_conj {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hG_real : ∀ u ∈ Ioo (0 : ℝ) 1, (G (u : ℂ)).im = 0) :
    ∀ u ∈ Ioo (-1 : ℝ) 1, (G (u : ℂ)).im = 0 := by
  let Gc : ℂ → ℂ := fun u ↦ starRingEnd ℂ (G (starRingEnd ℂ u))
  have hGc_diff : DifferentiableOn ℂ Gc (ball 0 1) := fun u hu ↦ by
    have hsu : starRingEnd ℂ u ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hu
    have hG_at := (hG.differentiableAt (isOpen_ball.mem_nhds hsu)).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hG_at
    have hconj_nhds : Tendsto (starRingEnd ℂ) (𝓝[≠] u) (𝓝[≠] (starRingEnd ℂ u)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_of_mem self_mem_nhdsWithin fun w (hw : w ≠ u) hsw ↦
          hw ((starRingEnd ℂ).injective hsw)
    have hcomp0 := Complex.continuous_conj.continuousAt.tendsto.comp (hslope.comp hconj_nhds)
    have hcomp : Tendsto (slope Gc u) (𝓝[≠] u)
        (𝓝 (starRingEnd ℂ (deriv G (starRingEnd ℂ u)))) := by
      refine hcomp0.congr' (Eventually.of_forall fun w ↦ ?_)
      dsimp only [Function.comp_def, Gc]
      rw [slope_def_field, slope_def_field]
      simp only [map_div₀, map_sub, Complex.conj_conj]
    exact (hasDerivAt_iff_tendsto_slope.mpr hcomp).differentiableAt.differentiableWithinAt
  have hfreq : ∃ᶠ u in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), G u = Gc u := by
    rw [Filter.Frequently]; intro hev
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let u : ℂ := ((1 / 2 + δ : ℝ) : ℂ)
    have hu_ball : u ∈ ball ((1 / 2 : ℝ) : ℂ) ε := by
      rw [mem_ball, dist_eq_norm,
        show u - ((1 / 2 : ℝ) : ℂ) = (δ : ℂ) by dsimp [u]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hu_ne : u ≠ ((1 / 2 : ℝ) : ℂ) := fun h ↦ hδ_pos.ne' (by
      have h1 := Complex.ofReal_inj.mp h; linarith)
    have hu_Ioo : 1 / 2 + δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by
      have : δ ≤ 1 / 4 := min_le_right _ _; linarith⟩
    have him0 : (G u).im = 0 := hG_real (1 / 2 + δ) hu_Ioo
    have hu_eq : G u = Gc u := by
      dsimp only [Gc]
      rw [Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr him0]
    exact hball hu_ball hu_ne hu_eq
  have hEq := (hG.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hGc_diff.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected
    (show ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 by
      rw [mem_ball_zero_iff, Complex.norm_real]; norm_num) hfreq
  intro u hu
  have hu_ball : (u : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hu
  have h1 := congrArg Complex.im (hEq hu_ball)
  dsimp only [Gc] at h1
  rw [Complex.conj_ofReal, Complex.conj_im] at h1
  linarith

/-! ### 2. Period-disk Koenigs lift (`period_disk_lift`) -/

private lemma cayley_norm_lt_one_of_re_pos {ζ : ℂ} (hζ : ζ ∈ rightHalfPlane) :
    ‖(ζ - 1) / (ζ + 1)‖ < 1 := by
  have hre : 0 < ζ.re := mem_rightHalfPlane_iff.mp hζ
  have hne : ζ + 1 ≠ 0 := fun h ↦ by
    have h1 := congrArg Complex.re h; simp at h1; linarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.add_re, Complex.add_im, add_zero]
  nlinarith

private lemma inv_cayley_re_pos_of_norm_lt_one {c : ℂ} (hc : ‖c‖ < 1) :
    ((1 + c) / (1 - c)) ∈ rightHalfPlane := by
  have hne : 1 - c ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hc; linarith
  rw [mem_rightHalfPlane_iff, Complex.div_re, ← add_div]
  refine div_pos ?_ (Complex.normSq_pos.mpr hne)
  have hsq : c.re * c.re + c.im * c.im < 1 := by
    simpa [Complex.sq_norm, Complex.normSq_apply] using
      (sq_lt_one_iff₀ (norm_nonneg c)).mpr hc
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im, zero_add, zero_sub]
  nlinarith

private lemma exists_nat_root_in_ball {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ q ∈ ball (0 : ℂ) 1, q ^ m = u := by
  by_cases hu0 : u = 0
  · refine ⟨0, mem_ball_self zero_lt_one, ?_⟩
    rw [hu0, zero_pow (by omega)]
  · have hnorm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    have hnpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let r : ℝ := ‖u‖ ^ ((m : ℝ)⁻¹)
    let θ : ℝ := u.arg / (m : ℝ)
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hnpos _
    have hr_lt : r < 1 := Real.rpow_lt_one hnpos.le hnorm (inv_pos.mpr (by positivity))
    refine ⟨q, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr_lt
    · rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      have hrm : r ^ m = ‖u‖ := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      have hθm : (m : ℂ) * ((θ : ℂ) * Complex.I) = (u.arg : ℂ) * Complex.I := by
        dsimp [θ]; push_cast
        have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hm0]
      rw [hrm, hθm, Complex.norm_mul_exp_arg_mul_I]

private lemma period_int_of_period {g : ℂ → ℂ} {P : ℝ}
    (hper : ∀ z ∈ rightHalfPlane, g (z + (P : ℂ) * Complex.I) = g z) :
    ∀ (k : ℤ) {z : ℂ}, z ∈ rightHalfPlane →
      g (z + (k : ℂ) * (((|P| : ℝ) : ℂ) * Complex.I)) = g z := by
  have hg_per_neg : ∀ z ∈ rightHalfPlane, g (z - (P : ℂ) * Complex.I) = g z := fun z hz ↦ by
    have hz_sub : z - (P : ℂ) * Complex.I ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff] at hz ⊢; simpa using hz
    simpa [sub_add_cancel] using (hper (z - (P : ℂ) * Complex.I) hz_sub).symm
  have hg_per_pos : ∀ z ∈ rightHalfPlane, g (z + ((|P| : ℝ) : ℂ) * Complex.I) = g z :=
    fun z hz ↦ by
      rcases le_or_gt 0 P with hP0 | hP0
      · rw [abs_of_nonneg hP0]; exact hper z hz
      · rw [abs_of_neg hP0]; push_cast
        simpa [neg_mul, sub_eq_add_neg] using hg_per_neg z hz
  have hg_per_abs_neg : ∀ z ∈ rightHalfPlane, g (z - ((|P| : ℝ) : ℂ) * Complex.I) = g z :=
    fun z hz ↦ by
      have hz_sub : z - ((|P| : ℝ) : ℂ) * Complex.I ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff] at hz ⊢; simpa using hz
      simpa [sub_add_cancel] using (hg_per_pos (z - ((|P| : ℝ) : ℂ) * Complex.I) hz_sub).symm
  have hnat_pos : ∀ (n : ℕ) {z : ℂ}, z ∈ rightHalfPlane →
      g (z + (n : ℂ) * (((|P| : ℝ) : ℂ) * Complex.I)) = g z := fun n ↦ by
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have hn : z + (n : ℂ) * (((|P| : ℝ) : ℂ) * Complex.I) ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff] at hz ⊢; simpa using hz
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hg_per_pos _ hn, ih hz]
  have hnat_neg : ∀ (n : ℕ) {z : ℂ}, z ∈ rightHalfPlane →
      g (z - (n : ℂ) * (((|P| : ℝ) : ℂ) * Complex.I)) = g z := fun n ↦ by
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have hn : z - (n : ℂ) * (((|P| : ℝ) : ℂ) * Complex.I) ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff] at hz ⊢; simpa using hz
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, sub_add_eq_sub_sub,
        hg_per_abs_neg _ hn, ih hz]
  intro k z hz
  cases k with
  | ofNat n => simpa using hnat_pos n hz
  | negSucc n =>
    convert hnat_neg (n + 1) hz using 2
    push_cast; ring

/-- **Period-disk Koenigs lift**: if `g` is holomorphic on `rightHalfPlane`, maps `rightHalfPlane`
into `rightHalfPlane`, is real-valued and nonconstant on `(0, ∞)` with limit `w > 0`
at `+∞`, has a nonzero pure-imaginary period `P i`, and satisfies `f (g z) = g (z + 1)` where `f`
is analytic at `w` fixing `w` with multiplier `λ = deriv f w ∈ (0, 1)`, then `g` factors globally
through a holomorphic map `G : ball 0 1 → rightHalfPlane` via `g z = G (λ ^ z)`, with `G 0 = w`,
`G (λ u) = f (G u)` on `ball 0 1`, `G` real on `(-1, 1)`, and `deriv G 0 ≠ 0`. -/
theorem period_disk_lift {g f : ℂ → ℂ} {P w : ℝ}
    (hg_diff : DifferentiableOn ℂ g rightHalfPlane)
    (hg_maps : MapsTo g rightHalfPlane rightHalfPlane)
    (hg_real : ∀ x : ℝ, 0 < x → (g (x : ℂ)).im = 0)
    (hg_nonconst : ∃ x₁ ∈ Ioi (0 : ℝ), ∃ x₂ ∈ Ioi (0 : ℝ), g (x₁ : ℂ) ≠ g (x₂ : ℂ))
    (hP : P ≠ 0) (hg_per : ∀ z ∈ rightHalfPlane, g (z + (P : ℂ) * Complex.I) = g z)
    (hw_pos : 0 < w) (hg_tend : Tendsto (fun x : ℝ ↦ (g (x : ℂ)).re) atTop (𝓝 w))
    (hf_an : AnalyticAt ℂ f (w : ℂ)) (hfix : f (w : ℂ) = (w : ℂ))
    (hlam_pos : 0 < (deriv f (w : ℂ)).re) (hlam_lt : (deriv f (w : ℂ)).re < 1)
    (hlam_im : (deriv f (w : ℂ)).im = 0)
    (hg_eq : ∀ z ∈ rightHalfPlane, f (g z) = g (z + 1)) :
    let lam : ℝ := (deriv f (w : ℂ)).re
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball (0 : ℂ) 1) ∧
      MapsTo G (ball (0 : ℂ) 1) rightHalfPlane ∧
      G 0 = (w : ℂ) ∧
      (∀ u ∈ ball (0 : ℂ) 1, G ((lam : ℂ) * u) = f (G u)) ∧
      (∀ z ∈ rightHalfPlane, G (Complex.exp (z * (Real.log lam : ℂ))) = g z) ∧
      (∀ u ∈ Ioo (-1 : ℝ) 1, (G (u : ℂ)).im = 0) ∧
      deriv G 0 ≠ 0 := by
  intro lam
  have hlam_eq : deriv f (w : ℂ) = (lam : ℂ) := Complex.ext rfl hlam_im
  let P' : ℝ := |P|
  have hP' : 0 < P' := abs_pos.mpr hP
  have hg_per_int := period_int_of_period hg_per
  let αc : ℂ := ((- (P' / (2 * Real.pi)) : ℝ) : ℂ)
  have hαc_neg : -(P' / (2 * Real.pi)) < 0 := neg_neg_iff_pos.mpr (div_pos hP' Real.two_pi_pos)
  let zq : ℂ → ℂ := fun q ↦ αc * Complex.log q
  have hzq_rhp : ∀ {q : ℂ}, q ∈ ball (0 : ℂ) 1 \ {0} → zq q ∈ rightHalfPlane := fun {q} hq ↦ by
    have hq_norm : ‖q‖ < 1 := mem_ball_zero_iff.mp hq.1
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq.2
    have hlog_neg : Real.log ‖q‖ < 0 := Real.log_neg hq_pos hq_norm
    rw [mem_rightHalfPlane_iff]
    dsimp only [zq, αc]
    rw [Complex.re_ofReal_mul, Complex.log_re]
    exact mul_pos_of_neg_of_neg hαc_neg hlog_neg
  let h : ℂ → ℂ := fun q ↦ g (zq q)
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1 \ {0}) := fun q₀ hq₀ ↦ by
    have hq₀_ne : q₀ ≠ 0 := hq₀.2
    have hq₀_norm : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀_ne
    let W : Set ℂ := (ball (0 : ℂ) 1 \ {0}) ∩ ball q₀ ‖q₀‖
    have hW_mem : W ∈ 𝓝[(ball (0 : ℂ) 1 \ {0})] q₀ :=
      inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (mem_ball_self hq₀_norm))
    let wq : ℂ → ℂ := fun q ↦ zq q₀ + αc * Complex.log (q / q₀)
    have hwq_eq : ∀ q ∈ W, h q = g (wq q) := fun q hq ↦ by
      have hq_ne : q ≠ 0 := hq.1.2
      have hexp : Complex.exp (Complex.log q) =
          Complex.exp (Complex.log q₀ + Complex.log (q / q₀)) := by
        rw [Complex.exp_add, Complex.exp_log hq_ne, Complex.exp_log hq₀_ne,
          Complex.exp_log (div_ne_zero hq_ne hq₀_ne), mul_div_cancel₀ _ hq₀_ne]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hmul_eq : zq q = wq q + ((-k : ℤ) : ℂ) * ((P' : ℂ) * Complex.I) := by
        dsimp only [zq, wq]
        rw [hk, mul_add, mul_add, show αc * ((k : ℂ) * (2 * Real.pi * Complex.I)) =
          ((-k : ℤ) : ℂ) * ((P' : ℂ) * Complex.I) by
            dsimp [αc]; push_cast; field_simp [Real.two_pi_pos.ne']]
      have hwq_rhp : wq q ∈ rightHalfPlane := by
        have hre : (wq q).re = (zq q).re := by
          have h1 := congrArg Complex.re hmul_eq
          simp only [Complex.add_re, Int.cast_neg, Complex.neg_re, Complex.neg_im,
            Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
            zero_mul, add_zero, neg_zero] at h1
          linarith
        rw [mem_rightHalfPlane_iff, hre]
        exact mem_rightHalfPlane_iff.mp (hzq_rhp hq.1)
      dsimp only [h]
      rw [hmul_eq, hg_per_int (-k) hwq_rhp]
    have hslit : q₀ / q₀ ∈ Complex.slitPlane := by
      rw [div_self hq₀_ne]; exact Complex.one_mem_slitPlane
    have hwq_diff : DifferentiableAt ℂ wq q₀ :=
      (differentiableAt_const _).add (((analyticAt_id.div analyticAt_const hq₀_ne).clog hslit
        |>.differentiableAt).const_mul αc)
    have hcomp_diff : DifferentiableAt ℂ (fun q ↦ g (wq q)) q₀ :=
      (hg_diff.differentiableAt (isOpen_rightHalfPlane.mem_nhds (by
        dsimp [wq]; simp only [div_self hq₀_ne, Complex.log_one, mul_zero, add_zero]
        exact hzq_rhp hq₀))).comp q₀ hwq_diff
    exact (hcomp_diff.differentiableWithinAt).congr_of_eventuallyEq
      (eventually_of_mem hW_mem hwq_eq) (hwq_eq q₀ ⟨hq₀, mem_ball_self hq₀_norm⟩)
  let c : ℂ → ℂ := fun q ↦ (h q - 1) / (h q + 1)
  have hc_diff : DifferentiableOn ℂ c (ball (0 : ℂ) 1 \ {0}) := fun q hq ↦ by
    have hh_rhp : h q ∈ rightHalfPlane := hg_maps (hzq_rhp hq)
    have hne : h q + 1 ≠ 0 := fun h0 ↦ by
      have h1 := congrArg Complex.re h0; simp at h1; linarith [mem_rightHalfPlane_iff.mp hh_rhp]
    exact ((hh_diff q hq).sub (differentiableWithinAt_const 1)).div
      ((hh_diff q hq).add (differentiableWithinAt_const 1)) hne
  have hc_bdd : BddAbove (norm ∘ c '' (ball (0 : ℂ) 1 \ {0})) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (cayley_norm_lt_one_of_re_pos (hg_maps (hzq_rhp hq))).le
  let cExt : ℂ → ℂ := Function.update c 0 (limUnder (𝓝[≠] (0 : ℂ)) c)
  have hcExt_diff : DifferentiableOn ℂ cExt (ball (0 : ℂ) 1) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hc_diff hc_bdd
  have hcExt0 : cExt 0 = ((w - 1 : ℝ) : ℂ) / ((w + 1 : ℝ) : ℂ) := by
    let qn : ℕ → ℂ := fun n ↦ ((Real.exp (-(2 * Real.pi / P') * (n + 1 : ℝ)) : ℝ) : ℂ)
    have hqn_mem : ∀ n : ℕ, qn n ∈ (ball (0 : ℂ) 1 \ {0}) ∩ {0}ᶜ := fun n ↦ by
      have hpos : 0 < Real.exp (-(2 * Real.pi / P') * (n + 1 : ℝ)) := Real.exp_pos _
      have hlt : Real.exp (-(2 * Real.pi / P') * (n + 1 : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
          (neg_neg_iff_pos.mpr (div_pos Real.two_pi_pos hP')) (by positivity))
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hpos.le]; exact hlt
      · exact Complex.ofReal_ne_zero.mpr hpos.ne'
      · exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have hqn_tend : Tendsto qn atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hqn_mem n).2⟩
      have harg_tend : Tendsto (fun n : ℕ ↦ -(2 * Real.pi / P') * (n + 1 : ℝ)) atTop atBot :=
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
          (neg_neg_iff_pos.mpr (div_pos Real.two_pi_pos hP'))
      have hexp_tend : Tendsto (fun n : ℕ ↦ Real.exp (-(2 * Real.pi / P') * (n + 1 : ℝ)))
          atTop (𝓝 0) := Real.tendsto_exp_atBot.comp harg_tend
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hexp_tend
    have hcn_val : ∀ n : ℕ, c (qn n) =
        (g (((n + 1 : ℝ) : ℂ)) - 1) / (g (((n + 1 : ℝ) : ℂ)) + 1) := fun n ↦ by
      have hzq_n : zq (qn n) = ((n + 1 : ℝ) : ℂ) := by
        dsimp [zq, qn, αc]
        rw [← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
        push_cast; field_simp [hP'.ne', Real.two_pi_pos.ne']
      simp only [c, h, hzq_n]
    have hg_n_tend : Tendsto (fun n : ℕ ↦ g (((n + 1 : ℝ) : ℂ))) atTop (𝓝 (w : ℂ)) := by
      have hg_r_tend : Tendsto (fun n : ℕ ↦ (g (((n + 1 : ℝ) : ℂ))).re) atTop (𝓝 w) :=
        hg_tend.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have hg_eq_re : (fun n : ℕ ↦ g (((n + 1 : ℝ) : ℂ))) =
          fun n : ℕ ↦ ((g (((n + 1 : ℝ) : ℂ))).re : ℂ) :=
        funext fun n ↦ Complex.ext rfl (hg_real (n + 1) (by positivity))
      rw [hg_eq_re]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hg_r_tend
    have hc_qn_tend : Tendsto (fun n : ℕ ↦ c (qn n)) atTop
        (𝓝 (((w - 1 : ℝ) : ℂ) / ((w + 1 : ℝ) : ℂ))) := by
      simp_rw [hcn_val]
      have hw1 : (w : ℂ) + 1 ≠ 0 := fun h0 ↦ by
        have h1 := congrArg Complex.re h0; simp at h1; linarith
      have hc_t : Tendsto (fun n : ℕ ↦ (g (((n + 1 : ℝ) : ℂ)) - 1) / (g (((n + 1 : ℝ) : ℂ)) + 1))
          atTop (𝓝 (((w : ℂ) - 1) / ((w : ℂ) + 1))) :=
        (hg_n_tend.sub (tendsto_const_nhds (x := (1 : ℂ)))).div
          (hg_n_tend.add (tendsto_const_nhds (x := (1 : ℂ)))) hw1
      push_cast at hc_t ⊢; exact hc_t
    have hcExt_cont : Tendsto cExt (𝓝[≠] (0 : ℂ)) (𝓝 (cExt 0)) :=
      ((hcExt_diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hc_tend : Tendsto c (𝓝[≠] (0 : ℂ)) (𝓝 (cExt 0)) :=
      hcExt_cont.congr' (eventually_of_mem self_mem_nhdsWithin fun q hq ↦
        Function.update_of_ne hq _ _)
    exact tendsto_nhds_unique (hc_tend.comp hqn_tend) hc_qn_tend
  have hcExt_maps : MapsTo cExt (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun q hq ↦ by
    rw [mem_ball_zero_iff]
    by_cases hq0 : q = 0
    · rw [hq0, hcExt0]
      have hwr : (w : ℂ) ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; exact hw_pos
      have hc := cayley_norm_lt_one_of_re_pos hwr
      push_cast; exact hc
    · dsimp only [cExt]; rw [Function.update_of_ne hq0]
      exact cayley_norm_lt_one_of_re_pos (hg_maps (hzq_rhp ⟨hq, hq0⟩))
  let hExt : ℂ → ℂ := fun q ↦ (1 + cExt q) / (1 - cExt q)
  have hhExt_diff : DifferentiableOn ℂ hExt (ball (0 : ℂ) 1) := fun q hq ↦ by
    have hnorm : ‖cExt q‖ < 1 := mem_ball_zero_iff.mp (hcExt_maps hq)
    have hne : 1 - cExt q ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by rw [← h0, norm_one] at hnorm; linarith
    exact ((differentiableWithinAt_const 1).add (hcExt_diff q hq)).div
      ((differentiableWithinAt_const 1).sub (hcExt_diff q hq)) hne
  have hhExt_maps : MapsTo hExt (ball (0 : ℂ) 1) rightHalfPlane := fun q hq ↦
    inv_cayley_re_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hcExt_maps hq))
  have hhExt_eq_h : ∀ {q : ℂ}, q ∈ ball (0 : ℂ) 1 \ {0} → hExt q = h q := fun {q} hq ↦ by
    have hq_rhp : h q ∈ rightHalfPlane := hg_maps (hzq_rhp hq)
    have hh1 : h q + 1 ≠ 0 := fun h0 ↦ by
      have h1 := congrArg Complex.re h0; simp at h1; linarith [mem_rightHalfPlane_iff.mp hq_rhp]
    have hc_eq : cExt q = (h q - 1) / (h q + 1) := Function.update_of_ne hq.2 _ _
    dsimp only [hExt]; rw [hc_eq]; field_simp [hh1]; ring
  have hhExt0 : hExt 0 = (w : ℂ) := by
    have hw1 : (w : ℂ) + 1 ≠ 0 := fun h0 ↦ by
      have h1 := congrArg Complex.re h0; simp at h1; linarith
    dsimp only [hExt]; rw [hcExt0]; push_cast; field_simp [hw1]; ring
  let κ : ℝ := Real.exp (-(2 * Real.pi / P'))
  have hκ_pos : 0 < κ := Real.exp_pos _
  have hκ_lt : κ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (div_pos Real.two_pi_pos hP'))
  have hhExt_conj : ∀ q ∈ ball (0 : ℂ) 1, hExt ((κ : ℂ) * q) = f (hExt q) := fun q hq ↦ by
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero, hhExt0, hfix]
    · have hκq_mem : (κ : ℂ) * q ∈ ball (0 : ℂ) 1 \ {0} := by
        refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ_pos.ne') hq0⟩
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ_pos.le]
        exact (mul_le_of_le_one_left (norm_nonneg q) hκ_lt.le).trans_lt (mem_ball_zero_iff.mp hq)
      rw [hhExt_eq_h hκq_mem, hhExt_eq_h ⟨hq, hq0⟩]
      have hexp_eq : Complex.exp (Complex.log ((κ : ℂ) * q)) =
          Complex.exp (Complex.log (κ : ℂ) + Complex.log q) := by
        rw [Complex.exp_add, Complex.exp_log hκq_mem.2,
          Complex.exp_log (Complex.ofReal_ne_zero.mpr hκ_pos.ne'), Complex.exp_log hq0]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have hlogκ : Complex.log (κ : ℂ) = ((-(2 * Real.pi / P') : ℝ) : ℂ) := by
        dsimp [κ]; rw [← Complex.ofReal_log hκ_pos.le, Real.log_exp]
      have hzq_step :
          zq ((κ : ℂ) * q) = (zq q + 1) + ((-k : ℤ) : ℂ) * ((P' : ℂ) * Complex.I) := by
        dsimp [zq]; rw [hk, hlogκ, mul_add, mul_add,
          show αc * ((-(2 * Real.pi / P') : ℝ) : ℂ) = 1 by
            dsimp [αc]; push_cast; field_simp [hP'.ne', Real.two_pi_pos.ne'],
          show αc * ((k : ℂ) * (2 * Real.pi * Complex.I)) =
            ((-k : ℤ) : ℂ) * ((P' : ℂ) * Complex.I) by
              dsimp [αc]; push_cast; field_simp [Real.two_pi_pos.ne']]
        ring
      have hzq1_rhp : zq q + 1 ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff, Complex.add_re, Complex.one_re]
        linarith [mem_rightHalfPlane_iff.mp (hzq_rhp ⟨hq, hq0⟩)]
      dsimp only [h]
      rw [hzq_step, hg_per_int (-k) hzq1_rhp, hg_eq _ (hzq_rhp ⟨hq, hq0⟩)]
  have hnorm0 : 0 < ‖deriv f (w : ℂ)‖ := by
    rw [hlam_eq, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]; exact hlam_pos
  have hnorm1 : ‖deriv f (w : ℂ)‖ < 1 := by
    rw [hlam_eq, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]; exact hlam_lt
  obtain ⟨rK, hrK, _, _, _, hK_diff, _, hK_iter⟩ :=
    Dynamics.exists_koenigs_attracting_ball hf_an hfix hnorm0 hnorm1
  obtain ⟨Θ, hΘ_coe, hw_src, _, _, _, _, _, _⟩ :=
    (Dynamics.isKoenigsLinearizer_koenigsCoord hf_an hfix hnorm0
      hnorm1).exists_openPartialHomeomorph_symm hf_an.continuousAt hfix
  have hcont0 : ContinuousAt hExt 0 :=
    (hhExt_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
  have hnhds_ball : {q : ℂ | q ∈ ball (0 : ℂ) 1 ∧ hExt q ∈ ball (w : ℂ) rK ∧
      hExt q ∈ Θ.source} ∈ 𝓝 (0 : ℂ) := by
    change ball (0 : ℂ) 1 ∩ (hExt ⁻¹' ball (w : ℂ) rK ∩ hExt ⁻¹' Θ.source) ∈ 𝓝 (0 : ℂ)
    exact Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      (Filter.inter_mem
        (hcont0.tendsto (by rw [hhExt0]; exact ball_mem_nhds (w : ℂ) hrK))
        (hcont0.tendsto (by rw [hhExt0]; exact Θ.open_source.mem_nhds hw_src)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds_ball
  let δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos zero_lt_one
  let φ : ℂ → ℂ := fun q ↦ Dynamics.koenigsCoord f (w : ℂ) (hExt q)
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 δ₀) := fun q hq ↦
    ((hK_diff.differentiableAt (isOpen_ball.mem_nhds
      (hδ_sub (ball_subset_ball (min_le_left _ _) hq)).2.1)).comp q
      (hhExt_diff.differentiableAt (isOpen_ball.mem_nhds
        (hδ_sub (ball_subset_ball (min_le_left _ _) hq)).1))).differentiableWithinAt
  have hφ0 : φ 0 = 0 := by
    simp [φ, hhExt0, Dynamics.koenigsCoord_self (show IsFixedPt f (w : ℂ) from hfix)]
  have hφ_conj : ∀ q ∈ ball (0 : ℂ) δ₀, φ ((κ : ℂ) * q) = (lam : ℂ) * φ q := fun q hq ↦ by
    have hq_mem := hδ_sub (ball_subset_ball (min_le_left _ _) hq)
    dsimp only [φ]
    rw [hhExt_conj q hq_mem.1, ← hlam_eq]
    simpa using hK_iter (hExt q) hq_mem.2.1 1
  have hφ_nonneg_deriv : ∃ m : ℕ, iteratedDeriv m φ 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ q ∈ ball (0 : ℂ) δ₀, φ q = 0 := fun q hq ↦ by
      rw [← Complex.taylorSeries_eq_on_ball' hq hφ_diff]
      simp [hall]
    have hconst_ball : ∀ q ∈ ball (0 : ℂ) δ₀, hExt q = (w : ℂ) := fun q hq ↦ by
      have hq_mem := hδ_sub (ball_subset_ball (min_le_left _ _) hq)
      exact Θ.injOn hq_mem.2.2 hw_src (by
        simpa [φ, hΘ_coe, Dynamics.koenigsCoord_self (show IsFixedPt f (w : ℂ) from hfix)]
          using hzero q hq)
    let x₀ : ℝ := max 1 (-(P' / (2 * Real.pi)) * Real.log (δ₀ / 2))
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hfreq_g : ∃ᶠ z in 𝓝[≠] ((x₀ + 1 : ℝ) : ℂ), g z = (w : ℂ) := by
      rw [Filter.Frequently]; intro hev
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
      let t : ℝ := (x₀ + 1) + min (ε / 2) (1 / 2)
      have hq_val : Real.exp (-(2 * Real.pi / P') * t) < δ₀ := by
        have ht_gt : x₀ < t := by
          dsimp [t]; linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 : -(2 * Real.pi / P') * t < Real.log (δ₀ / 2) := by
          have hlog_eq : -(2 * Real.pi / P') * (-(P' / (2 * Real.pi)) * Real.log (δ₀ / 2)) =
              Real.log (δ₀ / 2) := by field_simp [hP'.ne', Real.two_pi_pos.ne']
          nlinarith [le_max_right (1 : ℝ) (-(P' / (2 * Real.pi)) * Real.log (δ₀ / 2)),
            div_pos Real.two_pi_pos hP']
        calc Real.exp (-(2 * Real.pi / P') * t) < δ₀ / 2 :=
              (Real.exp_lt_exp.mpr h1).trans_eq (Real.exp_log (half_pos hδ₀_pos))
          _ < δ₀ := half_lt_self hδ₀_pos
      let qt : ℂ := ((Real.exp (-(2 * Real.pi / P') * t) : ℝ) : ℂ)
      have hqt_mem : qt ∈ ball (0 : ℂ) δ₀ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hq_val
      have hqt_ball1 : qt ∈ ball (0 : ℂ) 1 \ {0} := ⟨ball_subset_ball (min_le_right _ _) hqt_mem,
        Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'⟩
      have hzt : zq qt = (t : ℂ) := by
        dsimp [zq, qt, αc]
        rw [← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
        push_cast; field_simp [hP'.ne', Real.two_pi_pos.ne']
      have hgt : g (t : ℂ) = (w : ℂ) := by
        rw [← hzt, show g (zq qt) = h qt from rfl, ← hhExt_eq_h hqt_ball1, hconst_ball qt hqt_mem]
      have ht_ball : (t : ℂ) ∈ ball ((x₀ + 1 : ℝ) : ℂ) ε := by
        rw [mem_ball, dist_eq_norm, show (t : ℂ) - ((x₀ + 1 : ℝ) : ℂ) =
          ((min (ε / 2) (1 / 2) : ℝ) : ℂ) by dsimp [t]; push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (lt_min (half_pos hε) (by norm_num)).le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      have ht_ne : (t : ℂ) ≠ ((x₀ + 1 : ℝ) : ℂ) := fun h0 ↦ by
        have h1 := Complex.ofReal_inj.mp h0
        dsimp [t] at h1
        linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
      exact hball ht_ball ht_ne hgt
    have hx1_rhp : ((x₀ + 1 : ℝ) : ℂ) ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff]; simp; linarith
    have hg_const :=
      (hg_diff.analyticOnNhd isOpen_rightHalfPlane).eqOn_of_preconnected_of_frequently_eq
        analyticOnNhd_const isPreconnected_rightHalfPlane hx1_rhp hfreq_g
    rcases hg_nonconst with ⟨x₁, hx₁, x₂, hx₂, hne⟩
    exact hne ((hg_const (by rw [mem_rightHalfPlane_iff]; simpa using hx₁)).trans
      (hg_const (by rw [mem_rightHalfPlane_iff]; simpa using hx₂)).symm)
  obtain ⟨m, hm_ne⟩ := hφ_nonneg_deriv
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this; rw [iteratedDeriv_zero] at hm_ne; exact hm_ne hφ0
  have hφ_deriv_scale : ∀ k : ℕ, (κ : ℂ) ^ k * iteratedDeriv k φ 0 =
      (lam : ℂ) * iteratedDeriv k φ 0 := fun k ↦ by
    have hev : (fun q ↦ φ ((κ : ℂ) * q)) =ᶠ[𝓝 (0 : ℂ)] fun q ↦ (lam : ℂ) * φ q := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos)] with q hq
      exact hφ_conj q hq
    have hcomp_deriv :
        iteratedDeriv k (fun q ↦ φ ((κ : ℂ) * q)) 0 = (κ : ℂ) ^ k * iteratedDeriv k φ 0 := by
      let φs : ℂ → ℂ := fun q ↦ φ (δ₀ * q)
      have hφs_diff : DifferentiableOn ℂ φs (ball 0 1) := fun q hq ↦ by
        have hmq : (δ₀ : ℂ) * q ∈ ball (0 : ℂ) δ₀ := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ₀_pos.le]
          simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hq) hδ₀_pos
        exact ((hφ_diff.differentiableAt (isOpen_ball.mem_nhds hmq)).comp q
          (differentiableAt_id.const_mul (δ₀ : ℂ))).differentiableWithinAt
      have hδ₀_ne : (δ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ₀_pos.ne'
      have hs1 : iteratedDeriv k (fun q ↦ φ ((κ : ℂ) * q)) 0 =
          iteratedDeriv k (fun q ↦ φs (((κ / δ₀ : ℝ) : ℂ) * q)) 0 := by
        refine Filter.EventuallyEq.iteratedDeriv_eq k (Eventually.of_forall fun q ↦ ?_)
        dsimp [φs]; congr 1; push_cast; field_simp [hδ₀_ne]
      have hs2 : iteratedDeriv k φ 0 =
          iteratedDeriv k (fun q ↦ φs (((1 / δ₀ : ℝ) : ℂ) * q)) 0 := by
        refine Filter.EventuallyEq.iteratedDeriv_eq k (Eventually.of_forall fun q ↦ ?_)
        dsimp [φs]; congr 1; push_cast; field_simp [hδ₀_ne]
      rw [hs1, hs2, iteratedDeriv_comp_const_mul hφs_diff, iteratedDeriv_comp_const_mul hφs_diff]
      push_cast; rw [← mul_assoc, div_pow, div_pow, one_pow]; field_simp [hδ₀_ne]
    have hrhs_deriv :
        iteratedDeriv k (fun q ↦ (lam : ℂ) * φ q) 0 = (lam : ℂ) * iteratedDeriv k φ 0 :=
      iteratedDeriv_const_mul_field (lam : ℂ) φ
    rw [← hcomp_deriv, hev.iteratedDeriv_eq, hrhs_deriv]
  have hκm_eq : κ ^ m = lam := by
    have h1 : ((κ : ℂ) ^ m - (lam : ℂ)) * iteratedDeriv m φ 0 = 0 := by
      linear_combination hφ_deriv_scale m
    have h2 : (κ : ℂ) ^ m = (lam : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hm_ne)
    exact Complex.ofReal_inj.mp (by simpa using h2)
  have hφ_deriv_zero : ∀ k : ℕ, k ≠ m → iteratedDeriv k φ 0 = 0 := fun k hkm ↦ by
    have h1 : ((κ : ℂ) ^ k - (lam : ℂ)) * iteratedDeriv k φ 0 = 0 := by
      linear_combination hφ_deriv_scale k
    refine (mul_eq_zero.mp h1).resolve_left fun hsub ↦ hkm ?_
    have hpow : κ ^ k = κ ^ m := by
      rw [hκm_eq]; exact Complex.ofReal_inj.mp (by simpa using sub_eq_zero.mp hsub)
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · exact absurd hpow (pow_lt_pow_right_of_lt_one₀ hκ_pos hκ_lt hlt).ne'
    · rfl
    · exact absurd hpow (pow_lt_pow_right_of_lt_one₀ hκ_pos hκ_lt hgt).ne
  let bm : ℂ := ((m.factorial : ℂ))⁻¹ * iteratedDeriv m φ 0
  have hφ_eq_monomial : ∀ q ∈ ball (0 : ℂ) δ₀, φ q = bm * q ^ m := fun q hq ↦ by
    rw [← Complex.taylorSeries_eq_on_ball' hq hφ_diff]
    rw [tsum_eq_single m (fun k hk ↦ by simp [hφ_deriv_zero k hk])]
    dsimp [bm]; ring
  let ζ : ℂ := Complex.exp (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hζ_pow_m : ζ ^ m = 1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (m : ℂ) * ((((2 * Real.pi / (m : ℝ) : ℝ) : ℂ)) * Complex.I) =
      2 * Real.pi * Complex.I by push_cast; field_simp [hm0], Complex.exp_two_pi_mul_I]
  have hhExt_sym : ∀ q ∈ ball (0 : ℂ) 1, hExt (ζ * q) = hExt q := by
    have hrot_diff : DifferentiableOn ℂ (fun q ↦ hExt (ζ * q)) (ball (0 : ℂ) 1) := fun q hq ↦ by
      have hzq : ζ * q ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul]; exact mem_ball_zero_iff.mp hq
      exact ((hhExt_diff.differentiableAt (isOpen_ball.mem_nhds hzq)).comp q
        (differentiableAt_id.const_mul ζ)).differentiableWithinAt
    have hfreq : ∃ᶠ q in 𝓝[≠] (0 : ℂ), hExt (ζ * q) = hExt q := by
      rw [Filter.Frequently]; intro hev
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
      let r : ℝ := min (ε / 2) (δ₀ / 2)
      have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hδ₀_pos)
      have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      have hr_lt_δ₀ : r < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
      have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) δ₀ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt_δ₀
      have hζr_ball : ζ * (r : ℂ) ∈ ball (0 : ℂ) δ₀ := by
        rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]; exact hr_lt_δ₀
      have hφ_eq : φ (ζ * (r : ℂ)) = φ (r : ℂ) := by
        rw [hφ_eq_monomial _ hζr_ball, hφ_eq_monomial _ hr_ball, mul_pow, hζ_pow_m, one_mul]
      have hhExt_eq : hExt (ζ * (r : ℂ)) = hExt (r : ℂ) :=
        Θ.injOn (hδ_sub (ball_subset_ball (min_le_left _ _) hζr_ball)).2.2
          (hδ_sub (ball_subset_ball (min_le_left _ _) hr_ball)).2.2
          (by simpa [φ, hΘ_coe] using hφ_eq)
      exact hball (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact hr_lt_ε) (Complex.ofReal_ne_zero.mpr hr_pos.ne') hhExt_eq
    exact (hrot_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hhExt_diff.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected
      (mem_ball_self zero_lt_one) hfreq
  have hhExt_coeff_zero : ∀ k : ℕ, ¬ (m ∣ k) → iteratedDeriv k hExt 0 = 0 := fun k hndiv ↦ by
    have heq : (fun q ↦ hExt (ζ * q)) =ᶠ[𝓝 (0 : ℂ)] hExt := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with q hq
      exact hhExt_sym q hq
    have hderiv_eq := heq.iteratedDeriv_eq k
    rw [iteratedDeriv_comp_const_mul hhExt_diff ζ k] at hderiv_eq
    have h1 : (ζ ^ k - 1) * iteratedDeriv k hExt 0 = 0 := by linear_combination hderiv_eq
    refine (mul_eq_zero.mp h1).resolve_left fun hsub ↦ hndiv ?_
    have hζk : ζ ^ k = 1 := sub_eq_zero.mp hsub
    dsimp [ζ] at hζk
    rw [← Complex.exp_nat_mul, show (k : ℂ) * (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((((k : ℝ) / (m : ℝ) : ℝ) : ℂ)) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_eq_one_iff] at hζk
    obtain ⟨n, hn⟩ := hζk
    have him : ((k : ℝ) / (m : ℝ)) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hn
    have hkm_eq : (k : ℝ) = (n : ℝ) * (m : ℝ) := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : (k : ℝ) / (m : ℝ) = (n : ℝ) := mul_right_cancel₀ Real.two_pi_pos.ne' him
      field_simp [hm0] at hdiv; exact hdiv.trans (mul_comm _ _)
    have hkm_int : (k : ℤ) = (m : ℤ) * n := by
      have h1 : (k : ℤ) = n * (m : ℤ) := by exact_mod_cast hkm_eq
      rw [h1, mul_comm]
    exact Int.natCast_dvd.mp ⟨n, hkm_int⟩
  let a : ℕ → ℂ := fun k ↦ ((k.factorial : ℂ))⁻¹ * iteratedDeriv k hExt 0
  let G : ℂ → ℂ := fun u ↦ ∑' j : ℕ, a (m * j) * u ^ j
  have hG_eq_hExt : ∀ {u q : ℂ}, q ∈ ball (0 : ℂ) 1 → q ^ m = u → G u = hExt q :=
    fun {u q} hq hqm ↦ by
      have hinj : Injective (fun j : ℕ ↦ m * j) := mul_right_injective₀ (by omega : m ≠ 0)
      have hsupp : ∀ k : ℕ, (fun k : ℕ ↦ a k * q ^ k) k ≠ 0 →
          k ∈ Set.range (fun j : ℕ ↦ m * j) := fun k hk ↦ by
        by_contra hnr
        apply hk
        have hndiv : ¬ (m ∣ k) := fun ⟨j, hj⟩ ↦ hnr ⟨j, hj.symm⟩
        simp [a, hhExt_coeff_zero k hndiv]
      dsimp [G]
      rw [show (fun j : ℕ ↦ a (m * j) * u ^ j) = fun j : ℕ ↦ (fun k : ℕ ↦ a k * q ^ k) (m * j) by
        ext j; rw [← hqm, ← pow_mul]]
      rw [hinj.tsum_eq hsupp]
      simpa [a] using Complex.taylorSeries_eq_on_ball' hq hhExt_diff
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) := by
    intro u₀ hu₀
    let R : ℝ := (‖u₀‖ + 1) / 2
    have hR0 : ‖u₀‖ < R := by dsimp [R]; linarith [mem_ball_zero_iff.mp hu₀]
    have hR1 : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hu₀]
    let r₁ : ℝ := (R + 1) / 2
    have hr₁_gt : R < r₁ := by dsimp [r₁]; linarith
    have hr₁_pos : 0 < r₁ := (norm_nonneg u₀).trans_lt (hR0.trans hr₁_gt)
    have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
    let r₀ : ℝ := r₁ ^ ((m : ℝ)⁻¹)
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hr₁_pos _
    have hr₀_lt : r₀ < 1 := Real.rpow_lt_one hr₁_pos.le hr₁_lt (inv_pos.mpr (by positivity))
    have hsum_hExt := (Complex.hasSum_taylorSeries_on_ball hhExt_diff
      (show (r₀ : ℂ) ∈ ball (0 : ℂ) 1 by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
        exact hr₀_lt)).summable
    have hterm_tend : Tendsto (fun k : ℕ ↦ ‖a k * (r₀ : ℂ) ^ k‖) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]
      have h0 : Tendsto (fun k : ℕ ↦ ‖(k.factorial : ℂ)⁻¹ • ((r₀ : ℂ) - 0) ^ k •
          iteratedDeriv k hExt 0‖) cofinite (𝓝 0) := by
        simpa using hsum_hExt.tendsto_cofinite_zero.norm
      refine h0.congr fun k ↦ ?_
      dsimp only [a]
      rw [smul_eq_mul, smul_eq_mul, sub_zero]
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le, norm_inv,
        Complex.norm_natCast]
      ring
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hterm_tend.eventually (gt_mem_nhds one_pos))
    let C : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), ‖a k * (r₀ : ℂ) ^ k‖
    have hbd_a : ∀ k : ℕ, ‖a k‖ * r₀ ^ k ≤ C := fun k ↦ by
      have hnorm_eq : ‖a k * (r₀ : ℂ) ^ k‖ = ‖a k‖ * r₀ ^ k := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      rw [← hnorm_eq]
      rcases le_or_gt (N + 1) k with hk | hk
      · have h1 := (hN k (by omega)).le
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (N + 1), ‖a j * (r₀ : ℂ) ^ j‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        dsimp [C]; linarith
      · have := Finset.single_le_sum (f := fun j ↦ ‖a j * (r₀ : ℂ) ^ j‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)
        dsimp [C]; linarith
    have hM_sum : Summable fun j : ℕ ↦ C * (R / r₁) ^ j :=
      (summable_geometric_of_lt_one (div_nonneg ((norm_nonneg u₀).trans hR0.le) hr₁_pos.le)
        ((div_lt_one hr₁_pos).mpr hr₁_gt)).mul_left C
    have hball_R : DifferentiableOn ℂ G (ball 0 R) :=
      Complex.differentiableOn_tsum_of_summable_norm hM_sum
        (fun j ↦ ((differentiable_id.pow j).const_mul _).differentiableOn) isOpen_ball
        fun j u hu ↦ by
          have hr₀_pow : r₀ ^ m = r₁ := by
            dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr₁_pos.le,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
          have hr₀m : r₀ ^ (m * j) = r₁ ^ j := by rw [pow_mul, hr₀_pow]
          have hnorm_le : ‖a (m * j)‖ * r₁ ^ j ≤ C := by rw [← hr₀m]; exact hbd_a (m * j)
          have hu_le : ‖u‖ ≤ R := (mem_ball_zero_iff.mp hu).le
          have hinv : r₁ ^ j * (R / r₁) ^ j = R ^ j := by
            rw [← mul_pow, mul_div_cancel₀ _ hr₁_pos.ne']
          rw [norm_mul, norm_pow]
          calc ‖a (m * j)‖ * ‖u‖ ^ j
              ≤ ‖a (m * j)‖ * R ^ j :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_le j) (norm_nonneg _)
            _ = (‖a (m * j)‖ * r₁ ^ j) * (R / r₁) ^ j := by rw [mul_assoc, hinv]
            _ ≤ C * (R / r₁) ^ j := mul_le_mul_of_nonneg_right hnorm_le (by positivity)
    exact (hball_R.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr hR0))).differentiableWithinAt
  have hG_maps : MapsTo G (ball (0 : ℂ) 1) rightHalfPlane := fun u hu ↦ by
    obtain ⟨q, hq_ball, hqm⟩ := exists_nat_root_in_ball hu hm_pos
    rw [hG_eq_hExt hq_ball hqm]
    exact hhExt_maps hq_ball
  have hG0 : G 0 = (w : ℂ) := by
    rw [hG_eq_hExt (mem_ball_self zero_lt_one) (zero_pow (by omega)), hhExt0]
  have hG_conj : ∀ u ∈ ball (0 : ℂ) 1, G ((lam : ℂ) * u) = f (G u) := fun u hu ↦ by
    obtain ⟨q, hq_ball, hqm⟩ := exists_nat_root_in_ball hu hm_pos
    have hκq_ball : (κ : ℂ) * q ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ_pos.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hκ_lt.le).trans_lt (mem_ball_zero_iff.mp hq_ball)
    have hκqm : ((κ : ℂ) * q) ^ m = (lam : ℂ) * u := by
      rw [mul_pow, hqm, ← Complex.ofReal_pow, hκm_eq]
    rw [hG_eq_hExt hκq_ball hκqm, hG_eq_hExt hq_ball hqm, hhExt_conj q hq_ball]
  have hG_lift : ∀ z ∈ rightHalfPlane,
      G (Complex.exp (z * (Real.log lam : ℂ))) = g z := fun z hz ↦ by
    let q : ℂ := Complex.exp (-(((2 * Real.pi / P' : ℝ) : ℂ)) * z)
    have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
    have hq_norm : ‖q‖ < 1 := by
      dsimp [q]; rw [Complex.norm_exp, Real.exp_lt_one_iff, ← Complex.ofReal_neg,
        Complex.re_ofReal_mul]
      exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (div_pos Real.two_pi_pos hP'))
        (mem_rightHalfPlane_iff.mp hz)
    have hq_ball : q ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hq_norm
    have hqm : q ^ m = Complex.exp (z * (Real.log lam : ℂ)) := by
      have hlog_eq : (Real.log lam : ℂ) = (m : ℂ) * ((-(2 * Real.pi / P') : ℝ) : ℂ) := by
        rw [← hκm_eq, Real.log_pow, Real.log_exp]; push_cast; ring
      dsimp [q]; rw [← Complex.exp_nat_mul, hlog_eq]; congr 1; push_cast; ring
    have hexp_zq : Complex.exp (Complex.log q) =
        Complex.exp (-(((2 * Real.pi / P' : ℝ) : ℂ)) * z) := by
      rw [Complex.exp_log hq_ne]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_zq
    have hzq_eq : zq q = z + ((-k : ℤ) : ℂ) * ((P' : ℂ) * Complex.I) := by
      dsimp [zq]; rw [hk, mul_add, show αc * (-(((2 * Real.pi / P' : ℝ) : ℂ)) * z) = z by
        dsimp [αc]; push_cast; field_simp [hP'.ne', Real.two_pi_pos.ne'],
        show αc * ((k : ℂ) * (2 * Real.pi * Complex.I)) =
          ((-k : ℤ) : ℂ) * ((P' : ℂ) * Complex.I) by
            dsimp [αc]; push_cast; field_simp [Real.two_pi_pos.ne']]
    rw [hG_eq_hExt hq_ball hqm, hhExt_eq_h ⟨hq_ball, hq_ne⟩]
    dsimp [h]
    rw [hzq_eq, hg_per_int (-k) hz]
  have hG_real_pos : ∀ u ∈ Ioo (0 : ℝ) 1, (G (u : ℂ)).im = 0 := fun u hu ↦ by
    let x : ℝ := Real.log u / Real.log lam
    have hlog_neg : Real.log lam < 0 := Real.log_neg hlam_pos hlam_lt
    have hx_pos : 0 < x := div_pos_of_neg_of_neg (Real.log_neg hu.1 hu.2) hlog_neg
    have hx_rhp : (x : ℂ) ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff]; simpa using hx_pos
    have hexp_u : Complex.exp ((x : ℂ) * (Real.log lam : ℂ)) = (u : ℂ) := by
      have hxmul : x * Real.log lam = Real.log u := div_mul_cancel₀ _ hlog_neg.ne
      rw [← Complex.ofReal_mul, hxmul, ← Complex.ofReal_exp, Real.exp_log hu.1]
    rw [← hexp_u, hG_lift (x : ℂ) hx_rhp]
    exact hg_real x hx_pos
  have hG_real : ∀ u ∈ Ioo (-1 : ℝ) 1, (G (u : ℂ)).im = 0 :=
    real_im_zero_of_ball_conj hG_diff hG_real_pos
  have hG_deriv0 : deriv G 0 ≠ 0 := by
    have hcomp_an : AnalyticAt ℂ (fun u ↦ Dynamics.koenigsCoord f (w : ℂ) (G u)) 0 :=
      ((hK_diff.analyticOnNhd isOpen_ball) (G 0)
        (by rw [hG0]; exact mem_ball_self hrK)).comp
        ((hG_diff.analyticOnNhd isOpen_ball) 0 (mem_ball_self zero_lt_one))
    have hK0 : Dynamics.koenigsCoord f (w : ℂ) (G 0) = 0 := by
      rw [hG0, Dynamics.koenigsCoord_self (show IsFixedPt f (w : ℂ) from hfix)]
    have hK_conj :
        (fun u ↦ Dynamics.koenigsCoord f (w : ℂ) (G ((lam : ℂ) * u))) =ᶠ[𝓝 (0 : ℂ)]
          fun u ↦ (lam : ℂ) * Dynamics.koenigsCoord f (w : ℂ) (G u) := by
      have hG_ball_rK : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ ball (0 : ℂ) 1 ∧ G u ∈ ball (w : ℂ) rK := by
        have hcontG :=
          (hG_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
        change ball (0 : ℂ) 1 ∩ G ⁻¹' ball (w : ℂ) rK ∈ 𝓝 (0 : ℂ)
        exact Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
          (hcontG.tendsto (by rw [hG0]; exact ball_mem_nhds (w : ℂ) hrK))
      filter_upwards [hG_ball_rK] with u ⟨hu1, huK⟩
      rw [hG_conj u hu1, ← hlam_eq]
      simpa using hK_iter (G u) huK 1
    have hK_lin := Dynamics.eventuallyEq_deriv_mul_of_comp_mul_eventuallyEq hcomp_an hK0
      hnorm0 hnorm1.ne (by simpa [hlam_eq] using hK_conj)
    intro hd0
    have hd_comp : deriv (fun u ↦ Dynamics.koenigsCoord f (w : ℂ) (G u)) 0 = 0 := by
      have hK_at : HasDerivAt (Dynamics.koenigsCoord f (w : ℂ))
          (deriv (Dynamics.koenigsCoord f (w : ℂ)) (w : ℂ)) (w : ℂ) :=
        (hK_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hrK))).hasDerivAt
      have hG_at : HasDerivAt G (deriv G 0) 0 :=
        (hG_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      have hcomp : HasDerivAt (Dynamics.koenigsCoord f (w : ℂ) ∘ G)
          (deriv (Dynamics.koenigsCoord f (w : ℂ)) (w : ℂ) * deriv G 0) 0 :=
        hK_at.comp_of_eq (0 : ℂ) hG_at hG0.symm
      have hc := hcomp.deriv
      dsimp [Function.comp_def] at hc
      rw [hc, hd0, mul_zero]
    rw [hd_comp] at hK_lin
    have hK_zero : ∀ᶠ u in 𝓝 (0 : ℂ), Dynamics.koenigsCoord f (w : ℂ) (G u) = 0 := by
      filter_upwards [hK_lin] with u hu; simpa using hu
    have hG_const : ∀ᶠ u in 𝓝 (0 : ℂ), G u = (w : ℂ) := by
      have hcontG :=
        (hG_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
      filter_upwards [hK_zero,
        hcontG.tendsto (by rw [hG0]; exact Θ.open_source.mem_nhds hw_src)] with u hu0 huΘ
      exact Θ.injOn huΘ hw_src (by
        simpa [hΘ_coe, Dynamics.koenigsCoord_self (show IsFixedPt f (w : ℂ) from hfix)]
          using hu0)
    obtain ⟨ε, hε, hballε⟩ := Metric.mem_nhds_iff.mp hG_const
    have hG_univ : ∀ u ∈ ball (0 : ℂ) 1, G u = (w : ℂ) :=
      (hG_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const (convex_ball (0 : ℂ) 1).isPreconnected
        (mem_ball_self zero_lt_one) (eventually_of_mem (ball_mem_nhds 0 hε) hballε)
    rcases hg_nonconst with ⟨x₁, hx₁, x₂, hx₂, hne⟩
    have hm1 : Complex.exp ((x₁ : ℂ) * (Real.log lam : ℂ)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff, Complex.re_ofReal_mul,
        Complex.ofReal_re]
      exact mul_neg_of_pos_of_neg hx₁ (Real.log_neg hlam_pos hlam_lt)
    have hm2 : Complex.exp ((x₂ : ℂ) * (Real.log lam : ℂ)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff, Complex.re_ofReal_mul,
        Complex.ofReal_re]
      exact mul_neg_of_pos_of_neg hx₂ (Real.log_neg hlam_pos hlam_lt)
    have hg1 := (hG_lift (x₁ : ℂ) (by rw [mem_rightHalfPlane_iff]; simpa using hx₁)).symm.trans
      (hG_univ _ hm1)
    have hg2 := (hG_lift (x₂ : ℂ) (by rw [mem_rightHalfPlane_iff]; simpa using hx₂)).symm.trans
      (hG_univ _ hm2)
    exact hne (hg1.trans hg2.symm)
  exact ⟨G, hG_diff, hG_maps, hG0, hG_conj, hG_lift, hG_real, hG_deriv0⟩

/-! ### 3. Global Koenigs coordinate extension and concavity inheritance -/

/-- Whenever `f^[N] ξ` lands in an open disc `ball w rK` on which `Dynamics.koenigsApprox f w`
converges to `koenigsCoord f w` and `deriv f w ≠ 0`, the full Koenigs approximants at `ξ`
converge to `koenigsCoord f w ξ` and satisfy
`koenigsCoord f w (f^[N] ξ) = (deriv f w) ^ N * koenigsCoord f w ξ`. -/
theorem tendsto_koenigsApprox_of_iterate_mem_ball {f : ℂ → ℂ} {w ξ : ℂ}
    (h0 : 0 < ‖deriv f w‖) {rK : ℝ} (hconv : TendstoUniformlyOn (Dynamics.koenigsApprox f w)
      (Dynamics.koenigsCoord f w) atTop (ball w rK))
    {N : ℕ} (hN : f^[N] ξ ∈ ball w rK) :
    Tendsto (fun k : ℕ ↦ Dynamics.koenigsApprox f w k ξ) atTop
        (𝓝 (Dynamics.koenigsCoord f w ξ)) ∧
      Dynamics.koenigsCoord f w (f^[N] ξ) = (deriv f w) ^ N * Dynamics.koenigsCoord f w ξ := by
  have hne : deriv f w ≠ 0 := norm_pos_iff.mp h0
  have hlim_sub : Tendsto (fun n : ℕ ↦ Dynamics.koenigsApprox f w n (f^[N] ξ)) atTop
      (𝓝 (Dynamics.koenigsCoord f w (f^[N] ξ))) := hconv.tendsto_at hN
  have hscaled : Tendsto (fun n : ℕ ↦ Dynamics.koenigsApprox f w (n + N) ξ) atTop
      (𝓝 ((deriv f w)⁻¹ ^ N * Dynamics.koenigsCoord f w (f^[N] ξ))) := by
    have heq : (fun n : ℕ ↦ Dynamics.koenigsApprox f w (n + N) ξ) =
        fun n : ℕ ↦ (deriv f w)⁻¹ ^ N * Dynamics.koenigsApprox f w n (f^[N] ξ) := by
      ext n
      rw [Dynamics.koenigsApprox_iterate_apply hne n N ξ, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hne, one_pow, one_mul]
    rw [heq]; exact hlim_sub.const_mul _
  have htend : Tendsto (fun k : ℕ ↦ Dynamics.koenigsApprox f w k ξ) atTop
      (𝓝 ((deriv f w)⁻¹ ^ N * Dynamics.koenigsCoord f w (f^[N] ξ))) :=
    (tendsto_add_atTop_iff_nat N).mp hscaled
  have hcoord : Dynamics.koenigsCoord f w ξ =
      (deriv f w)⁻¹ ^ N * Dynamics.koenigsCoord f w (f^[N] ξ) :=
    Dynamics.koenigsCoord_eq_of_tendsto htend
  refine ⟨hcoord.symm ▸ htend, ?_⟩
  rw [hcoord, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, one_mul]

/-- If `G : ball 0 1 → ℂ` is holomorphic, satisfies `G 0 = w`, and conjugates `u ↦ λ * u` to `f`
where `f` is analytic at `w` with `f w = w` and multiplier `λ ∈ (0, 1)`, then
`koenigsCoord f w (G u) = deriv G 0 * u` globally on `ball 0 1`. -/
theorem koenigsCoord_comp_disk_lift_eq {f G : ℂ → ℂ} {w : ℝ}
    (hf : AnalyticAt ℂ f (w : ℂ)) (hfix : f (w : ℂ) = (w : ℂ))
    (hlam_pos : 0 < (deriv f (w : ℂ)).re) (hlam_lt : (deriv f (w : ℂ)).re < 1)
    (hlam_im : (deriv f (w : ℂ)).im = 0)
    (hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1)) (hG0 : G 0 = (w : ℂ))
    (hG_conj : ∀ u ∈ ball (0 : ℂ) 1, G (((deriv f (w : ℂ)).re : ℂ) * u) = f (G u)) :
    ∀ u ∈ ball (0 : ℂ) 1,
      Dynamics.koenigsCoord f (w : ℂ) (G u) = deriv G 0 * u := by
  let lam : ℝ := (deriv f (w : ℂ)).re
  have hlam_eq : deriv f (w : ℂ) = (lam : ℂ) := Complex.ext rfl hlam_im
  have hnorm0 : 0 < ‖deriv f (w : ℂ)‖ := by
    rw [hlam_eq, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]; exact hlam_pos
  have hnorm1 : ‖deriv f (w : ℂ)‖ < 1 := by
    rw [hlam_eq, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]; exact hlam_lt
  obtain ⟨rK, hrK, _, _, hconv, hK_diff, _, hK_iter⟩ :=
    Dynamics.exists_koenigs_attracting_ball hf hfix hnorm0 hnorm1
  have hcontG :=
    (hG_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      (hcontG.tendsto (by rw [hG0]; exact ball_mem_nhds (w : ℂ) hrK)))
  have hcomp_an : AnalyticAt ℂ (fun u ↦ Dynamics.koenigsCoord f (w : ℂ) (G u)) 0 :=
    ((hK_diff.analyticOnNhd isOpen_ball) (G 0)
      (by rw [hG0]; exact mem_ball_self hrK)).comp
      ((hG_diff.analyticOnNhd isOpen_ball) 0 (mem_ball_self zero_lt_one))
  have hK0 : Dynamics.koenigsCoord f (w : ℂ) (G 0) = 0 := by
    rw [hG0, Dynamics.koenigsCoord_self (show IsFixedPt f (w : ℂ) from hfix)]
  have hK_conj : (fun u ↦ Dynamics.koenigsCoord f (w : ℂ) (G ((lam : ℂ) * u))) =ᶠ[𝓝 (0 : ℂ)]
      fun u ↦ (lam : ℂ) * Dynamics.koenigsCoord f (w : ℂ) (G u) := by
    filter_upwards [ball_mem_nhds 0 hδ_pos] with u hu
    have hu_pre : G u ∈ ball (w : ℂ) rK := by simpa using (hδ_sub hu).2
    rw [hG_conj u (hδ_sub hu).1, ← hlam_eq]
    simpa using hK_iter (G u) hu_pre 1
  have hK_lin := Dynamics.eventuallyEq_deriv_mul_of_comp_mul_eventuallyEq hcomp_an hK0
    hnorm0 hnorm1.ne (by simpa [hlam_eq] using hK_conj)
  have hd_comp : deriv (fun u ↦ Dynamics.koenigsCoord f (w : ℂ) (G u)) 0 = deriv G 0 := by
    have hK_at : HasDerivAt (Dynamics.koenigsCoord f (w : ℂ))
        (deriv (Dynamics.koenigsCoord f (w : ℂ)) (w : ℂ)) (w : ℂ) :=
      (hK_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hrK))).hasDerivAt
    have hG_at : HasDerivAt G (deriv G 0) 0 :=
      (hG_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hK1 : deriv (Dynamics.koenigsCoord f (w : ℂ)) (w : ℂ) = 1 :=
      Dynamics.deriv_koenigsCoord_self hf hfix hnorm0 hnorm1
    have hcomp : HasDerivAt (Dynamics.koenigsCoord f (w : ℂ) ∘ G)
        (deriv (Dynamics.koenigsCoord f (w : ℂ)) (w : ℂ) * deriv G 0) 0 :=
      hK_at.comp_of_eq (0 : ℂ) hG_at hG0.symm
    have hc := hcomp.deriv
    dsimp [Function.comp_def] at hc
    rw [hc, hK1, one_mul]
  rw [hd_comp] at hK_lin
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hK_lin (ball_mem_nhds 0 hδ_pos))
  intro u hu
  have hlam_pow_tend : Tendsto (fun k : ℕ ↦ ‖(lam : ℂ) ^ k * u‖) atTop (𝓝 0) := by
    have hp : Tendsto (fun k : ℕ ↦ lam ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt
    have heq : (fun k : ℕ ↦ ‖(lam : ℂ) ^ k * u‖) = fun k : ℕ ↦ lam ^ k * ‖u‖ := by
      ext k; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    rw [heq]; simpa using hp.mul_const ‖u‖
  obtain ⟨N, hN⟩ := (hlam_pow_tend.eventually (gt_mem_nhds hδ₁_pos)).exists
  have hN_ball : (lam : ℂ) ^ N * u ∈ ball (0 : ℂ) δ₁ := by
    rw [mem_ball_zero_iff]; exact hN
  have hiter_G : ∀ k : ℕ, (lam : ℂ) ^ k * u ∈ ball (0 : ℂ) 1 ∧
      f^[k] (G u) = G ((lam : ℂ) ^ k * u) := fun k ↦ by
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      have hk1 : (lam : ℂ) ^ (k + 1) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hlam_pos.le]
        have hlt1 : lam ^ (k + 1) ≤ 1 := pow_le_one₀ hlam_pos.le hlam_lt.le
        exact (mul_le_of_le_one_left (norm_nonneg u) hlt1).trans_lt (mem_ball_zero_iff.mp hu)
      refine ⟨hk1, ?_⟩
      rw [iterate_succ_apply', ih.2, pow_succ', mul_assoc, hG_conj _ ih.1]
  have hfN_mem : f^[N] (G u) ∈ ball (w : ℂ) rK := by
    rw [(hiter_G N).2]
    simpa using (hδ_sub (hδ₁_sub hN_ball).2).2
  have hstep := (tendsto_koenigsApprox_of_iterate_mem_ball hnorm0 hconv hfN_mem).2
  have hlin_N : Dynamics.koenigsCoord f (w : ℂ) (G ((lam : ℂ) ^ N * u)) =
      deriv G 0 * ((lam : ℂ) ^ N * u) := (hδ₁_sub hN_ball).1
  rw [(hiter_G N).2, hlin_N, hlam_eq] at hstep
  have hlamN_ne : (lam : ℂ) ^ N ≠ 0 := pow_ne_zero N (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
  exact mul_left_cancel₀ hlamN_ne (by linear_combination -hstep)

/-- Extension of `ConcaveOn` across a pointwise limit on an interval: if `f` is holomorphic and
real-concave on `(0, ∞)` with positive real derivative on `(0, ∞)` and fixed point `w`, and
`f^[k] x → w` on `[a, b] ⊆ (0, ∞)`, then `x ↦ (Dynamics.koenigsCoord f (w : ℂ) (x : ℂ)).re` is
concave on `[a, b]` and analytic at every point of `[a, b]`. -/
theorem concaveOn_koenigsCoord_real_Icc {f : ℂ → ℂ} {w a b : ℝ}
    (hf_diff : DifferentiableOn ℂ f rightHalfPlane)
    (hf_maps : MapsTo f rightHalfPlane rightHalfPlane)
    (hf_real : ∀ x : ℝ, 0 < x → (f (x : ℂ)).im = 0)
    (hf_pos : ∀ x : ℝ, 0 < x → 0 < (f (x : ℂ)).re)
    (hf_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv (fun t : ℝ ↦ (f (t : ℂ)).re) x)
    (hf_deriv2_neg : ∀ x : ℝ, 0 < x →
      deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ (f (u : ℂ)).re) t) x ≤ 0)
    (hfix : f (w : ℂ) = (w : ℂ)) (hw_pos : 0 < w)
    (hlam_pos : 0 < (deriv f (w : ℂ)).re) (hlam_lt : (deriv f (w : ℂ)).re < 1)
    (hlam_im : (deriv f (w : ℂ)).im = 0)
    (ha_pos : 0 < a)
    (htend : ∀ x ∈ Icc a b, Tendsto (fun k : ℕ ↦ f^[k] (x : ℂ)) atTop (𝓝 (w : ℂ))) :
    ConcaveOn ℝ (Icc a b) (fun x : ℝ ↦ (Dynamics.koenigsCoord f (w : ℂ) (x : ℂ)).re) ∧
      ∀ x ∈ Icc a b, AnalyticAt ℂ (Dynamics.koenigsCoord f (w : ℂ)) (x : ℂ) := by
  let lam : ℝ := (deriv f (w : ℂ)).re
  have hlam_eq : deriv f (w : ℂ) = (lam : ℂ) := Complex.ext rfl hlam_im
  have hnorm0 : 0 < ‖deriv f (w : ℂ)‖ := by
    rw [hlam_eq, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]; exact hlam_pos
  have hnorm1 : ‖deriv f (w : ℂ)‖ < 1 := by
    rw [hlam_eq, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]; exact hlam_lt
  have hf_an_w : AnalyticAt ℂ f (w : ℂ) :=
    (hf_diff.analyticOnNhd isOpen_rightHalfPlane) (w : ℂ)
      (by rw [mem_rightHalfPlane_iff]; simpa using hw_pos)
  obtain ⟨rK, hrK, _, _, hconv, hK_diff, _, _⟩ :=
    Dynamics.exists_koenigs_attracting_ball hf_an_w hfix hnorm0 hnorm1
  let fr : ℝ → ℝ := fun x ↦ (f (x : ℂ)).re
  have hfr_ofReal : ∀ {x : ℝ}, 0 < x → f (x : ℂ) = (fr x : ℂ) := fun {x} hx ↦
    Complex.ext rfl (hf_real x hx)
  have hfr_iter : ∀ (k : ℕ) {x : ℝ}, 0 < x → 0 < fr^[k] x ∧ f^[k] (x : ℂ) = (fr^[k] x : ℂ) := by
    intro k
    induction k with
    | zero => intro x hx; simp [hx]
    | succ k ih =>
      intro x hx
      obtain ⟨hk_pos, hk_eq⟩ := ih hx
      refine ⟨?_, ?_⟩
      · rw [iterate_succ_apply']; exact hf_pos _ hk_pos
      · rw [iterate_succ_apply', iterate_succ_apply', hk_eq, hfr_ofReal hk_pos]
  have hfr_c2 : DifferentiableOn ℝ fr (Ioi 0) ∧ DifferentiableOn ℝ (deriv fr) (Ioi 0) := by
    have hev_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt fr (deriv f (x : ℂ)).re x := fun x hx ↦
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        ((hf_diff.differentiableAt (isOpen_rightHalfPlane.mem_nhds
          (by rw [mem_rightHalfPlane_iff]; simpa using (hx : 0 < x)))).hasDerivAt.comp_ofReal)
    refine ⟨fun x hx ↦ (hev_deriv x hx).differentiableAt.differentiableWithinAt, fun x hx ↦ ?_⟩
    have hev_d : deriv fr =ᶠ[𝓝 x] fun t : ℝ ↦ (deriv f (t : ℂ)).re := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact (hev_deriv t ht).deriv
    have hdiff2 : HasDerivAt (fun t : ℝ ↦ (deriv f (t : ℂ)).re)
        (deriv (fun z ↦ deriv f z) (x : ℂ)).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        (((hf_diff.analyticOnNhd isOpen_rightHalfPlane).deriv (x : ℂ)
          (by rw [mem_rightHalfPlane_iff]
              simpa using (hx : 0 < x))).differentiableAt.hasDerivAt.comp_ofReal)
    exact (hdiff2.congr_of_eventuallyEq hev_d).differentiableAt.differentiableWithinAt
  have hiter_c2 : ∀ k : ℕ,
      (∀ x ∈ Ioi (0 : ℝ), 0 ≤ deriv (fr^[k]) x) ∧
      DifferentiableOn ℝ (fr^[k]) (Ioi 0) ∧
      DifferentiableOn ℝ (deriv (fr^[k])) (Ioi 0) ∧
      (∀ x ∈ Ioi (0 : ℝ), deriv^[2] (fr^[k]) x ≤ 0) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨fun x _ ↦ by simp, differentiableOn_id, ?_, fun x _ ↦ by simp⟩
      simp [differentiableOn_const]
    | succ k ih =>
      rcases ih with ⟨ih_pos, ih_d1, ih_d2, ih_neg⟩
      have hcomp_eq : fr^[k + 1] = fun x ↦ fr (fr^[k] x) := by ext x; rw [iterate_succ_apply']
      have hderiv_comp : ∀ x ∈ Ioi (0 : ℝ),
          HasDerivAt (fr^[k + 1]) (deriv fr (fr^[k] x) * deriv (fr^[k]) x) x := fun x hx ↦ by
        rw [hcomp_eq]
        have hk_pos : fr^[k] x ∈ Ioi (0 : ℝ) := (hfr_iter k hx).1
        exact (hfr_c2.1.differentiableAt (isOpen_Ioi.mem_nhds hk_pos)).hasDerivAt.comp x
          (ih_d1.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
      refine ⟨fun x hx ↦ ?_,
        fun x hx ↦ (hderiv_comp x hx).differentiableAt.differentiableWithinAt,
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [(hderiv_comp x hx).deriv]
        exact mul_nonneg (hf_deriv_pos _ (hfr_iter k hx).1).le (ih_pos x hx)
      · have hev : deriv (fr^[k + 1]) =ᶠ[𝓝 x]
            fun t ↦ deriv fr (fr^[k] t) * deriv (fr^[k]) t := by
          filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
          exact (hderiv_comp t ht).deriv
        have hdf_at : DifferentiableAt ℝ (fun t ↦ deriv fr (fr^[k] t)) x :=
          (hfr_c2.2.differentiableAt (isOpen_Ioi.mem_nhds (hfr_iter k hx).1)).comp x
            (ih_d1.differentiableAt (isOpen_Ioi.mem_nhds hx))
        exact ((hdf_at.mul
          (ih_d2.differentiableAt (isOpen_Ioi.mem_nhds hx))).congr_of_eventuallyEq
          hev).differentiableWithinAt
      · have hev : deriv (fr^[k + 1]) =ᶠ[𝓝 x]
            fun t ↦ deriv fr (fr^[k] t) * deriv (fr^[k]) t := by
          filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
          exact (hderiv_comp t ht).deriv
        have hk_pos : fr^[k] x ∈ Ioi (0 : ℝ) := (hfr_iter k hx).1
        have h1 : HasDerivAt (fun t ↦ deriv fr (fr^[k] t))
            (deriv (deriv fr) (fr^[k] x) * deriv (fr^[k]) x) x :=
          (hfr_c2.2.differentiableAt (isOpen_Ioi.mem_nhds hk_pos)).hasDerivAt.comp x
            (ih_d1.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
        have h2 : HasDerivAt (deriv (fr^[k])) (deriv^[2] (fr^[k]) x) x :=
          (ih_d2.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
        have hprod := (h1.mul h2).congr_of_eventuallyEq hev
        change deriv (deriv (fr^[k + 1])) x ≤ 0
        rw [hprod.deriv]
        have hd2_le : deriv (deriv fr) (fr^[k] x) ≤ 0 := hf_deriv2_neg _ hk_pos
        have hdf_pos : 0 ≤ deriv fr (fr^[k] x) := (hf_deriv_pos _ hk_pos).le
        have hdk_nn : 0 ≤ deriv (fr^[k]) x := ih_pos x hx
        have hd2k_le : deriv^[2] (fr^[k]) x ≤ 0 := ih_neg x hx
        nlinarith [sq_nonneg (deriv (fr^[k]) x)]
  have hgk_concave : ∀ k : ℕ, ConcaveOn ℝ (Ioi 0)
      (fun x : ℝ ↦ (Dynamics.koenigsApprox f (w : ℂ) k (x : ℂ)).re) := fun k ↦ by
    let gk : ℝ → ℝ := fun x ↦ lam⁻¹ ^ k * (fr^[k] x - w)
    have hgk_eq :
        Set.EqOn (fun x : ℝ ↦ (Dynamics.koenigsApprox f (w : ℂ) k (x : ℂ)).re) gk (Ioi 0) :=
      fun x hx ↦ by
        dsimp only
        rw [Dynamics.koenigsApprox_def, hlam_eq, (hfr_iter k hx).2]
        have hpow : (lam : ℂ)⁻¹ ^ k * ((fr^[k] x : ℂ) - (w : ℂ)) =
            ((lam⁻¹ ^ k * (fr^[k] x - w) : ℝ) : ℂ) := by push_cast; ring
        rw [hpow, Complex.ofReal_re]
    have hgk_c : ConcaveOn ℝ (Ioi 0) gk := by
      rcases hiter_c2 k with ⟨_, hd1, hd2, hd2_neg⟩
      have hlamk_nn : 0 ≤ lam⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr hlam_pos.le) k
      refine concaveOn_of_deriv2_nonpos (convex_Ioi 0) ?_ ?_ ?_ fun x hx ↦ ?_
      · exact continuousOn_const.mul (hd1.continuousOn.sub continuousOn_const)
      · rw [interior_Ioi]; exact (hd1.sub_const w).const_mul (lam⁻¹ ^ k)
      · rw [interior_Ioi]
        have hev : ∀ y ∈ Ioi (0 : ℝ), deriv gk y = lam⁻¹ ^ k * deriv (fr^[k]) y := fun y hy ↦
          ((hd1.differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt.sub_const w).const_mul
            (lam⁻¹ ^ k) |>.deriv
        exact (hd2.const_mul (lam⁻¹ ^ k)).congr fun y hy ↦ hev y hy
      · rw [interior_Ioi] at hx
        have hev_d : deriv gk =ᶠ[𝓝 x] fun y ↦ lam⁻¹ ^ k * deriv (fr^[k]) y := by
          filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
          exact ((hd1.differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt.sub_const
            w).const_mul (lam⁻¹ ^ k) |>.deriv
        have hd_mul : HasDerivAt (fun y ↦ lam⁻¹ ^ k * deriv (fr^[k]) y)
            (lam⁻¹ ^ k * deriv^[2] (fr^[k]) x) x :=
          (hd2.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt.const_mul _
        change deriv (deriv gk) x ≤ 0
        rw [hev_d.deriv_eq, hd_mul.deriv]
        exact mul_nonpos_of_nonneg_of_nonpos hlamk_nn (hd2_neg x hx)
    refine ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst ↦ ?_⟩
    have hsx_mem : s • x + t • y ∈ Ioi (0 : ℝ) := (convex_Ioi 0) hx hy hs ht hst
    rw [hgk_eq hx, hgk_eq hy, hgk_eq hsx_mem]
    exact hgk_c.2 hx hy hs ht hst
  have hPsi_conv : ConcaveOn ℝ (Icc a b)
      (fun x : ℝ ↦ (Dynamics.koenigsCoord f (w : ℂ) (x : ℂ)).re) := by
    refine ⟨convex_Icc a b, fun x hx y hy s t hs ht hst ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hy_pos : 0 < y := lt_of_lt_of_le ha_pos hy.1
    have hxy_mem : s • x + t • y ∈ Icc a b := convex_Icc a b hx hy hs ht hst
    have hlim_of : ∀ {u : ℝ}, u ∈ Icc a b →
        Tendsto (fun k : ℕ ↦ (Dynamics.koenigsApprox f (w : ℂ) k (u : ℂ)).re) atTop
          (𝓝 (Dynamics.koenigsCoord f (w : ℂ) (u : ℂ)).re) := fun {u} hu ↦ by
      obtain ⟨N, hN⟩ := ((htend u hu).eventually (ball_mem_nhds (w : ℂ) hrK)).exists
      exact Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_koenigsApprox_of_iterate_mem_ball hnorm0 hconv hN).1
    have hL := ((hlim_of hx).const_smul s).add ((hlim_of hy).const_smul t)
    have hR := hlim_of hxy_mem
    refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k ↦ ?_)
    exact (hgk_concave k).2 (hx_pos : x ∈ Ioi 0) (hy_pos : y ∈ Ioi 0) hs ht hst
  refine ⟨hPsi_conv, fun x hx ↦ ?_⟩
  obtain ⟨N, hN⟩ := ((htend x hx).eventually (ball_mem_nhds (w : ℂ) hrK)).exists
  have hx_rhp : (x : ℂ) ∈ rightHalfPlane := by
    rw [mem_rightHalfPlane_iff, Complex.ofReal_re]; exact lt_of_lt_of_le ha_pos hx.1
  have hfN_diff : DifferentiableOn ℂ (f^[N]) rightHalfPlane := hf_diff.iterate hf_maps N
  have hfN_an : AnalyticAt ℂ (f^[N]) (x : ℂ) :=
    (hfN_diff.analyticOnNhd isOpen_rightHalfPlane) (x : ℂ) hx_rhp
  have hK_an : AnalyticAt ℂ (Dynamics.koenigsCoord f (w : ℂ)) (f^[N] (x : ℂ)) :=
    (hK_diff.analyticOnNhd isOpen_ball) (f^[N] (x : ℂ)) hN
  have hK_eq : Dynamics.koenigsCoord f (w : ℂ) =ᶠ[𝓝 (x : ℂ)]
      fun ξ ↦ ((lam : ℂ)⁻¹) ^ N * Dynamics.koenigsCoord f (w : ℂ) (f^[N] ξ) := by
    have hcont : ContinuousAt (f^[N]) (x : ℂ) := hfN_an.continuousAt
    filter_upwards [hcont.tendsto (isOpen_ball.mem_nhds hN)] with ξ hξ
    have hs := (tendsto_koenigsApprox_of_iterate_mem_ball hnorm0 hconv hξ).2
    rw [hlam_eq] at hs
    have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    calc Dynamics.koenigsCoord f (w : ℂ) ξ
        = (lam : ℂ)⁻¹ ^ N * ((lam : ℂ) ^ N * Dynamics.koenigsCoord f (w : ℂ) ξ) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam_ne, one_pow, one_mul]
      _ = (lam : ℂ)⁻¹ ^ N * Dynamics.koenigsCoord f (w : ℂ) (f^[N] ξ) := by rw [← hs]
  exact ((analyticAt_const.mul (hK_an.comp hfN_an)).congr hK_eq.symm)

/-! ### 4. Schwarz-lemma even-part and Cayley bounds -/

/-- For any holomorphic self-map `h : ball 0 1 → closedBall 0 1` with `h 0 = 0`, the even
combination `h u + h (-u)` satisfies `‖h u + h (-u)‖ ≤ 2 * ‖u‖ ^ 2` for all `u ∈ ball 0 1`. -/
theorem norm_add_neg_le_two_mul_sq_of_mapsTo_ball {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_maps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hh0 : h 0 = 0) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    ‖h u + h (-u)‖ ≤ 2 * ‖u‖ ^ 2 := by
  let E : ℂ → ℂ := fun z ↦ (h z + h (-z)) / 2
  have hE_diff : DifferentiableOn ℂ E (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hnz : -z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    have h1 := (hh_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 := (hh_diff.differentiableAt (isOpen_ball.mem_nhds hnz)).hasDerivAt.comp z
      (hasDerivAt_id z).neg
    exact ((h1.add h2).div_const 2).differentiableAt.differentiableWithinAt
  have hE_maps : MapsTo E (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := fun z hz ↦ by
    have hnz : -z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    have h1 : ‖h z‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hh_maps hz
    have h2 : ‖h (-z)‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hh_maps hnz
    rw [mem_closedBall_zero_iff]
    dsimp [E]; rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc ‖h z + h (-z)‖ / 2 ≤ (‖h z‖ + ‖h (-z)‖) / 2 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ ≤ (1 + 1) / 2 := by linarith
      _ = 1 := by norm_num
  have hE0 : E 0 = 0 := by simp [E, hh0]
  have hE_deriv0 : deriv E 0 = 0 := by
    have hE_at :=
      (hE_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    let neg : ℂ → ℂ := fun z ↦ -z
    have hneg_id : HasDerivAt neg (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
    have hcomp : HasDerivAt (fun z : ℂ ↦ E (-z)) (-deriv E 0) 0 := by
      have h0 : HasDerivAt (E ∘ neg) (deriv E 0 * (-1)) 0 :=
        hE_at.comp_of_eq (0 : ℂ) hneg_id neg_zero.symm
      simpa [Function.comp_def, neg, mul_neg_one] using h0
    have heven : (fun z : ℂ ↦ E (-z)) = E := by ext z; dsimp [E]; ring_nf
    rw [heven] at hcomp
    have hneg : deriv E 0 = -deriv E 0 := hE_at.unique hcomp
    linear_combination hneg / 2
  let E₁ : ℂ → ℂ := dslope E 0
  have hE₁_diff : DifferentiableOn ℂ E₁ (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hE_diff
  have hE₁_maps : MapsTo E₁ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    have hE_maps' : MapsTo E (ball (0 : ℂ) 1) (closedBall (E 0) 1) := by simpa [hE0] using hE_maps
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hE_diff hE_maps' hz
  have hE₁0 : E₁ 0 = 0 := by dsimp [E₁]; rw [dslope_same, hE_deriv0]
  have hnorm_E₁ : ‖E₁ u‖ ≤ ‖u‖ :=
    Complex.norm_le_norm_of_mapsTo_ball hE₁_diff hE₁_maps hE₁0 (mem_ball_zero_iff.mp hu)
  have hmul : u * E₁ u = E u := by simpa [E₁, hE0] using sub_smul_dslope E 0 u
  have hnorm_E : ‖E u‖ ≤ ‖u‖ ^ 2 := by
    rw [← hmul, norm_mul, sq]
    exact mul_le_mul_of_nonneg_left hnorm_E₁ (norm_nonneg u)
  dsimp [E] at hnorm_E
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num)] at hnorm_E
  linarith

/-- Centered Cayley map `ζ ↦ (ζ - w) / (ζ + w)` maps `rightHalfPlane` into `ball 0 1`
for `w > 0`. -/
theorem norm_centeredCayley_lt_one {w : ℝ} (hw : 0 < w) {ζ : ℂ} (hζ : ζ ∈ rightHalfPlane) :
    ‖(ζ - (w : ℂ)) / (ζ + (w : ℂ))‖ < 1 := by
  have hre : 0 < ζ.re := mem_rightHalfPlane_iff.mp hζ
  have hne : ζ + (w : ℂ) ≠ 0 := fun h ↦ by
    have h1 := congrArg Complex.re h; simp at h1; linarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
    Complex.add_re, Complex.add_im, add_zero]
  nlinarith

/-- Monotonicity of the real centered Cayley transform `x ↦ (x - w) / (x + w)` on `(0, ∞)`. -/
theorem strictMonoOn_centeredCayley_real {w : ℝ} (hw : 0 < w) :
    StrictMonoOn (fun x : ℝ ↦ (x - w) / (x + w)) (Ioi 0) := fun x hx y hy hxy ↦ by
  have hx0 : 0 < x + w := by linarith [show 0 < x from hx]
  have hy0 : 0 < y + w := by linarith [show 0 < y from hy]
  rw [div_lt_div_iff₀ hx0 hy0]
  nlinarith

end Papers.arxiv_2106_03935
