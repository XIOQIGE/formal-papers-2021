module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Zhao, "Cocompact imbedding theorem for
   functions of bounded variation into Lorentz spaces", arXiv:2112.02327,
   https://arxiv.org/abs/2112.02327. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02327.Counterexample
public import Papers.arxiv_2112_02327.Prelims

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples for Source-Statement Repairs (`arXiv:2112.02327v1`)

This module constructs concrete, compiling counterexamples on `EuclideanSpace ℝ (Fin N)` (`N ≥ 2`)
for three discrepancies in Lin Zhao, *Cocompact imbedding theorem for functions of bounded
variation into Lorentz spaces* (`arXiv:2112.02327v1`):

1. **`erratum_chain_rule_sup_norm_counterexample` (`BV.tex`, Section 1, eq. `(1.17)`)**:
   Eq. `(1.17)` writes $\|D\varphi(u)\| \le \|\varphi\|_{L^\infty} \|Du\|$ for
   $\varphi \in C^1(\mathbb{R})$ (missing the derivative factor $\|\varphi'\|_{L^\infty}$ and
   normalization $\varphi(0) = 0$). For $\varphi(t) = \sin(2t)$ and $u = \frac{\pi}{12}\theta$
   where $\theta$ is a smooth radial bump on $\mathbb{R}^N$, $\|\varphi\|_{L^\infty} = 1$ and
   $\varphi(0) = 0$, yet
   $|D(\varphi \circ u)|(\mathbb{R}^N) \ge \frac{3}{2}|Du|(\mathbb{R}^N) > |Du|(\mathbb{R}^N)$.
2. **`erratum_profile_unshifted_inverse_counterexample` (`BV.tex`, Section 2, Theorem 2.4)**:
   Theorem 2.4 writes the inverse scaling-translation action as $g[-j_k^{(n)}, -y_k^{(n)}]$
   instead of the true group inverse
   $g[j_k^{(n)}, y_k^{(n)}]^{-1} = g[-j_k^{(n)}, -2^{j_k^{(n)}} y_k^{(n)}]$ (and similarly states
   unrescaled parameter separation $|j_k^{(n)} - j_k^{(m)}| + |y_k^{(n)} - y_k^{(m)}| \to \infty$
   instead of $|j_k^{(n)} - j_k^{(m)}| + 2^{j_k^{(n)}} |y_k^{(n)} - y_k^{(m)}| \to \infty$).
   For $u_k = g[k, e_0] w_0$, the true inverse recovers the nonzero profile $w_0$, whereas the
   unshifted operator $g[-k, -e_0] u_k = g[0, (2^k - 1)e_0] w_0$ converges weakly to $0$.
3. **`erratum_counterexample_bv_norm_cancellation` (`BV.tex`, Section 3, eq. `(3.4)`)**:
   Eq. `(3.4)` writes $\|u_n\|_{\dot{BV}} = \frac{1}{n}\sum_{i=1}^n \|v_i\|_{\dot{BV}} =
   \|\phi\|_{\dot{BV}}$ for $u_n = \frac{1}{n}\sum_{i=1}^n v_i$, treating the triangle inequality
   as an equality. Because adjacent dyadic annuli $2^{-i} < \|x\| \le 2^{-(i-1)}$ share boundary
   spheres $\|x\| = 2^{-i}$ across which the jumps of $v_i$ and $v_{i+1}$ partially cancel,
   equality holds for `1` term (`n = 0` in 0-indexed `counterexampleSeq N n`), whereas for every
   `n ≥ 1` (`n + 1 ≥ 2` terms) we have strictly $\|u_n\|_{\dot{BV}} < \|\phi\|_{\dot{BV}}$ (the
   sequence remains bounded in $\dot{BV}(\mathbb{R}^N)$, so Section 3's cocompactness
   counterexample is unaffected).
-/

public section

namespace Papers.arxiv_2112_02327

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti BoundedVariation
open scoped ENNReal NNReal Topology

/-! ### Counterexample 1: Chain-Rule Constant in Eq. `(1.17)` -/

section ChainRuleErratum

/-- **Counterexample to `BV.tex` eq. `(1.17)`.** For every `N ≥ 2`, there exist a smooth
compactly supported function `u ∈ MemDotBV volume` with `0 < totalVariationOn volume ⊤ u` and
`φ : ℝ → ℝ` (`φ t = Real.sin (2 * t)`) satisfying `ContDiff ℝ ⊤ φ`, `φ 0 = 0`, and
`∀ t, |φ t| ≤ 1`, such that
`ENNReal.ofReal 1 * totalVariationOn volume ⊤ u < totalVariationOn volume ⊤ (φ ∘ u)`. -/
theorem erratum_chain_rule_sup_norm_counterexample {N : ℕ} (hN : 2 ≤ N) :
    ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ) (φ : ℝ → ℝ),
      MemDotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) u ∧
      0 < totalVariationOn (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ u ∧
      ContDiff ℝ ⊤ φ ∧
      φ 0 = 0 ∧
      (∀ t : ℝ, |φ t| ≤ 1) ∧
      ENNReal.ofReal 1 * totalVariationOn (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ u <
        totalVariationOn (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ (φ ∘ u) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let E := EuclideanSpace ℝ (Fin N)
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let u : E → ℝ := (Real.pi / 12) • (b : E → ℝ)
  let φ : ℝ → ℝ := fun t ↦ Real.sin (2 * t)
  have hu_diff : ContDiff ℝ 1 u := contDiff_const.smul (b.contDiff (n := 1))
  have hu_mem : MemDotBV (volume : Measure E) u :=
    hu_diff.memDotBV_of_hasCompactSupport b.hasCompactSupport.smul_left
  have hu_tv_pos : 0 < totalVariationOn (volume : Measure E) ⊤ u := by
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have hae : u =ᵐ[volume] 0 := hu_mem.ae_eq_zero_of_totalVariationOn_eq_zero h0
    have hfalse : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), False := by
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae] with x hx hx0
      have hb1 : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
      have hux : u x = Real.pi / 12 := by simp [u, hb1]
      have hpi : Real.pi / 12 ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
      exact hpi (hux.symm.trans hx0)
    have hzero : (volume : Measure E) (ball 0 1) = 0 := by simpa [ae_iff] using hfalse
    exact (measure_ball_pos volume (0 : E) one_pos).ne' hzero
  have hφ_diff : ContDiff ℝ ⊤ φ := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_bound : ∀ t : ℝ, |φ t| ≤ 1 := fun t ↦ Real.abs_sin_le_one (2 * t)
  have hu_bounds : ∀ x : E, 0 ≤ 2 * u x ∧ 2 * u x ≤ Real.pi / 6 := fun x ↦ by
    have h1 : 0 ≤ u x := mul_nonneg (by positivity) b.nonneg
    have h2 : u x ≤ Real.pi / 12 := mul_le_of_le_one_right (by positivity) b.le_one
    exact ⟨by linarith, by linarith⟩
  have hcos_ge : ∀ x : E, 3 / 2 ≤ 2 * Real.cos (2 * u x) := fun x ↦ by
    obtain ⟨h0, hpi6⟩ := hu_bounds x
    have hcos : Real.cos (Real.pi / 6) ≤ Real.cos (2 * u x) :=
      Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hpi6
    rw [Real.cos_pi_div_six] at hcos
    have hsqrt : (3 : ℝ) / 2 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hfderiv_bound : ∀ x : E,
      ENNReal.ofReal (3 / 2) * ‖fderiv ℝ u x‖ₑ ≤ ‖fderiv ℝ (φ ∘ u) x‖ₑ := fun x ↦ by
    have hd : HasDerivAt φ (2 * Real.cos (2 * u x)) (u x) :=
      ((Real.hasDerivAt_sin (2 * u x)).comp (u x)
        ((hasDerivAt_id (u x)).const_mul 2)).congr_deriv (by ring)
    have hu_at : HasFDerivAt u (fderiv ℝ u x) x :=
      (hu_diff.differentiable one_ne_zero x).hasFDerivAt
    have hcomp : fderiv ℝ (φ ∘ u) x = (2 * Real.cos (2 * u x)) • fderiv ℝ u x := by
      rw [(hd.hasFDerivAt.comp x hu_at).fderiv]
      ext v
      simp [mul_comm]
    have hpos : 0 ≤ 2 * Real.cos (2 * u x) := by linarith [hcos_ge x]
    rw [hcomp, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hpos]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hcos_ge x)) _
  have htv_u : totalVariationOn (volume : Measure E) ⊤ u =
      ∫⁻ x : E, ‖fderiv ℝ u x‖ₑ ∂volume := by
    have h := (hu_diff.locallyLipschitz.locallyLipschitzOn (s := ((⊤ : Opens E) : Set E)))
      |>.totalVariationOn_eq_setLIntegral_enorm_fderiv (μ := volume)
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  have htv_comp : totalVariationOn (volume : Measure E) ⊤ (φ ∘ u) =
      ∫⁻ x : E, ‖fderiv ℝ (φ ∘ u) x‖ₑ ∂volume := by
    have h := (((hφ_diff.of_le le_top).comp hu_diff).locallyLipschitz.locallyLipschitzOn
      (s := ((⊤ : Opens E) : Set E))).totalVariationOn_eq_setLIntegral_enorm_fderiv (μ := volume)
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  have htv_ge : ENNReal.ofReal (3 / 2) * totalVariationOn (volume : Measure E) ⊤ u ≤
      totalVariationOn (volume : Measure E) ⊤ (φ ∘ u) := by
    rw [htv_u, htv_comp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hfderiv_bound
  refine ⟨u, φ, hu_mem, hu_tv_pos, hφ_diff, hφ_zero, hφ_bound, ?_⟩
  refine lt_of_lt_of_le ?_ htv_ge
  exact ENNReal.mul_lt_mul_left hu_tv_pos.ne' hu_mem.totalVariationOn_lt_top.ne
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))

end ChainRuleErratum

/-! ### Counterexample 2: Unshifted Inverse and Unrescaled Separation in Theorem 2.4 -/

section ProfileInverseErratum

private lemma tendstoWeak_scaleShift_zero_of_hasCompactSupport_of_tendsto_norm
    {N : ℕ} [NeZero N] {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : MemDotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) w)
    (hc : HasCompactSupport w) {z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hz : Tendsto (fun k ↦ ‖z k‖) atTop atTop) :
    DotBV.TendstoWeak atTop (fun k : ℕ ↦ DotBV.scaleShift 0 (z k) (DotBV.ofFunction w hw)) 0 := by
  let E := EuclideanSpace ℝ (Fin N)
  refine DotBV.tendstoWeak_of_tendsto_lintegral_of_bdd (fun K hK ↦ ?_)
    ⟨‖DotBV.ofFunction w hw‖,
      .of_forall fun k ↦ ((DotBV.scaleShift (μ := (volume : Measure E)) 0 (z k)).norm_map _).le⟩
  obtain ⟨R₁, hKR₁⟩ := hK.isBounded.subset_ball (0 : E)
  obtain ⟨R₂, hcR₂⟩ := hc.isCompact.isBounded.subset_ball (0 : E)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hz.eventually_gt_atTop (max R₁ 0 + max R₂ 0)] with k hk
  have hae : (fun x ↦ ‖(DotBV.scaleShift (μ := (volume : Measure E)) 0 (z k)
        (DotBV.ofFunction w hw) : E → ℝ) x -
      (0 : DotBV (volume : Measure E)) x‖ₑ) =ᵐ[volume.restrict K] 0 := by
    filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae (DotBV.scaleShift_apply_ae (μ := (volume : Measure E)) 0 (z k)
        (DotBV.ofFunction w hw)),
      ae_restrict_of_ae (dotBVScaleShiftFun_congr_ae (μ := (volume : Measure E)) 0 (z k)
        (DotBV.coeFn_ofFunction w hw)),
      ae_restrict_of_ae (DotBV.coeFn_zero (μ := (volume : Measure E)))] with x hxK h1 h2 h0
    rw [h1.trans h2, h0, Pi.zero_apply, sub_zero, dotBVScaleShiftFun_apply]
    have hx_norm : ‖x‖ < max R₁ 0 :=
      (by simpa [mem_ball_zero_iff] using hKR₁ hxK : ‖x‖ < R₁).trans_le (le_max_left R₁ 0)
    have hshift : max R₂ 0 ≤ ‖x - z k‖ := by
      have htri : ‖z k‖ ≤ ‖x‖ + ‖x - z k‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le x (x - z k)
      linarith
    have hnot : x - z k ∉ tsupport w := fun hmem ↦
      (not_lt_of_ge ((le_max_left R₂ 0).trans hshift))
        (by simpa [mem_ball_zero_iff] using hcR₂ hmem)
    rw [zpow_zero, one_smul, image_eq_zero_of_notMem_tsupport hnot, mul_zero, eNorm_zero,
      Pi.zero_apply]
  rw [lintegral_congr_ae hae]; simp

private lemma eLorentzNorm_mono_of_le {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ := by
  by_cases hp0 : p = 0; · simp [hp0]
  by_cases hq0 : q = 0; · simp [hq0]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eLorentzNorm_top_right _ hp0 μ, eLorentzNorm_top_right _ hp0 μ]
    refine iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht ?_
    have hdec := μ.decreasingRearrangement_mono h t
    gcongr
  · rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop μ,
      eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop μ]
    refine ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_)
      ENNReal.toReal_nonneg
    have hdec := μ.decreasingRearrangement_mono h t
    gcongr

/-- **Counterexample to `BV.tex` Theorem 2.4 (`lines 234-236`).** For `N ≥ 2` and `1 < q ≤ ∞`,
with `w₀` the `DotBV` class of a smooth radial bump and `u k = DotBV.scaleShift k e₀ w₀`,
`j k = k`, `y k = e₀`:
1. `‖u k‖ = ‖w₀‖ > 0` and `eLorentzNorm (u k) (1*) q volume = eLorentzNorm w₀ (1*) q volume > 0`
   for all `k`;
2. the true group inverse `DotBV.scaleShift (-(j k)) (-((2 : ℝ) ^ (j k) • y k)) (u k) = w₀` has
   weak limit `w₀ ≠ 0`;
3. Zhao's unshifted inverse `DotBV.scaleShift (-(j k)) (-(y k)) (u k)` converges weakly to `0`;
4. for `j₁ k = k, y₁ k = 0` and `j₂ k = k, y₂ k = (2 : ℝ) ^ (-k) • e₀`, the unrescaled
   separation `|(j₁ k : ℝ) - j₂ k| + ‖y₁ k - y₂ k‖ = 2 ^ (-k) → 0` while
   `(DotBV.scaleShift (j₁ k) (y₁ k)).symm (DotBV.scaleShift (j₂ k) (y₂ k) w₀) =
   DotBV.scaleShift 0 e₀ w₀ ≠ 0`. -/
theorem erratum_profile_unshifted_inverse_counterexample {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {q : ℝ≥0∞} (hq : 1 < q) :
    ∃ (w₀ : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))))
      (e₀ : EuclideanSpace ℝ (Fin N))
      (u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))))
      (j j₁ j₂ : ℕ → ℤ)
      (y y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin N)),
      w₀ ≠ 0 ∧
      0 < ‖w₀‖ ∧
      (∀ k : ℕ, ‖u k‖ = ‖w₀‖) ∧
      (∀ k : ℕ,
        eLorentzNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume =
          eLorentzNorm (w₀ : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume) ∧
      0 < eLorentzNorm (w₀ : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume ∧
      (∀ k : ℕ, DotBV.scaleShift (-(j k)) (-((2 : ℝ) ^ (j k) • y k)) (u k) = w₀) ∧
      DotBV.TendstoWeak atTop
        (fun k : ℕ ↦ DotBV.scaleShift (-(j k)) (-((2 : ℝ) ^ (j k) • y k)) (u k)) w₀ ∧
      DotBV.TendstoWeak atTop (fun k : ℕ ↦ DotBV.scaleShift (-(j k)) (-(y k)) (u k)) 0 ∧
      Tendsto (fun k : ℕ ↦ |(j₁ k : ℝ) - (j₂ k : ℝ)| + ‖y₁ k - y₂ k‖) atTop (𝓝 0) ∧
      (∀ k : ℕ,
        (DotBV.scaleShift (j₁ k) (y₁ k)).symm (DotBV.scaleShift (j₂ k) (y₂ k) w₀) =
          DotBV.scaleShift 0 e₀ w₀) ∧
      DotBV.scaleShift 0 e₀ w₀ ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin N)
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_mem : MemDotBV (volume : Measure E) b :=
    (b.contDiff (n := 1)).memDotBV_of_hasCompactSupport b.hasCompactSupport
  let w₀ : DotBV (volume : Measure E) := DotBV.ofFunction b hb_mem
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hae : (b : E → ℝ) =ᵐ[volume] 0 :=
      (DotBV.coeFn_ofFunction b hb_mem).symm.trans
        ((by rw [h0] : (w₀ : E → ℝ) =ᵐ[volume] (0 : DotBV (volume : Measure E))).trans
          DotBV.coeFn_zero)
    have hfalse : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), False := by
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae] with x hx hx0
      exact one_ne_zero ((b.one_of_mem_closedBall (ball_subset_closedBall hx)).symm.trans hx0)
    exact (measure_ball_pos volume (0 : E) one_pos).ne' (by simpa [ae_iff] using hfalse)
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀_ne
  obtain ⟨e₀, he₀_norm⟩ := exists_norm_eq E (c := 1) zero_le_one
  let u : ℕ → DotBV (volume : Measure E) := fun k ↦ DotBV.scaleShift (k : ℤ) e₀ w₀
  let j : ℕ → ℤ := fun k ↦ (k : ℤ)
  let y : ℕ → E := fun _ ↦ e₀
  let j₁ : ℕ → ℤ := fun k ↦ (k : ℤ)
  let y₁ : ℕ → E := fun _ ↦ 0
  let j₂ : ℕ → ℤ := fun k ↦ (k : ℤ)
  let y₂ : ℕ → E := fun k ↦ (2 : ℝ) ^ (-(k : ℤ)) • e₀
  have hlor_pos : 0 < eLorentzNorm (w₀ : E → ℝ) (dotBVSobolevExp N) q volume := by
    have hcongr : eLorentzNorm (w₀ : E → ℝ) (dotBVSobolevExp N) q volume =
        eLorentzNorm (b : E → ℝ) (dotBVSobolevExp N) q volume :=
      eLorentzNorm_congr_ae (DotBV.coeFn_ofFunction b hb_mem) _ _
    rw [hcongr]
    have hp0 := dotBVSobolevExp_ne_zero hN
    have hptop := dotBVSobolevExp_ne_top N
    have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
    have hmono : eLorentzNorm ((ball (0 : E) 1).indicator (fun _ ↦ (1 : ℝ)))
          (dotBVSobolevExp N) q volume ≤
        eLorentzNorm (b : E → ℝ) (dotBVSobolevExp N) q volume :=
      eLorentzNorm_mono_of_le (fun x ↦ by
        by_cases hx : x ∈ ball (0 : E) 1
        · simp [hx, b.one_of_mem_closedBall (ball_subset_closedBall hx)]
        · simp [hx]) _ _ _
    refine lt_of_lt_of_le ?_ hmono
    have hωpos : (volume : Measure E) (ball 0 1) ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
    have hωtop : (volume : Measure E) (ball 0 1) ≠ ∞ := measure_ball_lt_top.ne
    rcases eq_or_ne q ∞ with rfl | hqtop
    · rw [eLorentzNorm_indicator_top_right (ball 0 1) (1 : ℝ) hp0 hptop volume, eNorm_one, mul_one]
      exact ENNReal.rpow_pos (pos_iff_ne_zero.2 hωpos) hωtop
    · rw [eLorentzNorm_indicator (ball 0 1) (1 : ℝ) hp0 hptop hq0 hqtop volume, eNorm_one, mul_one]
      refine ENNReal.mul_pos ?_ (ENNReal.rpow_pos (pos_iff_ne_zero.2 hωpos) hωtop).ne'
      exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2
        (div_pos (ENNReal.toReal_pos hp0 hptop) (ENNReal.toReal_pos hq0 hqtop)))
        ENNReal.ofReal_ne_top).ne'
  have htrue_inv (k : ℕ) : DotBV.scaleShift (-(j k)) (-((2 : ℝ) ^ (j k) • y k)) (u k) = w₀ := by
    dsimp only [u, j, y]
    rw [DotBV.scaleShift_comp]
    have hj : -(k : ℤ) + (k : ℤ) = 0 := by abel
    have hy : -((2 : ℝ) ^ (k : ℤ) • e₀) + (2 : ℝ) ^ (-(-(k : ℤ))) • e₀ = 0 := by simp
    rw [hj, hy, DotBV.scaleShift_zero_zero, LinearIsometryEquiv.coe_refl, id_eq]
  have hunshifted_eq (k : ℕ) :
      DotBV.scaleShift (-(j k)) (-(y k)) (u k) =
        DotBV.scaleShift 0 (((2 : ℝ) ^ k - 1) • e₀) w₀ := by
    dsimp only [u, j, y]
    rw [DotBV.scaleShift_comp]
    have hj : -(k : ℤ) + (k : ℤ) = 0 := by abel
    have hy : -e₀ + (2 : ℝ) ^ (-(-(k : ℤ))) • e₀ = ((2 : ℝ) ^ k - 1) • e₀ := by
      rw [neg_neg, zpow_natCast, sub_smul, one_smul]
      abel
    rw [hj, hy]
  have hz_tendsto : Tendsto (fun k : ℕ ↦ ‖((2 : ℝ) ^ k - 1) • e₀‖) atTop atTop := by
    have hnorm : (fun k : ℕ ↦ ‖((2 : ℝ) ^ k - 1) • e₀‖) = fun k : ℕ ↦ (2 : ℝ) ^ k - 1 := by
      ext k
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg]
      have hge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
      linarith
    rw [hnorm]
    exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_add tendsto_const_nhds
  have hweak_zero : DotBV.TendstoWeak atTop
      (fun k : ℕ ↦ DotBV.scaleShift (-(j k)) (-(y k)) (u k)) 0 := by
    simp_rw [hunshifted_eq]
    exact tendstoWeak_scaleShift_zero_of_hasCompactSupport_of_tendsto_norm hb_mem
      b.hasCompactSupport hz_tendsto
  have hsep_tendsto :
      Tendsto (fun k : ℕ ↦ |(j₁ k : ℝ) - (j₂ k : ℝ)| + ‖y₁ k - y₂ k‖) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ |(j₁ k : ℝ) - (j₂ k : ℝ)| + ‖y₁ k - y₂ k‖) =
        fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k := by
      ext k
      dsimp only [j₁, j₂, y₁, y₂]
      rw [sub_self, abs_zero, zero_add, zero_sub, norm_neg, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (zpow_nonneg two_pos.le _), zpow_neg, zpow_natCast, inv_pow]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsymm_eq (k : ℕ) :
      (DotBV.scaleShift (j₁ k) (y₁ k)).symm (DotBV.scaleShift (j₂ k) (y₂ k) w₀) =
        DotBV.scaleShift 0 e₀ w₀ := by
    dsimp only [j₁, y₁, j₂, y₂]
    rw [DotBV.scaleShift_symm, DotBV.scaleShift_comp]
    have hj : -(k : ℤ) + (k : ℤ) = 0 := by abel
    have hy : -((2 : ℝ) ^ (k : ℤ) • (0 : E)) +
        (2 : ℝ) ^ (-(-(k : ℤ))) • ((2 : ℝ) ^ (-(k : ℤ)) • e₀) = e₀ := by
      rw [smul_zero, neg_zero, zero_add, neg_neg, smul_smul, ← zpow_add₀ two_ne_zero,
        add_neg_cancel, zpow_zero, one_smul]
    rw [hj, hy]
  refine ⟨w₀, e₀, u, j, j₁, j₂, y, y₁, y₂, hw₀_ne, hw₀_pos,
    fun k ↦ (DotBV.scaleShift (k : ℤ) e₀).norm_map w₀,
    fun k ↦ (scaleShift_isometry_dotBV_and_lorentz hN (k : ℤ) e₀ q w₀).2,
    hlor_pos, htrue_inv, ?_, hweak_zero, hsep_tendsto, hsymm_eq, ?_⟩
  · simp_rw [htrue_inv]
    exact DotBV.tendstoWeak_def.2 ⟨fun _ _ ↦ by simp, fun _ _ ↦ tendsto_const_nhds⟩
  · intro h0
    have hn := congrArg norm h0
    rw [(DotBV.scaleShift (0 : ℤ) e₀).norm_map w₀, norm_zero] at hn
    exact hw₀_pos.ne' hn

/-- **Direct refutation of unrescaled separation in `BV.tex` Theorem 2.4 (`line 234`).**
For `N ≥ 2` and `j₁ k = -k`, `y₁ k = 0`, `j₂ k = -k`, `y₂ k = 2^k • e₀`, the unrescaled
separation `|(j₁ k : ℝ) - j₂ k| + ‖y₁ k - y₂ k‖ = 2^k → ∞`, yet the frames remain
non-orthogonal:
`(DotBV.scaleShift (j₁ k) (y₁ k)).symm (DotBV.scaleShift (j₂ k) (y₂ k) w₀) =
DotBV.scaleShift 0 e₀ w₀ ≠ 0` (and the scale-invariant separation is identically `1`). -/
theorem erratum_profile_unrescaled_separation_diverges {N : ℕ} [NeZero N] :
    ∃ (w₀ : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))))
      (e₀ : EuclideanSpace ℝ (Fin N))
      (j₁ j₂ : ℕ → ℤ)
      (y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin N)),
      w₀ ≠ 0 ∧
      Tendsto (fun k ↦ |(j₁ k : ℝ) - (j₂ k : ℝ)| + ‖y₁ k - y₂ k‖) atTop atTop ∧
      (∀ k : ℕ, |(j₁ k : ℝ) - (j₂ k : ℝ)| + (2 : ℝ) ^ (j₁ k) * ‖y₁ k - y₂ k‖ = 1) ∧
      (∀ k : ℕ,
        (DotBV.scaleShift (j₁ k) (y₁ k)).symm (DotBV.scaleShift (j₂ k) (y₂ k) w₀) =
          DotBV.scaleShift 0 e₀ w₀) ∧
      DotBV.scaleShift 0 e₀ w₀ ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin N)
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_mem : MemDotBV (volume : Measure E) b :=
    (b.contDiff (n := 1)).memDotBV_of_hasCompactSupport b.hasCompactSupport
  let w₀ : DotBV (volume : Measure E) := DotBV.ofFunction b hb_mem
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hae : (b : E → ℝ) =ᵐ[volume] 0 :=
      (DotBV.coeFn_ofFunction b hb_mem).symm.trans
        ((by rw [h0] : (w₀ : E → ℝ) =ᵐ[volume] (0 : DotBV (volume : Measure E))).trans
          DotBV.coeFn_zero)
    have hfalse : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), False := by
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae] with x hx hx0
      exact one_ne_zero ((b.one_of_mem_closedBall (ball_subset_closedBall hx)).symm.trans hx0)
    exact (measure_ball_pos volume (0 : E) one_pos).ne' (by simpa [ae_iff] using hfalse)
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀_ne
  obtain ⟨e₀, he₀_norm⟩ := exists_norm_eq E (c := 1) zero_le_one
  let j₁ : ℕ → ℤ := fun k ↦ -(k : ℤ)
  let y₁ : ℕ → E := fun _ ↦ 0
  let j₂ : ℕ → ℤ := fun k ↦ -(k : ℤ)
  let y₂ : ℕ → E := fun k ↦ (2 : ℝ) ^ (k : ℤ) • e₀
  have hunrescaled :
      Tendsto (fun k ↦ |(j₁ k : ℝ) - (j₂ k : ℝ)| + ‖y₁ k - y₂ k‖) atTop atTop := by
    have heq : (fun k ↦ |(j₁ k : ℝ) - (j₂ k : ℝ)| + ‖y₁ k - y₂ k‖) = fun k : ℕ ↦ (2 : ℝ) ^ k := by
      ext k
      dsimp only [j₁, j₂, y₁, y₂]
      rw [sub_self, abs_zero, zero_add, zero_sub, norm_neg, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (zpow_nonneg two_pos.le _), zpow_natCast]
    rw [heq]
    exact tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hrescaled (k : ℕ) :
      |(j₁ k : ℝ) - (j₂ k : ℝ)| + (2 : ℝ) ^ (j₁ k) * ‖y₁ k - y₂ k‖ = 1 := by
    dsimp only [j₁, j₂, y₁, y₂]
    rw [sub_self, abs_zero, zero_add, zero_sub, norm_neg, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg (zpow_nonneg two_pos.le _), ← zpow_add₀ two_ne_zero, neg_add_cancel,
      zpow_zero]
  have hsymm_eq (k : ℕ) :
      (DotBV.scaleShift (j₁ k) (y₁ k)).symm (DotBV.scaleShift (j₂ k) (y₂ k) w₀) =
        DotBV.scaleShift 0 e₀ w₀ := by
    dsimp only [j₁, y₁, j₂, y₂]
    rw [DotBV.scaleShift_symm, DotBV.scaleShift_comp]
    have hj : -(-(k : ℤ)) + -(k : ℤ) = 0 := by abel
    have hy : -((2 : ℝ) ^ (-(k : ℤ)) • (0 : E)) +
        (2 : ℝ) ^ (-(-(-(k : ℤ)))) • ((2 : ℝ) ^ (k : ℤ) • e₀) = e₀ := by
      rw [smul_zero, neg_zero, zero_add, neg_neg, smul_smul, ← zpow_add₀ two_ne_zero,
        neg_add_cancel, zpow_zero, one_smul]
    rw [hj, hy]
  have hne : DotBV.scaleShift 0 e₀ w₀ ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [(DotBV.scaleShift (0 : ℤ) e₀).norm_map w₀, norm_zero] at hn
    exact hw₀_pos.ne' hn
  exact ⟨w₀, e₀, j₁, j₂, y₁, y₂, hw₀_ne, hunrescaled, hrescaled, hsymm_eq, hne⟩

end ProfileInverseErratum

/-! ### Counterexample 3: Jump Cancellation in Eq. `(3.4)` -/

section CounterexampleNormErratum

/-- **Counterexample to `BV.tex` eq. `(3.4)` (`line 271`).** For `N ≥ 2`, the Cesàro average
$u_n = \frac{1}{n+1}\sum_{i=1}^{n+1} v_i$ satisfies $\|u_0\|_{\dot{BV}} = \|\phi\|_{\dot{BV}}$
(for `1` term), whereas for every $n \ge 1$ ($n + 1 \ge 2$ terms) we have strictly
$\|u_n\|_{\dot{BV}} < \|\phi\|_{\dot{BV}}$ because adjacent dyadic annuli
$2^{-i} < \|x\| \le 2^{-(i-1)}$ share boundary spheres $\|x\| = 2^{-i}$ across which the jumps of
$v_i$ and $v_{i+1}$ partially cancel. -/
theorem erratum_counterexample_bv_norm_cancellation {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ‖counterexampleSeq N 0‖ = ‖φDotBV N‖ ∧
      ∀ n : ℕ, 1 ≤ n → ‖counterexampleSeq N n‖ < ‖φDotBV N‖ := by
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [norm_counterexampleSeq hN 0]
    have hden : (0 + 1 : ℝ) * ((2 : ℝ) ^ (N - 1) + 1) ≠ 0 := by positivity
    simp only [Nat.cast_zero, zero_add, sub_zero]
    field_simp [hden]
  · rw [norm_counterexampleSeq hN n]
    have hden : 0 < (n + 1 : ℝ) * ((2 : ℝ) ^ (N - 1) + 1) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hratio : ((n + 1 : ℝ) * (2 : ℝ) ^ (N - 1) - n + 1) /
        ((n + 1 : ℝ) * ((2 : ℝ) ^ (N - 1) + 1)) < 1 := by
      rw [div_lt_one hden]
      linarith
    exact mul_lt_of_lt_one_left (norm_pos_iff.2 φDotBV_ne_zero) hratio

end CounterexampleNormErratum

end Papers.arxiv_2112_02327
