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

public import Papers.arxiv_2103_07174.Sobolev

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The $L^2$-Invariant Fiber Map on $H^1(\mathbb{R}^3)$

Defines the $L^2$-norm-preserving scaling fiber map $H(u, s)(x) = e^{3s/2} u(e^s x)$ on
$H^1(\mathbb{R}^3)$, proves its algebraic group laws, norm and $L^p$ scaling identities,
radiality preservation, and joint continuity $(u, s) \in \mathbb{H} \mapsto H(u, s) \in H$
(Remark 2.3, Eq. (2.4)).

## Main declarations

* `fiberMap`: $L^2$-norm-preserving fiber dilation $H(u, s)$ on $H^1(\mathbb{R}^3)$.
* `fiberMap_zero_s`, `fiberMap_add_s`, `fiberMap_neg_s_inv`:
  1-parameter unitary group laws in $s \in \mathbb{R}$.
* `fiberMap_l2NormSq`, `fiberMap_gradNormSq`, `fiberMap_lpIntegral`:
  scaling identities for $\|H(u, s)\|_2^2$, $\|\nabla H(u, s)\|_2^2$, and $\|H(u, s)\|_p^p$.
* `fiberMap_isRadial_iff`: radiality equivalence for $H(u, s)$.
* `continuous_fiberMap`: joint continuity of $(u, s) \mapsto H(u, s)$ (Remark 2.3, Eq. (2.4)).

## Source correspondence

Corresponds to Section 2, Remark 2.3 / Eq. (2.4) (`fiberMap`, `continuous_fiberMap`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_07174

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma ae_top_iff {P : R3 → Prop} :
    (∀ᵐ x ∂((volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)), P x) ↔
      ∀ᵐ x ∂(volume : Measure R3), P x := by
  simp only [Opens.coe_top, Measure.restrict_univ]

private lemma ae_eq_top_iff {F : Type*} {f g : R3 → F} :
    (f =ᵐ[(volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)] g) ↔ (f =ᵐ[volume] g) :=
  ae_top_iff

/-! ### Fiber map, scaling identities, and joint continuity -/

section FiberMap

/-- $L^2$-norm-preserving fiber map $H(u, s)(x) = e^{3s/2} u(e^s x)$ on $H^1(\mathbb{R}^3)$. -/
def fiberMap (u : H1R3) (s : ℝ) : H1R3 :=
  TauCeti.W1p0.fiberDilateUniv (Real.exp s) (Real.exp_pos s) u

theorem fiberMap_def (u : H1R3) (s : ℝ) :
    fiberMap u s = TauCeti.W1p0.fiberDilateUniv (Real.exp s) (Real.exp_pos s) u := by rfl

theorem fiberMap_value_ae (u : H1R3) (s : ℝ) :
    (TauCeti.W1p.value (fiberMap u s).1 : R3 → ℝ) =ᵐ[volume]
      fun x ↦ Real.exp (3 * s / 2) * TauCeti.W1p.value u.1 (Real.exp s • x) := by
  rw [fiberMap_def]
  have h := TauCeti.W1p0.value_fiberDilateUniv_ae (N := 3) (Real.exp s) (Real.exp_pos s) u
  refine h.mono fun x hx ↦ ?_
  dsimp only at hx ⊢
  rw [hx]
  have he : (Real.exp s) ^ ((3 : ℕ) / 2 : ℝ) = Real.exp (3 * s / 2) := by
    rw [← Real.exp_mul]; congr 1; push_cast; ring
  rw [he]

theorem fiberMap_gradient_ae (u : H1R3) (s : ℝ) :
    (TauCeti.W1p.gradient (fiberMap u s).1 : R3 → R3) =ᵐ[volume]
      fun x ↦ Real.exp (5 * s / 2) • TauCeti.W1p.gradient u.1 (Real.exp s • x) := by
  rw [fiberMap_def]
  have h := TauCeti.W1p0.gradient_fiberDilateUniv_ae (N := 3) (Real.exp s) (Real.exp_pos s) u
  refine h.mono fun x hx ↦ ?_
  dsimp only at hx ⊢
  rw [hx]
  have he : (Real.exp s) ^ ((3 : ℕ) / 2 : ℝ) * Real.exp s = Real.exp (5 * s / 2) := by
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [he]

@[simp, grind =]
theorem fiberMap_zero_s (u : H1R3) : fiberMap u 0 = u := by
  refine TauCeti.W1p0.ext_value (p := 2) (Lp.ext (ae_eq_top_iff.mpr ?_))
  filter_upwards [fiberMap_value_ae u 0] with x hx
  simp only [mul_zero, zero_div, Real.exp_zero, one_mul, one_smul] at hx
  exact hx

@[simp, grind =]
theorem fiberMap_zero_u (s : ℝ) : fiberMap 0 s = 0 := by
  refine TauCeti.W1p0.ext_value (p := 2) (Lp.ext (ae_eq_top_iff.mpr ?_))
  have hz : (TauCeti.W1p.value (0 : H1R3).1 : R3 → ℝ) =ᵐ[volume] 0 := by
    rw [Submodule.coe_zero, TauCeti.W1p.value_zero]
    exact ae_eq_top_iff.mp (Lp.coeFn_zero ℝ 2 _)
  have hzs := (Measure.quasiMeasurePreserving_smul volume (Real.exp_pos s).ne').ae_eq_comp hz
  filter_upwards [fiberMap_value_ae 0 s, hzs, hz] with x hx hxs hx0
  simp only [Function.comp_apply, Pi.zero_apply] at hxs hx0
  rw [hx, hxs, mul_zero, hx0]

theorem fiberMap_add_s (u : H1R3) (s₁ s₂ : ℝ) :
    fiberMap (fiberMap u s₁) s₂ = fiberMap u (s₁ + s₂) := by
  refine TauCeti.W1p0.ext_value (p := 2) (Lp.ext (ae_eq_top_iff.mpr ?_))
  have h1 := fiberMap_value_ae (fiberMap u s₁) s₂
  have h2 := (Measure.quasiMeasurePreserving_smul volume (Real.exp_pos s₂).ne').ae_eq_comp
    (fiberMap_value_ae u s₁)
  have h3 := fiberMap_value_ae u (s₁ + s₂)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3, smul_smul, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem fiberMap_neg_s_inv (u : H1R3) (s : ℝ) : fiberMap (fiberMap u s) (-s) = u := by
  rw [fiberMap_add_s, add_neg_cancel, fiberMap_zero_s]

theorem fiberMap_add_u (u v : H1R3) (s : ℝ) :
    fiberMap (u + v) s = fiberMap u s + fiberMap v s := by
  refine TauCeti.W1p0.ext_value (p := 2) (Lp.ext (ae_eq_top_iff.mpr ?_))
  have haddL := ae_eq_top_iff.mp (TauCeti.W1p.value_add_ae u.1 v.1)
  have haddR := ae_eq_top_iff.mp (TauCeti.W1p.value_add_ae (fiberMap u s).1 (fiberMap v s).1)
  have hsm := (Measure.quasiMeasurePreserving_smul volume (Real.exp_pos s).ne').ae_eq_comp haddL
  filter_upwards [fiberMap_value_ae (u + v) s, fiberMap_value_ae u s, fiberMap_value_ae v s,
    haddR, hsm] with x huv hu hv hr hs
  simp only [Function.comp_apply, Pi.add_apply] at hs hr
  rw [Submodule.coe_add, hr, huv, Submodule.coe_add, hs, mul_add, ← hu, ← hv]

theorem fiberMap_smul_u (c : ℝ) (u : H1R3) (s : ℝ) :
    fiberMap (c • u) s = c • fiberMap u s := by
  refine TauCeti.W1p0.ext_value (p := 2) (Lp.ext (ae_eq_top_iff.mpr ?_))
  have hsmL := ae_eq_top_iff.mp (TauCeti.W1p.value_smul_ae c u.1)
  have hsmR := ae_eq_top_iff.mp (TauCeti.W1p.value_smul_ae c (fiberMap u s).1)
  have hsmC := (Measure.quasiMeasurePreserving_smul volume (Real.exp_pos s).ne').ae_eq_comp hsmL
  filter_upwards [fiberMap_value_ae (c • u) s, fiberMap_value_ae u s, hsmR, hsmC]
    with x hcu hu hr hc
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hr hc
  rw [Submodule.coe_smul, hr, hcu, Submodule.coe_smul, hc]
  calc Real.exp (3 * s / 2) * (c * TauCeti.W1p.value u.1 (Real.exp s • x))
      = c * (Real.exp (3 * s / 2) * TauCeti.W1p.value u.1 (Real.exp s • x)) := by ring
    _ = c * TauCeti.W1p.value (fiberMap u s).1 x := by rw [hu]

@[simp, grind =]
theorem fiberMap_l2NormSq (u : H1R3) (s : ℝ) : l2NormSq (fiberMap u s) = l2NormSq u := by
  rw [l2NormSq_def, l2NormSq_def, fiberMap_def,
    TauCeti.W1p0.norm_value_fiberDilateUniv (Real.exp s) (Real.exp_pos s) u]

@[simp, grind =]
theorem fiberMap_gradNormSq (u : H1R3) (s : ℝ) :
    gradNormSq (fiberMap u s) = Real.exp (2 * s) * gradNormSq u := by
  rw [gradNormSq_def, gradNormSq_def, fiberMap_def,
    TauCeti.W1p0.norm_gradient_fiberDilateUniv (Real.exp s) (Real.exp_pos s) u,
    mul_pow, ← Real.rpow_natCast (Real.exp s) 2, ← Real.exp_mul, Nat.cast_ofNat, mul_comm s 2]

theorem fiberMap_lpIntegral (p : ℝ) (u : H1R3) (s : ℝ) :
    lpIntegral p (fiberMap u s) = Real.exp (3 * (p - 2) / 2 * s) * lpIntegral p u := by
  rw [lpIntegral_def, lpIntegral_def]
  have hae : (fun x : R3 ↦ |TauCeti.W1p.value (fiberMap u s).1 x| ^ p) =ᵐ[volume]
      fun x ↦ Real.exp (3 * s / 2) ^ p *
        |TauCeti.W1p.value u.1 (Real.exp s • x)| ^ p :=
    (fiberMap_value_ae u s).mono fun x hx ↦ by
      dsimp only
      rw [hx, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _)]
  rw [integral_congr_ae hae, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume
      (fun x : R3 ↦ |TauCeti.W1p.value u.1 x| ^ p) (Real.exp s),
    finrank_euclideanSpace_fin, smul_eq_mul, ← Real.exp_mul, ← Real.rpow_natCast (Real.exp s) 3,
    ← Real.exp_mul, Nat.cast_ofNat, ← Real.exp_neg, ← mul_assoc, ← Real.exp_add]
  · congr 2
    ring
  · exact (Real.exp_pos s).le

theorem fiberMap_isRadial_iff {u : H1R3} {s : ℝ} :
    TauCeti.IsRadialW1p (fiberMap u s).1 ↔ TauCeti.IsRadialW1p u.1 := by
  rw [TauCeti.isRadialW1p_iff_value_ae, TauCeti.isRadialW1p_iff_value_ae]
  constructor
  · intro h Q
    have hQ := h Q
    have h1 := fiberMap_value_ae u s
    have h2 := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp (fiberMap_value_ae u s)
    have hfin : (fun x : R3 ↦ Real.exp (3 * s / 2) *
        TauCeti.W1p.value u.1 (Real.exp s • Q x)) =ᵐ[volume]
        fun x ↦ Real.exp (3 * s / 2) * TauCeti.W1p.value u.1 (Real.exp s • x) :=
      h2.symm.trans (hQ.trans h1)
    have hscaled : (fun x : R3 ↦ TauCeti.W1p.value u.1 (Q (Real.exp s • x))) =ᵐ[volume]
        fun x ↦ TauCeti.W1p.value u.1 (Real.exp s • x) := by
      filter_upwards [hfin] with x hx
      rw [map_smul]
      exact mul_left_cancel₀ (Real.exp_pos _).ne' hx
    have hmp : QuasiMeasurePreserving (fun x : R3 ↦ Real.exp (-s) • x) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (Real.exp_pos (-s)).ne'
    filter_upwards [hmp.ae_eq_comp hscaled] with x hx
    dsimp only [Function.comp_apply] at hx
    rwa [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at hx
  · intro h Q
    have hQ := h Q
    have hmp : QuasiMeasurePreserving (fun x : R3 ↦ Real.exp s • x) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (Real.exp_pos s).ne'
    have h1 := fiberMap_value_ae u s
    have h2 := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp h1
    have h3 := hmp.ae_eq_comp hQ
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply] at hx2 hx3
    rw [hx1, hx2, ← Q.map_smul, hx3]

private lemma norm_fiberMap_sq_le (u : H1R3) (s : ℝ) :
    ‖fiberMap u s‖ ^ 2 ≤ max 1 (Real.exp (2 * s)) * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_l2NormSq_add_gradNormSq, fiberMap_l2NormSq, fiberMap_gradNormSq,
    norm_sq_eq_l2NormSq_add_gradNormSq]
  have h1 := le_max_left (1 : ℝ) (Real.exp (2 * s))
  have h2 := le_max_right (1 : ℝ) (Real.exp (2 * s))
  nlinarith [l2NormSq_nonneg u, gradNormSq_nonneg u]

private lemma fiberTest_support_zero {F : Type*} [Zero F] {g : R3 → F} {R s₀ t : ℝ}
    (hR : tsupport g ⊆ closedBall (0 : R3) R) (ht : s₀ - 1 ≤ t) {x : R3}
    (hx : Real.exp (1 - s₀) * max R 0 < ‖x‖) :
    Real.exp t • x ∉ tsupport g := by
  intro hc
  have hm := mem_closedBall_zero_iff.mp (hR hc)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hm
  have he : Real.exp (s₀ - 1) ≤ Real.exp t := Real.exp_le_exp.mpr ht
  have h1 : Real.exp (s₀ - 1) * (Real.exp (1 - s₀) * max R 0) < Real.exp t * ‖x‖ :=
    calc Real.exp (s₀ - 1) * (Real.exp (1 - s₀) * max R 0)
        ≤ Real.exp t * (Real.exp (1 - s₀) * max R 0) :=
          mul_le_mul_of_nonneg_right he (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
      _ < Real.exp t * ‖x‖ := mul_lt_mul_of_pos_left hx (Real.exp_pos _)
  have h2 : Real.exp (s₀ - 1) * (Real.exp (1 - s₀) * max R 0) = max R 0 := by
    rw [← mul_assoc, ← Real.exp_add, show s₀ - 1 + (1 - s₀) = 0 by ring, Real.exp_zero, one_mul]
  linarith [le_max_left R 0]

private lemma phi_grad_continuous (phi : 𝓓((⊤ : Opens R3), ℝ)) :
    Continuous (∇ (phi : R3 → ℝ)) :=
  (InnerProductSpace.toDual ℝ R3).symm.continuous.comp
    ((phi.contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_fderiv
      one_ne_zero)

private lemma tendsto_fiberTest_l2 (phi : 𝓓((⊤ : Opens R3), ℝ)) (s₀ : ℝ) :
    Tendsto (fun s : ℝ ↦ ∫ x : R3,
        (Real.exp (3 * s / 2) * phi (Real.exp s • x) -
          Real.exp (3 * s₀ / 2) * phi (Real.exp s₀ • x)) ^ 2)
      (𝓝 s₀) (𝓝 0) := by
  obtain ⟨R, hR⟩ := phi.hasCompactSupport.isBounded.subset_closedBall (0 : R3)
  let R₁ : ℝ := Real.exp (1 - s₀) * max R 0
  let B : Set R3 := closedBall (0 : R3) R₁
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    phi.contDiff.continuous.continuousOn
  let f : ℝ → R3 → ℝ := fun s x ↦ Real.exp (3 * s / 2) * phi (Real.exp s • x)
  let K : ℝ := (2 * Real.exp (3 * (s₀ + 1) / 2) * max M₁ 0) ^ 2
  have hdom : ∀ s ∈ Icc (s₀ - 1) (s₀ + 1), ∀ x : R3,
      (f s x - f s₀ x) ^ 2 ≤ B.indicator (fun _ ↦ K) x := by
    intro s hs x
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      have hf_bd : ∀ t ∈ Icc (s₀ - 1) (s₀ + 1),
          |f t x| ≤ Real.exp (3 * (s₀ + 1) / 2) * max M₁ 0 := fun t ht ↦ by
        dsimp only [f]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hph : |phi (Real.exp t • x)| ≤ max M₁ 0 := by
          by_cases hm : Real.exp t • x ∈ closedBall (0 : R3) R
          · have h := hM₁ _ hm; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
          · simp [image_eq_zero_of_notMem_tsupport fun hc ↦ hm (hR hc)]
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [ht.2])) hph (abs_nonneg _)
          (Real.exp_pos _).le
      have hsub : |f s x - f s₀ x| ≤ 2 * (Real.exp (3 * (s₀ + 1) / 2) * max M₁ 0) :=
        (abs_sub _ _).trans (by linarith [hf_bd s hs, hf_bd s₀ ⟨by linarith, by linarith⟩])
      have hsq : |f s x - f s₀ x| ^ 2 ≤ K := by
        nlinarith [abs_nonneg (f s x - f s₀ x), Real.exp_pos (3 * (s₀ + 1) / 2), le_max_right M₁ 0]
      simpa only [sq_abs] using hsq
    · rw [indicator_of_notMem hxB]
      have hx_gt : R₁ < ‖x‖ := not_le.mp (by simpa [B] using hxB)
      have hzero : ∀ t ∈ Icc (s₀ - 1) (s₀ + 1), f t x = 0 := fun t ht ↦ by
        simp [f, image_eq_zero_of_notMem_tsupport (fiberTest_support_zero hR ht.1 hx_gt)]
      rw [hzero s hs, hzero s₀ ⟨by linarith, by linarith⟩, sub_self, zero_pow two_ne_zero]
  have hInt : Integrable (B.indicator fun _ : R3 ↦ K) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      isClosed_closedBall.measurableSet
  have hmeas : ∀ s : ℝ, AEStronglyMeasurable (fun x : R3 ↦ (f s x - f s₀ x) ^ 2) volume :=
    fun s ↦ (by
      have hc : Continuous (fun x : R3 ↦ f s x) :=
        continuous_const.mul (phi.contDiff.continuous.comp (continuous_id.const_smul (Real.exp s)))
      have hc0 : Continuous (fun x : R3 ↦ f s₀ x) :=
        continuous_const.mul (phi.contDiff.continuous.comp (continuous_id.const_smul (Real.exp s₀)))
      exact ((hc.sub hc0).pow 2).aestronglyMeasurable)
  have hpt : ∀ x : R3, Tendsto (fun s : ℝ ↦ (f s x - f s₀ x) ^ 2) (𝓝 s₀) (𝓝 0) := fun x ↦ by
    have hcont : Continuous (fun s : ℝ ↦ (f s x - f s₀ x) ^ 2) := by
      have hc1 : Continuous (fun s : ℝ ↦ Real.exp (3 * s / 2)) :=
        Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)
      have hc2 : Continuous (fun s : ℝ ↦ phi (Real.exp s • x)) :=
        phi.contDiff.continuous.comp (Real.continuous_exp.smul continuous_const)
      exact (((hc1.mul hc2).sub continuous_const).pow 2)
    simpa only [sub_self, zero_pow two_ne_zero] using hcont.tendsto s₀
  have hnhds : ∀ᶠ s in 𝓝 s₀, ∀ᵐ x ∂volume, ‖(f s x - f s₀ x) ^ 2‖ ≤ B.indicator (fun _ ↦ K) x :=
    Filter.Eventually.mono (Icc_mem_nhds (by linarith : s₀ - 1 < s₀) (by linarith : s₀ < s₀ + 1))
      fun s hs ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom s hs x
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (B.indicator fun _ ↦ K) (Eventually.of_forall hmeas) hnhds hInt (Eventually.of_forall hpt)

private lemma tendsto_fiberTest_grad (phi : 𝓓((⊤ : Opens R3), ℝ)) (s₀ : ℝ) :
    Tendsto (fun s : ℝ ↦ ∫ x : R3,
        ‖Real.exp (5 * s / 2) • ∇ (phi : R3 → ℝ) (Real.exp s • x) -
          Real.exp (5 * s₀ / 2) • ∇ (phi : R3 → ℝ) (Real.exp s₀ • x)‖ ^ 2)
      (𝓝 s₀) (𝓝 0) := by
  obtain ⟨R, hR⟩ := phi.hasCompactSupport.isBounded.subset_closedBall (0 : R3)
  let R₁ : ℝ := Real.exp (1 - s₀) * max R 0
  let B : Set R3 := closedBall (0 : R3) R₁
  have hgrad_cont := phi_grad_continuous phi
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    hgrad_cont.continuousOn
  let g : ℝ → R3 → R3 := fun s x ↦ Real.exp (5 * s / 2) • ∇ (phi : R3 → ℝ) (Real.exp s • x)
  let K : ℝ := (2 * Real.exp (5 * (s₀ + 1) / 2) * max M₂ 0) ^ 2
  have hdom : ∀ s ∈ Icc (s₀ - 1) (s₀ + 1), ∀ x : R3,
      ‖g s x - g s₀ x‖ ^ 2 ≤ B.indicator (fun _ ↦ K) x := by
    intro s hs x
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      have hg_bd : ∀ t ∈ Icc (s₀ - 1) (s₀ + 1),
          ‖g t x‖ ≤ Real.exp (5 * (s₀ + 1) / 2) * max M₂ 0 := fun t ht ↦ by
        dsimp only [g]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hph : ‖∇ (phi : R3 → ℝ) (Real.exp t • x)‖ ≤ max M₂ 0 := by
          by_cases hm : Real.exp t • x ∈ closedBall (0 : R3) R
          · exact (hM₂ _ hm).trans (le_max_left _ _)
          · have heq : (phi : R3 → ℝ) =ᶠ[𝓝 (Real.exp t • x)] fun _ ↦ 0 :=
              Filter.eventually_of_mem
                ((isClosed_tsupport _).isOpen_compl.mem_nhds fun hc ↦ hm (hR hc))
                fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
            have h0 : ∇ (phi : R3 → ℝ) (Real.exp t • x) = 0 := by simp [gradient, heq.fderiv_eq]
            simp [h0]
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [ht.2])) hph (norm_nonneg _)
          (Real.exp_pos _).le
      have hsub : ‖g s x - g s₀ x‖ ≤ 2 * (Real.exp (5 * (s₀ + 1) / 2) * max M₂ 0) :=
        (norm_sub_le _ _).trans (by linarith [hg_bd s hs, hg_bd s₀ ⟨by linarith, by linarith⟩])
      nlinarith [norm_nonneg (g s x - g s₀ x), Real.exp_pos (5 * (s₀ + 1) / 2), le_max_right M₂ 0]
    · rw [indicator_of_notMem hxB]
      have hx_gt : R₁ < ‖x‖ := not_le.mp (by simpa [B] using hxB)
      have hzero : ∀ t ∈ Icc (s₀ - 1) (s₀ + 1), g t x = 0 := fun t ht ↦ by
        have hnot := fiberTest_support_zero hR ht.1 hx_gt
        have heq : (phi : R3 → ℝ) =ᶠ[𝓝 (Real.exp t • x)] fun _ ↦ 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        simp [g, gradient, heq.fderiv_eq]
      rw [hzero s hs, hzero s₀ ⟨by linarith, by linarith⟩, sub_self, norm_zero,
        zero_pow two_ne_zero]
  have hInt : Integrable (B.indicator fun _ : R3 ↦ K) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      isClosed_closedBall.measurableSet
  have hmeas : ∀ s : ℝ, AEStronglyMeasurable (fun x : R3 ↦ ‖g s x - g s₀ x‖ ^ 2) volume :=
    fun s ↦ (by
      have hc : Continuous (fun x : R3 ↦ g s x) :=
        (hgrad_cont.comp (continuous_id.const_smul (Real.exp s))).const_smul (Real.exp (5 * s / 2))
      have hc0 : Continuous (fun x : R3 ↦ g s₀ x) :=
        (hgrad_cont.comp (continuous_id.const_smul (Real.exp s₀))).const_smul
          (Real.exp (5 * s₀ / 2))
      exact (((hc.sub hc0).norm).pow 2).aestronglyMeasurable)
  have hpt : ∀ x : R3, Tendsto (fun s : ℝ ↦ ‖g s x - g s₀ x‖ ^ 2) (𝓝 s₀) (𝓝 0) := fun x ↦ by
    have hcont : Continuous (fun s : ℝ ↦ ‖g s x - g s₀ x‖ ^ 2) := by
      have hc1 : Continuous (fun s : ℝ ↦ Real.exp (5 * s / 2)) :=
        Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)
      have hc2 : Continuous (fun s : ℝ ↦ ∇ (phi : R3 → ℝ) (Real.exp s • x)) :=
        hgrad_cont.comp (Real.continuous_exp.smul continuous_const)
      exact ((((hc1.smul hc2).sub continuous_const).norm).pow 2)
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using hcont.tendsto s₀
  have hnhds : ∀ᶠ s in 𝓝 s₀, ∀ᵐ x ∂volume, ‖‖g s x - g s₀ x‖ ^ 2‖ ≤ B.indicator (fun _ ↦ K) x :=
    Filter.Eventually.mono (Icc_mem_nhds (by linarith : s₀ - 1 < s₀) (by linarith : s₀ < s₀ + 1))
      fun s hs ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom s hs x
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (B.indicator fun _ ↦ K) (Eventually.of_forall hmeas) hnhds hInt (Eventually.of_forall hpt)

private lemma norm_fiberMap_ofTestFunction_sub_sq (phi : 𝓓((⊤ : Opens R3), ℝ)) (s s₀ : ℝ) :
    let u : H1R3 := ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
    ‖fiberMap u s - fiberMap u s₀‖ ^ 2 =
      (∫ x : R3, (Real.exp (3 * s / 2) * phi (Real.exp s • x) -
        Real.exp (3 * s₀ / 2) * phi (Real.exp s₀ • x)) ^ 2) +
      ∫ x : R3, ‖Real.exp (5 * s / 2) • ∇ (phi : R3 → ℝ) (Real.exp s • x) -
        Real.exp (5 * s₀ / 2) • ∇ (phi : R3 → ℝ) (Real.exp s₀ • x)‖ ^ 2 := by
  intro u
  have hu_val : (TauCeti.W1p.value u.1 : R3 → ℝ) =ᵐ[volume] phi :=
    TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) phi
  have hu_grad : (TauCeti.W1p.gradient u.1 : R3 → R3) =ᵐ[volume] ∇ (phi : R3 → ℝ) :=
    TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) phi
  rw [norm_sq_eq_l2NormSq_add_gradNormSq, l2NormSq_eq_integral, gradNormSq_eq_integral]
  congr 1
  · refine integral_congr_ae ?_
    have hsub := ae_eq_top_iff.mp (TauCeti.W1p.value_sub_ae (fiberMap u s).1 (fiberMap u s₀).1)
    have h1 := (Measure.quasiMeasurePreserving_smul volume (Real.exp_pos s).ne').ae_eq_comp hu_val
    have h2 := (Measure.quasiMeasurePreserving_smul volume (Real.exp_pos s₀).ne').ae_eq_comp
      hu_val
    filter_upwards [hsub, fiberMap_value_ae u s, fiberMap_value_ae u s₀, h1, h2] with x hx
      hfs hfs0 hv1 hv2
    simp only [Function.comp_apply] at hv1 hv2
    rw [Submodule.coe_sub, hx, Pi.sub_apply, hfs, hfs0, hv1, hv2]
  · refine integral_congr_ae ?_
    have hsub : (TauCeti.W1p.gradient (fiberMap u s - fiberMap u s₀).1 : R3 → R3) =ᵐ[volume]
        fun x ↦ TauCeti.W1p.gradient (fiberMap u s).1 x -
          TauCeti.W1p.gradient (fiberMap u s₀).1 x := by
      have h := ae_eq_top_iff.mp (Lp.coeFn_sub
        (TauCeti.W1p.gradient (fiberMap u s).1) (TauCeti.W1p.gradient (fiberMap u s₀).1))
      refine h.mono fun x hx ↦ ?_
      have hg : TauCeti.W1p.gradient (fiberMap u s - fiberMap u s₀).1 =
          TauCeti.W1p.gradient (fiberMap u s).1 - TauCeti.W1p.gradient (fiberMap u s₀).1 := by
        rw [Submodule.coe_sub, ← TauCeti.W1p.gradientL_apply, map_sub,
          TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
      rw [hg, hx]; rfl
    have h1 := (Measure.quasiMeasurePreserving_smul volume (Real.exp_pos s).ne').ae_eq_comp
      hu_grad
    have h2 := (Measure.quasiMeasurePreserving_smul volume (Real.exp_pos s₀).ne').ae_eq_comp
      hu_grad
    filter_upwards [hsub, fiberMap_gradient_ae u s, fiberMap_gradient_ae u s₀, h1, h2] with x hx
      hgs hgs0 hg1 hg2
    simp only [Function.comp_apply] at hg1 hg2
    rw [hx, hgs, hgs0, hg1, hg2]

private lemma continuous_fiberMap_ofTestFunction (phi : 𝓓((⊤ : Opens R3), ℝ)) (s₀ : ℝ) :
    Tendsto (fun s ↦ fiberMap ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ s) (𝓝 s₀)
      (𝓝 (fiberMap ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ s₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim_sq : Tendsto (fun s ↦ ‖fiberMap ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ s -
      fiberMap ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ s₀‖ ^ 2) (𝓝 s₀) (𝓝 0) := by
    simp_rw [norm_fiberMap_ofTestFunction_sub_sq phi]
    simpa only [add_zero] using (tendsto_fiberTest_l2 phi s₀).add (tendsto_fiberTest_grad phi s₀)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma continuous_fiberMap_right (u : H1R3) : Continuous (fun s ↦ fiberMap u s) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := √(max 1 (Real.exp (2 * (s₀ + 1))))
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hdense := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (E := R3) (mu := volume) (p := 2)
    ENNReal.ofNat_ne_top
  obtain ⟨phi, hphi⟩ := Metric.mem_closure_range_iff.mp (hdense u.1) (ε / (3 * M)) (by positivity)
  let u_phi : H1R3 := ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  have hdist_u : ‖u - u_phi‖ < ε / (3 * M) := by
    change ‖(u - u_phi : H1R3).1‖ < ε / (3 * M)
    rw [Submodule.coe_sub, ← dist_eq_norm]
    exact hphi
  have hct_phi := Metric.tendsto_nhds.mp (continuous_fiberMap_ofTestFunction phi s₀)
    (ε / 3) (by positivity)
  filter_upwards [hct_phi, Icc_mem_nhds (by linarith : s₀ - 1 < s₀) (by linarith : s₀ < s₀ + 1)]
    with s hds hs_mem
  have hbd_s : ∀ v : H1R3, ‖fiberMap v s‖ ≤ M * ‖v‖ := fun v ↦ by
    have hsq : ‖fiberMap v s‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))]
      exact (norm_fiberMap_sq_le v s).trans (mul_le_mul_of_nonneg_right
        (max_le_max_left 1 (Real.exp_le_exp.mpr (by linarith [hs_mem.2]))) (sq_nonneg _))
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hM_pos.le (norm_nonneg _))).2
  have hbd_s0 : ∀ v : H1R3, ‖fiberMap v s₀‖ ≤ M * ‖v‖ := fun v ↦ by
    have hsq : ‖fiberMap v s₀‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))]
      exact (norm_fiberMap_sq_le v s₀).trans (mul_le_mul_of_nonneg_right
        (max_le_max_left 1 (Real.exp_le_exp.mpr (by linarith))) (sq_nonneg _))
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hM_pos.le (norm_nonneg _))).2
  rw [dist_eq_norm] at hds ⊢
  have hsub_eq : fiberMap u s - fiberMap u s₀ =
      fiberMap (u - u_phi) s + (fiberMap u_phi s - fiberMap u_phi s₀) -
        fiberMap (u - u_phi) s₀ := by
    have h1 : fiberMap u s = fiberMap (u - u_phi) s + fiberMap u_phi s := by
      rw [← fiberMap_add_u, sub_add_cancel]
    have h2 : fiberMap u s₀ = fiberMap (u - u_phi) s₀ + fiberMap u_phi s₀ := by
      rw [← fiberMap_add_u, sub_add_cancel]
    rw [h1, h2]
    abel
  calc ‖fiberMap u s - fiberMap u s₀‖
      = ‖fiberMap (u - u_phi) s + (fiberMap u_phi s - fiberMap u_phi s₀) -
          fiberMap (u - u_phi) s₀‖ := congrArg norm hsub_eq
    _ ≤ ‖fiberMap (u - u_phi) s‖ + ‖fiberMap u_phi s - fiberMap u_phi s₀‖ +
          ‖fiberMap (u - u_phi) s₀‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < M * (ε / (3 * M)) + ε / 3 + M * (ε / (3 * M)) := by
        have h1 : ‖fiberMap (u - u_phi) s‖ < M * (ε / (3 * M)) :=
          (hbd_s _).trans_lt (mul_lt_mul_of_pos_left hdist_u hM_pos)
        have h2 : ‖fiberMap (u - u_phi) s₀‖ < M * (ε / (3 * M)) :=
          (hbd_s0 _).trans_lt (mul_lt_mul_of_pos_left hdist_u hM_pos)
        linarith
    _ = ε := by field_simp [hM_pos.ne']; ring

/-- Joint continuity of the fiber map $(u, s) \in \mathbb{H} \mapsto H(u, s) \in H$
(Remark 2.3, Eq. (2.4)). -/
theorem continuous_fiberMap : Continuous (fun z : ProductH ↦ fiberMap z.fst z.snd) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := √(max 1 (Real.exp (2 * (z₀.snd + 1))))
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hr := Metric.tendsto_nhds.mp ((continuous_fiberMap_right z₀.fst).continuousAt (x := z₀.snd))
    (ε / 2) (half_pos hε)
  have hz_lim : Tendsto (fun z : ProductH ↦ z.snd) (𝓝 z₀) (𝓝 z₀.snd) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H1R3 ℝ).continuous.snd).tendsto z₀
  have hfst_lim : Tendsto (fun z : ProductH ↦ z.fst) (𝓝 z₀) (𝓝 z₀.fst) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H1R3 ℝ).continuous.fst).tendsto z₀
  have h_snd_mem : ∀ᶠ z in 𝓝 z₀, z.snd ∈ Icc (z₀.snd - 1) (z₀.snd + 1) :=
    hz_lim (Icc_mem_nhds (by linarith) (by linarith))
  have h_fst_small : ∀ᶠ z in 𝓝 z₀, ‖z.fst - z₀.fst‖ < ε / (2 * M) :=
    (Metric.tendsto_nhds.mp hfst_lim (ε / (2 * M)) (by positivity)).mono fun z hz ↦ by
      rwa [← dist_eq_norm]
  filter_upwards [hz_lim hr, h_snd_mem, h_fst_small] with z hdz hsm hfu
  change dist (fiberMap z₀.fst z.snd) (fiberMap z₀.fst z₀.snd) < ε / 2 at hdz
  rw [dist_eq_norm] at hdz ⊢
  have hsub_bd : ‖fiberMap (z.fst - z₀.fst) z.snd‖ ≤ M * ‖z.fst - z₀.fst‖ := by
    have hsq : ‖fiberMap (z.fst - z₀.fst) z.snd‖ ^ 2 ≤ (M * ‖z.fst - z₀.fst‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))]
      exact (norm_fiberMap_sq_le _ _).trans (mul_le_mul_of_nonneg_right
        (max_le_max_left 1 (Real.exp_le_exp.mpr (by linarith [hsm.2]))) (sq_nonneg _))
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hM_pos.le (norm_nonneg _))).2
  have hsub_eq : fiberMap z.fst z.snd - fiberMap z₀.fst z₀.snd =
      fiberMap (z.fst - z₀.fst) z.snd + (fiberMap z₀.fst z.snd - fiberMap z₀.fst z₀.snd) := by
    have h1 : fiberMap z.fst z.snd = fiberMap (z.fst - z₀.fst) z.snd + fiberMap z₀.fst z.snd := by
      rw [← fiberMap_add_u, sub_add_cancel]
    rw [h1]
    abel
  calc ‖fiberMap z.fst z.snd - fiberMap z₀.fst z₀.snd‖
      = ‖fiberMap (z.fst - z₀.fst) z.snd +
          (fiberMap z₀.fst z.snd - fiberMap z₀.fst z₀.snd)‖ := congrArg norm hsub_eq
    _ ≤ ‖fiberMap (z.fst - z₀.fst) z.snd‖ + ‖fiberMap z₀.fst z.snd - fiberMap z₀.fst z₀.snd‖ :=
        norm_add_le _ _
    _ < M * (ε / (2 * M)) + ε / 2 :=
        add_lt_add (hsub_bd.trans_lt (mul_lt_mul_of_pos_left hfu hM_pos)) hdz
    _ = ε := by field_simp [hM_pos.ne']; ring

end FiberMap

end Papers.arxiv_2103_07174
