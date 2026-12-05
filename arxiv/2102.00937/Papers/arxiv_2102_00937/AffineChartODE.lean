module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Felipe Suarez, "Riemannian
   Perspective on Matrix Factorization", arXiv:2102.00937 (v1), https://arxiv.org/abs/2102.00937.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00937.GeodesicBalls

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Affine Chart Geodesic ODE and Interior Angle Maximum Obstruction

This module establishes the affine chart second-order ODE
$T'' = 2 T' (I_r + T^\top T)^{-1} T^\top T'$ for a Grassmannian geodesic segment
$t \mapsto [G_{\mathrm{p}}(t)]$ inside a principal-angle ball $\mathcal{N}_u(\psi)$ with
$\psi < \pi / 4$, and proves `affineChart_ode_and_contradiction`: no interior point
$t_0 \in (0, 1)$ can attain a maximum principal angle $\psi \in (\phi, \pi / 4)$ along a
geodesic joining points of $\mathcal{N}_u(\phi)$. This provides the core analytic step in
the proof of Lemma 2 of Kwangjun Ahn and Felipe Suarez, *Riemannian Perspective on Matrix
Factorization* (`arXiv:2102.00937v1`), under standard Lean axioms.

## Main declarations

- `affineChart_ode_and_contradiction`: rules out an interior principal-angle maximum
  $\psi \in (\phi, \pi / 4)$ along a minimizing Grassmannian geodesic via the affine-chart ODE
  $T'' = 2 T' (I_r + T^\top T)^{-1} T^\top T'$ and second-order Rayleigh-quotient test.

## Source correspondence

- `main.tex`, lines 215–280 (Section 2.2, Lemma 2 proof
  infrastructure).

## Formalization notes

None in the scope of this module.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2102_00937

/-! ### 1. Calculus, Matrix-Inverse Derivative, and Second-Order Test -/

section CalculusAndODE

private lemma hasDerivAt_matrix_mul_local {l m n : ℕ}
    {f : ℝ → Matrix (Fin l) (Fin m) ℝ} {g : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {f' : Matrix (Fin l) (Fin m) ℝ} {g' : Matrix (Fin m) (Fin n) ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.add_apply]; rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  exact ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hf) i)) k).fun_mul
    ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hg) k)) j)

private lemma continuous_matrix_inv_at {r : ℕ} {A : ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hAc : Continuous A) {t : ℝ} (hunit : IsUnit (A t)) :
    ContinuousAt (fun s ↦ (A s)⁻¹) t := by
  have hAij : ∀ i j : Fin r, Continuous (fun s ↦ A s i j) := fun i j ↦
    (continuous_pi_iff.mp ((continuous_pi_iff.mp hAc) i)) j
  have hdet_c : Continuous (fun s ↦ (A s).det) :=
    Continuous.matrix_det (continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr (hAij i))
  have hdet0 : (A t).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (A t)).mp hunit).ne_zero
  have hadj_c : ∀ i j : Fin r, Continuous (fun s ↦ (A s).adjugate i j) := fun i j ↦ by
    have heq : (fun s ↦ (A s).adjugate i j) =
        fun s ↦ ((A s).updateRow j (Pi.single i (1 : ℝ))).det :=
      funext fun s ↦ Matrix.adjugate_apply (A s) i j
    rw [heq]
    refine Continuous.matrix_det (continuous_pi_iff.mpr fun a ↦ continuous_pi_iff.mpr fun b ↦ ?_)
    by_cases ha : a = j
    · subst ha; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne ha]; exact hAij a b
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  have heq : (fun s ↦ (A s)⁻¹ i j) = fun s ↦ ((A s).det)⁻¹ * (A s).adjugate i j := by
    ext s; simp [Matrix.inv_def]
  rw [heq]; exact (hdet_c.continuousAt.inv₀ hdet0).mul (hadj_c i j).continuousAt

private lemma hasDerivAt_matrix_inv {r : ℕ} {A : ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hAc : Continuous A) {A' : Matrix (Fin r) (Fin r) ℝ} {t : ℝ}
    (hAd : HasDerivAt A A' t) (hunit : IsUnit (A t)) :
    HasDerivAt (fun s ↦ (A s)⁻¹) (-(A t)⁻¹ * A' * (A t)⁻¹) t := by
  have hdet_c : Continuous (fun s ↦ (A s).det) := Continuous.matrix_det hAc
  have hdet0 : (A t).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (A t)).mp hunit).ne_zero
  have hnear : ∀ᶠ s in nhds t, IsUnit (A s) := by
    refine (hdet_c.continuousAt.eventually_ne hdet0).mono fun s hs ↦ ?_
    exact (Matrix.isUnit_iff_isUnit_det (A s)).mpr (isUnit_iff_ne_zero.mpr hs)
  have hinv_cont := continuous_matrix_inv_at hAc hunit
  have hslope : Filter.Tendsto (fun s ↦ slope A t s) (nhdsWithin t {t}ᶜ) (nhds A') :=
    hasDerivAt_iff_tendsto_slope.mp hAd
  have hlim : Filter.Tendsto (fun s ↦ -((A s)⁻¹ * slope A t s * (A t)⁻¹))
      (nhdsWithin t {t}ᶜ) (nhds (-(A t)⁻¹ * A' * (A t)⁻¹)) := by
    have h1 := (((hinv_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hslope).mul
      (tendsto_const_nhds (x := (A t)⁻¹))).neg
    simpa only [Matrix.neg_mul] using h1
  have heq : (fun s ↦ slope (fun u ↦ (A u)⁻¹) t s) =ᶠ[nhdsWithin t {t}ᶜ]
      fun s ↦ -((A s)⁻¹ * slope A t s * (A t)⁻¹) := by
    refine (hnear.filter_mono nhdsWithin_le_nhds).mono fun s hs ↦ ?_
    have hdet_s : IsUnit (A s).det := (Matrix.isUnit_iff_isUnit_det (A s)).mp hs
    have hdet_t : IsUnit (A t).det := (Matrix.isUnit_iff_isUnit_det (A t)).mp hunit
    have hdiff : (A s)⁻¹ - (A t)⁻¹ = -((A s)⁻¹ * (A s - A t) * (A t)⁻¹) := by
      calc (A s)⁻¹ - (A t)⁻¹ = (A s)⁻¹ * 1 - 1 * (A t)⁻¹ := by simp
        _ = (A s)⁻¹ * (A t * (A t)⁻¹) - ((A s)⁻¹ * A s) * (A t)⁻¹ := by
            rw [Matrix.mul_nonsing_inv (A t) hdet_t, Matrix.nonsing_inv_mul (A s) hdet_s]
        _ = (A s)⁻¹ * (A t - A s) * (A t)⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = -((A s)⁻¹ * (A s - A t) * (A t)⁻¹) := by
            rw [← neg_sub (A s) (A t), Matrix.mul_neg, Matrix.neg_mul]
    simp only [slope_def_module, hdiff, smul_neg, Matrix.mul_smul, Matrix.smul_mul]
  exact hasDerivAt_iff_tendsto_slope.mpr (hlim.congr' heq.symm)

private lemma gram_Δp_mul_diagonal {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) :
    G.Δpᵀ * G.Δp * Matrix.diagonal (principalAngle p q) =
      Matrix.diagonal (principalAngle p q) := by
  ext i j; rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases h0 : principalAngle p q j = 0
  · by_cases hij : i = j
    · subst hij; simp [h0]
    · simp [hij, h0]
  · have hsin_pos : 0 < Real.sin (principalAngle p q j) :=
      Real.sin_pos_of_pos_of_lt_pi
        (lt_of_le_of_ne (principalAngle_nonneg p q j) (Ne.symm h0))
        ((principalAngle_le_pi_div_two p q j).trans_lt (by linarith [Real.pi_pos]))
    have hgs := congrFun (congrFun G.gram_sin i) j
    rw [Matrix.mul_apply] at hgs
    simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hgs
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte] at hgs ⊢
      rw [mul_right_cancel₀ hsin_pos.ne' (hgs.trans (one_mul _).symm), one_mul]
    · simp only [hij, ↓reduceIte] at hgs ⊢
      rw [mul_right_cancel₀ hsin_pos.ne' (hgs.trans (zero_mul _).symm), zero_mul]

private lemma secondDeriv_curve_val {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) (t₀ : ℝ) :
    let γ : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t ↦ (G.curve t).1
    let θ := principalAngle p q
    let γ' : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t ↦
      -(G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t * θ i))) +
        G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t * θ i))
    (∀ t : ℝ, HasDerivAt γ (γ' t) t) ∧
      HasDerivAt γ' (-(γ t₀ * Matrix.diagonal (fun i ↦ θ i ^ 2))) t₀ ∧
      (γ t₀)ᵀ * γ' t₀ = 0 := by
  intro γ θ γ'
  have h1 : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t ↦ G.hasDerivAt_curve t
  have h2 : HasDerivAt γ' (-(γ t₀ * Matrix.diagonal (fun i ↦ θ i ^ 2))) t₀ := by
    have hs : ∀ i : Fin r, HasDerivAt (fun t ↦ θ i * Real.sin (t * θ i))
        (θ i ^ 2 * Real.cos (t₀ * θ i)) t₀ := fun i ↦ by
      have harg : HasDerivAt (fun t ↦ t * θ i) (θ i) t₀ :=
        ((hasDerivAt_id' t₀).mul_const (θ i)).congr_deriv (one_mul _)
      exact (harg.sin.const_mul (θ i)).congr_deriv (by ring)
    have hc : ∀ i : Fin r, HasDerivAt (fun t ↦ θ i * Real.cos (t * θ i))
        (-(θ i ^ 2 * Real.sin (t₀ * θ i))) t₀ := fun i ↦ by
      have harg : HasDerivAt (fun t ↦ t * θ i) (θ i) t₀ :=
        ((hasDerivAt_id' t₀).mul_const (θ i)).congr_deriv (one_mul _)
      exact (harg.cos.const_mul (θ i)).congr_deriv (by ring)
    have hD1 : HasDerivAt (fun t ↦ Matrix.diagonal (fun i ↦ θ i * Real.sin (t * θ i)))
        (Matrix.diagonal (fun i ↦ θ i ^ 2 * Real.cos (t₀ * θ i))) t₀ := by
      refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa using hs i
      · simp [hij, hasDerivAt_const]
    have hD2 : HasDerivAt (fun t ↦ Matrix.diagonal (fun i ↦ θ i * Real.cos (t * θ i)))
        (Matrix.diagonal (fun i ↦ -(θ i ^ 2 * Real.sin (t₀ * θ i)))) t₀ := by
      refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa using hc i
      · simp [hij, hasDerivAt_const]
    have hL := (hasDerivAt_matrix_mul_local (hasDerivAt_const t₀ G.Xp.1) hD1).neg
    have hR := hasDerivAt_matrix_mul_local (hasDerivAt_const t₀ G.Δp) hD2
    refine (hL.fun_add hR).congr_deriv ?_
    simp only [Matrix.zero_mul, zero_add, γ, GeodesicAlignment.curve_val, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hgram_θ : G.Δpᵀ * G.Δp * Matrix.diagonal θ = Matrix.diagonal θ := gram_Δp_mul_diagonal G
  have hΔtX : G.Δpᵀ * G.Xp.1 = 0 := by
    rw [← Matrix.transpose_transpose G.Xp.1, ← Matrix.transpose_mul, G.tangent,
      Matrix.transpose_zero]
  have horth : (γ t₀)ᵀ * γ' t₀ = 0 := by
    dsimp only [γ, γ']
    rw [GeodesicAlignment.curve_val, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.diagonal_transpose,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg]
    have ht1 : -(Matrix.diagonal (fun i ↦ Real.cos (t₀ * θ i)) * G.Xp.1ᵀ *
        (G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t₀ * θ i)))) =
        -Matrix.diagonal (fun i ↦ Real.cos (t₀ * θ i) * (θ i * Real.sin (t₀ * θ i))) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.Xp.1ᵀ, G.Xp.2, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal]
    have ht2 : Matrix.diagonal (fun i ↦ Real.cos (t₀ * θ i)) * G.Xp.1ᵀ *
        (G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t₀ * θ i))) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.Xp.1ᵀ, G.tangent, Matrix.zero_mul,
        Matrix.mul_zero]
    have ht3 : -(Matrix.diagonal (fun i ↦ Real.sin (t₀ * θ i)) * G.Δpᵀ *
        (G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t₀ * θ i)))) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.Δpᵀ, hΔtX, Matrix.zero_mul,
        Matrix.mul_zero, neg_zero]
    have ht4 : Matrix.diagonal (fun i ↦ Real.sin (t₀ * θ i)) * G.Δpᵀ *
        (G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t₀ * θ i))) =
        Matrix.diagonal (fun i ↦ Real.sin (t₀ * θ i) * (θ i * Real.cos (t₀ * θ i))) := by
      have hdiag : Matrix.diagonal (fun i ↦ θ i * Real.cos (t₀ * θ i)) =
          Matrix.diagonal θ * Matrix.diagonal (fun i ↦ Real.cos (t₀ * θ i)) := by
        rw [Matrix.diagonal_mul_diagonal]
      rw [hdiag, Matrix.mul_assoc, ← Matrix.mul_assoc G.Δpᵀ, ← Matrix.mul_assoc (G.Δpᵀ * G.Δp),
        hgram_θ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    change -(Matrix.diagonal (fun i ↦ Real.cos (t₀ * θ i)) * G.Xp.1ᵀ *
          (G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t₀ * θ i)))) +
        Matrix.diagonal (fun i ↦ Real.cos (t₀ * θ i)) * G.Xp.1ᵀ *
          (G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t₀ * θ i))) +
      (-(Matrix.diagonal (fun i ↦ Real.sin (t₀ * θ i)) * G.Δpᵀ *
          (G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t₀ * θ i)))) +
        Matrix.diagonal (fun i ↦ Real.sin (t₀ * θ i)) * G.Δpᵀ *
          (G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t₀ * θ i)))) = 0
    rw [ht1, ht2, ht3, ht4]
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  exact ⟨h1, h2, horth⟩

private lemma secondDeriv_nonpos_of_max_on_Icc {h h₁ : ℝ → ℝ} {h₂ t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t ≤ 0) (hz : h t₀ = 0)
    (h1_near : ∀ᶠ t in nhds t₀, HasDerivAt h (h₁ t) t) (h2_at : HasDerivAt h₁ h₂ t₀) :
    h₁ t₀ = 0 ∧ h₂ ≤ 0 := by
  have hl : IsLocalMax h t₀ := by
    refine Filter.eventually_of_mem (Icc_mem_nhds ht₀.1 ht₀.2) fun t ht ↦ ?_
    rw [hz]; exact hmax t ht
  have hd0 : h₁ t₀ = 0 := by
    have hd := hl.deriv_eq_zero
    rw [← h1_near.self_of_nhds.deriv]
    exact hd
  refine ⟨hd0, ?_⟩
  by_contra hpos
  push Not at hpos
  have hslope : Filter.Tendsto (fun t ↦ (t - t₀)⁻¹ * (h₁ t - h₁ t₀))
      (nhdsWithin t₀ {t₀}ᶜ) (nhds h₂) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp h2_at
    refine hs.congr fun t ↦ ?_
    simp [slope_def_field, div_eq_inv_mul]
  have hpos_right : ∀ᶠ t in nhdsWithin t₀ (Set.Ioi t₀), 0 < h₁ t := by
    have hlt : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, 0 < (t - t₀)⁻¹ * (h₁ t - h₁ t₀) :=
      hslope (Ioi_mem_nhds hpos)
    have hmono : nhdsWithin t₀ (Set.Ioi t₀) ≤ nhdsWithin t₀ {t₀}ᶜ :=
      nhdsWithin_mono t₀ fun t ht ↦ ne_of_gt ht
    filter_upwards [hlt.filter_mono hmono, self_mem_nhdsWithin] with t ht ht_gt
    have hdiff : 0 < t - t₀ := sub_pos.mpr ht_gt
    have hmul : 0 < h₁ t - h₁ t₀ := by
      have hprod := mul_pos hdiff ht
      have heq : (t - t₀) * ((t - t₀)⁻¹ * (h₁ t - h₁ t₀)) = h₁ t - h₁ t₀ := by
        rw [← mul_assoc, mul_inv_cancel₀ hdiff.ne', one_mul]
      linarith
    linarith [hd0]
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhds_iff.mp
    (h1_near.and (Icc_mem_nhds ht₀.1 ht₀.2))
  obtain ⟨δ', hδ', hδ'_prop⟩ := Metric.mem_nhdsWithin_iff.mp hpos_right
  let ε : ℝ := min (δ / 2) (δ' / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos hδ')
  let t₁ : ℝ := t₀ + ε
  have ht₁_gt : t₀ < t₁ := by linarith
  have hball_sub : ∀ c ∈ Set.Icc t₀ t₁, c ∈ Metric.ball t₀ δ := fun c hc ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc.1)]
    have hc1 : c - t₀ ≤ ε := by linarith [hc.2]
    have hε_lt : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    exact hc1.trans_lt hε_lt
  have hmvt := exists_hasDerivAt_eq_slope h h₁ ht₁_gt
    (fun c hc ↦ (hδ_prop (hball_sub c hc)).1.continuousAt.continuousWithinAt)
    (fun c hc ↦ (hδ_prop (hball_sub c ⟨hc.1.le, hc.2.le⟩)).1)
  obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
  have hc_Ioi : c ∈ Metric.ball t₀ δ' ∩ Set.Ioi t₀ := by
    refine ⟨?_, hc_mem.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    have hc1 : c - t₀ < ε := by linarith [hc_mem.2]
    have hε_le : ε < δ' := (min_le_right _ _).trans_lt (half_lt_self hδ')
    exact hc1.trans hε_le
  have hc_pos : 0 < h₁ c := hδ'_prop hc_Ioi
  have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := (hδ_prop (hball_sub t₁ ⟨ht₁_gt.le, le_rfl⟩)).2
  have ht₁_le : h t₁ ≤ 0 := hmax t₁ ht₁_mem
  have hneg : (h t₁ - h t₀) / (t₁ - t₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hz, ht₁_le]) (sub_nonneg.mpr ht₁_gt.le)
  linarith [hc_eq, hc_pos, hneg]

end CalculusAndODE

/-! ### 2. Affine Chart ODE and Interior Maximum Contradiction -/

section ChartMaximumContradiction

private lemma spectralNorm_mul_orthogonal {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    Matrix.spectralNorm (Pᵀ * M * Q) = Matrix.spectralNorm M := by
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hP
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hP
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
  have hmul_lin : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) (Y : Matrix (Fin b) (Fin c) ℝ)
      (v : EuclideanSpace ℝ (Fin c)),
      (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) := by
    intro a b c X Y v; ext i
    change ((X * Y) *ᵥ v.ofLp) i = (X *ᵥ (Y *ᵥ v.ofLp)) i
    rw [Matrix.mulVec_mulVec]
  have heq : ∀ v : EuclideanSpace ℝ (Fin r),
      ‖(Pᵀ * M * Q).toEuclideanLin v‖ = ‖M.toEuclideanLin (Q.toEuclideanLin v)‖ := fun v ↦ by
    rw [Matrix.mul_assoc, hmul_lin, hmul_lin]
    exact norm_toEuclideanLin_of_isOrthonormalCols hPPt _
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg M)]
    intro v
    rw [heq v]
    calc ‖M.toEuclideanLin (Q.toEuclideanLin v)‖
        ≤ Matrix.spectralNorm M * ‖Q.toEuclideanLin v‖ :=
          Matrix.norm_toEuclideanLin_le_spectralNorm M _
      _ = Matrix.spectralNorm M * ‖v‖ := by
          rw [norm_toEuclideanLin_of_isOrthonormalCols hQtQ v]
  · rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg (Pᵀ * M * Q))]
    intro v
    let w := Qᵀ.toEuclideanLin v
    have hQw : Q.toEuclideanLin w = v := by
      rw [← hmul_lin, hQQt]; simp [Matrix.toEuclideanLin]
    have hw_norm : ‖w‖ = ‖v‖ := norm_toEuclideanLin_of_isOrthonormalCols hQQt v
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (Pᵀ * M * Q) w
    rw [heq w, hQw, hw_norm] at hle
    exact hle

private lemma affineChart_term_nonneg {lam1 c : ℝ} (hlam1_pos : 0 < lam1)
    (hlam1_lt_one : lam1 < 1) (hc_nonneg : 0 ≤ c) (hc_lt : c < lam1) (a b : ℝ) :
    let wk : ℝ := (c * b + lam1 * a) / (lam1 ^ 2 - c ^ 2)
    let val : ℝ := (b + c * wk) ^ 2 + 2 * lam1 * a * wk - lam1 ^ 2 * wk ^ 2 +
      2 * lam1 * (c / (1 + c ^ 2)) * a * b
    0 ≤ val ∧ (val = 0 → b = 0) := by
  intro wk val
  have hden1 : 0 < lam1 ^ 2 - c ^ 2 := by
    have hs : c ^ 2 < lam1 ^ 2 := sq_lt_sq' (by linarith) hc_lt
    linarith
  have hden2 : 0 < 1 + c ^ 2 := by positivity
  have hA_val : val = (lam1 ^ 2 / (lam1 ^ 2 - c ^ 2)) * (a ^ 2 + b ^ 2) +
      (2 * lam1 * c * (1 + lam1 ^ 2) / ((lam1 ^ 2 - c ^ 2) * (1 + c ^ 2))) * (a * b) := by
    dsimp only [val, wk]
    field_simp [hden1.ne', hden2.ne']
    ring
  have hdiff_pos : 0 < (lam1 * (lam1 - c) * (1 - lam1 * c)) /
      ((lam1 ^ 2 - c ^ 2) * (1 + c ^ 2)) := by
    have h1 : 0 < lam1 - c := sub_pos.mpr hc_lt
    have hlc : lam1 * c < 1 := by
      have h1c : lam1 * c ≤ lam1 * lam1 := mul_le_mul_of_nonneg_left hc_lt.le hlam1_pos.le
      have hll : lam1 * lam1 < 1 := by nlinarith
      linarith
    have h2 : 0 < 1 - lam1 * c := sub_pos.mpr hlc
    exact div_pos (mul_pos (mul_pos hlam1_pos h1) h2) (mul_pos hden1 hden2)
  have hquad : ((lam1 * (lam1 - c) * (1 - lam1 * c)) / ((lam1 ^ 2 - c ^ 2) * (1 + c ^ 2))) *
      (a ^ 2 + b ^ 2) ≤ val := by
    rw [hA_val]
    have hid :
        (lam1 ^ 2 / (lam1 ^ 2 - c ^ 2)) * (a ^ 2 + b ^ 2) +
          (2 * lam1 * c * (1 + lam1 ^ 2) / ((lam1 ^ 2 - c ^ 2) * (1 + c ^ 2))) * (a * b) -
        ((lam1 * (lam1 - c) * (1 - lam1 * c)) / ((lam1 ^ 2 - c ^ 2) * (1 + c ^ 2))) *
          (a ^ 2 + b ^ 2) =
        (lam1 * c * (1 + lam1 ^ 2) / ((lam1 ^ 2 - c ^ 2) * (1 + c ^ 2))) * (a + b) ^ 2 := by
      field_simp [hden1.ne', hden2.ne']
      ring
    have hrhs : 0 ≤ (lam1 * c * (1 + lam1 ^ 2) / ((lam1 ^ 2 - c ^ 2) * (1 + c ^ 2))) *
        (a + b) ^ 2 := by
      have hc1 : 0 ≤ lam1 * c * (1 + lam1 ^ 2) / ((lam1 ^ 2 - c ^ 2) * (1 + c ^ 2)) :=
        div_nonneg (mul_nonneg (mul_nonneg hlam1_pos.le hc_nonneg) (by positivity))
          (mul_pos hden1 hden2).le
      exact mul_nonneg hc1 (sq_nonneg _)
    linarith
  refine ⟨(mul_nonneg hdiff_pos.le (by positivity)).trans hquad, fun h0 ↦ ?_⟩
  have hle0 : ((lam1 * (lam1 - c) * (1 - lam1 * c)) / ((lam1 ^ 2 - c ^ 2) * (1 + c ^ 2))) *
      (a ^ 2 + b ^ 2) ≤ 0 := hquad.trans_eq h0
  have hab0 : a ^ 2 + b ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle0 hdiff_pos) (by positivity)
  have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  exact sq_eq_zero_iff.mp hb2

private lemma mul_toEuclideanLin_local {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) (v : EuclideanSpace ℝ (Fin c)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_transpose_local {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (v : EuclideanSpace ℝ (Fin b)) (w : EuclideanSpace ℝ (Fin a)) :
    ⟪A.toEuclideanLin v, w⟫_ℝ = ⟪v, Aᵀ.toEuclideanLin w⟫_ℝ := by
  have h : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [h, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma affineChart_contradiction_from_null_col0 {m r : ℕ} (hr : 0 < r) (hm : r < m)
    {u p q : GrassmannQuot m r} {φ ψ : ℝ} (hφ0 : 0 ≤ φ) (hφψ : φ < ψ) (hψ : ψ < Real.pi / 4)
    (hp : p ∈ geodesicBall u φ) (G : GeodesicAlignment p q) {t₀ : ℝ}
    (U : StiefelElem m r) (hu : ⟦U⟧ = u) (Ucompl : StiefelElem m (m - r))
    (hUV : U.1ᵀ * Ucompl.1 = 0)
    {D : Matrix.FullSVD (m - r) r} {A : Matrix (Fin r) (Fin r) ℝ}
    {A' : Matrix (Fin r) (Fin r) ℝ} {T : Matrix (Fin (m - r)) (Fin r) ℝ}
    {T₁ : Matrix (Fin (m - r)) (Fin r) ℝ} {M₁ : Matrix (Fin (m - r)) (Fin r) ℝ}
    (hDU_orth : D.Uᵀ * D.U = 1) (hDV_orth : D.Vᵀ * D.V = 1)
    (hD : D.IsFullSVD T) (hA_det0 : IsUnit A.det)
    (hγ_W : (G.curve t₀).1 = (U.1 + Ucompl.1 * T) * A)
    (hγ'_W : -(G.Xp.1 * Matrix.diagonal
        (fun i ↦ principalAngle p q i * Real.sin (t₀ * principalAngle p q i))) +
      G.Δp * Matrix.diagonal
        (fun i ↦ principalAngle p q i * Real.cos (t₀ * principalAngle p q i)) =
      (Ucompl.1 * T₁) * A + (U.1 + Ucompl.1 * T) * A')
    (hA'inv : A' * A⁻¹ = -(1 + Tᵀ * T)⁻¹ * (Tᵀ * T₁))
    (hT₁_eq : T₁ = D.U * M₁ * D.Vᵀ) (hlam1_pos : 0 < Real.tan ψ)
    (hDs0 : D.s ⟨0, Nat.lt_min.mpr ⟨Nat.sub_pos_of_lt hm, hr⟩⟩ = Real.tan ψ)
    (hM₁_col0 : ∀ i : Fin (m - r), M₁ i ⟨0, hr⟩ = 0) : False := by
  let θ := principalAngle p q
  let γ : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t ↦ (G.curve t).1
  let γ'0 : Matrix (Fin m) (Fin r) ℝ :=
    -(G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t₀ * θ i))) +
      G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t₀ * θ i))
  let lam1 := Real.tan ψ
  let i0m : Fin (m - r) := ⟨0, Nat.sub_pos_of_lt hm⟩
  let j0r : Fin r := ⟨0, hr⟩
  let v₁ : EuclideanSpace ℝ (Fin r) := D.V.toEuclideanLin (EuclideanSpace.single j0r 1)
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_toEuclideanLin_of_isOrthonormalCols hDV_orth]
    have hsing : ‖(EuclideanSpace.single j0r (1 : ℝ) : EuclideanSpace ℝ (Fin r))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg (EuclideanSpace.single j0r (1 : ℝ) : EuclideanSpace ℝ (Fin r))]
  have hT₁_v1 : T₁ *ᵥ v₁.ofLp = 0 := by
    have hVtv : D.Vᵀ *ᵥ v₁.ofLp =
        (EuclideanSpace.single j0r (1 : ℝ) : EuclideanSpace ℝ (Fin r)).ofLp := by
      change D.Vᵀ *ᵥ (D.V *ᵥ (EuclideanSpace.single j0r (1 : ℝ) : EuclideanSpace ℝ (Fin r)).ofLp) =
        (EuclideanSpace.single j0r (1 : ℝ) : EuclideanSpace ℝ (Fin r)).ofLp
      rw [Matrix.mulVec_mulVec, hDV_orth, Matrix.one_mulVec]
    have hMe :
        M₁ *ᵥ (EuclideanSpace.single j0r (1 : ℝ) : EuclideanSpace ℝ (Fin r)).ofLp = 0 := by
      ext i; simp only [Matrix.mulVec, dotProduct, PiLp.single_apply, Pi.zero_apply]
      rw [Finset.sum_eq_single j0r]
      · dsimp only [j0r]; simp [hM₁_col0 i]
      · intro j _ hj; simp [hj]
      · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    calc T₁ *ᵥ v₁.ofLp = (D.U * M₁ * D.Vᵀ) *ᵥ v₁.ofLp := by rw [hT₁_eq]
      _ = D.U *ᵥ (M₁ *ᵥ (D.Vᵀ *ᵥ v₁.ofLp)) := by simp only [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hVtv, hMe, Matrix.mulVec_zero]
  have hA'v1 : (A' * A⁻¹) *ᵥ v₁.ofLp = 0 := by
    rw [hA'inv]
    calc (-(1 + Tᵀ * T)⁻¹ * (Tᵀ * T₁)) *ᵥ v₁.ofLp
        = -(1 + Tᵀ * T)⁻¹ *ᵥ (Tᵀ *ᵥ (T₁ *ᵥ v₁.ofLp)) := by simp only [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hT₁_v1, Matrix.mulVec_zero, Matrix.mulVec_zero]
  let ξ : EuclideanSpace ℝ (Fin r) := A⁻¹.toEuclideanLin v₁
  have hAξ : A *ᵥ ξ.ofLp = v₁.ofLp := by
    change (A *ᵥ (A⁻¹ *ᵥ v₁.ofLp)) = v₁.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_det0, Matrix.one_mulVec]
  have hγ'_ξ : γ'0 *ᵥ ξ.ofLp = 0 := by
    dsimp only [γ'0, θ]
    rw [hγ'_W, Matrix.add_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hAξ, hT₁_v1, Matrix.mulVec_zero, zero_add]
    have hA'ξ : A' *ᵥ ξ.ofLp = 0 := by
      change (A' *ᵥ (A⁻¹ *ᵥ v₁.ofLp)) = 0; rw [Matrix.mulVec_mulVec]; exact hA'v1
    rw [← Matrix.mulVec_mulVec, hA'ξ, Matrix.mulVec_zero]
  have hγ'tγ' : γ'0ᵀ * γ'0 = Matrix.diagonal (fun i ↦ θ i ^ 2) := by
    have hgram_θ : G.Δpᵀ * G.Δp * Matrix.diagonal θ = Matrix.diagonal θ := gram_Δp_mul_diagonal G
    have hΔtX : G.Δpᵀ * G.Xp.1 = 0 := by
      rw [← Matrix.transpose_transpose G.Xp.1, ← Matrix.transpose_mul, G.tangent,
        Matrix.transpose_zero]
    let DA := Matrix.diagonal (fun i ↦ θ i * Real.sin (t₀ * θ i))
    let DB := Matrix.diagonal (fun i ↦ θ i * Real.cos (t₀ * θ i))
    have hΔDB : G.Δpᵀ * G.Δp * DB = DB := by
      have hDB : DB = Matrix.diagonal θ * Matrix.diagonal (fun i ↦ Real.cos (t₀ * θ i)) := by
        rw [Matrix.diagonal_mul_diagonal]
      rw [hDB, ← Matrix.mul_assoc, hgram_θ]
    calc γ'0ᵀ * γ'0
        = (-(G.Xp.1 * DA) + G.Δp * DB)ᵀ * (-(G.Xp.1 * DA) + G.Δp * DB) := rfl
      _ = DA * (G.Xp.1ᵀ * G.Xp.1) * DA - DA * (G.Xp.1ᵀ * G.Δp) * DB -
            DB * (G.Δpᵀ * G.Xp.1) * DA + DB * (G.Δpᵀ * G.Δp * DB) := by
          simp only [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul,
            Matrix.diagonal_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
            Matrix.mul_neg, Matrix.mul_assoc, DA, DB]; abel
      _ = DA * DA + DB * DB := by
          simp only [G.Xp.2, G.tangent, hΔtX, hΔDB, Matrix.mul_one, Matrix.mul_zero,
            Matrix.zero_mul, sub_zero]
      _ = Matrix.diagonal (fun i ↦ θ i ^ 2) := by
          dsimp only [DA, DB]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
            have hsc := Real.sin_sq_add_cos_sq (t₀ * θ i); nlinarith
          · simp [hij]
  have hθξ_zero : ∀ j : Fin r, θ j * ξ.ofLp j = 0 := by
    have hdot : dotProduct ξ.ofLp ((γ'0ᵀ * γ'0) *ᵥ ξ.ofLp) = 0 := by
      rw [← Matrix.mulVec_mulVec, hγ'_ξ, Matrix.mulVec_zero, dotProduct_zero]
    rw [hγ'tγ'] at hdot
    have hsum_sq : ∑ j : Fin r, (θ j * ξ.ofLp j) ^ 2 = 0 := by
      simpa [dotProduct, Matrix.mulVec_diagonal, pow_two, mul_assoc, mul_left_comm] using hdot
    intro j; exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_sq j (Finset.mem_univ j))
  have hXp_ξ : G.Xp.1 *ᵥ ξ.ofLp = γ t₀ *ᵥ ξ.ofLp := by
    ext i; dsimp only [γ]; rw [GeodesicAlignment.curve_val, Matrix.add_mulVec, Pi.add_apply]
    have h1 : (G.Xp.1 *ᵥ ξ.ofLp) i =
        ((G.Xp.1 * Matrix.diagonal (fun j ↦ Real.cos (t₀ * θ j))) *ᵥ ξ.ofLp) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hθj : θ j = 0
      · simp [hθj]
      · simp [(mul_eq_zero.mp (hθξ_zero j)).resolve_left hθj]
    have h2 : ((G.Δp * Matrix.diagonal (fun j ↦ Real.sin (t₀ * θ j))) *ᵥ ξ.ofLp) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hθj : θ j = 0
      · simp [hθj]
      · simp [(mul_eq_zero.mp (hθξ_zero j)).resolve_left hθj]
    rw [← h1, h2, add_zero]
  let x : EuclideanSpace ℝ (Fin m) := G.Xp.1.toEuclideanLin ξ
  have hx_mem : x ∈ (colSubspace G.Xp).submodule := ⟨ξ, rfl⟩
  have hx_eq : x = U.1.toEuclideanLin v₁ + Ucompl.1.toEuclideanLin (T.toEuclideanLin v₁) := by
    ext i
    have hγx : (G.Xp.1 *ᵥ ξ.ofLp) i = ((U.1 + Ucompl.1 * T) *ᵥ v₁.ofLp) i := by
      rw [hXp_ξ]; dsimp only [γ]; rw [hγ_W, ← Matrix.mulVec_mulVec, hAξ]
    simpa [x, Matrix.toEuclideanLin, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] using hγx
  have hTv1_norm : ‖T.toEuclideanLin v₁‖ = lam1 := by
    have hT_eq : T = D.U * D.sigmaMatrix * D.Vᵀ := by rw [hD.2.2.2.2, D.eval_def]
    have hVtv : D.Vᵀ.toEuclideanLin v₁ = EuclideanSpace.single j0r 1 := by
      rw [← mul_toEuclideanLin_local, hDV_orth]; simp [Matrix.toEuclideanLin]
    have hMv : D.sigmaMatrix.toEuclideanLin (EuclideanSpace.single j0r 1) =
        lam1 • EuclideanSpace.single i0m 1 := by
      ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.FullSVD.sigmaMatrix_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      rw [Finset.sum_eq_single j0r]
      · by_cases hi : i = i0m
        · subst hi; simp [i0m, j0r, hDs0, lam1]
        · have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
          simp [i0m, j0r, hi0, hi]
      · intro j _ hj; simp [hj]
      · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    rw [hT_eq, Matrix.mul_assoc, mul_toEuclideanLin_local, mul_toEuclideanLin_local, hVtv, hMv,
      map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hlam1_pos,
      norm_toEuclideanLin_of_isOrthonormalCols hDU_orth]
    have hsing : ‖(EuclideanSpace.single i0m (1 : ℝ) : EuclideanSpace ℝ (Fin (m - r)))‖ ^ 2 = 1 :=
      by rw [EuclideanSpace.norm_sq_eq]; simp
    have h1 : ‖(EuclideanSpace.single i0m (1 : ℝ) : EuclideanSpace ℝ (Fin (m - r)))‖ = 1 := by
      nlinarith [norm_nonneg (EuclideanSpace.single i0m (1 : ℝ) : EuclideanSpace ℝ (Fin (m - r)))]
    rw [h1, mul_one]
  have hx_norm_sq : ‖x‖ ^ 2 = 1 + lam1 ^ 2 := by
    have horth : ⟪U.1.toEuclideanLin v₁, Ucompl.1.toEuclideanLin (T.toEuclideanLin v₁)⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_transpose_local U.1 _ _,
        ← mul_toEuclideanLin_local U.1ᵀ Ucompl.1, hUV]
      simp [Matrix.toEuclideanLin]
    rw [hx_eq, norm_add_sq_real, horth, mul_zero, add_zero,
      norm_toEuclideanLin_of_isOrthonormalCols U.2,
      norm_toEuclideanLin_of_isOrthonormalCols Ucompl.2, hv₁_norm, hTv1_norm, one_pow]
  have hUtx_norm : ‖U.1ᵀ.toEuclideanLin x‖ = 1 := by
    have h1 : U.1ᵀ.toEuclideanLin x = v₁ := by
      rw [hx_eq, map_add, ← mul_toEuclideanLin_local U.1ᵀ U.1,
        ← mul_toEuclideanLin_local U.1ᵀ Ucompl.1, U.2, hUV]
      simp [Matrix.toEuclideanLin]
    rw [h1, hv₁_norm]
  have hp_mem : (⟦G.Xp⟧ : GrassmannQuot m r) ∈ geodesicBall ⟦U⟧ φ := by rwa [G.mk_Xp, hu]
  have hvar := (mem_geodesicBall_iff_forall_colSubspace G.Xp U hφ0
    (by linarith [hφψ, hψ, Real.pi_pos])).mp hp_mem x hx_mem
  rw [hUtx_norm] at hvar
  have hcos_sq : Real.cos φ ^ 2 * (1 + lam1 ^ 2) ≤ 1 := by
    have hcos_nonneg : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [hφψ, hψ, Real.pi_pos]⟩
    have hsq := (sq_le_sq₀ (mul_nonneg hcos_nonneg (norm_nonneg x)) zero_le_one).mpr hvar
    rw [mul_pow, hx_norm_sq, one_pow] at hsq; exact hsq
  have hcos_psi_pos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ0, hφψ, Real.pi_pos], hψ.trans (by linarith [Real.pi_pos])⟩
  have htan_id : 1 + lam1 ^ 2 = (Real.cos ψ)⁻¹ ^ 2 := by
    dsimp only [lam1]; rw [Real.tan_eq_sin_div_cos]
    have hsc := Real.sin_sq_add_cos_sq ψ; field_simp [hcos_psi_pos.ne']; linarith
  rw [htan_id] at hcos_sq
  have hcos_le_sq : Real.cos φ ^ 2 ≤ Real.cos ψ ^ 2 := by
    have h2 : 0 < Real.cos ψ ^ 2 := sq_pos_of_pos hcos_psi_pos
    have h3 : Real.cos φ ^ 2 / Real.cos ψ ^ 2 ≤ 1 := by
      simpa [div_eq_mul_inv, inv_pow] using hcos_sq
    exact (div_le_one h2).mp h3
  have hcos_φ_nonneg : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [hφψ, hψ, Real.pi_pos]⟩
  have hcos_le : Real.cos φ ≤ Real.cos ψ := (sq_le_sq₀ hcos_φ_nonneg hcos_psi_pos.le).mp hcos_le_sq
  have hlt_cos : Real.cos ψ < Real.cos φ :=
    Real.strictAntiOn_cos ⟨hφ0, (hφψ.trans hψ).le.trans (by linarith [Real.pi_pos])⟩
      ⟨(hφ0.trans hφψ.le), hψ.le.trans (by linarith [Real.pi_pos])⟩ hφψ
  linarith

private lemma affineChart_M₁_col0_eq_zero {m r : ℕ} (hr : 0 < r) (hm : r < m)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) {lam1 : ℝ} (hlam1_pos : 0 < lam1)
    (hlam1_lt_one : lam1 < 1) (D : Matrix.FullSVD (m - r) r) (hD_nonneg : ∀ k, 0 ≤ D.s k)
    (hD_anti : Antitone D.s)
    (hDs0 : D.s ⟨0, Nat.lt_min.mpr ⟨Nat.sub_pos_of_lt hm, hr⟩⟩ = lam1)
    (M M₁ : ℝ → Matrix (Fin (m - r)) (Fin r) ℝ) (M₂ : Matrix (Fin (m - r)) (Fin r) ℝ)
    (hM_d_near : ∀ᶠ t in nhds t₀, HasDerivAt M (M₁ t) t) (hM₁_d : HasDerivAt M₁ M₂ t₀)
    (hM0 : M t₀ = D.sigmaMatrix)
    (hM_norm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.spectralNorm (M t) ≤ lam1)
    (hM₂_00 : M₂ ⟨0, Nat.sub_pos_of_lt hm⟩ ⟨0, hr⟩ =
      2 * ∑ k : Fin (min (m - r) r), (D.s k / (1 + D.s k ^ 2)) *
        M₁ t₀ ⟨0, Nat.sub_pos_of_lt hm⟩ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ *
        M₁ t₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩ ⟨0, hr⟩) :
    ∀ i : Fin (m - r), M₁ t₀ i ⟨0, hr⟩ = 0 := by
  have hmnr_pos : 0 < min (m - r) r := Nat.lt_min.mpr ⟨Nat.sub_pos_of_lt hm, hr⟩
  let i0m : Fin (m - r) := ⟨0, Nat.sub_pos_of_lt hm⟩
  let j0r : Fin r := ⟨0, hr⟩
  have hM_mul_e : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin r)) (u₀ : EuclideanSpace ℝ (Fin (m - r))),
      ⟪u₀, (M t).toEuclideanLin v⟫_ℝ ≤ ‖u₀‖ * Matrix.spectralNorm (M t) * ‖v‖ := fun t v u₀ ↦ by
    calc ⟪u₀, (M t).toEuclideanLin v⟫_ℝ
        ≤ ‖u₀‖ * ‖(M t).toEuclideanLin v‖ := real_inner_le_norm _ _
      _ ≤ ‖u₀‖ * (Matrix.spectralNorm (M t) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm (M t) v)
            (norm_nonneg u₀)
      _ = ‖u₀‖ * Matrix.spectralNorm (M t) * ‖v‖ := by ring
  have hM₁_00 : M₁ t₀ i0m j0r = 0 := by
    let h₀ : ℝ → ℝ := fun t ↦ M t i0m j0r - lam1
    have hd_near : ∀ᶠ t in nhds t₀, HasDerivAt h₀ (M₁ t i0m j0r) t :=
      hM_d_near.mono fun t ht ↦ ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp ht) i0m)) j0r).sub_const lam1
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, h₀ t ≤ 0 := fun t ht ↦ by
      let v : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single j0r 1
      let u₀ : EuclideanSpace ℝ (Fin (m - r)) := EuclideanSpace.single i0m 1
      have huv : ⟪u₀, (M t).toEuclideanLin v⟫_ℝ = M t i0m j0r := by
        simp [u₀, v, PiLp.inner_apply, PiLp.single_apply, Matrix.toEuclideanLin, Matrix.mulVec,
          dotProduct, Pi.single_apply]
      have h1 := hM_mul_e t v u₀
      rw [huv, show ‖u₀‖ = 1 by simp [u₀], show ‖v‖ = 1 by simp [v], one_mul, mul_one] at h1
      linarith [hM_norm_le t ht]
    have hz : h₀ t₀ = 0 := by
      simp [h₀, hM0, Matrix.FullSVD.sigmaMatrix_apply, i0m, j0r, hDs0]
    have hl : IsLocalMax h₀ t₀ :=
      Filter.eventually_of_mem (Icc_mem_nhds ht₀.1 ht₀.2) fun t ht ↦ by rw [hz]; exact hle t ht
    have hd0 := hl.deriv_eq_zero
    rw [← hd_near.self_of_nhds.deriv]; exact hd0
  have hM₁_skew : ∀ k : Fin (min (m - r) r), D.s k = lam1 →
      M₁ t₀ i0m ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ +
        M₁ t₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩ j0r = 0 := fun k hk ↦ by
    by_cases hk0 : k.1 = 0
    · have hik : (⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩ : Fin (m - r)) = i0m :=
        Fin.ext hk0
      have hjk : (⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ : Fin r) = j0r := Fin.ext hk0
      rw [hik, hjk, hM₁_00, add_zero]
    let kr : Fin r := ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩
    let km : Fin (m - r) := ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩
    have hkr_ne : kr ≠ j0r := fun h ↦ hk0 (congrArg Fin.val h)
    have hkm_ne : km ≠ i0m := fun h ↦ hk0 (congrArg Fin.val h)
    let eval_pair : ℝ → ℝ → ℝ := fun sg t ↦
      M t i0m j0r + sg * M t i0m kr + sg * M t km j0r + M t km kr
    have hpair_deriv : ∀ sg : ℝ, ∀ᶠ t in nhds t₀, HasDerivAt (eval_pair sg)
        (M₁ t i0m j0r + sg * M₁ t i0m kr + sg * M₁ t km j0r + M₁ t km kr) t :=
      fun sg ↦ hM_d_near.mono fun t ht ↦ by
        have d00 := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp ht) i0m)) j0r
        have d0k := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp ht) i0m)) kr
        have dk0 := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp ht) km)) j0r
        have dkk := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp ht) km)) kr
        exact ((d00.fun_add (d0k.const_mul sg)).fun_add (dk0.const_mul sg)).fun_add dkk
    have hpair_zero : ∀ sg : ℝ, sg = 1 ∨ sg = -1 →
        M₁ t₀ i0m j0r + sg * M₁ t₀ i0m kr + sg * M₁ t₀ km j0r + M₁ t₀ km kr = 0 := by
      intro sg hsg
      let v : EuclideanSpace ℝ (Fin r) :=
        EuclideanSpace.single j0r 1 + sg • EuclideanSpace.single kr 1
      let u₀ : EuclideanSpace ℝ (Fin (m - r)) :=
        EuclideanSpace.single i0m 1 + sg • EuclideanSpace.single km 1
      have hsg2 : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
      have hvn : ‖v‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq]
        have hjk : ⟪(EuclideanSpace.single j0r (1 : ℝ) : EuclideanSpace ℝ (Fin r)),
            EuclideanSpace.single kr 1⟫_ℝ = 0 := by
          simp [PiLp.inner_apply, PiLp.single_apply, hkr_ne.symm]
        have hkj : ⟪(EuclideanSpace.single kr (1 : ℝ) : EuclideanSpace ℝ (Fin r)),
            EuclideanSpace.single j0r 1⟫_ℝ = 0 := by rw [real_inner_comm]; exact hjk
        simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, hjk, hkj, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one,
          mul_zero, add_zero, zero_add]
        rcases hsg with rfl | rfl <;> norm_num
      have hun : ‖u₀‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq]
        have hik : ⟪(EuclideanSpace.single i0m (1 : ℝ) : EuclideanSpace ℝ (Fin (m - r))),
            EuclideanSpace.single km 1⟫_ℝ = 0 := by
          simp [PiLp.inner_apply, PiLp.single_apply, hkm_ne.symm]
        have hki : ⟪(EuclideanSpace.single km (1 : ℝ) : EuclideanSpace ℝ (Fin (m - r))),
            EuclideanSpace.single i0m 1⟫_ℝ = 0 := by rw [real_inner_comm]; exact hik
        simp only [u₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, hik, hki, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one,
          mul_zero, add_zero, zero_add]
        rcases hsg with rfl | rfl <;> norm_num
      have hnorm_prod : ‖u₀‖ * ‖v‖ = 2 := by
        have hsq : (‖u₀‖ * ‖v‖) ^ 2 = (2 : ℝ) ^ 2 := by rw [mul_pow, hun, hvn]; norm_num
        exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg u₀) (norm_nonneg v)) two_pos.le).mp hsq
      have hinner_eq : ∀ t : ℝ, ⟪u₀, (M t).toEuclideanLin v⟫_ℝ = eval_pair sg t := fun t ↦ by
        simp only [eval_pair, u₀, v, map_add, map_smul, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, conj_trivial]
        have heval : ∀ (a : Fin (m - r)) (b : Fin r),
            ⟪(EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin (m - r))),
              (M t).toEuclideanLin (EuclideanSpace.single b 1)⟫_ℝ = M t a b := fun a b ↦ by
          simp [PiLp.inner_apply, PiLp.single_apply, Matrix.toEuclideanLin, Matrix.mulVec,
            dotProduct, Pi.single_apply]
        rw [heval i0m j0r, heval i0m kr, heval km j0r, heval km kr]
        calc M t i0m j0r + sg * M t km j0r + sg * (M t i0m kr + sg * M t km kr)
            = M t i0m j0r + sg * M t i0m kr + sg * M t km j0r + sg ^ 2 * M t km kr := by ring
          _ = M t i0m j0r + sg * M t i0m kr + sg * M t km j0r + M t km kr := by rw [hsg2, one_mul]
      have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, eval_pair sg t - 2 * lam1 ≤ 0 := fun t ht ↦ by
        rw [← hinner_eq t]
        have h1 := hM_mul_e t v u₀
        have h2 : ‖u₀‖ * Matrix.spectralNorm (M t) * ‖v‖ ≤ ‖u₀‖ * lam1 * ‖v‖ := by
          have := hM_norm_le t ht
          have hnn : 0 ≤ ‖u₀‖ * ‖v‖ := mul_nonneg (norm_nonneg u₀) (norm_nonneg v)
          nlinarith [norm_nonneg u₀, norm_nonneg v]
        have h3 : ‖u₀‖ * lam1 * ‖v‖ = 2 * lam1 := by
          calc ‖u₀‖ * lam1 * ‖v‖ = (‖u₀‖ * ‖v‖) * lam1 := by ring
            _ = 2 * lam1 := by rw [hnorm_prod]
        linarith
      have hz : eval_pair sg t₀ - 2 * lam1 = 0 := by
        simp only [eval_pair, hM0, Matrix.FullSVD.sigmaMatrix_apply, i0m, j0r, km, kr]
        simp [hk0, Ne.symm hk0, hDs0, hk]; ring
      have hl : IsLocalMax (fun t ↦ eval_pair sg t - 2 * lam1) t₀ :=
        Filter.eventually_of_mem (Icc_mem_nhds ht₀.1 ht₀.2) fun t ht ↦ by
          change eval_pair sg t - 2 * lam1 ≤ eval_pair sg t₀ - 2 * lam1
          rw [hz]; exact hle t ht
      have hd0 := hl.deriv_eq_zero
      have hd_near := (hpair_deriv sg).self_of_nhds.sub_const (2 * lam1)
      rw [← hd_near.deriv]; exact hd0
    have hp1 := hpair_zero 1 (Or.inl rfl)
    have hm1 := hpair_zero (-1) (Or.inr rfl)
    linarith
  let w : Fin r → ℝ := fun j ↦
    if hj0 : j = j0r then 0
    else if hjmr : j.1 < m - r then
      let k : Fin (min (m - r) r) := ⟨j.1, Nat.lt_min.mpr ⟨hjmr, j.2⟩⟩
      if D.s k = lam1 then 0
      else (D.s k * M₁ t₀ ⟨j.1, hjmr⟩ j0r + lam1 * M₁ t₀ i0m j) / (lam1 ^ 2 - D.s k ^ 2)
    else M₁ t₀ i0m j / lam1
  have hw0 : w j0r = 0 := by simp [w]
  let v : ℝ → Fin r → ℝ := fun t j ↦ (if j = j0r then 1 else 0) + (t - t₀) * w j
  let q : ℝ → Fin (m - r) → ℝ := fun t i ↦ ∑ j : Fin r, M t i j * v t j
  let q₁ : ℝ → Fin (m - r) → ℝ := fun t i ↦ ∑ j : Fin r, (M₁ t i j * v t j + M t i j * w j)
  let q₂ : Fin (m - r) → ℝ := fun i ↦ M₂ i j0r + 2 * ∑ j : Fin r, M₁ t₀ i j * w j
  let h : ℝ → ℝ := fun t ↦ (∑ i : Fin (m - r), q t i ^ 2) - lam1 ^ 2 * ∑ j : Fin r, v t j ^ 2
  let h₁ : ℝ → ℝ := fun t ↦
    (∑ i : Fin (m - r), 2 * q t i * q₁ t i) - lam1 ^ 2 * ∑ j : Fin r, 2 * v t j * w j
  let h₂ : ℝ :=
    (∑ i : Fin (m - r), 2 * (q₁ t₀ i ^ 2 + q t₀ i * q₂ i)) - lam1 ^ 2 * ∑ j : Fin r, 2 * w j ^ 2
  have hv_d : ∀ t : ℝ, ∀ j : Fin r, HasDerivAt (fun s ↦ v s j) (w j) t := fun t j ↦ by
    have hs : HasDerivAt (fun s ↦ (s - t₀) * w j) (1 * w j) t :=
      ((hasDerivAt_id t).sub_const t₀).mul_const (w j)
    exact ((hasDerivAt_const t (if j = j0r then (1 : ℝ) else 0)).fun_add hs).congr_deriv (by ring)
  have hq_d_near : ∀ᶠ t in nhds t₀, ∀ i : Fin (m - r), HasDerivAt (fun s ↦ q s i) (q₁ t i) t :=
    hM_d_near.mono fun t ht i ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp ht) i)) j).fun_mul (hv_d t j)
  have hq₁_d : ∀ i : Fin (m - r), HasDerivAt (fun t ↦ q₁ t i) (q₂ i) t₀ := fun i ↦ by
    have hsum : HasDerivAt (fun t ↦ ∑ j : Fin r, (M₁ t i j * v t j + M t i j * w j))
        (∑ j : Fin r, ((M₂ i j * v t₀ j + M₁ t₀ i j * w j) + M₁ t₀ i j * w j)) t₀ := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have dM₁ := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM₁_d) i)) j
      have dM := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM_d_near.self_of_nhds) i)) j
      exact (dM₁.fun_mul (hv_d t₀ j)).fun_add (dM.mul_const (w j))
    refine hsum.congr_deriv ?_
    have hv0 : ∀ j : Fin r, v t₀ j = if j = j0r then 1 else 0 := fun j ↦ by simp [v]
    simp only [q₂, hv0, mul_ite, mul_one, mul_zero, add_assoc, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [← two_mul, Finset.mul_sum]
  have hh₁_near : ∀ᶠ t in nhds t₀, HasDerivAt h (h₁ t) t := by
    refine hq_d_near.mono fun t ht ↦ ?_
    have hd1 : HasDerivAt (fun s ↦ ∑ i : Fin (m - r), q s i ^ 2)
        (∑ i : Fin (m - r), 2 * q t i * q₁ t i) t := by
      simp_rw [pow_two]
      exact HasDerivAt.fun_sum fun i _ ↦ ((ht i).fun_mul (ht i)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s ↦ lam1 ^ 2 * ∑ j : Fin r, v s j ^ 2)
        (lam1 ^ 2 * ∑ j : Fin r, 2 * v t j * w j) t := by
      have hsum : HasDerivAt (fun s ↦ ∑ j : Fin r, v s j ^ 2)
          (∑ j : Fin r, 2 * v t j * w j) t := by
        simp_rw [pow_two]
        exact HasDerivAt.fun_sum fun j _ ↦ ((hv_d t j).fun_mul (hv_d t j)).congr_deriv (by ring)
      exact hsum.const_mul (lam1 ^ 2)
    exact hd1.sub hd2
  have hh₁_d : HasDerivAt h₁ h₂ t₀ := by
    have hd1 : HasDerivAt (fun t ↦ ∑ i : Fin (m - r), 2 * q t i * q₁ t i)
        (∑ i : Fin (m - r), 2 * (q₁ t₀ i ^ 2 + q t₀ i * q₂ i)) t₀ :=
      HasDerivAt.fun_sum fun i _ ↦
        (((hq_d_near.self_of_nhds i).const_mul 2).mul (hq₁_d i)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t ↦ lam1 ^ 2 * ∑ j : Fin r, 2 * v t j * w j)
        (lam1 ^ 2 * ∑ j : Fin r, 2 * w j ^ 2) t₀ :=
      (HasDerivAt.fun_sum fun j _ ↦
        (((hv_d t₀ j).const_mul 2).mul_const (w j)).congr_deriv (by ring)).const_mul (lam1 ^ 2)
    exact hd1.sub hd2
  have hh_max : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t ≤ 0 := fun t ht ↦ by
    let vE : EuclideanSpace ℝ (Fin r) := (EuclideanSpace.equiv (Fin r) ℝ).symm (v t)
    have hq_eq : ∀ i : Fin (m - r), ((M t).toEuclideanLin vE).ofLp i = q t i := fun i ↦ by
      simp [q, vE, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    have hq_norm : ‖(M t).toEuclideanLin vE‖ ^ 2 = ∑ i : Fin (m - r), q t i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hq_eq i, Real.norm_eq_abs, sq_abs]
    have hv_norm : ‖vE‖ ^ 2 = ∑ j : Fin r, v t j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [vE, Real.norm_eq_abs, sq_abs]
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (M t) vE
    have hsq : ‖(M t).toEuclideanLin vE‖ ^ 2 ≤ (lam1 * ‖vE‖) ^ 2 := by
      have h1 : ‖(M t).toEuclideanLin vE‖ ≤ lam1 * ‖vE‖ :=
        hle.trans (mul_le_mul_of_nonneg_right (hM_norm_le t ht) (norm_nonneg vE))
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam1_pos.le (norm_nonneg vE))).mpr h1
    rw [hq_norm, mul_pow, hv_norm] at hsq; linarith
  have hq0_eval : ∀ i : Fin (m - r), q t₀ i = if i = i0m then lam1 else 0 := fun i ↦ by
    have hv0 : ∀ j : Fin r, v t₀ j = if j = j0r then 1 else 0 := fun j ↦ by simp [v]
    simp only [q, hv0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hM0, Matrix.FullSVD.sigmaMatrix_apply]
    by_cases hi : i = i0m
    · subst hi; simp [i0m, j0r, hDs0]
    · have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [j0r, hi0, hi]
  have hh_zero : h t₀ = 0 := by
    have hv0 : ∀ j : Fin r, v t₀ j = if j = j0r then 1 else 0 := fun j ↦ by simp [v]
    simp only [h, hq0_eval, hv0, ite_pow, one_pow, zero_pow two_ne_zero]; simp [i0m, j0r]
  have hh₂_nonpos : h₂ ≤ 0 := (secondDeriv_nonpos_of_max_on_Icc ht₀ hh_max hh_zero hh₁_near hh₁_d).2
  have hq₁0_eval : ∀ i : Fin (m - r), q₁ t₀ i = M₁ t₀ i j0r +
      if hi : i.1 < r then D.s ⟨i.1, Nat.lt_min.mpr ⟨i.2, hi⟩⟩ * w ⟨i.1, hi⟩ else 0 := fun i ↦ by
    have hv0 : ∀ j : Fin r, v t₀ j = if j = j0r then 1 else 0 := fun j ↦ by simp [v]
    simp only [q₁, hv0, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hM0, Matrix.FullSVD.sigmaMatrix_apply]
    congr 1
    by_cases hi : i.1 < r
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · simp
      · intro j _ hj; have hne : i.1 ≠ j.1 := fun h0 ↦ hj (Fin.ext h0.symm); simp [hne]
      · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i.1 ≠ j.1 := fun h0 ↦ hi (h0 ▸ j.2)
      simp [hne]
  let term : Fin (min (m - r) r) → ℝ := fun k ↦
    let km : Fin (m - r) := ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩
    let kr : Fin r := ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩
    (M₁ t₀ km j0r + D.s k * w kr) ^ 2 + 2 * lam1 * M₁ t₀ i0m kr * w kr - lam1 ^ 2 * w kr ^ 2 +
      2 * lam1 * (D.s k / (1 + D.s k ^ 2)) * M₁ t₀ i0m kr * M₁ t₀ km j0r
  have hterm_nonneg : ∀ k : Fin (min (m - r) r),
      0 ≤ term k ∧ (term k = 0 → M₁ t₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩ j0r = 0) :=
    fun k ↦ by
      dsimp only [term]
      by_cases hk0 : k.1 = 0
      · have hik : (⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩ : Fin (m - r)) = i0m :=
          Fin.ext hk0
        have hjk : (⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ : Fin r) = j0r := Fin.ext hk0
        simp only [hik, hjk, hw0, hM₁_00, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, sub_zero, le_refl, true_and, implies_true]
      let km : Fin (m - r) := ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩
      let kr : Fin r := ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩
      have hkr0 : kr ≠ j0r := fun h0 ↦ hk0 (congrArg Fin.val h0)
      by_cases hsk : D.s k = lam1
      · have hwk : w kr = 0 := by
          have hk_mr : kr.1 < m - r := Nat.lt_of_lt_of_le k.2 (min_le_left _ _)
          have hkk : (⟨kr.1, Nat.lt_min.mpr ⟨hk_mr, kr.2⟩⟩ : Fin (min (m - r) r)) = k := Fin.ext rfl
          simp only [w, hkr0, ↓reduceDIte, hk_mr, hkk, hsk, ↓reduceIte]
        have ha : M₁ t₀ i0m kr = -M₁ t₀ km j0r := eq_neg_of_add_eq_zero_left (hM₁_skew k hsk)
        have hval : (M₁ t₀ km j0r + D.s k * w kr) ^ 2 + 2 * lam1 * M₁ t₀ i0m kr * w kr -
            lam1 ^ 2 * w kr ^ 2 +
            2 * lam1 * (D.s k / (1 + D.s k ^ 2)) * M₁ t₀ i0m kr * M₁ t₀ km j0r =
            ((1 - lam1 ^ 2) / (1 + lam1 ^ 2)) * M₁ t₀ km j0r ^ 2 := by
          rw [hwk, hsk, ha]; field_simp [show 1 + lam1 ^ 2 ≠ 0 by positivity]; ring
        have hc_pos : 0 < (1 - lam1 ^ 2) / (1 + lam1 ^ 2) :=
          div_pos (by nlinarith [hlam1_pos, hlam1_lt_one]) (by positivity)
        have hres : 0 ≤ ((1 - lam1 ^ 2) / (1 + lam1 ^ 2)) * M₁ t₀ km j0r ^ 2 ∧
            (((1 - lam1 ^ 2) / (1 + lam1 ^ 2)) * M₁ t₀ km j0r ^ 2 = 0 → M₁ t₀ km j0r = 0) :=
          ⟨mul_nonneg hc_pos.le (sq_nonneg _), fun h0 ↦
            sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hc_pos.ne')⟩
        simpa only [← hval] using hres
      · have hc_nonneg : 0 ≤ D.s k := hD_nonneg k
        have hc_le : D.s k ≤ lam1 := by
          rw [← hDs0]; exact hD_anti (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
        have hc_lt : D.s k < lam1 := lt_of_le_of_ne hc_le hsk
        have hwk : w kr =
            (D.s k * M₁ t₀ km j0r + lam1 * M₁ t₀ i0m kr) / (lam1 ^ 2 - D.s k ^ 2) := by
          have hk_mr : kr.1 < m - r := Nat.lt_of_lt_of_le k.2 (min_le_left _ _)
          have hkk : (⟨kr.1, Nat.lt_min.mpr ⟨hk_mr, kr.2⟩⟩ : Fin (min (m - r) r)) = k := Fin.ext rfl
          simp only [w, hkr0, ↓reduceDIte, hk_mr, hkk, hsk, ↓reduceIte]; rfl
        have hres := affineChart_term_nonneg hlam1_pos hlam1_lt_one hc_nonneg hc_lt
          (M₁ t₀ i0m kr) (M₁ t₀ km j0r)
        simpa only [← hwk] using hres
  have hh₂_split : h₂ / 2 =
      (∑ k : Fin (min (m - r) r), term k) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m - r) ↦ r ≤ i.1), M₁ t₀ i j0r ^ 2) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ m - r ≤ j.1), M₁ t₀ i0m j ^ 2) := by
    have hsplit1 : h₂ / 2 =
        (∑ i : Fin (m - r), q₁ t₀ i ^ 2) + lam1 * M₂ i0m j0r +
          (2 * lam1 * ∑ j : Fin r, M₁ t₀ i0m j * w j) - lam1 ^ 2 * ∑ j : Fin r, w j ^ 2 := by
      simp only [h₂, q₂]
      have hq_m2 : (∑ i : Fin (m - r), q t₀ i * M₂ i j0r) = lam1 * M₂ i0m j0r := by
        rw [Finset.sum_eq_single i0m]
        · rw [hq0_eval i0m, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        · intro i _ hi; rw [hq0_eval i, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), zero_mul]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      have hq_mw : (∑ i : Fin (m - r), q t₀ i * (2 * ∑ j : Fin r, M₁ t₀ i j * w j)) =
          lam1 * (2 * ∑ j : Fin r, M₁ t₀ i0m j * w j) := by
        rw [Finset.sum_eq_single i0m]
        · rw [hq0_eval i0m, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        · intro i _ hi; rw [hq0_eval i, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), zero_mul]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      have hq_sum : (∑ i : Fin (m - r), 2 * (q₁ t₀ i ^ 2 + q t₀ i *
          (M₂ i j0r + 2 * ∑ j : Fin r, M₁ t₀ i j * w j))) =
          2 * ∑ i : Fin (m - r), q₁ t₀ i ^ 2 + 2 * (lam1 * M₂ i0m j0r) +
            2 * (lam1 * (2 * ∑ j : Fin r, M₁ t₀ i0m j * w j)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hq_m2, hq_mw]; ring
      rw [hq_sum, ← Finset.mul_sum]; ring
    have hq1_sum : (∑ i : Fin (m - r), q₁ t₀ i ^ 2) =
        (∑ k : Fin (min (m - r) r),
          (M₁ t₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩ j0r +
            D.s k * w ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩) ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m - r) ↦ r ≤ i.1), M₁ t₀ i j0r ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m - r) ↦ i.1 < r)]
      congr 1
      · refine Finset.sum_nbij'
          (fun i : Fin (m - r) ↦ if hi : i.1 < r then
            ⟨i.1, Nat.lt_min.mpr ⟨i.2, hi⟩⟩ else ⟨0, hmnr_pos⟩)
          (fun k : Fin (min (m - r) r) ↦ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun k _ ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩)
          (fun i hi ↦ by have hi' : i.1 < r := (Finset.mem_filter.mp hi).2; ext; simp [hi'])
          (fun k _ ↦ by
            have hk : k.1 < r := Nat.lt_of_lt_of_le k.2 (min_le_right _ _)
            ext; simp [hk])
          (fun i hi ↦ by
            have hi' : i.1 < r := (Finset.mem_filter.mp hi).2
            rw [hq₁0_eval i]; simp only [hi', ↓reduceDIte])
      · refine Finset.sum_congr (by ext i; simp [not_lt]) fun i hi ↦ ?_
        have hnot : ¬ i.1 < r := not_lt.mpr (Finset.mem_filter.mp hi).2
        rw [hq₁0_eval, dite_eq_right_iff.mpr (fun h ↦ absurd h hnot), add_zero]
    have hw_sum : (2 * lam1 * ∑ j : Fin r, M₁ t₀ i0m j * w j) - lam1 ^ 2 * ∑ j : Fin r, w j ^ 2 =
        (∑ k : Fin (min (m - r) r),
          (2 * lam1 * M₁ t₀ i0m ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ *
              w ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ -
            lam1 ^ 2 * w ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ ^ 2)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ m - r ≤ j.1), M₁ t₀ i0m j ^ 2) := by
      have hcomb : (2 * lam1 * ∑ j : Fin r, M₁ t₀ i0m j * w j) - lam1 ^ 2 * ∑ j : Fin r, w j ^ 2 =
          ∑ j : Fin r, (2 * lam1 * M₁ t₀ i0m j * w j - lam1 ^ 2 * w j ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomb, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r ↦ j.1 < m - r)]
      congr 1
      · refine Finset.sum_nbij'
          (fun j : Fin r ↦ if hj : j.1 < m - r then
            ⟨j.1, Nat.lt_min.mpr ⟨hj, j.2⟩⟩ else ⟨0, hmnr_pos⟩)
          (fun k : Fin (min (m - r) r) ↦ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun k _ ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩)
          (fun j hj ↦ by have hj' : j.1 < m - r := (Finset.mem_filter.mp hj).2; ext; simp [hj'])
          (fun k _ ↦ by
            have hk : k.1 < m - r := Nat.lt_of_lt_of_le k.2 (min_le_left _ _)
            ext; simp [hk])
          (fun j hj ↦ by have hj' : j.1 < m - r := (Finset.mem_filter.mp hj).2; simp [hj'])
      · refine Finset.sum_congr (by ext j; simp [not_lt]) fun j hj ↦ ?_
        have hjge : m - r ≤ j.1 := (Finset.mem_filter.mp hj).2
        have hj0 : j ≠ j0r := fun h0 ↦ by
          have : (0 : ℕ) < m - r := Nat.sub_pos_of_lt hm
          have : j.1 = 0 := congrArg Fin.val h0
          omega
        have hnot : ¬ j.1 < m - r := not_lt.mpr hjge
        have hwj : w j = M₁ t₀ i0m j / lam1 := by
          dsimp only [w]
          rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
            dite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        rw [hwj]; field_simp [hlam1_pos.ne']; ring
    have hsplit2 : h₂ / 2 = (∑ i : Fin (m - r), q₁ t₀ i ^ 2) + lam1 * M₂ i0m j0r +
        ((2 * lam1 * ∑ j : Fin r, M₁ t₀ i0m j * w j) - lam1 ^ 2 * ∑ j : Fin r, w j ^ 2) := by
      linarith [hsplit1]
    rw [hsplit2, hq1_sum, hw_sum, hM₂_00]
    have hM2_term : lam1 * (2 * ∑ k : Fin (min (m - r) r), (D.s k / (1 + D.s k ^ 2)) *
          M₁ t₀ i0m ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ *
          M₁ t₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩ j0r) =
        ∑ k : Fin (min (m - r) r), 2 * lam1 * (D.s k / (1 + D.s k ^ 2)) *
          M₁ t₀ i0m ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ *
          M₁ t₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩ j0r := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hM2_term]
    let S1 := ∑ k : Fin (min (m - r) r),
      (M₁ t₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩ j0r +
        D.s k * w ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩) ^ 2
    let S2 := ∑ k : Fin (min (m - r) r), 2 * lam1 * (D.s k / (1 + D.s k ^ 2)) *
      M₁ t₀ i0m ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ *
      M₁ t₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩ j0r
    let S3 := ∑ k : Fin (min (m - r) r),
      (2 * lam1 * M₁ t₀ i0m ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ *
          w ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ -
        lam1 ^ 2 * w ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ ^ 2)
    have hsum_comb : S1 + S2 + S3 = ∑ k : Fin (min (m - r) r), term k := by
      dsimp only [S1, S2, S3, term]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    change S1 + _ + S2 + (S3 + _) = (∑ k : Fin (min (m - r) r), term k) + _ + _
    rw [← hsum_comb]; ring
  have hsum_nonneg : 0 ≤ ∑ k : Fin (min (m - r) r), term k :=
    Finset.sum_nonneg fun k _ ↦ (hterm_nonneg k).1
  have htail1_nonneg :
      0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m - r) ↦ r ≤ i.1), M₁ t₀ i j0r ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htail2_nonneg :
      0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ m - r ≤ j.1), M₁ t₀ i0m j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hhalf_nonpos : h₂ / 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hh₂_nonpos two_pos.le
  have hsplit_le : (∑ k : Fin (min (m - r) r), term k) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m - r) ↦ r ≤ i.1), M₁ t₀ i j0r ^ 2) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ m - r ≤ j.1), M₁ t₀ i0m j ^ 2) ≤ 0 :=
    hh₂_split ▸ hhalf_nonpos
  have hsum_zero : ∑ k : Fin (min (m - r) r), term k = 0 :=
    le_antisymm (by linarith [htail1_nonneg, htail2_nonneg, hsplit_le]) hsum_nonneg
  have htail1_zero :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m - r) ↦ r ≤ i.1), M₁ t₀ i j0r ^ 2 = 0 :=
    le_antisymm (by linarith [hsum_nonneg, htail2_nonneg, hsplit_le]) htail1_nonneg
  intro i
  by_cases hir : i.1 < r
  · let k : Fin (min (m - r) r) := ⟨i.1, Nat.lt_min.mpr ⟨i.2, hir⟩⟩
    have hle : term k ≤ ∑ k' : Fin (min (m - r) r), term k' :=
      Finset.single_le_sum (fun k' _ ↦ (hterm_nonneg k').1) (Finset.mem_univ k)
    have hk0 : term k = 0 := le_antisymm (hle.trans_eq hsum_zero) (hterm_nonneg k).1
    exact (hterm_nonneg k).2 hk0
  · have hi_mem : i ∈ Finset.univ.filter (fun i : Fin (m - r) ↦ r ≤ i.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hir⟩
    have hle : M₁ t₀ i j0r ^ 2 ≤
        ∑ i' ∈ Finset.univ.filter (fun i : Fin (m - r) ↦ r ≤ i.1), M₁ t₀ i' j0r ^ 2 :=
      Finset.single_le_sum (f := fun i' : Fin (m - r) ↦ M₁ t₀ i' j0r ^ 2)
        (fun _ _ ↦ sq_nonneg _) hi_mem
    have hsq : M₁ t₀ i j0r ^ 2 = 0 := le_antisymm (hle.trans_eq htail1_zero) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq

theorem affineChart_ode_and_contradiction {m r : ℕ} (hr : 0 < r) (hm : r < m)
    {u p q : GrassmannQuot m r} {φ ψ : ℝ} (hφ0 : 0 ≤ φ) (hφψ : φ < ψ) (hψ : ψ < Real.pi / 4)
    (hp : p ∈ geodesicBall u φ)
    (G : GeodesicAlignment p q) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin r, principalAngle u ⟦G.curve t⟧ i ≤ ψ)
    (hatt : principalAngle u ⟦G.curve t₀⟧ ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = ψ) :
    False := by
  obtain ⟨U, rfl⟩ := Quotient.exists_rep u
  obtain ⟨Ucompl, hUV, hsum⟩ := exists_compl_stiefelElem hm.le U
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  have hlt_all : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ i : Fin r, principalAngle ⟦U⟧ ⟦G.curve t⟧ i < Real.pi / 2 := fun t ht i ↦
    (hmax t ht i).trans_lt (hψ.trans (by linarith [Real.pi_pos]))
  let γ : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t ↦ (G.curve t).1
  let θ := principalAngle p q
  let γ' : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t ↦
    -(G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t * θ i))) +
      G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t * θ i))
  have hγ_ode := secondDeriv_curve_val G t₀
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (γ' t) t := hγ_ode.1
  have hγ'_d : HasDerivAt γ' (-(γ t₀ * Matrix.diagonal (fun i ↦ θ i ^ 2))) t₀ := hγ_ode.2.1
  have hγ_orth : (γ t₀)ᵀ * γ' t₀ = 0 := hγ_ode.2.2
  have hγ_c : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ_d t).continuousAt
  let A : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦ U.1ᵀ * γ t
  let B : ℝ → Matrix (Fin (m - r)) (Fin r) ℝ := fun t ↦ Ucompl.1ᵀ * γ t
  let T : ℝ → Matrix (Fin (m - r)) (Fin r) ℝ := fun t ↦ B t * (A t)⁻¹
  let A' : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦ U.1ᵀ * γ' t
  let B' : ℝ → Matrix (Fin (m - r)) (Fin r) ℝ := fun t ↦ Ucompl.1ᵀ * γ' t
  have hA_c : Continuous A := continuous_const.matrix_mul hγ_c
  have hA_d : ∀ t : ℝ, HasDerivAt A (A' t) t := fun t ↦ by
    simpa only [A, A', Matrix.zero_mul, zero_add] using
      hasDerivAt_matrix_mul_local (hasDerivAt_const t U.1ᵀ) (hγ_d t)
  have hB_d : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    simpa only [B, B', Matrix.zero_mul, zero_add] using
      hasDerivAt_matrix_mul_local (hasDerivAt_const t Ucompl.1ᵀ) (hγ_d t)
  let A''0 : Matrix (Fin r) (Fin r) ℝ := U.1ᵀ * -(γ t₀ * Matrix.diagonal (fun i ↦ θ i ^ 2))
  let B''0 : Matrix (Fin (m - r)) (Fin r) ℝ :=
    Ucompl.1ᵀ * -(γ t₀ * Matrix.diagonal (fun i ↦ θ i ^ 2))
  have hA'_d : HasDerivAt A' A''0 t₀ := by
    simpa only [A', A''0, Matrix.zero_mul, zero_add] using
      hasDerivAt_matrix_mul_local (hasDerivAt_const t₀ U.1ᵀ) hγ'_d
  have hB'_d : HasDerivAt B' B''0 t₀ := by
    simpa only [B', B''0, Matrix.zero_mul, zero_add] using
      hasDerivAt_matrix_mul_local (hasDerivAt_const t₀ Ucompl.1ᵀ) hγ'_d
  have hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A t) := fun t ht ↦
    isUnit_transpose_mul_of_lt_pi_div_two U (G.curve t) (hlt_all t ht)
  have hdet_c : Continuous (fun t ↦ (A t).det) := Continuous.matrix_det hA_c
  have hnear_unit : ∀ᶠ t in nhds t₀, IsUnit (A t) := by
    have h0 : (A t₀).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (A t₀)).mp (hunit t₀ ⟨ht₀.1.le, ht₀.2.le⟩)).ne_zero
    exact (hdet_c.continuousAt.eventually_ne h0).mono fun t ht ↦
      (Matrix.isUnit_iff_isUnit_det (A t)).mpr (isUnit_iff_ne_zero.mpr ht)
  let T₁ : ℝ → Matrix (Fin (m - r)) (Fin r) ℝ := fun t ↦ (B' t - T t * A' t) * (A t)⁻¹
  have hT_d_near : ∀ᶠ t in nhds t₀, HasDerivAt T (T₁ t) t := by
    refine hnear_unit.mono fun t ht ↦ ?_
    have hinv_d := hasDerivAt_matrix_inv hA_c (hA_d t) ht
    have hmul := hasDerivAt_matrix_mul_local (hB_d t) hinv_d
    refine hmul.congr_deriv ?_
    simp only [T₁, T, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hT_d0 : HasDerivAt T (T₁ t₀) t₀ := hT_d_near.self_of_nhds
  have hA_u0 : IsUnit (A t₀) := hunit t₀ ⟨ht₀.1.le, ht₀.2.le⟩
  have hA_det0 : IsUnit (A t₀).det := (Matrix.isUnit_iff_isUnit_det (A t₀)).mp hA_u0
  have hinv_d0 : HasDerivAt (fun s ↦ (A s)⁻¹) (-(A t₀)⁻¹ * A' t₀ * (A t₀)⁻¹) t₀ :=
    hasDerivAt_matrix_inv hA_c (hA_d t₀) hA_u0
  let T₂ : Matrix (Fin (m - r)) (Fin r) ℝ :=
    -(2 : ℝ) • (T₁ t₀ * A' t₀ * (A t₀)⁻¹)
  have hT₁_d : HasDerivAt T₁ T₂ t₀ := by
    have hTA' : HasDerivAt (fun t ↦ T t * A' t) (T₁ t₀ * A' t₀ + T t₀ * A''0) t₀ :=
      hasDerivAt_matrix_mul_local hT_d0 hA'_d
    have hdiff : HasDerivAt (fun t ↦ B' t - T t * A' t)
        (B''0 - (T₁ t₀ * A' t₀ + T t₀ * A''0)) t₀ :=
      hB'_d.sub hTA'
    have hprod := hasDerivAt_matrix_mul_local hdiff hinv_d0
    refine hprod.congr_deriv ?_
    have hcancel : B''0 - T t₀ * A''0 = 0 := by
      dsimp only [B''0, A''0, T, B, A]
      rw [Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_zero]
      have hinvL : (U.1ᵀ * γ t₀)⁻¹ * (U.1ᵀ * γ t₀) = 1 :=
        Matrix.nonsing_inv_mul (U.1ᵀ * γ t₀) hA_det0
      calc Ucompl.1ᵀ * (γ t₀ * Matrix.diagonal fun i ↦ θ i ^ 2)
          = (Ucompl.1ᵀ * γ t₀) * Matrix.diagonal (fun i ↦ θ i ^ 2) := by
            simp only [Matrix.mul_assoc]
        _ = (Ucompl.1ᵀ * γ t₀) * ((U.1ᵀ * γ t₀)⁻¹ * (U.1ᵀ * γ t₀)) *
              Matrix.diagonal (fun i ↦ θ i ^ 2) := by
            rw [hinvL, Matrix.mul_one]
        _ = Ucompl.1ᵀ * γ t₀ * (U.1ᵀ * γ t₀)⁻¹ *
              (U.1ᵀ * (γ t₀ * Matrix.diagonal fun i ↦ θ i ^ 2)) := by
            simp only [Matrix.mul_assoc]
    have hsub1 : (B''0 - (T₁ t₀ * A' t₀ + T t₀ * A''0)) * (A t₀)⁻¹ =
        -(T₁ t₀ * A' t₀ * (A t₀)⁻¹) := by
      have heq : B''0 - (T₁ t₀ * A' t₀ + T t₀ * A''0) = (B''0 - T t₀ * A''0) - T₁ t₀ * A' t₀ := by
        abel
      rw [heq, hcancel, zero_sub, Matrix.neg_mul]
    have hsub2 : (B' t₀ - T t₀ * A' t₀) * (-(A t₀)⁻¹ * A' t₀ * (A t₀)⁻¹) =
        -(T₁ t₀ * A' t₀ * (A t₀)⁻¹) := by
      simp only [T₁, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [hsub1, hsub2, ← two_smul ℝ (-(T₁ t₀ * A' t₀ * (A t₀)⁻¹))]
    simp [T₂]
  have hγ_W : γ t₀ = (U.1 + Ucompl.1 * T t₀) * A t₀ := by
    have h1 : U.1 * A t₀ + Ucompl.1 * B t₀ = γ t₀ := by
      calc U.1 * A t₀ + Ucompl.1 * B t₀
          = (U.1 * U.1ᵀ + Ucompl.1 * Ucompl.1ᵀ) * γ t₀ := by
            simp only [A, B, Matrix.add_mul, Matrix.mul_assoc]
        _ = γ t₀ := by rw [hsum, Matrix.one_mul]
    have hBA : T t₀ * A t₀ = B t₀ := by
      calc T t₀ * A t₀ = B t₀ * ((A t₀)⁻¹ * A t₀) := by simp only [T, Matrix.mul_assoc]
        _ = B t₀ := by rw [Matrix.nonsing_inv_mul (A t₀) hA_det0, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.mul_assoc, hBA, h1]
  have hγ'_W : γ' t₀ = (Ucompl.1 * T₁ t₀) * A t₀ + (U.1 + Ucompl.1 * T t₀) * A' t₀ := by
    have h1 : U.1 * A' t₀ + Ucompl.1 * B' t₀ = γ' t₀ := by
      calc U.1 * A' t₀ + Ucompl.1 * B' t₀
          = (U.1 * U.1ᵀ + Ucompl.1 * Ucompl.1ᵀ) * γ' t₀ := by
            simp only [A', B', Matrix.add_mul, Matrix.mul_assoc]
        _ = γ' t₀ := by rw [hsum, Matrix.one_mul]
    have hTA : T₁ t₀ * A t₀ = B' t₀ - T t₀ * A' t₀ := by
      calc T₁ t₀ * A t₀ = (B' t₀ - T t₀ * A' t₀) * ((A t₀)⁻¹ * A t₀) := by
            simp only [T₁, Matrix.mul_assoc]
        _ = B' t₀ - T t₀ * A' t₀ := by rw [Matrix.nonsing_inv_mul (A t₀) hA_det0, Matrix.mul_one]
    calc γ' t₀
        = U.1 * A' t₀ + Ucompl.1 * B' t₀ := h1.symm
      _ = U.1 * A' t₀ + Ucompl.1 * (B' t₀ - T t₀ * A' t₀ + T t₀ * A' t₀) := by
          rw [sub_add_cancel]
      _ = Ucompl.1 * (T₁ t₀ * A t₀) + (U.1 * A' t₀ + Ucompl.1 * (T t₀ * A' t₀)) := by
          rw [hTA, Matrix.mul_add]; abel
      _ = (Ucompl.1 * T₁ t₀) * A t₀ + (U.1 + Ucompl.1 * T t₀) * A' t₀ := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
  have hVU : Ucompl.1ᵀ * U.1 = 0 := by
    rw [← Matrix.transpose_transpose U.1, ← Matrix.transpose_mul, hUV, Matrix.transpose_zero]
  have hT_orth_eq : (T t₀)ᵀ * T₁ t₀ + (1 + (T t₀)ᵀ * T t₀) * (A' t₀ * (A t₀)⁻¹) = 0 := by
    let W := U.1 + Ucompl.1 * T t₀
    let W' := Ucompl.1 * T₁ t₀
    have hWtW' : Wᵀ * W' = (T t₀)ᵀ * T₁ t₀ := by
      calc (U.1 + Ucompl.1 * T t₀)ᵀ * (Ucompl.1 * T₁ t₀)
          = U.1ᵀ * Ucompl.1 * T₁ t₀ + (T t₀)ᵀ * (Ucompl.1ᵀ * Ucompl.1) * T₁ t₀ := by
            rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
        _ = (T t₀)ᵀ * T₁ t₀ := by rw [hUV, Matrix.zero_mul, zero_add, Ucompl.2, Matrix.mul_one]
    have hWtW : Wᵀ * W = 1 + (T t₀)ᵀ * T t₀ := by
      calc (U.1 + Ucompl.1 * T t₀)ᵀ * (U.1 + Ucompl.1 * T t₀)
          = (U.1ᵀ * U.1 + (T t₀)ᵀ * (Ucompl.1ᵀ * U.1)) +
              (U.1ᵀ * Ucompl.1 * T t₀ + (T t₀)ᵀ * (Ucompl.1ᵀ * Ucompl.1) * T t₀) := by
            rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
              Matrix.mul_add]
            simp only [Matrix.mul_assoc]; abel
        _ = 1 + (T t₀)ᵀ * T t₀ := by
            rw [U.2, hVU, Matrix.mul_zero, add_zero, hUV, Matrix.zero_mul, zero_add, Ucompl.2,
              Matrix.mul_one]
    have h0 : (A t₀)ᵀ * (Wᵀ * W' + Wᵀ * W * (A' t₀ * (A t₀)⁻¹)) * A t₀ = 0 := by
      calc (A t₀)ᵀ * (Wᵀ * W' + Wᵀ * W * (A' t₀ * (A t₀)⁻¹)) * A t₀
          = (A t₀)ᵀ * Wᵀ * (W' * A t₀ + W * (A' t₀ * ((A t₀)⁻¹ * A t₀))) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = (γ t₀)ᵀ * γ' t₀ := by
            rw [Matrix.nonsing_inv_mul (A t₀) hA_det0, Matrix.mul_one, ← hγ'_W,
              show (A t₀)ᵀ * Wᵀ = (γ t₀)ᵀ by symm; dsimp only [W]; rw [hγ_W, Matrix.transpose_mul]]
        _ = 0 := hγ_orth
    have hmid : ((A t₀)ᵀ)⁻¹ * ((A t₀)ᵀ * (Wᵀ * W' + Wᵀ * W * (A' t₀ * (A t₀)⁻¹)) * A t₀) *
        (A t₀)⁻¹ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have hAt_det : IsUnit (A t₀)ᵀ.det := by rw [Matrix.det_transpose]; exact hA_det0
    have hl : ((A t₀)ᵀ)⁻¹ * (A t₀)ᵀ = 1 := Matrix.nonsing_inv_mul (A t₀)ᵀ hAt_det
    have hr' : A t₀ * (A t₀)⁻¹ = 1 := Matrix.mul_nonsing_inv (A t₀) hA_det0
    calc (T t₀)ᵀ * T₁ t₀ + (1 + (T t₀)ᵀ * T t₀) * (A' t₀ * (A t₀)⁻¹)
        = Wᵀ * W' + Wᵀ * W * (A' t₀ * (A t₀)⁻¹) := by rw [hWtW', hWtW]
      _ = (((A t₀)ᵀ)⁻¹ * (A t₀)ᵀ) * (Wᵀ * W' + Wᵀ * W * (A' t₀ * (A t₀)⁻¹)) *
            (A t₀ * (A t₀)⁻¹) := by rw [hl, hr', Matrix.one_mul, Matrix.mul_one]
      _ = ((A t₀)ᵀ)⁻¹ * ((A t₀)ᵀ * (Wᵀ * W' + Wᵀ * W * (A' t₀ * (A t₀)⁻¹)) * A t₀) * (A t₀)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := hmid
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD (T t₀)
  have hDU_orth : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (m - r)) ℝ).mp hD.1
  have hDU_mul : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (m - r)) ℝ).mp hD.1
  have hDV_orth : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hD.2.1
  have hDV_mul : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hD.2.1
  have hmnr_pos : 0 < min (m - r) r := Nat.lt_min.mpr ⟨Nat.sub_pos_of_lt hm, hr⟩
  let lam1 : ℝ := Real.tan ψ
  have hlam1_pos : 0 < lam1 := Real.tan_pos_of_pos_of_lt_pi_div_two (lt_of_le_of_lt hφ0 hφψ)
    (hψ.trans (by linarith [Real.pi_pos]))
  have hlam1_lt_one : lam1 < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan
      ⟨by linarith [hφ0, hφψ, Real.pi_pos], hψ.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hψ
  have hnorm_T0 : Matrix.spectralNorm (T t₀) = lam1 := by
    have h := spectralNorm_affineChart_eq_tan hr hm U Ucompl hUV hsum (G.curve t₀)
      (hlt_all t₀ ⟨ht₀.1.le, ht₀.2.le⟩)
    change Matrix.spectralNorm (T t₀) = Real.tan (principalAngle ⟦U⟧ ⟦G.curve t₀⟧ last) at h
    rw [h, hatt]
  have hnorm_T_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.spectralNorm (T t) ≤ lam1 := fun t ht ↦ by
    have h := spectralNorm_affineChart_eq_tan hr hm U Ucompl hUV hsum (G.curve t) (hlt_all t ht)
    change Matrix.spectralNorm (T t) = Real.tan (principalAngle ⟦U⟧ ⟦G.curve t⟧ last) at h
    rw [h]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [principalAngle_nonneg ⟦U⟧ ⟦G.curve t⟧ last, Real.pi_pos], hlt_all t ht last⟩
      ⟨by linarith [hφ0, hφψ, Real.pi_pos], hψ.trans (by linarith [Real.pi_pos])⟩ (hmax t ht last)
  let M : ℝ → Matrix (Fin (m - r)) (Fin r) ℝ := fun t ↦ D.Uᵀ * T t * D.V
  let M₁ : ℝ → Matrix (Fin (m - r)) (Fin r) ℝ := fun t ↦ D.Uᵀ * T₁ t * D.V
  let M₂ : Matrix (Fin (m - r)) (Fin r) ℝ := D.Uᵀ * T₂ * D.V
  have hM_d_near : ∀ᶠ t in nhds t₀, HasDerivAt M (M₁ t) t :=
    hT_d_near.mono fun t ht ↦ by
      simpa [M, M₁] using hasDerivAt_matrix_mul_local
        (hasDerivAt_matrix_mul_local (hasDerivAt_const t D.Uᵀ) ht) (hasDerivAt_const t D.V)
  have hM₁_d : HasDerivAt M₁ M₂ t₀ := by
    simpa [M₁, M₂] using hasDerivAt_matrix_mul_local
      (hasDerivAt_matrix_mul_local (hasDerivAt_const t₀ D.Uᵀ) hT₁_d) (hasDerivAt_const t₀ D.V)
  have hM0 : M t₀ = D.sigmaMatrix := by
    calc D.Uᵀ * T t₀ * D.V
        = D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V := by rw [hD.2.2.2.2, D.eval_def]
      _ = (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
      _ = D.sigmaMatrix := by rw [hDU_orth, hDV_orth, Matrix.one_mul, Matrix.mul_one]
  have hM_norm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.spectralNorm (M t) ≤ lam1 := fun t ht ↦ by
    rw [spectralNorm_mul_orthogonal (T t) hD.1 hD.2.1]; exact hnorm_T_le t ht
  have hDs0 : D.s ⟨0, hmnr_pos⟩ = lam1 := by
    have hsig_norm : Matrix.spectralNorm D.sigmaMatrix = lam1 := by
      rw [← hM0, spectralNorm_mul_orthogonal (T t₀) hD.1 hD.2.1, hnorm_T0]
    have hle : D.s ⟨0, hmnr_pos⟩ ≤ lam1 := by
      let e0r : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single ⟨0, hr⟩ 1
      let e0m : EuclideanSpace ℝ (Fin (m - r)) :=
        EuclideanSpace.single ⟨0, Nat.sub_pos_of_lt hm⟩ 1
      have heval : D.sigmaMatrix.toEuclideanLin e0r = D.s ⟨0, hmnr_pos⟩ • e0m := by
        ext i; simp only [e0r, e0m, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Matrix.FullSVD.sigmaMatrix_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply]
        rw [Finset.sum_eq_single ⟨0, hr⟩]
        · by_cases hi : i.1 = 0
          · have hie : i = ⟨0, Nat.sub_pos_of_lt hm⟩ := Fin.ext hi
            subst hie; simp
          · have hne : i ≠ ⟨0, Nat.sub_pos_of_lt hm⟩ := fun h ↦ hi (congrArg Fin.val h)
            simp [hi, hne]
        · intro j _ hj; simp [hj]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm D.sigmaMatrix e0r
      rw [heval, hsig_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hD.2.2.1 _),
        show ‖e0m‖ = 1 by simp [e0m], show ‖e0r‖ = 1 by simp [e0r], mul_one, mul_one] at h1
      exact h1
    have hge : lam1 ≤ D.s ⟨0, hmnr_pos⟩ := by
      rw [← hsig_norm, Matrix.spectralNorm_le_iff (hD.2.2.1 _)]; intro v
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hD.2.2.1 _) (norm_nonneg v))).mp ?_
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      have hcoord : ∀ i : Fin (m - r),
          ‖(D.sigmaMatrix.toEuclideanLin v).ofLp i‖ ^ 2 ≤
            if hi : i.1 < r then D.s ⟨0, hmnr_pos⟩ ^ 2 * ‖v.ofLp ⟨i.1, hi⟩‖ ^ 2 else 0 := fun i ↦ by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.FullSVD.sigmaMatrix_apply, Real.norm_eq_abs, sq_abs]
        by_cases hi : i.1 < r
        · simp only [hi, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨i.1, hi⟩]
          · simp only [↓reduceDIte, mul_pow]
            have hs_le := hD.2.2.2.1 (Fin.mk_le_mk.mpr (Nat.zero_le i.1) :
              ⟨0, hmnr_pos⟩ ≤ ⟨i.1, Nat.lt_min.mpr ⟨i.2, hi⟩⟩)
            exact mul_le_mul_of_nonneg_right
              ((sq_le_sq₀ (hD.2.2.1 _) (hD.2.2.1 _)).mpr hs_le) (sq_nonneg _)
          · intro j _ hj; have hne : i.1 ≠ j.1 := fun h0 ↦ hj (Fin.ext h0.symm); simp [hne]
          · intro hm'; exact (hm' (Finset.mem_univ _)).elim
        · simp only [hi, ↓reduceDIte]
          have hz : (∑ x : Fin r,
              (if h : i.1 = x.1 then D.s ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ x.2⟩⟩ else 0) *
                v.ofLp x) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by
              have hne : i.1 ≠ x.1 := fun h0 ↦ hi (h0 ▸ x.2); simp [hne]
          rw [hz]; simp
      refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m - r) ↦ i.1 < r)]
      have hz2 : (∑ x ∈ Finset.univ.filter (fun i : Fin (m - r) ↦ ¬ i.1 < r),
          if hi : x.1 < r then D.s ⟨0, hmnr_pos⟩ ^ 2 * ‖v.ofLp ⟨x.1, hi⟩‖ ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hnot : ¬ x.1 < r := (Finset.mem_filter.mp hx).2; simp [hnot]
      rw [hz2, add_zero]
      have hinj : (∑ x ∈ Finset.univ.filter (fun i : Fin (m - r) ↦ i.1 < r),
            if hi : x.1 < r then D.s ⟨0, hmnr_pos⟩ ^ 2 * ‖v.ofLp ⟨x.1, hi⟩‖ ^ 2 else 0) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 < m - r),
            D.s ⟨0, hmnr_pos⟩ ^ 2 * ‖v.ofLp j‖ ^ 2 :=
        le_of_eq (Finset.sum_nbij'
          (fun i : Fin (m - r) ↦ if hi : i.1 < r then ⟨i.1, hi⟩ else ⟨0, hr⟩)
          (fun j : Fin r ↦ if hj : j.1 < m - r then ⟨j.1, hj⟩ else ⟨0, Nat.sub_pos_of_lt hm⟩)
          (fun i hi ↦ by have hi' : i.1 < r := (Finset.mem_filter.mp hi).2; simp [hi', i.2])
          (fun j hj ↦ by have hj' : j.1 < m - r := (Finset.mem_filter.mp hj).2; simp [hj', j.2])
          (fun i hi ↦ by
            have hi' : i.1 < r := (Finset.mem_filter.mp hi).2; ext; simp [hi', i.2])
          (fun j hj ↦ by
            have hj' : j.1 < m - r := (Finset.mem_filter.mp hj).2; ext; simp [hj', j.2])
          (fun i hi ↦ by have hi' : i.1 < r := (Finset.mem_filter.mp hi).2; simp [hi']))
      exact hinj.trans (Finset.sum_le_univ_sum_of_nonneg fun j ↦ by positivity)
    exact le_antisymm hle hge
  let μ : Fin r → ℝ := fun j ↦
    if hj : j.1 < m - r then D.s ⟨j.1, Nat.lt_min.mpr ⟨hj, j.2⟩⟩ else 0
  have hMtM : (M t₀)ᵀ * M t₀ = Matrix.diagonal (fun j ↦ μ j ^ 2) := by
    rw [hM0]; ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      by_cases ha : a.1 < m - r
      · rw [Finset.sum_eq_single ⟨a.1, ha⟩]
        · simp [μ, ha, sq]
        · intro k _ hk; have hne : k.1 ≠ a.1 := fun h ↦ hk (Fin.ext h); simp [hne]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      · have h0 : ∀ k : Fin (m - r), k.1 ≠ a.1 := fun k hk ↦ ha (hk ▸ k.2)
        simp [μ, ha, h0]
    · simp only [hab, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hka : k.1 = a.1
      · have hkb : k.1 ≠ b.1 := fun h ↦ hab (Fin.ext (hka.symm.trans h)); simp [hkb]
      · simp [hka]
  have hK_inv : (1 + (T t₀)ᵀ * T t₀) *
      (D.V * Matrix.diagonal (fun j ↦ (1 + μ j ^ 2)⁻¹) * D.Vᵀ) = 1 := by
    have hTT : 1 + (T t₀)ᵀ * T t₀ = D.V * (1 + (M t₀)ᵀ * M t₀) * D.Vᵀ := by
      have hT_eq : T t₀ = D.U * M t₀ * D.Vᵀ := by rw [hM0, hD.2.2.2.2, D.eval_def]
      conv_lhs => rw [hT_eq]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D.Uᵀ D.U, hDU_orth, Matrix.one_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hDV_mul]
    rw [hTT]
    have hmid : (1 + (M t₀)ᵀ * M t₀) * Matrix.diagonal (fun j ↦ (1 + μ j ^ 2)⁻¹) = 1 := by
      rw [hMtM]; ext i j; by_cases hij : i = j
      · subst hij; have hpos : 1 + μ i ^ 2 ≠ 0 := by positivity
        simp [Matrix.mul_apply, Matrix.diagonal_apply, hpos]
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, hij]
    calc D.V * (1 + (M t₀)ᵀ * M t₀) * D.Vᵀ *
          (D.V * Matrix.diagonal (fun j ↦ (1 + μ j ^ 2)⁻¹) * D.Vᵀ)
        = D.V * ((1 + (M t₀)ᵀ * M t₀) * ((D.Vᵀ * D.V) *
            Matrix.diagonal (fun j ↦ (1 + μ j ^ 2)⁻¹))) * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.V * 1 * D.Vᵀ := by rw [hDV_orth, Matrix.one_mul, hmid]
      _ = 1 := by rw [Matrix.mul_one, hDV_mul]
  have hK_unit : IsUnit (1 + (T t₀)ᵀ * T t₀) := by
    have hdet : (1 + (T t₀)ᵀ * T t₀).det *
        (D.V * Matrix.diagonal (fun j ↦ (1 + μ j ^ 2)⁻¹) * D.Vᵀ).det = 1 := by
      rw [← Matrix.det_mul, hK_inv, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet))
  have hK_inv_eq : (1 + (T t₀)ᵀ * T t₀)⁻¹ =
      D.V * Matrix.diagonal (fun j ↦ (1 + μ j ^ 2)⁻¹) * D.Vᵀ := by
    have hdet : IsUnit (1 + (T t₀)ᵀ * T t₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hK_unit
    calc (1 + (T t₀)ᵀ * T t₀)⁻¹
        = (1 + (T t₀)ᵀ * T t₀)⁻¹ *
            ((1 + (T t₀)ᵀ * T t₀) * (D.V * Matrix.diagonal (fun j ↦ (1 + μ j ^ 2)⁻¹) * D.Vᵀ)) := by
          rw [hK_inv, Matrix.mul_one]
      _ = ((1 + (T t₀)ᵀ * T t₀)⁻¹ * (1 + (T t₀)ᵀ * T t₀)) *
            (D.V * Matrix.diagonal (fun j ↦ (1 + μ j ^ 2)⁻¹) * D.Vᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun j ↦ (1 + μ j ^ 2)⁻¹) * D.Vᵀ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hA'inv : A' t₀ * (A t₀)⁻¹ = -(1 + (T t₀)ᵀ * T t₀)⁻¹ * ((T t₀)ᵀ * T₁ t₀) := by
    have hdet : IsUnit (1 + (T t₀)ᵀ * T t₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hK_unit
    have h0 : (1 + (T t₀)ᵀ * T t₀) * (A' t₀ * (A t₀)⁻¹) = -((T t₀)ᵀ * T₁ t₀) :=
      eq_neg_of_add_eq_zero_right hT_orth_eq
    calc A' t₀ * (A t₀)⁻¹
        = ((1 + (T t₀)ᵀ * T t₀)⁻¹ * (1 + (T t₀)ᵀ * T t₀)) * (A' t₀ * (A t₀)⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (1 + (T t₀)ᵀ * T t₀)⁻¹ * -((T t₀)ᵀ * T₁ t₀) := by rw [Matrix.mul_assoc, h0]
      _ = -(1 + (T t₀)ᵀ * T t₀)⁻¹ * ((T t₀)ᵀ * T₁ t₀) := by rw [Matrix.mul_neg, Matrix.neg_mul]
  have hM₂_eq : M₂ =
      (2 : ℝ) • (M₁ t₀ * Matrix.diagonal (fun j ↦ (1 + μ j ^ 2)⁻¹) * (M t₀)ᵀ * M₁ t₀) := by
    have hT₂_eq : T₂ = (2 : ℝ) • (T₁ t₀ * (1 + (T t₀)ᵀ * T t₀)⁻¹ * (T t₀)ᵀ * T₁ t₀) := by
      dsimp only [T₂]; rw [Matrix.mul_assoc (T₁ t₀), hA'inv]
      simp only [Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_smul, neg_neg, Matrix.mul_assoc]
    have hT_eq : T t₀ = D.U * M t₀ * D.Vᵀ := by rw [hM0, hD.2.2.2.2, D.eval_def]
    have hT₁_eq : T₁ t₀ = D.U * M₁ t₀ * D.Vᵀ := by
      calc T₁ t₀ = (D.U * D.Uᵀ) * T₁ t₀ * (D.V * D.Vᵀ) := by
            rw [hDU_mul, hDV_mul, Matrix.one_mul, Matrix.mul_one]
        _ = D.U * M₁ t₀ * D.Vᵀ := by simp only [M₁, Matrix.mul_assoc]
    calc M₂ = D.Uᵀ * T₂ * D.V := rfl
      _ = (2 : ℝ) • (D.Uᵀ * (T₁ t₀ * (1 + (T t₀)ᵀ * T t₀)⁻¹ * (T t₀)ᵀ * T₁ t₀) * D.V) := by
          rw [hT₂_eq, Matrix.mul_smul, Matrix.smul_mul]
      _ = (2 : ℝ) • (M₁ t₀ * Matrix.diagonal (fun j ↦ (1 + μ j ^ 2)⁻¹) * (M t₀)ᵀ * M₁ t₀) := by
          congr 1; rw [hK_inv_eq]; conv_lhs => rw [hT_eq, hT₁_eq]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc D.Uᵀ D.U, hDU_orth, Matrix.one_mul,
            ← Matrix.mul_assoc D.Vᵀ D.V, hDV_orth, Matrix.one_mul,
            ← Matrix.mul_assoc D.Vᵀ D.V, hDV_orth, Matrix.one_mul,
            ← Matrix.mul_assoc D.Uᵀ D.U, hDU_orth, Matrix.one_mul]
          simp only [Matrix.mul_one]
  let i0m : Fin (m - r) := ⟨0, Nat.sub_pos_of_lt hm⟩
  let j0r : Fin r := ⟨0, hr⟩
  have hsum_diag_collapse : ∀ f : Fin (m - r) → Fin r → ℝ,
      (∑ i : Fin (m - r), ∑ x : Fin r, if i.1 = x.1 then f i x else 0) =
        ∑ k : Fin (min (m - r) r),
          f ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩
            ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ := fun f ↦ by
    have hinner : ∀ i : Fin (m - r),
        (∑ x : Fin r, if i.1 = x.1 then f i x else 0) =
          if hi : i.1 < r then f i ⟨i.1, hi⟩ else 0 := fun i ↦ by
      by_cases hi : i.1 < r
      · simp only [hi, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp
        · intro x _ hx; have hne : i.1 ≠ x.1 := fun h ↦ hx (Fin.ext h.symm); simp [hne]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      · simp only [hi, ↓reduceDIte]; refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne : i.1 ≠ x.1 := fun h ↦ hi (h ▸ x.2); simp [hne]
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m - r) ↦ i.1 < r)]
    have hzero : (∑ x ∈ Finset.univ.filter (fun i : Fin (m - r) ↦ ¬ i.1 < r),
        if hi : x.1 < r then f x ⟨x.1, hi⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hnot : ¬ x.1 < r := (Finset.mem_filter.mp hx).2; simp [hnot]
    rw [hzero, add_zero]
    refine Finset.sum_nbij'
      (fun i : Fin (m - r) ↦ if hi : i.1 < r then
        ⟨i.1, Nat.lt_min.mpr ⟨i.2, hi⟩⟩ else ⟨0, hmnr_pos⟩)
      (fun k : Fin (min (m - r) r) ↦ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩)
      (fun i hi ↦ by have hi' : i.1 < r := (Finset.mem_filter.mp hi).2; ext; simp [hi'])
      (fun k _ ↦ by
        have hk : k.1 < r := Nat.lt_of_lt_of_le k.2 (min_le_right _ _); ext; simp [hk])
      (fun i hi ↦ by have hi' : i.1 < r := (Finset.mem_filter.mp hi).2; simp [hi'])
  have hM₂_00 : M₂ i0m j0r = 2 * ∑ k : Fin (min (m - r) r), (D.s k / (1 + D.s k ^ 2)) *
        M₁ t₀ i0m ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ *
        M₁ t₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left _ _)⟩ j0r := by
    rw [hM₂_eq]; simp only [Matrix.smul_apply, smul_eq_mul]; congr 1
    let Dinv : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j : Fin r ↦ ((1 : ℝ) + μ j ^ 2)⁻¹)
    have hmul4 : (M₁ t₀ * Dinv * (M t₀)ᵀ * M₁ t₀) i0m j0r =
          ∑ i : Fin (m - r), ∑ x : Fin r,
            if i.1 = x.1 then (μ x / (1 + μ x ^ 2)) * M₁ t₀ i0m x * M₁ t₀ i j0r else 0 := by
      rw [Matrix.mul_apply]
      calc ∑ i : Fin (m - r), (M₁ t₀ * Dinv * (M t₀)ᵀ) i0m i * M₁ t₀ i j0r
          = ∑ i : Fin (m - r), ∑ x : Fin r,
              (M₁ t₀ i0m x * (1 + μ x ^ 2)⁻¹ * (M t₀) i x) * M₁ t₀ i j0r := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            congr 1; rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_eq_single x]
            · simp [Dinv]
            · intro y _ hy; simp [Dinv, hy]
            · intro hm'; exact (hm' (Finset.mem_univ _)).elim
        _ = ∑ i : Fin (m - r), ∑ x : Fin r,
              if i.1 = x.1 then (μ x / (1 + μ x ^ 2)) * M₁ t₀ i0m x * M₁ t₀ i j0r else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hM0, Matrix.FullSVD.sigmaMatrix_apply]
            split_ifs with hx
            · have hxm : x.1 < m - r := hx ▸ i.2
              have hμ_eq : μ x = D.s ⟨i.1, Nat.lt_min.mpr ⟨i.2, hx.symm ▸ x.2⟩⟩ := by
                simp only [μ, hxm, ↓reduceDIte]; congr 1; exact Fin.ext hx.symm
              rw [hμ_eq]; ring
            · simp
    rw [hmul4, hsum_diag_collapse]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_mr : k.1 < m - r := Nat.lt_of_lt_of_le k.2 (min_le_left _ _)
    have hμk : μ ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right _ _)⟩ = D.s k := by simp [μ, hk_mr]
    rw [hμk]
  have hM₁_col0 : ∀ i : Fin (m - r), M₁ t₀ i j0r = 0 :=
    affineChart_M₁_col0_eq_zero hr hm ht₀ hlam1_pos hlam1_lt_one D hD.2.2.1 hD.2.2.2.1 hDs0
      M M₁ M₂ hM_d_near hM₁_d hM0 hM_norm_le hM₂_00
  have hT₁_eq : T₁ t₀ = D.U * M₁ t₀ * D.Vᵀ := by
    have hL : D.U * M₁ t₀ * D.Vᵀ = (D.U * D.Uᵀ) * T₁ t₀ * (D.V * D.Vᵀ) := by
      simp only [M₁, Matrix.mul_assoc]
    rw [hL, hDU_mul, hDV_mul, Matrix.one_mul, Matrix.mul_one]
  exact affineChart_contradiction_from_null_col0 hr hm hφ0 hφψ hψ hp G U rfl Ucompl hUV
    hDU_orth hDV_orth hD hA_det0 hγ_W hγ'_W hA'inv hT₁_eq hlam1_pos hDs0 hM₁_col0

end ChartMaximumContradiction

end Papers.arxiv_2102_00937
