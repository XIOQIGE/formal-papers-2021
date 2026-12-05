module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Girotti, Ioannis Mitliagkas,
   Gauthier Gidel, "Convergence Analysis and Implicit Regularization of Feedback Alignment for
   Deep Linear Networks", arXiv:2110.10815 (v1), https://arxiv.org/abs/2110.10815. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10815.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Convergence Analysis of 2-Layer Continuous Scalar Feedback Alignment

Global existence, uniqueness, conservation laws, monotonicity, implicit integral equations, and
exponential/algebraic convergence rates for the 2-layer continuous scalar Feedback Alignment (FA)
ODE system from `arXiv:2110.10815v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_10815.scalarFA_conservation`,
  `Papers.arxiv_2110_10815.scalarFA_unique_on_Ici`,
  `Papers.arxiv_2110_10815.exists_unique_scalarFASol`,
  `Papers.arxiv_2110_10815.scalarFASol`: conservation law, uniqueness, global existence,
  boundedness, convergence, and canonical solution selector on `[0, ∞)`.
- `Papers.arxiv_2110_10815.prop_t1_monotone`,
  `Papers.arxiv_2110_10815.scalarFA_implicit_eq_zeroK`,
  `Papers.arxiv_2110_10815.fa_conv_scalar`,
  `Papers.arxiv_2110_10815.fa_conv_scalar_sharp`,
  `Papers.arxiv_2110_10815.scalarFA_zero_signal_explicit`: zero-integration-constant (`K = 0`)
  monotonicity, convexity, transcendental implicit equation (`λ ≠ 0`), exponential convergence
  rates, and explicit algebraic `Θ(t^{-3/2})` decay (`λ = 0`).
- `Papers.arxiv_2110_10815.prop_t1_k_monotone`,
  `Papers.arxiv_2110_10815.scalarFA_implicit_eq_posDisc`,
  `Papers.arxiv_2110_10815.scalarFA_posDisc_exp_rate`,
  `Papers.arxiv_2110_10815.scalarFA_discriminant_zero_monotone`,
  `Papers.arxiv_2110_10815.volume_discriminant_zero_eq_zero`,
  `Papers.arxiv_2110_10815.fa_conv_general`: general `K ∈ ℝ` analysis (`Δ > 0`, `Δ < 0`,
  `Δ = 0`), Lebesgue-null exceptional set, and almost-everywhere exponential convergence.

## Source correspondence

- `scalar.tex` (`arXiv:2110.10815v1`, ``,
  ``): `fa_conv_scalar`, `fa_conv_general`.
- `app_FAconv_scalar.tex` (`arXiv:2110.10815v1`,
  ``, ``): `scalarFA_conservation`,
  `prop_t1_monotone`, `scalarFA_implicit_eq_zeroK`, `fa_conv_scalar_sharp`,
  `scalarFA_zero_signal_explicit`.
- `app_FAconv_scalarK.tex` (`arXiv:2110.10815v1`,
  ``, ``): `prop_t1_k_monotone`,
  `scalarFA_implicit_eq_posDisc`, `scalarFA_posDisc_exp_rate`,
  `scalarFA_discriminant_zero_monotone`, `volume_discriminant_zero_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_10815

open Filter MeasureTheory Real Set Topology

/-! ### 1. Shared Helpers, Conservation Law, and Uniqueness -/

private lemma const_on_Ici {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), f t = f 0 := by
  have hfc : ContinuousOn f (Ici 0) := fun t ht ↦ (hf t ht).continuousWithinAt
  have hi : ∀ t ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt f 0 (interior (Ici 0)) t :=
    fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset
  exact fun t ht ↦ le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hfc hi (fun _ _ ↦ le_rfl)
      self_mem_Ici ht ht)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hfc hi (fun _ _ ↦ le_rfl)
      self_mem_Ici ht ht)

private lemma cubic_prod_sub_bound {d K r B x : ℝ} (hd : 0 < d) (hx : |x| ≤ B) :
    |(x ^ 2 + x * r + r ^ 2) / (2 * d) + K| ≤ (B ^ 2 + B * |r| + r ^ 2) / (2 * d) + |K| := by
  have h1 : |x ^ 2 + x * r + r ^ 2| ≤ B ^ 2 + B * |r| + r ^ 2 := by
    have hsq : x ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (hx.trans (le_abs_self B))
    have hmr : |x| * |r| ≤ B * |r| := mul_le_mul_of_nonneg_right hx (abs_nonneg r)
    calc |x ^ 2 + x * r + r ^ 2|
        ≤ |x ^ 2 + x * r| + |r ^ 2| := abs_add_le _ _
      _ ≤ |x ^ 2| + |x * r| + |r ^ 2| := by gcongr; exact abs_add_le _ _
      _ = x ^ 2 + |x| * |r| + r ^ 2 := by rw [abs_pow, sq_abs, abs_mul, abs_pow, sq_abs]
      _ ≤ B ^ 2 + B * |r| + r ^ 2 := by linarith
  calc |(x ^ 2 + x * r + r ^ 2) / (2 * d) + K|
      ≤ |(x ^ 2 + x * r + r ^ 2) / (2 * d)| + |K| := abs_add_le _ _
    _ = |x ^ 2 + x * r + r ^ 2| / (2 * d) + |K| := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * d)]
    _ ≤ (B ^ 2 + B * |r| + r ^ 2) / (2 * d) + |K| := by gcongr

private noncomputable def cubicDrift (d K lam x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (x ^ 3 + 2 * d * K * x - 2 * d * lam)

private lemma continuous_cubicDrift (d K lam : ℝ) : Continuous (cubicDrift d K lam) := by
  unfold cubicDrift; fun_prop

private lemma cubicDrift_lip (d K lam R : ℝ) (hR : 0 ≤ R) :
    LipschitzOnWith ⟨(3 * R ^ 2 + |2 * d * K|) / 2, by positivity⟩
      (cubicDrift d K lam) (Icc (-R) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, cubicDrift, cubicDrift,
    show -(1 / 2 : ℝ) * (x ^ 3 + 2 * d * K * x - 2 * d * lam) -
      -(1 / 2 : ℝ) * (y ^ 3 + 2 * d * K * y - 2 * d * lam) =
      -((x ^ 2 + x * y + y ^ 2 + 2 * d * K) / 2) * (x - y) by ring,
    abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hxR : |x| ≤ R := abs_le.mpr hx
  have hyR : |y| ≤ R := abs_le.mpr hy
  have hbd : |x ^ 2 + x * y + y ^ 2 + 2 * d * K| ≤ 3 * R ^ 2 + |2 * d * K| :=
    calc |x ^ 2 + x * y + y ^ 2 + 2 * d * K|
        ≤ |x ^ 2 + x * y + y ^ 2| + |2 * d * K| := abs_add_le _ _
      _ ≤ (|x ^ 2| + |x * y| + |y ^ 2|) + |2 * d * K| := by
          gcongr; exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 3 * R ^ 2 + |2 * d * K| := by
          rw [abs_pow, abs_mul, abs_pow]; nlinarith [abs_nonneg x, abs_nonneg y]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbd (by norm_num)) (abs_nonneg _)

/-- Conservation law and reduced cubic ODE for any solution `(θ₁, θ₂)` of `isScalarFASol d lam`:
`θ₂ t = θ₁ t ^ 2 / (2 * d) + K` and `θ₁'(t) = -(1/2) * (θ₁ t ^ 3 + 2 d K θ₁ t - 2 d λ)` on
`[0, ∞)`, where `K = faIntegrationConst d (θ₁ 0) (θ₂ 0)`. -/
theorem scalarFA_conservation {d lam : ℝ} (hd : 0 < d) {θ₁ θ₂ : ℝ → ℝ}
    (hsol : isScalarFASol d lam θ₁ θ₂) :
    let K := faIntegrationConst d (θ₁ 0) (θ₂ 0)
    (∀ t ∈ Ici (0 : ℝ), θ₂ t = θ₁ t ^ 2 / (2 * d) + K) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt θ₁ (-(1 / 2 : ℝ) * (θ₁ t ^ 3 + 2 * d * K * θ₁ t - 2 * d * lam))
          (Ici 0) t := by
  intro K
  rw [isScalarFASol_def] at hsol
  have hd0 : d ≠ 0 := hd.ne'
  have hconst := const_on_Ici fun t ht ↦ by
    obtain ⟨h1, h2⟩ := hsol t ht
    have hsq : HasDerivWithinAt (fun τ ↦ θ₁ τ ^ 2 / (2 * d))
        ((lam - θ₂ t * θ₁ t) * θ₁ t) (Ici 0) t := by
      convert (h1.pow 2).div_const (2 * d) using 1; field_simp [hd0]; ring
    exact (h2.sub hsq).congr_deriv (sub_self _)
  have hθ₂ : ∀ t ∈ Ici (0 : ℝ), θ₂ t = θ₁ t ^ 2 / (2 * d) + K := fun t ht ↦ by
    have h := hconst t ht; simp only [Pi.sub_apply] at h; dsimp only [K]
    rw [faIntegrationConst_def]; linarith
  refine ⟨hθ₂, fun t ht ↦ ?_⟩
  convert (hsol t ht).1 using 1
  rw [hθ₂ t ht]; field_simp [hd0]; ring

private lemma cubic_unique_Icc {d K lam a b : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (cubicDrift d K lam (f t)) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (cubicDrift d K lam (g t)) (Icc a b) t)
    (ha : f a = g a) : EqOn f g (Icc a b) := by
  by_cases hab : a ≤ b
  · have hfc : ContinuousOn f (Icc a b) := fun t ht ↦ (hf t ht).continuousWithinAt
    have hgc : ContinuousOn g (Icc a b) := fun t ht ↦ (hg t ht).continuousWithinAt
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
    set R := max (max M₁ M₂) 0
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ cubicDrift d K lam)
      (s := fun _ ↦ Icc (-R) R) (fun _ _ ↦ cubicDrift_lip d K lam R (le_max_right _ _))
      hfc (fun t ht ↦ (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
      (fun t ht ↦ abs_le.mp ((by simpa [Real.norm_eq_abs] using hM₁ t (Ico_subset_Icc_self ht) :
        |f t| ≤ M₁).trans ((le_max_left _ _).trans (le_max_left _ _))))
      hgc (fun t ht ↦ (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
      (fun t ht ↦ abs_le.mp ((by simpa [Real.norm_eq_abs] using hM₂ t (Ico_subset_Icc_self ht) :
        |g t| ≤ M₂).trans ((le_max_right _ _).trans (le_max_left _ _)))) ha
  · exact fun t ht ↦ absurd (ht.1.trans ht.2) hab

/-- Uniqueness of solutions to `isScalarFASol d lam` on `[0, ∞)` given `(θ₁ 0, θ₂ 0)`. -/
theorem scalarFA_unique_on_Ici {d lam : ℝ} (hd : 0 < d) {θ₁ θ₂ φ₁ φ₂ : ℝ → ℝ}
    (hθ : isScalarFASol d lam θ₁ θ₂) (hφ : isScalarFASol d lam φ₁ φ₂)
    (h0₁ : θ₁ 0 = φ₁ 0) (h0₂ : θ₂ 0 = φ₂ 0) :
    EqOn θ₁ φ₁ (Ici 0) ∧ EqOn θ₂ φ₂ (Ici 0) := by
  have hθc := scalarFA_conservation hd hθ
  have hφc := scalarFA_conservation hd hφ
  have hK : faIntegrationConst d (θ₁ 0) (θ₂ 0) = faIntegrationConst d (φ₁ 0) (φ₂ 0) := by
    rw [h0₁, h0₂]
  have heq₁ : EqOn θ₁ φ₁ (Ici 0) := fun t ht ↦
    cubic_unique_Icc (d := d) (K := faIntegrationConst d (θ₁ 0) (θ₂ 0)) (lam := lam)
      (a := 0) (b := t) (fun τ hτ ↦ (hθc.2 τ hτ.1).mono Icc_subset_Ici_self)
      (fun τ hτ ↦ hK ▸ (hφc.2 τ hτ.1).mono Icc_subset_Ici_self) h0₁ ⟨ht, le_rfl⟩
  exact ⟨heq₁, fun t ht ↦ by rw [hθc.1 t ht, hφc.1 t ht, heq₁ ht, hK]⟩

/-! ### 2. Global Existence via Clamped Picard–Lindelöf and A Priori Bounds -/

private lemma exists_cubic_barrier (d K lam θ₁₀ : ℝ) :
    ∃ B > 0, |θ₁₀| < B ∧ cubicDrift d K lam B < 0 ∧ 0 < cubicDrift d K lam (-B) := by
  set B := max (max (|θ₁₀| + 1) (2 * |d * K| + 2 * |d * lam| + 2)) 2
  have hB2 : 2 ≤ B := le_max_right _ _
  have hDKB : 2 * |d * K| + 2 * |d * lam| + 2 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB2ge : 2 * |d * K| * B + 2 * |d * lam| < B ^ 3 := by
    have h1 : 2 * |d * K| ≤ B - 2 := by linarith [abs_nonneg (d * lam)]
    have h2 : 2 * |d * lam| ≤ B := by linarith [abs_nonneg (d * K)]
    have hsq_le_cub : B ^ 2 ≤ B ^ 3 :=
      calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
        _ ≤ B ^ 2 * B := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg B)
        _ = B ^ 3 := by ring
    have hquad : 2 * |d * K| * B + 2 * |d * lam| < B ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ B)]
    linarith
  refine ⟨B, by linarith, lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _)),
    ?_, ?_⟩
  · rw [cubicDrift]
    have : -(2 * |d * K| * B) ≤ 2 * d * K * B := by nlinarith [neg_abs_le (d * K)]
    have : 2 * d * lam ≤ 2 * |d * lam| := by linarith [le_abs_self (d * lam)]
    linarith
  · rw [cubicDrift,
      show (-B) ^ 3 + 2 * d * K * (-B) - 2 * d * lam = -(B ^ 3 + 2 * d * K * B + 2 * d * lam)
        by ring]
    have : -(2 * |d * K| * B) ≤ 2 * d * K * B := by nlinarith [neg_abs_le (d * K)]
    have : -(2 * |d * lam|) ≤ 2 * d * lam := by linarith [neg_abs_le (d * lam)]
    linarith

private lemma exists_cubic_sol_Icc (d K lam θ₁₀ : ℝ) {B : ℝ} (hB : 0 < B)
    (hθB : |θ₁₀| < B) (hpos : cubicDrift d K lam B < 0) (hneg : 0 < cubicDrift d K lam (-B))
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ f : ℝ → ℝ, f 0 = θ₁₀ ∧ (∀ t ∈ Icc 0 T, |f t| < B) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt f (cubicDrift d K lam (f t)) (Icc 0 T) t := by
  let clamp : ℝ → ℝ := fun x ↦ max (-B) (min B x)
  let g : ℝ → ℝ := fun x ↦ cubicDrift d K lam (clamp x)
  have hcm : ∀ x, clamp x ∈ Icc (-B) B := fun x ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hceq : ∀ {x}, |x| ≤ B → clamp x = x := fun hx ↦ by
    have h := abs_le.mp hx; simp only [clamp, min_eq_right h.2, max_eq_right h.1]
  have hclip : LipschitzWith 1 clamp :=
    ((LipschitzWith.const (-B)).max ((LipschitzWith.const B).min LipschitzWith.id)).weaken
      (by norm_num)
  set K₀ : NNReal := ⟨(3 * B ^ 2 + |2 * d * K|) / 2, by positivity⟩
  have hglip : LipschitzWith K₀ g := LipschitzWith.of_dist_le_mul fun x y ↦
    ((cubicDrift_lip d K lam B hB.le).dist_le_mul _ (hcm x) _ (hcm y)).trans
      (mul_le_mul_of_nonneg_left (by simpa using hclip.dist_le_mul x y) K₀.coe_nonneg)
  set L₀ : NNReal := ⟨(B ^ 3 + |2 * d * K| * B + |2 * d * lam|) / 2 + 1, by positivity⟩
  have hgbd : ∀ x, ‖g x‖ ≤ (L₀ : ℝ) := fun x ↦ by
    set y := clamp x
    have hy : |y| ≤ B := abs_le.mpr (hcm x)
    rw [Real.norm_eq_abs]; dsimp only [g, cubicDrift]
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htri : |y ^ 3 + 2 * d * K * y - 2 * d * lam| ≤
        B ^ 3 + |2 * d * K| * B + |2 * d * lam| :=
      calc |y ^ 3 + 2 * d * K * y - 2 * d * lam|
          ≤ |y ^ 3 + 2 * d * K * y| + |2 * d * lam| := abs_sub _ _
        _ ≤ |y| ^ 3 + |2 * d * K| * |y| + |2 * d * lam| := by
            gcongr; rw [← abs_pow, ← abs_mul]; exact abs_add_le _ _
        _ ≤ B ^ 3 + |2 * d * K| * B + |2 * d * lam| := by gcongr
    change (1 / 2 : ℝ) * |y ^ 3 + 2 * d * K * y - 2 * d * lam| ≤
      (B ^ 3 + |2 * d * K| * B + |2 * d * lam|) / 2 + 1
    linarith
  have hpl : IsPicardLindelof (fun _ ↦ g) (tmin := 0) (tmax := T) ⟨0, ⟨le_rfl, hT⟩⟩
      θ₁₀ (L₀ * Real.toNNReal (T + 1)) 0 L₀ K₀ :=
    IsPicardLindelof.of_time_independent (fun x _ ↦ hgbd x) hglip.lipschitzOnWith (by
      simp only [sub_zero, max_eq_left hT, NNReal.coe_zero, NNReal.coe_mul,
        Real.coe_toNNReal (T + 1) (by linarith)]
      nlinarith [L₀.coe_nonneg])
  obtain ⟨f, hf0, hfd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hstay : ∀ t ∈ Icc 0 T, |f t| < B := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ht₁, hge⟩ := hnot
    have hfc : ContinuousOn f (Icc 0 T) := fun t ht ↦ (hfd t ht).continuousWithinAt
    set S := Icc 0 T ∩ (fun t ↦ |f t|) ⁻¹' Ici B
    have hSc : IsClosed S :=
      (continuous_abs.comp_continuousOn hfc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSb : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    set t₀ := sInf S
    have ht₀ : t₀ ∈ S := hSc.csInf_mem ⟨t₁, ht₁, hge⟩ hSb
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1.1 fun h ↦ by
      have hB0 : B ≤ |f 0| := h ▸ ht₀.2; rw [hf0] at hB0; linarith
    have hbef : ∀ τ ∈ Ico 0 t₀, |f τ| < B := fun τ hτ ↦ by
      by_contra h; push Not at h
      exact absurd (csInf_le hSb ⟨⟨hτ.1, hτ.2.le.trans ht₀.1.2⟩, h⟩) (not_le_of_gt hτ.2)
    have hne : (𝓝[Ico 0 t₀] t₀).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht₀_pos]; infer_instance
    have hft₀ : |f t₀| = B := le_antisymm
      (le_of_tendsto ((continuous_abs.comp_continuousOn hfc t₀ ht₀.1).mono_left
        (nhdsWithin_mono t₀ fun τ (hτ : τ ∈ Ico 0 t₀) ↦ ⟨hτ.1, hτ.2.le.trans ht₀.1.2⟩))
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hbef τ hτ).le)) ht₀.2
    have hsub : Ico 0 t₀ ⊆ Icc 0 T \ {t₀} := fun τ hτ ↦ ⟨⟨hτ.1, hτ.2.le.trans ht₀.1.2⟩, hτ.2.ne⟩
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp (hfd t₀ ht₀.1)).mono_left
      (nhdsWithin_mono t₀ hsub)
    rw [show g (f t₀) = cubicDrift d K lam (f t₀) from by simp only [g, hceq hft₀.le]] at hslope
    rcases eq_or_eq_neg_of_abs_eq hft₀ with hEq | hEq
    · rw [hEq] at hslope
      have hge0 : 0 ≤ cubicDrift d K lam B := ge_of_tendsto hslope
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ by
          rw [slope_def_field]
          exact (div_pos_of_neg_of_neg (by linarith [(abs_lt.mp (hbef τ hτ)).2, hEq])
            (sub_neg.mpr hτ.2)).le)
      linarith
    · rw [hEq] at hslope
      have hle0 : cubicDrift d K lam (-B) ≤ 0 := le_of_tendsto hslope
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ by
          rw [slope_def_field]
          exact (div_neg_of_pos_of_neg (by linarith [(abs_lt.mp (hbef τ hτ)).1, hEq])
            (sub_neg.mpr hτ.2)).le)
      linarith
  exact ⟨f, hf0, hstay, fun t ht ↦ by simpa only [g, hceq (hstay t ht).le] using hfd t ht⟩

private lemma exists_cubic_sol_Ici (d K lam θ₁₀ : ℝ) :
    ∃ f : ℝ → ℝ, f 0 = θ₁₀ ∧ (∃ B > 0, ∀ t ∈ Ici (0 : ℝ), |f t| < B) ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (cubicDrift d K lam (f t)) (Ici 0) t := by
  obtain ⟨B, hB, hθB, hpos, hneg⟩ := exists_cubic_barrier d K lam θ₁₀
  choose F hF0 hFbd hFd using fun n : ℕ ↦
    exists_cubic_sol_Icc d K lam θ₁₀ hB hθB hpos hneg (n + 1 : ℕ) (Nat.cast_nonneg _)
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (F m) (F n) (Icc (0 : ℝ) (m + 1 : ℕ)) := fun m n hmn ↦
    cubic_unique_Icc (hFd m)
      (fun t ht ↦ (hFd n t ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩).mono
        (Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)))
      (by rw [hF0 m, hF0 n])
  let f : ℝ → ℝ := fun t ↦ F (Nat.floor (max t 0)) t
  have hfeq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n + 1 : ℕ), f t = F n t := fun n t ht ↦ by
    set m := Nat.floor (max t 0)
    have htm : t ≤ (m + 1 : ℕ) := by
      have h1 : max t 0 < (m : ℝ) + 1 := Nat.lt_floor_add_one (max t 0)
      rw [max_eq_left ht.1] at h1
      push_cast; linarith
    rcases le_total m n with hmn | hnm
    · exact hagree m n hmn ⟨ht.1, htm⟩
    · exact (hagree n m hnm ht).symm
  refine ⟨f, by rw [hfeq 0 0 ⟨le_rfl, by norm_num⟩, hF0 0],
    ⟨B, hB, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have htn : t ∈ Icc (0 : ℝ) (Nat.floor t + 1 : ℕ) :=
      ⟨ht, by have := Nat.lt_floor_add_one t; push_cast; linarith⟩
    rw [hfeq (Nat.floor t) t htn]; exact hFbd _ t htn
  · set n := Nat.floor t + 1
    have hlt : t < (n + 1 : ℕ) := by have := Nat.lt_floor_add_one t; push_cast [n]; linarith
    have hnhds : Icc (0 : ℝ) (n + 1 : ℕ) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_nhdsWithin.mpr ⟨Iio (n + 1 : ℕ), isOpen_Iio, hlt, fun τ hτ ↦ ⟨hτ.2, hτ.1.le⟩⟩
    have hd_fn : HasDerivWithinAt (F n) (cubicDrift d K lam (f t)) (Ici 0) t := by
      rw [hfeq n t ⟨ht, hlt.le⟩]; exact (hFd n t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin hnhds
    exact hd_fn.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun τ hτ ↦ hfeq n τ hτ)
      (hfeq n t ⟨ht, hlt.le⟩)

private lemma cubic_no_crossing {d K lam r : ℝ} (hr : cubicDrift d K lam r = 0)
    {f : ℝ → ℝ} (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (cubicDrift d K lam (f t)) (Ici 0) t) :
    (f 0 = r → ∀ t ∈ Ici (0 : ℝ), f t = r) ∧
    (r < f 0 → ∀ t ∈ Ici (0 : ℝ), r < f t) ∧
    (f 0 < r → ∀ t ∈ Ici (0 : ℝ), f t < r) := by
  have hc_sol : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun _ : ℝ ↦ r) (cubicDrift d K lam r) (Ici 0) t :=
    fun t _ ↦ hr.symm ▸ hasDerivWithinAt_const t (Ici 0) r
  have heq : f 0 = r → ∀ t ∈ Ici (0 : ℝ), f t = r := fun h0 t ht ↦
    cubic_unique_Icc (a := 0) (b := t) (fun τ hτ ↦ (hf τ hτ.1).mono Icc_subset_Ici_self)
      (fun τ hτ ↦ (hc_sol τ hτ.1).mono Icc_subset_Ici_self) h0 ⟨ht, le_rfl⟩
  have hne : f 0 ≠ r → ∀ t ∈ Ici (0 : ℝ), f t ≠ r := fun h0 t ht hft ↦ by
    have h1 : ∀ τ ∈ Icc 0 t, HasDerivWithinAt (fun s ↦ f (t - s))
        (-cubicDrift d K lam (f (t - τ))) (Icc 0 t) τ := fun τ hτ ↦ by
      have hc := (hf (t - τ) (sub_nonneg.mpr hτ.2)).comp τ
        ((hasDerivWithinAt_id τ (Icc 0 t)).const_sub t)
        (fun s (hs : s ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2)
      exact hc.congr_deriv (by ring)
    have hfc : ContinuousOn (fun s ↦ f (t - s)) (Icc 0 t) := fun τ hτ ↦ (h1 τ hτ).continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
    set R := max (max M |r|) 0
    have hlip : LipschitzOnWith ⟨(3 * R ^ 2 + |2 * d * K|) / 2, by positivity⟩
        (fun x ↦ -cubicDrift d K lam x) (Icc (-R) R) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Real.dist_eq, show -cubicDrift d K lam x - -cubicDrift d K lam y =
        -(cubicDrift d K lam x - cubicDrift d K lam y) by ring, abs_neg, ← Real.dist_eq]
      exact (cubicDrift_lip d K lam R (le_max_right _ _)).dist_le_mul x hx y hy
    have hrev := ODE_solution_unique_of_mem_Icc_right (v := fun _ x ↦ -cubicDrift d K lam x)
      (s := fun _ ↦ Icc (-R) R) (fun _ _ ↦ hlip) hfc
      (fun τ hτ ↦ (h1 τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc_left hτ.1)))
      (fun τ hτ ↦ abs_le.mp ((by simpa [Real.norm_eq_abs] using hM τ (Ico_subset_Icc_self hτ) :
        |f (t - τ)| ≤ M).trans ((le_max_left _ _).trans (le_max_left _ _))))
      continuousOn_const (fun τ _ ↦ by rw [hr, neg_zero]; exact hasDerivWithinAt_const τ (Ici τ) r)
      (fun _ _ ↦ abs_le.mp ((le_max_right M |r|).trans (le_max_left _ _)))
      (by simpa using hft) ⟨ht, le_rfl⟩
    simp only [sub_self] at hrev; exact h0 hrev
  have hfc : ContinuousOn f (Ici 0) := fun t ht ↦ (hf t ht).continuousWithinAt
  refine ⟨heq, fun hgt t ht ↦ ?_, fun hlt t ht ↦ ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' ht (hfc.mono Icc_subset_Ici_self) ⟨hle, hgt.le⟩
    exact hne hgt.ne' c hc.1 hce
  · by_contra hge; push Not at hge
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc ht (hfc.mono Icc_subset_Ici_self) ⟨hlt.le, hge⟩
    exact hne hlt.ne c hc.1 hce

private lemma cubic_tendsto_root {d K lam : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (cubicDrift d K lam (f t)) (Ici 0) t)
    (hbdd : ∃ B > 0, ∀ t ∈ Ici (0 : ℝ), |f t| < B) :
    ∃ r : ℝ, cubicDrift d K lam r = 0 ∧ Tendsto f atTop (𝓝 r) := by
  have hfc : ContinuousOn f (Ici 0) := fun t ht ↦ (hf t ht).continuousWithinAt
  by_cases h0 : cubicDrift d K lam (f 0) = 0
  · exact ⟨f 0, h0, tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨0, fun t ht ↦ ((cubic_no_crossing h0 hf).1 rfl t ht).symm⟩)⟩
  · have hne : ∀ t ∈ Ici (0 : ℝ), cubicDrift d K lam (f t) ≠ 0 := fun t ht hroot ↦ by
      have hc := cubic_no_crossing hroot hf
      rcases lt_trichotomy (f 0) (f t) with h | h | h
      · exact absurd (hc.2.2 h t ht) (lt_irrefl _)
      · exact h0 (h ▸ hroot)
      · exact absurd (hc.2.1 h t ht) (lt_irrefl _)
    have hcd : ContinuousOn (fun t ↦ cubicDrift d K lam (f t)) (Ici 0) :=
      (continuous_cubicDrift d K lam).comp_continuousOn hfc
    obtain ⟨B, _, hB⟩ := hbdd
    have hlim_ex : ∃ r : ℝ, Tendsto f atTop (𝓝 r) := by
      rcases lt_or_gt_of_ne h0 with hneg0 | hpos0
      · have hneg : ∀ t ∈ Ici (0 : ℝ), cubicDrift d K lam (f t) < 0 := fun t ht ↦ by
          by_contra h; push Not at h
          obtain ⟨c, hc, hce⟩ := intermediate_value_Icc ht (hcd.mono Icc_subset_Ici_self)
            ⟨hneg0.le, h⟩
          exact hne c hc.1 hce
        have hsa := strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) hfc
          (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset)
          (fun t ht ↦ hneg t (interior_subset ht))
        let g : ℝ → ℝ := fun t ↦ f (max t 0)
        have hga : Antitone g := fun a b hab ↦ by
          by_cases h : max a 0 = max b 0
          · simp [g, h]
          · exact (hsa (le_max_right a 0) (le_max_right b 0)
              (lt_of_le_of_ne (max_le_max_right 0 hab) h)).le
        refine ⟨⨅ t, g t, (tendsto_atTop_ciInf hga ⟨-B, by
          rintro _ ⟨t, rfl⟩; exact (abs_lt.mp (hB (max t 0) (le_max_right t 0))).1.le⟩).congr'
          (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by simp [g, max_eq_left ht]⟩)⟩
      · have hpos : ∀ t ∈ Ici (0 : ℝ), 0 < cubicDrift d K lam (f t) := fun t ht ↦ by
          by_contra h; push Not at h
          obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' ht (hcd.mono Icc_subset_Ici_self)
            ⟨h, hpos0.le⟩
          exact hne c hc.1 hce
        have hsm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hfc
          (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset)
          (fun t ht ↦ hpos t (interior_subset ht))
        let g : ℝ → ℝ := fun t ↦ f (max t 0)
        have hgm : Monotone g := fun a b hab ↦ by
          by_cases h : max a 0 = max b 0
          · simp [g, h]
          · exact (hsm (le_max_right a 0) (le_max_right b 0)
              (lt_of_le_of_ne (max_le_max_right 0 hab) h)).le
        refine ⟨⨆ t, g t, (tendsto_atTop_ciSup hgm ⟨B, by
          rintro _ ⟨t, rfl⟩; exact (abs_lt.mp (hB (max t 0) (le_max_right t 0))).2.le⟩).congr'
          (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by simp [g, max_eq_left ht]⟩)⟩
    obtain ⟨r, hr⟩ := hlim_ex
    refine ⟨r, ?_, hr⟩
    by_contra hdr
    have hdiff0 : Tendsto (fun n : ℕ ↦ f ((n : ℝ) + 1) - f (n : ℝ)) atTop (𝓝 0) := by
      simpa using (hr.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
        (hr.comp tendsto_natCast_atTop_atTop)
    have hdrift_lim := ((continuous_cubicDrift d K lam).tendsto r).comp hr
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hdrift_lim.eventually (Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr hdr))))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (hdiff0.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos (abs_pos.mpr hdr))))
    set n := max M (Nat.ceil (max N 0))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f (fun τ ↦ cubicDrift d K lam (f τ))
      (by linarith : (n : ℝ) < (n : ℝ) + 1) (hfc.mono fun τ hτ ↦ hn0.trans hτ.1)
      (fun τ hτ ↦ (hf τ (hn0.trans hτ.1.le)).hasDerivAt (Ici_mem_nhds (lt_of_le_of_lt hn0 hτ.1)))
    have hclose : |cubicDrift d K lam (f c) - cubicDrift d K lam r| < |cubicDrift d K lam r| / 2 :=
      hN c ((le_max_left N 0).trans (((Nat.le_ceil _).trans
        (by exact_mod_cast le_max_right M _)).trans hc.1.le))
    have hsmall : |f ((n : ℝ) + 1) - f (n : ℝ)| < |cubicDrift d K lam r| / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hM n (le_max_left _ _)
    rw [add_sub_cancel_left, div_one] at hce
    rw [← hce] at hsmall
    have htri := abs_sub_abs_le_abs_sub (cubicDrift d K lam r) (cubicDrift d K lam (f c))
    rw [abs_sub_comm] at hclose
    linarith

/-- Global existence, uniqueness on `[0, ∞)`, boundedness, and convergence `θ₂(t) θ₁(t) → λ`
for the 2-layer scalar Feedback Alignment ODE. -/
theorem exists_unique_scalarFASol {d : ℝ} (hd : 0 < d) (lam θ₁₀ θ₂₀ : ℝ) :
    ∃ θ₁ θ₂ : ℝ → ℝ,
      isScalarFASol d lam θ₁ θ₂ ∧ θ₁ 0 = θ₁₀ ∧ θ₂ 0 = θ₂₀ ∧
      (∃ B > 0, ∀ t ∈ Ici (0 : ℝ), |θ₁ t| ≤ B ∧ |θ₂ t| ≤ B) ∧
      Tendsto (fun t ↦ θ₂ t * θ₁ t) atTop (𝓝 lam) ∧
      ∀ φ₁ φ₂ : ℝ → ℝ, isScalarFASol d lam φ₁ φ₂ → φ₁ 0 = θ₁₀ → φ₂ 0 = θ₂₀ →
        EqOn φ₁ θ₁ (Ici 0) ∧ EqOn φ₂ θ₂ (Ici 0) := by
  set K := faIntegrationConst d θ₁₀ θ₂₀
  obtain ⟨θ₁, hθ₁0, ⟨B₁, hB₁, hθ₁_bd⟩, hθ₁_d⟩ := exists_cubic_sol_Ici d K lam θ₁₀
  let θ₂ : ℝ → ℝ := fun t ↦ θ₁ t ^ 2 / (2 * d) + K
  have hθ₂0 : θ₂ 0 = θ₂₀ := by simp only [θ₂, hθ₁0, K, faIntegrationConst_def]; ring
  have hd0 : d ≠ 0 := hd.ne'
  have hsol : isScalarFASol d lam θ₁ θ₂ := by
    rw [isScalarFASol_def]
    intro t ht
    have h1 : HasDerivWithinAt θ₁ (d * (lam - θ₂ t * θ₁ t)) (Ici 0) t := by
      convert hθ₁_d t ht using 1; simp only [θ₂, cubicDrift]; field_simp [hd0]; ring
    have h2 : HasDerivWithinAt θ₂ ((lam - θ₂ t * θ₁ t) * θ₁ t) (Ici 0) t := by
      convert ((h1.pow 2).div_const (2 * d)).add_const K using 1; field_simp [hd0]; ring
    exact ⟨h1, h2⟩
  obtain ⟨r, hr0, hlim₁⟩ := cubic_tendsto_root hθ₁_d ⟨B₁, hB₁, hθ₁_bd⟩
  have hreq : (r ^ 2 / (2 * d) + K) * r = lam := by
    have : r ^ 3 + 2 * d * K * r - 2 * d * lam = 0 := by rw [cubicDrift] at hr0; linarith
    field_simp [hd0]; linarith
  have hlim_p : Tendsto (fun t ↦ θ₂ t * θ₁ t) atTop (𝓝 lam) := by
    have hcont : Continuous fun x : ℝ ↦ (x ^ 2 / (2 * d) + K) * x := by fun_prop
    have hc := (hcont.tendsto r).comp hlim₁
    rw [hreq] at hc
    exact hc
  set B := max B₁ (B₁ ^ 2 / (2 * d) + |K|)
  refine ⟨θ₁, θ₂, hsol, hθ₁0, hθ₂0, ⟨B, lt_of_lt_of_le hB₁ (le_max_left _ _), fun t ht ↦ ⟨?_, ?_⟩⟩,
    hlim_p, fun φ₁ φ₂ hφ h1 h2 ↦ scalarFA_unique_on_Ici hd hφ hsol (h1.trans hθ₁0.symm)
      (h2.trans hθ₂0.symm)⟩
  · exact (hθ₁_bd t ht).le.trans (le_max_left _ _)
  · calc |θ₁ t ^ 2 / (2 * d) + K|
        ≤ |θ₁ t ^ 2 / (2 * d)| + |K| := abs_add_le _ _
      _ = |θ₁ t| ^ 2 / (2 * d) + |K| := by
          rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < 2 * d)]
      _ ≤ B₁ ^ 2 / (2 * d) + |K| := by
          have : |θ₁ t| ^ 2 ≤ B₁ ^ 2 := by nlinarith [(hθ₁_bd t ht).le, abs_nonneg (θ₁ t)]
          gcongr
      _ ≤ B := le_max_right _ _

/-- Canonical solution `(θ₁, θ₂)` of `isScalarFASol d lam` from `(θ₁₀, θ₂₀)` for `0 < d`. -/
noncomputable def scalarFASol (d lam θ₁₀ θ₂₀ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  if hd : 0 < d then
    (Classical.choose (exists_unique_scalarFASol hd lam θ₁₀ θ₂₀),
      Classical.choose (Classical.choose_spec (exists_unique_scalarFASol hd lam θ₁₀ θ₂₀)))
  else (fun _ ↦ θ₁₀, fun _ ↦ θ₂₀)

/-- `scalarFASol d lam θ₁₀ θ₂₀` solves `isScalarFASol d lam` for every `0 < d`. -/
theorem scalarFASol_isScalarFASol {d : ℝ} (hd : 0 < d) (lam θ₁₀ θ₂₀ : ℝ) :
    isScalarFASol d lam (scalarFASol d lam θ₁₀ θ₂₀).1 (scalarFASol d lam θ₁₀ θ₂₀).2 := by
  simp only [scalarFASol, dite_eq_left hd]
  exact (Classical.choose_spec (Classical.choose_spec
    (exists_unique_scalarFASol hd lam θ₁₀ θ₂₀))).1

/-- Initial condition of `scalarFASol` at `t = 0`. -/
@[simp]
theorem scalarFASol_zero {d : ℝ} (hd : 0 < d) (lam θ₁₀ θ₂₀ : ℝ) :
    (scalarFASol d lam θ₁₀ θ₂₀).1 0 = θ₁₀ ∧ (scalarFASol d lam θ₁₀ θ₂₀).2 0 = θ₂₀ := by
  simp only [scalarFASol, dite_eq_left hd]
  have h := Classical.choose_spec (Classical.choose_spec
    (exists_unique_scalarFASol hd lam θ₁₀ θ₂₀))
  exact ⟨h.2.1, h.2.2.1⟩

/-- Any solution of `isScalarFASol d lam` agrees on `[0, ∞)` with `scalarFASol`. -/
theorem scalarFASol_unique_on_Ici {d lam : ℝ} (hd : 0 < d) {θ₁ θ₂ : ℝ → ℝ}
    (hsol : isScalarFASol d lam θ₁ θ₂) :
    EqOn θ₁ (scalarFASol d lam (θ₁ 0) (θ₂ 0)).1 (Ici 0) ∧
      EqOn θ₂ (scalarFASol d lam (θ₁ 0) (θ₂ 0)).2 (Ici 0) :=
  scalarFA_unique_on_Ici hd hsol (scalarFASol_isScalarFASol hd lam (θ₁ 0) (θ₂ 0))
    (scalarFASol_zero hd lam (θ₁ 0) (θ₂ 0)).1.symm
    (scalarFASol_zero hd lam (θ₁ 0) (θ₂ 0)).2.symm

/-- Reduced cubic ODE derivative of the first component of `scalarFASol` on `[0, ∞)` and
`(0, ∞)`. -/
theorem scalarFASol_fst_hasDerivAt {d : ℝ} (hd : 0 < d) (lam θ₁₀ θ₂₀ : ℝ) :
    let K := faIntegrationConst d θ₁₀ θ₂₀
    let θ₁ := (scalarFASol d lam θ₁₀ θ₂₀).1
    (∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt θ₁ (-(1 / 2 : ℝ) * (θ₁ t ^ 3 + 2 * d * K * θ₁ t - 2 * d * lam))
        (Ici 0) t) ∧
    (∀ t > (0 : ℝ),
      HasDerivAt θ₁ (-(1 / 2 : ℝ) * (θ₁ t ^ 3 + 2 * d * K * θ₁ t - 2 * d * lam)) t) := by
  intro K θ₁
  have h0 := scalarFASol_zero hd lam θ₁₀ θ₂₀
  have hcons := scalarFA_conservation hd (scalarFASol_isScalarFASol hd lam θ₁₀ θ₂₀)
  have hK : faIntegrationConst d ((scalarFASol d lam θ₁₀ θ₂₀).1 0)
      ((scalarFASol d lam θ₁₀ θ₂₀).2 0) = K := by rw [h0.1, h0.2]
  have hIci : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt θ₁ (-(1 / 2 : ℝ) * (θ₁ t ^ 3 + 2 * d * K * θ₁ t - 2 * d * lam))
        (Ici 0) t := fun t ht ↦ hK ▸ hcons.2 t ht
  exact ⟨hIci, fun t ht ↦ (hIci t ht.le).hasDerivAt (Ici_mem_nhds ht)⟩

/-- Boundedness and convergence `θ₂(t) θ₁(t) → λ` of `scalarFASol`. -/
theorem scalarFASol_bounded_and_tendsto {d : ℝ} (hd : 0 < d) (lam θ₁₀ θ₂₀ : ℝ) :
    (∃ B > 0, ∀ t ∈ Ici (0 : ℝ),
      |(scalarFASol d lam θ₁₀ θ₂₀).1 t| ≤ B ∧ |(scalarFASol d lam θ₁₀ θ₂₀).2 t| ≤ B) ∧
    Tendsto (fun t ↦ (scalarFASol d lam θ₁₀ θ₂₀).2 t * (scalarFASol d lam θ₁₀ θ₂₀).1 t)
      atTop (𝓝 lam) := by
  simp only [scalarFASol, dite_eq_left hd]
  have h := Classical.choose_spec (Classical.choose_spec
    (exists_unique_scalarFASol hd lam θ₁₀ θ₂₀))
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-! ### 3. Zero-Integration-Constant Regime (`K = 0`): Monotonicity, Implicit Law, Theorem 2 -/

private lemma rpow_third_cube {a : ℝ} (ha : 0 < a) : (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num

private lemma quad_pos_of_ne_zero {r x : ℝ} (hr : r ≠ 0) : 0 < x ^ 2 + r * x + r ^ 2 := by
  nlinarith [sq_nonneg (x + r / 2), sq_pos_of_ne_zero hr]

private lemma mono_of_deriv_sign {f : ℝ → ℝ} (hfc : ContinuousOn f (Ici 0)) :
    ((∀ t > (0 : ℝ), deriv f t < 0) → StrictAntiOn f (Ici 0)) ∧
    ((∀ t > (0 : ℝ), 0 < deriv f t) → StrictMonoOn f (Ici 0)) :=
  ⟨fun h ↦ strictAntiOn_of_deriv_neg (convex_Ici 0) hfc fun t ht ↦
      h t (by rwa [interior_Ici] at ht),
   fun h ↦ strictMonoOn_of_deriv_pos (convex_Ici 0) hfc fun t ht ↦
      h t (by rwa [interior_Ici] at ht)⟩

/-- Monotonicity and convexity of `θ₁` in the zero-integration-constant regime `K = 0`. -/
theorem prop_t1_monotone {d lam θ₀ : ℝ} (hd : 0 < d) (hlam : 0 < lam) {θ₁ θ₂ : ℝ → ℝ}
    (hsol : isScalarFASol d lam θ₁ θ₂) (h0₁ : θ₁ 0 = θ₀) (h0₂ : θ₂ 0 = θ₀ ^ 2 / (2 * d)) :
    let r := (2 * d * lam) ^ ((1 : ℝ) / 3)
    (r < θ₀ → (∀ t ∈ Ici (0 : ℝ), r < θ₁ t) ∧ (∀ t > (0 : ℝ), deriv θ₁ t < 0) ∧
      StrictAntiOn θ₁ (Ici 0) ∧ StrictConvexOn ℝ (Ici 0) θ₁) ∧
    (θ₀ < r → (∀ t ∈ Ici (0 : ℝ), θ₁ t < r) ∧ (∀ t > (0 : ℝ), 0 < deriv θ₁ t) ∧
      StrictMonoOn θ₁ (Ici 0)) := by
  intro r
  have hr3 : r ^ 3 = 2 * d * lam := rpow_third_cube (by positivity)
  have hcons := scalarFA_conservation hd hsol
  have hK0 : faIntegrationConst d (θ₁ 0) (θ₂ 0) = 0 := by
    rw [h0₁, h0₂, faIntegrationConst_zero_scheme]
  have hθ₁_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt θ₁ (cubicDrift d 0 lam (θ₁ t)) (Ici 0) t := fun t ht ↦ by
    simpa only [hK0, cubicDrift] using hcons.2 t ht
  have hroot : cubicDrift d 0 lam r = 0 := by
    rw [cubicDrift]; linarith
  have hfc : ContinuousOn θ₁ (Ici 0) := fun t ht ↦ (hθ₁_d t ht).continuousWithinAt
  have hdeq : ∀ t > (0 : ℝ), deriv θ₁ t = (1 / 2 : ℝ) * (r ^ 3 - θ₁ t ^ 3) := fun t ht ↦ by
    rw [((hθ₁_d t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv, cubicDrift, hr3]; ring
  have hnc := cubic_no_crossing hroot hθ₁_d
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · have hstay := hnc.2.1 (by rwa [h0₁])
    have hd_neg : ∀ t > (0 : ℝ), deriv θ₁ t < 0 := fun t ht ↦ by
      rw [hdeq t ht]; linarith [Odd.strictMono_pow (by decide : Odd 3) (hstay t ht.le)]
    have hanti := (mono_of_deriv_sign hfc).1 hd_neg
    have hdm : StrictMonoOn (deriv θ₁) (interior (Ici (0 : ℝ))) := fun a ha b hb hab ↦ by
      rw [interior_Ici] at ha hb
      rw [hdeq a ha, hdeq b hb]
      linarith [Odd.strictMono_pow (by decide : Odd 3) (hanti ha.le hb.le hab)]
    exact ⟨hstay, hd_neg, hanti, hdm.strictConvexOn_of_deriv (convex_Ici 0) hfc⟩
  · have hstay := hnc.2.2 (by rwa [h0₁])
    have hd_pos : ∀ t > (0 : ℝ), 0 < deriv θ₁ t := fun t ht ↦ by
      rw [hdeq t ht]; linarith [Odd.strictMono_pow (by decide : Odd 3) (hstay t ht.le)]
    exact ⟨hstay, hd_pos, (mono_of_deriv_sign hfc).2 hd_pos⟩

/-- Exact transcendental implicit integral law for the `K = 0` scalar FA trajectory for any nonzero
real cube root `r` of `2 d λ`. -/
theorem scalarFA_implicit_eq_zeroK {d lam θ₀ r : ℝ} (hd : 0 < d) (hr : r ≠ 0)
    (hr3 : r ^ 3 = 2 * d * lam) (hθ₀ : θ₀ ≠ r) {θ₁ θ₂ : ℝ → ℝ}
    (hsol : isScalarFASol d lam θ₁ θ₂) (h0₁ : θ₁ 0 = θ₀) (h0₂ : θ₂ 0 = θ₀ ^ 2 / (2 * d)) :
    let F : ℝ → ℝ := fun x ↦
      -(2 / (3 * r ^ 2)) * Real.log |x - r| +
        (1 / (3 * r ^ 2)) * Real.log (x ^ 2 + r * x + r ^ 2) +
        (2 * (if 0 < r then 1 else -1) / (r ^ 2 * Real.sqrt 3)) *
          Real.arctan ((2 * x + r) / (|r| * Real.sqrt 3))
    (∀ t ∈ Ici (0 : ℝ), 0 < |θ₁ t - r| ∧ 0 < θ₁ t ^ 2 + r * θ₁ t + r ^ 2) ∧
      ∀ t ∈ Ici (0 : ℝ), F (θ₁ t) - F θ₀ = t := by
  intro F
  have hcons := scalarFA_conservation hd hsol
  have hK0 : faIntegrationConst d (θ₁ 0) (θ₂ 0) = 0 := by
    rw [h0₁, h0₂, faIntegrationConst_zero_scheme]
  have hθ₁_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt θ₁ (cubicDrift d 0 lam (θ₁ t)) (Ici 0) t := fun t ht ↦ by
    simpa only [hK0, cubicDrift] using hcons.2 t ht
  have hnc := cubic_no_crossing (by rw [cubicDrift]; linarith : cubicDrift d 0 lam r = 0) hθ₁_d
  have hne : ∀ t ∈ Ici (0 : ℝ), θ₁ t ≠ r := fun t ht ↦ by
    rcases lt_or_gt_of_ne hθ₀ with h | h
    · exact (hnc.2.2 (by rwa [h0₁]) t ht).ne
    · exact (hnc.2.1 (by rwa [h0₁]) t ht).ne'
  have hFd : ∀ x : ℝ, x ≠ r → HasDerivAt F (2 / (r ^ 3 - x ^ 3)) x := fun x hxr ↦ by
    have h1 : HasDerivAt (fun y ↦ Real.log |y - r|) (1 / (x - r)) x := by
      have heq : (fun y ↦ Real.log |y - r|) = fun y ↦ Real.log (y - r) := funext fun y ↦ log_abs _
      rw [heq]; simpa using ((hasDerivAt_id x).sub_const r).log (sub_ne_zero.mpr hxr)
    have h2 : HasDerivAt (fun y ↦ Real.log (y ^ 2 + r * y + r ^ 2))
        ((2 * x + r) / (x ^ 2 + r * x + r ^ 2)) x := by
      have hq : HasDerivAt (fun y ↦ y ^ 2 + r * y + r ^ 2) (2 * x + r) x := by
        have hq0 := ((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul r)).add_const (r ^ 2)
        exact (hq0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)).congr_deriv
          (by push_cast; ring)
      exact hq.log (quad_pos_of_ne_zero hr).ne'
    have h3 : HasDerivAt (fun y ↦ Real.arctan ((2 * y + r) / (|r| * Real.sqrt 3)))
        ((2 / (|r| * Real.sqrt 3)) / (1 + ((2 * x + r) / (|r| * Real.sqrt 3)) ^ 2)) x := by
      have ha : HasDerivAt (fun y ↦ (2 * y + r) / (|r| * Real.sqrt 3))
          (2 / (|r| * Real.sqrt 3)) x := by
        have ha0 := (((hasDerivAt_id x).const_mul 2).add_const r).div_const (|r| * Real.sqrt 3)
        exact (ha0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)).congr_deriv
          (by ring)
      exact ((Real.hasDerivAt_arctan _).comp x ha).congr_deriv (by ring)
    have hsum := ((h1.const_mul (-(2 / (3 * r ^ 2)))).add (h2.const_mul (1 / (3 * r ^ 2)))).add
      (h3.const_mul (2 * (if 0 < r then 1 else -1) / (r ^ 2 * Real.sqrt 3)))
    refine (hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [F])).congr_deriv ?_
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have habs_ne : |r| ≠ 0 := abs_ne_zero.mpr hr
    have hq_ne : x ^ 2 + r * x + r ^ 2 ≠ 0 := (quad_pos_of_ne_zero hr).ne'
    have hxr_ne : x - r ≠ 0 := sub_ne_zero.mpr hxr
    have hcub_fac : r ^ 3 - x ^ 3 = -(x - r) * (x ^ 2 + r * x + r ^ 2) := by ring
    have hden : 1 + ((2 * x + r) / (|r| * Real.sqrt 3)) ^ 2 =
        4 * (x ^ 2 + r * x + r ^ 2) / (3 * r ^ 2) := by
      rw [div_pow, mul_pow, sq_abs, hsq3]; field_simp [hr]; ring
    have hsgn : (if 0 < r then (1 : ℝ) else -1) / |r| = 1 / r := by
      split_ifs with hp
      · rw [abs_of_pos hp]
      · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt hp) hr)]; field_simp [hr]
    have h3t : 2 * (if 0 < r then (1 : ℝ) else -1) / (r ^ 2 * Real.sqrt 3) *
        (2 / (|r| * Real.sqrt 3) / (4 * (x ^ 2 + r * x + r ^ 2) / (3 * r ^ 2))) =
        1 / (r * (x ^ 2 + r * x + r ^ 2)) := by
      calc _ = ((if 0 < r then (1 : ℝ) else -1) / |r|) * (3 / Real.sqrt 3 ^ 2) *
              (1 / (x ^ 2 + r * x + r ^ 2)) := by field_simp [hr, habs_ne, hsq3_ne, hq_ne]; ring
        _ = 1 / (r * (x ^ 2 + r * x + r ^ 2)) := by rw [hsgn, hsq3]; field_simp [hr, hq_ne]
    rw [hden, h3t, hcub_fac]
    set q := x ^ 2 + r * x + r ^ 2
    have hq_ne' : q ≠ 0 := hq_ne
    have hcub_ne : -(x - r) * q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hxr_ne) hq_ne'
    rw [eq_div_iff hcub_ne]
    calc (-(2 / (3 * r ^ 2)) * (1 / (x - r)) +
          1 / (3 * r ^ 2) * ((2 * x + r) / q) +
          1 / (r * q)) * (-(x - r) * q)
        = (2 * q - (2 * x + r) * (x - r) - 3 * r * (x - r)) / (3 * r ^ 2) := by
          field_simp [hr, hxr_ne, hq_ne']; ring
      _ = 2 := by dsimp only [q]; field_simp [hr]; ring
  have hconst := const_on_Ici fun t ht ↦ by
    have hne_c : r ^ 3 - θ₁ t ^ 3 ≠ 0 := by
      rw [show r ^ 3 - θ₁ t ^ 3 = -(θ₁ t - r) * (θ₁ t ^ 2 + r * θ₁ t + r ^ 2) by ring]
      exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hne t ht))) (quad_pos_of_ne_zero hr).ne'
    have hc : HasDerivWithinAt (fun τ ↦ F (θ₁ τ)) 1 (Ici 0) t := by
      have h0 := (hFd (θ₁ t) (hne t ht)).comp_hasDerivWithinAt t (hθ₁_d t ht)
      have h1 : 2 / (r ^ 3 - θ₁ t ^ 3) * cubicDrift d 0 lam (θ₁ t) = 1 := by
        simp only [cubicDrift, mul_zero, zero_mul, add_zero, ← hr3]; field_simp [hne_c]; ring
      exact h0.congr_deriv h1
    exact (hc.sub (hasDerivWithinAt_id t (Ici 0))).congr_deriv (sub_self 1)
  refine ⟨fun t ht ↦ ⟨abs_pos.mpr (sub_ne_zero.mpr (hne t ht)), quad_pos_of_ne_zero hr⟩,
    fun t ht ↦ by
      have h := hconst t ht
      simp only [Pi.sub_apply, id_eq, h0₁, sub_zero] at h
      linarith⟩

/-- Sharp exponential convergence rate `exp (-(3/2) * (2 * d * lam)^(2/3) * t)` and monotonicity
of `θ₂ * θ₁` in the zero-integration-constant regime `K = 0`. -/
theorem fa_conv_scalar_sharp {d lam θ₀ : ℝ} (hd : 0 < d) (hlam : 0 < lam) {θ₁ θ₂ : ℝ → ℝ}
    (hsol : isScalarFASol d lam θ₁ θ₂) (h0₁ : θ₁ 0 = θ₀) (h0₂ : θ₂ 0 = θ₀ ^ 2 / (2 * d)) :
    (MonotoneOn (fun t ↦ θ₂ t * θ₁ t) (Ici 0) ∨ AntitoneOn (fun t ↦ θ₂ t * θ₁ t) (Ici 0)) ∧
      ∃ C > 0, ∀ t ∈ Ici (0 : ℝ),
        |θ₂ t * θ₁ t - lam| <
          C * Real.exp (-(3 / 2 : ℝ) * (2 * d * lam) ^ ((2 : ℝ) / 3) * t) := by
  set r := (2 * d * lam) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr3 : r ^ 3 = 2 * d * lam := rpow_third_cube (by positivity)
  have hr2 : r ^ 2 = (2 * d * lam) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hcons := scalarFA_conservation hd hsol
  have hK0 : faIntegrationConst d (θ₁ 0) (θ₂ 0) = 0 := by
    rw [h0₁, h0₂, faIntegrationConst_zero_scheme]
  have hprod : ∀ t ∈ Ici (0 : ℝ), θ₂ t * θ₁ t = θ₁ t ^ 3 / (2 * d) := fun t ht ↦ by
    rw [hcons.1 t ht, hK0, add_zero]; ring
  have hpm := prop_t1_monotone hd hlam hsol h0₁ h0₂
  have hθ₁_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt θ₁ (cubicDrift d 0 lam (θ₁ t)) (Ici 0) t := fun t ht ↦ by
    simpa only [hK0, cubicDrift] using hcons.2 t ht
  have hroot : cubicDrift d 0 lam r = 0 := by rw [cubicDrift]; linarith
  have hmono : MonotoneOn (fun t ↦ θ₂ t * θ₁ t) (Ici 0) ∨
      AntitoneOn (fun t ↦ θ₂ t * θ₁ t) (Ici 0) := by
    rcases lt_trichotomy θ₀ r with hlt | hEq | hgt
    · exact Or.inl fun a ha b hb hab ↦ by
        dsimp only; rw [hprod a ha, hprod b hb]
        exact div_le_div_of_nonneg_right
          ((Odd.strictMono_pow (by decide : Odd 3)).monotone
            ((hpm.2 hlt).2.2.monotoneOn ha hb hab)) (by positivity)
    · have hc := (cubic_no_crossing hroot hθ₁_d).1 (h0₁.trans hEq)
      exact Or.inl fun a ha b hb _ ↦ by dsimp only; rw [hprod a ha, hprod b hb, hc a ha, hc b hb]
    · exact Or.inr fun a ha b hb hab ↦ by
        dsimp only; rw [hprod a ha, hprod b hb]
        exact div_le_div_of_nonneg_right
          ((Odd.strictMono_pow (by decide : Odd 3)).monotone
            ((hpm.1 hgt).2.2.1.antitoneOn ha hb hab)) (by positivity)
  refine ⟨hmono, ?_⟩
  by_cases hθ₀ : θ₀ = r
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hc := (cubic_no_crossing hroot hθ₁_d).1 (h0₁.trans hθ₀) t ht
    rw [hprod t ht, hc, hr3, show 2 * d * lam / (2 * d) = lam by field_simp [hd.ne'],
      sub_self, abs_zero, one_mul]
    exact Real.exp_pos _
  · have himp := scalarFA_implicit_eq_zeroK hd hr_pos.ne' hr3 hθ₀ hsol h0₁ h0₂
    set B := max |θ₀| r
    have hB_nn : 0 ≤ B := hr_pos.le.trans (le_max_right _ _)
    have hθ_bd : ∀ t ∈ Ici (0 : ℝ), |θ₁ t| ≤ B := fun t ht ↦ by
      rcases lt_or_gt_of_ne hθ₀ with hlt | hgt
      · have h2 : θ₀ ≤ θ₁ t := h0₁ ▸ (hpm.2 hlt).2.2.monotoneOn self_mem_Ici ht ht
        exact abs_le.mpr ⟨by linarith [neg_abs_le θ₀, le_max_left |θ₀| r],
          ((hpm.2 hlt).1 t ht).le.trans (le_max_right _ _)⟩
      · have h2 : θ₁ t ≤ θ₀ := h0₁ ▸ (hpm.1 hgt).2.2.1.antitoneOn self_mem_Ici ht ht
        exact abs_le.mpr ⟨by linarith [(hpm.1 hgt).1 t ht, le_max_right |θ₀| r],
          h2.trans ((le_abs_self θ₀).trans (le_max_left _ _))⟩
    set F₀ := -(2 / (3 * r ^ 2)) * Real.log |θ₀ - r| +
      (1 / (3 * r ^ 2)) * Real.log (θ₀ ^ 2 + r * θ₀ + r ^ 2) +
      (2 * (1 : ℝ) / (r ^ 2 * Real.sqrt 3)) * Real.arctan ((2 * θ₀ + r) / (|r| * Real.sqrt 3))
    set M := -(3 * r ^ 2 / 2) * F₀ + (1 / 2 : ℝ) * Real.log (B ^ 2 + r * B + r ^ 2) +
      Real.sqrt 3 * (Real.pi / 2)
    have hdiff : ∀ t ∈ Ici (0 : ℝ),
        |θ₁ t - r| ≤ Real.exp M * Real.exp (-(3 / 2 : ℝ) * r ^ 2 * t) := by
      intro t ht
      have heq := himp.2 t ht
      simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hr_pos h)] at heq
      have hlog_eq : Real.log |θ₁ t - r| = -(3 / 2 : ℝ) * r ^ 2 * t - (3 * r ^ 2 / 2) * F₀ +
          (1 / 2 : ℝ) * Real.log (θ₁ t ^ 2 + r * θ₁ t + r ^ 2) +
          Real.sqrt 3 * Real.arctan ((2 * θ₁ t + r) / (|r| * Real.sqrt 3)) := by
        have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr_pos).ne'
        have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hmul := congrArg (-(3 * r ^ 2 / 2) * ·) heq
        have h3c : (3 * r ^ 2 / 2) * (2 * 1 / (r ^ 2 * Real.sqrt 3)) = Real.sqrt 3 := by
          field_simp [hr2_ne, hsq3_ne]; linarith [hsq3]
        have h1c : (3 * r ^ 2 / 2) * (2 / (3 * r ^ 2)) = 1 := by field_simp [hr2_ne]
        have h2c : (3 * r ^ 2 / 2) * (1 / (3 * r ^ 2)) = 1 / 2 := by field_simp [hr2_ne]
        have hexp1 : -(3 * r ^ 2 / 2) *
            (-(2 / (3 * r ^ 2)) * Real.log |θ₁ t - r| +
              (1 / (3 * r ^ 2)) * Real.log (θ₁ t ^ 2 + r * θ₁ t + r ^ 2) +
              (2 * 1 / (r ^ 2 * Real.sqrt 3)) *
                Real.arctan ((2 * θ₁ t + r) / (|r| * Real.sqrt 3)) - F₀) =
            Real.log |θ₁ t - r| - (1 / 2 : ℝ) * Real.log (θ₁ t ^ 2 + r * θ₁ t + r ^ 2) -
              Real.sqrt 3 * Real.arctan ((2 * θ₁ t + r) / (|r| * Real.sqrt 3)) +
              (3 * r ^ 2 / 2) * F₀ := by
          calc _ = ((3 * r ^ 2 / 2) * (2 / (3 * r ^ 2))) * Real.log |θ₁ t - r| -
                ((3 * r ^ 2 / 2) * (1 / (3 * r ^ 2))) * Real.log (θ₁ t ^ 2 + r * θ₁ t + r ^ 2) -
                ((3 * r ^ 2 / 2) * (2 * 1 / (r ^ 2 * Real.sqrt 3))) *
                  Real.arctan ((2 * θ₁ t + r) / (|r| * Real.sqrt 3)) + (3 * r ^ 2 / 2) * F₀ := by
                ring
            _ = _ := by rw [h1c, h2c, h3c]; ring
        change -(3 * r ^ 2 / 2) * (_ - F₀) = -(3 * r ^ 2 / 2) * t at hmul
        linarith
      have hq_le : θ₁ t ^ 2 + r * θ₁ t + r ^ 2 ≤ B ^ 2 + r * B + r ^ 2 := by
        have h1 : θ₁ t ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hB_nn]; exact hθ_bd t ht)
        nlinarith [(le_abs_self (θ₁ t)).trans (hθ_bd t ht)]
      have hlog_le : Real.log |θ₁ t - r| ≤ M + (-(3 / 2 : ℝ) * r ^ 2 * t) := by
        rw [hlog_eq]
        have h1 := Real.log_le_log (himp.1 t ht).2 hq_le
        have h2 := mul_le_mul_of_nonneg_left
          (Real.arctan_lt_pi_div_two ((2 * θ₁ t + r) / (|r| * Real.sqrt 3))).le
          (Real.sqrt_nonneg 3)
        simp only [M]; linarith
      calc |θ₁ t - r| = Real.exp (Real.log |θ₁ t - r|) := (Real.exp_log (himp.1 t ht).1).symm
        _ ≤ Real.exp (M + (-(3 / 2 : ℝ) * r ^ 2 * t)) := Real.exp_le_exp.mpr hlog_le
        _ = Real.exp M * Real.exp (-(3 / 2 : ℝ) * r ^ 2 * t) := Real.exp_add _ _
    set C := ((B ^ 2 + r * B + r ^ 2) / (2 * d)) * Real.exp M + 1
    refine ⟨C, by positivity, fun t ht ↦ ?_⟩
    rw [hprod t ht, ← hr2]
    have hfac : θ₁ t ^ 3 / (2 * d) - lam =
        (θ₁ t ^ 2 + r * θ₁ t + r ^ 2) / (2 * d) * (θ₁ t - r) := by
      rw [show lam = r ^ 3 / (2 * d) by rw [hr3]; field_simp [hd.ne']]; ring
    rw [hfac, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * d), abs_of_pos (himp.1 t ht).2]
    have hq_le : θ₁ t ^ 2 + r * θ₁ t + r ^ 2 ≤ B ^ 2 + r * B + r ^ 2 := by
      have h1 : θ₁ t ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hB_nn]; exact hθ_bd t ht)
      nlinarith [(le_abs_self (θ₁ t)).trans (hθ_bd t ht)]
    calc (θ₁ t ^ 2 + r * θ₁ t + r ^ 2) / (2 * d) * |θ₁ t - r|
        ≤ (B ^ 2 + r * B + r ^ 2) / (2 * d) * (Real.exp M * Real.exp (-(3 / 2 : ℝ) * r ^ 2 * t)) :=
          mul_le_mul (div_le_div_of_nonneg_right hq_le (by positivity)) (hdiff t ht)
            (abs_nonneg _) (by positivity)
      _ < C * Real.exp (-(3 / 2 : ℝ) * r ^ 2 * t) := by
          nlinarith [Real.exp_pos (-(3 / 2 : ℝ) * r ^ 2 * t)]

/-- Under `θ₁(0) = θ₀` and `θ₂(0) = θ₀² / (2 d)` with `d > 0` and `λ > 0`, the product
`θ₂(t) θ₁(t)` converges monotonically and exponentially to `λ` with
`|θ₂(t) θ₁(t) - λ| < C exp(-(3/2) (d λ)^(2/3) t)` on `[0, ∞)`. -/
theorem fa_conv_scalar {d lam θ₀ : ℝ} (hd : 0 < d) (hlam : 0 < lam) {θ₁ θ₂ : ℝ → ℝ}
    (hsol : isScalarFASol d lam θ₁ θ₂) (h0₁ : θ₁ 0 = θ₀) (h0₂ : θ₂ 0 = θ₀ ^ 2 / (2 * d)) :
    (MonotoneOn (fun t ↦ θ₂ t * θ₁ t) (Ici 0) ∨ AntitoneOn (fun t ↦ θ₂ t * θ₁ t) (Ici 0)) ∧
      ∃ C > 0, ∀ t ∈ Ici (0 : ℝ),
        |θ₂ t * θ₁ t - lam| <
          C * Real.exp (-(3 / 2 : ℝ) * (d * lam) ^ ((2 : ℝ) / 3) * t) := by
  obtain ⟨hmono, C, hC, hbd⟩ := fa_conv_scalar_sharp hd hlam hsol h0₁ h0₂
  refine ⟨hmono, C, hC, fun t ht ↦ lt_of_lt_of_le (hbd t ht) ?_⟩
  have hpow : (d * lam) ^ ((2 : ℝ) / 3) ≤ (2 * d * lam) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.out])) hC.le

/-- Explicit algebraic solution and `Θ(t^{-3/2})` non-exponential decay in the zero-signal case
`λ = 0` with `K = 0` and `θ₀ ≠ 0`. -/
theorem scalarFA_zero_signal_explicit {d θ₀ : ℝ} (hd : 0 < d) (hθ₀ : θ₀ ≠ 0) {θ₁ θ₂ : ℝ → ℝ}
    (hsol : isScalarFASol d 0 θ₁ θ₂) (h0₁ : θ₁ 0 = θ₀) (h0₂ : θ₂ 0 = θ₀ ^ 2 / (2 * d)) :
    let s : ℝ := if 0 < θ₀ then 1 else -1
    (∀ t ∈ Ici (0 : ℝ),
      θ₁ t = s * Real.sqrt (1 / (t + θ₀⁻¹ ^ 2)) ∧ θ₂ t = 1 / (2 * d * (t + θ₀⁻¹ ^ 2))) ∧
    Tendsto (fun t ↦ θ₂ t * θ₁ t) atTop (𝓝 0) ∧
    (∀ t > (0 : ℝ), |θ₂ t * θ₁ t| ≤ (1 / (2 * d)) * t ^ (-(3 / 2 : ℝ))) ∧
    ¬ ∃ C > 0, ∃ α > 0, ∀ t ∈ Ici (0 : ℝ), |θ₂ t * θ₁ t| ≤ C * Real.exp (-α * t) := by
  intro s
  have hc0 : 0 < θ₀⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hθ₀)
  let φ₁ : ℝ → ℝ := fun t ↦ s * Real.sqrt (1 / (t + θ₀⁻¹ ^ 2))
  let φ₂ : ℝ → ℝ := fun t ↦ 1 / (2 * d * (t + θ₀⁻¹ ^ 2))
  have hs_sq : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
  have hs_abs : |s| = 1 := by simp only [s]; split_ifs <;> norm_num
  have hφ0₁ : φ₁ 0 = θ₀ := by
    simp only [φ₁, zero_add, one_div, inv_pow, inv_inv, Real.sqrt_sq_eq_abs, s]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hθ₀), neg_neg]
  have hφ0₂ : φ₂ 0 = θ₀ ^ 2 / (2 * d) := by simp only [φ₂, zero_add]; field_simp [hd.ne', hθ₀]
  have hφ_sol : isScalarFASol d 0 φ₁ φ₂ := by
    rw [isScalarFASol_def]
    intro t ht
    have hden : 0 < t + θ₀⁻¹ ^ 2 := by linarith [ht.out]
    have hinv : HasDerivAt (fun τ ↦ (τ + θ₀⁻¹ ^ 2)⁻¹) (-(t + θ₀⁻¹ ^ 2)⁻¹ ^ 2) t := by
      have ha : HasDerivAt (fun τ ↦ τ + θ₀⁻¹ ^ 2) 1 t :=
        ((hasDerivAt_id t).add_const (θ₀⁻¹ ^ 2)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun τ ↦ by simp)
      exact (ha.inv hden.ne').congr_deriv (by field_simp [hden.ne'])
    have hsq_pos : 0 < Real.sqrt (1 / (t + θ₀⁻¹ ^ 2)) := Real.sqrt_pos.mpr (one_div_pos.mpr hden)
    have hsq_eq : Real.sqrt (1 / (t + θ₀⁻¹ ^ 2)) ^ 2 = 1 / (t + θ₀⁻¹ ^ 2) :=
      Real.sq_sqrt (one_div_pos.mpr hden).le
    have h1 : HasDerivWithinAt φ₁ (d * (0 - φ₂ t * φ₁ t)) (Ici 0) t := by
      have hsr0 : HasDerivAt (fun τ ↦ Real.sqrt (τ + θ₀⁻¹ ^ 2)⁻¹)
          (1 / (2 * Real.sqrt (t + θ₀⁻¹ ^ 2)⁻¹) * (-(t + θ₀⁻¹ ^ 2)⁻¹ ^ 2)) t :=
        (Real.hasDerivAt_sqrt (inv_ne_zero hden.ne')).comp t hinv
      have hsr : HasDerivAt (fun τ ↦ Real.sqrt (1 / (τ + θ₀⁻¹ ^ 2)))
          (1 / (2 * Real.sqrt (1 / (t + θ₀⁻¹ ^ 2))) * (-(t + θ₀⁻¹ ^ 2)⁻¹ ^ 2)) t := by
        simpa only [one_div] using hsr0
      refine ((hsr.const_mul s).hasDerivWithinAt (s := Ici 0)).congr_deriv ?_
      set u := t + θ₀⁻¹ ^ 2
      set v := Real.sqrt (1 / u)
      have hv2 : v * v = 1 / u := by rw [← sq]; exact hsq_eq
      have hv_ne : v ≠ 0 := hsq_pos.ne'
      have hu_ne : u ≠ 0 := hden.ne'
      change s * (1 / (2 * v) * -(u⁻¹ ^ 2)) = d * (0 - 1 / (2 * d * u) * (s * v))
      calc s * (1 / (2 * v) * -(u⁻¹ ^ 2))
          = -(s * u⁻¹ ^ 2) / (2 * v) := by ring
        _ = -(s * (v * v) * u⁻¹) / (2 * v) := by rw [hv2]; field_simp [hu_ne]
        _ = -(s * v) / (2 * u) := by field_simp [hu_ne, hv_ne]
        _ = d * (0 - 1 / (2 * d * u) * (s * v)) := by field_simp [hd.ne', hu_ne]; ring
    have h2 : HasDerivWithinAt φ₂ ((0 - φ₂ t * φ₁ t) * φ₁ t) (Ici 0) t := by
      have hd2 : HasDerivAt φ₂ (-(t + θ₀⁻¹ ^ 2)⁻¹ ^ 2 / (2 * d)) t := by
        have hfun : φ₂ = fun τ ↦ (τ + θ₀⁻¹ ^ 2)⁻¹ / (2 * d) :=
          funext fun τ ↦ by dsimp only [φ₂]; field_simp [hd.ne']
        rw [hfun]; exact hinv.div_const (2 * d)
      refine (hd2.hasDerivWithinAt (s := Ici 0)).congr_deriv ?_
      set u := t + θ₀⁻¹ ^ 2
      set v := Real.sqrt (1 / u)
      change -(u⁻¹ ^ 2) / (2 * d) = (0 - 1 / (2 * d * u) * (s * v)) * (s * v)
      have hsv : (s * v) * (s * v) = 1 / u := by rw [← sq, mul_pow, hs_sq, one_mul, hsq_eq]
      calc -(u⁻¹ ^ 2) / (2 * d)
          = -(1 / (2 * d * u) * (1 / u)) := by field_simp [hd.ne', hden.ne']
        _ = -(1 / (2 * d * u) * ((s * v) * (s * v))) := by rw [hsv]
        _ = (0 - 1 / (2 * d * u) * (s * v)) * (s * v) := by ring
    exact ⟨h1, h2⟩
  have huniq := scalarFA_unique_on_Ici hd hsol hφ_sol (h0₁.trans hφ0₁.symm) (h0₂.trans hφ0₂.symm)
  have hform : ∀ t ∈ Ici (0 : ℝ), θ₁ t = φ₁ t ∧ θ₂ t = φ₂ t := fun t ht ↦ ⟨huniq.1 ht, huniq.2 ht⟩
  have hprod_abs : ∀ t ∈ Ici (0 : ℝ),
      |θ₂ t * θ₁ t| = (1 / (2 * d)) * (t + θ₀⁻¹ ^ 2) ^ (-(3 / 2 : ℝ)) := fun t ht ↦ by
    have hden : 0 < t + θ₀⁻¹ ^ 2 := by linarith [ht.out]
    rw [(hform t ht).1, (hform t ht).2]
    simp only [φ₁, φ₂, abs_mul, hs_abs, one_mul,
      abs_of_pos (Real.sqrt_pos.mpr (one_div_pos.mpr hden)),
      abs_of_pos (one_div_pos.mpr (by positivity : 0 < 2 * d * (t + θ₀⁻¹ ^ 2)))]
    set u := t + θ₀⁻¹ ^ 2
    have h1 : 1 / (2 * d * u) = (1 / (2 * d)) * u ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]; field_simp [hd.ne', hden.ne']
    have h2 : Real.sqrt (1 / u) = u ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hden.le, ← Real.rpow_neg hden.le]
    rw [h1, h2, mul_assoc, ← Real.rpow_add hden]; norm_num
  have hlim : Tendsto (fun t ↦ θ₂ t * θ₁ t) atTop (𝓝 0) :=
    (scalarFASol_bounded_and_tendsto hd 0 (θ₁ 0) (θ₂ 0)).2.congr'
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by
        have hu := scalarFASol_unique_on_Ici hd hsol
        dsimp only; rw [← hu.1 ht, ← hu.2 ht]⟩)
  refine ⟨hform, hlim, fun t ht ↦ ?_, ?_⟩
  · rw [hprod_abs t ht.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num))
      (by positivity)
  · rintro ⟨C, hC, α, hα, hbd⟩
    set t := max 1 (max (θ₀⁻¹ ^ 2) ((16 * C * d / α ^ 2) ^ 2 + 1))
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have htc : θ₀⁻¹ ^ 2 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have ht_big : (16 * C * d / α ^ 2) ^ 2 < t :=
      lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
    have h2pow : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), one_div]
      refine inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) ?_
      calc (2 : ℝ) ^ ((3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hexp : Real.exp (-α * t) ≤ 2 / (α ^ 2 * t ^ 2) := by
      have hq_exp : α ^ 2 * t ^ 2 / 2 ≤ Real.exp (α * t) := by
        have hs := Real.sum_le_exp_of_nonneg (mul_nonneg hα.le ht0.le) 3
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
        norm_num [Nat.factorial] at hs
        nlinarith [mul_nonneg hα.le ht0.le]
      rw [neg_mul, Real.exp_neg]
      calc (Real.exp (α * t))⁻¹ ≤ (α ^ 2 * t ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hq_exp
        _ = 2 / (α ^ 2 * t ^ 2) := by ring
    have hcomb : (1 / (8 * d)) * t ^ (-(3 / 2 : ℝ)) ≤ 2 * C / (α ^ 2 * t ^ 2) :=
      calc (1 / (8 * d)) * t ^ (-(3 / 2 : ℝ))
          = (1 / (2 * d)) * ((1 / 4 : ℝ) * t ^ (-(3 / 2 : ℝ))) := by ring
        _ ≤ (1 / (2 * d)) * ((2 * t) ^ (-(3 / 2 : ℝ))) := by
            rw [Real.mul_rpow (by norm_num) ht0.le]; gcongr
        _ ≤ (1 / (2 * d)) * (t + θ₀⁻¹ ^ 2) ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num))
              (by positivity)
        _ ≤ C * Real.exp (-α * t) := hprod_abs t ht0.le ▸ hbd t ht0.le
        _ ≤ 2 * C / (α ^ 2 * t ^ 2) := by
            calc C * Real.exp (-α * t) ≤ C * (2 / (α ^ 2 * t ^ 2)) := by gcongr
              _ = 2 * C / (α ^ 2 * t ^ 2) := by ring
    have h1 : (1 / (8 * d)) * t ^ ((1 / 2 : ℝ)) ≤ 2 * C / α ^ 2 := by
      have hhalf : t ^ ((1 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) * t ^ (2 : ℝ) := by
        rw [← Real.rpow_add ht0]; norm_num
      rw [hhalf, ← mul_assoc]
      calc (1 / (8 * d)) * t ^ (-(3 / 2 : ℝ)) * t ^ (2 : ℝ)
          ≤ (2 * C / (α ^ 2 * t ^ 2)) * t ^ (2 : ℝ) := by gcongr
        _ = 2 * C / α ^ 2 := by rw [Real.rpow_ofNat]; field_simp [hα.ne', ht0.ne']
    have hsqrt : t ^ ((1 / 2 : ℝ)) ≤ 16 * C * d / α ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * d)
      have hl : 8 * d * (1 / (8 * d) * t ^ ((1 / 2 : ℝ))) = t ^ ((1 / 2 : ℝ)) := by
        field_simp [hd.ne']
      have hr : 8 * d * (2 * C / α ^ 2) = 16 * C * d / α ^ 2 := by ring
      linarith
    have ht_le : t ≤ (16 * C * d / α ^ 2) ^ 2 := by
      have hsq : (t ^ ((1 / 2 : ℝ))) ^ 2 = t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
      rw [← hsq]; exact pow_le_pow_left₀ (Real.rpow_nonneg ht0.le _) hsqrt 2
    linarith

/-! ### 4. General Integration Constant `K ∈ ℝ` Regimes and Theorem 3 -/

/-- Monotonicity and sign of `θ₁'` across the four open intervals determined by three distinct real
roots `r₁ < r₂ < r₃` of `x³ + 2 d K x - 2 d λ`. -/
theorem prop_t1_k_monotone {d K lam r₁ r₂ r₃ : ℝ} (hd : 0 < d) (hr12 : r₁ < r₂) (hr23 : r₂ < r₃)
    (hfac : ∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃))
    {θ₁ θ₂ : ℝ → ℝ} (hsol : isScalarFASol d lam θ₁ θ₂)
    (hK : faIntegrationConst d (θ₁ 0) (θ₂ 0) = K) :
    ((θ₁ 0 ∈ Ioo r₁ r₂ ∪ Ioi r₃) →
      (∀ t > (0 : ℝ), deriv θ₁ t < 0) ∧ StrictAntiOn θ₁ (Ici 0)) ∧
    ((θ₁ 0 ∈ Iio r₁ ∪ Ioo r₂ r₃) →
      (∀ t > (0 : ℝ), 0 < deriv θ₁ t) ∧ StrictMonoOn θ₁ (Ici 0)) := by
  have hcons := scalarFA_conservation hd hsol
  have hθ₁_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt θ₁ (cubicDrift d K lam (θ₁ t)) (Ici 0) t := fun t ht ↦ by
    simpa only [hK, cubicDrift] using hcons.2 t ht
  have hfc : ContinuousOn θ₁ (Ici 0) := fun t ht ↦ (hθ₁_d t ht).continuousWithinAt
  have hdrift : ∀ x, cubicDrift d K lam x = -(1 / 2 : ℝ) * ((x - r₁) * (x - r₂) * (x - r₃)) :=
    fun x ↦ by rw [cubicDrift, hfac x]
  have hnc1 := cubic_no_crossing (by rw [hdrift]; ring : cubicDrift d K lam r₁ = 0) hθ₁_d
  have hnc2 := cubic_no_crossing (by rw [hdrift]; ring : cubicDrift d K lam r₂ = 0) hθ₁_d
  have hnc3 := cubic_no_crossing (by rw [hdrift]; ring : cubicDrift d K lam r₃ = 0) hθ₁_d
  have hdeq : ∀ t > (0 : ℝ), deriv θ₁ t =
      -(1 / 2 : ℝ) * ((θ₁ t - r₁) * (θ₁ t - r₂) * (θ₁ t - r₃)) := fun t ht ↦ by
    rw [((hθ₁_d t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv, hdrift]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | h3)
    · have hneg : ∀ t > (0 : ℝ), deriv θ₁ t < 0 := fun t ht ↦ by
        rw [hdeq t ht]
        have := mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg (sub_pos.mpr (hnc1.2.1 h1 t ht.le))
            (sub_neg.mpr (hnc2.2.2 h2 t ht.le))) (sub_neg.mpr ((hnc2.2.2 h2 t ht.le).trans hr23))
        linarith
      exact ⟨hneg, (mono_of_deriv_sign hfc).1 hneg⟩
    · have hneg : ∀ t > (0 : ℝ), deriv θ₁ t < 0 := fun t ht ↦ by
        rw [hdeq t ht]
        have hc := hnc3.2.1 h3 t ht.le
        have := mul_pos (mul_pos (sub_pos.mpr ((hr12.trans hr23).trans hc))
          (sub_pos.mpr (hr23.trans hc))) (sub_pos.mpr hc)
        linarith
      exact ⟨hneg, (mono_of_deriv_sign hfc).1 hneg⟩
  · rintro (h1 | ⟨h2, h3⟩)
    · have hpos : ∀ t > (0 : ℝ), 0 < deriv θ₁ t := fun t ht ↦ by
        rw [hdeq t ht]
        have ha := hnc1.2.2 h1 t ht.le
        have := mul_neg_of_pos_of_neg
          (mul_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr (ha.trans hr12)))
          (sub_neg.mpr (ha.trans (hr12.trans hr23)))
        linarith
      exact ⟨hpos, (mono_of_deriv_sign hfc).2 hpos⟩
    · have hpos : ∀ t > (0 : ℝ), 0 < deriv θ₁ t := fun t ht ↦ by
        rw [hdeq t ht]
        have hb := hnc2.2.1 h2 t ht.le
        have := mul_neg_of_pos_of_neg
          (mul_pos (sub_pos.mpr (hr12.trans hb)) (sub_pos.mpr hb))
          (sub_neg.mpr (hnc3.2.2 h3 t ht.le))
        linarith
      exact ⟨hpos, (mono_of_deriv_sign hfc).2 hpos⟩

/-- Three-logarithm implicit integral identity when the reduced cubic has three distinct real roots
`r₁ < r₂ < r₃` and `θ₁(0) ∉ {r₁, r₂, r₃}`. -/
theorem scalarFA_implicit_eq_posDisc {d K lam r₁ r₂ r₃ : ℝ} (hd : 0 < d)
    (hr12 : r₁ < r₂) (hr23 : r₂ < r₃)
    (hfac : ∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃))
    {θ₁ θ₂ : ℝ → ℝ} (hsol : isScalarFASol d lam θ₁ θ₂)
    (hK : faIntegrationConst d (θ₁ 0) (θ₂ 0) = K)
    (hne1 : θ₁ 0 ≠ r₁) (hne2 : θ₁ 0 ≠ r₂) (hne3 : θ₁ 0 ≠ r₃) :
    let G : ℝ → ℝ := fun x ↦
      Real.log |x - r₃| / ((r₃ - r₂) * (r₃ - r₁)) -
        Real.log |x - r₂| / ((r₃ - r₂) * (r₂ - r₁)) +
        Real.log |x - r₁| / ((r₃ - r₁) * (r₂ - r₁))
    (∀ t ∈ Ici (0 : ℝ), 0 < |θ₁ t - r₁| ∧ 0 < |θ₁ t - r₂| ∧ 0 < |θ₁ t - r₃|) ∧
      ∀ t ∈ Ici (0 : ℝ), G (θ₁ t) - G (θ₁ 0) = -(t / 2) := by
  intro G
  have hcons := scalarFA_conservation hd hsol
  have hθ₁_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt θ₁ (cubicDrift d K lam (θ₁ t)) (Ici 0) t := fun t ht ↦ by
    simpa only [hK, cubicDrift] using hcons.2 t ht
  have hdrift : ∀ x, cubicDrift d K lam x = -(1 / 2 : ℝ) * ((x - r₁) * (x - r₂) * (x - r₃)) :=
    fun x ↦ by rw [cubicDrift, hfac x]
  have hnc1 := cubic_no_crossing (by rw [hdrift]; ring : cubicDrift d K lam r₁ = 0) hθ₁_d
  have hnc2 := cubic_no_crossing (by rw [hdrift]; ring : cubicDrift d K lam r₂ = 0) hθ₁_d
  have hnc3 := cubic_no_crossing (by rw [hdrift]; ring : cubicDrift d K lam r₃ = 0) hθ₁_d
  have hne : ∀ t ∈ Ici (0 : ℝ), θ₁ t ≠ r₁ ∧ θ₁ t ≠ r₂ ∧ θ₁ t ≠ r₃ := fun t ht ↦
    ⟨by rcases lt_or_gt_of_ne hne1 with h | h
        · exact (hnc1.2.2 h t ht).ne
        · exact (hnc1.2.1 h t ht).ne',
     by rcases lt_or_gt_of_ne hne2 with h | h
        · exact (hnc2.2.2 h t ht).ne
        · exact (hnc2.2.1 h t ht).ne',
     by rcases lt_or_gt_of_ne hne3 with h | h
        · exact (hnc3.2.2 h t ht).ne
        · exact (hnc3.2.1 h t ht).ne'⟩
  have hGd : ∀ x : ℝ, x ≠ r₁ → x ≠ r₂ → x ≠ r₃ →
      HasDerivAt G (1 / ((x - r₁) * (x - r₂) * (x - r₃))) x := fun x hx1 hx2 hx3 ↦ by
    have hlog : ∀ r : ℝ, x ≠ r → HasDerivAt (fun y ↦ Real.log |y - r|) (1 / (x - r)) x := by
      intro r hxr
      have heq : (fun y ↦ Real.log |y - r|) = fun y ↦ Real.log (y - r) := funext fun y ↦ log_abs _
      rw [heq]; simpa using ((hasDerivAt_id x).sub_const r).log (sub_ne_zero.mpr hxr)
    convert (((hlog r₃ hx3).div_const ((r₃ - r₂) * (r₃ - r₁))).sub
      ((hlog r₂ hx2).div_const ((r₃ - r₂) * (r₂ - r₁)))).add
      ((hlog r₁ hx1).div_const ((r₃ - r₁) * (r₂ - r₁))) using 1
    have h12 : r₂ - r₁ ≠ 0 := (sub_pos.mpr hr12).ne'
    have h23 : r₃ - r₂ ≠ 0 := (sub_pos.mpr hr23).ne'
    have h13 : r₃ - r₁ ≠ 0 := (sub_pos.mpr (hr12.trans hr23)).ne'
    field_simp [h12, h23, h13, sub_ne_zero.mpr hx1, sub_ne_zero.mpr hx2, sub_ne_zero.mpr hx3]; ring
  have hconst := const_on_Ici fun t ht ↦ by
    obtain ⟨h1, h2, h3⟩ := hne t ht
    have hc : HasDerivWithinAt (fun τ ↦ G (θ₁ τ)) (-(1 / 2 : ℝ)) (Ici 0) t := by
      have h0 := (hGd (θ₁ t) h1 h2 h3).comp_hasDerivWithinAt t (hθ₁_d t ht)
      have hval : 1 / ((θ₁ t - r₁) * (θ₁ t - r₂) * (θ₁ t - r₃)) * cubicDrift d K lam (θ₁ t) =
          -(1 / 2 : ℝ) := by
        rw [hdrift]
        have hne_p : (θ₁ t - r₁) * (θ₁ t - r₂) * (θ₁ t - r₃) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)) (sub_ne_zero.mpr h3)
        field_simp [hne_p]
      exact h0.congr_deriv hval
    have ht2 : HasDerivWithinAt (fun τ : ℝ ↦ τ / 2) (1 / 2 : ℝ) (Ici 0) t :=
      (hasDerivWithinAt_id t (Ici 0)).div_const 2
    exact (hc.add ht2).congr_deriv (neg_add_cancel _)
  refine ⟨fun t ht ↦ ⟨abs_pos.mpr (sub_ne_zero.mpr (hne t ht).1),
      abs_pos.mpr (sub_ne_zero.mpr (hne t ht).2.1),
      abs_pos.mpr (sub_ne_zero.mpr (hne t ht).2.2)⟩,
    fun t ht ↦ by
      have h := hconst t ht
      simp only [Pi.add_apply, zero_div, add_zero] at h
      linarith⟩

/-- Exponential convergence rate `exp (- (r₃ - r₂) (r₃ - r₁) / 2 * t)` toward `r₃` in the
`Δ > 0` regime when `θ₁(0) ∈ (r₂, ∞)`. -/
theorem scalarFA_posDisc_exp_rate {d K lam r₁ r₂ r₃ : ℝ} (hd : 0 < d)
    (hr12 : r₁ < r₂) (hr23 : r₂ < r₃)
    (hfac : ∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - r₁) * (x - r₂) * (x - r₃))
    {θ₁ θ₂ : ℝ → ℝ} (hsol : isScalarFASol d lam θ₁ θ₂)
    (hK : faIntegrationConst d (θ₁ 0) (θ₂ 0) = K) (hgt : r₂ < θ₁ 0) :
    ∃ C > 0, ∀ t ∈ Ici (0 : ℝ),
      |θ₂ t * θ₁ t - lam| ≤ C * Real.exp (-((r₃ - r₂) * (r₃ - r₁) / 2) * t) := by
  have hcons := scalarFA_conservation hd hsol
  have hθ₁_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt θ₁ (cubicDrift d K lam (θ₁ t)) (Ici 0) t := fun t ht ↦ by
    simpa only [hK, cubicDrift] using hcons.2 t ht
  have hr3_eq : r₃ ^ 3 / (2 * d) + K * r₃ = lam := by
    have h0 := hfac r₃; simp only [sub_self, mul_zero] at h0; field_simp [hd.ne']; linarith
  by_cases h0eq : θ₁ 0 = r₃
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hc := (cubic_no_crossing (by rw [cubicDrift, hfac r₃]; ring) hθ₁_d).1 h0eq t ht
    rw [hcons.1 t ht, hK, hc, show (r₃ ^ 2 / (2 * d) + K) * r₃ - lam = 0 by
      rw [← hr3_eq]; ring, abs_zero]
    positivity
  · have himp := scalarFA_implicit_eq_posDisc hd hr12 hr23 hfac hsol hK
      (hr12.trans hgt).ne' hgt.ne' h0eq
    have hpm := prop_t1_k_monotone hd hr12 hr23 hfac hsol hK
    have ha_pos : 0 < (r₃ - r₂) * (r₃ - r₁) :=
      mul_pos (sub_pos.mpr hr23) (sub_pos.mpr (hr12.trans hr23))
    have hb_pos : 0 < (r₃ - r₂) * (r₂ - r₁) := mul_pos (sub_pos.mpr hr23) (sub_pos.mpr hr12)
    have hc_pos : 0 < (r₃ - r₁) * (r₂ - r₁) :=
      mul_pos (sub_pos.mpr (hr12.trans hr23)) (sub_pos.mpr hr12)
    have hbounds : ∃ lo hi : ℝ, r₂ < lo ∧ lo ≤ hi ∧ ∀ t ∈ Ici (0 : ℝ), θ₁ t ∈ Icc lo hi := by
      have hnc3 := cubic_no_crossing (by rw [cubicDrift, hfac r₃]; ring) hθ₁_d
      rcases lt_or_gt_of_ne h0eq with hlt | hgt3
      · exact ⟨θ₁ 0, r₃, hgt, hlt.le, fun t ht ↦
          ⟨(hpm.2 (Or.inr ⟨hgt, hlt⟩)).2.monotoneOn self_mem_Ici ht ht, (hnc3.2.2 hlt t ht).le⟩⟩
      · exact ⟨r₃, θ₁ 0, hr23, hgt3.le, fun t ht ↦
          ⟨(hnc3.2.1 hgt3 t ht).le, (hpm.1 (Or.inr hgt3)).2.antitoneOn self_mem_Ici ht ht⟩⟩
    obtain ⟨lo, hi, hlo2, hlohi, hθ_in⟩ := hbounds
    set G₀ := Real.log |θ₁ 0 - r₃| / ((r₃ - r₂) * (r₃ - r₁)) -
      Real.log |θ₁ 0 - r₂| / ((r₃ - r₂) * (r₂ - r₁)) +
      Real.log |θ₁ 0 - r₁| / ((r₃ - r₁) * (r₂ - r₁))
    set M := (r₃ - r₂) * (r₃ - r₁) * (G₀ + Real.log (hi - r₂) / ((r₃ - r₂) * (r₂ - r₁)) -
      Real.log (lo - r₁) / ((r₃ - r₁) * (r₂ - r₁)))
    have hdiff : ∀ t ∈ Ici (0 : ℝ),
        |θ₁ t - r₃| ≤ Real.exp M * Real.exp (-((r₃ - r₂) * (r₃ - r₁) / 2) * t) := fun t ht ↦ by
      have htin := hθ_in t ht
      have hlog2 : Real.log |θ₁ t - r₂| ≤ Real.log (hi - r₂) := Real.log_le_log (himp.1 t ht).2.1
        (by rw [abs_of_pos (by linarith [hlo2, htin.1])]; linarith [htin.2])
      have hlog1 : Real.log (lo - r₁) ≤ Real.log |θ₁ t - r₁| :=
        Real.log_le_log (by linarith [hr12, hlo2])
          (by rw [abs_of_pos (by linarith [hr12, hlo2, htin.1])]; linarith [htin.1])
      have heq := himp.2 t ht
      have hstep : Real.log |θ₁ t - r₃| / ((r₃ - r₂) * (r₃ - r₁)) ≤
          -(t / 2) + G₀ + Real.log (hi - r₂) / ((r₃ - r₂) * (r₂ - r₁)) -
            Real.log (lo - r₁) / ((r₃ - r₁) * (r₂ - r₁)) := by
        have h1 : Real.log |θ₁ t - r₂| / ((r₃ - r₂) * (r₂ - r₁)) ≤
            Real.log (hi - r₂) / ((r₃ - r₂) * (r₂ - r₁)) :=
          div_le_div_of_nonneg_right hlog2 hb_pos.le
        have h2 : Real.log (lo - r₁) / ((r₃ - r₁) * (r₂ - r₁)) ≤
            Real.log |θ₁ t - r₁| / ((r₃ - r₁) * (r₂ - r₁)) :=
          div_le_div_of_nonneg_right hlog1 hc_pos.le
        linarith
      have hlog3 : Real.log |θ₁ t - r₃| ≤ M + (-((r₃ - r₂) * (r₃ - r₁) / 2) * t) := by
        have hmul := mul_le_mul_of_nonneg_left hstep ha_pos.le
        rw [mul_div_cancel₀ _ ha_pos.ne'] at hmul
        simp only [M]; linarith
      calc |θ₁ t - r₃| = Real.exp (Real.log |θ₁ t - r₃|) := (Real.exp_log (himp.1 t ht).2.2).symm
        _ ≤ Real.exp (M + (-((r₃ - r₂) * (r₃ - r₁) / 2) * t)) := Real.exp_le_exp.mpr hlog3
        _ = Real.exp M * Real.exp (-((r₃ - r₂) * (r₃ - r₁) / 2) * t) := Real.exp_add _ _
    set B := max |lo| |hi|
    set L := (B ^ 2 + B * |r₃| + r₃ ^ 2) / (2 * d) + |K|
    set C := L * Real.exp M + 1
    refine ⟨C, by positivity, fun t ht ↦ ?_⟩
    rw [hcons.1 t ht, hK, show (θ₁ t ^ 2 / (2 * d) + K) * θ₁ t - lam =
      ((θ₁ t ^ 2 + θ₁ t * r₃ + r₃ ^ 2) / (2 * d) + K) * (θ₁ t - r₃) by rw [← hr3_eq]; ring,
      abs_mul]
    have hθB : |θ₁ t| ≤ B := abs_le.mpr
      ⟨by linarith [(hθ_in t ht).1, neg_abs_le lo, le_max_left |lo| |hi|],
       (hθ_in t ht).2.trans ((le_abs_self hi).trans (le_max_right _ _))⟩
    calc |(θ₁ t ^ 2 + θ₁ t * r₃ + r₃ ^ 2) / (2 * d) + K| * |θ₁ t - r₃|
        ≤ L * (Real.exp M * Real.exp (-((r₃ - r₂) * (r₃ - r₁) / 2) * t)) :=
          mul_le_mul (cubic_prod_sub_bound hd hθB) (hdiff t ht) (abs_nonneg _) (by positivity)
      _ ≤ C * Real.exp (-((r₃ - r₂) * (r₃ - r₁) / 2) * t) := by
          nlinarith [Real.exp_pos (-((r₃ - r₂) * (r₃ - r₁) / 2) * t)]

/-- Monotonicity of `θ₁` in the zero-discriminant regime `Δ = 0` with one simple root `rₛ` and one
double root `r_d`. -/
theorem scalarFA_discriminant_zero_monotone {d K lam rₛ r_d : ℝ} (hd : 0 < d)
    (hfac : ∀ x : ℝ, x ^ 3 + 2 * d * K * x - 2 * d * lam = (x - rₛ) * (x - r_d) ^ 2)
    {θ₁ θ₂ : ℝ → ℝ} (hsol : isScalarFASol d lam θ₁ θ₂)
    (hK : faIntegrationConst d (θ₁ 0) (θ₂ 0) = K) :
    (r_d < rₛ →
      (rₛ < θ₁ 0 → (∀ t > (0 : ℝ), deriv θ₁ t < 0) ∧ StrictAntiOn θ₁ (Ici 0)) ∧
      ((θ₁ 0 < r_d ∨ θ₁ 0 ∈ Ioo r_d rₛ) →
        (∀ t > (0 : ℝ), 0 < deriv θ₁ t) ∧ StrictMonoOn θ₁ (Ici 0))) ∧
    (rₛ < r_d →
      ((θ₁ 0 ∈ Ioo rₛ r_d ∨ r_d < θ₁ 0) →
        (∀ t > (0 : ℝ), deriv θ₁ t < 0) ∧ StrictAntiOn θ₁ (Ici 0)) ∧
      (θ₁ 0 < rₛ → (∀ t > (0 : ℝ), 0 < deriv θ₁ t) ∧ StrictMonoOn θ₁ (Ici 0))) := by
  have hcons := scalarFA_conservation hd hsol
  have hθ₁_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt θ₁ (cubicDrift d K lam (θ₁ t)) (Ici 0) t := fun t ht ↦ by
    simpa only [hK, cubicDrift] using hcons.2 t ht
  have hfc : ContinuousOn θ₁ (Ici 0) := fun t ht ↦ (hθ₁_d t ht).continuousWithinAt
  have hdrift : ∀ x, cubicDrift d K lam x = -(1 / 2 : ℝ) * ((x - rₛ) * (x - r_d) ^ 2) :=
    fun x ↦ by rw [cubicDrift, hfac x]
  have hncs := cubic_no_crossing (by rw [hdrift]; ring : cubicDrift d K lam rₛ = 0) hθ₁_d
  have hncd := cubic_no_crossing (by rw [hdrift]; ring : cubicDrift d K lam r_d = 0) hθ₁_d
  have hdeq : ∀ t > (0 : ℝ), deriv θ₁ t =
      -(1 / 2 : ℝ) * ((θ₁ t - rₛ) * (θ₁ t - r_d) ^ 2) := fun t ht ↦ by
    rw [((hθ₁_d t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv, hdrift]
  have hneg_of : (∀ t > (0 : ℝ), rₛ < θ₁ t ∧ θ₁ t ≠ r_d) →
      (∀ t > (0 : ℝ), deriv θ₁ t < 0) ∧ StrictAntiOn θ₁ (Ici 0) := fun h ↦
    have hd_neg : ∀ t > (0 : ℝ), deriv θ₁ t < 0 := fun t ht ↦ by
      rw [hdeq t ht]
      nlinarith [mul_pos (sub_pos.mpr (h t ht).1) (sq_pos_of_ne_zero (sub_ne_zero.mpr (h t ht).2))]
    ⟨hd_neg, (mono_of_deriv_sign hfc).1 hd_neg⟩
  have hpos_of : (∀ t > (0 : ℝ), θ₁ t < rₛ ∧ θ₁ t ≠ r_d) →
      (∀ t > (0 : ℝ), 0 < deriv θ₁ t) ∧ StrictMonoOn θ₁ (Ici 0) := fun h ↦
    have hd_pos : ∀ t > (0 : ℝ), 0 < deriv θ₁ t := fun t ht ↦ by
      rw [hdeq t ht]
      nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr (h t ht).1)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (h t ht).2))]
    ⟨hd_pos, (mono_of_deriv_sign hfc).2 hd_pos⟩
  refine ⟨fun hds ↦ ⟨fun hgt ↦ hneg_of fun t ht ↦
      ⟨hncs.2.1 hgt t ht.le, (hds.trans (hncs.2.1 hgt t ht.le)).ne'⟩, ?_⟩,
    fun hsd ↦ ⟨?_, fun hlt ↦ hpos_of fun t ht ↦
      ⟨hncs.2.2 hlt t ht.le, ((hncs.2.2 hlt t ht.le).trans hsd).ne⟩⟩⟩
  · rintro (hlt | ⟨h1, h2⟩)
    · exact hpos_of fun t ht ↦ ⟨(hncd.2.2 hlt t ht.le).trans hds, (hncd.2.2 hlt t ht.le).ne⟩
    · exact hpos_of fun t ht ↦ ⟨hncs.2.2 h2 t ht.le, (hncd.2.1 h1 t ht.le).ne'⟩
  · rintro (⟨h1, h2⟩ | hgt)
    · exact hneg_of fun t ht ↦ ⟨hncs.2.1 h1 t ht.le, (hncd.2.2 h2 t ht.le).ne⟩
    · exact hneg_of fun t ht ↦ ⟨hsd.trans (hncd.2.1 hgt t ht.le), (hncd.2.1 hgt t ht.le).ne'⟩

/-- The zero-discriminant locus `{(θ₁₀, θ₂₀) ∈ ℝ² | Δ(d, K(θ₁₀, θ₂₀), λ) = 0}` has Lebesgue
measure zero in `ℝ²`. -/
theorem volume_discriminant_zero_eq_zero {d : ℝ} (hd : 0 < d) (lam : ℝ) :
    MeasureTheory.volume
      {p : ℝ × ℝ | faDiscriminant d (faIntegrationConst d p.1 p.2) lam = 0} = 0 := by
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | faDiscriminant d (faIntegrationConst d p.1 p.2) lam = 0}
  have hcont : Continuous (fun p : ℝ × ℝ ↦ faDiscriminant d (faIntegrationConst d p.1 p.2) lam) :=
    by simp only [faDiscriminant_def, faIntegrationConst_def]; fun_prop
  rw [Measure.volume_eq_prod]
  refine Measure.measure_prod_null_of_ae_null (isClosed_eq hcont continuous_const).measurableSet
    (Filter.Eventually.of_forall fun x ↦ Set.Subsingleton.measure_zero (fun y₁ hy₁ y₂ hy₂ ↦ ?_) _)
  simp only [S, mem_preimage, mem_ofPred_eq, faDiscriminant_def, faIntegrationConst_def] at hy₁ hy₂
  have h1 : 8 * d * (y₁ - x ^ 2 / (2 * d)) ^ 3 + 27 * lam ^ 2 = 0 :=
    (mul_eq_zero.mp hy₁).resolve_left (by nlinarith [sq_pos_of_pos hd])
  have h2 : 8 * d * (y₂ - x ^ 2 / (2 * d)) ^ 3 + 27 * lam ^ 2 = 0 :=
    (mul_eq_zero.mp hy₂).resolve_left (by nlinarith [sq_pos_of_pos hd])
  have hcube : (y₁ - x ^ 2 / (2 * d)) ^ 3 = (y₂ - x ^ 2 / (2 * d)) ^ 3 :=
    mul_left_cancel₀ (by positivity : (8 * d : ℝ) ≠ 0) (by linarith)
  linarith [(Odd.strictMono_pow (by decide : Odd 3)).injective hcube]

private lemma cubic_deriv_at_root_ne_zero {d K lam r : ℝ} (hd : 0 < d)
    (hdisc : faDiscriminant d K lam ≠ 0) (hr : r ^ 3 + 2 * d * K * r - 2 * d * lam = 0) :
    3 * r ^ 2 + 2 * d * K ≠ 0 := by
  intro h0
  apply hdisc
  rw [faDiscriminant_def]
  have h1 : 2 * d * K = -(3 * r ^ 2) := by linarith
  have h2 : 2 * d * lam = -(2 * r ^ 3) := by
    have : 2 * d * lam = r ^ 3 + (2 * d * K) * r := by linarith
    rw [this, h1]; ring
  have h3 : d ^ 2 * (8 * d * K ^ 3 + 27 * lam ^ 2) = 0 := by
    calc d ^ 2 * (8 * d * K ^ 3 + 27 * lam ^ 2)
        = (2 * d * K) ^ 3 + (27 / 4 : ℝ) * (2 * d * lam) ^ 2 := by ring
      _ = (-(3 * r ^ 2)) ^ 3 + (27 / 4 : ℝ) * (-(2 * r ^ 3)) ^ 2 := by rw [h1, h2]
      _ = 0 := by ring
  rw [(mul_eq_zero.mp h3).resolve_left (sq_pos_of_pos hd).ne', mul_zero]

private lemma cubic_exp_conv_of_simple_root {d K lam : ℝ} (hd : 0 < d)
    (hdisc : faDiscriminant d K lam ≠ 0) {θ₁ θ₂ : ℝ → ℝ}
    (hsol : isScalarFASol d lam θ₁ θ₂) (hK : faIntegrationConst d (θ₁ 0) (θ₂ 0) = K)
    (hbdd : ∃ B > 0, ∀ t ∈ Ici (0 : ℝ), |θ₁ t| < B) :
    ∃ C > 0, ∃ α > 0, ∀ t ∈ Ici (0 : ℝ), |θ₂ t * θ₁ t - lam| ≤ C * Real.exp (-α * t) := by
  have hcons := scalarFA_conservation hd hsol
  have hθ₁_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt θ₁ (cubicDrift d K lam (θ₁ t)) (Ici 0) t := fun t ht ↦ by
    simpa only [hK, cubicDrift] using hcons.2 t ht
  obtain ⟨r, hr0, hlim⟩ := cubic_tendsto_root hθ₁_d hbdd
  have hr_poly : r ^ 3 + 2 * d * K * r - 2 * d * lam = 0 := by rw [cubicDrift] at hr0; linarith
  have hderiv_ne := cubic_deriv_at_root_ne_zero hd hdisc hr_poly
  have hr_eq : r ^ 3 / (2 * d) + K * r = lam := by field_simp [hd.ne']; linarith
  have hfac_r : ∀ x, cubicDrift d K lam x =
      -(1 / 2 : ℝ) * (x - r) * ((x - r) ^ 2 + 3 * r * (x - r) + (3 * r ^ 2 + 2 * d * K)) :=
    fun x ↦ by rw [cubicDrift]; linarith [hr_poly]
  by_cases h0eq : θ₁ 0 = r
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht ↦ ?_⟩
    have hc := (cubic_no_crossing hr0 hθ₁_d).1 h0eq t ht
    rw [hcons.1 t ht, hK, hc, show (r ^ 2 / (2 * d) + K) * r - lam = 0 by
      rw [← hr_eq]; ring, abs_zero]
    positivity
  · have hq_lim : Tendsto (fun t ↦ (θ₁ t - r) ^ 2 + 3 * r * (θ₁ t - r) + (3 * r ^ 2 + 2 * d * K))
        atTop (𝓝 (3 * r ^ 2 + 2 * d * K)) := by
      have hd0 : Tendsto (fun t ↦ θ₁ t - r) atTop (𝓝 0) := by
        simpa only [sub_self] using hlim.sub_const r
      have h1 : Tendsto (fun t ↦ (θ₁ t - r) ^ 2 + 3 * r * (θ₁ t - r)) atTop (𝓝 0) := by
        have hp := (hd0.pow 2).add (hd0.const_mul (3 * r))
        simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hp
        exact hp
      have h2 := h1.add_const (3 * r ^ 2 + 2 * d * K)
      rwa [zero_add] at h2
    have hpos_d : 0 < 3 * r ^ 2 + 2 * d * K := by
      by_contra hle; push Not at hle
      obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
        (hq_lim.eventually (Iio_mem_nhds (lt_of_le_of_ne hle hderiv_ne)))
      set t₀ := max T 0
      have ht₀ : 0 ≤ t₀ := le_max_right T 0
      have hsq_d : ∀ t ∈ Ici t₀, HasDerivWithinAt (fun τ ↦ (θ₁ τ - r) ^ 2)
          (-((θ₁ t - r) ^ 2) * ((θ₁ t - r) ^ 2 + 3 * r * (θ₁ t - r) + (3 * r ^ 2 + 2 * d * K)))
          (Ici t₀) t := fun t ht ↦ by
        convert (((hθ₁_d t (ht₀.trans ht)).mono (Ici_subset_Ici.mpr ht₀)).sub_const r).pow 2 using 1
        rw [hfac_r (θ₁ t)]; ring
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀)
        (fun t ht ↦ (hsq_d t ht).continuousWithinAt)
        (fun t ht ↦ (hsq_d t (interior_subset ht)).mono interior_subset)
        (fun t ht ↦ by
          nlinarith [hT t ((le_max_left T 0).trans (interior_subset ht)), sq_nonneg (θ₁ t - r)])
      have hne0 : θ₁ t₀ ≠ r := by
        rcases lt_or_gt_of_ne h0eq with h | h
        · exact ((cubic_no_crossing hr0 hθ₁_d).2.2 h t₀ ht₀).ne
        · exact ((cubic_no_crossing hr0 hθ₁_d).2.1 h t₀ ht₀).ne'
      have hle0 := ge_of_tendsto (by simpa using (hlim.sub_const r).pow 2 :
        Tendsto (fun τ ↦ (θ₁ τ - r) ^ 2) atTop (𝓝 0))
        (Filter.eventually_atTop.mpr ⟨t₀, fun τ hτ ↦ hmono self_mem_Ici hτ hτ⟩)
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne0)]
    set α := (3 * r ^ 2 + 2 * d * K) / 4
    have hα : 0 < α := by positivity
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      (hq_lim.eventually (Ioi_mem_nhds (by dsimp only [α]; linarith :
        2 * α < 3 * r ^ 2 + 2 * d * K)))
    set T := max T₀ 0
    have hT_nn : 0 ≤ T := le_max_right _ _
    have hlyap_d : ∀ t ∈ Ici T,
        HasDerivWithinAt (fun τ ↦ Real.exp (2 * α * τ) * (θ₁ τ - r) ^ 2)
          (Real.exp (2 * α * t) * (θ₁ t - r) ^ 2 *
            (2 * α - ((θ₁ t - r) ^ 2 + 3 * r * (θ₁ t - r) + (3 * r ^ 2 + 2 * d * K))))
          (Ici T) t := fun t ht ↦ by
      have he : HasDerivWithinAt (fun τ ↦ Real.exp (2 * α * τ))
          (Real.exp (2 * α * t) * (2 * α)) (Ici T) t := by
        simpa [mul_comm] using (((hasDerivAt_id t).const_mul (2 * α)).exp).hasDerivWithinAt
          (s := Ici T)
      have hs : HasDerivWithinAt (fun τ ↦ (θ₁ τ - r) ^ 2)
          (2 * (θ₁ t - r) * cubicDrift d K lam (θ₁ t)) (Ici T) t := by
        convert (((hθ₁_d t (hT_nn.trans ht)).mono (Ici_subset_Ici.mpr hT_nn)).sub_const r).pow 2
          using 1; ring
      convert he.mul hs using 1; rw [hfac_r (θ₁ t)]; ring
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (fun t ht ↦ (hlyap_d t ht).continuousWithinAt)
      (fun t ht ↦ (hlyap_d t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ by
        have hq : 2 * α < (θ₁ t - r) ^ 2 + 3 * r * (θ₁ t - r) + (3 * r ^ 2 + 2 * d * K) :=
          hT₀ t ((le_max_left T₀ 0).trans (interior_subset ht))
        nlinarith [show 0 ≤ Real.exp (2 * α * t) * (θ₁ t - r) ^ 2 by positivity])
    obtain ⟨B, hB, hB_bd⟩ := hbdd
    set M := max (Real.exp (α * T) * (B + |r|)) (Real.exp (α * T) * |θ₁ T - r|)
    have hdiff : ∀ t ∈ Ici (0 : ℝ), |θ₁ t - r| ≤ M * Real.exp (-α * t) := fun t ht ↦ by
      have hid : |θ₁ t - r| = (Real.exp (α * t) * |θ₁ t - r|) * Real.exp (-α * t) := by
        rw [mul_comm, ← mul_assoc, neg_mul, Real.exp_neg,
          inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
      rw [hid]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rcases le_or_gt T t with hge | hlt
      · have hsq' : (Real.exp (α * t) * |θ₁ t - r|) ^ 2 ≤
            (Real.exp (α * T) * |θ₁ T - r|) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
            show (2 : ℕ) * (α * t) = 2 * α * t by push_cast; ring,
            show (2 : ℕ) * (α * T) = 2 * α * T by push_cast; ring]
          exact hanti self_mem_Ici hge hge
        exact (le_of_sq_le_sq hsq' (by positivity)).trans (le_max_right _ _)
      · exact (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
          ((abs_sub _ _).trans (by linarith [(hB_bd t ht).le])) (abs_nonneg _)
          (Real.exp_pos _).le).trans (le_max_left _ _)
    set L := (B ^ 2 + B * |r| + r ^ 2) / (2 * d) + |K|
    set C := L * M + 1
    refine ⟨C, by positivity, α, hα, fun t ht ↦ ?_⟩
    rw [hcons.1 t ht, hK, show (θ₁ t ^ 2 / (2 * d) + K) * θ₁ t - lam =
      ((θ₁ t ^ 2 + θ₁ t * r + r ^ 2) / (2 * d) + K) * (θ₁ t - r) by rw [← hr_eq]; ring, abs_mul]
    calc |(θ₁ t ^ 2 + θ₁ t * r + r ^ 2) / (2 * d) + K| * |θ₁ t - r|
        ≤ L * (M * Real.exp (-α * t)) :=
          mul_le_mul (cubic_prod_sub_bound hd (hB_bd t ht).le) (hdiff t ht)
            (abs_nonneg _) (by positivity)
      _ ≤ C * Real.exp (-α * t) := by nlinarith [Real.exp_pos (-α * t)]

/-- For every `d > 0`, `λ ∈ ℝ`, and arbitrary initial values `(θ₁₀, θ₂₀) ∈ ℝ²`, the 2-layer scalar
FA ODE admits a unique bounded global solution on `[0, ∞)` with `θ₂(t) θ₁(t) → λ` as `t → ∞`, and
the convergence rate is exponential outside a set of Lebesgue measure zero in `ℝ²`. -/
theorem fa_conv_general {d : ℝ} (hd : 0 < d) (lam : ℝ) :
    (∀ θ₁₀ θ₂₀ : ℝ,
      ∃ θ₁ θ₂ : ℝ → ℝ,
        isScalarFASol d lam θ₁ θ₂ ∧ θ₁ 0 = θ₁₀ ∧ θ₂ 0 = θ₂₀ ∧
        (∃ B > 0, ∀ t ∈ Ici (0 : ℝ), |θ₁ t| ≤ B ∧ |θ₂ t| ≤ B) ∧
        Tendsto (fun t ↦ θ₂ t * θ₁ t) atTop (𝓝 lam) ∧
        ∀ φ₁ φ₂ : ℝ → ℝ, isScalarFASol d lam φ₁ φ₂ → φ₁ 0 = θ₁₀ → φ₂ 0 = θ₂₀ →
          EqOn φ₁ θ₁ (Ici 0) ∧ EqOn φ₂ θ₂ (Ici 0)) ∧
    MeasureTheory.volume
      {p : ℝ × ℝ | ¬ ∃ C > 0, ∃ α > 0, ∀ t ≥ (0 : ℝ),
        |(scalarFASol d lam p.1 p.2).2 t * (scalarFASol d lam p.1 p.2).1 t - lam| ≤
          C * Real.exp (-α * t)} = 0 := by
  refine ⟨fun θ₁₀ θ₂₀ ↦ exists_unique_scalarFASol hd lam θ₁₀ θ₂₀,
    measure_mono_null (fun p hp ↦ ?_) (volume_discriminant_zero_eq_zero hd lam)⟩
  simp only [mem_ofPred_eq] at hp ⊢
  by_contra hdisc
  apply hp
  have h0 := scalarFASol_zero hd lam p.1 p.2
  obtain ⟨B, hB, hB_bd⟩ := (scalarFASol_bounded_and_tendsto hd lam p.1 p.2).1
  have hK : faIntegrationConst d ((scalarFASol d lam p.1 p.2).1 0)
      ((scalarFASol d lam p.1 p.2).2 0) = faIntegrationConst d p.1 p.2 := by rw [h0.1, h0.2]
  exact cubic_exp_conv_of_simple_root hd hdisc (scalarFASol_isScalarFASol hd lam p.1 p.2) hK
    ⟨B + 1, by linarith, fun t ht ↦ lt_of_le_of_lt (hB_bd t ht).1 (by linarith)⟩

/-! ### 5. Intended-Domain Non-Vacuity Check -/

/-- Concrete intended-domain non-vacuity witness (`d = 2`, `λ = 3`, `θ₀ = -2`, `K = 0`): the
trajectory solves `isScalarFASol 2 3`, increases strictly on `[0, ∞)`, and converges exponentially
to `3`. -/
theorem scalarFA_nonvacuity_fig1a :
    let θ := scalarFASol 2 3 (-2) ((-2 : ℝ) ^ 2 / (2 * 2))
    isScalarFASol 2 3 θ.1 θ.2 ∧ θ.1 0 = -2 ∧ θ.2 0 = 1 ∧ StrictMonoOn θ.1 (Ici 0) ∧
      ∃ C > 0, ∀ t ∈ Ici (0 : ℝ),
        |θ.2 t * θ.1 t - 3| < C * Real.exp (-(3 / 2 : ℝ) * (2 * 3) ^ ((2 : ℝ) / 3) * t) := by
  intro θ
  have hd : (0 : ℝ) < 2 := by norm_num
  have hlam : (0 : ℝ) < 3 := by norm_num
  have hsol : isScalarFASol 2 3 θ.1 θ.2 := scalarFASol_isScalarFASol hd 3 (-2) _
  have h0 := scalarFASol_zero hd 3 (-2) ((-2 : ℝ) ^ 2 / (2 * 2))
  have hpm := prop_t1_monotone hd hlam hsol h0.1 h0.2
  have hlt : (-2 : ℝ) < (2 * 2 * 3 : ℝ) ^ ((1 : ℝ) / 3) :=
    lt_trans (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  exact ⟨hsol, h0.1, by rw [h0.2]; norm_num, (hpm.2 hlt).2.2,
    (fa_conv_scalar hd hlam hsol h0.1 h0.2).2⟩

end Papers.arxiv_2110_10815
