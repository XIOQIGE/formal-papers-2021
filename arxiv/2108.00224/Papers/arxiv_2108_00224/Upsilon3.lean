module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Mihriban Alyamaç Külahcı, "The
   Clairaut's theorem on rotational surfaces in pseudo Euclidean 4-space with index 2",
   arXiv:2108.00224, https://arxiv.org/abs/2108.00224. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2108_00224.Upsilon3Core

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Elliptic Surface of Rotation `Υ³` and Clairaut's Theorem

Formalization of Section 3.3 (`main.tex`, lines 946--1166) of `arXiv:2108.00224` under standard
Lean axioms for both branches `γ(t) = (0, f₂(t), 0, f₄(t))` and `γ(t) = (f₁(t), 0, f₃(t), 0)` of
`Υ³ ⊂ E_2^4`, building on the parametrizations, pullback metrics, and frames in `Upsilon3Core`:

1. Exact Euler--Lagrange characterization, universal `(-, +, -)` Clairaut angles
   (`IsUpsilon3TimelikeAngles`, `exists_upsilon3TimelikeAngles`), the `(3.22)` ansatz
   (`IsUpsilon3PaperAngles`), Branch 2 counterparts, and forward/converse Clairaut theorems.
2. Source discrepancy counterexamples and a timelike geodesic witness. Curve-level general geodesic
   ODEs (Theorem 9) and the genuine-geodesic complex-root counterexample live in `GeodesicODEs`.

## Main declarations

- Re-exported from `Upsilon3Core`: `upsilon3Map`, `upsilon3Weights`, `upsilon3Metric`,
  `upsilon3Metric_eq_pullback`, `upsilon3Normal`, `upsilon3Frame`, `upsilon3AltMap`,
  `upsilon3AltWeights`, `upsilon3AltMetric`, `upsilon3AltMetric_eq_pullback`, `upsilon3AltNormal`,
  `upsilon3AltFrame`.
- Euler--Lagrange & angles: `upsilon3_isPseudoGeodesicCurveOn_iff_eulerLagrange`,
  `upsilon3Alt_isPseudoGeodesicCurveOn_iff_eulerLagrange`, `IsUpsilon3TimelikeAngles`,
  `exists_upsilon3TimelikeAngles`, `IsUpsilon3PaperAngles`, `exists_upsilon3PaperAngles`,
  `IsUpsilon3AltTimelikeAngles`, `exists_upsilon3AltTimelikeAngles`, `IsUpsilon3AltPaperAngles`.
- Clairaut: `upsilon3_clairaut_forward`, `upsilon3_clairaut_converse`,
  `upsilon3Alt_clairaut_forward`, `upsilon3Alt_clairaut_converse`.
- Errata & witness: `upsilon3_eq_3_22_fast_t_erratum`, `upsilon3_eq_3_22_null_v2_erratum`,
  `upsilon3_el_sign_erratum`, `upsilon3_converse_false_without_constantSpeed`,
  `exists_upsilon3_timelike_geodesic_witness`.

## Source correspondence

`main.tex` (`arXiv:2108.00224`, Section 3.3, lines 946--1166):
`(3.19)` (`Upsilon3Core`); `(3.20)`--`(3.26)` and Theorem 8 (`IsUpsilon3TimelikeAngles`,
`IsUpsilon3PaperAngles`, `upsilon3_clairaut_*`, `upsilon3Alt_clairaut_*`); `(3.27)` and Theorem 9
curve-level ODEs in `GeodesicODEs`.

## Formalization notes

1. `main.tex:1023, 1069` print `d/ds (2 ṫ)` and `-ẗ = f₂' f₂ β̇² + f₄' f₄ θ̇²`; the exact equation
   is `d/ds (-2 ṫ) = -2 f₂' f₂ β̇² + 2 f₄' f₄ θ̇²` (`upsilon3_el_sign_erratum`).
2. Equation `(3.22)` omits unit timelike vectors with `|ṫ| > 1` or `|ṫ| = 1, v₀ ≠ 0`
   (`upsilon3_eq_3_22_fast_t_erratum`, `upsilon3_eq_3_22_null_v2_erratum`), unlike
   `IsUpsilon3TimelikeAngles`.
3. The converse of Theorem 8 requires constant speed `L = c₀` as well as no constant-`t` open
   subinterval (`upsilon3_converse_false_without_constantSpeed`).
4. Theorem 9 (`main.tex:1139, 1151, 1161--1164`) has negative radicand `L + sin² φ₃ < 0` over `ℝ`
   and opposite sign under the principal complex square root (witnessed on a genuine unit-speed
   timelike geodesic in `GeodesicODEs`).
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2108_00224

section Helpers
private def proj2CLM : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
private lemma proj2_contDiff : ContDiff ℝ ∞ (fun p : Fin 3 → ℝ ↦ p 2) := proj2CLM.contDiff
private lemma cosh_sq' (x : ℝ) : Real.cosh x ^ 2 = Real.sinh x ^ 2 + 1 := by
  linarith [Real.cosh_sq_sub_sinh_sq x]
private lemma sin_sq' (x : ℝ) : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
  linarith [Real.cos_sq_add_sin_sq x]
private lemma image_proj2_mem_nhds {U : Opens (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (hp : p ∈ U) :
    ((fun q : Fin 3 → ℝ ↦ q 2) '' (U : Set (Fin 3 → ℝ))) ∈ 𝓝 (p 2) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp U.isOpen p hp
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (p 2) hε) fun t ht ↦
    ⟨Function.update p 2 t, hball ?_, by simp⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i; fin_cases i <;> simpa [Real.dist_eq] using (by first | exact hε | exact ht)
private lemma deriv_update_proj2 {f : ℝ → ℝ} {p : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f (p 2))
    (k : Fin 3) :
    fderiv ℝ (fun q : Fin 3 → ℝ ↦ f (q 2)) p (Pi.single k 1) =
      if k = 2 then deriv f (p 2) else 0 := by
  have hp_diff : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ f (q 2)) p :=
    hf.comp p proj2CLM.differentiableAt
  have hfderiv := hp_diff.hasFDerivAt
  rw [← Function.update_eq_self k p] at hfderiv
  have hupd : HasDerivAt (fun t : ℝ ↦ Function.update p k t) (Pi.single k 1) (p k) := by
    simpa using hasDerivAt_pi.mpr fun j ↦ by
      by_cases hji : j = k
      · subst hji; simpa using hasDerivAt_id' (p j)
      · simpa [hji] using hasDerivAt_const (p k) (p j)
  have hcomp := hfderiv.comp_hasDerivAt (p k) hupd; rw [Function.update_eq_self] at hcomp
  by_cases hk : k = 2
  · subst hk
    have hfun : (fun q : Fin 3 → ℝ ↦ f (q 2)) ∘ Function.update p 2 = f := funext fun _ ↦ by simp
    rw [hfun] at hcomp; simpa using hcomp.unique hf.hasDerivAt
  · have hfun : (fun q : Fin 3 → ℝ ↦ f (q 2)) ∘ Function.update p k = fun _ ↦ f (p 2) :=
      funext fun _ ↦ by simp [Function.update_of_ne (Ne.symm hk)]
    rw [hfun] at hcomp; simpa [hk] using hcomp.unique (hasDerivAt_const (p k) (f (p 2)))
private lemma fderiv_sq_proj2 {f : ℝ → ℝ} {p : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f (p 2))
    (k : Fin 3) :
    fderiv ℝ (fun q : Fin 3 → ℝ ↦ f (q 2) ^ 2) p (Pi.single k 1) =
      if k = 2 then 2 * deriv f (p 2) * f (p 2) else 0 := by
  have hg : HasFDerivAt (fun q : Fin 3 → ℝ ↦ f (q 2))
      (fderiv ℝ (fun q : Fin 3 → ℝ ↦ f (q 2)) p) p :=
    (hf.comp p proj2CLM.differentiableAt).hasFDerivAt
  rw [(hg.pow 2).fderiv, smul_apply, pow_one, two_nsmul, smul_eq_mul, deriv_update_proj2 hf k]
  split_ifs <;> ring
private lemma fderiv_neg_sq_proj2 {f : ℝ → ℝ} {p : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f (p 2))
    (k : Fin 3) :
    fderiv ℝ (fun q : Fin 3 → ℝ ↦ -(f (q 2) ^ 2)) p (Pi.single k 1) =
      if k = 2 then -(2 * deriv f (p 2) * f (p 2)) else 0 := by
  have hg : HasFDerivAt (fun q : Fin 3 → ℝ ↦ f (q 2) ^ 2)
      (fderiv ℝ (fun q : Fin 3 → ℝ ↦ f (q 2) ^ 2) p) p :=
    ((hf.comp p proj2CLM.differentiableAt).pow 2).hasFDerivAt
  rw [hg.fun_neg.fderiv, neg_apply, fderiv_sq_proj2 hf k]; split_ifs <;> ring
private lemma curve_coord_deriv_contDiffOn {γ : ℝ → Fin 3 → ℝ} {a b : ℝ}
    (hγ : ContDiffOn ℝ 2 γ (Ioo a b)) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun s ↦ deriv (fun r ↦ γ r i) s) (Ioo a b) := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ γ) (Ioo a b) := fun s hs ↦
    ((hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)).fderiv_right (by norm_num)).contDiffWithinAt
  have hd1 : ContDiffOn ℝ 1 (deriv γ) (Ioo a b) := by
    rw [show deriv γ = fun s ↦ fderiv ℝ γ s 1 from funext fun s ↦ fderiv_apply_one_eq_deriv.symm]
    exact hfd.clm_apply contDiffOn_const
  exact ((ContinuousLinearMap.proj (R := ℝ) i : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn
    hd1).congr fun s hs ↦ (hasDerivAt_pi.mp ((hγ.differentiableOn (by norm_num) s
      hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt i).deriv
private lemma const_on_Ioo_of_deriv_eq_zero {g : ℝ → ℝ} {a b : ℝ}
    (hg_diff : DifferentiableOn ℝ g (Ioo a b)) (hg_deriv : ∀ s ∈ Ioo a b, deriv g s = 0) :
    ∃ C : ℝ, ∀ s ∈ Ioo a b, g s = C := by
  by_cases hne : (Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨g s₀, fun s hs ↦
      (convex_Ioo a b).is_const_of_fderivWithin_eq_zero hg_diff (fun z hz ↦ ?_) hs hs₀⟩
    rw [fderivWithin_of_isOpen isOpen_Ioo hz]; apply ContinuousLinearMap.ext; intro v
    conv_lhs => rw [show v = v • (1 : ℝ) by simp]
    rw [map_smul, smul_eq_mul, fderiv_apply_one_eq_deriv, hg_deriv z hz, mul_zero, zero_apply]
  · exact ⟨0, fun s hs ↦ absurd ⟨s, hs⟩ hne⟩
private lemma deriv_eq_zero_of_eq_const_on_Ioo {g : ℝ → ℝ} {a b s C : ℝ} (hs : s ∈ Ioo a b)
    (hconst : ∀ r ∈ Ioo a b, g r = C) : deriv g s = 0 := by
  have hev : g =ᶠ[𝓝 s] fun _ ↦ C := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hconst
  rw [hev.deriv_eq, deriv_const]
private lemma diagMetric_clairaut_const {U : Opens (Fin 3 → ℝ)} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    {γ : ℝ → U} {a b : ℝ} (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (c : ℝ) (idx : Fin 3)
    (hder : ∀ s ∈ Ioo a b,
      deriv (fun r ↦ c * f ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 idx) r) s = 0) :
    ∃ C : ℝ, ∀ s ∈ Ioo a b, c * f ((γ s).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 idx) s = C :=
  const_on_Ioo_of_deriv_eq_zero (((contDiffOn_const (c := c)).mul (((hf.of_le (by simp)).comp
    ((proj2_contDiff.of_le (by norm_num)).comp_contDiffOn hu2)
    (fun s _ ↦ ⟨(γ s).1, (γ s).2, rfl⟩)).pow 2)).differentiableOn (by norm_num) |>.mul
    ((curve_coord_deriv_contDiffOn hu2 idx).differentiableOn one_ne_zero)) hder
private lemma diagMetric_speed_eq_lagrangian {n : ℕ} (U : Opens (Fin n → ℝ))
    (w : Fin n → (Fin n → ℝ) → ℝ) (hw_s : ∀ i : Fin n, ContDiffOn ℝ ∞ (w i) U)
    (hw_ne : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i : Fin n, w i x ≠ 0) {γ : ℝ → U} {a b s : ℝ}
    (hs : s ∈ Ioo a b) (hγ : ContDiffOn ℝ 2 (fun r ↦ (γ r).1) (Ioo a b))
    (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) γ s) :
    diagMetric U w hw_s hw_ne (γ s) (curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Ioo a b) s)
        (curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Ioo a b) s) =
      ∑ i : Fin n, w i (γ s).1 * deriv (fun r ↦ (γ r).1 i) s ^ 2 := by
  have hda := (hγ.differentiableOn (by norm_num) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hcv : (curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Ioo a b) s : Fin n → ℝ) =
      deriv (fun r ↦ (γ r).1) s := by
    have hcomp := mfderiv_comp_apply s
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      hmd (1 : TangentSpace 𝓘(ℝ, ℝ) s)
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hcomp
    have hf_d : fderiv ℝ (fun r ↦ (γ r).1) s 1 = deriv (fun r ↦ (γ r).1) s :=
      fderiv_apply_one_eq_deriv
    have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) ((Subtype.val : U → Fin n → ℝ) ∘ γ) s
        (1 : ℝ) : Fin n → ℝ) = fderiv ℝ (fun r ↦ (γ r).1) s 1 := by
      rw [show ((Subtype.val : U → Fin n → ℝ) ∘ γ) = fun r ↦ (γ r).1 from rfl,
        mfderiv_eq_fderiv]; rfl
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs), curveVelocity_apply]
    exact hcomp.symm.trans (h2.trans hf_d)
  rw [diagMetric_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Ioo a b) s : Fin n → ℝ) i =
      deriv (fun r ↦ (γ r).1 i) s := by
    rw [hcv]; exact (hasDerivAt_pi.mp hda.hasDerivAt i).deriv.symm
  change w i (γ s).1 * _ * _ = _; rw [hi, sq, mul_assoc]
private lemma diagMetric_constant_lagrangian_of_geodesic {n : ℕ} (U : Opens (Fin n → ℝ))
    (w : Fin n → (Fin n → ℝ) → ℝ) (hw_s : ∀ i : Fin n, ContDiffOn ℝ ∞ (w i) U)
    (hw_ne : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i : Fin n, w i x ≠ 0) {γ : ℝ → U} {a b : ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hgeo : (diagMetric U w hw_s hw_ne).IsPseudoGeodesicCurveOn γ (Ioo a b)) :
    ∃ c₀ : ℝ, ∀ s ∈ Ioo a b, ∑ i : Fin n, w i (γ s).1 * deriv (fun r ↦ (γ r).1 i) s ^ 2 = c₀ := by
  by_cases hne : (Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨∑ i : Fin n, w i (γ s₀).1 * deriv (fun r ↦ (γ r).1 i) s₀ ^ 2, fun s hs ↦ ?_⟩
    rw [← diagMetric_speed_eq_lagrangian U w hw_s hw_ne hs hu2
        ((hgeo.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt two_ne_zero),
      ← diagMetric_speed_eq_lagrangian U w hw_s hw_ne hs₀ hu2
        ((hgeo.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hs₀)).mdifferentiableAt two_ne_zero)]
    exact hgeo.apply_curveVelocityWithin_eq_of_isPreconnected isPreconnected_Ioo hs hs₀
  · exact ⟨0, fun s hs ↦ absurd ⟨s, hs⟩ hne⟩
private lemma exists_cos_sin_of_sq_add_sq_eq_one {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsq : 1 - x ^ 2 = y ^ 2 := by linarith
  by_cases hy : 0 ≤ y
  · exact ⟨Real.arccos x, Real.cos_arccos hx1 hx2, by rw [Real.sin_arccos, hsq, Real.sqrt_sq hy]⟩
  · exact ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx1 hx2], by
      rw [Real.sin_neg, Real.sin_arccos, hsq, Real.sqrt_sq_eq_abs,
        abs_of_neg (lt_of_not_ge hy), neg_neg]⟩
private lemma signed_circ_hyperbolic_norm (c φ θ : ℝ) :
    -((c * Real.cosh φ * Real.sin θ) ^ 2) + (c * Real.sinh φ) ^ 2 -
      (c * Real.cosh φ * Real.cos θ) ^ 2 = -(c ^ 2) := by
  linear_combination -(c ^ 2 * Real.cosh φ ^ 2) * Real.cos_sq_add_sin_sq θ -
    c ^ 2 * Real.cosh_sq_sub_sinh_sq φ
end Helpers

/-! ### 3. Exact Euler--Lagrange Equations and Timelike Clairaut Angles -/
section EulerLagrangeAndAngles

private lemma upsilon3Weights_fderiv_sum {U : Opens (Fin 3 → ℝ)} {f₂ f₄ : ℝ → ℝ}
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (p : U) (v : Fin 3 → ℝ) (k : Fin 3) :
    (∑ i : Fin 3, fderiv ℝ (upsilon3Weights f₂ f₄ i) p.1 (Pi.single k 1) * v i ^ 2) =
      if k = 2 then
        -2 * deriv f₂ (p.1 2) * f₂ (p.1 2) * v 0 ^ 2 +
          2 * deriv f₄ (p.1 2) * f₄ (p.1 2) * v 1 ^ 2 else 0 := by
  have h2 : fderiv ℝ (upsilon3Weights f₂ f₄ 2) p.1 (Pi.single k 1) = 0 := by
    change fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (-1 : ℝ)) _ _ = 0; simp
  rw [Fin.sum_univ_three]
  change fderiv ℝ (fun q : Fin 3 → ℝ ↦ -(f₂ (q 2) ^ 2)) p.1 (Pi.single k 1) * _ +
      fderiv ℝ (fun q : Fin 3 → ℝ ↦ f₄ (q 2) ^ 2) p.1 (Pi.single k 1) * _ +
      fderiv ℝ (upsilon3Weights f₂ f₄ 2) p.1 (Pi.single k 1) * _ = _
  rw [fderiv_neg_sq_proj2
      ((hf₂.contDiffAt (image_proj2_mem_nhds p.2)).differentiableAt (by simp)) k,
    fderiv_sq_proj2 ((hf₄.contDiffAt (image_proj2_mem_nhds p.2)).differentiableAt (by simp)) k,
    h2]
  split_ifs <;> ring

/-- Exact Euler--Lagrange characterization of geodesics for `upsilon3Metric` on `(a, b)`. -/
theorem upsilon3_isPseudoGeodesicCurveOn_iff_eulerLagrange (U : Opens (Fin 3 → ℝ))
    (f₂ f₄ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) {γ : ℝ → U} {a b : ℝ} :
    (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b) ∧
        ∀ s ∈ Ioo a b,
          deriv (fun r ↦ -2 * f₂ ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 0) r) s = 0 ∧
          deriv (fun r ↦ 2 * f₄ ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 1) r) s = 0 ∧
          deriv (fun r ↦ -2 * deriv (fun q ↦ (γ q).1 2) r) s =
            -2 * deriv f₂ ((γ s).1 2) * f₂ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 +
              2 * deriv f₄ ((γ s).1 2) * f₄ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2 := by
  change (diagMetric U (upsilon3Weights f₂ f₄) _ _).IsPseudoGeodesicCurveOn γ (Ioo a b) ↔ _
  rw [diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange]
  refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ ?_, fun h s hs k ↦ ?_⟩
  · have h0 := h s hs 0; have h1 := h s hs 1; have h2 := h s hs 2
    simp only [upsilon3Weights_fderiv_sum hf₂ hf₄, upsilon3Weights_zero, upsilon3Weights_one,
      upsilon3Weights_two, mul_neg, neg_mul] at h0 h1 h2
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
  · obtain ⟨h0, h1, h2⟩ := h s hs; rw [upsilon3Weights_fderiv_sum hf₂ hf₄ (γ s) _ k]
    fin_cases k <;> [simpa [upsilon3Weights_zero, mul_neg, neg_mul] using h0;
      simpa [upsilon3Weights_one] using h1;
      simpa [upsilon3Weights_two, mul_neg, neg_mul] using h2]

/-- Exact Euler--Lagrange characterization of geodesics for `upsilon3AltMetric` on `(a, b)`. -/
theorem upsilon3Alt_isPseudoGeodesicCurveOn_iff_eulerLagrange (U : Opens (Fin 3 → ℝ))
    (f₁ f₃ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0) {γ : ℝ → U} {a b : ℝ} :
    (upsilon3AltMetric U f₁ f₃ hf₁ hf₃ hf₁_ne hf₃_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b) ∧
        ∀ s ∈ Ioo a b,
          deriv (fun r ↦ -2 * f₁ ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 0) r) s = 0 ∧
          deriv (fun r ↦ 2 * f₃ ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 1) r) s = 0 ∧
          deriv (fun r ↦ -2 * deriv (fun q ↦ (γ q).1 2) r) s =
            -2 * deriv f₁ ((γ s).1 2) * f₁ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 +
              2 * deriv f₃ ((γ s).1 2) * f₃ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2 :=
  upsilon3_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₁ f₃ hf₁ hf₃ hf₁_ne hf₃_ne

/-- Universal `(-, +, -)` timelike Clairaut angle relation along `γ` on `I` for Branch 1. -/
def IsUpsilon3TimelikeAngles (f₂ f₄ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (c : ℝ)
    (φ₃ θ₃ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sinh (φ₃ s) ∧
    f₂ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cosh (φ₃ s) * Real.sin (θ₃ s) ∧
    deriv (fun r ↦ γ r 2) s = c * Real.cosh (φ₃ s) * Real.cos (θ₃ s)
theorem isUpsilon3TimelikeAngles_def (f₂ f₄ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (c : ℝ)
    (φ₃ θ₃ : ℝ → ℝ) (I : Set ℝ) :
    IsUpsilon3TimelikeAngles f₂ f₄ γ c φ₃ θ₃ I =
      (∀ s ∈ I, f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sinh (φ₃ s) ∧
        f₂ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cosh (φ₃ s) * Real.sin (θ₃ s) ∧
        deriv (fun r ↦ γ r 2) s = c * Real.cosh (φ₃ s) * Real.cos (θ₃ s)) := rfl
@[simp, grind =] theorem isUpsilon3TimelikeAngles_iff {f₂ f₄ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c : ℝ}
    {φ₃ θ₃ : ℝ → ℝ} {I : Set ℝ} :
    IsUpsilon3TimelikeAngles f₂ f₄ γ c φ₃ θ₃ I ↔
      ∀ s ∈ I, f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sinh (φ₃ s) ∧
        f₂ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cosh (φ₃ s) * Real.sin (θ₃ s) ∧
        deriv (fun r ↦ γ r 2) s = c * Real.cosh (φ₃ s) * Real.cos (θ₃ s) := Iff.rfl

/-- Constant timelike Lagrangian `-f₂² β̇² + f₄² θ̇² - ṫ² = -(c ^ 2)` from
`IsUpsilon3TimelikeAngles`. -/
theorem IsUpsilon3TimelikeAngles.lagrangian_eq {f₂ f₄ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c : ℝ}
    {φ₃ θ₃ : ℝ → ℝ} {I : Set ℝ} (hang : IsUpsilon3TimelikeAngles f₂ f₄ γ c φ₃ θ₃ I)
    {s : ℝ} (hs : s ∈ I) :
    -(f₂ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2) +
        f₄ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 - deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2) := by
  obtain ⟨hθ, hβ, ht⟩ := hang s hs
  linear_combination signed_circ_hyperbolic_norm c (φ₃ s) (θ₃ s) -
    (f₂ (γ s 2) * deriv (fun r ↦ γ r 0) s + c * Real.cosh (φ₃ s) * Real.sin (θ₃ s)) * hβ +
    (f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s + c * Real.sinh (φ₃ s)) * hθ -
    (deriv (fun r ↦ γ r 2) s + c * Real.cosh (φ₃ s) * Real.cos (θ₃ s)) * ht

/-- Every timelike vector `(v₀, v₁, v₂)` with `-v₀² + v₁² - v₂² = -(c²)` (`0 < c`) admits
universal hyperbolic-circular Clairaut angles `(φ₃, θ₃)`. -/
theorem exists_upsilon3TimelikeAngles {c v₀ v₁ v₂ : ℝ} (hc : 0 < c)
    (hnorm : -(v₀ ^ 2) + v₁ ^ 2 - v₂ ^ 2 = -(c ^ 2)) :
    ∃ φ₃ θ₃ : ℝ, v₁ = c * Real.sinh φ₃ ∧
      v₀ = c * Real.cosh φ₃ * Real.sin θ₃ ∧ v₂ = c * Real.cosh φ₃ * Real.cos θ₃ := by
  set φ₃ := Real.arsinh (v₁ / c)
  have hsinh : v₁ = c * Real.sinh φ₃ := by simp only [φ₃, Real.sinh_arsinh]; field_simp [hc.ne']
  have hc_pos := mul_pos hc (Real.cosh_pos φ₃)
  have hc_sq : (c * Real.cosh φ₃) ^ 2 = v₂ ^ 2 + v₀ ^ 2 := by
    calc (c * Real.cosh φ₃) ^ 2 = c ^ 2 * (Real.sinh φ₃ ^ 2 + 1) := by rw [mul_pow, cosh_sq']
      _ = (c * Real.sinh φ₃) ^ 2 + c ^ 2 := by ring
      _ = v₂ ^ 2 + v₀ ^ 2 := by rw [← hsinh]; linarith
  have hunit : (v₂ / (c * Real.cosh φ₃)) ^ 2 + (v₀ / (c * Real.cosh φ₃)) ^ 2 = 1 := by
    field_simp [hc_pos.ne']; linear_combination -hc_sq
  obtain ⟨θ₃, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one hunit
  exact ⟨φ₃, θ₃, hsinh,
    by rw [hsin]; field_simp [hc_pos.ne'], by rw [hcos]; field_simp [hc_pos.ne']⟩

/-- Curve-level existence of universal `(-, +, -)` timelike Clairaut angles along any curve with
constant timelike Lagrangian `-(c ^ 2)` (`0 < c`) on `I`. -/
theorem exists_upsilon3TimelikeAngles_on {f₂ f₄ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c : ℝ}
    {I : Set ℝ} (hc : 0 < c)
    (hL : ∀ s ∈ I, -(f₂ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2) +
        f₄ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 - deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2)) :
    ∃ φ₃ θ₃ : ℝ → ℝ, IsUpsilon3TimelikeAngles f₂ f₄ γ c φ₃ θ₃ I := by
  classical
  have hpt : ∀ s : ℝ, ∃ p : ℝ × ℝ, s ∈ I →
      f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sinh p.1 ∧
      f₂ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cosh p.1 * Real.sin p.2 ∧
      deriv (fun r ↦ γ r 2) s = c * Real.cosh p.1 * Real.cos p.2 := fun s ↦ by
    by_cases hs : s ∈ I
    · obtain ⟨φ, θ, h1, h2, h3⟩ := exists_upsilon3TimelikeAngles hc
        (by linear_combination hL s hs : -((f₂ (γ s 2) * deriv (fun r ↦ γ r 0) s) ^ 2) +
          (f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s) ^ 2 - deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2))
      exact ⟨(φ, θ), fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hs⟩
  choose p hp using hpt; exact ⟨fun s ↦ (p s).1, fun s ↦ (p s).2, fun s hs ↦ hp s hs⟩

/-- Hyperbolic-trigonometric Clairaut angle parametrization along a curve `γ` on `I`. -/
def IsUpsilon3PaperAngles (f₂ f₄ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ)
    (φ₃ θ₃ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, f₂ (γ s 2) * deriv (fun r ↦ γ r 0) s = Real.sin (φ₃ s) * Real.cosh (θ₃ s) ∧
    f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s = Real.sinh (θ₃ s) * Real.sin (φ₃ s) ∧
    deriv (fun r ↦ γ r 2) s = Real.cos (φ₃ s)
theorem isUpsilon3PaperAngles_def (f₂ f₄ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ)
    (φ₃ θ₃ : ℝ → ℝ) (I : Set ℝ) :
    IsUpsilon3PaperAngles f₂ f₄ γ φ₃ θ₃ I =
      (∀ s ∈ I, f₂ (γ s 2) * deriv (fun r ↦ γ r 0) s = Real.sin (φ₃ s) * Real.cosh (θ₃ s) ∧
        f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s = Real.sinh (θ₃ s) * Real.sin (φ₃ s) ∧
        deriv (fun r ↦ γ r 2) s = Real.cos (φ₃ s)) := rfl
@[simp, grind =] theorem isUpsilon3PaperAngles_iff {f₂ f₄ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ}
    {φ₃ θ₃ : ℝ → ℝ} {I : Set ℝ} :
    IsUpsilon3PaperAngles f₂ f₄ γ φ₃ θ₃ I ↔
      ∀ s ∈ I, f₂ (γ s 2) * deriv (fun r ↦ γ r 0) s = Real.sin (φ₃ s) * Real.cosh (θ₃ s) ∧
        f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s = Real.sinh (θ₃ s) * Real.sin (φ₃ s) ∧
        deriv (fun r ↦ γ r 2) s = Real.cos (φ₃ s) := Iff.rfl

/-- Unit timelike Lagrangian `-f₂² β̇² + f₄² θ̇² - ṫ² = -1` from `IsUpsilon3PaperAngles`. -/
theorem IsUpsilon3PaperAngles.lagrangian_eq {f₂ f₄ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ}
    {φ₃ θ₃ : ℝ → ℝ} {I : Set ℝ} (hang : IsUpsilon3PaperAngles f₂ f₄ γ φ₃ θ₃ I)
    {s : ℝ} (hs : s ∈ I) :
    -(f₂ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2) +
        f₄ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 - deriv (fun r ↦ γ r 2) s ^ 2 = -1 := by
  obtain ⟨hβ, hθ, ht⟩ := hang s hs
  linear_combination -(Real.sin (φ₃ s) ^ 2) * Real.cosh_sq_sub_sinh_sq (θ₃ s) -
    Real.cos_sq_add_sin_sq (φ₃ s) -
    (f₂ (γ s 2) * deriv (fun r ↦ γ r 0) s + Real.sin (φ₃ s) * Real.cosh (θ₃ s)) * hβ +
    (f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s + Real.sinh (θ₃ s) * Real.sin (φ₃ s)) * hθ -
    (deriv (fun r ↦ γ r 2) s + Real.cos (φ₃ s)) * ht

/-- Existence of hyperbolic-trigonometric Clairaut angles for every unit timelike vector
`(v₀, v₁, v₂)` with `|v₂| ≤ 1` and `|v₂| = 1 → v₀ = 0`. -/
theorem exists_upsilon3PaperAngles {v₀ v₁ v₂ : ℝ} (hnorm : -(v₀ ^ 2) + v₁ ^ 2 - v₂ ^ 2 = -1)
    (hv₂ : |v₂| ≤ 1) (hnull : |v₂| = 1 → v₀ = 0) :
    ∃ φ₃ θ₃ : ℝ, v₀ = Real.sin φ₃ * Real.cosh θ₃ ∧
      v₁ = Real.sinh θ₃ * Real.sin φ₃ ∧ v₂ = Real.cos φ₃ := by
  have hv₂_b := abs_le.mp hv₂
  by_cases hbd : |v₂| = 1
  · have hv₀ := hnull hbd; have hv₂_sq : v₂ ^ 2 = 1 := by rw [← sq_abs, hbd, one_pow]
    have hv₁_sq : v₁ ^ 2 = 0 := by rw [hv₀, hv₂_sq] at hnorm; linarith
    exact ⟨Real.arccos v₂, 0, by rw [Real.sin_arccos, hv₂_sq, sub_self, Real.sqrt_zero,
      zero_mul, hv₀], by rw [Real.sinh_zero, zero_mul, sq_eq_zero_iff.mp hv₁_sq],
      (Real.cos_arccos hv₂_b.1 hv₂_b.2).symm⟩
  · have hv₂_sq : v₂ ^ 2 < 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg v₂, lt_of_le_of_ne hv₂ hbd]
    set s := Real.sqrt (1 - v₂ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq := Real.sq_sqrt (by linarith : 0 ≤ 1 - v₂ ^ 2)
    set σ : ℝ := if 0 ≤ v₀ then 1 else -1
    have hσ_sq : σ ^ 2 = 1 := by by_cases hv : 0 ≤ v₀ <;> simp [σ, hv]
    have hσ_ne : σ ≠ 0 := by by_cases hv : 0 ≤ v₀ <;> simp [σ, hv]
    have hsinσ : Real.sin (σ * Real.arccos v₂) = σ * s := by
      by_cases hv : 0 ≤ v₀ <;> simp [σ, hv, Real.sin_arccos, s]
    have hcosσ : Real.cos (σ * Real.arccos v₂) = v₂ := by
      by_cases hv : 0 ≤ v₀ <;> simp [σ, hv, Real.cos_arccos hv₂_b.1 hv₂_b.2]
    refine ⟨σ * Real.arccos v₂, Real.arsinh (v₁ / (σ * s)), ?_, ?_, hcosσ.symm⟩
    · rw [hsinσ, Real.cosh_arsinh,
        show 1 + (v₁ / (σ * s)) ^ 2 = v₀ ^ 2 / s ^ 2 by
          rw [div_pow, mul_pow, hσ_sq, one_mul]
          field_simp [hs_pos.ne']
          change s ^ 2 = 1 - v₂ ^ 2 at hs_sq
          linarith,
        Real.sqrt_div (sq_nonneg v₀), Real.sqrt_sq_eq_abs, Real.sqrt_sq hs_pos.le]
      by_cases hv : 0 ≤ v₀
      · simp [σ, hv, abs_of_nonneg hv]; field_simp [hs_pos.ne']
      · simp [σ, hv, abs_of_neg (lt_of_not_ge hv)]; field_simp [hs_pos.ne']
    · rw [Real.sinh_arsinh, hsinσ]; field_simp [hσ_ne, hs_pos.ne']

/-- Existence of hyperbolic-trigonometric Clairaut angles for unit timelike vectors with
`|v₂| < 1`. -/
theorem exists_upsilon3PaperAngles_of_lt {v₀ v₁ v₂ : ℝ} (hnorm : -(v₀ ^ 2) + v₁ ^ 2 - v₂ ^ 2 = -1)
    (hv₂ : |v₂| < 1) :
    ∃ φ₃ θ₃ : ℝ, v₀ = Real.sin φ₃ * Real.cosh θ₃ ∧
      v₁ = Real.sinh θ₃ * Real.sin φ₃ ∧ v₂ = Real.cos φ₃ :=
  exists_upsilon3PaperAngles hnorm hv₂.le (fun h ↦ absurd h hv₂.ne)

/-- Exact characterization of vectors representable by `IsUpsilon3PaperAngles`. -/
theorem exists_upsilon3PaperAngles_iff (v₀ v₁ v₂ : ℝ) :
    (∃ φ₃ θ₃ : ℝ, v₀ = Real.sin φ₃ * Real.cosh θ₃ ∧
        v₁ = Real.sinh θ₃ * Real.sin φ₃ ∧ v₂ = Real.cos φ₃) ↔
      -(v₀ ^ 2) + v₁ ^ 2 - v₂ ^ 2 = -1 ∧ |v₂| ≤ 1 ∧ (|v₂| = 1 → v₀ = 0) := by
  refine ⟨fun ⟨φ₃, θ₃, hv₀, hv₁, hv₂⟩ ↦ ?_,
    fun ⟨h1, h2, h3⟩ ↦ exists_upsilon3PaperAngles h1 h2 h3⟩
  subst hv₀ hv₁ hv₂; have hch := Real.cosh_sq_sub_sinh_sq θ₃; have htr := Real.cos_sq_add_sin_sq φ₃
  refine ⟨by linear_combination -(Real.sin φ₃ ^ 2) * hch - htr,
    Real.abs_cos_le_one φ₃, fun hcos ↦ ?_⟩
  have hcos_sq : Real.cos φ₃ ^ 2 = 1 := by rw [← sq_abs, hcos, one_pow]
  have hsin_sq : Real.sin φ₃ ^ 2 = 0 := by linarith
  rw [sq_eq_zero_iff.mp hsin_sq, zero_mul]

/-- Universal `(-, +, -)` timelike Clairaut angle relation along `γ` on `I` for Branch 2. -/
def IsUpsilon3AltTimelikeAngles (f₁ f₃ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (c : ℝ)
    (φ₃ θ₃ : ℝ → ℝ) (I : Set ℝ) : Prop := IsUpsilon3TimelikeAngles f₁ f₃ γ c φ₃ θ₃ I
theorem isUpsilon3AltTimelikeAngles_def (f₁ f₃ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (c : ℝ)
    (φ₃ θ₃ : ℝ → ℝ) (I : Set ℝ) :
    IsUpsilon3AltTimelikeAngles f₁ f₃ γ c φ₃ θ₃ I =
      IsUpsilon3TimelikeAngles f₁ f₃ γ c φ₃ θ₃ I := rfl
@[simp, grind =] theorem isUpsilon3AltTimelikeAngles_iff {f₁ f₃ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ}
    {c : ℝ} {φ₃ θ₃ : ℝ → ℝ} {I : Set ℝ} :
    IsUpsilon3AltTimelikeAngles f₁ f₃ γ c φ₃ θ₃ I ↔
      ∀ s ∈ I, f₃ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sinh (φ₃ s) ∧
        f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cosh (φ₃ s) * Real.sin (θ₃ s) ∧
        deriv (fun r ↦ γ r 2) s = c * Real.cosh (φ₃ s) * Real.cos (θ₃ s) := Iff.rfl

/-- Constant timelike Lagrangian `-f₁² β̇² + f₃² θ̇² - ṫ² = -(c ^ 2)` on Branch 2. -/
theorem IsUpsilon3AltTimelikeAngles.lagrangian_eq {f₁ f₃ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c : ℝ}
    {φ₃ θ₃ : ℝ → ℝ} {I : Set ℝ} (hang : IsUpsilon3AltTimelikeAngles f₁ f₃ γ c φ₃ θ₃ I)
    {s : ℝ} (hs : s ∈ I) :
    -(f₁ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2) +
        f₃ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 - deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2) :=
  IsUpsilon3TimelikeAngles.lagrangian_eq hang hs

/-- Angle existence for Branch 2: any timelike vector `(v₀, v₁, v₂)` with
`-v₀² + v₁² - v₂² = -(c²)` (`0 < c`) admits universal Clairaut angles `(φ₃, θ₃)`. -/
theorem exists_upsilon3AltTimelikeAngles {c v₀ v₁ v₂ : ℝ} (hc : 0 < c)
    (hnorm : -(v₀ ^ 2) + v₁ ^ 2 - v₂ ^ 2 = -(c ^ 2)) :
    ∃ φ₃ θ₃ : ℝ, v₁ = c * Real.sinh φ₃ ∧
      v₀ = c * Real.cosh φ₃ * Real.sin θ₃ ∧ v₂ = c * Real.cosh φ₃ * Real.cos θ₃ :=
  exists_upsilon3TimelikeAngles hc hnorm

/-- Hyperbolic-trigonometric Clairaut angle relation along `γ` on `I` for Branch 2 of `Υ³`. -/
def IsUpsilon3AltPaperAngles (f₁ f₃ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ)
    (φ₃ θ₃ : ℝ → ℝ) (I : Set ℝ) : Prop := IsUpsilon3PaperAngles f₁ f₃ γ φ₃ θ₃ I
theorem isUpsilon3AltPaperAngles_def (f₁ f₃ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ)
    (φ₃ θ₃ : ℝ → ℝ) (I : Set ℝ) :
    IsUpsilon3AltPaperAngles f₁ f₃ γ φ₃ θ₃ I = IsUpsilon3PaperAngles f₁ f₃ γ φ₃ θ₃ I := rfl

end EulerLagrangeAndAngles

/-! ### 4. Clairaut's Theorem on Both Branches of `Υ³` -/
section ClairautTheorems

section
variable (U : Opens (Fin 3 → ℝ)) (f₂ f₄ : ℝ → ℝ)
  (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
  (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
  (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
  (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)

/-- **Forward Clairaut theorem on Branch 1 of `Υ³`**: along any geodesic `γ` of `upsilon3Metric`
on `(a, b)`, both Clairaut invariants `-2 f₂(t)² β̇`, `2 f₄(t)² θ̇` and the Lagrangian speed are
constant. -/
theorem upsilon3_clairaut_forward {γ : ℝ → U} {a b : ℝ}
    (hgeo : (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b)) :
    (∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      -2 * f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = C₁ ∧
      2 * f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = C₂) ∧
    (∃ c₀ : ℝ, ∀ s ∈ Ioo a b,
      -(f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2) +
        f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = c₀) := by
  obtain ⟨hu2, hel⟩ :=
    (upsilon3_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).mp hgeo
  obtain ⟨C₁, hC₁⟩ := diagMetric_clairaut_const hf₂ hu2 (-2) 0 fun s hs ↦ (hel s hs).1
  obtain ⟨C₂, hC₂⟩ := diagMetric_clairaut_const hf₄ hu2 2 1 fun s hs ↦ (hel s hs).2.1
  obtain ⟨c₀, hc₀⟩ := diagMetric_constant_lagrangian_of_geodesic U (upsilon3Weights f₂ f₄)
    (upsilon3Weights_contDiffOn U f₂ f₄ hf₂ hf₄) (upsilon3Weights_ne_zero U f₂ f₄ hf₂_ne hf₄_ne)
    hu2 hgeo
  refine ⟨⟨C₁, C₂, fun s hs ↦ ⟨hC₁ s hs, hC₂ s hs⟩⟩, c₀, fun s hs ↦ ?_⟩
  have hsum := hc₀ s hs; rw [Fin.sum_univ_three] at hsum
  simp only [upsilon3Weights_zero, upsilon3Weights_one, upsilon3Weights_two] at hsum; linarith

/-- **Universal angle form of forward Clairaut on Branch 1**. -/
theorem upsilon3_clairaut_forward_angles {γ : ℝ → U} {a b c : ℝ} {φ₃ θ₃ : ℝ → ℝ}
    (hgeo : (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hang : IsUpsilon3TimelikeAngles f₂ f₄ (fun r ↦ (γ r).1) c φ₃ θ₃ (Ioo a b)) :
    ∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      -2 * f₂ ((γ s).1 2) * c * Real.cosh (φ₃ s) * Real.sin (θ₃ s) = C₁ ∧
      2 * f₄ ((γ s).1 2) * c * Real.sinh (φ₃ s) = C₂ := by
  obtain ⟨⟨C₁, C₂, hC⟩, _⟩ := upsilon3_clairaut_forward U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne hgeo
  refine ⟨C₁, C₂, fun s hs ↦ ?_⟩
  obtain ⟨hθ, hβ, _⟩ := hang s hs; obtain ⟨hC₁, hC₂⟩ := hC s hs
  exact ⟨by linear_combination hC₁ - (-2 * f₂ ((γ s).1 2)) * hβ,
    by linear_combination hC₂ - (2 * f₄ ((γ s).1 2)) * hθ⟩

/-- **Hyperbolic-trigonometric angle form of forward Clairaut on Branch 1**. -/
theorem upsilon3_clairaut_forward_paperAngles {γ : ℝ → U} {a b : ℝ} {φ₃ θ₃ : ℝ → ℝ}
    (hgeo : (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hang : IsUpsilon3PaperAngles f₂ f₄ (fun r ↦ (γ r).1) φ₃ θ₃ (Ioo a b)) :
    ∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      2 * f₂ ((γ s).1 2) * Real.sin (φ₃ s) * Real.cosh (θ₃ s) = C₁ ∧
      2 * f₄ ((γ s).1 2) * Real.sinh (θ₃ s) * Real.sin (φ₃ s) = C₂ := by
  obtain ⟨⟨C₁, C₂, hC⟩, _⟩ := upsilon3_clairaut_forward U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne hgeo
  refine ⟨-C₁, C₂, fun s hs ↦ ?_⟩
  obtain ⟨hβ, hθ, _⟩ := hang s hs; obtain ⟨hC₁, hC₂⟩ := hC s hs; dsimp only at hβ hθ
  refine ⟨?_, by linear_combination hC₂ - (2 * f₄ ((γ s).1 2)) * hθ⟩
  rw [mul_assoc (2 * f₂ ((γ s).1 2)), ← hβ]; linarith [hC₁]

/-- **Converse Clairaut theorem on Branch 1 of `Υ³`**: a `C²` curve on `(a, b)` with constant
Lagrangian speed `c₀`, constant Clairaut invariants, and no constant-`t` open subinterval is a
geodesic of `upsilon3Metric`. -/
theorem upsilon3_clairaut_converse {γ : ℝ → U} {a b c₀ C₁ C₂ : ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hspeed : ∀ s ∈ Ioo a b, -(f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2) +
        f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = c₀)
    (hC₁ : ∀ s ∈ Ioo a b, -2 * f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, 2 * f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = C₂)
    (hno_const : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b →
      ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c d, (γ s).1 2 = t₀) :
    (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) := by
  refine diagMetric_isPseudoGeodesicCurveOn_of_constantSpeed_eulerLagrange U (upsilon3Weights f₂ f₄)
    (upsilon3Weights_contDiffOn U f₂ f₄ hf₂ hf₄) (upsilon3Weights_ne_zero U f₂ f₄ hf₂_ne hf₄_ne)
    hu2 c₀ (fun s hs ↦ ?_) 2 (fun s hs k' hk' ↦ ?_) ((dense_deriv_ne_zero_iff_no_const_subinterval
      ((proj2_contDiff.of_le (by norm_num)).comp_contDiffOn (hu2.of_le (by norm_num)))).mpr
      hno_const)
  · rw [Fin.sum_univ_three]
    simp only [upsilon3Weights_zero, upsilon3Weights_one, upsilon3Weights_two]
    linarith [hspeed s hs]
  · rw [upsilon3Weights_fderiv_sum hf₂ hf₄ (γ s) _ k']; simp only [hk', ↓reduceIte]
    fin_cases k'
    · exact deriv_eq_zero_of_eq_const_on_Ioo hs fun r hr ↦ by
        simpa [upsilon3Weights_zero, mul_neg, neg_mul] using hC₁ r hr
    · exact deriv_eq_zero_of_eq_const_on_Ioo hs fun r hr ↦ by
        simpa [upsilon3Weights_one] using hC₂ r hr
    · exact absurd rfl hk'

/-- **Universal angle form of converse Clairaut on Branch 1**. -/
theorem upsilon3_clairaut_converse_angles {γ : ℝ → U} {a b c C₁ C₂ : ℝ} {φ₃ θ₃ : ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hang : IsUpsilon3TimelikeAngles f₂ f₄ (fun r ↦ (γ r).1) c φ₃ θ₃ (Ioo a b))
    (hC₁ : ∀ s ∈ Ioo a b, -2 * f₂ ((γ s).1 2) * c * Real.cosh (φ₃ s) * Real.sin (θ₃ s) = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, 2 * f₄ ((γ s).1 2) * c * Real.sinh (φ₃ s) = C₂)
    (hno_const : ∀ c' d' : ℝ, a ≤ c' → c' < d' → d' ≤ b →
      ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c' d', (γ s).1 2 = t₀) :
    (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) :=
  upsilon3_clairaut_converse U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne hu2 (c₀ := -(c ^ 2))
    (C₁ := C₁) (C₂ := C₂)
    (fun s hs ↦ hang.lagrangian_eq hs)
    (fun s hs ↦ by
      obtain ⟨_, hβ, _⟩ := hang s hs; linear_combination hC₁ s hs + (-2 * f₂ ((γ s).1 2)) * hβ)
    (fun s hs ↦ by
      obtain ⟨hθ, _, _⟩ := hang s hs; linear_combination hC₂ s hs + (2 * f₄ ((γ s).1 2)) * hθ)
    hno_const

/-- **Hyperbolic-trigonometric angle form of converse Clairaut on Branch 1**. -/
theorem upsilon3_clairaut_converse_paperAngles {γ : ℝ → U} {a b C₁ C₂ : ℝ} {φ₃ θ₃ : ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hang : IsUpsilon3PaperAngles f₂ f₄ (fun r ↦ (γ r).1) φ₃ θ₃ (Ioo a b))
    (hC₁ : ∀ s ∈ Ioo a b, 2 * f₂ ((γ s).1 2) * Real.sin (φ₃ s) * Real.cosh (θ₃ s) = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, 2 * f₄ ((γ s).1 2) * Real.sinh (θ₃ s) * Real.sin (φ₃ s) = C₂)
    (hno_const : ∀ c' d' : ℝ, a ≤ c' → c' < d' → d' ≤ b →
      ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c' d', (γ s).1 2 = t₀) :
    (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) :=
  upsilon3_clairaut_converse U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne hu2 (c₀ := -1) (C₁ := -C₁) (C₂ := C₂)
    (fun s hs ↦ hang.lagrangian_eq hs)
    (fun s hs ↦ by
      obtain ⟨hβ, _, _⟩ := hang s hs
      dsimp only at hβ
      linear_combination -hC₁ s hs - (2 * f₂ ((γ s).1 2)) * hβ)
    (fun s hs ↦ by
      obtain ⟨_, hθ, _⟩ := hang s hs
      linear_combination hC₂ s hs + (2 * f₄ ((γ s).1 2)) * hθ)
    hno_const

end

section
variable (U : Opens (Fin 3 → ℝ)) (f₁ f₃ : ℝ → ℝ)
  (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
  (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
  (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
  (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)

/-- **Forward Clairaut theorem on Branch 2 of `Υ³`**. -/
theorem upsilon3Alt_clairaut_forward {γ : ℝ → U} {a b : ℝ}
    (hgeo : (upsilon3AltMetric U f₁ f₃ hf₁ hf₃ hf₁_ne hf₃_ne).IsPseudoGeodesicCurveOn γ (Ioo a b)) :
    (∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      -2 * f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = C₁ ∧
      2 * f₃ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = C₂) ∧
    (∃ c₀ : ℝ, ∀ s ∈ Ioo a b,
      -(f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2) +
        f₃ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = c₀) :=
  upsilon3_clairaut_forward U f₁ f₃ hf₁ hf₃ hf₁_ne hf₃_ne hgeo

/-- **Universal angle form of forward Clairaut on Branch 2**. -/
theorem upsilon3Alt_clairaut_forward_angles {γ : ℝ → U} {a b c : ℝ} {φ₃ θ₃ : ℝ → ℝ}
    (hgeo : (upsilon3AltMetric U f₁ f₃ hf₁ hf₃ hf₁_ne hf₃_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hang : IsUpsilon3AltTimelikeAngles f₁ f₃ (fun r ↦ (γ r).1) c φ₃ θ₃ (Ioo a b)) :
    ∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      -2 * f₁ ((γ s).1 2) * c * Real.cosh (φ₃ s) * Real.sin (θ₃ s) = C₁ ∧
      2 * f₃ ((γ s).1 2) * c * Real.sinh (φ₃ s) = C₂ :=
  upsilon3_clairaut_forward_angles U f₁ f₃ hf₁ hf₃ hf₁_ne hf₃_ne hgeo hang

/-- **Converse Clairaut theorem on Branch 2 of `Υ³`**. -/
theorem upsilon3Alt_clairaut_converse {γ : ℝ → U} {a b c₀ C₁ C₂ : ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hspeed : ∀ s ∈ Ioo a b, -(f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2) +
        f₃ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = c₀)
    (hC₁ : ∀ s ∈ Ioo a b, -2 * f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, 2 * f₃ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = C₂)
    (hno_const : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c d, (γ s).1 2 = t₀) :
    (upsilon3AltMetric U f₁ f₃ hf₁ hf₃ hf₁_ne hf₃_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) :=
  upsilon3_clairaut_converse U f₁ f₃ hf₁ hf₃ hf₁_ne hf₃_ne hu2 hspeed hC₁ hC₂ hno_const

/-- **Universal angle form of converse Clairaut on Branch 2**. -/
theorem upsilon3Alt_clairaut_converse_angles {γ : ℝ → U} {a b c C₁ C₂ : ℝ} {φ₃ θ₃ : ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hang : IsUpsilon3AltTimelikeAngles f₁ f₃ (fun r ↦ (γ r).1) c φ₃ θ₃ (Ioo a b))
    (hC₁ : ∀ s ∈ Ioo a b, -2 * f₁ ((γ s).1 2) * c * Real.cosh (φ₃ s) * Real.sin (θ₃ s) = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, 2 * f₃ ((γ s).1 2) * c * Real.sinh (φ₃ s) = C₂)
    (hno_const : ∀ c' d' : ℝ, a ≤ c' → c' < d' → d' ≤ b →
      ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c' d', (γ s).1 2 = t₀) :
    (upsilon3AltMetric U f₁ f₃ hf₁ hf₃ hf₁_ne hf₃_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) :=
  upsilon3_clairaut_converse_angles U f₁ f₃ hf₁ hf₃ hf₁_ne hf₃_ne hu2 hang hC₁ hC₂ hno_const

end
end ClairautTheorems

/-! ### 5. Angle-Ansatz Errata Counterexamples -/
section AngleErrata

/-- Counterexample showing that the hyperbolic-trigonometric angle ansatz cannot represent unit
timelike vectors with `|ṫ| > 1`, such as `(0, 1, √2)`. -/
theorem upsilon3_eq_3_22_fast_t_erratum :
    -((0 : ℝ) ^ 2) + 1 ^ 2 - Real.sqrt 2 ^ 2 = -1 ∧
      ¬ ∃ φ₃ θ₃ : ℝ, (0 : ℝ) = Real.sin φ₃ * Real.cosh θ₃ ∧
        (1 : ℝ) = Real.sinh θ₃ * Real.sin φ₃ ∧ Real.sqrt 2 = Real.cos φ₃ := by
  refine ⟨by norm_num [Real.sq_sqrt], ?_⟩; rintro ⟨φ₃, _, _, _, hcos⟩
  linarith [Real.cos_le_one φ₃, Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)]

/-- Boundary counterexample showing `(1, 1, 1)` is unit timelike with `|v₂| ≤ 1` yet has no
`IsUpsilon3PaperAngles` representation. -/
theorem upsilon3_eq_3_22_null_v2_erratum :
    -((1 : ℝ) ^ 2) + 1 ^ 2 - 1 ^ 2 = -1 ∧ |(1 : ℝ)| ≤ 1 ∧
      ¬ ∃ φ₃ θ₃ : ℝ, (1 : ℝ) = Real.sin φ₃ * Real.cosh θ₃ ∧
        (1 : ℝ) = Real.sinh θ₃ * Real.sin φ₃ ∧ (1 : ℝ) = Real.cos φ₃ := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [exists_upsilon3PaperAngles_iff]; rintro ⟨_, _, hnull⟩; exact one_ne_zero (hnull (by norm_num))

end AngleErrata

/-! ### 6. Non-Vacuity Witness and Additional Errata Counterexamples -/
section Witness
private def witnessU : Opens (Fin 3 → ℝ) :=
  ⟨{p : Fin 3 → ℝ | 0 < p 2}, isOpen_lt continuous_const (continuous_apply 2)⟩
private def witnessF₂ : ℝ → ℝ := fun t ↦ Real.sqrt 2 * t
private def witnessF₄ : ℝ → ℝ := fun t ↦ t
private def witnessCurve (s : ℝ) : witnessU :=
  ⟨![Real.arctan s, Real.arctan s, Real.sqrt (s ^ 2 + 1)], Real.sqrt_pos.mpr (by positivity)⟩
private lemma witnessF₂_contDiffOn :
    ContDiffOn ℝ ∞ witnessF₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (witnessU : Set (Fin 3 → ℝ))) :=
  (contDiff_const.mul contDiff_id).contDiffOn
private lemma witnessF₄_contDiffOn :
    ContDiffOn ℝ ∞ witnessF₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (witnessU : Set (Fin 3 → ℝ))) :=
  contDiff_id.contDiffOn
private lemma witnessF₂_ne : ∀ p ∈ (witnessU : Set (Fin 3 → ℝ)), witnessF₂ (p 2) ≠ 0 :=
  fun p hp ↦ mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (ne_of_gt hp)
private lemma witnessF₄_ne : ∀ p ∈ (witnessU : Set (Fin 3 → ℝ)), witnessF₄ (p 2) ≠ 0 :=
  fun _ hp ↦ ne_of_gt hp
private lemma witness_deriv_f₂ (x : ℝ) : deriv witnessF₂ x = Real.sqrt 2 :=
  (((hasDerivAt_id' x).const_mul (Real.sqrt 2)).deriv.trans (mul_one _))
private lemma witness_deriv_f₄ (x : ℝ) : deriv witnessF₄ x = 1 := (hasDerivAt_id' x).deriv
private lemma witness_unitSpeed : ∀ p ∈ (witnessU : Set (Fin 3 → ℝ)),
    -(deriv witnessF₂ (p 2) ^ 2) + deriv witnessF₄ (p 2) ^ 2 = -1 := fun p _ ↦ by
  rw [witness_deriv_f₂, witness_deriv_f₄, Real.sq_sqrt (by norm_num)]; norm_num
private lemma witness_pos1 (s : ℝ) : 0 < s ^ 2 + 1 := by positivity
private lemma witness_sq1 (s : ℝ) : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 :=
  Real.sq_sqrt (witness_pos1 s).le
private lemma witness_derivs (s : ℝ) :
    deriv (fun r ↦ (witnessCurve r).1 0) s = 1 / (1 + s ^ 2) ∧
    deriv (fun r ↦ (witnessCurve r).1 1) s = 1 / (1 + s ^ 2) ∧
    deriv (fun r ↦ (witnessCurve r).1 2) s = s / Real.sqrt (s ^ 2 + 1) := by
  refine ⟨(Real.hasDerivAt_arctan s).deriv, (Real.hasDerivAt_arctan s).deriv, ?_⟩
  have hpoly : HasDerivAt (fun r : ℝ ↦ r ^ 2 + 1) (2 * s) s := by
    simpa using ((hasDerivAt_id' s).pow 2).add_const 1
  change deriv (fun r : ℝ ↦ Real.sqrt (r ^ 2 + 1)) s = _
  rw [(hpoly.sqrt (witness_pos1 s).ne').deriv]
  field_simp [(Real.sqrt_pos.mpr (witness_pos1 s)).ne']
private lemma witness_timelike_angles :
    IsUpsilon3TimelikeAngles witnessF₂ witnessF₄ (fun s ↦ (witnessCurve s).1) 1
      (fun s ↦ Real.arsinh (1 / Real.sqrt (s ^ 2 + 1)))
      (fun s ↦ Real.arcsin (Real.sqrt 2 / Real.sqrt (s ^ 2 + 2))) (Ioo 0 1) := fun s hs ↦ by
  obtain ⟨hβ, hθ, ht⟩ := witness_derivs s
  have h1 := witness_pos1 s; have h2 : 0 < s ^ 2 + 2 := by positivity
  have hs1 := Real.sqrt_pos.mpr h1; have hs2 := Real.sqrt_pos.mpr h2
  have hcosh : Real.cosh (Real.arsinh (1 / Real.sqrt (s ^ 2 + 1))) =
      Real.sqrt (s ^ 2 + 2) / Real.sqrt (s ^ 2 + 1) := by
    rw [Real.cosh_arsinh, show 1 + (1 / Real.sqrt (s ^ 2 + 1)) ^ 2 = (s ^ 2 + 2) / (s ^ 2 + 1) by
      rw [div_pow, one_pow, witness_sq1]; field_simp [h1.ne']; ring, Real.sqrt_div h2.le]
  have hcos : Real.cos (Real.arcsin (Real.sqrt 2 / Real.sqrt (s ^ 2 + 2))) =
      s / Real.sqrt (s ^ 2 + 2) := by
    rw [Real.cos_arcsin, show 1 - (Real.sqrt 2 / Real.sqrt (s ^ 2 + 2)) ^ 2 =
        s ^ 2 / (s ^ 2 + 2) by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h2.le]; field_simp [h2.ne']; ring,
      Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs.1.le]
  refine ⟨?_, ?_, by rw [ht, hcosh, hcos, one_mul]; field_simp [hs1.ne', hs2.ne']⟩
  · rw [hθ, Real.sinh_arsinh, one_mul]
    change Real.sqrt (s ^ 2 + 1) * (1 / (1 + s ^ 2)) = 1 / Real.sqrt (s ^ 2 + 1)
    field_simp [hs1.ne', h1.ne']; linarith [witness_sq1 s]
  · rw [hβ, hcosh, Real.sin_arcsin (le_trans (by norm_num) (div_nonneg (Real.sqrt_nonneg 2) hs2.le))
      ((div_le_one hs2).mpr (Real.sqrt_le_sqrt (by linarith [sq_nonneg s]))), one_mul]
    change Real.sqrt 2 * Real.sqrt (s ^ 2 + 1) * (1 / (1 + s ^ 2)) =
      Real.sqrt (s ^ 2 + 2) / Real.sqrt (s ^ 2 + 1) * (Real.sqrt 2 / Real.sqrt (s ^ 2 + 2))
    field_simp [hs1.ne', hs2.ne', h1.ne']; nlinarith [witness_sq1 s]
private lemma witness_paper_angles :
    IsUpsilon3PaperAngles witnessF₂ witnessF₄ (fun s ↦ (witnessCurve s).1)
      (fun s ↦ Real.arccos (s / Real.sqrt (s ^ 2 + 1))) (fun _ ↦ Real.arsinh 1)
      (Ioo 0 1) := fun s hs ↦ by
  obtain ⟨hβ, hθ, ht⟩ := witness_derivs s
  have h1 := witness_pos1 s; have hs1 := Real.sqrt_pos.mpr h1
  have hsin : Real.sin (Real.arccos (s / Real.sqrt (s ^ 2 + 1))) = 1 / Real.sqrt (s ^ 2 + 1) := by
    rw [Real.sin_arccos, show 1 - (s / Real.sqrt (s ^ 2 + 1)) ^ 2 = 1 / (s ^ 2 + 1) by
      rw [div_pow, witness_sq1]; field_simp [h1.ne']; ring,
      Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hcosh1 : Real.cosh (Real.arsinh 1) = Real.sqrt 2 := by rw [Real.cosh_arsinh]; norm_num
  refine ⟨?_, ?_, by rw [ht, Real.cos_arccos (le_trans (by norm_num) (div_nonneg hs.1.le hs1.le))
      ((div_le_one hs1).mpr (Real.le_sqrt_of_sq_le (by linarith)))]⟩
  · rw [hβ, hsin, hcosh1]
    change Real.sqrt 2 * Real.sqrt (s ^ 2 + 1) * (1 / (1 + s ^ 2)) =
      1 / Real.sqrt (s ^ 2 + 1) * Real.sqrt 2
    field_simp [hs1.ne', h1.ne']; nlinarith [witness_sq1 s]
  · rw [hθ, Real.sinh_arsinh, hsin, one_mul]
    change Real.sqrt (s ^ 2 + 1) * (1 / (1 + s ^ 2)) = 1 / Real.sqrt (s ^ 2 + 1)
    field_simp [hs1.ne', h1.ne']; linarith [witness_sq1 s]
private lemma witnessCurve_contDiffOn : ContDiffOn ℝ 2 (fun s ↦ (witnessCurve s).1) (Ioo 0 1) := by
  have hcd : ContDiff ℝ 2 (fun s : ℝ ↦ (witnessCurve s).1) := contDiff_pi.mpr fun i ↦ by
    match i with
    | 0 => exact Real.contDiff_arctan
    | 1 => exact Real.contDiff_arctan
    | 2 =>
      exact ((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ (witness_pos1 s).ne'
  exact hcd.contDiffOn
private lemma witnessCurve_deriv_vec {s : ℝ} (hs : s ∈ Ioo 0 1) :
    deriv (fun r ↦ (witnessCurve r).1) s =
      ![1 / (1 + s ^ 2), 1 / (1 + s ^ 2), s / Real.sqrt (s ^ 2 + 1)] := by
  have hda := (witnessCurve_contDiffOn.differentiableOn (by norm_num) s hs).differentiableAt
    (isOpen_Ioo.mem_nhds hs)
  obtain ⟨hβ, hθ, ht⟩ := witness_derivs s
  ext i
  have hi := (hasDerivAt_pi.mp hda.hasDerivAt i).deriv
  fin_cases i <;> [exact hi.symm.trans hβ; exact hi.symm.trans hθ; exact hi.symm.trans ht]
private lemma witnessCurve_geodesic :
    (upsilon3Metric witnessU witnessF₂ witnessF₄ witnessF₂_contDiffOn witnessF₄_contDiffOn
      witnessF₂_ne witnessF₄_ne).IsPseudoGeodesicCurveOn witnessCurve (Ioo 0 1) := by
  refine upsilon3_clairaut_converse_paperAngles witnessU witnessF₂ witnessF₄
    witnessF₂_contDiffOn witnessF₄_contDiffOn witnessF₂_ne witnessF₄_ne
    witnessCurve_contDiffOn (C₁ := 4) (C₂ := 2) witness_paper_angles
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) ?_
  · obtain ⟨hβ, _, _⟩ := witness_paper_angles s hs; dsimp only at hβ
    rw [mul_assoc (2 * witnessF₂ _), ← hβ, (witness_derivs s).1]
    change 2 * (Real.sqrt 2 * Real.sqrt (s ^ 2 + 1)) * (Real.sqrt 2 * Real.sqrt (s ^ 2 + 1) *
      (1 / (1 + s ^ 2))) = 4
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(witness_pos1 s).ne']; nlinarith [hsq2, witness_sq1 s]
  · obtain ⟨_, hθ, _⟩ := witness_paper_angles s hs; dsimp only at hθ
    rw [mul_assoc (2 * witnessF₄ _), ← hθ, (witness_derivs s).2.1]
    change 2 * Real.sqrt (s ^ 2 + 1) * (Real.sqrt (s ^ 2 + 1) * (1 / (1 + s ^ 2))) = 2
    field_simp [(witness_pos1 s).ne']; linarith [witness_sq1 s]
  · intro c d hc hcd _ ⟨t₀, hconst⟩
    have hd0 := deriv_eq_zero_of_eq_const_on_Ioo
      (⟨by linarith, by linarith⟩ : (c + d) / 2 ∈ Ioo c d) hconst
    have hdpos : 0 < deriv (fun r ↦ (witnessCurve r).1 2) ((c + d) / 2) := by
      rw [(witness_derivs _).2.2]; exact div_pos (by linarith) (Real.sqrt_pos.mpr (witness_pos1 _))
    linarith

/-- Counterexample showing that the Clairaut converse fails without constant speed even for a
smooth regular strictly timelike curve over a unit-speed timelike profile:
`s ↦ (0, 0, s² + 1)` on `(0, 1)` has constant Clairaut invariants `0` and no constant-`t` open
subinterval, yet is not a geodesic of `upsilon3Metric`. -/
theorem upsilon3_converse_false_without_constantSpeed :
    ∃ (U : Opens (Fin 3 → ℝ)) (f₂ f₄ : ℝ → ℝ)
      (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
      (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) (γ : ℝ → U),
      (∀ p ∈ (U : Set (Fin 3 → ℝ)), -(deriv f₂ (p 2) ^ 2) + deriv f₄ (p 2) ^ 2 = -1) ∧
      ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo 0 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, deriv (fun r ↦ (γ r).1) s ≠ 0 ∧
        upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne (γ s)
          (deriv (fun r ↦ (γ r).1) s) (deriv (fun r ↦ (γ r).1) s) < 0) ∧
      (∀ s ∈ Ioo 0 1, -2 * f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = 0 ∧
        2 * f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = 0) ∧
      (∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 → ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c d, (γ s).1 2 = t₀) ∧
      ¬ (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo 0 1) := by
  let γ : ℝ → witnessU := fun s ↦ ⟨![0, 0, s ^ 2 + 1], witness_pos1 s⟩
  have hγ_cd : ContDiff ℝ 2 (fun s : ℝ ↦ (γ s).1) := contDiff_pi.mpr fun i ↦ by
    match i with
    | 0 => exact contDiff_const
    | 1 => exact contDiff_const
    | 2 => exact (contDiff_id.pow 2).add contDiff_const
  have hd_t : ∀ r : ℝ, deriv (fun q ↦ (γ q).1 2) r = 2 * r := fun r ↦
    (((hasDerivAt_id' r).pow 2).add_const 1).deriv.trans (by ring)
  have hdγ : ∀ s : ℝ, deriv (fun r ↦ (γ r).1) s = ![0, 0, 2 * s] := fun s ↦ by
    have hda := (hγ_cd.differentiable (by norm_num)).differentiableAt (x := s)
    ext i
    have hi := (hasDerivAt_pi.mp hda.hasDerivAt i).deriv
    fin_cases i
    · exact hi.symm.trans (deriv_const s (0 : ℝ))
    · exact hi.symm.trans (deriv_const s (0 : ℝ))
    · exact hi.symm.trans (hd_t s)
  refine ⟨witnessU, witnessF₂, witnessF₄, witnessF₂_contDiffOn, witnessF₄_contDiffOn,
    witnessF₂_ne, witnessF₄_ne, γ, witness_unitSpeed, hγ_cd.contDiffOn, fun s hs ↦ ?_, ?_, ?_, ?_⟩
  · refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h2 := congrFun h0 2; rw [hdγ] at h2; simp only [Matrix.cons_val, Pi.zero_apply] at h2
      linarith [hs.1]
    · let vT : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (γ s) := deriv (fun r ↦ (γ r).1) s
      change upsilon3Metric witnessU witnessF₂ witnessF₄ witnessF₂_contDiffOn
        witnessF₄_contDiffOn witnessF₂_ne witnessF₄_ne (γ s) vT vT < 0
      rw [upsilon3Metric_apply]
      have hv0 : (vT : Fin 3 → ℝ) 0 = 0 := by
        change deriv (fun r ↦ (γ r).1) s 0 = 0; rw [hdγ]; rfl
      have hv1 : (vT : Fin 3 → ℝ) 1 = 0 := by
        change deriv (fun r ↦ (γ r).1) s 1 = 0; rw [hdγ]; rfl
      have hv2 : (vT : Fin 3 → ℝ) 2 = 2 * s := by
        change deriv (fun r ↦ (γ r).1) s 2 = 2 * s; rw [hdγ]; rfl
      rw [hv0, hv1, hv2]
      nlinarith [hs.1]
  · intro s _; simp [show deriv (fun r ↦ (γ r).1 0) s = 0 from deriv_const s 0,
      show deriv (fun r ↦ (γ r).1 1) s = 0 from deriv_const s 0]
  · intro c d hc hcd _ ⟨t₀, hconst⟩
    have h1 := hconst ((2 * c + d) / 3) ⟨by linarith, by linarith⟩
    have h2 := hconst ((c + 2 * d) / 3) ⟨by linarith, by linarith⟩
    change ((2 * c + d) / 3) ^ 2 + 1 = t₀ at h1; change ((c + 2 * d) / 3) ^ 2 + 1 = t₀ at h2
    rcases mul_eq_zero.mp (by linarith :
      (((c + 2 * d) / 3) - ((2 * c + d) / 3)) * (((c + 2 * d) / 3) + ((2 * c + d) / 3)) = 0)
      with hzero | hzero <;> linarith
  · intro hgeo
    obtain ⟨_, hel⟩ := (upsilon3_isPseudoGeodesicCurveOn_iff_eulerLagrange witnessU witnessF₂
      witnessF₄ witnessF₂_contDiffOn witnessF₄_contDiffOn witnessF₂_ne witnessF₄_ne).mp hgeo
    have h2 := (hel (1 / 2) ⟨by norm_num, by norm_num⟩).2.2
    have hdd_t : deriv (fun r ↦ -2 * deriv (fun q ↦ (γ q).1 2) r) (1 / 2) = -4 := by
      simp_rw [hd_t]
      exact (((hasDerivAt_id' (1 / 2)).const_mul 2).const_mul (-2)).deriv.trans (by norm_num)
    have hd0 : deriv (fun q ↦ (γ q).1 0) (1 / 2) = 0 := deriv_const _ (0 : ℝ)
    have hd1 : deriv (fun q ↦ (γ q).1 1) (1 / 2) = 0 := deriv_const _ (0 : ℝ)
    rw [hdd_t, hd0, hd1] at h2; norm_num at h2

/-- Concrete unit-speed timelike geodesic counterexample on `Υ³` (over a unit-speed timelike
profile `-(f₂'²) + f₄'² = -1`) witnessing the sign and factor-of-`2` errors in the printed `t`
Euler--Lagrange equations. -/
theorem upsilon3_el_sign_erratum :
    ∃ (U : Opens (Fin 3 → ℝ)) (f₂ f₄ : ℝ → ℝ)
      (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
      (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) (γ : ℝ → U) (s : ℝ), s ∈ Ioo 0 1 ∧
      (∀ p ∈ (U : Set (Fin 3 → ℝ)), -(deriv f₂ (p 2) ^ 2) + deriv f₄ (p 2) ^ 2 = -1) ∧
      (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo 0 1) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, deriv (fun q ↦ (γ q).1) r ≠ 0 ∧
        upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne (γ r)
          (deriv (fun q ↦ (γ q).1) r) (deriv (fun q ↦ (γ q).1) r) < 0) ∧
      deriv (fun r ↦ 2 * deriv (fun q ↦ (γ q).1 2) r) s ≠
        -2 * deriv f₂ ((γ s).1 2) * f₂ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 +
          2 * deriv f₄ ((γ s).1 2) * f₄ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2 ∧
      -deriv (deriv (fun q ↦ (γ q).1 2)) s ≠
        deriv f₂ ((γ s).1 2) * f₂ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 +
          deriv f₄ ((γ s).1 2) * f₄ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2 := by
  have hs : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, hel⟩ := (upsilon3_isPseudoGeodesicCurveOn_iff_eulerLagrange witnessU witnessF₂
    witnessF₄ witnessF₂_contDiffOn witnessF₄_contDiffOn witnessF₂_ne witnessF₄_ne).mp
    witnessCurve_geodesic
  have h2 := (hel (1 / 2) hs).2.2
  have hdt_diff : DifferentiableAt ℝ (fun r ↦ deriv (fun q ↦ (witnessCurve q).1 2) r) (1 / 2) :=
    ((curve_coord_deriv_contDiffOn witnessCurve_contDiffOn 2).differentiableOn
      one_ne_zero (1 / 2) hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  obtain ⟨hβ, hθ, _⟩ := witness_derivs (1 / 2)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set rsq := Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1)
  set den := (1 / (1 + (1 / 2 : ℝ) ^ 2)) ^ 2
  set val := rsq * den
  have hpos : 0 < val := by positivity
  have hw2 : (witnessCurve (1 / 2)).1 2 = rsq := rfl
  rw [witness_deriv_f₂, witness_deriv_f₄, hβ, hθ] at h2; dsimp only [witnessF₂, witnessF₄] at h2
  rw [hw2, ((hdt_diff.hasDerivAt).const_mul (-2 : ℝ)).deriv] at h2
  have hd2 : deriv (deriv (fun q ↦ (witnessCurve q).1 2)) (1 / 2) = val := by
    have h2' : -2 * deriv (deriv (fun q ↦ (witnessCurve q).1 2)) (1 / 2) = -2 * val := by
      calc -2 * deriv (deriv (fun q ↦ (witnessCurve q).1 2)) (1 / 2)
        _ = -2 * Real.sqrt 2 * (Real.sqrt 2 * rsq) * den + 2 * 1 * rsq * den := h2
        _ = -2 * (Real.sqrt 2 ^ 2) * val + 2 * val := by simp only [val]; ring
        _ = -2 * val := by rw [hsq2]; ring
    linarith
  refine ⟨witnessU, witnessF₂, witnessF₄, witnessF₂_contDiffOn, witnessF₄_contDiffOn,
    witnessF₂_ne, witnessF₄_ne, witnessCurve, 1 / 2, hs, witness_unitSpeed, witnessCurve_geodesic,
    fun r hr ↦ ?_, ?_, ?_⟩
  · have hdv := witnessCurve_deriv_vec hr
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h0' := congrFun h0 0; rw [hdv] at h0'
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0'
      have hpos_r : 0 < 1 / (1 + r ^ 2) := by positivity
      linarith
    · have hL := witness_paper_angles.lagrangian_eq hr
      obtain ⟨hβr, hθr, htr⟩ := witness_derivs r
      let vT : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (witnessCurve r) :=
        deriv (fun q ↦ (witnessCurve q).1) r
      change upsilon3Metric witnessU witnessF₂ witnessF₄ witnessF₂_contDiffOn
        witnessF₄_contDiffOn witnessF₂_ne witnessF₄_ne (witnessCurve r) vT vT < 0
      rw [upsilon3Metric_apply]
      have hv0 : (vT : Fin 3 → ℝ) 0 = 1 / (1 + r ^ 2) := by
        change deriv (fun q ↦ (witnessCurve q).1) r 0 = _; rw [hdv]; rfl
      have hv1 : (vT : Fin 3 → ℝ) 1 = 1 / (1 + r ^ 2) := by
        change deriv (fun q ↦ (witnessCurve q).1) r 1 = _; rw [hdv]; rfl
      have hv2 : (vT : Fin 3 → ℝ) 2 = r / Real.sqrt (r ^ 2 + 1) := by
        change deriv (fun q ↦ (witnessCurve q).1) r 2 = _; rw [hdv]; rfl
      rw [hv0, hv1, hv2]
      rw [hβr, hθr, htr] at hL
      linarith
  · rw [((hdt_diff.hasDerivAt).const_mul (2 : ℝ)).deriv, witness_deriv_f₂, witness_deriv_f₄, hβ, hθ]
    dsimp only [witnessF₂, witnessF₄]; rw [hw2, hd2]; intro heq
    have heq' : 2 * val = -2 * val := by
      calc 2 * val
        _ = -2 * Real.sqrt 2 * (Real.sqrt 2 * rsq) * den + 2 * 1 * rsq * den := heq
        _ = -2 * (Real.sqrt 2 ^ 2) * val + 2 * val := by simp only [val]; ring
        _ = -2 * val := by rw [hsq2]; ring
    linarith
  · rw [witness_deriv_f₂, witness_deriv_f₄, hβ, hθ]
    dsimp only [witnessF₂, witnessF₄]; rw [hw2, hd2]; intro heq
    have heq' : -val = 3 * val := by
      calc -val
        _ = Real.sqrt 2 * (Real.sqrt 2 * rsq) * den + 1 * rsq * den := heq
        _ = (Real.sqrt 2 ^ 2) * val + val := by simp only [val]; ring
        _ = 3 * val := by rw [hsq2]; ring
    linarith

/-- **Non-vacuity witness for the elliptic rotational hypersurface `Υ³`**: on `U = {p | 0 < p 2}`
with `f₂(t) = √2 t, f₄(t) = t`, `upsilon3Metric` equals the `fderiv ℝ (upsilon3Map f₂ f₄)` pullback,
`upsilon3Frame` is pseudo-orthonormal, and `γ(s) = (arctan s, arctan s, √(s² + 1))` is a geodesic
on `(0, 1)` admitting both `IsUpsilon3TimelikeAngles` (`c = 1`, `C₁ = -4, C₂ = 2`) and
`IsUpsilon3PaperAngles`. -/
theorem exists_upsilon3_timelike_geodesic_witness :
    ∃ (U : Opens (Fin 3 → ℝ)) (f₂ f₄ : ℝ → ℝ)
      (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
      (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
      (γ : ℝ → U) (φ₃ θ₃ φp θp : ℝ → ℝ),
      (∀ p ∈ (U : Set (Fin 3 → ℝ)), -(deriv f₂ (p 2) ^ 2) + deriv f₄ (p 2) ^ 2 = -1) ∧
      (∀ (p : U) (u v : Fin 3 → ℝ), upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne p u v =
          e24Inner (fderiv ℝ (upsilon3Map f₂ f₄) p.1 u) (fderiv ℝ (upsilon3Map f₂ f₄) p.1 v)) ∧
      (∀ p ∈ (U : Set (Fin 3 → ℝ)),
        PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign ![-1, 1, -1, 1]
          (upsilon3Frame f₂ f₄ p)) ∧
      (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo 0 1) ∧
      IsUpsilon3TimelikeAngles f₂ f₄ (fun s ↦ (γ s).1) 1 φ₃ θ₃ (Ioo 0 1) ∧
      IsUpsilon3PaperAngles f₂ f₄ (fun s ↦ (γ s).1) φp θp (Ioo 0 1) ∧
      (∀ s ∈ Ioo 0 1,
        -2 * f₂ ((γ s).1 2) * 1 * Real.cosh (φ₃ s) * Real.sin (θ₃ s) = -4 ∧
        2 * f₄ ((γ s).1 2) * 1 * Real.sinh (φ₃ s) = 2) := by
  let φ₃ : ℝ → ℝ := fun s ↦ Real.arsinh (1 / Real.sqrt (s ^ 2 + 1))
  let θ₃ : ℝ → ℝ := fun s ↦ Real.arcsin (Real.sqrt 2 / Real.sqrt (s ^ 2 + 2))
  refine ⟨witnessU, witnessF₂, witnessF₄, witnessF₂_contDiffOn, witnessF₄_contDiffOn,
    witnessF₂_ne, witnessF₄_ne, witnessCurve, φ₃, θ₃,
    fun s ↦ Real.arccos (s / Real.sqrt (s ^ 2 + 1)), fun _ ↦ Real.arsinh 1, witness_unitSpeed,
    upsilon3Metric_eq_pullback witnessU witnessF₂ witnessF₄ witnessF₂_contDiffOn
      witnessF₄_contDiffOn witnessF₂_ne witnessF₄_ne witness_unitSpeed,
    fun p hp ↦ isPseudoOrthonormalFrame_upsilon3Frame
      ((witnessF₂_contDiffOn.contDiffAt (image_proj2_mem_nhds hp)).differentiableAt (by simp))
      ((witnessF₄_contDiffOn.contDiffAt (image_proj2_mem_nhds hp)).differentiableAt (by simp))
      (witnessF₂_ne p hp) (witnessF₄_ne p hp) (witness_unitSpeed p hp),
    witnessCurve_geodesic, witness_timelike_angles, witness_paper_angles, fun s hs ↦ ?_⟩
  obtain ⟨hθ, hβ, _⟩ := witness_timelike_angles s hs; dsimp only at hθ hβ
  obtain ⟨hβ', hθ', _⟩ := witness_derivs s
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hw2 : (witnessCurve s).1 2 = Real.sqrt (s ^ 2 + 1) := rfl
  refine ⟨?_, ?_⟩
  · rw [show -2 * witnessF₂ ((witnessCurve s).1 2) * 1 * Real.cosh (φ₃ s) * Real.sin (θ₃ s) =
        -2 * (witnessF₂ ((witnessCurve s).1 2) * (1 * Real.cosh (φ₃ s) * Real.sin (θ₃ s))) by
      ring, ← hβ, hβ']
    dsimp only [witnessF₂]; rw [hw2]
    field_simp [(witness_pos1 s).ne']; nlinarith [hsq2, witness_sq1 s]
  · rw [mul_assoc (2 * witnessF₄ _), ← hθ, hθ']
    dsimp only [witnessF₄]; rw [hw2]; field_simp [(witness_pos1 s).ne']; linarith [witness_sq1 s]
end Witness
end Papers.arxiv_2108_00224
