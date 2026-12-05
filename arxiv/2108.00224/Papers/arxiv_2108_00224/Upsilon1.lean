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

public import Papers.arxiv_2108_00224.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Hyperbolic Surface of Rotation `Υ¹` and Clairaut's Theorem

This module formalizes Section 3.1 (`main.tex`, lines 462--720) of `arXiv:2108.00224`, developing
the hyperbolic rotational hypersurface `Υ¹ ⊂ E_2^4` for both planar profile branches
`γ(t) = (f₁(t), 0, 0, f₄(t))` and `γ(t) = (0, f₂(t), f₃(t), 0)`:

1. **Parametrizations, pullback metrics, and adapted pseudo-orthonormal frames**:
   `upsilon1Map`, `upsilon1Metric`, `upsilon1Normal`, `upsilon1Frame`, and their Branch 2
   counterparts `upsilon1AltMap`, `upsilon1AltMetric`, `upsilon1AltNormal`, `upsilon1AltFrame`,
   together with pullback identification along `fderiv ℝ` via `diagMetric_eq_pullback`.
2. **Euler--Lagrange characterization and Clairaut's theorem (Theorem 4)**:
   exact coordinate Euler--Lagrange equations, the universal `(+, -, -)` timelike Clairaut angle
   relation `IsUpsilon1TimelikeAngles` with angle existence `exists_upsilon1TimelikeAngles` (and
   `(-, +, -)` Branch 2 counterpart `IsUpsilon1AltTimelikeAngles`), and forward and converse
   Clairaut theorems for both branches (`upsilon1_clairaut_forward`, `upsilon1_clairaut_converse`,
   `upsilon1Alt_clairaut_forward`, `upsilon1Alt_clairaut_converse`).
3. **Angle-ansatz erratum and non-vacuity witness**:
   `paper_eq_3_4_not_unit_timelike` and an explicit non-meridian unit-speed timelike geodesic
   witness on `f₁ = sinh, f₄ = cosh` (`exists_upsilon1_timelike_geodesic_witness`). Curve-level
   general geodesic ODEs (Theorem 5) and genuine-geodesic ODE counterexamples live in
   `GeodesicODEs`.

## Main declarations

- `Papers.«arxiv-2108.00224».upsilon1Map`, `upsilon1Weights`, `upsilon1Metric`,
  `upsilon1Metric_eq_pullback`, `upsilon1Normal`, `upsilon1Frame`,
  `isPseudoOrthonormalFrame_upsilon1Frame`
- `Papers.«arxiv-2108.00224».upsilon1AltMap`, `upsilon1AltWeights`, `upsilon1AltMetric`,
  `upsilon1AltMetric_eq_pullback`, `upsilon1AltNormal`, `upsilon1AltFrame`,
  `isPseudoOrthonormalFrame_upsilon1AltFrame`
- `Papers.«arxiv-2108.00224».upsilon1_isPseudoGeodesicCurveOn_iff_eulerLagrange`,
  `upsilon1Alt_isPseudoGeodesicCurveOn_iff_eulerLagrange`
- `Papers.«arxiv-2108.00224».IsUpsilon1TimelikeAngles`, `exists_upsilon1TimelikeAngles`,
  `IsUpsilon1AltTimelikeAngles`, `exists_upsilon1AltTimelikeAngles`
- `Papers.«arxiv-2108.00224».upsilon1_clairaut_forward`, `upsilon1_clairaut_forward_angles`,
  `upsilon1_clairaut_converse`, `upsilon1_clairaut_converse_angles`,
  `upsilon1Alt_clairaut_forward`, `upsilon1Alt_clairaut_converse`
- `Papers.«arxiv-2108.00224».paper_eq_3_4_not_unit_timelike`,
  `exists_upsilon1_timelike_geodesic_witness`

## Source correspondence

- `main.tex` (`arXiv:2108.00224`):
  - Section 3.1, `(3.1)`: `upsilon1Map`, `e24Inner_coordPartial_upsilon1Map`, `upsilon1Metric`,
    `upsilon1Metric_eq_pullback`, `upsilon1AltMap`, `upsilon1AltMetric_eq_pullback`.
  - Section 3.1, `(3.2)`--`(3.8)` and Theorem 4: `upsilon1Frame`, `IsUpsilon1TimelikeAngles`,
    `upsilon1_clairaut_forward`, `upsilon1_clairaut_converse`, `upsilon1Alt_clairaut_forward`,
    `upsilon1Alt_clairaut_converse`.
  - Section 3.1, `(3.9)` and Theorem 5: curve-level ODEs in `GeodesicODEs`.

## Formalization notes

1. Missing factor `2` in `f₄' f₄ α̇²` and flipped sign on the LHS of the `t` Euler--Lagrange
   equation (`main.tex:544--546, 602, 623--624`). The exact equation is
   `d/ds (-2 ṫ) = 2 f₁' f₁ ẋ² - 2 f₄' f₄ α̇²`.
2. Equation `(3.4)` (`f₁ ẋ = cos φ₁, f₄ α̇ = cosh θ₁ sin φ₁, ṫ = sinh θ₁ sin φ₁`) fails the
   unit timelike condition `L = -1` (giving `cos² φ₁ - cosh(2 θ₁) sin² φ₁`; see
   `paper_eq_3_4_not_unit_timelike`). The universal `(+, -, -)` timelike parametrization
   `(c sinh φ₁, c cosh φ₁ cos θ₁, c cosh φ₁ sin θ₁)` gives `L = -c²` identically and covers all
   timelike tangent vectors (`exists_upsilon1TimelikeAngles`).
3. The converse of Theorem 4 requires constant speed `L = c₀` (realized for timelike curves by
   `IsUpsilon1TimelikeAngles` with constant `c > 0`), in addition to having no open subinterval on
   which `t` is constant.
4. Theorem 5's `dt/dx` (missing `±`) and `dt/dα` discrepancies are witnessed on a genuine
   unit-speed timelike geodesic in `GeodesicODEs`.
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

private lemma image_proj2_mem_nhds {U : Opens (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (hp : p ∈ U) :
    ((fun q : Fin 3 → ℝ ↦ q 2) '' (U : Set (Fin 3 → ℝ))) ∈ 𝓝 (p 2) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp U.isOpen p hp
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (p 2) hε) fun t ht ↦ ?_
  refine ⟨Function.update p 2 t, hball ?_, by simp⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i; fin_cases i <;> simpa [Real.dist_eq] using (by first | exact hε | exact ht)

private lemma rotSurf_differentiableAt {a b g0 g1 g2 g3 : ℝ → ℝ} {q : Fin 3 → ℝ}
    (ha : DifferentiableAt ℝ a (q 2)) (hb : DifferentiableAt ℝ b (q 2))
    (hg0 : Differentiable ℝ g0) (hg1 : Differentiable ℝ g1)
    (hg2 : Differentiable ℝ g2) (hg3 : Differentiable ℝ g3) :
    DifferentiableAt ℝ (fun p : Fin 3 → ℝ ↦
      ![a (p 2) * g0 (p 0), b (p 2) * g1 (p 1), a (p 2) * g2 (p 0), b (p 2) * g3 (p 1)]) q := by
  have hp0 : DifferentiableAt ℝ (fun p : Fin 3 → ℝ ↦ p 0) q :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun p : Fin 3 → ℝ ↦ p 1) q :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt
  refine differentiableAt_pi.mpr fun k ↦ ?_
  fin_cases k
  · exact (ha.comp q proj2CLM.differentiableAt).mul ((hg0 _).comp q hp0)
  · exact (hb.comp q proj2CLM.differentiableAt).mul ((hg1 _).comp q hp1)
  · exact (ha.comp q proj2CLM.differentiableAt).mul ((hg2 _).comp q hp0)
  · exact (hb.comp q proj2CLM.differentiableAt).mul ((hg3 _).comp q hp1)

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
  have hcomp := hfderiv.comp_hasDerivAt (p k) hupd
  rw [Function.update_eq_self] at hcomp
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
  have hfd : fderiv ℝ (fun q : Fin 3 → ℝ ↦ f (q 2) ^ 2) p =
      (2 • f (p 2) ^ 1) • fderiv ℝ (fun q : Fin 3 → ℝ ↦ f (q 2)) p := (hg.pow 2).fderiv
  rw [hfd, smul_apply, pow_one, two_nsmul, smul_eq_mul, deriv_update_proj2 hf k]
  split_ifs <;> ring

private lemma fderiv_neg_sq_proj2 {f : ℝ → ℝ} {p : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f (p 2))
    (k : Fin 3) :
    fderiv ℝ (fun q : Fin 3 → ℝ ↦ -(f (q 2) ^ 2)) p (Pi.single k 1) =
      if k = 2 then -(2 * deriv f (p 2) * f (p 2)) else 0 := by
  have hg : HasFDerivAt (fun q : Fin 3 → ℝ ↦ f (q 2))
      (fderiv ℝ (fun q : Fin 3 → ℝ ↦ f (q 2)) p) p :=
    (hf.comp p proj2CLM.differentiableAt).hasFDerivAt
  have hfd : fderiv ℝ (fun q : Fin 3 → ℝ ↦ -(f (q 2) ^ 2)) p =
      -((2 • f (p 2) ^ 1) • fderiv ℝ (fun q : Fin 3 → ℝ ↦ f (q 2)) p) :=
    (hg.pow 2).fun_neg.fderiv
  rw [hfd, neg_apply, smul_apply, pow_one, two_nsmul, smul_eq_mul, deriv_update_proj2 hf k]
  split_ifs <;> ring

private lemma curve_coord_deriv_contDiffOn {γ : ℝ → Fin 3 → ℝ} {a b : ℝ}
    (hγ : ContDiffOn ℝ 2 γ (Ioo a b)) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun s ↦ deriv (fun r ↦ γ r i) s) (Ioo a b) := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ γ) (Ioo a b) := fun s hs ↦
    ((hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)).fderiv_right (by norm_num)).contDiffWithinAt
  have heq : deriv γ = fun s ↦ fderiv ℝ γ s 1 := funext fun s ↦ (fderiv_apply_one_eq_deriv).symm
  have hd1 : ContDiffOn ℝ 1 (deriv γ) (Ioo a b) := by rw [heq]; exact hfd.clm_apply contDiffOn_const
  have hi_eq : EqOn (fun s ↦ deriv (fun r ↦ γ r i) s) (fun s ↦ deriv γ s i) (Ioo a b) :=
    fun s hs ↦ (hasDerivAt_pi.mp ((hγ.differentiableOn (by norm_num) s hs).differentiableAt
      (isOpen_Ioo.mem_nhds hs)).hasDerivAt i).deriv
  exact ((ContinuousLinearMap.proj (R := ℝ) i : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn
    hd1).congr hi_eq

private lemma const_on_Ioo_of_deriv_eq_zero {g : ℝ → ℝ} {a b : ℝ}
    (hg_diff : DifferentiableOn ℝ g (Ioo a b)) (hg_deriv : ∀ s ∈ Ioo a b, deriv g s = 0) :
    ∃ C : ℝ, ∀ s ∈ Ioo a b, g s = C := by
  by_cases hne : (Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨g s₀, fun s hs ↦ ?_⟩
    refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero hg_diff (fun z hz ↦ ?_) hs hs₀
    rw [fderivWithin_of_isOpen isOpen_Ioo hz]
    apply ContinuousLinearMap.ext; intro v
    have hv : v = v • (1 : ℝ) := by simp
    conv_lhs => rw [hv]
    rw [map_smul, smul_eq_mul, fderiv_apply_one_eq_deriv, hg_deriv z hz, mul_zero, zero_apply]
  · refine ⟨0, fun s hs ↦ absurd ⟨s, hs⟩ hne⟩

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
    ∃ C : ℝ, ∀ s ∈ Ioo a b, c * f ((γ s).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 idx) s = C := by
  have ht_cd : ContDiffOn ℝ 2 (fun s ↦ (γ s).1 2) (Ioo a b) :=
    (proj2_contDiff.of_le (by norm_num)).comp_contDiffOn hu2
  have hmaps : MapsTo (fun s ↦ (γ s).1 2) (Ioo a b)
      ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))) := fun s _ ↦ ⟨(γ s).1, (γ s).2, rfl⟩
  have hft : DifferentiableOn ℝ (fun s ↦ c * f ((γ s).1 2) ^ 2) (Ioo a b) :=
    ((contDiffOn_const (c := c)).mul
      (((hf.of_le (by simp)).comp ht_cd hmaps).pow 2)).differentiableOn (by norm_num)
  exact const_on_Ioo_of_deriv_eq_zero
    (hft.mul ((curve_coord_deriv_contDiffOn hu2 idx).differentiableOn one_ne_zero)) hder

private lemma diagMetric_speed_eq_lagrangian {n : ℕ} (U : Opens (Fin n → ℝ))
    (w : Fin n → (Fin n → ℝ) → ℝ) (hw_s : ∀ i : Fin n, ContDiffOn ℝ ∞ (w i) U)
    (hw_ne : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i : Fin n, w i x ≠ 0) {γ : ℝ → U} {a b s : ℝ}
    (hs : s ∈ Ioo a b) (hγ : ContDiffOn ℝ 2 (fun r ↦ (γ r).1) (Ioo a b))
    (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) γ s) :
    diagMetric U w hw_s hw_ne (γ s) (curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Ioo a b) s)
        (curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Ioo a b) s) =
      ∑ i : Fin n, w i (γ s).1 * deriv (fun r ↦ (γ r).1 i) s ^ 2 := by
  have hda : DifferentiableAt ℝ (fun r ↦ (γ r).1) s :=
    (hγ.differentiableOn (by norm_num) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hmd_val : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (Subtype.val : U → Fin n → ℝ) (γ s) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hcv : (curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Ioo a b) s : Fin n → ℝ) =
      deriv (fun r ↦ (γ r).1) s := by
    have hcomp := mfderiv_comp_apply s hmd_val hmd (1 : TangentSpace 𝓘(ℝ, ℝ) s)
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hcomp
    have hf_deriv : fderiv ℝ (fun r ↦ (γ r).1) s 1 = deriv (fun r ↦ (γ r).1) s :=
      fderiv_apply_one_eq_deriv
    have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ)
          ((Subtype.val : U → Fin n → ℝ) ∘ γ) s (1 : ℝ) : Fin n → ℝ) =
        fderiv ℝ (fun r ↦ (γ r).1) s 1 := by
      rw [show ((Subtype.val : U → Fin n → ℝ) ∘ γ) = fun r ↦ (γ r).1 from rfl,
        mfderiv_eq_fderiv]; rfl
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs), curveVelocity_apply]
    exact hcomp.symm.trans (h2.trans hf_deriv)
  rw [diagMetric_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Ioo a b) s : Fin n → ℝ) i =
      deriv (fun r ↦ (γ r).1 i) s := by
    rw [hcv]; exact (hasDerivAt_pi.mp hda.hasDerivAt i).deriv.symm
  change w i (γ s).1 * _ * _ = _; rw [hi, sq, mul_assoc]

private lemma diagMetric_constant_lagrangian_of_geodesic {n : ℕ} (U : Opens (Fin n → ℝ))
    (w : Fin n → (Fin n → ℝ) → ℝ) (hw_s : ∀ i : Fin n, ContDiffOn ℝ ∞ (w i) U)
    (hw_ne : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i : Fin n, w i x ≠ 0) {γ : ℝ → U} {a b : ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hgeo : (diagMetric U w hw_s hw_ne).IsPseudoGeodesicCurveOn γ (Ioo a b)) :
    ∃ c₀ : ℝ, ∀ s ∈ Ioo a b,
      ∑ i : Fin n, w i (γ s).1 * deriv (fun r ↦ (γ r).1 i) s ^ 2 = c₀ := by
  by_cases hne : (Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨∑ i : Fin n, w i (γ s₀).1 * deriv (fun r ↦ (γ r).1 i) s₀ ^ 2, fun s hs ↦ ?_⟩
    have hmd_s := (hgeo.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt
      two_ne_zero
    have hmd_s₀ := (hgeo.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hs₀)).mdifferentiableAt
      two_ne_zero
    rw [← diagMetric_speed_eq_lagrangian U w hw_s hw_ne hs hu2 hmd_s,
      ← diagMetric_speed_eq_lagrangian U w hw_s hw_ne hs₀ hu2 hmd_s₀]
    exact hgeo.apply_curveVelocityWithin_eq_of_isPreconnected isPreconnected_Ioo hs hs₀
  · exact ⟨0, fun s hs ↦ absurd ⟨s, hs⟩ hne⟩

private lemma exists_cos_sin_of_sq_add_sq_eq_one {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsq : 1 - x ^ 2 = y ^ 2 := by linarith
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, Real.cos_arccos hx1 hx2, ?_⟩
    rw [Real.sin_arccos, hsq, Real.sqrt_sq hy]
  · refine ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx1 hx2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hsq, Real.sqrt_sq_eq_abs,
      abs_of_neg (lt_of_not_ge hy), neg_neg]

private lemma signed_hyperbolic_circ_norm (c φ θ : ℝ) :
    (c * Real.sinh φ) ^ 2 - (c * Real.cosh φ * Real.cos θ) ^ 2 -
      (c * Real.cosh φ * Real.sin θ) ^ 2 = -(c ^ 2) := by
  have hch := cosh_sq' φ
  have htr : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  calc (c * Real.sinh φ) ^ 2 - (c * Real.cosh φ * Real.cos θ) ^ 2 -
        (c * Real.cosh φ * Real.sin θ) ^ 2
    _ = c ^ 2 * Real.sinh φ ^ 2 -
          c ^ 2 * Real.cosh φ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = c ^ 2 * Real.sinh φ ^ 2 - c ^ 2 * (Real.sinh φ ^ 2 + 1) * 1 := by rw [htr, hch]; ring
    _ = -(c ^ 2) := by ring

end Helpers

/-! ### 1. Branch 1 of `Υ¹`: Parametrization, Metric, Pullback, and Adapted Frame -/

section Branch1

/-- Hyperbolic surface of rotation `Υ¹(x, α, t)` in `E_2^4` generated by the planar profile
curve `γ(t) = (f₁(t), 0, 0, f₄(t))`. Here `p 0 = x`, `p 1 = α`, and `p 2 = t`. -/
def upsilon1Map (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![f₁ (p 2) * Real.cosh (p 0), f₄ (p 2) * Real.sinh (p 1),
    f₁ (p 2) * Real.sinh (p 0), f₄ (p 2) * Real.cosh (p 1)]

theorem upsilon1Map_def (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1Map f₁ f₄ p = ![f₁ (p 2) * Real.cosh (p 0), f₄ (p 2) * Real.sinh (p 1),
      f₁ (p 2) * Real.sinh (p 0), f₄ (p 2) * Real.cosh (p 1)] := rfl
@[simp, grind =] theorem upsilon1Map_zero (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1Map f₁ f₄ p 0 = f₁ (p 2) * Real.cosh (p 0) := rfl
@[simp, grind =] theorem upsilon1Map_one (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1Map f₁ f₄ p 1 = f₄ (p 2) * Real.sinh (p 1) := rfl
@[simp, grind =] theorem upsilon1Map_two (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1Map f₁ f₄ p 2 = f₁ (p 2) * Real.sinh (p 0) := rfl
@[simp, grind =] theorem upsilon1Map_three (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1Map f₁ f₄ p 3 = f₄ (p 2) * Real.cosh (p 1) := rfl

/-- Coordinate partial `∂_x Υ¹` of `upsilon1Map f₁ f₄`. -/
theorem coordPartial_upsilon1Map_zero (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    PseudoEuclidean.coordPartial 0 (upsilon1Map f₁ f₄) p =
      ![f₁ (p 2) * Real.sinh (p 0), 0, f₁ (p 2) * Real.cosh (p 0), 0] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  fin_cases a <;> first
    | simpa using (Real.hasDerivAt_cosh (p 0)).const_mul (f₁ (p 2))
    | simpa using (Real.hasDerivAt_sinh (p 0)).const_mul (f₁ (p 2))
    | simpa using hasDerivAt_const (p 0) _

/-- Coordinate partial `∂_α Υ¹` of `upsilon1Map f₁ f₄`. -/
theorem coordPartial_upsilon1Map_one (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    PseudoEuclidean.coordPartial 1 (upsilon1Map f₁ f₄) p =
      ![0, f₄ (p 2) * Real.cosh (p 1), 0, f₄ (p 2) * Real.sinh (p 1)] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  fin_cases a <;> first
    | simpa using (Real.hasDerivAt_sinh (p 1)).const_mul (f₄ (p 2))
    | simpa using (Real.hasDerivAt_cosh (p 1)).const_mul (f₄ (p 2))
    | simpa using hasDerivAt_const (p 1) _

/-- Coordinate partial `∂_t Υ¹` of `upsilon1Map f₁ f₄` when `f₁, f₄` are differentiable at
`p 2`. -/
theorem coordPartial_upsilon1Map_two {f₁ f₄ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 2)) (hf₄ : DifferentiableAt ℝ f₄ (p 2)) :
    PseudoEuclidean.coordPartial 2 (upsilon1Map f₁ f₄) p =
      ![deriv f₁ (p 2) * Real.cosh (p 0), deriv f₄ (p 2) * Real.sinh (p 1),
        deriv f₁ (p 2) * Real.sinh (p 0), deriv f₄ (p 2) * Real.cosh (p 1)] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  fin_cases a <;> first
    | simpa using hf₁.hasDerivAt.mul_const _ | simpa using hf₄.hasDerivAt.mul_const _

private lemma coordPartial_upsilon1Map_match {f₁ f₄ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 2)) (hf₄ : DifferentiableAt ℝ f₄ (p 2)) (i : Fin 3) :
    PseudoEuclidean.coordPartial i (upsilon1Map f₁ f₄) p =
      match i with
      | 0 => ![f₁ (p 2) * Real.sinh (p 0), 0, f₁ (p 2) * Real.cosh (p 0), 0]
      | 1 => ![0, f₄ (p 2) * Real.cosh (p 1), 0, f₄ (p 2) * Real.sinh (p 1)]
      | 2 => ![deriv f₁ (p 2) * Real.cosh (p 0), deriv f₄ (p 2) * Real.sinh (p 1),
        deriv f₁ (p 2) * Real.sinh (p 0), deriv f₄ (p 2) * Real.cosh (p 1)] := by
  fin_cases i <;> [exact coordPartial_upsilon1Map_zero f₁ f₄ p;
    exact coordPartial_upsilon1Map_one f₁ f₄ p; exact coordPartial_upsilon1Map_two hf₁ hf₄]

/-- Diagonal first-fundamental-form weights `![f₁², -f₄², -1]` for Branch 1 of `Υ¹`. -/
def upsilon1Weights (f₁ f₄ : ℝ → ℝ) : Fin 3 → (Fin 3 → ℝ) → ℝ :=
  ![fun p ↦ f₁ (p 2) ^ 2, fun p ↦ -(f₄ (p 2) ^ 2), fun _ ↦ -1]

theorem upsilon1Weights_def (f₁ f₄ : ℝ → ℝ) :
    upsilon1Weights f₁ f₄ = ![fun p ↦ f₁ (p 2) ^ 2, fun p ↦ -(f₄ (p 2) ^ 2), fun _ ↦ -1] := rfl
@[simp, grind =] theorem upsilon1Weights_zero (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1Weights f₁ f₄ 0 p = f₁ (p 2) ^ 2 := rfl
@[simp, grind =] theorem upsilon1Weights_one (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1Weights f₁ f₄ 1 p = -(f₄ (p 2) ^ 2) := rfl
@[simp, grind =] theorem upsilon1Weights_two (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1Weights f₁ f₄ 2 p = -1 := rfl

/-- General pairwise `E_2^4` inner products and orthogonality of coordinate partials of
`upsilon1Map f₁ f₄`. -/
theorem e24Inner_coordPartial_upsilon1Map {f₁ f₄ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 2)) (hf₄ : DifferentiableAt ℝ f₄ (p 2)) (i j : Fin 3) :
    e24Inner (PseudoEuclidean.coordPartial i (upsilon1Map f₁ f₄) p)
        (PseudoEuclidean.coordPartial j (upsilon1Map f₁ f₄) p) =
      if i = j then
        ![f₁ (p 2) ^ 2, -(f₄ (p 2) ^ 2), deriv f₄ (p 2) ^ 2 - deriv f₁ (p 2) ^ 2] i
      else 0 := by
  rw [coordPartial_upsilon1Map_match hf₁ hf₄ i, coordPartial_upsilon1Map_match hf₁ hf₄ j]
  fin_cases i <;> fin_cases j <;> simp [e24Inner_apply] <;> ring_nf <;>
    (try rw [cosh_sq' (p 0)]) <;> (try rw [cosh_sq' (p 1)]) <;> ring

/-- Under unit-speed timelike profile condition `f₄'² - f₁'² = -1`, coordinate partials of
`upsilon1Map f₁ f₄` are orthogonal with squared norms `upsilon1Weights f₁ f₄`. -/
theorem e24Inner_coordPartial_upsilon1Map_of_unitSpeed {f₁ f₄ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 2)) (hf₄ : DifferentiableAt ℝ f₄ (p 2))
    (hunit : deriv f₄ (p 2) ^ 2 - deriv f₁ (p 2) ^ 2 = -1) (i j : Fin 3) :
    e24Inner (PseudoEuclidean.coordPartial i (upsilon1Map f₁ f₄) p)
        (PseudoEuclidean.coordPartial j (upsilon1Map f₁ f₄) p) =
      if i = j then upsilon1Weights f₁ f₄ i p else 0 := by
  rw [e24Inner_coordPartial_upsilon1Map hf₁ hf₄ i j]
  split_ifs with hij
  · subst hij; fin_cases i <;> [rfl; rfl; simpa [upsilon1Weights_two] using hunit]
  · rfl

/-- Unit spacelike normal vector field `N_n` of Branch 1 of `Υ¹` in `E_2^4`. -/
def upsilon1Normal (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![deriv f₄ (p 2) * Real.cosh (p 0), deriv f₁ (p 2) * Real.sinh (p 1),
    deriv f₄ (p 2) * Real.sinh (p 0), deriv f₁ (p 2) * Real.cosh (p 1)]

theorem upsilon1Normal_def (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1Normal f₁ f₄ p = ![deriv f₄ (p 2) * Real.cosh (p 0), deriv f₁ (p 2) * Real.sinh (p 1),
      deriv f₄ (p 2) * Real.sinh (p 0), deriv f₁ (p 2) * Real.cosh (p 1)] := rfl

/-- Under `f₄'² - f₁'² = -1`, `upsilon1Normal f₁ f₄` is a unit spacelike normal to `upsilon1Map`. -/
theorem isUnitNormalAt_upsilon1Normal {f₁ f₄ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 2)) (hf₄ : DifferentiableAt ℝ f₄ (p 2))
    (hunit : deriv f₄ (p 2) ^ 2 - deriv f₁ (p 2) ^ 2 = -1) :
    PseudoEuclidean.IsUnitNormalAt e24Sign (upsilon1Map f₁ f₄) (upsilon1Normal f₁ f₄) p := by
  have hc0 := Real.cosh_sq_sub_sinh_sq (p 0)
  have hc1 := Real.cosh_sq_sub_sinh_sq (p 1)
  have hself : e24Inner (upsilon1Normal f₁ f₄ p) (upsilon1Normal f₁ f₄ p) = 1 := by
    simp only [upsilon1Normal_def, e24Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination -(deriv f₄ (p 2) ^ 2) * hc0 + (deriv f₁ (p 2) ^ 2) * hc1 - hunit
  refine ⟨by rw [← e24Inner_def, hself]; norm_num, fun i ↦ ?_⟩
  rw [← e24Inner_def, coordPartial_upsilon1Map_match hf₁ hf₄ i]
  fin_cases i
  · simp [upsilon1Normal_def, e24Inner_apply]; ring
  · simp [upsilon1Normal_def, e24Inner_apply]; ring
  · simp [upsilon1Normal_def, e24Inner_apply]; ring_nf; rw [cosh_sq' (p 0), cosh_sq' (p 1)]; ring

/-- Adapted pseudo-orthonormal frame `(N_x, N_α, N_t, N_n)` with signature `![1, -1, -1, 1]`
along Branch 1 of `Υ¹`. -/
def upsilon1Frame (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![(f₁ (p 2))⁻¹ • PseudoEuclidean.coordPartial 0 (upsilon1Map f₁ f₄) p,
    (f₄ (p 2))⁻¹ • PseudoEuclidean.coordPartial 1 (upsilon1Map f₁ f₄) p,
    PseudoEuclidean.coordPartial 2 (upsilon1Map f₁ f₄) p, upsilon1Normal f₁ f₄ p]

theorem upsilon1Frame_def (f₁ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1Frame f₁ f₄ p = ![(f₁ (p 2))⁻¹ • PseudoEuclidean.coordPartial 0 (upsilon1Map f₁ f₄) p,
      (f₄ (p 2))⁻¹ • PseudoEuclidean.coordPartial 1 (upsilon1Map f₁ f₄) p,
      PseudoEuclidean.coordPartial 2 (upsilon1Map f₁ f₄) p, upsilon1Normal f₁ f₄ p] := rfl

private lemma upsilon1Frame_match {f₁ f₄ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 2)) (hf₄ : DifferentiableAt ℝ f₄ (p 2))
    (hf₁_ne : f₁ (p 2) ≠ 0) (hf₄_ne : f₄ (p 2) ≠ 0) (a : Fin 4) :
    upsilon1Frame f₁ f₄ p a =
      match a with
      | 0 => ![Real.sinh (p 0), 0, Real.cosh (p 0), 0]
      | 1 => ![0, Real.cosh (p 1), 0, Real.sinh (p 1)]
      | 2 => ![deriv f₁ (p 2) * Real.cosh (p 0), deriv f₄ (p 2) * Real.sinh (p 1),
        deriv f₁ (p 2) * Real.sinh (p 0), deriv f₄ (p 2) * Real.cosh (p 1)]
      | 3 => ![deriv f₄ (p 2) * Real.cosh (p 0), deriv f₁ (p 2) * Real.sinh (p 1),
        deriv f₄ (p 2) * Real.sinh (p 0), deriv f₁ (p 2) * Real.cosh (p 1)] := by
  fin_cases a
  · simp [upsilon1Frame_def, coordPartial_upsilon1Map_zero, inv_mul_cancel_left₀ hf₁_ne]
  · simp [upsilon1Frame_def, coordPartial_upsilon1Map_one, inv_mul_cancel_left₀ hf₄_ne]
  · exact coordPartial_upsilon1Map_two hf₁ hf₄
  · rfl

/-- `upsilon1Frame f₁ f₄ p` is a pseudo-orthonormal frame in `(E_2^4, e24Sign)` with causal signs
`![1, -1, -1, 1]`. -/
theorem isPseudoOrthonormalFrame_upsilon1Frame {f₁ f₄ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 2)) (hf₄ : DifferentiableAt ℝ f₄ (p 2))
    (hf₁_ne : f₁ (p 2) ≠ 0) (hf₄_ne : f₄ (p 2) ≠ 0)
    (hunit : deriv f₄ (p 2) ^ 2 - deriv f₁ (p 2) ^ 2 = -1) :
    PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign ![1, -1, -1, 1] (upsilon1Frame f₁ f₄ p) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun a b ↦ ?_⟩
  change e24Inner (upsilon1Frame f₁ f₄ p a) (upsilon1Frame f₁ f₄ p b) = _
  rw [upsilon1Frame_match hf₁ hf₄ hf₁_ne hf₄_ne a, upsilon1Frame_match hf₁ hf₄ hf₁_ne hf₄_ne b]
  fin_cases a <;> fin_cases b <;> simp [e24Inner_apply] <;> ring_nf <;>
    (try rw [cosh_sq' (p 0)]) <;> (try rw [cosh_sq' (p 1)]) <;> linarith

/-- Smoothness of `upsilon1Weights f₁ f₄` on `U`. -/
theorem upsilon1Weights_contDiffOn (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ)))) :
    ∀ i : Fin 3, ContDiffOn ℝ ∞ (upsilon1Weights f₁ f₄ i) U := fun i ↦ by
  have hm : MapsTo (fun p : Fin 3 → ℝ ↦ p 2) U ((fun p : Fin 3 → ℝ ↦ p 2) '' U) :=
    Set.mapsTo_image _ _
  fin_cases i <;> [exact (hf₁.comp proj2_contDiff.contDiffOn hm).pow 2;
    exact ((hf₄.comp proj2_contDiff.contDiffOn hm).pow 2).neg; exact contDiffOn_const]

/-- Nonvanishing of `upsilon1Weights f₁ f₄` on `U`. -/
theorem upsilon1Weights_ne_zero (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) :
    ∀ p ∈ (U : Set (Fin 3 → ℝ)), ∀ i : Fin 3, upsilon1Weights f₁ f₄ i p ≠ 0 := fun p hp i ↦ by
  fin_cases i <;> [exact pow_ne_zero 2 (hf₁_ne p hp);
    exact neg_ne_zero.mpr (pow_ne_zero 2 (hf₄_ne p hp)); norm_num]

/-- Induced diagonal pseudo-Riemannian metric `f₁(t)² dx² - f₄(t)² dα² - dt²` for Branch 1
of `Υ¹` on `U : Opens (Fin 3 → ℝ)`. -/
def upsilon1Metric (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 3 → ℝ)) (M := U) :=
  diagMetric U (upsilon1Weights f₁ f₄)
    (upsilon1Weights_contDiffOn U f₁ f₄ hf₁ hf₄) (upsilon1Weights_ne_zero U f₁ f₄ hf₁_ne hf₄_ne)

@[simp, grind =]
theorem upsilon1Metric_apply (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    (p : U) (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    upsilon1Metric U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne p u v =
      f₁ (p.1 2) ^ 2 * u 0 * v 0 - f₄ (p.1 2) ^ 2 * u 1 * v 1 - u 2 * v 2 := by
  change diagMetric U (upsilon1Weights f₁ f₄) _ _ p u v = _
  rw [diagMetric_apply, Fin.sum_univ_three]
  simp only [upsilon1Weights_zero, upsilon1Weights_one, upsilon1Weights_two]; ring

/-- Under unit-speed timelike profile `f₄'² - f₁'² = -1`, `upsilon1Metric` coincides with the
pullback of `e24Inner` along `fderiv ℝ (upsilon1Map f₁ f₄)`. -/
theorem upsilon1Metric_eq_pullback (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    (hunit : ∀ p ∈ (U : Set (Fin 3 → ℝ)), deriv f₄ (p 2) ^ 2 - deriv f₁ (p 2) ^ 2 = -1)
    (p : U) (u v : Fin 3 → ℝ) :
    upsilon1Metric U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne p u v =
      e24Inner (fderiv ℝ (upsilon1Map f₁ f₄) p.1 u) (fderiv ℝ (upsilon1Map f₁ f₄) p.1 v) :=
  diagMetric_eq_pullback U (upsilon1Weights f₁ f₄)
    (upsilon1Weights_contDiffOn U f₁ f₄ hf₁ hf₄) (upsilon1Weights_ne_zero U f₁ f₄ hf₁_ne hf₄_ne)
    (upsilon1Map f₁ f₄)
    (fun q hq ↦ rotSurf_differentiableAt
      ((hf₁.contDiffAt (image_proj2_mem_nhds hq)).differentiableAt (by simp))
      ((hf₄.contDiffAt (image_proj2_mem_nhds hq)).differentiableAt (by simp))
      Real.differentiable_cosh Real.differentiable_sinh
      Real.differentiable_sinh Real.differentiable_cosh)
    (fun q hq i j ↦ e24Inner_coordPartial_upsilon1Map_of_unitSpeed
      ((hf₁.contDiffAt (image_proj2_mem_nhds hq)).differentiableAt (by simp))
      ((hf₄.contDiffAt (image_proj2_mem_nhds hq)).differentiableAt (by simp))
      (hunit q hq) i j) p u v

end Branch1

/-! ### 2. Branch 2 of `Υ¹`: Parametrization, Metric, Pullback, and Adapted Frame -/

section Branch2

/-- Second branch of the hyperbolic surface of rotation `Υ¹(x, α, t)` in `E_2^4` generated by
the planar profile curve `γ(t) = (0, f₂(t), f₃(t), 0)`. -/
def upsilon1AltMap (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![f₃ (p 2) * Real.sinh (p 0), f₂ (p 2) * Real.cosh (p 1),
    f₃ (p 2) * Real.cosh (p 0), f₂ (p 2) * Real.sinh (p 1)]

theorem upsilon1AltMap_def (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1AltMap f₂ f₃ p = ![f₃ (p 2) * Real.sinh (p 0), f₂ (p 2) * Real.cosh (p 1),
      f₃ (p 2) * Real.cosh (p 0), f₂ (p 2) * Real.sinh (p 1)] := rfl
@[simp, grind =] theorem upsilon1AltMap_zero (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1AltMap f₂ f₃ p 0 = f₃ (p 2) * Real.sinh (p 0) := rfl
@[simp, grind =] theorem upsilon1AltMap_one (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1AltMap f₂ f₃ p 1 = f₂ (p 2) * Real.cosh (p 1) := rfl
@[simp, grind =] theorem upsilon1AltMap_two (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1AltMap f₂ f₃ p 2 = f₃ (p 2) * Real.cosh (p 0) := rfl
@[simp, grind =] theorem upsilon1AltMap_three (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1AltMap f₂ f₃ p 3 = f₂ (p 2) * Real.sinh (p 1) := rfl

/-- Coordinate partial `∂_x` of `upsilon1AltMap f₂ f₃`. -/
theorem coordPartial_upsilon1AltMap_zero (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    PseudoEuclidean.coordPartial 0 (upsilon1AltMap f₂ f₃) p =
      ![f₃ (p 2) * Real.cosh (p 0), 0, f₃ (p 2) * Real.sinh (p 0), 0] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  fin_cases a <;> first
    | simpa using (Real.hasDerivAt_sinh (p 0)).const_mul (f₃ (p 2))
    | simpa using (Real.hasDerivAt_cosh (p 0)).const_mul (f₃ (p 2))
    | simpa using hasDerivAt_const (p 0) _

/-- Coordinate partial `∂_α` of `upsilon1AltMap f₂ f₃`. -/
theorem coordPartial_upsilon1AltMap_one (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    PseudoEuclidean.coordPartial 1 (upsilon1AltMap f₂ f₃) p =
      ![0, f₂ (p 2) * Real.sinh (p 1), 0, f₂ (p 2) * Real.cosh (p 1)] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  fin_cases a <;> first
    | simpa using (Real.hasDerivAt_cosh (p 1)).const_mul (f₂ (p 2))
    | simpa using (Real.hasDerivAt_sinh (p 1)).const_mul (f₂ (p 2))
    | simpa using hasDerivAt_const (p 1) _

/-- Coordinate partial `∂_t` of `upsilon1AltMap f₂ f₃` when `f₂, f₃` are differentiable at
`p 2`. -/
theorem coordPartial_upsilon1AltMap_two {f₂ f₃ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (p 2)) (hf₃ : DifferentiableAt ℝ f₃ (p 2)) :
    PseudoEuclidean.coordPartial 2 (upsilon1AltMap f₂ f₃) p =
      ![deriv f₃ (p 2) * Real.sinh (p 0), deriv f₂ (p 2) * Real.cosh (p 1),
        deriv f₃ (p 2) * Real.cosh (p 0), deriv f₂ (p 2) * Real.sinh (p 1)] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  fin_cases a <;> first
    | simpa using hf₃.hasDerivAt.mul_const _ | simpa using hf₂.hasDerivAt.mul_const _

private lemma coordPartial_upsilon1AltMap_match {f₂ f₃ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (p 2)) (hf₃ : DifferentiableAt ℝ f₃ (p 2)) (i : Fin 3) :
    PseudoEuclidean.coordPartial i (upsilon1AltMap f₂ f₃) p =
      match i with
      | 0 => ![f₃ (p 2) * Real.cosh (p 0), 0, f₃ (p 2) * Real.sinh (p 0), 0]
      | 1 => ![0, f₂ (p 2) * Real.sinh (p 1), 0, f₂ (p 2) * Real.cosh (p 1)]
      | 2 => ![deriv f₃ (p 2) * Real.sinh (p 0), deriv f₂ (p 2) * Real.cosh (p 1),
        deriv f₃ (p 2) * Real.cosh (p 0), deriv f₂ (p 2) * Real.sinh (p 1)] := by
  fin_cases i <;> [exact coordPartial_upsilon1AltMap_zero f₂ f₃ p;
    exact coordPartial_upsilon1AltMap_one f₂ f₃ p; exact coordPartial_upsilon1AltMap_two hf₂ hf₃]

/-- Diagonal first-fundamental-form weights `![-f₃², f₂², -1]` for Branch 2 of `Υ¹`. -/
def upsilon1AltWeights (f₂ f₃ : ℝ → ℝ) : Fin 3 → (Fin 3 → ℝ) → ℝ :=
  ![fun p ↦ -(f₃ (p 2) ^ 2), fun p ↦ f₂ (p 2) ^ 2, fun _ ↦ -1]

theorem upsilon1AltWeights_def (f₂ f₃ : ℝ → ℝ) :
    upsilon1AltWeights f₂ f₃ =
      ![fun p ↦ -(f₃ (p 2) ^ 2), fun p ↦ f₂ (p 2) ^ 2, fun _ ↦ -1] := rfl
@[simp, grind =] theorem upsilon1AltWeights_zero (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1AltWeights f₂ f₃ 0 p = -(f₃ (p 2) ^ 2) := rfl
@[simp, grind =] theorem upsilon1AltWeights_one (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1AltWeights f₂ f₃ 1 p = f₂ (p 2) ^ 2 := rfl
@[simp, grind =] theorem upsilon1AltWeights_two (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon1AltWeights f₂ f₃ 2 p = -1 := rfl

/-- General pairwise `E_2^4` inner products and orthogonality of coordinate partials of
`upsilon1AltMap f₂ f₃`. -/
theorem e24Inner_coordPartial_upsilon1AltMap {f₂ f₃ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (p 2)) (hf₃ : DifferentiableAt ℝ f₃ (p 2)) (i j : Fin 3) :
    e24Inner (PseudoEuclidean.coordPartial i (upsilon1AltMap f₂ f₃) p)
        (PseudoEuclidean.coordPartial j (upsilon1AltMap f₂ f₃) p) =
      if i = j then
        ![-(f₃ (p 2) ^ 2), f₂ (p 2) ^ 2, deriv f₃ (p 2) ^ 2 - deriv f₂ (p 2) ^ 2] i
      else 0 := by
  rw [coordPartial_upsilon1AltMap_match hf₂ hf₃ i, coordPartial_upsilon1AltMap_match hf₂ hf₃ j]
  fin_cases i <;> fin_cases j <;> simp [e24Inner_apply] <;> ring_nf <;>
    (try rw [cosh_sq' (p 0)]) <;> (try rw [cosh_sq' (p 1)]) <;> ring

/-- Under unit-speed timelike profile condition `f₃'² - f₂'² = -1`, coordinate partials of
`upsilon1AltMap f₂ f₃` are orthogonal with squared norms `upsilon1AltWeights f₂ f₃`. -/
theorem e24Inner_coordPartial_upsilon1AltMap_of_unitSpeed {f₂ f₃ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (p 2)) (hf₃ : DifferentiableAt ℝ f₃ (p 2))
    (hunit : deriv f₃ (p 2) ^ 2 - deriv f₂ (p 2) ^ 2 = -1) (i j : Fin 3) :
    e24Inner (PseudoEuclidean.coordPartial i (upsilon1AltMap f₂ f₃) p)
        (PseudoEuclidean.coordPartial j (upsilon1AltMap f₂ f₃) p) =
      if i = j then upsilon1AltWeights f₂ f₃ i p else 0 := by
  rw [e24Inner_coordPartial_upsilon1AltMap hf₂ hf₃ i j]
  split_ifs with hij
  · subst hij; fin_cases i <;> [rfl; rfl; simpa [upsilon1AltWeights_two] using hunit]
  · rfl

/-- Unit spacelike normal vector field of Branch 2 of `Υ¹` in `E_2^4`. -/
def upsilon1AltNormal (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![deriv f₂ (p 2) * Real.sinh (p 0), deriv f₃ (p 2) * Real.cosh (p 1),
    deriv f₂ (p 2) * Real.cosh (p 0), deriv f₃ (p 2) * Real.sinh (p 1)]

/-- Adapted pseudo-orthonormal frame with signature `![-1, 1, -1, 1]` along Branch 2 of `Υ¹`. -/
def upsilon1AltFrame (f₂ f₃ : ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![(f₃ (p 2))⁻¹ • PseudoEuclidean.coordPartial 0 (upsilon1AltMap f₂ f₃) p,
    (f₂ (p 2))⁻¹ • PseudoEuclidean.coordPartial 1 (upsilon1AltMap f₂ f₃) p,
    PseudoEuclidean.coordPartial 2 (upsilon1AltMap f₂ f₃) p, upsilon1AltNormal f₂ f₃ p]

private lemma upsilon1AltFrame_match {f₂ f₃ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (p 2)) (hf₃ : DifferentiableAt ℝ f₃ (p 2))
    (hf₂_ne : f₂ (p 2) ≠ 0) (hf₃_ne : f₃ (p 2) ≠ 0) (a : Fin 4) :
    upsilon1AltFrame f₂ f₃ p a =
      match a with
      | 0 => ![Real.cosh (p 0), 0, Real.sinh (p 0), 0]
      | 1 => ![0, Real.sinh (p 1), 0, Real.cosh (p 1)]
      | 2 => ![deriv f₃ (p 2) * Real.sinh (p 0), deriv f₂ (p 2) * Real.cosh (p 1),
        deriv f₃ (p 2) * Real.cosh (p 0), deriv f₂ (p 2) * Real.sinh (p 1)]
      | 3 => ![deriv f₂ (p 2) * Real.sinh (p 0), deriv f₃ (p 2) * Real.cosh (p 1),
        deriv f₂ (p 2) * Real.cosh (p 0), deriv f₃ (p 2) * Real.sinh (p 1)] := by
  fin_cases a
  · simp [upsilon1AltFrame, coordPartial_upsilon1AltMap_zero, inv_mul_cancel_left₀ hf₃_ne]
  · simp [upsilon1AltFrame, coordPartial_upsilon1AltMap_one, inv_mul_cancel_left₀ hf₂_ne]
  · exact coordPartial_upsilon1AltMap_two hf₂ hf₃
  · rfl

/-- `upsilon1AltFrame f₂ f₃ p` is a pseudo-orthonormal frame in `(E_2^4, e24Sign)` with causal
signs `![-1, 1, -1, 1]`. -/
theorem isPseudoOrthonormalFrame_upsilon1AltFrame {f₂ f₃ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (p 2)) (hf₃ : DifferentiableAt ℝ f₃ (p 2))
    (hf₂_ne : f₂ (p 2) ≠ 0) (hf₃_ne : f₃ (p 2) ≠ 0)
    (hunit : deriv f₃ (p 2) ^ 2 - deriv f₂ (p 2) ^ 2 = -1) :
    PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign ![-1, 1, -1, 1]
      (upsilon1AltFrame f₂ f₃ p) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun a b ↦ ?_⟩
  change e24Inner (upsilon1AltFrame f₂ f₃ p a) (upsilon1AltFrame f₂ f₃ p b) = _
  rw [upsilon1AltFrame_match hf₂ hf₃ hf₂_ne hf₃_ne a,
    upsilon1AltFrame_match hf₂ hf₃ hf₂_ne hf₃_ne b]
  fin_cases a <;> fin_cases b <;> simp [e24Inner_apply] <;> ring_nf <;>
    (try rw [cosh_sq' (p 0)]) <;> (try rw [cosh_sq' (p 1)]) <;> linarith

/-- Smoothness of `upsilon1AltWeights f₂ f₃` on `U`. -/
theorem upsilon1AltWeights_contDiffOn (U : Opens (Fin 3 → ℝ)) (f₂ f₃ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ)))) :
    ∀ i : Fin 3, ContDiffOn ℝ ∞ (upsilon1AltWeights f₂ f₃ i) U := fun i ↦ by
  have hm : MapsTo (fun p : Fin 3 → ℝ ↦ p 2) U ((fun p : Fin 3 → ℝ ↦ p 2) '' U) :=
    Set.mapsTo_image _ _
  fin_cases i <;> [exact ((hf₃.comp proj2_contDiff.contDiffOn hm).pow 2).neg;
    exact (hf₂.comp proj2_contDiff.contDiffOn hm).pow 2; exact contDiffOn_const]

/-- Nonvanishing of `upsilon1AltWeights f₂ f₃` on `U`. -/
theorem upsilon1AltWeights_ne_zero (U : Opens (Fin 3 → ℝ)) (f₂ f₃ : ℝ → ℝ)
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0) :
    ∀ p ∈ (U : Set (Fin 3 → ℝ)), ∀ i : Fin 3, upsilon1AltWeights f₂ f₃ i p ≠ 0 := fun p hp i ↦ by
  fin_cases i <;> [exact neg_ne_zero.mpr (pow_ne_zero 2 (hf₃_ne p hp));
    exact pow_ne_zero 2 (hf₂_ne p hp); norm_num]

/-- Induced diagonal pseudo-Riemannian metric `-f₃(t)² dx² + f₂(t)² dα² - dt²` for Branch 2
of `Υ¹` on `U : Opens (Fin 3 → ℝ)`. -/
def upsilon1AltMetric (U : Opens (Fin 3 → ℝ)) (f₂ f₃ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 3 → ℝ)) (M := U) :=
  diagMetric U (upsilon1AltWeights f₂ f₃)
    (upsilon1AltWeights_contDiffOn U f₂ f₃ hf₂ hf₃)
    (upsilon1AltWeights_ne_zero U f₂ f₃ hf₂_ne hf₃_ne)

@[simp, grind =]
theorem upsilon1AltMetric_apply (U : Opens (Fin 3 → ℝ)) (f₂ f₃ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    (p : U) (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    upsilon1AltMetric U f₂ f₃ hf₂ hf₃ hf₂_ne hf₃_ne p u v =
      -(f₃ (p.1 2) ^ 2 * u 0 * v 0) + f₂ (p.1 2) ^ 2 * u 1 * v 1 - u 2 * v 2 := by
  change diagMetric U (upsilon1AltWeights f₂ f₃) _ _ p u v = _
  rw [diagMetric_apply, Fin.sum_univ_three]
  simp only [upsilon1AltWeights_zero, upsilon1AltWeights_one, upsilon1AltWeights_two]; ring

/-- Under unit-speed timelike profile `f₃'² - f₂'² = -1`, `upsilon1AltMetric` coincides with the
pullback of `e24Inner` along `fderiv ℝ (upsilon1AltMap f₂ f₃)`. -/
theorem upsilon1AltMetric_eq_pullback (U : Opens (Fin 3 → ℝ)) (f₂ f₃ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    (hunit : ∀ p ∈ (U : Set (Fin 3 → ℝ)), deriv f₃ (p 2) ^ 2 - deriv f₂ (p 2) ^ 2 = -1)
    (p : U) (u v : Fin 3 → ℝ) :
    upsilon1AltMetric U f₂ f₃ hf₂ hf₃ hf₂_ne hf₃_ne p u v =
      e24Inner (fderiv ℝ (upsilon1AltMap f₂ f₃) p.1 u) (fderiv ℝ (upsilon1AltMap f₂ f₃) p.1 v) :=
  diagMetric_eq_pullback U (upsilon1AltWeights f₂ f₃)
    (upsilon1AltWeights_contDiffOn U f₂ f₃ hf₂ hf₃)
    (upsilon1AltWeights_ne_zero U f₂ f₃ hf₂_ne hf₃_ne) (upsilon1AltMap f₂ f₃)
    (fun q hq ↦ rotSurf_differentiableAt
      ((hf₃.contDiffAt (image_proj2_mem_nhds hq)).differentiableAt (by simp))
      ((hf₂.contDiffAt (image_proj2_mem_nhds hq)).differentiableAt (by simp))
      Real.differentiable_sinh Real.differentiable_cosh
      Real.differentiable_cosh Real.differentiable_sinh)
    (fun q hq i j ↦ e24Inner_coordPartial_upsilon1AltMap_of_unitSpeed
      ((hf₂.contDiffAt (image_proj2_mem_nhds hq)).differentiableAt (by simp))
      ((hf₃.contDiffAt (image_proj2_mem_nhds hq)).differentiableAt (by simp))
      (hunit q hq) i j) p u v

end Branch2

/-! ### 3. Exact Euler--Lagrange Equations and Timelike Clairaut Angles -/

section EulerLagrangeAndAngles

private lemma upsilon1Weights_fderiv_sum {U : Opens (Fin 3 → ℝ)} {f₁ f₄ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (p : U) (v : Fin 3 → ℝ) (k : Fin 3) :
    (∑ i : Fin 3, fderiv ℝ (upsilon1Weights f₁ f₄ i) p.1 (Pi.single k 1) * v i ^ 2) =
      if k = 2 then
        2 * deriv f₁ (p.1 2) * f₁ (p.1 2) * v 0 ^ 2 -
          2 * deriv f₄ (p.1 2) * f₄ (p.1 2) * v 1 ^ 2
      else 0 := by
  have hsf₁ := (hf₁.contDiffAt (image_proj2_mem_nhds p.2)).differentiableAt (by simp)
  have hsf₄ := (hf₄.contDiffAt (image_proj2_mem_nhds p.2)).differentiableAt (by simp)
  have h2 : fderiv ℝ (upsilon1Weights f₁ f₄ 2) p.1 (Pi.single k 1) = 0 := by
    change fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (-1 : ℝ)) _ _ = 0; simp
  rw [Fin.sum_univ_three]
  change fderiv ℝ (fun q : Fin 3 → ℝ ↦ f₁ (q 2) ^ 2) p.1 (Pi.single k 1) * _ +
      fderiv ℝ (fun q : Fin 3 → ℝ ↦ -(f₄ (q 2) ^ 2)) p.1 (Pi.single k 1) * _ +
      fderiv ℝ (upsilon1Weights f₁ f₄ 2) p.1 (Pi.single k 1) * _ = _
  rw [fderiv_sq_proj2 hsf₁ k, fderiv_neg_sq_proj2 hsf₄ k, h2]; split_ifs <;> ring

private lemma upsilon1AltWeights_fderiv_sum {U : Opens (Fin 3 → ℝ)} {f₂ f₃ : ℝ → ℝ}
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (p : U) (v : Fin 3 → ℝ) (k : Fin 3) :
    (∑ i : Fin 3, fderiv ℝ (upsilon1AltWeights f₂ f₃ i) p.1 (Pi.single k 1) * v i ^ 2) =
      if k = 2 then
        -2 * deriv f₃ (p.1 2) * f₃ (p.1 2) * v 0 ^ 2 +
          2 * deriv f₂ (p.1 2) * f₂ (p.1 2) * v 1 ^ 2
      else 0 := by
  have hsf₂ := (hf₂.contDiffAt (image_proj2_mem_nhds p.2)).differentiableAt (by simp)
  have hsf₃ := (hf₃.contDiffAt (image_proj2_mem_nhds p.2)).differentiableAt (by simp)
  have h2 : fderiv ℝ (upsilon1AltWeights f₂ f₃ 2) p.1 (Pi.single k 1) = 0 := by
    change fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (-1 : ℝ)) _ _ = 0; simp
  rw [Fin.sum_univ_three]
  change fderiv ℝ (fun q : Fin 3 → ℝ ↦ -(f₃ (q 2) ^ 2)) p.1 (Pi.single k 1) * _ +
      fderiv ℝ (fun q : Fin 3 → ℝ ↦ f₂ (q 2) ^ 2) p.1 (Pi.single k 1) * _ +
      fderiv ℝ (upsilon1AltWeights f₂ f₃ 2) p.1 (Pi.single k 1) * _ = _
  rw [fderiv_neg_sq_proj2 hsf₃ k, fderiv_sq_proj2 hsf₂ k, h2]; split_ifs <;> ring

/-- Exact Euler--Lagrange characterization of geodesics for `upsilon1Metric` on `(a, b)`,
fixing the missing factor `2` and the sign in the `t` equation. -/
theorem upsilon1_isPseudoGeodesicCurveOn_iff_eulerLagrange (U : Opens (Fin 3 → ℝ))
    (f₁ f₄ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) {γ : ℝ → U} {a b : ℝ} :
    (upsilon1Metric U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b) ∧
        ∀ s ∈ Ioo a b,
          deriv (fun r ↦ 2 * f₁ ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 0) r) s = 0 ∧
          deriv (fun r ↦ -2 * f₄ ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 1) r) s = 0 ∧
          deriv (fun r ↦ -2 * deriv (fun q ↦ (γ q).1 2) r) s =
            2 * deriv f₁ ((γ s).1 2) * f₁ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 -
              2 * deriv f₄ ((γ s).1 2) * f₄ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2 := by
  change (diagMetric U (upsilon1Weights f₁ f₄) _ _).IsPseudoGeodesicCurveOn γ (Ioo a b) ↔ _
  rw [diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange]
  refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ ?_, fun h s hs k ↦ ?_⟩
  · have h0 := h s hs 0; have h1 := h s hs 1; have h2 := h s hs 2
    rw [upsilon1Weights_fderiv_sum hf₁ hf₄ (γ s) _ 0] at h0
    rw [upsilon1Weights_fderiv_sum hf₁ hf₄ (γ s) _ 1] at h1
    rw [upsilon1Weights_fderiv_sum hf₁ hf₄ (γ s) _ 2] at h2
    exact ⟨by simpa [upsilon1Weights_zero] using h0,
      by simpa [upsilon1Weights_one, mul_neg, neg_mul] using h1,
      by simpa [upsilon1Weights_two, mul_neg, neg_mul] using h2⟩
  · obtain ⟨h0, h1, h2⟩ := h s hs; rw [upsilon1Weights_fderiv_sum hf₁ hf₄ (γ s) _ k]
    fin_cases k <;> [simpa [upsilon1Weights_zero] using h0;
      simpa [upsilon1Weights_one, mul_neg, neg_mul] using h1;
      simpa [upsilon1Weights_two, mul_neg, neg_mul] using h2]

/-- Exact Euler--Lagrange characterization of geodesics for `upsilon1AltMetric` on `(a, b)`. -/
theorem upsilon1Alt_isPseudoGeodesicCurveOn_iff_eulerLagrange (U : Opens (Fin 3 → ℝ))
    (f₂ f₃ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0) {γ : ℝ → U} {a b : ℝ} :
    (upsilon1AltMetric U f₂ f₃ hf₂ hf₃ hf₂_ne hf₃_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b) ∧
        ∀ s ∈ Ioo a b,
          deriv (fun r ↦ -2 * f₃ ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 0) r) s = 0 ∧
          deriv (fun r ↦ 2 * f₂ ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 1) r) s = 0 ∧
          deriv (fun r ↦ -2 * deriv (fun q ↦ (γ q).1 2) r) s =
            -2 * deriv f₃ ((γ s).1 2) * f₃ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 +
              2 * deriv f₂ ((γ s).1 2) * f₂ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2 := by
  change (diagMetric U (upsilon1AltWeights f₂ f₃) _ _).IsPseudoGeodesicCurveOn γ (Ioo a b) ↔ _
  rw [diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange]
  refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ ?_, fun h s hs k ↦ ?_⟩
  · have h0 := h s hs 0; have h1 := h s hs 1; have h2 := h s hs 2
    rw [upsilon1AltWeights_fderiv_sum hf₂ hf₃ (γ s) _ 0] at h0
    rw [upsilon1AltWeights_fderiv_sum hf₂ hf₃ (γ s) _ 1] at h1
    rw [upsilon1AltWeights_fderiv_sum hf₂ hf₃ (γ s) _ 2] at h2
    exact ⟨by simpa [upsilon1AltWeights_zero, mul_neg, neg_mul] using h0,
      by simpa [upsilon1AltWeights_one] using h1,
      by simpa [upsilon1AltWeights_two, mul_neg, neg_mul] using h2⟩
  · obtain ⟨h0, h1, h2⟩ := h s hs; rw [upsilon1AltWeights_fderiv_sum hf₂ hf₃ (γ s) _ k]
    fin_cases k <;> [simpa [upsilon1AltWeights_zero, mul_neg, neg_mul] using h0;
      simpa [upsilon1AltWeights_one] using h1;
      simpa [upsilon1AltWeights_two, mul_neg, neg_mul] using h2]

/-- Universal `(+, -, -)` timelike Clairaut angle relation along a curve `γ` on `I`:
`f₁(t s) * ẋ s = c * sinh (φ₁ s)`, `f₄(t s) * α̇ s = c * cosh (φ₁ s) * cos (θ₁ s)`, and
`ṫ s = c * cosh (φ₁ s) * sin (θ₁ s)`. -/
def IsUpsilon1TimelikeAngles (f₁ f₄ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (c : ℝ)
    (φ₁ θ₁ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.sinh (φ₁ s) ∧
    f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.cosh (φ₁ s) * Real.cos (θ₁ s) ∧
    deriv (fun r ↦ γ r 2) s = c * Real.cosh (φ₁ s) * Real.sin (θ₁ s)

theorem isUpsilon1TimelikeAngles_def (f₁ f₄ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (c : ℝ)
    (φ₁ θ₁ : ℝ → ℝ) (I : Set ℝ) :
    IsUpsilon1TimelikeAngles f₁ f₄ γ c φ₁ θ₁ I =
      (∀ s ∈ I, f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.sinh (φ₁ s) ∧
        f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.cosh (φ₁ s) * Real.cos (θ₁ s) ∧
        deriv (fun r ↦ γ r 2) s = c * Real.cosh (φ₁ s) * Real.sin (θ₁ s)) := rfl

@[simp, grind =]
theorem isUpsilon1TimelikeAngles_iff {f₁ f₄ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c : ℝ}
    {φ₁ θ₁ : ℝ → ℝ} {I : Set ℝ} :
    IsUpsilon1TimelikeAngles f₁ f₄ γ c φ₁ θ₁ I ↔
      ∀ s ∈ I, f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.sinh (φ₁ s) ∧
        f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.cosh (φ₁ s) * Real.cos (θ₁ s) ∧
        deriv (fun r ↦ γ r 2) s = c * Real.cosh (φ₁ s) * Real.sin (θ₁ s) := Iff.rfl

/-- Any curve satisfying `IsUpsilon1TimelikeAngles` with speed `c` automatically has constant
timelike Lagrangian `f₁² ẋ² - f₄² α̇² - ṫ² = -(c ^ 2)` on `I`. -/
theorem IsUpsilon1TimelikeAngles.lagrangian_eq {f₁ f₄ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c : ℝ}
    {φ₁ θ₁ : ℝ → ℝ} {I : Set ℝ} (hang : IsUpsilon1TimelikeAngles f₁ f₄ γ c φ₁ θ₁ I)
    {s : ℝ} (hs : s ∈ I) :
    f₁ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2 -
        f₄ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 -
        deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2) := by
  obtain ⟨hx, hα, ht⟩ := hang s hs
  rw [show f₁ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2 =
      (f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s) ^ 2 by ring,
    show f₄ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 =
      (f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s) ^ 2 by ring, hx, hα, ht]
  exact signed_hyperbolic_circ_norm c (φ₁ s) (θ₁ s)

/-- Every timelike vector `(v₀, v₁, v₂)` with `v₀² - v₁² - v₂² = -(c²)` and `0 < c` admits
hyperbolic-circular Clairaut angles `(φ₁, θ₁)`. -/
theorem exists_upsilon1TimelikeAngles {c v₀ v₁ v₂ : ℝ} (hc : 0 < c)
    (hnorm : v₀ ^ 2 - v₁ ^ 2 - v₂ ^ 2 = -(c ^ 2)) :
    ∃ φ₁ θ₁ : ℝ, v₀ = c * Real.sinh φ₁ ∧
      v₁ = c * Real.cosh φ₁ * Real.cos θ₁ ∧ v₂ = c * Real.cosh φ₁ * Real.sin θ₁ := by
  set φ₁ : ℝ := Real.arsinh (v₀ / c)
  have hsinh : v₀ = c * Real.sinh φ₁ := by simp only [φ₁, Real.sinh_arsinh]; field_simp [hc.ne']
  have hcosh_pos : 0 < c * Real.cosh φ₁ := mul_pos hc (Real.cosh_pos φ₁)
  have hcosh_sq : (c * Real.cosh φ₁) ^ 2 = v₁ ^ 2 + v₂ ^ 2 := by
    calc (c * Real.cosh φ₁) ^ 2 = c ^ 2 * (Real.sinh φ₁ ^ 2 + 1) := by rw [mul_pow, cosh_sq']
      _ = (c * Real.sinh φ₁) ^ 2 + c ^ 2 := by ring
      _ = v₁ ^ 2 + v₂ ^ 2 := by rw [← hsinh]; linarith
  have hunit : (v₁ / (c * Real.cosh φ₁)) ^ 2 + (v₂ / (c * Real.cosh φ₁)) ^ 2 = 1 := by
    field_simp [hcosh_pos.ne']; linear_combination -hcosh_sq
  obtain ⟨θ₁, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one hunit
  exact ⟨φ₁, θ₁, hsinh, by rw [hcos]; field_simp [hcosh_pos.ne'],
    by rw [hsin]; field_simp [hcosh_pos.ne']⟩

/-- Curve-level existence of `(+, -, -)` timelike Clairaut angles along any curve with constant
timelike Lagrangian `-(c ^ 2)` (`0 < c`) on `I`. -/
theorem exists_upsilon1TimelikeAngles_on {f₁ f₄ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c : ℝ}
    {I : Set ℝ} (hc : 0 < c)
    (hL : ∀ s ∈ I, f₁ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2 -
        f₄ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 - deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2)) :
    ∃ φ₁ θ₁ : ℝ → ℝ, IsUpsilon1TimelikeAngles f₁ f₄ γ c φ₁ θ₁ I := by
  classical
  have hpt : ∀ s : ℝ, ∃ p : ℝ × ℝ, s ∈ I →
      f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.sinh p.1 ∧
      f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.cosh p.1 * Real.cos p.2 ∧
      deriv (fun r ↦ γ r 2) s = c * Real.cosh p.1 * Real.sin p.2 := fun s ↦ by
    by_cases hs : s ∈ I
    · have hsq : (f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s) ^ 2 -
          (f₄ (γ s 2) * deriv (fun r ↦ γ r 1) s) ^ 2 -
          deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2) := by linear_combination hL s hs
      obtain ⟨φ, θ, h1, h2, h3⟩ := exists_upsilon1TimelikeAngles hc hsq
      exact ⟨(φ, θ), fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hs⟩
  choose p hp using hpt
  exact ⟨fun s ↦ (p s).1, fun s ↦ (p s).2, fun s hs ↦ hp s hs⟩

/-- Universal `(-, +, -)` timelike Clairaut angle relation along a curve `γ` on `I` for Branch 2
of `Υ¹`: `f₂(t s) * α̇ s = c * sinh (φ₁ s)`, `f₃(t s) * ẋ s = c * cosh (φ₁ s) * cos (θ₁ s)`,
and `ṫ s = c * cosh (φ₁ s) * sin (θ₁ s)`. -/
def IsUpsilon1AltTimelikeAngles (f₂ f₃ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (c : ℝ)
    (φ₁ θ₁ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, f₂ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sinh (φ₁ s) ∧
    f₃ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cosh (φ₁ s) * Real.cos (θ₁ s) ∧
    deriv (fun r ↦ γ r 2) s = c * Real.cosh (φ₁ s) * Real.sin (θ₁ s)

theorem isUpsilon1AltTimelikeAngles_def (f₂ f₃ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (c : ℝ)
    (φ₁ θ₁ : ℝ → ℝ) (I : Set ℝ) :
    IsUpsilon1AltTimelikeAngles f₂ f₃ γ c φ₁ θ₁ I =
      (∀ s ∈ I, f₂ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sinh (φ₁ s) ∧
        f₃ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cosh (φ₁ s) * Real.cos (θ₁ s) ∧
        deriv (fun r ↦ γ r 2) s = c * Real.cosh (φ₁ s) * Real.sin (θ₁ s)) := rfl

@[simp, grind =]
theorem isUpsilon1AltTimelikeAngles_iff {f₂ f₃ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c : ℝ}
    {φ₁ θ₁ : ℝ → ℝ} {I : Set ℝ} :
    IsUpsilon1AltTimelikeAngles f₂ f₃ γ c φ₁ θ₁ I ↔
      ∀ s ∈ I, f₂ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sinh (φ₁ s) ∧
        f₃ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cosh (φ₁ s) * Real.cos (θ₁ s) ∧
        deriv (fun r ↦ γ r 2) s = c * Real.cosh (φ₁ s) * Real.sin (θ₁ s) := Iff.rfl

/-- Any curve satisfying `IsUpsilon1AltTimelikeAngles` with speed `c` automatically has constant
timelike Lagrangian `-f₃² ẋ² + f₂² α̇² - ṫ² = -(c ^ 2)` on `I`. -/
theorem IsUpsilon1AltTimelikeAngles.lagrangian_eq {f₂ f₃ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c : ℝ}
    {φ₁ θ₁ : ℝ → ℝ} {I : Set ℝ} (hang : IsUpsilon1AltTimelikeAngles f₂ f₃ γ c φ₁ θ₁ I)
    {s : ℝ} (hs : s ∈ I) :
    -(f₃ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2) +
        f₂ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 -
        deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2) := by
  obtain ⟨hα, hx, ht⟩ := hang s hs
  rw [show -(f₃ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2) +
      f₂ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 - deriv (fun r ↦ γ r 2) s ^ 2 =
      (f₂ (γ s 2) * deriv (fun r ↦ γ r 1) s) ^ 2 -
        (f₃ (γ s 2) * deriv (fun r ↦ γ r 0) s) ^ 2 - deriv (fun r ↦ γ r 2) s ^ 2 by ring,
    hα, hx, ht]
  exact signed_hyperbolic_circ_norm c (φ₁ s) (θ₁ s)

/-- Angle existence for Branch 2: any timelike vector `(v₀, v₁, v₂)` with
`-v₀² + v₁² - v₂² = -(c²)` (`0 < c`) admits `(-, +, -)` Clairaut angles `(φ₁, θ₁)`. -/
theorem exists_upsilon1AltTimelikeAngles {c v₀ v₁ v₂ : ℝ} (hc : 0 < c)
    (hnorm : -(v₀ ^ 2) + v₁ ^ 2 - v₂ ^ 2 = -(c ^ 2)) :
    ∃ φ₁ θ₁ : ℝ, v₁ = c * Real.sinh φ₁ ∧
      v₀ = c * Real.cosh φ₁ * Real.cos θ₁ ∧ v₂ = c * Real.cosh φ₁ * Real.sin θ₁ :=
  exists_upsilon1TimelikeAngles hc (by linarith)

end EulerLagrangeAndAngles

/-! ### 4. Clairaut's Theorem on Both Branches of `Υ¹` (Theorem 4) -/

section ClairautTheorems

/-- **Forward Clairaut theorem on Branch 1 of `Υ¹`**: along any geodesic `γ` of `upsilon1Metric`
on `(a, b)`, both Clairaut invariants `2 f₁(t)² ẋ` and `-2 f₄(t)² α̇` and the Lagrangian speed
`f₁(t)² ẋ² - f₄(t)² α̇² - ṫ²` are constant on `(a, b)`. -/
theorem upsilon1_clairaut_forward (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) {γ : ℝ → U} {a b : ℝ}
    (hgeo : (upsilon1Metric U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b)) :
    (∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      2 * f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = C₁ ∧
      -2 * f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = C₂) ∧
    (∃ c₀ : ℝ, ∀ s ∈ Ioo a b,
      f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2 -
        f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = c₀) := by
  obtain ⟨hu2, hel⟩ :=
    (upsilon1_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne).mp hgeo
  obtain ⟨C₁, hC₁⟩ := diagMetric_clairaut_const hf₁ hu2 2 0 fun s hs ↦ (hel s hs).1
  obtain ⟨C₂, hC₂⟩ := diagMetric_clairaut_const hf₄ hu2 (-2) 1 fun s hs ↦ (hel s hs).2.1
  obtain ⟨c₀, hc₀⟩ := diagMetric_constant_lagrangian_of_geodesic U (upsilon1Weights f₁ f₄)
    (upsilon1Weights_contDiffOn U f₁ f₄ hf₁ hf₄) (upsilon1Weights_ne_zero U f₁ f₄ hf₁_ne hf₄_ne)
    hu2 hgeo
  refine ⟨⟨C₁, C₂, fun s hs ↦ ⟨hC₁ s hs, hC₂ s hs⟩⟩, c₀, fun s hs ↦ ?_⟩
  have hsum := hc₀ s hs; rw [Fin.sum_univ_three] at hsum
  simp only [upsilon1Weights_zero, upsilon1Weights_one, upsilon1Weights_two] at hsum; linarith

/-- **Angle form of forward Clairaut on Branch 1**: along any timelike geodesic of
`upsilon1Metric` parametrized by `IsUpsilon1TimelikeAngles`, `2 f₁(t) c sinh φ₁` and
`-2 f₄(t) c cosh φ₁ cos θ₁` are constant on `(a, b)`. -/
theorem upsilon1_clairaut_forward_angles (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    {γ : ℝ → U} {a b c : ℝ} {φ₁ θ₁ : ℝ → ℝ}
    (hgeo : (upsilon1Metric U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hang : IsUpsilon1TimelikeAngles f₁ f₄ (fun r ↦ (γ r).1) c φ₁ θ₁ (Ioo a b)) :
    ∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      2 * f₁ ((γ s).1 2) * c * Real.sinh (φ₁ s) = C₁ ∧
      -2 * f₄ ((γ s).1 2) * c * Real.cosh (φ₁ s) * Real.cos (θ₁ s) = C₂ := by
  obtain ⟨⟨C₁, C₂, hC⟩, _⟩ := upsilon1_clairaut_forward U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne hgeo
  refine ⟨C₁, C₂, fun s hs ↦ ?_⟩
  obtain ⟨hx, hα, _⟩ := hang s hs; obtain ⟨hC₁, hC₂⟩ := hC s hs
  exact ⟨by linear_combination hC₁ - (2 * f₁ ((γ s).1 2)) * hx,
    by linear_combination hC₂ - (-2 * f₄ ((γ s).1 2)) * hα⟩

/-- **Converse Clairaut theorem on Branch 1 of `Υ¹`**: a `C²` curve on `(a, b)` with constant
Lagrangian speed `c₀`, constant Clairaut invariants `2 f₁(t)² ẋ = C₁` and `-2 f₄(t)² α̇ = C₂`,
and no nondegenerate open subinterval on which `t` is constant is a geodesic of `upsilon1Metric`. -/
theorem upsilon1_clairaut_converse (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) {γ : ℝ → U} {a b c₀ C₁ C₂ : ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hspeed : ∀ s ∈ Ioo a b, f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2 -
        f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = c₀)
    (hC₁ : ∀ s ∈ Ioo a b, 2 * f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, -2 * f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = C₂)
    (hno_const : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c d, (γ s).1 2 = t₀) :
    (upsilon1Metric U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) := by
  refine diagMetric_isPseudoGeodesicCurveOn_of_constantSpeed_eulerLagrange U (upsilon1Weights f₁ f₄)
    (upsilon1Weights_contDiffOn U f₁ f₄ hf₁ hf₄) (upsilon1Weights_ne_zero U f₁ f₄ hf₁_ne hf₄_ne)
    hu2 c₀ ?_ 2 ?_ ?_
  · intro s hs; rw [Fin.sum_univ_three]
    simp only [upsilon1Weights_zero, upsilon1Weights_one, upsilon1Weights_two]
    linarith [hspeed s hs]
  · intro s hs k' hk'
    rw [upsilon1Weights_fderiv_sum hf₁ hf₄ (γ s) _ k']; simp only [hk', ↓reduceIte]
    fin_cases k'
    · exact deriv_eq_zero_of_eq_const_on_Ioo hs fun r hr ↦ by
        simpa [upsilon1Weights_zero] using hC₁ r hr
    · exact deriv_eq_zero_of_eq_const_on_Ioo hs fun r hr ↦ by
        simpa [upsilon1Weights_one, mul_neg, neg_mul] using hC₂ r hr
    · exact absurd rfl hk'
  · exact (dense_deriv_ne_zero_iff_no_const_subinterval
      ((proj2_contDiff.of_le (by norm_num)).comp_contDiffOn
        (hu2.of_le (by norm_num)))).mpr hno_const

/-- **Angle form of converse Clairaut on Branch 1**: a `C²` curve on `(a, b)` admitting
`IsUpsilon1TimelikeAngles` with constant timelike speed parameter `c`, constant Clairaut angle
expressions `2 f₁(t) c sinh φ₁ = C₁` and `-2 f₄(t) c cosh φ₁ cos θ₁ = C₂`, and no open
subinterval on which `t` is constant is a geodesic of `upsilon1Metric`. -/
theorem upsilon1_clairaut_converse_angles (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    {γ : ℝ → U} {a b c C₁ C₂ : ℝ} {φ₁ θ₁ : ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hang : IsUpsilon1TimelikeAngles f₁ f₄ (fun r ↦ (γ r).1) c φ₁ θ₁ (Ioo a b))
    (hC₁ : ∀ s ∈ Ioo a b, 2 * f₁ ((γ s).1 2) * c * Real.sinh (φ₁ s) = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, -2 * f₄ ((γ s).1 2) * c * Real.cosh (φ₁ s) * Real.cos (θ₁ s) = C₂)
    (hno_const : ∀ c' d' : ℝ, a ≤ c' → c' < d' → d' ≤ b →
      ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c' d', (γ s).1 2 = t₀) :
    (upsilon1Metric U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) := by
  refine upsilon1_clairaut_converse U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne hu2 (c₀ := -(c ^ 2))
    (C₁ := C₁) (C₂ := C₂) (fun s hs ↦ hang.lagrangian_eq hs) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    hno_const
  · obtain ⟨hx, _, _⟩ := hang s hs; linear_combination hC₁ s hs + (2 * f₁ ((γ s).1 2)) * hx
  · obtain ⟨_, hα, _⟩ := hang s hs; linear_combination hC₂ s hs + (-2 * f₄ ((γ s).1 2)) * hα

/-- **Forward Clairaut theorem on Branch 2 of `Υ¹`**: along any geodesic `γ` of
`upsilon1AltMetric` on `(a, b)`, `-2 f₃(t)² ẋ`, `2 f₂(t)² α̇`, and the Lagrangian speed
`-f₃(t)² ẋ² + f₂(t)² α̇² - ṫ²` are constant on `(a, b)`. -/
theorem upsilon1Alt_clairaut_forward (U : Opens (Fin 3 → ℝ)) (f₂ f₃ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0) {γ : ℝ → U} {a b : ℝ}
    (hgeo : (upsilon1AltMetric U f₂ f₃ hf₂ hf₃ hf₂_ne hf₃_ne).IsPseudoGeodesicCurveOn γ (Ioo a b)) :
    (∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      -2 * f₃ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = C₁ ∧
      2 * f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = C₂) ∧
    (∃ c₀ : ℝ, ∀ s ∈ Ioo a b,
      -(f₃ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2) +
        f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = c₀) := by
  obtain ⟨hu2, hel⟩ :=
    (upsilon1Alt_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₂ f₃ hf₂ hf₃ hf₂_ne hf₃_ne).mp hgeo
  obtain ⟨C₁, hC₁⟩ := diagMetric_clairaut_const hf₃ hu2 (-2) 0 fun s hs ↦ (hel s hs).1
  obtain ⟨C₂, hC₂⟩ := diagMetric_clairaut_const hf₂ hu2 2 1 fun s hs ↦ (hel s hs).2.1
  obtain ⟨c₀, hc₀⟩ := diagMetric_constant_lagrangian_of_geodesic U (upsilon1AltWeights f₂ f₃)
    (upsilon1AltWeights_contDiffOn U f₂ f₃ hf₂ hf₃)
    (upsilon1AltWeights_ne_zero U f₂ f₃ hf₂_ne hf₃_ne) hu2 hgeo
  refine ⟨⟨C₁, C₂, fun s hs ↦ ⟨hC₁ s hs, hC₂ s hs⟩⟩, c₀, fun s hs ↦ ?_⟩
  have hsum := hc₀ s hs; rw [Fin.sum_univ_three] at hsum
  simp only [upsilon1AltWeights_zero, upsilon1AltWeights_one, upsilon1AltWeights_two] at hsum
  linarith

/-- **Angle form of forward Clairaut on Branch 2**: along any timelike geodesic of
`upsilon1AltMetric` parametrized by `IsUpsilon1AltTimelikeAngles`, `-2 f₃(t) c cosh φ₁ cos θ₁`
and `2 f₂(t) c sinh φ₁` are constant on `(a, b)`. -/
theorem upsilon1Alt_clairaut_forward_angles (U : Opens (Fin 3 → ℝ)) (f₂ f₃ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    {γ : ℝ → U} {a b c : ℝ} {φ₁ θ₁ : ℝ → ℝ}
    (hgeo : (upsilon1AltMetric U f₂ f₃ hf₂ hf₃ hf₂_ne hf₃_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hang : IsUpsilon1AltTimelikeAngles f₂ f₃ (fun r ↦ (γ r).1) c φ₁ θ₁ (Ioo a b)) :
    ∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      -2 * f₃ ((γ s).1 2) * c * Real.cosh (φ₁ s) * Real.cos (θ₁ s) = C₁ ∧
      2 * f₂ ((γ s).1 2) * c * Real.sinh (φ₁ s) = C₂ := by
  obtain ⟨⟨C₁, C₂, hC⟩, _⟩ := upsilon1Alt_clairaut_forward U f₂ f₃ hf₂ hf₃ hf₂_ne hf₃_ne hgeo
  refine ⟨C₁, C₂, fun s hs ↦ ?_⟩
  obtain ⟨hα, hx, _⟩ := hang s hs; obtain ⟨hC₁, hC₂⟩ := hC s hs
  exact ⟨by linear_combination hC₁ - (-2 * f₃ ((γ s).1 2)) * hx,
    by linear_combination hC₂ - (2 * f₂ ((γ s).1 2)) * hα⟩

/-- **Converse Clairaut theorem on Branch 2 of `Υ¹`**: a `C²` curve on `(a, b)` with constant
Lagrangian speed `c₀`, constant Clairaut invariants `-2 f₃(t)² ẋ = C₁` and `2 f₂(t)² α̇ = C₂`,
and no nondegenerate open subinterval on which `t` is constant is a geodesic of
`upsilon1AltMetric`. -/
theorem upsilon1Alt_clairaut_converse (U : Opens (Fin 3 → ℝ)) (f₂ f₃ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0) {γ : ℝ → U} {a b c₀ C₁ C₂ : ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hspeed : ∀ s ∈ Ioo a b, -(f₃ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2) +
        f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = c₀)
    (hC₁ : ∀ s ∈ Ioo a b, -2 * f₃ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, 2 * f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = C₂)
    (hno_const : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c d, (γ s).1 2 = t₀) :
    (upsilon1AltMetric U f₂ f₃ hf₂ hf₃ hf₂_ne hf₃_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) := by
  refine diagMetric_isPseudoGeodesicCurveOn_of_constantSpeed_eulerLagrange U
    (upsilon1AltWeights f₂ f₃) (upsilon1AltWeights_contDiffOn U f₂ f₃ hf₂ hf₃)
    (upsilon1AltWeights_ne_zero U f₂ f₃ hf₂_ne hf₃_ne) hu2 c₀ ?_ 2 ?_ ?_
  · intro s hs; rw [Fin.sum_univ_three]
    simp only [upsilon1AltWeights_zero, upsilon1AltWeights_one, upsilon1AltWeights_two]
    linarith [hspeed s hs]
  · intro s hs k' hk'
    rw [upsilon1AltWeights_fderiv_sum hf₂ hf₃ (γ s) _ k']; simp only [hk', ↓reduceIte]
    fin_cases k'
    · exact deriv_eq_zero_of_eq_const_on_Ioo hs fun r hr ↦ by
        simpa [upsilon1AltWeights_zero, mul_neg, neg_mul] using hC₁ r hr
    · exact deriv_eq_zero_of_eq_const_on_Ioo hs fun r hr ↦ by
        simpa [upsilon1AltWeights_one] using hC₂ r hr
    · exact absurd rfl hk'
  · exact (dense_deriv_ne_zero_iff_no_const_subinterval
      ((proj2_contDiff.of_le (by norm_num)).comp_contDiffOn
        (hu2.of_le (by norm_num)))).mpr hno_const

/-- **Angle form of converse Clairaut on Branch 2**: a `C²` curve on `(a, b)` admitting
`IsUpsilon1AltTimelikeAngles` with constant speed parameter `c`, constant Clairaut angle invariants
`-2 f₃(t) c cosh φ₁ cos θ₁ = C₁` and `2 f₂(t) c sinh φ₁ = C₂`, and no open subinterval on
which `t` is constant is a geodesic of `upsilon1AltMetric`. -/
theorem upsilon1Alt_clairaut_converse_angles (U : Opens (Fin 3 → ℝ)) (f₂ f₃ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    {γ : ℝ → U} {a b c C₁ C₂ : ℝ} {φ₁ θ₁ : ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hang : IsUpsilon1AltTimelikeAngles f₂ f₃ (fun r ↦ (γ r).1) c φ₁ θ₁ (Ioo a b))
    (hC₁ : ∀ s ∈ Ioo a b, -2 * f₃ ((γ s).1 2) * c * Real.cosh (φ₁ s) * Real.cos (θ₁ s) = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, 2 * f₂ ((γ s).1 2) * c * Real.sinh (φ₁ s) = C₂)
    (hno_const : ∀ c' d' : ℝ, a ≤ c' → c' < d' → d' ≤ b →
      ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c' d', (γ s).1 2 = t₀) :
    (upsilon1AltMetric U f₂ f₃ hf₂ hf₃ hf₂_ne hf₃_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) := by
  refine upsilon1Alt_clairaut_converse U f₂ f₃ hf₂ hf₃ hf₂_ne hf₃_ne hu2 (c₀ := -(c ^ 2))
    (C₁ := C₁) (C₂ := C₂) (fun s hs ↦ hang.lagrangian_eq hs) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    hno_const
  · obtain ⟨_, hx, _⟩ := hang s hs
    linear_combination hC₁ s hs + (-2 * f₃ ((γ s).1 2)) * hx
  · obtain ⟨hα, _, _⟩ := hang s hs
    linear_combination hC₂ s hs + (2 * f₂ ((γ s).1 2)) * hα

end ClairautTheorems

/-! ### 5. Angle-Ansatz Erratum Counterexample -/

section AngleErratum

/-- Counterexample showing that the paper's printed angle ansatz
`(cos φ₁, cosh θ₁ sin φ₁, sinh θ₁ sin φ₁)` fails the `-1` timelike unit-speed norm. -/
theorem paper_eq_3_4_not_unit_timelike :
    let φ₁ : ℝ := Real.pi / 2
    let θ₁ : ℝ := 1
    Real.cos φ₁ ^ 2 - (Real.cosh θ₁ * Real.sin φ₁) ^ 2 - (Real.sinh θ₁ * Real.sin φ₁) ^ 2 < -1 := by
  dsimp only; rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  nlinarith [Real.cosh_sq_sub_sinh_sq 1, sq_pos_of_pos hsinh]

end AngleErratum

/-! ### 6. Non-Vacuity Witness on `Υ¹` (`f₁ = sinh`, `f₄ = cosh`) -/

section Witness

private def witnessU : Opens (Fin 3 → ℝ) :=
  ⟨{p : Fin 3 → ℝ | 0 < p 2}, isOpen_lt continuous_const (continuous_apply 2)⟩

private def witnessCurve (s : ℝ) : witnessU :=
  ⟨![0, s - (1 / 2) * Real.log (1 + Real.exp (2 * s)), Real.arsinh (Real.exp s)],
    Real.arsinh_pos_iff.mpr (Real.exp_pos s)⟩

private lemma witness_exp_sq (s : ℝ) : Real.exp s ^ 2 = Real.exp (2 * s) := by
  rw [← Real.exp_nat_mul]; simp

private lemma witness_derivs (s : ℝ) :
    deriv (fun r ↦ (witnessCurve r).1 0) s = 0 ∧
    deriv (fun r ↦ (witnessCurve r).1 1) s = 1 / (1 + Real.exp (2 * s)) ∧
    deriv (fun r ↦ (witnessCurve r).1 2) s = Real.exp s / Real.sqrt (1 + Real.exp (2 * s)) := by
  have hx : deriv (fun r ↦ (witnessCurve r).1 0) s = 0 := by
    change deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0; exact deriv_const s 0
  have hα : deriv (fun r ↦ (witnessCurve r).1 1) s = 1 / (1 + Real.exp (2 * s)) := by
    have hexp2 : HasDerivAt (fun r ↦ 1 + Real.exp (2 * r)) (2 * Real.exp (2 * s)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
        simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
      simpa [mul_comm] using ((Real.hasDerivAt_exp (2 * s)).comp s h1).const_add 1
    have hderiv := ((hasDerivAt_id' s).sub ((hexp2.log (by positivity)).const_mul (1 / 2))).deriv
    change deriv (fun r ↦ (witnessCurve r).1 1) s = _ at hderiv
    rw [hderiv]; have hpos : 1 + Real.exp (2 * s) ≠ 0 := by positivity
    field_simp [hpos]; ring
  have ht : deriv (fun r ↦ (witnessCurve r).1 2) s =
      Real.exp s / Real.sqrt (1 + Real.exp (2 * s)) := by
    have hderiv := ((Real.hasDerivAt_arsinh (Real.exp s)).comp s (Real.hasDerivAt_exp s)).deriv
    change deriv (fun r ↦ (witnessCurve r).1 2) s = _ at hderiv
    rw [hderiv, witness_exp_sq, inv_mul_eq_div]
  exact ⟨hx, hα, ht⟩

private lemma witness_cosh_t (s : ℝ) :
    Real.cosh ((witnessCurve s).1 2) = Real.sqrt (1 + Real.exp (2 * s)) := by
  change Real.cosh (Real.arsinh (Real.exp s)) = _; rw [Real.cosh_arsinh, witness_exp_sq]

private lemma witness_cos_θ (s : ℝ) :
    Real.cos (Real.arcsin (Real.exp s / Real.sqrt (1 + Real.exp (2 * s)))) =
      1 / Real.sqrt (1 + Real.exp (2 * s)) := by
  have hpos_den : 0 < 1 + Real.exp (2 * s) := by positivity
  have hsub : 1 - (Real.exp s / Real.sqrt (1 + Real.exp (2 * s))) ^ 2 =
      1 / (1 + Real.exp (2 * s)) := by
    rw [div_pow, Real.sq_sqrt hpos_den.le, witness_exp_sq]; field_simp [hpos_den.ne']; ring
  rw [Real.cos_arcsin, hsub, Real.sqrt_div (by norm_num), Real.sqrt_one]

private lemma witness_angles :
    IsUpsilon1TimelikeAngles Real.sinh Real.cosh (fun s ↦ (witnessCurve s).1) 1
      (fun _ ↦ 0) (fun s ↦ Real.arcsin (Real.exp s / Real.sqrt (1 + Real.exp (2 * s))))
      (Ioo 0 1) := fun s _ ↦ by
  obtain ⟨hx, hα, ht⟩ := witness_derivs s
  have hpos_den : 0 < 1 + Real.exp (2 * s) := by positivity
  have hpos_sqrt : 0 < Real.sqrt (1 + Real.exp (2 * s)) := Real.sqrt_pos.mpr hpos_den
  have hratio_le : Real.exp s / Real.sqrt (1 + Real.exp (2 * s)) ≤ 1 :=
    (div_le_one hpos_sqrt).mpr (Real.le_sqrt_of_sq_le (by linarith [witness_exp_sq s]))
  have hratio_ge : -1 ≤ Real.exp s / Real.sqrt (1 + Real.exp (2 * s)) :=
    le_trans (by norm_num) (div_nonneg (Real.exp_pos s).le hpos_sqrt.le)
  refine ⟨by rw [hx, mul_zero]; simp, ?_, by rw [ht, Real.sin_arcsin hratio_ge hratio_le]; simp⟩
  rw [hα, witness_cosh_t, witness_cos_θ]; simp only [Real.cosh_zero, mul_one, one_mul]
  calc Real.sqrt (1 + Real.exp (2 * s)) * (1 / (1 + Real.exp (2 * s)))
    _ = Real.sqrt (1 + Real.exp (2 * s)) / (Real.sqrt (1 + Real.exp (2 * s))) ^ 2 := by
        rw [Real.sq_sqrt hpos_den.le, mul_one_div]
    _ = 1 / Real.sqrt (1 + Real.exp (2 * s)) := by field_simp [hpos_sqrt.ne']

/-- **Non-vacuity witness for the hyperbolic rotational hypersurface `Υ¹`**: on `U = {p | 0 < p 2}`
with profile `f₁ = sinh, f₄ = cosh`, `upsilon1Metric` equals the pullback of `e24Inner` along
`fderiv ℝ (upsilon1Map sinh cosh)`, `upsilon1Frame` is pseudo-orthonormal with signs
`![1, -1, -1, 1]`, and `witnessCurve` is a unit-speed timelike geodesic on `(0, 1)` admitting
`IsUpsilon1TimelikeAngles` (`c = 1`) with nonzero Clairaut constant `C₂ = -2`. -/
theorem exists_upsilon1_timelike_geodesic_witness :
    ∃ (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
      (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
      (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) (γ : ℝ → U) (φ₁ θ₁ : ℝ → ℝ),
      (∀ p ∈ (U : Set (Fin 3 → ℝ)), deriv f₄ (p 2) ^ 2 - deriv f₁ (p 2) ^ 2 = -1) ∧
      (∀ (p : U) (u v : Fin 3 → ℝ), upsilon1Metric U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne p u v =
          e24Inner (fderiv ℝ (upsilon1Map f₁ f₄) p.1 u) (fderiv ℝ (upsilon1Map f₁ f₄) p.1 v)) ∧
      (∀ p ∈ (U : Set (Fin 3 → ℝ)),
        PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign ![1, -1, -1, 1] (upsilon1Frame f₁ f₄ p)) ∧
      (upsilon1Metric U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo 0 1) ∧
      IsUpsilon1TimelikeAngles f₁ f₄ (fun s ↦ (γ s).1) 1 φ₁ θ₁ (Ioo 0 1) ∧
      (∀ s ∈ Ioo 0 1, 2 * f₁ ((γ s).1 2) * 1 * Real.sinh (φ₁ s) = 0 ∧
        -2 * f₄ ((γ s).1 2) * 1 * Real.cosh (φ₁ s) * Real.cos (θ₁ s) = -2) := by
  let φ₁ : ℝ → ℝ := fun _ ↦ 0
  let θ₁ : ℝ → ℝ := fun s ↦ Real.arcsin (Real.exp s / Real.sqrt (1 + Real.exp (2 * s)))
  have hF₁_ne : ∀ p ∈ (witnessU : Set (Fin 3 → ℝ)), Real.sinh (p 2) ≠ 0 :=
    fun _ hp ↦ (Real.sinh_pos_iff.mpr hp).ne'
  have hF₄_ne : ∀ p ∈ (witnessU : Set (Fin 3 → ℝ)), Real.cosh (p 2) ≠ 0 :=
    fun p _ ↦ (Real.cosh_pos (p 2)).ne'
  have hunit : ∀ p ∈ (witnessU : Set (Fin 3 → ℝ)),
      deriv Real.cosh (p 2) ^ 2 - deriv Real.sinh (p 2) ^ 2 = -1 := fun p _ ↦ by
    rw [(Real.hasDerivAt_cosh (p 2)).deriv, (Real.hasDerivAt_sinh (p 2)).deriv]
    linarith [Real.cosh_sq_sub_sinh_sq (p 2)]
  have hC₂ : ∀ s : ℝ,
      -2 * Real.cosh ((witnessCurve s).1 2) * 1 * Real.cosh (φ₁ s) * Real.cos (θ₁ s) = -2 := by
    intro s; have hpos_den : 0 < 1 + Real.exp (2 * s) := by positivity
    have hpos_sqrt : 0 < Real.sqrt (1 + Real.exp (2 * s)) := Real.sqrt_pos.mpr hpos_den
    rw [witness_cosh_t, witness_cos_θ]; simp only [φ₁, Real.cosh_zero, mul_one]
    field_simp [hpos_sqrt.ne']
  have hcd : ContDiffOn ℝ 2 (fun s ↦ (witnessCurve s).1) (Ioo 0 1) := by
    have hcd_inf : ContDiff ℝ ∞ (fun s ↦ (witnessCurve s).1) := contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> [exact contDiff_const; exact contDiff_id.sub (contDiff_const.mul
        (ContDiff.log (contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
          fun s ↦ by positivity)); exact Real.contDiff_arsinh.comp Real.contDiff_exp]
    exact (hcd_inf.of_le (by simp)).contDiffOn
  refine ⟨witnessU, Real.sinh, Real.cosh, Real.contDiff_sinh.contDiffOn,
    Real.contDiff_cosh.contDiffOn, hF₁_ne, hF₄_ne, witnessCurve, φ₁, θ₁, hunit,
    upsilon1Metric_eq_pullback witnessU Real.sinh Real.cosh Real.contDiff_sinh.contDiffOn
      Real.contDiff_cosh.contDiffOn hF₁_ne hF₄_ne hunit,
    fun p hp ↦ isPseudoOrthonormalFrame_upsilon1Frame Real.differentiableAt_sinh
      Real.differentiableAt_cosh (hF₁_ne p hp) (hF₄_ne p hp) (hunit p hp),
    ?_, witness_angles, fun s _ ↦ ⟨by dsimp [φ₁]; simp, hC₂ s⟩⟩
  refine upsilon1_clairaut_converse_angles witnessU Real.sinh Real.cosh
    Real.contDiff_sinh.contDiffOn Real.contDiff_cosh.contDiffOn hF₁_ne hF₄_ne hcd
    (C₁ := 0) (C₂ := -2) witness_angles (fun _ _ ↦ by simp) (fun s _ ↦ hC₂ s) ?_
  intro c d _ hcd _ ⟨t₀, hconst⟩
  have hd0 := deriv_eq_zero_of_eq_const_on_Ioo (⟨by linarith, by linarith⟩ : (c + d) / 2 ∈ Ioo c d)
    hconst
  have hdpos : 0 < deriv (fun r ↦ (witnessCurve r).1 2) ((c + d) / 2) := by
    rw [(witness_derivs _).2.2]; positivity
  linarith

end Witness

end Papers.arxiv_2108_00224
