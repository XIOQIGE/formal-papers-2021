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
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Hyperbolic Surface of Rotation `Υ²` and Clairaut's Theorem

This module formalizes Section 3.2 (`main.tex`, lines 722--944) of `arXiv:2108.00224` under
standard Lean axioms, developing the hyperbolic rotational hypersurface `Υ²(y, z, t) ⊂ E_2^4` for
both planar profile branches `γ(t) = (f₁(t), f₂(t), 0, 0)` and `γ(t) = (0, 0, f₃(t), f₄(t))`:

1. Pullback metrics and adapted pseudo-orthonormal frames (`upsilon2Map`, `upsilon2Metric`,
   `upsilon2Normal`, `upsilon2Frame` with signs `![1, 1, -1, -1]`; Branch 2 `upsilon2AltMap`,
   `upsilon2AltMetric`, `upsilon2AltNormal`, `upsilon2AltFrame` with signs `![-1, -1, 1, 1]`).
2. Exact Euler--Lagrange equations, `(+, +, -)` and `(-, -, +)` timelike Clairaut angles
   (`IsUpsilon2TimelikeAngles`, `IsUpsilon2AltTimelikeAngles`) with universal existence, and
   forward/converse Clairaut theorems (Theorem 6) on both branches.
3. Section 3.2 errata counterexamples and a non-meridian timelike geodesic witness on
   `f₁(t) = t`, `f₂(t) = 1` (`C₁ = 2`, `C₂ = 1`). Curve-level general geodesic ODEs (Theorem 7)
   and their genuine-geodesic `±` counterexample live in `GeodesicODEs`.

## Main declarations

- `Papers.«arxiv-2108.00224».upsilon2Map`, `upsilon2Weights`, `upsilon2Metric`,
  `upsilon2Metric_eq_pullback`, `upsilon2Normal`, `upsilon2Frame`,
  `isPseudoOrthonormalFrame_upsilon2Frame`
- `Papers.«arxiv-2108.00224».upsilon2AltMap`, `upsilon2AltWeights`, `upsilon2AltMetric`,
  `upsilon2AltMetric_eq_pullback`, `upsilon2AltNormal`, `upsilon2AltFrame`,
  `isPseudoOrthonormalFrame_upsilon2AltFrame`
- `Papers.«arxiv-2108.00224».upsilon2_isPseudoGeodesicCurveOn_iff_eulerLagrange`,
  `upsilon2Alt_isPseudoGeodesicCurveOn_iff_eulerLagrange`
- `Papers.«arxiv-2108.00224».IsUpsilon2TimelikeAngles`, `exists_upsilon2TimelikeAngles`,
  `IsUpsilon2AltTimelikeAngles`, `exists_upsilon2AltTimelikeAngles`
- `Papers.«arxiv-2108.00224».upsilon2_clairaut_forward`, `upsilon2_clairaut_forward_angles`,
  `upsilon2_clairaut_converse`, `upsilon2_clairaut_converse_angles`,
  `upsilon2Alt_clairaut_forward`, `upsilon2Alt_clairaut_converse`
- `Papers.«arxiv-2108.00224».upsilon2_eq_3_13_past_directed_erratum`,
  `upsilon2_el_sign_erratum`, `upsilon2_converse_false_without_constantSpeed`
- `Papers.«arxiv-2108.00224».exists_upsilon2_timelike_geodesic_witness`

## Source correspondence

- `main.tex` (`arXiv:2108.00224`, Section 3.2): `(3.10)`
  (`upsilon2Map`, `upsilon2Metric_eq_pullback`, `upsilon2AltMetric_eq_pullback`), `(3.11)`--`(3.17)`
  and Theorem 6 (`upsilon2Frame`, `IsUpsilon2TimelikeAngles`, `upsilon2_clairaut_*`,
  `upsilon2Alt_clairaut_*`); `(3.18)` and Theorem 7 curve-level ODEs in `GeodesicODEs`.

## Formalization notes

1. `main.tex:755, 774`: `Υ_t^2` prints `sinh x` for `sinh z`; `(3, 3)` prints `-f₄'²` for `-f₂'²`.
2. `main.tex:800, 844`: `t` Euler--Lagrange equation prints `+2 ṫ` instead of `-2 ṫ` on the LHS
   (`upsilon2_el_sign_erratum`).
3. `main.tex:838` `(3.13)`: `ṫ = cosh φ₂` omits past-directed timelike vectors (`ṫ ≤ -1`; see
   `upsilon2_eq_3_13_past_directed_erratum` and `IsUpsilon2TimelikeAngles`).
4. `main.tex:901--905`: Theorem 6 converse requires constant speed `L = c₀` in addition to no
   constant-`t` subinterval (`upsilon2_converse_false_without_constantSpeed`); heuristic integrals
   (`main.tex:850--853, 877, 886`) treat `f₁, f₂` as constants.
5. `main.tex:919--943`: Theorem 7 prints `dt/dx` for `dt/dy`, `f₄²` for `f₂²`, and omits `±`
   (witnessed on a genuine unit-speed timelike geodesic in `GeodesicODEs`).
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

private lemma diffAt_proj2 {U : Opens (Fin 3 → ℝ)} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    {q : Fin 3 → ℝ} (hq : q ∈ (U : Set (Fin 3 → ℝ))) : DifferentiableAt ℝ f (q 2) := by
  refine (hf.contDiffAt ?_).differentiableAt (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp U.isOpen q hq
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (q 2) hε) fun t ht ↦
    ⟨Function.update q 2 t, hball ?_, by simp⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i; fin_cases i <;> simpa [Real.dist_eq] using (by first | exact hε | exact ht)

private lemma rotSurf2_differentiableAt {a b g0 g1 g2 g3 : ℝ → ℝ} {q : Fin 3 → ℝ}
    (ha : DifferentiableAt ℝ a (q 2)) (hb : DifferentiableAt ℝ b (q 2))
    (hg0 : Differentiable ℝ g0) (hg1 : Differentiable ℝ g1)
    (hg2 : Differentiable ℝ g2) (hg3 : Differentiable ℝ g3) :
    DifferentiableAt ℝ (fun p : Fin 3 → ℝ ↦
      ![a (p 2) * g0 (p 0), b (p 2) * g1 (p 1), b (p 2) * g2 (p 1), a (p 2) * g3 (p 0)]) q := by
  have hp0 : DifferentiableAt ℝ (fun p : Fin 3 → ℝ ↦ p 0) q :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun p : Fin 3 → ℝ ↦ p 1) q :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt
  refine differentiableAt_pi.mpr fun k ↦ ?_; fin_cases k
  · exact (ha.comp q proj2CLM.differentiableAt).mul ((hg0 _).comp q hp0)
  · exact (hb.comp q proj2CLM.differentiableAt).mul ((hg1 _).comp q hp1)
  · exact (hb.comp q proj2CLM.differentiableAt).mul ((hg2 _).comp q hp1)
  · exact (ha.comp q proj2CLM.differentiableAt).mul ((hg3 _).comp q hp0)

private lemma deriv_update_proj2 {f : ℝ → ℝ} {p : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f (p 2))
    (k : Fin 3) : fderiv ℝ (fun q : Fin 3 → ℝ ↦ f (q 2)) p (Pi.single k 1) =
      if k = 2 then deriv f (p 2) else 0 := by
  have hp_diff : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ f (q 2)) p :=
    hf.comp p proj2CLM.differentiableAt
  have hfderiv := hp_diff.hasFDerivAt; rw [← Function.update_eq_self k p] at hfderiv
  have hupd : HasDerivAt (fun t : ℝ ↦ Function.update p k t) (Pi.single k 1) (p k) := by
    simpa using hasDerivAt_pi.mpr fun j ↦ by
      by_cases hji : j = k
      · subst hji; simpa using hasDerivAt_id' (p j)
      · simpa [hji] using hasDerivAt_const (p k) (p j)
  have hcomp := hfderiv.comp_hasDerivAt (p k) hupd; rw [Function.update_eq_self] at hcomp
  by_cases hk : k = 2
  · subst hk; rw [show (fun q : Fin 3 → ℝ ↦ f (q 2)) ∘ Function.update p 2 = f from
      funext fun _ ↦ by simp] at hcomp; simpa using hcomp.unique hf.hasDerivAt
  · rw [show (fun q : Fin 3 → ℝ ↦ f (q 2)) ∘ Function.update p k = fun _ ↦ f (p 2) from
      funext fun _ ↦ by simp [Function.update_of_ne (Ne.symm hk)]] at hcomp
    simpa [hk] using hcomp.unique (hasDerivAt_const (p k) (f (p 2)))

private lemma fderiv_sq_proj2 {f : ℝ → ℝ} {p : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f (p 2))
    (k : Fin 3) : fderiv ℝ (fun q : Fin 3 → ℝ ↦ f (q 2) ^ 2) p (Pi.single k 1) =
      if k = 2 then 2 * deriv f (p 2) * f (p 2) else 0 := by
  have hg : HasFDerivAt (fun q : Fin 3 → ℝ ↦ f (q 2))
      (fderiv ℝ (fun q : Fin 3 → ℝ ↦ f (q 2)) p) p :=
    (hf.comp p proj2CLM.differentiableAt).hasFDerivAt
  rw [(hg.pow 2).fderiv, smul_apply, pow_one, two_nsmul, smul_eq_mul, deriv_update_proj2 hf k]
  split_ifs <;> ring

private lemma curve_coord_deriv_contDiffOn {γ : ℝ → Fin 3 → ℝ} {a b : ℝ}
    (hγ : ContDiffOn ℝ 2 γ (Ioo a b)) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun s ↦ deriv (fun r ↦ γ r i) s) (Ioo a b) := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ γ) (Ioo a b) := fun s hs ↦
    ((hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)).fderiv_right (by norm_num)).contDiffWithinAt
  have hd1 : ContDiffOn ℝ 1 (deriv γ) (Ioo a b) := by
    rw [show deriv γ = fun s ↦ fderiv ℝ γ s 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact hfd.clm_apply contDiffOn_const
  exact ((ContinuousLinearMap.proj (R := ℝ) i : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn
    hd1).congr fun s hs ↦ (hasDerivAt_pi.mp ((hγ.differentiableOn (by norm_num) s
      hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt i).deriv

private lemma const_on_Ioo_of_deriv_eq_zero {g : ℝ → ℝ} {a b : ℝ}
    (hg_diff : DifferentiableOn ℝ g (Ioo a b)) (hg_deriv : ∀ s ∈ Ioo a b, deriv g s = 0) :
    ∃ C : ℝ, ∀ s ∈ Ioo a b, g s = C := by
  by_cases hne : (Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨g s₀, fun s hs ↦ (convex_Ioo a b).is_const_of_fderivWithin_eq_zero hg_diff
      (fun z hz ↦ ?_) hs hs₀⟩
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
    {γ : ℝ → U} {a b : ℝ} (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b)) (c : ℝ) (idx : Fin 3)
    (hder : ∀ s ∈ Ioo a b,
      deriv (fun r ↦ c * f ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 idx) r) s = 0) :
    ∃ C : ℝ, ∀ s ∈ Ioo a b, c * f ((γ s).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 idx) s = C :=
  const_on_Ioo_of_deriv_eq_zero ((((contDiffOn_const (c := c)).mul (((hf.of_le (by simp)).comp
    ((proj2_contDiff.of_le (by norm_num)).comp_contDiffOn hu2)
    (fun s _ ↦ ⟨(γ s).1, (γ s).2, rfl⟩)).pow 2)).differentiableOn (by norm_num)).mul
    ((curve_coord_deriv_contDiffOn hu2 idx).differentiableOn one_ne_zero)) hder

private lemma diagMetric_constant_lagrangian_of_geodesic {n : ℕ} (U : Opens (Fin n → ℝ))
    (w : Fin n → (Fin n → ℝ) → ℝ) (hw_s : ∀ i : Fin n, ContDiffOn ℝ ∞ (w i) U)
    (hw_ne : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i : Fin n, w i x ≠ 0) {γ : ℝ → U} {a b : ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hgeo : (diagMetric U w hw_s hw_ne).IsPseudoGeodesicCurveOn γ (Ioo a b)) :
    ∃ c₀ : ℝ, ∀ s ∈ Ioo a b, ∑ i : Fin n, w i (γ s).1 * deriv (fun r ↦ (γ r).1 i) s ^ 2 = c₀ := by
  have hsp : ∀ s ∈ Ioo a b,
      diagMetric U w hw_s hw_ne (γ s) (curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Ioo a b) s)
          (curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Ioo a b) s) =
        ∑ i : Fin n, w i (γ s).1 * deriv (fun r ↦ (γ r).1 i) s ^ 2 := fun s hs ↦ by
    have hda := (hu2.differentiableOn (by norm_num) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
    have hcv : (curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Ioo a b) s : Fin n → ℝ) =
        deriv (fun r ↦ (γ r).1) s := by
      have hmd := (hgeo.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt
        two_ne_zero
      have hcomp := mfderiv_comp_apply s ((contMDiff_subtype_val (n := 1)).mdifferentiableAt
        one_ne_zero : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
          (Subtype.val : U → Fin n → ℝ) (γ s)) hmd (1 : TangentSpace 𝓘(ℝ, ℝ) s)
      rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hcomp
      have hf_d : fderiv ℝ (fun r ↦ (γ r).1) s 1 = deriv (fun r ↦ (γ r).1) s :=
        fderiv_apply_one_eq_deriv
      have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) ((Subtype.val : U → Fin n → ℝ) ∘ γ) s (1 : ℝ) :
          Fin n → ℝ) = fderiv ℝ (fun r ↦ (γ r).1) s 1 := by rw [mfderiv_eq_fderiv]; rfl
      rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs), curveVelocity_apply]
      exact hcomp.symm.trans (h2.trans hf_d)
    rw [diagMetric_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Ioo a b) s : Fin n → ℝ) i =
        deriv (fun r ↦ (γ r).1 i) s := by
      rw [hcv]; exact (hasDerivAt_pi.mp hda.hasDerivAt i).deriv.symm
    change w i (γ s).1 * _ * _ = _; rw [hi, sq, mul_assoc]
  by_cases hne : (Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨∑ i : Fin n, w i (γ s₀).1 * deriv (fun r ↦ (γ r).1 i) s₀ ^ 2, fun s hs ↦ ?_⟩
    rw [← hsp s hs, ← hsp s₀ hs₀]
    exact hgeo.apply_curveVelocityWithin_eq_of_isPreconnected isPreconnected_Ioo hs hs₀
  · exact ⟨0, fun s hs ↦ absurd ⟨s, hs⟩ hne⟩

private lemma exists_cos_sin_of_sq_add_sq_eq_one {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsq : 1 - x ^ 2 = y ^ 2 := by linarith
  by_cases hy : 0 ≤ y
  · exact ⟨Real.arccos x, Real.cos_arccos hx1 hx2, by rw [Real.sin_arccos, hsq, Real.sqrt_sq hy]⟩
  · refine ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx1 hx2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hsq, Real.sqrt_sq_eq_abs,
      abs_of_neg (lt_of_not_ge hy), neg_neg]

end Helpers

/-! ### 1. Branch 1 of `Υ²`: Parametrization, Metric, Pullback, and Adapted Frame -/

section Branch1

/-- Hyperbolic surface of rotation `Υ²(y, z, t)` in `E_2^4` generated by the planar profile
curve `γ(t) = (f₁(t), f₂(t), 0, 0)`. Here `p 0 = y`, `p 1 = z`, and `p 2 = t`. -/
def upsilon2Map (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![f₁ (p 2) * Real.cosh (p 0), f₂ (p 2) * Real.cosh (p 1),
    f₂ (p 2) * Real.sinh (p 1), f₁ (p 2) * Real.sinh (p 0)]

theorem upsilon2Map_def (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) : upsilon2Map f₁ f₂ p =
    ![f₁ (p 2) * Real.cosh (p 0), f₂ (p 2) * Real.cosh (p 1),
      f₂ (p 2) * Real.sinh (p 1), f₁ (p 2) * Real.sinh (p 0)] := rfl
@[simp, grind =] theorem upsilon2Map_zero (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2Map f₁ f₂ p 0 = f₁ (p 2) * Real.cosh (p 0) := rfl
@[simp, grind =] theorem upsilon2Map_one (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2Map f₁ f₂ p 1 = f₂ (p 2) * Real.cosh (p 1) := rfl
@[simp, grind =] theorem upsilon2Map_two (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2Map f₁ f₂ p 2 = f₂ (p 2) * Real.sinh (p 1) := rfl
@[simp, grind =] theorem upsilon2Map_three (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2Map f₁ f₂ p 3 = f₁ (p 2) * Real.sinh (p 0) := rfl

/-- Coordinate partial `∂_y Υ²` of `upsilon2Map f₁ f₂`. -/
theorem coordPartial_upsilon2Map_zero (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    PseudoEuclidean.coordPartial 0 (upsilon2Map f₁ f₂) p =
      ![f₁ (p 2) * Real.sinh (p 0), 0, 0, f₁ (p 2) * Real.cosh (p 0)] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_); fin_cases a <;> first
    | simpa using (Real.hasDerivAt_cosh (p 0)).const_mul (f₁ (p 2))
    | simpa using (Real.hasDerivAt_sinh (p 0)).const_mul (f₁ (p 2))
    | simpa using hasDerivAt_const (p 0) _

/-- Coordinate partial `∂_z Υ²` of `upsilon2Map f₁ f₂`. -/
theorem coordPartial_upsilon2Map_one (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    PseudoEuclidean.coordPartial 1 (upsilon2Map f₁ f₂) p =
      ![0, f₂ (p 2) * Real.sinh (p 1), f₂ (p 2) * Real.cosh (p 1), 0] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_); fin_cases a <;> first
    | simpa using (Real.hasDerivAt_cosh (p 1)).const_mul (f₂ (p 2))
    | simpa using (Real.hasDerivAt_sinh (p 1)).const_mul (f₂ (p 2))
    | simpa using hasDerivAt_const (p 1) _

/-- Coordinate partial `∂_t Υ²` of `upsilon2Map f₁ f₂`. -/
theorem coordPartial_upsilon2Map_two {f₁ f₂ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 2)) (hf₂ : DifferentiableAt ℝ f₂ (p 2)) :
    PseudoEuclidean.coordPartial 2 (upsilon2Map f₁ f₂) p =
      ![deriv f₁ (p 2) * Real.cosh (p 0), deriv f₂ (p 2) * Real.cosh (p 1),
        deriv f₂ (p 2) * Real.sinh (p 1), deriv f₁ (p 2) * Real.sinh (p 0)] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_); fin_cases a <;> first
    | simpa using hf₁.hasDerivAt.mul_const _ | simpa using hf₂.hasDerivAt.mul_const _

/-- Diagonal first-fundamental-form weights `![f₁², f₂², -1]` for Branch 1 of `Υ²`. -/
def upsilon2Weights (f₁ f₂ : ℝ → ℝ) : Fin 3 → (Fin 3 → ℝ) → ℝ :=
  ![fun p ↦ f₁ (p 2) ^ 2, fun p ↦ f₂ (p 2) ^ 2, fun _ ↦ -1]

theorem upsilon2Weights_def (f₁ f₂ : ℝ → ℝ) :
    upsilon2Weights f₁ f₂ = ![fun p ↦ f₁ (p 2) ^ 2, fun p ↦ f₂ (p 2) ^ 2, fun _ ↦ -1] := rfl
@[simp, grind =] theorem upsilon2Weights_zero (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2Weights f₁ f₂ 0 p = f₁ (p 2) ^ 2 := rfl
@[simp, grind =] theorem upsilon2Weights_one (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2Weights f₁ f₂ 1 p = f₂ (p 2) ^ 2 := rfl
@[simp, grind =] theorem upsilon2Weights_two (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2Weights f₁ f₂ 2 p = -1 := rfl

/-- Pairwise `E_2^4` inner products and orthogonality of coordinate partials of `upsilon2Map`. -/
theorem e24Inner_coordPartial_upsilon2Map {f₁ f₂ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 2)) (hf₂ : DifferentiableAt ℝ f₂ (p 2)) (i j : Fin 3) :
    e24Inner (PseudoEuclidean.coordPartial i (upsilon2Map f₁ f₂) p)
        (PseudoEuclidean.coordPartial j (upsilon2Map f₁ f₂) p) =
      if i = j then ![f₁ (p 2) ^ 2, f₂ (p 2) ^ 2, -(deriv f₂ (p 2) ^ 2) - deriv f₁ (p 2) ^ 2] i
      else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [coordPartial_upsilon2Map_zero, coordPartial_upsilon2Map_one,
      coordPartial_upsilon2Map_two hf₁ hf₂, e24Inner_apply] <;>
    ring_nf <;> (try rw [cosh_sq' (p 0)]) <;> (try rw [cosh_sq' (p 1)]) <;> ring

/-- Under `f₁'² + f₂'² = 1`, coordinate partials of `upsilon2Map` are orthogonal with squared norms
`upsilon2Weights f₁ f₂`. -/
theorem e24Inner_coordPartial_upsilon2Map_of_unitSpeed {f₁ f₂ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 2)) (hf₂ : DifferentiableAt ℝ f₂ (p 2))
    (hunit : deriv f₁ (p 2) ^ 2 + deriv f₂ (p 2) ^ 2 = 1) (i j : Fin 3) :
    e24Inner (PseudoEuclidean.coordPartial i (upsilon2Map f₁ f₂) p)
        (PseudoEuclidean.coordPartial j (upsilon2Map f₁ f₂) p) =
      if i = j then upsilon2Weights f₁ f₂ i p else 0 := by
  rw [e24Inner_coordPartial_upsilon2Map hf₁ hf₂ i j]; split_ifs with hij
  · subst hij; fin_cases i <;>
      [rfl; rfl; (change -(deriv f₂ (p 2) ^ 2) - deriv f₁ (p 2) ^ 2 = -1; linarith)]
  · rfl

/-- Unit timelike normal vector field `N` of Branch 1 of `Υ²` in `E_2^4`. -/
def upsilon2Normal (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![-deriv f₂ (p 2) * Real.cosh (p 0), deriv f₁ (p 2) * Real.cosh (p 1),
    deriv f₁ (p 2) * Real.sinh (p 1), -deriv f₂ (p 2) * Real.sinh (p 0)]

theorem upsilon2Normal_def (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2Normal f₁ f₂ p = ![-deriv f₂ (p 2) * Real.cosh (p 0), deriv f₁ (p 2) * Real.cosh (p 1),
      deriv f₁ (p 2) * Real.sinh (p 1), -deriv f₂ (p 2) * Real.sinh (p 0)] := rfl

/-- Under `f₁'² + f₂'² = 1`, `upsilon2Normal f₁ f₂` is a unit timelike normal to `upsilon2Map`. -/
theorem isUnitNormalAt_upsilon2Normal {f₁ f₂ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 2)) (hf₂ : DifferentiableAt ℝ f₂ (p 2))
    (hunit : deriv f₁ (p 2) ^ 2 + deriv f₂ (p 2) ^ 2 = 1) :
    PseudoEuclidean.IsUnitNormalAt e24Sign (upsilon2Map f₁ f₂) (upsilon2Normal f₁ f₂) p := by
  have hc0 := Real.cosh_sq_sub_sinh_sq (p 0); have hc1 := Real.cosh_sq_sub_sinh_sq (p 1)
  have hself : e24Inner (upsilon2Normal f₁ f₂ p) (upsilon2Normal f₁ f₂ p) = -1 := by
    simp only [upsilon2Normal_def, e24Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination -(deriv f₂ (p 2) ^ 2) * hc0 - (deriv f₁ (p 2) ^ 2) * hc1 - hunit
  refine ⟨by rw [← e24Inner_def, hself]; norm_num, fun i ↦ ?_⟩
  rw [← e24Inner_def]; fin_cases i
  · simp [coordPartial_upsilon2Map_zero, upsilon2Normal_def, e24Inner_apply]; ring
  · simp [coordPartial_upsilon2Map_one, upsilon2Normal_def, e24Inner_apply]; ring
  · simp [coordPartial_upsilon2Map_two hf₁ hf₂, upsilon2Normal_def, e24Inner_apply]
    ring_nf; rw [cosh_sq' (p 0), cosh_sq' (p 1)]; ring

/-- Adapted pseudo-orthonormal frame `(N_y, N_z, N_t, N)` with signature `![1, 1, -1, -1]`. -/
def upsilon2Frame (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![(f₁ (p 2))⁻¹ • PseudoEuclidean.coordPartial 0 (upsilon2Map f₁ f₂) p,
    (f₂ (p 2))⁻¹ • PseudoEuclidean.coordPartial 1 (upsilon2Map f₁ f₂) p,
    PseudoEuclidean.coordPartial 2 (upsilon2Map f₁ f₂) p, upsilon2Normal f₁ f₂ p]

theorem upsilon2Frame_def (f₁ f₂ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2Frame f₁ f₂ p = ![(f₁ (p 2))⁻¹ • PseudoEuclidean.coordPartial 0 (upsilon2Map f₁ f₂) p,
      (f₂ (p 2))⁻¹ • PseudoEuclidean.coordPartial 1 (upsilon2Map f₁ f₂) p,
      PseudoEuclidean.coordPartial 2 (upsilon2Map f₁ f₂) p, upsilon2Normal f₁ f₂ p] := rfl

/-- `upsilon2Frame f₁ f₂ p` is a pseudo-orthonormal frame in `(E_2^4, e24Sign)` with causal signs
`![1, 1, -1, -1]`. -/
theorem isPseudoOrthonormalFrame_upsilon2Frame {f₁ f₂ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 2)) (hf₂ : DifferentiableAt ℝ f₂ (p 2))
    (hf₁_ne : f₁ (p 2) ≠ 0) (hf₂_ne : f₂ (p 2) ≠ 0)
    (hunit : deriv f₁ (p 2) ^ 2 + deriv f₂ (p 2) ^ 2 = 1) :
    PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign ![1, 1, -1, -1] (upsilon2Frame f₁ f₂ p) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun a b ↦ ?_⟩
  change e24Inner (upsilon2Frame f₁ f₂ p a) (upsilon2Frame f₁ f₂ p b) = _
  fin_cases a <;> fin_cases b <;>
    simp [upsilon2Frame_def, coordPartial_upsilon2Map_zero, coordPartial_upsilon2Map_one,
      coordPartial_upsilon2Map_two hf₁ hf₂, upsilon2Normal_def, e24Inner_apply,
      inv_mul_cancel_left₀ hf₁_ne, inv_mul_cancel_left₀ hf₂_ne] <;>
    ring_nf <;> (try rw [cosh_sq' (p 0)]) <;> (try rw [cosh_sq' (p 1)]) <;> linarith

/-- Smoothness of `upsilon2Weights f₁ f₂` on `U`. -/
theorem upsilon2Weights_contDiffOn (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ)))) :
    ∀ i : Fin 3, ContDiffOn ℝ ∞ (upsilon2Weights f₁ f₂ i) U := fun i ↦ by
  have hm : MapsTo (fun p : Fin 3 → ℝ ↦ p 2) U ((fun p : Fin 3 → ℝ ↦ p 2) '' U) :=
    Set.mapsTo_image _ _
  fin_cases i <;> [exact (hf₁.comp proj2_contDiff.contDiffOn hm).pow 2;
    exact (hf₂.comp proj2_contDiff.contDiffOn hm).pow 2; exact contDiffOn_const]

/-- Nonvanishing of `upsilon2Weights f₁ f₂` on `U`. -/
theorem upsilon2Weights_ne_zero (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0) :
    ∀ p ∈ (U : Set (Fin 3 → ℝ)), ∀ i : Fin 3, upsilon2Weights f₁ f₂ i p ≠ 0 := fun p hp i ↦ by
  fin_cases i <;> [exact pow_ne_zero 2 (hf₁_ne p hp); exact pow_ne_zero 2 (hf₂_ne p hp); norm_num]

/-- Induced diagonal pseudo-Riemannian metric `f₁(t)² dy² + f₂(t)² dz² - dt²` for Branch 1. -/
def upsilon2Metric (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 3 → ℝ)) (M := U) :=
  diagMetric U (upsilon2Weights f₁ f₂)
    (upsilon2Weights_contDiffOn U f₁ f₂ hf₁ hf₂) (upsilon2Weights_ne_zero U f₁ f₂ hf₁_ne hf₂_ne)

@[simp, grind =] theorem upsilon2Metric_apply (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (p : U) (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne p u v =
      f₁ (p.1 2) ^ 2 * u 0 * v 0 + f₂ (p.1 2) ^ 2 * u 1 * v 1 - u 2 * v 2 := by
  change diagMetric U (upsilon2Weights f₁ f₂) _ _ p u v = _
  rw [diagMetric_apply, Fin.sum_univ_three]
  simp only [upsilon2Weights_zero, upsilon2Weights_one, upsilon2Weights_two]; ring

/-- Under `f₁'² + f₂'² = 1`, `upsilon2Metric` equals the pullback of `e24Inner` along
`fderiv ℝ (upsilon2Map f₁ f₂)`. -/
theorem upsilon2Metric_eq_pullback (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hunit : ∀ p ∈ (U : Set (Fin 3 → ℝ)), deriv f₁ (p 2) ^ 2 + deriv f₂ (p 2) ^ 2 = 1)
    (p : U) (u v : Fin 3 → ℝ) :
    upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne p u v =
      e24Inner (fderiv ℝ (upsilon2Map f₁ f₂) p.1 u) (fderiv ℝ (upsilon2Map f₁ f₂) p.1 v) :=
  diagMetric_eq_pullback U (upsilon2Weights f₁ f₂) (upsilon2Weights_contDiffOn U f₁ f₂ hf₁ hf₂)
    (upsilon2Weights_ne_zero U f₁ f₂ hf₁_ne hf₂_ne) (upsilon2Map f₁ f₂)
    (fun _ hq ↦ rotSurf2_differentiableAt (diffAt_proj2 hf₁ hq) (diffAt_proj2 hf₂ hq)
      Real.differentiable_cosh Real.differentiable_cosh
      Real.differentiable_sinh Real.differentiable_sinh)
    (fun q hq i j ↦ e24Inner_coordPartial_upsilon2Map_of_unitSpeed
      (diffAt_proj2 hf₁ hq) (diffAt_proj2 hf₂ hq) (hunit q hq) i j) p u v

end Branch1

/-! ### 2. Branch 2 of `Υ²`: Parametrization, Metric, Pullback, and Adapted Frame -/

section Branch2

/-- Second branch of `Υ²(y, z, t)` generated by `γ(t) = (0, 0, f₃(t), f₄(t))`. -/
def upsilon2AltMap (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![f₄ (p 2) * Real.sinh (p 0), f₃ (p 2) * Real.sinh (p 1),
    f₃ (p 2) * Real.cosh (p 1), f₄ (p 2) * Real.cosh (p 0)]

theorem upsilon2AltMap_def (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) : upsilon2AltMap f₃ f₄ p =
    ![f₄ (p 2) * Real.sinh (p 0), f₃ (p 2) * Real.sinh (p 1),
      f₃ (p 2) * Real.cosh (p 1), f₄ (p 2) * Real.cosh (p 0)] := rfl
@[simp, grind =] theorem upsilon2AltMap_zero (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2AltMap f₃ f₄ p 0 = f₄ (p 2) * Real.sinh (p 0) := rfl
@[simp, grind =] theorem upsilon2AltMap_one (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2AltMap f₃ f₄ p 1 = f₃ (p 2) * Real.sinh (p 1) := rfl
@[simp, grind =] theorem upsilon2AltMap_two (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2AltMap f₃ f₄ p 2 = f₃ (p 2) * Real.cosh (p 1) := rfl
@[simp, grind =] theorem upsilon2AltMap_three (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2AltMap f₃ f₄ p 3 = f₄ (p 2) * Real.cosh (p 0) := rfl

/-- Coordinate partial `∂_y` of `upsilon2AltMap f₃ f₄`. -/
theorem coordPartial_upsilon2AltMap_zero (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    PseudoEuclidean.coordPartial 0 (upsilon2AltMap f₃ f₄) p =
      ![f₄ (p 2) * Real.cosh (p 0), 0, 0, f₄ (p 2) * Real.sinh (p 0)] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_); fin_cases a <;> first
    | simpa using (Real.hasDerivAt_sinh (p 0)).const_mul (f₄ (p 2))
    | simpa using (Real.hasDerivAt_cosh (p 0)).const_mul (f₄ (p 2))
    | simpa using hasDerivAt_const (p 0) _

/-- Coordinate partial `∂_z` of `upsilon2AltMap f₃ f₄`. -/
theorem coordPartial_upsilon2AltMap_one (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    PseudoEuclidean.coordPartial 1 (upsilon2AltMap f₃ f₄) p =
      ![0, f₃ (p 2) * Real.cosh (p 1), f₃ (p 2) * Real.sinh (p 1), 0] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_); fin_cases a <;> first
    | simpa using (Real.hasDerivAt_sinh (p 1)).const_mul (f₃ (p 2))
    | simpa using (Real.hasDerivAt_cosh (p 1)).const_mul (f₃ (p 2))
    | simpa using hasDerivAt_const (p 1) _

/-- Coordinate partial `∂_t` of `upsilon2AltMap f₃ f₄`. -/
theorem coordPartial_upsilon2AltMap_two {f₃ f₄ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₃ : DifferentiableAt ℝ f₃ (p 2)) (hf₄ : DifferentiableAt ℝ f₄ (p 2)) :
    PseudoEuclidean.coordPartial 2 (upsilon2AltMap f₃ f₄) p =
      ![deriv f₄ (p 2) * Real.sinh (p 0), deriv f₃ (p 2) * Real.sinh (p 1),
        deriv f₃ (p 2) * Real.cosh (p 1), deriv f₄ (p 2) * Real.cosh (p 0)] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_); fin_cases a <;> first
    | simpa using hf₄.hasDerivAt.mul_const _ | simpa using hf₃.hasDerivAt.mul_const _

/-- Diagonal first-fundamental-form weights `![-f₄², -f₃², 1]` for Branch 2 of `Υ²`. -/
def upsilon2AltWeights (f₃ f₄ : ℝ → ℝ) : Fin 3 → (Fin 3 → ℝ) → ℝ :=
  ![fun p ↦ -(f₄ (p 2) ^ 2), fun p ↦ -(f₃ (p 2) ^ 2), fun _ ↦ 1]

theorem upsilon2AltWeights_def (f₃ f₄ : ℝ → ℝ) : upsilon2AltWeights f₃ f₄ =
    ![fun p ↦ -(f₄ (p 2) ^ 2), fun p ↦ -(f₃ (p 2) ^ 2), fun _ ↦ 1] := rfl
@[simp, grind =] theorem upsilon2AltWeights_zero (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2AltWeights f₃ f₄ 0 p = -(f₄ (p 2) ^ 2) := rfl
@[simp, grind =] theorem upsilon2AltWeights_one (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2AltWeights f₃ f₄ 1 p = -(f₃ (p 2) ^ 2) := rfl
@[simp, grind =] theorem upsilon2AltWeights_two (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2AltWeights f₃ f₄ 2 p = 1 := rfl

/-- Pairwise `E_2^4` inner products and orthogonality of coordinate partials of `upsilon2AltMap`. -/
theorem e24Inner_coordPartial_upsilon2AltMap {f₃ f₄ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₃ : DifferentiableAt ℝ f₃ (p 2)) (hf₄ : DifferentiableAt ℝ f₄ (p 2)) (i j : Fin 3) :
    e24Inner (PseudoEuclidean.coordPartial i (upsilon2AltMap f₃ f₄) p)
        (PseudoEuclidean.coordPartial j (upsilon2AltMap f₃ f₄) p) =
      if i = j then ![-(f₄ (p 2) ^ 2), -(f₃ (p 2) ^ 2), deriv f₃ (p 2) ^ 2 + deriv f₄ (p 2) ^ 2] i
      else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [coordPartial_upsilon2AltMap_zero, coordPartial_upsilon2AltMap_one,
      coordPartial_upsilon2AltMap_two hf₃ hf₄, e24Inner_apply] <;>
    ring_nf <;> (try rw [cosh_sq' (p 0)]) <;> (try rw [cosh_sq' (p 1)]) <;> ring

/-- Under `f₃'² + f₄'² = 1`, coordinate partials of `upsilon2AltMap` are orthogonal with squared
norms `upsilon2AltWeights f₃ f₄`. -/
theorem e24Inner_coordPartial_upsilon2AltMap_of_unitSpeed {f₃ f₄ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₃ : DifferentiableAt ℝ f₃ (p 2)) (hf₄ : DifferentiableAt ℝ f₄ (p 2))
    (hunit : deriv f₃ (p 2) ^ 2 + deriv f₄ (p 2) ^ 2 = 1) (i j : Fin 3) :
    e24Inner (PseudoEuclidean.coordPartial i (upsilon2AltMap f₃ f₄) p)
        (PseudoEuclidean.coordPartial j (upsilon2AltMap f₃ f₄) p) =
      if i = j then upsilon2AltWeights f₃ f₄ i p else 0 := by
  rw [e24Inner_coordPartial_upsilon2AltMap hf₃ hf₄ i j]; split_ifs with hij
  · subst hij; fin_cases i <;> [rfl; rfl; simpa [upsilon2AltWeights_two] using hunit]
  · rfl

/-- Unit spacelike normal vector field of Branch 2 of `Υ²` in `E_2^4`. -/
def upsilon2AltNormal (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![-deriv f₃ (p 2) * Real.sinh (p 0), deriv f₄ (p 2) * Real.sinh (p 1),
    deriv f₄ (p 2) * Real.cosh (p 1), -deriv f₃ (p 2) * Real.cosh (p 0)]

theorem upsilon2AltNormal_def (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) :
    upsilon2AltNormal f₃ f₄ p = ![-deriv f₃ (p 2) * Real.sinh (p 0),
      deriv f₄ (p 2) * Real.sinh (p 1), deriv f₄ (p 2) * Real.cosh (p 1),
      -deriv f₃ (p 2) * Real.cosh (p 0)] := rfl

/-- Under `f₃'² + f₄'² = 1`, `upsilon2AltNormal f₃ f₄` is a unit spacelike normal (`⟨N, N⟩ = 1`)
to `upsilon2AltMap`. -/
theorem isUnitNormalAt_upsilon2AltNormal {f₃ f₄ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₃ : DifferentiableAt ℝ f₃ (p 2)) (hf₄ : DifferentiableAt ℝ f₄ (p 2))
    (hunit : deriv f₃ (p 2) ^ 2 + deriv f₄ (p 2) ^ 2 = 1) :
    PseudoEuclidean.IsUnitNormalAt e24Sign (upsilon2AltMap f₃ f₄) (upsilon2AltNormal f₃ f₄) p := by
  have hc0 := Real.cosh_sq_sub_sinh_sq (p 0); have hc1 := Real.cosh_sq_sub_sinh_sq (p 1)
  have hself : e24Inner (upsilon2AltNormal f₃ f₄ p) (upsilon2AltNormal f₃ f₄ p) = 1 := by
    simp only [upsilon2AltNormal_def, e24Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination (deriv f₃ (p 2) ^ 2) * hc0 + (deriv f₄ (p 2) ^ 2) * hc1 + hunit
  refine ⟨by rw [← e24Inner_def, hself]; norm_num, fun i ↦ ?_⟩
  rw [← e24Inner_def]; fin_cases i
  · simp [coordPartial_upsilon2AltMap_zero, upsilon2AltNormal_def, e24Inner_apply]; ring
  · simp [coordPartial_upsilon2AltMap_one, upsilon2AltNormal_def, e24Inner_apply]; ring
  · simp [coordPartial_upsilon2AltMap_two hf₃ hf₄, upsilon2AltNormal_def, e24Inner_apply]
    ring_nf; rw [cosh_sq' (p 0), cosh_sq' (p 1)]; ring

/-- Adapted pseudo-orthonormal frame with signature `![-1, -1, 1, 1]` along Branch 2 of `Υ²`. -/
def upsilon2AltFrame (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![(f₄ (p 2))⁻¹ • PseudoEuclidean.coordPartial 0 (upsilon2AltMap f₃ f₄) p,
    (f₃ (p 2))⁻¹ • PseudoEuclidean.coordPartial 1 (upsilon2AltMap f₃ f₄) p,
    PseudoEuclidean.coordPartial 2 (upsilon2AltMap f₃ f₄) p, upsilon2AltNormal f₃ f₄ p]

theorem upsilon2AltFrame_def (f₃ f₄ : ℝ → ℝ) (p : Fin 3 → ℝ) : upsilon2AltFrame f₃ f₄ p =
    ![(f₄ (p 2))⁻¹ • PseudoEuclidean.coordPartial 0 (upsilon2AltMap f₃ f₄) p,
      (f₃ (p 2))⁻¹ • PseudoEuclidean.coordPartial 1 (upsilon2AltMap f₃ f₄) p,
      PseudoEuclidean.coordPartial 2 (upsilon2AltMap f₃ f₄) p, upsilon2AltNormal f₃ f₄ p] := rfl

/-- `upsilon2AltFrame f₃ f₄ p` is a pseudo-orthonormal frame in `(E_2^4, e24Sign)` with causal
signs `![-1, -1, 1, 1]`. -/
theorem isPseudoOrthonormalFrame_upsilon2AltFrame {f₃ f₄ : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hf₃ : DifferentiableAt ℝ f₃ (p 2)) (hf₄ : DifferentiableAt ℝ f₄ (p 2))
    (hf₃_ne : f₃ (p 2) ≠ 0) (hf₄_ne : f₄ (p 2) ≠ 0)
    (hunit : deriv f₃ (p 2) ^ 2 + deriv f₄ (p 2) ^ 2 = 1) :
    PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign ![-1, -1, 1, 1]
      (upsilon2AltFrame f₃ f₄ p) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun a b ↦ ?_⟩
  change e24Inner (upsilon2AltFrame f₃ f₄ p a) (upsilon2AltFrame f₃ f₄ p b) = _
  fin_cases a <;> fin_cases b <;>
    simp [upsilon2AltFrame_def, coordPartial_upsilon2AltMap_zero, coordPartial_upsilon2AltMap_one,
      coordPartial_upsilon2AltMap_two hf₃ hf₄, upsilon2AltNormal_def, e24Inner_apply,
      inv_mul_cancel_left₀ hf₄_ne, inv_mul_cancel_left₀ hf₃_ne] <;>
    ring_nf <;> (try rw [cosh_sq' (p 0)]) <;> (try rw [cosh_sq' (p 1)]) <;> linarith

/-- Smoothness of `upsilon2AltWeights f₃ f₄` on `U`. -/
theorem upsilon2AltWeights_contDiffOn (U : Opens (Fin 3 → ℝ)) (f₃ f₄ : ℝ → ℝ)
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ)))) :
    ∀ i : Fin 3, ContDiffOn ℝ ∞ (upsilon2AltWeights f₃ f₄ i) U := fun i ↦ by
  have hm : MapsTo (fun p : Fin 3 → ℝ ↦ p 2) U ((fun p : Fin 3 → ℝ ↦ p 2) '' U) :=
    Set.mapsTo_image _ _
  fin_cases i <;> [exact ((hf₄.comp proj2_contDiff.contDiffOn hm).pow 2).neg;
    exact ((hf₃.comp proj2_contDiff.contDiffOn hm).pow 2).neg; exact contDiffOn_const]

/-- Nonvanishing of `upsilon2AltWeights f₃ f₄` on `U`. -/
theorem upsilon2AltWeights_ne_zero (U : Opens (Fin 3 → ℝ)) (f₃ f₄ : ℝ → ℝ)
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) :
    ∀ p ∈ (U : Set (Fin 3 → ℝ)), ∀ i : Fin 3, upsilon2AltWeights f₃ f₄ i p ≠ 0 := fun p hp i ↦ by
  fin_cases i <;> [exact neg_ne_zero.mpr (pow_ne_zero 2 (hf₄_ne p hp));
    exact neg_ne_zero.mpr (pow_ne_zero 2 (hf₃_ne p hp)); norm_num]

/-- Induced diagonal pseudo-Riemannian metric `-f₄(t)² dy² - f₃(t)² dz² + dt²` for Branch 2. -/
def upsilon2AltMetric (U : Opens (Fin 3 → ℝ)) (f₃ f₄ : ℝ → ℝ)
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 3 → ℝ)) (M := U) :=
  diagMetric U (upsilon2AltWeights f₃ f₄)
    (upsilon2AltWeights_contDiffOn U f₃ f₄ hf₃ hf₄)
    (upsilon2AltWeights_ne_zero U f₃ f₄ hf₃_ne hf₄_ne)

@[simp, grind =] theorem upsilon2AltMetric_apply (U : Opens (Fin 3 → ℝ)) (f₃ f₄ : ℝ → ℝ)
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    (p : U) (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    upsilon2AltMetric U f₃ f₄ hf₃ hf₄ hf₃_ne hf₄_ne p u v =
      -(f₄ (p.1 2) ^ 2 * u 0 * v 0) - f₃ (p.1 2) ^ 2 * u 1 * v 1 + u 2 * v 2 := by
  change diagMetric U (upsilon2AltWeights f₃ f₄) _ _ p u v = _
  rw [diagMetric_apply, Fin.sum_univ_three]
  simp only [upsilon2AltWeights_zero, upsilon2AltWeights_one, upsilon2AltWeights_two]; ring

/-- Under `f₃'² + f₄'² = 1`, `upsilon2AltMetric` equals the pullback of `e24Inner` along
`fderiv ℝ (upsilon2AltMap f₃ f₄)`. -/
theorem upsilon2AltMetric_eq_pullback (U : Opens (Fin 3 → ℝ)) (f₃ f₄ : ℝ → ℝ)
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    (hunit : ∀ p ∈ (U : Set (Fin 3 → ℝ)), deriv f₃ (p 2) ^ 2 + deriv f₄ (p 2) ^ 2 = 1)
    (p : U) (u v : Fin 3 → ℝ) :
    upsilon2AltMetric U f₃ f₄ hf₃ hf₄ hf₃_ne hf₄_ne p u v =
      e24Inner (fderiv ℝ (upsilon2AltMap f₃ f₄) p.1 u) (fderiv ℝ (upsilon2AltMap f₃ f₄) p.1 v) :=
  diagMetric_eq_pullback U (upsilon2AltWeights f₃ f₄)
    (upsilon2AltWeights_contDiffOn U f₃ f₄ hf₃ hf₄)
    (upsilon2AltWeights_ne_zero U f₃ f₄ hf₃_ne hf₄_ne) (upsilon2AltMap f₃ f₄)
    (fun _ hq ↦ rotSurf2_differentiableAt (diffAt_proj2 hf₄ hq) (diffAt_proj2 hf₃ hq)
      Real.differentiable_sinh Real.differentiable_sinh
      Real.differentiable_cosh Real.differentiable_cosh)
    (fun q hq i j ↦ e24Inner_coordPartial_upsilon2AltMap_of_unitSpeed
      (diffAt_proj2 hf₃ hq) (diffAt_proj2 hf₄ hq) (hunit q hq) i j) p u v

end Branch2

/-! ### 3. Exact Euler--Lagrange Equations and Timelike Clairaut Angles -/

section EulerLagrangeAndAngles

private lemma upsilon2Weights_fderiv_sum {U : Opens (Fin 3 → ℝ)} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (p : U) (v : Fin 3 → ℝ) (k : Fin 3) :
    (∑ i : Fin 3, fderiv ℝ (upsilon2Weights f₁ f₂ i) p.1 (Pi.single k 1) * v i ^ 2) =
      if k = 2 then 2 * deriv f₁ (p.1 2) * f₁ (p.1 2) * v 0 ^ 2 +
        2 * deriv f₂ (p.1 2) * f₂ (p.1 2) * v 1 ^ 2 else 0 := by
  have h2 : fderiv ℝ (upsilon2Weights f₁ f₂ 2) p.1 (Pi.single k 1) = 0 := by
    change fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (-1 : ℝ)) _ _ = 0; simp
  rw [Fin.sum_univ_three]
  change fderiv ℝ (fun q : Fin 3 → ℝ ↦ f₁ (q 2) ^ 2) p.1 (Pi.single k 1) * _ +
      fderiv ℝ (fun q : Fin 3 → ℝ ↦ f₂ (q 2) ^ 2) p.1 (Pi.single k 1) * _ +
      fderiv ℝ (upsilon2Weights f₁ f₂ 2) p.1 (Pi.single k 1) * _ = _
  rw [fderiv_sq_proj2 (diffAt_proj2 hf₁ p.2) k, fderiv_sq_proj2 (diffAt_proj2 hf₂ p.2) k, h2]
  split_ifs <;> ring

private lemma upsilon2AltWeights_fderiv_sum {U : Opens (Fin 3 → ℝ)} {f₃ f₄ : ℝ → ℝ}
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (p : U) (v : Fin 3 → ℝ) (k : Fin 3) :
    (∑ i : Fin 3, fderiv ℝ (upsilon2AltWeights f₃ f₄ i) p.1 (Pi.single k 1) * v i ^ 2) =
      if k = 2 then -2 * deriv f₄ (p.1 2) * f₄ (p.1 2) * v 0 ^ 2 -
        2 * deriv f₃ (p.1 2) * f₃ (p.1 2) * v 1 ^ 2 else 0 := by
  have h2 : fderiv ℝ (upsilon2AltWeights f₃ f₄ 2) p.1 (Pi.single k 1) = 0 := by
    change fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (1 : ℝ)) _ _ = 0; simp
  rw [Fin.sum_univ_three]
  change fderiv ℝ (-fun q : Fin 3 → ℝ ↦ f₄ (q 2) ^ 2) p.1 (Pi.single k 1) * _ +
      fderiv ℝ (-fun q : Fin 3 → ℝ ↦ f₃ (q 2) ^ 2) p.1 (Pi.single k 1) * _ +
      fderiv ℝ (upsilon2AltWeights f₃ f₄ 2) p.1 (Pi.single k 1) * _ = _
  rw [fderiv_neg, neg_apply, fderiv_neg, neg_apply, fderiv_sq_proj2 (diffAt_proj2 hf₄ p.2) k,
    fderiv_sq_proj2 (diffAt_proj2 hf₃ p.2) k, h2]; split_ifs <;> ring

/-- Exact Euler--Lagrange characterization of geodesics for `upsilon2Metric` on `(a, b)`,
fixing the sign error on the LHS of the `t` equation. -/
theorem upsilon2_isPseudoGeodesicCurveOn_iff_eulerLagrange (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0) {γ : ℝ → U} {a b : ℝ} :
    (upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b) ∧ ∀ s ∈ Ioo a b,
        deriv (fun r ↦ 2 * f₁ ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 0) r) s = 0 ∧
        deriv (fun r ↦ 2 * f₂ ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 1) r) s = 0 ∧
        deriv (fun r ↦ -2 * deriv (fun q ↦ (γ q).1 2) r) s =
          2 * deriv f₁ ((γ s).1 2) * f₁ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 +
            2 * deriv f₂ ((γ s).1 2) * f₂ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2 := by
  change (diagMetric U (upsilon2Weights f₁ f₂) _ _).IsPseudoGeodesicCurveOn γ (Ioo a b) ↔ _
  rw [diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange]
  refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ ?_, fun h s hs k ↦ ?_⟩
  · have h0 := h s hs 0; have h1 := h s hs 1; have h2 := h s hs 2
    simp only [upsilon2Weights_fderiv_sum hf₁ hf₂] at h0 h1 h2
    exact ⟨by simpa [upsilon2Weights_zero] using h0, by simpa [upsilon2Weights_one] using h1,
      by simpa [upsilon2Weights_two, mul_neg, neg_mul] using h2⟩
  · obtain ⟨h0, h1, h2⟩ := h s hs; rw [upsilon2Weights_fderiv_sum hf₁ hf₂ (γ s) _ k]
    fin_cases k <;> [simpa [upsilon2Weights_zero] using h0;
      simpa [upsilon2Weights_one] using h1; simpa [upsilon2Weights_two, mul_neg, neg_mul] using h2]

/-- Exact Euler--Lagrange characterization of geodesics for `upsilon2AltMetric` on `(a, b)`. -/
theorem upsilon2Alt_isPseudoGeodesicCurveOn_iff_eulerLagrange (U : Opens (Fin 3 → ℝ))
    (f₃ f₄ : ℝ → ℝ)
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) {γ : ℝ → U} {a b : ℝ} :
    (upsilon2AltMetric U f₃ f₄ hf₃ hf₄ hf₃_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b) ∧ ∀ s ∈ Ioo a b,
        deriv (fun r ↦ -2 * f₄ ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 0) r) s = 0 ∧
        deriv (fun r ↦ -2 * f₃ ((γ r).1 2) ^ 2 * deriv (fun q ↦ (γ q).1 1) r) s = 0 ∧
        deriv (fun r ↦ 2 * deriv (fun q ↦ (γ q).1 2) r) s =
          -2 * deriv f₄ ((γ s).1 2) * f₄ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 -
            2 * deriv f₃ ((γ s).1 2) * f₃ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2 := by
  change (diagMetric U (upsilon2AltWeights f₃ f₄) _ _).IsPseudoGeodesicCurveOn γ (Ioo a b) ↔ _
  rw [diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange]
  refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ ?_, fun h s hs k ↦ ?_⟩
  · have h0 := h s hs 0; have h1 := h s hs 1; have h2 := h s hs 2
    simp only [upsilon2AltWeights_fderiv_sum hf₃ hf₄] at h0 h1 h2
    exact ⟨by simpa [upsilon2AltWeights_zero, mul_neg, neg_mul] using h0,
      by simpa [upsilon2AltWeights_one, mul_neg, neg_mul] using h1,
      by simpa [upsilon2AltWeights_two] using h2⟩
  · obtain ⟨h0, h1, h2⟩ := h s hs; rw [upsilon2AltWeights_fderiv_sum hf₃ hf₄ (γ s) _ k]
    fin_cases k <;> [simpa [upsilon2AltWeights_zero, mul_neg, neg_mul] using h0;
      simpa [upsilon2AltWeights_one, mul_neg, neg_mul] using h1;
      simpa [upsilon2AltWeights_two] using h2]

/-- Universal `(+, +, -)` timelike Clairaut angle relation along `γ` on `I` with causal
orientation `σ` (`σ² = 1`). -/
def IsUpsilon2TimelikeAngles (f₁ f₂ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (c σ : ℝ)
    (φ₂ θ₂ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  σ ^ 2 = 1 ∧ ∀ s ∈ I,
    f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cos (θ₂ s) * Real.sinh (φ₂ s) ∧
    f₂ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sin (θ₂ s) * Real.sinh (φ₂ s) ∧
    deriv (fun r ↦ γ r 2) s = σ * c * Real.cosh (φ₂ s)

theorem isUpsilon2TimelikeAngles_def (f₁ f₂ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (c σ : ℝ)
    (φ₂ θ₂ : ℝ → ℝ) (I : Set ℝ) :
    IsUpsilon2TimelikeAngles f₁ f₂ γ c σ φ₂ θ₂ I = (σ ^ 2 = 1 ∧ ∀ s ∈ I,
      f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cos (θ₂ s) * Real.sinh (φ₂ s) ∧
      f₂ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sin (θ₂ s) * Real.sinh (φ₂ s) ∧
      deriv (fun r ↦ γ r 2) s = σ * c * Real.cosh (φ₂ s)) := rfl

@[simp, grind =] theorem isUpsilon2TimelikeAngles_iff {f₁ f₂ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ}
    {c σ : ℝ} {φ₂ θ₂ : ℝ → ℝ} {I : Set ℝ} :
    IsUpsilon2TimelikeAngles f₁ f₂ γ c σ φ₂ θ₂ I ↔ σ ^ 2 = 1 ∧ ∀ s ∈ I,
      f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cos (θ₂ s) * Real.sinh (φ₂ s) ∧
      f₂ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sin (θ₂ s) * Real.sinh (φ₂ s) ∧
      deriv (fun r ↦ γ r 2) s = σ * c * Real.cosh (φ₂ s) := Iff.rfl

/-- Any curve satisfying `IsUpsilon2TimelikeAngles` with speed `c` has constant timelike
Lagrangian `f₁² ẏ² + f₂² ż² - ṫ² = -(c ^ 2)` on `I`. -/
theorem IsUpsilon2TimelikeAngles.lagrangian_eq {f₁ f₂ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c σ : ℝ}
    {φ₂ θ₂ : ℝ → ℝ} {I : Set ℝ} (hang : IsUpsilon2TimelikeAngles f₁ f₂ γ c σ φ₂ θ₂ I)
    {s : ℝ} (hs : s ∈ I) :
    f₁ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2 +
        f₂ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 -
        deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2) := by
  obtain ⟨hσ, hpt⟩ := hang; obtain ⟨hy, hz, ht⟩ := hpt s hs
  rw [show f₁ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2 =
      (f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s) ^ 2 by ring,
    show f₂ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 =
      (f₂ (γ s 2) * deriv (fun r ↦ γ r 1) s) ^ 2 by ring, hy, hz, ht]
  calc (c * Real.cos (θ₂ s) * Real.sinh (φ₂ s)) ^ 2 +
        (c * Real.sin (θ₂ s) * Real.sinh (φ₂ s)) ^ 2 - (σ * c * Real.cosh (φ₂ s)) ^ 2
    _ = c ^ 2 * Real.sinh (φ₂ s) ^ 2 * (Real.cos (θ₂ s) ^ 2 + Real.sin (θ₂ s) ^ 2) -
          σ ^ 2 * c ^ 2 * Real.cosh (φ₂ s) ^ 2 := by ring
    _ = -(c ^ 2) := by rw [Real.cos_sq_add_sin_sq, hσ, cosh_sq']; ring

/-- Every timelike vector `(v₀, v₁, v₂)` with `v₀² + v₁² - v₂² = -(c²)` (`0 < c`) admits causal
orientation `σ` (`σ² = 1`, `σ = 1` when `0 < v₂`, `σ = -1` when `v₂ < 0`) and `(φ₂, θ₂)`. -/
theorem exists_upsilon2TimelikeAngles {c v₀ v₁ v₂ : ℝ} (hc : 0 < c)
    (hnorm : v₀ ^ 2 + v₁ ^ 2 - v₂ ^ 2 = -(c ^ 2)) :
    ∃ σ φ₂ θ₂ : ℝ, σ ^ 2 = 1 ∧ (0 < v₂ → σ = 1) ∧ (v₂ < 0 → σ = -1) ∧
      v₀ = c * Real.cos θ₂ * Real.sinh φ₂ ∧ v₁ = c * Real.sin θ₂ * Real.sinh φ₂ ∧
      v₂ = σ * c * Real.cosh φ₂ := by
  let σ : ℝ := if 0 < v₂ then 1 else -1
  have hσ : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_pos : 0 < v₂ → σ = 1 := fun h ↦ by dsimp [σ]; split_ifs; rfl
  have hσ_neg : v₂ < 0 → σ = -1 := fun h ↦ by dsimp [σ]; split_ifs with hp <;> [linarith; rfl]
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ by
    have : (0 : ℝ) < c ^ 2 := sq_pos_of_pos hc; nlinarith [sq_nonneg v₀, sq_nonneg v₁]
  have hσv₂_pos : 0 < σ * v₂ := by
    by_cases hp : 0 < v₂
    · rw [hσ_pos hp, one_mul]; exact hp
    · have hn : v₂ < 0 := lt_of_le_of_ne (not_lt.mp hp) hv₂_ne; rw [hσ_neg hn]; nlinarith
  have hge1 : 1 ≤ (σ * v₂) / c := (one_le_div hc).mpr (by
    nlinarith [sq_nonneg v₀, sq_nonneg v₁, show (σ * v₂) ^ 2 = v₂ ^ 2 by rw [mul_pow, hσ, one_mul]])
  set φ₂ : ℝ := Real.arcosh ((σ * v₂) / c)
  have hcosh : Real.cosh φ₂ = (σ * v₂) / c := Real.cosh_arcosh hge1
  have hv₂_eq : v₂ = σ * c * Real.cosh φ₂ := by
    rw [hcosh, show σ * c * ((σ * v₂) / c) = σ ^ 2 * v₂ by field_simp [hc.ne'], hσ, one_mul]
  have hsinh_sq : (c * Real.sinh φ₂) ^ 2 = v₀ ^ 2 + v₁ ^ 2 := by
    have h1 : Real.sinh φ₂ ^ 2 = Real.cosh φ₂ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq φ₂]
    calc (c * Real.sinh φ₂) ^ 2 = c ^ 2 * (((σ * v₂) / c) ^ 2 - 1) := by rw [mul_pow, h1, hcosh]
      _ = (σ * v₂) ^ 2 - c ^ 2 := by field_simp [hc.ne']
      _ = v₀ ^ 2 + v₁ ^ 2 := by rw [mul_pow, hσ, one_mul]; linarith
  by_cases hzero : v₀ = 0 ∧ v₁ = 0
  · have hsh0 : Real.sinh φ₂ = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [hsinh_sq, hzero.1, hzero.2]; norm_num))).resolve_left hc.ne'
    exact ⟨σ, φ₂, 0, hσ, hσ_pos, hσ_neg, by simp [hzero.1, hsh0], by simp [hzero.2, hsh0], hv₂_eq⟩
  · have hsum_pos : 0 < v₀ ^ 2 + v₁ ^ 2 := by
      rcases not_and_or.mp hzero with h0 | h1 <;>
        [exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _);
         exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)]
    have hsinh_pos : 0 < Real.sinh φ₂ := by
      have hsq_pos : 0 < (c * Real.sinh φ₂) ^ 2 := hsinh_sq.symm ▸ hsum_pos
      exact lt_of_le_of_ne (by rw [Real.sinh_arcosh hge1]; exact Real.sqrt_nonneg _)
        fun h ↦ by rw [← h, mul_zero] at hsq_pos; norm_num at hsq_pos
    obtain ⟨θ₂, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one (by
      field_simp [hc.ne', hsinh_pos.ne']; linear_combination -hsinh_sq :
      (v₀ / (c * Real.sinh φ₂)) ^ 2 + (v₁ / (c * Real.sinh φ₂)) ^ 2 = 1)
    exact ⟨σ, φ₂, θ₂, hσ, hσ_pos, hσ_neg,
      by rw [hcos]; field_simp [hc.ne', hsinh_pos.ne'],
      by rw [hsin]; field_simp [hc.ne', hsinh_pos.ne'], hv₂_eq⟩

private lemma exists_upsilon2TimelikeAngles_const_sign {f₁ f₂ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ}
    {c σ : ℝ} {I : Set ℝ} (hc : 0 < c) (hσ : σ ^ 2 = 1)
    (hL : ∀ s ∈ I, f₁ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2 +
        f₂ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 - deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2))
    (hsig : ∀ s ∈ I, 0 < σ * deriv (fun r ↦ γ r 2) s) :
    ∃ φ₂ θ₂ : ℝ → ℝ, IsUpsilon2TimelikeAngles f₁ f₂ γ c σ φ₂ θ₂ I := by
  classical
  have hpt : ∀ s : ℝ, ∃ p : ℝ × ℝ, s ∈ I →
      f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cos p.2 * Real.sinh p.1 ∧
      f₂ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sin p.2 * Real.sinh p.1 ∧
      deriv (fun r ↦ γ r 2) s = σ * c * Real.cosh p.1 := fun s ↦ by
    by_cases hs : s ∈ I
    · have hsq : (f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s) ^ 2 +
          (f₂ (γ s 2) * deriv (fun r ↦ γ r 1) s) ^ 2 -
          deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2) := by linear_combination hL s hs
      obtain ⟨σ', φ, θ, _, hσ_pos, hσ_neg, h1, h2, h3⟩ := exists_upsilon2TimelikeAngles hc hsq
      have hσ_eq : σ' = σ := by
        rcases sq_eq_one_iff.mp hσ with rfl | rfl
        · have hs1 := hsig s hs; rw [one_mul] at hs1; exact hσ_pos hs1
        · exact hσ_neg (by linarith [hsig s hs])
      rw [hσ_eq] at h3; exact ⟨(φ, θ), fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hs⟩
  choose p hp using hpt
  exact ⟨fun s ↦ (p s).1, fun s ↦ (p s).2, ⟨hσ, fun s hs ↦ hp s hs⟩⟩

/-- Future-directed curve-level existence of `IsUpsilon2TimelikeAngles` (`σ = 1`) on `I`. -/
theorem exists_upsilon2TimelikeAngles_on_pos {f₁ f₂ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c : ℝ}
    {I : Set ℝ} (hc : 0 < c)
    (hL : ∀ s ∈ I, f₁ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2 +
        f₂ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 - deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2))
    (ht_pos : ∀ s ∈ I, 0 < deriv (fun r ↦ γ r 2) s) :
    ∃ φ₂ θ₂ : ℝ → ℝ, IsUpsilon2TimelikeAngles f₁ f₂ γ c 1 φ₂ θ₂ I :=
  exists_upsilon2TimelikeAngles_const_sign hc (by norm_num) hL fun s hs ↦ by
    simpa using ht_pos s hs

/-- Curve-level existence of `IsUpsilon2TimelikeAngles` along any `C¹` curve on `(a, b)` with
constant timelike Lagrangian `-(c ^ 2)` (`0 < c`). -/
theorem exists_upsilon2TimelikeAngles_on {f₁ f₂ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c a b : ℝ}
    (hc : 0 < c) (hγ : ContDiffOn ℝ 1 γ (Ioo a b))
    (hL : ∀ s ∈ Ioo a b, f₁ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2 +
        f₂ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 - deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2)) :
    ∃ σ : ℝ, ∃ φ₂ θ₂ : ℝ → ℝ, IsUpsilon2TimelikeAngles f₁ f₂ γ c σ φ₂ θ₂ (Ioo a b) := by
  by_cases hne : (Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have hfd : ContinuousOn (fderiv ℝ γ) (Ioo a b) := fun s hs ↦
      ((hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)).continuousAt_fderiv one_ne_zero).continuousWithinAt
    have hd_cont : ContinuousOn (deriv γ) (Ioo a b) := by
      rw [show deriv γ = fun s ↦ fderiv ℝ γ s 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
      exact hfd.clm_apply continuousOn_const
    have hdt_cont : ContinuousOn (fun s ↦ deriv (fun r ↦ γ r 2) s) (Ioo a b) :=
      ((continuous_apply (2 : Fin 3)).comp_continuousOn hd_cont).congr fun s hs ↦
        (hasDerivAt_pi.mp ((hγ.differentiableOn one_ne_zero s hs).differentiableAt
          (isOpen_Ioo.mem_nhds hs)).hasDerivAt 2).deriv
    have hdt_ne : ∀ s ∈ Ioo a b, deriv (fun r ↦ γ r 2) s ≠ 0 := fun s hs h0 ↦ by
      have hsq := hL s hs; rw [h0] at hsq
      nlinarith [sq_nonneg (f₁ (γ s 2) * deriv (fun r ↦ γ r 0) s),
        sq_nonneg (f₂ (γ s 2) * deriv (fun r ↦ γ r 1) s), sq_pos_of_pos hc]
    have hiv : ∀ s₁ ∈ Ioo a b, ∀ s₂ ∈ Ioo a b, deriv (fun r ↦ γ r 2) s₁ ≤ 0 →
        0 ≤ deriv (fun r ↦ γ r 2) s₂ → False := fun s₁ hs₁ s₂ hs₂ h1 h2 ↦ by
      have hsub := ordConnected_Ioo.uIcc_subset hs₁ hs₂
      obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc (hdt_cont.mono hsub)
        (Set.mem_uIcc.mpr (Or.inl ⟨h1, h2⟩))
      exact hdt_ne r (hsub hr) hr0
    rcases lt_or_gt_of_ne (hdt_ne s₀ hs₀) with hneg0 | hpos0
    · obtain ⟨φ₂, θ₂, hang⟩ := exists_upsilon2TimelikeAngles_const_sign hc (σ := -1) (by norm_num)
        hL fun s hs ↦ by by_contra hle; exact hiv s₀ hs₀ s hs hneg0.le (by linarith)
      exact ⟨-1, φ₂, θ₂, hang⟩
    · obtain ⟨φ₂, θ₂, hang⟩ := exists_upsilon2TimelikeAngles_on_pos hc hL fun s hs ↦ by
        by_contra hle; exact hiv s hs s₀ hs₀ (not_lt.mp hle) hpos0.le
      exact ⟨1, φ₂, θ₂, hang⟩
  · exact ⟨1, fun _ ↦ 0, fun _ ↦ 0, ⟨by norm_num, fun s hs ↦ absurd ⟨s, hs⟩ hne⟩⟩

/-- Universal `(-, -, +)` timelike Clairaut angle relation along `γ` on `I` for Branch 2. -/
def IsUpsilon2AltTimelikeAngles (f₃ f₄ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (c : ℝ)
    (φ₂ θ₂ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I,
    f₄ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cos (θ₂ s) * Real.cosh (φ₂ s) ∧
    f₃ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sin (θ₂ s) * Real.cosh (φ₂ s) ∧
    deriv (fun r ↦ γ r 2) s = c * Real.sinh (φ₂ s)

theorem isUpsilon2AltTimelikeAngles_def (f₃ f₄ : ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) (c : ℝ)
    (φ₂ θ₂ : ℝ → ℝ) (I : Set ℝ) :
    IsUpsilon2AltTimelikeAngles f₃ f₄ γ c φ₂ θ₂ I = (∀ s ∈ I,
      f₄ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cos (θ₂ s) * Real.cosh (φ₂ s) ∧
      f₃ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sin (θ₂ s) * Real.cosh (φ₂ s) ∧
      deriv (fun r ↦ γ r 2) s = c * Real.sinh (φ₂ s)) := rfl

@[simp, grind =] theorem isUpsilon2AltTimelikeAngles_iff {f₃ f₄ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ}
    {c : ℝ} {φ₂ θ₂ : ℝ → ℝ} {I : Set ℝ} :
    IsUpsilon2AltTimelikeAngles f₃ f₄ γ c φ₂ θ₂ I ↔ ∀ s ∈ I,
      f₄ (γ s 2) * deriv (fun r ↦ γ r 0) s = c * Real.cos (θ₂ s) * Real.cosh (φ₂ s) ∧
      f₃ (γ s 2) * deriv (fun r ↦ γ r 1) s = c * Real.sin (θ₂ s) * Real.cosh (φ₂ s) ∧
      deriv (fun r ↦ γ r 2) s = c * Real.sinh (φ₂ s) := Iff.rfl

/-- Any curve satisfying `IsUpsilon2AltTimelikeAngles` with speed `c` has constant timelike
Lagrangian `-f₄² ẏ² - f₃² ż² + ṫ² = -(c ^ 2)` on `I`. -/
theorem IsUpsilon2AltTimelikeAngles.lagrangian_eq {f₃ f₄ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {c : ℝ}
    {φ₂ θ₂ : ℝ → ℝ} {I : Set ℝ} (hang : IsUpsilon2AltTimelikeAngles f₃ f₄ γ c φ₂ θ₂ I)
    {s : ℝ} (hs : s ∈ I) :
    -(f₄ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2) -
        f₃ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 +
        deriv (fun r ↦ γ r 2) s ^ 2 = -(c ^ 2) := by
  obtain ⟨hy, hz, ht⟩ := hang s hs
  rw [show -(f₄ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 0) s ^ 2) -
      f₃ (γ s 2) ^ 2 * deriv (fun r ↦ γ r 1) s ^ 2 + deriv (fun r ↦ γ r 2) s ^ 2 =
      -((f₄ (γ s 2) * deriv (fun r ↦ γ r 0) s) ^ 2) -
        (f₃ (γ s 2) * deriv (fun r ↦ γ r 1) s) ^ 2 + deriv (fun r ↦ γ r 2) s ^ 2 by ring,
    hy, hz, ht]
  calc -((c * Real.cos (θ₂ s) * Real.cosh (φ₂ s)) ^ 2) -
        (c * Real.sin (θ₂ s) * Real.cosh (φ₂ s)) ^ 2 + (c * Real.sinh (φ₂ s)) ^ 2
    _ = -(c ^ 2 * Real.cosh (φ₂ s) ^ 2 * (Real.cos (θ₂ s) ^ 2 + Real.sin (θ₂ s) ^ 2)) +
          c ^ 2 * Real.sinh (φ₂ s) ^ 2 := by ring
    _ = -(c ^ 2) := by rw [Real.cos_sq_add_sin_sq, cosh_sq']; ring

/-- Angle existence for Branch 2: any timelike vector `(v₀, v₁, v₂)` with
`-v₀² - v₁² + v₂² = -(c²)` (`0 < c`) admits `(-, -, +)` Clairaut angles `(φ₂, θ₂)`. -/
theorem exists_upsilon2AltTimelikeAngles {c v₀ v₁ v₂ : ℝ} (hc : 0 < c)
    (hnorm : -(v₀ ^ 2) - v₁ ^ 2 + v₂ ^ 2 = -(c ^ 2)) :
    ∃ φ₂ θ₂ : ℝ, v₀ = c * Real.cos θ₂ * Real.cosh φ₂ ∧
      v₁ = c * Real.sin θ₂ * Real.cosh φ₂ ∧ v₂ = c * Real.sinh φ₂ := by
  set φ₂ : ℝ := Real.arsinh (v₂ / c)
  have hsinh : v₂ = c * Real.sinh φ₂ := by simp only [φ₂, Real.sinh_arsinh]; field_simp [hc.ne']
  have hcosh_pos : 0 < c * Real.cosh φ₂ := mul_pos hc (Real.cosh_pos φ₂)
  have hcosh_sq : (c * Real.cosh φ₂) ^ 2 = v₀ ^ 2 + v₁ ^ 2 := by
    calc (c * Real.cosh φ₂) ^ 2 = c ^ 2 * (Real.sinh φ₂ ^ 2 + 1) := by rw [mul_pow, cosh_sq']
      _ = (c * Real.sinh φ₂) ^ 2 + c ^ 2 := by ring
      _ = v₀ ^ 2 + v₁ ^ 2 := by rw [← hsinh]; linarith
  obtain ⟨θ₂, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one (by
    field_simp [hcosh_pos.ne']; linear_combination -hcosh_sq :
    (v₀ / (c * Real.cosh φ₂)) ^ 2 + (v₁ / (c * Real.cosh φ₂)) ^ 2 = 1)
  exact ⟨φ₂, θ₂, by rw [hcos]; field_simp [hcosh_pos.ne'],
    by rw [hsin]; field_simp [hcosh_pos.ne'], hsinh⟩

end EulerLagrangeAndAngles

/-! ### 4. Clairaut's Theorem on Both Branches of `Υ²` (Theorem 6) -/

section ClairautTheorems

/-- **Forward Clairaut theorem on Branch 1 of `Υ²`**. -/
theorem upsilon2_clairaut_forward (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0) {γ : ℝ → U} {a b : ℝ}
    (hgeo : (upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne).IsPseudoGeodesicCurveOn γ (Ioo a b)) :
    (∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      2 * f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = C₁ ∧
      2 * f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = C₂) ∧
    (∃ c₀ : ℝ, ∀ s ∈ Ioo a b,
      f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2 +
        f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = c₀) := by
  obtain ⟨hu2, hel⟩ :=
    (upsilon2_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne).mp hgeo
  obtain ⟨C₁, hC₁⟩ := diagMetric_clairaut_const hf₁ hu2 2 0 fun s hs ↦ (hel s hs).1
  obtain ⟨C₂, hC₂⟩ := diagMetric_clairaut_const hf₂ hu2 2 1 fun s hs ↦ (hel s hs).2.1
  obtain ⟨c₀, hc₀⟩ := diagMetric_constant_lagrangian_of_geodesic U (upsilon2Weights f₁ f₂)
    (upsilon2Weights_contDiffOn U f₁ f₂ hf₁ hf₂) (upsilon2Weights_ne_zero U f₁ f₂ hf₁_ne hf₂_ne)
    hu2 hgeo
  refine ⟨⟨C₁, C₂, fun s hs ↦ ⟨hC₁ s hs, hC₂ s hs⟩⟩, c₀, fun s hs ↦ ?_⟩
  have hsum := hc₀ s hs; rw [Fin.sum_univ_three] at hsum
  simp only [upsilon2Weights_zero, upsilon2Weights_one, upsilon2Weights_two] at hsum; linarith

/-- **Angle form of forward Clairaut on Branch 1**. -/
theorem upsilon2_clairaut_forward_angles (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    {γ : ℝ → U} {a b c σ : ℝ} {φ₂ θ₂ : ℝ → ℝ}
    (hgeo : (upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hang : IsUpsilon2TimelikeAngles f₁ f₂ (fun r ↦ (γ r).1) c σ φ₂ θ₂ (Ioo a b)) :
    ∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      2 * f₁ ((γ s).1 2) * c * Real.cos (θ₂ s) * Real.sinh (φ₂ s) = C₁ ∧
      2 * f₂ ((γ s).1 2) * c * Real.sin (θ₂ s) * Real.sinh (φ₂ s) = C₂ := by
  obtain ⟨⟨C₁, C₂, hC⟩, _⟩ := upsilon2_clairaut_forward U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne hgeo
  refine ⟨C₁, C₂, fun s hs ↦ ?_⟩
  obtain ⟨hy, hz, _⟩ := hang.2 s hs; obtain ⟨hC₁, hC₂⟩ := hC s hs
  exact ⟨by linear_combination hC₁ - (2 * f₁ ((γ s).1 2)) * hy,
    by linear_combination hC₂ - (2 * f₂ ((γ s).1 2)) * hz⟩

/-- **Converse Clairaut theorem on Branch 1 of `Υ²`**. -/
theorem upsilon2_clairaut_converse (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0) {γ : ℝ → U} {a b c₀ C₁ C₂ : ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hspeed : ∀ s ∈ Ioo a b, f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2 +
        f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = c₀)
    (hC₁ : ∀ s ∈ Ioo a b, 2 * f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, 2 * f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = C₂)
    (hno_const : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c d, (γ s).1 2 = t₀) :
    (upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) := by
  refine diagMetric_isPseudoGeodesicCurveOn_of_constantSpeed_eulerLagrange U (upsilon2Weights f₁ f₂)
    (upsilon2Weights_contDiffOn U f₁ f₂ hf₁ hf₂) (upsilon2Weights_ne_zero U f₁ f₂ hf₁_ne hf₂_ne)
    hu2 c₀ ?_ 2 ?_ ?_
  · intro s hs; rw [Fin.sum_univ_three]
    simp only [upsilon2Weights_zero, upsilon2Weights_one, upsilon2Weights_two]
    linarith [hspeed s hs]
  · intro s hs k' hk'
    rw [upsilon2Weights_fderiv_sum hf₁ hf₂ (γ s) _ k']; simp only [hk', ↓reduceIte]; fin_cases k'
    · exact deriv_eq_zero_of_eq_const_on_Ioo hs fun r hr ↦
        by simpa [upsilon2Weights_zero] using hC₁ r hr
    · exact deriv_eq_zero_of_eq_const_on_Ioo hs fun r hr ↦
        by simpa [upsilon2Weights_one] using hC₂ r hr
    · exact absurd rfl hk'
  · exact (dense_deriv_ne_zero_iff_no_const_subinterval
      ((proj2_contDiff.of_le (by norm_num)).comp_contDiffOn (hu2.of_le (by norm_num)))).mpr
      hno_const

/-- **Angle form of converse Clairaut on Branch 1**. -/
theorem upsilon2_clairaut_converse_angles (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    {γ : ℝ → U} {a b c σ C₁ C₂ : ℝ} {φ₂ θ₂ : ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hang : IsUpsilon2TimelikeAngles f₁ f₂ (fun r ↦ (γ r).1) c σ φ₂ θ₂ (Ioo a b))
    (hC₁ : ∀ s ∈ Ioo a b, 2 * f₁ ((γ s).1 2) * c * Real.cos (θ₂ s) * Real.sinh (φ₂ s) = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, 2 * f₂ ((γ s).1 2) * c * Real.sin (θ₂ s) * Real.sinh (φ₂ s) = C₂)
    (hno_const : ∀ c' d' : ℝ, a ≤ c' → c' < d' → d' ≤ b →
      ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c' d', (γ s).1 2 = t₀) :
    (upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) := by
  refine upsilon2_clairaut_converse U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne hu2 (c₀ := -(c ^ 2))
    (C₁ := C₁) (C₂ := C₂) (fun s hs ↦ hang.lagrangian_eq hs) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    hno_const
  · obtain ⟨hy, _, _⟩ := hang.2 s hs; linear_combination hC₁ s hs + (2 * f₁ ((γ s).1 2)) * hy
  · obtain ⟨_, hz, _⟩ := hang.2 s hs; linear_combination hC₂ s hs + (2 * f₂ ((γ s).1 2)) * hz

/-- **Forward Clairaut theorem on Branch 2 of `Υ²`**. -/
theorem upsilon2Alt_clairaut_forward (U : Opens (Fin 3 → ℝ)) (f₃ f₄ : ℝ → ℝ)
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) {γ : ℝ → U} {a b : ℝ}
    (hgeo : (upsilon2AltMetric U f₃ f₄ hf₃ hf₄ hf₃_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b)) :
    (∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      -2 * f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = C₁ ∧
      -2 * f₃ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = C₂) ∧
    (∃ c₀ : ℝ, ∀ s ∈ Ioo a b,
      -(f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2) -
        f₃ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 +
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = c₀) := by
  obtain ⟨hu2, hel⟩ :=
    (upsilon2Alt_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₃ f₄ hf₃ hf₄ hf₃_ne hf₄_ne).mp hgeo
  obtain ⟨C₁, hC₁⟩ := diagMetric_clairaut_const hf₄ hu2 (-2) 0 fun s hs ↦ (hel s hs).1
  obtain ⟨C₂, hC₂⟩ := diagMetric_clairaut_const hf₃ hu2 (-2) 1 fun s hs ↦ (hel s hs).2.1
  obtain ⟨c₀, hc₀⟩ := diagMetric_constant_lagrangian_of_geodesic U (upsilon2AltWeights f₃ f₄)
    (upsilon2AltWeights_contDiffOn U f₃ f₄ hf₃ hf₄)
    (upsilon2AltWeights_ne_zero U f₃ f₄ hf₃_ne hf₄_ne) hu2 hgeo
  refine ⟨⟨C₁, C₂, fun s hs ↦ ⟨hC₁ s hs, hC₂ s hs⟩⟩, c₀, fun s hs ↦ ?_⟩
  have hsum := hc₀ s hs; rw [Fin.sum_univ_three] at hsum
  simp only [upsilon2AltWeights_zero, upsilon2AltWeights_one, upsilon2AltWeights_two] at hsum
  linarith

/-- **Angle form of forward Clairaut on Branch 2**. -/
theorem upsilon2Alt_clairaut_forward_angles (U : Opens (Fin 3 → ℝ)) (f₃ f₄ : ℝ → ℝ)
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    {γ : ℝ → U} {a b c : ℝ} {φ₂ θ₂ : ℝ → ℝ}
    (hgeo : (upsilon2AltMetric U f₃ f₄ hf₃ hf₄ hf₃_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hang : IsUpsilon2AltTimelikeAngles f₃ f₄ (fun r ↦ (γ r).1) c φ₂ θ₂ (Ioo a b)) :
    ∃ C₁ C₂ : ℝ, ∀ s ∈ Ioo a b,
      -2 * f₄ ((γ s).1 2) * c * Real.cos (θ₂ s) * Real.cosh (φ₂ s) = C₁ ∧
      -2 * f₃ ((γ s).1 2) * c * Real.sin (θ₂ s) * Real.cosh (φ₂ s) = C₂ := by
  obtain ⟨⟨C₁, C₂, hC⟩, _⟩ := upsilon2Alt_clairaut_forward U f₃ f₄ hf₃ hf₄ hf₃_ne hf₄_ne hgeo
  refine ⟨C₁, C₂, fun s hs ↦ ?_⟩
  obtain ⟨hy, hz, _⟩ := hang s hs; obtain ⟨hC₁, hC₂⟩ := hC s hs
  exact ⟨by linear_combination hC₁ - (-2 * f₄ ((γ s).1 2)) * hy,
    by linear_combination hC₂ - (-2 * f₃ ((γ s).1 2)) * hz⟩

/-- **Converse Clairaut theorem on Branch 2 of `Υ²`**. -/
theorem upsilon2Alt_clairaut_converse (U : Opens (Fin 3 → ℝ)) (f₃ f₄ : ℝ → ℝ)
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0) {γ : ℝ → U} {a b c₀ C₁ C₂ : ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hspeed : ∀ s ∈ Ioo a b, -(f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2) -
        f₃ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 +
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = c₀)
    (hC₁ : ∀ s ∈ Ioo a b, -2 * f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, -2 * f₃ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = C₂)
    (hno_const : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c d, (γ s).1 2 = t₀) :
    (upsilon2AltMetric U f₃ f₄ hf₃ hf₄ hf₃_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) := by
  refine diagMetric_isPseudoGeodesicCurveOn_of_constantSpeed_eulerLagrange U
    (upsilon2AltWeights f₃ f₄) (upsilon2AltWeights_contDiffOn U f₃ f₄ hf₃ hf₄)
    (upsilon2AltWeights_ne_zero U f₃ f₄ hf₃_ne hf₄_ne) hu2 c₀ ?_ 2 ?_ ?_
  · intro s hs; rw [Fin.sum_univ_three]
    simp only [upsilon2AltWeights_zero, upsilon2AltWeights_one, upsilon2AltWeights_two]
    linarith [hspeed s hs]
  · intro s hs k' hk'
    rw [upsilon2AltWeights_fderiv_sum hf₃ hf₄ (γ s) _ k']; simp only [hk', ↓reduceIte]; fin_cases k'
    · exact deriv_eq_zero_of_eq_const_on_Ioo hs fun r hr ↦ by
        simpa [upsilon2AltWeights_zero, mul_neg, neg_mul] using hC₁ r hr
    · exact deriv_eq_zero_of_eq_const_on_Ioo hs fun r hr ↦ by
        simpa [upsilon2AltWeights_one, mul_neg, neg_mul] using hC₂ r hr
    · exact absurd rfl hk'
  · exact (dense_deriv_ne_zero_iff_no_const_subinterval
      ((proj2_contDiff.of_le (by norm_num)).comp_contDiffOn (hu2.of_le (by norm_num)))).mpr
      hno_const

/-- **Angle form of converse Clairaut on Branch 2**. -/
theorem upsilon2Alt_clairaut_converse_angles (U : Opens (Fin 3 → ℝ)) (f₃ f₄ : ℝ → ℝ)
    (hf₃ : ContDiffOn ℝ ∞ f₃ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₃_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₃ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    {γ : ℝ → U} {a b c C₁ C₂ : ℝ} {φ₂ θ₂ : ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo a b))
    (hang : IsUpsilon2AltTimelikeAngles f₃ f₄ (fun r ↦ (γ r).1) c φ₂ θ₂ (Ioo a b))
    (hC₁ : ∀ s ∈ Ioo a b, -2 * f₄ ((γ s).1 2) * c * Real.cos (θ₂ s) * Real.cosh (φ₂ s) = C₁)
    (hC₂ : ∀ s ∈ Ioo a b, -2 * f₃ ((γ s).1 2) * c * Real.sin (θ₂ s) * Real.cosh (φ₂ s) = C₂)
    (hno_const : ∀ c' d' : ℝ, a ≤ c' → c' < d' → d' ≤ b →
      ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c' d', (γ s).1 2 = t₀) :
    (upsilon2AltMetric U f₃ f₄ hf₃ hf₄ hf₃_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) := by
  refine upsilon2Alt_clairaut_converse U f₃ f₄ hf₃ hf₄ hf₃_ne hf₄_ne hu2 (c₀ := -(c ^ 2))
    (C₁ := C₁) (C₂ := C₂) (fun s hs ↦ hang.lagrangian_eq hs) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    hno_const
  · obtain ⟨hy, _, _⟩ := hang s hs; linear_combination hC₁ s hs + (-2 * f₄ ((γ s).1 2)) * hy
  · obtain ⟨_, hz, _⟩ := hang s hs; linear_combination hC₂ s hs + (-2 * f₃ ((γ s).1 2)) * hz

end ClairautTheorems

/-! ### 5. General Geodesic Equations, Witness, and Section 3.2 Errata -/

section ErrataAndWitness

private def upsilon2WitnessU : Opens (Fin 3 → ℝ) :=
  ⟨{p : Fin 3 → ℝ | 0 < p 2}, isOpen_lt continuous_const (continuous_apply 2)⟩
private lemma upsilon2Witness_hf₁_ne : ∀ p ∈ (upsilon2WitnessU : Set (Fin 3 → ℝ)), id (p 2) ≠ 0 :=
  fun _ (hp : 0 < _) ↦ hp.ne'
private lemma upsilon2Witness_hf₂_ne : ∀ p ∈ (upsilon2WitnessU : Set (Fin 3 → ℝ)), (1 : ℝ) ≠ 0 :=
  fun _ _ ↦ one_ne_zero
private lemma upsilon2Witness_unit : ∀ p ∈ (upsilon2WitnessU : Set (Fin 3 → ℝ)),
    deriv id (p 2) ^ 2 + deriv (fun _ : ℝ ↦ (1 : ℝ)) (p 2) ^ 2 = 1 := fun _ _ ↦ by simp

private def upsilon2WitnessCurve (s : ℝ) : upsilon2WitnessU :=
  ⟨![(1 / 2) * Real.log ((s - 1) / (s + 1)), s / 2, if 1 < s then Real.sqrt (s ^ 2 - 1) else 1],
    by change 0 < if 1 < s then Real.sqrt (s ^ 2 - 1) else 1
       split_ifs with h <;> [exact Real.sqrt_pos.mpr (by nlinarith); exact one_pos]⟩

private lemma upsilon2Witness_t_eq {s : ℝ} (hs : s ∈ Ioo 1 2) :
    (upsilon2WitnessCurve s).1 2 = Real.sqrt (s ^ 2 - 1) := by
  change (if 1 < s then Real.sqrt (s ^ 2 - 1) else 1) = _
  split_ifs with h <;> [rfl; exact absurd hs.1 h]

private lemma upsilon2Witness_contDiffOn :
    ContDiffOn ℝ 2 (fun s ↦ (upsilon2WitnessCurve s).1) (Ioo 1 2) := by
  have hcd_inf : ContDiffOn ℝ ∞
      (fun s : ℝ ↦ ![(1 / 2) * Real.log ((s - 1) / (s + 1)), s / 2, Real.sqrt (s ^ 2 - 1)])
      (Ioo 1 2) := by
    refine contDiffOn_pi.mpr fun i ↦ ?_; fin_cases i
    · exact contDiffOn_const.mul (ContDiffOn.log ((contDiffOn_id.sub contDiffOn_const).div
        (contDiffOn_id.add contDiffOn_const) fun s hs ↦ by linarith [hs.1]) fun s hs ↦
          div_ne_zero (by linarith [hs.1]) (by linarith [hs.1]))
    · exact contDiffOn_id.div_const 2
    · exact ((contDiffOn_id.pow 2).sub contDiffOn_const).sqrt fun s hs ↦ by
        simp only [id_eq]; nlinarith [hs.1]
  refine (hcd_inf.of_le (by simp)).congr fun s hs ↦ ?_
  ext i; fin_cases i <;> [rfl; rfl; exact upsilon2Witness_t_eq hs]

private lemma upsilon2Witness_derivs {s : ℝ} (hs : s ∈ Ioo 1 2) :
    deriv (fun r ↦ (upsilon2WitnessCurve r).1 0) s = 1 / (s ^ 2 - 1) ∧
    deriv (fun r ↦ (upsilon2WitnessCurve r).1 1) s = 1 / 2 ∧
    deriv (fun r ↦ (upsilon2WitnessCurve r).1 2) s = s / Real.sqrt (s ^ 2 - 1) := by
  have hy_d : HasDerivAt (fun r ↦ (1 / 2) * Real.log ((r - 1) / (r + 1))) (1 / (s ^ 2 - 1)) s := by
    have hq : HasDerivAt (fun r ↦ (r - 1) / (r + 1)) (2 / (s + 1) ^ 2) s := by
      convert ((hasDerivAt_id' s).sub_const 1).div ((hasDerivAt_id' s).add_const 1)
        (by linarith [hs.1]) using 1; field_simp [show s + 1 ≠ 0 by linarith [hs.1]]; ring
    convert (hq.log (div_ne_zero (by linarith [hs.1]) (by linarith [hs.1]))).const_mul (1 / 2 : ℝ)
      using 1
    have hsm : (s - 1) * (s + 1) ≠ 0 := mul_ne_zero (by linarith [hs.1]) (by linarith [hs.1])
    have hs2 : s ^ 2 - 1 ≠ 0 := fun h ↦ hsm (by linarith)
    field_simp [show s - 1 ≠ 0 by linarith [hs.1], show s + 1 ≠ 0 by linarith [hs.1], hs2]; ring
  have ht_ev : (fun r ↦ (upsilon2WitnessCurve r).1 2) =ᶠ[𝓝 s] fun r ↦ Real.sqrt (r ^ 2 - 1) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun _ hr ↦ upsilon2Witness_t_eq hr
  have ht_d : HasDerivAt (fun r ↦ Real.sqrt (r ^ 2 - 1)) (s / Real.sqrt (s ^ 2 - 1)) s := by
    convert ((hasDerivAt_pow 2 s).sub_const 1).sqrt (by nlinarith [hs.1]) using 1
    field_simp [(Real.sqrt_pos.mpr (by nlinarith [hs.1])).ne']; ring
  exact ⟨hy_d.deriv, ((hasDerivAt_id' s).div_const 2).deriv, ht_ev.deriv_eq.trans ht_d.deriv⟩

private lemma upsilon2Witness_deriv_vec {s : ℝ} (hs : s ∈ Ioo 1 2) :
    deriv (fun r ↦ (upsilon2WitnessCurve r).1) s =
      ![1 / (s ^ 2 - 1), 1 / 2, s / Real.sqrt (s ^ 2 - 1)] := by
  have hda := (upsilon2Witness_contDiffOn.differentiableOn (by norm_num) s hs).differentiableAt
    (isOpen_Ioo.mem_nhds hs)
  obtain ⟨hy, hz, ht⟩ := upsilon2Witness_derivs hs
  ext i
  have hi := (hasDerivAt_pi.mp hda.hasDerivAt i).deriv
  fin_cases i <;> [exact hi.symm.trans hy; exact hi.symm.trans hz; exact hi.symm.trans ht]

private lemma upsilon2Witness_isGeodesic :
    (upsilon2Metric upsilon2WitnessU id (fun _ ↦ 1) contDiffOn_id contDiffOn_const
      upsilon2Witness_hf₁_ne upsilon2Witness_hf₂_ne).IsPseudoGeodesicCurveOn
        upsilon2WitnessCurve (Ioo 1 2) := by
  refine upsilon2_clairaut_converse upsilon2WitnessU id (fun _ ↦ 1) contDiffOn_id
    contDiffOn_const upsilon2Witness_hf₁_ne upsilon2Witness_hf₂_ne
    upsilon2Witness_contDiffOn (c₀ := -(3 / 4)) (C₁ := 2) (C₂ := 1) ?_ ?_ ?_ ?_
  · intro s hs; obtain ⟨hy, hz, ht⟩ := upsilon2Witness_derivs hs
    have hsub : 0 < s ^ 2 - 1 := by nlinarith [hs.1]
    rw [upsilon2Witness_t_eq hs, hy, hz, ht]
    simp only [id_eq, one_pow, one_mul, div_pow, Real.sq_sqrt hsub.le]; field_simp [hsub.ne']; ring
  · intro s hs; obtain ⟨hy, _, _⟩ := upsilon2Witness_derivs hs
    have hsub : 0 < s ^ 2 - 1 := by nlinarith [hs.1]
    rw [upsilon2Witness_t_eq hs, hy]; simp only [id_eq, Real.sq_sqrt hsub.le]; field_simp [hsub.ne']
  · intro s hs; rw [(upsilon2Witness_derivs hs).2.1]; norm_num
  · intro c d hc hcd hd ⟨t₀, hconst⟩
    have hm12 : (c + d) / 2 ∈ Ioo 1 2 := ⟨by linarith, by linarith⟩
    have hd0 := deriv_eq_zero_of_eq_const_on_Ioo
      (⟨by linarith, by linarith⟩ : (c + d) / 2 ∈ Ioo c d) hconst
    have hdpos : 0 < deriv (fun r ↦ (upsilon2WitnessCurve r).1 2) ((c + d) / 2) := by
      rw [(upsilon2Witness_derivs hm12).2.2]
      exact div_pos (by linarith [hm12.1]) (Real.sqrt_pos.mpr (by nlinarith [hm12.1]))
    linarith

/-- Erratum counterexample: the past-directed unit timelike vector `(0, 0, -1)` satisfies
`L = -1`, yet `Real.cosh φ₂ ≠ -1` for every real angle `φ₂`. -/
theorem upsilon2_eq_3_13_past_directed_erratum :
    let v₀ : ℝ := 0; let v₁ : ℝ := 0; let v₂ : ℝ := -1
    v₀ ^ 2 + v₁ ^ 2 - v₂ ^ 2 = -1 ∧ ∀ φ₂ : ℝ, Real.cosh φ₂ ≠ v₂ :=
  ⟨by norm_num, fun φ₂ h ↦ by linarith [Real.one_le_cosh φ₂]⟩

/-- Erratum counterexample: on a strictly timelike geodesic over `f₁(t) = t`, `f₂(t) = 1`
(`f₁'² + f₂'² = 1`), `d/ds (2 ṫ) = 2 f₁' f₁ ẏ² + 2 f₂' f₂ ż²` fails at `s = 3 / 2`, whereas the
`-2 ṫ` Euler--Lagrange equation holds throughout `(1, 2)`. -/
theorem upsilon2_el_sign_erratum :
    ∃ (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
      (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
      (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0) (γ : ℝ → U),
      (∀ p ∈ (U : Set (Fin 3 → ℝ)), deriv f₁ (p 2) ^ 2 + deriv f₂ (p 2) ^ 2 = 1) ∧
      (upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne).IsPseudoGeodesicCurveOn γ (Ioo 1 2) ∧
      (∀ s ∈ Ioo (1 : ℝ) 2, deriv (fun r ↦ (γ r).1) s ≠ 0 ∧
        upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne (γ s)
          (deriv (fun r ↦ (γ r).1) s) (deriv (fun r ↦ (γ r).1) s) < 0) ∧
      (∀ s ∈ Ioo 1 2, deriv (fun r ↦ -2 * deriv (fun q ↦ (γ q).1 2) r) s =
        2 * deriv f₁ ((γ s).1 2) * f₁ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 +
          2 * deriv f₂ ((γ s).1 2) * f₂ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2) ∧
      (3 / 2 : ℝ) ∈ Ioo 1 2 ∧
      deriv (fun r ↦ 2 * deriv (fun q ↦ (γ q).1 2) r) (3 / 2) ≠
        2 * deriv f₁ ((γ (3 / 2)).1 2) * f₁ ((γ (3 / 2)).1 2) *
          deriv (fun q ↦ (γ q).1 0) (3 / 2) ^ 2 +
          2 * deriv f₂ ((γ (3 / 2)).1 2) * f₂ ((γ (3 / 2)).1 2) *
          deriv (fun q ↦ (γ q).1 1) (3 / 2) ^ 2 := by
  have hel := (upsilon2_isPseudoGeodesicCurveOn_iff_eulerLagrange upsilon2WitnessU id (fun _ ↦ 1)
    contDiffOn_id contDiffOn_const upsilon2Witness_hf₁_ne upsilon2Witness_hf₂_ne).mp
    upsilon2Witness_isGeodesic
  have hs0 : (3 / 2 : ℝ) ∈ Ioo 1 2 := ⟨by norm_num, by norm_num⟩
  refine ⟨upsilon2WitnessU, id, fun _ ↦ 1, contDiffOn_id, contDiffOn_const, upsilon2Witness_hf₁_ne,
    upsilon2Witness_hf₂_ne, upsilon2WitnessCurve, upsilon2Witness_unit, upsilon2Witness_isGeodesic,
    fun s hs ↦ ?_, fun s hs ↦ (hel.2 s hs).2.2, hs0, ?_⟩
  · have hdv := upsilon2Witness_deriv_vec hs
    have hsub : 0 < s ^ 2 - 1 := by nlinarith [hs.1]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h1 := congrFun h0 1; rw [hdv] at h1; norm_num at h1
    · let vT : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (upsilon2WitnessCurve s) :=
        deriv (fun r ↦ (upsilon2WitnessCurve r).1) s
      change upsilon2Metric upsilon2WitnessU id (fun _ ↦ 1) contDiffOn_id contDiffOn_const
        upsilon2Witness_hf₁_ne upsilon2Witness_hf₂_ne (upsilon2WitnessCurve s) vT vT < 0
      rw [upsilon2Metric_apply]
      have hv0 : (vT : Fin 3 → ℝ) 0 = 1 / (s ^ 2 - 1) := by
        change deriv (fun r ↦ (upsilon2WitnessCurve r).1) s 0 = _; rw [hdv]; rfl
      have hv1 : (vT : Fin 3 → ℝ) 1 = 1 / 2 := by
        change deriv (fun r ↦ (upsilon2WitnessCurve r).1) s 1 = _; rw [hdv]; rfl
      have hv2 : (vT : Fin 3 → ℝ) 2 = s / Real.sqrt (s ^ 2 - 1) := by
        change deriv (fun r ↦ (upsilon2WitnessCurve r).1) s 2 = _; rw [hdv]; rfl
      rw [hv0, hv1, hv2, upsilon2Witness_t_eq hs]
      simp only [id_eq, one_pow, one_mul]
      have hsq : Real.sqrt (s ^ 2 - 1) ^ 2 = s ^ 2 - 1 := Real.sq_sqrt hsub.le
      have hcalc : Real.sqrt (s ^ 2 - 1) ^ 2 * (1 / (s ^ 2 - 1)) * (1 / (s ^ 2 - 1)) +
          (1 / 2 : ℝ) * (1 / 2) - s / Real.sqrt (s ^ 2 - 1) * (s / Real.sqrt (s ^ 2 - 1)) =
          -(3 / 4 : ℝ) := by
        rw [hsq]; field_simp [hsub.ne', (Real.sqrt_pos.mpr hsub).ne']; nlinarith [hsq]
      linarith
  · rw [show (fun r ↦ 2 * deriv (fun q ↦ (upsilon2WitnessCurve q).1 2) r) =
        fun r ↦ -(-2 * deriv (fun q ↦ (upsilon2WitnessCurve q).1 2) r) from funext fun _ ↦ by ring,
      deriv.fun_neg, (hel.2 (3 / 2) hs0).2.2]
    have hrhs_pos : 0 < 2 * deriv id ((upsilon2WitnessCurve (3 / 2)).1 2) *
        id ((upsilon2WitnessCurve (3 / 2)).1 2) *
          deriv (fun q ↦ (upsilon2WitnessCurve q).1 0) (3 / 2) ^ 2 +
        2 * deriv (fun _ : ℝ ↦ (1 : ℝ)) ((upsilon2WitnessCurve (3 / 2)).1 2) * 1 *
          deriv (fun q ↦ (upsilon2WitnessCurve q).1 1) (3 / 2) ^ 2 := by
      have ht : 0 < (upsilon2WitnessCurve (3 / 2)).1 2 := (upsilon2WitnessCurve (3 / 2)).2
      rw [(upsilon2Witness_derivs hs0).1, deriv_id', deriv_const _ _]
      simp only [id_eq, mul_zero, zero_mul, add_zero]; positivity
    linarith

/-- Erratum counterexample: converse Clairaut fails without the constant-speed hypothesis even for
a smooth regular strictly timelike curve (`s ↦ (0, 0, s² + 1)` on `(0, 1)` over `f₁(t) = t`,
`f₂(t) = 1`). -/
theorem upsilon2_converse_false_without_constantSpeed :
    ∃ (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
      (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
      (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0) (γ : ℝ → U),
      (∀ p ∈ (U : Set (Fin 3 → ℝ)), deriv f₁ (p 2) ^ 2 + deriv f₂ (p 2) ^ 2 = 1) ∧
      ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo 0 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, deriv (fun r ↦ (γ r).1) s ≠ 0 ∧
        upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne (γ s)
          (deriv (fun r ↦ (γ r).1) s) (deriv (fun r ↦ (γ r).1) s) < 0) ∧
      (∀ s ∈ Ioo 0 1, 2 * f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = 0 ∧
        2 * f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = 0) ∧
      (∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 → ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c d, (γ s).1 2 = t₀) ∧
      ¬ (upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne).IsPseudoGeodesicCurveOn γ (Ioo 0 1) := by
  let γ : ℝ → upsilon2WitnessU := fun s ↦ ⟨![0, 0, s ^ 2 + 1], by change 0 < s ^ 2 + 1; positivity⟩
  have hinf : ContDiff ℝ ∞ (fun s : ℝ ↦ (γ s).1) := contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> [exact contDiff_const; exact contDiff_const;
      exact (contDiff_id.pow 2).add contDiff_const]
  have hdy : ∀ s, deriv (fun r ↦ (γ r).1 0) s = 0 := fun s ↦ deriv_const s (0 : ℝ)
  have hdz : ∀ s, deriv (fun r ↦ (γ r).1 1) s = 0 := fun s ↦ deriv_const s (0 : ℝ)
  have hdt : ∀ s, deriv (fun r ↦ (γ r).1 2) s = 2 * s := fun s ↦ by
    change deriv (fun r : ℝ ↦ r ^ 2 + 1) s = 2 * s; simp
  have hdγ : ∀ s : ℝ, deriv (fun r ↦ (γ r).1) s = ![0, 0, 2 * s] := fun s ↦ by
    have hda := (hinf.differentiable (by simp)).differentiableAt (x := s)
    ext i
    have hi := (hasDerivAt_pi.mp hda.hasDerivAt i).deriv
    fin_cases i <;> [exact hi.symm.trans (hdy s); exact hi.symm.trans (hdz s);
      exact hi.symm.trans (hdt s)]
  refine ⟨upsilon2WitnessU, id, fun _ ↦ 1, contDiffOn_id, contDiffOn_const, upsilon2Witness_hf₁_ne,
    upsilon2Witness_hf₂_ne, γ, upsilon2Witness_unit, (hinf.of_le (by simp)).contDiffOn,
    fun s hs ↦ ?_, fun s _ ↦ by simp [hdy, hdz], fun c d hc hcd' _ ⟨t₀, hconst⟩ ↦ ?_,
    fun hgeo ↦ ?_⟩
  · refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h2 := congrFun h0 2; rw [hdγ] at h2; simp only [Matrix.cons_val, Pi.zero_apply] at h2
      linarith [hs.1]
    · let vT : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (γ s) := deriv (fun r ↦ (γ r).1) s
      change upsilon2Metric upsilon2WitnessU id (fun _ ↦ 1) contDiffOn_id contDiffOn_const
        upsilon2Witness_hf₁_ne upsilon2Witness_hf₂_ne (γ s) vT vT < 0
      rw [upsilon2Metric_apply]
      have hv0 : (vT : Fin 3 → ℝ) 0 = 0 := by
        change deriv (fun r ↦ (γ r).1) s 0 = 0; rw [hdγ]; rfl
      have hv1 : (vT : Fin 3 → ℝ) 1 = 0 := by
        change deriv (fun r ↦ (γ r).1) s 1 = 0; rw [hdγ]; rfl
      have hv2 : (vT : Fin 3 → ℝ) 2 = 2 * s := by
        change deriv (fun r ↦ (γ r).1) s 2 = 2 * s; rw [hdγ]; rfl
      rw [hv0, hv1, hv2]
      nlinarith [hs.1]
  · have hd0 := deriv_eq_zero_of_eq_const_on_Ioo
      (⟨by linarith, by linarith⟩ : (c + d) / 2 ∈ Ioo c d) hconst
    rw [hdt] at hd0; linarith
  · have ht_el := (((upsilon2_isPseudoGeodesicCurveOn_iff_eulerLagrange upsilon2WitnessU id
      (fun _ ↦ 1) contDiffOn_id contDiffOn_const upsilon2Witness_hf₁_ne
      upsilon2Witness_hf₂_ne).mp hgeo).2 (1 / 2) ⟨by norm_num, by norm_num⟩).2.2
    have hlhs : deriv (fun r ↦ -2 * deriv (fun q ↦ (γ q).1 2) r) (1 / 2) = -4 := by
      rw [show (fun r ↦ -2 * deriv (fun q ↦ (γ q).1 2) r) = fun r ↦ -4 * r from
        funext fun r ↦ by rw [hdt]; ring]; simp
    rw [hlhs, hdy, hdz] at ht_el; norm_num at ht_el

/-- **Non-vacuity witness for `Υ²`**: on `U = {p | 0 < p 2}` with `f₁(t) = t, f₂(t) = 1`,
`upsilon2Metric` equals the pullback of `e24Inner`, `upsilon2Frame` is pseudo-orthonormal
(`![1, 1, -1, -1]`), and `upsilon2WitnessCurve` is a future-directed timelike geodesic (`L = -3/4`,
`c = √3 / 2`, `σ = 1`) with `C₁ = 2` and `C₂ = 1`. -/
theorem exists_upsilon2_timelike_geodesic_witness :
    ∃ (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
      (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
      (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
      (γ : ℝ → U) (σ : ℝ) (φ₂ θ₂ : ℝ → ℝ),
      (∀ p ∈ (U : Set (Fin 3 → ℝ)), deriv f₁ (p 2) ^ 2 + deriv f₂ (p 2) ^ 2 = 1) ∧
      (∀ (p : U) (u v : Fin 3 → ℝ), upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne p u v =
          e24Inner (fderiv ℝ (upsilon2Map f₁ f₂) p.1 u) (fderiv ℝ (upsilon2Map f₁ f₂) p.1 v)) ∧
      (∀ p ∈ (U : Set (Fin 3 → ℝ)),
        PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign ![1, 1, -1, -1] (upsilon2Frame f₁ f₂ p)) ∧
      (upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne).IsPseudoGeodesicCurveOn γ (Ioo 1 2) ∧
      σ = 1 ∧
      IsUpsilon2TimelikeAngles f₁ f₂ (fun s ↦ (γ s).1) (Real.sqrt 3 / 2) σ φ₂ θ₂ (Ioo 1 2) ∧
      (∀ s ∈ Ioo 1 2,
        2 * f₁ ((γ s).1 2) * (Real.sqrt 3 / 2) * Real.cos (θ₂ s) * Real.sinh (φ₂ s) = 2 ∧
        2 * f₂ ((γ s).1 2) * (Real.sqrt 3 / 2) * Real.sin (θ₂ s) * Real.sinh (φ₂ s) = 1) := by
  have hL : ∀ s ∈ Ioo 1 2, id ((upsilon2WitnessCurve s).1 2) ^ 2 *
        deriv (fun r ↦ (upsilon2WitnessCurve r).1 0) s ^ 2 +
      (fun _ : ℝ ↦ (1 : ℝ)) ((upsilon2WitnessCurve s).1 2) ^ 2 *
        deriv (fun r ↦ (upsilon2WitnessCurve r).1 1) s ^ 2 -
      deriv (fun r ↦ (upsilon2WitnessCurve r).1 2) s ^ 2 = -((Real.sqrt 3 / 2) ^ 2) := by
    intro s hs; obtain ⟨hy, hz, ht⟩ := upsilon2Witness_derivs hs
    have hsub : 0 < s ^ 2 - 1 := by nlinarith [hs.1]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [upsilon2Witness_t_eq hs, hy, hz, ht]
    simp only [id_eq, one_pow, one_mul, div_pow, Real.sq_sqrt hsub.le, hsq3]
    field_simp [hsub.ne']; ring
  obtain ⟨φ₂, θ₂, hang⟩ := exists_upsilon2TimelikeAngles_on_pos (f₁ := id) (f₂ := fun _ ↦ 1)
    (by positivity) hL fun s hs ↦ by
      rw [(upsilon2Witness_derivs hs).2.2]
      exact div_pos (by linarith [hs.1]) (Real.sqrt_pos.mpr (by nlinarith [hs.1]))
  refine ⟨upsilon2WitnessU, id, fun _ ↦ 1, contDiffOn_id, contDiffOn_const,
    upsilon2Witness_hf₁_ne, upsilon2Witness_hf₂_ne, upsilon2WitnessCurve, 1, φ₂, θ₂,
    upsilon2Witness_unit,
    upsilon2Metric_eq_pullback upsilon2WitnessU id (fun _ ↦ 1) contDiffOn_id contDiffOn_const
      upsilon2Witness_hf₁_ne upsilon2Witness_hf₂_ne upsilon2Witness_unit,
    fun p hp ↦ isPseudoOrthonormalFrame_upsilon2Frame differentiableAt_id
      (differentiableAt_const _) (upsilon2Witness_hf₁_ne p hp) (upsilon2Witness_hf₂_ne p hp)
      (upsilon2Witness_unit p hp),
    upsilon2Witness_isGeodesic, rfl, hang, fun s hs ↦ ?_⟩
  obtain ⟨hy, hz, _⟩ := hang.2 s hs; obtain ⟨hy_d, hz_d, _⟩ := upsilon2Witness_derivs hs
  have hsub : 0 < s ^ 2 - 1 := by nlinarith [hs.1]
  have hC₁ : 2 * id ((upsilon2WitnessCurve s).1 2) ^ 2 *
      deriv (fun r ↦ (upsilon2WitnessCurve r).1 0) s = 2 := by
    rw [upsilon2Witness_t_eq hs, hy_d]
    simp only [id_eq, Real.sq_sqrt hsub.le]; field_simp [hsub.ne']
  have hC₂ : 2 * (1 : ℝ) ^ 2 * deriv (fun r ↦ (upsilon2WitnessCurve r).1 1) s = 1 := by
    rw [hz_d]; norm_num
  exact ⟨by linear_combination hC₁ - 2 * id ((upsilon2WitnessCurve s).1 2) * hy,
    by linear_combination hC₂ - 2 * (1 : ℝ) * hz⟩

end ErrataAndWitness

end Papers.arxiv_2108_00224
