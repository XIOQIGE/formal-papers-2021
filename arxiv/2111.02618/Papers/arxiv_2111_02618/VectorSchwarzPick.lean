module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Bojana Purtić, and Miodrag
   Mateljević, "Schwarz-Pick Lemma for Harmonic and Hyperbolic Harmonic Functions",
   arXiv:2111.02618 (v1), https://arxiv.org/abs/2111.02618. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperbolicHarmonic.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2111_02618.SchwarzPickInequalities

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Vector-Valued Schwarz–Pick Inequalities for Harmonic and Hyperbolic Harmonic Maps

Schwarz–Pick differential and modulus-gradient estimates for vector-valued Euclidean harmonic and
hyperbolic harmonic maps $h : \mathbb{B}^n \to \mathbb{B}^m$ ($n \ge 3$):

1. **Operator-norm differential bounds**:
   * `opNorm_fderiv_le_half_dim_div_one_sub_norm_of_harmonicOnNhd`: for harmonic
     $h : \mathbb{B}^n \to \mathbb{B}^m$,
     $\|Dh(x)\| \le \frac{n}{2} \frac{1}{1 - \|x\|}$ on $\mathbb{B}^n$ (and strictly so for
     $n \ge 4$).
   * `opNorm_fderiv_le_dim_sub_one_div_one_sub_norm_sq_of_isHyperbolicHarmonic`: for hyperbolic
     harmonic $h : \mathbb{B}^n \to \mathbb{B}^m$,
     $\|Dh(x)\| \le (n - 1) \frac{1}{1 - \|x\|^2}$ on $\mathbb{B}^n$ (and strictly so for
     $n \ge 4$).
2. **Modulus-gradient Schwarz–Pick bounds**:
   * `modulusGradNorm`: the directional upper-limit gradient norm
     $|\nabla |h|(x)| = \sup_{\|\beta\| = 1} \lim_{t \to 0^+} \frac{||h(x + t\beta)| - |h(x)||}{t}$,
     together with its identification with $\|\nabla(|h|)(x)\|$ whenever $h(x) \ne 0$
     (`modulusGradNorm_eq_norm_gradient_norm_of_ne_zero`) and with $\|Dh(x)\|$ whenever $h(x) = 0$
     (`modulusGradNorm_eq_opNorm_fderiv_of_eq_zero`).
   * `modulusGradNorm_le_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd` and
     `modulusGradNorm_lt_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd`: for harmonic
     $h : \mathbb{B}^n \to \mathbb{B}^m$,
     $|\nabla |h|(x)| \le \frac{n}{2} \frac{1 - \|h(x)\|^2}{1 - \|x\|}$ on $\mathbb{B}^n$, with
     strict inequality for $n \ge 4$.
   * `modulusGradNorm_le_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic` and
     `modulusGradNorm_lt_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic`: for
     hyperbolic harmonic $h : \mathbb{B}^n \to \mathbb{B}^m$,
     $|\nabla |h|(x)| \le (n - 1) \frac{1 - \|h(x)\|^2}{1 - \|x\|^2}$ on $\mathbb{B}^n$, with
     strict inequality for $n \ge 4$.

## Main declarations

* `modulusGradNorm`, `modulusGradNorm_def`, `opNorm_eq_sSup_sphere`,
  `opNorm_fderiv_eq_sSup_sphere`,
  `modulusGradNorm_eq_norm_gradient_norm_of_ne_zero`, `modulusGradNorm_eq_opNorm_fderiv_of_eq_zero`.
* `opNorm_fderiv_le_half_dim_div_one_sub_norm_of_harmonicOnNhd`,
  `opNorm_fderiv_lt_half_dim_div_one_sub_norm_of_harmonicOnNhd`,
  `opNorm_fderiv_le_dim_sub_one_div_one_sub_norm_sq_of_isHyperbolicHarmonic`,
  `opNorm_fderiv_lt_dim_sub_one_div_one_sub_norm_sq_of_isHyperbolicHarmonic`.
* `modulusGradNorm_le_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd`,
  `modulusGradNorm_lt_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd`,
  `modulusGradNorm_le_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic`,
  `modulusGradNorm_lt_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic`.

## Source correspondence

* `main.tex` (`arXiv:2111.02618v1`):
  - Section 2, Theorem `\label{thm:Dhh}` (lines 523–536) and Section 3 (lines 830–836):
    `opNorm_eq_sSup_sphere`, `opNorm_fderiv_eq_sSup_sphere`,
    `opNorm_fderiv_le_half_dim_div_one_sub_norm_of_harmonicOnNhd`,
    `opNorm_fderiv_lt_half_dim_div_one_sub_norm_of_harmonicOnNhd`,
    `opNorm_fderiv_le_dim_sub_one_div_one_sub_norm_sq_of_isHyperbolicHarmonic`,
    `opNorm_fderiv_lt_dim_sub_one_div_one_sub_norm_sq_of_isHyperbolicHarmonic`.
  - Section 2, Theorem `\label{thm:hh}` (lines 540–564) and Section 3 (lines 837–847):
    `modulusGradNorm`, `modulusGradNorm_def`,
    `modulusGradNorm_eq_norm_gradient_norm_of_ne_zero`,
    `modulusGradNorm_eq_opNorm_fderiv_of_eq_zero`,
    `modulusGradNorm_le_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd`,
    `modulusGradNorm_lt_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd`,
    `modulusGradNorm_le_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic`,
    `modulusGradNorm_lt_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2111_02618

open Filter InnerProductSpace Metric Set
open scoped RealInnerProductSpace Topology

/-! ### Section 1: Directional Modulus-Gradient Norm and Operator Norm Characterization -/

/-- Directional upper-limit gradient norm of the modulus `‖h‖`:
`|\nabla |h|(x)| = \sup_{\|\beta\| = 1} \lim_{t \to 0^+} |‖h(x + t • \beta)‖ - ‖h(x)‖| / t`. -/
@[expose] def modulusGradNorm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (h : E → F) (x : E) : ℝ :=
  sSup {r : ℝ | ∃ β ∈ sphere (0 : E) 1,
    r = limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ ↦ |‖h (x + t • β)‖ - ‖h x‖| / t}

/-- Explicit defining formula for `modulusGradNorm`. -/
theorem modulusGradNorm_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (h : E → F) (x : E) :
    modulusGradNorm h x =
      sSup {r : ℝ | ∃ β ∈ sphere (0 : E) 1,
        r = limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ ↦ |‖h (x + t • β)‖ - ‖h x‖| / t} := rfl

/-- Characterization of the operator norm `‖L‖` on a nontrivial normed space as the supremum of
`‖L v‖` over the unit sphere `sphere 0 1`. -/
theorem opNorm_eq_sSup_sphere {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ‖L‖ = sSup {r : ℝ | ∃ v ∈ sphere (0 : E) 1, r = ‖L v‖} := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let u₀ : E := ‖v₀‖⁻¹ • v₀
  have hu₀ : u₀ ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hne : {r : ℝ | ∃ v ∈ sphere (0 : E) 1, r = ‖L v‖}.Nonempty := ⟨‖L u₀‖, u₀, hu₀, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ v ∈ sphere (0 : E) 1, r = ‖L v‖} := by
    refine ⟨‖L‖, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    simpa [mem_sphere_zero_iff_norm.mp hv] using L.le_opNorm v
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound L
      (le_csSup_of_le hbdd ⟨u₀, hu₀, rfl⟩ (norm_nonneg _)) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : E := ‖v‖⁻¹ • v
      have hu : u ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hv_pos.ne']
      have hlu : ‖L u‖ ≤ sSup {r : ℝ | ∃ w ∈ sphere (0 : E) 1, r = ‖L w‖} :=
        le_csSup hbdd ⟨u, hu, rfl⟩
      have hlv : ‖L v‖ = ‖L u‖ * ‖v‖ := by
        have hvu : v = ‖v‖ • u := by
          dsimp only [u]
          rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
        conv_lhs => rw [hvu]
        rw [map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le, mul_comm]
      rw [hlv]
      exact mul_le_mul_of_nonneg_right hlu hv_pos.le
  · refine csSup_le hne ?_
    rintro r ⟨v, hv, rfl⟩
    simpa [mem_sphere_zero_iff_norm.mp hv] using L.le_opNorm v

/-- Specialization of `opNorm_eq_sSup_sphere` to the Fréchet derivative `fderiv ℝ h x`. -/
theorem opNorm_fderiv_eq_sSup_sphere {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F] (h : E → F) (x : E) :
    ‖fderiv ℝ h x‖ = sSup {r : ℝ | ∃ v ∈ sphere (0 : E) 1, r = ‖fderiv ℝ h x v‖} :=
  opNorm_eq_sSup_sphere (fderiv ℝ h x)

private lemma tendsto_abs_norm_sub_div_of_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {x : E} (hd : DifferentiableAt ℝ h x) (hx0 : h x = 0) (β : E) :
    Tendsto (fun t : ℝ ↦ |‖h (x + t • β)‖ - ‖h x‖| / t) (𝓝[>] (0 : ℝ))
      (𝓝 ‖fderiv ℝ h x β‖) := by
  have hline : HasDerivAt (fun t : ℝ ↦ h (x + t • β)) (fderiv ℝ h x β) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • β) β 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const β).const_add x
    have hd0 : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • β) := by simpa using hd.hasFDerivAt
    exact hd0.comp_hasDerivAt 0 h1
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (h (x + t • β) - h x)) (𝓝[≠] (0 : ℝ))
      (𝓝 (fderiv ℝ h x β)) := by
    simpa using hline.tendsto_slope_zero
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (h (x + t • β) - h x)‖) (𝓝[≠] (0 : ℝ))
      (𝓝 ‖fderiv ℝ h x β‖) :=
    (continuous_norm.tendsto _).comp hslope
  refine (hnorm_lim.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [hx0, norm_zero, sub_zero, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos ht, div_eq_inv_mul]

/-- Whenever `h` is Fréchet differentiable at `x` and `h x = 0`, `modulusGradNorm h x` coincides
with the operator norm `‖fderiv ℝ h x‖`. -/
theorem modulusGradNorm_eq_opNorm_fderiv_of_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {x : E} (hd : DifferentiableAt ℝ h x) (hx0 : h x = 0) :
    modulusGradNorm h x = ‖fderiv ℝ h x‖ := by
  rw [modulusGradNorm_def, opNorm_fderiv_eq_sSup_sphere]
  congr 1
  ext r
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨β, hβ, (tendsto_abs_norm_sub_div_of_eq_zero hd hx0 β).limUnder_eq⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨β, hβ, (tendsto_abs_norm_sub_div_of_eq_zero hd hx0 β).limUnder_eq.symm⟩

/-- Whenever `h` is Fréchet differentiable at `x` into a real inner product space `F` and `h x ≠ 0`,
`modulusGradNorm h x` coincides with `‖gradient (fun y ↦ ‖h y‖) x‖`. -/
theorem modulusGradNorm_eq_norm_gradient_norm_of_ne_zero {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {h : E → F} {x : E} (hd : DifferentiableAt ℝ h x) (hx0 : h x ≠ 0) :
    modulusGradNorm h x = ‖gradient (fun y ↦ ‖h y‖) x‖ := by
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖h y‖) x := hd.norm ℝ hx0
  have hgrad_norm : ‖gradient (fun y ↦ ‖h y‖) x‖ = ‖fderiv ℝ (fun y ↦ ‖h y‖) x‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
  rw [modulusGradNorm_def, hgrad_norm, opNorm_fderiv_eq_sSup_sphere]
  congr 1
  ext r
  have hlim_eq : ∀ β : E,
      (limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ ↦ |‖h (x + t • β)‖ - ‖h x‖| / t) =
        ‖fderiv ℝ (fun y ↦ ‖h y‖) x β‖ := fun β ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ ‖h (x + t • β)‖) (fderiv ℝ (fun y ↦ ‖h y‖) x β) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • β) β 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const β).const_add x
      have hd0 : HasFDerivAt (fun y ↦ ‖h y‖) (fderiv ℝ (fun y ↦ ‖h y‖) x) (x + (0 : ℝ) • β) := by
        simpa using hnorm_diff.hasFDerivAt
      exact hd0.comp_hasDerivAt 0 h1
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (‖h (x + t • β)‖ - ‖h x‖)) (𝓝[≠] (0 : ℝ))
        (𝓝 (fderiv ℝ (fun y ↦ ‖h y‖) x β)) := by
      simpa using hline.tendsto_slope_zero
    have habs_lim : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (‖h (x + t • β)‖ - ‖h x‖)‖) (𝓝[≠] (0 : ℝ))
        (𝓝 ‖fderiv ℝ (fun y ↦ ‖h y‖) x β‖) :=
      (continuous_norm.tendsto _).comp hslope
    have habs_pos : Tendsto (fun t : ℝ ↦ |‖h (x + t • β)‖ - ‖h x‖| / t) (𝓝[>] (0 : ℝ))
        (𝓝 ‖fderiv ℝ (fun y ↦ ‖h y‖) x β‖) := by
      refine (habs_lim.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht, div_eq_inv_mul]
    exact habs_pos.limUnder_eq
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨β, hβ, hlim_eq β⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨β, hβ, (hlim_eq β).symm⟩

/-! ### Section 2: Differential Operator-Norm Bounds for Vector-Valued Maps -/

private lemma unitVector_inner_eq_norm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (hv : v ≠ 0) :
    let θ : EuclideanSpace ℝ (Fin m) := ‖v‖⁻¹ • v
    ‖θ‖ = 1 ∧ ⟪v, θ⟫ = ‖v‖ := by
  intro θ
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨?_, ?_⟩
  · dsimp only [θ]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_pos.ne']
  · dsimp only [θ]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
      mul_div_cancel_left₀ _ hv_pos.ne']

private lemma opNorm_fderiv_le_of_inner_bound {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    {C : ℝ} (hC : 0 ≤ C)
    (hproj : ∀ θ : EuclideanSpace ℝ (Fin m), ‖θ‖ = 1 →
      ‖gradient (fun y ↦ ⟪h y, θ⟫) x‖ ≤ C * (1 - ⟪h x, θ⟫ ^ 2)) :
    ‖fderiv ℝ h x‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound (fderiv ℝ h x) hC fun v ↦ ?_
  set w : EuclideanSpace ℝ (Fin m) := fderiv ℝ h x v
  by_cases hw : w = 0
  · change ‖w‖ ≤ C * ‖v‖; rw [hw, norm_zero]; positivity
  · obtain ⟨hθ, hw_inner⟩ := unitVector_inner_eq_norm w hw
    set θ : EuclideanSpace ℝ (Fin m) := ‖w‖⁻¹ • w
    have hgrad_le : ‖gradient (fun y ↦ ⟪h y, θ⟫) x‖ ≤ C := by
      have h1 := hproj θ hθ
      have h2 : 1 - ⟪h x, θ⟫ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ⟪h x, θ⟫]
      nlinarith
    have hd : DifferentiableAt ℝ h x := by
      by_contra hnot
      have h0 : fderiv ℝ h x = 0 := fderiv_zero_of_not_differentiableAt hnot
      exact hw (by dsimp only [w]; rw [h0, zero_apply])
    have hcomp : fderiv ℝ (fun y ↦ ⟪h y, θ⟫) x v = ⟪w, θ⟫ := by
      have hcomp_fd : HasFDerivAt (fun y ↦ ⟪h y, θ⟫)
          ((innerSL ℝ θ).comp (fderiv ℝ h x)) x := by
        have hfun : (fun y ↦ ⟪h y, θ⟫) = (innerSL ℝ θ) ∘ h := by
          ext y; simp [real_inner_comm]
        rw [hfun]
        exact (innerSL ℝ θ).hasFDerivAt.comp x hd.hasFDerivAt
      rw [hcomp_fd.fderiv]
      simp [w, innerSL_apply_apply, real_inner_comm]
    have hgrad_inner : ⟪gradient (fun y ↦ ⟪h y, θ⟫) x, v⟫ = fderiv ℝ (fun y ↦ ⟪h y, θ⟫) x v := by
      rw [inner_gradient_left]
    calc
      ‖w‖ = ⟪w, θ⟫ := hw_inner.symm
      _ = ⟪gradient (fun y ↦ ⟪h y, θ⟫) x, v⟫ := by rw [hgrad_inner, hcomp]
      _ ≤ ‖gradient (fun y ↦ ⟪h y, θ⟫) x‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg v)

private lemma inner_sphere_mem_Ioo {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : ‖θ‖ = 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball 0 1) :
    ⟪h y, θ⟫ ∈ Ioo (-1 : ℝ) 1 := by
  have h1 : |⟪h y, θ⟫| ≤ ‖h y‖ := by
    simpa only [hθ, mul_one] using abs_real_inner_le_norm (h y) θ
  have h2 : ‖h y‖ < 1 := mem_ball_zero_iff.mp (hbdd y hy)
  exact abs_lt.mp (lt_of_le_of_lt h1 h2)

/-- Vector-valued Euclidean harmonic differential bound (`\label{thm:Dhh}`, harmonic case):
for `n ≥ 3` and `HarmonicOnNhd h (ball 0 1)` mapping `𝔹ⁿ` into `𝔹ᵐ`,
`‖fderiv ℝ h x‖ ≤ (n / 2) / (1 - ‖x‖)` for all `x ∈ ball 0 1`. -/
theorem opNorm_fderiv_le_half_dim_div_one_sub_norm_of_harmonicOnNhd {n m : ℕ} (hn : 3 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hu : HarmonicOnNhd h (ball 0 1))
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ‖fderiv ℝ h x‖ ≤ ((n : ℝ) / 2) / (1 - ‖x‖) := by
  have hr : 0 < 1 - ‖x‖ := sub_pos.mpr (mem_ball_zero_iff.mp hx)
  refine opNorm_fderiv_le_of_inner_bound (by positivity) fun θ hθ ↦ ?_
  have hθ_harm : HarmonicOnNhd (fun y ↦ ⟪h y, θ⟫) (ball 0 1) := by
    have hfun : (fun y ↦ ⟪h y, θ⟫) = (innerSL ℝ θ) ∘ h := by
      ext y; simp [real_inner_comm]
    rw [hfun]
    exact hu.comp_CLM (innerSL ℝ θ)
  have hle := norm_gradient_le_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd hn hθ_harm
    (fun y hy ↦ inner_sphere_mem_Ioo hbdd hθ hy) hx
  convert hle using 1
  ring

private lemma opNorm_fderiv_lt_of_inner_bound {n m : ℕ} [NeZero n]
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {C : ℝ} (hC : 0 < C)
    (hd : DifferentiableAt ℝ h x)
    (hproj : ∀ θ : EuclideanSpace ℝ (Fin m), ‖θ‖ = 1 →
      ‖gradient (fun y ↦ ⟪h y, θ⟫) x‖ < C) :
    ‖fderiv ℝ h x‖ < C := by
  obtain ⟨v₀, hv₀, hv₀_max⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (continuous_norm.comp (fderiv ℝ h x).continuous).continuousOn
  have hop_eq : ‖fderiv ℝ h x‖ = ‖fderiv ℝ h x v₀‖ := by
    rw [opNorm_fderiv_eq_sSup_sphere]
    have hbdd_set : BddAbove {r : ℝ | ∃ v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        r = ‖fderiv ℝ h x v‖} := by
      refine ⟨‖fderiv ℝ h x‖, ?_⟩
      rintro r ⟨v, hv, rfl⟩
      simpa [mem_sphere_zero_iff_norm.mp hv] using (fderiv ℝ h x).le_opNorm v
    refine le_antisymm ?_ (le_csSup hbdd_set ⟨v₀, hv₀, rfl⟩)
    refine csSup_le ⟨‖fderiv ℝ h x v₀‖, v₀, hv₀, rfl⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    exact hv₀_max hv
  rw [hop_eq]
  set w : EuclideanSpace ℝ (Fin m) := fderiv ℝ h x v₀
  by_cases hw : w = 0
  · change ‖w‖ < C; rw [hw, norm_zero]; exact hC
  · obtain ⟨hθ, hw_inner⟩ := unitVector_inner_eq_norm w hw
    set θ : EuclideanSpace ℝ (Fin m) := ‖w‖⁻¹ • w
    have hcomp : fderiv ℝ (fun y ↦ ⟪h y, θ⟫) x v₀ = ⟪w, θ⟫ := by
      have hcomp_fd : HasFDerivAt (fun y ↦ ⟪h y, θ⟫)
          ((innerSL ℝ θ).comp (fderiv ℝ h x)) x := by
        have hfun : (fun y ↦ ⟪h y, θ⟫) = (innerSL ℝ θ) ∘ h := by
          ext y; simp [real_inner_comm]
        rw [hfun]
        exact (innerSL ℝ θ).hasFDerivAt.comp x hd.hasFDerivAt
      rw [hcomp_fd.fderiv]
      simp [w, innerSL_apply_apply, real_inner_comm]
    have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀
    have hw_le_grad : ‖w‖ ≤ ‖gradient (fun y ↦ ⟪h y, θ⟫) x‖ := by
      calc
        ‖w‖ = ⟪w, θ⟫ := hw_inner.symm
        _ = ⟪gradient (fun y ↦ ⟪h y, θ⟫) x, v₀⟫ := by
          rw [inner_gradient_left, hcomp]
        _ ≤ ‖gradient (fun y ↦ ⟪h y, θ⟫) x‖ * ‖v₀‖ := real_inner_le_norm _ _
        _ = ‖gradient (fun y ↦ ⟪h y, θ⟫) x‖ := by rw [hv₀_norm, mul_one]
    exact lt_of_le_of_lt hw_le_grad (hproj θ hθ)

/-- Strict vector-valued Euclidean harmonic differential bound in dimensions `n ≥ 4`:
for `n ≥ 4` and `HarmonicOnNhd h (ball 0 1)` mapping `𝔹ⁿ` into `𝔹ᵐ`,
`‖fderiv ℝ h x‖ < (n / 2) / (1 - ‖x‖)` for all `x ∈ ball 0 1`. -/
theorem opNorm_fderiv_lt_half_dim_div_one_sub_norm_of_harmonicOnNhd {n m : ℕ} (hn : 4 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hu : HarmonicOnNhd h (ball 0 1))
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ‖fderiv ℝ h x‖ < ((n : ℝ) / 2) / (1 - ‖x‖) := by
  have hr : 0 < 1 - ‖x‖ := sub_pos.mpr (mem_ball_zero_iff.mp hx)
  have : NeZero n := ⟨by omega⟩
  have hd : DifferentiableAt ℝ h x := (hu x hx).1.differentiableAt two_ne_zero
  refine opNorm_fderiv_lt_of_inner_bound (by positivity) hd fun θ hθ ↦ ?_
  have hθ_harm : HarmonicOnNhd (fun y ↦ ⟪h y, θ⟫) (ball 0 1) := by
    have hfun : (fun y ↦ ⟪h y, θ⟫) = (innerSL ℝ θ) ∘ h := by
      ext y; simp [real_inner_comm]
    rw [hfun]
    exact hu.comp_CLM (innerSL ℝ θ)
  have hlt := norm_gradient_lt_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd hn hθ_harm
    (fun y hy ↦ inner_sphere_mem_Ioo hbdd hθ hy) hx
  have h1 : ((n : ℝ) / 2) * (1 - ⟪h x, θ⟫ ^ 2) / (1 - ‖x‖) ≤ ((n : ℝ) / 2) / (1 - ‖x‖) := by
    refine div_le_div_of_nonneg_right ?_ hr.le
    have hn2 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    nlinarith [sq_nonneg ⟪h x, θ⟫]
  exact lt_of_lt_of_le hlt h1

/-- Vector-valued hyperbolic harmonic differential bound (`\label{thm:Dhh}`, hyperbolic harmonic
case): for `n ≥ 3` and `IsHyperbolicHarmonic h` mapping `𝔹ⁿ` into `𝔹ᵐ`,
`‖fderiv ℝ h x‖ ≤ (n - 1) / (1 - ‖x‖ ^ 2)` for all `x ∈ ball 0 1`. -/
theorem opNorm_fderiv_le_dim_sub_one_div_one_sub_norm_sq_of_isHyperbolicHarmonic
    {n m : ℕ} (hn : 3 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hu : IsHyperbolicHarmonic h)
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ‖fderiv ℝ h x‖ ≤ ((n : ℝ) - 1) / (1 - ‖x‖ ^ 2) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnum : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  refine opNorm_fderiv_le_of_inner_bound (div_nonneg hnum h1x2.le) fun θ hθ ↦ ?_
  have hθ_hh : IsHyperbolicHarmonic (fun y ↦ ⟪h y, θ⟫) := by
    have hfun : (fun y ↦ ⟪h y, θ⟫) = (innerSL ℝ θ) ∘ h := by
      ext y; simp [real_inner_comm]
    rw [hfun]
    exact hu.comp_continuousLinearMap (innerSL ℝ θ)
  have hle := norm_gradient_le_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic hn hθ_hh
    (fun y hy ↦ inner_sphere_mem_Ioo hbdd hθ hy) hx
  convert hle using 1
  ring

/-- Strict vector-valued hyperbolic harmonic differential bound in dimensions `n ≥ 4`:
for `n ≥ 4` and `IsHyperbolicHarmonic h` mapping `𝔹ⁿ` into `𝔹ᵐ`,
`‖fderiv ℝ h x‖ < (n - 1) / (1 - ‖x‖ ^ 2)` for all `x ∈ ball 0 1`. -/
theorem opNorm_fderiv_lt_dim_sub_one_div_one_sub_norm_sq_of_isHyperbolicHarmonic
    {n m : ℕ} (hn : 4 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hu : IsHyperbolicHarmonic h)
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ‖fderiv ℝ h x‖ < ((n : ℝ) - 1) / (1 - ‖x‖ ^ 2) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have : NeZero n := ⟨by omega⟩
  have hd : DifferentiableAt ℝ h x := hu.differentiableAt hx
  refine opNorm_fderiv_lt_of_inner_bound (div_pos (by linarith) h1x2) hd fun θ hθ ↦ ?_
  have hθ_hh : IsHyperbolicHarmonic (fun y ↦ ⟪h y, θ⟫) := by
    have hfun : (fun y ↦ ⟪h y, θ⟫) = (innerSL ℝ θ) ∘ h := by
      ext y; simp [real_inner_comm]
    rw [hfun]
    exact hu.comp_continuousLinearMap (innerSL ℝ θ)
  have hlt :=
    norm_gradient_lt_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic hn hθ_hh
      (fun y hy ↦ inner_sphere_mem_Ioo hbdd hθ hy) hx
  have h1 : ((n : ℝ) - 1) * (1 - ⟪h x, θ⟫ ^ 2) / (1 - ‖x‖ ^ 2) ≤
      ((n : ℝ) - 1) / (1 - ‖x‖ ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ h1x2.le
    nlinarith [sq_nonneg ⟪h x, θ⟫]
  exact lt_of_lt_of_le hlt h1

/-! ### Section 3: Modulus-Gradient Schwarz–Pick Inequalities -/

private lemma gradient_norm_eq_gradient_inner_unit {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hd : DifferentiableAt ℝ h x) (hx0 : h x ≠ 0) :
    gradient (fun y ↦ ‖h y‖) x = gradient (fun y ↦ ⟪h y, ‖h x‖⁻¹ • h x⟫) x := by
  have hx_pos : 0 < ‖h x‖ := norm_pos_iff.mpr hx0
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖h y‖) x := hd.norm ℝ hx0
  have hinner_diff : DifferentiableAt ℝ (fun y ↦ ⟪h y, ‖h x‖⁻¹ • h x⟫) x := by
    have hfun : (fun y ↦ ⟪h y, ‖h x‖⁻¹ • h x⟫) = (innerSL ℝ (‖h x‖⁻¹ • h x)) ∘ h := by
      ext y
      rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
    rw [hfun]
    exact (innerSL ℝ (‖h x‖⁻¹ • h x)).differentiableAt.comp x hd
  apply (innerSL_inj (𝕜 := ℝ)).mp
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [innerSL_apply_apply, innerSL_apply_apply, inner_gradient_left, inner_gradient_left]
  have hline_h : HasDerivAt (fun t : ℝ ↦ h (x + t • v)) (fderiv ℝ h x v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd0 : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • v) := by simpa using hd.hasFDerivAt
    exact hd0.comp_hasDerivAt 0 h1
  have hline_sq : HasDerivAt (fun t : ℝ ↦ ⟪h (x + t • v), h (x + t • v)⟫)
      (⟪fderiv ℝ h x v, h x⟫ + ⟪h x, fderiv ℝ h x v⟫) 0 := by
    simpa [add_comm] using hline_h.inner ℝ hline_h
  have hsq_at0 : ⟪h (x + (0 : ℝ) • v), h (x + (0 : ℝ) • v)⟫ ≠ 0 := by
    rw [zero_smul, add_zero, real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 hx_pos.ne'
  have hline_norm : HasDerivAt (fun t : ℝ ↦ ‖h (x + t • v)‖)
      ((⟪fderiv ℝ h x v, h x⟫ + ⟪h x, fderiv ℝ h x v⟫) /
        (2 * Real.sqrt ⟪h (x + (0 : ℝ) • v), h (x + (0 : ℝ) • v)⟫)) 0 := by
    have h1 : (fun t : ℝ ↦ ‖h (x + t • v)‖) =
        fun t : ℝ ↦ Real.sqrt ⟪h (x + t • v), h (x + t • v)⟫ := by
      ext t; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [h1]
    exact hline_sq.sqrt hsq_at0
  have hline_norm2 : HasDerivAt (fun t : ℝ ↦ ‖h (x + t • v)‖)
      (fderiv ℝ (fun y ↦ ‖h y‖) x v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd0 : HasFDerivAt (fun y ↦ ‖h y‖) (fderiv ℝ (fun y ↦ ‖h y‖) x) (x + (0 : ℝ) • v) := by
      simpa using hnorm_diff.hasFDerivAt
    exact hd0.comp_hasDerivAt 0 h1
  have hline_inner : HasDerivAt (fun t : ℝ ↦ ⟪h (x + t • v), ‖h x‖⁻¹ • h x⟫)
      (fderiv ℝ (fun y ↦ ⟪h y, ‖h x‖⁻¹ • h x⟫) x v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd0 : HasFDerivAt (fun y ↦ ⟪h y, ‖h x‖⁻¹ • h x⟫)
        (fderiv ℝ (fun y ↦ ⟪h y, ‖h x‖⁻¹ • h x⟫) x) (x + (0 : ℝ) • v) := by
      simpa using hinner_diff.hasFDerivAt
    exact hd0.comp_hasDerivAt 0 h1
  have hline_inner2 : HasDerivAt (fun t : ℝ ↦ ⟪h (x + t • v), ‖h x‖⁻¹ • h x⟫)
      ⟪fderiv ℝ h x v, ‖h x‖⁻¹ • h x⟫ 0 := by
    have h1 := (innerSL ℝ (‖h x‖⁻¹ • h x)).hasFDerivAt.comp_hasDerivAt 0 hline_h
    convert h1.congr_deriv (by rw [innerSL_apply_apply, real_inner_comm]) using 1
    ext t
    rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  rw [hline_norm2.unique hline_norm, hline_inner.unique hline_inner2]
  simp only [zero_smul, add_zero, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
    real_inner_comm (h x), inner_smul_right]
  field_simp [hx_pos.ne']
  ring

/-- Vector-valued Euclidean harmonic modulus-gradient Schwarz–Pick inequality (`\label{thm:hh}`,
harmonic case): for `n ≥ 3` and `HarmonicOnNhd h (ball 0 1)` mapping `𝔹ⁿ` into `𝔹ᵐ`,
`modulusGradNorm h x ≤ (n / 2) * (1 - ‖h x‖ ^ 2) / (1 - ‖x‖)` for all `x ∈ ball 0 1`. -/
theorem modulusGradNorm_le_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd {n m : ℕ} (hn : 3 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hu : HarmonicOnNhd h (ball 0 1))
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    modulusGradNorm h x ≤ ((n : ℝ) / 2) * (1 - ‖h x‖ ^ 2) / (1 - ‖x‖) := by
  have : NeZero n := ⟨by omega⟩
  have hd : DifferentiableAt ℝ h x := (hu x hx).1.differentiableAt two_ne_zero
  by_cases hx0 : h x = 0
  · rw [modulusGradNorm_eq_opNorm_fderiv_of_eq_zero hd hx0, hx0, norm_zero]
    simpa using opNorm_fderiv_le_half_dim_div_one_sub_norm_of_harmonicOnNhd hn hu hbdd hx
  · obtain ⟨hθ, hval⟩ := unitVector_inner_eq_norm (h x) hx0
    set θ : EuclideanSpace ℝ (Fin m) := ‖h x‖⁻¹ • h x
    have hθ_harm : HarmonicOnNhd (fun y ↦ ⟪h y, θ⟫) (ball 0 1) := by
      have hfun : (fun y ↦ ⟪h y, θ⟫) = (innerSL ℝ θ) ∘ h := by
        ext y; simp [real_inner_comm]
      rw [hfun]
      exact hu.comp_CLM (innerSL ℝ θ)
    rw [modulusGradNorm_eq_norm_gradient_norm_of_ne_zero hd hx0,
      gradient_norm_eq_gradient_inner_unit hd hx0]
    have hbound := norm_gradient_le_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd hn hθ_harm
      (fun y hy ↦ inner_sphere_mem_Ioo hbdd hθ hy) hx
    rwa [hval] at hbound

/-- Strict vector-valued Euclidean harmonic modulus-gradient Schwarz–Pick inequality in
dimensions `n ≥ 4` (`\label{thm:hh}`, strict harmonic case): for `n ≥ 4` and
`HarmonicOnNhd h (ball 0 1)` mapping `𝔹ⁿ` into `𝔹ᵐ`,
`modulusGradNorm h x < (n / 2) * (1 - ‖h x‖ ^ 2) / (1 - ‖x‖)` for all `x ∈ ball 0 1`. -/
theorem modulusGradNorm_lt_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd {n m : ℕ} (hn : 4 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hu : HarmonicOnNhd h (ball 0 1))
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    modulusGradNorm h x < ((n : ℝ) / 2) * (1 - ‖h x‖ ^ 2) / (1 - ‖x‖) := by
  have : NeZero n := ⟨by omega⟩
  have hd : DifferentiableAt ℝ h x := (hu x hx).1.differentiableAt two_ne_zero
  by_cases hx0 : h x = 0
  · rw [modulusGradNorm_eq_opNorm_fderiv_of_eq_zero hd hx0, hx0, norm_zero]
    simpa using opNorm_fderiv_lt_half_dim_div_one_sub_norm_of_harmonicOnNhd hn hu hbdd hx
  · obtain ⟨hθ, hval⟩ := unitVector_inner_eq_norm (h x) hx0
    set θ : EuclideanSpace ℝ (Fin m) := ‖h x‖⁻¹ • h x
    have hθ_harm : HarmonicOnNhd (fun y ↦ ⟪h y, θ⟫) (ball 0 1) := by
      have hfun : (fun y ↦ ⟪h y, θ⟫) = (innerSL ℝ θ) ∘ h := by
        ext y; simp [real_inner_comm]
      rw [hfun]
      exact hu.comp_CLM (innerSL ℝ θ)
    rw [modulusGradNorm_eq_norm_gradient_norm_of_ne_zero hd hx0,
      gradient_norm_eq_gradient_inner_unit hd hx0]
    have hbound := norm_gradient_lt_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd hn hθ_harm
      (fun y hy ↦ inner_sphere_mem_Ioo hbdd hθ hy) hx
    rwa [hval] at hbound

/-- Vector-valued hyperbolic harmonic modulus-gradient Schwarz–Pick inequality (`\label{thm:hh}`,
hyperbolic harmonic case): for `n ≥ 3` and `IsHyperbolicHarmonic h` mapping `𝔹ⁿ` into `𝔹ᵐ`,
`modulusGradNorm h x ≤ (n - 1) * (1 - ‖h x‖ ^ 2) / (1 - ‖x‖ ^ 2)` for all `x ∈ ball 0 1`. -/
theorem modulusGradNorm_le_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic
    {n m : ℕ} (hn : 3 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hu : IsHyperbolicHarmonic h)
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    modulusGradNorm h x ≤ ((n : ℝ) - 1) * (1 - ‖h x‖ ^ 2) / (1 - ‖x‖ ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  have hd : DifferentiableAt ℝ h x := hu.differentiableAt hx
  by_cases hx0 : h x = 0
  · rw [modulusGradNorm_eq_opNorm_fderiv_of_eq_zero hd hx0, hx0, norm_zero]
    simpa using
      opNorm_fderiv_le_dim_sub_one_div_one_sub_norm_sq_of_isHyperbolicHarmonic hn hu hbdd hx
  · obtain ⟨hθ, hval⟩ := unitVector_inner_eq_norm (h x) hx0
    set θ : EuclideanSpace ℝ (Fin m) := ‖h x‖⁻¹ • h x
    have hθ_hh : IsHyperbolicHarmonic (fun y ↦ ⟪h y, θ⟫) := by
      have hfun : (fun y ↦ ⟪h y, θ⟫) = (innerSL ℝ θ) ∘ h := by
        ext y; simp [real_inner_comm]
      rw [hfun]
      exact hu.comp_continuousLinearMap (innerSL ℝ θ)
    rw [modulusGradNorm_eq_norm_gradient_norm_of_ne_zero hd hx0,
      gradient_norm_eq_gradient_inner_unit hd hx0]
    have hbound := norm_gradient_le_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic
      hn hθ_hh (fun y hy ↦ inner_sphere_mem_Ioo hbdd hθ hy) hx
    rwa [hval] at hbound

/-- Strict vector-valued hyperbolic harmonic modulus-gradient Schwarz–Pick inequality in
dimensions `n ≥ 4` (`\label{thm:hh}`, strict hyperbolic harmonic case): for `n ≥ 4` and
`IsHyperbolicHarmonic h` mapping `𝔹ⁿ` into `𝔹ᵐ`,
`modulusGradNorm h x < (n - 1) * (1 - ‖h x‖ ^ 2) / (1 - ‖x‖ ^ 2)` for all `x ∈ ball 0 1`. -/
theorem modulusGradNorm_lt_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic
    {n m : ℕ} (hn : 4 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hu : IsHyperbolicHarmonic h)
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    modulusGradNorm h x < ((n : ℝ) - 1) * (1 - ‖h x‖ ^ 2) / (1 - ‖x‖ ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  have hd : DifferentiableAt ℝ h x := hu.differentiableAt hx
  by_cases hx0 : h x = 0
  · rw [modulusGradNorm_eq_opNorm_fderiv_of_eq_zero hd hx0, hx0, norm_zero]
    simpa using
      opNorm_fderiv_lt_dim_sub_one_div_one_sub_norm_sq_of_isHyperbolicHarmonic hn hu hbdd hx
  · obtain ⟨hθ, hval⟩ := unitVector_inner_eq_norm (h x) hx0
    set θ : EuclideanSpace ℝ (Fin m) := ‖h x‖⁻¹ • h x
    have hθ_hh : IsHyperbolicHarmonic (fun y ↦ ⟪h y, θ⟫) := by
      have hfun : (fun y ↦ ⟪h y, θ⟫) = (innerSL ℝ θ) ∘ h := by
        ext y; simp [real_inner_comm]
      rw [hfun]
      exact hu.comp_continuousLinearMap (innerSL ℝ θ)
    rw [modulusGradNorm_eq_norm_gradient_norm_of_ne_zero hd hx0,
      gradient_norm_eq_gradient_inner_unit hd hx0]
    have hbound := norm_gradient_lt_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic
      hn hθ_hh (fun y hy ↦ inner_sphere_mem_Ioo hbdd hθ hy) hx
    rwa [hval] at hbound

end Papers.arxiv_2111_02618
