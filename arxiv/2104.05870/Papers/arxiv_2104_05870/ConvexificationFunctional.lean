/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Klibanov, Loc H. Nguyen, Hung V.
   Tran, "Numerical viscosity solutions to Hamilton-Jacobi equations via a Carleman estimate and
   the convexification method", arXiv:2104.05870, https://arxiv.org/abs/2104.05870, DOI:
   https://doi.org/10.1016/j.jcp.2021.110828. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import «Papers».arxiv_2104_05870.CarlemanEstimate
public import «Papers».arxiv_2104_05870.SobolevCubeEmbedding
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Convexification Cost Functional, Fréchet Derivative Formula, and Riesz Gradient

Formalization of the convexification cost functional $J_{\lambda,\beta,\eta}$, its directional
derivative $DJ_{\lambda,\beta,\eta}(u)$, and its Riesz gradient $J'_{\lambda,\beta,\eta}(u)$ from
Section 4 (`\eqref{Jdef}`, `\eqref{DJ}`, and Remark 4.2 `\label{rem 4.2}`) of Klibanov, Nguyen,
and Tran (`arXiv:2104.05870`).

## Main declarations

* `Papers.«arxiv-2104.05870».norm_toH1L_sq_eq`: $H^1(\Omega)$ squared norm integral formula.
* `Papers.«arxiv-2104.05870».costFunctional`, `costFunctional_def`, `costFunctional_nonneg`:
  the weighted convexification cost functional $J_{\lambda,\beta,\eta}$ (`\eqref{Jdef}`).
* `Papers.«arxiv-2104.05870».costResidual`, `costLinResidual`: nonlinear PDE residual and its
  linearization, with pointwise/integral bounds and PDE vanishing lemmas.
* `Papers.«arxiv-2104.05870».costFunctionalDeriv`, `costFunctionalDeriv_apply`: the bounded
  linear functional $DJ_{\lambda,\beta,\eta}(u)$ (`\eqref{DJ}`).
* `Papers.«arxiv-2104.05870».rieszGradient`, `inner_rieszGradient`, `rieszGradient_unique`,
  `norm_rieszGradient_sub_le`: Remark 4.2 (`\label{rem 4.2}`) Riesz representative in $H_0$.

## Source correspondence

Section 4 (lines 768--833) of `paper-revision-no_color.tex`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff Gradient

namespace Papers.arxiv_2104_05870

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev cubeUniv (d : ℕ) (R : ℝ) : Set (Vec d × ℝ × Vec d) :=
  cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ
private abbrev cubeBox (d : ℕ) (R K : ℝ) : Set (Vec d × ℝ × Vec d) :=
  cubeClosed d R ×ˢ Icc (-K) K ×ˢ closedBall (0 : Vec d) K

/-! ### Section 4.1: $H^1$ Norm Identity, $C^2$ Laplacian Bounds, and Carleman Weight Bounds -/

section HelperCalculus

/-- The $H^1(\Omega)$ squared norm of `toH1L d R p _ h` equals the integral over
$\Omega = (-R, R)^d$ of $|h|^2 + \|\nabla h\|^2$ for its `sobolevC2Rep` representative. -/
theorem norm_toH1L_sq_eq (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (h : HpSpace d R p) :
    ‖toH1L d R p (by omega) h‖ ^ 2 =
      ∫ x in cubeOpen d R, sobolevC2Rep d R hR p hp h x ^ 2 +
        ‖gradient (sobolevC2Rep d R hR p hp h) x‖ ^ 2 := by
  let u1 : H1Space d R := toH1L d R p (by omega) h
  have hsq : ‖u1‖ ^ 2 = ‖TauCeti.W1p.value u1‖ ^ 2 + ‖TauCeti.W1p.gradient u1‖ ^ 2 := by
    have h0 := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 u1
    rwa [TauCeti.Wkp.lowerOrder_zero, TauCeti.Wkp.iteratedGradient_zero] at h0
  have hint_val : Integrable (fun x ↦ (TauCeti.W1p.value u1 x) ^ 2)
      (volume.restrict (cubeOpen d R : Set (Vec d))) := by
    simpa [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm
      (Lp.memLp (TauCeti.W1p.value u1)).aestronglyMeasurable).1 (Lp.memLp _)
  have hint_grad : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u1 x‖ ^ 2)
      (volume.restrict (cubeOpen d R : Set (Vec d))) :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.memLp (TauCeti.W1p.gradient u1)).aestronglyMeasurable).1 (Lp.memLp _)
  rw [hsq, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u1,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u1,
    ← MeasureTheory.integral_add hint_val hint_grad]
  have hae : (TauCeti.W1p.value u1 : Vec d → ℝ) =ᵐ[volume.restrict (cubeOpen d R : Set (Vec d))]
      sobolevC2Rep d R hR p hp h := by
    rw [← TauCeti.Wkp.value_one u1, value_toH1L]
    exact (sobolevC2Rep_ae_eq_value d R hR p hp h).symm
  refine integral_congr_ae ?_
  filter_upwards [hae, (gradient_sobolevC2Rep_ae_eq d R hR p hp h).symm] with x h1 h2; rw [h1, h2]

/-- Second-order differentiability of `sobolevC2Rep` at every interior point of `cubeOpen d R`. -/
theorem contDiffAt_sobolevC2Rep {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} {p : ℕ}
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (u : HpSpace d R p) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))) :
    ContDiffAt ℝ 2 (sobolevC2Rep d R hR p hp u) x :=
  (contDiffOn_sobolevC2Rep d R hR p hp u).contDiffAt
    (Filter.mem_of_superset ((cubeOpen d R).isOpen.mem_nhds hx) (cubeOpen_subset_cubeClosed d R))

/-- Pointwise additivity of `Δ (sobolevC2Rep ... u)` on the open cube $\Omega$. -/
theorem laplacian_sobolevC2Rep_add {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} {p : ℕ}
    {hp : Nat.ceil ((d : ℝ) / 2) + 2 < p} (u v : HpSpace d R p) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))) :
    Δ (sobolevC2Rep d R hR p hp (u + v)) x =
      Δ (sobolevC2Rep d R hR p hp u) x + Δ (sobolevC2Rep d R hR p hp v) x := by
  rw [map_add]
  exact (contDiffAt_sobolevC2Rep hp u hx).laplacian_add (contDiffAt_sobolevC2Rep hp v hx)

/-- Pointwise subtractivity of `Δ (sobolevC2Rep ... u)` on the open cube $\Omega$. -/
theorem laplacian_sobolevC2Rep_sub {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} {p : ℕ}
    {hp : Nat.ceil ((d : ℝ) / 2) + 2 < p} (u v : HpSpace d R p) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))) :
    Δ (sobolevC2Rep d R hR p hp (u - v)) x =
      Δ (sobolevC2Rep d R hR p hp u) x - Δ (sobolevC2Rep d R hR p hp v) x := by
  rw [map_sub]
  exact (contDiffAt_sobolevC2Rep hp u hx).laplacian_sub (contDiffAt_sobolevC2Rep hp v hx)

private lemma laplacian_sobolevC2Rep_smul {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} {p : ℕ}
    {hp : Nat.ceil ((d : ℝ) / 2) + 2 < p} (c : ℝ) (u : HpSpace d R p)
    {x : Vec d} (hx : x ∈ (cubeOpen d R : Set (Vec d))) :
    Δ (sobolevC2Rep d R hR p hp (c • u)) x = c * Δ (sobolevC2Rep d R hR p hp u) x := by
  rw [map_smul]; exact laplacian_smul c (contDiffAt_sobolevC2Rep hp u hx)

section ContinuousRepHelpers
variable {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} {p : ℕ} {hp : Nat.ceil ((d : ℝ) / 2) + 2 < p}

/-- Continuity of `gradient (sobolevC2Rep ... u)` on the open cube `cubeOpen d R`. -/
theorem continuousOn_gradient_sobolevC2Rep (hR : 0 < R) (u : HpSpace d R p) :
    ContinuousOn (gradient (sobolevC2Rep d R hR p hp u))
      (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) :=
  ((continuousOn_gradWithin d hR ((contDiffOn_sobolevC2Rep d R hR p hp u).of_le
    (by norm_num))).mono (cubeOpen_subset_cubeClosed d R)).congr fun _ hx ↦
      (gradWithin_eq_gradient_of_mem_cubeOpen d R hx).symm

/-- Continuity of `Δ (sobolevC2Rep ... u)` on the open cube `cubeOpen d R`. -/
theorem continuousOn_laplacian_sobolevC2Rep (hR : 0 < R) (u : HpSpace d R p) :
    ContinuousOn (Δ (sobolevC2Rep d R hR p hp u))
      (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) :=
  ((contDiffOn_sobolevC2Rep d R hR p hp u).mono
    (cubeOpen_subset_cubeClosed d R)).continuousOn_laplacian (cubeOpen d R).isOpen

private lemma continuousOn_sobolevTriple (hR : 0 < R) (u : HpSpace d R p) :
    ContinuousOn (fun x : Vec d ↦ (x, sobolevC2Rep d R hR p hp u x,
      gradient (sobolevC2Rep d R hR p hp u) x)) (cubeOpen d R : Set (Vec d)) :=
  continuousOn_id.prodMk (((contDiffOn_sobolevC2Rep d R hR p hp u).continuousOn.mono
    (cubeOpen_subset_cubeClosed d R)).prodMk (continuousOn_gradient_sobolevC2Rep hR u))

end ContinuousRepHelpers

/-- Uniform pointwise bounds on `sobolevC2Rep`, its gradient, and its Laplacian on `cubeOpen d R`
controlled by the $H^p(\Omega)$ norm. -/
theorem exists_sobolev_c2_and_laplacian_bound (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    ∃ C_emb > 0, ∀ u : HpSpace d R p,
      ∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
        |sobolevC2Rep d R hR p hp u x| ≤ C_emb * ‖u‖ ∧
        ‖gradient (sobolevC2Rep d R hR p hp u) x‖ ≤ C_emb * ‖u‖ ∧
        |Δ (sobolevC2Rep d R hR p hp u) x| ≤ (d : ℝ) * C_emb * ‖u‖ := by
  obtain ⟨C_emb, hC, hbdd⟩ := exists_c2_bound_sobolevC2Rep d R hR p hp
  refine ⟨C_emb, hC, fun u x hx ↦ ?_⟩; have h1 := hbdd u x (cubeOpen_subset_cubeClosed d R hx)
  refine ⟨h1.1, (gradWithin_eq_gradient_of_mem_cubeOpen d R hx) ▸ h1.2.1, ?_⟩
  have hlap := TauCeti.norm_laplacian_le (sobolevC2Rep d R hR p hp u) x
  rw [finrank_euclideanSpace_fin, Real.norm_eq_abs] at hlap
  have h2 : ‖fderiv ℝ (fderiv ℝ (sobolevC2Rep d R hR p hp u)) x‖ ≤ C_emb * ‖u‖ := by
    simpa only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] using h1.2.2
  exact hlap.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)).trans_eq (by ring))

/-- Continuity of `carlemanWeight` on `cubeClosed d R`. -/
theorem continuousOn_carlemanWeight (d : ℕ) [NeZero d] {R : ℝ} (lam beta r b : ℝ)
    (hr : R + 1 < r) (hb : R + r < b) (hR : 0 < R) :
    ContinuousOn (carlemanWeight d lam beta r b) (cubeClosed d R) :=
  Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
    ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (zIdx d)).add continuous_const).div_const
      b).continuousOn.rpow continuousOn_const fun _ hx ↦ Or.inl
      (div_pos (by dsimp only [Pi.add_apply]; linarith only [hR, hr, (hx (zIdx d)).1])
        (by linarith only [hR, hr, hb])).ne'))

/-- Uniform two-sided exponential bounds for `carlemanWeight` on `cubeClosed d R`. -/
theorem carlemanWeight_bounds (d : ℕ) [NeZero d] {R : ℝ} (lam beta r b : ℝ) (hR : 0 < R)
    (hbeta : 0 < beta) (hr : R + 1 < r) (hb : R + r < b) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ cubeClosed d R) :
    Real.exp (-2 * |lam|) ≤ carlemanWeight d lam beta r b x ∧
      carlemanWeight d lam beta r b x ≤ Real.exp (2 * |lam|) := by
  have hb_pos : 0 < b := by linarith only [hR, hr, hb]
  have hx_lo : 0 < (x (zIdx d) + r) / b :=
    div_pos (by linarith only [hR, hr, (hx (zIdx d)).1]) hb_pos
  have habs : |2 * lam * ((x (zIdx d) + r) / b) ^ beta| ≤ 2 * |lam| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.rpow_nonneg hx_lo.le beta)]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hx_lo.le
      ((div_le_one hb_pos).2 (by linarith only [hb, (hx (zIdx d)).2])) hbeta.le)
  rw [abs_le] at habs; rw [carlemanWeight_apply]
  exact ⟨Real.exp_le_exp.2 (by linarith only [habs.1]), Real.exp_le_exp.2 habs.2⟩

/-- Pointwise lower bound `1 ≤ carlemanWeight` on `cubeClosed d R` for `0 ≤ lam`. -/
theorem one_le_carlemanWeight_of_nonneg (d : ℕ) [NeZero d] {R : ℝ} (lam beta r b : ℝ)
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b) (hlam : 0 ≤ lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cubeClosed d R) :
    1 ≤ carlemanWeight d lam beta r b x := by
  have hx_lo : 0 ≤ (x (zIdx d) + r) / b :=
    div_nonneg (by linarith only [hR, hr, (hx (zIdx d)).1]) (by linarith only [hR, hr, hb])
  rw [carlemanWeight_apply, ← Real.exp_zero]
  exact Real.exp_le_exp.2 (mul_nonneg (mul_nonneg two_pos.le hlam) (Real.rpow_nonneg hx_lo beta))

/-- Integrability over `cubeOpen d R` for bounded continuous functions. -/
theorem integrableOn_cubeOpen_of_continuousOn_bounded {d : ℕ} {R : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))) (B : ℝ)
    (hB : ∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), |g x| ≤ B) :
    IntegrableOn g (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) volume := by
  have : Fact (volume (cubeOpen d R : Set (Vec d)) < ⊤) :=
    ⟨(isBounded_cubeOpen d R).measure_lt_top⟩
  refine (memLp_top_of_bound (hg.aestronglyMeasurable (cubeOpen d R).isOpen.measurableSet) B
    ?_).integrable le_top
  rw [ae_restrict_iff' (cubeOpen d R).isOpen.measurableSet]
  exact Eventually.of_forall fun x hx ↦ by simpa [Real.norm_eq_abs] using hB x hx

/-- Uniform absolute bound for set integrals over `cubeOpen d R`. -/
theorem abs_setIntegral_cubeOpen_le {d : ℕ} {R : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), |g x| ≤ B) :
    |∫ x in cubeOpen d R, g x| ≤ B * volume.real (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) :=
  Real.norm_eq_abs _ ▸ norm_setIntegral_le_of_norm_le_const
    (isBounded_cubeOpen d R).measure_lt_top fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hB x hx

/-- Linear combination integral monotonicity over `cubeOpen d R`. -/
theorem setIntegral_sub3_le {d : ℕ} {R : ℝ} {f₁ f₂ f₃ g : EuclideanSpace ℝ (Fin d) → ℝ}
    {c₁ c₂ c₃ : ℝ}
    (h₁ : IntegrableOn f₁ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) volume)
    (h₂ : IntegrableOn f₂ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) volume)
    (h₃ : IntegrableOn f₃ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) volume)
    (hg : IntegrableOn g (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) volume)
    (hpt : ∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
      c₁ * f₁ x - c₂ * f₂ x - c₃ * f₃ x ≤ g x) :
    c₁ * (∫ x in cubeOpen d R, f₁ x) - c₂ * (∫ x in cubeOpen d R, f₂ x) -
      c₃ * (∫ x in cubeOpen d R, f₃ x) ≤ ∫ x in cubeOpen d R, g x := by
  have h123 :=
    MeasureTheory.integral_sub ((h₁.const_mul c₁).sub (h₂.const_mul c₂)) (h₃.const_mul c₃)
  have hm := setIntegral_mono_on (((h₁.const_mul c₁).sub (h₂.const_mul c₂)).sub (h₃.const_mul c₃))
    hg (cubeOpen d R).isOpen.measurableSet fun x hx ↦ by simpa only [Pi.sub_apply] using hpt x hx
  have h12 := MeasureTheory.integral_sub (h₁.const_mul c₁) (h₂.const_mul c₂)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h12
  rw [MeasureTheory.integral_const_mul] at h123
  dsimp only [Pi.sub_apply] at h12 h123 hm; linarith only [h12, h123, hm]

end HelperCalculus

/-! ### Section 4.2: Uniform $C^2$ Hamiltonian Calculus and Taylor Remainder -/

section HamiltonianCalculus

private def vecToThirdCLM (d : ℕ) : Vec d →L[ℝ] Vec d × ℝ × Vec d :=
  (0 : Vec d →L[ℝ] Vec d).prod ((0 : Vec d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vec d)))

private lemma contDiffOn_partial_derivatives {d : ℕ} {R : ℝ} (hR : 0 < R)
    {F : Vec d → ℝ → Vec d → ℝ}
    (hF : ContDiffOn ℝ 2 (fun q : Vec d × ℝ × Vec d ↦ F q.1 q.2.1 q.2.2) (cubeUniv d R)) :
    ContDiffOn ℝ 1 (fun q : Vec d × ℝ × Vec d ↦ deriv (fun t ↦ F q.1 t q.2.2) q.2.1)
      (cubeUniv d R) ∧ ContDiffOn ℝ 1 (fun q : Vec d × ℝ × Vec d ↦
        gradient (fun p ↦ F q.1 q.2.1 p) q.2.2) (cubeUniv d R) ∧
    (∀ q ∈ cubeUniv d R, ∀ (Δs : ℝ) (Δp : Vec d), fderivWithin ℝ (fun q : Vec d × ℝ × Vec d ↦
        F q.1 q.2.1 q.2.2) (cubeUniv d R) q (0, Δs, Δp) =
          deriv (fun t ↦ F q.1 t q.2.2) q.2.1 * Δs +
            ⟪gradient (fun p ↦ F q.1 q.2.1 p) q.2.2, Δp⟫_ℝ) := by
  let Φ : Vec d × ℝ × Vec d → ℝ := fun q ↦ F q.1 q.2.1 q.2.2
  have hΦ_fd : ContDiffOn ℝ 1 (fderivWithin ℝ Φ (cubeUniv d R)) (cubeUniv d R) :=
    hF.fderivWithin ((uniqueDiffOn_cubeClosed d hR).prod
      (uniqueDiffOn_univ.prod uniqueDiffOn_univ)) (by norm_num)
  have hds_eq : ∀ q ∈ cubeUniv d R, deriv (fun t ↦ F q.1 t q.2.2) q.2.1 =
      fderivWithin ℝ Φ (cubeUniv d R) q ((0 : Vec d), (1 : ℝ), (0 : Vec d)) := fun q hq ↦ by
    have hγ : HasDerivAt (fun t : ℝ ↦ (q.1, t, q.2.2))
        ((0 : Vec d), (1 : ℝ), (0 : Vec d)) q.2.1 := by
      simpa using ((hasFDerivAt_const q.1 q.2.1).prodMk
        ((hasFDerivAt_id q.2.1).prodMk (hasFDerivAt_const q.2.2 q.2.1))).hasDerivAt
    exact (((hF.differentiableOn (by norm_num) q hq).hasFDerivWithinAt).comp_hasDerivWithinAt
      q.2.1 hγ.hasDerivWithinAt (fun _ _ ↦ (⟨hq.1, trivial, trivial⟩ : _ ∈ cubeUniv d R))
      |>.hasDerivAt Filter.univ_mem).deriv
  have hgp_eq : ∀ q ∈ cubeUniv d R, gradient (fun p ↦ F q.1 q.2.1 p) q.2.2 =
      (InnerProductSpace.toDual ℝ (Vec d)).symm
        ((fderivWithin ℝ Φ (cubeUniv d R) q).comp (vecToThirdCLM d)) := fun q hq ↦ by
    have hγ : HasFDerivAt (fun p : Vec d ↦ (q.1, q.2.1, p)) (vecToThirdCLM d) q.2.2 :=
      (hasFDerivAt_const q.1 q.2.2).prodMk
        ((hasFDerivAt_const q.2.1 q.2.2).prodMk (hasFDerivAt_id q.2.2))
    have hc := (((hF.differentiableOn (by norm_num) q hq).hasFDerivWithinAt).comp_hasFDerivAt
      q.2.2 hγ (Eventually.of_forall fun _ ↦ (⟨hq.1, trivial, trivial⟩ : _ ∈ cubeUniv d R)))
    rw [gradient, show (fun p ↦ F q.1 q.2.1 p) = Φ ∘ (fun p ↦ (q.1, q.2.1, p)) from rfl,
      hc.fderiv]
  refine ⟨(hΦ_fd.continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ ℝ ((0 : Vec d), (1 : ℝ), (0 : Vec d)))).congr hds_eq,
    (hΦ_fd.continuousLinearMap_comp
      ((InnerProductSpace.toDual ℝ (Vec d)).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.compL ℝ (Vec d) (Vec d × ℝ × Vec d) ℝ).flip
          (vecToThirdCLM d)))).congr hgp_eq, fun q hq Δs Δp ↦ ?_⟩
  have hsp : (0, Δs, Δp) = Δs • ((0 : Vec d), (1 : ℝ), (0 : Vec d)) + vecToThirdCLM d Δp := by
    ext <;> simp [vecToThirdCLM]
  have hin : ⟪gradient (fun p ↦ F q.1 q.2.1 p) q.2.2, Δp⟫_ℝ =
      (fderivWithin ℝ Φ (cubeUniv d R) q) (vecToThirdCLM d Δp) := by
    rw [hgp_eq q hq, InnerProductSpace.toDual_symm_apply]; rfl
  rw [hsp, map_add, map_smul, smul_eq_mul, ← hds_eq q hq, hin, mul_comm]

private lemma prod_zero_norm_le {d : ℕ} (a : ℝ) (b : Vec d) :
    ‖((0 : Vec d), (a, b))‖ ≤ |a| + ‖b‖ := by
  rw [Prod.norm_def, norm_zero, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (by positivity) (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _)))

private lemma bound_and_lip_of_contDiffOn_cubeBox {d : ℕ} {R : ℝ} (hR : 0 < R) (K : ℝ)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Vec d × ℝ × Vec d → G}
    (hg : ContDiffOn ℝ 1 g (cubeUniv d R)) :
    ∃ B > 0, (∀ q ∈ cubeBox d R K, ‖g q‖ ≤ B) ∧
      (∀ q₁ ∈ cubeBox d R K, ∀ q₂ ∈ cubeBox d R K, ‖g q₂ - g q₁‖ ≤ B * ‖q₂ - q₁‖) := by
  have hsub : cubeBox d R K ⊆ cubeUniv d R := fun _ hq ↦ ⟨hq.1, trivial, trivial⟩
  have hcpt : IsCompact (cubeBox d R K) :=
    (isCompact_cubeClosed d R).prod (isCompact_Icc.prod (isCompact_closedBall 0 K))
  obtain ⟨B₀, hB₀⟩ := hcpt.exists_bound_of_continuousOn (hg.continuousOn.mono hsub)
  obtain ⟨L₀, hL₀⟩ := hcpt.exists_bound_of_continuousOn ((hg.continuousOn_fderivWithin
    ((uniqueDiffOn_cubeClosed d hR).prod (uniqueDiffOn_univ.prod uniqueDiffOn_univ)) le_rfl).mono
    hsub)
  let B := max B₀ (max L₀ (1 : ℝ))
  refine ⟨B, by positivity, fun q hq ↦ (hB₀ q hq).trans (le_max_left B₀ (max L₀ (1 : ℝ))),
    fun q₁ hq₁ q₂ hq₂ ↦ ((convex_cubeClosed d R).prod ((convex_Icc (-K) K).prod
      (convex_closedBall 0 K))).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun q hq ↦
        ((hg.differentiableOn one_ne_zero q (hsub hq)).hasFDerivWithinAt).mono hsub)
      (fun q hq ↦ (hL₀ q hq).trans (le_trans (le_max_left L₀ (1 : ℝ))
        (le_max_right B₀ (max L₀ (1 : ℝ))))) hq₁ hq₂⟩

private lemma f_taylor_remainder_of_lip {d : ℕ} {R K L_F : ℝ} {F : Vec d → ℝ → Vec d → ℝ}
    (hF : ContDiffOn ℝ 2 (fun q : Vec d × ℝ × Vec d ↦ F q.1 q.2.1 q.2.2) (cubeUniv d R))
    (hlin : ∀ q ∈ cubeUniv d R, ∀ (Δs : ℝ) (Δp : Vec d),
      fderivWithin ℝ (fun q : Vec d × ℝ × Vec d ↦ F q.1 q.2.1 q.2.2) (cubeUniv d R)
        q (0, Δs, Δp) =
      deriv (fun t ↦ F q.1 t q.2.2) q.2.1 * Δs + ⟪gradient (fun p ↦ F q.1 q.2.1 p) q.2.2, Δp⟫_ℝ)
    (hL_nn : 0 ≤ L_F) (hLip_ds : ∀ q₁ ∈ cubeBox d R K, ∀ q₂ ∈ cubeBox d R K, |deriv (fun t ↦
        F q₂.1 t q₂.2.2) q₂.2.1 - deriv (fun t ↦ F q₁.1 t q₁.2.2) q₁.2.1| ≤ L_F * ‖q₂ - q₁‖)
    (hLip_gp : ∀ q₁ ∈ cubeBox d R K, ∀ q₂ ∈ cubeBox d R K, ‖gradient (fun p ↦ F q₂.1 q₂.2.1 p)
        q₂.2.2 - gradient (fun p ↦ F q₁.1 q₁.2.1 p) q₁.2.2‖ ≤ L_F * ‖q₂ - q₁‖)
    {x : Vec d} {s₁ s₂ : ℝ} {p₁ p₂ : Vec d} (hx : x ∈ cubeClosed d R) (hs₁ : s₁ ∈ Icc (-K) K)
    (hs₂ : s₂ ∈ Icc (-K) K) (hp₁ : p₁ ∈ closedBall (0 : Vec d) K)
    (hp₂ : p₂ ∈ closedBall (0 : Vec d) K) :
    |F x s₂ p₂ - F x s₁ p₁ - deriv (fun t ↦ F x t p₁) s₁ * (s₂ - s₁) -
        ⟪gradient (fun q ↦ F x s₁ q) p₁, p₂ - p₁⟫_ℝ| ≤
      2 * L_F * ((s₂ - s₁) ^ 2 + ‖p₂ - p₁‖ ^ 2) := by
  have hsub : cubeBox d R K ⊆ cubeUniv d R := fun _ hq ↦ ⟨hq.1, trivial, trivial⟩
  let Φ : Vec d × ℝ × Vec d → ℝ := fun q ↦ F q.1 q.2.1 q.2.2
  let ds : Vec d × ℝ × Vec d → ℝ := fun q ↦ deriv (fun t ↦ F q.1 t q.2.2) q.2.1
  let gp : Vec d × ℝ × Vec d → Vec d := fun q ↦ gradient (fun p ↦ F q.1 q.2.1 p) q.2.2
  let Δs := s₂ - s₁; let Δp := p₂ - p₁
  let γ : ℝ → Vec d × ℝ × Vec d := fun t ↦ (x, s₁ + t * Δs, p₁ + t • Δp)
  let ψ : ℝ → ℝ := fun t ↦ Φ (γ t) - t * (ds (x, s₁, p₁) * Δs + ⟪gp (x, s₁, p₁), Δp⟫_ℝ)
  have hq₁ : (x, s₁, p₁) ∈ cubeBox d R K := ⟨hx, hs₁, hp₁⟩
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cubeBox d R K := fun t ht ↦ ⟨hx,
    by simpa [γ, Δs, smul_eq_mul, show (1 - t) * s₁ + t * s₂ = s₁ + t * (s₂ - s₁) by ring] using
      (convex_Icc (-K) K) hs₁ hs₂ (sub_nonneg.2 ht.2) ht.1 (by ring),
    by convert (convex_closedBall (0 : Vec d) K) hp₁ hp₂
        (sub_nonneg.2 ht.2) ht.1 (by ring) using 1; ext i; simp [γ, Δp]; ring⟩
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ ((ds (γ t) - ds (x, s₁, p₁)) * Δs +
      ⟪gp (γ t) - gp (x, s₁, p₁), Δp⟫_ℝ) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hγ : HasDerivAt γ (0, Δs, Δp) t := by
      simpa using ((hasFDerivAt_const x t).prodMk
        (((hasFDerivAt_const s₁ t).add ((hasFDerivAt_id t).smul_const Δs)).prodMk
          ((hasFDerivAt_const p₁ t).add ((hasFDerivAt_id t).smul_const Δp)))).hasDerivAt
    have hcomp := ((hF.differentiableOn (by norm_num) (γ t)
      (hsub (hγ_mem t ht))).hasFDerivWithinAt).comp_hasDerivWithinAt t hγ.hasDerivWithinAt
      fun u hu ↦ hsub (hγ_mem u hu)
    refine (hcomp.sub (by
      simpa using ((hasDerivAt_id t).mul_const _).hasDerivWithinAt)).congr_deriv ?_
    change fderivWithin ℝ Φ (cubeUniv d R) (γ t) (0, Δs, Δp) -
        (ds (x, s₁, p₁) * Δs + ⟪gp (x, s₁, p₁), Δp⟫_ℝ) = _
    rw [hlin (γ t) (hsub (hγ_mem t ht)) Δs Δp, inner_sub_left]; dsimp only [ds, gp, γ]; ring
  have hψ_bd : ∀ t ∈ Ico (0 : ℝ) 1, ‖(ds (γ t) - ds (x, s₁, p₁)) * Δs +
      ⟪gp (γ t) - gp (x, s₁, p₁), Δp⟫_ℝ‖ ≤ 2 * L_F * (Δs ^ 2 + ‖Δp‖ ^ 2) := fun t ht ↦ by
    have hdiff_γ : ‖γ t - (x, s₁, p₁)‖ ≤ |Δs| + ‖Δp‖ := by
      rw [show γ t - (x, s₁, p₁) = ((0 : Vec d), (t * Δs, t • Δp)) from by ext <;> simp [γ]]
      exact (prod_zero_norm_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2.le)
        (by rw [norm_smul, Real.norm_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le))
    have h1a : |(ds (γ t) - ds (x, s₁, p₁)) * Δs| ≤ L_F * (|Δs| + ‖Δp‖) * |Δs| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hLip_ds _ hq₁ _ (hγ_mem t
        (Ico_subset_Icc_self ht))).trans (mul_le_mul_of_nonneg_left hdiff_γ hL_nn)) (abs_nonneg _)
    have h1b : |⟪gp (γ t) - gp (x, s₁, p₁), Δp⟫_ℝ| ≤ L_F * (|Δs| + ‖Δp‖) * ‖Δp‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((hLip_gp _ hq₁ _
        (hγ_mem t (Ico_subset_Icc_self ht))).trans (mul_le_mul_of_nonneg_left hdiff_γ hL_nn))
        (norm_nonneg _))
    have hsq : (|Δs| + ‖Δp‖) ^ 2 ≤ 2 * (Δs ^ 2 + ‖Δp‖ ^ 2) := by
      nlinarith only [sq_nonneg (|Δs| - ‖Δp‖), sq_abs Δs]
    rw [Real.norm_eq_abs]; exact (((abs_add_le _ _).trans (add_le_add h1a h1b)).trans_eq
      (by ring)).trans ((mul_le_mul_of_nonneg_left hsq hL_nn).trans_eq (by ring))
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hψ_deriv hψ_bd
  have hψ1 : ψ 1 = F x s₂ p₂ - (ds (x, s₁, p₁) * Δs + ⟪gp (x, s₁, p₁), Δp⟫_ℝ) := by
    simp [ψ, Φ, γ, Δs, Δp]
  rw [hψ1, (by simp [ψ, Φ, γ] : ψ 0 = F x s₁ p₁), Real.norm_eq_abs] at hmv
  convert hmv using 2; dsimp only [ds, gp, Δs, Δp]; ring

/-- Uniform bounds, Lipschitz continuity, and second-order Taylor remainder for a $C^2$ Hamiltonian
$F$ on the compact box `cubeClosed d R ×ˢ Icc (-K) K ×ˢ closedBall 0 K`. -/
theorem exists_F_bounds_on_cube_box (d : ℕ) {R : ℝ} (hR : 0 < R)
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ)) (K : ℝ) :
    ∃ B₀ > 0, ∃ B₁ > 0, ∃ L_F > 0,
      (∀ (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (p : EuclideanSpace ℝ (Fin d)),
        x ∈ cubeClosed d R → s ∈ Icc (-K) K → p ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) K →
        |F x s p| ≤ B₀ ∧ |deriv (fun t ↦ F x t p) s| ≤ B₁ ∧
          ‖gradient (fun q ↦ F x s q) p‖ ≤ B₁) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin d)),
        x ∈ cubeClosed d R → s₁ ∈ Icc (-K) K → s₂ ∈ Icc (-K) K →
        p₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) K →
        p₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) K →
        |F x s₂ p₂ - F x s₁ p₁| ≤ L_F * (|s₂ - s₁| + ‖p₂ - p₁‖) ∧
        |deriv (fun t ↦ F x t p₂) s₂ - deriv (fun t ↦ F x t p₁) s₁| ≤
          L_F * (|s₂ - s₁| + ‖p₂ - p₁‖) ∧
        ‖gradient (fun q ↦ F x s₂ q) p₂ - gradient (fun q ↦ F x s₁ q) p₁‖ ≤
          L_F * (|s₂ - s₁| + ‖p₂ - p₁‖) ∧
        |F x s₂ p₂ - F x s₁ p₁ - deriv (fun t ↦ F x t p₁) s₁ * (s₂ - s₁) -
            ⟪gradient (fun q ↦ F x s₁ q) p₁, p₂ - p₁⟫_ℝ| ≤
          2 * L_F * ((s₂ - s₁) ^ 2 + ‖p₂ - p₁‖ ^ 2)) := by
  obtain ⟨hcd_ds, hcd_gp, hlin⟩ := contDiffOn_partial_derivatives hR hF
  obtain ⟨B₀, hB₀p, hB₀, hL₀⟩ := bound_and_lip_of_contDiffOn_cubeBox hR K (hF.of_le (by norm_num))
  obtain ⟨Bds, hBdsp, hBds, hLds⟩ := bound_and_lip_of_contDiffOn_cubeBox hR K hcd_ds
  obtain ⟨Bgp, _, hBgp, hLgp⟩ := bound_and_lip_of_contDiffOn_cubeBox hR K hcd_gp
  let B₁ := max Bds Bgp; let L_F := max B₀ B₁; have hL_Fp : 0 < L_F := lt_max_of_lt_left hB₀p
  have hLip_ds : ∀ q₁ ∈ cubeBox d R K, ∀ q₂ ∈ cubeBox d R K, |deriv (fun t ↦ F q₂.1 t q₂.2.2)
      q₂.2.1 - deriv (fun t ↦ F q₁.1 t q₁.2.2) q₁.2.1| ≤ L_F * ‖q₂ - q₁‖ := fun q₁ h₁ q₂ h₂ ↦
    (Real.norm_eq_abs _ ▸ hLds q₁ h₁ q₂ h₂).trans (mul_le_mul_of_nonneg_right
      ((le_max_left Bds Bgp).trans (le_max_right B₀ B₁)) (norm_nonneg _))
  have hLip_gp : ∀ q₁ ∈ cubeBox d R K, ∀ q₂ ∈ cubeBox d R K, ‖gradient (fun p ↦ F q₂.1 q₂.2.1 p)
      q₂.2.2 - gradient (fun p ↦ F q₁.1 q₁.2.1 p) q₁.2.2‖ ≤ L_F * ‖q₂ - q₁‖ := fun q₁ h₁ q₂ h₂ ↦
    (hLgp q₁ h₁ q₂ h₂).trans (mul_le_mul_of_nonneg_right
      ((le_max_right Bds Bgp).trans (le_max_right B₀ B₁)) (norm_nonneg _))
  refine ⟨B₀, hB₀p, B₁, lt_max_of_lt_left hBdsp, L_F, hL_Fp, fun x s p hx hs hp ↦
    ⟨Real.norm_eq_abs _ ▸ hB₀ (x, s, p) ⟨hx, hs, hp⟩,
      (Real.norm_eq_abs _ ▸ hBds (x, s, p) ⟨hx, hs, hp⟩).trans (le_max_left _ _),
      (hBgp (x, s, p) ⟨hx, hs, hp⟩).trans (le_max_right _ _)⟩,
    fun x s₁ s₂ p₁ p₂ hx hs₁ hs₂ hp₁ hp₂ ↦ ?_⟩
  have hq₁ : (x, s₁, p₁) ∈ cubeBox d R K := ⟨hx, hs₁, hp₁⟩
  have hq₂ : (x, s₂, p₂) ∈ cubeBox d R K := ⟨hx, hs₂, hp₂⟩
  have hnd : ‖(x, s₂, p₂) - (x, s₁, p₁)‖ ≤ |s₂ - s₁| + ‖p₂ - p₁‖ := by
    rw [show (x, s₂, p₂) - (x, s₁, p₁) = ((0 : Vec d), (s₂ - s₁, p₂ - p₁)) from
      Prod.ext (sub_self x) rfl]; exact prod_zero_norm_le _ _
  have hl0 := Real.norm_eq_abs _ ▸ hL₀ (x, s₁, p₁) hq₁ (x, s₂, p₂) hq₂
  exact ⟨(hl0.trans (mul_le_mul_of_nonneg_right (le_max_left B₀ B₁) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hnd hL_Fp.le),
    (hLip_ds _ hq₁ _ hq₂).trans (mul_le_mul_of_nonneg_left hnd hL_Fp.le),
    (hLip_gp _ hq₁ _ hq₂).trans (mul_le_mul_of_nonneg_left hnd hL_Fp.le),
    f_taylor_remainder_of_lip hF hlin hL_Fp.le hLip_ds hLip_gp hx hs₁ hs₂ hp₁ hp₂⟩

end HamiltonianCalculus

/-! ### Section 4.3: Cost Functional, Fréchet Derivative, and Riesz Gradient -/

section CostFunctionalDefinitions

/-- The convexification cost functional $J_{\lambda,\beta,\eta}(u)$ (`\eqref{Jdef}`):
$$J_{\lambda,\beta,\eta}(u) = \int_\Omega e^{2\lambda((z + r)/b)^\beta}
  |-\epsilon_0 \Delta u + F(\mathbf{x}, u, \nabla u)|^2\, d\mathbf{x}
  + \eta \|u\|_{H^p(\Omega)}^2.$$ -/
def costFunctional (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : HpSpace d R p) : ℝ :=
  (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
    (-eps0 * Δ (sobolevC2Rep d R hR p hp u) x +
      F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x)) ^ 2) +
  eta * ‖u‖ ^ 2

/-- Defining formula for `costFunctional`. -/
theorem costFunctional_def (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (u : HpSpace d R p) :
    costFunctional d R hR p hp lam beta r b eps0 eta F u =
      (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        (-eps0 * Δ (sobolevC2Rep d R hR p hp u) x +
          F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x)) ^ 2) +
      eta * ‖u‖ ^ 2 := by rfl

/-- Nonnegativity of `costFunctional` whenever $\eta \ge 0$. -/
theorem costFunctional_nonneg (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ) (heta : 0 ≤ eta)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (u : HpSpace d R p) :
    0 ≤ costFunctional d R hR p hp lam beta r b eps0 eta F u := by
  rw [costFunctional_def]
  exact add_nonneg (setIntegral_nonneg (cubeOpen d R).isOpen.measurableSet fun x _ ↦
    mul_nonneg (carlemanWeight_pos d lam beta r b x).le (sq_nonneg _))
    (mul_nonneg heta (sq_nonneg _))

/-- Pointwise nonlinear PDE residual $-\epsilon_0 \Delta u + F(\mathbf{x}, u, \nabla u)$ of a
function `u : HpSpace d R p`. -/
def costResidual (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (eps0 : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : HpSpace d R p) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -eps0 * Δ (sobolevC2Rep d R hR p hp u) x +
    F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x)

/-- Pointwise evaluation formula for `costResidual`. -/
theorem costResidual_apply (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (eps0 : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : HpSpace d R p) (x : EuclideanSpace ℝ (Fin d)) :
    costResidual d R hR p hp eps0 F u x =
      -eps0 * Δ (sobolevC2Rep d R hR p hp u) x +
        F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x) := by
  rfl

/-- Pointwise linearized PDE residual
$-\epsilon_0 \Delta h + \partial_s F(\mathbf{x}, u, \nabla u) h +
\nabla_{\mathbf{p}} F(\mathbf{x}, u, \nabla u) \cdot \nabla h$. -/
def costLinResidual (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (eps0 : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u h : HpSpace d R p) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -eps0 * Δ (sobolevC2Rep d R hR p hp h) x +
    deriv (fun t ↦ F x t (gradient (sobolevC2Rep d R hR p hp u) x))
      (sobolevC2Rep d R hR p hp u x) * (sobolevC2Rep d R hR p hp h x) +
    ⟪gradient (fun q ↦ F x (sobolevC2Rep d R hR p hp u x) q)
        (gradient (sobolevC2Rep d R hR p hp u) x),
      gradient (sobolevC2Rep d R hR p hp h) x⟫_ℝ

/-- Pointwise evaluation formula for `costLinResidual`. -/
theorem costLinResidual_apply (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (eps0 : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u h : HpSpace d R p) (x : EuclideanSpace ℝ (Fin d)) :
    costLinResidual d R hR p hp eps0 F u h x =
      -eps0 * Δ (sobolevC2Rep d R hR p hp h) x +
        deriv (fun t ↦ F x t (gradient (sobolevC2Rep d R hR p hp u) x))
          (sobolevC2Rep d R hR p hp u x) * (sobolevC2Rep d R hR p hp h x) +
        ⟪gradient (fun q ↦ F x (sobolevC2Rep d R hR p hp u x) q)
            (gradient (sobolevC2Rep d R hR p hp u) x),
          gradient (sobolevC2Rep d R hR p hp h) x⟫_ℝ := by
  rfl

/-- Expressing `costFunctional` in terms of `costResidual`. -/
theorem costFunctional_eq_costResidual (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (u : HpSpace d R p) :
    costFunctional d R hR p hp lam beta r b eps0 eta F u =
      (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        costResidual d R hR p hp eps0 F u x ^ 2) + eta * ‖u‖ ^ 2 := by
  rfl

section ResidualHelpers
variable {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} (p : ℕ) (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)

private lemma continuousOn_costResidual (hR : 0 < R) (eps0 : ℝ) {F : Vec d → ℝ → Vec d → ℝ}
    (hF : ContDiffOn ℝ 2 (fun q : Vec d × ℝ × Vec d ↦ F q.1 q.2.1 q.2.2) (cubeUniv d R))
    (u : HpSpace d R p) :
    ContinuousOn (costResidual d R hR p hp eps0 F u) (cubeOpen d R : Set (Vec d)) :=
  (continuousOn_const.mul (continuousOn_laplacian_sobolevC2Rep hR u)).add
    (hF.continuousOn.comp (continuousOn_sobolevTriple hR u) fun _ hx ↦
      ⟨cubeOpen_subset_cubeClosed d R hx, trivial, trivial⟩)

private lemma continuousOn_costLinResidual (hR : 0 < R) (eps0 : ℝ) {F : Vec d → ℝ → Vec d → ℝ}
    (hF : ContDiffOn ℝ 2 (fun q : Vec d × ℝ × Vec d ↦ F q.1 q.2.1 q.2.2) (cubeUniv d R))
    (u h : HpSpace d R p) :
    ContinuousOn (costLinResidual d R hR p hp eps0 F u h) (cubeOpen d R : Set (Vec d)) := by
  obtain ⟨hcd_ds, hcd_gp, _⟩ := contDiffOn_partial_derivatives hR hF
  have hm : MapsTo (fun x : Vec d ↦ (x, sobolevC2Rep d R hR p hp u x,
      gradient (sobolevC2Rep d R hR p hp u) x)) (cubeOpen d R : Set (Vec d)) (cubeUniv d R) :=
    fun _ hx ↦ ⟨cubeOpen_subset_cubeClosed d R hx, trivial, trivial⟩
  exact ((continuousOn_const.mul (continuousOn_laplacian_sobolevC2Rep hR h)).add
    ((hcd_ds.continuousOn.comp (continuousOn_sobolevTriple hR u) hm).mul
      ((contDiffOn_sobolevC2Rep d R hR p hp h).continuousOn.mono
        (cubeOpen_subset_cubeClosed d R)))).add
    ((hcd_gp.continuousOn.comp (continuousOn_sobolevTriple hR u) hm).inner
      (continuousOn_gradient_sobolevC2Rep hR h))

/-- Uniform pointwise bounds for `costResidual` and `costLinResidual` on `closedBall 0 M`. -/
theorem exists_costResidual_bound (hR : 0 < R) (eps0 : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ B_A > 0, ∃ C_L > 0, ∀ u : HpSpace d R p, ‖u‖ ≤ M →
      (∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
        |costResidual d R hR p hp eps0 F u x| ≤ B_A) ∧
      (∀ h : HpSpace d R p, ∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
        |costLinResidual d R hR p hp eps0 F u h x| ≤ C_L * ‖h‖) := by
  obtain ⟨C_emb, hC_emb, hsob⟩ := exists_sobolev_c2_and_laplacian_bound d R hR p hp
  obtain ⟨B₀, _, B₁, _, _, _, hF_bdd, _⟩ := exists_F_bounds_on_cube_box d hR hF (C_emb * M)
  refine ⟨|eps0| * (d : ℝ) * C_emb * M + B₀, by positivity,
    |eps0| * (d : ℝ) * C_emb + 2 * B₁ * C_emb, by positivity, fun u hu ↦ ?_⟩
  have hFu := fun x (hx : x ∈ (cubeOpen d R : Set (Vec d))) ↦
    hF_bdd x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x)
      (cubeOpen_subset_cubeClosed d R hx)
      (abs_le.1 ((hsob u x hx).1.trans (mul_le_mul_of_nonneg_left hu hC_emb.le)))
      (mem_closedBall_zero_iff.2
        ((hsob u x hx).2.1.trans (mul_le_mul_of_nonneg_left hu hC_emb.le)))
  refine ⟨fun x hx ↦ (abs_add_le _ _).trans ?_, fun h x hx ↦ ?_⟩
  · rw [abs_mul, abs_neg]
    exact (add_le_add (mul_le_mul_of_nonneg_left ((hsob u x hx).2.2.trans
      (mul_le_mul_of_nonneg_left hu (by positivity))) (abs_nonneg _))
      (hFu x hx).1).trans_eq (by ring)
  · have hh := hsob h x hx; have hF1 := hFu x hx
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul, abs_neg, abs_mul]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh.2.2 (abs_nonneg _))
      (mul_le_mul hF1.2.1 hh.1 (abs_nonneg _) (by positivity)))
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hF1.2.2 hh.2.1 (norm_nonneg _) (by positivity)))).trans_eq (by ring)

/-- Integrability of the weighted squared PDE residual over `cubeOpen d R`. -/
theorem integrableOn_costResidual_sq (hR : 0 < R) (lam beta r b eps0 : ℝ) (hbeta : 1 < beta)
    (hr : R + 1 < r) (hb : R + r < b)
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (u : HpSpace d R p) : IntegrableOn (fun x ↦ carlemanWeight d lam beta r b x *
      costResidual d R hR p hp eps0 F u x ^ 2)
      (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) volume := by
  obtain ⟨B_A, _, _, _, hres⟩ := exists_costResidual_bound p hp hR eps0 hF ‖u‖ (norm_nonneg u)
  refine integrableOn_cubeOpen_of_continuousOn_bounded
    (((continuousOn_carlemanWeight d lam beta r b hr hb hR).mono
      (cubeOpen_subset_cubeClosed d R)).mul ((continuousOn_costResidual p hp hR eps0 hF u).pow 2))
    (Real.exp (2 * |lam|) * B_A ^ 2) fun x hx ↦ ?_
  rw [abs_mul, abs_of_nonneg (carlemanWeight_pos d lam beta r b x).le, abs_sq]
  exact mul_le_mul (carlemanWeight_bounds d lam beta r b hR (zero_lt_one.trans hbeta) hr hb
    (cubeOpen_subset_cubeClosed d R hx)).2 ((sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) ((hres u le_rfl).1 x hx) 2))
    (sq_nonneg _) (Real.exp_pos _).le

private lemma costDeriv_integrand_pt_bound (hR : 0 < R) (lam beta r b eps0 : ℝ) (hbeta : 1 < beta)
    (hr : R + 1 < r) (hb : R + r < b) {F : Vec d → ℝ → Vec d → ℝ} {B_A C_L : ℝ}
    (u h : HpSpace d R p)
    (hres : (∀ x ∈ (cubeOpen d R : Set (Vec d)), |costResidual d R hR p hp eps0 F u x| ≤ B_A) ∧
      (∀ h' : HpSpace d R p, ∀ x ∈ (cubeOpen d R : Set (Vec d)),
        |costLinResidual d R hR p hp eps0 F u h' x| ≤ C_L * ‖h'‖))
    {x : Vec d} (hx : x ∈ (cubeOpen d R : Set (Vec d))) :
    |carlemanWeight d lam beta r b x * costResidual d R hR p hp eps0 F u x *
        costLinResidual d R hR p hp eps0 F u h x| ≤ Real.exp (2 * |lam|) * B_A * C_L * ‖h‖ := by
  have hw := (carlemanWeight_bounds d lam beta r b hR (zero_lt_one.trans hbeta) hr hb
    (cubeOpen_subset_cubeClosed d R hx)).2
  rw [abs_mul, abs_mul, abs_of_nonneg (carlemanWeight_pos d lam beta r b x).le]
  exact (mul_le_mul (mul_le_mul hw (hres.1 x hx) (abs_nonneg _) (Real.exp_pos _).le)
    (hres.2 h x hx) (abs_nonneg _)
    (mul_nonneg (Real.exp_pos _).le ((abs_nonneg _).trans (hres.1 x hx)))).trans_eq (by ring)

/-- Integrability of the derivative integral term over `cubeOpen d R`. -/
theorem integrableOn_costDeriv_integrand (hR : 0 < R) (lam beta r b eps0 : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b)
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (u h : HpSpace d R p) : IntegrableOn (fun x ↦ carlemanWeight d lam beta r b x *
      costResidual d R hR p hp eps0 F u x * costLinResidual d R hR p hp eps0 F u h x)
      (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) volume := by
  obtain ⟨B_A, _, C_L, _, hres⟩ := exists_costResidual_bound p hp hR eps0 hF ‖u‖ (norm_nonneg u)
  exact integrableOn_cubeOpen_of_continuousOn_bounded
    ((((continuousOn_carlemanWeight d lam beta r b hr hb hR).mono
      (cubeOpen_subset_cubeClosed d R)).mul (continuousOn_costResidual p hp hR eps0 hF u)).mul
      (continuousOn_costLinResidual p hp hR eps0 hF u h))
    (Real.exp (2 * |lam|) * B_A * C_L * ‖h‖) fun x hx ↦
      costDeriv_integrand_pt_bound p hp hR lam beta r b eps0 hbeta hr hb u h (hres u le_rfl) hx

end ResidualHelpers

section CostDerivAndRiesz

variable (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
  (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ)
  (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
    F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
  (hr : R + 1 < r) (hb : R + r < b) (hbeta : 1 < beta)

/-- The Fréchet derivative $DJ_{\lambda,\beta,\eta}(u) \in (H^p(\Omega))^*$ (`\eqref{DJ}`)
as a continuous linear functional on `HpSpace d R p`. -/
def costFunctionalDeriv (u : HpSpace d R p) : HpSpace d R p →L[ℝ] ℝ :=
  let hbd := exists_costResidual_bound p hp hR eps0 hF ‖u‖ (norm_nonneg u)
  let B_A := Classical.choose hbd; let C_L := Classical.choose (Classical.choose_spec hbd).2
  let M_op := 2 * Real.exp (2 * |lam|) * B_A * C_L *
      volume.real (cubeOpen d R : Set (Vec d)) + 2 * |eta| * ‖u‖
  let w := carlemanWeight d lam beta r b; let A := costResidual d R hR p hp eps0 F u
  let L := costLinResidual d R hR p hp eps0 F u
  LinearMap.mkContinuous
    { toFun := fun h ↦ 2 * (∫ x in cubeOpen d R, w x * A x * L h x) + 2 * eta * ⟪u, h⟫_ℝ
      map_add' := fun h₁ h₂ ↦ by
        have hadd : ∀ x ∈ (cubeOpen d R : Set (Vec d)),
            w x * A x * L (h₁ + h₂) x = w x * A x * L h₁ x + w x * A x * L h₂ x := fun x hx ↦ by
          have hg : gradient (sobolevC2Rep d R hR p hp (h₁ + h₂)) x =
              gradient (sobolevC2Rep d R hR p hp h₁) x +
                gradient (sobolevC2Rep d R hR p hp h₂) x := by
            rw [map_add]; exact TauCeti.gradient_add
              ((contDiffAt_sobolevC2Rep hp h₁ hx).differentiableAt (by norm_num))
              ((contDiffAt_sobolevC2Rep hp h₂ hx).differentiableAt (by norm_num))
          dsimp only [L, costLinResidual]
          rw [laplacian_sobolevC2Rep_add h₁ h₂ hx, hg, map_add, Pi.add_apply, inner_add_right]
          ring
        rw [setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet hadd,
          MeasureTheory.integral_add
            (integrableOn_costDeriv_integrand p hp hR lam beta r b eps0 hbeta hr hb hF u h₁)
            (integrableOn_costDeriv_integrand p hp hR lam beta r b eps0 hbeta hr hb hF u h₂),
          inner_add_right]; ring
      map_smul' := fun c h ↦ by
        have hsm : ∀ x ∈ (cubeOpen d R : Set (Vec d)),
            w x * A x * L (c • h) x = c * (w x * A x * L h x) := fun x hx ↦ by
          have hg : gradient (sobolevC2Rep d R hR p hp (c • h)) x =
              c • gradient (sobolevC2Rep d R hR p hp h) x := by
            rw [map_smul]; simpa using
              TauCeti.gradient_const_smul (f := sobolevC2Rep d R hR p hp h) c
          dsimp only [L, costLinResidual]
          rw [laplacian_sobolevC2Rep_smul c h hx, hg, map_smul, Pi.smul_apply, smul_eq_mul,
            inner_smul_right]; ring
        rw [setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet hsm,
          MeasureTheory.integral_const_mul, inner_smul_right, RingHom.id_apply, smul_eq_mul]
        ring }
    M_op
    (fun h ↦ by
      have hint := abs_setIntegral_cubeOpen_le fun x hx ↦
        costDeriv_integrand_pt_bound p hp hR lam beta r b eps0 hbeta hr hb u h
          ((Classical.choose_spec (Classical.choose_spec hbd).2).2 u le_rfl) hx
      rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two, abs_mul, abs_mul, abs_two]
      exact (add_le_add (mul_le_mul_of_nonneg_left hint two_pos.le)
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u h) (by positivity))).trans_eq
        (by dsimp only [M_op]; ring))

/-- Expressing `costFunctionalDeriv` in terms of `costResidual` and `costLinResidual`. -/
theorem costFunctionalDeriv_eq_costResidual (u h : HpSpace d R p) :
    costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u h =
      2 * (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        costResidual d R hR p hp eps0 F u x * costLinResidual d R hR p hp eps0 F u h x) +
      2 * eta * ⟪u, h⟫_ℝ := by
  simp only [costFunctionalDeriv, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Explicit formula `\eqref{DJ}` for `costFunctionalDeriv` evaluated at `h : HpSpace d R p`. -/
theorem costFunctionalDeriv_apply (u h : HpSpace d R p) :
    costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u h =
      2 * (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        (-eps0 * Δ (sobolevC2Rep d R hR p hp u) x +
          F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x)) *
        (-eps0 * Δ (sobolevC2Rep d R hR p hp h) x +
          deriv (fun t ↦ F x t (gradient (sobolevC2Rep d R hR p hp u) x))
            (sobolevC2Rep d R hR p hp u x) * (sobolevC2Rep d R hR p hp h x) +
          ⟪gradient (fun q ↦ F x (sobolevC2Rep d R hR p hp u x) q)
              (gradient (sobolevC2Rep d R hR p hp u) x),
            gradient (sobolevC2Rep d R hR p hp h) x⟫_ℝ)) +
      2 * eta * ⟪u, h⟫_ℝ :=
  costFunctionalDeriv_eq_costResidual d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u h

/-- When `u` is a classical solution of the viscous PDE $-\epsilon_0 \Delta u + F(\mathbf{x}, u,
\nabla u) = 0$ in $\Omega$, `costFunctional` and `costFunctionalDeriv` reduce to the $H^p(\Omega)$
regularization terms. -/
theorem costFunctional_and_deriv_of_pde (u : HpSpace d R p)
    (hu_pde : ∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
      -eps0 * Δ (sobolevC2Rep d R hR p hp u) x +
        F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x) = 0) :
    costFunctional d R hR p hp lam beta r b eps0 eta F u = eta * ‖u‖ ^ 2 ∧
      ∀ h : HpSpace d R p,
        costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u h =
          2 * eta * ⟪u, h⟫_ℝ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [costFunctional_def]
    have hz : ∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        (-eps0 * Δ (sobolevC2Rep d R hR p hp u) x +
          F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x)) ^ 2 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hu_pde x hx]; ring
    rw [hz, zero_add]
  · rw [costFunctionalDeriv_apply]
    have hz : ∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        (-eps0 * Δ (sobolevC2Rep d R hR p hp u) x +
          F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x)) *
        (-eps0 * Δ (sobolevC2Rep d R hR p hp h) x +
          deriv (fun t ↦ F x t (gradient (sobolevC2Rep d R hR p hp u) x))
            (sobolevC2Rep d R hR p hp u x) * (sobolevC2Rep d R hR p hp h x) +
          ⟪gradient (fun q ↦ F x (sobolevC2Rep d R hR p hp u x) q)
              (gradient (sobolevC2Rep d R hR p hp u) x),
            gradient (sobolevC2Rep d R hR p hp h) x⟫_ℝ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hu_pde x hx]; ring
    rw [hz, mul_zero, zero_add]

/-- **Remark 4.2 (`\label{rem 4.2}`)**: The Riesz representative
$J'_{\lambda,\beta,\eta}(u) \in H_0$ of the restriction of $DJ_{\lambda,\beta,\eta}(u)$ to
$H_0$. -/
def rieszGradient (u : HpSpace d R p) : testSubspace d R hR p hp :=
  (InnerProductSpace.toDual ℝ (testSubspace d R hR p hp)).symm
    ((costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u).comp
      (testSubspace d R hR p hp).subtypeL)

/-- Defining Riesz duality identity for `rieszGradient`. -/
theorem rieszGradient_def (u : HpSpace d R p) :
    rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u =
      (InnerProductSpace.toDual ℝ (testSubspace d R hR p hp)).symm
        ((costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u).comp
          (testSubspace d R hR p hp).subtypeL) := by rfl

/-- **Remark 4.2 (`\label{rem 4.2}`)**: Inner-product characterization
$\langle J'_{\lambda,\beta,\eta}(u), h \rangle_{H^p(\Omega)} = DJ_{\lambda,\beta,\eta}(u) h$
for all $h \in H_0$. -/
@[simp]
theorem inner_rieszGradient (u : HpSpace d R p) (h : testSubspace d R hR p hp) :
    ⟪(rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u : HpSpace d R p),
        (h : HpSpace d R p)⟫_ℝ =
      costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u h := by
  change ⟪rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u, h⟫_ℝ = _
  rw [rieszGradient_def, InnerProductSpace.toDual_symm_apply]; rfl

/-- Uniqueness of the Riesz representative `rieszGradient` in $H_0$. -/
theorem rieszGradient_unique (u : HpSpace d R p) (g : testSubspace d R hR p hp)
    (hg : ∀ h : testSubspace d R hR p hp,
      ⟪(g : HpSpace d R p), (h : HpSpace d R p)⟫_ℝ =
        costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u h) :
    g = rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u :=
  ext_inner_right ℝ fun h ↦ by
    change ⟪(g : HpSpace d R p), (h : HpSpace d R p)⟫_ℝ =
      ⟪(rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u : HpSpace d R p),
        (h : HpSpace d R p)⟫_ℝ
    rw [hg h, inner_rieszGradient]

/-- Norm control on `rieszGradient` differences via `costFunctionalDeriv` differences. -/
theorem norm_rieszGradient_sub_le (u₁ u₂ : HpSpace d R p) :
    ‖rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u₁ -
        rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u₂‖ ≤
      ‖costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u₁ -
        costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u₂‖ := by
  rw [rieszGradient_def, rieszGradient_def, ← map_sub, LinearIsometryEquiv.norm_map,
    ← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by simp))

end CostDerivAndRiesz

end CostFunctionalDefinitions

end Papers.arxiv_2104_05870
