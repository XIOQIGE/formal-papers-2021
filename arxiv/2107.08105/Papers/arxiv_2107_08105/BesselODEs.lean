module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Protopapas, "Irrotational
   Stokes flow in three system of coordinates", arXiv:2107.08105,
   https://arxiv.org/abs/2107.08105. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Papers.arxiv_2107_08105.RotationalStokes
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# ODE Reductions, Bessel Eigenmodes, and Harmonic Oscillator Solutions

Complete solutions of the three ordinary differential equations arising from separation and
R-separation of the axisymmetric Stokes operator `E² ψ = 0` in Eleftherios Protopapas,
*Irrotational Stokes flow in three system of coordinates* (`arXiv:2107.08105`).

## Main declarations

* `Papers.arxiv_2107_08105.modBesselMode1`: `x ↦ x * Real.besselI 1 (n * x)` (Appendix A).
* `Papers.arxiv_2107_08105.modBesselMode2`: `x ↦ x * Real.besselK 1 (n * x)` (Appendix A).
* `Papers.arxiv_2107_08105.besselMode1`: `x ↦ x * Real.besselJ 1 (n * x)` (Appendix B).
* `Papers.arxiv_2107_08105.besselMode2`: `x ↦ x * Real.besselYInt 1 (n * x)` (Appendix B).
* `Papers.arxiv_2107_08105.stokesModBesselODE_iff`: forward/backward substitution `y(x) = x u(nx)`
  transforming `x² y'' - x y' - n² x² y = 0` into the modified Bessel equation of order 1.
* `Papers.arxiv_2107_08105.stokesBesselODE_iff`: forward/backward substitution `y(x) = x u(nx)`
  transforming `x² y'' - x y' + n² x² y = 0` into Bessel's equation of order 1.
* `Papers.arxiv_2107_08105.stokesModBesselODE_iff_existsUnique_linearComb`: complete general
  solution of `x² y'' - x y' - n² x² y = 0` on `(0, ∞)` as `c₁ x I₁(nx) + c₂ x K₁(nx)`.
* `Papers.arxiv_2107_08105.stokesBesselODE_iff_existsUnique_linearComb`: complete general
  solution of `x² y'' - x y' + n² x² y = 0` on `(0, ∞)` as `c₁ x J₁(nx) + c₂ x Y₁(nx)`.
* `Papers.arxiv_2107_08105.harmonicODE_iff_existsUnique_linearComb`: complete general solution of
  `N'' + n² N = 0` on `ℝ` as `c₁ cos(n ν) + c₂ sin(n ν)`.

## Source correspondence

* Section 3 (`\eqref{eqn: paraxwriM}`, `\eqref{eqn: paraxwriN}`, `\eqref{eqn: Mxwripara}`,
  `\eqref{eqn: Nxwripara}`), Section 4 (`\eqref{eqn: Mxwritang}`, `\eqref{eqn: Nxwritang}`),
  Section 5 (`\eqref{eqn: Mxwricardio}`, `\eqref{eqn: Nxwrixcardio}`):
  - `stokesModBesselODE_iff_existsUnique_linearComb`, `stokesBesselODE_iff_existsUnique_linearComb`,
    `harmonicODE_iff_existsUnique_linearComb`.
* Appendix A (`x² y'' - x y' - n² x² y = 0`): `stokesModBesselODE_iff`,
  `modBesselMode1_solves_ode`, `modBesselMode2_solves_ode`, `wronskian_modBesselMode`,
  `stokesModBesselODE_iff_existsUnique_linearComb`.
* Appendix B (`x² y'' - x y' + n² x² y = 0`): `stokesBesselODE_iff`, `besselMode1_solves_ode`,
  `besselMode2_solves_ode`, `wronskian_besselMode`, `stokesBesselODE_iff_existsUnique_linearComb`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2107_08105

/-! ### 1. Eigenmode Definitions and Smoothness -/

/-- Modified Bessel eigenmode of the first kind `x ↦ x * I₁(n * x)` (Appendix A). -/
def modBesselMode1 (n x : ℝ) : ℝ := x * Real.besselI 1 (n * x)

/-- Definitional unfolding of `modBesselMode1`. -/
theorem modBesselMode1_def (n x : ℝ) : modBesselMode1 n x = x * Real.besselI 1 (n * x) := rfl

/-- Modified Bessel eigenmode of the second kind `x ↦ x * K₁(n * x)` (Appendix A). -/
def modBesselMode2 (n x : ℝ) : ℝ := x * Real.besselK 1 (n * x)

/-- Definitional unfolding of `modBesselMode2`. -/
theorem modBesselMode2_def (n x : ℝ) : modBesselMode2 n x = x * Real.besselK 1 (n * x) := rfl

/-- Bessel eigenmode of the first kind `x ↦ x * J₁(n * x)` (Appendix B). -/
def besselMode1 (n x : ℝ) : ℝ := x * Real.besselJ 1 (n * x)

/-- Definitional unfolding of `besselMode1`. -/
theorem besselMode1_def (n x : ℝ) : besselMode1 n x = x * Real.besselJ 1 (n * x) := rfl

/-- Bessel eigenmode of the second kind `x ↦ x * Y₁(n * x)` (Appendix B). -/
def besselMode2 (n x : ℝ) : ℝ := x * Real.besselYInt 1 (n * x)

/-- Definitional unfolding of `besselMode2`. -/
theorem besselMode2_def (n x : ℝ) : besselMode2 n x = x * Real.besselYInt 1 (n * x) := rfl

private lemma differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ (deriv f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  refine (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt).comp x
    hfd).congr_of_eventuallyEq ?_
  filter_upwards [(hf.of_le (by exact_mod_cast le_top : (2 : ℕ∞) ≤ ∞)).eventually
    (by simp)] with p hp
  exact ((hp.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt).deriv

/-- `modBesselMode1 n` is `C^∞` on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_modBesselMode1 (n : ℝ) : ContDiff ℝ ∞ (modBesselMode1 n) := by
  have heq : modBesselMode1 n = fun x ↦ x * Real.besselI ((1 : ℤ) : ℝ) (n * x) := by
    ext x; rw [modBesselMode1_def]; norm_num
  rw [heq]
  exact contDiff_id.mul ((Real.contDiff_besselI_int 1).comp (contDiff_const.mul contDiff_id))

/-- `besselMode1 n` is `C^∞` on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_besselMode1 (n : ℝ) : ContDiff ℝ ∞ (besselMode1 n) := by
  have heq : besselMode1 n = fun x ↦ x * Real.besselJ ((1 : ℤ) : ℝ) (n * x) := by
    ext x; rw [besselMode1_def]; norm_num
  rw [heq]
  exact contDiff_id.mul ((Real.contDiff_besselJ_int 1).comp (contDiff_const.mul contDiff_id))

/-- `modBesselMode2 n` is `C^∞` at every `x > 0` when `n > 0`. -/
theorem contDiffAt_modBesselMode2 {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (modBesselMode2 n) x := by
  have heq : modBesselMode2 n = fun s ↦ s * Real.besselK 1 (n * s) :=
    funext fun s ↦ modBesselMode2_def n s
  rw [heq]
  have hK := (Real.contDiffOn_besselK_Ioi 1).contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hn hx))
  exact contDiffAt_id.mul (hK.comp x (contDiffAt_const.mul contDiffAt_id))

/-- `besselMode2 n` is `C^∞` at every `x > 0` when `n > 0`. -/
theorem contDiffAt_besselMode2 {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (besselMode2 n) x := by
  have heq : besselMode2 n = fun s ↦ s * Real.besselYInt 1 (n * s) :=
    funext fun s ↦ besselMode2_def n s
  rw [heq]
  have hY := Real.contDiffAt_besselYInt 1 (mul_pos hn hx)
  exact contDiffAt_id.mul (hY.comp x (contDiffAt_const.mul contDiffAt_id))

/-! ### 2. Scaling Chain Rule Lemma for `y(x) = x * u(n * x)` -/

private lemma hasDeriv_scale_mul {u : ℝ → ℝ} {n x : ℝ}
    (hu1 : DifferentiableAt ℝ u (n * x)) (hu2 : DifferentiableAt ℝ (deriv u) (n * x))
    (hu1_nhd : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ u (n * s)) :
    let y : ℝ → ℝ := fun s ↦ s * u (n * s)
    DifferentiableAt ℝ y x ∧
    deriv y x = u (n * x) + n * x * deriv u (n * x) ∧
    DifferentiableAt ℝ (deriv y) x ∧
    deriv (deriv y) x = 2 * n * deriv u (n * x) + n ^ 2 * x * deriv (deriv u) (n * x) := by
  intro y
  have hscale : HasDerivAt (fun s ↦ n * s) n x :=
    ((hasDerivAt_id' x).const_mul n).congr_deriv (by ring)
  have hu_comp : HasDerivAt (fun s ↦ u (n * s)) (deriv u (n * x) * n) x :=
    hu1.hasDerivAt.comp x hscale
  have hy1 : HasDerivAt y (1 * u (n * x) + x * (deriv u (n * x) * n)) x :=
    (hasDerivAt_id' x).mul hu_comp
  have hy1_eq : deriv y x = u (n * x) + n * x * deriv u (n * x) := by
    rw [hy1.deriv]; ring
  have hev : deriv y =ᶠ[𝓝 x] fun s ↦ u (n * s) + n * s * deriv u (n * s) := by
    filter_upwards [hu1_nhd] with s hs
    have hsc : HasDerivAt (fun r ↦ n * r) n s :=
      ((hasDerivAt_id' s).const_mul n).congr_deriv (by ring)
    have hy_s : HasDerivAt y (1 * u (n * s) + s * (deriv u (n * s) * n)) s :=
      (hasDerivAt_id' s).mul (hs.hasDerivAt.comp s hsc)
    rw [hy_s.deriv]; ring
  have hdu_comp : HasDerivAt (fun s ↦ deriv u (n * s)) (deriv (deriv u) (n * x) * n) x :=
    hu2.hasDerivAt.comp x hscale
  have hlin : HasDerivAt (fun s ↦ n * s) n x :=
    ((hasDerivAt_id' x).const_mul n).congr_deriv (by ring)
  have hprod : HasDerivAt (fun s ↦ (n * s) * deriv u (n * s))
      (n * deriv u (n * x) + (n * x) * (deriv (deriv u) (n * x) * n)) x :=
    hlin.mul hdu_comp
  have hdy_rhs : HasDerivAt (fun s ↦ u (n * s) + n * s * deriv u (n * s))
      (deriv u (n * x) * n + (n * deriv u (n * x) + n * x * (deriv (deriv u) (n * x) * n))) x :=
    hu_comp.add hprod
  have hdy : HasDerivAt (deriv y) _ x := hdy_rhs.congr_of_eventuallyEq hev
  refine ⟨hy1.differentiableAt, hy1_eq, hdy.differentiableAt, ?_⟩
  rw [hdy.deriv]; ring

private lemma stokes_scale_identity {u : ℝ → ℝ} {n x sgn : ℝ}
    (hu1 : DifferentiableAt ℝ u (n * x)) (hu2 : DifferentiableAt ℝ (deriv u) (n * x))
    (hu1_nhd : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ u (n * s)) :
    let y : ℝ → ℝ := fun s ↦ s * u (n * s)
    let t := n * x
    x ^ 2 * deriv (deriv y) x - x * deriv y x + sgn * n ^ 2 * x ^ 2 * y x =
      x * (t ^ 2 * deriv (deriv u) t + t * deriv u t + (sgn * t ^ 2 - 1) * u t) := by
  intro y t
  obtain ⟨_, hy1, _, hy2⟩ := hasDeriv_scale_mul hu1 hu2 hu1_nhd
  rw [hy1, hy2]
  dsimp only [y, t]
  ring

/-! ### 3. Appendices A & B ODE Substitutions and Mode Solutions -/

/-- **Appendix A equivalence**: on `{x | x ≠ 0}`, substituting `y(x) = x u(n x)` identifies the
parabolic/tangent-sphere/cardioid radial ODE `x² y'' - x y' - n² x² y = 0` with the order-1
modified Bessel equation `t² u'' + t u' - (t² + 1) u = 0` at `t = n x`. -/
theorem stokesModBesselODE_iff {n x : ℝ} (hx : x ≠ 0) {u : ℝ → ℝ}
    (hu1 : DifferentiableAt ℝ u (n * x)) (hu2 : DifferentiableAt ℝ (deriv u) (n * x))
    (hu1_nhd : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ u (n * s)) :
    x ^ 2 * deriv (deriv (fun s ↦ s * u (n * s))) x -
        x * deriv (fun s ↦ s * u (n * s)) x -
        n ^ 2 * x ^ 2 * (x * u (n * x)) = 0 ↔
      (n * x) ^ 2 * deriv (deriv u) (n * x) + (n * x) * deriv u (n * x) -
        ((n * x) ^ 2 + 1) * u (n * x) = 0 := by
  have hid := stokes_scale_identity (sgn := -1) hu1 hu2 hu1_nhd
  dsimp only at hid
  have heq : x ^ 2 * deriv (deriv (fun s ↦ s * u (n * s))) x -
        x * deriv (fun s ↦ s * u (n * s)) x - n ^ 2 * x ^ 2 * (x * u (n * x)) =
      x * ((n * x) ^ 2 * deriv (deriv u) (n * x) + (n * x) * deriv u (n * x) -
        ((n * x) ^ 2 + 1) * u (n * x)) := by
    linear_combination hid
  rw [heq, mul_eq_zero]
  exact or_iff_right hx

/-- **Appendix B equivalence**: on `{x | x ≠ 0}`, substituting `y(x) = x u(n x)` identifies
`x² y'' - x y' + n² x² y = 0` with the order-1 Bessel equation `t² u'' + t u' + (t² - 1) u = 0` at
`t = n x`. -/
theorem stokesBesselODE_iff {n x : ℝ} (hx : x ≠ 0) {u : ℝ → ℝ}
    (hu1 : DifferentiableAt ℝ u (n * x)) (hu2 : DifferentiableAt ℝ (deriv u) (n * x))
    (hu1_nhd : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ u (n * s)) :
    x ^ 2 * deriv (deriv (fun s ↦ s * u (n * s))) x -
        x * deriv (fun s ↦ s * u (n * s)) x +
        n ^ 2 * x ^ 2 * (x * u (n * x)) = 0 ↔
      (n * x) ^ 2 * deriv (deriv u) (n * x) + (n * x) * deriv u (n * x) +
        ((n * x) ^ 2 - 1) * u (n * x) = 0 := by
  have hid := stokes_scale_identity (sgn := 1) hu1 hu2 hu1_nhd
  dsimp only at hid
  have heq : x ^ 2 * deriv (deriv (fun s ↦ s * u (n * s))) x -
        x * deriv (fun s ↦ s * u (n * s)) x + n ^ 2 * x ^ 2 * (x * u (n * x)) =
      x * ((n * x) ^ 2 * deriv (deriv u) (n * x) + (n * x) * deriv u (n * x) +
        ((n * x) ^ 2 - 1) * u (n * x)) := by
    linear_combination hid
  rw [heq, mul_eq_zero]
  exact or_iff_right hx

/-- `modBesselMode1 n` solves `x² y'' - x y' - n² x² y = 0` for all `n, x : ℝ`. -/
theorem modBesselMode1_solves_ode (n x : ℝ) :
    x ^ 2 * deriv (deriv (modBesselMode1 n)) x - x * deriv (modBesselMode1 n) x -
      n ^ 2 * x ^ 2 * modBesselMode1 n x = 0 := by
  rcases eq_or_ne n 0 with rfl | _
  · have hI0 : Real.besselI (1 : ℝ) 0 = 0 := by simp
    have hfun : modBesselMode1 0 = fun _ ↦ (0 : ℝ) := by
      ext s; simp [modBesselMode1_def, hI0]
    rw [hfun]; simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp [modBesselMode1_def]
  have hI : ContDiff ℝ ∞ (Real.besselI ((1 : ℤ) : ℝ)) := Real.contDiff_besselI_int 1
  have hu1 : DifferentiableAt ℝ (Real.besselI (1 : ℝ)) (n * x) := by
    simpa using (hI.differentiable (by norm_num) (n * x))
  have hu2 : DifferentiableAt ℝ (deriv (Real.besselI (1 : ℝ))) (n * x) := by
    simpa using differentiableAt_deriv_of_contDiffAt (hI.contDiffAt (x := n * x))
  have hu_nhd : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ (Real.besselI (1 : ℝ)) (n * s) :=
    Eventually.of_forall fun s ↦ by simpa using hI.differentiable (by norm_num) (n * s)
  have hiff := stokesModBesselODE_iff hx hu1 hu2 hu_nhd
  rw [modBesselMode1_def, show modBesselMode1 n = fun s ↦ s * Real.besselI 1 (n * s) from
    funext fun s ↦ modBesselMode1_def n s, hiff]
  have hode := Real.sq_mul_deriv_deriv_besselI_int_sub 1 (n * x)
  simpa using hode

/-- `modBesselMode2 n` solves `x² y'' - x y' - n² x² y = 0` for all `n > 0` and `x > 0`. -/
theorem modBesselMode2_solves_ode {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    x ^ 2 * deriv (deriv (modBesselMode2 n)) x - x * deriv (modBesselMode2 n) x -
      n ^ 2 * x ^ 2 * modBesselMode2 n x = 0 := by
  have hK : ContDiffOn ℝ ∞ (Real.besselK 1) (Ioi 0) := Real.contDiffOn_besselK_Ioi 1
  have hnx : 0 < n * x := mul_pos hn hx
  have hcd : ContDiffAt ℝ ∞ (Real.besselK 1) (n * x) := hK.contDiffAt (isOpen_Ioi.mem_nhds hnx)
  have hu1 : DifferentiableAt ℝ (Real.besselK 1) (n * x) := hcd.differentiableAt (by simp)
  have hu2 : DifferentiableAt ℝ (deriv (Real.besselK 1)) (n * x) :=
    differentiableAt_deriv_of_contDiffAt hcd
  have hu_nhd : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ (Real.besselK 1) (n * s) := by
    filter_upwards [eventually_gt_nhds hx] with s hs
    exact (hK.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hn hs))).differentiableAt (by simp)
  have hiff := stokesModBesselODE_iff hx.ne' hu1 hu2 hu_nhd
  rw [modBesselMode2_def, show modBesselMode2 n = fun s ↦ s * Real.besselK 1 (n * s) from
    funext fun s ↦ modBesselMode2_def n s, hiff]
  simpa using Real.sq_mul_deriv_deriv_besselK_sub 1 hnx

/-- `besselMode1 n` solves `x² y'' - x y' + n² x² y = 0` for all `n, x : ℝ`. -/
theorem besselMode1_solves_ode (n x : ℝ) :
    x ^ 2 * deriv (deriv (besselMode1 n)) x - x * deriv (besselMode1 n) x +
      n ^ 2 * x ^ 2 * besselMode1 n x = 0 := by
  rcases eq_or_ne n 0 with rfl | _
  · have hJ0 : Real.besselJ (1 : ℝ) 0 = 0 := by simp
    have hfun : besselMode1 0 = fun _ ↦ (0 : ℝ) := by
      ext s; simp [besselMode1_def, hJ0]
    rw [hfun]; simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp [besselMode1_def]
  have hJ : ContDiff ℝ ∞ (Real.besselJ ((1 : ℤ) : ℝ)) := Real.contDiff_besselJ_int 1
  have hu1 : DifferentiableAt ℝ (Real.besselJ (1 : ℝ)) (n * x) := by
    simpa using (hJ.differentiable (by norm_num) (n * x))
  have hu2 : DifferentiableAt ℝ (deriv (Real.besselJ (1 : ℝ))) (n * x) := by
    simpa using differentiableAt_deriv_of_contDiffAt (hJ.contDiffAt (x := n * x))
  have hu_nhd : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ (Real.besselJ (1 : ℝ)) (n * s) :=
    Eventually.of_forall fun s ↦ by simpa using hJ.differentiable (by norm_num) (n * s)
  have hiff := stokesBesselODE_iff hx hu1 hu2 hu_nhd
  rw [besselMode1_def, show besselMode1 n = fun s ↦ s * Real.besselJ 1 (n * s) from
    funext fun s ↦ besselMode1_def n s, hiff]
  have hode := Real.sq_mul_deriv_deriv_besselJ_int_add 1 (n * x)
  simpa using hode

/-- `besselMode2 n` solves `x² y'' - x y' + n² x² y = 0` for all `n > 0` and `x > 0`. -/
theorem besselMode2_solves_ode {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    x ^ 2 * deriv (deriv (besselMode2 n)) x - x * deriv (besselMode2 n) x +
      n ^ 2 * x ^ 2 * besselMode2 n x = 0 := by
  have hnx : 0 < n * x := mul_pos hn hx
  have hY : ContDiffAt ℝ ∞ (Real.besselYInt 1) (n * x) := Real.contDiffAt_besselYInt 1 hnx
  have hu1 : DifferentiableAt ℝ (Real.besselYInt 1) (n * x) := hY.differentiableAt (by simp)
  have hu2 : DifferentiableAt ℝ (deriv (Real.besselYInt 1)) (n * x) :=
    differentiableAt_deriv_of_contDiffAt hY
  have hu_nhd : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ (Real.besselYInt 1) (n * s) := by
    filter_upwards [eventually_gt_nhds hx] with s hs
    exact (Real.contDiffAt_besselYInt 1 (mul_pos hn hs)).differentiableAt (by simp)
  have hiff := stokesBesselODE_iff hx.ne' hu1 hu2 hu_nhd
  rw [besselMode2_def, show besselMode2 n = fun s ↦ s * Real.besselYInt 1 (n * s) from
    funext fun s ↦ besselMode2_def n s, hiff]
  have hode := Real.sq_mul_deriv_deriv_besselYInt_add 1 hnx
  simpa using hode

/-! ### 4. Wronskians and Complete General Solutions on `(0, ∞)` and `ℝ` -/

/-- Wronskian of the modified Bessel eigenmodes: `W(x I₁(nx), x K₁(nx)) = -x` for `n, x > 0`. -/
theorem wronskian_modBesselMode {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    modBesselMode1 n x * deriv (modBesselMode2 n) x -
      deriv (modBesselMode1 n) x * modBesselMode2 n x = -x := by
  have hnx : 0 < n * x := mul_pos hn hx
  have hI : DifferentiableAt ℝ (Real.besselI (1 : ℝ)) (n * x) := by
    simpa using (Real.contDiff_besselI_int 1).differentiable (by norm_num) (n * x)
  have hK : DifferentiableAt ℝ (Real.besselK 1) (n * x) :=
    ((Real.contDiffOn_besselK_Ioi 1).contDiffAt (isOpen_Ioi.mem_nhds hnx)).differentiableAt
      (by norm_num)
  have hsc : HasDerivAt (fun s ↦ n * s) n x :=
    ((hasDerivAt_id' x).const_mul n).congr_deriv (by ring)
  have hd1 : HasDerivAt (modBesselMode1 n)
      (1 * Real.besselI 1 (n * x) + x * (deriv (Real.besselI 1) (n * x) * n)) x := by
    have h := (hasDerivAt_id' x).mul (hI.hasDerivAt.comp x hsc)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (modBesselMode1_def n s))
  have hd2 : HasDerivAt (modBesselMode2 n)
      (1 * Real.besselK 1 (n * x) + x * (deriv (Real.besselK 1) (n * x) * n)) x := by
    have h := (hasDerivAt_id' x).mul (hK.hasDerivAt.comp x hsc)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (modBesselMode2_def n s))
  rw [hd1.deriv, hd2.deriv, modBesselMode1_def, modBesselMode2_def]
  have hW := Real.wronskian_besselI_besselK 1 hnx
  have hW' : n * x * (Real.besselI 1 (n * x) * deriv (Real.besselK 1) (n * x) -
      deriv (Real.besselI 1) (n * x) * Real.besselK 1 (n * x)) = -1 := by
    rw [hW]; field_simp [hn.ne', hx.ne']
  linear_combination x * hW'

/-- Wronskian of the Bessel eigenmodes: `W(x J₁(nx), x Y₁(nx)) = 2 x / π` for `n, x > 0`. -/
theorem wronskian_besselMode {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    besselMode1 n x * deriv (besselMode2 n) x -
      deriv (besselMode1 n) x * besselMode2 n x = 2 * x / Real.pi := by
  have hnx : 0 < n * x := mul_pos hn hx
  have hJ : DifferentiableAt ℝ (Real.besselJ (1 : ℝ)) (n * x) := by
    simpa using (Real.contDiff_besselJ_int 1).differentiable (by norm_num) (n * x)
  have hY : DifferentiableAt ℝ (Real.besselYInt 1) (n * x) :=
    (Real.contDiffAt_besselYInt 1 hnx).differentiableAt (by norm_num)
  have hsc : HasDerivAt (fun s ↦ n * s) n x :=
    ((hasDerivAt_id' x).const_mul n).congr_deriv (by ring)
  have hd1 : HasDerivAt (besselMode1 n)
      (1 * Real.besselJ 1 (n * x) + x * (deriv (Real.besselJ 1) (n * x) * n)) x := by
    have h := (hasDerivAt_id' x).mul (hJ.hasDerivAt.comp x hsc)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (besselMode1_def n s))
  have hd2 : HasDerivAt (besselMode2 n)
      (1 * Real.besselYInt 1 (n * x) + x * (deriv (Real.besselYInt 1) (n * x) * n)) x := by
    have h := (hasDerivAt_id' x).mul (hY.hasDerivAt.comp x hsc)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (besselMode2_def n s))
  rw [hd1.deriv, hd2.deriv, besselMode1_def, besselMode2_def]
  have hW : Real.besselJ (1 : ℝ) (n * x) * deriv (Real.besselYInt 1) (n * x) -
      deriv (Real.besselJ (1 : ℝ)) (n * x) * Real.besselYInt 1 (n * x) =
      2 / (Real.pi * (n * x)) := by
    simpa using Real.wronskian_besselJ_besselYInt 1 hnx
  have hW' : n * x * (Real.besselJ 1 (n * x) * deriv (Real.besselYInt 1) (n * x) -
      deriv (Real.besselJ 1) (n * x) * Real.besselYInt 1 (n * x)) = 2 / Real.pi := by
    rw [hW]; field_simp [hn.ne', hx.ne', Real.pi_ne_zero]
  have hring : (x * Real.besselJ 1 (n * x)) *
        (1 * Real.besselYInt 1 (n * x) + x * (deriv (Real.besselYInt 1) (n * x) * n)) -
      (1 * Real.besselJ 1 (n * x) + x * (deriv (Real.besselJ 1) (n * x) * n)) *
        (x * Real.besselYInt 1 (n * x)) =
      x * (n * x * (Real.besselJ 1 (n * x) * deriv (Real.besselYInt 1) (n * x) -
        deriv (Real.besselJ 1) (n * x) * Real.besselYInt 1 (n * x))) := by ring
  rw [hring, hW']; ring

/-- **Complete general solution of Appendix A ODE**: for `n > 0`, a twice-differentiable function
`M : ℝ → ℝ` on `(0, ∞)` satisfies `x² M'' - x M' - n² x² M = 0` on `(0, ∞)` iff there exist
unique constants `(c₁, c₂) : ℝ × ℝ` with `M x = c₁ * modBesselMode1 n x + c₂ * modBesselMode2 n x`
for all `x > 0`. -/
theorem stokesModBesselODE_iff_existsUnique_linearComb {n : ℝ} (hn : 0 < n) {M : ℝ → ℝ}
    (hM1 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ M x)
    (hM2 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv M) x) :
    (∀ x ∈ Ioi (0 : ℝ), x ^ 2 * deriv (deriv M) x - x * deriv M x -
        n ^ 2 * x ^ 2 * M x = 0) ↔
      ∃! p : ℝ × ℝ, ∀ x ∈ Ioi (0 : ℝ),
        M x = p.1 * modBesselMode1 n x + p.2 * modBesselMode2 n x := by
  have ha : ContinuousOn (fun x : ℝ ↦ -(1 : ℝ) / x) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun x (hx : 0 < x) ↦ hx.ne'
  have hb : ContinuousOn (fun _ : ℝ ↦ -(n ^ 2)) (Ioi 0) := continuousOn_const
  have h1_cd : ∀ x ∈ Ioi (0 : ℝ), ContDiffAt ℝ ∞ (modBesselMode1 n) x :=
    fun x _ ↦ (contDiff_modBesselMode1 n).contDiffAt
  have h2_cd : ∀ x ∈ Ioi (0 : ℝ), ContDiffAt ℝ ∞ (modBesselMode2 n) x :=
    fun x hx ↦ contDiffAt_modBesselMode2 hn hx
  have hy1_1 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (modBesselMode1 n) x :=
    fun x hx ↦ (h1_cd x hx).differentiableAt (by simp)
  have hy1_2 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv (modBesselMode1 n)) x :=
    fun x hx ↦ differentiableAt_deriv_of_contDiffAt (h1_cd x hx)
  have hy2_1 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (modBesselMode2 n) x :=
    fun x hx ↦ (h2_cd x hx).differentiableAt (by simp)
  have hy2_2 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv (modBesselMode2 n)) x :=
    fun x hx ↦ differentiableAt_deriv_of_contDiffAt (h2_cd x hx)
  have hdiv : ∀ (u ddu du : ℝ) {x : ℝ}, x ≠ 0 →
      x ^ 2 * ddu - x * du - n ^ 2 * x ^ 2 * u = 0 →
      ddu + (-(1 : ℝ) / x) * du + (-(n ^ 2)) * u = 0 := by
    intro u ddu du x hx h
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    have hmul : x ^ 2 * (ddu + -(1 : ℝ) / x * du + -(n ^ 2) * u) =
        x ^ 2 * ddu - x * du - n ^ 2 * x ^ 2 * u := by field_simp [hx]; ring
    rw [hmul, mul_zero, h]
  have hnorm1 : ∀ x ∈ Ioi (0 : ℝ),
      deriv (deriv (modBesselMode1 n)) x + (-(1 : ℝ) / x) * deriv (modBesselMode1 n) x +
        (-(n ^ 2)) * modBesselMode1 n x = 0 := fun x (hx : 0 < x) ↦
    hdiv _ _ _ hx.ne' (modBesselMode1_solves_ode n x)
  have hnorm2 : ∀ x ∈ Ioi (0 : ℝ),
      deriv (deriv (modBesselMode2 n)) x + (-(1 : ℝ) / x) * deriv (modBesselMode2 n) x +
        (-(n ^ 2)) * modBesselMode2 n x = 0 := fun x (hx : 0 < x) ↦
    hdiv _ _ _ hx.ne' (modBesselMode2_solves_ode hn hx)
  constructor
  · intro hode
    refine existsUnique_linearComb_of_secondOrderODE ordConnected_Ioi isOpen_Ioi ha hb
      hy1_1 hy1_2 hnorm1 hy2_1 hy2_2 hnorm2 hM1 hM2
      (fun x hx ↦ hdiv _ _ _ hx.ne' (hode x hx)) (t₀ := 1) one_pos ?_
    rw [wronskian_modBesselMode hn one_pos]; norm_num
  · rintro ⟨p, hp, _⟩ x (hx : 0 < x)
    have hd_rhs : ∀ s ∈ Ioi (0 : ℝ), deriv M s =
        p.1 * deriv (modBesselMode1 n) s + p.2 * deriv (modBesselMode2 n) s := by
      intro s hs
      have hhev : M =ᶠ[𝓝 s] fun r ↦ p.1 * modBesselMode1 n r + p.2 * modBesselMode2 n r :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun r hr ↦ hp r hr
      rw [hhev.deriv_eq]
      exact (((hy1_1 s hs).hasDerivAt.const_mul p.1).add
        ((hy2_1 s hs).hasDerivAt.const_mul p.2)).deriv
    have hdd : deriv (deriv M) x =
        p.1 * deriv (deriv (modBesselMode1 n)) x + p.2 * deriv (deriv (modBesselMode2 n)) x := by
      have hev2 : deriv M =ᶠ[𝓝 x]
          fun s ↦ p.1 * deriv (modBesselMode1 n) s + p.2 * deriv (modBesselMode2 n) s :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun s hs ↦ hd_rhs s hs
      rw [hev2.deriv_eq]
      exact (((hy1_2 x hx).hasDerivAt.const_mul p.1).add
        ((hy2_2 x hx).hasDerivAt.const_mul p.2)).deriv
    rw [hdd, hd_rhs x hx, hp x hx]
    linear_combination p.1 * modBesselMode1_solves_ode n x + p.2 * modBesselMode2_solves_ode hn hx

/-- **Complete general solution of Appendix B ODE**: for `n > 0`, a twice-differentiable function
`N : ℝ → ℝ` on `(0, ∞)` satisfies `x² N'' - x N' + n² x² N = 0` on `(0, ∞)` iff there exist
unique constants `(c₁, c₂) : ℝ × ℝ` with `N x = c₁ * besselMode1 n x + c₂ * besselMode2 n x`
for all `x > 0`. -/
theorem stokesBesselODE_iff_existsUnique_linearComb {n : ℝ} (hn : 0 < n) {N : ℝ → ℝ}
    (hN1 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ N x)
    (hN2 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv N) x) :
    (∀ x ∈ Ioi (0 : ℝ), x ^ 2 * deriv (deriv N) x - x * deriv N x +
        n ^ 2 * x ^ 2 * N x = 0) ↔
      ∃! p : ℝ × ℝ, ∀ x ∈ Ioi (0 : ℝ),
        N x = p.1 * besselMode1 n x + p.2 * besselMode2 n x := by
  have ha : ContinuousOn (fun x : ℝ ↦ -(1 : ℝ) / x) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun x (hx : 0 < x) ↦ hx.ne'
  have hb : ContinuousOn (fun _ : ℝ ↦ n ^ 2) (Ioi 0) := continuousOn_const
  have h1_cd : ∀ x ∈ Ioi (0 : ℝ), ContDiffAt ℝ ∞ (besselMode1 n) x :=
    fun x _ ↦ (contDiff_besselMode1 n).contDiffAt
  have h2_cd : ∀ x ∈ Ioi (0 : ℝ), ContDiffAt ℝ ∞ (besselMode2 n) x :=
    fun x hx ↦ contDiffAt_besselMode2 hn hx
  have hy1_1 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (besselMode1 n) x :=
    fun x hx ↦ (h1_cd x hx).differentiableAt (by simp)
  have hy1_2 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv (besselMode1 n)) x :=
    fun x hx ↦ differentiableAt_deriv_of_contDiffAt (h1_cd x hx)
  have hy2_1 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (besselMode2 n) x :=
    fun x hx ↦ (h2_cd x hx).differentiableAt (by simp)
  have hy2_2 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv (besselMode2 n)) x :=
    fun x hx ↦ differentiableAt_deriv_of_contDiffAt (h2_cd x hx)
  have hdiv : ∀ (u ddu du : ℝ) {x : ℝ}, x ≠ 0 →
      x ^ 2 * ddu - x * du + n ^ 2 * x ^ 2 * u = 0 →
      ddu + (-(1 : ℝ) / x) * du + n ^ 2 * u = 0 := by
    intro u ddu du x hx h
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    have hmul : x ^ 2 * (ddu + -(1 : ℝ) / x * du + n ^ 2 * u) =
        x ^ 2 * ddu - x * du + n ^ 2 * x ^ 2 * u := by field_simp [hx]; ring
    rw [hmul, mul_zero, h]
  have hnorm1 : ∀ x ∈ Ioi (0 : ℝ),
      deriv (deriv (besselMode1 n)) x + (-(1 : ℝ) / x) * deriv (besselMode1 n) x +
        n ^ 2 * besselMode1 n x = 0 := fun x (hx : 0 < x) ↦
    hdiv _ _ _ hx.ne' (besselMode1_solves_ode n x)
  have hnorm2 : ∀ x ∈ Ioi (0 : ℝ),
      deriv (deriv (besselMode2 n)) x + (-(1 : ℝ) / x) * deriv (besselMode2 n) x +
        n ^ 2 * besselMode2 n x = 0 := fun x (hx : 0 < x) ↦
    hdiv _ _ _ hx.ne' (besselMode2_solves_ode hn hx)
  constructor
  · intro hode
    refine existsUnique_linearComb_of_secondOrderODE ordConnected_Ioi isOpen_Ioi ha hb
      hy1_1 hy1_2 hnorm1 hy2_1 hy2_2 hnorm2 hN1 hN2
      (fun x hx ↦ hdiv _ _ _ hx.ne' (hode x hx)) (t₀ := 1) one_pos ?_
    rw [wronskian_besselMode hn one_pos]
    exact div_ne_zero (by norm_num) Real.pi_ne_zero
  · rintro ⟨p, hp, _⟩ x (hx : 0 < x)
    have hd_rhs : ∀ s ∈ Ioi (0 : ℝ), deriv N s =
        p.1 * deriv (besselMode1 n) s + p.2 * deriv (besselMode2 n) s := by
      intro s hs
      have hhev : N =ᶠ[𝓝 s] fun r ↦ p.1 * besselMode1 n r + p.2 * besselMode2 n r :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun r hr ↦ hp r hr
      rw [hhev.deriv_eq]
      exact (((hy1_1 s hs).hasDerivAt.const_mul p.1).add
        ((hy2_1 s hs).hasDerivAt.const_mul p.2)).deriv
    have hdd : deriv (deriv N) x =
        p.1 * deriv (deriv (besselMode1 n)) x + p.2 * deriv (deriv (besselMode2 n)) x := by
      have hev2 : deriv N =ᶠ[𝓝 x]
          fun s ↦ p.1 * deriv (besselMode1 n) s + p.2 * deriv (besselMode2 n) s :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun s hs ↦ hd_rhs s hs
      rw [hev2.deriv_eq]
      exact (((hy1_2 x hx).hasDerivAt.const_mul p.1).add
        ((hy2_2 x hx).hasDerivAt.const_mul p.2)).deriv
    rw [hdd, hd_rhs x hx, hp x hx]
    linear_combination p.1 * besselMode1_solves_ode n x + p.2 * besselMode2_solves_ode hn hx

/-- **Complete general solution of the harmonic oscillator ODE** (`N'' + n² N = 0`) on `ℝ` for
`n ≠ 0`: `N` satisfies `N'' + n² N = 0` everywhere iff there exist unique constants
`(c₁, c₂) : ℝ × ℝ` with `N ν = c₁ * cos (n * ν) + c₂ * sin (n * ν)` for all `ν : ℝ`. -/
theorem harmonicODE_iff_existsUnique_linearComb {n : ℝ} (hn : n ≠ 0) {N : ℝ → ℝ}
    (hN1 : Differentiable ℝ N) (hN2 : Differentiable ℝ (deriv N)) :
    (∀ ν : ℝ, deriv (deriv N) ν + n ^ 2 * N ν = 0) ↔
      ∃! p : ℝ × ℝ, ∀ ν : ℝ, N ν = p.1 * Real.cos (n * ν) + p.2 * Real.sin (n * ν) := by
  let cfn : ℝ → ℝ := fun ν ↦ Real.cos (n * ν)
  let sfn : ℝ → ℝ := fun ν ↦ Real.sin (n * ν)
  have hc_d : ∀ ν : ℝ, HasDerivAt cfn (-n * sfn ν) ν := fun ν ↦
    ((Real.hasDerivAt_cos (n * ν)).comp ν
      (((hasDerivAt_id' ν).const_mul n).congr_deriv (by ring))).congr_deriv (by ring)
  have hs_d : ∀ ν : ℝ, HasDerivAt sfn (n * cfn ν) ν := fun ν ↦
    ((Real.hasDerivAt_sin (n * ν)).comp ν
      (((hasDerivAt_id' ν).const_mul n).congr_deriv (by ring))).congr_deriv (by ring)
  have hc_dd : ∀ ν : ℝ, HasDerivAt (deriv cfn) (-n ^ 2 * cfn ν) ν := by
    intro ν
    have hfun : deriv cfn = fun r ↦ -n * sfn r := funext fun r ↦ (hc_d r).deriv
    rw [hfun]
    exact ((hs_d ν).const_mul (-n)).congr_deriv (by ring)
  have hs_dd : ∀ ν : ℝ, HasDerivAt (deriv sfn) (-n ^ 2 * sfn ν) ν := by
    intro ν
    have hfun : deriv sfn = fun r ↦ n * cfn r := funext fun r ↦ (hs_d r).deriv
    rw [hfun]
    exact ((hc_d ν).const_mul n).congr_deriv (by ring)
  have hc_ode : ∀ ν ∈ (univ : Set ℝ),
      deriv (deriv cfn) ν + (0 : ℝ) * deriv cfn ν + n ^ 2 * cfn ν = 0 := fun ν _ ↦ by
    rw [(hc_dd ν).deriv]; ring
  have hs_ode : ∀ ν ∈ (univ : Set ℝ),
      deriv (deriv sfn) ν + (0 : ℝ) * deriv sfn ν + n ^ 2 * sfn ν = 0 := fun ν _ ↦ by
    rw [(hs_dd ν).deriv]; ring
  constructor
  · intro hode
    have hW : cfn 0 * deriv sfn 0 - deriv cfn 0 * sfn 0 ≠ 0 := by
      rw [(hc_d 0).deriv, (hs_d 0).deriv]
      simpa [cfn, sfn] using hn
    have h := existsUnique_linearComb_of_secondOrderODE ordConnected_univ isOpen_univ
      (continuousOn_const (c := (0 : ℝ))) (continuousOn_const (c := n ^ 2))
      (fun ν _ ↦ (hc_d ν).differentiableAt) (fun ν _ ↦ (hc_dd ν).differentiableAt) hc_ode
      (fun ν _ ↦ (hs_d ν).differentiableAt) (fun ν _ ↦ (hs_dd ν).differentiableAt) hs_ode
      (fun ν _ ↦ hN1 ν) (fun ν _ ↦ hN2 ν)
      (fun ν _ ↦ by rw [zero_mul, add_zero]; exact hode ν)
      (t₀ := 0) (mem_univ 0) hW
    simpa only [mem_univ, forall_const, cfn, sfn] using h
  · rintro ⟨p, hp, _⟩ ν
    have hd : deriv N = fun r ↦ p.1 * deriv cfn r + p.2 * deriv sfn r := by
      ext r
      rw [show N = fun s ↦ p.1 * cfn s + p.2 * sfn s from funext hp]
      have hderiv : HasDerivAt (fun s ↦ p.1 * cfn s + p.2 * sfn s)
          (p.1 * (-n * sfn r) + p.2 * (n * cfn r)) r :=
        ((hc_d r).const_mul p.1).add ((hs_d r).const_mul p.2)
      rw [hderiv.deriv, (hc_d r).deriv, (hs_d r).deriv]
    rw [hd]
    have hdd : deriv (fun r ↦ p.1 * deriv cfn r + p.2 * deriv sfn r) ν =
        p.1 * deriv (deriv cfn) ν + p.2 * deriv (deriv sfn) ν :=
      (((hc_dd ν).differentiableAt.hasDerivAt.const_mul p.1).add
        ((hs_dd ν).differentiableAt.hasDerivAt.const_mul p.2)).deriv
    rw [hdd, hp ν, (hc_dd ν).deriv, (hs_dd ν).deriv]
    dsimp only [cfn, sfn]
    ring

end Papers.arxiv_2107_08105

end
