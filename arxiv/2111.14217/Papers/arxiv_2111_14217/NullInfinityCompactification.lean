module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anıl Zenginoğlu, "A Null Infinity Layer for
   Wave Scattering", arXiv:2111.14217, https://arxiv.org/abs/2111.14217, DOI:
   https://doi.org/10.1137/25m1760404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Null Infinity Compactification for the Multi-Dimensional Helmholtz Equation

Formalization of the exterior multi-dimensional Helmholtz scattering setup from Section 1 and the
general null infinity compactification (NIC) transformation from Section 3 of Anıl Zenginoğlu,
*A Null Infinity Layer for Wave Scattering* (`arXiv:2111.14217`).

## Main declarations

* Exterior and spherical Helmholtz operators (`exteriorDomain`, `euclideanHelmholtzOp`,
  `SatisfiesSommerfeld`, `sphereLaplacianC`, `sphericalHelmholtzOp`) and the polar decomposition
  theorem `euclideanHelmholtzOp_eq_sphericalHelmholtzOp`.
* Step (i) radial fall-off rescaling (`radialFalloffRescale`, `step1HelmholtzOp`,
  `step1HelmholtzOp_radialFalloffRescale`, `centrifugal_coeff_eq_zero_iff`,
  `sommerfeld_radialFalloffRescale_iff`).
* Step (ii) phase rescaling, boost conditions, and 3D outgoing spherical wave (`phaseRescale`,
  `step2HelmholtzOp`, `step2HelmholtzOp_phaseRescale`,
  `erratum_step2_rhs_exponent_counterexample`, `IsValidBoost`, `sommerfeld_phaseRescale_iff`,
  `outgoingSphericalWave3D`, `phaseRescale_radialFalloffRescale_outgoingSphericalWave3D`,
  `sphericalHelmholtzOp_outgoingSphericalWave3D`).
* Step (iii) general compactification and rational hyperboloidal coordinates (`nicGeneralRescale`,
  `nicGeneralOp`, `nicGeneralOp_nicGeneralRescale`, `nicGeneralOp_id_eq_step1HelmholtzOp`,
  `nicOmega`, `nicMap`, `nicInvMap`, `nicMetricFactor`, `nicHeight`, `nicBoost`, `nicSpecificOp`,
  `bijOn_nicMap`, `tendsto_nicMap_atTop`, `nicGeneralOp_eq_nicSpecificOp`).

## Source correspondence

* `helmholtz.tex`, Sec. 1 (`\eqref{eq:helm}`, lines 70–78) and
  Sec. 3 (lines 171–240): `\eqref{eq:summary}`, `\eqref{eq:helm_sph}`,
  Steps (i)–(iii), `\eqref{eq:h_cond}`, `\eqref{eq:hyp_general}`, `\eqref{eq:g}`, `\eqref{eq:h}`,
  and `\eqref{eq:hyp_specific}`.

## Formalization Notes

* `helmholtz.tex`, line 191: a misplaced LaTeX closing brace prints the right-hand side of the
  phase-rescaled Helmholtz equation as $F r^{\frac{d-1}{2} e^{-i k h}}$ rather than
  $F r^{\frac{d-1}{2}} e^{-i k h}$. Formalized and refuted at $d = 2$ ($n = 1$), $k = 1$,
  $h = \mathrm{id}$, $r = \pi$ in `erratum_step2_rhs_exponent_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_14217

open Asymptotics Filter InnerProductSpace Manifold Metric Set Topology
open scoped Laplacian Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1 & Spherical Polar Decomposition -/

/-- Exterior scattering domain $\mathbb{R}^d \setminus \overline{D}$ outside an obstacle $D$. -/
def exteriorDomain {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | x ∉ closure D}

theorem exteriorDomain_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    exteriorDomain D = {x | x ∉ closure D} := by rfl

@[simp]
theorem mem_exteriorDomain {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ exteriorDomain D ↔ x ∉ closure D := by rfl

theorem isOpen_exteriorDomain {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    IsOpen (exteriorDomain D) := isClosed_closure.isOpen_compl

/-- Euclidean Helmholtz operator $(\Delta + k^2) U$ on $\mathbb{R}^d$. -/
def euclideanHelmholtzOp {d : ℕ} (k : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ := Δ U x + (k : ℂ) ^ 2 * U x

theorem euclideanHelmholtzOp_def {d : ℕ} (k : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℂ) :
    euclideanHelmholtzOp k U = fun x ↦ Δ U x + (k : ℂ) ^ 2 * U x := by rfl

@[simp]
theorem euclideanHelmholtzOp_apply {d : ℕ} (k : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanHelmholtzOp k U x = Δ U x + (k : ℂ) ^ 2 * U x := by rfl

/-- Outgoing $d$-dimensional Sommerfeld radiation condition ($d = n + 1$, $(1 - d)/2 = -n/2$). -/
def SatisfiesSommerfeld (n : ℕ) (k : ℝ) (U : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) : Prop :=
  ∀ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
    (fun r : ℝ ↦ deriv (fun t : ℝ ↦ U (t • (ω : EuclideanSpace ℝ (Fin (n + 1))))) r -
        Complex.I * (k : ℂ) * U (r • (ω : EuclideanSpace ℝ (Fin (n + 1))))) =o[atTop]
      fun r : ℝ ↦ r ^ (-(n : ℝ) / 2)

theorem SatisfiesSommerfeld_def (n : ℕ) (k : ℝ) (U : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) :
    SatisfiesSommerfeld n k U = ∀ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (fun r : ℝ ↦ deriv (fun t : ℝ ↦ U (t • (ω : EuclideanSpace ℝ (Fin (n + 1))))) r -
          Complex.I * (k : ℂ) * U (r • (ω : EuclideanSpace ℝ (Fin (n + 1))))) =o[atTop]
        fun r : ℝ ↦ r ^ (-(n : ℝ) / 2) := by rfl

@[simp]
theorem satisfiesSommerfeld_iff (n : ℕ) (k : ℝ) (U : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) :
    SatisfiesSommerfeld n k U ↔ ∀ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (fun r : ℝ ↦ deriv (fun t : ℝ ↦ U (t • (ω : EuclideanSpace ℝ (Fin (n + 1))))) r -
          Complex.I * (k : ℂ) * U (r • (ω : EuclideanSpace ℝ (Fin (n + 1))))) =o[atTop]
        fun r : ℝ ↦ r ^ (-(n : ℝ) / 2) := by rfl

/-- Complex-valued spherical Laplace–Beltrami operator $\Delta_{S^n}$ on the unit sphere. -/
def sphereLaplacianC {n : ℕ} (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℂ :=
  (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun q ↦ (f q).re) ω : ℂ) +
    Complex.I * (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun q ↦ (f q).im) ω : ℂ)

theorem sphereLaplacianC_def {n : ℕ} (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) :
    sphereLaplacianC f = fun ω ↦
      (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun q ↦ (f q).re) ω : ℂ) +
        Complex.I * (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun q ↦ (f q).im) ω : ℂ) := by rfl

@[simp]
theorem sphereLaplacianC_apply {n : ℕ} (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereLaplacianC f ω =
      (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun q ↦ (f q).re) ω : ℂ) +
        Complex.I * (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun q ↦ (f q).im) ω : ℂ) := by rfl

theorem sphereLaplacianC_const {n : ℕ} (c : ℂ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereLaplacianC (fun _ ↦ c) ω = 0 := by
  simp [TauCeti.Manifold.laplaceBeltrami_const]

theorem contMDiff_sphere_complex_iff {n : ℕ} {m : WithTop ℕ∞}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ} :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) m f ↔
      ContMDiff (𝓡 n) 𝓘(ℝ) m (fun q ↦ (f q).re) ∧
        ContMDiff (𝓡 n) 𝓘(ℝ) m (fun q ↦ (f q).im) := by
  constructor
  · exact fun hf ↦ ⟨Complex.reCLM.contDiff.contMDiff.comp hf,
      Complex.imCLM.contDiff.contMDiff.comp hf⟩
  · rintro ⟨hre, him⟩
    let L : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact (L.contDiff.contMDiff.comp (hre.prodMk_space him)).congr fun q ↦ by
      simp [L, mul_comm Complex.I, Complex.re_add_im]

theorem sphereLaplacianC_add {n : ℕ}
    {f g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) 2 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) 2 g)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereLaplacianC (fun q ↦ f q + g q) ω =
      sphereLaplacianC f ω + sphereLaplacianC g ω := by
  obtain ⟨hfre, hfim⟩ := contMDiff_sphere_complex_iff.mp hf
  obtain ⟨hgre, hgim⟩ := contMDiff_sphere_complex_iff.mp hg
  have h1 := TauCeti.Manifold.laplaceBeltrami_add (𝓡 n) hfre hgre ω
  have h2 := TauCeti.Manifold.laplaceBeltrami_add (𝓡 n) hfim hgim ω
  simp only [sphereLaplacianC_apply, Complex.add_re, Complex.add_im]
  change (TauCeti.Manifold.laplaceBeltrami (𝓡 n) ((fun q ↦ (f q).re) + fun q ↦ (g q).re) ω : ℂ) +
    Complex.I *
      (TauCeti.Manifold.laplaceBeltrami (𝓡 n) ((fun q ↦ (f q).im) + fun q ↦ (g q).im) ω : ℂ) = _
  rw [h1, h2]; push_cast; ring

theorem sphereLaplacianC_const_mul {n : ℕ} (c : ℂ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) 2 f)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereLaplacianC (fun q ↦ c * f q) ω = c * sphereLaplacianC f ω := by
  obtain ⟨hfre, hfim⟩ := contMDiff_sphere_complex_iff.mp hf
  have hsmul {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
      (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g) (a : ℝ) : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (a • g) :=
    (a • ContinuousLinearMap.id ℝ ℝ).contDiff.contMDiff.comp hg
  have hre : (fun q ↦ (c * f q).re) = c.re • (fun q ↦ (f q).re) - c.im • fun q ↦ (f q).im := by
    ext q; simp [Complex.mul_re]
  have him : (fun q ↦ (c * f q).im) = c.re • (fun q ↦ (f q).im) + c.im • fun q ↦ (f q).re := by
    ext q; simp [Complex.mul_im]
  rw [sphereLaplacianC_apply, hre, him,
    TauCeti.Manifold.laplaceBeltrami_sub (𝓡 n) (hsmul hfre c.re) (hsmul hfim c.im),
    TauCeti.Manifold.laplaceBeltrami_add (𝓡 n) (hsmul hfim c.re) (hsmul hfre c.im),
    TauCeti.Manifold.laplaceBeltrami_smul (𝓡 n) c.re hfre,
    TauCeti.Manifold.laplaceBeltrami_smul (𝓡 n) c.im hfim,
    TauCeti.Manifold.laplaceBeltrami_smul (𝓡 n) c.re hfim,
    TauCeti.Manifold.laplaceBeltrami_smul (𝓡 n) c.im hfre, sphereLaplacianC_apply]
  apply Complex.ext <;> simp

/-- Spherical-coordinate Helmholtz operator
$\partial_r^2 U + \frac{d - 1}{r} \partial_r U + \frac{1}{r^2}\Delta_{S^{d-1}} U + k^2 U$
($d = n + 1$). -/
def sphericalHelmholtzOp (n : ℕ) (k : ℝ)
    (U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (r : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℂ :=
  deriv (deriv (fun t ↦ U t ω)) r + ((n : ℝ) / r : ℂ) * deriv (fun t ↦ U t ω) r +
    (1 / (r : ℂ) ^ 2) * sphereLaplacianC (U r) ω + (k : ℂ) ^ 2 * U r ω

theorem sphericalHelmholtzOp_def (n : ℕ) (k : ℝ)
    (U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) :
    sphericalHelmholtzOp n k U = fun r ω ↦
      deriv (deriv (fun t ↦ U t ω)) r + ((n : ℝ) / r : ℂ) * deriv (fun t ↦ U t ω) r +
        (1 / (r : ℂ) ^ 2) * sphereLaplacianC (U r) ω + (k : ℂ) ^ 2 * U r ω := by rfl

@[simp]
theorem sphericalHelmholtzOp_apply (n : ℕ) (k : ℝ)
    (U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (r : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphericalHelmholtzOp n k U r ω =
      deriv (deriv (fun t ↦ U t ω)) r + ((n : ℝ) / r : ℂ) * deriv (fun t ↦ U t ω) r +
        (1 / (r : ℂ) ^ 2) * sphereLaplacianC (U r) ω + (k : ℂ) ^ 2 * U r ω := by rfl

private theorem deriv_clm_comp_two {l : ℂ →L[ℝ] ℝ} {g : ℝ → ℂ} {r : ℝ}
    (hg : ContDiffAt ℝ 2 g r) :
    deriv (fun t ↦ l (g t)) r = l (deriv g r) ∧
      deriv (deriv (fun t ↦ l (g t))) r = l (deriv (deriv g) r) := by
  have hg1 : DifferentiableAt ℝ g r := hg.differentiableAt (by norm_num)
  have hev : deriv (fun t ↦ l (g t)) =ᶠ[𝓝 r] fun t ↦ l (deriv g t) := by
    filter_upwards [(hg.eventually (by simp)).mono fun t ht ↦
      ht.differentiableAt (by norm_num)] with t ht
    exact (l.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  have hdg : DifferentiableAt ℝ (deriv g) r :=
    (hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ⟨(l.hasFDerivAt.comp_hasDerivAt r hg1.hasDerivAt).deriv,
    hev.deriv_eq.trans (l.hasFDerivAt.comp_hasDerivAt r hdg.hasDerivAt).deriv⟩

/-- Polar decomposition of the Euclidean Helmholtz operator on $\mathbb{R}^{n+1}$ into the
spherical Helmholtz operator along rays $r \cdot \omega$ ($r > 0$). -/
theorem euclideanHelmholtzOp_eq_sphericalHelmholtzOp {n : ℕ} (k : ℝ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℂ} {r : ℝ} (hr : 0 < r)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hU : ContDiffAt ℝ 2 U (r • (ω : EuclideanSpace ℝ (Fin (n + 1))))) :
    euclideanHelmholtzOp k U (r • (ω : EuclideanSpace ℝ (Fin (n + 1)))) =
      sphericalHelmholtzOp n k
        (fun t q ↦ U (t • (q : EuclideanSpace ℝ (Fin (n + 1))))) r ω := by
  let x := r • (ω : EuclideanSpace ℝ (Fin (n + 1)))
  let g : ℝ → ℂ := fun t ↦ U (t • (ω : EuclideanSpace ℝ (Fin (n + 1))))
  have hg : ContDiffAt ℝ 2 g r := hU.comp r (contDiff_id.smul contDiff_const).contDiffAt
  have hpre := (hU.laplacian_CLM_comp_left (l := Complex.reCLM)).symm.trans
    (TauCeti.laplacian_polar_decomp (n := n) hr (Complex.reCLM.contDiff.contDiffAt.comp x hU))
  have hpim := (hU.laplacian_CLM_comp_left (l := Complex.imCLM)).symm.trans
    (TauCeti.laplacian_polar_decomp (n := n) hr (Complex.imCLM.contDiff.contDiffAt.comp x hU))
  obtain ⟨hd1_re, hd2_re⟩ := deriv_clm_comp_two (l := Complex.reCLM) hg
  obtain ⟨hd1_im, hd2_im⟩ := deriv_clm_comp_two (l := Complex.imCLM) hg
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, g]
    at hpre hpim hd1_re hd2_re hd1_im hd2_im
  rw [hd1_re, hd2_re] at hpre
  rw [hd1_im, hd2_im] at hpim
  have hΔ : Δ U x = deriv (deriv g) r + ((n : ℝ) / r : ℂ) * deriv g r +
      (1 / (r : ℂ) ^ 2) *
        sphereLaplacianC (fun q ↦ U (r • (q : EuclideanSpace ℝ (Fin (n + 1))))) ω := by
    have hre_div : (((n : ℝ) / r : ℂ)).re = (n : ℝ) / r ∧ (((n : ℝ) / r : ℂ)).im = 0 := by
      norm_cast
    have hre_r2 : ((1 / (r : ℂ) ^ 2)).re = 1 / r ^ 2 ∧ ((1 / (r : ℂ) ^ 2)).im = 0 := by
      norm_cast
    apply Complex.ext
    · simp only [sphereLaplacianC_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hre_div.1, hre_div.2, hre_r2.1, hre_r2.2,
        g]
      linarith [hpre]
    · simp only [sphereLaplacianC_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hre_div.1, hre_div.2, hre_r2.1, hre_r2.2,
        g]
      linarith [hpim]
  simp only [euclideanHelmholtzOp_apply, sphericalHelmholtzOp_apply, x, g] at hΔ ⊢
  rw [hΔ]

/-! ### Step (i): Radial Fall-off Rescaling -/

/-- Step (i) radial fall-off rescaling $\tilde{U}(r, \omega) = r^{(d-1)/2} U(r, \omega)$
($d = n + 1$). -/
def radialFalloffRescale (n : ℕ)
    (U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (r : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℂ :=
  ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) * U r ω

theorem radialFalloffRescale_def (n : ℕ)
    (U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) :
    radialFalloffRescale n U = fun r ω ↦ ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) * U r ω := by rfl

@[simp]
theorem radialFalloffRescale_apply (n : ℕ)
    (U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (r : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    radialFalloffRescale n U r ω = ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) * U r ω := by rfl

/-- Step (i) Helmholtz operator removing the first-order radial derivative in exchange for the
centrifugal potential $-\frac{(-n)(2 - n)}{4 r^2}$. -/
def step1HelmholtzOp (n : ℕ) (k : ℝ)
    (Utilde : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (r : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℂ :=
  deriv (deriv (fun t ↦ Utilde t ω)) r + (1 / (r : ℂ) ^ 2) * sphereLaplacianC (Utilde r) ω +
    ((k : ℂ) ^ 2 - ((-(n : ℂ) * (2 - (n : ℂ))) / (4 * (r : ℂ) ^ 2))) * Utilde r ω

theorem step1HelmholtzOp_def (n : ℕ) (k : ℝ)
    (Utilde : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) :
    step1HelmholtzOp n k Utilde = fun r ω ↦
      deriv (deriv (fun t ↦ Utilde t ω)) r + (1 / (r : ℂ) ^ 2) * sphereLaplacianC (Utilde r) ω +
        ((k : ℂ) ^ 2 - ((-(n : ℂ) * (2 - (n : ℂ))) / (4 * (r : ℂ) ^ 2))) * Utilde r ω := by rfl

@[simp]
theorem step1HelmholtzOp_apply (n : ℕ) (k : ℝ)
    (Utilde : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (r : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    step1HelmholtzOp n k Utilde r ω =
      deriv (deriv (fun t ↦ Utilde t ω)) r + (1 / (r : ℂ) ^ 2) * sphereLaplacianC (Utilde r) ω +
        ((k : ℂ) ^ 2 - ((-(n : ℂ) * (2 - (n : ℂ))) / (4 * (r : ℂ) ^ 2))) * Utilde r ω := by rfl

private theorem hasDerivAt_ofReal_rpow (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ((s ^ p : ℝ) : ℂ)) (((p * t ^ (p - 1) : ℝ)) : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_rpow_const (Or.inl ht.ne'))

/-- Exact Step (i) conjugation identity: for $r > 0$, `step1HelmholtzOp` applied to
$\tilde{U} = r^{n/2} U$ equals $r^{n/2}$ times `sphericalHelmholtzOp` applied to $U$. -/
theorem step1HelmholtzOp_radialFalloffRescale {n : ℕ} (k : ℝ)
    {U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ} {r : ℝ} (hr : 0 < r)
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hU_rad : ContDiffAt ℝ 2 (fun t ↦ U t ω) r)
    (hU_ang : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) 2 (U r)) :
    step1HelmholtzOp n k (radialFalloffRescale n U) r ω =
      ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) * sphericalHelmholtzOp n k U r ω := by
  let α : ℝ := (n : ℝ) / 2
  let f : ℝ → ℂ := fun t ↦ U t ω
  have hf_diff : DifferentiableAt ℝ f r := hU_rad.differentiableAt (by norm_num)
  have hdf_diff : DifferentiableAt ℝ (deriv f) r :=
    (hU_rad.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1_ev : deriv (fun t ↦ radialFalloffRescale n U t ω) =ᶠ[𝓝 r] fun t ↦
      (((α * t ^ (α - 1) : ℝ)) : ℂ) * f t + ((t ^ α : ℝ) : ℂ) * deriv f t := by
    filter_upwards [Ioi_mem_nhds hr,
      (hU_rad.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)] with t ht hft
    exact ((hasDerivAt_ofReal_rpow α ht).fun_mul hft.hasDerivAt).deriv
  have hd2 : deriv (deriv (fun t ↦ radialFalloffRescale n U t ω)) r =
      (((α * ((α - 1) * r ^ (α - 1 - 1)) : ℝ)) : ℂ) * f r +
        2 * (((α * r ^ (α - 1) : ℝ)) : ℂ) * deriv f r + ((r ^ α : ℝ) : ℂ) * deriv (deriv f) r := by
    rw [hd1_ev.deriv_eq]
    have hp1 : HasDerivAt (fun t : ℝ ↦ (((α * t ^ (α - 1) : ℝ)) : ℂ))
        (((α * ((α - 1) * r ^ (α - 1 - 1)) : ℝ)) : ℂ) r := by
      simpa [Complex.ofReal_mul] using (hasDerivAt_ofReal_rpow (α - 1) hr).const_mul (α : ℂ)
    rw [((hp1.fun_mul hf_diff.hasDerivAt).fun_add
      ((hasDerivAt_ofReal_rpow α hr).fun_mul hdf_diff.hasDerivAt)).deriv]; ring
  have hpow1 : r ^ (α - 1) = r ^ α / r := by rw [Real.rpow_sub hr, Real.rpow_one]
  have hpow2 : r ^ (α - 1 - 1) = r ^ α / r ^ 2 := by
    rw [sub_sub, Real.rpow_sub hr, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  have hsph : sphereLaplacianC (radialFalloffRescale n U r) ω =
      ((r ^ α : ℝ) : ℂ) * sphereLaplacianC (U r) ω := sphereLaplacianC_const_mul _ hU_ang ω
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [step1HelmholtzOp_apply, sphericalHelmholtzOp_apply, α, f] at hd2 hsph ⊢
  rw [hd2, hsph, radialFalloffRescale_apply, hpow1, hpow2]; push_cast; field_simp [hr_ne]; ring

theorem step1HelmholtzOp_radialFalloffRescale_eq_iff {n : ℕ} (k : ℝ)
    {U F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ} {r : ℝ} (hr : 0 < r)
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hU_rad : ContDiffAt ℝ 2 (fun t ↦ U t ω) r)
    (hU_ang : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) 2 (U r)) :
    step1HelmholtzOp n k (radialFalloffRescale n U) r ω =
        F r ω * ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) ↔
      sphericalHelmholtzOp n k U r ω = F r ω := by
  rw [step1HelmholtzOp_radialFalloffRescale k hr hU_rad hU_ang, mul_comm (F r ω)]
  exact mul_right_inj' (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne')

/-- The centrifugal potential coefficient $\frac{(1 - d)(3 - d)}{4} = \frac{(-n)(2 - n)}{4}$
vanishes if and only if $n = 0$ ($d = 1$) or $n = 2$ ($d = 3$). -/
theorem centrifugal_coeff_eq_zero_iff (n : ℕ) :
    (-(n : ℂ) * (2 - (n : ℂ))) / 4 = 0 ↔ n = 0 ∨ n = 2 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> norm_num⟩
  rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num)) with hn | hn2
  · exact Or.inl (Nat.cast_eq_zero.mp (neg_eq_zero.mp hn))
  · exact Or.inr (Nat.cast_injective (by push_cast; exact (sub_eq_zero.mp hn2).symm : (n : ℂ) = _))

/-- Step (i) Sommerfeld radiation condition equivalence under $\tilde{U}(r, \omega) = O(1)$. -/
theorem sommerfeld_radialFalloffRescale_iff {n : ℕ} (k : ℝ)
    {U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ}
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hU_diff : ∀ᶠ r in atTop, DifferentiableAt ℝ (fun t ↦ U t ω) r)
    (hU_bdd : (fun r ↦ radialFalloffRescale n U r ω) =O[atTop] fun _ : ℝ ↦ (1 : ℝ)) :
    ((fun r : ℝ ↦ deriv (fun t ↦ U t ω) r - Complex.I * (k : ℂ) * U r ω) =o[atTop]
        fun r : ℝ ↦ r ^ (-(n : ℝ) / 2)) ↔
      ((fun r : ℝ ↦ deriv (fun t ↦ radialFalloffRescale n U t ω) r -
          Complex.I * (k : ℂ) * radialFalloffRescale n U r ω) =o[atTop] fun _ : ℝ ↦ (1 : ℝ)) := by
  let α : ℝ := (n : ℝ) / 2
  let S₀ : ℝ → ℂ := fun r ↦ deriv (fun t ↦ U t ω) r - Complex.I * (k : ℂ) * U r ω
  let S₁ : ℝ → ℂ := fun r ↦
    deriv (fun t ↦ radialFalloffRescale n U t ω) r -
      Complex.I * (k : ℂ) * radialFalloffRescale n U r ω
  let rem : ℝ → ℂ := fun r ↦ ((α / r : ℝ) : ℂ) * radialFalloffRescale n U r ω
  have hS_rel : S₁ =ᶠ[atTop] fun r ↦ ((r ^ α : ℝ) : ℂ) * S₀ r + rem r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hU_diff] with r hr hdiff
    have hd := ((hasDerivAt_ofReal_rpow α hr).fun_mul hdiff.hasDerivAt).deriv
    have hpow : r ^ (α - 1) = r ^ α / r := by rw [Real.rpow_sub hr, Real.rpow_one]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [S₁, S₀, rem, radialFalloffRescale_apply, α] at hd ⊢
    rw [hd, hpow]; push_cast; field_simp [hr_ne]; ring
  have hrem : rem =o[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    have hreal : Tendsto (fun r : ℝ ↦ α / r) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = α * 0 by ring]
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := α)).mul tendsto_inv_atTop_zero
    have h1 := (isLittleO_one_iff ℝ).mpr ((Complex.continuous_ofReal.tendsto 0).comp hreal)
    simpa [rem, one_mul] using h1.mul_isBigO hU_bdd
  have hnorm (c r : ℝ) (hr : 0 < r) :
      ‖S₀ r‖ ≤ c * ‖r ^ (-(n : ℝ) / 2)‖ ↔ ‖((r ^ α : ℝ) : ℂ) * S₀ r‖ ≤ c * ‖(1 : ℝ)‖ := by
    have hp1 : 0 < r ^ α := Real.rpow_pos_of_pos hr α
    have hp2 : 0 < r ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos hr _
    have hprod : r ^ α * r ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hr, show α + -(n : ℝ) / 2 = 0 by simp [α]; ring, Real.rpow_zero]
    rw [norm_mul, Complex.norm_of_nonneg hp1.le, Real.norm_of_nonneg hp2.le, norm_one, mul_one]
    exact ⟨fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hp1.le,
        show r ^ α * (c * r ^ (-(n : ℝ) / 2)) = c by linear_combination c * hprod],
      fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hp2.le,
        show r ^ (-(n : ℝ) / 2) * (r ^ α * ‖S₀ r‖) = ‖S₀ r‖ by linear_combination ‖S₀ r‖ * hprod]⟩
  have hscale : (S₀ =o[atTop] fun r : ℝ ↦ r ^ (-(n : ℝ) / 2)) ↔
      ((fun r ↦ ((r ^ α : ℝ) : ℂ) * S₀ r) =o[atTop] fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [isLittleO_iff, isLittleO_iff]
    refine forall_congr' fun c ↦ imp_congr_right fun _ ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hc] with r hr hcr
      exact (hnorm c r hr).mp hcr
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hc] with r hr hcr
      exact (hnorm c r hr).mpr hcr
  rw [hscale, isLittleO_congr hS_rel EventuallyEq.rfl]
  exact ⟨fun h ↦ h.add hrem, fun h ↦ by simpa using h.sub hrem⟩

/-! ### Step (ii): Phase Rescaling, Boost Conditions & 3D Spherical Wave -/

/-- Step (ii) phase rescaling $u(r, \omega) = e^{-i k h(r)} \tilde{U}(r, \omega)$. -/
def phaseRescale {α : Type*} (k : ℝ) (h : ℝ → ℝ) (Utilde : ℝ → α → ℂ) (r : ℝ) (ω : α) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (h r : ℂ)) * Utilde r ω

theorem phaseRescale_def {α : Type*} (k : ℝ) (h : ℝ → ℝ) (Utilde : ℝ → α → ℂ) :
    phaseRescale k h Utilde = fun r ω ↦
      Complex.exp (-Complex.I * (k : ℂ) * (h r : ℂ)) * Utilde r ω := by rfl

@[simp]
theorem phaseRescale_apply {α : Type*} (k : ℝ) (h : ℝ → ℝ) (Utilde : ℝ → α → ℂ) (r : ℝ)
    (ω : α) :
    phaseRescale k h Utilde r ω =
      Complex.exp (-Complex.I * (k : ℂ) * (h r : ℂ)) * Utilde r ω := by rfl

/-- Step (ii) phase-rescaled Helmholtz operator in terms of the boost $H = d_r h$ and $d_r H$. -/
def step2HelmholtzOp (n : ℕ) (k : ℝ) (H dH : ℝ → ℝ)
    (u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (r : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℂ :=
  deriv (deriv (fun t ↦ u t ω)) r +
    2 * Complex.I * (k : ℂ) * (H r : ℂ) * deriv (fun t ↦ u t ω) r +
    (1 / (r : ℂ) ^ 2) * sphereLaplacianC (u r) ω +
    ((k : ℂ) ^ 2 * (1 - (H r : ℂ) ^ 2) - ((-(n : ℂ) * (2 - (n : ℂ))) / (4 * (r : ℂ) ^ 2)) +
      Complex.I * (k : ℂ) * (dH r : ℂ)) * u r ω

theorem step2HelmholtzOp_def (n : ℕ) (k : ℝ) (H dH : ℝ → ℝ)
    (u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) :
    step2HelmholtzOp n k H dH u = fun r ω ↦
      deriv (deriv (fun t ↦ u t ω)) r +
        2 * Complex.I * (k : ℂ) * (H r : ℂ) * deriv (fun t ↦ u t ω) r +
        (1 / (r : ℂ) ^ 2) * sphereLaplacianC (u r) ω +
        ((k : ℂ) ^ 2 * (1 - (H r : ℂ) ^ 2) - ((-(n : ℂ) * (2 - (n : ℂ))) / (4 * (r : ℂ) ^ 2)) +
          Complex.I * (k : ℂ) * (dH r : ℂ)) * u r ω := by rfl

@[simp]
theorem step2HelmholtzOp_apply (n : ℕ) (k : ℝ) (H dH : ℝ → ℝ)
    (u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (r : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    step2HelmholtzOp n k H dH u r ω =
      deriv (deriv (fun t ↦ u t ω)) r +
        2 * Complex.I * (k : ℂ) * (H r : ℂ) * deriv (fun t ↦ u t ω) r +
        (1 / (r : ℂ) ^ 2) * sphereLaplacianC (u r) ω +
        ((k : ℂ) ^ 2 * (1 - (H r : ℂ) ^ 2) - ((-(n : ℂ) * (2 - (n : ℂ))) / (4 * (r : ℂ) ^ 2)) +
          Complex.I * (k : ℂ) * (dH r : ℂ)) * u r ω := by rfl

private theorem hasDerivAt_phaseExp (k : ℝ) {h : ℝ → ℝ} {t : ℝ} (hh : DifferentiableAt ℝ h t) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (h s : ℂ)))
      ((-Complex.I * (k : ℂ) * ((deriv h t : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (h t : ℂ))) t := by
  simpa [mul_comm] using
    (hh.hasDerivAt.ofReal_comp.const_mul (-Complex.I * (k : ℂ))).cexp

/-- Exact Step (ii) conjugation identity: `step2HelmholtzOp` with boost $H = h'$ and $d_r H = h''$
applied to $u = e^{-i k h} \tilde{U}$ equals $e^{-i k h}$ times `step1HelmholtzOp` applied to
$\tilde{U}$. -/
theorem step2HelmholtzOp_phaseRescale {n : ℕ} (k : ℝ) {h : ℝ → ℝ}
    {Utilde : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ} {r : ℝ}
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh : ContDiffAt ℝ 2 h r) (hU_rad : ContDiffAt ℝ 2 (fun t ↦ Utilde t ω) r)
    (hU_ang : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) 2 (Utilde r)) :
    step2HelmholtzOp n k (deriv h) (deriv (deriv h)) (phaseRescale k h Utilde) r ω =
      Complex.exp (-Complex.I * (k : ℂ) * (h r : ℂ)) * step1HelmholtzOp n k Utilde r ω := by
  let E : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (k : ℂ) * (h t : ℂ))
  let f : ℝ → ℂ := fun t ↦ Utilde t ω
  have hh_diff : DifferentiableAt ℝ h r := hh.differentiableAt (by norm_num)
  have hdh_diff : DifferentiableAt ℝ (deriv h) r :=
    (hh.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf_diff : DifferentiableAt ℝ f r := hU_rad.differentiableAt (by norm_num)
  have hdf_diff : DifferentiableAt ℝ (deriv f) r :=
    (hU_rad.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1_ev : deriv (fun t ↦ phaseRescale k h Utilde t ω) =ᶠ[𝓝 r] fun t ↦
      E t * (deriv f t - Complex.I * (k : ℂ) * ((deriv h t : ℝ) : ℂ) * f t) := by
    filter_upwards [(hh.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num),
      (hU_rad.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)]
      with t hht hft
    have hd := ((hasDerivAt_phaseExp k hht).fun_mul hft.hasDerivAt).deriv
    simp only [phaseRescale_apply, E, f] at hd ⊢; rw [hd]; ring
  have hd1 : deriv (fun t ↦ phaseRescale k h Utilde t ω) r =
      E r * (deriv f r - Complex.I * (k : ℂ) * ((deriv h r : ℝ) : ℂ) * f r) := hd1_ev.self_of_nhds
  have hd2 : deriv (deriv (fun t ↦ phaseRescale k h Utilde t ω)) r =
      E r * (deriv (deriv f) r - 2 * Complex.I * (k : ℂ) * ((deriv h r : ℝ) : ℂ) * deriv f r -
        (k : ℂ) ^ 2 * ((deriv h r : ℝ) : ℂ) ^ 2 * f r -
        Complex.I * (k : ℂ) * ((deriv (deriv h) r : ℝ) : ℂ) * f r) := by
    rw [hd1_ev.deriv_eq]
    have hinner : HasDerivAt
        (fun t ↦ deriv f t - Complex.I * (k : ℂ) * ((deriv h t : ℝ) : ℂ) * f t)
        (deriv (deriv f) r - Complex.I * (k : ℂ) * ((deriv (deriv h) r : ℝ) : ℂ) * f r -
          Complex.I * (k : ℂ) * ((deriv h r : ℝ) : ℂ) * deriv f r) r := by
      convert hdf_diff.hasDerivAt.fun_sub
        ((hdh_diff.hasDerivAt.ofReal_comp.const_mul (Complex.I * (k : ℂ))).fun_mul
          hf_diff.hasDerivAt)
        using 1; ring
    rw [((hasDerivAt_phaseExp k hh_diff).fun_mul hinner).deriv]
    dsimp only [E]
    linear_combination ((k : ℂ) ^ 2 * ((deriv h r : ℝ) : ℂ) ^ 2 *
      Complex.exp (-Complex.I * (k : ℂ) * (h r : ℂ)) * f r) * Complex.I_sq
  have hsph : sphereLaplacianC (phaseRescale k h Utilde r) ω =
      E r * sphereLaplacianC (Utilde r) ω := sphereLaplacianC_const_mul _ hU_ang ω
  simp only [step2HelmholtzOp_apply, step1HelmholtzOp_apply, E, f] at hd1 hd2 hsph ⊢
  rw [hd1, hd2, hsph, phaseRescale_apply]
  linear_combination (-2 * (k : ℂ) ^ 2 * ((deriv h r : ℝ) : ℂ) ^ 2 *
    Complex.exp (-Complex.I * (k : ℂ) * (h r : ℂ)) * Utilde r ω) * Complex.I_sq

private theorem step2HelmholtzOp_id_of_eventually_one {n : ℕ} (k : ℝ)
    {u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ} {r : ℝ}
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hu_ev : (fun t ↦ u t ω) =ᶠ[𝓝 r] fun _ ↦ (1 : ℂ))
    (hu_ang : u r = fun _ ↦ (1 : ℂ)) :
    step2HelmholtzOp n k (deriv id) (deriv (deriv id)) u r ω =
      -((-(n : ℂ) * (2 - (n : ℂ))) / (4 * (r : ℂ) ^ 2)) := by
  have hd1_ev : deriv (fun t ↦ u t ω) =ᶠ[𝓝 r] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hu_ev.eventuallyEq_nhds] with t ht; rw [ht.deriv_eq]; simp
  have hd2 : deriv (deriv (fun t ↦ u t ω)) r = 0 := by rw [hd1_ev.deriv_eq]; simp
  have hdh1 : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := by ext t; simp
  have hdh2 : deriv (deriv (id : ℝ → ℝ)) r = 0 := by rw [hdh1]; simp
  rw [step2HelmholtzOp_apply, hd1_ev.self_of_nhds, hd2, hu_ang, sphereLaplacianC_const, hdh2,
    show deriv (id : ℝ → ℝ) r = 1 by simp]
  simp

private theorem contMDiff_radialFalloffRescale {n : ℕ}
    {U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ} {r : ℝ}
    (hU : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) 2 (U r)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) 2 (radialFalloffRescale n U r) := by
  let L : ℂ →L[ℝ] ℂ := (r ^ ((n : ℝ) / 2)) • ContinuousLinearMap.id ℝ ℂ
  exact (L.contDiff.contMDiff.comp hU).congr fun q ↦ by simp [L, Complex.real_smul]

/-- At $d = 2$ ($n = 1$), $k = 1$, $h = \mathrm{id}$, and $r = \pi$, the expression
$\pi^{\frac{1}{2} e^{-i \pi}}$ differs from $\pi^{1/2} e^{-i \pi}$ and fails the phase-rescaled
Helmholtz identity for $U(t, \omega) = t^{-1/2} e^{i t}$. -/
theorem erratum_step2_rhs_exponent_counterexample
    (ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ((Real.pi : ℂ) ^ (((1 : ℂ) / 2) * Complex.exp (-Complex.I * (Real.pi : ℂ))) ≠
      ((Real.pi ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ))) ∧
      let U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ :=
        fun t _ ↦ ((t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))
      let F := sphericalHelmholtzOp 1 1 U
      step2HelmholtzOp 1 1 (deriv id) (deriv (deriv id))
          (phaseRescale 1 id (radialFalloffRescale 1 U)) Real.pi ω ≠
        F Real.pi ω *
          (Real.pi : ℂ) ^ (((1 : ℂ) / 2) * Complex.exp (-Complex.I * (Real.pi : ℂ))) := by
  have hexp_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hscalar : (Real.pi : ℂ) ^ (((1 : ℂ) / 2) * Complex.exp (-Complex.I * (Real.pi : ℂ))) ≠
      ((Real.pi ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ)) := by
    rw [hexp_pi, show ((1 : ℂ) / 2) * (-1 : ℂ) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow Real.pi_pos.le]
    intro hEq
    have hre := congrArg Complex.re hEq
    simp only [Complex.ofReal_re, mul_neg, mul_one, Complex.neg_re] at hre
    linarith [Real.rpow_pos_of_pos Real.pi_pos (-(1 : ℝ) / 2),
      Real.rpow_pos_of_pos Real.pi_pos ((1 : ℝ) / 2)]
  refine ⟨hscalar, ?_⟩
  intro U F
  have hpi : 0 < Real.pi := Real.pi_pos
  have hU_rad : ContDiffAt ℝ 2 (fun t ↦ U t ω) Real.pi :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp Real.pi
      (Real.contDiffAt_rpow_const_of_ne hpi.ne')).mul
      (Complex.contDiff_exp.contDiffAt.comp Real.pi
        (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffAt)
  have hUt_rad : ContDiffAt ℝ 2 (fun t ↦ radialFalloffRescale 1 U t ω) Real.pi :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp Real.pi
      (Real.contDiffAt_rpow_const_of_ne hpi.ne')).mul hU_rad
  have hU_ang : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 2 (U Real.pi) := contMDiff_const
  have hUt_ang := contMDiff_radialFalloffRescale hU_ang
  have hconj : step2HelmholtzOp 1 1 (deriv id) (deriv (deriv id))
      (phaseRescale 1 id (radialFalloffRescale 1 U)) Real.pi ω =
      F Real.pi ω * (((Real.pi ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.pi : ℂ))) := by
    rw [step2HelmholtzOp_phaseRescale 1 contDiff_id.contDiffAt hUt_rad hUt_ang,
      step1HelmholtzOp_radialFalloffRescale 1 hpi hU_rad hU_ang]
    simp only [F, id_eq, Complex.ofReal_one]; ring
  have hu_one : ∀ {t : ℝ}, 0 < t → ∀ q,
      phaseRescale 1 id (radialFalloffRescale 1 U) t q = 1 := fun {t} ht _ ↦ by
    have hrp : (((t ^ ((1 : ℝ) / 2) : ℝ)) : ℂ) * (((t ^ (-(1 : ℝ) / 2) : ℝ)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add ht]; norm_num
    have hexp : Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    simp only [phaseRescale_apply, radialFalloffRescale_apply, U, id_eq, Complex.ofReal_one,
      Nat.cast_one, mul_one]
    linear_combination (((t ^ ((1 : ℝ) / 2) : ℝ)) : ℂ) *
      (((t ^ (-(1 : ℝ) / 2) : ℝ)) : ℂ) * hexp + hrp
  have hLHS_ne : step2HelmholtzOp 1 1 (deriv id) (deriv (deriv id))
      (phaseRescale 1 id (radialFalloffRescale 1 U)) Real.pi ω ≠ 0 := by
    rw [step2HelmholtzOp_id_of_eventually_one 1
      ((eventually_gt_nhds hpi).mono fun t ht ↦ hu_one ht ω) (funext fun q ↦ hu_one hpi q)]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    norm_num [hpi_ne]
  have hF_ne : F Real.pi ω ≠ 0 := fun h0 ↦ hLHS_ne (by rw [hconj, h0, zero_mul])
  rw [hconj]
  exact fun hbad ↦ hscalar (mul_left_cancel₀ hF_ne hbad).symm

/-- Asymptotic boost conditions $H(r) \le 1$ on $[0, \infty)$, $\lim_{r\to\infty} H(r) = 1$, and
$\lim_{r\to\infty} H'(r) = 0$ where $H = h'$. -/
def IsValidBoost (h : ℝ → ℝ) : Prop :=
  (∀ r : ℝ, 0 ≤ r → deriv h r ≤ 1) ∧
    Tendsto (deriv h) atTop (𝓝 1) ∧ Tendsto (deriv (deriv h)) atTop (𝓝 0)

theorem IsValidBoost_def (h : ℝ → ℝ) :
    IsValidBoost h = ((∀ r : ℝ, 0 ≤ r → deriv h r ≤ 1) ∧
      Tendsto (deriv h) atTop (𝓝 1) ∧ Tendsto (deriv (deriv h)) atTop (𝓝 0)) := by rfl

@[simp]
theorem isValidBoost_iff (h : ℝ → ℝ) :
    IsValidBoost h ↔ (∀ r : ℝ, 0 ≤ r → deriv h r ≤ 1) ∧
      Tendsto (deriv h) atTop (𝓝 1) ∧ Tendsto (deriv (deriv h)) atTop (𝓝 0) := by rfl

/-- The characteristic height function $h(r) = r$ satisfies `IsValidBoost`. -/
theorem isValidBoost_id : IsValidBoost id := by
  have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := by ext r; simp
  rw [isValidBoost_iff, hd1]
  exact ⟨fun _ _ ↦ le_rfl, tendsto_const_nhds, by simp⟩

/-- Wavenumber-independent Step (ii) Sommerfeld condition under $h'(r) \to 1$ and $u = O(1)$. -/
theorem sommerfeld_phaseRescale_iff {α : Type*} (k : ℝ) {h : ℝ → ℝ}
    {Utilde : ℝ → α → ℂ} {ω : α}
    (hh_diff : ∀ᶠ r in atTop, DifferentiableAt ℝ h r)
    (hU_diff : ∀ᶠ r in atTop, DifferentiableAt ℝ (fun t ↦ Utilde t ω) r)
    (hH : Tendsto (deriv h) atTop (𝓝 1))
    (hu_bdd : (fun r ↦ phaseRescale k h Utilde r ω) =O[atTop] fun _ : ℝ ↦ (1 : ℝ)) :
    ((fun r : ℝ ↦ deriv (fun t ↦ Utilde t ω) r - Complex.I * (k : ℂ) * Utilde r ω) =o[atTop]
        fun _ : ℝ ↦ (1 : ℝ)) ↔
      ((fun r : ℝ ↦ deriv (fun t ↦ phaseRescale k h Utilde t ω) r) =o[atTop]
        fun _ : ℝ ↦ (1 : ℝ)) := by
  let E : ℝ → ℂ := fun r ↦ Complex.exp (-Complex.I * (k : ℂ) * (h r : ℂ))
  let S₁ : ℝ → ℂ := fun r ↦ deriv (fun t ↦ Utilde t ω) r - Complex.I * (k : ℂ) * Utilde r ω
  let rem : ℝ → ℂ := fun r ↦
    (Complex.I * (k : ℂ) * (1 - ((deriv h r : ℝ) : ℂ))) * phaseRescale k h Utilde r ω
  have hrel : (fun r ↦ deriv (fun t ↦ phaseRescale k h Utilde t ω) r) =ᶠ[atTop]
      fun r ↦ E r * S₁ r + rem r := by
    filter_upwards [hh_diff, hU_diff] with r hhr hUr
    have hd := ((hasDerivAt_phaseExp k hhr).fun_mul hUr.hasDerivAt).deriv
    simp only [E, S₁, rem, phaseRescale_apply] at hd ⊢; rw [hd]; ring
  have hrem : rem =o[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    have hsub : Tendsto (fun r : ℝ ↦ 1 - ((deriv h r : ℝ) : ℂ)) atTop (𝓝 (1 - (1 : ℂ))) :=
      tendsto_const_nhds.sub ((Complex.continuous_ofReal.tendsto 1).comp hH)
    have hc : Tendsto (fun r : ℝ ↦ Complex.I * (k : ℂ) * (1 - ((deriv h r : ℝ) : ℂ)))
        atTop (𝓝 0) := by simpa using hsub.const_mul (Complex.I * (k : ℂ))
    simpa [rem, one_mul] using ((isLittleO_one_iff ℝ).mpr hc).mul_isBigO hu_bdd
  have hnormE : ∀ r : ℝ, ‖E r‖ = 1 := fun r ↦ by
    have hexp : -Complex.I * (k : ℂ) * (h r : ℂ) = ((-(k * h r) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [E]
    rw [hexp]
    exact Complex.norm_exp_ofReal_mul_I (-(k * h r))
  have hunit : (S₁ =o[atTop] fun _ : ℝ ↦ (1 : ℝ)) ↔
      ((fun r ↦ E r * S₁ r) =o[atTop] fun _ : ℝ ↦ (1 : ℝ)) := by
    simp only [isLittleO_iff, norm_mul, hnormE, one_mul]
  rw [hunit, isLittleO_congr hrel EventuallyEq.rfl]
  exact ⟨fun h ↦ h.add hrem, fun h ↦ by simpa using h.sub hrem⟩

/-- Outgoing spherical wave $U(r, \omega) = e^{i k r} / r$ in three dimensions
($d = 3$, $n = 2$). -/
def outgoingSphericalWave3D (k : ℝ) (r : ℝ)
    (_ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ)

theorem outgoingSphericalWave3D_def (k : ℝ) :
    outgoingSphericalWave3D k = fun (r : ℝ) _ω ↦
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) := by rfl

@[simp]
theorem outgoingSphericalWave3D_apply (k : ℝ) (r : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    outgoingSphericalWave3D k r ω =
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) := by rfl

/-- Under radial fall-off rescaling ($n = 2$) and characteristic phase rescaling
($h = \mathrm{id}$), the 3D outgoing spherical wave $e^{i k r} / r$ becomes $1$ on $(0, \infty)$. -/
theorem phaseRescale_radialFalloffRescale_outgoingSphericalWave3D (k : ℝ) {r : ℝ} (hr : 0 < r)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    phaseRescale k id (radialFalloffRescale 2 (outgoingSphericalWave3D k)) r ω = 1 := by
  simp only [phaseRescale_apply, radialFalloffRescale_apply, outgoingSphericalWave3D_apply, id_eq]
  have hrp : r ^ ((2 : ℕ) / 2 : ℝ) = r := by norm_num
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [hrp, mul_div_cancel₀ _ hr_ne, ← Complex.exp_add]
  ring_nf; exact Complex.exp_zero

/-- The 3D outgoing spherical wave $e^{i k r} / r$ solves the homogeneous spherical Helmholtz
equation on $(0, \infty)$. -/
theorem sphericalHelmholtzOp_outgoingSphericalWave3D (k : ℝ) {r : ℝ} (hr : 0 < r)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalHelmholtzOp 2 k (outgoingSphericalWave3D k) r ω = 0 := by
  have hU_rad : ContDiffAt ℝ 2 (fun t ↦ outgoingSphericalWave3D k t ω) r := by
    have hfun : (fun t ↦ outgoingSphericalWave3D k t ω) =ᶠ[𝓝 r] fun t : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * (((t ^ (-1 : ℝ) : ℝ)) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      rw [outgoingSphericalWave3D_apply, Real.rpow_neg_one, Complex.ofReal_inv, div_eq_mul_inv]
    refine ((Complex.contDiff_exp.contDiffAt.comp r
      (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffAt).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp r
        (Real.contDiffAt_rpow_const_of_ne hr.ne'))).congr_of_eventuallyEq hfun
  have hUt_rad : ContDiffAt ℝ 2
      (fun t ↦ radialFalloffRescale 2 (outgoingSphericalWave3D k) t ω) r :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp r
      (Real.contDiffAt_rpow_const_of_ne hr.ne')).mul hU_rad
  have hU_ang : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) 2 (outgoingSphericalWave3D k r) := contMDiff_const
  have hconj := step2HelmholtzOp_phaseRescale k (h := id) contDiff_id.contDiffAt hUt_rad
    (contMDiff_radialFalloffRescale hU_ang)
  rw [step1HelmholtzOp_radialFalloffRescale k hr hU_rad hU_ang,
    step2HelmholtzOp_id_of_eventually_one k
      ((eventually_gt_nhds hr).mono fun t ht ↦
        phaseRescale_radialFalloffRescale_outgoingSphericalWave3D k ht ω)
      (funext fun q ↦ phaseRescale_radialFalloffRescale_outgoingSphericalWave3D k hr q)] at hconj
  simp only [Nat.cast_ofNat, sub_self, mul_zero, zero_div, neg_zero] at hconj
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp hconj.symm).resolve_left (Complex.exp_ne_zero _)))
    |>.resolve_left (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'))

/-! ### Step (iii): General Compactification & Rational Hyperboloidal Coordinates -/

/-- Combined NIC rescaling and spatial compactification:
$u(\rho, \omega) = g(\rho)^{n/2} e^{-i k h(\rho)} U(g(\rho), \omega)$ ($d = n + 1$). -/
def nicGeneralRescale (n : ℕ) (k : ℝ) (g h : ℝ → ℝ)
    (U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (ρ : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℂ :=
  ((g ρ ^ ((n : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ)) * U (g ρ) ω

theorem nicGeneralRescale_def (n : ℕ) (k : ℝ) (g h : ℝ → ℝ)
    (U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) :
    nicGeneralRescale n k g h U = fun ρ ω ↦
      ((g ρ ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ)) * U (g ρ) ω := by rfl

@[simp]
theorem nicGeneralRescale_apply (n : ℕ) (k : ℝ) (g h : ℝ → ℝ)
    (U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (ρ : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    nicGeneralRescale n k g h U ρ ω =
      ((g ρ ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ)) * U (g ρ) ω := by rfl

/-- General compactified NIC Helmholtz operator with spatial mapping $r = g(\rho)$, inverse
Jacobian $G = (g')^{-1}$, and boost $H = G h'$. -/
def nicGeneralOp (n : ℕ) (k : ℝ) (g G H : ℝ → ℝ)
    (u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (ρ : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℂ :=
  (G ρ : ℂ) * deriv (deriv (fun s ↦ u s ω)) ρ +
    (((deriv G ρ : ℝ) : ℂ) + 2 * Complex.I * (k : ℂ) * (H ρ : ℂ)) * deriv (fun s ↦ u s ω) ρ +
    (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) * sphereLaplacianC (u ρ) ω +
    ((k : ℂ) ^ 2 * ((1 - (H ρ : ℂ) ^ 2) / (G ρ : ℂ)) -
      ((-(n : ℂ) * (2 - (n : ℂ))) / 4) * (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) +
      Complex.I * (k : ℂ) * ((deriv H ρ : ℝ) : ℂ)) * u ρ ω

theorem nicGeneralOp_def (n : ℕ) (k : ℝ) (g G H : ℝ → ℝ)
    (u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) :
    nicGeneralOp n k g G H u = fun ρ ω ↦
      (G ρ : ℂ) * deriv (deriv (fun s ↦ u s ω)) ρ +
        (((deriv G ρ : ℝ) : ℂ) + 2 * Complex.I * (k : ℂ) * (H ρ : ℂ)) * deriv (fun s ↦ u s ω) ρ +
        (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) * sphereLaplacianC (u ρ) ω +
        ((k : ℂ) ^ 2 * ((1 - (H ρ : ℂ) ^ 2) / (G ρ : ℂ)) -
          ((-(n : ℂ) * (2 - (n : ℂ))) / 4) * (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) +
          Complex.I * (k : ℂ) * ((deriv H ρ : ℝ) : ℂ)) * u ρ ω := by rfl

@[simp]
theorem nicGeneralOp_apply (n : ℕ) (k : ℝ) (g G H : ℝ → ℝ)
    (u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (ρ : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    nicGeneralOp n k g G H u ρ ω =
      (G ρ : ℂ) * deriv (deriv (fun s ↦ u s ω)) ρ +
        (((deriv G ρ : ℝ) : ℂ) + 2 * Complex.I * (k : ℂ) * (H ρ : ℂ)) * deriv (fun s ↦ u s ω) ρ +
        (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) * sphereLaplacianC (u ρ) ω +
        ((k : ℂ) ^ 2 * ((1 - (H ρ : ℂ) ^ 2) / (G ρ : ℂ)) -
          ((-(n : ℂ) * (2 - (n : ℂ))) / 4) * (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) +
          Complex.I * (k : ℂ) * ((deriv H ρ : ℝ) : ℂ)) * u ρ ω := by rfl

private theorem hasDerivAt_comp_real_complex {w : ℝ → ℂ} {g : ℝ → ℝ} {s : ℝ}
    (hw : DifferentiableAt ℝ w (g s)) (hg : DifferentiableAt ℝ g s) :
    HasDerivAt (fun t ↦ w (g t)) (((deriv g s : ℝ) : ℂ) * deriv w (g s)) s := by
  have hf := (hw.hasFDerivAt.comp s hg.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def, Complex.real_smul] using hf

/-- Master pullback and conjugation identity: for $g(\rho) > 0$, $g'(\rho) > 0$, $G = (g')^{-1}$
near $\rho$, and $H = G h'$ near $\rho$, `nicGeneralOp` applied to `nicGeneralRescale` pulls back
`sphericalHelmholtzOp` at $r = g(\rho)$. -/
theorem nicGeneralOp_nicGeneralRescale {n : ℕ} (k : ℝ) {g G h H : ℝ → ℝ}
    {U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ} {ρ : ℝ}
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hg_pos : 0 < g ρ) (hdg_pos : 0 < deriv g ρ)
    (hG : G =ᶠ[𝓝 ρ] fun s ↦ (deriv g s)⁻¹) (hH : H =ᶠ[𝓝 ρ] fun s ↦ G s * deriv h s)
    (hg : ContDiffAt ℝ 2 g ρ) (hh : ContDiffAt ℝ 2 h ρ)
    (hU_rad : ContDiffAt ℝ 2 (fun r ↦ U r ω) (g ρ))
    (hU_ang : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) 2 (U (g ρ))) :
    nicGeneralOp n k g G H (nicGeneralRescale n k g h U) ρ ω =
      ((1 / (G ρ : ℂ)) * ((g ρ ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ))) *
        sphericalHelmholtzOp n k U (g ρ) ω := by
  let w : ℝ → ℂ := fun r ↦ radialFalloffRescale n U r ω
  let E : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (k : ℂ) * (h s : ℂ))
  let u₀ : ℝ → ℂ := fun s ↦ nicGeneralRescale n k g h U s ω
  have hw_cd : ContDiffAt ℝ 2 w (g ρ) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (g ρ)
      (Real.contDiffAt_rpow_const_of_ne hg_pos.ne')).mul hU_rad
  have hdw_diff : DifferentiableAt ℝ (deriv w) (g ρ) :=
    (hw_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdg_cd : ContDiffAt ℝ 1 (deriv g) ρ := hg.derivWithin (m := 1) (by norm_num)
  have hG_cd : ContDiffAt ℝ 1 G ρ := (hdg_cd.inv hdg_pos.ne').congr_of_eventuallyEq hG
  have hH_cd : ContDiffAt ℝ 1 H ρ :=
    (hG_cd.mul (hh.derivWithin (m := 1) (by norm_num))).congr_of_eventuallyEq hH
  have hu_eq : u₀ = fun s ↦ E s * w (g s) := by
    ext s; simp only [u₀, E, w, nicGeneralRescale_apply, radialFalloffRescale_apply]; ring
  have hu_cd : ContDiffAt ℝ 2 u₀ ρ := by
    rw [hu_eq]
    exact (Complex.contDiff_exp.contDiffAt.comp ρ
      (contDiff_const.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ρ hh))).mul
      (hw_cd.comp ρ hg)
  have hG_at : G ρ = (deriv g ρ)⁻¹ := hG.self_of_nhds
  have hG_ne : (G ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rw [hG_at]; positivity)
  have hflux_ev : (fun s ↦ (G s : ℂ) * deriv u₀ s + Complex.I * (k : ℂ) * (H s : ℂ) * u₀ s)
      =ᶠ[𝓝 ρ] fun s ↦ E s * deriv w (g s) := by
    filter_upwards [hG, hH, hdg_cd.continuousAt.eventually (Ioi_mem_nhds hdg_pos),
      (hg.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num),
      (hh.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num),
      hg.continuousAt.eventually ((hw_cd.eventually (by simp)).mono fun r hr ↦
        hr.differentiableAt (by norm_num))] with s hGs hHs hdgs hgs hhs hws
    have hwcomp := hasDerivAt_comp_real_complex hws hgs
    have hdu_s : deriv u₀ s = (-Complex.I * (k : ℂ) * ((deriv h s : ℝ) : ℂ)) * E s * w (g s) +
        E s * (((deriv g s : ℝ) : ℂ) * deriv w (g s)) := by
      rw [hu_eq]; exact ((hasDerivAt_phaseExp k hhs).fun_mul hwcomp).deriv
    have hGs_mul : (G s : ℂ) * ((deriv g s : ℝ) : ℂ) = 1 := by
      rw [hGs, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hdgs.ne')]
    rw [hdu_s, hu_eq, hHs]; push_cast
    linear_combination (E s * deriv w (g s)) * hGs_mul
  have hflux_at : (G ρ : ℂ) * deriv u₀ ρ + Complex.I * (k : ℂ) * (H ρ : ℂ) * u₀ ρ =
      E ρ * deriv w (g ρ) := hflux_ev.self_of_nhds
  have hflux_deriv : ((deriv G ρ : ℝ) : ℂ) * deriv u₀ ρ + (G ρ : ℂ) * deriv (deriv u₀) ρ +
      Complex.I * (k : ℂ) * ((deriv H ρ : ℝ) : ℂ) * u₀ ρ +
      Complex.I * (k : ℂ) * (H ρ : ℂ) * deriv u₀ ρ =
      (-Complex.I * (k : ℂ) * ((deriv h ρ : ℝ) : ℂ)) *
        ((G ρ : ℂ) * deriv u₀ ρ + Complex.I * (k : ℂ) * (H ρ : ℂ) * u₀ ρ) +
      E ρ * (((deriv g ρ : ℝ) : ℂ) * deriv (deriv w) (g ρ)) := by
    have hG_diff := hG_cd.differentiableAt one_ne_zero
    have hH_diff := hH_cd.differentiableAt one_ne_zero
    have hdu_diff := (hu_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hu_diff := hu_cd.differentiableAt (by norm_num)
    have hL := (hG_diff.hasDerivAt.ofReal_comp.fun_mul hdu_diff.hasDerivAt).fun_add
      ((hH_diff.hasDerivAt.ofReal_comp.const_mul (Complex.I * (k : ℂ))).fun_mul hu_diff.hasDerivAt)
    have hdw_comp := hasDerivAt_comp_real_complex hdw_diff (hg.differentiableAt (by norm_num))
    have hR := (hasDerivAt_phaseExp k (hh.differentiableAt (by norm_num))).fun_mul hdw_comp
    have hd_eq := hL.deriv.symm.trans (hflux_ev.deriv_eq.trans hR.deriv)
    dsimp only [E] at hflux_at ⊢
    linear_combination hd_eq + (-Complex.I * (k : ℂ) * ((deriv h ρ : ℝ) : ℂ)) * hflux_at.symm
  have hdh_eq : ((deriv h ρ : ℝ) : ℂ) = (H ρ : ℂ) / (G ρ : ℂ) := by
    rw [hH.self_of_nhds, Complex.ofReal_mul, mul_div_cancel_left₀ _ hG_ne]
  have hdg_eq : ((deriv g ρ : ℝ) : ℂ) = 1 / (G ρ : ℂ) := by
    rw [hG_at, Complex.ofReal_inv, one_div, inv_inv]
  rw [hdh_eq, hdg_eq] at hflux_deriv
  have hstep1 := step1HelmholtzOp_radialFalloffRescale k hg_pos hU_rad hU_ang
  have hsph : sphereLaplacianC (nicGeneralRescale n k g h U ρ) ω =
      E ρ * sphereLaplacianC (radialFalloffRescale n U (g ρ)) ω := by
    have hfun : nicGeneralRescale n k g h U ρ =
        fun q ↦ E ρ * radialFalloffRescale n U (g ρ) q := by
      ext q; simp only [nicGeneralRescale_apply, radialFalloffRescale_apply, E]; ring
    rw [hfun, sphereLaplacianC_const_mul _ (contMDiff_radialFalloffRescale hU_ang) ω]
  have hg_ne : (g ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos.ne'
  have hu_at : u₀ ρ = E ρ * w (g ρ) := congrFun hu_eq ρ
  have hmain : (G ρ : ℂ) * deriv (deriv u₀) ρ +
      (((deriv G ρ : ℝ) : ℂ) + 2 * Complex.I * (k : ℂ) * (H ρ : ℂ)) * deriv u₀ ρ =
      ((k : ℂ) ^ 2 * ((H ρ : ℂ) ^ 2 / (G ρ : ℂ)) -
        Complex.I * (k : ℂ) * ((deriv H ρ : ℝ) : ℂ)) * (E ρ * w (g ρ)) +
      (1 / (G ρ : ℂ)) * E ρ * deriv (deriv w) (g ρ) := by
    rw [hu_at] at hflux_deriv
    field_simp [hG_ne] at hflux_deriv ⊢
    linear_combination hflux_deriv -
      ((k : ℂ) ^ 2 * (H ρ : ℂ) ^ 2 * E ρ * w (g ρ)) * Complex.I_sq
  have hgoal : nicGeneralOp n k g G H (nicGeneralRescale n k g h U) ρ ω =
      (1 / (G ρ : ℂ)) * E ρ * step1HelmholtzOp n k (radialFalloffRescale n U) (g ρ) ω := by
    rw [nicGeneralOp_apply, step1HelmholtzOp_apply]
    change (G ρ : ℂ) * deriv (deriv u₀) ρ +
      (((deriv G ρ : ℝ) : ℂ) + 2 * Complex.I * (k : ℂ) * (H ρ : ℂ)) * deriv u₀ ρ +
      (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) * sphereLaplacianC (nicGeneralRescale n k g h U ρ) ω +
      ((k : ℂ) ^ 2 * ((1 - (H ρ : ℂ) ^ 2) / (G ρ : ℂ)) -
        (-(n : ℂ) * (2 - (n : ℂ)) / 4) * (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) +
        Complex.I * (k : ℂ) * ((deriv H ρ : ℝ) : ℂ)) * u₀ ρ =
      (1 / (G ρ : ℂ)) * E ρ * (deriv (deriv w) (g ρ) +
        (1 / (g ρ : ℂ) ^ 2) * sphereLaplacianC (radialFalloffRescale n U (g ρ)) ω +
        ((k : ℂ) ^ 2 - -(n : ℂ) * (2 - (n : ℂ)) / (4 * (g ρ : ℂ) ^ 2)) * w (g ρ))
    have h12 : (G ρ : ℂ) * deriv (deriv u₀) ρ +
        (((deriv G ρ : ℝ) : ℂ) + 2 * Complex.I * (k : ℂ) * (H ρ : ℂ)) * deriv u₀ ρ +
        (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) * sphereLaplacianC (nicGeneralRescale n k g h U ρ) ω =
        ((k : ℂ) ^ 2 * ((H ρ : ℂ) ^ 2 / (G ρ : ℂ)) -
          Complex.I * (k : ℂ) * ((deriv H ρ : ℝ) : ℂ)) * (E ρ * w (g ρ)) +
        (1 / (G ρ : ℂ)) * E ρ * deriv (deriv w) (g ρ) +
        (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) *
          (E ρ * sphereLaplacianC (radialFalloffRescale n U (g ρ)) ω) := by
      rw [hmain, hsph]
    rw [h12, hu_at]
    field_simp [hG_ne, hg_ne]
    ring
  rw [hgoal, hstep1]
  dsimp only [E]
  ring

/-- Pointwise equivalence between the inhomogeneous compactified NIC equation and the spherical
Helmholtz equation at $r = g(\rho)$. -/
theorem nicGeneralOp_nicGeneralRescale_eq_iff {n : ℕ} (k : ℝ) {g G h H : ℝ → ℝ}
    {U F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ} {ρ : ℝ}
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hg_pos : 0 < g ρ) (hdg_pos : 0 < deriv g ρ)
    (hG : G =ᶠ[𝓝 ρ] fun s ↦ (deriv g s)⁻¹) (hH : H =ᶠ[𝓝 ρ] fun s ↦ G s * deriv h s)
    (hg : ContDiffAt ℝ 2 g ρ) (hh : ContDiffAt ℝ 2 h ρ)
    (hU_rad : ContDiffAt ℝ 2 (fun r ↦ U r ω) (g ρ))
    (hU_ang : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) 2 (U (g ρ))) :
    nicGeneralOp n k g G H (nicGeneralRescale n k g h U) ρ ω =
        (F (g ρ) ω / (G ρ : ℂ)) * ((g ρ ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ)) ↔
      sphericalHelmholtzOp n k U (g ρ) ω = F (g ρ) ω := by
  rw [nicGeneralOp_nicGeneralRescale k hg_pos hdg_pos hG hH hg hh hU_rad hU_ang]
  have hG_ne : (G ρ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [hG.self_of_nhds]; positivity)
  have hfac_ne : (1 / (G ρ : ℂ)) * ((g ρ ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (one_div_ne_zero hG_ne)
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hg_pos _).ne')) (Complex.exp_ne_zero _)
  have hR : (F (g ρ) ω / (G ρ : ℂ)) * ((g ρ ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ)) =
      ((1 / (G ρ : ℂ)) * ((g ρ ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ))) * F (g ρ) ω := by ring
  rw [hR]
  exact mul_right_inj' hfac_ne

/-- Identity recovery (`g = id`, `G = 1`, `H = 0`): `nicGeneralOp` reduces to `step1HelmholtzOp`. -/
theorem nicGeneralOp_id_eq_step1HelmholtzOp (n : ℕ) (k : ℝ)
    (u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (ρ : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    nicGeneralOp n k id (fun _ ↦ 1) (fun _ ↦ 0) u ρ ω = step1HelmholtzOp n k u ρ ω := by
  rw [nicGeneralOp_apply, step1HelmholtzOp_apply]
  simp only [id_eq, deriv_const, Complex.ofReal_one, Complex.ofReal_zero]
  ring

/-- In one spatial dimension ($n = 0$), identity coordinates recover `sphericalHelmholtzOp 0 k`. -/
theorem nicGeneralOp_zero_id_eq_sphericalHelmholtzOp (k : ℝ)
    (u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → ℂ) (ρ : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    nicGeneralOp 0 k id (fun _ ↦ 1) (fun _ ↦ 0) u ρ ω = sphericalHelmholtzOp 0 k u ρ ω := by
  rw [nicGeneralOp_id_eq_step1HelmholtzOp]
  simp [step1HelmholtzOp_apply, sphericalHelmholtzOp_apply]

/-- With identity spatial mapping and zero height, `nicGeneralOp` on `nicGeneralRescale` recovers
$\rho^{n/2} \cdot \mathrm{sphericalHelmholtzOp}$. -/
theorem nicGeneralOp_id_nicGeneralRescale {n : ℕ} (k : ℝ)
    {U : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hU_rad : ContDiffAt ℝ 2 (fun r ↦ U r ω) ρ)
    (hU_ang : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) 2 (U ρ)) :
    nicGeneralOp n k id (fun _ ↦ 1) (fun _ ↦ 0)
        (nicGeneralRescale n k id (fun _ ↦ 0) U) ρ ω =
      ((ρ ^ ((n : ℝ) / 2) : ℝ) : ℂ) * sphericalHelmholtzOp n k U ρ ω := by
  have hu : nicGeneralRescale n k id (fun _ ↦ 0) U = radialFalloffRescale n U := by
    ext s q; simp [nicGeneralRescale_apply, radialFalloffRescale_apply]
  rw [nicGeneralOp_id_eq_step1HelmholtzOp, hu,
    step1HelmholtzOp_radialFalloffRescale k hρ hU_rad hU_ang]

/-- Conformal factor $\Omega(\rho) = 1 - \rho$ for rational hyperboloidal compactification. -/
def nicOmega (ρ : ℝ) : ℝ := 1 - ρ

theorem nicOmega_def : nicOmega = fun ρ ↦ 1 - ρ := by rfl

@[simp]
theorem nicOmega_apply (ρ : ℝ) : nicOmega ρ = 1 - ρ := by rfl

/-- Rational spatial compactification map $g(\rho) = \frac{\rho}{1 - \rho}$. -/
def nicMap (ρ : ℝ) : ℝ := ρ / (1 - ρ)

theorem nicMap_def : nicMap = fun ρ ↦ ρ / (1 - ρ) := by rfl

@[simp]
theorem nicMap_apply (ρ : ℝ) : nicMap ρ = ρ / (1 - ρ) := by rfl

/-- Inverse compactification map $g^{-1}(r) = \frac{r}{1 + r}$ mapping $[0, \infty) \to [0, 1)$. -/
def nicInvMap (r : ℝ) : ℝ := r / (1 + r)

theorem nicInvMap_def : nicInvMap = fun r ↦ r / (1 + r) := by rfl

@[simp]
theorem nicInvMap_apply (r : ℝ) : nicInvMap r = r / (1 + r) := by rfl

/-- Metric factor $G(\rho) = (1 - \rho)^2 = \Omega(\rho)^2$. -/
def nicMetricFactor (ρ : ℝ) : ℝ := (1 - ρ) ^ 2

theorem nicMetricFactor_def : nicMetricFactor = fun ρ ↦ (1 - ρ) ^ 2 := by rfl

@[simp]
theorem nicMetricFactor_apply (ρ : ℝ) : nicMetricFactor ρ = (1 - ρ) ^ 2 := by rfl

/-- Hyperboloidal height function $h(\rho) = g(\rho) - \rho / K$. -/
def nicHeight (K ρ : ℝ) : ℝ := nicMap ρ - ρ / K

theorem nicHeight_def (K : ℝ) : nicHeight K = fun ρ ↦ nicMap ρ - ρ / K := by rfl

@[simp]
theorem nicHeight_apply (K ρ : ℝ) : nicHeight K ρ = nicMap ρ - ρ / K := by rfl

/-- Hyperboloidal boost $H(\rho) = G(\rho) h'(\rho) = 1 - \Omega(\rho)^2 / K$. -/
def nicBoost (K ρ : ℝ) : ℝ := 1 - nicOmega ρ ^ 2 / K

theorem nicBoost_def (K : ℝ) : nicBoost K = fun ρ ↦ 1 - nicOmega ρ ^ 2 / K := by rfl

@[simp]
theorem nicBoost_apply (K ρ : ℝ) : nicBoost K ρ = 1 - nicOmega ρ ^ 2 / K := by rfl

/-- Specific rational hyperboloidal Helmholtz operator on $[0, 1) \times S^n$. -/
def nicSpecificOp (n : ℕ) (k K : ℝ)
    (u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (ρ : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℂ :=
  ((nicOmega ρ : ℂ) ^ 2) * deriv (deriv (fun s ↦ u s ω)) ρ -
    2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
      deriv (fun s ↦ u s ω) ρ +
    (1 / (ρ : ℂ) ^ 2) * sphereLaplacianC (u ρ) ω +
    ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) -
      ((-(n : ℂ) * (2 - (n : ℂ))) / (4 * (ρ : ℂ) ^ 2)) +
      2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ ω

theorem nicSpecificOp_def (n : ℕ) (k K : ℝ)
    (u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) :
    nicSpecificOp n k K u = fun ρ ω ↦
      ((nicOmega ρ : ℂ) ^ 2) * deriv (deriv (fun s ↦ u s ω)) ρ -
        2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
          deriv (fun s ↦ u s ω) ρ +
        (1 / (ρ : ℂ) ^ 2) * sphereLaplacianC (u ρ) ω +
        ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) -
          ((-(n : ℂ) * (2 - (n : ℂ))) / (4 * (ρ : ℂ) ^ 2)) +
          2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ ω := by rfl

@[simp]
theorem nicSpecificOp_apply (n : ℕ) (k K : ℝ)
    (u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) (ρ : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    nicSpecificOp n k K u ρ ω =
      ((nicOmega ρ : ℂ) ^ 2) * deriv (deriv (fun s ↦ u s ω)) ρ -
        2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
          deriv (fun s ↦ u s ω) ρ +
        (1 / (ρ : ℂ) ^ 2) * sphereLaplacianC (u ρ) ω +
        ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) -
          ((-(n : ℂ) * (2 - (n : ℂ))) / (4 * (ρ : ℂ) ^ 2)) +
          2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ ω := by rfl

/-- Left-inverse identity `nicInvMap (nicMap ρ) = ρ` for `ρ ≠ 1`. -/
theorem nicInvMap_nicMap {ρ : ℝ} (hρ : ρ ≠ 1) : nicInvMap (nicMap ρ) = ρ := by
  have h1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  simp only [nicInvMap_apply, nicMap_apply]; field_simp [h1]; ring

/-- Right-inverse identity `nicMap (nicInvMap r) = r` for `r ≠ -1`. -/
theorem nicMap_nicInvMap {r : ℝ} (hr : r ≠ -1) : nicMap (nicInvMap r) = r := by
  have h1 : 1 + r ≠ 0 := fun h ↦ hr (by linarith)
  simp only [nicMap_apply, nicInvMap_apply]; field_simp [h1]; ring

/-- `nicMap` maps `[0, 1)` bijectively onto `[0, ∞)` with two-sided inverse `nicInvMap`. -/
theorem bijOn_nicMap : BijOn nicMap (Ico 0 1) (Ici 0) := by
  refine InvOn.bijOn ⟨fun ρ hρ ↦ nicInvMap_nicMap hρ.2.ne, fun r hr ↦ nicMap_nicInvMap ?_⟩
    (fun ρ hρ ↦ mem_Ici.mpr (div_nonneg hρ.1 (sub_pos.mpr hρ.2).le)) (fun r hr ↦ ?_)
  · exact fun h ↦ by linarith [mem_Ici.mp hr]
  · have hpos : 0 < 1 + r := by linarith [mem_Ici.mp hr]
    exact ⟨div_nonneg hr hpos.le, (div_lt_one hpos).mpr (by linarith)⟩

/-- As $\rho \to 1^-$, $g(\rho) = \frac{\rho}{1 - \rho} \to +\infty$. -/
theorem tendsto_nicMap_atTop : Tendsto nicMap (𝓝[<] 1) atTop := by
  have hev : nicMap =ᶠ[𝓝[<] 1] fun ρ : ℝ ↦ (1 - ρ)⁻¹ + (-1) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have h1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr (mem_Iio.mp hρ).ne'
    simp only [nicMap_apply]; field_simp [h1]; ring
  have hsub : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [show (0 : ℝ) = 1 - 1 by ring]
      exact ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact mem_Ioi.mpr (sub_pos.mpr hρ)
  exact ((tendsto_inv_nhdsGT_zero.comp hsub).atTop_add tendsto_const_nhds).congr' hev.symm

/-- Derivative of `nicMap` away from `ρ = 1`: `nicMap' ρ = ((1 - ρ) ^ 2)⁻¹`. -/
theorem hasDerivAt_nicMap {ρ : ℝ} (hρ : ρ ≠ 1) : HasDerivAt nicMap ((1 - ρ) ^ 2)⁻¹ ρ := by
  have h1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  rw [nicMap_def]
  have hd : HasDerivAt (fun s : ℝ ↦ s / (1 - s))
      ((1 * (1 - ρ) - ρ * (0 - 1)) / (1 - ρ) ^ 2) ρ :=
    (hasDerivAt_id ρ).div ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)) h1
  convert hd using 1; field_simp [h1]; ring

/-- Inverse Jacobian identity `(deriv nicMap ρ)⁻¹ = nicMetricFactor ρ` for `ρ ≠ 1`. -/
theorem deriv_nicMap_inv_eq_nicMetricFactor {ρ : ℝ} (hρ : ρ ≠ 1) :
    (deriv nicMap ρ)⁻¹ = nicMetricFactor ρ := by
  rw [(hasDerivAt_nicMap hρ).deriv, inv_inv, nicMetricFactor_apply]

/-- Boost identity `nicMetricFactor ρ * deriv (nicHeight K) ρ = nicBoost K ρ` for `ρ ≠ 1`. -/
theorem nicMetricFactor_mul_deriv_nicHeight_eq_nicBoost (K : ℝ) {ρ : ℝ} (hρ : ρ ≠ 1) :
    nicMetricFactor ρ * deriv (nicHeight K) ρ = nicBoost K ρ := by
  have h1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hd_lin : HasDerivAt (fun s : ℝ ↦ s / K) (1 / K) ρ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id ρ).mul_const K⁻¹
  have hd : deriv (nicHeight K) ρ = ((1 - ρ) ^ 2)⁻¹ - 1 / K := by
    rw [nicHeight_def]; exact ((hasDerivAt_nicMap hρ).sub hd_lin).deriv
  rw [hd, nicMetricFactor_apply, nicBoost_apply, nicOmega_apply]
  by_cases hK : K = 0
  · subst hK; simp [mul_inv_cancel₀ (pow_ne_zero 2 h1)]
  · field_simp [h1, hK]

/-- Specialization of `nicGeneralOp` to the rational hyperboloidal coordinate family on $(0, 1)$
for $K \ne 0$. -/
theorem nicGeneralOp_eq_nicSpecificOp (n : ℕ) (k : ℝ) {K : ℝ} (hK : K ≠ 0)
    (u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℂ) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    nicGeneralOp n k nicMap nicMetricFactor (nicBoost K) u ρ ω = nicSpecificOp n k K u ρ ω := by
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.1.ne'
  have h1c : (1 : ℂ) - (ρ : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr hρ.2.ne.symm : 1 - ρ ≠ 0)
  have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - ρ) ^ (2 - 1) * (0 - 1)) ρ :=
    ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).pow 2
  have hdG : deriv nicMetricFactor ρ = -2 * (1 - ρ) := by
    rw [nicMetricFactor_def, hd1.deriv]; ring
  have hdH : deriv (nicBoost K) ρ = 2 * (1 - ρ) / K := by
    have hfun : nicBoost K = fun s : ℝ ↦ 1 - (1 - s) ^ 2 * K⁻¹ := by
      ext s; simp [div_eq_mul_inv]
    rw [hfun, ((hasDerivAt_const ρ (1 : ℝ)).fun_sub (hd1.mul_const K⁻¹)).deriv]; ring
  rw [nicGeneralOp_apply, nicSpecificOp_apply, hdG, hdH]
  simp only [nicMetricFactor_apply, nicMap_apply, nicBoost_apply, nicOmega_apply]
  push_cast; field_simp [hρ0, h1c, hKc]; ring

end Papers.arxiv_2111_14217
