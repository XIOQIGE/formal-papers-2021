module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic Strip Differential Operators, Fourier Projections, and Poiseuille Governing PDEs

Carriers, differential operators, periodic $x$-integration by parts, pointwise $x$-Fourier
projections, and classical governing PDEs on $\mathbb{T} \times \mathbb{R}$
($\mathbb{T} = \mathbb{R} / (2\pi\mathbb{Z})$) around planar Poiseuille flow $(y^2, 0)$, under
standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Strip carrier and measure: `Torus2Pi`, `instFactTwoPiPos`, `PeriodicStrip`, `liftStrip`,
  `liftTimeStrip`, `volume_torus2Pi_eq_smul_haarAddCircle`,
  `integral_torus2Pi_eq_intervalIntegral`, `integrable_torus2Pi_iff_intervalIntegrable`
- Differential operators: `partialX`, `partialY`, `partialT`, `vecPartialT`, `grad2D`, `perpGrad2D`,
  `div2D`, `curl2D`, `laplacian2D`, `advect2D`, `vecAdvect2D`, `vecLaplacian2D`,
  `partialX_partialY_eq`, `div2D_perpGrad2D_eq_zero`, `curl2D_perpGrad2D_eq_laplacian2D`,
  `integral_torus2Pi_partialX_eq_zero`, `integral_torus2Pi_mul_partialX`
- Fourier projections: `xFourierCoeff`, `xFourierCoeff_eq_integral`, `shearProfile`, `projZero`,
  `projNonzero`, `projMode`, `projZero_projZero`, `projZero_projNonzero`,
  `projZero_add_projNonzero`, `partialX_projZero_eq_zero`, `projZero_partialX_eq_zero`,
  `partialX_partialX_projMode`
- Governing PDEs: `IsNavierStokes2DSolution`, `IsVorticityStreamSolution`, `poiseuilleVelocity`,
  `poiseuilleVorticity`, `poiseuilleStream`, `isVorticityStreamSolution_poiseuille`,
  `IsPoiseuillePerturbationSolution`, `isVorticityStreamSolution_add_poiseuille_iff`,
  `IsPoiseuillePerturbationSolution.shear_vorticity_eq`,
  `IsPoiseuillePerturbationSolution.nonShear_vorticity_eq`, `poiseuilleLinearOp`,
  `IsLinearizedPoiseuilleSolution`

## Source correspondence

- `\eqref{NS}`, `\eqref{NSvort}` (ll. 58–78): `IsNavierStokes2DSolution`,
  `IsVorticityStreamSolution`
- `\eqref{IVP Poiseuille}`, `\eqref{IVP linearized}` (ll. 79–97, 175–185): `poiseuilleVelocity`,
  `IsPoiseuillePerturbationSolution`, `isVorticityStreamSolution_add_poiseuille_iff`,
  `poiseuilleLinearOp`, `IsLinearizedPoiseuilleSolution`
- Fourier modes and `(467)`–`(468)` (ll. 158–175, 461–471): `xFourierCoeff`, `projZero`,
  `projNonzero`, `projMode`, `IsPoiseuillePerturbationSolution.shear_vorticity_eq`,
  `IsPoiseuillePerturbationSolution.nonShear_vorticity_eq`

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory

/-! ### 1. Canonical Periodic Strip Carrier and Measure Bridges -/

/-- The $2\pi$-periodic one-dimensional torus $\mathbb{T} = \mathbb{R} / (2\pi\mathbb{Z})$. -/
abbrev Torus2Pi : Type := AddCircle (2 * Real.pi)
/-- Positivity witness $0 < 2\pi$ enabling Haar measure and Fourier analysis on `Torus2Pi`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
/-- The two-dimensional $x$-periodic strip domain $\mathbb{T} \times \mathbb{R}$. -/
abbrev PeriodicStrip : Type := Torus2Pi × ℝ
/-- Periodic lift of a function on `PeriodicStrip` to $\mathbb{R} \times \mathbb{R}$. -/
abbrev liftStrip {α : Type*} (f : PeriodicStrip → α) (p : ℝ × ℝ) : α := f ((p.1 : Torus2Pi), p.2)
/-- Space-time periodic lift of a time-dependent field on `PeriodicStrip`. -/
abbrev liftTimeStrip {α : Type*} (F : ℝ → PeriodicStrip → α) (q : ℝ × (ℝ × ℝ)) : α :=
  F q.1 ((q.2.1 : Torus2Pi), q.2.2)

/-- Non-triviality of the $2\pi$-periodic torus `Torus2Pi`. -/
scoped instance instNontrivialTorus2Pi : Nontrivial Torus2Pi := by
  refine ⟨(0 : Torus2Pi), ((Real.pi : ℝ) : Torus2Pi), fun h ↦ ?_⟩
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp h.symm
  rw [zsmul_eq_mul] at hn; have hpi := Real.pi_pos
  rcases le_or_gt n 0 with hn0 | hn0
  · have hle : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn0; nlinarith
  · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
    nlinarith

/-- The period $2\pi$ vanishes in the quotient torus `Torus2Pi`. -/
@[scoped simp, scoped grind =] lemma coe_two_pi_torus2Pi : ((2 * Real.pi : ℝ) : Torus2Pi) = 0 :=
  AddCircle.coe_period (2 * Real.pi)
/-- The canonical volume on `Torus2Pi` equals $2\pi$ times `AddCircle.haarAddCircle`. -/
theorem volume_torus2Pi_eq_smul_haarAddCircle :
    (volume : Measure Torus2Pi) = ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle :=
  AddCircle.volume_eq_smul_haarAddCircle
/-- The total volume of `Torus2Pi` is $\mathrm{ofReal}(2\pi)$. -/
@[scoped grind =] theorem volume_torus2Pi_univ :
    (volume : Measure Torus2Pi) Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [volume_torus2Pi_eq_smul_haarAddCircle, smul_apply, measure_univ, smul_eq_mul, mul_one]
/-- Integration over `Torus2Pi` equals the interval integral over $[0, 2\pi]$ of the lift. -/
theorem integral_torus2Pi_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Torus2Pi → E) :
    ∫ x : Torus2Pi, g x = ∫ x in (0 : ℝ)..(2 * Real.pi), g (x : Torus2Pi) := by
  simpa only [zero_add] using (AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 g).symm
/-- Integration of a constant vector `c` over `Torus2Pi` scales `c` by $2\pi$. -/
theorem integral_torus2Pi_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) : (∫ _ : Torus2Pi, c) = (2 * Real.pi) • c := by
  rw [integral_const, Measure.real, volume_torus2Pi_univ,
    ENNReal.toReal_ofReal Real.two_pi_pos.le]
/-- Integrability on `Torus2Pi` is equivalent to interval integrability on $[0, 2\pi]$. -/
theorem integrable_torus2Pi_iff_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {g : Torus2Pi → E} : Integrable g (volume : Measure Torus2Pi) ↔
      IntervalIntegrable (fun x : ℝ ↦ g (x : Torus2Pi)) volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le, IntegrableOn,
    show Set.Ioc (0 : ℝ) (2 * Real.pi) = Set.Ioc 0 (0 + 2 * Real.pi) by simp,
    ← map_comap_subtype_coe measurableSet_Ioc,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).integrable_map_iff]
  simpa [Function.comp_def, AddCircle.coe_equivIoc] using
    (AddCircle.measurePreserving_equivIoc (2 * Real.pi) (a := 0)).integrable_comp_emb
      (AddCircle.measurableEquivIoc (2 * Real.pi) 0).measurableEmbedding
      (g := fun x : Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) ↦ g (x.1 : Torus2Pi))
/-- Every continuous function on `Torus2Pi` is integrable with respect to `volume`. -/
theorem integrable_torus2Pi_of_continuous {E : Type*} [NormedAddCommGroup E] {g : Torus2Pi → E}
    (hg : Continuous g) : Integrable g (volume : Measure Torus2Pi) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
/-- Continuity of `x ↦ g (x : Torus2Pi)` implies continuity on `Torus2Pi`. -/
theorem continuous_of_continuous_coe {α : Type*} [TopologicalSpace α] {g : Torus2Pi → α}
    (hg : Continuous (fun x : ℝ ↦ g (x : Torus2Pi))) : Continuous g :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hg

/-! ### 2. Spatial and Time Differential Operators on `PeriodicStrip` -/

/-- Spatial $x$-partial derivative $\partial_x f(z)$ along `Torus2Pi` on `PeriodicStrip`. -/
def partialX (f : PeriodicStrip → ℝ) (z : PeriodicStrip) : ℝ :=
  deriv (fun h : ℝ ↦ f (z.1 + (h : Torus2Pi), z.2)) 0
/-- Spatial $y$-partial derivative $\partial_y f(z)$ along `ℝ` on `PeriodicStrip`. -/
def partialY (f : PeriodicStrip → ℝ) (z : PeriodicStrip) : ℝ := deriv (fun y : ℝ ↦ f (z.1, y)) z.2
/-- Temporal partial derivative $\partial_t F(t, z)$ for a time-dependent scalar field. -/
def partialT {α : Type*} (F : ℝ → α → ℝ) (t : ℝ) (z : α) : ℝ := deriv (fun s : ℝ ↦ F s z) t
/-- Componentwise temporal partial derivative $\partial_t U = (\partial_t U_1, \partial_t U_2)$. -/
def vecPartialT {α : Type*} (U : ℝ → α → ℝ × ℝ) (t : ℝ) (z : α) : ℝ × ℝ :=
  (partialT (fun s p ↦ (U s p).1) t z, partialT (fun s p ↦ (U s p).2) t z)
/-- Two-dimensional gradient $\nabla f = (\partial_x f, \partial_y f)$ on `PeriodicStrip`. -/
def grad2D (f : PeriodicStrip → ℝ) (z : PeriodicStrip) : ℝ × ℝ := (partialX f z, partialY f z)
/-- Two-dimensional perpendicular gradient $\nabla^\perp f = (-\partial_y f, \partial_x f)$. -/
def perpGrad2D (f : PeriodicStrip → ℝ) (z : PeriodicStrip) : ℝ × ℝ := (-partialY f z, partialX f z)
/-- Two-dimensional divergence $\nabla \cdot u = \partial_x u_1 + \partial_y u_2$. -/
def div2D (u : PeriodicStrip → ℝ × ℝ) (z : PeriodicStrip) : ℝ :=
  partialX (fun p ↦ (u p).1) z + partialY (fun p ↦ (u p).2) z
/-- Two-dimensional scalar curl $\nabla^\perp \cdot u = -\partial_y u_1 + \partial_x u_2$. -/
def curl2D (u : PeriodicStrip → ℝ × ℝ) (z : PeriodicStrip) : ℝ :=
  -partialY (fun p ↦ (u p).1) z + partialX (fun p ↦ (u p).2) z
/-- Two-dimensional scalar Laplacian $\Delta f = \partial_x^2 f + \partial_y^2 f$. -/
def laplacian2D (f : PeriodicStrip → ℝ) (z : PeriodicStrip) : ℝ :=
  partialX (partialX f) z + partialY (partialY f) z
/-- Scalar advection $(u \cdot \nabla) f = u_1 \partial_x f + u_2 \partial_y f$. -/
def advect2D (u : PeriodicStrip → ℝ × ℝ) (f : PeriodicStrip → ℝ) (z : PeriodicStrip) : ℝ :=
  (u z).1 * partialX f z + (u z).2 * partialY f z
/-- Vector advection $(u \cdot \nabla) v = ((u \cdot \nabla) v_1, (u \cdot \nabla) v_2)$. -/
def vecAdvect2D (u v : PeriodicStrip → ℝ × ℝ) (z : PeriodicStrip) : ℝ × ℝ :=
  (advect2D u (fun p ↦ (v p).1) z, advect2D u (fun p ↦ (v p).2) z)
/-- Componentwise vector Laplacian $\Delta u = (\Delta u_1, \Delta u_2)$ on `PeriodicStrip`. -/
def vecLaplacian2D (u : PeriodicStrip → ℝ × ℝ) (z : PeriodicStrip) : ℝ × ℝ :=
  (laplacian2D (fun p ↦ (u p).1) z, laplacian2D (fun p ↦ (u p).2) z)

section EvalAPI
variable {α : Type*} (c : ℝ) (u v : PeriodicStrip → ℝ × ℝ) (f : PeriodicStrip → ℝ)
variable (F : ℝ → α → ℝ) (U : ℝ → α → ℝ × ℝ) (t : ℝ) (z : PeriodicStrip) (w : α)
lemma partialX_def : partialX f z = deriv (fun h : ℝ ↦ f (z.1 + (h : Torus2Pi), z.2)) 0 := rfl
lemma partialY_def : partialY f z = deriv (fun y : ℝ ↦ f (z.1, y)) z.2 := rfl
lemma partialT_def : partialT F t w = deriv (fun s : ℝ ↦ F s w) t := rfl
lemma vecPartialT_def : vecPartialT U t w =
    (partialT (fun s p ↦ (U s p).1) t w, partialT (fun s p ↦ (U s p).2) t w) := rfl
lemma grad2D_def : grad2D f z = (partialX f z, partialY f z) := rfl
lemma perpGrad2D_def : perpGrad2D f z = (-partialY f z, partialX f z) := rfl
lemma div2D_def : div2D u z = partialX (fun p ↦ (u p).1) z + partialY (fun p ↦ (u p).2) z := rfl
lemma curl2D_def : curl2D u z = -partialY (fun p ↦ (u p).1) z + partialX (fun p ↦ (u p).2) z := rfl
lemma laplacian2D_def : laplacian2D f z = partialX (partialX f) z + partialY (partialY f) z := rfl
lemma advect2D_def : advect2D u f z = (u z).1 * partialX f z + (u z).2 * partialY f z := rfl
lemma vecAdvect2D_def :
    vecAdvect2D u v z = (advect2D u (fun p ↦ (v p).1) z, advect2D u (fun p ↦ (v p).2) z) := rfl
lemma vecLaplacian2D_def :
    vecLaplacian2D u z = (laplacian2D (fun p ↦ (u p).1) z, laplacian2D (fun p ↦ (u p).2) z) := rfl
@[simp, grind =] lemma vecPartialT_fst :
    (vecPartialT U t w).1 = partialT (fun s p ↦ (U s p).1) t w := rfl
@[simp, grind =] lemma vecPartialT_snd :
    (vecPartialT U t w).2 = partialT (fun s p ↦ (U s p).2) t w := rfl
@[simp, grind =] lemma grad2D_fst : (grad2D f z).1 = partialX f z := rfl
@[simp, grind =] lemma grad2D_snd : (grad2D f z).2 = partialY f z := rfl
@[simp, grind =] lemma perpGrad2D_fst : (perpGrad2D f z).1 = -partialY f z := rfl
@[simp, grind =] lemma perpGrad2D_snd : (perpGrad2D f z).2 = partialX f z := rfl
@[simp, grind =] lemma vecAdvect2D_fst :
    (vecAdvect2D u v z).1 = advect2D u (fun p ↦ (v p).1) z := rfl
@[simp, grind =] lemma vecAdvect2D_snd :
    (vecAdvect2D u v z).2 = advect2D u (fun p ↦ (v p).2) z := rfl
@[simp, grind =] lemma vecLaplacian2D_fst :
    (vecLaplacian2D u z).1 = laplacian2D (fun p ↦ (u p).1) z := rfl
@[simp, grind =] lemma vecLaplacian2D_snd :
    (vecLaplacian2D u z).2 = laplacian2D (fun p ↦ (u p).2) z := rfl
@[simp] lemma partialX_const : partialX (fun _ ↦ c) z = 0 := deriv_const 0 c
@[simp, grind =] lemma partialX_zero : partialX 0 z = 0 := deriv_const 0 0
@[simp] lemma partialY_const : partialY (fun _ ↦ c) z = 0 := deriv_const z.2 c
@[simp, grind =] lemma partialY_zero : partialY 0 z = 0 := deriv_const z.2 0
@[simp] lemma partialT_const (g₀ : α → ℝ) : partialT (fun _ ↦ g₀) t w = 0 := deriv_const t (g₀ w)
@[simp] lemma laplacian2D_const : laplacian2D (fun _ ↦ c) z = 0 := by
  simp [laplacian2D_def, funext (partialX_const c), funext (partialY_const c)]
@[simp, grind =] lemma laplacian2D_zero : laplacian2D 0 z = 0 := laplacian2D_const 0 z
@[simp, grind =] lemma partialY_snd : partialY Prod.snd z = 1 := deriv_id z.2
@[simp] lemma partialX_neg : partialX (fun p ↦ -f p) z = -partialX f z := deriv.fun_neg
@[simp] lemma partialY_neg : partialY (fun p ↦ -f p) z = -partialY f z := deriv.fun_neg
@[simp] lemma laplacian2D_neg : laplacian2D (fun p ↦ -f p) z = -laplacian2D f z := by
  rw [laplacian2D_def, funext (partialX_neg f), funext (partialY_neg f),
    partialX_neg, partialY_neg, laplacian2D_def]; ring
end EvalAPI

/-- Periodic lift identity: `partialX f ((x : Torus2Pi), y)` equals the `ℝ`-derivative at `x`. -/
theorem partialX_coe (f : PeriodicStrip → ℝ) (x y : ℝ) :
    partialX f ((x : Torus2Pi), y) = deriv (fun x' : ℝ ↦ f ((x' : Torus2Pi), y)) x := by
  rw [partialX_def, show (fun h : ℝ ↦ f ((x : Torus2Pi) + (h : Torus2Pi), y)) =
      fun h : ℝ ↦ f (((x + h : ℝ) : Torus2Pi), y) from funext fun h ↦ by rw [AddCircle.coe_add]]
  simpa using deriv_comp_const_add (fun x' : ℝ ↦ f ((x' : Torus2Pi), y)) x 0
/-- Any function on `PeriodicStrip` depending only on $y$ has zero $x$-partial derivative. -/
@[simp] theorem partialX_of_indep_x (g : ℝ → ℝ) (z : PeriodicStrip) :
    partialX (fun p ↦ g p.2) z = 0 := deriv_const 0 (g z.2)

private lemma partialX_liftStrip_eq_fderiv {f : PeriodicStrip → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (liftStrip f) p) :
    liftStrip (partialX f) p = fderiv ℝ (liftStrip f) p (1, 0) := by
  change partialX f ((p.1 : Torus2Pi), p.2) = _; rw [partialX_coe]
  have hi : HasDerivAt (fun x : ℝ ↦ (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.1 hi).deriv
private lemma partialY_liftStrip_eq_fderiv {f : PeriodicStrip → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (liftStrip f) p) :
    liftStrip (partialY f) p = fderiv ℝ (liftStrip f) p (0, 1) := by
  change deriv (fun y : ℝ ↦ liftStrip f (p.1, y)) p.2 = _
  have hi : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2 hi).deriv

/-- Smoothness transfer from `liftStrip f` ($C^{m+1}$) to `liftStrip (partialX f)` ($C^m$). -/
theorem contDiff_liftStrip_partialX {m : ℕ} {f : PeriodicStrip → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) (liftStrip f)) : ContDiff ℝ m (liftStrip (partialX f)) := by
  rw [show liftStrip (partialX f) =
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)) ∘ fderiv ℝ (liftStrip f) from
    funext fun p ↦ partialX_liftStrip_eq_fderiv (hf.differentiable (by positivity) p)]
  exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp (hf.fderiv_right (m := m) (by simp))
/-- Smoothness transfer from `liftStrip f` ($C^{m+1}$) to `liftStrip (partialY f)` ($C^m$). -/
theorem contDiff_liftStrip_partialY {m : ℕ} {f : PeriodicStrip → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) (liftStrip f)) : ContDiff ℝ m (liftStrip (partialY f)) := by
  rw [show liftStrip (partialY f) =
      (ContinuousLinearMap.apply ℝ ℝ (0, 1)) ∘ fderiv ℝ (liftStrip f) from
    funext fun p ↦ partialY_liftStrip_eq_fderiv (hf.differentiable (by positivity) p)]
  exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp (hf.fderiv_right (m := m) (by simp))

private lemma partialX_add_of_diff {f g : PeriodicStrip → ℝ} (hf : Differentiable ℝ (liftStrip f))
    (hg : Differentiable ℝ (liftStrip g)) (z : PeriodicStrip) :
    partialX (fun p ↦ f p + g p) z = partialX f z + partialX g z := by
  rcases z with ⟨θ, y⟩; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  change liftStrip (partialX (fun p ↦ f p + g p)) (x, y) =
    liftStrip (partialX f) (x, y) + liftStrip (partialX g) (x, y)
  rw [partialX_liftStrip_eq_fderiv ((hf (x, y)).fun_add (hg (x, y))),
    partialX_liftStrip_eq_fderiv (hf (x, y)), partialX_liftStrip_eq_fderiv (hg (x, y)),
    fderiv_fun_add (hf (x, y)) (hg (x, y)), add_apply]
private lemma partialY_add_of_diff {f g : PeriodicStrip → ℝ} (hf : Differentiable ℝ (liftStrip f))
    (hg : Differentiable ℝ (liftStrip g)) (z : PeriodicStrip) :
    partialY (fun p ↦ f p + g p) z = partialY f z + partialY g z := by
  rcases z with ⟨θ, y⟩; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  change liftStrip (partialY (fun p ↦ f p + g p)) (x, y) =
    liftStrip (partialY f) (x, y) + liftStrip (partialY g) (x, y)
  rw [partialY_liftStrip_eq_fderiv ((hf (x, y)).fun_add (hg (x, y))),
    partialY_liftStrip_eq_fderiv (hf (x, y)), partialY_liftStrip_eq_fderiv (hg (x, y)),
    fderiv_fun_add (hf (x, y)) (hg (x, y)), add_apply]

section Linearity
variable {f g : PeriodicStrip → ℝ}
theorem perpGrad2D_add (hf : Differentiable ℝ (liftStrip f))
    (hg : Differentiable ℝ (liftStrip g)) (z : PeriodicStrip) :
    perpGrad2D (fun p ↦ f p + g p) z = perpGrad2D f z + perpGrad2D g z := by
  ext
  · simp only [perpGrad2D_fst, Prod.fst_add, partialY_add_of_diff hf hg z]; ring
  · exact partialX_add_of_diff hf hg z
theorem laplacian2D_add (hf : ContDiff ℝ 2 (liftStrip f)) (hg : ContDiff ℝ 2 (liftStrip g))
    (z : PeriodicStrip) :
    laplacian2D (fun p ↦ f p + g p) z = laplacian2D f z + laplacian2D g z := by
  have df := hf.differentiable two_ne_zero; have dg := hg.differentiable two_ne_zero
  rw [laplacian2D_def, funext (partialX_add_of_diff df dg), funext (partialY_add_of_diff df dg),
    partialX_add_of_diff ((contDiff_liftStrip_partialX (m := 1) hf).differentiable one_ne_zero)
      ((contDiff_liftStrip_partialX (m := 1) hg).differentiable one_ne_zero),
    partialY_add_of_diff ((contDiff_liftStrip_partialY (m := 1) hf).differentiable one_ne_zero)
      ((contDiff_liftStrip_partialY (m := 1) hg).differentiable one_ne_zero),
    laplacian2D_def, laplacian2D_def]; ring
theorem laplacian2D_sub (hf : ContDiff ℝ 2 (liftStrip f)) (hg : ContDiff ℝ 2 (liftStrip g))
    (z : PeriodicStrip) :
    laplacian2D (fun p ↦ f p - g p) z = laplacian2D f z - laplacian2D g z := by
  simpa only [sub_eq_add_neg, laplacian2D_neg] using
    laplacian2D_add (f := f) (g := fun p ↦ -g p) hf hg.neg z
theorem advect2D_add_left (u v : PeriodicStrip → ℝ × ℝ) (f : PeriodicStrip → ℝ)
    (z : PeriodicStrip) : advect2D (fun p ↦ u p + v p) f z = advect2D u f z + advect2D v f z := by
  simp only [advect2D_def, Prod.fst_add, Prod.snd_add]; ring
theorem advect2D_add_right (u : PeriodicStrip → ℝ × ℝ)
    (hf : Differentiable ℝ (liftStrip f)) (hg : Differentiable ℝ (liftStrip g))
    (z : PeriodicStrip) : advect2D u (fun p ↦ f p + g p) z = advect2D u f z + advect2D u g z := by
  simp only [advect2D_def, partialX_add_of_diff hf hg z, partialY_add_of_diff hf hg z]; ring
end Linearity

/-- Schwarz's theorem $\partial_x (\partial_y \psi) = \partial_y (\partial_x \psi)$ for $C^2$
lifts. -/
theorem partialX_partialY_eq {ψ : PeriodicStrip → ℝ} (hψ : ContDiff ℝ 2 (liftStrip ψ))
    (z : PeriodicStrip) : partialX (partialY ψ) z = partialY (partialX ψ) z := by
  rcases z with ⟨θ, y⟩; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hdf : DifferentiableAt ℝ (fderiv ℝ (liftStrip ψ)) (x, y) :=
    (hψ.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpx : liftStrip (partialX ψ) =
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)) ∘ fderiv ℝ (liftStrip ψ) :=
    funext fun p ↦ partialX_liftStrip_eq_fderiv (hψ.differentiable two_ne_zero p)
  have hpy : liftStrip (partialY ψ) =
      (ContinuousLinearMap.apply ℝ ℝ (0, 1)) ∘ fderiv ℝ (liftStrip ψ) :=
    funext fun p ↦ partialY_liftStrip_eq_fderiv (hψ.differentiable two_ne_zero p)
  have hdpx := hpx ▸ (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp (x, y) hdf.hasFDerivAt
  have hdpy := hpy ▸ (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp (x, y) hdf.hasFDerivAt
  change liftStrip (partialX (partialY ψ)) (x, y) = liftStrip (partialY (partialX ψ)) (x, y)
  rw [partialX_liftStrip_eq_fderiv hdpy.differentiableAt, hdpy.fderiv,
    partialY_liftStrip_eq_fderiv hdpx.differentiableAt, hdpx.fderiv]
  exact hψ.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-- Incompressibility $\nabla \cdot (\nabla^\perp \psi) = 0$ for $C^2$ stream functions. -/
theorem div2D_perpGrad2D_eq_zero {ψ : PeriodicStrip → ℝ} (hψ : ContDiff ℝ 2 (liftStrip ψ))
    (z : PeriodicStrip) : div2D (perpGrad2D ψ) z = 0 := by
  simp only [div2D_def, perpGrad2D_fst, perpGrad2D_snd, partialX_neg]
  rw [partialX_partialY_eq hψ z]; ring
/-- Vorticity of $\nabla^\perp \psi$ equals $\Delta \psi$. -/
@[simp, grind =] theorem curl2D_perpGrad2D_eq_laplacian2D (ψ : PeriodicStrip → ℝ)
    (z : PeriodicStrip) : curl2D (perpGrad2D ψ) z = laplacian2D ψ z := by
  simp only [curl2D_def, perpGrad2D_fst, perpGrad2D_snd, partialY_neg, neg_neg, laplacian2D_def]
  ring

/-- Periodic fundamental theorem of calculus on `Torus2Pi`: $\int_{\mathbb{T}} \partial_x f = 0$. -/
theorem integral_torus2Pi_partialX_eq_zero {f : PeriodicStrip → ℝ} {y : ℝ}
    (hd : Differentiable ℝ (fun x : ℝ ↦ f ((x : Torus2Pi), y)))
    (hi : Integrable (fun x : Torus2Pi ↦ partialX f (x, y))) :
    ∫ x : Torus2Pi, partialX f (x, y) = 0 := by
  rw [integral_torus2Pi_eq_intervalIntegral]
  have hcoe : (fun x : ℝ ↦ partialX f ((x : Torus2Pi), y)) =
      deriv (fun x : ℝ ↦ f ((x : Torus2Pi), y)) := funext fun x ↦ partialX_coe f x y
  rw [hcoe, intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hd x)
    (hcoe ▸ integrable_torus2Pi_iff_intervalIntegrable.mp hi), coe_two_pi_torus2Pi]; simp

/-- Periodic $x$-integration by parts on `Torus2Pi` with zero boundary term. -/
theorem integral_torus2Pi_mul_partialX {f g : PeriodicStrip → ℝ} {y : ℝ}
    (hdf : Differentiable ℝ (fun x : ℝ ↦ f ((x : Torus2Pi), y)))
    (hdg : Differentiable ℝ (fun x : ℝ ↦ g ((x : Torus2Pi), y)))
    (hif : Integrable (fun x : Torus2Pi ↦ partialX f (x, y) * g (x, y)))
    (hig : Integrable (fun x : Torus2Pi ↦ f (x, y) * partialX g (x, y))) :
    ∫ x : Torus2Pi, f (x, y) * partialX g (x, y) =
      -∫ x : Torus2Pi, partialX f (x, y) * g (x, y) := by
  have hleib : (fun θ : Torus2Pi ↦ partialX (fun p ↦ f p * g p) (θ, y)) =
      fun θ ↦ partialX f (θ, y) * g (θ, y) + f (θ, y) * partialX g (θ, y) := by
    ext θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [partialX_coe, partialX_coe, partialX_coe, deriv_fun_mul (hdf x) (hdg x)]
  have hzero := integral_torus2Pi_partialX_eq_zero (f := fun p ↦ f p * g p) (hdf.mul hdg)
    (hleib ▸ hif.add hig)
  rw [hleib, integral_add hif hig] at hzero; linarith

/-! ### 3. Pointwise $x$-Fourier Coefficients and Mode Projections -/

/-- Pointwise $j$-th horizontal Fourier coefficient $a_j(y)$ on `PeriodicStrip`. -/
def xFourierCoeff (f : PeriodicStrip → ℂ) (j : ℤ) (y : ℝ) : ℂ :=
  fourierCoeff (fun x : Torus2Pi ↦ f (x, y)) j
lemma xFourierCoeff_def (f : PeriodicStrip → ℂ) (j : ℤ) (y : ℝ) :
    xFourierCoeff f j y = fourierCoeff (fun x : Torus2Pi ↦ f (x, y)) j := rfl
/-- On `Torus2Pi`, `fourier j (x : Torus2Pi)` equals $e^{i j x}$. -/
theorem fourier_torus2Pi_coe (j : ℤ) (x : ℝ) :
    fourier j (x : Torus2Pi) = Complex.exp (Complex.I * (j : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]; congr 1
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast at hpi ⊢; field_simp [hpi]
/-- Explicit $[0, 2\pi]$ interval-integral formula for `xFourierCoeff`. -/
theorem xFourierCoeff_eq_intervalIntegral (f : PeriodicStrip → ℂ) (j : ℤ) (y : ℝ) :
    xFourierCoeff f j y = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        f ((x : Torus2Pi), y) * Complex.exp (-Complex.I * (j : ℂ) * (x : ℂ)) := by
  rw [xFourierCoeff_def,
    fourierCoeff_eq_intervalIntegral (fun x : Torus2Pi ↦ f (x, y)) j 0, zero_add, one_div]
  rw [Complex.real_smul]; push_cast; congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [smul_eq_mul, fourier_torus2Pi_coe (-j) x, mul_comm]; push_cast; ring_nf
/-- Explicit `Torus2Pi` integral formula for `xFourierCoeff`. -/
theorem xFourierCoeff_eq_integral (f : PeriodicStrip → ℂ) (j : ℤ) (y : ℝ) :
    xFourierCoeff f j y =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ x : Torus2Pi, f (x, y) * fourier (-j) x := by
  rw [xFourierCoeff_eq_intervalIntegral, integral_torus2Pi_eq_intervalIntegral]; congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [fourier_torus2Pi_coe (-j) x]; push_cast; ring_nf

/-- Horizontal mean $y \mapsto \frac{1}{2\pi} \int_{\mathbb{T}} f(x, y)\,\mathrm{d}x$. -/
def shearProfile (f : PeriodicStrip → ℝ) (y : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y)
/-- Zero $x$-Fourier mode projection $\mathbb{P}_0(f)(x, y) = \mathrm{shearProfile}\;f\;y$. -/
def projZero (f : PeriodicStrip → ℝ) (z : PeriodicStrip) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, z.2)
/-- Nonzero $x$-Fourier mode projection $\mathbb{P}_{\neq}(f) = f - \mathbb{P}_0(f)$. -/
def projNonzero (f : PeriodicStrip → ℝ) (z : PeriodicStrip) : ℝ := f z - projZero f z
/-- Componentwise zero $x$-Fourier mode projection on vector fields. -/
def vecProjZero (u : PeriodicStrip → ℝ × ℝ) (z : PeriodicStrip) : ℝ × ℝ :=
  (projZero (fun p ↦ (u p).1) z, projZero (fun p ↦ (u p).2) z)
/-- Componentwise nonzero $x$-Fourier mode projection on vector fields. -/
def vecProjNonzero (u : PeriodicStrip → ℝ × ℝ) (z : PeriodicStrip) : ℝ × ℝ :=
  (projNonzero (fun p ↦ (u p).1) z, projNonzero (fun p ↦ (u p).2) z)
lemma shearProfile_def (f : PeriodicStrip → ℝ) (y : ℝ) :
    shearProfile f y = (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y) := rfl
lemma projZero_def (f : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    projZero f z = (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, z.2) := rfl
lemma projNonzero_def (f : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    projNonzero f z = f z - projZero f z := rfl
lemma vecProjZero_def (u : PeriodicStrip → ℝ × ℝ) (z : PeriodicStrip) :
    vecProjZero u z = (projZero (fun p ↦ (u p).1) z, projZero (fun p ↦ (u p).2) z) := rfl
lemma vecProjNonzero_def (u : PeriodicStrip → ℝ × ℝ) (z : PeriodicStrip) :
    vecProjNonzero u z = (projNonzero (fun p ↦ (u p).1) z, projNonzero (fun p ↦ (u p).2) z) := rfl
@[simp, grind =] lemma vecProjZero_fst (u : PeriodicStrip → ℝ × ℝ) (z : PeriodicStrip) :
    (vecProjZero u z).1 = projZero (fun p ↦ (u p).1) z := rfl
@[simp, grind =] lemma vecProjZero_snd (u : PeriodicStrip → ℝ × ℝ) (z : PeriodicStrip) :
    (vecProjZero u z).2 = projZero (fun p ↦ (u p).2) z := rfl
@[simp, grind =] lemma vecProjNonzero_fst (u : PeriodicStrip → ℝ × ℝ) (z : PeriodicStrip) :
    (vecProjNonzero u z).1 = projNonzero (fun p ↦ (u p).1) z := rfl
@[simp, grind =] lemma vecProjNonzero_snd (u : PeriodicStrip → ℝ × ℝ) (z : PeriodicStrip) :
    (vecProjNonzero u z).2 = projNonzero (fun p ↦ (u p).2) z := rfl

/-- Projection $\mathbb{P}_k(f)$ onto the real $\pm k$-th $x$-Fourier band ($k \in \mathbb{N}$). -/
def projMode (k : ℕ) (f : PeriodicStrip → ℝ) (z : PeriodicStrip) : ℝ :=
  match k with
  | 0 => projZero f z
  | n + 1 =>
      (xFourierCoeff (fun p ↦ (f p : ℂ)) ((n + 1 : ℕ) : ℤ) z.2 * fourier ((n + 1 : ℕ) : ℤ) z.1 +
        xFourierCoeff (fun p ↦ (f p : ℂ)) (-((n + 1 : ℕ) : ℤ)) z.2 *
          fourier (-((n + 1 : ℕ) : ℤ)) z.1).re
@[simp, grind =] lemma projMode_zero (f : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    projMode 0 f z = projZero f z := rfl
@[simp, grind =] lemma projMode_succ (n : ℕ) (f : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    projMode (n + 1) f z =
      (xFourierCoeff (fun p ↦ (f p : ℂ)) ((n + 1 : ℕ) : ℤ) z.2 * fourier ((n + 1 : ℕ) : ℤ) z.1 +
        xFourierCoeff (fun p ↦ (f p : ℂ)) (-((n + 1 : ℕ) : ℤ)) z.2 *
          fourier (-((n + 1 : ℕ) : ℤ)) z.1).re := rfl

/-- Conjugate symmetry $\overline{a_j(y)} = a_{-j}(y)$ for real-valued strip functions. -/
theorem conj_xFourierCoeff_ofReal (f : PeriodicStrip → ℝ) (j : ℤ) (y : ℝ) :
    starRingEnd ℂ (xFourierCoeff (fun p ↦ (f p : ℂ)) j y) =
      xFourierCoeff (fun p ↦ (f p : ℂ)) (-j) y := by
  rw [xFourierCoeff_eq_integral, xFourierCoeff_eq_integral, map_mul, map_inv₀, ← integral_conj]
  congr 1; · simp [map_ofNat]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [map_mul, Complex.conj_ofReal, ← fourier_neg, neg_neg]

/-- Idempotence of horizontal-mean projection: $\mathbb{P}_0(\mathbb{P}_0 f) = \mathbb{P}_0 f$. -/
@[simp, grind =] theorem projZero_projZero (f : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    projZero (projZero f) z = projZero f z := by
  change (2 * Real.pi)⁻¹ * ∫ _ : Torus2Pi, shearProfile f z.2 = shearProfile f z.2
  rw [integral_torus2Pi_const, smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
/-- Orthogonality $\mathbb{P}_0(\mathbb{P}_{\neq} f) = 0$ for integrable horizontal slices. -/
theorem projZero_projNonzero {f : PeriodicStrip → ℝ} {z : PeriodicStrip}
    (hf : Integrable (fun x : Torus2Pi ↦ f (x, z.2))) : projZero (projNonzero f) z = 0 := by
  rw [projZero_def]
  have hc : Integrable (fun _ : Torus2Pi ↦ shearProfile f z.2) :=
    integrable_torus2Pi_of_continuous continuous_const
  change (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, (f (x, z.2) - shearProfile f z.2) = 0
  rw [integral_sub hf hc, integral_torus2Pi_const, smul_eq_mul, shearProfile_def,
    mul_inv_cancel_left₀ Real.two_pi_pos.ne', sub_self, mul_zero]
/-- Pointwise shear/non-shear decomposition $\mathbb{P}_0(f) + \mathbb{P}_{\neq}(f) = f$. -/
@[simp, grind =] theorem projZero_add_projNonzero (f : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    projZero f z + projNonzero f z = f z := add_sub_cancel (projZero f z) (f z)
/-- Pointwise vector shear/non-shear decomposition $\mathbb{P}_0(u) + \mathbb{P}_{\neq}(u) = u$. -/
@[simp, grind =] theorem vecProjZero_add_vecProjNonzero (u : PeriodicStrip → ℝ × ℝ)
    (z : PeriodicStrip) : vecProjZero u z + vecProjNonzero u z = u z := by ext <;> simp
/-- Horizontal derivative of the $x$-independent projection $\mathbb{P}_0 f$ vanishes. -/
@[simp, grind =] theorem partialX_projZero_eq_zero (f : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    partialX (projZero f) z = 0 := partialX_of_indep_x (shearProfile f) z
/-- Subtracting $\mathbb{P}_0 f$ leaves $\partial_x$ unchanged. -/
@[simp, grind =] theorem partialX_projNonzero (f : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    partialX (projNonzero f) z = partialX f z := deriv_sub_const (shearProfile f z.2)
/-- Horizontal mean of an $x$-derivative vanishes: $\mathbb{P}_0(\partial_x f) = 0$. -/
theorem projZero_partialX_eq_zero {f : PeriodicStrip → ℝ} {z : PeriodicStrip}
    (hd : Differentiable ℝ (fun x : ℝ ↦ f ((x : Torus2Pi), z.2)))
    (hi : Integrable (fun x : Torus2Pi ↦ partialX f (x, z.2))) :
    projZero (partialX f) z = 0 := by
  rw [projZero_def, integral_torus2Pi_partialX_eq_zero hd hi, mul_zero]
/-- $C^1$ lift specialization of `projZero_partialX_eq_zero`. -/
theorem projZero_partialX_eq_zero_of_contDiff {f : PeriodicStrip → ℝ}
    (hf : ContDiff ℝ 1 (liftStrip f)) (z : PeriodicStrip) : projZero (partialX f) z = 0 := by
  have hx : ContDiff ℝ 1 (fun x : ℝ ↦ f ((x : Torus2Pi), z.2)) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  refine projZero_partialX_eq_zero (hx.differentiable one_ne_zero)
    (integrable_torus2Pi_of_continuous (continuous_of_continuous_coe ?_))
  simpa only [funext fun x ↦ partialX_coe f x z.2] using hx.continuous_deriv le_rfl

@[simp] theorem projZero_const_mul (c : ℝ) (f : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    projZero (fun p ↦ c * f p) z = c * projZero f z := by
  rw [projZero_def, projZero_def, integral_const_mul]; ring
@[simp] theorem projZero_neg (f : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    projZero (fun p ↦ -f p) z = -projZero f z := by simpa using projZero_const_mul (-1 : ℝ) f z
theorem projZero_mul_of_indep_x (g : ℝ → ℝ) (f : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    projZero (fun p ↦ g p.2 * f p) z = g z.2 * projZero f z := projZero_const_mul (g z.2) f z

/-- Smoothness of `shearProfile f` from smoothness of `liftStrip f`. -/
theorem contDiff_shearProfile {n : ℕ∞} {f : PeriodicStrip → ℝ}
    (hf : ContDiff ℝ n (liftStrip f)) : ContDiff ℝ n (shearProfile f) := by
  have hint := (hf.comp (contDiff_snd.prodMk contDiff_fst)).parametric_intervalIntegral
    (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
  rw [show shearProfile f = fun y ↦ (2 * Real.pi)⁻¹ *
      ∫ x in (0 : ℝ)..(2 * Real.pi), liftStrip f (x, y) from
    funext fun y ↦ by rw [shearProfile_def, integral_torus2Pi_eq_intervalIntegral]]
  exact contDiff_const.mul hint

private lemma deriv_parametric_two_pi {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (s₀ : ℝ) :
    deriv (fun s : ℝ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), G s x) s₀ =
      ∫ x in (0 : ℝ)..(2 * Real.pi), deriv (fun s : ℝ ↦ G s x) s₀ := by
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (x₀ := s₀) Filter.univ_mem (a := (0 : ℝ)) (b := 2 * Real.pi) hG.contDiffOn
  have hcont_d : Continuous (fun x : ℝ ↦ deriv (fun s : ℝ ↦ G s x) s₀) := by
    have heq : (fun x : ℝ ↦ deriv (fun s : ℝ ↦ G s x) s₀) =
        fun x : ℝ ↦ fderiv ℝ (Function.uncurry G) (s₀, x) (1, 0) := funext fun x ↦ by
      have hi : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) s₀ :=
        (hasDerivAt_id' s₀).prodMk (hasDerivAt_const s₀ x)
      exact ((hG.differentiable one_ne_zero (s₀, x)).hasFDerivAt.comp_hasDerivAt s₀ hi).deriv
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      ((hG.fderiv_right (m := 0) (by simp)).continuous.comp (continuous_const.prodMk continuous_id))
  have hc : Continuous (fun x : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ G s x) s₀) := by
    rw [show (fun x : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ G s x) s₀) = fun x : ℝ ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (fun s : ℝ ↦ G s x) s₀)
      from funext fun _ ↦ ContinuousLinearMap.ext_ring (one_mul _).symm]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp hcont_d
  rw [hfd.hasDerivAt.deriv, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ContinuousLinearMap.integral_apply hc.integrableOn_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact intervalIntegral.integral_congr fun _ _ ↦ rfl

/-- Commutation $\partial_y (\mathbb{P}_0 f) = \mathbb{P}_0 (\partial_y f)$ for $C^1$ fields. -/
theorem partialY_projZero {f : PeriodicStrip → ℝ} (hf : ContDiff ℝ 1 (liftStrip f))
    (z : PeriodicStrip) : partialY (projZero f) z = projZero (partialY f) z := by
  have hG : ContDiff ℝ 1 (Function.uncurry (fun y x : ℝ ↦ liftStrip f (x, y))) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst)
  change deriv (fun y : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y)) z.2 = _
  simp only [integral_torus2Pi_eq_intervalIntegral]
  rw [deriv_const_mul_field, deriv_parametric_two_pi hG z.2, projZero_def,
    integral_torus2Pi_eq_intervalIntegral]; rfl
/-- Commutation $\partial_t (\mathbb{P}_0 F) = \mathbb{P}_0 (\partial_t F)$ for space-time $C^1$
fields. -/
theorem partialT_projZero {F : ℝ → PeriodicStrip → ℝ} (hF : ContDiff ℝ 1 (liftTimeStrip F))
    (t : ℝ) (z : PeriodicStrip) :
    partialT (fun s ↦ projZero (F s)) t z = projZero (partialT F t) z := by
  have hG : ContDiff ℝ 1 (Function.uncurry (fun s x : ℝ ↦ F s ((x : Torus2Pi), z.2))) :=
    hF.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  change deriv (fun s : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, F s (x, z.2)) t = _
  simp only [integral_torus2Pi_eq_intervalIntegral]
  rw [deriv_const_mul_field, deriv_parametric_two_pi hG t, projZero_def,
    integral_torus2Pi_eq_intervalIntegral]; rfl

/-- Trigonometric cosine-sine representation of `projMode (n + 1)` on the universal cover. -/
theorem projMode_succ_coe (n : ℕ) (f : PeriodicStrip → ℝ) (x y : ℝ) :
    projMode (n + 1) f ((x : Torus2Pi), y) =
      2 * ((xFourierCoeff (fun p ↦ (f p : ℂ)) ((n + 1 : ℕ) : ℤ) y).re * Real.cos ((n + 1 : ℝ) * x) -
        (xFourierCoeff (fun p ↦ (f p : ℂ)) ((n + 1 : ℕ) : ℤ) y).im *
          Real.sin ((n + 1 : ℝ) * x)) := by
  set k : ℤ := ((n + 1 : ℕ) : ℤ); set a := xFourierCoeff (fun p ↦ (f p : ℂ)) k y
  have hconj : xFourierCoeff (fun p ↦ (f p : ℂ)) (-k) y * fourier (-k) (x : Torus2Pi) =
      starRingEnd ℂ (a * fourier k (x : Torus2Pi)) := by
    rw [map_mul, conj_xFourierCoeff_ofReal, fourier_neg]
  rw [projMode_succ, show ((n + 1 : ℕ) : ℤ) = k from rfl,
    show a * fourier k (x : Torus2Pi) +
        xFourierCoeff (fun p ↦ (f p : ℂ)) (-k) y * fourier (-k) (x : Torus2Pi) =
      a * fourier k (x : Torus2Pi) + starRingEnd ℂ (a * fourier k (x : Torus2Pi)) from
        congrArg _ hconj, Complex.add_conj,
    show fourier k (x : Torus2Pi) = Complex.exp (((((n + 1 : ℝ) * x) : ℝ) : ℂ) * Complex.I) by
      rw [fourier_torus2Pi_coe]; congr 1; push_cast [k]; ring]
  simp only [Complex.mul_re, Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Eigenfunction identity $\partial_x^2 (\mathbb{P}_k f)(z) = -k^2 \mathbb{P}_k f(z)$. -/
theorem partialX_partialX_projMode (k : ℕ) (f : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    partialX (partialX (projMode k f)) z = -(k : ℝ) ^ 2 * projMode k f z := by
  cases k with
  | zero =>
    rw [show projMode 0 f = projZero f from rfl,
      show partialX (projZero f) = 0 from funext (partialX_projZero_eq_zero f)]; simp
  | succ n =>
    rcases z with ⟨θ, y⟩; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    set c := (xFourierCoeff (fun p ↦ (f p : ℂ)) ((n + 1 : ℕ) : ℤ) y).re
    set s := (xFourierCoeff (fun p ↦ (f p : ℂ)) ((n + 1 : ℕ) : ℤ) y).im
    set ω : ℝ := (n + 1 : ℝ)
    have h1 : ∀ x' : ℝ, partialX (projMode (n + 1) f) ((x' : Torus2Pi), y) =
        2 * ω * (-c * Real.sin (ω * x') - s * Real.cos (ω * x')) := fun x' ↦ by
      rw [partialX_coe, show (fun x'' : ℝ ↦ projMode (n + 1) f ((x'' : Torus2Pi), y)) =
          fun x'' : ℝ ↦ 2 * (c * Real.cos (ω * x'') - s * Real.sin (ω * x'')) from
        funext fun x'' ↦ projMode_succ_coe n f x'' y,
        ((((((hasDerivAt_id' x').const_mul ω).cos).const_mul c).fun_sub
          ((((hasDerivAt_id' x').const_mul ω).sin).const_mul s)).const_mul 2).deriv]; ring
    rw [partialX_coe, funext h1, projMode_succ_coe,
      ((((((hasDerivAt_id' x).const_mul ω).sin).const_mul (-c)).fun_sub
        ((((hasDerivAt_id' x).const_mul ω).cos).const_mul s)).const_mul (2 * ω)).deriv]
    push_cast [ω, c, s]; ring

/-! ### 4. Governing PDEs, Poiseuille Steady State, and Perturbation Equivalence -/

private lemma contDiff_liftTimeStrip_slice {m : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → PeriodicStrip → E} (hF : ContDiff ℝ m (liftTimeStrip F))
    (t : ℝ) : ContDiff ℝ m (liftStrip (F t)) := hF.comp (contDiff_const.prodMk contDiff_id)
private lemma diffAt_tSlice {F : ℝ → PeriodicStrip → ℝ}
    (hF : Differentiable ℝ (liftTimeStrip F)) (t : ℝ) (z : PeriodicStrip) :
    DifferentiableAt ℝ (fun s : ℝ ↦ F s z) t := by
  rcases z with ⟨θ, y⟩; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hg : DifferentiableAt ℝ (liftTimeStrip F) (t, (x, y)) := hF (t, (x, y))
  have hi : DifferentiableAt ℝ (fun s : ℝ ↦ (s, (x, y))) t :=
    differentiableAt_id.prodMk (differentiableAt_const (x, y))
  exact hg.comp t hi
private lemma cont_xSlice {f : PeriodicStrip → ℝ} (hf : Continuous (liftStrip f)) (y : ℝ) :
    Continuous (fun x : Torus2Pi ↦ f (x, y)) :=
  continuous_of_continuous_coe (hf.comp (continuous_id.prodMk continuous_const))
private lemma projZero_add_of_cont {f g : PeriodicStrip → ℝ} (hf : Continuous (liftStrip f))
    (hg : Continuous (liftStrip g)) (z : PeriodicStrip) :
    projZero (fun p ↦ f p + g p) z = projZero f z + projZero g z := by
  rw [projZero_def, projZero_def, projZero_def,
    integral_add (integrable_torus2Pi_of_continuous (cont_xSlice hf z.2))
      (integrable_torus2Pi_of_continuous (cont_xSlice hg z.2)), mul_add]
private lemma projZero_sub_of_cont {f g : PeriodicStrip → ℝ} (hf : Continuous (liftStrip f))
    (hg : Continuous (liftStrip g)) (z : PeriodicStrip) :
    projZero (fun p ↦ f p - g p) z = projZero f z - projZero g z := by
  rw [projZero_def, projZero_def, projZero_def,
    integral_sub (integrable_torus2Pi_of_continuous (cont_xSlice hf z.2))
      (integrable_torus2Pi_of_continuous (cont_xSlice hg z.2)), mul_sub]

/-- Classical solution predicate for 2D incompressible Navier–Stokes `\eqref{NS}` for $t \ge 0$. -/
def IsNavierStokes2DSolution (ν : ℝ) (U : ℝ → PeriodicStrip → ℝ × ℝ)
    (P : ℝ → PeriodicStrip → ℝ) : Prop :=
  ContDiff ℝ 2 (liftTimeStrip U) ∧ ContDiff ℝ 1 (liftTimeStrip P) ∧
    (∀ t ≥ 0, ∀ z, vecPartialT U t z + vecAdvect2D (U t) (U t) z + grad2D (P t) z -
      ν • vecLaplacian2D (U t) z = 0) ∧ ∀ t ≥ 0, ∀ z, div2D (U t) z = 0
@[simp, grind =] lemma isNavierStokes2DSolution_iff {ν : ℝ} {U : ℝ → PeriodicStrip → ℝ × ℝ}
    {P : ℝ → PeriodicStrip → ℝ} : IsNavierStokes2DSolution ν U P ↔
      ContDiff ℝ 2 (liftTimeStrip U) ∧ ContDiff ℝ 1 (liftTimeStrip P) ∧
        (∀ t ≥ 0, ∀ z, vecPartialT U t z + vecAdvect2D (U t) (U t) z + grad2D (P t) z -
          ν • vecLaplacian2D (U t) z = 0) ∧ ∀ t ≥ 0, ∀ z, div2D (U t) z = 0 := Iff.rfl
/-- Classical solution predicate for 2D vorticity–stream `\eqref{NSvort}` for $t \ge 0$. -/
def IsVorticityStreamSolution (ν : ℝ) (Ω Ψ : ℝ → PeriodicStrip → ℝ)
    (U : ℝ → PeriodicStrip → ℝ × ℝ) : Prop :=
  ContDiff ℝ 2 (liftTimeStrip Ω) ∧ ContDiff ℝ 2 (liftTimeStrip Ψ) ∧
    (∀ t ≥ 0, ∀ z, partialT Ω t z + advect2D (U t) (Ω t) z - ν * laplacian2D (Ω t) z = 0) ∧
    (∀ t ≥ 0, ∀ z, Ω t z = laplacian2D (Ψ t) z) ∧ ∀ t ≥ 0, ∀ z, U t z = perpGrad2D (Ψ t) z
@[simp, grind =] lemma isVorticityStreamSolution_iff {ν : ℝ} {Ω Ψ : ℝ → PeriodicStrip → ℝ}
    {U : ℝ → PeriodicStrip → ℝ × ℝ} : IsVorticityStreamSolution ν Ω Ψ U ↔
      ContDiff ℝ 2 (liftTimeStrip Ω) ∧ ContDiff ℝ 2 (liftTimeStrip Ψ) ∧
        (∀ t ≥ 0, ∀ z, partialT Ω t z + advect2D (U t) (Ω t) z - ν * laplacian2D (Ω t) z = 0) ∧
        (∀ t ≥ 0, ∀ z, Ω t z = laplacian2D (Ψ t) z) ∧
        ∀ t ≥ 0, ∀ z, U t z = perpGrad2D (Ψ t) z := Iff.rfl

/-- Stationary planar Poiseuille velocity field $U_P(x, y) = (y^2, 0)$ on `PeriodicStrip`. -/
def poiseuilleVelocity (z : PeriodicStrip) : ℝ × ℝ := (z.2 ^ 2, 0)
/-- Stationary planar Poiseuille vorticity $\Omega_P(x, y) = -2y$ on `PeriodicStrip`. -/
def poiseuilleVorticity (z : PeriodicStrip) : ℝ := -2 * z.2
/-- Stationary planar Poiseuille stream function $\Psi_P(x, y) = -y^3 / 3$ on `PeriodicStrip`. -/
def poiseuilleStream (z : PeriodicStrip) : ℝ := -(z.2 ^ 3) / 3
lemma poiseuilleVelocity_def (z : PeriodicStrip) : poiseuilleVelocity z = (z.2 ^ 2, 0) := rfl
lemma poiseuilleVorticity_def (z : PeriodicStrip) : poiseuilleVorticity z = -2 * z.2 := rfl
lemma poiseuilleStream_def (z : PeriodicStrip) : poiseuilleStream z = -(z.2 ^ 3) / 3 := rfl
@[simp, grind =] lemma poiseuilleVelocity_fst (z : PeriodicStrip) :
    (poiseuilleVelocity z).1 = z.2 ^ 2 := rfl
@[simp, grind =] lemma poiseuilleVelocity_snd (z : PeriodicStrip) :
    (poiseuilleVelocity z).2 = 0 := rfl
@[simp, grind =] lemma partialX_poiseuilleVorticity (z : PeriodicStrip) :
    partialX poiseuilleVorticity z = 0 := partialX_of_indep_x (fun y ↦ -2 * y) z
@[simp, grind =] lemma partialX_poiseuilleStream (z : PeriodicStrip) :
    partialX poiseuilleStream z = 0 := partialX_of_indep_x (fun y ↦ -(y ^ 3) / 3) z
@[simp, grind =] lemma partialY_poiseuilleVorticity (z : PeriodicStrip) :
    partialY poiseuilleVorticity z = -2 := by simp [partialY_def, poiseuilleVorticity_def]
@[simp, grind =] lemma perpGrad2D_poiseuilleStream (z : PeriodicStrip) :
    perpGrad2D poiseuilleStream z = poiseuilleVelocity z := by
  ext
  · simp only [perpGrad2D_fst, poiseuilleVelocity_fst, partialY_def, poiseuilleStream_def]
    rw [(((hasDerivAt_pow 3 z.2).fun_neg).div_const 3).deriv]; ring
  · simp [perpGrad2D_snd]
@[simp, grind =] lemma laplacian2D_poiseuilleStream (z : PeriodicStrip) :
    laplacian2D poiseuilleStream z = poiseuilleVorticity z := by
  have hy1 : partialY poiseuilleStream = fun p ↦ -(p.2 ^ 2) := funext fun p ↦ by
    have h := congrArg Prod.fst (perpGrad2D_poiseuilleStream p)
    simp only [perpGrad2D_fst, poiseuilleVelocity_fst] at h; linarith
  rw [laplacian2D_def, show partialX poiseuilleStream = 0 from funext partialX_poiseuilleStream,
    partialX_zero, zero_add, hy1, partialY_def, poiseuilleVorticity_def,
    ((hasDerivAt_pow 2 z.2).fun_neg).deriv]; ring
@[simp, grind =] lemma laplacian2D_poiseuilleVorticity (z : PeriodicStrip) :
    laplacian2D poiseuilleVorticity z = 0 := by
  rw [laplacian2D_def,
    show partialX poiseuilleVorticity = 0 from funext partialX_poiseuilleVorticity,
    show partialY poiseuilleVorticity = fun _ ↦ -2 from funext partialY_poiseuilleVorticity,
    partialX_zero, partialY_const, add_zero]

/-- Stationary Poiseuille flow $(U_P, \Omega_P, \Psi_P)$ solves `\eqref{NSvort}` for all $\nu$. -/
theorem isVorticityStreamSolution_poiseuille (ν : ℝ) :
    IsVorticityStreamSolution ν (fun _ ↦ poiseuilleVorticity) (fun _ ↦ poiseuilleStream)
      (fun _ ↦ poiseuilleVelocity) :=
  ⟨show ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ -2 * q.2.2) by fun_prop,
    show ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ -(q.2.2 ^ 3) / 3) by fun_prop,
    fun _ _ _ ↦ by simp [advect2D_def],
    fun _ _ z ↦ (laplacian2D_poiseuilleStream z).symm,
    fun _ _ z ↦ (perpGrad2D_poiseuilleStream z).symm⟩

/-- Classical solution predicate for the nonlinear Poiseuille system `\eqref{IVP Poiseuille}`. -/
def IsPoiseuillePerturbationSolution (ν : ℝ) (ω ψ : ℝ → PeriodicStrip → ℝ)
    (u : ℝ → PeriodicStrip → ℝ × ℝ) : Prop :=
  ContDiff ℝ 2 (liftTimeStrip ω) ∧ ContDiff ℝ 2 (liftTimeStrip ψ) ∧
    (∀ t ≥ 0, ∀ z, partialT ω t z + z.2 ^ 2 * partialX (ω t) z -
      2 * partialX (ψ t) z - ν * laplacian2D (ω t) z = -advect2D (u t) (ω t) z) ∧
    (∀ t ≥ 0, ∀ z, ω t z = laplacian2D (ψ t) z) ∧ ∀ t ≥ 0, ∀ z, u t z = perpGrad2D (ψ t) z
@[simp, grind =] lemma isPoiseuillePerturbationSolution_iff {ν : ℝ} {ω ψ : ℝ → PeriodicStrip → ℝ}
    {u : ℝ → PeriodicStrip → ℝ × ℝ} : IsPoiseuillePerturbationSolution ν ω ψ u ↔
      ContDiff ℝ 2 (liftTimeStrip ω) ∧ ContDiff ℝ 2 (liftTimeStrip ψ) ∧
        (∀ t ≥ 0, ∀ z, partialT ω t z + z.2 ^ 2 * partialX (ω t) z -
          2 * partialX (ψ t) z - ν * laplacian2D (ω t) z = -advect2D (u t) (ω t) z) ∧
        (∀ t ≥ 0, ∀ z, ω t z = laplacian2D (ψ t) z) ∧
        ∀ t ≥ 0, ∀ z, u t z = perpGrad2D (ψ t) z := Iff.rfl

private lemma poiseuille_perturbation_lhs_eq {ν : ℝ} {ω ψ : ℝ → PeriodicStrip → ℝ}
    {u : ℝ → PeriodicStrip → ℝ × ℝ} (hω : ContDiff ℝ 2 (liftTimeStrip ω)) {t : ℝ}
    (z : PeriodicStrip) (hu : u t z = perpGrad2D (ψ t) z) :
    partialT (fun s p ↦ poiseuilleVorticity p + ω s p) t z +
        advect2D (fun p ↦ poiseuilleVelocity p + u t p)
          (fun p ↦ poiseuilleVorticity p + ω t p) z -
        ν * laplacian2D (fun p ↦ poiseuilleVorticity p + ω t p) z =
      partialT ω t z + z.2 ^ 2 * partialX (ω t) z - 2 * partialX (ψ t) z -
        ν * laplacian2D (ω t) z + advect2D (u t) (ω t) z := by
  have hPV_s : ContDiff ℝ 2 (liftStrip poiseuilleVorticity) :=
    show ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ -2 * p.2) by fun_prop
  have hωt := contDiff_liftTimeStrip_slice hω t
  have hdt : partialT (fun s p ↦ poiseuilleVorticity p + ω s p) t z = partialT ω t z := by
    rw [partialT_def, deriv_fun_add (differentiableAt_const _)
      (diffAt_tSlice (hω.differentiable two_ne_zero) t z), deriv_const, zero_add]; rfl
  rw [hdt, laplacian2D_add hPV_s hωt z, laplacian2D_poiseuilleVorticity, zero_add,
    advect2D_add_right _ (hPV_s.differentiable two_ne_zero) (hωt.differentiable two_ne_zero) z,
    advect2D_add_left]
  simp only [advect2D_def, Prod.fst_add, Prod.snd_add, poiseuilleVelocity_fst,
    poiseuilleVelocity_snd, zero_add, partialX_poiseuilleVorticity,
    partialY_poiseuilleVorticity, hu, perpGrad2D_snd]; ring

/-- Exact bidirectional equivalence between solving `\eqref{NSvort}` around stationary Poiseuille
flow $(\Omega_P + \omega, \Psi_P + \psi, U_P + u)$ and solving `\eqref{IVP Poiseuille}`. -/
theorem isVorticityStreamSolution_add_poiseuille_iff {ν : ℝ} {ω ψ : ℝ → PeriodicStrip → ℝ}
    {u : ℝ → PeriodicStrip → ℝ × ℝ} :
    IsVorticityStreamSolution ν (fun t z ↦ poiseuilleVorticity z + ω t z)
        (fun t z ↦ poiseuilleStream z + ψ t z) (fun t z ↦ poiseuilleVelocity z + u t z) ↔
      IsPoiseuillePerturbationSolution ν ω ψ u := by
  have hPV : ContDiff ℝ 2 (liftTimeStrip (fun _ : ℝ ↦ poiseuilleVorticity)) :=
    show ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ -2 * q.2.2) by fun_prop
  have hPS : ContDiff ℝ 2 (liftTimeStrip (fun _ : ℝ ↦ poiseuilleStream)) :=
    show ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ -(q.2.2 ^ 3) / 3) by fun_prop
  have hPS_s : ContDiff ℝ 2 (liftStrip poiseuilleStream) :=
    show ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ -(p.2 ^ 3) / 3) by fun_prop
  have hω_iff : ContDiff ℝ 2 (liftTimeStrip (fun t z ↦ poiseuilleVorticity z + ω t z)) ↔
      ContDiff ℝ 2 (liftTimeStrip ω) :=
    ⟨fun h ↦ by simpa [liftTimeStrip] using h.sub hPV, fun h ↦ hPV.add h⟩
  have hψ_iff : ContDiff ℝ 2 (liftTimeStrip (fun t z ↦ poiseuilleStream z + ψ t z)) ↔
      ContDiff ℝ 2 (liftTimeStrip ψ) :=
    ⟨fun h ↦ by simpa [liftTimeStrip] using h.sub hPS, fun h ↦ hPS.add h⟩
  have hpg (hψ : ContDiff ℝ 2 (liftTimeStrip ψ)) (t : ℝ) (z : PeriodicStrip) :
      perpGrad2D (fun p ↦ poiseuilleStream p + ψ t p) z =
        poiseuilleVelocity z + perpGrad2D (ψ t) z := by
    rw [perpGrad2D_add (hPS_s.differentiable two_ne_zero)
      ((contDiff_liftTimeStrip_slice hψ t).differentiable two_ne_zero) z,
      perpGrad2D_poiseuilleStream]
  have hlp (hψ : ContDiff ℝ 2 (liftTimeStrip ψ)) (t : ℝ) (z : PeriodicStrip) :
      laplacian2D (fun p ↦ poiseuilleStream p + ψ t p) z =
        poiseuilleVorticity z + laplacian2D (ψ t) z := by
    rw [laplacian2D_add hPS_s (contDiff_liftTimeStrip_slice hψ t) z, laplacian2D_poiseuilleStream]
  constructor
  · rintro ⟨hΩ, hΨ, hvort, hpoiss, hvel⟩
    have hω := hω_iff.mp hΩ; have hψ := hψ_iff.mp hΨ
    have hu : ∀ t ≥ 0, ∀ z, u t z = perpGrad2D (ψ t) z := fun t ht z ↦
      add_left_cancel ((hvel t ht z).trans (hpg hψ t z))
    refine ⟨hω, hψ, fun t ht z ↦ ?_, fun t ht z ↦ add_left_cancel ((hpoiss t ht z).trans
      (hlp hψ t z)), hu⟩
    have hvt := hvort t ht z; dsimp only at hvt
    rw [poiseuille_perturbation_lhs_eq hω z (hu t ht z)] at hvt; linarith
  · rintro ⟨hω, hψ, hpde, hp, hu⟩
    refine ⟨hω_iff.mpr hω, hψ_iff.mpr hψ, fun t ht z ↦ ?_,
      fun t ht z ↦ (hlp hψ t z).symm ▸ congrArg _ (hp t ht z),
      fun t ht z ↦ (hpg hψ t z).symm ▸ congrArg _ (hu t ht z)⟩
    dsimp only; rw [poiseuille_perturbation_lhs_eq hω z (hu t ht z)]; linarith [hpde t ht z]

/-! ### Shear / Non-Shear Mode Decomposition `(467)`–`(469)` -/

/-- Shear-mode vertical velocity vanishes: $(u_s)_2 = \mathbb{P}_0(u_2) = 0$ for $t \ge 0$. -/
theorem IsPoiseuillePerturbationSolution.shear_velocity_snd_eq_zero {ν : ℝ}
    {ω ψ : ℝ → PeriodicStrip → ℝ} {u : ℝ → PeriodicStrip → ℝ × ℝ}
    (h : IsPoiseuillePerturbationSolution ν ω ψ u) {t : ℝ} (ht : 0 ≤ t) (z : PeriodicStrip) :
    (vecProjZero (u t) z).2 = 0 := by
  rw [funext (h.2.2.2.2 t ht), vecProjZero_snd]
  exact projZero_partialX_eq_zero_of_contDiff
    ((contDiff_liftTimeStrip_slice h.2.1 t).of_le (by norm_num)) z

private lemma IsPoiseuillePerturbationSolution.advect_eq {ν : ℝ}
    {ω ψ : ℝ → PeriodicStrip → ℝ} {u : ℝ → PeriodicStrip → ℝ × ℝ}
    (h : IsPoiseuillePerturbationSolution ν ω ψ u) {t : ℝ} (ht : 0 ≤ t) :
    advect2D (u t) (ω t) = fun p ↦
      (vecProjZero (u t) p).1 * partialX (projNonzero (ω t)) p +
        advect2D (vecProjNonzero (u t)) (ω t) p := funext fun p ↦ by
  rw [show advect2D (u t) (ω t) p =
      advect2D (vecProjZero (u t)) (ω t) p + advect2D (vecProjNonzero (u t)) (ω t) p by
    rw [← advect2D_add_left]; simp only [vecProjZero_add_vecProjNonzero],
    advect2D_def (vecProjZero (u t)) (ω t) p, h.shear_velocity_snd_eq_zero ht p,
    zero_mul, add_zero, partialX_projNonzero]

private lemma IsPoiseuillePerturbationSolution.projZero_lhs_eq {ν : ℝ}
    {ω ψ : ℝ → PeriodicStrip → ℝ} {u : ℝ → PeriodicStrip → ℝ × ℝ}
    (h : IsPoiseuillePerturbationSolution ν ω ψ u) {t : ℝ} (ht : 0 ≤ t) (z : PeriodicStrip) :
    partialT (fun s ↦ projZero (ω s)) t z - ν * partialY (partialY (projZero (ω t))) z =
      -projZero (advect2D (u t) (ω t)) z := by
  have hω2 := contDiff_liftTimeStrip_slice h.1 t; have hψ2 := contDiff_liftTimeStrip_slice h.2.1 t
  have hω1 : ContDiff ℝ 1 (liftStrip (ω t)) := hω2.of_le (by norm_num)
  have hωx1 := contDiff_liftStrip_partialX (m := 1) hω2
  have hωy1 := contDiff_liftStrip_partialY (m := 1) hω2
  have hpt_c : ContDiff ℝ 1 (liftTimeStrip (partialT ω)) := by
    rw [show liftTimeStrip (partialT ω) =
        (ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))) ∘ fderiv ℝ (liftTimeStrip ω) from
      funext fun q ↦ by
        have hi : HasDerivAt (fun s : ℝ ↦ (s, q.2)) (1, (0, 0)) q.1 :=
          (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
        exact ((h.1.differentiable two_ne_zero q).hasFDerivAt.comp_hasDerivAt q.1 hi).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))).contDiff.comp
      (h.1.fderiv_right (m := 1) (by norm_num))
  have ct : Continuous (liftStrip (partialT ω t)) :=
    (contDiff_liftTimeStrip_slice hpt_c t).continuous
  have cx : Continuous (liftStrip (fun p ↦ p.2 ^ 2 * partialX (ω t) p)) :=
    (continuous_snd.pow 2).fun_mul hωx1.continuous
  have cp : Continuous (liftStrip (fun p ↦ 2 * partialX (ψ t) p)) :=
    continuous_const.fun_mul (contDiff_liftStrip_partialX (m := 1) hψ2).continuous
  have cxx := (contDiff_liftStrip_partialX (m := 0) hωx1).continuous
  have cyy := (contDiff_liftStrip_partialY (m := 0) hωy1).continuous
  have cl : Continuous (liftStrip (fun p ↦ ν * laplacian2D (ω t) p)) :=
    continuous_const.fun_mul (cxx.fun_add cyy)
  have hlhs := congrArg (fun g ↦ projZero g z) (funext (h.2.2.1 t ht))
  rw [projZero_sub_of_cont ((ct.fun_add cx).fun_sub cp) cl,
    projZero_sub_of_cont (ct.fun_add cx) cp, projZero_add_of_cont ct cx,
    projZero_mul_of_indep_x (fun y ↦ y ^ 2), projZero_partialX_eq_zero_of_contDiff hω1 z, mul_zero,
    add_zero, projZero_const_mul,
    projZero_partialX_eq_zero_of_contDiff (hψ2.of_le (by norm_num)) z, mul_zero,
    sub_zero, projZero_const_mul, projZero_neg] at hlhs
  rw [partialT_projZero (h.1.of_le (by norm_num)) t z,
    show partialY (projZero (ω t)) = projZero (partialY (ω t)) from funext (partialY_projZero hω1),
    partialY_projZero hωy1, ← zero_add (projZero (partialY (partialY (ω t))) z),
    ← projZero_partialX_eq_zero_of_contDiff hωx1 z, ← projZero_add_of_cont cxx cyy]; exact hlhs

/-- Shear-mode vorticity heat equation `(467)` for `\eqref{IVP Poiseuille}`. -/
theorem IsPoiseuillePerturbationSolution.shear_vorticity_eq {ν : ℝ}
    {ω ψ : ℝ → PeriodicStrip → ℝ} {u : ℝ → PeriodicStrip → ℝ × ℝ}
    (h : IsPoiseuillePerturbationSolution ν ω ψ u) {t : ℝ} (ht : 0 ≤ t) (z : PeriodicStrip) :
    partialT (fun s ↦ projZero (ω s)) t z - ν * partialY (partialY (projZero (ω t))) z =
      -projZero (advect2D (vecProjNonzero (u t)) (projNonzero (ω t))) z := by
  rw [h.projZero_lhs_eq ht z, neg_inj]
  have hω2 := contDiff_liftTimeStrip_slice h.1 t; have hψ2 := contDiff_liftTimeStrip_slice h.2.1 t
  have hω0_c : ContDiff ℝ 2 (liftStrip (projZero (ω t))) :=
    (contDiff_shearProfile (n := (2 : ℕ)) hω2).comp contDiff_snd
  have hωn_c : ContDiff ℝ 2 (liftStrip (projNonzero (ω t))) := hω2.sub hω0_c
  have hus_decomp : advect2D (u t) (ω t) = fun p ↦
      (vecProjZero (u t) p).1 * partialX (projNonzero (ω t)) p +
        (vecProjNonzero (u t) p).2 * partialY (projZero (ω t)) p +
        advect2D (vecProjNonzero (u t)) (projNonzero (ω t)) p := funext fun p ↦ by
    rw [congrFun (h.advect_eq ht) p, show advect2D (vecProjNonzero (u t)) (ω t) p =
        advect2D (vecProjNonzero (u t)) (projZero (ω t)) p +
          advect2D (vecProjNonzero (u t)) (projNonzero (ω t)) p by
      rw [← advect2D_add_right _ (hω0_c.differentiable two_ne_zero)
        (hωn_c.differentiable two_ne_zero) p]; simp only [projZero_add_projNonzero],
      advect2D_def (vecProjNonzero (u t)) (projZero (ω t)) p, partialX_projZero_eq_zero,
      mul_zero, zero_add]; ring
  have hu1_c : ContDiff ℝ 1 (liftStrip (fun p ↦ (u t p).1)) := by
    rw [funext (h.2.2.2.2 t ht)]; exact (contDiff_liftStrip_partialY (m := 1) hψ2).neg
  have hu2_c : ContDiff ℝ 1 (liftStrip (fun p ↦ (u t p).2)) := by
    rw [funext (h.2.2.2.2 t ht)]; exact contDiff_liftStrip_partialX (m := 1) hψ2
  have cu1s : Continuous (liftStrip (fun p ↦ (vecProjZero (u t) p).1)) :=
    ((contDiff_shearProfile (n := (1 : ℕ)) hu1_c).comp contDiff_snd).continuous
  have cu2n : Continuous (liftStrip (fun p ↦ (vecProjNonzero (u t) p).2)) :=
    hu2_c.continuous.fun_sub
      ((contDiff_shearProfile (n := (1 : ℕ)) hu2_c).comp contDiff_snd).continuous
  have cωnx := (contDiff_liftStrip_partialX (m := 1) hωn_c).continuous
  have cA := cu1s.fun_mul cωnx
  have cB := cu2n.fun_mul (contDiff_liftStrip_partialY (m := 1) hω0_c).continuous
  have cC := ((hu1_c.continuous.fun_sub cu1s).fun_mul cωnx).fun_add
    (cu2n.fun_mul (contDiff_liftStrip_partialY (m := 1) hωn_c).continuous)
  have hA0 : projZero (fun p ↦ (vecProjZero (u t) p).1 * partialX (projNonzero (ω t)) p) z = 0 := by
    rw [show (fun p ↦ (vecProjZero (u t) p).1 * partialX (projNonzero (ω t)) p) =
        fun p ↦ shearProfile (fun q ↦ (u t q).1) p.2 * partialX (ω t) p from
      funext fun p ↦ by rw [vecProjZero_fst, shearProfile_def, projZero_def, partialX_projNonzero],
      projZero_mul_of_indep_x,
      projZero_partialX_eq_zero_of_contDiff (hω2.of_le (by norm_num)) z, mul_zero]
  have hB0 : projZero (fun p ↦ (vecProjNonzero (u t) p).2 * partialY (projZero (ω t)) p) z = 0 := by
    rw [show (fun p ↦ (vecProjNonzero (u t) p).2 * partialY (projZero (ω t)) p) =
        fun p ↦ deriv (shearProfile (ω t)) p.2 * projNonzero (fun q ↦ (u t q).2) p from
      funext fun p ↦ by rw [vecProjNonzero_snd, mul_comm]; rfl, projZero_mul_of_indep_x,
      projZero_projNonzero (integrable_torus2Pi_of_continuous (cont_xSlice hu2_c.continuous z.2)),
      mul_zero]
  rw [hus_decomp, projZero_add_of_cont (cA.fun_add cB) cC, projZero_add_of_cont cA cB,
    hA0, hB0, add_zero, zero_add]

/-- Non-shear-mode vorticity transport equation `(468)` for `\eqref{IVP Poiseuille}`. -/
theorem IsPoiseuillePerturbationSolution.nonShear_vorticity_eq {ν : ℝ}
    {ω ψ : ℝ → PeriodicStrip → ℝ} {u : ℝ → PeriodicStrip → ℝ × ℝ}
    (h : IsPoiseuillePerturbationSolution ν ω ψ u) {t : ℝ} (ht : 0 ≤ t) (z : PeriodicStrip) :
    partialT (fun s ↦ projNonzero (ω s)) t z + z.2 ^ 2 * partialX (projNonzero (ω t)) z -
        2 * partialX (projNonzero (ψ t)) z - ν * laplacian2D (projNonzero (ω t)) z =
      -projNonzero (fun p ↦ (vecProjZero (u t) p).1 * partialX (projNonzero (ω t)) p +
        advect2D (vecProjNonzero (u t)) (ω t) p) z := by
  have hω0_t : ContDiff ℝ 2 (liftTimeStrip (fun s ↦ projZero (ω s))) := by
    have hint := (h.1.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk
      contDiff_fst.snd))).parametric_intervalIntegral (n := (2 : ℕ)) (a := (0 : ℝ))
      (b := 2 * Real.pi) (μ := volume)
    rw [show liftTimeStrip (fun s ↦ projZero (ω s)) = fun q : ℝ × (ℝ × ℝ) ↦ (2 * Real.pi)⁻¹ *
        ∫ x in (0 : ℝ)..(2 * Real.pi), ω q.1 ((x : Torus2Pi), q.2.2) from
      funext fun q ↦ by rw [liftTimeStrip, projZero_def, integral_torus2Pi_eq_intervalIntegral]]
    exact contDiff_const.mul (hint.comp (contDiff_fst.prodMk contDiff_snd.snd))
  have hdt : partialT (fun s ↦ projNonzero (ω s)) t z =
      partialT ω t z - partialT (fun s ↦ projZero (ω s)) t z :=
    deriv_fun_sub (diffAt_tSlice (h.1.differentiable two_ne_zero) t z)
      (diffAt_tSlice (hω0_t.differentiable two_ne_zero) t z)
  have hlap : laplacian2D (projNonzero (ω t)) z =
      laplacian2D (ω t) z - partialY (partialY (projZero (ω t))) z := by
    rw [show projNonzero (ω t) = fun p ↦ ω t p - projZero (ω t) p from rfl,
      laplacian2D_sub (contDiff_liftTimeStrip_slice h.1 t) (contDiff_liftTimeStrip_slice hω0_t t) z,
      laplacian2D_def (projZero (ω t)) z,
      show partialX (projZero (ω t)) = 0 from funext (partialX_projZero_eq_zero (ω t)),
      partialX_zero, zero_add]
  rw [hdt, partialX_projNonzero, partialX_projNonzero, hlap, ← h.advect_eq ht, projNonzero_def]
  linarith [h.2.2.1 t ht z, h.projZero_lhs_eq ht z]

/-- Pointwise linearized Poiseuille operator `\eqref{linear operator}`
$\mathcal{L}_\nu(\omega, \psi) = -y^2 \partial_x \omega + 2 \partial_x \psi + \nu \Delta \omega$. -/
def poiseuilleLinearOp (ν : ℝ) (ω ψ : PeriodicStrip → ℝ) (z : PeriodicStrip) : ℝ :=
  -z.2 ^ 2 * partialX ω z + 2 * partialX ψ z + ν * laplacian2D ω z
lemma poiseuilleLinearOp_def (ν : ℝ) (ω ψ : PeriodicStrip → ℝ) (z : PeriodicStrip) :
    poiseuilleLinearOp ν ω ψ z =
      -z.2 ^ 2 * partialX ω z + 2 * partialX ψ z + ν * laplacian2D ω z := rfl

/-- Classical solution predicate for the linearized Poiseuille IVP `\eqref{IVP linearized}`. -/
def IsLinearizedPoiseuilleSolution (ν : ℝ) (ω ψ : ℝ → PeriodicStrip → ℝ)
    (g : PeriodicStrip → ℝ) : Prop :=
  ContDiff ℝ 2 (liftTimeStrip ω) ∧ ContDiff ℝ 2 (liftTimeStrip ψ) ∧
    (∀ t ≥ 0, ∀ z, partialT ω t z + z.2 ^ 2 * partialX (ω t) z -
      2 * partialX (ψ t) z - ν * laplacian2D (ω t) z = 0) ∧
    (∀ t ≥ 0, ∀ z, laplacian2D (ψ t) z = ω t z) ∧ ω 0 = g
@[simp, grind =] lemma isLinearizedPoiseuilleSolution_iff {ν : ℝ} {ω ψ : ℝ → PeriodicStrip → ℝ}
    {g : PeriodicStrip → ℝ} : IsLinearizedPoiseuilleSolution ν ω ψ g ↔
      ContDiff ℝ 2 (liftTimeStrip ω) ∧ ContDiff ℝ 2 (liftTimeStrip ψ) ∧
        (∀ t ≥ 0, ∀ z, partialT ω t z + z.2 ^ 2 * partialX (ω t) z -
          2 * partialX (ψ t) z - ν * laplacian2D (ω t) z = 0) ∧
        (∀ t ≥ 0, ∀ z, laplacian2D (ψ t) z = ω t z) ∧ ω 0 = g := Iff.rfl

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

/-- Non-zero exact solutions of `IsLinearizedPoiseuilleSolution` and
`IsPoiseuillePerturbationSolution`. -/
theorem exists_nontrivial_poiseuilleSolutions (ν : ℝ) :
    (∃ ω ψ g, g ≠ 0 ∧ IsLinearizedPoiseuilleSolution ν ω ψ g) ∧
      ∃ ω ψ u, ω ≠ 0 ∧ IsPoiseuillePerturbationSolution ν ω ψ u := by
  let ψ₀ : PeriodicStrip → ℝ := fun z ↦ z.2 ^ 2 / 2
  have hx : partialX ψ₀ = 0 := funext (partialX_of_indep_x (fun y ↦ y ^ 2 / 2))
  have hy : partialY ψ₀ = Prod.snd := funext fun z ↦ by
    rw [partialY_def, ((hasDerivAt_pow 2 z.2).div_const 2).deriv]; ring
  have hlap : ∀ z : PeriodicStrip, laplacian2D ψ₀ z = 1 := fun z ↦ by
    rw [laplacian2D_def, hx, partialX_zero, zero_add, hy, partialY_snd]
  have hψc : ContDiff ℝ 2 (liftTimeStrip (fun _ : ℝ ↦ ψ₀)) :=
    show ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2 ^ 2 / 2) by fun_prop
  have hne : (fun _ : PeriodicStrip ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 (0, 0); norm_num at this
  refine ⟨⟨fun _ _ ↦ 1, fun _ ↦ ψ₀, fun _ ↦ 1, hne,
    contDiff_const, hψc, fun _ _ _ ↦ by simp [hx], fun _ _ z ↦ hlap z, rfl⟩,
    ⟨fun _ _ ↦ 1, fun _ ↦ ψ₀, fun _ z ↦ (-z.2, 0), fun h0 ↦ hne (congrFun h0 0),
      contDiff_const, hψc, fun _ _ _ ↦ by simp [advect2D_def, hx],
      fun _ _ z ↦ (hlap z).symm, fun _ _ z ↦ by ext <;> simp [hy, hx]⟩⟩

/-- Non-trivial Couette solution $U(t, x, y) = (y, 0)$, $P = 0$ of `IsNavierStokes2DSolution`. -/
theorem exists_nontrivial_navierStokes2DSolution (ν : ℝ) :
    ∃ (U : ℝ → PeriodicStrip → ℝ × ℝ) (P : ℝ → PeriodicStrip → ℝ),
      U ≠ 0 ∧ IsNavierStokes2DSolution ν U P := by
  have hx : partialX Prod.snd = 0 := funext (partialX_of_indep_x id)
  have hy : partialY Prod.snd = fun _ ↦ (1 : ℝ) := funext partialY_snd
  have hl : ∀ z : PeriodicStrip, laplacian2D Prod.snd z = 0 := fun z ↦ by
    rw [laplacian2D_def, hx, hy, partialX_zero, partialY_const, add_zero]
  refine ⟨fun _ z ↦ (z.2, 0), 0,
    fun h0 ↦ by simpa using congrArg Prod.fst (congrFun (congrFun h0 0) (0, 1)),
    by fun_prop, contDiff_const, fun _ _ z ↦ ?_, fun _ _ _ ↦ by simp [div2D_def, hx]⟩
  ext <;> simp [vecPartialT_def, advect2D_def, hx, hl]

/-- Negative witness showing all four governing PDE predicates are non-tautological. -/
theorem not_governingPDEs_trivial (ν : ℝ) :
    ¬ IsNavierStokes2DSolution ν (fun _ z ↦ (0, z.2)) 0 ∧
      ¬ IsVorticityStreamSolution ν (fun _ _ ↦ 1) 0 0 ∧
      ¬ IsPoiseuillePerturbationSolution ν (fun _ _ ↦ 1) 0 0 ∧
      ¬ IsLinearizedPoiseuilleSolution ν (fun _ _ ↦ 1) 0 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hd := h.2.2.2 0 le_rfl (0, 0); simp [div2D_def] at hd
  · have hp := h.2.2.2.1 0 le_rfl (0, 0); simp at hp
  · have hp := h.2.2.2.1 0 le_rfl (0, 0); simp at hp
  · have hi := congrFun h.2.2.2.2 (0, 0); norm_num at hi

end Papers.arxiv_2108_11602
