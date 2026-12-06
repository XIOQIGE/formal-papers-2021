module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "Some
   geometric properties of nonparametric $\mu$-surfaces in $\mathbb{R}^3$", arXiv:2102.08714,
   https://arxiv.org/abs/2102.08714. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_08714.ClosedForm
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import PaperLib.Geometry.MeanCurvatureBernstein.TranslationSurface
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Conjugate Surfaces, Theorem `\ref{main}`, and Theorem `\ref{dhs}`

Formalizes the Poincaré primitive constructions and the main characterization theorems of Section 1
(Theorem `\ref{main}` and Theorem `\ref{dhs}`) of Bildhauer–Fuchs (`arXiv:2102.08714`):

- Existence of primitives for closed planar $1$-forms both on convex open domains
  $\Omega \subseteq \mathbb{R}^2$ (via `Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`)
  and on simply connected open domains $\Omega \subseteq \mathbb{R}^2$ (via
  `TauCeti.exists_mextDeriv_eq_of_simplyConnectedSpace`), together with pointwise exterior
  derivative equivalences (`extDeriv_alphaForm_eq_zero_iff`, `extDeriv_betaForm_eq_zero_iff`,
  `extDeriv_gammaForm_eq_zero_iff`, `extDeriv_forms_eq_zero_of_isMuSurfaceOn`).
- `IsConjugateSurface`: the conjugate surface relation $-\mathrm{d}X^* = \hat{N} \wedge \mathrm{d}X$
  (`\eqref{main 7}`, `\eqref{intro 3}`) for $X^* = (a, b, c)$, together with its differential-form
  characterizations `isConjugateSurface_iff_neg_fderiv_eq_forms` and
  `isConjugateSurface_iff_neg_fderiv_eq_muCrossForm`.
- `isMuSurfaceOn_iff_exists_conjSurface` (Theorem `\ref{main}`),
  `dierkes_hildebrandt_sauvigny_minimal_iff` and
  `isConjugateSurface_gMin_iff_cross_graphUpwardNormal` (Theorem `\ref{dhs}`),
  `exists_conjSurface_of_convex` (unconditional existence of $C^2$ conjugate surfaces on convex
  open domains for every $g : \mathrm{MuEnergyDensity}$), and concrete non-degenerate witnesses
  `exists_conjSurface_scherk` and `exists_conjSurface_gMu_nonflat`.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ContDiff Gradient Manifold Matrix Topology

namespace Papers.arxiv_2102_08714

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Poincaré primitives on convex and simply connected open planar domains -/

/-- On a convex open set `Ω ⊆ ℝ²`, any everywhere-differentiable planar `1`-form `P dx + Q dy`
with `∂_y P = ∂_x Q` admits a primitive `f : ℝ² → ℝ` with `∂_x f = P` and `∂_y f = Q` on `Ω`. -/
theorem exists_primitive_of_convex {Ω : Set ℝ²} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    {P Q : ℝ² → ℝ} (hP : DifferentiableOn ℝ P Ω) (hQ : DifferentiableOn ℝ Q Ω)
    (hcurl : ∀ x ∈ Ω, MinimalSurface.partialY P x = MinimalSurface.partialX Q x) :
    ∃ f : ℝ² → ℝ, ∀ x ∈ Ω,
      HasFDerivAt f
        (P x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          Q x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  let form : ℝ² → ℝ² →L[ℝ] ℝ := fun x ↦
    P x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      Q x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hform_diff : DifferentiableOn ℝ form Ω := fun x hx ↦
    ((hP x hx).smul_const _).add ((hQ x hx).smul_const _)
  refine hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hΩ hform_diff fun a ha v w ↦ ?_
  have hPa : DifferentiableAt ℝ P a := (hP a ha).differentiableAt (hΩ.mem_nhds ha)
  have hQa : DifferentiableAt ℝ Q a := (hQ a ha).differentiableAt (hΩ.mem_nhds ha)
  have hfd : fderiv ℝ form a =
      (fderiv ℝ P a).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (fderiv ℝ Q a).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
    ((hPa.hasFDerivAt.smul_const _).add (hQa.hasFDerivAt.smul_const _)).fderiv
  rw [hfd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
  rw [MinimalSurface.fderiv_apply_eq_partials P a v, MinimalSurface.fderiv_apply_eq_partials Q a v,
    MinimalSurface.fderiv_apply_eq_partials P a w, MinimalSurface.fderiv_apply_eq_partials Q a w,
    hcurl a ha]
  ring

/-- Evaluation of `extDeriv (oneForm2D P Q)` on the standard basis pair `(e₁, e₂)` equals
`∂_x Q - ∂_y P`. -/
theorem extDeriv_oneForm2D_basis {P Q : ℝ² → ℝ} {x : ℝ²}
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x) :
    extDeriv (oneForm2D P Q) x
        ![EuclideanSpace.single (0 : Fin 2) 1, EuclideanSpace.single (1 : Fin 2) 1] =
      MinimalSurface.partialX Q x - MinimalSurface.partialY P x := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := ℝ²) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
  have hform : DifferentiableAt ℝ (oneForm2D P Q) x := by
    have h1 : DifferentiableAt ℝ (fun y ↦
        P y • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          Q y • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
      (hP.smul_const _).add (hQ.smul_const _)
    exact L.differentiableAt.comp x h1
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hform]
  have hf1 : (fun y ↦ oneForm2D P Q y fun _ ↦ EuclideanSpace.single (1 : Fin 2) 1) = Q := by
    ext y
    change oneForm2D P Q y ![EuclideanSpace.single (1 : Fin 2) 1] = Q y
    simp
  have hf2 : (fun y ↦ oneForm2D P Q y fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1) = P := by
    ext y
    change oneForm2D P Q y ![EuclideanSpace.single (0 : Fin 2) 1] = P y
    simp
  rw [hf1, hf2, ← MinimalSurface.partialX_def, ← MinimalSurface.partialY_def]

/-- Vanishing of `extDeriv (oneForm2D P Q) x` is equivalent to `∂_x Q x = ∂_y P x`. -/
theorem extDeriv_oneForm2D_eq_zero_iff {P Q : ℝ² → ℝ} {x : ℝ²}
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x) :
    extDeriv (oneForm2D P Q) x = 0 ↔
      MinimalSurface.partialX Q x = MinimalSurface.partialY P x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun A : ℝ² [⋀^Fin 2]→L[ℝ] ℝ ↦
        A ![EuclideanSpace.single (0 : Fin 2) 1, EuclideanSpace.single (1 : Fin 2) 1]) h
    rw [extDeriv_oneForm2D_basis hP hQ] at h0
    change MinimalSurface.partialX Q x - MinimalSurface.partialY P x = 0 at h0
    linarith
  · ext v
    change extDeriv (oneForm2D P Q) x v = 0
    let e₀ : ℝ² := EuclideanSpace.single (0 : Fin 2) 1
    let e₁ : ℝ² := EuclideanSpace.single (1 : Fin 2) 1
    let A := extDeriv (oneForm2D P Q) x
    have hv0_eq : v 0 = v 0 0 • e₀ + v 0 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    have hv1_eq : v 1 = v 1 0 • e₀ + v 1 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    have hself0 : A ![e₀, e₀] = 0 :=
      A.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    have hself1 : A ![e₁, e₁] = 0 :=
      A.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    have hbasis : A ![e₀, e₁] = 0 := by
      change extDeriv (oneForm2D P Q) x ![e₀, e₁] = 0
      rw [extDeriv_oneForm2D_basis hP hQ, h, sub_self]
    have hswap : A ![e₁, e₀] = 0 := by
      have hs := A.map_swap ![e₀, e₁] (i := 0) (j := 1) (by decide)
      change A (![e₀, e₁] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = -A ![e₀, e₁] at hs
      have heq : (![e₀, e₁] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![e₁, e₀] := by
        ext i; fin_cases i <;> rfl
      rw [heq, hbasis, neg_zero] at hs
      exact hs
    have hrow : ∀ u : ℝ², A (Function.update v 0 u) =
        u 0 * A ![e₀, v 1] + u 1 * A ![e₁, v 1] := by
      intro u
      have hu : u = u 0 • e₀ + u 1 • e₁ := by
        ext i; fin_cases i <;> simp [e₀, e₁]
      conv_lhs => rw [hu]
      rw [A.map_update_add, A.map_update_smul, A.map_update_smul, smul_eq_mul, smul_eq_mul]
      have h0 : Function.update v 0 e₀ = ![e₀, v 1] := by ext i; fin_cases i <;> rfl
      have h1 : Function.update v 0 e₁ = ![e₁, v 1] := by ext i; fin_cases i <;> rfl
      rw [h0, h1]
    have hcol : ∀ a : ℝ², A ![a, v 1] = v 1 0 * A ![a, e₀] + v 1 1 * A ![a, e₁] := by
      intro a
      have heq0 : Function.update ![a, v 1] 1 (v 1 0 • e₀ + v 1 1 • e₁) = ![a, v 1] := by
        funext i
        fin_cases i
        · rfl
        · exact hv1_eq.symm
      rw [← heq0, A.map_update_add, A.map_update_smul, A.map_update_smul, smul_eq_mul, smul_eq_mul]
      have h0 : Function.update ![a, v 1] 1 e₀ = ![a, e₀] := by ext i; fin_cases i <;> rfl
      have h1 : Function.update ![a, v 1] 1 e₁ = ![a, e₁] := by ext i; fin_cases i <;> rfl
      rw [h0, h1]
    have hv_upd : Function.update v 0 (v 0) = v := Function.update_eq_self 0 v
    change A v = 0
    rw [← hv_upd, hrow (v 0), hcol e₀, hcol e₁, hself0, hbasis, hswap, hself1]
    ring

/-- Pointwise closedness criterion `dα = 0 ↔ -u_x · div { Ξ(|∇u|) ∇u } = 0` (`\eqref{pm 4}`,
`\eqref{pm 14}`). -/
theorem extDeriv_alphaForm_eq_zero_iff {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) :
    extDeriv (alphaForm g u) x = 0 ↔ -MinimalSurface.partialX u x * muSurfaceOp g u x = 0 := by
  obtain ⟨_, _, hax, hay⟩ := differentiableAt_alpha_beta_coeffs hg hg'0 hu
  rw [alphaForm, extDeriv_oneForm2D_eq_zero_iff hax hay]
  have hcurl := partialY_alphaCoeffX_sub_partialX_alphaCoeffY hg hg'0 hu
  constructor <;> intro h <;> linarith

/-- Pointwise closedness criterion `dβ = 0 ↔ -u_y · div { Ξ(|∇u|) ∇u } = 0` (`\eqref{pm 8}`,
`\eqref{pm 11}`). -/
theorem extDeriv_betaForm_eq_zero_iff {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) :
    extDeriv (betaForm g u) x = 0 ↔ -MinimalSurface.partialY u x * muSurfaceOp g u x = 0 := by
  obtain ⟨hbx, hby, _, _⟩ := differentiableAt_alpha_beta_coeffs hg hg'0 hu
  rw [betaForm, extDeriv_oneForm2D_eq_zero_iff hbx hby]
  have hcurl := partialY_betaCoeffX_sub_partialX_betaCoeffY hg hg'0 hu
  constructor <;> intro h <;> linarith

/-- Pointwise closedness criterion `dγ = 0 ↔ div { Ξ(|∇u|) ∇u } = 0` (`\eqref{pm 6}`,
`\eqref{pm 7}`). -/
theorem extDeriv_gammaForm_eq_zero_iff {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) {u : ℝ² → ℝ} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) {x : ℝ²} (hx : x ∈ Ω) :
    extDeriv (gammaForm g u) x = 0 ↔ muSurfaceOp g u x = 0 := by
  obtain ⟨_, _, _, _, hgx, hgy⟩ := contDiffOn_one_muCrossForm_coeffs hg hg'0 hΩ hu
  have hP : DifferentiableAt ℝ (fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialY u y) x :=
    ((hgy x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hQ : DifferentiableAt ℝ (fun y ↦ -asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) x := by
    have heq : (fun y ↦ -asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) =
        -(fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) :=
      funext fun _ ↦ neg_mul _ _
    rw [heq]
    exact (((hgx x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).neg
  rw [gammaForm, extDeriv_oneForm2D_eq_zero_iff hP hQ]
  have hcurl := partialY_gammaX_sub_partialX_gammaY g u x
  constructor <;> intro h <;> linarith

/-- Closedness `\eqref{pm 7}`, `\eqref{pm 11}`, `\eqref{pm 14}`: for any `μ`-surface `u` on `Ω`,
all three component `1`-forms `α, β, γ` of `N̂ ∧ dX` have vanishing exterior derivative on `Ω`. -/
theorem extDeriv_forms_eq_zero_of_isMuSurfaceOn {g : MuEnergyDensity} {u : ℝ² → ℝ}
    {Ω : Set ℝ²} (hu : IsMuSurfaceOn g u Ω) {x : ℝ²} (hx : x ∈ Ω) :
    extDeriv (alphaForm g u) x = 0 ∧ extDeriv (betaForm g u) x = 0 ∧
      extDeriv (gammaForm g u) x = 0 := by
  have hcx := hu.contDiffOn.contDiffAt (hu.isOpen_domain.mem_nhds hx)
  have hpde := hu.mu_pde x hx
  refine ⟨?_, ?_, ?_⟩
  · exact (extDeriv_alphaForm_eq_zero_iff g.contDiffOn g.firstDeriv_zero hcx).mpr (by simp [hpde])
  · exact (extDeriv_betaForm_eq_zero_iff g.contDiffOn g.firstDeriv_zero hcx).mpr (by simp [hpde])
  · exact (extDeriv_gammaForm_eq_zero_iff g.contDiffOn g.firstDeriv_zero hu.isOpen_domain
      hu.contDiffOn hx).mpr hpde

/-- On a simply connected open domain `Ω ⊆ ℝ²`, every `C¹` closed `1`-form `P dx + Q dy`
admits a `C²` primitive `f : ℝ² → ℝ` with `∂_x f = P` and `∂_y f = Q` on `Ω` (via
`TauCeti.exists_mextDeriv_eq_of_simplyConnectedSpace`). -/
theorem exists_primitive_of_simplyConnected {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hΩ_sc : IsSimplyConnected Ω) {P Q : ℝ² → ℝ} (hP : ContDiffOn ℝ 1 P Ω)
    (hQ : ContDiffOn ℝ 1 Q Ω)
    (hcurl : ∀ x ∈ Ω, MinimalSurface.partialY P x = MinimalSurface.partialX Q x) :
    ∃ f : ℝ² → ℝ, ContDiffOn ℝ 2 f Ω ∧ ∀ x ∈ Ω,
      MinimalSurface.partialX f x = P x ∧ MinimalSurface.partialY f x = Q x := by
  classical
  let U : Opens ℝ² := ⟨Ω, hΩ⟩
  have : SimplyConnectedSpace U := hΩ_sc.simplyConnectedSpace
  let form : TauCeti.RoughForm 𝓘(ℝ, ℝ²) ℝ² ℝ 1 := oneForm2D P Q
  let formU : TauCeti.RoughForm 𝓘(ℝ, ℝ²) U ℝ 1 :=
    TauCeti.mpullback 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) (Subtype.val : U → ℝ²) form
  have hform_cd : ContDiffOn ℝ 1 (oneForm2D P Q) Ω := by
    let L := (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := ℝ²) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
    exact L.contDiff.comp_contDiffOn ((hP.smul contDiffOn_const).add (hQ.smul contDiffOn_const))
  have hform_sec : ∀ x : U, ContMDiffAt 𝓘(ℝ, ℝ²)
      (𝓘(ℝ, ℝ²).prod 𝓘(ℝ, ℝ² [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y : ℝ² ↦ Bundle.TotalSpace.mk' (ℝ² [⋀^Fin 1]→L[ℝ] ℝ) y (form y)) x.1 := by
    intro x
    rw [Bundle.contMDiffAt_section_iff x.1]
    have htriv : (fun y : ℝ² ↦ (trivializationAt (ℝ² [⋀^Fin 1]→L[ℝ] ℝ)
        (fun z ↦ TangentSpace 𝓘(ℝ, ℝ²) z [⋀^Fin 1]→L[ℝ] Bundle.Trivial ℝ² ℝ z) x.1
        ⟨y, form y⟩).2) = oneForm2D P Q := by
      funext y
      ext v
      simp [_root_.FiberBundle.trivializationAt_continuousAlternatingMap_apply,
        ContinuousAlternatingMap.inCoordinates, form]
      rfl
    rw [htriv]
    exact ((hform_cd x.1 x.2).contDiffAt (hΩ.mem_nhds x.2)).contMDiffAt
  have hformU_smooth : TauCeti.IsSmoothForm 𝓘(ℝ, ℝ²) 1 formU := by
    rw [TauCeti.isSmoothForm_def]
    intro x
    exact (hform_sec x).mpullback_form (contMDiff_subtype_val x) le_rfl
  have hformU_closed : TauCeti.mextDeriv formU = 0 := by
    funext x
    rw [← TauCeti.mpullback_mextDeriv_at (contMDiff_subtype_val x) (hform_sec x)]
    have hflat : TauCeti.mextDeriv form x.1 = 0 := by
      rw [TauCeti.mextDeriv_eq_extDeriv]
      have hPx : DifferentiableAt ℝ P x.1 :=
        ((hP x.1 x.2).contDiffAt (hΩ.mem_nhds x.2)).differentiableAt one_ne_zero
      have hQx : DifferentiableAt ℝ Q x.1 :=
        ((hQ x.1 x.2).contDiffAt (hΩ.mem_nhds x.2)).differentiableAt one_ne_zero
      exact (extDeriv_oneForm2D_eq_zero_iff hPx hQx).mpr (hcurl x.1 x.2).symm
    exact TauCeti.mpullback_apply_eq_zero hflat
  obtain ⟨ψ, hψ_smooth, hdψ⟩ :=
    TauCeti.exists_mextDeriv_eq_of_simplyConnectedSpace le_rfl hformU_smooth hformU_closed
  let g : U → ℝ := fun y ↦ ψ y 0
  have hψ_eq : ψ = TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ²) g := ψ.eq_ofFunction
  have hg_cmd : ContMDiff 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) 1 g := by
    rw [← TauCeti.isSmoothForm_ofFunction_iff, ← hψ_eq]
    exact hψ_smooth
  let f : ℝ² → ℝ := Function.extend Subtype.val g 0
  have hf_val : ∀ y : U, f y.1 = g y := fun y ↦ Subtype.val_injective.extend_apply g 0 y
  have hf_fderiv : ∀ z ∈ Ω, HasFDerivAt f
      (P z • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        Q z • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z := by
    intro z hz
    let x : U := ⟨z, hz⟩
    have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) g x :=
      (hg_cmd x).mdifferentiableAt one_ne_zero
    have hext_x : (extChartAt 𝓘(ℝ, ℝ²) x) x = z := rfl
    have hext_symm : ∀ w (hw : w ∈ Ω), (extChartAt 𝓘(ℝ, ℝ²) x).symm w = ⟨w, hw⟩ := fun w hw ↦ by
      change (U.isOpen.isOpenEmbedding_subtypeVal (X := ℝ²)).toOpenPartialHomeomorph.symm w =
        ⟨w, hw⟩
      apply Subtype.ext
      exact (U.isOpen.isOpenEmbedding_subtypeVal (X := ℝ²)).toOpenPartialHomeomorph.right_inv
        (by simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
          Subtype.range_coe_subtype]; exact hw)
    have hg_chart_diff : DifferentiableAt ℝ (g ∘ (extChartAt 𝓘(ℝ, ℝ²) x).symm) z := by
      have h1 : DifferentiableWithinAt ℝ
          (writtenInExtChartAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) x g) (range 𝓘(ℝ, ℝ²)) (extChartAt 𝓘(ℝ, ℝ²) x x) :=
        hg_md.differentiableWithinAt_writtenInExtChartAt
      rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ, hext_x] at h1
      exact h1
    have hf_loc : f =ᶠ[𝓝 z] g ∘ (extChartAt 𝓘(ℝ, ℝ²) x).symm := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      change f w = g ((extChartAt 𝓘(ℝ, ℝ²) x).symm w)
      rw [hext_symm w hw]
      exact hf_val ⟨w, hw⟩
    have hval_mfderiv : mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) (Subtype.val : U → ℝ²) x =
        ContinuousLinearMap.id ℝ ℝ² := by
      have hcomp : writtenInExtChartAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) x (Subtype.val : U → ℝ²) =ᶠ[𝓝 z] id := by
        filter_upwards [hΩ.mem_nhds hz] with w hw
        change ((extChartAt 𝓘(ℝ, ℝ²) x).symm w).1 = w
        rw [hext_symm w hw]
      have hfd_id : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) x
          (Subtype.val : U → ℝ²)) (range 𝓘(ℝ, ℝ²)) z = ContinuousLinearMap.id ℝ ℝ² := by
        rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, hcomp.fderiv_eq, fderiv_id]
      ext v
      have hval_md : MDifferentiableAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) (Subtype.val : U → ℝ²) x :=
        (contMDiff_subtype_val x).mdifferentiableAt one_ne_zero
      rw [mfderiv, ite_eq_left_iff.mpr (fun h ↦ absurd hval_md h)]
      change fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) x
        (Subtype.val : U → ℝ²)) (range 𝓘(ℝ, ℝ²)) ((extChartAt 𝓘(ℝ, ℝ²) x) x) v = v
      rw [hext_x, hfd_id]
      rfl
    refine (hg_chart_diff.hasFDerivAt.congr_of_eventuallyEq hf_loc).congr_fderiv ?_
    ext v
    have hmf : fderiv ℝ (g ∘ (extChartAt 𝓘(ℝ, ℝ²) x).symm) z v =
        mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) g x v := by
      rw [mfderiv, ite_eq_left_iff.mpr (fun h ↦ absurd hg_md h)]
      change fderiv ℝ (g ∘ (extChartAt 𝓘(ℝ, ℝ²) x).symm) z v =
        fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) x g)
          (range 𝓘(ℝ, ℝ²)) ((extChartAt 𝓘(ℝ, ℝ²) x) x) v
      rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, hext_x]
      rfl
    rw [hmf, ← TauCeti.mextDeriv_ofFunction_apply g x v, ← hψ_eq, hdψ]
    change formU x ![v] = _
    rw [TauCeti.mpullback_apply, hval_mfderiv]
    simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
    exact oneForm2D_apply P Q x.1 v
  refine ⟨f, ?_, fun z hz ↦ ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun z hz ↦ (hf_fderiv z hz).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide), ?_⟩
    have hfd_eq : EqOn (fderiv ℝ f)
        (fun z ↦ P z • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          Q z • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) Ω :=
      fun z hz ↦ (hf_fderiv z hz).fderiv
    exact ((hP.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).add
      (hQ.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))).congr hfd_eq
  · rw [MinimalSurface.partialX_def, MinimalSurface.partialY_def, (hf_fderiv z hz).fderiv]
    simp [PiLp.proj_apply]

/-! ### Conjugate surface `X^* = (a, b, c)`, Theorem `\ref{main}`, and Theorem `\ref{dhs}` -/

/-- Conjugate surface relation `-dX^* = N̂ ∧ dX` (`\eqref{main 7}`, `\eqref{intro 3}`) for
`X^* = (a, b, c) : ℝ² → ℝ³` on `Ω ⊆ ℝ²`. -/
structure IsConjugateSurface (g : ℝ → ℝ) (u : ℝ² → ℝ) (XStar : ℝ² → ℝ³) (Ω : Set ℝ²) : Prop where
  /-- Regularity `X^* ∈ C²(Ω; ℝ³)`. -/
  contDiffOn : ContDiffOn ℝ 2 XStar Ω
  /-- First component `-da = α = ψ₁ dx + ψ₂ dy` (`\eqref{main 7}`). -/
  neg_da_eq_alpha : ∀ x ∈ Ω,
    -MinimalSurface.partialX (fun y ↦ XStar y 0) x = alphaCoeffX g u x ∧
      -MinimalSurface.partialY (fun y ↦ XStar y 0) x = alphaCoeffY g u x
  /-- Second component `-db = β = φ₁ dx + φ₂ dy` (`\eqref{main 7}`). -/
  neg_db_eq_beta : ∀ x ∈ Ω,
    -MinimalSurface.partialX (fun y ↦ XStar y 1) x = betaCoeffX g u x ∧
      -MinimalSurface.partialY (fun y ↦ XStar y 1) x = betaCoeffY g u x
  /-- Third component `-dc = γ = Ξ(|∇u|) u_y dx - Ξ(|∇u|) u_x dy` (`\eqref{main 7}`). -/
  neg_dc_eq_gamma : ∀ x ∈ Ω,
    -MinimalSurface.partialX (fun y ↦ XStar y 2) x =
        asympXi g ‖∇ u x‖ * MinimalSurface.partialY u x ∧
      -MinimalSurface.partialY (fun y ↦ XStar y 2) x =
        -asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x

/-- Differential-form characterization of `IsConjugateSurface`: for `Ω` open,
`IsConjugateSurface g u XStar Ω` holds iff `X^* ∈ C²(Ω; ℝ³)` and `-da = α`, `-db = β`,
`-dc = γ` pointwise on `Ω` (`\eqref{main 7}`, `\eqref{intro 3}`). -/
theorem isConjugateSurface_iff_neg_fderiv_eq_forms {g : ℝ → ℝ} {u : ℝ² → ℝ}
    {XStar : ℝ² → ℝ³} {Ω : Set ℝ²} (hΩ : IsOpen Ω) :
    IsConjugateSurface g u XStar Ω ↔
      ContDiffOn ℝ 2 XStar Ω ∧
        ∀ x ∈ Ω, ∀ v : ℝ²,
          -fderiv ℝ (fun y ↦ XStar y 0) x v = alphaForm g u x ![v] ∧
          -fderiv ℝ (fun y ↦ XStar y 1) x v = betaForm g u x ![v] ∧
          -fderiv ℝ (fun y ↦ XStar y 2) x v = gammaForm g u x ![v] := by
  refine ⟨fun hX ↦ ⟨hX.contDiffOn, fun x hx v ↦ ?_⟩, fun ⟨hcd, hforms⟩ ↦ ?_⟩
  · obtain ⟨ha0, ha1⟩ := hX.neg_da_eq_alpha x hx
    obtain ⟨hb0, hb1⟩ := hX.neg_db_eq_beta x hx
    obtain ⟨hc0, hc1⟩ := hX.neg_dc_eq_gamma x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [MinimalSurface.fderiv_apply_eq_partials, alphaForm_apply]
      linear_combination v 0 * ha0 + v 1 * ha1
    · rw [MinimalSurface.fderiv_apply_eq_partials, betaForm_apply]
      linear_combination v 0 * hb0 + v 1 * hb1
    · rw [MinimalSurface.fderiv_apply_eq_partials, gammaForm_apply]
      linear_combination v 0 * hc0 + v 1 * hc1
  · refine ⟨hcd, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hX_diff : DifferentiableAt ℝ XStar x :=
        (hcd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by decide)
      have h0 := (hforms x hx (EuclideanSpace.single (0 : Fin 2) 1)).1
      have h1 := (hforms x hx (EuclideanSpace.single (1 : Fin 2) 1)).1
      have hc0 : fderiv ℝ (fun y ↦ XStar y 0) x =
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (fderiv ℝ XStar x) :=
        (HasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
          hX_diff.hasFDerivAt).fderiv
      rw [MinimalSurface.partialX_def, MinimalSurface.partialY_def, hc0]
      rw [alphaForm_apply] at h0 h1
      rw [hc0] at h0 h1
      simp only [PiLp.single_apply, zero_ne_one, one_ne_zero, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add] at h0 h1
      exact ⟨h0, h1⟩
    · have h0 := (hforms x hx (EuclideanSpace.single (0 : Fin 2) 1)).2.1
      have h1 := (hforms x hx (EuclideanSpace.single (1 : Fin 2) 1)).2.1
      rw [MinimalSurface.partialX_def, MinimalSurface.partialY_def]
      rw [betaForm_apply] at h0 h1
      simp only [PiLp.single_apply, zero_ne_one, one_ne_zero, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add] at h0 h1
      exact ⟨h0, h1⟩
    · have h0 := (hforms x hx (EuclideanSpace.single (0 : Fin 2) 1)).2.2
      have h1 := (hforms x hx (EuclideanSpace.single (1 : Fin 2) 1)).2.2
      rw [MinimalSurface.partialX_def (fun y ↦ XStar y 2),
        MinimalSurface.partialY_def (fun y ↦ XStar y 2)]
      rw [gammaForm_apply] at h0 h1
      simp only [PiLp.single_apply, zero_ne_one, one_ne_zero, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add] at h0 h1
      exact ⟨h0, h1⟩

/-- Vector-valued `1`-form characterization `-dX^* = N̂ ∧ dX` (`\eqref{main 7}`) of
`IsConjugateSurface` on open domains `Ω ⊆ ℝ²`. -/
theorem isConjugateSurface_iff_neg_fderiv_eq_muCrossForm {g : ℝ → ℝ} {u : ℝ² → ℝ}
    {XStar : ℝ² → ℝ³} {Ω : Set ℝ²} (hΩ : IsOpen Ω) :
    IsConjugateSurface g u XStar Ω ↔
      ContDiffOn ℝ 2 XStar Ω ∧
        ∀ x ∈ Ω, ∀ v : ℝ², -fderiv ℝ XStar x v = muCrossForm g u x ![v] := by
  rw [isConjugateSurface_iff_neg_fderiv_eq_forms hΩ]
  refine and_congr_right fun hcd ↦ ?_
  have hcoord : ∀ x ∈ Ω, ∀ v : ℝ², ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ XStar y i) x v = (fderiv ℝ XStar x v) i := by
    intro x hx v i
    have hX_diff : DifferentiableAt ℝ XStar x :=
      (hcd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by decide)
    have hcomp : HasFDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ XStar)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ XStar x)) x :=
      HasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt hX_diff.hasFDerivAt
    change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ XStar) x v = _
    rw [hcomp.fderiv]
    rfl
  refine ⟨fun hforms x hx v ↦ ?_, fun hvec x hx v ↦ ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hforms x hx v
    rw [muCrossForm_apply_coords]
    ext i
    fin_cases i
    · simpa [hcoord x hx v 0] using h0
    · simpa [hcoord x hx v 1] using h1
    · simpa [hcoord x hx v 2] using h2
  · have hv := hvec x hx v
    rw [muCrossForm_apply_coords] at hv
    refine ⟨?_, ?_, ?_⟩
    · have hi := congrArg (fun w : ℝ³ ↦ w 0) hv
      simpa [hcoord x hx v 0] using hi
    · have hi := congrArg (fun w : ℝ³ ↦ w 1) hv
      simpa [hcoord x hx v 1] using hi
    · have hi := congrArg (fun w : ℝ³ ↦ w 2) hv
      simpa [hcoord x hx v 2] using hi

/-- Theorem `\ref{main}`: on any simply connected open domain `Ω ⊆ ℝ²`, a `C²` function `u`
solves the nonparametric `μ`-surface equation (`\eqref{main 6}`) if and only if there exists a
conjugate surface `X^* = (a, b, c) ∈ C²(Ω; ℝ³)` satisfying `-dX^* = N̂ ∧ dX` (`\eqref{main 7}`). -/
theorem isMuSurfaceOn_iff_exists_conjSurface (g : MuEnergyDensity) {u : ℝ² → ℝ} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hΩ_sc : IsSimplyConnected Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    IsMuSurfaceOn g u Ω ↔ ∃ XStar : ℝ² → ℝ³, IsConjugateSurface g u XStar Ω := by
  refine ⟨fun hmu ↦ ?_, fun ⟨XStar, hX⟩ ↦ ?_⟩
  · obtain ⟨hax, hay, hbx, hby, hgx, hgy⟩ :=
      contDiffOn_one_muCrossForm_coeffs g.contDiffOn g.firstDeriv_zero hΩ hu
    obtain ⟨a, ha_c2, ha_eq⟩ := exists_primitive_of_simplyConnected hΩ hΩ_sc hax.neg hay.neg
      fun x hx ↦ by
        change MinimalSurface.partialY (-alphaCoeffX g u) x =
          MinimalSurface.partialX (-alphaCoeffY g u) x
        rw [MinimalSurface.partialY_neg, MinimalSurface.partialX_neg]
        have hcurl := partialY_alphaCoeffX_sub_partialX_alphaCoeffY g.contDiffOn
          g.firstDeriv_zero (hu.contDiffAt (hΩ.mem_nhds hx))
        rw [hmu.mu_pde x hx, mul_zero] at hcurl
        linarith
    obtain ⟨b, hb_c2, hb_eq⟩ := exists_primitive_of_simplyConnected hΩ hΩ_sc hbx.neg hby.neg
      fun x hx ↦ by
        change MinimalSurface.partialY (-betaCoeffX g u) x =
          MinimalSurface.partialX (-betaCoeffY g u) x
        rw [MinimalSurface.partialY_neg, MinimalSurface.partialX_neg]
        have hcurl := partialY_betaCoeffX_sub_partialX_betaCoeffY g.contDiffOn
          g.firstDeriv_zero (hu.contDiffAt (hΩ.mem_nhds hx))
        rw [hmu.mu_pde x hx, mul_zero] at hcurl
        linarith
    obtain ⟨c, hc_c2, hc_eq⟩ := exists_primitive_of_simplyConnected hΩ hΩ_sc hgy.neg hgx
      fun x hx ↦ by
        change MinimalSurface.partialY
            (-(fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialY u y)) x =
          MinimalSurface.partialX (fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) x
        rw [MinimalSurface.partialY_neg]
        have hcurl := partialY_gammaX_sub_partialX_gammaY g u x
        have hneg : (fun y ↦ -asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) =
            -(fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) :=
          funext fun _ ↦ neg_mul _ _
        rw [hneg, MinimalSurface.partialX_neg, hmu.mu_pde x hx] at hcurl
        linarith
    refine ⟨fun x ↦ WithLp.toLp 2 ![a x, b x, c x], ?_⟩
    refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simpa [Function.comp_def] using
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
          (contDiffOn_pi.mpr fun i ↦ by fin_cases i <;> assumption)
    · exact ⟨by simpa using neg_eq_iff_eq_neg.mpr (ha_eq x hx).1,
        by simpa using neg_eq_iff_eq_neg.mpr (ha_eq x hx).2⟩
    · exact ⟨by simpa using neg_eq_iff_eq_neg.mpr (hb_eq x hx).1,
        by simpa using neg_eq_iff_eq_neg.mpr (hb_eq x hx).2⟩
    · exact ⟨by simpa using neg_eq_iff_eq_neg.mpr (hc_eq x hx).1,
        by simpa using congrArg Neg.neg (hc_eq x hx).2⟩
  · refine ⟨hΩ, hu, fun x hx ↦ ?_⟩
    have hX_pi : ContDiffAt ℝ 2
        (fun y : ℝ² ↦ (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) (XStar y)) x :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffAt x
        (hX.contDiffOn.contDiffAt (hΩ.mem_nhds hx))
    have hc_c2 : ContDiffAt ℝ 2 (fun y ↦ XStar y 2) x := contDiffAt_pi.mp hX_pi 2
    have hgamma_x : EqOn (fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialY u y)
        (fun y ↦ -MinimalSurface.partialX (fun z ↦ XStar z 2) y) Ω :=
      fun y hy ↦ (hX.neg_dc_eq_gamma y hy).1.symm
    have hgamma_y : EqOn (fun y ↦ -asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y)
        (fun y ↦ -MinimalSurface.partialY (fun z ↦ XStar z 2) y) Ω :=
      fun y hy ↦ (hX.neg_dc_eq_gamma y hy).2.symm
    have hy_eq :
        MinimalSurface.partialY (fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialY u y) x =
        -MinimalSurface.partialY (MinimalSurface.partialX (fun z ↦ XStar z 2)) x := by
      have hev : (fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialY u y) =ᶠ[𝓝 x]
          -(MinimalSurface.partialX (fun z ↦ XStar z 2)) :=
        Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hgamma_x
      rw [MinimalSurface.partialY_def, hev.fderiv_eq, ← MinimalSurface.partialY_def,
        MinimalSurface.partialY_neg]
    have hx_eq :
        MinimalSurface.partialX (fun y ↦ -asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) x =
        -MinimalSurface.partialX (MinimalSurface.partialY (fun z ↦ XStar z 2)) x := by
      have hev : (fun y ↦ -asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) =ᶠ[𝓝 x]
          -(MinimalSurface.partialY (fun z ↦ XStar z 2)) :=
        Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hgamma_y
      rw [MinimalSurface.partialX_def, hev.fderiv_eq, ← MinimalSurface.partialX_def,
        MinimalSurface.partialX_neg]
    rw [← partialY_gammaX_sub_partialX_gammaY g u x, hy_eq, hx_eq,
      ← MinimalSurface.partialXY_def, MinimalSurface.partialX_partialY_eq_partialXY hc_c2]
    ring

/-- Theorem `\ref{dhs}` (Dierkes, Hildebrandt, Sauvigny, Section 2.2): on a simply connected
open domain `Ω ⊆ ℝ²`, a `C²` nonparametric surface `X(x, y) = (x, y, z(x, y))` is a minimal
surface if and only if `-dX^* = N ∧ dX` (`\eqref{intro 3}`) for some
`X^* = (a, b, c) ∈ C²(Ω; ℝ³)`. -/
theorem dierkes_hildebrandt_sauvigny_minimal_iff {z : ℝ² → ℝ} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hΩ_sc : IsSimplyConnected Ω) (hz : ContDiffOn ℝ 2 z Ω) :
    MinimalSurface.IsMinimalGraphOn z Ω ↔ ∃ XStar : ℝ² → ℝ³, IsConjugateSurface gMin z XStar Ω := by
  rw [← isMuSurfaceOn_gMin_iff_isMinimalGraphOn]
  exact isMuSurfaceOn_iff_exists_conjSurface gMin hΩ hΩ_sc hz

/-- For `g = gMin`, `IsConjugateSurface gMin z XStar Ω` expresses `-dX^* = N ∧ dX` where
`N = TauCeti.graphUpwardNormal z` is the classical Gauss map of `X(x, y) = (x, y, z(x, y))`
(Theorem `\ref{dhs}`). -/
theorem isConjugateSurface_gMin_iff_cross_graphUpwardNormal {z : ℝ² → ℝ}
    {XStar : ℝ² → ℝ³} {Ω : Set ℝ²} (hΩ : IsOpen Ω) (hz : ContDiffOn ℝ 2 z Ω) :
    IsConjugateSurface gMin z XStar Ω ↔
      ContDiffOn ℝ 2 XStar Ω ∧
        ∀ x ∈ Ω, ∀ v : ℝ²,
          -fderiv ℝ XStar x v =
            WithLp.toLp 2 (WithLp.ofLp (TauCeti.graphUpwardNormal z x) ⨯₃
              WithLp.ofLp (fderiv ℝ (TauCeti.graphImmersion z) x v)) := by
  rw [isConjugateSurface_iff_neg_fderiv_eq_muCrossForm hΩ]
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ forall_congr' fun v ↦ ?_
  have hzx : DifferentiableAt ℝ z x :=
    (hz.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by decide)
  rw [muCrossForm_apply_eq_cross3 gMin hzx v, asympNormal_gMin]

/-- Helper upgrading a primitive `f` with `C¹` partial derivatives `P, Q` on an open set `Ω`
to `ContDiffOn ℝ 2 f Ω`. -/
private theorem contDiffOn_two_of_hasFDerivAt {f P Q : ℝ² → ℝ} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hP : ContDiffOn ℝ 1 P Ω) (hQ : ContDiffOn ℝ 1 Q Ω)
    (hf : ∀ x ∈ Ω, HasFDerivAt f
      (P x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        Q x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x) :
    ContDiffOn ℝ 2 f Ω := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by decide), ?_⟩
  have hfd_eq : EqOn (fderiv ℝ f)
      (fun x ↦ P x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        Q x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) Ω :=
    fun x hx ↦ (hf x hx).fderiv
  exact ((hP.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).add
    (hQ.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))).congr hfd_eq

/-- On any convex open domain `Ω ⊆ ℝ²` and for **every** `g : MuEnergyDensity`, any `C²`
`μ`-surface `u` admits a `C²` conjugate surface `X^* = (a, b, c) : ℝ² → ℝ³` satisfying
`-dX^* = N̂ ∧ dX` (`\eqref{main 7}`) across both regular and critical points of `u`. -/
theorem exists_conjSurface_of_convex {g : MuEnergyDensity} {u : ℝ² → ℝ} {Ω : Set ℝ²}
    (hconv : Convex ℝ Ω) (hu : IsMuSurfaceOn g u Ω) :
    ∃ XStar : ℝ² → ℝ³, IsConjugateSurface g u XStar Ω := by
  obtain ⟨hax, hay, hbx, hby, hgx, hgy⟩ :=
    contDiffOn_one_muCrossForm_coeffs g.contDiffOn g.firstDeriv_zero hu.isOpen_domain hu.contDiffOn
  obtain ⟨a, ha⟩ := exists_primitive_of_convex hu.isOpen_domain hconv
    (hax.neg.differentiableOn one_ne_zero)
    (hay.neg.differentiableOn one_ne_zero)
    fun x hx ↦ by
      change MinimalSurface.partialY (-alphaCoeffX g u) x =
        MinimalSurface.partialX (-alphaCoeffY g u) x
      rw [MinimalSurface.partialY_neg, MinimalSurface.partialX_neg]
      have hcurl := partialY_alphaCoeffX_sub_partialX_alphaCoeffY g.contDiffOn
        g.firstDeriv_zero (hu.contDiffOn.contDiffAt (hu.isOpen_domain.mem_nhds hx))
      rw [hu.mu_pde x hx, mul_zero] at hcurl
      linarith
  obtain ⟨b, hb⟩ := exists_primitive_of_convex hu.isOpen_domain hconv
    (hbx.neg.differentiableOn one_ne_zero)
    (hby.neg.differentiableOn one_ne_zero)
    fun x hx ↦ by
      change MinimalSurface.partialY (-betaCoeffX g u) x =
        MinimalSurface.partialX (-betaCoeffY g u) x
      rw [MinimalSurface.partialY_neg, MinimalSurface.partialX_neg]
      have hcurl := partialY_betaCoeffX_sub_partialX_betaCoeffY g.contDiffOn
        g.firstDeriv_zero (hu.contDiffOn.contDiffAt (hu.isOpen_domain.mem_nhds hx))
      rw [hu.mu_pde x hx, mul_zero] at hcurl
      linarith
  obtain ⟨c, hc⟩ := exists_primitive_of_convex hu.isOpen_domain hconv
    (hgy.neg.differentiableOn one_ne_zero)
    (hgx.differentiableOn one_ne_zero)
    fun x hx ↦ by
      change MinimalSurface.partialY
          (-(fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialY u y)) x =
        MinimalSurface.partialX (fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) x
      rw [MinimalSurface.partialY_neg]
      have hcurl := partialY_gammaX_sub_partialX_gammaY g u x
      have hneg : (fun y ↦ -asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) =
          -(fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) :=
        funext fun _ ↦ neg_mul _ _
      rw [hneg, MinimalSurface.partialX_neg, hu.mu_pde x hx] at hcurl
      linarith
  let XStar : ℝ² → ℝ³ := fun x ↦ WithLp.toLp 2 ![a x, b x, c x]
  have ha_c2 : ContDiffOn ℝ 2 a Ω :=
    contDiffOn_two_of_hasFDerivAt hu.isOpen_domain hax.neg hay.neg ha
  have hb_c2 : ContDiffOn ℝ 2 b Ω :=
    contDiffOn_two_of_hasFDerivAt hu.isOpen_domain hbx.neg hby.neg hb
  have hc_c2 : ContDiffOn ℝ 2 c Ω :=
    contDiffOn_two_of_hasFDerivAt hu.isOpen_domain hgy.neg hgx hc
  refine ⟨XStar, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [Function.comp_def] using
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr fun i ↦ by fin_cases i <;> assumption)
  · rw [MinimalSurface.partialX_def, MinimalSurface.partialY_def,
      show (fun y ↦ XStar y 0) = a from rfl, (ha x hx).fderiv]
    simp only [add_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply,
      zero_ne_one, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add]
    exact ⟨neg_neg _, neg_neg _⟩
  · rw [MinimalSurface.partialX_def, MinimalSurface.partialY_def,
      show (fun y ↦ XStar y 1) = b from rfl, (hb x hx).fderiv]
    simp only [add_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply,
      zero_ne_one, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add]
    exact ⟨neg_neg _, neg_neg _⟩
  · rw [MinimalSurface.partialX_def, show (fun y ↦ XStar y 2) = c from rfl,
      MinimalSurface.partialY_def c, (hc x hx).fderiv]
    simp only [add_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply,
      zero_ne_one, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    exact ⟨neg_neg _, (neg_mul _ _).symm⟩

/-- Non-flat minimal graph witness for Theorem `\ref{dhs}`: Scherk's minimal surface on
`TauCeti.scherkSquare` admits a `C²` conjugate surface `X^* : ℝ² → ℝ³` with
`-dX^* = N ∧ dX`. -/
theorem exists_conjSurface_scherk :
    ∃ XStar : ℝ² → ℝ³,
      IsConjugateSurface gMin TauCeti.scherkSurfaceFun XStar TauCeti.scherkSquare := by
  have hconv : Convex ℝ TauCeti.scherkSquare := by
    intro x hx y hy a b ha hb hab
    rw [TauCeti.mem_scherkSquare_iff, TauCeti.mem_scherkInterval_iff,
      TauCeti.mem_scherkInterval_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hconv_Ioo : Convex ℝ (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := convex_Ioo _ _
    exact ⟨hconv_Ioo hx.1 hy.1 ha hb hab, hconv_Ioo hx.2 hy.2 ha hb hab⟩
  exact exists_conjSurface_of_convex hconv isMuSurfaceOn_gMin_scherkSurfaceFun

/-- Non-minimal `μ`-surface witness with non-vanishing gradient for Theorem `\ref{main}`:
for `g₃ = gMu 3 h3` and `u(x, y) = x + 2 y` on `ℝ²`, `u` admits a `C²` conjugate surface
`X^*` with `-dX^* = N̂ ∧ dX`. -/
theorem exists_conjSurface_gMu_nonflat (h3 : (2 : ℝ) < 3) :
    ∃ XStar : ℝ² → ℝ³,
      IsConjugateSurface (gMu 3 h3) (fun x : ℝ² ↦ x 0 + 2 * x 1) XStar univ := by
  have hmu : IsMuSurfaceOn (gMu 3 h3) (fun x : ℝ² ↦ x 0 + 2 * x 1) univ := by
    simpa using isMuSurfaceOn_affine (gMu 3 h3) 1 2 0 univ isOpen_univ
  exact exists_conjSurface_of_convex convex_univ hmu

end Papers.arxiv_2102_08714
