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

public import «Papers».arxiv_2102_08714.MuSurfacePDE
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Differential Forms `N̂ ∧ dX = (α, β, γ)` and Curl Identities

Formalizes the differential-form machinery of Section 3 (``, `\eqref{pm 1}`–
`\eqref{pm 14}`) of Bildhauer–Fuchs (`arXiv:2102.08714`):

- Coefficient functions $\varphi_1, \varphi_2, \psi_1, \psi_2$ (`\eqref{pm 2}`–`\eqref{pm 5}`),
  planar differential $1$-forms $\alpha, \beta, \gamma$ (`alphaForm_apply`, `betaForm_apply`,
  `gammaForm_apply`), and coordinate representation `muCrossForm_apply_coords` composing
  $\hat{N} \wedge \mathrm{d}X = (\alpha, \beta, \gamma)$ (`\eqref{pm 1}`–`\eqref{pm 3}`).
- Cross-product identifications `muCrossForm_apply_eq_crossProduct` and
  `muCrossForm_apply_eq_cross3` (`\eqref{pm 1}`).
- Differentiability (`differentiableAt_alpha_beta_coeffs`) and pointwise curl identities
  (`\eqref{pm 4}`–`\eqref{pm 14}`) holding at every $C^2$ point of $\Omega$ (both non-critical
  points $\nabla u(x) \ne 0$ and critical points $\nabla u(x) = 0$).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Gradient Matrix Topology

namespace Papers.arxiv_2102_08714

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Coefficient functions `φ₁, φ₂, ψ₁, ψ₂` and `1`-forms `α, β, γ`
(`\eqref{pm 1}`–`\eqref{pm 5}`) -/

/-- First coefficient `φ₁ = Ξ(|∇u|)(1 + u_x²) + ϑ(|∇u|)` of `β` (`\eqref{pm 3}`, `\eqref{pm 5}`). -/
noncomputable def betaCoeffX (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  asympXi g ‖∇ u x‖ * (1 + MinimalSurface.partialX u x ^ 2) + asympVartheta g ‖∇ u x‖

/-- Second coefficient `φ₂ = Ξ(|∇u|) u_x u_y` of `β` (`\eqref{pm 3}`, `\eqref{pm 5}`). -/
noncomputable def betaCoeffY (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x * MinimalSurface.partialY u x

/-- First coefficient `ψ₁ = -Ξ(|∇u|) u_x u_y` of `α` (`\eqref{pm 2}`, `\eqref{pm 4}`). -/
noncomputable def alphaCoeffX (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  -asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x * MinimalSurface.partialY u x

/-- Second coefficient `ψ₂ = -[Ξ(|∇u|)(1 + u_y²) + ϑ(|∇u|)]` of `α`
(`\eqref{pm 2}`, `\eqref{pm 4}`). -/
noncomputable def alphaCoeffY (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  -(asympXi g ‖∇ u x‖ * (1 + MinimalSurface.partialY u x ^ 2) + asympVartheta g ‖∇ u x‖)

/-- Skew symmetry `ψ₁ = -φ₂`. -/
theorem alphaCoeffX_eq_neg_betaCoeffY (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    alphaCoeffX g u x = -betaCoeffY g u x := by
  simp only [alphaCoeffX, betaCoeffY]
  ring

/-- Simplified formula `φ₁ = g(|∇u|) - Ξ(|∇u|) u_y²` (`\eqref{conform 5}`). -/
theorem betaCoeffX_eq {g : ℝ → ℝ} (hg'0 : firstDeriv g 0 = 0) (u : ℝ² → ℝ) (x : ℝ²) :
    betaCoeffX g u x = g ‖∇ u x‖ - asympXi g ‖∇ u x‖ * MinimalSurface.partialY u x ^ 2 := by
  have h1 : asympXi g ‖∇ u x‖ + asympVartheta g ‖∇ u x‖ =
      g ‖∇ u x‖ - ‖∇ u x‖ * firstDeriv g ‖∇ u x‖ := asympXi_add_asympVartheta g ‖∇ u x‖
  have h2 : ‖∇ u x‖ * firstDeriv g ‖∇ u x‖ = asympXi g ‖∇ u x‖ * ‖∇ u x‖ ^ 2 := by
    rw [← self_mul_asympXi hg'0 (norm_nonneg (∇ u x))]
    ring
  have h3 : ‖∇ u x‖ ^ 2 = MinimalSurface.partialX u x ^ 2 + MinimalSurface.partialY u x ^ 2 := by
    rw [← MinimalSurface.graphGradSq_eq_norm_sq_gradient, MinimalSurface.graphGradSq_def]
  simp only [betaCoeffX]
  linear_combination h1 - h2 - asympXi g ‖∇ u x‖ * h3

/-- Simplified formula `ψ₂ = -(g(|∇u|) - Ξ(|∇u|) u_x²)` (`\eqref{conform 5}`). -/
theorem alphaCoeffY_eq {g : ℝ → ℝ} (hg'0 : firstDeriv g 0 = 0) (u : ℝ² → ℝ) (x : ℝ²) :
    alphaCoeffY g u x = -(g ‖∇ u x‖ - asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x ^ 2) := by
  have h1 : asympXi g ‖∇ u x‖ + asympVartheta g ‖∇ u x‖ =
      g ‖∇ u x‖ - ‖∇ u x‖ * firstDeriv g ‖∇ u x‖ := asympXi_add_asympVartheta g ‖∇ u x‖
  have h2 : ‖∇ u x‖ * firstDeriv g ‖∇ u x‖ = asympXi g ‖∇ u x‖ * ‖∇ u x‖ ^ 2 := by
    rw [← self_mul_asympXi hg'0 (norm_nonneg (∇ u x))]
    ring
  have h3 : ‖∇ u x‖ ^ 2 = MinimalSurface.partialX u x ^ 2 + MinimalSurface.partialY u x ^ 2 := by
    rw [← MinimalSurface.graphGradSq_eq_norm_sq_gradient, MinimalSurface.graphGradSq_def]
  simp only [alphaCoeffY]
  linear_combination -(h1 - h2 - asympXi g ‖∇ u x‖ * h3)

/-- Helper constructing the planar differential `1`-form `P dx + Q dy`. -/
noncomputable def oneForm2D (P Q : ℝ² → ℝ) (x : ℝ²) : ℝ² [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℝ² ℝ (0 : Fin 1)
    (P x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      Q x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

/-- Evaluation of `oneForm2D P Q` at `x` on a single vector `v`. -/
@[simp] theorem oneForm2D_apply (P Q : ℝ² → ℝ) (x v : ℝ²) :
    oneForm2D P Q x ![v] = P x * v 0 + Q x * v 1 := by
  simp [oneForm2D, PiLp.proj_apply]

/-- First component `1`-form `α = ψ₁ dx + ψ₂ dy` of `N̂ ∧ dX` (`\eqref{pm 1}`, `\eqref{pm 2}`). -/
noncomputable def alphaForm (g : ℝ → ℝ) (u : ℝ² → ℝ) : ℝ² → ℝ² [⋀^Fin 1]→L[ℝ] ℝ :=
  oneForm2D (alphaCoeffX g u) (alphaCoeffY g u)

/-- Second component `1`-form `β = φ₁ dx + φ₂ dy` of `N̂ ∧ dX` (`\eqref{pm 1}`, `\eqref{pm 3}`). -/
noncomputable def betaForm (g : ℝ → ℝ) (u : ℝ² → ℝ) : ℝ² → ℝ² [⋀^Fin 1]→L[ℝ] ℝ :=
  oneForm2D (betaCoeffX g u) (betaCoeffY g u)

/-- Third component `1`-form `γ = Ξ(|∇u|) u_y dx - Ξ(|∇u|) u_x dy` of `N̂ ∧ dX` (`\eqref{pm 1}`). -/
noncomputable def gammaForm (g : ℝ → ℝ) (u : ℝ² → ℝ) : ℝ² → ℝ² [⋀^Fin 1]→L[ℝ] ℝ :=
  oneForm2D (fun x ↦ asympXi g ‖∇ u x‖ * MinimalSurface.partialY u x)
    (fun x ↦ -asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x)

/-- Vector-valued `1`-form `N̂ ∧ dX = (α, β, γ)` (`\eqref{pm 1}`). -/
noncomputable def muCrossForm (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ² [⋀^Fin 1]→L[ℝ] ℝ³ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℝ² ℝ³ (0 : Fin 1)
    ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | 0 => alphaCoeffX g u x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            alphaCoeffY g u x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
        | 1 => betaCoeffX g u x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            betaCoeffY g u x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
        | 2 => (asympXi g ‖∇ u x‖ * MinimalSurface.partialY u x) •
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            (-asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x) •
              EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))

/-- Component-wise evaluation of `muCrossForm g u x ![v]` agrees with `(α_x(v), β_x(v), γ_x(v))`
and with the 3D cross product `N̂(x) × dX_x(v)` (`\eqref{pm 1}`). -/
theorem muCrossForm_apply_eq_crossProduct (g : ℝ → ℝ) {u : ℝ² → ℝ} {x : ℝ²}
    (hu : DifferentiableAt ℝ u x) (v : ℝ²) :
    let dXv := fderiv ℝ (TauCeti.graphImmersion u) x v
    muCrossForm g u x ![v] 0 = asympNormal g u x 1 * dXv 2 - asympNormal g u x 2 * dXv 1 ∧
    muCrossForm g u x ![v] 1 = asympNormal g u x 2 * dXv 0 - asympNormal g u x 0 * dXv 2 ∧
    muCrossForm g u x ![v] 2 = asympNormal g u x 0 * dXv 1 - asympNormal g u x 1 * dXv 0 := by
  have hdX0 : fderiv ℝ (TauCeti.graphImmersion u) x v 0 = v 0 := by
    rw [TauCeti.fderiv_graphImmersion hu]; rfl
  have hdX1 : fderiv ℝ (TauCeti.graphImmersion u) x v 1 = v 1 := by
    rw [TauCeti.fderiv_graphImmersion hu]; rfl
  have hdX2 : fderiv ℝ (TauCeti.graphImmersion u) x v 2 =
      MinimalSurface.partialX u x * v 0 + MinimalSurface.partialY u x * v 1 := by
    rw [TauCeti.fderiv_graphImmersion hu, MinimalSurface.fderiv_apply_eq_partials u x v]
    change @Fin.snoc 2 (fun _ ↦ ℝ) v.ofLp
      (v.ofLp 0 * MinimalSurface.partialX u x + v.ofLp 1 * MinimalSurface.partialY u x)
      (Fin.last 2) = _
    rw [Fin.snoc_last]
    ring
  refine ⟨?_, ?_, ?_⟩
  · change alphaCoeffX g u x * v 0 + alphaCoeffY g u x * v 1 = _
    rw [hdX1, hdX2]
    simp only [alphaCoeffX, alphaCoeffY, asympNormal_one, asympNormal_two]
    ring
  · change betaCoeffX g u x * v 0 + betaCoeffY g u x * v 1 = _
    rw [hdX0, hdX2]
    simp only [betaCoeffX, betaCoeffY, asympNormal_zero, asympNormal_two]
    ring
  · change (asympXi g ‖∇ u x‖ * MinimalSurface.partialY u x) * v 0 +
      (-asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x) * v 1 = _
    rw [hdX0, hdX1]
    simp only [asympNormal_zero, asympNormal_one]
    ring

/-- Evaluation of `alphaForm g u` at `x` on a single vector `v`. -/
@[simp] theorem alphaForm_apply (g : ℝ → ℝ) (u : ℝ² → ℝ) (x v : ℝ²) :
    alphaForm g u x ![v] = alphaCoeffX g u x * v 0 + alphaCoeffY g u x * v 1 :=
  oneForm2D_apply (alphaCoeffX g u) (alphaCoeffY g u) x v

/-- Evaluation of `betaForm g u` at `x` on a single vector `v`. -/
@[simp] theorem betaForm_apply (g : ℝ → ℝ) (u : ℝ² → ℝ) (x v : ℝ²) :
    betaForm g u x ![v] = betaCoeffX g u x * v 0 + betaCoeffY g u x * v 1 :=
  oneForm2D_apply (betaCoeffX g u) (betaCoeffY g u) x v

/-- Evaluation of `gammaForm g u` at `x` on a single vector `v`. -/
@[simp] theorem gammaForm_apply (g : ℝ → ℝ) (u : ℝ² → ℝ) (x v : ℝ²) :
    gammaForm g u x ![v] =
      (asympXi g ‖∇ u x‖ * MinimalSurface.partialY u x) * v 0 +
        (-asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x) * v 1 :=
  oneForm2D_apply (fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialY u y)
    (fun y ↦ -asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) x v

/-- Component-wise coordinate representation of `muCrossForm g u x ![v]` in `ℝ³`
(`\eqref{pm 1}`). -/
theorem muCrossForm_apply_coords (g : ℝ → ℝ) (u : ℝ² → ℝ) (x v : ℝ²) :
    muCrossForm g u x ![v] =
      WithLp.toLp 2 ![alphaForm g u x ![v], betaForm g u x ![v], gammaForm g u x ![v]] := by
  ext i
  fin_cases i <;> rfl

/-- Evaluation of `muCrossForm g u` at `x` on a single vector `v` equals the `ℝ³` cross
product `N̂(x) × dX_x(v)` (`\eqref{pm 1}`). -/
theorem muCrossForm_apply_eq_cross3 (g : ℝ → ℝ) {u : ℝ² → ℝ} {x : ℝ²}
    (hu : DifferentiableAt ℝ u x) (v : ℝ²) :
    muCrossForm g u x ![v] =
      WithLp.toLp 2 (WithLp.ofLp (asympNormal g u x) ⨯₃
        WithLp.ofLp (fderiv ℝ (TauCeti.graphImmersion u) x v)) := by
  obtain ⟨h0, h1, h2⟩ := muCrossForm_apply_eq_crossProduct g hu v
  rw [cross_apply]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### Differentiability and curl identities (`\eqref{pm 4}`–`\eqref{pm 14}`) -/

/-- Derivative of `t ↦ g(t) - t g'(t)` at `t > 0` is `-t g''(t)` (`\eqref{cor 2}`). -/
private theorem hasDerivAt_sub_mul_firstDeriv_of_pos {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ g s - s * firstDeriv g s) (-t * secondDeriv g t) t := by
  have h1 : HasDerivAt g (firstDeriv g t) t := hasDerivAt_firstDeriv_of_pos hg ht
  have h2 : HasDerivAt (firstDeriv g) (secondDeriv g t) t := hasDerivAt_secondDeriv_of_pos hg ht
  refine (h1.sub ((hasDerivAt_id' t).mul h2)).congr_deriv ?_
  ring

/-- Near `0`, `|g(t) - g(0)| ≤ C t²` on `[0, 1]` whenever `g'(0) = 0`, so `y ↦ g(‖∇u y‖)`
has Fréchet derivative `0` at any `C²` critical point `∇u(x) = 0`. -/
theorem hasFDerivAt_comp_norm_of_grad_eq_zero {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hgrad : ∇ u x = 0) :
    HasFDerivAt (fun y : ℝ² ↦ g ‖∇ u y‖) (0 : ℝ² →L[ℝ] ℝ) x := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_secondDeriv hg).mono Icc_subset_Ici_self)
  set C := max M 0
  have hg'_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖firstDeriv g s‖ ≤ C * s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [hg'0]
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (firstDeriv g) (secondDeriv g) hs_pos
        ((contDiffOn_firstDeriv hg).continuousOn.mono fun z hz ↦ hz.1)
        (fun z hz ↦ hasDerivAt_secondDeriv_of_pos hg hz.1)
      rw [hg'0, sub_zero, sub_zero, eq_div_iff hs_pos.ne'] at hmv
      rw [Real.norm_eq_abs, ← hmv, abs_mul, abs_of_nonneg hs_pos.le]
      exact mul_le_mul_of_nonneg_right
        ((hM c ⟨hc.1.le, hc.2.le.trans hs.2⟩).trans (le_max_left M 0)) hs_pos.le
  have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t - g 0‖ ≤ C * t ^ 2 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g (firstDeriv g) ht_pos
        (hg.continuousOn.mono fun z hz ↦ hz.1)
        (fun z hz ↦ hasDerivAt_firstDeriv_of_pos hg hz.1)
      rw [sub_zero, eq_div_iff ht_pos.ne'] at hmv
      rw [Real.norm_eq_abs, ← hmv, abs_mul, abs_of_nonneg ht_pos.le]
      have hc_bound : |firstDeriv g c| ≤ C * t :=
        (hg'_bound c ⟨hc.1.le, hc.2.le.trans ht.2⟩).trans
          (mul_le_mul_of_nonneg_left hc.2.le (le_max_right M 0))
      calc |firstDeriv g c| * t ≤ (C * t) * t :=
            mul_le_mul_of_nonneg_right hc_bound ht_pos.le
        _ = C * t ^ 2 := by ring
  have hgrad_hd : HasFDerivAt (∇ u) (fderiv ℝ (∇ u) x) x := by
    have hgrad_eq : ∇ u = fun y ↦ WithLp.toLp 2 ![MinimalSurface.partialX u y,
        MinimalSurface.partialY u y] := funext (MinimalSurface.gradient_eq_partials u)
    obtain ⟨hx_d, hy_d⟩ := MinimalSurface.differentiableAt_partials_of_contDiffAt hu
    have hpi : DifferentiableAt ℝ (fun y : ℝ² ↦
        ![MinimalSurface.partialX u y, MinimalSurface.partialY u y]) x :=
      differentiableAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
    have hdiff : DifferentiableAt ℝ (∇ u) x := by
      rw [hgrad_eq]
      have hlin :=
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.differentiable
          ![MinimalSurface.partialX u x, MinimalSurface.partialY u x]
      exact hlin.comp x hpi
    exact hdiff.hasFDerivAt
  obtain ⟨C₁, hC₁⟩ := (hgrad_hd.isBigO_sub).bound
  have hshift : ContinuousAt (fun v : ℝ² ↦ x + v) 0 :=
    continuousAt_const.add continuousAt_id
  have hshift_tendsto : Tendsto (fun v : ℝ² ↦ x + v) (𝓝 0) (𝓝 x) := by
    simpa [add_zero] using hshift.tendsto
  have hC₁_zero : ∀ᶠ v : ℝ² in 𝓝 0, ‖∇ u (x + v) - ∇ u x‖ ≤ C₁ * ‖v‖ := by
    simpa [add_sub_cancel_left] using hshift_tendsto.eventually hC₁
  have hgrad_nhds : ∀ᶠ v : ℝ² in 𝓝 0, ‖∇ u (x + v)‖ ≤ 1 := by
    have hc : ContinuousAt (fun v : ℝ² ↦ ‖∇ u (x + v)‖) 0 :=
      hgrad_hd.continuousAt.norm.comp_of_eq hshift (add_zero x)
    exact (hc.tendsto.eventually (gt_mem_nhds (by simp [hgrad]))).mono fun _ h ↦ h.le
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hsmall : ∀ᶠ v : ℝ² in 𝓝 0, C * C₁ ^ 2 * ‖v‖ ≤ c := by
    have hlim : Tendsto (fun v : ℝ² ↦ C * C₁ ^ 2 * ‖v‖) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C * C₁ ^ 2)).mul (continuous_norm.tendsto (0 : ℝ²))
    exact hlim.eventually (ge_mem_nhds hc)
  filter_upwards [hC₁_zero, hgrad_nhds, hsmall] with v hv1 hv2 hv3
  have hv_norm : ‖∇ u (x + v)‖ ≤ C₁ * ‖v‖ := by
    simpa [hgrad] using hv1
  simp only [zero_apply, sub_zero, hgrad, norm_zero]
  have hmem : ‖∇ u (x + v)‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hv2⟩
  calc ‖g ‖∇ u (x + v)‖ - g 0‖
      ≤ C * ‖∇ u (x + v)‖ ^ 2 := hg_bound _ hmem
    _ ≤ C * (C₁ * ‖v‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2) (le_max_right M 0)
    _ = (C * C₁ ^ 2 * ‖v‖) * ‖v‖ := by ring
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hv3 (norm_nonneg _)

/-- Product rule at a zero of the second factor: if `f` is continuous at `x`, `h` is
differentiable at `x`, and `h x = 0`, then `y ↦ f y * h y` is differentiable at `x` with
Fréchet derivative `f x • fderiv ℝ h x`. -/
theorem hasFDerivAt_mul_zero_of_cont {f h : ℝ² → ℝ} {x : ℝ²}
    (hf : ContinuousAt f x) (hh : DifferentiableAt ℝ h x) (hh0 : h x = 0) :
    HasFDerivAt (fun y : ℝ² ↦ f y * h y) (f x • fderiv ℝ h x) x := by
  have hc_shift : ContinuousAt (fun v : ℝ² ↦ f (x + v)) 0 :=
    ContinuousAt.comp (by simpa using hf) (continuous_const.add continuous_id).continuousAt
  have hh' := hh.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hh' ⊢
  have h1 : (fun v : ℝ² ↦ f (x + v) * (h (x + v) - h x - fderiv ℝ h x v)) =o[𝓝 0]
      (fun v : ℝ² ↦ ‖v‖) := by
    have hbdd : (fun v : ℝ² ↦ f (x + v)) =O[𝓝 0] (fun _ : ℝ² ↦ (1 : ℝ)) := hc_shift.isBigO_one ℝ
    simpa only [one_mul] using hbdd.mul_isLittleO hh'.norm_right
  have h2 : (fun v : ℝ² ↦ (f (x + v) - f x) * fderiv ℝ h x v) =o[𝓝 0] (fun v : ℝ² ↦ ‖v‖) := by
    have hsub : (fun v : ℝ² ↦ f (x + v) - f x) =o[𝓝 0] (fun _ : ℝ² ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using hc_shift.sub_const (f x)
    have hlin : (fun v : ℝ² ↦ fderiv ℝ h x v) =O[𝓝 0] (fun v : ℝ² ↦ ‖v‖) :=
      ((fderiv ℝ h x).isBigO_id (𝓝 0)).norm_right
    simpa only [one_mul] using hsub.mul_isBigO hlin
  refine (Asymptotics.isLittleO_norm_right.mp (h1.add h2)).congr' ?_ EventuallyEq.rfl
  filter_upwards with v
  simp only [hh0, sub_zero, smul_apply, smul_eq_mul]
  ring

/-- Continuity of `y ↦ asympXi g ‖∇ u y‖` at a `C²` point `x`. -/
theorem continuousAt_asympXi_norm_grad {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) :
    ContinuousAt (fun y : ℝ² ↦ asympXi g ‖∇ u y‖) x := by
  obtain ⟨hx_diff, hy_diff⟩ := MinimalSurface.differentiableAt_partials_of_contDiffAt hu
  have hgrad_cont : ContinuousAt (∇ u) x := by
    rw [show ∇ u = fun y ↦ WithLp.toLp 2 ![MinimalSurface.partialX u y,
      MinimalSurface.partialY u y] from funext (MinimalSurface.gradient_eq_partials u)]
    have h1 := hx_diff.continuousAt
    have h2 := hy_diff.continuousAt
    fun_prop
  have hwithin : ContinuousWithinAt (asympXi g) (Ici 0) ‖∇ u x‖ :=
    continuousOn_asympXi hg hg'0 ‖∇ u x‖ (norm_nonneg _)
  exact hwithin.tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hgrad_cont.norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _))

/-- At a critical point `∇u(x) = 0`, all four coefficients `φ₁, φ₂, ψ₁, ψ₂` have zero
Fréchet derivative. -/
private theorem hasFDerivAt_alpha_beta_coeffs_of_grad_eq_zero {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici 0)) (hg'0 : firstDeriv g 0 = 0)
    {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) (hgrad : ∇ u x = 0) :
    HasFDerivAt (betaCoeffX g u) (0 : ℝ² →L[ℝ] ℝ) x ∧
      HasFDerivAt (betaCoeffY g u) (0 : ℝ² →L[ℝ] ℝ) x ∧
      HasFDerivAt (alphaCoeffX g u) (0 : ℝ² →L[ℝ] ℝ) x ∧
      HasFDerivAt (alphaCoeffY g u) (0 : ℝ² →L[ℝ] ℝ) x := by
  obtain ⟨hx_diff, hy_diff⟩ := MinimalSurface.differentiableAt_partials_of_contDiffAt hu
  have hux0 : MinimalSurface.partialX u x = 0 := by
    rw [MinimalSurface.partialX_eq_gradient, hgrad]; simp
  have huy0 : MinimalSurface.partialY u x = 0 := by
    rw [MinimalSurface.partialY_eq_gradient, hgrad]; simp
  have hxi_c := continuousAt_asympXi_norm_grad hg hg'0 hu
  have hg_hd := hasFDerivAt_comp_norm_of_grad_eq_zero hg hg'0 hu hgrad
  have hxix_hd := hasFDerivAt_mul_zero_of_cont hxi_c hx_diff hux0
  have hxiy_hd := hasFDerivAt_mul_zero_of_cont hxi_c hy_diff huy0
  have hphi1_hd : HasFDerivAt (betaCoeffX g u) (0 : ℝ² →L[ℝ] ℝ) x := by
    rw [show betaCoeffX g u = fun y ↦ g ‖∇ u y‖ -
        (asympXi g ‖∇ u y‖ * MinimalSurface.partialY u y) * MinimalSurface.partialY u y from
      funext fun y ↦ by rw [betaCoeffX_eq hg'0]; ring]
    have hprod := hasFDerivAt_mul_zero_of_cont hxiy_hd.continuousAt hy_diff huy0
    convert hg_hd.sub hprod using 1
    simp [huy0]
  have hphi2_hd : HasFDerivAt (betaCoeffY g u) (0 : ℝ² →L[ℝ] ℝ) x := by
    rw [show betaCoeffY g u = fun y ↦ (asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) *
        MinimalSurface.partialY u y from funext fun y ↦ rfl]
    have hprod := hasFDerivAt_mul_zero_of_cont hxix_hd.continuousAt hy_diff huy0
    convert hprod using 1
    simp [hux0]
  have hpsi1_hd : HasFDerivAt (alphaCoeffX g u) (0 : ℝ² →L[ℝ] ℝ) x := by
    rw [show alphaCoeffX g u = fun y ↦ -betaCoeffY g u y from
      funext (alphaCoeffX_eq_neg_betaCoeffY g u)]
    convert hphi2_hd.neg using 1
    simp
  have hpsi2_hd : HasFDerivAt (alphaCoeffY g u) (0 : ℝ² →L[ℝ] ℝ) x := by
    rw [show alphaCoeffY g u = fun y ↦ -(g ‖∇ u y‖ -
        (asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) * MinimalSurface.partialX u y) from
      funext fun y ↦ by rw [alphaCoeffY_eq hg'0]; ring]
    have hprod := hasFDerivAt_mul_zero_of_cont hxix_hd.continuousAt hx_diff hux0
    convert (hg_hd.sub hprod).neg using 1
    simp [hux0]
  exact ⟨hphi1_hd, hphi2_hd, hpsi1_hd, hpsi2_hd⟩

/-- Differentiability of `β` and `α` coefficients at every `C²` point `x` (both regular and
critical). -/
theorem differentiableAt_alpha_beta_coeffs {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (betaCoeffX g u) x ∧ DifferentiableAt ℝ (betaCoeffY g u) x ∧
      DifferentiableAt ℝ (alphaCoeffX g u) x ∧ DifferentiableAt ℝ (alphaCoeffY g u) x := by
  by_cases hgrad : ∇ u x = 0
  · obtain ⟨h1, h2, h3, h4⟩ := hasFDerivAt_alpha_beta_coeffs_of_grad_eq_zero hg hg'0 hu hgrad
    exact ⟨h1.differentiableAt, h2.differentiableAt, h3.differentiableAt, h4.differentiableAt⟩
  · obtain ⟨hx_diff, hy_diff⟩ := MinimalSurface.differentiableAt_partials_of_contDiffAt hu
    set t := ‖∇ u x‖
    have ht : 0 < t := norm_pos_iff.mpr hgrad
    have hnorm_d := hasFDerivAt_norm_gradient hu hgrad
    have hxi_d : DifferentiableAt ℝ (asympXi g) t :=
      ((contDiffOn_asympXi_Ioi hg).differentiableOn one_ne_zero t ht).differentiableAt
        (Ioi_mem_nhds ht)
    have hvartheta_d := hasDerivAt_asympVartheta_of_pos hg ht
    have hxi_comp : DifferentiableAt ℝ (fun y : ℝ² ↦ asympXi g ‖∇ u y‖) x := by
      simpa only [Function.comp_def] using
        (hxi_d.hasDerivAt.comp_hasFDerivAt x hnorm_d).differentiableAt
    have hv_comp : DifferentiableAt ℝ (fun y : ℝ² ↦ asympVartheta g ‖∇ u y‖) x := by
      simpa only [Function.comp_def] using
        (hvartheta_d.comp_hasFDerivAt x hnorm_d).differentiableAt
    have hphi1 : DifferentiableAt ℝ (betaCoeffX g u) x :=
      (hxi_comp.mul ((differentiableAt_const _).add (hx_diff.pow 2))).add hv_comp
    have hphi2 : DifferentiableAt ℝ (betaCoeffY g u) x :=
      (hxi_comp.mul hx_diff).mul hy_diff
    have hpsi1 : DifferentiableAt ℝ (alphaCoeffX g u) x := by
      rw [show alphaCoeffX g u = fun y ↦ -betaCoeffY g u y from
        funext (alphaCoeffX_eq_neg_betaCoeffY g u)]
      exact hphi2.neg
    have hpsi2 : DifferentiableAt ℝ (alphaCoeffY g u) x :=
      ((hxi_comp.mul ((differentiableAt_const _).add (hy_diff.pow 2))).add hv_comp).neg
    exact ⟨hphi1, hphi2, hpsi1, hpsi2⟩

/-- Pointwise curl identity `\eqref{pm 6}`–`\eqref{pm 7}` for `γ`:
`∂_y(Ξ(|∇u|) u_y) + ∂_x(Ξ(|∇u|) u_x) = div { Ξ(|∇u|) ∇u }`. -/
theorem partialY_gammaX_sub_partialX_gammaY (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    MinimalSurface.partialY (fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialY u y) x -
      MinimalSurface.partialX (fun y ↦ -asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) x =
      muSurfaceOp g u x := by
  have hneg : (fun y ↦ -asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) =
      -(fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) := by
    ext y; simp [neg_mul]
  rw [hneg, MinimalSurface.partialX_neg, muSurfaceOp]
  ring

/-- Pointwise curl identity `\eqref{pm 8}`–`\eqref{pm 11}` for `β`:
`∂_y φ₁ - ∂_x φ₂ = -u_y · div { Ξ(|∇u|) ∇u }` at every `C²` point `x`. -/
theorem partialY_betaCoeffX_sub_partialX_betaCoeffY {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) :
    MinimalSurface.partialY (betaCoeffX g u) x - MinimalSurface.partialX (betaCoeffY g u) x =
      -MinimalSurface.partialY u x * muSurfaceOp g u x := by
  by_cases hgrad : ∇ u x = 0
  · obtain ⟨hphi1_hd, hphi2_hd, _, _⟩ :=
      hasFDerivAt_alpha_beta_coeffs_of_grad_eq_zero hg hg'0 hu hgrad
    have huy0 : MinimalSurface.partialY u x = 0 := by
      rw [MinimalSurface.partialY_eq_gradient, hgrad]; simp
    rw [MinimalSurface.partialY_def, hphi1_hd.fderiv, MinimalSurface.partialX_def,
      hphi2_hd.fderiv, huy0]
    simp
  · obtain ⟨hx_diff, hy_diff⟩ := MinimalSurface.differentiableAt_partials_of_contDiffAt hu
    set t := ‖∇ u x‖
    have ht : 0 < t := norm_pos_iff.mpr hgrad
    have hnorm_d := (hasFDerivAt_norm_gradient hu hgrad).differentiableAt
    have hxi_d : DifferentiableAt ℝ (asympXi g) t :=
      ((contDiffOn_asympXi_Ioi hg).differentiableOn one_ne_zero t ht).differentiableAt
        (Ioi_mem_nhds ht)
    have hv_hd := hasDerivAt_asympVartheta_of_pos hg ht
    have hxi_hd : HasFDerivAt (fun y : ℝ² ↦ asympXi g ‖∇ u y‖)
        (deriv (asympXi g) t • fderiv ℝ (fun y : ℝ² ↦ ‖∇ u y‖) x) x := by
      simpa only [Function.comp_def] using
        HasDerivAt.comp_hasFDerivAt x hxi_d.hasDerivAt hnorm_d.hasFDerivAt
    have hv_comp_hd : HasFDerivAt (fun y : ℝ² ↦ asympVartheta g ‖∇ u y‖)
        (-(t * asympXi g t + deriv (asympXi g) t * (1 + t ^ 2)) •
          fderiv ℝ (fun y : ℝ² ↦ ‖∇ u y‖) x) x := by
      simpa only [Function.comp_def] using HasDerivAt.comp_hasFDerivAt x hv_hd hnorm_d.hasFDerivAt
    have h1_hd : HasFDerivAt (fun y : ℝ² ↦ 1 + MinimalSurface.partialX u y ^ 2)
        ((2 * MinimalSurface.partialX u x) • fderiv ℝ (MinimalSurface.partialX u) x) x := by
      convert (hasFDerivAt_const (1 : ℝ) x).add (hx_diff.hasFDerivAt.pow 2) using 1
      ext v
      simp [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, smul_eq_mul]
    have hphi1_hd := (hxi_hd.mul h1_hd).add hv_comp_hd
    have hphi2_hd := (hxi_hd.mul hx_diff.hasFDerivAt).mul hy_diff.hasFDerivAt
    have hdy_phi1 : MinimalSurface.partialY (betaCoeffX g u) x =
        deriv (asympXi g) t * MinimalSurface.partialY (fun y ↦ ‖∇ u y‖) x *
          (1 + MinimalSurface.partialX u x ^ 2) +
        asympXi g t * (2 * MinimalSurface.partialX u x * MinimalSurface.partialXY u x) -
        (t * asympXi g t + deriv (asympXi g) t * (1 + t ^ 2)) *
          MinimalSurface.partialY (fun y ↦ ‖∇ u y‖) x := by
      have hfd : fderiv ℝ (betaCoeffX g u) x =
          fderiv ℝ (((fun y ↦ asympXi g ‖∇ u y‖) * fun y ↦ 1 + MinimalSurface.partialX u y ^ 2) +
            fun y ↦ asympVartheta g ‖∇ u y‖) x := rfl
      rw [MinimalSurface.partialY_def, hfd, hphi1_hd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul,
        ← MinimalSurface.partialY_def, ← MinimalSurface.partialXY_def]
      ring
    have hdx_phi2 : MinimalSurface.partialX (betaCoeffY g u) x =
        deriv (asympXi g) t * MinimalSurface.partialX (fun y ↦ ‖∇ u y‖) x *
          MinimalSurface.partialX u x * MinimalSurface.partialY u x +
        asympXi g t * (MinimalSurface.partialXX u x * MinimalSurface.partialY u x +
          MinimalSurface.partialX u x * MinimalSurface.partialXY u x) := by
      have hfd : fderiv ℝ (betaCoeffY g u) x =
          fderiv ℝ (((fun y ↦ asympXi g ‖∇ u y‖) * MinimalSurface.partialX u) *
            MinimalSurface.partialY u) x := rfl
      rw [MinimalSurface.partialX_def, hfd, hphi2_hd.fderiv]
      simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul,
        ← MinimalSurface.partialX_def, ← MinimalSurface.partialXX_def,
        MinimalSurface.partialX_partialY_eq_partialXY hu]
      ring
    have ht2 : MinimalSurface.partialX u x ^ 2 + MinimalSurface.partialY u x ^ 2 = t ^ 2 := by
      rw [← MinimalSurface.graphGradSq_def, MinimalSurface.graphGradSq_eq_norm_sq_gradient]
    rw [hdy_phi1, hdx_phi2, partialX_norm_gradient hu hgrad, partialY_norm_gradient hu hgrad,
      muSurfaceOp_eq_expanded_of_ne_zero hg hu hgrad]
    change _ = -MinimalSurface.partialY u x *
      (MinimalSurface.partialXX u x *
          (asympXi g t + (deriv (asympXi g) t / t) * MinimalSurface.partialX u x ^ 2) +
        MinimalSurface.partialYY u x *
          (asympXi g t + (deriv (asympXi g) t / t) * MinimalSurface.partialY u x ^ 2) +
        MinimalSurface.partialXY u x * MinimalSurface.partialX u x * MinimalSurface.partialY u x *
          (2 * (deriv (asympXi g) t / t)))
    field_simp [ht.ne']
    linear_combination
      t * deriv (asympXi g) t * (MinimalSurface.partialX u x * MinimalSurface.partialXY u x +
        MinimalSurface.partialY u x * MinimalSurface.partialYY u x) * ht2

/-- Pointwise curl identity `\eqref{pm 4}`, `\eqref{pm 14}` for `α`:
`∂_y ψ₁ - ∂_x ψ₂ = -u_x · div { Ξ(|∇u|) ∇u }` at every `C²` point `x`. -/
theorem partialY_alphaCoeffX_sub_partialX_alphaCoeffY {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) :
    MinimalSurface.partialY (alphaCoeffX g u) x - MinimalSurface.partialX (alphaCoeffY g u) x =
      -MinimalSurface.partialX u x * muSurfaceOp g u x := by
  by_cases hgrad : ∇ u x = 0
  · obtain ⟨_, _, hpsi1_hd, hpsi2_hd⟩ :=
      hasFDerivAt_alpha_beta_coeffs_of_grad_eq_zero hg hg'0 hu hgrad
    have hux0 : MinimalSurface.partialX u x = 0 := by
      rw [MinimalSurface.partialX_eq_gradient, hgrad]; simp
    rw [MinimalSurface.partialY_def, hpsi1_hd.fderiv, MinimalSurface.partialX_def,
      hpsi2_hd.fderiv, hux0]
    simp
  · obtain ⟨hx_diff, hy_diff⟩ := MinimalSurface.differentiableAt_partials_of_contDiffAt hu
    set t := ‖∇ u x‖
    have ht : 0 < t := norm_pos_iff.mpr hgrad
    have hnorm_d := (hasFDerivAt_norm_gradient hu hgrad).differentiableAt
    have hxi_d : DifferentiableAt ℝ (asympXi g) t :=
      ((contDiffOn_asympXi_Ioi hg).differentiableOn one_ne_zero t ht).differentiableAt
        (Ioi_mem_nhds ht)
    have hv_hd := hasDerivAt_asympVartheta_of_pos hg ht
    have hxi_hd : HasFDerivAt (fun y : ℝ² ↦ asympXi g ‖∇ u y‖)
        (deriv (asympXi g) t • fderiv ℝ (fun y : ℝ² ↦ ‖∇ u y‖) x) x := by
      simpa only [Function.comp_def] using
        HasDerivAt.comp_hasFDerivAt x hxi_d.hasDerivAt hnorm_d.hasFDerivAt
    have hv_comp_hd : HasFDerivAt (fun y : ℝ² ↦ asympVartheta g ‖∇ u y‖)
        (-(t * asympXi g t + deriv (asympXi g) t * (1 + t ^ 2)) •
          fderiv ℝ (fun y : ℝ² ↦ ‖∇ u y‖) x) x := by
      simpa only [Function.comp_def] using HasDerivAt.comp_hasFDerivAt x hv_hd hnorm_d.hasFDerivAt
    have h1_hd : HasFDerivAt (fun y : ℝ² ↦ 1 + MinimalSurface.partialY u y ^ 2)
        ((2 * MinimalSurface.partialY u x) • fderiv ℝ (MinimalSurface.partialY u) x) x := by
      convert (hasFDerivAt_const (1 : ℝ) x).add (hy_diff.hasFDerivAt.pow 2) using 1
      ext v
      simp [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, smul_eq_mul]
    have hpsi1_hd := ((hxi_hd.mul hx_diff.hasFDerivAt).mul hy_diff.hasFDerivAt).neg
    have hpsi2_hd := ((hxi_hd.mul h1_hd).add hv_comp_hd).neg
    have hdy_psi1 : MinimalSurface.partialY (alphaCoeffX g u) x =
        -(deriv (asympXi g) t * MinimalSurface.partialY (fun y ↦ ‖∇ u y‖) x *
            MinimalSurface.partialX u x * MinimalSurface.partialY u x +
          asympXi g t * (MinimalSurface.partialXY u x * MinimalSurface.partialY u x +
            MinimalSurface.partialX u x * MinimalSurface.partialYY u x)) := by
      have hfd : fderiv ℝ (alphaCoeffX g u) x =
          fderiv ℝ (-(((fun y ↦ asympXi g ‖∇ u y‖) * MinimalSurface.partialX u) *
            MinimalSurface.partialY u)) x :=
        congrArg (fun f ↦ fderiv ℝ f x) (funext fun y ↦ by simp [alphaCoeffX])
      rw [MinimalSurface.partialY_def, hfd, hpsi1_hd.fderiv]
      simp only [neg_apply, add_apply, smul_apply, Pi.mul_apply, smul_eq_mul,
        ← MinimalSurface.partialY_def, ← MinimalSurface.partialXY_def,
        ← MinimalSurface.partialYY_def]
      ring
    have hdx_psi2 : MinimalSurface.partialX (alphaCoeffY g u) x =
        -(deriv (asympXi g) t * MinimalSurface.partialX (fun y ↦ ‖∇ u y‖) x *
            (1 + MinimalSurface.partialY u x ^ 2) +
          asympXi g t * (2 * MinimalSurface.partialY u x * MinimalSurface.partialXY u x) -
          (t * asympXi g t + deriv (asympXi g) t * (1 + t ^ 2)) *
            MinimalSurface.partialX (fun y ↦ ‖∇ u y‖) x) := by
      have hfd : fderiv ℝ (alphaCoeffY g u) x =
          fderiv ℝ (-(((fun y ↦ asympXi g ‖∇ u y‖) * fun y ↦ 1 + MinimalSurface.partialY u y ^ 2) +
            fun y ↦ asympVartheta g ‖∇ u y‖)) x := rfl
      rw [MinimalSurface.partialX_def, hfd, hpsi2_hd.fderiv]
      simp only [neg_apply, add_apply, smul_apply, smul_eq_mul,
        ← MinimalSurface.partialX_def, MinimalSurface.partialX_partialY_eq_partialXY hu]
      ring
    have ht2 : MinimalSurface.partialX u x ^ 2 + MinimalSurface.partialY u x ^ 2 = t ^ 2 := by
      rw [← MinimalSurface.graphGradSq_def, MinimalSurface.graphGradSq_eq_norm_sq_gradient]
    rw [hdy_psi1, hdx_psi2, partialX_norm_gradient hu hgrad, partialY_norm_gradient hu hgrad,
      muSurfaceOp_eq_expanded_of_ne_zero hg hu hgrad]
    change _ = -MinimalSurface.partialX u x *
      (MinimalSurface.partialXX u x *
          (asympXi g t + (deriv (asympXi g) t / t) * MinimalSurface.partialX u x ^ 2) +
        MinimalSurface.partialYY u x *
          (asympXi g t + (deriv (asympXi g) t / t) * MinimalSurface.partialY u x ^ 2) +
        MinimalSurface.partialXY u x * MinimalSurface.partialX u x * MinimalSurface.partialY u x *
          (2 * (deriv (asympXi g) t / t)))
    field_simp [ht.ne']
    linear_combination
      t * deriv (asympXi g) t * (MinimalSurface.partialX u x * MinimalSurface.partialXX u x +
        MinimalSurface.partialY u x * MinimalSurface.partialXY u x) * ht2

/-! ### `C¹` regularity of the `1`-form coefficients of `N̂ ∧ dX` on open sets -/

/-- Continuity of the second partial derivatives `u_xx, u_xy, u_yy` on an open set `Ω` for
`u ∈ C²(Ω)`. -/
private theorem continuousOn_secondPartials {u : ℝ² → ℝ} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (MinimalSurface.partialXX u) Ω ∧
      ContinuousOn (MinimalSurface.partialXY u) Ω ∧
      ContinuousOn (MinimalSurface.partialYY u) Ω := by
  obtain ⟨hx1, hy1⟩ := MinimalSurface.contDiffOn_partials_of_isOpen hΩ hu (m := 1) (by norm_num)
  obtain ⟨hxx0, hxy0⟩ := MinimalSurface.contDiffOn_partials_of_isOpen hΩ hx1 (m := 0) le_rfl
  obtain ⟨_, hyy0⟩ := MinimalSurface.contDiffOn_partials_of_isOpen hΩ hy1 (m := 0) le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [show MinimalSurface.partialXX u = MinimalSurface.partialX (MinimalSurface.partialX u) from
      funext (MinimalSurface.partialXX_def u)]
    exact contDiffOn_zero.mp hxx0
  · rw [show MinimalSurface.partialXY u = MinimalSurface.partialY (MinimalSurface.partialX u) from
      funext (MinimalSurface.partialXY_def u)]
    exact contDiffOn_zero.mp hxy0
  · rw [show MinimalSurface.partialYY u = MinimalSurface.partialY (MinimalSurface.partialY u) from
      funext (MinimalSurface.partialYY_def u)]
    exact contDiffOn_zero.mp hyy0

/-- Radial identity `t Ξ'(t) = g''(t) - Ξ(t)` for `t > 0`. -/
private theorem t_mul_deriv_asympXi_eq {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    t * deriv (asympXi g) t = secondDeriv g t - asympXi g t := by
  have hg2 := hasDerivAt_secondDeriv_of_pos hg ht
  have heq : asympXi g =ᶠ[𝓝 t] fun s ↦ firstDeriv g s / s :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦
      asympXi_of_ne_zero g hs.ne'
  rw [heq.deriv_eq, (hg2.fun_div (hasDerivAt_id' t) ht.ne').deriv, asympXi_of_ne_zero g ht.ne']
  field_simp [ht.ne']

/-- Continuity of `deriv (asympXi g)` at every `t > 0`. -/
private theorem continuousAt_deriv_asympXi_of_pos {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (deriv (asympXi g)) t := by
  have hcont : ContinuousWithinAt (derivWithin (asympXi g) (Ioi 0)) (Ioi 0) t :=
    ((contDiffOn_asympXi_Ioi hg).continuousOn_derivWithin (uniqueDiffOn_Ioi 0) le_rfl) t ht
  have hca : ContinuousAt (derivWithin (asympXi g) (Ioi 0)) t :=
    hcont.continuousAt (Ioi_mem_nhds ht)
  refine hca.congr ?_
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  exact derivWithin_of_mem_nhds (Ioi_mem_nhds hs)

/-- Continuity of `y ↦ fderiv ℝ (fun z ↦ ‖∇ u z‖) y` at a non-critical point `∇u(x) ≠ 0`. -/
private theorem continuousAt_fderiv_norm_gradient_of_ne_zero {u : ℝ² → ℝ} {x : ℝ²} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hx : x ∈ Ω) (hgrad : ∇ u x ≠ 0) :
    ContinuousAt (fun y : ℝ² ↦ fderiv ℝ (fun z : ℝ² ↦ ‖∇ u z‖) y) x := by
  obtain ⟨hx1, hy1⟩ := MinimalSurface.contDiffOn_partials_of_isOpen hΩ hu (m := 1) (by norm_num)
  obtain ⟨hxx_on, hxy_on, hyy_on⟩ := continuousOn_secondPartials hΩ hu
  have hxc : ContinuousAt (MinimalSurface.partialX u) x :=
    hx1.continuousOn.continuousAt (hΩ.mem_nhds hx)
  have hyc : ContinuousAt (MinimalSurface.partialY u) x :=
    hy1.continuousOn.continuousAt (hΩ.mem_nhds hx)
  have hxxc : ContinuousAt (MinimalSurface.partialXX u) x := hxx_on.continuousAt (hΩ.mem_nhds hx)
  have hxyc : ContinuousAt (MinimalSurface.partialXY u) x := hxy_on.continuousAt (hΩ.mem_nhds hx)
  have hyyc : ContinuousAt (MinimalSurface.partialYY u) x := hyy_on.continuousAt (hΩ.mem_nhds hx)
  have hgrad_c : ContinuousAt (∇ u) x := by
    rw [show ∇ u = fun y ↦ WithLp.toLp 2 ![MinimalSurface.partialX u y,
      MinimalSurface.partialY u y] from funext (MinimalSurface.gradient_eq_partials u)]
    fun_prop
  have hnorm_ne : ‖∇ u x‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  let F : ℝ² → (ℝ² →L[ℝ] ℝ) := fun y ↦
    ((MinimalSurface.partialX u y * MinimalSurface.partialXX u y +
        MinimalSurface.partialY u y * MinimalSurface.partialXY u y) / ‖∇ u y‖) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      ((MinimalSurface.partialX u y * MinimalSurface.partialXY u y +
        MinimalSurface.partialY u y * MinimalSurface.partialYY u y) / ‖∇ u y‖) •
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hF_cont : ContinuousAt F x := by
    have h0 : ContinuousAt (fun y ↦
        (MinimalSurface.partialX u y * MinimalSurface.partialXX u y +
          MinimalSurface.partialY u y * MinimalSurface.partialXY u y) / ‖∇ u y‖) x :=
      ((hxc.mul hxxc).add (hyc.mul hxyc)).div hgrad_c.norm hnorm_ne
    have h1 : ContinuousAt (fun y ↦
        (MinimalSurface.partialX u y * MinimalSurface.partialXY u y +
          MinimalSurface.partialY u y * MinimalSurface.partialYY u y) / ‖∇ u y‖) x :=
      ((hxc.mul hxyc).add (hyc.mul hyyc)).div hgrad_c.norm hnorm_ne
    exact (h0.smul continuousAt_const).add (h1.smul continuousAt_const)
  refine hF_cont.congr ?_
  filter_upwards [hΩ.mem_nhds hx, hgrad_c.eventually_ne hgrad] with y hy hy_ne
  exact ((hasFDerivAt_norm_gradient (hu.contDiffAt (hΩ.mem_nhds hy)) hy_ne).fderiv).symm

/-- Operator norm bound on `fderiv ℝ (fun z ↦ ‖∇ u z‖) y` at a non-critical point `∇u(y) ≠ 0`. -/
private theorem norm_fderiv_norm_gradient_le {u : ℝ² → ℝ} {y : ℝ²}
    (hu : ContDiffAt ℝ 2 u y) (hgrad : ∇ u y ≠ 0) :
    ‖fderiv ℝ (fun z : ℝ² ↦ ‖∇ u z‖) y‖ ≤
      |MinimalSurface.partialXX u y| + 2 * |MinimalSurface.partialXY u y| +
        |MinimalSurface.partialYY u y| := by
  have hproj : ∀ i : Fin 2, ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [PiLp.proj_apply] using PiLp.norm_apply_le v i
  have ht : 0 < ‖∇ u y‖ := norm_pos_iff.mpr hgrad
  have hux_le : |MinimalSurface.partialX u y| ≤ ‖∇ u y‖ := by
    rw [MinimalSurface.partialX_eq_gradient]
    exact PiLp.norm_apply_le (∇ u y) 0
  have huy_le : |MinimalSurface.partialY u y| ≤ ‖∇ u y‖ := by
    rw [MinimalSurface.partialY_eq_gradient]
    exact PiLp.norm_apply_le (∇ u y) 1
  have h0_le : |(MinimalSurface.partialX u y * MinimalSurface.partialXX u y +
      MinimalSurface.partialY u y * MinimalSurface.partialXY u y) / ‖∇ u y‖| ≤
      |MinimalSurface.partialXX u y| + |MinimalSurface.partialXY u y| := by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    calc |MinimalSurface.partialX u y * MinimalSurface.partialXX u y +
            MinimalSurface.partialY u y * MinimalSurface.partialXY u y|
        ≤ |MinimalSurface.partialX u y * MinimalSurface.partialXX u y| +
            |MinimalSurface.partialY u y * MinimalSurface.partialXY u y| := abs_add_le _ _
      _ = |MinimalSurface.partialX u y| * |MinimalSurface.partialXX u y| +
            |MinimalSurface.partialY u y| * |MinimalSurface.partialXY u y| := by
          rw [abs_mul, abs_mul]
      _ ≤ ‖∇ u y‖ * |MinimalSurface.partialXX u y| +
            ‖∇ u y‖ * |MinimalSurface.partialXY u y| := by
          gcongr
      _ = (|MinimalSurface.partialXX u y| + |MinimalSurface.partialXY u y|) * ‖∇ u y‖ := by ring
  have h1_le : |(MinimalSurface.partialX u y * MinimalSurface.partialXY u y +
      MinimalSurface.partialY u y * MinimalSurface.partialYY u y) / ‖∇ u y‖| ≤
      |MinimalSurface.partialXY u y| + |MinimalSurface.partialYY u y| := by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    calc |MinimalSurface.partialX u y * MinimalSurface.partialXY u y +
            MinimalSurface.partialY u y * MinimalSurface.partialYY u y|
        ≤ |MinimalSurface.partialX u y * MinimalSurface.partialXY u y| +
            |MinimalSurface.partialY u y * MinimalSurface.partialYY u y| := abs_add_le _ _
      _ = |MinimalSurface.partialX u y| * |MinimalSurface.partialXY u y| +
            |MinimalSurface.partialY u y| * |MinimalSurface.partialYY u y| := by
          rw [abs_mul, abs_mul]
      _ ≤ ‖∇ u y‖ * |MinimalSurface.partialXY u y| +
            ‖∇ u y‖ * |MinimalSurface.partialYY u y| := by
          gcongr
      _ = (|MinimalSurface.partialXY u y| + |MinimalSurface.partialYY u y|) * ‖∇ u y‖ := by ring
  rw [(hasFDerivAt_norm_gradient hu hgrad).fderiv]
  calc ‖((MinimalSurface.partialX u y * MinimalSurface.partialXX u y +
          MinimalSurface.partialY u y * MinimalSurface.partialXY u y) / ‖∇ u y‖) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        ((MinimalSurface.partialX u y * MinimalSurface.partialXY u y +
          MinimalSurface.partialY u y * MinimalSurface.partialYY u y) / ‖∇ u y‖) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)‖
      ≤ ‖((MinimalSurface.partialX u y * MinimalSurface.partialXX u y +
            MinimalSurface.partialY u y * MinimalSurface.partialXY u y) / ‖∇ u y‖) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)‖ +
        ‖((MinimalSurface.partialX u y * MinimalSurface.partialXY u y +
            MinimalSurface.partialY u y * MinimalSurface.partialYY u y) / ‖∇ u y‖) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)‖ := norm_add_le _ _
    _ = |(MinimalSurface.partialX u y * MinimalSurface.partialXX u y +
            MinimalSurface.partialY u y * MinimalSurface.partialXY u y) / ‖∇ u y‖| *
          ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)‖ +
        |(MinimalSurface.partialX u y * MinimalSurface.partialXY u y +
            MinimalSurface.partialY u y * MinimalSurface.partialYY u y) / ‖∇ u y‖| *
          ‖EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (|MinimalSurface.partialXX u y| + |MinimalSurface.partialXY u y|) * 1 +
          (|MinimalSurface.partialXY u y| + |MinimalSurface.partialYY u y|) * 1 := by
          gcongr
          · exact hproj 0
          · exact hproj 1
    _ = |MinimalSurface.partialXX u y| + 2 * |MinimalSurface.partialXY u y| +
          |MinimalSurface.partialYY u y| := by ring

/-- `C¹` regularity of `x ↦ Ξ(|∇u(x)|) w(x)` on an open set `Ω` for any `C¹` function `w`
dominated by `|∇u|` (such as `u_x` or `u_y`). -/
private theorem contDiffOn_one_asympXi_mul {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) {u w : ℝ² → ℝ} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hw : ContDiffOn ℝ 1 w Ω)
    (hw_le : ∀ y : ℝ², |w y| ≤ ‖∇ u y‖) :
    ContDiffOn ℝ 1 (fun x ↦ asympXi g ‖∇ u x‖ * w x) Ω := by
  classical
  obtain ⟨hx1, hy1⟩ := MinimalSurface.contDiffOn_partials_of_isOpen hΩ hu (m := 1) (by norm_num)
  obtain ⟨hxx_on, hxy_on, hyy_on⟩ := continuousOn_secondPartials hΩ hu
  let R : ℝ² → (ℝ² →L[ℝ] ℝ) := fun y ↦
    if ∇ u y = 0 then 0
    else (w y * deriv (asympXi g) ‖∇ u y‖) • fderiv ℝ (fun z : ℝ² ↦ ‖∇ u z‖) y
  have hfd : ∀ y ∈ Ω, HasFDerivAt (fun z ↦ asympXi g ‖∇ u z‖ * w z)
      (asympXi g ‖∇ u y‖ • fderiv ℝ w y + R y) y := by
    intro y hy
    have hcy := hu.contDiffAt (hΩ.mem_nhds hy)
    have hw_d : DifferentiableAt ℝ w y :=
      (hw.differentiableOn one_ne_zero y hy).differentiableAt (hΩ.mem_nhds hy)
    by_cases hgrad : ∇ u y = 0
    · have hw0 : w y = 0 := abs_nonpos_iff.mp ((hw_le y).trans (by simp [hgrad]))
      have hxi_c := continuousAt_asympXi_norm_grad hg hg'0 hcy
      have hprod := hasFDerivAt_mul_zero_of_cont hxi_c hw_d hw0
      simpa [R, hgrad] using hprod
    · set t := ‖∇ u y‖
      have ht : 0 < t := norm_pos_iff.mpr hgrad
      have hxi_d : DifferentiableAt ℝ (asympXi g) t :=
        ((contDiffOn_asympXi_Ioi hg).differentiableOn one_ne_zero t ht).differentiableAt
          (Ioi_mem_nhds ht)
      have hnorm_d := (hasFDerivAt_norm_gradient hcy hgrad).differentiableAt.hasFDerivAt
      have hxi_hd : HasFDerivAt (fun z : ℝ² ↦ asympXi g ‖∇ u z‖)
          (deriv (asympXi g) t • fderiv ℝ (fun z : ℝ² ↦ ‖∇ u z‖) y) y := by
        simpa only [Function.comp_def] using
          HasDerivAt.comp_hasFDerivAt y hxi_d.hasDerivAt hnorm_d
      convert (hxi_hd.mul hw_d.hasFDerivAt).congr_fderiv ?_ using 1
      ext v
      simp [R, hgrad, t, mul_smul]
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun y hy ↦ (hfd y hy).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by decide), contDiffOn_zero.mpr fun x hx ↦ ?_⟩
  have hfd_eq : EqOn (fderiv ℝ (fun z ↦ asympXi g ‖∇ u z‖ * w z))
      (fun y ↦ asympXi g ‖∇ u y‖ • fderiv ℝ w y + R y) Ω :=
    fun y hy ↦ (hfd y hy).fderiv
  refine ContinuousAt.continuousWithinAt
    (ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hfd_eq).symm)
  have hcx := hu.contDiffAt (hΩ.mem_nhds hx)
  have hxi_c : ContinuousAt (fun y ↦ asympXi g ‖∇ u y‖) x :=
    continuousAt_asympXi_norm_grad hg hg'0 hcx
  have hfw_c : ContinuousAt (fderiv ℝ w) x :=
    ((contDiffOn_zero.mp ((contDiffOn_succ_iff_fderiv_of_isOpen hΩ).mp hw).2.2) x hx).continuousAt
      (hΩ.mem_nhds hx)
  refine (hxi_c.smul hfw_c).add ?_
  by_cases hgrad : ∇ u x ≠ 0
  · have hgrad_c : ContinuousAt (∇ u) x := by
      rw [show ∇ u = fun y ↦ WithLp.toLp 2 ![MinimalSurface.partialX u y,
        MinimalSurface.partialY u y] from funext (MinimalSurface.gradient_eq_partials u)]
      have h1 := hx1.continuousOn.continuousAt (hΩ.mem_nhds hx)
      have h2 := hy1.continuousOn.continuousAt (hΩ.mem_nhds hx)
      fun_prop
    have hw_c : ContinuousAt w x := hw.continuousOn.continuousAt (hΩ.mem_nhds hx)
    have hdxi_c : ContinuousAt (fun y ↦ deriv (asympXi g) ‖∇ u y‖) x :=
      ContinuousAt.comp (g := deriv (asympXi g)) (f := fun y : ℝ² ↦ ‖∇ u y‖)
        (continuousAt_deriv_asympXi_of_pos hg (norm_pos_iff.mpr hgrad)) hgrad_c.norm
    have hfn_c := continuousAt_fderiv_norm_gradient_of_ne_zero hΩ hu hx hgrad
    refine ((hw_c.mul hdxi_c).smul hfn_c).congr ?_
    filter_upwards [hgrad_c.eventually_ne hgrad] with y hy
    simp [R, hy]
  · push Not at hgrad
    have hRx : R x = 0 := ite_eq_left hgrad
    rw [ContinuousAt, hRx, tendsto_zero_iff_norm_tendsto_zero]
    have hxxc : ContinuousAt (MinimalSurface.partialXX u) x := hxx_on.continuousAt (hΩ.mem_nhds hx)
    have hxyc : ContinuousAt (MinimalSurface.partialXY u) x := hxy_on.continuousAt (hΩ.mem_nhds hx)
    have hyyc : ContinuousAt (MinimalSurface.partialYY u) x := hyy_on.continuousAt (hΩ.mem_nhds hx)
    have hgrad_c : ContinuousAt (∇ u) x := by
      rw [show ∇ u = fun y ↦ WithLp.toLp 2 ![MinimalSurface.partialX u y,
        MinimalSurface.partialY u y] from funext (MinimalSurface.gradient_eq_partials u)]
      have h1 := hx1.continuousOn.continuousAt (hΩ.mem_nhds hx)
      have h2 := hy1.continuousOn.continuousAt (hΩ.mem_nhds hx)
      fun_prop
    have hsec_within : ContinuousWithinAt (secondDeriv g) (Ici 0) ‖∇ u x‖ :=
      continuousOn_secondDeriv hg ‖∇ u x‖ (norm_nonneg _)
    have hsec_c : ContinuousAt (fun y ↦ secondDeriv g ‖∇ u y‖) x :=
      hsec_within.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hgrad_c.norm (Eventually.of_forall fun _ ↦ norm_nonneg _))
    let B : ℝ² → ℝ := fun y ↦
      (|MinimalSurface.partialXX u y| + 2 * |MinimalSurface.partialXY u y| +
        |MinimalSurface.partialYY u y|) * |secondDeriv g ‖∇ u y‖ - asympXi g ‖∇ u y‖|
    have hB_lim : Tendsto B (𝓝 x) (𝓝 0) := by
      have hsub0 : secondDeriv g ‖∇ u x‖ - asympXi g ‖∇ u x‖ = 0 := by
        simp [hgrad]
      have hlim : Tendsto B (𝓝 x) (𝓝
          ((|MinimalSurface.partialXX u x| + 2 * |MinimalSurface.partialXY u x| +
            |MinimalSurface.partialYY u x|) * |secondDeriv g ‖∇ u x‖ - asympXi g ‖∇ u x‖|)) :=
        ((hxxc.abs.add (continuousAt_const.mul hxyc.abs)).add hyyc.abs).mul
          (hsec_c.sub hxi_c).abs
      simpa [hsub0] using hlim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB_lim
    filter_upwards [hΩ.mem_nhds hx] with y hy
    by_cases hy_grad : ∇ u y = 0
    · simp [R, hy_grad, B]
    · simp only [R, hy_grad, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_mul]
      set t := ‖∇ u y‖
      have ht : 0 < t := norm_pos_iff.mpr hy_grad
      have h1 : |w y| * |deriv (asympXi g) t| ≤ |secondDeriv g t - asympXi g t| := by
        calc |w y| * |deriv (asympXi g) t|
            ≤ t * |deriv (asympXi g) t| :=
              mul_le_mul_of_nonneg_right (hw_le y) (abs_nonneg _)
          _ = |t * deriv (asympXi g) t| := by rw [abs_mul, abs_of_pos ht]
          _ = |secondDeriv g t - asympXi g t| := by rw [t_mul_deriv_asympXi_eq hg ht]
      have h2 := norm_fderiv_norm_gradient_le (hu.contDiffAt (hΩ.mem_nhds hy)) hy_grad
      calc |w y| * |deriv (asympXi g) t| * ‖fderiv ℝ (fun z ↦ ‖∇ u z‖) y‖
          ≤ |secondDeriv g t - asympXi g t| *
              (|MinimalSurface.partialXX u y| + 2 * |MinimalSurface.partialXY u y| +
                |MinimalSurface.partialYY u y|) :=
            mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)
        _ = B y := by simp [B, t, mul_comm]

/-- `C¹` regularity of `x ↦ g(|∇u(x)|)` on an open set `Ω` when `g ∈ C²([0, ∞))`, `g'(0) = 0`,
and `u ∈ C²(Ω)`. -/
private theorem contDiffOn_one_comp_norm_grad {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) {u : ℝ² → ℝ} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    ContDiffOn ℝ 1 (fun x ↦ g ‖∇ u x‖) Ω := by
  obtain ⟨hx1, hy1⟩ := MinimalSurface.contDiffOn_partials_of_isOpen hΩ hu (m := 1) (by norm_num)
  obtain ⟨hxx_on, hxy_on, hyy_on⟩ := continuousOn_secondPartials hΩ hu
  let F : ℝ² → (ℝ² →L[ℝ] ℝ) := fun y ↦
    (asympXi g ‖∇ u y‖ * (MinimalSurface.partialX u y * MinimalSurface.partialXX u y +
      MinimalSurface.partialY u y * MinimalSurface.partialXY u y)) •
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    (asympXi g ‖∇ u y‖ * (MinimalSurface.partialX u y * MinimalSurface.partialXY u y +
      MinimalSurface.partialY u y * MinimalSurface.partialYY u y)) •
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hfd : ∀ y ∈ Ω, HasFDerivAt (fun z ↦ g ‖∇ u z‖) (F y) y := by
    intro y hy
    have hcy := hu.contDiffAt (hΩ.mem_nhds hy)
    by_cases hgrad : ∇ u y = 0
    · have hux0 : MinimalSurface.partialX u y = 0 := by
        rw [MinimalSurface.partialX_eq_gradient, hgrad]; simp
      have huy0 : MinimalSurface.partialY u y = 0 := by
        rw [MinimalSurface.partialY_eq_gradient, hgrad]; simp
      convert hasFDerivAt_comp_norm_of_grad_eq_zero hg hg'0 hcy hgrad using 1
      simp [F, hux0, huy0]
    · set t := ‖∇ u y‖
      have ht : 0 < t := norm_pos_iff.mpr hgrad
      have hg1 := hasDerivAt_firstDeriv_of_pos hg ht
      have hnorm_hd := hasFDerivAt_norm_gradient hcy hgrad
      have hcomp : HasFDerivAt (fun z : ℝ² ↦ g ‖∇ u z‖)
          (firstDeriv g t • fderiv ℝ (fun z : ℝ² ↦ ‖∇ u z‖) y) y := by
        simpa only [Function.comp_def] using
          HasDerivAt.comp_hasFDerivAt y hg1 hnorm_hd.differentiableAt.hasFDerivAt
      convert hcomp using 1
      ext v
      rw [hnorm_hd.fderiv]
      simp only [F, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
        asympXi_of_ne_zero g ht.ne', t]
      ring
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun y hy ↦ (hfd y hy).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by decide), contDiffOn_zero.mpr fun x hx ↦ ?_⟩
  have hfd_eq : EqOn (fderiv ℝ (fun z ↦ g ‖∇ u z‖)) F Ω := fun y hy ↦ (hfd y hy).fderiv
  refine ContinuousAt.continuousWithinAt
    (ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hfd_eq).symm)
  have hxi_c := continuousAt_asympXi_norm_grad hg hg'0 (hu.contDiffAt (hΩ.mem_nhds hx))
  have hxc := hx1.continuousOn.continuousAt (hΩ.mem_nhds hx)
  have hyc := hy1.continuousOn.continuousAt (hΩ.mem_nhds hx)
  have hxxc := hxx_on.continuousAt (hΩ.mem_nhds hx)
  have hxyc := hxy_on.continuousAt (hΩ.mem_nhds hx)
  have hyyc := hyy_on.continuousAt (hΩ.mem_nhds hx)
  exact ((hxi_c.mul ((hxc.mul hxxc).add (hyc.mul hxyc))).smul continuousAt_const).add
    ((hxi_c.mul ((hxc.mul hxyc).add (hyc.mul hyyc))).smul continuousAt_const)

/-- All six coefficient functions of `N̂ ∧ dX = (α, β, γ)` are `C¹` on any open set `Ω ⊆ ℝ²`
whenever `g ∈ C²([0, ∞))`, `g'(0) = 0`, and `u ∈ C²(Ω)`. -/
theorem contDiffOn_one_muCrossForm_coeffs {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) {u : ℝ² → ℝ} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    ContDiffOn ℝ 1 (alphaCoeffX g u) Ω ∧ ContDiffOn ℝ 1 (alphaCoeffY g u) Ω ∧
      ContDiffOn ℝ 1 (betaCoeffX g u) Ω ∧ ContDiffOn ℝ 1 (betaCoeffY g u) Ω ∧
      ContDiffOn ℝ 1 (fun x ↦ asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x) Ω ∧
      ContDiffOn ℝ 1 (fun x ↦ asympXi g ‖∇ u x‖ * MinimalSurface.partialY u x) Ω := by
  obtain ⟨hx1, hy1⟩ := MinimalSurface.contDiffOn_partials_of_isOpen hΩ hu (m := 1) (by norm_num)
  have hA := contDiffOn_one_asympXi_mul hg hg'0 hΩ hu hx1 fun y ↦ by
    rw [MinimalSurface.partialX_eq_gradient]
    exact PiLp.norm_apply_le (∇ u y) 0
  have hB := contDiffOn_one_asympXi_mul hg hg'0 hΩ hu hy1 fun y ↦ by
    rw [MinimalSurface.partialY_eq_gradient]
    exact PiLp.norm_apply_le (∇ u y) 1
  have hG := contDiffOn_one_comp_norm_grad hg hg'0 hΩ hu
  refine ⟨?_, ?_, ?_, ?_, hA, hB⟩
  · have heq : alphaCoeffX g u =
        fun x ↦ -((asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x) *
          MinimalSurface.partialY u x) := by
      ext x; simp [alphaCoeffX]
    rw [heq]
    exact (hA.mul hy1).neg
  · have heq : alphaCoeffY g u =
        fun x ↦ -(g ‖∇ u x‖ - (asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x) *
          MinimalSurface.partialX u x) := by
      ext x; rw [alphaCoeffY_eq hg'0]; ring
    rw [heq]
    exact (hG.sub (hA.mul hx1)).neg
  · have heq : betaCoeffX g u =
        fun x ↦ g ‖∇ u x‖ - (asympXi g ‖∇ u x‖ * MinimalSurface.partialY u x) *
          MinimalSurface.partialY u x := by
      ext x; rw [betaCoeffX_eq hg'0]; ring
    rw [heq]
    exact hG.sub (hB.mul hy1)
  · exact hA.mul hy1

end Papers.arxiv_2102_08714
