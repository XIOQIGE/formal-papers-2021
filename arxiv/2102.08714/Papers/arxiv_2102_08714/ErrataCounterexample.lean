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

public import «Papers».arxiv_2102_08714.AsymptoticConformal

/-!
# Counterexamples for Formalization Divergences (`arXiv:2102.08714v1`)

Provides compiling Lean counterexamples on genuine paper objects verifying the three
formalization notes recorded in `Papers/arxiv_2102_08714/README.md` (`## Formalization Notes`):

1. **Sign convention in `\eqref{param 2}`–`\eqref{param 4}` and `\eqref{cor 6}` (Section 1, lines
   424–427; Section 4, lines 752–770)**:
   For the minimal surface energy `gMin(t) = √(1 + t²)` (`Example \ref{ex example 1}`) and the
   flat solution `u ≡ 0` on `ℝ²` (`isMuSurfaceOn_gMin_zero`), the conjugate surface
   `X^*(x, y) = (y, -x, 0)` satisfies `-dX^* = N̂ ∧ dX` (`\eqref{main 7}`). With the sign printed in
   `\eqref{param 2}` (`∇E₀ = (b, -a)`), `D²E₀ = -I₂` is negative definite (contradicting
   Proposition `\ref{param prop 1}`, `erratum_param2_printed_hessian_negDef`) and
   `Λ₀(x, y) = (x, y) + (b(x, y), -a(x, y)) = (0, 0)` collapses all of `ℝ²` to the origin
   (`erratum_param2_printed_sign_collapses`). With the corrected sign `∇E = (-b, a)`, `D²E = I₂ > 0`
   and `Λ(x, y) = (2x, 2y)` is a global diffeomorphism (`corrected_param2_sign_expands`).
2. **Endpoint bound on `h(t) = 1 - g'(t)` in Remark `\ref{cor rem 1}` (iv) (line 403)**:
   For `gMin` (`Example \ref{ex example 1}`), `h(0) = 1 - gMin'(0) = 1`, violating the strict
   upper inequality `h(t) < 1` stated in Remark `\ref{cor rem 1}` (iv); the sharp range on
   `[0, ∞)` is `0 < h(t) ≤ 1` (`MuEnergyDensity.asympDefectH_bounds`).
3. **Omitted `+ϑ(|∇u|)` term in Proposition `\ref{conform prop 1}` and `\eqref{conform 4}`
   (Section 4, lines 821, 848–851)**:
   For the normalized `μ`-elliptic energy `g₄(t) = t + (1 / 2)(1 + t)⁻²`
   (`Example \ref{ex example 2}`, `μ = 4 > 2`) and the flat solution `u ≡ 0` on `ℝ²`, the potential
   `E(x, y) = (x² + y²) / 4` satisfies `D²E = (1 / 2) I₂` (`∂_xx E = φ₁`, `∂_xy E = φ₂`,
   `∂_yy E = ψ₂ = -alphaCoeffY`), so at `x = (0, 0)` we have
   `det DΛ(0) = (1 + 1 / 2)² = 9 / 4 < 4 = 1 + Ξ₄(0)(1 + 0²)`, refuting the printed lower bound
   `det DΛ ≥ 1 + Ξ(|∇u|)(1 + |∇u|²)`. Including the omitted `+ϑ(|∇u|)` term gives the sharp true
   bound `det DΛ ≥ 1 + Ξ(|∇u|)|∇u|² + (g(|∇u|) - |∇u| g'(|∇u|))` (`det_jacobian_paramMap_ge`).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2102_08714

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Erratum 1: Sign convention in `\eqref{param 2}`–`\eqref{param 3}` -/

/-- The flat minimal surface `u ≡ 0` solves the `gMin`-surface equation on `ℝ²`. -/
theorem isMuSurfaceOn_gMin_zero : IsMuSurfaceOn gMin (fun _ : ℝ² ↦ (0 : ℝ)) univ := by
  simpa using isMuSurfaceOn_affine gMin 0 0 0 univ isOpen_univ

/-- The conjugate surface `X^*(x, y) = (y, -x, 0)` for `g = gMin` and `u ≡ 0` on `ℝ²`. -/
noncomputable def flatConjugateSurface (x : ℝ²) : ℝ³ :=
  WithLp.toLp 2 ![x 1, -x 0, 0]

/-- `flatConjugateSurface` satisfies the conjugate surface system `-dX^* = N̂ ∧ dX`
(`\eqref{main 7}`) for `gMin` and `u ≡ 0` on `ℝ²`. -/
theorem isConjugateSurface_flat :
    IsConjugateSurface gMin (fun _ : ℝ² ↦ (0 : ℝ)) flatConjugateSurface univ := by
  have hxi0 : asympXi gMin 0 = 1 := by
    rw [asympXi_gMin le_rfl]; norm_num
  have hvt0 : asympVartheta gMin 0 = 0 := by
    rw [asympVartheta_def, sub_mul_firstDeriv_gMin le_rfl, asympXi_gMin le_rfl]; norm_num
  have ha_eq : (fun y : ℝ² ↦ flatConjugateSurface y 0) =
      fun y : ℝ² ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y := funext fun _ ↦ rfl
  have hb_eq : (fun y : ℝ² ↦ flatConjugateSurface y 1) =
      fun y : ℝ² ↦ -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y := funext fun _ ↦ rfl
  have hc_eq : (fun y : ℝ² ↦ flatConjugateSurface y 2) = fun _ : ℝ² ↦ (0 : ℝ) :=
    funext fun _ ↦ rfl
  refine ⟨?_, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [show flatConjugateSurface = fun x ↦ WithLp.toLp 2 ![x 1, -x 0, 0] from rfl]
    let toLp3 : (Fin 3 → ℝ) →L[ℝ] ℝ³ :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine toLp3.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.neg
    · exact contDiffOn_const
  · rw [ha_eq, MinimalSurface.partialX_def, MinimalSurface.partialY_def,
      ContinuousLinearMap.fderiv]
    simp [alphaCoeffX, alphaCoeffY, hxi0, hvt0, PiLp.proj_apply]
  · rw [hb_eq, MinimalSurface.partialX_def, MinimalSurface.partialY_def,
      show (fun y : ℝ² ↦ -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y) =
        -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) from rfl,
      fderiv_neg, ContinuousLinearMap.fderiv]
    simp [betaCoeffX, betaCoeffY, hxi0, hvt0, PiLp.proj_apply]
  · rw [hc_eq]
    simp

/-- Counterexample for `\eqref{param 2}`–`\eqref{param 3}`: with the printed formula
`Λ₀(x, y) = (x, y) + (b(x, y), -a(x, y))` for `X^* = (a, b, c) = flatConjugateSurface`,
`Λ₀(x, y) = 0` for every `(x, y) ∈ ℝ²` (collapsing `ℝ²` to a single point, so `Λ₀` is neither
injective nor a diffeomorphism). -/
theorem erratum_param2_printed_sign_collapses (x : ℝ²) :
    WithLp.toLp 2 ![x 0 + flatConjugateSurface x 1, x 1 - flatConjugateSurface x 0] = 0 := by
  ext i
  fin_cases i <;> simp [flatConjugateSurface]

/-- With the corrected sign `Λ(x, y) = (x, y) + (-b(x, y), a(x, y))`, the same conjugate
surface `flatConjugateSurface` yields `Λ(x) = 2 • x`, a global diffeomorphism of `ℝ²`. -/
theorem corrected_param2_sign_expands (x : ℝ²) :
    WithLp.toLp 2 ![x 0 - flatConjugateSurface x 1, x 1 + flatConjugateSurface x 0] =
      (2 : ℝ) • x := by
  ext i
  fin_cases i <;> simp [flatConjugateSurface, two_mul]

/-- Counterexample for `\eqref{param 2}`–`\eqref{param 4}` and Proposition `\ref{param prop 1}`:
with the printed sign `∇E₀ = (b, -a)` for `X^* = (a, b, c) = flatConjugateSurface` (`g = gMin`,
`u ≡ 0`), the potential `E₀(x, y) = -(x² + y²) / 2` satisfies `∂_x E₀ = b`, `∂_y E₀ = -a`, and
`D²E₀(x)(η, η) = -‖η‖² < 0` for all `η ≠ 0` (negative definite rather than positive definite),
whereas `E(x, y) = (x² + y²) / 2` (`∇E = (-b, a)`) satisfies `D²E(x)(η, η) = ‖η‖² > 0`. -/
theorem erratum_param2_printed_hessian_negDef (x η : ℝ²) (hη : η ≠ 0) :
    let E₀ : ℝ² → ℝ := fun z ↦ -(1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2)
    let E : ℝ² → ℝ := fun z ↦ (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2)
    MinimalSurface.partialX E₀ x = flatConjugateSurface x 1 ∧
      MinimalSurface.partialY E₀ x = -flatConjugateSurface x 0 ∧
      fderiv ℝ (fderiv ℝ E₀) x η η = -‖η‖ ^ 2 ∧
      fderiv ℝ (fderiv ℝ E₀) x η η < 0 ∧
      MinimalSurface.partialX E x = -flatConjugateSurface x 1 ∧
      MinimalSurface.partialY E x = flatConjugateSurface x 0 ∧
      fderiv ℝ (fderiv ℝ E) x η η = ‖η‖ ^ 2 ∧
      0 < fderiv ℝ (fderiv ℝ E) x η η := by
  dsimp only
  let p₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let L₀ : ℝ² →L[ℝ] (ℝ² →L[ℝ] ℝ) := (-p₀).smulRight p₀ + (-p₁).smulRight p₁
  let L : ℝ² →L[ℝ] (ℝ² →L[ℝ] ℝ) := p₀.smulRight p₀ + p₁.smulRight p₁
  have hfE₀ : fderiv ℝ (fun z : ℝ² ↦ -(1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2)) = L₀ := by
    refine funext fun z ↦ HasFDerivAt.fderiv ?_
    have hp₀ := p₀.hasFDerivAt (x := z)
    have hp₁ := p₁.hasFDerivAt (x := z)
    refine (((hp₀.pow 2).add (hp₁.pow 2)).const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_
    ext v
    simp [L₀, p₀, p₁]
    ring
  have hfE : fderiv ℝ (fun z : ℝ² ↦ (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2)) = L := by
    refine funext fun z ↦ HasFDerivAt.fderiv ?_
    have hp₀ := p₀.hasFDerivAt (x := z)
    have hp₁ := p₁.hasFDerivAt (x := z)
    refine (((hp₀.pow 2).add (hp₁.pow 2)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp [L, p₀, p₁]
    ring
  have hhessE₀ :
      fderiv ℝ (fderiv ℝ (fun z : ℝ² ↦ -(1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2))) x η η =
        -‖η‖ ^ 2 := by
    rw [hfE₀, L₀.fderiv, EuclideanSpace.real_norm_sq_eq]
    simp [L₀, p₀, p₁]
    ring
  have hhessE :
      fderiv ℝ (fderiv ℝ (fun z : ℝ² ↦ (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2))) x η η =
        ‖η‖ ^ 2 := by
    rw [hfE, L.fderiv, EuclideanSpace.real_norm_sq_eq]
    simp [L, p₀, p₁]
    ring
  have hη_pos : 0 < ‖η‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hη)
  refine ⟨?_, ?_, hhessE₀, by rw [hhessE₀]; exact neg_lt_zero.mpr hη_pos, ?_, ?_, hhessE,
    by rw [hhessE]; exact hη_pos⟩
  · rw [MinimalSurface.partialX_def, hfE₀]
    simp [L₀, p₀, p₁, flatConjugateSurface]
  · rw [MinimalSurface.partialY_def, hfE₀]
    simp [L₀, p₀, p₁, flatConjugateSurface]
  · rw [MinimalSurface.partialX_def, hfE]
    simp [L, p₀, p₁, flatConjugateSurface]
  · rw [MinimalSurface.partialY_def, hfE]
    simp [L, p₀, p₁, flatConjugateSurface]

/-! ### Erratum 2: Endpoint value `h(0) = 1` in Remark `\ref{cor rem 1}` (iv) -/

/-- Counterexample for Remark `\ref{cor rem 1}` (iv) (`h(t) < 1`): for `gMin`, `h(0) = 1`,
so `¬ (gMin.asympDefectH 0 < 1)`. -/
theorem erratum_corRem1_h_at_zero :
    gMin.asympDefectH 0 = 1 ∧ ¬ gMin.asympDefectH 0 < 1 := by
  have h0 : gMin.asympDefectH 0 = 1 := by
    rw [asympDefectH_gMin le_rfl]; norm_num
  exact ⟨h0, by linarith⟩

/-! ### Erratum 3: Omitted `+ϑ(|∇u|)` term in Proposition `\ref{conform prop 1}` -/

private theorem hasFDerivAt_quadPotential (x : ℝ²) :
    HasFDerivAt (fun y : ℝ² ↦ (1 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2))
      (((1 / 2 : ℝ) * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        ((1 / 2 : ℝ) * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  refine (((hp0.pow 2).add (hp1.pow 2)).const_mul (1 / 4 : ℝ)).congr_fderiv ?_
  ext v
  simp [PiLp.proj_apply]
  ring

/-- Counterexample for Proposition `\ref{conform prop 1}` (`det DΛ ≥ 1 + Ξ(|∇u|)(1 + |∇u|²)`):
for the normalized `μ`-elliptic energy `g₄` (`μ = 4 > 2`), the flat solution `u ≡ 0` on `ℝ²`,
and the potential `E(x, y) = (x² + y²) / 4` satisfying `∂_xx E = φ₁`, `∂_xy E = φ₂`, and
`∂_yy E = ψ₂` (in Lean, `-alphaCoeffY`), at `x = (0, 0)` we have
`det DΛ(0) = 9 / 4 < 4 = 1 + Ξ₄(0)(1 + 0²)`. -/
theorem erratum_conformProp1_jacobian_bound (h4 : (2 : ℝ) < 4) :
    let g4 := gMu 4 h4
    let u : ℝ² → ℝ := fun _ ↦ 0
    let E : ℝ² → ℝ := fun x ↦ (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)
    g4.IsNormalized ∧ IsMuSurfaceOn g4 u univ ∧
      MinimalSurface.partialXX E 0 = betaCoeffX g4 u 0 ∧
      MinimalSurface.partialXY E 0 = betaCoeffY g4 u 0 ∧
      MinimalSurface.partialYY E 0 = -alphaCoeffY g4 u 0 ∧
      (1 + MinimalSurface.partialXX E 0) * (1 + MinimalSurface.partialYY E 0) -
        MinimalSurface.partialXY E 0 ^ 2 = 9 / 4 ∧
      1 + asympXi g4 ‖∇ u 0‖ * (1 + ‖∇ u 0‖ ^ 2) = 4 ∧
      ¬ (1 + asympXi g4 ‖∇ u 0‖ * (1 + ‖∇ u 0‖ ^ 2) ≤
        (1 + MinimalSurface.partialXX E 0) * (1 + MinimalSurface.partialYY E 0) -
          MinimalSurface.partialXY E 0 ^ 2) := by
  dsimp only
  have hxi0 : asympXi (gMu 4 h4) 0 = 3 := by
    rw [asympXi_zero]
    have hcont : ContinuousWithinAt (secondDeriv (gMu 4 h4)) (Ioi 0) 0 :=
      (continuousOn_secondDeriv (gMu 4 h4).contDiffOn 0 le_rfl).mono Ioi_subset_Ici_self
    have hlim : Tendsto (fun t : ℝ ↦ (4 - 1 : ℝ) * (1 + t) ^ (-4 : ℝ)) (𝓝[>] 0) (𝓝 3) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (4 - 1 : ℝ) * (1 + t) ^ (-4 : ℝ)) 0 :=
        continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (by norm_num)))
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2
      norm_num
    have heq : EqOn (secondDeriv (gMu 4 h4))
        (fun t : ℝ ↦ (4 - 1 : ℝ) * (1 + t) ^ (-4 : ℝ)) (Ioi 0) :=
      fun t (ht : 0 < t) ↦ by
        rw [secondDeriv_eq_deriv_deriv ht, show ((gMu 4 h4 : MuEnergyDensity) : ℝ → ℝ) =
          gMuFun 4 from rfl, deriv_deriv_gMuFun h4.ne' ht]
    exact tendsto_nhds_unique hcont
      (hlim.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq.symm))
  have hg4_0 : (gMu 4 h4) 0 = 1 / 2 := by
    rw [show ((gMu 4 h4 : MuEnergyDensity) : ℝ → ℝ) = gMuFun 4 from rfl, gMuFun]; norm_num
  have hvt0 : asympVartheta (gMu 4 h4) 0 = -5 / 2 := by
    rw [asympVartheta_def, hg4_0, hxi0]; ring
  have hEx_eq : MinimalSurface.partialX (fun x : ℝ² ↦ (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)) =
      fun x : ℝ² ↦ (1 / 2 : ℝ) * x 0 := by
    ext x
    rw [MinimalSurface.partialX_def, (hasFDerivAt_quadPotential x).fderiv]
    simp [PiLp.proj_apply]
  have hEy_eq : MinimalSurface.partialY (fun x : ℝ² ↦ (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)) =
      fun x : ℝ² ↦ (1 / 2 : ℝ) * x 1 := by
    ext x
    rw [MinimalSurface.partialY_def, (hasFDerivAt_quadPotential x).fderiv]
    simp [PiLp.proj_apply]
  have hExx0 : MinimalSurface.partialXX (fun x : ℝ² ↦ (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)) 0 =
      1 / 2 := by
    rw [MinimalSurface.partialXX_def, hEx_eq, MinimalSurface.partialX_def]
    have hd : HasFDerivAt (fun x : ℝ² ↦ (1 / 2 : ℝ) * x 0)
        ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul (1 / 2 : ℝ)
    rw [hd.fderiv]
    simp [PiLp.proj_apply]
  have hExy0 : MinimalSurface.partialXY (fun x : ℝ² ↦ (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)) 0 = 0 := by
    rw [MinimalSurface.partialXY_def, hEx_eq, MinimalSurface.partialY_def]
    have hd : HasFDerivAt (fun x : ℝ² ↦ (1 / 2 : ℝ) * x 0)
        ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul (1 / 2 : ℝ)
    rw [hd.fderiv]
    simp [PiLp.proj_apply]
  have hEyy0 : MinimalSurface.partialYY (fun x : ℝ² ↦ (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)) 0 =
      1 / 2 := by
    rw [MinimalSurface.partialYY_def, hEy_eq, MinimalSurface.partialY_def]
    have hd : HasFDerivAt (fun x : ℝ² ↦ (1 / 2 : ℝ) * x 1)
        ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul (1 / 2 : ℝ)
    rw [hd.fderiv]
    simp [PiLp.proj_apply]
  have hu_sol : IsMuSurfaceOn (gMu 4 h4) (fun _ : ℝ² ↦ (0 : ℝ)) univ := by
    simpa using isMuSurfaceOn_affine (gMu 4 h4) 0 0 0 univ isOpen_univ
  refine ⟨isNormalized_gMu h4, hu_sol, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hExx0.trans (by simp [betaCoeffX, hxi0, hvt0]; norm_num)
  · exact hExy0.trans (by simp [betaCoeffY])
  · exact hEyy0.trans (by simp [alphaCoeffY, hxi0, hvt0]; norm_num)
  · rw [hExx0, hExy0, hEyy0]; norm_num
  · simp [hxi0]; norm_num
  · rw [hExx0, hExy0, hEyy0]; simp [hxi0]; norm_num

end Papers.arxiv_2102_08714
