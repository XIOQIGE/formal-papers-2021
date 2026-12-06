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

public import «Papers».arxiv_2102_08714.PotentialParam
public import «Papers».arxiv_2102_08714.EnergyExamples
public import PaperLib.Geometry.DifferentialGeometry.BonnetAssociate

/-!
# Asymptotically Conformal Parametrization `χ` and Corollary `\ref{corollary 1}`

Formalizes the asymptotic conformality analysis of Section 1 (Corollary `\ref{corollary 1}`,
`\eqref{cor 6}`–`\eqref{cor 10}`) and Section 4 (`\eqref{conform 6}`–`\eqref{conform 12}`, Lemma
`\ref{conform lem 1}`, Example `\ref{conform example 2}`, Corollary `\ref{conform cor 1}`) of
Bildhauer–Fuchs (`arXiv:2102.08714`):

- `asympParam`, `contDiffOn_asympParam`, `injOn_asympParam`, `asympParam_image_eq_graph`:
  the reparametrization $\chi(\tilde{x}, \tilde{y}) = (\Lambda^{-1}(\tilde{x}, \tilde{y}),
  u(\Lambda^{-1}(\tilde{x}, \tilde{y})))$ (`\eqref{cor 7}`), its $C^1$ regularity, injectivity,
  and bijective image onto $\mathrm{graph}(u)$.
- `fderiv_asympParam_partials`: computation of $D(\Lambda^{-1})$ (`\eqref{conform 6}`),
  $D(u \circ \Lambda^{-1})$ (`\eqref{conform 7}`), and $D\chi = (\det D\Lambda)^{-1}(X \; Y)$
  (`\eqref{conform 8}`).
- `asympConformError` ($\Theta(t)$), `asympConformError_eq_tildeTheta` (`\eqref{conform 9}`–
  `\eqref{conform 12}`), `asympConform_inner_partials`, and `asympConform_norm_sq_diff_partials`
  (Lemma `\ref{conform lem 1}`).
- `asympConformError_gMin` and `isConformalAt_asympParam_gMin` (Example `\ref{conform example 2}`:
  $\Theta_{\min}(t) = 0$ and `ParametricSurface.IsConformalAt`).
- `asympConformError_decay`, `asympConformError_shiftNormalize_unitSlopeNormalize`, and
  `asympConformError_general_decay_of_hasMuDecay` (Corollary `\ref{conform cor 1}` /
  `\eqref{cor 10}`, for all $t > 0$).
- `asympConformalParam_of_isMuSurfaceOn` and `asympConformalParam_of_isMuSurfaceOn_general`
  (Corollary `\ref{corollary 1}`), together with non-degenerate joint-hypothesis witnesses
  (`asympConformalParam_scherk_witness`, `asympConformalParam_gMu_witness`,
  `asympConformalParam_gHatMu_three_witness`).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2102_08714

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Asymptotic parametrization `χ` and partial derivatives -/

/-- Reparametrization `χ(x̃, ỹ) = (Λ⁻¹(x̃, ỹ), u(Λ⁻¹(x̃, ỹ)))` (`\eqref{cor 7}`). -/
noncomputable def asympParam (ΛInv : ℝ² → ℝ²) (u : ℝ² → ℝ) (y : ℝ²) : ℝ³ :=
  TauCeti.graphImmersion u (ΛInv y)

/-- Unfolding identity for `asympParam`. -/
theorem asympParam_def (ΛInv : ℝ² → ℝ²) (u : ℝ² → ℝ) (y : ℝ²) :
    asympParam ΛInv u y = TauCeti.graphImmersion u (ΛInv y) := rfl

private theorem asympParam_apply (ΛInv : ℝ² → ℝ²) (u : ℝ² → ℝ) (y : ℝ²) (i : Fin 3) :
    asympParam ΛInv u y i = (![ΛInv y 0, ΛInv y 1, u (ΛInv y)] : Fin 3 → ℝ) i := by
  rw [asympParam_def, TauCeti.graphImmersion_def]
  fin_cases i
  · exact @Fin.snoc_castSucc 2 (fun _ ↦ ℝ) (u (ΛInv y)) (ΛInv y).ofLp 0
  · exact @Fin.snoc_castSucc 2 (fun _ ↦ ℝ) (u (ΛInv y)) (ΛInv y).ofLp 1
  · exact @Fin.snoc_last 2 (fun _ ↦ ℝ) (u (ΛInv y)) (ΛInv y).ofLp

/-- `χ = (Λ⁻¹, u ∘ Λ⁻¹)` is `C¹` on `G = Λ(Ω)` whenever `u ∈ C²(Ω)` and `Λ⁻¹ : G → Ω` is `C¹`. -/
theorem contDiffOn_asympParam {u : ℝ² → ℝ} {E : ℝ² → ℝ} {ΛInv : ℝ² → ℝ²} {Ω : Set ℝ²}
    (hu : ContDiffOn ℝ 2 u Ω) (hΛInv_c1 : ContDiffOn ℝ 1 ΛInv (paramMap E '' Ω))
    (hΛInv_maps : ∀ y ∈ paramMap E '' Ω, ΛInv y ∈ Ω) :
    ContDiffOn ℝ 1 (asympParam ΛInv u) (paramMap E '' Ω) := by
  have hΛInv_pi : ContDiffOn ℝ 1
      (fun y : ℝ² ↦ (WithLp.equiv 2 (Fin 2 → ℝ)) (ΛInv y)) (paramMap E '' Ω) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      hΛInv_c1
  have h0 : ContDiffOn ℝ 1 (fun y : ℝ² ↦ ΛInv y 0) (paramMap E '' Ω) :=
    contDiffOn_pi.mp hΛInv_pi 0
  have h1 : ContDiffOn ℝ 1 (fun y : ℝ² ↦ ΛInv y 1) (paramMap E '' Ω) :=
    contDiffOn_pi.mp hΛInv_pi 1
  have h2 : ContDiffOn ℝ 1 (fun y : ℝ² ↦ u (ΛInv y)) (paramMap E '' Ω) :=
    (hu.of_le one_le_two).comp hΛInv_c1 hΛInv_maps
  have hvec : ContDiffOn ℝ 1
      (fun y : ℝ² ↦ (![ΛInv y 0, ΛInv y 1, u (ΛInv y)] : Fin 3 → ℝ)) (paramMap E '' Ω) :=
    contDiffOn_pi.mpr fun i : Fin 3 ↦ by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  have heq : asympParam ΛInv u =
      (WithLp.toLp 2 : (Fin 3 → ℝ) → ℝ³) ∘
        (fun y : ℝ² ↦ (![ΛInv y 0, ΛInv y 1, u (ΛInv y)] : Fin 3 → ℝ)) := by
    ext y i
    exact asympParam_apply ΛInv u y i
  rw [heq]
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    hvec

/-- `χ = (Λ⁻¹, u ∘ Λ⁻¹)` is injective on `G = Λ(Ω)` whenever `Λ ∘ Λ⁻¹ = id` on `G`. -/
theorem injOn_asympParam (u : ℝ² → ℝ) {E : ℝ² → ℝ} {ΛInv : ℝ² → ℝ²} {Ω : Set ℝ²}
    (hΛInv_right : ∀ y ∈ paramMap E '' Ω, paramMap E (ΛInv y) = y) :
    Set.InjOn (asympParam ΛInv u) (paramMap E '' Ω) := by
  intro y₁ hy₁ y₂ hy₂ heq
  have hΛInv_eq : ΛInv y₁ = ΛInv y₂ := by
    ext i
    fin_cases i
    · have h0 := congrArg (fun z : ℝ³ ↦ z 0) heq
      rwa [asympParam_apply, asympParam_apply] at h0
    · have h1 := congrArg (fun z : ℝ³ ↦ z 1) heq
      rwa [asympParam_apply, asympParam_apply] at h1
  calc y₁ = paramMap E (ΛInv y₁) := (hΛInv_right y₁ hy₁).symm
    _ = paramMap E (ΛInv y₂) := by rw [hΛInv_eq]
    _ = y₂ := hΛInv_right y₂ hy₂

/-- `χ = (Λ⁻¹, u ∘ Λ⁻¹)` maps `G = Λ(Ω)` bijectively onto `graph(u)` (`\eqref{cor 7}`). -/
theorem asympParam_image_eq_graph (u : ℝ² → ℝ) {E : ℝ² → ℝ} {ΛInv : ℝ² → ℝ²} {Ω : Set ℝ²}
    (hΛInv_left : ∀ x ∈ Ω, ΛInv (paramMap E x) = x)
    (hΛInv_right : ∀ y ∈ paramMap E '' Ω, paramMap E (ΛInv y) = y) :
    asympParam ΛInv u '' (paramMap E '' Ω) = TauCeti.graphImmersion u '' Ω := by
  have hbij : Set.BijOn (asympParam ΛInv u) (paramMap E '' Ω) (TauCeti.graphImmersion u '' Ω) := by
    refine ⟨?_, injOn_asympParam u hΛInv_right, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [asympParam_def, hΛInv_left x hx]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨paramMap E x, ⟨x, hx, rfl⟩, ?_⟩
      rw [asympParam_def, hΛInv_left x hx]
  exact hbij.image_eq

/-- Partial derivatives of `χ = (Λ⁻¹, u ∘ Λ⁻¹)` at `y = Λ(x)` (`\eqref{conform 6}`–
`\eqref{conform 8}`): `∂_{x̃} χ(Λ(x)) = (det DΛ(x))⁻¹ X(x)` and
`∂_{ỹ} χ(Λ(x)) = (det DΛ(x))⁻¹ Y(x)`. -/
theorem fderiv_asympParam_partials {g : ℝ → ℝ} (hg'0 : firstDeriv g 0 = 0)
    {u E : ℝ² → ℝ} {ΛInv : ℝ² → ℝ²} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hE : ContDiffOn ℝ 2 E Ω)
    (hExx : ∀ z ∈ Ω, MinimalSurface.partialXX E z = betaCoeffX g u z)
    (hExy : ∀ z ∈ Ω, MinimalSurface.partialXY E z = betaCoeffY g u z)
    (hEyy : ∀ z ∈ Ω, MinimalSurface.partialYY E z = -alphaCoeffY g u z)
    (hG_open : IsOpen (paramMap E '' Ω))
    (hΛInv_c1 : ContDiffOn ℝ 1 ΛInv (paramMap E '' Ω))
    (hΛInv_left : ∀ z ∈ Ω, ΛInv (paramMap E z) = z)
    {x : ℝ²} (hx : x ∈ Ω)
    (hdet_ne : (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
      MinimalSurface.partialXY E x ^ 2 ≠ 0) :
    let J := (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
      MinimalSurface.partialXY E x ^ 2
    let t := ‖∇ u x‖
    let ux := MinimalSurface.partialX u x
    let uy := MinimalSurface.partialY u x
    let f := 1 + g t - asympXi g t * t ^ 2
    fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 ![J⁻¹ * (1 + g t - asympXi g t * ux ^ 2),
        J⁻¹ * (-asympXi g t * ux * uy),
        J⁻¹ * (ux * f)] ∧
    fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 1 1) =
      WithLp.toLp 2 ![J⁻¹ * (-asympXi g t * ux * uy),
        J⁻¹ * (1 + g t - asympXi g t * uy ^ 2),
        J⁻¹ * (uy * f)] := by
  dsimp only
  set J := (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
    MinimalSurface.partialXY E x ^ 2
  set t := ‖∇ u x‖
  set ux := MinimalSurface.partialX u x
  set uy := MinimalSurface.partialY u x
  set f := 1 + g t - asympXi g t * t ^ 2
  have hΛ_c1 : ContDiffOn ℝ 1 (paramMap E) Ω := contDiffOn_paramMap hΩ hE
  have hΛ_diff : DifferentiableAt ℝ (paramMap E) x :=
    (hΛ_c1.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
  have hy_mem : paramMap E x ∈ paramMap E '' Ω := ⟨x, hx, rfl⟩
  have hΛInv_diff : DifferentiableAt ℝ ΛInv (paramMap E x) :=
    (hΛInv_c1.differentiableOn one_ne_zero (paramMap E x) hy_mem).differentiableAt
      (hG_open.mem_nhds hy_mem)
  set DInv := fderiv ℝ ΛInv (paramMap E x)
  have hcomp_eq : (ΛInv ∘ paramMap E) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun z hz ↦ hΛInv_left z hz
  have hcomp_hd : HasFDerivAt (ΛInv ∘ paramMap E) (DInv.comp (fderiv ℝ (paramMap E) x)) x :=
    hΛInv_diff.hasFDerivAt.comp x hΛ_diff.hasFDerivAt
  have huniq : DInv.comp (fderiv ℝ (paramMap E) x) = ContinuousLinearMap.id ℝ ℝ² :=
    hcomp_hd.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hcomp_eq)
  have hDΛ_apply : ∀ w : ℝ²,
      fderiv ℝ (paramMap E) x w =
        WithLp.toLp 2 ![(1 + MinimalSurface.partialXX E x) * w 0 +
            MinimalSurface.partialXY E x * w 1,
          MinimalSurface.partialXY E x * w 0 +
            (1 + MinimalSurface.partialYY E x) * w 1] := by
    intro w
    have hEx_d : DifferentiableAt ℝ (MinimalSurface.partialX E) x :=
      ((MinimalSurface.contDiffOn_partials_of_isOpen hΩ hE (by norm_num)).1.differentiableOn
        one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
    have hEy_d : DifferentiableAt ℝ (MinimalSurface.partialY E) x :=
      ((MinimalSurface.contDiffOn_partials_of_isOpen hΩ hE (by norm_num)).2.differentiableOn
        one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
    have h0 : HasFDerivAt (fun z : ℝ² ↦ z 0 + MinimalSurface.partialX E z)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + fderiv ℝ (MinimalSurface.partialX E) x) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.add hEx_d.hasFDerivAt
    have h1 : HasFDerivAt (fun z : ℝ² ↦ z 1 + MinimalSurface.partialY E z)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) + fderiv ℝ (MinimalSurface.partialY E) x) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.add hEy_d.hasFDerivAt
    let φ : ℝ² → Fin 2 → ℝ := fun z ↦
      ![z 0 + MinimalSurface.partialX E z, z 1 + MinimalSurface.partialY E z]
    let φ' : Fin 2 → ℝ² →L[ℝ] ℝ :=
      ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + fderiv ℝ (MinimalSurface.partialX E) x,
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) + fderiv ℝ (MinimalSurface.partialY E) x]
    have hpi : HasFDerivAt φ (ContinuousLinearMap.pi φ') x :=
      hasFDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact h0
        · exact h1
    let toLpCLM : (Fin 2 → ℝ) →L[ℝ] ℝ² :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hfd_param := toLpCLM.hasFDerivAt.comp x hpi
    have hparam_eq : paramMap E = ⇑toLpCLM ∘ φ := funext (paramMap_apply E)
    rw [hparam_eq, hfd_param.fderiv]
    ext i
    fin_cases i
    · change w 0 + (fderiv ℝ (MinimalSurface.partialX E) x) w = _
      rw [MinimalSurface.fderiv_apply_eq_partials (MinimalSurface.partialX E) x w,
        ← MinimalSurface.partialXX_def, ← MinimalSurface.partialXY_def]
      dsimp only
      norm_num
      ring
    · change w 1 + (fderiv ℝ (MinimalSurface.partialY E) x) w = _
      rw [MinimalSurface.fderiv_apply_eq_partials (MinimalSurface.partialY E) x w,
        MinimalSurface.partialX_partialY_eq_partialXY (hE.contDiffAt (hΩ.mem_nhds hx)),
        ← MinimalSurface.partialYY_def]
      dsimp only
      norm_num
      ring
  let w0 : ℝ² := WithLp.toLp 2 ![1 + g t - asympXi g t * ux ^ 2, -asympXi g t * ux * uy]
  let w1 : ℝ² := WithLp.toLp 2 ![-asympXi g t * ux * uy, 1 + g t - asympXi g t * uy ^ 2]
  have hw0_img : fderiv ℝ (paramMap E) x w0 = J • EuclideanSpace.single (0 : Fin 2) 1 := by
    rw [hDΛ_apply]
    ext i
    fin_cases i
    · simp only [w0, J, hExx x hx, hExy x hx, hEyy x hx, betaCoeffX_eq hg'0, alphaCoeffY_eq hg'0,
        betaCoeffY, neg_neg, EuclideanSpace.single, PiLp.smul_apply]
      norm_num
      ring
    · simp only [w0, J, hExx x hx, hExy x hx, hEyy x hx, betaCoeffX_eq hg'0, alphaCoeffY_eq hg'0,
        betaCoeffY, neg_neg, EuclideanSpace.single, PiLp.smul_apply]
      norm_num
      ring
  have hw1_img : fderiv ℝ (paramMap E) x w1 = J • EuclideanSpace.single (1 : Fin 2) 1 := by
    rw [hDΛ_apply]
    ext i
    fin_cases i
    · simp only [w1, J, hExx x hx, hExy x hx, hEyy x hx, betaCoeffX_eq hg'0, alphaCoeffY_eq hg'0,
        betaCoeffY, neg_neg, EuclideanSpace.single, PiLp.smul_apply]
      norm_num
      ring
    · simp only [w1, J, hExx x hx, hExy x hx, hEyy x hx, betaCoeffX_eq hg'0, alphaCoeffY_eq hg'0,
        betaCoeffY, neg_neg, EuclideanSpace.single, PiLp.smul_apply]
      norm_num
      ring
  have hDInv_e0 : DInv (EuclideanSpace.single (0 : Fin 2) 1) = J⁻¹ • w0 := by
    have h0 := congrArg (fun L : ℝ² →L[ℝ] ℝ² ↦ L w0) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hw0_img,
      map_smul] at h0
    rw [← h0, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  have hDInv_e1 : DInv (EuclideanSpace.single (1 : Fin 2) 1) = J⁻¹ • w1 := by
    have h1 := congrArg (fun L : ℝ² →L[ℝ] ℝ² ↦ L w1) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hw1_img,
      map_smul] at h1
    rw [← h1, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  have hu_diff : DifferentiableAt ℝ u x :=
    (hu.differentiableOn two_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
  have hgraph_diff : DifferentiableAt ℝ (TauCeti.graphImmersion u) (ΛInv (paramMap E x)) := by
    rw [hΛInv_left x hx]
    exact (MinimalSurface.contDiffAt_graphImmersion
      (hu.contDiffAt (hΩ.mem_nhds hx))).differentiableAt two_ne_zero
  have hχ_fd : HasFDerivAt (asympParam ΛInv u)
      ((fderiv ℝ (TauCeti.graphImmersion u) x).comp DInv) (paramMap E x) := by
    have h1 := hgraph_diff.hasFDerivAt.comp (paramMap E x) hΛInv_diff.hasFDerivAt
    rwa [hΛInv_left x hx] at h1
  have ht2 : ux ^ 2 + uy ^ 2 = t ^ 2 := by
    rw [← MinimalSurface.graphGradSq_def, MinimalSurface.graphGradSq_eq_norm_sq_gradient]
  refine ⟨?_, ?_⟩
  · rw [hχ_fd.fderiv, ContinuousLinearMap.comp_apply,
      hDInv_e0, map_smul, TauCeti.fderiv_graphImmersion hu_diff,
      MinimalSurface.fderiv_apply_eq_partials u x w0]
    ext i
    fin_cases i
    · simp [w0, smul_eq_mul]
    · simp [w0, smul_eq_mul]
    · simp only [w0, f, PiLp.smul_apply, smul_eq_mul]
      norm_num
      left
      linear_combination -(asympXi g t * ux) * ht2
  · rw [hχ_fd.fderiv, ContinuousLinearMap.comp_apply,
      hDInv_e1, map_smul, TauCeti.fderiv_graphImmersion hu_diff,
      MinimalSurface.fderiv_apply_eq_partials u x w1]
    ext i
    fin_cases i
    · simp [w1, smul_eq_mul]
    · simp [w1, smul_eq_mul]
    · simp only [w1, f, PiLp.smul_apply, smul_eq_mul]
      norm_num
      left
      linear_combination -(asympXi g t * uy) * ht2

/-! ### Perturbation function `Θ(t)` and Lemma `\ref{conform lem 1}` -/

/-- Asymptotic conformality error function `Θ(t)` from Lemma `\ref{conform lem 1}`:
`Θ(t) = (1 - g(t) Ξ(t)) + ((g(t) - t g'(t)) - Ξ(t))(2 + (g(t) - t g'(t)))`. -/
noncomputable def asympConformError (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - g t * asympXi g t) +
    ((g t - t * firstDeriv g t) - asympXi g t) * (2 + (g t - t * firstDeriv g t))

/-- For `t > 0`, `asympConformError g t` matches the explicit quotient formula in
Lemma `\ref{conform lem 1}`. -/
theorem asympConformError_of_pos (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    asympConformError g t =
      (1 - g t * firstDeriv g t / t) +
        ((g t - t * firstDeriv g t) - firstDeriv g t / t) * (2 + (g t - t * firstDeriv g t)) := by
  rw [asympConformError, asympXi_of_ne_zero g ht.ne']
  ring

/-- Algebraic equivalence `\eqref{conform 9}`–`\eqref{conform 12}` between `Θ(t)` and
`Θ̃(t) = -Ξ(t)[2(1 + g(t)) - Ξ(t) t²] + [1 + g(t) - Ξ(t) t²]²` for all `t ≥ 0`. -/
theorem asympConformError_eq_tildeTheta {g : ℝ → ℝ} (hg'0 : firstDeriv g 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    asympConformError g t =
      -asympXi g t * (2 * (1 + g t) - asympXi g t * t ^ 2) +
        (1 + g t - asympXi g t * t ^ 2) ^ 2 := by
  have h1 : t * asympXi g t = firstDeriv g t := self_mul_asympXi hg'0 ht
  have h2 : asympXi g t * t ^ 2 = t * firstDeriv g t := by
    calc asympXi g t * t ^ 2 = t * (t * asympXi g t) := by ring
      _ = t * firstDeriv g t := by rw [h1]
  rw [asympConformError, h2]
  ring

/-- Lemma `\ref{conform lem 1}` (first relation) and Corollary `\ref{corollary 1}` (1a):
`∂_{x̃} χ(Λ(x)) · ∂_{ỹ} χ(Λ(x)) = (det DΛ(x))⁻² Θ(|∇u(x)|) u_x(x) u_y(x)`. -/
theorem asympConform_inner_partials {g : ℝ → ℝ} (hg'0 : firstDeriv g 0 = 0)
    {u E : ℝ² → ℝ} {ΛInv : ℝ² → ℝ²} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hE : ContDiffOn ℝ 2 E Ω)
    (hExx : ∀ z ∈ Ω, MinimalSurface.partialXX E z = betaCoeffX g u z)
    (hExy : ∀ z ∈ Ω, MinimalSurface.partialXY E z = betaCoeffY g u z)
    (hEyy : ∀ z ∈ Ω, MinimalSurface.partialYY E z = -alphaCoeffY g u z)
    (hG_open : IsOpen (paramMap E '' Ω))
    (hΛInv_c1 : ContDiffOn ℝ 1 ΛInv (paramMap E '' Ω))
    (hΛInv_left : ∀ z ∈ Ω, ΛInv (paramMap E z) = z)
    {x : ℝ²} (hx : x ∈ Ω)
    (hdet_ne : (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
      MinimalSurface.partialXY E x ^ 2 ≠ 0) :
    let J := (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
      MinimalSurface.partialXY E x ^ 2
    ⟪fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 0 1),
      fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 1 1)⟫ =
      (J ^ 2)⁻¹ * asympConformError g ‖∇ u x‖ *
        MinimalSurface.partialX u x * MinimalSurface.partialY u x := by
  dsimp only
  obtain ⟨hX, hY⟩ := fderiv_asympParam_partials hg'0 hΩ hu hE hExx hExy hEyy hG_open
    hΛInv_c1 hΛInv_left hx hdet_ne
  have ht2 : MinimalSurface.partialX u x ^ 2 + MinimalSurface.partialY u x ^ 2 = ‖∇ u x‖ ^ 2 := by
    rw [← MinimalSurface.graphGradSq_def, MinimalSurface.graphGradSq_eq_norm_sq_gradient]
  rw [asympConformError_eq_tildeTheta hg'0 (norm_nonneg (∇ u x)), ← ht2, ← inv_pow]
  rw [← ht2] at hX hY
  rw [hX, hY, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Lemma `\ref{conform lem 1}` (second relation) and Corollary `\ref{corollary 1}` (1b):
`|∂_{x̃} χ(Λ(x))|² - |∂_{ỹ} χ(Λ(x))|² = (det DΛ(x))⁻² Θ(|∇u(x)|) (u_x(x)² - u_y(x)²)`
(`\eqref{conform 10}`). -/
theorem asympConform_norm_sq_diff_partials {g : ℝ → ℝ} (hg'0 : firstDeriv g 0 = 0)
    {u E : ℝ² → ℝ} {ΛInv : ℝ² → ℝ²} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hE : ContDiffOn ℝ 2 E Ω)
    (hExx : ∀ z ∈ Ω, MinimalSurface.partialXX E z = betaCoeffX g u z)
    (hExy : ∀ z ∈ Ω, MinimalSurface.partialXY E z = betaCoeffY g u z)
    (hEyy : ∀ z ∈ Ω, MinimalSurface.partialYY E z = -alphaCoeffY g u z)
    (hG_open : IsOpen (paramMap E '' Ω))
    (hΛInv_c1 : ContDiffOn ℝ 1 ΛInv (paramMap E '' Ω))
    (hΛInv_left : ∀ z ∈ Ω, ΛInv (paramMap E z) = z)
    {x : ℝ²} (hx : x ∈ Ω)
    (hdet_ne : (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
      MinimalSurface.partialXY E x ^ 2 ≠ 0) :
    let J := (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
      MinimalSurface.partialXY E x ^ 2
    ‖fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 0 1)‖ ^ 2 -
      ‖fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 1 1)‖ ^ 2 =
      (J ^ 2)⁻¹ * asympConformError g ‖∇ u x‖ *
        (MinimalSurface.partialX u x ^ 2 - MinimalSurface.partialY u x ^ 2) := by
  dsimp only
  obtain ⟨hX, hY⟩ := fderiv_asympParam_partials hg'0 hΩ hu hE hExx hExy hEyy hG_open
    hΛInv_c1 hΛInv_left hx hdet_ne
  have ht2 : MinimalSurface.partialX u x ^ 2 + MinimalSurface.partialY u x ^ 2 = ‖∇ u x‖ ^ 2 := by
    rw [← MinimalSurface.graphGradSq_def, MinimalSurface.graphGradSq_eq_norm_sq_gradient]
  rw [asympConformError_eq_tildeTheta hg'0 (norm_nonneg (∇ u x)), ← ht2, ← inv_pow]
  rw [← ht2] at hX hY
  rw [hX, hY, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-! ### Minimal surface case (Example `\ref{conform example 2}`) and decay (`\eqref{cor 10}`) -/

/-- Example `\ref{conform example 2}`: for the minimal surface energy `gMin(t) = √(1 + t²)`,
`Θ_{gMin}(t) = 0` for all `t ≥ 0`, so `χ` is an exact conformal parametrization. -/
theorem asympConformError_gMin {t : ℝ} (ht : 0 ≤ t) :
    asympConformError gMin t = 0 := by
  rw [asympConformError, asympXi_gMin ht, sub_mul_firstDeriv_gMin ht]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt hpos.le
  have hne : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  change (1 - √(1 + t ^ 2) * (1 / √(1 + t ^ 2))) +
    (1 / √(1 + t ^ 2) - 1 / √(1 + t ^ 2)) * (2 + 1 / √(1 + t ^ 2)) = 0
  rw [mul_one_div_cancel hne]
  ring

/-- Example `\ref{conform example 2}`: for `g = gMin`, `χ = asympParam ΛInv u` is an exact
conformal parametrization (`ParametricSurface.IsConformalAt`) at every point `Λ(x)` (`x ∈ Ω`). -/
theorem isConformalAt_asympParam_gMin {u E : ℝ² → ℝ} {ΛInv : ℝ² → ℝ²} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hE : ContDiffOn ℝ 2 E Ω)
    (hExx : ∀ z ∈ Ω, MinimalSurface.partialXX E z = betaCoeffX gMin u z)
    (hExy : ∀ z ∈ Ω, MinimalSurface.partialXY E z = betaCoeffY gMin u z)
    (hEyy : ∀ z ∈ Ω, MinimalSurface.partialYY E z = -alphaCoeffY gMin u z)
    (hG_open : IsOpen (paramMap E '' Ω))
    (hΛInv_c1 : ContDiffOn ℝ 1 ΛInv (paramMap E '' Ω))
    (hΛInv_left : ∀ z ∈ Ω, ΛInv (paramMap E z) = z)
    {x : ℝ²} (hx : x ∈ Ω)
    (hdet_ne : (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
      MinimalSurface.partialXY E x ^ 2 ≠ 0) :
    ParametricSurface.IsConformalAt (asympParam ΛInv u) (paramMap E x) := by
  rw [ParametricSurface.isConformalAt_iff,
    ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def]
  have hinner := asympConform_inner_partials gMin.firstDeriv_zero hΩ hu hE hExx hExy hEyy
    hG_open hΛInv_c1 hΛInv_left hx hdet_ne
  have hdiff := asympConform_norm_sq_diff_partials gMin.firstDeriv_zero hΩ hu hE hExx hExy hEyy
    hG_open hΛInv_c1 hΛInv_left hx hdet_ne
  dsimp only at hinner hdiff
  rw [asympConformError_gMin (norm_nonneg (∇ u x)), mul_zero, zero_mul, zero_mul] at hinner
  rw [asympConformError_gMin (norm_nonneg (∇ u x)), mul_zero, zero_mul] at hdiff
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact ⟨sub_eq_zero.mp hdiff, hinner⟩

/-- Corollary `\ref{conform cor 1}` / `\eqref{cor 10}`: if `g : MuEnergyDensity` satisfies
`g.HasMuDecay μ` (`\eqref{cor 9}`, `μ > 2`), then there exist `d₁, d₂ > 0` such that
`|Θ(t)| ≤ d₁ t^(2 - μ) + d₂ t⁻¹` for all `t > 0`. -/
theorem asympConformError_decay (g : MuEnergyDensity)
    {μ : ℝ} (hdecay : g.HasMuDecay μ) :
    ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ {t : ℝ}, 0 < t →
      |asympConformError g t| ≤ d₁ * t ^ (2 - μ) + d₂ * t⁻¹ := by
  have hnorm : g.IsNormalized := g.isNormalized_of_hasMuDecay hdecay
  obtain ⟨hμ, c₁, c₂, hc₁, hc₂, hbound⟩ := hdecay
  set d₁ := 2 * c₂ + (2 + g 0) * c₁
  set d₂ := 2 * (1 + g 0)
  have hg0 : 0 ≤ g 0 := by
    have := (g.sub_mul_firstDeriv_pos hnorm (le_refl 0)).le
    simpa using this
  have hd₁ : 0 < d₁ := by positivity
  have hd₂ : 0 < d₂ := by positivity
  have hge1 : ∀ {t : ℝ}, 1 ≤ t →
      |asympConformError g t| ≤ d₁ * t ^ (2 - μ) + d₂ * t⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    obtain ⟨hG_abs, hh_nn, _⟩ := hbound ht_pos
    have hG_nn : 0 ≤ g t - t * firstDeriv g t :=
      (g.sub_mul_firstDeriv_pos hnorm ht_pos.le).le
    have hG_le_g0 : g t - t * firstDeriv g t ≤ g 0 :=
      g.sub_mul_firstDeriv_le_zero ht_pos.le
    have hg'_nn : 0 ≤ firstDeriv g t := g.firstDeriv_nonneg ht_pos.le
    have hg'_le_one : firstDeriv g t ≤ 1 := by linarith
    set G := g t - t * firstDeriv g t
    set h := 1 - firstDeriv g t
    rw [asympConformError_of_pos g ht_pos]
    have hid : (1 - g t * firstDeriv g t / t) +
        ((g t - t * firstDeriv g t) - firstDeriv g t / t) * (2 + (g t - t * firstDeriv g t)) =
        h * (1 + firstDeriv g t) + G * (2 + G) - (2 * firstDeriv g t * (1 + G)) * t⁻¹ := by
      dsimp only [G, h]
      field_simp [ht_pos.ne']
      ring
    rw [hid]
    have habs1 : |h * (1 + firstDeriv g t)| ≤ 2 * c₂ * t ^ (2 - μ) := by
      rw [abs_of_nonneg (mul_nonneg hh_nn (by linarith))]
      have hpow : t ^ (1 - μ) ≤ t ^ (2 - μ) :=
        Real.rpow_le_rpow_of_exponent_le ht (by linarith)
      nlinarith [mul_nonneg hc₂.le (Real.rpow_nonneg ht_pos.le (1 - μ))]
    have habs2 : |G * (2 + G)| ≤ (2 + g 0) * c₁ * t ^ (2 - μ) := by
      rw [abs_of_nonneg (mul_nonneg hG_nn (by linarith))]
      have hG_le : G ≤ c₁ * t ^ (2 - μ) := by
        rwa [abs_of_nonneg hG_nn] at hG_abs
      nlinarith [mul_nonneg hc₁.le (Real.rpow_nonneg ht_pos.le (2 - μ))]
    have habs3 : |(2 * firstDeriv g t * (1 + G)) * t⁻¹| ≤ 2 * (1 + g 0) * t⁻¹ := by
      rw [abs_of_nonneg (by positivity)]
      have hprod_le : firstDeriv g t * (1 + G) ≤ 1 * (1 + g 0) :=
        mul_le_mul hg'_le_one (by linarith) (by linarith) zero_le_one
      nlinarith [inv_nonneg.mpr ht_pos.le]
    calc |h * (1 + firstDeriv g t) + G * (2 + G) - (2 * firstDeriv g t * (1 + G)) * t⁻¹|
        ≤ |h * (1 + firstDeriv g t) + G * (2 + G)| + |(2 * firstDeriv g t * (1 + G)) * t⁻¹| :=
          abs_sub _ _
      _ ≤ |h * (1 + firstDeriv g t)| + |G * (2 + G)| + |(2 * firstDeriv g t * (1 + G)) * t⁻¹| :=
          by linarith [abs_add_le (h * (1 + firstDeriv g t)) (G * (2 + G))]
      _ ≤ 2 * c₂ * t ^ (2 - μ) + (2 + g 0) * c₁ * t ^ (2 - μ) + 2 * (1 + g 0) * t⁻¹ := by
          linarith
      _ = d₁ * t ^ (2 - μ) + d₂ * t⁻¹ := by dsimp only [d₁, d₂]; ring
  have hcont : ContinuousOn (asympConformError g) (Ici 0) := by
    have hg0_cont : ContinuousOn (g : ℝ → ℝ) (Ici 0) := g.contDiffOn.continuousOn
    have hg1_cont : ContinuousOn (firstDeriv g) (Ici 0) :=
      (contDiffOn_firstDeriv g.contDiffOn).continuousOn
    have hxi_cont : ContinuousOn (asympXi g) (Ici 0) :=
      continuousOn_asympXi g.contDiffOn g.firstDeriv_zero
    have h1 : ContinuousOn (fun t : ℝ ↦ 1 - g t * asympXi g t) (Ici 0) :=
      continuousOn_const.sub (hg0_cont.mul hxi_cont)
    have h2 : ContinuousOn (fun t : ℝ ↦ g t - t * firstDeriv g t) (Ici 0) :=
      hg0_cont.sub (continuousOn_id.mul hg1_cont)
    exact h1.add ((h2.sub hxi_cont).mul (continuousOn_const.add h2))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono Icc_subset_Ici_self)
  set M' := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  set d₂' := max d₂ M'
  have hd₂' : 0 < d₂' := lt_max_of_lt_left hd₂
  refine ⟨d₁, d₂', hd₁, hd₂', fun {t} ht_pos ↦ ?_⟩
  rcases le_or_gt 1 t with ht1 | ht1
  · have h1 := hge1 ht1
    have h2 : d₂ * t⁻¹ ≤ d₂' * t⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_left d₂ M') (inv_nonneg.mpr ht_pos.le)
    linarith
  · have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht1.le⟩
    have habs_le : |asympConformError g t| ≤ M' := by
      rw [← Real.norm_eq_abs]
      exact (hM t ht_mem).trans (le_max_left M 0)
    have hinv_ge : 1 ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr ht1.le
    have hM'_le : M' ≤ M' * t⁻¹ := by nlinarith
    have hd₂'_le : M' * t⁻¹ ≤ d₂' * t⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_right d₂ M') (inv_nonneg.mpr ht_pos.le)
    have hd₁_nn : 0 ≤ d₁ * t ^ (2 - μ) :=
      mul_nonneg hd₁.le (Real.rpow_nonneg ht_pos.le (2 - μ))
    linarith

/-- When `g` is already normalized (`IsNormalized`) and has unit asymptotic slope
(`IsUnitAsympSlope`), `asympConformError g.shiftNormalize.unitSlopeNormalize` coincides with
`asympConformError g`. -/
theorem asympConformError_shiftNormalize_unitSlopeNormalize (g : MuEnergyDensity)
    (hnorm : g.IsNormalized) (hunit : g.IsUnitAsympSlope) :
    asympConformError g.shiftNormalize.unitSlopeNormalize = asympConformError g := by
  have heq : (g.shiftNormalize.unitSlopeNormalize : ℝ → ℝ) = g :=
    funext (g.shiftNormalize_unitSlopeNormalize_eq_self hnorm hunit)
  ext t
  simp only [asympConformError, heq]

/-! ### Corollary `\ref{corollary 1}`: Asymptotically conformal parametrization of `μ`-surfaces -/

/-- Corollary `\ref{corollary 1}`: if `g : MuEnergyDensity` satisfies `\eqref{main 5}` and
`\eqref{cor 5}`, and `u` is a `C²` `μ`-surface on a convex open domain `Ω ⊆ ℝ²`, then the
conjugate surface `X^* ∈ C²(Ω; ℝ³)` (`-dX^* = N̂ ∧ dX`) generates a potential `E ∈ C²(Ω)` with
`∇E = (-X^*_1, X^*_0)` and a global `C¹` diffeomorphism `Λ : Ω → G := Λ(Ω)` onto an open set
`G ⊆ ℝ²` (satisfying `B_r(Λ(x₀)) ⊆ G` whenever `B_r(x₀) ⊆ Ω`), together with a
reparametrization `χ : G → ℝ³` of `graph(u)` whose partial derivatives satisfy the perturbed
conformality relations with error function `Θ` (`|\Theta(t)| ≤ d₁ t^(2 - μ) + d₂ t⁻¹` under
`\eqref{cor 9}`) and `det DΛ ≥ c (1 + |∇u|)` (`\eqref{cor 8}`). -/
theorem asympConformalParam_of_isMuSurfaceOn (g : MuEnergyDensity) (hnorm : g.IsNormalized)
    (hunit : g.IsUnitAsympSlope) {u : ℝ² → ℝ} {Ω : Set ℝ²} (hconv : Convex ℝ Ω)
    (hu : IsMuSurfaceOn g u Ω) :
    ∃ (XStar : ℝ² → ℝ³) (E : ℝ² → ℝ) (ΛInv : ℝ² → ℝ²),
      IsConjugateSurface g u XStar Ω ∧
      ContDiffOn ℝ 2 E Ω ∧
      (∀ x ∈ Ω, MinimalSurface.partialX E x = -XStar x 1 ∧
        MinimalSurface.partialY E x = XStar x 0) ∧
      Set.InjOn (paramMap E) Ω ∧
      IsOpen (paramMap E '' Ω) ∧
      ContDiffOn ℝ 1 ΛInv (paramMap E '' Ω) ∧
      (∀ x ∈ Ω, ΛInv (paramMap E x) = x) ∧
      (∀ y ∈ paramMap E '' Ω, paramMap E (ΛInv y) = y) ∧
      (∀ x₀ : ℝ², ∀ r : ℝ, Metric.ball x₀ r ⊆ Ω →
        Metric.ball (paramMap E x₀) r ⊆ paramMap E '' Ω) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ω,
        c * (1 + ‖∇ u x‖) ≤
          (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
            MinimalSurface.partialXY E x ^ 2) ∧
      (∀ x ∈ Ω,
        let J := (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
          MinimalSurface.partialXY E x ^ 2
        ⟪fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 0 1),
          fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 1 1)⟫ =
          (J ^ 2)⁻¹ * asympConformError g ‖∇ u x‖ *
            MinimalSurface.partialX u x * MinimalSurface.partialY u x ∧
        ‖fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 0 1)‖ ^ 2 -
          ‖fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 1 1)‖ ^ 2 =
          (J ^ 2)⁻¹ * asympConformError g ‖∇ u x‖ *
            (MinimalSurface.partialX u x ^ 2 - MinimalSurface.partialY u x ^ 2)) ∧
      (∀ {μ : ℝ}, g.HasMuDecay μ →
        ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ {t : ℝ}, 0 < t →
          |asympConformError g t| ≤ d₁ * t ^ (2 - μ) + d₂ * t⁻¹) := by
  obtain ⟨XStar, hX⟩ := exists_conjSurface_of_convex hconv hu
  have hX_pi : ContDiffOn ℝ 1 (fun y : ℝ² ↦ (WithLp.equiv 2 (Fin 3 → ℝ)) (XStar y)) Ω :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hX.contDiffOn.of_le one_le_two)
  have ha_c1 : ContDiffOn ℝ 1 (fun y ↦ XStar y 0) Ω := contDiffOn_pi.mp hX_pi 0
  have hb_c1 : ContDiffOn ℝ 1 (fun y ↦ XStar y 1) Ω := contDiffOn_pi.mp hX_pi 1
  obtain ⟨E, hE⟩ := exists_primitive_of_convex hu.isOpen_domain hconv
    (hb_c1.neg.differentiableOn one_ne_zero)
    (ha_c1.differentiableOn one_ne_zero)
    fun x hx ↦ by
      change MinimalSurface.partialY (-(fun y ↦ XStar y 1)) x =
        MinimalSurface.partialX (fun y ↦ XStar y 0) x
      rw [MinimalSurface.partialY_neg]
      have h1 := (hX.neg_db_eq_beta x hx).2
      have h2 := (hX.neg_da_eq_alpha x hx).1
      rw [alphaCoeffX_eq_neg_betaCoeffY] at h2
      linarith
  have hE_fd : EqOn (fderiv ℝ E)
      (fun x ↦ (-XStar x 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (XStar x 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) Ω :=
    fun x hx ↦ (hE x hx).fderiv
  have hE_c2 : ContDiffOn ℝ 2 E Ω := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hu.isOpen_domain]
    refine ⟨fun x hx ↦ (hE x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide), ?_⟩
    exact ((hb_c1.neg.smul contDiffOn_const).add (ha_c1.smul contDiffOn_const)).congr hE_fd
  have hEx : EqOn (MinimalSurface.partialX E) (fun y ↦ -XStar y 1) Ω := fun y hy ↦ by
    rw [MinimalSurface.partialX_def, hE_fd hy]; simp [PiLp.proj_apply]
  have hEy : EqOn (MinimalSurface.partialY E) (fun y ↦ XStar y 0) Ω := fun y hy ↦ by
    rw [MinimalSurface.partialY_def, hE_fd hy]; simp [PiLp.proj_apply]
  have hExx : ∀ x ∈ Ω, MinimalSurface.partialXX E x = betaCoeffX g u x := fun x hx ↦ by
    have hev := Filter.eventuallyEq_of_mem (hu.isOpen_domain.mem_nhds hx) hEx
    rw [MinimalSurface.partialXX_def, MinimalSurface.partialX_congr_nhds hev,
      show (fun y ↦ -XStar y 1) = -(fun y ↦ XStar y 1) from rfl, MinimalSurface.partialX_neg]
    linarith [(hX.neg_db_eq_beta x hx).1]
  have hExy : ∀ x ∈ Ω, MinimalSurface.partialXY E x = betaCoeffY g u x := fun x hx ↦ by
    have hev := Filter.eventuallyEq_of_mem (hu.isOpen_domain.mem_nhds hx) hEx
    rw [MinimalSurface.partialXY_def, MinimalSurface.partialY_congr_nhds hev,
      show (fun y ↦ -XStar y 1) = -(fun y ↦ XStar y 1) from rfl, MinimalSurface.partialY_neg]
    linarith [(hX.neg_db_eq_beta x hx).2]
  have hEyy : ∀ x ∈ Ω, MinimalSurface.partialYY E x = -alphaCoeffY g u x := fun x hx ↦ by
    have hev := Filter.eventuallyEq_of_mem (hu.isOpen_domain.mem_nhds hx) hEy
    rw [MinimalSurface.partialYY_def, MinimalSurface.partialY_congr_nhds hev]
    linarith [(hX.neg_da_eq_alpha x hx).2]
  have hE_pos : ∀ x ∈ Ω, ∀ η : ℝ², η ≠ 0 → 0 < fderiv ℝ (fderiv ℝ E) x η η :=
    fun x hx η hη ↦ hessian_potential_posDef g hnorm
      (hE_c2.contDiffAt (hu.isOpen_domain.mem_nhds hx))
      (hExx x hx) (hExy x hx) (hEyy x hx) hη
  obtain ⟨hinj, hG_open, ⟨ΛInv, hΛInv_c1, hΛInv_left, hΛInv_right⟩, hball⟩ :=
    paramMap_diffeo_and_ball_subset hu.isOpen_domain hconv hE_c2 hE_pos
  have hdet_ge_all : ∀ x ∈ Ω, 1 ≤
      (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
        MinimalSurface.partialXY E x ^ 2 := by
    intro x hx
    have h1 := det_jacobian_paramMap_ge g hnorm (hExx x hx) (hExy x hx) (hEyy x hx)
    have hxi := g.asympXi_nonneg (norm_nonneg (∇ u x))
    have hG := (g.sub_mul_firstDeriv_pos hnorm (norm_nonneg (∇ u x))).le
    nlinarith [sq_nonneg ‖∇ u x‖]
  obtain ⟨c, hc_pos, hc_bound⟩ :=
    det_jacobian_paramMap_linear_lower_bound_on g hnorm hunit hExx hExy hEyy
  refine ⟨XStar, E, ΛInv, hX, hE_c2, fun _ hx ↦ ⟨hEx hx, hEy hx⟩,
    hinj, hG_open, hΛInv_c1, hΛInv_left, hΛInv_right,
    hball, ⟨c, hc_pos, hc_bound⟩, fun x hx ↦ ?_,
    fun hdecay ↦ asympConformError_decay g hdecay⟩
  have hdet_ne : (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
      MinimalSurface.partialXY E x ^ 2 ≠ 0 := by
    linarith [hdet_ge_all x hx]
  exact ⟨asympConform_inner_partials g.firstDeriv_zero hu.isOpen_domain hu.contDiffOn hE_c2
      hExx hExy hEyy hG_open hΛInv_c1 hΛInv_left hx hdet_ne,
    asympConform_norm_sq_diff_partials g.firstDeriv_zero hu.isOpen_domain hu.contDiffOn hE_c2
      hExx hExy hEyy hG_open hΛInv_c1 hΛInv_left hx hdet_ne⟩

/-- Corollary `\ref{corollary 1}` in full generality under Assumption `\ref{main ass 1}` alone
(without pre-assuming `\eqref{main 5}` or `g'_\infty = 1`), using Remark `\ref{cor rem 1}` (i)
and (iv) to pass uniformly to `g̃ := g.shiftNormalize.unitSlopeNormalize`. -/
theorem asympConformalParam_of_isMuSurfaceOn_general (g : MuEnergyDensity)
    {u : ℝ² → ℝ} {Ω : Set ℝ²} (hconv : Convex ℝ Ω) (hu : IsMuSurfaceOn g u Ω) :
    ∃ (Θ : ℝ → ℝ) (XStar : ℝ² → ℝ³) (E : ℝ² → ℝ) (ΛInv : ℝ² → ℝ²),
      IsConjugateSurface g.shiftNormalize.unitSlopeNormalize u XStar Ω ∧
      ContDiffOn ℝ 2 E Ω ∧
      (∀ x ∈ Ω, MinimalSurface.partialX E x = -XStar x 1 ∧
        MinimalSurface.partialY E x = XStar x 0) ∧
      Set.InjOn (paramMap E) Ω ∧
      IsOpen (paramMap E '' Ω) ∧
      ContDiffOn ℝ 1 ΛInv (paramMap E '' Ω) ∧
      (∀ x ∈ Ω, ΛInv (paramMap E x) = x) ∧
      (∀ y ∈ paramMap E '' Ω, paramMap E (ΛInv y) = y) ∧
      (∀ x₀ : ℝ², ∀ r : ℝ, Metric.ball x₀ r ⊆ Ω →
        Metric.ball (paramMap E x₀) r ⊆ paramMap E '' Ω) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ω,
        c * (1 + ‖∇ u x‖) ≤ LinearMap.det (fderiv ℝ (paramMap E) x : ℝ² →ₗ[ℝ] ℝ²)) ∧
      (∀ x ∈ Ω,
        let J := LinearMap.det (fderiv ℝ (paramMap E) x : ℝ² →ₗ[ℝ] ℝ²)
        ⟪fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 0 1),
          fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 1 1)⟫ =
          (J ^ 2)⁻¹ * Θ ‖∇ u x‖ *
            MinimalSurface.partialX u x * MinimalSurface.partialY u x ∧
        ‖fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 0 1)‖ ^ 2 -
          ‖fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 1 1)‖ ^ 2 =
          (J ^ 2)⁻¹ * Θ ‖∇ u x‖ *
            (MinimalSurface.partialX u x ^ 2 - MinimalSurface.partialY u x ^ 2)) ∧
      (∀ {μ : ℝ}, g.shiftNormalize.unitSlopeNormalize.HasMuDecay μ →
        ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ {t : ℝ}, 0 < t →
          |Θ t| ≤ d₁ * t ^ (2 - μ) + d₂ * t⁻¹) := by
  let gNorm := g.shiftNormalize.unitSlopeNormalize
  have huNorm : IsMuSurfaceOn gNorm u Ω :=
    (isMuSurfaceOn_unitSlopeNormalize_iff g.shiftNormalize u Ω).mpr
      ((isMuSurfaceOn_shiftNormalize_iff g u Ω).mpr hu)
  have hnormNorm : gNorm.IsNormalized :=
    g.shiftNormalize.isNormalized_unitSlopeNormalize g.isNormalized_shiftNormalize
  have hunitNorm : gNorm.IsUnitAsympSlope :=
    g.shiftNormalize.isUnitAsympSlope_unitSlopeNormalize
  obtain ⟨XStar, E, ΛInv, hconj, hE_c2, hE_grad, hinj, hG_open, hΛInv_c1,
    hΛInv_left, hΛInv_right, hball, ⟨c, hc_pos, hc_bound⟩, hconf, hdecay_fn⟩ :=
    asympConformalParam_of_isMuSurfaceOn gNorm hnormNorm hunitNorm hconv huNorm
  have hdet_eq : ∀ x ∈ Ω,
      LinearMap.det (fderiv ℝ (paramMap E) x : ℝ² →ₗ[ℝ] ℝ²) =
        (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
          MinimalSurface.partialXY E x ^ 2 := fun x hx ↦
    det_fderiv_paramMap_eq (hE_c2.contDiffAt (hu.isOpen_domain.mem_nhds hx))
  refine ⟨asympConformError gNorm, XStar, E, ΛInv, hconj, hE_c2, hE_grad, hinj, hG_open,
    hΛInv_c1, hΛInv_left, hΛInv_right, hball,
    ⟨c, hc_pos, fun x hx ↦ by rw [hdet_eq x hx]; exact hc_bound x hx⟩,
    fun x hx ↦ by dsimp only; rw [hdet_eq x hx]; exact hconf x hx,
    hdecay_fn⟩

/-- If `g : MuEnergyDensity` satisfies `\eqref{cor 9}` (`g.HasMuDecay μ`), then its normalized
unit-slope representative `g.shiftNormalize.unitSlopeNormalize` satisfies `HasMuDecay μ` and the
asymptotic conformality error decay bound `\eqref{cor 10}`. -/
theorem asympConformError_general_decay_of_hasMuDecay (g : MuEnergyDensity)
    {μ : ℝ} (hdecay : g.HasMuDecay μ) :
    ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ {t : ℝ}, 0 < t →
      |asympConformError g.shiftNormalize.unitSlopeNormalize t| ≤
        d₁ * t ^ (2 - μ) + d₂ * t⁻¹ :=
  asympConformError_decay g.shiftNormalize.unitSlopeNormalize
    hdecay.shiftNormalize_unitSlopeNormalize

/-! ### Non-degenerate joint-hypothesis witnesses -/

/-- Convexity of Scherk's open square `TauCeti.scherkSquare = (-π/2, π/2)²`. -/
private theorem convex_scherkSquare : Convex ℝ TauCeti.scherkSquare := by
  intro x hx y hy a b ha hb hab
  rw [TauCeti.mem_scherkSquare_iff, TauCeti.scherkInterval_def, mem_Ioo] at hx hy ⊢
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp [smul_eq_mul]
  have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp [smul_eq_mul]
  rw [h0, h1]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hlo : a * (-(Real.pi / 2)) + b * (-(Real.pi / 2)) < a * x 0 + b * y 0 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul, one_mul]
        exact hy.1.1
      · have h1' : a * (-(Real.pi / 2)) < a * x 0 := mul_lt_mul_of_pos_left hx.1.1 ha_pos
        have h2' : b * (-(Real.pi / 2)) ≤ b * y 0 := mul_le_mul_of_nonneg_left hy.1.1.le hb
        linarith
    have hcomb : a * (-(Real.pi / 2)) + b * (-(Real.pi / 2)) = -(Real.pi / 2) := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have hhi : a * x 0 + b * y 0 < a * (Real.pi / 2) + b * (Real.pi / 2) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul, one_mul]
        exact hy.1.2
      · have h1' : a * x 0 < a * (Real.pi / 2) := mul_lt_mul_of_pos_left hx.1.2 ha_pos
        have h2' : b * y 0 ≤ b * (Real.pi / 2) := mul_le_mul_of_nonneg_left hy.1.2.le hb
        linarith
    have hcomb : a * (Real.pi / 2) + b * (Real.pi / 2) = Real.pi / 2 := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have hlo : a * (-(Real.pi / 2)) + b * (-(Real.pi / 2)) < a * x 1 + b * y 1 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul, one_mul]
        exact hy.2.1
      · have h1' : a * (-(Real.pi / 2)) < a * x 1 := mul_lt_mul_of_pos_left hx.2.1 ha_pos
        have h2' : b * (-(Real.pi / 2)) ≤ b * y 1 := mul_le_mul_of_nonneg_left hy.2.1.le hb
        linarith
    have hcomb : a * (-(Real.pi / 2)) + b * (-(Real.pi / 2)) = -(Real.pi / 2) := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have hhi : a * x 1 + b * y 1 < a * (Real.pi / 2) + b * (Real.pi / 2) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul, one_mul]
        exact hy.2.2
      · have h1' : a * x 1 < a * (Real.pi / 2) := mul_lt_mul_of_pos_left hx.2.2 ha_pos
        have h2' : b * y 1 ≤ b * (Real.pi / 2) := mul_le_mul_of_nonneg_left hy.2.2.le hb
        linarith
    have hcomb : a * (Real.pi / 2) + b * (Real.pi / 2) = Real.pi / 2 := by
      rw [← add_mul, hab, one_mul]
    linarith

/-- Non-degenerate witness for Corollary `\ref{corollary 1}`
(`asympConformalParam_of_isMuSurfaceOn`): instantiates the theorem on `gMin` and Scherk's
minimal surface `TauCeti.scherkSurfaceFun` over the convex open square `TauCeti.scherkSquare`,
and exhibits `p₀ = (π/4, 0) ∈ TauCeti.scherkSquare` where `u_x(p₀)² - u_y(p₀)² = 1 ≠ 0`. -/
theorem asympConformalParam_scherk_witness :
    let p₀ : ℝ² := WithLp.toLp 2 ![Real.pi / 4, 0]
    p₀ ∈ TauCeti.scherkSquare ∧
      MinimalSurface.partialX TauCeti.scherkSurfaceFun p₀ ^ 2 -
        MinimalSurface.partialY TauCeti.scherkSurfaceFun p₀ ^ 2 = 1 ∧
      (1 : ℝ) ≠ 0 ∧
      ∃ (XStar : ℝ² → ℝ³) (E : ℝ² → ℝ) (ΛInv : ℝ² → ℝ²),
        IsConjugateSurface gMin TauCeti.scherkSurfaceFun XStar TauCeti.scherkSquare ∧
        ContDiffOn ℝ 2 E TauCeti.scherkSquare ∧
        (∀ x ∈ TauCeti.scherkSquare, MinimalSurface.partialX E x = -XStar x 1 ∧
          MinimalSurface.partialY E x = XStar x 0) ∧
        Set.InjOn (paramMap E) TauCeti.scherkSquare ∧
        IsOpen (paramMap E '' TauCeti.scherkSquare) ∧
        ContDiffOn ℝ 1 ΛInv (paramMap E '' TauCeti.scherkSquare) ∧
        (∀ x ∈ TauCeti.scherkSquare, ΛInv (paramMap E x) = x) ∧
        (∀ y ∈ paramMap E '' TauCeti.scherkSquare, paramMap E (ΛInv y) = y) ∧
        (∀ x₀ : ℝ², ∀ r : ℝ, Metric.ball x₀ r ⊆ TauCeti.scherkSquare →
          Metric.ball (paramMap E x₀) r ⊆ paramMap E '' TauCeti.scherkSquare) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ x ∈ TauCeti.scherkSquare,
          c * (1 + ‖∇ TauCeti.scherkSurfaceFun x‖) ≤
            (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
              MinimalSurface.partialXY E x ^ 2) ∧
        (∀ x ∈ TauCeti.scherkSquare,
          let J := (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
            MinimalSurface.partialXY E x ^ 2
          ⟪fderiv ℝ (asympParam ΛInv TauCeti.scherkSurfaceFun) (paramMap E x)
              (EuclideanSpace.single 0 1),
            fderiv ℝ (asympParam ΛInv TauCeti.scherkSurfaceFun) (paramMap E x)
              (EuclideanSpace.single 1 1)⟫ =
            (J ^ 2)⁻¹ * asympConformError gMin ‖∇ TauCeti.scherkSurfaceFun x‖ *
              MinimalSurface.partialX TauCeti.scherkSurfaceFun x *
              MinimalSurface.partialY TauCeti.scherkSurfaceFun x ∧
          ‖fderiv ℝ (asympParam ΛInv TauCeti.scherkSurfaceFun) (paramMap E x)
              (EuclideanSpace.single 0 1)‖ ^ 2 -
            ‖fderiv ℝ (asympParam ΛInv TauCeti.scherkSurfaceFun) (paramMap E x)
              (EuclideanSpace.single 1 1)‖ ^ 2 =
            (J ^ 2)⁻¹ * asympConformError gMin ‖∇ TauCeti.scherkSurfaceFun x‖ *
              (MinimalSurface.partialX TauCeti.scherkSurfaceFun x ^ 2 -
                MinimalSurface.partialY TauCeti.scherkSurfaceFun x ^ 2)) ∧
        (∀ {μ : ℝ}, gMin.HasMuDecay μ →
          ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ {t : ℝ}, 0 < t →
            |asympConformError gMin t| ≤ d₁ * t ^ (2 - μ) + d₂ * t⁻¹) := by
  dsimp only
  set p₀ : ℝ² := WithLp.toLp 2 ![Real.pi / 4, 0]
  have hp₀ : p₀ ∈ TauCeti.scherkSquare := by
    rw [TauCeti.mem_scherkSquare_iff, TauCeti.scherkInterval_def, mem_Ioo, mem_Ioo]
    have hpi : 0 < Real.pi := Real.pi_pos
    simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hdiff : MinimalSurface.partialX TauCeti.scherkSurfaceFun p₀ ^ 2 -
      MinimalSurface.partialY TauCeti.scherkSurfaceFun p₀ ^ 2 = 1 := by
    rw [MinimalSurface.partialX_scherkSurfaceFun hp₀, MinimalSurface.partialY_scherkSurfaceFun hp₀]
    simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.tan_pi_div_four, Real.tan_zero]
    norm_num
  exact ⟨hp₀, hdiff, one_ne_zero, asympConformalParam_of_isMuSurfaceOn gMin isNormalized_gMin
    isUnitAsympSlope_gMin convex_scherkSquare isMuSurfaceOn_gMin_scherkSurfaceFun⟩

/-- Non-degenerate witness for Corollary `\ref{corollary 1}` on the `μ`-elliptic energy density
`gMu 3 h3` (`μ = 3 > 2`) and the tilted plane `u(x) = x₀ + 2 x₁` on `Ω = ℝ²`, exhibiting both
`(gMu 3 h3).HasMuDecay 3` and non-vanishing gradient anisotropy `u_x(0) u_y(0) = 2 ≠ 0`,
`u_x(0)² - u_y(0)² = -3 ≠ 0`. -/
theorem asympConformalParam_gMu_witness (h3 : (2 : ℝ) < 3) :
    let g := gMu 3 h3
    let u : ℝ² → ℝ := fun x ↦ x 0 + 2 * x 1
    g.HasMuDecay 3 ∧
      MinimalSurface.partialX u 0 * MinimalSurface.partialY u 0 = 2 ∧
      (2 : ℝ) ≠ 0 ∧
      MinimalSurface.partialX u 0 ^ 2 - MinimalSurface.partialY u 0 ^ 2 = -3 ∧
      (-3 : ℝ) ≠ 0 ∧
      ∃ (XStar : ℝ² → ℝ³) (E : ℝ² → ℝ) (ΛInv : ℝ² → ℝ²),
        IsConjugateSurface g u XStar univ ∧
        ContDiffOn ℝ 2 E univ ∧
        (∀ x ∈ (univ : Set ℝ²), MinimalSurface.partialX E x = -XStar x 1 ∧
          MinimalSurface.partialY E x = XStar x 0) ∧
        Set.InjOn (paramMap E) univ ∧
        IsOpen (paramMap E '' univ) ∧
        ContDiffOn ℝ 1 ΛInv (paramMap E '' univ) ∧
        (∀ x ∈ (univ : Set ℝ²), ΛInv (paramMap E x) = x) ∧
        (∀ y ∈ paramMap E '' univ, paramMap E (ΛInv y) = y) ∧
        (∀ x₀ : ℝ², ∀ r : ℝ, Metric.ball x₀ r ⊆ univ →
          Metric.ball (paramMap E x₀) r ⊆ paramMap E '' univ) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ x ∈ (univ : Set ℝ²),
          c * (1 + ‖∇ u x‖) ≤
            (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
              MinimalSurface.partialXY E x ^ 2) ∧
        (∀ x ∈ (univ : Set ℝ²),
          let J := (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
            MinimalSurface.partialXY E x ^ 2
          ⟪fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 0 1),
            fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 1 1)⟫ =
            (J ^ 2)⁻¹ * asympConformError g ‖∇ u x‖ *
              MinimalSurface.partialX u x * MinimalSurface.partialY u x ∧
          ‖fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 0 1)‖ ^ 2 -
            ‖fderiv ℝ (asympParam ΛInv u) (paramMap E x) (EuclideanSpace.single 1 1)‖ ^ 2 =
            (J ^ 2)⁻¹ * asympConformError g ‖∇ u x‖ *
              (MinimalSurface.partialX u x ^ 2 - MinimalSurface.partialY u x ^ 2)) ∧
        (∀ {μ : ℝ}, g.HasMuDecay μ →
          ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ {t : ℝ}, 0 < t →
            |asympConformError g t| ≤ d₁ * t ^ (2 - μ) + d₂ * t⁻¹) := by
  dsimp only
  set g := gMu 3 h3
  set u : ℝ² → ℝ := fun x ↦ x 0 + 2 * x 1
  have hu_eq : (fun x : ℝ² ↦ (1 : ℝ) * x 0 + 2 * x 1 + 0) = u := by
    ext x; dsimp only [u]; ring
  have hu : IsMuSurfaceOn g u univ :=
    hu_eq ▸ isMuSurfaceOn_affine g 1 2 0 univ isOpen_univ
  have hux : MinimalSurface.partialX u 0 = 1 := by
    rw [← hu_eq, MinimalSurface.partialX_affine]
  have huy : MinimalSurface.partialY u 0 = 2 := by
    rw [← hu_eq, MinimalSurface.partialY_affine]
  refine ⟨hasMuDecay_gMu h3, ?_, by norm_num, ?_, by norm_num,
    asympConformalParam_of_isMuSurfaceOn g (isNormalized_gMu h3) (isUnitAsympSlope_gMu h3)
      convex_univ hu⟩
  · rw [hux, huy]; norm_num
  · rw [hux, huy]; norm_num

/-- Non-degenerate witness for `asympConformalParam_of_isMuSurfaceOn_general` on the unnormalized
double-integral energy `ĝ₃ = gHatMu 3 (by norm_num)` (`¬ ĝ₃.IsNormalized`, while
`ĝ₃.shiftNormalize.unitSlopeNormalize.HasMuDecay 3`) and Scherk's surface
`TauCeti.scherkSurfaceFun` on `TauCeti.scherkSquare`. -/
theorem asympConformalParam_gHatMu_three_witness :
    let g := gHatMu 3 (by norm_num)
    ¬ g.IsNormalized ∧
      g.shiftNormalize.unitSlopeNormalize.HasMuDecay 3 ∧
      ∃ (Θ : ℝ → ℝ) (XStar : ℝ² → ℝ³) (E : ℝ² → ℝ) (ΛInv : ℝ² → ℝ²),
        IsConjugateSurface g.shiftNormalize.unitSlopeNormalize
          TauCeti.scherkSurfaceFun XStar TauCeti.scherkSquare ∧
        ContDiffOn ℝ 2 E TauCeti.scherkSquare ∧
        (∀ x ∈ TauCeti.scherkSquare, MinimalSurface.partialX E x = -XStar x 1 ∧
          MinimalSurface.partialY E x = XStar x 0) ∧
        Set.InjOn (paramMap E) TauCeti.scherkSquare ∧
        IsOpen (paramMap E '' TauCeti.scherkSquare) ∧
        ContDiffOn ℝ 1 ΛInv (paramMap E '' TauCeti.scherkSquare) ∧
        (∀ x ∈ TauCeti.scherkSquare, ΛInv (paramMap E x) = x) ∧
        (∀ y ∈ paramMap E '' TauCeti.scherkSquare, paramMap E (ΛInv y) = y) ∧
        (∀ x₀ : ℝ², ∀ r : ℝ, Metric.ball x₀ r ⊆ TauCeti.scherkSquare →
          Metric.ball (paramMap E x₀) r ⊆ paramMap E '' TauCeti.scherkSquare) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ x ∈ TauCeti.scherkSquare,
          c * (1 + ‖∇ TauCeti.scherkSurfaceFun x‖) ≤
            LinearMap.det (fderiv ℝ (paramMap E) x : ℝ² →ₗ[ℝ] ℝ²)) ∧
        (∀ x ∈ TauCeti.scherkSquare,
          let J := LinearMap.det (fderiv ℝ (paramMap E) x : ℝ² →ₗ[ℝ] ℝ²)
          ⟪fderiv ℝ (asympParam ΛInv TauCeti.scherkSurfaceFun) (paramMap E x)
              (EuclideanSpace.single 0 1),
            fderiv ℝ (asympParam ΛInv TauCeti.scherkSurfaceFun) (paramMap E x)
              (EuclideanSpace.single 1 1)⟫ =
            (J ^ 2)⁻¹ * Θ ‖∇ TauCeti.scherkSurfaceFun x‖ *
              MinimalSurface.partialX TauCeti.scherkSurfaceFun x *
              MinimalSurface.partialY TauCeti.scherkSurfaceFun x ∧
          ‖fderiv ℝ (asympParam ΛInv TauCeti.scherkSurfaceFun) (paramMap E x)
              (EuclideanSpace.single 0 1)‖ ^ 2 -
            ‖fderiv ℝ (asympParam ΛInv TauCeti.scherkSurfaceFun) (paramMap E x)
              (EuclideanSpace.single 1 1)‖ ^ 2 =
            (J ^ 2)⁻¹ * Θ ‖∇ TauCeti.scherkSurfaceFun x‖ *
              (MinimalSurface.partialX TauCeti.scherkSurfaceFun x ^ 2 -
                MinimalSurface.partialY TauCeti.scherkSurfaceFun x ^ 2)) ∧
        (∀ {μ : ℝ}, g.shiftNormalize.unitSlopeNormalize.HasMuDecay μ →
          ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ {t : ℝ}, 0 < t →
            |Θ t| ≤ d₁ * t ^ (2 - μ) + d₂ * t⁻¹) := by
  dsimp only
  set g3 := gHatMu 3 (by norm_num)
  have hu : IsMuSurfaceOn g3 TauCeti.scherkSurfaceFun TauCeti.scherkSquare :=
    (isMuSurfaceOn_gHatMu_three_iff_isMinimalGraphOn _ _).mpr
      MinimalSurface.isMinimalGraphOn_scherkSurfaceFun
  have hg3_eq : ∀ {t : ℝ}, 0 ≤ t → g3.shiftNormalize.unitSlopeNormalize t = gMin t := by
    intro t ht
    have hgInf : Classical.choose g3.shiftNormalize.exists_tendsto_firstDeriv = 1 :=
      tendsto_nhds_unique (Classical.choose_spec g3.shiftNormalize.exists_tendsto_firstDeriv).2
        (g3.isUnitAsympSlope_shiftNormalize isUnitAsympSlope_gHatMu_three)
    change g3.shiftNormalize t / Classical.choose g3.shiftNormalize.exists_tendsto_firstDeriv =
      gMin t
    rw [hgInf, div_one]
    exact shiftNormalize_gHatMu_three_eq ht
  have hg3_decay : g3.shiftNormalize.unitSlopeNormalize.HasMuDecay 3 := by
    obtain ⟨hμ, c₁, c₂, hc₁, hc₂, hbound⟩ := hasMuDecay_gMin
    refine ⟨hμ, c₁, c₂, hc₁, hc₂, fun {t} ht ↦ ?_⟩
    have hfd : firstDeriv g3.shiftNormalize.unitSlopeNormalize t = firstDeriv gMin t := by
      have heq : EqOn (fun s : ℝ ↦ g3.shiftNormalize.unitSlopeNormalize s)
          (fun s : ℝ ↦ gMin s) (Ici 0) := fun s (hs : 0 ≤ s) ↦ hg3_eq hs
      rw [firstDeriv_def, derivWithin_congr heq (hg3_eq ht.le), ← firstDeriv_def]
    rw [hg3_eq ht.le, hfd]
    exact hbound ht
  exact ⟨not_isNormalized_gHatMu_three, hg3_decay,
    asympConformalParam_of_isMuSurfaceOn_general g3 convex_scherkSquare hu⟩

end Papers.arxiv_2102_08714
