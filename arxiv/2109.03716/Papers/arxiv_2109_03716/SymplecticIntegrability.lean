module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jose F. Cariñena, Manuel F. Rañada, Mariano Santander, "Superintegrability on the
   3-dimensional spaces with curvature. Oscillator-related and Kepler-related systems on the Sphere
   $S^3$ and on the Hyperbolic space $H^3$", arXiv:2109.03716,
   https://arxiv.org/abs/2109.03716. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2109_03716.PhaseSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable
public import TauCeti.Geometry.Symplectic.Manifold.Opens
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# Coordinate Fréchet calculus, Liouville integrability, and maximal superintegrability

`gradCLM` calculus combinators for phase-space observables, coordinate derivatives of trigonometric
and curvature-dependent radial functions, fiberwise polynomial Jacobian criteria for dense regular
loci, and the canonical symplectic bridges to `TauCeti.SmoothTwoForm.IsIntegrableSystem` and
`IsMaximallySuperintegrableOn` on open submanifolds `TopologicalSpace.Opens PhaseSpace`.

## Main declarations

* `Papers.arxiv_2109_03716.hasFDerivAt_gradCLM_add`..`hasFDerivAt_gradCLM_inv`
* `hasFDerivAt_sin_thetaCoord`..`hasFDerivAt_curvatureCotangent_rCoord`
* `openSympForm`, `isNondegenerate_openSympForm`, `isSymplectic_openSympForm`,
  `poissonBracket_openSympForm`, `isFirstIntegral_openSympForm`,
  `isRegularPoint_comp_subtype_val_iff`, `dense_isRegularPoint_of_poly`,
  `isIntegrableSystem_openSympForm`.
* `HasFiberPolyFDeriv`, `dense_isRegularPoint_of_fiber_poly`,
  `exists_det_ne_zero_of_tendsto_atTop`, `dense_isRegularPoint_of_open_dense`.
* `IsMaximallySuperintegrableOn`, `IsMaximallySuperintegrableOn.exists_isFunctionallyIndependentAt`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 1 (Liouville integrability and maximal superintegrability for
  3-DOF Hamiltonian systems) and Sections 2.2, 3, and 4.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Polynomial Real Set TopologicalSpace
open scoped ContDiff Manifold Topology

/-- Sum rule for `gradCLM` Fréchet derivatives. -/
theorem hasFDerivAt_gradCLM_add {f g : PhaseSpace → ℝ}
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} {z : PhaseSpace}
    (hf : HasFDerivAt f (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) z)
    (hg : HasFDerivAt g (gradCLM c₀ c₁ c₂ d₀ d₁ d₂) z) :
    HasFDerivAt (fun y ↦ f y + g y)
      (gradCLM (a₀ + c₀) (a₁ + c₁) (a₂ + c₂) (b₀ + d₀) (b₁ + d₁) (b₂ + d₂)) z := by
  simpa only [gradCLM_add] using hf.fun_add hg

/-- Difference rule for `gradCLM` Fréchet derivatives. -/
theorem hasFDerivAt_gradCLM_sub {f g : PhaseSpace → ℝ}
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} {z : PhaseSpace}
    (hf : HasFDerivAt f (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) z)
    (hg : HasFDerivAt g (gradCLM c₀ c₁ c₂ d₀ d₁ d₂) z) :
    HasFDerivAt (fun y ↦ f y - g y)
      (gradCLM (a₀ - c₀) (a₁ - c₁) (a₂ - c₂) (b₀ - d₀) (b₁ - d₁) (b₂ - d₂)) z := by
  simpa only [gradCLM_sub] using hf.fun_sub hg

/-- Negation rule for `gradCLM` Fréchet derivatives. -/
theorem hasFDerivAt_gradCLM_neg {f : PhaseSpace → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} {z : PhaseSpace}
    (hf : HasFDerivAt f (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) z) :
    HasFDerivAt (fun y ↦ -f y) (gradCLM (-a₀) (-a₁) (-a₂) (-b₀) (-b₁) (-b₂)) z := by
  simpa only [gradCLM_neg] using hf.fun_neg

/-- Scalar-multiple rule for `gradCLM` Fréchet derivatives. -/
theorem hasFDerivAt_gradCLM_const_mul {c : ℝ} {f : PhaseSpace → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    {z : PhaseSpace} (hf : HasFDerivAt f (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) z) :
    HasFDerivAt (fun y ↦ c * f y)
      (gradCLM (c * a₀) (c * a₁) (c * a₂) (c * b₀) (c * b₁) (c * b₂)) z := by
  simpa only [gradCLM_smul] using hf.const_mul c

/-- Product rule for `gradCLM` Fréchet derivatives. -/
theorem hasFDerivAt_gradCLM_mul {f g : PhaseSpace → ℝ}
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} {z : PhaseSpace}
    (hf : HasFDerivAt f (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) z)
    (hg : HasFDerivAt g (gradCLM c₀ c₁ c₂ d₀ d₁ d₂) z) :
    HasFDerivAt (fun y ↦ f y * g y)
      (gradCLM (a₀ * g z + f z * c₀) (a₁ * g z + f z * c₁) (a₂ * g z + f z * c₂)
        (b₀ * g z + f z * d₀) (b₁ * g z + f z * d₁) (b₂ * g z + f z * d₂)) z :=
  (hf.mul hg).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, gradCLM_apply]
    ring)

/-- Square rule for `gradCLM` Fréchet derivatives. -/
theorem hasFDerivAt_gradCLM_sq {f : PhaseSpace → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} {z : PhaseSpace}
    (hf : HasFDerivAt f (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) z) :
    HasFDerivAt (fun y ↦ f y ^ 2)
      (gradCLM (2 * f z * a₀) (2 * f z * a₁) (2 * f z * a₂)
        (2 * f z * b₀) (2 * f z * b₁) (2 * f z * b₂)) z :=
  (hf.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, gradCLM_apply]
    ring)

/-- Reciprocal rule for `gradCLM` Fréchet derivatives. -/
theorem hasFDerivAt_gradCLM_inv {f : PhaseSpace → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} {z : PhaseSpace}
    (hf : HasFDerivAt f (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) z) (hfz : f z ≠ 0) :
    HasFDerivAt (fun y ↦ (f y)⁻¹)
      (gradCLM (-a₀ / f z ^ 2) (-a₁ / f z ^ 2) (-a₂ / f z ^ 2)
        (-b₀ / f z ^ 2) (-b₁ / f z ^ 2) (-b₂ / f z ^ 2)) z :=
  ((hasDerivAt_inv hfz).comp_hasFDerivAt z hf).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, gradCLM_apply]
    ring)

theorem hasFDerivAt_sin_thetaCoord (z : PhaseSpace) :
    HasFDerivAt (fun y ↦ Real.sin (thetaCoord y))
      (gradCLM 0 (Real.cos (thetaCoord z)) 0 0 0 0) z :=
  ((Real.hasDerivAt_sin (thetaCoord z)).comp_hasFDerivAt z
    (hasFDerivAt_thetaCoord z)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])

theorem hasFDerivAt_cos_thetaCoord (z : PhaseSpace) :
    HasFDerivAt (fun y ↦ Real.cos (thetaCoord y))
      (gradCLM 0 (-Real.sin (thetaCoord z)) 0 0 0 0) z :=
  ((Real.hasDerivAt_cos (thetaCoord z)).comp_hasFDerivAt z
    (hasFDerivAt_thetaCoord z)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])

theorem hasFDerivAt_sin_phiCoord (z : PhaseSpace) :
    HasFDerivAt (fun y ↦ Real.sin (phiCoord y)) (gradCLM 0 0 (Real.cos (phiCoord z)) 0 0 0) z :=
  ((Real.hasDerivAt_sin (phiCoord z)).comp_hasFDerivAt z (hasFDerivAt_phiCoord z)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])

theorem hasFDerivAt_cos_phiCoord (z : PhaseSpace) :
    HasFDerivAt (fun y ↦ Real.cos (phiCoord y)) (gradCLM 0 0 (-Real.sin (phiCoord z)) 0 0 0) z :=
  ((Real.hasDerivAt_cos (phiCoord z)).comp_hasFDerivAt z (hasFDerivAt_phiCoord z)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])

/-- Fréchet derivative of `Sin_κ(r)` on `PhaseSpace`. -/
theorem hasFDerivAt_curvatureSine_rCoord (κ : ℝ) (z : PhaseSpace) :
    HasFDerivAt (fun y ↦ TauCeti.curvatureSine κ (rCoord y))
      (gradCLM (TauCeti.curvatureCosine κ (rCoord z)) 0 0 0 0 0) z :=
  ((TauCeti.hasDerivAt_curvatureSine κ (rCoord z)).comp_hasFDerivAt z
    (hasFDerivAt_rCoord z)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])

theorem differentiableAt_curvatureSine_rCoord (κ : ℝ) (z : PhaseSpace) :
    DifferentiableAt ℝ (fun y ↦ TauCeti.curvatureSine κ (rCoord y)) z :=
  (hasFDerivAt_curvatureSine_rCoord κ z).differentiableAt

/-- Fréchet derivative of `Cos_κ(r)` on `PhaseSpace`. -/
theorem hasFDerivAt_curvatureCosine_rCoord (κ : ℝ) (z : PhaseSpace) :
    HasFDerivAt (fun y ↦ TauCeti.curvatureCosine κ (rCoord y))
      (gradCLM (-κ * TauCeti.curvatureSine κ (rCoord z)) 0 0 0 0 0) z :=
  ((TauCeti.hasDerivAt_curvatureCosine κ (rCoord z)).comp_hasFDerivAt z
    (hasFDerivAt_rCoord z)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])

theorem differentiableAt_curvatureCosine_rCoord (κ : ℝ) (z : PhaseSpace) :
    DifferentiableAt ℝ (fun y ↦ TauCeti.curvatureCosine κ (rCoord y)) z :=
  (hasFDerivAt_curvatureCosine_rCoord κ z).differentiableAt

/-- Fréchet derivative of `Tan_κ(r)` on `PhaseSpace`. -/
theorem hasFDerivAt_curvatureTangent_rCoord {κ : ℝ} {z : PhaseSpace}
    (hc : TauCeti.curvatureCosine κ (rCoord z) ≠ 0) :
    HasFDerivAt (fun y ↦ curvatureTangent κ (rCoord y))
      (gradCLM (1 / TauCeti.curvatureCosine κ (rCoord z) ^ 2) 0 0 0 0 0) z :=
  ((hasDerivAt_curvatureTangent hc).comp_hasFDerivAt z (hasFDerivAt_rCoord z)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])

theorem differentiableAt_curvatureTangent_rCoord {κ : ℝ} {z : PhaseSpace}
    (hc : TauCeti.curvatureCosine κ (rCoord z) ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ curvatureTangent κ (rCoord y)) z :=
  (hasFDerivAt_curvatureTangent_rCoord hc).differentiableAt

/-- Fréchet derivative of `Cot_κ(r)` on `PhaseSpace`. -/
theorem hasFDerivAt_curvatureCotangent_rCoord {κ : ℝ} {z : PhaseSpace}
    (hs : TauCeti.curvatureSine κ (rCoord z) ≠ 0) :
    HasFDerivAt (fun y ↦ TauCeti.curvatureCotangent κ (rCoord y))
      (gradCLM (-(1 / TauCeti.curvatureSine κ (rCoord z) ^ 2)) 0 0 0 0 0) z := by
  refine ((TauCeti.hasDerivAt_curvatureCotangent hs).comp_hasFDerivAt z
    (hasFDerivAt_rCoord z)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, gradCLM_apply,
    TauCeti.curvatureCotangent_def]
  have hsq : TauCeti.curvatureCosine κ (rCoord z) ^ 2 =
      1 - κ * TauCeti.curvatureSine κ (rCoord z) ^ 2 := by
    linarith [TauCeti.curvatureCosine_sq_add_mul_curvatureSine_sq κ (rCoord z)]
  field_simp
  rw [hsq]
  ring

theorem differentiableAt_curvatureCotangent_rCoord {κ : ℝ} {z : PhaseSpace}
    (hs : TauCeti.curvatureSine κ (rCoord z) ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ TauCeti.curvatureCotangent κ (rCoord y)) z :=
  (hasFDerivAt_curvatureCotangent_rCoord hs).differentiableAt

/-- Canonical symplectic two-form on any open submanifold `U : Opens PhaseSpace`, obtained by
pulling back `TauCeti.stdSymplecticForm.constSmooth`. -/
def openSympForm (U : Opens PhaseSpace) : TauCeti.SmoothTwoForm 𝓘(ℝ, PhaseSpace) U :=
  TauCeti.SmoothForm.mpullback (Subtype.val : U → PhaseSpace) contMDiff_subtype_val
    (TauCeti.stdSymplecticForm (V := ConfigSpace)).constSmooth

/-- `openSympForm U` is nondegenerate on every open submanifold `U : Opens PhaseSpace`. -/
theorem isNondegenerate_openSympForm (U : Opens PhaseSpace) :
    (openSympForm U).IsNondegenerate :=
  (TauCeti.SymplecticForm.isNondegenerate_constSmooth
    (TauCeti.stdSymplecticForm (V := ConfigSpace))).mpullback_subtype_val U

/-- `openSympForm U` is symplectic (closed and nondegenerate) on every `U : Opens PhaseSpace`. -/
theorem isSymplectic_openSympForm (U : Opens PhaseSpace) :
    (openSympForm U).IsSymplectic :=
  ⟨(TauCeti.SymplecticForm.isClosed_constSmooth _).mpullback _ _,
    isNondegenerate_openSympForm U⟩

/-- The Poisson bracket on `openSympForm U` agrees with `pb` on `PhaseSpace`. -/
theorem poissonBracket_openSympForm (U : Opens PhaseSpace) {f g : PhaseSpace → ℝ} {z : U}
    (hf : DifferentiableAt ℝ f z.1) (hg : DifferentiableAt ℝ g z.1) :
    (openSympForm U).poissonBracket (f ∘ Subtype.val) (g ∘ Subtype.val) z = pb f g z.1 := by
  have hnd := TauCeti.SymplecticForm.isNondegenerate_constSmooth
    (TauCeti.stdSymplecticForm (V := ConfigSpace))
  have hsurj : Surjective (mfderiv 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, PhaseSpace)
      (Subtype.val : U → PhaseSpace) z) := by
    rw [TauCeti.Manifold.mfderiv_subtype_val]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace)) z).surjective
  rw [(isNondegenerate_openSympForm U).poissonBracket_comp hnd contMDiff_subtype_val rfl hsurj
    hf.mdifferentiableAt hg.mdifferentiableAt, TauCeti.SymplecticForm.poissonBracket_constSmooth,
    ← pb_def]

/-- Vanishing of `pb g H` on `U` makes `g` a `TauCeti.SmoothTwoForm.IsFirstIntegral` of `H` on
`openSympForm U`. -/
theorem isFirstIntegral_openSympForm (U : Opens PhaseSpace) {H g : PhaseSpace → ℝ}
    (hH : ∀ z ∈ U, DifferentiableAt ℝ H z) (hg : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hpb : ∀ z ∈ U, pb g H z = 0) :
    (openSympForm U).IsFirstIntegral (H ∘ Subtype.val) (g ∘ Subtype.val) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro z
  rw [poissonBracket_openSympForm U (hg z.1 z.2) (hH z.1 z.2), hpb z.1 z.2]

/-- Regularity on `U : Opens PhaseSpace` is equivalent to functional independence on `PhaseSpace`.
-/
theorem isRegularPoint_comp_subtype_val_iff {U : Opens PhaseSpace} {k : ℕ}
    {F : PhaseSpace → Fin k → ℝ} {z : U}
    (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) z.1) :
    TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin k → ℝ) (F ∘ Subtype.val) z ↔
      IsFunctionallyIndependentAt F z.1 := by
  have hFd : DifferentiableAt ℝ F z.1 := differentiableAt_pi.mpr hF
  have hsurj := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace)) z).surjective
  rw [TauCeti.isRegularPoint_iff, mfderiv_comp z hFd.mdifferentiableAt
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    ContinuousLinearMap.coe_comp, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, hsurj.of_comp_iff,
    ← TauCeti.isRegularPoint_iff,
    isFunctionallyIndependentAt_iff_isRegularPoint hF]

/-- Polynomial perturbation criterion for density of regular points of `k` observables on
`U : Opens PhaseSpace`. -/
theorem dense_isRegularPoint_of_poly {U : Opens PhaseSpace} {k : ℕ}
    {F : PhaseSpace → Fin k → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    (hpoly : ∀ z ∈ U, ∃ (w : PhaseSpace) (v : Fin k → PhaseSpace) (P : ℝ[X]),
      P ≠ 0 ∧ ∀ t : ℝ, z + t • w ∈ U →
        Matrix.det (Matrix.of fun i j : Fin k ↦
          fderiv ℝ (fun y ↦ F y i) (z + t • w) (v j)) = P.eval t) :
    Dense {z : U | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin k → ℝ)
      (F ∘ Subtype.val) z} := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  obtain ⟨z₀, hz₀W⟩ := hWne
  obtain ⟨w, v, P, hP, hdet⟩ := hpoly z₀.1 z₀.2
  have hWopen : IsOpen ((Subtype.val : U → PhaseSpace) '' W) :=
    U.isOpen.isOpenMap_subtype_val W hW
  have hcont : Continuous fun t : ℝ ↦ z₀.1 + t • w :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem0 : z₀.1 + (0 : ℝ) • w ∈ (Subtype.val : U → PhaseSpace) '' W := by
    simpa using Set.mem_image_of_mem Subtype.val hz₀W
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hWopen.preimage hcont) 0 hmem0
  have hInf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
  have hFin : (P.roots.toFinset : Set ℝ).Finite := P.roots.toFinset.finite_toSet
  obtain ⟨t, ⟨ht0, htδ⟩, htn⟩ := (hInf.sdiff hFin).nonempty
  have hne : P.eval t ≠ 0 := by
    intro h0
    exact htn (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hP).mpr h0)))
  have htball : dist t 0 < δ := by
    simpa [Real.dist_eq, abs_of_pos ht0] using htδ
  obtain ⟨z', hz'W, hz'eq⟩ := hball htball
  refine ⟨z', hz'W, ?_⟩
  have hFz' : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) z'.1 := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).contDiff.comp_contDiffOn
      hF).contDiffAt (U.isOpen.mem_nhds z'.2) |>.differentiableAt (by simp)
  rw [Set.mem_ofPred_eq, isRegularPoint_comp_subtype_val_iff hFz']
  refine isFunctionallyIndependentAt_of_eval_det_ne_zero v ?_
  dsimp only at hz'eq
  rw [hz'eq, hdet t (hz'eq ▸ z'.2)]
  exact hne

/-- Bridge showing a smooth, involutive triple `F : PhaseSpace → Fin 3 → ℝ` satisfying the
polynomial Jacobian criterion forms a `TauCeti.SmoothTwoForm.IsIntegrableSystem` on
`openSympForm U`. -/
theorem isIntegrableSystem_openSympForm {U : Opens PhaseSpace} {F : PhaseSpace → Fin 3 → ℝ}
    (hF : ContDiffOn ℝ ∞ F U)
    (hpb : ∀ i j, ∀ z ∈ U, pb (fun y ↦ F y i) (fun y ↦ F y j) z = 0)
    (hpoly : ∀ z ∈ U, ∃ (w : PhaseSpace) (v : Fin 3 → PhaseSpace) (P : ℝ[X]),
      P ≠ 0 ∧ ∀ t : ℝ, z + t • w ∈ U →
        Matrix.det (Matrix.of fun i j : Fin 3 ↦
          fderiv ℝ (fun y ↦ F y i) (z + t • w) (v j)) = P.eval t) :
    (openSympForm U).IsIntegrableSystem (F ∘ Subtype.val) where
  contMDiff := (contMDiffOn_iff_contDiffOn.2 hF).comp_contMDiff contMDiff_subtype_val Subtype.prop
  poissonBracket_eq_zero i j z := by
    have hFi : DifferentiableAt ℝ (fun y ↦ F y i) z.1 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp_contDiffOn
        hF).contDiffAt (U.isOpen.mem_nhds z.2) |>.differentiableAt (by simp)
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) z.1 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff.comp_contDiffOn
        hF).contDiffAt (U.isOpen.mem_nhds z.2) |>.differentiableAt (by simp)
    change (openSympForm U).poissonBracket ((fun y ↦ F y i) ∘ Subtype.val)
      ((fun y ↦ F y j) ∘ Subtype.val) z = 0
    rw [poissonBracket_openSympForm U hFi hFj]
    exact hpb i j z.1 z.2
  dense_setOf_isRegularPoint := dense_isRegularPoint_of_poly hF hpoly
  two_mul_card_eq_finrank := by
    simp

/-- `HasFiberPolyFDeriv U f` expresses that `f` is differentiable on `U` and that along any
momentum-fiber line `t ↦ (q, p + t • u)` over `U`, both `f` and its directional Fréchet derivatives
vary as polynomials in `t`. -/
def HasFiberPolyFDeriv (U : Opens PhaseSpace) (f : PhaseSpace → ℝ) : Prop :=
  (∀ z ∈ U, DifferentiableAt ℝ f z) ∧
    ∀ (q p u : ConfigSpace), (q, p) ∈ U →
      (∃ P₀ : ℝ[X], ∀ t : ℝ, f (q, p + t • u) = P₀.eval t) ∧
      ∀ v : PhaseSpace, ∃ P₁ : ℝ[X], ∀ t : ℝ, fderiv ℝ f (q, p + t • u) v = P₁.eval t

/-- Every differentiable observable on `U` that depends only on the configuration coordinate `z.1`
satisfies `HasFiberPolyFDeriv U`. -/
theorem hasFiberPolyFDeriv_of_indep_snd {U : Opens PhaseSpace} {f : PhaseSpace → ℝ}
    (hd : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hind : ∀ q p₁ p₂ : ConfigSpace, f (q, p₁) = f (q, p₂)) :
    HasFiberPolyFDeriv U f := by
  refine ⟨hd, fun q p u hqp ↦ ⟨⟨Polynomial.C (f (q, p)), fun t ↦ ?_⟩, fun v ↦ ?_⟩⟩
  · rw [hind q (p + t • u) p, Polynomial.eval_C]
  · let g : ConfigSpace → ℝ := fun q' ↦ f (q', p)
    have hg : DifferentiableAt ℝ g q :=
      (hd (q, p) hqp).comp q (differentiableAt_id.prodMk (differentiableAt_const p))
    have hfeq : f = g ∘ ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace := by
      ext y
      exact hind y.1 y.2 p
    refine ⟨Polynomial.C (fderiv ℝ g q v.1), fun t ↦ ?_⟩
    have hdf : HasFDerivAt f ((fderiv ℝ g q).comp
        (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace)) (q, p + t • u) := by
      rw [hfeq]
      exact hg.hasFDerivAt.comp (q, p + t • u)
        (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace).hasFDerivAt
    rw [hdf.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Polynomial.eval_C]

/-- Every continuous linear functional `L : PhaseSpace →L[ℝ] ℝ` satisfies `HasFiberPolyFDeriv U`. -/
theorem hasFiberPolyFDeriv_clm (U : Opens PhaseSpace) (L : PhaseSpace →L[ℝ] ℝ) :
    HasFiberPolyFDeriv U L := by
  refine ⟨fun z _ ↦ L.differentiableAt, fun q p u _ ↦ ⟨⟨Polynomial.C (L (q, p)) +
    Polynomial.C (L (0, u)) * Polynomial.X, fun t ↦ ?_⟩, fun v ↦ ⟨Polynomial.C (L v), fun t ↦ ?_⟩⟩⟩
  · have hsplit : ((q, p + t • u) : PhaseSpace) = (q, p) + t • ((0 : ConfigSpace), u) :=
      Prod.ext (by simp) (by simp)
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    simp [mul_comm t]
  · rw [L.fderiv, Polynomial.eval_C]

theorem hasFiberPolyFDeriv_prCoord (U : Opens PhaseSpace) : HasFiberPolyFDeriv U prCoord := by
  have heq : prCoord = ⇑(gradCLM 0 0 0 1 0 0) := funext fun v ↦ by simp
  rw [heq]
  exact hasFiberPolyFDeriv_clm U (gradCLM 0 0 0 1 0 0)

theorem hasFiberPolyFDeriv_pthetaCoord (U : Opens PhaseSpace) :
    HasFiberPolyFDeriv U pthetaCoord := by
  have heq : pthetaCoord = ⇑(gradCLM 0 0 0 0 1 0) := funext fun v ↦ by simp
  rw [heq]
  exact hasFiberPolyFDeriv_clm U (gradCLM 0 0 0 0 1 0)

theorem hasFiberPolyFDeriv_pphiCoord (U : Opens PhaseSpace) : HasFiberPolyFDeriv U pphiCoord := by
  have heq : pphiCoord = ⇑(gradCLM 0 0 0 0 0 1) := funext fun v ↦ by simp
  rw [heq]
  exact hasFiberPolyFDeriv_clm U (gradCLM 0 0 0 0 0 1)

theorem hasFiberPolyFDeriv_const (U : Opens PhaseSpace) (c : ℝ) :
    HasFiberPolyFDeriv U (fun _ ↦ c) :=
  hasFiberPolyFDeriv_of_indep_snd (fun _ _ ↦ differentiableAt_const c) (fun _ _ _ ↦ rfl)

theorem HasFiberPolyFDeriv.add {U : Opens PhaseSpace} {f g : PhaseSpace → ℝ}
    (hf : HasFiberPolyFDeriv U f) (hg : HasFiberPolyFDeriv U g)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (fun y ↦ f y + g y) := by
  refine ⟨fun z hz ↦ (hf.1 z hz).fun_add (hg.1 z hz), fun q p u hqp ↦ ?_⟩
  obtain ⟨⟨Pf₀, hPf₀⟩, hPf₁⟩ := hf.2 q p u hqp
  obtain ⟨⟨Pg₀, hPg₀⟩, hPg₁⟩ := hg.2 q p u hqp
  refine ⟨⟨Pf₀ + Pg₀, fun t ↦ by simp [hPf₀ t, hPg₀ t]⟩, fun v ↦ ?_⟩
  obtain ⟨Pf₁, hPf₁v⟩ := hPf₁ v
  obtain ⟨Pg₁, hPg₁v⟩ := hPg₁ v
  refine ⟨Pf₁ + Pg₁, fun t ↦ ?_⟩
  have hmem : (q, p + t • u) ∈ U := hU q p (p + t • u) hqp
  rw [fderiv_fun_add (hf.1 _ hmem) (hg.1 _ hmem), FunLike.coe_add, Pi.add_apply, hPf₁v t, hPg₁v t,
    Polynomial.eval_add]

theorem HasFiberPolyFDeriv.neg {U : Opens PhaseSpace} {f : PhaseSpace → ℝ}
    (hf : HasFiberPolyFDeriv U f) : HasFiberPolyFDeriv U (fun y ↦ -f y) := by
  refine ⟨fun z hz ↦ (hf.1 z hz).fun_neg, fun q p u hqp ↦ ?_⟩
  obtain ⟨⟨Pf₀, hPf₀⟩, hPf₁⟩ := hf.2 q p u hqp
  refine ⟨⟨-Pf₀, fun t ↦ by simp [hPf₀ t]⟩, fun v ↦ ?_⟩
  obtain ⟨Pf₁, hPf₁v⟩ := hPf₁ v
  refine ⟨-Pf₁, fun t ↦ ?_⟩
  rw [fderiv_fun_neg, FunLike.coe_neg, Pi.neg_apply, hPf₁v t, Polynomial.eval_neg]

theorem HasFiberPolyFDeriv.sub {U : Opens PhaseSpace} {f g : PhaseSpace → ℝ}
    (hf : HasFiberPolyFDeriv U f) (hg : HasFiberPolyFDeriv U g)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (fun y ↦ f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hU

theorem HasFiberPolyFDeriv.const_mul {U : Opens PhaseSpace} (c : ℝ) {f : PhaseSpace → ℝ}
    (hf : HasFiberPolyFDeriv U f) (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (fun y ↦ c * f y) := by
  refine ⟨fun z hz ↦ (hf.1 z hz).const_mul c, fun q p u hqp ↦ ?_⟩
  obtain ⟨⟨Pf₀, hPf₀⟩, hPf₁⟩ := hf.2 q p u hqp
  refine ⟨⟨Polynomial.C c * Pf₀, fun t ↦ by simp [hPf₀ t]⟩, fun v ↦ ?_⟩
  obtain ⟨Pf₁, hPf₁v⟩ := hPf₁ v
  refine ⟨Polynomial.C c * Pf₁, fun t ↦ ?_⟩
  have hmem : (q, p + t • u) ∈ U := hU q p (p + t • u) hqp
  rw [fderiv_const_mul (hf.1 _ hmem), FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hPf₁v t,
    Polynomial.eval_mul, Polynomial.eval_C]

theorem HasFiberPolyFDeriv.mul {U : Opens PhaseSpace} {f g : PhaseSpace → ℝ}
    (hf : HasFiberPolyFDeriv U f) (hg : HasFiberPolyFDeriv U g)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (fun y ↦ f y * g y) := by
  refine ⟨fun z hz ↦ (hf.1 z hz).mul (hg.1 z hz), fun q p u hqp ↦ ?_⟩
  obtain ⟨⟨Pf₀, hPf₀⟩, hPf₁⟩ := hf.2 q p u hqp
  obtain ⟨⟨Pg₀, hPg₀⟩, hPg₁⟩ := hg.2 q p u hqp
  refine ⟨⟨Pf₀ * Pg₀, fun t ↦ by simp [hPf₀ t, hPg₀ t]⟩, fun v ↦ ?_⟩
  obtain ⟨Pf₁, hPf₁v⟩ := hPf₁ v
  obtain ⟨Pg₁, hPg₁v⟩ := hPg₁ v
  refine ⟨Pf₀ * Pg₁ + Pg₀ * Pf₁, fun t ↦ ?_⟩
  have hmem : (q, p + t • u) ∈ U := hU q p (p + t • u) hqp
  rw [fderiv_fun_mul (hf.1 _ hmem) (hg.1 _ hmem), FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hPf₀ t, hPg₀ t, hPf₁v t, hPg₁v t]
  simp

theorem HasFiberPolyFDeriv.sq {U : Opens PhaseSpace} {f : PhaseSpace → ℝ}
    (hf : HasFiberPolyFDeriv U f) (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (fun y ↦ f y ^ 2) := by
  simpa only [pow_two] using hf.mul hf hU

/-- Fiberwise polynomial criterion: if `U` is invariant under momentum translations, each component
of `F` has fiber-polynomial Fréchet derivatives, and over every configuration `q` in `U` there exist
a momentum `p₀` and `k` tangent vectors `v` with nonzero Jacobian determinant at `(q, p₀)`, then
the regular locus of `F` is dense in `U`. -/
theorem dense_isRegularPoint_of_fiber_poly {U : Opens PhaseSpace} {k : ℕ}
    {F : PhaseSpace → Fin k → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U)
    (hpoly : ∀ i : Fin k, HasFiberPolyFDeriv U (fun y ↦ F y i))
    (hdet : ∀ q : ConfigSpace, (q, 0) ∈ U → ∃ (p₀ : ConfigSpace) (v : Fin k → PhaseSpace),
      Matrix.det (Matrix.of fun i j : Fin k ↦
        fderiv ℝ (fun y ↦ F y i) (q, p₀) (v j)) ≠ 0) :
    Dense {z : U | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin k → ℝ)
      (F ∘ Subtype.val) z} := by
  refine dense_isRegularPoint_of_poly hF fun z hz ↦ ?_
  obtain ⟨p₀, v, hdet₀⟩ := hdet z.1 (hU z.1 z.2 0 hz)
  let u : ConfigSpace := p₀ - z.2
  let w : PhaseSpace := (0, u)
  choose Pij hPij using fun i j : Fin k ↦ ((hpoly i).2 z.1 z.2 u hz).2 (v j)
  let P : ℝ[X] := Matrix.det (Matrix.of Pij)
  have heval : ∀ t : ℝ, Matrix.det (Matrix.of fun i j : Fin k ↦
      fderiv ℝ (fun y ↦ F y i) (z + t • w) (v j)) = P.eval t := by
    intro t
    have hztw : z + t • w = (z.1, z.2 + t • u) := Prod.ext (by simp [w]) (by simp [w])
    rw [hztw]
    have hmap := RingHom.map_det (Polynomial.evalRingHom t) (Matrix.of Pij)
    have hmat : Matrix.of (fun i j ↦ fderiv ℝ (fun y ↦ F y i) (z.1, z.2 + t • u) (v j)) =
        (Matrix.of Pij).map (Polynomial.evalRingHom t) := by
      ext i j
      simp [hPij]
    rw [hmat]
    simpa [P] using hmap.symm
  have hPne : P ≠ 0 := by
    intro h0
    have h1 := heval 1
    have hz1 : z + (1 : ℝ) • w = (z.1, p₀) := Prod.ext (by simp [w]) (by simp [w, u])
    rw [hz1, h0, Polynomial.eval_zero] at h1
    exact hdet₀ h1
  exact ⟨w, v, P, hPne, fun t _ ↦ heval t⟩

/-- Asymptotic scaling lemma: if scaling rows by `rowScale i s` makes the Jacobian matrix along
`(q, p s)` converge as `s → +∞` to a nonsingular matrix `M`, then some `s > 0` yields a nonsingular
unscaled Jacobian at `(q, p s)`. -/
theorem exists_det_ne_zero_of_tendsto_atTop {k : ℕ} {F : PhaseSpace → Fin k → ℝ}
    {q : ConfigSpace} {p : ℝ → ConfigSpace} {v : ℝ → Fin k → PhaseSpace}
    (rowScale : Fin k → ℝ → ℝ) {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.det ≠ 0)
    (htend : ∀ i j : Fin k, Tendsto (fun s : ℝ ↦
      rowScale i s * fderiv ℝ (fun y ↦ F y i) (q, p s) (v s j)) atTop (𝓝 (M i j))) :
    ∃ (p₀ : ConfigSpace) (v₀ : Fin k → PhaseSpace),
      Matrix.det (Matrix.of fun i j : Fin k ↦
        fderiv ℝ (fun y ↦ F y i) (q, p₀) (v₀ j)) ≠ 0 := by
  let A : ℝ → Matrix (Fin k) (Fin k) ℝ := fun s ↦
    Matrix.of fun i j : Fin k ↦ rowScale i s * fderiv ℝ (fun y ↦ F y i) (q, p s) (v s j)
  have hAtend : Tendsto A atTop (𝓝 M) := tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr (htend i)
  have hdet_tend : Tendsto (fun s ↦ (A s).det) atTop (𝓝 M.det) :=
    (continuous_id.matrix_det.continuousAt).tendsto.comp hAtend
  have hev : ∀ᶠ s : ℝ in atTop, (A s).det ≠ 0 := hdet_tend.eventually_ne hM
  obtain ⟨s, _, hsdet⟩ := (eventually_gt_atTop (0 : ℝ)).and hev |>.exists
  refine ⟨p s, v s, fun h0 ↦ hsdet ?_⟩
  have hmul : (A s).det = (∏ i : Fin k, rowScale i s) *
      Matrix.det (Matrix.of fun i j : Fin k ↦ fderiv ℝ (fun y ↦ F y i) (q, p s) (v s j)) := by
    simpa [A] using Matrix.det_mul_column (fun i ↦ rowScale i s)
      (Matrix.of fun i j : Fin k ↦ fderiv ℝ (fun y ↦ F y i) (q, p s) (v s j))
  rw [hmul, h0, mul_zero]

/-- Transfer of dense regular points from a smaller open dense submanifold `V` to an ambient open
submanifold `U`. -/
theorem dense_isRegularPoint_of_open_dense {V U : Opens PhaseSpace} {k : ℕ}
    {F : PhaseSpace → Fin k → ℝ} (hVU : (V : Set PhaseSpace) ⊆ U)
    (hdenseVU : Dense {z : U | z.1 ∈ V})
    (hdenseV : Dense {z : V | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin k → ℝ)
      (F ∘ Subtype.val) z}) :
    Dense {z : U | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin k → ℝ)
      (F ∘ Subtype.val) z} := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  obtain ⟨z₀, hz₀W, hz₀V⟩ := hdenseVU.inter_open_nonempty W hW hWne
  let W' : Set V := {y : V | (⟨y.1, hVU y.2⟩ : U) ∈ W}
  have hW'open : IsOpen W' := hW.preimage (continuous_subtype_val.subtype_mk fun y ↦ hVU y.2)
  have hW'ne : W'.Nonempty := ⟨⟨z₀.1, hz₀V⟩, hz₀W⟩
  obtain ⟨y, hyW', hyReg⟩ := hdenseV.inter_open_nonempty W' hW'open hW'ne
  let yU : U := ⟨y.1, hVU y.2⟩
  refine ⟨yU, hyW', ?_⟩
  have hFy : ∀ i, DifferentiableAt ℝ (fun x ↦ F x i) y.1 :=
    differentiableAt_pi.mp (mdifferentiableAt_iff_differentiableAt.mp
      (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.mp
        (TauCeti.IsRegularPoint.mdifferentiableAt hyReg)))
  change TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin k → ℝ)
    (F ∘ (Subtype.val : U → PhaseSpace)) yU
  rw [isRegularPoint_comp_subtype_val_iff (U := U) (z := yU) hFy]
  exact (isRegularPoint_comp_subtype_val_iff (U := V) (z := y) hFy).mp hyReg

/-- A 3-degree-of-freedom Hamiltonian `H` on an open 6-dimensional phase-space domain
`U : Opens PhaseSpace` is maximally superintegrable via a Liouville triple
`F : PhaseSpace → Fin 3 → ℝ` and a 5-tuple `G : PhaseSpace → Fin 5 → ℝ` if `F` is a
`TauCeti.SmoothTwoForm.IsIntegrableSystem` of first integrals of `H` and `G` consists of 5 smooth
first integrals of `H` whose regular (functionally independent) locus is dense in `U`. -/
structure IsMaximallySuperintegrableOn (U : Opens PhaseSpace) (H : PhaseSpace → ℝ)
    (F : PhaseSpace → Fin 3 → ℝ) (G : PhaseSpace → Fin 5 → ℝ) : Prop where
  /-- `F` forms a Liouville integrable system on `(U, openSympForm U)`. -/
  integrableSystem : (openSympForm U).IsIntegrableSystem (F ∘ (Subtype.val : U → PhaseSpace))
  /-- Every component of `F` is a first integral of `H` on `U`. -/
  firstIntegral_liouville : ∀ i : Fin 3,
    (openSympForm U).IsFirstIntegral (H ∘ (Subtype.val : U → PhaseSpace))
      ((fun y ↦ F y i) ∘ (Subtype.val : U → PhaseSpace))
  /-- The 5-tuple `G` is smooth on `U`. -/
  contMDiff_super :
    ContMDiff 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin 5 → ℝ) ∞ (G ∘ (Subtype.val : U → PhaseSpace))
  /-- Every component of `G` is a first integral of `H` on `U`. -/
  firstIntegral_super : ∀ j : Fin 5,
    (openSympForm U).IsFirstIntegral (H ∘ (Subtype.val : U → PhaseSpace))
      ((fun y ↦ G y j) ∘ (Subtype.val : U → PhaseSpace))
  /-- The regular (functionally independent) locus of `G` is dense in `U`. -/
  dense_isRegularPoint_super :
    Dense {z : U | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin 5 → ℝ)
      (G ∘ (Subtype.val : U → PhaseSpace)) z}

/-- On any nonempty open domain `U`, maximal superintegrability yields an explicit point `z ∈ U`
where all 5 first integrals in `G` are functionally independent (`dG₀ ∧ ⋯ ∧ dG₄ ≠ 0`). -/
theorem IsMaximallySuperintegrableOn.exists_isFunctionallyIndependentAt
    {U : Opens PhaseSpace} {H : PhaseSpace → ℝ} {F : PhaseSpace → Fin 3 → ℝ}
    {G : PhaseSpace → Fin 5 → ℝ} (h : IsMaximallySuperintegrableOn U H F G)
    (hne : (U : Set PhaseSpace).Nonempty) :
    ∃ z ∈ U, IsFunctionallyIndependentAt G z := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨z, _, hzReg⟩ := h.dense_isRegularPoint_super.inter_open_nonempty
    Set.univ isOpen_univ ⟨⟨x₀, hx₀⟩, trivial⟩
  have hGz : ∀ i, DifferentiableAt ℝ (fun x ↦ G x i) z.1 :=
    differentiableAt_pi.mp (mdifferentiableAt_iff_differentiableAt.mp
      (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.mp
        (TauCeti.IsRegularPoint.mdifferentiableAt hzReg)))
  exact ⟨z.1, z.2, (isRegularPoint_comp_subtype_val_iff hGz).mp hzReg⟩

theorem mem_regularSphericalOpen_snd (κ : ℝ) (q p p' : ConfigSpace)
    (h : (q, p) ∈ regularSphericalOpen κ) : (q, p') ∈ regularSphericalOpen κ := by
  simpa [isRegularSpherical_iff] using (isRegularSpherical_iff.mp (mem_regularSphericalOpen.mp h))

theorem mem_regularHemisphereOpen_snd (κ : ℝ) (q p p' : ConfigSpace)
    (h : (q, p) ∈ regularHemisphereOpen κ) : (q, p') ∈ regularHemisphereOpen κ := by
  simpa [isRegularHemisphere_iff] using
    (isRegularHemisphere_iff.mp (mem_regularHemisphereOpen.mp h))

theorem mem_regularOctantOpen_snd (κ : ℝ) (q p p' : ConfigSpace)
    (h : (q, p) ∈ regularOctantOpen κ) : (q, p') ∈ regularOctantOpen κ := by
  simpa [isRegularOctant_iff, isRegularHemisphere_iff] using
    (isRegularOctant_iff.mp (mem_regularOctantOpen.mp h))

private theorem eventually_ne_zero_of_hasDerivAt {f : ℝ → ℝ} {f' x₀ : ℝ}
    (hf : HasDerivAt f f' x₀) (hne : f x₀ ≠ 0 ∨ f' ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, f (x₀ + t) ≠ 0 := by
  have hcont_add : Continuous fun t : ℝ ↦ x₀ + t := continuous_const.add continuous_id
  have hmap0 : Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝 0) (𝓝 x₀) := by
    simpa using hcont_add.continuousAt (x := (0 : ℝ)).tendsto
  have hmap : Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝[≠] 0) (𝓝[≠] x₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hmap0.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simpa using ht
  by_cases hfx : f x₀ = 0
  · have hf' : f' ≠ 0 := hne.resolve_left (not_not.mpr hfx)
    have hsl : ∀ᶠ y : ℝ in 𝓝[≠] x₀, slope f x₀ y ≠ 0 := hf.tendsto_slope.eventually_ne hf'
    filter_upwards [hmap.eventually hsl] with t ht h0
    exact ht (by simp [slope_def_field, h0, hfx])
  · exact (hmap0.mono_left nhdsWithin_le_nhds).eventually (hf.continuousAt.eventually_ne hfx)

/-- `regularOctantOpen κ` is open and dense inside `regularSphericalOpen κ`. -/
theorem dense_regularOctant_in_regularSpherical (κ : ℝ) :
    Dense {z : regularSphericalOpen κ | z.1 ∈ regularOctantOpen κ} := by
  rw [dense_iff_inter_open]
  intro W hW ⟨z₀, hz₀W⟩
  have hWopen : IsOpen ((Subtype.val : regularSphericalOpen κ → PhaseSpace) '' W) :=
    (regularSphericalOpen κ).isOpen.isOpenMap_subtype_val W hW
  let w : PhaseSpace := mkPhase 1 1 1 0 0 0
  have hcont : Continuous fun t : ℝ ↦ z₀.1 + t • w :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem0 : (0 : ℝ) ∈ (fun t : ℝ ↦ z₀.1 + t • w) ⁻¹'
      ((Subtype.val : regularSphericalOpen κ → PhaseSpace) '' W) := by
    simpa [Set.mem_preimage] using
      Set.mem_image_of_mem (Subtype.val : regularSphericalOpen κ → PhaseSpace) hz₀W
  have hWnhds : ∀ᶠ t : ℝ in 𝓝[≠] 0, z₀.1 + t • w ∈
      (Subtype.val : regularSphericalOpen κ → PhaseSpace) '' W :=
    Filter.mem_of_superset (nhdsWithin_le_nhds ((hWopen.preimage hcont).mem_nhds hmem0)) fun _ h ↦ h
  have ⟨hs₀, hθ₀⟩ := isRegularSpherical_iff.mp (mem_regularSphericalOpen.mp z₀.2)
  have hSin : ∀ᶠ t : ℝ in 𝓝[≠] 0, TauCeti.curvatureSine κ (rCoord z₀ + t) ≠ 0 :=
    eventually_ne_zero_of_hasDerivAt (TauCeti.hasDerivAt_curvatureSine κ (rCoord z₀)) (Or.inl hs₀)
  have hCos : ∀ᶠ t : ℝ in 𝓝[≠] 0, TauCeti.curvatureCosine κ (rCoord z₀ + t) ≠ 0 := by
    refine eventually_ne_zero_of_hasDerivAt (TauCeti.hasDerivAt_curvatureCosine κ (rCoord z₀)) ?_
    by_cases hc : TauCeti.curvatureCosine κ (rCoord z₀) = 0
    · right
      have hsq := TauCeti.curvatureCosine_sq_add_mul_curvatureSine_sq κ (rCoord z₀)
      rw [hc] at hsq
      intro h0
      have : (1 : ℝ) = 0 := by linear_combination -hsq - TauCeti.curvatureSine κ (rCoord z₀) * h0
      norm_num at this
    · exact Or.inl hc
  have hsinθ : ∀ᶠ t : ℝ in 𝓝[≠] 0, Real.sin (thetaCoord z₀ + t) ≠ 0 :=
    eventually_ne_zero_of_hasDerivAt (Real.hasDerivAt_sin (thetaCoord z₀)) (Or.inl hθ₀)
  have hcosθ : ∀ᶠ t : ℝ in 𝓝[≠] 0, Real.cos (thetaCoord z₀ + t) ≠ 0 :=
    eventually_ne_zero_of_hasDerivAt (Real.hasDerivAt_cos (thetaCoord z₀))
      (Or.inr (neg_ne_zero.mpr hθ₀))
  have hcosφ : ∀ᶠ t : ℝ in 𝓝[≠] 0, Real.cos (phiCoord z₀ + t) ≠ 0 := by
    refine eventually_ne_zero_of_hasDerivAt (Real.hasDerivAt_cos (phiCoord z₀)) ?_
    by_cases hc : Real.cos (phiCoord z₀) = 0
    · right
      intro hs
      have h1 := Real.sin_sq_add_cos_sq (phiCoord z₀)
      rw [hc, neg_eq_zero.mp hs] at h1
      norm_num at h1
    · exact Or.inl hc
  have hsinφ : ∀ᶠ t : ℝ in 𝓝[≠] 0, Real.sin (phiCoord z₀ + t) ≠ 0 := by
    refine eventually_ne_zero_of_hasDerivAt (Real.hasDerivAt_sin (phiCoord z₀)) ?_
    by_cases hs : Real.sin (phiCoord z₀) = 0
    · right
      intro hc
      have h1 := Real.sin_sq_add_cos_sq (phiCoord z₀)
      rw [hs, hc] at h1
      norm_num at h1
    · exact Or.inl hs
  obtain ⟨t, htW, htS, htC, htsθ, htcθ, htcφ, htsφ⟩ :=
    (hWnhds.and (hSin.and (hCos.and (hsinθ.and (hcosθ.and (hcosφ.and hsinφ)))))).exists
  obtain ⟨z', hz'W, hz'eq⟩ := htW
  refine ⟨z', hz'W, mem_regularOctantOpen.mpr (isRegularOctant_iff.mpr ?_)⟩
  have hr : rCoord z'.1 = rCoord z₀ + t := by
    rw [hz'eq]
    simp [w]
  have hθ : thetaCoord z'.1 = thetaCoord z₀ + t := by
    rw [hz'eq]
    simp [w]
  have hφ : phiCoord z'.1 = phiCoord z₀ + t := by
    rw [hz'eq]
    simp [w]
  exact ⟨isRegularHemisphere_iff.mpr ⟨hr ▸ htS, hr ▸ htC, hθ ▸ htsθ⟩,
    hθ ▸ htcθ, hφ ▸ htcφ, hφ ▸ htsφ⟩

/-- `regularOctantOpen κ` is open and dense inside `regularHemisphereOpen κ`. -/
theorem dense_regularOctant_in_regularHemisphere (κ : ℝ) :
    Dense {z : regularHemisphereOpen κ | z.1 ∈ regularOctantOpen κ} := by
  rw [dense_iff_inter_open]
  intro W hW ⟨z₀, hz₀W⟩
  let W' : Set (regularSphericalOpen κ) :=
    {y | ∃ hy : y.1 ∈ regularHemisphereOpen κ, (⟨y.1, hy⟩ : regularHemisphereOpen κ) ∈ W}
  have hW'open : IsOpen W' := by
    have heq : W' = (Subtype.val : regularSphericalOpen κ → PhaseSpace) ⁻¹'
        ((Subtype.val : regularHemisphereOpen κ → PhaseSpace) '' W) := by
      ext y
      constructor
      · rintro ⟨hy, hyW⟩
        exact ⟨⟨y.1, hy⟩, hyW, rfl⟩
      · rintro ⟨x, hxW, hxeq⟩
        have hyH : y.1 ∈ regularHemisphereOpen κ := by
          rw [← hxeq]
          exact x.2
        refine ⟨hyH, ?_⟩
        have hsub : (⟨y.1, hyH⟩ : regularHemisphereOpen κ) = x := Subtype.ext hxeq.symm
        rw [hsub]
        exact hxW
    rw [heq]
    exact ((regularHemisphereOpen κ).isOpen.isOpenMap_subtype_val W hW).preimage
      continuous_subtype_val
  have hW'ne : W'.Nonempty :=
    ⟨⟨z₀.1, mem_regularSphericalOpen.mpr
      (mem_regularHemisphereOpen.mp z₀.2).isRegularSpherical⟩, z₀.2, hz₀W⟩
  obtain ⟨y, ⟨hyH, hyW⟩, hyOct⟩ :=
    (dense_regularOctant_in_regularSpherical κ).inter_open_nonempty W' hW'open hW'ne
  exact ⟨⟨y.1, hyH⟩, hyW, hyOct⟩

end Papers.arxiv_2109_03716
