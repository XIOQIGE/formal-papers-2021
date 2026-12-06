module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre M. Tartakovsky, "Time-dependent stochastic basis adaptation for uncertainty
   quantification", arXiv:2103.03316 (v1, 2021-03-04), https://arxiv.org/abs/2103.03316.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03316.BasisAdaptationGaussian
public import Papers.arxiv_2103_03316.LinearDiffusionBenchmark
public import Papers.arxiv_2103_03316.RichardsBenchmark
public import Papers.arxiv_2103_03316.SparseGridCost

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Subdomain Hilbert KL Basis Adaptation Witness (`arXiv:2103.03316`)

Concrete, non-degenerate intended-domain synthesis connecting all sections of Ramakrishna
Tipireddy, Panos Stinis, and Alexandre M. Tartakovsky, *Time-dependent stochastic basis adaptation
for uncertainty quantification* (`arXiv:2103.03316`, 2021-03-04):

1. **Spatial $L^2(D_s, \mu)$ bridge (`HilbertKLBasis.ae_setIntegral_covKernel_eigenfun`,
   `HilbertKLBasis.ae_linearPC_eq_kl_reconstruction`)**: instantiates `HilbertKLBasis` directly on
   `H = Lp ℝ 2 (μ.restrict D_s)`, proving that the eigenfunctions satisfy equation `(14)`,
   spatial orthonormality, equation `(16)`, and $\mu$-a.e. equality between the linear PC
   surrogate and its KL reconstruction.
2. **Concrete non-degenerate Gaussian + PDE + four-subdomain DD + §5 benchmark witnesses**:
   - `exists_intendedDomain_basisAdaptation_witness`: Gaussian product space, 4-subdomain
     decomposition of `(0, 1]`, non-degenerate 2-mode $L^2(D_0)$ KL basis, log-normal diffusion
     solution, and Smolyak sparse-grid cost reduction.
   - `exists_fourSubdomain_interface_steadyState_witness`: 4-subdomain $0$/$1$ interface linear
     system (`interfaceFluxSystemMatrix`, `IsTridiagonal`) + `linearDiffusion_dd_global_gluing`
     matching `linearDiffusionSteadyState` (`u(t, x) = 2 - x`).
   - `exists_transient_linearDiffusion_dd_witness`: 4-subdomain partition of the open domain
     `(0, 1)`, continuous-time transient `IsLinearDiffusionInterfaceMatched` gluing with genuinely
     time-varying `α i t`, and two-step time-stepped `linearDiffusionStep_dd_global_gluing` with
     distinct step-by-step scalar `α`.
   - `exists_section5_stochastic_benchmarks_witness`: §5.1 and §5.2 log-normal Gaussian processes,
     4-subdomain `IsRichardsInterfaceMatched` hydrostatic gluing on `[0, 10]`, and failure of
     nonlinear Richards superposition vs. linear diffusion superposition.

## Main declarations

- `Papers.arxiv_2103_03316.HilbertKLBasis.adaptMatrix_eq_basisAdaptationCoeff_L2`
- `Papers.arxiv_2103_03316.HilbertKLBasis.setIntegral_eigenfun_mul_eq_delta`
- `Papers.arxiv_2103_03316.HilbertKLBasis.ae_setIntegral_covKernel_eigenfun`
- `Papers.arxiv_2103_03316.HilbertKLBasis.ae_linearPC_eq_kl_reconstruction`
- `Papers.arxiv_2103_03316.concreteSineHeatSol`, `isLinearDiffusionSol_concreteSineHeatSol`
- `Papers.arxiv_2103_03316.exists_intendedDomain_basisAdaptation_witness`
- `Papers.arxiv_2103_03316.exists_fourSubdomain_interface_steadyState_witness`
- `Papers.arxiv_2103_03316.exists_transient_linearDiffusion_dd_witness`
- `Papers.arxiv_2103_03316.exists_section5_stochastic_benchmarks_witness`
- `Papers.arxiv_2103_03316.exists_richards_fixedPoint_nonvacuity_witness`

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace ENNReal Topology

namespace Papers.arxiv_2103_03316

/-! ### Concrete $L^2(D_s, \mu)$ integral-operator bridge for `HilbertKLBasis` -/

section SpatialL2Bridge

variable {X : Type*} [MeasurableSpace X]

private lemma coeFn_finset_sum_smul {ι : Type*} (ν : Measure X) (s : Finset ι)
    (c : ι → ℝ) (f : ι → Lp ℝ 2 ν) :
    ⇑(∑ j ∈ s, c j • f j) =ᵐ[ν] fun x ↦ ∑ j ∈ s, c j * f j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 ν
  | @insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    filter_upwards [Lp.coeFn_add (c j • f j) (∑ k ∈ t, c k • f k),
      Lp.coeFn_smul (c j) (f j), ih] with x hadd hsmul hih
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih]

/-- On `H = Lp ℝ 2 (μ.restrict D_s)`, the abstract Hilbert KL adaptation matrix entry
`B.adaptMatrix i j` equals the concrete spatial integral `basisAdaptationCoeff` of equation `(16)`.
-/
theorem HilbertKLBasis.adaptMatrix_eq_basisAdaptationCoeff_L2 {d : ℕ}
    (μ : Measure X) (D_s : Set X)
    (uRaw : Fin d → X → ℝ) (uLp : Fin d → Lp ℝ 2 (μ.restrict D_s))
    (hu : ∀ j, ⇑(uLp j) =ᵐ[μ.restrict D_s] uRaw j)
    (B : HilbertKLBasis uLp) (i j : Fin d) :
    B.adaptMatrix i j = basisAdaptationCoeff μ D_s (B.eigval i) (uRaw j) (B.eigenfun i) := by
  rw [B.adaptMatrix_apply, basisAdaptationCoeff_def, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hu j] with x hx
  simp [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- On `H = Lp ℝ 2 (μ.restrict D_s)`, positive-eigenvalue Hilbert KL eigenfunctions satisfy
spatial $L^2(D_s, \mu)$ orthonormality `\int_{D_s} \phi_i(x) \phi_k(x) d\mu(x) = \delta_{ik}`. -/
theorem HilbertKLBasis.setIntegral_eigenfun_mul_eq_delta {d : ℕ}
    (μ : Measure X) (D_s : Set X)
    (uLp : Fin d → Lp ℝ 2 (μ.restrict D_s))
    (B : HilbertKLBasis uLp) {i k : Fin d}
    (hi : 0 < B.eigval i) (hk : 0 < B.eigval k) :
    ∫ x in D_s, B.eigenfun i x * B.eigenfun k x ∂μ = if i = k then 1 else 0 := by
  have h := B.inner_eigenfun hi hk
  rw [L2.inner_def] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

/-- On `H = Lp ℝ 2 (μ.restrict D_s)`, every positive-eigenvalue Hilbert KL eigenfunction `\phi_i`
satisfies the concrete Fredholm integral eigenvalue equation `(14)` `\mu`-almost everywhere on
`D_s`:
`\int_{D_s} C_{u_g}^{s,t}(x_1, x_2) \phi_i(x_1) d\mu(x_1) = \mu_i \phi_i(x_2)`. -/
theorem HilbertKLBasis.ae_setIntegral_covKernel_eigenfun {d : ℕ}
    (μ : Measure X) (D_s : Set X)
    (uRaw : Fin d → X → ℝ) (uLp : Fin d → Lp ℝ 2 (μ.restrict D_s))
    (hu : ∀ j, ⇑(uLp j) =ᵐ[μ.restrict D_s] uRaw j)
    (B : HilbertKLBasis uLp) {i : Fin d} (hi : 0 < B.eigval i) :
    ∀ᵐ x₂ ∂(μ.restrict D_s),
      ∫ x₁ in D_s, subdomainCovKernel uRaw x₁ x₂ * B.eigenfun i x₁ ∂μ =
        B.eigval i * B.eigenfun i x₂ := by
  have hInt : ∀ j : Fin d, Integrable (fun x ↦ uRaw j x * B.eigenfun i x) (μ.restrict D_s) := by
    intro j
    refine ((Lp.memLp (uLp j)).integrable_mul (Lp.memLp (B.eigenfun i))).congr ?_
    filter_upwards [hu j] with x hx
    simp [hx]
  have hop := B.subdomainCovOp_eigenfun hi
  rw [subdomainCovOp_def] at hop
  have hsum_ae :
      ⇑(∑ j : Fin d, inner ℝ (uLp j) (B.eigenfun i) • uLp j)
        =ᵐ[μ.restrict D_s]
      fun x₂ ↦ ∑ j : Fin d, inner ℝ (uLp j) (B.eigenfun i) * uRaw j x₂ := by
    filter_upwards [coeFn_finset_sum_smul (μ.restrict D_s) Finset.univ
        (fun j ↦ inner ℝ (uLp j) (B.eigenfun i)) uLp,
      ae_all_iff.mpr hu] with x₂ hsum huj
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [huj j]
  have hinner_eq : ∀ j : Fin d,
      inner ℝ (uLp j) (B.eigenfun i) = ∫ x₁ in D_s, uRaw j x₁ * B.eigenfun i x₁ ∂μ := by
    intro j
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu j] with x hx
    simp [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  have hrhs_ae := Lp.coeFn_smul (B.eigval i) (B.eigenfun i)
  have hop_ae :
      ⇑(∑ j : Fin d, inner ℝ (uLp j) (B.eigenfun i) • uLp j)
        =ᵐ[μ.restrict D_s]
      ⇑(B.eigval i • B.eigenfun i) := by
    rw [hop]
  filter_upwards [hsum_ae, hop_ae, hrhs_ae] with x₂ hsum hopx hrhs
  have hcov :
      ∫ x₁ in D_s, subdomainCovKernel uRaw x₁ x₂ * B.eigenfun i x₁ ∂μ =
        ∑ j : Fin d, (∫ x₁ in D_s, uRaw j x₁ * B.eigenfun i x₁ ∂μ) * uRaw j x₂ := by
    have hpt : (fun x₁ ↦ subdomainCovKernel uRaw x₁ x₂ * B.eigenfun i x₁) =
        fun x₁ ↦ ∑ j : Fin d, (uRaw j x₁ * B.eigenfun i x₁) * uRaw j x₂ := by
      ext x₁
      simp only [subdomainCovKernel_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    have hind : ∀ (s : Finset (Fin d)),
        Integrable (fun x₁ ↦ ∑ j ∈ s, (uRaw j x₁ * B.eigenfun i x₁) * uRaw j x₂)
          (μ.restrict D_s) ∧
        ∫ x₁ in D_s, (∑ j ∈ s, (uRaw j x₁ * B.eigenfun i x₁) * uRaw j x₂) ∂μ =
          ∑ j ∈ s, (∫ x₁ in D_s, uRaw j x₁ * B.eigenfun i x₁ ∂μ) * uRaw j x₂ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j t hjt ih =>
        have hj : Integrable (fun x₁ ↦ (uRaw j x₁ * B.eigenfun i x₁) * uRaw j x₂)
            (μ.restrict D_s) := (hInt j).mul_const (uRaw j x₂)
        simp_rw [Finset.sum_insert hjt]
        refine ⟨hj.add ih.1, ?_⟩
        rw [integral_add hj ih.1, integral_mul_const, ih.2]
    exact (hind Finset.univ).2
  rw [hcov]
  simp_rw [← hinner_eq]
  rw [← hsum, hopx, hrhs, Pi.smul_apply, smul_eq_mul]

/-- Almost-everywhere spatial bridge between the linear PC surrogate and the subdomain Hilbert KL
reconstruction:
`u_0(t, x) + \sum_j u_j(x) \xi_j = u_0(t, x) + \sum_i \sqrt{\mu_i} (\sum_j a_{ij} \xi_j) \phi_i(x)`
`\mu`-a.e. on `D_s`. -/
theorem HilbertKLBasis.ae_linearPC_eq_kl_reconstruction {T : Type*} {d : ℕ}
    (μ : Measure X) (D_s : Set X) (u₀ : T → X → ℝ) (uRaw : Fin d → X → ℝ)
    (uLp : Fin d → Lp ℝ 2 (μ.restrict D_s))
    (hu : ∀ j, ⇑(uLp j) =ᵐ[μ.restrict D_s] uRaw j)
    (B : HilbertKLBasis uLp) (t : T) (ξ : Fin d → ℝ) :
    ∀ᵐ x ∂(μ.restrict D_s),
      linearPC u₀ (fun j _ x ↦ uRaw j x) t x ξ =
        u₀ t x + ∑ i : Fin d, Real.sqrt (B.eigval i) *
          (∑ j : Fin d, B.adaptMatrix i j * ξ j) * B.eigenfun i x := by
  have hkl := B.kl_reconstruction ξ
  have hlhs := coeFn_finset_sum_smul (μ.restrict D_s) Finset.univ ξ uLp
  have hrhs := coeFn_finset_sum_smul (μ.restrict D_s) Finset.univ
    (fun i ↦ Real.sqrt (B.eigval i) * ∑ j : Fin d, B.adaptMatrix i j * ξ j) B.eigenfun
  have hkl_ae :
      ⇑(∑ j : Fin d, ξ j • uLp j)
        =ᵐ[μ.restrict D_s]
      ⇑(∑ i : Fin d, (Real.sqrt (B.eigval i) * ∑ j : Fin d, B.adaptMatrix i j * ξ j) •
        B.eigenfun i) := by
    rw [hkl]
  filter_upwards [hlhs, hrhs, hkl_ae, ae_all_iff.mpr hu] with x hxL hxR hxEq huj
  rw [linearPC_def]
  congr 1
  calc
    ∑ j : Fin d, uRaw j x * ξ j = ∑ j : Fin d, ξ j * uLp j x :=
      Finset.sum_congr rfl fun j _ ↦ by rw [huj j, mul_comm]
    _ = (∑ j : Fin d, ξ j • uLp j) x := hxL.symm
    _ = (∑ i : Fin d, (Real.sqrt (B.eigval i) * ∑ j : Fin d, B.adaptMatrix i j * ξ j) •
        B.eigenfun i) x := hxEq
    _ = ∑ i : Fin d, Real.sqrt (B.eigval i) * (∑ j : Fin d, B.adaptMatrix i j * ξ j) *
        B.eigenfun i x := hxR

end SpatialL2Bridge

/-! ### Classical 1D heat/diffusion solution witness and joint intended-domain synthesis -/

section ConcreteWitness

/-- Explicit classical solution of the homogeneous 1D linear diffusion equation
`∂_t u - a ∂_{xx} u = 0` on `(0, 1)` with homogeneous Dirichlet boundary conditions:
`u(t, x) = \exp(-a \pi^2 t) \sin(\pi x)`. -/
noncomputable def concreteSineHeatSol (a t x : ℝ) : ℝ :=
  Real.exp (-a * Real.pi ^ 2 * t) * Real.sin (Real.pi * x)

theorem concreteSineHeatSol_def (a t x : ℝ) :
    concreteSineHeatSol a t x = Real.exp (-a * Real.pi ^ 2 * t) * Real.sin (Real.pi * x) := by
  rfl

/-- `concreteSineHeatSol a` solves `IsLinearDiffusionSol` on `(0, 1)` for every constant
diffusivity `a : ℝ`. -/
theorem isLinearDiffusionSol_concreteSineHeatSol (I : Set ℝ) (a : ℝ) :
    IsLinearDiffusionSol I 0 1 (fun _ ↦ a) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun x ↦ Real.sin (Real.pi * x)) (concreteSineHeatSol a) := by
  have hdx : ∀ t x : ℝ,
      HasDerivAt (concreteSineHeatSol a t)
        (Real.exp (-a * Real.pi ^ 2 * t) * (Real.cos (Real.pi * x) * Real.pi)) x := by
    intro t x
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) (Real.pi * 1) x :=
      (hasDerivAt_id x).const_mul Real.pi
    rw [mul_one] at hlin
    have hfn : concreteSineHeatSol a t =
        fun y ↦ Real.exp (-a * Real.pi ^ 2 * t) * Real.sin (Real.pi * y) :=
      funext fun y ↦ concreteSineHeatSol_def a t y
    rw [hfn]
    exact ((Real.hasDerivAt_sin (Real.pi * x)).comp x hlin).const_mul _
  have hflux_eq : ∀ t x : ℝ,
      linearDiffusionFlux (fun _ ↦ a) (concreteSineHeatSol a) t x =
        a * Real.exp (-a * Real.pi ^ 2 * t) * Real.pi * Real.cos (Real.pi * x) := fun t x ↦ by
    rw [linearDiffusionFlux_def, (hdx t x).deriv]; ring
  rw [isLinearDiffusionSol_def]
  refine ⟨fun t _ ↦ (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn,
    fun x _ ↦ ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul continuous_const).continuousWithinAt,
    fun t _ x _ ↦ ?_, fun t _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hdt : HasDerivAt (fun s ↦ concreteSineHeatSol a s x)
        (Real.exp (-a * Real.pi ^ 2 * t) * (-a * Real.pi ^ 2) * Real.sin (Real.pi * x)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -a * Real.pi ^ 2 * s) (-a * Real.pi ^ 2 * 1) t :=
        (hasDerivAt_id t).const_mul (-a * Real.pi ^ 2)
      rw [mul_one] at hlin
      have hfn : (fun s ↦ concreteSineHeatSol a s x) =
          fun s ↦ Real.exp (-a * Real.pi ^ 2 * s) * Real.sin (Real.pi * x) :=
        funext fun s ↦ concreteSineHeatSol_def a s x
      rw [hfn]
      exact ((Real.hasDerivAt_exp _).comp t hlin).mul_const (Real.sin (Real.pi * x))
    have hdf : HasDerivAt
        (fun y ↦ linearDiffusionFlux (fun _ ↦ a) (concreteSineHeatSol a) t y)
        ((a * Real.exp (-a * Real.pi ^ 2 * t) * Real.pi) *
          (-Real.sin (Real.pi * x) * Real.pi)) x := by
      rw [funext (hflux_eq t)]
      have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) (Real.pi * 1) x :=
        (hasDerivAt_id x).const_mul Real.pi
      rw [mul_one] at hlin
      exact ((Real.hasDerivAt_cos (Real.pi * x)).comp x hlin).const_mul _
    refine ⟨hdt.differentiableAt, (hdx t x).differentiableAt, hdf.differentiableAt, ?_⟩
    rw [hdt.deriv, hdf.deriv]; ring
  · constructor <;> simp [concreteSineHeatSol_def]
  · simp [concreteSineHeatSol_def]

/-- Joint non-vacuity and intended-domain synthesis across Sections 2–5:
exhibits the product standard Gaussian probability space `(Fin 2 → ℝ, ⨂ N(0, 1))`, the Figure 1
four-subdomain decomposition of `(0, 1]`, a concrete two-mode spatial family in
`Lp ℝ 2 (volume.restrict (linearBenchmarkFourSubdomains 0))` with strictly positive top KL
eigenvalue, unit eigenfunction norm, and unit adaptation-matrix row norm, a non-constant classical
stochastic 1D diffusion solution family with log-normal random diffusivity `a(ω) = exp(ξ₁(ω))`, and
exact Section 5 Smolyak sparse-grid cost reductions. -/
theorem exists_intendedDomain_basisAdaptation_witness :
    (let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    IsProbabilityMeasure P ∧
    HasLaw (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) P P ∧
    IsDomainDecomposition (Ioc (0 : ℝ) 1) linearBenchmarkFourSubdomains ∧
    (∀ ω : Fin 2 → ℝ,
      let a := Real.exp (ω 0)
      0 < a ∧
      IsLinearDiffusionSol univ 0 1 (fun _ ↦ a) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun x ↦ Real.sin (Real.pi * x)) (concreteSineHeatSol a)) ∧
    (∃ (uLp : Fin 2 → Lp ℝ 2 (volume.restrict (linearBenchmarkFourSubdomains 0)))
        (B : HilbertKLBasis uLp),
      0 < B.eigval 0 ∧
      ‖B.eigenfun 0‖ = 1 ∧
      ∑ j : Fin 2, (B.adaptMatrix 0 j) ^ 2 = 1) ∧
    4 * smolyakGridCount 5 5 + smolyakGridCount 10 2 < smolyakGridCount 10 5) := by
  dsimp only
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hProb : IsProbabilityMeasure P := inferInstance
  have hLaw : HasLaw (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) P P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hDD : IsDomainDecomposition (Ioc (0 : ℝ) 1) linearBenchmarkFourSubdomains := by
    rw [isDomainDecomposition_def]
    exact ⟨iUnion_linearBenchmarkFourSubdomains, pairwise_disjoint_linearBenchmarkFourSubdomains⟩
  refine ⟨hProb, hLaw, hDD, fun ω ↦ ⟨Real.exp_pos _, isLinearDiffusionSol_concreteSineHeatSol _ _⟩,
    ?_, richards_four_subdomain_cost_lt_reference.2⟩
  let μ₀ := volume.restrict (linearBenchmarkFourSubdomains 0)
  have hmeas_D0 : μ₀ univ = ENNReal.ofReal (1 / 4 : ℝ) := by
    change volume.restrict (linearBenchmarkFourSubdomains 0) univ = ENNReal.ofReal (1 / 4 : ℝ)
    rw [Measure.restrict_apply_univ, linearBenchmarkFourSubdomains_def]; simp [Real.volume_Ioc]
  have hfin_fact : Fact (μ₀ univ < ∞) := ⟨by rw [hmeas_D0]; exact ENNReal.ofReal_lt_top⟩
  have hfin : IsFiniteMeasure μ₀ := ⟨hfin_fact.out⟩
  let c1 : Lp ℝ 2 μ₀ := Lp.const 2 μ₀ (2 : ℝ)
  let uLp : Fin 2 → Lp ℝ 2 μ₀ := fun j ↦ if j = 0 then c1 else 0
  obtain ⟨B⟩ := exists_hilbertKLBasis uLp
  have hc1_norm : ‖c1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : ⇑c1 =ᵐ[μ₀] fun _ ↦ (2 : ℝ) := Lp.coeFn_const 2 μ₀ (2 : ℝ)
    have hcongr : ∫ x, inner ℝ (c1 x) (c1 x) ∂μ₀ = ∫ _, (4 : ℝ) ∂μ₀ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx; rw [hx]; norm_num
    rw [hcongr, integral_const, Measure.real, hmeas_D0,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have hsum_eig : B.eigval 0 + B.eigval 1 = 1 := by
    have htr := B.sum_norm_sq_eq_sum_eigval
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at htr
    simp only [uLp, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, hc1_norm] at htr
    exact htr.symm
  have hpos0 : 0 < B.eigval 0 := by linarith [B.eigval_antitone (Fin.zero_le 1)]
  have hrow : ∑ j : Fin 2, (B.adaptMatrix 0 j) ^ 2 = 1 := by
    have hr := B.adaptMatrix_row_orthonormal hpos0 hpos0
    simp only [↓reduceIte] at hr; simpa only [sq] using hr
  exact ⟨uLp, B, hpos0, B.norm_eigenfun hpos0, hrow⟩

private lemma isLinearDiffusionSol_Ici_one_affine (xL xR a0 c₀ c₁ gL gR : ℝ) (uInit : ℝ → ℝ)
    (hL : c₀ + c₁ * xL = gL) (hR : c₀ + c₁ * xR = gR) :
    IsLinearDiffusionSol (Ici 1) xL xR (fun _ ↦ a0) (fun _ _ ↦ 0) (fun _ ↦ gL) (fun _ ↦ gR)
      uInit (fun t x ↦ if t = 0 then uInit x else c₀ + c₁ * x) := by
  have hfn_t : ∀ {t : ℝ}, t ∈ Ici (1 : ℝ) →
      (fun x ↦ if t = 0 then uInit x else c₀ + c₁ * x) = fun x ↦ c₀ + c₁ * x := by
    intro t ht; ext x; exact ite_eq_right (by linarith [mem_Ici.mp ht])
  rw [isLinearDiffusionSol_iff]
  refine ⟨fun t ht ↦ ?_, fun x _ ↦ ?_, fun t ht x _ ↦ ?_, fun t ht ↦ ?_, fun x _ ↦ by simp⟩
  · rw [hfn_t ht]; exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  · have hev : (fun s : ℝ ↦ if s = 0 then uInit x else c₀ + c₁ * x) =ᶠ[𝓝[insert 0 (Ici 1)] 0]
        fun _ ↦ uInit x := by
      refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds one_pos)) ?_
      rintro s ⟨rfl | hs1, hs0⟩
      · simp
      · exfalso
        exact absurd (mem_Iio.mp hs0) (not_lt.mpr (by linarith [mem_Ici.mp hs1]))
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp)
  · have hdt : HasDerivAt (fun s : ℝ ↦ if s = 0 then uInit x else c₀ + c₁ * x) 0 t := by
      refine (hasDerivAt_const t (c₀ + c₁ * x)).congr_of_eventuallyEq ?_
      refine Filter.eventually_of_mem (Ioi_mem_nhds (by linarith [mem_Ici.mp ht] : (0 : ℝ) < t))
        fun s hs ↦ ite_eq_right (mem_Ioi.mp hs).ne'
    have hdx : HasDerivAt (fun y ↦ if t = 0 then uInit y else c₀ + c₁ * y) c₁ x := by
      rw [hfn_t ht]
      simpa only [Pi.add_def, zero_add, mul_one, id_eq] using
        ((hasDerivAt_const x c₀).add ((hasDerivAt_id x).const_mul c₁))
    have hfq_eq : (fun y ↦ linearDiffusionFlux (fun _ ↦ a0)
        (fun s z ↦ if s = 0 then uInit z else c₀ + c₁ * z) t y) = fun _ ↦ a0 * c₁ := by
      ext y; rw [linearDiffusionFlux_def, hfn_t ht]
      have hy : HasDerivAt (fun z ↦ c₀ + c₁ * z) c₁ y := by
        simpa only [Pi.add_def, zero_add, mul_one, id_eq] using
          ((hasDerivAt_const y c₀).add ((hasDerivAt_id y).const_mul c₁))
      rw [hy.deriv]
    have hfq : HasDerivAt (fun y ↦ linearDiffusionFlux (fun _ ↦ a0)
        (fun s z ↦ if s = 0 then uInit z else c₀ + c₁ * z) t y) 0 x := by
      rw [hfq_eq]; exact hasDerivAt_const x (a0 * c₁)
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, hfq.differentiableAt, ?_⟩
    rw [hdt.deriv, hfq.deriv, sub_self]
  · simp [ite_eq_right (by linarith [mem_Ici.mp ht] : t ≠ 0), hL, hR]

/-- Concrete 4-subdomain interface linear-system + global gluing + steady-state witness
(§4.1 & §5.1): on `linearBenchmarkNodes` (`k / 4`), with constant diffusivity
`a = 0.5 = linearBenchmarkMeanA`, outer Dirichlet BCs `(2, 1)`, and interior interface values
`α i = 2 - (i + 1) / 4`, the $3 × 3$ `interfaceFluxSystemMatrix` is tridiagonal,
`M *ᵥ α = interfaceFluxRHS`, flux continuity holds across all 3 interior interfaces, and
`linearDiffusion_dd_global_gluing` produces `linearDiffusionSteadyState 1 2 1 a x = 2 - x`. -/
theorem exists_fourSubdomain_interface_steadyState_witness :
    let nodes := linearBenchmarkNodes
    let a : ℝ → ℝ := fun _ ↦ linearBenchmarkMeanA
    let uLeft := linearBenchmarkLeftBC
    let uRight := linearBenchmarkRightBC
    let α : Fin 3 → ℝ := fun i ↦ 2 - ((i.val : ℝ) + 1) / 4
    let v₀ : Fin 4 → ℝ → ℝ → ℝ := fun _ t x ↦ if t = 0 then 2 - x else 0
    let φL : Fin 4 → ℝ → ℝ → ℝ := fun s t x ↦
      if t = 0 then 0 else 4 * nodes s.succ + (-4) * x
    let φR : Fin 4 → ℝ → ℝ → ℝ := fun s t x ↦
      if t = 0 then 0 else (-4 * nodes s.castSucc) + 4 * x
    let uSub : Fin 4 → ℝ → ℝ → ℝ := fun s t x ↦
      v₀ s t x + extendInterfaceVals uLeft uRight α s.castSucc * φL s t x +
        extendInterfaceVals uLeft uRight α s.succ * φR s t x
    let uGlobal := glueLinearDiffusionSubdomains nodes uSub
    let M := interfaceFluxSystemMatrix
      (fun s ↦ linearDiffusionFlux a (φL s) 1 (nodes s.castSucc))
      (fun s ↦ linearDiffusionFlux a (φR s) 1 (nodes s.castSucc))
      (fun s ↦ linearDiffusionFlux a (φL s) 1 (nodes s.succ))
      (fun s ↦ linearDiffusionFlux a (φR s) 1 (nodes s.succ))
    let rhs := interfaceFluxRHS
      (fun s ↦ linearDiffusionFlux a (v₀ s) 1 (nodes s.castSucc))
      (fun s ↦ linearDiffusionFlux a (v₀ s) 1 (nodes s.succ))
      (fun s ↦ linearDiffusionFlux a (φR s) 1 (nodes s.castSucc))
      (fun s ↦ linearDiffusionFlux a (φL s) 1 (nodes s.succ)) uLeft uRight
    M.IsTridiagonal ∧
    M.mulVec α = rhs ∧
    (∀ i : Fin 3,
      linearDiffusionFlux a (uSub i.castSucc) 1 (nodes i.castSucc.succ) =
        linearDiffusionFlux a (uSub i.succ) 1 (nodes i.succ.castSucc)) ∧
    (∀ t ∈ Ici (1 : ℝ), ContinuousOn (uGlobal t) (Icc 0 1)) ∧
    (∀ t ∈ Ici (1 : ℝ), uGlobal t 0 = uLeft ∧ uGlobal t 1 = uRight) ∧
    (∀ s : Fin 4, IsLinearDiffusionSol (Ici 1) (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ extendInterfaceVals uLeft uRight α s.castSucc)
      (fun _ ↦ extendInterfaceVals uLeft uRight α s.succ) (fun x ↦ 2 - x) uGlobal) ∧
    (∀ i : Fin 3,
      deriv (uSub i.castSucc 1) (nodes i.castSucc.succ) =
        deriv (uSub i.succ 1) (nodes i.succ.castSucc)) ∧
    (∀ s : Fin 4, ∀ t x : ℝ,
      uSub s t x = linearDiffusionSteadyState 1 uLeft uRight a x ∧
      linearDiffusionSteadyState 1 uLeft uRight a x = 2 - x) ∧
    (∀ t ∈ Ici (1 : ℝ), ∀ s : Fin 4,
      uGlobal t (nodes s.castSucc) =
        linearDiffusionSteadyState 1 uLeft uRight a (nodes s.castSucc) ∧
      uGlobal t (nodes s.succ) =
        linearDiffusionSteadyState 1 uLeft uRight a (nodes s.succ)) ∧
    IsLinearDiffusionSol univ 0 1 a (fun _ _ ↦ 0) (fun _ ↦ uLeft) (fun _ ↦ uRight)
      (linearDiffusionSteadyState 1 uLeft uRight a)
      (fun _ x ↦ linearDiffusionSteadyState 1 uLeft uRight a x) := by
  intro nodes a uLeft uRight α v₀ φL φR uSub uGlobal M rhs
  have hMono := linearBenchmarkNodes_partition_properties.1
  have hLen : ∀ s : Fin 4, nodes s.succ - nodes s.castSucc = 1 / 4 := fun s ↦ by
    simp only [nodes, linearBenchmarkNodes_def, Fin.val_succ, Fin.val_castSucc,
      Nat.cast_add, Nat.cast_one]
    ring
  have hv₀ : ∀ s : Fin 4, IsLinearDiffusionSol (Ici 1) (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun x ↦ 2 - x) (v₀ s) := fun s ↦ by
    have h := isLinearDiffusionSol_Ici_one_affine (nodes s.castSucc) (nodes s.succ)
      linearBenchmarkMeanA 0 0 0 0 (fun x ↦ 2 - x) (by ring) (by ring)
    simpa only [zero_add, zero_mul] using h
  have hφL : ∀ s : Fin 4, IsLinearDiffusionSol (Ici 1) (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (φL s) := fun s ↦
    isLinearDiffusionSol_Ici_one_affine (nodes s.castSucc) (nodes s.succ)
      linearBenchmarkMeanA (4 * nodes s.succ) (-4) 1 0 (fun _ ↦ 0)
      (by linarith [hLen s]) (by ring)
  have hφR : ∀ s : Fin 4, IsLinearDiffusionSol (Ici 1) (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (φR s) := fun s ↦
    isLinearDiffusionSol_Ici_one_affine (nodes s.castSucc) (nodes s.succ)
      linearBenchmarkMeanA (-4 * nodes s.castSucc) 4 0 1 (fun _ ↦ 0)
      (by ring) (by linarith [hLen s])
  have hq_v₀ : ∀ s pt, linearDiffusionFlux a (v₀ s) 1 pt = 0 := fun s pt ↦ by
    simp [linearDiffusionFlux_def, v₀]
  have hq_φL : ∀ s pt, linearDiffusionFlux a (φL s) 1 pt = -2 := fun s pt ↦ by
    have hfn : φL s 1 = fun y ↦ 4 * nodes s.succ + (-4) * y := by ext y; simp [φL]
    have hd : HasDerivAt (φL s 1) (-4) pt := by
      rw [hfn]
      have h0 := (hasDerivAt_const pt (4 * nodes s.succ)).add ((hasDerivAt_id pt).const_mul (-4))
      simpa only [Pi.add_def, zero_add, mul_one, id_eq] using h0
    rw [linearDiffusionFlux_def, hd.deriv]
    simp only [a, linearBenchmarkMeanA_def]; norm_num
  have hq_φR : ∀ s pt, linearDiffusionFlux a (φR s) 1 pt = 2 := fun s pt ↦ by
    have hfn : φR s 1 = fun y ↦ (-4 * nodes s.castSucc) + 4 * y := by ext y; simp [φR]
    have hd : HasDerivAt (φR s 1) 4 pt := by
      rw [hfn]
      have h0 := (hasDerivAt_const pt (-4 * nodes s.castSucc)).add
        ((hasDerivAt_id pt).const_mul 4)
      simpa only [Pi.add_def, zero_add, mul_one, id_eq] using h0
    rw [linearDiffusionFlux_def, hd.deriv]
    simp only [a, linearBenchmarkMeanA_def]; norm_num
  have hSys : M.mulVec α = rhs := by
    ext i
    simp only [M, rhs, interfaceFluxSystemMatrix_def, interfaceFluxRHS_def,
      hq_v₀, hq_φL, hq_φR, Matrix.mulVec, dotProduct, Matrix.of_apply,
      uLeft, uRight, linearBenchmarkLeftBC_def, linearBenchmarkRightBC_def]
    fin_cases i <;> simp [Fin.sum_univ_three, α] <;> norm_num
  have hDiffPt : ∀ s pt, DifferentiableAt ℝ (v₀ s 1) pt ∧
      DifferentiableAt ℝ (φL s 1) pt ∧ DifferentiableAt ℝ (φR s 1) pt := fun s pt ↦ by
    refine ⟨?_, ?_, ?_⟩
    · have : v₀ s 1 = fun _ ↦ (0 : ℝ) := by ext y; simp [v₀]
      rw [this]; exact differentiableAt_const 0
    · have : φL s 1 = fun y ↦ 4 * nodes s.succ + (-4) * y := by ext y; simp [φL]
      rw [this]; exact (differentiableAt_const _).add (differentiableAt_id.const_mul _)
    · have : φR s 1 = fun y ↦ (-4 * nodes s.castSucc) + 4 * y := by ext y; simp [φR]
      rw [this]; exact (differentiableAt_const _).add (differentiableAt_id.const_mul _)
  have hFlux := (subdomainSuperposition_fluxContinuity_iff nodes a v₀ φL φR 1
    (fun s ↦ hDiffPt s _) (fun s ↦ hDiffPt s _) uLeft uRight α).mpr hSys
  have hGlue := linearDiffusion_dd_global_gluing (Ici 1) (by norm_num) nodes hMono a (fun _ _ ↦ 0)
    (fun _ x ↦ 2 - x) v₀ φL φR hv₀ hφL hφR uLeft uRight α
  have h0 : nodes 0 = 0 := linearBenchmarkNodes_partition_properties.2.1
  have h4 : nodes (Fin.last 4) = 1 := linearBenchmarkNodes_partition_properties.2.2.1
  have hExt : ∀ k : Fin 5, extendInterfaceVals uLeft uRight α k = 2 - nodes k := fun k ↦ by
    rw [extendInterfaceVals_def]
    simp only [uLeft, uRight, linearBenchmarkLeftBC_def, linearBenchmarkRightBC_def,
      nodes, linearBenchmarkNodes_def]
    fin_cases k <;> simp [α] <;> norm_num
  have huSub_eq : ∀ s t x, uSub s t x = 2 - x := fun s t x ↦ by
    by_cases ht : t = 0
    · simp [uSub, v₀, φL, φR, ht]
    · simp only [uSub, v₀, φL, φR, ite_eq_right ht, zero_add, hExt]
      have hsucc : nodes s.succ = nodes s.castSucc + 1 / 4 := by linarith [hLen s]
      rw [hsucc]
      ring
  have hSS : ∀ x, linearDiffusionSteadyState 1 uLeft uRight a x = 2 - x := fun x ↦ by
    rw [linearDiffusionSteadyState_def]
    simp only [uLeft, uRight, linearBenchmarkLeftBC_def, linearBenchmarkRightBC_def,
      a, linearBenchmarkMeanA_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    norm_num; ring
  have hNodeMatch : ∀ t ∈ Ici (1 : ℝ), ∀ s : Fin 4,
      uGlobal t (nodes s.castSucc) =
        linearDiffusionSteadyState 1 uLeft uRight a (nodes s.castSucc) ∧
      uGlobal t (nodes s.succ) =
        linearDiffusionSteadyState 1 uLeft uRight a (nodes s.succ) := fun t ht s ↦ by
    have hbc := ((isLinearDiffusionSol_iff _ _ _ _ _ _ _ _ _).mp (hGlue.2.2.1 s)).2.2.2.1 t ht
    exact ⟨hbc.1.trans ((hExt s.castSucc).trans (hSS _).symm),
      hbc.2.trans ((hExt s.succ).trans (hSS _).symm)⟩
  have hDeriv := hGlue.2.2.2 (mem_Ici.mpr le_rfl) (fun s ↦ hDiffPt s _) (fun s ↦ hDiffPt s _) hSys
  refine ⟨isTridiagonal_interfaceFluxSystemMatrix _ _ _ _, hSys, hFlux,
    fun t ht ↦ h0 ▸ h4 ▸ hGlue.1 t ht, fun t ht ↦ ?_, hGlue.2.2.1,
    fun i ↦ hDeriv i (by simp only [a, linearBenchmarkMeanA_def]; norm_num),
    fun s t x ↦ ⟨(huSub_eq s t x).trans (hSS x).symm, hSS x⟩, hNodeMatch,
    isLinearDiffusionSol_steadyState univ 1 uLeft uRight zero_lt_one a continuousOn_const
      (fun _ _ ↦ by simp only [a, linearBenchmarkMeanA_def]; norm_num)⟩
  have houter := hGlue.2.1 t ht
  rw [h0, h4] at houter
  exact houter

/-- Section 5.1 & 5.2 stochastic benchmark and nonlinear Richards DD synthesis witness:
combines `exists_linearBenchmark_lognormal_process` (§5.1),
`exists_richardsBenchmark_lognormal_process` (§5.2), 4-subdomain `IsRichardsInterfaceMatched` +
`glue_global_properties` on hydrostatic equilibrium over `[0, 10]`, and
`richards_pde_superposition_fails` contrasting with linear diffusion superposition. -/
theorem exists_section5_stochastic_benchmarks_witness :
    (∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (_ : IsProbabilityMeasure P₁)
      (g₁ : ℝ → Ω₁ → ℝ), IsGaussianProcess g₁ P₁ ∧
      (∀ x, ∫ ω, lognormalField g₁ x ω ∂P₁ = linearBenchmarkMeanA ∧
        Var[lognormalField g₁ x; P₁] = linearBenchmarkStdA ^ 2)) ∧
    (∃ (Ω₂ : Type) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₂)
      (gs : ℝ → Ω₂ → ℝ), IsGaussianProcess gs P₂ ∧
      (∀ x, HasLaw (lognormalField gs x)
        (TauCeti.Probability.logNormalMeasure 5 ⟨0.25, by norm_num⟩) P₂)) ∧
    (let nodes : Fin 5 → ℝ := fun k ↦ 2.5 * (k.val : ℝ)
     let K : ℝ → ℝ → ℝ := fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ
     let ψHyd : ℝ → ℝ → ℝ := fun _ x ↦ -x
     let α : Fin 3 → ℝ → ℝ := fun i _ ↦ -(nodes i.castSucc.succ)
     IsRichardsInterfaceMatched univ nodes K 0 (-richardsBenchmarkL) (fun x ↦ -x) α (fun _ ↦ ψHyd) ∧
     (∀ t : ℝ, ContinuousOn (glueRichardsSubdomains nodes (fun _ ↦ ψHyd) t)
       (Icc 0 richardsBenchmarkL)) ∧
     (∀ t : ℝ, glueRichardsSubdomains nodes (fun _ ↦ ψHyd) t 0 = 0 ∧
       glueRichardsSubdomains nodes (fun _ ↦ ψHyd) t richardsBenchmarkL = -richardsBenchmarkL) ∧
     (∀ t : ℝ, ∀ i : Fin 3,
       glueRichardsSubdomains nodes (fun _ ↦ ψHyd) t (nodes i.castSucc.succ) = α i t ∧
       richardsFluxWithin (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) K
         ψHyd t (nodes i.castSucc.succ) =
       richardsFluxWithin (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) K
         ψHyd t (nodes i.succ.castSucc))) ∧
    (let K : ℝ → ℝ → ℝ := fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ
     let L := richardsBenchmarkL
     IsRichardsSol univ L K (L + 1) 1 (fun x ↦ (L + 1) - x) (fun _ x ↦ (L + 1) - x) ∧
     IsRichardsSol univ L K (L + 2) 2 (fun x ↦ (L + 2) - x) (fun _ x ↦ (L + 2) - x) ∧
     ¬ IsRichardsSol univ L K ((L + 1) + (L + 2)) (1 + 2)
       (fun x ↦ ((L + 1) - x) + ((L + 2) - x)) (fun _ x ↦ ((L + 1) - x) + ((L + 2) - x))) := by
  have hL_pos : (0 : ℝ) < richardsBenchmarkL := by rw [richardsBenchmarkL_def]; norm_num
  refine ⟨?_, ?_, ?_, richards_pde_superposition_fails hL_pos⟩
  · rcases exists_linearBenchmark_lognormal_process with ⟨Ω, mΩ, P, hP, g, hg, _, hMom⟩
    exact ⟨Ω, mΩ, P, hP, g, hg, fun x ↦ ⟨(hMom x).1, (hMom x).2.1⟩⟩
  · rcases exists_richardsBenchmark_lognormal_process with ⟨Ω, mΩ, P, hP, gs, hgs, _, _, hLaw, _⟩
    exact ⟨Ω, mΩ, P, hP, gs, hgs, hLaw⟩
  · dsimp only
    let nodes : Fin 5 → ℝ := fun k ↦ 2.5 * (k.val : ℝ)
    let K : ℝ → ℝ → ℝ := fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ
    have hMono : StrictMono nodes := fun a b hab ↦
      mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) (by norm_num)
    have hLeft : nodes 0 = 0 := by simp [nodes]
    have hRight : nodes (Fin.last 4) = richardsBenchmarkL := by
      rw [richardsBenchmarkL_def]; norm_num [nodes]
    have hHyd : IsRichardsSol univ richardsBenchmarkL K 0 (-richardsBenchmarkL)
        (fun x ↦ -x) (fun _ x ↦ -x) := by
      have h0 := isRichardsSol_hydrostatic univ richardsBenchmarkL K 0
      rw [isRichardsSol_iff] at h0 ⊢
      simpa only [zero_sub] using h0
    have hMatch := hHyd.toIsRichardsInterfaceMatched hMono hLeft hRight
    have hGlue := hMatch.glue_global_properties hMono hLeft hRight
    exact ⟨hMatch, fun t ↦ hGlue.1 t (mem_univ t), fun t ↦ hGlue.2.1 t (mem_univ t),
      fun t i ↦ hGlue.2.2.1 t (mem_univ t) i⟩

private lemma isRichardsSolOn_constK_affine (xL xR c₀ c₁ : ℝ) (gL gR ψInit : ℝ → ℝ)
    (ψ : ℝ → ℝ → ℝ) (hL : ∀ t, c₀ + c₁ * xL = gL t) (hR : ∀ t, c₀ + c₁ * xR = gR t)
    (hInit : ∀ x ∈ Ioo xL xR, c₀ + c₁ * x = ψInit x)
    (hPsi : ψ = fun _ x ↦ c₀ + c₁ * x) :
    IsRichardsSolOn univ xL xR (fun _ _ ↦ 1) gL gR ψInit ψ := by
  subst hPsi
  have hdx : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ c₀ + c₁ * z) c₁ y := fun y ↦ by
    simpa only [Pi.add_def, zero_add, mul_one, id_eq] using
      (hasDerivAt_const y c₀).add ((hasDerivAt_id y).const_mul c₁)
  have hflux : ∀ t y : ℝ, richardsFlux (fun _ _ ↦ 1) (fun _ z ↦ c₀ + c₁ * z) t y = c₁ + 1 :=
    fun t y ↦ by rw [richardsFlux_def, (hdx y).deriv]; ring
  rw [isRichardsSolOn_iff]
  refine ⟨fun _ _ ↦ (continuous_const.add (continuous_const.mul continuous_id)).continuousOn,
    fun _ _ ↦ continuousWithinAt_const, fun t _ x _ ↦ ?_,
    fun t _ ↦ ⟨hL t, hR t⟩, fun x hx ↦ hInit x hx⟩
  have hfq : (fun y ↦ richardsFlux (fun _ _ ↦ 1) (fun _ z ↦ c₀ + c₁ * z) t y) =
      fun _ ↦ c₁ + 1 := funext (hflux t)
  rw [hfq]
  exact ⟨differentiableAt_const _, (hdx x).differentiableAt, differentiableAt_const _, by simp⟩

/-- Joint positive and negative non-vacuity witness for `isRichardsInterfaceMatched_fixedPoint_iff`
on `I = univ` (including `0 ∈ I`):
1. On the 4-subdomain `[0, 10]` partition with van Genuchten–Mualem conductivity, the hydrostatic
   profile satisfies all hypotheses `(hMono, hSub, hEnd)` and zero interface flux residual.
2. On the 2-subdomain `[0, 2]` partition `![0, 1, 2]` with `K = 1` and mismatched interface guess
   `α = 1`, the compatible subdomain solutions `ψSub 0 t x = x` and `ψSub 1 t x = 2 - x` satisfy
   all hypotheses `(hMono, hSub, hEnd)` on `I = univ`, yet have flux residual `2 ≠ 0` and therefore
   fail `IsRichardsInterfaceMatched` via `isRichardsInterfaceMatched_fixedPoint_iff`. -/
theorem exists_richards_fixedPoint_nonvacuity_witness :
    (let nodes : Fin 5 → ℝ := fun k ↦ 2.5 * (k.val : ℝ)
     let K : ℝ → ℝ → ℝ := fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ
     let ψHyd : ℝ → ℝ → ℝ := fun _ x ↦ -x
     let α : Fin 3 → ℝ → ℝ := fun i _ ↦ -(nodes i.castSucc.succ)
     StrictMono nodes ∧
     (∀ s : Fin 4, IsRichardsSolOn univ (nodes s.castSucc) (nodes s.succ) K
       (richardsInterfaceTrace 0 (-richardsBenchmarkL) α s.castSucc)
       (richardsInterfaceTrace 0 (-richardsBenchmarkL) α s.succ) (fun x ↦ -x) ψHyd) ∧
     (∀ t ∈ (univ : Set ℝ), ∀ i : Fin 3,
       DifferentiableWithinAt ℝ (ψHyd t)
         (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) (nodes i.castSucc.succ) ∧
       DifferentiableWithinAt ℝ (ψHyd t)
         (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) (nodes i.succ.castSucc)) ∧
     IsRichardsInterfaceMatched univ nodes K 0 (-richardsBenchmarkL) (fun x ↦ -x) α
       (fun _ ↦ ψHyd)) ∧
    (let nodes : Fin 3 → ℝ := ![0, 1, 2]
     let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
     let ψInit : ℝ → ℝ := fun x ↦ if x ≤ 1 then x else 2 - x
     let α : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
     let ψSub : Fin 2 → ℝ → ℝ → ℝ := fun s _ x ↦ if s = 0 then x else 2 - x
     StrictMono nodes ∧
     (∀ s : Fin 2, IsRichardsSolOn univ (nodes s.castSucc) (nodes s.succ) K
       (richardsInterfaceTrace 0 0 α s.castSucc)
       (richardsInterfaceTrace 0 0 α s.succ) ψInit (ψSub s)) ∧
     (∀ t ∈ (univ : Set ℝ), ∀ i : Fin 1,
       DifferentiableWithinAt ℝ (ψSub i.castSucc t)
         (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) (nodes i.castSucc.succ) ∧
       DifferentiableWithinAt ℝ (ψSub i.succ t)
         (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) (nodes i.succ.castSucc)) ∧
     (richardsFluxWithin
         (Icc (nodes (0 : Fin 1).castSucc.castSucc) (nodes (0 : Fin 1).castSucc.succ))
         K (ψSub (0 : Fin 1).castSucc) 0 (nodes (0 : Fin 1).castSucc.succ) -
       richardsFluxWithin
         (Icc (nodes (0 : Fin 1).succ.castSucc) (nodes (0 : Fin 1).succ.succ))
         K (ψSub (0 : Fin 1).succ) 0 (nodes (0 : Fin 1).succ.castSucc) = 2) ∧
     ¬ IsRichardsInterfaceMatched univ nodes K 0 0 ψInit α ψSub) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let nodes : Fin 5 → ℝ := fun k ↦ 2.5 * (k.val : ℝ)
    let K : ℝ → ℝ → ℝ := fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ
    let ψHyd : ℝ → ℝ → ℝ := fun _ x ↦ -x
    let α : Fin 3 → ℝ → ℝ := fun i _ ↦ -(nodes i.castSucc.succ)
    have hMono : StrictMono nodes := fun a b hab ↦
      mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) (by norm_num)
    have hLeft : nodes 0 = 0 := by simp [nodes]
    have hRight : nodes (Fin.last 4) = richardsBenchmarkL := by
      rw [richardsBenchmarkL_def]; norm_num [nodes]
    have hHyd : IsRichardsSol univ richardsBenchmarkL K 0 (-richardsBenchmarkL)
        (fun x ↦ -x) (fun _ x ↦ -x) := by
      have h0 := isRichardsSol_hydrostatic univ richardsBenchmarkL K 0
      rw [isRichardsSol_iff] at h0 ⊢
      simpa only [zero_sub] using h0
    have hMatch := hHyd.toIsRichardsInterfaceMatched hMono hLeft hRight
    have hMatchUnfold := (isRichardsInterfaceMatched_iff _ _ _ _ _ _ _ _).mp hMatch
    exact ⟨hMono, hMatchUnfold.2.1,
      fun t ht i ↦ ⟨(hMatchUnfold.2.2 t ht i).1, (hMatchUnfold.2.2 t ht i).2.1⟩, hMatch⟩
  · dsimp only
    let nodes : Fin 3 → ℝ := ![0, 1, 2]
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let ψInit : ℝ → ℝ := fun x ↦ if x ≤ 1 then x else 2 - x
    let α : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    let ψSub : Fin 2 → ℝ → ℝ → ℝ := fun s _ x ↦ if s = 0 then x else 2 - x
    have hMono : StrictMono nodes := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [nodes]
    have hSub : ∀ s : Fin 2, IsRichardsSolOn univ (nodes s.castSucc) (nodes s.succ) K
        (richardsInterfaceTrace 0 0 α s.castSucc)
        (richardsInterfaceTrace 0 0 α s.succ) ψInit (ψSub s) := by
      intro s
      rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with h0s | h1s
      · subst h0s
        have h0L : nodes (0 : Fin 2).castSucc = 0 := by simp [nodes]
        have h0R : nodes (0 : Fin 2).succ = 1 := by simp [nodes]
        rw [h0L, h0R]
        exact isRichardsSolOn_constK_affine 0 1 0 1 _ _ ψInit (ψSub 0)
          (fun t ↦ by simp [richardsInterfaceTrace_zero])
          (fun t ↦ by
            have h1 : (0 : Fin 2).succ = (0 : Fin 1).castSucc.succ := Fin.ext rfl
            simp [h1, richardsInterfaceTrace_castSucc_succ, α])
          (fun x hx ↦ by simp only [ψInit, hx.2.le, ↓reduceIte]; ring)
          (by ext t x; simp [ψSub])
      · subst h1s
        have h1L : nodes (1 : Fin 2).castSucc = 1 := by simp [nodes]
        have h1R : nodes (1 : Fin 2).succ = 2 := by simp [nodes]
        rw [h1L, h1R]
        exact isRichardsSolOn_constK_affine 1 2 2 (-1) _ _ ψInit (ψSub 1)
          (fun t ↦ by
            have h1 : (1 : Fin 2).castSucc = (0 : Fin 1).succ.castSucc := Fin.ext rfl
            rw [h1, richardsInterfaceTrace_succ_castSucc]
            simp [α]; norm_num)
          (fun t ↦ by
            have h2 : (1 : Fin 2).succ = Fin.last 2 := Fin.ext rfl
            rw [h2, richardsInterfaceTrace_last]
            norm_num)
          (fun x hx ↦ by
            have hxgt : ¬ x ≤ 1 := not_le.mpr hx.1
            simp only [ψInit, hxgt, ↓reduceIte]; ring)
          (by ext t x; simp [ψSub]; ring)
    have hEnd : ∀ t ∈ (univ : Set ℝ), ∀ i : Fin 1,
        DifferentiableWithinAt ℝ (ψSub i.castSucc t)
          (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) (nodes i.castSucc.succ) ∧
        DifferentiableWithinAt ℝ (ψSub i.succ t)
          (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) (nodes i.succ.castSucc) := by
      intro t _ i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      refine ⟨?_, ?_⟩
      · have h0fn : ψSub (0 : Fin 1).castSucc t = fun x : ℝ ↦ x := by ext x; simp [ψSub]
        have hd : DifferentiableAt ℝ (fun x : ℝ ↦ x) (nodes (0 : Fin 1).castSucc.succ) :=
          differentiableAt_id
        rw [h0fn]
        exact hd.differentiableWithinAt
      · have h1fn : ψSub (0 : Fin 1).succ t = fun x : ℝ ↦ 2 - x := by ext x; simp [ψSub]
        have hd : DifferentiableAt ℝ (fun x : ℝ ↦ 2 - x) (nodes (0 : Fin 1).succ.castSucc) :=
          (differentiableAt_const (2 : ℝ)).sub differentiableAt_id
        rw [h1fn]
        exact hd.differentiableWithinAt
    have hRes :
        richardsFluxWithin
            (Icc (nodes (0 : Fin 1).castSucc.castSucc) (nodes (0 : Fin 1).castSucc.succ))
            K (ψSub (0 : Fin 1).castSucc) 0 (nodes (0 : Fin 1).castSucc.succ) -
          richardsFluxWithin
            (Icc (nodes (0 : Fin 1).succ.castSucc) (nodes (0 : Fin 1).succ.succ))
            K (ψSub (0 : Fin 1).succ) 0 (nodes (0 : Fin 1).succ.castSucc) = 2 := by
      have hUDL : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 1 :=
        uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩
      have hUDR : UniqueDiffWithinAt ℝ (Icc (1 : ℝ) 2) 1 :=
        uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) 1 ⟨le_rfl, by norm_num⟩
      have hDL : derivWithin (fun x : ℝ ↦ x) (Icc (0 : ℝ) 1) 1 = 1 := by
        have hd : HasDerivAt (fun x : ℝ ↦ x) 1 1 := hasDerivAt_id (1 : ℝ)
        rw [hd.differentiableAt.derivWithin hUDL, hd.deriv]
      have hDR : derivWithin (fun x : ℝ ↦ 2 - x) (Icc (1 : ℝ) 2) 1 = -1 := by
        have hd : HasDerivAt (fun x : ℝ ↦ 2 - x) (0 - 1) 1 :=
          (hasDerivAt_const (1 : ℝ) 2).sub (hasDerivAt_id 1)
        rw [hd.differentiableAt.derivWithin hUDR, hd.deriv]
        ring
      have hn0 : nodes (0 : Fin 1).castSucc.castSucc = 0 := by simp [nodes]
      have hn1 : nodes (0 : Fin 1).castSucc.succ = 1 := by simp [nodes]
      have hn1' : nodes (0 : Fin 1).succ.castSucc = 1 := by simp [nodes]
      have hn2 : nodes (0 : Fin 1).succ.succ = 2 := by simp [nodes]
      have h0fn : ψSub (0 : Fin 1).castSucc 0 = fun x : ℝ ↦ x := by ext x; simp [ψSub]
      have h1fn : ψSub (0 : Fin 1).succ 0 = fun x : ℝ ↦ 2 - x := by ext x; simp [ψSub]
      rw [richardsFluxWithin_def, richardsFluxWithin_def, hn0, hn1, hn1', hn2, h0fn, h1fn, hDL, hDR]
      simp [K]
      norm_num
    refine ⟨hMono, hSub, hEnd, hRes, ?_⟩
    rw [isRichardsInterfaceMatched_fixedPoint_iff univ nodes hMono K 0 0 ψInit α ψSub hSub hEnd]
    intro hAll
    have h0 := hAll 0 (mem_univ 0) 0
    linarith

private lemma isLinearDiffusionStepSol_expLeft {xL xR : ℝ} (hx : xL < xR) :
    let D := Real.exp (xR - xL) - Real.exp (xL - xR)
    let φ : ℝ → ℝ := fun x ↦ (Real.exp (xR - x) - Real.exp (x - xR)) / D
    (∀ x, DifferentiableAt ℝ φ x) ∧
    IsLinearDiffusionStepSol xL xR 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 0 φ := by
  intro D φ
  have hD : D ≠ 0 := by
    have hlt : xL - xR < xR - xL := by linarith
    exact sub_ne_zero.mpr (Real.exp_lt_exp.mpr hlt).ne'
  have hdx : ∀ x : ℝ, HasDerivAt φ ((-Real.exp (xR - x) - Real.exp (x - xR)) / D) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (xR - y)) (-Real.exp (xR - x)) x := by
      simpa using ((hasDerivAt_const x xR).sub (hasDerivAt_id x)).exp
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (y - xR)) (Real.exp (x - xR)) x := by
      simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x xR)).exp
    convert (h1.sub h2).div_const D using 1
  have hfq : linearStepFlux (fun _ ↦ 1) φ =
      fun y ↦ (-Real.exp (xR - y) - Real.exp (y - xR)) / D := by
    ext y
    rw [linearStepFlux_def, (hdx y).deriv, one_mul]
  have hfderiv : ∀ x : ℝ, HasDerivAt (linearStepFlux (fun _ ↦ 1) φ) (φ x) x := by
    intro x
    rw [hfq]
    have h1a : HasDerivAt (fun y : ℝ ↦ Real.exp (xR - y)) (-Real.exp (xR - x)) x := by
      simpa using ((hasDerivAt_const x xR).sub (hasDerivAt_id x)).exp
    have h1 : HasDerivAt (fun y : ℝ ↦ -Real.exp (xR - y)) (Real.exp (xR - x)) x :=
      h1a.neg.congr_deriv (neg_neg _)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (y - xR)) (Real.exp (x - xR)) x := by
      simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x xR)).exp
    convert (h1.sub h2).div_const D using 1
  have hCont : ContinuousOn φ (Icc xL xR) :=
    fun x _ ↦ (hdx x).continuousAt.continuousWithinAt
  rw [isLinearDiffusionStepSol_iff]
  refine ⟨fun x ↦ (hdx x).differentiableAt, hCont, fun x _ ↦
    ⟨(hdx x).differentiableAt, (hfderiv x).differentiableAt, ?_⟩, ?_⟩
  · rw [(hfderiv x).deriv, one_mul, sub_self]
  · constructor
    · simp [φ, D, div_self hD]
    · simp [φ]

private lemma isLinearDiffusionStepSol_expRight {xL xR : ℝ} (hx : xL < xR) :
    let D := Real.exp (xR - xL) - Real.exp (xL - xR)
    let φ : ℝ → ℝ := fun x ↦ (Real.exp (x - xL) - Real.exp (xL - x)) / D
    (∀ x, DifferentiableAt ℝ φ x) ∧
    IsLinearDiffusionStepSol xL xR 1 (fun _ ↦ 1) (fun _ ↦ 0) 0 1 φ := by
  intro D φ
  have hD : D ≠ 0 := by
    have hlt : xL - xR < xR - xL := by linarith
    exact sub_ne_zero.mpr (Real.exp_lt_exp.mpr hlt).ne'
  have hdx : ∀ x : ℝ, HasDerivAt φ ((Real.exp (x - xL) + Real.exp (xL - x)) / D) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (y - xL)) (Real.exp (x - xL)) x := by
      simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x xL)).exp
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (xL - y)) (-Real.exp (xL - x)) x := by
      simpa using ((hasDerivAt_const x xL).sub (hasDerivAt_id x)).exp
    convert (h1.sub h2).div_const D using 1
    ring
  have hfq : linearStepFlux (fun _ ↦ 1) φ =
      fun y ↦ (Real.exp (y - xL) + Real.exp (xL - y)) / D := by
    ext y
    rw [linearStepFlux_def, (hdx y).deriv, one_mul]
  have hfderiv : ∀ x : ℝ, HasDerivAt (linearStepFlux (fun _ ↦ 1) φ) (φ x) x := by
    intro x
    rw [hfq]
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (y - xL)) (Real.exp (x - xL)) x := by
      simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x xL)).exp
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (xL - y)) (-Real.exp (xL - x)) x := by
      simpa using ((hasDerivAt_const x xL).sub (hasDerivAt_id x)).exp
    convert (h1.add h2).div_const D using 1
  have hCont : ContinuousOn φ (Icc xL xR) :=
    fun x _ ↦ (hdx x).continuousAt.continuousWithinAt
  rw [isLinearDiffusionStepSol_iff]
  refine ⟨fun x ↦ (hdx x).differentiableAt, hCont, fun x _ ↦
    ⟨(hdx x).differentiableAt, (hfderiv x).differentiableAt, ?_⟩, ?_⟩
  · rw [(hfderiv x).deriv, one_mul, sub_self]
  · constructor
    · simp [φ]
    · simp [φ, D, div_self hD]

private lemma isLinearDiffusionStepSol_quad_exact (xL xR k : ℝ) :
    let u : ℝ → ℝ := fun x ↦ k * (x * (1 - x))
    (∀ x, DifferentiableAt ℝ u x) ∧
    IsLinearDiffusionStepSol xL xR 1 (fun _ ↦ 1) (fun x ↦ k * (2 + x - x ^ 2))
      (u xL) (u xR) u := by
  intro u
  have hdx : ∀ x : ℝ, HasDerivAt u (k * (1 - 2 * x)) x := by
    intro x
    have h1sub : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hp : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 * (1 - x) + x * (0 - 1)) x :=
      (hasDerivAt_id x).mul h1sub
    convert hp.const_mul k using 1
    ring
  have hfq : linearStepFlux (fun _ ↦ 1) u = fun y ↦ k * (1 - 2 * y) := by
    ext y
    rw [linearStepFlux_def, (hdx y).deriv, one_mul]
  have hfderiv : ∀ x : ℝ, HasDerivAt (linearStepFlux (fun _ ↦ 1) u) (-2 * k) x := by
    intro x
    rw [hfq]
    have hl : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
    convert hl.const_mul k using 1
    ring
  have hCont : ContinuousOn u (Icc xL xR) :=
    fun x _ ↦ (hdx x).continuousAt.continuousWithinAt
  rw [isLinearDiffusionStepSol_iff]
  refine ⟨fun x ↦ (hdx x).differentiableAt, hCont, fun x _ ↦
    ⟨(hdx x).differentiableAt, (hfderiv x).differentiableAt, ?_⟩, rfl, rfl⟩
  rw [(hfderiv x).deriv]
  simp only [u]
  ring

private lemma isLinearDiffusionStepSol_sub_basis {xL xR c : ℝ} {a rhs : ℝ → ℝ}
    {u φL φR : ℝ → ℝ} {αL αR : ℝ}
    (hu : IsLinearDiffusionStepSol xL xR c a rhs αL αR u)
    (hφL : IsLinearDiffusionStepSol xL xR c a (fun _ ↦ 0) 1 0 φL)
    (hφR : IsLinearDiffusionStepSol xL xR c a (fun _ ↦ 0) 0 1 φR) :
    IsLinearDiffusionStepSol xL xR c a rhs 0 0 (fun x ↦ u x - αL * φL x - αR * φR x) := by
  rw [isLinearDiffusionStepSol_iff] at hu hφL hφR ⊢
  refine ⟨((hu.1).sub ((hφL.1).const_smul αL)).sub ((hφR.1).const_smul αR), fun x hx ↦ ?_, ?_⟩
  · rcases hu.2.1 x hx with ⟨hxu, hfu, hpdeu⟩
    rcases hφL.2.1 x hx with ⟨hxL, hfL, hpdeL⟩
    rcases hφR.2.1 x hx with ⟨hxR, hfR, hpdeR⟩
    have hfq_eq : (fun y ↦ linearStepFlux a (fun z ↦ u z - αL * φL z - αR * φR z) y) =ᶠ[𝓝 x]
        fun y ↦ linearStepFlux a u y - αL * linearStepFlux a φL y -
          αR * linearStepFlux a φR y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have huy := (hu.2.1 y hy).1; have hLy := (hφL.2.1 y hy).1; have hRy := (hφR.2.1 y hy).1
      simp only [linearStepFlux_def]
      have hd1 : deriv (fun z ↦ u z - αL * φL z - αR * φR z) y =
          deriv (fun z ↦ u z - αL * φL z) y - deriv (fun z ↦ αR * φR z) y :=
        deriv_sub (huy.sub (hLy.const_mul αL)) (hRy.const_mul αR)
      have hd2 : deriv (fun z ↦ u z - αL * φL z) y =
          deriv u y - deriv (fun z ↦ αL * φL z) y := deriv_sub huy (hLy.const_mul αL)
      rw [hd1, hd2, deriv_const_mul _ hLy, deriv_const_mul _ hRy]
      ring
    have hfq := ((hfu.hasDerivAt.sub (hfL.hasDerivAt.const_mul αL)).sub
      (hfR.hasDerivAt.const_mul αR)).congr_of_eventuallyEq hfq_eq
    refine ⟨(hxu.sub (hxL.const_mul αL)).sub (hxR.const_mul αR), hfq.differentiableAt, ?_⟩
    rw [hfq.deriv]
    linear_combination hpdeu - αL * hpdeL - αR * hpdeR
  · simp [hu.2.2.1, hu.2.2.2, hφL.2.2.1, hφL.2.2.2, hφR.2.2.1, hφR.2.2.2]

/-- Joint witness for open-domain partitioning, continuous-time transient DD with time-varying
traces, and semi-discrete time-stepped scalar `0`/`1` DD across two distinct time steps:
1. `linearBenchmarkFourSubdomainsOpen` is an exact pairwise-disjoint `IsDomainDecomposition` of
   `(0, 1)`.
2. For `concreteSineHeatSol 1` on `linearBenchmarkNodes`, `IsLinearDiffusionInterfaceMatched` holds
   for all `t ∈ univ` with genuinely time-varying traces `α t = u(t, x_k)` (`α 0 1 ≠ α 0 0`), and
   `glue_global_properties` glues to a continuous global solution on `[0, 1]`.
3. For two semi-discrete Helmholtz steps (`c = 1`, `a = 1`, `rhs_k(x) = k * (2 + x - x^2)` for
   `k = 1, 2`), scalar `0`/`1` basis functions `φL, φR` yield matched tridiagonal systems
   `M *ᵥ α_k = rhs_k` with distinct step-wise weights (`α₂ 0 ≠ α₁ 0`) and smooth glued solutions
   matching `k * x * (1 - x)`. -/
theorem exists_transient_linearDiffusion_dd_witness :
    IsDomainDecomposition (Ioo (0 : ℝ) 1) linearBenchmarkFourSubdomainsOpen ∧
    (let nodes := linearBenchmarkNodes
     let αT : Fin 3 → ℝ → ℝ := fun i t ↦ concreteSineHeatSol 1 t (nodes i.castSucc.succ)
     let uGlued := glueLinearDiffusionSubdomains nodes (fun _ ↦ concreteSineHeatSol 1)
     IsLinearDiffusionInterfaceMatched univ nodes (fun _ ↦ 1) (fun _ _ ↦ 0) 0 0
       (fun x ↦ Real.sin (Real.pi * x)) αT (fun _ ↦ concreteSineHeatSol 1) ∧
     αT 0 1 ≠ αT 0 0 ∧
     (∀ t : ℝ, ContinuousOn (uGlued t) (Icc 0 1) ∧ uGlued t 0 = 0 ∧ uGlued t 1 = 0)) ∧
    (∃ (φL φR : Fin 4 → ℝ → ℝ)
       (v₀₁ v₀₂ : Fin 4 → ℝ → ℝ) (α₁ α₂ : Fin 3 → ℝ),
      α₁ ≠ α₂ ∧
      (let nodes := linearBenchmarkNodes
       let M := interfaceFluxSystemMatrix
         (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) (fun _ ↦ 1) (φL s)
           (nodes s.castSucc))
         (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) (fun _ ↦ 1) (φR s)
           (nodes s.castSucc))
         (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) (fun _ ↦ 1) (φL s)
           (nodes s.succ))
         (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) (fun _ ↦ 1) (φR s)
           (nodes s.succ))
       let rhs₁ := interfaceFluxRHS
         (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) (fun _ ↦ 1)
           (v₀₁ s) (nodes s.castSucc))
         (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) (fun _ ↦ 1)
           (v₀₁ s) (nodes s.succ))
         (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) (fun _ ↦ 1) (φR s)
           (nodes s.castSucc))
         (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) (fun _ ↦ 1) (φL s)
           (nodes s.succ)) 0 0
       let rhs₂ := interfaceFluxRHS
         (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) (fun _ ↦ 1)
           (v₀₂ s) (nodes s.castSucc))
         (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) (fun _ ↦ 1)
           (v₀₂ s) (nodes s.succ))
         (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) (fun _ ↦ 1) (φR s)
           (nodes s.castSucc))
         (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) (fun _ ↦ 1) (φL s)
           (nodes s.succ)) 0 0
       let uSub₁ : Fin 4 → ℝ → ℝ := fun s x ↦
         v₀₁ s x + extendInterfaceVals 0 0 α₁ s.castSucc * φL s x +
           extendInterfaceVals 0 0 α₁ s.succ * φR s x
       let uSub₂ : Fin 4 → ℝ → ℝ := fun s x ↦
         v₀₂ s x + extendInterfaceVals 0 0 α₂ s.castSucc * φL s x +
           extendInterfaceVals 0 0 α₂ s.succ * φR s x
       M.IsTridiagonal ∧
       M.mulVec α₁ = rhs₁ ∧
       M.mulVec α₂ = rhs₂ ∧
       ContinuousOn (glueLinearDiffusionStepSubdomains nodes uSub₁) (Icc 0 1) ∧
       ContinuousOn (glueLinearDiffusionStepSubdomains nodes uSub₂) (Icc 0 1) ∧
       (∀ s : Fin 4, IsLinearDiffusionStepSol (nodes s.castSucc) (nodes s.succ) 1 (fun _ ↦ 1)
         (fun x ↦ 1 * (2 + x - x ^ 2)) (extendInterfaceVals 0 0 α₁ s.castSucc)
         (extendInterfaceVals 0 0 α₁ s.succ) (glueLinearDiffusionStepSubdomains nodes uSub₁)) ∧
       (∀ s : Fin 4, IsLinearDiffusionStepSol (nodes s.castSucc) (nodes s.succ) 1 (fun _ ↦ 1)
         (fun x ↦ 2 * (2 + x - x ^ 2)) (extendInterfaceVals 0 0 α₂ s.castSucc)
         (extendInterfaceVals 0 0 α₂ s.succ)
         (glueLinearDiffusionStepSubdomains nodes uSub₂)))) := by
  have hDD : IsDomainDecomposition (Ioo (0 : ℝ) 1) linearBenchmarkFourSubdomainsOpen := by
    rw [isDomainDecomposition_def]
    exact ⟨iUnion_linearBenchmarkFourSubdomainsOpen,
      pairwise_disjoint_linearBenchmarkFourSubdomainsOpen⟩
  have hMono : StrictMono linearBenchmarkNodes := linearBenchmarkNodes_partition_properties.1
  have h0 : linearBenchmarkNodes 0 = 0 := linearBenchmarkNodes_partition_properties.2.1
  have h4 : linearBenchmarkNodes (Fin.last 4) = 1 := linearBenchmarkNodes_partition_properties.2.2.1
  refine ⟨hDD, ?_, ?_⟩
  · dsimp only
    have hSin := isLinearDiffusionSol_concreteSineHeatSol univ 1
    have hMatch := hSin.toIsLinearDiffusionInterfaceMatched hMono h0 h4
    have hGlue := hMatch.glue_global_properties hMono h0 h4
    refine ⟨hMatch, ?_, fun t ↦ ⟨hGlue.1 t (mem_univ t), hGlue.2.1 t (mem_univ t)⟩⟩
    have hpi : 0 < Real.sin (Real.pi * linearBenchmarkNodes (0 : Fin 3).castSucc.succ) := by
      have hn : linearBenchmarkNodes (0 : Fin 3).castSucc.succ = 1 / 4 := by
        simp [linearBenchmarkNodes_def]
      rw [hn]
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      linarith [Real.pi_pos]
    have hexp : Real.exp (-1 * Real.pi ^ 2 * 1) ≠ Real.exp (-1 * Real.pi ^ 2 * 0) := by
      intro hEq
      have harg := Real.exp_injective hEq
      have hp2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
      linarith
    intro hEq
    exact hexp (mul_right_cancel₀ hpi.ne' hEq)
  · let nodes := linearBenchmarkNodes
    let D : Fin 4 → ℝ := fun s ↦
      Real.exp (nodes s.succ - nodes s.castSucc) - Real.exp (nodes s.castSucc - nodes s.succ)
    let φL : Fin 4 → ℝ → ℝ := fun s x ↦
      (Real.exp (nodes s.succ - x) - Real.exp (x - nodes s.succ)) / D s
    let φR : Fin 4 → ℝ → ℝ := fun s x ↦
      (Real.exp (x - nodes s.castSucc) - Real.exp (nodes s.castSucc - x)) / D s
    let uEx : ℝ → ℝ → ℝ := fun k x ↦ k * (x * (1 - x))
    let α₁ : Fin 3 → ℝ := fun i ↦ uEx 1 (nodes i.castSucc.succ)
    let α₂ : Fin 3 → ℝ := fun i ↦ uEx 2 (nodes i.castSucc.succ)
    let v₀₁ : Fin 4 → ℝ → ℝ := fun s x ↦
      uEx 1 x - extendInterfaceVals 0 0 α₁ s.castSucc * φL s x -
        extendInterfaceVals 0 0 α₁ s.succ * φR s x
    let v₀₂ : Fin 4 → ℝ → ℝ := fun s x ↦
      uEx 2 x - extendInterfaceVals 0 0 α₂ s.castSucc * φL s x -
        extendInterfaceVals 0 0 α₂ s.succ * φR s x
    have hDiffφL : ∀ s x, DifferentiableAt ℝ (φL s) x := fun s ↦
      (isLinearDiffusionStepSol_expLeft (hMono s.castSucc_lt_succ)).1
    have hφL : ∀ s, IsLinearDiffusionStepSol (nodes s.castSucc) (nodes s.succ) 1 (fun _ ↦ 1)
        (fun _ ↦ 0) 1 0 (φL s) := fun s ↦
      (isLinearDiffusionStepSol_expLeft (hMono s.castSucc_lt_succ)).2
    have hDiffφR : ∀ s x, DifferentiableAt ℝ (φR s) x := fun s ↦
      (isLinearDiffusionStepSol_expRight (hMono s.castSucc_lt_succ)).1
    have hφR : ∀ s, IsLinearDiffusionStepSol (nodes s.castSucc) (nodes s.succ) 1 (fun _ ↦ 1)
        (fun _ ↦ 0) 0 1 (φR s) := fun s ↦
      (isLinearDiffusionStepSol_expRight (hMono s.castSucc_lt_succ)).2
    have hExt : ∀ k (s : Fin 4),
        (extendInterfaceVals 0 0 (fun i : Fin 3 ↦ uEx k (nodes i.castSucc.succ)) s.castSucc =
          uEx k (nodes s.castSucc)) ∧
        (extendInterfaceVals 0 0 (fun i : Fin 3 ↦ uEx k (nodes i.castSucc.succ)) s.succ =
          uEx k (nodes s.succ)) := by
      intro k s
      constructor
      · by_cases hs0 : s.val = 0
        · have hsEq : (s.castSucc : Fin 5) = 0 := Fin.ext hs0
          rw [hsEq, extendInterfaceVals_zero, show nodes 0 = 0 from h0]
          simp [uEx]
        · let i : Fin 3 := ⟨s.val - 1, by omega⟩
          have hsEq : (s.castSucc : Fin 5) = i.castSucc.succ := Fin.ext (by simp [i]; omega)
          rw [hsEq, extendInterfaceVals_castSucc_succ]
      · by_cases hs3 : s.val = 3
        · have hsEq : (s.succ : Fin 5) = Fin.last 4 := Fin.ext (by simp [hs3])
          rw [hsEq, extendInterfaceVals_last, show nodes (Fin.last 4) = 1 from h4]
          simp [uEx]
        · let i : Fin 3 := ⟨s.val, by omega⟩
          have hsEq : (s.succ : Fin 5) = i.castSucc.succ := Fin.ext rfl
          rw [hsEq, extendInterfaceVals_castSucc_succ]
    have hv₀ : ∀ (k : ℝ) (v₀ : Fin 4 → ℝ → ℝ),
        (v₀ = fun s x ↦
          uEx k x -
            extendInterfaceVals 0 0 (fun i : Fin 3 ↦ uEx k (nodes i.castSucc.succ)) s.castSucc *
              φL s x -
            extendInterfaceVals 0 0 (fun i : Fin 3 ↦ uEx k (nodes i.castSucc.succ)) s.succ *
              φR s x) →
        (∀ s x, DifferentiableAt ℝ (v₀ s) x) ∧
        (∀ s, IsLinearDiffusionStepSol (nodes s.castSucc) (nodes s.succ) 1 (fun _ ↦ 1)
          (fun x ↦ k * (2 + x - x ^ 2)) 0 0 (v₀ s)) := by
      intro k v₀ hv₀Eq
      subst hv₀Eq
      refine ⟨fun s x ↦ ?_, fun s ↦ ?_⟩
      · exact (((isLinearDiffusionStepSol_quad_exact (nodes s.castSucc) (nodes s.succ) k).1 x).sub
          ((hDiffφL s x).const_mul _)).sub ((hDiffφR s x).const_mul _)
      · have hq := (isLinearDiffusionStepSol_quad_exact (nodes s.castSucc) (nodes s.succ) k).2
        have hE := hExt k s
        dsimp only [uEx] at hE
        dsimp only at hq
        rw [← hE.1, ← hE.2] at hq
        exact isLinearDiffusionStepSol_sub_basis hq (hφL s) (hφR s)
    obtain ⟨hDiffv₁, hv₀₁⟩ := hv₀ 1 v₀₁ rfl
    obtain ⟨hDiffv₂, hv₀₂⟩ := hv₀ 2 v₀₂ rfl
    have hDiffL₁ : ∀ s : Fin 4,
        DifferentiableWithinAt ℝ (v₀₁ s) (Icc (nodes s.castSucc) (nodes s.succ))
          (nodes s.castSucc) ∧
        DifferentiableWithinAt ℝ (φL s) (Icc (nodes s.castSucc) (nodes s.succ))
          (nodes s.castSucc) ∧
        DifferentiableWithinAt ℝ (φR s) (Icc (nodes s.castSucc) (nodes s.succ))
          (nodes s.castSucc) :=
      fun s ↦ ⟨(hDiffv₁ s _).differentiableWithinAt,
        (hDiffφL s _).differentiableWithinAt, (hDiffφR s _).differentiableWithinAt⟩
    have hDiffR₁ : ∀ s : Fin 4,
        DifferentiableWithinAt ℝ (v₀₁ s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.succ) ∧
        DifferentiableWithinAt ℝ (φL s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.succ) ∧
        DifferentiableWithinAt ℝ (φR s) (Icc (nodes s.castSucc) (nodes s.succ))
          (nodes s.succ) :=
      fun s ↦ ⟨(hDiffv₁ s _).differentiableWithinAt,
        (hDiffφL s _).differentiableWithinAt, (hDiffφR s _).differentiableWithinAt⟩
    have hDiffL₂ : ∀ s : Fin 4,
        DifferentiableWithinAt ℝ (v₀₂ s) (Icc (nodes s.castSucc) (nodes s.succ))
          (nodes s.castSucc) ∧
        DifferentiableWithinAt ℝ (φL s) (Icc (nodes s.castSucc) (nodes s.succ))
          (nodes s.castSucc) ∧
        DifferentiableWithinAt ℝ (φR s) (Icc (nodes s.castSucc) (nodes s.succ))
          (nodes s.castSucc) :=
      fun s ↦ ⟨(hDiffv₂ s _).differentiableWithinAt,
        (hDiffφL s _).differentiableWithinAt, (hDiffφR s _).differentiableWithinAt⟩
    have hDiffR₂ : ∀ s : Fin 4,
        DifferentiableWithinAt ℝ (v₀₂ s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.succ) ∧
        DifferentiableWithinAt ℝ (φL s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.succ) ∧
        DifferentiableWithinAt ℝ (φR s) (Icc (nodes s.castSucc) (nodes s.succ))
          (nodes s.succ) :=
      fun s ↦ ⟨(hDiffv₂ s _).differentiableWithinAt,
        (hDiffφL s _).differentiableWithinAt, (hDiffφR s _).differentiableWithinAt⟩
    have hFluxEq : ∀ (k : ℝ) (v₀ : Fin 4 → ℝ → ℝ) (α : Fin 3 → ℝ),
        (∀ s x, v₀ s x + extendInterfaceVals 0 0 α s.castSucc * φL s x +
          extendInterfaceVals 0 0 α s.succ * φR s x = uEx k x) →
        ∀ i : Fin 3,
        linearStepFluxWithin (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) (fun _ ↦ 1)
          (fun y ↦ v₀ i.castSucc y +
            extendInterfaceVals 0 0 α i.castSucc.castSucc * φL i.castSucc y +
            extendInterfaceVals 0 0 α i.castSucc.succ * φR i.castSucc y)
          (nodes i.castSucc.succ) =
        linearStepFluxWithin (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) (fun _ ↦ 1)
          (fun y ↦ v₀ i.succ y +
            extendInterfaceVals 0 0 α i.succ.castSucc * φL i.succ y +
            extendInterfaceVals 0 0 α i.succ.succ * φR i.succ y)
          (nodes i.succ.castSucc) := by
      intro k v₀ α hEqSub i
      have hfnL : (fun y ↦ v₀ i.castSucc y +
          extendInterfaceVals 0 0 α i.castSucc.castSucc * φL i.castSucc y +
          extendInterfaceVals 0 0 α i.castSucc.succ * φR i.castSucc y) = uEx k :=
        funext (hEqSub i.castSucc)
      have hfnR : (fun y ↦ v₀ i.succ y +
          extendInterfaceVals 0 0 α i.succ.castSucc * φL i.succ y +
          extendInterfaceVals 0 0 α i.succ.succ * φR i.succ y) = uEx k :=
        funext (hEqSub i.succ)
      rw [linearStepFluxWithin_def, linearStepFluxWithin_def, hfnL, hfnR]
      have hDiffEx := (isLinearDiffusionStepSol_quad_exact 0 1 k).1
      have huL := uniqueDiffOn_Icc (hMono i.castSucc.castSucc_lt_succ)
        (nodes i.castSucc.succ) ⟨(hMono i.castSucc.castSucc_lt_succ).le, le_rfl⟩
      have huR := uniqueDiffOn_Icc (hMono i.succ.castSucc_lt_succ)
        (nodes i.succ.castSucc) ⟨le_rfl, (hMono i.succ.castSucc_lt_succ).le⟩
      have hin : (i.succ.castSucc : Fin 5) = i.castSucc.succ := Fin.ext rfl
      have hDiffR : DifferentiableAt ℝ (uEx k) (nodes i.succ.castSucc) := hDiffEx _
      rw [(hDiffEx _).derivWithin huL, hDiffR.derivWithin huR, hin]
    have hSys₁ := (linearDiffusionStep_fluxContinuity_iff nodes hMono (fun _ ↦ 1) v₀₁ φL φR
      hDiffL₁ hDiffR₁ 0 0 α₁).mp (hFluxEq 1 v₀₁ α₁ (fun _ _ ↦ by dsimp [v₀₁]; ring))
    have hSys₂ := (linearDiffusionStep_fluxContinuity_iff nodes hMono (fun _ ↦ 1) v₀₂ φL φR
      hDiffL₂ hDiffR₂ 0 0 α₂).mp (hFluxEq 2 v₀₂ α₂ (fun _ _ ↦ by dsimp [v₀₂]; ring))
    have hGlue₁ := linearDiffusionStep_dd_global_gluing nodes hMono 1 (fun _ ↦ 1)
      (fun x ↦ 1 * (2 + x - x ^ 2)) v₀₁ φL φR hv₀₁ hφL hφR 0 0 α₁
    have hGlue₂ := linearDiffusionStep_dd_global_gluing nodes hMono 1 (fun _ ↦ 1)
      (fun x ↦ 2 * (2 + x - x ^ 2)) v₀₂ φL φR hv₀₂ hφL hφR 0 0 α₂
    have hCont₁ := hGlue₁.1
    have hCont₂ := hGlue₂.1
    rw [show nodes 0 = 0 from h0, show nodes (Fin.last 4) = 1 from h4] at hCont₁ hCont₂
    refine ⟨φL, φR, v₀₁, v₀₂, α₁, α₂, ?_, isTridiagonal_interfaceFluxSystemMatrix _ _ _ _,
      hSys₁, hSys₂, hCont₁, hCont₂, hGlue₁.2.2.1, hGlue₂.2.2.1⟩
    intro hEqα
    have h0Eq := congrFun hEqα 0
    simp only [α₁, α₂, uEx, nodes, linearBenchmarkNodes_def] at h0Eq
    norm_num at h0Eq

end ConcreteWitness

end Papers.arxiv_2103_03316
