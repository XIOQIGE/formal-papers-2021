module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Barrett, Isaac Goldbring,
   "Everettian mechanics with hyperfinitely many worlds", arXiv:2106.04544 (v1),
   https://arxiv.org/abs/2106.04544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.EuclideanLaplacian
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import Papers.arxiv_2106_04544.ContinuousSpectrumEverett
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Concrete Example: Motion of a Particle in `ℝⁿ` and `ℝ`

Formalizes Section 6 (``, `main.tex:500-512`) on the canonical Hilbert spaces
`L²(ℝⁿ) = MeasureTheory.Lp ℂ 2 (volume : Measure (Fin n → ℝ))` and
`L²(ℝ) = MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)` with position multiplication observables
`X_j = MeasureTheory.mulRealLp volume (fun x ↦ x j)` and `X = MeasureTheory.mulRealLp volume id`,
free Hamiltonian `H_0 = -Δ`, Schrödinger Hamiltonians `H = c (-Δ) + V(X)` on the common dense
Schwartz core `𝓢(ℝⁿ, ℂ)`, `n`-dimensional hyperfinite models and Everett statistics, and
unconditional non-degenerate witnesses.

## Main declarations

* `Papers.arxiv_2106_04544.positionObservable`, `isSelfAdjoint_positionObservable`,
  `spectrum_positionObservable`: position coordinate operator `X_j` on `L²(ℝⁿ)`
  (`main.tex:502, 506`).
* `Papers.arxiv_2106_04544.positionObservable1D`, `exists_particle_faithful_model`,
  `particle_position_internalEigenvalue_dense`, `particle_unitary_evolution_close`,
  `particle_position_continuous_spectrum_everett`: 1D particle position model and Everett results.
* `Papers.arxiv_2106_04544.schwartzSubmodule`, `dense_schwartzSubmodule`,
  `hasCore_positionObservable_schwartz`: dense Schwartz core `𝓢(ℝⁿ, ℂ) ⊆ L²(ℝⁿ)` for `X_j`.
* `Papers.arxiv_2106_04544.freeHamiltonianRn`, `isSelfAdjoint_freeHamiltonianRn`,
  `hasCore_freeHamiltonianRn_schwartz`, `schrodingerHamiltonianRn`,
  `isSelfAdjoint_schrodingerHamiltonianRn`, `hasCore_schrodingerHamiltonianRn_schwartz`:
  self-adjoint free and perturbed Schrödinger Hamiltonians sharing the Schwartz core
  (`main.tex:502-506`).
* `Papers.arxiv_2106_04544.exists_particle_faithful_model_nd`,
  `particle_position_internalEigenvalue_dense_nd`, `particle_unitary_evolution_close_nd`,
  `particle_evolved_state_isNearstandard_nd`,
  `particle_evolved_loebSpectralMeasure_finHyperreal_eq_one_nd`,
  `particle_position_continuous_spectrum_everett_nd`,
  `particle_evolved_position_continuous_spectrum_everett_nd`,
  `particle_eigenvector_sub_orthogonal_nd`: full `n`-dimensional hyperfinite representation,
  unitary evolution, finite-eigenvalue Loeb measure concentration, eigenstate orthogonality, and
  Everett relative-frequency theorems (`main.tex:506-511`).
* `Papers.arxiv_2106_04544.particle_faithful_model_witness`,
  `schrodinger_faithful_model_witness`, `everett_continuous_spectrum_witness`,
  `everett_evolved_continuous_spectrum_witness`: unconditional non-degenerate witnesses using
  normalized Schwartz Gaussian states.

## Source correspondence

* Section 6 (``, `main.tex:502-506`): `positionObservable`,
  `freeHamiltonianRn`, `schrodingerHamiltonianRn`, `schwartzSubmodule`, common Schwartz core,
  and `exists_particle_faithful_model_nd`.
* Section 6 (`main.tex:506-511`): `particle_position_internalEigenvalue_dense_nd`,
  `particle_eigenvector_sub_orthogonal_nd`, `particle_unitary_evolution_close_nd`,
  `particle_evolved_state_isNearstandard_nd`,
  `particle_evolved_loebSpectralMeasure_finHyperreal_eq_one_nd`,
  `particle_position_continuous_spectrum_everett_nd`, and witnesses.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_04544

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace LinearPMap SchwartzMap

section ParticleExample

/-! ### Position observables `X_j` on `L²(ℝⁿ)` and `X` on `L²(ℝ)` (`main.tex:502`) -/

/-- The `j`-th coordinate position observable `X_j` acting by multiplication `(X_j ψ)(x) = x_j ψ(x)`
on `L²(ℝⁿ) = MeasureTheory.Lp ℂ 2 (volume : Measure (Fin n → ℝ))` (`main.tex:502`). -/
noncomputable def positionObservable (n : ℕ) (j : Fin n) :
    Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ)) :=
  MeasureTheory.mulRealLp (volume : Measure (Fin n → ℝ)) (fun x ↦ x j)

/-- The position observable `X_j` is self-adjoint on `L²(ℝⁿ)`. -/
theorem isSelfAdjoint_positionObservable (n : ℕ) (j : Fin n) :
    IsSelfAdjoint (positionObservable n j) :=
  MeasureTheory.isSelfAdjoint_mulRealLp _ _ (continuous_apply j).aemeasurable

/-- The spectrum of the `j`-th position observable `X_j` on `L²(ℝⁿ)` is the entire real line
`σ(X_j) = ℝ` (`main.tex:506`). -/
theorem spectrum_positionObservable (n : ℕ) (j : Fin n) :
    (positionObservable n j).spectrum = Complex.ofReal '' (Set.univ : Set ℝ) := by
  rw [positionObservable, MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange
    (volume : Measure (Fin n → ℝ)) (fun x ↦ x j) (continuous_apply j).aemeasurable]
  congr 1
  rw [MeasureTheory.essentialRange_eq_closure_image_of_continuousOn (volume : Measure (Fin n → ℝ))
    isOpen_univ (by simp) (fun U hU _ hUne ↦ (hU.measure_pos volume hUne).ne')
    (continuous_apply j).continuousOn]
  have himg : (fun x : Fin n → ℝ ↦ x j) '' (Set.univ : Set (Fin n → ℝ)) = Set.univ := by
    ext r
    exact ⟨fun _ ↦ mem_univ r, fun _ ↦ ⟨fun _ ↦ r, mem_univ _, rfl⟩⟩
  rw [himg, closure_univ]

/-- The 1D position observable `X` acting by `(X ψ)(x) = x ψ(x)` on
`L²(ℝ) = MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)` (`main.tex:506-511`). -/
noncomputable def positionObservable1D :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  MeasureTheory.mulRealLp (volume : Measure ℝ) id

/-- The 1D position observable `X` is self-adjoint on `L²(ℝ)`. -/
theorem isSelfAdjoint_positionObservable1D : IsSelfAdjoint positionObservable1D :=
  MeasureTheory.isSelfAdjoint_mulRealLp _ _ aemeasurable_id

/-- The spectrum of the 1D position observable `X` on `L²(ℝ)` is `σ(X) = ℝ` (`main.tex:506`). -/
theorem spectrum_positionObservable1D :
    positionObservable1D.spectrum = Complex.ofReal '' (Set.univ : Set ℝ) := by
  rw [positionObservable1D, MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange
    (volume : Measure ℝ) id aemeasurable_id]
  congr 1
  have hvol : (volume : Measure ℝ) = (volume : Measure ℝ).restrict Set.univ :=
    Measure.restrict_univ.symm
  rw [hvol, MeasureTheory.essentialRange_restrict_volume_eq_closure_image
    isOpen_univ continuous_id.continuousOn]
  simp

/-! ### Faithful hyperfinite model and Everett statistics for a 1D particle (`main.tex:506-511`) -/

private lemma infinite_of_dense_submodule {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {M : Submodule ℂ H} (hM_dense : Dense (M : Set H)) :
    Infinite M := by
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hcl := hM_dense v
    rw [hbot, Submodule.bot_coe, closure_singleton, mem_singleton_iff] at hcl
    exact hv hcl
  obtain ⟨u, huM, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne_bot
  let emb : ℂ → M := fun c ↦ ⟨c • u, M.smul_mem c huM⟩
  have hemb_inj : Function.Injective emb := by
    intro c₁ c₂ h
    have h1 : c₁ • u = c₂ • u := congrArg Subtype.val h
    exact smul_left_injective ℂ hu0 h1
  exact Infinite.of_injective emb hemb_inj

/-- **Existence of a faithful hyperfinite model for a 1D particle (`main.tex:506`)**:
for any self-adjoint Hamiltonian `H_op` on `L²(ℝ)` sharing a common dense core `M` with the
position observable `X` (such as `C_c^∞(ℝ)` for `H = -(ħ / 2m) Δ + V(X)` under Kato's theorem,
`main.tex:504-506`), there exists a countably incomplete ultrafilter `U₀` and an adapted
hyperfinite-dimensional subspace `H_hyp` of `*L²(ℝ)` such that `(H_hyp, X_{H_hyp}, H_{H_hyp})`
is a faithful model of `(L²(ℝ), X, H_op)`. -/
theorem exists_particle_faithful_model
    {M : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))}
    (hM_dense : Dense (M : Set (Lp ℂ 2 (volume : Measure ℝ))))
    {H_op : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hH : IsSelfAdjoint H_op)
    (hcoreX : positionObservable1D.HasCore M)
    (hcoreH : H_op.HasCore M) :
    ∃ (J : Type) (U₀ : Ultrafilter J) (hU₀ : U₀.toFilter.IsCountablyIncomplete)
      (H_hyp : HyperfiniteSubspace U₀ (Lp ℂ 2 (volume : Measure ℝ)))
      (hadapt : H_hyp.IsAdaptedTo M),
      IsFaithfulModel hU₀
        (H_hyp.naturalExtensionOp hadapt isSelfAdjoint_positionObservable1D.isFormalAdjoint
          hcoreX.le_domain)
        (H_hyp.naturalExtensionOp hadapt hH.isFormalAdjoint hcoreH.le_domain)
        isSelfAdjoint_positionObservable1D hH := by
  have hnt : Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) := by
    let f : Lp ℂ 2 (volume : Measure ℝ) :=
      MeasureTheory.indicatorConstLp 2 (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
        (by simp [Real.volume_Ioo]) (1 : ℂ)
    refine ⟨⟨0, f, fun h ↦ ?_⟩⟩
    have hnorm : ‖f‖ = 0 := by rw [← h, norm_zero]
    rw [MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num)] at hnorm
    simp at hnorm
  have hinf : Infinite M := infinite_of_dense_submodule hM_dense
  let U₀ : Ultrafilter (Finset M) := Ultrafilter.directedUltrafilter M
  have hU₀ : U₀.toFilter.IsCountablyIncomplete := isCountablyIncomplete_directedUltrafilter M
  let H_hyp : HyperfiniteSubspace U₀ (Lp ℂ 2 (volume : Measure ℝ)) :=
    { stage := fun F ↦ Submodule.span ℂ ((Subtype.val : M → Lp ℂ 2 (volume : Measure ℝ)) ''
        (F : Set M))
      eventually_finiteDimensional := Eventually.of_forall fun F ↦
        FiniteDimensional.span_of_finite ℂ ((F.finite_toSet).image _) }
  have hadapt : H_hyp.IsAdaptedTo M := by
    refine ⟨fun φ hφ ↦ ?_, Eventually.of_forall fun F ↦ ?_⟩
    · have hev : ∀ᶠ F : Finset M in U₀.toFilter, (⟨φ, hφ⟩ : M) ∈ F :=
        Ultrafilter.eventually_mem_directedUltrafilter (⟨φ, hφ⟩ : M)
      exact hev.mono fun F hF ↦ Submodule.subset_span ⟨⟨φ, hφ⟩, hF, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨ψ, _, rfl⟩
      exact ψ.2
  exact ⟨Finset M, U₀, hU₀, H_hyp, hadapt,
    isFaithfulModel_of_common_core (hM_dense := hM_dense) hU₀ hadapt
      isSelfAdjoint_positionObservable1D hH hcoreX hcoreH⟩

/-- **Infinite-precision approximate position eigenvalues (`main.tex:506`)**: for any
hyperfinite-dimensional subspace `H_hyp` adapted to a core `M` of the position operator `X`,
every real position `λ ∈ ℝ` is infinitely close to an internal eigenvalue `λ'` of `X_{H_hyp}`. -/
theorem particle_position_internalEigenvalue_dense
    {I : Type*} {U : Ultrafilter I}
    {H_hyp : HyperfiniteSubspace U (Lp ℂ 2 (volume : Measure ℝ))}
    {M : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))}
    (hadapt : H_hyp.IsAdaptedTo M)
    (hcoreX : positionObservable1D.HasCore M)
    (lam : ℝ) :
    ∃ lam' : Germ U.toFilter ℝ,
      H_hyp.IsInternalEigenvalue positionObservable1D lam' ∧
      U.InfinitesimallyClose lam' (lam : Germ U.toFilter ℝ) := by
  have hspec : (lam : ℂ) ∈ positionObservable1D.spectrum := by
    rw [spectrum_positionObservable1D]
    exact ⟨lam, mem_univ lam, rfl⟩
  exact H_hyp.exists_internalEigenvalue_infinitesimallyClose
    hadapt isSelfAdjoint_positionObservable1D hcoreX hspec

/-- **Quantum dynamics of a particle (`main.tex:508-509`)**: for any initial domain state
`φ ∈ D(H_op)` and standard time `t ∈ ℝ`, the internal unitary time evolution
`V_t φ = e^{-it H_{H_hyp}} φ` is infinitesimally close to the standard Schrödinger unitary
evolution `U_t φ`. -/
theorem particle_unitary_evolution_close
    {I : Type*} {U : Ultrafilter I}
    {H_hyp : HyperfiniteSubspace U (Lp ℂ 2 (volume : Measure ℝ))}
    {M : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))}
    (hM_dense : Dense (M : Set (Lp ℂ 2 (volume : Measure ℝ))))
    (hadapt : H_hyp.IsAdaptedTo M)
    {H_op : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hH : IsSelfAdjoint H_op) (hcoreH : H_op.HasCore M)
    (φ : H_op.domain) (t : ℝ) :
    U.InfinitesimallyClose
      ((H_hyp.naturalExtensionOp hadapt hH.isFormalAdjoint hcoreH.le_domain).internalUnitary t
        ((φ : Lp ℂ 2 (volume : Measure ℝ)) :
          Germ U.toFilter (Lp ℂ 2 (volume : Measure ℝ))))
      ((TauCeti.ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t)
        (φ : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ)) :
          Germ U.toFilter (Lp ℂ 2 (volume : Measure ℝ))) :=
  (H_hyp.naturalExtensionOp hadapt hH.isFormalAdjoint
    hcoreH.le_domain).internalUnitary_infinitesimallyClose
    hH (H_hyp.naturalExtension_isHullExtensionOf hM_dense hadapt hH hcoreH) (φ : _) t

/-- **Everett position statistics for a 1D particle (`main.tex:511`)**: if `X` and `H_op` share a
common dense core `M` and `H_hyp` is adapted to `M`, then for any nearstandard state `φ ∈ ns(H_hyp)`
with unit standard part `‖st(φ)‖ = 1` and any sufficiently large hypernatural `K ≥ K₀`, for
`ζ_L^{K, φ}`-almost every trajectory `y` and every Borel set `F ⊆ ℝ`, the Loeb counting relative
frequency of position outcomes infinitely close to `F` equals the standard Born probability
`μ^{X, st(φ)}(F)`. -/
theorem particle_position_continuous_spectrum_everett
    {I : Type*} {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U (Lp ℂ 2 (volume : Measure ℝ))}
    {M : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))}
    (hM_dense : Dense (M : Set (Lp ℂ 2 (volume : Measure ℝ))))
    (hadapt : H_hyp.IsAdaptedTo M)
    {H_op : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hH : IsSelfAdjoint H_op)
    (hcoreX : positionObservable1D.HasCore M)
    (hcoreH : H_op.HasCore M)
    {φ : Germ U.toFilter (Lp ℂ 2 (volume : Measure ℝ))}
    (hx : IsNearstandard H_hyp φ)
    (hunit : ‖stdPart H_hyp hx‖ = 1)
    {K : I → ℕ} (hK : ∀ᶠ i in U.toFilter, everettUniformThreshold U hU H_hyp i ≤ K i) :
    ∀ᵐ y ∂(zetaLoebMeasure U hU
      (H_hyp.naturalExtensionOp hadapt isSelfAdjoint_positionObservable1D.isFormalAdjoint
        hcoreX.le_domain) hx K),
      ∀ {F : Set ℝ}, MeasurableSet F →
        etaLoebMeasure U hU K
          (everettHitSet
            (H_hyp.naturalExtensionOp hadapt isSelfAdjoint_positionObservable1D.isFormalAdjoint
              hcoreX.le_domain) F K y) =
          (positionObservable1D.realSpectralPVM isSelfAdjoint_positionObservable1D).diag
            (stdPart H_hyp hx) F :=
  everett_continuous_spectrum_relative_frequency hU
    (isFaithfulModel_of_common_core (hM_dense := hM_dense) hU hadapt
      isSelfAdjoint_positionObservable1D hH hcoreX hcoreH)
    hx hunit hK

end ParticleExample

section ParticleExampleND

open scoped FourierTransform SchwartzMap

/-! ### Unitary equivalence with `EuclideanSpace`, Schwartz core, and Schrödinger Hamiltonians -/

/-- Canonical unitary equivalence `L²(EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℂ] L²(ℝⁿ)` induced by the
measure-preserving coordinate equivalence `WithLp.toLp 2`. -/
noncomputable def configL2Equiv (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (PiLp.volume_preserving_toLp (Fin n))
    (PiLp.volume_preserving_ofLp (Fin n))
    (Eventually.of_forall fun x ↦ WithLp.toLp_ofLp 2 x)

theorem configL2Equiv_def (n : ℕ) :
    configL2Equiv n =
      Lp.compMeasurePreservingₗᵢEquiv ℂ
        (PiLp.volume_preserving_toLp (Fin n))
        (PiLp.volume_preserving_ofLp (Fin n))
        (Eventually.of_forall fun x ↦ WithLp.toLp_ofLp 2 x) :=
  rfl

theorem coeFn_configL2Equiv_ae (n : ℕ)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (configL2Equiv n ψ : (Fin n → ℝ) → ℂ) =ᵐ[volume]
      fun x : Fin n → ℝ ↦ ψ (WithLp.toLp 2 x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (PiLp.volume_preserving_toLp (Fin n))
    (PiLp.volume_preserving_ofLp (Fin n))
    (Eventually.of_forall fun x ↦ WithLp.toLp_ofLp 2 x) ψ

theorem coeFn_configL2Equiv_symm_ae (n : ℕ)
    (ψ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    ((configL2Equiv n).symm ψ : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin n) ↦ ψ (WithLp.ofLp x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
    (PiLp.volume_preserving_toLp (Fin n))
    (PiLp.volume_preserving_ofLp (Fin n))
    (Eventually.of_forall fun x ↦ WithLp.toLp_ofLp 2 x) ψ

/-- The dense subspace of `L²(ℝⁿ)` formed by complex Schwartz functions `𝓢(Fin n → ℝ, ℂ)`. -/
noncomputable def schwartzSubmodule (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :=
  LinearMap.range (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Fin n → ℝ))).toLinearMap

theorem schwartzSubmodule_def (n : ℕ) :
    schwartzSubmodule n =
      LinearMap.range (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Fin n → ℝ))).toLinearMap :=
  rfl

theorem mem_schwartzSubmodule_iff (n : ℕ) (ψ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    ψ ∈ schwartzSubmodule n ↔
      ∃ f : 𝓢(Fin n → ℝ, ℂ), f.toLp 2 (volume : Measure (Fin n → ℝ)) = ψ :=
  Iff.rfl

/-- The Schwartz subspace `schwartzSubmodule n` is dense in `L²(ℝⁿ)`. -/
theorem dense_schwartzSubmodule (n : ℕ) :
    Dense (schwartzSubmodule n : Set (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))) := by
  have hrange : (schwartzSubmodule n : Set (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))) =
      Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (Fin n → ℝ))) := by
    ext u
    simp [schwartzSubmodule_def, SchwartzMap.toLpCLM_apply]
  rw [hrange]
  exact SchwartzMap.denseRange_toLpCLM (E := Fin n → ℝ) (F := ℂ) ENNReal.ofNat_ne_top

private lemma mulRealLp_domRestrict_adjoint_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.HasTemperateGrowth] [IsFiniteMeasureOnCompacts μ]
    (g : E → ℝ) (hg : Continuous g)
    (hdom : ∀ φ : 𝓢(E, ℂ), φ.toLp 2 μ ∈ (mulRealLp μ g).domain)
    (u : ((mulRealLp μ g).domRestrict
      (LinearMap.range (SchwartzMap.toLpCLM ℂ ℂ 2 μ).toLinearMap))†.domain) :
    (((mulRealLp μ g).domRestrict
      (LinearMap.range (SchwartzMap.toLpCLM ℂ ℂ 2 μ).toLinearMap))† u : E → ℂ) =ᵐ[μ]
      fun x : E ↦ (g x : ℂ) * (u : Lp ℂ 2 μ) x := by
  let S : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range (SchwartzMap.toLpCLM ℂ ℂ 2 μ).toLinearMap
  let A : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ := mulRealLp μ g
  let T : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ := A.domRestrict S
  have hSA : S ≤ A.domain := by
    rintro _ ⟨φ, rfl⟩
    exact hdom φ
  have hTdom : T.domain = S := by
    rw [LinearPMap.domRestrict_domain, inf_of_le_left hSA]
  have hTdense : Dense (T.domain : Set (Lp ℂ 2 μ)) := by
    have hrange : (T.domain : Set (Lp ℂ 2 μ)) = Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 μ) := by
      rw [hTdom]
      ext w
      simp [S, SchwartzMap.toLpCLM_apply]
    rw [hrange]
    exact SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) ENNReal.ofNat_ne_top
  have hloc : LocallyIntegrable (fun x : E ↦ (g x : ℂ) * (u : Lp ℂ 2 μ) x) μ := by
    intro x
    obtain ⟨K, hK_comp, hK_mem⟩ := exists_compact_mem_nhds x
    obtain ⟨M, _, hM⟩ := (hK_comp.image_of_continuousOn
      (Complex.continuous_ofReal.comp hg).continuousOn).isBounded.exists_pos_norm_lt
    have hu_int : IntegrableOn ((u : Lp ℂ 2 μ) : E → ℂ) K μ :=
      ((Lp.memLp (u : Lp ℂ 2 μ)).locallyIntegrable one_le_two).integrableOn_isCompact hK_comp
    refine ⟨K, hK_mem, (hu_int.norm.const_mul M).mono'
      ((Complex.continuous_ofReal.comp hg).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (u : Lp ℂ 2 μ))).restrict ?_⟩
    filter_upwards [ae_restrict_mem hK_comp.measurableSet] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM (g y : ℂ) ⟨y, hy, rfl⟩).le (norm_nonneg _)
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (T† u) hloc fun φ ↦ ?_
  let ψ : 𝓢(E, ℂ) := φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hψ_mem : ψ.toLp 2 μ ∈ T.domain := by
    rw [hTdom]
    exact ⟨ψ, rfl⟩
  have hinner : ⟪(ψ.toLp 2 μ : Lp ℂ 2 μ), T† u⟫_ℂ =
      ⟪T ⟨ψ.toLp 2 μ, hψ_mem⟩, (u : Lp ℂ 2 μ)⟫_ℂ := by
    simpa only [inner_conj_symm] using
      congrArg (starRingEnd ℂ) (LinearPMap.adjoint_isFormalAdjoint hTdense u ⟨ψ.toLp 2 μ, hψ_mem⟩)
  have hTψ : T ⟨ψ.toLp 2 μ, hψ_mem⟩ = A ⟨ψ.toLp 2 μ, hSA ⟨ψ, rfl⟩⟩ :=
    LinearPMap.domRestrict_apply rfl
  rw [hTψ] at hinner
  have h_lhs : ⟪(ψ.toLp 2 μ : Lp ℂ 2 μ), T† u⟫_ℂ = ∫ x : E, φ x • (T† u : E → ℂ) x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp 2 μ] with x hx
    have hconj : (starRingEnd ℂ) ((Complex.conjCLE : ℂ →L[ℝ] ℂ) (φ x)) = φ x :=
      Complex.conj_conj (φ x)
    rw [hx, RCLike.inner_apply, SchwartzMap.postcompCLM_apply, hconj, smul_eq_mul, mul_comm]
  have h_rhs : ⟪A ⟨ψ.toLp 2 μ, hSA ⟨ψ, rfl⟩⟩, (u : Lp ℂ 2 μ)⟫_ℂ =
      ∫ x : E, φ x • ((g x : ℂ) * (u : Lp ℂ 2 μ) x) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulRealLp_apply μ g ⟨ψ.toLp 2 μ, hSA ⟨ψ, rfl⟩⟩,
      ψ.coeFn_toLp 2 μ] with x hAx hψx
    have hconj : (starRingEnd ℂ) ((Complex.conjCLE : ℂ →L[ℝ] ℂ) (φ x)) = φ x :=
      Complex.conj_conj (φ x)
    rw [hAx, hψx, RCLike.inner_apply, SchwartzMap.postcompCLM_apply, map_mul,
      Complex.conj_ofReal, hconj, smul_eq_mul]
    ring
  rw [Lp.toTemperedDistribution_apply, ← h_lhs, hinner, h_rhs]

private lemma hasCore_mulRealLp_schwartz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.HasTemperateGrowth] [IsFiniteMeasureOnCompacts μ]
    (g : E → ℝ) (hg : Continuous g)
    (hdom : ∀ φ : 𝓢(E, ℂ), φ.toLp 2 μ ∈ (mulRealLp μ g).domain) :
    (mulRealLp μ g).HasCore
      (LinearMap.range (SchwartzMap.toLpCLM ℂ ℂ 2 μ).toLinearMap) := by
  set S : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range (SchwartzMap.toLpCLM ℂ ℂ 2 μ).toLinearMap
  set A : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ := mulRealLp μ g
  set T : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ := A.domRestrict S
  have hSA : S ≤ A.domain := by
    rintro _ ⟨φ, rfl⟩
    exact hdom φ
  have hTA : T ≤ A := LinearPMap.domRestrict_le
  have hTdom : T.domain = S := by
    rw [LinearPMap.domRestrict_domain, inf_of_le_left hSA]
  have hTdense : Dense (T.domain : Set (Lp ℂ 2 μ)) := by
    have hrange : (T.domain : Set (Lp ℂ 2 μ)) = Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 μ) := by
      rw [hTdom]
      ext w
      simp [S, SchwartzMap.toLpCLM_apply]
    rw [hrange]
    exact SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) ENNReal.ofNat_ne_top
  have hA : IsSelfAdjoint A := isSelfAdjoint_mulRealLp μ g hg.aemeasurable
  have hTsym : T.IsFormalAdjoint T := hA.isFormalAdjoint.mono hTA hTA
  have hTadj_le : T† ≤ A := by
    have hdom_le : T†.domain ≤ A.domain := by
      intro u hu
      have hae := mulRealLp_domRestrict_adjoint_ae μ g hg hdom ⟨u, hu⟩
      exact (mem_mulRealLp_domain_iff μ g u).mpr ((Lp.memLp (T† ⟨u, hu⟩)).ae_eq hae)
    refine ⟨hdom_le, fun u v huv ↦ Lp.ext ?_⟩
    have hae1 := mulRealLp_domRestrict_adjoint_ae μ g hg hdom u
    have hae2 := coeFn_mulRealLp_apply μ g v
    rw [huv] at hae1
    exact hae1.trans hae2.symm
  have hA_le_adj : A ≤ T† := by
    have h := LinearPMap.adjoint_antitone hTdense hTA
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h
  have hTadj_sa : IsSelfAdjoint T† := by
    rw [le_antisymm hTadj_le hA_le_adj]
    exact hA
  have hTcl_sa : IsSelfAdjoint T.closure :=
    (LinearPMap.isSelfAdjoint_closure_iff_isSelfAdjoint_adjoint hTdense hTsym).mpr hTadj_sa
  have hTcl_le_A : T.closure ≤ A := by
    simpa only [hA.isClosed.closure_eq] using hA.isClosed.isClosable.closure_mono hTA
  exact ⟨hSA, hTcl_sa.eq_of_le hA hTcl_le_A⟩

/-- The Schwartz subspace `schwartzSubmodule n` is a core for the position observable
`positionObservable n j` on `L²(ℝⁿ)` (`main.tex:504-506`). -/
theorem hasCore_positionObservable_schwartz (n : ℕ) (j : Fin n) :
    (positionObservable n j).HasCore (schwartzSubmodule n) := by
  refine hasCore_mulRealLp_schwartz (volume : Measure (Fin n → ℝ))
    (fun x ↦ x j) (continuous_apply j) fun φ ↦ ?_
  rw [mem_mulRealLp_domain_iff]
  have hg : (fun x : Fin n → ℝ ↦ (x j : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM ∘L
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasTemperateGrowth
  let ψ : 𝓢(Fin n → ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : Fin n → ℝ ↦ (x j : ℂ)) φ
  refine (ψ.memLp 2 (volume : Measure (Fin n → ℝ))).ae_eq ?_
  filter_upwards [φ.coeFn_toLp 2 (volume : Measure (Fin n → ℝ))] with x hx
  rw [hx, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]

private lemma hasCore_unitaryConj {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H} {S : Submodule ℂ H}
    (hcore : A.HasCore S) :
    (LinearPMap.unitaryConj U A).HasCore (S.map (U : H →ₗ[ℂ] H')) := by
  have hle : S.map (U : H →ₗ[ℂ] H') ≤ (LinearPMap.unitaryConj U A).domain := by
    rintro _ ⟨x, hx, rfl⟩
    exact LinearPMap.map_mem_unitaryConj_domain U A ⟨x, hcore.le_domain hx⟩
  refine ⟨hle, ?_⟩
  have hdom_eq : (LinearPMap.unitaryConj U A).domRestrict (S.map (U : H →ₗ[ℂ] H')) =
      LinearPMap.unitaryConj U (A.domRestrict S) := by
    refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
    · ext z
      simp only [LinearPMap.domRestrict_domain, Submodule.mem_inf,
        LinearPMap.mem_unitaryConj_domain_iff, Submodule.mem_map]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, _⟩
        exact ⟨by simpa using hw, by simpa using hcore.le_domain hw⟩
      · rintro ⟨hmemS, hmemA⟩
        exact ⟨⟨U.symm z, hmemS, U.apply_symm_apply z⟩, hmemA⟩
    · have hxS : x ∈ S.map (U : H →ₗ[ℂ] H') := by
        rw [LinearPMap.domRestrict_domain] at hx
        exact hx.1
      have hyS : U.symm x ∈ (A.domRestrict S).domain :=
        (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := A.domRestrict S)).mp hy
      have hyA : U.symm x ∈ A.domain := by
        rw [LinearPMap.domRestrict_domain] at hyS
        exact hyS.2
      have hxA : x ∈ (LinearPMap.unitaryConj U A).domain := hle hxS
      have h1 :
          ((LinearPMap.unitaryConj U A).domRestrict (S.map (U : H →ₗ[ℂ] H'))) ⟨x, hx⟩ =
            (LinearPMap.unitaryConj U A) ⟨x, hxA⟩ :=
        LinearPMap.domRestrict_apply rfl
      have h2 : (A.domRestrict S) ⟨U.symm x, hyS⟩ = A ⟨U.symm x, hyA⟩ :=
        LinearPMap.domRestrict_apply rfl
      rw [h1, LinearPMap.unitaryConj_apply, LinearPMap.unitaryConj_apply, h2]
  rw [hdom_eq, LinearPMap.closure_unitaryConj, hcore.closure_eq]

/-- The free Schrödinger Hamiltonian `H_0 = -Δ` on `L²(ℝⁿ)`, obtained by conjugating
`MeasureTheory.freeHamiltonian (EuclideanSpace ℝ (Fin n))` across `configL2Equiv n`
(`main.tex:502`). -/
noncomputable def freeHamiltonianRn (n : ℕ) :
    Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ)) :=
  LinearPMap.unitaryConj (configL2Equiv n)
    (MeasureTheory.freeHamiltonian (EuclideanSpace ℝ (Fin n)))

theorem freeHamiltonianRn_def (n : ℕ) :
    freeHamiltonianRn n =
      LinearPMap.unitaryConj (configL2Equiv n)
        (MeasureTheory.freeHamiltonian (EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- The free Schrödinger Hamiltonian `H_0 = -Δ` on `L²(ℝⁿ)` is self-adjoint. -/
theorem isSelfAdjoint_freeHamiltonianRn (n : ℕ) :
    IsSelfAdjoint (freeHamiltonianRn n) :=
  LinearPMap.isSelfAdjoint_unitaryConj
    (MeasureTheory.isSelfAdjoint_freeHamiltonian (E := EuclideanSpace ℝ (Fin n)))

/-- The Schwartz subspace `schwartzSubmodule n` is a core for the free Schrödinger Hamiltonian
`H_0 = -Δ` on `L²(ℝⁿ)` (`main.tex:504-506`). -/
theorem hasCore_freeHamiltonianRn_schwartz (n : ℕ) :
    (freeHamiltonianRn n).HasCore (schwartzSubmodule n) := by
  let E := EuclideanSpace ℝ (Fin n)
  let SE : Submodule ℂ (Lp ℂ 2 (volume : Measure E)) :=
    LinearMap.range (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)).toLinearMap
  have hmul_core :
      (mulRealLp (volume : Measure E) (-⇑TauCeti.laplacianSymbol)).HasCore SE := by
    refine hasCore_mulRealLp_schwartz (volume : Measure E) (-⇑TauCeti.laplacianSymbol)
      TauCeti.laplacianSymbol.continuous.neg fun f ↦ ?_
    have hmem_free := MeasureTheory.schwartz_toLp_mem_freeHamiltonian_domain (E := E) (𝓕⁻ f)
    rw [MeasureTheory.freeHamiltonian_domain_eq,
      MeasureTheory.mem_euclideanLaplacian_domain_iff_mulRealLp_domain] at hmem_free
    have hF : Lp.fourierTransformₗᵢ E ℂ ((𝓕⁻ f).toLp 2 (volume : Measure E)) =
        f.toLp 2 (volume : Measure E) := by
      change 𝓕 ((𝓕⁻ f).toLp 2 (volume : Measure E)) = f.toLp 2 (volume : Measure E)
      rw [SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq]
    rw [hF] at hmem_free
    rwa [MeasureTheory.mulRealLp_neg, LinearPMap.neg_domain]
  have hfree_core : (MeasureTheory.freeHamiltonian E).HasCore SE := by
    rw [MeasureTheory.freeHamiltonian_eq_unitaryConj_mulRealLp]
    have hmap : SE.map ((Lp.fourierTransformₗᵢ E ℂ).symm : Lp ℂ 2 (volume : Measure E) →ₗ[ℂ]
        Lp ℂ 2 (volume : Measure E)) = SE := by
      ext u
      simp only [Submodule.mem_map, LinearMap.mem_range, SE]
      constructor
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
        exact ⟨𝓕⁻ f, (SchwartzMap.toLp_fourierInv_eq f).symm⟩
      · rintro ⟨g, rfl⟩
        refine ⟨(𝓕 g).toLp 2 (volume : Measure E), ⟨𝓕 g, rfl⟩, ?_⟩
        change 𝓕⁻ ((𝓕 g).toLp 2 (volume : Measure E)) = g.toLp 2 (volume : Measure E)
        rw [SchwartzMap.toLp_fourierInv_eq, FourierTransform.fourierInv_fourier_eq]
    convert hasCore_unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm hmul_core using 1
    exact hmap.symm
  have hmap_rn : SE.map ((configL2Equiv n : Lp ℂ 2 (volume : Measure E) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ)))) = schwartzSubmodule n := by
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
    have hcomp : ∀ φ : 𝓢(Fin n → ℝ, ℂ),
        configL2Equiv n ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ).toLp 2
          (volume : Measure E)) = φ.toLp 2 (volume : Measure (Fin n → ℝ)) := by
      intro φ
      let f : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ
      refine Lp.ext ?_
      filter_upwards [coeFn_configL2Equiv_ae n (f.toLp 2 (volume : Measure E)),
        (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.ae_eq_comp
          (f.coeFn_toLp 2 (volume : Measure E)),
        φ.coeFn_toLp 2 (volume : Measure (Fin n → ℝ))] with x h1 h2 h3
      have hf_eq : f (WithLp.toLp 2 x) = φ x := by
        rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
        rfl
      exact h1.trans ((h2.trans hf_eq).trans h3.symm)
    ext u
    simp only [Submodule.mem_map, mem_schwartzSubmodule_iff, SE, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      let φ : 𝓢(Fin n → ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f
      have hf_eq : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ = f := by
        ext y
        simp only [φ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
          ContinuousLinearEquiv.symm_apply_apply]
      refine ⟨φ, ?_⟩
      change φ.toLp 2 (volume : Measure (Fin n → ℝ)) =
        configL2Equiv n (f.toLp 2 (volume : Measure E))
      rw [← hf_eq, hcomp φ]
    · rintro ⟨φ, rfl⟩
      exact ⟨_, ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ, rfl⟩, hcomp φ⟩
  rw [freeHamiltonianRn_def]
  convert hasCore_unitaryConj (configL2Equiv n) hfree_core using 1
  exact hmap_rn.symm

/-- Bounded multiplication operator `(V(X) ψ)(x) = V(x) ψ(x)` on `L²(ℝⁿ)` for an
almost-everywhere bounded measurable real potential `V : (Fin n → ℝ) → ℝ` (`main.tex:502`). -/
noncomputable def potentialMulOpRn (n : ℕ) (V : (Fin n → ℝ) → ℝ)
    (hVm : AEStronglyMeasurable V (volume : Measure (Fin n → ℝ)))
    (hVb : ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), |V x| ≤ C) :
    Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ)) := by
  let C : ℝ := hVb.choose
  have hC : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), |V x| ≤ C := hVb.choose_spec
  have hmem : ∀ ψ : Lp ℂ 2 (volume : Measure (Fin n → ℝ)),
      MemLp (fun x ↦ (V x : ℂ) * ψ x) 2 (volume : Measure (Fin n → ℝ)) := fun ψ ↦ by
    refine (Lp.memLp ψ).of_le_mul (c := C)
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hVm).mul
        (Lp.aestronglyMeasurable ψ)) ?_
    filter_upwards [hC] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let V_lin : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ)) :=
    { toFun := fun ψ ↦ (hmem ψ).toLp (fun x ↦ (V x : ℂ) * ψ x)
      map_add' := fun φ ψ ↦ by
        refine Lp.ext ?_
        filter_upwards [(hmem (φ + ψ)).coeFn_toLp, (hmem φ).coeFn_toLp, (hmem ψ).coeFn_toLp,
          Lp.coeFn_add φ ψ,
          Lp.coeFn_add ((hmem φ).toLp _) ((hmem ψ).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, mul_add, ← h2, ← h3, h5, Pi.add_apply]
      map_smul' := fun c ψ ↦ by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • ψ)).coeFn_toLp, (hmem ψ).coeFn_toLp,
          Lp.coeFn_smul c ψ, Lp.coeFn_smul c ((hmem ψ).toLp _)] with x h1 h2 h3 h4
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h4, Pi.smul_apply, smul_eq_mul,
          h2]
        ring }
  refine V_lin.mkContinuous C fun ψ ↦ Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hmem ψ).coeFn_toLp, hC] with x hx hVx
  change ‖((hmem ψ).toLp (fun x ↦ (V x : ℂ) * ψ x) : (Fin n → ℝ) → ℂ) x‖ ≤ C * ‖ψ x‖
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hVx (norm_nonneg _)

theorem potentialMulOpRn_apply_ae (n : ℕ) (V : (Fin n → ℝ) → ℝ)
    (hVm : AEStronglyMeasurable V (volume : Measure (Fin n → ℝ)))
    (hVb : ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), |V x| ≤ C)
    (ψ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    (potentialMulOpRn n V hVm hVb ψ : (Fin n → ℝ) → ℂ) =ᵐ[volume]
      fun x ↦ (V x : ℂ) * ψ x := by
  dsimp only [potentialMulOpRn, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Bounded real potential multiplication `potentialMulOpRn` is self-adjoint on `L²(ℝⁿ)`. -/
theorem isSelfAdjoint_potentialMulOpRn (n : ℕ) (V : (Fin n → ℝ) → ℝ)
    (hVm : AEStronglyMeasurable V (volume : Measure (Fin n → ℝ)))
    (hVb : ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), |V x| ≤ C) :
    IsSelfAdjoint (potentialMulOpRn n V hVm hVb) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [potentialMulOpRn_apply_ae n V hVm hVb φ,
    potentialMulOpRn_apply_ae n V hVm hVb ψ] with x hφ hψ
  change ⟪(potentialMulOpRn n V hVm hVb φ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) x,
      (ψ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) x⟫_ℂ =
    ⟪(φ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) x,
      (potentialMulOpRn n V hVm hVb ψ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) x⟫_ℂ
  rw [hφ, hψ, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The Schrödinger Hamiltonian `H = c (-Δ) + V_op` on `L²(ℝⁿ)` with kinetic coefficient
`c : ℝ` (`c = ħ / (2m) > 0`) and bounded potential operator `V_op` (`main.tex:502`). -/
noncomputable def schrodingerHamiltonianRn (n : ℕ) (c : ℝ)
    (V_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ)) :=
  (c : ℂ) • freeHamiltonianRn n +
    (V_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))).toPMap ⊤

theorem schrodingerHamiltonianRn_def (n : ℕ) (c : ℝ)
    (V_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    schrodingerHamiltonianRn n c V_op =
      (c : ℂ) • freeHamiltonianRn n +
        (V_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ[ℂ]
          Lp ℂ 2 (volume : Measure (Fin n → ℝ))).toPMap ⊤ :=
  rfl

/-- The Schrödinger Hamiltonian `H = c (-Δ) + V_op` on `L²(ℝⁿ)` is self-adjoint for any
`c > 0` and bounded self-adjoint potential `V_op` (`main.tex:502-506`). -/
theorem isSelfAdjoint_schrodingerHamiltonianRn (n : ℕ) {c : ℝ} (hc : 0 < c)
    {V_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))}
    (hV : IsSelfAdjoint V_op) :
    IsSelfAdjoint (schrodingerHamiltonianRn n c V_op) := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hkin : IsSelfAdjoint ((c : ℂ) • freeHamiltonianRn n) := by
    rw [LinearPMap.isSelfAdjoint_def, LinearPMap.adjoint_smul _ hc_ne,
      Complex.conj_ofReal, LinearPMap.isSelfAdjoint_def.mp (isSelfAdjoint_freeHamiltonianRn n)]
  rw [schrodingerHamiltonianRn_def, LinearPMap.add_toPMap_top_eq_vadd]
  exact LinearPMap.isSelfAdjoint_perturb_bounded hkin hV

/-- The Schwartz subspace `schwartzSubmodule n` is a core of the Schrödinger Hamiltonian
`H = c (-Δ) + V_op` on `L²(ℝⁿ)` for any `c > 0` and bounded self-adjoint potential `V_op`
(`main.tex:504-506`). -/
theorem hasCore_schrodingerHamiltonianRn_schwartz (n : ℕ) {c : ℝ} (hc : 0 < c)
    {V_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))}
    (hV : IsSelfAdjoint V_op) :
    (schrodingerHamiltonianRn n c V_op).HasCore (schwartzSubmodule n) := by
  set S := schwartzSubmodule n
  set H₀ := freeHamiltonianRn n
  have hcore₀ : H₀.HasCore S := hasCore_freeHamiltonianRn_schwartz n
  have hSA : IsSelfAdjoint (schrodingerHamiltonianRn n c V_op) :=
    isSelfAdjoint_schrodingerHamiltonianRn n hc hV
  have hS_dom : S ≤ (schrodingerHamiltonianRn n c V_op).domain := by
    rw [schrodingerHamiltonianRn_def, LinearPMap.add_domain, LinearPMap.smul_domain]
    exact le_inf hcore₀.le_domain (fun _ _ ↦ trivial)
  refine ⟨hS_dom, ?_⟩
  set T₀ : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ)) := H₀.domRestrict S
  have hT₀_ess : T₀.IsEssentiallySelfAdjoint := by
    refine ⟨?_, ?_, ?_⟩
    · rw [LinearPMap.domRestrict_domain, inf_of_le_left hcore₀.le_domain]
      exact dense_schwartzSubmodule n
    · exact (isSelfAdjoint_freeHamiltonianRn n).isClosed.isClosable.leIsClosable
        LinearPMap.domRestrict_le
    · rw [hcore₀.closure_eq]
      exact isSelfAdjoint_freeHamiltonianRn n
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hcT₀_sym : ((c : ℂ) • T₀).IsFormalAdjoint ((c : ℂ) • T₀) := by
    intro x y
    rw [LinearPMap.smul_apply, LinearPMap.smul_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    congr 1
    exact hT₀_ess.isFormalAdjoint x y
  have hcT₀_dense :
      Dense ((((c : ℂ) • T₀).domain :
        Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))) :
        Set (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))) := by
    simpa only [LinearPMap.smul_domain] using hT₀_ess.dense_domain
  have hcT₀_ess : ((c : ℂ) • T₀).IsEssentiallySelfAdjoint := by
    rw [LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hcT₀_dense hcT₀_sym,
      LinearPMap.adjoint_smul T₀ hc_ne, Complex.conj_ofReal, LinearPMap.isSelfAdjoint_def,
      LinearPMap.adjoint_smul T₀† hc_ne, Complex.conj_ofReal,
      LinearPMap.isSelfAdjoint_def.mp hT₀_ess.isSelfAdjoint_adjoint]
  have hsum_ess :
      (((c : ℂ) • T₀) + (V_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ[ℂ]
        Lp ℂ 2 (volume : Measure (Fin n → ℝ))).toPMap ⊤).IsEssentiallySelfAdjoint :=
    hcT₀_ess.add_bounded hV
  have hrestrict_eq : (schrodingerHamiltonianRn n c V_op).domRestrict S =
      ((c : ℂ) • T₀) + (V_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ[ℂ]
        Lp ℂ 2 (volume : Measure (Fin n → ℝ))).toPMap ⊤ := by
    refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
    · ext z
      simp only [LinearPMap.domRestrict_domain, schrodingerHamiltonianRn_def,
        LinearPMap.add_domain, LinearPMap.smul_domain, LinearMap.toPMap_domain,
        Submodule.mem_inf, Submodule.mem_top, and_true, T₀]
      tauto
    · have hxS : x ∈ S := by
        rw [LinearPMap.domRestrict_domain] at hx
        exact hx.1
      have hy0 : x ∈ T₀.domain := by
        rw [LinearPMap.add_domain, LinearPMap.smul_domain] at hy
        exact hy.1
      have hyS : x ∈ S := by
        rw [LinearPMap.domRestrict_domain] at hy0
        exact hy0.1
      have hxH : x ∈ (schrodingerHamiltonianRn n c V_op).domain := hS_dom hxS
      have h1 : ((schrodingerHamiltonianRn n c V_op).domRestrict S) ⟨x, hx⟩ =
          schrodingerHamiltonianRn n c V_op ⟨x, hxH⟩ :=
        LinearPMap.domRestrict_apply rfl
      have hsch : schrodingerHamiltonianRn n c V_op ⟨x, hxH⟩ =
          (c : ℂ) • H₀ ⟨x, hcore₀.le_domain hxS⟩ + V_op x := rfl
      have h2 : T₀ ⟨x, hy0⟩ = H₀ ⟨x, hcore₀.le_domain hyS⟩ :=
        LinearPMap.domRestrict_apply rfl
      rw [h1, hsch]
      symm
      calc
        (((c : ℂ) • T₀) + (V_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ[ℂ]
            Lp ℂ 2 (volume : Measure (Fin n → ℝ))).toPMap ⊤) ⟨x, hy⟩
          = (c : ℂ) • T₀ ⟨x, hy0⟩ + V_op x := rfl
        _ = (c : ℂ) • H₀ ⟨x, hcore₀.le_domain hyS⟩ + V_op x := by rw [h2]
        _ = (c : ℂ) • H₀ ⟨x, hcore₀.le_domain hxS⟩ + V_op x := rfl
  have hle : ((c : ℂ) • T₀) + (V_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))).toPMap ⊤ ≤ schrodingerHamiltonianRn n c V_op :=
    hrestrict_eq ▸ LinearPMap.domRestrict_le
  rw [hrestrict_eq]
  exact (hsum_ess.eq_closure_of_le_of_isSelfAdjoint hSA hle).symm

/-! ### Full `n`-dimensional hyperfinite models and Everett statistics (`main.tex:502-511`) -/

/-- **Existence of a faithful hyperfinite model for a particle in `ℝⁿ` (`main.tex:506`)**:
for any dimension `n : ℕ`, coordinate `j : Fin n`, and self-adjoint Hamiltonian `H_op` on `L²(ℝⁿ)`
sharing a common dense core `M` with `X_j`, there exist a countably incomplete ultrafilter `U₀`
and an adapted hyperfinite-dimensional subspace `H_hyp` of `*L²(ℝⁿ)` yielding a faithful model of
`(L²(ℝⁿ), X_j, H_op)`. -/
theorem exists_particle_faithful_model_nd
    (n : ℕ) (j : Fin n)
    {M : Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    (hM_dense : Dense (M : Set (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))))
    {H_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))}
    (hH : IsSelfAdjoint H_op)
    (hcoreX : (positionObservable n j).HasCore M)
    (hcoreH : H_op.HasCore M) :
    ∃ (J : Type) (U₀ : Ultrafilter J) (hU₀ : U₀.toFilter.IsCountablyIncomplete)
      (H_hyp : HyperfiniteSubspace U₀ (Lp ℂ 2 (volume : Measure (Fin n → ℝ))))
      (hadapt : H_hyp.IsAdaptedTo M),
      IsFaithfulModel hU₀
        (H_hyp.naturalExtensionOp hadapt
          (isSelfAdjoint_positionObservable n j).isFormalAdjoint hcoreX.le_domain)
        (H_hyp.naturalExtensionOp hadapt hH.isFormalAdjoint hcoreH.le_domain)
        (isSelfAdjoint_positionObservable n j) hH := by
  have hnt : Nontrivial (Lp ℂ 2 (volume : Measure (Fin n → ℝ))) := by
    obtain ⟨x, y, hxy⟩ := MeasureTheory.nontrivial_lp_two_volume (EuclideanSpace ℝ (Fin n))
    exact ⟨⟨configL2Equiv n x, configL2Equiv n y, (configL2Equiv n).injective.ne hxy⟩⟩
  have hinf : Infinite M := infinite_of_dense_submodule hM_dense
  let U₀ : Ultrafilter (Finset M) := Ultrafilter.directedUltrafilter M
  have hU₀ : U₀.toFilter.IsCountablyIncomplete := isCountablyIncomplete_directedUltrafilter M
  let H_hyp : HyperfiniteSubspace U₀ (Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :=
    { stage := fun F ↦ Submodule.span ℂ
        ((Subtype.val : M → Lp ℂ 2 (volume : Measure (Fin n → ℝ))) '' (F : Set M))
      eventually_finiteDimensional := Eventually.of_forall fun F ↦
        FiniteDimensional.span_of_finite ℂ ((F.finite_toSet).image _) }
  have hadapt : H_hyp.IsAdaptedTo M := by
    refine ⟨fun φ hφ ↦ ?_, Eventually.of_forall fun F ↦ ?_⟩
    · have hev : ∀ᶠ F : Finset M in U₀.toFilter, (⟨φ, hφ⟩ : M) ∈ F :=
        Ultrafilter.eventually_mem_directedUltrafilter (⟨φ, hφ⟩ : M)
      exact hev.mono fun F hF ↦ Submodule.subset_span ⟨⟨φ, hφ⟩, hF, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨ψ, _, rfl⟩
      exact ψ.2
  exact ⟨Finset M, U₀, hU₀, H_hyp, hadapt,
    isFaithfulModel_of_common_core (hM_dense := hM_dense) hU₀ hadapt
      (isSelfAdjoint_positionObservable n j) hH hcoreX hcoreH⟩

/-- **Infinite-precision approximate position eigenvalues in `ℝⁿ` (`main.tex:506`)**: for any
hyperfinite-dimensional subspace `H_hyp` adapted to a core `M` of `X_j`, every real position
`λ ∈ ℝ` is infinitely close to an internal eigenvalue `λ'` of `(X_j)_{H_hyp}`. -/
theorem particle_position_internalEigenvalue_dense_nd
    (n : ℕ) (j : Fin n)
    {I : Type*} {U : Ultrafilter I}
    {H_hyp : HyperfiniteSubspace U (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    {M : Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    (hadapt : H_hyp.IsAdaptedTo M)
    (hcoreX : (positionObservable n j).HasCore M)
    (lam : ℝ) :
    ∃ lam' : Germ U.toFilter ℝ,
      H_hyp.IsInternalEigenvalue (positionObservable n j) lam' ∧
      U.InfinitesimallyClose lam' (lam : Germ U.toFilter ℝ) := by
  have hspec : (lam : ℂ) ∈ (positionObservable n j).spectrum := by
    rw [spectrum_positionObservable n j]
    exact ⟨lam, mem_univ lam, rfl⟩
  exact H_hyp.exists_internalEigenvalue_infinitesimallyClose
    hadapt (isSelfAdjoint_positionObservable n j) hcoreX hspec

/-- **Orthogonality of residual `X_j v - λ v` to stage `V` (`main.tex:506`)**: if `v ∈ V` is an
eigenvector of `stageNaturalExt (positionObservable n j) V` with eigenvalue `lam`, then
`X_j v - lam • v` is orthogonal to every vector `w ∈ V`. -/
theorem particle_eigenvector_sub_orthogonal_nd
    (n : ℕ) (j : Fin n)
    {V : Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    (hfd : FiniteDimensional ℂ V)
    (hV : V ≤ (positionObservable n j).domain)
    {v : V} {lam : ℝ}
    (heig : stageNaturalExt (positionObservable n j) V v = (lam : ℂ) • v)
    (w : V) :
    ⟪(w : Lp ℂ 2 (volume : Measure (Fin n → ℝ))),
      positionObservable n j ⟨v, hV v.2⟩ -
        (lam : ℂ) • (v : Lp ℂ 2 (volume : Measure (Fin n → ℝ)))⟫_ℂ = 0 := by
  have : FiniteDimensional ℂ V := hfd
  have hproj : V.orthogonalProjectionOnto (positionObservable n j ⟨v, hV v.2⟩) =
      (lam : ℂ) • v := by
    rwa [stageNaturalExt_apply hfd hV v] at heig
  rw [inner_sub_right,
    ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w
      (positionObservable n j ⟨v, hV v.2⟩),
    Submodule.coe_inner, hproj, Submodule.coe_smul, sub_self]

/-- **Quantum dynamics of a particle in `ℝⁿ` (`main.tex:508-509`)**: for any standard initial
state `φ : L²(ℝⁿ)` and standard time `t ∈ ℝ`, the internal unitary time evolution
`V_t φ = e^{-it H_{H_hyp}} φ` is infinitesimally close to the standard Schrödinger unitary
evolution `U_t φ`. -/
theorem particle_unitary_evolution_close_nd
    (n : ℕ)
    {I : Type*} {U : Ultrafilter I}
    {H_hyp : HyperfiniteSubspace U (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    {M : Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    (hM_dense : Dense (M : Set (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))))
    (hadapt : H_hyp.IsAdaptedTo M)
    {H_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))}
    (hH : IsSelfAdjoint H_op) (hcoreH : H_op.HasCore M)
    (φ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) (t : ℝ) :
    U.InfinitesimallyClose
      ((H_hyp.naturalExtensionOp hadapt hH.isFormalAdjoint hcoreH.le_domain).internalUnitary t
        (φ : Germ U.toFilter (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))))
      ((TauCeti.ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) φ :
        Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
          Germ U.toFilter (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))) :=
  (H_hyp.naturalExtensionOp hadapt hH.isFormalAdjoint
    hcoreH.le_domain).internalUnitary_infinitesimallyClose
    hH (H_hyp.naturalExtension_isHullExtensionOf hM_dense hadapt hH hcoreH) φ t

private lemma stdPart_eq_of_infinitesimallyClose
    {I : Type*} {U : Ultrafilter I}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {H_hyp : HyperfiniteSubspace U H} {x : Germ U.toFilter H}
    (hx : IsNearstandard H_hyp x) {ψ : H}
    (hclose : U.InfinitesimallyClose x (ψ : Germ U.toFilter H)) :
    stdPart H_hyp hx = ψ := by
  have h1 := stdPart_infinitesimallyClose hx
  rw [U.infinitesimallyClose_iff] at h1 hclose
  obtain ⟨g₁, hg₁, hg₁'⟩ := h1
  obtain ⟨g₂, hg₂, hg₂'⟩ := hclose
  have heq₁ : g₁ = stdPart H_hyp hx := U.eq_of_mem_monadSet hg₁' (U.const_mem_monadSet _)
  have heq₂ : g₂ = ψ := U.eq_of_mem_monadSet hg₂' (U.const_mem_monadSet _)
  rw [heq₁] at hg₁
  rw [heq₂] at hg₂
  exact U.eq_of_mem_monadSet hg₁ hg₂

/-- **Nearstandardness of evolved particle states (`main.tex:509-511`)**: for any standard initial
state `φ : L²(ℝⁿ)` and standard time `t : ℝ`, the internally evolved state `V_t φ` is
nearstandard in `H_hyp` with standard part `st(V_t φ) = U_t φ`. -/
theorem particle_evolved_state_isNearstandard_nd
    (n : ℕ)
    {I : Type*} {U : Ultrafilter I}
    {H_hyp : HyperfiniteSubspace U (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    {M : Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    (hM_dense : Dense (M : Set (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))))
    (hadapt : H_hyp.IsAdaptedTo M)
    {H_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))}
    (hH : IsSelfAdjoint H_op) (hcoreH : H_op.HasCore M)
    (φ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) (t : ℝ) :
    ∃ hx : IsNearstandard H_hyp
        ((H_hyp.naturalExtensionOp hadapt hH.isFormalAdjoint
          hcoreH.le_domain).internalUnitary t
          (φ : Germ U.toFilter (Lp ℂ 2 (volume : Measure (Fin n → ℝ))))),
      stdPart H_hyp hx =
        TauCeti.ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) φ := by
  have hclose := particle_unitary_evolution_close_nd n hM_dense hadapt hH hcoreH φ t
  refine ⟨⟨(H_hyp.naturalExtensionOp hadapt hH.isFormalAdjoint
    hcoreH.le_domain).internalUnitary_internalMem t _, _, hclose⟩, ?_⟩
  exact stdPart_eq_of_infinitesimallyClose _ hclose

/-- **Finite-eigenvalue Loeb measure concentration (`main.tex:511`)**: for any unit initial state
`φ : L²(ℝⁿ)` (`‖φ‖ = 1`) and standard time `t : ℝ`, the Loeb spectral measure of `fin(*ℝ)` for
`(X_j)_{H_hyp}` in the evolved state `V_t φ` equals `1`. -/
theorem particle_evolved_loebSpectralMeasure_finHyperreal_eq_one_nd
    (n : ℕ) (j : Fin n)
    {I : Type*} {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    {M : Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    (hM_dense : Dense (M : Set (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))))
    (hadapt : H_hyp.IsAdaptedTo M)
    {H_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))}
    (hH : IsSelfAdjoint H_op)
    (hcoreX : (positionObservable n j).HasCore M)
    (hcoreH : H_op.HasCore M)
    {φ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))} (hunit : ‖φ‖ = 1) (t : ℝ)
    (hx : IsNearstandard H_hyp
      ((H_hyp.naturalExtensionOp hadapt hH.isFormalAdjoint
        hcoreH.le_domain).internalUnitary t
        (φ : Germ U.toFilter (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))))) :
    loebSpectralMeasure hU
      (H_hyp.naturalExtensionOp hadapt
        (isSelfAdjoint_positionObservable n j).isFormalAdjoint hcoreX.le_domain)
      ⟨_, hx.1, hx.isFiniteNorm⟩ (FinHyperreal U) = 1 := by
  have hFaith := isFaithfulModel_of_common_core (hM_dense := hM_dense) hU hadapt
    (isSelfAdjoint_positionObservable n j) hH hcoreX hcoreH
  rw [← stdPartPreimage_univ U, hFaith.loeb_spectral_eq hx MeasurableSet.univ]
  have hst : stdPart H_hyp hx =
      TauCeti.ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) φ :=
    stdPart_eq_of_infinitesimallyClose hx
      (particle_unitary_evolution_close_nd n hM_dense hadapt hH hcoreH φ t)
  have hnorm : ‖stdPart H_hyp hx‖ = 1 := by
    rw [hst, (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _).norm_map, hunit]
  set P := (positionObservable n j).realSpectralPVM (isSelfAdjoint_positionObservable n j)
  set ψ := stdPart H_hyp hx
  have hreal : (P.diag ψ).real Set.univ = 1 := by
    rw [P.diag_real_univ ψ, hnorm, one_pow]
  rw [MeasureTheory.measureReal_def] at hreal
  have hne : P.diag ψ Set.univ ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  have := congrArg ENNReal.ofReal hreal
  simpa [ENNReal.ofReal_toReal hne] using this

/-- **Everett position statistics for a particle in `ℝⁿ` (`main.tex:511`)**: if `X_j` and `H_op`
share a common dense core `M` and `H_hyp` is adapted to `M`, then for any nearstandard state
`φ ∈ ns(H_hyp)` with `‖st(φ)‖ = 1` and any sufficiently large hypernatural `K ≥ K₀`, for
`ζ_L^{K, φ}`-almost every trajectory `y` and every Borel set `F ⊆ ℝ`, the Loeb counting relative
frequency of `j`-th coordinate outcomes infinitely close to `F` equals the standard Born
probability `μ^{X_j, st(φ)}(F)`. -/
theorem particle_position_continuous_spectrum_everett_nd
    (n : ℕ) (j : Fin n)
    {I : Type*} {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    {M : Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    (hM_dense : Dense (M : Set (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))))
    (hadapt : H_hyp.IsAdaptedTo M)
    {H_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))}
    (hH : IsSelfAdjoint H_op)
    (hcoreX : (positionObservable n j).HasCore M)
    (hcoreH : H_op.HasCore M)
    {φ : Germ U.toFilter (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    (hx : IsNearstandard H_hyp φ)
    (hunit : ‖stdPart H_hyp hx‖ = 1)
    {K : I → ℕ} (hK : ∀ᶠ i in U.toFilter, everettUniformThreshold U hU H_hyp i ≤ K i) :
    ∀ᵐ y ∂(zetaLoebMeasure U hU
      (H_hyp.naturalExtensionOp hadapt
        (isSelfAdjoint_positionObservable n j).isFormalAdjoint hcoreX.le_domain) hx K),
      ∀ {F : Set ℝ}, MeasurableSet F →
        etaLoebMeasure U hU K
          (everettHitSet
            (H_hyp.naturalExtensionOp hadapt
              (isSelfAdjoint_positionObservable n j).isFormalAdjoint hcoreX.le_domain) F K y) =
          ((positionObservable n j).realSpectralPVM
            (isSelfAdjoint_positionObservable n j)).diag (stdPart H_hyp hx) F :=
  everett_continuous_spectrum_relative_frequency hU
    (isFaithfulModel_of_common_core (hM_dense := hM_dense) hU hadapt
      (isSelfAdjoint_positionObservable n j) hH hcoreX hcoreH)
    hx hunit hK

/-- **Everett position statistics for an evolved particle state `V_t φ` (`main.tex:509-511`)**:
for any unit initial state `φ : L²(ℝⁿ)` (`‖φ‖ = 1`), standard time `t : ℝ`, and sufficiently
large hypernatural `K ≥ K₀`, the Loeb counting relative frequency along `ζ_L^{K, V_t φ}`-almost
every trajectory `y` equals the standard Born probability `μ^{X_j, U_t φ}(F)`. -/
theorem particle_evolved_position_continuous_spectrum_everett_nd
    (n : ℕ) (j : Fin n)
    {I : Type*} {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    {M : Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))}
    (hM_dense : Dense (M : Set (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))))
    (hadapt : H_hyp.IsAdaptedTo M)
    {H_op : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))}
    (hH : IsSelfAdjoint H_op)
    (hcoreX : (positionObservable n j).HasCore M)
    (hcoreH : H_op.HasCore M)
    {φ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))} (hunit : ‖φ‖ = 1) (t : ℝ)
    (hx : IsNearstandard H_hyp
      ((H_hyp.naturalExtensionOp hadapt hH.isFormalAdjoint
        hcoreH.le_domain).internalUnitary t
        (φ : Germ U.toFilter (Lp ℂ 2 (volume : Measure (Fin n → ℝ))))))
    {K : I → ℕ} (hK : ∀ᶠ i in U.toFilter, everettUniformThreshold U hU H_hyp i ≤ K i) :
    ∀ᵐ y ∂(zetaLoebMeasure U hU
      (H_hyp.naturalExtensionOp hadapt
        (isSelfAdjoint_positionObservable n j).isFormalAdjoint hcoreX.le_domain) hx K),
      ∀ {F : Set ℝ}, MeasurableSet F →
        etaLoebMeasure U hU K
          (everettHitSet
            (H_hyp.naturalExtensionOp hadapt
              (isSelfAdjoint_positionObservable n j).isFormalAdjoint hcoreX.le_domain) F K y) =
          ((positionObservable n j).realSpectralPVM
            (isSelfAdjoint_positionObservable n j)).diag
            (TauCeti.ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) φ) F := by
  have hst : stdPart H_hyp hx =
      TauCeti.ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) φ :=
    stdPart_eq_of_infinitesimallyClose hx
      (particle_unitary_evolution_close_nd n hM_dense hadapt hH hcoreH φ t)
  have hnorm : ‖stdPart H_hyp hx‖ = 1 := by
    rw [hst, (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _).norm_map, hunit]
  simpa only [hst] using particle_position_continuous_spectrum_everett_nd n j hU hM_dense hadapt
    hH hcoreX hcoreH hx hnorm hK

/-! ### Unconditional non-degenerate witnesses (`main.tex:502-511`) -/

/-- **Unconditional faithful-model witness for a particle in `ℝⁿ`**: for every `n : ℕ` and
coordinate `j : Fin n`, `X_j` and `H_0 = -Δ` share the common dense Schwartz core
`schwartzSubmodule n` and admit a faithful model on `L²(ℝⁿ)`. -/
theorem particle_faithful_model_witness (n : ℕ) (j : Fin n) :
    ∃ (J : Type) (U₀ : Ultrafilter J) (hU₀ : U₀.toFilter.IsCountablyIncomplete)
      (H_hyp : HyperfiniteSubspace U₀ (Lp ℂ 2 (volume : Measure (Fin n → ℝ))))
      (hadapt : H_hyp.IsAdaptedTo (schwartzSubmodule n)),
      IsFaithfulModel hU₀
        (H_hyp.naturalExtensionOp hadapt
          (isSelfAdjoint_positionObservable n j).isFormalAdjoint
          (hasCore_positionObservable_schwartz n j).le_domain)
        (H_hyp.naturalExtensionOp hadapt
          (isSelfAdjoint_freeHamiltonianRn n).isFormalAdjoint
          (hasCore_freeHamiltonianRn_schwartz n).le_domain)
        (isSelfAdjoint_positionObservable n j)
        (isSelfAdjoint_freeHamiltonianRn n) :=
  exists_particle_faithful_model_nd n j (dense_schwartzSubmodule n)
    (isSelfAdjoint_freeHamiltonianRn n)
    (hasCore_positionObservable_schwartz n j)
    (hasCore_freeHamiltonianRn_schwartz n)

/-- **Unconditional faithful-model witness with a bounded Gaussian potential**: for every
`n : ℕ` and `j : Fin n`, `X_j` and the Schrödinger Hamiltonian
`H = (1 / 2) (-Δ) + exp(-‖X‖²)` share the common dense Schwartz core
`schwartzSubmodule n` and admit a faithful model on `L²(ℝⁿ)`. -/
theorem schrodinger_faithful_model_witness (n : ℕ) (j : Fin n) :
    let V : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp (-∑ i : Fin n, x i ^ 2)
    have hVm : AEStronglyMeasurable V (volume : Measure (Fin n → ℝ)) := by fun_prop
    have hVb : ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), |V x| ≤ C :=
      ⟨1, Eventually.of_forall fun x ↦ by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))⟩
    ∃ (J : Type) (U₀ : Ultrafilter J) (hU₀ : U₀.toFilter.IsCountablyIncomplete)
      (H_hyp : HyperfiniteSubspace U₀ (Lp ℂ 2 (volume : Measure (Fin n → ℝ))))
      (hadapt : H_hyp.IsAdaptedTo (schwartzSubmodule n)),
      IsFaithfulModel hU₀
        (H_hyp.naturalExtensionOp hadapt
          (isSelfAdjoint_positionObservable n j).isFormalAdjoint
          (hasCore_positionObservable_schwartz n j).le_domain)
        (H_hyp.naturalExtensionOp hadapt
          (isSelfAdjoint_schrodingerHamiltonianRn n (c := 1 / 2) (by norm_num)
            (isSelfAdjoint_potentialMulOpRn n V hVm hVb)).isFormalAdjoint
          (hasCore_schrodingerHamiltonianRn_schwartz n (c := 1 / 2) (by norm_num)
            (isSelfAdjoint_potentialMulOpRn n V hVm hVb)).le_domain)
        (isSelfAdjoint_positionObservable n j)
        (isSelfAdjoint_schrodingerHamiltonianRn n (c := 1 / 2) (by norm_num)
          (isSelfAdjoint_potentialMulOpRn n V hVm hVb)) := by
  intro V hVm hVb
  exact exists_particle_faithful_model_nd n j (dense_schwartzSubmodule n)
    (isSelfAdjoint_schrodingerHamiltonianRn n (c := 1 / 2) (by norm_num)
      (isSelfAdjoint_potentialMulOpRn n V hVm hVb))
    (hasCore_positionObservable_schwartz n j)
    (hasCore_schrodingerHamiltonianRn_schwartz n (c := 1 / 2) (by norm_num)
      (isSelfAdjoint_potentialMulOpRn n V hVm hVb))

private lemma exists_unit_schwartz_state (n : ℕ) :
    ∃ ψ : Lp ℂ 2 (volume : Measure (Fin n → ℝ)),
      ψ ∈ schwartzSubmodule n ∧ ‖ψ‖ = 1 := by
  let g₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := 1) (by norm_num)
  let ψ₀ : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) :=
    configL2Equiv n (g₀.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
  have hg₀_ne : g₀.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≠ 0 := by
    intro h0
    have hcoe0 : (g₀.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 :=
      h0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
    have hae : (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℂ)) =ᵐ[volume] g₀ := by
      filter_upwards [hcoe0.symm,
        g₀.coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))] with x h1 h2
      exact h1.trans h2
    have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) Set.univ :=
      isOpen_univ.measure_pos volume Set.univ_nonempty
    have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n)))
        {x : EuclideanSpace ℝ (Fin n) | (0 : ℂ) ≠ g₀ x} = 0 := ae_iff.mp hae
    have huniv : {x : EuclideanSpace ℝ (Fin n) | (0 : ℂ) ≠ g₀ x} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ne_eq]
      rw [SchwartzMap.gaussian_apply]
      intro h
      exact Complex.exp_ne_zero _ h.symm
    rw [huniv] at hnull
    exact hpos.ne' hnull
  have hψ₀_ne : ψ₀ ≠ 0 := by
    intro h0
    apply hg₀_ne
    exact (configL2Equiv n).injective (h0.trans (configL2Equiv n).map_zero.symm)
  have hψ₀_mem : ψ₀ ∈ schwartzSubmodule n := by
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
    let φ : 𝓢(Fin n → ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm g₀
    refine ⟨φ, Lp.ext ?_⟩
    filter_upwards [φ.coeFn_toLp 2 (volume : Measure (Fin n → ℝ)),
      coeFn_configL2Equiv_ae n (g₀.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.ae_eq_comp
        (g₀.coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))] with x h1 h2 h3
    have hφ_eq : φ x = g₀ (WithLp.toLp 2 x) := by
      rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
      rfl
    exact h1.trans ((hφ_eq.trans h3.symm).trans h2.symm)
  let ψ : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) := (‖ψ₀‖⁻¹ : ℂ) • ψ₀
  refine ⟨ψ, (schwartzSubmodule n).smul_mem _ hψ₀_mem, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ₀_ne)]

/-- **Unconditional continuous-spectrum Everett witness (`main.tex:511`)**: for every `n : ℕ`
and `j : Fin n`, there exist a faithful model `(U₀, H_hyp)` of `(L²(ℝⁿ), X_j, -Δ)` and a
concrete unit Schwartz state `ψ ∈ 𝓢(ℝⁿ, ℂ)` (`‖ψ‖ = 1`) whose internal trajectory relative
frequencies match the standard Born distribution `μ^{X_j, ψ}(F)` for every Borel set `F ⊆ ℝ`. -/
theorem everett_continuous_spectrum_witness (n : ℕ) (j : Fin n) :
    ∃ (J : Type) (U₀ : Ultrafilter J) (hU₀ : U₀.toFilter.IsCountablyIncomplete)
      (H_hyp : HyperfiniteSubspace U₀ (Lp ℂ 2 (volume : Measure (Fin n → ℝ))))
      (hadapt : H_hyp.IsAdaptedTo (schwartzSubmodule n))
      (ψ : Lp ℂ 2 (volume : Measure (Fin n → ℝ)))
      (hx : IsNearstandard H_hyp
        (ψ : Germ U₀.toFilter (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))))
      (K : J → ℕ),
      ψ ∈ schwartzSubmodule n ∧
      ‖ψ‖ = 1 ∧
      stdPart H_hyp hx = ψ ∧
      ∀ᵐ y ∂(zetaLoebMeasure U₀ hU₀
        (H_hyp.naturalExtensionOp hadapt
          (isSelfAdjoint_positionObservable n j).isFormalAdjoint
          (hasCore_positionObservable_schwartz n j).le_domain) hx K),
        ∀ {F : Set ℝ}, MeasurableSet F →
          etaLoebMeasure U₀ hU₀ K
            (everettHitSet
              (H_hyp.naturalExtensionOp hadapt
                (isSelfAdjoint_positionObservable n j).isFormalAdjoint
                (hasCore_positionObservable_schwartz n j).le_domain) F K y) =
            ((positionObservable n j).realSpectralPVM
              (isSelfAdjoint_positionObservable n j)).diag ψ F := by
  obtain ⟨J, U₀, hU₀, H_hyp, hadapt, hFaith⟩ := particle_faithful_model_witness n j
  obtain ⟨ψ, hψ_mem, hψ_norm⟩ := exists_unit_schwartz_state n
  have hmem : H_hyp.InternalMem
      (ψ : Germ U₀.toFilter (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))) :=
    hadapt.1 ψ hψ_mem
  have hclose : U₀.InfinitesimallyClose
      (ψ : Germ U₀.toFilter (Lp ℂ 2 (volume : Measure (Fin n → ℝ))))
      (ψ : Germ U₀.toFilter (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))) :=
    U₀.infinitesimallyClose_iff.mpr ⟨ψ, U₀.const_mem_monadSet ψ, U₀.const_mem_monadSet ψ⟩
  let hx : IsNearstandard H_hyp
      (ψ : Germ U₀.toFilter (Lp ℂ 2 (volume : Measure (Fin n → ℝ)))) := ⟨hmem, ψ, hclose⟩
  have hst : stdPart H_hyp hx = ψ := stdPart_eq_of_infinitesimallyClose hx hclose
  have hunit : ‖stdPart H_hyp hx‖ = 1 := by rw [hst, hψ_norm]
  let K : J → ℕ := everettUniformThreshold U₀ hU₀ H_hyp
  refine ⟨J, U₀, hU₀, H_hyp, hadapt, ψ, hx, K, hψ_mem, hψ_norm, hst, ?_⟩
  have hev := everett_continuous_spectrum_relative_frequency hU₀ hFaith hx hunit
    (Eventually.of_forall fun _ ↦ le_rfl)
  simpa only [hst] using hev

/-- **Unconditional time-evolved Everett witness (`main.tex:509-511`)**: for every `n : ℕ`,
`j : Fin n`, and standard time `t : ℝ`, evolving the unit Schwartz Gaussian `ψ` by the
internal unitary dynamics `V_t = e^{-it H_{H_hyp}}` yields a nearstandard state whose Loeb
relative frequencies match `μ^{X_j, U_t ψ}(F)` for every Borel set `F ⊆ ℝ`. -/
theorem everett_evolved_continuous_spectrum_witness (n : ℕ) (j : Fin n) (t : ℝ) :
    ∃ (J : Type) (U₀ : Ultrafilter J) (hU₀ : U₀.toFilter.IsCountablyIncomplete)
      (H_hyp : HyperfiniteSubspace U₀ (Lp ℂ 2 (volume : Measure (Fin n → ℝ))))
      (hadapt : H_hyp.IsAdaptedTo (schwartzSubmodule n))
      (ψ : Lp ℂ 2 (volume : Measure (Fin n → ℝ)))
      (hx : IsNearstandard H_hyp
        ((H_hyp.naturalExtensionOp hadapt
          (isSelfAdjoint_freeHamiltonianRn n).isFormalAdjoint
          (hasCore_freeHamiltonianRn_schwartz n).le_domain).internalUnitary t
          (ψ : Germ U₀.toFilter (Lp ℂ 2 (volume : Measure (Fin n → ℝ))))))
      (K : J → ℕ),
      ψ ∈ schwartzSubmodule n ∧
      ‖ψ‖ = 1 ∧
      stdPart H_hyp hx =
        TauCeti.ProjValMeasure.pvmUnitaryGroup
          ((freeHamiltonianRn n).realSpectralPVM (isSelfAdjoint_freeHamiltonianRn n)) (-t) ψ ∧
      ∀ᵐ y ∂(zetaLoebMeasure U₀ hU₀
        (H_hyp.naturalExtensionOp hadapt
          (isSelfAdjoint_positionObservable n j).isFormalAdjoint
          (hasCore_positionObservable_schwartz n j).le_domain) hx K),
        ∀ {F : Set ℝ}, MeasurableSet F →
          etaLoebMeasure U₀ hU₀ K
            (everettHitSet
              (H_hyp.naturalExtensionOp hadapt
                (isSelfAdjoint_positionObservable n j).isFormalAdjoint
                (hasCore_positionObservable_schwartz n j).le_domain) F K y) =
            ((positionObservable n j).realSpectralPVM
              (isSelfAdjoint_positionObservable n j)).diag
              (TauCeti.ProjValMeasure.pvmUnitaryGroup
                ((freeHamiltonianRn n).realSpectralPVM (isSelfAdjoint_freeHamiltonianRn n))
                (-t) ψ) F := by
  obtain ⟨J, U₀, hU₀, H_hyp, hadapt, _⟩ := particle_faithful_model_witness n j
  obtain ⟨ψ, hψ_mem, hψ_norm⟩ := exists_unit_schwartz_state n
  obtain ⟨hx, hst⟩ := particle_evolved_state_isNearstandard_nd n (dense_schwartzSubmodule n)
    hadapt (isSelfAdjoint_freeHamiltonianRn n) (hasCore_freeHamiltonianRn_schwartz n) ψ t
  let K : J → ℕ := everettUniformThreshold U₀ hU₀ H_hyp
  refine ⟨J, U₀, hU₀, H_hyp, hadapt, ψ, hx, K, hψ_mem, hψ_norm, hst, ?_⟩
  exact particle_evolved_position_continuous_spectrum_everett_nd n j hU₀
    (dense_schwartzSubmodule n) hadapt (isSelfAdjoint_freeHamiltonianRn n)
    (hasCore_positionObservable_schwartz n j) (hasCore_freeHamiltonianRn_schwartz n)
    hψ_norm t hx (Eventually.of_forall fun _ ↦ le_rfl)

end ParticleExampleND

end Papers.arxiv_2106_04544
