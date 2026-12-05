module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Hassler and Mehdi Hosseinkouchack,
   "New Proofs of the Basel Problem using Stochastic Processes", arXiv:2103.13249 (v1),
   https://arxiv.org/abs/2103.13249. Original paper copyright (c) 2021 Uwe Hassler and
   Mehdi Hosseinkouchack, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md.
-/

public import Papers.arxiv_2103_13249.FredholmCompleteness
public import Papers.arxiv_2103_13249.HistoricalSeries

/-!
# Stochastic-Process Karhunen–Loève Proofs of the Basel Problem

Formalization of the concrete Karhunen–Loève expansions and four stochastic-process proofs of
Euler's Basel identity `riemannZeta 2 = (π : ℂ) ^ 2 / 6` in Uwe Hassler and Mehdi
Hosseinkouchack, *New Proofs of the Basel Problem using Stochastic Processes*
(`arXiv:2103.13249v1`, `Basel13.tex`, Section 4, lines 185–195, and Section 5, lines 199–200).

All four proofs derive `riemannZeta 2 = (π : ℂ) ^ 2 / 6` from first principles without importing
any pre-existing evaluation of `ζ(2)`.

## Main declarations

* **Concrete Karhunen–Loève and variance expansions**:
  `Papers.arxiv_2103_13249.hasLaw_klCoord_unitWiener`,
  `Papers.arxiv_2103_13249.iIndepFun_klCoord_unitWiener`,
  `Papers.arxiv_2103_13249.hasSum_karhunenLoeve_unitWiener`,
  `Papers.arxiv_2103_13249.tendstoUniformly_karhunenLoeve_unitWiener`,
  `Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve_unitWiener`,
  `Papers.arxiv_2103_13249.hasSum_karhunenLoeve_var_unitWiener`,
  `Papers.arxiv_2103_13249.tendstoUniformly_karhunenLoeve_var_unitWiener` (and the analogous
  suites for `unitDemeanedWiener`, `unitDetrendedWiener`, and `unitBrownianBridge`).
* **Four stochastic-process proofs of the Basel problem**:
  `Papers.arxiv_2103_13249.hasSum_wiener_sin_sq`,
  `Papers.arxiv_2103_13249.hasSum_one_div_odd_sq_wienerKL`,
  `Papers.arxiv_2103_13249.hasSum_basel_wienerKL`,
  `Papers.arxiv_2103_13249.riemannZeta_two_wienerKL`,
  `Papers.arxiv_2103_13249.hasSum_demeanedWiener_one`,
  `Papers.arxiv_2103_13249.hasSum_basel_demeanedWienerKL`,
  `Papers.arxiv_2103_13249.riemannZeta_two_demeanedWienerKL`,
  `Papers.arxiv_2103_13249.hasSum_detrendedWiener_half`,
  `Papers.arxiv_2103_13249.hasSum_basel_detrendedWienerKL`,
  `Papers.arxiv_2103_13249.riemannZeta_two_detrendedWienerKL`,
  `Papers.arxiv_2103_13249.hasSum_brownianBridge_sin_sq`,
  `Papers.arxiv_2103_13249.hasSum_one_div_odd_sq_brownianBridgeKL`,
  `Papers.arxiv_2103_13249.hasSum_basel_brownianBridgeKL`,
  `Papers.arxiv_2103_13249.riemannZeta_two_brownianBridgeKL`.

## Source correspondence

* Section 4 concrete Karhunen–Loève and Itô–Nisio uniform expansions (`Basel13.tex`, lines 123–126
  and 137–139):
  `Papers.arxiv_2103_13249.hasSum_karhunenLoeve_unitWiener`,
  `Papers.arxiv_2103_13249.tendstoUniformly_karhunenLoeve_unitWiener`,
  `Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve_unitWiener`,
  `Papers.arxiv_2103_13249.hasSum_karhunenLoeve_unitDemeanedWiener`,
  `Papers.arxiv_2103_13249.tendstoUniformly_karhunenLoeve_unitDemeanedWiener`,
  `Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve_unitDemeanedWiener`,
  `Papers.arxiv_2103_13249.hasSum_karhunenLoeve_unitDetrendedWiener`,
  `Papers.arxiv_2103_13249.tendstoUniformly_karhunenLoeve_unitDetrendedWiener`,
  `Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve_unitDetrendedWiener`.
* Section 4 Proofs 1–3 (`Basel13.tex`, lines 185–195):
  `Papers.arxiv_2103_13249.hasSum_wiener_sin_sq`,
  `Papers.arxiv_2103_13249.riemannZeta_two_wienerKL`,
  `Papers.arxiv_2103_13249.hasSum_demeanedWiener_one`,
  `Papers.arxiv_2103_13249.riemannZeta_two_demeanedWienerKL`,
  `Papers.arxiv_2103_13249.hasSum_detrendedWiener_half`,
  `Papers.arxiv_2103_13249.riemannZeta_two_detrendedWienerKL`.
* Section 5 (`Basel13.tex`, lines 199–200):
  `Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve_unitBrownianBridge`,
  `Papers.arxiv_2103_13249.hasSum_brownianBridge_sin_sq`,
  `Papers.arxiv_2103_13249.riemannZeta_two_brownianBridgeKL`.

## Formalization notes

None (see `Papers.arxiv_2103_13249.FredholmCompleteness` for the `j = 2` typographical note on
`f_j^τ` in `Basel13.tex`, lines 174–177).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real InnerProductSpace NNReal

namespace Papers.arxiv_2103_13249

/-! ### Section 4: Concrete Karhunen–Loève and variance expansions for all four processes -/

section ConcreteKarhunenLoeve

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private abbrev unitMeas : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume

private lemma hK_unitWiener (hW : IsPreBrownianReal W P) (s t : Set.Icc (0 : ℝ) 1) :
    processCovKernel (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
      (IsPreBrownianReal.continuous_processL2_unitWiener hW) (s, t) =
      wienerKernel s t := by rw
        [(IsPreBrownianReal.processCovKernel_unitWiener hW), wienerKernelMap_apply]

private lemma hspan_unitWiener (hW : IsPreBrownianReal W P) (u : Lp ℝ 2 unitMeas)
    (hu : ∀ j : ℕ+, ⟪(wienerEigenfunMap j).toLp 2 unitMeas ℝ, u⟫_ℝ = 0) :
    hilbertSchmidtIntegralCLM
      ((processCovKernel (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
        (IsPreBrownianReal.continuous_processL2_unitWiener hW)).toLp
        2 (unitMeas.prod unitMeas) ℝ) u = 0 := by
  rw [(IsPreBrownianReal.processCovKernel_unitWiener hW)]
  exact hilbertSchmidtIntegralCLM_wienerKernelMap_eq_zero_of_ortho u hu

/-- Standard normal marginal law of Karhunen–Loève coordinates for `unitWiener W`. -/
theorem hasLaw_klCoord_unitWiener (hW : IsPreBrownianReal W P) (j : ℕ+) :
    HasLaw (klCoord (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
      wienerEigenvalue wienerEigenfunMap j) (gaussianReal 0 1) P :=
  hasLaw_klCoord (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
    (IsPreBrownianReal.continuous_processL2_unitWiener hW)
    (IsPreBrownianReal.integral_unitWiener hW) wienerEigenvalue_pos (hK_unitWiener hW)
      wienerEigenfunMap_apply
    orthonormal_wienerEigenfunMap (fun k t ↦ fredholm_wienerEigenfun k t.2) j

/-- Mutual independence of Karhunen–Loève coordinates for `unitWiener W`. -/
theorem iIndepFun_klCoord_unitWiener (hW : IsPreBrownianReal W P) :
    iIndepFun
      (klCoord (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
      wienerEigenvalue wienerEigenfunMap) P :=
  iIndepFun_klCoord (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
    (IsPreBrownianReal.continuous_processL2_unitWiener hW)
    (IsPreBrownianReal.integral_unitWiener hW) wienerEigenvalue_pos (hK_unitWiener hW)
      wienerEigenfunMap_apply
    orthonormal_wienerEigenfunMap (fun k t ↦ fredholm_wienerEigenfun k t.2)

/-- Karhunen–Loève `L²(P)` expansion for `unitWiener W` on `[0, 1]`. -/
theorem hasSum_karhunenLoeve_unitWiener (hW : IsPreBrownianReal W P) (t : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ+ ↦ ((wienerEigenvalue j) ^ (-(1 / 2 : ℝ)) * wienerEigenfun j t) •
      klCoordLp (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
        wienerEigenvalue wienerEigenfunMap j)
          (processL2 (IsPreBrownianReal.isGaussianProcess_unitWiener hW) t) :=
  hasSum_karhunenLoeve (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
    (IsPreBrownianReal.continuous_processL2_unitWiener hW)
    wienerEigenvalue_pos (hK_unitWiener hW) wienerEigenfunMap_apply orthonormal_wienerEigenfunMap
    (fun k s ↦ fredholm_wienerEigenfun k s.2) (hspan_unitWiener hW) t

/-- Uniform quadratic-mean convergence of the Karhunen–Loève expansion for `unitWiener W`. -/
theorem tendstoUniformly_karhunenLoeve_unitWiener (hW : IsPreBrownianReal W P) :
    TendstoUniformly (fun (F : Finset ℕ+) (t : Set.Icc (0 : ℝ) 1) ↦
      ‖processL2 (IsPreBrownianReal.isGaussianProcess_unitWiener hW) t -
        ∑ j ∈ F, ((wienerEigenvalue j) ^ (-(1 / 2 : ℝ)) * wienerEigenfun j t) •
          klCoordLp (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
            wienerEigenvalue wienerEigenfunMap j‖) 0 atTop :=
  tendstoUniformly_karhunenLoeve (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
    (IsPreBrownianReal.continuous_processL2_unitWiener hW)
    wienerEigenvalue_pos (hK_unitWiener hW) wienerEigenfunMap_apply orthonormal_wienerEigenfunMap
    (fun k s ↦ fredholm_wienerEigenfun k s.2) (hspan_unitWiener hW)

/-- Itô–Nisio almost-sure uniform sample-path convergence of the Karhunen–Loève expansion for
`unitWiener W` on `[0, 1]`. -/
theorem ae_tendstoUniformly_karhunenLoeve_unitWiener (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun (N : ℕ) (t : Set.Icc (0 : ℝ) 1) ↦
        ∑ k ∈ Finset.range N,
          ((wienerEigenvalue ⟨k + 1, Nat.succ_pos k⟩) ^ (-(1 / 2 : ℝ)) *
            wienerEigenfun ⟨k + 1, Nat.succ_pos k⟩ t) *
            klCoord (IsPreBrownianReal.isGaussianProcess_unitWiener hW.toIsPreBrownianReal)
              wienerEigenvalue wienerEigenfunMap ⟨k + 1, Nat.succ_pos k⟩ ω)
      (fun t : Set.Icc (0 : ℝ) 1 ↦ unitWiener W t ω) atTop :=
  ae_tendstoUniformly_karhunenLoeve
    (IsPreBrownianReal.isGaussianProcess_unitWiener hW.toIsPreBrownianReal)
    (IsPreBrownianReal.continuous_processL2_unitWiener hW.toIsPreBrownianReal)
    (IsPreBrownianReal.integral_unitWiener hW.toIsPreBrownianReal)
    (IsBrownianReal.ae_continuous_unitWiener hW) wienerEigenvalue_pos
    (hK_unitWiener hW.toIsPreBrownianReal) wienerEigenfunMap_apply orthonormal_wienerEigenfunMap
    (fun k s ↦ fredholm_wienerEigenfun k s.2) (hspan_unitWiener hW.toIsPreBrownianReal)

/-- Karhunen–Loève variance expansion `k(t, t) = ∑_j f_j(t)² / λ_j` for `unitWiener W`. -/
theorem hasSum_karhunenLoeve_var_unitWiener (hW : IsPreBrownianReal W P) (t : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ+ ↦ (wienerEigenfun j t) ^ 2 / wienerEigenvalue j) (wienerKernel t t) :=
  hasSum_karhunenLoeve_var (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
    (IsPreBrownianReal.continuous_processL2_unitWiener hW)
    wienerEigenvalue_pos (hK_unitWiener hW) wienerEigenfunMap_apply orthonormal_wienerEigenfunMap
    (fun k s ↦ fredholm_wienerEigenfun k s.2) (hspan_unitWiener hW) t

/-- Uniform convergence of the Karhunen–Loève variance series for `unitWiener W` on `[0, 1]`. -/
theorem tendstoUniformly_karhunenLoeve_var_unitWiener (hW : IsPreBrownianReal W P) :
    TendstoUniformly (fun (F : Finset ℕ+) (t : Set.Icc (0 : ℝ) 1) ↦
      ∑ j ∈ F, (wienerEigenfun j t) ^ 2 / wienerEigenvalue j)
      (fun t : Set.Icc (0 : ℝ) 1 ↦ wienerKernel t t) atTop :=
  tendstoUniformly_karhunenLoeve_var (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
    (IsPreBrownianReal.continuous_processL2_unitWiener hW) wienerEigenvalue_pos (hK_unitWiener hW)
    wienerEigenfunMap_apply orthonormal_wienerEigenfunMap
    (fun k s ↦ fredholm_wienerEigenfun k s.2) (hspan_unitWiener hW)

private lemma hK_unitDemeanedWiener (hW : IsBrownianReal W P) (s t : Set.Icc (0 : ℝ) 1) :
    processCovKernel (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
      (IsBrownianReal.continuous_processL2_unitDemeanedWiener hW) (s, t) = demeanedWienerKernel s t
        := by
  rw [(IsBrownianReal.processCovKernel_unitDemeanedWiener hW), demeanedWienerKernelMap_apply]

private lemma hspan_unitDemeanedWiener (hW : IsBrownianReal W P) (u : Lp ℝ 2 unitMeas)
    (hu : ∀ j : ℕ+, ⟪(demeanedEigenfunMap j).toLp 2 unitMeas ℝ, u⟫_ℝ = 0) :
    hilbertSchmidtIntegralCLM
      ((processCovKernel (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
        (IsBrownianReal.continuous_processL2_unitDemeanedWiener hW)).toLp 2 (unitMeas.prod unitMeas)
          ℝ) u = 0 := by
  rw [(IsBrownianReal.processCovKernel_unitDemeanedWiener hW)]
  exact hilbertSchmidtIntegralCLM_demeanedWienerKernelMap_eq_zero_of_ortho u hu

/-- Standard normal marginal law of Karhunen–Loève coordinates for `unitDemeanedWiener W`. -/
theorem hasLaw_klCoord_unitDemeanedWiener (hW : IsBrownianReal W P) (j : ℕ+) :
    HasLaw (klCoord (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
      demeanedEigenvalue demeanedEigenfunMap j)
      (gaussianReal 0 1) P :=
  hasLaw_klCoord (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDemeanedWiener hW)
    (IsBrownianReal.integral_unitDemeanedWiener hW) demeanedEigenvalue_pos
      (hK_unitDemeanedWiener hW)
    demeanedEigenfunMap_apply orthonormal_demeanedEigenfunMap
    (fun k t ↦ fredholm_demeanedEigenfun k t.2) j

/-- Mutual independence of Karhunen–Loève coordinates for `unitDemeanedWiener W`. -/
theorem iIndepFun_klCoord_unitDemeanedWiener (hW : IsBrownianReal W P) :
    iIndepFun (klCoord (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
      demeanedEigenvalue demeanedEigenfunMap) P :=
  iIndepFun_klCoord (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDemeanedWiener hW)
      (IsBrownianReal.integral_unitDemeanedWiener hW) demeanedEigenvalue_pos
    (hK_unitDemeanedWiener hW) demeanedEigenfunMap_apply orthonormal_demeanedEigenfunMap
    (fun k t ↦ fredholm_demeanedEigenfun k t.2)

/-- Karhunen–Loève `L²(P)` expansion for `unitDemeanedWiener W` on `[0, 1]`. -/
theorem hasSum_karhunenLoeve_unitDemeanedWiener (hW : IsBrownianReal W P)
    (t : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ+ ↦ ((demeanedEigenvalue j) ^ (-(1 / 2 : ℝ)) * demeanedEigenfun j t) •
      klCoordLp (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
        demeanedEigenvalue demeanedEigenfunMap j)
      (processL2 (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW) t) :=
  hasSum_karhunenLoeve (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDemeanedWiener hW) demeanedEigenvalue_pos
      (hK_unitDemeanedWiener hW)
    demeanedEigenfunMap_apply orthonormal_demeanedEigenfunMap
    (fun k s ↦ fredholm_demeanedEigenfun k s.2) (hspan_unitDemeanedWiener hW) t

/-- Uniform quadratic-mean convergence of the Karhunen–Loève expansion for
`unitDemeanedWiener W`. -/
theorem tendstoUniformly_karhunenLoeve_unitDemeanedWiener (hW : IsBrownianReal W P) :
    TendstoUniformly (fun (F : Finset ℕ+) (t : Set.Icc (0 : ℝ) 1) ↦
      ‖processL2 (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW) t -
        ∑ j ∈ F, ((demeanedEigenvalue j) ^ (-(1 / 2 : ℝ)) * demeanedEigenfun j t) •
          klCoordLp (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
            demeanedEigenvalue demeanedEigenfunMap j‖)
      0 atTop :=
  tendstoUniformly_karhunenLoeve (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDemeanedWiener hW) demeanedEigenvalue_pos
      (hK_unitDemeanedWiener hW)
    demeanedEigenfunMap_apply orthonormal_demeanedEigenfunMap
    (fun k s ↦ fredholm_demeanedEigenfun k s.2) (hspan_unitDemeanedWiener hW)

/-- Itô–Nisio almost-sure uniform sample-path convergence of the Karhunen–Loève expansion for
`unitDemeanedWiener W` on `[0, 1]`. -/
theorem ae_tendstoUniformly_karhunenLoeve_unitDemeanedWiener (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun (N : ℕ) (t : Set.Icc (0 : ℝ) 1) ↦
        ∑ k ∈ Finset.range N,
          ((demeanedEigenvalue ⟨k + 1, Nat.succ_pos k⟩) ^ (-(1 / 2 : ℝ)) *
            demeanedEigenfun ⟨k + 1, Nat.succ_pos k⟩ t) *
            klCoord (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
              demeanedEigenvalue demeanedEigenfunMap ⟨k + 1, Nat.succ_pos k⟩ ω)
      (fun t : Set.Icc (0 : ℝ) 1 ↦ unitDemeanedWiener W t ω) atTop :=
  ae_tendstoUniformly_karhunenLoeve (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDemeanedWiener hW)
    (IsBrownianReal.integral_unitDemeanedWiener hW)
    (IsBrownianReal.ae_continuous_unitDemeanedWiener hW) demeanedEigenvalue_pos
    (hK_unitDemeanedWiener hW) demeanedEigenfunMap_apply orthonormal_demeanedEigenfunMap
    (fun k s ↦ fredholm_demeanedEigenfun k s.2) (hspan_unitDemeanedWiener hW)

/-- Karhunen–Loève variance expansion `k^μ(t, t) = ∑_j f_j^μ(t)² / λ_j^μ` for
`unitDemeanedWiener W`. -/
theorem hasSum_karhunenLoeve_var_unitDemeanedWiener (hW : IsBrownianReal W P)
    (t : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ+ ↦ (demeanedEigenfun j t) ^ 2 / demeanedEigenvalue j)
      (demeanedWienerKernel t t) :=
  hasSum_karhunenLoeve_var (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDemeanedWiener hW) demeanedEigenvalue_pos
      (hK_unitDemeanedWiener hW)
    demeanedEigenfunMap_apply orthonormal_demeanedEigenfunMap
    (fun k s ↦ fredholm_demeanedEigenfun k s.2) (hspan_unitDemeanedWiener hW) t

/-- Uniform convergence of the Karhunen–Loève variance series for `unitDemeanedWiener W`. -/
theorem tendstoUniformly_karhunenLoeve_var_unitDemeanedWiener (hW : IsBrownianReal W P) :
    TendstoUniformly (fun (F : Finset ℕ+) (t : Set.Icc (0 : ℝ) 1) ↦
      ∑ j ∈ F, (demeanedEigenfun j t) ^ 2 / demeanedEigenvalue j)
      (fun t : Set.Icc (0 : ℝ) 1 ↦ demeanedWienerKernel t t) atTop :=
  tendstoUniformly_karhunenLoeve_var (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDemeanedWiener hW) demeanedEigenvalue_pos
      (hK_unitDemeanedWiener hW)
    demeanedEigenfunMap_apply orthonormal_demeanedEigenfunMap
    (fun k s ↦ fredholm_demeanedEigenfun k s.2) (hspan_unitDemeanedWiener hW)

private lemma hK_unitDetrendedWiener (hW : IsBrownianReal W P) (s t : Set.Icc (0 : ℝ) 1) :
    processCovKernel (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
      (IsBrownianReal.continuous_processL2_unitDetrendedWiener hW) (s, t) = detrendedWienerKernel s
        t := by
  rw [(IsBrownianReal.processCovKernel_unitDetrendedWiener hW), detrendedWienerKernelMap_apply]

private lemma hspan_unitDetrendedWiener (hW : IsBrownianReal W P) (u : Lp ℝ 2 unitMeas)
    (hu : ∀ j : ℕ+, ⟪(detrendedEigenfunMap j).toLp 2 unitMeas ℝ, u⟫_ℝ = 0) :
    hilbertSchmidtIntegralCLM
      ((processCovKernel (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
        (IsBrownianReal.continuous_processL2_unitDetrendedWiener hW)).toLp 2
          (unitMeas.prod unitMeas) ℝ) u = 0 := by
  rw [(IsBrownianReal.processCovKernel_unitDetrendedWiener hW)]
  exact hilbertSchmidtIntegralCLM_detrendedWienerKernelMap_eq_zero_of_ortho u hu

/-- Standard normal marginal law of Karhunen–Loève coordinates for `unitDetrendedWiener W`. -/
theorem hasLaw_klCoord_unitDetrendedWiener (hW : IsBrownianReal W P) (j : ℕ+) :
    HasLaw (klCoord (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
      detrendedEigenvalue detrendedEigenfunMap j)
      (gaussianReal 0 1) P :=
  hasLaw_klCoord (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDetrendedWiener hW)
      (IsBrownianReal.integral_unitDetrendedWiener hW)
    detrendedEigenvalue_pos (hK_unitDetrendedWiener hW) detrendedEigenfunMap_apply
    orthonormal_detrendedEigenfunMap (fun k t ↦ fredholm_detrendedEigenfun k t.2) j

/-- Mutual independence of Karhunen–Loève coordinates for `unitDetrendedWiener W`. -/
theorem iIndepFun_klCoord_unitDetrendedWiener (hW : IsBrownianReal W P) :
    iIndepFun (klCoord (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
      detrendedEigenvalue detrendedEigenfunMap) P :=
  iIndepFun_klCoord (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDetrendedWiener hW)
      (IsBrownianReal.integral_unitDetrendedWiener hW)
    detrendedEigenvalue_pos (hK_unitDetrendedWiener hW) detrendedEigenfunMap_apply
    orthonormal_detrendedEigenfunMap (fun k t ↦ fredholm_detrendedEigenfun k t.2)

/-- Karhunen–Loève `L²(P)` expansion for `unitDetrendedWiener W` on `[0, 1]`. -/
theorem hasSum_karhunenLoeve_unitDetrendedWiener (hW : IsBrownianReal W P)
    (t : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ+ ↦ ((detrendedEigenvalue j) ^ (-(1 / 2 : ℝ)) * detrendedEigenfun j t) •
      klCoordLp (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
        detrendedEigenvalue detrendedEigenfunMap j)
      (processL2 (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW) t) :=
  hasSum_karhunenLoeve (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDetrendedWiener hW) detrendedEigenvalue_pos
      (hK_unitDetrendedWiener hW)
    detrendedEigenfunMap_apply orthonormal_detrendedEigenfunMap
    (fun k s ↦ fredholm_detrendedEigenfun k s.2) (hspan_unitDetrendedWiener hW) t

/-- Uniform quadratic-mean convergence of the Karhunen–Loève expansion for
`unitDetrendedWiener W`. -/
theorem tendstoUniformly_karhunenLoeve_unitDetrendedWiener (hW : IsBrownianReal W P) :
    TendstoUniformly (fun (F : Finset ℕ+) (t : Set.Icc (0 : ℝ) 1) ↦
      ‖processL2 (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW) t -
        ∑ j ∈ F, ((detrendedEigenvalue j) ^ (-(1 / 2 : ℝ)) * detrendedEigenfun j t) •
          klCoordLp (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
            detrendedEigenvalue detrendedEigenfunMap j‖) 0 atTop :=
  tendstoUniformly_karhunenLoeve (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDetrendedWiener hW) detrendedEigenvalue_pos
      (hK_unitDetrendedWiener hW)
    detrendedEigenfunMap_apply orthonormal_detrendedEigenfunMap
    (fun k s ↦ fredholm_detrendedEigenfun k s.2) (hspan_unitDetrendedWiener hW)

/-- Itô–Nisio almost-sure uniform sample-path convergence of the Karhunen–Loève expansion for
`unitDetrendedWiener W` on `[0, 1]`. -/
theorem ae_tendstoUniformly_karhunenLoeve_unitDetrendedWiener (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun (N : ℕ) (t : Set.Icc (0 : ℝ) 1) ↦
        ∑ k ∈ Finset.range N,
          ((detrendedEigenvalue ⟨k + 1, Nat.succ_pos k⟩) ^ (-(1 / 2 : ℝ)) *
            detrendedEigenfun ⟨k + 1, Nat.succ_pos k⟩ t) *
            klCoord (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
              detrendedEigenvalue detrendedEigenfunMap ⟨k + 1, Nat.succ_pos k⟩ ω)
      (fun t : Set.Icc (0 : ℝ) 1 ↦ unitDetrendedWiener W t ω) atTop :=
  ae_tendstoUniformly_karhunenLoeve (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDetrendedWiener hW)
    (IsBrownianReal.integral_unitDetrendedWiener hW)
    (IsBrownianReal.ae_continuous_unitDetrendedWiener hW) detrendedEigenvalue_pos
    (hK_unitDetrendedWiener hW) detrendedEigenfunMap_apply orthonormal_detrendedEigenfunMap
    (fun k s ↦ fredholm_detrendedEigenfun k s.2) (hspan_unitDetrendedWiener hW)

/-- Karhunen–Loève variance expansion `k^τ(t, t) = ∑_j f_j^τ(t)² / λ_j^τ` for
`unitDetrendedWiener W`. -/
theorem hasSum_karhunenLoeve_var_unitDetrendedWiener (hW : IsBrownianReal W P)
    (t : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ+ ↦ (detrendedEigenfun j t) ^ 2 / detrendedEigenvalue j)
      (detrendedWienerKernel t t) :=
  hasSum_karhunenLoeve_var (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDetrendedWiener hW) detrendedEigenvalue_pos
      (hK_unitDetrendedWiener hW)
    detrendedEigenfunMap_apply orthonormal_detrendedEigenfunMap
    (fun k s ↦ fredholm_detrendedEigenfun k s.2) (hspan_unitDetrendedWiener hW) t

/-- Uniform convergence of the Karhunen–Loève variance series for `unitDetrendedWiener W`. -/
theorem tendstoUniformly_karhunenLoeve_var_unitDetrendedWiener (hW : IsBrownianReal W P) :
    TendstoUniformly (fun (F : Finset ℕ+) (t : Set.Icc (0 : ℝ) 1) ↦
      ∑ j ∈ F, (detrendedEigenfun j t) ^ 2 / detrendedEigenvalue j)
      (fun t : Set.Icc (0 : ℝ) 1 ↦ detrendedWienerKernel t t) atTop :=
  tendstoUniformly_karhunenLoeve_var (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
    (IsBrownianReal.continuous_processL2_unitDetrendedWiener hW) detrendedEigenvalue_pos
      (hK_unitDetrendedWiener hW)
    detrendedEigenfunMap_apply orthonormal_detrendedEigenfunMap
    (fun k s ↦ fredholm_detrendedEigenfun k s.2) (hspan_unitDetrendedWiener hW)

private lemma hK_unitBrownianBridge (hW : IsPreBrownianReal W P) (s t : Set.Icc (0 : ℝ) 1) :
    processCovKernel (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
      (IsPreBrownianReal.continuous_processL2_unitBrownianBridge hW) (s, t) = bridgeKernel s t := by
  rw [(IsPreBrownianReal.processCovKernel_unitBrownianBridge hW), bridgeKernelMap_apply]

private lemma hspan_unitBrownianBridge (hW : IsPreBrownianReal W P) (u : Lp ℝ 2 unitMeas)
    (hu : ∀ j : ℕ+, ⟪(bridgeEigenfunMap j).toLp 2 unitMeas ℝ, u⟫_ℝ = 0) :
    hilbertSchmidtIntegralCLM
      ((processCovKernel (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
        (IsPreBrownianReal.continuous_processL2_unitBrownianBridge hW)).toLp 2
          (unitMeas.prod unitMeas) ℝ) u = 0 := by
  rw [(IsPreBrownianReal.processCovKernel_unitBrownianBridge hW)]
  exact hilbertSchmidtIntegralCLM_bridgeKernelMap_eq_zero_of_ortho u hu

/-- Standard normal marginal law of Karhunen–Loève coordinates for `unitBrownianBridge W`. -/
theorem hasLaw_klCoord_unitBrownianBridge (hW : IsPreBrownianReal W P) (j : ℕ+) :
    HasLaw (klCoord (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
      bridgeEigenvalue bridgeEigenfunMap j)
      (gaussianReal 0 1) P :=
  hasLaw_klCoord (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
    (IsPreBrownianReal.continuous_processL2_unitBrownianBridge hW)
    (IsPreBrownianReal.integral_unitBrownianBridge hW) bridgeEigenvalue_pos
      (hK_unitBrownianBridge hW)
    bridgeEigenfunMap_apply orthonormal_bridgeEigenfunMap
    (fun k t ↦ fredholm_bridgeEigenfun k t.2) j

/-- Mutual independence of Karhunen–Loève coordinates for `unitBrownianBridge W`. -/
theorem iIndepFun_klCoord_unitBrownianBridge (hW : IsPreBrownianReal W P) :
    iIndepFun (klCoord (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
      bridgeEigenvalue bridgeEigenfunMap) P :=
  iIndepFun_klCoord (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
    (IsPreBrownianReal.continuous_processL2_unitBrownianBridge hW)
      (IsPreBrownianReal.integral_unitBrownianBridge hW) bridgeEigenvalue_pos
    (hK_unitBrownianBridge hW) bridgeEigenfunMap_apply orthonormal_bridgeEigenfunMap
    (fun k t ↦ fredholm_bridgeEigenfun k t.2)

/-- Karhunen–Loève `L²(P)` expansion for `unitBrownianBridge W` on `[0, 1]`. -/
theorem hasSum_karhunenLoeve_unitBrownianBridge (hW : IsPreBrownianReal W P)
    (t : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ+ ↦ ((bridgeEigenvalue j) ^ (-(1 / 2 : ℝ)) * bridgeEigenfun j t) •
      klCoordLp (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
        bridgeEigenvalue bridgeEigenfunMap j)
      (processL2 (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW) t) :=
  hasSum_karhunenLoeve (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
    (IsPreBrownianReal.continuous_processL2_unitBrownianBridge hW) bridgeEigenvalue_pos
      (hK_unitBrownianBridge hW)
    bridgeEigenfunMap_apply orthonormal_bridgeEigenfunMap
    (fun k s ↦ fredholm_bridgeEigenfun k s.2) (hspan_unitBrownianBridge hW) t

/-- Uniform quadratic-mean convergence of the Karhunen–Loève expansion for
`unitBrownianBridge W`. -/
theorem tendstoUniformly_karhunenLoeve_unitBrownianBridge (hW : IsPreBrownianReal W P) :
    TendstoUniformly (fun (F : Finset ℕ+) (t : Set.Icc (0 : ℝ) 1) ↦
      ‖processL2 (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW) t -
        ∑ j ∈ F, ((bridgeEigenvalue j) ^ (-(1 / 2 : ℝ)) * bridgeEigenfun j t) •
          klCoordLp (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
            bridgeEigenvalue bridgeEigenfunMap j‖)
      0 atTop :=
  tendstoUniformly_karhunenLoeve (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
    (IsPreBrownianReal.continuous_processL2_unitBrownianBridge hW) bridgeEigenvalue_pos
      (hK_unitBrownianBridge hW)
    bridgeEigenfunMap_apply orthonormal_bridgeEigenfunMap
    (fun k s ↦ fredholm_bridgeEigenfun k s.2) (hspan_unitBrownianBridge hW)

/-- Itô–Nisio almost-sure uniform sample-path convergence of the Karhunen–Loève expansion for
`unitBrownianBridge W` on `[0, 1]`. -/
theorem ae_tendstoUniformly_karhunenLoeve_unitBrownianBridge (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun (N : ℕ) (t : Set.Icc (0 : ℝ) 1) ↦
        ∑ k ∈ Finset.range N,
          ((bridgeEigenvalue ⟨k + 1, Nat.succ_pos k⟩) ^ (-(1 / 2 : ℝ)) *
            bridgeEigenfun ⟨k + 1, Nat.succ_pos k⟩ t) *
            klCoord (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW.toIsPreBrownianReal)
              bridgeEigenvalue bridgeEigenfunMap ⟨k + 1, Nat.succ_pos k⟩ ω)
      (fun t : Set.Icc (0 : ℝ) 1 ↦ unitBrownianBridge W t ω) atTop :=
  ae_tendstoUniformly_karhunenLoeve
    (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW.toIsPreBrownianReal)
    (IsPreBrownianReal.continuous_processL2_unitBrownianBridge hW.toIsPreBrownianReal)
    (IsPreBrownianReal.integral_unitBrownianBridge hW.toIsPreBrownianReal)
    (IsBrownianReal.ae_continuous_unitBrownianBridge hW) bridgeEigenvalue_pos
    (hK_unitBrownianBridge hW.toIsPreBrownianReal) bridgeEigenfunMap_apply
    orthonormal_bridgeEigenfunMap (fun k s ↦ fredholm_bridgeEigenfun k s.2)
    (hspan_unitBrownianBridge hW.toIsPreBrownianReal)

/-- Karhunen–Loève variance expansion `bridgeKernel t t = ∑_j bridgeEigenfun j t² / λ_j` for
`unitBrownianBridge W`. -/
theorem hasSum_karhunenLoeve_var_unitBrownianBridge (hW : IsPreBrownianReal W P)
    (t : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ+ ↦ (bridgeEigenfun j t) ^ 2 / bridgeEigenvalue j) (bridgeKernel t t) :=
  hasSum_karhunenLoeve_var (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
    (IsPreBrownianReal.continuous_processL2_unitBrownianBridge hW) bridgeEigenvalue_pos
      (hK_unitBrownianBridge hW)
    bridgeEigenfunMap_apply orthonormal_bridgeEigenfunMap
    (fun k s ↦ fredholm_bridgeEigenfun k s.2) (hspan_unitBrownianBridge hW) t

/-- Uniform convergence of the Karhunen–Loève variance series for `unitBrownianBridge W`. -/
theorem tendstoUniformly_karhunenLoeve_var_unitBrownianBridge (hW : IsPreBrownianReal W P) :
    TendstoUniformly (fun (F : Finset ℕ+) (t : Set.Icc (0 : ℝ) 1) ↦
      ∑ j ∈ F, (bridgeEigenfun j t) ^ 2 / bridgeEigenvalue j)
      (fun t : Set.Icc (0 : ℝ) 1 ↦ bridgeKernel t t) atTop :=
  tendstoUniformly_karhunenLoeve_var (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
    (IsPreBrownianReal.continuous_processL2_unitBrownianBridge hW) bridgeEigenvalue_pos
      (hK_unitBrownianBridge hW)
    bridgeEigenfunMap_apply orthonormal_bridgeEigenfunMap
    (fun k s ↦ fredholm_bridgeEigenfun k s.2) (hspan_unitBrownianBridge hW)

end ConcreteKarhunenLoeve

/-! ### Section 5: Four stochastic-process proofs of the Basel problem -/

section BaselProofs

private def natSuccPNatEquiv : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun j := (j : ℕ) - 1
  left_inv k := by simp
  right_inv j := PNat.eq (by simp; have := j.pos; omega)

private lemma cast_natSuccPNatEquiv (k : ℕ) : ((natSuccPNatEquiv k : ℕ+) : ℝ) = (k : ℝ) + 1 := by
  change ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1
  push_cast; rfl

private lemma hasSum_comp_oddPNat_of_even_eq_zero {g : ℕ+ → ℝ} {S : ℝ}
    (hg : HasSum g S) (heven : ∀ n : ℕ+, g (evenPNat n) = 0) :
    HasSum (fun n : ℕ+ ↦ g (oddPNat n)) S := by
  refine (oddPNat_injective.hasSum_iff fun j hj ↦ ?_).mpr hg
  obtain ⟨n | n, rfl⟩ := pnatOddEvenEquiv.surjective j
  · exact False.elim (hj ⟨n, (pnatOddEvenEquiv_inl n).symm⟩)
  · rw [pnatOddEvenEquiv_inr]; exact heven n

/-! #### Proof 1: Standard Wiener process (`Basel13.tex`, lines 186–191) -/

/-- **Proof 1 sine-square identity** (`Basel13.tex`, lines 188–189): for every `t ∈ [0, 1]`,
`t = ∑_{j=1}^∞ 8 sin²((j - 1 / 2) π t) / ((2j - 1)² π²)`, derived from the Karhunen–Loève variance
expansion of `unitWiener gluedWienerProcess` under `stdWienerInfinitePi`. -/
theorem hasSum_wiener_sin_sq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSum
      (fun j : ℕ+ ↦ 8 * Real.sin (((j : ℝ) - 1 / 2) * π * t) ^ 2 / ((2 * (j : ℝ) - 1) ^ 2 * π ^ 2))
      t := by
  have hvar := hasSum_karhunenLoeve_var_unitWiener isPreBrownianReal_gluedWienerProcess ⟨t, ht⟩
  dsimp only at hvar; rw [wienerKernel_self] at hvar
  exact hvar.congr_fun fun j ↦ (wienerEigenfun_sq_div_eigenvalue j t).symm

/-- **Proof 1 odd-squares evaluation**: `∑_{k=0}^∞ 1 / (2k + 1)² = π² / 8` from
`hasSum_wiener_sin_sq` at `t = 1`. -/
theorem hasSum_one_div_odd_sq_wienerKL :
    HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  have hvar := hasSum_karhunenLoeve_var_unitWiener isPreBrownianReal_gluedWienerProcess
    ⟨1, zero_le_one, le_rfl⟩
  dsimp only at hvar; rw [wienerKernel_self] at hvar
  have hmul := (natSuccPNatEquiv.hasSum_iff.mpr hvar).mul_left (π ^ 2 / 8)
  rw [mul_one] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hodd : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [Function.comp_apply]
  rw [wienerEigenfun_one_sq, wienerEigenvalue_apply, cast_natSuccPNatEquiv,
    show (k : ℝ) + 1 - 1 / 2 = (2 * (k : ℝ) + 1) / 2 by ring]
  field_simp [hpi, hodd]; norm_num

/-- **Proof 1 Basel series**: `∑_{k=0}^∞ 1 / (k + 1)² = π² / 6` via standard Wiener KL expansion and
Euler's parity reduction. -/
theorem hasSum_basel_wienerKL : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) :=
  hasSum_basel_of_hasSum_odd_sq hasSum_one_div_odd_sq_wienerKL

/-- **Proof 1 of Euler's Basel problem (`Basel13.tex`, lines 186–191)**:
`riemannZeta 2 = (π : ℂ) ^ 2 / 6` proved via the standard Wiener process Karhunen–Loève expansion.
-/
theorem riemannZeta_two_wienerKL : riemannZeta 2 = (π : ℂ) ^ 2 / 6 :=
  riemannZeta_two_of_hasSum_basel hasSum_basel_wienerKL

/-! #### Proof 2: Demeaned Wiener process at `t = 1` (`Basel13.tex`, lines 192–193) -/

/-- **Proof 2 variance identity at `t = 1`** (`Basel13.tex`, lines 192–193):
`∑_{j=1}^∞ 2 / (j² π²) = 1 / 3` from the Karhunen–Loève variance expansion of
`unitDemeanedWiener gluedWienerProcess` under `stdWienerInfinitePi`. -/
theorem hasSum_demeanedWiener_one :
    HasSum (fun j : ℕ+ ↦ 2 / ((j : ℝ) ^ 2 * π ^ 2)) (1 / 3) := by
  have hvar := hasSum_karhunenLoeve_var_unitDemeanedWiener isBrownianReal_gluedWienerProcess
    ⟨1, zero_le_one, le_rfl⟩
  dsimp only at hvar; rw [demeanedWienerKernel_one_one] at hvar
  exact hvar.congr_fun fun j ↦ by rw [demeanedEigenfun_one_sq, demeanedEigenvalue_apply]

/-- **Proof 2 Basel series**: `∑_{k=0}^∞ 1 / (k + 1)² = π² / 6` directly from
`hasSum_demeanedWiener_one`. -/
theorem hasSum_basel_demeanedWienerKL :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have hmul := (natSuccPNatEquiv.hasSum_iff.mpr hasSum_demeanedWiener_one).mul_left (π ^ 2 / 2)
  rw [show (π ^ 2 / 2 : ℝ) * (1 / 3) = π ^ 2 / 6 by ring] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [Function.comp_apply]; rw [cast_natSuccPNatEquiv]; field_simp [hpi, hk]

/-- **Proof 2 of Euler's Basel problem (`Basel13.tex`, lines 192–193)**:
`riemannZeta 2 = (π : ℂ) ^ 2 / 6` proved via the demeaned Wiener process Karhunen–Loève expansion
at `t = 1`. -/
theorem riemannZeta_two_demeanedWienerKL : riemannZeta 2 = (π : ℂ) ^ 2 / 6 :=
  riemannZeta_two_of_hasSum_basel hasSum_basel_demeanedWienerKL

/-! #### Proof 3: Detrended Wiener process at `t = 1 / 2` (`Basel13.tex`, lines 194–195) -/

/-- **Proof 3 variance identity at `t = 1 / 2`** (`Basel13.tex`, lines 194–195):
`∑_{n=1}^∞ 2 / (4 n² π²) = 1 / 12` from the Karhunen–Loève variance expansion of
`unitDetrendedWiener gluedWienerProcess` at `t = 1 / 2`, where all even Bessel-root modes vanish. -/
theorem hasSum_detrendedWiener_half :
    HasSum (fun n : ℕ+ ↦ 2 / (4 * (n : ℝ) ^ 2 * π ^ 2)) (1 / 12) := by
  have hvar := hasSum_karhunenLoeve_var_unitDetrendedWiener isBrownianReal_gluedWienerProcess
    ⟨1 / 2, by norm_num⟩
  dsimp only at hvar; rw [detrendedWienerKernel_half_half] at hvar
  have hodd := hasSum_comp_oddPNat_of_even_eq_zero hvar fun n ↦ by
    rw [detrendedEigenfun_evenPNat_half, zero_pow two_ne_zero, zero_div]
  exact hodd.congr_fun fun n ↦ by
    rw [detrendedEigenfun_oddPNat_half_sq, detrendedEigenvalue_oddPNat]

/-- **Proof 3 Basel series**: `∑_{k=0}^∞ 1 / (k + 1)² = π² / 6` directly from
`hasSum_detrendedWiener_half`. -/
theorem hasSum_basel_detrendedWienerKL :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have hmul := (natSuccPNatEquiv.hasSum_iff.mpr hasSum_detrendedWiener_half).mul_left (2 * π ^ 2)
  rw [show (2 * π ^ 2 : ℝ) * (1 / 12) = π ^ 2 / 6 by ring] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [Function.comp_apply]; rw [cast_natSuccPNatEquiv]; field_simp [hpi, hk]; ring

/-- **Proof 3 of Euler's Basel problem (`Basel13.tex`, lines 194–195)**:
`riemannZeta 2 = (π : ℂ) ^ 2 / 6` proved via the detrended Wiener process Karhunen–Loève expansion
at `t = 1 / 2`. -/
theorem riemannZeta_two_detrendedWienerKL : riemannZeta 2 = (π : ℂ) ^ 2 / 6 :=
  riemannZeta_two_of_hasSum_basel hasSum_basel_detrendedWienerKL

/-! #### Section 5: Brownian bridge proof (`Basel13.tex`, lines 199–200) -/

/-- **Brownian bridge variance identity** (`Basel13.tex`, lines 199–200): for every `t ∈ [0, 1]`,
`t (1 - t) = ∑_{j=1}^∞ 2 sin²(j π t) / (j² π²)`, derived from the Karhunen–Loève variance expansion
of `unitBrownianBridge gluedWienerProcess` under `stdWienerInfinitePi`. -/
theorem hasSum_brownianBridge_sin_sq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ+ ↦ 2 * Real.sin ((j : ℝ) * π * t) ^ 2 / ((j : ℝ) ^ 2 * π ^ 2))
      (t * (1 - t)) := by
  have hvar := hasSum_karhunenLoeve_var_unitBrownianBridge isPreBrownianReal_gluedWienerProcess
    ⟨t, ht⟩
  dsimp only at hvar
  rw [bridgeKernel_apply, min_self, show t - t * t = t * (1 - t) by ring] at hvar
  exact hvar.congr_fun fun j ↦ by
    rw [bridgeEigenfun_apply, mul_pow, Real.sq_sqrt zero_le_two, bridgeEigenvalue_apply]

/-- **Brownian bridge odd-squares evaluation**: `∑_{k=0}^∞ 1 / (2k + 1)² = π² / 8` by evaluating the
Karhunen–Loève variance expansion of `unitBrownianBridge gluedWienerProcess` at `t = 1 / 2`. -/
theorem hasSum_one_div_odd_sq_brownianBridgeKL :
    HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  have hvar := hasSum_karhunenLoeve_var_unitBrownianBridge isPreBrownianReal_gluedWienerProcess
    ⟨1 / 2, by norm_num⟩
  dsimp only at hvar; rw [bridgeKernel_half_half] at hvar
  have hodd := hasSum_comp_oddPNat_of_even_eq_zero hvar fun n ↦ by
    rw [bridgeEigenfun_evenPNat_half, zero_pow two_ne_zero, zero_div]
  have hmul := (natSuccPNatEquiv.hasSum_iff.mpr hodd).mul_left (π ^ 2 / 2)
  rw [show (π ^ 2 / 2 : ℝ) * (1 / 4) = π ^ 2 / 8 by ring] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [Function.comp_apply]
  rw [bridgeEigenfun_oddPNat_half_sq, bridgeEigenvalue_apply, cast_oddPNat, cast_natSuccPNatEquiv,
    show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring]
  field_simp [hpi, hk]

/-- **Brownian bridge Basel series**: `∑_{k=0}^∞ 1 / (k + 1)² = π² / 6` via the Brownian bridge KL
expansion at `t = 1 / 2` and Euler's parity reduction. -/
theorem hasSum_basel_brownianBridgeKL :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) :=
  hasSum_basel_of_hasSum_odd_sq hasSum_one_div_odd_sq_brownianBridgeKL

/-- **Section 5 Brownian bridge proof of Euler's Basel problem (`Basel13.tex`, lines 199–200)**:
`riemannZeta 2 = (π : ℂ) ^ 2 / 6` proved via the Brownian bridge Karhunen–Loève expansion. -/
theorem riemannZeta_two_brownianBridgeKL : riemannZeta 2 = (π : ℂ) ^ 2 / 6 :=
  riemannZeta_two_of_hasSum_basel hasSum_basel_brownianBridgeKL

end BaselProofs

end Papers.arxiv_2103_13249
