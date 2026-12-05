module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: The Khai Nguyen, Ha H. Nguyen, Ebrahim
   Bedeer, "Concurrent Transmission and Multiuser Detection of LoRa Signals", arXiv:2111.10022
   (v1), https://arxiv.org/abs/2111.10022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10022.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import PaperLib.Probability.Distributions.ExponentialThreshold
import PaperLib.Probability.Distributions.GaussianSum
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Non-Coherent Maximum-Likelihood Detection for Multiuser LoRa

This module formalizes the probabilistic channel-and-noise distribution derivations and the
non-coherent maximum-likelihood (ML) detector in Section III (``, Equations
`(7)`–`(12)`) of The Khai Nguyen, Ha H. Nguyen, and Ebrahim Bedeer, *Concurrent Transmission and
Multiuser Detection of LoRa Signals* (`arXiv:2111.10022v1`).

## Main declarations

- `Papers.arxiv_2111_10022.hasLaw_phaseRotated_properComplexGaussian`,
  `Papers.arxiv_2111_10022.hasLaw_dftBin_dechirped_noise`,
  `Papers.arxiv_2111_10022.hasLaw_dftBinVector_properComplexGaussian`, and
  `Papers.arxiv_2111_10022.hasLaw_receivedDftBinVector_properComplexGaussian`: rotational
  invariance under unit-modulus phase factors, unitary dechirped-DFT preservation of centered proper
  complex Gaussian AWGN, and exact centered proper complex Gaussian law `𝒞𝒩(0, ρ_{ℓ,k}(m) I_{N_t})`
  of the dechirped DFT bin vector `Z_{ℓ}[k]` (`Eq. (7)`).
- `Papers.arxiv_2111_10022.binPower`,
  `Papers.arxiv_2111_10022.hasLaw_binPower_gammaMeasure`,
  `Papers.arxiv_2111_10022.hasLaw_binPower_chiSquaredMeasure`,
  `Papers.arxiv_2111_10022.hasPDF_binPower`, and
  `Papers.arxiv_2111_10022.pdf_binPower_ae_eq`: Erlang/Gamma and scaled chi-squared (`2 N_t`
  degrees of freedom) distributions and Radon–Nikodym density of the received bin power
  `r_{ℓ,k} = Z_{ℓ}^H[k] Z_{ℓ}[k]` (`Eq. (9)`).
- `Papers.arxiv_2111_10022.binPowerPDF` and `Papers.arxiv_2111_10022.binPowerPDF_eq`:
  closed-form probability density function `f(r_{ℓ,k})` (`Eq. (9)`).
- `Papers.arxiv_2111_10022.tendsto_normalizedBinPower_ae` and
  `Papers.arxiv_2111_10022.tendsto_loraBinPower_ae`: almost-sure convergence
  `(1 / N_t) r_{ℓ,k} → ρ_{ℓ,k}` as `N_t → ∞` via the strong law of large numbers (`Eq. (8)`).
- `Papers.arxiv_2111_10022.jointLikelihood`, `Papers.arxiv_2111_10022.exactLogLikelihood`,
  `Papers.arxiv_2111_10022.mlMetric`,
  `Papers.arxiv_2111_10022.log_jointLikelihood_eq_exactLogLikelihood`,
  `Papers.arxiv_2111_10022.isMLMaximizer_iff_mlMetric`, and
  `Papers.arxiv_2111_10022.card_fullSearchSpace`: exact joint likelihood, log-likelihood, ML
  decision metric (`Eqs. (10)–(12)`), and exhaustive search-space cardinality `M^{N_u}`.

## Source correspondence

- `main.tex`: Section III (``, lines 133–191),
  Equations `(7)`–`(12)` (``, ``, ``, ``).

## Formalization Notes

- In `Eq. (11)` (`main.tex`, line 173), taking the natural logarithm
  of the product `∏_{ℓ=1}^L ∏_{k=0}^{M-1} (1 / (ρ_{ℓ,k}^{N_t} (N_t - 1)!)) r_{ℓ,k}^{N_t - 1}
  exp(-r_{ℓ,k} / ρ_{ℓ,k})` yields the additive constant `-L M ln((N_t - 1)!)`
  (`exactLogLikelihood`), whereas line 173 prints `1 / (N_t - 1)!` before the double sum. Since
  this constant does not depend on the symbol tuple `m`, the ML decision rule (`Eq. (12)`,
  `isMLMaximizer_iff_mlMetric`) is unchanged.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2111_10022

/-! ### Complex Gaussian Rotational Invariance and Bin Vector Law (`Eq. (7)`) -/

private lemma posSemidef_diagonal_ofReal {ι : Type*} [DecidableEq ι]
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (Matrix.diagonal fun i ↦ (v i : ℂ)).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨hv i, rfl⟩

private lemma complexGaussianRealCovariance_add {ι : Type*} (C₁ C₂ : Matrix ι ι ℂ) :
    TauCeti.Probability.complexGaussianRealCovariance (C₁ + C₂) =
      TauCeti.Probability.complexGaussianRealCovariance C₁ +
        TauCeti.Probability.complexGaussianRealCovariance C₂ := by
  ext i j
  cases i <;> cases j <;>
    simp [TauCeti.Probability.complexGaussianRealCovariance_def, div_eq_mul_inv, add_mul] <;>
    ring

/-- Rotational invariance of a centered proper complex Gaussian vector: multiplying by a
unit-modulus complex scalar `u` (`‖u‖ = 1`) preserves `properComplexGaussianMeasure 0 C`. -/
theorem hasLaw_phaseRotated_properComplexGaussian {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 C) P)
    {u : ℂ} (hu : ‖u‖ = 1) :
    HasLaw (fun ω ↦ u • h ω) (TauCeti.Probability.properComplexGaussianMeasure 0 C) P := by
  rw [← TauCeti.Probability.properComplexGaussianMeasure_centered_rotation C hu]
  exact (hasLaw_map (X := fun z : ι → ℂ ↦ u • z) (by fun_prop)).comp hh

private lemma hasLaw_smul_properComplexGaussian {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 C) P)
    (hC : C.PosSemidef) (c : ℂ) :
    HasLaw (fun ω ↦ c • h ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((c * star c) • C)) P := by
  have haff :=
    hh.affine_properComplexGaussianMeasure hC (c • (1 : Matrix ι ι ℂ)) (0 : ι → ℂ)
  have hfun : (fun ω ↦ (c • (1 : Matrix ι ι ℂ)) *ᵥ h ω + (0 : ι → ℂ)) = fun ω ↦ c • h ω := by
    ext ω i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hmean : (c • (1 : Matrix ι ι ℂ)) *ᵥ (0 : ι → ℂ) + (0 : ι → ℂ) = 0 := by simp
  have hcov : (c • (1 : Matrix ι ι ℂ)) * C * (c • (1 : Matrix ι ι ℂ))ᴴ = (c * star c) • C := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, mul_comm]
  rwa [hfun, hmean, hcov] at haff

private lemma indepFun_hasLaw_add_properComplexGaussian {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ι → ℂ} {C₁ C₂ : Matrix ι ι ℂ}
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (TauCeti.Probability.properComplexGaussianMeasure 0 C₁) P)
    (hY : HasLaw Y (TauCeti.Probability.properComplexGaussianMeasure 0 C₂) P)
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    HasLaw (X + Y) (TauCeti.Probability.properComplexGaussianMeasure 0 (C₁ + C₂)) P := by
  have hXr : HasLaw (fun ω ↦ TauCeti.complexToRealEuclidean ι (X ω))
      (multivariateGaussian 0 (TauCeti.Probability.complexGaussianRealCovariance C₁)) P := by
    simpa only [map_zero] using hX.complexToRealEuclidean_properComplexGaussianMeasure
  have hYr : HasLaw (fun ω ↦ TauCeti.complexToRealEuclidean ι (Y ω))
      (multivariateGaussian 0 (TauCeti.Probability.complexGaussianRealCovariance C₂)) P := by
    simpa only [map_zero] using hY.complexToRealEuclidean_properComplexGaussianMeasure
  have hXYr : IndepFun (fun ω ↦ TauCeti.complexToRealEuclidean ι (X ω))
      (fun ω ↦ TauCeti.complexToRealEuclidean ι (Y ω)) P :=
    hXY.comp (TauCeti.complexToRealEuclidean ι).continuous.measurable
      (TauCeti.complexToRealEuclidean ι).continuous.measurable
  have hS₁ : (TauCeti.Probability.complexGaussianRealCovariance C₁).PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C₁).2 hC₁
  have hS₂ : (TauCeti.Probability.complexGaussianRealCovariance C₂).PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C₂).2 hC₂
  have hsum_r := hXYr.hasLaw_add_multivariateGaussian_zero hXr hYr hS₁ hS₂
  rw [← complexGaussianRealCovariance_add] at hsum_r
  have hback :=
    (hasLaw_map (X := (TauCeti.complexToRealEuclidean ι).symm) (by fun_prop)).comp hsum_r
  have hcomp : ((TauCeti.complexToRealEuclidean ι).symm ∘
      ((fun ω ↦ TauCeti.complexToRealEuclidean ι (X ω)) +
        fun ω ↦ TauCeti.complexToRealEuclidean ι (Y ω))) = X + Y := by
    ext ω i
    simp [← map_add]
  rw [hcomp, ← map_zero (TauCeti.complexToRealEuclidean ι),
    ← TauCeti.Probability.properComplexGaussianMeasure_def] at hback
  exact hback

private lemma iIndepFun_hasLaw_finset_sum_properComplexGaussian
    {Ω α ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {X : α → Ω → ι → ℂ} {C : α → Matrix ι ι ℂ}
    (hindep : iIndepFun X P) (s : Finset α)
    (hX : ∀ i ∈ s, HasLaw (X i) (TauCeti.Probability.properComplexGaussianMeasure 0 (C i)) P)
    (hC : ∀ i ∈ s, (C i).PosSemidef) :
    HasLaw (∑ i ∈ s, X i)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (∑ i ∈ s, C i)) P := by
  classical
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub : iIndepFun (fun i : s ↦ X i) P := hindep.precomp Subtype.val_injective
  have hsublaw : ∀ i : s,
      HasLaw (X i) (TauCeti.Probability.properComplexGaussianMeasure 0 (C i)) P :=
    fun i ↦ hX i i.2
  have key : ∀ t : Finset s,
      HasLaw (∑ i ∈ t, X (i : α))
        (TauCeti.Probability.properComplexGaussianMeasure 0 (∑ i ∈ t, C (i : α))) P := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, TauCeti.Probability.properComplexGaussianMeasure_zero]
        exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert i t hi ih =>
        have hind : IndepFun (∑ j ∈ t, X (j : α)) (X (i : α)) P :=
          hsub.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hsublaw j).aemeasurable) hi
        have hCt : (∑ j ∈ t, C (j : α)).PosSemidef :=
          Matrix.posSemidef_sum t fun j _ ↦ hC j j.2
        have hadd :=
          indepFun_hasLaw_add_properComplexGaussian hind.symm (hsublaw i) ih (hC i i.2) hCt
        simpa only [Finset.sum_insert hi] using hadd
  have hfun : (∑ i ∈ s, X i) = ∑ i : s, X (i : α) := (Finset.sum_coe_sort s X).symm
  rw [hfun, ← Finset.sum_coe_sort s C]
  exact key Finset.univ

/-- Distribution of the dechirped DFT bin vector `Z_{ℓ}[k]`: if the phase-rotated channel vectors
`ĥ_{g,ℓ} ~ 𝒞𝒩(0, β_{g,ℓ} I_{N_t})` and the DFT noise vector `W_{ℓ}[k] ~ 𝒞𝒩(0, σ^2 I_{N_t})`
are mutually independent, then `Z_{ℓ}[k] = √M ∑_{g ∈ 𝒰_k} ĥ_{g,ℓ} √p_g + W_{ℓ}[k]` is centered
proper complex Gaussian with scalar covariance `ρ_{ℓ,k}(m) I_{N_t}`. -/
theorem hasLaw_dftBinVector_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (sys : LoRaSystem) (m : Fin sys.Nu → Fin sys.M)
    (l : Fin sys.L) (k : Fin sys.M)
    (hHat : Fin sys.Nu → Ω → Fin sys.Nt → ℂ) (W : Ω → Fin sys.Nt → ℂ)
    (hindep : iIndepFun (fun o : Option (Fin sys.Nu) ↦ Option.elim o W hHat) P)
    (hhHat : ∀ g : Fin sys.Nu,
      HasLaw (hHat g)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (Matrix.diagonal fun _ : Fin sys.Nt ↦ (sys.β g l : ℂ))) P)
    (hW : HasLaw W
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal fun _ : Fin sys.Nt ↦ (sys.σSq : ℂ))) P) :
    HasLaw
      (fun ω ↦ (Real.sqrt sys.M : ℂ) •
        (∑ g ∈ activeUsers m k, (Real.sqrt (sys.p g) : ℂ) • hHat g ω) + W ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal fun _ : Fin sys.Nt ↦ (expectedBinPower sys m l k : ℂ))) P := by
  classical
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let coeff : Fin sys.Nu → ℂ := fun g ↦ (Real.sqrt sys.M : ℂ) * (Real.sqrt (sys.p g) : ℂ)
  let term : Option (Fin sys.Nu) → Ω → Fin sys.Nt → ℂ :=
    fun o ↦ Option.elim o W (fun g ω ↦ coeff g • hHat g ω)
  have hindep_term : iIndepFun term P := by
    have hcomp :
        iIndepFun (fun o ω ↦ Option.elim o (Option.elim o W hHat ω)
          (fun g ↦ coeff g • Option.elim o W hHat ω)) P :=
      hindep.comp (g := fun o z ↦ Option.elim o z (fun g ↦ coeff g • z)) fun o ↦ by
        cases o with
        | none => exact measurable_id
        | some g => exact (continuous_const_smul (coeff g)).measurable
    have heq :
        (fun o ω ↦ Option.elim o (Option.elim o W hHat ω)
          (fun g ↦ coeff g • Option.elim o W hHat ω)) = term := by
      ext o ω a
      cases o <;> rfl
    rwa [heq] at hcomp
  let covG : Fin sys.Nu → Matrix (Fin sys.Nt) (Fin sys.Nt) ℂ :=
    fun g ↦ Matrix.diagonal fun _ ↦ (((sys.M : ℝ) * sys.p g * sys.β g l : ℝ) : ℂ)
  have hterm_g : ∀ g ∈ activeUsers m k,
      HasLaw (fun ω ↦ coeff g • hHat g ω)
        (TauCeti.Probability.properComplexGaussianMeasure 0 (covG g)) P := by
    intro g _
    have hC_g : (Matrix.diagonal fun _ : Fin sys.Nt ↦ (sys.β g l : ℂ)).PosSemidef :=
      posSemidef_diagonal_ofReal fun _ ↦ (sys.hβ g l).le
    have hsmul := hasLaw_smul_properComplexGaussian (hhHat g) hC_g (coeff g)
    have hcoeff_sq : coeff g * star (coeff g) = (((sys.M : ℝ) * sys.p g : ℝ) : ℂ) := by
      have hM_nonneg : (0 : ℝ) ≤ sys.M := Nat.cast_nonneg sys.M
      have hp_nonneg : 0 ≤ sys.p g := sys.hp g
      dsimp [coeff]
      rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      have h1 : (Real.sqrt sys.M : ℂ) * (Real.sqrt sys.M : ℂ) = (sys.M : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hM_nonneg
      have h2 : (Real.sqrt (sys.p g) : ℂ) * (Real.sqrt (sys.p g) : ℂ) = (sys.p g : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hp_nonneg
      calc
        (Real.sqrt sys.M : ℂ) * (Real.sqrt (sys.p g) : ℂ) *
            ((Real.sqrt sys.M : ℂ) * (Real.sqrt (sys.p g) : ℂ))
          = ((Real.sqrt sys.M : ℂ) * (Real.sqrt sys.M : ℂ)) *
              ((Real.sqrt (sys.p g) : ℂ) * (Real.sqrt (sys.p g) : ℂ)) := by ring
        _ = (sys.M : ℂ) * (sys.p g : ℂ) := by rw [h1, h2]
        _ = (((sys.M : ℝ) * sys.p g : ℝ) : ℂ) := by push_cast; rfl
    have hcov_eq :
        (coeff g * star (coeff g)) • (Matrix.diagonal fun _ : Fin sys.Nt ↦ (sys.β g l : ℂ)) =
          covG g := by
      rw [hcoeff_sq]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [covG, smul_eq_mul]
      · simp [covG, hab]
    rwa [hcov_eq] at hsmul
  have hindep_h : iIndepFun (fun g ω ↦ coeff g • hHat g ω) P :=
    hindep_term.precomp fun (_ _ : Fin sys.Nu) h ↦ Option.some.inj h
  have hsum_h :
      HasLaw (∑ g ∈ activeUsers m k, fun ω ↦ coeff g • hHat g ω)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (∑ g ∈ activeUsers m k, covG g)) P :=
    iIndepFun_hasLaw_finset_sum_properComplexGaussian hindep_h (activeUsers m k) hterm_g
      fun g _ ↦ posSemidef_diagonal_ofReal fun _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg sys.M) (sys.hp g)) (sys.hβ g l).le
  have hindep_sum_W :
      IndepFun (∑ g ∈ activeUsers m k, fun ω ↦ coeff g • hHat g ω) W P := by
    let sOpt : Finset (Option (Fin sys.Nu)) := (activeUsers m k).image Option.some
    have hnotMem : (none : Option (Fin sys.Nu)) ∉ sOpt := by
      simp [sOpt]
    have hmeas : ∀ o : Option (Fin sys.Nu), AEMeasurable (term o) P := by
      intro o
      cases o with
      | none => exact hW.aemeasurable
      | some g =>
          exact ((continuous_const_smul (coeff g)).measurable.comp_aemeasurable
            (hhHat g).aemeasurable)
    have hInd := hindep_term.indepFun_finsetSum_of_notMem₀ hmeas hnotMem
    have hsum_eq : (∑ o ∈ sOpt, term o) = ∑ g ∈ activeUsers m k, fun ω ↦ coeff g • hHat g ω := by
      dsimp [sOpt]
      rw [Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h)]
      rfl
    rwa [hsum_eq] at hInd
  have hC_sum : (∑ g ∈ activeUsers m k, covG g).PosSemidef :=
    Matrix.posSemidef_sum (activeUsers m k) fun g _ ↦
      posSemidef_diagonal_ofReal fun _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg sys.M) (sys.hp g)) (sys.hβ g l).le
  have hC_W : (Matrix.diagonal fun _ : Fin sys.Nt ↦ (sys.σSq : ℂ)).PosSemidef :=
    posSemidef_diagonal_ofReal fun _ ↦ sys.hσSq.le
  have htotal := indepFun_hasLaw_add_properComplexGaussian hindep_sum_W hsum_h hW hC_sum hC_W
  have hfun_eq :
      ((∑ g ∈ activeUsers m k, fun ω ↦ coeff g • hHat g ω) + W) =
        fun ω ↦ (Real.sqrt sys.M : ℂ) •
          (∑ g ∈ activeUsers m k, (Real.sqrt (sys.p g) : ℂ) • hHat g ω) + W ω := by
    ext ω a
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    ring
  have hcov_total :
      (∑ g ∈ activeUsers m k, covG g) + (Matrix.diagonal fun _ : Fin sys.Nt ↦ (sys.σSq : ℂ)) =
        Matrix.diagonal fun _ : Fin sys.Nt ↦ (expectedBinPower sys m l k : ℂ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [expectedBinPower_def]
      simp only [Matrix.add_apply, Matrix.sum_apply, covG, Matrix.diagonal_apply_eq]
      push_cast
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      ring
    · simp [Matrix.sum_apply, covG, hab]
  rwa [hfun_eq, hcov_total] at htotal

private noncomputable def dechirpedDftRow {M : ℕ} (k : Fin M) : Matrix Unit (Fin M) ℂ :=
  Matrix.of fun _ n ↦
    (1 / (Real.sqrt M : ℂ)) * star (loraBaseChirp M n) *
      Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (M : ℂ)))

private lemma dechirpedDftRow_mulVec {M : ℕ} (y : Fin M → ℂ) (k : Fin M) :
    (dechirpedDftRow k *ᵥ y) () = dftBin M (dechirpedSignal M y) k := by
  rw [dftBin_def, Finset.mul_sum]
  simp only [dechirpedDftRow, Matrix.mulVec, dotProduct, Matrix.of_apply, dechirpedSignal_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma dechirpedDftRow_mul_conjTranspose {M : ℕ} (hM : 0 < M) (k : Fin M) :
    dechirpedDftRow k * (dechirpedDftRow k)ᴴ = (1 : Matrix Unit Unit ℂ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  ext _ _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dechirpedDftRow, Matrix.of_apply,
    Matrix.one_apply_eq]
  have hterm : ∀ n : Fin M,
      (1 / (Real.sqrt M : ℂ)) * star (loraBaseChirp M n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (M : ℂ))) *
        star ((1 / (Real.sqrt M : ℂ)) * star (loraBaseChirp M n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (M : ℂ)))) =
        1 / (M : ℂ) := by
    intro n
    have hnorm_chirp : loraBaseChirp M n * star (loraBaseChirp M n) = 1 :=
      loraBaseChirp_mul_star M n
    have hexp_norm :
        Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (M : ℂ))) *
          star (Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (M : ℂ)))) = 1 := by
      have hre :
          -2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (k : ℂ) / (M : ℂ)) =
            ((-2 * Real.pi * ((n : ℝ) * (k : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hre, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]
      norm_num
    have hM_sq : (Real.sqrt M : ℂ) * (Real.sqrt M : ℂ) = (M : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hM_pos.le
    calc
      (1 / (Real.sqrt M : ℂ)) * star (loraBaseChirp M n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (M : ℂ))) *
        star ((1 / (Real.sqrt M : ℂ)) * star (loraBaseChirp M n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (M : ℂ))))
        = (1 / (Real.sqrt M : ℂ)) * star ((1 / (Real.sqrt M : ℂ))) *
            (loraBaseChirp M n * star (loraBaseChirp M n)) *
            (Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (M : ℂ))) *
              star (Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (M : ℂ))))) := by
          simp only [star_mul, star_star]
          ring
      _ = (1 / ((Real.sqrt M : ℂ) * (Real.sqrt M : ℂ))) * 1 * 1 := by
          rw [hnorm_chirp, hexp_norm, RCLike.star_def, map_div₀, map_one, Complex.conj_ofReal]
          ring
      _ = 1 / (M : ℂ) := by rw [hM_sq]; ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_ne' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM_ne']

/-- Unitary preservation of centered proper complex Gaussian AWGN under dechirping and the
normalized `M`-point DFT: if the time-domain antenna-wise noise vectors `w_a ~ 𝒞𝒩(0, σ^2 I_M)`
are mutually independent across `a : Fin N_t`, then the dechirped DFT noise vector
`a ↦ dftBin M (dechirpedSignal M (w a)) k` has law `𝒞𝒩(0, σ^2 I_{N_t})`. -/
theorem hasLaw_dftBin_dechirped_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M Nt : ℕ} (hM : 0 < M) {σSq : ℝ} (hσSq : 0 ≤ σSq)
    (w : Fin Nt → Ω → Fin M → ℂ) (hindep : iIndepFun w P)
    (hw : ∀ a : Fin Nt,
      HasLaw (w a)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (Matrix.diagonal fun _ : Fin M ↦ (σSq : ℂ))) P)
    (k : Fin M) :
    HasLaw (fun ω a ↦ dftBin M (dechirpedSignal M (w a ω)) k)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal fun _ : Fin Nt ↦ (σSq : ℂ))) P := by
  classical
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Wvec : Fin Nt → Ω → Fin Nt → ℂ := fun a ω b ↦
    if a = b then dftBin M (dechirpedSignal M (w a ω)) k else 0
  have hindep_Wvec : iIndepFun Wvec P := by
    have hcomp := hindep.comp
      (g := fun a (z : Fin M → ℂ) (b : Fin Nt) ↦
        if a = b then dftBin M (dechirpedSignal M z) k else 0)
      (fun a ↦ by
        refine Measurable.of_eval fun b ↦ ?_
        split_ifs
        · have hfun : (fun z : Fin M → ℂ ↦ dftBin M (dechirpedSignal M z) k) =
              fun z ↦ (dechirpedDftRow k *ᵥ z) () :=
            funext fun z ↦ (dechirpedDftRow_mulVec z k).symm
          rw [hfun]
          exact ((continuous_apply ()).comp
            (Continuous.matrix_mulVec continuous_const continuous_id)).measurable
        · exact measurable_const)
    exact hcomp
  have hC_M : (Matrix.diagonal fun _ : Fin M ↦ (σSq : ℂ)).PosSemidef :=
    posSemidef_diagonal_ofReal fun _ ↦ hσSq
  have hrow_law : ∀ a : Fin Nt,
      HasLaw (fun ω (_ : Unit) ↦ dftBin M (dechirpedSignal M (w a ω)) k)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ))) P := by
    intro a
    have haff := (hw a).affine_properComplexGaussianMeasure hC_M (dechirpedDftRow k) 0
    have hfun : (fun ω ↦ dechirpedDftRow k *ᵥ w a ω + 0) =
        fun ω (_ : Unit) ↦ dftBin M (dechirpedSignal M (w a ω)) k := by
      ext ω u
      cases u
      simp only [Pi.add_apply, Pi.zero_apply, add_zero]
      exact dechirpedDftRow_mulVec (w a ω) k
    have hmean : dechirpedDftRow k *ᵥ (0 : Fin M → ℂ) + 0 = 0 := by simp
    have hcov :
        dechirpedDftRow k * (Matrix.diagonal fun _ : Fin M ↦ (σSq : ℂ)) * (dechirpedDftRow k)ᴴ =
          Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ) := by
      have hdiag : (Matrix.diagonal fun _ : Fin M ↦ (σSq : ℂ)) =
          (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        dechirpedDftRow_mul_conjTranspose hM k]
      ext _ _; simp
    rwa [hfun, hmean, hcov] at haff
  let emb : Fin Nt → Matrix (Fin Nt) Unit ℂ := fun a ↦
    Matrix.of fun b _ ↦ if a = b then (1 : ℂ) else 0
  let diagVec : Fin Nt → Fin Nt → ℝ := fun a b ↦ if a = b then σSq else 0
  have hWvec_law : ∀ a : Fin Nt,
      HasLaw (Wvec a)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (Matrix.diagonal fun b : Fin Nt ↦ (diagVec a b : ℂ))) P := by
    intro a
    have hC1 : (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)).PosSemidef :=
      posSemidef_diagonal_ofReal fun _ ↦ hσSq
    have haff := (hrow_law a).affine_properComplexGaussianMeasure hC1 (emb a) 0
    have hfun :
        (fun ω ↦ emb a *ᵥ (fun _ : Unit ↦ dftBin M (dechirpedSignal M (w a ω)) k) + 0) =
          Wvec a := by
      ext ω b
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, emb,
        Matrix.of_apply, Fintype.univ_punit, Finset.sum_singleton, Wvec]
      split_ifs <;> simp
    have hmean : emb a *ᵥ (0 : Unit → ℂ) + 0 = 0 := by simp
    have hcov :
        emb a * (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)) * (emb a)ᴴ =
          Matrix.diagonal fun b : Fin Nt ↦ (diagVec a b : ℂ) := by
      ext b₁ b₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, emb, Matrix.of_apply,
        Fintype.univ_punit, Finset.sum_singleton, Matrix.diagonal_apply, diagVec]
      by_cases h12 : b₁ = b₂
      · subst h12
        by_cases hb : a = b₁ <;> simp [hb]
      · simp only [h12, ↓reduceIte]
        by_cases hb1 : a = b₁
        · subst hb1; simp [h12]
        · simp [hb1]
    rwa [hfun, hmean, hcov] at haff
  have hsum_law := iIndepFun_hasLaw_finset_sum_properComplexGaussian hindep_Wvec Finset.univ
    (fun a _ ↦ hWvec_law a) (fun a _ ↦
      posSemidef_diagonal_ofReal (v := diagVec a) fun b ↦ by
        dsimp [diagVec]; split_ifs <;> [exact hσSq; exact le_rfl])
  have hsum_fun : (∑ a ∈ Finset.univ, Wvec a) =
      fun ω b ↦ dftBin M (dechirpedSignal M (w b ω)) k := by
    ext ω b
    simp [Wvec, Finset.sum_apply, eq_comm]
  have hsum_cov :
      (∑ a ∈ Finset.univ, Matrix.diagonal fun b : Fin Nt ↦ (diagVec a b : ℂ)) =
        Matrix.diagonal fun _ : Fin Nt ↦ (σSq : ℂ) := by
    ext b₁ b₂
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, diagVec]
    by_cases h12 : b₁ = b₂
    · subst h12
      simp only [↓reduceIte, apply_ite Complex.ofReal, Complex.ofReal_zero]
      simp [Finset.mem_univ]
    · simp [h12]
  rwa [hsum_fun, hsum_cov] at hsum_law

/-- End-to-end distribution of the dechirped DFT bin vector `Z_{ℓ}[k]` directly from time-domain
received signal `receivedSignal`: given mutually independent channel vectors
`h_{g,ℓ} ~ 𝒞𝒩(0, β_{g,ℓ} I_{N_t})` and time-domain AWGN vectors `w_{ℓ,a} ~ 𝒞𝒩(0, σ^2 I_M)`,
`a ↦ dftBin sys.M (dechirpedSignal sys.M (receivedSignal sys (h · · · ω) (w · · · ω) m l a)) k`
has law `𝒞𝒩(0, ρ_{ℓ,k}(m) I_{N_t})`. -/
theorem hasLaw_receivedDftBinVector_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (sys : LoRaSystem) (m : Fin sys.Nu → Fin sys.M)
    (l : Fin sys.L) (k : Fin sys.M)
    (h : Fin sys.Nu → Ω → Fin sys.Nt → ℂ)
    (w : Fin sys.Nt → Ω → Fin sys.M → ℂ)
    (hindep_h : ∀ g : Fin sys.Nu,
      HasLaw (h g)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (Matrix.diagonal fun _ : Fin sys.Nt ↦ (sys.β g l : ℂ))) P)
    (hindep_w : iIndepFun w P)
    (hw : ∀ a : Fin sys.Nt,
      HasLaw (w a)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (Matrix.diagonal fun _ : Fin sys.M ↦ (sys.σSq : ℂ))) P)
    (hindep_all : iIndepFun
      (fun o : Option (Fin sys.Nu) ↦
        Option.elim o (fun ω a ↦ dftBin sys.M (dechirpedSignal sys.M (w a ω)) k)
          (fun g ω a ↦ phaseRotatedChannel sys.M (h g ω a) (m g))) P) :
    HasLaw
      (fun ω a ↦ dftBin sys.M (dechirpedSignal sys.M
        (receivedSignal sys (fun g _ a' ↦ h g ω a') (fun _ a' ↦ w a' ω) m l a)) k)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal fun _ : Fin sys.Nt ↦ (expectedBinPower sys m l k : ℂ))) P := by
  have _ : IsProbabilityMeasure P := hindep_all.isProbabilityMeasure
  have hW_law :
      HasLaw (fun ω a ↦ dftBin sys.M (dechirpedSignal sys.M (w a ω)) k)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (Matrix.diagonal fun _ : Fin sys.Nt ↦ (sys.σSq : ℂ))) P :=
    hasLaw_dftBin_dechirped_noise sys.hM sys.hσSq.le w hindep_w hw k
  have hhHat_law : ∀ g : Fin sys.Nu,
      HasLaw (fun ω a ↦ phaseRotatedChannel sys.M (h g ω a) (m g))
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (Matrix.diagonal fun _ : Fin sys.Nt ↦ (sys.β g l : ℂ))) P := by
    intro g
    have hrot := hasLaw_phaseRotated_properComplexGaussian (hindep_h g)
      (norm_loraBaseChirp sys.M (m g))
    have hfun : (fun ω a ↦ phaseRotatedChannel sys.M (h g ω a) (m g)) =
        fun ω ↦ loraBaseChirp sys.M (m g) • h g ω := by
      ext ω a
      rw [phaseRotatedChannel_def, Pi.smul_apply, smul_eq_mul, mul_comm]
    rwa [hfun]
  have hmain := hasLaw_dftBinVector_properComplexGaussian sys m l k
    (fun g ω a ↦ phaseRotatedChannel sys.M (h g ω a) (m g))
    (fun ω a ↦ dftBin sys.M (dechirpedSignal sys.M (w a ω)) k)
    hindep_all hhHat_law hW_law
  have heq :
      (fun ω ↦ (Real.sqrt sys.M : ℂ) •
        (∑ g ∈ activeUsers m k, (Real.sqrt (sys.p g) : ℂ) •
          fun a ↦ phaseRotatedChannel sys.M (h g ω a) (m g)) +
          fun a ↦ dftBin sys.M (dechirpedSignal sys.M (w a ω)) k) =
      fun ω a ↦ dftBin sys.M (dechirpedSignal sys.M
        (receivedSignal sys (fun g _ a' ↦ h g ω a') (fun _ a' ↦ w a' ω) m l a)) k := by
    ext ω a
    rw [dftBin_dechirpedSignal sys (fun g _ a' ↦ h g ω a') (fun _ a' ↦ w a' ω) m l a k]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    ring
  rwa [heq] at hmain

/-! ### Received Bin Power Distribution (`Eq. (9)`) -/

/-- Total received power `r_{ℓ,k} = Z_{ℓ}^H[k] Z_{ℓ}[k] = ∑_{a=0}^{N_t - 1} ‖Z_{ℓ,a}[k]‖^2`
across the `N_t` antennas at GW `ℓ` and frequency bin `k`. -/
noncomputable def binPower {Nt : ℕ} (Z : Fin Nt → ℂ) : ℝ :=
  ∑ a : Fin Nt, ‖Z a‖ ^ 2

/-- Unfolding lemma for `binPower`. -/
lemma binPower_def {Nt : ℕ} (Z : Fin Nt → ℂ) :
    binPower Z = ∑ a : Fin Nt, ‖Z a‖ ^ 2 := by
  unfold binPower
  rfl

/-- Non-negativity of `binPower`. -/
lemma binPower_nonneg {Nt : ℕ} (Z : Fin Nt → ℂ) : 0 ≤ binPower Z := by
  rw [binPower_def]
  exact Finset.sum_nonneg fun a _ ↦ sq_nonneg _

@[fun_prop]
private lemma measurable_binPower {Nt : ℕ} : Measurable (binPower (Nt := Nt)) := by
  unfold binPower
  fun_prop

private noncomputable def headTailComplexCLM (n : ℕ) :
    EuclideanSpace ℝ ((Fin (n + 2)) ⊕ (Fin (n + 2))) →L[ℝ]
      (Fin 2 → ℝ) × (((Fin (n + 1)) ⊕ (Fin (n + 1))) → ℝ) where
  toFun x :=
    (fun k : Fin 2 ↦ if k = 0 then x (Sum.inl 0) else x (Sum.inr 0),
     Sum.elim (fun a : Fin (n + 1) ↦ x (Sum.inl a.succ))
       (fun a : Fin (n + 1) ↦ x (Sum.inr a.succ)))
  map_add' x y := by
    refine Prod.ext (funext fun k ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases k <;> rfl
    · cases i <;> rfl
  map_smul' r x := by
    refine Prod.ext (funext fun k ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases k <;> rfl
    · cases i <;> rfl
  cont := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun k ↦ ?_
      split_ifs <;> exact (EuclideanSpace.proj _).continuous
    · refine continuous_pi fun i ↦ ?_
      cases i <;> exact (EuclideanSpace.proj _).continuous

private lemma indepFun_eval_zero_comp_succ_properComplexGaussian_of_diagonal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Z : Ω → Fin (n + 2) → ℂ} {ρ : ℝ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal fun _ : Fin (n + 2) ↦ (ρ : ℂ))) P)
    (hρ : 0 ≤ ρ) :
    IndepFun (fun ω ↦ Z ω 0) (fun ω ↦ Z ω ∘ Fin.succ) P := by
  have _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let C : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.diagonal fun _ ↦ (ρ : ℂ)
  have hC : C.PosSemidef := posSemidef_diagonal_ofReal fun _ ↦ hρ
  let μ := multivariateGaussian
    (TauCeti.complexToRealEuclidean (Fin (n + 2)) 0)
    (TauCeti.Probability.complexGaussianRealCovariance C)
  have hS := (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C).2 hC
  have hgauss : HasGaussianLaw (headTailComplexCLM n) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map (headTailComplexCLM n)
  have hind_pair : IndepFun
      (fun x : EuclideanSpace ℝ ((Fin (n + 2)) ⊕ (Fin (n + 2))) ↦ (headTailComplexCLM n x).1)
      (fun x : EuclideanSpace ℝ ((Fin (n + 2)) ⊕ (Fin (n + 2))) ↦ (headTailComplexCLM n x).2)
      μ := by
    refine HasGaussianLaw.indepFun_of_covariance_eval hgauss fun a b ↦ ?_
    fin_cases a <;> cases b
    · rename_i j
      have hne : (0 : Fin (n + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [headTailComplexCLM, μ, C, hne] using
        covariance_eval_multivariateGaussian hS (Sum.inl 0) (Sum.inl j.succ)
    · rename_i j
      have hne : (0 : Fin (n + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [headTailComplexCLM, μ, C, hne] using
        covariance_eval_multivariateGaussian hS (Sum.inl 0) (Sum.inr j.succ)
    · rename_i j
      have hne : (0 : Fin (n + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [headTailComplexCLM, μ, C, hne] using
        covariance_eval_multivariateGaussian hS (Sum.inr 0) (Sum.inl j.succ)
    · rename_i j
      have hne : (0 : Fin (n + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [headTailComplexCLM, μ, C, hne] using
        covariance_eval_multivariateGaussian hS (Sum.inr 0) (Sum.inr j.succ)
  let toComplex : (Fin 2 → ℝ) → ℂ := fun v ↦ (v 0 : ℂ) + v 1 * Complex.I
  let tailToComplex : (((Fin (n + 1)) ⊕ (Fin (n + 1))) → ℝ) → (Fin (n + 1) → ℂ) :=
    fun v ↦ (TauCeti.complexToRealEuclidean (Fin (n + 1))).symm (WithLp.toLp 2 v)
  have hmeas_toComplex : Measurable toComplex := by fun_prop
  have hmeas_tailToComplex : Measurable tailToComplex :=
    (TauCeti.complexToRealEuclidean (Fin (n + 1))).symm.continuous.measurable.comp
      (PiLp.continuous_toLp 2 _).measurable
  have hind_c : IndepFun
      (fun x : EuclideanSpace ℝ ((Fin (n + 2)) ⊕ (Fin (n + 2))) ↦
        toComplex (headTailComplexCLM n x).1)
      (fun x : EuclideanSpace ℝ ((Fin (n + 2)) ⊕ (Fin (n + 2))) ↦
        tailToComplex (headTailComplexCLM n x).2) μ :=
    hind_pair.comp hmeas_toComplex hmeas_tailToComplex
  have hmeas_headTail : Measurable (headTailComplexCLM n) :=
    (headTailComplexCLM n).continuous.measurable
  have hmap : P.map (fun ω ↦ (Z ω 0, Z ω ∘ Fin.succ)) =
      μ.map (fun x ↦ (toComplex (headTailComplexCLM n x).1,
        tailToComplex (headTailComplexCLM n x).2)) := by
    have hZ_eq : P.map Z = μ.map (TauCeti.complexToRealEuclidean (Fin (n + 2))).symm :=
      hZ.map_eq.trans (TauCeti.Probability.properComplexGaussianMeasure_def 0 C)
    have hcomp1 : (fun ω ↦ (Z ω 0, Z ω ∘ Fin.succ)) =
        (fun z : Fin (n + 2) → ℂ ↦ (z 0, z ∘ Fin.succ)) ∘ Z := rfl
    rw [hcomp1, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable, hZ_eq,
      Measure.map_map (by fun_prop)
        (TauCeti.complexToRealEuclidean (Fin (n + 2))).symm.continuous.measurable]
    congr 1
    funext x
    ext
    · simp [toComplex, headTailComplexCLM, TauCeti.complexToRealEuclidean_symm_apply]
    · simp [tailToComplex, headTailComplexCLM, TauCeti.complexToRealEuclidean_symm_apply]
  have h_prod : IndepFun (fun p : ℂ × (Fin (n + 1) → ℂ) ↦ p.1)
      (fun p : ℂ × (Fin (n + 1) → ℂ) ↦ p.2)
      (P.map (fun ω ↦ (Z ω 0, Z ω ∘ Fin.succ))) := by
    rw [hmap, indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have h_ind_map := (indepFun_iff_map_prod_eq_prod_map_map
      (hmeas_toComplex.comp ((headTailComplexCLM n).continuous.measurable.fst)).aemeasurable
      (hmeas_tailToComplex.comp ((headTailComplexCLM n).continuous.measurable.snd)).aemeasurable).1
      hind_c
    have hpair_meas : Measurable (fun p : (Fin 2 → ℝ) ×
        (((Fin (n + 1)) ⊕ (Fin (n + 1))) → ℝ) ↦
        (toComplex p.1, tailToComplex p.2)) :=
      (hmeas_toComplex.comp measurable_fst).prodMk (hmeas_tailToComplex.comp measurable_snd)
    have hcomp_eq : (fun x ↦ (toComplex (headTailComplexCLM n x).1,
        tailToComplex (headTailComplexCLM n x).2)) =
        (fun p : (Fin 2 → ℝ) × (((Fin (n + 1)) ⊕ (Fin (n + 1))) → ℝ) ↦
          (toComplex p.1, tailToComplex p.2)) ∘ headTailComplexCLM n := rfl
    rw [hcomp_eq,
      Measure.map_map measurable_fst (hpair_meas.comp hmeas_headTail),
      Measure.map_map measurable_snd (hpair_meas.comp hmeas_headTail)]
    simpa [Function.comp_def] using h_ind_map
  have hsucc_meas : Measurable fun z : Fin (n + 2) → ℂ ↦ z ∘ Fin.succ := by fun_prop
  exact (indepFun_iff_map_prod_eq_prod_map_map (hZ.aemeasurable.eval 0)
    (hsucc_meas.comp_aemeasurable hZ.aemeasurable)).2 (by
    have hmeas_pair : AEMeasurable (fun ω ↦ (Z ω 0, Z ω ∘ Fin.succ)) P :=
      (hZ.aemeasurable.eval 0).prodMk (hsucc_meas.comp_aemeasurable hZ.aemeasurable)
    have h_eq := (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).1 h_prod
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmeas_pair,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hmeas_pair] at h_eq
    simpa [Function.comp_def] using h_eq)

/-- If `Z ~ 𝒞𝒩(0, ρ I_{N_t})` with `0 < N_t` and `0 < ρ`, then the total received bin power
`binPower Z = ∑_{a=0}^{N_t - 1} ‖Z_a‖^2` has Erlang / Gamma law `gammaMeasure N_t ρ⁻¹`. -/
theorem hasLaw_binPower_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Nt : ℕ} (hNt : 0 < Nt) {ρ : ℝ} (hρ : 0 < ρ) {Z : Ω → Fin Nt → ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal fun _ : Fin Nt ↦ (ρ : ℂ))) P) :
    HasLaw (fun ω ↦ binPower (Z ω)) (ProbabilityTheory.gammaMeasure (Nt : ℝ) ρ⁻¹) P := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNt.ne'
  induction n with
  | zero =>
      have hC : (Matrix.diagonal fun _ : Fin 1 ↦ (ρ : ℂ)).PosSemidef :=
        posSemidef_diagonal_ofReal fun _ ↦ hρ.le
      have h0 := hasLaw_normSq_properComplexGaussian hZ hC 0 (by simp [hρ])
      have heq : (fun ω ↦ binPower (Z ω)) = fun ω ↦ ‖Z ω 0‖ ^ 2 := by
        ext ω
        simp [binPower_def]
      rw [heq]
      simpa only [Matrix.diagonal_apply_eq, Complex.ofReal_re, Nat.cast_one, expMeasure] using h0
  | succ n ih =>
      have hC : (Matrix.diagonal fun _ : Fin (n + 2) ↦ (ρ : ℂ)).PosSemidef :=
        posSemidef_diagonal_ofReal fun _ ↦ hρ.le
      have h0 : HasLaw (fun ω ↦ ‖Z ω 0‖ ^ 2) (ProbabilityTheory.gammaMeasure 1 ρ⁻¹) P := by
        have h := hasLaw_normSq_properComplexGaussian hZ hC 0 (by simp [hρ])
        simpa only [Matrix.diagonal_apply_eq, Complex.ofReal_re, expMeasure] using h
      have hZ_tail : HasLaw (fun ω ↦ Z ω ∘ Fin.succ)
          (TauCeti.Probability.properComplexGaussianMeasure 0
            (Matrix.diagonal fun _ : Fin (n + 1) ↦ (ρ : ℂ))) P := by
        have hcomp := hZ.comp_properComplexGaussianMeasure hC Fin.succ
        have hsub : ((Matrix.diagonal fun _ : Fin (n + 2) ↦ (ρ : ℂ)).submatrix Fin.succ Fin.succ) =
            Matrix.diagonal fun _ : Fin (n + 1) ↦ (ρ : ℂ) := by
          ext a b
          by_cases hab : a = b <;> simp [hab]
        rw [hsub] at hcomp
        exact hcomp
      have htail : HasLaw (fun ω ↦ binPower (Z ω ∘ Fin.succ))
          (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) ρ⁻¹) P :=
        ih (Nat.succ_pos n) hZ_tail
      have hind_vec : IndepFun (fun ω ↦ Z ω 0) (fun ω ↦ Z ω ∘ Fin.succ) P :=
        indepFun_eval_zero_comp_succ_properComplexGaussian_of_diagonal hZ hρ.le
      have hind_pow : IndepFun (fun ω ↦ ‖Z ω 0‖ ^ 2) (fun ω ↦ binPower (Z ω ∘ Fin.succ)) P :=
        hind_vec.comp (continuous_norm.measurable.pow_const 2) measurable_binPower
      have hadd := hind_pow.hasLaw_add h0 htail
      rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure (by norm_num) (by positivity)
        (inv_pos.mpr hρ)] at hadd
      have hsum_eq :
          ((fun ω ↦ ‖Z ω 0‖ ^ 2) + fun ω ↦ binPower (Z ω ∘ Fin.succ)) =
            fun ω ↦ binPower (Z ω) := by
        ext ω
        simp [binPower_def, Fin.sum_univ_succ]
      have hparam : (1 : ℝ) + ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
        push_cast
        ring
      rwa [hsum_eq, hparam] at hadd

/-- Scaled received bin power `(2 / ρ) * r_{ℓ,k}` follows a chi-squared distribution with `2 N_t`
degrees of freedom. -/
theorem hasLaw_binPower_chiSquaredMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Nt : ℕ} (hNt : 0 < Nt) {ρ : ℝ} (hρ : 0 < ρ) {Z : Ω → Fin Nt → ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal fun _ : Fin Nt ↦ (ρ : ℂ))) P) :
    HasLaw (fun ω ↦ (2 / ρ) * binPower (Z ω))
      (TauCeti.Probability.chiSquaredMeasure (2 * (Nt : ℝ))) P := by
  have hgamma := hasLaw_binPower_gammaMeasure hNt hρ hZ
  have hmap :=
    (hasLaw_map (X := fun x : ℝ ↦ (2 / ρ) * x) (by fun_prop)).comp hgamma
  rw [TauCeti.Probability.gammaMeasure_map_const_mul (div_pos (by norm_num) hρ)] at hmap
  have hrate : ρ⁻¹ / (2 / ρ) = 1 / 2 := by
    field_simp [hρ.ne']
  have hdeg : (2 * (Nt : ℝ)) / 2 = (Nt : ℝ) := by ring
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by positivity), hdeg, ← hrate]
  exact hmap

/-- Probability density function `f(r_{ℓ,k})` of the received bin power `r_{ℓ,k}` with `N_t`
antennas and expected per-antenna power `ρ`. -/
noncomputable def binPowerPDF (Nt : ℕ) (ρ r : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal (Nt : ℝ) ρ⁻¹ r

/-- Unfolding lemma for `binPowerPDF`. -/
lemma binPowerPDF_def (Nt : ℕ) (ρ r : ℝ) :
    binPowerPDF Nt ρ r = ProbabilityTheory.gammaPDFReal (Nt : ℝ) ρ⁻¹ r := by
  unfold binPowerPDF
  rfl

/-- Closed-form expression `f(r) = (1 / (ρ^{N_t} (N_t - 1)!)) r^{N_t - 1} exp(-r / ρ)` for
`1 ≤ N_t`, `0 < ρ`, and `0 ≤ r`. -/
theorem binPowerPDF_eq {Nt : ℕ} (hNt : 1 ≤ Nt) {ρ r : ℝ} (hr : 0 ≤ r) :
    binPowerPDF Nt ρ r =
      (1 / (ρ ^ Nt * ((Nt - 1).factorial : ℝ))) * r ^ (Nt - 1) * Real.exp (-r / ρ) := by
  rw [binPowerPDF_def, TauCeti.Probability.gammaPDFReal_nat_eq hNt hr]
  have hpow : (ρ⁻¹) ^ Nt / ((Nt - 1).factorial : ℝ) =
      1 / (ρ ^ Nt * ((Nt - 1).factorial : ℝ)) := by
    rw [inv_pow, inv_eq_one_div, div_div]
  have hexp : -(ρ⁻¹ * r) = -r / ρ := by ring
  rw [hpow, hexp]

/-- Strict positivity of `binPowerPDF` for `1 ≤ N_t`, `0 < ρ`, and `0 < r`. -/
lemma binPowerPDF_pos {Nt : ℕ} (hNt : 1 ≤ Nt) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    0 < binPowerPDF Nt ρ r := by
  rw [binPowerPDF_def]
  exact ProbabilityTheory.gammaPDFReal_pos (by positivity) (inv_pos.mpr hρ) hr

/-- Under `Z ~ 𝒞𝒩(0, ρ I_{N_t})` with `0 < N_t` and `0 < ρ`, `binPower Z` admits a Lebesgue
probability density. -/
theorem hasPDF_binPower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Nt : ℕ} (hNt : 0 < Nt) {ρ : ℝ} (hρ : 0 < ρ) {Z : Ω → Fin Nt → ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal fun _ : Fin Nt ↦ (ρ : ℂ))) P) :
    HasPDF (fun ω ↦ binPower (Z ω)) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_gammaMeasure (hasLaw_binPower_gammaMeasure hNt hρ hZ)

/-- The Lebesgue probability density of `binPower Z` for `Z ~ 𝒞𝒩(0, ρ I_{N_t})` agrees almost
everywhere with `ENNReal.ofReal (binPowerPDF Nt ρ r)`. -/
theorem pdf_binPower_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Nt : ℕ} (hNt : 0 < Nt) {ρ : ℝ} (hρ : 0 < ρ) {Z : Ω → Fin Nt → ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal fun _ : Fin Nt ↦ (ρ : ℂ))) P) :
    pdf (fun ω ↦ binPower (Z ω)) P =ᵐ[volume]
      fun r ↦ ENNReal.ofReal (binPowerPDF Nt ρ r) := by
  have hpdf := TauCeti.Probability.pdf_eq_gammaPDF_of_hasLaw_gammaMeasure
    (hasLaw_binPower_gammaMeasure hNt hρ hZ)
  filter_upwards [hpdf] with r hr
  rw [hr, binPowerPDF_def]
  rfl

/-! ### Strong Law of Large Numbers as `N_t → ∞` (`Eq. (8)`) -/

/-- Almost-sure convergence of the per-antenna average bin power `(1 / N_t) ∑_{a < N_t} ‖Z_a‖^2`
to `ρ` as `N_t → ∞` by the strong law of large numbers. -/
theorem tendsto_normalizedBinPower_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ : ℝ} (hρ : 0 < ρ) (Z : ℕ → Ω → Fin 1 → ℂ)
    (hindep : iIndepFun Z P)
    (hZ : ∀ a : ℕ, HasLaw (Z a)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal fun _ : Fin 1 ↦ (ρ : ℂ))) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ a ∈ Finset.range N, ‖Z a ω 0‖ ^ 2)
      Filter.atTop (nhds ρ) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hC : (Matrix.diagonal fun _ : Fin 1 ↦ (ρ : ℂ)).PosSemidef :=
    posSemidef_diagonal_ofReal fun _ ↦ hρ.le
  let X : ℕ → Ω → ℝ := fun a ω ↦ ‖Z a ω 0‖ ^ 2
  have hX_law : ∀ a : ℕ, HasLaw (X a) (ProbabilityTheory.expMeasure ρ⁻¹) P := by
    intro a
    have h := hasLaw_normSq_properComplexGaussian (hZ a) hC 0 (by simp [hρ])
    simpa only [Matrix.diagonal_apply_eq, Complex.ofReal_re] using h
  have hint_id : Integrable id (ProbabilityTheory.expMeasure ρ⁻¹) := by
    have h1 := TauCeti.Probability.integrable_pow_expMeasure (inv_pos.mpr hρ) 1
    exact h1.congr (Filter.Eventually.of_forall fun x ↦ by simp)
  have hint : Integrable (X 0) P := (hX_law 0).integrable hint_id
  have hindep_X : Pairwise fun a b ↦ IndepFun (X a) (X b) P := by
    intro a b hab
    exact (hindep.indepFun hab).comp
      ((continuous_norm.measurable.pow_const 2).comp (measurable_pi_apply 0))
      ((continuous_norm.measurable.pow_const 2).comp (measurable_pi_apply 0))
  have hident : ∀ a : ℕ, IdentDistrib (X a) (X 0) P P := fun a ↦
    { aemeasurable_fst := (hX_law a).aemeasurable
      aemeasurable_snd := (hX_law 0).aemeasurable
      map_eq := (hX_law a).map_eq.trans (hX_law 0).map_eq.symm }
  have hmean : P[X 0] = ρ := by
    rw [(hX_law 0).integral_eq, TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr hρ),
      inv_inv]
  have hslln := ProbabilityTheory.strong_law_ae X hint hindep_X hident
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  simpa only [X, smul_eq_mul, inv_eq_one_div] using hω

/-- Specialization of `tendsto_normalizedBinPower_ae` to LoRa frequency bin `(ℓ, k)` with
asymptotic per-antenna average power `ρ_{ℓ,k}(m) = M ∑_{g ∈ 𝒰_k} β_{g,ℓ} p_g + σ^2`. -/
theorem tendsto_loraBinPower_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (sys : LoRaSystem) (m : Fin sys.Nu → Fin sys.M) (l : Fin sys.L) (k : Fin sys.M)
    (Z : ℕ → Ω → Fin 1 → ℂ) (hindep : iIndepFun Z P)
    (hZ : ∀ a : ℕ, HasLaw (Z a)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal fun _ : Fin 1 ↦ (expectedBinPower sys m l k : ℂ))) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ a ∈ Finset.range N, ‖Z a ω 0‖ ^ 2)
      Filter.atTop (nhds (expectedBinPower sys m l k)) :=
  tendsto_normalizedBinPower_ae (expectedBinPower_pos sys m l k) Z hindep hZ

/-! ### Joint Likelihood, Log-Likelihood, and Non-Coherent ML Decision Rule (`Eqs. (10)–(12)`) -/

/-- Joint likelihood function `𝔏(r_1, ..., r_L | m) = ∏_{ℓ=1}^L ∏_{k=0}^{M-1} f(r_{ℓ,k})`
across all `L` gateways and `M` frequency bins. -/
noncomputable def jointLikelihood (sys : LoRaSystem) (r : Fin sys.L → Fin sys.M → ℝ)
    (m : Fin sys.Nu → Fin sys.M) : ℝ :=
  ∏ l : Fin sys.L, ∏ k : Fin sys.M, binPowerPDF sys.Nt (expectedBinPower sys m l k) (r l k)

/-- Unfolding lemma for `jointLikelihood`. -/
lemma jointLikelihood_def (sys : LoRaSystem) (r : Fin sys.L → Fin sys.M → ℝ)
    (m : Fin sys.Nu → Fin sys.M) :
    jointLikelihood sys r m =
      ∏ l : Fin sys.L, ∏ k : Fin sys.M,
        binPowerPDF sys.Nt (expectedBinPower sys m l k) (r l k) := by
  unfold jointLikelihood
  rfl

/-- Strict positivity of `jointLikelihood` when all observed bin powers `r_{ℓ,k}` are positive. -/
lemma jointLikelihood_pos {sys : LoRaSystem} {r : Fin sys.L → Fin sys.M → ℝ}
    (hr : ∀ l k, 0 < r l k) (m : Fin sys.Nu → Fin sys.M) :
    0 < jointLikelihood sys r m := by
  rw [jointLikelihood_def]
  refine Finset.prod_pos fun l _ ↦ Finset.prod_pos fun k _ ↦ ?_
  exact binPowerPDF_pos sys.hNt (expectedBinPower_pos sys m l k) (hr l k)

/-- Exact log-likelihood function `ln 𝔏(r_1, ..., r_L | m)`. -/
noncomputable def exactLogLikelihood (sys : LoRaSystem) (r : Fin sys.L → Fin sys.M → ℝ)
    (m : Fin sys.Nu → Fin sys.M) : ℝ :=
  -(sys.L * sys.M : ℝ) * Real.log ((sys.Nt - 1).factorial : ℝ) +
    ∑ l : Fin sys.L, ∑ k : Fin sys.M,
      (Real.log (r l k ^ (sys.Nt - 1) / expectedBinPower sys m l k ^ sys.Nt) -
        r l k / expectedBinPower sys m l k)

/-- Unfolding lemma for `exactLogLikelihood`. -/
lemma exactLogLikelihood_def (sys : LoRaSystem) (r : Fin sys.L → Fin sys.M → ℝ)
    (m : Fin sys.Nu → Fin sys.M) :
    exactLogLikelihood sys r m =
      -(sys.L * sys.M : ℝ) * Real.log ((sys.Nt - 1).factorial : ℝ) +
        ∑ l : Fin sys.L, ∑ k : Fin sys.M,
          (Real.log (r l k ^ (sys.Nt - 1) / expectedBinPower sys m l k ^ sys.Nt) -
            r l k / expectedBinPower sys m l k) := by
  unfold exactLogLikelihood
  rfl

/-- Non-coherent ML objective metric `∑_{ℓ=1}^L ∑_{k=0}^{M-1} (ln(r_{ℓ,k}^{N_t - 1} /
ρ_{ℓ,k}(m)^{N_t}) - r_{ℓ,k} / ρ_{ℓ,k}(m))`. -/
noncomputable def mlMetric (sys : LoRaSystem) (r : Fin sys.L → Fin sys.M → ℝ)
    (m : Fin sys.Nu → Fin sys.M) : ℝ :=
  ∑ l : Fin sys.L, ∑ k : Fin sys.M,
    (Real.log (r l k ^ (sys.Nt - 1) / expectedBinPower sys m l k ^ sys.Nt) -
      r l k / expectedBinPower sys m l k)

/-- Unfolding lemma for `mlMetric`. -/
lemma mlMetric_def (sys : LoRaSystem) (r : Fin sys.L → Fin sys.M → ℝ)
    (m : Fin sys.Nu → Fin sys.M) :
    mlMetric sys r m =
      ∑ l : Fin sys.L, ∑ k : Fin sys.M,
        (Real.log (r l k ^ (sys.Nt - 1) / expectedBinPower sys m l k ^ sys.Nt) -
          r l k / expectedBinPower sys m l k) := by
  unfold mlMetric
  rfl

/-- Decomposition of `exactLogLikelihood` into the `m`-independent factorial constant plus
`mlMetric`. -/
lemma exactLogLikelihood_eq_const_add_mlMetric (sys : LoRaSystem)
    (r : Fin sys.L → Fin sys.M → ℝ) (m : Fin sys.Nu → Fin sys.M) :
    exactLogLikelihood sys r m =
      -(sys.L * sys.M : ℝ) * Real.log ((sys.Nt - 1).factorial : ℝ) + mlMetric sys r m := by
  rw [exactLogLikelihood_def, mlMetric_def]

/-- Exact logarithm of the joint likelihood function for positive observed bin powers. -/
theorem log_jointLikelihood_eq_exactLogLikelihood {sys : LoRaSystem}
    {r : Fin sys.L → Fin sys.M → ℝ} (hr : ∀ l k, 0 < r l k)
    (m : Fin sys.Nu → Fin sys.M) :
    Real.log (jointLikelihood sys r m) = exactLogLikelihood sys r m := by
  rw [jointLikelihood_def, exactLogLikelihood_def]
  rw [Real.log_prod fun l _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦
    (binPowerPDF_pos sys.hNt (expectedBinPower_pos sys m l k) (hr l k)).ne']
  have hinner : ∀ l : Fin sys.L,
      Real.log (∏ k : Fin sys.M, binPowerPDF sys.Nt (expectedBinPower sys m l k) (r l k)) =
        ∑ k : Fin sys.M,
          (-Real.log ((sys.Nt - 1).factorial : ℝ) +
            (Real.log (r l k ^ (sys.Nt - 1) / expectedBinPower sys m l k ^ sys.Nt) -
              r l k / expectedBinPower sys m l k)) := by
    intro l
    rw [Real.log_prod fun k _ ↦
      (binPowerPDF_pos sys.hNt (expectedBinPower_pos sys m l k) (hr l k)).ne']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set ρ := expectedBinPower sys m l k
    have hρ : 0 < ρ := expectedBinPower_pos sys m l k
    set x := r l k
    have hx : 0 < x := hr l k
    set F : ℝ := ((sys.Nt - 1).factorial : ℝ)
    have hF : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [binPowerPDF_eq sys.hNt hx.le]
    have hrewrite :
        (1 / (ρ ^ sys.Nt * F)) * x ^ (sys.Nt - 1) * Real.exp (-x / ρ) =
          F⁻¹ * ((x ^ (sys.Nt - 1) / ρ ^ sys.Nt) * Real.exp (-x / ρ)) := by
      field_simp [hρ.ne', hF.ne']
    rw [hrewrite, Real.log_mul (inv_ne_zero hF.ne')
      (mul_ne_zero (div_pos (pow_pos hx _) (pow_pos hρ _)).ne' (Real.exp_pos _).ne'),
      Real.log_mul (div_pos (pow_pos hx _) (pow_pos hρ _)).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    ring
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Equivalence of non-coherent ML maximization of `jointLikelihood` and maximization of
`mlMetric` over all symbol tuples `m : Fin N_u → Fin M`. -/
theorem isMLMaximizer_iff_mlMetric {sys : LoRaSystem} {r : Fin sys.L → Fin sys.M → ℝ}
    (hr : ∀ l k, 0 < r l k) (m : Fin sys.Nu → Fin sys.M) :
    (∀ m', jointLikelihood sys r m' ≤ jointLikelihood sys r m) ↔
      (∀ m', mlMetric sys r m' ≤ mlMetric sys r m) := by
  refine forall_congr' fun m' ↦ ?_
  rw [← Real.log_le_log_iff (jointLikelihood_pos hr m') (jointLikelihood_pos hr m),
    log_jointLikelihood_eq_exactLogLikelihood hr m',
    log_jointLikelihood_eq_exactLogLikelihood hr m,
    exactLogLikelihood_eq_const_add_mlMetric,
    exactLogLikelihood_eq_const_add_mlMetric,
    add_le_add_iff_left]

/-- Cardinality `M^{N_u}` of the full multiuser symbol search space `𝒮_0`. -/
theorem card_fullSearchSpace (sys : LoRaSystem) :
    Fintype.card (Fin sys.Nu → Fin sys.M) = sys.M ^ sys.Nu := by
  simp

end Papers.arxiv_2111_10022
