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

public import Papers.arxiv_2111_10022.NonCoherentML
public import Papers.arxiv_2111_10022.SystemModel
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import PaperLib.Probability.RandomMatrixUniversality.EdgeObsDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Stage 1 Active-Bin Identification, Moments, and Tail Integrals

This module formalizes the Stage 1 threshold detector, asymptotic and finite-antenna moment
identities, active/inactive bin tail probabilities, and conditional `N^+ = N_u` correct-detection
integral in Subsection IV-A (``) of The Khai Nguyen, Ha H. Nguyen, and Ebrahim
Bedeer, *Concurrent Transmission and Multiuser Detection of LoRa Signals* (`arXiv:2111.10022v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10022.totalBinPower`, `Papers.arxiv_2111_10022.asymptoticTotalBinPower`,
  `Papers.arxiv_2111_10022.tendsto_totalBinPower_ae`,
  `Papers.arxiv_2111_10022.totalBinPowerMean`, `Papers.arxiv_2111_10022.totalBinPowerVar`,
  `Papers.arxiv_2111_10022.integral_totalBinPower_eq_mean`, and
  `Papers.arxiv_2111_10022.variance_totalBinPower_eq_var`: Stage 1 normalized gateway-summed bin
  power `Υ[k]`, its almost-sure large-antenna limit (`Eq. (13)`), and its exact mean and variance
  under independent gateway powers (`Eq. (15)`).
- `Papers.arxiv_2111_10022.binsAboveThreshold` and `Papers.arxiv_2111_10022.stage1ActiveBins`:
  threshold comparison (`Eq. (14)`) and top-`N_u` active frequency bin selection rule.
- `Papers.arxiv_2111_10022.activeBinExceedProb`,
  `Papers.arxiv_2111_10022.activeBinExceedProb_eq_measureReal_Ioi_gaussianReal`, and
  `Papers.arxiv_2111_10022.activeBinExceedProb_eq_integral_Ioi_gaussianPDFReal`: single-ED
  active-bin exceedance probability (`Eq. (20)`) and its Gaussian upper-tail measure and density
  integral representations.
- `Papers.arxiv_2111_10022.hasLaw_inactiveTotalBinPower`,
  `Papers.arxiv_2111_10022.inactiveBinBelowProb`,
  `Papers.arxiv_2111_10022.printedInactiveBinBelowProb`,
  `Papers.arxiv_2111_10022.inactiveBinBelowProb_eq_sum`, and
  `Papers.arxiv_2111_10022.measureReal_le_of_hasLaw_inactiveTotalBinPower`: exact `L`-fold Gamma
  law `Gamma(N_t L, N_t / σ^2)` of an inactive normalized bin power `Υ[k]`, exact `N_t`-scaled
  tail probability (`Eq. (21)`), and comparison with the unscaled printed expression.
- `Papers.arxiv_2111_10022.probCorrectNu`, `Papers.arxiv_2111_10022.probCorrectNu_nonneg`, and
  `Papers.arxiv_2111_10022.probCorrectNu_le_one`: conditional correct-detection probability
  integral `P(correct | N^+ = N_u)` (`Eqs. (19), (22)`) and its `[0, 1]` bounds.

## Source correspondence

- `main.tex`: Subsection IV-A (`Eqs. (13)`–`(15)` and
  `Eqs. (19)`–`(22)`).

## Formalization Notes

- `Eq. (21)` (``, `main.tex:294`) and `Eqs. (22), (24)` (`main.tex:304, 327`) omit the
  antenna factor `N_t` in `N_t U_0 / σ^2` relative to the `1 / N_t`-normalized statistic `Υ[k]`
  defined in `Eq. (13)` (and plotted in Fig. 1 around `P_th ∈ [2, 6]` near `L σ^2 = 3`). Both
  `inactiveBinBelowProb` (`N_t U_0 / σ^2`) and `printedInactiveBinBelowProb` (`U_0 / σ^2`) are
  defined here, and their discrepancy for `N_t ≥ 2` is proved in `Errata.lean`.
- `Eq. (22)` (``, `main.tex:305`) writes `U_0 - L μ_g` instead of `U_0 - L μ_q` in the
  `q`-th factor of `∏_{q ≠ g}`; `probCorrectNu` uses `activeBinExceedProb sys q U0` (`L μ_q`), and
  the discrepancy is proved in `Papers/arxiv_2111_10022/Errata.lean`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Finset NNReal

namespace Papers.arxiv_2111_10022

/-! ### Stage 1: Normalized Total Bin Power and Active Bin Selection -/

/-- Antenna-normalized gateway-summed bin power `Υ[k] = (1 / N_t) ∑_{ℓ=1}^L r_{ℓ,k}`. -/
noncomputable def totalBinPower (Nt : ℕ) {L M : ℕ} (r : Fin L → Fin M → ℝ) (k : Fin M) : ℝ :=
  (1 / (Nt : ℝ)) * ∑ l : Fin L, r l k

/-- Unfolding lemma for `totalBinPower`. -/
lemma totalBinPower_def (Nt : ℕ) {L M : ℕ} (r : Fin L → Fin M → ℝ) (k : Fin M) :
    totalBinPower Nt r k = (1 / (Nt : ℝ)) * ∑ l : Fin L, r l k := by
  unfold totalBinPower
  rfl

/-- Large-antenna limit `∑_{ℓ=1}^L ρ_{ℓ,k}` of `Υ[k]` as `N_t → ∞`. -/
noncomputable def asymptoticTotalBinPower (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) : ℝ :=
  ∑ l : Fin sys.L, expectedBinPower sys m l k

/-- Unfolding lemma for `asymptoticTotalBinPower`. -/
lemma asymptoticTotalBinPower_def (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) :
    asymptoticTotalBinPower sys m k = ∑ l : Fin sys.L, expectedBinPower sys m l k := by
  unfold asymptoticTotalBinPower
  rfl

/-- Piecewise expansion of `asymptoticTotalBinPower` into active (`𝒰_k ≠ ∅`) and inactive
(`𝒰_k = ∅`) cases. -/
theorem asymptoticTotalBinPower_eq_cases (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) :
    asymptoticTotalBinPower sys m k =
      if (activeUsers m k).Nonempty then
        (sys.M : ℝ) * ∑ l : Fin sys.L, ∑ g ∈ activeUsers m k, sys.β g l * sys.p g +
          (sys.L : ℝ) * sys.σSq
      else
        (sys.L : ℝ) * sys.σSq := by
  rw [asymptoticTotalBinPower_def]
  split_ifs with hne
  · simp_rw [expectedBinPower_def]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin sys.L)),
        expectedBinPower sys m l k = sys.σSq := fun l _ ↦
      expectedBinPower_of_activeUsers_eq_empty sys m l k hne
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]

private lemma tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Almost-sure convergence of `totalBinPower` across all `L` gateways to
`asymptoticTotalBinPower` as the number of gateway antennas `N → ∞`. -/
theorem tendsto_totalBinPower_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (sys : LoRaSystem) (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M)
    (Z : Fin sys.L → ℕ → Ω → Fin 1 → ℂ)
    (hindep : ∀ l, iIndepFun (Z l) P)
    (hZ : ∀ l a, HasLaw (Z l a)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal fun _ : Fin 1 ↦ (expectedBinPower sys m l k : ℂ))) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun N : ℕ ↦
        totalBinPower N (fun l k' ↦
          if k' = k then ∑ a ∈ Finset.range N, ‖Z l a ω 0‖ ^ 2 else 0) k)
      Filter.atTop (nhds (asymptoticTotalBinPower sys m k)) := by
  have hae : ∀ l : Fin sys.L, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ a ∈ Finset.range N, ‖Z l a ω 0‖ ^ 2)
        Filter.atTop (nhds (expectedBinPower sys m l k)) :=
    fun l ↦ tendsto_loraBinPower_ae sys m l k (Z l) (hindep l) (hZ l)
  rw [← MeasureTheory.ae_all_iff] at hae
  filter_upwards [hae] with ω hω
  rw [asymptoticTotalBinPower_def]
  have hsum : Filter.Tendsto
      (fun N : ℕ ↦ ∑ l : Fin sys.L, ((1 / (N : ℝ)) * ∑ a ∈ Finset.range N, ‖Z l a ω 0‖ ^ 2))
      Filter.atTop (nhds (∑ l : Fin sys.L, expectedBinPower sys m l k)) :=
    tendsto_finset_sum_real Finset.univ fun l _ ↦ hω l
  refine hsum.congr fun N ↦ ?_
  rw [totalBinPower_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

/-- Mean `∑_{ℓ=1}^L ρ_{ℓ,k}` of `Υ[k]`. -/
noncomputable def totalBinPowerMean (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) : ℝ :=
  ∑ l : Fin sys.L, expectedBinPower sys m l k

/-- Unfolding lemma for `totalBinPowerMean`. -/
lemma totalBinPowerMean_def (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) :
    totalBinPowerMean sys m k = ∑ l : Fin sys.L, expectedBinPower sys m l k := by
  unfold totalBinPowerMean
  rfl

/-- Equality of `totalBinPowerMean` and `asymptoticTotalBinPower`. -/
theorem totalBinPowerMean_eq_asymptoticTotalBinPower (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) :
    totalBinPowerMean sys m k = asymptoticTotalBinPower sys m k := by
  rw [totalBinPowerMean_def, asymptoticTotalBinPower_def]

/-- Variance `∑_{ℓ=1}^L ρ_{ℓ,k}^2 / N_t` of `Υ[k]`. -/
noncomputable def totalBinPowerVar (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) : ℝ :=
  ∑ l : Fin sys.L, (expectedBinPower sys m l k) ^ 2 / (sys.Nt : ℝ)

/-- Unfolding lemma for `totalBinPowerVar`. -/
lemma totalBinPowerVar_def (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) :
    totalBinPowerVar sys m k =
      ∑ l : Fin sys.L, (expectedBinPower sys m l k) ^ 2 / (sys.Nt : ℝ) := by
  unfold totalBinPowerVar
  rfl

/-- Strict positivity of `totalBinPowerVar`. -/
lemma totalBinPowerVar_pos (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) :
    0 < totalBinPowerVar sys m k := by
  rw [totalBinPowerVar_def]
  have hNt : (0 : ℝ) < sys.Nt := Nat.cast_pos.mpr sys.hNt
  have huniv : (Finset.univ : Finset (Fin sys.L)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hL⟩⟩
  refine Finset.sum_pos (fun l _ ↦ ?_) huniv
  exact div_pos (sq_pos_of_pos (expectedBinPower_pos sys m l k)) hNt

/-- Exact expectation `𝔼[Υ[k]] = totalBinPowerMean sys m k` when the gateway bin powers have
Gamma distributions `Gamma(N_t, ρ_{ℓ,k}^{-1})`. -/
theorem integral_totalBinPower_eq_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (sys : LoRaSystem) (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M)
    (r : Fin sys.L → Ω → ℝ)
    (hr : ∀ l, HasLaw (r l) (gammaMeasure (sys.Nt : ℝ) (expectedBinPower sys m l k)⁻¹) P) :
    (∫ ω, totalBinPower sys.Nt (fun l _ ↦ r l ω) k ∂P) = totalBinPowerMean sys m k := by
  have ha : (0 : ℝ) < sys.Nt := Nat.cast_pos.mpr sys.hNt
  have hint : ∀ l : Fin sys.L, Integrable (r l) P := fun l ↦ by
    have hrate : 0 < (expectedBinPower sys m l k)⁻¹ := inv_pos.mpr (expectedBinPower_pos sys m l k)
    have hid : Integrable (fun x : ℝ ↦ x)
        (gammaMeasure (sys.Nt : ℝ) (expectedBinPower sys m l k)⁻¹) := by
      simpa using TauCeti.Probability.integrable_pow_gammaMeasure ha hrate 1
    exact (hr l).integrable hid
  have hsum_eq :
      (fun ω ↦ totalBinPower sys.Nt (fun l _ ↦ r l ω) k) =
        fun ω ↦ (1 / (sys.Nt : ℝ)) * ∑ l : Fin sys.L, r l ω := by
    ext ω
    rw [totalBinPower_def]
  rw [hsum_eq, integral_const_mul, integral_finsetSum Finset.univ (fun l _ ↦ hint l),
    totalBinPowerMean_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hrate : 0 < (expectedBinPower sys m l k)⁻¹ := inv_pos.mpr (expectedBinPower_pos sys m l k)
  rw [(hr l).integral_eq, TauCeti.Probability.integral_id_gammaMeasure ha hrate]
  have hNt_ne : (sys.Nt : ℝ) ≠ 0 := ha.ne'
  field_simp [hNt_ne]

/-- Exact variance `Var[Υ[k]] = totalBinPowerVar sys m k` under independent gateway bin powers
`r_ℓ ~ Gamma(N_t, ρ_{ℓ,k}^{-1})`. -/
theorem variance_totalBinPower_eq_var
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sys : LoRaSystem) (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M)
    (r : Fin sys.L → Ω → ℝ)
    (hindep : iIndepFun r P)
    (hr : ∀ l, HasLaw (r l) (gammaMeasure (sys.Nt : ℝ) (expectedBinPower sys m l k)⁻¹) P) :
    variance (fun ω ↦ totalBinPower sys.Nt (fun l _ ↦ r l ω) k) P = totalBinPowerVar sys m k := by
  have ha : (0 : ℝ) < sys.Nt := Nat.cast_pos.mpr sys.hNt
  have hmem : ∀ l : Fin sys.L, MemLp (r l) 2 P := fun l ↦ by
    have hrate : 0 < (expectedBinPower sys m l k)⁻¹ := inv_pos.mpr (expectedBinPower_pos sys m l k)
    exact (hr l).memLp (TauCeti.Probability.memLp_id_gammaMeasure ha hrate)
  have hfun :
      (fun ω ↦ totalBinPower sys.Nt (fun l _ ↦ r l ω) k) =
        fun ω ↦ (1 / (sys.Nt : ℝ)) * (∑ l : Fin sys.L, r l) ω := by
    ext ω
    simp [totalBinPower_def]
  rw [hfun, variance_const_mul, variance_sum hmem, totalBinPowerVar_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hinner :
      (∑ j : Fin sys.L, cov[r l, r j; P]) = cov[r l, r l; P] := by
    rw [Finset.sum_eq_single l]
    · intro j _ hjl
      exact (hindep.indepFun hjl.symm).covariance_eq_zero (hmem l) (hmem j)
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  rw [hinner, covariance_self (hmem l).aemeasurable, (hr l).variance_eq]
  have hrate : 0 < (expectedBinPower sys m l k)⁻¹ := inv_pos.mpr (expectedBinPower_pos sys m l k)
  rw [TauCeti.Probability.variance_id_gammaMeasure ha hrate]
  have hNt_ne : (sys.Nt : ℝ) ≠ 0 := ha.ne'
  have hρ_ne : expectedBinPower sys m l k ≠ 0 := (expectedBinPower_pos sys m l k).ne'
  field_simp [hNt_ne, hρ_ne]

/-- Frequency bins exceeding the detection threshold `P_th`. -/
noncomputable def binsAboveThreshold {M : ℕ} (upsilon : Fin M → ℝ) (Pth : ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun k ↦ Pth < upsilon k

/-- Unfolding lemma for `binsAboveThreshold`. -/
lemma binsAboveThreshold_def {M : ℕ} (upsilon : Fin M → ℝ) (Pth : ℝ) :
    binsAboveThreshold upsilon Pth = Finset.univ.filter fun k ↦ Pth < upsilon k := by
  unfold binsAboveThreshold
  rfl

/-- Membership characterization for `binsAboveThreshold`. -/
@[simp]
lemma mem_binsAboveThreshold {M : ℕ} (upsilon : Fin M → ℝ) (Pth : ℝ) (k : Fin M) :
    k ∈ binsAboveThreshold upsilon Pth ↔ Pth < upsilon k := by
  rw [binsAboveThreshold_def]
  simp

/-- Lexicographic key sorting frequency bins by descending power `Υ[k]` and ascending index `k`. -/
private def descPowerKey {M : ℕ} (upsilon : Fin M → ℝ) (k : Fin M) : ℝᵒᵈ ×ₗ Fin M :=
  toLex (OrderDual.toDual (upsilon k), k)

/-- Total preorder relation induced by `descPowerKey`. -/
private def descPowerRel {M : ℕ} (upsilon : Fin M → ℝ) (k₁ k₂ : Fin M) : Prop :=
  descPowerKey upsilon k₁ ≤ descPowerKey upsilon k₂

private noncomputable instance instDecidableDescPowerRel {M : ℕ} (upsilon : Fin M → ℝ) :
    DecidableRel (descPowerRel upsilon) :=
  Classical.decRel _

private instance instIsTransDescPowerRel {M : ℕ} (upsilon : Fin M → ℝ) :
    IsTrans (Fin M) (descPowerRel upsilon) where
  trans _ _ _ := le_trans

private instance instStdAntisymmDescPowerRel {M : ℕ} (upsilon : Fin M → ℝ) :
    Std.Antisymm (descPowerRel upsilon) where
  antisymm _ _ h₁ h₂ := congr_arg (fun p ↦ (ofLex p).2) (le_antisymm h₁ h₂)

private instance instStdTotalDescPowerRel {M : ℕ} (upsilon : Fin M → ℝ) :
    Std.Total (descPowerRel upsilon) where
  total _ _ := le_total _ _

private lemma descPowerRel_iff {M : ℕ} (upsilon : Fin M → ℝ) (k₁ k₂ : Fin M) :
    descPowerRel upsilon k₁ k₂ ↔ upsilon k₂ < upsilon k₁ ∨ (upsilon k₁ = upsilon k₂ ∧ k₁ ≤ k₂) := by
  change toLex (OrderDual.toDual (upsilon k₁), k₁) ≤ toLex (OrderDual.toDual (upsilon k₂), k₂) ↔ _
  rw [Prod.Lex.le_iff]
  rfl

/-- Stage 1 active bin selection rule: selects all bins with `Υ[k] > P_th` if there are at most
`N_u` such bins, and otherwise selects the `N_u` bins with the highest powers `Υ[k]`. -/
noncomputable def stage1ActiveBins (Nu : ℕ) {M : ℕ} (upsilon : Fin M → ℝ) (Pth : ℝ) :
    Finset (Fin M) :=
  (((binsAboveThreshold upsilon Pth).sort (descPowerRel upsilon)).take Nu).toFinset

/-- Stage 1 identifies at most `N_u` active frequency bins. -/
theorem card_stage1ActiveBins_le (Nu : ℕ) {M : ℕ} (upsilon : Fin M → ℝ) (Pth : ℝ) :
    #(stage1ActiveBins Nu upsilon Pth) ≤ Nu := by
  unfold stage1ActiveBins
  have hnodup :
      (((binsAboveThreshold upsilon Pth).sort (descPowerRel upsilon)).take Nu).Nodup :=
    ((binsAboveThreshold upsilon Pth).sort_nodup _).take
  rw [List.toFinset_card_of_nodup hnodup, List.length_take]
  exact Nat.min_le_left _ _

/-- Exact cardinality `min N_u #{k | P_th < Υ[k]}` of the Stage 1 active bin set. -/
theorem card_stage1ActiveBins_eq_min (Nu : ℕ) {M : ℕ} (upsilon : Fin M → ℝ) (Pth : ℝ) :
    #(stage1ActiveBins Nu upsilon Pth) = min Nu #(binsAboveThreshold upsilon Pth) := by
  unfold stage1ActiveBins
  have hnodup :
      (((binsAboveThreshold upsilon Pth).sort (descPowerRel upsilon)).take Nu).Nodup :=
    ((binsAboveThreshold upsilon Pth).sort_nodup _).take
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, Finset.length_sort]

/-- Every bin identified in Stage 1 exceeds the power threshold `P_th`. -/
theorem stage1ActiveBins_subset_binsAboveThreshold (Nu : ℕ) {M : ℕ}
    (upsilon : Fin M → ℝ) (Pth : ℝ) :
    stage1ActiveBins Nu upsilon Pth ⊆ binsAboveThreshold upsilon Pth := by
  intro k hk
  unfold stage1ActiveBins at hk
  rw [List.mem_toFinset] at hk
  exact (Finset.mem_sort _).mp (List.mem_of_mem_take hk)

/-- When at most `N_u` frequency bins exceed `P_th`, all of them are identified as active. -/
theorem stage1ActiveBins_eq_of_card_le {Nu M : ℕ} {upsilon : Fin M → ℝ} {Pth : ℝ}
    (hcard : #(binsAboveThreshold upsilon Pth) ≤ Nu) :
    stage1ActiveBins Nu upsilon Pth = binsAboveThreshold upsilon Pth := by
  unfold stage1ActiveBins
  have hlen :
      ((binsAboveThreshold upsilon Pth).sort (descPowerRel upsilon)).length ≤ Nu := by
    simpa [Finset.length_sort] using hcard
  rw [List.take_of_length_le hlen, Finset.sort_toFinset]

/-- Any bin selected by Stage 1 has power at least that of any unselected bin above `P_th`. -/
theorem stage1ActiveBins_power_ge {Nu M : ℕ} {upsilon : Fin M → ℝ} {Pth : ℝ}
    {k₁ k₂ : Fin M} (hk₁ : k₁ ∈ stage1ActiveBins Nu upsilon Pth)
    (hk₂ : k₂ ∈ binsAboveThreshold upsilon Pth) (hk₂_not : k₂ ∉ stage1ActiveBins Nu upsilon Pth) :
    upsilon k₂ ≤ upsilon k₁ := by
  set r := descPowerRel upsilon
  set l : List (Fin M) := (binsAboveThreshold upsilon Pth).sort r
  have hk₁_take : k₁ ∈ l.take Nu := by
    simpa [stage1ActiveBins, l, r] using hk₁
  have hk₂_mem : k₂ ∈ l := (Finset.mem_sort r).mpr hk₂
  have hk₂_not_take : k₂ ∉ l.take Nu := by
    simpa [stage1ActiveBins, l, r] using hk₂_not
  have hsplit : l.take Nu ++ l.drop Nu = l := List.take_append_drop Nu l
  have hk₂_drop : k₂ ∈ l.drop Nu := by
    rw [← hsplit, List.mem_append] at hk₂_mem
    exact hk₂_mem.resolve_left hk₂_not_take
  have hpair : (l.take Nu ++ l.drop Nu).Pairwise r := by
    rw [hsplit]
    exact (binsAboveThreshold upsilon Pth).pairwise_sort r
  have hle : r k₁ k₂ := (List.pairwise_append.mp hpair).2.2 k₁ hk₁_take k₂ hk₂_drop
  rcases (descPowerRel_iff upsilon k₁ k₂).mp hle with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.ge

/-! ### Active and Inactive Bin Threshold Probabilities -/

/-- Non-negative Gaussian variance parameter `L σ_g^2 / N_t` of a single-ED active bin power
`Υ_g`. -/
noncomputable def singleEdGaussianVarNNReal (sys : LoRaSystem) (g : Fin sys.Nu) : ℝ≥0 :=
  Real.toNNReal ((sys.L : ℝ) * avgActiveBinVar sys g / (sys.Nt : ℝ))

/-- Coercion of `singleEdGaussianVarNNReal` to `ℝ`. -/
@[simp]
lemma coe_singleEdGaussianVarNNReal (sys : LoRaSystem) (g : Fin sys.Nu) :
    (singleEdGaussianVarNNReal sys g : ℝ) =
      (sys.L : ℝ) * avgActiveBinVar sys g / (sys.Nt : ℝ) := by
  have hpos : 0 < (sys.L : ℝ) * avgActiveBinVar sys g / (sys.Nt : ℝ) :=
    div_pos (mul_pos (Nat.cast_pos.mpr sys.hL) (avgActiveBinVar_pos sys g))
      (Nat.cast_pos.mpr sys.hNt)
  simp [singleEdGaussianVarNNReal, Real.coe_toNNReal _ hpos.le]

/-- Non-vanishing of `singleEdGaussianVarNNReal`. -/
lemma singleEdGaussianVarNNReal_ne_zero (sys : LoRaSystem) (g : Fin sys.Nu) :
    singleEdGaussianVarNNReal sys g ≠ 0 := by
  have hpos : 0 < (sys.L : ℝ) * avgActiveBinVar sys g / (sys.Nt : ℝ) :=
    div_pos (mul_pos (Nat.cast_pos.mpr sys.hL) (avgActiveBinVar_pos sys g))
      (Nat.cast_pos.mpr sys.hNt)
  intro h0
  have hcoe : (singleEdGaussianVarNNReal sys g : ℝ) = 0 := by simp [h0]
  rw [singleEdGaussianVarNNReal, Real.coe_toNNReal _ hpos.le] at hcoe
  exact hpos.ne' hcoe

/-- Probability `P(Υ_g > U_0) = 1/2 - (1/2) erf((U_0 - L μ_g) / √(2 L σ_g^2 / N_t))` that a
single-ED active frequency bin exceeds `U_0`. -/
noncomputable def activeBinExceedProb (sys : LoRaSystem) (g : Fin sys.Nu) (U0 : ℝ) : ℝ :=
  (1 / 2) - (1 / 2) * TauCeti.Real.erf
    ((U0 - (sys.L : ℝ) * avgActiveBinMean sys g) /
      Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys g / (sys.Nt : ℝ)))

/-- Unfolding lemma for `activeBinExceedProb`. -/
lemma activeBinExceedProb_def (sys : LoRaSystem) (g : Fin sys.Nu) (U0 : ℝ) :
    activeBinExceedProb sys g U0 =
      (1 / 2) - (1 / 2) * TauCeti.Real.erf
        ((U0 - (sys.L : ℝ) * avgActiveBinMean sys g) /
          Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys g / (sys.Nt : ℝ))) := by
  unfold activeBinExceedProb
  rfl

/-- Complementary error function representation `P(Υ_g > U_0) = (1/2) erfc(...)`. -/
theorem activeBinExceedProb_eq_half_erfc (sys : LoRaSystem) (g : Fin sys.Nu) (U0 : ℝ) :
    activeBinExceedProb sys g U0 =
      (1 / 2) * TauCeti.Real.erfc
        ((U0 - (sys.L : ℝ) * avgActiveBinMean sys g) /
          Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys g / (sys.Nt : ℝ))) := by
  rw [activeBinExceedProb_def, TauCeti.Real.erfc_def]
  ring

/-- Equality between `activeBinExceedProb` and the Gaussian upper-tail measure
`(gaussianReal (L μ_g) (L σ_g^2 / N_t)).real (Ioi U_0)`. -/
theorem activeBinExceedProb_eq_measureReal_Ioi_gaussianReal
    (sys : LoRaSystem) (g : Fin sys.Nu) (U0 : ℝ) :
    activeBinExceedProb sys g U0 =
      (gaussianReal ((sys.L : ℝ) * avgActiveBinMean sys g)
        (singleEdGaussianVarNNReal sys g)).real (Set.Ioi U0) := by
  have hv : singleEdGaussianVarNNReal sys g ≠ 0 := singleEdGaussianVarNNReal_ne_zero sys g
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal _ hv U0,
    activeBinExceedProb_eq_half_erfc]
  have hvar_eq :
      2 * (singleEdGaussianVarNNReal sys g : ℝ) =
        2 * (sys.L : ℝ) * avgActiveBinVar sys g / (sys.Nt : ℝ) := by
    rw [coe_singleEdGaussianVarNNReal]
    ring
  rw [hvar_eq]
  ring

/-- Equality between `activeBinExceedProb` and the Gaussian density integral
`∫ t in Ioi U_0, gaussianPDFReal (L μ_g) (L σ_g^2 / N_t) t`. -/
theorem activeBinExceedProb_eq_integral_Ioi_gaussianPDFReal
    (sys : LoRaSystem) (g : Fin sys.Nu) (U0 : ℝ) :
    activeBinExceedProb sys g U0 =
      ∫ t in Set.Ioi U0,
        gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
          (singleEdGaussianVarNNReal sys g) t := by
  have hv : singleEdGaussianVarNNReal sys g ≠ 0 := singleEdGaussianVarNNReal_ne_zero sys g
  rw [activeBinExceedProb_eq_measureReal_Ioi_gaussianReal,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ hv U0,
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf _ hv U0]

/-- Strict positivity of `activeBinExceedProb`. -/
theorem activeBinExceedProb_pos (sys : LoRaSystem) (g : Fin sys.Nu) (U0 : ℝ) :
    0 < activeBinExceedProb sys g U0 := by
  rw [activeBinExceedProb_eq_half_erfc]
  linarith [TauCeti.Real.erfc_pos
    ((U0 - (sys.L : ℝ) * avgActiveBinMean sys g) /
      Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys g / (sys.Nt : ℝ)))]

/-- Strict upper bound `activeBinExceedProb < 1`. -/
theorem activeBinExceedProb_lt_one (sys : LoRaSystem) (g : Fin sys.Nu) (U0 : ℝ) :
    activeBinExceedProb sys g U0 < 1 := by
  rw [activeBinExceedProb_eq_half_erfc]
  linarith [TauCeti.Real.erfc_lt_two
    ((U0 - (sys.L : ℝ) * avgActiveBinMean sys g) /
      Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys g / (sys.Nt : ℝ)))]

/-- Exact Gamma distribution `Gamma(N_t L, N_t / σ^2)` of the normalized gateway-summed bin power
`totalBinPower sys.Nt (fun l _ ↦ r l ω) k` on an inactive frequency bin with independent gateway
powers `r_ℓ ~ Gamma(N_t, σ^{-2})`. -/
theorem hasLaw_inactiveTotalBinPower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (sys : LoRaSystem) (k : Fin sys.M)
    (r : Fin sys.L → Ω → ℝ)
    (hindep : iIndepFun r P)
    (hr : ∀ l, HasLaw (r l) (gammaMeasure (sys.Nt : ℝ) sys.σSq⁻¹) P) :
    HasLaw (fun ω ↦ totalBinPower sys.Nt (fun l _ ↦ r l ω) k)
      (gammaMeasure ((sys.Nt * sys.L : ℕ) : ℝ) ((sys.Nt : ℝ) / sys.σSq)) P := by
  have ha : (0 : ℝ) < sys.Nt := Nat.cast_pos.mpr sys.hNt
  have hrate : 0 < sys.σSq⁻¹ := inv_pos.mpr sys.hσSq
  have hne : (Finset.univ : Finset (Fin sys.L)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hL⟩⟩
  have hsum : HasLaw (fun ω ↦ ∑ l ∈ (Finset.univ : Finset (Fin sys.L)), r l ω)
      (gammaMeasure (∑ _ ∈ (Finset.univ : Finset (Fin sys.L)), (sys.Nt : ℝ)) sys.σSq⁻¹) P :=
    hindep.hasLaw_sum_gammaMeasure hrate hne (fun _ _ ↦ ha) (fun l _ ↦ hr l)
  have hshape :
      (∑ _ ∈ (Finset.univ : Finset (Fin sys.L)), (sys.Nt : ℝ)) = ((sys.Nt * sys.L : ℕ) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_comm]
  rw [hshape] at hsum
  have hc : 0 < 1 / (sys.Nt : ℝ) := div_pos zero_lt_one ha
  have hmap_law :
      HasLaw (fun x : ℝ ↦ (1 / (sys.Nt : ℝ)) * x)
        ((gammaMeasure ((sys.Nt * sys.L : ℕ) : ℝ) sys.σSq⁻¹).map
          ((1 / (sys.Nt : ℝ)) * ·))
        (gammaMeasure ((sys.Nt * sys.L : ℕ) : ℝ) sys.σSq⁻¹) :=
    hasLaw_map (measurable_const_mul _).aemeasurable
  rw [TauCeti.Probability.gammaMeasure_map_const_mul hc] at hmap_law
  have hrate_eq : sys.σSq⁻¹ / (1 / (sys.Nt : ℝ)) = (sys.Nt : ℝ) / sys.σSq := by
    have hNt_ne : (sys.Nt : ℝ) ≠ 0 := ha.ne'
    have hσ_ne : sys.σSq ≠ 0 := sys.hσSq.ne'
    field_simp [hNt_ne, hσ_ne]
  rw [hrate_eq] at hmap_law
  have hcomp := hmap_law.fun_comp hsum
  refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (totalBinPower_def sys.Nt (fun l _ ↦ r l ω) k).symm

/-- Exact probability `P(Υ_{ḡ} ≤ U_0) = P(N_t L, N_t U_0 / σ^2)` that an inactive frequency bin's
normalized power `Υ[k]` does not exceed `U_0`. -/
noncomputable def inactiveBinBelowProb (sys : LoRaSystem) (U0 : ℝ) : ℝ :=
  TauCeti.regularizedGamma ((sys.Nt * sys.L : ℕ) : ℝ) ((sys.Nt : ℝ) * U0 / sys.σSq)

/-- Unfolding lemma for `inactiveBinBelowProb`. -/
lemma inactiveBinBelowProb_def (sys : LoRaSystem) (U0 : ℝ) :
    inactiveBinBelowProb sys U0 =
      TauCeti.regularizedGamma ((sys.Nt * sys.L : ℕ) : ℝ) ((sys.Nt : ℝ) * U0 / sys.σSq) := by
  unfold inactiveBinBelowProb
  rfl

/-- Unscaled expression `P(N_t L, U_0 / σ^2)` printed without the `N_t` normalization factor. -/
noncomputable def printedInactiveBinBelowProb (sys : LoRaSystem) (U0 : ℝ) : ℝ :=
  TauCeti.regularizedGamma ((sys.Nt * sys.L : ℕ) : ℝ) (U0 / sys.σSq)

/-- Unfolding lemma for `printedInactiveBinBelowProb`. -/
lemma printedInactiveBinBelowProb_def (sys : LoRaSystem) (U0 : ℝ) :
    printedInactiveBinBelowProb sys U0 =
      TauCeti.regularizedGamma ((sys.Nt * sys.L : ℕ) : ℝ) (U0 / sys.σSq) := by
  unfold printedInactiveBinBelowProb
  rfl

/-- Non-negativity of `inactiveBinBelowProb`. -/
theorem inactiveBinBelowProb_nonneg (sys : LoRaSystem) (U0 : ℝ) :
    0 ≤ inactiveBinBelowProb sys U0 := by
  rw [inactiveBinBelowProb_def]
  exact TauCeti.regularizedGamma_nonneg _ _

/-- Upper bound `inactiveBinBelowProb ≤ 1`. -/
theorem inactiveBinBelowProb_le_one (sys : LoRaSystem) (U0 : ℝ) :
    inactiveBinBelowProb sys U0 ≤ 1 := by
  rw [inactiveBinBelowProb_def]
  exact TauCeti.regularizedGamma_le_one _ _

/-- Finite Erlang sum expansion
`1 - exp(-N_t U_0 / σ^2) ∑_{q=0}^{N_t L - 1} (1 / q!) (N_t U_0 / σ^2)^q` of `inactiveBinBelowProb`
for `0 ≤ U_0`. -/
theorem inactiveBinBelowProb_eq_sum (sys : LoRaSystem) {U0 : ℝ} (hU0 : 0 ≤ U0) :
    inactiveBinBelowProb sys U0 =
      1 - Real.exp (-(sys.Nt : ℝ) * U0 / sys.σSq) *
        ∑ q ∈ Finset.range (sys.Nt * sys.L),
          (1 / (q.factorial : ℝ)) * ((sys.Nt : ℝ) * U0 / sys.σSq) ^ q := by
  have hn : sys.Nt * sys.L ≠ 0 := Nat.mul_ne_zero sys.Nt_ne_zero sys.L_ne_zero
  have hx : 0 ≤ (sys.Nt : ℝ) * U0 / sys.σSq :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hU0) sys.hσSq.le
  rw [inactiveBinBelowProb_def, TauCeti.regularizedGamma_natCast hn hx]
  have hexp : -((sys.Nt : ℝ) * U0 / sys.σSq) = -(sys.Nt : ℝ) * U0 / sys.σSq := by ring
  rw [hexp]
  congr 2
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [div_eq_inv_mul, one_div]

/-- Exact CDF identity `P(Υ_{ḡ} ≤ U_0) = inactiveBinBelowProb sys U_0` for the inactive normalized
bin power `totalBinPower` built from independent `r_ℓ ~ Gamma(N_t, σ^{-2})`. -/
theorem measureReal_le_of_hasLaw_inactiveTotalBinPower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (sys : LoRaSystem) (k : Fin sys.M)
    (r : Fin sys.L → Ω → ℝ)
    (hindep : iIndepFun r P)
    (hr : ∀ l, HasLaw (r l) (gammaMeasure (sys.Nt : ℝ) sys.σSq⁻¹) P)
    (U0 : ℝ) :
    P.real {ω | totalBinPower sys.Nt (fun l _ ↦ r l ω) k ≤ U0} =
      inactiveBinBelowProb sys U0 := by
  have hlaw := hasLaw_inactiveTotalBinPower sys k r hindep hr
  have ha : (0 : ℝ) < (sys.Nt * sys.L : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos sys.hNt sys.hL)
  have hrate : 0 < (sys.Nt : ℝ) / sys.σSq :=
    div_pos (Nat.cast_pos.mpr sys.hNt) sys.hσSq
  rw [TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure ha hrate hlaw U0,
    inactiveBinBelowProb_def, div_mul_eq_mul_div]

/-! ### Conditional Correct-Detection Integral for `N^+ = N_u` -/

/-- Derivative of `activeBinExceedProb sys g` equals `-gaussianPDFReal (L μ_g) (L σ_g^2 / N_t)`. -/
private lemma hasDerivAt_activeBinExceedProb (sys : LoRaSystem) (g : Fin sys.Nu) (u : ℝ) :
    HasDerivAt (activeBinExceedProb sys g)
      (-gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
        (singleEdGaussianVarNNReal sys g) u) u := by
  have hv : singleEdGaussianVarNNReal sys g ≠ 0 := singleEdGaussianVarNNReal_ne_zero sys g
  let m := (sys.L : ℝ) * avgActiveBinMean sys g
  let v := singleEdGaussianVarNNReal sys g
  have heq : activeBinExceedProb sys g = fun x ↦ 1 - cdf (gaussianReal m v) x := by
    ext x
    rw [activeBinExceedProb_eq_half_erfc, TauCeti.Real.erfc_def,
      TauCeti.Probability.cdf_gaussianReal_eq m hv x]
    have hvar_eq :
        2 * (v : ℝ) = 2 * (sys.L : ℝ) * avgActiveBinVar sys g / (sys.Nt : ℝ) := by
      dsimp [v]
      rw [coe_singleEdGaussianVarNNReal]
      ring
    rw [hvar_eq]
    ring
  rw [heq]
  have hsub := (hasDerivAt_const u (1 : ℝ)).sub
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal m hv u)
  rw [zero_sub] at hsub
  exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma continuous_activeBinExceedProb (sys : LoRaSystem) (g : Fin sys.Nu) :
    Continuous (activeBinExceedProb sys g) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_activeBinExceedProb sys g u).continuousAt

/-- Conditional probability `P(correct | N^+ = N_u)` of correctly identifying all `N_u` distinct
transmitted chirps under the Gaussian active-bin and exact Gamma inactive-bin distributions. -/
noncomputable def probCorrectNu (sys : LoRaSystem) (Pth : ℝ) : ℝ :=
  ∑ g : Fin sys.Nu,
    ∫ U0 in Set.Ioi Pth,
      gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
        (singleEdGaussianVarNNReal sys g) U0 *
      (inactiveBinBelowProb sys U0) ^ (sys.M - sys.Nu) *
      ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q U0

/-- Unfolding lemma for `probCorrectNu`. -/
lemma probCorrectNu_def (sys : LoRaSystem) (Pth : ℝ) :
    probCorrectNu sys Pth =
      ∑ g : Fin sys.Nu,
        ∫ U0 in Set.Ioi Pth,
          gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
            (singleEdGaussianVarNNReal sys g) U0 *
          (inactiveBinBelowProb sys U0) ^ (sys.M - sys.Nu) *
          ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q U0 := by
  unfold probCorrectNu
  rfl

/-- Non-negativity of `probCorrectNu`. -/
theorem probCorrectNu_nonneg (sys : LoRaSystem) (Pth : ℝ) :
    0 ≤ probCorrectNu sys Pth := by
  rw [probCorrectNu_def]
  refine Finset.sum_nonneg fun g _ ↦ setIntegral_nonneg measurableSet_Ioi fun U0 _ ↦ ?_
  refine mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
    (pow_nonneg (inactiveBinBelowProb_nonneg sys U0) _)) ?_
  exact Finset.prod_nonneg fun q _ ↦ (activeBinExceedProb_pos sys q U0).le

/-- Fundamental order-statistic integral identity
`∑_g ∫_{P_th}^∞ f_g(u) (∏_{q ≠ g} P(Υ_q > u)) du = ∏_q P(Υ_q > P_th)`. -/
private lemma sum_integral_gaussianPDF_mul_prod_exceed (sys : LoRaSystem) (Pth : ℝ) :
    (∑ g : Fin sys.Nu,
      ∫ u in Set.Ioi Pth,
        gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
          (singleEdGaussianVarNNReal sys g) u *
        ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u) =
      ∏ q : Fin sys.Nu, activeBinExceedProb sys q Pth := by
  let H : ℝ → ℝ := fun u ↦ ∏ q : Fin sys.Nu, activeBinExceedProb sys q u
  let H' : ℝ → ℝ := fun u ↦
    -(∑ g : Fin sys.Nu,
      gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
        (singleEdGaussianVarNNReal sys g) u *
      ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u)
  have hderiv : ∀ u ∈ Set.Ici Pth, HasDerivAt H (H' u) u := by
    intro u _
    have hprod := ProbabilityTheory.hasDerivAt_finset_prod_real
      (Finset.univ : Finset (Fin sys.Nu))
      (fun q x ↦ activeBinExceedProb sys q x)
      (fun q ↦ -gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys q)
        (singleEdGaussianVarNNReal sys q) u)
      (fun q _ ↦ hasDerivAt_activeBinExceedProb sys q u)
    have hval :
        (∑ q : Fin sys.Nu,
          (-gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys q)
            (singleEdGaussianVarNNReal sys q) u) *
            ∏ j ∈ Finset.univ.erase q, activeBinExceedProb sys j u) = H' u := by
      dsimp [H']
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [hval] at hprod
    exact hprod
  have hnonpos : ∀ u ∈ Set.Ioi Pth, H' u ≤ 0 := by
    intro u _
    dsimp [H']
    rw [neg_nonpos]
    refine Finset.sum_nonneg fun g _ ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) ?_
    exact Finset.prod_nonneg fun q _ ↦ (activeBinExceedProb_pos sys q u).le
  have htend0 : ∀ q : Fin sys.Nu,
      Filter.Tendsto (activeBinExceedProb sys q) Filter.atTop (nhds 0) := by
    intro q
    have hlin : Filter.Tendsto
        (fun u : ℝ ↦ (u - (sys.L : ℝ) * avgActiveBinMean sys q) /
          Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys q / (sys.Nt : ℝ)))
        Filter.atTop Filter.atTop := by
      have hden : 0 < Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys q / (sys.Nt : ℝ)) :=
        Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr sys.hL))
          (avgActiveBinVar_pos sys q)) (Nat.cast_pos.mpr sys.hNt))
      exact (Filter.tendsto_atTop_add_const_right _ (-((sys.L : ℝ) * avgActiveBinMean sys q))
        Filter.tendsto_id).atTop_div_const hden
    have herfc := TauCeti.Real.tendsto_erfc_atTop.comp hlin
    have hmul : Filter.Tendsto
        (fun u : ℝ ↦ (1 / 2 : ℝ) * TauCeti.Real.erfc
          ((u - (sys.L : ℝ) * avgActiveBinMean sys q) /
            Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys q / (sys.Nt : ℝ))))
        Filter.atTop (nhds ((1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul herfc
    rw [mul_zero] at hmul
    exact hmul.congr fun u ↦ (activeBinExceedProb_eq_half_erfc sys q u).symm
  have htendH : Filter.Tendsto H Filter.atTop (nhds 0) := by
    have hprod := tendsto_finset_prod_real (Finset.univ : Finset (Fin sys.Nu))
      (fun q _ ↦ htend0 q)
    have hzero : (∏ _ ∈ (Finset.univ : Finset (Fin sys.Nu)), (0 : ℝ)) = 0 := by
      have g0 : Fin sys.Nu := ⟨0, sys.hNu⟩
      exact Finset.prod_eq_zero (Finset.mem_univ g0) rfl
    rw [hzero] at hprod
    exact hprod
  have hint_term : ∀ g : Fin sys.Nu,
      IntegrableOn
        (fun u ↦ gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
          (singleEdGaussianVarNNReal sys g) u *
          ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u)
        (Set.Ioi Pth) := by
    intro g
    have hint_pdf : IntegrableOn
        (gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
          (singleEdGaussianVarNNReal sys g)) (Set.Ioi Pth) :=
      (integrable_gaussianPDFReal _ _).integrableOn
    have hmeas_prod : Measurable
        (fun u ↦ ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u) :=
      Finset.measurable_prod _ fun q _ ↦ (continuous_activeBinExceedProb sys q).measurable
    refine hint_pdf.mono'
      ((measurable_gaussianPDFReal _ _).mul hmeas_prod).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (Finset.prod_nonneg fun q _ ↦ (activeBinExceedProb_pos sys q u).le))]
    have hp1 : (∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u) ≤ 1 :=
      Finset.prod_le_one₀ (fun q _ ↦ (activeBinExceedProb_pos sys q u).le)
        (fun q _ ↦ (activeBinExceedProb_lt_one sys q u).le)
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) hp1
  have himp := integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hnonpos htendH
  dsimp [H', H] at himp
  rw [zero_sub, integral_neg, neg_inj,
    integral_finsetSum Finset.univ (fun g _ ↦ hint_term g)] at himp
  exact himp

/-- Upper bound `probCorrectNu sys Pth ≤ 1`. -/
theorem probCorrectNu_le_one (sys : LoRaSystem) (Pth : ℝ) :
    probCorrectNu sys Pth ≤ 1 := by
  rw [probCorrectNu_def]
  have hle_sum :
      (∑ g : Fin sys.Nu,
        ∫ U0 in Set.Ioi Pth,
          gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
            (singleEdGaussianVarNNReal sys g) U0 *
          (inactiveBinBelowProb sys U0) ^ (sys.M - sys.Nu) *
          ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q U0) ≤
      ∑ g : Fin sys.Nu,
        ∫ U0 in Set.Ioi Pth,
          gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
            (singleEdGaussianVarNNReal sys g) U0 *
          ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q U0 := by
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have hint_rhs : IntegrableOn
        (fun u ↦ gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
          (singleEdGaussianVarNNReal sys g) u *
          ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u)
        (Set.Ioi Pth) := by
      have hint_pdf : IntegrableOn
          (gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
            (singleEdGaussianVarNNReal sys g)) (Set.Ioi Pth) :=
        (integrable_gaussianPDFReal _ _).integrableOn
      have hmeas_prod : Measurable
          (fun u ↦ ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u) :=
        Finset.measurable_prod _ fun q _ ↦ (continuous_activeBinExceedProb sys q).measurable
      refine hint_pdf.mono'
        ((measurable_gaussianPDFReal _ _).mul hmeas_prod).aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
        (Finset.prod_nonneg fun q _ ↦ (activeBinExceedProb_pos sys q u).le))]
      have hp1 : (∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u) ≤ 1 :=
        Finset.prod_le_one₀ (fun q _ ↦ (activeBinExceedProb_pos sys q u).le)
          (fun q _ ↦ (activeBinExceedProb_lt_one sys q u).le)
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) hp1
    have hint_lhs : IntegrableOn
        (fun U0 ↦ gaussianPDFReal ((sys.L : ℝ) * avgActiveBinMean sys g)
          (singleEdGaussianVarNNReal sys g) U0 *
          (inactiveBinBelowProb sys U0) ^ (sys.M - sys.Nu) *
          ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q U0)
        (Set.Ioi Pth) := by
      have hmeas_inact : Measurable (fun u ↦ (inactiveBinBelowProb sys u) ^ (sys.M - sys.Nu)) := by
        have hm : Measurable (inactiveBinBelowProb sys) := by
          unfold inactiveBinBelowProb
          exact TauCeti.measurable_regularizedGamma.comp
            (measurable_const.prodMk ((measurable_const.mul measurable_id).div_const _))
        exact hm.pow_const _
      have hmeas_prod : Measurable
          (fun u ↦ ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u) :=
        Finset.measurable_prod _ fun q _ ↦ (continuous_activeBinExceedProb sys q).measurable
      refine hint_rhs.mono'
        (((measurable_gaussianPDFReal _ _).mul hmeas_inact).mul hmeas_prod).aestronglyMeasurable ?_
      filter_upwards with u
      have h0_pdf := gaussianPDFReal_nonneg ((sys.L : ℝ) * avgActiveBinMean sys g)
        (singleEdGaussianVarNNReal sys g) u
      have h0_pow := pow_nonneg (inactiveBinBelowProb_nonneg sys u) (sys.M - sys.Nu)
      have h1_pow : (inactiveBinBelowProb sys u) ^ (sys.M - sys.Nu) ≤ 1 :=
        pow_le_one₀ (inactiveBinBelowProb_nonneg sys u) (inactiveBinBelowProb_le_one sys u)
      have h0_prod : 0 ≤ ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u :=
        Finset.prod_nonneg fun q _ ↦ (activeBinExceedProb_pos sys q u).le
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h0_pdf h0_pow) h0_prod)]
      calc
        gaussianPDFReal _ _ u * (inactiveBinBelowProb sys u) ^ (sys.M - sys.Nu) *
            ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u
          = ((inactiveBinBelowProb sys u) ^ (sys.M - sys.Nu)) *
              (gaussianPDFReal _ _ u * ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u) := by
            ring
        _ ≤ 1 * (gaussianPDFReal _ _ u *
              ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u) :=
            mul_le_mul_of_nonneg_right h1_pow (mul_nonneg h0_pdf h0_prod)
        _ = _ := one_mul _
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun u _ ↦ ?_
    have h0_pdf := gaussianPDFReal_nonneg ((sys.L : ℝ) * avgActiveBinMean sys g)
      (singleEdGaussianVarNNReal sys g) u
    have h1_pow : (inactiveBinBelowProb sys u) ^ (sys.M - sys.Nu) ≤ 1 :=
      pow_le_one₀ (inactiveBinBelowProb_nonneg sys u) (inactiveBinBelowProb_le_one sys u)
    have h0_prod : 0 ≤ ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u :=
      Finset.prod_nonneg fun q _ ↦ (activeBinExceedProb_pos sys q u).le
    calc
      gaussianPDFReal _ _ u * (inactiveBinBelowProb sys u) ^ (sys.M - sys.Nu) *
          ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u
        = ((inactiveBinBelowProb sys u) ^ (sys.M - sys.Nu)) *
            (gaussianPDFReal _ _ u * ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u) := by
          ring
      _ ≤ 1 * (gaussianPDFReal _ _ u * ∏ q ∈ Finset.univ.erase g, activeBinExceedProb sys q u) :=
          mul_le_mul_of_nonneg_right h1_pow (mul_nonneg h0_pdf h0_prod)
      _ = _ := one_mul _
  rw [sum_integral_gaussianPDF_mul_prod_exceed] at hle_sum
  have hprod_le : (∏ q : Fin sys.Nu, activeBinExceedProb sys q Pth) ≤ 1 :=
    Finset.prod_le_one₀ (fun q _ ↦ (activeBinExceedProb_pos sys q Pth).le)
      (fun q _ ↦ (activeBinExceedProb_lt_one sys q Pth).le)
  exact le_trans hle_sum hprod_le

end Papers.arxiv_2111_10022
