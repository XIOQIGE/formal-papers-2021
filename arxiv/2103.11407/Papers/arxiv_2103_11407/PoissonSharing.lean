module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.HierarchicalRepresentations
public import Papers.arxiv_2103_11407.SpikeSlabRates
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.PointProcess.Poisson.Finite

import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Bernoulli--Poisson Sharing Laws, Rate Bridges, and Fisher--Soper Factorizations

Sequential customer thinning, newly-picked feature processes `\tilde{Z}_{j,i}`, across-group
Poisson sharing given `B₀`, bridges between measure-theoretic `ibpRate`/`ibpRateStep` and real
density integrals `psiRate`/`gammaRate`, the Poisson random measure representation of multivariate
CRMs, and Fisher--Soper multinomial-Poisson factorizations.

## Main declarations

- Multivariate CRM PRM construction and Proposition 2.1 subordinator domain check:
  `multivariateCRMFromPRM`, `multivariateCRMLaw_eq_map_poissonLaw`,
  `subordinator_laplace_Ioo_counterexample`.
- Atomic and finite-base Poisson random measures: `poissonLaw_fixedAtomMeasure`,
  `poissonLaw_sum_superposition`, `poissonLaw_sum_superposition_fixedAtomMeasure`,
  `poissonLaw_smul_eq_finitePoissonLaw`.
- Measure-theoretic spike-and-slab rates and real-density bridges:
  `thinnedMarkMeasure`, `ibpRateStep`, `ibpRate`, `ibpRate_eq_sum_ibpRateStep`,
  `ibpRateStep_pushRealToNNReal`, `ibpRate_pushRealToNNReal`.
- Customer-wise and across-group Poisson sharing (Proposition 2.2 and Remark `genAbernoulli`):
  `firstActiveAtomMeasure`, `activeSupportAtomMeasure`,
  `sum_firstActiveAtomMeasure_eq_activeSupportAtomMeasure`, `iIndepFun_firstActiveAtomMeasure`,
  `isPoissonRandomMeasure_firstActiveAtomMeasure`,
  `isPoissonRandomMeasure_activeSupportAtomMeasure`, `map_firstActiveAtomMeasure_ibp`,
  `map_activeSupportAtomMeasure_ibp`, `map_firstActiveAtomMeasure_fixedAtomMeasure`,
  `map_activeSupportAtomMeasure_fixedAtomMeasure`,
  `map_pi_firstActiveAtomMeasure_fixedAtomMeasure`,
  `map_pi_activeSupportAtomMeasure_fixedAtomMeasure`.
- Fisher--Soper multinomial-Poisson factorizations: `normalizedSimplex`, `uniformSimplex`,
  `pi_poissonMeasure_eq_bind_multinomial`, `pi_poissonMeasure_singleton_eq_multinomial_mul_poisson`,
  `pi_poissonMeasure_real_singleton_eq`.

## Source correspondence

Formalizes Section 2.3 (Corollary PRM construction and Proposition `` integration
domain check) and Section 2.4 (``, ``,
``, Proposition ``,
``, ``, ``, and Remark
``) of `arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`).

## Formalization notes

- Proposition `` (line 316) and Proposition `` (line 754)
  write `\int_0^1 (1 - e^{-s}) \rho_j(s) ds` instead of `\int_0^\infty (1 - e^{-u s}) \rho_j(s) ds`
  even when `\rho_j` is supported on `(0, \infty)`; see `subordinator_laplace_Ioo_counterexample`.
-/

public section
noncomputable section
open Convexity Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

/-! ### Section 2.3 Complements: Multivariate CRM PRM Law and Subordinator Domain Counterexample -/

section MultivariateCRMComplement
variable {X : Type*} [MeasurableSpace X]

/-- Extracts the `J`-tuple of component CRMs from a Poisson random measure `N` on
`X × (Fin J → ℝ≥0∞)`. -/
def multivariateCRMFromPRM {J : ℕ} (N : Measure (X × (Fin J → ℝ≥0∞))) (j : Fin J) : Measure X :=
  (N.withDensity fun p ↦ p.2 j).map Prod.fst

/-- Defining equation for `multivariateCRMFromPRM`. -/
theorem multivariateCRMFromPRM_def {J : ℕ} (N : Measure (X × (Fin J → ℝ≥0∞))) (j : Fin J) :
    multivariateCRMFromPRM N j = (N.withDensity fun p ↦ p.2 j).map Prod.fst := (rfl)

/-- `multivariateCRMFromPRM` is Giry-measurable into `Fin J → Measure X`. -/
@[fun_prop] theorem measurable_multivariateCRMFromPRM {J : ℕ} :
    Measurable (multivariateCRMFromPRM (X := X) (J := J)) :=
  measurable_pi_iff.mpr fun j ↦
    (Measure.measurable_map Prod.fst measurable_fst).comp
      (Measure.measurable_withDensity_const ((measurable_pi_apply j).comp measurable_snd))

/-- **Corollary 2.1 (Poisson random measure construction of `multivariateCRMLaw`)**: when `G₀` is
finite, `τ₀` satisfies Lévy integrability, and `jointSubordinatorLevyMeasure τ₀ ν` is `σ`-finite,
`multivariateCRMLaw G₀ τ₀ ν` equals the pushforward of
`(G₀.prod (jointSubordinatorLevyMeasure τ₀ ν)).poissonLaw` under `multivariateCRMFromPRM`. -/
theorem multivariateCRMLaw_eq_map_poissonLaw {J : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    [SigmaFinite (jointSubordinatorLevyMeasure τ₀ ν)] :
    multivariateCRMLaw G₀ τ₀ ν =
      (G₀.prod (jointSubordinatorLevyMeasure τ₀ ν)).poissonLaw.map multivariateCRMFromPRM := by
  refine measure_pi_eq_of_joint_laplaceFunctional_eq fun f hf ↦ ?_
  rw [laplaceFunctional_multivariateCRMLaw G₀ τ₀ hτ₀ ν hf]
  have hmZ : Measurable fun μ : Fin J → Measure X ↦
      (ENNReal.expNeg (∑ j, ∫⁻ x, f j x ∂μ j) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (Measure.measurable_lintegral (hf j)).comp (measurable_pi_apply j)))
  rw [lintegral_map hmZ measurable_multivariateCRMFromPRM]
  let F : X × (Fin J → ℝ≥0∞) → ℝ≥0∞ := fun p ↦ ∑ j, p.2 j * f j p.1
  have hF : Measurable F := Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_pi_apply j).comp measurable_snd).mul ((hf j).comp measurable_fst)
  have hlin (N : Measure (X × (Fin J → ℝ≥0∞))) :
      ∑ j, ∫⁻ x, f j x ∂multivariateCRMFromPRM N j = ∫⁻ p, F p ∂N := by
    have hterm (j : Fin J) : ∫⁻ x, f j x ∂multivariateCRMFromPRM N j =
        ∫⁻ p, p.2 j * f j p.1 ∂N := by
      have hm1 : Measurable fun p : X × (Fin J → ℝ≥0∞) ↦ p.2 j :=
        (measurable_pi_apply j).comp measurable_snd
      have hm2 : Measurable fun p : X × (Fin J → ℝ≥0∞) ↦ f j p.1 :=
        (hf j).comp measurable_fst
      rw [multivariateCRMFromPRM_def, lintegral_map (hf j) measurable_fst,
        lintegral_withDensity_eq_lintegral_mul₀ (μ := N) hm1.aemeasurable hm2.aemeasurable]
      rfl
    simp_rw [hterm]
    exact (lintegral_finsetSum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp measurable_snd).mul ((hf j).comp measurable_fst)).symm
  simp_rw [hlin]
  have hPL := Measure.laplaceFunctional_poissonLaw (G₀.prod (jointSubordinatorLevyMeasure τ₀ ν)) hF
  rw [Measure.laplaceFunctional_def] at hPL; simp only [id_eq] at hPL
  have hm1 : Measurable fun p : X × (Fin J → ℝ≥0∞) ↦ 1 - (ENNReal.expNeg (F p) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hF))
  rw [hPL, lintegral_prod _ hm1.aemeasurable]

/-- **Counterexample to the truncated `(0, 1)` subordinator integral in Proposition 2.1**:
for the Gamma Lévy density `ρ = gammaLevyDensityNN 1 1` on `(0, ∞)` (Section 2.5.1, `θ = ζ = 1`),
`-log E[exp(-σ(1))] = log 2` equals `∫_{s > 0} (1 - exp(-s)) ρ(s) ds`, which is strictly larger
than the printed `(0, 1)` integral `∫_{0 < s < 1} (1 - exp(-s)) ρ(s) ds`. -/
theorem subordinator_laplace_Ioo_counterexample :
    let ν := gammaLevyMeasureNNReal 1 1
    let ρ := gammaLevyDensityNN 1 1
    ∫⁻ v, (ENNReal.expNeg v : ℝ≥0∞) ∂subordinatorLaw ν 1 =
      ENNReal.ofReal (Real.exp (-Real.log 2)) ∧
    ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s)) * ρ s = Real.log 2 ∧
    ∫ s in Ioo (0 : ℝ) 1, (1 - Real.exp (-s)) * ρ s ≠ Real.log 2 := by
  intro ν ρ
  have hlap : ∫⁻ v, (ENNReal.expNeg v : ℝ≥0∞) ∂subordinatorLaw ν 1 =
      ENNReal.ofReal (Real.exp (-Real.log 2)) := by
    have h1 := laplace_subordinatorLaw ν 1 1
    have hfrul := lintegral_one_sub_expNeg_gammaLevyMeasureNNReal zero_lt_one zero_lt_one 1
    simp only [ENNReal.coe_one, one_mul, mul_one, NNReal.coe_one, div_one,
      show (1 : ℝ) + 1 = 2 by norm_num] at h1 hfrul
    rw [h1, hfrul]
    have hnn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hcoe : ENNReal.ofReal (Real.log 2) = (Real.toNNReal (Real.log 2) : ℝ≥0∞) := rfl
    rw [hcoe, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, Real.coe_toNNReal _ hnn]
  have hIoi : ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s)) * ρ s = Real.log 2 := by
    have hgg := integral_one_sub_exp_mul_ggLevyDensity (α := 0) (ζ := 1) (θ := 1) (κ := 1)
      zero_lt_one zero_le_one (fun _ ↦ zero_lt_one) zero_le_one
    rw [ggLaplaceExponent_zero, one_mul, div_one, show (1 : ℝ) + 1 = 2 by norm_num] at hgg
    refine (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_).trans hgg
    dsimp only [ρ]
    rw [mul_one, gammaLevyDensityNN_eq_ggLevyDensity]
  refine ⟨hlap, hIoi, ?_⟩
  rw [← hIoi]
  have hint_all : IntegrableOn (fun s ↦ (1 - Real.exp (-s)) * ρ s) (Ioi 0) := by
    refine (integrableOn_one_sub_exp_mul_ggLevyDensity (α := 0) (ζ := 1) (θ := 1) (κ := 1)
      zero_lt_one zero_le_one (fun _ ↦ zero_lt_one) zero_le_one).congr_fun (fun s _ ↦ ?_)
      measurableSet_Ioi
    dsimp only [ρ]
    rw [mul_one, gammaLevyDensityNN_eq_ggLevyDensity]
  have hsplit : ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s)) * ρ s =
      (∫ s in Ioo (0 : ℝ) 1, (1 - Real.exp (-s)) * ρ s) +
        ∫ s in Ici (1 : ℝ), (1 - Real.exp (-s)) * ρ s := by
    rw [← Ioo_union_Ici_eq_Ioi zero_lt_one, setIntegral_union
      (Set.disjoint_left.mpr fun x (hx1 : x ∈ Ioo 0 1) (hx2 : x ∈ Ici 1) ↦
        not_lt_of_ge hx2 hx1.2)
      measurableSet_Ici (hint_all.mono_set Ioo_subset_Ioi_self)
      (hint_all.mono_set (Ici_subset_Ioi.mpr zero_lt_one))]
  have htail_pos : 0 < ∫ s in Ici (1 : ℝ), (1 - Real.exp (-s)) * ρ s := by
    have hsub : Icc (1 : ℝ) 2 ⊆ Ici (1 : ℝ) := Icc_subset_Ici_self
    have hnn : ∀ s ∈ Ici (1 : ℝ), 0 ≤ (1 - Real.exp (-s)) * ρ s := fun s hs ↦ by
      have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
      dsimp only [ρ]
      rw [gammaLevyDensityNN_def, ite_eq_left hs0]
      have h1 : 0 ≤ 1 - Real.exp (-s) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      positivity
    refine lt_of_lt_of_le ?_ (setIntegral_mono_set (hint_all.mono_set
      (Ici_subset_Ioi.mpr zero_lt_one)) ((ae_restrict_iff' measurableSet_Ici).mpr
        (ae_of_all _ hnn)) hsub.eventuallySubset)
    have h1e : 0 < (1 - Real.exp (-1)) * (1 / 2 * Real.exp (-2)) := by
      have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      positivity
    have hlow : ∀ s ∈ Icc (1 : ℝ) 2,
        (1 - Real.exp (-1)) * (1 / 2 * Real.exp (-2)) ≤ (1 - Real.exp (-s)) * ρ s := by
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
      dsimp only [ρ]
      rw [gammaLevyDensityNN_def, ite_eq_left hs0, neg_one_mul]
      have hA : 1 - Real.exp (-1) ≤ 1 - Real.exp (-s) :=
        sub_le_sub_left (Real.exp_le_exp.mpr (by linarith [hs.1])) 1
      have hB : 1 / 2 * Real.exp (-2) ≤ 1 / s * Real.exp (-s) :=
        mul_le_mul (one_div_le_one_div_of_le hs0 hs.2)
          (Real.exp_le_exp.mpr (by linarith [hs.2])) (Real.exp_nonneg _) (by positivity)
      exact mul_le_mul hA hB (by positivity)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hs.1])))
    calc (0 : ℝ) < (1 - Real.exp (-1)) * (1 / 2 * Real.exp (-2)) := h1e
      _ = ∫ _ in Icc (1 : ℝ) 2, (1 - Real.exp (-1)) * (1 / 2 * Real.exp (-2)) := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]; norm_num
      _ ≤ ∫ s in Icc (1 : ℝ) 2, (1 - Real.exp (-s)) * ρ s :=
          setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
            (hint_all.mono_set (hsub.trans (Ici_subset_Ioi.mpr zero_lt_one)))
            measurableSet_Icc hlow
  linarith

end MultivariateCRMComplement

/-! ### Section 2.4: Bernoulli--Poisson Sharing and Fisher--Soper Factorizations -/

section BernoulliPoissonSharing
variable {X : Type*} [MeasurableSpace X]

/-- A Poisson random measure with scaled purely atomic `σ`-finite intensity
`γ • fixedAtomMeasure Y τ` equals the extended fixed-atom law with `Poisson(γ * τ_k)` weights. -/
theorem poissonLaw_fixedAtomMeasure {ι : Type*} [Countable ι]
    (Y : ι → X) (τ : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure Y τ)] (γ : ℝ≥0) :
    (γ • fixedAtomMeasure Y τ).poissonLaw =
      fixedAtomLawENNReal Y
        (fun k ↦ (poissonMeasure (γ * τ k)).map (Nat.cast : ℕ → ℝ≥0∞)) := by
  have h := Measure.map_eq_of_laplaceFunctional_eq (P := (γ • fixedAtomMeasure Y τ).poissonLaw)
    (Q := fixedAtomLawENNReal Y (fun k ↦ (poissonMeasure (γ * τ k)).map (Nat.cast : ℕ → ℝ≥0∞)))
    (N := id) (M := id) aemeasurable_id aemeasurable_id fun f hf ↦ ?_
  · simpa only [Measure.map_id] using h
  · have hm : Measurable fun x : X ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) :=
      measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf))
    rw [Measure.laplaceFunctional_poissonLaw _ hf, laplaceFunctional_fixedAtomLawENNReal Y _ hf,
      lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, lintegral_fixedAtomMeasure Y τ hm,
      ← ENNReal.tsum_mul_left, ENNReal.coe_expNeg_tsum]
    refine tprod_congr fun k ↦ ?_
    have hmk : Measurable fun x : ℝ≥0∞ ↦ (ENNReal.expNeg (x * f (Y k)) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (measurable_id.mul_const (f (Y k))))
    rw [lintegral_map hmk Measurable.of_discrete]
    have hcomm (n : ℕ) : (n : ℝ≥0∞) * f (Y k) = f (Y k) * (n : ℝ≥0∞) := mul_comm _ _
    simp_rw [hcomm]
    rw [lintegral_expNeg_mul_natCast_poissonMeasure, ENNReal.coe_mul, mul_assoc]

/-- Superposing independent Poisson random measures with scaled intensities `(γ i) • B₀` yields
a Poisson random measure with total intensity `(∑ i, γ i) • B₀`. -/
theorem poissonLaw_sum_superposition {M : ℕ}
    (B₀ : Measure X) [SigmaFinite B₀] (γ : Fin M → ℝ≥0) :
    (Measure.pi fun i : Fin M ↦ (γ i • B₀).poissonLaw).map (fun Z ↦ ∑ i, Z i) =
      ((∑ i, γ i) • B₀).poissonLaw := by
  have hmSum : Measurable fun Z : Fin M → Measure X ↦ ∑ i, Z i :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have h := Measure.map_eq_of_laplaceFunctional_eq
    (P := Measure.pi fun i : Fin M ↦ (γ i • B₀).poissonLaw)
    (Q := ((∑ i, γ i) • B₀).poissonLaw)
    (N := fun Z ↦ ∑ i, Z i) (M := id) hmSum.aemeasurable aemeasurable_id fun f hf ↦ ?_
  · simpa only [Measure.map_id] using h
  · have hind : iIndepFun (fun i (Z : Fin M → Measure X) ↦ Z i)
        (Measure.pi fun i : Fin M ↦ (γ i • B₀).poissonLaw) :=
      iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    rw [hind.laplaceFunctional_finset_sum (fun i ↦ measurable_pi_apply i) hf Finset.univ,
      Measure.laplaceFunctional_poissonLaw _ hf, lintegral_smul_measure, ENNReal.smul_def,
      smul_eq_mul]
    have hterm (i : Fin M) :
        (Measure.pi fun j : Fin M ↦ (γ j • B₀).poissonLaw).laplaceFunctional (fun Z ↦ Z i) f =
          (ENNReal.expNeg ((γ i : ℝ≥0∞) *
            ∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂B₀) : ℝ≥0∞) := by
      have hmp := (measurePreserving_eval
        (fun j : Fin M ↦ (γ j • B₀).poissonLaw) i).lintegral_comp
        (Measure.measurable_expNeg_lintegral measurable_id hf)
      have hPL := Measure.laplaceFunctional_poissonLaw (γ i • B₀) hf
      rw [Measure.laplaceFunctional_def] at hPL ⊢; simp only [id_eq] at hmp hPL
      rw [hmp, hPL, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    simp_rw [hterm]
    rw [← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← Finset.sum_mul,
      ENNReal.ofNNReal_finsetSum]

/-- On an atomic base `B₀ = fixedAtomMeasure Y τ`, superposing independent Poisson random measures
with intensities `(γ i) • B₀` yields the fixed-atom law with `Poisson((∑ i, γ i) * τ_k)`
weights. -/
theorem poissonLaw_sum_superposition_fixedAtomMeasure {ι : Type*} [Countable ι] {M : ℕ}
    (Y : ι → X) (τ : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure Y τ)] (γ : Fin M → ℝ≥0) :
    (Measure.pi fun i : Fin M ↦ (γ i • fixedAtomMeasure Y τ).poissonLaw).map (fun Z ↦ ∑ i, Z i) =
      fixedAtomLawENNReal Y
        (fun k ↦ (poissonMeasure ((∑ i, γ i) * τ k)).map (Nat.cast : ℕ → ℝ≥0∞)) := by
  rw [poissonLaw_sum_superposition (fixedAtomMeasure Y τ) γ,
    poissonLaw_fixedAtomMeasure Y τ (∑ i, γ i)]

/-- **Equations `(2.15)`--`(2.17)` (`pickedprocess`, `pickedprocessM`)**: for any nonzero finite
base measure `B₀`, `(γ • B₀).poissonLaw` equals `finitePoissonLaw (γ * (B₀ univ).toNNReal) B̄₀`,
the law of `∑ ℓ ∈ range ξ, δ_{ω_ℓ}` with `ξ ~ Poisson(γ * B₀(univ))` and i.i.d. `ω_ℓ ~ B̄₀`. -/
theorem poissonLaw_smul_eq_finitePoissonLaw (B₀ : Measure X) [IsFiniteMeasure B₀]
    (hB₀ : B₀ Set.univ ≠ 0) (γ : ℝ≥0) :
    (γ • B₀).poissonLaw =
      finitePoissonLaw (γ * (B₀ Set.univ).toNNReal) ((B₀ Set.univ)⁻¹ • B₀) := by
  let _ : IsProbabilityMeasure ((B₀ Set.univ)⁻¹ • B₀) := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hB₀ (measure_ne_top B₀ Set.univ)]⟩
  have h := Measure.map_eq_of_laplaceFunctional_eq (P := (γ • B₀).poissonLaw)
    (Q := finitePoissonLaw (γ * (B₀ Set.univ).toNNReal) ((B₀ Set.univ)⁻¹ • B₀))
    (N := id) (M := id) aemeasurable_id aemeasurable_id fun f hf ↦ ?_
  · simpa only [Measure.map_id] using h
  · rw [Measure.laplaceFunctional_poissonLaw _ hf, laplaceFunctional_finitePoissonLaw _ _ hf]
    simp only [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul,
      ENNReal.coe_toNNReal (measure_ne_top B₀ Set.univ)]
    rw [mul_assoc (γ : ℝ≥0∞), ← mul_assoc (B₀ Set.univ),
      ENNReal.mul_inv_cancel hB₀ (measure_ne_top B₀ Set.univ), one_mul]

/-- Sequential thinning of Lévy measure `ν` after `i` customers fail to activate a feature under
mark kernel `G`: `ν.withDensity (fun s ↦ (G s {0}) ^ i * G s ({0}ᶜ))`. -/
def thinnedMarkMeasure (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) (i : ℕ) : Measure ℝ≥0 :=
  ν.withDensity (fun s ↦ (G s {0}) ^ i * G s ({0}ᶜ))

/-- Defining equation for `thinnedMarkMeasure`. -/
theorem thinnedMarkMeasure_def (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) (i : ℕ) :
    thinnedMarkMeasure ν G i = ν.withDensity (fun s ↦ (G s {0}) ^ i * G s ({0}ᶜ)) := (rfl)

/-- Expected number of newly active features for customer `i + 1` per unit base mass:
`∫⁻ s, (G s {0}) ^ i * G s ({0}ᶜ) ∂ν`. -/
def ibpRateStep (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ s, (G s {0}) ^ i * G s ({0}ᶜ) ∂ν

/-- Defining equation for `ibpRateStep`. -/
theorem ibpRateStep_def (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) (i : ℕ) :
    ibpRateStep ν G i = ∫⁻ s, (G s {0}) ^ i * G s ({0}ᶜ) ∂ν := (rfl)

/-- Total active-feature rate over `M` customers per unit base mass:
`∫⁻ s, (1 - (G s {0}) ^ M) ∂ν`. -/
def ibpRate (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) (M : ℕ) : ℝ≥0∞ :=
  ∫⁻ s, (1 - (G s {0}) ^ M) ∂ν

/-- Defining equation for `ibpRate`. -/
theorem ibpRate_def (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) (M : ℕ) :
    ibpRate ν G M = ∫⁻ s, (1 - (G s {0}) ^ M) ∂ν := (rfl)

private lemma one_sub_pow_eq_sum_geom {p : ℝ≥0∞} (hp : p ≤ 1) (M : ℕ) :
    1 - p ^ M = ∑ i ∈ Finset.range M, p ^ i * (1 - p) := by
  let q : ℝ≥0 := p.toNNReal
  have hq_coe : (q : ℝ≥0∞) = p := ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp)
  have hq_le : q ≤ 1 := ENNReal.coe_le_coe.mp (hq_coe.symm ▸ hp)
  rw [← hq_coe, ← ENNReal.coe_one, ← ENNReal.coe_pow, ← ENNReal.coe_sub, ← ENNReal.coe_sub]
  simp_rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.ofNNReal_finsetSum]
  congr 1; induction M with
  | zero => simp
  | succ M ih =>
    have hpow : q ^ (M + 1) ≤ q ^ M := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg q.coe_nonneg M) hq_le
    have hpow1 : q ^ M ≤ 1 := pow_le_one₀ q.coe_nonneg hq_le
    have hmul : q ^ M * (1 - q) = q ^ M - q ^ (M + 1) := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_sub hq_le, NNReal.coe_sub hpow, NNReal.coe_one,
        NNReal.coe_pow, NNReal.coe_pow, pow_succ]
      ring
    rw [Finset.sum_range_succ, ← ih, hmul, tsub_add_tsub_cancel hpow1 hpow]

/-- **Active-feature rate identity** (Equation `(2.11)` / `genpsi`): for any Markov kernel `G`,
`ibpRate ν G M = ∑ i ∈ Finset.range M, ibpRateStep ν G i`. -/
theorem ibpRate_eq_sum_ibpRateStep (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] (M : ℕ) :
    ibpRate ν G M = ∑ i ∈ Finset.range M, ibpRateStep ν G i := by
  have hm0 : Measurable fun s : ℝ≥0 ↦ G s {0} :=
    (Measure.measurable_coe (measurableSet_singleton 0)).comp G.measurable
  have hm1 : Measurable fun s : ℝ≥0 ↦ G s ({0}ᶜ) :=
    (Measure.measurable_coe (measurableSet_singleton 0).compl).comp G.measurable
  have hpt (s : ℝ≥0) : 1 - (G s {0}) ^ M = ∑ i ∈ Finset.range M, (G s {0}) ^ i * G s ({0}ᶜ) := by
    have hcompl : G s ({0}ᶜ) = 1 - G s {0} := by
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ]
    simp_rw [hcompl]; exact one_sub_pow_eq_sum_geom prob_le_one M
  rw [ibpRate_def]
  simp_rw [hpt, ibpRateStep_def]
  exact lintegral_finsetSum (Finset.range M) fun i _ ↦ (hm0.pow_const i).mul hm1

/-- Bridge between `ibpRateStep` on a Lebesgue-density `ℝ≥0` Lévy measure and `gammaRate`. -/
theorem ibpRateStep_pushRealToNNReal {π_A ρ : ℝ → ℝ} (hπ_m : Measurable π_A) (hρ_m : Measurable ρ)
    (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x)
    (hπ0 : ∀ x > 0, 0 ≤ π_A x) (hπ1 : ∀ x > 0, π_A x ≤ 1)
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (hG0 : ∀ s : ℝ≥0, 0 < (s : ℝ) → G s {0} = ENNReal.ofReal (1 - π_A s))
    (i : ℕ) (hint : IntegrableOn (fun s ↦ π_A s * (1 - π_A s) ^ i * ρ s) (Ioi 0)) :
    ibpRateStep ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal) G i =
      ENNReal.ofReal (gammaRate π_A ρ (i + 1)) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have hm : Measurable fun s : ℝ≥0 ↦ (G s {0}) ^ i * G s ({0}ᶜ) :=
    (((Measure.measurable_coe (measurableSet_singleton 0)).comp G.measurable).pow_const i).mul
      ((Measure.measurable_coe (measurableSet_singleton 0).compl).comp G.measurable)
  rw [ibpRateStep_def, lintegral_map hm measurable_real_toNNReal]
  have hIic0 : μ (Iic (0 : ℝ)) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [hρ_zero x hx]
  have hae_pos : ∀ᵐ x ∂μ, 0 < x := by rw [ae_iff]; convert hIic0 using 2; ext x; simp
  have hcongr : (fun x : ℝ ↦ (G x.toNNReal {0}) ^ i * G x.toNNReal ({0}ᶜ)) =ᵐ[μ]
      fun x : ℝ ↦ ENNReal.ofReal (π_A x * (1 - π_A x) ^ i) := by
    filter_upwards [hae_pos] with x hx
    have hxs : (0 : ℝ) < (x.toNNReal : ℝ) := by rwa [Real.coe_toNNReal x hx.le]
    have hcompl : G x.toNNReal ({0}ᶜ) = 1 - G x.toNNReal {0} := by
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ]
    rw [hcompl, hG0 x.toNNReal hxs, Real.coe_toNNReal x hx.le,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr (hπ1 x hx)), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr (hπ1 x hx)), sub_sub_cancel,
      ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr (hπ1 x hx)) i), mul_comm]
  have hres : μ = μ.restrict (Ioi (0 : ℝ)) := (Measure.restrict_eq_self_of_ae_mem hae_pos).symm
  rw [lintegral_congr_ae hcongr, hres]
  change ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (π_A x * (1 - π_A x) ^ i) ∂μ = _
  rw [show μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) from rfl,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hρ_m.ennreal_ofReal (by fun_prop)
      measurableSet_Ioi]
  have hmul : ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (ρ x) * ENNReal.ofReal (π_A x * (1 - π_A x) ^ i) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (π_A x * (1 - π_A x) ^ i * ρ x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [← ENNReal.ofReal_mul (hρ_nn x hx), mul_comm]
  simp only [Pi.mul_apply]
  rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦
      mul_nonneg (mul_nonneg (hπ0 x hx) (pow_nonneg (sub_nonneg.mpr (hπ1 x hx)) i))
        (hρ_nn x hx))),
    gammaRate_succ]

/-- Bridge between `ibpRate` on a Lebesgue-density `ℝ≥0` Lévy measure and `psiRate`. -/
theorem ibpRate_pushRealToNNReal {π_A ρ : ℝ → ℝ} (hπ_m : Measurable π_A) (hρ_m : Measurable ρ)
    (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x)
    (hπ0 : ∀ x > 0, 0 ≤ π_A x) (hπ1 : ∀ x > 0, π_A x ≤ 1)
    (G : Kernel ℝ≥0 ℝ≥0)
    (hG0 : ∀ s : ℝ≥0, 0 < (s : ℝ) → G s {0} = ENNReal.ofReal (1 - π_A s))
    (M : ℕ) (hint : IntegrableOn (fun s ↦ (1 - (1 - π_A s) ^ M) * ρ s) (Ioi 0)) :
    ibpRate ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal) G M =
      ENNReal.ofReal (psiRate π_A ρ M) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have hm : Measurable fun s : ℝ≥0 ↦ 1 - (G s {0}) ^ M :=
    measurable_const.sub
      (((Measure.measurable_coe (measurableSet_singleton 0)).comp G.measurable).pow_const M)
  rw [ibpRate_def, lintegral_map hm measurable_real_toNNReal]
  have hIic0 : μ (Iic (0 : ℝ)) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [hρ_zero x hx]
  have hae_pos : ∀ᵐ x ∂μ, 0 < x := by rw [ae_iff]; convert hIic0 using 2; ext x; simp
  have hcongr : (fun x : ℝ ↦ 1 - (G x.toNNReal {0}) ^ M) =ᵐ[μ]
      fun x : ℝ ↦ ENNReal.ofReal (1 - (1 - π_A x) ^ M) := by
    filter_upwards [hae_pos] with x hx
    have hxs : (0 : ℝ) < (x.toNNReal : ℝ) := by rwa [Real.coe_toNNReal x hx.le]
    rw [hG0 x.toNNReal hxs, Real.coe_toNNReal x hx.le,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr (hπ1 x hx)), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr (hπ1 x hx)) M)]
  have hres : μ = μ.restrict (Ioi (0 : ℝ)) := (Measure.restrict_eq_self_of_ae_mem hae_pos).symm
  rw [lintegral_congr_ae hcongr, hres]
  change ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - (1 - π_A x) ^ M) ∂μ = _
  rw [show μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) from rfl,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hρ_m.ennreal_ofReal (by fun_prop)
      measurableSet_Ioi]
  have hmul : ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (ρ x) * ENNReal.ofReal (1 - (1 - π_A x) ^ M) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - (1 - π_A x) ^ M) * ρ x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [← ENNReal.ofReal_mul (hρ_nn x hx), mul_comm]
  simp only [Pi.mul_apply]
  rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦
      mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hπ1 x hx))
        (by linarith [hπ0 x hx]))) (hρ_nn x hx))),
    psiRate_def]

private def firstActiveSet (X : Type*) (M : ℕ) (i : Fin M) : Set ((X × ℝ≥0) × (Fin M → ℝ≥0)) :=
  {p | (∀ k < i, p.2 k = 0) ∧ p.2 i ≠ 0}

private lemma measurableSet_firstActiveSet {M : ℕ} (i : Fin M) :
    MeasurableSet (firstActiveSet X M i) := by
  have heq : firstActiveSet X M i =
      (⋂ k ∈ {k : Fin M | k < i}, (fun p : (X × ℝ≥0) × (Fin M → ℝ≥0) ↦ p.2 k) ⁻¹' {0}) ∩
        (fun p : (X × ℝ≥0) × (Fin M → ℝ≥0) ↦ p.2 i) ⁻¹' ({0}ᶜ) := by
    ext p; simp [firstActiveSet]
  rw [heq]
  exact (MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
    ((measurable_pi_apply k).comp measurable_snd) (measurableSet_singleton 0)).inter
    (((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton 0).compl)

private def activeSupportSet (X : Type*) (M : ℕ) : Set ((X × ℝ≥0) × (Fin M → ℝ≥0)) :=
  {p | ∃ i : Fin M, p.2 i ≠ 0}

private lemma measurableSet_activeSupportSet {M : ℕ} :
    MeasurableSet (activeSupportSet X M) := by
  have heq : activeSupportSet X M =
      ⋃ i : Fin M, (fun p : (X × ℝ≥0) × (Fin M → ℝ≥0) ↦ p.2 i) ⁻¹' ({0}ᶜ) := by
    ext p; simp [activeSupportSet]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦
    ((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton 0).compl

omit [MeasurableSpace X] in
private lemma pairwise_disjoint_firstActiveSet (M : ℕ) :
    Pairwise (Disjoint on firstActiveSet X M) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun p hi hj ↦ ?_
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hi.2 (hj.1 i hlt)
  · exact hj.2 (hi.1 j hlt)

omit [MeasurableSpace X] in
private lemma iUnion_firstActiveSet_eq (M : ℕ) :
    (⋃ i : Fin M, firstActiveSet X M i) = activeSupportSet X M := by
  classical
  ext p
  simp only [mem_iUnion, firstActiveSet, activeSupportSet, mem_ofPred_eq]
  constructor
  · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    let S : Finset (Fin M) := Finset.univ.filter fun k ↦ p.2 k ≠ 0
    have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    refine ⟨S.min' hS, fun k hk ↦ ?_, (Finset.mem_filter.mp (S.min'_mem hS)).2⟩
    by_contra hk0
    exact (not_lt.mpr (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩))) hk

/-- Point measure on `X` of features newly selected by customer `i` (`\tilde{Z}_{j,i}`): atoms
with `p.2 k = 0` for all `k < i` and `p.2 i ≠ 0`. -/
def firstActiveAtomMeasure {M : ℕ} (i : Fin M)
    (N : Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) : Measure X :=
  (N.restrict (firstActiveSet X M i)).map (Prod.fst ∘ Prod.fst)

/-- Defining equation for `firstActiveAtomMeasure`. -/
theorem firstActiveAtomMeasure_def {M : ℕ} (i : Fin M)
    (N : Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) :
    firstActiveAtomMeasure i N =
      (N.restrict {p | (∀ k < i, p.2 k = 0) ∧ p.2 i ≠ 0}).map (Prod.fst ∘ Prod.fst) := (rfl)

/-- `firstActiveAtomMeasure i` is Giry-measurable. -/
@[fun_prop] theorem measurable_firstActiveAtomMeasure {M : ℕ} (i : Fin M) :
    Measurable (firstActiveAtomMeasure (X := X) (M := M) i) :=
  (Measure.measurable_map _ (measurable_fst.comp measurable_fst)).comp
    (Measure.measurable_restrict_const (measurableSet_firstActiveSet i))

/-- Point measure on `X` of all features selected by at least one customer (`∑ i, \tilde{Z}_{j,i}`):
atoms with `∃ i : Fin M, p.2 i ≠ 0`. -/
def activeSupportAtomMeasure {M : ℕ}
    (N : Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) : Measure X :=
  (N.restrict (activeSupportSet X M)).map (Prod.fst ∘ Prod.fst)

/-- Defining equation for `activeSupportAtomMeasure`. -/
theorem activeSupportAtomMeasure_def {M : ℕ}
    (N : Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) :
    activeSupportAtomMeasure N =
      (N.restrict {p | ∃ i : Fin M, p.2 i ≠ 0}).map (Prod.fst ∘ Prod.fst) := (rfl)

/-- `activeSupportAtomMeasure` is Giry-measurable. -/
@[fun_prop] theorem measurable_activeSupportAtomMeasure {M : ℕ} :
    Measurable (activeSupportAtomMeasure (X := X) (M := M)) :=
  (Measure.measurable_map _ (measurable_fst.comp measurable_fst)).comp
    (Measure.measurable_restrict_const measurableSet_activeSupportSet)

/-- Pathwise decomposition of all active features into newly activated customer dishes:
`∑ i, firstActiveAtomMeasure i N = activeSupportAtomMeasure N`. -/
theorem sum_firstActiveAtomMeasure_eq_activeSupportAtomMeasure {M : ℕ}
    (N : Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) :
    ∑ i : Fin M, firstActiveAtomMeasure i N = activeSupportAtomMeasure N := by
  have hfst : Measurable (Prod.fst ∘ Prod.fst : (X × ℝ≥0) × (Fin M → ℝ≥0) → X) :=
    measurable_fst.comp measurable_fst
  have hres : N.restrict (activeSupportSet X M) =
      ∑ i : Fin M, N.restrict (firstActiveSet X M i) := by
    rw [← iUnion_firstActiveSet_eq,
      Measure.restrict_iUnion (pairwise_disjoint_firstActiveSet M) measurableSet_firstActiveSet,
      Measure.sum_fintype]
  ext A hA
  simp only [activeSupportAtomMeasure, firstActiveAtomMeasure, hres, Measure.map_apply hfst hA,
    _root_.sum_apply]

private lemma map_restrict_firstActiveSet_markedIBPIntensity
    (B : Measure X) [SigmaFinite B] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) (i : Fin M) :
    ((markedIBPIntensity B ν G M).restrict (firstActiveSet X M i)).map (Prod.fst ∘ Prod.fst) =
      (ibpRateStep ν G i.val) • B := by
  have hfst : Measurable (Prod.fst ∘ Prod.fst : (X × ℝ≥0) × (Fin M → ℝ≥0) → X) :=
    measurable_fst.comp measurable_fst
  ext A hA
  rw [Measure.map_apply hfst hA, Measure.restrict_apply (hfst hA), markedIBPIntensity_def,
    Measure.compProd_apply ((hfst hA).inter (measurableSet_firstActiveSet i)),
    smul_apply, smul_eq_mul]
  let T : Fin M → Set ℝ≥0 := fun k ↦ if k < i then {0} else if k = i then {0}ᶜ else Set.univ
  have hprod_pi (s : ℝ≥0) : (∏ k : Fin M, G s (T k)) = (G s {0}) ^ i.val * G s ({0}ᶜ) := by
    let g : Fin M → ℝ≥0∞ := fun k ↦ if k < i then G s {0} else if k = i then G s ({0}ᶜ) else 1
    have hpt (k : Fin M) : G s (T k) = g k := by
      dsimp [T, g]; split_ifs <;> simp [measure_univ]
    simp_rw [hpt]
    have hsplit : Finset.univ = insert i (Finset.univ.filter (· < i)) ∪
        Finset.univ.filter (fun k : Fin M ↦ i < k) := by
      ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and, true_iff]
      rcases lt_trichotomy k i with h | rfl | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr h
    have hdisj : Disjoint (insert i (Finset.univ.filter (· < i)))
        (Finset.univ.filter fun k : Fin M ↦ i < k) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      rcases hk1 with rfl | hlt
      · exact lt_irrefl _ hk2
      · exact lt_asymm hlt hk2
    have hni : i ∉ Finset.univ.filter (· < i) := by
      intro hmem; exact lt_irrefl i (Finset.mem_filter.mp hmem).2
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_insert hni]
    have h1 : g i = G s ({0}ᶜ) := by dsimp [g]; rw [ite_eq_right (lt_irrefl i), ite_eq_left rfl]
    have h2 : ∏ k ∈ Finset.univ.filter (· < i), g k = (G s {0}) ^ i.val := by
      have hflt : Finset.univ.filter (fun k : Fin M ↦ k < i) = Finset.Iio i := by
        ext k; simp
      have hc : (Finset.univ.filter (· < i)).card = i.val := by
        rw [hflt, Fin.card_Iio]
      rw [← hc, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hki : k < i := (Finset.mem_filter.mp hk).2
      dsimp [g]; rw [ite_eq_left hki]
    have h3 : ∏ k ∈ Finset.univ.filter (fun k : Fin M ↦ i < k), g k = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hlt := (Finset.mem_filter.mp hk).2
        dsimp [g]; rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_right hlt.ne']
    rw [h1, h2, h3, mul_one, mul_comm]
  refine (lintegral_congr
    (g := fun q : X × ℝ≥0 ↦ A.indicator (fun _ ↦ (G q.2 {0}) ^ i.val * G q.2 ({0}ᶜ)) q.1)
    fun q ↦ ?_).trans ?_
  · rw [Kernel.comap_apply, piMarkKernel_apply]
    by_cases hq : q.1 ∈ A
    · rw [indicator_of_mem hq]
      have hset : Prod.mk q ⁻¹' ((Prod.fst ∘ Prod.fst) ⁻¹' A ∩ firstActiveSet X M i) =
          Set.pi Set.univ T := by
        ext v; simp only [mem_preimage, mem_inter_iff, Function.comp_apply, hq, true_and,
          firstActiveSet, mem_ofPred_eq, Set.mem_univ_pi, T]
        constructor
        · intro ⟨h1, h2⟩ k; split_ifs with hk1 hk2
          · exact h1 k hk1
          · exact hk2 ▸ h2
          · trivial
        · intro hv; refine ⟨fun k hk ↦ ?_, ?_⟩
          · have hvk := hv k; rw [ite_eq_left hk] at hvk; exact hvk
          · have hvi := hv i; rw [ite_eq_right (lt_irrefl i), ite_eq_left rfl] at hvi; exact hvi
      rw [hset, Measure.pi_pi (fun _ : Fin M ↦ G q.2) T, hprod_pi]
    · rw [indicator_of_notMem hq]
      have hset : Prod.mk q ⁻¹' ((Prod.fst ∘ Prod.fst) ⁻¹' A ∩ firstActiveSet X M i) = ∅ := by
        ext v; simp [hq]
      rw [hset, measure_empty]
  · have hm_ind : Measurable fun q : X × ℝ≥0 ↦
        A.indicator (fun _ ↦ (G q.2 {0}) ^ i.val * G q.2 ({0}ᶜ)) q.1 := by
      have hm0 : Measurable fun s : ℝ≥0 ↦ G s {0} :=
        (Measure.measurable_coe (measurableSet_singleton 0)).comp G.measurable
      have hm1 : Measurable fun s : ℝ≥0 ↦ G s ({0}ᶜ) :=
        (Measure.measurable_coe (measurableSet_singleton 0).compl).comp G.measurable
      have heq : (fun q : X × ℝ≥0 ↦
            A.indicator (fun _ ↦ (G q.2 {0}) ^ i.val * G q.2 ({0}ᶜ)) q.1) =
          (A ×ˢ Set.univ).indicator (fun q : X × ℝ≥0 ↦ (G q.2 {0}) ^ i.val * G q.2 ({0}ᶜ)) := by
        ext ⟨x, s⟩; by_cases hx : x ∈ A <;> simp [hx]
      rw [heq]
      exact (((hm0.pow_const i.val).mul hm1).comp measurable_snd).indicator
        (hA.prod MeasurableSet.univ)
    rw [lintegral_prod _ hm_ind.aemeasurable]
    have hx_eq (x : X) : (∫⁻ s, A.indicator (fun _ ↦ (G s {0}) ^ i.val * G s ({0}ᶜ)) x ∂ν) =
        A.indicator (fun _ ↦ ibpRateStep ν G i.val) x := by
      by_cases hx : x ∈ A <;> simp [hx, ibpRateStep_def]
    simp_rw [hx_eq]; rw [lintegral_indicator_const hA]

/-- **Customer-wise independent Poisson thinnings** (Proposition 2.2 / Remark `genAbernoulli`):
under `(markedIBPIntensity B ν G M).poissonLaw`, `i ↦ firstActiveAtomMeasure i N` are mutually
independent random measures. -/
theorem iIndepFun_firstActiveAtomMeasure (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    ProbabilityTheory.iIndepFun (fun i N ↦ firstActiveAtomMeasure i N)
      (markedIBPIntensity B ν G M).poissonLaw := by
  have hP := isPoissonRandomMeasure_poissonLaw (markedIBPIntensity B ν G M)
  have hind := hP.iIndepFun_restrict (fun i : Fin M ↦ measurableSet_firstActiveSet i)
    (pairwise_disjoint_firstActiveSet M)
  exact hind.comp (fun _ μ ↦ μ.map (Prod.fst ∘ Prod.fst))
    (fun _ ↦ Measure.measurable_map _ (measurable_fst.comp measurable_fst))

/-- Under `(markedIBPIntensity B ν G M).poissonLaw`, each `firstActiveAtomMeasure i` is a Poisson
random measure with intensity `(ibpRateStep ν G i.val) • B`. -/
theorem isPoissonRandomMeasure_firstActiveAtomMeasure (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ}
    (i : Fin M) :
    IsPoissonRandomMeasure (markedIBPIntensity B ν G M).poissonLaw
      (firstActiveAtomMeasure i) ((ibpRateStep ν G i.val) • B) := by
  have hP := isPoissonRandomMeasure_poissonLaw (markedIBPIntensity B ν G M)
  have hm := ((hP.restrict (measurableSet_firstActiveSet i)).map
    (measurable_fst.comp measurable_fst))
  rwa [map_restrict_firstActiveSet_markedIBPIntensity] at hm

/-- Under `(markedIBPIntensity B ν G M).poissonLaw`, `activeSupportAtomMeasure` is a Poisson
random measure with intensity `(ibpRate ν G M) • B`. -/
theorem isPoissonRandomMeasure_activeSupportAtomMeasure (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    IsPoissonRandomMeasure (markedIBPIntensity B ν G M).poissonLaw
      activeSupportAtomMeasure ((ibpRate ν G M) • B) := by
  have hind : ProbabilityTheory.iIndepFun (fun i : ↥(Finset.univ : Finset (Fin M)) ↦
      firstActiveAtomMeasure i.val) (markedIBPIntensity B ν G M).poissonLaw :=
    (iIndepFun_firstActiveAtomMeasure B ν G M).precomp Subtype.coe_injective
  have hsum := TauCeti.Probability.isPoissonRandomMeasure_finsetSum
    (s := (Finset.univ : Finset (Fin M)))
    (fun i _ ↦ isPoissonRandomMeasure_firstActiveAtomMeasure B ν G i) hind
  have hfun : (fun N ↦ ∑ i : Fin M, firstActiveAtomMeasure i N) =
      activeSupportAtomMeasure (X := X) (M := M) := by
    funext N; exact sum_firstActiveAtomMeasure_eq_activeSupportAtomMeasure N
  have hint : (∑ i : Fin M, (ibpRateStep ν G i.val) • B) = (ibpRate ν G M) • B := by
    ext A hA
    rw [_root_.sum_apply, smul_apply, smul_eq_mul]
    simp only [smul_apply, smul_eq_mul, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range,
      ibpRate_eq_sum_ibpRateStep]
  simpa only [Finset.coe_univ, hfun, hint] using hsum

/-- Joint law of the newly active customer processes `(firstActiveAtomMeasure i)_{i : Fin M}` under
`(markedIBPIntensity B ν G M).poissonLaw` when `ibpRate ν G M < ∞`. -/
theorem map_firstActiveAtomMeasure_ibp (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ}
    (hM : ibpRate ν G M < ∞) :
    ((markedIBPIntensity B ν G M).poissonLaw).map (fun N i ↦ firstActiveAtomMeasure i N) =
      Measure.pi fun i : Fin M ↦ ((ibpRateStep ν G i.val).toNNReal • B).poissonLaw := by
  have hstep_lt (i : Fin M) : ibpRateStep ν G i.val < ∞ := by
    have hle : ibpRateStep ν G i.val ≤ ∑ j : Fin M, ibpRateStep ν G j.val :=
      Finset.single_le_sum (f := fun j : Fin M ↦ ibpRateStep ν G j.val)
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    rw [Fin.sum_univ_eq_sum_range, ← ibpRate_eq_sum_ibpRateStep] at hle
    exact hle.trans_lt hM
  rw [(iIndepFun_firstActiveAtomMeasure B ν G M).map_fun_eq_pi_map
    (fun i ↦ (measurable_firstActiveAtomMeasure i).aemeasurable)]
  congr 1; funext i
  have hprm := isPoissonRandomMeasure_firstActiveAtomMeasure B ν G i
  have hcoe : (ibpRateStep ν G i.val) • B = ((ibpRateStep ν G i.val).toNNReal • B) := by
    ext A hA; simp [ENNReal.coe_toNNReal (hstep_lt i).ne]
  rw [hcoe] at hprm
  exact hprm.map_eq_poissonLaw

/-- Law of the total active-support process `activeSupportAtomMeasure` under
`(markedIBPIntensity B ν G M).poissonLaw` when `ibpRate ν G M < ∞`. -/
theorem map_activeSupportAtomMeasure_ibp (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ}
    (hM : ibpRate ν G M < ∞) :
    ((markedIBPIntensity B ν G M).poissonLaw).map activeSupportAtomMeasure =
      ((ibpRate ν G M).toNNReal • B).poissonLaw := by
  have hprm := isPoissonRandomMeasure_activeSupportAtomMeasure B ν G M
  have hcoe : (ibpRate ν G M) • B = ((ibpRate ν G M).toNNReal • B) := by
    ext A hA; simp [ENNReal.coe_toNNReal hM.ne]
  rw [hcoe] at hprm
  exact hprm.map_eq_poissonLaw

/-- **Atomic Bernoulli--Poisson sharing representation** (Proposition 2.2, Equation `(2.18)` and
Remark `genAbernoulli`): for `B₀ = fixedAtomMeasure Y τ` and `ibpRate ν G M < ∞`, the newly
active customer processes `i ↦ firstActiveAtomMeasure i N` are independent fixed-atom Poisson
measures with rates `(ibpRateStep ν G i.val).toNNReal * τ k`. -/
theorem map_firstActiveAtomMeasure_fixedAtomMeasure {ι : Type*} [Countable ι]
    (Y : ι → X) (τ : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure Y τ)]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ}
    (hM : ibpRate ν G M < ∞) :
    ((markedIBPIntensity (fixedAtomMeasure Y τ) ν G M).poissonLaw).map
        (fun N i ↦ firstActiveAtomMeasure i N) =
      Measure.pi fun i : Fin M ↦ fixedAtomLawENNReal Y
        (fun k ↦ (poissonMeasure ((ibpRateStep ν G i.val).toNNReal * τ k)).map
          (Nat.cast : ℕ → ℝ≥0∞)) := by
  rw [map_firstActiveAtomMeasure_ibp _ ν G hM]
  simp_rw [poissonLaw_fixedAtomMeasure]

/-- **Atomic Bernoulli--Poisson superposition** (Proposition 2.2(i)): for
`B₀ = fixedAtomMeasure Y τ` and `ibpRate ν G M < ∞`, `activeSupportAtomMeasure N` equals the
fixed-atom law with `Poisson((ibpRate ν G M).toNNReal * τ k)` weights. -/
theorem map_activeSupportAtomMeasure_fixedAtomMeasure {ι : Type*} [Countable ι]
    (Y : ι → X) (τ : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure Y τ)]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ}
    (hM : ibpRate ν G M < ∞) :
    ((markedIBPIntensity (fixedAtomMeasure Y τ) ν G M).poissonLaw).map
        activeSupportAtomMeasure =
      fixedAtomLawENNReal Y
        (fun k ↦ (poissonMeasure ((ibpRate ν G M).toNNReal * τ k)).map
          (Nat.cast : ℕ → ℝ≥0∞)) := by
  rw [map_activeSupportAtomMeasure_ibp _ ν G hM, poissonLaw_fixedAtomMeasure]

/-- **Multi-group Bernoulli--Poisson sharing representation** (Proposition 2.2 across `j ∈ [J]`
and `i ∈ [M_j]`): conditional on `B₀ = fixedAtomMeasure Y τ`, the `J` independent group marked
Poisson random measures push forward to mutually independent customer-and-group Poisson fixed-atom
measures `P_{j,k}^{(i)}(γ_{j,i} τ_k)`. -/
theorem map_pi_firstActiveAtomMeasure_fixedAtomMeasure {ι : Type*} [Countable ι] {J : ℕ}
    (Y : ι → X) (τ : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure Y τ)]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) (hM : ∀ j, ibpRate (ν j) (G j) (M j) < ∞) :
    (Measure.pi fun j : Fin J ↦
        (markedIBPIntensity (fixedAtomMeasure Y τ) (ν j) (G j) (M j)).poissonLaw).map
      (fun N j i ↦ firstActiveAtomMeasure i (N j)) =
    Measure.pi fun j : Fin J ↦ Measure.pi fun i : Fin (M j) ↦ fixedAtomLawENNReal Y
      (fun k ↦ (poissonMeasure ((ibpRateStep (ν j) (G j) i.val).toNNReal * τ k)).map
        (Nat.cast : ℕ → ℝ≥0∞)) := by
  rw [Measure.pi_map_pi (fun _ : Fin J ↦
    (measurable_pi_iff.mpr fun i ↦ measurable_firstActiveAtomMeasure i).aemeasurable)]
  congr 1; funext j
  exact map_firstActiveAtomMeasure_fixedAtomMeasure Y τ (ν j) (G j) (hM j)

/-- **Multi-group Bernoulli--Poisson superposition** (Proposition 2.2(i) across `j ∈ [J]`):
conditional on `B₀ = fixedAtomMeasure Y τ`, the `J` group active-support processes
`∑_{i=1}^{M_j} \tilde{Z}_{j,i}` are mutually independent fixed-atom Poisson measures with rates
`ψ_j(M_j) τ_k`. -/
theorem map_pi_activeSupportAtomMeasure_fixedAtomMeasure {ι : Type*} [Countable ι] {J : ℕ}
    (Y : ι → X) (τ : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure Y τ)]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) (hM : ∀ j, ibpRate (ν j) (G j) (M j) < ∞) :
    (Measure.pi fun j : Fin J ↦
        (markedIBPIntensity (fixedAtomMeasure Y τ) (ν j) (G j) (M j)).poissonLaw).map
      (fun N j ↦ activeSupportAtomMeasure (N j)) =
    Measure.pi fun j : Fin J ↦ fixedAtomLawENNReal Y
      (fun k ↦ (poissonMeasure ((ibpRate (ν j) (G j) (M j)).toNNReal * τ k)).map
        (Nat.cast : ℕ → ℝ≥0∞)) := by
  rw [Measure.pi_map_pi (fun _ : Fin J ↦ measurable_activeSupportAtomMeasure.aemeasurable)]
  congr 1; funext j
  exact map_activeSupportAtomMeasure_fixedAtomMeasure Y τ (ν j) (G j) (hM j)

/-- Probability simplex vector obtained by normalizing a nonzero family `w : ι → ℝ≥0`. -/
def normalizedSimplex {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i ≠ 0) :
    StdSimplex ℝ≥0 ι where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ w i / ∑ j, w j
  nonneg _ := NNReal.zero_le_coe
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i, w i / ∑ j, w j) = 1
    rw [← Finset.sum_div, div_self hw]

/-- Coordinate weights of `normalizedSimplex`. -/
@[simp, grind =] theorem normalizedSimplex_weights_apply {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0) (hw : ∑ i, w i ≠ 0) (i : ι) :
    (normalizedSimplex w hw).weights i = w i / ∑ j, w j := (rfl)

/-- Uniform probability simplex vector on `Fin M` (`M ≠ 0`), placing weight `M⁻¹` on each entry. -/
def uniformSimplex (M : ℕ) [NeZero M] : StdSimplex ℝ≥0 (Fin M) :=
  normalizedSimplex (fun _ : Fin M ↦ (1 : ℝ≥0)) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr (NeZero.ne M))

/-- Coordinate weights of `uniformSimplex`. -/
@[simp, grind =] theorem uniformSimplex_weights_apply (M : ℕ) [NeZero M] (i : Fin M) :
    (uniformSimplex M).weights i = (M : ℝ≥0)⁻¹ := by simp [uniformSimplex]

/-- Independent Poisson counts with rates `γ i * τ` have the exact Multinomial-times-Poisson
mixture law with total rate `(∑ i, γ i) * τ` and weights `γ i / ∑ j, γ j`. -/
theorem pi_poissonMeasure_eq_bind_multinomial {ι : Type*} [Fintype ι]
    (γ : ι → ℝ≥0) (hγ : ∑ i, γ i ≠ 0) (τ : ℝ≥0) :
    Measure.pi (fun i : ι ↦ poissonMeasure (γ i * τ)) =
      (poissonMeasure ((∑ i, γ i) * τ)).bind
        (fun n ↦ multinomialMeasure n (normalizedSimplex γ hγ)) := by
  rw [bind_poissonMeasure_multinomialMeasure]
  congr 1; funext i; congr 1
  rw [normalizedSimplex_weights_apply, mul_comm (∑ j, γ j) τ, mul_assoc,
    mul_div_cancel₀ _ hγ, mul_comm]

/-- Singleton mass factorization of `Measure.pi fun i ↦ poissonMeasure (γ i * τ)` into the
multinomial weight times the Poisson total mass (Proposition 2.2(ii)-(iii)). -/
theorem pi_poissonMeasure_singleton_eq_multinomial_mul_poisson {ι : Type*} [Fintype ι]
    (γ : ι → ℝ≥0) (hγ : ∑ i, γ i ≠ 0) (τ : ℝ≥0) (k : ι → ℕ) :
    (Measure.pi fun i : ι ↦ poissonMeasure (γ i * τ)) {k} =
      multinomialMeasure (∑ i, k i) (normalizedSimplex γ hγ) {k} *
        poissonMeasure ((∑ i, γ i) * τ) {∑ i, k i} := by
  rw [pi_poissonMeasure_eq_bind_multinomial γ hγ τ,
    Measure.bind_apply (measurableSet_singleton k) Measurable.of_discrete.aemeasurable,
    lintegral_countable']
  simp only [multinomialMeasure_singleton, ite_mul, zero_mul]
  rw [tsum_eq_single (∑ i, k i)]
  · simp
  · intro n hn; simp [Ne.symm hn]

/-- Explicit real-valued joint probability mass function of independent Poisson counts
`(P_i(γ_i τ))_{i : ι}` in multinomial-times-Poisson factorial form (Equations `BerPoisson1pmf`
for `ι = Fin (M j)` and `BerPoisson2pmf` for `ι = Fin J`). -/
theorem pi_poissonMeasure_real_singleton_eq {ι : Type*} [Fintype ι]
    (γ : ι → ℝ≥0) (hγ : ∑ i, γ i ≠ 0) (τ : ℝ≥0) (k : ι → ℕ) :
    (Measure.pi fun i : ι ↦ poissonMeasure (γ i * τ)).real {k} =
      (((∑ i, k i).factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
        (∏ i, ((γ i / ∑ j, γ j : ℝ≥0) : ℝ) ^ k i) *
        ((((∑ i, γ i : ℝ≥0) * τ : ℝ≥0) : ℝ) ^ (∑ i, k i) *
          Real.exp (-((((∑ i, γ i : ℝ≥0) * τ : ℝ≥0) : ℝ))) / ((∑ i, k i).factorial : ℝ)) := by
  have hP : (poissonMeasure ((∑ i, γ i) * τ) {∑ i, k i}).toReal =
      Real.exp (-((((∑ i, γ i : ℝ≥0) * τ : ℝ≥0) : ℝ))) *
        ((((∑ i, γ i : ℝ≥0) * τ : ℝ≥0) : ℝ) ^ (∑ i, k i)) / ((∑ i, k i).factorial : ℝ) := by
    rw [← measureReal_def, poissonMeasure_real_singleton]
  rw [measureReal_def, pi_poissonMeasure_singleton_eq_multinomial_mul_poisson γ hγ τ k,
    ENNReal.toReal_mul, hP, multinomialMeasure_singleton, ite_eq_left rfl,
    multinomialWeight_toReal, multinomialWeightReal_def, multinomial_coe_eq_div]
  simp only [normalizedSimplex_weights_apply]; ring

end BernoulliPoissonSharing
end Papers.arxiv_2103_11407
