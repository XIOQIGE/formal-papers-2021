module

public import Papers.arxiv_2112_14876.JumpMeasure

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Cell-Wise Discretization and Second-Moment Estimates for Poisson Jump Integrals

This module provides the truncated-integral variance identity, strip statistics, dyadic state
discretization, and orthogonal cell-increment $L^2$ bound used to establish the strong law of
large numbers for causal compensated Poisson integrals (`arXiv:2112.14876`, Section 4).

## Main declarations

* `truncSetIntegral`: truncated nonnegative/nonpositive Bochner set integral on finite measure
  restrictions.
* `discIdx`, `discVal`: bounded dyadic state discretization on `[-M, M]`.
* `cellInc`, `cellSum`: causal piecewise-frozen cell increments and their finite sums over `[0, N]`.
* `lintegral_cellSum_sq_le`: exact orthogonality bound
  `∫⁻ ω, ofReal (cellSum ... (Prm ω) ^ 2) ∂P ≤ ofReal (N * C ^ 2 * ν.real univ)`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_14876

/-! ### 1. Finite Poisson Law Second-Moment Estimate -/

section TruncIntegralStats

variable {X : Type*} [MeasurableSpace X]

/-- Truncated set integral of `f` on `B` against `θ` (returning `0` when `θ B = ∞`). -/
def truncSetIntegral (B : Set X) (f : X → ℝ) (θ : Measure X) : ℝ :=
  ({μ : Measure X | μ B < ⊤}.indicator
    (fun μ ↦ ∫⁻ x in B, ENNReal.ofReal (max (f x) 0) ∂μ) θ).toReal -
  ({μ : Measure X | μ B < ⊤}.indicator
    (fun μ ↦ ∫⁻ x in B, ENNReal.ofReal (max (-f x) 0) ∂μ) θ).toReal

/-- Defining equation for `truncSetIntegral`. -/
theorem truncSetIntegral_def (B : Set X) (f : X → ℝ) (θ : Measure X) :
    truncSetIntegral B f θ =
      ({μ : Measure X | μ B < ⊤}.indicator
        (fun μ ↦ ∫⁻ x in B, ENNReal.ofReal (max (f x) 0) ∂μ) θ).toReal -
      ({μ : Measure X | μ B < ⊤}.indicator
        (fun μ ↦ ∫⁻ x in B, ENNReal.ofReal (max (-f x) 0) ∂μ) θ).toReal := rfl

/-- Measurability of `truncSetIntegral B f` as a function of the measure. -/
theorem measurable_truncSetIntegral {B : Set X} (hB : MeasurableSet B) {f : X → ℝ}
    (hf : Measurable f) : Measurable (truncSetIntegral B f) := by
  have hm {g : X → ℝ≥0∞} (hg : Measurable g) : Measurable fun θ : Measure X ↦
      ({μ : Measure X | μ B < ⊤}.indicator (fun μ ↦ ∫⁻ x in B, g x ∂μ) θ).toReal := by
    simp_rw [← lintegral_indicator hB]
    exact ((Measure.measurable_lintegral (hg.indicator hB)).indicator
      (measurableSet_lt (Measure.measurable_coe hB) measurable_const)).ennreal_toReal
  exact (hm (hf.max measurable_const).ennreal_ofReal).sub
    (hm (hf.neg.max measurable_const).ennreal_ofReal)

/-- When `θ B < ∞` and `f` is integrable on `B`, `truncSetIntegral B f θ` equals
`∫ x in B, f x ∂θ`. -/
theorem truncSetIntegral_eq_setIntegral {B : Set X} {f : X → ℝ} (hf : Measurable f)
    {θ : Measure X} (hθ : θ B < ⊤) (hint : IntegrableOn f B θ) :
    truncSetIntegral B f θ = ∫ x in B, f x ∂θ := by
  have h1 : (∫⁻ x in B, ENNReal.ofReal (max (f x) 0) ∂θ).toReal = ∫ x in B, max (f x) 0 ∂θ :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
      (hf.max measurable_const).aestronglyMeasurable).symm
  have h2 : (∫⁻ x in B, ENNReal.ofReal (max (-f x) 0) ∂θ).toReal =
      ∫ x in B, max (-f x) 0 ∂θ :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
      (hf.neg.max measurable_const).aestronglyMeasurable).symm
  simp only [truncSetIntegral_def, Set.mem_ofPred_eq, hθ, Set.indicator_of_mem, h1, h2]
  rw [← integral_sub hint.pos_part hint.neg_part]
  exact integral_congr_ae (ae_of_all _ fun x ↦ max_zero_sub_max_neg_zero_eq_self (f x))

private lemma truncSetIntegral_eq_zero_of_measure_eq_zero {B : Set X} {f : X → ℝ} {θ : Measure X}
    (hθ : θ B = 0) : truncSetIntegral B f θ = 0 := by
  simp [truncSetIntegral, show θ B < ⊤ by simp [hθ], Measure.restrict_eq_zero.mpr hθ]

/-- Equivalence between `truncSetIntegral Set.univ f (θ.restrict B)` and
`truncSetIntegral B f θ`. -/
theorem truncSetIntegral_restrict_self (B : Set X) (f : X → ℝ) (θ : Measure X) :
    truncSetIntegral Set.univ f (θ.restrict B) = truncSetIntegral B f θ := by
  by_cases hθ : θ B < ⊤
  · simp [truncSetIntegral, hθ, Measure.restrict_univ]
  · simp [truncSetIntegral, hθ]

private lemma truncSetIntegral_univ_sum_dirac {g : X → ℝ} (hg : Measurable g) (n : ℕ) (x : ℕ → X) :
    truncSetIntegral Set.univ g (∑ i ∈ Finset.range n, Measure.dirac (x i)) =
      ∑ i ∈ Finset.range n, g (x i) := by
  have hd (y : X) : Integrable g (Measure.dirac y) := ⟨hg.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_dirac' y hg.eNorm]; exact eNorm_lt_top⟩
  rw [truncSetIntegral_eq_setIntegral hg (by simp)
      (integrableOn_univ.mpr (integrable_finsetSum_measure.mpr fun i _ ↦ hd (x i))),
    setIntegral_univ, integral_finsetSum_measure fun i _ ↦ hd (x i)]
  simp [integral_dirac' _ _ hg.stronglyMeasurable]

private lemma measurable_sum_dirac :
    Measurable fun p : ℕ × (ℕ → X) ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i) :=
  measurable_from_prod_countable_right fun n ↦ Finset.measurable_sum (Finset.range n)
    fun i _ ↦ Measure.measurable_dirac.comp (measurable_pi_apply i)

private lemma poissonLaw_eq_finitePoissonLawOf (μ : Measure X) [IsFiniteMeasure μ] :
    μ.poissonLaw = μ.finitePoissonLawOf := by
  have h1 : IsPoissonRandomMeasure μ.poissonLaw id μ := isPoissonRandomMeasure_poissonLaw μ
  have h2 : IsPoissonRandomMeasure μ.finitePoissonLawOf id μ :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
      Measure.laplaceFunctional_finitePoissonLawOf μ hf
  simpa only [Measure.map_id] using (h1.identDistrib h2).map_eq

private lemma finitePoissonLaw_map_sum_dirac (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ] :
    μ.poissonLaw = ((poissonMeasure (μ Set.univ).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ ↦ (μ Set.univ)⁻¹ • μ)).map
      (fun p : ℕ × (ℕ → X) ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)) := by
  rw [poissonLaw_eq_finitePoissonLawOf, Measure.finitePoissonLawOf_def]
  exact finitePoissonLaw_eq_map_prod_infinitePi _ _

private lemma smul_toNNReal_inv_univ (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ] :
    (((μ Set.univ).toNNReal : ℝ≥0∞)) • ((μ Set.univ)⁻¹ • μ) = μ := by
  simp [ENNReal.coe_toNNReal (measure_ne_top μ Set.univ), smul_smul,
    ENNReal.mul_inv_cancel (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ)]

private lemma truncSetIntegral_univ_stats (μ : Measure X) [IsFiniteMeasure μ]
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hgb : ∀ x, |g x| ≤ C) :
    let F : Measure X → ℝ := fun ν ↦ truncSetIntegral Set.univ g ν - ∫ x, g x ∂μ
    MemLp F 2 μ.poissonLaw ∧
      ∫ ν, F ν ∂μ.poissonLaw = 0 ∧
      ∫ ν, F ν ^ 2 ∂μ.poissonLaw = ∫ x, g x ^ 2 ∂μ := by
  let F : Measure X → ℝ := fun ν ↦ truncSetIntegral Set.univ g ν - ∫ x, g x ∂μ
  have hFm : Measurable F :=
    (measurable_truncSetIntegral MeasurableSet.univ hg).sub measurable_const
  by_cases hμ : μ = 0
  · subst μ
    simp only [Measure.poissonLaw_zero]
    have hF0 : F 0 = 0 := by simp [F, truncSetIntegral_eq_zero_of_measure_eq_zero (θ := 0) rfl]
    have hF2_int : Integrable (fun ν ↦ F ν ^ 2) (Measure.dirac 0) :=
      ⟨(hFm.pow_const 2).aestronglyMeasurable, by
        rw [HasFiniteIntegral, lintegral_dirac' _ (hFm.pow_const 2).eNorm]
        exact eNorm_lt_top⟩
    refine ⟨(memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).mpr hF2_int, ?_, ?_⟩
    · rw [integral_dirac' _ 0 hFm.stronglyMeasurable, hF0]
    · rw [integral_dirac' _ 0 (hFm.pow_const 2).stronglyMeasurable]
      simp [F, truncSetIntegral_eq_zero_of_measure_eq_zero (θ := 0) rfl]
  · let : NeZero μ := ⟨hμ⟩
    let r : ℝ≥0 := (μ Set.univ).toNNReal
    let Q : Measure X := (μ Set.univ)⁻¹ • μ
    let PQ := Measure.infinitePi fun _ : ℕ ↦ Q
    let Φ : ℕ × (ℕ → X) → Measure X := fun p ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
    have hlaw : μ.poissonLaw = ((poissonMeasure r).prod PQ).map Φ :=
      finitePoissonLaw_map_sum_dirac μ
    let m : ℝ := ∫ y, g y ∂Q
    have hm_μ : ∫ x, g x ∂μ = (r : ℝ) * m := by
      rw [← smul_toNNReal_inv_univ μ, integral_smul_measure]
      simp [r, Q, m, ENNReal.toReal]
    have hsq_μ : ∫ x, g x ^ 2 ∂μ = (r : ℝ) * ∫ y, g y ^ 2 ∂Q := by
      rw [← smul_toNNReal_inv_univ μ, integral_smul_measure]
      simp [r, Q, ENNReal.toReal]
    have hF_eval (n : ℕ) (x : ℕ → X) :
        F (Φ (n, x)) = ∑ i ∈ Finset.range n, g (x i) - (r : ℝ) * m := by
      simp [F, Φ, truncSetIntegral_univ_sum_dirac hg n x, hm_μ]
    have h1_int : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
      simpa using integrable_natCast_rpow_poissonMeasure r (p := 1) (by norm_num)
    have h2_int : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure r) := by
      simpa [Real.rpow_two] using integrable_natCast_rpow_poissonMeasure r (p := 2) (by norm_num)
    have hFP_int : Integrable (fun p ↦ F (Φ p)) ((poissonMeasure r).prod PQ) := by
      refine (((h1_int.const_mul C).add (integrable_const |(r : ℝ) * m|)).comp_fst PQ).mono'
        (hFm.comp measurable_sum_dirac).aestronglyMeasurable (ae_of_all _ fun ⟨n, x⟩ ↦ ?_)
      rw [hF_eval, Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hgb (x i)).trans (by simp [mul_comm]))
    have hF2P_int : Integrable (fun p ↦ F (Φ p) ^ 2) ((poissonMeasure r).prod PQ) := by
      refine (((h2_int.const_mul (2 * C ^ 2)).add
          (integrable_const (2 * ((r : ℝ) * m) ^ 2))).comp_fst PQ).mono'
        ((hFm.pow_const 2).comp measurable_sum_dirac).aestronglyMeasurable
        (ae_of_all _ fun ⟨n, x⟩ ↦ ?_)
      rw [hF_eval, Real.norm_of_nonneg (sq_nonneg _)]
      simp only [Pi.add_apply]
      have hs : |∑ i ∈ Finset.range n, g (x i)| ≤ (n : ℝ) * C :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ hgb (x i)).trans (by simp))
      have hsq : (∑ i ∈ Finset.range n, g (x i)) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ 2 := by
        simpa [sq_abs, mul_pow, mul_comm] using pow_le_pow_left₀ (abs_nonneg _) hs 2
      nlinarith [sq_nonneg (∑ i ∈ Finset.range n, g (x i) + (r : ℝ) * m)]
    have hF2_int : Integrable (fun ν ↦ F ν ^ 2) μ.poissonLaw :=
      hlaw ▸ (integrable_map_measure (hFm.pow_const 2).aestronglyMeasurable
        measurable_sum_dirac.aemeasurable).mpr hF2P_int
    have hF_mem : MemLp F 2 μ.poissonLaw :=
      memLp_two_iff_integrable_sq hFm.aestronglyMeasurable |>.mpr hF2_int
    have hXm (i : ℕ) : MemLp (fun x : ℕ → X ↦ g (x i)) 2 PQ := MemLp.of_bound
      (hg.comp (measurable_pi_apply i)).aestronglyMeasurable C
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hgb (x i))
    have hS_mean (n : ℕ) :
        ∫ x : ℕ → X, ∑ i ∈ Finset.range n, g (x i) ∂PQ = (n : ℝ) * m := by
      rw [integral_finsetSum _ fun i _ ↦ (hXm i).integrable one_le_two]
      simp [show ∀ i : ℕ, ∫ x : ℕ → X, g (x i) ∂PQ = m from fun i ↦ by
        rw [show m = ∫ y, g y ∂Q from rfl,
          ← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).map_eq,
          integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]]
    refine ⟨hF_mem, ?_, ?_⟩
    · rw [hlaw, integral_map measurable_sum_dirac.aemeasurable hFm.aestronglyMeasurable,
        integral_prod _ hFP_int]
      have hinner1 (n : ℕ) : ∫ x : ℕ → X, F (Φ (n, x)) ∂PQ = ((n : ℝ) - (r : ℝ)) * m := by
        simp_rw [hF_eval]
        rw [integral_sub (integrable_finsetSum _ fun i _ ↦ (hXm i).integrable one_le_two)
          (integrable_const _), hS_mean, integral_const, probReal_univ, one_smul]
        ring
      simp_rw [hinner1]
      rw [integral_mul_const, integral_sub h1_int (integrable_const _),
        integral_natCast_poissonMeasure, integral_const, probReal_univ, one_smul, sub_self,
        zero_mul]
    · rw [hlaw, integral_map measurable_sum_dirac.aemeasurable
          (hFm.pow_const 2).aestronglyMeasurable, integral_prod _ hF2P_int]
      have hgm : MemLp g 2 Q := MemLp.of_bound hg.aestronglyMeasurable C
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hgb y)
      have hinner2 (n : ℕ) : ∫ x : ℕ → X, F (Φ (n, x)) ^ 2 ∂PQ =
          (n : ℝ) * Var[g; Q] + ((n : ℝ) - (r : ℝ)) ^ 2 * m ^ 2 := by
        let S : (ℕ → X) → ℝ := ∑ i ∈ Finset.range n, fun x : ℕ → X ↦ g (x i)
        have hSm : MemLp S 2 PQ := memLp_finsetSum' _ fun i _ ↦ hXm i
        have hSe (x : ℕ → X) : S x = ∑ i ∈ Finset.range n, g (x i) := Finset.sum_apply x _ _
        have hS_m : ∫ x, S x ∂PQ = (n : ℝ) * m := by simp_rw [hSe]; exact hS_mean n
        have hS_var : Var[S; PQ] = (n : ℝ) * Var[g; Q] := by
          rw [IndepFun.variance_sum (fun i _ ↦ hXm i)
            (fun i _ j _ hij ↦ (iIndepFun_infinitePi (fun _ : ℕ ↦ hg)).indepFun hij)]
          simp [show ∀ i : ℕ, Var[fun x : ℕ → X ↦ g (x i); PQ] = Var[g; Q] from fun i ↦ by
            rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).map_eq,
              variance_map hg.aemeasurable (measurable_pi_apply i).aemeasurable]; rfl]
        have hv := variance_eq_sub (hSm.sub (memLp_const ((r : ℝ) * m)))
        rw [show (S - fun _ ↦ (r : ℝ) * m) = fun x ↦ S x - (r : ℝ) * m from rfl,
          variance_sub_const hSm.aestronglyMeasurable, integral_sub (hSm.integrable one_le_two)
            (integrable_const _), integral_const, probReal_univ, one_smul, hS_m, hS_var] at hv
        simp_rw [hF_eval, ← hSe]
        linear_combination -hv
      have hvar : ∫ n : ℕ, ((n : ℝ) - (r : ℝ)) ^ 2 ∂poissonMeasure r = (r : ℝ) := by
        have hv := variance_eq_integral (X := fun n : ℕ ↦ (n : ℝ)) (μ := poissonMeasure r)
          (by fun_prop)
        rw [variance_natCast_poissonMeasure, integral_natCast_poissonMeasure] at hv
        exact hv.symm
      simp_rw [hinner2]
      rw [integral_add (h1_int.mul_const _) ((((h2_int.sub (h1_int.const_mul (2 * (r : ℝ)))).add
          (integrable_const ((r : ℝ) ^ 2))).congr (ae_of_all _ fun n ↦ by
            dsimp only [Pi.add_apply, Pi.sub_apply]; ring)).mul_const _),
        integral_mul_const, integral_mul_const, integral_natCast_poissonMeasure, hvar,
        variance_eq_sub hgm, hsq_μ]
      simp only [Pi.pow_apply, m]
      ring

end TruncIntegralStats

/-! ### 2. Strip Statistics for Marked Poisson Random Measures -/

section StripStats

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [IsFiniteMeasure ν]

private lemma sigmaFinite_nnvolume : SigmaFinite (nnvolume : Measure ℝ≥0) := by
  refine ⟨⟨fun n ↦ Iic (n : ℝ≥0), fun _ ↦ trivial, fun _ ↦ ?_, ?_⟩⟩
  · simp
  · ext t
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge t

private lemma restrict_strip_prod (a b : ℝ≥0) :
    (nnvolume.prod ν).restrict (Ioc a b ×ˢ Set.univ) = (nnvolume.restrict (Ioc a b)).prod ν :=
  (Measure.restrict_prod_eq_prod_univ (Ioc a b)).symm

private lemma strip_stats (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    {a b : ℝ≥0} (_hab : a ≤ b) {g : Z → ℝ} (hg : Measurable g) {C : ℝ}
    (hgb : ∀ u, |g u| ≤ C) :
    let B : Set (ℝ≥0 × Z) := Ioc a b ×ˢ Set.univ
    let G : Measure (ℝ≥0 × Z) → ℝ := fun η ↦
      truncSetIntegral Set.univ (g ∘ Prod.snd) η - ((b - a : ℝ≥0) : ℝ) * ∫ u, g u ∂ν
    Measurable G ∧
      MemLp (fun ω ↦ G ((Prm ω).restrict B)) 2 P ∧
      ∫ ω, G ((Prm ω).restrict B) ∂P = 0 ∧
      ∫ ω, G ((Prm ω).restrict B) ^ 2 ∂P ≤ ((b - a : ℝ≥0) : ℝ) * C ^ 2 * ν.real Set.univ := by
  have : SigmaFinite (nnvolume : Measure ℝ≥0) := sigmaFinite_nnvolume
  let B : Set (ℝ≥0 × Z) := Ioc a b ×ˢ Set.univ
  have hBm : MeasurableSet B := measurableSet_Ioc.prod MeasurableSet.univ
  let Λ : Measure (ℝ≥0 × Z) := (nnvolume.prod ν).restrict B
  have hΛ_eq : Λ = (nnvolume.restrict (Ioc a b)).prod ν := restrict_strip_prod a b
  have : IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have : IsFiniteMeasure Λ := hΛ_eq ▸ inferInstance
  let G : Measure (ℝ≥0 × Z) → ℝ := fun η ↦
    truncSetIntegral Set.univ (g ∘ Prod.snd) η - ((b - a : ℝ≥0) : ℝ) * ∫ u, g u ∂ν
  have hGm : Measurable G :=
    (measurable_truncSetIntegral MeasurableSet.univ (hg.comp measurable_snd)).sub measurable_const
  have hg_int : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hgb u)
  have hG_mean_eq : ∫ p, (g ∘ Prod.snd) p ∂Λ = ((b - a : ℝ≥0) : ℝ) * ∫ u, g u ∂ν := by
    have hint_prod : Integrable (fun p : ℝ≥0 × Z ↦ (g ∘ Prod.snd) p)
        ((nnvolume.restrict (Ioc a b)).prod ν) :=
      hg_int.comp_snd (μ := nnvolume.restrict (Ioc a b))
    rw [hΛ_eq, integral_prod_symm _ hint_prod]
    simp only [Function.comp_apply, integral_const, Measure.real_def, Measure.restrict_apply_univ,
      nnvolume_Ioc, ENNReal.coe_toReal, smul_eq_mul, integral_const_mul]
  have hG_def : ∀ η, G η = truncSetIntegral Set.univ (g ∘ Prod.snd) η -
      ∫ p, (g ∘ Prod.snd) p ∂Λ := fun η ↦ by
    dsimp only [G]; rw [hG_mean_eq]
  have hstats := truncSetIntegral_univ_stats Λ (hg.comp measurable_snd)
    (fun p ↦ hgb p.2)
  have hres_prm : IsPoissonRandomMeasure P (fun ω ↦ (Prm ω).restrict B) Λ := hPrm.restrict hBm
  have hmap : P.map (fun ω ↦ (Prm ω).restrict B) = Λ.poissonLaw := by
    simpa only [Measure.map_id] using
      (hres_prm.identDistrib (isPoissonRandomMeasure_poissonLaw Λ)).map_eq
  have hrm := hres_prm.measurable
  refine ⟨hGm, ?_, ?_, ?_⟩
  · have heq_fn : G = fun ν ↦ truncSetIntegral Set.univ (g ∘ Prod.snd) ν -
        ∫ p, (g ∘ Prod.snd) p ∂Λ := funext hG_def
    rw [← heq_fn] at hstats
    exact (memLp_map_measure_iff hGm.aestronglyMeasurable hrm.aemeasurable).mp (hmap ▸ hstats.1)
  · have heq_fn : G = fun ν ↦ truncSetIntegral Set.univ (g ∘ Prod.snd) ν -
        ∫ p, (g ∘ Prod.snd) p ∂Λ := funext hG_def
    rw [← integral_map hrm.aemeasurable hGm.aestronglyMeasurable, hmap, heq_fn]
    exact hstats.2.1
  · have heq_fn : G = fun ν ↦ truncSetIntegral Set.univ (g ∘ Prod.snd) ν -
        ∫ p, (g ∘ Prod.snd) p ∂Λ := funext hG_def
    rw [← integral_map hrm.aemeasurable (hGm.pow_const 2).aestronglyMeasurable, hmap]
    have hsq_eq : ∫ η, G η ^ 2 ∂Λ.poissonLaw = ∫ p, (g ∘ Prod.snd) p ^ 2 ∂Λ := by
      rw [heq_fn]; exact hstats.2.2
    rw [hsq_eq]
    have hsq_prod : ∫ p, (g ∘ Prod.snd) p ^ 2 ∂Λ =
        ((b - a : ℝ≥0) : ℝ) * ∫ u, g u ^ 2 ∂ν := by
      have hg2_int : Integrable (fun u ↦ g u ^ 2) ν := Integrable.of_bound
        (hg.pow_const 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hgb u) 2)
      have hint2_prod : Integrable (fun p : ℝ≥0 × Z ↦ g p.2 ^ 2)
          ((nnvolume.restrict (Ioc a b)).prod ν) :=
        hg2_int.comp_snd (μ := nnvolume.restrict (Ioc a b))
      change ∫ p, g p.2 ^ 2 ∂Λ = _
      rw [hΛ_eq, integral_prod_symm _ hint2_prod]
      simp only [integral_const, Measure.real_def, Measure.restrict_apply_univ,
        nnvolume_Ioc, ENNReal.coe_toReal, smul_eq_mul, integral_const_mul]
    rw [hsq_prod]
    have hbd_int : ∫ u, g u ^ 2 ∂ν ≤ C ^ 2 * ν.real Set.univ := by
      have hg2_int : Integrable (fun u ↦ g u ^ 2) ν := Integrable.of_bound
        (hg.pow_const 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hgb u) 2)
      calc
        ∫ u, g u ^ 2 ∂ν ≤ ∫ _, C ^ 2 ∂ν := integral_mono hg2_int (integrable_const _) fun u ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hgb u) 2
        _ = C ^ 2 * ν.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
    calc
      ((b - a : ℝ≥0) : ℝ) * ∫ u, g u ^ 2 ∂ν
        ≤ ((b - a : ℝ≥0) : ℝ) * (C ^ 2 * ν.real Set.univ) :=
          mul_le_mul_of_nonneg_left hbd_int (b - a).coe_nonneg
      _ = ((b - a : ℝ≥0) : ℝ) * C ^ 2 * ν.real Set.univ := by ring

end StripStats

/-! ### 3. Dyadic Discretization, Causal Cell Increments, and Orthogonality -/

section CellOrthogonality

/-- Upper integer grid bound `⌈M * 2 ^ m⌉₊ + 1` for clamped dyadic state discretization. -/
def discBound (M : ℝ) (m : ℕ) : ℕ :=
  ⌈M * (2 : ℝ) ^ m⌉₊ + 1

/-- Finite set of clamped dyadic grid indices `[-discBound M m, discBound M m]`. -/
def discSet (M : ℝ) (m : ℕ) : Finset ℤ :=
  Finset.Icc (-(discBound M m : ℤ)) (discBound M m : ℤ)

/-- Clamped dyadic grid index for state `y` at resolution `2⁻¹ ^ m` within `[-M, M]`. -/
def discIdx (M : ℝ) (m : ℕ) (y : ℝ) : ℤ :=
  max (-(discBound M m : ℤ)) (min (discBound M m : ℤ) ⌊y * (2 : ℝ) ^ m⌋)

/-- Dyadic grid point value corresponding to integer index `z` clamped to `[-M, M]`. -/
def discVal (M : ℝ) (m : ℕ) (z : ℤ) : ℝ :=
  max (-M) (min M ((z : ℝ) * (2 : ℝ)⁻¹ ^ m))

private lemma discIdx_mem {M : ℝ} (m : ℕ) (y : ℝ) : discIdx M m y ∈ discSet M m := by
  simp only [discSet, discIdx, Finset.mem_Icc, le_max_iff, max_le_iff]
  refine ⟨Or.inl le_rfl, by omega, min_le_left _ _⟩

/-- Every discretized state value `discVal M m z` lies in `[-M, M]` when `0 ≤ M`. -/
theorem discVal_mem {M : ℝ} (hM : 0 ≤ M) (m : ℕ) (z : ℤ) :
    discVal M m z ∈ Icc (-M) M :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Dyadic rounding error bound: `|discVal M m (discIdx M m y) - y| ≤ 2⁻¹ ^ m` when `|y| ≤ M`. -/
theorem abs_discVal_sub_le {M : ℝ} (m : ℕ) {y : ℝ} (hy : |y| ≤ M) :
    |discVal M m (discIdx M m y) - y| ≤ (2 : ℝ)⁻¹ ^ m := by
  have hy_mem : -M ≤ y ∧ y ≤ M := abs_le.mp hy
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hle_b : ⌊y * (2 : ℝ) ^ m⌋ ≤ (discBound M m : ℤ) := by
    refine Int.floor_le_iff.mpr ?_
    have h1 : M * (2 : ℝ) ^ m ≤ (⌈M * (2 : ℝ) ^ m⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : y * (2 : ℝ) ^ m ≤ M * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hy_mem.2 h2m_pos.le
    push_cast [discBound]
    linarith
  have hge_b : -(discBound M m : ℤ) ≤ ⌊y * (2 : ℝ) ^ m⌋ := by
    refine Int.le_floor.mpr ?_
    have h1 : M * (2 : ℝ) ^ m ≤ (⌈M * (2 : ℝ) ^ m⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : -(M * (2 : ℝ) ^ m) ≤ y * (2 : ℝ) ^ m := by nlinarith
    push_cast [discBound]
    linarith
  have hidx : discIdx M m y = ⌊y * (2 : ℝ) ^ m⌋ := by
    simp only [discIdx, min_eq_right hle_b, max_eq_right hge_b]
  rw [hidx]
  let w : ℝ := (⌊y * (2 : ℝ) ^ m⌋ : ℝ) * (2 : ℝ)⁻¹ ^ m
  have hw_le : w ≤ y := by
    have h1 : (⌊y * (2 : ℝ) ^ m⌋ : ℝ) ≤ y * (2 : ℝ) ^ m := Int.floor_le _
    calc
      w ≤ (y * (2 : ℝ) ^ m) * (2 : ℝ)⁻¹ ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = y * ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) := by ring
      _ = y := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  have hw_gt : y - (2 : ℝ)⁻¹ ^ m < w := by
    have h1 : y * (2 : ℝ) ^ m - 1 < (⌊y * (2 : ℝ) ^ m⌋ : ℝ) := Int.sub_one_lt_floor _
    have h2 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m)
    have hrew : (y * (2 : ℝ) ^ m - 1) * (2 : ℝ)⁻¹ ^ m = y - (2 : ℝ)⁻¹ ^ m := by
      rw [sub_mul, one_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    rwa [hrew] at h2
  have hdv : discVal M m ⌊y * (2 : ℝ) ^ m⌋ = max (-M) w := by
    dsimp only [discVal]
    rw [min_eq_right (hw_le.trans hy_mem.2)]
  rw [hdv]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hmax : y - (2 : ℝ)⁻¹ ^ m ≤ max (-M) w := le_max_of_le_right hw_gt.le
    linarith
  · have hmax : max (-M) w ≤ y := max_le hy_mem.1 hw_le
    linarith

/-- Single dyadic cell increment of the causal discretized compensated Poisson integral. -/
def cellInc {Z : Type*} [MeasurableSpace Z] (Y : Measure (ℝ≥0 × Z) → ℝ → ℝ)
    (Φ : ℝ → Z → ℝ) (ν : Measure Z) (M : ℝ) (m j : ℕ) (μ : Measure (ℝ≥0 × Z)) : ℝ :=
  let δnn : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ m
  let a : ℝ≥0 := (j : ℝ≥0) * δnn
  let b : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) * δnn
  let A : Set (ℝ≥0 × Z) := Ioc 0 a ×ˢ Set.univ
  let B : Set (ℝ≥0 × Z) := Ioc a b ×ˢ Set.univ
  ∑ z ∈ discSet M m,
    ({μ' : Measure (ℝ≥0 × Z) | discIdx M m (Y μ' (a : ℝ)) = z}.indicator
      (fun _ ↦ (1 : ℝ)) (μ.restrict A)) *
    (truncSetIntegral Set.univ (Φ (discVal M m z) ∘ Prod.snd) (μ.restrict B) -
      ((b - a : ℝ≥0) : ℝ) * ∫ u, Φ (discVal M m z) u ∂ν)

private lemma measurable_cellInc {Z : Type*} [MeasurableSpace Z]
    {Y : Measure (ℝ≥0 × Z) → ℝ → ℝ} (hY_meas : ∀ s ≥ (0 : ℝ), Measurable (fun μ ↦ Y μ s))
    {Φ : ℝ → Z → ℝ} (hΦ_meas : ∀ y, Measurable (Φ y)) (ν : Measure Z) (M : ℝ) (m j : ℕ) :
    Measurable (cellInc Y Φ ν M m j) := by
  classical
  let δnn : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ m
  let a : ℝ≥0 := (j : ℝ≥0) * δnn
  let b : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) * δnn
  let A : Set (ℝ≥0 × Z) := Ioc 0 a ×ˢ Set.univ
  let B : Set (ℝ≥0 × Z) := Ioc a b ×ˢ Set.univ
  have hAm : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hBm : MeasurableSet B := measurableSet_Ioc.prod MeasurableSet.univ
  have hresA : Measurable fun μ : Measure (ℝ≥0 × Z) ↦ μ.restrict A :=
    Measure.measurable_measure.mpr fun S hS ↦ by
      simpa only [Measure.restrict_apply hS] using Measure.measurable_coe (hS.inter hAm)
  have hresB : Measurable fun μ : Measure (ℝ≥0 × Z) ↦ μ.restrict B :=
    Measure.measurable_measure.mpr fun S hS ↦ by
      simpa only [Measure.restrict_apply hS] using Measure.measurable_coe (hS.inter hBm)
  have hidx : Measurable fun μ' : Measure (ℝ≥0 × Z) ↦ discIdx M m (Y μ' (a : ℝ)) := by
    have hY := hY_meas (a : ℝ) a.coe_nonneg
    have hfl : Measurable fun μ' ↦ ⌊Y μ' (a : ℝ) * (2 : ℝ) ^ m⌋ :=
      Int.measurable_floor.comp (hY.mul measurable_const)
    exact measurable_const.max (measurable_const.min hfl)
  refine Finset.measurable_sum _ fun z _ ↦ Measurable.mul ?_ ?_
  · refine (measurable_const.indicator (hidx (measurableSet_singleton z))).comp hresA
  · exact ((measurable_truncSetIntegral MeasurableSet.univ
      ((hΦ_meas (discVal M m z)).comp measurable_snd)).sub measurable_const).comp hresB

private lemma cellInc_factors_through_restrict {Z : Type*} [MeasurableSpace Z]
    (Y : Measure (ℝ≥0 × Z) → ℝ → ℝ) (Φ : ℝ → Z → ℝ) (ν : Measure Z) (M : ℝ) (m : ℕ)
    {j K : ℕ} (hjk : j < K) (μ : Measure (ℝ≥0 × Z)) :
    let δnn : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ m
    cellInc Y Φ ν M m j (μ.restrict (Ioc 0 ((K : ℝ≥0) * δnn) ×ˢ Set.univ)) =
      cellInc Y Φ ν M m j μ := by
  intro δnn
  let T : ℝ≥0 := (K : ℝ≥0) * δnn
  let a : ℝ≥0 := (j : ℝ≥0) * δnn
  let b : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) * δnn
  have ha_le : a ≤ T := mul_le_mul_of_nonneg_right (by exact_mod_cast hjk.le) δnn.coe_nonneg
  have hb_le : b ≤ T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hjk)) δnn.coe_nonneg
  have hA_sub : Ioc 0 a ×ˢ (Set.univ : Set Z) ⊆ Ioc 0 T ×ˢ Set.univ :=
    Set.prod_mono (Ioc_subset_Ioc_right ha_le) Subset.rfl
  have hB_sub : Ioc a b ×ˢ (Set.univ : Set Z) ⊆ Ioc 0 T ×ˢ Set.univ :=
    Set.prod_mono (Ioc_subset_Ioc zero_le hb_le) Subset.rfl
  dsimp only [cellInc]
  rw [Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
    Set.inter_eq_left.mpr hA_sub,
    Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
    Set.inter_eq_left.mpr hB_sub]

/-- Explicit evaluation of `cellInc` using the restricted state at the left cell endpoint. -/
theorem cellInc_eval {Z : Type*} [MeasurableSpace Z]
    (Y : Measure (ℝ≥0 × Z) → ℝ → ℝ) (Φ : ℝ → Z → ℝ) (ν : Measure Z) (M : ℝ) (m j : ℕ)
    (μ : Measure (ℝ≥0 × Z)) :
    let δnn : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ m
    let a : ℝ≥0 := (j : ℝ≥0) * δnn
    let b : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) * δnn
    let z := discIdx M m (Y (μ.restrict (Ioc 0 a ×ˢ Set.univ)) (a : ℝ))
    cellInc Y Φ ν M m j μ =
      truncSetIntegral (Ioc a b ×ˢ Set.univ) (Φ (discVal M m z) ∘ Prod.snd) μ -
        ((b - a : ℝ≥0) : ℝ) * ∫ u, Φ (discVal M m z) u ∂ν := by
  intro δnn a b z
  dsimp only [cellInc]
  rw [Finset.sum_eq_single z]
  · have hmem : μ.restrict (Ioc 0 a ×ˢ Set.univ) ∈
        {μ' : Measure (ℝ≥0 × Z) | discIdx M m (Y μ' (a : ℝ)) = z} := rfl
    rw [Set.indicator_of_mem hmem, one_mul, truncSetIntegral_restrict_self]
  · intro z' _ hne
    have hnot : μ.restrict (Ioc 0 a ×ˢ Set.univ) ∉
        {μ' : Measure (ℝ≥0 × Z) | discIdx M m (Y μ' (a : ℝ)) = z'} := by
      simpa [z] using Ne.symm hne
    rw [Set.indicator_of_notMem hnot, zero_mul]
  · intro hnot
    exact False.elim (hnot (discIdx_mem m _))

private lemma cellInc_sq_eval {Z : Type*} [MeasurableSpace Z]
    (Y : Measure (ℝ≥0 × Z) → ℝ → ℝ) (Φ : ℝ → Z → ℝ) (ν : Measure Z) (M : ℝ) (m j : ℕ)
    (μ : Measure (ℝ≥0 × Z)) :
    let δnn : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ m
    let a : ℝ≥0 := (j : ℝ≥0) * δnn
    let b : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) * δnn
    cellInc Y Φ ν M m j μ ^ 2 =
      ∑ z ∈ discSet M m,
        ({μ' : Measure (ℝ≥0 × Z) | discIdx M m (Y μ' (a : ℝ)) = z}.indicator
          (fun _ ↦ (1 : ℝ)) (μ.restrict (Ioc 0 a ×ˢ Set.univ))) *
        (truncSetIntegral Set.univ (Φ (discVal M m z) ∘ Prod.snd)
          (μ.restrict (Ioc a b ×ˢ Set.univ)) -
          ((b - a : ℝ≥0) : ℝ) * ∫ u, Φ (discVal M m z) u ∂ν) ^ 2 := by
  intro δnn a b
  let z₀ := discIdx M m (Y (μ.restrict (Ioc 0 a ×ˢ Set.univ)) (a : ℝ))
  rw [cellInc_eval]
  symm
  rw [Finset.sum_eq_single z₀]
  · have hmem : μ.restrict (Ioc 0 a ×ˢ Set.univ) ∈
        {μ' : Measure (ℝ≥0 × Z) | discIdx M m (Y μ' (a : ℝ)) = z₀} := rfl
    rw [Set.indicator_of_mem hmem, one_mul, truncSetIntegral_restrict_self]
  · intro z' _ hne
    have hnot : μ.restrict (Ioc 0 a ×ˢ Set.univ) ∉
        {μ' : Measure (ℝ≥0 × Z) | discIdx M m (Y μ' (a : ℝ)) = z'} := by
      simpa [z₀] using Ne.symm hne
    rw [Set.indicator_of_notMem hnot, zero_mul]
  · intro hnot
    exact False.elim (hnot (discIdx_mem m _))

private lemma cellInc_memLp_two {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [IsFiniteMeasure ν]
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    {Y : Measure (ℝ≥0 × Z) → ℝ → ℝ} (hY_meas : ∀ s ≥ (0 : ℝ), Measurable (fun μ ↦ Y μ s))
    {Φ : ℝ → Z → ℝ} (hΦ_meas : ∀ y, Measurable (Φ y))
    {M C : ℝ} (hM : 0 ≤ M) (hΦ_bd : ∀ y, |y| ≤ M → ∀ u, |Φ y u| ≤ C)
    (m j : ℕ) :
    MemLp (fun ω ↦ cellInc Y Φ ν M m j (Prm ω)) 2 P ∧
      ∫ ω, cellInc Y Φ ν M m j (Prm ω) ^ 2 ∂P ≤
        ((2 : ℝ)⁻¹ ^ m) * C ^ 2 * ν.real Set.univ := by
  have : IsProbabilityMeasure P := hPrm.isProbabilityMeasure
  let δnn : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ m
  let a : ℝ≥0 := (j : ℝ≥0) * δnn
  let b : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) * δnn
  let A : Set (ℝ≥0 × Z) := Ioc 0 a ×ˢ Set.univ
  let B : Set (ℝ≥0 × Z) := Ioc a b ×ˢ Set.univ
  have hAm : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hBm : MeasurableSet B := measurableSet_Ioc.prod MeasurableSet.univ
  have hab : a ≤ b := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) δnn.coe_nonneg
  have hba_nn : b - a = δnn := (eq_tsub_of_add_eq (by
    dsimp only [a, b]; push_cast; ring : δnn + a = b)).symm
  have hba : ((b - a : ℝ≥0) : ℝ) = (2 : ℝ)⁻¹ ^ m := by rw [hba_nn]; rfl
  have hind : IndepFun (fun ω ↦ (Prm ω).restrict A) (fun ω ↦ (Prm ω).restrict B) P :=
    hPrm.indepFun_restrict hAm hBm
      (Set.disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl)))
  have hresA_m : Measurable (fun ω ↦ (Prm ω).restrict A) := (hPrm.restrict hAm).measurable
  have hresB_m : Measurable (fun ω ↦ (Prm ω).restrict B) := (hPrm.restrict hBm).measurable
  have hidx_m : Measurable (fun μ' : Measure (ℝ≥0 × Z) ↦ discIdx M m (Y μ' (a : ℝ))) :=
    measurable_const.max (measurable_const.min
      (Int.measurable_floor.comp ((hY_meas (a : ℝ) a.coe_nonneg).mul measurable_const)))
  let indF : ℤ → Measure (ℝ≥0 × Z) → ℝ := fun z μ' ↦
    {μ'' : Measure (ℝ≥0 × Z) | discIdx M m (Y μ'' (a : ℝ)) = z}.indicator (fun _ ↦ (1 : ℝ)) μ'
  have hindF_m (z : ℤ) : Measurable (indF z) :=
    measurable_const.indicator (hidx_m (measurableSet_singleton z))
  let Gz : ℤ → Measure (ℝ≥0 × Z) → ℝ := fun z η ↦
    truncSetIntegral Set.univ (Φ (discVal M m z) ∘ Prod.snd) η -
      ((b - a : ℝ≥0) : ℝ) * ∫ u, Φ (discVal M m z) u ∂ν
  have hstats (z : ℤ) := strip_stats hPrm hab (hΦ_meas (discVal M m z))
    (hΦ_bd (discVal M m z) (abs_le.mpr (discVal_mem hM m z)))
  have hterm_mem (z : ℤ) :
      MemLp (fun ω ↦ indF z ((Prm ω).restrict A) * Gz z ((Prm ω).restrict B)) 2 P := by
    have hGz_mem : MemLp (fun ω ↦ Gz z ((Prm ω).restrict B)) 2 P := (hstats z).2.1
    have hprod_m : Measurable (fun ω ↦ indF z ((Prm ω).restrict A) * Gz z ((Prm ω).restrict B)) :=
      ((hindF_m z).comp hresA_m).mul ((hstats z).1.comp hresB_m)
    refine hGz_mem.mono hprod_m.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have h1 : |indF z ((Prm ω).restrict A)| ≤ 1 := by
      dsimp only [indF]
      by_cases h : (Prm ω).restrict A ∈ {μ'' | discIdx M m (Y μ'' (a : ℝ)) = z} <;> simp [h]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  have hcell_eq : (fun ω ↦ cellInc Y Φ ν M m j (Prm ω)) =
      ∑ z ∈ discSet M m, fun ω ↦ indF z ((Prm ω).restrict A) * Gz z ((Prm ω).restrict B) := by
    funext ω; rw [Finset.sum_apply]; rfl
  have hmem : MemLp (fun ω ↦ cellInc Y Φ ν M m j (Prm ω)) 2 P := by
    rw [hcell_eq]
    exact memLp_finsetSum' _ fun z _ ↦ hterm_mem z
  refine ⟨hmem, ?_⟩
  have hsq_eq : (fun ω ↦ cellInc Y Φ ν M m j (Prm ω) ^ 2) =
      fun ω ↦ ∑ z ∈ discSet M m, indF z ((Prm ω).restrict A) * Gz z ((Prm ω).restrict B) ^ 2 := by
    funext ω
    exact cellInc_sq_eval Y Φ ν M m j (Prm ω)
  have hterm2_int (z : ℤ) :
      Integrable (fun ω ↦ indF z ((Prm ω).restrict A) * Gz z ((Prm ω).restrict B) ^ 2) P := by
    have hGz2_int : Integrable (fun ω ↦ Gz z ((Prm ω).restrict B) ^ 2) P :=
      (memLp_two_iff_integrable_sq ((hstats z).1.comp hresB_m).aestronglyMeasurable).mp
        (hstats z).2.1
    have hprod2_m : Measurable
        (fun ω ↦ indF z ((Prm ω).restrict A) * Gz z ((Prm ω).restrict B) ^ 2) :=
      ((hindF_m z).comp hresA_m).mul (((hstats z).1.pow_const 2).comp hresB_m)
    refine hGz2_int.mono hprod2_m.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), abs_mul,
      abs_of_nonneg (sq_nonneg (Gz z _))]
    have h1 : |indF z ((Prm ω).restrict A)| ≤ 1 := by
      dsimp only [indF]
      by_cases h : (Prm ω).restrict A ∈ {μ'' | discIdx M m (Y μ'' (a : ℝ)) = z} <;> simp [h]
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  rw [hsq_eq, integral_finsetSum _ fun z _ ↦ hterm2_int z]
  have hprod_int (z : ℤ) :
      ∫ ω, indF z ((Prm ω).restrict A) * Gz z ((Prm ω).restrict B) ^ 2 ∂P =
        (∫ ω, indF z ((Prm ω).restrict A) ∂P) * ∫ ω, Gz z ((Prm ω).restrict B) ^ 2 ∂P :=
    hind.integral_fun_comp_mul_comp hresA_m.aemeasurable hresB_m.aemeasurable
      (hindF_m z).aestronglyMeasurable ((hstats z).1.pow_const 2).aestronglyMeasurable
  simp_rw [hprod_int]
  have hbound : ∑ z ∈ discSet M m, (∫ ω, indF z ((Prm ω).restrict A) ∂P) *
      ∫ ω, Gz z ((Prm ω).restrict B) ^ 2 ∂P ≤
      ∑ z ∈ discSet M m, (∫ ω, indF z ((Prm ω).restrict A) ∂P) *
        (((2 : ℝ)⁻¹ ^ m) * C ^ 2 * ν.real Set.univ) := by
    refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_
      (integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [← hba]
    exact (hstats z).2.2.2
  refine hbound.trans_eq ?_
  have hindF_int (z : ℤ) : Integrable (fun ω ↦ indF z ((Prm ω).restrict A)) P :=
    Integrable.of_bound ((hindF_m z).comp hresA_m).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [indF]
      by_cases h : (Prm ω).restrict A ∈ {μ'' | discIdx M m (Y μ'' (a : ℝ)) = z} <;> simp [h])
  have hpart (ω : Ω) : ∑ z ∈ discSet M m, indF z ((Prm ω).restrict A) = 1 := by
    let z₀ := discIdx M m (Y ((Prm ω).restrict A) (a : ℝ))
    rw [Finset.sum_eq_single z₀]
    · have hmem' : (Prm ω).restrict A ∈ {μ'' | discIdx M m (Y μ'' (a : ℝ)) = z₀} := rfl
      simp [indF, Set.indicator_of_mem hmem']
    · intro z' _ hne
      have hnot : (Prm ω).restrict A ∉ {μ'' | discIdx M m (Y μ'' (a : ℝ)) = z'} := by
        simpa [z₀] using Ne.symm hne
      simp [indF, Set.indicator_of_notMem hnot]
    · intro hnot
      exact False.elim (hnot (discIdx_mem m _))
  rw [← Finset.sum_mul, ← integral_finsetSum _ (fun z _ ↦ hindF_int z)]
  simp_rw [hpart]
  simp

private lemma cellInc_ortho {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [IsFiniteMeasure ν]
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    {Y : Measure (ℝ≥0 × Z) → ℝ → ℝ} (hY_meas : ∀ s ≥ (0 : ℝ), Measurable (fun μ ↦ Y μ s))
    {Φ : ℝ → Z → ℝ} (hΦ_meas : ∀ y, Measurable (Φ y))
    {M C : ℝ} (hM : 0 ≤ M) (hΦ_bd : ∀ y, |y| ≤ M → ∀ u, |Φ y u| ≤ C)
    {m j k : ℕ} (hjk : j < k) :
    ∫ ω, cellInc Y Φ ν M m j (Prm ω) * cellInc Y Φ ν M m k (Prm ω) ∂P = 0 := by
  let δnn : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ m
  let ak : ℝ≥0 := (k : ℝ≥0) * δnn
  let bk : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) * δnn
  let Ak : Set (ℝ≥0 × Z) := Ioc 0 ak ×ˢ Set.univ
  let Bk : Set (ℝ≥0 × Z) := Ioc ak bk ×ˢ Set.univ
  have hAkm : MeasurableSet Ak := measurableSet_Ioc.prod MeasurableSet.univ
  have hBkm : MeasurableSet Bk := measurableSet_Ioc.prod MeasurableSet.univ
  have hind : IndepFun (fun ω ↦ (Prm ω).restrict Ak) (fun ω ↦ (Prm ω).restrict Bk) P :=
    hPrm.indepFun_restrict hAkm hBkm
      (Set.disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl)))
  have hresAk_m : Measurable (fun ω ↦ (Prm ω).restrict Ak) := (hPrm.restrict hAkm).measurable
  have hresBk_m : Measurable (fun ω ↦ (Prm ω).restrict Bk) := (hPrm.restrict hBkm).measurable
  have hak_le : ak ≤ bk :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) δnn.coe_nonneg
  have hj_mem : MemLp (fun ω ↦ cellInc Y Φ ν M m j (Prm ω)) 2 P :=
    (cellInc_memLp_two hPrm hY_meas hΦ_meas hM hΦ_bd m j).1
  have hidx_m : Measurable (fun μ' : Measure (ℝ≥0 × Z) ↦ discIdx M m (Y μ' (ak : ℝ))) :=
    measurable_const.max (measurable_const.min
      (Int.measurable_floor.comp ((hY_meas (ak : ℝ) ak.coe_nonneg).mul measurable_const)))
  let indk : ℤ → Measure (ℝ≥0 × Z) → ℝ := fun z μ' ↦
    {μ'' : Measure (ℝ≥0 × Z) | discIdx M m (Y μ'' (ak : ℝ)) = z}.indicator (fun _ ↦ (1 : ℝ)) μ'
  have hindk_m (z : ℤ) : Measurable (indk z) :=
    measurable_const.indicator (hidx_m (measurableSet_singleton z))
  let Gz : ℤ → Measure (ℝ≥0 × Z) → ℝ := fun z η ↦
    truncSetIntegral Set.univ (Φ (discVal M m z) ∘ Prod.snd) η -
      ((bk - ak : ℝ≥0) : ℝ) * ∫ u, Φ (discVal M m z) u ∂ν
  have hstats (z : ℤ) := strip_stats hPrm hak_le (hΦ_meas (discVal M m z))
    (hΦ_bd (discVal M m z) (abs_le.mpr (discVal_mem hM m z)))
  have hleft_mem (z : ℤ) :
      MemLp (fun ω ↦ cellInc Y Φ ν M m j (Prm ω) * indk z ((Prm ω).restrict Ak)) 2 P := by
    refine hj_mem.mono (hj_mem.aestronglyMeasurable.mul
      ((hindk_m z).comp hresAk_m).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have h1 : |indk z ((Prm ω).restrict Ak)| ≤ 1 := by
      dsimp only [indk]
      by_cases h : (Prm ω).restrict Ak ∈ {μ'' | discIdx M m (Y μ'' (ak : ℝ)) = z} <;> simp [h]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hterm_int (z : ℤ) :
      Integrable (fun ω ↦ (cellInc Y Φ ν M m j (Prm ω) * indk z ((Prm ω).restrict Ak)) *
        Gz z ((Prm ω).restrict Bk)) P :=
    (hleft_mem z).integrable_mul (hstats z).2.1
  have hprod_eq (ω : Ω) :
      cellInc Y Φ ν M m j (Prm ω) * cellInc Y Φ ν M m k (Prm ω) =
        ∑ z ∈ discSet M m, (cellInc Y Φ ν M m j (Prm ω) * indk z ((Prm ω).restrict Ak)) *
          Gz z ((Prm ω).restrict Bk) := by
    dsimp only [cellInc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [indk, Gz, Ak, Bk, ak, bk, δnn]
    ring
  simp_rw [hprod_eq]
  rw [integral_finsetSum _ fun z _ ↦ hterm_int z]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  let fL : Measure (ℝ≥0 × Z) → ℝ := fun μ' ↦ cellInc Y Φ ν M m j μ' * indk z μ'
  have hfL_m : Measurable fL := (measurable_cellInc hY_meas hΦ_meas ν M m j).mul (hindk_m z)
  have hfac_eq :
      (fun ω ↦ (cellInc Y Φ ν M m j (Prm ω) * indk z ((Prm ω).restrict Ak)) *
        Gz z ((Prm ω).restrict Bk)) =
      fun ω ↦ fL ((Prm ω).restrict Ak) * Gz z ((Prm ω).restrict Bk) := by
    funext ω; dsimp only [fL]; rw [cellInc_factors_through_restrict Y Φ ν M m hjk (Prm ω)]
  rw [hfac_eq, hind.integral_fun_comp_mul_comp hresAk_m.aemeasurable hresBk_m.aemeasurable
    hfL_m.aestronglyMeasurable (hstats z).1.aestronglyMeasurable, (hstats z).2.2.1, mul_zero]

/-- Sum of `N * 2 ^ m` causal dyadic cell increments over `(0, N]`. -/
def cellSum {Z : Type*} [MeasurableSpace Z] (Y : Measure (ℝ≥0 × Z) → ℝ → ℝ)
    (Φ : ℝ → Z → ℝ) (ν : Measure Z) (M : ℝ) (N m : ℕ) (μ : Measure (ℝ≥0 × Z)) : ℝ :=
  ∑ j ∈ Finset.range (N * 2 ^ m), cellInc Y Φ ν M m j μ

/-- Defining equation for `cellSum`. -/
theorem cellSum_def {Z : Type*} [MeasurableSpace Z] (Y : Measure (ℝ≥0 × Z) → ℝ → ℝ)
    (Φ : ℝ → Z → ℝ) (ν : Measure Z) (M : ℝ) (N m : ℕ) (μ : Measure (ℝ≥0 × Z)) :
    cellSum Y Φ ν M N m μ = ∑ j ∈ Finset.range (N * 2 ^ m), cellInc Y Φ ν M m j μ := rfl

/-- Measurability of `cellSum Y Φ ν M N m` as a function of the jump measure. -/
theorem measurable_cellSum {Z : Type*} [MeasurableSpace Z]
    {Y : Measure (ℝ≥0 × Z) → ℝ → ℝ} (hY_meas : ∀ s ≥ (0 : ℝ), Measurable (fun μ ↦ Y μ s))
    {Φ : ℝ → Z → ℝ} (hΦ_meas : ∀ y, Measurable (Φ y)) (ν : Measure Z) (M : ℝ) (N m : ℕ) :
    Measurable (cellSum Y Φ ν M N m) :=
  Finset.measurable_sum _ fun j _ ↦ measurable_cellInc hY_meas hΦ_meas ν M m j

/-- Uniform $L^2$ upper bound for `cellSum` on `[0, N]`:
`∫⁻ ω, ENNReal.ofReal (cellSum Y Φ ν M N m (Prm ω) ^ 2) ∂P ≤`
`ENNReal.ofReal (N * C ^ 2 * ν.real univ)`. -/
theorem lintegral_cellSum_sq_le {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [IsFiniteMeasure ν]
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    {Y : Measure (ℝ≥0 × Z) → ℝ → ℝ} (hY_meas : ∀ s ≥ (0 : ℝ), Measurable (fun μ ↦ Y μ s))
    {Φ : ℝ → Z → ℝ} (hΦ_meas : ∀ y, Measurable (Φ y))
    {M C : ℝ} (hM : 0 ≤ M) (hΦ_bd : ∀ y, |y| ≤ M → ∀ u, |Φ y u| ≤ C)
    (N m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (cellSum Y Φ ν M N m (Prm ω) ^ 2) ∂P ≤
      ENNReal.ofReal ((N : ℝ) * C ^ 2 * ν.real Set.univ) := by
  have hm : Measurable fun ω ↦ cellSum Y Φ ν M N m (Prm ω) :=
    (measurable_cellSum hY_meas hΦ_meas ν M N m).comp hPrm.measurable
  have hmem : MemLp (fun ω ↦ cellSum Y Φ ν M N m (Prm ω)) 2 P := by
    have heq : (fun ω ↦ cellSum Y Φ ν M N m (Prm ω)) =
        ∑ j ∈ Finset.range (N * 2 ^ m), fun ω ↦ cellInc Y Φ ν M m j (Prm ω) := by
      funext ω; rw [Finset.sum_apply]; rfl
    rw [heq]
    exact memLp_finsetSum' _ fun j _ ↦ (cellInc_memLp_two hPrm hY_meas hΦ_meas hM hΦ_bd m j).1
  have hint_sq : Integrable (fun ω ↦ cellSum Y Φ ν M N m (Prm ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hmem
  have hint_prod (j k : ℕ) :
      Integrable (fun ω ↦ cellInc Y Φ ν M m j (Prm ω) * cellInc Y Φ ν M m k (Prm ω)) P :=
    (cellInc_memLp_two hPrm hY_meas hΦ_meas hM hΦ_bd m j).1.integrable_mul
      (cellInc_memLp_two hPrm hY_meas hΦ_meas hM hΦ_bd m k).1
  have hsq_sum : (fun ω ↦ cellSum Y Φ ν M N m (Prm ω) ^ 2) =
      fun ω ↦ ∑ j ∈ Finset.range (N * 2 ^ m), ∑ k ∈ Finset.range (N * 2 ^ m),
        cellInc Y Φ ν M m j (Prm ω) * cellInc Y Φ ν M m k (Prm ω) := by
    funext ω; dsimp only [cellSum]; rw [sq, Finset.sum_mul_sum]
  have hint_le : ∫ ω, cellSum Y Φ ν M N m (Prm ω) ^ 2 ∂P ≤
      (N : ℝ) * C ^ 2 * ν.real Set.univ := by
    rw [hsq_sum, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_prod j k]
    have hrow (j : ℕ) (hj : j ∈ Finset.range (N * 2 ^ m)) :
        ∑ k ∈ Finset.range (N * 2 ^ m),
          ∫ ω, cellInc Y Φ ν M m j (Prm ω) * cellInc Y Φ ν M m k (Prm ω) ∂P =
          ∫ ω, cellInc Y Φ ν M m j (Prm ω) ^ 2 ∂P := by
      rw [Finset.sum_eq_single j]
      · simp_rw [sq]
      · intro k _ hne
        rcases lt_or_gt_of_ne hne with hgt | hlt
        · simp_rw [mul_comm (cellInc Y Φ ν M m j (Prm _))]
          exact cellInc_ortho hPrm hY_meas hΦ_meas hM hΦ_bd hgt
        · exact cellInc_ortho hPrm hY_meas hΦ_meas hM hΦ_bd hlt
      · intro hnot; exact False.elim (hnot hj)
    calc
      ∑ j ∈ Finset.range (N * 2 ^ m), ∫ ω, ∑ k ∈ Finset.range (N * 2 ^ m),
          cellInc Y Φ ν M m j (Prm ω) * cellInc Y Φ ν M m k (Prm ω) ∂P
        = ∑ j ∈ Finset.range (N * 2 ^ m), ∑ k ∈ Finset.range (N * 2 ^ m),
            ∫ ω, cellInc Y Φ ν M m j (Prm ω) * cellInc Y Φ ν M m k (Prm ω) ∂P :=
          Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hint_prod j k
      _ = ∑ j ∈ Finset.range (N * 2 ^ m), ∫ ω, cellInc Y Φ ν M m j (Prm ω) ^ 2 ∂P :=
          Finset.sum_congr rfl hrow
      _ ≤ ∑ _ ∈ Finset.range (N * 2 ^ m), ((2 : ℝ)⁻¹ ^ m) * C ^ 2 * ν.real Set.univ :=
          Finset.sum_le_sum fun j _ ↦ (cellInc_memLp_two hPrm hY_meas hΦ_meas hM hΦ_bd m j).2
      _ = (N : ℝ) * C ^ 2 * ν.real Set.univ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          have hpow : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
          calc
            (N : ℝ) * (2 : ℝ) ^ m * (((2 : ℝ)⁻¹ ^ m) * C ^ 2 * ν.real Set.univ)
              = (N : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) * C ^ 2 * ν.real Set.univ := by ring
            _ = (N : ℝ) * C ^ 2 * ν.real Set.univ := by rw [hpow, mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hint_le

end CellOrthogonality

end Papers.arxiv_2112_14876
