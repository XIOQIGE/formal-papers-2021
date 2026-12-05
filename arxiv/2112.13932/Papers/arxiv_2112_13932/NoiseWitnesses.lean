module

public import Papers.arxiv_2112_13932.Defs
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.Independence.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Summers, Maryam Kamgarpour,
   "Distributionally Robust Bootstrap Optimization", arXiv:2112.13932,
   https://arxiv.org/abs/2112.13932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Assumption 1 Noise Witnesses and Combinatorial Tail Lower Bounds

Constructs explicit canonical Assumption 1 noise models (scaled Rademacher distributions and
symmetric discrete Weibull-4 distributions) together with exact atom/tail probabilities and an
elementary central-deviation binomial lower bound for `Refutations.lean`.

## Main results

- `rademacherScaledMeasure`, `rademacherProdMeasure`, `alphaSubExpNoiseAssumption_rademacher`,
  `psiOrliczNorm_id_rademacherScaledMeasure`, `rademacherProdMeasure_all_pos`,
  `choose_add_ge_exp`, `rademacherProdMeasure_sum_eq_ge`: scaled Rademacher Assumption 1
  witnesses and exact/binomial lower bounds.
- `symWeibullFourMeasure`, `symWeibullProdMeasure`, `alphaSubExpNoiseAssumption_symWeibullFour`,
  `symWeibullFourMeasure_tail_eq`, `symWeibullFourMeasure_singleton_zero`: symmetric discrete
  Weibull-4 ($\alpha = 4$) Assumption 1 witness with exact power-4 tail decay.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_13932

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ### Scaled Rademacher Assumption 1 Noise Family -/

/-- Scaled Rademacher distribution taking values $\pm S$ with probability $1/2$ each. -/
def rademacherScaledMeasure (S : ℝ) : Measure ℝ :=
  TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ S * x)

lemma rademacherScaledMeasure_def (S : ℝ) :
    rademacherScaledMeasure S =
      TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ S * x) := by rfl

instance isProbabilityMeasure_rademacherScaledMeasure (S : ℝ) :
    IsProbabilityMeasure (rademacherScaledMeasure S) := by
  rw [rademacherScaledMeasure_def]
  exact ⟨by rw [Measure.map_apply (continuous_const_mul S).measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Product of $n$ i.i.d. scaled Rademacher coordinates taking values in $\{-S, S\}^n$. -/
def rademacherProdMeasure (n : ℕ) (S : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ rademacherScaledMeasure S

lemma rademacherProdMeasure_def (n : ℕ) (S : ℝ) :
    rademacherProdMeasure n S = Measure.pi fun _ : Fin n ↦ rademacherScaledMeasure S := by rfl

instance isProbabilityMeasure_rademacherProdMeasure (n : ℕ) (S : ℝ) :
    IsProbabilityMeasure (rademacherProdMeasure n S) := by
  rw [rademacherProdMeasure_def]
  infer_instance

theorem integrable_id_rademacherScaledMeasure (S : ℝ) :
    Integrable (id : ℝ → ℝ) (rademacherScaledMeasure S) := by
  rw [rademacherScaledMeasure_def]
  exact (integrable_map_measure aestronglyMeasurable_id
    (continuous_const_mul S).aemeasurable).mpr
    (TauCeti.Probability.integrable_rademacherMeasure _)

theorem integral_id_rademacherScaledMeasure (S : ℝ) :
    ∫ x : ℝ, x ∂(rademacherScaledMeasure S) = 0 := by
  rw [rademacherScaledMeasure_def,
    integral_map (f := fun x : ℝ ↦ x) (continuous_const_mul S).aemeasurable
      aestronglyMeasurable_id,
    TauCeti.Probability.integral_rademacherMeasure]
  simp only [smul_eq_mul]
  ring

theorem memLp_two_id_rademacherScaledMeasure (S : ℝ) :
    MemLp (id : ℝ → ℝ) 2 (rademacherScaledMeasure S) := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, rademacherScaledMeasure_def]
  exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
    (continuous_const_mul S).aemeasurable).mpr
    (TauCeti.Probability.integrable_rademacherMeasure _)

theorem variance_id_rademacherScaledMeasure (S : ℝ) :
    variance (id : ℝ → ℝ) (rademacherScaledMeasure S) = S ^ 2 := by
  rw [variance_eq_integral aemeasurable_id]
  have hmean : ∫ x : ℝ, id x ∂rademacherScaledMeasure S = 0 :=
    integral_id_rademacherScaledMeasure S
  rw [hmean]
  simp only [id_eq, sub_zero, rademacherScaledMeasure_def]
  rw [integral_map (f := fun x : ℝ ↦ x ^ 2) (continuous_const_mul S).aemeasurable
    (continuous_pow 2).aestronglyMeasurable, TauCeti.Probability.integral_rademacherMeasure]
  simp only [smul_eq_mul]
  ring

theorem eOrliczPsiNorm_id_rademacherScaledMeasure {α : ℝ} (hα : 0 < α) (S : ℝ) :
    eOrliczPsiNorm α (id : ℝ → ℝ) (rademacherScaledMeasure S) =
      ENNReal.ofReal |S| * eOrliczPsiNorm α (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure := by
  have hmeas : ∀ c : ℝ≥0, Measurable fun x : ℝ ↦
      ENNReal.ofReal (psiOrlicz α (|x| / (c : ℝ))) := fun c ↦ by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    exact (Measurable.exp ((continuous_abs.measurable.div_const _).pow_const α)).sub_const 1
  have hlin : ∀ c : ℝ≥0,
      ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz α (|id x| / (c : ℝ))) ∂(rademacherScaledMeasure S) =
        ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz α (|S * id x| / (c : ℝ)))
          ∂TauCeti.Probability.rademacherMeasure := fun c ↦ by
    rw [rademacherScaledMeasure_def]
    dsimp only [id_eq]
    rw [lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz α (|x| / (c : ℝ))))
      (hmeas c) (continuous_const_mul S).measurable]
  have heq : eOrliczPsiNorm α (id : ℝ → ℝ) (rademacherScaledMeasure S) =
      eOrliczPsiNorm α (fun x : ℝ ↦ S * id x) TauCeti.Probability.rademacherMeasure := by
    simp only [eOrliczPsiNorm_def, hlin]
  rw [heq, eOrliczPsiNorm_const_mul hα S id TauCeti.Probability.rademacherMeasure]

theorem psiOrliczNorm_id_rademacherScaledMeasure {α : ℝ} (hα : 0 < α) {S : ℝ} (hS : 0 ≤ S) :
    MemOrliczPsi α (id : ℝ → ℝ) (rademacherScaledMeasure S) ∧
      psiOrliczNorm α (id : ℝ → ℝ) (rademacherScaledMeasure S) =
        S / (Real.log 2) ^ (1 / α) := by
  obtain ⟨hmem, hnorm⟩ := ProbabilityTheory.memOrliczPsi_id_rademacherMeasure (α := α) hα
  have heq : eOrliczPsiNorm α (id : ℝ → ℝ) (rademacherScaledMeasure S) =
      ENNReal.ofReal |S| * eOrliczPsiNorm α (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure :=
    eOrliczPsiNorm_id_rademacherScaledMeasure hα S
  refine ⟨?_, ?_⟩
  · rw [memOrliczPsi_iff, heq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memOrliczPsi_iff.mp hmem)
  · rw [psiOrliczNorm_def, heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg S),
      abs_of_nonneg hS, ← psiOrliczNorm_def, hnorm, mul_one_div]

private lemma eOrliczPsiNorm_eval_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (α : ℝ) (i : ι) :
    eOrliczPsiNorm α (fun ω : ι → ℝ ↦ ω i) (Measure.pi μ) =
      eOrliczPsiNorm α (id : ℝ → ℝ) (μ i) := by
  have hmeas : ∀ c : ℝ≥0, Measurable fun x : ℝ ↦
      ENNReal.ofReal (psiOrlicz α (|x| / (c : ℝ))) := fun c ↦ by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    exact (Measurable.exp ((continuous_abs.measurable.div_const _).pow_const α)).sub_const 1
  have hmp := (MeasureTheory.measurePreserving_eval μ i).map_eq
  have hlin : ∀ c : ℝ≥0,
      ∫⁻ ω : ι → ℝ, ENNReal.ofReal (psiOrlicz α (|ω i| / (c : ℝ))) ∂(Measure.pi μ) =
        ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz α (|id x| / (c : ℝ))) ∂(μ i) := fun c ↦ by
    dsimp only [id_eq]
    calc ∫⁻ ω : ι → ℝ, ENNReal.ofReal (psiOrlicz α (|ω i| / (c : ℝ))) ∂(Measure.pi μ)
        = ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz α (|x| / (c : ℝ)))
            ∂((Measure.pi μ).map fun ω : ι → ℝ ↦ ω i) :=
          (lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz α (|x| / (c : ℝ))))
            (hmeas c) (measurable_pi_apply i)).symm
      _ = ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz α (|x| / (c : ℝ))) ∂(μ i) := by rw [hmp]
  simp only [eOrliczPsiNorm_def, hlin]

theorem psiOrliczNorm_rademacherProdMeasure (n : ℕ) {α S : ℝ} (hα : 0 < α) (hS : 0 ≤ S)
    (i : Fin n) :
    psiOrliczNorm α (fun ω : Fin n → ℝ ↦ ω i) (rademacherProdMeasure n S) =
      S / (Real.log 2) ^ (1 / α) := by
  rw [psiOrliczNorm_def, rademacherProdMeasure_def, eOrliczPsiNorm_eval_pi,
    ← psiOrliczNorm_def]
  exact (psiOrliczNorm_id_rademacherScaledMeasure hα hS).2

theorem alphaSubExpNoiseAssumption_rademacher (n : ℕ) {S α : ℝ} (hS : 0 < S) (hα : 2 < α) :
    AlphaSubExpNoiseAssumption (rademacherProdMeasure n S) n (fun i ω ↦ ω i)
      (rademacherScaledMeasure S) S α (2 * S) := by
  have hα_pos : 0 < α := by linarith
  refine
    { isProb_F := inferInstance
      indep := ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
      hasLaw := fun i ↦
        ⟨(measurable_pi_apply i).aemeasurable,
          (MeasureTheory.measurePreserving_eval
            (fun _ : Fin n ↦ rademacherScaledMeasure S) i).map_eq⟩
      integrable_F := integrable_id_rademacherScaledMeasure S
      memLp_two_F := memLp_two_id_rademacherScaledMeasure S
      mean_zero := integral_id_rademacherScaledMeasure S
      sigma_nonneg := hS.le
      variance_eq := variance_id_rademacherScaledMeasure S
      two_lt_alpha := hα
      zero_lt_K := by positivity
      subExp_tail := fun i t ht ↦ ?_
      memOrliczPsi := fun i ↦ ?_ }
  · have hmap : (rademacherProdMeasure n S).map (fun ω : Fin n → ℝ ↦ ω i) =
        rademacherScaledMeasure S :=
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin n ↦ rademacherScaledMeasure S) i).map_eq
    have hpre : (rademacherProdMeasure n S).real {ω | t ≤ |ω i|} =
        (rademacherScaledMeasure S).real {x : ℝ | t ≤ |x|} := by
      rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply (measurable_pi_apply i)
        (measurableSet_le measurable_const continuous_abs.measurable)]
      rfl
    rw [hpre]
    by_cases htS : t ≤ S
    · have hhalf_le : (t / (2 * S)) ^ α ≤ 1 / 4 := by
        have hratio : t / (2 * S) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have h1 : (t / (2 * S)) ^ α ≤ (1 / 2 : ℝ) ^ α :=
          Real.rpow_le_rpow (by positivity) hratio hα_pos.le
        have h2 : (1 / 2 : ℝ) ^ α ≤ (1 / 2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα.le
        norm_num at h2
        exact h1.trans h2
      have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by
        linarith [Real.log_two_gt_d9]
      have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(t ^ α / (2 * S) ^ α)) := by
        have harg : -Real.log 2 ≤ -(t ^ α / (2 * S) ^ α) := by
          have hrpow : t ^ α / (2 * S) ^ α = (t / (2 * S)) ^ α :=
            (Real.div_rpow ht (by positivity) α).symm
          linarith [hrpow, hhalf_le, hlog2]
        calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
          _ = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log zero_lt_two]
          _ ≤ Real.exp (-(t ^ α / (2 * S) ^ α)) := Real.exp_le_exp.mpr harg
      calc (rademacherScaledMeasure S).real {x : ℝ | t ≤ |x|}
          ≤ 1 := measureReal_le_one
        _ ≤ 2 * Real.exp (-(t ^ α / (2 * S) ^ α)) := by linarith
    · have htS' : S < t := lt_of_not_ge htS
      have hzero : (rademacherScaledMeasure S) {x : ℝ | t ≤ |x|} = 0 := by
        have hphi : Measurable (fun x : ℝ ↦ S * x) := (continuous_const_mul S).measurable
        rw [rademacherScaledMeasure_def, Measure.map_apply hphi
          (measurableSet_le measurable_const continuous_abs.measurable)]
        have hsub : ((fun x : ℝ ↦ S * x) ⁻¹' {x : ℝ | t ≤ |x|}) ∩ {(-1 : ℝ), 1} = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred,
            Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro htx hx
          rcases hx with rfl | rfl <;> simp [abs_of_pos hS] at htx <;> linarith
        have hc : TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1}ᶜ) = 0 := by
          rw [TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
            Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
          simp
        refine measure_mono_null (t := {(-1 : ℝ), 1}ᶜ) (fun x hx ↦ ?_) hc
        intro hx2
        have hmem : x ∈ ((fun x : ℝ ↦ S * x) ⁻¹' {x : ℝ | t ≤ |x|}) ∩ {(-1 : ℝ), 1} := ⟨hx, hx2⟩
        rw [hsub] at hmem
        exact hmem
      rw [measureReal_def, hzero, ENNReal.toReal_zero]
      positivity
  · rw [memOrliczPsi_iff, rademacherProdMeasure_def, eOrliczPsiNorm_eval_pi]
    exact memOrliczPsi_iff.mp (psiOrliczNorm_id_rademacherScaledMeasure hα_pos hS.le).1

theorem rademacherScaledMeasure_singleton {S : ℝ} (hS : 0 < S) (x : ℝ) :
    rademacherScaledMeasure S {x} = if x = -S ∨ x = S then (1 / 2 : ℝ≥0∞) else 0 := by
  have hphi : Measurable (fun x : ℝ ↦ S * x) := (continuous_const_mul S).measurable
  rw [rademacherScaledMeasure_def, Measure.map_apply hphi (measurableSet_singleton x)]
  have hpre : (fun u : ℝ ↦ S * u) ⁻¹' {x} = {S⁻¹ * x} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      calc u = S⁻¹ * (S * u) := by field_simp [hS.ne']
        _ = S⁻¹ * x := by rw [h]
    · intro h
      rw [h]
      field_simp [hS.ne']
  rw [hpre, TauCeti.Probability.rademacherMeasure_singleton]
  have h1 : (S⁻¹ * x = -1 ∨ S⁻¹ * x = 1) ↔ (x = -S ∨ x = S) := by
    constructor <;> rintro (h | h)
    · left; calc x = S * (S⁻¹ * x) := by field_simp [hS.ne']
        _ = S * (-1) := by rw [h]
        _ = -S := by ring
    · right; calc x = S * (S⁻¹ * x) := by field_simp [hS.ne']
        _ = S * 1 := by rw [h]
        _ = S := by ring
    · left; rw [h]; field_simp [hS.ne']
    · right; rw [h]; field_simp [hS.ne']
  split_ifs with hA hB <;> simp_all

theorem rademacherProdMeasure_all_pos (n : ℕ) {S : ℝ} (hS : 0 < S) :
    (rademacherProdMeasure n S).real {ω : Fin n → ℝ | ∀ i : Fin n, ω i = S} = (1 / 2 : ℝ) ^ n := by
  have heq : {ω : Fin n → ℝ | ∀ i : Fin n, ω i = S} = Set.univ.pi fun _ : Fin n ↦ {S} := by
    ext ω
    simp [Set.mem_pi]
  rw [measureReal_def, heq, rademacherProdMeasure_def, Measure.pi_pi]
  have hterm : rademacherScaledMeasure S {S} = (1 / 2 : ℝ≥0∞) := by
    simp only [rademacherScaledMeasure_singleton hS S, or_true, ↓reduceIte]
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  norm_num

/-- Elementary binomial lower bound: for $m \ge 16$ and $r \le m / 4$,
$$\binom{2m}{m+r} 2^{-2m} \ge \frac{1}{2m+1} \exp\left(-\frac{4 r^2}{m}\right).$$ -/
theorem choose_add_ge_exp {m r : ℕ} (hm : 16 ≤ m) (hr : r ≤ m / 4) :
    ((2 * (m : ℝ) + 1)⁻¹) * Real.exp (-(4 * (r : ℝ) ^ 2 / (m : ℝ))) ≤
      (Nat.choose (2 * m) (m + r) : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmid : (2 * (m : ℝ) + 1)⁻¹ ≤ (Nat.choose (2 * m) m : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
    have hsum : ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j = 2 ^ (2 * m) :=
      Nat.sum_range_choose (2 * m)
    have hle_sum : 2 ^ (2 * m) ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
      calc 2 ^ (2 * m)
          = ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j := hsum.symm
        _ ≤ ∑ _j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m :=
            Finset.sum_le_sum fun j _ ↦ by
              simpa [Nat.mul_div_cancel_left m zero_lt_two] using
                Nat.choose_le_middle j (2 * m)
        _ = (2 * m + 1) * Nat.choose (2 * m) m := by
            simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hle_sumR : (2 : ℝ) ^ (2 * m) ≤ (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
      exact_mod_cast hle_sum
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
    have hstep : 1 ≤ (2 * (m : ℝ) + 1) * ((Nat.choose (2 * m) m : ℝ) *
        ((2 : ℝ) ^ (2 * m))⁻¹) := by
      rw [← mul_assoc, le_mul_inv_iff₀ h2pos, one_mul]
      exact hle_sumR
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀' (by positivity)]
    exact hstep
  have hstep_exp : ∀ k : ℕ, k ≤ r →
      Real.exp (-(4 * (k : ℝ) * (r : ℝ) / (m : ℝ))) * (Nat.choose (2 * m) m : ℝ) ≤
        (Nat.choose (2 * m) (m + k) : ℝ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ r := Nat.le_of_succ_le hk
      have ih' := ih hk_le
      have hkr : k + 1 ≤ m / 4 := hk.trans hr
      have hk_lt_m : k < m := by omega
      have hchoose_nat : (m + k + 1) * Nat.choose (2 * m) (m + k + 1) =
          (m - k) * Nat.choose (2 * m) (m + k) := by
        have h := Nat.choose_succ_right_eq (2 * m) (m + k)
        have h2 : 2 * m - (m + k) = m - k := by omega
        rw [h2] at h
        linarith
      have hchooseR : ((m : ℝ) + k + 1) * (Nat.choose (2 * m) (m + k + 1) : ℝ) =
          ((m : ℝ) - k) * (Nat.choose (2 * m) (m + k) : ℝ) := by
        have hcast : ((m + k + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) (m + k + 1) : ℝ) =
            ((m - k : ℕ) : ℝ) * (Nat.choose (2 * m) (m + k) : ℝ) := by
          exact_mod_cast hchoose_nat
        rw [Nat.cast_sub hk_lt_m.le] at hcast
        push_cast at hcast ⊢
        exact hcast
      have hx_nn : 0 ≤ 2 * (r : ℝ) / (m : ℝ) := by positivity
      have hx_le : 2 * (r : ℝ) / (m : ℝ) ≤ 1 / 2 := by
        have h4r : (4 * r : ℕ) ≤ m := by omega
        have h4rR : (4 : ℝ) * r ≤ m := by exact_mod_cast h4r
        rw [div_le_iff₀ hm_pos]
        linarith
      have hratio_ge : Real.exp (-(4 * (r : ℝ) / (m : ℝ))) ≤
          ((m : ℝ) - k) / ((m : ℝ) + k + 1) := by
        let x : ℝ := 2 * (r : ℝ) / (m : ℝ)
        have h1mx : (1 - x) * (1 + 2 * x) ≥ 1 := by
          have hxx : x * (1 - 2 * x) ≥ 0 := mul_nonneg hx_nn (by linarith)
          nlinarith
        have h1p2x : 0 < 1 + 2 * x := by linarith
        have hexp_le : Real.exp (-(2 * x)) ≤ 1 - x := by
          have hadd := Real.add_one_le_exp (2 * x)
          rw [Real.exp_neg]
          calc (Real.exp (2 * x))⁻¹
              ≤ (1 + 2 * x)⁻¹ := inv_anti₀ h1p2x (by linarith)
            _ ≤ 1 - x := (inv_le_iff_one_le_mul₀' h1p2x).mpr (by linarith)
        have hsub_ge : 1 - x ≤ ((m : ℝ) - k) / ((m : ℝ) + k + 1) := by
          have hk1 : (k : ℝ) + 1 ≤ r := by exact_mod_cast hk
          have hden : 0 < (m : ℝ) + k + 1 := by positivity
          rw [le_div_iff₀ hden]
          have h2k1 : 2 * (k : ℝ) + 1 ≤ 2 * (r : ℝ) := by linarith
          have hmul : (2 * (k : ℝ) + 1) * (m : ℝ) ≤ (2 * (r : ℝ)) * ((m : ℝ) + k + 1) := by
            nlinarith
          have hx_mul : x * ((m : ℝ) + k + 1) =
              (2 * (r : ℝ) * ((m : ℝ) + k + 1)) / (m : ℝ) := by
            dsimp [x]; ring
          have hdiff : ((2 * (k : ℝ) + 1) : ℝ) ≤ x * ((m : ℝ) + k + 1) := by
            rw [hx_mul, le_div_iff₀ hm_pos]
            linarith
          linarith
        have h2x : -(4 * (r : ℝ) / (m : ℝ)) = -(2 * x) := by dsimp [x]; ring
        rw [h2x]
        exact hexp_le.trans hsub_ge
      have hden_pos : (0 : ℝ) < (m : ℝ) + k + 1 := by positivity
      have hchoose_eq : (Nat.choose (2 * m) (m + (k + 1)) : ℝ) =
          (((m : ℝ) - k) / ((m : ℝ) + k + 1)) * (Nat.choose (2 * m) (m + k) : ℝ) := by
        rw [← Nat.add_assoc, div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
        linarith [hchooseR]
      rw [hchoose_eq]
      have hexp_split : Real.exp (-(4 * ((k + 1 : ℕ) : ℝ) * (r : ℝ) / (m : ℝ))) =
          Real.exp (-(4 * (r : ℝ) / (m : ℝ))) *
            Real.exp (-(4 * (k : ℝ) * (r : ℝ) / (m : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp_split, mul_assoc]
      exact mul_le_mul hratio_ge ih' (by positivity)
        (div_nonneg (by linarith [show (k : ℝ) ≤ m by exact_mod_cast hk_lt_m.le]) hden_pos.le)
  have hr_final := hstep_exp r le_rfl
  calc ((2 * (m : ℝ) + 1)⁻¹) * Real.exp (-(4 * (r : ℝ) ^ 2 / (m : ℝ)))
      ≤ ((Nat.choose (2 * m) m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)) *
          Real.exp (-(4 * (r : ℝ) * (r : ℝ) / (m : ℝ))) := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hmid (Real.exp_pos _).le
    _ = (Real.exp (-(4 * (r : ℝ) * (r : ℝ) / (m : ℝ))) * (Nat.choose (2 * m) m : ℝ)) *
          (1 / 2 : ℝ) ^ (2 * m) := by ring
    _ ≤ (Nat.choose (2 * m) (m + r) : ℝ) * (1 / 2 : ℝ) ^ (2 * m) :=
        mul_le_mul_of_nonneg_right hr_final (by positivity)

theorem rademacherProdMeasure_sum_eq_ge (m r : ℕ) (hr : r ≤ m) :
    (Nat.choose (2 * m) (m + r) : ℝ) * (1 / 2 : ℝ) ^ (2 * m) ≤
      (rademacherProdMeasure (2 * m) 1).real
        {ω : Fin (2 * m) → ℝ |
          (∀ i, ω i = 1 ∨ ω i = -1) ∧ ∑ i : Fin (2 * m), ω i = 2 * (r : ℝ)} := by
  classical
  let s : Finset (Finset (Fin (2 * m))) := Finset.powersetCard (m + r) Finset.univ
  let pt : Finset (Fin (2 * m)) → (Fin (2 * m) → ℝ) := fun A i ↦ if i ∈ A then 1 else -1
  have hpt_inj : Function.Injective pt := by
    intro A B hAB
    ext i
    have hi := congr_fun hAB i
    dsimp [pt] at hi
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB] at hi ⊢
    · norm_num at hi
    · norm_num at hi
  let img : Finset (Fin (2 * m) → ℝ) := s.image pt
  have hcard_img : img.card = Nat.choose (2 * m) (m + r) := by
    rw [Finset.card_image_of_injective s hpt_inj, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have himg_sub : (img : Set (Fin (2 * m) → ℝ)) ⊆
      {ω : Fin (2 * m) → ℝ |
        (∀ i, ω i = 1 ∨ ω i = -1) ∧ ∑ i : Fin (2 * m), ω i = 2 * (r : ℝ)} := by
    intro ω hω
    rcases Finset.mem_coe.mp hω |> Finset.mem_image.mp with ⟨A, hAs, rfl⟩
    have hcardA : A.card = m + r := (Finset.mem_powersetCard.mp hAs).2
    refine ⟨fun i ↦ by by_cases hi : i ∈ A <;> simp [pt, hi], ?_⟩
    have hsum : ∑ i : Fin (2 * m), pt A i =
        ((A.card : ℝ) * 1) + (((2 * m - A.card : ℕ) : ℝ) * (-1)) := by
      have hpart := Finset.sum_add_sum_compl A (fun i ↦ pt A i)
      have hA_eq : ∑ i ∈ A, pt A i = (A.card : ℝ) * 1 := by
        calc ∑ i ∈ A, pt A i
            = ∑ _i ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by simp [pt, hi]
          _ = (A.card : ℝ) * 1 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hAc_eq : ∑ i ∈ Aᶜ, pt A i = ((2 * m - A.card : ℕ) : ℝ) * (-1) := by
        have hcc : Aᶜ.card = 2 * m - A.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        calc ∑ i ∈ Aᶜ, pt A i
            = ∑ _i ∈ Aᶜ, (-1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
                simp [pt, Finset.mem_compl.mp hi]
          _ = (Aᶜ.card : ℝ) * (-1) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = ((2 * m - A.card : ℕ) : ℝ) * (-1) := by rw [hcc]
      linarith
    rw [hsum, hcardA]
    have hsub : 2 * m - (m + r) = m - r := by omega
    rw [hsub, Nat.cast_sub hr]
    push_cast
    ring
  have hsingle : ∀ ω ∈ img,
      rademacherProdMeasure (2 * m) 1 {ω} = ((1 / 2 : ℝ≥0∞)) ^ (2 * m) := by
    intro ω hω
    rcases Finset.mem_image.mp hω with ⟨A, _hAs, rfl⟩
    have heq : ({pt A} : Set (Fin (2 * m) → ℝ)) = Set.univ.pi fun i ↦ {pt A i} := by
      ext v
      simp [Set.mem_pi, funext_iff]
    rw [heq, rademacherProdMeasure_def, Measure.pi_pi]
    have hterm : ∀ i : Fin (2 * m),
        rademacherScaledMeasure 1 {pt A i} = (1 / 2 : ℝ≥0∞) := fun i ↦ by
      rw [rademacherScaledMeasure_singleton zero_lt_one]
      by_cases hi : i ∈ A <;> simp [pt, hi]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmeas_img : (rademacherProdMeasure (2 * m) 1) (img : Set (Fin (2 * m) → ℝ)) =
      (img.card : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) ^ (2 * m)) := by
    have hbi := measure_biUnion_finset (μ := rademacherProdMeasure (2 * m) 1)
      (s := img) (f := fun ω ↦ ({ω} : Set (Fin (2 * m) → ℝ)))
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun ω _ ↦ measurableSet_singleton ω)
    have himg_eq : (⋃ ω ∈ img, ({ω} : Set (Fin (2 * m) → ℝ))) = (img : Set (Fin (2 * m) → ℝ)) := by
      ext ω; simp
    rw [himg_eq] at hbi
    rw [hbi, Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul]
  have hreal_img : (rademacherProdMeasure (2 * m) 1).real (img : Set (Fin (2 * m) → ℝ)) =
      (Nat.choose (2 * m) (m + r) : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
    rw [measureReal_def, hmeas_img, ENNReal.toReal_mul, hcard_img, ENNReal.toReal_natCast,
      ENNReal.toReal_pow]
    norm_num
  exact hreal_img ▸ measureReal_mono himg_sub

/-! ### Symmetric Discrete Weibull-4 Assumption 1 Noise Family -/

/-- Atom weight $\frac{1}{2}(\exp(-m^2) - \exp(-(m+1)^2))$ for the symmetric discrete Weibull-4
distribution. -/
def symWeibullAtomWeight (m : ℕ) : ℝ :=
  (Real.exp (-((m : ℝ) ^ 2)) - Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2))) / 2

lemma symWeibullAtomWeight_nonneg (m : ℕ) : 0 ≤ symWeibullAtomWeight m := by
  rw [symWeibullAtomWeight]
  have hle : ((m : ℝ) ^ 2) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  linarith [Real.exp_le_exp.mpr (neg_le_neg hle)]

/-- Symmetric discrete distribution on $\{\pm \sqrt{m} : m \in \mathbb{N}\}$ with exact tail
$P(|X| \ge \sqrt{m}) = \exp(-m^2)$, satisfying Assumption 1 with $\alpha = 4 > 2$ and $K = 1$. -/
def symWeibullFourMeasure : Measure ℝ :=
  Measure.sum fun m : ℕ ↦
    ENNReal.ofReal (symWeibullAtomWeight m) •
      (Measure.dirac (Real.sqrt m) + Measure.dirac (-Real.sqrt m))

lemma symWeibullFourMeasure_def :
    symWeibullFourMeasure = Measure.sum fun m : ℕ ↦
      ENNReal.ofReal (symWeibullAtomWeight m) •
        (Measure.dirac (Real.sqrt m) + Measure.dirac (-Real.sqrt m)) := by rfl

private lemma tendsto_exp_neg_sq :
    Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ 2))) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ -((n : ℝ) ^ 2)) atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro b
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (-b) + 1, fun n hn ↦ ?_⟩
    have hnb : -b ≤ (n : ℝ) :=
      (Nat.le_ceil (-b)).trans (by exact_mod_cast (by omega : Nat.ceil (-b) ≤ n))
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    linarith
  exact Real.tendsto_exp_atBot.comp h1

private lemma tsum_symWeibull_tail (m₀ : ℕ) :
    (∑' m : ℕ, ENNReal.ofReal (Real.exp (-(((m + m₀ : ℕ) : ℝ) ^ 2)) -
        Real.exp (-(((m + m₀ + 1 : ℕ) : ℝ) ^ 2)))) =
      ENNReal.ofReal (Real.exp (-((m₀ : ℝ) ^ 2))) := by
  have hpart : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, (Real.exp (-(((m + m₀ : ℕ) : ℝ) ^ 2)) -
        Real.exp (-(((m + m₀ + 1 : ℕ) : ℝ) ^ 2)))) =
      Real.exp (-((m₀ : ℝ) ^ 2)) - Real.exp (-(((N + m₀ : ℕ) : ℝ) ^ 2)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : N + m₀ + 1 = N + 1 + m₀ := by omega
      rw [h1]
      ring
  have hhas : HasSum (fun m : ℕ ↦ Real.exp (-(((m + m₀ : ℕ) : ℝ) ^ 2)) -
      Real.exp (-(((m + m₀ + 1 : ℕ) : ℝ) ^ 2))) (Real.exp (-((m₀ : ℝ) ^ 2))) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ by
      have hle : ((m + m₀ : ℕ) : ℝ) ^ 2 ≤ ((m + m₀ + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) m₀]
      linarith [Real.exp_le_exp.mpr (neg_le_neg hle)])]
    simp_rw [hpart]
    have htend : Tendsto (fun N : ℕ ↦ Real.exp (-(((N + m₀ : ℕ) : ℝ) ^ 2))) atTop (nhds 0) :=
      tendsto_exp_neg_sq.comp (tendsto_add_atTop_nat m₀)
    simpa using tendsto_const_nhds.sub htend
  have hnn : ∀ m : ℕ, 0 ≤ Real.exp (-(((m + m₀ : ℕ) : ℝ) ^ 2)) -
      Real.exp (-(((m + m₀ + 1 : ℕ) : ℝ) ^ 2)) := fun m ↦ by
    have hle : ((m + m₀ : ℕ) : ℝ) ^ 2 ≤ ((m + m₀ + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) m₀]
    linarith [Real.exp_le_exp.mpr (neg_le_neg hle)]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhas.summable, hhas.tsum_eq]

instance isProbabilityMeasure_symWeibullFourMeasure :
    IsProbabilityMeasure symWeibullFourMeasure := by
  refine ⟨?_⟩
  rw [symWeibullFourMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ m : ℕ,
      (ENNReal.ofReal (symWeibullAtomWeight m) •
        (Measure.dirac (Real.sqrt m) + Measure.dirac (-Real.sqrt m))) Set.univ =
        ENNReal.ofReal (Real.exp (-((m : ℝ) ^ 2)) - Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2))) := by
    intro m
    simp only [smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply]
    rw [show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (symWeibullAtomWeight_nonneg m), symWeibullAtomWeight]
    congr 1; ring
  simp_rw [hterm]
  simpa using (tsum_symWeibull_tail 0).trans (by simp)

private lemma symWeibullFourMeasure_tail_of_iff (m₀ : ℕ) {s : Set ℝ} (hs : MeasurableSet s)
    (hpos : ∀ m : ℕ, Real.sqrt m ∈ s ↔ m₀ ≤ m)
    (hneg : ∀ m : ℕ, -Real.sqrt m ∈ s ↔ m₀ ≤ m) :
    symWeibullFourMeasure.real s = Real.exp (-((m₀ : ℝ) ^ 2)) := by
  rw [measureReal_def, symWeibullFourMeasure_def, Measure.sum_apply _ hs]
  have hterm : ∀ m : ℕ,
      (ENNReal.ofReal (symWeibullAtomWeight m) •
        (Measure.dirac (Real.sqrt m) + Measure.dirac (-Real.sqrt m))) s =
        if m₀ ≤ m then
          ENNReal.ofReal (Real.exp (-((m : ℝ) ^ 2)) - Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2)))
        else 0 := fun m ↦ by
    simp only [smul_apply, add_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    split_ifs with h
    · rw [Set.indicator_of_mem ((hpos m).mpr h), Set.indicator_of_mem ((hneg m).mpr h)]
      simp only [Pi.one_apply]
      rw [show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (symWeibullAtomWeight_nonneg m), symWeibullAtomWeight]
      congr 1; ring
    · rw [Set.indicator_of_notMem (mt (hpos m).mp h),
        Set.indicator_of_notMem (mt (hneg m).mp h), add_zero, mul_zero]
  simp_rw [hterm]
  have hshift : (∑' m : ℕ, if m₀ ≤ m then
      ENNReal.ofReal (Real.exp (-((m : ℝ) ^ 2)) - Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2))) else 0) =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(((k + m₀ : ℕ) : ℝ) ^ 2)) -
        Real.exp (-(((k + m₀ + 1 : ℕ) : ℝ) ^ 2))) := by
    have hind : ∀ m : ℕ, (if m₀ ≤ m then
        ENNReal.ofReal (Real.exp (-((m : ℝ) ^ 2)) - Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2))) else 0) =
        ({m : ℕ | m₀ ≤ m} : Set ℕ).indicator (fun m ↦ ENNReal.ofReal (Real.exp (-((m : ℝ) ^ 2)) -
          Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2)))) m := fun m ↦ by
      simp [Set.indicator_apply]
    simp_rw [hind]
    rw [← _root_.tsum_subtype {m : ℕ | m₀ ≤ m} (fun m ↦
      ENNReal.ofReal (Real.exp (-((m : ℝ) ^ 2)) - Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2))))]
    let e : ℕ ≃ {m : ℕ // m₀ ≤ m} :=
      { toFun := fun k ↦ ⟨k + m₀, Nat.le_add_left m₀ k⟩
        invFun := fun x ↦ x.1 - m₀
        left_inv := fun k ↦ Nat.add_sub_cancel k m₀
        right_inv := fun x ↦ Subtype.ext (Nat.sub_add_cancel x.2) }
    exact (Equiv.tsum_eq e (fun x ↦ ENNReal.ofReal (Real.exp (-((x.1 : ℝ) ^ 2)) -
      Real.exp (-(((x.1 + 1 : ℕ) : ℝ) ^ 2))))).symm
  rw [hshift, tsum_symWeibull_tail m₀, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem symWeibullFourMeasure_tail_eq (m₀ : ℕ) :
    symWeibullFourMeasure.real {x : ℝ | Real.sqrt m₀ ≤ |x|} = Real.exp (-((m₀ : ℝ) ^ 2)) :=
  symWeibullFourMeasure_tail_of_iff m₀
    (measurableSet_le measurable_const continuous_abs.measurable)
    (fun m ↦ by
      simp only [Set.mem_ofPred, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_le_sqrt_iff (Nat.cast_nonneg _)]
      exact Nat.cast_le)
    (fun m ↦ by
      simp only [Set.mem_ofPred, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_le_sqrt_iff (Nat.cast_nonneg _)]
      exact Nat.cast_le)

theorem symWeibullFourMeasure_singleton_zero :
    symWeibullFourMeasure.real ({0} : Set ℝ) = 1 - Real.exp (-1) := by
  rw [measureReal_def, symWeibullFourMeasure_def, Measure.sum_apply _ (measurableSet_singleton 0)]
  have hterm : ∀ m : ℕ,
      (ENNReal.ofReal (symWeibullAtomWeight m) •
        (Measure.dirac (Real.sqrt m) + Measure.dirac (-Real.sqrt m))) ({0} : Set ℝ) =
        if m = 0 then ENNReal.ofReal (1 - Real.exp (-1)) else 0 := fun m ↦ by
    rw [smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Measure.dirac_apply' _ (measurableSet_singleton 0)]
    rcases m with _ | m
    · have hnn : 0 ≤ (1 - Real.exp (-1)) / 2 := by
        linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
      have hsym0 : symWeibullAtomWeight 0 = (1 - Real.exp (-1)) / 2 := by
        simp [symWeibullAtomWeight]
      simp only [CharP.cast_eq_zero, Real.sqrt_zero, Set.mem_singleton_iff,
        Set.indicator_of_mem, Pi.one_apply, neg_zero, ↓reduceIte]
      rw [hsym0, show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul hnn]
      congr 1; ring
    · have hne1 : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      simp [hne1]
  have hnn2 : 0 ≤ 1 - Real.exp (-1) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  simp_rw [hterm, tsum_ite_eq]
  exact ENNReal.toReal_ofReal hnn2

theorem symWeibullFourMeasure_abs_tail_le {r : ℝ} (hr : 0 ≤ r) :
    symWeibullFourMeasure.real {x : ℝ | r ≤ |x|} ≤
      2 * Real.exp (-(r ^ (4 : ℝ) / (1 : ℝ) ^ (4 : ℝ))) := by
  let m₀ : ℕ := Nat.ceil (r ^ 2)
  have hm₀_iff : ∀ m : ℕ, r ≤ Real.sqrt m ↔ m₀ ≤ m := fun m ↦ by
    constructor
    · intro h
      have hsq : r ^ 2 ≤ (m : ℝ) := by
        calc r ^ 2 = r * r := sq r
          _ ≤ Real.sqrt m * Real.sqrt m := mul_self_le_mul_self hr h
          _ = m := Real.mul_self_sqrt (Nat.cast_nonneg m)
      exact Nat.ceil_le.mpr hsq
    · intro h
      have hsq : r ^ 2 ≤ (m : ℝ) := (Nat.le_ceil (r ^ 2)).trans (by exact_mod_cast h)
      exact (Real.sqrt_sq hr).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have heq : symWeibullFourMeasure.real {x : ℝ | r ≤ |x|} = Real.exp (-((m₀ : ℝ) ^ 2)) :=
    symWeibullFourMeasure_tail_of_iff m₀
      (measurableSet_le measurable_const continuous_abs.measurable)
      (fun m ↦ by
        simp only [Set.mem_ofPred, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hm₀_iff m)
      (fun m ↦ by
        simp only [Set.mem_ofPred, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hm₀_iff m)
  rw [heq]
  have hm₀_sq : r ^ (4 : ℝ) ≤ (m₀ : ℝ) ^ 2 := by
    have hr4 : r ^ (4 : ℝ) = (r ^ 2) ^ 2 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hr4]
    exact pow_le_pow_left₀ (sq_nonneg r) (Nat.le_ceil (r ^ 2)) 2
  have hexp : Real.exp (-((m₀ : ℝ) ^ 2)) ≤ Real.exp (-(r ^ (4 : ℝ) / (1 : ℝ) ^ (4 : ℝ))) := by
    rw [Real.one_rpow, div_one]
    exact Real.exp_le_exp.mpr (neg_le_neg hm₀_sq)
  linarith [Real.exp_pos (-(r ^ (4 : ℝ) / (1 : ℝ) ^ (4 : ℝ)))]

/-- Product of $n$ i.i.d. symmetric discrete Weibull-4 residuals. -/
def symWeibullProdMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ symWeibullFourMeasure

lemma symWeibullProdMeasure_def (n : ℕ) :
    symWeibullProdMeasure n = Measure.pi fun _ : Fin n ↦ symWeibullFourMeasure := by rfl

instance isProbabilityMeasure_symWeibullProdMeasure (n : ℕ) :
    IsProbabilityMeasure (symWeibullProdMeasure n) := by
  rw [symWeibullProdMeasure_def]
  infer_instance

private lemma symWeibullFourMeasure_map_neg :
    symWeibullFourMeasure.map (fun x : ℝ ↦ -x) = symWeibullFourMeasure := by
  ext s hs
  rw [Measure.map_apply continuous_neg.measurable hs, symWeibullFourMeasure_def,
    Measure.sum_apply _ (continuous_neg.measurable hs), Measure.sum_apply _ hs]
  refine tsum_congr fun m ↦ ?_
  simp only [smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply' _ (continuous_neg.measurable hs), Measure.dirac_apply' _ hs]
  by_cases hp : Real.sqrt m ∈ s <;> by_cases hn : -Real.sqrt m ∈ s <;>
    simp [hp, hn, add_comm]

theorem memOrliczPsi_id_symWeibullFourMeasure :
    MemOrliczPsi 4 (id : ℝ → ℝ) symWeibullFourMeasure :=
  ProbabilityTheory.memOrliczPsi_of_subWeibull_tail (α := 4) (C := 2) (A := 0) (B := 1)
    (by norm_num) (by norm_num) le_rfl one_pos aestronglyMeasurable_id fun t ht ↦ by
      have heq : (-(t / 1) ^ (4 : ℝ)) = -(t ^ (4 : ℝ) / 1 ^ (4 : ℝ)) := by norm_num
      simpa [heq] using symWeibullFourMeasure_abs_tail_le ht

theorem integrable_id_symWeibullFourMeasure :
    Integrable (id : ℝ → ℝ) symWeibullFourMeasure :=
  memOrliczPsi_id_symWeibullFourMeasure.integrable (by norm_num) aestronglyMeasurable_id

theorem integral_id_symWeibullFourMeasure :
    ∫ x : ℝ, x ∂symWeibullFourMeasure = 0 := by
  have h1 : ∫ x : ℝ, x ∂symWeibullFourMeasure =
      ∫ x : ℝ, -x ∂symWeibullFourMeasure := by
    calc ∫ x : ℝ, x ∂symWeibullFourMeasure
        = ∫ x : ℝ, x ∂(symWeibullFourMeasure.map (fun y : ℝ ↦ -y)) := by
          rw [symWeibullFourMeasure_map_neg]
      _ = ∫ x : ℝ, -x ∂symWeibullFourMeasure :=
          integral_map continuous_neg.aemeasurable aestronglyMeasurable_id
  rw [integral_neg] at h1
  linarith

theorem alphaSubExpNoiseAssumption_symWeibullFour (n : ℕ) :
    AlphaSubExpNoiseAssumption (symWeibullProdMeasure n) n (fun i ω ↦ ω i)
      symWeibullFourMeasure (Real.sqrt (variance id symWeibullFourMeasure)) 4 1 := by
  have hmem := memOrliczPsi_id_symWeibullFourMeasure
  have hint := integrable_id_symWeibullFourMeasure
  have hmem2 : MemLp (id : ℝ → ℝ) 2 symWeibullFourMeasure :=
    hmem.memLp (by norm_num) aestronglyMeasurable_id 2
  refine
    { isProb_F := inferInstance
      indep := ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
      hasLaw := fun i ↦
        ⟨(measurable_pi_apply i).aemeasurable,
          (MeasureTheory.measurePreserving_eval
            (fun _ : Fin n ↦ symWeibullFourMeasure) i).map_eq⟩
      integrable_F := hint
      memLp_two_F := hmem2
      mean_zero := integral_id_symWeibullFourMeasure
      sigma_nonneg := Real.sqrt_nonneg _
      variance_eq := (Real.sq_sqrt (variance_nonneg id symWeibullFourMeasure)).symm
      two_lt_alpha := by norm_num
      zero_lt_K := zero_lt_one
      subExp_tail := fun i t ht ↦ ?_
      memOrliczPsi := fun i ↦ ?_ }
  · have hmap : (symWeibullProdMeasure n).map (fun ω : Fin n → ℝ ↦ ω i) =
        symWeibullFourMeasure :=
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin n ↦ symWeibullFourMeasure) i).map_eq
    have hpre : (symWeibullProdMeasure n).real {ω | t ≤ |ω i|} =
        symWeibullFourMeasure.real {x : ℝ | t ≤ |x|} := by
      rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply (measurable_pi_apply i)
        (measurableSet_le measurable_const continuous_abs.measurable)]
      rfl
    rw [hpre]
    exact symWeibullFourMeasure_abs_tail_le ht
  · rw [memOrliczPsi_iff, symWeibullProdMeasure_def, eOrliczPsiNorm_eval_pi]
    exact memOrliczPsi_iff.mp hmem

end Papers.arxiv_2112_13932
