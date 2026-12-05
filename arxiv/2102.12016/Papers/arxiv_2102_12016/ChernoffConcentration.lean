module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2102_12016.IterationSets
public import Papers.arxiv_2102_12016.RSDFOGNTrajectories
import PaperLib.Probability.Concentration.SequentialChernoff

/-! # Repaired Sequential Chernoff Bound (``, `dfbgn.tex` L716–781) -/

open MeasureTheory
open scoped BigOperators
namespace Papers.arxiv_2102_12016

/-- **Chung–Lu exponential tilt inequality (`dfbgn.tex` line 733)**. -/
public theorem chung_lu_exp_ineq {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) :
    p * x + Real.log (1 - p + p * Real.exp (-x)) ≤ p * x ^ 2 / 2 := by
  have hpos : 0 < 1 - p + p * Real.exp (-x) := by
    rcases eq_or_lt_of_le hp1 with rfl | hp
    · simpa using Real.exp_pos (-x)
    · linarith [sub_pos.mpr hp, mul_nonneg hp0 (Real.exp_pos (-x)).le]
  linarith [(Real.log_le_iff_le_exp hpos).mpr
    (ProbabilityTheory.one_sub_add_mul_exp_neg_le_exp hp0 hx)]

section SequentialMGF
variable {Ω : Type*}
@[expose] public section
/-- Prefix-history event where steps `i < k` match `c i` and `cm k ω = false`. -/
def resamplePrefixAtom (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop) (k : ℕ) (c : Fin k → Bool × Bool) :
    Set Ω := {ω | ∀ i : Fin k,
      (!(cm i.1 ω), @decide (al i.1 ω) (Classical.propDecidable _)) = c i} ∩ {ω | cm k ω = false}
theorem resamplePrefixAtom_def (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop) (k : ℕ)
    (c : Fin k → Bool × Bool) : resamplePrefixAtom cm al k c = ({ω | ∀ i : Fin k,
      (!(cm i.1 ω), @decide (al i.1 ω) (Classical.propDecidable _)) = c i} ∩
      {ω | cm k ω = false}) := rfl
@[simp, grind =] theorem mem_resamplePrefixAtom_iff (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop) (k : ℕ)
    (c : Fin k → Bool × Bool) (ω : Ω) : ω ∈ resamplePrefixAtom cm al k c ↔
      (∀ i : Fin k, (!(cm i.1 ω), @decide (al i.1 ω) (Classical.propDecidable _)) = c i) ∧
        cm k ω = false := Iff.rfl
/-- Single-step exponential tilt factor for resampling indicator `cm` and predicate `al`. -/
noncomputable def mgfStepFactor (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop) (q t : ℝ) (j : ℕ) (ω : Ω) :
    ℝ := if cm j ω = false then
    Real.exp (t * (q - @ite ℝ (al j ω) (Classical.propDecidable _) 1 0) - t ^ 2 * q / 2) else 1
theorem mgfStepFactor_def (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop) (q t : ℝ) (j : ℕ) (ω : Ω) :
    mgfStepFactor cm al q t j ω = if cm j ω = false then Real.exp
      (t * (q - @ite ℝ (al j ω) (Classical.propDecidable _) 1 0) - t ^ 2 * q / 2) else 1 := rfl
theorem mgfStepFactor_nonneg (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop) (q t : ℝ) (j : ℕ) (ω : Ω) :
    0 ≤ mgfStepFactor cm al q t j ω := by rw [mgfStepFactor_def]; split_ifs <;> positivity
/-- Resampling iteration indices `{k ≤ K | cm k ω = false}`. -/
def resampleIndices (cm : ℕ → Ω → Bool) (K : ℕ) (ω : Ω) : Finset ℕ :=
  (Finset.range (K + 1)).filter (fun k ↦ cm k ω = false)
theorem resampleIndices_def (cm : ℕ → Ω → Bool) (K : ℕ) (ω : Ω) :
    resampleIndices cm K ω = (Finset.range (K + 1)).filter (fun k ↦ cm k ω = false) := rfl
@[simp, grind =] theorem mem_resampleIndices_iff (cm : ℕ → Ω → Bool) (K : ℕ) (ω : Ω) (k : ℕ) :
    k ∈ resampleIndices cm K ω ↔ k ≤ K ∧ cm k ω = false := by simp [resampleIndices_def]
/-- Well-aligned resampling iteration indices `{k ≤ K | cm k ω = false ∧ al k ω}`. -/
noncomputable def alignedResampleIndices (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop) (K : ℕ) (ω : Ω) :
    Finset ℕ := resampleIndices cm K ω ∩
    @Finset.filter ℕ (fun k ↦ al k ω) (Classical.decPred _) (Finset.range (K + 1))
theorem alignedResampleIndices_def (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop) (K : ℕ) (ω : Ω) :
    alignedResampleIndices cm al K ω = resampleIndices cm K ω ∩
      @Finset.filter ℕ (fun k ↦ al k ω) (Classical.decPred _) (Finset.range (K + 1)) := rfl
@[simp, grind =] theorem mem_alignedResampleIndices_iff (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop)
    (K : ℕ) (ω : Ω) (k : ℕ) : k ∈ alignedResampleIndices cm al K ω ↔
      k ≤ K ∧ cm k ω = false ∧ al k ω := by
  simp only [alignedResampleIndices_def, Finset.mem_inter, mem_resampleIndices_iff,
    Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]; tauto
end
private def prefixBlock (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop) (m : ℕ) (c : Fin m → Bool × Bool) :
    Set Ω := {ω | ∀ i : Fin m, (!(cm i.1 ω), @decide (al i.1 ω) (Classical.propDecidable _)) = c i}
private lemma measurableSet_prefixBlock [MeasurableSpace Ω] {cm : ℕ → Ω → Bool} {al : ℕ → Ω → Prop}
    {K : ℕ} (hcm : ∀ k ≤ K, MeasurableSet {ω | cm k ω = false})
    (hal : ∀ k ≤ K, MeasurableSet {ω | al k ω}) {m : ℕ} (hm : m ≤ K + 1) (c : Fin m → Bool × Bool) :
    MeasurableSet (prefixBlock cm al m c) := by
  rw [show prefixBlock cm al m c = ⋂ i : Fin m,
      ((if (c i).1 then {ω | cm i.1 ω = false} else {ω | cm i.1 ω = false}ᶜ) ∩
        (if (c i).2 then {ω | al i.1 ω} else {ω | al i.1 ω}ᶜ)) by
    ext ω; simp only [prefixBlock, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Prod.ext_iff]
    refine forall_congr' fun i ↦ ?_; cases (c i).1 <;> cases (c i).2 <;> simp [Bool.not_eq_false]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.inter
    (by split_ifs <;> [exact hcm i.1 (by omega); exact (hcm i.1 (by omega)).compl])
    (by split_ifs <;> [exact hal i.1 (by omega); exact (hal i.1 (by omega)).compl])
private lemma measurable_mgfStepFactor [MeasurableSpace Ω] {cm : ℕ → Ω → Bool} {al : ℕ → Ω → Prop}
    {K : ℕ} (hcm : ∀ k ≤ K, MeasurableSet {ω | cm k ω = false})
    (hal : ∀ k ≤ K, MeasurableSet {ω | al k ω}) (q t : ℝ) {j : ℕ} (hj : j ≤ K) :
    Measurable (mgfStepFactor cm al q t j) := by
  rw [show mgfStepFactor cm al q t j = {ω | cm j ω = false}.indicator (fun ω ↦ Real.exp
        (t * (q - {ω' : Ω | al j ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) - t ^ 2 * q / 2)) +
      {ω | cm j ω = false}ᶜ.indicator (fun _ ↦ (1 : ℝ)) by
    ext ω; rw [Pi.add_apply, mgfStepFactor_def]
    by_cases h1 : cm j ω = false <;> by_cases h2 : al j ω <;> simp [Set.indicator, h1, h2]]
  exact ((Real.measurable_exp.comp (((measurable_const.sub (measurable_const.indicator
    (hal j hj))).const_mul t).sub measurable_const)).indicator (hcm j hj)).add
    (measurable_const.indicator (hcm j hj).compl)
private noncomputable def stepBound (q t : ℝ) : ℝ :=
  max 1 (max (Real.exp (t * (q - 1) - t ^ 2 * q / 2)) (Real.exp (t * q - t ^ 2 * q / 2)))
private lemma mgfStepFactor_le_stepBound (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop) (q t : ℝ) (j : ℕ)
    (ω : Ω) : mgfStepFactor cm al q t j ω ≤ stepBound q t := by
  rw [mgfStepFactor_def]; dsimp [stepBound]
  split_ifs <;> [exact le_max_of_le_right (le_max_left _ _);
    simp [le_max_of_le_right (le_max_right _ _)]; exact le_max_left _ _]
private noncomputable def atomFactor (q t : ℝ) (b : Bool × Bool) : ℝ :=
  if b.1 then Real.exp (t * (q - if b.2 then 1 else 0) - t ^ 2 * q / 2) else 1
private lemma prod_mgfStepFactor_eq_on_prefixBlock (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop) (q t : ℝ)
    {m : ℕ} {c : Fin m → Bool × Bool} {ω : Ω} (hω : ω ∈ prefixBlock cm al m c) :
    ∏ j ∈ Finset.range m, mgfStepFactor cm al q t j ω = ∏ j : Fin m, atomFactor q t (c j) := by
  rw [← Fin.prod_univ_eq_prod_range fun j ↦ mgfStepFactor cm al q t j ω]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [mgfStepFactor_def, atomFactor, ← congrArg Prod.fst (hω j), ← congrArg Prod.snd (hω j)]
  by_cases hcm : cm j.1 ω = false <;> by_cases hal : al j.1 ω <;> simp_all
private lemma setIntegral_mgfStepFactor_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {cm : ℕ → Ω → Bool} {al : ℕ → Ω → Prop} {K : ℕ}
    (hcm : ∀ k ≤ K, MeasurableSet {ω | cm k ω = false})
    (hal : ∀ k ≤ K, MeasurableSet {ω | al k ω}) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) {m : ℕ}
    (hm : m ≤ K) (c : Fin m → Bool × Bool) (hdrift : q * P.real (resamplePrefixAtom cm al m c) ≤
      P.real (resamplePrefixAtom cm al m c ∩ {ω | al m ω})) :
    ∫ ω in prefixBlock cm al m c, mgfStepFactor cm al q t m ω ∂P ≤
      P.real (prefixBlock cm al m c) := by
  let B := prefixBlock cm al m c; let S := {ω : Ω | cm m ω = false}; let A := {ω : Ω | al m ω}
  have hS := hcm m hm; have hA := hal m hm
  have hB := measurableSet_prefixBlock hcm hal (by omega) c
  have hf_int : Integrable (mgfStepFactor cm al q t m) P := Integrable.of_bound
    (measurable_mgfStepFactor hcm hal q t hm).aestronglyMeasurable (stepBound q t)
    (Filter.Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg
      (mgfStepFactor_nonneg cm al q t m ω)).trans_le (mgfStepFactor_le_stepBound cm al q t m ω))
  let c0 := Real.exp (t * q - t ^ 2 * q / 2); let c1 := Real.exp (t * (q - 1) - t ^ 2 * q / 2)
  have hinner : ∫ ω in B ∩ S, mgfStepFactor cm al q t m ω ∂P ≤ P.real (B ∩ S) := by
    rw [← integral_inter_add_sdiff hA hf_int.integrableOn, setIntegral_congr_fun (g := fun _ ↦ c1)
        ((hB.inter hS).inter hA) (fun _ hω ↦ by
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω; simp [mgfStepFactor_def, hω, c1]),
      setIntegral_congr_fun (g := fun _ ↦ c0) ((hB.inter hS).diff hA) (fun _ hω ↦ by
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq] at hω
        simp [mgfStepFactor_def, hω.1.2, hω.2, c0]),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm _ c1, mul_comm _ c0,
      show c1 = c0 * Real.exp (-t) by dsimp [c1, c0]; rw [← Real.exp_add]; congr 1; ring,
      show P.real ((B ∩ S) \ A) = P.real (B ∩ S) - P.real ((B ∩ S) ∩ A) by
        linarith [measureReal_inter_add_sdiff (μ := P) (s := B ∩ S) hA]]
    have := mul_le_mul_of_nonneg_left (show q * P.real (B ∩ S) ≤ P.real ((B ∩ S) ∩ A) from hdrift)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
    calc c0 * Real.exp (-t) * P.real ((B ∩ S) ∩ A) + c0 * (P.real (B ∩ S) - P.real ((B ∩ S) ∩ A))
        = c0 * (P.real (B ∩ S) - (1 - Real.exp (-t)) * P.real ((B ∩ S) ∩ A)) := by ring
      _ ≤ c0 * (Real.exp (-q * t + q * t ^ 2 / 2) * P.real (B ∩ S)) := mul_le_mul_of_nonneg_left
          ((by linarith : P.real (B ∩ S) - (1 - Real.exp (-t)) * P.real ((B ∩ S) ∩ A) ≤
            (1 - q + q * Real.exp (-t)) * P.real (B ∩ S)).trans (mul_le_mul_of_nonneg_right
            (ProbabilityTheory.one_sub_add_mul_exp_neg_le_exp hq ht) measureReal_nonneg))
          (Real.exp_pos _).le
      _ = P.real (B ∩ S) := by rw [← mul_assoc, show c0 * Real.exp (-q * t + q * t ^ 2 / 2) = 1 by
          dsimp [c0]; rw [← Real.exp_add]; convert Real.exp_zero using 2; ring, one_mul]
  rw [← integral_inter_add_sdiff hS hf_int.integrableOn,
    setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) (hB.diff hS) fun _ hω ↦ by
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hω; simp [mgfStepFactor_def, hω.2],
    setIntegral_const, smul_eq_mul, mul_one]
  linarith [measureReal_inter_add_sdiff (μ := P) (s := B) hS]
private lemma prod_mgfStepFactor_eq_exp (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop) (q t : ℝ) (K : ℕ)
    (ω : Ω) : ∏ j ∈ Finset.range (K + 1), mgfStepFactor cm al q t j ω =
      Real.exp ((t * q - t ^ 2 * q / 2) * ((resampleIndices cm K ω).card : ℝ) -
        t * ((alignedResampleIndices cm al K ω).card : ℝ)) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (K + 1)) (fun j ↦ cm j ω = false),
    Finset.prod_eq_one (s := (Finset.range (K + 1)).filter (fun j ↦ ¬ cm j ω = false))
      fun j hj ↦ by rw [Finset.mem_filter] at hj; simp [mgfStepFactor_def, hj.2],
    mul_one, ← resampleIndices_def, Finset.prod_congr
      (g := fun j ↦ Real.exp (t * (q - if al j ω then 1 else 0) - t ^ 2 * q / 2)) rfl
      (fun j hj ↦ by rw [mem_resampleIndices_iff] at hj; simp [mgfStepFactor_def, hj.2]),
    ← Real.exp_sum]; congr 1
  have hcard : ∑ j ∈ resampleIndices cm K ω, (if al j ω then (1 : ℝ) else 0) =
      ((alignedResampleIndices cm al K ω).card : ℝ) := by
    rw [show alignedResampleIndices cm al K ω = (resampleIndices cm K ω).filter (fun j ↦ al j ω) by
      ext j; simp only [Finset.mem_filter, mem_resampleIndices_iff, mem_alignedResampleIndices_iff]
      tauto, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> norm_num
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard]; ring
public section
/-- Integrability of `∏ j ∈ Finset.range m, mgfStepFactor cm al q t j`. -/
theorem integrable_prod_mgfStepFactor [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {cm : ℕ → Ω → Bool} {al : ℕ → Ω → Prop} {K : ℕ}
    (hcm_meas : ∀ k ≤ K, MeasurableSet {ω | cm k ω = false})
    (hal_meas : ∀ k ≤ K, MeasurableSet {ω | al k ω}) (q t : ℝ) {m : ℕ} (hm : m ≤ K + 1) :
    Integrable (fun ω ↦ ∏ j ∈ Finset.range m, mgfStepFactor cm al q t j ω) P :=
  Integrable.of_bound (Finset.measurable_prod _ fun j hj ↦ measurable_mgfStepFactor
    hcm_meas hal_meas q t (by rw [Finset.mem_range] at hj; omega)).aestronglyMeasurable
    (stepBound q t ^ m) (Filter.Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg
      (Finset.prod_nonneg fun _ _ ↦ mgfStepFactor_nonneg cm al q t _ ω)).trans_le
      ((Finset.prod_le_prod₀ (fun j _ ↦ mgfStepFactor_nonneg cm al q t j ω)
        (fun j _ ↦ mgfStepFactor_le_stepBound cm al q t j ω)).trans_eq
        (by rw [Finset.prod_const, Finset.card_range])))
/-- **Prefix-atom sequential supermartingale MGF bound** (`∫ ∏_{j < m} mgfStepFactor ≤ 1`). -/
theorem integral_prod_mgfStepFactor_le_one [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {cm : ℕ → Ω → Bool} {al : ℕ → Ω → Prop} {K : ℕ}
    (hcm_meas : ∀ k ≤ K, MeasurableSet {ω | cm k ω = false})
    (hal_meas : ∀ k ≤ K, MeasurableSet {ω | al k ω}) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hdrift : ∀ k ≤ K, ∀ c : Fin k → Bool × Bool, q * P.real (resamplePrefixAtom cm al k c) ≤
      P.real (resamplePrefixAtom cm al k c ∩ {ω | al k ω})) {m : ℕ} (hm : m ≤ K + 1) :
    ∫ ω, (∏ j ∈ Finset.range m, mgfStepFactor cm al q t j ω) ∂P ≤ 1 := by
  induction m with
  | zero => simp [probReal_univ]
  | succ m ih =>
    have hmK : m ≤ K := Nat.succ_le_succ_iff.mp hm
    have hB_meas := measurableSet_prefixBlock hcm_meas hal_meas (Nat.le_succ_of_le hmK)
    have hsplit (g : Ω → ℝ) (hg : Integrable g P) :
        ∫ ω, g ω ∂P = ∑ c : Fin m → Bool × Bool, ∫ ω in prefixBlock cm al m c, g ω ∂P := by
      rw [← setIntegral_univ, show (Set.univ : Set Ω) = ⋃ c, prefixBlock cm al m c by
        ext ω; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
        exact ⟨fun i ↦ (!(cm i.1 ω), @decide (al i.1 ω) (Classical.propDecidable _)), fun _ ↦ rfl⟩]
      exact integral_iUnion_fintype hB_meas (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne (funext fun i ↦ (h₁ i).symm.trans (h₂ i))) fun _ ↦ hg.integrableOn
    rw [hsplit _ (integrable_prod_mgfStepFactor (P := P) hcm_meas hal_meas q t hm)]
    refine (Finset.sum_le_sum fun c _ ↦ ?_).trans (hsplit _ (integrable_prod_mgfStepFactor
      (P := P) hcm_meas hal_meas q t (Nat.le_succ_of_le hmK)) ▸ ih (Nat.le_succ_of_le hmK))
    rw [setIntegral_congr_fun (hB_meas c) (fun ω hω ↦ by
          rw [Finset.prod_range_succ, prod_mgfStepFactor_eq_on_prefixBlock cm al q t hω]),
        integral_const_mul, setIntegral_congr_fun (hB_meas c) fun ω hω ↦
          prod_mgfStepFactor_eq_on_prefixBlock cm al q t hω,
        setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (setIntegral_mgfStepFactor_le hcm_meas hal_meas hq ht hmK c (hdrift m hmK c))
      (Finset.prod_nonneg fun _ _ ↦ by dsimp [atomFactor]; split_ifs <;> positivity)
/-- **General prefix-atom lower-tail resample Chernoff bound** given `kMin ≤ #(K₁)`. -/
theorem measureReal_alignedResampleIndices_le_of_lowerBound [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {cm : ℕ → Ω → Bool} {al : ℕ → Ω → Prop} {K : ℕ} {δ δ_S kMin : ℝ}
    (hδ₀ : 0 ≤ δ) (hδS₁ : δ_S < 1) (hcm_meas : ∀ k ≤ K, MeasurableSet {ω | cm k ω = false})
    (hal_meas : ∀ k ≤ K, MeasurableSet {ω | al k ω})
    (hdrift : ∀ k ≤ K, ∀ c : Fin k → Bool × Bool,
      (1 - δ_S) * P.real (resamplePrefixAtom cm al k c) ≤
        P.real (resamplePrefixAtom cm al k c ∩ {ω | al k ω})) :
    P.real {ω | ((alignedResampleIndices cm al K ω).card : ℝ) ≤
        (1 - δ) * (1 - δ_S) * ((resampleIndices cm K ω).card : ℝ) ∧
        kMin ≤ ((resampleIndices cm K ω).card : ℝ)} ≤
      Real.exp (-δ ^ 2 * (1 - δ_S) * kMin / 2) := by
  let q : ℝ := 1 - δ_S; have hq : 0 ≤ q := sub_nonneg.mpr hδS₁.le
  let c : ℝ := Real.exp (δ ^ 2 * q * kMin / 2); have hc_pos : 0 < c := Real.exp_pos _
  have hsub : {ω | ((alignedResampleIndices cm al K ω).card : ℝ) ≤
        (1 - δ) * q * ((resampleIndices cm K ω).card : ℝ) ∧
        kMin ≤ ((resampleIndices cm K ω).card : ℝ)} ⊆
      {ω | c ≤ ∏ j ∈ Finset.range (K + 1), mgfStepFactor cm al q δ j ω} := fun ω ⟨hA, hK⟩ ↦ by
    rw [Set.mem_ofPred_eq, prod_mgfStepFactor_eq_exp]; refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hA hδ₀
    have := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ δ ^ 2 * q / 2); linarith
  have hle := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le).trans
    ((mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω ↦
      Finset.prod_nonneg fun j _ ↦ mgfStepFactor_nonneg cm al q δ j ω)
      (integrable_prod_mgfStepFactor (P := P) hcm_meas hal_meas q δ le_rfl) c).trans
      (integral_prod_mgfStepFactor_le_one hcm_meas hal_meas hq hδ₀ hdrift le_rfl))
  rw [show -δ ^ 2 * (1 - δ_S) * kMin / 2 = -(δ ^ 2 * q * kMin / 2) by dsimp [q]; ring,
    Real.exp_neg, ← one_div]; exact (le_div_iff₀ hc_pos).mpr (by linarith)
/-- If `cm 0 = false` and `cm = true` is non-consecutive, `K + 1 ≤ 2 * #{k ≤ K | cm k = false}`. -/
theorem card_range_le_two_mul_resampleIndices (cm : ℕ → Bool) (h0 : cm 0 = false)
    (hno_consec : ∀ k, cm k = true → cm (k + 1) = false) (K : ℕ) :
    K + 1 ≤ 2 * ((Finset.range (K + 1)).filter (fun k ↦ cm k = false)).card := by
  let K₁ := (Finset.range (K + 1)).filter (fun k ↦ cm k = false)
  let K₁c := (Finset.range (K + 1)).filter (fun k ↦ ¬ cm k = false)
  have hsum : K₁.card + K₁c.card = K + 1 := by
    simpa [K₁, K₁c] using Finset.card_filter_add_card_filter_not (s := Finset.range (K + 1))
      (fun k ↦ cm k = false)
  have hinj : K₁c.card ≤ K₁.card := Finset.card_le_card_of_injOn (fun k ↦ k - 1)
    (fun k hk ↦ by
      simp only [K₁c, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hz ↦ hk.2 (hz ▸ h0)
      have hp : cm (k - 1) = false := by
        by_contra hne; have hf := hno_consec (k - 1) (Bool.eq_true_of_not_eq_false hne)
        rw [Nat.sub_add_cancel hk1] at hf; exact hk.2 hf
      simp only [K₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hp⟩)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      simp only [K₁c, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      have : k₁ ≠ 0 := fun hz ↦ hk₁.2 (hz ▸ h0); have : k₂ ≠ 0 := fun hz ↦ hk₂.2 (hz ▸ h0)
      dsimp only at heq; omega)
  change K + 1 ≤ 2 * K₁.card; omega
/-- **General prefix-atom resample Chernoff bound** (`P(#A₁ ≤ (1-δ)(1-δ_S)#K₁) ≤ exp(...)`). -/
theorem measureReal_alignedResampleIndices_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {cm : ℕ → Ω → Bool} {al : ℕ → Ω → Prop} {K : ℕ} {δ δ_S : ℝ}
    (hδ₀ : 0 ≤ δ) (hδS₁ : δ_S < 1) (h0 : ∀ ω, cm 0 ω = false)
    (hno_consec : ∀ ω k, cm k ω = true → cm (k + 1) ω = false)
    (hcm_meas : ∀ k ≤ K, MeasurableSet {ω | cm k ω = false})
    (hal_meas : ∀ k ≤ K, MeasurableSet {ω | al k ω})
    (hdrift : ∀ k ≤ K, ∀ c : Fin k → Bool × Bool,
      (1 - δ_S) * P.real (resamplePrefixAtom cm al k c) ≤
        P.real (resamplePrefixAtom cm al k c ∩ {ω | al k ω})) :
    P.real {ω | ((alignedResampleIndices cm al K ω).card : ℝ) ≤
        (1 - δ) * (1 - δ_S) * ((resampleIndices cm K ω).card : ℝ)} ≤
      Real.exp (-δ ^ 2 * (1 - δ_S) * ((K + 1 : ℕ) : ℝ) / 4) := by
  have hsub : {ω | ((alignedResampleIndices cm al K ω).card : ℝ) ≤
        (1 - δ) * (1 - δ_S) * ((resampleIndices cm K ω).card : ℝ)} ⊆
      {ω | ((alignedResampleIndices cm al K ω).card : ℝ) ≤
        (1 - δ) * (1 - δ_S) * ((resampleIndices cm K ω).card : ℝ) ∧
        ((K + 1 : ℕ) : ℝ) / 2 ≤ ((resampleIndices cm K ω).card : ℝ)} := fun ω hω ↦ ⟨hω, by
    have : ((K + 1 : ℕ) : ℝ) ≤ 2 * ((resampleIndices cm K ω).card : ℝ) := by
      exact_mod_cast (resampleIndices_def cm K ω ▸
        card_range_le_two_mul_resampleIndices (fun k ↦ cm k ω) (h0 ω) (hno_consec ω) K)
    linarith⟩
  exact (measureReal_mono hsub).trans ((measureReal_alignedResampleIndices_le_of_lowerBound
    (kMin := ((K + 1 : ℕ) : ℝ) / 2) hδ₀ hδS₁ hcm_meas hal_meas hdrift).trans_eq (by congr 1; ring))
end
end SequentialMGF

section TrajectoryChernoff
variable {n p : ℕ} {P : RSDFOParams}
private def stepCheckModelFalse (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ) (cert : Prop)
    (st : RSDFOState n p) : Prop :=
  @ite Prop (IsCriticalityCondition P st.mHat st.Δ cert) (Classical.propDecidable _) cert
    (@ite Prop (‖st.sHat‖ < P.βF * st.Δ) (Classical.propDecidable _) cert
      (P.η₂ ≤ rsdfoRatio f st.Q st.x st.mHat st.sHat ∨ cert))
private lemma IsCertifiedRSDFOStep.checkModel_succ_false_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {cert : Prop} {st stNext : RSDFOState n p} (hstep : IsCertifiedRSDFOStep P f cert st stNext) :
    stNext.checkModel = false ↔ stepCheckModelFalse P f cert st := by
  classical rcases hstep with ⟨_, _, _, _, _, _, hcrit, hsaf, hrat⟩
  rw [← Bool.not_eq_true]; dsimp only [stepCheckModelFalse]
  by_cases hC : IsCriticalityCondition P st.mHat st.Δ cert
  · rw [ite_eq_left hC, (hcrit hC).2.2, not_not]
  · rw [ite_eq_right hC]
    by_cases hF : ‖st.sHat‖ < P.βF * st.Δ
    · rw [ite_eq_left hF, (hsaf hC hF).2.2, not_not]
    · rw [ite_eq_right hF, (hrat hC (not_lt.mp hF)).2.2.2.2.2, not_and_or, not_lt, not_not]
private lemma IsCertifiedRSDFOStep.checkModel_succ_conseq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {cert : Prop} {st stNext : RSDFOState n p} (hstep : IsCertifiedRSDFOStep P f cert st stNext)
    (hc : stNext.checkModel = true) :
    st.checkModel = false ∧ stNext.x = st.x ∧ stNext.Q = st.Q := by
  classical rcases hstep with ⟨_, _, _, _, hcm_prev, hQ_eq, hcrit, hsaf, hrat⟩
  have hnc_x : ¬ cert ∧ stNext.x = st.x := by
    by_cases hC : IsCriticalityCondition P st.mHat st.Δ cert
    · exact ⟨(hcrit hC).2.2.mp hc, (hcrit hC).1⟩
    · by_cases hF : ‖st.sHat‖ < P.βF * st.Δ
      · exact ⟨(hsaf hC hF).2.2.mp hc, (hsaf hC hF).1⟩
      · have hr := hrat hC (not_lt.mp hF); have hcond := hr.2.2.2.2.2.mp hc
        exact ⟨hcond.2, hr.2.1 fun ha ↦ ha.elim (not_le_of_gt hcond.1) fun h ↦ hcond.2 h.2⟩
  exact ⟨by by_contra hne; exact hnc_x.1 (hcm_prev (Bool.eq_true_of_not_eq_false hne)),
    hnc_x.2, hQ_eq hc⟩
private lemma IsCertifiedRSDFOTrajectory.checkModel_no_consec {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {cert : ℕ → Prop} {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}
    (htraj : IsCertifiedRSDFOTrajectory P f cert x₀ traj) (k : ℕ)
    (hc : (traj k).checkModel = true) : (traj (k + 1)).checkModel = false := by
  by_contra hne; exact Bool.false_ne_true (((htraj.2.2.2 k).checkModel_succ_conseq
    (Bool.eq_true_of_not_eq_false hne)).1.symm.trans hc)
public section
section CertifiedLemmas
variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {cert : ℕ → Prop} {x₀ : EuclideanSpace ℝ (Fin n)}
  {traj : ℕ → RSDFOState n p} (htraj : IsCertifiedRSDFOTrajectory P f cert x₀ traj)
include htraj
/-- On any certified RSDFO trajectory, iteration `0` belongs to `resampleSet`. -/
theorem IsCertifiedRSDFOTrajectory.zero_mem_resampleSet (K : ℕ) : 0 ∈ resampleSet traj K :=
  (mem_resampleSet_iff traj K 0).mpr ⟨Nat.zero_le K, htraj.2.2.1⟩
/-- Reuse steps `k ∈ reuseSet traj K` satisfy `1 ≤ k`, `k - 1 ∈ resampleSet`, and alignment. -/
theorem IsCertifiedRSDFOTrajectory.mem_reuseSet_imp_resampleSet_pred {K k : ℕ}
    (hk : k ∈ reuseSet traj K) : 1 ≤ k ∧ k - 1 ∈ resampleSet traj K ∧ (IsWellAligned P.αQ f
      (traj k).Q (traj k).x ↔ IsWellAligned P.αQ f (traj (k - 1)).Q (traj (k - 1)).x) := by
  rw [mem_reuseSet_iff] at hk; have hk1 : 1 ≤ k :=
    Nat.pos_of_ne_zero fun hz ↦ Bool.false_ne_true (htraj.2.2.1.symm.trans (hz ▸ hk.2))
  obtain ⟨hp, hx, hQ⟩ := (htraj.2.2.2 (k - 1)).checkModel_succ_conseq
    (Nat.sub_add_cancel hk1 ▸ hk.2)
  rw [Nat.sub_add_cancel hk1] at hx hQ
  exact ⟨hk1, (mem_resampleSet_iff traj K (k - 1)).mpr ⟨by omega, hp⟩, by rw [hx, hQ]⟩
/-- On any certified RSDFO trajectory, `K + 1 ≤ 2 * (resampleSet traj K).card`. -/
theorem IsCertifiedRSDFOTrajectory.card_add_one_le_two_mul_resampleSet (K : ℕ) :
    K + 1 ≤ 2 * (resampleSet traj K).card := by
  rw [show resampleSet traj K = (Finset.range (K + 1)).filter (fun k ↦ (traj k).checkModel = false)
    by ext k; simp [mem_resampleSet_iff]]
  exact card_range_le_two_mul_resampleIndices _ htraj.2.2.1 htraj.checkModel_no_consec K
/-- On any certified RSDFO trajectory, `#(Aᶜ) ≤ 2 * #(K₁ ∩ Aᶜ)`. -/
theorem IsCertifiedRSDFOTrajectory.card_unalignedSet_le_two_mul (K : ℕ) :
    (unalignedSet P f traj K).card ≤ 2 * (resampleSet traj K ∩ unalignedSet P f traj K).card := by
  let R := resampleSet traj K; let U := unalignedSet P f traj K
  have hsum : U.card = (R ∩ U).card + (reuseSet traj K ∩ U).card := by
    rw [← Finset.card_union_of_disjoint ((disjoint_resampleSet_reuseSet traj K).mono
          Finset.inter_subset_left Finset.inter_subset_left),
      ← Finset.union_inter_distrib_right, resampleSet_union_reuseSet,
      Finset.inter_eq_right.mpr (unalignedSet_subset_range P f traj K)]
  have hinj : (reuseSet traj K ∩ U).card ≤ (R ∩ U).card := Finset.card_le_card_of_injOn
    (fun k ↦ k - 1) (fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_inter] at hk
      obtain ⟨_, hk_res, halign⟩ := htraj.mem_reuseSet_imp_resampleSet_pred hk.1
      rw [Finset.mem_coe, Finset.mem_inter, mem_unalignedSet_iff]
      exact ⟨hk_res, (mem_resampleSet_iff traj K (k - 1)).mp hk_res |>.1,
        fun h ↦ ((mem_unalignedSet_iff P f traj K k).mp hk.2).2 (halign.mpr h)⟩)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_inter] at hk₁ hk₂
      have := (htraj.mem_reuseSet_imp_resampleSet_pred hk₁.1).1
      have := (htraj.mem_reuseSet_imp_resampleSet_pred hk₂.1).1; dsimp only at heq; omega)
  change U.card ≤ 2 * (R ∩ U).card; omega
/-- Algebraic reduction from `#A ≤ ((1-α)/(1+α))(K+1)` to `#(K₁ ∩ A) ≤ (1-δ)(1-δ_S)#K₁`. -/
theorem IsCertifiedRSDFOTrajectory.card_aligned_inter_resampleSet_le_of_alignedSet_le
    {K : ℕ} {δ δ_S : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hδS₀ : 0 ≤ δ_S) (hδS₁ : δ_S < 1)
    (hcard : ((alignedSet P f traj K).card : ℝ) ≤
      ((1 - (δ + δ_S - δ * δ_S)) / (1 + (δ + δ_S - δ * δ_S))) * ((K + 1 : ℕ) : ℝ)) :
    ((resampleSet traj K ∩ alignedSet P f traj K).card : ℝ) ≤
      (1 - δ) * (1 - δ_S) * ((resampleSet traj K).card : ℝ) := by
  let α : ℝ := δ + δ_S - δ * δ_S
  let R := resampleSet traj K; let A := alignedSet P f traj K; let U := unalignedSet P f traj K
  have h1α : 1 - α = (1 - δ) * (1 - δ_S) := by dsimp [α]; ring
  have h1α_pos : 0 < 1 - α := h1α ▸ mul_pos (sub_pos.mpr hδ₁) (sub_pos.mpr hδS₁)
  have h1α_lt : 1 - α < 1 := by rw [h1α]; nlinarith [sub_pos.mpr hδS₁]
  have hA_sum : (A.card : ℝ) + (U.card : ℝ) = ((K + 1 : ℕ) : ℝ) := by
    exact_mod_cast card_alignedSet_add_unalignedSet P f traj K
  have hK1_split : ((R ∩ A).card : ℝ) + ((R ∩ U).card : ℝ) = (R.card : ℝ) := by
    exact_mod_cast (by
      rw [← Finset.card_union_of_disjoint ((disjoint_alignedSet_unalignedSet P f traj K).mono
            Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, alignedSet_union_unalignedSet,
        Finset.inter_eq_left.mpr (resampleSet_subset_range traj K)] :
      (R ∩ A).card + (R ∩ U).card = R.card)
  have ha1 : ((R ∩ A).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hac : (U.card : ℝ) ≤ 2 * ((R ∩ U).card : ℝ) := by
    exact_mod_cast htraj.card_unalignedSet_le_two_mul K
  have hmul : (A.card : ℝ) * (1 + α) ≤ (1 - α) * ((K + 1 : ℕ) : ℝ) :=
    (le_div_iff₀ (by linarith : 0 < 1 + α)).mp (hcard.trans_eq (by ring))
  have := mul_le_mul_of_nonneg_left ha1 (by linarith : 0 ≤ 2 * α)
  have := mul_le_mul_of_nonneg_left hac h1α_pos.le
  change ((R ∩ A).card : ℝ) ≤ (1 - δ) * (1 - δ_S) * (R.card : ℝ); rw [← h1α]; nlinarith
end CertifiedLemmas
/-- Measurability of `{ω | IsWellAligned αQ f (Q ω) (x ω)}` for `C¹` `f` and measurable `Q`, `x`. -/
theorem measurableSet_isWellAligned {Ω : Type*} [MeasurableSpace Ω] {αQ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous (gradient f))
    {Q : Ω → Matrix (Fin n) (Fin p) ℝ} (hQ : Measurable Q)
    {x : Ω → EuclideanSpace ℝ (Fin n)} (hx : Measurable x) :
    MeasurableSet {ω | IsWellAligned αQ f (Q ω) (x ω)} := by
  let g := fun ω ↦ gradient f (x ω); have hg : Measurable g := hf.measurable.comp hx
  have hcoord (j : Fin p) : Measurable (fun ω ↦ ((Q ω).transpose.toEuclideanLin (g ω)).ofLp j) := by
    rw [show (fun ω ↦ ((Q ω).transpose.toEuclideanLin (g ω)).ofLp j) =
        fun ω ↦ ∑ i : Fin n, Q ω i j * (g ω).ofLp i by
      ext ω; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
    exact Finset.measurable_sum _ fun i _ ↦
      hQ.eval_matrix.mul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hg)
  have hrhs : Measurable (fun ω ↦ ‖(Q ω).transpose.toEuclideanLin (g ω)‖) := by
    rw [show (fun ω ↦ ‖(Q ω).transpose.toEuclideanLin (g ω)‖) =
        fun ω ↦ Real.sqrt (∑ j : Fin p, (((Q ω).transpose.toEuclideanLin (g ω)).ofLp j) ^ 2) by
      ext ω; rw [EuclideanSpace.norm_eq]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]]
    exact (Finset.measurable_sum _ fun j _ ↦ (hcoord j).pow_const 2).sqrt
  convert measurableSet_le (hg.norm.const_mul αQ) hrhs using 1; ext ω; simp [isWellAligned_iff, g]
/-- Measurability of `{ω | IsWellAligned αQ f (Q ω) (x ω)}` under `IsSmoothObjective`. -/
theorem measurableSet_isWellAligned_of_isSmoothObjective {Ω : Type*} [MeasurableSpace Ω] {αQ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {Δmax flow Lgrad : ℝ}
    (hf : IsSmoothObjective f x₀ Δmax flow Lgrad) {Q : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hQ : Measurable Q) {x : Ω → EuclideanSpace ℝ (Fin n)} (hx : Measurable x) :
    MeasurableSet {ω | IsWellAligned αQ f (Q ω) (x ω)} :=
  measurableSet_isWellAligned hf.continuous_gradient hQ hx
end
private lemma chernoff_add_of_sharp {Ω : Type*} [MeasurableSpace Ω] {Pμ : Measure Ω}
    [IsProbabilityMeasure Pμ] {K : ℕ} {δ δ_S : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hδS₀ : 0 ≤ δ_S)
    (hδS₁ : δ_S < 1) (fc : Ω → ℝ) (h : let α := δ + δ_S - δ * δ_S
      Pμ.real {ω | fc ω ≤ ((1 - α) / (1 + α)) * ((K + 1 : ℕ) : ℝ)} ≤
        Real.exp (-δ ^ 2 * (1 - δ_S) * ((K + 1 : ℕ) : ℝ) / 4)) :
    let α := δ + δ_S - δ * δ_S
    Pμ.real {ω | fc ω + (1 - α) / (1 + α) ≤ ((1 - α) / (1 + α)) * ((K + 1 : ℕ) : ℝ)} ≤
      Real.exp (-δ ^ 2 * (1 - δ_S) * (K : ℝ) / 4) := by
  intro α; have h1α_eq : 1 - α = (1 - δ) * (1 - δ_S) := by dsimp [α]; ring
  have h1α : 0 ≤ 1 - α := h1α_eq ▸ mul_nonneg (sub_nonneg.mpr hδ₁.le) (sub_nonneg.mpr hδS₁.le)
  have h1pα : 0 ≤ 1 + α := by have : 1 - α < 1 := by rw [h1α_eq]; nlinarith [sub_pos.mpr hδS₁]
                              linarith
  have hsub : {ω | fc ω + (1 - α) / (1 + α) ≤ ((1 - α) / (1 + α)) * ((K + 1 : ℕ) : ℝ)} ⊆
      {ω | fc ω ≤ ((1 - α) / (1 + α)) * ((K + 1 : ℕ) : ℝ)} := fun ω hω ↦ by
    change fc ω + (1 - α) / (1 + α) ≤ _ at hω; change fc ω ≤ _; linarith [div_nonneg h1α h1pα]
  refine (measureReal_mono hsub).trans (h.trans (Real.exp_le_exp.mpr ?_))
  have : 0 ≤ δ ^ 2 * (1 - δ_S) / 4 := by have := sub_nonneg.mpr hδS₁.le; positivity
  have : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
  nlinarith
private lemma sketch_to_prefix_drift {Ω SState : Type*} [MeasurableSpace Ω] {Pμ : Measure Ω}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (proj : SState → RSDFOState n p) (certFn : SState → Prop)
    {trajRaw : Ω → ℕ → SState} (cm : ℕ → Ω → Bool) (al : ℕ → Ω → Prop)
    (hcm_eq : ∀ i ω, (proj (trajRaw ω i)).checkModel = cm i ω)
    (hal_eq : ∀ i ω, IsWellAligned P.αQ f (proj (trajRaw ω i)).Q (proj (trajRaw ω i)).x = al i ω)
    (h0 : ∀ ω, cm 0 ω = false) (hsucc : ∀ ω m, cm (m + 1) ω = false ↔
      stepCheckModelFalse P f (certFn (trajRaw ω m)) (proj (trajRaw ω m))) {δ_S : ℝ}
    (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → SState)),
      let H := (fun ω (i : Fin k) ↦ trajRaw ω i) ⁻¹' S
      H ⊆ {ω | cm k ω = false} → (1 - δ_S) * Pμ.real H ≤ Pμ.real (H ∩ {ω | al k ω})) :
    ∀ k : ℕ, ∀ c : Fin k → Bool × Bool, (1 - δ_S) * Pμ.real (resamplePrefixAtom cm al k c) ≤
      Pμ.real (resamplePrefixAtom cm al k c ∩ {ω | al k ω}) := by
  intro k c; cases k with
  | zero =>
    rw [show resamplePrefixAtom cm al 0 c = (fun ω (i : Fin 0) ↦ trajRaw ω i) ⁻¹' Set.univ by
      ext ω; simp [mem_resamplePrefixAtom_iff, h0 ω]]; exact hsketch 0 Set.univ fun ω _ ↦ h0 ω
  | succ m =>
    let S : Set (Fin (m + 1) → SState) := {v | (∀ i : Fin (m + 1), (!(proj (v i)).checkModel,
        @decide (IsWellAligned P.αQ f (proj (v i)).Q (proj (v i)).x) (Classical.propDecidable _)) =
        c i) ∧ stepCheckModelFalse P f (certFn (v ⟨m, Nat.lt_succ_self m⟩))
          (proj (v ⟨m, Nat.lt_succ_self m⟩))}
    have hEq : resamplePrefixAtom cm al (m + 1) c =
        (fun ω (i : Fin (m + 1)) ↦ trajRaw ω i) ⁻¹' S := by
      ext ω; simp only [mem_resamplePrefixAtom_iff, Set.mem_preimage, Set.mem_ofPred_eq, S]
      exact and_congr (forall_congr' fun i ↦ by rw [hcm_eq, hal_eq]) (hsucc ω m)
    rw [hEq]; exact hsketch (m + 1) S fun ω hω ↦ ((mem_resamplePrefixAtom_iff _ _ _ _ _).mp
      (hEq.symm ▸ hω)).2
public section
variable {Ω : Type*} [MeasurableSpace Ω] {Pμ : Measure Ω} [IsProbabilityMeasure Pμ]
  {x₀ : EuclideanSpace ℝ (Fin n)} {K : ℕ} {δ δ_S : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
  (hδS₀ : 0 ≤ δ_S) (hδS₁ : δ_S < 1)
section CertifiedChernoff
variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {cert : Ω → ℕ → Prop} {traj : Ω → ℕ → RSDFOState n p}
  (htraj : ∀ ω, IsCertifiedRSDFOTrajectory P f (cert ω) x₀ (traj ω))
  (hcm_meas : ∀ k ≤ K, MeasurableSet {ω | (traj ω k).checkModel = false})
  (hal_meas : ∀ k ≤ K, MeasurableSet {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x})
  (hdrift : ∀ k ≤ K, ∀ c : Fin k → Bool × Bool,
    let atom := resamplePrefixAtom (fun i ω ↦ (traj ω i).checkModel)
      (fun i ω ↦ IsWellAligned P.αQ f (traj ω i).Q (traj ω i).x) k c
    (1 - δ_S) * Pμ.real atom ≤
      Pμ.real (atom ∩ {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x}))
include htraj hδ₀ hδ₁ hδS₀ hδS₁ hcm_meas hal_meas hdrift
/-- **Repaired sequential Chernoff bound for certified RSDFO trajectories**. -/
theorem lem_chernoff_certified : let α := δ + δ_S - δ * δ_S
    Pμ.real {ω | ((alignedSet P f (traj ω) K).card : ℝ) ≤ ((1 - α) / (1 + α)) * ((K + 1 : ℕ) : ℝ)} ≤
      Real.exp (-δ ^ 2 * (1 - δ_S) * ((K + 1 : ℕ) : ℝ) / 4) := by
  let cm := fun i ω ↦ (traj ω i).checkModel
  let al := fun i ω ↦ IsWellAligned P.αQ f (traj ω i).Q (traj ω i).x
  have hsub : {ω | ((alignedSet P f (traj ω) K).card : ℝ) ≤
        ((1 - (δ + δ_S - δ * δ_S)) / (1 + (δ + δ_S - δ * δ_S))) * ((K + 1 : ℕ) : ℝ)} ⊆
      {ω | ((alignedResampleIndices cm al K ω).card : ℝ) ≤
        (1 - δ) * (1 - δ_S) * ((resampleIndices cm K ω).card : ℝ)} := fun ω hω ↦ by
    change ((alignedResampleIndices cm al K ω).card : ℝ) ≤ _
    rw [show resampleIndices cm K ω = resampleSet (traj ω) K by ext k; simp [cm],
      show alignedResampleIndices cm al K ω = resampleSet (traj ω) K ∩ alignedSet P f (traj ω) K by
        ext k; simp only [mem_alignedResampleIndices_iff, mem_resampleSet_iff, mem_alignedSet_iff,
          Finset.mem_inter, cm, al]; tauto]
    exact (htraj ω).card_aligned_inter_resampleSet_le_of_alignedSet_le hδ₀ hδ₁ hδS₀ hδS₁ hω
  exact (measureReal_mono hsub).trans (measureReal_alignedResampleIndices_le hδ₀.le hδS₁
    (fun ω ↦ (htraj ω).2.2.1) (fun ω ↦ (htraj ω).checkModel_no_consec) hcm_meas hal_meas hdrift)
/-- **Repaired sequential Chernoff bound (additive offset form) for certified trajectories**. -/
theorem lem_chernoff_certified_add : let α := δ + δ_S - δ * δ_S
    Pμ.real {ω | ((alignedSet P f (traj ω) K).card : ℝ) + (1 - α) / (1 + α) ≤
        ((1 - α) / (1 + α)) * ((K + 1 : ℕ) : ℝ)} ≤
      Real.exp (-δ ^ 2 * (1 - δ_S) * (K : ℝ) / 4) :=
  chernoff_add_of_sharp hδ₀ hδ₁ hδS₀ hδS₁ _
    (lem_chernoff_certified hδ₀ hδ₁ hδS₀ hδS₁ htraj hcm_meas hal_meas hdrift)
end CertifiedChernoff
section RSDFOChernoff
variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {traj : Ω → ℕ → RSDFOState n p}
  (htraj : ∀ ω, IsRSDFOTrajectory P f x₀ (traj ω))
  (hcm_meas : ∀ k ≤ K, MeasurableSet {ω | (traj ω k).checkModel = false})
  (hal_meas : ∀ k ≤ K, MeasurableSet {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x})
  (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOState n p)),
    let H := (fun ω (i : Fin k) ↦ traj ω i) ⁻¹' S
    H ⊆ {ω | (traj ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤
      Pμ.real (H ∩ {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x}))
include htraj hδ₀ hδ₁ hδS₀ hδS₁ hcm_meas hal_meas hsketch
/-- **Repaired `` (`dfbgn.tex` lines 716–781) for RSDFO**. -/
theorem lem_chernoff : let α := δ + δ_S - δ * δ_S
    Pμ.real {ω | ((alignedSet P f (traj ω) K).card : ℝ) ≤ ((1 - α) / (1 + α)) * ((K + 1 : ℕ) : ℝ)} ≤
      Real.exp (-δ ^ 2 * (1 - δ_S) * ((K + 1 : ℕ) : ℝ) / 4) :=
  let hcert : ∀ ω, IsCertifiedRSDFOTrajectory P f
      (fun k ↦ IsQFullyLinear f (traj ω k).Q (traj ω k).x (traj ω k).Δ P.κef P.κeg
        (traj ω k).mHat) x₀ (traj ω) := fun ω ↦ ⟨(htraj ω).1, (htraj ω).2.1, (htraj ω).2.2.1,
      fun k ↦ (isRSDFOStep_iff_isCertifiedRSDFOStep P f _ _).mp ((htraj ω).2.2.2 k)⟩
  lem_chernoff_certified hδ₀ hδ₁ hδS₀ hδS₁ hcert hcm_meas hal_meas fun k _ c ↦
    sketch_to_prefix_drift id (fun st ↦ IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat)
      (fun i ω ↦ (traj ω i).checkModel) (fun i ω ↦ IsWellAligned P.αQ f (traj ω i).Q (traj ω i).x)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun ω ↦ (htraj ω).2.2.1)
      (fun ω m ↦ ((hcert ω).2.2.2 m).checkModel_succ_false_iff) hsketch k c
/-- **Repaired `` (additive offset form) for RSDFO**. -/
theorem lem_chernoff_add : let α := δ + δ_S - δ * δ_S
    Pμ.real {ω | ((alignedSet P f (traj ω) K).card : ℝ) + (1 - α) / (1 + α) ≤
        ((1 - α) / (1 + α)) * ((K + 1 : ℕ) : ℝ)} ≤
      Real.exp (-δ ^ 2 * (1 - δ_S) * (K : ℝ) / 4) :=
  chernoff_add_of_sharp hδ₀ hδ₁ hδS₀ hδS₁ _
    (lem_chernoff hδ₀ hδ₁ hδS₀ hδS₁ htraj hcm_meas hal_meas hsketch)
end RSDFOChernoff
section RSDFOGNChernoff
variable {m : ℕ} {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {Λ : ℝ}
  {trajGN : Ω → ℕ → RSDFOGNState n p} (htraj : ∀ ω, IsRSDFOGNTrajectory P r Λ x₀ (trajGN ω))
  (hcm_meas : ∀ k ≤ K, MeasurableSet {ω | (trajGN ω k).checkModel = false}) (hal_meas : ∀ k ≤ K,
    MeasurableSet {ω | IsWellAligned P.αQ (lsObjective r) (trajGN ω k).Q (trajGN ω k).x})
  (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOGNState n p)),
    let H := (fun ω (i : Fin k) ↦ trajGN ω i) ⁻¹' S
    H ⊆ {ω | (trajGN ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤
      Pμ.real (H ∩ {ω | IsWellAligned P.αQ (lsObjective r) (trajGN ω k).Q (trajGN ω k).x}))
include htraj hδ₀ hδ₁ hδS₀ hδS₁ hcm_meas hal_meas hsketch
/-- **Repaired `` for RSDFO-GN trajectories (`alg_dfbgn_theory`)**. -/
theorem lem_chernoff_rsdfogn : let α := δ + δ_S - δ * δ_S
    Pμ.real {ω | ((alignedSet P (lsObjective r)
        (fun k ↦ (trajGN ω k).toRSDFOState r) K).card : ℝ) ≤
        ((1 - α) / (1 + α)) * ((K + 1 : ℕ) : ℝ)} ≤
      Real.exp (-δ ^ 2 * (1 - δ_S) * ((K + 1 : ℕ) : ℝ) / 4) :=
  let hcert := fun ω ↦ (htraj ω).to_isCertifiedRSDFOTrajectory
  lem_chernoff_certified (traj := fun ω k ↦ (trajGN ω k).toRSDFOState r) hδ₀ hδ₁ hδS₀ hδS₁ hcert
    (fun k hk ↦ by simpa only [RSDFOGNState.toRSDFOState_checkModel] using hcm_meas k hk)
    (fun k hk ↦ by
      simpa only [RSDFOGNState.toRSDFOState_Q, RSDFOGNState.toRSDFOState_x] using hal_meas k hk)
    (fun k _ c ↦ by
      let al := fun i ω ↦ IsWellAligned P.αQ (lsObjective r) (trajGN ω i).Q (trajGN ω i).x
      rw [show resamplePrefixAtom (fun i ω ↦ ((trajGN ω i).toRSDFOState r).checkModel)
            (fun i ω ↦ IsWellAligned P.αQ (lsObjective r)
              ((trajGN ω i).toRSDFOState r).Q ((trajGN ω i).toRSDFOState r).x) k c =
          resamplePrefixAtom (fun i ω ↦ (trajGN ω i).checkModel) al k c by
        ext ω; simp [mem_resamplePrefixAtom_iff, al]]
      simpa only [RSDFOGNState.toRSDFOState_Q, RSDFOGNState.toRSDFOState_x] using
        sketch_to_prefix_drift (P := P) (f := lsObjective r) (fun st ↦ st.toRSDFOState r)
          (fun st ↦ IsPoisedInBall st.Q st.sHatNodes st.Δ Λ) (fun i ω ↦ (trajGN ω i).checkModel) al
          (fun i ω ↦ RSDFOGNState.toRSDFOState_checkModel r (trajGN ω i))
          (fun i ω ↦ by rw [RSDFOGNState.toRSDFOState_Q, RSDFOGNState.toRSDFOState_x])
          (fun ω ↦ (htraj ω).2.2.1) (fun ω m ↦ by
            rw [← RSDFOGNState.toRSDFOState_checkModel r]
            exact ((hcert ω).2.2.2 m).checkModel_succ_false_iff) hsketch k c)
/-- **Repaired `` (additive offset form) for RSDFO-GN trajectories**. -/
theorem lem_chernoff_rsdfogn_add : let α := δ + δ_S - δ * δ_S
    Pμ.real {ω | ((alignedSet P (lsObjective r)
          (fun k ↦ (trajGN ω k).toRSDFOState r) K).card : ℝ) + (1 - α) / (1 + α) ≤
        ((1 - α) / (1 + α)) * ((K + 1 : ℕ) : ℝ)} ≤
      Real.exp (-δ ^ 2 * (1 - δ_S) * (K : ℝ) / 4) :=
  chernoff_add_of_sharp hδ₀ hδ₁ hδS₀ hδS₁ _
    (lem_chernoff_rsdfogn hδ₀ hδ₁ hδS₀ hδS₁ htraj hcm_meas hal_meas hsketch)
end RSDFOGNChernoff
end
end TrajectoryChernoff
end Papers.arxiv_2102_12016
