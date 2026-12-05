module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2110_06168.RandomCoeffAR

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Counterexamples and Concrete Witness for RC-AR($p$) (Theorem 6)

Formalizes the genuine probability-space counterexamples and non-vacuous RC-AR(1) witness
accompanying `Papers/arxiv_2110_06168/RandomCoeffAR.lean` (Section 7.2 of Karanasos,
Paraskevopoulos, Magdalinos, and Canepa, `arXiv:2110.06168v1`, lines 1028–1053) under
standard Lean axioms:

- `rcar_omitted_drift_counterexample`: omitting the random drift $\phi_{0,r}$ from `(ii)–(v)`
  breaks equivalence with `(i)` even for $p = 1$ with Condition 1 (`CondRC`), i.i.d.
  $(\phi_{0t}, \phi_{1t})$ independent of non-degenerate zero-mean unit-variance i.i.d.
  $\varepsilon_t$.
- `rcar_left_vs_right_product_counterexample`: for $p = 2$, the left-multiplied product
  `companionProd` ($\mathbf{C}_{s+n,s}$) differs from the right-multiplied product
  `revCompanionProd` ($\tilde{\mathbf{C}}_{s+n,s}$) in the perpetuity representation of
  $\mathbf{y}_t$; both finite-time laws and limiting perpetuity distributions differ
  (`ν_right ≠ ν_left`).
- `rcar_concrete_witness`: non-vacuous RC-AR(1) process with non-constant random drift,
  non-constant random AR coefficient, and Rademacher innovations simultaneously satisfying all
  hypotheses and all five equivalent conclusions `(i)–(v)` of `theorem_rcar_equiv` and
  `theorem_rcar_one_equiv`.
-/

public section

namespace Papers.arxiv_2110_06168

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix ProbabilityTheory ENNReal Topology

/-! ### 1. Shared Probability Space, Independence, and Cutoff Helpers -/

section Helpers

private noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoinMeasure :=
  ⟨by simp [fairCoinMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma integral_fairCoin (g : Bool → ℝ) :
    ∫ b, g b ∂fairCoinMeasure = (g true + g false) / 2 := by
  have hfin : ∀ b : Bool, IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := hfin true
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := hfin false
  rw [fairCoinMeasure, integral_add_measure .of_finite .of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]
  ring

private noncomputable def coinSeqMeasure : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ ↦ fairCoinMeasure

private lemma isProbabilityMeasure_coinSeq : IsProbabilityMeasure coinSeqMeasure := by
  have := isProbabilityMeasure_fairCoin
  exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℤ ↦ fairCoinMeasure))

private lemma integral_coinSeq_eval (t : ℤ) (g : Bool → ℝ) :
    ∫ ω, g (ω t) ∂coinSeqMeasure = (g true + g false) / 2 := by
  have := isProbabilityMeasure_fairCoin
  rw [← integral_fairCoin g, ← Measure.infinitePi_map_eval (fun _ : ℤ ↦ fairCoinMeasure) t,
    integral_map (measurable_pi_apply t).aemeasurable (measurable_of_finite g).aestronglyMeasurable]
  rfl

private lemma iIndepFun_infinitePi_shift_comp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure α) [IsProbabilityMeasure P] (s : ℤ)
    (g : α → β) (hg : Measurable g) :
    iIndepFun (fun (n : ℕ) (x : ℤ → α) ↦ g (x (s + 1 + n))) (Measure.infinitePi fun _ : ℤ ↦ P) :=
  ((iIndepFun_infinitePi (P := fun _ : ℤ ↦ P) (X := fun _ a ↦ a)
    (fun _ ↦ measurable_id)).precomp (fun _ _ h ↦ by omega)).comp (fun _ ↦ g) (fun _ ↦ hg)

private lemma identDistrib_infinitePi_shift_comp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure α) [IsProbabilityMeasure P] (s : ℤ)
    (g : α → β) (hg : Measurable g) (n : ℕ) :
    IdentDistrib (fun x : ℤ → α ↦ g (x (s + 1 + n))) (fun x : ℤ → α ↦ g (x (s + 1)))
      (Measure.infinitePi fun _ : ℤ ↦ P) (Measure.infinitePi fun _ : ℤ ↦ P) := by
  have hid : IdentDistrib (fun x : ℤ → α ↦ x (s + 1 + n)) (fun x : ℤ → α ↦ x (s + 1))
      (Measure.infinitePi fun _ : ℤ ↦ P) (Measure.infinitePi fun _ : ℤ ↦ P) :=
    ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable, by
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  exact hid.comp hg

private lemma iIndepFun_prod_fst {Ω₁ Ω₂ ι : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₂] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {X : ∀ i, Ω₁ → α i} (_ : ∀ i, Measurable (X i)) (hX : iIndepFun X μ₁) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ X i ω.1) (μ₁.prod μ₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hinter : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ X i ω.1) ⁻¹' sets i) =
      (⋂ i ∈ S, X i ⁻¹' sets i) ×ˢ Set.univ := by ext ω; simp
  rw [hinter, Measure.prod_prod, measure_univ, mul_one,
    hX.measure_inter_preimage_eq_mul S (sets := sets) hsets]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpre : (fun ω : Ω₁ × Ω₂ ↦ X i ω.1) ⁻¹' sets i = (X i ⁻¹' sets i) ×ˢ Set.univ := by
    ext ω; simp
  rw [hpre, Measure.prod_prod, measure_univ, mul_one]

private lemma iIndepFun_prod_snd {Ω₁ Ω₂ ι : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {Y : ∀ i, Ω₂ → α i} (_ : ∀ i, Measurable (Y i)) (hY : iIndepFun Y μ₂) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ Y i ω.2) (μ₁.prod μ₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hinter : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ Y i ω.2) ⁻¹' sets i) =
      Set.univ ×ˢ (⋂ i ∈ S, Y i ⁻¹' sets i) := by ext ω; simp
  rw [hinter, Measure.prod_prod, measure_univ, one_mul,
    hY.measure_inter_preimage_eq_mul S (sets := sets) hsets]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpre : (fun ω : Ω₁ × Ω₂ ↦ Y i ω.2) ⁻¹' sets i = Set.univ ×ˢ (Y i ⁻¹' sets i) := by
    ext ω; simp
  rw [hpre, Measure.prod_prod, measure_univ, one_mul]

private lemma identDistrib_prod_fst {Ω₁ Ω₂ α : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₂] [MeasurableSpace α]
    {f g : Ω₁ → α} (hf : Measurable f) (hg : Measurable g) (h : IdentDistrib f g μ₁ μ₁) :
    IdentDistrib (fun ω : Ω₁ × Ω₂ ↦ f ω.1) (fun ω : Ω₁ × Ω₂ ↦ g ω.1)
      (μ₁.prod μ₂) (μ₁.prod μ₂) := by
  refine ⟨(hf.comp measurable_fst).aemeasurable, (hg.comp measurable_fst).aemeasurable, ?_⟩
  change (μ₁.prod μ₂).map (f ∘ Prod.fst) = (μ₁.prod μ₂).map (g ∘ Prod.fst)
  rw [← Measure.map_map hf measurable_fst, ← Measure.map_map hg measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul, h.map_eq]

private lemma identDistrib_prod_snd {Ω₁ Ω₂ α : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [MeasurableSpace α]
    {f g : Ω₂ → α} (hf : Measurable f) (hg : Measurable g) (h : IdentDistrib f g μ₂ μ₂) :
    IdentDistrib (fun ω : Ω₁ × Ω₂ ↦ f ω.2) (fun ω : Ω₁ × Ω₂ ↦ g ω.2)
      (μ₁.prod μ₂) (μ₁.prod μ₂) := by
  refine ⟨(hf.comp measurable_snd).aemeasurable, (hg.comp measurable_snd).aemeasurable, ?_⟩
  change (μ₁.prod μ₂).map (f ∘ Prod.snd) = (μ₁.prod μ₂).map (g ∘ Prod.snd)
  rw [← Measure.map_map hf measurable_snd, ← Measure.map_map hg measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, h.map_eq]

private lemma solvesRCARVec_fwdSum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℕ)
    (φ₀ : ℤ → Ω → ℝ) (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) :
    SolvesRCARVec p φ₀ φ ε
      (fun t ω ↦ fwdSum (fun k ↦ companionMatrix p (fun m r ↦ φ m r ω) (1 + k))
        (fun k ↦ e0Vec p (φ₀ (1 + k) ω + ε (1 + k) ω)) t.toNat) 0 μ := by
  rw [SolvesRCARVec_iff]
  intro t ht
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  have hto : t.toNat = (t - 1).toNat + 1 := by omega
  have h1 : (1 : ℤ) + ((t - 1).toNat : ℤ) = t := by omega
  rw [hto, fwdSum_succ, h1]

private noncomputable def unitClampBCF {α : Type*} [TopologicalSpace α]
    (f : α → ℝ) (hf : Continuous f) : BoundedContinuousFunction α ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max 0 (min 1 (f x)), continuous_const.max (continuous_const.min hf)⟩ 1
    (fun x y ↦ by
      dsimp only [ContinuousMap.coe_mk]
      have hx0 : 0 ≤ max 0 (min 1 (f x)) := le_max_left _ _
      have hx1 : max 0 (min 1 (f x)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hy0 : 0 ≤ max 0 (min 1 (f y)) := le_max_left _ _
      have hy1 : max 0 (min 1 (f y)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩)

private lemma unitClampBCF_apply {α : Type*} [TopologicalSpace α]
    (f : α → ℝ) (hf : Continuous f) (x : α) :
    unitClampBCF f hf x = max 0 (min 1 (f x)) := rfl

private lemma integrable_unitClampBCF_comp {Ω α : Type*} [MeasurableSpace Ω]
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] (f : α → ℝ) (hf : Continuous f)
    {g : Ω → α} (hg : Measurable g) :
    Integrable (fun ω ↦ unitClampBCF f hf (g ω)) μ := by
  refine Integrable.of_bound
    ((unitClampBCF f hf).continuous.measurable.comp hg).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, unitClampBCF_apply, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

end Helpers

/-! ### 2. Omitted-Drift Counterexample (`rcar_omitted_drift_counterexample`) -/

section OmittedDriftCounterexample

private noncomputable def driftWeight (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))

private lemma sum_driftWeight (N : ℕ) :
    ∑ k ∈ Finset.range N, driftWeight k = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, driftWeight]
    push_cast
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring

private noncomputable def heavyDriftPMF : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (driftWeight n), by
    rw [ENNReal.hasSum_iff_tendsto_nat]
    have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, ENNReal.ofReal (driftWeight k) =
        ENNReal.ofReal (1 - 1 / ((N : ℝ) + 1)) := fun N ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by rw [driftWeight]; positivity),
        sum_driftWeight]
    simp_rw [hsum]
    have hlim : Tendsto (fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using tendsto_const_nhds.sub h0
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hlim⟩

private noncomputable def heavyDriftMeasure : Measure ℕ :=
  heavyDriftPMF.toMeasure

private lemma isProbabilityMeasure_heavyDrift : IsProbabilityMeasure heavyDriftMeasure :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma heavyDriftMeasure_lt (M : ℕ) :
    heavyDriftMeasure {k : ℕ | k < M} = ENNReal.ofReal (1 - 1 / ((M : ℝ) + 1)) := by
  rw [heavyDriftMeasure, heavyDriftPMF.toMeasure_apply (s := {k : ℕ | k < M})
    (measurableSet_lt measurable_id measurable_const)]
  have hts : (∑' k : ℕ, ({k : ℕ | k < M}).indicator (fun n ↦ heavyDriftPMF n) k) =
      ∑ k ∈ Finset.range M, ENNReal.ofReal (driftWeight k) := by
    rw [tsum_eq_sum (s := Finset.range M)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Set.indicator_of_mem (Finset.mem_range.mp hk)]
      rfl
    · intro k hk
      rw [Set.indicator_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hk
  rw [hts, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by rw [driftWeight]; positivity),
    sum_driftWeight]

private noncomputable def omittedDriftMeasure : Measure ((ℤ → ℕ) × (ℤ → Bool)) :=
  (Measure.infinitePi fun _ : ℤ ↦ heavyDriftMeasure).prod coinSeqMeasure

private noncomputable def omittedDriftPhi0 (t : ℤ) (ω : (ℤ → ℕ) × (ℤ → Bool)) : ℝ :=
  (2 : ℝ) ^ (2 * ω.1 t)

private noncomputable def omittedDriftPhi (_ : ℕ) (_ : ℤ) (_ : (ℤ → ℕ) × (ℤ → Bool)) : ℝ :=
  1 / 2

private noncomputable def omittedDriftEps (t : ℤ) (ω : (ℤ → ℕ) × (ℤ → Bool)) : ℝ :=
  if ω.2 t then 1 else -1

private noncomputable def omittedDriftY (t : ℤ) (ω : (ℤ → ℕ) × (ℤ → Bool)) : Fin 1 → ℝ :=
  fwdSum (fun k ↦ companionMatrix 1 (fun m r ↦ omittedDriftPhi m r ω) (1 + k))
    (fun k ↦ e0Vec 1 (omittedDriftPhi0 (1 + k) ω + omittedDriftEps (1 + k) ω)) t.toNat

private lemma omittedDriftY_nat_zero (N : ℕ) (ω : (ℤ → ℕ) × (ℤ → Bool)) :
    omittedDriftY (N : ℤ) ω 0 =
      ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n *
        (omittedDriftPhi0 ((N : ℤ) - n) ω + omittedDriftEps ((N : ℤ) - n) ω) := by
  have hf : ∀ M : ℕ,
      fwdSum (fun k ↦ companionMatrix 1 (fun m r ↦ omittedDriftPhi m r ω) (1 + k))
        (fun k ↦ e0Vec 1 (omittedDriftPhi0 (1 + k) ω + omittedDriftEps (1 + k) ω)) M 0 =
      ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (M - 1 - k) *
        (omittedDriftPhi0 (1 + k) ω + omittedDriftEps (1 + k) ω) := by
    intro M
    induction M with
    | zero => simp [fwdSum_zero]
    | succ M ih =>
      rw [fwdSum_succ, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, ih]
      simp only [Fin.val_zero, companionMatrix_apply, omittedDriftPhi, e0Vec_apply, ↓reduceIte,
        Finset.sum_range_succ, Nat.add_sub_cancel, tsub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkM : k < M := Finset.mem_range.mp hk
      rw [← mul_assoc, ← pow_succ']
      congr 2; omega
  rw [omittedDriftY, Int.toNat_natCast, hf N]
  refine Finset.sum_nbij' (fun k ↦ N - 1 - k) (fun n ↦ N - 1 - n)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun n hn ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega))
    (fun k hk ↦ by have := Finset.mem_range.mp hk; omega)
    (fun n hn ↦ by have := Finset.mem_range.mp hn; omega) fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  rw [show (N : ℤ) - ((N - 1 - k : ℕ) : ℤ) = 1 + (k : ℤ) by omega]

private lemma omittedDrift_tail_bound (R : ℝ) (_ : 0 < R) :
    ∃ m : ℕ, 1 ≤ m ∧
      ∀ N : ℕ, omittedDriftMeasure {ω | |omittedDriftY (N : ℤ) ω 0| ≤ R + 1} ≤
        ENNReal.ofReal ((m : ℝ) / ((N : ℝ) + m)) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (R + 3)
  let m : ℕ := m₀ + 1
  have hm_pow : R + 3 < (2 : ℝ) ^ (2 * m) := by
    have h1 : (m₀ : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : m₀ < 2 * m)
    have h2 : (2 * m : ℝ) < (2 : ℝ) ^ (2 * m) := by exact_mod_cast Nat.lt_two_pow_self (n := 2 * m)
    linarith [h1.trans h2]
  have hsub : ∀ (N : ℕ) (ω : (ℤ → ℕ) × (ℤ → Bool)),
      |omittedDriftY (N : ℤ) ω 0| ≤ R + 1 →
      ∀ n ∈ Finset.range N, ω.1 ((N : ℤ) - n) < n + m := by
    intro N ω hy n hn
    have hge_eps :
        -2 ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * omittedDriftEps ((N : ℤ) - k) ω := by
      have h1 : ∑ k ∈ Finset.range N, (-(1 / 2 : ℝ) ^ k) ≤
          ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * omittedDriftEps ((N : ℤ) - k) ω := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        dsimp only [omittedDriftEps]
        split_ifs <;> linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
      have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ M := by
        intro M; induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih]; ring
      rw [Finset.sum_neg_distrib] at h1
      linarith [hgeom N, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity]
    have hy_le : omittedDriftY (N : ℤ) ω 0 ≤ R + 1 := (abs_le.mp hy).2
    rw [omittedDriftY_nat_zero] at hy_le
    simp_rw [mul_add, Finset.sum_add_distrib] at hy_le
    have hdrift_sum : ∑ k ∈ Finset.range N,
        (1 / 2 : ℝ) ^ k * omittedDriftPhi0 ((N : ℤ) - k) ω ≤ R + 3 := by
      linarith
    have hterm_le : (1 / 2 : ℝ) ^ n * omittedDriftPhi0 ((N : ℤ) - n) ω ≤ R + 3 :=
      (Finset.single_le_sum
        (f := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * omittedDriftPhi0 ((N : ℤ) - k) ω)
        (fun k _ ↦ mul_nonneg (by positivity) (pow_nonneg (by norm_num) _)) hn).trans hdrift_sum
    by_contra hnot
    push Not at hnot
    have hexp : (2 : ℝ) ^ (2 * m) ≤ (1 / 2 : ℝ) ^ n * omittedDriftPhi0 ((N : ℤ) - n) ω := by
      rw [omittedDriftPhi0]
      have hpow_le : (2 : ℝ) ^ (2 * n + 2 * m) ≤ (2 : ℝ) ^ (2 * ω.1 ((N : ℤ) - n)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul : (2 : ℝ) ^ (2 * m) ≤ (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n + 2 * m) := by
        rw [pow_add, show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← pow_add]; ring_nf]
        have hinv : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ (2 * m)
          _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * m) :=
              le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
          _ = ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (2 * m)) := by
              rw [hinv, one_mul]
          _ = (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * m)) := by ring
      exact hmul.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    linarith
  refine ⟨m, by omega, fun N ↦ ?_⟩
  have := isProbabilityMeasure_heavyDrift
  let μ₀ : Measure (ℤ → ℕ) := Measure.infinitePi fun _ : ℤ ↦ heavyDriftMeasure
  have : IsProbabilityMeasure μ₀ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have := isProbabilityMeasure_coinSeq
  have hset_sub : {ω : (ℤ → ℕ) × (ℤ → Bool) | |omittedDriftY (N : ℤ) ω 0| ≤ R + 1} ⊆
      (⋂ n ∈ Finset.range N, (fun x : ℤ → ℕ ↦ x ((N : ℤ) - n)) ⁻¹' {k : ℕ | k < n + m}) ×ˢ
        Set.univ := fun ω hω ↦ ⟨by
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_ofPred_eq]
    exact fun n hn ↦ hsub N ω hω n (Finset.mem_range.mpr hn), Set.mem_univ _⟩
  refine (measure_mono hset_sub).trans ?_
  rw [omittedDriftMeasure, Measure.prod_prod, measure_univ, mul_one]
  have hind : iIndepFun (fun (n : ℕ) (x : ℤ → ℕ) ↦ x ((N : ℤ) - n)) μ₀ :=
    (iIndepFun_infinitePi (P := fun _ : ℤ ↦ heavyDriftMeasure) (X := fun _ k ↦ k)
      (fun _ ↦ measurable_id)).precomp (fun n₁ n₂ h ↦ by omega)
  rw [hind.measure_inter_preimage_eq_mul (Finset.range N) (sets := fun n ↦ {k : ℕ | k < n + m})
    (fun _ _ ↦ measurableSet_lt measurable_id measurable_const)]
  have hfac : ∀ n : ℕ, μ₀ ((fun x : ℤ → ℕ ↦ x ((N : ℤ) - n)) ⁻¹' {k : ℕ | k < n + m}) =
      ENNReal.ofReal (((n : ℝ) + m) / ((n : ℝ) + m + 1)) := by
    intro n
    have hs : MeasurableSet {k : ℕ | k < n + m} := measurableSet_lt measurable_id measurable_const
    rw [← Measure.map_apply (measurable_pi_apply ((N : ℤ) - n)) hs,
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ heavyDriftMeasure) ((N : ℤ) - n),
      heavyDriftMeasure_lt (n + m)]
    congr 1
    have hden : (n : ℝ) + m + 1 ≠ 0 := by positivity
    push_cast; field_simp [hden]; ring
  simp_rw [hfac]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun n _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  suffices hprod : ∀ M : ℕ, ∏ k ∈ Finset.range M, ((k : ℝ) + m) / ((k : ℝ) + m + 1) =
      (m : ℝ) / ((M : ℝ) + m) from hprod N
  intro M
  induction M with
  | zero => simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
  | succ M ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (M : ℝ) + m ≠ 0 := by positivity
    have h2 : (M : ℝ) + m + 1 ≠ 0 := by positivity
    push_cast; field_simp [h1, h2]; ring

private noncomputable def invAbsCutoff (R : ℝ) : BoundedContinuousFunction (Fin 1 → ℝ) ℝ :=
  unitClampBCF (fun x : Fin 1 → ℝ ↦ R + 1 - |x 0|)
    (continuous_const.sub (continuous_abs.comp (continuous_apply 0)))

/-- **Omitted-drift counterexample (`rcar_omitted_drift_counterexample`)**: omitting the i.i.d.
random drift $\phi_{0,r}$ from conditions `(ii)–(v)` of Theorem 6 (`THEORRCAR`,
`TimeVarying_Sept21.tex` lines 1038–1052) breaks equivalence with `(i)` even when $p = 1$,
Condition 1 (`CondRC 1 φ 0 μ`) holds, and $(\phi_{0t}, \phi_{1t})$ is i.i.d. and independent of
non-degenerate zero-mean unit-variance i.i.d. errors $\varepsilon_t$. -/
theorem rcar_omitted_drift_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (φ₀ : ℤ → Ω → ℝ) (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (y : ℤ → Ω → Fin 1 → ℝ),
      let s : ℤ := 0
      let v₀ : ℕ → Ω → Fin 1 → ℝ := fun n ω ↦
        companionProd 1 (fun m r ↦ φ m r ω) (s + n) s *ᵥ e0Vec 1 (ε (s + 1 + n) ω)
      SolvesRCARVec 1 φ₀ φ ε y s μ ∧
      (∀ t : ℤ, Measurable (y t)) ∧
      (∀ n : ℕ, Measurable (fun ω ↦
        (φ₀ (s + 1 + n) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))) ∧
      iIndepFun (fun (n : ℕ) ω ↦
        (φ₀ (s + 1 + n) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω)) μ ∧
      (∀ n : ℕ, IdentDistrib
        (fun ω ↦ (φ₀ (s + 1 + n) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
        (fun ω ↦ (φ₀ (s + 1) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1) ω)) μ μ) ∧
      (∀ n : ℕ, Measurable (ε (s + 1 + n))) ∧
      iIndepFun (fun (n : ℕ) ω ↦ ε (s + 1 + n) ω) μ ∧
      (∀ n : ℕ, IdentDistrib (ε (s + 1 + n)) (ε (s + 1)) μ μ) ∧
      IndepFun
        (fun ω (n : ℕ) ↦ (φ₀ (s + 1 + n) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
        (fun ω (n : ℕ) ↦ ε (s + 1 + n) ω) μ ∧
      (∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0) ∧
      (∀ t : ℤ, ∫ ω, (ε t ω) ^ 2 ∂μ = 1) ∧
      CondRC 1 φ s μ ∧
      (∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (v₀ n ω)) ∧
      (∀ᵐ ω ∂μ, ∃ L : Fin 1 → ℝ,
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, v₀ n ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ v₀ n ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ euclideanVecNorm (v₀ n ω))) ∧
      ¬ ∃ ν : ProbabilityMeasure (Fin 1 → ℝ),
        Tendsto (fun t : ℤ ↦ (μ.map (y t)).toProbabilityMeasure) atTop (𝓝 ν) := by
  have := isProbabilityMeasure_heavyDrift
  let μ₀ : Measure (ℤ → ℕ) := Measure.infinitePi fun _ : ℤ ↦ heavyDriftMeasure
  have : IsProbabilityMeasure μ₀ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have := isProbabilityMeasure_fairCoin
  have := isProbabilityMeasure_coinSeq
  have hprob : IsProbabilityMeasure omittedDriftMeasure :=
    inferInstanceAs (IsProbabilityMeasure (μ₀.prod coinSeqMeasure))
  refine ⟨(ℤ → ℕ) × (ℤ → Bool), inferInstance, omittedDriftMeasure, hprob,
    omittedDriftPhi0, omittedDriftPhi, omittedDriftEps, omittedDriftY, ?_⟩
  intro s v₀
  let gφ : ℕ → ℝ × (Fin 1 → ℝ) := fun k ↦ ((2 : ℝ) ^ (2 * k), fun _ ↦ 1 / 2)
  let gε : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hgφ_meas : Measurable gφ := measurable_from_top
  have hgε_meas : Measurable gε := measurable_of_finite gε
  have hφ_map_meas : ∀ t : ℤ, Measurable (fun x : ℤ → ℕ ↦ gφ (x t)) := fun t ↦
    hgφ_meas.comp (measurable_pi_apply t)
  have hε_map_meas : ∀ t : ℤ, Measurable (fun x : ℤ → Bool ↦ gε (x t)) := fun t ↦
    hgε_meas.comp (measurable_pi_apply t)
  have hφ_eq : ∀ (r : ℤ) (ω : (ℤ → ℕ) × (ℤ → Bool)),
      (omittedDriftPhi0 r ω, fun j : Fin 1 ↦ omittedDriftPhi ((j : ℕ) + 1) r ω) =
        gφ (ω.1 r) := fun _ _ ↦ rfl
  have hφ_meas : ∀ n : ℕ, Measurable (fun ω ↦
      (omittedDriftPhi0 (s + 1 + n) ω, fun j : Fin 1 ↦ omittedDriftPhi ((j : ℕ) + 1)
        (s + 1 + n) ω)) := fun n ↦ (hφ_map_meas (s + 1 + n)).comp measurable_fst
  have hε_meas : ∀ n : ℕ, Measurable (omittedDriftEps (s + 1 + n)) := fun n ↦
    (hε_map_meas (s + 1 + n)).comp measurable_snd
  have hy_meas : ∀ t : ℤ, Measurable (omittedDriftY t) := by
    intro t
    refine measurable_fwdSum (fun k ↦ Measurable.of_eval_matrix _ fun i j ↦ by
      simp [companionMatrix_apply, omittedDriftPhi]) (fun k ↦ Measurable.of_eval fun i ↦ by
      simp only [e0Vec_apply]
      split_ifs
      · have hpow_meas : Measurable (fun x : ℤ → ℕ ↦ (2 : ℝ) ^ (2 * x (1 + k))) :=
          (measurable_from_top : Measurable fun m : ℕ ↦ (2 : ℝ) ^ (2 * m)).comp
            (measurable_pi_apply (X := fun _ : ℤ ↦ ℕ) (1 + (k : ℤ)))
        exact (hpow_meas.comp measurable_fst).add ((hε_map_meas (1 + k)).comp measurable_snd)
      · exact measurable_const) t.toNat
  have hsol : SolvesRCARVec 1 omittedDriftPhi0 omittedDriftPhi omittedDriftEps omittedDriftY s
      omittedDriftMeasure := solvesRCARVec_fwdSum _ 1 _ _ _
  have hφ_indep := iIndepFun_prod_fst (Ω₂ := ℤ → Bool) (μ₂ := coinSeqMeasure)
    (fun n : ℕ ↦ hφ_map_meas (s + 1 + n))
    (iIndepFun_infinitePi_shift_comp heavyDriftMeasure s gφ hgφ_meas)
  have hφ_ident : ∀ n : ℕ, IdentDistrib
      (fun ω ↦ (omittedDriftPhi0 (s + 1 + n) ω,
        fun j : Fin 1 ↦ omittedDriftPhi ((j : ℕ) + 1) (s + 1 + n) ω))
      (fun ω ↦ (omittedDriftPhi0 (s + 1) ω,
        fun j : Fin 1 ↦ omittedDriftPhi ((j : ℕ) + 1) (s + 1) ω))
      omittedDriftMeasure omittedDriftMeasure := fun n ↦
    identDistrib_prod_fst (hφ_map_meas (s + 1 + n)) (hφ_map_meas (s + 1))
      (identDistrib_infinitePi_shift_comp heavyDriftMeasure s gφ hgφ_meas n)
  have hε_indep := iIndepFun_prod_snd (Ω₁ := ℤ → ℕ) (μ₁ := μ₀)
    (fun n : ℕ ↦ hε_map_meas (s + 1 + n))
    (iIndepFun_infinitePi_shift_comp fairCoinMeasure s gε hgε_meas)
  have hε_ident : ∀ n : ℕ, IdentDistrib (omittedDriftEps (s + 1 + n)) (omittedDriftEps (s + 1))
      omittedDriftMeasure omittedDriftMeasure := fun n ↦
    identDistrib_prod_snd (hε_map_meas (s + 1 + n)) (hε_map_meas (s + 1))
      (identDistrib_infinitePi_shift_comp fairCoinMeasure s gε hgε_meas n)
  have hφε_indep : IndepFun
      (fun ω (n : ℕ) ↦ (omittedDriftPhi0 (s + 1 + n) ω,
        fun j : Fin 1 ↦ omittedDriftPhi ((j : ℕ) + 1) (s + 1 + n) ω))
      (fun ω (n : ℕ) ↦ omittedDriftEps (s + 1 + n) ω) omittedDriftMeasure := by
    rw [omittedDriftMeasure]
    exact indepFun_prod (Measurable.of_eval fun n : ℕ ↦ hφ_map_meas (s + 1 + n))
      (Measurable.of_eval fun n : ℕ ↦ hε_map_meas (s + 1 + n))
  have hcond : CondRC 1 omittedDriftPhi s omittedDriftMeasure := by
    rw [CondRC_iff]
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [tendsto_int_atTop_iff_nat_shift _ s]
    have hdet : (fun n : ℕ ↦ principalDet 1 (fun m r ↦ omittedDriftPhi m r ω) (s + n) s) =
        fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
      ext n; rw [principalDet_arOne _ (by omega)]; simp [omittedDriftPhi, Int.card_Icc]
    rw [hdet]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hv_norm : ∀ n ω, euclideanVecNorm (v₀ n ω) = (1 / 2 : ℝ) ^ n := by
    intro n ω
    have hcomp : companionProd 1 (fun m r ↦ omittedDriftPhi m r ω) (s + n) s 0 0 =
        (1 / 2 : ℝ) ^ n := by
      rw [companionProd_apply_eq_fundamentalSol 1 _ (by omega) 0 0, Fin.val_zero, zero_add,
        Nat.cast_zero, sub_zero, fundamentalSol_one, principalDet_arOne _ (by omega)]
      simp [omittedDriftPhi]
    have hvec : v₀ n ω = e0Vec 1 ((1 / 2 : ℝ) ^ n * omittedDriftEps (s + 1 + n) ω) := by
      ext i; fin_cases i; simp [v₀, Matrix.mulVec, dotProduct, hcomp, e0Vec_apply]
    have he : |omittedDriftEps (s + 1 + n) ω| = 1 := by
      dsimp only [omittedDriftEps]; split_ifs <;> norm_num
    rw [hvec, euclideanVecNorm_e0Vec le_rfl, abs_mul, abs_of_nonneg (by positivity), he, mul_one]
  have hii : ∀ᵐ ω ∂omittedDriftMeasure, Summable fun n ↦ euclideanVecNorm (v₀ n ω) :=
    Filter.Eventually.of_forall fun ω ↦ by
      simp_rw [hv_norm]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hchain := rcar_implications_ae (μ := omittedDriftMeasure) v₀
  refine ⟨hsol, hy_meas, hφ_meas, hφ_indep, hφ_ident, hε_meas, hε_indep, hε_ident,
    hφε_indep, ?_, ?_, hcond, hii, hchain.1 hii, hchain.2.1 (hchain.1 hii),
    hchain.2.2 (hchain.2.1 (hchain.1 hii)), ?_⟩
  · intro t
    change ∫ ω, gε (ω.2 t) ∂(μ₀.prod coinSeqMeasure) = 0
    rw [← integral_map measurable_snd.aemeasurable (hε_map_meas t).aestronglyMeasurable,
      Measure.map_snd_prod, measure_univ, one_smul, integral_coinSeq_eval t gε]
    norm_num [gε]
  · intro t
    have hsq : (fun ω ↦ (omittedDriftEps t ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; dsimp only [omittedDriftEps]; split_ifs <;> norm_num
    rw [hsq, integral_const, probReal_univ, one_smul]
  · rintro ⟨ν, hν⟩
    have hlim_int : ∀ R : ℕ, 0 < R →
        ∫ x, invAbsCutoff R x ∂(ν : Measure (Fin 1 → ℝ)) = 0 := by
      intro R hR
      obtain ⟨m, _, htail⟩ := omittedDrift_tail_bound (R : ℝ) (Nat.cast_pos.mpr hR)
      have hport_nat : Tendsto (fun N : ℕ ↦
          ∫ x, invAbsCutoff (R : ℝ) x
            ∂((omittedDriftMeasure.map (omittedDriftY (N : ℤ))).toProbabilityMeasure :
              Measure (Fin 1 → ℝ))) atTop
          (𝓝 (∫ x, invAbsCutoff (R : ℝ) x ∂(ν : Measure (Fin 1 → ℝ)))) := by
        simpa only [zero_add] using (tendsto_int_atTop_iff_nat_shift _ 0).mp
          ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) (invAbsCutoff (R : ℝ)))
      have hbound : ∀ N : ℕ, 0 ≤ ∫ x, invAbsCutoff (R : ℝ) x
            ∂((omittedDriftMeasure.map (omittedDriftY (N : ℤ))).toProbabilityMeasure :
              Measure (Fin 1 → ℝ)) ∧
          ∫ x, invAbsCutoff (R : ℝ) x
            ∂((omittedDriftMeasure.map (omittedDriftY (N : ℤ))).toProbabilityMeasure :
              Measure (Fin 1 → ℝ)) ≤ (m : ℝ) / ((N : ℝ) + m) := by
        intro N
        change 0 ≤ ∫ x, invAbsCutoff (R : ℝ) x ∂(omittedDriftMeasure.map (omittedDriftY (N : ℤ))) ∧
          ∫ x, invAbsCutoff (R : ℝ) x ∂(omittedDriftMeasure.map (omittedDriftY (N : ℤ))) ≤
            (m : ℝ) / ((N : ℝ) + m)
        rw [integral_map (hy_meas (N : ℤ)).aemeasurable
          (invAbsCutoff (R : ℝ)).continuous.aestronglyMeasurable]
        refine ⟨integral_nonneg fun ω ↦ le_max_left _ _, ?_⟩
        let S : Set ((ℤ → ℕ) × (ℤ → Bool)) := {ω | |omittedDriftY (N : ℤ) ω 0| ≤ (R : ℝ) + 1}
        have hS_meas : MeasurableSet S := measurableSet_le
          (continuous_abs.measurable.comp ((measurable_pi_apply 0).comp (hy_meas (N : ℤ))))
          measurable_const
        have hle_ind : ∀ ω, invAbsCutoff (R : ℝ) (omittedDriftY (N : ℤ) ω) ≤
            S.indicator (fun _ ↦ (1 : ℝ)) ω := by
          intro ω
          rw [invAbsCutoff, unitClampBCF_apply, Set.indicator]
          split_ifs with hω
          · exact max_le zero_le_one (min_le_left _ _)
          · have hlt : (R : ℝ) + 1 < |omittedDriftY (N : ℤ) ω 0| := lt_of_not_ge hω
            exact max_le le_rfl ((min_le_right _ _).trans (by linarith))
        have hint_inv : Integrable (fun ω ↦ invAbsCutoff (R : ℝ) (omittedDriftY (N : ℤ) ω))
            omittedDriftMeasure := integrable_unitClampBCF_comp _ _ (hy_meas (N : ℤ))
        calc ∫ ω, invAbsCutoff (R : ℝ) (omittedDriftY (N : ℤ) ω) ∂omittedDriftMeasure
          _ ≤ ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂omittedDriftMeasure :=
              integral_mono hint_inv ((integrable_const 1).indicator hS_meas) hle_ind
          _ = (omittedDriftMeasure S).toReal := by
              rw [integral_indicator_const (1 : ℝ) hS_meas, Measure.real_def, smul_eq_mul, mul_one]
          _ ≤ (ENNReal.ofReal ((m : ℝ) / ((N : ℝ) + m))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail N)
          _ = (m : ℝ) / ((N : ℝ) + m) := ENNReal.toReal_ofReal (by positivity)
      have hzero : Tendsto (fun N : ℕ ↦ (m : ℝ) / ((N : ℝ) + m)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_add tendsto_const_nhds).inv_tendsto_atTop
            |>.const_mul (m : ℝ)
      exact tendsto_nhds_unique hport_nat (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hzero (fun N ↦ (hbound N).1) (fun N ↦ (hbound N).2))
    have hdct : Tendsto (fun R : ℕ ↦ ∫ x, invAbsCutoff (R : ℝ) x ∂(ν : Measure (Fin 1 → ℝ)))
        atTop (𝓝 (∫ _x : Fin 1 → ℝ, (1 : ℝ) ∂(ν : Measure (Fin 1 → ℝ)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun R ↦ (invAbsCutoff (R : ℝ)).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun R ↦ Filter.Eventually.of_forall fun x ↦ ?_)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs, invAbsCutoff, unitClampBCF_apply, abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _)
      · obtain ⟨R₀, hR₀⟩ := exists_nat_gt |x 0|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop R₀] with R hR
        have hle : (1 : ℝ) ≤ (R : ℝ) + 1 - |x 0| := by
          linarith [hR₀.trans_le (Nat.cast_le.mpr hR)]
        rw [invAbsCutoff, unitClampBCF_apply, min_eq_left hle, max_eq_right zero_le_one]
    have h0_ev : ∀ᶠ R : ℕ in atTop,
        ∫ x, invAbsCutoff (R : ℝ) x ∂(ν : Measure (Fin 1 → ℝ)) = 0 :=
      eventually_atTop.mpr ⟨1, fun R hR ↦ hlim_int R hR⟩
    have heq := tendsto_nhds_unique (tendsto_const_nhds.congr' (h0_ev.mono fun _ h ↦ h.symm)) hdct
    simp at heq

end OmittedDriftCounterexample

/-! ### 3. Left-vs-Right Product Counterexample (`rcar_left_vs_right_product_counterexample`) -/

section LeftVsRightCounterexample

private noncomputable def lrMeasure : Measure ((ℤ → Bool) × (ℤ → Bool)) :=
  coinSeqMeasure.prod coinSeqMeasure

private lemma isProbabilityMeasure_lr : IsProbabilityMeasure lrMeasure := by
  have := isProbabilityMeasure_coinSeq
  exact inferInstanceAs (IsProbabilityMeasure (coinSeqMeasure.prod coinSeqMeasure))

private noncomputable def lrPhi0 (_ : ℤ) (_ : (ℤ → Bool) × (ℤ → Bool)) : ℝ := 1

private noncomputable def lrPhi (m : ℕ) (r : ℤ) (ω : (ℤ → Bool) × (ℤ → Bool)) : ℝ :=
  if m = 1 then (if ω.1 r then 1 / 2 else 0)
  else if m = 2 then (if ω.1 r then 0 else 1 / 2)
  else 0

private noncomputable def lrEps (t : ℤ) (ω : (ℤ → Bool) × (ℤ → Bool)) : ℝ :=
  if ω.2 t then 1 / 8 else -1 / 8

private noncomputable def lrY (t : ℤ) (ω : (ℤ → Bool) × (ℤ → Bool)) : Fin 2 → ℝ :=
  fwdSum (fun k ↦ companionMatrix 2 (fun m r ↦ lrPhi m r ω) (1 + k))
    (fun k ↦ e0Vec 2 (lrPhi0 (1 + k) ω + lrEps (1 + k) ω)) t.toNat

private noncomputable def matA : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 1, 0]
private noncomputable def matB : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1, 0]

private lemma lr_companionMatrix_eq (r : ℤ) (ω : (ℤ → Bool) × (ℤ → Bool)) :
    companionMatrix 2 (fun m u ↦ lrPhi m u ω) r = if ω.1 r then matA else matB := by
  by_cases h : ω.1 r <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [companionMatrix_apply, lrPhi, matA, matB, h]

private lemma lr_step_apply0 (b : Bool) (x : Fin 2 → ℝ) (q : ℝ) :
    ((if b then matA else matB) *ᵥ x + e0Vec 2 q) 0 =
      (if b then 1 / 2 * x 0 + q else 1 / 2 * x 1 + q) := by
  cases b <;> simp [matA, matB, dotProduct, Fin.sum_univ_two, e0Vec_apply]

private lemma lr_step_apply1 (b : Bool) (x : Fin 2 → ℝ) (q : ℝ) :
    ((if b then matA else matB) *ᵥ x + e0Vec 2 q) 1 = x 0 := by
  cases b <;> simp [matA, matB, dotProduct, Fin.sum_univ_two, e0Vec_apply]

private def NonnegRowBound (P : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j : Fin 2, P i j ≤ c

private lemma nonnegRowBound_one : NonnegRowBound 1 1 :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
    fun i ↦ by rw [Fin.sum_univ_two]; fin_cases i <;> simp [Matrix.one_apply]⟩

private lemma nonnegRowBound_matA : NonnegRowBound matA 1 :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [matA],
    fun i ↦ by fin_cases i <;> norm_num [matA]⟩

private lemma nonnegRowBound_matB : NonnegRowBound matB 1 :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [matB],
    fun i ↦ by fin_cases i <;> norm_num [matB]⟩

private lemma nonnegRowBound_pair {P Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P = matA ∨ P = matB) (hQ : Q = matA ∨ Q = matB) :
    NonnegRowBound (P * Q) (1 / 2) := by
  rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;>
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [matA, matB, Matrix.mul_apply],
      fun i ↦ by fin_cases i <;> norm_num [matA, matB, Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma nonnegRowBound_mul {P Q : Matrix (Fin 2) (Fin 2) ℝ} {c d : ℝ} (hd : 0 ≤ d)
    (hP : NonnegRowBound P c) (hQ : NonnegRowBound Q d) :
    NonnegRowBound (P * Q) (c * d) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP.1 i k) (hQ.1 k j)
  calc ∑ j : Fin 2, (P * Q) i j
    _ = ∑ k : Fin 2, P i k * ∑ j : Fin 2, Q k j := by
        simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k : Fin 2, P i k * d :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hQ.2 k) (hP.1 i k)
    _ = (∑ k : Fin 2, P i k) * d := (Finset.sum_mul _ _ _).symm
    _ ≤ c * d := mul_le_mul_of_nonneg_right (hP.2 i) hd

private lemma nonnegRowBound_leftProd (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ k, M k = matA ∨ M k = matB) :
    ∀ n : ℕ, NonnegRowBound (leftProd M n) ((1 / 2 : ℝ) ^ (n / 2))
  | 0 => by simpa [leftProd_zero] using nonnegRowBound_one
  | 1 => by
    simp only [Nat.reduceDiv, pow_zero, leftProd_succ, leftProd_zero, Matrix.mul_one]
    rcases hM 0 with h0 | h0 <;> rw [h0]
    · exact nonnegRowBound_matA
    · exact nonnegRowBound_matB
  | k + 2 => by
    rw [leftProd_succ, leftProd_succ, ← Matrix.mul_assoc]
    have hmul := nonnegRowBound_mul (by positivity)
      (nonnegRowBound_pair (hM (k + 1)) (hM k)) (nonnegRowBound_leftProd M hM k)
    rwa [show (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k / 2) = (1 / 2 : ℝ) ^ ((k + 2) / 2) by
      rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ']] at hmul

private lemma nonnegRowBound_rightProd (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ k, M k = matA ∨ M k = matB) :
    ∀ n : ℕ, NonnegRowBound (rightProd M n) ((1 / 2 : ℝ) ^ (n / 2))
  | 0 => by simpa [rightProd_zero] using nonnegRowBound_one
  | 1 => by
    simp only [Nat.reduceDiv, pow_zero, rightProd_succ, rightProd_zero, Matrix.one_mul]
    rcases hM 0 with h0 | h0 <;> rw [h0]
    · exact nonnegRowBound_matA
    · exact nonnegRowBound_matB
  | k + 2 => by
    rw [rightProd_succ, rightProd_succ, Matrix.mul_assoc]
    have hmul := nonnegRowBound_mul (by positivity)
      (nonnegRowBound_rightProd M hM k) (nonnegRowBound_pair (hM k) (hM (k + 1)))
    rwa [show (1 / 2 : ℝ) ^ (k / 2) * (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ ((k + 2) / 2) by
      rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ]] at hmul

private lemma spectralNorm_le_of_nonnegRowBound {P : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hP : NonnegRowBound P c) : spectralNorm P ≤ 2 * c := by
  refine (spectralNorm_le_sum_abs P).trans ?_
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, |P i j|) = ∑ i : Fin 2, ∑ j : Fin 2, P i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hP.1 i j)
  rw [hsum]
  calc ∑ i : Fin 2, ∑ j : Fin 2, P i j
    _ ≤ ∑ _i : Fin 2, c := Finset.sum_le_sum fun i _ ↦ hP.2 i
    _ = 2 * c := by simp [two_mul]

private lemma two_mul_half_div_two_le (n : ℕ) :
    2 * (1 / 2 : ℝ) ^ (n / 2) ≤ 4 * (3 / 4 : ℝ) ^ n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega]
    have hle : (1 / 2 : ℝ) ^ k ≤ ((3 / 4 : ℝ) ^ 2) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    rw [← pow_mul] at hle
    linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (2 * k) by positivity]
  · rw [show (2 * k + 1) / 2 = k by omega]
    have hle : (1 / 2 : ℝ) ^ k ≤ ((3 / 4 : ℝ) ^ 2) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    rw [← pow_mul] at hle
    calc 2 * (1 / 2 : ℝ) ^ k
      _ = 4 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by ring
      _ ≤ 4 * ((3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by norm_num) hle (by positivity) (by positivity))
            (by norm_num)
      _ = 4 * (3 / 4 : ℝ) ^ (2 * k + 1) := by rw [pow_succ']

private lemma lr_companion_mem (ω : (ℤ → Bool) × (ℤ → Bool)) (k : ℕ) :
    companionMatrix 2 (fun m r ↦ lrPhi m r ω) (1 + k) = matA ∨
      companionMatrix 2 (fun m r ↦ lrPhi m r ω) (1 + k) = matB := by
  rw [lr_companionMatrix_eq]; split_ifs <;> simp

private lemma lr_q_bounds (t : ℤ) (ω : (ℤ → Bool) × (ℤ → Bool)) :
    7 / 8 ≤ lrPhi0 t ω + lrEps t ω ∧ lrPhi0 t ω + lrEps t ω ≤ 9 / 8 := by
  dsimp only [lrPhi0, lrEps]; split_ifs <;> norm_num

private lemma lr_q_abs (t : ℤ) (ω : (ℤ → Bool) × (ℤ → Bool)) :
    |lrPhi0 t ω + lrEps t ω| ≤ 9 / 8 := by
  dsimp only [lrPhi0, lrEps]; split_ifs <;> norm_num

private lemma lr_summable_prod {P : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ∀ n, spectralNorm (P n) ≤ 4 * (3 / 4 : ℝ) ^ n) {q : ℕ → ℝ} (hq : ∀ n, |q n| ≤ 9 / 8) :
    Summable fun n ↦ euclideanVecNorm (P n *ᵥ e0Vec 2 (q n)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ euclideanVecNorm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left
      (4 * (9 / 8)))
  calc euclideanVecNorm (P n *ᵥ e0Vec 2 (q n))
    _ ≤ spectralNorm (P n) * euclideanVecNorm (e0Vec 2 (q n)) := euclideanVecNorm_mulVec_le _ _
    _ = spectralNorm (P n) * |q n| := by rw [euclideanVecNorm_e0Vec (by norm_num)]
    _ ≤ (4 * (3 / 4 : ℝ) ^ n) * (9 / 8) :=
        mul_le_mul (hP n) (hq n) (abs_nonneg _) (by positivity)
    _ = 4 * (9 / 8) * (3 / 4 : ℝ) ^ n := by ring

private lemma lr_fwdSum_two_ge (ω : (ℤ → Bool) × (ℤ → Bool)) (m : ℕ) :
    7 / 8 ≤ fwdSum (fun k ↦ companionMatrix 2 (fun u r ↦ lrPhi u r ω) (1 + k))
        (fun k ↦ e0Vec 2 (lrPhi0 (1 + k) ω + lrEps (1 + k) ω)) (m + 2) 0 ∧
      7 / 8 ≤ fwdSum (fun k ↦ companionMatrix 2 (fun u r ↦ lrPhi u r ω) (1 + k))
        (fun k ↦ e0Vec 2 (lrPhi0 (1 + k) ω + lrEps (1 + k) ω)) (m + 2) 1 := by
  induction m with
  | zero =>
    have hq0 := (lr_q_bounds 1 ω).1
    have hq1 := (lr_q_bounds 2 ω).1
    rw [zero_add, fwdSum_succ, fwdSum_succ, fwdSum_zero, Matrix.mulVec_zero, zero_add,
      lr_companionMatrix_eq, lr_step_apply0, lr_step_apply1]
    simp only [e0Vec_apply, Fin.val_zero, ↓reduceIte, Nat.cast_zero, add_zero, Nat.cast_one]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  | succ m ih =>
    have hq := (lr_q_bounds (1 + ((m + 2 : ℕ) : ℤ)) ω).1
    rw [show m + 1 + 2 = m + 2 + 1 by omega, fwdSum_succ, lr_companionMatrix_eq,
      lr_step_apply0, lr_step_apply1]
    split_ifs <;> exact ⟨by linarith [ih.1, ih.2], ih.1⟩

private lemma lr_fwdSum_three_ge (ω : (ℤ → Bool) × (ℤ → Bool)) (n : ℕ) (hn : 3 ≤ n) :
    21 / 16 ≤ lrY (n : ℤ) ω 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have h2 := lr_fwdSum_two_ge ω m
  have hq := (lr_q_bounds (1 + ((m + 2 : ℕ) : ℤ)) ω).1
  rw [lrY, Int.toNat_natCast, show m + 3 = m + 2 + 1 by omega, fwdSum_succ,
    lr_companionMatrix_eq, lr_step_apply0]
  split_ifs <;> linarith [h2.1, h2.2]

private lemma matA_mul_matB_e0Vec (c : ℝ) : (matA * matB) *ᵥ e0Vec 2 c = 0 := by
  ext i
  fin_cases i <;>
    simp [matA, matB, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, e0Vec_apply]

private lemma lr_leftPerpSum_bad_le (ω : (ℤ → Bool) × (ℤ → Bool))
    (h0 : ω.1 1 = false) (h1 : ω.1 2 = true) (N : ℕ) :
    (∑ n ∈ Finset.range N, companionProd 2 (fun m r ↦ lrPhi m r ω) (0 + n) 0 *ᵥ
      e0Vec 2 (lrPhi0 (0 + 1 + n) ω + lrEps (0 + 1 + n) ω)) 0 ≤ 9 / 8 := by
  rcases N with _ | N
  · simp; norm_num
  have hzero : ∀ n : ℕ, n ≠ 0 →
      (companionProd 2 (fun m r ↦ lrPhi m r ω) (0 + n) 0 *ᵥ
        e0Vec 2 (lrPhi0 (0 + 1 + n) ω + lrEps (0 + 1 + n) ω)) 0 = 0 := by
    intro n hn0
    rcases n with _ | _ | k
    · exact absurd rfl hn0
    · rw [Nat.cast_one, show (0 : ℤ) + 1 = 0 + ((1 : ℕ) : ℤ) by norm_num,
        ← leftProd_companionMatrix_eq, leftProd_succ, leftProd_zero, Matrix.mul_one,
        zero_add, lr_companionMatrix_eq]
      simp only [Nat.cast_zero, add_zero]
      rw [h0]
      simp [matB, Matrix.mulVec, dotProduct, e0Vec_apply]
    · rw [← leftProd_companionMatrix_eq, show k + 2 = 2 + k by omega, leftProd_add,
        leftProd_succ, leftProd_succ, leftProd_zero, Matrix.mul_one,
        lr_companionMatrix_eq, lr_companionMatrix_eq]
      simp only [zero_add, Nat.cast_one, Nat.cast_zero, add_zero]
      rw [show (1 : ℤ) + 1 = 2 by norm_num, h1, h0]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← Matrix.mulVec_mulVec, matA_mul_matB_e0Vec, Matrix.mulVec_zero, Pi.zero_apply]
  rw [Finset.sum_apply, Finset.sum_eq_single 0
    (fun n _ hn ↦ hzero n hn) (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h)]
  simp only [Nat.cast_zero, add_zero, companionProd_of_le _ _ le_rfl, Matrix.one_mulVec,
    e0Vec_apply, Fin.val_zero, ↓reduceIte]
  exact (lr_q_bounds 1 ω).2

private noncomputable def lrSepCutoff : BoundedContinuousFunction (Fin 2 → ℝ) ℝ :=
  unitClampBCF (fun x : Fin 2 → ℝ ↦ (21 / 16 - x 0) / (3 / 16))
    ((continuous_const.sub (continuous_apply 0)).div_const _)

/-- **Left-vs-right product counterexample (`rcar_left_vs_right_product_counterexample`)**:
for $p = 2$ with i.i.d. companion matrices in $\{A, B\}$, Condition 1 (`CondRC 2 φ 0 μ`) and
both left- and right-product norm decay hold, and both `perpSum` and `leftPerpSum` converge
a.s. and in distribution; yet `companionProd 2 φ 2 0 ω ≠ revCompanionProd 2 φ 2 0 ω` for
suitable `ω`, finite-time laws `μ.map (y t)` (`t ≥ 3`) differ from `μ.map (leftPerpSum t.toNat)`,
and the limiting perpetuity laws satisfy `ν_right ≠ ν_left`. -/
theorem rcar_left_vs_right_product_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (φ₀ : ℤ → Ω → ℝ) (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (y : ℤ → Ω → Fin 2 → ℝ),
      let s : ℤ := 0
      let u : ℕ → Ω → Fin 2 → ℝ := fun n ω ↦
        revCompanionProd 2 (fun m r ↦ φ m r ω) (s + n) s *ᵥ
          e0Vec 2 (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)
      let v : ℕ → Ω → Fin 2 → ℝ := fun n ω ↦
        companionProd 2 (fun m r ↦ φ m r ω) (s + n) s *ᵥ
          e0Vec 2 (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)
      SolvesRCARVec 2 φ₀ φ ε y s μ ∧
      (∀ t : ℤ, Measurable (y t)) ∧
      (∀ n : ℕ, Measurable (fun ω ↦
        (φ₀ (s + 1 + n) ω, fun j : Fin 2 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))) ∧
      iIndepFun (fun (n : ℕ) ω ↦
        (φ₀ (s + 1 + n) ω, fun j : Fin 2 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω)) μ ∧
      (∀ n : ℕ, IdentDistrib
        (fun ω ↦ (φ₀ (s + 1 + n) ω, fun j : Fin 2 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
        (fun ω ↦ (φ₀ (s + 1) ω, fun j : Fin 2 ↦ φ ((j : ℕ) + 1) (s + 1) ω)) μ μ) ∧
      (∀ n : ℕ, Measurable (ε (s + 1 + n))) ∧
      iIndepFun (fun (n : ℕ) ω ↦ ε (s + 1 + n) ω) μ ∧
      (∀ n : ℕ, IdentDistrib (ε (s + 1 + n)) (ε (s + 1)) μ μ) ∧
      IndepFun
        (fun ω (n : ℕ) ↦ (φ₀ (s + 1 + n) ω, fun j : Fin 2 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
        (fun ω (n : ℕ) ↦ ε (s + 1 + n) ω) μ ∧
      (∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0) ∧
      CondRC 2 φ s μ ∧
      (∀ᵐ ω ∂μ, Tendsto
        (fun t : ℤ ↦ spectralNorm (companionProd 2 (fun m r ↦ φ m r ω) t s)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto
        (fun t : ℤ ↦ spectralNorm (revCompanionProd 2 (fun m r ↦ φ m r ω) t s))
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (u n ω)) ∧
      (∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (v n ω)) ∧
      (∃ ω, companionProd 2 (fun m r ↦ φ m r ω) 2 0 ≠
        revCompanionProd 2 (fun m r ↦ φ m r ω) 2 0) ∧
      (∀ t : ℤ, 3 ≤ t → μ.map (y t) ≠ μ.map (fun ω ↦ ∑ n ∈ Finset.range t.toNat, v n ω)) ∧
      ∃ ν_right ν_left : ProbabilityMeasure (Fin 2 → ℝ),
        Tendsto (fun t : ℤ ↦ (μ.map (y t)).toProbabilityMeasure) atTop (𝓝 ν_right) ∧
        Tendsto (fun N : ℕ ↦
          (μ.map (fun ω ↦ ∑ n ∈ Finset.range N, v n ω)).toProbabilityMeasure)
          atTop (𝓝 ν_left) ∧
        ν_right ≠ ν_left := by
  have := isProbabilityMeasure_fairCoin
  have := isProbabilityMeasure_coinSeq
  have hprob := isProbabilityMeasure_lr
  refine ⟨(ℤ → Bool) × (ℤ → Bool), inferInstance, lrMeasure, hprob,
    lrPhi0, lrPhi, lrEps, lrY, ?_⟩
  intro s u v
  let gφ : Bool → ℝ × (Fin 2 → ℝ) := fun b ↦
    (1, fun j : Fin 2 ↦ if (j : ℕ) = 0 then (if b then 1 / 2 else 0) else (if b then 0 else 1 / 2))
  let gε : Bool → ℝ := fun b ↦ if b then 1 / 8 else -1 / 8
  have hgφ_meas : Measurable gφ := measurable_of_finite gφ
  have hgε_meas : Measurable gε := measurable_of_finite gε
  have hφ_map_meas : ∀ t : ℤ, Measurable (fun x : ℤ → Bool ↦ gφ (x t)) := fun t ↦
    hgφ_meas.comp (measurable_pi_apply t)
  have hε_map_meas : ∀ t : ℤ, Measurable (fun x : ℤ → Bool ↦ gε (x t)) := fun t ↦
    hgε_meas.comp (measurable_pi_apply t)
  have hφ_eq : ∀ (r : ℤ) (ω : (ℤ → Bool) × (ℤ → Bool)),
      (lrPhi0 r ω, fun j : Fin 2 ↦ lrPhi ((j : ℕ) + 1) r ω) = gφ (ω.1 r) := fun r ω ↦ by
    refine Prod.ext rfl (funext fun j ↦ ?_)
    fin_cases j <;> simp [gφ, lrPhi]
  have hφ_meas : ∀ n : ℕ, Measurable (fun ω ↦
      (lrPhi0 (s + 1 + n) ω, fun j : Fin 2 ↦ lrPhi ((j : ℕ) + 1) (s + 1 + n) ω)) := fun n ↦ by
    simp_rw [hφ_eq]; exact (hφ_map_meas (s + 1 + n)).comp measurable_fst
  have hε_meas : ∀ n : ℕ, Measurable (lrEps (s + 1 + n)) := fun n ↦
    (hε_map_meas (s + 1 + n)).comp measurable_snd
  have hmat_meas : ∀ k : ℕ,
      Measurable (fun ω ↦ companionMatrix 2 (fun m r ↦ lrPhi m r ω) (1 + k)) := by
    intro k
    have heq : (fun ω : (ℤ → Bool) × (ℤ → Bool) ↦
        companionMatrix 2 (fun m r ↦ lrPhi m r ω) (1 + k)) =
        fun ω ↦ if ω.1 (1 + k) then matA else matB := funext fun ω ↦ lr_companionMatrix_eq _ ω
    rw [heq]
    exact (measurable_of_finite fun b : Bool ↦ if b then matA else matB).comp
      ((measurable_pi_apply (1 + (k : ℤ))).comp measurable_fst)
  have hvec_meas : ∀ k : ℕ,
      Measurable (fun ω ↦ e0Vec 2 (lrPhi0 (1 + k) ω + lrEps (1 + k) ω)) := fun k ↦
    Measurable.of_eval fun i ↦ by
      simp only [e0Vec_apply]
      split_ifs
      · exact measurable_const.add ((hε_map_meas (1 + k)).comp measurable_snd)
      · exact measurable_const
  have hy_meas : ∀ t : ℤ, Measurable (lrY t) := fun t ↦
    measurable_fwdSum hmat_meas hvec_meas t.toNat
  have hv_meas : ∀ n : ℕ, Measurable (v n) := fun n ↦ by
    have heq : v n = fun ω ↦ leftProd (fun k ↦
        companionMatrix 2 (fun m r ↦ lrPhi m r ω) (1 + k)) n *ᵥ
        e0Vec 2 (lrPhi0 (1 + n) ω + lrEps (1 + n) ω) := by
      funext ω; dsimp only [v, s]; rw [← leftProd_companionMatrix_eq]; simp only [zero_add]
    rw [heq]
    exact measurable_matrix_mulVec.comp ((measurable_leftProd hmat_meas n).prodMk (hvec_meas n))
  have hsol : SolvesRCARVec 2 lrPhi0 lrPhi lrEps lrY s lrMeasure :=
    solvesRCARVec_fwdSum _ 2 _ _ _
  have hφ_indep : iIndepFun (fun (n : ℕ) ω ↦
      (lrPhi0 (s + 1 + n) ω, fun j : Fin 2 ↦ lrPhi ((j : ℕ) + 1) (s + 1 + n) ω)) lrMeasure := by
    simp_rw [hφ_eq]
    exact iIndepFun_prod_fst (Ω₂ := ℤ → Bool) (μ₂ := coinSeqMeasure)
      (fun n : ℕ ↦ hφ_map_meas (s + 1 + n))
      (iIndepFun_infinitePi_shift_comp fairCoinMeasure s gφ hgφ_meas)
  have hφ_ident : ∀ n : ℕ, IdentDistrib
      (fun ω ↦ (lrPhi0 (s + 1 + n) ω, fun j : Fin 2 ↦ lrPhi ((j : ℕ) + 1) (s + 1 + n) ω))
      (fun ω ↦ (lrPhi0 (s + 1) ω, fun j : Fin 2 ↦ lrPhi ((j : ℕ) + 1) (s + 1) ω))
      lrMeasure lrMeasure := fun n ↦ by
    simp_rw [hφ_eq]
    exact identDistrib_prod_fst (hφ_map_meas (s + 1 + n)) (hφ_map_meas (s + 1))
      (identDistrib_infinitePi_shift_comp fairCoinMeasure s gφ hgφ_meas n)
  have hε_indep := iIndepFun_prod_snd (Ω₁ := ℤ → Bool) (μ₁ := coinSeqMeasure)
    (fun n : ℕ ↦ hε_map_meas (s + 1 + n))
    (iIndepFun_infinitePi_shift_comp fairCoinMeasure s gε hgε_meas)
  have hε_ident : ∀ n : ℕ, IdentDistrib (lrEps (s + 1 + n)) (lrEps (s + 1)) lrMeasure lrMeasure :=
    fun n ↦ identDistrib_prod_snd (hε_map_meas (s + 1 + n)) (hε_map_meas (s + 1))
      (identDistrib_infinitePi_shift_comp fairCoinMeasure s gε hgε_meas n)
  have hφε_indep : IndepFun
      (fun ω (n : ℕ) ↦ (lrPhi0 (s + 1 + n) ω,
        fun j : Fin 2 ↦ lrPhi ((j : ℕ) + 1) (s + 1 + n) ω))
      (fun ω (n : ℕ) ↦ lrEps (s + 1 + n) ω) lrMeasure := by
    simp_rw [hφ_eq]; rw [lrMeasure]
    exact indepFun_prod (Measurable.of_eval fun n : ℕ ↦ hφ_map_meas (s + 1 + n))
      (Measurable.of_eval fun n : ℕ ↦ hε_map_meas (s + 1 + n))
  have hlnorm : ∀ (ω : (ℤ → Bool) × (ℤ → Bool)) (n : ℕ),
      spectralNorm (companionProd 2 (fun m r ↦ lrPhi m r ω) (s + n) s) ≤
        4 * (3 / 4 : ℝ) ^ n := fun ω n ↦ by
    rw [show s + (n : ℤ) = 0 + (n : ℕ) from rfl, ← leftProd_companionMatrix_eq]
    exact (spectralNorm_le_of_nonnegRowBound
      (nonnegRowBound_leftProd _ (lr_companion_mem ω) n)).trans (two_mul_half_div_two_le n)
  have hrnorm : ∀ (ω : (ℤ → Bool) × (ℤ → Bool)) (n : ℕ),
      spectralNorm (revCompanionProd 2 (fun m r ↦ lrPhi m r ω) (s + n) s) ≤
        4 * (3 / 4 : ℝ) ^ n := fun ω n ↦ by
    rw [show s + (n : ℤ) = 0 + (n : ℕ) from rfl, ← rightProd_companionMatrix_eq]
    exact (spectralNorm_le_of_nonnegRowBound
      (nonnegRowBound_rightProd _ (lr_companion_mem ω) n)).trans (two_mul_half_div_two_le n)
  have hgeom0 : Tendsto (fun n : ℕ ↦ 4 * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
      Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) atTop (𝓝 0)).const_mul 4
  have hlstab : ∀ᵐ ω ∂lrMeasure, Tendsto
      (fun t : ℤ ↦ spectralNorm (companionProd 2 (fun m r ↦ lrPhi m r ω) t s))
      atTop (𝓝 0) := Filter.Eventually.of_forall fun ω ↦ by
    rw [tendsto_int_atTop_iff_nat_shift _ s]
    exact squeeze_zero (fun n ↦ spectralNorm_nonneg _) (hlnorm ω) hgeom0
  have hrstab : ∀ᵐ ω ∂lrMeasure, Tendsto
      (fun t : ℤ ↦ spectralNorm (revCompanionProd 2 (fun m r ↦ lrPhi m r ω) t s))
      atTop (𝓝 0) := Filter.Eventually.of_forall fun ω ↦ by
    rw [tendsto_int_atTop_iff_nat_shift _ s]
    exact squeeze_zero (fun n ↦ spectralNorm_nonneg _) (hrnorm ω) hgeom0
  have hcond : CondRC 2 lrPhi s lrMeasure := by
    rw [CondRC_iff]
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [tendsto_int_atTop_iff_nat_shift _ s]
    refine squeeze_zero_norm (fun n ↦ ?_) hgeom0
    have h00 : fundamentalSol 2 (fun m r ↦ lrPhi m r ω) 1 (s + n) s =
        companionProd 2 (fun m r ↦ lrPhi m r ω) (s + n) s 0 0 := by
      simpa using (companionProd_apply_eq_fundamentalSol 2 (fun m r ↦ lrPhi m r ω)
        (t := s + n) (s := s) (by omega) 0 0).symm
    rw [Real.norm_eq_abs, ← fundamentalSol_one, h00]
    exact (abs_apply_le_spectralNorm _ 0 0).trans (hlnorm ω n)
  have hii_u : ∀ᵐ ω ∂lrMeasure, Summable fun n ↦ euclideanVecNorm (u n ω) :=
    Filter.Eventually.of_forall fun ω ↦ lr_summable_prod (hrnorm ω) fun n ↦ lr_q_abs _ ω
  have hii_v : ∀ᵐ ω ∂lrMeasure, Summable fun n ↦ euclideanVecNorm (v n ω) :=
    Filter.Eventually.of_forall fun ω ↦ lr_summable_prod (hlnorm ω) fun n ↦ lr_q_abs _ ω
  have hthm6 := theorem_rcar_equiv hsol hy_meas hφ_meas hφ_indep hφ_ident
    hε_meas hε_indep hε_ident hφε_indep hcond hrstab
  obtain ⟨ν_right, hν_right⟩ := hthm6.1.mpr hii_u
  let Zleft : ℕ → (ℤ → Bool) × (ℤ → Bool) → Fin 2 → ℝ := fun N ω ↦ ∑ n ∈ Finset.range N, v n ω
  have hZleft_meas : ∀ N : ℕ, Measurable (Zleft N) := fun N ↦
    Finset.measurable_sum _ fun n _ ↦ hv_meas n
  let Lfun : (ℤ → Bool) × (ℤ → Bool) → Fin 2 → ℝ := fun ω ↦ limUnder atTop (fun N : ℕ ↦ Zleft N ω)
  have hZleft_lim : ∀ᵐ ω ∂lrMeasure, Tendsto (fun N ↦ Zleft N ω) atTop (𝓝 (Lfun ω)) :=
    Filter.Eventually.of_forall fun ω ↦ by
      obtain ⟨L, hL⟩ := (rcar_implications_unconditional (fun n ↦ v n ω)).1
        (lr_summable_prod (hlnorm ω) fun n ↦ lr_q_abs _ ω)
      change Tendsto (fun N ↦ Zleft N ω) atTop (𝓝 (limUnder atTop fun N : ℕ ↦ Zleft N ω))
      rw [hL.limUnder_eq]; exact hL
  have hdist_left := tendstoInDistribution_of_ae_tendsto (fun N ↦ (hZleft_meas N).aemeasurable)
    (aemeasurable_of_tendsto_metrizable_ae atTop (fun N ↦ (hZleft_meas N).aemeasurable) hZleft_lim)
    hZleft_lim
  let ν_left : ProbabilityMeasure (Fin 2 → ℝ) := (lrMeasure.map Lfun).toProbabilityMeasure
  have hν_left : Tendsto (fun N : ℕ ↦ (lrMeasure.map (Zleft N)).toProbabilityMeasure)
      atTop (𝓝 ν_left) := by
    have hmk : ∀ (m : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure m] (h : IsProbabilityMeasure m),
        (⟨m, h⟩ : ProbabilityMeasure (Fin 2 → ℝ)) = m.toProbabilityMeasure :=
      fun _ _ _ ↦ Subtype.ext rfl
    simpa only [hmk] using hdist_left.tendsto
  have hy_int_zero : ∀ n : ℕ, 3 ≤ n →
      ∫ x, lrSepCutoff x ∂(lrMeasure.map (lrY (n : ℤ))) = 0 := fun n hn ↦ by
    rw [integral_map (hy_meas (n : ℤ)).aemeasurable lrSepCutoff.continuous.aestronglyMeasurable]
    have h0 : (fun ω ↦ lrSepCutoff (lrY (n : ℤ) ω)) = fun _ ↦ (0 : ℝ) := by
      ext ω
      rw [lrSepCutoff, unitClampBCF_apply]
      exact max_eq_left ((min_le_right _ _).trans (by linarith [lr_fwdSum_three_ge ω n hn]))
    rw [h0, integral_zero]
  have hleft_int_ge : ∀ N : ℕ, 1 ≤ N →
      (1 / 4 : ℝ) ≤ ∫ x, lrSepCutoff x ∂(lrMeasure.map (Zleft N)) := by
    intro N hN
    let E : Set ((ℤ → Bool) × (ℤ → Bool)) := {ω | ω.1 1 = false ∧ ω.1 2 = true}
    have hE_eq : E =
        ({x : ℤ → Bool | x 1 = false} ∩ {x : ℤ → Bool | x 2 = true}) ×ˢ Set.univ := by
      ext ω; simp [E]
    have hE_meas : MeasurableSet E := by
      rw [hE_eq]
      have h1 : MeasurableSet {x : ℤ → Bool | x 1 = false} :=
        measurableSet_eq_fun (measurable_pi_apply (X := fun _ : ℤ ↦ Bool) 1) measurable_const
      have h2 : MeasurableSet {x : ℤ → Bool | x 2 = true} :=
        measurableSet_eq_fun (measurable_pi_apply (X := fun _ : ℤ ↦ Bool) 2) measurable_const
      exact (h1.inter h2).prod MeasurableSet.univ
    have hE_val : lrMeasure E = ENNReal.ofReal (1 / 4 : ℝ) := by
      have hinter : ({x : ℤ → Bool | x 1 = false} ∩ {x : ℤ → Bool | x 2 = true}) =
          ⋂ i ∈ ({1, 2} : Finset ℤ), (fun x : ℤ → Bool ↦ x i) ⁻¹'
            (if i = 1 then ({false} : Set Bool) else {true}) := by
        ext x; simp [Finset.mem_insert, Finset.mem_singleton]
      have hcoin_ind : iIndepFun (fun (i : ℤ) (x : ℤ → Bool) ↦ x i) coinSeqMeasure :=
        iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairCoinMeasure) (X := fun _ b ↦ b)
          (fun _ ↦ measurable_id)
      have hfac_b : ∀ (t : ℤ) (b : Bool),
          coinSeqMeasure ((fun x : ℤ → Bool ↦ x t) ⁻¹' {b}) = ENNReal.ofReal (1 / 2 : ℝ) := by
        intro t b
        rw [← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton b),
          coinSeqMeasure, Measure.infinitePi_map_eval]
        cases b <;> simp [fairCoinMeasure]
      rw [hE_eq, lrMeasure, Measure.prod_prod, measure_univ, mul_one, hinter,
        hcoin_ind.measure_inter_preimage_eq_mul ({1, 2} : Finset ℤ)
          (sets := fun i ↦ if i = 1 then ({false} : Set Bool) else {true})
          (fun i _ ↦ by split_ifs <;> exact measurableSet_singleton _),
        Finset.prod_pair (by norm_num : (1 : ℤ) ≠ 2),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ by norm_num at h), hfac_b 1 false, hfac_b 2 true,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hle_ind : ∀ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ≤ lrSepCutoff (Zleft N ω) := by
      intro ω
      rw [Set.indicator, lrSepCutoff, unitClampBCF_apply]
      split_ifs with hω
      · have hbad : Zleft N ω 0 ≤ 9 / 8 := by
          simpa only [Zleft, v, s] using lr_leftPerpSum_bad_le ω hω.1 hω.2 N
        have hge1 : (1 : ℝ) ≤ (21 / 16 - Zleft N ω 0) / (3 / 16) := by linarith
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      · exact le_max_left _ _
    rw [integral_map (hZleft_meas N).aemeasurable lrSepCutoff.continuous.aestronglyMeasurable]
    calc (1 / 4 : ℝ)
      _ = (lrMeasure E).toReal := by rw [hE_val, ENNReal.toReal_ofReal (by norm_num)]
      _ = ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂lrMeasure := by
          rw [integral_indicator_const (1 : ℝ) hE_meas, Measure.real_def, smul_eq_mul, mul_one]
      _ ≤ ∫ ω, lrSepCutoff (Zleft N ω) ∂lrMeasure :=
          integral_mono ((integrable_const 1).indicator hE_meas)
            (integrable_unitClampBCF_comp _ _ (hZleft_meas N)) hle_ind
  refine ⟨hsol, hy_meas, hφ_meas, hφ_indep, hφ_ident, hε_meas, hε_indep, hε_ident,
    hφε_indep, ?_, hcond, hlstab, hrstab, hii_u, hii_v, ?_, ?_,
    ⟨ν_right, ν_left, hν_right, hν_left, ?_⟩⟩
  · intro t
    change ∫ ω, gε (ω.2 t) ∂(coinSeqMeasure.prod coinSeqMeasure) = 0
    rw [← integral_map measurable_snd.aemeasurable (hε_map_meas t).aestronglyMeasurable,
      Measure.map_snd_prod, measure_univ, one_smul, integral_coinSeq_eval t gε]
    norm_num [gε]
  · refine ⟨(fun r ↦ decide (r = 2), fun _ ↦ true), fun heq ↦ ?_⟩
    have hcomp := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    have hl : companionProd 2 (fun m r ↦ lrPhi m r (fun r ↦ decide (r = 2), fun _ ↦ true)) 2 0 =
        matA * matB := by
      rw [show (2 : ℤ) = 0 + (2 : ℕ) by norm_num, ← leftProd_companionMatrix_eq,
        leftProd_succ, leftProd_succ, leftProd_zero, Matrix.mul_one,
        lr_companionMatrix_eq, lr_companionMatrix_eq]
      norm_num
    have hr : revCompanionProd 2 (fun m r ↦ lrPhi m r (fun r ↦ decide (r = 2), fun _ ↦ true)) 2 0 =
        matB * matA := by
      rw [show (2 : ℤ) = 0 + (2 : ℕ) by norm_num, ← rightProd_companionMatrix_eq,
        rightProd_succ, rightProd_succ, rightProd_zero, Matrix.one_mul,
        lr_companionMatrix_eq, lr_companionMatrix_eq]
      norm_num
    rw [hl, hr] at hcomp
    norm_num [matA, matB, Matrix.mul_apply, Fin.sum_univ_two] at hcomp
  · intro t ht hmap
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = (n : ℤ) := ⟨t.toNat, by omega⟩
    have h1 := hy_int_zero n (by omega)
    have h2 := hleft_int_ge n (by omega)
    rw [Int.toNat_natCast] at hmap
    change _ ≤ ∫ x, lrSepCutoff x ∂(lrMeasure.map (fun ω ↦ ∑ n ∈ Finset.range n, v n ω)) at h2
    rw [← hmap] at h2
    linarith
  · intro heq
    have hport_r_nat : Tendsto (fun n : ℕ ↦
        ∫ x, lrSepCutoff x
          ∂((lrMeasure.map (lrY (n : ℤ))).toProbabilityMeasure : Measure (Fin 2 → ℝ)))
        atTop (𝓝 (∫ x, lrSepCutoff x ∂(ν_right : Measure (Fin 2 → ℝ)))) := by
      simpa only [zero_add] using (tendsto_int_atTop_iff_nat_shift _ 0).mp
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_right) lrSepCutoff)
    have hr0_ev : ∀ᶠ n : ℕ in atTop,
        ∫ x, lrSepCutoff x
          ∂((lrMeasure.map (lrY (n : ℤ))).toProbabilityMeasure : Measure (Fin 2 → ℝ)) = 0 :=
      eventually_atTop.mpr ⟨3, fun n hn ↦ hy_int_zero n hn⟩
    have hlim_r0 : ∫ x, lrSepCutoff x ∂(ν_right : Measure (Fin 2 → ℝ)) = 0 :=
      tendsto_nhds_unique hport_r_nat (tendsto_const_nhds.congr' (hr0_ev.mono fun _ h ↦ h.symm))
    have hl_ge : (1 / 4 : ℝ) ≤ ∫ x, lrSepCutoff x ∂(ν_left : Measure (Fin 2 → ℝ)) :=
      ge_of_tendsto
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_left) lrSepCutoff)
        (eventually_atTop.mpr ⟨1, fun N hN ↦ hleft_int_ge N hN⟩)
    rw [← heq, hlim_r0] at hl_ge
    norm_num at hl_ge

end LeftVsRightCounterexample

/-! ### 4. Non-Vacuous RC-AR(1) Concrete Witness (`rcar_concrete_witness`) -/

section ConcreteWitness

private noncomputable def cwRowMeasure : Measure (Fin 3 → Bool) :=
  Measure.infinitePi fun _ : Fin 3 ↦ fairCoinMeasure

private lemma isProbabilityMeasure_cwRow : IsProbabilityMeasure cwRowMeasure := by
  have := isProbabilityMeasure_fairCoin
  exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

private noncomputable def cwMeasure : Measure (ℤ → Fin 3 → Bool) :=
  Measure.infinitePi fun _ : ℤ ↦ cwRowMeasure

private lemma isProbabilityMeasure_cw : IsProbabilityMeasure cwMeasure := by
  have := isProbabilityMeasure_cwRow
  exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

private lemma integral_cw_eval (t : ℤ) (k : Fin 3) (g : Bool → ℝ) :
    ∫ ω, g (ω t k) ∂cwMeasure = (g true + g false) / 2 := by
  have := isProbabilityMeasure_fairCoin
  have := isProbabilityMeasure_cwRow
  have hrow : ∫ r : Fin 3 → Bool, g (r k) ∂cwRowMeasure = (g true + g false) / 2 := by
    rw [← integral_fairCoin g, ← Measure.infinitePi_map_eval (fun _ : Fin 3 ↦ fairCoinMeasure) k,
      integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable]
    rfl
  rw [← hrow, ← Measure.infinitePi_map_eval (fun _ : ℤ ↦ cwRowMeasure) t,
    integral_map (measurable_pi_apply t).aemeasurable
      (measurable_of_finite fun r : Fin 3 → Bool ↦ g (r k)).aestronglyMeasurable]
  rfl

private lemma measurable_cw_eval (t : ℤ) (k : Fin 3) (g : Bool → ℝ) :
    Measurable (fun ω : ℤ → Fin 3 → Bool ↦ g (ω t k)) :=
  (measurable_of_finite g).comp ((measurable_pi_apply k).comp (measurable_pi_apply t))

private lemma integrable_cw_eval (t : ℤ) (k : Fin 3) (g : Bool → ℝ) :
    Integrable (fun ω : ℤ → Fin 3 → Bool ↦ g (ω t k)) cwMeasure := by
  have := isProbabilityMeasure_cw
  exact Integrable.of_bound (measurable_cw_eval t k g).aestronglyMeasurable
    (max ‖g true‖ ‖g false‖) (Filter.Eventually.of_forall fun ω ↦ by cases ω t k <;> simp)

private noncomputable def cwPhi0 (t : ℤ) (ω : ℤ → Fin 3 → Bool) : ℝ :=
  if ω t 0 then 3 / 2 else 1 / 2

private noncomputable def cwPhi (_ : ℕ) (t : ℤ) (ω : ℤ → Fin 3 → Bool) : ℝ :=
  if ω t 1 then 1 / 2 else 1 / 4

private noncomputable def cwEps (t : ℤ) (ω : ℤ → Fin 3 → Bool) : ℝ :=
  if ω t 2 then 1 else -1

private noncomputable def cwY (t : ℤ) (ω : ℤ → Fin 3 → Bool) : Fin 1 → ℝ :=
  fwdSum (fun k ↦ companionMatrix 1 (fun m r ↦ cwPhi m r ω) (1 + k))
    (fun k ↦ e0Vec 1 (cwPhi0 (1 + k) ω + cwEps (1 + k) ω)) t.toNat

/-- **Concrete RC-AR(1) witness (`rcar_concrete_witness`)**: a non-degenerate RC-AR(1) process
with non-constant i.i.d. random drift $\phi_{0t} \in \{1/2, 3/2\}$, non-constant i.i.d.
autoregressive coefficient $\phi_{1t} \in \{1/4, 1/2\}$, and independent Rademacher innovations
$\varepsilon_t \in \{-1, 1\}$ jointly satisfying all hypotheses of `theorem_rcar_equiv` and
`theorem_rcar_one_equiv` as well as all five equivalent conclusions `(i)–(v)`. -/
theorem rcar_concrete_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (φ₀ : ℤ → Ω → ℝ) (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (y : ℤ → Ω → Fin 1 → ℝ),
      let s : ℤ := 0
      let u : ℕ → Ω → Fin 1 → ℝ := fun n ω ↦
        revCompanionProd 1 (fun m r ↦ φ m r ω) (s + n) s *ᵥ
          e0Vec 1 (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)
      let v : ℕ → Ω → Fin 1 → ℝ := fun n ω ↦
        companionProd 1 (fun m r ↦ φ m r ω) (s + n) s *ᵥ
          e0Vec 1 (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)
      SolvesRCARVec 1 φ₀ φ ε y s μ ∧
      (∀ t : ℤ, Measurable (y t)) ∧
      (∀ n : ℕ, Measurable (fun ω ↦
        (φ₀ (s + 1 + n) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))) ∧
      iIndepFun (fun (n : ℕ) ω ↦
        (φ₀ (s + 1 + n) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω)) μ ∧
      (∀ n : ℕ, IdentDistrib
        (fun ω ↦ (φ₀ (s + 1 + n) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
        (fun ω ↦ (φ₀ (s + 1) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1) ω)) μ μ) ∧
      (∀ n : ℕ, Measurable (ε (s + 1 + n))) ∧
      iIndepFun (fun (n : ℕ) ω ↦ ε (s + 1 + n) ω) μ ∧
      (∀ n : ℕ, IdentDistrib (ε (s + 1 + n)) (ε (s + 1)) μ μ) ∧
      IndepFun
        (fun ω (n : ℕ) ↦ (φ₀ (s + 1 + n) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
        (fun ω (n : ℕ) ↦ ε (s + 1 + n) ω) μ ∧
      (∀ t : ℤ, Measurable (ε t) ∧ Integrable (ε t) μ ∧ Integrable (fun ω ↦ (ε t ω) ^ 2) μ) ∧
      (∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0) ∧
      (∀ t : ℤ, ∫ ω, (ε t ω) ^ 2 ∂μ = 1) ∧
      (∀ t : ℤ, Measurable (φ₀ t) ∧ Integrable (φ₀ t) μ ∧
        Integrable (fun ω ↦ (φ₀ t ω - 1) ^ 2) μ) ∧
      (∀ t : ℤ, ∫ ω, φ₀ t ω ∂μ = 1) ∧
      (∀ t : ℤ, ∫ ω, (φ₀ t ω - 1) ^ 2 ∂μ = 1 / 4) ∧
      (∀ t : ℤ, Measurable (φ 1 t) ∧ Integrable (φ 1 t) μ ∧
        Integrable (fun ω ↦ (φ 1 t ω - 3 / 8) ^ 2) μ) ∧
      (∀ t : ℤ, ∫ ω, φ 1 t ω ∂μ = 3 / 8) ∧
      (∀ t : ℤ, ∫ ω, (φ 1 t ω - 3 / 8) ^ 2 ∂μ = 1 / 64) ∧
      CondRC 1 φ s μ ∧
      (∀ᵐ ω ∂μ, Tendsto
        (fun t : ℤ ↦ spectralNorm (revCompanionProd 1 (fun m r ↦ φ m r ω) t s))
        atTop (𝓝 0)) ∧
      (∃ ν : ProbabilityMeasure (Fin 1 → ℝ),
        Tendsto (fun t : ℤ ↦ (μ.map (y t)).toProbabilityMeasure) atTop (𝓝 ν)) ∧
      (∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (v n ω)) ∧
      (∀ᵐ ω ∂μ, ∃ L : Fin 1 → ℝ,
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, v n ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ v n ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ euclideanVecNorm (v n ω))) ∧
      (∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (u n ω)) := by
  have := isProbabilityMeasure_fairCoin
  have := isProbabilityMeasure_cwRow
  have hprob := isProbabilityMeasure_cw
  refine ⟨ℤ → Fin 3 → Bool, inferInstance, cwMeasure, hprob, cwPhi0, cwPhi, cwEps, cwY, ?_⟩
  intro s u v
  let fφ : (Fin 3 → Bool) → ℝ × (Fin 1 → ℝ) := fun r ↦
    (if r 0 then 3 / 2 else 1 / 2, fun _ : Fin 1 ↦ if r 1 then 1 / 2 else 1 / 4)
  let fε : (Fin 3 → Bool) → ℝ := fun r ↦ if r 2 then 1 else -1
  have hfφ_meas : Measurable fφ := measurable_of_finite fφ
  have hfε_meas : Measurable fε := measurable_of_finite fε
  have hφ_eq : ∀ (t : ℤ) (ω : ℤ → Fin 3 → Bool),
      (cwPhi0 t ω, fun j : Fin 1 ↦ cwPhi ((j : ℕ) + 1) t ω) = fφ (ω t) := fun t ω ↦ by
    ext <;> simp [fφ, cwPhi0, cwPhi]
  have hφ_meas : ∀ n : ℕ, Measurable (fun ω ↦
      (cwPhi0 (s + 1 + n) ω, fun j : Fin 1 ↦ cwPhi ((j : ℕ) + 1) (s + 1 + n) ω)) := fun n ↦ by
    simp_rw [hφ_eq]; exact hfφ_meas.comp (measurable_pi_apply (s + 1 + n))
  have hε_meas : ∀ n : ℕ, Measurable (cwEps (s + 1 + n)) := fun n ↦
    hfε_meas.comp (measurable_pi_apply (s + 1 + n))
  have hmat_meas : ∀ k : ℕ,
      Measurable (fun ω ↦ companionMatrix 1 (fun m r ↦ cwPhi m r ω) (1 + k)) := fun k ↦
    Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [companionMatrix_apply]
      split_ifs
      · exact (measurable_of_finite fun b : Bool ↦ if b then (1 / 2 : ℝ) else 1 / 4).comp
          ((measurable_pi_apply 1).comp (measurable_pi_apply (1 + (k : ℤ))))
      · exact measurable_const
      · exact measurable_const
  have hvec_meas : ∀ k : ℕ,
      Measurable (fun ω ↦ e0Vec 1 (cwPhi0 (1 + k) ω + cwEps (1 + k) ω)) := fun k ↦
    Measurable.of_eval fun i ↦ by
      simp only [e0Vec_apply]
      split_ifs
      · exact ((measurable_of_finite fun b : Bool ↦ if b then (3 / 2 : ℝ) else 1 / 2).comp
          ((measurable_pi_apply 0).comp (measurable_pi_apply (1 + (k : ℤ))))).add
          ((measurable_of_finite fun b : Bool ↦ if b then (1 : ℝ) else -1).comp
            ((measurable_pi_apply 2).comp (measurable_pi_apply (1 + (k : ℤ)))))
      · exact measurable_const
  have hy_meas : ∀ t : ℤ, Measurable (cwY t) := fun t ↦
    measurable_fwdSum hmat_meas hvec_meas t.toNat
  have hsol : SolvesRCARVec 1 cwPhi0 cwPhi cwEps cwY s cwMeasure :=
    solvesRCARVec_fwdSum _ 1 _ _ _
  have hφ_indep : iIndepFun (fun (n : ℕ) ω ↦
      (cwPhi0 (s + 1 + n) ω, fun j : Fin 1 ↦ cwPhi ((j : ℕ) + 1) (s + 1 + n) ω)) cwMeasure := by
    simp_rw [hφ_eq]; exact iIndepFun_infinitePi_shift_comp cwRowMeasure s fφ hfφ_meas
  have hφ_ident : ∀ n : ℕ, IdentDistrib
      (fun ω ↦ (cwPhi0 (s + 1 + n) ω, fun j : Fin 1 ↦ cwPhi ((j : ℕ) + 1) (s + 1 + n) ω))
      (fun ω ↦ (cwPhi0 (s + 1) ω, fun j : Fin 1 ↦ cwPhi ((j : ℕ) + 1) (s + 1) ω))
      cwMeasure cwMeasure := fun n ↦ by
    simp_rw [hφ_eq]; exact identDistrib_infinitePi_shift_comp cwRowMeasure s fφ hfφ_meas n
  have hε_indep : iIndepFun (fun (n : ℕ) ω ↦ cwEps (s + 1 + n) ω) cwMeasure :=
    iIndepFun_infinitePi_shift_comp cwRowMeasure s fε hfε_meas
  have hε_ident : ∀ n : ℕ, IdentDistrib (cwEps (s + 1 + n)) (cwEps (s + 1))
      cwMeasure cwMeasure := fun n ↦ identDistrib_infinitePi_shift_comp cwRowMeasure s fε hfε_meas n
  have hφε_indep : IndepFun
      (fun ω (n : ℕ) ↦ (cwPhi0 (s + 1 + n) ω,
        fun j : Fin 1 ↦ cwPhi ((j : ℕ) + 1) (s + 1 + n) ω))
      (fun ω (n : ℕ) ↦ cwEps (s + 1 + n) ω) cwMeasure := by
    let I : Set (ℤ × Fin 3) := {p | p.2 ≠ 2}
    let J : Set (ℤ × Fin 3) := {p | p.2 = 2}
    have hunc := iIndepFun_uncurry_infinitePi'
      (fun (_ : ℤ) (_ : Fin 3) ↦ fairCoinMeasure)
      (X := fun (_ : ℤ) (_ : Fin 3) (b : Bool) ↦ b) (fun _ _ ↦ measurable_id)
    have hset := hunc.indepFun_set I J (Set.disjoint_left.mpr fun _ hp1 hp2 ↦ hp1 hp2) fun p ↦
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    let projI : (I → Bool) → ℕ → ℝ × (Fin 1 → ℝ) := fun x n ↦
      (if x ⟨(s + 1 + n, 0), by simp [I]⟩ then 3 / 2 else 1 / 2,
        fun _ : Fin 1 ↦ if x ⟨(s + 1 + n, 1), by simp [I]⟩ then 1 / 2 else 1 / 4)
    let projJ : (J → Bool) → ℕ → ℝ := fun y n ↦
      if y ⟨(s + 1 + n, 2), by simp [J]⟩ then 1 else -1
    have hprojI_meas : Measurable projI := Measurable.of_eval fun n ↦
      ((measurable_of_finite fun b : Bool ↦ if b then (3 / 2 : ℝ) else 1 / 2).comp
        (measurable_pi_apply (⟨(s + 1 + n, 0), by simp [I]⟩ : I))).prodMk
        (Measurable.of_eval fun _ ↦
          (measurable_of_finite fun b : Bool ↦ if b then (1 / 2 : ℝ) else 1 / 4).comp
            (measurable_pi_apply (⟨(s + 1 + n, 1), by simp [I]⟩ : I)))
    have hprojJ_meas : Measurable projJ := Measurable.of_eval fun n ↦
      (measurable_of_finite fun b : Bool ↦ if b then (1 : ℝ) else -1).comp
        (measurable_pi_apply (⟨(s + 1 + n, 2), by simp [J]⟩ : J))
    have h1 : (fun ω (n : ℕ) ↦ (cwPhi0 (s + 1 + n) ω,
        fun j : Fin 1 ↦ cwPhi ((j : ℕ) + 1) (s + 1 + n) ω)) =
        projI ∘ (fun ω (p : I) ↦ ω p.1.1 p.1.2) := by
      funext ω n; ext <;> simp [projI, cwPhi0, cwPhi]
    have h2 : (fun ω (n : ℕ) ↦ cwEps (s + 1 + n) ω) =
        projJ ∘ (fun ω (p : J) ↦ ω p.1.1 p.1.2) := rfl
    rw [h1, h2]
    exact hset.comp hprojI_meas hprojJ_meas
  have hdet_le : ∀ (ω : ℤ → Fin 3 → Bool) (n : ℕ),
      |principalDet 1 (fun m r ↦ cwPhi m r ω) (s + n) s| ≤ (1 / 2 : ℝ) ^ n := fun ω n ↦ by
    rw [principalDet_arOne _ (by omega), Finset.abs_prod]
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have hIcc : Finset.Icc (s + 1) (s + ((n + 1 : ℕ) : ℤ)) =
          insert (s + ((n + 1 : ℕ) : ℤ)) (Finset.Icc (s + 1) (s + n)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), pow_succ']
      have hle : |cwPhi 1 (s + ((n + 1 : ℕ) : ℤ)) ω| ≤ 1 / 2 := by
        dsimp only [cwPhi]; split_ifs <;> norm_num
      exact mul_le_mul hle ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
  have hcond : CondRC 1 cwPhi s cwMeasure := by
    rw [CondRC_iff]
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [tendsto_int_atTop_iff_nat_shift _ s]
    exact squeeze_zero_norm (hdet_le ω)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hrstab : ∀ᵐ ω ∂cwMeasure, Tendsto
      (fun t : ℤ ↦ spectralNorm (revCompanionProd 1 (fun m r ↦ cwPhi m r ω) t s))
      atTop (𝓝 0) := by
    have hlstab := tendsto_spectralNorm_companionProd_zero_of_condRC_iid
      (fun n ↦ measurable_snd.comp (hφ_meas n))
      (hφ_indep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))
      (fun n ↦ (hφ_ident n).comp measurable_snd) hcond
    simpa only [revCompanionProd_one] using hlstab
  have hv_sum : ∀ᵐ ω ∂cwMeasure, Summable fun n ↦ euclideanVecNorm (v n ω) := by
    refine Filter.Eventually.of_forall fun ω ↦ Summable.of_nonneg_of_le
      (fun _ ↦ euclideanVecNorm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (5 / 2))
    have hcomp : |companionProd 1 (fun m r ↦ cwPhi m r ω) (s + n) s 0 0| ≤ (1 / 2 : ℝ) ^ n := by
      rw [companionProd_apply_eq_fundamentalSol 1 _ (by omega) 0 0, Fin.val_zero, zero_add,
        Nat.cast_zero, sub_zero, fundamentalSol_one]
      exact hdet_le ω n
    have hvec : v n ω = e0Vec 1 (companionProd 1 (fun m r ↦ cwPhi m r ω) (s + n) s 0 0 *
        (cwPhi0 (s + 1 + n) ω + cwEps (s + 1 + n) ω)) := by
      ext i; fin_cases i; simp [v, Matrix.mulVec, dotProduct, e0Vec_apply]
    have hq_abs : |cwPhi0 (s + 1 + n) ω + cwEps (s + 1 + n) ω| ≤ 5 / 2 := by
      dsimp only [cwPhi0, cwEps]; split_ifs <;> norm_num
    rw [hvec, euclideanVecNorm_e0Vec le_rfl, abs_mul]
    calc |companionProd 1 (fun m r ↦ cwPhi m r ω) (s + n) s 0 0| *
          |cwPhi0 (s + 1 + n) ω + cwEps (s + 1 + n) ω|
      _ ≤ (1 / 2 : ℝ) ^ n * (5 / 2) := mul_le_mul hcomp hq_abs (abs_nonneg _) (by positivity)
      _ = (5 / 2) * (1 / 2 : ℝ) ^ n := by ring
  have heq_one := theorem_rcar_one_equiv hsol hy_meas hφ_meas hφ_indep hφ_ident
    hε_meas hε_indep hε_ident hφε_indep hcond
  have hi := heq_one.1.mpr hv_sum
  have hiii := heq_one.2.1.mp hv_sum
  have hiv := heq_one.2.2.1.mp hiii
  have hv_bdd := heq_one.2.2.2.mp hiv
  have hu_sum : ∀ᵐ ω ∂cwMeasure, Summable fun n ↦ euclideanVecNorm (u n ω) := by
    simpa only [u, v, revCompanionProd_one] using hv_sum
  refine ⟨hsol, hy_meas, hφ_meas, hφ_indep, hφ_ident, hε_meas, hε_indep, hε_ident,
    hφε_indep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcond, hrstab, hi, hv_sum, hiii, hiv,
    hv_bdd, hu_sum⟩
  · exact fun t ↦ ⟨measurable_cw_eval t 2 fun b ↦ if b then 1 else -1,
      integrable_cw_eval t 2 fun b ↦ if b then 1 else -1,
      integrable_cw_eval t 2 fun b ↦ (if b then 1 else -1) ^ 2⟩
  · exact fun t ↦ (integral_cw_eval t 2 fun b ↦ if b then 1 else -1).trans (by norm_num)
  · exact fun t ↦ (integral_cw_eval t 2 fun b ↦ (if b then 1 else -1) ^ 2).trans (by norm_num)
  · exact fun t ↦ ⟨measurable_cw_eval t 0 fun b ↦ if b then 3 / 2 else 1 / 2,
      integrable_cw_eval t 0 fun b ↦ if b then 3 / 2 else 1 / 2,
      integrable_cw_eval t 0 fun b ↦ ((if b then 3 / 2 else 1 / 2) - 1) ^ 2⟩
  · exact fun t ↦ (integral_cw_eval t 0 fun b ↦ if b then 3 / 2 else 1 / 2).trans (by norm_num)
  · exact fun t ↦ (integral_cw_eval t 0 fun b ↦
      ((if b then 3 / 2 else 1 / 2) - 1) ^ 2).trans (by norm_num)
  · exact fun t ↦ ⟨measurable_cw_eval t 1 fun b ↦ if b then 1 / 2 else 1 / 4,
      integrable_cw_eval t 1 fun b ↦ if b then 1 / 2 else 1 / 4,
      integrable_cw_eval t 1 fun b ↦ ((if b then 1 / 2 else 1 / 4) - 3 / 8) ^ 2⟩
  · exact fun t ↦ (integral_cw_eval t 1 fun b ↦ if b then 1 / 2 else 1 / 4).trans (by norm_num)
  · exact fun t ↦ (integral_cw_eval t 1 fun b ↦
      ((if b then 1 / 2 else 1 / 4) - 3 / 8) ^ 2).trans (by norm_num)

end ConcreteWitness

end Papers.arxiv_2110_06168
