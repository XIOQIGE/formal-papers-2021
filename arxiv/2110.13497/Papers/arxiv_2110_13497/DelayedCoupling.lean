module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Gut, Ulrich Stadtmüller, "The
   Elephant random walk with gradually increasing memory", arXiv:2110.13497v1,
   https://arxiv.org/abs/2110.13497v1. Original paper copyright (c) 2021 Allan Gut and
   Ulrich Stadtmüller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2110_13497.Construction
public import Papers.arxiv_2110_13497.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Independent Sign–Zero Coupling and Random-Index Scale-Mixture CLT

This module establishes the independent sign–zero coupling for full-memory delayed elephant random
walks together with a general characteristic-function convergence theorem for randomly indexed
sums converging to a Gaussian scale mixture:

* `natNonZeroCount` and `coupledStep`: given a `{0, 1}`-valued full-memory delayed ERW `I` with
  parameters `(1 - r, 0, r)` and an independent `{-1, +1}`-valued full-memory ERW `Y` with
  parameter `p / (p + q)`, the product step `coupledStep I Y k ω = I k ω.1 * Y (natNonZeroCount I k
  ω.1) ω.2` satisfies the pathwise identity `partialSum (coupledStep I Y) m ω = partialSum Y
  (natNonZeroCount I m ω.1) ω.2` a.e. (`partialSum_coupledStep_ae_eq`).
* `exists_filtration_isDelayedERWWithMemory_coupledStep` and `identDistrib_partialSum_coupledStep`:
  `coupledStep I Y` is a full-memory delayed ERW with parameters `(p, q, r)` on the product space
  `P₁.prod P₂`, transferring the law of `partialSum X m` to `partialSum Y (natNonZeroCount I m)`.
* `tendstoInDistribution_randomIndex_scaleMixture_general` and
  `tendstoInDistribution_randomIndex_scaleMixture`: characteristic-function convergence of randomly
  stopped scaled sums `S (N m ω.1) ω.2 / c m` to the scale mixture `g (W ω.1) * Z ω.2`, proved
  under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

/-! ## Section 1: Zero-Indicator Walks and `natNonZeroCount` -/

section ZeroIndicator

variable {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {p₁ r : ℝ}
  {mem : ℕ → Finset ℕ} {ℱ₁ : Filtration ℕ mΩ₁} {I : ℕ → Ω₁ → ℝ} {P₁ : Measure Ω₁}

/-- For a delayed ERW with `q = 0`, every step satisfies `I k = I k ^ 2` almost surely. -/
lemma IsDelayedERWWithMemory.ae_eq_sq_of_q_eq_zero [IsProbabilityMeasure P₁]
    (h : IsDelayedERWWithMemory p₁ 0 r mem ℱ₁ I P₁) :
    ∀ k, ∀ᵐ ω₁ ∂P₁, I k ω₁ ^ 2 = I k ω₁ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hnonneg : 0 ≤ᵐ[P₁] fun ω₁ ↦ I k ω₁ ^ 2 - I k ω₁ := by
      filter_upwards [h.ae_values k] with ω₁ hω
      rcases hω with h1 | h1 | h1 <;> norm_num [h1]
    have hint_eq : ∫ ω₁, I k ω₁ ^ 2 ∂P₁ = ∫ ω₁, I k ω₁ ∂P₁ := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [h.integral_sq_zero, h.integral_zero]; ring
      · have hall : ∀ᵐ ω₁ ∂P₁, ∀ j ∈ mem k, I j ω₁ ^ 2 = I j ω₁ :=
          (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦
            ih j (Finset.mem_range.mp (h.mem_subset k hk hj))
        have hce : P₁[fun ω₁ ↦ I k ω₁ ^ 2 | ℱ₁ k] =ᵐ[P₁] P₁[I k | ℱ₁ k] := by
          filter_upwards [h.condExp_step_sq k hk, h.condExp_step k hk, hall] with ω₁ hsq h1 hsum
          rw [hsq, h1, Finset.sum_congr rfl hsum]; ring
        rw [← integral_condExp (ℱ₁.le k), integral_congr_ae hce, integral_condExp (ℱ₁.le k)]
    have hint_zero : ∫ ω₁, (I k ω₁ ^ 2 - I k ω₁) ∂P₁ = 0 := by
      rw [integral_sub (h.integrable_step_sq k) (h.integrable_step k), hint_eq, sub_self]
    have hzero : (fun ω₁ ↦ I k ω₁ ^ 2 - I k ω₁) =ᵐ[P₁] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg
        ((h.integrable_step_sq k).sub (h.integrable_step k))).mp hint_zero
    filter_upwards [hzero] with ω₁ hω
    linarith [show I k ω₁ ^ 2 - I k ω₁ = 0 from hω]

/-- For a delayed ERW with `q = 0`, every step takes values in `{0, 1}` almost surely. -/
lemma IsDelayedERWWithMemory.ae_values_zero_one [IsProbabilityMeasure P₁]
    (h : IsDelayedERWWithMemory p₁ 0 r mem ℱ₁ I P₁) (k : ℕ) :
    ∀ᵐ ω₁ ∂P₁, I k ω₁ = 0 ∨ I k ω₁ = 1 := by
  filter_upwards [h.ae_values k, h.ae_eq_sq_of_q_eq_zero k] with ω₁ hω hsq
  rcases hω with h1 | h1 | h1
  · exact Or.inr h1
  · norm_num [h1] at hsq
  · exact Or.inl h1

/-- Natural-number count of steps `j < k` where `I j ω₁ = 1`. -/
noncomputable def natNonZeroCount {Ω₁ : Type*} (I : ℕ → Ω₁ → ℝ) (k : ℕ) (ω₁ : Ω₁) : ℕ := by
  classical exact ((Finset.range k).filter (fun j ↦ I j ω₁ = 1)).card

lemma natNonZeroCount_def {Ω₁ : Type*} (I : ℕ → Ω₁ → ℝ) (k : ℕ) (ω₁ : Ω₁)
    [DecidablePred (fun j ↦ I j ω₁ = 1)] :
    natNonZeroCount I k ω₁ = ((Finset.range k).filter (fun j ↦ I j ω₁ = 1)).card := by
  simp only [natNonZeroCount]; congr 1; ext j; simp

@[simp] lemma natNonZeroCount_zero {Ω₁ : Type*} (I : ℕ → Ω₁ → ℝ) (ω₁ : Ω₁) :
    natNonZeroCount I 0 ω₁ = 0 := by
  classical simp [natNonZeroCount]

lemma natNonZeroCount_succ {Ω₁ : Type*} (I : ℕ → Ω₁ → ℝ) (k : ℕ) (ω₁ : Ω₁)
    [Decidable (I k ω₁ = 1)] :
    natNonZeroCount I (k + 1) ω₁ = natNonZeroCount I k ω₁ + if I k ω₁ = 1 then 1 else 0 := by
  classical
  simp only [natNonZeroCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs with hk
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma natNonZeroCount_le {Ω₁ : Type*} (I : ℕ → Ω₁ → ℝ) (k : ℕ) (ω₁ : Ω₁) :
    natNonZeroCount I k ω₁ ≤ k := by
  classical
  calc natNonZeroCount I k ω₁
      ≤ (Finset.range k).card := Finset.card_filter_le _ _
    _ = k := Finset.card_range k

lemma natNonZeroCount_cast_eq_of_zero_one {Ω₁ : Type*} (I : ℕ → Ω₁ → ℝ) {k : ℕ} {ω₁ : Ω₁}
    (hI : ∀ j < k, I j ω₁ = 0 ∨ I j ω₁ = 1) :
    (natNonZeroCount I k ω₁ : ℝ) = nonZeroCount I k ω₁ := by
  classical
  rw [natNonZeroCount_def, nonZeroCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases hI j (Finset.mem_range.mp hj) with h0 | h1
  · simp [h0]
  · simp [h1]

lemma natNonZeroCount_cast_ae_eq [IsProbabilityMeasure P₁]
    (h : IsDelayedERWWithMemory p₁ 0 r mem ℱ₁ I P₁) (k : ℕ) :
    ∀ᵐ ω₁ ∂P₁, (natNonZeroCount I k ω₁ : ℝ) = nonZeroCount I k ω₁ := by
  have hall : ∀ᵐ ω₁ ∂P₁, ∀ j ∈ Finset.range k, I j ω₁ = 0 ∨ I j ω₁ = 1 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ h.ae_values_zero_one j
  filter_upwards [hall] with ω₁ hω
  exact natNonZeroCount_cast_eq_of_zero_one I fun j hj ↦ hω j (Finset.mem_range.mpr hj)

lemma measurable_natNonZeroCount_filtration (h : IsDelayedERWWithMemory p₁ 0 r mem ℱ₁ I P₁) :
    ∀ k, Measurable[ℱ₁ k] (natNonZeroCount I k) := by
  classical
  intro k
  induction k with
  | zero =>
    have h0 : natNonZeroCount I 0 = fun _ ↦ 0 := by ext ω₁; simp
    rw [h0]
    exact measurable_const
  | succ k ih =>
    have heq : natNonZeroCount I (k + 1) =
        fun ω₁ ↦ natNonZeroCount I k ω₁ + if I k ω₁ = 1 then 1 else 0 := by
      ext ω₁; exact natNonZeroCount_succ I k ω₁
    rw [heq]
    have h1 : Measurable[ℱ₁ (k + 1)] (natNonZeroCount I k) :=
      ih.mono (ℱ₁.mono (Nat.le_succ k)) le_rfl
    have hset : MeasurableSet[ℱ₁ (k + 1)] {ω₁ | I k ω₁ = 1} :=
      (h.adapted k).measurable (measurableSet_singleton 1)
    have h2 : Measurable[ℱ₁ (k + 1)] (fun ω₁ ↦ if I k ω₁ = 1 then (1 : ℕ) else 0) :=
      Measurable.ite hset measurable_const measurable_const
    exact h1.add h2

lemma measurable_natNonZeroCount (h : IsDelayedERWWithMemory p₁ 0 r mem ℱ₁ I P₁) (k : ℕ) :
    Measurable (natNonZeroCount I k) :=
  (measurable_natNonZeroCount_filtration h k).mono (ℱ₁.le k) le_rfl

end ZeroIndicator

/-! ## Section 2: Coupled Step Process and Law Transfer -/

section SignZeroCoupling

/-- The coupled step process `Z_k(ω₁, ω₂) = I_k(ω₁) * Y_{N_k^*(ω₁)}(ω₂)` on the product space. -/
noncomputable def coupledStep {Ω₁ Ω₂ : Type*} (I : ℕ → Ω₁ → ℝ) (Y : ℕ → Ω₂ → ℝ)
    (k : ℕ) (ω : Ω₁ × Ω₂) : ℝ :=
  I k ω.1 * Y (natNonZeroCount I k ω.1) ω.2

lemma coupledStep_def {Ω₁ Ω₂ : Type*} (I : ℕ → Ω₁ → ℝ) (Y : ℕ → Ω₂ → ℝ)
    (k : ℕ) (ω : Ω₁ × Ω₂) :
    coupledStep I Y k ω = I k ω.1 * Y (natNonZeroCount I k ω.1) ω.2 := by rfl

/-- Deterministic pathwise partial-sum identity whenever `I j ω.1 ∈ {0, 1}` for all `j < m`. -/
lemma partialSum_coupledStep_of_zero_one {Ω₁ Ω₂ : Type*} (I : ℕ → Ω₁ → ℝ) (Y : ℕ → Ω₂ → ℝ)
    {m : ℕ} {ω : Ω₁ × Ω₂} (hI : ∀ k < m, I k ω.1 = 0 ∨ I k ω.1 = 1) :
    partialSum (coupledStep I Y) m ω = partialSum Y (natNonZeroCount I m ω.1) ω.2 := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    rw [partialSum_succ, ih (fun k hk ↦ hI k (Nat.lt_succ_of_lt hk)), natNonZeroCount_succ,
      coupledStep_def]
    rcases hI m (Nat.lt_succ_self m) with h0 | h1
    · have hne : (0 : ℝ) ≠ 1 := by norm_num
      simp [h0, hne]
    · simp [h1, partialSum_succ]

/-- Almost-sure pathwise identity `S_m(Z) = S_{N_m^*}(Y)` on the product space `P₁.prod P₂`. -/
theorem partialSum_coupledStep_ae_eq
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {p₁ r : ℝ} {mem : ℕ → Finset ℕ} {ℱ₁ : Filtration ℕ mΩ₁}
    {I : ℕ → Ω₁ → ℝ} (Y : ℕ → Ω₂ → ℝ)
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁]
    (h₁ : IsDelayedERWWithMemory p₁ 0 r mem ℱ₁ I P₁) (m : ℕ) :
    ∀ᵐ ω ∂(P₁.prod P₂),
      partialSum (coupledStep I Y) m ω = partialSum Y (natNonZeroCount I m ω.1) ω.2 := by
  have hall₁ : ∀ᵐ ω₁ ∂P₁, ∀ k ∈ Finset.range m, I k ω₁ = 0 ∨ I k ω₁ = 1 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ h₁.ae_values_zero_one k
  have hall := (Measure.quasiMeasurePreserving_fst (μ := P₁) (ν := P₂)).ae hall₁
  filter_upwards [hall] with ω hω
  exact partialSum_coupledStep_of_zero_one I Y fun k hk ↦ hω k (Finset.mem_range.mpr hk)

private noncomputable def coupledPrefix {Ω₁ Ω₂ : Type*} (I : ℕ → Ω₁ → ℝ) (Y : ℕ → Ω₂ → ℝ)
    (k : ℕ) (ω : Ω₁ × Ω₂) : (Fin k → ℝ) × (Fin k → ℝ) :=
  (fun j : Fin k ↦ I j.val ω.1, fun j : Fin k ↦ coupledStep I Y j.val ω)

private noncomputable def binaryFinset (k : ℕ) : Finset (Fin k → ℝ) :=
  Fintype.piFinset fun _ : Fin k ↦ ({0, 1} : Finset ℝ)

private noncomputable def trinaryFinset (k : ℕ) : Finset (Fin k → ℝ) :=
  Fintype.piFinset fun _ : Fin k ↦ ({1, -1, 0} : Finset ℝ)

private lemma mem_binaryFinset_iff {k : ℕ} {u : Fin k → ℝ} :
    u ∈ binaryFinset k ↔ ∀ j : Fin k, u j = 0 ∨ u j = 1 := by
  simp [binaryFinset, Fintype.mem_piFinset]

private lemma mem_trinaryFinset_iff {k : ℕ} {v : Fin k → ℝ} :
    v ∈ trinaryFinset k ↔ ∀ j : Fin k, v j = 1 ∨ v j = -1 ∨ v j = 0 := by
  simp [trinaryFinset, Fintype.mem_piFinset]

private lemma natNonZeroCount_eq_filter_card {Ω₁ : Type*} {I : ℕ → Ω₁ → ℝ} {k : ℕ}
    {u : Fin k → ℝ} {ω₁ : Ω₁} (hω : ∀ j : Fin k, I j.val ω₁ = u j) {m : ℕ} (hm : m ≤ k)
    [DecidablePred (fun i : Fin k ↦ i.val < m ∧ u i = 1)] :
    natNonZeroCount I m ω₁ =
      (Finset.univ.filter (fun i : Fin k ↦ i.val < m ∧ u i = 1)).card := by
  classical
  rw [natNonZeroCount_def]
  refine Finset.card_bij (fun j hj ↦ ⟨j, lt_of_lt_of_le (Finset.mem_range.mp
      (Finset.mem_filter.mp hj).1) hm⟩) ?_ ?_ ?_
  · intro j hj
    have hjm : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj1 : I j ω₁ = 1 := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hjm, by rw [← hω ⟨j, lt_of_lt_of_le hjm hm⟩]; exact hj1⟩
  · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, ?_⟩, rfl⟩
    rw [hω i, hi.2]

private lemma setIntegral_comap_eq_sum_fibers
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω}
    {φ : Ω → β} (hφ : Measurable φ) {F : Finset β}
    (hF : ∀ᵐ ω ∂P, φ ω ∈ (F : Set β)) {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P)
    (hfib : ∀ c ∈ F, ∫ ω in φ ⁻¹' {c}, f ω ∂P = ∫ ω in φ ⁻¹' {c}, g ω ∂P)
    {s : Set Ω} (hs : MeasurableSet[MeasurableSpace.comap φ inferInstance] s) :
    ∫ ω in s, f ω ∂P = ∫ ω in s, g ω ∂P := by
  classical
  rcases hs with ⟨E, hE, rfl⟩
  let S : Finset β := F.filter (· ∈ E)
  have hmeas_c : ∀ c : β, MeasurableSet (φ ⁻¹' {c}) := fun c ↦ hφ (measurableSet_singleton c)
  have hdisj : Set.PairwiseDisjoint (S : Set β) (fun c ↦ φ ⁻¹' {c}) := fun c₁ _ c₂ _ hne ↦
    (Set.disjoint_singleton.mpr hne).preimage φ
  have hae_eq : (φ ⁻¹' E : Set Ω) =ᵐ[P] ⋃ c ∈ S, φ ⁻¹' {c} := by
    filter_upwards [hF] with ω hω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, S, Finset.mem_filter,
      Finset.mem_coe] at hω ⊢
    constructor
    · intro hmem; exact ⟨φ ω, ⟨hω, hmem⟩, rfl⟩
    · rintro ⟨c, ⟨_, hcE⟩, rfl⟩; exact hcE
  rw [setIntegral_congr_set hae_eq, setIntegral_congr_set hae_eq,
    integral_biUnion_finset S (fun c _ ↦ hmeas_c c) hdisj (fun c _ ↦ hf.integrableOn),
    integral_biUnion_finset S (fun c _ ↦ hmeas_c c) hdisj (fun c _ ↦ hg.integrableOn)]
  exact Finset.sum_congr rfl fun c hc ↦ hfib c (Finset.mem_filter.mp hc).1

/-- On the product probability space `P₁.prod P₂`, the coupled process `coupledStep I Y` is a
full-memory delayed elephant random walk with parameters `(p, q, r)` relative to its natural
filtration with the indicator sequence `I`. -/
theorem exists_filtration_isDelayedERWWithMemory_coupledStep
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {p q r : ℝ} {ℱ₁ : Filtration ℕ mΩ₁} {ℱ₂ : Filtration ℕ mΩ₂}
    {I : ℕ → Ω₁ → ℝ} {Y : ℕ → Ω₂ → ℝ}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hpqr : p + q + r = 1) (hpq : 0 < p + q)
    (h₁ : IsDelayedERWWithMemory (1 - r) 0 r fullMem ℱ₁ I P₁)
    (h₂ : IsERWWithMemory (p / (p + q)) fullMem ℱ₂ Y P₂) :
    ∃ ℋ : Filtration ℕ (mΩ₁.prod mΩ₂),
      IsDelayedERWWithMemory p q r fullMem ℋ (coupledStep I Y) (P₁.prod P₂) := by
  classical
  let P : Measure (Ω₁ × Ω₂) := P₁.prod P₂
  let Z : ℕ → Ω₁ × Ω₂ → ℝ := coupledStep I Y
  let φ : (k : ℕ) → Ω₁ × Ω₂ → (Fin k → ℝ) × (Fin k → ℝ) := coupledPrefix I Y
  have hZ_meas : ∀ k, Measurable (Z k) := by
    intro k
    have heq : Z k = fun ω ↦ ∑ d ∈ Finset.range (k + 1),
        (if natNonZeroCount I k ω.1 = d then I k ω.1 else 0) * Y d ω.2 := by
      ext ω
      rw [Finset.sum_eq_single (natNonZeroCount I k ω.1)]
      · simp [Z, coupledStep]
      · intro d _ hd; simp [hd.symm]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (natNonZeroCount_le I k ω.1)))).elim
    rw [heq]
    refine Finset.measurable_sum (Finset.range (k + 1)) fun d _ ↦ ?_
    have hset : MeasurableSet {ω : Ω₁ × Ω₂ | natNonZeroCount I k ω.1 = d} :=
      ((measurable_natNonZeroCount h₁ k).comp measurable_fst) (measurableSet_singleton d)
    have hleft : Measurable (fun ω : Ω₁ × Ω₂ ↦
        if natNonZeroCount I k ω.1 = d then I k ω.1 else 0) :=
      Measurable.ite hset ((h₁.stronglyMeasurable_step k).measurable.comp measurable_fst)
        measurable_const
    exact hleft.mul ((h₂.stronglyMeasurable_step d).measurable.comp measurable_snd)
  have hφ_meas : ∀ k, Measurable (φ k) := fun k ↦
    (Measurable.of_eval fun j : Fin k ↦
        (h₁.stronglyMeasurable_step j.val).measurable.comp measurable_fst).prodMk
      (Measurable.of_eval fun j : Fin k ↦ hZ_meas j.val)
  let ℋ : Filtration ℕ (mΩ₁.prod mΩ₂) :=
    { seq := fun k ↦ MeasurableSpace.comap (φ k) inferInstance
      mono' := fun k n hkn ↦ by
        dsimp only
        let proj : (Fin n → ℝ) × (Fin n → ℝ) → (Fin k → ℝ) × (Fin k → ℝ) :=
          fun uv ↦ (fun j : Fin k ↦ uv.1 (Fin.castLE hkn j),
            fun j : Fin k ↦ uv.2 (Fin.castLE hkn j))
        have hproj : Measurable proj :=
          (Measurable.of_eval fun j : Fin k ↦
              (measurable_pi_apply (Fin.castLE hkn j)).comp measurable_fst).prodMk
            (Measurable.of_eval fun j : Fin k ↦
              (measurable_pi_apply (Fin.castLE hkn j)).comp measurable_snd)
        have hcomp : φ k = proj ∘ φ n := by ext ω j <;> rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hproj.comap_le
      le' := fun k ↦ (hφ_meas k).comap_le }
  have hZ_ad : ∀ k, StronglyMeasurable[ℋ (k + 1)] (Z k) := by
    intro k
    have heq : Z k = (fun uv : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) ↦ uv.2 (Fin.last k)) ∘
        φ (k + 1) := by ext ω; rfl
    rw [heq]
    have hm : Measurable (fun uv : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) ↦ uv.2 (Fin.last k)) :=
      (measurable_pi_apply (Fin.last k)).comp measurable_snd
    exact (hm.comp (Measurable.of_comap_le (m₁ := ℋ (k + 1)) le_rfl)).stronglyMeasurable
  have hZ_ae : ∀ k, ∀ᵐ ω ∂P, Z k ω = 1 ∨ Z k ω = -1 ∨ Z k ω = 0 := by
    intro k
    have hI_ae := (Measure.quasiMeasurePreserving_fst (μ := P₁) (ν := P₂)).ae
      (h₁.ae_values_zero_one k)
    have hY_ae₂ : ∀ᵐ ω₂ ∂P₂, ∀ d ∈ Finset.range (k + 1), Y d ω₂ = 1 ∨ Y d ω₂ = -1 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun d _ ↦ h₂.ae_values_pm_one d
    have hY_ae := (Measure.quasiMeasurePreserving_snd (μ := P₁) (ν := P₂)).ae hY_ae₂
    filter_upwards [hI_ae, hY_ae] with ω hI hY
    have hd : natNonZeroCount I k ω.1 ∈ Finset.range (k + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (natNonZeroCount_le I k ω.1))
    rcases hI with h | h <;> rcases hY _ hd with hy | hy <;> simp [Z, coupledStep, h, hy]
  have hZ_int : ∀ k, Integrable (Z k) P := fun k ↦ by
    refine Integrable.of_bound (hZ_meas k).aestronglyMeasurable 1 ?_
    filter_upwards [hZ_ae k] with ω hω
    rcases hω with h | h | h <;> simp [h]
  have hZ2_int : ∀ k, Integrable (fun ω ↦ Z k ω ^ 2) P := fun k ↦ by
    refine Integrable.of_bound ((hZ_meas k).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hZ_ae k] with ω hω
    rcases hω with h | h | h <;> norm_num [h]
  have hpq_ne : p + q ≠ 0 := ne_of_gt hpq
  have h1r : 1 - r = p + q := by linarith
  have h_int0 : ∫ ω, Z 0 ω ∂P = p - q := by
    have hZ0 : Z 0 = fun ω ↦ I 0 ω.1 * Y 0 ω.2 := by ext ω; simp [Z, coupledStep]
    rw [hZ0]; dsimp only [P]
    rw [integral_prod_mul, h₁.integral_zero, h₂.integral_zero, h1r]
    field_simp [hpq_ne]; ring
  have h_int0_sq : ∫ ω, Z 0 ω ^ 2 ∂P = p + q := by
    have hZ0 : (fun ω ↦ Z 0 ω ^ 2) = fun ω ↦ I 0 ω.1 ^ 2 * Y 0 ω.2 ^ 2 := by
      ext ω; simp [Z, coupledStep, mul_pow]
    rw [hZ0]; dsimp only [P]
    rw [integral_prod_mul (fun ω₁ ↦ I 0 ω₁ ^ 2) (fun ω₂ ↦ Y 0 ω₂ ^ 2),
      h₁.integral_sq_zero, h₂.integral_sq_zero, h1r]
    ring
  have hφ_ae : ∀ k, ∀ᵐ ω ∂P, φ k ω ∈ ((binaryFinset k ×ˢ trinaryFinset k : Finset _) : Set _) := by
    intro k
    have hI_ae₁ : ∀ᵐ ω₁ ∂P₁, ∀ j : Fin k, I j.val ω₁ = 0 ∨ I j.val ω₁ = 1 :=
      ae_all_iff.mpr fun j ↦ h₁.ae_values_zero_one j.val
    have hI_ae := (Measure.quasiMeasurePreserving_fst (μ := P₁) (ν := P₂)).ae hI_ae₁
    have hZ_all : ∀ᵐ ω ∂P, ∀ j : Fin k, Z j.val ω = 1 ∨ Z j.val ω = -1 ∨ Z j.val ω = 0 :=
      ae_all_iff.mpr fun j ↦ hZ_ae j.val
    filter_upwards [hI_ae, hZ_all] with ω hI hZω
    simp only [Finset.mem_coe, Finset.mem_product, mem_binaryFinset_iff, mem_trinaryFinset_iff]
    exact ⟨hI, hZω⟩
  have hfib_eq : ∀ (k : ℕ) (hk : 1 ≤ k) (u : Fin k → ℝ) (v : Fin k → ℝ),
      u ∈ binaryFinset k → v ∈ trinaryFinset k →
      (∫ ω in φ k ⁻¹' {(u, v)}, Z k ω ∂P =
        ∫ ω in φ k ⁻¹' {(u, v)}, (p - q) * partialSum Z k ω / (k : ℝ) ∂P) ∧
      (∫ ω in φ k ⁻¹' {(u, v)}, Z k ω ^ 2 ∂P =
        ∫ ω in φ k ⁻¹' {(u, v)}, (p + q) * nonZeroCount Z k ω / (k : ℝ) ∂P) := by
    intro k hk u v hu _
    have hu_val : ∀ j : Fin k, u j = 0 ∨ u j = 1 := mem_binaryFinset_iff.mp hu
    by_cases hcompat : ∀ j : Fin k, u j = 0 → v j = 0
    · let d : Fin k → ℕ :=
        fun j ↦ (Finset.univ.filter (fun i : Fin k ↦ i.val < j.val ∧ u i = 1)).card
      let D : ℕ := (Finset.univ.filter (fun i : Fin k ↦ u i = 1)).card
      let A : Set Ω₁ := {ω₁ | ∀ j : Fin k, I j.val ω₁ = u j}
      let B : Set Ω₂ := {ω₂ | ∀ j : Fin k, u j = 1 → Y (d j) ω₂ = v j}
      have hA_F : MeasurableSet[ℱ₁ k] A := by
        have hA_eq : A = ⋂ j : Fin k, (I j.val) ⁻¹' {u j} := by ext ω₁; simp [A]
        rw [hA_eq]
        exact MeasurableSet.iInter fun j ↦
          (h₁.stronglyMeasurable_step_le j.isLt).measurable (measurableSet_singleton _)
      have hA_meas : MeasurableSet A := ℱ₁.le k A hA_F
      have hd_lt : ∀ j : Fin k, u j = 1 → d j < D := by
        intro j hj
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.2
        · intro heq
          have hj_in : j ∈ Finset.univ.filter (fun i : Fin k ↦ u i = 1) := by simp [hj]
          rw [← heq] at hj_in
          simp at hj_in
      have hB_F : MeasurableSet[ℱ₂ D] B := by
        have hB_eq : B = ⋂ j : Fin k, if u j = 1 then (Y (d j)) ⁻¹' {v j} else Set.univ := by
          ext ω₂; simp only [B, Set.mem_ofPred_eq, Set.mem_iInter]
          refine forall_congr' fun j ↦ ?_
          split_ifs with hj <;> simp [hj]
        rw [hB_eq]
        refine MeasurableSet.iInter fun j ↦ ?_
        split_ifs with hj
        · exact (h₂.stronglyMeasurable_step_le (hd_lt j hj)).measurable (measurableSet_singleton _)
        · exact MeasurableSet.univ
      have hB_meas : MeasurableSet B := ℱ₂.le D B hB_F
      have hpre_eq : φ k ⁻¹' {(u, v)} = A ×ˢ B := by
        ext ⟨ω₁, ω₂⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff,
          Set.mem_prod, A, B, Set.mem_ofPred_eq, φ, coupledPrefix]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun j hj ↦ ?_⟩
          have hcnt := natNonZeroCount_eq_filter_card h1 (le_of_lt j.isLt)
          have hstep := h2 j
          rw [coupledStep_def, h1 j, hj, one_mul, hcnt] at hstep
          exact hstep
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun j ↦ ?_⟩
          have hcnt := natNonZeroCount_eq_filter_card h1 (le_of_lt j.isLt)
          rw [coupledStep_def, h1 j, hcnt]
          rcases hu_val j with h0 | h1j
          · rw [h0, zero_mul, hcompat j h0]
          · rw [h1j, one_mul, h2 j h1j]
      have hD_cnt : ∀ ω₁ ∈ A, natNonZeroCount I k ω₁ = D := by
        intro ω₁ hω₁
        have hcnt := natNonZeroCount_eq_filter_card hω₁ le_rfl
        rw [hcnt]
        congr 1; ext i; simp
      have hsum_I : ∀ ω₁ ∈ A, ∑ j ∈ Finset.range k, I j ω₁ = (D : ℝ) := by
        intro ω₁ hω₁
        rw [← Fin.sum_univ_eq_sum_range]
        calc ∑ j : Fin k, I j.val ω₁
            = ∑ j : Fin k, u j := Finset.sum_congr rfl fun j _ ↦ hω₁ j
          _ = ∑ j : Fin k, (if u j = 1 then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun j _ ↦ by rcases hu_val j with h | h <;> simp [h]
          _ = (D : ℝ) := by rw [Finset.sum_boole]
      have hsum_I2 : ∀ ω₁ ∈ A, ∑ j ∈ Finset.range k, I j ω₁ ^ 2 = (D : ℝ) := by
        intro ω₁ hω₁
        rw [← hsum_I ω₁ hω₁]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < k := Finset.mem_range.mp hj
        rw [hω₁ ⟨j, hj'⟩]
        rcases hu_val ⟨j, hj'⟩ with h | h <;> simp [h]
      have hint_I : ∫ ω₁ in A, I k ω₁ ∂P₁ = P₁.real A * ((1 - r) * (D : ℝ) / (k : ℝ)) := by
        calc ∫ ω₁ in A, I k ω₁ ∂P₁
            = ∫ ω₁ in A, P₁[I k | ℱ₁ k] ω₁ ∂P₁ :=
              (setIntegral_condExp (ℱ₁.le k) (h₁.integrable_step k) hA_F).symm
          _ = ∫ _ω₁ in A, ((1 - r) * (D : ℝ) / (k : ℝ)) ∂P₁ := by
              refine setIntegral_congr_ae hA_meas ?_
              filter_upwards [h₁.condExp_step k hk] with ω₁ hω₁ hωA
              rw [hω₁, fullMem_def, Finset.card_range, hsum_I ω₁ hωA]; ring
          _ = P₁.real A * ((1 - r) * (D : ℝ) / (k : ℝ)) := by rw [setIntegral_const, smul_eq_mul]
      have hint_I2 : ∫ ω₁ in A, I k ω₁ ^ 2 ∂P₁ = P₁.real A * ((1 - r) * (D : ℝ) / (k : ℝ)) := by
        calc ∫ ω₁ in A, I k ω₁ ^ 2 ∂P₁
            = ∫ ω₁ in A, P₁[fun ω ↦ I k ω ^ 2 | ℱ₁ k] ω₁ ∂P₁ :=
              (setIntegral_condExp (ℱ₁.le k) (h₁.integrable_step_sq k) hA_F).symm
          _ = ∫ _ω₁ in A, ((1 - r) * (D : ℝ) / (k : ℝ)) ∂P₁ := by
              refine setIntegral_congr_ae hA_meas ?_
              filter_upwards [h₁.condExp_step_sq k hk] with ω₁ hω₁ hωA
              rw [hω₁, fullMem_def, Finset.card_range, hsum_I2 ω₁ hωA]; ring
          _ = P₁.real A * ((1 - r) * (D : ℝ) / (k : ℝ)) := by rw [setIntegral_const, smul_eq_mul]
      have hP_AB : P.real (A ×ˢ B) = P₁.real A * P₂.real B := by
        simp [P, measureReal_def, Measure.prod_prod]
      have hpart_Z : ∀ ω ∈ A ×ˢ B, partialSum Z k ω = ∑ j : Fin k, v j := by
        intro ω hω
        rw [← hpre_eq] at hω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff, φ,
          coupledPrefix] at hω
        rw [partialSum_def, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ hω.2 j
      rw [hpre_eq]
      constructor
      · have hZ_on : ∀ ω ∈ A ×ˢ B, Z k ω = I k ω.1 * Y D ω.2 := fun ω hω ↦ by
          dsimp only [Z]; rw [coupledStep_def, hD_cnt ω.1 hω.1]
        rw [setIntegral_congr_fun (hA_meas.prod hB_meas) hZ_on]
        dsimp only [P]
        rw [setIntegral_prod_mul, hint_I,
          setIntegral_congr_fun (hA_meas.prod hB_meas) (fun ω hω ↦ by rw [hpart_Z ω hω]),
          setIntegral_const, smul_eq_mul, hP_AB]
        rcases Nat.eq_zero_or_pos D with hD0 | hDpos
        · have hv0 : ∑ j : Fin k, v j = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ hcompat j ?_
            rcases hu_val j with h0 | h1
            · exact h0
            · exfalso
              have hmem : j ∈ Finset.univ.filter (fun i : Fin k ↦ u i = 1) := by simp [h1]
              have hpos : 0 < D := Finset.card_pos.mpr ⟨j, hmem⟩
              omega
          simp [hD0, hv0]
        · rcases A.eq_empty_or_nonempty with hAe | ⟨ω₁₀, hω₁₀⟩
          · simp [hAe]
          · have hsum_Y : ∀ ω₂ ∈ B, ∑ j ∈ Finset.range D, Y j ω₂ = ∑ j : Fin k, v j := by
              intro ω₂ hω₂
              have hpair : (ω₁₀, ω₂) ∈ A ×ˢ B := ⟨hω₁₀, hω₂⟩
              have h1 := partialSum_coupledStep_of_zero_one I Y (m := k) (ω := (ω₁₀, ω₂))
                (fun j hj ↦ by rw [hω₁₀ ⟨j, hj⟩]; exact hu_val ⟨j, hj⟩)
              rw [hD_cnt ω₁₀ hω₁₀, hpart_Z (ω₁₀, ω₂) hpair, partialSum_def] at h1
              exact h1.symm
            have hint_Y : ∫ ω₂ in B, Y D ω₂ ∂P₂ =
                P₂.real B * ((p / (p + q) - (1 - p / (p + q))) * (∑ j : Fin k, v j) / (D : ℝ)) := by
              calc ∫ ω₂ in B, Y D ω₂ ∂P₂
                  = ∫ ω₂ in B, P₂[Y D | ℱ₂ D] ω₂ ∂P₂ :=
                    (setIntegral_condExp (ℱ₂.le D) (h₂.integrable_step D) hB_F).symm
                _ = ∫ _ω₂ in B, ((p / (p + q) - (1 - p / (p + q))) *
                      (∑ j : Fin k, v j) / (D : ℝ)) ∂P₂ := by
                    refine setIntegral_congr_ae hB_meas ?_
                    filter_upwards [h₂.condExp_step D hDpos] with ω₂ hω₂ hωB
                    rw [hω₂, fullMem_def, Finset.card_range, hsum_Y ω₂ hωB]
                _ = P₂.real B * ((p / (p + q) - (1 - p / (p + q))) *
                      (∑ j : Fin k, v j) / (D : ℝ)) := by rw [setIntegral_const, smul_eq_mul]
            rw [hint_Y, h1r]
            have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hpq_ne, hD_ne, hk_ne]; ring
      · have hZ2_on : ∀ ω ∈ A ×ˢ B, Z k ω ^ 2 = I k ω.1 ^ 2 * Y D ω.2 ^ 2 := fun ω hω ↦ by
          dsimp only [Z]; rw [coupledStep_def, hD_cnt ω.1 hω.1, mul_pow]
        have hint_Y2 : ∫ ω₂ in B, Y D ω₂ ^ 2 ∂P₂ = P₂.real B := by
          calc ∫ ω₂ in B, Y D ω₂ ^ 2 ∂P₂
              = ∫ _ω₂ in B, (1 : ℝ) ∂P₂ :=
                setIntegral_congr_ae hB_meas
                  ((h₂.ae_sq_eq_one D).mono fun ω₂ hω₂ _ ↦ hω₂)
            _ = P₂.real B := by simp
        have hY_all : ∀ᵐ ω ∂P, ∀ d ∈ Finset.range k, Y d ω.2 ^ 2 = 1 :=
          (Measure.quasiMeasurePreserving_snd (μ := P₁) (ν := P₂)).ae
            ((ae_ball_iff (Finset.countable_toSet _)).mpr fun d _ ↦ h₂.ae_sq_eq_one d)
        have hnz_ae : ∀ᵐ ω ∂P, ω ∈ A ×ˢ B → nonZeroCount Z k ω = (D : ℝ) := by
          filter_upwards [hY_all] with ω hY hω
          rw [nonZeroCount_def, ← hsum_I2 ω.1 hω.1]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlt : j < k := Finset.mem_range.mp hj
          have hcnt_lt : natNonZeroCount I j ω.1 < k :=
            lt_of_le_of_lt (natNonZeroCount_le I j ω.1) hjlt
          dsimp only [Z]
          rw [coupledStep_def, mul_pow, hY _ (Finset.mem_range.mpr hcnt_lt), mul_one]
        rw [setIntegral_congr_fun (hA_meas.prod hB_meas) hZ2_on]
        dsimp only [P]
        rw [setIntegral_prod_mul (fun ω₁ ↦ I k ω₁ ^ 2) (fun ω₂ ↦ Y D ω₂ ^ 2), hint_I2, hint_Y2,
          setIntegral_congr_ae (hA_meas.prod hB_meas)
            (hnz_ae.mono fun ω hω hAB ↦ by rw [hω hAB]),
          setIntegral_const, smul_eq_mul, hP_AB, h1r]
        ring
    · push Not at hcompat
      rcases hcompat with ⟨j, hj0, hjv⟩
      have hempty : φ k ⁻¹' {(u, v)} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff,
          Set.mem_empty_iff_false, iff_false, not_and, φ, coupledPrefix]
        intro h1 h2
        have hstep := h2 j
        rw [coupledStep_def, h1 j, hj0, zero_mul] at hstep
        exact hjv hstep.symm
      simp [hempty]
  refine ⟨ℋ, ⟨hp, hq, hr, hpqr, fun k _ ↦ fullMem_subset_range k, fun _ hk ↦ fullMem_nonempty hk,
    hZ_ad, hZ_ae, h_int0, h_int0_sq, ?_, ?_⟩⟩
  · intro k hk
    let g : Ω₁ × Ω₂ → ℝ := fun ω ↦ (p - q) * (∑ j ∈ fullMem k, Z j ω) / ((fullMem k).card : ℝ)
    have hg_sm : StronglyMeasurable[ℋ k] g := by
      have hsum : StronglyMeasurable[ℋ k] (fun ω ↦ ∑ j ∈ Finset.range k, Z j ω) := by
        have heq : (fun ω ↦ ∑ j ∈ Finset.range k, Z j ω) = ∑ j ∈ Finset.range k, Z j := by
          ext ω; simp
        rw [heq]
        exact Finset.stronglyMeasurable_sum (Finset.range k) fun j hj ↦
          (hZ_ad j).mono (ℋ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
      simpa only [g, fullMem_def, div_eq_mul_inv] using (hsum.const_mul (p - q)).mul_const _
    have hg_int : Integrable g P := by
      have hsum : Integrable (fun ω ↦ ∑ j ∈ Finset.range k, Z j ω) P := by
        have heq : (fun ω ↦ ∑ j ∈ Finset.range k, Z j ω) = ∑ j ∈ Finset.range k, Z j := by
          ext ω; simp
        rw [heq]; exact integrable_finsetSum' (Finset.range k) fun j _ ↦ hZ_int j
      simpa only [g, fullMem_def] using (hsum.const_mul (p - q)).div_const _
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℋ.le k) (hZ_int k)
      (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
    exact (setIntegral_comap_eq_sum_fibers (hφ_meas k) (hφ_ae k) (hZ_int k) hg_int
      (fun c hc ↦ by
        rcases Finset.mem_product.mp hc with ⟨hu, hv⟩
        simpa only [g, fullMem_def, Finset.card_range, partialSum_def] using
          (hfib_eq k hk c.1 c.2 hu hv).1) hs).symm
  · intro k hk
    let g : Ω₁ × Ω₂ → ℝ :=
      fun ω ↦ (p + q) * (∑ j ∈ fullMem k, Z j ω ^ 2) / ((fullMem k).card : ℝ)
    have hg_sm : StronglyMeasurable[ℋ k] g := by
      have hsum : StronglyMeasurable[ℋ k] (fun ω ↦ ∑ j ∈ Finset.range k, Z j ω ^ 2) := by
        have heq : (fun ω ↦ ∑ j ∈ Finset.range k, Z j ω ^ 2) =
            ∑ j ∈ Finset.range k, fun ω ↦ Z j ω ^ 2 := by ext ω; simp
        rw [heq]
        exact Finset.stronglyMeasurable_sum (Finset.range k) fun j hj ↦
          ((hZ_ad j).mono (ℋ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))).pow 2
      simpa only [g, fullMem_def, div_eq_mul_inv] using (hsum.const_mul (p + q)).mul_const _
    have hg_int : Integrable g P := by
      have hsum : Integrable (fun ω ↦ ∑ j ∈ Finset.range k, Z j ω ^ 2) P := by
        have heq : (fun ω ↦ ∑ j ∈ Finset.range k, Z j ω ^ 2) =
            ∑ j ∈ Finset.range k, fun ω ↦ Z j ω ^ 2 := by ext ω; simp
        rw [heq]; exact integrable_finsetSum' (Finset.range k) fun j _ ↦ hZ2_int j
      simpa only [g, fullMem_def] using (hsum.const_mul (p + q)).div_const _
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℋ.le k) (hZ2_int k)
      (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
    exact (setIntegral_comap_eq_sum_fibers (hφ_meas k) (hφ_ae k) (hZ2_int k) hg_int
      (fun c hc ↦ by
        rcases Finset.mem_product.mp hc with ⟨hu, hv⟩
        simpa only [g, fullMem_def, Finset.card_range, nonZeroCount_def] using
          (hfib_eq k hk c.1 c.2 hu hv).2) hs).symm

/-- Distributional transfer for full-memory delayed ERWs: for any full-memory delayed ERW `X` with
parameters `(p, q, r)` (`p + q > 0`), the partial sum `partialSum X m` has the exact same law as
`partialSum Y (natNonZeroCount I m)` on the product space `P₁.prod P₂`. -/
theorem identDistrib_partialSum_coupledStep
    {Ω Ω₁ Ω₂ : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {ℱ₁ : Filtration ℕ mΩ₁} {ℱ₂ : Filtration ℕ mΩ₂}
    {X : ℕ → Ω → ℝ} {I : ℕ → Ω₁ → ℝ} {Y : ℕ → Ω₂ → ℝ}
    {P : Measure Ω} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hpq : 0 < p + q)
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P)
    (h₁ : IsDelayedERWWithMemory (1 - r) 0 r fullMem ℱ₁ I P₁)
    (h₂ : IsERWWithMemory (p / (p + q)) fullMem ℱ₂ Y P₂) (m : ℕ) :
    IdentDistrib (partialSum X m)
      (fun ω : Ω₁ × Ω₂ ↦ partialSum Y (natNonZeroCount I m ω.1) ω.2) P (P₁.prod P₂) := by
  obtain ⟨ℋ, hℋ⟩ := exists_filtration_isDelayedERWWithMemory_coupledStep h.hp h.hq h.hr h.hpqr
    hpq h₁ h₂
  have h1 : IdentDistrib (partialSum X m) (partialSum (coupledStep I Y) m) P (P₁.prod P₂) :=
    identDistrib_partialSum_of_eq_mem h hℋ fun _ _ _ ↦ rfl
  have h2 : IdentDistrib (partialSum (coupledStep I Y) m)
      (fun ω : Ω₁ × Ω₂ ↦ partialSum Y (natNonZeroCount I m ω.1) ω.2) (P₁.prod P₂) (P₁.prod P₂) :=
    IdentDistrib.of_ae_eq
      ((hℋ.stronglyMeasurable_partialSum m).mono (ℋ.le m)).aemeasurable
      (partialSum_coupledStep_ae_eq Y h₁ m)
  exact h1.trans h2

end SignZeroCoupling

/-! ## Section 3: Random-Index Scale-Mixture Convergence via Characteristic Functions -/

section RandomIndexScaleMixture

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have h1 : Integrable (fun ω ↦ |f ω|) P := (hf.integrable one_le_two).abs
  have h2 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  let m : ℝ := ∫ ω, |f ω| ∂P
  have hnonneg : 0 ≤ ∫ ω, (|f ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (|f ω| - m) ^ 2) = fun ω ↦ (f ω ^ 2 - (2 * m) * |f ω|) + m ^ 2 := by
    ext ω; rw [sub_sq, sq_abs]; ring
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - (2 * m) * |f ω|) P := h2.sub (h1.const_mul (2 * m))
  rw [hexp, integral_add hsub (integrable_const (m ^ 2)),
    integral_sub h2 (h1.const_mul (2 * m)), integral_const_mul, integral_const] at hnonneg
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hnonneg
  have hsq : m ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma norm_exp_I_mul_sub_exp_I_mul_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hfac : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_mul_I]
  simp only [Complex.ofReal_im, neg_zero, Real.exp_zero, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

private lemma continuous_exp_mul_I (u : ℝ) :
    Continuous (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) :=
  Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)

private lemma norm_charFun_sub_le {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {X : Ω₂ → ℝ} (hX : MemLp X 2 P₂) (a b : ℝ) :
    ‖(∫ ω₂, Complex.exp (((a * X ω₂ : ℝ) : ℂ) * Complex.I) ∂P₂) -
      (∫ ω₂, Complex.exp (((b * X ω₂ : ℝ) : ℂ) * Complex.I) ∂P₂)‖ ≤
      |a - b| * Real.sqrt (∫ ω₂, X ω₂ ^ 2 ∂P₂) := by
  have hint : ∀ c : ℝ, Integrable (fun ω₂ ↦ Complex.exp (((c * X ω₂ : ℝ) : ℂ) * Complex.I)) P₂ := by
    intro c
    have hc : Continuous (fun x : ℝ ↦ Complex.exp (((c * x : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const_mul c)).mul continuous_const)
    refine Integrable.of_bound
      (hc.comp_aestronglyMeasurable hX.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω₂ ↦ ?_)
    rw [Complex.norm_exp_mul_I]; simp
  rw [← integral_sub (hint a) (hint b)]
  calc ‖∫ ω₂, (Complex.exp (((a * X ω₂ : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((b * X ω₂ : ℝ) : ℂ) * Complex.I)) ∂P₂‖
      ≤ ∫ ω₂, ‖Complex.exp (((a * X ω₂ : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((b * X ω₂ : ℝ) : ℂ) * Complex.I)‖ ∂P₂ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω₂, |(a - b) * X ω₂| ∂P₂ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((hX.integrable one_le_two).abs.const_mul |a - b|).congr
            (Filter.Eventually.of_forall fun ω₂ ↦ (abs_mul (a - b) (X ω₂)).symm))
          (Filter.Eventually.of_forall fun ω₂ ↦ ?_)
        have hsub : a * X ω₂ - b * X ω₂ = (a - b) * X ω₂ := by ring
        simpa only [hsub] using norm_exp_I_mul_sub_exp_I_mul_le (a * X ω₂) (b * X ω₂)
    _ = |a - b| * ∫ ω₂, |X ω₂| ∂P₂ := by
        simp_rw [abs_mul]; exact integral_const_mul |a - b| _
    _ ≤ |a - b| * Real.sqrt (∫ ω₂, X ω₂ ^ 2 ∂P₂) :=
        mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_integral_sq hX) (abs_nonneg _)

/-- General characteristic-function convergence theorem for randomly indexed sums converging to an
independent scale mixture `g(W) * Z`, where `Z` has arbitrary probability law `μ`. -/
theorem tendstoInDistribution_randomIndex_scaleMixture_general
    {Ω₁ Ω₂ Ω' : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {mΩ' : MeasurableSpace Ω'}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P' : Measure Ω'}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure P']
    {N : ℕ → Ω₁ → ℕ} {W : Ω₁ → ℝ} {b c : ℕ → ℝ} {f : ℕ → ℝ} {g : ℝ → ℝ}
    {S : ℕ → Ω₂ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {Z : Ω' → ℝ}
    (hN_meas : ∀ m, Measurable (N m))
    (hW_nonneg : 0 ≤ᵐ[P₁] W)
    (hb_top : Tendsto b atTop atTop)
    (hN_tendsto : ∀ᵐ ω₁ ∂P₁, Tendsto (fun m ↦ (N m ω₁ : ℝ) / b m) atTop (𝓝 (W ω₁)))
    (hf_zero : f 0 = 0)
    (hf_pos : ∀ k, 1 ≤ k → 0 < f k)
    (hc_pos : ∀ᶠ m in atTop, 0 < c m)
    (hg_zero : g 0 = 0)
    (hfg_pos : ∀ w, 0 < w → ∀ k : ℕ → ℕ,
      Tendsto (fun m ↦ (k m : ℝ) / b m) atTop (𝓝 w) →
      Tendsto (fun m ↦ f (k m) / c m) atTop (𝓝 (g w)))
    (hfg_zero : ∀ k : ℕ → ℕ,
      Tendsto (fun m ↦ (k m : ℝ) / b m) atTop (𝓝 0) →
      Tendsto (fun m ↦ f (k m) / c m) atTop (𝓝 0))
    (hS_meas : ∀ k, Measurable (S k))
    (hS_lp : ∀ k, MemLp (S k) 2 P₂)
    (hS_clt : TendstoInDistribution (fun k ω₂ ↦ S k ω₂ / f k) atTop (id : ℝ → ℝ)
      (fun _ ↦ P₂) μ)
    (hS_L2 : ∃ C, 0 ≤ C ∧ ∀ k, ∫ ω₂, S k ω₂ ^ 2 ∂P₂ ≤ C * f k ^ 2)
    (hZ : HasLaw Z μ P') :
    TendstoInDistribution
      (fun m (ω : Ω₁ × Ω₂) ↦ S (N m ω.1) ω.2 / c m)
      atTop
      (fun (ω : Ω₁ × Ω') ↦ g (W ω.1) * Z ω.2)
      (fun _ ↦ P₁.prod P₂)
      (P₁.prod P') := by
  obtain ⟨C, hC0, hC⟩ := hS_L2
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hf_zero]
    · exact le_of_lt (hf_pos k hk)
  have hN_scale_ae : ∀ᵐ ω₁ ∂P₁, Tendsto (fun m ↦ f (N m ω₁) / c m) atTop (𝓝 (g (W ω₁))) := by
    filter_upwards [hW_nonneg, hN_tendsto] with ω₁ hW0 hN
    change (0 : ℝ) ≤ W ω₁ at hW0
    rcases lt_or_eq_of_le hW0 with hWpos | hWzero
    · exact hfg_pos (W ω₁) hWpos (fun m ↦ N m ω₁) hN
    · rw [← hWzero, hg_zero]
      exact hfg_zero (fun m ↦ N m ω₁) (by rwa [← hWzero] at hN)
  have hgW_aem : AEMeasurable (fun ω₁ ↦ g (W ω₁)) P₁ := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop (fun m ↦ ?_) hN_scale_ae
    exact (((measurable_of_countable f).comp (hN_meas m)).div_const (c m)).aemeasurable
  have hX_meas : ∀ m, Measurable (fun ω : Ω₁ × Ω₂ ↦ S (N m ω.1) ω.2 / c m) := fun m ↦ by
    have hS_pair : Measurable (fun p : ℕ × Ω₂ ↦ S p.1 p.2) :=
      measurable_from_prod_countable_right hS_meas
    exact (hS_pair.comp (((hN_meas m).comp measurable_fst).prodMk measurable_snd)).div_const (c m)
  have hlim_aem : AEMeasurable (fun ω : Ω₁ × Ω' ↦ g (W ω.1) * Z ω.2) (P₁.prod P') :=
    (hgW_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hZ.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [tendstoInDistribution_iff_tendsto_charFun (fun m ↦ (hX_meas m).aemeasurable) hlim_aem]
  intro t
  let φ : ℕ → ℝ → ℂ := fun k u ↦ ∫ ω₂, Complex.exp (((u * S k ω₂ : ℝ) : ℂ) * Complex.I) ∂P₂
  have hchar_m : ∀ m, charFun ((P₁.prod P₂).map (fun ω ↦ S (N m ω.1) ω.2 / c m)) t =
      ∫ ω₁, φ (N m ω₁) (t / c m) ∂P₁ := by
    intro m
    rw [charFun_apply_real, integral_map (hX_meas m).aemeasurable
      (continuous_exp_mul_I t).aestronglyMeasurable]
    have hint : Integrable
        (fun ω : Ω₁ × Ω₂ ↦ Complex.exp ((t : ℂ) * ↑(S (N m ω.1) ω.2 / c m) * Complex.I))
        (P₁.prod P₂) := by
      refine Integrable.of_bound
        ((continuous_exp_mul_I t).measurable.comp (hX_meas m)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Complex.norm_exp_mul_I]; simp
    rw [integral_prod _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω₁ ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω₂ ↦ ?_)
    dsimp only; congr 1; push_cast; ring
  have hchar_lim : charFun ((P₁.prod P').map (fun ω ↦ g (W ω.1) * Z ω.2)) t =
      ∫ ω₁, charFun μ (t * g (W ω₁)) ∂P₁ := by
    rw [charFun_apply_real, integral_map hlim_aem (continuous_exp_mul_I t).aestronglyMeasurable]
    have hint : Integrable
        (fun ω : Ω₁ × Ω' ↦ Complex.exp ((t : ℂ) * ↑(g (W ω.1) * Z ω.2) * Complex.I))
        (P₁.prod P') := by
      refine Integrable.of_bound
        ((continuous_exp_mul_I t).comp_aestronglyMeasurable hlim_aem.aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Complex.norm_exp_mul_I]; simp
    rw [integral_prod _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω₁ ↦ ?_)
    dsimp only
    rw [← hZ.map_eq, charFun_apply_real, integral_map hZ.aemeasurable
      (continuous_exp_mul_I (t * g (W ω₁))).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ ?_)
    dsimp only; congr 1; push_cast; ring
  simp_rw [hchar_m, hchar_lim]
  have hS_char : ∀ u : ℝ,
      Tendsto (fun k ↦ charFun (P₂.map (fun ω₂ ↦ S k ω₂ / f k)) u) atTop (𝓝 (charFun μ u)) := by
    have hiff := (tendstoInDistribution_iff_tendsto_charFun
      (fun k ↦ ((hS_meas k).div_const (f k)).aemeasurable) measurable_id.aemeasurable).mp hS_clt
    simpa [Measure.map_id] using hiff
  have hφ_eq_char : ∀ k u, φ k (u / f k) = charFun (P₂.map (fun ω₂ ↦ S k ω₂ / f k)) u := by
    intro k u
    rw [charFun_apply_real, integral_map ((hS_meas k).div_const (f k)).aemeasurable
      (continuous_exp_mul_I u).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω₂ ↦ ?_)
    dsimp only; congr 1; push_cast; ring
  have hφ_lip : ∀ k a b, ‖φ k a - φ k b‖ ≤ |a - b| * (Real.sqrt C * f k) := by
    intro k a b
    calc ‖φ k a - φ k b‖
        ≤ |a - b| * Real.sqrt (∫ ω₂, S k ω₂ ^ 2 ∂P₂) := norm_charFun_sub_le (hS_lp k) a b
      _ ≤ |a - b| * Real.sqrt (C * f k ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC k)) (abs_nonneg _)
      _ = |a - b| * (Real.sqrt C * f k) := by
          rw [Real.sqrt_mul hC0, Real.sqrt_sq (hf_nonneg k)]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
  · intro m
    exact ((measurable_of_countable (fun k ↦ φ k (t / c m))).comp (hN_meas m)).aestronglyMeasurable
  · intro m
    refine Filter.Eventually.of_forall fun ω₁ ↦ ?_
    calc ‖φ (N m ω₁) (t / c m)‖
        ≤ ∫ ω₂, ‖Complex.exp ((((t / c m) * S (N m ω₁) ω₂ : ℝ) : ℂ) * Complex.I)‖ ∂P₂ :=
          norm_integral_le_integral_norm _
      _ = ∫ _ω₂, (1 : ℝ) ∂P₂ := integral_congr_ae (Filter.Eventually.of_forall fun ω₂ ↦ by
          dsimp only; rw [Complex.norm_exp_mul_I]; simp)
      _ = 1 := by simp
  · filter_upwards [hW_nonneg, hN_tendsto, hN_scale_ae] with ω₁ hW0 hN hscale
    change (0 : ℝ) ≤ W ω₁ at hW0
    rcases lt_or_eq_of_le hW0 with hWpos | hWzero
    · have hN_top : Tendsto (fun m ↦ N m ω₁) atTop atTop := by
        have hmul : Tendsto (fun m ↦ ((N m ω₁ : ℝ) / b m) * b m) atTop atTop :=
          Tendsto.pos_mul_atTop hWpos hN hb_top
        have hcast : Tendsto (fun m ↦ (N m ω₁ : ℝ)) atTop atTop := by
          refine hmul.congr' ?_
          filter_upwards [hb_top.eventually_gt_atTop 0] with m hbm
          exact div_mul_cancel₀ _ (ne_of_gt hbm)
        exact tendsto_natCast_atTop_iff.mp hcast
      have hmain : Tendsto (fun m ↦ φ (N m ω₁) ((t * g (W ω₁)) / f (N m ω₁))) atTop
          (𝓝 (charFun μ (t * g (W ω₁)))) :=
        ((hS_char (t * g (W ω₁))).comp hN_top).congr fun m ↦
          (hφ_eq_char (N m ω₁) (t * g (W ω₁))).symm
      have hdiff_zero : Tendsto
          (fun m ↦ ‖φ (N m ω₁) (t / c m) - φ (N m ω₁) ((t * g (W ω₁)) / f (N m ω₁))‖)
          atTop (𝓝 0) := by
        have hbound : Tendsto (fun m ↦ |t * (f (N m ω₁) / c m) - t * g (W ω₁)| * Real.sqrt C)
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun m ↦ t * (f (N m ω₁) / c m) - t * g (W ω₁)) atTop (𝓝 0) := by
            simpa only [sub_self] using (hscale.const_mul t).sub_const (t * g (W ω₁))
          simpa using (h1.abs.mul_const (Real.sqrt C))
        refine squeeze_zero_norm' ?_ hbound
        filter_upwards [hN_top.eventually_ge_atTop 1] with m hm
        have hfm : 0 < f (N m ω₁) := hf_pos (N m ω₁) hm
        have hfm_ne : f (N m ω₁) ≠ 0 := ne_of_gt hfm
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖φ (N m ω₁) (t / c m) - φ (N m ω₁) ((t * g (W ω₁)) / f (N m ω₁))‖
            ≤ |t / c m - t * g (W ω₁) / f (N m ω₁)| * (Real.sqrt C * f (N m ω₁)) :=
              hφ_lip (N m ω₁) _ _
          _ = |t * (f (N m ω₁) / c m) - t * g (W ω₁)| * Real.sqrt C := by
              have heq : t / c m - t * g (W ω₁) / f (N m ω₁) =
                  (t * (f (N m ω₁) / c m) - t * g (W ω₁)) / f (N m ω₁) := by
                field_simp [hfm_ne]
              rw [heq, abs_div, abs_of_pos hfm]
              field_simp [hfm_ne]
      rw [Metric.tendsto_nhds] at hmain hdiff_zero ⊢
      intro ε hε
      filter_upwards [hmain (ε / 2) (half_pos hε), hdiff_zero (ε / 2) (half_pos hε)] with m hm1 hm2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm2
      calc dist (φ (N m ω₁) (t / c m)) (charFun μ (t * g (W ω₁)))
          ≤ dist (φ (N m ω₁) (t / c m)) (φ (N m ω₁) ((t * g (W ω₁)) / f (N m ω₁))) +
            dist (φ (N m ω₁) ((t * g (W ω₁)) / f (N m ω₁))) (charFun μ (t * g (W ω₁))) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_eq_norm]) hm1
        _ = ε := add_halves ε
    · rw [← hWzero, hg_zero, mul_zero, charFun_zero]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, Complex.ofReal_one]
      have hφ0 : ∀ k, φ k 0 = 1 := fun k ↦ by simp [φ]
      have hbound : Tendsto (fun m ↦ |t| * (Real.sqrt C * (f (N m ω₁) / c m))) atTop (𝓝 0) := by
        have hsc0 : Tendsto (fun m ↦ f (N m ω₁) / c m) atTop (𝓝 0) := by
          simpa [← hWzero, hg_zero] using hscale
        simpa using (hsc0.const_mul (Real.sqrt C)).const_mul |t|
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [hc_pos] with m hcm
      rw [Real.norm_of_nonneg (norm_nonneg _), ← hφ0 (N m ω₁)]
      calc ‖φ (N m ω₁) (t / c m) - φ (N m ω₁) 0‖
          ≤ |t / c m - 0| * (Real.sqrt C * f (N m ω₁)) := hφ_lip (N m ω₁) (t / c m) 0
        _ = |t| * (Real.sqrt C * (f (N m ω₁) / c m)) := by
            rw [sub_zero, abs_div, abs_of_pos hcm]; ring

/-- Random-index characteristic-function scale-mixture CLT: if `S_k / f(k) →ᵈ N(0, v)` with an `L²`
bound `E[S_k²] ≤ C f(k)²` and `N_m / b_m → W ≥ 0` a.s. independently of `S` with
`f(k_m) / c_m → g(W)`, then `S_{N_m} / c_m →ᵈ g(W) * Z` where `Z ~ N(0, v)` is independent of `W`.
-/
theorem tendstoInDistribution_randomIndex_scaleMixture
    {Ω₁ Ω₂ Ω' : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {mΩ' : MeasurableSpace Ω'}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P' : Measure Ω'}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure P']
    {N : ℕ → Ω₁ → ℕ} {W : Ω₁ → ℝ} {b c : ℕ → ℝ} {f : ℕ → ℝ} {g : ℝ → ℝ}
    {S : ℕ → Ω₂ → ℝ} {v : ℝ≥0} {Z : Ω' → ℝ}
    (hN_meas : ∀ m, Measurable (N m))
    (hW_nonneg : 0 ≤ᵐ[P₁] W)
    (hb_top : Tendsto b atTop atTop)
    (hN_tendsto : ∀ᵐ ω₁ ∂P₁, Tendsto (fun m ↦ (N m ω₁ : ℝ) / b m) atTop (𝓝 (W ω₁)))
    (hf_zero : f 0 = 0)
    (hf_pos : ∀ k, 1 ≤ k → 0 < f k)
    (hc_pos : ∀ᶠ m in atTop, 0 < c m)
    (hg_zero : g 0 = 0)
    (hfg_pos : ∀ w, 0 < w → ∀ k : ℕ → ℕ,
      Tendsto (fun m ↦ (k m : ℝ) / b m) atTop (𝓝 w) →
      Tendsto (fun m ↦ f (k m) / c m) atTop (𝓝 (g w)))
    (hfg_zero : ∀ k : ℕ → ℕ,
      Tendsto (fun m ↦ (k m : ℝ) / b m) atTop (𝓝 0) →
      Tendsto (fun m ↦ f (k m) / c m) atTop (𝓝 0))
    (hS_meas : ∀ k, Measurable (S k))
    (hS_lp : ∀ k, MemLp (S k) 2 P₂)
    (hS_clt : TendstoInDistribution (fun k ω₂ ↦ S k ω₂ / f k) atTop (id : ℝ → ℝ)
      (fun _ ↦ P₂) (gaussianReal 0 v))
    (hS_L2 : ∃ C, 0 ≤ C ∧ ∀ k, ∫ ω₂, S k ω₂ ^ 2 ∂P₂ ≤ C * f k ^ 2)
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution
      (fun m (ω : Ω₁ × Ω₂) ↦ S (N m ω.1) ω.2 / c m)
      atTop
      (fun (ω : Ω₁ × Ω') ↦ g (W ω.1) * Z ω.2)
      (fun _ ↦ P₁.prod P₂)
      (P₁.prod P') :=
  tendstoInDistribution_randomIndex_scaleMixture_general hN_meas hW_nonneg hb_top hN_tendsto
    hf_zero hf_pos hc_pos hg_zero hfg_pos hfg_zero hS_meas hS_lp hS_clt hS_L2 hZ

end RandomIndexScaleMixture

end Papers.arxiv_2110_13497
