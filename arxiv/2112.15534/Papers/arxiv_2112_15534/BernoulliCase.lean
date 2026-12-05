module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Or Zuk, "A phase transition
   for the probability of being a maximum among random vectors with general iid coordinates",
   arXiv:2112.15534, https://arxiv.org/abs/2112.15534. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2112_15534.ParetoFront
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Bernoulli Pareto Probabilities, Non-Ordering, Multinomial Counts, and Variance

This module formalizes Section 3.2 and the non-ordering remark of Section 3 in Royi Jacobovic and
Or Zuk's preprint *A phase transition for the probability of being a maximum among random vectors
with general iid coordinates* (`arXiv:2112.15534`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2112.15534».paretoProb_bernoulli_eq` and
  `Papers.«arxiv-2112.15534».tendsto_paretoProb_bernoulli_asymp`:
  the exact binomial-sum formula and fixed-dimension asymptotic `p^k (1 - p^k)^{n-1}` for the
  strong Pareto probability under `Ber((1 : ℝ), 0, p)`.
- `Papers.«arxiv-2112.15534».weakParetoProb_bernoulli_eq` and
  `Papers.«arxiv-2112.15534».tendsto_weakParetoProb_bernoulli`:
  the exact binomial-sum formula and fixed-dimension limit `p^k` for the weak Pareto probability
  under `Ber((1 : ℝ), 0, p)`.
- `Papers.«arxiv-2112.15534».paretoProb_uniform_lt_weakParetoProb_bernoulli_half_one_two`,
  `Papers.«arxiv-2112.15534».eventually_paretoProb_uniform_lt_weakParetoProb_bernoulli`, and
  `Papers.«arxiv-2112.15534».weakParetoProb_bernoulli_half_lt_paretoProb_uniform_two_three`:
  both directions of non-comparability between the weak Pareto probability for `Ber(1, 0, 1/2)`
  and the continuous (uniform) Pareto probability.
- `Papers.«arxiv-2112.15534».bernoulliCellCounts`,
  `Papers.«arxiv-2112.15534».bernoulliCellProbs`,
  `Papers.«arxiv-2112.15534».hasLaw_bernoulliCellCounts`,
  `Papers.«arxiv-2112.15534».jointParetoProb_bernoulli_eq`, and
  `Papers.«arxiv-2112.15534».variance_card_randomParetoSet_bernoulli`:
  multinomial distribution of pairwise binary cell counts, joint Pareto probability, and exact
  variance of the Pareto-front cardinality.
- `Papers.«arxiv-2112.15534».tendsto_mul_paretoProb_bernoulli_zero` and
  `Papers.«arxiv-2112.15534».tendsto_variance_bernoulli_zero`:
  vanishing of both the expected Pareto-front size and its variance as `n → ∞` for any fixed `k`.

## Source correspondence

`ParetoPhaseTransition_Revision02.tex` (`arXiv:2112.15534v2`):
- Section 3 (Remark on non-ordering of weak Pareto probabilities): `pHalf`,
  `paretoProb_uniform_one_two`, `weakParetoProb_bernoulli_half_one_two`,
  `paretoProb_uniform_lt_weakParetoProb_bernoulli_half_one_two`,
  `eventually_paretoProb_uniform_lt_weakParetoProb_bernoulli`,
  `weakParetoProb_bernoulli_half_two_three`, `paretoProb_uniform_two_three`,
  `weakParetoProb_bernoulli_half_lt_paretoProb_uniform_two_three`.
- Section 3.2 (Bernoulli distribution): `paretoProb_bernoulli_eq`,
  `tendsto_paretoProb_bernoulli_asymp`, `weakParetoProb_bernoulli_eq`,
  `tendsto_weakParetoProb_bernoulli`, `bernoulliCellCounts`, `bernoulliCellProbs`,
  `hasLaw_bernoulliCellCounts`, `jointParetoProb_bernoulli_eq`,
  `variance_card_randomParetoSet_bernoulli`, `tendsto_mul_paretoProb_bernoulli_zero`,
  `tendsto_variance_bernoulli_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2112_15534

/-! ### 1. Measure-Splitting and Finite-Product Helpers -/

section Helpers

private lemma measurePreserving_uncurry_pi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (m k : ℕ) :
    MeasurePreserving (fun (f : Fin m → Fin k → α) (p : Fin m × Fin k) ↦ f p.1 p.2)
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin k ↦ μ)
      (Measure.pi fun _ : Fin m × Fin k ↦ μ) := by
  refine ⟨measurable_pi_iff.mpr fun p ↦
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1), (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre :
      (fun (f : Fin m → Fin k → α) (p : Fin m × Fin k) ↦ f p.1 p.2) ⁻¹' Set.pi univ s =
        Set.pi univ (fun i : Fin m ↦ Set.pi univ (fun r : Fin k ↦ s (i, r))) := by
    ext f; simp [Set.mem_pi]
  rw [Measure.map_apply (measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) (MeasurableSet.univ_pi hs),
    hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p : Fin m × Fin k ↦ μ (s p)).symm

private lemma measurePreserving_splitFirstRow {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N k : ℕ) :
    MeasurePreserving
      (fun (z : (Fin k → α) × (Fin N → Fin k → α)) (q : Fin (N + 1) × Fin k) ↦
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin k → α) 0).symm z q.1 q.2)
      ((Measure.pi fun _ : Fin k ↦ μ).prod
        (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin k ↦ μ))
      (Measure.pi fun _ : Fin (N + 1) × Fin k ↦ μ) := by
  let νk : Measure (Fin k → α) := Measure.pi fun _ : Fin k ↦ μ
  let PN : Measure (Fin N → Fin k → α) := Measure.pi fun _ : Fin N ↦ νk
  let eSplit := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin k → α) 0).symm
  have heSplit : MeasurePreserving eSplit (νk.prod PN) (Measure.pi fun _ : Fin (N + 1) ↦ νk) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ νk) 0).symm
  exact (measurePreserving_uncurry_pi μ (N + 1) k).comp heSplit

private lemma toRealBool_le_iff (a b : Bool) :
    (if a then (1 : ℝ) else 0) ≤ (if b then (1 : ℝ) else 0) ↔ (a = true → b = true) := by
  cases a <;> cases b <;> norm_num

private lemma hasLaw_toRealBool (p : unitInterval) :
    HasLaw (fun b : Bool ↦ if b then (1 : ℝ) else 0) (bernoulliMeasure (1 : ℝ) 0 p)
      (bernoulliMeasure true false p) :=
  ⟨(measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).aemeasurable,
    map_bernoulliMeasure' true false (measurable_of_countable _) p⟩

private lemma hasLaw_toRealBool_pi (p : unitInterval) (n k : ℕ) :
    HasLaw (fun (x : Fin n × Fin k → Bool) (q : Fin n × Fin k) ↦ if x q then (1 : ℝ) else 0)
      (Measure.pi fun _ : Fin n × Fin k ↦ bernoulliMeasure (1 : ℝ) 0 p)
      (Measure.pi fun _ : Fin n × Fin k ↦ bernoulliMeasure true false p) := by
  have h0 := hasLaw_toRealBool p
  refine ⟨aemeasurable_pi_iff.mpr fun q ↦ h0.aemeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_eval _ q), ?_⟩
  rw [Measure.pi_map_pi (fun _ ↦ h0.aemeasurable)]
  simp [h0.map_eq]

private lemma pi_bernoulli_bool_real_single (p : unitInterval) (k : ℕ) (b : Fin k → Bool) :
    (Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false p).real {b} =
      (p : ℝ) ^ (Finset.univ.filter fun r : Fin k ↦ b r = true).card *
        (1 - (p : ℝ)) ^ (k - (Finset.univ.filter fun r : Fin k ↦ b r = true).card) := by
  have hsingle : ({b} : Set (Fin k → Bool)) = Set.pi univ fun r : Fin k ↦ {b r} := by
    ext z; simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_true_left, funext_iff]
  rw [measureReal_def, hsingle, Measure.pi_pi, ENNReal.toReal_prod]
  have hfac : ∀ r : Fin k, (bernoulliMeasure true false p {b r}).toReal =
      if b r = true then (p : ℝ) else 1 - (p : ℝ) := fun r ↦ by
    rw [← measureReal_def]
    cases hb : b r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
        (by decide) rfl
    · simp only [↓reduceIte]
      exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
        rfl (by decide)
  simp_rw [hfac]
  let s : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ b r = true
  have hprod := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin k ↦ b r = true)
    (fun r ↦ if b r = true then (p : ℝ) else 1 - (p : ℝ))
  have h1 : (∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ b r = true),
      if b r = true then (p : ℝ) else 1 - (p : ℝ)) = (p : ℝ) ^ s.card := by
    rw [Finset.prod_congr rfl fun r hr ↦ by rw [ite_eq_left (Finset.mem_filter.mp hr).2],
      Finset.prod_const]
  have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ ¬ b r = true),
      if b r = true then (p : ℝ) else 1 - (p : ℝ)) = (1 - (p : ℝ)) ^ (k - s.card) := by
    have hcard : (Finset.univ.filter (fun r : Fin k ↦ ¬ b r = true)).card = k - s.card := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun r : Fin k ↦ b r = true)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      dsimp only [s] at this ⊢; omega
    rw [Finset.prod_congr rfl fun r hr ↦ by rw [ite_eq_right (Finset.mem_filter.mp hr).2],
      Finset.prod_const, hcard]
  rw [← hprod, h1, h2]

private lemma pi_bernoulli_bool_real_ge (p : unitInterval) (k : ℕ) (b₀ : Fin k → Bool) :
    (Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false p).real
        {z : Fin k → Bool | ∀ r : Fin k, b₀ r = true → z r = true} =
      (p : ℝ) ^ (Finset.univ.filter fun r : Fin k ↦ b₀ r = true).card := by
  have hset : {z : Fin k → Bool | ∀ r : Fin k, b₀ r = true → z r = true} =
      Set.pi univ fun r : Fin k ↦ if b₀ r = true then ({true} : Set Bool) else univ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact forall_congr' fun r ↦ by by_cases hbr : b₀ r = true <;> simp [hbr]
  rw [measureReal_def, hset, Measure.pi_pi, ENNReal.toReal_prod]
  have hfac : ∀ r : Fin k,
      (bernoulliMeasure true false p (if b₀ r = true then ({true} : Set Bool) else univ)).toReal =
        if b₀ r = true then (p : ℝ) else 1 := fun r ↦ by
    rw [← measureReal_def]; split_ifs
    · exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
        rfl (by decide)
    · exact probReal_univ
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma sum_pi_bernoulli_card (p : unitInterval) (k : ℕ) (f : ℕ → ℝ) :
    (∑ b : Fin k → Bool,
      (Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false p).real {b} *
        f (Finset.univ.filter fun r : Fin k ↦ b r = true).card) =
      ∑ i ∈ Finset.Iic k,
        (k.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k - i) * f i := by
  simp_rw [pi_bernoulli_bool_real_single]
  let e : (Fin k → Bool) ≃ Finset (Fin k) :=
    { toFun := fun b ↦ Finset.univ.filter fun r ↦ b r = true
      invFun := fun s r ↦ decide (r ∈ s)
      left_inv := fun b ↦ by ext r; simp
      right_inv := fun s ↦ by ext r; simp }
  have he :
      (∑ b : Fin k → Bool,
        (p : ℝ) ^ (Finset.univ.filter fun r : Fin k ↦ b r = true).card *
          (1 - (p : ℝ)) ^ (k - (Finset.univ.filter fun r : Fin k ↦ b r = true).card) *
          f (Finset.univ.filter fun r : Fin k ↦ b r = true).card) =
      ∑ s : Finset (Fin k), (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (k - s.card) * f s.card :=
    Fintype.sum_equiv e _
      (fun s : Finset (Fin k) ↦ (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (k - s.card) * f s.card)
      (fun _ ↦ rfl)
  rw [he]
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Finset (Fin k))), s.card ∈ Finset.Iic k := by
    intro s _; rw [Finset.mem_Iic]; simpa using Finset.card_le_univ s
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : (Finset.univ : Finset (Finset (Fin k))).filter (fun s ↦ s.card = i) =
      Finset.powersetCard i (Finset.univ : Finset (Fin k)) := by ext s; simp
  have hcongr :
      (∑ s ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun s ↦ s.card = i),
          (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (k - s.card) * f s.card) =
        ∑ _s ∈ Finset.powersetCard i (Finset.univ : Finset (Fin k)),
          (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k - i) * f i := by
    rw [hfilt]; exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private lemma measureReal_pi_bernoulli_row0 (p : unitInterval) (k N : ℕ)
    (target : Set (Fin (N + 1) × Fin k → ℝ)) (htarget : MeasurableSet target)
    (Q : (Fin k → Bool) → (Fin k → Bool) → Prop)
    (hiff : ∀ (b₀ : Fin k → Bool) (b : Fin N → Fin k → Bool),
      (fun q : Fin (N + 1) × Fin k ↦
        if (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin k → Bool) 0).symm
            (b₀, b) q.1 q.2
          then (1 : ℝ) else 0) ∈ target ↔ ∀ j : Fin N, ¬ Q b₀ (b j)) :
    (Measure.pi fun _ : Fin (N + 1) × Fin k ↦ bernoulliMeasure (1 : ℝ) 0 p).real target =
      ∑ b₀ : Fin k → Bool,
        (Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false p).real {b₀} *
          (1 - (Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false p).real {z | Q b₀ z}) ^
            N := by
  classical
  let β : Measure Bool := bernoulliMeasure true false p
  let νk : Measure (Fin k → Bool) := Measure.pi fun _ : Fin k ↦ β
  let PN : Measure (Fin N → Fin k → Bool) := Measure.pi fun _ : Fin N ↦ νk
  let ψ : (Fin (N + 1) × Fin k → Bool) → (Fin (N + 1) × Fin k → ℝ) :=
    fun x q ↦ if x q then 1 else 0
  have hψ := hasLaw_toRealBool_pi p (N + 1) k
  let eSplit := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin k → Bool) 0).symm
  let Φ : (Fin k → Bool) × (Fin N → Fin k → Bool) → Fin (N + 1) × Fin k → Bool :=
    fun z q ↦ eSplit z q.1 q.2
  have hΦ : MeasurePreserving Φ (νk.prod PN) (Measure.pi fun _ : Fin (N + 1) × Fin k ↦ β) :=
    measurePreserving_splitFirstRow β N k
  let S : Set ((Fin k → Bool) × (Fin N → Fin k → Bool)) :=
    {z | ∀ j : Fin N, ¬ Q z.1 (z.2 j)}
  have hpre : Φ ⁻¹' (ψ ⁻¹' target) = S := by
    ext ⟨b₀, b⟩; dsimp only [Φ, ψ, S, eSplit, Set.mem_preimage]; exact hiff b₀ b
  rw [← hψ.measureReal_eq htarget]
  change (Measure.pi fun _ : Fin (N + 1) × Fin k ↦ β).real (ψ ⁻¹' target) = _
  rw [← hΦ.measureReal_preimage (MeasurableSet.of_discrete.nullMeasurableSet), hpre,
    ← integral_indicator_one (MeasurableSet.of_discrete : MeasurableSet S),
    integral_prod _ Integrable.of_finite]
  have hinner : ∀ b₀ : Fin k → Bool,
      (∫ b : Fin N → Fin k → Bool,
          S.indicator (1 : (Fin k → Bool) × (Fin N → Fin k → Bool) → ℝ) (b₀, b) ∂PN) =
        (1 - νk.real {z | Q b₀ z}) ^ N := by
    intro b₀
    let A : Set (Fin k → Bool) := {z | Q b₀ z}
    have hslice : (fun b : Fin N → Fin k → Bool ↦
          S.indicator (1 : (Fin k → Bool) × (Fin N → Fin k → Bool) → ℝ) (b₀, b)) =
        (Set.pi univ fun _ : Fin N ↦ Aᶜ).indicator 1 := by
      ext b; rw [indicator_apply, indicator_apply]; simp [S, A]
    rw [hslice, integral_indicator_one MeasurableSet.of_discrete, measureReal_def, Measure.pi_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ← measureReal_def, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  simp_rw [hinner]
  rw [integral_fintype Integrable.of_finite]
  dsimp only [νk, β]
  simp_rw [smul_eq_mul]

end Helpers

/-! ### 2. Exact Formula and Fixed-Dimension Asymptotics for `paretoProb` -/

section StrongBernoulli

/-- Exact binomial-sum formula for the strong Pareto probability when the coordinates are i.i.d.
`Ber((1 : ℝ), 0, p)`. -/
theorem paretoProb_bernoulli_eq (p : unitInterval) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n =
      ∑ i ∈ Finset.Iic k,
        (k.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k - i) *
          (1 - (p : ℝ) ^ i) ^ (n - 1) := by
  obtain ⟨N, hN⟩ : ∃ N, n = N + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  subst hN
  rw [Nat.add_sub_cancel, paretoProb_def, dite_eq_left (Nat.succ_pos N)]
  let eSplit := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin k → Bool) 0).symm
  let target : Set (Fin (N + 1) × Fin k → ℝ) :=
    {x | ⟨0, Nat.succ_pos N⟩ ∈ paretoSet (fun i r ↦ x (i, r))}
  let Q : (Fin k → Bool) → (Fin k → Bool) → Prop := fun b₀ z ↦ ∀ r : Fin k, b₀ r = true → z r = true
  have hm0 : MeasurableSet target := measurableSet_mem_paretoSet (N + 1) k ⟨0, Nat.succ_pos N⟩
  have hiff : ∀ (b₀ : Fin k → Bool) (b : Fin N → Fin k → Bool),
      (fun q : Fin (N + 1) × Fin k ↦ if eSplit (b₀, b) q.1 q.2 then (1 : ℝ) else 0) ∈ target ↔
        ∀ j : Fin N, ¬ Q b₀ (b j) := by
    intro b₀ b
    have he0 : eSplit (b₀, b) 0 = b₀ := by simp [eSplit]
    have he_succ : ∀ j : Fin N, eSplit (b₀, b) j.succ = b j := fun j ↦ by simp [eSplit]
    simp only [target, mem_ofPred_eq, mem_paretoSet_iff, isParetoMax_def, Pi.le_def,
      toRealBool_le_iff, Q]
    constructor
    · intro h j hle
      exact h j.succ (Fin.succ_ne_zero j) fun r ↦ by simpa [he0, he_succ j] using hle r
    · intro h i hi hle
      induction i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ j => exact h j fun r ↦ by simpa [he0, he_succ j] using hle r
  rw [measureReal_pi_bernoulli_row0 p k N target hm0 Q hiff]
  simp_rw [Q, pi_bernoulli_bool_real_ge]
  exact sum_pi_bernoulli_card p k fun i ↦ (1 - (p : ℝ) ^ i) ^ N

/-- Fixed-dimension asymptotic behavior of the strong Bernoulli Pareto probability: for fixed
`k ≥ 1` and `p ∈ (0, 1)`, `paretoProb (Ber(1, 0, p)) k n ~ p^k (1 - p^k)^{n-1}` as `n → ∞`. -/
theorem tendsto_paretoProb_bernoulli_asymp (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ ↦
        paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n /
          ((p : ℝ) ^ k * (1 - (p : ℝ) ^ k) ^ (n - 1)))
      atTop (𝓝 1) := by
  have hpk_pos : 0 < (p : ℝ) ^ k := pow_pos hp0 k
  have hpk_lt : (p : ℝ) ^ k < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
  have h1pk_pos : 0 < 1 - (p : ℝ) ^ k := sub_pos.mpr hpk_lt
  have hIic : Finset.Iic k = insert k (Finset.range k) := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_range]; omega
  have hterm : ∀ i ∈ Finset.range k,
      Tendsto
        (fun n : ℕ ↦
          ((k.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k - i) *
            (1 - (p : ℝ) ^ i) ^ (n - 1)) / ((p : ℝ) ^ k * (1 - (p : ℝ) ^ k) ^ (n - 1)))
        atTop (𝓝 0) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    let c : ℝ := (k.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k - i) / (p : ℝ) ^ k
    let r : ℝ := (1 - (p : ℝ) ^ i) / (1 - (p : ℝ) ^ k)
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr (pow_le_one₀ hp0.le hp1.le)) h1pk_pos.le
    have hpi_gt : (p : ℝ) ^ k < (p : ℝ) ^ i := pow_lt_pow_right_of_lt_one₀ hp0 hp1 hik
    have hr1 : r < 1 := (div_lt_one h1pk_pos).mpr (sub_lt_sub_left hpi_gt 1)
    have hpow_shift : Tendsto (fun n : ℕ ↦ r ^ (n - 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp
        (by simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    have heq :
        (fun n : ℕ ↦
          ((k.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k - i) *
            (1 - (p : ℝ) ^ i) ^ (n - 1)) / ((p : ℝ) ^ k * (1 - (p : ℝ) ^ k) ^ (n - 1))) =
          fun n : ℕ ↦ c * r ^ (n - 1) := by
      ext n; simp only [c, r, div_pow]; ring
    rw [heq]
    simpa using hpow_shift.const_mul c
  have hsum :
      Tendsto
        (fun n : ℕ ↦
          1 + ∑ i ∈ Finset.range k,
            ((k.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k - i) *
              (1 - (p : ℝ) ^ i) ^ (n - 1)) / ((p : ℝ) ^ k * (1 - (p : ℝ) ^ k) ^ (n - 1)))
        atTop (𝓝 (1 + ∑ _i ∈ Finset.range k, (0 : ℝ))) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ hterm)
  rw [Finset.sum_const_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [paretoProb_bernoulli_eq p k hn, hIic, Finset.sum_insert Finset.notMem_range_self,
    add_div, Finset.sum_div]
  have hden : (p : ℝ) ^ k * (1 - (p : ℝ) ^ k) ^ (n - 1) ≠ 0 :=
    mul_ne_zero hpk_pos.ne' (pow_ne_zero _ h1pk_pos.ne')
  have hlast :
      ((k.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (k - k) *
        (1 - (p : ℝ) ^ k) ^ (n - 1)) / ((p : ℝ) ^ k * (1 - (p : ℝ) ^ k) ^ (n - 1)) = 1 := by
    simp [Nat.choose_self, div_self hden]
  rw [hlast]

end StrongBernoulli

/-! ### 3. Exact Formula and Fixed-Dimension Limit for `weakParetoProb` -/

section WeakBernoulli

/-- Exact binomial-sum formula for the weak Pareto probability when the coordinates are i.i.d.
`Ber((1 : ℝ), 0, p)`. -/
theorem weakParetoProb_bernoulli_eq (p : unitInterval) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    weakParetoProb (bernoulliMeasure (1 : ℝ) 0 p) k n =
      ∑ i ∈ Finset.Iic k,
        (k.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k - i) *
          (1 - (p : ℝ) ^ i + (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k - i)) ^ (n - 1) := by
  obtain ⟨N, hN⟩ : ∃ N, n = N + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  subst hN
  rw [Nat.add_sub_cancel, weakParetoProb_def, dite_eq_left (Nat.succ_pos N)]
  let β : Measure Bool := bernoulliMeasure true false p
  let νk : Measure (Fin k → Bool) := Measure.pi fun _ : Fin k ↦ β
  let eSplit := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin k → Bool) 0).symm
  let target : Set (Fin (N + 1) × Fin k → ℝ) :=
    {x | ⟨0, Nat.succ_pos N⟩ ∈ weakParetoSet (fun i r ↦ x (i, r))}
  let Q : (Fin k → Bool) → (Fin k → Bool) → Prop :=
    fun b₀ z ↦ (∀ r : Fin k, b₀ r = true → z r = true) ∧ z ≠ b₀
  have hm0 : MeasurableSet target := measurableSet_mem_weakParetoSet (N + 1) k ⟨0, Nat.succ_pos N⟩
  have hstrict_iff : ∀ u v : Fin k → Bool,
      ((fun r ↦ if u r then (1 : ℝ) else 0) < fun r ↦ if v r then (1 : ℝ) else 0) ↔ Q u v := by
    intro u v
    rw [Pi.lt_def, Pi.le_def]
    simp_rw [toRealBool_le_iff]
    have hlt_iff : (∃ i : Fin k, (if u i then (1 : ℝ) else 0) < if v i then 1 else 0) ↔
        ∃ i : Fin k, u i = false ∧ v i = true := by
      refine exists_congr fun i ↦ ?_
      cases u i <;> cases v i <;> norm_num
    rw [hlt_iff]
    refine ⟨fun ⟨hle, i, hu, hv⟩ ↦
        ⟨hle, fun h ↦ by rw [h, hu] at hv; exact Bool.false_ne_true hv⟩,
      fun ⟨hle, hne⟩ ↦ ⟨hle, ?_⟩⟩
    by_contra! hall
    apply hne
    ext r
    cases hur : u r <;> cases hvr : v r
    · rfl
    · exact False.elim (hall r hur hvr)
    · have := hle r hur; simp [hvr] at this
    · rfl
  have hiff : ∀ (b₀ : Fin k → Bool) (b : Fin N → Fin k → Bool),
      (fun q : Fin (N + 1) × Fin k ↦ if eSplit (b₀, b) q.1 q.2 then (1 : ℝ) else 0) ∈ target ↔
        ∀ j : Fin N, ¬ Q b₀ (b j) := by
    intro b₀ b
    have he0 : eSplit (b₀, b) 0 = b₀ := by simp [eSplit]
    have he_succ : ∀ j : Fin N, eSplit (b₀, b) j.succ = b j := fun j ↦ by simp [eSplit]
    simp only [target, mem_ofPred_eq, mem_weakParetoSet_iff, isWeakParetoMax_def]
    constructor
    · intro h j hq
      exact h j.succ (Fin.succ_ne_zero j) (by
        simpa [he0, he_succ j] using (hstrict_iff b₀ (b j)).mpr hq)
    · intro h i hi hlt
      induction i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ j => exact h j ((hstrict_iff b₀ (b j)).mp (by simpa [he0, he_succ j] using hlt))
  rw [measureReal_pi_bernoulli_row0 p k N target hm0 Q hiff]
  have hinner : ∀ b₀ : Fin k → Bool,
      1 - νk.real {z | Q b₀ z} =
        1 - (p : ℝ) ^ (Finset.univ.filter fun r : Fin k ↦ b₀ r = true).card +
          (p : ℝ) ^ (Finset.univ.filter fun r : Fin k ↦ b₀ r = true).card *
            (1 - (p : ℝ)) ^ (k - (Finset.univ.filter fun r : Fin k ↦ b₀ r = true).card) := by
    intro b₀
    let A : Set (Fin k → Bool) := {z | ∀ r : Fin k, b₀ r = true → z r = true}
    have hset : {z | Q b₀ z} = A \ {b₀} := by ext z; simp [Q, A]
    have hsub : {b₀} ⊆ A := fun z hz r hr ↦ by simpa [mem_singleton_iff.mp hz] using hr
    have hdiff := measureReal_sdiff (μ := νk) hsub MeasurableSet.of_discrete
    dsimp only [νk, β] at hdiff
    rw [hset, hdiff, pi_bernoulli_bool_real_ge, pi_bernoulli_bool_real_single]
    ring
  dsimp only [νk, β] at hinner
  simp_rw [hinner]
  exact sum_pi_bernoulli_card p k fun i ↦
    (1 - (p : ℝ) ^ i + (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k - i)) ^ N

/-- Fixed-dimension limit of the weak Bernoulli Pareto probability: for fixed `k ≥ 1` and
`p ∈ (0, 1)`, `weakParetoProb (Ber(1, 0, p)) k n → p^k` as `n → ∞`. -/
theorem tendsto_weakParetoProb_bernoulli (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ weakParetoProb (bernoulliMeasure (1 : ℝ) 0 p) k n)
      atTop (𝓝 ((p : ℝ) ^ k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hIic : Finset.Iic (m + 1) = insert (m + 1) (Finset.range (m + 1)) := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_range]; omega
  have hterm : ∀ i ∈ Finset.range (m + 1),
      Tendsto
        (fun n : ℕ ↦
          ((m + 1).choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (m + 1 - i) *
            (1 - (p : ℝ) ^ i + (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (m + 1 - i)) ^ (n - 1))
        atTop (𝓝 0) := by
    intro i hi
    have hik : i < m + 1 := Finset.mem_range.mp hi
    let c : ℝ := ((m + 1).choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (m + 1 - i)
    let r : ℝ := 1 - (p : ℝ) ^ i + (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (m + 1 - i)
    have h1mp_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have h1mp_lt : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp0
    have hr0 : 0 ≤ r := add_nonneg (sub_nonneg.mpr (pow_le_one₀ hp0.le hp1.le))
      (mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg h1mp_pos.le _))
    have hr1 : r < 1 := by
      have hpow_lt : (1 - (p : ℝ)) ^ (m + 1 - i) < 1 :=
        pow_lt_one₀ h1mp_pos.le h1mp_lt (by omega)
      have hprod_lt : (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (m + 1 - i) < (p : ℝ) ^ i := by
        simpa using mul_lt_mul_of_pos_left hpow_lt (pow_pos hp0 i)
      dsimp only [r]; linarith
    have hpow : Tendsto (fun n : ℕ ↦ r ^ (n - 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp
        (by simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    simpa [c, r] using hpow.const_mul c
  have hsum :
      Tendsto
        (fun n : ℕ ↦
          (p : ℝ) ^ (m + 1) + ∑ i ∈ Finset.range (m + 1),
            ((m + 1).choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (m + 1 - i) *
              (1 - (p : ℝ) ^ i + (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (m + 1 - i)) ^ (n - 1))
        atTop (𝓝 ((p : ℝ) ^ (m + 1) + ∑ _i ∈ Finset.range (m + 1), (0 : ℝ))) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ hterm)
  rw [Finset.sum_const_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [weakParetoProb_bernoulli_eq p (m + 1) hn, hIic, Finset.sum_insert Finset.notMem_range_self]
  simp [Nat.choose_self]

end WeakBernoulli

/-! ### 4. Non-Ordering of Weak Pareto Probabilities (Continuous vs. Bernoulli) -/

section NonOrdering

/-- The symmetric Bernoulli parameter `1 / 2 : unitInterval`. -/
def pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Unfolding lemma for `pHalf`. -/
theorem pHalf_def : (pHalf : ℝ) = 1 / 2 := rfl

private lemma nullSingletonClass_uniformMeasure_zero_one :
    NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]

private lemma paretoProb_succ_eq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k N : ℕ) :
    paretoProb μ k (N + 1) =
      ∫ y₀ : Fin k → ℝ, (1 - ∏ r : Fin k, μ.real (Ici (y₀ r))) ^ N
        ∂(Measure.pi fun _ : Fin k ↦ μ) := by
  classical
  let νk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
  let PN : Measure (Fin N → Fin k → ℝ) := Measure.pi fun _ : Fin N ↦ νk
  let eSplit := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin k → ℝ) 0).symm
  let Φ : (Fin k → ℝ) × (Fin N → Fin k → ℝ) → Fin (N + 1) × Fin k → ℝ :=
    fun z q ↦ eSplit z q.1 q.2
  have hΦ : MeasurePreserving Φ (νk.prod PN) (Measure.pi fun _ : Fin (N + 1) × Fin k ↦ μ) :=
    measurePreserving_splitFirstRow μ N k
  let S : Set ((Fin k → ℝ) × (Fin N → Fin k → ℝ)) := {z | ∀ j : Fin N, ¬ (z.1 ≤ z.2 j)}
  have hpre : Φ ⁻¹' {x : Fin (N + 1) × Fin k → ℝ |
      ⟨0, Nat.succ_pos N⟩ ∈ paretoSet (fun i r ↦ x (i, r))} = S := by
    ext ⟨y₀, y⟩
    have he₀ : eSplit (y₀, y) 0 = y₀ := by simp [eSplit]
    have he_succ : ∀ j : Fin N, eSplit (y₀, y) j.succ = y j := fun j ↦ by simp [eSplit]
    simp only [mem_preimage, mem_ofPred_eq, mem_paretoSet_iff, isParetoMax_def, S]
    constructor
    · intro h j hle
      refine h j.succ (Fin.succ_ne_zero j) ?_
      change eSplit (y₀, y) 0 ≤ eSplit (y₀, y) j.succ
      simpa [he₀, he_succ j] using hle
    · intro h i hi hle
      induction i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ j => exact h j (by simpa [Φ, he₀, he_succ j] using hle)
  have hm0 : MeasurableSet {x : Fin (N + 1) × Fin k → ℝ |
      ⟨0, Nat.succ_pos N⟩ ∈ paretoSet (fun i r ↦ x (i, r))} :=
    measurableSet_mem_paretoSet (N + 1) k ⟨0, Nat.succ_pos N⟩
  have hS_meas : MeasurableSet S := by rw [← hpre]; exact hm0.preimage hΦ.measurable
  rw [paretoProb_def, dite_eq_left (Nat.succ_pos N),
    ← hΦ.measureReal_preimage hm0.nullMeasurableSet, hpre, ← integral_indicator_one hS_meas,
    integral_prod (S.indicator (1 : (Fin k → ℝ) × (Fin N → Fin k → ℝ) → ℝ))
      ((integrable_const (1 : ℝ)).indicator hS_meas)]
  refine integral_congr_ae (ae_of_all _ fun y₀ ↦ ?_)
  dsimp only
  have hslice_eq :
      (fun y : Fin N → Fin k → ℝ ↦
          S.indicator (1 : (Fin k → ℝ) × (Fin N → Fin k → ℝ) → ℝ) (y₀, y)) =
        (Set.pi univ fun _ : Fin N ↦ {z : Fin k → ℝ | ¬ (y₀ ≤ z)}).indicator 1 := by
    ext y; rw [indicator_apply, indicator_apply]; simp [S]
  have hset : {z : Fin k → ℝ | y₀ ≤ z} = Set.pi univ (fun r : Fin k ↦ Ici (y₀ r)) := by
    ext z; simp [Pi.le_def]
  have hm : MeasurableSet {z : Fin k → ℝ | y₀ ≤ z} := by
    rw [hset]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  have hslice_meas :
      MeasurableSet (Set.pi univ fun _ : Fin N ↦ {z : Fin k → ℝ | ¬ (y₀ ≤ z)}) :=
    MeasurableSet.univ_pi fun _ ↦ hm.compl
  rw [hslice_eq, integral_indicator_one hslice_meas, measureReal_def, Measure.pi_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  congr 1
  rw [← measureReal_def, show {z : Fin k → ℝ | ¬ (y₀ ≤ z)} = {z : Fin k → ℝ | y₀ ≤ z}ᶜ from rfl,
    probReal_compl_eq_one_sub hm, hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma uniformMeasure_real_Ici_of_mem {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Ici x) = 1 - x := by
  rw [measureReal_def, TauCeti.Probability.uniformMeasure_Ici zero_lt_one hx.1.le,
    sub_zero, div_one, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]

/-- Exact computation `paretoProb (uniformMeasure 0 1) 1 2 = 1 / 2`. -/
theorem paretoProb_uniform_one_two :
    paretoProb (TauCeti.Probability.uniformMeasure 0 1) 1 2 = 1 / 2 := by
  let u := TauCeti.Probability.uniformMeasure 0 1
  rw [paretoProb_succ_eq_integral u 1 1]
  let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e1 (Measure.pi fun _ : Fin 1 ↦ u) u :=
    measurePreserving_eval (fun _ : Fin 1 ↦ u) 0
  let g : ℝ → ℝ := fun x ↦ 1 - u.real (Ici x)
  have hcomp :
      (fun y₀ : Fin 1 → ℝ ↦ (1 - ∏ r : Fin 1, u.real (Ici (y₀ r))) ^ 1) =
        fun y₀ : Fin 1 → ℝ ↦ g (e1 y₀) := by ext y₀; simp [g, e1]
  rw [hcomp, hmp.integral_comp']
  have hae : g =ᵐ[u] fun x : ℝ ↦ x := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    dsimp only [g]; rw [uniformMeasure_real_Ici_of_mem hx]; ring
  rw [integral_congr_ae hae, TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]
  norm_num

/-- Exact value `weakParetoProb (Ber(1, 0, 1/2)) 1 2 = 3 / 4`. -/
theorem weakParetoProb_bernoulli_half_one_two :
    weakParetoProb (bernoulliMeasure (1 : ℝ) 0 pHalf) 1 2 = 3 / 4 := by
  rw [weakParetoProb_bernoulli_eq pHalf 1 (by norm_num),
    show (Finset.Iic 1 : Finset ℕ) = {0, 1} from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pHalf_def]
  norm_num

/-- At `(k, n) = (1, 2)`, the strong (and weak) Pareto probability for `uniformMeasure 0 1` is
strictly smaller than the weak Pareto probability for `Ber(1, 0, 1/2)`. -/
theorem paretoProb_uniform_lt_weakParetoProb_bernoulli_half_one_two :
    paretoProb (TauCeti.Probability.uniformMeasure 0 1) 1 2 <
      weakParetoProb (bernoulliMeasure (1 : ℝ) 0 pHalf) 1 2 := by
  rw [paretoProb_uniform_one_two, weakParetoProb_bernoulli_half_one_two]
  norm_num

/-- Weak-Pareto formulation of `paretoProb_uniform_lt_weakParetoProb_bernoulli_half_one_two`. -/
theorem weakParetoProb_uniform_lt_weakParetoProb_bernoulli_half_one_two :
    weakParetoProb (TauCeti.Probability.uniformMeasure 0 1) 1 2 <
      weakParetoProb (bernoulliMeasure (1 : ℝ) 0 pHalf) 1 2 := by
  have hns := nullSingletonClass_uniformMeasure_zero_one
  rw [← paretoProb_eq_weakParetoProb_of_nullSingletonClass
    (TauCeti.Probability.uniformMeasure 0 1) (by norm_num) 2]
  exact paretoProb_uniform_lt_weakParetoProb_bernoulli_half_one_two

/-- For every fixed `k ≥ 1` and `p ∈ (0, 1)`, the uniform Pareto probability is eventually strictly
smaller than the weak Bernoulli Pareto probability as `n → ∞`. -/
theorem eventually_paretoProb_uniform_lt_weakParetoProb_bernoulli (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      paretoProb (TauCeti.Probability.uniformMeasure 0 1) k n <
        weakParetoProb (bernoulliMeasure (1 : ℝ) 0 p) k n :=
  (tendsto_paretoProb_atTop_zero (TauCeti.Probability.uniformMeasure 0 1) k).eventually_lt
    (tendsto_weakParetoProb_bernoulli p hp0 hp1 hk) (pow_pos hp0 k)

/-- Weak-Pareto formulation of `eventually_paretoProb_uniform_lt_weakParetoProb_bernoulli`. -/
theorem eventually_weakParetoProb_uniform_lt_weakParetoProb_bernoulli (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      weakParetoProb (TauCeti.Probability.uniformMeasure 0 1) k n <
        weakParetoProb (bernoulliMeasure (1 : ℝ) 0 p) k n := by
  have hns := nullSingletonClass_uniformMeasure_zero_one
  refine (eventually_paretoProb_uniform_lt_weakParetoProb_bernoulli p hp0 hp1 hk).mono
    fun n hn ↦ ?_
  rwa [← paretoProb_eq_weakParetoProb_of_nullSingletonClass _ hk n]

/-- Exact value `weakParetoProb (Ber(1, 0, 1/2)) 2 3 = 35 / 64`. -/
theorem weakParetoProb_bernoulli_half_two_three :
    weakParetoProb (bernoulliMeasure (1 : ℝ) 0 pHalf) 2 3 = 35 / 64 := by
  rw [weakParetoProb_bernoulli_eq pHalf 2 (by norm_num),
    show (Finset.Iic 2 : Finset ℕ) = {0, 1, 2} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pHalf_def]
  norm_num

private lemma intervalIntegral_quad (a b c : ℝ) :
    ∫ x in (0 : ℝ)..1, (a + b * x + c * x ^ 2) = a + b / 2 + c / 3 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul b (fun x : ℝ ↦ x),
    intervalIntegral.integral_const_mul c (fun x : ℝ ↦ x ^ 2), integral_id, integral_pow]
  · simp only [smul_eq_mul, sub_zero, one_mul]
    ring
  · exact intervalIntegrable_const
  · exact continuous_id.continuousOn.intervalIntegrable.const_mul _
  · exact (continuous_const.add
      (continuous_const.mul continuous_id)).continuousOn.intervalIntegrable
  · exact (continuous_id.pow 2).continuousOn.intervalIntegrable.const_mul _

private def finTwoEquiv : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) where
  toFun z := ![z.1, z.2]
  invFun v := (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i <;> [exact measurable_fst; exact measurable_snd]
  measurable_invFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)

private lemma finTwoEquiv_apply (z : ℝ × ℝ) : finTwoEquiv z = ![z.1, z.2] := rfl

private lemma measurePreserving_finTwoEquiv (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving finTwoEquiv (μ.prod μ) (Measure.pi fun _ : Fin 2 ↦ μ) := by
  refine ⟨finTwoEquiv.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : finTwoEquiv ⁻¹' Set.pi univ s = s 0 ×ˢ s 1 := by
    ext ⟨x, y⟩; simp [finTwoEquiv_apply, Set.mem_pi, Fin.forall_fin_two]
  rw [Measure.map_apply finTwoEquiv.measurable (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
    Fin.prod_univ_two]

/-- Exact computation `paretoProb (uniformMeasure 0 1) 2 3 = 11 / 18`. -/
theorem paretoProb_uniform_two_three :
    paretoProb (TauCeti.Probability.uniformMeasure 0 1) 2 3 = 11 / 18 := by
  let u := TauCeti.Probability.uniformMeasure 0 1
  rw [paretoProb_succ_eq_integral u 2 2]
  have hmp := measurePreserving_finTwoEquiv u
  let G : (Fin 2 → ℝ) → ℝ := fun y₀ ↦ (1 - ∏ r : Fin 2, u.real (Ici (y₀ r))) ^ 2
  change (∫ y₀ : Fin 2 → ℝ, G y₀ ∂(Measure.pi fun _ : Fin 2 ↦ u)) = 11 / 18
  rw [← hmp.integral_comp' G]
  let g : ℝ × ℝ → ℝ := fun z ↦ (1 - u.real (Ici z.1) * u.real (Ici z.2)) ^ 2
  have hg_eq : (fun z : ℝ × ℝ ↦ G (finTwoEquiv z)) = g := by
    ext ⟨x, y⟩; dsimp only [G, g]; rw [finTwoEquiv_apply]; simp [Fin.prod_univ_two]
  rw [hg_eq]
  have hae : ∀ᵐ z : ℝ × ℝ ∂(u.prod u), z.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioc (0 : ℝ) 1 :=
    ((measurePreserving_fst (μ := u) (ν := u)).quasiMeasurePreserving.ae
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure).and
      ((measurePreserving_snd (μ := u) (ν := u)).quasiMeasurePreserving.ae
        TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
  let h : ℝ × ℝ → ℝ := fun z ↦ (z.1 + (1 - z.1) * z.2) ^ 2
  have hcongr : g =ᵐ[u.prod u] h := by
    filter_upwards [hae] with ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only [g, h, u]
    rw [uniformMeasure_real_Ici_of_mem hx, uniformMeasure_real_Ici_of_mem hy]
    ring_nf
  have hh_int : Integrable h (u.prod u) := by
    have hh_cont : Continuous h := by dsimp only [h]; fun_prop
    refine Integrable.of_bound hh_cont.aestronglyMeasurable 1 ?_
    filter_upwards [hae] with ⟨x, y⟩ ⟨hx, hy⟩
    have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h0 : 0 ≤ x + (1 - x) * y := add_nonneg hx.1.le (mul_nonneg h1mx hy.1.le)
    have h1 : x + (1 - x) * y ≤ 1 := by linarith [mul_le_of_le_one_right h1mx hy.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ h0 h1
  rw [integral_congr_ae hcongr, integral_prod h hh_int]
  have hinner : ∀ x : ℝ, (∫ y : ℝ, (x + (1 - x) * y) ^ 2 ∂u) = (1 + x + x ^ 2) / 3 := fun x ↦ by
    dsimp only [u]
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
      show (fun y : ℝ ↦ (x + (1 - x) * y) ^ 2) =
        fun y ↦ x ^ 2 + (2 * x * (1 - x)) * y + (1 - x) ^ 2 * y ^ 2 from by ext y; ring,
      intervalIntegral_quad]
    ring
  dsimp only [h]
  simp_rw [hinner]
  dsimp only [u]
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
    show (fun x : ℝ ↦ (1 + x + x ^ 2) / 3) =
      fun x ↦ (1 / 3 : ℝ) + (1 / 3 : ℝ) * x + (1 / 3 : ℝ) * x ^ 2 from by ext x; ring,
    intervalIntegral_quad]
  norm_num

/-- At `(k, n) = (2, 3)`, the weak Pareto probability for `Ber(1, 0, 1/2)` is strictly smaller
than the strong (and weak) Pareto probability for `uniformMeasure 0 1`. -/
theorem weakParetoProb_bernoulli_half_lt_paretoProb_uniform_two_three :
    weakParetoProb (bernoulliMeasure (1 : ℝ) 0 pHalf) 2 3 <
      paretoProb (TauCeti.Probability.uniformMeasure 0 1) 2 3 := by
  rw [weakParetoProb_bernoulli_half_two_three, paretoProb_uniform_two_three]
  norm_num

/-- Weak-Pareto formulation of `weakParetoProb_bernoulli_half_lt_paretoProb_uniform_two_three`. -/
theorem weakParetoProb_bernoulli_half_lt_weakParetoProb_uniform_two_three :
    weakParetoProb (bernoulliMeasure (1 : ℝ) 0 pHalf) 2 3 <
      weakParetoProb (TauCeti.Probability.uniformMeasure 0 1) 2 3 := by
  have hns := nullSingletonClass_uniformMeasure_zero_one
  rw [← paretoProb_eq_weakParetoProb_of_nullSingletonClass
    (TauCeti.Probability.uniformMeasure 0 1) (by norm_num) 3]
  exact weakParetoProb_bernoulli_half_lt_paretoProb_uniform_two_three

end NonOrdering

/-! ### 5. Multinomial Cell Counts, Joint Probability, and Variance -/

section MultinomialAndVariance

/-- Cell counts `(B_{00}, B_{01}, B_{10}, B_{11})` for two `k`-dimensional vectors `x₀, x₁`,
indexed by `Fin 4` as `0 ↔ (≤ 0, ≤ 0)`, `1 ↔ (≤ 0, > 0)`, `2 ↔ (> 0, ≤ 0)`, `3 ↔ (> 0, > 0)`.
On `{0, 1}`-valued vectors this counts `(0, 0)`, `(0, 1)`, `(1, 0)`, and `(1, 1)` pairs. -/
def bernoulliCellCounts {k : ℕ} (x₀ x₁ : Fin k → ℝ) : Fin 4 → ℕ :=
  fun i ↦ (Finset.univ.filter fun r : Fin k ↦
    (if x₀ r ≤ 0 then (if x₁ r ≤ 0 then (0 : Fin 4) else 1)
      else (if x₁ r ≤ 0 then 2 else 3)) = i).card

/-- Unfolding lemma for `bernoulliCellCounts`. -/
theorem bernoulliCellCounts_def {k : ℕ} (x₀ x₁ : Fin k → ℝ) (i : Fin 4) :
    bernoulliCellCounts x₀ x₁ i =
      (Finset.univ.filter fun r : Fin k ↦
        (if x₀ r ≤ 0 then (if x₁ r ≤ 0 then (0 : Fin 4) else 1)
          else (if x₁ r ≤ 0 then 2 else 3)) = i).card :=
  rfl

private lemma bernoulliCellCounts_filter {k : ℕ} (x₀ x₁ : Fin k → ℝ) (i : Fin 4)
    (P : ℝ → ℝ → Prop) [DecidablePred (fun r : Fin k ↦ P (x₀ r) (x₁ r))]
    (hP : ∀ a b : ℝ, ((if a ≤ 0 then (if b ≤ 0 then (0 : Fin 4) else 1)
      else (if b ≤ 0 then 2 else 3)) = i) ↔ P a b) :
    bernoulliCellCounts x₀ x₁ i = (Finset.univ.filter fun r : Fin k ↦ P (x₀ r) (x₁ r)).card :=
  congrArg Finset.card (Finset.filter_congr fun r _ ↦ hP (x₀ r) (x₁ r))

/-- Evaluation of `bernoulliCellCounts` at cell `0` (`(≤ 0, ≤ 0)`). -/
theorem bernoulliCellCounts_zero {k : ℕ} (x₀ x₁ : Fin k → ℝ) :
    bernoulliCellCounts x₀ x₁ 0 = (Finset.univ.filter fun r : Fin k ↦ x₀ r ≤ 0 ∧ x₁ r ≤ 0).card :=
  bernoulliCellCounts_filter x₀ x₁ 0 (fun a b ↦ a ≤ 0 ∧ b ≤ 0) fun a b ↦ by
    by_cases h0 : a ≤ 0 <;> by_cases h1 : b ≤ 0 <;> simp [h0, h1, Fin.ext_iff]

/-- Evaluation of `bernoulliCellCounts` at cell `1` (`(≤ 0, > 0)`). -/
theorem bernoulliCellCounts_one {k : ℕ} (x₀ x₁ : Fin k → ℝ) :
    bernoulliCellCounts x₀ x₁ 1 = (Finset.univ.filter fun r : Fin k ↦ x₀ r ≤ 0 ∧ 0 < x₁ r).card :=
  bernoulliCellCounts_filter x₀ x₁ 1 (fun a b ↦ a ≤ 0 ∧ 0 < b) fun a b ↦ by
    by_cases h0 : a ≤ 0 <;> by_cases h1 : b ≤ 0 <;>
      first | simp [h0, h1, h1.not_gt] | simp [h0, h1, not_le.mp h1]

/-- Evaluation of `bernoulliCellCounts` at cell `2` (`(> 0, ≤ 0)`). -/
theorem bernoulliCellCounts_two {k : ℕ} (x₀ x₁ : Fin k → ℝ) :
    bernoulliCellCounts x₀ x₁ 2 = (Finset.univ.filter fun r : Fin k ↦ 0 < x₀ r ∧ x₁ r ≤ 0).card :=
  bernoulliCellCounts_filter x₀ x₁ 2 (fun a b ↦ 0 < a ∧ b ≤ 0) fun a b ↦ by
    by_cases h0 : a ≤ 0 <;> by_cases h1 : b ≤ 0 <;>
      first | simp [h0, h1, h0.not_gt, Fin.ext_iff] | simp [h0, h1, not_le.mp h0]

/-- Evaluation of `bernoulliCellCounts` at cell `3` (`(> 0, > 0)`). -/
theorem bernoulliCellCounts_three {k : ℕ} (x₀ x₁ : Fin k → ℝ) :
    bernoulliCellCounts x₀ x₁ 3 = (Finset.univ.filter fun r : Fin k ↦ 0 < x₀ r ∧ 0 < x₁ r).card :=
  bernoulliCellCounts_filter x₀ x₁ 3 (fun a b ↦ 0 < a ∧ 0 < b) fun a b ↦ by
    by_cases h0 : a ≤ 0 <;> by_cases h1 : b ≤ 0 <;>
      first | simp [h0, h1, h0.not_gt, Fin.ext_iff] | simp [h0, h1, h1.not_gt, Fin.ext_iff] |
        simp [h0, h1, not_le.mp h0, not_le.mp h1]

/-- The four cell counts of `bernoulliCellCounts` always sum to `k`. -/
@[simp]
theorem sum_bernoulliCellCounts {k : ℕ} (x₀ x₁ : Fin k → ℝ) :
    ∑ i : Fin 4, bernoulliCellCounts x₀ x₁ i = k := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Fin 4)))
    (f := fun r ↦ if x₀ r ≤ 0 then (if x₁ r ≤ 0 then (0 : Fin 4) else 1)
      else (if x₁ r ≤ 0 then 2 else 3))
    (fun _ _ ↦ Finset.mem_univ _)
  simpa [bernoulliCellCounts] using h.symm

/-- On `{0, 1}`-valued vectors, `bernoulliCellCounts` counts exact `(0,0), (0,1), (1,0), (1,1)`
coordinate pairs. -/
theorem bernoulliCellCounts_eq_of_mem_zero_one {k : ℕ} {x₀ x₁ : Fin k → ℝ}
    (hx₀ : ∀ r, x₀ r = 0 ∨ x₀ r = 1) (hx₁ : ∀ r, x₁ r = 0 ∨ x₁ r = 1) :
    bernoulliCellCounts x₀ x₁ 0 =
        (Finset.univ.filter fun r : Fin k ↦ x₀ r = 0 ∧ x₁ r = 0).card ∧
      bernoulliCellCounts x₀ x₁ 1 =
        (Finset.univ.filter fun r : Fin k ↦ x₀ r = 0 ∧ x₁ r = 1).card ∧
      bernoulliCellCounts x₀ x₁ 2 =
        (Finset.univ.filter fun r : Fin k ↦ x₀ r = 1 ∧ x₁ r = 0).card ∧
      bernoulliCellCounts x₀ x₁ 3 =
        (Finset.univ.filter fun r : Fin k ↦ x₀ r = 1 ∧ x₁ r = 1).card := by
  have hle0 : ∀ r, x₀ r ≤ 0 ↔ x₀ r = 0 := fun r ↦ by rcases hx₀ r with h | h <;> simp [h]
  have hlt0 : ∀ r, 0 < x₀ r ↔ x₀ r = 1 := fun r ↦ by rcases hx₀ r with h | h <;> simp [h]
  have hle1 : ∀ r, x₁ r ≤ 0 ↔ x₁ r = 0 := fun r ↦ by rcases hx₁ r with h | h <;> simp [h]
  have hlt1 : ∀ r, 0 < x₁ r ↔ x₁ r = 1 := fun r ↦ by rcases hx₁ r with h | h <;> simp [h]
  rw [bernoulliCellCounts_zero, bernoulliCellCounts_one, bernoulliCellCounts_two,
    bernoulliCellCounts_three]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    refine congrArg Finset.card (Finset.filter_congr fun r _ ↦ ?_)
    simp [hle0 r, hlt0 r, hle1 r, hlt1 r]

/-- The multinomial cell-probability vector `((1 - p)^2, p(1 - p), p(1 - p), p^2)` in the
standard 3-simplex `StdSimplex NNReal (Fin 4)`. -/
def bernoulliCellProbs (p : unitInterval) : Convexity.StdSimplex NNReal (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm
    ![unitInterval.toNNReal (σ p) ^ 2,
      unitInterval.toNNReal p * unitInterval.toNNReal (σ p),
      unitInterval.toNNReal p * unitInterval.toNNReal (σ p),
      unitInterval.toNNReal p ^ 2]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h := unitInterval.toNNReal_add_toNNReal_symm p
    rw [show unitInterval.toNNReal (σ p) ^ 2 +
        unitInterval.toNNReal p * unitInterval.toNNReal (σ p) +
        unitInterval.toNNReal p * unitInterval.toNNReal (σ p) + unitInterval.toNNReal p ^ 2 =
      (unitInterval.toNNReal p + unitInterval.toNNReal (σ p)) ^ 2 by ring, h, one_pow]

/-- Real value of the `0`-th weight `(1 - p)^2` of `bernoulliCellProbs p`. -/
theorem bernoulliCellProbs_weights_zero (p : unitInterval) :
    ((bernoulliCellProbs p).weights 0 : ℝ) = (1 - (p : ℝ)) ^ 2 := by simp [bernoulliCellProbs]

/-- Real value of the `1`-st weight `p(1 - p)` of `bernoulliCellProbs p`. -/
theorem bernoulliCellProbs_weights_one (p : unitInterval) :
    ((bernoulliCellProbs p).weights 1 : ℝ) = (p : ℝ) * (1 - (p : ℝ)) := by
  simp [bernoulliCellProbs]

/-- Real value of the `2`-nd weight `p(1 - p)` of `bernoulliCellProbs p`. -/
theorem bernoulliCellProbs_weights_two (p : unitInterval) :
    ((bernoulliCellProbs p).weights 2 : ℝ) = (p : ℝ) * (1 - (p : ℝ)) := by
  simp [bernoulliCellProbs]

/-- Real value of the `3`-rd weight `p^2` of `bernoulliCellProbs p`. -/
theorem bernoulliCellProbs_weights_three (p : unitInterval) :
    ((bernoulliCellProbs p).weights 3 : ℝ) = (p : ℝ) ^ 2 := by simp [bernoulliCellProbs]

private def cellIdx (a b : ℝ) : Fin 4 :=
  if a ≤ 0 then (if b ≤ 0 then 0 else 1) else (if b ≤ 0 then 2 else 3)

private lemma measurable_cellIdx : Measurable fun z : ℝ × ℝ ↦ cellIdx z.1 z.2 :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
      measurable_const)
    (Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
      measurable_const)

private lemma map_cellIdx (p : unitInterval) :
    (Measure.pi fun _ : Fin 2 ↦ bernoulliMeasure (1 : ℝ) 0 p).map
        (fun v : Fin 2 → ℝ ↦ cellIdx (v 0) (v 1)) =
      TauCeti.Probability.categoricalMeasure (bernoulliCellProbs p) := by
  let μ := bernoulliMeasure (1 : ℝ) 0 p
  let f : (Fin 2 → ℝ) → Fin 4 := fun v ↦ cellIdx (v 0) (v 1)
  have hf : Measurable f :=
    measurable_cellIdx.comp (Measurable.prodMk (measurable_pi_apply 0) (measurable_pi_apply 1))
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [Measure.map_apply hf (measurableSet_singleton i),
    TauCeti.Probability.categoricalMeasure_singleton]
  have hpre : ∀ a b : Set ℝ,
      (∀ v : Fin 2 → ℝ, f v = i ↔ v 0 ∈ a ∧ v 1 ∈ b) →
      (Measure.pi fun _ : Fin 2 ↦ μ) (f ⁻¹' {i}) = μ a * μ b := by
    intro a b h
    have heq : f ⁻¹' {i} = Set.pi univ (fun j : Fin 2 ↦ if j = 0 then a else b) := by
      ext v; simpa [Set.mem_pi, Fin.forall_fin_two] using h v
    rw [heq, Measure.pi_pi, Fin.prod_univ_two]; simp
  have hμ_Iic : μ (Iic (0 : ℝ)) = (unitInterval.toNNReal (σ p) : ℝ≥0∞) :=
    bernoulliMeasure_apply_of_notMem_of_mem p measurableSet_Iic (by norm_num) le_rfl
  have hμ_Ioi : μ (Ioi (0 : ℝ)) = (unitInterval.toNNReal p : ℝ≥0∞) :=
    bernoulliMeasure_apply_of_mem_of_notMem p measurableSet_Ioi zero_lt_one (lt_irrefl 0)
  fin_cases i
  · rw [hpre (Iic 0) (Iic 0) fun v ↦ by
        by_cases h0 : v 0 ≤ 0 <;> by_cases h1 : v 1 ≤ 0 <;> simp [f, cellIdx, h0, h1, Fin.ext_iff],
      hμ_Iic, ← ENNReal.coe_mul, ← pow_two]; rfl
  · rw [hpre (Iic 0) (Ioi 0) fun v ↦ by
        by_cases h0 : v 0 ≤ 0 <;> by_cases h1 : v 1 ≤ 0 <;>
          simp [f, cellIdx, h0, h1, Fin.ext_iff]; simp_all,
      hμ_Iic, hμ_Ioi, ← ENNReal.coe_mul, mul_comm]; rfl
  · rw [hpre (Ioi 0) (Iic 0) fun v ↦ by
        by_cases h0 : v 0 ≤ 0 <;> by_cases h1 : v 1 ≤ 0 <;>
          simp [f, cellIdx, h0, h1, Fin.ext_iff]; simp_all,
      hμ_Ioi, hμ_Iic, ← ENNReal.coe_mul]; rfl
  · rw [hpre (Ioi 0) (Ioi 0) fun v ↦ by
        by_cases h0 : v 0 ≤ 0 <;> by_cases h1 : v 1 ≤ 0 <;>
          simp [f, cellIdx, h0, h1, Fin.ext_iff]; simp_all,
      hμ_Ioi, ← ENNReal.coe_mul, ← pow_two]; rfl

private lemma measurePreserving_curryFinTwo {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (fun (x : Fin 2 × Fin k → α) (r : Fin k) (i : Fin 2) ↦ x (i, r))
      (Measure.pi fun _ : Fin 2 × Fin k ↦ μ)
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin 2 ↦ μ) := by
  let e : (Fin k → Fin 2 → α) ≃ᵐ (Fin 2 × Fin k → α) :=
    { toFun := fun f q ↦ f q.2 q.1
      invFun := fun x r i ↦ x (i, r)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun q ↦
        (measurable_pi_apply q.1).comp (measurable_pi_apply q.2)
      measurable_invFun := measurable_pi_iff.mpr fun r ↦
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, r) }
  have he : MeasurePreserving e
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin 2 ↦ μ)
      (Measure.pi fun _ : Fin 2 × Fin k ↦ μ) := by
    refine ⟨e.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hpre : e ⁻¹' Set.pi univ s =
        Set.pi univ (fun r : Fin k ↦ Set.pi univ (fun i : Fin 2 ↦ s (i, r))) := by
      ext f; dsimp only [e]
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Prod.forall,
        Fin.forall_fin_two]
      exact ⟨fun ⟨h0, h1⟩ r ↦ ⟨h0 r, h1 r⟩, fun h ↦ ⟨fun r ↦ (h r).1, fun r ↦ (h r).2⟩⟩
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact ((Fintype.prod_prod_type fun p : Fin 2 × Fin k ↦ μ (s p)).trans
      (Finset.prod_comm (f := fun (i : Fin 2) (r : Fin k) ↦ μ (s (i, r))))).symm
  exact he.symm

private lemma hasLaw_bernoulliCellCounts_pi (p : unitInterval) (k : ℕ) :
    HasLaw
      (fun x : Fin 2 × Fin k → ℝ ↦ bernoulliCellCounts (fun r ↦ x (0, r)) fun r ↦ x (1, r))
      (TauCeti.Probability.multinomialMeasure k (bernoulliCellProbs p))
      (Measure.pi fun _ : Fin 2 × Fin k ↦ bernoulliMeasure (1 : ℝ) 0 p) := by
  let μ := bernoulliMeasure (1 : ℝ) 0 p
  let P2 := Measure.pi fun _ : Fin 2 ↦ μ
  let curry : (Fin 2 × Fin k → ℝ) → (Fin k → Fin 2 → ℝ) := fun x r i ↦ x (i, r)
  have h1 : HasLaw curry (Measure.pi fun _ : Fin k ↦ P2)
      (Measure.pi fun _ : Fin 2 × Fin k ↦ μ) :=
    (measurePreserving_curryFinTwo μ k).hasLaw
  let cellVec : (Fin k → Fin 2 → ℝ) → (Fin k → Fin 4) := fun u r ↦ cellIdx (u r 0) (u r 1)
  have hf_meas : Measurable fun v : Fin 2 → ℝ ↦ cellIdx (v 0) (v 1) :=
    measurable_cellIdx.comp (Measurable.prodMk (measurable_pi_apply 0) (measurable_pi_apply 1))
  have h2 : HasLaw cellVec
      (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.categoricalMeasure (bernoulliCellProbs p))
      (Measure.pi fun _ : Fin k ↦ P2) := by
    refine ⟨(measurable_pi_iff.mpr fun r ↦ hf_meas.comp (measurable_pi_apply r)).aemeasurable, ?_⟩
    rw [show cellVec = (fun u r ↦ (fun v : Fin 2 → ℝ ↦ cellIdx (v 0) (v 1)) (u r)) from rfl,
      Measure.pi_map_pi (fun _ ↦ hf_meas.aemeasurable)]
    dsimp only [P2, μ]
    simp_rw [map_cellIdx p]
  let countVec : (Fin k → Fin 4) → (Fin 4 → ℕ) :=
    fun y i ↦ (Finset.univ.filter fun r : Fin k ↦ y r = i).card
  have h3 : HasLaw countVec
      (TauCeti.Probability.multinomialMeasure k (bernoulliCellProbs p))
      (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.categoricalMeasure (bernoulliCellProbs p)) :=
    ⟨(measurable_of_countable countVec).aemeasurable, by
      simp [countVec,
        TauCeti.Probability.map_card_filter_pi_categoricalMeasure (J := Fin k)
          (bernoulliCellProbs p)]⟩
  have hcomp := (h3.comp h2).comp h1
  dsimp only [μ] at hcomp
  have hfun : ((countVec ∘ cellVec) ∘ curry) =
      fun x : Fin 2 × Fin k → ℝ ↦ bernoulliCellCounts (fun r ↦ x (0, r)) fun r ↦ x (1, r) := by
    ext x i; rfl
  rwa [hfun] at hcomp

/-- **Multinomial cell-count distribution**: for any doubly indexed i.i.d. array `X` with
marginal law `Ber((1 : ℝ), 0, p)`, the vector of pairwise cell counts
`bernoulliCellCounts (vecPrefix X 0 k ω) (vecPrefix X 1 k ω)` follows
`multinomialMeasure k (bernoulliCellProbs p)`. -/
theorem hasLaw_bernoulliCellCounts
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun q : ℕ × ℕ ↦ X q.1 q.2) P)
    (hX : ∀ i j, HasLaw (X i j) (bernoulliMeasure (1 : ℝ) 0 p) P) (k : ℕ) :
    HasLaw (fun ω ↦ bernoulliCellCounts (vecPrefix X 0 k ω) (vecPrefix X 1 k ω))
      (TauCeti.Probability.multinomialMeasure k (bernoulliCellProbs p)) P := by
  let castPair : Fin 2 × Fin k → ℕ × ℕ := fun q ↦ (q.1.1, q.2.1)
  have h_inj : Function.Injective castPair := fun q₁ q₂ h ↦ by
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hfin : HasLaw (fun ω (q : Fin 2 × Fin k) ↦ X q.1.1 q.2.1 ω)
      (Measure.pi fun _ : Fin 2 × Fin k ↦ bernoulliMeasure (1 : ℝ) 0 p) P :=
    (hiid.precomp h_inj).hasLaw_pi fun q ↦ hX q.1.1 q.2.1
  have hres := (hasLaw_bernoulliCellCounts_pi p k).comp hfin
  simpa [Function.comp_def, vecPrefix_def] using hres

private lemma measurePreserving_prodFinTwo {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving
      (fun (z : (Fin k → α) × (Fin k → α)) (q : Fin 2 × Fin k) ↦
        if q.1 = 0 then z.1 q.2 else z.2 q.2)
      ((Measure.pi fun _ : Fin k ↦ μ).prod (Measure.pi fun _ : Fin k ↦ μ))
      (Measure.pi fun _ : Fin 2 × Fin k ↦ μ) := by
  let f : (Fin k → α) × (Fin k → α) → (Fin 2 × Fin k → α) :=
    fun z q ↦ if q.1 = 0 then z.1 q.2 else z.2 q.2
  have hf_meas : Measurable f := measurable_pi_iff.mpr fun q ↦ by
    dsimp only [f]; split_ifs
    · exact (measurable_pi_apply q.2).comp measurable_fst
    · exact (measurable_pi_apply q.2).comp measurable_snd
  refine ⟨hf_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : f ⁻¹' Set.pi univ s =
      (Set.pi univ fun r : Fin k ↦ s (0, r)) ×ˢ (Set.pi univ fun r : Fin k ↦ s (1, r)) := by
    ext ⟨x, y⟩; simp [f, Set.mem_pi, Fin.forall_fin_two]
  rw [Measure.map_apply hf_meas (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, Fintype.prod_prod_type, Fin.prod_univ_two]

private lemma hasLaw_bernoulliCellCounts_prod_bool (p : unitInterval) (k : ℕ) :
    HasLaw
      (fun z : (Fin k → Bool) × (Fin k → Bool) ↦
        bernoulliCellCounts (fun r ↦ if z.1 r then (1 : ℝ) else 0)
          (fun r ↦ if z.2 r then (1 : ℝ) else 0))
      (TauCeti.Probability.multinomialMeasure k (bernoulliCellProbs p))
      ((Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false p).prod
        (Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false p)) := by
  let β := bernoulliMeasure true false p
  let νk := Measure.pi fun _ : Fin k ↦ β
  let μ := bernoulliMeasure (1 : ℝ) 0 p
  let μk := Measure.pi fun _ : Fin k ↦ μ
  let ψk : (Fin k → Bool) → (Fin k → ℝ) := fun b r ↦ if b r then 1 else 0
  have hψk_meas : Measurable ψk := measurable_pi_iff.mpr fun _ ↦ measurable_of_countable _
  have h0 := hasLaw_toRealBool p
  have hψk_map : νk.map ψk = μk := by
    rw [show ψk = fun b r ↦ (fun c : Bool ↦ if c then (1 : ℝ) else 0) (b r) from rfl,
      Measure.pi_map_pi (fun _ ↦ h0.aemeasurable)]
    dsimp only [μk, μ]
    simp [h0.map_eq]
  have hprod_law : HasLaw (fun z : (Fin k → Bool) × (Fin k → Bool) ↦ (ψk z.1, ψk z.2))
      (μk.prod μk) (νk.prod νk) := by
    refine ⟨(hψk_meas.prodMap hψk_meas).aemeasurable, ?_⟩
    rw [show (fun z : (Fin k → Bool) × (Fin k → Bool) ↦ (ψk z.1, ψk z.2)) = Prod.map ψk ψk
      from rfl, ← Measure.map_prod_map νk νk hψk_meas hψk_meas, hψk_map]
  have hmp := (hasLaw_bernoulliCellCounts_pi p k).comp (measurePreserving_prodFinTwo μ k).hasLaw
  have hfun :
      ((fun x : Fin 2 × Fin k → ℝ ↦
          bernoulliCellCounts (fun r ↦ x (0, r)) fun r ↦ x (1, r)) ∘
        fun (z : (Fin k → ℝ) × (Fin k → ℝ)) (q : Fin 2 × Fin k) ↦
          if q.1 = 0 then z.1 q.2 else z.2 q.2) =
      fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦ bernoulliCellCounts z.1 z.2 := by ext z i; simp
  rw [hfun] at hmp
  exact hmp.comp hprod_law

private lemma or_filter_card_eq {k : ℕ} (b₀ b₁ : Fin k → Bool) :
    let v := bernoulliCellCounts (fun r ↦ if b₀ r then (1 : ℝ) else 0)
      (fun r ↦ if b₁ r then (1 : ℝ) else 0)
    (Finset.univ.filter fun r : Fin k ↦ b₀ r = true).card = v 2 + v 3 ∧
      (Finset.univ.filter fun r : Fin k ↦ b₁ r = true).card = v 1 + v 3 ∧
      (Finset.univ.filter fun r : Fin k ↦ (b₀ r || b₁ r) = true).card = v 1 + v 2 + v 3 := by
  intro v
  let x₀ : Fin k → ℝ := fun r ↦ if b₀ r then 1 else 0
  let x₁ : Fin k → ℝ := fun r ↦ if b₁ r then 1 else 0
  have hx₀ : ∀ r, x₀ r = 0 ∨ x₀ r = 1 := fun r ↦ by cases h : b₀ r <;> simp [x₀, h]
  have hx₁ : ∀ r, x₁ r = 0 ∨ x₁ r = 1 := fun r ↦ by cases h : b₁ r <;> simp [x₁, h]
  obtain ⟨_, h1, h2, h3⟩ := bernoulliCellCounts_eq_of_mem_zero_one hx₀ hx₁
  have hb0_1 : ∀ r, b₀ r = true ↔ x₀ r = 1 := fun r ↦ by cases h : b₀ r <;> simp [x₀, h]
  have hb1_1 : ∀ r, b₁ r = true ↔ x₁ r = 1 := fun r ↦ by cases h : b₁ r <;> simp [x₁, h]
  let f01 := Finset.univ.filter fun r : Fin k ↦ x₀ r = 0 ∧ x₁ r = 1
  let f10 := Finset.univ.filter fun r : Fin k ↦ x₀ r = 1 ∧ x₁ r = 0
  let f11 := Finset.univ.filter fun r : Fin k ↦ x₀ r = 1 ∧ x₁ r = 1
  have hd0 : Disjoint f10 f11 := by rw [Finset.disjoint_filter]; intro r _ a b; linarith [a.2, b.2]
  have hd1 : Disjoint f01 f11 := by rw [Finset.disjoint_filter]; intro r _ a b; linarith [a.1, b.1]
  have hd2 : Disjoint f01 (f10 ∪ f11) := Finset.disjoint_union_right.mpr
    ⟨by rw [Finset.disjoint_filter]; intro r _ a b; linarith [a.1, b.1], hd1⟩
  have hs0 : (Finset.univ.filter fun r : Fin k ↦ b₀ r = true) = f10 ∪ f11 := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hb0_1,
      f10, f11]; rcases hx₁ r with hr | hr <;> simp [hr]
  have hs1 : (Finset.univ.filter fun r : Fin k ↦ b₁ r = true) = f01 ∪ f11 := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hb1_1,
      f01, f11]; rcases hx₀ r with hr | hr <;> simp [hr]
  have hs_or : (Finset.univ.filter fun r : Fin k ↦ (b₀ r || b₁ r) = true) = f01 ∪ (f10 ∪ f11) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Bool.or_eq_true, hb0_1, hb1_1, f01, f10, f11]
    rcases hx₀ r with h₀ | h₀ <;> rcases hx₁ r with h₁ | h₁ <;> simp [h₀, h₁]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs0, Finset.card_union_of_disjoint hd0, ← h2, ← h3]
  · rw [hs1, Finset.card_union_of_disjoint hd1, ← h1, ← h3]
  · rw [hs_or, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd0,
      ← h1, ← h2, ← h3, add_assoc]

/-- Exact multinomial formula for the joint probability that the first two Bernoulli vectors both
belong to the strong Pareto front (`2 ≤ n`). -/
theorem jointParetoProb_bernoulli_eq (p : unitInterval) (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    jointParetoProb (bernoulliMeasure (1 : ℝ) 0 p) k n =
      ∑ v ∈ (Finset.piAntidiag Finset.univ k).filter (fun v : Fin 4 → ℕ ↦ 1 ≤ v 1 ∧ 1 ≤ v 2),
        TauCeti.Probability.multinomialWeightReal (bernoulliCellProbs p).weights v *
          (1 - (p : ℝ) ^ v 3 * ((p : ℝ) ^ v 1 + (p : ℝ) ^ v 2 - (p : ℝ) ^ (v 1 + v 2))) ^
            (n - 2) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, n = N + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  subst hN
  rw [Nat.add_sub_cancel]
  let β : Measure Bool := bernoulliMeasure true false p
  let νk : Measure (Fin k → Bool) := Measure.pi fun _ : Fin k ↦ β
  let PN : Measure (Fin N → Fin k → Bool) := Measure.pi fun _ : Fin N ↦ νk
  let ψ : (Fin (N + 2) × Fin k → Bool) → (Fin (N + 2) × Fin k → ℝ) :=
    fun x q ↦ if x q then 1 else 0
  have hψ := hasLaw_toRealBool_pi p (N + 2) k
  let target : Set (Fin (N + 2) × Fin k → ℝ) :=
    {x | ⟨0, Nat.zero_lt_two.trans_le hn⟩ ∈ paretoSet (fun i r ↦ x (i, r)) ∧
      ⟨1, Nat.one_lt_two.trans_le hn⟩ ∈ paretoSet (fun i r ↦ x (i, r))}
  have hm0 : MeasurableSet target :=
    (measurableSet_mem_paretoSet (N + 2) k ⟨0, Nat.zero_lt_two.trans_le hn⟩).inter
      (measurableSet_mem_paretoSet (N + 2) k ⟨1, Nat.one_lt_two.trans_le hn⟩)
  rw [jointParetoProb_def, dite_eq_left hn]
  change (Measure.pi fun _ : Fin (N + 2) × Fin k ↦ bernoulliMeasure (1 : ℝ) 0 p).real target = _
  rw [← hψ.measureReal_eq hm0]
  change (Measure.pi fun _ : Fin (N + 2) × Fin k ↦ β).real (ψ ⁻¹' target) = _
  let e0 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) ↦ Fin k → Bool) 0).symm
  let e1 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin k → Bool) 0).symm
  let Φ : ((Fin k → Bool) × (Fin k → Bool)) × (Fin N → Fin k → Bool) →
      Fin (N + 2) × Fin k → Bool :=
    fun z q ↦ e0 (z.1.1, e1 (z.1.2, z.2)) q.1 q.2
  have hΦ : MeasurePreserving Φ ((νk.prod νk).prod PN)
      (Measure.pi fun _ : Fin (N + 2) × Fin k ↦ β) := by
    have ha := measurePreserving_prodAssoc νk νk PN
    have hb := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ νk) 0).symm
    have hd := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 2) ↦ νk) 0).symm
    exact (measurePreserving_uncurry_pi β (N + 2) k).comp
      (hd.comp (((MeasurePreserving.id νk).prod hb).comp ha))
  let S : Set (((Fin k → Bool) × (Fin k → Bool)) × (Fin N → Fin k → Bool)) :=
    {z | (¬ (∀ r : Fin k, z.1.1 r = true → z.1.2 r = true) ∧
          ¬ (∀ r : Fin k, z.1.2 r = true → z.1.1 r = true)) ∧
        ∀ j : Fin N, ¬ (∀ r : Fin k, z.1.1 r = true → z.2 j r = true) ∧
          ¬ (∀ r : Fin k, z.1.2 r = true → z.2 j r = true)}
  have hpre : Φ ⁻¹' (ψ ⁻¹' target) = S := by
    ext ⟨⟨b₀, b₁⟩, b⟩
    have he0 : e0 (b₀, e1 (b₁, b)) 0 = b₀ := by simp [e0]
    have he1 : e0 (b₀, e1 (b₁, b)) 1 = b₁ := by
      change e0 (b₀, e1 (b₁, b)) (Fin.succ 0) = b₁; simp [e0, e1]
    have he_succ : ∀ j : Fin N, e0 (b₀, e1 (b₁, b)) j.succ.succ = b j := fun j ↦ by simp [e0, e1]
    simp only [target, mem_preimage, mem_ofPred_eq, mem_paretoSet_iff, isParetoMax_def, Pi.le_def,
      toRealBool_le_iff, S, ψ]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨⟨fun h ↦ h0 1 (by simp) fun r ↦ by simpa [Φ, he0, he1] using h r,
        fun h ↦ h1 0 (by simp) fun r ↦ by simpa [Φ, he0, he1] using h r⟩, fun j ↦
        ⟨fun h ↦ h0 j.succ.succ (Fin.succ_ne_zero _) fun r ↦ by simpa [Φ, he0, he_succ j] using h r,
         fun h ↦ h1 j.succ.succ (by simp [Fin.ext_iff]) fun r ↦ by
           simpa [Φ, he1, he_succ j] using h r⟩⟩
    · rintro ⟨⟨h01, h10⟩, hrest⟩
      refine ⟨fun i hi hle ↦ ?_, fun i hi hle ↦ ?_⟩
      · induction i using Fin.cases with
        | zero => exact (hi rfl).elim
        | succ m =>
          induction m using Fin.cases with
          | zero => exact h01 fun r ↦ by simpa [Φ, he0, he1] using hle r
          | succ j => exact (hrest j).1 fun r ↦ by simpa [Φ, he0, he_succ j] using hle r
      · induction i using Fin.cases with
        | zero => exact h10 fun r ↦ by simpa [Φ, he0, he1] using hle r
        | succ m =>
          induction m using Fin.cases with
          | zero => exact (hi rfl).elim
          | succ j => exact (hrest j).2 fun r ↦ by simpa [Φ, he1, he_succ j] using hle r
  rw [← hΦ.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet, hpre,
    ← integral_indicator_one (MeasurableSet.of_discrete : MeasurableSet S),
    integral_prod _ Integrable.of_finite]
  let g : (Fin 4 → ℕ) → ℝ := fun v ↦
    if 1 ≤ v 1 ∧ 1 ≤ v 2 then
      (1 - (p : ℝ) ^ v 3 * ((p : ℝ) ^ v 1 + (p : ℝ) ^ v 2 - (p : ℝ) ^ (v 1 + v 2))) ^ N
    else 0
  let counts : (Fin k → Bool) × (Fin k → Bool) → Fin 4 → ℕ :=
    fun z ↦ bernoulliCellCounts (fun r ↦ if z.1 r then (1 : ℝ) else 0)
      (fun r ↦ if z.2 r then (1 : ℝ) else 0)
  have hinner : ∀ z : (Fin k → Bool) × (Fin k → Bool),
      (∫ b : Fin N → Fin k → Bool,
          S.indicator (1 : ((Fin k → Bool) × (Fin k → Bool)) × (Fin N → Fin k → Bool) → ℝ)
            (z, b) ∂PN) = g (counts z) := by
    intro ⟨b₀, b₁⟩
    let x₀ : Fin k → ℝ := fun r ↦ if b₀ r then 1 else 0
    let x₁ : Fin k → ℝ := fun r ↦ if b₁ r then 1 else 0
    have hx₀ : ∀ r, x₀ r = 0 ∨ x₀ r = 1 := fun r ↦ by cases h : b₀ r <;> simp [x₀, h]
    have hx₁ : ∀ r, x₁ r = 0 ∨ x₁ r = 1 := fun r ↦ by cases h : b₁ r <;> simp [x₁, h]
    obtain ⟨_, h1, h2, _⟩ := bernoulliCellCounts_eq_of_mem_zero_one hx₀ hx₁
    have hn01 : ¬ (∀ r : Fin k, b₀ r = true → b₁ r = true) ↔ 1 ≤ counts (b₀, b₁) 2 := by
      have hcard : counts (b₀, b₁) 2 =
          (Finset.univ.filter fun r : Fin k ↦ b₀ r = true ∧ b₁ r = false).card := by
        dsimp only [counts]; rw [h2]
        exact congrArg Finset.card (Finset.filter_congr fun r _ ↦ by
          cases h₀ : b₀ r <;> cases h₁ : b₁ r <;> simp [x₀, x₁, h₀, h₁])
      rw [hcard, Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      push Not; simp [Bool.not_eq_true]
    have hn10 : ¬ (∀ r : Fin k, b₁ r = true → b₀ r = true) ↔ 1 ≤ counts (b₀, b₁) 1 := by
      have hcard : counts (b₀, b₁) 1 =
          (Finset.univ.filter fun r : Fin k ↦ b₀ r = false ∧ b₁ r = true).card := by
        dsimp only [counts]; rw [h1]
        exact congrArg Finset.card (Finset.filter_congr fun r _ ↦ by
          cases h₀ : b₀ r <;> cases h₁ : b₁ r <;> simp [x₀, x₁, h₀, h₁])
      rw [hcard, Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      push Not; simp [Bool.not_eq_true, and_comm]
    dsimp only [g]
    by_cases hcond : 1 ≤ counts (b₀, b₁) 1 ∧ 1 ≤ counts (b₀, b₁) 2
    · rw [ite_eq_left hcond]
      let A₀ : Set (Fin k → Bool) := {w | ∀ r : Fin k, b₀ r = true → w r = true}
      let A₁ : Set (Fin k → Bool) := {w | ∀ r : Fin k, b₁ r = true → w r = true}
      have h01' : ¬ (∀ r : Fin k, b₀ r = true → b₁ r = true) := hn01.mpr hcond.2
      have h10' : ¬ (∀ r : Fin k, b₁ r = true → b₀ r = true) := hn10.mpr hcond.1
      have hslice : (fun b : Fin N → Fin k → Bool ↦
            S.indicator (1 : ((Fin k → Bool) × (Fin k → Bool)) × (Fin N → Fin k → Bool) → ℝ)
              ((b₀, b₁), b)) =
          (Set.pi univ fun _ : Fin N ↦ (A₀ ∪ A₁)ᶜ).indicator 1 := by
        ext b; rw [indicator_apply, indicator_apply]
        simp only [S, A₀, A₁, h01', h10', not_false_eq_true, true_and, Pi.one_apply,
          Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_compl_iff, Set.mem_union,
          forall_true_left, not_or]
      have hinter_eq : A₀ ∩ A₁ =
          {w : Fin k → Bool | ∀ r : Fin k, (b₀ r || b₁ r) = true → w r = true} := by
        ext w; simp only [mem_inter_iff, mem_ofPred_eq, A₀, A₁, Bool.or_eq_true]; aesop
      obtain ⟨hc0, hc1, hc_or⟩ := or_filter_card_eq b₀ b₁
      have hunion := measureReal_union_add_inter (μ := νk) (s := A₀) (t := A₁)
        MeasurableSet.of_discrete (measure_ne_top νk A₀) (measure_ne_top νk A₁)
      have hunion_sub : νk.real (A₀ ∪ A₁) = νk.real A₀ + νk.real A₁ - νk.real (A₀ ∩ A₁) :=
        eq_sub_of_add_eq hunion
      rw [hslice, integral_indicator_one MeasurableSet.of_discrete, measureReal_def,
        Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
        ← measureReal_def, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
        hunion_sub, hinter_eq, pi_bernoulli_bool_real_ge,
        pi_bernoulli_bool_real_ge, pi_bernoulli_bool_real_ge, hc0, hc1, hc_or]
      change (1 - ((p : ℝ) ^ (counts (b₀, b₁) 2 + counts (b₀, b₁) 3) +
          (p : ℝ) ^ (counts (b₀, b₁) 1 + counts (b₀, b₁) 3) -
          (p : ℝ) ^ (counts (b₀, b₁) 1 + counts (b₀, b₁) 2 + counts (b₀, b₁) 3))) ^ N = _
      congr 2; simp only [pow_add]; ring
    · rw [ite_eq_right hcond]
      have hzero : (fun b : Fin N → Fin k → Bool ↦
            S.indicator (1 : ((Fin k → Bool) × (Fin k → Bool)) × (Fin N → Fin k → Bool) → ℝ)
              ((b₀, b₁), b)) = 0 := by
        ext b; rw [indicator_apply]; split_ifs with hb
        · exact (hcond ⟨hn10.mp hb.1.2, hn01.mp hb.1.1⟩).elim
        · rfl
      simp [hzero]
  simp_rw [hinner]
  have hlaw := hasLaw_bernoulliCellCounts_prod_bool p k
  rw [← integral_map hlaw.aemeasurable (Measurable.of_discrete.aestronglyMeasurable),
    hlaw.map_eq, TauCeti.Probability.integral_multinomialMeasure g k (bernoulliCellProbs p)]
  simp_rw [smul_eq_mul, g, mul_ite, mul_zero]
  rw [Finset.sum_filter]
  convert rfl

private lemma integral_indicator_nullMeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set Ω} (hs : NullMeasurableSet s P) :
    P[s.indicator (fun _ ↦ (1 : ℝ))] = P.real s := by
  classical
  obtain ⟨T, -, hT_meas, hT_ae⟩ := hs.exists_measurable_superset_ae_eq
  have hae : s.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] T.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hT_ae] with ω hω
    rw [indicator_apply, indicator_apply]
    have hiff : ω ∈ s ↔ ω ∈ T := by simpa [propext_iff] using hω.symm
    simp [hiff]
  rw [integral_congr_ae hae, show (fun _ : Ω ↦ (1 : ℝ)) = (1 : Ω → ℝ) from rfl,
    integral_indicator_one hT_meas, measureReal_congr hT_ae]

private lemma variance_card_randomParetoSet
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun q : ℕ × ℕ ↦ X q.1 q.2) P)
    (hX : ∀ i j, HasLaw (X i j) μ P) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    variance (fun ω ↦ ((randomParetoSet X k n ω).card : ℝ)) P =
      (n : ℝ) * paretoProb μ k n * (1 - paretoProb μ k n) +
        (n : ℝ) * ((n : ℝ) - 1) * (jointParetoProb μ k n - (paretoProb μ k n) ^ 2) := by
  classical
  have hμ : IsProbabilityMeasure μ := (hX 0 0).isProbabilityMeasure_iff.mp inferInstance
  let S : Fin n → Set Ω := fun i ↦ {ω | i ∈ randomParetoSet X k n ω}
  let Y : Fin n → Ω → ℝ := fun i ↦ (S i).indicator (fun _ ↦ (1 : ℝ))
  have hsum_card : (fun ω ↦ ((randomParetoSet X k n ω).card : ℝ)) = fun ω ↦ ∑ i : Fin n, Y i ω := by
    ext ω
    calc
      ((randomParetoSet X k n ω).card : ℝ) = ∑ _i ∈ randomParetoSet X k n ω, (1 : ℝ) := by simp
      _ = ∑ i : Fin n, if i ∈ randomParetoSet X k n ω then 1 else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i : Fin n, Y i ω := by simp [Y, S, indicator_apply]
  have hS_null : ∀ i : Fin n, NullMeasurableSet (S i) P := fun i ↦
    nullMeasurableSet_mem_randomParetoSet (fun a b ↦ (hX a b).aemeasurable) k n i
  have hY_memLp : ∀ i : Fin n, MemLp (Y i) 2 P := fun i ↦
    MemLp.of_bound (aestronglyMeasurable_const.indicator₀ (hS_null i)) 1
      (ae_of_all _ fun ω ↦ by dsimp only [Y]; rw [indicator_apply]; split_ifs <;> norm_num)
  have hEY : ∀ i : Fin n, P[Y i] = paretoProb μ k n := fun i ↦ by
    rw [integral_indicator_nullMeasurable (hS_null i),
      probReal_mem_randomParetoSet_eq hiid hX k n i]
  have hEYY : ∀ i j : Fin n, i ≠ j → P[Y i * Y j] = jointParetoProb μ k n := fun i j hij ↦ by
    have hmul : Y i * Y j = (S i ∩ S j).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; dsimp only [Pi.mul_apply, Y]; rw [indicator_apply, indicator_apply, indicator_apply]
      by_cases hi : ω ∈ S i <;> by_cases hj : ω ∈ S j <;> simp [hi, hj]
    rw [hmul, integral_indicator_nullMeasurable ((hS_null i).inter (hS_null j))]
    exact probReal_pair_mem_randomParetoSet_eq hiid hX k n hij
  have hcov_diag : ∀ i : Fin n, cov[Y i, Y i; P] = paretoProb μ k n * (1 - paretoProb μ k n) := by
    intro i; rw [covariance_eq_sub (hY_memLp i) (hY_memLp i)]
    have hsq : Y i * Y i = Y i := by
      ext ω; dsimp only [Pi.mul_apply, Y]; rw [indicator_apply]; split_ifs <;> norm_num
    rw [hsq, hEY i]; ring
  have hcov_off : ∀ i j : Fin n, i ≠ j →
      cov[Y i, Y j; P] = jointParetoProb μ k n - (paretoProb μ k n) ^ 2 := fun i j hij ↦ by
    rw [covariance_eq_sub (hY_memLp i) (hY_memLp j), hEYY i j hij, hEY i, hEY j, sq]
  rw [hsum_card, variance_fun_sum fun i ↦ hY_memLp i]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, cov[Y i, Y j; P]) =
        paretoProb μ k n * (1 - paretoProb μ k n) +
          ((n - 1 : ℕ) : ℝ) * (jointParetoProb μ k n - (paretoProb μ k n) ^ 2) := fun i ↦ by
    rw [← Finset.insert_erase (Finset.mem_univ i), Finset.sum_insert (Finset.notMem_erase i _),
      hcov_diag i, Finset.sum_congr rfl fun j hj ↦
        hcov_off i j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hn, Nat.cast_one]
  ring

/-- Exact variance of the Pareto-front cardinality for i.i.d. `Ber((1 : ℝ), 0, p)` vectors. -/
theorem variance_card_randomParetoSet_bernoulli
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : unitInterval} {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun q : ℕ × ℕ ↦ X q.1 q.2) P)
    (hX : ∀ i j, HasLaw (X i j) (bernoulliMeasure (1 : ℝ) 0 p) P) (k : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    variance (fun ω ↦ ((randomParetoSet X k n ω).card : ℝ)) P =
      (n : ℝ) * paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n *
          (1 - paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n) +
        (n : ℝ) * ((n : ℝ) - 1) *
          (jointParetoProb (bernoulliMeasure (1 : ℝ) 0 p) k n -
            (paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n) ^ 2) :=
  variance_card_randomParetoSet hiid hX k hn

private lemma tendsto_pow_mul_paretoProb_bernoulli_zero (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (k d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n)
      atTop (𝓝 0) := by
  have hterm : ∀ i ∈ Finset.Iic k,
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ) ^ d * ((k.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k - i) *
            (1 - (p : ℝ) ^ i) ^ (n - 1)))
        atTop (𝓝 0) := by
    intro i _
    let c : ℝ := (k.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k - i)
    by_cases hi0 : i = 0
    · subst hi0
      refine tendsto_const_nhds.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
      simp [zero_pow (by omega : n - 1 ≠ 0)]
    · have hr0 : 0 ≤ 1 - (p : ℝ) ^ i := sub_nonneg.mpr (pow_le_one₀ hp0.le hp1.le)
      have hr1 : 1 - (p : ℝ) ^ i < 1 := sub_lt_self 1 (pow_pos hp0 i)
      have hpow := tendsto_pow_const_mul_const_pow_of_lt_one d hr0 hr1
      have hpow1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ d * (1 - (p : ℝ) ^ i) ^ m)
          atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun m ↦ by positivity) ?_
          (by simpa using hpow.const_mul (2 ^ d))
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hle : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
        rw [show 2 ^ d * ((m : ℝ) ^ d * (1 - (p : ℝ) ^ i) ^ m) =
            (2 * (m : ℝ)) ^ d * (1 - (p : ℝ) ^ i) ^ m by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle d)
          (pow_nonneg hr0 m)
      have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * (1 - (p : ℝ) ^ i) ^ (n - 1))
          atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp (by simpa using hpow1)
      simpa [c] using (hshift.const_mul c).congr' (Eventually.of_forall fun n ↦ by ring)
  have hsum := tendsto_finsetSum (Finset.Iic k) hterm
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  dsimp only
  rw [paretoProb_bernoulli_eq p k hn, Finset.mul_sum]

/-- For fixed `k : ℕ` and `p ∈ (0, 1)`, the expected Pareto-front size `n p_{k,n}^{(p)}` tends
to `0` as `n → ∞`. -/
theorem tendsto_mul_paretoProb_bernoulli_zero (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n)
      atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_paretoProb_bernoulli_zero p hp0 hp1 k 1

private lemma jointParetoProb_le_paretoProb (μ : Measure ℝ) [IsFiniteMeasure μ] (k n : ℕ) :
    jointParetoProb μ k n ≤ paretoProb μ k n := by
  rw [jointParetoProb_def, paretoProb_def]
  split_ifs with h2 h1
  · exact measureReal_mono fun _ hx ↦ hx.1
  · exfalso; omega
  · exact measureReal_nonneg
  · exact le_rfl

/-- For fixed `k : ℕ` and `p ∈ (0, 1)`, the variance expression `V_{k,n}^{(p)}` tends to `0` as
`n → ∞`. -/
theorem tendsto_variance_bernoulli_zero (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n *
            (1 - paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n) +
          (n : ℝ) * ((n : ℝ) - 1) *
            (jointParetoProb (bernoulliMeasure (1 : ℝ) 0 p) k n -
              (paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n) ^ 2))
      atTop (𝓝 0) := by
  let μ := bernoulliMeasure (1 : ℝ) 0 p
  have h0 : Tendsto (fun n : ℕ ↦ paretoProb μ k n) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_paretoProb_bernoulli_zero p hp0 hp1 k 0
  have h1 := tendsto_mul_paretoProb_bernoulli_zero p hp0 hp1 k
  have h2 := tendsto_pow_mul_paretoProb_bernoulli_zero p hp0 hp1 k 2
  have hterm1 :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * paretoProb μ k n * (1 - paretoProb μ k n)) atTop (𝓝 0) := by
    simpa using h1.mul (tendsto_const_nhds.sub h0)
  have hjoint :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * jointParetoProb μ k n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (by exact_mod_cast hn)))
        (jointParetoProb_nonneg μ k n)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (n : ℝ) - 1 ≤ n := sub_le_self _ zero_le_one
      have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) :=
        mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (by exact_mod_cast hn))
      have hpn : 0 ≤ paretoProb μ k n := paretoProb_nonneg μ k n
      rw [show (n : ℝ) ^ 2 * paretoProb μ k n = (n : ℝ) * (n : ℝ) * paretoProb μ k n by ring]
      exact (mul_le_mul_of_nonneg_left (jointParetoProb_le_paretoProb μ k n) hnn).trans
        (by gcongr)
  have hsq :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * (paretoProb μ k n) ^ 2) atTop (𝓝 0) := by
    have h1' : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) * paretoProb μ k n) atTop (𝓝 0) := by
      simpa [sub_mul] using h1.sub h0
    simpa [mul_assoc, sq] using (h1.mul h1').congr fun n ↦ by ring
  have htot :
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ) * paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n *
              (1 - paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n) +
            (n : ℝ) * ((n : ℝ) - 1) *
              (jointParetoProb (bernoulliMeasure (1 : ℝ) 0 p) k n -
                (paretoProb (bernoulliMeasure (1 : ℝ) 0 p) k n) ^ 2))
        atTop (𝓝 (0 + (0 - 0))) :=
    (hterm1.add (hjoint.sub hsq)).congr fun n ↦ by dsimp only [μ]; ring
  simpa using htot

/-- Corollary for random arrays: for fixed `k : ℕ` and `p ∈ (0, 1)`, the variance of
`(randomParetoSet X k n ω).card` vanishes as `n → ∞`. -/
theorem tendsto_variance_card_randomParetoSet_bernoulli_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {X : ℕ → ℕ → Ω → ℝ} (hiid : iIndepFun (fun q : ℕ × ℕ ↦ X q.1 q.2) P)
    (hX : ∀ i j, HasLaw (X i j) (bernoulliMeasure (1 : ℝ) 0 p) P) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ variance (fun ω ↦ ((randomParetoSet X k n ω).card : ℝ)) P)
      atTop (𝓝 0) := by
  refine (tendsto_variance_bernoulli_zero p hp0 hp1 k).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (variance_card_randomParetoSet_bernoulli hiid hX k hn).symm

end MultinomialAndVariance

end Papers.arxiv_2112_15534
