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

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2112_15534.ParetoFront
public import Papers.arxiv_2112_15534.SurvivalGamma

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Dominance Run Lengths and Independent Geometric Coupling

This module formalizes the first part of Section 4 of Royi Jacobovic and Or Zuk's preprint
*A phase transition for the probability of being a maximum among random vectors with general iid
coordinates* (`arXiv:2112.15534v2`), under standard Lean axioms. Downstream consequences (the
extended Ferguson limit, Theorem 1, Corollary 1, and Initial Observation 2) live in
`Papers.«arxiv-2112.15534».MainResults`.

## Main declarations

* `Papers.«arxiv-2112.15534».domRunLength`, `Papers.«arxiv-2112.15534».maxDomRunLength`:
  coordinatewise dominance run lengths `min {r : ℕ | X i r ω < X 0 r ω}` and their running
  maximum over `1 ≤ i < n`, together with the prefix-maximum equivalence
  `mem_randomParetoSet_zero_iff_maxDomRunLength_lt`.
* `Papers.«arxiv-2112.15534».ae_exists_lt_of_not_dirac`:
  almost sure finiteness of dominance run lengths for every non-Dirac real probability law.
* `Papers.«arxiv-2112.15534».firstDomExceed`, `Papers.«arxiv-2112.15534».firstGeomExceed`:
  first-exceedance stopping times, with Lemma 1 (`exists_ae_maxGeom_le_maxDomRunLength` and
  `exists_ae_maxDomRunLength_le_maxGeom`) coupling `maxDomRunLength` against independent geometric
  maxima.

## Source correspondence

`ParetoPhaseTransition_Revision02.tex` (`arXiv:2112.15534v2`):
* Section 4 (up to Lemma 1):
  `domRunLength`, `maxDomRunLength`, `mem_randomParetoSet_zero_iff_maxDomRunLength_lt`,
  `firstDomExceed`, `firstGeomExceed`, `exists_ae_maxGeom_le_maxDomRunLength`,
  `exists_ae_maxDomRunLength_le_maxGeom`.

## Formalization notes

All non-Dirac coupling statements assume `¬ ∃ c : ℝ, μ = Measure.dirac c` (so `0 < gammaConst μ`
and dominance run lengths are almost surely finite). In
`mem_randomParetoSet_zero_iff_maxDomRunLength_lt`,
the condition `maxDomRunLength X n ω < k` corresponds to `M_n^1 ≤ k - 1` in Section 4 of
`ParetoPhaseTransition_Revision02.tex`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2112_15534

/-! ### 1. Dominance Run Lengths and Prefix-Maximum Equivalence -/

section RunLengths

/-- Number of initial coordinates `0, …, r - 1` on which `X 0` is weakly dominated by `X i`,
i.e., the least `r : ℕ` with `X i r ω < X 0 r ω` (totalized to `0` if none exists). -/
def domRunLength {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ r : ℕ, X i r ω < X 0 r ω then Nat.find h else 0

/-- Unfolding lemma for `domRunLength`. -/
theorem domRunLength_def {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    domRunLength X i ω =
      by classical exact if h : ∃ r : ℕ, X i r ω < X 0 r ω then Nat.find h else 0 :=
  rfl

/-- Characterization of `k ≤ domRunLength X i ω` when a violating coordinate exists. -/
theorem le_domRunLength_iff {Ω : Type*} {X : ℕ → ℕ → Ω → ℝ} {i : ℕ} {ω : Ω}
    (h : ∃ r : ℕ, X i r ω < X 0 r ω) (k : ℕ) :
    k ≤ domRunLength X i ω ↔ ∀ r : Fin k, X 0 r.1 ω ≤ X i r.1 ω := by
  classical
  rw [domRunLength_def, dite_eq_left h, Nat.le_find_iff]
  refine ⟨fun hlt r ↦ not_lt.mp (hlt r.1 r.2), fun hle r hr ↦ not_lt.mpr (hle ⟨r, hr⟩)⟩

/-- Characterization of `domRunLength X i ω < k` when a violating coordinate exists. -/
theorem domRunLength_lt_iff {Ω : Type*} {X : ℕ → ℕ → Ω → ℝ} {i : ℕ} {ω : Ω}
    (h : ∃ r : ℕ, X i r ω < X 0 r ω) (k : ℕ) :
    domRunLength X i ω < k ↔ ∃ r : Fin k, X i r.1 ω < X 0 r.1 ω := by
  rw [← not_le, le_domRunLength_iff h]
  push Not
  rfl

/-- `domRunLength X i` is measurable whenever all entries `X a b` are measurable. -/
theorem measurable_domRunLength {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i r, Measurable (X i r)) (i : ℕ) :
    Measurable (domRunLength X i) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hlt_meas : ∀ r : ℕ, MeasurableSet {ω | X i r ω < X 0 r ω} := fun r ↦
    measurableSet_lt (hX i r) (hX 0 r)
  have hle_meas : ∀ r : ℕ, MeasurableSet {ω | X 0 r ω ≤ X i r ω} := fun r ↦
    measurableSet_le (hX 0 r) (hX i r)
  rcases m with _ | m
  · have hpre : domRunLength X i ⁻¹' {0} =
        {ω | X i 0 ω < X 0 0 ω} ∪ (⋃ r : ℕ, {ω | X i r ω < X 0 r ω})ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion,
        mem_ofPred_eq, not_exists]
      by_cases h : ∃ r : ℕ, X i r ω < X 0 r ω
      · classical
        rw [domRunLength_def, dite_eq_left h, Nat.find_eq_zero]
        exact ⟨fun h0 ↦ Or.inl h0, fun h0 ↦ h0.elim id fun hne ↦ by
          obtain ⟨r, hr⟩ := h
          exact (hne r hr).elim⟩
      · classical
        rw [domRunLength_def, dite_eq_right h]
        exact ⟨fun _ ↦ Or.inr (not_exists.mp h), fun _ ↦ rfl⟩
    rw [hpre]
    exact (hlt_meas 0).union (MeasurableSet.iUnion hlt_meas).compl
  · have hpre : domRunLength X i ⁻¹' {m + 1} =
        (⋂ r ∈ Finset.range (m + 1), {ω | X 0 r ω ≤ X i r ω}) ∩
          {ω | X i (m + 1) ω < X 0 (m + 1) ω} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range,
        mem_ofPred_eq]
      constructor
      · intro hm
        by_cases h : ∃ r : ℕ, X i r ω < X 0 r ω
        · classical
          rw [domRunLength_def, dite_eq_left h] at hm
          refine ⟨fun r hr ↦ not_lt.mp ?_, hm ▸ Nat.find_spec h⟩
          exact Nat.find_min h (hm.symm ▸ hr)
        · classical
          rw [domRunLength_def, dite_eq_right h] at hm
          exact (Nat.zero_ne_add_one m hm).elim
      · rintro ⟨hle, hlt⟩
        have h : ∃ r : ℕ, X i r ω < X 0 r ω := ⟨m + 1, hlt⟩
        classical
        rw [domRunLength_def, dite_eq_left h]
        refine le_antisymm (Nat.find_min' h hlt) ?_
        rw [Nat.le_find_iff]
        exact fun r hr ↦ not_lt.mpr (hle r hr)
    rw [hpre]
    exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range (m + 1)))
      fun r _ ↦ hle_meas r).inter (hlt_meas (m + 1))

/-- Running maximum of dominance run lengths over `1 ≤ i < n` (equal to `0` for `n ≤ 1`). -/
def maxDomRunLength {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  (Finset.Ico 1 n).sup (fun i ↦ domRunLength X i ω)

/-- Function-level unfolding lemma for `maxDomRunLength`. -/
theorem maxDomRunLength_def {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) :
    maxDomRunLength X n = fun ω ↦ (Finset.Ico 1 n).sup (fun i ↦ domRunLength X i ω) :=
  rfl

/-- Pointwise evaluation lemma for `maxDomRunLength`. -/
@[simp, grind =]
theorem maxDomRunLength_apply {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    maxDomRunLength X n ω = (Finset.Ico 1 n).sup (fun i ↦ domRunLength X i ω) :=
  rfl

private theorem measurable_finset_sup_nat {Ω : Type*} [MeasurableSpace Ω] (s : Finset ℕ)
    (f : ℕ → Ω → ℕ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup (fun i ↦ f i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ (insert a s).sup (fun i ↦ f i ω)) =
        fun ω ↦ max (f a ω) (s.sup (fun i ↦ f i ω)) := by
      ext ω
      exact Finset.sup_insert
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).max (ih hf')

/-- `maxDomRunLength X n` is measurable whenever all entries `X a b` are measurable. -/
theorem measurable_maxDomRunLength {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i r, Measurable (X i r)) (n : ℕ) :
    Measurable (maxDomRunLength X n) := by
  rw [maxDomRunLength_def]
  exact measurable_finset_sup_nat (Finset.Ico 1 n) (domRunLength X)
    fun i _ ↦ measurable_domRunLength hX i

/-- `maxDomRunLength` is monotone in the sample size `n`. -/
theorem monotone_maxDomRunLength {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    Monotone (fun n ↦ maxDomRunLength X n ω) := by
  intro m n hmn
  simp only [maxDomRunLength_apply]
  exact Finset.sup_mono (Finset.Ico_subset_Ico_right hmn)

private theorem eq_dirac_of_ae_eq_const {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {c : X} (hc : ∀ᵐ x ∂μ, x = c) :
    μ = Measure.dirac c := by
  classical
  refine Measure.ext fun s hs ↦ ?_
  by_cases hcs : c ∈ s
  · rw [Measure.dirac_apply_of_mem hcs]
    have hnull : μ sᶜ = 0 :=
      measure_mono_null (show sᶜ ⊆ {x | ¬ x = c} from fun x hx h ↦ hx (h ▸ hcs)) (ae_iff.mp hc)
    exact (measure_of_measure_compl_eq_zero hnull).trans measure_univ
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hcs]
    exact measure_mono_null (show s ⊆ {x | ¬ x = c} from fun x hx h ↦ hcs (h ▸ hx)) (ae_iff.mp hc)

/-- For a non-Dirac probability measure `μ` on `ℝ`, the product measure `μ × μ` assigns positive
mass to the strict order event `{(x, y) | x < y}`. -/
private theorem prod_lt_pos_of_not_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c) :
    0 < (μ.prod μ).real {z : ℝ × ℝ | z.1 < z.2} := by
  have hlt_meas : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
    measurableSet_lt measurable_fst measurable_snd
  rcases measureReal_nonneg.eq_or_lt with h0 | hpos
  · exfalso
    have hzero : (μ.prod μ) {z : ℝ × ℝ | z.1 < z.2} = 0 :=
      (measureReal_eq_zero_iff (μ := μ.prod μ)).mp h0.symm
    have hswap : (μ.prod μ) {z : ℝ × ℝ | z.2 < z.1} = 0 := by
      have hpre : Prod.swap ⁻¹' {z : ℝ × ℝ | z.1 < z.2} = {z : ℝ × ℝ | z.2 < z.1} := rfl
      rw [← hpre, ← Measure.map_apply measurable_swap hlt_meas, Measure.prod_swap, hzero]
    have hne : (μ.prod μ) {z : ℝ × ℝ | z.1 ≠ z.2} = 0 := by
      have hsub : {z : ℝ × ℝ | z.1 ≠ z.2} ⊆
          {z : ℝ × ℝ | z.1 < z.2} ∪ {z : ℝ × ℝ | z.2 < z.1} := fun z hz ↦ ne_iff_lt_or_gt.mp hz
      exact measure_mono_null hsub (measure_union_null hzero hswap)
    have hae : ∀ᵐ z ∂(μ.prod μ), z.1 = z.2 := ae_iff.mpr (by simpa using hne)
    obtain ⟨c, hc⟩ := (Measure.ae_ae_of_ae_prod hae).exists
    exact hnd ⟨c, eq_dirac_of_ae_eq_const μ (hc.mono fun _ h ↦ h.symm)⟩
  · exact hpos

/-- For an i.i.d. array with non-Dirac marginal law `μ`, almost surely every row `i ≥ 1` falls
strictly below row `0` in at least one coordinate. -/
theorem ae_exists_lt_of_not_dirac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c) {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P) (hX : ∀ i j, HasLaw (X i j) μ P) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, 1 ≤ i → ∃ r : ℕ, X i r ω < X 0 r ω := by
  rw [ae_all_iff]
  intro i
  by_cases hi : 1 ≤ i
  swap
  · exact ae_of_all P fun _ h ↦ (hi h).elim
  have hq_pos : 0 < (μ.prod μ).real {z : ℝ × ℝ | z.1 < z.2} :=
    prod_lt_pos_of_not_dirac μ hnd
  let q : ℝ := (μ.prod μ).real {z : ℝ × ℝ | z.1 < z.2}
  have hq_le : q ≤ 1 := measureReal_le_one
  have h1q_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
  have h1q_lt : 1 - q < 1 := sub_lt_self 1 hq_pos
  have hpair_eq : ∀ m : ℕ,
      P.real {ω | ∀ r : Fin m, X 0 r.1 ω ≤ X i r.1 ω} = (1 - q) ^ m := by
    intro m
    let idx : Fin m × Bool → ℕ × ℕ := fun p ↦ if p.2 then (i, p.1.1) else (0, p.1.1)
    have hidx_inj : Function.Injective idx := by
      intro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
      cases b₁ <;> cases b₂ <;> simp only [idx, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      · exact Prod.ext (Fin.ext h.2) rfl
      · exfalso; omega
      · exfalso; omega
      · exact Prod.ext (Fin.ext h.2) rfl
    have hlaw : HasLaw (fun ω (p : Fin m × Bool) ↦ X (idx p).1 (idx p).2 ω)
        (Measure.pi fun _ : Fin m × Bool ↦ μ) P :=
      (hiid.precomp hidx_inj).hasLaw_pi fun p ↦ hX (idx p).1 (idx p).2
    let E : Set (Fin m × Bool → ℝ) := {x | ∀ r : Fin m, x (r, false) ≤ x (r, true)}
    have hE_meas : MeasurableSet E := by
      have hset : E = ⋂ r : Fin m, {x : Fin m × Bool → ℝ | x (r, false) ≤ x (r, true)} := by
        ext x; simp [E]
      rw [hset]
      exact MeasurableSet.iInter fun r ↦
        measurableSet_le (measurable_pi_apply (r, false)) (measurable_pi_apply (r, true))
    have hpre : {ω | ∀ r : Fin m, X 0 r.1 ω ≤ X i r.1 ω} =
        (fun ω (p : Fin m × Bool) ↦ X (idx p).1 (idx p).2 ω) ⁻¹' E := by
      ext ω
      simp [E, idx]
    rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hE_meas,
      hlaw.map_eq, ← measureReal_def]
    let Φ : (Fin m → ℝ × ℝ) → (Fin m × Bool → ℝ) := fun y p ↦
      if p.2 then (y p.1).2 else (y p.1).1
    have hΦ_meas : Measurable Φ := by
      refine measurable_pi_iff.mpr fun ⟨r, b⟩ ↦ ?_
      cases b
      · exact measurable_fst.comp (measurable_pi_apply r : Measurable fun y : Fin m → ℝ × ℝ ↦ y r)
      · exact measurable_snd.comp (measurable_pi_apply r : Measurable fun y : Fin m → ℝ × ℝ ↦ y r)
    have hΦ_map : (Measure.pi fun _ : Fin m ↦ μ.prod μ).map Φ =
        Measure.pi fun _ : Fin m × Bool ↦ μ := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs)]
      have hpre_s : Φ ⁻¹' Set.pi univ s =
          Set.pi univ (fun r : Fin m ↦ s (r, false) ×ˢ s (r, true)) := by
        ext y
        simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, Φ, mem_prod]
        constructor
        · intro h r
          exact ⟨by simpa using h (r, false), by simpa using h (r, true)⟩
        · intro h ⟨r, b⟩
          cases b
          · exact (h r).1
          · exact (h r).2
      rw [hpre_s, Measure.pi_pi]
      simp_rw [Measure.prod_prod]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Fintype.prod_bool, mul_comm]
    have hE_pre : Φ ⁻¹' E = Set.pi univ (fun _ : Fin m ↦ {z : ℝ × ℝ | z.1 ≤ z.2}) := by
      ext y
      simp only [mem_preimage, E, mem_ofPred_eq, Φ, Set.mem_pi, mem_univ, true_implies]
      refine forall_congr' fun r ↦ ?_
      simp
    rw [← hΦ_map, measureReal_def, Measure.map_apply hΦ_meas hE_meas, hE_pre, Measure.pi_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def]
    have hcomp : {z : ℝ × ℝ | z.1 ≤ z.2} = {z : ℝ × ℝ | z.2 < z.1}ᶜ := by
      ext z; simp [not_lt]
    rw [hcomp, probReal_compl_eq_one_sub (measurableSet_lt measurable_snd measurable_fst)]
    have hswap : (μ.prod μ).real {z : ℝ × ℝ | z.2 < z.1} = q := by
      have hpre' : Prod.swap ⁻¹' {z : ℝ × ℝ | z.1 < z.2} = {z : ℝ × ℝ | z.2 < z.1} := rfl
      rw [← hpre', measureReal_def,
        ← Measure.map_apply measurable_swap (measurableSet_lt measurable_fst measurable_snd),
        Measure.prod_swap, ← measureReal_def]
    rw [hswap]
  have hnull_real : P.real {ω | ¬ ∃ r : ℕ, X i r ω < X 0 r ω} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one h1q_nn h1q_lt) fun m ↦ ?_
    rw [← hpair_eq m]
    refine measureReal_mono fun ω hω r ↦ ?_
    exact not_lt.mp fun hlt ↦ hω ⟨r.1, hlt⟩
  have hnull : P {ω | ¬ ∃ r : ℕ, X i r ω < X 0 r ω} = 0 :=
    (measureReal_eq_zero_iff (μ := P)).mp hnull_real
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω _
  simpa using hω

/-- Prefix-maximum equivalence: provided every competing row `i ∈ [1, n)` drops below row `0` in
at least one coordinate, index `0` belongs to `randomParetoSet X k n ω` (for `1 ≤ k`, `0 < n`)
iff `maxDomRunLength X n ω < k`. -/
theorem mem_randomParetoSet_zero_iff_maxDomRunLength_lt {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) (ω : Ω)
    (hfin : ∀ i ∈ Finset.Ico 1 n, ∃ r : ℕ, X i r ω < X 0 r ω) :
    ⟨0, hn⟩ ∈ randomParetoSet X k n ω ↔ maxDomRunLength X n ω < k := by
  rw [mem_randomParetoSet_iff, isParetoMax_iff_forall_exists_lt, maxDomRunLength_apply,
    Finset.sup_lt_iff (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)]
  constructor
  · intro h j hj
    have hj_lt : j < n := (Finset.mem_Ico.mp hj).2
    have hj_ne : (⟨j, hj_lt⟩ : Fin n) ≠ ⟨0, hn⟩ := by
      intro heq
      have h1 := (Finset.mem_Ico.mp hj).1
      have h0 : j = 0 := congrArg Fin.val heq
      omega
    rw [domRunLength_lt_iff (hfin j hj)]
    simpa [vecPrefix_apply] using h ⟨j, hj_lt⟩ hj_ne
  · intro h j hj
    have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hj (Fin.ext h0)
    have hj_mem : j.1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hj1, j.2⟩
    have hlt := (domRunLength_lt_iff (hfin j.1 hj_mem) k).mp (h j.1 hj_mem)
    simpa [vecPrefix_apply] using hlt

end RunLengths

/-! ### 2. Stopping Times and Coupling Lemma (Lemma 1) -/

section CouplingLemma

/-- First row index `i ≥ 1` whose dominance run length reaches at least `k` (`0` if none exists). -/
def firstDomExceed {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, 1 ≤ i ∧ k ≤ domRunLength X i ω then Nat.find h else 0

/-- Unfolding lemma for `firstDomExceed`. -/
theorem firstDomExceed_def {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    firstDomExceed X k ω =
      by classical exact if h : ∃ i : ℕ, 1 ≤ i ∧ k ≤ domRunLength X i ω then Nat.find h else 0 :=
  rfl

/-- First index `i ≥ 1` at which the geometric variable `G i` reaches at least `k` (`0` if none). -/
def firstGeomExceed {Ω : Type*} (G : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, 1 ≤ i ∧ k ≤ G i ω then Nat.find h else 0

/-- Unfolding lemma for `firstGeomExceed`. -/
theorem firstGeomExceed_def {Ω : Type*} (G : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    firstGeomExceed G k ω =
      by classical exact if h : ∃ i : ℕ, 1 ≤ i ∧ k ≤ G i ω then Nat.find h else 0 :=
  rfl

private theorem measurable_comp_nat {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {f : ℕ → Ω → β} {k : Ω → ℕ} (hf : ∀ n, Measurable (f n)) (hk : Measurable k) :
    Measurable (fun ω ↦ f (k ω) ω) := by
  intro s hs
  have hpre : (fun ω ↦ f (k ω) ω) ⁻¹' s = ⋃ n : ℕ, (k ⁻¹' {n}) ∩ (f n ⁻¹' s) := by
    ext ω
    simp [mem_iUnion, mem_inter_iff]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hk (measurableSet_singleton n)).inter (hf n hs)

private theorem measurable_firstHit {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℕ}
    (hf : ∀ i, Measurable (f i)) (k : ℕ) {T : Ω → ℕ}
    (hT : ∀ ω, T ω = by classical exact if h : ∃ i : ℕ, 1 ≤ i ∧ k ≤ f i ω then Nat.find h else 0) :
    Measurable T := by
  refine measurable_to_countable' fun m ↦ ?_
  have hge_meas : ∀ i : ℕ, MeasurableSet {ω | k ≤ f i ω} := fun i ↦
    measurableSet_le measurable_const (hf i)
  have hlt_meas : ∀ i : ℕ, MeasurableSet {ω | f i ω < k} := fun i ↦
    measurableSet_lt (hf i) measurable_const
  rcases m with _ | m
  · have hpre : T ⁻¹' {0} = (⋃ j : ℕ, {ω | k ≤ f (j + 1) ω})ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        not_exists, hT ω]
      by_cases h : ∃ i : ℕ, 1 ≤ i ∧ k ≤ f i ω
      · classical
        rw [dite_eq_left h]
        constructor
        · intro h0
          exfalso
          have h1 := (Nat.find_spec h).1
          omega
        · intro hne
          exfalso
          obtain ⟨i, hi1, hik⟩ := h
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
          exact hne j hik
      · classical
        rw [dite_eq_right h]
        exact ⟨fun _ j hjk ↦ h ⟨j + 1, Nat.succ_pos j, hjk⟩, fun _ ↦ rfl⟩
    rw [hpre]
    exact (MeasurableSet.iUnion fun j ↦ hge_meas (j + 1)).compl
  · have hpre : T ⁻¹' {m + 1} =
        (⋂ j ∈ Finset.range m, {ω | f (j + 1) ω < k}) ∩ {ω | k ≤ f (m + 1) ω} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range,
        mem_ofPred_eq, hT ω]
      constructor
      · intro hm
        by_cases h : ∃ i : ℕ, 1 ≤ i ∧ k ≤ f i ω
        · classical
          rw [dite_eq_left h] at hm
          refine ⟨fun j hj ↦ not_le.mp fun hjk ↦ ?_, (hm ▸ Nat.find_spec h).2⟩
          have hlt : j + 1 < Nat.find h := by omega
          exact Nat.find_min h hlt ⟨Nat.succ_pos j, hjk⟩
        · classical
          rw [dite_eq_right h] at hm
          exact (Nat.zero_ne_add_one m hm).elim
      · rintro ⟨hlt, hkm⟩
        have h : ∃ i : ℕ, 1 ≤ i ∧ k ≤ f i ω := ⟨m + 1, Nat.succ_pos m, hkm⟩
        classical
        rw [dite_eq_left h]
        refine le_antisymm (Nat.find_min' h ⟨Nat.succ_pos m, hkm⟩) ?_
        rw [Nat.le_find_iff]
        rintro i hi ⟨hi1, hik⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
        exact absurd hik (not_le.mpr (hlt j (by omega)))
    rw [hpre]
    exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range m))
      fun j _ ↦ hlt_meas (j + 1)).inter (hge_meas (m + 1))

private theorem measurable_firstDomExceed {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i r, Measurable (X i r)) (k : ℕ) :
    Measurable (firstDomExceed X k) :=
  measurable_firstHit (measurable_domRunLength hX) k (firstDomExceed_def X k)

private theorem measurable_firstGeomExceed {Ω : Type*} [MeasurableSpace Ω] {G : ℕ → Ω → ℕ}
    (hG : ∀ i, Measurable (G i)) (k : ℕ) :
    Measurable (firstGeomExceed G k) :=
  measurable_firstHit hG k (firstGeomExceed_def G k)

private theorem firstHit_lt_of_le_sup {Ω : Type*} {f : ℕ → Ω → ℕ} {k n : ℕ} (hk : 1 ≤ k)
    {T : Ω → ℕ}
    (hT : ∀ ω, T ω = by classical exact if h : ∃ i : ℕ, 1 ≤ i ∧ k ≤ f i ω then Nat.find h else 0)
    {ω : Ω} (hsup : k ≤ (Finset.Ico 1 n).sup (fun i ↦ f i ω)) :
    (∃ i : ℕ, 1 ≤ i ∧ k ≤ f i ω) ∧ T ω < n := by
  have hex_ico : ∃ i ∈ Finset.Ico 1 n, k ≤ f i ω := by
    by_contra hno
    push Not at hno
    have hlt : (Finset.Ico 1 n).sup (fun i ↦ f i ω) < k :=
      (Finset.sup_lt_iff (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)).mpr hno
    omega
  obtain ⟨i, hi, hfi⟩ := hex_ico
  rw [Finset.mem_Ico] at hi
  have hex : ∃ j : ℕ, 1 ≤ j ∧ k ≤ f j ω := ⟨i, hi.1, hfi⟩
  refine ⟨hex, ?_⟩
  classical
  rw [hT ω, dite_eq_left hex]
  exact (Nat.find_min' hex ⟨hi.1, hfi⟩).trans_lt hi.2

private theorem le_sup_of_firstHit_lt {Ω : Type*} {f : ℕ → Ω → ℕ} {k n : ℕ} {T : Ω → ℕ}
    (hT : ∀ ω, T ω = by classical exact if h : ∃ i : ℕ, 1 ≤ i ∧ k ≤ f i ω then Nat.find h else 0)
    {ω : Ω} (hex : ∃ i : ℕ, 1 ≤ i ∧ k ≤ f i ω) (hlt : T ω < n) :
    k ≤ (Finset.Ico 1 n).sup (fun i ↦ f i ω) := by
  classical
  rw [hT ω, dite_eq_left hex] at hlt
  have hspec := Nat.find_spec hex
  have hmem : Nat.find hex ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hspec.1, hlt⟩
  exact hspec.2.trans (Finset.le_sup (f := fun i ↦ f i ω) hmem)

private def seqHit {α : Type*} (e : ℕ → ℕ) (E : Set α) (y : ℕ → α) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, y (e j) ∈ E then Nat.find h + 1 else 0

private theorem measurable_seqHit {α : Type*} [MeasurableSpace α] (e : ℕ → ℕ)
    {E : Set α} (hE : MeasurableSet E) : Measurable (seqHit e E) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hmem : ∀ j : ℕ, MeasurableSet {y : ℕ → α | y (e j) ∈ E} := fun j ↦
    hE.preimage (measurable_pi_apply (e j))
  rcases m with _ | m
  · have hpre : seqHit e E ⁻¹' {0} = (⋃ j : ℕ, {y : ℕ → α | y (e j) ∈ E})ᶜ := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        not_exists, seqHit]
      by_cases h : ∃ j : ℕ, y (e j) ∈ E
      · classical
        rw [dite_eq_left h]
        exact ⟨fun h0 ↦ (Nat.succ_ne_zero _ h0).elim, fun hne ↦ by
          obtain ⟨j, hj⟩ := h
          exact (hne j hj).elim⟩
      · classical
        rw [dite_eq_right h]
        exact ⟨fun _ ↦ not_exists.mp h, fun _ ↦ rfl⟩
    rw [hpre]
    exact (MeasurableSet.iUnion hmem).compl
  · have hpre : seqHit e E ⁻¹' {m + 1} =
        (⋂ j ∈ Finset.range m, {y : ℕ → α | y (e j) ∈ E}ᶜ) ∩ {y : ℕ → α | y (e m) ∈ E} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range,
        mem_compl_iff, mem_ofPred_eq, seqHit]
      constructor
      · intro hm
        by_cases h : ∃ j : ℕ, y (e j) ∈ E
        · classical
          rw [dite_eq_left h] at hm
          have hf : Nat.find h = m := by omega
          exact ⟨fun j hj ↦ Nat.find_min h (hf.symm ▸ hj), hf ▸ Nat.find_spec h⟩
        · classical
          rw [dite_eq_right h] at hm
          exact (Nat.zero_ne_add_one m hm).elim
      · rintro ⟨hlt, hm⟩
        have h : ∃ j : ℕ, y (e j) ∈ E := ⟨m, hm⟩
        classical
        rw [dite_eq_left h]
        congr 1
        refine le_antisymm (Nat.find_min' h hm) ?_
        rw [Nat.le_find_iff]
        exact hlt
    rw [hpre]
    exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range m))
      fun j _ ↦ (hmem j).compl).inter (hmem m)

private theorem seqHit_prefix_fail_real {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {e : ℕ → ℕ} (he : Function.Injective e)
    {E : Set α} (hE : MeasurableSet E) (j : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real {y : ℕ → α | ∀ i < j, y (e i) ∉ E} =
      (1 - ν.real E) ^ j := by
  let s : Finset ℕ := (Finset.range j).image e
  have hpre : {y : ℕ → α | ∀ i < j, y (e i) ∉ E} = (s : Set ℕ).pi (fun _ ↦ Eᶜ) := by
    ext y
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, s, Finset.mem_image, Finset.mem_range,
      mem_compl_iff]
    exact ⟨fun h _ ⟨i, hi, heq⟩ ↦ heq ▸ h i hi, fun h i hi ↦ h (e i) ⟨i, hi, rfl⟩⟩
  rw [hpre, measureReal_def, Measure.infinitePi_pi _ (fun _ _ ↦ hE.compl), ENNReal.toReal_prod,
    Finset.prod_const, Finset.card_image_of_injective _ he, Finset.card_range, ← measureReal_def,
    probReal_compl_eq_one_sub hE]

private theorem seqHit_eq_real {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {e : ℕ → ℕ} (he : Function.Injective e)
    {E : Set α} (hE : MeasurableSet E) (j : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real {y : ℕ → α | seqHit e E y = j + 1} =
      (1 - ν.real E) ^ j * ν.real E := by
  let s : Finset ℕ := insert (e j) ((Finset.range j).image e)
  let t : ℕ → Set α := fun i ↦ if i = e j then E else Eᶜ
  have hpre : {y : ℕ → α | seqHit e E y = j + 1} = (s : Set ℕ).pi t := by
    ext y
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, s, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range, t]
    constructor
    · intro h i hi
      by_cases hex : ∃ a : ℕ, y (e a) ∈ E
      · classical
        rw [seqHit, dite_eq_left hex] at h
        have hf : Nat.find hex = j := by omega
        rcases hi with rfl | ⟨a, ha, rfl⟩
        · rw [ite_eq_left rfl]
          exact hf ▸ Nat.find_spec hex
        · have hne : e a ≠ e j := fun h' ↦ (Nat.ne_of_lt ha) (he h')
          rw [ite_eq_right hne]
          exact Nat.find_min hex (hf.symm ▸ ha)
      · classical
        rw [seqHit, dite_eq_right hex] at h
        exact (Nat.zero_ne_add_one j h).elim
    · intro h
      have hj : y (e j) ∈ E := by simpa using h (e j) (Or.inl rfl)
      have hex : ∃ a : ℕ, y (e a) ∈ E := ⟨j, hj⟩
      classical
      rw [seqHit, dite_eq_left hex]
      congr 1
      refine le_antisymm (Nat.find_min' hex hj) ?_
      rw [Nat.le_find_iff]
      intro a ha
      have hne : e a ≠ e j := fun h' ↦ ha.ne (he h')
      have := h (e a) (Or.inr ⟨a, ha, rfl⟩)
      rwa [ite_eq_right hne] at this
  have hmt : ∀ i ∈ s, MeasurableSet (t i) := fun i _ ↦ by
    dsimp only [t]
    split_ifs
    · exact hE
    · exact hE.compl
  have hj_not : e j ∉ (Finset.range j).image e := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro a ha h'
    exact ha.ne (he h')
  rw [hpre, measureReal_def, Measure.infinitePi_pi _ hmt, ENNReal.toReal_prod,
    Finset.prod_insert hj_not]
  have hhead : (ν (t (e j))).toReal = ν.real E := by
    dsimp only [t]
    rw [ite_eq_left rfl, ← measureReal_def]
  have htail : ∀ i ∈ (Finset.range j).image e, (ν (t i)).toReal = 1 - ν.real E := by
    intro i hi
    simp only [Finset.mem_image, Finset.mem_range] at hi
    obtain ⟨a, ha, rfl⟩ := hi
    have hne : e a ≠ e j := fun h' ↦ ha.ne (he h')
    dsimp only [t]
    rw [ite_eq_right hne, ← measureReal_def, probReal_compl_eq_one_sub hE]
  rw [hhead, Finset.prod_congr rfl htail, Finset.prod_const,
    Finset.card_image_of_injective _ he, Finset.card_range, mul_comm]

private theorem seqHit_zero_null {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {e : ℕ → ℕ} (he : Function.Injective e)
    {E : Set α} (hE : MeasurableSet E) (hp : 0 < ν.real E) :
    (Measure.infinitePi fun _ : ℕ ↦ ν) {y : ℕ → α | seqHit e E y = 0} = 0 := by
  have hp1 : ν.real E ≤ 1 := measureReal_le_one
  have hle : ∀ m : ℕ,
      (Measure.infinitePi fun _ : ℕ ↦ ν).real {y : ℕ → α | seqHit e E y = 0} ≤
        (1 - ν.real E) ^ m := by
    intro m
    rw [← seqHit_prefix_fail_real ν he hE m]
    refine measureReal_mono fun y hy i _ hi ↦ ?_
    classical
    have hex : ∃ a : ℕ, y (e a) ∈ E := ⟨i, hi⟩
    rw [mem_ofPred_eq, seqHit, dite_eq_left hex] at hy
    omega
  have hreal0 : (Measure.infinitePi fun _ : ℕ ↦ ν).real
      {y : ℕ → α | seqHit e E y = 0} = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp)) hle)
      measureReal_nonneg
  exact (measureReal_eq_zero_iff).mp hreal0

private theorem tsum_ennreal_geom_pair {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑' j : ℕ, ENNReal.ofReal ((1 - p) ^ j * (1 - q) ^ j * q) =
      ENNReal.ofReal (q / (1 - (1 - p) * (1 - q))) := by
  let r : ℝ := (1 - p) * (1 - q)
  have hr_nn : 0 ≤ r := mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1)
  have hr_lt : r < 1 :=
    calc r ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left (sub_le_self 1 hq0.le) (sub_nonneg.mpr hp1)
      _ < 1 := by linarith
  have heq : (fun j : ℕ ↦ (1 - p) ^ j * (1 - q) ^ j * q) = fun j ↦ q * r ^ j := by
    ext j
    dsimp only [r]
    rw [mul_pow]
    ring
  have hsum : Summable (fun j : ℕ ↦ (1 - p) ^ j * (1 - q) ^ j * q) := by
    rw [heq]
    exact (summable_geometric_of_lt_one hr_nn hr_lt).mul_left q
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (mul_nonneg
      (pow_nonneg (sub_nonneg.mpr hp1) j) (pow_nonneg (sub_nonneg.mpr hq1) j)) hq0.le) hsum,
    heq, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, div_eq_mul_inv]

private theorem prod_seqHit_le_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₁ : Measure α) [IsProbabilityMeasure ν₁] (ν₂ : Measure β) [IsProbabilityMeasure ν₂]
    {e₁ e₂ : ℕ → ℕ} (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    {E₁ : Set α} (hE₁ : MeasurableSet E₁) (hp₁ : 0 < ν₁.real E₁)
    {E₂ : Set β} (hE₂ : MeasurableSet E₂) (hp₂ : 0 < ν₂.real E₂) :
    ((Measure.infinitePi fun _ : ℕ ↦ ν₁).prod (Measure.infinitePi fun _ : ℕ ↦ ν₂))
      {z : (ℕ → α) × (ℕ → β) | seqHit e₂ E₂ z.2 ≤ seqHit e₁ E₁ z.1} ≤
      ENNReal.ofReal (ν₂.real E₂ / ν₁.real E₁) := by
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ ν₁
  let P₂ := Measure.infinitePi fun _ : ℕ ↦ ν₂
  let p := ν₁.real E₁
  let q := ν₂.real E₂
  have hp_le : p ≤ 1 := measureReal_le_one
  have hq_le : q ≤ 1 := measureReal_le_one
  let N₁ : Set (ℕ → α) := {y | seqHit e₁ E₁ y = 0}
  let N₂ : Set (ℕ → β) := {y | seqHit e₂ E₂ y = 0}
  have hN₁ : P₁ N₁ = 0 := seqHit_zero_null ν₁ he₁ hE₁ hp₁
  have hN₂ : P₂ N₂ = 0 := seqHit_zero_null ν₂ he₂ hE₂ hp₂
  let U : ℕ → Set (ℕ → α) := fun j ↦ {y | ∀ i < j, y (e₁ i) ∉ E₁}
  let V : ℕ → Set (ℕ → β) := fun j ↦ {y | seqHit e₂ E₂ y = j + 1}
  have hsub : {z : (ℕ → α) × (ℕ → β) | seqHit e₂ E₂ z.2 ≤ seqHit e₁ E₁ z.1} ⊆
      (N₁ ×ˢ univ) ∪ (univ ×ˢ N₂) ∪ ⋃ j : ℕ, U j ×ˢ V j := by
    rintro ⟨y₁, y₂⟩ hz
    by_cases h1 : y₁ ∈ N₁
    · exact Or.inl (Or.inl ⟨h1, mem_univ _⟩)
    · by_cases h2 : y₂ ∈ N₂
      · exact Or.inl (Or.inr ⟨mem_univ _, h2⟩)
      · refine Or.inr (mem_iUnion.mpr ?_)
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h2
        rw [Nat.succ_eq_add_one] at hj
        refine ⟨j, ?_, hj⟩
        have hle : j + 1 ≤ seqHit e₁ E₁ y₁ := by
          have := mem_ofPred_eq.mp hz
          rw [hj] at this
          exact this
        intro i hij hi_mem
        classical
        have hex : ∃ a : ℕ, y₁ (e₁ a) ∈ E₁ := ⟨i, hi_mem⟩
        rw [seqHit, dite_eq_left hex] at hle
        have hmin : Nat.find hex ≤ i := Nat.find_min' hex hi_mem
        omega
  have hterm : ∀ j : ℕ,
      (P₁.prod P₂) (U j ×ˢ V j) = ENNReal.ofReal ((1 - p) ^ j * (1 - q) ^ j * q) := by
    intro j
    rw [Measure.prod_prod, ← ENNReal.ofReal_toReal (measure_ne_top P₁ _),
      ← ENNReal.ofReal_toReal (measure_ne_top P₂ _), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    rw [← measureReal_def (μ := P₁), ← measureReal_def (μ := P₂),
      seqHit_prefix_fail_real ν₁ he₁ hE₁ j, seqHit_eq_real ν₂ he₂ hE₂ j]
    ring
  have hcalc : q / (1 - (1 - p) * (1 - q)) ≤ q / p := by
    have hden : p ≤ 1 - (1 - p) * (1 - q) := by nlinarith
    exact div_le_div_of_nonneg_left hp₂.le hp₁ hden
  calc (P₁.prod P₂) {z : (ℕ → α) × (ℕ → β) | seqHit e₂ E₂ z.2 ≤ seqHit e₁ E₁ z.1}
      ≤ (P₁.prod P₂) ((N₁ ×ˢ univ) ∪ (univ ×ˢ N₂) ∪ ⋃ j : ℕ, U j ×ˢ V j) := measure_mono hsub
    _ ≤ (P₁.prod P₂) (N₁ ×ˢ univ) + (P₁.prod P₂) (univ ×ˢ N₂) +
          (P₁.prod P₂) (⋃ j : ℕ, U j ×ˢ V j) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = (P₁.prod P₂) (⋃ j : ℕ, U j ×ˢ V j) := by
        rw [Measure.prod_prod, Measure.prod_prod, hN₁, hN₂, zero_mul, mul_zero, zero_add, zero_add]
    _ ≤ ∑' j : ℕ, (P₁.prod P₂) (U j ×ˢ V j) := measure_iUnion_le _
    _ = ∑' j : ℕ, ENNReal.ofReal ((1 - p) ^ j * (1 - q) ^ j * q) := tsum_congr hterm
    _ = ENNReal.ofReal (q / (1 - (1 - p) * (1 - q))) :=
        tsum_ennreal_geom_pair hp₁ hp_le hp₂ hq_le
    _ ≤ ENNReal.ofReal (q / p) := ENNReal.ofReal_le_ofReal hcalc

private def rowDomEvent (x₀ : ℕ → ℝ) (k : ℕ) : Set (ℕ → ℝ) :=
  (Finset.range k : Set ℕ).pi (fun r ↦ Set.Ici (x₀ r))

private theorem measurableSet_rowDomEvent (x₀ : ℕ → ℝ) (k : ℕ) :
    MeasurableSet (rowDomEvent x₀ k) :=
  MeasurableSet.pi (Finset.countable_toSet (Finset.range k)) fun _ _ ↦ measurableSet_Ici

private def rowSurv (μ : Measure ℝ) (x₀ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ r ∈ Finset.range k, survivalFun μ (x₀ r)

private theorem rowSurv_pos {μ : Measure ℝ} {x₀ : ℕ → ℝ}
    (hx0 : ∀ r : ℕ, 0 < survivalFun μ (x₀ r)) (k : ℕ) : 0 < rowSurv μ x₀ k :=
  Finset.prod_pos fun r _ ↦ hx0 r

private theorem infinitePi_rowDomEvent_real (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x₀ : ℕ → ℝ) (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real (rowDomEvent x₀ k) = rowSurv μ x₀ k := by
  rw [rowDomEvent, measureReal_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_Ici), ENNReal.toReal_prod, rowSurv]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← measureReal_def, survivalFun_apply]

private def XSlice (x₀ : ℕ → ℝ) (i r : ℕ) (x₁ : ℕ × ℕ → ℝ) : ℝ :=
  if i = 0 then x₀ r else x₁ (i - 1, r)

private theorem dom_row_no_lt_null (μ : Measure ℝ) [IsProbabilityMeasure μ] {x₀ : ℕ → ℝ}
    (htend : Tendsto (rowSurv μ x₀) atTop (𝓝 0)) (j : ℕ) :
    (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ)
      {x₁ : ℕ × ℕ → ℝ | ¬ ∃ r : ℕ, x₁ (j, r) < x₀ r} = 0 := by
  have hle : ∀ m : ℕ,
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ).real
        {x₁ : ℕ × ℕ → ℝ | ¬ ∃ r : ℕ, x₁ (j, r) < x₀ r} ≤ rowSurv μ x₀ m := by
    intro m
    let s : Finset (ℕ × ℕ) := (Finset.range m).image (fun r ↦ (j, r))
    have hsub : {x₁ : ℕ × ℕ → ℝ | ¬ ∃ r : ℕ, x₁ (j, r) < x₀ r} ⊆
        (s : Set (ℕ × ℕ)).pi (fun p ↦ Set.Ici (x₀ p.2)) := by
      intro x₁ hx₁ p hp
      simp only [Finset.mem_coe, s, Finset.mem_image, Finset.mem_range] at hp
      obtain ⟨r, _, rfl⟩ := hp
      simp only [mem_Ici]
      exact not_lt.mp fun hlt ↦ hx₁ ⟨r, hlt⟩
    refine (measureReal_mono hsub).trans_eq ?_
    rw [measureReal_def, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_Ici),
      ENNReal.toReal_prod, Finset.prod_image]
    · simp_rw [← measureReal_def, ← survivalFun_apply, rowSurv]
    · intro a _ b _ hab
      exact (Prod.mk.injEq j a j b).mp hab |>.2
  exact (measureReal_eq_zero_iff).mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) measureReal_nonneg)

private theorem firstDomExceed_ae_eq_seqHit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x₀ : ℕ → ℝ} (htend : Tendsto (rowSurv μ x₀) atTop (𝓝 0)) (k : ℕ) :
    ∀ᵐ x₁ ∂(Measure.infinitePi fun _ : ℕ × ℕ ↦ μ),
      firstDomExceed (XSlice x₀) k x₁ =
        seqHit id (rowDomEvent x₀ k) (MeasurableEquiv.curry ℕ ℕ ℝ x₁) := by
  have hae : ∀ᵐ x₁ ∂(Measure.infinitePi fun _ : ℕ × ℕ ↦ μ),
      ∀ j : ℕ, ∃ r : ℕ, x₁ (j, r) < x₀ r :=
    ae_all_iff.mpr fun j ↦ ae_iff.mpr (by simpa using dom_row_no_lt_null μ htend j)
  filter_upwards [hae] with x₁ hx₁
  have hiff : ∀ j : ℕ,
      k ≤ domRunLength (XSlice x₀) (j + 1) x₁ ↔
        MeasurableEquiv.curry ℕ ℕ ℝ x₁ j ∈ rowDomEvent x₀ k := by
    intro j
    have hlt : ∃ r : ℕ, XSlice x₀ (j + 1) r x₁ < XSlice x₀ 0 r x₁ := by
      simpa [XSlice] using hx₁ j
    rw [le_domRunLength_iff hlt k]
    simp only [XSlice, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, rowDomEvent, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_Ici,
      MeasurableEquiv.coe_curry, Function.curry_apply]
    exact ⟨fun h r hr ↦ h ⟨r, hr⟩, fun h r ↦ h r.1 r.2⟩
  by_cases h1 : ∃ i : ℕ, 1 ≤ i ∧ k ≤ domRunLength (XSlice x₀) i x₁
  · have h2 : ∃ j : ℕ, MeasurableEquiv.curry ℕ ℕ ℝ x₁ (id j) ∈ rowDomEvent x₀ k := by
      obtain ⟨i, hi1, hik⟩ := h1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      exact ⟨j, (hiff j).mp hik⟩
    classical
    rw [firstDomExceed_def, dite_eq_left h1, seqHit, dite_eq_left h2]
    refine le_antisymm ?_ ?_
    · exact Nat.find_min' h1 ⟨Nat.succ_pos _, (hiff (Nat.find h2)).mpr (Nat.find_spec h2)⟩
    · have hspec1 := Nat.find_spec h1
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hspec1.1
      have hj_ge : Nat.find h2 ≤ j := Nat.find_min' h2 ((hiff j).mp (hj ▸ hspec1.2))
      omega
  · have h2 : ¬ ∃ j : ℕ, MeasurableEquiv.curry ℕ ℕ ℝ x₁ (id j) ∈ rowDomEvent x₀ k := by
      rintro ⟨j, hj⟩
      exact h1 ⟨j + 1, Nat.succ_pos j, (hiff j).mpr hj⟩
    classical
    rw [firstDomExceed_def, dite_eq_right h1, seqHit, dite_eq_right h2]

private theorem firstGeomExceed_eq_seqHit (k : ℕ) (g : ℕ → ℕ) :
    firstGeomExceed (fun i ω ↦ ω i) k g = seqHit Nat.succ {n : ℕ | k ≤ n} g := by
  classical
  by_cases h1 : ∃ i : ℕ, 1 ≤ i ∧ k ≤ g i
  · have h2 : ∃ j : ℕ, g (Nat.succ j) ∈ {n : ℕ | k ≤ n} := by
      obtain ⟨i, hi1, hik⟩ := h1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      exact ⟨j, hik⟩
    rw [firstGeomExceed_def, dite_eq_left h1, seqHit, dite_eq_left h2]
    have h2_spec := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) h2
    dsimp only [mem_ofPred_eq] at h2_spec
    rw [Nat.succ_eq_add_one] at h2_spec
    refine le_antisymm (Nat.find_min' h1 ⟨Nat.succ_pos _, h2_spec⟩) ?_
    have hspec1 := Nat.find_spec h1
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hspec1.1
    have hj_mem : g (Nat.succ j) ∈ {n : ℕ | k ≤ n} := by
      rw [Nat.succ_eq_add_one, ← hj]
      exact hspec1.2
    have hj_ge := @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) h2 j hj_mem
    omega
  · have h2 : ¬ ∃ j : ℕ, g (Nat.succ j) ∈ {n : ℕ | k ≤ n} := fun ⟨j, hj⟩ ↦
      h1 ⟨j + 1, Nat.succ_pos j, hj⟩
    rw [firstGeomExceed_def, dite_eq_right h1, seqHit, dite_eq_right h2]

private theorem dite_find_congr {P Q : ℕ → Prop} {decP : DecidablePred P} {decQ : DecidablePred Q}
    {hexP : Decidable (∃ n, P n)} {hexQ : Decidable (∃ n, Q n)} (hiff : ∀ n, P n ↔ Q n) :
    (@dite ℕ (∃ n, P n) hexP (fun h ↦ @Nat.find P decP h) (fun _ ↦ 0)) =
      (@dite ℕ (∃ n, Q n) hexQ (fun h ↦ @Nat.find Q decQ h) (fun _ ↦ 0)) := by
  by_cases h1 : ∃ n, P n
  · have h2 : ∃ n, Q n := let ⟨n, hn⟩ := h1; ⟨n, (hiff n).mp hn⟩
    rw [dite_eq_left h1, dite_eq_left h2]
    exact le_antisymm (@Nat.find_min' P decP h1 _ ((hiff _).mpr (@Nat.find_spec Q decQ h2)))
      (@Nat.find_min' Q decQ h2 _ ((hiff _).mp (@Nat.find_spec P decP h1)))
  · have h2 : ¬ ∃ n, Q n := fun ⟨n, hn⟩ ↦ h1 ⟨n, (hiff n).mpr hn⟩
    rw [dite_eq_right h1, dite_eq_right h2]

private theorem prod_slice_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {x₀ : ℕ → ℝ} (hx0 : ∀ r : ℕ, 0 < survivalFun μ (x₀ r))
    (htend : Tendsto (rowSurv μ x₀) atTop (𝓝 0)) (k : ℕ) :
    ((Measure.infinitePi fun _ : ℕ × ℕ ↦ μ).prod
        (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α))
      {p : (ℕ × ℕ → ℝ) × (ℕ → ℕ) |
        firstGeomExceed (fun i ω ↦ ω i) k p.2 ≤ firstDomExceed (XSlice x₀) k p.1} ≤
      ENNReal.ofReal ((1 - (α : ℝ)) ^ k / rowSurv μ x₀ k) ∧
    ((Measure.infinitePi fun _ : ℕ × ℕ ↦ μ).prod
        (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α))
      {p : (ℕ × ℕ → ℝ) × (ℕ → ℕ) |
        firstDomExceed (XSlice x₀) k p.1 ≤ firstGeomExceed (fun i ω ↦ ω i) k p.2} ≤
      ENNReal.ofReal (rowSurv μ x₀ k / (1 - (α : ℝ)) ^ k) := by
  let P₁ := Measure.infinitePi fun _ : ℕ × ℕ ↦ μ
  let ν₀ := Measure.infinitePi fun _ : ℕ ↦ μ
  let Q₁ := Measure.infinitePi fun _ : ℕ ↦ ν₀
  let P₂ := Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α
  let e := MeasurableEquiv.curry ℕ ℕ ℝ
  let f : (ℕ × ℕ → ℝ) × (ℕ → ℕ) → (ℕ → ℕ → ℝ) × (ℕ → ℕ) := fun p ↦ (e p.1, p.2)
  have hf_meas : Measurable f := (e.measurable.comp measurable_fst).prodMk measurable_snd
  have hf_map : (P₁.prod P₂).map f = Q₁.prod P₂ := by
    rw [show f = Prod.map e id from rfl, ← Measure.map_prod_map P₁ P₂ e.measurable measurable_id,
      Measure.infinitePi_map_curry (fun _ _ : ℕ ↦ μ), Measure.map_id]
  have hp₁ : 0 < ν₀.real (rowDomEvent x₀ k) := by
    rw [infinitePi_rowDomEvent_real]; exact rowSurv_pos hx0 k
  have hp₂ : 0 < (geometricMeasure α).real {n : ℕ | k ≤ n} := by
    rw [TauCeti.Probability.geometricMeasure_real_Ici (fun h ↦ by simp [h] at hα0) k]
    exact pow_pos (sub_pos.mpr hα1) k
  have hae_diff : (P₁.prod P₂)
      {p | firstDomExceed (XSlice x₀) k p.1 ≠ seqHit id (rowDomEvent x₀ k) (e p.1)} = 0 := by
    have heq : {p : (ℕ × ℕ → ℝ) × (ℕ → ℕ) |
          firstDomExceed (XSlice x₀) k p.1 ≠ seqHit id (rowDomEvent x₀ k) (e p.1)} =
        {x₁ | firstDomExceed (XSlice x₀) k x₁ ≠ seqHit id (rowDomEvent x₀ k) (e x₁)} ×ˢ univ := by
      ext ⟨x₁, g⟩; simp
    rw [heq, Measure.prod_prod, ae_iff.mp (firstDomExceed_ae_eq_seqHit μ htend k), zero_mul]
  have hq₁_eq : ν₀.real (rowDomEvent x₀ k) = rowSurv μ x₀ k := infinitePi_rowDomEvent_real μ x₀ k
  have hq₂_eq : (geometricMeasure α).real {n : ℕ | k ≤ n} = (1 - (α : ℝ)) ^ k :=
    TauCeti.Probability.geometricMeasure_real_Ici (fun h ↦ by simp [h] at hα0) k
  let S₁ : (ℕ → ℕ → ℝ) → ℕ := seqHit id (rowDomEvent x₀ k)
  let S₂ : (ℕ → ℕ) → ℕ := seqHit Nat.succ {n : ℕ | k ≤ n}
  have hmS₁ : Measurable fun z : (ℕ → ℕ → ℝ) × (ℕ → ℕ) ↦ S₁ z.1 :=
    (measurable_seqHit id (measurableSet_rowDomEvent x₀ k)).comp measurable_fst
  have hmS₂ : Measurable fun z : (ℕ → ℕ → ℝ) × (ℕ → ℕ) ↦ S₂ z.2 :=
    (measurable_seqHit Nat.succ MeasurableSet.of_discrete).comp measurable_snd
  have hpush : ∀ R : ℕ → ℕ → Prop,
      MeasurableSet {z : (ℕ → ℕ → ℝ) × (ℕ → ℕ) | R (S₁ z.1) (S₂ z.2)} →
      (P₁.prod P₂) {p | R (firstDomExceed (XSlice x₀) k p.1)
        (firstGeomExceed (fun i ω ↦ ω i) k p.2)} ≤
      (Q₁.prod P₂) {z | R (S₁ z.1) (S₂ z.2)} := fun R hmR ↦ by
    calc (P₁.prod P₂) {p | R (firstDomExceed (XSlice x₀) k p.1)
          (firstGeomExceed (fun i ω ↦ ω i) k p.2)}
        ≤ (P₁.prod P₂) ({p | firstDomExceed (XSlice x₀) k p.1 ≠ S₁ (e p.1)} ∪
            (f ⁻¹' {z | R (S₁ z.1) (S₂ z.2)})) := by
          refine measure_mono fun ⟨x₁, g⟩ hx ↦ ?_
          by_cases heq : firstDomExceed (XSlice x₀) k x₁ = S₁ (e x₁)
          · refine Or.inr ?_
            simp only [mem_preimage, mem_ofPred_eq, f]
            simpa [heq, firstGeomExceed_eq_seqHit, S₂] using hx
          · exact Or.inl heq
      _ ≤ (P₁.prod P₂) {p | firstDomExceed (XSlice x₀) k p.1 ≠ S₁ (e p.1)} +
            (P₁.prod P₂) (f ⁻¹' {z | R (S₁ z.1) (S₂ z.2)}) := measure_union_le _ _
      _ = (Q₁.prod P₂) {z | R (S₁ z.1) (S₂ z.2)} := by
          rw [hae_diff, zero_add, ← Measure.map_apply hf_meas hmR, hf_map]
  constructor
  · refine (hpush (fun a b ↦ b ≤ a) (measurableSet_le hmS₂ hmS₁)).trans ?_
    rw [← hq₁_eq, ← hq₂_eq]
    exact prod_seqHit_le_bound ν₀ (geometricMeasure α) Function.injective_id Nat.succ_injective
      (measurableSet_rowDomEvent x₀ k) hp₁ MeasurableSet.of_discrete hp₂
  · refine (hpush (fun a b ↦ a ≤ b) (measurableSet_le hmS₁ hmS₂)).trans ?_
    have hm : MeasurableSet {z : (ℕ → ℕ → ℝ) × (ℕ → ℕ) | S₁ z.1 ≤ S₂ z.2} :=
      measurableSet_le hmS₁ hmS₂
    rw [← Measure.prod_swap (μ := P₂) (ν := Q₁), Measure.map_apply measurable_swap hm]
    change (P₂.prod Q₁) {w : (ℕ → ℕ) × (ℕ → ℕ → ℝ) | S₁ w.2 ≤ S₂ w.1} ≤ _
    rw [← hq₁_eq, ← hq₂_eq]
    exact prod_seqHit_le_bound (geometricMeasure α) ν₀ Nat.succ_injective Function.injective_id
      MeasurableSet.of_discrete hp₂ (measurableSet_rowDomEvent x₀ k) hp₁

private abbrev CanonSpace := (ℕ → ℝ) × ((ℕ × ℕ → ℝ) × (ℕ → ℕ))

private def canonMeasure (μ : Measure ℝ) (α : unitInterval) : Measure CanonSpace :=
  (Measure.infinitePi fun _ : ℕ ↦ μ).prod
    ((Measure.infinitePi fun _ : ℕ × ℕ ↦ μ).prod
      (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α))

private instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (α : unitInterval) :
    IsProbabilityMeasure (canonMeasure μ α) := by
  dsimp only [canonMeasure]; infer_instance

private def XCan (i r : ℕ) (z : CanonSpace) : ℝ :=
  if i = 0 then z.1 r else z.2.1 (i - 1, r)

private def GCan (i : ℕ) (z : CanonSpace) : ℕ := z.2.2 i

private theorem domRunLength_XCan_slice (x₀ : ℕ → ℝ) (x₁ : ℕ × ℕ → ℝ) (g : ℕ → ℕ) (i : ℕ) :
    domRunLength XCan i (x₀, (x₁, g)) = domRunLength (XSlice x₀) i x₁ := by
  simp only [domRunLength_def]
  exact dite_find_congr fun _ ↦ Iff.rfl

private theorem firstDomExceed_XCan_slice (x₀ : ℕ → ℝ) (x₁ : ℕ × ℕ → ℝ) (g : ℕ → ℕ) (k : ℕ) :
    firstDomExceed XCan k (x₀, (x₁, g)) = firstDomExceed (XSlice x₀) k x₁ := by
  simp only [firstDomExceed_def]
  exact dite_find_congr fun i ↦ by rw [domRunLength_XCan_slice]

private theorem measurable_XCan (i r : ℕ) : Measurable (XCan i r) := by
  change Measurable fun z : CanonSpace ↦ if i = 0 then z.1 r else z.2.1 (i - 1, r)
  split_ifs
  · exact (measurable_pi_apply r).comp measurable_fst
  · exact (measurable_pi_apply (i - 1, r)).comp (measurable_fst.comp measurable_snd)

private theorem measurable_GCan (i : ℕ) : Measurable (GCan i) :=
  (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)

private theorem hasLaw_canon_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (hiidX : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P) (hX : ∀ i j, HasLaw (X i j) μ P)
    (α : unitInterval) {G : ℕ → Ω → ℕ} (hiidG : iIndepFun G P)
    (hG : ∀ i, HasLaw (G i) (geometricMeasure α) P)
    (hindepXG : IndepFun (fun ω (p : ℕ × ℕ) ↦ X p.1 p.2 ω) (fun ω (i : ℕ) ↦ G i ω) P) :
    HasLaw (fun ω : Ω ↦ (fun r ↦ X 0 r ω, (fun p ↦ X (p.1 + 1) p.2 ω, fun i ↦ G i ω)))
      (canonMeasure μ α) P := by
  let Xall : Ω → (ℕ × ℕ → ℝ) := fun ω p ↦ X p.1 p.2 ω
  let Gall : Ω → (ℕ → ℕ) := fun ω i ↦ G i ω
  have hXaem : AEMeasurable Xall P := aemeasurable_pi_iff.mpr fun p ↦ (hX p.1 p.2).aemeasurable
  have hGaem : AEMeasurable Gall P := aemeasurable_pi_iff.mpr fun i ↦ (hG i).aemeasurable
  have hXlaw := hiidX.hasLaw_infinitePi (fun p : ℕ × ℕ ↦ hX p.1 p.2) hXaem
  have hGlaw := hiidG.hasLaw_infinitePi hG hGaem
  let splitX : (ℕ × ℕ → ℝ) → (ℕ → ℝ) × (ℕ × ℕ → ℝ) := fun x ↦
    (fun r ↦ x (0, r), fun p ↦ x (p.1 + 1, p.2))
  have hsplit_meas : Measurable splitX :=
    (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (0, r)).prodMk
      (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1 + 1, p.2))
  have he₀_inj : Function.Injective (fun r : ℕ ↦ (0, r)) :=
    fun _ _ h ↦ (Prod.mk.injEq 0 _ 0 _).mp h |>.2
  have he₁_inj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := fun _ _ h ↦ by
    have := (Prod.mk.injEq _ _ _ _).mp h; exact Prod.ext (by omega) this.2
  have hdisj : Disjoint (Set.range fun r : ℕ ↦ (0, r))
      (Set.range fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := by
    rw [Set.disjoint_left]; rintro _ ⟨r, rfl⟩ ⟨p, hp⟩
    have := (Prod.mk.injEq _ _ _ _).mp hp; omega
  have hsplit_map : (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ).map splitX =
      (Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ) := by
    rw [TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ × ℕ ↦ μ) he₁_inj hdisj,
      Measure.map_infinitePi_infinitePi_of_inj he₀_inj]
  have hsplit_law : HasLaw (splitX ∘ Xall)
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ)) P :=
    ⟨hsplit_meas.aemeasurable.comp_aemeasurable hXaem, by
      rw [← AEMeasurable.map_map_of_aemeasurable hsplit_meas.aemeasurable hXaem,
        hXlaw.map_eq, hsplit_map]⟩
  have hind_split := hindepXG.comp₀ hXaem hGaem hsplit_meas.aemeasurable measurable_id.aemeasurable
  have hpair_map : P.map (fun ω ↦ ((splitX ∘ Xall) ω, Gall ω)) =
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ)).prod
        (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α) := by
    rw [hind_split.map_prod_eq_prod_map_map hsplit_law.aemeasurable hGaem,
      hsplit_law.map_eq, hGlaw.map_eq]
  refine ⟨MeasurableEquiv.prodAssoc.measurable.aemeasurable.comp_aemeasurable
      (hsplit_law.aemeasurable.prodMk hGaem), ?_⟩
  have hcomp : (fun ω : Ω ↦ (fun r ↦ X 0 r ω, (fun p ↦ X (p.1 + 1) p.2 ω, fun i ↦ G i ω))) =
      MeasurableEquiv.prodAssoc ∘ (fun ω ↦ ((splitX ∘ Xall) ω, Gall ω)) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      MeasurableEquiv.prodAssoc.measurable.aemeasurable (hsplit_law.aemeasurable.prodMk hGaem),
    hpair_map, Measure.prodAssoc_prod, canonMeasure]

private noncomputable def logAvg (μ : Measure ℝ) (k : ℕ) (x₀ : ℕ → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ r ∈ Finset.range k, (-Real.log (survivalFun μ (x₀ r)))

private theorem rowSurv_eq_exp_logAvg {μ : Measure ℝ} {x₀ : ℕ → ℝ}
    (hx0 : ∀ r : ℕ, 0 < survivalFun μ (x₀ r)) (k : ℕ) :
    rowSurv μ x₀ k = Real.exp (-((k : ℝ) * logAvg μ k x₀)) := by
  by_cases hk : k = 0
  · subst hk; simp [rowSurv, logAvg]
  · have hmul : -((k : ℝ) * logAvg μ k x₀) =
        ∑ r ∈ Finset.range k, Real.log (survivalFun μ (x₀ r)) := by
      dsimp only [logAvg]
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), one_mul, ← Finset.sum_neg_distrib]
      simp_rw [neg_neg]
    rw [hmul, Real.exp_sum, rowSurv]
    exact Finset.prod_congr rfl fun r _ ↦ (Real.exp_log (hx0 r)).symm

private theorem rowSurv_tendsto_zero_of_ge {μ : Measure ℝ} {x₀ : ℕ → ℝ} (hγ : 0 < gammaConst μ)
    (hx0 : ∀ r : ℕ, 0 < survivalFun μ (x₀ r)) {K₀ : ℕ}
    (hge : ∀ k ≥ K₀, gammaConst μ / 2 ≤ logAvg μ k x₀) :
    Tendsto (rowSurv μ x₀) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ -((k : ℝ) * (gammaConst μ / 2))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const (half_pos hγ) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp h1) (Eventually.of_forall fun k ↦ (rowSurv_pos hx0 k).le) ?_
  filter_upwards [eventually_ge_atTop K₀] with k hk
  rw [rowSurv_eq_exp_logAvg hx0 k]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hge k hk) (Nat.cast_nonneg k)))

private theorem ae_logAvg_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ x₀ ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      (∀ r : ℕ, 0 < survivalFun μ (x₀ r)) ∧
        Tendsto (fun k : ℕ ↦ logAvg μ k x₀) atTop (𝓝 (gammaConst μ)) := by
  have hpos : ∀ᵐ x₀ ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      ∀ r : ℕ, 0 < survivalFun μ (x₀ r) := ae_all_iff.mpr fun r ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) r).quasiMeasurePreserving.ae
      (ae_survivalFun_pos μ)
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi μ (integrable_log_survivalFun μ).neg
  have hint_eq : (∫ y, (-fun x ↦ Real.log (survivalFun μ x)) y ∂μ) = gammaConst μ := by
    change (∫ y, -Real.log (survivalFun μ y) ∂μ) = gammaConst μ
    rw [integral_neg, gammaConst_apply]
  rw [hint_eq] at hsl
  filter_upwards [hpos, hsl] with x₀ hx0 hsl0
  exact ⟨hx0, by simpa [logAvg, smul_eq_mul] using hsl0⟩

private theorem canon_ae_not_eventually_of_slice_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α : unitInterval) {B : ℕ → Set (ℕ → ℝ)} (hB_meas : ∀ K₀, MeasurableSet (B K₀))
    (hB_ae : ∀ᵐ x₀ ∂(Measure.infinitePi fun _ : ℕ ↦ μ), ∃ K₀ : ℕ, 1 ≤ K₀ ∧ x₀ ∈ B K₀)
    {ev : ℕ → CanonSpace → Prop} (hev_meas : ∀ k, MeasurableSet {z | ev k z})
    {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hslice : ∀ K₀, 1 ≤ K₀ → ∀ k, K₀ ≤ k → ∀ x₀ ∈ B K₀,
      ((Measure.infinitePi fun _ : ℕ × ℕ ↦ μ).prod
        (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α))
        (Prod.mk x₀ ⁻¹' {z | ev k z}) ≤ ENNReal.ofReal (ζ ^ k)) :
    ∀ᵐ z ∂canonMeasure μ α, ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, ¬ ev k z := by
  have hB_can : ∀ᵐ z ∂canonMeasure μ α, ∃ K₀ : ℕ, 1 ≤ K₀ ∧ z.1 ∈ B K₀ :=
    (measurePreserving_fst : MeasurePreserving Prod.fst (canonMeasure μ α)
      (Measure.infinitePi fun _ : ℕ ↦ μ)).quasiMeasurePreserving.ae hB_ae
  have hK₀_ev : ∀ K₀ : ℕ, 1 ≤ K₀ → ∀ᵐ z ∂canonMeasure μ α,
      z.1 ∈ B K₀ → ∀ᶠ k in atTop, ¬ ev k z := by
    intro K₀ hK₀
    let S : ℕ → Set CanonSpace := fun k ↦
      if k < K₀ then ∅ else {z : CanonSpace | z.1 ∈ B K₀ ∧ ev k z}
    have hsum_ne_top : (∑' k : ℕ, canonMeasure μ α (S k)) ≠ ⊤ := by
      have hle : ∀ k : ℕ, canonMeasure μ α (S k) ≤ ENNReal.ofReal (ζ ^ k) := by
        intro k; dsimp only [S]; split_ifs with hk0
        · simp
        · have hS_meas : MeasurableSet {z : CanonSpace | z.1 ∈ B K₀ ∧ ev k z} :=
            ((hB_meas K₀).preimage measurable_fst).inter (hev_meas k)
          rw [canonMeasure, Measure.prod_apply hS_meas]
          calc ∫⁻ x₀, ((Measure.infinitePi fun _ : ℕ × ℕ ↦ μ).prod
                  (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α))
                    (Prod.mk x₀ ⁻¹' {z : CanonSpace | z.1 ∈ B K₀ ∧ ev k z})
                  ∂(Measure.infinitePi fun _ : ℕ ↦ μ)
              ≤ ∫⁻ _, ENNReal.ofReal (ζ ^ k) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) :=
                lintegral_mono fun x₀ ↦ by
                  by_cases hx0 : x₀ ∈ B K₀
                  · rw [show Prod.mk x₀ ⁻¹' {z : CanonSpace | z.1 ∈ B K₀ ∧ ev k z} =
                        Prod.mk x₀ ⁻¹' {z | ev k z} from by ext ⟨_, _⟩; simp [hx0]]
                    exact hslice K₀ hK₀ k (not_lt.mp hk0) x₀ hx0
                  · simp [show Prod.mk x₀ ⁻¹' {z : CanonSpace | z.1 ∈ B K₀ ∧ ev k z} = ∅ from by
                      ext ⟨_, _⟩; simp [hx0]]
            _ = ENNReal.ofReal (ζ ^ k) := by rw [lintegral_const, measure_univ, mul_one]
      have htsum_fin : (∑' k : ℕ, ENNReal.ofReal (ζ ^ k)) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hζ0 k)
          (summable_geometric_of_lt_one hζ0 hζ1)]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top htsum_fin (tsum_le_tsum hle)
    filter_upwards [ae_eventually_notMem hsum_ne_top] with z hz hzB
    filter_upwards [hz, eventually_ge_atTop K₀] with k hnot hk0 hbad
    apply hnot; dsimp only [S]; rw [ite_eq_right (not_lt.mpr hk0)]; exact ⟨hzB, hbad⟩
  have h_all : ∀ᵐ z ∂canonMeasure μ α, ∀ K₀ : ℕ, 1 ≤ K₀ →
      z.1 ∈ B K₀ → ∀ᶠ k in atTop, ¬ ev k z := ae_all_iff.mpr fun K₀ ↦ by
    by_cases hK₀ : 1 ≤ K₀
    · exact (hK₀_ev K₀ hK₀).mono fun _ h _ ↦ h
    · exact ae_of_all _ fun _ h ↦ (hK₀ h).elim
  filter_upwards [hB_can, h_all] with z ⟨K₀, hK₀, hzB⟩ hall
  obtain ⟨K, hK⟩ := (hall K₀ hK₀ hzB).exists_forall_of_atTop
  exact ⟨max K 1, le_max_right K 1, fun k hk ↦ hK k (le_trans (le_max_left K 1) hk)⟩

private theorem canon_ae_reach_dom (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c) (α : unitInterval) :
    ∀ᵐ z ∂canonMeasure μ α, ∀ k : ℕ, ∃ i : ℕ, 1 ≤ i ∧ k ≤ domRunLength XCan i z := by
  have hγ : 0 < gammaConst μ := (gammaConst_pos_iff_not_dirac μ).mpr hnd
  rw [ae_all_iff]
  intro k
  have hset_meas : MeasurableSet
      {z : CanonSpace | ¬ ∃ i : ℕ, 1 ≤ i ∧ k ≤ domRunLength XCan i z} := by
    rw [show {z : CanonSpace | ¬ ∃ i : ℕ, 1 ≤ i ∧ k ≤ domRunLength XCan i z} =
        (⋃ i : ℕ, ⋃ (_ : 1 ≤ i), {z | k ≤ domRunLength XCan i z})ᶜ from by ext z; simp]
    exact (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le measurable_const (measurable_domRunLength measurable_XCan i)).compl
  have hae_x₀ : ∀ᵐ x₀ ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      ((Measure.infinitePi fun _ : ℕ × ℕ ↦ μ).prod
        (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α))
          (Prod.mk x₀ ⁻¹' {z : CanonSpace | ¬ ∃ i : ℕ, 1 ≤ i ∧ k ≤ domRunLength XCan i z}) =
        0 := by
    filter_upwards [ae_logAvg_tendsto μ] with x₀ ⟨hx0_pos, htend⟩
    obtain ⟨K₀, hK₀⟩ := (htend.eventually (Ici_mem_nhds (half_lt_self hγ))).exists_forall_of_atTop
    have htend_row := rowSurv_tendsto_zero_of_ge hγ hx0_pos hK₀
    have hsub : Prod.mk x₀ ⁻¹' {z : CanonSpace | ¬ ∃ i : ℕ, 1 ≤ i ∧ k ≤ domRunLength XCan i z} ⊆
        {x₁ : ℕ × ℕ → ℝ | firstDomExceed (XSlice x₀) k x₁ = 0} ×ˢ univ := by
      rintro ⟨x₁, g⟩ hx; refine ⟨?_, mem_univ _⟩
      simp only [mem_preimage, mem_ofPred_eq] at hx ⊢
      simp_rw [domRunLength_XCan_slice] at hx
      classical
      rw [firstDomExceed_def, dite_eq_right hx]
    have hnull1 : (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ)
        {x₁ | firstDomExceed (XSlice x₀) k x₁ = 0} = 0 := by
      by_cases hk0 : k = 0
      · subst hk0
        have he : {x₁ | firstDomExceed (XSlice x₀) 0 x₁ = 0} = ∅ := by
          ext x₁; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          have hex : ∃ i : ℕ, 1 ≤ i ∧ 0 ≤ domRunLength (XSlice x₀) i x₁ :=
            ⟨1, le_rfl, Nat.zero_le _⟩
          classical
          rw [firstDomExceed_def, dite_eq_left hex]
          have := (Nat.find_spec hex).1; omega
        rw [he, measure_empty]
      · let e := MeasurableEquiv.curry ℕ ℕ ℝ
        have hsub1 : {x₁ | firstDomExceed (XSlice x₀) k x₁ = 0} ⊆
            {x₁ | firstDomExceed (XSlice x₀) k x₁ ≠ seqHit id (rowDomEvent x₀ k) (e x₁)} ∪
              e ⁻¹' {y | seqHit id (rowDomEvent x₀ k) y = 0} := fun x₁ hx₁ ↦ by
          by_cases h : firstDomExceed (XSlice x₀) k x₁ = seqHit id (rowDomEvent x₀ k) (e x₁)
          · exact Or.inr (show seqHit id (rowDomEvent x₀ k) (e x₁) = 0 from h ▸ hx₁)
          · exact Or.inl h
        refine measure_mono_null hsub1 (measure_union_null
          (ae_iff.mp (firstDomExceed_ae_eq_seqHit μ htend_row k)) ?_)
        change (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ)
          (e ⁻¹' (seqHit id (rowDomEvent x₀ k) ⁻¹' {0})) = 0
        rw [← Measure.map_apply e.measurable
            ((measurable_seqHit id (measurableSet_rowDomEvent x₀ k)) (measurableSet_singleton 0)),
          Measure.infinitePi_map_curry (fun _ _ : ℕ ↦ μ)]
        exact seqHit_zero_null (Measure.infinitePi fun _ : ℕ ↦ μ) Function.injective_id
          (measurableSet_rowDomEvent x₀ k) (by
            rw [infinitePi_rowDomEvent_real]; exact rowSurv_pos hx0_pos k)
    refine measure_mono_null hsub ?_; rw [Measure.prod_prod, hnull1, zero_mul]
  have hzero : canonMeasure μ α
      {z : CanonSpace | ¬ ∃ i : ℕ, 1 ≤ i ∧ k ≤ domRunLength XCan i z} = 0 := by
    rw [canonMeasure, Measure.prod_apply hset_meas, lintegral_congr_ae hae_x₀, lintegral_zero]
  exact ae_iff.mpr (by simpa using hzero)

private theorem canon_ae_reach_geom (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∀ᵐ z ∂canonMeasure μ α, ∀ k : ℕ, ∃ i : ℕ, 1 ≤ i ∧ k ≤ GCan i z := by
  rw [ae_all_iff]; intro k
  have hnull2 : (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)
      {g : ℕ → ℕ | ¬ ∃ i : ℕ, 1 ≤ i ∧ k ≤ g i} = 0 := by
    have hsub : {g : ℕ → ℕ | ¬ ∃ i : ℕ, 1 ≤ i ∧ k ≤ g i} ⊆
        {g : ℕ → ℕ | seqHit Nat.succ {n : ℕ | k ≤ n} g = 0} := fun g hg ↦ by
      have hno : ¬ ∃ j : ℕ, g (Nat.succ j) ∈ {n : ℕ | k ≤ n} := fun ⟨j, hj⟩ ↦
        hg ⟨j + 1, Nat.succ_pos j, hj⟩
      classical
      rw [mem_ofPred_eq, seqHit, dite_eq_right hno]
    refine measure_mono_null hsub (seqHit_zero_null (geometricMeasure α) Nat.succ_injective
      MeasurableSet.of_discrete ?_)
    rw [TauCeti.Probability.geometricMeasure_real_Ici (fun h ↦ by simp [h] at hα0) k]
    exact pow_pos (sub_pos.mpr hα1) k
  have hnull : canonMeasure μ α {z : CanonSpace | ¬ ∃ i : ℕ, 1 ≤ i ∧ k ≤ GCan i z} = 0 := by
    have hpre : {z : CanonSpace | ¬ ∃ i : ℕ, 1 ≤ i ∧ k ≤ GCan i z} =
        univ ×ˢ (univ ×ˢ {g : ℕ → ℕ | ¬ ∃ i : ℕ, 1 ≤ i ∧ k ≤ g i}) := by
      ext ⟨x₀, x₁, g⟩; simp [GCan]
    rw [hpre, canonMeasure, Measure.prod_prod, Measure.prod_prod, hnull2, mul_zero, mul_zero]
  exact ae_iff.mpr (by simpa using hnull)

private theorem lemma1_build_N {P : Measure CanonSpace}
    {f g : ℕ → CanonSpace → ℕ} {Tf Tg : ℕ → CanonSpace → ℕ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hTf : ∀ k z, Tf k z =
      by classical exact if h : ∃ i : ℕ, 1 ≤ i ∧ k ≤ f i z then Nat.find h else 0)
    (hTg : ∀ k z, Tg k z =
      by classical exact if h : ∃ i : ℕ, 1 ≤ i ∧ k ≤ g i z then Nat.find h else 0)
    (h_ev : ∀ᵐ z ∂P, ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, Tf k z < Tg k z)
    (h_reach : ∀ᵐ z ∂P, ∀ k : ℕ, ∃ i : ℕ, 1 ≤ i ∧ k ≤ f i z) :
    ∃ N : CanonSpace → ℕ, Measurable N ∧
      ∀ᵐ z ∂P, ∀ n ≥ N z, (Finset.Ico 1 n).sup (fun i ↦ g i z) ≤
        (Finset.Ico 1 n).sup (fun i ↦ f i z) := by
  have hmTf : ∀ k, Measurable (Tf k) := fun k ↦ measurable_firstHit hf k (hTf k)
  have hmTg : ∀ k, Measurable (Tg k) := fun k ↦ measurable_firstHit hg k (hTg k)
  let K : CanonSpace → ℕ := fun z ↦ by
    classical
    exact if h : ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, Tf k z < Tg k z then Nat.find h else 1
  have hmK : Measurable K := by
    refine measurable_to_countable' fun m ↦ ?_
    have hm_cond : ∀ a : ℕ, MeasurableSet {z | 1 ≤ a ∧ ∀ k ≥ a, Tf k z < Tg k z} := fun a ↦ by
      by_cases ha : 1 ≤ a
      · rw [show {z | 1 ≤ a ∧ ∀ k ≥ a, Tf k z < Tg k z} =
            ⋂ k : ℕ, ⋂ (_ : a ≤ k), {z | Tf k z < Tg k z} from by ext z; simp [ha]]
        exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt (hmTf k) (hmTg k)
      · rw [show {z | 1 ≤ a ∧ ∀ k ≥ a, Tf k z < Tg k z} = ∅ from by ext z; simp [ha]]
        exact MeasurableSet.empty
    have hex_meas : MeasurableSet {z | ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, Tf k z < Tg k z} := by
      rw [show {z | ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, Tf k z < Tg k z} =
          ⋃ a : ℕ, {z | 1 ≤ a ∧ ∀ k ≥ a, Tf k z < Tg k z} from by ext z; simp]
      exact MeasurableSet.iUnion hm_cond
    by_cases hm1 : m = 1
    · subst hm1
      have hpre : K ⁻¹' {1} = {z | 1 ≤ 1 ∧ ∀ k ≥ 1, Tf k z < Tg k z} ∪
          {z | ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, Tf k z < Tg k z}ᶜ := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_ofPred_eq, K]
        by_cases h : ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, Tf k z < Tg k z
        · classical
          rw [dite_eq_left h]
          exact ⟨fun h1 ↦ Or.inl ⟨le_rfl, fun k hk ↦ (Nat.find_spec h).2 k (by omega)⟩,
            fun h' ↦ h'.elim (fun h1 ↦ le_antisymm (Nat.find_min' h h1) (Nat.find_spec h).1)
              (fun hno ↦ (hno h).elim)⟩
        · classical
          rw [dite_eq_right h]; exact ⟨fun _ ↦ Or.inr h, fun _ ↦ rfl⟩
      rw [hpre]; exact (hm_cond 1).union hex_meas.compl
    · have hpre : K ⁻¹' {m} = {z | 1 ≤ m ∧ ∀ k ≥ m, Tf k z < Tg k z} ∩
            ⋂ a < m, {z | 1 ≤ a ∧ ∀ k ≥ a, Tf k z < Tg k z}ᶜ := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff,
          mem_ofPred_eq, K]
        by_cases h : ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, Tf k z < Tg k z
        · classical
          rw [dite_eq_left h]
          refine ⟨fun hm ↦ ⟨⟨hm ▸ (Nat.find_spec h).1, fun k hk ↦ (Nat.find_spec h).2 k (by omega)⟩,
              fun a ha ↦ Nat.find_min h (hm.symm ▸ ha)⟩,
            fun ⟨hm, hmin⟩ ↦ le_antisymm (Nat.find_min' h hm) ?_⟩
          rw [Nat.le_find_iff]; exact hmin
        · classical
          rw [dite_eq_right h]
          exact ⟨fun h1 ↦ (hm1 h1.symm).elim, fun ⟨hm, _⟩ ↦ (h ⟨m, hm⟩).elim⟩
      rw [hpre]
      exact (hm_cond m).inter (MeasurableSet.iInter fun a ↦
        MeasurableSet.iInter fun _ ↦ (hm_cond a).compl)
  let N : CanonSpace → ℕ := fun z ↦ Tf (K z) z + 1
  refine ⟨N, (measurable_comp_nat hmTf hmK).add measurable_const, ?_⟩
  filter_upwards [h_ev, h_reach] with z ⟨K₀, hK₀1, hK₀⟩ hreach_z n hn
  have hK_ex : ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, Tf k z < Tg k z := ⟨K₀, hK₀1, hK₀⟩
  have hK_spec : 1 ≤ K z ∧ ∀ k ≥ K z, Tf k z < Tg k z := by
    classical
    simpa [K, dite_eq_left hK_ex] using Nat.find_spec hK_ex
  have hK_le_sup : K z ≤ (Finset.Ico 1 n).sup (fun i ↦ f i z) :=
    le_sup_of_firstHit_lt (hTf (K z)) (hreach_z (K z)) (by dsimp only [N] at hn; omega)
  by_contra hlt_sup; push Not at hlt_sup
  let k : ℕ := (Finset.Ico 1 n).sup (fun i ↦ f i z) + 1
  have hTg_lt : Tg k z < n := (firstHit_lt_of_le_sup (Nat.succ_pos _) (hTg k) hlt_sup).2
  have hk_le_f : k ≤ (Finset.Ico 1 n).sup (fun i ↦ f i z) :=
    le_sup_of_firstHit_lt (hTf k) (hreach_z k) ((hK_spec.2 k (by omega)).trans hTg_lt)
  omega

private theorem logAvg_B_meas_ae {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c) (α : unitInterval) {P : ℝ → Prop}
    (hP_meas : MeasurableSet {y : ℝ | P y})
    (hP_nhds : {y : ℝ | P y} ∈ 𝓝 ((1 - (α : ℝ)) * Real.exp (gammaConst μ))) :
    let B : ℕ → Set (ℕ → ℝ) := fun K₀ ↦
      {x₀ | (∀ r : ℕ, 0 < survivalFun μ (x₀ r)) ∧
        ∀ k ≥ K₀, gammaConst μ / 2 ≤ logAvg μ k x₀ ∧ P ((1 - (α : ℝ)) * Real.exp (logAvg μ k x₀))}
    (∀ K₀, MeasurableSet (B K₀)) ∧
      (∀ᵐ x₀ ∂(Measure.infinitePi fun _ : ℕ ↦ μ), ∃ K₀ : ℕ, 1 ≤ K₀ ∧ x₀ ∈ B K₀) := by
  have hγ : 0 < gammaConst μ := (gammaConst_pos_iff_not_dirac μ).mpr hnd
  have hlog_meas : ∀ k, Measurable (logAvg μ k) := fun k ↦
    ((Finset.measurable_fun_sum _ fun r _ ↦
      (measurable_survivalFun μ).log.neg.comp (measurable_pi_apply r))).const_mul _
  refine ⟨fun K₀ ↦ ?_, ?_⟩
  · have h1 : MeasurableSet {x₀ : ℕ → ℝ | ∀ r : ℕ, 0 < survivalFun μ (x₀ r)} := by
      rw [show {x₀ : ℕ → ℝ | ∀ r : ℕ, 0 < survivalFun μ (x₀ r)} =
          ⋂ r : ℕ, {x₀ | 0 < survivalFun μ (x₀ r)} from by ext x₀; simp]
      exact MeasurableSet.iInter fun r ↦
        measurableSet_lt measurable_const ((measurable_survivalFun μ).comp (measurable_pi_apply r))
    have h2 : MeasurableSet {x₀ : ℕ → ℝ | ∀ k ≥ K₀, gammaConst μ / 2 ≤ logAvg μ k x₀ ∧
        P ((1 - (α : ℝ)) * Real.exp (logAvg μ k x₀))} := by
      rw [show {x₀ : ℕ → ℝ | ∀ k ≥ K₀, gammaConst μ / 2 ≤ logAvg μ k x₀ ∧
          P ((1 - (α : ℝ)) * Real.exp (logAvg μ k x₀))} =
          ⋂ k : ℕ, ⋂ (_ : K₀ ≤ k), ({x₀ | gammaConst μ / 2 ≤ logAvg μ k x₀} ∩
            {x₀ | P ((1 - (α : ℝ)) * Real.exp (logAvg μ k x₀))}) from by ext x₀; simp]
      exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_le measurable_const (hlog_meas k)).inter
          (hP_meas.preimage (measurable_const.mul (hlog_meas k).exp))
    exact h1.inter h2
  · filter_upwards [ae_logAvg_tendsto μ] with x₀ ⟨hx0, htend⟩
    have hcont : Tendsto (fun k : ℕ ↦ (1 - (α : ℝ)) * Real.exp (logAvg μ k x₀))
        atTop (𝓝 ((1 - (α : ℝ)) * Real.exp (gammaConst μ))) :=
      tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp htend)
    obtain ⟨K₀, hK₀⟩ := ((htend.eventually (Ici_mem_nhds (half_lt_self hγ))).and
      ((hcont.eventually hP_nhds).and (eventually_ge_atTop 1))).exists_forall_of_atTop
    exact ⟨K₀, (hK₀ K₀ le_rfl).2.2, hx0, fun k hk ↦ ⟨(hK₀ k hk).1, (hK₀ k hk).2.1⟩⟩

private theorem lemma1_pullback {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (hiidX : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P) (hX : ∀ i j, HasLaw (X i j) μ P)
    (α : unitInterval) {G : ℕ → Ω → ℕ} (hiidG : iIndepFun G P)
    (hG : ∀ i, HasLaw (G i) (geometricMeasure α) P)
    (hindepXG : IndepFun (fun ω (p : ℕ × ℕ) ↦ X p.1 p.2 ω) (fun ω (i : ℕ) ↦ G i ω) P)
    {R : ℕ → ℕ → Prop} {N_can : CanonSpace → ℕ} (hmN_can : Measurable N_can)
    (hN_can : ∀ᵐ z ∂canonMeasure μ α, ∀ n ≥ N_can z,
      R ((Finset.Ico 1 n).sup (fun i ↦ GCan i z))
        ((Finset.Ico 1 n).sup (fun i ↦ domRunLength XCan i z))) :
    ∃ N : Ω → ℕ, Measurable N ∧
      ∀ᵐ ω ∂P, ∀ n ≥ N ω, R (maxGeom G n ω) (maxDomRunLength X n ω) := by
  let Φ : Ω → CanonSpace := fun ω ↦
    (fun r ↦ X 0 r ω, (fun p ↦ X (p.1 + 1) p.2 ω, fun i ↦ G i ω))
  have hΦ := hasLaw_canon_of_iid hiidX hX α hiidG hG hindepXG
  let Φ_mk : Ω → CanonSpace := hΦ.aemeasurable.mk Φ
  have hΦ_ae : Φ =ᵐ[P] Φ_mk := hΦ.aemeasurable.ae_eq_mk
  have hΦ_mp : MeasurePreserving Φ_mk P (canonMeasure μ α) :=
    ⟨hΦ.aemeasurable.measurable_mk, by rw [Measure.map_congr hΦ_ae.symm, hΦ.map_eq]⟩
  refine ⟨N_can ∘ Φ_mk, hmN_can.comp hΦ.aemeasurable.measurable_mk, ?_⟩
  filter_upwards [hΦ_ae, hΦ_mp.quasiMeasurePreserving.ae hN_can] with ω hω_eq hω_can n hn
  have hsup := hω_can n hn
  rw [← hω_eq] at hsup
  have hXeq : ∀ i r, XCan i r (Φ ω) = X i r ω := fun i r ↦ by cases i <;> simp [XCan, Φ]
  have hdom_eq : (Finset.Ico 1 n).sup (fun i ↦ domRunLength XCan i (Φ ω)) =
      maxDomRunLength X n ω := by
    rw [maxDomRunLength_apply]
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    simp only [domRunLength_def]
    exact dite_find_congr fun r ↦ by rw [hXeq, hXeq]
  have hgeom_eq : (Finset.Ico 1 n).sup (fun i ↦ GCan i (Φ ω)) = maxGeom G n ω := by
    rw [maxGeom_apply]; rfl
  rwa [hgeom_eq, hdom_eq] at hsup

/-- Lemma 1 (lower coupling): when `1 - α < exp (-gammaConst μ)`, almost surely `maxGeom G n ω`
is eventually bounded above by `maxDomRunLength X n ω`, starting from a measurable threshold. -/
theorem exists_ae_maxGeom_le_maxDomRunLength {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c) {X : ℕ → ℕ → Ω → ℝ}
    (hiidX : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P) (hX : ∀ i j, HasLaw (X i j) μ P)
    {α : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {G : ℕ → Ω → ℕ}
    (hiidG : iIndepFun G P) (hG : ∀ i, HasLaw (G i) (geometricMeasure α) P)
    (hindepXG : IndepFun (fun ω (p : ℕ × ℕ) ↦ X p.1 p.2 ω) (fun ω (i : ℕ) ↦ G i ω) P)
    (hgap : 1 - (α : ℝ) < Real.exp (-gammaConst μ)) :
    ∃ N : Ω → ℕ, Measurable N ∧
      ∀ᵐ ω ∂P, ∀ n ≥ N ω, maxGeom G n ω ≤ maxDomRunLength X n ω := by
  have hγ : 0 < gammaConst μ := (gammaConst_pos_iff_not_dirac μ).mpr hnd
  let c₀ : ℝ := (1 - (α : ℝ)) * Real.exp (gammaConst μ)
  have hc₀_pos : 0 < c₀ := mul_pos (sub_pos.mpr hα1) (Real.exp_pos _)
  have hc₀_lt : c₀ < 1 := by
    calc c₀ < Real.exp (-gammaConst μ) * Real.exp (gammaConst μ) :=
          mul_lt_mul_of_pos_right hgap (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  let ζ : ℝ := (c₀ + 1) / 2
  obtain ⟨hB_meas, hB_ae⟩ := logAvg_B_meas_ae hnd α (P := fun y ↦ y ≤ ζ)
    measurableSet_Iic (Iic_mem_nhds (show c₀ < ζ by dsimp only [ζ]; linarith))
  have h_ev : ∀ᵐ z ∂canonMeasure μ α,
      ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, firstDomExceed XCan k z < firstGeomExceed GCan k z := by
    have hraw := canon_ae_not_eventually_of_slice_bound μ α hB_meas hB_ae
      (ev := fun k z ↦ firstGeomExceed GCan k z ≤ firstDomExceed XCan k z)
      (fun k ↦ measurableSet_le (measurable_firstGeomExceed measurable_GCan k)
        (measurable_firstDomExceed measurable_XCan k))
      (show (0 : ℝ) ≤ ζ by dsimp only [ζ]; linarith)
      (show ζ < 1 by dsimp only [ζ]; linarith)
      (fun K₀ hK₀ k hk x₀ hx0 ↦ by
        have hpre : Prod.mk x₀ ⁻¹' {z : CanonSpace |
              firstGeomExceed GCan k z ≤ firstDomExceed XCan k z} =
            {p : (ℕ × ℕ → ℝ) × (ℕ → ℕ) |
              firstGeomExceed (fun i ω ↦ ω i) k p.2 ≤ firstDomExceed (XSlice x₀) k p.1} := by
          ext ⟨x₁, g⟩
          simp only [mem_preimage, mem_ofPred_eq, firstDomExceed_XCan_slice]
          rfl
        rw [hpre]
        refine (prod_slice_bounds μ α hα0 hα1 hx0.1
          (rowSurv_tendsto_zero_of_ge hγ hx0.1 (fun m hm ↦ (hx0.2 m hm).1)) k).1.trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [rowSurv_eq_exp_logAvg hx0.1 k, div_eq_mul_inv, ← Real.exp_neg, neg_neg,
          Real.exp_nat_mul, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (sub_pos.mpr hα1).le (Real.exp_pos _).le)
          (hx0.2 k hk).2 k)
    filter_upwards [hraw] with z ⟨K, hK1, hK⟩
    exact ⟨K, hK1, fun k hk ↦ not_le.mp (hK k hk)⟩
  obtain ⟨N_can, hmN_can, hN_can⟩ := lemma1_build_N
    (measurable_domRunLength measurable_XCan) measurable_GCan
    (fun k z ↦ firstDomExceed_def XCan k z) (fun k z ↦ firstGeomExceed_def GCan k z)
    h_ev (canon_ae_reach_dom μ hnd α)
  exact lemma1_pullback hiidX hX α hiidG hG hindepXG (R := fun g d ↦ g ≤ d) hmN_can hN_can

/-- Lemma 1 (upper coupling): when `exp (-gammaConst μ) < 1 - α`, almost surely
`maxDomRunLength X n ω` is eventually bounded above by `maxGeom G n ω`, starting from a
measurable threshold. -/
theorem exists_ae_maxDomRunLength_le_maxGeom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c) {X : ℕ → ℕ → Ω → ℝ}
    (hiidX : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P) (hX : ∀ i j, HasLaw (X i j) μ P)
    {α : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {G : ℕ → Ω → ℕ}
    (hiidG : iIndepFun G P) (hG : ∀ i, HasLaw (G i) (geometricMeasure α) P)
    (hindepXG : IndepFun (fun ω (p : ℕ × ℕ) ↦ X p.1 p.2 ω) (fun ω (i : ℕ) ↦ G i ω) P)
    (hgap : Real.exp (-gammaConst μ) < 1 - (α : ℝ)) :
    ∃ N : Ω → ℕ, Measurable N ∧
      ∀ᵐ ω ∂P, ∀ n ≥ N ω, maxDomRunLength X n ω ≤ maxGeom G n ω := by
  have hγ : 0 < gammaConst μ := (gammaConst_pos_iff_not_dirac μ).mpr hnd
  let c₀ : ℝ := (1 - (α : ℝ)) * Real.exp (gammaConst μ)
  have hc₀_gt : 1 < c₀ := by
    calc 1 = Real.exp (-gammaConst μ) * Real.exp (gammaConst μ) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ < c₀ := mul_lt_mul_of_pos_right hgap (Real.exp_pos _)
  let ζ : ℝ := (1 + c₀) / 2
  have hζ1 : 1 < ζ := by dsimp only [ζ]; linarith
  obtain ⟨hB_meas, hB_ae⟩ := logAvg_B_meas_ae hnd α (P := fun y ↦ ζ ≤ y)
    measurableSet_Ici (Ici_mem_nhds (show ζ < c₀ by dsimp only [ζ]; linarith))
  have h_ev : ∀ᵐ z ∂canonMeasure μ α,
      ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, firstGeomExceed GCan k z < firstDomExceed XCan k z := by
    have hraw := canon_ae_not_eventually_of_slice_bound μ α hB_meas hB_ae
      (ev := fun k z ↦ firstDomExceed XCan k z ≤ firstGeomExceed GCan k z)
      (fun k ↦ measurableSet_le (measurable_firstDomExceed measurable_XCan k)
        (measurable_firstGeomExceed measurable_GCan k))
      (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hζ1)
      (fun K₀ hK₀ k hk x₀ hx0 ↦ by
        have hpre : Prod.mk x₀ ⁻¹' {z : CanonSpace |
              firstDomExceed XCan k z ≤ firstGeomExceed GCan k z} =
            {p : (ℕ × ℕ → ℝ) × (ℕ → ℕ) |
              firstDomExceed (XSlice x₀) k p.1 ≤ firstGeomExceed (fun i ω ↦ ω i) k p.2} := by
          ext ⟨x₁, g⟩
          simp only [mem_preimage, mem_ofPred_eq, firstDomExceed_XCan_slice]
          rfl
        rw [hpre]
        refine (prod_slice_bounds μ α hα0 hα1 hx0.1
          (rowSurv_tendsto_zero_of_ge hγ hx0.1 (fun m hm ↦ (hx0.2 m hm).1)) k).2.trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hdiv : rowSurv μ x₀ k / (1 - (α : ℝ)) ^ k =
            (((1 - (α : ℝ)) * Real.exp (logAvg μ k x₀))⁻¹) ^ k := by
          rw [rowSurv_eq_exp_logAvg hx0.1 k, div_eq_mul_inv, Real.exp_neg, ← mul_inv]
          simp only [inv_pow, mul_pow, ← Real.exp_nat_mul]
          ring
        rw [hdiv]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg (sub_pos.mpr hα1).le
          (Real.exp_pos _).le)) (inv_anti₀ (by linarith) (hx0.2 k hk).2) k)
    filter_upwards [hraw] with z ⟨K, hK1, hK⟩
    exact ⟨K, hK1, fun k hk ↦ not_le.mp (hK k hk)⟩
  obtain ⟨N_can, hmN_can, hN_can⟩ := lemma1_build_N
    measurable_GCan (measurable_domRunLength measurable_XCan)
    (fun k z ↦ firstGeomExceed_def GCan k z) (fun k z ↦ firstDomExceed_def XCan k z)
    h_ev (canon_ae_reach_geom μ α hα0 hα1)
  exact lemma1_pullback hiidX hX α hiidG hG hindepXG (R := fun g d ↦ d ≤ g) hmN_can hN_can

end CouplingLemma

end Papers.arxiv_2112_15534
