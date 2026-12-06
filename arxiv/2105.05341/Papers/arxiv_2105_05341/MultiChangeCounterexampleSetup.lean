module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05341.MultiChangeConsistency
public import TauCeti.Probability.Distributions.Bernoulli.Basic

import PaperLib.Probability.Independence.CesaroStrongLaw.TriangularArray
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample Setup for the Literal Statement of Theorem 2

Defines the 3-channel, 2-change-point product-Bernoulli model, empirical concentration bad event,
ordered-cut list minimizer, and supporting bounds for `MultiChangeCounterexample.lean` in Wang and
Hsieh (2021), *An Encoding Approach for Stable Change Point Detection* (`arXiv:2105.05341v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05341.CeOmega`, `Papers.arxiv_2105_05341.ceP`,
  `Papers.arxiv_2105_05341.ceC`, `Papers.arxiv_2105_05341.ceτStar`,
  `Papers.arxiv_2105_05341.ceτStar_def`, `Papers.arxiv_2105_05341.ceτHatSeq`,
  `Papers.arxiv_2105_05341.ceτHatSeq_def`, `Papers.arxiv_2105_05341.ceE`,
  `Papers.arxiv_2105_05341.ceRowMeasure`: 3-channel, 2-change-point counterexample model.
- `Papers.arxiv_2105_05341.ceArgminCutList`, `Papers.arxiv_2105_05341.ceBadEmp`,
  `Papers.arxiv_2105_05341.ceBadEmp_tendsto_zero`: measurable minimizer and vanishing bad event.

## Formalization notes

See `Papers/arxiv_2105_05341/README.md` (`## Formalization Notes`) for the Case-1 note on
Theorem 2 and `MultiChangeConsistency.lean` for the repaired theorem
`multi_change_point_consistency`.
-/

public section

open Filter Finset Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped BigOperators Topology unitInterval

namespace Papers.arxiv_2105_05341

/-- Sample space of independent horizon-indexed 3-channel binary arrays. -/
@[nolint defsWithUnderscore] abbrev CeOmega : Type := Π N : ℕ, Fin 3 → Fin N → ℕ

/-- Segmentwise Bernoulli mean matrix (`3` channels by `3` segments, summing to `1` per column). -/
@[nolint defsWithUnderscore, expose] noncomputable def ceP : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 4, 3 / 8, 5 / 16], ![1 / 4, 3 / 8, 5 / 16], ![1 / 2, 1 / 4, 3 / 8]]

/-- Definitional unfolding of `ceP`. -/
theorem ceP_def :
    ceP = ![![1 / 4, 3 / 8, 5 / 16], ![1 / 4, 3 / 8, 5 / 16], ![1 / 2, 1 / 4, 3 / 8]] := rfl

/-- Channel subsets detecting change points `0` and `1`: `{0, 1}` and `{2}`. -/
@[nolint defsWithUnderscore, expose] def ceC : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]

/-- Definitional unfolding of `ceC`. -/
theorem ceC_def : ceC = ![{0, 1}, {2}] := rfl

/-- True boundary and change-point locations `[0, N / 3, 2 * N / 3, N]`. -/
@[nolint defsWithUnderscore, expose] def ceτStar (N : ℕ) : Fin 4 → ℕ := ![0, N / 3, 2 * N / 3, N]

/-- Definitional unfolding of `ceτStar`. -/
theorem ceτStar_def (N : ℕ) : ceτStar N = ![0, N / 3, 2 * N / 3, N] := rfl

/-- Per-channel detected change points with a `Nat.sqrt N` perturbation on channel `1`. -/
@[nolint defsWithUnderscore, expose] def ceτHatSeq (N : ℕ) (j : Fin 3) (i : Fin 2) : ℕ :=
  match j.1, i.1 with | 0, 0 => N / 3 | 1, 0 => N / 3 + Nat.sqrt N | 2, 1 => 2 * N / 3 | _, _ => 0

/-- Definitional unfolding of `ceτHatSeq`. -/
theorem ceτHatSeq_def (N : ℕ) (j : Fin 3) (i : Fin 2) : ceτHatSeq N j i =
    match j.1, i.1 with
    | 0, 0 => N / 3 | 1, 0 => N / 3 + Nat.sqrt N | 2, 1 => 2 * N / 3 | _, _ => 0 := rfl

/-- Binary indicator observation `E_t^{(j)}` extracted from `ω : CeOmega`. -/
@[nolint defsWithUnderscore, expose] def ceE (N : ℕ) (j : Fin 3) (t : ℕ) (ω : CeOmega) : ℕ :=
  if h : 1 ≤ t ∧ t ≤ N then (if ω N j ⟨t - 1, by omega⟩ = 1 then 1 else 0) else 0

/-- Definitional unfolding of `ceE`. -/
theorem ceE_def (N : ℕ) (j : Fin 3) (t : ℕ) (ω : CeOmega) : ceE N j t ω =
    if h : 1 ≤ t ∧ t ≤ N then (if ω N j ⟨t - 1, by omega⟩ = 1 then 1 else 0) else 0 := rfl

/-- True piecewise-constant Bernoulli mean for channel `j` at 1-based time `s`. -/
@[nolint defsWithUnderscore, expose] noncomputable def cepTrue (N : ℕ) (j : Fin 3) (s : ℕ) : ℝ :=
  if s ≤ N / 3 then ceP j 0 else if s ≤ 2 * N / 3 then ceP j 1 else ceP j 2

/-- Definitional unfolding of `cepTrue`. -/
theorem cepTrue_def (N : ℕ) (j : Fin 3) (s : ℕ) :
    cepTrue N j s = if s ≤ N / 3 then ceP j 0 else if s ≤ 2 * N / 3 then ceP j 1 else ceP j 2 :=
  rfl

/-- Unit-interval Bernoulli success parameter for horizon `N`, channel `j`, and index `t`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def ceBernoulliParam (N : ℕ) (j : Fin 3) (t : Fin N) : unitInterval :=
  let q0 : Fin 3 → unitInterval := ![⟨1 / 4, by norm_num, by norm_num⟩,
    ⟨1 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩]
  let q1 : Fin 3 → unitInterval := ![⟨3 / 8, by norm_num, by norm_num⟩,
    ⟨3 / 8, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩]
  let q2 : Fin 3 → unitInterval := ![⟨5 / 16, by norm_num, by norm_num⟩,
    ⟨5 / 16, by norm_num, by norm_num⟩, ⟨3 / 8, by norm_num, by norm_num⟩]
  if t.1 + 1 ≤ N / 3 then q0 j else if t.1 + 1 ≤ 2 * N / 3 then q1 j else q2 j

/-- Definitional unfolding of `ceBernoulliParam`. -/
theorem ceBernoulliParam_def (N : ℕ) (j : Fin 3) (t : Fin N) :
    ceBernoulliParam N j t =
      let q0 : Fin 3 → unitInterval := ![⟨1 / 4, by norm_num, by norm_num⟩,
        ⟨1 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩]
      let q1 : Fin 3 → unitInterval := ![⟨3 / 8, by norm_num, by norm_num⟩,
        ⟨3 / 8, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩]
      let q2 : Fin 3 → unitInterval := ![⟨5 / 16, by norm_num, by norm_num⟩,
        ⟨5 / 16, by norm_num, by norm_num⟩, ⟨3 / 8, by norm_num, by norm_num⟩]
      if t.1 + 1 ≤ N / 3 then q0 j else if t.1 + 1 ≤ 2 * N / 3 then q1 j else q2 j := rfl

/-- Finite-horizon product-Bernoulli probability measure on row `N`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def ceRowMeasure (N : ℕ) : Measure (Fin 3 → Fin N → ℕ) :=
  Measure.pi fun j : Fin 3 ↦ Measure.pi fun t : Fin N ↦ Ber((1 : ℕ), 0, ceBernoulliParam N j t)

/-- Definitional unfolding of `ceRowMeasure`. -/
theorem ceRowMeasure_def (N : ℕ) : ceRowMeasure N =
    Measure.pi fun j : Fin 3 ↦ Measure.pi fun t : Fin N ↦ Ber((1 : ℕ), 0, ceBernoulliParam N j t) :=
  rfl

/-- Each finite-horizon row measure `ceRowMeasure N` is a probability measure. -/
lemma isProbabilityMeasure_ceRowMeasure (N : ℕ) : IsProbabilityMeasure (ceRowMeasure N) := by
  dsimp only [ceRowMeasure]; infer_instance

/-- Convergence `(c * N / 3) / N → c / 3` as `N → ∞`. -/
lemma tendsto_mul_nat_div_three_ce (c : ℕ) :
    Tendsto (fun N : ℕ ↦ ((c * N / 3 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 ((c : ℝ) / 3)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε; refine ⟨M + 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hdiv : (c : ℝ) * (N : ℝ) = 3 * ((c * N / 3 : ℕ) : ℝ) + (((c * N) % 3 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (c * N) 3).symm
  have hmod : (((c * N) % 3 : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt (c * N) (by decide))
  have hdiff : |((c * N / 3 : ℕ) : ℝ) / (N : ℝ) - (c : ℝ) / 3| =
      (((c * N) % 3 : ℕ) : ℝ) / (3 * (N : ℝ)) := by
    rw [show ((c * N / 3 : ℕ) : ℝ) / (N : ℝ) - (c : ℝ) / 3 =
        -((((c * N) % 3 : ℕ) : ℝ) / (3 * (N : ℝ))) by field_simp; linarith,
      abs_neg, abs_of_nonneg (by positivity)]
  rw [Real.dist_eq, hdiff]
  have h1 : (((c * N) % 3 : ℕ) : ℝ) / (3 * (N : ℝ)) < 1 / (N : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hN_pos]; nlinarith
  have h2 : (1 : ℝ) / (N : ℝ) ≤ 1 / ((M : ℝ) + 1) := by gcongr; exact_mod_cast hN
  linarith

/-- Convergence `(N / 3 + Nat.sqrt N) / N → 1 / 3` as `N → ∞`. -/
lemma tendsto_nat_div_three_add_sqrt :
    Tendsto (fun N : ℕ ↦ ((N / 3 + Nat.sqrt N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 3)) := by
  have h2 : Tendsto (fun N : ℕ ↦ (Nat.sqrt N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε; refine ⟨(M + 1) ^ 2, fun N hN ↦ ?_⟩
    have hM_le_s : M + 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hN)
    have hs_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := by exact_mod_cast (by omega : 0 < Nat.sqrt N)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by nlinarith : 0 < N)
    have hsq_le : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.sqrt_le N
    have hle1 : (Nat.sqrt N : ℝ) / (N : ℝ) ≤ 1 / (Nat.sqrt N : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hs_pos]; nlinarith
    have hle2 : (1 : ℝ) / (Nat.sqrt N : ℝ) ≤ 1 / ((M : ℝ) + 1) := by gcongr; exact_mod_cast hM_le_s
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; linarith
  have hsum := (tendsto_mul_nat_div_three_ce 1).add h2
  simp only [Nat.cast_one, add_zero, one_mul] at hsum
  refine hsum.congr' ((eventually_ge_atTop 1).mono fun N _ ↦ ?_)
  dsimp only; rw [Nat.cast_add, add_div]

/-- Finite list enumerating all ordered `2`-cut tuples in `(0, N)`. -/
@[nolint defsWithUnderscore] def ceOrderedCutsList (N : ℕ) : List (Fin 2 → ℕ) :=
  (((List.range N).flatMap fun a ↦ (List.range N).map fun b ↦ (a, b)).filter
    fun ab ↦ 0 < ab.1 ∧ ab.1 < ab.2).map fun ab ↦ ![ab.1, ab.2]

/-- Every ordered `2`-cut tuple in `(0, N)` belongs to `ceOrderedCutsList N`. -/
lemma mem_ceOrderedCutsList {N : ℕ} {τ : Fin 2 → ℕ}
    (hτ : IsOrderedCuts N 2 τ) : τ ∈ ceOrderedCutsList N := by
  have heq : (![τ 0, τ 1] : Fin 2 → ℕ) = τ := by ext i; fin_cases i <;> rfl
  rw [← heq]
  simp only [ceOrderedCutsList, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range,
    decide_eq_true_eq]
  exact ⟨(τ 0, τ 1), ⟨⟨τ 0, (hτ.2 0).2, τ 1, (hτ.2 1).2, rfl⟩,
    (hτ.2 0).1, hτ.1 (by decide : (0 : Fin 2) < 1)⟩, rfl⟩

/-- Every element of `ceOrderedCutsList N` satisfies `IsOrderedCuts N 2`. -/
lemma isOrderedCuts_of_mem_ceOrderedCutsList {N : ℕ} {τ : Fin 2 → ℕ}
    (hmem : τ ∈ ceOrderedCutsList N) : IsOrderedCuts N 2 τ := by
  simp only [ceOrderedCutsList, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range,
    decide_eq_true_eq] at hmem
  rcases hmem with ⟨⟨a, b⟩, ⟨⟨_, ha', _, hb', hab_eq⟩, ha0, hab⟩, rfl⟩
  cases hab_eq
  exact ⟨fun i₁ i₂ hij ↦ by fin_cases i₁ <;> fin_cases i₂ <;> simp_all,
    fun i ↦ by fin_cases i <;> simp <;> omega⟩

private noncomputable def ceArgminAux {α : Type*} (f : α → ℝ) (best : α) : List α → α
  | [] => best
  | x :: xs => if f x < f best then ceArgminAux f x xs else ceArgminAux f best xs

/-- Deterministic minimizer of `f` over `ceOrderedCutsList N`. -/
@[nolint defsWithUnderscore]
noncomputable def ceArgminCutList (f : (Fin 2 → ℕ) → ℝ) (N : ℕ) : Fin 2 → ℕ :=
  match ceOrderedCutsList N with
  | [] => ![1, 2]
  | x :: xs => ceArgminAux f x xs

private lemma ceArgminAux_mem {α : Type*} (f : α → ℝ) (best : α) (l : List α) :
    ceArgminAux f best l ∈ best :: l := by
  induction l generalizing best with
  | nil => simp [ceArgminAux]
  | cons x xs ih =>
      dsimp only [ceArgminAux]; split_ifs
      · exact List.mem_cons_of_mem best (ih x)
      · rcases List.mem_cons.mp (ih best) with h | hxs
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem best (List.mem_cons_of_mem x hxs)

private lemma ceArgminAux_le {α : Type*} (f : α → ℝ) (best : α) (l : List α) {y : α}
    (hy : y ∈ best :: l) : f (ceArgminAux f best l) ≤ f y := by
  induction l generalizing best y with
  | nil => simp only [List.mem_singleton] at hy; subst hy; exact le_rfl
  | cons x xs ih =>
      dsimp only [ceArgminAux]; split_ifs with hlt
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact (ih x List.mem_cons_self).trans hlt.le
        · exact ih x hy'
      · push Not at hlt
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ih y List.mem_cons_self
        · rcases List.mem_cons.mp hy' with rfl | hxs
          · exact (ih best List.mem_cons_self).trans hlt
          · exact ih best (List.mem_cons_of_mem best hxs)

/-- When `3 ≤ N`, `ceArgminCutList f N` is an ordered `2`-cut tuple in `(0, N)`. -/
lemma ceArgminCutList_isOrderedCuts (f : (Fin 2 → ℕ) → ℝ) {N : ℕ} (hN : 3 ≤ N) :
    IsOrderedCuts N 2 (ceArgminCutList f N) := by
  have h12 : IsOrderedCuts N 2 ![1, 2] :=
    ⟨fun i₁ i₂ hij ↦ by fin_cases i₁ <;> fin_cases i₂ <;> simp_all,
      fun i ↦ by fin_cases i <;> simp <;> omega⟩
  have hne : ceOrderedCutsList N ≠ [] := List.ne_nil_of_mem (mem_ceOrderedCutsList h12)
  dsimp only [ceArgminCutList]
  cases hlist : ceOrderedCutsList N with
  | nil => exact absurd hlist hne
  | cons x xs =>
      apply isOrderedCuts_of_mem_ceOrderedCutsList; rw [hlist]; exact ceArgminAux_mem f x xs

/-- `ceArgminCutList f N` attains the minimum of `f` over all ordered `2`-cut tuples. -/
lemma ceArgminCutList_min (f : (Fin 2 → ℕ) → ℝ) {N : ℕ}
    {τ : Fin 2 → ℕ} (hτ : IsOrderedCuts N 2 τ) : f (ceArgminCutList f N) ≤ f τ := by
  have hmem := mem_ceOrderedCutsList hτ
  dsimp only [ceArgminCutList]
  cases hlist : ceOrderedCutsList N with
  | nil => rw [hlist] at hmem; simp at hmem
  | cons x xs => rw [hlist] at hmem; exact ceArgminAux_le f x xs hmem

private lemma measurable_ceArgminAux {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (f : Ω → α → ℝ) (hf : ∀ a, Measurable (fun ω ↦ f ω a)) (best : α) (l : List α) :
    Measurable (fun ω ↦ ceArgminAux (f ω) best l) := by
  induction l generalizing best with
  | nil => simp [ceArgminAux, measurable_const]
  | cons x xs ih =>
      dsimp only [ceArgminAux]
      exact Measurable.ite (measurableSet_lt (hf x) (hf best)) (ih x) (ih best)

/-- Measurability of `ω ↦ ceArgminCutList (f ω) N` when each `ω ↦ f ω τ` is measurable. -/
lemma measurable_ceArgminCutList {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → (Fin 2 → ℕ) → ℝ) (hf : ∀ τ, Measurable (fun ω ↦ f ω τ)) (N : ℕ) :
    Measurable (fun ω ↦ ceArgminCutList (f ω) N) := by
  dsimp only [ceArgminCutList]
  cases ceOrderedCutsList N with
  | nil => exact measurable_const
  | cons x xs => exact measurable_ceArgminAux f hf x xs

/-- Measurability of `multiCutVariance` in `ω` for measurable binary indicators `E j t`. -/
lemma measurable_ceMultiCutVariance {Ω : Type*} [MeasurableSpace Ω] {V k : ℕ}
    (E : Fin V → ℕ → Ω → ℕ) (hE : ∀ j t, Measurable (E j t))
    (C : Fin k → Finset (Fin V)) (τHatSeq : Fin V → Fin k → ℕ) (N : ℕ) (τ : Fin k → ℕ) :
    Measurable (fun ω ↦ multiCutVariance (fun j t ↦ E j t ω) C τHatSeq N τ) := by
  simp only [multiCutVariance_def, withinGroupVariance_def]
  have hcoord : ∀ t j, Measurable (fun ω ↦
      reconstructedParamVec (fun j t ↦ E j t ω) (seqDetectedCuts C τHatSeq) N t j) := fun t j ↦ by
    simp only [reconstructedParamVec_apply, piecewiseSegmentMean_def]
    cases (segmentIntervals N (seqDetectedCuts C τHatSeq j)).find? fun ab ↦ ab.1 < t ∧ t ≤ ab.2 with
    | none => exact measurable_const
    | some ab =>
        simp only [segmentEmpiricalMean_def]
        exact (Finset.measurable_sum _ fun s _ ↦
          Measurable.ite ((hE j s) (measurableSet_singleton 1))
            measurable_const measurable_const).div_const _
  have hmean : ∀ a b j, Measurable (fun ω ↦
      segmentMeanVec (reconstructedParamVec (fun j t ↦ E j t ω)
        (seqDetectedCuts C τHatSeq) N) a b j) := fun a b j ↦ by
    simp_rw [segmentMeanVec_apply]
    exact (Finset.measurable_sum _ fun t _ ↦ hcoord t j).const_mul _
  have hnorm : ∀ a b t, Measurable (fun ω ↦
      ‖reconstructedParamVec (fun j t ↦ E j t ω) (seqDetectedCuts C τHatSeq) N t -
        segmentMeanVec (reconstructedParamVec (fun j t ↦ E j t ω)
          (seqDetectedCuts C τHatSeq) N) a b‖ ^ 2) := fun a b t ↦ by
    simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
    exact Finset.measurable_sum _ fun j _ ↦ ((hcoord t j).sub (hmean a b j)).pow_const 2
  have hlist : ∀ l : List (ℕ × ℕ), Measurable (fun ω ↦ (l.map fun ab ↦
      (∑ t ∈ Finset.Ioc ab.1 ab.2, ‖reconstructedParamVec (fun j t ↦ E j t ω)
        (seqDetectedCuts C τHatSeq) N t - segmentMeanVec (reconstructedParamVec (fun j t ↦ E j t ω)
        (seqDetectedCuts C τHatSeq) N) ab.1 ab.2‖ ^ 2) / ((ab.2 - ab.1 : ℕ) : ℝ)).sum) := by
    intro l; induction l with
    | nil => simp [measurable_const]
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact ((Finset.measurable_sum _ fun t _ ↦ hnorm x.1 x.2 t).div_const _).add ih
  exact hlist _

private lemma ce_sum_Ioc_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b : ℕ}
    (hab : a ≤ b) :
    (∑ t ∈ Finset.Ioc a b, f t) = ∑ i ∈ Finset.range (b - a), f (a + i + 1) := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; simp
  | succ b ih =>
      by_cases hab' : a ≤ b
      · rw [Finset.sum_Ioc_succ_top hab', ih hab', show b + 1 - a = (b - a) + 1 by omega,
          Finset.sum_range_succ, show a + (b - a) + 1 = b + 1 by omega]
      · have ha : a = b + 1 := by omega
        subst ha; simp

/-- Coordinate-projected squared deviation from the segment mean equals `(r t j - μ_j) ^ 2`. -/
lemma ce_single_sq_dev_eq (r : ℕ → EuclideanSpace ℝ (Fin 3)) (a b t : ℕ) (j : Fin 3) :
    ‖EuclideanSpace.single j (r t j) -
        segmentMeanVec (fun s ↦ EuclideanSpace.single j (r s j)) a b‖ ^ 2 =
      (r t j - segmentMeanVec r a b j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single j]
  · simp [PiLp.sub_apply, EuclideanSpace.single]
  · intro k _ hkj; simp [PiLp.sub_apply, EuclideanSpace.single, hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Empirical mean minimizes sum of squared deviations over a `Finset ℕ`. -/
lemma ce_sum_sq_sub_mean_le (s : Finset ℕ) (f : ℕ → ℝ) (p : ℝ) :
    let μ := ((s.card : ℕ) : ℝ)⁻¹ * ∑ t ∈ s, f t
    ∑ t ∈ s, (f t - μ) ^ 2 ≤ ∑ t ∈ s, (f t - p) ^ 2 := by
  intro μ
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]; simp
  · have hcard : ((s.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
    have hsum : ∑ t ∈ s, (f t - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel_left₀ hcard, sub_self]
    have hid : ∑ t ∈ s, (f t - p) ^ 2 =
        ∑ t ∈ s, (f t - μ) ^ 2 + ((s.card : ℕ) : ℝ) * (μ - p) ^ 2 := by
      have h1 : ∀ t ∈ s, (f t - p) ^ 2 =
          (f t - μ) ^ 2 + 2 * (μ - p) * (f t - μ) + (μ - p) ^ 2 := fun t _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    linarith [mul_nonneg (Nat.cast_nonneg s.card) (sq_nonneg (μ - p))]

/-- Normalized coordinate variance vanishes on intervals where `r t j` is constant. -/
lemma ce_coordSegVar_eq_zero_of_const (r : ℕ → EuclideanSpace ℝ (Fin 3))
    {a b : ℕ} (hab : a < b) (j : Fin 3) (c : ℝ) (hc : ∀ t ∈ Finset.Ioc a b, r t j = c) :
    (∑ t ∈ Finset.Ioc a b, ‖EuclideanSpace.single j (r t j) -
      segmentMeanVec (fun u ↦ EuclideanSpace.single j (r u j)) a b‖ ^ 2) /
      ((b - a : ℕ) : ℝ) = 0 := by
  have hc' : ∀ t ∈ Finset.Ioc a b,
      EuclideanSpace.single j (r t j) = EuclideanSpace.single j c := fun t ht ↦ by rw [hc t ht]
  have hm : segmentMeanVec (fun u ↦ EuclideanSpace.single j (r u j)) a b =
      EuclideanSpace.single j c := by
    rw [segmentMeanVec_def, Finset.sum_congr rfl hc', Finset.sum_const, Nat.card_Ioc,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]
  rw [Finset.sum_eq_zero fun t ht ↦ by rw [hc' t ht, hm, sub_self, norm_zero, sq, mul_zero],
    zero_div]

/-- Concentration slack `N ^ (-3 / 8)` used in the counterexample empirical event. -/
@[nolint defsWithUnderscore, expose]
noncomputable def ceDelta (N : ℕ) : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 8)

/-- Definitional unfolding of `ceDelta`. -/
theorem ceDelta_def (N : ℕ) : ceDelta N = (N : ℝ) ^ (-(3 : ℝ) / 8) := rfl

/-- Long intervals `(a, b] ⊆ (0, N]` of length at least `N / 12`. -/
@[nolint defsWithUnderscore] def cePairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    (fun ab ↦ ab.1 < ab.2 ∧ N / 12 ≤ ab.2 - ab.1)

/-- Bad event where at least one long interval deviates from its true mean by `ceDelta N`. -/
@[nolint defsWithUnderscore] def ceBadEmp (N : ℕ) : Set CeOmega :=
  ⋃ j : Fin 3, ⋃ ab ∈ cePairs N,
    {ω | ceDelta N ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
      ((ceE N j s ω : ℝ) - cepTrue N j s)|}

/-- Left empirical estimate error bound off `ceBadEmp N`. -/
lemma ce_leftEst_sub_mean_le {N : ℕ} (b : ℕ) {j : Fin 3} {ω : CeOmega}
    (hω : ω ∉ ceBadEmp N) (hb0 : 0 < b) (hbN : b ≤ N) (hlen : N / 12 ≤ b) :
    |singleCutLeftEst (fun t ↦ ceE N j t ω) b -
      (b : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc 0 b, cepTrue N j t| ≤ ceDelta N := by
  have hmem : (0, b) ∈ cePairs N := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hb0, by omega⟩
  have hc : |((b - 0 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc 0 b, ((ceE N j t ω : ℝ) - cepTrue N j t)| ≤
      ceDelta N := by
    by_contra hgt; push Not at hgt
    exact hω (Set.mem_iUnion.mpr
      ⟨j, Set.mem_iUnion.mpr ⟨(0, b), Set.mem_iUnion.mpr ⟨hmem, hgt.le⟩⟩⟩)
  have hsplit : ((b - 0 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc 0 b, ((ceE N j t ω : ℝ) - cepTrue N j t) =
      singleCutLeftEst (fun t ↦ ceE N j t ω) b -
        (b : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc 0 b, cepTrue N j t := by
    rw [Nat.sub_zero, Finset.sum_sub_distrib, mul_sub]; congr 1
    rw [singleCutLeftEst_def, div_eq_inv_mul]; congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_; dsimp only [ceE]; split_ifs <;> simp_all
  rwa [hsplit] at hc

/-- Right empirical estimate error bound off `ceBadEmp N`. -/
lemma ce_rightEst_sub_mean_le {N : ℕ} (a : ℕ) {j : Fin 3} {ω : CeOmega}
    (hω : ω ∉ ceBadEmp N) (haN : a < N) (hlen : N / 12 ≤ N - a) :
    |singleCutRightEst (fun t ↦ ceE N j t ω) a N -
      ((N - a : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc a N, cepTrue N j t| ≤ ceDelta N := by
  have hmem : (a, N) ∈ cePairs N := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, haN, hlen⟩
  have hc : |((N - a : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc a N, ((ceE N j t ω : ℝ) - cepTrue N j t)| ≤
      ceDelta N := by
    by_contra hgt; push Not at hgt
    exact hω (Set.mem_iUnion.mpr
      ⟨j, Set.mem_iUnion.mpr ⟨(a, N), Set.mem_iUnion.mpr ⟨hmem, hgt.le⟩⟩⟩)
  have hsplit : ((N - a : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc a N, ((ceE N j t ω : ℝ) - cepTrue N j t) =
      singleCutRightEst (fun t ↦ ceE N j t ω) a N -
        ((N - a : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc a N, cepTrue N j t := by
    rw [Finset.sum_sub_distrib, mul_sub]; congr 1
    rw [singleCutRightEst_def, div_eq_inv_mul]; congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_; dsimp only [ceE]; split_ifs <;> simp_all
  rwa [hsplit] at hc

/-- Lower bound on `withinGroupVariance` from two disjoint constant blocks in one segment. -/
lemma ce_withinGroupVariance_ge_of_two_blocks
    (r : ℕ → EuclideanSpace ℝ (Fin 3)) (N : ℕ) (τ : Fin 2 → ℕ)
    (a b : ℕ) (hab_mem : (a, b) ∈ segmentIntervals N (List.ofFn τ)) (hbN : b ≤ N)
    (j : Fin 3) (IL IR : Finset ℕ) (shift : ℕ) (L R : ℝ)
    (hIL_sub : IL ⊆ Finset.Ioc a b) (hIR_sub : IR ⊆ Finset.Ioc a b)
    (hdisj : Disjoint IL IR) (hIR_eq : IR = IL.image (· + shift))
    (hL : ∀ t ∈ IL, r t j = L) (hR : ∀ t ∈ IL, r (t + shift) j = R)
    (hdiff : (1 / 32 : ℝ) ≤ |R - L|) :
    (IL.card : ℝ) / (12800 * (N : ℝ)) ≤ withinGroupVariance r N (List.ofFn τ) := by
  have hab_lt : a < b := segmentIntervals_lt hab_mem
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab_le_N : ((b - a : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
  have hpair_ge : ∀ t ∈ IL, (1 / 12800 : ℝ) ≤ (r t j - segmentMeanVec r a b j) ^ 2 +
      (r (t + shift) j - segmentMeanVec r a b j) ^ 2 := fun t ht ↦ by
    rw [hL t ht, hR t ht]
    have h1 : (1 / 2 : ℝ) * (L - R) ^ 2 ≤
        (L - segmentMeanVec r a b j) ^ 2 + (R - segmentMeanVec r a b j) ^ 2 := by
      nlinarith [sq_nonneg (L + R - 2 * segmentMeanVec r a b j)]
    have h2 : (1 / 1024 : ℝ) ≤ (L - R) ^ 2 := by
      rw [← sq_abs, abs_sub_comm]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hdiff 2)
    linarith
  have hcoord : ∀ t, (r t j - segmentMeanVec r a b j) ^ 2 ≤ ‖r t - segmentMeanVec r a b‖ ^ 2 := by
    intro t; rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j' ↦ (r t j' - segmentMeanVec r a b j') ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hsum_ab : (IL.card : ℝ) * (1 / 12800 : ℝ) ≤
      ∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2 := by
    have h1 : ∑ t ∈ IL ∪ IR, (r t j - segmentMeanVec r a b j) ^ 2 ≤
        ∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hIL_sub hIR_sub)
        (fun _ _ _ ↦ sq_nonneg _)).trans (Finset.sum_le_sum fun t _ ↦ hcoord t)
    rw [Finset.sum_union hdisj, hIR_eq,
      Finset.sum_image (fun x _ y _ hxy ↦ Nat.add_right_cancel hxy), ← Finset.sum_add_distrib] at h1
    have h2 : (IL.card : ℝ) * (1 / 12800 : ℝ) ≤ ∑ t ∈ IL, ((r t j - segmentMeanVec r a b j) ^ 2 +
        (r (t + shift) j - segmentMeanVec r a b j) ^ 2) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpair_ge
    exact h2.trans h1
  have hterm_ge : (IL.card : ℝ) / (12800 * (N : ℝ)) ≤
      (∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2) / ((b - a : ℕ) : ℝ) := by
    calc (IL.card : ℝ) / (12800 * (N : ℝ)) = ((IL.card : ℝ) * (1 / 12800 : ℝ)) / (N : ℝ) := by ring
      _ ≤ (∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2) / (N : ℝ) :=
          div_le_div_of_nonneg_right hsum_ab hN_pos.le
      _ ≤ (∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2) / ((b - a : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hab_pos hab_le_N
  have hsum_le : (∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2) / ((b - a : ℕ) : ℝ) ≤
      withinGroupVariance r N (List.ofFn τ) := by
    rw [withinGroupVariance_def]
    have hmem : (∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2) / ((b - a : ℕ) : ℝ) ∈
        (segmentIntervals N (List.ofFn τ)).map (fun p : ℕ × ℕ ↦
          (∑ t ∈ Finset.Ioc p.1 p.2, ‖r t - segmentMeanVec r p.1 p.2‖ ^ 2) /
            ((p.2 - p.1 : ℕ) : ℝ)) := List.mem_map.mpr ⟨(a, b), hab_mem, rfl⟩
    exact List.single_le_sum (fun x hx ↦ by
      rw [List.mem_map] at hx; rcases hx with ⟨p, _, rfl⟩; positivity) _ hmem
  exact hterm_ge.trans hsum_le

/-- Probability of `ceBadEmp N` tends to `0` as `N → ∞` by Hoeffding's inequality. -/
lemma ceBadEmp_tendsto_zero (P : Measure CeOmega) [IsProbabilityMeasure P]
    (hE_meas : ∀ N j t, Measurable (ceE N j t))
    (hE_indep : ∀ N j, ProbabilityTheory.iIndepFun
      (fun t : Fin N ↦ fun ω ↦ (ceE N j (t.1 + 1) ω : ℝ)) P)
    (hE_mean_pTrue : ∀ N (j : Fin 3) (t : ℕ), 1 ≤ t → t ≤ N →
      ∫ ω, (ceE N j t ω : ℝ) ∂P = cepTrue N j t) :
    Tendsto (fun N ↦ P.real (ceBadEmp N)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (8 : ℝ) * Real.exp (-(1 / 12 : ℝ) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 (1 / 12) (by norm_num)
  have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hlim_ub : Tendsto (fun N : ℕ ↦ (24 : ℝ) * (((N : ℝ) ^ (1 / 4 : ℝ)) ^ (8 : ℝ) *
      Real.exp (-(1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)))) atTop (𝓝 0) := by
    simpa using (h1.comp h2).const_mul (24 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ((eventually_ge_atTop 24).mono fun N hN ↦ ?_)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hδ_nn : 0 ≤ ceDelta N := Real.rpow_nonneg hN_pos.le _
  have hpair_prob : ∀ j : Fin 3, ∀ ab ∈ cePairs N,
      P.real {ω | ceDelta N ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
        ((ceE N j s ω : ℝ) - cepTrue N j s)|} ≤
        2 * Real.exp (-(1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by
    intro j ab hab
    simp only [cePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    rcases hab with ⟨⟨_, hb_lt⟩, hab_lt, hlen_ge⟩
    have hb_le : ab.2 ≤ N := Nat.lt_succ_iff.mp hb_lt
    let len : ℕ := ab.2 - ab.1; have hlen_pos : 0 < len := by omega
    let X : ℕ → ℕ → CeOmega → ℝ := fun _ i ω ↦ (ceE N j (ab.1 + i + 1) ω : ℝ)
    have hmeas : ∀ i < len, AEMeasurable (X 0 i) P := fun i _ ↦
      (measurable_from_top.comp (hE_meas N j (ab.1 + i + 1))).aemeasurable
    have hbdd : ∀ i < len, ∀ᵐ ω ∂P, X 0 i ω ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦
      Eventually.of_forall fun ω ↦ by dsimp only [X, ceE]; split_ifs <;> norm_num
    have hindep : iIndepFun ((Finset.range len).restrict (X 0)) P := by
      let ι : ↥(Finset.range len) → Fin N := fun i ↦
        ⟨ab.1 + i.1, by have hi := Finset.mem_range.mp i.2; dsimp [len] at hi; omega⟩
      exact (hE_indep N j).precomp (g := ι) fun i₁ i₂ h ↦ by
        ext; dsimp [ι] at h; have := Fin.mk.inj h; omega
    have hhoeff := measureReal_abs_rowAvg_sub_ge_le_of_mem_Icc
      (k := fun _ ↦ len) (a := 0) (b := 1) zero_lt_one hδ_nn hlen_pos hmeas hbdd hindep
    have hrow_eq : ∀ ω, rowAvg (fun _ ↦ len) X 0 ω -
        (len : ℝ)⁻¹ * ∑ i ∈ Finset.range len, ∫ ω', X 0 i ω' ∂P =
        ((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
          ((ceE N j s ω : ℝ) - cepTrue N j s) := fun ω ↦ by
      rw [rowAvg_real_eq, Finset.sum_sub_distrib, mul_sub]; congr 1
      · rw [ce_sum_Ioc_eq_sum_range _ hab_lt.le]
      · rw [ce_sum_Ioc_eq_sum_range _ hab_lt.le]; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        exact hE_mean_pTrue N j (ab.1 + i + 1) (by omega) (by omega)
    have hhoeff' : P.real {ω | ceDelta N ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ *
        ∑ s ∈ Finset.Ioc ab.1 ab.2, ((ceE N j s ω : ℝ) - cepTrue N j s)|} ≤
        2 * Real.exp (-2 * (ceDelta N) ^ 2 * (len : ℝ) / ((1 : ℝ) - (0 : ℝ)) ^ 2) := by
      simpa only [hrow_eq] using hhoeff
    refine hhoeff'.trans ?_; rw [sub_zero, one_pow, div_one]
    have hlen_ge_N : (N : ℝ) / 24 ≤ (len : ℝ) := by
      have hcast : (N : ℝ) ≤ 24 * (len : ℝ) := by exact_mod_cast (by omega : N ≤ 24 * len)
      linarith
    have hδ_sq : (ceDelta N) ^ 2 = (N : ℝ) ^ (-(3 : ℝ) / 4) := by
      dsimp only [ceDelta]; rw [← Real.rpow_two, ← Real.rpow_mul hN_pos.le]; norm_num
    have hrpow_mul : (N : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]
      norm_num
    have hexp_arg : -2 * (ceDelta N) ^ 2 * (len : ℝ) ≤ -(1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : 2 * (ceDelta N) ^ 2 * ((N : ℝ) / 24) ≤ 2 * (ceDelta N) ^ 2 * (len : ℝ) := by gcongr
      have h2 : 2 * (ceDelta N) ^ 2 * ((N : ℝ) / 24) = (1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [hδ_sq, show 2 * (N : ℝ) ^ (-(3 : ℝ) / 4) * ((N : ℝ) / 24) =
          (1 / 12 : ℝ) * ((N : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ)) by ring, hrpow_mul]
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by norm_num)
  have hcard_pairs : ((cePairs N).card : ℝ) ≤ 4 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (8 : ℝ) := by
    have hc : (cePairs N).card ≤ (N + 1) ^ 2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
        (by rw [Finset.card_product, Finset.card_range, sq])
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have h1 : ((cePairs N).card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by exact_mod_cast hc
    have h2 : ((N : ℝ) + 1) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
    have h3 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (8 : ℝ) = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_mul hN_pos.le]; norm_num
    linarith
  have hbad_eq : ceBadEmp N = ⋃ j ∈ (Finset.univ : Finset (Fin 3)), ⋃ ab ∈ cePairs N,
      {ω | ceDelta N ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
        ((ceE N j s ω : ℝ) - cepTrue N j s)|} := by dsimp only [ceBadEmp]; simp
  rw [hbad_eq]
  calc P.real (⋃ j ∈ (Finset.univ : Finset (Fin 3)), ⋃ ab ∈ cePairs N,
        {ω | ceDelta N ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
          ((ceE N j s ω : ℝ) - cepTrue N j s)|})
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin 3)), P.real (⋃ ab ∈ cePairs N,
          {ω | ceDelta N ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
            ((ceE N j s ω : ℝ) - cepTrue N j s)|}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j : Fin 3, ∑ ab ∈ cePairs N, P.real {ω | ceDelta N ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ *
          ∑ s ∈ Finset.Ioc ab.1 ab.2, ((ceE N j s ω : ℝ) - cepTrue N j s)|} :=
        Finset.sum_le_sum fun j _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j : Fin 3, ∑ _ab ∈ cePairs N,
          (2 * Real.exp (-(1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ))) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun ab hab ↦ hpair_prob j ab hab
    _ = 3 * (((cePairs N).card : ℝ) * (2 * Real.exp (-(1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)))) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 3 * ((4 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (8 : ℝ)) *
          (2 * Real.exp (-(1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)))) := by gcongr
    _ = (24 : ℝ) * (((N : ℝ) ^ (1 / 4 : ℝ)) ^ (8 : ℝ) *
          Real.exp (-(1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ))) := by ring

end Papers.arxiv_2105_05341

end
