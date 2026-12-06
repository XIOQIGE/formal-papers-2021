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

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Concrete Intended-Domain Witness for Multiple Change-Point Consistency

This module constructs an explicit product-Bernoulli probability space witness for Theorem 2
(`multi_change_point_consistency`) of Wang and Hsieh (2021),
*An Encoding Approach for Stable Change Point Detection* (`arXiv:2105.05341v1`), in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05341.exists_multi_change_point_consistency_witness`: concrete product-
  Bernoulli model (`Measure.pi` and `Measure.infinitePi`) with `k = 2` (`1 ≤ k` and `1 < k`),
  `V = 2`, `\gamma^* = (0, 1/3, 2/3, 1)`, `p^{(0)} = (3/4, 1/4, 1/4)`, `p^{(1)} = (1/2, 1/2, 3/4)`,
  and `C = (\{0\}, \{1\})` satisfying all hypotheses and the consistency conclusion of
  `multi_change_point_consistency` simultaneously.

## Source correspondence

From `main.tex` (`arXiv:2105.05341v1`), Section 3.4:
- Non-vacuity witness for Theorem 2 (lines 334–340):
  `exists_multi_change_point_consistency_witness`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology unitInterval

namespace Papers.arxiv_2105_05341

private noncomputable def witnessMultiBernoulliParam (N : ℕ) (j : Fin 2) (t : Fin N) :
    unitInterval :=
  let q0 : Fin 2 → unitInterval :=
    ![⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩]
  let q1 : Fin 2 → unitInterval :=
    ![⟨1 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩]
  let q2 : Fin 2 → unitInterval :=
    ![⟨1 / 4, by norm_num, by norm_num⟩, ⟨3 / 4, by norm_num, by norm_num⟩]
  if t.1 + 1 ≤ N / 3 then q0 j
  else if t.1 + 1 ≤ 2 * N / 3 then q1 j
  else q2 j

private noncomputable def witnessMultiRowMeasure (N : ℕ) : Measure (Fin 2 → Fin N → ℕ) :=
  Measure.pi fun j : Fin 2 ↦ Measure.pi fun t : Fin N ↦
    Ber((1 : ℕ), 0, witnessMultiBernoulliParam N j t)

private lemma isProbabilityMeasure_witnessMultiRowMeasure (N : ℕ) :
    IsProbabilityMeasure (witnessMultiRowMeasure N) := by
  dsimp only [witnessMultiRowMeasure]; infer_instance

private lemma tendsto_mul_nat_div_three (c : ℕ) :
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

private def pairToCut (ab : ℕ × ℕ) : Fin 2 → ℕ := ![ab.1, ab.2]

private def orderedCutsList (N : ℕ) : List (Fin 2 → ℕ) :=
  (((List.range N).flatMap fun a ↦ (List.range N).map fun b ↦ (a, b)).filter
    fun ab ↦ 0 < ab.1 ∧ ab.1 < ab.2).map pairToCut

private lemma mem_orderedCutsList_of_isOrderedCuts {N : ℕ} {τ : Fin 2 → ℕ}
    (hτ : IsOrderedCuts N 2 τ) : τ ∈ orderedCutsList N := by
  have h0 := hτ.2 0
  have h1 := hτ.2 1
  have hlt : τ 0 < τ 1 := hτ.1 (by decide : (0 : Fin 2) < 1)
  have heq : pairToCut (τ 0, τ 1) = τ := by
    ext i; fin_cases i <;> rfl
  rw [← heq]
  simp only [orderedCutsList, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range,
    decide_eq_true_eq]
  exact ⟨(τ 0, τ 1), ⟨⟨τ 0, h0.2, τ 1, h1.2, rfl⟩, h0.1, hlt⟩, rfl⟩

private lemma isOrderedCuts_of_mem_orderedCutsList {N : ℕ} {τ : Fin 2 → ℕ}
    (hmem : τ ∈ orderedCutsList N) : IsOrderedCuts N 2 τ := by
  simp only [orderedCutsList, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range,
    decide_eq_true_eq] at hmem
  rcases hmem with ⟨⟨a, b⟩, ⟨⟨a', ha', b', hb', hab_eq⟩, ha0, hab⟩, rfl⟩
  cases hab_eq
  refine ⟨fun i₁ i₂ hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i₁ <;> fin_cases i₂ <;> simp_all [pairToCut]
  · fin_cases i <;> simp [pairToCut] <;> omega

private noncomputable def argminAux {α : Type*} (f : α → ℝ) (best : α) : List α → α
  | [] => best
  | x :: xs => if f x < f best then argminAux f x xs else argminAux f best xs

private noncomputable def argminCutList (f : (Fin 2 → ℕ) → ℝ) (N : ℕ) : Fin 2 → ℕ :=
  match orderedCutsList N with
  | [] => ![1, 2]
  | x :: xs => argminAux f x xs

private lemma argminAux_mem {α : Type*} (f : α → ℝ) (best : α) (l : List α) :
    argminAux f best l ∈ best :: l := by
  induction l generalizing best with
  | nil => simp [argminAux]
  | cons x xs ih =>
      dsimp only [argminAux]
      split_ifs
      · exact List.mem_cons_of_mem best (ih x)
      · rcases List.mem_cons.mp (ih best) with h | hxs
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem best (List.mem_cons_of_mem x hxs)

private lemma argminAux_le {α : Type*} (f : α → ℝ) (best : α) (l : List α) {y : α}
    (hy : y ∈ best :: l) : f (argminAux f best l) ≤ f y := by
  induction l generalizing best y with
  | nil =>
      simp only [List.mem_singleton] at hy
      subst hy; exact le_rfl
  | cons x xs ih =>
      dsimp only [argminAux]
      split_ifs with hlt
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact (ih x List.mem_cons_self).trans hlt.le
        · exact ih x hy'
      · push Not at hlt
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ih _ List.mem_cons_self
        · rcases List.mem_cons.mp hy' with rfl | hxs
          · exact (ih best List.mem_cons_self).trans hlt
          · exact ih best (List.mem_cons_of_mem best hxs)

private lemma argminCutList_isOrderedCuts (f : (Fin 2 → ℕ) → ℝ) {N : ℕ} (hN : 3 ≤ N) :
    IsOrderedCuts N 2 (argminCutList f N) := by
  have h12 : IsOrderedCuts N 2 ![1, 2] :=
    ⟨fun i₁ i₂ hij ↦ by fin_cases i₁ <;> fin_cases i₂ <;> simp_all,
      fun i ↦ by fin_cases i <;> simp <;> omega⟩
  have hne : orderedCutsList N ≠ [] :=
    List.ne_nil_of_mem (mem_orderedCutsList_of_isOrderedCuts h12)
  dsimp only [argminCutList]
  cases hlist : orderedCutsList N with
  | nil => exact absurd hlist hne
  | cons x xs =>
      apply isOrderedCuts_of_mem_orderedCutsList
      rw [hlist]
      exact argminAux_mem f x xs

private lemma argminCutList_min (f : (Fin 2 → ℕ) → ℝ) {N : ℕ}
    {τ : Fin 2 → ℕ} (hτ : IsOrderedCuts N 2 τ) :
    f (argminCutList f N) ≤ f τ := by
  have hmem := mem_orderedCutsList_of_isOrderedCuts hτ
  dsimp only [argminCutList]
  cases hlist : orderedCutsList N with
  | nil => rw [hlist] at hmem; simp at hmem
  | cons x xs =>
      rw [hlist] at hmem
      exact argminAux_le f x xs hmem

private lemma measurable_argminAux {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (f : Ω → α → ℝ) (hf : ∀ a, Measurable (fun ω ↦ f ω a)) (best : α) (l : List α) :
    Measurable (fun ω ↦ argminAux (f ω) best l) := by
  induction l generalizing best with
  | nil => simp [argminAux, measurable_const]
  | cons x xs ih =>
      dsimp only [argminAux]
      exact Measurable.ite (measurableSet_lt (hf x) (hf best)) (ih x) (ih best)

private lemma measurable_argminCutList {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → (Fin 2 → ℕ) → ℝ) (hf : ∀ τ, Measurable (fun ω ↦ f ω τ)) (N : ℕ) :
    Measurable (fun ω ↦ argminCutList (f ω) N) := by
  dsimp only [argminCutList]
  cases orderedCutsList N with
  | nil => exact measurable_const
  | cons x xs => exact measurable_argminAux f hf x xs

private lemma measurable_list_sum_eval {Ω α : Type*} [MeasurableSpace Ω]
    (l : List α) (g : α → Ω → ℝ) (hg : ∀ x, Measurable (g x)) :
    Measurable (fun ω ↦ (l.map fun x ↦ g x ω).sum) := by
  induction l with
  | nil => simp [measurable_const]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hg x).add ih

private lemma measurable_multiCutVariance_obj {Ω : Type*} [MeasurableSpace Ω] {V k : ℕ}
    (E : Fin V → ℕ → Ω → ℕ) (hE : ∀ j t, Measurable (E j t))
    (C : Fin k → Finset (Fin V)) (τHatSeq : Fin V → Fin k → ℕ)
    (N : ℕ) (τ : Fin k → ℕ) :
    Measurable (fun ω ↦
      multiCutVariance (fun j t ↦ E j t ω) C τHatSeq N τ) := by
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
  refine measurable_list_sum_eval (segmentIntervals N (List.ofFn τ)) _ fun ab ↦ ?_
  exact (Finset.measurable_sum _ fun t _ ↦ hnorm ab.1 ab.2 t).div_const _

/-- Concrete intended-domain witness on a product-Bernoulli probability space (`Measure.pi` and
`Measure.infinitePi`) with `k = 2`, `V = 2`, `γStar = ![0, 1 / 3, 2 / 3, 1]`,
`p = ![![3 / 4, 1 / 4, 1 / 4], ![1 / 2, 1 / 2, 3 / 4]]`, and `C = ![{0}, {1}]`, simultaneously
satisfying all hypotheses and the consistency conclusion of `multi_change_point_consistency`. -/
theorem exists_multi_change_point_consistency_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (τStar : ℕ → Fin 4 → ℕ) (E : ℕ → Fin 2 → ℕ → Ω → ℕ)
      (τHatSeq : ℕ → Fin 2 → Fin 2 → Ω → ℕ) (τHat : ℕ → Ω → Fin 2 → ℕ),
      let γStar : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]
      let p : Fin 2 → Fin 3 → ℝ := ![![3 / 4, 1 / 4, 1 / 4], ![1 / 2, 1 / 2, 3 / 4]]
      let C : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
      Nontrivial Ω ∧
      γStar 0 = 0 ∧
      γStar (Fin.last 3) = 1 ∧
      StrictMono γStar ∧
      (∀ N, τStar N 0 = 0) ∧
      (∀ N, τStar N (Fin.last 3) = N) ∧
      (∀ N, 3 ≤ N → StrictMono (τStar N)) ∧
      (∀ i : Fin 4, Tendsto (fun N ↦ (τStar N i : ℝ) / (N : ℝ)) atTop (𝓝 (γStar i))) ∧
      (∀ i : Fin 2, (C i).Nonempty) ∧
      (∀ (i : Fin 2) (j : Fin 2), j ∈ C i ↔ p j i.castSucc ≠ p j i.succ) ∧
      (∀ N j t, Measurable (E N j t)) ∧
      (∀ N j t ω, E N j t ω = 0 ∨ E N j t ω = 1) ∧
      (∀ N j, ProbabilityTheory.iIndepFun
        (fun t : Fin N ↦ fun ω ↦ (E N j (t.1 + 1) ω : ℝ)) P) ∧
      (∀ N, 3 ≤ N → ∀ (m : Fin 3) (j : Fin 2) (t : ℕ),
        τStar N m.castSucc < t → t ≤ τStar N m.succ → ∫ ω, (E N j t ω : ℝ) ∂P = p j m) ∧
      (∀ N j i, Measurable (τHatSeq N j i)) ∧
      (∀ (i : Fin 2) (j : Fin 2), j ∈ C i → ∀ δ > 0, Tendsto
        (fun N ↦ P.real {ω | |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc| < δ})
        atTop (𝓝 1)) ∧
      (∀ N, Measurable (τHat N)) ∧
      (∀ N ω, 3 ≤ N → IsOrderedCuts N 2 (τHat N ω)) ∧
      (∀ N ω (τ : Fin 2 → ℕ), 3 ≤ N → IsOrderedCuts N 2 τ →
        multiCutVariance (fun j t ↦ E N j t ω) C (fun j i ↦ τHatSeq N j i ω) N (τHat N ω) ≤
          multiCutVariance (fun j t ↦ E N j t ω) C (fun j i ↦ τHatSeq N j i ω) N τ) ∧
      (∀ ε > 0, Tendsto
        (fun N ↦ P.real {ω | maxChangePointError (by decide : 1 ≤ 2) (τHat N ω) N γStar < ε})
        atTop (𝓝 1)) := by
  let Ω : Type := Π N : ℕ, Fin 2 → Fin N → ℕ
  have hΩ_nontriv : Nontrivial Ω :=
    ⟨⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ 1, fun h ↦ by
      have h01 := congrFun (congrFun (congrFun h 1) 0) ⟨0, by decide⟩; norm_num at h01⟩⟩
  have hrow_prob : ∀ N, IsProbabilityMeasure (witnessMultiRowMeasure N) :=
    isProbabilityMeasure_witnessMultiRowMeasure
  let P : Measure Ω := Measure.infinitePi witnessMultiRowMeasure
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let γStar : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]
  let τStar : ℕ → Fin 4 → ℕ := fun N ↦ ![0, N / 3, 2 * N / 3, N]
  let p : Fin 2 → Fin 3 → ℝ := ![![3 / 4, 1 / 4, 1 / 4], ![1 / 2, 1 / 2, 3 / 4]]
  let C : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  have hγ_zero : γStar 0 = 0 := rfl
  have hγ_one : γStar (Fin.last 3) = 1 := rfl
  have hγ_mono : StrictMono γStar := by
    intro i₁ i₂ hij
    fin_cases i₁ <;> fin_cases i₂ <;> simp [γStar] at hij ⊢ <;> norm_num
  have hτStar_zero : ∀ N, τStar N 0 = 0 := fun _ ↦ rfl
  have hτStar_last : ∀ N, τStar N (Fin.last 3) = N := fun _ ↦ rfl
  have hτStar_mono : ∀ N, 3 ≤ N → StrictMono (τStar N) := by
    intro N hN i₁ i₂ hij
    fin_cases i₁ <;> fin_cases i₂ <;> simp [τStar] at hij ⊢ <;> omega
  have hτStar_lim : ∀ i : Fin 4,
      Tendsto (fun N ↦ (τStar N i : ℝ) / (N : ℝ)) atTop (𝓝 (γStar i)) := by
    intro i
    fin_cases i
    · simp [τStar, γStar]
    · simpa [τStar, γStar] using tendsto_mul_nat_div_three 1
    · simpa [τStar, γStar] using tendsto_mul_nat_div_three 2
    · have hev : ∀ᶠ N : ℕ in atTop, (τStar N (Fin.last 3) : ℝ) / (N : ℝ) = γStar (Fin.last 3) :=
        (eventually_ge_atTop 1).mono fun N hN ↦ by
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp [τStar, γStar, div_self hN_ne]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hC_ne : ∀ i : Fin 2, (C i).Nonempty := fun i ↦ by
    fin_cases i <;> simp [C]
  have hC_iff : ∀ (i : Fin 2) (j : Fin 2), j ∈ C i ↔ p j i.castSucc ≠ p j i.succ := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [C, p] <;> norm_num
  let E : ℕ → Fin 2 → ℕ → Ω → ℕ := fun N j t ω ↦
    if h : 1 ≤ t ∧ t ≤ N then (if ω N j ⟨t - 1, by omega⟩ = 1 then 1 else 0) else 0
  have hE_meas : ∀ N j t, Measurable (E N j t) := fun N j t ↦ by
    dsimp only [E]
    split_ifs with h
    · let s : Fin N := ⟨t - 1, by omega⟩
      have hpi : Measurable (fun ω : Ω ↦ ω N j s) :=
        (measurable_pi_apply s).comp ((measurable_pi_apply j).comp (measurable_pi_apply N))
      exact (measurable_from_top (f := fun z : ℕ ↦ if z = 1 then (1 : ℕ) else 0)).comp hpi
    · exact measurable_const
  have hE_bin : ∀ N j t ω, E N j t ω = 0 ∨ E N j t ω = 1 := fun N j t ω ↦ by
    dsimp only [E]; split_ifs <;> simp
  have hmp_chan : ∀ N j, MeasurePreserving (fun ω : Ω ↦ ω N j) P
      (Measure.pi fun t : Fin N ↦ Ber((1 : ℕ), 0, witnessMultiBernoulliParam N j t)) :=
    fun N j ↦
      (measurePreserving_eval _ j).comp (measurePreserving_eval_infinitePi witnessMultiRowMeasure N)
  have hE_indep : ∀ N j, ProbabilityTheory.iIndepFun
      (fun t : Fin N ↦ fun ω ↦ (E N j (t.1 + 1) ω : ℝ)) P := fun N j ↦ by
    let φ : Ω → (Fin N → ℕ) := fun ω ↦ ω N j; have hmp := hmp_chan N j
    let Y : Fin N → (Fin N → ℕ) → ℝ := fun t y ↦ if y t = 1 then 1 else 0
    have hY_indep := iIndepFun_pi (X := fun (_ : Fin N) (z : ℕ) ↦ if z = 1 then (1 : ℝ) else 0)
      (fun _ ↦ (measurable_from_top (α := ℕ)).aemeasurable)
      (μ := fun t : Fin N ↦ Ber((1 : ℕ), 0, witnessMultiBernoulliParam N j t))
    have hfun_eq : (fun t : Fin N ↦ fun ω ↦ (E N j (t.1 + 1) ω : ℝ)) =
        fun t : Fin N ↦ Y t ∘ φ := by
      ext t ω; have ht2 : t.1 < N := t.2
      have hcond : 1 ≤ t.1 + 1 ∧ t.1 + 1 ≤ N := ⟨by omega, ht2⟩
      dsimp only [E, Function.comp_apply, Y, φ]
      simp [hcond]
    rw [hfun_eq, iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hY_indep
    have hinter : (⋂ i ∈ S, (Y i ∘ φ) ⁻¹' sets i) = φ ⁻¹' (⋂ i ∈ S, Y i ⁻¹' sets i) := by
      ext ω; simp
    have hY_meas : ∀ i : Fin N, Measurable (Y i) := fun i ↦
      (measurable_from_top (f := fun z : ℕ ↦ if z = 1 then (1 : ℝ) else 0)).comp
        (measurable_pi_apply i)
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, Y i ⁻¹' sets i) :=
      MeasurableSet.biInter (Finset.countable_toSet S) fun i hi ↦ (hY_meas i) (hsets i hi)
    rw [hinter, hmp.measure_preimage hmeas_inter.nullMeasurableSet, hY_indep S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Set.preimage_comp, hmp.measure_preimage ((hY_meas i) (hsets i hi)).nullMeasurableSet]
  have hexp_eval : ∀ (N : ℕ) (j : Fin 2) (t : Fin N),
      ∫ ω, (if ω N j t = 1 then (1 : ℝ) else 0) ∂P =
        (witnessMultiBernoulliParam N j t : ℝ) := by
    intro N j t; have hmp := (measurePreserving_eval _ t).comp (hmp_chan N j)
    let g : ℕ → ℕ := fun z ↦ if z = 1 then 1 else 0
    have hg_law : HasLaw (fun z : ℕ ↦ (g z : ℝ))
        Ber((1 : ℝ), 0, witnessMultiBernoulliParam N j t)
        Ber((1 : ℕ), 0, witnessMultiBernoulliParam N j t) := by
      have hg_map : Ber((1 : ℕ), 0, witnessMultiBernoulliParam N j t).map g =
          Ber((1 : ℕ), 0, witnessMultiBernoulliParam N j t) := by
        rw [map_bernoulliMeasure]; simp [g]
      have h1 := TauCeti.Probability.hasLaw_natCast_bernoulliMeasure
        (witnessMultiBernoulliParam N j t)
      rw [← hg_map] at h1; exact h1.comp ⟨measurable_from_top.aemeasurable, rfl⟩
    have hint := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hg_law.comp hmp.hasLaw)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)) hint
    dsimp only [g, Function.comp_apply]; split_ifs <;> simp
  have hE_eq : ∀ N j t (ht1 : 1 ≤ t) (htN : t ≤ N),
      (fun ω ↦ (E N j t ω : ℝ)) = fun ω ↦ if ω N j ⟨t - 1, by omega⟩ = 1 then 1 else 0 := by
    intro N j t ht1 htN; have hcond : 1 ≤ t ∧ t ≤ N := ⟨ht1, htN⟩
    ext ω; dsimp only [E]; simp [hcond]
  have hE_mean : ∀ N, 3 ≤ N → ∀ (m : Fin 3) (j : Fin 2) (t : ℕ),
      τStar N m.castSucc < t → t ≤ τStar N m.succ → ∫ ω, (E N j t ω : ℝ) ∂P = p j m := by
    intro N hN m j t ht1 ht2
    have hlt : τStar N m.castSucc < τStar N m.succ :=
      hτStar_mono N hN (Fin.castSucc_lt_succ (i := m))
    have ht_pos : 1 ≤ t := by omega
    have ht_leN : t ≤ N := by
      have hle := (hτStar_mono N hN).monotone (Fin.le_last m.succ)
      rw [hτStar_last N] at hle; omega
    rw [hE_eq N j t ht_pos ht_leN, hexp_eval]
    have hsub1 : t - 1 + 1 = t := Nat.sub_add_cancel ht_pos
    simp only [witnessMultiBernoulliParam, hsub1]
    fin_cases m <;> dsimp [τStar] at ht1 ht2
    · split_ifs
      fin_cases j <;> simp [p]
    · split_ifs
      · omega
      · fin_cases j <;> simp [p]
    · split_ifs
      · omega
      · omega
      · fin_cases j <;> simp [p]
  let τHatSeq : ℕ → Fin 2 → Fin 2 → Ω → ℕ := fun N _ i _ ↦ τStar N i.succ.castSucc
  have hτHatSeq_meas : ∀ N j i, Measurable (τHatSeq N j i) := fun _ _ _ ↦ measurable_const
  have hτHatSeq_lim : ∀ (i : Fin 2) (j : Fin 2), j ∈ C i → ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc| < δ})
      atTop (𝓝 1) := by
    intro i j _ δ hδ
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hτStar_lim i.succ.castSucc) δ hδ
    have hev : ∀ᶠ N in atTop,
        P.real {ω | |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc| < δ} = 1 :=
      (eventually_ge_atTop N₀).mono fun N hN ↦ by
        have hset :
            {ω : Ω | |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc| < δ} = Set.univ := by
          ext ω; simpa [τHatSeq, Real.dist_eq] using hN₀ N hN
        rw [hset]; simp [Measure.real_def]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  let obj : ℕ → Ω → (Fin 2 → ℕ) → ℝ := fun N ω τ ↦
    multiCutVariance (fun j t ↦ E N j t ω) C (fun j i ↦ τHatSeq N j i ω) N τ
  let τHat : ℕ → Ω → Fin 2 → ℕ := fun N ω ↦ argminCutList (obj N ω) N
  have hτHat_meas : ∀ N, Measurable (τHat N) := fun N ↦
    measurable_argminCutList (obj N)
      (measurable_multiCutVariance_obj (E N) (hE_meas N) C
        (fun j i ↦ τHatSeq N j i default) N) N
  have hτHat_ord : ∀ N ω, 3 ≤ N → IsOrderedCuts N 2 (τHat N ω) := fun N ω hN ↦
    argminCutList_isOrderedCuts (obj N ω) hN
  have hτHat_min : ∀ N ω (τ : Fin 2 → ℕ), 3 ≤ N → IsOrderedCuts N 2 τ →
      obj N ω (τHat N ω) ≤ obj N ω τ := fun N ω _ _ hτ ↦
    argminCutList_min (obj N ω) hτ
  have hcons := multi_change_point_consistency P (V := 2) (k := 2) (by decide : 1 ≤ 2)
    γStar hγ_zero hγ_one hγ_mono τStar hτStar_zero hτStar_last hτStar_mono hτStar_lim
    p (fun i ↦ let ⟨j, hj⟩ := hC_ne i; ⟨j, (hC_iff i j).mp hj⟩)
    C hC_ne (fun i j ↦ (hC_iff i j).mpr) E hE_meas hE_bin hE_indep hE_mean
    τHatSeq hτHatSeq_meas hτHatSeq_lim τHat hτHat_meas hτHat_ord hτHat_min
  exact ⟨Ω, inferInstance, P, hP, τStar, E, τHatSeq, τHat, hΩ_nontriv,
    hγ_zero, hγ_one, hγ_mono, hτStar_zero, hτStar_last, hτStar_mono, hτStar_lim,
    hC_ne, hC_iff, hE_meas, hE_bin, hE_indep, hE_mean,
    hτHatSeq_meas, hτHatSeq_lim, hτHat_meas, hτHat_ord, hτHat_min, hcons⟩

end Papers.arxiv_2105_05341

end
