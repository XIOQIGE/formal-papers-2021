module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Beyond Pointwise
   Submodularity: Non-Monotone Adaptive Submodular Maximization subject to Knapsack and
   $k$-System Constraints", arXiv:2104.04853, https://arxiv.org/abs/2104.04853. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04853.KnapsackDefs
public import Papers.arxiv_2104_04853.KSysConstraint

import Papers.arxiv_2104_04853.Knapsack

/-!
# Intended-Domain Non-Monotone, Non-Pointwise-Submodular Witnesses

This module constructs concrete stochastic `Fin 3 × Bool` intended-domain witness instances for
the knapsack and $k$-system approximation guarantees of Shaojie Tang, *Beyond Pointwise
Submodularity: Non-Monotone Adaptive Submodular Maximization subject to Knapsack and $k$-System
Constraints* (`monotoneandnonmonotone-knapsack-k-system.tex`).
All proofs use standard Lean axioms.

* **Knapsack witness (`exists_nonmonotone_nonpointwise_knapsack_witness`)**: exhibits a uniform
  prior on `{φ : Fin 3 → Bool | φ 2 = false}`, unit costs `c _ = 1`, budget `b = 2`, and a
  nonnegative adaptive submodular objective `f` that is neither adaptive monotone nor pointwise
  submodular, with strictly positive optimal expected utility and `1 / 10` approximation ratio for
  `knapsackSADPolicy`.
* **$k$-System witness (`exists_nonmonotone_nonpointwise_ksys_witness`)**: exhibits a `2`-state
  uniform prior on `Fin 3 → Bool`, the non-matroid `2`-bounded independence family
  `starTwoFamilyFinThree` (`IsKIndepFamily 2` and `¬ IsKIndepFamily 1`), and a nonnegative
  adaptive submodular objective `f` that is neither adaptive monotone nor pointwise submodular,
  with strictly positive optimal expected utility and `1 / 8` approximation ratio for
  `ksysSAGPolicy`.

## Main declarations

* `Papers.arxiv_2104_04853.exists_nonmonotone_nonpointwise_knapsack_witness`
* `Papers.arxiv_2104_04853.exists_nonmonotone_nonpointwise_ksys_witness`

## Source correspondence

* `monotoneandnonmonotone-knapsack-k-system.tex`:
  * Section 3.2, Theorem 1 non-vacuity witness:
    `Papers.arxiv_2104_04853.exists_nonmonotone_nonpointwise_knapsack_witness`.
  * Section 4.2, Theorem 2 non-vacuity witness:
    `Papers.arxiv_2104_04853.exists_nonmonotone_nonpointwise_ksys_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_04853

open AdaptiveSubmodular
open scoped BigOperators NNReal ENNReal

/-! ### Non-monotone, non-pointwise-submodular knapsack witness on `Fin 3 × Bool` -/

section KnapsackWitness

private def finThreeOfPair (q : Bool × (Bool × Bool)) : Fin 3 → Bool :=
  fun i ↦ match i with
  | ⟨0, _⟩ => q.1
  | ⟨1, _⟩ => q.2.1
  | ⟨2, _⟩ => q.2.2

private def boolTripleEquivFinThree : (Bool × (Bool × Bool)) ≃ (Fin 3 → Bool) where
  toFun := finThreeOfPair
  invFun φ := (φ 0, (φ 1, φ 2))
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv φ := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

private lemma sum_finThree_bool {M : Type*} [AddCommMonoid M] (g : (Fin 3 → Bool) → M) :
    ∑ φ : Fin 3 → Bool, g φ =
      g (finThreeOfPair (false, (false, false))) + g (finThreeOfPair (false, (false, true))) +
      g (finThreeOfPair (false, (true, false))) + g (finThreeOfPair (false, (true, true))) +
      g (finThreeOfPair (true, (false, false))) + g (finThreeOfPair (true, (false, true))) +
      g (finThreeOfPair (true, (true, false))) + g (finThreeOfPair (true, (true, true))) := by
  rw [← boolTripleEquivFinThree.sum_comp]
  simp only [boolTripleEquivFinThree, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

private def finThreeWitnessFn (S : Finset (Fin 3)) (φ : Fin 3 → Bool) : ℝ :=
  let base : ℝ :=
    if φ 1 = true then
      if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then 5
      else if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S then 2
      else 0
    else
      if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then 1
      else if (0 : Fin 3) ∈ S then 4
      else if (1 : Fin 3) ∈ S then 2
      else 0
  base + (if (2 : Fin 3) ∈ S then 0 else 1)

private noncomputable def finThreeWitnessPMF : PMF (Fin 3 → Bool) :=
  PMF.ofFintype (fun φ ↦ (((if φ 2 = false then (4⁻¹ : ℝ≥0) else 0) : ℝ≥0) : ℝ≥0∞)) (by
    rw [sum_finThree_bool]
    simp only [finThreeOfPair, ↓reduceIte, Bool.true_eq_false]
    norm_cast
    norm_num)

private lemma witness_support_mem_iff {φ : Fin 3 → Bool} :
    φ ∈ finThreeWitnessPMF.support ↔ φ 2 = false := by
  simp [finThreeWitnessPMF]

private lemma finThree_eq_cases (e : Fin 3) : e = 0 ∨ e = 1 ∨ e = 2 := by
  match e with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private lemma witness_consistent_eq_of_subset_two {σ : PartialRealization (Fin 3) Bool}
    (hσ : 0 < probConsistent finThreeWitnessPMF σ) {φ : Fin 3 → Bool}
    (h2 : φ 2 = false) :
    σ.ConsistentWith φ ↔
      (∀ h0 : (0 : Fin 3) ∈ σ.dom, σ.val ⟨0, h0⟩ = φ 0) ∧
      (∀ h1 : (1 : Fin 3) ∈ σ.dom, σ.val ⟨1, h1⟩ = φ 1) := by
  rw [PartialRealization.consistentWith_iff_forall_mem]
  constructor
  · intro hc
    exact ⟨fun h0 ↦ hc 0 h0, fun h1 ↦ hc 1 h1⟩
  · rintro ⟨h0, h1⟩ x hx
    rcases finThree_eq_cases x with rfl | rfl | rfl
    · exact h0 hx
    · exact h1 hx
    · obtain ⟨φ₀, hφ₀_supp, hφ₀_cons⟩ := probConsistent_pos_iff.mp hσ
      rw [witness_support_mem_iff] at hφ₀_supp
      rw [hφ₀_cons ⟨2, hx⟩, hφ₀_supp, h2]

private lemma condMarginal_witness_formula (σ : PartialRealization (Fin 3) Bool)
    (hσ : 0 < probConsistent finThreeWitnessPMF σ) {e : Fin 3} (he : e ∉ σ.dom) :
    condMarginal finThreeWitnessFn finThreeWitnessPMF e σ =
      if e = 2 then -1
      else if e = 0 then
        if h1 : (1 : Fin 3) ∈ σ.dom then
          if σ.val ⟨1, h1⟩ = true then 3 else -1
        else 3
      else
        if (0 : Fin 3) ∈ σ.dom then 0 else 2 := by
  rw [condMarginal_def, probConsistent_def]
  rw [sum_finThree_bool, sum_finThree_bool]
  simp only [finThreeWitnessPMF, PMF.ofFintype_apply, finThreeOfPair, ↓reduceIte,
    Bool.true_eq_false, ENNReal.coe_zero, ENNReal.toReal_zero, zero_mul, ite_self, add_zero,
    ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat]
  have h00 : (finThreeOfPair (false, (false, false))) 2 = false := rfl
  have h01 : (finThreeOfPair (false, (true, false))) 2 = false := rfl
  have h10 : (finThreeOfPair (true, (false, false))) 2 = false := rfl
  have h11 : (finThreeOfPair (true, (true, false))) 2 = false := rfl
  simp_rw [witness_consistent_eq_of_subset_two hσ h00, witness_consistent_eq_of_subset_two hσ h01,
    witness_consistent_eq_of_subset_two hσ h10, witness_consistent_eq_of_subset_two hσ h11]
  simp only [finThreeOfPair]
  rcases finThree_eq_cases e with rfl | rfl | rfl
  · have ha : (0 : Fin 3) ∉ σ.dom := he
    by_cases hb : (1 : Fin 3) ∈ σ.dom
    · cases hvb : σ.val ⟨1, hb⟩ <;>
        simp [ha, hb, hvb, finThreeWitnessFn, Finset.mem_insert, finThreeOfPair] <;> norm_num
    · simp [ha, hb, finThreeWitnessFn, Finset.mem_insert, finThreeOfPair]; norm_num
  · have hb : (1 : Fin 3) ∉ σ.dom := he
    by_cases ha : (0 : Fin 3) ∈ σ.dom
    · cases hva : σ.val ⟨0, ha⟩ <;>
        simp [ha, hb, hva, finThreeWitnessFn, Finset.mem_insert, finThreeOfPair] <;> norm_num
    · simp [ha, hb, finThreeWitnessFn, Finset.mem_insert, finThreeOfPair]; norm_num
  · have hc : (2 : Fin 3) ∉ σ.dom := he
    by_cases ha : (0 : Fin 3) ∈ σ.dom <;> by_cases hb : (1 : Fin 3) ∈ σ.dom
    · cases hva : σ.val ⟨0, ha⟩ <;> cases hvb : σ.val ⟨1, hb⟩ <;>
        simp [ha, hb, hc, hva, hvb, finThreeWitnessFn, Finset.mem_insert, finThreeOfPair]
    · cases hva : σ.val ⟨0, ha⟩ <;>
        simp [ha, hb, hc, hva, finThreeWitnessFn, Finset.mem_insert, finThreeOfPair] <;> norm_num
    · cases hvb : σ.val ⟨1, hb⟩ <;>
        simp [ha, hb, hc, hvb, finThreeWitnessFn, Finset.mem_insert, finThreeOfPair] <;> norm_num
    · simp [ha, hb, hc, finThreeWitnessFn, Finset.mem_insert, finThreeOfPair]; norm_num

/-- **Non-Degenerate Intended-Domain Witness**: on `E = Fin 3`, `O = Bool` with uniform prior on
realizations having `φ 2 = false`, unit item costs `c _ = 1`, and budget `b = 2`, there exist a
nonnegative adaptive submodular objective `f`, a prior `p`, and an optimal knapsack-feasible policy
`π_opt` satisfying all hypotheses of `knapsack_sad_one_tenth_approx`, while `f` is neither adaptive
monotone nor pointwise submodular and `0 < π_opt.expectedUtility f p`. -/
theorem exists_nonmonotone_nonpointwise_knapsack_witness :
    ∃ (f : Finset (Fin 3) → (Fin 3 → Bool) → ℝ) (p : PMF (Fin 3 → Bool))
      (c : Fin 3 → ℝ) (b : ℝ) (π_opt : AdaptivePolicy (Fin 3) Bool),
      (∀ S φ, 0 ≤ f S φ) ∧
      IsAdaptiveSubmodular f p ∧
      ¬ IsAdaptiveMonotone f p ∧
      ¬ IsPointwiseSubmodular f p ∧
      (∀ e, 0 < c e) ∧
      (∀ e, c e ≤ b) ∧
      IsOptimalKnapsackPolicy f p c b π_opt ∧
      0 < π_opt.expectedUtility f p ∧
      (1 / 10 : ℝ) * π_opt.expectedUtility f p ≤
        (knapsackSADPolicy f p c b (1 / 2) (1 / 5) (2 / 5)).expectedUtility f p := by
  let c : Fin 3 → ℝ := fun _ ↦ 1
  let b : ℝ := 2
  have hc_pos : ∀ e, 0 < c e := fun _ ↦ zero_lt_one
  have hc_le : ∀ e, c e ≤ b := fun _ ↦ by norm_num [c, b]
  have hf_nonneg : ∀ S φ, 0 ≤ finThreeWitnessFn S φ := by
    intro S φ
    dsimp only [finThreeWitnessFn]
    split_ifs <;> norm_num
  have hf_sub : IsAdaptiveSubmodular finThreeWitnessFn finThreeWitnessPMF := by
    intro ψ ψ' hle hpos e he
    have he_ψ : e ∉ ψ.dom := fun h ↦ he (PartialRealization.dom_mono hle h)
    have hpos_ψ : 0 < probConsistent finThreeWitnessPMF ψ :=
      lt_of_lt_of_le hpos (probConsistent_anti finThreeWitnessPMF hle)
    rw [condMarginal_witness_formula ψ' hpos he, condMarginal_witness_formula ψ hpos_ψ he_ψ]
    rcases finThree_eq_cases e with rfl | rfl | rfl
    · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      by_cases h1' : (1 : Fin 3) ∈ ψ'.dom <;> by_cases h1 : (1 : Fin 3) ∈ ψ.dom
      · have hval : ψ'.val ⟨1, h1'⟩ = ψ.val ⟨1, h1⟩ := (hle.2 ⟨1, h1⟩).symm
        simp [h1', h1, hval]
      · simp only [h1', h1, ↓reduceDIte]
        cases ψ'.val ⟨1, h1'⟩ <;> norm_num
      · exact False.elim (h1' (PartialRealization.dom_mono hle h1))
      · simp [h1', h1]
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq]
      by_cases h0' : (0 : Fin 3) ∈ ψ'.dom <;> by_cases h0 : (0 : Fin 3) ∈ ψ.dom
      · simp [h0', h0]
      · simp only [h0', h0, ↓reduceIte]; norm_num
      · exact False.elim (h0' (PartialRealization.dom_mono hle h0))
      · simp [h0', h0]
    · simp only [Fin.isValue, ↓reduceIte, le_rfl]
  obtain ⟨π_opt, hopt⟩ := exists_isOptimalKnapsackPolicy_of_pos finThreeWitnessFn finThreeWitnessPMF
    hc_pos hc_le
  refine ⟨finThreeWitnessFn, finThreeWitnessPMF, c, b, π_opt, hf_nonneg, hf_sub, ?_, ?_, hc_pos,
    hc_le, hopt, ?_, knapsack_sad_one_tenth_approx hf_nonneg hf_sub hc_pos hc_le hopt⟩
  · -- ¬ IsAdaptiveMonotone
    intro hmono
    have hm := hmono.condMarginal_nonneg (by rw [probConsistent_bot]; exact zero_lt_one) 2
    rw [condMarginal_witness_formula ⊥ (by rw [probConsistent_bot]; exact zero_lt_one)
      (by simp)] at hm
    norm_num at hm
  · -- ¬ IsPointwiseSubmodular
    rw [isPointwiseSubmodular_iff]
    intro hpw
    let φ₀ : Fin 3 → Bool := finThreeOfPair (true, (true, false))
    have hsupp : φ₀ ∈ finThreeWitnessPMF.support := by
      rw [witness_support_mem_iff]; rfl
    have hsub := (hpw φ₀ hsupp).apply ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3))
    have h01_sup : (0 : Fin 3) ∈ ({0} ⊔ {1} : Finset (Fin 3)) ∧
        (1 : Fin 3) ∈ ({0} ⊔ {1} : Finset (Fin 3)) ∧
        (2 : Fin 3) ∉ ({0} ⊔ {1} : Finset (Fin 3)) := by decide
    have h01_inf : (0 : Fin 3) ∉ ({0} ⊓ {1} : Finset (Fin 3)) ∧
        (1 : Fin 3) ∉ ({0} ⊓ {1} : Finset (Fin 3)) ∧
        (2 : Fin 3) ∉ ({0} ⊓ {1} : Finset (Fin 3)) := by decide
    have hval :
        finThreeWitnessFn ({0} ⊔ {1}) φ₀ + finThreeWitnessFn ({0} ⊓ {1}) φ₀ = 7 ∧
        finThreeWitnessFn {0} φ₀ + finThreeWitnessFn {1} φ₀ = 6 := by
      simp only [finThreeWitnessFn, φ₀, finThreeOfPair, h01_sup.1, h01_sup.2.1, h01_sup.2.2,
        h01_inf.1, h01_inf.2.1, h01_inf.2.2, Finset.mem_singleton]
      norm_num
    linarith
  · -- 0 < π_opt.expectedUtility
    have h1_feas :
        IsKnapsackFeasible finThreeWitnessPMF c b (AdaptivePolicy.singleton (0 : Fin 3)) := by
      rw [isKnapsackFeasible_iff]
      intro d hd φ _
      change d ∈ (AdaptivePolicy.ofDet (DetPolicy.singleton (0 : Fin 3))).law.support at hd
      rw [AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      rw [DetPolicy.selectedSet_singleton, Finset.sum_singleton]
      exact hc_le 0
    have h1_val : (AdaptivePolicy.singleton (0 : Fin 3)).expectedUtility
        finThreeWitnessFn finThreeWitnessPMF = 4 := by
      rw [AdaptivePolicy.expectedUtility_singleton, singletonExpected_def, sum_finThree_bool]
      simp only [finThreeWitnessPMF, PMF.ofFintype_apply, finThreeOfPair, ↓reduceIte,
        Bool.true_eq_false, ENNReal.coe_zero, ENNReal.toReal_zero, zero_mul, add_zero,
        ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat, finThreeWitnessFn,
        Finset.mem_singleton]
      norm_num
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (h1_val ▸ hopt.expectedUtility_le h1_feas)

end KnapsackWitness

/-! ### Non-monotone, non-pointwise-submodular $k$-system witness on `Fin 3 × Bool` -/

section KSysWitness

private def ksysWitnessRealization (b : Bool) : Fin 3 → Bool :=
  fun i ↦ if i = 1 then b else false

private lemma ksysWitnessRealization_injective : Function.Injective ksysWitnessRealization := by
  intro b₁ b₂ h
  have h1 := congr_fun h 1
  simpa [ksysWitnessRealization] using h1

private noncomputable def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ ↦ ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    norm_cast
    norm_num)

private noncomputable def ksysWitnessPMF : PMF (Fin 3 → Bool) :=
  uniformBoolPMF.map ksysWitnessRealization

private lemma sum_ksysWitnessPMF_mul (g : (Fin 3 → Bool) → ℝ) :
    ∑ φ : Fin 3 → Bool, (ksysWitnessPMF φ).toReal * g φ =
      (1 / 2 : ℝ) * g (ksysWitnessRealization true) +
        (1 / 2 : ℝ) * g (ksysWitnessRealization false) := by
  have hval : ∀ φ : Fin 3 → Bool, (ksysWitnessPMF φ).toReal =
      ∑ b : Bool, if φ = ksysWitnessRealization b then (1 / 2 : ℝ) else 0 := by
    intro φ
    rw [ksysWitnessPMF, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun b _ ↦ by split_ifs <;> simp [uniformBoolPMF])]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h : φ = ksysWitnessRealization b
    · simp [h, uniformBoolPMF]
    · simp [h]
  simp_rw [hval, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_bool]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_ksysWitnessPMF_ite (P : (Fin 3 → Bool) → Prop) [DecidablePred P]
    (g : (Fin 3 → Bool) → ℝ) :
    (∑ φ : Fin 3 → Bool, if P φ then (ksysWitnessPMF φ).toReal * g φ else 0) =
      (if P (ksysWitnessRealization true) then (1 / 2 : ℝ) * g (ksysWitnessRealization true)
        else 0) +
      (if P (ksysWitnessRealization false) then (1 / 2 : ℝ) * g (ksysWitnessRealization false)
        else 0) := by
  have hcongr : (∑ φ : Fin 3 → Bool, if P φ then (ksysWitnessPMF φ).toReal * g φ else 0) =
      ∑ φ : Fin 3 → Bool, (ksysWitnessPMF φ).toReal * (if P φ then g φ else 0) :=
    Finset.sum_congr rfl fun φ _ ↦ by split_ifs <;> ring
  rw [hcongr, sum_ksysWitnessPMF_mul]
  split_ifs <;> ring

private def ksysWitnessBaseFn (S : Finset (Fin 3)) (b : Bool) : ℝ :=
  if b = true then
    if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then 5
    else if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S then 2
    else 0
  else
    if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then 1
    else if (0 : Fin 3) ∈ S then 4
    else if (1 : Fin 3) ∈ S then 2
    else 0

private def ksysWitnessFn (S : Finset (Fin 3)) (φ : Fin 3 → Bool) : ℝ :=
  ksysWitnessBaseFn S (φ 1) + if (2 : Fin 3) ∈ S then 0 else 1

private lemma consistentWith_ksysWitness_both_of_one_notMem
    {η : PartialRealization (Fin 3) Bool} (h1 : (1 : Fin 3) ∉ η.dom)
    {b₀ : Bool} (hc : η.ConsistentWith (ksysWitnessRealization b₀)) (b : Bool) :
    η.ConsistentWith (ksysWitnessRealization b) := by
  intro x
  have hx1 : x.1 ≠ 1 := fun h ↦ h1 (h ▸ x.2)
  exact (hc x).trans (by simp [ksysWitnessRealization, hx1])

private lemma not_consistentWith_ksysWitness_neg_of_one_mem
    {η : PartialRealization (Fin 3) Bool} (h1 : (1 : Fin 3) ∈ η.dom)
    {b₀ : Bool} (hc : η.ConsistentWith (ksysWitnessRealization b₀)) :
    ¬ η.ConsistentWith (ksysWitnessRealization (!b₀)) := by
  intro hc'
  have h1_eq := (hc ⟨1, h1⟩).symm.trans (hc' ⟨1, h1⟩)
  simp [ksysWitnessRealization] at h1_eq

private lemma condMarginal_ksysWitness_two {η : PartialRealization (Fin 3) Bool}
    (hpos : 0 < probConsistent ksysWitnessPMF η) (h2 : (2 : Fin 3) ∉ η.dom) :
    condMarginal ksysWitnessFn ksysWitnessPMF 2 η = -1 := by
  have hstep : ∀ φ : Fin 3 → Bool,
      ksysWitnessFn (insert 2 η.dom) φ - ksysWitnessFn η.dom φ = -1 := fun φ ↦ by
    have hbase : ksysWitnessBaseFn (insert 2 η.dom) (φ 1) = ksysWitnessBaseFn η.dom (φ 1) := by
      simp [ksysWitnessBaseFn]
    simp [ksysWitnessFn, hbase, h2]
  rw [condMarginal_def]
  simp_rw [hstep, mul_neg, mul_one]
  have hneg : (∑ φ : Fin 3 → Bool,
      if η.ConsistentWith φ then -(ksysWitnessPMF φ).toReal else 0) =
      -probConsistent ksysWitnessPMF η := by
    rw [probConsistent_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun φ _ ↦ by split_ifs <;> ring
  rw [hneg, neg_div, div_self hpos.ne']

private lemma condMarginal_ksysWitness_one {η : PartialRealization (Fin 3) Bool}
    (h1 : (1 : Fin 3) ∉ η.dom) {b₀ : Bool}
    (hc : η.ConsistentWith (ksysWitnessRealization b₀)) :
    condMarginal ksysWitnessFn ksysWitnessPMF 1 η =
      if (0 : Fin 3) ∈ η.dom then 0 else 2 := by
  have hct := consistentWith_ksysWitness_both_of_one_notMem h1 hc true
  have hcf := consistentWith_ksysWitness_both_of_one_notMem h1 hc false
  have hp : probConsistent ksysWitnessPMF η = 1 := by
    rw [probConsistent_def]
    have h := sum_ksysWitnessPMF_ite (fun φ ↦ η.ConsistentWith φ) (fun _ ↦ 1)
    simp only [mul_one, hct, hcf, ↓reduceIte] at h
    linarith
  rw [condMarginal_def, hp, div_one,
    sum_ksysWitnessPMF_ite (fun φ ↦ η.ConsistentWith φ)
      (fun φ ↦ ksysWitnessFn (insert 1 η.dom) φ - ksysWitnessFn η.dom φ)]
  simp only [hct, hcf, ↓reduceIte]
  by_cases h0 : (0 : Fin 3) ∈ η.dom <;> by_cases h2 : (2 : Fin 3) ∈ η.dom <;>
    { simp [ksysWitnessFn, ksysWitnessBaseFn, ksysWitnessRealization, h0, h1, h2]
      norm_num }

private lemma condMarginal_ksysWitness_zero_of_one_notMem {η : PartialRealization (Fin 3) Bool}
    (h0 : (0 : Fin 3) ∉ η.dom) (h1 : (1 : Fin 3) ∉ η.dom) {b₀ : Bool}
    (hc : η.ConsistentWith (ksysWitnessRealization b₀)) :
    condMarginal ksysWitnessFn ksysWitnessPMF 0 η = 3 := by
  have hct := consistentWith_ksysWitness_both_of_one_notMem h1 hc true
  have hcf := consistentWith_ksysWitness_both_of_one_notMem h1 hc false
  have hp : probConsistent ksysWitnessPMF η = 1 := by
    rw [probConsistent_def]
    have h := sum_ksysWitnessPMF_ite (fun φ ↦ η.ConsistentWith φ) (fun _ ↦ 1)
    simp only [mul_one, hct, hcf, ↓reduceIte] at h
    linarith
  rw [condMarginal_def, hp, div_one,
    sum_ksysWitnessPMF_ite (fun φ ↦ η.ConsistentWith φ)
      (fun φ ↦ ksysWitnessFn (insert 0 η.dom) φ - ksysWitnessFn η.dom φ)]
  simp only [hct, hcf, ↓reduceIte]
  by_cases h2 : (2 : Fin 3) ∈ η.dom <;>
    { simp [ksysWitnessFn, ksysWitnessBaseFn, ksysWitnessRealization, h0, h1, h2]
      norm_num }

private lemma condMarginal_ksysWitness_zero_of_one_mem {η : PartialRealization (Fin 3) Bool}
    (h0 : (0 : Fin 3) ∉ η.dom) (h1 : (1 : Fin 3) ∈ η.dom) {b₀ : Bool}
    (hc : η.ConsistentWith (ksysWitnessRealization b₀)) :
    condMarginal ksysWitnessFn ksysWitnessPMF 0 η = if b₀ then 3 else -1 := by
  have hneg := not_consistentWith_ksysWitness_neg_of_one_mem h1 hc
  cases b₀
  · simp only [Bool.not_false] at hneg
    have hp : probConsistent ksysWitnessPMF η = 1 / 2 := by
      rw [probConsistent_def]
      have h := sum_ksysWitnessPMF_ite (fun φ ↦ η.ConsistentWith φ) (fun _ ↦ 1)
      simp only [mul_one, hneg, hc, ↓reduceIte] at h
      linarith
    rw [condMarginal_def, hp,
      sum_ksysWitnessPMF_ite (fun φ ↦ η.ConsistentWith φ)
        (fun φ ↦ ksysWitnessFn (insert 0 η.dom) φ - ksysWitnessFn η.dom φ)]
    simp only [hneg, hc, ↓reduceIte]
    by_cases h2 : (2 : Fin 3) ∈ η.dom <;>
      { simp [ksysWitnessFn, ksysWitnessBaseFn, ksysWitnessRealization, h0, h1, h2]
        norm_num }
  · simp only [Bool.not_true] at hneg
    have hp : probConsistent ksysWitnessPMF η = 1 / 2 := by
      rw [probConsistent_def]
      have h := sum_ksysWitnessPMF_ite (fun φ ↦ η.ConsistentWith φ) (fun _ ↦ 1)
      simp only [mul_one, hc, hneg, ↓reduceIte] at h
      linarith
    rw [condMarginal_def, hp,
      sum_ksysWitnessPMF_ite (fun φ ↦ η.ConsistentWith φ)
        (fun φ ↦ ksysWitnessFn (insert 0 η.dom) φ - ksysWitnessFn η.dom φ)]
    simp only [hc, hneg, ↓reduceIte]
    by_cases h2 : (2 : Fin 3) ∈ η.dom <;>
      { simp [ksysWitnessFn, ksysWitnessBaseFn, ksysWitnessRealization, h0, h1, h2]
        norm_num }

/-- **Intended-Domain Non-Vacuity Witness on `Fin 3`**: over the non-matroid `2`-bounded
independence family `starTwoFamilyFinThree` (`IsKIndepFamily 2` and `¬ IsKIndepFamily 1`), there
exist a nonnegative objective `f`, a prior `p`, and an optimal feasible policy `π_opt` with
`0 < π_opt.expectedUtility f p` such that `(f, p)` is adaptive submodular while failing both
adaptive monotonicity and pointwise submodularity, and `ksysSAGPolicy` achieves at least
`(1 / 8) * π_opt.expectedUtility f p`. -/
theorem exists_nonmonotone_nonpointwise_ksys_witness :
    ∃ (f : Finset (Fin 3) → (Fin 3 → Bool) → ℝ) (p : PMF (Fin 3 → Bool))
      (π_opt : AdaptivePolicy (Fin 3) Bool),
      IsKIndepFamily 2 starTwoFamilyFinThree ∧
      ¬ IsKIndepFamily 1 starTwoFamilyFinThree ∧
      (∀ S φ, 0 ≤ f S φ) ∧
      IsAdaptiveSubmodular f p ∧
      ¬ IsAdaptiveMonotone f p ∧
      ¬ IsPointwiseSubmodular f p ∧
      IsOptimalKSysPolicy starTwoFamilyFinThree f p π_opt ∧
      0 < π_opt.expectedUtility f p ∧
      (1 / 8 : ℝ) * π_opt.expectedUtility f p ≤
        (ksysSAGPolicy f p starTwoFamilyFinThree (1 / 2) (1 / 2)).expectedUtility f p := by
  obtain ⟨π_opt, hopt⟩ :=
    exists_isOptimalKSysPolicy isKIndepFamily_two_starTwoFamilyFinThree
      ksysWitnessFn ksysWitnessPMF
  have hf_nonneg : ∀ S φ, 0 ≤ ksysWitnessFn S φ := by
    intro S φ
    dsimp only [ksysWitnessFn, ksysWitnessBaseFn]
    split_ifs <;> norm_num
  have hf_sub : IsAdaptiveSubmodular ksysWitnessFn ksysWitnessPMF := by
    intro ψ ψ' hle hpos e he
    have he_ψ : e ∉ ψ.dom := fun h ↦ he (PartialRealization.dom_mono hle h)
    have hpos_ψ : 0 < probConsistent ksysWitnessPMF ψ :=
      hpos.trans_le (probConsistent_anti ksysWitnessPMF hle)
    rcases probConsistent_pos_iff.mp hpos with ⟨φ, hφ, hc'⟩
    simp only [ksysWitnessPMF, PMF.mem_support_map_iff] at hφ
    rcases hφ with ⟨b₀, _, rfl⟩
    have hc : ψ.ConsistentWith (ksysWitnessRealization b₀) := hc'.of_le hle
    have he3 : e = 0 ∨ e = 1 ∨ e = 2 := by
      match e with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
      | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
    rcases he3 with rfl | rfl | rfl
    · by_cases h1 : (1 : Fin 3) ∈ ψ.dom
      · have h1' : (1 : Fin 3) ∈ ψ'.dom := PartialRealization.dom_mono hle h1
        rw [condMarginal_ksysWitness_zero_of_one_mem he h1' hc',
          condMarginal_ksysWitness_zero_of_one_mem he_ψ h1 hc]
      · rw [condMarginal_ksysWitness_zero_of_one_notMem he_ψ h1 hc]
        by_cases h1' : (1 : Fin 3) ∈ ψ'.dom
        · rw [condMarginal_ksysWitness_zero_of_one_mem he h1' hc']
          cases b₀ <;> norm_num
        · rw [condMarginal_ksysWitness_zero_of_one_notMem he h1' hc']
    · rw [condMarginal_ksysWitness_one he hc', condMarginal_ksysWitness_one he_ψ hc]
      by_cases h0 : (0 : Fin 3) ∈ ψ.dom
      · have h0' : (0 : Fin 3) ∈ ψ'.dom := PartialRealization.dom_mono hle h0
        simp [h0, h0']
      · split_ifs <;> norm_num
    · rw [condMarginal_ksysWitness_two hpos he, condMarginal_ksysWitness_two hpos_ψ he_ψ]
  have hnot_mono : ¬ IsAdaptiveMonotone ksysWitnessFn ksysWitnessPMF := by
    intro hmono
    have hbot_pos : 0 < probConsistent ksysWitnessPMF ⊥ := by simp
    have hge := hmono.condMarginal_nonneg hbot_pos 2
    have heq := condMarginal_ksysWitness_two hbot_pos
      (by simp : (2 : Fin 3) ∉ (⊥ : PartialRealization _ _).dom)
    linarith
  have hnot_pw : ¬ IsPointwiseSubmodular ksysWitnessFn ksysWitnessPMF := by
    rw [isPointwiseSubmodular_iff]
    intro hpw
    have hsupp : ksysWitnessRealization true ∈ ksysWitnessPMF.support := by
      simp [ksysWitnessPMF, uniformBoolPMF]
    have hsub := (hpw _ hsupp).apply ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3))
    have hunion : (0 : Fin 3) ∈ ({0} ⊔ {1} : Finset (Fin 3)) ∧
        (1 : Fin 3) ∈ ({0} ⊔ {1} : Finset (Fin 3)) ∧
        (2 : Fin 3) ∉ ({0} ⊔ {1} : Finset (Fin 3)) := by decide
    have hinter : (0 : Fin 3) ∉ ({0} ⊓ {1} : Finset (Fin 3)) ∧
        (1 : Fin 3) ∉ ({0} ⊓ {1} : Finset (Fin 3)) ∧
        (2 : Fin 3) ∉ ({0} ⊓ {1} : Finset (Fin 3)) := by decide
    have hs0 : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)) ∧ (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) ∧
        (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
    have hs1 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) ∧ (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) ∧
        (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
    simp only [ksysWitnessFn, ksysWitnessBaseFn, ksysWitnessRealization,
      hunion.1, hunion.2.1, hunion.2.2, hinter.1, hinter.2.1, hinter.2.2,
      hs0.1, hs0.2.1, hs0.2.2, hs1.1, hs1.2.1, hs1.2.2, ↓reduceIte] at hsub
    norm_num at hsub
  have hdone_feas :
      IsKSysFeasible starTwoFamilyFinThree ksysWitnessPMF
        (AdaptivePolicy.ofDet DetPolicy.done) := by
    rw [isKSysFeasible_iff, AdaptivePolicy.isFeasiblePolicy_iff]
    intro d hd φ _
    rw [AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    simp [isHereditaryFamily_starTwoFamilyFinThree.empty_mem]
  have hopt_pos : 0 < π_opt.expectedUtility ksysWitnessFn ksysWitnessPMF := by
    have hle := hopt.expectedUtility_le hdone_feas
    rw [AdaptivePolicy.expectedUtility_ofDet] at hle
    simp only [DetPolicy.selectedSet_done] at hle
    rw [sum_ksysWitnessPMF_mul] at hle
    simp only [ksysWitnessFn, ksysWitnessBaseFn, Finset.notMem_empty, false_and, or_self,
      ↓reduceIte, ite_self] at hle
    linarith
  have happrox : (1 / 8 : ℝ) * π_opt.expectedUtility ksysWitnessFn ksysWitnessPMF ≤
      (ksysSAGPolicy ksysWitnessFn ksysWitnessPMF starTwoFamilyFinThree
        (1 / 2) (1 / 2)).expectedUtility ksysWitnessFn ksysWitnessPMF := by
    have h := ksys_sag_approx isKIndepFamily_two_starTwoFamilyFinThree hf_nonneg hf_sub hopt
    norm_num at h
    exact h
  exact ⟨ksysWitnessFn, ksysWitnessPMF, π_opt, isKIndepFamily_two_starTwoFamilyFinThree,
    not_isKIndepFamily_one_starTwoFamilyFinThree, hf_nonneg, hf_sub, hnot_mono, hnot_pw,
    hopt, hopt_pos, happrox⟩

end KSysWitness

end Papers.arxiv_2104_04853
