module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov and Gautam Prakriya, "Direct
   Sum and Partitionability Testing over General Groups", lipics-icalp-2021-33, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2021.33. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_33.AdditivePartition
public import Papers.lipics_icalp_2021_33.BooleanDirectSum
public import Papers.lipics_icalp_2021_33.ChannelHypercontractivity
public import Papers.lipics_icalp_2021_33.DirectSum
public import Papers.lipics_icalp_2021_33.ProductPartitionTest
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Joint Non-Vacuity Witnesses

This module instantiates the main theorems of the formalization (**Theorem 1**, **Proposition 5**,
**Theorem 2**, **Theorem 3**, and **Theorem 15**) on concrete, non-degenerate intended-domain
objects (`Fin 3`, non-uniform biased product distribution `biasedBoolPMF`, non-binary abelian group
`ZMod 3`, `k = 2`), verifying that all hypotheses are jointly satisfiable and non-vacuous.
-/

public section

namespace Papers.lipics_icalp_2021_33

open Finset
open scoped BigOperators

section NonVacuityWitnesses

/-- A non-uniform Bernoulli(`1/3`) distribution on `Bool`: `P(true) = 1/3`, `P(false) = 2/3`. -/
noncomputable def biasedBoolPMF : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then (1 / 3 : ℝ) else 2 / 3)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

theorem biasedBoolPMF_apply_toReal (b : Bool) :
    (biasedBoolPMF b).toReal = if b then (1 / 3 : ℝ) else 2 / 3 := by
  simp only [biasedBoolPMF, PMF.ofFintype_apply]
  split_ifs <;> exact ENNReal.toReal_ofReal (by norm_num)

theorem biasedBoolPMF_apply_pos (b : Bool) : 0 < (biasedBoolPMF b).toReal := by
  rw [biasedBoolPMF_apply_toReal]
  split_ifs <;> norm_num

private theorem pi_biasedBoolPMF_pos (x : Fin 3 → Bool) :
    0 < (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ biasedBoolPMF) x).toReal := by
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  exact Finset.prod_pos fun i _ ↦ biasedBoolPMF_apply_pos (x i)

private theorem probDist_pos_of_ne {β : Type*}
    (f g : (Fin 3 → Bool) → β) (hne : f ≠ g) :
    0 < probDist (fun _ : Fin 3 ↦ biasedBoolPMF) f g := by
  classical
  have hex : ∃ x : Fin 3 → Bool, f x ≠ g x := Function.ne_iff.mp hne
  rcases hex with ⟨x₀, hx₀⟩
  rw [probDist_eq]
  have hle : (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ biasedBoolPMF) x₀).toReal ≤
      ∑ x : Fin 3 → Bool,
        if f x ≠ g x then (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ biasedBoolPMF) x).toReal
        else 0 := by
    have hterm :
        (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ biasedBoolPMF) x₀).toReal =
          if f x₀ ≠ g x₀ then
            (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ biasedBoolPMF) x₀).toReal
          else 0 := by
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx₀)]
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun x : Fin 3 → Bool ↦
        if f x ≠ g x then (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ biasedBoolPMF) x).toReal
        else 0)
      (fun x _ ↦ by split_ifs <;> positivity) (mem_univ x₀)
  linarith [pi_biasedBoolPMF_pos x₀]

/-- Joint non-vacuity witness for **Theorem 1** (`theorem1_direct_sum`) and **Proposition 5**
(`proposition5_bool_soundness`) on `Fin 3 → Bool → ZMod 3` under the non-uniform product measure
`biasedBoolPMF^⊗3`: exhibits both a non-constant direct sum (`rejectProb = 0`) and a non-direct
sum (`0 < directSumDist`, `0 < directSumRejectProb`). -/
theorem witness_theorem1_and_proposition5 :
    let μ : Fin 3 → PMF Bool := fun _ ↦ biasedBoolPMF
    ∃ (f₁ f₂ : (Fin 3 → Bool) → ZMod 3),
      IsDirectSum f₁ ∧ directSumRejectProb μ f₁ = 0 ∧
      ¬ IsDirectSum f₂ ∧ 0 < directSumDist μ f₂ ∧
      directSumSoundnessConst * directSumDist μ f₂ ≤ directSumRejectProb μ f₂ ∧
      0 < boolDirectSumDist f₂ ∧
      min (boolDirectSumDist f₂ / 4) boolSoundnessEta ≤ boolRejectProb f₂ := by
  intro μ
  let f₁ : (Fin 3 → Bool) → ZMod 3 := fun x ↦
    (if x 0 then (1 : ZMod 3) else 0) + (if x 1 then 2 else 0) + (if x 2 then 1 else 0)
  let f₂ : (Fin 3 → Bool) → ZMod 3 := fun x ↦ if x 0 = true ∧ x 1 = true then 1 else 0
  have hf₁ : IsDirectSum f₁ := by
    rw [isDirectSum_iff_diffOpBool_eq_zero]
    intro σ x y
    simp only [diffOpBool_eq, f₁, mixBool_apply]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;>
      simp only [↓reduceIte, Bool.false_eq_true] <;> ring
  have hf₂_not : ¬ IsDirectSum f₂ := by
    intro h
    have hz := diffOpBool_eq_zero_of_isDirectSum h
      (fun i : Fin 3 ↦ decide (i = 0))
      (fun i : Fin 3 ↦ decide (i = 0 ∨ i = 1))
      (fun _ : Fin 3 ↦ false)
    simp only [diffOpBool_eq, f₂, mixBool_apply] at hz
    revert hz
    decide
  have hdist_pos : 0 < directSumDist μ f₂ := by
    rcases exists_isDirectSum_probDist_eq μ f₂ with ⟨g, hg, heq⟩
    rw [← heq]
    have hne : f₂ ≠ g := fun h ↦ hf₂_not (h ▸ hg)
    exact probDist_pos_of_ne f₂ g hne
  have hbdist_pos : 0 < boolDirectSumDist f₂ := by
    rw [boolDirectSumDist_eq_directSumDist_uniform]
    rcases exists_isDirectSum_probDist_eq (fun _ : Fin 3 ↦ uniformBoolPMF) f₂ with ⟨g, hg, heq⟩
    rw [← heq]
    have hne : f₂ ≠ g := fun h ↦ hf₂_not (h ▸ hg)
    rcases Function.ne_iff.mp hne with ⟨x₀, hx₀⟩
    rw [probDist_eq]
    have hpos_x0 : 0 < (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ uniformBoolPMF) x₀).toReal := by
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      exact Finset.prod_pos fun _ _ ↦ by
        simp only [uniformBoolPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        norm_num
    have hle : (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ uniformBoolPMF) x₀).toReal ≤
        ∑ x : Fin 3 → Bool,
          if f₂ x ≠ g x then
            (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ uniformBoolPMF) x).toReal
          else 0 := by
      have hterm :
          (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ uniformBoolPMF) x₀).toReal =
            if f₂ x₀ ≠ g x₀ then
              (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ uniformBoolPMF) x₀).toReal
            else 0 := by
        rw [ite_eq_left_of_eq_true _ _ (eq_true hx₀)]
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun x : Fin 3 → Bool ↦
          if f₂ x ≠ g x then
            (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ uniformBoolPMF) x).toReal
          else 0)
        (fun x _ ↦ by split_ifs <;> positivity) (mem_univ x₀)
    linarith
  exact ⟨f₁, f₂, hf₁, directSumRejectProb_eq_zero_of_isDirectSum μ hf₁, hf₂_not, hdist_pos,
    theorem1_direct_sum μ f₂, hbdist_pos, proposition5_bool_soundness f₂⟩

private theorem pi_biasedBoolPMF_ge (x : Fin 3 → Bool) :
    (1 / 3 : ℝ) ^ 3 ≤ (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ biasedBoolPMF) x).toReal := by
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Fin.prod_univ_three]
  have hge : ∀ b : Bool, (1 / 3 : ℝ) ≤ (biasedBoolPMF b).toReal := fun b ↦ by
    rw [biasedBoolPMF_apply_toReal]
    split_ifs <;> norm_num
  have h0 := hge (x 0)
  have h1 := hge (x 1)
  have h2 := hge (x 2)
  have h01 : (1 / 3 : ℝ) * (1 / 3) ≤ (biasedBoolPMF (x 0)).toReal * (biasedBoolPMF (x 1)).toReal :=
    mul_le_mul h0 h1 (by norm_num) (by linarith)
  have h012 :
      (1 / 3 : ℝ) * (1 / 3) * (1 / 3) ≤
        (biasedBoolPMF (x 0)).toReal * (biasedBoolPMF (x 1)).toReal *
          (biasedBoolPMF (x 2)).toReal :=
    mul_le_mul h01 h2 (by norm_num) (by linarith)
  linarith

private theorem probDist_ge_pmin_of_ne {β : Type*}
    (f g : (Fin 3 → Bool) → β) (hne : f ≠ g) :
    (1 / 3 : ℝ) ^ 3 ≤ probDist (fun _ : Fin 3 ↦ biasedBoolPMF) f g := by
  classical
  rcases Function.ne_iff.mp hne with ⟨x₀, hx₀⟩
  rw [probDist_eq]
  have hle : (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ biasedBoolPMF) x₀).toReal ≤
      ∑ x : Fin 3 → Bool,
        if f x ≠ g x then (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ biasedBoolPMF) x).toReal
        else 0 := by
    have hterm : (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ biasedBoolPMF) x₀).toReal =
        if f x₀ ≠ g x₀ then
          (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ biasedBoolPMF) x₀).toReal
        else 0 := by
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx₀)]
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun x : Fin 3 → Bool ↦
        if f x ≠ g x then (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ biasedBoolPMF) x).toReal
        else 0)
      (fun x _ ↦ by split_ifs <;> positivity) (mem_univ x₀)
  linarith [pi_biasedBoolPMF_ge x₀]

/-- Joint non-vacuity witness for **Theorem 2** (`theorem2_additive_partition`) on
`Fin 3 → Bool → ZMod 3` with `k = 2` and non-uniform `biasedBoolPMF`: exhibits a genuinely
`2`-`⊕`-partitionable (non-direct-sum) function accepted with probability `1` and a non-`2`-`⊕`-
partitionable function rejected with probability at least `2 / 3`. -/
theorem witness_theorem2_additive_partition :
    let μ : Fin 3 → PMF Bool := fun _ ↦ biasedBoolPMF
    ∃ (f₁ f₂ : (Fin 3 → Bool) → ZMod 3) (ε : ℝ),
      0 < ε ∧ ε ≤ 1 ∧
      IsAddPartitionable 2 f₁ ∧ ¬ IsDirectSum f₁ ∧
      alg3RejectProb 2 (by omega) μ f₁ (alg3Budget 3 2 ε) (singletonPartition (Fin 3)) = 0 ∧
      ¬ IsAddPartitionable 2 f₂ ∧ ε ≤ addPartitionDist 2 μ f₂ ∧
      (2 / 3 : ℝ) ≤
        alg3RejectProb 2 (by omega) μ f₂ (alg3Budget 3 2 ε) (singletonPartition (Fin 3)) := by
  intro μ
  let f₁ : (Fin 3 → Bool) → ZMod 3 := fun x ↦
    (if x 0 = true ∧ x 1 = true then (1 : ZMod 3) else 0) + (if x 2 = true then 2 else 0)
  let f₂ : (Fin 3 → Bool) → ZMod 3 := fun x ↦
    if x 0 = true ∧ x 1 = true ∧ x 2 = true then (1 : ZMod 3) else 0
  let P₀ : FinPartitionK (Fin 3) 2 :=
    { parts := fun j ↦ if j = 0 then {0, 1} else {2}
      nonempty := fun j ↦ by fin_cases j <;> decide
      disjoint := fun j₁ j₂ hne ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp_all
      cover := fun i ↦ by
        fin_cases i
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩ }
  have hf₁_part : IsAddPartitionable 2 f₁ := by
    rw [isAddPartitionable_iff]
    refine ⟨P₀, ?_⟩
    rw [isAddPartitionableWith_iff]
    refine ⟨fun j z ↦
      if hj : j = 0 then
        if z ⟨0, by simp [P₀, hj]⟩ = true ∧ z ⟨1, by simp [P₀, hj]⟩ = true then 1 else 0
      else
        if z ⟨2, by
            have hj1 : j ≠ 0 := hj
            simp [P₀, hj1]⟩ = true then 2 else 0, fun x ↦ ?_⟩
    rw [Fin.sum_univ_two]
    simp [f₁]
  have hf₁_not_ds : ¬ IsDirectSum f₁ := by
    intro h
    have hz := diffOpBool_eq_zero_of_isDirectSum h
      (fun i : Fin 3 ↦ decide (i = 0))
      (fun i : Fin 3 ↦ decide (i = 0 ∨ i = 1))
      (fun _ : Fin 3 ↦ false)
    simp only [diffOpBool_eq, f₁, mixBool_apply] at hz
    revert hz
    decide
  have hf₂_not_part : ¬ IsAddPartitionable 2 f₂ := by
    intro h
    rcases (isAddPartitionable_iff 2 f₂).mp h with ⟨R, hR⟩
    have hpair : ∃ a b : Fin 3, a ≠ b ∧ partIdx R a ≠ partIdx R b := by
      have h0 := R.nonempty 0
      have h1 := R.nonempty 1
      rcases h0 with ⟨a, ha⟩
      rcases h1 with ⟨b, hb⟩
      have hpa : partIdx R a = 0 := (partIdx_eq_iff R).mpr ha
      have hpb : partIdx R b = 1 := (partIdx_eq_iff R).mpr hb
      refine ⟨a, b, fun hab ↦ ?_, by rw [hpa, hpb]; decide⟩
      rw [hab] at hpa
      exact (by decide : (0 : Fin 2) ≠ 1) (hpa.symm.trans hpb)
    rcases hpair with ⟨a, b, hab, hRne⟩
    have hzero := diffOp_singleton_eq_zero_of_partIdx_ne hR hRne
      (fun _ : Fin 3 ↦ true) (fun i : Fin 3 ↦ decide (i ≠ a ∧ i ≠ b))
    have hne : diffOp f₂ {a} {b} (fun _ : Fin 3 ↦ true)
        (fun i : Fin 3 ↦ decide (i ≠ a ∧ i ≠ b)) ≠ 0 := by
      fin_cases a <;> fin_cases b <;>
        simp_all [diffOp_eq, f₂]
    exact hne hzero
  let pmin : ℝ := (1 / 3 : ℝ) ^ 3
  have hpmin_pos : 0 < pmin := by positivity
  have hpmin_le1 : pmin ≤ 1 := by dsimp only [pmin]; norm_num
  have hfar : pmin ≤ addPartitionDist 2 μ f₂ :=
    le_addPartitionDist 2 μ f₂ ⟨f₁, hf₁_part⟩ fun g hg ↦
      probDist_ge_pmin_of_ne f₂ g fun h ↦ hf₂_not_part (h ▸ hg)
  have hthm := theorem2_additive_partition (ι := Fin 3) (D := fun _ ↦ Bool) (G := ZMod 3)
    2 (by omega) μ hpmin_pos hpmin_le1
  have hcard3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  refine ⟨f₁, f₂, pmin, hpmin_pos, hpmin_le1, hf₁_part, hf₁_not_ds, ?_, hf₂_not_part, hfar, ?_⟩
  · simpa [hcard3] using hthm.2.1 f₁ hf₁_part
  · simpa [hcard3] using hthm.2.2 f₂ hfar

/-- Joint non-vacuity witness for **Theorem 3** (`theorem3`) on `Fin 3 → Bool → (Fin 2 → ZMod 3)`
under the non-uniform product measure `biasedBoolPMF^⊗3`. -/
theorem witness_theorem3_product_partition :
    let μ : Fin 3 → PMF Bool := fun _ ↦ biasedBoolPMF
    ∃ (f₁ f₂ : (Fin 3 → Bool) → (Fin 2 → ZMod 3)) (ε : ℝ),
      0 < ε ∧ ε ≤ 1 ∧
      IsProdPartitionable 2 f₁ ∧
      prodPartTestRejectProb μ ε f₁ = 0 ∧
      ¬ IsProdPartitionable 2 f₂ ∧ ε ≤ prodPartitionDist 2 μ f₂ ∧
      (2 / 3 : ℝ) ≤ prodPartTestRejectProb μ ε f₂ := by
  intro μ
  let f₁ : (Fin 3 → Bool) → (Fin 2 → ZMod 3) := fun x j ↦
    if j = 0 then (if x 0 = true ∧ x 1 = true then 1 else 0)
    else (if x 2 = true then 2 else 0)
  let f₂ : (Fin 3 → Bool) → (Fin 2 → ZMod 3) := fun x _ ↦
    if x 0 = true then 1 else 0
  have hf₁_part : IsProdPartitionable 2 f₁ := by
    rw [isProdPartitionable_iff]
    refine ⟨fun i ↦ if i = 2 then 1 else 0, ?_⟩
    rw [isProdPartitionableWith_iff]
    refine ⟨fun j z ↦
      if hj : j = 0 then
        if z ⟨0, by simp [hj]⟩ = true ∧ z ⟨1, by simp [hj]⟩ = true then 1 else 0
      else
        if z ⟨2, by
            have hj1 : j = 1 := by fin_cases j <;> simp_all
            simp [hj1]⟩ = true then 2 else 0, fun x j ↦ ?_⟩
    fin_cases j <;> simp [f₁]
  have hf₂_not_part : ¬ IsProdPartitionable 2 f₂ := by
    intro h
    rcases (isProdPartitionable_iff 2 f₂).mp h with ⟨assign, hassign⟩
    rcases (isProdPartitionableWith_iff assign f₂).mp hassign with ⟨g, hg⟩
    let j : Fin 2 := if assign 0 = 0 then 1 else 0
    have hj : assign 0 ≠ j := by
      dsimp only [j]
      split_ifs with h0
      · rw [h0]; decide
      · exact h0
    let x₁ : Fin 3 → Bool := fun i ↦ decide (i = 0)
    let x₂ : Fin 3 → Bool := fun _ ↦ false
    have hsub : (fun i : {i : Fin 3 // assign i = j} ↦ x₁ i.1) =
        (fun i : {i : Fin 3 // assign i = j} ↦ x₂ i.1) := by
      funext ⟨i, hi⟩
      have hi0 : i ≠ 0 := fun h0 ↦ hj (h0 ▸ hi)
      simp [x₁, x₂, hi0]
    have heq : f₂ x₁ j = f₂ x₂ j := by
      rw [hg x₁ j, hg x₂ j, hsub]
    simp [f₂, x₁, x₂] at heq
  let pmin : ℝ := (1 / 3 : ℝ) ^ 3
  have hpmin_pos : 0 < pmin := by positivity
  have hpmin_le1 : pmin ≤ 1 := by dsimp only [pmin]; norm_num
  have hfar : pmin ≤ prodPartitionDist 2 μ f₂ :=
    le_prodPartitionDist 2 μ f₂ ⟨f₁, hf₁_part⟩ fun g hg ↦
      probDist_ge_pmin_of_ne f₂ g fun h ↦ hf₂_not_part (h ▸ hg)
  have hthm := theorem3 (ι := Fin 3) (D := fun _ ↦ Bool) (R := ZMod 3) (k := 2)
    (by omega) μ hpmin_pos hpmin_le1
  exact ⟨f₁, f₂, pmin, hpmin_pos, hpmin_le1, hf₁_part, hthm.1 f₁ hf₁_part,
    hf₂_not_part, hfar, hthm.2.1 f₂ hfar⟩

/-- Joint non-vacuity witness for **Theorem 15** (`becChannel_isHypercontractive`) at `e = 1/4`,
`p = 2`, `q = 7/4`, alongside the sharpness counterexample
`becChannel_not_hypercontractive_nine_tenths`. -/
theorem witness_theorem15_bec :
    IsHypercontractive (becChannel (1 / 4) (by norm_num) (by norm_num)) 2 (7 / 4) ∧
    ¬ IsHypercontractive (becChannel (9 / 10) (by norm_num) (by norm_num)) 2 (11 / 10) :=
  ⟨becChannel_isHypercontractive (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
   becChannel_not_hypercontractive_nine_tenths⟩

end NonVacuityWitnesses

end Papers.lipics_icalp_2021_33
