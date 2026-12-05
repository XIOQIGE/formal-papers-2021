module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.Defs
public import Papers.arxiv_2112_10199.PTAS
public import Papers.arxiv_2112_10199.PMeanPTAS
public import Papers.arxiv_2112_10199.KAryExact
public import Papers.arxiv_2112_10199.Fairness
public import Papers.arxiv_2112_10199.BlossomDefs
public import Papers.arxiv_2112_10199.Blossom
public import Papers.arxiv_2112_10199.TwoValuable
public import Papers.arxiv_2112_10199.FPTAS
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Constructs concrete, non-degenerate (`n ≥ 2`, `m ≥ 3`, asymmetric weights, strictly positive
optimal welfare) instances jointly satisfying all hypotheses of every headline theorem in
`arXiv:2112.10199` (Theorems 1–6) and Edmonds' weighted blossom subroutine.

## Main results

* `Papers.arxiv_2112_10199.witness_ptas_and_fair`: joint witness for Theorems 1 and 4.
* `Papers.arxiv_2112_10199.witness_pMean_ptas`: joint witness for Theorem 2 (`p = -1, 0, 2`).
* `Papers.arxiv_2112_10199.witness_mnw_kary`: joint witness for Theorem 3 (`2`-ary instance).
* `Papers.arxiv_2112_10199.witness_two_valuable`: joint non-additive witness for Theorem 5.
* `Papers.arxiv_2112_10199.witness_fptas`: joint non-identical witness for Theorem 6.
* `Papers.arxiv_2112_10199.witness_blossom`: non-bipartite `K₃` witness for Edmonds' blossom.
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-- For a 2-agent, 3-good instance, assigning good `0` to agent `0` and goods `{1, 2}` to agent `1`
gives strictly positive Nash welfare whenever both bundles have strictly positive value. -/
private theorem nashWelfare_pos_of_two_three (I : WeightedInstance 2 3)
    (h0 : 0 < I.val.val 0 {0}) (h1 : 0 < I.val.val 1 {1, 2}) :
    0 < I.nashWelfare (BundleAllocation.ofAssignment (![0, 1, 1] : Fin 3 → Fin 2)) := by
  rw [I.nashWelfare_pos_iff]
  refine ⟨by omega, fun i => ?_⟩
  match i with
  | 0 =>
    have hb : (BundleAllocation.ofAssignment (![0, 1, 1] : Fin 3 → Fin 2)).bundle 0 = {0} := by
      decide
    rw [hb]; exact h0
  | 1 =>
    have hb : (BundleAllocation.ofAssignment (![0, 1, 1] : Fin 3 → Fin 2)).bundle 1 = {1, 2} := by
      decide
    rw [hb]; exact h1

/-- Joint non-degenerate witness for **Theorem 1 (`theorem_ptas`)** and **Theorem 4
(`theorem_ptas_fair`)** on 2 asymmetric agents (`η = (1, 2)`) and 3 goods (`u = (2, 3, 5)`) at
`ε = 1/2`, certifying strictly positive Nash welfare, `(1 - ε)`-optimality, and `wwEF1`. -/
theorem witness_ptas_and_fair :
    ∃ (I : WeightedInstance 2 3),
      I.IsIdentical ∧ I.IsAdditive ∧ I.η 0 ≠ I.η 1 ∧
      let r1 := ptasSolve I (by omega) (1 / 2)
      let r4 := ptasFairSolve I (by omega) (1 / 2)
      I.IsApproxMNW (1 - 1 / 2) r1.val ∧ 0 < I.nashWelfare r1.val ∧
      I.IsApproxMNW (1 - 1 / 2) r4.val ∧ I.IsWwEF1 r4.val ∧ 0 < I.nashWelfare r4.val := by
  let u : Fin 3 → ℝ := ![2, 3, 5]
  have hu : ∀ j : Fin 3, 0 ≤ u j := fun j => by fin_cases j <;> norm_num [u]
  let η : Fin 2 → ℝ := ![1, 2]
  have hη : ∀ i : Fin 2, 0 < η i := fun i => by fin_cases i <;> norm_num [η]
  let I := WeightedInstance.ofIdentical u hu η hη
  have hid : I.IsIdentical := WeightedInstance.isIdentical_ofIdentical _ _ _ _
  have hadd : I.IsAdditive := WeightedInstance.isAdditive_ofIdentical _ _ _ _
  have h1 := theorem_ptas I (by omega) hid hadd (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h4 := theorem_ptas_fair I (by omega) hid hadd (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  let xPos := BundleAllocation.ofAssignment (![0, 1, 1] : Fin 3 → Fin 2)
  have hxPos_comp : xPos.IsComplete := BundleAllocation.isComplete_ofAssignment _
  have hxPos_nw : 0 < I.nashWelfare xPos :=
    nashWelfare_pos_of_two_three I (by simp [I, u]) (by simp [I, u]; norm_num)
  refine ⟨I, hid, hadd, by norm_num [I, η], h1.1, ?_, h4.1, h4.2.1, ?_⟩
  · have hle := h1.1.2 xPos hxPos_comp
    have hpos : 0 < (1 - (1 / 2 : ℝ)) * I.nashWelfare xPos := by positivity
    linarith
  · have hle := h4.1.2 xPos hxPos_comp
    have hpos : 0 < (1 - (1 / 2 : ℝ)) * I.nashWelfare xPos := by positivity
    linarith

/-- Joint non-degenerate witness for **Theorem 2 (`theorem_pMean_ptas`)** across all three `p`-mean
regimes (`p = -1`, `p = 0`, `p = 2`) on 2 identical additive agents and 3 goods at `ε = 1/2`. -/
theorem witness_pMean_ptas :
    ∃ (I : WeightedInstance 2 3),
      I.IsIdentical ∧ I.IsAdditive ∧
      ∀ p ∈ ({(-1 : ℝ), 0, 2} : Finset ℝ),
        let r := pMeanPtasSolve I (by omega) p (1 / 2)
        r.val.IsComplete ∧
        (∀ y : BundleAllocation 2 3, y.IsComplete →
          (1 - 1 / 2) * I.pMeanWelfare p y ≤ I.pMeanWelfare p r.val) ∧
        0 < I.pMeanWelfare p r.val := by
  let u : Fin 3 → ℝ := ![2, 3, 5]
  have hu : ∀ j : Fin 3, 0 ≤ u j := fun j => by fin_cases j <;> norm_num [u]
  let η : Fin 2 → ℝ := ![1, 1]
  have hη : ∀ i : Fin 2, 0 < η i := fun i => by fin_cases i <;> norm_num [η]
  let I := WeightedInstance.ofIdentical u hu η hη
  have hid : I.IsIdentical := WeightedInstance.isIdentical_ofIdentical _ _ _ _
  have hadd : I.IsAdditive := WeightedInstance.isAdditive_ofIdentical _ _ _ _
  let xPos := BundleAllocation.ofAssignment (![0, 1, 1] : Fin 3 → Fin 2)
  have hxPos_comp : xPos.IsComplete := BundleAllocation.isComplete_ofAssignment _
  have hpos_val : ∀ i : Fin 2, 0 < I.val.val i (xPos.bundle i) := fun i => by
    match i with
    | 0 =>
      have hb : xPos.bundle 0 = {0} := by decide
      rw [hb]; simp [I, u]
    | 1 =>
      have hb : xPos.bundle 1 = {1, 2} := by decide
      rw [hb]; simp [I, u]; norm_num
  refine ⟨I, hid, hadd, fun p hp => ?_⟩
  have ht := theorem_pMean_ptas I (by omega) hid hadd p
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨ht.1, ht.2.1, ?_⟩
  have hmp_pos : 0 < I.pMeanWelfare p xPos :=
    I.pMeanWelfare_pos_of_val_pos (by omega) p hpos_val
  have hle := ht.2.1 xPos hxPos_comp
  have hpos : 0 < (1 - (1 / 2 : ℝ)) * I.pMeanWelfare p xPos := by positivity
  linarith

/-- Joint non-degenerate witness for **Theorem 3 (`theorem_mnw_kary`)** on 2 asymmetric agents
(`η = (1, 3)`) with identical `2`-ary additive valuations `u = (2, 5, 2)`. -/
theorem witness_mnw_kary :
    ∃ (I : WeightedInstance 2 3),
      I.IsIdentical ∧ I.IsKAry 2 ∧ I.η 0 ≠ I.η 1 ∧
      let r := karySolve I (by omega)
      I.IsMNW r.val ∧ 0 < I.nashWelfare r.val := by
  let u : Fin 3 → ℝ := ![2, 5, 2]
  have hu : ∀ j : Fin 3, 0 ≤ u j := fun j => by fin_cases j <;> norm_num [u]
  let η : Fin 2 → ℝ := ![1, 3]
  have hη : ∀ i : Fin 2, 0 < η i := fun i => by fin_cases i <;> norm_num [η]
  let I := WeightedInstance.ofIdentical u hu η hη
  have hid : I.IsIdentical := WeightedInstance.isIdentical_ofIdentical _ _ _ _
  have hadd : I.IsAdditive := WeightedInstance.isAdditive_ofIdentical _ _ _ _
  have hkary : I.IsKAry 2 := by
    refine ⟨hadd, fun i => ?_⟩
    have hsub : Finset.univ.image (I.singleVal i) ⊆ ({2, 5} : Finset ℝ) := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      fin_cases j <;> simp [I, u]
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  have ht := theorem_mnw_kary I (by omega) hid hkary
  let xPos := BundleAllocation.ofAssignment (![0, 1, 1] : Fin 3 → Fin 2)
  have hxPos_nw : 0 < I.nashWelfare xPos :=
    nashWelfare_pos_of_two_three I (by simp [I, u]) (by simp [I, u]; norm_num)
  exact ⟨I, hid, hkary, by norm_num [I, η], ht.1,
    lt_of_lt_of_le hxPos_nw (ht.1.2 xPos (BundleAllocation.isComplete_ofAssignment _))⟩

/-- Joint non-degenerate, strictly non-additive asymmetric witness for **Theorem 5
(`theorem_two_valuable`)** on 2 agents (`η = (1, 2)`) and 3 goods with complementary monotone
2-valuable valuations. -/
theorem witness_two_valuable :
    ∃ (I : WeightedInstance 2 3),
      I.IsKValuable 2 ∧ ¬ I.IsAdditive ∧ I.η 0 ≠ I.η 1 ∧
      let r := twoValuableSolve I (by omega)
      I.IsMNW r.val ∧ 0 < I.nashWelfare r.val := by
  let I : WeightedInstance 2 3 :=
    { val :=
        { val := fun i S =>
            if i = 0 then
              if (0 : Fin 3) ∈ S then 10 else if (2 : Fin 3) ∈ S then 1 else 0
            else
              if (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 5 else if (1 : Fin 3) ∈ S then 1 else 0
          mono := fun i S T hST => by
            by_cases hi : i = 0
            · simp only [hi, ↓reduceIte]
              by_cases h0 : (0 : Fin 3) ∈ S
              · rw [ite_eq_left h0, ite_eq_left (hST h0)]
              · rw [ite_eq_right h0]
                by_cases h2 : (2 : Fin 3) ∈ S
                · rw [ite_eq_left h2]; split_ifs with h0T h2T <;> try linarith
                  exact absurd (hST h2) h2T
                · rw [ite_eq_right h2]; split_ifs <;> linarith
            · simp only [hi, ↓reduceIte]
              by_cases h12 : (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S
              · rw [ite_eq_left h12, ite_eq_left ⟨hST h12.1, hST h12.2⟩]
              · rw [ite_eq_right h12]
                by_cases h1 : (1 : Fin 3) ∈ S
                · rw [ite_eq_left h1]; split_ifs with h12T h1T <;> try linarith
                  exact absurd (hST h1) h1T
                · rw [ite_eq_right h1]; split_ifs <;> linarith }
      val_empty := fun i => by fin_cases i <;> simp
      η := ![1, 2]
      η_pos := fun i => by fin_cases i <;> norm_num }
  have h2v : I.IsKValuable 2 := fun i => by
    fin_cases i
    · exact ⟨{0, 2}, by decide, fun S => by simp [I]⟩
    · exact ⟨{1, 2}, by decide, fun S => by simp [I]⟩
  have hnot_add : ¬ I.IsAdditive := fun hadd => by
    have h := hadd.val_pair 1 (by decide : (1 : Fin 3) ≠ 2)
    simp [I] at h
  have ht := theorem_two_valuable I (by omega) h2v
  let xPos := BundleAllocation.ofAssignment (![0, 1, 1] : Fin 3 → Fin 2)
  have hxPos_nw : 0 < I.nashWelfare xPos :=
    nashWelfare_pos_of_two_three I (by simp [I]) (by simp [I])
  exact ⟨I, h2v, hnot_add, by norm_num [I], ht.1,
    lt_of_lt_of_le hxPos_nw (ht.1.2 xPos (BundleAllocation.isComplete_ofAssignment _))⟩

/-- Joint non-degenerate, non-identical asymmetric witness for **Theorem 6 (`theorem_fptas`)** on
2 agents (`η = (1, 2)`) and 3 goods with distinct integer valuations at `ε = 1/2`. -/
theorem witness_fptas :
    ∃ (v : Fin 2 → Fin 3 → ℕ) (η : Fin 2 → ℝ) (hη : ∀ i, 0 < η i),
      η 0 ≠ η 1 ∧ v 0 0 ≠ v 1 0 ∧
      let I := natAdditiveInstance v η hη
      let r := fptasSolve (by omega) v η hη (1 / 2)
      I.IsApproxMNW (1 - 1 / 2) r.val ∧ 0 < I.nashWelfare r.val := by
  let v : Fin 2 → Fin 3 → ℕ := ![![4, 1, 3], ![1, 5, 2]]
  let η : Fin 2 → ℝ := ![1, 2]
  have hη : ∀ i : Fin 2, 0 < η i := fun i => by fin_cases i <;> norm_num [η]
  have ht := theorem_fptas (by omega : 0 < 2) v η hη
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  let I := natAdditiveInstance v η hη
  let xPos := BundleAllocation.ofAssignment (![0, 1, 1] : Fin 3 → Fin 2)
  have hxPos_nw : 0 < I.nashWelfare xPos :=
    nashWelfare_pos_of_two_three I (by simp [I, natAdditiveInstance_val, v])
      (by simp [I, natAdditiveInstance_val, v])
  refine ⟨v, η, hη, by norm_num [η], by decide, ht.1, ?_⟩
  have hle := ht.1.2 xPos (BundleAllocation.isComplete_ofAssignment _)
  have hpos : 0 < (1 - (1 / 2 : ℝ)) * I.nashWelfare xPos := by positivity
  linarith

/-- Non-bipartite `K₃` witness for Edmonds' maximum-weight blossom algorithm
(`edmondsMaxWeightMatching_spec`), verifying exact maximum matching weight `4`. -/
theorem witness_blossom :
    ∃ (G : WeightedGraph 3),
      let r := edmondsMaxWeightMatching G
      IsMaxWeightMatching G r.val ∧ matchingWeight G r.val = 4 := by
  let G : WeightedGraph 3 :=
    { w := fun u v =>
        if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 3
        else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 4
        else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 2
        else 0
      w_diag := fun u => by fin_cases u <;> simp
      w_symm := fun u v => by fin_cases u <;> fin_cases v <;> simp
      w_nonneg := fun u v => by fin_cases u <;> fin_cases v <;> norm_num }
  have hspec := (edmondsMaxWeightMatching_spec G).1
  let m12 : Fin 3 → Option (Fin 3) := fun u =>
    if u = 1 then some 2 else if u = 2 then some 1 else none
  have hm12 : IsMatching m12 := fun u v huv => by
    fin_cases u <;> fin_cases v <;> simp [m12] at huv ⊢
  have hw12 : matchingWeight G m12 = 4 := by
    have hmw2 := two_mul_matchingWeight G m12
    simp only [Fin.sum_univ_three, m12, G] at hmw2
    norm_num at hmw2
    linarith
  have hge4 : 4 ≤ matchingWeight G (edmondsMaxWeightMatching G).val :=
    hw12 ▸ hspec.2 m12 hm12
  have hle4 : matchingWeight G (edmondsMaxWeightMatching G).val ≤ 4 := by
    set mate := (edmondsMaxWeightMatching G).val
    have hm := hspec.1
    have hmw2 := two_mul_matchingWeight G mate
    simp only [Fin.sum_univ_three] at hmw2
    cases h0 : mate 0 with
    | none =>
      cases h1 : mate 1 with
      | none =>
        have h2 : mate 2 = none := by
          cases h2' : mate 2 with
          | none => rfl
          | some v =>
            have hv := hm 2 v h2'
            match v with
            | 0 => rw [h0] at hv; exact absurd hv.2 (by simp)
            | 1 => rw [h1] at hv; exact absurd hv.2 (by simp)
            | 2 => exact absurd rfl hv.1
        rw [h0, h1, h2] at hmw2; simp at hmw2; linarith
      | some v =>
        have hv := hm 1 v h1
        match v with
        | 0 => rw [h0] at hv; exact absurd hv.2 (by simp)
        | 1 => exact absurd rfl hv.1
        | 2 => rw [h0, h1, hv.2] at hmw2; simp [G] at hmw2; linarith
    | some v =>
      have hv := hm 0 v h0
      match v with
      | 0 => exact absurd rfl hv.1
      | 1 =>
        have h2 : mate 2 = none := by
          cases h2' : mate 2 with
          | none => rfl
          | some w =>
            have hw := hm 2 w h2'
            match w with
            | 0 => rw [h0] at hw; exact absurd hw.2 (by simp)
            | 1 => rw [hv.2] at hw; exact absurd hw.2 (by simp)
            | 2 => exact absurd rfl hw.1
        rw [h0, hv.2, h2] at hmw2; simp [G] at hmw2; linarith
      | 2 =>
        have h1 : mate 1 = none := by
          cases h1' : mate 1 with
          | none => rfl
          | some w =>
            have hw := hm 1 w h1'
            match w with
            | 0 => rw [h0] at hw; exact absurd hw.2 (by simp)
            | 1 => exact absurd rfl hw.1
            | 2 => rw [hv.2] at hw; exact absurd hw.2 (by simp)
        rw [h0, h1, hv.2] at hmw2; simp [G] at hmw2; linarith
  exact ⟨G, hspec, le_antisymm hle4 hge4⟩

end Papers.arxiv_2112_10199
