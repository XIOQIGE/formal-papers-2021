module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_29.Defs

import Papers.lipics_itcs_2021_29.AIOWFToOWF
import Papers.lipics_itcs_2021_29.AIOWFToOWFDef
import Papers.lipics_itcs_2021_29.MajorityAmp
import Papers.lipics_itcs_2021_29.UniversalExtrapolationDef
import Papers.lipics_itcs_2021_29.UniversalExtrapolationGrid
import Papers.lipics_itcs_2021_29.UniversalExtrapolationTrial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map

/-!
# Theorem 11: Nonadaptive BB Reductions to AIHSG Imply One-Way Functions

Given an auxiliary-input generator `G` with linear stretch `ℓ(n) > (1 + ε) · n` (`ε > 0`), a
positive polynomial `p`, and a nonadaptive black-box reduction `R` from an NP-hard language `L`
to `(1 - 1/p)`-avoiding `G`, we prove that `UEData.ueReduction` is a nonadaptive black-box
reduction from `L` to `(1 - 1/q_UE)`-inverting the universal-extrapolation AIF `UEData.ueAIF`,
and then invoke `theorem_8` to conclude that `NP ⊈ BPP` implies the existence of an
infinitely-often one-way function.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM
open scoped BigOperators ENNReal

namespace UEData

variable {G : AuxInputFunction} {p : Polynomial ℕ}
variable {R : NonadaptiveOraclePPT (List Bool × List Bool) Bool (encPair encBits encBits) encBool}

private theorem uniformList_eq_map_ofFn (k : ℕ) :
    BitString.uniformList k = (PMF.uniformOfFintype (BitString k)).map List.ofFn := rfl

/-! ### Ideal avoiding oracle `idealOracle` and reduction soundness -/

/-- Whether `y` lies in the image of `G_z` on `{0,1}^{n(|z|)}`. -/
private def inGenImage (G : AuxInputFunction) (z y : List Bool) : Prop :=
  ∃ s : List Bool, s.length = G.inputLen z.length ∧ G.eval z s = y

/-- Ideal avoiding oracle `O_x` constructed from `O` for fixed input `x`. -/
private noncomputable def idealOracle (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool)
    (q : List Bool × List Bool) : PMF Bool := by
  classical
  exact
    if D.isSmall x.length q.1 then
      PMF.pure (decide (¬ inGenImage G q.1 q.2))
    else if inGenImage G q.1 q.2 then
      PMF.pure false
    else if 2 ^ 24 * D.M x.length * 2 ^ G.inputLen q.1.length *
        (D.Sset x true (valOf true q)).card ≤ (D.Sset x false q.1).card then
      PMF.pure true
    else
      D.simQuery O x q

/-- Indicator of a light image query `(z, y)` with `y ∈ Im(G_z)`. -/
private noncomputable def lightImgInd (D : UEData G p R) (x : List Bool)
    (q : List Bool × List Bool) : ℝ := by
  classical
  exact if inGenImage G q.1 q.2 ∧
      (D.Sset x false q.1).card ≥ 2 ^ 8 * D.M x.length * 2 ^ G.inputLen q.1.length *
        (D.Sset x true (valOf true q)).card then 1 else 0

/-- Indicator that some hash level `(b, k)` has conditional inversion error `> 1 / 8` at `q`. -/
private noncomputable def badCondErrInd (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool)
    (q : List Bool × List Bool) : ℝ := by
  classical
  exact if ∃ (b : Bool) (k : Fin (D.W x.length + 1)),
      1 / 8 < D.condErr O x b k.val (valOf b q) then 1 else 0

private theorem idealOracle_avoids (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) :
    AvoidsAIF G (fun n => 1 - 1 / ((p.eval n : ℕ) : ℝ)) (D.idealOracle O x) := by
  classical
  intro z
  set n := G.inputLen z.length
  set ℓ := G.outputLen z.length
  have hnl : n < ℓ := D.hstrict z.length
  constructor
  · intro s hs
    have himg : inGenImage G z (G.eval z s) := ⟨s, hs, rfl⟩
    have hval : D.idealOracle O x (z, G.eval z s) = PMF.pure false := by
      unfold idealOracle
      by_cases hsm : D.isSmall x.length z = true
      · simp [hsm, himg]
      · simp [hsm, himg]
    rw [hval, PMF.pure_apply]; norm_num
  · have hprob_eq :
        (((uniformList ℓ).map fun y =>
          decide ((2 : ℝ) / 3 ≤ (D.idealOracle O x (z, y) true).toReal)) true).toReal =
        ((Finset.univ.filter fun y : BitString ℓ =>
          (2 : ℝ) / 3 ≤ (D.idealOracle O x (z, List.ofFn y) true).toReal).card : ℝ) /
          (2 ^ ℓ : ℝ) := by
      rw [uniformList_eq_map_ofFn, PMF.map_comp, PMF.map_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Function.comp_def]
      rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp)]
      suffices h : (∑ y : BitString ℓ,
          if (2 : ℝ) / 3 ≤ (D.idealOracle O x (z, List.ofFn y) true).toReal
          then (2 ^ ℓ : ℝ)⁻¹ else 0) =
        ((Finset.univ.filter fun y : BitString ℓ =>
          (2 : ℝ) / 3 ≤ (D.idealOracle O x (z, List.ofFn y) true).toReal).card : ℝ) /
          (2 ^ ℓ : ℝ) by
        rw [← h]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : (2 : ℝ) / 3 ≤ (D.idealOracle O x (z, List.ofFn y) true).toReal
        · simp [hy, ENNReal.toReal_inv, ENNReal.toReal_pow]
        · simp [hy]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv (b := (2 ^ ℓ : ℝ))]
    rw [hprob_eq]
    have h2lPos : (0 : ℝ) < (2 ^ ℓ : ℝ) := by positivity
    by_cases hsm : D.isSmall x.length z = true
    · refine (min_le_right _ _).trans ?_
      rw [trivialLimit_eq]
      have himgSub : (Finset.univ.filter fun y : BitString ℓ =>
          inGenImage G z (List.ofFn y)).card ≤
          (Finset.univ.image fun s : Fin n → Bool => G.eval z (List.ofFn s)).card := by
        refine Finset.card_le_card_of_injOn (fun y => List.ofFn y) ?_ ?_
        · intro y hy
          obtain ⟨s, hs, hsy⟩ := (Finset.mem_filter.mp hy).2
          have hmem : G.eval z (List.ofFn fun i : Fin n => s[i.val]'(by omega)) ∈
              Finset.univ.image fun s : Fin n → Bool => G.eval z (List.ofFn s) :=
            Finset.mem_image.mpr ⟨fun i => s[i.val]'(by omega), Finset.mem_univ _, rfl⟩
          have hof : List.ofFn (fun i : Fin n => s[i.val]'(by omega)) = s :=
            List.ext_getElem (by simp [hs, n]) fun i _ _ => by simp
          rw [hof, hsy] at hmem
          exact hmem
        · intro y₁ _ y₂ _ heq; exact List.ofFn_injective heq
      have hgoodGe :
          (Finset.univ.filter fun y : BitString ℓ => ¬ inGenImage G z (List.ofFn y)).card ≤
          (Finset.univ.filter fun y : BitString ℓ =>
            (2 : ℝ) / 3 ≤ (D.idealOracle O x (z, List.ofFn y) true).toReal).card := by
        refine Finset.card_le_card fun y hy => ?_
        have hnot := (Finset.mem_filter.mp hy).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [idealOracle, hsm, ↓reduceIte, hnot, not_false_eq_true, decide_true,
          PMF.pure_apply]
        norm_num
      have hcomp :=
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString ℓ)))
          (p := fun y : BitString ℓ => inGenImage G z (List.ofFn y))
      have huniv : (Finset.univ : Finset (BitString ℓ)).card = 2 ^ ℓ := by simp [Fintype.card_pi]
      rw [huniv] at hcomp
      have h1 : (2 ^ ℓ : ℝ) - ((Finset.univ.image fun s : Fin n → Bool =>
            G.eval z (List.ofFn s)).card : ℝ) ≤
          ((Finset.univ.filter fun y : BitString ℓ =>
            (2 : ℝ) / 3 ≤ (D.idealOracle O x (z, List.ofFn y) true).toReal).card : ℝ) := by
        have hc1 :
            ((Finset.univ.filter fun y : BitString ℓ => inGenImage G z (List.ofFn y)).card : ℝ) +
            ((Finset.univ.filter fun y : BitString ℓ => ¬ inGenImage G z (List.ofFn y)).card : ℝ) =
            (2 ^ ℓ : ℝ) := by exact_mod_cast hcomp
        have hc2 :
            ((Finset.univ.filter fun y : BitString ℓ => inGenImage G z (List.ofFn y)).card : ℝ) ≤
            ((Finset.univ.image fun s : Fin n → Bool => G.eval z (List.ofFn s)).card : ℝ) := by
          exact_mod_cast himgSub
        have hc3 :
            ((Finset.univ.filter fun y : BitString ℓ => ¬ inGenImage G z (List.ofFn y)).card : ℝ) ≤
            ((Finset.univ.filter fun y : BitString ℓ =>
              (2 : ℝ) / 3 ≤ (D.idealOracle O x (z, List.ofFn y) true).toReal).card : ℝ) := by
          exact_mod_cast hgoodGe
        linarith
      rw [le_div_iff₀ h2lPos, sub_mul, one_mul, div_mul_cancel₀ _ h2lPos.ne']
      exact h1
    · refine (min_le_left _ _).trans ?_
      have hgapGt : D.thresh x.length n < ℓ - n := by
        simp only [isSmall_eq, decide_eq_true_eq, not_le] at hsm
        exact hsm
      have h2gap : 2 ^ 25 * D.M x.length * p.eval n ≤ 2 ^ (ℓ - n) := by
        have hltLog : p.eval n < 2 ^ (Nat.log 2 (p.eval n) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (p.eval n)
        calc 2 ^ 25 * D.M x.length * p.eval n
            ≤ 2 ^ 25 * 2 ^ D.tLen x.length * 2 ^ (Nat.log 2 (p.eval n) + 1) :=
              Nat.mul_le_mul_left _ hltLog.le
          _ = 2 ^ (D.thresh x.length n + 1) := by
              rw [← pow_add, ← pow_add]; congr 1; simp only [thresh_eq]; omega
          _ ≤ 2 ^ (ℓ - n) := Nat.pow_le_pow_right (by decide) hgapGt
      let badY : Finset (BitString ℓ) :=
        Finset.univ.filter fun y =>
          inGenImage G z (List.ofFn y) ∨
          (D.Sset x false z).card <
            2 ^ 24 * D.M x.length * 2 ^ n * (D.Sset x true (valOf true (z, List.ofFn y))).card
      let imgY : Finset (BitString ℓ) := Finset.univ.filter fun y => inGenImage G z (List.ofFn y)
      let heavyY : Finset (BitString ℓ) := Finset.univ.filter fun y =>
        (D.Sset x false z).card <
          2 ^ 24 * D.M x.length * 2 ^ n * (D.Sset x true (valOf true (z, List.ofFn y))).card
      have hbadSub : badY ⊆ imgY ∪ heavyY := by
        intro y hy
        simp only [badY, imgY, heavyY, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
          true_and] at hy ⊢
        exact hy
      have himgCard : imgY.card ≤ 2 ^ n := by
        calc imgY.card
            ≤ (Finset.univ.image fun s : BitString n => G.eval z (List.ofFn s)).card := by
              refine Finset.card_le_card_of_injOn (fun y => List.ofFn y) ?_ ?_
              · intro y hy
                obtain ⟨s, hs, hsy⟩ := (Finset.mem_filter.mp hy).2
                have hmem : G.eval z (List.ofFn fun i : Fin n => s[i.val]'(by omega)) ∈
                    Finset.univ.image fun s : BitString n => G.eval z (List.ofFn s) :=
                  Finset.mem_image.mpr ⟨fun i => s[i.val]'(by omega), Finset.mem_univ _, rfl⟩
                have hof : List.ofFn (fun i : Fin n => s[i.val]'(by omega)) = s :=
                  List.ext_getElem (by simp [hs, n]) fun i _ _ => by simp
                rw [hof, hsy] at hmem
                exact hmem
              · intro y₁ _ y₂ _ heq; exact List.ofFn_injective heq
          _ ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_image_le
          _ = 2 ^ n := by simp [Fintype.card_pi]
      have hheavyCard : heavyY.card ≤ 2 ^ 24 * D.M x.length * 2 ^ n := by
        have hdisj : (heavyY : Set (BitString ℓ)).PairwiseDisjoint
            (fun y => D.Sset x true (valOf true (z, List.ofFn y))) := by
          intro y₁ _ y₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro w hw₁ hw₂
          have h1 := (Finset.mem_filter.mp hw₁).2
          have h2 := (Finset.mem_filter.mp hw₂).2
          have heq : encPair encBits encBits (z, List.ofFn y₁) =
              encPair encBits encBits (z, List.ofFn y₂) := by
            simpa [gVal_eq, valOf_eq] using h1.symm.trans h2
          have hp := (encPair encBits encBits).injective heq
          exact hne (List.ofFn_injective (congrArg Prod.snd hp))
        have hsub0 : heavyY.biUnion (fun y => D.Sset x true (valOf true (z, List.ofFn y))) ⊆
            D.Sset x false z := by
          intro w hw
          obtain ⟨y, _, hwy⟩ := Finset.mem_biUnion.mp hw
          have h1 := (Finset.mem_filter.mp hwy).2
          have h1' : encPair encBits encBits (D.pickQuery x (List.ofFn w)) =
              encPair encBits encBits (z, List.ofFn y) := by
            simpa [gVal_eq, valOf_eq] using h1
          have hp := (encPair encBits encBits).injective h1'
          rw [Sset_eq, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simpa [gVal_eq, valOf_eq] using congrArg Prod.fst hp⟩
        have hsumLe : ∑ y ∈ heavyY, (D.Sset x true (valOf true (z, List.ofFn y))).card ≤
            (D.Sset x false z).card := by
          rw [← Finset.card_biUnion hdisj]
          exact Finset.card_le_card hsub0
        by_cases hS0z : (D.Sset x false z).card = 0
        · have hempty : heavyY = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            have hgt := (Finset.mem_filter.mp hy).2
            have h1 := Finset.single_le_sum (f := fun y =>
              (D.Sset x true (valOf true (z, List.ofFn y))).card) (fun _ _ => Nat.zero_le _) hy
            have hle : (D.Sset x true (valOf true (z, List.ofFn y))).card = 0 := by
              rw [hS0z] at hsumLe
              exact Nat.eq_zero_of_le_zero (h1.trans hsumLe)
            rw [hle, mul_zero] at hgt
            exact (Nat.not_lt_zero _) hgt
          simp [hempty]
        · have hmul : heavyY.card * (D.Sset x false z).card ≤
              ∑ y ∈ heavyY, 2 ^ 24 * D.M x.length * 2 ^ n *
                (D.Sset x true (valOf true (z, List.ofFn y))).card := by
            calc heavyY.card * (D.Sset x false z).card
                = ∑ _y ∈ heavyY, (D.Sset x false z).card := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ y ∈ heavyY, 2 ^ 24 * D.M x.length * 2 ^ n *
                    (D.Sset x true (valOf true (z, List.ofFn y))).card :=
                  Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2.le
          rw [← Finset.mul_sum] at hmul
          have hmul2 : heavyY.card * (D.Sset x false z).card ≤
              (2 ^ 24 * D.M x.length * 2 ^ n) * (D.Sset x false z).card :=
            hmul.trans (Nat.mul_le_mul_left _ hsumLe)
          exact Nat.le_of_mul_le_mul_right hmul2 (Nat.pos_of_ne_zero hS0z)
      have hbadCard : badY.card ≤ 2 ^ 25 * D.M x.length * 2 ^ n := by
        have hM1 : 1 ≤ D.M x.length := D.M_pos x.length
        calc badY.card ≤ (imgY ∪ heavyY).card := Finset.card_le_card hbadSub
          _ ≤ imgY.card + heavyY.card := Finset.card_union_le _ _
          _ ≤ 2 ^ n + 2 ^ 24 * D.M x.length * 2 ^ n := Nat.add_le_add himgCard hheavyCard
          _ ≤ 2 ^ 24 * D.M x.length * 2 ^ n + 2 ^ 24 * D.M x.length * 2 ^ n := by
              have : 2 ^ n ≤ 2 ^ 24 * D.M x.length * 2 ^ n :=
                Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hM1)
              omega
          _ = 2 ^ 25 * D.M x.length * 2 ^ n := by ring
      have hgoodGe : (Finset.univ \ badY).card ≤
          (Finset.univ.filter fun y : BitString ℓ =>
            (2 : ℝ) / 3 ≤ (D.idealOracle O x (z, List.ofFn y) true).toReal).card := by
        refine Finset.card_le_card fun y hy => ?_
        have hnot : y ∉ badY := (Finset.mem_sdiff.mp hy).2
        simp only [badY, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hnot
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hval : D.idealOracle O x (z, List.ofFn y) = PMF.pure true := by
          unfold idealOracle
          rw [ite_eq_right hsm, ite_eq_right hnot.1, ite_eq_left hnot.2]
        rw [hval, PMF.pure_apply]
        norm_num
      have hcomp : (Finset.univ \ badY).card + badY.card = 2 ^ ℓ := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ badY)
        simpa [Fintype.card_pi] using h
      have hbadDiv : (badY.card : ℝ) / (2 ^ ℓ : ℝ) ≤ 1 / ((p.eval n : ℕ) : ℝ) := by
        have hpPos : (0 : ℝ) < ((p.eval n : ℕ) : ℝ) := Nat.cast_pos.mpr (D.hp n)
        rw [div_le_div_iff₀ h2lPos hpPos, one_mul]
        have h2lEq : 2 ^ ℓ = 2 ^ (ℓ - n) * 2 ^ n := by
          rw [← pow_add]; congr 1; omega
        have hnat : badY.card * p.eval n ≤ 2 ^ ℓ := by
          rw [h2lEq]
          calc badY.card * p.eval n
              ≤ (2 ^ 25 * D.M x.length * 2 ^ n) * p.eval n := Nat.mul_le_mul_right _ hbadCard
            _ = (2 ^ 25 * D.M x.length * p.eval n) * 2 ^ n := by ring
            _ ≤ 2 ^ (ℓ - n) * 2 ^ n := Nat.mul_le_mul_right _ h2gap
        exact_mod_cast hnat
      have h1 : (1 : ℝ) - (badY.card : ℝ) / (2 ^ ℓ : ℝ) ≤
          ((Finset.univ.filter fun y : BitString ℓ =>
            (2 : ℝ) / 3 ≤ (D.idealOracle O x (z, List.ofFn y) true).toReal).card : ℝ) /
            (2 ^ ℓ : ℝ) := by
        have hc1 : ((Finset.univ \ badY).card : ℝ) + (badY.card : ℝ) = (2 ^ ℓ : ℝ) := by
          exact_mod_cast hcomp
        have hc2 : ((Finset.univ \ badY).card : ℝ) ≤
            ((Finset.univ.filter fun y : BitString ℓ =>
              (2 : ℝ) / 3 ≤ (D.idealOracle O x (z, List.ofFn y) true).toReal).card : ℝ) := by
          exact_mod_cast hgoodGe
        rw [sub_div' h2lPos.ne', one_mul]
        exact div_le_div_of_nonneg_right (by linarith) h2lPos.le
      linarith

/-- Per-query total variation distance between `simQuery O x q` and `idealOracle O x q` on
valid queries `q ∈ R_amp.queryGen (x, r)`. -/
private theorem sim_ideal_dist_le_at_query (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (q : List Bool × List Bool)
    (hqEnc : (encPair encBits encBits q).length ≤ D.qB.eval x.length)
    (hS0 : 1 ≤ (D.Sset x false (valOf false q)).card)
    (hS1 : 1 ≤ (D.Sset x true (valOf true q)).card) :
    |(D.simQuery O x q true).toReal - (D.idealOracle O x q true).toReal| ≤
      D.lightImgInd x q + D.badCondErrInd O x q + 1 / (512 * (D.M x.length : ℝ)) := by
  classical
  have hq1Len : q.1.length ≤ D.qB.eval x.length := by
    simp only [length_encPair, encBits_apply] at hqEnc; omega
  have hMpos : (0 : ℝ) < (D.M x.length : ℝ) := by exact_mod_cast D.M_pos x.length
  have hnn1 : 0 ≤ D.lightImgInd x q := by
    unfold lightImgInd; split_ifs <;> norm_num
  have hnn2 : 0 ≤ D.badCondErrInd O x q := by
    unfold badCondErrInd; split_ifs <;> norm_num
  have hdiffLe1 : |(D.simQuery O x q true).toReal - (D.idealOracle O x q true).toReal| ≤ 1 := by
    have h1 : 0 ≤ (D.simQuery O x q true).toReal := ENNReal.toReal_nonneg
    have h2 : (D.simQuery O x q true).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
    have h3 : 0 ≤ (D.idealOracle O x q true).toReal := ENNReal.toReal_nonneg
    have h4 : (D.idealOracle O x q true).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
    rw [abs_le]; constructor <;> linarith
  by_cases hsm : D.isSmall x.length q.1 = true
  · have hsimEq : D.simQuery O x q = PMF.pure (decide (¬ inGenImage G q.1 q.2)) := by
      rw [simQuery_eq]
      have hdet : ∀ blk ans, D.ueSimOne x q blk ans = decide (¬ inGenImage G q.1 q.2) := by
        intro blk ans
        simp only [ueSimOne_eq, hsm, hq1Len, decide_true, Bool.and_self, ↓reduceIte, smallN_eq]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · intro h0 ⟨s, hs, hsy⟩
          have hmem : s ∈ BitString.enumList (G.inputLen q.1.length) :=
            BitString.mem_enumList.mpr hs
          have hfMem : s ∈ (BitString.enumList (G.inputLen q.1.length)).filter
              (fun s => decide (G.eval q.1 s == q.2)) :=
            List.mem_filter.mpr ⟨hmem, by simp [hsy]⟩
          have hnil := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hfMem; simp at hfMem
        · intro hnot
          have hnil : (BitString.enumList (G.inputLen q.1.length)).filter
              (fun s => decide (G.eval q.1 s == q.2)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro s hs
            have hsLen : s.length = G.inputLen q.1.length := BitString.mem_enumList.mp hs
            intro hbeq
            simp only [decide_eq_true_eq, beq_iff_eq] at hbeq
            exact hnot ⟨s, hsLen, hbeq⟩
          rw [hnil]; rfl
      simp_rw [hdet]
      have hmapConst : ∀ block : List Bool,
          (sampleAnswers O (D.ueQueriesForOne x q block)).map
            (fun _ => decide (¬inGenImage G q.1 q.2)) =
            PMF.pure (decide (¬inGenImage G q.1 q.2)) := fun _ => PMF.map_const _ _
      simp_rw [hmapConst]
      exact PMF.bind_const _ _
    have hidEq : D.idealOracle O x q = PMF.pure (decide (¬ inGenImage G q.1 q.2)) := by
      unfold idealOracle; rw [ite_eq_left hsm]
    rw [hsimEq, hidEq, sub_self, abs_zero]
    have hinvM : (0 : ℝ) ≤ 1 / (512 * (D.M x.length : ℝ)) := by positivity
    linarith
  · have hbig : (D.isSmall x.length q.1 && decide (q.1.length ≤ D.qB.eval x.length)) = false := by
      simp [hsm]
    by_cases hbadO : ∃ (b : Bool) (k : Fin (D.W x.length + 1)),
        1 / 8 < D.condErr O x b k.val (valOf b q)
    · have hite2 : D.badCondErrInd O x q = 1 := by
        unfold badCondErrInd; exact ite_eq_left hbadO
      rw [hite2]
      have hinvM : (0 : ℝ) ≤ 1 / (512 * (D.M x.length : ℝ)) := by positivity
      linarith
    · push Not at hbadO
      have hgrid := D.grid_accurate_prob_le O x q hS0 hS1 hbadO
      have hsimMap := D.simQuery_large_eq_map_grid O x q hbig
      by_cases himg : inGenImage G q.1 q.2
      · by_cases hlight : (D.Sset x false q.1).card ≥
            2 ^ 8 * D.M x.length * 2 ^ G.inputLen q.1.length *
              (D.Sset x true (valOf true q)).card
        · have hite1 : D.lightImgInd x q = 1 := by
            unfold lightImgInd; exact ite_eq_left ⟨himg, hlight⟩
          rw [hite1]
          have hinvM : (0 : ℝ) ≤ 1 / (512 * (D.M x.length : ℝ)) := by positivity
          linarith
        · have hheavy : (D.Sset x false q.1).card <
              2 ^ 8 * D.M x.length * 2 ^ G.inputLen q.1.length *
                (D.Sset x true (valOf true q)).card := Nat.lt_of_not_ge hlight
          have hidEq : D.idealOracle O x q = PMF.pure false := by
            unfold idealOracle; rw [ite_eq_right hsm, ite_eq_left himg]
          rw [hidEq, PMF.pure_apply]
          simp only [Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, sub_zero,
            abs_of_nonneg ENNReal.toReal_nonneg]
          have hsub : {g | decide (D.hatKFromGrid x.length g true + G.inputLen q.1.length +
              D.tLen x.length + 15 < D.hatKFromGrid x.length g false) = true} ⊆
              {g | ¬ (2 ^ D.hatKFromGrid x.length g false <
                8 * (D.Sset x false (valOf false q)).card ∧
                (D.Sset x false (valOf false q)).card < 8 * 2 ^ D.hatKFromGrid x.length g false ∧
                2 ^ D.hatKFromGrid x.length g true < 8 * (D.Sset x true (valOf true q)).card ∧
                (D.Sset x true (valOf true q)).card < 8 * 2 ^ D.hatKFromGrid x.length g true)} := by
            intro g hg hacc
            simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hg
            rcases hacc with ⟨hk0U, _, _, hk1L⟩
            have hpow : 2 ^ D.hatKFromGrid x.length g false <
                2 ^ (D.hatKFromGrid x.length g true + G.inputLen q.1.length +
                  D.tLen x.length + 14) := by
              calc 2 ^ D.hatKFromGrid x.length g false
                  < 8 * (D.Sset x false q.1).card := by simpa [valOf_eq] using hk0U
                _ < 8 * (2 ^ 8 * D.M x.length * 2 ^ G.inputLen q.1.length *
                      (D.Sset x true (valOf true q)).card) :=
                    Nat.mul_lt_mul_of_pos_left hheavy (by decide)
                _ < 8 * (2 ^ 8 * D.M x.length * 2 ^ G.inputLen q.1.length *
                      (8 * 2 ^ D.hatKFromGrid x.length g true)) :=
                    Nat.mul_lt_mul_of_pos_left
                      (Nat.mul_lt_mul_of_pos_left hk1L
                        (Nat.mul_pos (Nat.mul_pos (by decide) (D.M_pos _)) (Nat.two_pow_pos _)))
                      (by decide)
                _ = 2 ^ (D.hatKFromGrid x.length g true + G.inputLen q.1.length +
                      D.tLen x.length + 14) := by
                    simp only [M_eq]
                    rw [show 8 * (2 ^ 8 * 2 ^ D.tLen x.length * 2 ^ G.inputLen q.1.length *
                        (8 * 2 ^ D.hatKFromGrid x.length g true)) =
                        2 ^ D.hatKFromGrid x.length g true * 2 ^ G.inputLen q.1.length *
                        2 ^ D.tLen x.length * 2 ^ 14 by ring,
                      ← pow_add, ← pow_add, ← pow_add]
            have hltExp : D.hatKFromGrid x.length g false <
                D.hatKFromGrid x.length g true + G.inputLen q.1.length + D.tLen x.length + 14 :=
              (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
            omega
          have hprobLe : (D.simQuery O x q true).toReal ≤ 1 / (512 * (D.M x.length : ℝ)) := by
            rw [hsimMap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
            exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
              (PMF.toOuterMeasure_mono _ fun g hg => hsub hg.1)).trans hgrid
          linarith
      · by_cases hveryLight : 2 ^ 24 * D.M x.length * 2 ^ G.inputLen q.1.length *
            (D.Sset x true (valOf true q)).card ≤ (D.Sset x false q.1).card
        · have hidEq : D.idealOracle O x q = PMF.pure true := by
            unfold idealOracle; rw [ite_eq_right hsm, ite_eq_right himg, ite_eq_left hveryLight]
          rw [hidEq, PMF.pure_apply]
          simp only [↓reduceIte, ENNReal.toReal_one]
          have h1sub : |(D.simQuery O x q true).toReal - 1| = (D.simQuery O x q false).toReal := by
            have hsum := s2_bool_pmf_toReal_add (D.simQuery O x q)
            have hnn : 0 ≤ (D.simQuery O x q false).toReal := ENNReal.toReal_nonneg
            rw [show (D.simQuery O x q true).toReal - 1 = -(D.simQuery O x q false).toReal by
              linarith, abs_neg, abs_of_nonneg hnn]
          rw [h1sub]
          have hsub : {g | decide (D.hatKFromGrid x.length g true + G.inputLen q.1.length +
              D.tLen x.length + 15 < D.hatKFromGrid x.length g false) = false} ⊆
              {g | ¬ (2 ^ D.hatKFromGrid x.length g false <
                8 * (D.Sset x false (valOf false q)).card ∧
                (D.Sset x false (valOf false q)).card < 8 * 2 ^ D.hatKFromGrid x.length g false ∧
                2 ^ D.hatKFromGrid x.length g true < 8 * (D.Sset x true (valOf true q)).card ∧
                (D.Sset x true (valOf true q)).card < 8 * 2 ^ D.hatKFromGrid x.length g true)} := by
            intro g hg hacc
            simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not, not_lt] at hg
            rcases hacc with ⟨_, hk0L, hk1U, _⟩
            have hpow : 2 ^ (D.hatKFromGrid x.length g true + G.inputLen q.1.length +
                D.tLen x.length + 24) < 8 * (8 * 2 ^ D.hatKFromGrid x.length g false) := by
              calc 2 ^ (D.hatKFromGrid x.length g true + G.inputLen q.1.length +
                    D.tLen x.length + 24)
                  = 2 ^ 24 * D.M x.length * 2 ^ G.inputLen q.1.length *
                      2 ^ D.hatKFromGrid x.length g true := by
                    simp only [M_eq]
                    rw [← pow_add, ← pow_add, ← pow_add]
                    congr 1; omega
                _ < 2 ^ 24 * D.M x.length * 2 ^ G.inputLen q.1.length *
                      (8 * (D.Sset x true (valOf true q)).card) :=
                    Nat.mul_lt_mul_of_pos_left hk1U
                      (Nat.mul_pos (Nat.mul_pos (by decide) (D.M_pos _)) (Nat.two_pow_pos _))
                _ = 8 * (2 ^ 24 * D.M x.length * 2 ^ G.inputLen q.1.length *
                      (D.Sset x true (valOf true q)).card) := by ring
                _ ≤ 8 * (D.Sset x false q.1).card := Nat.mul_le_mul_left 8 hveryLight
                _ < 8 * (8 * 2 ^ D.hatKFromGrid x.length g false) :=
                    Nat.mul_lt_mul_of_pos_left (by simpa [valOf_eq] using hk0L) (by decide)
            have hpow2 : 2 ^ (D.hatKFromGrid x.length g true + G.inputLen q.1.length +
                D.tLen x.length + 24) < 2 ^ (D.hatKFromGrid x.length g false + 6) := by
              refine hpow.trans_eq ?_
              rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← mul_assoc, ← pow_add, ← pow_add]
              congr 1; omega
            have hltExp : D.hatKFromGrid x.length g true + G.inputLen q.1.length +
                D.tLen x.length + 24 < D.hatKFromGrid x.length g false + 6 :=
              (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow2
            omega
          have hprobLe : (D.simQuery O x q false).toReal ≤ 1 / (512 * (D.M x.length : ℝ)) := by
            rw [hsimMap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
            exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
              (PMF.toOuterMeasure_mono _ fun g hg => hsub hg.1)).trans hgrid
          linarith
        · have hidEq : D.idealOracle O x q = D.simQuery O x q := by
            unfold idealOracle; rw [ite_eq_right hsm, ite_eq_right himg, ite_eq_right hveryLight]
          rw [hidEq, sub_self, abs_zero]
          have hinvM : (0 : ℝ) ≤ 1 / (512 * (D.M x.length : ℝ)) := by positivity
          linarith

/-- Hybrid telescoping bound: total variation distance between `sampleAnswers O₁ qs` and
`sampleAnswers O₂ qs` mapped through any Boolean function is at most the sum of per-query
Boolean biases. -/
private theorem abs_sub_map_sampleAnswers_le {α : Type} (O₁ O₂ : α → PMF Bool) (qs : List α)
    (f : List Bool → Bool) :
    |((sampleAnswers O₁ qs).map f true).toReal - ((sampleAnswers O₂ qs).map f true).toReal| ≤
      (qs.map fun q => |(O₁ q true).toReal - (O₂ q true).toReal|).sum := by
  induction qs generalizing f with
  | nil => simp [sampleAnswers_nil]
  | cons q qs ih =>
    simp only [sampleAnswers_cons, PMF.map_bind, PMF.map_comp, Function.comp_def, List.map_cons,
      List.sum_cons]
    set p₁ := (O₁ q).bind fun b => (sampleAnswers O₁ qs).map fun rest => f (b :: rest)
    set pm := (O₁ q).bind fun b => (sampleAnswers O₂ qs).map fun rest => f (b :: rest)
    set p₂ := (O₂ q).bind fun b => (sampleAnswers O₂ qs).map fun rest => f (b :: rest)
    have h1 : |(p₁ true).toReal - (pm true).toReal| ≤
        (qs.map fun q' => |(O₁ q' true).toReal - (O₂ q' true).toReal|).sum := by
      have hsub : (p₁ true).toReal - (pm true).toReal =
          (O₁ q true).toReal *
            (((sampleAnswers O₁ qs).map (fun rest => f (true :: rest)) true).toReal -
             ((sampleAnswers O₂ qs).map (fun rest => f (true :: rest)) true).toReal) +
          (O₁ q false).toReal *
            (((sampleAnswers O₁ qs).map (fun rest => f (false :: rest)) true).toReal -
             ((sampleAnswers O₂ qs).map (fun rest => f (false :: rest)) true).toReal) := by
        simp only [p₁, pm, PMF.bind_apply, tsum_bool,
          ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
            (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
          ENNReal.toReal_mul]
        ring
      rw [hsub]
      have htri := abs_add_le
        ((O₁ q true).toReal *
          (((sampleAnswers O₁ qs).map (fun rest => f (true :: rest)) true).toReal -
            ((sampleAnswers O₂ qs).map (fun rest => f (true :: rest)) true).toReal))
        ((O₁ q false).toReal *
          (((sampleAnswers O₁ qs).map (fun rest => f (false :: rest)) true).toReal -
            ((sampleAnswers O₂ qs).map (fun rest => f (false :: rest)) true).toReal))
      rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg ENNReal.toReal_nonneg] at htri
      have hsum1 := s2_bool_pmf_toReal_add (O₁ q)
      have hT := ih (fun rest => f (true :: rest))
      have hF := ih (fun rest => f (false :: rest))
      have hT' := mul_le_mul_of_nonneg_left hT (ENNReal.toReal_nonneg (a := O₁ q true))
      have hF' := mul_le_mul_of_nonneg_left hF (ENNReal.toReal_nonneg (a := O₁ q false))
      set S := (List.map (fun q => |(O₁ q true).toReal - (O₂ q true).toReal|) qs).sum
      have hcomb : (O₁ q true).toReal * S + (O₁ q false).toReal * S = S := by
        rw [← add_mul, hsum1, one_mul]
      linarith
    have h2 : |(pm true).toReal - (p₂ true).toReal| ≤
        |(O₁ q true).toReal - (O₂ q true).toReal| := by
      set aT := ((sampleAnswers O₂ qs).map (fun rest => f (true :: rest)) true).toReal
      set aF := ((sampleAnswers O₂ qs).map (fun rest => f (false :: rest)) true).toReal
      have hsub : (pm true).toReal - (p₂ true).toReal =
          ((O₁ q true).toReal - (O₂ q true).toReal) * (aT - aF) := by
        have hs1 := s2_bool_pmf_toReal_add (O₁ q)
        have hs2 := s2_bool_pmf_toReal_add (O₂ q)
        simp only [pm, p₂, PMF.bind_apply, tsum_bool,
          ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
            (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
          ENNReal.toReal_mul]
        have hfalse : (O₁ q false).toReal - (O₂ q false).toReal =
            -((O₁ q true).toReal - (O₂ q true).toReal) := by linarith
        calc (O₁ q false).toReal * aF + (O₁ q true).toReal * aT -
              ((O₂ q false).toReal * aF + (O₂ q true).toReal * aT)
            = ((O₁ q true).toReal - (O₂ q true).toReal) * aT +
                ((O₁ q false).toReal - (O₂ q false).toReal) * aF := by ring
          _ = ((O₁ q true).toReal - (O₂ q true).toReal) * aT +
                (-((O₁ q true).toReal - (O₂ q true).toReal)) * aF := by rw [hfalse]
          _ = ((O₁ q true).toReal - (O₂ q true).toReal) * (aT - aF) := by ring
      rw [hsub, abs_mul]
      have haT0 : 0 ≤ aT := ENNReal.toReal_nonneg
      have haT1 : aT ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
      have haF0 : 0 ≤ aF := ENNReal.toReal_nonneg
      have haF1 : aF ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
      have habs1 : |aT - aF| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg ((O₁ q true).toReal - (O₂ q true).toReal)]
    have htri := abs_sub_le (p₁ true).toReal (pm true).toReal (p₂ true).toReal
    linarith

/-- Required inversion polynomial `q_UE` for `ueReduction`. -/
private noncomputable def qUE (D : UEData G p R) : Polynomial ℕ :=
  Polynomial.C 4096 * (Polynomial.C 2 * (Polynomial.C majorityReps * D.qB + 1)) * (D.W_poly + 1)

private theorem qUE_pos (D : UEData G p R) (n : ℕ) : 0 < D.qUE.eval n := by
  simp only [qUE, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_one]
  positivity

/-- Main soundness theorem: `ueReduction` is a nonadaptive black-box reduction from `L` to
`(1 - 1 / qUE)`-inverting `ueAIF`. -/
private theorem ueReduction_isBBReduction (D : UEData G p R) {L : Set (List Bool)}
    (hR : IsNonadaptiveBBReductionToAvoid L G (fun n => 1 / ((p.eval n : ℕ) : ℝ)) R) :
    IsNonadaptiveBBReductionToInvert L D.ueAIF D.qUE D.ueReduction := by
  classical
  intro O hO x
  have hdecIdeal : R.DecidesWithOracle (D.idealOracle O x) L :=
    hR (D.idealOracle O x) (D.idealOracle_avoids O x)
  have hampErr := R.majorityAmp_error_le ([], []) D.qB (fun u v hv => (D.hqB u v hv).1)
    hdecIdeal x
  have hdist : |(D.ueReduction.eval O x true).toReal -
      (D.R_amp.eval (D.idealOracle O x) x true).toReal| ≤ 1 / 64 := by
    rw [D.ueReduction_eval_eq O x]
    simp only [NonadaptiveOraclePPT.eval_eq, uniformList_eq_map_ofFn, PMF.bind_map,
      Function.comp_def]
    let F (q : List Bool × List Bool) : ℝ :=
      D.lightImgInd x q + D.badCondErrInd O x q + 1 / (512 * (D.M x.length : ℝ))
    have havgSub :
        |(((PMF.uniformOfFintype (BitString (D.cLen x.length))).bind fun r =>
            (sampleAnswers (D.simQuery O x) (D.R_amp.queryGen (x, List.ofFn r))).map
              fun ans => D.R_amp.combine ((x, List.ofFn r), ans)) true).toReal -
         (((PMF.uniformOfFintype (BitString (D.cLen x.length))).bind fun r =>
            (sampleAnswers (D.idealOracle O x) (D.R_amp.queryGen (x, List.ofFn r))).map
              fun ans => D.R_amp.combine ((x, List.ofFn r), ans)) true).toReal| ≤
        (∑ r : BitString (D.cLen x.length),
          ((D.R_amp.queryGen (x, List.ofFn r)).map F).sum) / (2 ^ D.cLen x.length : ℝ) := by
      simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))]
      have hinvPos : (0 : ℝ) < (2 ^ D.cLen x.length : ℝ)⁻¹ := by positivity
      have hcastEq : (((2 ^ D.cLen x.length : ℕ) : ℝ≥0∞)⁻¹).toReal =
          (2 ^ D.cLen x.length : ℝ)⁻¹ := by simp
      simp only [ENNReal.toReal_mul, hcastEq, ← Finset.mul_sum, ← mul_sub, abs_mul,
        abs_of_pos hinvPos, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ hinvPos.le
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      have htel := abs_sub_map_sampleAnswers_le (D.simQuery O x) (D.idealOracle O x)
        (D.R_amp.queryGen (x, List.ofFn r)) (fun ans => D.R_amp.combine ((x, List.ofFn r), ans))
      refine htel.trans ?_
      have hlistLe : ∀ (l : List (List Bool × List Bool)) (f g : List Bool × List Bool → ℝ),
          (∀ q ∈ l, f q ≤ g q) → (l.map f).sum ≤ (l.map g).sum := by
        intro l f g hfg
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg a List.mem_cons_self)
            (ih fun q hq => hfg q (List.mem_cons_of_mem _ hq))
      refine hlistLe _ _ _ fun q hq => ?_
      have hrLen : (List.ofFn r).length = D.cLen x.length := List.length_ofFn
      have hqEnc := D.R_amp_queryGen_mem_enc_le hrLen hq
      have hS0 := Finset.card_pos.mpr (D.Sset_nonempty_of_mem_queryGen hrLen hq false)
      have hS1 := Finset.card_pos.mpr (D.Sset_nonempty_of_mem_queryGen hrLen hq true)
      exact D.sim_ideal_dist_le_at_query O x q hqEnc hS0 hS1
    refine havgSub.trans ?_
    have hFnn : ∀ q, 0 ≤ F q := fun q => by
      dsimp only [F]
      have h1 : 0 ≤ D.lightImgInd x q := by unfold lightImgInd; split_ifs <;> norm_num
      have h2 : 0 ≤ D.badCondErrInd O x q := by unfold badCondErrInd; split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ 1 / (512 * (D.M x.length : ℝ)) := by positivity
      linarith
    refine (D.sum_over_queries_le_M_mul_avg x F hFnn).trans ?_
    set wLen := D.W x.length
    have h2wPos : (0 : ℝ) < (2 ^ wLen : ℝ) := by positivity
    have hMpos : (0 : ℝ) < (D.M x.length : ℝ) := by exact_mod_cast D.M_pos x.length
    have hsplitF :
        (∑ w : BitString wLen, F (D.pickQuery x (List.ofFn w))) / (2 ^ wLen : ℝ) =
        (∑ w : BitString wLen, D.lightImgInd x (D.pickQuery x (List.ofFn w))) / (2 ^ wLen : ℝ) +
        (∑ w : BitString wLen, D.badCondErrInd O x (D.pickQuery x (List.ofFn w))) / (2 ^ wLen : ℝ) +
        1 / (512 * (D.M x.length : ℝ)) := by
      simp only [F, Finset.sum_add_distrib, add_div]
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h2wPos.ne']
    rw [hsplitF]
    have hterm1 : (∑ w : BitString wLen, D.lightImgInd x (D.pickQuery x (List.ofFn w))) /
        (2 ^ wLen : ℝ) ≤ 1 / (256 * (D.M x.length : ℝ)) := by
      let zs : Finset (List Bool) :=
        Finset.univ.image fun w : BitString wLen => (D.pickQuery x (List.ofFn w)).1
      have hgroupZ : ∀ (g : BitString wLen → ℝ),
          ∑ w : BitString wLen, g w = ∑ z ∈ zs, ∑ w ∈ D.Sset x false z, g w := by
        intro g
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext w
          simp only [Finset.mem_univ, Finset.mem_biUnion, zs, Finset.mem_image, Sset_eq,
            Finset.mem_filter, gVal_eq, valOf_eq, Bool.false_eq_true, ↓reduceIte, true_and,
            true_iff]
          exact ⟨(D.pickQuery x (List.ofFn w)).1, ⟨w, rfl⟩, rfl⟩
        · intro z₁ _ z₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro w hw₁ hw₂
          simp only [Sset_eq, Finset.mem_filter] at hw₁ hw₂
          exact hne (hw₁.2.symm.trans hw₂.2)
      rw [hgroupZ]
      have hperZ : ∀ z ∈ zs,
          (∑ w ∈ D.Sset x false z, D.lightImgInd x (D.pickQuery x (List.ofFn w))) ≤
          ((D.Sset x false z).card : ℝ) / (256 * (D.M x.length : ℝ)) := by
        intro z _
        let lightImgs : Finset (List Bool) :=
          (Finset.univ.image fun s : BitString (G.inputLen z.length) =>
            G.eval z (List.ofFn s)).filter fun y =>
              2 ^ 8 * D.M x.length * 2 ^ G.inputLen z.length *
                (D.Sset x true (valOf true (z, y))).card ≤ (D.Sset x false z).card
        have hsub : (D.Sset x false z).filter (fun w =>
            inGenImage G (D.pickQuery x (List.ofFn w)).1 (D.pickQuery x (List.ofFn w)).2 ∧
            (D.Sset x false (D.pickQuery x (List.ofFn w)).1).card ≥
              2 ^ 8 * D.M x.length * 2 ^ G.inputLen (D.pickQuery x (List.ofFn w)).1.length *
                (D.Sset x true (valOf true (D.pickQuery x (List.ofFn w)))).card) ⊆
            lightImgs.biUnion fun y => D.Sset x true (valOf true (z, y)) := by
          intro w hw
          obtain ⟨hwZ, himgW, hgeW⟩ := Finset.mem_filter.mp hw
          have hzEq : (D.pickQuery x (List.ofFn w)).1 = z := by
            simpa [Sset_eq, gVal_eq, valOf_eq] using (Finset.mem_filter.mp hwZ).2
          rw [Finset.mem_biUnion]
          refine ⟨(D.pickQuery x (List.ofFn w)).2, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨?_, ?_⟩
            · rw [hzEq] at himgW
              obtain ⟨s, hs, hsy⟩ := himgW
              rw [Finset.mem_image]
              refine ⟨fun i => s[i.val]'(by omega), Finset.mem_univ _, ?_⟩
              have hof : List.ofFn (fun i : Fin (G.inputLen z.length) => s[i.val]'(by omega)) = s :=
                List.ext_getElem (by simp [hs]) fun i _ _ => by simp
              rw [hof, hsy]
            · rw [hzEq] at hgeW
              have hqEq : (z, (D.pickQuery x (List.ofFn w)).2) = D.pickQuery x (List.ofFn w) := by
                rw [← hzEq]
              rw [hqEq]; exact hgeW
          · rw [Sset_eq, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp [gVal_eq, valOf_eq, ← hzEq]
        have hcntNat : ((D.Sset x false z).filter (fun w =>
            inGenImage G (D.pickQuery x (List.ofFn w)).1 (D.pickQuery x (List.ofFn w)).2 ∧
            (D.Sset x false (D.pickQuery x (List.ofFn w)).1).card ≥
              2 ^ 8 * D.M x.length * 2 ^ G.inputLen (D.pickQuery x (List.ofFn w)).1.length *
                (D.Sset x true (valOf true (D.pickQuery x (List.ofFn w)))).card)).card *
            (256 * D.M x.length) ≤ (D.Sset x false z).card := by
          have h1 : _ ≤ ∑ y ∈ lightImgs, (D.Sset x true (valOf true (z, y))).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          have h2 : (∑ y ∈ lightImgs, (D.Sset x true (valOf true (z, y))).card) *
              (256 * D.M x.length * 2 ^ G.inputLen z.length) ≤
              lightImgs.card * (D.Sset x false z).card := by
            rw [Finset.sum_mul]
            calc ∑ y ∈ lightImgs, (D.Sset x true (valOf true (z, y))).card *
                    (256 * D.M x.length * 2 ^ G.inputLen z.length)
                ≤ ∑ _y ∈ lightImgs, (D.Sset x false z).card := by
                  refine Finset.sum_le_sum fun y hy => ?_
                  have := (Finset.mem_filter.mp hy).2
                  linarith
              _ = lightImgs.card * (D.Sset x false z).card := by
                  rw [Finset.sum_const, smul_eq_mul]
          have h3 : lightImgs.card ≤ 2 ^ G.inputLen z.length := by
            calc lightImgs.card
                ≤ (Finset.univ.image fun s : BitString (G.inputLen z.length) =>
                    G.eval z (List.ofFn s)).card := Finset.card_filter_le _ _
              _ ≤ (Finset.univ : Finset (BitString (G.inputLen z.length))).card :=
                  Finset.card_image_le
              _ = 2 ^ G.inputLen z.length := by simp [Fintype.card_pi]
          have h4 : ((D.Sset x false z).filter (fun w =>
              inGenImage G (D.pickQuery x (List.ofFn w)).1 (D.pickQuery x (List.ofFn w)).2 ∧
              (D.Sset x false (D.pickQuery x (List.ofFn w)).1).card ≥
                2 ^ 8 * D.M x.length * 2 ^ G.inputLen (D.pickQuery x (List.ofFn w)).1.length *
                  (D.Sset x true (valOf true (D.pickQuery x (List.ofFn w)))).card)).card *
              (256 * D.M x.length) * 2 ^ G.inputLen z.length ≤
              (D.Sset x false z).card * 2 ^ G.inputLen z.length := by
            calc ((D.Sset x false z).filter (fun w =>
                    inGenImage G (D.pickQuery x (List.ofFn w)).1
                      (D.pickQuery x (List.ofFn w)).2 ∧
                    (D.Sset x false (D.pickQuery x (List.ofFn w)).1).card ≥
                      2 ^ 8 * D.M x.length * 2 ^ G.inputLen (D.pickQuery x (List.ofFn w)).1.length *
                        (D.Sset x true (valOf true (D.pickQuery x (List.ofFn w)))).card)).card *
                  (256 * D.M x.length) * 2 ^ G.inputLen z.length
                = ((D.Sset x false z).filter (fun w =>
                    inGenImage G (D.pickQuery x (List.ofFn w)).1
                      (D.pickQuery x (List.ofFn w)).2 ∧
                    (D.Sset x false (D.pickQuery x (List.ofFn w)).1).card ≥
                      2 ^ 8 * D.M x.length * 2 ^ G.inputLen (D.pickQuery x (List.ofFn w)).1.length *
                        (D.Sset x true (valOf true (D.pickQuery x (List.ofFn w)))).card)).card *
                  (256 * D.M x.length * 2 ^ G.inputLen z.length) := by ring
              _ ≤ (∑ y ∈ lightImgs, (D.Sset x true (valOf true (z, y))).card) *
                    (256 * D.M x.length * 2 ^ G.inputLen z.length) :=
                  Nat.mul_le_mul_right _ h1
              _ ≤ lightImgs.card * (D.Sset x false z).card := h2
              _ ≤ 2 ^ G.inputLen z.length * (D.Sset x false z).card :=
                  Nat.mul_le_mul_right _ h3
              _ = (D.Sset x false z).card * 2 ^ G.inputLen z.length := mul_comm _ _
          exact Nat.le_of_mul_le_mul_right h4 (Nat.two_pow_pos _)
        have hsumEq : ∑ w ∈ D.Sset x false z, D.lightImgInd x (D.pickQuery x (List.ofFn w)) =
            (((D.Sset x false z).filter (fun w =>
              inGenImage G (D.pickQuery x (List.ofFn w)).1 (D.pickQuery x (List.ofFn w)).2 ∧
              (D.Sset x false (D.pickQuery x (List.ofFn w)).1).card ≥
                2 ^ 8 * D.M x.length * 2 ^ G.inputLen (D.pickQuery x (List.ofFn w)).1.length *
                  (D.Sset x true (valOf true (D.pickQuery x (List.ofFn w)))).card)).card : ℝ) := by
          unfold lightImgInd
          rw [Finset.sum_boole]
        rw [hsumEq, le_div_iff₀ (by positivity : (0 : ℝ) < 256 * (D.M x.length : ℝ))]
        exact_mod_cast hcntNat
      calc (∑ z ∈ zs, ∑ w ∈ D.Sset x false z,
              D.lightImgInd x (D.pickQuery x (List.ofFn w))) / (2 ^ wLen : ℝ)
          ≤ (∑ z ∈ zs, ((D.Sset x false z).card : ℝ) / (256 * (D.M x.length : ℝ))) /
              (2 ^ wLen : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hperZ) h2wPos.le
        _ = 1 / (256 * (D.M x.length : ℝ)) := by
            rw [← Finset.sum_div]
            have hsumCard : ∑ z ∈ zs, ((D.Sset x false z).card : ℝ) = (2 ^ wLen : ℝ) := by
              have h1 := hgroupZ (fun _ => (1 : ℝ))
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
                Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
                Nat.cast_ofNat] at h1
              exact h1.symm
            rw [hsumCard]
            field_simp [h2wPos.ne', hMpos.ne']
    have hterm2 : (∑ w : BitString wLen, D.badCondErrInd O x (D.pickQuery x (List.ofFn w))) /
        (2 ^ wLen : ℝ) ≤ 1 / (256 * (D.M x.length : ℝ)) := by
      have hpt : ∀ w : BitString wLen,
          D.badCondErrInd O x (D.pickQuery x (List.ofFn w)) ≤
          ∑ p : Bool × Fin (wLen + 1),
            8 * D.condErr O x p.1 p.2.val (D.gVal p.1 x (List.ofFn w)) := by
        intro w
        unfold badCondErrInd
        split_ifs with hex
        · obtain ⟨b0, k0, hlt⟩ := hex
          have hle1 : (1 : ℝ) ≤ 8 * D.condErr O x b0 k0.val (D.gVal b0 x (List.ofFn w)) := by
            simp only [gVal_eq]; linarith
          exact hle1.trans (Finset.single_le_sum
            (f := fun p : Bool × Fin (wLen + 1) =>
              8 * D.condErr O x p.1 p.2.val (D.gVal p.1 x (List.ofFn w)))
            (fun p _ => by
              have := D.condErr_nonneg O x p.1 p.2.val (D.gVal p.1 x (List.ofFn w)); linarith)
            (Finset.mem_univ (b0, k0)))
        · exact Finset.sum_nonneg fun p _ => by
            have := D.condErr_nonneg O x p.1 p.2.val (D.gVal p.1 x (List.ofFn w)); linarith
      calc (∑ w : BitString wLen, D.badCondErrInd O x (D.pickQuery x (List.ofFn w))) /
              (2 ^ wLen : ℝ)
          ≤ (∑ w : BitString wLen, ∑ p : Bool × Fin (wLen + 1),
              8 * D.condErr O x p.1 p.2.val (D.gVal p.1 x (List.ofFn w))) / (2 ^ wLen : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => hpt w) h2wPos.le
        _ = ∑ p : Bool × Fin (wLen + 1),
              8 * ((∑ w : BitString wLen,
                D.condErr O x p.1 p.2.val (D.gVal p.1 x (List.ofFn w))) / (2 ^ wLen : ℝ)) := by
            rw [Finset.sum_comm, Finset.sum_div]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.mul_sum, mul_div_assoc]
        _ ≤ ∑ _p : Bool × Fin (wLen + 1),
              8 * (1 / ((4096 * D.M x.length * (wLen + 1) : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hk : p.2.val ≤ wLen := Nat.lt_succ_iff.mp p.2.isLt
            rw [D.avg_condErr_eq O x p.1 hk]
            have hOinv := hO (ueAuxEncode x p.1 p.2.val)
            have hfail : 1 - invertSuccessProb (D.ueAIF.eval (ueAuxEncode x p.1 p.2.val))
                (D.ueAIF.inputLen (ueAuxEncode x p.1 p.2.val).length)
                (fun y => O (ueAuxEncode x p.1 p.2.val, y)) ≤
                1 / ((D.qUE.eval
                  (D.ueAIF.inputLen (ueAuxEncode x p.1 p.2.val).length) : ℕ) : ℝ) := by
              linarith
            have hqGe : 4096 * D.M x.length * (wLen + 1) ≤
                D.qUE.eval (D.ueAIF.inputLen (ueAuxEncode x p.1 p.2.val).length) := by
              have hxLeIn : x.length ≤ D.ueAIF.inputLen (ueAuxEncode x p.1 p.2.val).length := by
                have h1 := length_ueAuxEncode_ge x p.1 p.2.val
                simp only [D.ueAIF_eq.2, inPoly_eq, Polynomial.eval_add, Polynomial.eval_X,
                  Polynomial.eval_pow]
                omega
              have hmono := s2_poly_eval_mono (q := D.qUE) hxLeIn
              have hMle : D.M x.length ≤ 2 * (majorityReps * D.qB.eval x.length + 1) := by
                simpa [Q_eq, Q0_eq] using D.M_le_two_Q x.length
              have hWle : wLen + 1 ≤ D.W_poly.eval x.length + 1 :=
                Nat.add_le_add_right (D.W_le_W_poly x.length) 1
              have hbase : 4096 * D.M x.length * (wLen + 1) ≤ D.qUE.eval x.length := by
                simp only [qUE, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
                  Polynomial.eval_one]
                exact Nat.mul_le_mul (Nat.mul_le_mul_left 4096 hMle) hWle
              exact hbase.trans hmono
            have hposDen : (0 : ℝ) < ((4096 * D.M x.length * (wLen + 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide) (D.M_pos _)) (Nat.succ_pos _)
            have hdivLe :
                1 / ((D.qUE.eval
                  (D.ueAIF.inputLen (ueAuxEncode x p.1 p.2.val).length) : ℕ) : ℝ) ≤
                1 / ((4096 * D.M x.length * (wLen + 1) : ℕ) : ℝ) :=
              one_div_le_one_div_of_le hposDen (by exact_mod_cast hqGe)
            nlinarith
        _ = 1 / (256 * (D.M x.length : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
              Nat.cast_one]
            have hWne : ((wLen : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hMpos.ne', hWne]
            norm_num
    have hsum3 : (1 / (256 * (D.M x.length : ℝ)) + 1 / (256 * (D.M x.length : ℝ)) +
        1 / (512 * (D.M x.length : ℝ))) * (D.M x.length : ℝ) = 5 / 512 := by
      field_simp [hMpos.ne']; norm_num
    nlinarith
  constructor
  · intro hx
    have h1 := hampErr.1 hx
    have hsumIdeal := s2_bool_pmf_toReal_add (D.R_amp.eval (D.idealOracle O x) x)
    have h2 := (abs_le.mp hdist).1
    rw [UEData.R_amp_eq] at hsumIdeal h2
    linarith
  · intro hx
    have h1 := hampErr.2 hx
    have hsumSim := s2_bool_pmf_toReal_add (D.ueReduction.eval O x)
    have h2 := (abs_le.mp hdist).2
    rw [UEData.R_amp_eq] at h2
    linarith

end UEData

/-! ### Theorem 11 -/

/-- **Theorem 11**: If there is a nonadaptive black-box reduction from an NP-hard language `L`
to `(1 - 1/p)`-avoiding an auxiliary-input generator `G` with linear stretch
`ℓ(n) > (1 + ε) · n` (`ε > 0`), then `NP ⊈ BPP` implies the existence of an infinitely-often
one-way function. -/
theorem theorem_11 (G : AuxInputFunction) (p : Polynomial ℕ) (hp : ∀ n, 0 < p.eval n)
    (ε : ℝ) (hε : 0 < ε)
    (hstretch : ∀ k, (1 + ε) * (G.inputLen k : ℝ) < (G.outputLen k : ℝ))
    (L : Set (List Bool)) (hL : NPHard encBits L)
    (R : NonadaptiveOraclePPT (List Bool × List Bool) Bool (encPair encBits encBits) encBool)
    (hR : IsNonadaptiveBBReductionToAvoid L G (fun n => 1 / ((p.eval n : ℕ) : ℝ)) R) :
    ¬ (NP encBits ⊆ BPP encBits) → ∃ s l fn, IsIOOneWayFunction s l fn := by
  let cε : ℕ := Nat.ceil (1 / ε) + 1
  have hcε_pos : 1 ≤ cε := by omega
  have h1_le_cε : (1 : ℝ) ≤ (cε : ℝ) * ε := by
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have hge : 1 / ε ≤ (cε : ℝ) := by
      simp only [cε, Nat.cast_add, Nat.cast_one]; linarith
    have := mul_le_mul_of_nonneg_right hge hε.le
    rwa [one_div_mul_cancel hε.ne'] at this
  have hstrict : ∀ k, G.inputLen k < G.outputLen k := by
    intro k
    have h := hstretch k
    have hnn : (0 : ℝ) ≤ ε * (G.inputLen k : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
    have hlt : (G.inputLen k : ℝ) < (G.outputLen k : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hcε_stretch : ∀ k, G.inputLen k ≤ cε * (G.outputLen k - G.inputLen k) := by
    intro k
    by_cases h0 : G.inputLen k = 0
    · simp [h0]
    · have h := hstretch k
      have hgap : ε * (G.inputLen k : ℝ) < ((G.outputLen k - G.inputLen k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hstrict k).le]; linarith
      have hmul : (G.inputLen k : ℝ) ≤
          (cε : ℝ) * ((G.outputLen k - G.inputLen k : ℕ) : ℝ) := by
        have hc0 : (0 : ℝ) ≤ (cε : ℝ) := Nat.cast_nonneg _
        have h1 : (G.inputLen k : ℝ) ≤ (cε : ℝ) * ε * (G.inputLen k : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (G.inputLen k)]
        nlinarith
      exact_mod_cast hmul
  obtain ⟨qB₀, hqB₀⟩ := R.query_bounds
  obtain ⟨sG, hsG⟩ := s2_exists_poly_bound_unary G.inputLen_poly
  let D : UEData G p R :=
    { cε := cε
      hcε_pos := hcε_pos
      hcε_stretch := hcε_stretch
      hstrict := hstrict
      hp := hp
      qB := qB₀ + Polynomial.C 2
      hqB_ge2 := fun m => by simp
      hqB := fun x r hr => by
        obtain ⟨h1, h2⟩ := hqB₀ x r hr
        refine ⟨by simp; omega, fun q hq => ?_⟩
        have hqle := h2 q hq
        simp only [Polynomial.eval_add, Polynomial.eval_C]
        omega
      sG := sG
      hsG := hsG }
  exact theorem_8 D.ueAIF D.qUE D.qUE_pos L hL D.ueReduction (D.ueReduction_isBBReduction hR)

end Papers.lipics_itcs_2021_29
