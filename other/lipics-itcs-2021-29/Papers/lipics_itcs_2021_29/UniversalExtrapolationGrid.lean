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

public import Papers.lipics_itcs_2021_29.UniversalExtrapolationDef
public import Papers.lipics_itcs_2021_29.UniversalExtrapolationTrial

import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product

/-!
# Universal Extrapolation Product-Grid Law and Hoeffding Concentration

This module connects the single-query simulator `UEData.simQuery` in the large-gap regime to the
independent Bernoulli trial grid `UEData.simGridPMF` (`simQuery_large_eq_map_grid`) and proves
that the empirical preimage-size estimator `UEData.hatKFromGrid` is accurate within a factor of
`8` except with probability at most `1 / (512 * M)` (`grid_accurate_prob_le`).
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM
open scoped BigOperators ENNReal

namespace UEData

variable {G : AuxInputFunction} {p : Polynomial ℕ}
variable {R : NonadaptiveOraclePPT (List Bool × List Bool) Bool (encPair encBits encBits) encBool}

/-! ### Product law and Hoeffding concentration for `simQuery` -/

/-- Independent product distribution of all `2 * (W + 1) * T` Bernoulli trial outcomes for a single
query `q` in `simQuery`. -/
@[expose] noncomputable def simGridPMF (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (q : List Bool × List Bool) :
    PMF ((Bool × Fin (D.W x.length + 1)) → (Fin (D.T x.length) → Bool)) :=
  PMF.pi fun p => PMF.pi fun _ => D.trialPMF O x p.1 p.2.val (valOf p.1 q)

/-- Compute `hat_k(b)` directly from the `(Bool × Fin (W + 1)) → (Fin T → Bool)` hit grid. -/
@[expose] noncomputable def hatKFromGrid (D : UEData G p R) (m : ℕ)
    (g : (Bool × Fin (D.W m + 1)) → (Fin (D.T m) → Bool)) (b : Bool) : ℕ :=
  (((List.range (D.W m + 1)).filter fun k =>
    let hits := ((List.range (D.T m)).filter fun j =>
      if hk : k < D.W m + 1 then if hj : j < D.T m then g (b, ⟨k, hk⟩) ⟨j, hj⟩ else false
      else false).length
    decide (3 * D.T m ≤ 8 * hits)).reverse).getD 0 0

private theorem list_filter_ofFn_length {n : ℕ} (f : Fin n → Bool) :
    (((List.range n).filter fun j => if hj : j < n then f ⟨j, hj⟩ else false).length : ℝ) =
      ∑ j : Fin n, if f j then (1 : ℝ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil, Fin.sum_univ_castSucc]
    have hpref : (List.range n).filter (fun j => if hj : j < n + 1 then f ⟨j, hj⟩ else false) =
        (List.range n).filter
          (fun j => if hj : j < n then f (Fin.castSucc ⟨j, hj⟩) else false) := by
      refine List.filter_congr fun j hj => ?_
      have hjn : j < n := List.mem_range.mp hj
      simp only [hjn, Nat.lt_succ_of_lt hjn, ↓reduceDIte]
      rfl
    rw [hpref, Nat.cast_add, ih (fun j => f j.castSucc)]
    have hlt : n < n + 1 := Nat.lt_succ_self n
    simp only [hlt, ↓reduceDIte]
    have hlast : (⟨n, hlt⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [hlast]
    cases f (Fin.last n) <;> simp

private theorem exp_hoeffding_trial_le (D : UEData G p R) (m : ℕ) :
    Real.exp (-2 * (D.T m : ℝ) * (1 / 4 : ℝ) ^ 2) ≤
      1 / ((2 ^ 10 * D.M m * (D.W m + 1) : ℕ) : ℝ) := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  set N : ℕ := 11 + D.tLen m + D.W m
  have harg : -2 * (D.T m : ℝ) * (1 / 4 : ℝ) ^ 2 = -(N : ℝ) := by
    simp only [T_eq, N, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [harg, Real.exp_neg, ← one_div]
  have h2N : (2 : ℝ) ^ N ≤ Real.exp (N : ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hexp1 N
    rwa [← Real.exp_nat_mul, mul_one] at h
  have hnat : 2 ^ 10 * D.M m * (D.W m + 1) ≤ 2 ^ N := by
    have hWle : D.W m + 1 ≤ 2 ^ (D.W m + 1) := by
      have := Nat.lt_two_pow_self (n := D.W m + 1)
      omega
    calc 2 ^ 10 * D.M m * (D.W m + 1)
        ≤ 2 ^ 10 * 2 ^ D.tLen m * 2 ^ (D.W m + 1) :=
          Nat.mul_le_mul_left _ hWle
      _ = 2 ^ N := by
          rw [← pow_add, ← pow_add]
          congr 1; simp only [N]; omega
  have hreal : ((2 ^ 10 * D.M m * (D.W m + 1) : ℕ) : ℝ) ≤ Real.exp (N : ℝ) :=
    (by exact_mod_cast hnat : ((2 ^ 10 * D.M m * (D.W m + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ N).trans h2N
  have hpos : (0 : ℝ) < ((2 ^ 10 * D.M m * (D.W m + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide) (D.M_pos m)) (Nat.succ_pos _)
  exact one_div_le_one_div_of_le hpos hreal

private theorem pi_upper_tail_le (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (q : List Bool × List Bool)
    (b : Bool) (k : Fin (D.W x.length + 1))
    (hprob : D.trialProb O x b k.val (valOf b q) ≤ 1 / 8) :
    ((D.simGridPMF O x q).toOuterMeasure {g |
      3 * D.T x.length ≤ 8 * ((List.range (D.T x.length)).filter fun j =>
        if hj : j < D.T x.length then g (b, k) ⟨j, hj⟩ else false).length}).toReal ≤
      1 / ((2 ^ 10 * D.M x.length * (D.W x.length + 1) : ℕ) : ℝ) := by
  let p_row : PMF (Fin (D.T x.length) → Bool) :=
    PMF.pi fun _ => D.trialPMF O x b k.val (valOf b q)
  have hproj : (D.simGridPMF O x q).map (fun g => g (b, k)) = p_row :=
    PMF.pi_map_eval _ (b, k)
  let score : Fin (D.T x.length) → Bool → ℝ := fun _ c => if c then 1 else 0
  have hscore : ∀ j c, c ∈ (D.trialPMF O x b k.val (valOf b q)).support →
      score j c ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ c _; cases c <;> simp [score]
  have hmean : ∀ j : Fin (D.T x.length),
      (∑ c : Bool, (D.trialPMF O x b k.val (valOf b q) c).toReal * score j c) =
      D.trialProb O x b k.val (valOf b q) := by
    intro j; simp [score, trialProb_eq]
  have hle : ((D.simGridPMF O x q).toOuterMeasure {g |
      3 * D.T x.length ≤ 8 * ((List.range (D.T x.length)).filter fun j =>
        if hj : j < D.T x.length then g (b, k) ⟨j, hj⟩ else false).length}).toReal ≤
      (p_row.toOuterMeasure {v |
        (∑ j : Fin (D.T x.length), ∑ c : Bool,
          (D.trialPMF O x b k.val (valOf b q) c).toReal * score j c) +
          (Fintype.card (Fin (D.T x.length)) : ℝ) * (1 / 4) ≤
        ∑ j : Fin (D.T x.length), score j (v j)}).toReal := by
    have hmap : (D.simGridPMF O x q).toOuterMeasure {g |
        3 * D.T x.length ≤ 8 * ((List.range (D.T x.length)).filter fun j =>
          if hj : j < D.T x.length then g (b, k) ⟨j, hj⟩ else false).length} =
        p_row.toOuterMeasure {v |
          3 * D.T x.length ≤ 8 * ((List.range (D.T x.length)).filter fun j =>
            if hj : j < D.T x.length then v ⟨j, hj⟩ else false).length} := by
      rw [← hproj, PMF.toOuterMeasure_map_apply]; rfl
    rw [hmap]
    refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_mono _ ?_)
    intro v hv
    have hv' : 3 * D.T x.length ≤ 8 * ((List.range (D.T x.length)).filter fun j =>
        if hj : j < D.T x.length then v ⟨j, hj⟩ else false).length := hv.1
    change _ ≤ _
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcnt : (∑ j : Fin (D.T x.length), score j (v j)) =
        (((List.range (D.T x.length)).filter fun j =>
          if hj : j < D.T x.length then v ⟨j, hj⟩ else false).length : ℝ) :=
      (list_filter_ofFn_length v).symm
    rw [hcnt]
    have hvR : (3 : ℝ) * (D.T x.length : ℝ) ≤
        8 * (((List.range (D.T x.length)).filter fun j =>
          if hj : j < D.T x.length then v ⟨j, hj⟩ else false).length : ℝ) := by
      exact_mod_cast hv'
    nlinarith
  refine hle.trans ((PMF.pi_sum_ge_mean_add_card_mul _ score hscore (by norm_num)).trans ?_)
  simpa only [Fintype.card_fin] using D.exp_hoeffding_trial_le x.length

private theorem pi_lower_tail_le (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (q : List Bool × List Bool)
    (b : Bool) (k : Fin (D.W x.length + 1))
    (hprob : 5 / 8 ≤ D.trialProb O x b k.val (valOf b q)) :
    ((D.simGridPMF O x q).toOuterMeasure {g |
      ¬ (3 * D.T x.length ≤ 8 * ((List.range (D.T x.length)).filter fun j =>
        if hj : j < D.T x.length then g (b, k) ⟨j, hj⟩ else false).length)}).toReal ≤
      1 / ((2 ^ 10 * D.M x.length * (D.W x.length + 1) : ℕ) : ℝ) := by
  let p_row : PMF (Fin (D.T x.length) → Bool) :=
    PMF.pi fun _ => D.trialPMF O x b k.val (valOf b q)
  have hproj : (D.simGridPMF O x q).map (fun g => g (b, k)) = p_row :=
    PMF.pi_map_eval _ (b, k)
  let score : Fin (D.T x.length) → Bool → ℝ := fun _ c => if c then 1 else 0
  have hscore : ∀ j c, c ∈ (D.trialPMF O x b k.val (valOf b q)).support →
      score j c ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ c _; cases c <;> simp [score]
  have hmean : ∀ j : Fin (D.T x.length),
      (∑ c : Bool, (D.trialPMF O x b k.val (valOf b q) c).toReal * score j c) =
      D.trialProb O x b k.val (valOf b q) := by
    intro j; simp [score, trialProb_eq]
  have hle : ((D.simGridPMF O x q).toOuterMeasure {g |
      ¬ (3 * D.T x.length ≤ 8 * ((List.range (D.T x.length)).filter fun j =>
        if hj : j < D.T x.length then g (b, k) ⟨j, hj⟩ else false).length)}).toReal ≤
      (p_row.toOuterMeasure {v |
        ∑ j : Fin (D.T x.length), score j (v j) ≤
          (∑ j : Fin (D.T x.length), ∑ c : Bool,
            (D.trialPMF O x b k.val (valOf b q) c).toReal * score j c) -
          (Fintype.card (Fin (D.T x.length)) : ℝ) * (1 / 4)}).toReal := by
    have hmap : (D.simGridPMF O x q).toOuterMeasure {g |
        ¬ (3 * D.T x.length ≤ 8 * ((List.range (D.T x.length)).filter fun j =>
          if hj : j < D.T x.length then g (b, k) ⟨j, hj⟩ else false).length)} =
        p_row.toOuterMeasure {v |
          ¬ (3 * D.T x.length ≤ 8 * ((List.range (D.T x.length)).filter fun j =>
            if hj : j < D.T x.length then v ⟨j, hj⟩ else false).length)} := by
      rw [← hproj, PMF.toOuterMeasure_map_apply]; rfl
    rw [hmap]
    refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_mono _ ?_)
    intro v hv
    have hv' : ¬ (3 * D.T x.length ≤ 8 * ((List.range (D.T x.length)).filter fun j =>
        if hj : j < D.T x.length then v ⟨j, hj⟩ else false).length) := hv.1
    change _ ≤ _
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcnt : (∑ j : Fin (D.T x.length), score j (v j)) =
        (((List.range (D.T x.length)).filter fun j =>
          if hj : j < D.T x.length then v ⟨j, hj⟩ else false).length : ℝ) :=
      (list_filter_ofFn_length v).symm
    rw [hcnt]
    have hvR : 8 * (((List.range (D.T x.length)).filter fun j =>
        if hj : j < D.T x.length then v ⟨j, hj⟩ else false).length : ℝ) ≤
        (3 : ℝ) * (D.T x.length : ℝ) := by
      exact_mod_cast (Nat.lt_of_not_ge hv').le
    nlinarith
  refine hle.trans ((PMF.pi_sum_le_mean_sub_card_mul _ score hscore (by norm_num)).trans ?_)
  simpa only [Fintype.card_fin] using D.exp_hoeffding_trial_le x.length

/-- Relate `simQuery` in the large-gap regime to `simGridPMF` via exact slot indexing. -/
theorem simQuery_large_eq_map_grid (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (q : List Bool × List Bool)
    (hbig : (D.isSmall x.length q.1 && decide (q.1.length ≤ D.qB.eval x.length)) = false) :
    D.simQuery O x q = (D.simGridPMF O x q).map fun g =>
      decide (D.hatKFromGrid x.length g true + G.inputLen q.1.length + D.tLen x.length + 15 <
        D.hatKFromGrid x.length g false) := by
  classical
  set wLen := D.W x.length
  set tCnt := D.T x.length
  set bLen := D.B x.length
  set N := D.perQ x.length
  let slotIdx (b : Bool) (k : Fin (wLen + 1)) (j : Fin tCnt) : ℕ :=
    ((if b then 1 else 0) * (wLen + 1) + k.val) * tCnt + j.val
  let slotList : List (Bool × Fin (wLen + 1) × Fin tCnt) :=
    [false, true].flatMap fun b =>
      (List.finRange (wLen + 1)).flatMap fun k =>
        (List.finRange tCnt).map fun j => (b, k, j)
  have hslotLen : slotList.length = N := by
    simp only [slotList, N, perQ_eq, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring
  have hslotGet : ∀ (b : Bool) (k : Fin (wLen + 1)) (j : Fin tCnt),
      ∃ hidx : slotIdx b k j < slotList.length, slotList[slotIdx b k j]'hidx = (b, k, j) := by
    intro b k j
    have hidx : slotIdx b k j < slotList.length := by
      rw [hslotLen]
      dsimp only [slotIdx, N]
      rw [perQ_eq]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
        have hkLt : k.val < wLen + 1 := k.isLt
        have hjLt : j.val < tCnt := j.isLt
        have h1 : (k.val + 1) * tCnt ≤ (wLen + 1) * tCnt := Nat.mul_le_mul_right _ hkLt
        have h2 : (k.val + 1) * tCnt = k.val * tCnt + tCnt := Nat.succ_mul _ _
        have h3 : (wLen + 1) * tCnt ≤ (2 * (wLen + 1)) * tCnt := Nat.mul_le_mul_right _ (by omega)
        change k.val * tCnt + j.val < 2 * (wLen + 1) * tCnt
        omega
      · simp only [↓reduceIte, one_mul]
        have hkLt : k.val < wLen + 1 := k.isLt
        have hjLt : j.val < tCnt := j.isLt
        have h1 : (wLen + 1 + k.val + 1) * tCnt ≤ (2 * (wLen + 1)) * tCnt :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (wLen + 1 + k.val + 1) * tCnt = (wLen + 1 + k.val) * tCnt + tCnt :=
          Nat.succ_mul _ _
        change (wLen + 1 + k.val) * tCnt + j.val < 2 * (wLen + 1) * tCnt
        omega
    refine ⟨hidx, ?_⟩
    have hflat_get : ∀ (b' : Bool) (k' : Fin (wLen + 1)) (j' : Fin tCnt),
        (((List.finRange (wLen + 1)).flatMap fun k0 =>
            (List.finRange tCnt).map fun j0 => (b', k0, j0))[k'.val * tCnt + j'.val]'(by
          simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
            List.sum_replicate, smul_eq_mul]
          have h1 : (k'.val + 1) * tCnt ≤ (wLen + 1) * tCnt := Nat.mul_le_mul_right _ k'.isLt
          have h2 : (k'.val + 1) * tCnt = k'.val * tCnt + tCnt := Nat.succ_mul _ _
          have := j'.isLt; omega)) = (b', k', j') := by
      intro b' k' j'
      have hgen : ∀ (l : List (Fin (wLen + 1))) (a : ℕ) (ha : a < l.length) (j0 : Fin tCnt),
          ((l.flatMap fun k0 => (List.finRange tCnt).map fun j1 =>
            (b', k0, j1))[a * tCnt + j0.val]'(by
            simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
              List.sum_replicate, smul_eq_mul]
            have h1 : (a + 1) * tCnt ≤ l.length * tCnt := Nat.mul_le_mul_right _ ha
            have h2 : (a + 1) * tCnt = a * tCnt + tCnt := Nat.succ_mul _ _
            have := j0.isLt; omega)) = (b', l[a]'ha, j0) := by
        intro l
        induction l with
        | nil => intro a ha; simp at ha
        | cons hd tl ih =>
          intro a ha j0
          simp only [List.flatMap_cons]
          cases a with
          | zero =>
            simp only [Nat.zero_mul, zero_add]
            rw [List.getElem_append_left (by simp [j0.isLt])]
            simp
          | succ a =>
            have hlenHd : ((List.finRange tCnt).map fun j1 => (b', hd, j1)).length = tCnt := by
              simp
            have hge : tCnt ≤ (a + 1) * tCnt + j0.val := by
              rw [Nat.succ_mul]; omega
            rw [List.getElem_append_right (by omega)]
            have hsub : (a + 1) * tCnt + j0.val -
                ((List.finRange tCnt).map fun j1 => (b', hd, j1)).length = a * tCnt + j0.val := by
              rw [hlenHd, Nat.succ_mul]; omega
            simp only [hsub, List.getElem_cons_succ]
            exact ih a (Nat.lt_of_succ_lt_succ ha) j0
      have := hgen (List.finRange (wLen + 1)) k'.val (by simp [k'.isLt]) j'
      simpa using this
    simp only [slotList, slotIdx, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      rw [List.getElem_append_left]
      exact hflat_get false k j
    · simp only [↓reduceIte, one_mul]
      have hlenF : ((List.finRange (wLen + 1)).flatMap fun k0 =>
          (List.finRange tCnt).map fun j0 => (false, k0, j0)).length = (wLen + 1) * tCnt := by
        simp [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
          List.sum_replicate]
      have hmulEq : (wLen + 1 + k.val) * tCnt = (wLen + 1) * tCnt + k.val * tCnt := by ring
      rw [List.getElem_append_right (by rw [hlenF, hmulEq]; omega)]
      have hsub : ((wLen + 1 + k.val) * tCnt + j.val) -
          ((List.finRange (wLen + 1)).flatMap fun k0 =>
            (List.finRange tCnt).map fun j0 => (false, k0, j0)).length = k.val * tCnt + j.val := by
        rw [hlenF, hmulEq]; omega
      simp only [hsub]
      exact hflat_get true k j
  let queryOfSlot (s : Bool × Fin (wLen + 1) × Fin tCnt) (seg : List Bool) :
      List Bool × List Bool :=
    let aux := ueAuxEncode x s.1 s.2.1.val
    let outLen := D.outPoly.eval aux.length
    let H := seg.take (s.2.1.val * wLen)
    let u := (seg.drop (s.2.1.val * wLen)).take s.2.1.val
    (aux, ueOutEncode outLen (valOf s.1 q) H u)
  let checkSlot (s : Bool × Fin (wLen + 1) × Fin tCnt) (seg : List Bool) (ans : List Bool) : Bool :=
    let qp := queryOfSlot s seg
    D.ueCheckInv qp.1 qp.2 ans
  have hqEq : ∀ blk : List Bool,
      D.ueQueriesForOne x q blk =
        slotList.zipIdx.map fun p => queryOfSlot p.1 ((blk.drop (p.2 * bLen)).take bLen) := by
    intro blk
    refine List.ext_getElem (by simp [D.length_ueQueriesForOne, hslotLen, N]) fun i h1 h2 => ?_
    have hiN : i < N := by rw [D.length_ueQueriesForOne] at h1; exact h1
    have htPos : 0 < tCnt := by simp [tCnt, T_eq]
    let jVal := i % tCnt
    let q1 := i / tCnt
    let kVal := q1 % (wLen + 1)
    let bVal : Bool := decide (wLen + 1 ≤ q1)
    have hjLt : jVal < tCnt := Nat.mod_lt i htPos
    have hkLt : kVal < wLen + 1 := Nat.mod_lt q1 (Nat.succ_pos _)
    have hq1Lt : q1 < 2 * (wLen + 1) := by
      have : i < (2 * (wLen + 1)) * tCnt := by simpa [N, perQ_eq] using hiN
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hiDecomp : i = slotIdx bVal ⟨kVal, hkLt⟩ ⟨jVal, hjLt⟩ := by
      dsimp only [slotIdx]
      have hdiv : i = q1 * tCnt + jVal := by
        simpa [Nat.mul_comm, q1, jVal] using (Nat.div_add_mod i tCnt).symm
      rw [hdiv]; congr 1
      have hq1Eq : q1 = (if bVal then 1 else 0) * (wLen + 1) + kVal := by
        simp only [bVal, kVal]
        by_cases hle : wLen + 1 ≤ q1
        · simp only [hle, decide_true, ↓reduceIte, one_mul]
          have hsub : q1 % (wLen + 1) = q1 - (wLen + 1) := by
            rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
          omega
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
          exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hq1Eq]
    obtain ⟨hidx, hget⟩ := hslotGet bVal ⟨kVal, hkLt⟩ ⟨jVal, hjLt⟩
    have hR : (slotList.zipIdx.map fun p =>
        queryOfSlot p.1 ((blk.drop (p.2 * bLen)).take bLen))[i]'h2 =
        queryOfSlot (bVal, ⟨kVal, hkLt⟩, ⟨jVal, hjLt⟩) ((blk.drop (i * bLen)).take bLen) := by
      simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
      have hslot_i : slotList[i]'(by rw [hslotLen]; exact hiN) =
          (bVal, ⟨kVal, hkLt⟩, ⟨jVal, hjLt⟩) := by
        simpa only [← hiDecomp] using hget
      rw [hslot_i]
    rw [hR]
    have hL : (D.ueQueriesForOne x q blk)[i]'h1 =
        D.ueQueryAt x q blk bVal kVal jVal := by
      have hflatEq : D.ueQueriesForOne x q blk =
          slotList.map fun s => D.ueQueryAt x q blk s.1 s.2.1.val s.2.2.val := by
        simp only [ueQueriesForOne_eq, ueQueryAt_eq, slotList, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]
        have hfinMap : ∀ (m : ℕ) {α : Type} (f : ℕ → α),
            (List.range m).map f = (List.finRange m).map (fun i => f i.val) := by
          intro m _ f
          refine List.ext_getElem (by simp) fun j h1' h2' => by simp
        have hfin : ∀ (m : ℕ) {α : Type} (f : ℕ → List α),
            (List.range m).flatMap f = (List.finRange m).flatMap (fun i => f i.val) := by
          intro m _ f
          change ((List.range m).map f).flatten = ((List.finRange m).map (fun i => f i.val)).flatten
          rw [hfinMap]
        congr 1
        · rw [hfin]; refine List.flatMap_congr fun k _ => ?_; rw [hfinMap]
        · rw [hfin]; refine List.flatMap_congr fun k _ => ?_; rw [hfinMap]
      simp only [hflatEq, List.getElem_map]
      have hslot_i : slotList[i]'(by rw [hslotLen]; exact hiN) =
          (bVal, ⟨kVal, hkLt⟩, ⟨jVal, hjLt⟩) := by
        simpa only [← hiDecomp] using hget
      rw [hslot_i]
    rw [hL]
    rw [ueQueryAt_eq]; dsimp only [queryOfSlot]
    have hW_eq : D.W x.length = wLen := rfl
    have hT_eq : D.T x.length = tCnt := rfl
    have hB_eq : D.B x.length = bLen := rfl
    have hiRaw : ((if bVal then 1 else 0) * (wLen + 1) + kVal) * tCnt + jVal = i :=
      hiDecomp.symm
    rw [hW_eq, hT_eq, hB_eq, hiRaw]
  have hvecLaw :
      (uniformList (slotList.length * bLen)).bind (fun blk =>
        (sampleAnswers O (slotList.zipIdx.map fun p =>
          queryOfSlot p.1 ((blk.drop (p.2 * bLen)).take bLen))).map fun ans =>
          slotList.zipIdx.map fun p =>
            checkSlot p.1 ((blk.drop (p.2 * bLen)).take bLen) (ans.getD p.2 [])) =
      sampleAnswers (fun s => D.trialPMF O x s.1 s.2.1.val (valOf s.1 q)) slotList := by
    have hslotLaw : ∀ s : Bool × Fin (wLen + 1) × Fin tCnt,
        (uniformList bLen).bind (fun seg =>
          (O (queryOfSlot s seg)).map fun a => checkSlot s seg a) =
        D.trialPMF O x s.1 s.2.1.val (valOf s.1 q) := fun _ => rfl
    have h1 : ∀ (qFn : Bool × Fin (wLen + 1) × Fin tCnt → List Bool → List Bool × List Bool)
        (cFn : Bool × Fin (wLen + 1) × Fin tCnt → List Bool → List Bool → Bool)
        (ls : List (Bool × Fin (wLen + 1) × Fin tCnt)),
        (uniformList (ls.length * bLen)).bind (fun blk =>
          (sampleAnswers O (ls.zipIdx.map fun p =>
            qFn p.1 ((blk.drop (p.2 * bLen)).take bLen))).map fun ans =>
            ls.zipIdx.map fun p =>
              cFn p.1 ((blk.drop (p.2 * bLen)).take bLen) (ans.getD p.2 [])) =
        sampleAnswers (fun s => (uniformList bLen).bind fun seg =>
          (O (qFn s seg)).map fun a => cFn s seg a) ls := by
      intro qFn cFn ls
      induction ls using List.reverseRecOn with
      | nil =>
        have hconst : (fun _ : List (List Bool) => ([] : List Bool)) = Function.const _ [] := rfl
        simp [sampleAnswers_nil, hconst]
      | append_singleton ls s ih =>
        have hlen : (ls ++ [s]).length * bLen = ls.length * bLen + bLen := by simp [Nat.add_mul]
        rw [hlen, uniformList_add]
        simp only [PMF.bind_bind]
        have hstep :
            (uniformList (ls.length * bLen)).bind (fun rf =>
              (uniformList bLen).map (rf ++ ·) |>.bind fun blk =>
                (sampleAnswers O ((ls ++ [s]).zipIdx.map fun p =>
                  qFn p.1 ((blk.drop (p.2 * bLen)).take bLen))).map fun ans =>
                  (ls ++ [s]).zipIdx.map fun p =>
                    cFn p.1 ((blk.drop (p.2 * bLen)).take bLen) (ans.getD p.2 [])) =
            ((uniformList (ls.length * bLen)).bind fun rf =>
              (sampleAnswers O (ls.zipIdx.map fun p =>
                qFn p.1 ((rf.drop (p.2 * bLen)).take bLen))).map fun af =>
                ls.zipIdx.map fun p =>
                  cFn p.1 ((rf.drop (p.2 * bLen)).take bLen) (af.getD p.2 [])).bind fun prev =>
              ((uniformList bLen).bind fun seg =>
                (O (qFn s seg)).map fun a => cFn s seg a).map fun last =>
                prev ++ [last] := by
          rw [PMF.bind_bind]
          refine s2_bind_congr_support _ _ _ fun rf hrf => ?_
          have hrfLen : rf.length = ls.length * bLen := length_of_mem_support_uniformList hrf
          rw [PMF.bind_map, PMF.bind_map]
          dsimp only [Function.comp_def]
          have hzipSplit : (ls ++ [s]).zipIdx = ls.zipIdx ++ [(s, ls.length)] := by
            simp [List.zipIdx_append]
          have hinner : ∀ rl ∈ (uniformList bLen).support,
              (sampleAnswers O ((ls ++ [s]).zipIdx.map fun p =>
                qFn p.1 (((rf ++ rl).drop (p.2 * bLen)).take bLen))).map (fun ans =>
                  (ls ++ [s]).zipIdx.map fun p =>
                    cFn p.1 (((rf ++ rl).drop (p.2 * bLen)).take bLen) (ans.getD p.2 [])) =
              (sampleAnswers O (ls.zipIdx.map fun p =>
                qFn p.1 ((rf.drop (p.2 * bLen)).take bLen))).bind fun af =>
                (O (qFn s rl)).map fun al =>
                  (ls.zipIdx.map fun p =>
                    cFn p.1 ((rf.drop (p.2 * bLen)).take bLen) (af.getD p.2 [])) ++
                  [cFn s rl al] := by
            intro rl hrl
            have hrlLen : rl.length = bLen := length_of_mem_support_uniformList hrl
            have hslice : ∀ p ∈ ls.zipIdx,
                ((rf ++ rl).drop (p.2 * bLen)).take bLen = (rf.drop (p.2 * bLen)).take bLen := by
              intro p hp
              have hp2 : p.2 < ls.length := by have := List.mem_zipIdx hp; omega
              have hle : p.2 * bLen + bLen ≤ rf.length := by
                rw [hrfLen]
                have h1' : (p.2 + 1) * bLen ≤ ls.length * bLen := Nat.mul_le_mul_right bLen hp2
                have h2' : (p.2 + 1) * bLen = p.2 * bLen + bLen := Nat.succ_mul _ _
                omega
              rw [List.drop_append]
              have h2' : bLen ≤ (rf.drop (p.2 * bLen)).length := by rw [List.length_drop]; omega
              rw [List.take_append_of_le_length h2']
            have hqSplit :
                ((ls ++ [s]).zipIdx.map fun p =>
                  qFn p.1 (((rf ++ rl).drop (p.2 * bLen)).take bLen)) =
                (ls.zipIdx.map fun p => qFn p.1 ((rf.drop (p.2 * bLen)).take bLen)) ++
                [qFn s rl] := by
              rw [hzipSplit, List.map_append, List.map_cons, List.map_nil]
              congr 1
              · exact List.map_congr_left fun p hp => by rw [hslice p hp]
              · rw [← hrfLen, List.drop_left, ← hrlLen, List.take_length]
            rw [hqSplit, sampleAnswers_append, PMF.map_bind]
            refine s2_bind_congr_support _ _ _ fun af haf => ?_
            have hafLen : af.length = ls.length := by
              rw [length_of_mem_support_sampleAnswers O _ haf]; simp
            simp only [sampleAnswers_cons, sampleAnswers_nil, PMF.map_bind, PMF.pure_map]
            refine PMF.map_congr_on_support _ _ _ fun al _ => ?_
            simp only [hzipSplit, List.map_append, List.map_cons, List.map_nil]
            congr 1
            · refine List.map_congr_left fun p hp => ?_
              have hp2 : p.2 < ls.length := by have := List.mem_zipIdx hp; omega
              rw [hslice p hp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega)]
            · have hlastR : ((rf ++ rl).drop (ls.length * bLen)).take bLen = rl := by
                rw [← hrfLen, List.drop_left, ← hrlLen, List.take_length]
              have hlastA : (af ++ [al]).getD ls.length [] = al := by
                rw [List.getD_eq_getElem?_getD, ← hafLen, List.getElem?_append_right le_rfl]
                simp
              rw [hlastR, hlastA]
          rw [s2_bind_congr_support _ _ _ hinner, PMF.bind_comm]
          refine s2_bind_congr_support _ _ _ fun af _ => ?_
          simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
        rw [hstep, ih, sampleAnswers_append]
        refine s2_bind_congr_support _ _ _ fun prev _ => ?_
        simp only [sampleAnswers_cons, sampleAnswers_nil, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
          PMF.bind_map, PMF.map_comp, Function.comp_def]
        rfl
    rw [h1 queryOfSlot checkSlot slotList]
    simp_rw [hslotLaw]
  let toFlat (g : (Bool × Fin (wLen + 1)) → (Fin tCnt → Bool)) : List Bool :=
    slotList.map fun s => g (s.1, s.2.1) s.2.2
  have hgridFlat : (D.simGridPMF O x q).map toFlat =
      sampleAnswers (fun s => D.trialPMF O x s.1 s.2.1.val (valOf s.1 q)) slotList := by
    have hnodup : slotList.Nodup := by
      simp only [slotList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun k _ => (List.nodup_finRange tCnt).map (fun j₁ j₂ h => by simpa using h), ?_⟩
        rw [List.pairwise_iff_getElem]
        intro i₁ i₂ h1 h2 hlt
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro x hx₁ hx₂
        simp only [List.mem_map, List.mem_finRange, true_and] at hx₁ hx₂
        rcases hx₁ with ⟨_, rfl⟩
        rcases hx₂ with ⟨_, heq⟩
        have hval := congrArg (fun t => t.2.1.val) heq
        simp only [List.getElem_finRange, Fin.val_cast] at hval
        exact (Nat.ne_of_lt hlt) hval.symm
      · rw [List.nodup_flatMap]
        refine ⟨fun k _ => (List.nodup_finRange tCnt).map (fun j₁ j₂ h => by simpa using h), ?_⟩
        rw [List.pairwise_iff_getElem]
        intro i₁ i₂ h1 h2 hlt
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro x hx₁ hx₂
        simp only [List.mem_map, List.mem_finRange, true_and] at hx₁ hx₂
        rcases hx₁ with ⟨_, rfl⟩
        rcases hx₂ with ⟨_, heq⟩
        have hval := congrArg (fun t => t.2.1.val) heq
        simp only [List.getElem_finRange, Fin.val_cast] at hval
        exact (Nat.ne_of_lt hlt) hval.symm
      · intro a ha b' hb heq
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ha hb
        rcases ha with ⟨_, _, rfl⟩
        rcases hb with ⟨_, _, rfl⟩
        have := congrArg Prod.fst heq
        cases this
    ext bs
    by_cases hbs : bs.length = slotList.length
    · have hflatPMF : ∀ (ls : List (Bool × Fin (wLen + 1) × Fin tCnt)) (cs : List Bool)
          (hcs : cs.length = ls.length),
          sampleAnswers (fun s => D.trialPMF O x s.1 s.2.1.val (valOf s.1 q)) ls cs =
          ∏ i : Fin ls.length, D.trialPMF O x (ls[i.val]).1 (ls[i.val]).2.1.val
            (valOf (ls[i.val]).1 q) (cs[i.val]'(by omega)) := by
        intro ls
        induction ls with
        | nil =>
          intro cs hcs
          cases cs with
          | nil => simp [sampleAnswers_nil]
          | cons _ _ => simp at hcs
        | cons s ls ih =>
          intro cs hcs
          cases cs with
          | nil => simp at hcs
          | cons c cs =>
            have hcs' : cs.length = ls.length := Nat.succ.inj hcs
            simp only [sampleAnswers_cons, PMF.bind_apply, PMF.map_apply]
            rw [tsum_eq_single c]
            · rw [tsum_eq_single cs]
              · simp only [↓reduceIte, ih cs hcs']
                symm
                exact Fin.prod_univ_succ (n := ls.length) (fun i =>
                  D.trialPMF O x ((s :: ls)[i.val]).1 ((s :: ls)[i.val]).2.1.val
                    (valOf ((s :: ls)[i.val]).1 q)
                    ((c :: cs)[i.val]'(by have := i.isLt; simp [hcs']; omega)))
              · intro cs' hne
                exact ite_eq_right (fun h => hne (List.cons.inj h).2.symm)
            · intro c' hne
              refine mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun a => ?_))
              split_ifs with h
              · exact absurd (List.cons.inj h).1.symm hne
              · rfl
      rw [hflatPMF slotList bs hbs]
      let g0 : (Bool × Fin (wLen + 1)) → (Fin tCnt → Bool) := fun p j =>
        bs[slotIdx p.1 p.2 j]'(by rw [hbs]; exact (hslotGet p.1 p.2 j).1)
      have huniq : ∀ g, toFlat g = bs ↔ g = g0 := by
        intro g
        constructor
        · intro h
          ext p j
          obtain ⟨hidx, hget⟩ := hslotGet p.1 p.2 j
          have hgi : (toFlat g)[slotIdx p.1 p.2 j]'(by rw [List.length_map]; exact hidx) =
              bs[slotIdx p.1 p.2 j]'(by rw [hbs]; exact hidx) := by
            simp only [h]
          simp only [toFlat, List.getElem_map, hget] at hgi
          exact hgi
        · rintro rfl
          refine List.ext_getElem (by simp [toFlat, hbs]) fun i h1 h2 => ?_
          simp only [toFlat, List.getElem_map]
          have hiS : i < slotList.length := by simpa [toFlat] using h1
          set s := slotList[i]'hiS
          obtain ⟨hidx, hget⟩ := hslotGet s.1 s.2.1 s.2.2
          have hidxEq : slotIdx s.1 s.2.1 s.2.2 = i := by
            have hinj := List.nodup_iff_injective_getElem.mp hnodup
            have hfeq : (⟨slotIdx s.1 s.2.1 s.2.2, hidx⟩ : Fin slotList.length) = ⟨i, hiS⟩ :=
              hinj hget
            exact congrArg Fin.val hfeq
          dsimp only [g0]
          simp only [hidxEq]
      rw [PMF.map_apply, tsum_eq_single g0]
      · simp only [(huniq g0).mpr rfl, ↓reduceIte, simGridPMF, PMF.pi_apply]
        rw [← Fintype.prod_prod_type']
        let eAll : ((Bool × Fin (wLen + 1)) × Fin tCnt) ≃ Fin slotList.length :=
          { toFun := fun p => ⟨slotIdx p.1.1 p.1.2 p.2, (hslotGet p.1.1 p.1.2 p.2).1⟩
            invFun := fun i => let s := slotList[i.val]'i.isLt; ((s.1, s.2.1), s.2.2)
            left_inv := fun p => by
              obtain ⟨hidx, hget⟩ := hslotGet p.1.1 p.1.2 p.2
              dsimp only
              rw [hget]
            right_inv := fun i => by
              ext
              set s := slotList[i.val]'i.isLt
              obtain ⟨hidx, hget⟩ := hslotGet s.1 s.2.1 s.2.2
              have hinj := List.nodup_iff_injective_getElem.mp hnodup
              have hfeq : (⟨slotIdx s.1 s.2.1 s.2.2, hidx⟩ : Fin slotList.length) = i :=
                hinj hget
              exact congrArg Fin.val hfeq }
        refine Fintype.prod_equiv eAll _ _ fun p => ?_
        obtain ⟨hidx, hget⟩ := hslotGet p.1.1 p.1.2 p.2
        dsimp only [eAll, Equiv.coe_fn_mk, g0]
        rw [hget]
      · intro g hne
        exact ite_eq_right fun h => hne ((huniq g).mp h.symm)
    · have hL0 : ((D.simGridPMF O x q).map toFlat) bs = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro g
        split_ifs with h
        · exact absurd (by rw [h, List.length_map]) hbs
        · rfl
      have hR0 : sampleAnswers (fun s => D.trialPMF O x s.1 s.2.1.val (valOf s.1 q))
          slotList bs = 0 := by
        by_contra hne
        exact hbs (length_of_mem_support_sampleAnswers _ _ ((PMF.mem_support_iff _ _).mpr hne))
      rw [hL0, hR0]
  let hatKFlat (hitsVec : List Bool) (b : Bool) : ℕ :=
    (((List.range (wLen + 1)).filter fun k =>
      let hits := ((List.range tCnt).filter fun j =>
        hitsVec.getD (((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j) false).length
      decide (3 * tCnt ≤ 8 * hits)).reverse).getD 0 0
  let decFlat (hitsVec : List Bool) : Bool :=
    decide (hatKFlat hitsVec true + G.inputLen q.1.length + D.tLen x.length + 15 <
      hatKFlat hitsVec false)
  have hdecGrid : ∀ g, decFlat (toFlat g) =
      decide (D.hatKFromGrid x.length g true + G.inputLen q.1.length + D.tLen x.length + 15 <
        D.hatKFromGrid x.length g false) := by
    intro g
    have hK : ∀ b, hatKFlat (toFlat g) b = D.hatKFromGrid x.length g b := by
      intro b
      dsimp only [hatKFlat, hatKFromGrid]
      have hfiltK :
          ((List.range (wLen + 1)).filter fun k =>
            let hits := ((List.range tCnt).filter fun j =>
              (toFlat g).getD (((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j) false).length
            decide (3 * tCnt ≤ 8 * hits)) =
          ((List.range (D.W x.length + 1)).filter fun k =>
            let hits := ((List.range (D.T x.length)).filter fun j =>
              if hk : k < D.W x.length + 1 then
                if hj : j < D.T x.length then g (b, ⟨k, hk⟩) ⟨j, hj⟩ else false
              else false).length
            decide (3 * D.T x.length ≤ 8 * hits)) := by
        refine List.filter_congr fun k hk => ?_
        have hkLt : k < wLen + 1 := List.mem_range.mp hk
        have hfiltJ :
            ((List.range tCnt).filter fun j =>
              (toFlat g).getD (((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j) false) =
            ((List.range (D.T x.length)).filter fun j =>
              if hk' : k < D.W x.length + 1 then
                if hj' : j < D.T x.length then g (b, ⟨k, hk'⟩) ⟨j, hj'⟩ else false
              else false) := by
          refine List.filter_congr fun j hj => ?_
          have hjLt : j < tCnt := List.mem_range.mp hj
          obtain ⟨hidx, hget⟩ := hslotGet b ⟨k, hkLt⟩ ⟨j, hjLt⟩
          dsimp only [slotIdx] at hidx hget
          have htoFlat :
              (toFlat g).getD (((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j) false =
              g (b, ⟨k, hkLt⟩) ⟨j, hjLt⟩ := by
            dsimp only [toFlat]
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_map]; exact hidx),
              Option.getD_some, List.getElem_map, hget]
          change ((toFlat g).getD (((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j) false) = _
          rw [htoFlat]
          have h1' : k < D.W x.length + 1 := hkLt
          have h2' : j < D.T x.length := hjLt
          simp [h1', h2']
        dsimp only
        rw [hfiltJ]
      rw [hfiltK]
    dsimp only [decFlat]
    rw [hK true, hK false]
  have hdecSim : ∀ blk ans,
      D.ueSimOne x q blk ans =
        decFlat (slotList.zipIdx.map fun p =>
          checkSlot p.1 ((blk.drop (p.2 * bLen)).take bLen) (ans.getD p.2 [])) := by
    intro blk ans
    simp only [ueSimOne_eq, hbig, Bool.false_eq_true, ↓reduceIte, decFlat]
    have hK : ∀ b, D.ueHatK x q blk ans b =
        hatKFlat (slotList.zipIdx.map fun p =>
          checkSlot p.1 ((blk.drop (p.2 * bLen)).take bLen) (ans.getD p.2 [])) b := by
      intro b
      rw [ueHatK_eq]; dsimp only [hatKFlat]
      have hfiltK :
          ((List.range (D.W x.length + 1)).filter fun k =>
            let aux := ueAuxEncode x b k
            let outLen := D.outPoly.eval aux.length
            let hits := ((List.range (D.T x.length)).filter fun j =>
              let idx := ((if b then 1 else 0) * (D.W x.length + 1) + k) * D.T x.length + j
              let seg := (blk.drop (idx * D.B x.length)).take (D.B x.length)
              let H := seg.take (k * D.W x.length)
              let u := (seg.drop (k * D.W x.length)).take k
              D.ueCheckInv aux (ueOutEncode outLen (valOf b q) H u) (ans.getD idx [])).length
            decide (3 * D.T x.length ≤ 8 * hits)) =
          ((List.range (wLen + 1)).filter fun k =>
            let hits := ((List.range tCnt).filter fun j =>
              (slotList.zipIdx.map fun p =>
                checkSlot p.1 ((blk.drop (p.2 * bLen)).take bLen) (ans.getD p.2 [])).getD
                (((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j) false).length
            decide (3 * tCnt ≤ 8 * hits)) := by
        refine List.filter_congr fun k hk => ?_
        have hkLt : k < wLen + 1 := List.mem_range.mp hk
        have hfiltJ :
            ((List.range (D.T x.length)).filter fun j =>
              let idx := ((if b then 1 else 0) * (D.W x.length + 1) + k) * D.T x.length + j
              let seg := (blk.drop (idx * D.B x.length)).take (D.B x.length)
              let H := seg.take (k * D.W x.length)
              let u := (seg.drop (k * D.W x.length)).take k
              D.ueCheckInv (ueAuxEncode x b k)
                (ueOutEncode (D.outPoly.eval (ueAuxEncode x b k).length) (valOf b q) H u)
                (ans.getD idx [])) =
            ((List.range tCnt).filter fun j =>
              (slotList.zipIdx.map fun p =>
                checkSlot p.1 ((blk.drop (p.2 * bLen)).take bLen) (ans.getD p.2 [])).getD
                (((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j) false) := by
          refine List.filter_congr fun j hj => ?_
          have hjLt : j < tCnt := List.mem_range.mp hj
          obtain ⟨hidx, hget⟩ := hslotGet b ⟨k, hkLt⟩ ⟨j, hjLt⟩
          dsimp only [slotIdx] at hidx hget
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem
              (by simp only [List.length_map, List.length_zipIdx]; exact hidx),
            Option.getD_some, List.getElem_map, List.getElem_zipIdx]
          simp only [zero_add, hget, checkSlot, queryOfSlot, wLen, tCnt, bLen]
        dsimp only
        rw [hfiltJ]
      rw [hfiltK]
    rw [hK true, hK false]
  calc D.simQuery O x q
      = (uniformList (slotList.length * bLen)).bind (fun blk =>
          (sampleAnswers O (slotList.zipIdx.map fun p =>
            queryOfSlot p.1 ((blk.drop (p.2 * bLen)).take bLen))).map fun ans =>
            decFlat (slotList.zipIdx.map fun p =>
              checkSlot p.1 ((blk.drop (p.2 * bLen)).take bLen) (ans.getD p.2 []))) := by
        rw [simQuery_eq]
        have hlenC : D.coinsPerQ x.length = slotList.length * bLen := by
          rw [coinsPerQ_eq]; change N * bLen = slotList.length * bLen; rw [hslotLen]
        rw [hlenC]
        refine s2_bind_congr_support _ _ _ fun blk _ => ?_
        rw [hqEq blk]
        congr 1; funext ans; exact hdecSim blk ans
    _ = ((uniformList (slotList.length * bLen)).bind (fun blk =>
          (sampleAnswers O (slotList.zipIdx.map fun p =>
            queryOfSlot p.1 ((blk.drop (p.2 * bLen)).take bLen))).map fun ans =>
            slotList.zipIdx.map fun p =>
              checkSlot p.1 ((blk.drop (p.2 * bLen)).take bLen)
                (ans.getD p.2 []))).map decFlat := by
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    _ = ((D.simGridPMF O x q).map toFlat).map decFlat := by rw [hvecLaw, hgridFlat]
    _ = (D.simGridPMF O x q).map fun g =>
          decide (D.hatKFromGrid x.length g true + G.inputLen q.1.length + D.tLen x.length + 15 <
            D.hatKFromGrid x.length g false) := by
        rw [PMF.map_comp]; congr 1; funext g; exact hdecGrid g

/-- Combined Hoeffding accuracy for `hatKFromGrid` when `O` has low conditional error at all `k`. -/
theorem grid_accurate_prob_le (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (q : List Bool × List Bool)
    (hS0 : 1 ≤ (D.Sset x false (valOf false q)).card)
    (hS1 : 1 ≤ (D.Sset x true (valOf true q)).card)
    (hgood : ∀ (b : Bool) (k : Fin (D.W x.length + 1)),
      D.condErr O x b k.val (valOf b q) ≤ 1 / 8) :
    ((D.simGridPMF O x q).toOuterMeasure {g |
      ¬ (2 ^ D.hatKFromGrid x.length g false < 8 * (D.Sset x false (valOf false q)).card ∧
         (D.Sset x false (valOf false q)).card < 8 * 2 ^ D.hatKFromGrid x.length g false ∧
         2 ^ D.hatKFromGrid x.length g true < 8 * (D.Sset x true (valOf true q)).card ∧
         (D.Sset x true (valOf true q)).card < 8 * 2 ^ D.hatKFromGrid x.length g true)}).toReal ≤
      1 / (512 * (D.M x.length : ℝ)) := by
  classical
  let hitK (g : (Bool × Fin (D.W x.length + 1)) → (Fin (D.T x.length) → Bool))
      (b : Bool) (k : Fin (D.W x.length + 1)) : Prop :=
    3 * D.T x.length ≤ 8 * ((List.range (D.T x.length)).filter fun j =>
      if hj : j < D.T x.length then g (b, k) ⟨j, hj⟩ else false).length
  let badAt (b : Bool) (k : Fin (D.W x.length + 1)) :
      Set ((Bool × Fin (D.W x.length + 1)) → (Fin (D.T x.length) → Bool)) :=
    if 8 * (D.Sset x b (valOf b q)).card ≤ 2 ^ k.val then {g | hitK g b k}
    else if 4 * 2 ^ k.val ≤ (D.Sset x b (valOf b q)).card then {g | ¬ hitK g b k}
    else ∅
  have hdet : ∀ g, (∀ p : Bool × Fin (D.W x.length + 1), g ∉ badAt p.1 p.2) →
      2 ^ D.hatKFromGrid x.length g false < 8 * (D.Sset x false (valOf false q)).card ∧
      (D.Sset x false (valOf false q)).card < 8 * 2 ^ D.hatKFromGrid x.length g false ∧
      2 ^ D.hatKFromGrid x.length g true < 8 * (D.Sset x true (valOf true q)).card ∧
      (D.Sset x true (valOf true q)).card < 8 * 2 ^ D.hatKFromGrid x.length g true := by
    intro g hok
    have hone : ∀ b : Bool, 1 ≤ (D.Sset x b (valOf b q)).card →
        2 ^ D.hatKFromGrid x.length g b < 8 * (D.Sset x b (valOf b q)).card ∧
        (D.Sset x b (valOf b q)).card < 8 * 2 ^ D.hatKFromGrid x.length g b := by
      intro b hSb
      set S := (D.Sset x b (valOf b q)).card
      set hk := D.hatKFromGrid x.length g b
      let predK (k : ℕ) : Bool :=
        decide (3 * D.T x.length ≤ 8 * ((List.range (D.T x.length)).filter fun j =>
          if h1 : k < D.W x.length + 1 then
            if h2 : j < D.T x.length then g (b, ⟨k, h1⟩) ⟨j, h2⟩ else false
          else false).length)
      let filt := (List.range (D.W x.length + 1)).filter predK
      have hhkEq : hk = filt.reverse.getD 0 0 := rfl
      have hmem_le : ∀ k ∈ filt, k ≤ hk := by
        intro k hkm
        rw [hhkEq]
        have hne : filt ≠ [] := List.ne_nil_of_mem hkm
        have hlast : filt.reverse.getD 0 0 = filt.getLast hne := by
          cases hr : filt.reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
          | cons hd tl =>
            have hgl := List.getLast_eq_head_reverse (l := filt) hne
            simp only [hr, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
              Option.getD_some] at hgl ⊢
            exact hgl.symm
        rw [hlast]
        have hsorted : filt.Pairwise (· < ·) :=
          (List.pairwise_lt_range (n := D.W x.length + 1)).filter _
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hkm
        have hglEq : filt.getLast hne =
            filt[filt.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by decide)) :=
          List.getLast_eq_getElem hne
        rw [hglEq]
        by_cases heq : i = filt.length - 1
        · subst heq; exact le_rfl
        · exact ((List.pairwise_iff_getElem.mp hsorted) i (filt.length - 1) hi
            (Nat.sub_lt (List.length_pos_of_ne_nil hne) (by decide)) (by omega)).le
      have hmem_hk : 0 < hk → hk ∈ filt := by
        intro hpos
        rw [hhkEq] at hpos ⊢
        cases hr : filt.reverse with
        | nil => simp [hr] at hpos
        | cons hd tl =>
          simp only [List.getD_cons_zero]
          exact List.mem_reverse.mp (by rw [hr]; exact List.mem_cons_self)
      constructor
      · by_cases h0 : hk = 0
        · rw [h0, pow_zero]; omega
        · have hmem := hmem_hk (Nat.pos_of_ne_zero h0)
          obtain ⟨hrng, hpr⟩ := List.mem_filter.mp hmem
          have hkLt : hk < D.W x.length + 1 := List.mem_range.mp hrng
          have hhit : hitK g b ⟨hk, hkLt⟩ := by
            simp only [predK, hkLt, ↓reduceDIte, decide_eq_true_eq] at hpr
            exact hpr
          by_contra hge
          have hbad := hok (b, ⟨hk, hkLt⟩)
          have hle8 : 8 * (D.Sset x b (valOf b q)).card ≤ 2 ^ hk := Nat.le_of_not_lt hge
          have hbad' : g ∈ {g | hitK g b ⟨hk, hkLt⟩} := hhit
          have heqBad : badAt b ⟨hk, hkLt⟩ = {g | hitK g b ⟨hk, hkLt⟩} := by
            dsimp only [badAt]
            exact ite_eq_left hle8
          rw [heqBad] at hbad
          exact hbad hbad'
      · by_cases hS4 : S < 4
        · have hpow : 1 ≤ 2 ^ hk := Nat.one_le_two_pow
          omega
        · set kstar : ℕ := Nat.log 2 S - 2
          have hSle : S ≤ 2 ^ D.W x.length := by
            calc S ≤ (Finset.univ : Finset (BitString (D.W x.length))).card := Finset.card_le_univ _
              _ = 2 ^ D.W x.length := by simp [Fintype.card_pi]
          have hlogLe : Nat.log 2 S ≤ D.W x.length := by
            calc Nat.log 2 S ≤ Nat.log 2 (2 ^ D.W x.length) := Nat.log_mono_right hSle
              _ = D.W x.length := Nat.log_pow (by decide) _
          have hkstarLt : kstar < D.W x.length + 1 := by omega
          have hlogGe2 : 2 ≤ Nat.log 2 S := by
            have h4 : 2 ^ 2 ≤ S := by omega
            exact Nat.le_log_of_pow_le (by decide) h4
          have h4pow : 4 * 2 ^ kstar ≤ S := by
            have h1 : 4 * 2 ^ kstar = 2 ^ Nat.log 2 S := by
              have : 4 = 2 ^ 2 := by norm_num
              rw [this, ← pow_add]
              congr 1; omega
            rw [h1]
            exact Nat.pow_log_le_self 2 (by omega)
          have hnot8 : ¬ (8 * S ≤ 2 ^ kstar) := by omega
          have hbad := hok (b, ⟨kstar, hkstarLt⟩)
          have heqBad : badAt b ⟨kstar, hkstarLt⟩ = {g | ¬ hitK g b ⟨kstar, hkstarLt⟩} := by
            dsimp only [badAt]
            rw [ite_eq_right hnot8, ite_eq_left h4pow]
          rw [heqBad] at hbad
          have hhitStar : hitK g b ⟨kstar, hkstarLt⟩ := by
            by_contra hnotHit
            exact hbad hnotHit
          have hmem : kstar ∈ filt := by
            rw [List.mem_filter]
            refine ⟨List.mem_range.mpr hkstarLt, ?_⟩
            simp only [predK, hkstarLt, ↓reduceDIte, decide_eq_true_eq]
            exact hhitStar
          have hkle : kstar ≤ hk := hmem_le kstar hmem
          have hSlt : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide) S
          have h8eq : 2 ^ (Nat.log 2 S + 1) = 8 * 2 ^ kstar := by
            have : 8 = 2 ^ 3 := by norm_num
            rw [this, ← pow_add]
            congr 1; omega
          have hpowMono : 2 ^ kstar ≤ 2 ^ hk := Nat.pow_le_pow_right (by decide) hkle
          omega
    exact ⟨(hone false hS0).1, (hone false hS0).2, (hone true hS1).1, (hone true hS1).2⟩
  have hsub :
      {g | ¬ (2 ^ D.hatKFromGrid x.length g false < 8 * (D.Sset x false (valOf false q)).card ∧
        (D.Sset x false (valOf false q)).card < 8 * 2 ^ D.hatKFromGrid x.length g false ∧
        2 ^ D.hatKFromGrid x.length g true < 8 * (D.Sset x true (valOf true q)).card ∧
        (D.Sset x true (valOf true q)).card < 8 * 2 ^ D.hatKFromGrid x.length g true)} ⊆
      ⋃ p : Bool × Fin (D.W x.length + 1), badAt p.1 p.2 := by
    intro g hg
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    exact hg (hdet g hnot)
  have hunion : ((D.simGridPMF O x q).toOuterMeasure
      (⋃ p : Bool × Fin (D.W x.length + 1), badAt p.1 p.2)).toReal ≤
      ∑ p : Bool × Fin (D.W x.length + 1),
        ((D.simGridPMF O x q).toOuterMeasure (badAt p.1 p.2)).toReal := by
    have h1 : (D.simGridPMF O x q).toOuterMeasure
        (⋃ p : Bool × Fin (D.W x.length + 1), badAt p.1 p.2) ≤
        ∑ p : Bool × Fin (D.W x.length + 1),
          (D.simGridPMF O x q).toOuterMeasure (badAt p.1 p.2) := by
      have := MeasureTheory.measure_iUnion_le (μ := (D.simGridPMF O x q).toOuterMeasure)
        (fun p : Bool × Fin (D.W x.length + 1) => badAt p.1 p.2)
      simpa only [tsum_fintype] using this
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ =>
      PMF.toOuterMeasure_ne_top _ _) h1).trans ?_
    rw [ENNReal.toReal_sum (fun _ _ => PMF.toOuterMeasure_ne_top _ _)]
  have hmono : ((D.simGridPMF O x q).toOuterMeasure
      {g | ¬ (2 ^ D.hatKFromGrid x.length g false < 8 * (D.Sset x false (valOf false q)).card ∧
        (D.Sset x false (valOf false q)).card < 8 * 2 ^ D.hatKFromGrid x.length g false ∧
        2 ^ D.hatKFromGrid x.length g true < 8 * (D.Sset x true (valOf true q)).card ∧
        (D.Sset x true (valOf true q)).card < 8 * 2 ^ D.hatKFromGrid x.length g true)}).toReal ≤
      ((D.simGridPMF O x q).toOuterMeasure
        (⋃ p : Bool × Fin (D.W x.length + 1), badAt p.1 p.2)).toReal :=
    ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ fun g hg => hsub hg.1)
  refine (hmono.trans hunion).trans ?_
  calc ∑ p : Bool × Fin (D.W x.length + 1),
        ((D.simGridPMF O x q).toOuterMeasure (badAt p.1 p.2)).toReal
      ≤ ∑ _p : Bool × Fin (D.W x.length + 1),
          1 / ((2 ^ 10 * D.M x.length * (D.W x.length + 1) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hkle : p.2.val ≤ D.W x.length := Nat.lt_succ_iff.mp p.2.isLt
        dsimp only [badAt]
        split_ifs with h1 h2
        · exact D.pi_upper_tail_le O x q p.1 p.2 (D.trialProb_le_of_small_set O x p.1 hkle _ h1)
        · exact D.pi_lower_tail_le O x q p.1 p.2
            (D.trialProb_ge_of_large_set O x p.1 hkle _ h2 (hgood p.1 p.2))
        · have h0 : ((D.simGridPMF O x q).toOuterMeasure ∅).toReal = 0 := by simp
          rw [h0]
          positivity
    _ = 1 / (512 * (D.M x.length : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
          Nat.cast_one]
        have hMne : (D.M x.length : ℝ) ≠ 0 := by exact_mod_cast (D.M_pos x.length).ne'
        have hWne : ((D.W x.length : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hMne, hWne]
        norm_num

end UEData

end Papers.lipics_itcs_2021_29
