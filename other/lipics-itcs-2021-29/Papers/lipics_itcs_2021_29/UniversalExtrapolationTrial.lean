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

import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.UniversalHash

/-!
# Universal Extrapolation Single-Trial Soundness and LHL Completeness

This module establishes the query-averaging inequality, single-trial soundness
(`trialProb_le_of_small_set`), conditional inversion error identity (`avg_condErr_eq`), and
Leftover Hash Lemma completeness (`trialProb_ge_of_large_set`) for the universal-extrapolation
reduction of Theorem 11.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM
open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace UEData

variable {G : AuxInputFunction} {p : Polynomial ℕ}
variable {R : NonadaptiveOraclePPT (List Bool × List Bool) Bool (encPair encBits encBits) encBool}

/-! ### Preimage sets `Sset` and query-averaging inequality -/

/-- Set of `W |x|`-bit query-sampler seeds hitting value `v` under selector `b`. -/
@[expose] noncomputable def Sset (D : UEData G p R) (x : List Bool) (b : Bool) (v : List Bool) :
    Finset (BitString (D.W x.length)) :=
  Finset.univ.filter fun w => D.gVal b x (List.ofFn w) = v

theorem Sset_eq (D : UEData G p R) (x : List Bool) (b : Bool) (v : List Bool) :
    D.Sset x b v = Finset.univ.filter fun w => D.gVal b x (List.ofFn w) = v := rfl

/-- Convert a natural number `j < 2^t` into its fixed-width `t`-bit LSB list. -/
private def natToBitsFixed : (t : ℕ) → ℕ → List Bool
  | 0, _ => []
  | t + 1, j => (j % 2 == 1) :: natToBitsFixed t (j / 2)

private theorem length_natToBitsFixed (t j : ℕ) : (natToBitsFixed t j).length = t := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih => simp [natToBitsFixed, ih]

private theorem uniformList_eq_map_ofFn (k : ℕ) :
    BitString.uniformList k = (PMF.uniformOfFintype (BitString k)).map List.ofFn := rfl

private theorem ofBits_natToBitsFixed (t j : ℕ) (hj : j < 2 ^ t) :
    ofBits (natToBitsFixed t j) = j := by
  induction t generalizing j with
  | zero => simp at hj; simp [natToBitsFixed, ofBits, hj]
  | succ t ih =>
    have hdiv : j / 2 < 2 ^ t := by rw [pow_succ'] at hj; omega
    have hih : ofBits (natToBitsFixed t (j / 2)) = j / 2 := ih (j / 2) hdiv
    change Nat.bit (j % 2 == 1) (ofBits (natToBitsFixed t (j / 2))) = j
    rw [hih]
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · have hfalse : (j % 2 == 1) = false := by simp [h0]
      simp only [hfalse, Nat.bit_false]
      omega
    · have htrue : (j % 2 == 1) = true := by simp [h1]
      simp only [htrue, Nat.bit_true]
      omega

private theorem ofBits_lt_two_pow_list (bs : List Bool) : ofBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBits]
  | cons b bs ih =>
    simp only [ofBits, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
    cases b <;> simp [Nat.bit] <;> omega

private theorem natToBitsFixed_ofBits (bs : List Bool) :
    natToBitsFixed bs.length (ofBits bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (Nat.bit b (ofBits bs) % 2 == 1) ::
      natToBitsFixed bs.length (Nat.bit b (ofBits bs) / 2) = b :: bs
    cases b
    · rw [Nat.bit_false]
      have hmod : (2 * ofBits bs) % 2 = 0 := by omega
      have hdiv : (2 * ofBits bs) / 2 = ofBits bs := by omega
      rw [hmod, hdiv, ih]
      rfl
    · rw [Nat.bit_true]
      have hmod : (2 * ofBits bs + 1) % 2 = 1 := by omega
      have hdiv : (2 * ofBits bs + 1) / 2 = ofBits bs := by omega
      rw [hmod, hdiv, ih]
      rfl

theorem Sset_nonempty_of_mem_queryGen (D : UEData G p R) {x r : List Bool}
    (hr : r.length = D.cLen x.length) {q : List Bool × List Bool}
    (hq : q ∈ D.R_amp.queryGen (x, r)) (b : Bool) :
    (D.Sset x b (valOf b q)).Nonempty := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  have hQlen : (D.R_amp.queryGen (x, r)).length = D.Q0 x.length := D.R_amp_queryGen_length hr
  have hjM : j < 2 ^ D.tLen x.length := by
    have hQM := D.Q_le_M x.length
    simp only [M_eq, Q_eq] at hQM
    omega
  let wList := r ++ natToBitsFixed (D.tLen x.length) j
  have hwLen : wList.length = D.W x.length := by
    simp [wList, W_eq, hr, length_natToBitsFixed]
  let w : BitString (D.W x.length) := fun i => wList[i.val]'(by omega)
  refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hof : List.ofFn w = wList := List.ext_getElem (by simp [hwLen]) (fun i h1 _ => by simp [w])
  rw [hof]
  simp only [gVal_eq, pickQuery_eq, wList, ← hr, List.take_left, List.drop_left,
    ofBits_natToBitsFixed (D.tLen x.length) j hjM, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some]

theorem sum_over_queries_le_M_mul_avg (D : UEData G p R) (x : List Bool)
    (F : List Bool × List Bool → ℝ) (hF : ∀ q, 0 ≤ F q) :
    (∑ r : BitString (D.cLen x.length),
      ((D.R_amp.queryGen (x, List.ofFn r)).map F).sum) / (2 ^ D.cLen x.length : ℝ) ≤
    (D.M x.length : ℝ) *
      ((∑ w : BitString (D.W x.length), F (D.pickQuery x (List.ofFn w))) /
        (2 ^ D.W x.length : ℝ)) := by
  have hWpow : (2 ^ D.W x.length : ℝ) = (2 ^ D.cLen x.length : ℝ) * (D.M x.length : ℝ) := by
    simp [W_eq, M_eq, pow_add]
  have hMpos : (0 : ℝ) < (D.M x.length : ℝ) := by exact_mod_cast D.M_pos x.length
  have hcPos : (0 : ℝ) < (2 ^ D.cLen x.length : ℝ) := by positivity
  rw [hWpow]
  have hrhs : (D.M x.length : ℝ) *
      ((∑ w : BitString (D.W x.length), F (D.pickQuery x (List.ofFn w))) /
        ((2 ^ D.cLen x.length : ℝ) * (D.M x.length : ℝ))) =
      (∑ w : BitString (D.W x.length), F (D.pickQuery x (List.ofFn w))) /
        (2 ^ D.cLen x.length : ℝ) := by
    field_simp [hMpos.ne', hcPos.ne']
  rw [hrhs]
  refine div_le_div_of_nonneg_right ?_ hcPos.le
  let eSplit : BitString (D.cLen x.length) × BitString (D.tLen x.length) ≃
      BitString (D.W x.length) :=
    { toFun := fun p i =>
        if h : i.val < D.cLen x.length then p.1 ⟨i.val, h⟩
        else p.2 ⟨i.val - D.cLen x.length, by have := i.isLt; simp only [W_eq] at this; omega⟩
      invFun := fun w =>
        (fun i => w ⟨i.val, by simp [W_eq]; omega⟩,
         fun j => w ⟨D.cLen x.length + j.val, by simp [W_eq]⟩)
      left_inv := fun ⟨r, jb⟩ => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (D.cLen x.length + i.val < D.cLen x.length) := by omega
          simp [hnot]
      right_inv := fun w => by
        ext i
        by_cases h : i.val < D.cLen x.length
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  have hsumEq : ∑ w : BitString (D.W x.length), F (D.pickQuery x (List.ofFn w)) =
      ∑ r : BitString (D.cLen x.length), ∑ jb : BitString (D.tLen x.length),
        F (D.pickQuery x (List.ofFn r ++ List.ofFn jb)) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eSplit.symm _ _ fun w => ?_
    congr 2
    have hlenEq : (List.ofFn w).length =
        (List.ofFn (eSplit.symm w).1 ++ List.ofFn (eSplit.symm w).2).length := by
      rw [List.length_ofFn, List.length_append, List.length_ofFn, List.length_ofFn, W_eq]
    refine List.ext_getElem hlenEq fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, eSplit]
    split_ifs with hi
    · rfl
    · congr 1; ext; dsimp; omega
  rw [hsumEq]
  refine Finset.sum_le_sum fun r _ => ?_
  set qs := D.R_amp.queryGen (x, List.ofFn r)
  have hqLen : qs.length = D.Q0 x.length := D.R_amp_queryGen_length (List.length_ofFn)
  have hQle : qs.length ≤ 2 ^ D.tLen x.length := by
    have hQM := D.Q_le_M x.length
    simp only [M_eq, Q_eq] at hQM
    omega
  let eIdx : BitString (D.tLen x.length) ≃ Fin (2 ^ D.tLen x.length) :=
    { toFun := fun jb => ⟨ofBits (List.ofFn jb), by
        simpa [List.length_ofFn] using ofBits_lt_two_pow_list (List.ofFn jb)⟩
      invFun := fun j i => (natToBitsFixed (D.tLen x.length) j.val)[i.val]'(by
        rw [length_natToBitsFixed]; exact i.isLt)
      left_inv := fun jb => by
        ext i
        have h1 : natToBitsFixed (D.tLen x.length) (ofBits (List.ofFn jb)) = List.ofFn jb := by
          simpa [List.length_ofFn] using natToBitsFixed_ofBits (List.ofFn jb)
        simp [h1]
      right_inv := fun j => by
        ext
        have hof : List.ofFn (fun i : Fin (D.tLen x.length) =>
            (natToBitsFixed (D.tLen x.length) j.val)[i.val]'(by
              rw [length_natToBitsFixed]; exact i.isLt)) = natToBitsFixed (D.tLen x.length) j.val :=
          List.ext_getElem (by simp [length_natToBitsFixed]) fun i _ _ => by simp
        simp [hof, ofBits_natToBitsFixed (D.tLen x.length) j.val j.isLt] }
  have hinner : ∑ jb : BitString (D.tLen x.length),
        F (D.pickQuery x (List.ofFn r ++ List.ofFn jb)) =
      ∑ j : Fin (2 ^ D.tLen x.length), F (qs.getD j.val ([], [])) := by
    refine Fintype.sum_equiv eIdx _ _ fun jb => ?_
    simp only [pickQuery_eq, qs, eIdx, Equiv.coe_fn_mk]
    have ht : (List.ofFn r ++ List.ofFn jb).take (D.cLen x.length) = List.ofFn r := by
      simp [List.length_ofFn]
    have hd : (List.ofFn r ++ List.ofFn jb).drop (D.cLen x.length) = List.ofFn jb := by
      simp [List.length_ofFn]
    rw [ht, hd]
  rw [hinner]
  have hlistSum : ∀ (l : List (List Bool × List Bool)) (n : ℕ), l.length ≤ n →
      (l.map F).sum ≤ ∑ j : Fin n, F (l.getD j.val ([], [])) := by
    intro l
    induction l with
    | nil =>
      intro n _
      exact Finset.sum_nonneg fun _ _ => hF _
    | cons hd tl ih =>
      intro n hle
      cases n with
      | zero => simp at hle
      | succ n =>
        rw [List.map_cons, List.sum_cons, Fin.sum_univ_succ]
        refine add_le_add ?_ (ih n (Nat.succ_le_succ_iff.mp hle))
        simp
  exact hlistSum qs (2 ^ D.tLen x.length) hQle

/-! ### Single-trial Bernoulli PMF, soundness, and LHL completeness -/

/-- Single-trial Bernoulli PMF for testing oracle `O` at `(x, b, k, v)` on a fresh uniform coin
segment of length `B |x|`. -/
@[expose] noncomputable def trialPMF (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (b : Bool) (k : ℕ)
    (v : List Bool) : PMF Bool :=
  (uniformList (D.B x.length)).bind fun seg =>
    let aux := ueAuxEncode x b k
    let outLen := D.outPoly.eval aux.length
    let H := seg.take (k * D.W x.length)
    let u := (seg.drop (k * D.W x.length)).take k
    let targ := ueOutEncode outLen v H u
    (O (aux, targ)).map fun ans => D.ueCheckInv aux targ ans

/-- Success probability of one trial at `(x, b, k, v)`. -/
@[expose] noncomputable def trialProb (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (b : Bool) (k : ℕ)
    (v : List Bool) : ℝ :=
  (D.trialPMF O x b k v true).toReal

theorem trialProb_eq (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (b : Bool) (k : ℕ)
    (v : List Bool) :
    D.trialProb O x b k v = (D.trialPMF O x b k v true).toReal := rfl

private theorem block_ofList_ofFn_eq_blocksEquiv {m n : ℕ} (H : BitString (m * n)) :
    block (ofList (m * n) (List.ofFn H)) = blocksEquiv (m := m) (k := n) H := by
  ext i j
  simp only [block_apply, blocksEquiv_apply, ofList, List.getD_eq_getElem?_getD]
  have hlt : (finProdFinEquiv (i, j)).val < (List.ofFn H).length := by
    rw [List.length_ofFn]; exact (finProdFinEquiv (i, j)).isLt
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_ofFn, Fin.eta]

/-- Express `trialPMF` cleanly as an expectation over `(H, u)` on
`BitString (k * W) × BitString k`. -/
private theorem trialPMF_eq_uniform_Hu (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (b : Bool)
    {k : ℕ} (hk : k ≤ D.W x.length) (v : List Bool) :
    D.trialPMF O x b k v =
      (PMF.uniformOfFintype (BitString (k * D.W x.length))).bind fun H =>
        (PMF.uniformOfFintype (BitString k)).bind fun u =>
          let aux := ueAuxEncode x b k
          let outLen := D.outPoly.eval aux.length
          let targ := ueOutEncode outLen v (List.ofFn H) (List.ofFn u)
          (O (aux, targ)).map fun ans => D.ueCheckInv aux targ ans := by
  have hle : k * D.W x.length + k ≤ D.B x.length := by
    simp only [B_eq]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hk) hk
  obtain ⟨rest, hrest⟩ := Nat.exists_eq_add_of_le hle
  unfold trialPMF
  rw [hrest, uniformList_add, uniformList_add]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [uniformList_eq_map_ofFn, PMF.bind_map]
  refine s2_bind_congr_support _ _ _ fun H _ => ?_
  dsimp only [Function.comp_def]
  rw [uniformList_eq_map_ofFn, PMF.bind_map]
  refine s2_bind_congr_support _ _ _ fun u _ => ?_
  dsimp only [Function.comp_def]
  have hconst : ∀ tail ∈ (uniformList rest).support,
      (let seg := (List.ofFn H ++ List.ofFn u) ++ tail
       let aux := ueAuxEncode x b k
       let outLen := D.outPoly.eval aux.length
       let H' := seg.take (k * D.W x.length)
       let u' := (seg.drop (k * D.W x.length)).take k
       let targ := ueOutEncode outLen v H' u'
       (O (aux, targ)).map fun ans => D.ueCheckInv aux targ ans) =
      (let aux := ueAuxEncode x b k
       let outLen := D.outPoly.eval aux.length
       let targ := ueOutEncode outLen v (List.ofFn H) (List.ofFn u)
       (O (aux, targ)).map fun ans => D.ueCheckInv aux targ ans) := by
    intro tail _
    dsimp only
    have hH : ((List.ofFn H ++ List.ofFn u) ++ tail).take (k * D.W x.length) = List.ofFn H := by
      rw [List.append_assoc]
      simp [List.length_ofFn]
    have hu : (((List.ofFn H ++ List.ofFn u) ++ tail).drop (k * D.W x.length)).take k =
        List.ofFn u := by
      rw [List.append_assoc]
      have h1 : (List.ofFn H ++ (List.ofFn u ++ tail)).drop (k * D.W x.length) =
          List.ofFn u ++ tail := by
        simp [List.length_ofFn]
      rw [h1]
      simp [List.length_ofFn]
    rw [hH, hu]
  rw [s2_bind_congr_support _ _ _ hconst, PMF.bind_const]

/-- **Soundness of universal extrapolation**: for ANY oracle `O`, if `8 * |S_v| ≤ 2^k`,
a single random `(H, u)` trial succeeds with probability at most `1 / 8`. -/
theorem trialProb_le_of_small_set (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (b : Bool)
    {k : ℕ} (hk : k ≤ D.W x.length) (v : List Bool)
    (hsmall : 8 * (D.Sset x b v).card ≤ 2 ^ k) :
    D.trialProb O x b k v ≤ 1 / 8 := by
  classical
  unfold trialProb
  rw [D.trialPMF_eq_uniform_Hu O x b hk v]
  set aux := ueAuxEncode x b k
  set outLen := D.outPoly.eval aux.length
  have hsum :
      (((PMF.uniformOfFintype (BitString (k * D.W x.length))).bind fun H =>
        (PMF.uniformOfFintype (BitString k)).bind fun u =>
          let targ := ueOutEncode outLen v (List.ofFn H) (List.ofFn u)
          (O (aux, targ)).map fun ans => D.ueCheckInv aux targ ans) true).toReal =
      (∑ H : BitString (k * D.W x.length),
        (∑ u : BitString k,
          (((O (aux, ueOutEncode outLen v (List.ofFn H) (List.ofFn u))).map
            fun ans => D.ueCheckInv aux (ueOutEncode outLen v (List.ofFn H) (List.ofFn u)) ans)
            true).toReal) / (2 ^ k : ℝ)) / (2 ^ (k * D.W x.length) : ℝ) := by
    simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hmul_ne : ∀ H : BitString (k * D.W x.length),
        (((2 ^ (k * D.W x.length) : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ u : BitString k, (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ *
            ((O (aux, ueOutEncode outLen v (List.ofFn H) (List.ofFn u))).map
              fun ans => D.ueCheckInv aux (ueOutEncode outLen v (List.ofFn H) (List.ofFn u)) ans)
              true)) ≠ ⊤ := fun H => ENNReal.mul_ne_top (by simp)
      (ENNReal.sum_ne_top.mpr fun u _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
    rw [ENNReal.toReal_sum (fun H _ => hmul_ne H)]
    have hinner : ∀ H : BitString (k * D.W x.length),
        (((2 ^ (k * D.W x.length) : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ u : BitString k, (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ *
            ((O (aux, ueOutEncode outLen v (List.ofFn H) (List.ofFn u))).map
              fun ans => D.ueCheckInv aux (ueOutEncode outLen v (List.ofFn H) (List.ofFn u)) ans)
              true)).toReal =
        ((∑ u : BitString k,
            (((O (aux, ueOutEncode outLen v (List.ofFn H) (List.ofFn u))).map
              fun ans => D.ueCheckInv aux (ueOutEncode outLen v (List.ofFn H) (List.ofFn u)) ans)
              true).toReal) / (2 ^ k : ℝ)) / (2 ^ (k * D.W x.length) : ℝ) := by
      intro H
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        ← Finset.mul_sum, div_eq_inv_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hinner, ← Finset.sum_div]
  rw [hsum]
  have hHpos : (0 : ℝ) < (2 ^ (k * D.W x.length) : ℝ) := by positivity
  rw [div_le_iff₀ hHpos]
  calc ∑ H : BitString (k * D.W x.length),
        (∑ u : BitString k,
          (((O (aux, ueOutEncode outLen v (List.ofFn H) (List.ofFn u))).map
            fun ans => D.ueCheckInv aux (ueOutEncode outLen v (List.ofFn H) (List.ofFn u)) ans)
            true).toReal) / (2 ^ k : ℝ)
      ≤ ∑ _H : BitString (k * D.W x.length), (1 / 8 : ℝ) := by
        refine Finset.sum_le_sum fun H _ => ?_
        have hkPos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
        rw [div_le_iff₀ hkPos]
        let hitImg : Finset (BitString k) :=
          (D.Sset x b v).image fun w =>
            LinearHash.hash (blocksEquiv (m := k) (k := D.W x.length) H) w
        have hle_ind : ∑ u : BitString k,
            (((O (aux, ueOutEncode outLen v (List.ofFn H) (List.ofFn u))).map
              fun ans => D.ueCheckInv aux (ueOutEncode outLen v (List.ofFn H) (List.ofFn u)) ans)
              true).toReal ≤
            ∑ u : BitString k, if u ∈ hitImg then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs with hu
          · exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
          · have hzero : ((O (aux, ueOutEncode outLen v (List.ofFn H) (List.ofFn u))).map
                fun ans => D.ueCheckInv aux (ueOutEncode outLen v (List.ofFn H) (List.ofFn u)) ans)
                true = 0 := by
              by_contra hne
              have hsupp : true ∈ ((O (aux, ueOutEncode outLen v (List.ofFn H) (List.ofFn u))).map
                  fun ans => D.ueCheckInv aux
                    (ueOutEncode outLen v (List.ofFn H) (List.ofFn u)) ans).support :=
                (PMF.mem_support_iff _ _).mpr hne
              rw [PMF.mem_support_map_iff] at hsupp
              rcases hsupp with ⟨ans, _, hans⟩
              simp only [ueCheckInv_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hans
              rcases hans with ⟨hlen, hev⟩
              rw [ueEval_eq] at hev; dsimp only at hev
              simp only [aux, ueAuxDecoder_encode, Nat.min_eq_left hk] at hev
              obtain ⟨hval, hHeq, hueq⟩ := ueOutEncode_injective hev
              have hxle : x.length ≤ aux.length := length_ueAuxEncode_ge x b k
              have hWin : D.W x.length + k * D.W x.length ≤ ans.length := by
                rw [hlen]; exact D.inPoly_ge_W hxle hk
              have hwLen : (ans.take (D.W x.length)).length = D.W x.length := by simp; omega
              let w' : BitString (D.W x.length) := fun i =>
                (ans.take (D.W x.length))[i.val]'(by omega)
              have hofw' : List.ofFn w' = ans.take (D.W x.length) :=
                List.ext_getElem (by simp [hwLen]) fun i _ _ => by simp [w']
              have hw'Mem : w' ∈ D.Sset x b v := by
                rw [Sset, Finset.mem_filter]
                exact ⟨Finset.mem_univ _, by rw [hofw']; exact hval⟩
              rw [hHeq, ← hofw', LinearHash.wordHash_eq_ofFn,
                block_ofList_ofFn_eq_blocksEquiv] at hueq
              have huEq : LinearHash.hash (blocksEquiv (m := k) (k := D.W x.length) H) w' = u :=
                List.ofFn_injective hueq
              exact hu (Finset.mem_image.mpr ⟨w', hw'Mem, huEq⟩)
            rw [hzero, ENNReal.toReal_zero]
        refine hle_ind.trans ?_
        simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hcard : (hitImg.card : ℝ) ≤ ((D.Sset x b v).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
        have hsmallR : (8 : ℝ) * ((D.Sset x b v).card : ℝ) ≤ (2 ^ k : ℝ) := by
          exact_mod_cast hsmall
        linarith
    _ = 1 / 8 * (2 ^ (k * D.W x.length) : ℝ) := by
        simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, mul_comm]

/-- Conditional inversion failure probability of `O` on `ueAIF` at `(x, b, k)` conditioned on
`gVal b x w = v`. -/
@[expose] noncomputable def condErr (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (b : Bool) (k : ℕ)
    (v : List Bool) : ℝ :=
  if (D.Sset x b v).card = 0 then 0
  else
    let aux := ueAuxEncode x b k
    let outLen := D.outPoly.eval aux.length
    (∑ w ∈ D.Sset x b v, ∑ H : BitString (k * D.W x.length),
      (1 - (((O (aux, ueOutEncode outLen v (List.ofFn H)
        (LinearHash.wordHash k (List.ofFn H) (List.ofFn w)))).map
        fun ans => D.ueCheckInv aux (ueOutEncode outLen v (List.ofFn H)
          (LinearHash.wordHash k (List.ofFn H) (List.ofFn w))) ans) true).toReal)) /
      (((D.Sset x b v).card : ℝ) * (2 ^ (k * D.W x.length) : ℝ))

theorem condErr_nonneg (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (b : Bool) (k : ℕ)
    (v : List Bool) : 0 ≤ D.condErr O x b k v := by
  unfold condErr
  split_ifs
  · exact le_rfl
  · refine div_nonneg (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun H _ => ?_)
      (by positivity)
    set qOut := ueOutEncode (D.outPoly.eval (ueAuxEncode x b k).length) v (List.ofFn H)
      (LinearHash.wordHash k (List.ofFn H) (List.ofFn w))
    have hle1 : (((O (ueAuxEncode x b k, qOut)).map
        fun ans => D.ueCheckInv (ueAuxEncode x b k) qOut ans) true).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
    linarith

/-- Average of `condErr` over `w ← U_{W |x|}` equals `1 - invertSuccessProb` of `O` on `ueAIF`
at `aux = ueAuxEncode x b k`. -/
theorem avg_condErr_eq (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (b : Bool)
    {k : ℕ} (hk : k ≤ D.W x.length) :
    (∑ w : BitString (D.W x.length), D.condErr O x b k (D.gVal b x (List.ofFn w))) /
        (2 ^ D.W x.length : ℝ) =
      1 - invertSuccessProb (D.ueAIF.eval (ueAuxEncode x b k))
        (D.ueAIF.inputLen (ueAuxEncode x b k).length) (fun y => O (ueAuxEncode x b k, y)) := by
  classical
  set aux := ueAuxEncode x b k
  set outLen := D.outPoly.eval aux.length
  set wLen := D.W x.length
  let failAt (w : BitString wLen) (H : BitString (k * wLen)) : ℝ :=
    1 - (((O (aux, ueOutEncode outLen (D.gVal b x (List.ofFn w)) (List.ofFn H)
      (LinearHash.wordHash k (List.ofFn H) (List.ofFn w)))).map
      fun ans => D.ueCheckInv aux (ueOutEncode outLen (D.gVal b x (List.ofFn w)) (List.ofFn H)
        (LinearHash.wordHash k (List.ofFn H) (List.ofFn w))) ans) true).toReal
  have hlhs : (∑ w : BitString wLen, D.condErr O x b k (D.gVal b x (List.ofFn w))) /
      (2 ^ wLen : ℝ) =
      (∑ w : BitString wLen, ∑ H : BitString (k * wLen), failAt w H) /
        ((2 ^ wLen : ℝ) * (2 ^ (k * wLen) : ℝ)) := by
    let vals : Finset (List Bool) :=
      Finset.univ.image fun w : BitString wLen => D.gVal b x (List.ofFn w)
    have hgroup : ∀ (f : BitString wLen → ℝ),
        ∑ w : BitString wLen, f w = ∑ v ∈ vals, ∑ w ∈ D.Sset x b v, f w := by
      intro f
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w
        simp only [Finset.mem_univ, Finset.mem_biUnion, vals, Finset.mem_image, Sset,
          Finset.mem_filter, true_and, true_iff]
        exact ⟨D.gVal b x (List.ofFn w), ⟨w, rfl⟩, rfl⟩
      · intro v₁ _ v₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro w hw₁ hw₂
        simp only [Sset, Finset.mem_filter] at hw₁ hw₂
        exact hne (hw₁.2.symm.trans hw₂.2)
    have hsum1 : ∑ w : BitString wLen, D.condErr O x b k (D.gVal b x (List.ofFn w)) =
        (∑ w : BitString wLen, ∑ H : BitString (k * wLen), failAt w H) /
          (2 ^ (k * wLen) : ℝ) := by
      rw [hgroup, hgroup (fun w => ∑ H : BitString (k * wLen), failAt w H), Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨w0, _, hw0⟩ := Finset.mem_image.mp hv
      have hne : (D.Sset x b v).card ≠ 0 :=
        Finset.card_ne_zero.mpr ⟨w0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩⟩
      have hconst : ∑ w ∈ D.Sset x b v, D.condErr O x b k (D.gVal b x (List.ofFn w)) =
          ((D.Sset x b v).card : ℝ) * D.condErr O x b k v := by
        calc ∑ w ∈ D.Sset x b v, D.condErr O x b k (D.gVal b x (List.ofFn w))
            = ∑ _w ∈ D.Sset x b v, D.condErr O x b k v :=
              Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
          _ = ((D.Sset x b v).card : ℝ) * D.condErr O x b k v := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst, condErr, ite_eq_right hne]
      have hcardPos : (0 : ℝ) < ((D.Sset x b v).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      have h2pos : (0 : ℝ) < (2 ^ (k * wLen) : ℝ) := by positivity
      have hnum : (∑ w ∈ D.Sset x b v, ∑ H : BitString (k * wLen),
            (1 - (((O (aux, ueOutEncode outLen v (List.ofFn H)
              (LinearHash.wordHash k (List.ofFn H) (List.ofFn w)))).map
              fun ans => D.ueCheckInv aux (ueOutEncode outLen v (List.ofFn H)
                (LinearHash.wordHash k (List.ofFn H) (List.ofFn w))) ans) true).toReal)) =
          ∑ w ∈ D.Sset x b v, ∑ H : BitString (k * wLen), failAt w H := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hwv : D.gVal b x (List.ofFn w) = v := (Finset.mem_filter.mp hw).2
        simp only [failAt, hwv]
      have hnum' : (∑ w ∈ D.Sset x b v, ∑ H : BitString (k * D.W x.length),
            (1 - (((O (ueAuxEncode x b k, ueOutEncode (D.outPoly.eval (ueAuxEncode x b k).length)
              v (List.ofFn H) (LinearHash.wordHash k (List.ofFn H) (List.ofFn w)))).map
              fun ans => D.ueCheckInv (ueAuxEncode x b k)
                (ueOutEncode (D.outPoly.eval (ueAuxEncode x b k).length) v (List.ofFn H)
                  (LinearHash.wordHash k (List.ofFn H) (List.ofFn w))) ans) true).toReal)) =
          ∑ w ∈ D.Sset x b v, ∑ H : BitString (k * wLen), failAt w H := hnum
      change ((D.Sset x b v).card : ℝ) *
          ((∑ w ∈ D.Sset x b v, ∑ H : BitString (k * D.W x.length),
            (1 - (((O (ueAuxEncode x b k, ueOutEncode (D.outPoly.eval (ueAuxEncode x b k).length)
              v (List.ofFn H) (LinearHash.wordHash k (List.ofFn H) (List.ofFn w)))).map
              fun ans => D.ueCheckInv (ueAuxEncode x b k)
                (ueOutEncode (D.outPoly.eval (ueAuxEncode x b k).length) v (List.ofFn H)
                  (LinearHash.wordHash k (List.ofFn H) (List.ofFn w))) ans) true).toReal)) /
            (((D.Sset x b v).card : ℝ) * (2 ^ (k * wLen) : ℝ))) =
          (∑ w ∈ D.Sset x b v, ∑ H : BitString (k * wLen), failAt w H) / (2 ^ (k * wLen) : ℝ)
      rw [hnum']
      field_simp [hcardPos.ne', h2pos.ne']
    rw [hsum1, div_div]
    congr 1; ring
  rw [hlhs]
  have hxle : x.length ≤ aux.length := length_ueAuxEncode_ge x b k
  have hWin : wLen + k * wLen ≤ D.inPoly.eval aux.length := D.inPoly_ge_W hxle hk
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hWin
  have hinvEq :
      invertSuccessProb (D.ueAIF.eval aux) (D.ueAIF.inputLen aux.length) (fun y => O (aux, y)) =
      (∑ w : BitString wLen, ∑ H : BitString (k * wLen), (1 - failAt w H)) /
        ((2 ^ wLen : ℝ) * (2 ^ (k * wLen) : ℝ)) := by
    rw [invertSuccessProb_eq]
    have hevalEq : D.ueAIF.eval aux = D.ueEval aux := rfl
    have hinEq : D.ueAIF.inputLen aux.length = D.inPoly.eval aux.length := rfl
    rw [hevalEq, hinEq]
    have hunif : uniformList (D.inPoly.eval aux.length) =
        (uniformList wLen).bind fun w =>
          (uniformList (k * wLen)).bind fun H =>
            (uniformList extra).map fun tail => (w ++ H) ++ tail := by
      rw [hextra, uniformList_add, uniformList_add]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [hunif]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [uniformList_eq_map_ofFn, PMF.bind_map]
    have hkW : min k (D.W x.length) = k := Nat.min_eq_left hk
    have hchk : ∀ target x',
        decide (x'.length = D.inPoly.eval aux.length ∧ D.ueEval aux x' = target) =
        D.ueCheckInv aux target x' := by
      intro target x'
      rw [ueCheckInv_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have hinner : ∀ w : BitString wLen,
        ((uniformList (k * wLen)).bind fun Hlist =>
          (uniformList extra).bind fun tail =>
            let inp := (List.ofFn w ++ Hlist) ++ tail
            (O (aux, D.ueEval aux inp)).map fun x' =>
              decide (x'.length = D.inPoly.eval aux.length ∧
                D.ueEval aux x' = D.ueEval aux inp)) =
        (PMF.uniformOfFintype (BitString (k * wLen))).bind fun H =>
          (O (aux, ueOutEncode outLen (D.gVal b x (List.ofFn w)) (List.ofFn H)
            (LinearHash.wordHash k (List.ofFn H) (List.ofFn w)))).map fun x' =>
            D.ueCheckInv aux (ueOutEncode outLen (D.gVal b x (List.ofFn w)) (List.ofFn H)
              (LinearHash.wordHash k (List.ofFn H) (List.ofFn w))) x' := by
      intro w
      rw [uniformList_eq_map_ofFn, PMF.bind_map]
      refine s2_bind_congr_support _ _ _ fun H _ => ?_
      dsimp only [Function.comp_def]
      have hconst : ∀ tail ∈ (uniformList extra).support,
          (let inp := (List.ofFn w ++ List.ofFn H) ++ tail
           (O (aux, D.ueEval aux inp)).map fun x' =>
             decide (x'.length = D.inPoly.eval aux.length ∧
               D.ueEval aux x' = D.ueEval aux inp)) =
          (O (aux, ueOutEncode outLen (D.gVal b x (List.ofFn w)) (List.ofFn H)
            (LinearHash.wordHash k (List.ofFn H) (List.ofFn w)))).map fun x' =>
            D.ueCheckInv aux (ueOutEncode outLen (D.gVal b x (List.ofFn w)) (List.ofFn H)
              (LinearHash.wordHash k (List.ofFn H) (List.ofFn w))) x' := by
        intro tail _
        dsimp only
        have hev : D.ueEval aux ((List.ofFn w ++ List.ofFn H) ++ tail) =
            ueOutEncode outLen (D.gVal b x (List.ofFn w)) (List.ofFn H)
              (LinearHash.wordHash k (List.ofFn H) (List.ofFn w)) := by
          rw [ueEval_eq]; dsimp only
          simp only [aux, ueAuxDecoder_encode, hkW]
          have hwl : (List.ofFn w).length = D.W x.length := List.length_ofFn
          have hHl : (List.ofFn H).length = k * D.W x.length := List.length_ofFn
          have ht : ((List.ofFn w ++ List.ofFn H) ++ tail).take (D.W x.length) = List.ofFn w := by
            rw [List.append_assoc, List.take_append_of_le_length (le_of_eq hwl.symm),
              List.take_of_length_le (le_of_eq hwl)]
          have hd : (((List.ofFn w ++ List.ofFn H) ++ tail).drop (D.W x.length)).take
              (k * D.W x.length) = List.ofFn H := by
            rw [List.append_assoc, List.drop_append_of_le_length (le_of_eq hwl.symm),
              List.drop_of_length_le (le_of_eq hwl), List.nil_append,
              List.take_append_of_le_length (le_of_eq hHl.symm),
              List.take_of_length_le (le_of_eq hHl)]
          rw [ht, hd]
        rw [hev]
        simp_rw [hchk]
      rw [s2_bind_congr_support _ _ _ hconst, PMF.bind_const]
    dsimp only [Function.comp_def]
    rw [s2_bind_congr_support _ _ _ (fun w _ => hinner w)]
    simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hmul_ne : ∀ w : BitString wLen,
        (((2 ^ wLen : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ H : BitString (k * wLen), (((2 ^ (k * wLen) : ℕ) : ℝ≥0∞)⁻¹ *
            ((O (aux, ueOutEncode outLen (D.gVal b x (List.ofFn w)) (List.ofFn H)
              (LinearHash.wordHash k (List.ofFn H) (List.ofFn w)))).map
              fun x' => D.ueCheckInv aux (ueOutEncode outLen (D.gVal b x (List.ofFn w))
                (List.ofFn H) (LinearHash.wordHash k (List.ofFn H) (List.ofFn w))) x') true)) ≠
          ⊤ := fun w => ENNReal.mul_ne_top (by simp)
      (ENNReal.sum_ne_top.mpr fun H _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
    rw [ENNReal.toReal_sum (fun w _ => hmul_ne w)]
    have hterm : ∀ w : BitString wLen,
        (((2 ^ wLen : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ H : BitString (k * wLen), (((2 ^ (k * wLen) : ℕ) : ℝ≥0∞)⁻¹ *
            ((O (aux, ueOutEncode outLen (D.gVal b x (List.ofFn w)) (List.ofFn H)
              (LinearHash.wordHash k (List.ofFn H) (List.ofFn w)))).map
              fun x' => D.ueCheckInv aux (ueOutEncode outLen (D.gVal b x (List.ofFn w))
                (List.ofFn H)
                (LinearHash.wordHash k (List.ofFn H) (List.ofFn w))) x') true)).toReal =
        (∑ H : BitString (k * wLen), (1 - failAt w H)) /
          ((2 ^ wLen : ℝ) * (2 ^ (k * wLen) : ℝ)) := by
      intro w
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        ← Finset.mul_sum, failAt, sub_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    simp_rw [hterm, ← Finset.sum_div]
  rw [hinvEq]
  have h1sum : ∑ w : BitString wLen, ∑ H : BitString (k * wLen), (1 - failAt w H) =
      (2 ^ wLen : ℝ) * (2 ^ (k * wLen) : ℝ) -
      ∑ w : BitString wLen, ∑ H : BitString (k * wLen), failAt w H := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [h1sum]
  have hden : ((2 ^ wLen : ℝ) * (2 ^ (k * wLen) : ℝ)) ≠ 0 := by positivity
  rw [sub_div, div_self hden]
  ring

/-- **Completeness of universal extrapolation via the Leftover Hash Lemma**: if `4 * 2^k ≤ |S_v|`
and the conditional inversion error `condErr O x b k v ≤ 1 / 8`, then a random `(H, u)` trial
succeeds with probability at least `5 / 8`. -/
theorem trialProb_ge_of_large_set (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) (b : Bool)
    {k : ℕ} (hk : k ≤ D.W x.length) (v : List Bool)
    (hlarge : 4 * 2 ^ k ≤ (D.Sset x b v).card)
    (herr : D.condErr O x b k v ≤ 1 / 8) :
    5 / 8 ≤ D.trialProb O x b k v := by
  classical
  set wLen := D.W x.length
  set aux := ueAuxEncode x b k
  set outLen := D.outPoly.eval aux.length
  have hne : (D.Sset x b v).Nonempty := Finset.card_pos.mp (by
    have : 0 < 2 ^ k := Nat.two_pow_pos k; omega)
  let source : PMF (BitString wLen) := PMF.uniformOfFinset (D.Sset x b v) hne
  let hashFn : BitString (k * wLen) → BitString wLen → BitString k :=
    fun H w => LinearHash.hash (blocksEquiv (m := k) (k := wLen) H) w
  have h2u : IsTwoUniversal (PMF.uniformOfFintype (BitString (k * wLen))) hashFn :=
    LinearHash.isTwoUniversal_flat wLen k
  have hmass : ∀ w : BitString wLen, (source w).toReal ≤ 1 / ((D.Sset x b v).card : ℝ) := by
    intro w
    simp only [source, PMF.uniformOfFinset_apply]
    split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    · simp only [ENNReal.toReal_zero]; positivity
  set P := seededHash (PMF.uniformOfFintype (BitString (k * wLen))) source hashFn
  set Q := (PMF.uniformOfFintype (BitString (k * wLen))).bind
    fun H => (PMF.uniformOfFintype (BitString k)).map (H, ·)
  have hlhl := h2u.leftover_hash_of_mass_le source hmass
  have hdist_le : dist P Q ≤ 1 / 4 := by
    refine hlhl.trans ?_
    have hcardOut : (Fintype.card (BitString k) : ℝ) = (2 ^ k : ℝ) := by
      simp [Fintype.card_pi]
    rw [hcardOut]
    have hcardPos : (0 : ℝ) < ((D.Sset x b v).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have harg : (2 ^ k : ℝ) * (1 / ((D.Sset x b v).card : ℝ)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ hcardPos (by norm_num)]
      have h4 : (4 : ℝ) * (2 ^ k : ℝ) ≤ ((D.Sset x b v).card : ℝ) := by exact_mod_cast hlarge
      linarith
    have hsq : Real.sqrt ((2 ^ k : ℝ) * (1 / ((D.Sset x b v).card : ℝ))) ≤ 1 / 2 := by
      calc Real.sqrt ((2 ^ k : ℝ) * (1 / ((D.Sset x b v).card : ℝ)))
          ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt harg
        _ = 1 / 2 := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  let score : BitString (k * wLen) × BitString k → ℝ := fun p =>
    (((O (aux, ueOutEncode outLen v (List.ofFn p.1) (List.ofFn p.2))).map
      fun ans => D.ueCheckInv aux (ueOutEncode outLen v (List.ofFn p.1) (List.ofFn p.2)) ans)
      true).toReal
  have hscore_signed : ∀ p, |score p - 1 / 2| ≤ 1 / 2 := by
    intro p
    have h0 : 0 ≤ score p := ENNReal.toReal_nonneg
    have h1 : score p ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
    rw [abs_le]; constructor <;> linarith
  have habs := PMF.abs_sum_mul_sub_le P Q (fun p => score p - 1 / 2) hscore_signed
  have hshift : (∑ p, (P p).toReal * (score p - 1 / 2)) -
      (∑ p, (Q p).toReal * (score p - 1 / 2)) =
      (∑ p, (P p).toReal * score p) - (∑ p, (Q p).toReal * score p) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal]
    ring
  rw [hshift] at habs
  have hQeq : ∑ p, (Q p).toReal * score p = D.trialProb O x b k v := by
    unfold trialProb
    rw [D.trialPMF_eq_uniform_Hu O x b hk v]
    simp only [Q, Fintype.sum_prod_type, PMF.bind_map_prodMk_apply, ENNReal.toReal_mul,
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, score]
    simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hmul_ne : ∀ a : BitString (k * D.W x.length),
        (((2 ^ (k * D.W x.length) : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ a_1 : BitString k, (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ *
            ((O (ueAuxEncode x b k, ueOutEncode (D.outPoly.eval (ueAuxEncode x b k).length)
              v (List.ofFn a) (List.ofFn a_1))).map
              fun ans => D.ueCheckInv (ueAuxEncode x b k)
                (ueOutEncode (D.outPoly.eval (ueAuxEncode x b k).length)
                  v (List.ofFn a) (List.ofFn a_1)) ans) true)) ≠ ⊤ := fun a =>
      ENNReal.mul_ne_top (by simp)
        (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
    rw [ENNReal.toReal_sum (fun a _ => hmul_ne a)]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hPeq : ∑ p, (P p).toReal * score p = 1 - D.condErr O x b k v := by
    have hsumP : ∑ p, (P p).toReal * score p =
        ∑ H : BitString (k * wLen), (PMF.uniformOfFintype (BitString (k * wLen)) H).toReal *
          ∑ w : BitString wLen, (source w).toReal * score (H, hashFn H w) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun H _ => ?_
      have hpoint : ∀ u : BitString k,
          (P (H, u)).toReal * score (H, u) =
          (PMF.uniformOfFintype (BitString (k * wLen)) H).toReal *
            ∑ w : BitString wLen,
              if u = hashFn H w then (source w).toReal * score (H, u) else 0 := by
        intro u
        have hPe : P (H, u) = PMF.uniformOfFintype (BitString (k * wLen)) H *
            ∑ w : BitString wLen, if u = hashFn H w then source w else 0 := by
          simp only [P, seededHash, PMF.bind_apply, tsum_fintype, PMF.map_apply]
          rw [Finset.sum_eq_single H]
          · congr 1
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hu : u = hashFn H w <;> simp [hu]
          · intro H' _ hne'
            exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ =>
              ite_eq_right fun h => hne' (congrArg Prod.fst h).symm)
          · intro h; exact absurd (Finset.mem_univ H) h
        rw [hPe, ENNReal.toReal_mul,
          ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]),
          mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> simp
      simp_rw [hpoint, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single (hashFn H w)]
      · simp
      · intro u _ hne'; exact ite_eq_right hne'
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsumP]
    have hcardNe : (D.Sset x b v).card ≠ 0 := Finset.card_ne_zero.mpr hne
    unfold condErr
    rw [ite_eq_right hcardNe]
    have hwordEq : ∀ (H : BitString (k * wLen)) (w : BitString wLen),
        List.ofFn (hashFn H w) = LinearHash.wordHash k (List.ofFn H) (List.ofFn w) := by
      intro H w
      rw [LinearHash.wordHash_eq_ofFn, block_ofList_ofFn_eq_blocksEquiv]
    have hinner : ∀ H : BitString (k * wLen),
        ∑ w : BitString wLen, (source w).toReal * score (H, hashFn H w) =
        ((D.Sset x b v).card : ℝ)⁻¹ *
          ∑ w ∈ D.Sset x b v, score (H, hashFn H w) := by
      intro H
      have hcongr : ∀ w : BitString wLen,
          (source w).toReal * score (H, hashFn H w) =
          if w ∈ D.Sset x b v then ((D.Sset x b v).card : ℝ)⁻¹ * score (H, hashFn H w) else 0 := by
        intro w
        simp only [source, PMF.uniformOfFinset_apply]
        split_ifs <;> simp [ENNReal.toReal_inv]
      simp_rw [hcongr]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
    simp_rw [hinner]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcardPos : (0 : ℝ) < ((D.Sset x b v).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have h2pos : (0 : ℝ) < (2 ^ (k * wLen) : ℝ) := by positivity
    have hsub : ∑ w ∈ D.Sset x b v, ∑ H : BitString (k * wLen),
        (1 - (((O (aux, ueOutEncode outLen v (List.ofFn H)
          (LinearHash.wordHash k (List.ofFn H) (List.ofFn w)))).map
          fun ans => D.ueCheckInv aux (ueOutEncode outLen v (List.ofFn H)
            (LinearHash.wordHash k (List.ofFn H) (List.ofFn w))) ans) true).toReal) =
        ((D.Sset x b v).card : ℝ) * (2 ^ (k * wLen) : ℝ) -
        ∑ w ∈ D.Sset x b v, ∑ H : BitString (k * wLen), score (H, hashFn H w) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun H _ => ?_
      simp only [score, hwordEq H w]
    rw [hsub]
    change ((2 ^ (k * wLen) : ℝ)⁻¹ * (((D.Sset x b v).card : ℝ)⁻¹ *
        ∑ w ∈ D.Sset x b v, ∑ H : BitString (k * wLen), score (H, hashFn H w))) =
      1 - (((D.Sset x b v).card : ℝ) * (2 ^ (k * wLen) : ℝ) -
        ∑ w ∈ D.Sset x b v, ∑ H : BitString (k * wLen), score (H, hashFn H w)) /
        (((D.Sset x b v).card : ℝ) * (2 ^ (k * wLen) : ℝ))
    field_simp [hcardPos.ne', h2pos.ne']
    ring
  rw [hPeq, hQeq] at habs
  have hdiff : |(1 - D.condErr O x b k v) - D.trialProb O x b k v| ≤ 1 / 4 := by
    nlinarith
  have h1 := (abs_le.mp hdiff).2
  linarith

end UEData

end Papers.lipics_itcs_2021_29
