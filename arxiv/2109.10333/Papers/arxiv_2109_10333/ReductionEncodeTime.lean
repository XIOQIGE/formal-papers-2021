module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, Valia Mitsou, "Fine-grained
   Meta-Theorems for Vertex Integrity", arXiv:2109.10333, https://arxiv.org/abs/2109.10333, DOI:
   https://doi.org/10.46298/lmcs-20(4:18)2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10333.ReductionEncode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificate for the Concrete Graph Reduction `redGraphOfGraph`

This module proves that `redGraphOfGraph` (defined in `ReductionEncode.lean`) runs in polynomial
time on multi-tape Turing machines, supporting the Section 4 fine-grained lower bounds of Lampis
and Mitsou (`arXiv:2109.10333`, LMCS 2024).

## Main results

* `computableInPolyTime_redGraphOfGraph`: `redGraphOfGraph` is computable in polynomial time.
-/

public section

namespace Papers.arxiv_2109_10333

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem computableInPolyTime_graph_mk_red :
    ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) => Graph.mk p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encNat))) encGraph :=
  of_eq fun _ => rfl

private abbrev RedAdjCtx := (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ)

private abbrev encRedAdjP : (ℕ × ℕ × List (ℕ × ℕ)) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList (encPair encNat encNat)))

private abbrev encRedAdjIn : RedAdjCtx ↪ List Bool :=
  encPair encRedAdjP (encPair encUnary encUnary)

private theorem computableInPolyTime_sepW_aux
    {fs fi fb : RedAdjCtx → ℕ}
    (hs : ComputableInPolyTime fs encRedAdjIn encUnary)
    (hi : ComputableInPolyTime fi encRedAdjIn encNat)
    (hb : ComputableInPolyTime fb encRedAdjIn encUnary) :
    ComputableInPolyTime
      (fun p => if fs p < p.1.2.1 then decide (fs p = fb p)
        else Nat.testBit (fi p) (fb p * p.1.2.1 + (fs p - p.1.2.1)))
      encRedAdjIn encBool := by
  have hk : ComputableInPolyTime (fun p : RedAdjCtx => p.1.2.1) encRedAdjIn encUnary :=
    ((fst encUnary (encList (encPair encNat encNat))).comp
      (snd encUnary (encPair encUnary (encList (encPair encNat encNat))))).comp
      (fst encRedAdjP (encPair encUnary encUnary))
  exact ite_decide (unary_lt.comp (hs.prod hk)) (decide_eq' hs hb)
    (binary_testBit hi (unary_add.comp ((unary_mul.comp (hb.prod hk)).prod
      (unary_sub.comp (hs.prod hk)))))

private theorem computableInPolyTime_redAdjCtx_bounds :
    ComputableInPolyTime (fun p : RedAdjCtx => p.1.1) encRedAdjIn encUnary ∧
    ComputableInPolyTime (fun p : RedAdjCtx => p.1.2.1) encRedAdjIn encUnary ∧
    ComputableInPolyTime (fun p : RedAdjCtx => p.2.1) encRedAdjIn encUnary ∧
    ComputableInPolyTime (fun p : RedAdjCtx => p.2.2) encRedAdjIn encUnary ∧
    ComputableInPolyTime (fun p : RedAdjCtx => 2 * p.1.2.1) encRedAdjIn encUnary ∧
    ComputableInPolyTime (fun p : RedAdjCtx => 2 * p.1.2.1 + p.1.1 * p.1.2.1)
      encRedAdjIn encUnary ∧
    ComputableInPolyTime
      (fun p : RedAdjCtx => 2 * p.1.2.1 + p.1.1 * p.1.2.1 + p.1.1 * p.1.2.1)
      encRedAdjIn encUnary := by
  have hn : ComputableInPolyTime (fun p : RedAdjCtx => p.1.1) encRedAdjIn encUnary :=
    (fst _ _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun p : RedAdjCtx => p.1.2.1) encRedAdjIn encUnary :=
    ((fst _ _).comp (snd _ _)).comp (fst _ _)
  have hu : ComputableInPolyTime (fun p : RedAdjCtx => p.2.1) encRedAdjIn encUnary :=
    (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : RedAdjCtx => p.2.2) encRedAdjIn encUnary :=
    (snd _ _).comp (snd _ _)
  have hsepEnd := unary_mul.comp ((const 2).prod hk)
  have hnk := unary_mul.comp (hn.prod hk)
  have hwEnd := unary_add.comp (hsepEnd.prod hnk)
  have hwlEnd := unary_add.comp (hwEnd.prod hnk)
  exact ⟨hn, hk, hu, hv, hsepEnd, hwEnd, hwlEnd⟩

private theorem computableInPolyTime_redNatAdjDir_case1 :
    ComputableInPolyTime
      (fun p : RedAdjCtx =>
        let sepEnd := 2 * p.1.2.1; let wEnd := sepEnd + p.1.1 * p.1.2.1
        let wlEnd := wEnd + p.1.1 * p.1.2.1; let stride := 7 * p.1.2.1 + 5
        if wEnd ≤ p.2.2 ∧ p.2.2 < wlEnd then false
        else if sepEnd ≤ p.2.2 ∧ p.2.2 < wEnd then
          let off := p.2.2 - sepEnd
          if p.2.1 < p.1.2.1 then decide (p.2.1 = off % p.1.2.1)
          else Nat.testBit (off / p.1.2.1) (off % p.1.2.1 * p.1.2.1 + (p.2.1 - p.1.2.1))
        else if wlEnd ≤ p.2.2 then
          let jOff := (p.2.2 - wlEnd) / stride; let loc := (p.2.2 - wlEnd) % stride
          let e := p.1.2.2.getD jOff (0, 0)
          if loc < p.1.2.1 then
            if p.2.1 < p.1.2.1 then decide (p.2.1 = loc)
            else Nat.testBit e.1 (loc * p.1.2.1 + (p.2.1 - p.1.2.1))
          else if 3 * p.1.2.1 ≤ loc ∧ loc < 4 * p.1.2.1 then
            if p.2.1 < p.1.2.1 then decide (p.2.1 = loc - 3 * p.1.2.1)
            else Nat.testBit e.2 ((loc - 3 * p.1.2.1) * p.1.2.1 + (p.2.1 - p.1.2.1))
          else false
        else false) encRedAdjIn encBool := by
  obtain ⟨_, hk, hu, hv, hsepEnd, hwEnd, hwlEnd⟩ := computableInPolyTime_redAdjCtx_bounds
  have hedges : ComputableInPolyTime (fun p : RedAdjCtx => p.1.2.2) encRedAdjIn
      (encList (encPair encNat encNat)) := ((snd _ _).comp (snd _ _)).comp (fst _ _)
  have hstride := unary_add.comp ((unary_mul.comp ((const 7).prod hk)).prod (const 5))
  have h3k := unary_mul.comp ((const 3).prod hk)
  have h4k := unary_mul.comp ((const 4).prod hk)
  have hv_off := unary_sub.comp (hv.prod hsepEnd)
  have hv_i := unary_to_binary.comp (unary_div.comp (hv_off.prod hk))
  have hv_b := unary_mod.comp (hv_off.prod hk)
  have hv_jOff := unary_div.comp ((unary_sub.comp (hv.prod hwlEnd)).prod hstride)
  have hv_loc := unary_mod.comp ((unary_sub.comp (hv.prod hwlEnd)).prod hstride)
  have hv_e := (listGetD (encA := encPair encNat encNat) (encL := encList (encPair encNat encNat))
    (0, 0)).comp (hedges.prod hv_jOff)
  have hv_e1 := (fst encNat encNat).comp hv_e
  have hv_e2 := (snd encNat encNat).comp hv_e
  have hc_wl := decide_and (unary_le.comp (hwEnd.prod hv)) (unary_lt.comp (hv.prod hwlEnd))
  have hc_w := decide_and (unary_le.comp (hsepEnd.prod hv)) (unary_lt.comp (hv.prod hwEnd))
  have hc_e := unary_le.comp (hwlEnd.prod hv)
  have hsub_e := ite_decide (unary_lt.comp (hv_loc.prod hk))
    (computableInPolyTime_sepW_aux hu hv_e1 hv_loc)
    (ite_decide (decide_and (unary_le.comp (h3k.prod hv_loc)) (unary_lt.comp (hv_loc.prod h4k)))
      (computableInPolyTime_sepW_aux hu hv_e2 (unary_sub.comp (hv_loc.prod h3k)))
      (const false))
  exact ite_decide hc_wl (const false)
    (ite_decide hc_w (computableInPolyTime_sepW_aux hu hv_i hv_b)
      (ite_decide hc_e hsub_e (const false)))

private theorem computableInPolyTime_redNatAdjDir_case2 :
    ComputableInPolyTime
      (fun p : RedAdjCtx =>
        let sepEnd := 2 * p.1.2.1; let wEnd := sepEnd + p.1.1 * p.1.2.1
        let wlEnd := wEnd + p.1.1 * p.1.2.1; let off := p.2.1 - sepEnd
        if sepEnd ≤ p.2.2 ∧ p.2.2 < wEnd then
          decide ((p.2.2 - sepEnd) / p.1.2.1 = off / p.1.2.1 ∧
            (p.2.2 - sepEnd) % p.1.2.1 ≠ off % p.1.2.1)
        else if wEnd ≤ p.2.2 ∧ p.2.2 < wlEnd then decide (p.2.2 - wEnd = off)
        else false) encRedAdjIn encBool := by
  obtain ⟨_, hk, hu, hv, hsepEnd, hwEnd, hwlEnd⟩ := computableInPolyTime_redAdjCtx_bounds
  have hu_off := unary_sub.comp (hu.prod hsepEnd)
  have hv_off := unary_sub.comp (hv.prod hsepEnd)
  have hu_i := unary_div.comp (hu_off.prod hk)
  have hu_b := unary_mod.comp (hu_off.prod hk)
  have hc_w := decide_and (unary_le.comp (hsepEnd.prod hv)) (unary_lt.comp (hv.prod hwEnd))
  have hc_wl := decide_and (unary_le.comp (hwEnd.prod hv)) (unary_lt.comp (hv.prod hwlEnd))
  have hb_w := decide_and (decide_eq' (unary_div.comp (hv_off.prod hk)) hu_i)
    (decide_ne (unary_mod.comp (hv_off.prod hk)) hu_b)
  have hb_wl := decide_eq' (unary_sub.comp (hv.prod hwEnd)) hu_off
  exact ite_decide hc_w hb_w (ite_decide hc_wl hb_wl (const false))

private theorem computableInPolyTime_redNatAdjDir_case4 :
    ComputableInPolyTime
      (fun p : RedAdjCtx =>
        let sepEnd := 2 * p.1.2.1; let wEnd := sepEnd + p.1.1 * p.1.2.1
        let wlEnd := wEnd + p.1.1 * p.1.2.1; let stride := 7 * p.1.2.1 + 5
        let jOff := (p.2.1 - wlEnd) / stride; let loc := (p.2.1 - wlEnd) % stride
        if wlEnd ≤ p.2.2 ∧ (p.2.2 - wlEnd) / stride = jOff then
          let loc2 := (p.2.2 - wlEnd) % stride
          if loc < p.1.2.1 then
            decide (loc2 < p.1.2.1 ∧ loc2 ≠ loc) ||
              decide (p.1.2.1 ≤ loc2 ∧ loc2 < 3 * p.1.2.1 ∧ (loc2 - p.1.2.1) / 2 = loc) ||
              decide (loc2 = 7 * p.1.2.1)
          else if 3 * p.1.2.1 ≤ loc ∧ loc < 4 * p.1.2.1 then
            let β := loc - 3 * p.1.2.1
            decide (3 * p.1.2.1 ≤ loc2 ∧ loc2 < 4 * p.1.2.1 ∧ loc2 ≠ loc) ||
              decide (4 * p.1.2.1 ≤ loc2 ∧ loc2 < 7 * p.1.2.1 ∧
                (loc2 - 4 * p.1.2.1) / 3 = β) ||
              decide (loc2 = 7 * p.1.2.1)
          else if loc = 7 * p.1.2.1 then
            decide (7 * p.1.2.1 + 1 ≤ loc2 ∧ loc2 < 7 * p.1.2.1 + 5)
          else false
        else false) encRedAdjIn encBool := by
  obtain ⟨_, hk, hu, hv, _, _, hwlEnd⟩ := computableInPolyTime_redAdjCtx_bounds
  have hstride := unary_add.comp ((unary_mul.comp ((const 7).prod hk)).prod (const 5))
  have h3k := unary_mul.comp ((const 3).prod hk)
  have h4k := unary_mul.comp ((const 4).prod hk)
  have h7k := unary_mul.comp ((const 7).prod hk)
  have h7k1 := unary_add.comp (h7k.prod (const 1))
  have h7k5 := unary_add.comp (h7k.prod (const 5))
  have hu_jOff := unary_div.comp ((unary_sub.comp (hu.prod hwlEnd)).prod hstride)
  have hu_loc := unary_mod.comp ((unary_sub.comp (hu.prod hwlEnd)).prod hstride)
  have hv_jOff := unary_div.comp ((unary_sub.comp (hv.prod hwlEnd)).prod hstride)
  have hv_loc := unary_mod.comp ((unary_sub.comp (hv.prod hwlEnd)).prod hstride)
  have hc_same := decide_and (unary_le.comp (hwlEnd.prod hv)) (decide_eq' hv_jOff hu_jOff)
  have hb_y1 := bool_or.comp ((bool_or.comp
    ((decide_and (unary_lt.comp (hv_loc.prod hk)) (decide_ne hv_loc hu_loc)).prod
      (decide_and (unary_le.comp (hk.prod hv_loc))
        (decide_and (unary_lt.comp (hv_loc.prod h3k))
          (decide_eq' (unary_div.comp ((unary_sub.comp (hv_loc.prod hk)).prod (const 2)))
            hu_loc))))).prod
    (decide_eq' hv_loc h7k))
  have hu_b2 := unary_sub.comp (hu_loc.prod h3k)
  have hb_y2 := bool_or.comp ((bool_or.comp
    ((decide_and (unary_le.comp (h3k.prod hv_loc))
      (decide_and (unary_lt.comp (hv_loc.prod h4k)) (decide_ne hv_loc hu_loc))).prod
      (decide_and (unary_le.comp (h4k.prod hv_loc))
        (decide_and (unary_lt.comp (hv_loc.prod h7k))
          (decide_eq' (unary_div.comp ((unary_sub.comp (hv_loc.prod h4k)).prod (const 3)))
            hu_b2))))).prod
    (decide_eq' hv_loc h7k))
  have hb_ap := decide_and (unary_le.comp (h7k1.prod hv_loc)) (unary_lt.comp (hv_loc.prod h7k5))
  have hbody := ite_decide (unary_lt.comp (hu_loc.prod hk)) hb_y1
    (ite_decide (decide_and (unary_le.comp (h3k.prod hu_loc)) (unary_lt.comp (hu_loc.prod h4k)))
      hb_y2 (ite_decide (decide_eq' hu_loc h7k) hb_ap (const false)))
  exact ite_decide hc_same hbody (const false)

private theorem computableInPolyTime_redNatAdjDir :
    ComputableInPolyTime
      (fun p : RedAdjCtx => redNatAdjDir p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      encRedAdjIn encBool := by
  simp only [redNatAdjDir_eq]
  have hn : ComputableInPolyTime (fun p : RedAdjCtx => p.1.1) encRedAdjIn encUnary :=
    (fst _ _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun p : RedAdjCtx => p.1.2.1) encRedAdjIn encUnary :=
    ((fst _ _).comp (snd _ _)).comp (fst _ _)
  have hu : ComputableInPolyTime (fun p : RedAdjCtx => p.2.1) encRedAdjIn encUnary :=
    (fst _ _).comp (snd _ _)
  have hsepEnd := unary_mul.comp ((const 2).prod hk)
  have hnk := unary_mul.comp (hn.prod hk)
  have hwEnd := unary_add.comp (hsepEnd.prod hnk)
  have hwlEnd := unary_add.comp (hwEnd.prod hnk)
  exact ite_decide (unary_lt.comp (hu.prod hsepEnd)) computableInPolyTime_redNatAdjDir_case1
    (ite_decide (unary_lt.comp (hu.prod hwEnd)) computableInPolyTime_redNatAdjDir_case2
      (ite_decide (unary_lt.comp (hu.prod hwlEnd)) (const false)
        computableInPolyTime_redNatAdjDir_case4))

private theorem computableInPolyTime_padPowTwo :
    ComputableInPolyTime padPowTwo encUnary encUnary := by
  have hfold := foldlWith (encIn := encUnary) (encP := encUnary) (encA := encUnary)
    (encL := encList encUnary) (encB := encUnary)
    (par := id) (list := List.range) (init := fun _ => 4)
    (step := fun n p _ => if p < n then 2 * p else p)
    id' range (const 4)
    (by
      let encQ := encPair (encPair encUnary encUnary) encUnary
      have hn : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) encQ encUnary :=
        (fst _ _).comp (fst _ _)
      have hp : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encQ encUnary :=
        (snd _ _).comp (fst _ _)
      exact ite_decide (unary_lt.comp (hp.prod hn))
        (unary_mul.comp ((const 2).prod hp)) hp)
    (B := fun n => 2 * n + 8)
    ((unary_add.comp ((unary_mul.comp ((const 2).prod id')).prod (const 8))).polyBounded)
    (by
      intro n i _
      simp only [encUnary_apply, List.length_replicate]
      suffices ∀ (l : List ℕ) (p : ℕ), p ≤ 2 * max 4 n →
          l.foldl (fun a _ => if a < n then 2 * a else a) p ≤ 2 * max 4 n by
        have h4 := this ((List.range n).take i) 4 (by omega)
        have hm : max 4 n ≤ n + 4 := by omega
        dsimp only [id]
        linarith
      intro l; induction l with
      | nil => intro p hp; exact hp
      | cons _ ls ih =>
        intro p hp; refine ih _ ?_
        by_cases hlt : p < n
        · simp only [hlt, ite_true]; omega
        · simp only [hlt, ite_false]; exact hp)
  have heq : padPowTwo =
      fun n => (List.range n).foldl (fun p _ => if p < n then 2 * p else p) 4 := by
    funext n
    have hstep_pow : ∀ (t : ℕ),
        (List.range t).foldl (fun p _ => if p < n then 2 * p else p) 4 =
          2 ^ (min (padPowTwoExp n) (t + 2)) := by
      intro t; induction t with
      | zero => simp [Nat.min_eq_right (padPowTwoExp_ge_two n)]
      | succ t ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        by_cases hlt : 2 ^ min (padPowTwoExp n) (t + 2) < n
        · have hmin_lt : min (padPowTwoExp n) (t + 2) < padPowTwoExp n := by
            by_contra hge
            have hle := le_padPowTwo n; simp only [padPowTwo_eq] at hle
            have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (not_lt.mp hge)
            omega
          simp only [hlt, ite_true]
          rw [show min (padPowTwoExp n) (t + 2) = t + 2 by omega,
            show min (padPowTwoExp n) (t + 1 + 2) = t + 3 by omega,
            show t + 3 = (t + 2) + 1 by omega, pow_succ]; ring
        · have hge : padPowTwoExp n ≤ min (padPowTwoExp n) (t + 2) := by
            have h1 : 4 ≤ 2 ^ min (padPowTwoExp n) (t + 2) :=
              (show 4 = 2 ^ 2 by norm_num).symm ▸
                Nat.pow_le_pow_right (by norm_num) (le_min (padPowTwoExp_ge_two n) (by omega))
            have hclog := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (max_le h1 (not_lt.mp hlt))
            exact max_le (le_min (padPowTwoExp_ge_two n) (by omega)) hclog
          simp only [hlt, ite_false]
          rw [le_antisymm (min_le_left _ _) hge,
            show min (padPowTwoExp n) (t + 1 + 2) = padPowTwoExp n by omega]
    have hle_exp : padPowTwoExp n ≤ n + 2 := by
      have h1 : 4 ≤ 2 ^ (n + 2) :=
        (show 4 = 2 ^ 2 by norm_num).symm ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : n ≤ 2 ^ (n + 2) := (le_of_lt Nat.lt_two_pow_self).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact max_le (by omega) ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (max_le h1 h2))
    rw [hstep_pow n, Nat.min_eq_left hle_exp]; rfl
  rw [heq]; exact hfold

private theorem computableInPolyTime_redParam :
    ComputableInPolyTime redParam encUnary encUnary := by
  have hclog_le_one : ∀ n ≤ 1, Nat.clog 2 n = 0 := fun n hn =>
    Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (by simpa using hn))
  have hclog2 : ComputableInPolyTime (fun n : ℕ => Nat.clog 2 n) encUnary encUnary := by
    have hsz := binary_size.comp (unary_to_binary.comp (unary_sub.comp (id'.prod (const 1))))
    have hres := ite_decide (unary_le.comp (id'.prod (const 1))) (const 0) hsz
    have heq : (fun n : ℕ => Nat.clog 2 n) =
        fun n => if n ≤ 1 then 0 else (n - 1).size := by
      funext n
      by_cases h1 : n ≤ 1
      · simp [h1, hclog_le_one n h1]
      · simp only [h1, ite_false]
        apply le_antisymm
        · rw [Nat.clog_le_iff_le_pow (by norm_num)]; have := Nat.lt_size_self (n - 1); omega
        · rw [Nat.size_le]; have := Nat.le_pow_clog (by norm_num : 1 < 2) n; omega
    rw [heq]; exact hres
  have hfind := findWith (encIn := encUnary) (encP := encUnary) (encA := encUnary)
    (test := fun q : ℕ × ℕ => decide (1 ≤ q.2) && decide (q.1 ≤ q.2 * q.2))
    (par := fun n => Nat.clog 2 n) (list := fun n => List.range (n + 2))
    (bool_and.comp ((unary_le.comp ((const 1).prod (snd _ _))).prod
      (unary_le.comp ((fst _ _).prod (unary_mul.comp ((snd _ _).prod (snd _ _)))))))
    hclog2 (range.comp (unary_add.comp (id'.prod (const 2))))
  have hres := (optionGetD encUnary).comp (hfind.prod (const 1))
  have heq : redParam =
      fun n => ((List.range (n + 2)).find?
        (fun k => decide (1 ≤ k) && decide (Nat.clog 2 n ≤ k * k))).getD 1 := by
    funext n
    have hmin : ((List.range (n + 2)).find?
        fun k => decide (1 ≤ k) && decide (Nat.clog 2 n ≤ k * k)) = some (redParam n) := by
      have hrp_lt : redParam n < n + 2 := by
        have hcl : Nat.clog 2 n ≤ n := by
          by_cases h1 : n ≤ 1
          · rw [hclog_le_one n h1]; omega
          · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_of_lt Nat.lt_two_pow_self)
        have hcs : ceilSqrt (Nat.clog 2 n) ≤ Nat.clog 2 n := by
          simp only [ceilSqrt_eq]
          have hsq := Nat.sqrt_le_self (Nat.clog 2 n)
          split_ifs with h
          · exact hsq
          · by_cases h0 : Nat.clog 2 n = 0
            · simp [h0] at h
            · by_cases h1 : Nat.clog 2 n = 1
              · simp [h1] at h
              · have := Nat.sqrt_lt_self (show 1 < Nat.clog 2 n by omega); omega
        simp only [redParam_eq]; omega
      have hrp_ok :
          (decide (1 ≤ redParam n) && decide (Nat.clog 2 n ≤ redParam n * redParam n)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨one_le_redParam n,
          by rw [← sq]; exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_two_pow_redParam_sq n)⟩
      have hfirst : ∀ k < redParam n,
          (decide (1 ≤ k) && decide (Nat.clog 2 n ≤ k * k)) = false := by
        intro k hk
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]
        by_cases hk0 : k = 0
        · left; omega
        · right
          have hlt_cs : k < ceilSqrt (Nat.clog 2 n) := by simp only [redParam_eq] at hk; omega
          simp only [ceilSqrt_eq] at hlt_cs
          split_ifs at hlt_cs with hsq
          · have h1 := Nat.mul_le_mul hlt_cs hlt_cs
            have h2 := Nat.sqrt_le (Nat.clog 2 n); nlinarith
          · have : k ≤ Nat.sqrt (Nat.clog 2 n) := by omega
            have h1 := Nat.mul_le_mul this this
            rcases eq_or_lt_of_le (Nat.sqrt_le (Nat.clog 2 n)) with heq | hlt
            · exact (hsq heq).elim
            · omega
      rw [List.find?_eq_some_iff_append]
      refine ⟨hrp_ok, List.range (redParam n), (List.range (n + 2)).drop (redParam n + 1), ?_, ?_⟩
      · have hsplit : List.range (n + 2) =
            (List.range (n + 2)).take (redParam n) ++
            (List.range (n + 2))[redParam n]'(by simp [hrp_lt]) ::
            (List.range (n + 2)).drop (redParam n + 1) := by
          conv_lhs => rw [← List.take_append_drop (redParam n) (List.range (n + 2))]
          congr 1
          exact List.drop_eq_getElem_cons (by simp [hrp_lt])
        have htk : (List.range (n + 2)).take (redParam n) = List.range (redParam n) := by
          rw [List.take_range]; exact congrArg List.range (Nat.min_eq_left (by omega))
        simpa [htk] using hsplit
      · intro b hb
        simp [hfirst b (List.mem_range.mp hb)]
    simp [hmin]
  rw [heq]; exact hres

private theorem computableInPolyTime_graphEdgePairs :
    ComputableInPolyTime graphEdgePairs encGraph (encList (encPair encNat encNat)) := by
  rw [funext graphEdgePairs_eq]
  have hV := Graph.computableInPolyTime_distinctVertices
  have hrng := range.comp ((length_list encNat).comp hV)
  have hinner : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ =>
        ((List.range q.1.2.length).filter fun j =>
          decide (q.2 < j) && q.1.1.adjBool (q.1.2.getD q.2 0) (q.1.2.getD j 0)).map
          fun j => (q.2, j))
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList (encPair encNat encNat)) := by
    let encQ := encPair (encPair encGraph (encList encNat)) encUnary
    have hG : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.1.1) encQ encGraph :=
      (fst _ _).comp (fst _ _)
    have hVl : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.1.2) encQ
        (encList encNat) := (snd _ _).comp (fst _ _)
    have hi : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.2) encQ encUnary :=
      snd _ _
    have hrng_q := range.comp ((length_list encNat).comp hVl)
    have htest : ComputableInPolyTime
        (fun r : ((Graph × List ℕ) × ℕ) × ℕ =>
          decide (r.1.2 < r.2) && r.1.1.1.adjBool (r.1.1.2.getD r.1.2 0) (r.1.1.2.getD r.2 0))
        (encPair encQ encUnary) encBool :=
      bool_and.comp ((unary_lt.comp ((hi.comp (fst _ _)).prod (snd _ _))).prod
        (Graph.computableInPolyTime_adjBool_comp (hG.comp (fst _ _))
          ((listGetD (encA := encNat) (encL := encList encNat) 0).comp
            ((hVl.comp (fst _ _)).prod (hi.comp (fst _ _))))
          ((listGetD (encA := encNat) (encL := encList encNat) 0).comp
            ((hVl.comp (fst _ _)).prod (snd _ _)))))
    have hfilt := filterWith (encIn := encQ) (encP := encQ) (encA := encUnary)
      (test := fun r =>
        decide (r.1.2 < r.2) && r.1.1.1.adjBool (r.1.1.2.getD r.1.2 0) (r.1.1.2.getD r.2 0))
      (par := id) (list := fun q => List.range q.1.2.length) htest id' hrng_q
    exact mapWith (encIn := encQ) (encP := encUnary) (encA := encUnary)
      (encB := encPair encNat encNat)
      (f := fun r : ℕ × ℕ => (r.1, r.2)) (par := fun q => q.2)
      (list := fun q => (List.range q.1.2.length).filter _)
      ((unary_to_binary.comp (fst _ _)).prod (unary_to_binary.comp (snd _ _))) hi hfilt
  exact flatMapWith (encIn := encGraph) (encP := encPair encGraph (encList encNat))
    (encA := encUnary) (encB := encPair encNat encNat)
    (f := fun q => ((List.range q.1.2.length).filter _).map fun j => (q.2, j))
    (par := fun G => (G, G.distinctVertices))
    (list := fun G => List.range G.distinctVertices.length)
    hinner (id'.prod hV) hrng

/-- Polynomial-time certificate for `redGraphOfGraph`. -/
theorem computableInPolyTime_redGraphOfGraph :
    ComputableInPolyTime redGraphOfGraph encGraph (encPair encGraph (encList encNat)) := by
  rw [funext redGraphOfGraph_eq]
  have hVlen : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (length_list encNat).comp' Graph.computableInPolyTime_distinctVertices
  have hn_c : ComputableInPolyTime (fun G : Graph => padPowTwo G.distinctVertices.length)
      encGraph encUnary :=
    computableInPolyTime_padPowTwo.comp' hVlen
  have hk_c : ComputableInPolyTime (fun G : Graph => redParam (padPowTwo G.distinctVertices.length))
      encGraph encUnary :=
    computableInPolyTime_redParam.comp' hn_c
  have hm_c : ComputableInPolyTime (fun G : Graph => (graphEdgePairs G).length) encGraph encUnary :=
    (length_list (encPair encNat encNat)).comp' computableInPolyTime_graphEdgePairs
  have hN_c : ComputableInPolyTime
      (fun G : Graph =>
        let n := padPowTwo G.distinctVertices.length; let k := redParam n
        2 * k + 2 * k * n + (7 * k + 5) * (graphEdgePairs G).length) encGraph encUnary := by
    have h2k := unary_mul.comp' ((const 2).prod hk_c)
    have h2kn := unary_mul.comp' (h2k.prod hn_c)
    have h7k5 := unary_add.comp' ((unary_mul.comp' ((const 7).prod hk_c)).prod (const 5))
    exact unary_add.comp'
      ((unary_add.comp' (h2k.prod h2kn)).prod (unary_mul.comp' (h7k5.prod hm_c)))
  have hrng_u := range.comp' hN_c
  have hrng_b : ComputableInPolyTime
      (fun G : Graph =>
        let n := padPowTwo G.distinctVertices.length; let k := redParam n
        List.range (2 * k + 2 * k * n + (7 * k + 5) * (graphEdgePairs G).length))
      encGraph (encList encNat) := by
    have h := mapWithInput (f := fun (_ : Graph) (a : ℕ) => a)
      hrng_u (unary_to_binary.comp' (snd encGraph encUnary))
    simpa only [List.map_id'] using h
  have hsep_u := range.comp' (unary_mul.comp' ((const 2).prod hk_c))
  have hsep_b : ComputableInPolyTime
      (fun G : Graph => List.range (2 * redParam (padPowTwo G.distinctVertices.length)))
      encGraph (encList encNat) := by
    have h := mapWithInput (f := fun (_ : Graph) (a : ℕ) => a)
      hsep_u (unary_to_binary.comp' (snd encGraph encUnary))
    simpa only [List.map_id'] using h
  have hctx : ComputableInPolyTime
      (fun G : Graph =>
        (padPowTwo G.distinctVertices.length,
          (redParam (padPowTwo G.distinctVertices.length), graphEdgePairs G)))
      encGraph encRedAdjP := hn_c.prod (hk_c.prod computableInPolyTime_graphEdgePairs)
  have hinner_H : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
        ((List.range q.1.2).filter fun v =>
          decide (q.2 < v) &&
            (redNatAdjDir q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 v ||
              redNatAdjDir q.1.1.1 q.1.1.2.1 q.1.1.2.2 v q.2)).map fun v => (q.2, v))
      (encPair (encPair encRedAdjP encUnary) encUnary) (encList (encPair encNat encNat)) := by
    let encQ := encPair (encPair encRedAdjP encUnary) encUnary
    have hC : ComputableInPolyTime (fun q : ((ℕ × ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.1)
        encQ encRedAdjP := (fst _ _).comp (fst _ _)
    have hN' : ComputableInPolyTime (fun q : ((ℕ × ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.2)
        encQ encUnary := (snd _ _).comp (fst _ _)
    have hu' : ComputableInPolyTime (fun q : ((ℕ × ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => q.2)
        encQ encUnary := snd _ _
    have htest := bool_and.comp ((unary_lt.comp ((hu'.comp (fst _ _)).prod (snd _ _))).prod
      (bool_or.comp
        ((computableInPolyTime_redNatAdjDir.comp
          ((hC.comp (fst _ _)).prod ((hu'.comp (fst _ _)).prod (snd _ _)))).prod
         (computableInPolyTime_redNatAdjDir.comp
          ((hC.comp (fst _ _)).prod ((snd _ _).prod (hu'.comp (fst _ _))))))))
    have hfilt := filterWith (encIn := encQ) (encP := encQ) (encA := encUnary)
      (test := fun r => decide (r.1.2 < r.2) &&
        (redNatAdjDir r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2 r.1.2 r.2 ||
          redNatAdjDir r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2 r.2 r.1.2))
      (par := id) (list := fun q => List.range q.1.2)
      htest id' (range.comp hN')
    exact mapWith (encIn := encQ) (encP := encUnary) (encA := encUnary)
      (encB := encPair encNat encNat)
      (f := fun r : ℕ × ℕ => (r.1, r.2)) (par := fun q => q.2)
      (list := fun q => (List.range q.1.2).filter fun v =>
        decide (q.2 < v) &&
          (redNatAdjDir q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 v ||
            redNatAdjDir q.1.1.1 q.1.1.2.1 q.1.1.2.2 v q.2))
      ((unary_to_binary.comp (fst _ _)).prod (unary_to_binary.comp (snd _ _))) hu' hfilt
  have hHedges := flatMapWith (encIn := encGraph) (encP := encPair encRedAdjP encUnary)
    (encA := encUnary) (encB := encPair encNat encNat)
    (f := fun q => ((List.range q.1.2).filter fun v =>
      decide (q.2 < v) &&
        (redNatAdjDir q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 v ||
          redNatAdjDir q.1.1.1 q.1.1.2.1 q.1.1.2.2 v q.2)).map fun v => (q.2, v))
    (par := fun G => ((padPowTwo G.distinctVertices.length,
      (redParam (padPowTwo G.distinctVertices.length), graphEdgePairs G)),
      2 * redParam (padPowTwo G.distinctVertices.length) +
        2 * redParam (padPowTwo G.distinctVertices.length) * padPowTwo G.distinctVertices.length +
        (7 * redParam (padPowTwo G.distinctVertices.length) + 5) * (graphEdgePairs G).length))
    (list := fun G =>
      let n := padPowTwo G.distinctVertices.length; let k := redParam n
      List.range (2 * k + 2 * k * n + (7 * k + 5) * (graphEdgePairs G).length))
    hinner_H (hctx.prod hN_c) hrng_u
  have hres := (computableInPolyTime_graph_mk_red.comp' (hrng_b.prod hHedges)).prod hsep_b
  simpa only [] using hres

end Papers.arxiv_2109_10333
