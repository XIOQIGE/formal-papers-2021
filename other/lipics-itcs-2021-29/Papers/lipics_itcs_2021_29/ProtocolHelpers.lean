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

public import Papers.lipics_itcs_2021_29.InteractiveBounds
public import CslibFrontier.Computability.Complexity.Classes.IP.Games
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marginal Counting and Message-Decoding Helpers for the Interactive Protocol

This module collects reusable structural lemmas shared by the completeness and soundness proofs of
the 4-message interactive protocol:

* Marginal counting lift lemmas over `CoinTuple P N` (`card_coinTuple_of_u`, `card_coinTuple_of_r`,
  `card_coinTuple_of_w`, `card_coinTuple_of_slb`, `card_coinTuple_of_hash`,
  `card_coinTuple_of_w_all`).
* Exact message-length and fixed-width decoding lemmas (`length_protoMsg_zero`,
  `length_protoMsg_two`, `listRow_flatten_fixed`, `emit_length_le`, `decodeOptBits`,
  `decodeOptBits_encodeOptBits`, `protoDec_extract`, `countP_range_mul_eq_card_prod`,
  `secretW_eq_ofFn_ofList`, `unpackAffineSeed_take`, `ofFn_fin_val_eq_range`, `nat_prod_lt_prod`).
-/

public section

namespace Papers.lipics_itcs_2021_29

open Finset Cslib Cslib.BitString Cslib.BitString.LinearHash Cslib.Complexity
open Cslib.Probability Turing.MultiTapeTM

/-! ### General List / Product / Affine-Seed Helpers -/

theorem ofFn_fin_val_eq_range (n : ℕ) : (List.ofFn fun i : Fin n => i.val) = List.range n := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem nat_prod_lt_prod {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℕ} (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hlt a (mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [prod_cons, prod_cons]
    have hfa : f a < g a := hlt a (mem_cons_self a t)
    have hft : ∏ i ∈ t, f i < ∏ i ∈ t, g i := ih fun i hi => hlt i (mem_cons_of_mem hi)
    have hg : 0 < ∏ i ∈ t, g i := Nat.pos_of_ne_zero (by
      intro h0
      rw [Finset.prod_eq_zero_iff] at h0
      obtain ⟨j, hj, hgj⟩ := h0
      have := hlt j (mem_cons_of_mem hj)
      omega)
    calc f a * ∏ i ∈ t, f i ≤ f a * ∏ i ∈ t, g i := Nat.mul_le_mul_left _ hft.le
      _ < g a * ∏ i ∈ t, g i := Nat.mul_lt_mul_of_pos_right hfa hg

theorem unpackAffineSeed_take (k n : ℕ) (seed : List Bool) :
    unpackAffineSeed k n (seed.take (k * n + k)) = unpackAffineSeed k n seed := by
  refine Prod.ext (funext fun i => List.ofFn_injective ?_) (List.ofFn_injective ?_)
  · rw [ofFn_unpackAffineSeed_fst, ofFn_unpackAffineSeed_fst, List.take_take,
      Nat.min_eq_left (Nat.le_add_right (k * n) k)]
  · rw [ofFn_unpackAffineSeed_snd, ofFn_unpackAffineSeed_snd]
    have hsub1 : (seed.take (k * n + k)).drop (k * n) = (seed.drop (k * n)).take k := by
      rw [List.drop_take]; congr 1; omega
    rw [hsub1]
    exact listRow_take_of_le k 0 k (seed.drop (k * n)) (by simp)

/-! ### Marginal Counting Helpers over `CoinTuple` -/

section MarginalCounting

theorem card_coinTuple_of_u (P : CollapseParams) (N c : ℕ)
    (bad : CoinTuple P N → Prop) [DecidablePred bad]
    (badU : BitString (P.lenU.eval N) → Prop) [DecidablePred badU]
    (hiff : ∀ t : CoinTuple P N, bad t ↔ badU t.1)
    (h : c * #{cu : BitString (P.lenU.eval N) | badU cu} ≤ 2 ^ P.lenU.eval N) :
    c * #{t : CoinTuple P N | bad t} ≤ 2 ^ P.protoRho.eval N := by
  have heq : #{t : CoinTuple P N | bad t} = #{t : CoinTuple P N | badU t.1} :=
    congrArg Finset.card (filter_congr fun t _ => hiff t)
  rw [heq]
  have h1 : #{t : CoinTuple P N | badU t.1} =
      #{cu : BitString (P.lenU.eval N) | badU cu} *
        (2 ^ P.lenR.eval N * 2 ^ P.lenW.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by
    rw [card_filter]
    simp only [Fintype.sum_prod_type]
    have hinner : ∀ cu : BitString (P.lenU.eval N),
        (∑ cr : BitString (P.lenR.eval N), ∑ cw : BitString (P.lenW.eval N),
          ∑ cslb : BitString (P.lenSLB.eval N), ∑ chash : BitString (P.lenHash.eval N),
            if badU cu then 1 else 0) =
        (if badU cu then 1 else 0) *
          (2 ^ P.lenR.eval N * 2 ^ P.lenW.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by
      intro cu
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        smul_eq_mul]
      ring
    simp_rw [hinner, ← sum_mul, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [h1, card_coinTuple_mul]
  calc c * (#{cu | badU cu} *
          (2 ^ P.lenR.eval N * 2 ^ P.lenW.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N))
      = (c * #{cu | badU cu}) *
          (2 ^ P.lenR.eval N * 2 ^ P.lenW.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by
        ring
    _ ≤ 2 ^ P.lenU.eval N *
          (2 ^ P.lenR.eval N * 2 ^ P.lenW.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) :=
        Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem card_coinTuple_of_r (P : CollapseParams) (N c : ℕ)
    (bad : CoinTuple P N → Prop) [DecidablePred bad]
    (badR : BitString (P.lenU.eval N) → BitString (P.lenR.eval N) → Prop)
    [∀ cu, DecidablePred (badR cu)]
    (hiff : ∀ t : CoinTuple P N, bad t ↔ badR t.1 t.2.1)
    (h : ∀ cu, c * #{cr : BitString (P.lenR.eval N) | badR cu cr} ≤ 2 ^ P.lenR.eval N) :
    c * #{t : CoinTuple P N | bad t} ≤ 2 ^ P.protoRho.eval N := by
  have heq : #{t : CoinTuple P N | bad t} = #{t : CoinTuple P N | badR t.1 t.2.1} :=
    congrArg Finset.card (filter_congr fun t _ => hiff t)
  rw [heq]
  have h1 : #{t : CoinTuple P N | badR t.1 t.2.1} =
      (∑ cu : BitString (P.lenU.eval N), #{cr : BitString (P.lenR.eval N) | badR cu cr}) *
        (2 ^ P.lenW.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by
    rw [card_filter]
    simp only [Fintype.sum_prod_type]
    have hin : ∀ cu cr, (∑ cw : BitString (P.lenW.eval N), ∑ cslb : BitString (P.lenSLB.eval N),
        ∑ chash : BitString (P.lenHash.eval N), if badR cu cr then 1 else 0) =
        (if badR cu cr then 1 else 0) *
          (2 ^ P.lenW.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by
      intro cu cr
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        smul_eq_mul]
      ring
    simp_rw [hin, ← sum_mul, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [h1, card_coinTuple_mul]
  have hsum : c * ∑ cu : BitString (P.lenU.eval N), #{cr | badR cu cr} ≤
      2 ^ P.lenU.eval N * 2 ^ P.lenR.eval N := by
    rw [mul_sum]
    calc ∑ cu : BitString (P.lenU.eval N), c * #{cr | badR cu cr}
        ≤ ∑ _cu : BitString (P.lenU.eval N), 2 ^ P.lenR.eval N := sum_le_sum fun cu _ => h cu
      _ = 2 ^ P.lenU.eval N * 2 ^ P.lenR.eval N := by
          simp [Fintype.card_fin, Fintype.card_bool]
  calc c * ((∑ cu, #{cr | badR cu cr}) *
          (2 ^ P.lenW.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N))
      = (c * ∑ cu, #{cr | badR cu cr}) *
          (2 ^ P.lenW.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by ring
    _ ≤ (2 ^ P.lenU.eval N * 2 ^ P.lenR.eval N) *
          (2 ^ P.lenW.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) :=
        Nat.mul_le_mul_right _ hsum
    _ = _ := by ring

theorem card_coinTuple_of_w (P : CollapseParams) (N c : ℕ)
    (bad : CoinTuple P N → Prop) [DecidablePred bad]
    (badW : BitString (P.lenU.eval N) → BitString (P.lenW.eval N) → Prop)
    [∀ cu, DecidablePred (badW cu)]
    (hiff : ∀ t : CoinTuple P N, bad t ↔ badW t.1 t.2.2.1)
    (h : ∀ cu, c * #{cw : BitString (P.lenW.eval N) | badW cu cw} ≤ 2 ^ P.lenW.eval N) :
    c * #{t : CoinTuple P N | bad t} ≤ 2 ^ P.protoRho.eval N := by
  have heq : #{t : CoinTuple P N | bad t} = #{t : CoinTuple P N | badW t.1 t.2.2.1} :=
    congrArg Finset.card (filter_congr fun t _ => hiff t)
  rw [heq]
  have h1 : #{t : CoinTuple P N | badW t.1 t.2.2.1} =
      (∑ cu : BitString (P.lenU.eval N), #{cw : BitString (P.lenW.eval N) | badW cu cw}) *
        (2 ^ P.lenR.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by
    rw [card_filter]
    simp only [Fintype.sum_prod_type]
    have hin : ∀ cu cw, (∑ cslb : BitString (P.lenSLB.eval N),
        ∑ chash : BitString (P.lenHash.eval N), if badW cu cw then 1 else 0) =
        (if badW cu cw then 1 else 0) * (2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by
      intro cu cw
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        smul_eq_mul]
      ring
    have hinR : ∀ cu : BitString (P.lenU.eval N),
        (∑ cr : BitString (P.lenR.eval N), ∑ cw : BitString (P.lenW.eval N),
          ∑ cslb : BitString (P.lenSLB.eval N), ∑ chash : BitString (P.lenHash.eval N),
            if badW cu cw then 1 else 0) =
        #{cw : BitString (P.lenW.eval N) | badW cu cw} *
          (2 ^ P.lenR.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by
      intro cu
      simp_rw [hin, ← sum_mul, ← sum_filter, sum_const, smul_eq_mul, mul_one,
        card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      ring
    simp_rw [hinR, ← sum_mul]
  rw [h1, card_coinTuple_mul]
  have hsum : c * ∑ cu : BitString (P.lenU.eval N), #{cw | badW cu cw} ≤
      2 ^ P.lenU.eval N * 2 ^ P.lenW.eval N := by
    rw [mul_sum]
    calc ∑ cu : BitString (P.lenU.eval N), c * #{cw | badW cu cw}
        ≤ ∑ _cu : BitString (P.lenU.eval N), 2 ^ P.lenW.eval N := sum_le_sum fun cu _ => h cu
      _ = 2 ^ P.lenU.eval N * 2 ^ P.lenW.eval N := by
          simp [Fintype.card_fin, Fintype.card_bool]
  calc c * ((∑ cu, #{cw | badW cu cw}) *
          (2 ^ P.lenR.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N))
      = (c * ∑ cu, #{cw | badW cu cw}) *
          (2 ^ P.lenR.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by ring
    _ ≤ (2 ^ P.lenU.eval N * 2 ^ P.lenW.eval N) *
          (2 ^ P.lenR.eval N * 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) :=
        Nat.mul_le_mul_right _ hsum
    _ = _ := by ring

private theorem coinTuple_lift_u_r (P : CollapseParams) (N c M : ℕ)
    (f : BitString (P.lenU.eval N) → BitString (P.lenR.eval N) → ℕ)
    (hf : ∀ cu cr, c * f cu cr ≤ M) :
    c * (∑ cu : BitString (P.lenU.eval N), ∑ cr : BitString (P.lenR.eval N), f cu cr) ≤
      2 ^ P.lenU.eval N * (2 ^ P.lenR.eval N * M) := by
  have hcu : ∀ cu, c * ∑ cr : BitString (P.lenR.eval N), f cu cr ≤ 2 ^ P.lenR.eval N * M := by
    intro cu
    rw [mul_sum]
    calc ∑ cr : BitString (P.lenR.eval N), c * f cu cr
        ≤ ∑ _cr : BitString (P.lenR.eval N), M := sum_le_sum fun cr _ => hf cu cr
      _ = 2 ^ P.lenR.eval N * M := by simp [Fintype.card_fin, Fintype.card_bool]
  rw [mul_sum]
  calc ∑ cu : BitString (P.lenU.eval N), c * ∑ cr, f cu cr
      ≤ ∑ _cu : BitString (P.lenU.eval N), 2 ^ P.lenR.eval N * M :=
        sum_le_sum fun cu _ => hcu cu
    _ = 2 ^ P.lenU.eval N * (2 ^ P.lenR.eval N * M) := by
        simp [Fintype.card_fin, Fintype.card_bool]

theorem card_coinTuple_of_slb (P : CollapseParams) (N c : ℕ)
    (bad : CoinTuple P N → Prop) [DecidablePred bad]
    (badS : BitString (P.lenU.eval N) → BitString (P.lenR.eval N) → BitString (P.lenW.eval N) →
      BitString (P.lenSLB.eval N) → Prop)
    [∀ cu cr cw, DecidablePred (badS cu cr cw)]
    (hiff : ∀ t : CoinTuple P N, bad t ↔ badS t.1 t.2.1 t.2.2.1 t.2.2.2.1)
    (h : ∀ cu cr cw,
      c * #{cslb : BitString (P.lenSLB.eval N) | badS cu cr cw cslb} ≤ 2 ^ P.lenSLB.eval N) :
    c * #{t : CoinTuple P N | bad t} ≤ 2 ^ P.protoRho.eval N := by
  have heq : #{t : CoinTuple P N | bad t} =
      #{t : CoinTuple P N | badS t.1 t.2.1 t.2.2.1 t.2.2.2.1} :=
    congrArg Finset.card (filter_congr fun t _ => hiff t)
  rw [heq, card_filter, card_coinTuple_mul]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ cu cr cw,
      c * (∑ cslb : BitString (P.lenSLB.eval N), ∑ chash : BitString (P.lenHash.eval N),
        if badS cu cr cw cslb then 1 else 0) ≤
      2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N := by
    intro cu cr cw
    have hs : (∑ cslb : BitString (P.lenSLB.eval N), ∑ chash : BitString (P.lenHash.eval N),
        if badS cu cr cw cslb then 1 else 0) =
        #{cslb | badS cu cr cw cslb} * 2 ^ P.lenHash.eval N := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        smul_eq_mul]
      have hc : ∀ cslb, 2 ^ P.lenHash.eval N * (if badS cu cr cw cslb then 1 else 0) =
          (if badS cu cr cw cslb then 1 else 0) * 2 ^ P.lenHash.eval N := fun _ => mul_comm _ _
      simp_rw [hc, ← sum_mul, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hs, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (h cu cr cw)
  have hcr : ∀ cu cr, c * (∑ cw : BitString (P.lenW.eval N),
      ∑ cslb : BitString (P.lenSLB.eval N), ∑ chash : BitString (P.lenHash.eval N),
        if badS cu cr cw cslb then 1 else 0) ≤
      2 ^ P.lenW.eval N * (2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by
    intro cu cr
    rw [mul_sum]
    calc ∑ cw : BitString (P.lenW.eval N), c * _
        ≤ ∑ _cw : BitString (P.lenW.eval N), 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N :=
          sum_le_sum fun cw _ => hinner cu cr cw
      _ = 2 ^ P.lenW.eval N * (2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by
          simp [Fintype.card_fin, Fintype.card_bool]
  exact (coinTuple_lift_u_r P N c _ _ hcr).trans (le_of_eq (by ring))

theorem card_coinTuple_of_hash (P : CollapseParams) (N c : ℕ)
    (bad : CoinTuple P N → Prop) [DecidablePred bad]
    (badH : BitString (P.lenU.eval N) → BitString (P.lenR.eval N) → BitString (P.lenW.eval N) →
      BitString (P.lenSLB.eval N) → BitString (P.lenHash.eval N) → Prop)
    [∀ cu cr cw cslb, DecidablePred (badH cu cr cw cslb)]
    (hiff : ∀ t : CoinTuple P N, bad t ↔ badH t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (h : ∀ cu cr cw cslb,
      c * #{chash : BitString (P.lenHash.eval N) | badH cu cr cw cslb chash} ≤
        2 ^ P.lenHash.eval N) :
    c * #{t : CoinTuple P N | bad t} ≤ 2 ^ P.protoRho.eval N := by
  have heq : #{t : CoinTuple P N | bad t} =
      #{t : CoinTuple P N | badH t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2} :=
    congrArg Finset.card (filter_congr fun t _ => hiff t)
  rw [heq, card_filter, card_coinTuple_mul]
  simp only [Fintype.sum_prod_type]
  have hcw : ∀ cu cr cw, c * (∑ cslb : BitString (P.lenSLB.eval N),
      ∑ chash : BitString (P.lenHash.eval N), if badH cu cr cw cslb chash then 1 else 0) ≤
      2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N := by
    intro cu cr cw
    rw [mul_sum]
    calc ∑ cslb : BitString (P.lenSLB.eval N), c * _
        ≤ ∑ _cslb : BitString (P.lenSLB.eval N), 2 ^ P.lenHash.eval N := by
          refine sum_le_sum fun cslb _ => ?_
          have hs : (∑ chash : BitString (P.lenHash.eval N),
              if badH cu cr cw cslb chash then 1 else 0) =
              #{chash | badH cu cr cw cslb chash} := by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          rw [hs]; exact h cu cr cw cslb
      _ = 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N := by
          simp [Fintype.card_fin, Fintype.card_bool]
  have hcr : ∀ cu cr, c * (∑ cw : BitString (P.lenW.eval N),
      ∑ cslb : BitString (P.lenSLB.eval N), ∑ chash : BitString (P.lenHash.eval N),
        if badH cu cr cw cslb chash then 1 else 0) ≤
      2 ^ P.lenW.eval N * (2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N) := by
    intro cu cr
    rw [mul_sum]
    calc ∑ cw : BitString (P.lenW.eval N), c * _
        ≤ ∑ _cw : BitString (P.lenW.eval N), 2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N :=
          sum_le_sum fun cw _ => hcw cu cr cw
      _ = _ := by simp [Fintype.card_fin, Fintype.card_bool]
  exact (coinTuple_lift_u_r P N c _ _ hcr).trans (le_of_eq (by ring))

theorem card_coinTuple_of_w_all (P : CollapseParams) (N c : ℕ)
    (bad : CoinTuple P N → Prop) [DecidablePred bad]
    (badW : BitString (P.lenU.eval N) → BitString (P.lenR.eval N) → BitString (P.lenW.eval N) →
      BitString (P.lenSLB.eval N) → BitString (P.lenHash.eval N) → Prop)
    [∀ cu cr cslb chash, DecidablePred fun cw => badW cu cr cw cslb chash]
    (hiff : ∀ t : CoinTuple P N, bad t ↔ badW t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (h : ∀ cu cr cslb chash,
      c * #{cw : BitString (P.lenW.eval N) | badW cu cr cw cslb chash} ≤ 2 ^ P.lenW.eval N) :
    c * #{t : CoinTuple P N | bad t} ≤ 2 ^ P.protoRho.eval N := by
  classical
  have heq : #{t : CoinTuple P N | bad t} =
      #{t : CoinTuple P N | badW t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2} :=
    congrArg Finset.card (filter_congr fun t _ => hiff t)
  rw [heq, card_filter, card_coinTuple_mul]
  simp only [Fintype.sum_prod_type]
  have hswap : ∀ cu cr, (∑ cw : BitString (P.lenW.eval N), ∑ cslb : BitString (P.lenSLB.eval N),
      ∑ chash : BitString (P.lenHash.eval N), if badW cu cr cw cslb chash then 1 else 0) =
      ∑ cslb : BitString (P.lenSLB.eval N), ∑ chash : BitString (P.lenHash.eval N),
        #{cw : BitString (P.lenW.eval N) | badW cu cr cw cslb chash} := by
    intro cu cr
    rw [Finset.sum_comm]
    refine sum_congr rfl fun cslb _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun chash _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  simp_rw [hswap]
  have hcslb : ∀ cu cr cslb, c * (∑ chash : BitString (P.lenHash.eval N),
      #{cw : BitString (P.lenW.eval N) | badW cu cr cw cslb chash}) ≤
      2 ^ P.lenHash.eval N * 2 ^ P.lenW.eval N := by
    intro cu cr cslb
    rw [mul_sum]
    calc ∑ chash : BitString (P.lenHash.eval N), c * _
        ≤ ∑ _chash : BitString (P.lenHash.eval N), 2 ^ P.lenW.eval N :=
          sum_le_sum fun chash _ => h cu cr cslb chash
      _ = _ := by simp [Fintype.card_fin, Fintype.card_bool]
  have hcr : ∀ cu cr, c * (∑ cslb : BitString (P.lenSLB.eval N),
      ∑ chash : BitString (P.lenHash.eval N),
        #{cw : BitString (P.lenW.eval N) | badW cu cr cw cslb chash}) ≤
      2 ^ P.lenSLB.eval N * (2 ^ P.lenHash.eval N * 2 ^ P.lenW.eval N) := by
    intro cu cr
    rw [mul_sum]
    calc ∑ cslb : BitString (P.lenSLB.eval N), c * _
        ≤ ∑ _cslb : BitString (P.lenSLB.eval N), 2 ^ P.lenHash.eval N * 2 ^ P.lenW.eval N :=
          sum_le_sum fun cslb _ => hcslb cu cr cslb
      _ = _ := by simp [Fintype.card_fin, Fintype.card_bool]
  exact (coinTuple_lift_u_r P N c _ _ hcr).trans (le_of_eq (by ring))

end MarginalCounting

/-! ### Message-Length and Fixed-Width Decoding Helpers -/

section Helpers

variable (R₀ : NonadaptiveOraclePPT (List Bool) Bool encBits encBool)
variable (q₀ : Polynomial ℕ)

theorem length_protoMsg_zero (x c : List Bool)
    (hc : c.length = (paramsOf R₀ q₀).protoRho.eval x.length) :
    (protoMsg R₀ q₀ (x, c, 0, [])).length = (paramsOf R₀ q₀).msg1Len.eval x.length := by
  have hrho := protoRho_eval (paramsOf R₀ q₀) x.length
  have hU : (coinU R₀ q₀ x.length c).length = (paramsOf R₀ q₀).lenU.eval x.length := by
    simp only [coinU_eq, List.length_take]; omega
  have hR : (coinR R₀ q₀ x.length c).length = (paramsOf R₀ q₀).lenR.eval x.length := by
    simp only [coinR_eq, List.length_take, List.length_drop]; omega
  have hZ : (((List.range ((paramsOf R₀ q₀).TPoly.eval x.length)).map fun t =>
      encodeOptBits (q₀.eval x.length)
        (emit R₀ q₀ x (secretWt R₀ q₀ x.length (coinW R₀ q₀ x.length c) t))).flatten).length =
      (paramsOf R₀ q₀).TPoly.eval x.length * (paramsOf R₀ q₀).zSlotPoly.eval x.length := by
    rw [List.length_flatten, List.map_map]
    have hconst : (List.range ((paramsOf R₀ q₀).TPoly.eval x.length)).map
        (List.length ∘ fun t =>
          encodeOptBits (q₀.eval x.length)
            (emit R₀ q₀ x (secretWt R₀ q₀ x.length (coinW R₀ q₀ x.length c) t))) =
        List.replicate ((paramsOf R₀ q₀).TPoly.eval x.length)
          ((paramsOf R₀ q₀).zSlotPoly.eval x.length) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate,
        length_encodeOptBits, CollapseParams.zSlotPoly_eq, paramsOf_eq, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    rw [hconst, List.sum_replicate, smul_eq_mul]
  change (coinU R₀ q₀ x.length c ++ coinR R₀ q₀ x.length c ++
    ((List.range ((paramsOf R₀ q₀).TPoly.eval x.length)).map fun t =>
      encodeOptBits (q₀.eval x.length)
        (emit R₀ q₀ x (secretWt R₀ q₀ x.length (coinW R₀ q₀ x.length c) t))).flatten).length =
    (paramsOf R₀ q₀).msg1Len.eval x.length
  simp only [List.length_append, hU, hR, hZ, CollapseParams.msg1Len_eq, Polynomial.eval_add,
    Polynomial.eval_mul]

theorem length_protoMsg_two (x c p : List Bool)
    (hc : c.length = (paramsOf R₀ q₀).protoRho.eval x.length) :
    (protoMsg R₀ q₀ (x, c, 2, p)).length = (paramsOf R₀ q₀).msg3Len.eval x.length := by
  have hrho := protoRho_eval (paramsOf R₀ q₀) x.length
  have hS : (coinSLB R₀ q₀ x.length c).length = (paramsOf R₀ q₀).lenSLB.eval x.length := by
    simp only [coinSLB_eq, List.length_take, List.length_drop]; omega
  have hH : (coinHash R₀ q₀ x.length c).length = (paramsOf R₀ q₀).lenHash.eval x.length := by
    simp only [coinHash_eq, List.length_take, List.length_drop]; omega
  change (coinSLB R₀ q₀ x.length c ++ coinHash R₀ q₀ x.length c ++
    listRow ((paramsOf R₀ q₀).MubPoly.eval x.length) 0 _).length =
    (paramsOf R₀ q₀).msg3Len.eval x.length
  simp only [List.length_append, hS, hH, length_listRow, CollapseParams.msg3Len_eq,
    Polynomial.eval_add]

theorem listRow_flatten_fixed (w : ℕ) (ls : List (List Bool))
    (hlen : ∀ l ∈ ls, l.length = w) {i : ℕ} (hi : i < ls.length) :
    listRow w i ls.flatten = ls[i] := by
  have htake_drop : ∀ k (xs : List (List Bool)), (∀ l ∈ xs, l.length = w) →
      (xs.take k).flatten.length = min k xs.length * w := by
    intro k xs
    induction xs generalizing k with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hxs
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.length_cons,
          Nat.succ_min_succ, Nat.succ_mul]
        rw [hxs a (List.mem_cons_self ..), ih k' (fun l hl => hxs l (List.mem_cons_of_mem _ hl))]
        omega
  have hsplit : ls = ls.take i ++ ls[i] :: ls.drop (i + 1) := by
    have := List.take_append_drop i ls
    rw [List.drop_eq_getElem_cons hi] at this
    exact this.symm
  have hpref_len : (ls.take i).flatten.length = i * w := by
    rw [htake_drop i ls hlen, Nat.min_eq_left hi.le]
  have hitem_len : ls[i].length = w := hlen ls[i] (List.getElem_mem hi)
  have hflat : ls.flatten = (ls.take i).flatten ++ (ls[i] ++ (ls.drop (i + 1)).flatten) := by
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_cons]
  rw [listRow_eq_ofFn w ⟨i, Nat.lt_succ_self i⟩ ls.flatten]
  refine List.ext_getElem (by simp [hitem_len]) fun idx h1 h2 => ?_
  have hidx_w : idx < w := by omega
  simp only [List.getElem_ofFn, BitString.block, BitString.ofList, List.getD_eq_getElem?_getD]
  have hval : (finProdFinEquiv (⟨i, Nat.lt_succ_self i⟩, ⟨idx, hidx_w⟩)).val = i * w + idx := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    ring
  rw [hval, hflat, List.getElem?_append_right (by omega), hpref_len, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
  rfl

theorem emit_length_le
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length)
    (x w y : List Bool) (he : emit R₀ q₀ x w = some y) : y.length ≤ q₀.eval x.length := by
  rw [emit_eq] at he
  dsimp only at he
  split_ifs at he with hj
  · rw [queryAt_eq] at he
    dsimp only at he
    split_ifs at he with hq0 ht
    · obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he
      have hmem : y ∈ R₀.queryGen (x, listRow (R₀.coinPoly.eval x.length)
          (BitString.boundedBinaryValue ((paramsOf R₀ q₀).qNumPoly.eval x.length)
            ((w.drop ((paramsOf R₀ q₀).cRPoly.eval x.length)).take
              ((paramsOf R₀ q₀).bq x.length)) / q₀.eval x.length)
          (w.take ((paramsOf R₀ q₀).cRPoly.eval x.length))) := by
        rw [← hget]; exact List.getElem_mem hlt
      simpa [encBits] using (hqBound x _ (length_listRow ..)).2 y hmem

/-- Left-inverse decoder for `encodeOptBits` on strings of length `≤ qN`. -/
@[expose] noncomputable def decodeOptBits (qN : ℕ) (bits : List Bool) : Option (List Bool) := by
  classical
  exact if h : ∃ o : Option (List Bool),
      (∀ y, o = some y → y.length ≤ qN) ∧ encodeOptBits qN o = bits then
    Classical.choose h
  else none

theorem decodeOptBits_encodeOptBits (qN : ℕ) (o : Option (List Bool))
    (ho : ∀ y, o = some y → y.length ≤ qN) :
    decodeOptBits qN (encodeOptBits qN o) = o := by
  classical
  have hex : ∃ o' : Option (List Bool),
      (∀ y, o' = some y → y.length ≤ qN) ∧ encodeOptBits qN o' = encodeOptBits qN o :=
    ⟨o, ho, rfl⟩
  simp only [decodeOptBits, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  exact encodeOptBits_injective qN hspec.1 ho hspec.2

theorem protoDec_extract (x : List Bool)
    (c : BitString ((paramsOf R₀ q₀).protoRho.eval x.length))
    (P_prov : ℕ → List Bool → List Bool) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let m₁ := protoMsg R₀ q₀ (x, List.ofFn c, 0, [])
    let m₂ := List.ofFn (BitString.ofList (P.msg2Len.eval N) (P_prov 1 m₁))
    let m₃ := protoMsg R₀ q₀ (x, List.ofFn c, 2, m₁ ++ m₂)
    let m₄ := List.ofFn (BitString.ofList (P.msg4Len.eval N) (P_prov 3 (m₁ ++ m₂ ++ m₃)))
    let tr := IPGame.run (fun j p => protoMsg R₀ q₀ (x, List.ofFn c, j, p)) P_prov
      (IPGame.evalShape P.protoShape N) 0 []
    tr = m₁ ++ m₂ ++ m₃ ++ m₄ ∧
    (tr.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N) = m₂ ∧
    (tr.drop (P.msg1Len.eval N + P.msg2Len.eval N + P.msg3Len.eval N)).take (P.msg4Len.eval N) =
      m₄ := by
  dsimp only
  have hcLen : (List.ofFn c).length = (paramsOf R₀ q₀).protoRho.eval x.length := by simp
  have hm1Len : (protoMsg R₀ q₀ (x, List.ofFn c, 0, [])).length =
      (paramsOf R₀ q₀).msg1Len.eval x.length :=
    length_protoMsg_zero R₀ q₀ x (List.ofFn c) hcLen
  have hm1Eq : List.ofFn (BitString.ofList ((paramsOf R₀ q₀).msg1Len.eval x.length)
      (protoMsg R₀ q₀ (x, List.ofFn c, 0, []))) = protoMsg R₀ q₀ (x, List.ofFn c, 0, []) :=
    BitString.ofFn_ofList hm1Len
  let m₁ := protoMsg R₀ q₀ (x, List.ofFn c, 0, [])
  let m₂ := List.ofFn (BitString.ofList ((paramsOf R₀ q₀).msg2Len.eval x.length) (P_prov 1 m₁))
  have hm3Len : (protoMsg R₀ q₀ (x, List.ofFn c, 2, m₁ ++ m₂)).length =
      (paramsOf R₀ q₀).msg3Len.eval x.length :=
    length_protoMsg_two R₀ q₀ x (List.ofFn c) (m₁ ++ m₂) hcLen
  have hm3Eq : List.ofFn (BitString.ofList ((paramsOf R₀ q₀).msg3Len.eval x.length)
      (protoMsg R₀ q₀ (x, List.ofFn c, 2, m₁ ++ m₂))) =
      protoMsg R₀ q₀ (x, List.ofFn c, 2, m₁ ++ m₂) :=
    BitString.ofFn_ofList hm3Len
  let m₃ := protoMsg R₀ q₀ (x, List.ofFn c, 2, m₁ ++ m₂)
  let m₄ := List.ofFn (BitString.ofList ((paramsOf R₀ q₀).msg4Len.eval x.length)
    (P_prov 3 (m₁ ++ m₂ ++ m₃)))
  have hrun : IPGame.run (fun j p => protoMsg R₀ q₀ (x, List.ofFn c, j, p)) P_prov
      (IPGame.evalShape (paramsOf R₀ q₀).protoShape x.length) 0 [] = m₁ ++ m₂ ++ m₃ ++ m₄ := by
    have hbase := protoRun_eq R₀ q₀ x (List.ofFn c) P_prov
    dsimp only at hbase
    rw [hm1Eq] at hbase
    change IPGame.run (fun j p => protoMsg R₀ q₀ (x, List.ofFn c, j, p)) P_prov
      (IPGame.evalShape (paramsOf R₀ q₀).protoShape x.length) 0 [] =
      m₁ ++ m₂ ++ List.ofFn (BitString.ofList ((paramsOf R₀ q₀).msg3Len.eval x.length) m₃) ++
      List.ofFn (BitString.ofList ((paramsOf R₀ q₀).msg4Len.eval x.length)
        (P_prov 3 (m₁ ++ m₂ ++
          List.ofFn (BitString.ofList ((paramsOf R₀ q₀).msg3Len.eval x.length) m₃)))) at hbase
    rwa [hm3Eq] at hbase
  have hm2Len : m₂.length = (paramsOf R₀ q₀).msg2Len.eval x.length := by simp [m₂]
  have hm4Len : m₄.length = (paramsOf R₀ q₀).msg4Len.eval x.length := by simp [m₄]
  have hm123Len : (m₁ ++ m₂ ++ m₃).length =
      (paramsOf R₀ q₀).msg1Len.eval x.length + (paramsOf R₀ q₀).msg2Len.eval x.length +
        (paramsOf R₀ q₀).msg3Len.eval x.length := by
    simp only [List.length_append, m₁, m₃, hm1Len, hm2Len, hm3Len]
  refine ⟨hrun, ?_, ?_⟩
  · rw [hrun, List.append_assoc, List.append_assoc, List.drop_left' hm1Len, List.take_left' hm2Len]
  · rw [hrun, List.drop_left' hm123Len, List.take_of_length_le hm4Len.le]

theorem countP_range_mul_eq_card_prod (S qNum : ℕ) (f : ℕ → Bool) :
    ((List.range (S * qNum)).countP fun idx => f idx) =
      #{p : Fin S × Fin qNum | f (p.1.val * qNum + p.2.val) = true} := by
  rcases Nat.eq_zero_or_pos qNum with rfl | hq
  · simp
  · rw [← ofFn_fin_val_eq_range (S * qNum), List.countP_ofFn]
    refine Finset.card_nbij (fun idx : Fin (S * qNum) =>
      (⟨idx.val / qNum, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩,
       ⟨idx.val % qNum, Nat.mod_lt _ hq⟩)) ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hidx ⊢
      have hdm := Nat.div_add_mod idx.val qNum
      have : idx.val / qNum * qNum + idx.val % qNum = idx.val := by linarith
      rwa [this]
    · intro a _ b _ hab
      have h1 : a.val / qNum = b.val / qNum :=
        congrArg (fun p : Fin S × Fin qNum => p.1.val) hab
      have h2 : a.val % qNum = b.val % qNum :=
        congrArg (fun p : Fin S × Fin qNum => p.2.val) hab
      ext
      have ha := Nat.div_add_mod a.val qNum
      have hb := Nat.div_add_mod b.val qNum
      rw [← ha, ← hb, h1, h2]
    · intro ⟨s, j⟩ hsj
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hsj
      have hlt : s.val * qNum + j.val < S * qNum := by
        have : (s.val + 1) * qNum ≤ S * qNum := Nat.mul_le_mul_right _ s.isLt
        nlinarith [j.isLt]
      refine ⟨⟨s.val * qNum + j.val, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]; exact hsj
      · ext
        · dsimp; rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        · dsimp; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

theorem card_filter_or7_le {α : Type*} [Fintype α]
    (p1 p2 p3 p4 p5 p6 p7 : α → Prop)
    [DecidablePred p1] [DecidablePred p2] [DecidablePred p3] [DecidablePred p4]
    [DecidablePred p5] [DecidablePred p6] [DecidablePred p7]
    [DecidablePred fun a => p1 a ∨ p2 a ∨ p3 a ∨ p4 a ∨ p5 a ∨ p6 a ∨ p7 a] :
    #{a : α | p1 a ∨ p2 a ∨ p3 a ∨ p4 a ∨ p5 a ∨ p6 a ∨ p7 a} ≤
      #{a : α | p1 a} + #{a : α | p2 a} + #{a : α | p3 a} + #{a : α | p4 a} +
      #{a : α | p5 a} + #{a : α | p6 a} + #{a : α | p7 a} := by
  classical
  let s1 := univ.filter p1
  let s2 := univ.filter p2
  let s3 := univ.filter p3
  let s4 := univ.filter p4
  let s5 := univ.filter p5
  let s6 := univ.filter p6
  let s7 := univ.filter p7
  have hsub : (univ.filter fun a : α => p1 a ∨ p2 a ∨ p3 a ∨ p4 a ∨ p5 a ∨ p6 a ∨ p7 a) ⊆
      s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 := by
    intro a ha; simp only [s1, s2, s3, s4, s5, s6, s7, mem_filter, mem_univ, true_and,
      mem_union] at ha ⊢; tauto
  calc #{a : α | p1 a ∨ p2 a ∨ p3 a ∨ p4 a ∨ p5 a ∨ p6 a ∨ p7 a}
      ≤ #(s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7) := card_le_card hsub
    _ ≤ #(s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6) + #s7 := card_union_le _ _
    _ ≤ #(s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5) + #s6 + #s7 := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ #(s1 ∪ s2 ∪ s3 ∪ s4) + #s5 + #s6 + #s7 :=
        Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
    _ ≤ #(s1 ∪ s2 ∪ s3) + #s4 + #s5 + #s6 + #s7 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (card_union_le _ _) _) _) _
    _ ≤ #(s1 ∪ s2) + #s3 + #s4 + #s5 + #s6 + #s7 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_right (card_union_le _ _) _) _) _) _
    _ ≤ #s1 + #s2 + #s3 + #s4 + #s5 + #s6 + #s7 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _) _

theorem secretW_eq_ofFn_ofList (N : ℕ) (cw : BitString ((paramsOf R₀ q₀).lenW.eval N)) :
    secretW R₀ q₀ N (List.ofFn cw) =
      List.ofFn (BitString.ofList ((paramsOf R₀ q₀).TPoly.eval N * (paramsOf R₀ q₀).D N)
        (List.ofFn cw)) := by
  have hle : (paramsOf R₀ q₀).TPoly.eval N * (paramsOf R₀ q₀).D N ≤
      (paramsOf R₀ q₀).lenW.eval N := by
    simp only [CollapseParams.lenW_eq, Polynomial.eval_mul]
    exact Nat.mul_le_mul_left _ ((paramsOf R₀ q₀).D_le_DPoly N)
  refine List.ext_getElem (by simp [secretW_eq]; omega) fun i h1 h2 => ?_
  have hi : i < (paramsOf R₀ q₀).TPoly.eval N * (paramsOf R₀ q₀).D N := by simpa using h2
  have hcw : i < (List.ofFn cw).length := by simp; omega
  simp only [secretW_eq, List.getElem_take, List.getElem_ofFn, BitString.ofList,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hcw, Option.getD_some, List.getElem_ofFn]

end Helpers

end Papers.lipics_itcs_2021_29
