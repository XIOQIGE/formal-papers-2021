module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Mukherjee, "A Grover search-based
   algorithm for the list coloring problem", arXiv:2108.09061, https://arxiv.org/abs/2108.09061,
   DOI: https://doi.org/10.1109/TQE.2022.3151137. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2108_09061.MultiControl

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Color Encoding, `oracleReduction`, Algorithm 1, and Theorem 3

This module formalizes Section 3.3 of Sayan Mukherjee's *"A Grover search-based algorithm for the
list coloring problem"* (`arXiv:2108.09061`): big-endian binary encoding of color lists,
Function 1 (`func:oracleReduction`), Algorithm 1 (`algo:oracle-uv`), Equation (3.2)
(`eq:oracleReq`), and Theorem 3 (`main.tex:279-301`).

## Main definitions

* `Papers.arxiv_2108_09061.natToBits`, `bitsToNat`, `posColorToBits`, `bitsToPosColor`,
  `concatBits`: big-endian binary encodings of natural-number and positive-integer colors.
* `Papers.arxiv_2108_09061.varSet`, `oracleLinExpr`, `SolvesOracleSystem`, `activePatterns`,
  `patternSetCost`, `patternListCost`: the `𝔽₂` linear system `ℒ_k` and controlled-NOT cost model
  of `oracleReduction`.
* `Papers.arxiv_2108_09061.minFeasibleArityPos`, `oracleReductionPatterns`,
  `fullOracleReductionPatterns`, `edgeOracleCircuit`: faithful formalizations of Function 1,
  its full-system global-optimization repair, and Algorithm 1.
* `Papers.arxiv_2108_09061.SatisfiesOracleReq`: literal statement of Equation (3.2)
  (`eq:oracleReq`).

## Main results

* `bitsToNat_natToBits`, `bitsToPosColor_posColorToBits`: round-trip correctness of binary color
  encodings.
* `exists_solvesOracleSystem_full`: the `𝔽₂` system `ℒ_ℓ` is always solvable for `1 ≤ ℓ` (and
  trivially solvable at `k = 0` when `X = ∅`).
* `thm_algo_oracle_uv_correct` and `eval_edgeOracleCircuit_ket`: **Theorem 3, Part 1** — Algorithm 1
  produces a `(j_u + j_v + 1)`-qubit circuit satisfying Equation (3.2) (`eq:oracleReq`) and
  computing `|a⟩|b⟩|c⟩ ↦ |a⟩|b⟩|c ⊕ [color(a) ≠ color(b)]⟩`.
* `thm_oracleReduction_not_globally_optimal`: **Case-1 counterexample to Theorem 3, Part 2** — for
  `L_u = {1, 3}` (`j_u = 2`) and `L_v = {1, 2, 5}` (`j_v = 3`), `oracleReduction` terminates at
  `k = 2` with minimum cost `5`, whereas a valid controlled-NOT circuit using a `1`-controlled and
  a `3`-controlled NOT gate satisfies Equation (3.2) with cost `4 < 5`.
* `oracleReduction_optimal_within_min_arity`: **Sharp Repair 2a** — `oracleReduction` achieves the
  exact minimum cost among all valid controlled-NOT circuits whose gates have arity at most `k*`.
* `fullOracleReduction_globally_optimal`: **Sharp Repair 2b** — minimizing cost over the full
  `𝔽₂` linear system `ℒ_{j_u + j_v}` achieves the global minimum cost among all valid circuits
  made of `k`-controlled NOT operations (`k ≥ 1`) onto the phase-flip qubit.
-/

public section

namespace Papers.arxiv_2108_09061

open Cslib.Quantum Finset

private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Big-endian binary encodings of colors -/

/-- Big-endian `j`-bit binary encoding of a natural number `c`: bit `i` represents
`2^(j - 1 - i)`. -/
def natToBits (j c : ℕ) : Fin j → Bool :=
  fun i => Nat.testBit c (j - 1 - i.val)

/-- Decoding a big-endian `j`-bit string to a natural number `< 2^j`. -/
def bitsToNat {j : ℕ} (b : Fin j → Bool) : ℕ :=
  ∑ i : Fin j, if b i then 2 ^ (j - 1 - i.val) else 0

private theorem sum_pow_two_rev (m : ℕ) : (∑ i : Fin m, 2 ^ (m - 1 - i.val)) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hpref : (∑ i : Fin m, 2 ^ (m + 1 - 1 - i.castSucc.val)) =
        2 * ∑ i : Fin m, 2 ^ (m - 1 - i.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : m + 1 - 1 - i.castSucc.val = (m - 1 - i.val) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      rw [hsub, pow_succ']
    have hlast : 2 ^ (m + 1 - 1 - (Fin.last m).val) = 1 := by
      simp
    rw [hpref, hlast, ih, pow_succ']
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

theorem bitsToNat_lt {j : ℕ} (b : Fin j → Bool) : bitsToNat b < 2 ^ j := by
  have hle : bitsToNat b ≤ ∑ i : Fin j, 2 ^ (j - 1 - i.val) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  rw [sum_pow_two_rev] at hle
  have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  omega

theorem bitsToNat_natToBits {j c : ℕ} (hc : c < 2 ^ j) : bitsToNat (natToBits j c) = c := by
  induction j generalizing c with
  | zero =>
    simp only [pow_zero] at hc
    simp [bitsToNat, show c = 0 by omega]
  | succ m ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    have hlast :
        (if natToBits (m + 1) c (Fin.last m) then 2 ^ (m + 1 - 1 - (Fin.last m).val) else 0) =
          c % 2 := by
      simp only [natToBits, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]
    have hdiv : c / 2 < 2 ^ m := by
      rw [pow_succ'] at hc
      omega
    have hpref :
        (∑ i : Fin m,
            if natToBits (m + 1) c i.castSucc then 2 ^ (m + 1 - 1 - i.castSucc.val) else 0) =
          2 * bitsToNat (natToBits m (c / 2)) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : m + 1 - 1 - i.castSucc.val = (m - 1 - i.val) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      have hbit : natToBits (m + 1) c i.castSucc = natToBits m (c / 2) i := by
        simp only [natToBits, hsub, Nat.testBit_succ]
      rw [hbit, hsub, pow_succ']
      split_ifs <;> ring
    rw [hpref, hlast, ih hdiv]
    omega

theorem natToBits_bitsToNat {j : ℕ} (b : Fin j → Bool) : natToBits j (bitsToNat b) = b := by
  induction j with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    have hsplit : bitsToNat b =
        2 * bitsToNat (fun i : Fin m => b i.castSucc) + if b (Fin.last m) then 1 else 0 := by
      rw [bitsToNat, Fin.sum_univ_castSucc, bitsToNat, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : m + 1 - 1 - i.val = (m - 1 - i.val) + 1 := by omega
        rw [Fin.val_castSucc, hsub, pow_succ']
        split_ifs <;> ring
      · simp
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [natToBits, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero,
        hsplit]
      cases b (Fin.last m) <;> simp [Nat.add_mod]
    · have hsub : m + 1 - 1 - k.castSucc.val = (m - 1 - k.val) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      have hdiv : bitsToNat b / 2 = bitsToNat (fun r : Fin m => b r.castSucc) := by
        rw [hsplit]
        cases b (Fin.last m)
        · simp
        · simp only [↓reduceIte]
          omega
      have hih := congrFun (ih (fun r : Fin m => b r.castSucc)) k
      rw [natToBits, hsub, Nat.testBit_succ, hdiv]
      exact hih

theorem natToBits_injOn {j a b : ℕ} (ha : a < 2 ^ j) (hb : b < 2 ^ j)
    (h : natToBits j a = natToBits j b) : a = b := by
  have := congrArg bitsToNat h
  rwa [bitsToNat_natToBits ha, bitsToNat_natToBits hb] at this

/-- Shifted big-endian encoding of a positive integer color `c ∈ {1, …, 2^j}` as `c - 1`. -/
def posColorToBits (j c : ℕ) : Fin j → Bool :=
  natToBits j (c - 1)

/-- Decoding a `j`-bit string to a positive integer color in `{1, …, 2^j}`. -/
def bitsToPosColor {j : ℕ} (b : Fin j → Bool) : ℕ :=
  bitsToNat b + 1

theorem bitsToPosColor_posColorToBits {j c : ℕ} (hc0 : 0 < c) (hc : c ≤ 2 ^ j) :
    bitsToPosColor (posColorToBits j c) = c := by
  rw [bitsToPosColor, posColorToBits, bitsToNat_natToBits (by omega)]
  omega

theorem posColorToBits_bitsToPosColor {j : ℕ} (b : Fin j → Bool) :
    posColorToBits j (bitsToPosColor b) = b := by
  simp [posColorToBits, bitsToPosColor, natToBits_bitsToNat]

theorem posColorToBits_injOn {j a b : ℕ} (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : a ≤ 2 ^ j) (hb : b ≤ 2 ^ j) (h : posColorToBits j a = posColorToBits j b) : a = b := by
  have := congrArg bitsToPosColor h
  rwa [bitsToPosColor_posColorToBits ha0 ha, bitsToPosColor_posColorToBits hb0 hb] at this

/-- Concatenation `ab` of a `j_u`-bit string `a` and a `j_v`-bit string `b`. -/
def concatBits {ju jv : ℕ} (a : Fin ju → Bool) (b : Fin jv → Bool) : Fin (ju + jv) → Bool :=
  Fin.addCases a b

@[simp]
theorem concatBits_castAdd {ju jv : ℕ} (a : Fin ju → Bool) (b : Fin jv → Bool) (i : Fin ju) :
    concatBits a b (Fin.castAdd jv i) = a i := by
  simp [concatBits]

@[simp]
theorem concatBits_natAdd {ju jv : ℕ} (a : Fin ju → Bool) (b : Fin jv → Bool) (j : Fin jv) :
    concatBits a b (Fin.natAdd ju j) = b j := by
  simp [concatBits]

theorem concatBits_inj {ju jv : ℕ} {a₁ a₂ : Fin ju → Bool} {b₁ b₂ : Fin jv → Bool}
    (h : concatBits a₁ b₁ = concatBits a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · funext i
    simpa using congrFun h (Fin.castAdd jv i)
  · funext j
    simpa using congrFun h (Fin.natAdd ju j)

/-! ### The `𝔽₂` linear system of `oracleReduction` (Function 1, `main.tex:241-275`) -/

/-- The variable set `W_k` of `oracleReduction`: all control patterns of arity `1 ≤ |J| ≤ k`. -/
def varSet (ℓ k : ℕ) : Finset (CtrlPattern ℓ) :=
  Finset.univ.filter fun p => 1 ≤ p.arity ∧ p.arity ≤ k

/-- The `𝔽₂` linear expression `f(W_k, t) = ∑ {x_J^s ∈ W_k : t_J = s}` (`main.tex:260`). -/
def oracleLinExpr {ℓ : ℕ} (x : CtrlPattern ℓ → ZMod 2) (k : ℕ) (t : Fin ℓ → Bool) : ZMod 2 :=
  ∑ p ∈ varSet ℓ k, if p.matchesBits t then x p else 0

/-- Whether `x : CtrlPattern ℓ → ZMod 2` solves the `𝔽₂` linear system `ℒ_k` for `(Y, X)`:
`x` is supported on `varSet ℓ k` and `f(W_k, t) = 1_X(t)` for every `t ∈ Y`. -/
def SolvesOracleSystem {ℓ : ℕ} (Y X : Finset (Fin ℓ → Bool)) (k : ℕ)
    (x : CtrlPattern ℓ → ZMod 2) : Prop :=
  (∀ p : CtrlPattern ℓ, x p ≠ 0 → p ∈ varSet ℓ k) ∧
    ∀ t ∈ Y, oracleLinExpr x k t = if t ∈ X then 1 else 0

/-- The active pattern set `W' = {(J, s) : x_J^s = 1}` (`main.tex:271`). -/
def activePatterns {ℓ : ℕ} (x : CtrlPattern ℓ → ZMod 2) : Finset (CtrlPattern ℓ) :=
  Finset.univ.filter fun p => x p = 1

/-- Total gate cost `∑_{(J, s) ∈ W'} |J|` of a set of control patterns (`main.tex:270, 280`). -/
def patternSetCost {ℓ : ℕ} (W' : Finset (CtrlPattern ℓ)) : ℕ :=
  ∑ p ∈ W', p.arity

/-- Total gate cost of a list (circuit) of multi-controlled NOT patterns. -/
def patternListCost {ℓ : ℕ} (ps : List (CtrlPattern ℓ)) : ℕ :=
  (ps.map CtrlPattern.arity).sum

theorem patternListCost_toList {ℓ : ℕ} (W' : Finset (CtrlPattern ℓ)) :
    patternListCost W'.toList = patternSetCost W' := by
  rw [patternListCost, patternSetCost, Finset.sum_eq_multiset_sum, ← Multiset.sum_coe]
  simp

/-- Helper relating `patternParity W'.toList t` to the `𝔽₂` sum `oracleLinExpr x k t`. -/
theorem patternParity_activePatterns_toList {ℓ : ℕ} {Y X : Finset (Fin ℓ → Bool)} {k : ℕ}
    {x : CtrlPattern ℓ → ZMod 2} (hx : SolvesOracleSystem Y X k x) {t : Fin ℓ → Bool}
    (ht : t ∈ Y) :
    patternParity (activePatterns x).toList t = decide (t ∈ X) := by
  rw [patternParity_eq_decide_zmod]
  have hcount :
      (((activePatterns x).toList.countP fun p => p.matchesBits t : ℕ) : ZMod 2) =
        oracleLinExpr x k t := by
    have hnodup : (activePatterns x).toList.Nodup := Finset.nodup_toList _
    have hfilter_card :
        ((activePatterns x).toList.countP fun p => p.matchesBits t) =
          ((activePatterns x).filter fun p => p.matchesBits t).card := by
      rw [List.countP_eq_length_filter]
      have hset : ((activePatterns x).filter fun p => p.matchesBits t).toList.Perm
          ((activePatterns x).toList.filter fun p => p.matchesBits t) := by
        refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
          (hnodup.filter _)).mpr fun p => ?_
        simp
      rw [← hset.length_eq, Finset.length_toList]
    rw [hfilter_card, oracleLinExpr]
    have hsub : ((activePatterns x).filter fun p => p.matchesBits t) ⊆ varSet ℓ k := by
      intro p hp
      have hp1 : x p = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      exact hx.1 p (by rw [hp1]; decide)
    have hsum_one :
        (((activePatterns x).filter fun p => p.matchesBits t).card : ZMod 2) =
          ∑ p ∈ (activePatterns x).filter (fun p => p.matchesBits t), (1 : ZMod 2) := by
      simp
    rw [hsum_one]
    symm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 := Finset.mem_filter.mp hp
      have hp2 := Finset.mem_filter.mp hp1.1
      simp [hp1.2, hp2.2]
    · intro p _ hpnot
      by_cases hm : p.matchesBits t = true
      · simp only [hm, ↓reduceIte]
        have hxne1 : x p ≠ 1 := fun h1 =>
          hpnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, hm⟩)
        rcases zmod2_eq_zero_or_one (x p) with h0 | h1
        · exact h0
        · exact absurd h1 hxne1
      · simp [hm]
  rw [hcount, hx.2 t ht]
  by_cases hX : t ∈ X <;> simp [hX]

/-- Solvability is monotone in the arity bound `k`. -/
theorem SolvesOracleSystem.mono {ℓ : ℕ} {Y X : Finset (Fin ℓ → Bool)} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {x : CtrlPattern ℓ → ZMod 2} (hx : SolvesOracleSystem Y X k₁ x) :
    SolvesOracleSystem Y X k₂ x := by
  have hsub : varSet ℓ k₁ ⊆ varSet ℓ k₂ := by
    intro p hp
    simp only [varSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    omega
  refine ⟨fun p hp => hsub (hx.1 p hp), fun t ht => ?_⟩
  rw [← hx.2 t ht, oracleLinExpr, oracleLinExpr]
  refine (Finset.sum_subset hsub fun p _ hpnot => ?_).symm
  have hx0 : x p = 0 := by
    by_contra hne
    exact hpnot (hx.1 p hne)
  simp [hx0]

/-- **Solvability of `ℒ_ℓ` at full arity `k = ℓ`** (for `1 ≤ ℓ`): selecting the full pattern
`CtrlPattern.full t` for each `t ∈ X` solves `SolvesOracleSystem Y X ℓ`. -/
theorem exists_solvesOracleSystem_full {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Y X : Finset (Fin ℓ → Bool)) :
    ∃ x : CtrlPattern ℓ → ZMod 2, SolvesOracleSystem Y X ℓ x := by
  classical
  refine ⟨fun p => if ∃ t ∈ X, p = CtrlPattern.full t then 1 else 0, ?_, ?_⟩
  · intro p hp
    have hex : ∃ t ∈ X, p = CtrlPattern.full t := by
      by_contra h
      exact hp (by simp [h])
    obtain ⟨t, _, rfl⟩ := hex
    simp [varSet, hℓ]
  · intro t _
    rw [oracleLinExpr]
    have hfull_mem : CtrlPattern.full t ∈ varSet ℓ ℓ := by simp [varSet, hℓ]
    rw [Finset.sum_eq_single (CtrlPattern.full t)]
    · have hm : (CtrlPattern.full t).matchesBits t = true :=
        (CtrlPattern.matchesBits_full_iff t t).mpr rfl
      have hex : (∃ s ∈ X, CtrlPattern.full t = CtrlPattern.full s) ↔ t ∈ X := by
        constructor
        · rintro ⟨s, hs, hEq⟩
          have hmatch : (CtrlPattern.full s).matchesBits t = true := by
            rw [← hEq]
            exact hm
          have hts : t = s := (CtrlPattern.matchesBits_full_iff s t).mp hmatch
          exact hts ▸ hs
        · intro htX
          exact ⟨t, htX, rfl⟩
      simp [hm, hex]
    · intro p _ hne
      by_cases hm : p.matchesBits t = true
      · simp only [hm, ↓reduceIte]
        have hnot : ¬∃ s ∈ X, p = CtrlPattern.full s := by
          rintro ⟨s, _, rfl⟩
          have hts : t = s := (CtrlPattern.matchesBits_full_iff s t).mp hm
          exact hne (hts ▸ rfl)
        simp [hnot]
      · simp [hm]
    · intro h
      exact absurd hfull_mem h

/-- When `X = ∅` (including `ℓ = 0`), the zero vector solves `ℒ_k` for every `k`. -/
theorem solvesOracleSystem_zero_of_empty {ℓ : ℕ} (Y : Finset (Fin ℓ → Bool)) (k : ℕ) :
    SolvesOracleSystem Y ∅ k (fun _ => 0) := by
  refine ⟨fun _ h => absurd rfl h, fun t _ => ?_⟩
  simp [oracleLinExpr]

/-- **Minimum feasible maximum arity `k*`** found by the outer loop `for k = 1 to ℓ` of
`oracleReduction` (`main.tex:252-274`). -/
noncomputable def minFeasibleArityPos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Y X : Finset (Fin ℓ → Bool)) : ℕ := by
  classical
  exact Nat.find (p := fun k => 1 ≤ k ∧ ∃ x, SolvesOracleSystem Y X k x)
    ⟨ℓ, hℓ, exists_solvesOracleSystem_full hℓ Y X⟩

theorem minFeasibleArityPos_spec {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Y X : Finset (Fin ℓ → Bool)) :
    1 ≤ minFeasibleArityPos hℓ Y X ∧
      ∃ x, SolvesOracleSystem Y X (minFeasibleArityPos hℓ Y X) x := by
  classical
  exact Nat.find_spec (p := fun k => 1 ≤ k ∧ ∃ x, SolvesOracleSystem Y X k x)
    ⟨ℓ, hℓ, exists_solvesOracleSystem_full hℓ Y X⟩

theorem minFeasibleArityPos_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Y X : Finset (Fin ℓ → Bool)) {k : ℕ}
    (hk : 1 ≤ k) (hsol : ∃ x, SolvesOracleSystem Y X k x) :
    minFeasibleArityPos hℓ Y X ≤ k := by
  classical
  exact Nat.find_min' (H := ⟨ℓ, hℓ, exists_solvesOracleSystem_full hℓ Y X⟩) ⟨hk, hsol⟩

theorem minFeasibleArityPos_le_len {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Y X : Finset (Fin ℓ → Bool)) :
    minFeasibleArityPos hℓ Y X ≤ ℓ :=
  minFeasibleArityPos_le hℓ Y X hℓ (exists_solvesOracleSystem_full hℓ Y X)

/-- Choose a minimum-cost solution to `SolvesOracleSystem Y X k` over `𝔽₂`. -/
noncomputable def minCostSolution {ℓ : ℕ} (Y X : Finset (Fin ℓ → Bool)) (k : ℕ)
    (hsol : ∃ x, SolvesOracleSystem Y X k x) : CtrlPattern ℓ → ZMod 2 := by
  classical
  let S : Finset (CtrlPattern ℓ → ZMod 2) :=
    Finset.univ.filter fun x => SolvesOracleSystem Y X k x
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := hsol
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  exact (S.exists_min_image (fun x => patternSetCost (activePatterns x)) hS).choose

theorem minCostSolution_solves {ℓ : ℕ} (Y X : Finset (Fin ℓ → Bool)) (k : ℕ)
    (hsol : ∃ x, SolvesOracleSystem Y X k x) :
    SolvesOracleSystem Y X k (minCostSolution Y X k hsol) := by
  classical
  let S : Finset (CtrlPattern ℓ → ZMod 2) :=
    Finset.univ.filter fun x => SolvesOracleSystem Y X k x
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := hsol
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hmem := (S.exists_min_image (fun x => patternSetCost (activePatterns x)) hS).choose_spec.1
  exact (Finset.mem_filter.mp hmem).2

theorem minCostSolution_le {ℓ : ℕ} (Y X : Finset (Fin ℓ → Bool)) (k : ℕ)
    (hsol : ∃ x, SolvesOracleSystem Y X k x) {x : CtrlPattern ℓ → ZMod 2}
    (hx : SolvesOracleSystem Y X k x) :
    patternSetCost (activePatterns (minCostSolution Y X k hsol)) ≤
      patternSetCost (activePatterns x) := by
  classical
  let S : Finset (CtrlPattern ℓ → ZMod 2) :=
    Finset.univ.filter fun y => SolvesOracleSystem Y X k y
  have hS : S.Nonempty := by
    obtain ⟨y, hy⟩ := hsol
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  have hmin := (S.exists_min_image (fun y => patternSetCost (activePatterns y)) hS).choose_spec.2
  exact hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

/-- **Function 1 (`func:oracleReduction`, `main.tex:241-275`)**: returns the list of active control
patterns minimizing total gate cost at the first solvable arity bound `k* = minFeasibleArityPos`.
(When `ℓ = 0`, returns `[]`.) -/
noncomputable def oracleReductionPatterns {ℓ : ℕ} (Y X : Finset (Fin ℓ → Bool)) :
    List (CtrlPattern ℓ) :=
  if hℓ : 1 ≤ ℓ then
    (activePatterns (minCostSolution Y X (minFeasibleArityPos hℓ Y X)
      (minFeasibleArityPos_spec hℓ Y X).2)).toList
  else []

/-- **Full-system global-optimization repair of `oracleReduction`** (Sharp Repair 2b): minimizes
total gate cost over the entire `𝔽₂` linear system `ℒ_ℓ` (`1 ≤ |J| ≤ ℓ`) rather than stopping at
the first solvable `k`. -/
noncomputable def fullOracleReductionPatterns {ℓ : ℕ} (Y X : Finset (Fin ℓ → Bool)) :
    List (CtrlPattern ℓ) :=
  if hℓ : 1 ≤ ℓ then
    (activePatterns (minCostSolution Y X ℓ (exists_solvesOracleSystem_full hℓ Y X))).toList
  else []

/-! ### Algorithm 1 (`algo:oracle-uv`) and Theorem 3 Part 1 (`main.tex:227-301`) -/

/-- **Algorithm 1 (`algo:oracle-uv`, `main.tex:227-239`)**: given a list of control patterns `ps`
on `j_u + j_v` control wires, builds the `(j_u + j_v + 1)`-qubit quantum circuit applying each
multi-controlled NOT gate onto the target qubit `q_{j_u + j_v + 1}`. -/
noncomputable def edgeOracleCircuit {ju jv : ℕ} (ps : List (CtrlPattern (ju + jv))) :
    Circuit (ju + jv + 1) :=
  ctrlNotCircuit (Function.Embedding.refl _) ps

/-- The exact Equation (3.2) (`eq:oracleReq`, `main.tex:222`) specification for an edge oracle `C`
on encoded color sets `encU ⊆ {0, 1}^{j_u}`, `encV ⊆ {0, 1}^{j_v}` and color-inequality predicate
`diffPred`. -/
def SatisfiesOracleReq {ju jv : ℕ} (encU : Finset (Fin ju → Bool))
    (encV : Finset (Fin jv → Bool)) (diffPred : (Fin ju → Bool) → (Fin jv → Bool) → Bool)
    (C : Circuit (ju + jv + 1)) : Prop :=
  Circuit.eval C
    ((((Real.sqrt (encU.card * encV.card))⁻¹ : ℝ) : ℂ) •
      ∑ a ∈ encU, ∑ b ∈ encV, ketMinusState (a := 0) (concatBits a b) (fun _ => false)) =
    (((Real.sqrt (encU.card * encV.card))⁻¹ : ℝ) : ℂ) •
      ∑ a ∈ encU, ∑ b ∈ encV,
        (if diffPred a b then (-1 : ℂ) else 1) •
          ketMinusState (a := 0) (concatBits a b) (fun _ => false)

/-- Computational-basis action of `edgeOracleCircuit ps`: flips the target qubit iff
`patternParity ps (concatBits a b) = true`. -/
theorem eval_edgeOracleCircuit_ket {ju jv : ℕ} (ps : List (CtrlPattern (ju + jv)))
    (a : Fin ju → Bool) (b : Fin jv → Bool) (c : Bool) :
    Circuit.eval (edgeOracleCircuit ps)
        (ket (regBits (a := 0) (concatBits a b) (fun _ => false) c)) =
      ket (regBits (a := 0) (concatBits a b) (fun _ => false)
        (Bool.xor c (patternParity ps (concatBits a b)))) := by
  rw [edgeOracleCircuit, eval_ctrlNotCircuit_ket]
  congr 1
  have hlast : (Function.Embedding.refl (Fin (ju + jv + 1))) (Fin.last (ju + jv)) =
      phaseWire (ju + jv) 0 := Fin.ext (by simp [phaseWire_val])
  have hctrl :
      (fun i : Fin (ju + jv) =>
          regBits (a := 0) (concatBits a b) (fun _ => false) c
            ((Function.Embedding.refl _) i.castSucc)) = concatBits a b := by
    funext i
    have hi : ((Function.Embedding.refl (Fin (ju + jv + 1))) i.castSucc) =
        searchEmb (ju + jv) 0 i := by
      ext
      simp [searchEmb_val]
    rw [hi, regBits_searchEmb]
  rw [hlast, hctrl, regBits_phaseWire, update_regBits_phaseWire]

/-- Phase-kickback action of `edgeOracleCircuit ps` on `|a⟩|b⟩|−⟩`. -/
theorem eval_edgeOracleCircuit_ketMinusState {ju jv : ℕ} (ps : List (CtrlPattern (ju + jv)))
    (a : Fin ju → Bool) (b : Fin jv → Bool) :
    Circuit.eval (edgeOracleCircuit ps)
        (ketMinusState (a := 0) (concatBits a b) (fun _ => false)) =
      (if patternParity ps (concatBits a b) then (-1 : ℂ) else 1) •
        ketMinusState (a := 0) (concatBits a b) (fun _ => false) := by
  have hlast : (Function.Embedding.refl (Fin (ju + jv + 1))) (Fin.last (ju + jv)) =
      phaseWire (ju + jv) 0 := Fin.ext (by simp [phaseWire_val])
  rw [edgeOracleCircuit]
  have h1 := eval_ctrlNotCircuit_ketMinusState (ℓ := ju + jv) (n := ju + jv) (a := 0)
    (Function.Embedding.refl (Fin (ju + jv + 1))) hlast ps (concatBits a b) (fun _ => false)
  rw [h1]
  have hctrl :
      (fun i : Fin (ju + jv) =>
          regBits (a := 0) (concatBits a b) (fun _ => false) false
            ((Function.Embedding.refl _) i.castSucc)) = concatBits a b := by
    funext i
    have hi : ((Function.Embedding.refl (Fin (ju + jv + 1))) i.castSucc) =
        searchEmb (ju + jv) 0 i := by
      ext
      simp [searchEmb_val]
    rw [hi, regBits_searchEmb]
  rw [hctrl]

/-- A controlled-NOT circuit `edgeOracleCircuit ps` satisfies Equation (3.2) iff
`patternParity ps (concatBits a b) = diffPred a b` for all `a ∈ encU, b ∈ encV`. -/
theorem satisfiesOracleReq_edgeOracleCircuit_iff {ju jv : ℕ}
    {encU : Finset (Fin ju → Bool)} {encV : Finset (Fin jv → Bool)}
    (hU : encU.Nonempty) (hV : encV.Nonempty)
    (diffPred : (Fin ju → Bool) → (Fin jv → Bool) → Bool)
    (ps : List (CtrlPattern (ju + jv))) :
    SatisfiesOracleReq encU encV diffPred (edgeOracleCircuit ps) ↔
      ∀ a ∈ encU, ∀ b ∈ encV, patternParity ps (concatBits a b) = diffPred a b := by
  have hpos : (0 : ℝ) < encU.card * encV.card :=
    mul_pos (Nat.cast_pos.mpr hU.card_pos) (Nat.cast_pos.mpr hV.card_pos)
  have hscale_ne : (((Real.sqrt (encU.card * encV.card))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  constructor
  · intro hreq a ha b hb
    rw [SatisfiesOracleReq, map_smul] at hreq
    have hreq' := smul_right_injective (Qubits (ju + jv + 1)) hscale_ne hreq
    simp only [map_sum, eval_edgeOracleCircuit_ketMinusState] at hreq'
    have hcoeff := congrArg (fun ψ : Qubits (ju + jv + 1) =>
      ψ.ofLp (regBits (a := 0) (concatBits a b) (fun _ => false) false)) hreq'
    have heval (f : (Fin ju → Bool) → (Fin jv → Bool) → ℂ) :
        (∑ a' ∈ encU, ∑ b' ∈ encV,
            f a' b' • ketMinusState (a := 0) (concatBits a' b') (fun _ => false)).ofLp
            (regBits (a := 0) (concatBits a b) (fun _ => false) false) =
          f a b * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ketMinusState_apply, regBits_comp_searchEmb, regBits_comp_ancillaEmb,
        regBits_phaseWire, and_true, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'
          have hne : concatBits a b ≠ concatBits a b' := fun h => hb' (concatBits_inj h).2.symm
          simp [hne]
        · intro h
          exact absurd hb h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => ?_
        have hne : concatBits a b ≠ concatBits a' b' := fun h => ha' (concatBits_inj h).1.symm
        simp [hne]
      · intro h
        exact absurd ha h
    rw [heval, heval] at hcoeff
    have hs2_ne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).ne'
    have hsign := mul_right_cancel₀ hs2_ne hcoeff
    cases hp : patternParity ps (concatBits a b) <;> cases hd : diffPred a b
    · rfl
    · simp only [hp, hd, Bool.false_eq_true, ↓reduceIte] at hsign
      norm_num at hsign
    · simp only [hp, hd, Bool.false_eq_true, ↓reduceIte] at hsign
      norm_num at hsign
    · rfl
  · intro hpar
    rw [SatisfiesOracleReq, map_smul]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [eval_edgeOracleCircuit_ketMinusState, hpar a ha b hb]

/-- The domain `Y` of concatenated encoded color pairs from `encU × encV`. -/
def pairDomain {ju jv : ℕ} (encU : Finset (Fin ju → Bool)) (encV : Finset (Fin jv → Bool)) :
    Finset (Fin (ju + jv) → Bool) :=
  (encU ×ˢ encV).image fun p => concatBits p.1 p.2

/-- The marked subset `X ⊆ Y` of concatenated encoded color pairs satisfying `diffPred`. -/
def pairMarked {ju jv : ℕ} (encU : Finset (Fin ju → Bool)) (encV : Finset (Fin jv → Bool))
    (diffPred : (Fin ju → Bool) → (Fin jv → Bool) → Bool) :
    Finset (Fin (ju + jv) → Bool) :=
  ((encU ×ˢ encV).filter fun p => diffPred p.1 p.2 = true).image fun p => concatBits p.1 p.2

theorem mem_pairDomain_concatBits {ju jv : ℕ} {encU : Finset (Fin ju → Bool)}
    {encV : Finset (Fin jv → Bool)} {a : Fin ju → Bool} {b : Fin jv → Bool}
    (ha : a ∈ encU) (hb : b ∈ encV) :
    concatBits a b ∈ pairDomain encU encV :=
  Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

theorem mem_pairMarked_concatBits_iff {ju jv : ℕ} {encU : Finset (Fin ju → Bool)}
    {encV : Finset (Fin jv → Bool)} {diffPred : (Fin ju → Bool) → (Fin jv → Bool) → Bool}
    {a : Fin ju → Bool} {b : Fin jv → Bool} (ha : a ∈ encU) (hb : b ∈ encV) :
    concatBits a b ∈ pairMarked encU encV diffPred ↔ diffPred a b = true := by
  simp only [pairMarked, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨a', b'⟩, ⟨_, hdiff⟩, hEq⟩
    obtain ⟨rfl, rfl⟩ := concatBits_inj hEq
    exact hdiff
  · intro hdiff
    exact ⟨(a, b), ⟨⟨ha, hb⟩, hdiff⟩, rfl⟩

/-- **Parity correctness of `oracleReductionPatterns`** (also handling `ju = jv = 0` when
`diffPred` is identically `false`). -/
theorem patternParity_oracleReductionPatterns {ju jv : ℕ}
    {encU : Finset (Fin ju → Bool)} {encV : Finset (Fin jv → Bool)}
    (diffPred : (Fin ju → Bool) → (Fin jv → Bool) → Bool)
    (hzero : ju + jv = 0 → ∀ a ∈ encU, ∀ b ∈ encV, diffPred a b = false)
    {a : Fin ju → Bool} {b : Fin jv → Bool} (ha : a ∈ encU) (hb : b ∈ encV) :
    patternParity (oracleReductionPatterns (pairDomain encU encV)
        (pairMarked encU encV diffPred)) (concatBits a b) = diffPred a b := by
  by_cases hℓ : 1 ≤ ju + jv
  · rw [oracleReductionPatterns, dite_eq_left hℓ]
    rw [patternParity_activePatterns_toList (minCostSolution_solves _ _ _ _)
      (mem_pairDomain_concatBits ha hb)]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, mem_pairMarked_concatBits_iff ha hb])
  · have h0 : ju + jv = 0 := by omega
    rw [oracleReductionPatterns, dite_eq_right hℓ, patternParity_nil, hzero h0 a ha b hb]

/-- **Theorem 3, Part 1 (`main.tex:279-281`)**: Algorithm 1 (`edgeOracleCircuit` applied to
`oracleReductionPatterns`) gives a `(j_u + j_v + 1)`-qubit circuit satisfying Equation (3.2)
(`eq:oracleReq`). -/
theorem thm_algo_oracle_uv_correct {ju jv : ℕ}
    {encU : Finset (Fin ju → Bool)} {encV : Finset (Fin jv → Bool)}
    (hU : encU.Nonempty) (hV : encV.Nonempty)
    (diffPred : (Fin ju → Bool) → (Fin jv → Bool) → Bool)
    (hzero : ju + jv = 0 → ∀ a ∈ encU, ∀ b ∈ encV, diffPred a b = false) :
    SatisfiesOracleReq encU encV diffPred
      (edgeOracleCircuit
        (oracleReductionPatterns (pairDomain encU encV) (pairMarked encU encV diffPred))) :=
  (satisfiesOracleReq_edgeOracleCircuit_iff hU hV diffPred _).mpr fun _ ha _ hb =>
    patternParity_oracleReductionPatterns diffPred hzero ha hb

/-! ### Deduplication and Sharp Repairs 2a & 2b for Theorem 3 Part 2 -/

/-- Any list `ps` of controlled-NOT gates of arity in `[1, K]` implementing `(Y, X)` induces
a solution of `SolvesOracleSystem Y X K` with no greater total cost (canceling repeated gates
mod 2). -/
theorem exists_solvesOracleSystem_of_patternList {ℓ K : ℕ}
    {Y X : Finset (Fin ℓ → Bool)} (ps : List (CtrlPattern ℓ))
    (harity : ∀ p ∈ ps, 1 ≤ p.arity ∧ p.arity ≤ K)
    (hpar : ∀ t ∈ Y, patternParity ps t = decide (t ∈ X)) :
    ∃ x : CtrlPattern ℓ → ZMod 2,
      SolvesOracleSystem Y X K x ∧
        patternSetCost (activePatterns x) ≤ patternListCost ps := by
  let x : CtrlPattern ℓ → ZMod 2 := fun p => (ps.count p : ZMod 2)
  have hmem_of_ne : ∀ p, x p ≠ 0 → p ∈ ps := by
    intro p hp
    by_contra hnot
    exact hp (by simp [x, List.count_eq_zero.mpr hnot])
  have hsol : SolvesOracleSystem Y X K x := by
    refine ⟨fun p hp => ?_, fun t ht => ?_⟩
    · simp only [varSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact harity p (hmem_of_ne p hp)
    · have hpar_t := hpar t ht
      rw [patternParity_eq_decide_zmod] at hpar_t
      have hsum_count :
          oracleLinExpr x K t = ((ps.countP fun p => p.matchesBits t : ℕ) : ZMod 2) := by
        rw [oracleLinExpr]
        have hnat :
            (ps.countP fun p => p.matchesBits t) =
              ∑ p ∈ varSet ℓ K, if p.matchesBits t then ps.count p else 0 := by
          clear hpar hpar_t ht hmem_of_ne x
          induction ps with
          | nil => simp
          | cons q qs ih =>
            have hq : q ∈ varSet ℓ K := by
              simp only [varSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact harity q List.mem_cons_self
            rw [List.countP_cons, ih (fun p hp => harity p (List.mem_cons_of_mem q hp))]
            have h1 :
                (if q.matchesBits t then (1 : ℕ) else 0) =
                  ∑ p ∈ varSet ℓ K, if p = q then (if p.matchesBits t then 1 else 0) else 0 := by
              rw [Finset.sum_ite_eq']
              simp [hq]
            have hstep :
                (if q.matchesBits t then (1 : ℕ) else 0) +
                    (∑ p ∈ varSet ℓ K, if p.matchesBits t then qs.count p else 0) =
                  ∑ p ∈ varSet ℓ K, if p.matchesBits t then (q :: qs).count p else 0 := by
              rw [h1, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [List.count_cons]
              by_cases hpq : p = q
              · subst hpq
                cases p.matchesBits t <;> simp [add_comm]
              · have hne : q ≠ p := Ne.symm hpq
                cases p.matchesBits t <;> simp [hpq, hne, beq_iff_eq]
            rw [← hstep]
            cases q.matchesBits t <;> omega
        rw [hnat, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp [x]
      rw [hsum_count]
      by_cases hX : t ∈ X
      · simp only [hX, ↓reduceIte, decide_true] at hpar_t ⊢
        exact of_decide_eq_true hpar_t
      · simp only [hX, ↓reduceIte, decide_false] at hpar_t ⊢
        have hne1 : ((ps.countP fun p => p.matchesBits t : ℕ) : ZMod 2) ≠ 1 :=
          of_decide_eq_false hpar_t
        rcases zmod2_eq_zero_or_one ((ps.countP fun p => p.matchesBits t : ℕ) : ZMod 2) with h0 | h1
        · exact h0
        · exact absurd h1 hne1
  refine ⟨x, hsol, ?_⟩
  have hle_count (p : CtrlPattern ℓ) (hp : p ∈ activePatterns x) : 1 ≤ ps.count p := by
    have h1 : x p = 1 := (Finset.mem_filter.mp hp).2
    have hmem : p ∈ ps := hmem_of_ne p (by rw [h1]; decide)
    exact List.count_pos_iff.mpr hmem
  have hlist_sum : patternListCost ps = ∑ p ∈ varSet ℓ K, p.arity * ps.count p := by
    clear hsol hle_count hpar hmem_of_ne x
    induction ps with
    | nil => simp [patternListCost]
    | cons q qs ih =>
      have hq : q ∈ varSet ℓ K := by
        simp only [varSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact harity q List.mem_cons_self
      rw [patternListCost, List.map_cons, List.sum_cons,
        show (qs.map CtrlPattern.arity).sum = patternListCost qs from rfl,
        ih (fun p hp => harity p (List.mem_cons_of_mem q hp))]
      have h1 : q.arity = ∑ p ∈ varSet ℓ K, if p = q then p.arity else 0 := by
        rw [Finset.sum_ite_eq']
        simp [hq]
      conv_lhs => rw [h1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [List.count_cons]
      by_cases hpq : p = q
      · subst hpq
        simp [mul_add, add_comm]
      · have hne : q ≠ p := Ne.symm hpq
        simp [hpq, hne, beq_iff_eq]
  rw [patternSetCost, hlist_sum]
  have hsub : activePatterns x ⊆ varSet ℓ K := fun p hp =>
    hsol.1 p (by rw [(Finset.mem_filter.mp hp).2]; decide)
  calc
    ∑ p ∈ activePatterns x, p.arity
        ≤ ∑ p ∈ activePatterns x, p.arity * ps.count p :=
          Finset.sum_le_sum fun p hp => Nat.le_mul_of_pos_right p.arity (hle_count p hp)
    _ ≤ ∑ p ∈ varSet ℓ K, p.arity * ps.count p :=
          Finset.sum_le_sum_of_subset hsub

/-- **Sharp Repair 2a of Theorem 3, Part 2 (`main.tex:280-281`)**: `oracleReduction` achieves the
exact minimum cost among all controlled-NOT circuits onto the phase-flip qubit satisfying
Equation (3.2) whose gates have arity `1 ≤ |J| ≤ k*` (where `k* = minFeasibleArityPos`). -/
theorem oracleReduction_optimal_within_min_arity {ju jv : ℕ} (hℓ : 1 ≤ ju + jv)
    {encU : Finset (Fin ju → Bool)} {encV : Finset (Fin jv → Bool)}
    (hU : encU.Nonempty) (hV : encV.Nonempty)
    (diffPred : (Fin ju → Bool) → (Fin jv → Bool) → Bool)
    (ps : List (CtrlPattern (ju + jv)))
    (harity : ∀ p ∈ ps,
      1 ≤ p.arity ∧
        p.arity ≤ minFeasibleArityPos hℓ (pairDomain encU encV) (pairMarked encU encV diffPred))
    (hreq : SatisfiesOracleReq encU encV diffPred (edgeOracleCircuit ps)) :
    patternListCost
        (oracleReductionPatterns (pairDomain encU encV) (pairMarked encU encV diffPred)) ≤
      patternListCost ps := by
  set Y := pairDomain encU encV
  set X := pairMarked encU encV diffPred
  have hpar_all : ∀ t ∈ Y, patternParity ps t = decide (t ∈ X) := by
    intro t ht
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have h1 := (satisfiesOracleReq_edgeOracleCircuit_iff hU hV diffPred ps).mp hreq a ha b hb
    rw [h1]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, mem_pairMarked_concatBits_iff ha hb])
  obtain ⟨x, hx_sol, hx_cost⟩ := exists_solvesOracleSystem_of_patternList ps harity hpar_all
  rw [oracleReductionPatterns, dite_eq_left hℓ, patternListCost_toList]
  exact le_trans (minCostSolution_le Y X _ _ hx_sol) hx_cost

/-- **Sharp Repair 2b of Theorem 3, Part 2 (`main.tex:280-281`)**: minimizing total gate cost over
the full `𝔽₂` linear system `ℒ_{j_u + j_v}` achieves the exact global minimum cost among ALL
circuits made using `k`-controlled NOT operations (`k ≥ 1`) onto the phase-flip qubit satisfying
Equation (3.2). -/
theorem fullOracleReduction_globally_optimal {ju jv : ℕ} (hℓ : 1 ≤ ju + jv)
    {encU : Finset (Fin ju → Bool)} {encV : Finset (Fin jv → Bool)}
    (hU : encU.Nonempty) (hV : encV.Nonempty)
    (diffPred : (Fin ju → Bool) → (Fin jv → Bool) → Bool)
    (ps : List (CtrlPattern (ju + jv)))
    (harity : ∀ p ∈ ps, 1 ≤ p.arity)
    (hreq : SatisfiesOracleReq encU encV diffPred (edgeOracleCircuit ps)) :
    patternListCost
        (fullOracleReductionPatterns (pairDomain encU encV) (pairMarked encU encV diffPred)) ≤
      patternListCost ps := by
  set Y := pairDomain encU encV
  set X := pairMarked encU encV diffPred
  have hpar_all : ∀ t ∈ Y, patternParity ps t = decide (t ∈ X) := by
    intro t ht
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have h1 := (satisfiesOracleReq_edgeOracleCircuit_iff hU hV diffPred ps).mp hreq a ha b hb
    rw [h1]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, mem_pairMarked_concatBits_iff ha hb])
  have harity' : ∀ p ∈ ps, 1 ≤ p.arity ∧ p.arity ≤ ju + jv :=
    fun p hp => ⟨harity p hp, p.arity_le⟩
  obtain ⟨x, hx_sol, hx_cost⟩ := exists_solvesOracleSystem_of_patternList ps harity' hpar_all
  rw [fullOracleReductionPatterns, dite_eq_left hℓ, patternListCost_toList]
  exact le_trans (minCostSolution_le Y X _ _ hx_sol) hx_cost

/-- Correctness of `fullOracleReductionPatterns` (Eq. (3.2)). -/
theorem thm_fullOracleReduction_correct {ju jv : ℕ}
    {encU : Finset (Fin ju → Bool)} {encV : Finset (Fin jv → Bool)}
    (hU : encU.Nonempty) (hV : encV.Nonempty)
    (diffPred : (Fin ju → Bool) → (Fin jv → Bool) → Bool)
    (hzero : ju + jv = 0 → ∀ a ∈ encU, ∀ b ∈ encV, diffPred a b = false) :
    SatisfiesOracleReq encU encV diffPred
      (edgeOracleCircuit
        (fullOracleReductionPatterns (pairDomain encU encV) (pairMarked encU encV diffPred))) := by
  rw [satisfiesOracleReq_edgeOracleCircuit_iff hU hV diffPred]
  intro a ha b hb
  by_cases hℓ : 1 ≤ ju + jv
  · rw [fullOracleReductionPatterns, dite_eq_left hℓ]
    rw [patternParity_activePatterns_toList (minCostSolution_solves _ _ _ _)
      (mem_pairDomain_concatBits ha hb)]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, mem_pairMarked_concatBits_iff ha hb])
  · have h0 : ju + jv = 0 := by omega
    rw [fullOracleReductionPatterns, dite_eq_right hℓ, patternParity_nil, hzero h0 a ha b hb]

/-! ### Case-1 counterexample to literal Theorem 3, Part 2 (`main.tex:280-281`) -/

/-- Counterexample color list `L_u = {1, 3}` (`j_u = ⌈log₂ 3⌉ = 2`), encoded in 2-bit binary. -/
def counterexEncU : Finset (Fin 2 → Bool) :=
  {natToBits 2 1, natToBits 2 3}

/-- Counterexample color list `L_v = {1, 2, 5}` (`j_v = ⌈log₂ 5⌉ = 3`), encoded in 3-bit binary. -/
def counterexEncV : Finset (Fin 3 → Bool) :=
  {natToBits 3 1, natToBits 3 2, natToBits 3 5}

/-- Color inequality predicate for the counterexample (`bitsToNat a ≠ bitsToNat b`). -/
def counterexDiffPred (a : Fin 2 → Bool) (b : Fin 3 → Bool) : Bool :=
  decide (bitsToNat a ≠ bitsToNat b)

/-- The `2`-gate global-optimum circuit of cost `1 + 3 = 4` for `L_u = {1, 3}, L_v = {1, 2, 5}`:
a `1`-controlled gate on wire `1 = true` (matching all 6 pairs) plus a `3`-controlled gate on
wires `(0, 2, 3) = (0, 0, 0)` (isolating the unique invalid pair `(1, 1) = 01001`). -/
def counterexBetterPatterns : List (CtrlPattern (2 + 3)) :=
  [⟨![none, some true, none, none, none]⟩,
   ⟨![some false, none, some false, some false, none]⟩]

/-- Concrete `2`-arity solution of cost `5` witnessing solvability of `ℒ_2` for the
counterexample. -/
private def counterexArity2Patterns : List (CtrlPattern (2 + 3)) :=
  [⟨![none, none, none, some true, none]⟩,
   ⟨![some false, none, some true, none, none]⟩,
   ⟨![some true, none, none, some false, none]⟩]

/-- Helper: if two bit strings agree on every active coordinate of `p`, then `p.matchesBits`
agrees on them. -/
private theorem matchesBits_eq_of_agree {ℓ : ℕ} (p : CtrlPattern ℓ) {x y : Fin ℓ → Bool}
    (h : ∀ i : Fin ℓ, (p.mask i).isSome → x i = y i) :
    p.matchesBits x = p.matchesBits y := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [CtrlPattern.matchesBits_eq_true_iff, CtrlPattern.matchesBits_eq_true_iff]
  constructor <;> intro hm i b hb
  · rw [← h i (by simp [hb])]
    exact hm i b hb
  · rw [h i (by simp [hb])]
    exact hm i b hb

/-- **Case-1 counterexample to literal Theorem 3, Part 2 (`main.tex:280-281`)**:
For `L_u = {1, 3}` (`j_u = ⌈log₂ 3⌉ = 2`) and `L_v = {1, 2, 5}` (`j_v = ⌈log₂ 5⌉ = 3`):
1. `oracleReduction` stops at `k* = 2` (`ℒ_1` has no solution, `ℒ_2` is solvable),
2. `oracleReduction` outputs a circuit of cost at least `5`,
3. yet `counterexBetterPatterns` uses only controlled NOT gates (`arity ∈ {1, 3}`), satisfies
   Equation (3.2) (`eq:oracleReq`), and achieves strictly smaller cost `4 < 5`. -/
theorem thm_oracleReduction_not_globally_optimal :
    Nat.clog 2 3 = 2 ∧
      Nat.clog 2 5 = 3 ∧
      minFeasibleArityPos (by omega : 1 ≤ 2 + 3)
        (pairDomain counterexEncU counterexEncV)
        (pairMarked counterexEncU counterexEncV counterexDiffPred) = 2 ∧
      SatisfiesOracleReq counterexEncU counterexEncV counterexDiffPred
        (edgeOracleCircuit counterexBetterPatterns) ∧
      (∀ p ∈ counterexBetterPatterns, 1 ≤ p.arity) ∧
      patternListCost counterexBetterPatterns = 4 ∧
      5 ≤ patternListCost
        (oracleReductionPatterns (pairDomain counterexEncU counterexEncV)
          (pairMarked counterexEncU counterexEncV counterexDiffPred)) ∧
      patternListCost counterexBetterPatterns <
        patternListCost
          (oracleReductionPatterns (pairDomain counterexEncU counterexEncV)
            (pairMarked counterexEncU counterexEncV counterexDiffPred)) := by
  have hclog3 : Nat.clog 2 3 = 2 := by decide
  have hclog5 : Nat.clog 2 5 = 3 := by decide
  set Y := pairDomain counterexEncU counterexEncV
  set X := pairMarked counterexEncU counterexEncV counterexDiffPred
  -- The 6 concrete 5-bit strings in `Y`:
  let p0 : Fin 5 → Bool := concatBits (natToBits 2 1) (natToBits 3 1) -- 01001 (invalid)
  let p1 : Fin 5 → Bool := concatBits (natToBits 2 1) (natToBits 3 2) -- 01010 (valid)
  let p2 : Fin 5 → Bool := concatBits (natToBits 2 1) (natToBits 3 5) -- 01101 (valid)
  let p3 : Fin 5 → Bool := concatBits (natToBits 2 3) (natToBits 3 1) -- 11001 (valid)
  let p4 : Fin 5 → Bool := concatBits (natToBits 2 3) (natToBits 3 2) -- 11010 (valid)
  let p5 : Fin 5 → Bool := concatBits (natToBits 2 3) (natToBits 3 5) -- 11101 (valid)
  have hp0Y : p0 ∈ Y :=
    mem_pairDomain_concatBits (by simp [counterexEncU]) (by simp [counterexEncV])
  have hp1Y : p1 ∈ Y :=
    mem_pairDomain_concatBits (by simp [counterexEncU]) (by simp [counterexEncV])
  have hp2Y : p2 ∈ Y :=
    mem_pairDomain_concatBits (by simp [counterexEncU]) (by simp [counterexEncV])
  have hp3Y : p3 ∈ Y :=
    mem_pairDomain_concatBits (by simp [counterexEncU]) (by simp [counterexEncV])
  have hp4Y : p4 ∈ Y :=
    mem_pairDomain_concatBits (by simp [counterexEncU]) (by simp [counterexEncV])
  have hp5Y : p5 ∈ Y :=
    mem_pairDomain_concatBits (by simp [counterexEncU]) (by simp [counterexEncV])
  have hp0X : p0 ∉ X := by
    rw [mem_pairMarked_concatBits_iff (by simp [counterexEncU]) (by simp [counterexEncV])]
    decide
  have hp1X : p1 ∈ X :=
    (mem_pairMarked_concatBits_iff (by simp [counterexEncU]) (by simp [counterexEncV])).mpr
      (by decide)
  have hp2X : p2 ∈ X :=
    (mem_pairMarked_concatBits_iff (by simp [counterexEncU]) (by simp [counterexEncV])).mpr
      (by decide)
  have hp3X : p3 ∈ X :=
    (mem_pairMarked_concatBits_iff (by simp [counterexEncU]) (by simp [counterexEncV])).mpr
      (by decide)
  have hp4X : p4 ∈ X :=
    (mem_pairMarked_concatBits_iff (by simp [counterexEncU]) (by simp [counterexEncV])).mpr
      (by decide)
  have hp5X : p5 ∈ X :=
    (mem_pairMarked_concatBits_iff (by simp [counterexEncU]) (by simp [counterexEncV])).mpr
      (by decide)
  -- Concrete bit values of `p0..p5`:
  have hp0_eq : p0 = ![false, true, false, false, true] := by funext i; fin_cases i <;> decide
  have hp1_eq : p1 = ![false, true, false, true, false] := by funext i; fin_cases i <;> decide
  have hp2_eq : p2 = ![false, true, true, false, true] := by funext i; fin_cases i <;> decide
  have hp3_eq : p3 = ![true, true, false, false, true] := by funext i; fin_cases i <;> decide
  have hp4_eq : p4 = ![true, true, false, true, false] := by funext i; fin_cases i <;> decide
  have hp5_eq : p5 = ![true, true, true, false, true] := by funext i; fin_cases i <;> decide
  -- Rectangle parities `R1 = {p0, p1, p3, p4}` and `R2 = {p0, p2, p3, p5}`:
  let rect1 (p : CtrlPattern 5) : ZMod 2 :=
    (if p.matchesBits p0 then 1 else 0) + (if p.matchesBits p1 then 1 else 0) +
      (if p.matchesBits p3 then 1 else 0) + (if p.matchesBits p4 then 1 else 0)
  let rect2 (p : CtrlPattern 5) : ZMod 2 :=
    (if p.matchesBits p0 then 1 else 0) + (if p.matchesBits p2 then 1 else 0) +
      (if p.matchesBits p3 then 1 else 0) + (if p.matchesBits p5 then 1 else 0)
  have hadd_self (a : ZMod 2) : a + a = 0 := by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
  -- Conceptual structural characterization of `rect1 p ≠ 0` and `rect2 p ≠ 0`:
  have hrect1_need : ∀ p : CtrlPattern 5, rect1 p ≠ 0 →
      (p.mask 0).isSome ∧ ((p.mask 3).isSome ∨ (p.mask 4).isSome) := by
    intro p hne
    refine ⟨?_, ?_⟩
    · by_contra h0
      have h03 : p.matchesBits p0 = p.matchesBits p3 :=
        matchesBits_eq_of_agree p fun i hi => by
          rw [hp0_eq, hp3_eq]; fin_cases i
          · exact absurd hi h0
          all_goals rfl
      have h14 : p.matchesBits p1 = p.matchesBits p4 :=
        matchesBits_eq_of_agree p fun i hi => by
          rw [hp1_eq, hp4_eq]; fin_cases i
          · exact absurd hi h0
          all_goals rfl
      apply hne
      simp only [rect1, h03, h14]
      set a : ZMod 2 := if p.matchesBits p3 then 1 else 0
      set b : ZMod 2 := if p.matchesBits p4 then 1 else 0
      have : a + b + a + b = (a + a) + (b + b) := by ring
      rw [this, hadd_self, hadd_self, add_zero]
    · by_contra h34
      push Not at h34
      have h01 : p.matchesBits p0 = p.matchesBits p1 :=
        matchesBits_eq_of_agree p fun i hi => by
          rw [hp0_eq, hp1_eq]; fin_cases i
          · rfl
          · rfl
          · rfl
          · exact absurd hi h34.1
          · exact absurd hi h34.2
      have h34' : p.matchesBits p3 = p.matchesBits p4 :=
        matchesBits_eq_of_agree p fun i hi => by
          rw [hp3_eq, hp4_eq]; fin_cases i
          · rfl
          · rfl
          · rfl
          · exact absurd hi h34.1
          · exact absurd hi h34.2
      apply hne
      simp only [rect1, h01, h34']
      rw [hadd_self, zero_add, hadd_self]
  have hrect2_need : ∀ p : CtrlPattern 5, rect2 p ≠ 0 →
      (p.mask 0).isSome ∧ (p.mask 2).isSome := by
    intro p hne
    refine ⟨?_, ?_⟩
    · by_contra h0
      have h03 : p.matchesBits p0 = p.matchesBits p3 :=
        matchesBits_eq_of_agree p fun i hi => by
          rw [hp0_eq, hp3_eq]; fin_cases i
          · exact absurd hi h0
          all_goals rfl
      have h25 : p.matchesBits p2 = p.matchesBits p5 :=
        matchesBits_eq_of_agree p fun i hi => by
          rw [hp2_eq, hp5_eq]; fin_cases i
          · exact absurd hi h0
          all_goals rfl
      apply hne
      simp only [rect2, h03, h25]
      set a : ZMod 2 := if p.matchesBits p3 then 1 else 0
      set b : ZMod 2 := if p.matchesBits p5 then 1 else 0
      have : a + b + a + b = (a + a) + (b + b) := by ring
      rw [this, hadd_self, hadd_self, add_zero]
    · by_contra h2
      have h02 : p.matchesBits p0 = p.matchesBits p2 :=
        matchesBits_eq_of_agree p fun i hi => by
          rw [hp0_eq, hp2_eq]; fin_cases i
          · rfl
          · rfl
          · exact absurd hi h2
          · rfl
          · rfl
      have h35 : p.matchesBits p3 = p.matchesBits p5 :=
        matchesBits_eq_of_agree p fun i hi => by
          rw [hp3_eq, hp5_eq]; fin_cases i
          · rfl
          · rfl
          · exact absurd hi h2
          · rfl
          · rfl
      apply hne
      simp only [rect2, h02, h35]
      rw [hadd_self, zero_add, hadd_self]
  have hcard_ge2 (p : CtrlPattern 5) {i j : Fin 5} (hne : i ≠ j)
      (hi : (p.mask i).isSome) (hj : (p.mask j).isSome) : 2 ≤ p.arity := by
    rw [p.arity_eq_card_filter]
    have hsub : ({i, j} : Finset (Fin 5)) ⊆ Finset.univ.filter fun k => (p.mask k).isSome := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hi, hj]
    calc
      2 = ({i, j} : Finset (Fin 5)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcard_ge3 (p : CtrlPattern 5) {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hi : (p.mask i).isSome) (hj : (p.mask j).isSome) (hk : (p.mask k).isSome) :
      3 ≤ p.arity := by
    rw [p.arity_eq_card_filter]
    have hsub : ({i, j, k} : Finset (Fin 5)) ⊆ Finset.univ.filter fun r => (p.mask r).isSome := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> simp [hi, hj, hk]
    have h3 : ({i, j, k} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
    exact h3 ▸ Finset.card_le_card hsub
  have hrect1_arity1 : ∀ p : CtrlPattern 5, p.arity ≤ 1 → rect1 p = 0 := by
    intro p hp
    by_contra hne
    obtain ⟨h0, h3 | h4⟩ := hrect1_need p hne
    · have := hcard_ge2 p (by decide : (0 : Fin 5) ≠ 3) h0 h3; omega
    · have := hcard_ge2 p (by decide : (0 : Fin 5) ≠ 4) h0 h4; omega
  have hrect_disjoint : ∀ p : CtrlPattern 5, p.arity ≤ 2 → ¬ (rect1 p ≠ 0 ∧ rect2 p ≠ 0) := by
    intro p hp ⟨h1, h2⟩
    obtain ⟨h0, h3 | h4⟩ := hrect1_need p h1
    · obtain ⟨_, h2'⟩ := hrect2_need p h2
      have := hcard_ge3 p (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 3)
        (by decide : (2 : Fin 5) ≠ 3) h0 h2' h3
      omega
    · obtain ⟨_, h2'⟩ := hrect2_need p h2
      have := hcard_ge3 p (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 4)
        (by decide : (2 : Fin 5) ≠ 4) h0 h2' h4
      omega
  have hrect_arity2 : ∀ p : CtrlPattern 5, p.arity ≤ 2 →
      (rect1 p ≠ 0 ∨ rect2 p ≠ 0) → p.arity = 2 := by
    intro p hp hr
    rcases hr with h1 | h2
    · obtain ⟨h0, h3 | h4⟩ := hrect1_need p h1
      · have := hcard_ge2 p (by decide : (0 : Fin 5) ≠ 3) h0 h3; omega
      · have := hcard_ge2 p (by decide : (0 : Fin 5) ≠ 4) h0 h4; omega
    · obtain ⟨h0, h2'⟩ := hrect2_need p h2
      have := hcard_ge2 p (by decide : (0 : Fin 5) ≠ 2) h0 h2'; omega
  have hsupp_of_two (p : CtrlPattern 5) (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4)
      (h0 : (p.mask 0).isSome) (hsi : (p.mask i).isSome) :
      ([p0, p1, p2, p3, p4, p5].countP fun t => p.matchesBits t) ≤ 2 := by
    obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp h0
    obtain ⟨bi, hbi⟩ := Option.isSome_iff_exists.mp hsi
    have hle : ([p0, p1, p2, p3, p4, p5].countP fun t => p.matchesBits t) ≤
        ([p0, p1, p2, p3, p4, p5].countP fun t => (t 0 == b0) && (t i == bi)) := by
      have hmono : ∀ L : List (Fin 5 → Bool),
          (L.countP fun t => p.matchesBits t) ≤
            (L.countP fun t => (t 0 == b0) && (t i == bi)) := by
        intro L
        induction L with
        | nil => simp
        | cons t ts ih =>
          simp only [List.countP_cons]
          cases hm : p.matchesBits t
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> omega
          · have hspec := (CtrlPattern.matchesBits_eq_true_iff p t).mp hm
            have ht0 : t 0 = b0 := hspec 0 b0 hb0
            have hti : t i = bi := hspec i bi hbi
            simp only [ht0, hti, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            omega
      exact hmono _
    refine le_trans hle ?_
    rw [hp0_eq, hp1_eq, hp2_eq, hp3_eq, hp4_eq, hp5_eq]
    rcases hi with rfl | rfl | rfl <;> cases b0 <;> cases bi <;> decide
  have hsupp_le_two : ∀ p : CtrlPattern 5, p.arity ≤ 2 →
      (rect1 p ≠ 0 ∨ rect2 p ≠ 0) →
      ([p0, p1, p2, p3, p4, p5].countP fun t => p.matchesBits t) ≤ 2 := by
    intro p _ hr
    rcases hr with h1 | h2
    · obtain ⟨h0, h3 | h4⟩ := hrect1_need p h1
      · exact hsupp_of_two p 3 (Or.inr (Or.inl rfl)) h0 h3
      · exact hsupp_of_two p 4 (Or.inr (Or.inr rfl)) h0 h4
    · obtain ⟨h0, h2'⟩ := hrect2_need p h2
      exact hsupp_of_two p 2 (Or.inl rfl) h0 h2'
  -- Step 1: `ℒ_1` has NO solution.
  have hno1 : ¬ ∃ x, SolvesOracleSystem Y X 1 x := by
    rintro ⟨x, hx⟩
    have hsum1 :
        oracleLinExpr x 1 p0 + oracleLinExpr x 1 p1 +
          oracleLinExpr x 1 p3 + oracleLinExpr x 1 p4 = 1 := by
      rw [hx.2 p0 hp0Y, hx.2 p1 hp1Y, hx.2 p3 hp3Y, hx.2 p4 hp4Y,
        ite_eq_right hp0X, ite_eq_left hp1X, ite_eq_left hp3X, ite_eq_left hp4X]
      decide
    have hsum0 :
        oracleLinExpr x 1 p0 + oracleLinExpr x 1 p1 +
          oracleLinExpr x 1 p3 + oracleLinExpr x 1 p4 = 0 := by
      simp only [oracleLinExpr, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p hp => ?_
      have har : p.arity ≤ 1 := (Finset.mem_filter.mp hp).2.2
      have hmul :
          (if p.matchesBits p0 then x p else 0) + (if p.matchesBits p1 then x p else 0) +
            (if p.matchesBits p3 then x p else 0) + (if p.matchesBits p4 then x p else 0) =
            rect1 p * x p := by
        simp only [rect1]
        cases p.matchesBits p0 <;> cases p.matchesBits p1 <;>
          cases p.matchesBits p3 <;> cases p.matchesBits p4 <;> simp <;> ring
      rw [hmul, hrect1_arity1 p har, zero_mul]
    rw [hsum0] at hsum1
    exact absurd hsum1 (by decide)
  have hmatch_dec (p : CtrlPattern 5) (x : Fin 5 → Bool) :
      p.matchesBits x = decide (∀ i : Fin 5, ∀ b : Bool, p.mask i = some b → x i = b) :=
    Bool.eq_iff_iff.mpr (by rw [p.matchesBits_eq_true_iff, decide_eq_true_iff])
  -- Step 2: `ℒ_2` IS solvable (witnessed by `counterexArity2Patterns`).
  have hsol2 : ∃ x, SolvesOracleSystem Y X 2 x := by
    have har2 : ∀ p ∈ counterexArity2Patterns, 1 ≤ p.arity ∧ p.arity ≤ 2 := by
      intro p hp
      simp only [counterexArity2Patterns, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        rw [CtrlPattern.arity_eq_card_filter] <;> decide
    have hpar2 : ∀ t ∈ Y, patternParity counterexArity2Patterns t = decide (t ∈ X) := by
      intro t ht
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have hdec : decide (concatBits a b ∈ X) = counterexDiffPred a b :=
        Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, mem_pairMarked_concatBits_iff ha hb])
      rw [hdec]
      simp only [counterexEncU, counterexEncV, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        simp only [counterexArity2Patterns, patternParity_cons, patternParity_nil,
          Bool.xor_false, hmatch_dec] <;>
        decide
    obtain ⟨x, hx, _⟩ := exists_solvesOracleSystem_of_patternList counterexArity2Patterns har2 hpar2
    exact ⟨x, hx⟩
  have hmink : minFeasibleArityPos (by omega : 1 ≤ 2 + 3) Y X = 2 := by
    have hle := minFeasibleArityPos_le (by omega : 1 ≤ 2 + 3) Y X (by omega : 1 ≤ 2) hsol2
    have hge1 := (minFeasibleArityPos_spec (by omega : 1 ≤ 2 + 3) Y X).1
    have hne1 : minFeasibleArityPos (by omega : 1 ≤ 2 + 3) Y X ≠ 1 := fun h1 =>
      hno1 (h1 ▸ (minFeasibleArityPos_spec (by omega : 1 ≤ 2 + 3) Y X).2)
    omega
  -- Step 3: Every solution of `SolvesOracleSystem Y X 2 x` has cost `≥ 5`.
  have hcost_ge5 : ∀ x, SolvesOracleSystem Y X 2 x → 5 ≤ patternSetCost (activePatterns x) := by
    intro x hx
    have hex1 : ∃ q1 ∈ activePatterns x, rect1 q1 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsum1 :
          oracleLinExpr x 2 p0 + oracleLinExpr x 2 p1 +
            oracleLinExpr x 2 p3 + oracleLinExpr x 2 p4 = 1 := by
        rw [hx.2 p0 hp0Y, hx.2 p1 hp1Y, hx.2 p3 hp3Y, hx.2 p4 hp4Y,
          ite_eq_right hp0X, ite_eq_left hp1X, ite_eq_left hp3X, ite_eq_left hp4X]
        decide
      have hsum0 :
          oracleLinExpr x 2 p0 + oracleLinExpr x 2 p1 +
            oracleLinExpr x 2 p3 + oracleLinExpr x 2 p4 = 0 := by
        simp only [oracleLinExpr, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun p _ => ?_
        have hmul :
            (if p.matchesBits p0 then x p else 0) + (if p.matchesBits p1 then x p else 0) +
              (if p.matchesBits p3 then x p else 0) + (if p.matchesBits p4 then x p else 0) =
              rect1 p * x p := by
          simp only [rect1]
          cases p.matchesBits p0 <;> cases p.matchesBits p1 <;>
            cases p.matchesBits p3 <;> cases p.matchesBits p4 <;> simp <;> ring
        rw [hmul]
        rcases zmod2_eq_zero_or_one (x p) with h0 | h1
        · rw [h0, mul_zero]
        · rw [hall p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩), zero_mul]
      rw [hsum0] at hsum1
      exact absurd hsum1 (by decide)
    have hex2 : ∃ q2 ∈ activePatterns x, rect2 q2 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsum1 :
          oracleLinExpr x 2 p0 + oracleLinExpr x 2 p2 +
            oracleLinExpr x 2 p3 + oracleLinExpr x 2 p5 = 1 := by
        rw [hx.2 p0 hp0Y, hx.2 p2 hp2Y, hx.2 p3 hp3Y, hx.2 p5 hp5Y,
          ite_eq_right hp0X, ite_eq_left hp2X, ite_eq_left hp3X, ite_eq_left hp5X]
        decide
      have hsum0 :
          oracleLinExpr x 2 p0 + oracleLinExpr x 2 p2 +
            oracleLinExpr x 2 p3 + oracleLinExpr x 2 p5 = 0 := by
        simp only [oracleLinExpr, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun p _ => ?_
        have hmul :
            (if p.matchesBits p0 then x p else 0) + (if p.matchesBits p2 then x p else 0) +
              (if p.matchesBits p3 then x p else 0) + (if p.matchesBits p5 then x p else 0) =
              rect2 p * x p := by
          simp only [rect2]
          cases p.matchesBits p0 <;> cases p.matchesBits p2 <;>
            cases p.matchesBits p3 <;> cases p.matchesBits p5 <;> simp <;> ring
        rw [hmul]
        rcases zmod2_eq_zero_or_one (x p) with h0 | h1
        · rw [h0, mul_zero]
        · rw [hall p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩), zero_mul]
      rw [hsum0] at hsum1
      exact absurd hsum1 (by decide)
    obtain ⟨q1, hq1_mem, hq1_r⟩ := hex1
    obtain ⟨q2, hq2_mem, hq2_r⟩ := hex2
    have hq1_v : q1 ∈ varSet 5 2 := hx.1 q1 (by rw [(Finset.mem_filter.mp hq1_mem).2]; decide)
    have hq2_v : q2 ∈ varSet 5 2 := hx.1 q2 (by rw [(Finset.mem_filter.mp hq2_mem).2]; decide)
    have hq1_le2 : q1.arity ≤ 2 := (Finset.mem_filter.mp hq1_v).2.2
    have hq2_le2 : q2.arity ≤ 2 := (Finset.mem_filter.mp hq2_v).2.2
    have hq1_ar : q1.arity = 2 := hrect_arity2 q1 hq1_le2 (Or.inl hq1_r)
    have hq2_ar : q2.arity = 2 := hrect_arity2 q2 hq2_le2 (Or.inr hq2_r)
    have hq12_ne : q1 ≠ q2 := fun heq =>
      hrect_disjoint q1 hq1_le2 ⟨hq1_r, heq ▸ hq2_r⟩
    have hpair_sub : ({q1, q2} : Finset (CtrlPattern 5)) ⊆ activePatterns x := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hstrict : ({q1, q2} : Finset (CtrlPattern 5)) ⊂ activePatterns x := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hpair_sub, fun heq => ?_⟩
      have hcover : ∀ t ∈ [p1, p2, p3, p4, p5],
          q1.matchesBits t = true ∨ q2.matchesBits t = true := by
        intro t ht
        have htY : t ∈ Y := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
        have htX : t ∈ X := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
        have hpar := patternParity_activePatterns_toList hx htY
        rw [decide_eq_true htX] at hpar
        by_contra hneither
        push Not at hneither
        have h1 : q1.matchesBits t = false := Bool.eq_false_iff.mpr hneither.1
        have h2 : q2.matchesBits t = false := Bool.eq_false_iff.mpr hneither.2
        have hzero : patternParity (activePatterns x).toList t = false := by
          rw [patternParity_eq_decide_zmod]
          have hcnt0 : ((activePatterns x).toList.countP fun p => p.matchesBits t) = 0 := by
            rw [List.countP_eq_zero]
            intro p hp
            have hp' : p ∈ ({q1, q2} : Finset (CtrlPattern 5)) :=
              heq.symm ▸ Finset.mem_toList.mp hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
            rcases hp' with rfl | rfl
            · simp [h1]
            · simp [h2]
          simp [hcnt0]
        rw [hzero] at hpar
        exact Bool.false_ne_true hpar
      have h5 : 5 ≤ ([p0, p1, p2, p3, p4, p5].countP fun t =>
          q1.matchesBits t || q2.matchesBits t) := by
        have hsub5 : ([p1, p2, p3, p4, p5].countP fun t =>
            q1.matchesBits t || q2.matchesBits t) = 5 := by
          rw [List.countP_eq_length.mpr]
          · rfl
          · intro t ht
            rcases hcover t ht with h | h <;> simp [h]
        rw [List.countP_cons, hsub5]
        omega
      have hle_sum :
          ([p0, p1, p2, p3, p4, p5].countP fun t => q1.matchesBits t || q2.matchesBits t) ≤
            ([p0, p1, p2, p3, p4, p5].countP fun t => q1.matchesBits t) +
              ([p0, p1, p2, p3, p4, p5].countP fun t => q2.matchesBits t) := by
        have haux (L : List (Fin (2 + 3) → Bool)) :
            (L.countP fun t => q1.matchesBits t || q2.matchesBits t) ≤
              (L.countP fun t => q1.matchesBits t) + (L.countP fun t => q2.matchesBits t) := by
          induction L with
          | nil => simp
          | cons a as ih =>
            simp only [List.countP_cons]
            cases h1 : q1.matchesBits a <;> cases h2 : q2.matchesBits a <;>
              simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte] <;> omega
        exact haux [p0, p1, p2, p3, p4, p5]
      have hs1 : ([p0, p1, p2, p3, p4, p5].countP fun t => q1.matchesBits t) ≤ 2 :=
        hsupp_le_two q1 hq1_le2 (Or.inl hq1_r)
      have hs2 : ([p0, p1, p2, p3, p4, p5].countP fun t => q2.matchesBits t) ≤ 2 :=
        hsupp_le_two q2 hq2_le2 (Or.inr hq2_r)
      omega
    obtain ⟨q3, hq3_mem, hq3_not⟩ := Finset.exists_of_ssubset hstrict
    have hq3_v : q3 ∈ varSet 5 2 := hx.1 q3 (by rw [(Finset.mem_filter.mp hq3_mem).2]; decide)
    have hq3_ge1 : 1 ≤ q3.arity := (Finset.mem_filter.mp hq3_v).2.1
    have htri_sub : ({q1, q2, q3} : Finset (CtrlPattern 5)) ⊆ activePatterns x := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have hq3_ne1 : q3 ≠ q1 := fun h => hq3_not (by simp [h])
    have hq3_ne2 : q3 ≠ q2 := fun h => hq3_not (by simp [h])
    have hsum3 :
        ∑ q ∈ ({q1, q2, q3} : Finset (CtrlPattern 5)), q.arity =
          q1.arity + q2.arity + q3.arity := by
      rw [Finset.sum_insert (by simp [hq12_ne, hq3_ne1.symm]),
        Finset.sum_insert (by simp [hq3_ne2.symm]), Finset.sum_singleton]
      omega
    have hcost3 : 5 ≤ ∑ q ∈ ({q1, q2, q3} : Finset (CtrlPattern 5)), q.arity := by
      rw [hsum3, hq1_ar, hq2_ar]
      omega
    exact le_trans hcost3 (Finset.sum_le_sum_of_subset htri_sub)
  -- Step 4: Verify `counterexBetterPatterns` has cost `4`, arity `≥ 1`, and satisfies Eq. (3.2).
  have hbetter_arity : ∀ p ∈ counterexBetterPatterns, 1 ≤ p.arity := by
    intro p hp
    simp only [counterexBetterPatterns, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rw [CtrlPattern.arity_eq_card_filter] <;> decide
  have hbetter_cost : patternListCost counterexBetterPatterns = 4 := by
    simp only [patternListCost, counterexBetterPatterns, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, CtrlPattern.arity_eq_card_filter]
    decide
  have hbetter_req :
      SatisfiesOracleReq counterexEncU counterexEncV counterexDiffPred
        (edgeOracleCircuit counterexBetterPatterns) := by
    rw [satisfiesOracleReq_edgeOracleCircuit_iff (by simp [counterexEncU])
      (by simp [counterexEncV])]
    intro a ha b hb
    simp only [counterexEncU, counterexEncV, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [counterexBetterPatterns, patternParity_cons, patternParity_nil,
        Bool.xor_false, hmatch_dec] <;>
      decide
  have horacle_ge5 : 5 ≤ patternListCost (oracleReductionPatterns Y X) := by
    rw [oracleReductionPatterns, dite_eq_left (by omega : 1 ≤ 2 + 3), patternListCost_toList]
    have hsol_min := minCostSolution_solves Y X (minFeasibleArityPos (by omega : 1 ≤ 2 + 3) Y X)
      (minFeasibleArityPos_spec (by omega : 1 ≤ 2 + 3) Y X).2
    have hsol2' :
        SolvesOracleSystem Y X 2
          (minCostSolution Y X (minFeasibleArityPos (by omega : 1 ≤ 2 + 3) Y X)
            (minFeasibleArityPos_spec (by omega : 1 ≤ 2 + 3) Y X).2) := by
      simpa only [hmink] using hsol_min
    exact hcost_ge5 _ hsol2'
  exact ⟨hclog3, hclog5, hmink, hbetter_req, hbetter_arity, hbetter_cost, horacle_ge5, by omega⟩

end Papers.arxiv_2108_09061
