module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiromi Ishii, "Functional Pearl: Witness Me
   -- Constructive Arguments Must Be Guided with Concrete Witness", arXiv:2103.11751,
   https://arxiv.org/abs/2103.11751. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11751.TypeEquality

/-!
# Witness-Guided Demotion of Type-Level GCD

Formalizes Section 2 of Hiromi Ishii, *"Functional Pearl: Witness Me -- Constructive Arguments
Must Be Guided with Concrete Witness"* (`arXiv:2103.11751`, `main.tex:264-463`).

## Main definitions

- `naiveGcd`: the three-clause Euclidean `GCD` type family (`main.tex:271-275`).
- `gcdAux` and `witnessedGcd`: the witness-guided `GCD_` and `GCD` type families carrying
  explicit boolean zero-test witnesses (`main.tex:346-352, 436-443`).
- `sGcdAux` and `sGCD`: the demoted singletonized Euclidean GCD function
  `SNat n → SNat m → SNat (witnessedGcd n m)` (`main.tex:444-450`).

## Main results

- `naiveGcd_eq_gcd`: `naiveGcd n m = Nat.gcd n m`.
- `witnessedGcd_eq_naiveGcd` and `witnessedGcd_eq_gcd`: `witnessedGcd` coincides with both
  `naiveGcd` and `Nat.gcd`.
- `demote_sGCD`: demoting `sGCD sn sm` yields `Nat.gcd n m`.
- `sGCD_dvd_left` and `sGCD_dvd_right`: the demoted output divides both inputs.
- `repl_gcd_12_9` and `repl_sGCD_12_30`: exact verification of the REPL examples from
  `main.tex:280-282, 455-456`.
-/

public section

namespace Papers.arxiv_2103_11751

/-! ### Naive Type-Level GCD (`main.tex:271-283`) -/

/-- Three-clause Euclidean GCD mirroring the initial `GCD` type family (`main.tex:271-275`):
`GCD 0 m = m`, `GCD n 0 = n`, `GCD n m = GCD (Mod m n) n`. -/
@[expose] def naiveGcd : ℕ → ℕ → ℕ
  | 0, m => m
  | n + 1, 0 => n + 1
  | n + 1, m + 1 => naiveGcd ((m + 1) % (n + 1)) (n + 1)
termination_by n _ => n
decreasing_by exact Nat.mod_lt (m + 1) (Nat.succ_pos n)

/-- `naiveGcd n m` equals `Nat.gcd n m` for all natural numbers `n, m`. -/
theorem naiveGcd_eq_gcd (n m : ℕ) : naiveGcd n m = Nat.gcd n m := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    cases n with
    | zero => simp [naiveGcd]
    | succ n' =>
      cases m with
      | zero => simp [naiveGcd]
      | succ m' =>
        rw [naiveGcd]
        have hlt : (m' + 1) % (n' + 1) < n' + 1 := Nat.mod_lt (m' + 1) (Nat.succ_pos n')
        rw [ih ((m' + 1) % (n' + 1)) hlt (n' + 1)]
        exact (Nat.gcd_rec (n' + 1) (m' + 1)).symm

/-- REPL check from `main.tex:280-282`: `GCD 12 9 = 3`. -/
theorem repl_gcd_12_9 : naiveGcd 12 9 = 3 := by
  rw [naiveGcd_eq_gcd]
  decide

/-! ### Witness-Guided `GCD_` and `GCD` (`main.tex:346-352, 436-443`) -/

/-- Witness-guided Euclidean loop `GCD_ nEq0 mEq0 n m` carrying explicit boolean witnesses
`nEq0 = (n === 0)` and `mEq0 = (m === 0)` (`main.tex:347-351, 438-442`). -/
@[expose] def gcdAux (nEq0 mEq0 : Bool) (n m : ℕ)
    (hn : nEq0 = eqRefl n 0) (hm : mEq0 = eqRefl m 0) : ℕ :=
  match nEq0, mEq0, hn, hm with
  | true, _, _, _ => m
  | false, true, _, _ => n
  | false, false, hn, _ =>
    gcdAux (eqRefl (m % n) 0) false (m % n) n rfl hn
termination_by n
decreasing_by exact Nat.mod_lt m (Nat.pos_of_ne_zero ((eqRefl_eq_false n 0).1 hn.symm))

/-- First clause of `GCD_`: when `n === 0` is `true`, return `m`. -/
theorem gcdAux_true (mEq0 : Bool) (n m : ℕ)
    (hn : true = eqRefl n 0) (hm : mEq0 = eqRefl m 0) :
    gcdAux true mEq0 n m hn hm = m := by
  rw [gcdAux]

/-- Second clause of `GCD_`: when `n === 0` is `false` and `m === 0` is `true`, return `n`. -/
theorem gcdAux_false_true (n m : ℕ)
    (hn : false = eqRefl n 0) (hm : true = eqRefl m 0) :
    gcdAux false true n m hn hm = n := by
  rw [gcdAux]

/-- Third clause of `GCD_`: when neither is zero, recur on `(m % n, n)` carrying the witness
`false` for `n === 0`. -/
theorem gcdAux_false_false (n m : ℕ)
    (hn : false = eqRefl n 0) (hm : false = eqRefl m 0) :
    gcdAux false false n m hn hm =
      gcdAux (eqRefl (m % n) 0) false (m % n) n rfl hn := by
  rw [gcdAux]

/-- Witness-guided top-level `GCD n m = GCD_ (n === 0) (m === 0) n m` (`main.tex:436`). -/
@[expose] def witnessedGcd (n m : ℕ) : ℕ :=
  gcdAux (eqRefl n 0) (eqRefl m 0) n m rfl rfl

/-- `gcdAux` always computes `Nat.gcd n m`. -/
theorem gcdAux_eq_gcd (nEq0 mEq0 : Bool) (n m : ℕ)
    (hn : nEq0 = eqRefl n 0) (hm : mEq0 = eqRefl m 0) :
    gcdAux nEq0 mEq0 n m hn hm = Nat.gcd n m := by
  induction n using Nat.strongRecOn generalizing nEq0 mEq0 m with
  | ind n ih =>
    cases nEq0 with
    | true =>
      have hn0 : n = 0 := (eqRefl_eq_true n 0).1 hn.symm
      subst hn0
      simp [gcdAux_true]
    | false =>
      cases mEq0 with
      | true =>
        have hm0 : m = 0 := (eqRefl_eq_true m 0).1 hm.symm
        subst hm0
        simp [gcdAux_false_true]
      | false =>
        have hnpos : 0 < n := Nat.pos_of_ne_zero ((eqRefl_eq_false n 0).1 hn.symm)
        rw [gcdAux_false_false]
        rw [ih (m % n) (Nat.mod_lt m hnpos) (eqRefl (m % n) 0) false n rfl hn]
        exact (Nat.gcd_rec n m).symm

/-- `witnessedGcd n m` equals `Nat.gcd n m` for all `n, m`. -/
theorem witnessedGcd_eq_gcd (n m : ℕ) : witnessedGcd n m = Nat.gcd n m :=
  gcdAux_eq_gcd (eqRefl n 0) (eqRefl m 0) n m rfl rfl

/-- Witness-guided `witnessedGcd` is extensionally identical to `naiveGcd`. -/
theorem witnessedGcd_eq_naiveGcd (n m : ℕ) : witnessedGcd n m = naiveGcd n m := by
  rw [witnessedGcd_eq_gcd, naiveGcd_eq_gcd]

/-! ### Demoted Singletonized `sGCD` (`main.tex:444-457`) -/

/-- Demoted singletonized loop matching `gcdAux` clause-for-clause via `SBool` witnesses. -/
def sGcdAux {nEq0 mEq0 : Bool} {n m : ℕ}
    (hn : nEq0 = eqRefl n 0) (hm : mEq0 = eqRefl m 0)
    (snEq0 : SBool nEq0) (smEq0 : SBool mEq0)
    (sn : SNat n) (sm : SNat m) :
    SNat (gcdAux nEq0 mEq0 n m hn hm) :=
  match nEq0, mEq0, hn, hm, snEq0, smEq0 with
  | true, _, hn, hm, .sTrue, _ => (gcdAux_true _ n m hn hm).symm ▸ sm
  | false, true, hn, hm, .sFalse, .sTrue => (gcdAux_false_true n m hn hm).symm ▸ sn
  | false, false, hn, hm, .sFalse, .sFalse =>
    have hstep :=
      sGcdAux rfl hn (sEqRefl (sm.sMod sn) SNat.sZero) .sFalse (sm.sMod sn) sn
    (gcdAux_false_false n m hn hm).symm ▸ hstep
termination_by n
decreasing_by exact Nat.mod_lt m (Nat.pos_of_ne_zero ((eqRefl_eq_false n 0).1 hn.symm))

/-- Demoted singletonized Euclidean GCD `sGCD :: SNat n -> SNat m -> SNat (GCD n m)`
(`main.tex:444-450`). -/
def sGCD {n m : ℕ} (sn : SNat n) (sm : SNat m) : SNat (witnessedGcd n m) :=
  sGcdAux rfl rfl (sEqRefl sn SNat.sZero) (sEqRefl sm SNat.sZero) sn sm

/-- Demoting `sGCD sn sm` yields `Nat.gcd n m`. -/
theorem demote_sGCD {n m : ℕ} (sn : SNat n) (sm : SNat m) :
    (sGCD sn sm).demote = Nat.gcd n m := by
  rw [SNat.demote_eq, witnessedGcd_eq_gcd]

/-- The demoted output of `sGCD sn sm` divides `n`. -/
theorem sGCD_dvd_left {n m : ℕ} (sn : SNat n) (sm : SNat m) :
    (sGCD sn sm).demote ∣ n := by
  rw [demote_sGCD]
  exact Nat.gcd_dvd_left n m

/-- The demoted output of `sGCD sn sm` divides `m`. -/
theorem sGCD_dvd_right {n m : ℕ} (sn : SNat n) (sm : SNat m) :
    (sGCD sn sm).demote ∣ m := by
  rw [demote_sGCD]
  exact Nat.gcd_dvd_right n m

/-- Commutativity of demoted `sGCD`. -/
theorem demote_sGCD_comm {n m : ℕ} (sn : SNat n) (sm : SNat m) :
    (sGCD sn sm).demote = (sGCD sm sn).demote := by
  rw [demote_sGCD, demote_sGCD, Nat.gcd_comm]

/-- REPL verification from `main.tex:455-456`: `sGCD (sNat @12) (sNat @30) = 6`. -/
theorem repl_sGCD_12_30 :
    (sGCD (SNat.ofNat 12) (SNat.ofNat 30)).demote = 6 := by
  rw [demote_sGCD]
  decide

end Papers.arxiv_2103_11751
