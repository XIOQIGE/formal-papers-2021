module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Factorials and Legendre's
   three-square theorem", arXiv:2101.01567, https://arxiv.org/abs/2101.01567. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2101_01567.MainTheorem
public import TauCeti.Computability.DFAO

/-!
# Automata for the Three-Square Parity Conditions on Factorials

Formalization of Section 3 (``, lines 328–404, including Figure ``,
lines 342–358) of Rob Burns, *Factorials and Legendre's three-square theorem* (`arXiv:2101.01567v1`,
https://arxiv.org/abs/2101.01567), using canonical `TauCeti.DFAO` and `Mathlib.Computability.DFA`
machinery under standard Lean axioms:

- LSB-first binary bit-list encodings `ofBits` and `toBits`, relating list words to `binaryDigit`
  and `Nat.digits 2`.
- **Section 3.1** (lines 333–358, Figure ``): the parity formula
  $\gamma \equiv \sum_{k \ge 1} a_k \pmod 2$, the 2-state steady automaton `gammaSteadyDFAO`
  ($g_0, g_1$), and the full 3-state `gammaDFAO` computing the parity of $\nu_2(n!)$.
- **Section 3.2** (lines 362–380): the 8-state steady transition `alpha3SteadyStep` on states
  $s_{x,y,z}$ with full verification of the $0$-transition and all eight $1$-transitions, together
  with the 11-state `alpha3DFAO` computing the parity of $\alpha_3(n)$.
- **Section 3.3** (lines 384–403): the 8-state steady transition `alpha5SteadyStep` on states
  $t_{x,y,z}$ with full verification of the $0$-transition and all eight $1$-transitions, together
  with the 11-state `alpha5DFAO` computing the parity of $\alpha_5(n)$.
- **Product automaton and regularity** (line 331): `factorialModEightDFAO` built as
  `(gammaDFAO.prod (alpha3DFAO.prod alpha5DFAO)).mapOutput ...` computing
  $\mathrm{fourFreePart}(n) \bmod 8$, the induced acceptors `factorialSumThreeSquaresDFA` and
  `factorialNotSumThreeSquaresDFA`, and regularity of the corresponding binary languages.

## Main declarations

- `Papers.arxiv_2101_01567.ofBits`, `Papers.arxiv_2101_01567.toBits`,
  `Papers.arxiv_2101_01567.ofBits_toBits`, `Papers.arxiv_2101_01567.binaryDigit_ofBits`:
  LSB-first binary word encodings and digit recovery.
- `Papers.arxiv_2101_01567.multiplicity_two_factorial_modEq_two_tsum_shift`,
  `Papers.arxiv_2101_01567.multiplicity_two_factorial_modEq_two_of_isBinaryRepresentation`,
  `Papers.arxiv_2101_01567.GammaSteadyState`, `Papers.arxiv_2101_01567.gammaSteadyStep`,
  `Papers.arxiv_2101_01567.gammaSteadyDFAO`, `Papers.arxiv_2101_01567.GammaState`,
  `Papers.arxiv_2101_01567.gammaDFAO`, `Papers.arxiv_2101_01567.gammaSteadyDFAO_output_eval`,
  `Papers.arxiv_2101_01567.gammaDFAO_output_eval`: $\gamma \bmod 2$ formula and automaton.
- `Papers.arxiv_2101_01567.WindowState`, `Papers.arxiv_2101_01567.alpha3SteadyStep`,
  `Papers.arxiv_2101_01567.alpha3SteadyStep_false`,
  `Papers.arxiv_2101_01567.alpha3SteadyStep_true_table`,
  `Papers.arxiv_2101_01567.WindowStartupState`, `Papers.arxiv_2101_01567.alpha3DFAO`,
  `Papers.arxiv_2101_01567.alpha3DFAO_output_eval`: $\alpha_3 \bmod 2$ transition table and DFAO.
- `Papers.arxiv_2101_01567.alpha5SteadyStep`,
  `Papers.arxiv_2101_01567.alpha5SteadyStep_false`,
  `Papers.arxiv_2101_01567.alpha5SteadyStep_true_table`,
  `Papers.arxiv_2101_01567.alpha5DFAO`,
  `Papers.arxiv_2101_01567.alpha5DFAO_output_eval`: $\alpha_5 \bmod 2$ transition table and DFAO.
- `Papers.arxiv_2101_01567.factorialModEightDFAO`,
  `Papers.arxiv_2101_01567.factorialModEightDFAO_output_eval`,
  `Papers.arxiv_2101_01567.factorialModEightDFAO_output_eval_toBits`,
  `Papers.arxiv_2101_01567.factorialSumThreeSquaresDFA`,
  `Papers.arxiv_2101_01567.factorialNotSumThreeSquaresDFA`,
  `Papers.arxiv_2101_01567.mem_accepts_factorialSumThreeSquaresDFA`,
  `Papers.arxiv_2101_01567.mem_accepts_factorialNotSumThreeSquaresDFA`,
  `Papers.arxiv_2101_01567.toBits_mem_accepts_factorialSumThreeSquaresDFA`,
  `Papers.arxiv_2101_01567.isRegular_factorialSumThreeSquares`,
  `Papers.arxiv_2101_01567.isRegular_factorialNotSumThreeSquares`: product DFAO, three-square
  DFAs, and regularity.

## Source correspondence

* `factorial.tex`, Section 3 (``, lines 328–404):
  * Line 331 (product automaton computing $Z \bmod 8$ and three-square membership):
    `ofBits`, `toBits`, `factorialModEightDFAO`, `factorialModEightDFAO_output_eval`,
    `factorialModEightDFAO_output_eval_toBits`, `factorialSumThreeSquaresDFA`,
    `factorialNotSumThreeSquaresDFA`, `mem_accepts_factorialSumThreeSquaresDFA`,
    `mem_accepts_factorialNotSumThreeSquaresDFA`, `toBits_mem_accepts_factorialSumThreeSquaresDFA`,
    `isRegular_factorialSumThreeSquares`, `isRegular_factorialNotSumThreeSquares`.
  * Section 3.1 & Figure `` (lines 333–358):
    `multiplicity_two_factorial_modEq_two_tsum_shift`,
    `multiplicity_two_factorial_modEq_two_of_isBinaryRepresentation`,
    `GammaSteadyState`, `gammaSteadyStep`, `gammaSteadyDFAO`, `GammaState`, `gammaDFAO`,
    `gammaSteadyDFAO_output_eval`, `gammaDFAO_output_eval`.
  * Section 3.2 (lines 362–380): `WindowState`, `alpha3SteadyStep`, `alpha3SteadyStep_false`,
    `alpha3SteadyStep_true_table`, `WindowStartupState`, `alpha3DFAO`, `alpha3DFAO_output_eval`.
  * Section 3.3 (lines 384–403): `alpha5SteadyStep`, `alpha5SteadyStep_false`,
    `alpha5SteadyStep_true_table`, `alpha5DFAO`, `alpha5DFAO_output_eval`.

## Formalization Notes

None in the scope of lines 328–404 of `arXiv:2101.01567v1`. Startup states before the first digit
(for $\gamma$) and the first two digits (for $\alpha_3, \alpha_5$) are represented explicitly in
`GammaState` and `WindowStartupState` to obtain total `TauCeti.DFAO`s over all binary words.
-/

public section

namespace Papers.arxiv_2101_01567

section BinaryWords

/-- Value of an LSB-first binary word `w : List Bool` as a natural number. -/
def ofBits (w : List Bool) : ℕ :=
  w.foldr (fun b acc ↦ b.toNat + 2 * acc) 0

/-- Defining formula for `ofBits`. -/
theorem ofBits_def (w : List Bool) :
    ofBits w = w.foldr (fun b acc ↦ b.toNat + 2 * acc) 0 := by rfl

@[simp, grind =] theorem ofBits_nil : ofBits [] = 0 := by rfl

@[simp, grind =] theorem ofBits_cons (b : Bool) (bs : List Bool) :
    ofBits (b :: bs) = b.toNat + 2 * ofBits bs := by rfl

/-- Appending a most significant bit `b` at the end of an LSB-first word `w` adds
`b.toNat * 2 ^ w.length`. -/
@[simp, grind =] theorem ofBits_append_singleton (w : List Bool) (b : Bool) :
    ofBits (w ++ [b]) = ofBits w + b.toNat * 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons a bs ih =>
    rw [List.cons_append, ofBits_cons, ih, ofBits_cons, List.length_cons, pow_succ']
    ring

/-- Every LSB-first word `w` encodes a natural number strictly less than `2 ^ w.length`. -/
theorem ofBits_lt_two_pow (w : List Bool) : ofBits w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b bs ih =>
    rw [ofBits_cons, List.length_cons, pow_succ']
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    omega

/-- The `k`-th binary digit of `ofBits w` is `(w.getD k false).toNat`. -/
theorem binaryDigit_ofBits (w : List Bool) (k : ℕ) :
    binaryDigit (ofBits w) k = (w.getD k false).toNat := by
  induction w generalizing k with
  | nil => simp
  | cons b bs ih =>
    cases k with
    | zero =>
      rw [ofBits_cons, binaryDigit_zero_right, List.getD_cons_zero]
      cases b <;> simp
    | succ k =>
      rw [ofBits_cons, binaryDigit_succ, List.getD_cons_succ]
      have hdiv : (b.toNat + 2 * ofBits bs) / 2 = ofBits bs := by
        cases b
        · simp
        · simp; omega
      rw [hdiv, ih k]

/-- Canonical LSB-first binary word of a natural number `n : ℕ`. -/
def toBits (n : ℕ) : List Bool := (Nat.digits 2 n).map (· == 1)

/-- Defining formula for `toBits`. -/
theorem toBits_def (n : ℕ) : toBits n = (Nat.digits 2 n).map (· == 1) := by rfl

@[simp, grind =] theorem toBits_zero : toBits 0 = [] := by
  rw [toBits_def, Nat.digits_zero, List.map_nil]

private lemma ofBits_map_beq_one_of_lt_two {L : List ℕ} (hL : ∀ d ∈ L, d < 2) :
    ofBits (L.map (· == 1)) = Nat.ofDigits 2 L := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, ofBits_cons, Nat.ofDigits_cons,
      ih (fun x hx ↦ hL x (List.mem_cons_of_mem d hx))]
    have hd : d < 2 := hL d List.mem_cons_self
    have hbit : (d == 1).toNat = d := by
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> decide
    rw [hbit]

/-- Decoding `toBits n` recovers `n`. -/
@[simp, grind =] theorem ofBits_toBits (n : ℕ) : ofBits (toBits n) = n := by
  rw [toBits_def, ofBits_map_beq_one_of_lt_two
    (fun _ hd ↦ Nat.digits_lt_base (by decide : 1 < 2) hd), Nat.ofDigits_digits]

end BinaryWords

section GammaAutomaton

/-- Parity formula from Section 3.1: $\nu_2(n!) \equiv \sum_{k \ge 1} \mathrm{binaryDigit}(n, k)
\pmod 2$. -/
theorem multiplicity_two_factorial_modEq_two_tsum_shift (n : ℕ) :
    Nat.ModEq 2 (multiplicity 2 n.factorial) (∑' k : ℕ, binaryDigit n (k + 1)) := by
  have hsub := multiplicity_two_factorial_eq_sub_tsum_binaryDigit n
  have hsum := tsum_binaryDigit_eq_zero_add_shift n
  have hle := tsum_binaryDigit_le n
  have hn_eq : n = binaryDigit n 0 + 2 * (n / 2) := by
    rw [binaryDigit_zero_right]; omega
  rw [Nat.ModEq]
  omega

/-- Parity formula parameterized by an arbitrary binary representation $n = \sum_{k \ge 0} a_k 2^k$:
$\nu_2(n!) \equiv \sum_{k \ge 1} a_k \pmod 2$. -/
theorem multiplicity_two_factorial_modEq_two_of_isBinaryRepresentation {n : ℕ} {a : ℕ → ℕ}
    (ha : IsBinaryRepresentation n a) :
    Nat.ModEq 2 (multiplicity 2 n.factorial) (∑' k : ℕ, a (k + 1)) := by
  have ha_eq : a = binaryDigit n := isBinaryRepresentation_iff.mp ha
  subst ha_eq
  exact multiplicity_two_factorial_modEq_two_tsum_shift n

/-- The two steady states $g_0$ (even parity) and $g_1$ (odd parity) from Figure ``. -/
inductive GammaSteadyState : Type
  | g0
  | g1
  deriving DecidableEq, Repr

instance instFintypeGammaSteadyState : Fintype GammaSteadyState where
  elems := ⟨[GammaSteadyState.g0, GammaSteadyState.g1], by decide⟩
  complete s := by cases s <;> simp

/-- `GammaSteadyState` has cardinality $2$. -/
theorem card_gammaSteadyState : Fintype.card GammaSteadyState = 2 := by decide

/-- Transition function of the 2-state automaton in Figure ``. -/
def gammaSteadyStep (s : GammaSteadyState) (b : Bool) : GammaSteadyState :=
  match s, b with
  | .g0, false => .g0
  | .g0, true => .g1
  | .g1, false => .g1
  | .g1, true => .g0

/-- Defining formula for `gammaSteadyStep`. -/
theorem gammaSteadyStep_def (s : GammaSteadyState) (b : Bool) :
    gammaSteadyStep s b =
      match s, b with
      | .g0, false => .g0
      | .g0, true => .g1
      | .g1, false => .g1
      | .g1, true => .g0 := by rfl

@[simp] theorem gammaSteadyStep_g0_false : gammaSteadyStep .g0 false = .g0 := by rfl
@[simp] theorem gammaSteadyStep_g0_true : gammaSteadyStep .g0 true = .g1 := by rfl
@[simp] theorem gammaSteadyStep_g1_false : gammaSteadyStep .g1 false = .g1 := by rfl
@[simp] theorem gammaSteadyStep_g1_true : gammaSteadyStep .g1 true = .g0 := by rfl

/-- The 2-state `TauCeti.DFAO` from Figure `` reading digits $a_1, a_2, \dots$
starting from $g_0$ and outputting `true` iff the running sum is odd. -/
def gammaSteadyDFAO : TauCeti.DFAO Bool GammaSteadyState Bool where
  step := gammaSteadyStep
  start := .g0
  output s := match s with | .g0 => false | .g1 => true

/-- Defining formula for `gammaSteadyDFAO`. -/
theorem gammaSteadyDFAO_def :
    gammaSteadyDFAO =
      { step := gammaSteadyStep
        start := .g0
        output := fun s ↦ match s with | .g0 => false | .g1 => true } := by rfl

@[simp] theorem gammaSteadyDFAO_start : gammaSteadyDFAO.start = .g0 := by rfl
@[simp] theorem gammaSteadyDFAO_step : gammaSteadyDFAO.step = gammaSteadyStep := by rfl
@[simp] theorem gammaSteadyDFAO_output_g0 : gammaSteadyDFAO.output .g0 = false := by rfl
@[simp] theorem gammaSteadyDFAO_output_g1 : gammaSteadyDFAO.output .g1 = true := by rfl

/-- States for the full $\gamma$-parity DFAO reading all digits starting from $a_0$: an initial
state `.init` prior to $a_0$, and `.steady s` matching Figure `` after $a_0$. -/
inductive GammaState : Type
  | init
  | steady (s : GammaSteadyState)
  deriving DecidableEq, Repr

instance instFintypeGammaState : Fintype GammaState where
  elems := ⟨[GammaState.init, GammaState.steady .g0, GammaState.steady .g1], by decide⟩
  complete s := by cases s with | init => simp | steady g => cases g <;> simp

/-- `GammaState` has cardinality $3$. -/
theorem card_gammaState : Fintype.card GammaState = 3 := by decide

/-- Full `TauCeti.DFAO` computing the parity of $\nu_2((\mathrm{ofBits}\;w)!)$ over all binary
words $w : \mathrm{List}\;\mathrm{Bool}$ starting from the least significant bit $a_0$. -/
def gammaDFAO : TauCeti.DFAO Bool GammaState Bool where
  step s b :=
    match s with
    | .init => .steady .g0
    | .steady g => .steady (gammaSteadyStep g b)
  start := .init
  output s :=
    match s with
    | .init => false
    | .steady g => gammaSteadyDFAO.output g

/-- Defining formula for `gammaDFAO`. -/
theorem gammaDFAO_def :
    gammaDFAO =
      { step := fun s b ↦
          match s with
          | .init => .steady .g0
          | .steady g => .steady (gammaSteadyStep g b)
        start := .init
        output := fun s ↦
          match s with
          | .init => false
          | .steady g => gammaSteadyDFAO.output g } := by rfl

@[simp] theorem gammaDFAO_start : gammaDFAO.start = .init := by rfl

@[simp] theorem gammaDFAO_step_init (b : Bool) : gammaDFAO.step .init b = .steady .g0 := by rfl

@[simp] theorem gammaDFAO_step_steady (g : GammaSteadyState) (b : Bool) :
    gammaDFAO.step (.steady g) b = .steady (gammaSteadyStep g b) := by rfl

@[simp] theorem gammaDFAO_output_init : gammaDFAO.output .init = false := by rfl

@[simp] theorem gammaDFAO_output_steady (g : GammaSteadyState) :
    gammaDFAO.output (.steady g) = gammaSteadyDFAO.output g := by rfl

private lemma gammaSteadyDFAO_output_evalFrom (s : GammaSteadyState) (bs : List Bool) :
    gammaSteadyDFAO.output (gammaSteadyDFAO.evalFrom s bs) =
      xor (gammaSteadyDFAO.output s) (decide (Odd (bs.map Bool.toNat).sum)) := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [TauCeti.DFAO.evalFrom_cons, gammaSteadyDFAO_step, ih, List.map_cons, List.sum_cons]
    have hstep :
        gammaSteadyDFAO.output (gammaSteadyStep s b) = xor (gammaSteadyDFAO.output s) b := by
      cases s <;> cases b <;> rfl
    have hodd : decide (Odd (b.toNat + (bs.map Bool.toNat).sum)) =
        xor b (decide (Odd (bs.map Bool.toNat).sum)) := by
      cases b <;> rcases Nat.mod_two_eq_zero_or_one (bs.map Bool.toNat).sum with h | h <;>
        simp [Nat.odd_iff, Nat.add_mod, h]
    rw [hstep, hodd, Bool.xor_assoc]

private lemma tsum_binaryDigit_ofBits_eq_sum (bs : List Bool) :
    (∑' k : ℕ, binaryDigit (ofBits bs) k) = (bs.map Bool.toNat).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [tsum_binaryDigit_eq_zero_add_shift, ofBits_cons, binaryDigit_zero_right, List.map_cons,
      List.sum_cons]
    have h0 : (b.toNat + 2 * ofBits bs) % 2 = b.toNat := by
      cases b <;> simp [Nat.add_mod]
    have hdiv : (b.toNat + 2 * ofBits bs) / 2 = ofBits bs := by
      cases b
      · simp
      · simp; omega
    have hshift : (∑' k : ℕ, binaryDigit (b.toNat + 2 * ofBits bs) (k + 1)) =
        ∑' k : ℕ, binaryDigit (ofBits bs) k :=
      tsum_congr fun k ↦ by rw [binaryDigit_succ, hdiv]
    rw [h0, hshift, ih]

/-- Reading `bs` on `gammaSteadyDFAO` from $g_0$ computes the parity of $\nu_2((\mathrm{ofBits}
\;(b_0 :: bs))!)$, matching Section 3.1 ("enters state $g_0$ after $a_0$, then reads
$a_1, a_2, \dots$"). -/
theorem gammaSteadyDFAO_output_eval (b0 : Bool) (bs : List Bool) :
    gammaSteadyDFAO.output (gammaSteadyDFAO.eval bs) =
      decide (Odd (multiplicity 2 (ofBits (b0 :: bs)).factorial)) := by
  have hmod := multiplicity_two_factorial_modEq_two_tsum_shift (ofBits (b0 :: bs))
  have hdiv : (b0.toNat + 2 * ofBits bs) / 2 = ofBits bs := by
    cases b0
    · simp
    · simp; omega
  have htsum : (∑' k : ℕ, binaryDigit (ofBits (b0 :: bs)) (k + 1)) =
      (bs.map Bool.toNat).sum := by
    rw [← tsum_binaryDigit_ofBits_eq_sum]
    refine tsum_congr fun k ↦ ?_
    rw [ofBits_cons, binaryDigit_succ, hdiv]
  have hodd_iff : Odd (multiplicity 2 (ofBits (b0 :: bs)).factorial) ↔
      Odd (bs.map Bool.toNat).sum := by
    rw [← htsum, Nat.odd_iff, Nat.odd_iff]
    exact Eq.congr_left hmod
  rw [TauCeti.DFAO.eval_eq_evalFrom, gammaSteadyDFAO_start, gammaSteadyDFAO_output_evalFrom,
    gammaSteadyDFAO_output_g0, Bool.false_xor]
  exact Bool.decide_congr hodd_iff.symm

private lemma gammaDFAO_evalFrom_steady (s : GammaSteadyState) (bs : List Bool) :
    gammaDFAO.evalFrom (.steady s) bs = .steady (gammaSteadyDFAO.evalFrom s bs) := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons, gammaDFAO_step_steady,
      gammaSteadyDFAO_step]
    exact ih (gammaSteadyStep s b)

/-- Full correctness of `gammaDFAO` on every LSB-first binary word `w : List Bool`. -/
theorem gammaDFAO_output_eval (w : List Bool) :
    gammaDFAO.output (gammaDFAO.eval w) =
      decide (Odd (multiplicity 2 (ofBits w).factorial)) := by
  cases w with
  | nil =>
    have hm : multiplicity 2 (0 : ℕ).factorial = 0 := by
      rw [Nat.factorial_zero]
      exact multiplicity_eq_zero_of_not_dvd (by decide)
    rw [TauCeti.DFAO.eval_nil, gammaDFAO_start, gammaDFAO_output_init, ofBits_nil, hm]
    decide
  | cons b0 bs =>
    rw [TauCeti.DFAO.eval_cons, gammaDFAO_start, gammaDFAO_step_init, gammaDFAO_evalFrom_steady,
      gammaDFAO_output_steady, ← gammaSteadyDFAO_start, ← TauCeti.DFAO.eval_eq_evalFrom]
    exact gammaSteadyDFAO_output_eval b0 bs

end GammaAutomaton

section WindowAutomata

/-- Steady-state descriptor $s_{x,y,z}$ (resp. $t_{x,y,z}$) for the 8-state parity automata of
$\alpha_3$ and $\alpha_5$: `parity` tracks the running window-count parity $x$, `last` the most
recent bit $y$, and `prev` the second most recent bit $z$. -/
@[ext]
structure WindowState : Type where
  /-- Running parity ($0$ for even, $1$ for odd) of the window count ($\alpha_3$ or $\alpha_5$). -/
  parity : Bool
  /-- Most recent binary digit $y$ read by the automaton. -/
  last : Bool
  /-- Second most recent binary digit $z$ read by the automaton. -/
  prev : Bool
  deriving DecidableEq, Repr

instance instFintypeWindowState : Fintype WindowState where
  elems :=
    ⟨[(⟨false, false, false⟩ : WindowState), ⟨false, false, true⟩,
      ⟨false, true, false⟩, ⟨false, true, true⟩, ⟨true, false, false⟩,
      ⟨true, false, true⟩, ⟨true, true, false⟩, ⟨true, true, true⟩],
     by decide⟩
  complete s := by rcases s with ⟨x, y, z⟩; cases x <;> cases y <;> cases z <;> simp

/-- `WindowState` has cardinality $8$. -/
theorem card_windowState : Fintype.card WindowState = 8 := by decide

/-- Startup-extended state space (3 startup states + 8 steady states = 11 states) for the
`TauCeti.DFAO`s tracking $\alpha_3$ and $\alpha_5$ from the least significant bit $a_0$. -/
inductive WindowStartupState : Type
  | init
  | afterOne (b0 : Bool)
  | steady (s : WindowState)
  deriving DecidableEq, Repr

instance instFintypeWindowStartupState : Fintype WindowStartupState where
  elems :=
    ⟨[WindowStartupState.init, WindowStartupState.afterOne false, WindowStartupState.afterOne true,
      WindowStartupState.steady ⟨false, false, false⟩,
      WindowStartupState.steady ⟨false, false, true⟩,
      WindowStartupState.steady ⟨false, true, false⟩,
      WindowStartupState.steady ⟨false, true, true⟩,
      WindowStartupState.steady ⟨true, false, false⟩,
      WindowStartupState.steady ⟨true, false, true⟩,
      WindowStartupState.steady ⟨true, true, false⟩,
      WindowStartupState.steady ⟨true, true, true⟩],
     by decide⟩
  complete s := by
    rcases s with _ | b | ⟨x, y, z⟩
    · simp
    · cases b <;> simp
    · cases x <;> cases y <;> cases z <;> simp

/-- `WindowStartupState` has cardinality $11$. -/
theorem card_windowStartupState : Fintype.card WindowStartupState = 11 := by decide

private lemma binaryDigit_add_bit_pow_lt {n L k : ℕ} (hk : k < L) (b : Bool) :
    binaryDigit (n + b.toNat * 2 ^ L) k = binaryDigit n k := by
  obtain ⟨r, hr⟩ : ∃ r, L = k + (r + 1) := ⟨L - k - 1, by omega⟩
  rw [hr, pow_add, pow_succ, binaryDigit_def, binaryDigit_def,
    show b.toNat * (2 ^ k * (2 ^ r * 2)) = 2 ^ k * (2 * (b.toNat * 2 ^ r)) by ring,
    Nat.add_mul_div_left _ _ (pow_pos zero_lt_two k)]
  omega

private lemma binaryDigit_add_bit_pow_eq {n L : ℕ} (hn : n < 2 ^ L) (b : Bool) :
    binaryDigit (n + b.toNat * 2 ^ L) L = b.toNat := by
  rw [binaryDigit_def, Nat.add_mul_div_right _ _ (pow_pos zero_lt_two L),
    Nat.div_eq_zero_iff.mpr (Or.inr hn), zero_add]
  cases b <;> rfl

private lemma binaryDigit_add_bit_pow_gt {n L k : ℕ} (hn : n < 2 ^ L) (hk : L < k) (b : Bool) :
    binaryDigit (n + b.toNat * 2 ^ L) k = 0 := by
  apply binaryDigit_eq_zero_of_lt
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have h1 : n + b.toNat * 2 ^ L < 2 ^ (L + 1) := by
    rw [pow_succ]; nlinarith [pow_pos (by decide : (0 : ℕ) < 2) L]
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right zero_lt_two hk)

private lemma odd_add_xor_iff_mod_two (S U V : ℕ) :
    decide (Odd (S + V)) = xor (decide (Odd (S + U))) (decide (V % 2 ≠ U % 2)) := by
  rcases Nat.mod_two_eq_zero_or_one S with hS | hS <;>
    rcases Nat.mod_two_eq_zero_or_one U with hU | hU <;>
    rcases Nat.mod_two_eq_zero_or_one V with hV | hV <;>
    simp [Nat.odd_iff, Nat.add_mod, hS, hU, hV]

private lemma odd_card_filter_append_bit (P : ℕ → Bool) {n L : ℕ} (hL : 2 ≤ L)
    (hn : n < 2 ^ L) (b : Bool) :
    let y := decide (binaryDigit n (L - 1) = 1)
    let z := decide (binaryDigit n (L - 2) = 1)
    let m := n + b.toNat * 2 ^ L
    decide (Odd ((Finset.range (L + 1)).filter (fun k ↦ P (threeBitWindow m k))).card) =
      xor (decide (Odd ((Finset.range (L + 1)).filter (fun k ↦ P (threeBitWindow n k))).card))
        (decide
          (((if P (z.toNat + 2 * y.toNat + 4 * b.toNat) then 1 else 0) +
              (if P (y.toNat + 2 * b.toNat) then 1 else 0) +
              (if P b.toNat then 1 else 0)) % 2 ≠
            ((if P (z.toNat + 2 * y.toNat) then 1 else 0) +
              (if P y.toNat then 1 else 0) +
              (if P 0 then 1 else 0)) % 2)) := by
  intro y z m
  have hy_val : y.toNat = binaryDigit n (L - 1) := by
    rcases binaryDigit_eq_zero_or_one n (L - 1) with h | h <;> simp [y, h]
  have hz_val : z.toNat = binaryDigit n (L - 2) := by
    rcases binaryDigit_eq_zero_or_one n (L - 2) with h | h <;> simp [z, h]
  have hn_tail : ∀ k, L ≤ k → binaryDigit n k = 0 := fun k hk ↦
    binaryDigit_eq_zero_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right zero_lt_two hk))
  have hm_tail : ∀ k, L < k → binaryDigit m k = 0 := fun k hk ↦
    binaryDigit_add_bit_pow_gt hn hk b
  have hwin_lt : ∀ k < L - 2, threeBitWindow m k = threeBitWindow n k := fun k hk ↦ by
    rw [threeBitWindow_eq_add, threeBitWindow_eq_add,
      binaryDigit_add_bit_pow_lt (by omega) b,
      binaryDigit_add_bit_pow_lt (by omega) b,
      binaryDigit_add_bit_pow_lt (by omega) b]
  have hwin_m2 : threeBitWindow m (L - 2) = z.toNat + 2 * y.toNat + 4 * b.toNat := by
    rw [threeBitWindow_eq_add, show L - 2 + 1 = L - 1 by omega, show L - 2 + 2 = L by omega,
      binaryDigit_add_bit_pow_lt (by omega) b, binaryDigit_add_bit_pow_lt (by omega) b,
      binaryDigit_add_bit_pow_eq hn b, hy_val, hz_val]
  have hwin_n2 : threeBitWindow n (L - 2) = z.toNat + 2 * y.toNat := by
    rw [threeBitWindow_eq_add, show L - 2 + 1 = L - 1 by omega, show L - 2 + 2 = L by omega,
      hn_tail L le_rfl, hy_val, hz_val, mul_zero, add_zero]
  have hwin_m1 : threeBitWindow m (L - 1) = y.toNat + 2 * b.toNat := by
    rw [threeBitWindow_eq_add, show L - 1 + 1 = L by omega, show L - 1 + 2 = L + 1 by omega,
      binaryDigit_add_bit_pow_lt (by omega) b, binaryDigit_add_bit_pow_eq hn b,
      hm_tail (L + 1) (lt_add_one L), hy_val, mul_zero, add_zero]
  have hwin_n1 : threeBitWindow n (L - 1) = y.toNat := by
    rw [threeBitWindow_eq_add, show L - 1 + 1 = L by omega, show L - 1 + 2 = L + 1 by omega,
      hn_tail L le_rfl, hn_tail (L + 1) (Nat.le_succ L), hy_val, mul_zero, mul_zero, add_zero,
      add_zero]
  have hwin_m0 : threeBitWindow m L = b.toNat := by
    rw [threeBitWindow_eq_add, binaryDigit_add_bit_pow_eq hn b,
      hm_tail (L + 1) (lt_add_one L), hm_tail (L + 2) (by omega), mul_zero, mul_zero, add_zero,
      add_zero]
  have hwin_n0 : threeBitWindow n L = 0 := by
    rw [threeBitWindow_eq_add, hn_tail L le_rfl, hn_tail (L + 1) (Nat.le_succ L),
      hn_tail (L + 2) (by omega), mul_zero, mul_zero, add_zero, add_zero]
  have hsplit : ∀ f : ℕ → ℕ, (∑ k ∈ Finset.range (L + 1), f k) =
      (∑ k ∈ Finset.range (L - 2), f k) + f (L - 2) + f (L - 1) + f L := fun f ↦ by
    rw [show L + 1 = (L - 2) + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [show L - 2 + 1 + 1 = L by omega, show L - 2 + 1 = L - 1 by omega]
  have hsum_congr :
      (∑ k ∈ Finset.range (L - 2), if P (threeBitWindow m k) = true then 1 else 0) =
        ∑ k ∈ Finset.range (L - 2), if P (threeBitWindow n k) = true then 1 else 0 :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hwin_lt k (Finset.mem_range.mp hk)]
  have hm_card : ((Finset.range (L + 1)).filter (fun k ↦ P (threeBitWindow m k))).card =
      (∑ k ∈ Finset.range (L - 2), if P (threeBitWindow n k) then 1 else 0) +
        ((if P (z.toNat + 2 * y.toNat + 4 * b.toNat) then 1 else 0) +
          (if P (y.toNat + 2 * b.toNat) then 1 else 0) + (if P b.toNat then 1 else 0)) := by
    rw [Finset.card_filter, hsplit, hsum_congr, hwin_m2, hwin_m1, hwin_m0]
    omega
  have hn_card : ((Finset.range (L + 1)).filter (fun k ↦ P (threeBitWindow n k))).card =
      (∑ k ∈ Finset.range (L - 2), if P (threeBitWindow n k) then 1 else 0) +
        ((if P (z.toNat + 2 * y.toNat) then 1 else 0) +
          (if P y.toNat then 1 else 0) + (if P 0 then 1 else 0)) := by
    rw [Finset.card_filter, hsplit, hwin_n2, hwin_n1, hwin_n0]
    omega
  rw [hm_card, hn_card]
  exact odd_add_xor_iff_mod_two _ _ _

/-! ### Section 3.2: Automaton for the parity of $\alpha_3$ -/

/-- Steady-state transition function for the 8-state $\alpha_3$-parity automaton (Section 3.2). -/
def alpha3SteadyStep (s : WindowState) (b : Bool) : WindowState :=
  match b with
  | false => ⟨s.parity, false, s.last⟩
  | true => ⟨xor s.parity (!s.prev), true, s.last⟩

/-- Defining formula for `alpha3SteadyStep`. -/
theorem alpha3SteadyStep_def (s : WindowState) (b : Bool) :
    alpha3SteadyStep s b =
      match b with
      | false => ⟨s.parity, false, s.last⟩
      | true => ⟨xor s.parity (!s.prev), true, s.last⟩ := by rfl

/-- Transition on input `0` (`false`): $(s_{x,y,z}, 0) \to s_{x,0,y}$ (line 366). -/
@[simp] theorem alpha3SteadyStep_false (x y z : Bool) :
    alpha3SteadyStep ⟨x, y, z⟩ false = ⟨x, false, y⟩ := by rfl

/-- Verbatim verification of all eight `1`-transitions (`true`) of the $\alpha_3$-parity automaton
from Section 3.2 (lines 372–379). -/
theorem alpha3SteadyStep_true_table :
    alpha3SteadyStep ⟨false, false, false⟩ true = ⟨true, true, false⟩ ∧
    alpha3SteadyStep ⟨false, false, true⟩ true = ⟨false, true, false⟩ ∧
    alpha3SteadyStep ⟨false, true, false⟩ true = ⟨true, true, true⟩ ∧
    alpha3SteadyStep ⟨false, true, true⟩ true = ⟨false, true, true⟩ ∧
    alpha3SteadyStep ⟨true, false, false⟩ true = ⟨false, true, false⟩ ∧
    alpha3SteadyStep ⟨true, false, true⟩ true = ⟨true, true, false⟩ ∧
    alpha3SteadyStep ⟨true, true, false⟩ true = ⟨false, true, true⟩ ∧
    alpha3SteadyStep ⟨true, true, true⟩ true = ⟨true, true, true⟩ := by
  decide

private noncomputable def alpha3State (n L : ℕ) : WindowState :=
  ⟨decide (Odd (alpha3 n)), decide (binaryDigit n (L - 1) = 1),
    decide (binaryDigit n (L - 2) = 1)⟩

private lemma alpha3_step_bool (x y z : Bool) :
    decide (((if decide (z.toNat + 2 * y.toNat + 4 * x.toNat = 3 ∨
          z.toNat + 2 * y.toNat + 4 * x.toNat = 4) then 1 else 0) +
        (if decide (y.toNat + 2 * x.toNat = 3 ∨ y.toNat + 2 * x.toNat = 4) then 1 else 0) +
        (if decide (x.toNat = 3 ∨ x.toNat = 4) then 1 else 0)) % 2 ≠
      ((if decide (z.toNat + 2 * y.toNat = 3 ∨ z.toNat + 2 * y.toNat = 4) then 1 else 0) +
        (if decide (y.toNat = 3 ∨ y.toNat = 4) then 1 else 0) +
        (if decide (0 = 3 ∨ 0 = 4) then 1 else 0)) % 2) =
    if x then !z else false := by
  cases x <;> cases y <;> cases z <;> decide

private lemma alpha3State_append_bit {n L : ℕ} (hL : 2 ≤ L) (hn : n < 2 ^ L) (b : Bool) :
    alpha3State (n + b.toNat * 2 ^ L) (L + 1) = alpha3SteadyStep (alpha3State n L) b := by
  set m := n + b.toNat * 2 ^ L
  have hm : m < 2 ^ (L + 1) := by
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have hle : b.toNat * 2 ^ L ≤ 2 ^ L := by simpa using Nat.mul_le_mul_right (2 ^ L) hb
    rw [pow_succ]; omega
  have hn1 : n < 2 ^ (L + 1) := lt_of_lt_of_le hn (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ L))
  have hodd := odd_card_filter_append_bit (fun w ↦ decide (w = 3 ∨ w = 4)) hL hn b
  dsimp only at hodd
  rw [alpha3_step_bool] at hodd
  have hpar : decide (Odd (alpha3 m)) =
      if b then xor (decide (Odd (alpha3 n))) (!decide (binaryDigit n (L - 2) = 1))
      else decide (Odd (alpha3 n)) := by
    rw [alpha3_eq_card_filter_range hm, alpha3_eq_card_filter_range hn1]
    have hfilt : ∀ x, ((Finset.range (L + 1)).filter
          (fun k ↦ threeBitWindow x k ∈ ({3, 4} : Finset ℕ))).card =
        ((Finset.range (L + 1)).filter
          (fun k ↦ decide (threeBitWindow x k = 3 ∨ threeBitWindow x k = 4) = true)).card := by
      intro x
      congr 1
      ext k
      simp [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rw [hfilt m, hfilt n, hodd]
    cases b <;> simp
  have hlast : decide (binaryDigit m L = 1) = b := by
    rw [binaryDigit_add_bit_pow_eq hn b]; cases b <;> rfl
  have hprev : decide (binaryDigit m (L - 1) = 1) = decide (binaryDigit n (L - 1) = 1) := by
    rw [binaryDigit_add_bit_pow_lt (by omega) b]
  ext
  · cases b <;> simpa [alpha3State, alpha3SteadyStep] using hpar
  · cases b <;> simpa [alpha3State, alpha3SteadyStep] using hlast
  · cases b <;> simpa [alpha3State, alpha3SteadyStep] using hprev

/-- Full 11-state `TauCeti.DFAO` computing the parity of $\alpha_3(\mathrm{ofBits}\;w)$ for all
LSB-first binary words `w : List Bool`. -/
def alpha3DFAO : TauCeti.DFAO Bool WindowStartupState Bool where
  step s b :=
    match s with
    | .init => .afterOne b
    | .afterOne b0 => .steady ⟨b0 && b, b, b0⟩
    | .steady w => .steady (alpha3SteadyStep w b)
  start := .init
  output s :=
    match s with
    | .init => false
    | .afterOne _ => false
    | .steady w => w.parity

/-- Defining formula for `alpha3DFAO`. -/
theorem alpha3DFAO_def :
    alpha3DFAO =
      { step := fun s b ↦
          match s with
          | .init => .afterOne b
          | .afterOne b0 => .steady ⟨b0 && b, b, b0⟩
          | .steady w => .steady (alpha3SteadyStep w b)
        start := .init
        output := fun s ↦
          match s with
          | .init => false
          | .afterOne _ => false
          | .steady w => w.parity } := by rfl

@[simp] theorem alpha3DFAO_start : alpha3DFAO.start = .init := by rfl

@[simp] theorem alpha3DFAO_step_init (b : Bool) : alpha3DFAO.step .init b = .afterOne b := by rfl

@[simp] theorem alpha3DFAO_step_afterOne (b0 b : Bool) :
    alpha3DFAO.step (.afterOne b0) b = .steady ⟨b0 && b, b, b0⟩ := by rfl

@[simp] theorem alpha3DFAO_step_steady (w : WindowState) (b : Bool) :
    alpha3DFAO.step (.steady w) b = .steady (alpha3SteadyStep w b) := by rfl

@[simp] theorem alpha3DFAO_output_init : alpha3DFAO.output .init = false := by rfl

@[simp] theorem alpha3DFAO_output_afterOne (b0 : Bool) :
    alpha3DFAO.output (.afterOne b0) = false := by rfl

@[simp] theorem alpha3DFAO_output_steady (w : WindowState) :
    alpha3DFAO.output (.steady w) = w.parity := by rfl

private lemma alpha3DFAO_eval_pair (b0 b1 : Bool) :
    alpha3DFAO.eval [b0, b1] = .steady ⟨b0 && b1, b1, b0⟩ := by
  rw [TauCeti.DFAO.eval_cons, alpha3DFAO_start, alpha3DFAO_step_init,
    TauCeti.DFAO.evalFrom_singleton, alpha3DFAO_step_afterOne]

private lemma alpha3_pair (b0 b1 : Bool) :
    alpha3 (ofBits [b0, b1]) = if b0 && b1 then 1 else 0 := by
  have hlt : ofBits [b0, b1] < 2 ^ 2 := by
    have := ofBits_lt_two_pow [b0, b1]; simpa using this
  rw [alpha3_eq_card_filter_range hlt]
  cases b0 <;> cases b1 <;>
    simp only [ofBits_cons, ofBits_nil, Bool.toNat_false, Bool.toNat_true,
      threeBitWindow_eq_div_mod_eight] <;> decide

private lemma alpha3DFAO_eval_of_two_le_length (w : List Bool) :
    2 ≤ w.length → alpha3DFAO.eval w = .steady (alpha3State (ofBits w) w.length) := by
  induction w using List.reverseRecOn with
  | nil => intro hw; simp at hw
  | append_singleton init b ih =>
    intro hw
    rcases init with _ | ⟨b0, tl⟩
    · simp at hw
    · rcases tl with _ | ⟨b1, tl'⟩
      · rw [List.singleton_append, alpha3DFAO_eval_pair]
        congr 1
        have hlen2 : ([b0, b] : List Bool).length = 2 := rfl
        rw [alpha3State, hlen2, alpha3_pair]
        have h1 : binaryDigit (ofBits [b0, b]) 1 = b.toNat := by
          rw [binaryDigit_ofBits]; rfl
        have h0 : binaryDigit (ofBits [b0, b]) 0 = b0.toNat := by
          rw [binaryDigit_ofBits]; rfl
        rw [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, h1, h0]
        cases b0 <;> cases b <;> decide
      · have hlen : 2 ≤ (b0 :: b1 :: tl').length := by simp
        rw [TauCeti.DFAO.eval_append_singleton, ih hlen, alpha3DFAO_step_steady,
          ofBits_append_singleton, List.length_append, List.length_singleton,
          alpha3State_append_bit hlen (ofBits_lt_two_pow _)]

/-- Full correctness of `alpha3DFAO` on every LSB-first binary word `w : List Bool`. -/
theorem alpha3DFAO_output_eval (w : List Bool) :
    alpha3DFAO.output (alpha3DFAO.eval w) = decide (Odd (alpha3 (ofBits w))) := by
  rcases w with _ | ⟨b0, tl⟩
  · rw [TauCeti.DFAO.eval_nil, alpha3DFAO_start, alpha3DFAO_output_init, ofBits_nil, alpha3_zero]
    decide
  · rcases tl with _ | ⟨b1, tl'⟩
    · have hev : alpha3DFAO.output (alpha3DFAO.eval [b0]) = false := by
        rw [TauCeti.DFAO.eval_singleton, alpha3DFAO_start, alpha3DFAO_step_init,
          alpha3DFAO_output_afterOne]
      have hlt : ofBits [b0] < 2 ^ 1 := by
        have := ofBits_lt_two_pow [b0]; simpa using this
      have h0 : alpha3 (ofBits [b0]) = 0 := by
        rw [alpha3_eq_card_filter_range hlt]
        cases b0 <;> simp [ofBits, threeBitWindow_eq_div_mod_eight]
      rw [hev, h0]; decide
    · have hlen : 2 ≤ (b0 :: b1 :: tl').length := by simp
      rw [alpha3DFAO_eval_of_two_le_length _ hlen, alpha3DFAO_output_steady]
      rfl

/-! ### Section 3.3: Automaton for the parity of $\alpha_5$ -/

/-- Steady-state transition function for the 8-state $\alpha_5$-parity automaton (Section 3.3). -/
def alpha5SteadyStep (s : WindowState) (b : Bool) : WindowState :=
  match b with
  | false => ⟨s.parity, false, s.last⟩
  | true => ⟨xor s.parity (xor s.last s.prev), true, s.last⟩

/-- Defining formula for `alpha5SteadyStep`. -/
theorem alpha5SteadyStep_def (s : WindowState) (b : Bool) :
    alpha5SteadyStep s b =
      match b with
      | false => ⟨s.parity, false, s.last⟩
      | true => ⟨xor s.parity (xor s.last s.prev), true, s.last⟩ := by rfl

/-- Transition on input `0` (`false`): $(t_{x,y,z}, 0) \to t_{x,0,y}$ (line 389). -/
@[simp] theorem alpha5SteadyStep_false (x y z : Bool) :
    alpha5SteadyStep ⟨x, y, z⟩ false = ⟨x, false, y⟩ := by rfl

/-- Verbatim verification of all eight `1`-transitions (`true`) of the $\alpha_5$-parity automaton
from Section 3.3 (lines 395–402). -/
theorem alpha5SteadyStep_true_table :
    alpha5SteadyStep ⟨false, false, false⟩ true = ⟨false, true, false⟩ ∧
    alpha5SteadyStep ⟨false, false, true⟩ true = ⟨true, true, false⟩ ∧
    alpha5SteadyStep ⟨false, true, false⟩ true = ⟨true, true, true⟩ ∧
    alpha5SteadyStep ⟨false, true, true⟩ true = ⟨false, true, true⟩ ∧
    alpha5SteadyStep ⟨true, false, false⟩ true = ⟨true, true, false⟩ ∧
    alpha5SteadyStep ⟨true, false, true⟩ true = ⟨false, true, false⟩ ∧
    alpha5SteadyStep ⟨true, true, false⟩ true = ⟨false, true, true⟩ ∧
    alpha5SteadyStep ⟨true, true, true⟩ true = ⟨true, true, true⟩ := by
  decide

private noncomputable def alpha5State (n L : ℕ) : WindowState :=
  ⟨decide (Odd (alpha5 n)), decide (binaryDigit n (L - 1) = 1),
    decide (binaryDigit n (L - 2) = 1)⟩

private lemma alpha5_step_bool (x y z : Bool) :
    decide (((if decide (z.toNat + 2 * y.toNat + 4 * x.toNat = 5 ∨
          z.toNat + 2 * y.toNat + 4 * x.toNat = 6) then 1 else 0) +
        (if decide (y.toNat + 2 * x.toNat = 5 ∨ y.toNat + 2 * x.toNat = 6) then 1 else 0) +
        (if decide (x.toNat = 5 ∨ x.toNat = 6) then 1 else 0)) % 2 ≠
      ((if decide (z.toNat + 2 * y.toNat = 5 ∨ z.toNat + 2 * y.toNat = 6) then 1 else 0) +
        (if decide (y.toNat = 5 ∨ y.toNat = 6) then 1 else 0) +
        (if decide (0 = 5 ∨ 0 = 6) then 1 else 0)) % 2) =
    if x then xor y z else false := by
  cases x <;> cases y <;> cases z <;> decide

private lemma alpha5State_append_bit {n L : ℕ} (hL : 2 ≤ L) (hn : n < 2 ^ L) (b : Bool) :
    alpha5State (n + b.toNat * 2 ^ L) (L + 1) = alpha5SteadyStep (alpha5State n L) b := by
  set m := n + b.toNat * 2 ^ L
  have hm : m < 2 ^ (L + 1) := by
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have hle : b.toNat * 2 ^ L ≤ 2 ^ L := by simpa using Nat.mul_le_mul_right (2 ^ L) hb
    rw [pow_succ]; omega
  have hn1 : n < 2 ^ (L + 1) := lt_of_lt_of_le hn (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ L))
  have hodd := odd_card_filter_append_bit (fun w ↦ decide (w = 5 ∨ w = 6)) hL hn b
  dsimp only at hodd
  rw [alpha5_step_bool] at hodd
  have hpar : decide (Odd (alpha5 m)) =
      if b then xor (decide (Odd (alpha5 n)))
        (xor (decide (binaryDigit n (L - 1) = 1)) (decide (binaryDigit n (L - 2) = 1)))
      else decide (Odd (alpha5 n)) := by
    rw [alpha5_eq_card_filter_range hm, alpha5_eq_card_filter_range hn1]
    have hfilt : ∀ x, ((Finset.range (L + 1)).filter
          (fun k ↦ threeBitWindow x k ∈ ({5, 6} : Finset ℕ))).card =
        ((Finset.range (L + 1)).filter
          (fun k ↦ decide (threeBitWindow x k = 5 ∨ threeBitWindow x k = 6) = true)).card := by
      intro x
      congr 1
      ext k
      simp [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rw [hfilt m, hfilt n, hodd]
    cases b <;> simp
  have hlast : decide (binaryDigit m L = 1) = b := by
    rw [binaryDigit_add_bit_pow_eq hn b]; cases b <;> rfl
  have hprev : decide (binaryDigit m (L - 1) = 1) = decide (binaryDigit n (L - 1) = 1) := by
    rw [binaryDigit_add_bit_pow_lt (by omega) b]
  ext
  · cases b <;> simpa [alpha5State, alpha5SteadyStep] using hpar
  · cases b <;> simpa [alpha5State, alpha5SteadyStep] using hlast
  · cases b <;> simpa [alpha5State, alpha5SteadyStep] using hprev

/-- Full 11-state `TauCeti.DFAO` computing the parity of $\alpha_5(\mathrm{ofBits}\;w)$ for all
LSB-first binary words `w : List Bool`. -/
def alpha5DFAO : TauCeti.DFAO Bool WindowStartupState Bool where
  step s b :=
    match s with
    | .init => .afterOne b
    | .afterOne b0 => .steady ⟨false, b, b0⟩
    | .steady w => .steady (alpha5SteadyStep w b)
  start := .init
  output s :=
    match s with
    | .init => false
    | .afterOne _ => false
    | .steady w => w.parity

/-- Defining formula for `alpha5DFAO`. -/
theorem alpha5DFAO_def :
    alpha5DFAO =
      { step := fun s b ↦
          match s with
          | .init => .afterOne b
          | .afterOne b0 => .steady ⟨false, b, b0⟩
          | .steady w => .steady (alpha5SteadyStep w b)
        start := .init
        output := fun s ↦
          match s with
          | .init => false
          | .afterOne _ => false
          | .steady w => w.parity } := by rfl

@[simp] theorem alpha5DFAO_start : alpha5DFAO.start = .init := by rfl

@[simp] theorem alpha5DFAO_step_init (b : Bool) : alpha5DFAO.step .init b = .afterOne b := by rfl

@[simp] theorem alpha5DFAO_step_afterOne (b0 b : Bool) :
    alpha5DFAO.step (.afterOne b0) b = .steady ⟨false, b, b0⟩ := by rfl

@[simp] theorem alpha5DFAO_step_steady (w : WindowState) (b : Bool) :
    alpha5DFAO.step (.steady w) b = .steady (alpha5SteadyStep w b) := by rfl

@[simp] theorem alpha5DFAO_output_init : alpha5DFAO.output .init = false := by rfl

@[simp] theorem alpha5DFAO_output_afterOne (b0 : Bool) :
    alpha5DFAO.output (.afterOne b0) = false := by rfl

@[simp] theorem alpha5DFAO_output_steady (w : WindowState) :
    alpha5DFAO.output (.steady w) = w.parity := by rfl

private lemma alpha5DFAO_eval_pair (b0 b1 : Bool) :
    alpha5DFAO.eval [b0, b1] = .steady ⟨false, b1, b0⟩ := by
  rw [TauCeti.DFAO.eval_cons, alpha5DFAO_start, alpha5DFAO_step_init,
    TauCeti.DFAO.evalFrom_singleton, alpha5DFAO_step_afterOne]

private lemma alpha5_pair (b0 b1 : Bool) : alpha5 (ofBits [b0, b1]) = 0 := by
  have hlt : ofBits [b0, b1] < 2 ^ 2 := by
    have := ofBits_lt_two_pow [b0, b1]; simpa using this
  rw [alpha5_eq_card_filter_range hlt]
  cases b0 <;> cases b1 <;>
    simp only [ofBits_cons, ofBits_nil, Bool.toNat_false, Bool.toNat_true,
      threeBitWindow_eq_div_mod_eight] <;> decide

private lemma alpha5DFAO_eval_of_two_le_length (w : List Bool) :
    2 ≤ w.length → alpha5DFAO.eval w = .steady (alpha5State (ofBits w) w.length) := by
  induction w using List.reverseRecOn with
  | nil => intro hw; simp at hw
  | append_singleton init b ih =>
    intro hw
    rcases init with _ | ⟨b0, tl⟩
    · simp at hw
    · rcases tl with _ | ⟨b1, tl'⟩
      · rw [List.singleton_append, alpha5DFAO_eval_pair]
        congr 1
        have hlen2 : ([b0, b] : List Bool).length = 2 := rfl
        rw [alpha5State, hlen2, alpha5_pair]
        have h1 : binaryDigit (ofBits [b0, b]) 1 = b.toNat := by
          rw [binaryDigit_ofBits]; rfl
        have h0 : binaryDigit (ofBits [b0, b]) 0 = b0.toNat := by
          rw [binaryDigit_ofBits]; rfl
        rw [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, h1, h0]
        cases b0 <;> cases b <;> decide
      · have hlen : 2 ≤ (b0 :: b1 :: tl').length := by simp
        rw [TauCeti.DFAO.eval_append_singleton, ih hlen, alpha5DFAO_step_steady,
          ofBits_append_singleton, List.length_append, List.length_singleton,
          alpha5State_append_bit hlen (ofBits_lt_two_pow _)]

/-- Full correctness of `alpha5DFAO` on every LSB-first binary word `w : List Bool`. -/
theorem alpha5DFAO_output_eval (w : List Bool) :
    alpha5DFAO.output (alpha5DFAO.eval w) = decide (Odd (alpha5 (ofBits w))) := by
  rcases w with _ | ⟨b0, tl⟩
  · rw [TauCeti.DFAO.eval_nil, alpha5DFAO_start, alpha5DFAO_output_init, ofBits_nil, alpha5_zero]
    decide
  · rcases tl with _ | ⟨b1, tl'⟩
    · have hev : alpha5DFAO.output (alpha5DFAO.eval [b0]) = false := by
        rw [TauCeti.DFAO.eval_singleton, alpha5DFAO_start, alpha5DFAO_step_init,
          alpha5DFAO_output_afterOne]
      have hlt : ofBits [b0] < 2 ^ 1 := by
        have := ofBits_lt_two_pow [b0]; simpa using this
      have h0 : alpha5 (ofBits [b0]) = 0 := by
        rw [alpha5_eq_card_filter_range hlt]
        cases b0 <;> simp [ofBits, threeBitWindow_eq_div_mod_eight]
      rw [hev, h0]; decide
    · have hlen : 2 ≤ (b0 :: b1 :: tl').length := by simp
      rw [alpha5DFAO_eval_of_two_le_length _ hlen, alpha5DFAO_output_steady]
      rfl

end WindowAutomata

section ProductAutomatonAndRegularity

/-- Product DFAO from Section 3 combining `gammaDFAO`, `alpha3DFAO`, and `alpha5DFAO` to output
$2^{\nu_2(n!) \bmod 2} \cdot 3^{\alpha_3(n) \bmod 2} \cdot (-1)^{\alpha_5(n) \bmod 2} \in
\mathbb{Z}/8\mathbb{Z}$, which equals the $4$-free part of $n!$ modulo $8$. -/
def factorialModEightDFAO :
    TauCeti.DFAO Bool (GammaState × WindowStartupState × WindowStartupState) (ZMod 8) :=
  (gammaDFAO.prod (alpha3DFAO.prod alpha5DFAO)).mapOutput
    fun ⟨g, a3, a5⟩ ↦ (2 : ZMod 8) ^ g.toNat * (3 : ZMod 8) ^ a3.toNat * (-1 : ZMod 8) ^ a5.toNat

/-- Defining formula for `factorialModEightDFAO`. -/
theorem factorialModEightDFAO_def :
    factorialModEightDFAO =
      (gammaDFAO.prod (alpha3DFAO.prod alpha5DFAO)).mapOutput
        fun ⟨g, a3, a5⟩ ↦
          (2 : ZMod 8) ^ g.toNat * (3 : ZMod 8) ^ a3.toNat * (-1 : ZMod 8) ^ a5.toNat := by rfl

private lemma decide_odd_toNat (m : ℕ) : (decide (Odd m)).toNat = m % 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.odd_iff, h]

/-- Evaluating `factorialModEightDFAO` on any LSB-first word `w` outputs the $4$-free part of
`(ofBits w)!` modulo $8$. -/
theorem factorialModEightDFAO_output_eval (w : List Bool) :
    factorialModEightDFAO.output (factorialModEightDFAO.eval w) =
      (fourFreePart (ofBits w) : ZMod 8) := by
  rw [factorialModEightDFAO_def, TauCeti.DFAO.eval_mapOutput, TauCeti.DFAO.mapOutput_output,
    TauCeti.DFAO.eval_prod, TauCeti.DFAO.eval_prod,
    TauCeti.DFAO.prod_output, TauCeti.DFAO.prod_output,
    gammaDFAO_output_eval, alpha3DFAO_output_eval, alpha5DFAO_output_eval]
  dsimp only
  rw [decide_odd_toNat, decide_odd_toNat, decide_odd_toNat,
    ← fourFreePart_zmod_eight_eq_pow_mod_two]

/-- Evaluating `factorialModEightDFAO` on `toBits n` outputs the $4$-free part of `n!` modulo $8$.
-/
theorem factorialModEightDFAO_output_eval_toBits (n : ℕ) :
    factorialModEightDFAO.output (factorialModEightDFAO.eval (toBits n)) =
      (fourFreePart n : ZMod 8) := by
  rw [factorialModEightDFAO_output_eval, ofBits_toBits]

/-- Deterministic finite automaton accepting LSB-first words `w` such that `(ofBits w)!` is a
sum of three squares. -/
def factorialSumThreeSquaresDFA :
    DFA Bool (GammaState × WindowStartupState × WindowStartupState) :=
  factorialModEightDFAO.toDFA {z : ZMod 8 | z ≠ 7}

/-- Defining formula for `factorialSumThreeSquaresDFA`. -/
theorem factorialSumThreeSquaresDFA_def :
    factorialSumThreeSquaresDFA = factorialModEightDFAO.toDFA {z : ZMod 8 | z ≠ 7} := by rfl

/-- Deterministic finite automaton accepting LSB-first words `w` such that `(ofBits w)!` is not
a sum of three squares. -/
def factorialNotSumThreeSquaresDFA :
    DFA Bool (GammaState × WindowStartupState × WindowStartupState) :=
  factorialModEightDFAO.toDFA {7}

/-- Defining formula for `factorialNotSumThreeSquaresDFA`. -/
theorem factorialNotSumThreeSquaresDFA_def :
    factorialNotSumThreeSquaresDFA = factorialModEightDFAO.toDFA {7} := by rfl

private lemma fourFreePart_zmod_eight_eq_seven_iff (n : ℕ) :
    (fourFreePart n : ZMod 8) = 7 ↔ ¬ n.factorial.IsSumThreeSquares := by
  have hmod_iff : (fourFreePart n : ZMod 8) = 7 ↔ fourFreePart n % 8 = 7 := by
    rw [show (7 : ZMod 8) = ((7 : ℕ) : ZMod 8) by rfl, ZMod.natCast_eq_natCast_iff]
    rfl
  rw [hmod_iff, fourFreePart_mod_eight_eq_seven_iff, not_factorial_isSumThreeSquares_iff]

/-- `factorialSumThreeSquaresDFA` accepts `w` iff `(ofBits w)!` is a sum of three squares. -/
theorem mem_accepts_factorialSumThreeSquaresDFA (w : List Bool) :
    w ∈ factorialSumThreeSquaresDFA.accepts ↔ (ofBits w).factorial.IsSumThreeSquares := by
  rw [factorialSumThreeSquaresDFA_def, TauCeti.DFAO.mem_accepts_toDFA,
    factorialModEightDFAO_output_eval, Set.mem_ofPred_eq,
    ne_eq, fourFreePart_zmod_eight_eq_seven_iff, not_not]

/-- `factorialNotSumThreeSquaresDFA` accepts `w` iff `(ofBits w)!` is not a sum of three squares.
-/
theorem mem_accepts_factorialNotSumThreeSquaresDFA (w : List Bool) :
    w ∈ factorialNotSumThreeSquaresDFA.accepts ↔ ¬ (ofBits w).factorial.IsSumThreeSquares := by
  rw [factorialNotSumThreeSquaresDFA_def, TauCeti.DFAO.mem_accepts_toDFA,
    factorialModEightDFAO_output_eval, Set.mem_singleton_iff, fourFreePart_zmod_eight_eq_seven_iff]

/-- `factorialSumThreeSquaresDFA` accepts `toBits n` iff $n!$ is a sum of three integer squares. -/
theorem toBits_mem_accepts_factorialSumThreeSquaresDFA (n : ℕ) :
    toBits n ∈ factorialSumThreeSquaresDFA.accepts ↔
      ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n.factorial : ℤ) := by
  rw [mem_accepts_factorialSumThreeSquaresDFA, ofBits_toBits, Nat.isSumThreeSquares_iff_int]

/-- The language of LSB-first binary words whose decoded factorial is a sum of three squares is
regular. -/
theorem isRegular_factorialSumThreeSquares :
    Language.IsRegular {w : List Bool | (ofBits w).factorial.IsSumThreeSquares} :=
  Language.isRegular_iff.mpr ⟨_, inferInstance, factorialSumThreeSquaresDFA, by
    ext w
    exact mem_accepts_factorialSumThreeSquaresDFA w⟩

/-- The language of LSB-first binary words whose decoded factorial is not a sum of three squares
is regular. -/
theorem isRegular_factorialNotSumThreeSquares :
    Language.IsRegular {w : List Bool | ¬ (ofBits w).factorial.IsSumThreeSquares} :=
  Language.isRegular_iff.mpr ⟨_, inferInstance, factorialNotSumThreeSquaresDFA, by
    ext w
    exact mem_accepts_factorialNotSumThreeSquaresDFA w⟩

end ProductAutomatonAndRegularity

end Papers.arxiv_2101_01567
