module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Draper, "Evaluating NISQ Devices
   with Quadratic Nonresidues", arXiv:2110.09483, https://arxiv.org/abs/2110.09483. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Probability.ChiSquare
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2110_09483.FermatAmplification
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformSubset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Explicit 4-Qubit Circuit for `p = 17`, Reversibility Attack, and Chi-Square Test (Sections 8–11)

This module formalizes the explicit 4-qubit NISQ benchmark circuit for the Fermat prime
`p = F_2 = 17` from Section 8, the classical reversibility attack from Section 9, and the
Pearson chi-square uniformity test from Section 11 of Thomas G. Draper, *Evaluating NISQ Devices
with Quadratic Nonresidues* (`arXiv:2110.09483`).

## Main definitions

* `qnr17BitPoly`: the cubic Boolean polynomial `I_17(x)` (`main.tex:928`).
* `RevGate`, `evalRevCircuit`, `toffoliCount`, `boolDeriv1`, `HasDegLeTwo`: reversible
  `{NOT, CNOT, Toffoli}` circuits and algebraic-degree-`≤ 2` characterization.
* `qnr17IndicatorRevGates`, `qnr17IndicatorCircuit`, `qnr17Perm`: explicit 2-Toffoli, 3-CNOT,
  zero-ancilla indicator permutation computing `I_17` on wire `x_1` while preserving `x_0`.
* `phaseSqrtTGate`: the `√T` (`π / 16` rotation) gate `diag(1, exp(i π / 8))`.
* `CnotSqrtTOp`, `groverZeroFlip4Ops`, `groverZeroFlip4Circuit`: explicit 18-CNOT, 15-`√T`,
  nearest-neighbor, zero-ancilla 4-qubit Grover zero-phase-flip circuit (`main.tex:1026-1027`).
* `qnr17ReducedCircuit`: the reduced 4-qubit QNR17 circuit with forward-path removal
  (`main.tex:1050-1053`).
* `pearsonChiSquare`, `chiSquarePValue`: Pearson's uniformity test statistic and `χ²` tail
  `p`-value (`main.tex:1214-1216`).

## Main results

* `qnr17_truth_table`, `qnr17Indicator_eq_bitPoly`: exact Table 1 and cubic bit-polynomial
  characterization of `Q_17 = {3, 5, 6, 7, 10, 11, 12, 14}` (`main.tex:898-928`).
* `qnr17Indicator_two_le_toffoliCount`: any `{NOT, CNOT, Toffoli}` circuit (even with arbitrary
  zero-initialized ancillas) computing `I_17` requires at least 2 Toffoli gates (`main.tex:929`).
* `qnr17Perm_zero`, `qnr17Perm_one`: `qnr17IndicatorCircuit` achieves the 2-Toffoli optimum with
  zero ancillas while fixing `x_0`.
* `xor_two_eq_esymm`, `xor_three_eq_esymm`, `xor_four_eq_esymm`,
  `sum_all_nonzero_linear_combos_eq_esymm`, `prod_add_one_eq_esymm`, `eight_esymm_mod_sixteen`:
  elementary symmetric polynomial identities explaining the `√T` Grover decomposition
  (`main.tex:994-1021`).
* `phaseSqrtTGate_sq`, `eval_groverZeroFlip4Circuit`: `groverZeroFlip4Circuit` uses 18
  nearest-neighbor CNOTs and 15 `√T` gates and implements `|0000⟩ ↦ -|0000⟩` up to global phase.
* `eval_ofPerm_hadamardZero`: forward-path removal for any classical permutation on `|+⟩^{⊗ n}`
  (`main.tex:1050-1053`).
* `qnr17ReducedCircuit_measure_eq_uniform`: `qnr17ReducedCircuit` samples uniformly from `Q_17`.
* `inv_perm_uniform_of_balanced_coord`, `qnr17Perm_symm_uniform_qnr`: Section 9 reversibility
  attack (`main.tex:1096-1135`).
* `pearsonChiSquare_eq_mul_pmf_chiSquare`, `chiSquarePValue_mem_Icc`, `chiSquarePValue_antitone`:
  Section 11 uniformity chi-square test properties (`main.tex:1205-1220`).
-/

public section

namespace Papers.arxiv_2110_09483

open Cslib.Quantum Cslib.BitString Finset
open scoped ENNReal

/-! ### Section 8.1: Truth Table, Cubic Bit Polynomial, and 2-Toffoli Lower Bound for `I_17` -/

/-- Prime instance for `17 = F_2`. -/
private theorem prime_seventeen : Nat.Prime 17 := by
  simpa [fermatNumber_two] using fermatNumber_two_prime

/-- Section 8.1 (`main.tex:886`): every quadratic nonresidue modulo `17` in `[0, 17)` is `< 16`. -/
theorem qnr17_max_lt_16 {x : ℕ} (hx : x < 17) (hq : jacobiSym x 17 = -1) : x < 16 := by
  let _ : Fact (Nat.Prime 17) := ⟨prime_seventeen⟩
  rw [jacobiSym_eq_legendreSym] at hq
  exact lt_sub_one_of_qnr_of_mod_four_eq_one (p := 17) (by decide) hx hq

/-- Explicit set `Q_17 = {3, 5, 6, 7, 10, 11, 12, 14}` of quadratic nonresidues modulo `17`
(Table 1, `main.tex:885, 898-925`). -/
def qnr17Finset : Finset ℕ := {3, 5, 6, 7, 10, 11, 12, 14}

/-- Helper: `jacobiSym m 17 = -1` for `m < 16` iff `m ∈ {3, 5, 6, 7, 10, 11, 12, 14}`. -/
private theorem jacobiSym_17_eq_neg_one_iff {m : ℕ} (hm : m < 16) :
    jacobiSym m 17 = -1 ↔ m ∈ qnr17Finset := by
  let _ : Fact (Nat.Prime 17) := ⟨prime_seventeen⟩
  rw [jacobiSym_eq_legendreSym]
  by_cases hm0 : m = 0
  · subst hm0
    simp [legendreSym.at_zero, qnr17Finset]
  · rw [legendreSym.eq_neg_one_iff]
    have hdec : ∀ k : Fin 16, k.val ≠ 0 →
        ((¬ ∃ r : ZMod 17, ((k.val : ℤ) : ZMod 17) = r * r) ↔ k.val ∈ qnr17Finset) := by
      decide
    simpa [IsSquare] using hdec ⟨m, hm⟩ hm0

/-- Table 1 (`main.tex:898-925`): exact truth table of `qnrIndicator 17 4` on all 16 4-bit
inputs. -/
theorem qnr17_truth_table (x : Fin 4 → Bool) :
    qnrIndicator 17 4 x = true ↔ (equivFin 4 x).val ∈ qnr17Finset := by
  have hlt : (equivFin 4 x).val < 16 := (equivFin 4 x).isLt
  rw [qnrIndicator_of_lt (by omega : (equivFin 4 x).val < 17), decide_eq_true_eq]
  exact jacobiSym_17_eq_neg_one_iff hlt

/-- Section 8.1 (`main.tex:887`): `qnrIndicator 17 4` is a balanced 4-bit function (8 ones). -/
theorem qnr17_card :
    (Finset.univ.filter fun x : Fin 4 → Bool ↦ qnrIndicator 17 4 x = true).card = 8 := by
  let _ : Fact (Nat.Prime 17) := ⟨prime_seventeen⟩
  have h := card_qnr_bits (p := 17) (n := 4) (by decide) (by decide) (by decide)
  simpa using h

/-- Section 10 (`main.tex:1198`): both `|0000⟩` (`0`) and `|1111⟩` (`15`) are non-QNRs modulo `17`
(and `15` is a quadratic residue modulo `17`, since `7 ^ 2 ≡ 15 (mod 17)`). -/
theorem qnr17_zero_and_allOnes :
    qnrIndicator 17 4 (fun _ ↦ false) = false ∧
    qnrIndicator 17 4 (fun _ ↦ true) = false ∧
    jacobiSym 15 17 = 1 := by
  let _ : Fact (Nat.Prime 17) := ⟨prime_seventeen⟩
  have h0 : qnrIndicator 17 4 (fun _ ↦ false) = false := by
    rw [Bool.eq_false_iff, ne_eq, qnr17_truth_table]
    have hv : (equivFin 4 (fun _ ↦ false)).val = 0 := by decide
    rw [hv]; decide
  have h15 : qnrIndicator 17 4 (fun _ ↦ true) = false := by
    rw [Bool.eq_false_iff, ne_eq, qnr17_truth_table]
    have hv : (equivFin 4 (fun _ ↦ true)).val = 15 := by decide
    rw [hv]; decide
  have hleg15 : jacobiSym 15 17 = 1 := by
    rw [jacobiSym_eq_legendreSym]
    exact (legendreSym.eq_one_iff 17 (by decide)).2 ⟨7, by decide⟩
  exact ⟨h0, h15, hleg15⟩

/-- Section 8.1 (`main.tex:928`): the cubic bit polynomial for `I_17`:
`x₀x₁ ⊕ x₀x₂ ⊕ x₁x₂ ⊕ x₁x₃ ⊕ x₂x₃ ⊕ x₀x₁x₃`. -/
def qnr17BitPoly (x : Fin 4 → Bool) : Bool :=
  (x 0 && x 1) ^^ (x 0 && x 2) ^^ (x 1 && x 2) ^^
    (x 1 && x 3) ^^ (x 2 && x 3) ^^ (x 0 && x 1 && x 3)

/-- Section 8.1 (`main.tex:928`): `qnrIndicator 17 4` agrees with the cubic polynomial
`qnr17BitPoly` on all 16 four-bit inputs. -/
theorem qnr17Indicator_eq_bitPoly (x : Fin 4 → Bool) :
    qnrIndicator 17 4 x = qnr17BitPoly x := by
  apply Bool.eq_iff_iff.2
  rw [qnr17_truth_table]
  have hdec : ∀ y : Fin 4 → Bool,
      ((equivFin 4 y).val ∈ qnr17Finset) ↔ qnr17BitPoly y = true := by
    decide
  exact hdec x

/-! #### Reversible `{NOT, CNOT, Toffoli}` Circuits and the 2-Toffoli Lower Bound -/

/-- A reversible classical gate over `{NOT, CNOT, Toffoli}` on `n` wires. -/
inductive RevGate (n : ℕ) where
  /-- Single-qubit NOT gate on wire `t`. -/
  | not (t : Fin n)
  /-- Controlled-NOT gate with control `c` and target `t` (`c ≠ t`). -/
  | cnot (c t : Fin n) (h : c ≠ t)
  /-- Doubly-controlled-NOT (Toffoli) gate with controls `c₁, c₂` and target `t`. -/
  | toffoli (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (h₁₂ : c₁ ≠ c₂)

/-- Classical action of a `RevGate n` on a bitstring `x : Fin n → Bool`. -/
def RevGate.eval {n : ℕ} : RevGate n → (Fin n → Bool) → (Fin n → Bool)
  | .not t, x => Function.update x t (!x t)
  | .cnot c t _, x => Function.update x t (x t ^^ x c)
  | .toffoli c₁ c₂ t _ _ _, x => Function.update x t (x t ^^ (x c₁ && x c₂))

/-- Every `RevGate` is an involution on `Fin n → Bool`. -/
theorem RevGate.eval_involutive {n : ℕ} (g : RevGate n) : Function.Involutive g.eval := by
  intro x
  cases g with
  | not t =>
    funext i
    by_cases hi : i = t
    · subst hi; simp [RevGate.eval]
    · simp [RevGate.eval, hi]
  | cnot c t h =>
    funext i
    by_cases hi : i = t
    · subst hi; simp [RevGate.eval, h]
    · simp [RevGate.eval, hi]
  | toffoli c₁ c₂ t h₁ h₂ _ =>
    funext i
    by_cases hi : i = t
    · subst hi; simp [RevGate.eval, h₁, h₂]
    · simp [RevGate.eval, hi]

/-- Classical action of a list of reversible gates applied left-to-right. -/
def evalRevCircuit {n : ℕ} : List (RevGate n) → (Fin n → Bool) → (Fin n → Bool)
  | [], x => x
  | g :: gs, x => evalRevCircuit gs (g.eval x)

/-- `evalRevCircuit` over list concatenation. -/
theorem evalRevCircuit_append {n : ℕ} (gs₁ gs₂ : List (RevGate n)) (x : Fin n → Bool) :
    evalRevCircuit (gs₁ ++ gs₂) x = evalRevCircuit gs₂ (evalRevCircuit gs₁ x) := by
  induction gs₁ generalizing x with
  | nil => rfl
  | cons g gs ih => simp [evalRevCircuit, ih]

/-- Reversing a `RevGate` list computes its exact classical inverse. -/
theorem evalRevCircuit_reverse_evalRevCircuit {n : ℕ} (gs : List (RevGate n))
    (x : Fin n → Bool) :
    evalRevCircuit gs.reverse (evalRevCircuit gs x) = x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons, evalRevCircuit_append, evalRevCircuit, ih]
    exact g.eval_involutive x

/-- `evalRevCircuit gs` after `evalRevCircuit gs.reverse` is also the identity. -/
theorem evalRevCircuit_evalRevCircuit_reverse {n : ℕ} (gs : List (RevGate n))
    (x : Fin n → Bool) :
    evalRevCircuit gs (evalRevCircuit gs.reverse x) = x := by
  simpa using evalRevCircuit_reverse_evalRevCircuit gs.reverse x

/-- Predicate indicating whether a `RevGate` is a Toffoli gate. -/
def RevGate.isToffoli {n : ℕ} : RevGate n → Bool
  | .toffoli _ _ _ _ _ _ => true
  | _ => false

/-- Number of Toffoli gates in a reversible circuit `gs : List (RevGate n)`. -/
def toffoliCount {n : ℕ} (gs : List (RevGate n)) : ℕ :=
  (gs.filter RevGate.isToffoli).length

/-- First-order discrete directional derivative along coordinate `i` over `𝔽₂`. -/
def boolDeriv1 {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  f x ^^ f (Function.update x i (!x i))

/-- A Boolean function on `Fin n → Bool` is affine (algebraic degree `≤ 1` over `𝔽₂`) if every
first-order discrete derivative is constant. -/
def IsBoolAffine {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (i : Fin n) (x y : Fin n → Bool), boolDeriv1 i f x = boolDeriv1 i f y

/-- A Boolean function on `Fin n → Bool` has algebraic degree `≤ 2` over `𝔽₂` if every third-order
discrete derivative vanishes identically. -/
def HasDegLeTwo {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (i j k : Fin n) (x : Fin n → Bool),
    boolDeriv1 i (boolDeriv1 j (boolDeriv1 k f)) x = false

private theorem boolDeriv1_const {n : ℕ} (i : Fin n) (c : Bool) (x : Fin n → Bool) :
    boolDeriv1 i (fun _ ↦ c) x = false := by
  simp [boolDeriv1]

private theorem boolDeriv1_not {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    boolDeriv1 i (fun y ↦ !f y) x = boolDeriv1 i f x := by
  simp only [boolDeriv1]
  cases f x <;> cases f (Function.update x i (!x i)) <;> rfl

private theorem boolDeriv1_xor {n : ℕ} (i : Fin n) (f g : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    boolDeriv1 i (fun y ↦ f y ^^ g y) x = (boolDeriv1 i f x ^^ boolDeriv1 i g x) := by
  simp only [boolDeriv1]
  cases f x <;> cases g x <;> cases f (Function.update x i (!x i)) <;>
    cases g (Function.update x i (!x i)) <;> rfl

private theorem isBoolAffine_coord {n : ℕ} (j : Fin n) :
    IsBoolAffine (fun x : Fin n → Bool ↦ x j) := by
  intro i x y
  simp only [boolDeriv1]
  by_cases hij : j = i
  · subst hij
    simp only [Function.update_self]
    cases x j <;> cases y j <;> rfl
  · simp [hij]

private theorem isBoolAffine_const {n : ℕ} (c : Bool) :
    IsBoolAffine (fun _ : Fin n → Bool ↦ c) := by
  intro i x y
  simp [boolDeriv1]

private theorem isBoolAffine_not {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsBoolAffine f) :
    IsBoolAffine (fun x ↦ !f x) := by
  intro i x y
  rw [boolDeriv1_not, boolDeriv1_not]
  exact hf i x y

private theorem isBoolAffine_xor {n : ℕ} {f g : (Fin n → Bool) → Bool}
    (hf : IsBoolAffine f) (hg : IsBoolAffine g) :
    IsBoolAffine (fun x ↦ f x ^^ g x) := by
  intro i x y
  rw [boolDeriv1_xor, boolDeriv1_xor, hf i x y, hg i x y]

private theorem hasDegLeTwo_of_isBoolAffine {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsBoolAffine f) : HasDegLeTwo f := by
  intro i j k x
  have hc : boolDeriv1 k f = fun _ ↦ boolDeriv1 k f x := funext fun y ↦ hf k y x
  rw [hc]
  have hc2 : boolDeriv1 j (fun _ ↦ boolDeriv1 k f x) = fun _ ↦ false :=
    funext fun y ↦ boolDeriv1_const j _ y
  rw [hc2]
  exact boolDeriv1_const i false x

private theorem hasDegLeTwo_not {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : HasDegLeTwo f) :
    HasDegLeTwo (fun x ↦ !f x) := by
  intro i j k x
  have h1 : boolDeriv1 k (fun y ↦ !f y) = boolDeriv1 k f := funext (boolDeriv1_not k f)
  rw [h1]
  exact hf i j k x

private theorem hasDegLeTwo_xor {n : ℕ} {f g : (Fin n → Bool) → Bool}
    (hf : HasDegLeTwo f) (hg : HasDegLeTwo g) :
    HasDegLeTwo (fun x ↦ f x ^^ g x) := by
  intro i j k x
  have h1 : boolDeriv1 k (fun y ↦ f y ^^ g y) = fun y ↦ boolDeriv1 k f y ^^ boolDeriv1 k g y :=
    funext (boolDeriv1_xor k f g)
  have h2 : boolDeriv1 j (fun y ↦ boolDeriv1 k f y ^^ boolDeriv1 k g y) =
      fun y ↦ boolDeriv1 j (boolDeriv1 k f) y ^^ boolDeriv1 j (boolDeriv1 k g) y :=
    funext (boolDeriv1_xor j _ _)
  rw [h1, h2, boolDeriv1_xor, hf i j k x, hg i j k x]
  rfl

private theorem hasDegLeTwo_and_of_isBoolAffine {n : ℕ} {f g : (Fin n → Bool) → Bool}
    (hf : IsBoolAffine f) (hg : IsBoolAffine g) :
    HasDegLeTwo (fun x ↦ f x && g x) := by
  intro i j k x
  let df : Bool := boolDeriv1 k f (fun _ ↦ false)
  let dg : Bool := boolDeriv1 k g (fun _ ↦ false)
  have hderiv : boolDeriv1 k (fun y ↦ f y && g y) =
      fun y ↦ (f y && dg) ^^ (df && g y) ^^ (df && dg) := by
    funext y
    have hfy : f (Function.update y k (!y k)) = (f y ^^ df) := by
      have h : (f y ^^ f (Function.update y k (!y k))) = df := hf k y (fun _ ↦ false)
      rw [← h]
      cases f y <;> cases f (Function.update y k (!y k)) <;> rfl
    have hgy : g (Function.update y k (!y k)) = (g y ^^ dg) := by
      have h : (g y ^^ g (Function.update y k (!y k))) = dg := hg k y (fun _ ↦ false)
      rw [← h]
      cases g y <;> cases g (Function.update y k (!y k)) <;> rfl
    simp only [boolDeriv1, hfy, hgy]
    cases f y <;> cases g y <;> cases df <;> cases dg <;> rfl
  have haff1 : IsBoolAffine (fun y ↦ f y && dg) := by
    cases dg
    · simpa using isBoolAffine_const false
    · simpa using hf
  have haff2 : IsBoolAffine (fun y ↦ df && g y) := by
    cases df
    · simpa using isBoolAffine_const false
    · simpa using hg
  have haff : IsBoolAffine (boolDeriv1 k (fun y ↦ f y && g y)) := by
    rw [hderiv]
    exact isBoolAffine_xor (isBoolAffine_xor haff1 haff2) (isBoolAffine_const _)
  have hc : boolDeriv1 j (boolDeriv1 k (fun y ↦ f y && g y)) =
      fun _ ↦ boolDeriv1 j (boolDeriv1 k (fun y ↦ f y && g y)) x :=
    funext fun y ↦ haff j y x
  rw [hc]
  exact boolDeriv1_const i _ x

/-- Any `{NOT, CNOT}` circuit (zero Toffolis) preserves wire affineness. -/
private theorem isBoolAffine_evalRevCircuit_of_zero {n : ℕ} {gs : List (RevGate n)}
    (h0 : toffoliCount gs = 0) {φ : (Fin n → Bool) → (Fin n → Bool)}
    (hφ : ∀ j, IsBoolAffine (fun x ↦ φ x j)) (j : Fin n) :
    IsBoolAffine (fun x ↦ evalRevCircuit gs (φ x) j) := by
  induction gs generalizing φ with
  | nil => exact hφ j
  | cons g gs ih =>
    cases g with
    | not t =>
      have h0' : toffoliCount gs = 0 := by simpa [toffoliCount, RevGate.isToffoli] using h0
      refine ih h0' (fun w ↦ ?_)
      by_cases hw : w = t
      · subst hw
        simpa [RevGate.eval] using isBoolAffine_not (hφ w)
      · simpa [RevGate.eval, hw] using hφ w
    | cnot c t hct =>
      have h0' : toffoliCount gs = 0 := by simpa [toffoliCount, RevGate.isToffoli] using h0
      refine ih h0' (fun w ↦ ?_)
      by_cases hw : w = t
      · subst hw
        simpa [RevGate.eval] using isBoolAffine_xor (hφ w) (hφ c)
      · simpa [RevGate.eval, hw] using hφ w
    | toffoli c₁ c₂ t h₁ h₂ h₁₂ =>
      simp [toffoliCount, RevGate.isToffoli] at h0

/-- Any `{NOT, CNOT}` circuit preserves algebraic degree `≤ 2` on every wire. -/
private theorem hasDegLeTwo_evalRevCircuit_of_zero {n : ℕ} {gs : List (RevGate n)}
    (h0 : toffoliCount gs = 0) {φ : (Fin n → Bool) → (Fin n → Bool)}
    (hφ : ∀ j, HasDegLeTwo (fun x ↦ φ x j)) (j : Fin n) :
    HasDegLeTwo (fun x ↦ evalRevCircuit gs (φ x) j) := by
  induction gs generalizing φ with
  | nil => exact hφ j
  | cons g gs ih =>
    cases g with
    | not t =>
      have h0' : toffoliCount gs = 0 := by simpa [toffoliCount, RevGate.isToffoli] using h0
      refine ih h0' (fun w ↦ ?_)
      by_cases hw : w = t
      · subst hw
        simpa [RevGate.eval] using hasDegLeTwo_not (hφ w)
      · simpa [RevGate.eval, hw] using hφ w
    | cnot c t hct =>
      have h0' : toffoliCount gs = 0 := by simpa [toffoliCount, RevGate.isToffoli] using h0
      refine ih h0' (fun w ↦ ?_)
      by_cases hw : w = t
      · subst hw
        simpa [RevGate.eval] using hasDegLeTwo_xor (hφ w) (hφ c)
      · simpa [RevGate.eval, hw] using hφ w
    | toffoli c₁ c₂ t h₁ h₂ h₁₂ =>
      simp [toffoliCount, RevGate.isToffoli] at h0

/-- Any `{NOT, CNOT, Toffoli}` circuit with at most one Toffoli gate outputs only functions of
algebraic degree `≤ 2` on every wire (from any affine input initialization, including arbitrary
constant ancillas). -/
theorem hasDegLeTwo_evalRevCircuit_of_toffoliCount_le_one {n : ℕ} {gs : List (RevGate n)}
    (h1 : toffoliCount gs ≤ 1) {φ : (Fin n → Bool) → (Fin n → Bool)}
    (hφ : ∀ j, IsBoolAffine (fun x ↦ φ x j)) (j : Fin n) :
    HasDegLeTwo (fun x ↦ evalRevCircuit gs (φ x) j) := by
  induction gs generalizing φ with
  | nil => exact hasDegLeTwo_of_isBoolAffine (hφ j)
  | cons g gs ih =>
    cases g with
    | not t =>
      have h1' : toffoliCount gs ≤ 1 := by simpa [toffoliCount, RevGate.isToffoli] using h1
      refine ih h1' (fun w ↦ ?_)
      by_cases hw : w = t
      · subst hw; simpa [RevGate.eval] using isBoolAffine_not (hφ w)
      · simpa [RevGate.eval, hw] using hφ w
    | cnot c t hct =>
      have h1' : toffoliCount gs ≤ 1 := by simpa [toffoliCount, RevGate.isToffoli] using h1
      refine ih h1' (fun w ↦ ?_)
      by_cases hw : w = t
      · subst hw; simpa [RevGate.eval] using isBoolAffine_xor (hφ w) (hφ c)
      · simpa [RevGate.eval, hw] using hφ w
    | toffoli c₁ c₂ t h₁ h₂ h₁₂ =>
      have h0 : toffoliCount gs = 0 := by
        unfold toffoliCount at h1 ⊢
        simp only [List.filter_cons, RevGate.isToffoli, ↓reduceIte, List.length_cons] at h1
        omega
      refine hasDegLeTwo_evalRevCircuit_of_zero h0 (fun w ↦ ?_) j
      by_cases hw : w = t
      · subst hw
        simpa [RevGate.eval] using
          hasDegLeTwo_xor (hasDegLeTwo_of_isBoolAffine (hφ w))
            (hasDegLeTwo_and_of_isBoolAffine (hφ c₁) (hφ c₂))
      · simpa [RevGate.eval, hw] using hasDegLeTwo_of_isBoolAffine (hφ w)

/-- Section 8.1 (`main.tex:929-930`): because `I_17` contains the cubic monomial `x₀x₁x₃`, ANY
reversible `{NOT, CNOT, Toffoli}` circuit computing `I_17` on any output wire `j` (even with
`m ≥ 4` total wires and arbitrary constant ancilla initialization `anc`) requires **at least 2
Toffoli gates**. -/
theorem qnr17Indicator_two_le_toffoliCount {m : ℕ} (hm : 4 ≤ m) (gs : List (RevGate m))
    (anc : Fin m → Bool) (j : Fin m)
    (hcomp : ∀ x : Fin 4 → Bool,
      evalRevCircuit gs (fun i : Fin m ↦ if h : i.val < 4 then x ⟨i.val, h⟩ else anc i) j =
        qnrIndicator 17 4 x) :
    2 ≤ toffoliCount gs := by
  by_contra hlt
  have hle1 : toffoliCount gs ≤ 1 := by omega
  let init : (Fin m → Bool) → (Fin m → Bool) :=
    fun y i ↦ if i.val < 4 then y i else anc i
  have hinit_aff : ∀ w : Fin m, IsBoolAffine (fun y ↦ init y w) := by
    intro w
    by_cases hw : w.val < 4
    · simpa [init, hw] using isBoolAffine_coord w
    · simpa [init, hw] using isBoolAffine_const (anc w)
  have hdeg := hasDegLeTwo_evalRevCircuit_of_toffoliCount_le_one hle1 hinit_aff j
  let lift : Fin 4 → Fin m := fun a ↦ ⟨a.val, by omega⟩
  have hzero := hdeg (lift 0) (lift 1) (lift 3) (fun _ ↦ false)
  have heq_f : ∀ y : Fin m → Bool,
      evalRevCircuit gs (init y) j = qnr17BitPoly (fun k : Fin 4 ↦ y (lift k)) := by
    intro y
    rw [← qnr17Indicator_eq_bitPoly, ← hcomp (fun k : Fin 4 ↦ y (lift k))]
    congr 1
  have hupd : ∀ (y : Fin m → Bool) (a : Fin 4) (b : Bool),
      (fun k : Fin 4 ↦ Function.update y (lift a) b (lift k)) =
        Function.update (fun k : Fin 4 ↦ y (lift k)) a b := by
    intro y a b
    funext k
    by_cases hk : k = a
    · subst hk; simp
    · have hne : lift k ≠ lift a :=
        fun heq ↦ hk (Fin.ext (by simpa [lift] using congrArg Fin.val heq))
      simp [hk, hne]
  have hupd_apply : ∀ (y : Fin m → Bool) (a c : Fin 4) (b : Bool),
      Function.update y (lift a) b (lift c) = Function.update (fun k : Fin 4 ↦ y (lift k)) a b c :=
    fun y a c b ↦ congrFun (hupd y a b) c
  have hderiv_eq :
      boolDeriv1 (lift 0) (boolDeriv1 (lift 1) (boolDeriv1 (lift 3)
        (fun y ↦ evalRevCircuit gs (init y) j))) (fun _ ↦ false) =
      boolDeriv1 0 (boolDeriv1 1 (boolDeriv1 3 qnr17BitPoly)) (fun _ ↦ false) := by
    simp only [boolDeriv1, heq_f, hupd_apply]
  rw [hderiv_eq] at hzero
  have htrue : boolDeriv1 0 (boolDeriv1 1 (boolDeriv1 3 qnr17BitPoly)) (fun _ ↦ false) = true := by
    decide
  rw [htrue] at hzero
  exact Bool.noConfusion hzero

/-! #### Explicit 2-Toffoli, 3-CNOT, Zero-Ancilla Indicator Permutation Circuit -/

/-- Embedding of a single wire `t` in `Fin n`. -/
def singleEmb {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ t, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Embedding of 2 distinct wires `(a, b)` in `Fin n`. -/
def finPairEmb {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then a else b, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Embedding of 3 distinct wires `(a, b, c)` in `Fin n`. -/
def finTripleEmb {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then a else if i = 1 then b else c, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Realize a `RevGate n` as a `Cslib.Quantum.PlacedGate n`. -/
noncomputable def RevGate.toPlacedGate {n : ℕ} : RevGate n → PlacedGate n
  | .not t => ⟨1, Gate.not, singleEmb t⟩
  | .cnot c t h => ⟨2, Gate.cnot, finPairEmb c t h⟩
  | .toffoli c₁ c₂ t h₁ h₂ h₁₂ => ⟨3, Gate.toffoli, finTripleEmb c₁ c₂ t h₁₂ h₁ h₂⟩

/-- `RevGate.toPlacedGate` implements `RevGate.eval` on every computational basis state `ket x`. -/
theorem RevGate.eval_toPlacedGate_ket {n : ℕ} (g : RevGate n) (x : Fin n → Bool) :
    g.toPlacedGate.eval (ket x) = ket (g.eval x) := by
  cases g with
  | not t =>
    exact PlacedGate.eval_ofPerm_ket_of_update _ _ 0 (fun z ↦ !z 0) (fun z ↦ by
      funext i; rw [Subsingleton.elim i 0, Function.update_self]; rfl) x
  | cnot c t h =>
    exact PlacedGate.eval_ofPerm_ket_of_update _ _ 1 (fun z ↦ z 1 ^^ z 0) (fun _ ↦ rfl) x
  | toffoli c₁ c₂ t h₁ h₂ h₁₂ =>
    exact PlacedGate.eval_ofPerm_ket_of_update _ _ 2 (fun z ↦ z 2 ^^ (z 0 && z 1)) (fun _ ↦ rfl) x

/-- Realize a list of `RevGate n` as a `Cslib.Quantum.Circuit n`. -/
noncomputable def revCircuitToQuantum {n : ℕ} (gs : List (RevGate n)) : Circuit n :=
  gs.map RevGate.toPlacedGate

/-- Quantum evaluation of `revCircuitToQuantum gs` on `ket x` equals `ket (evalRevCircuit gs x)`. -/
theorem eval_revCircuitToQuantum_ket {n : ℕ} (gs : List (RevGate n)) (x : Fin n → Bool) :
    (revCircuitToQuantum gs).eval (ket x) = ket (evalRevCircuit gs x) := by
  induction gs generalizing x with
  | nil => simp [revCircuitToQuantum, evalRevCircuit]
  | cons g gs ih =>
    simp only [revCircuitToQuantum, List.map_cons, Circuit.eval_cons, RevGate.eval_toPlacedGate_ket,
      evalRevCircuit]
    exact ih (g.eval x)

/-- Section 8.1 (`main.tex:930-942`, Fig. 7): explicit 5-gate (2-Toffoli, 3-CNOT, zero-ancilla)
reversible circuit computing `I_17` on wire `1` while leaving the parity wire `0` untouched. -/
def qnr17IndicatorRevGates : List (RevGate 4) :=
  [ .toffoli 0 3 2 (by decide) (by decide) (by decide),
    .cnot 1 2 (by decide),
    .cnot 0 3 (by decide),
    .cnot 1 3 (by decide),
    .toffoli 2 3 1 (by decide) (by decide) (by decide) ]

/-- `qnr17IndicatorRevGates` uses exactly 2 Toffoli gates (matching the lower bound). -/
theorem qnr17IndicatorRevGates_toffoliCount :
    toffoliCount qnr17IndicatorRevGates = 2 := by
  decide

/-- The 4-qubit quantum circuit realizing `qnr17IndicatorRevGates`. -/
noncomputable def qnr17IndicatorCircuit : Circuit 4 :=
  revCircuitToQuantum qnr17IndicatorRevGates

/-- The 4-bit permutation realized by `qnr17IndicatorRevGates` (`main.tex:889, 937`). -/
def qnr17Perm : Equiv.Perm (Fin 4 → Bool) where
  toFun := evalRevCircuit qnr17IndicatorRevGates
  invFun := evalRevCircuit qnr17IndicatorRevGates.reverse
  left_inv := evalRevCircuit_reverse_evalRevCircuit qnr17IndicatorRevGates
  right_inv := evalRevCircuit_evalRevCircuit_reverse qnr17IndicatorRevGates

/-- Section 8.1 (`main.tex:941`): `qnr17Perm` leaves the parity wire `x_0` unchanged. -/
theorem qnr17Perm_zero (x : Fin 4 → Bool) : qnr17Perm x 0 = x 0 := by
  revert x
  decide

/-- Section 8.1 (`main.tex:889, 937`): `qnr17Perm` computes `qnrIndicator 17 4` on wire `x_1`. -/
theorem qnr17Perm_one (x : Fin 4 → Bool) : qnr17Perm x 1 = qnrIndicator 17 4 x := by
  rw [qnr17Indicator_eq_bitPoly]
  revert x
  decide

/-- Quantum evaluation of `qnr17IndicatorCircuit` on basis states `ket x`. -/
theorem eval_qnr17IndicatorCircuit_ket (x : Fin 4 → Bool) :
    qnr17IndicatorCircuit.eval (ket x) = ket (qnr17Perm x) :=
  eval_revCircuitToQuantum_ket qnr17IndicatorRevGates x

/-- Quantum evaluation of `qnr17IndicatorCircuit.reverse` on basis states `ket y`. -/
theorem eval_qnr17IndicatorCircuit_reverse_ket (y : Fin 4 → Bool) :
    Circuit.eval (qnr17IndicatorCircuit.reverse : Circuit 4) (ket y) = ket (qnr17Perm.symm y) := by
  have hrev : (qnr17IndicatorCircuit.reverse : Circuit 4) =
      revCircuitToQuantum qnr17IndicatorRevGates.reverse := by
    simp [qnr17IndicatorCircuit, revCircuitToQuantum, List.map_reverse]
  rw [hrev]
  exact eval_revCircuitToQuantum_ket qnr17IndicatorRevGates.reverse y

/-! ### Section 8.2: Symmetric Polynomials and Ancilla-Free 4-Qubit Grover Zero-Flip Gate -/

/-- Integer embedding `{false ↦ 0, true ↦ 1}` of Boolean variables (`main.tex:992`). -/
def boolToInt (b : Bool) : ℤ := if b then 1 else 0

/-- Elementary symmetric polynomial `σ_k` evaluated on a 4-bit vector `x : Fin 4 → Bool`
(`main.tex:970, 982-986`), via Mathlib's `Multiset.esymm`. -/
def esymm4 (x : Fin 4 → Bool) (k : ℕ) : ℤ :=
  (Finset.univ.val.map fun i : Fin 4 ↦ boolToInt (x i)).esymm k

/-- Linear combination (parity) `s · x = ⊕_{i : s i} x_i` over `𝔽₂`. -/
def bitParity4 (s x : Fin 4 → Bool) : Bool :=
  (s 0 && x 0) ^^ (s 1 && x 1) ^^ (s 2 && x 2) ^^ (s 3 && x 3)

/-- Section 8.2 (`main.tex:995`): `a ⊕ b = σ₁ - 2 σ₂` in `ℤ`. -/
theorem xor_two_eq_esymm (a b : Bool) :
    boolToInt (a ^^ b) =
      ({boolToInt a, boolToInt b} : Multiset ℤ).esymm 1 -
      2 * ({boolToInt a, boolToInt b} : Multiset ℤ).esymm 2 := by
  simp only [Multiset.insert_eq_cons]
  rw [Multiset.esymm_pair_one, Multiset.esymm_pair_two]
  cases a <;> cases b <;> decide

/-- Section 8.2 (`main.tex:996`): `a ⊕ b ⊕ c = σ₁ - 2 σ₂ + 4 σ₃` in `ℤ`. -/
theorem xor_three_eq_esymm (a b c : Bool) :
    boolToInt (a ^^ b ^^ c) =
      ({boolToInt a, boolToInt b, boolToInt c} : Multiset ℤ).esymm 1 -
      2 * ({boolToInt a, boolToInt b, boolToInt c} : Multiset ℤ).esymm 2 +
      4 * ({boolToInt a, boolToInt b, boolToInt c} : Multiset ℤ).esymm 3 := by
  simp only [Multiset.insert_eq_cons]
  have h1 : (boolToInt a ::ₘ boolToInt b ::ₘ {boolToInt c} : Multiset ℤ).esymm 1 =
      boolToInt a + boolToInt b + boolToInt c := by
    rw [Multiset.esymm_one]; simp [add_assoc]
  have h2 : (boolToInt a ::ₘ boolToInt b ::ₘ {boolToInt c} : Multiset ℤ).esymm 2 =
      boolToInt b * boolToInt c + boolToInt a * (boolToInt b + boolToInt c) := by
    rw [Multiset.esymm_cons, Multiset.esymm_pair_two, Multiset.esymm_pair_one]
  have h3 : (boolToInt a ::ₘ boolToInt b ::ₘ {boolToInt c} : Multiset ℤ).esymm 3 =
      boolToInt a * (boolToInt b * boolToInt c) := by
    rw [Multiset.esymm_cons, Multiset.esymm_of_card_lt (by simp), Multiset.esymm_pair_two,
      zero_add]
  rw [h1, h2, h3]
  cases a <;> cases b <;> cases c <;> decide

/-- Explicit expansion of `esymm4 x 1..4` in terms of `x 0, x 1, x 2, x 3`. -/
private theorem esymm4_values (x : Fin 4 → Bool) :
    esymm4 x 1 = boolToInt (x 0) + boolToInt (x 1) + boolToInt (x 2) + boolToInt (x 3) ∧
    esymm4 x 2 = boolToInt (x 0) * boolToInt (x 1) + boolToInt (x 0) * boolToInt (x 2) +
      boolToInt (x 0) * boolToInt (x 3) + boolToInt (x 1) * boolToInt (x 2) +
      boolToInt (x 1) * boolToInt (x 3) + boolToInt (x 2) * boolToInt (x 3) ∧
    esymm4 x 3 = boolToInt (x 0) * boolToInt (x 1) * boolToInt (x 2) +
      boolToInt (x 0) * boolToInt (x 1) * boolToInt (x 3) +
      boolToInt (x 0) * boolToInt (x 2) * boolToInt (x 3) +
      boolToInt (x 1) * boolToInt (x 2) * boolToInt (x 3) ∧
    esymm4 x 4 = boolToInt (x 0) * boolToInt (x 1) * boolToInt (x 2) * boolToInt (x 3) := by
  have huniv : (Finset.univ : Finset (Fin 4)).val =
      (0 : Fin 4) ::ₘ (1 : Fin 4) ::ₘ (2 : Fin 4) ::ₘ {(3 : Fin 4)} := by
    decide
  have hmap : ((Finset.univ : Finset (Fin 4)).val.map fun i ↦ boolToInt (x i)) =
      boolToInt (x 0) ::ₘ boolToInt (x 1) ::ₘ boolToInt (x 2) ::ₘ {boolToInt (x 3)} := by
    rw [huniv]
    simp
  unfold esymm4
  rw [hmap]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Multiset.esymm_one]; simp [add_assoc]
  · rw [Multiset.esymm_cons, Multiset.esymm_cons, Multiset.esymm_pair_two,
      Multiset.esymm_pair_one, Multiset.esymm_one]
    simp only [Multiset.sum_cons, Multiset.sum_singleton]
    ring
  · rw [Multiset.esymm_cons, Multiset.esymm_cons, Multiset.esymm_of_card_lt (by simp),
      Multiset.esymm_pair_two, Multiset.esymm_cons, Multiset.esymm_pair_two,
      Multiset.esymm_pair_one]
    ring
  · rw [Multiset.esymm_cons, Multiset.esymm_of_card_lt (by simp),
      Multiset.esymm_cons, Multiset.esymm_of_card_lt (by simp), Multiset.esymm_pair_two]
    ring

/-- Section 8.2 (`main.tex:997, 1007`): `x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ = σ₁ - 2 σ₂ + 4 σ₃ - 8 σ₄`. -/
theorem xor_four_eq_esymm (x : Fin 4 → Bool) :
    boolToInt (x 0 ^^ x 1 ^^ x 2 ^^ x 3) =
      esymm4 x 1 - 2 * esymm4 x 2 + 4 * esymm4 x 3 - 8 * esymm4 x 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := esymm4_values x
  rw [h1, h2, h3, h4]
  revert x
  decide

/-- Section 8.2 (`main.tex:1004-1008, 1011`): summing all 15 nonzero linear combinations
`bitParity4 s x` (stratified by Hamming weights 1, 2, 3, 4) yields
`8 * (σ₁ - σ₂ + σ₃ - σ₄)`. -/
theorem sum_all_nonzero_linear_combos_eq_esymm (x : Fin 4 → Bool) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin 4 → Bool ↦ s ≠ fun _ ↦ false),
      boolToInt (bitParity4 s x)) =
      8 * (esymm4 x 1 - esymm4 x 2 + esymm4 x 3 - esymm4 x 4) := by
  obtain ⟨h1, h2, h3, h4⟩ := esymm4_values x
  rw [h1, h2, h3, h4]
  revert x
  decide

/-- Section 8.2 (`main.tex:1016`): `∏ i, (x_i + 1) = 1 + σ₁ + σ₂ + σ₃ + σ₄`. -/
theorem prod_add_one_eq_esymm (x : Fin 4 → Bool) :
    (∏ i : Fin 4, (boolToInt (x i) + 1)) =
      1 + esymm4 x 1 + esymm4 x 2 + esymm4 x 3 + esymm4 x 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := esymm4_values x
  rw [h1, h2, h3, h4, Fin.prod_univ_four]
  ring

/-- Section 8.2 (`main.tex:1018`): `∏ i, (x_i + 1)` is odd iff `x = 0000`. -/
theorem prod_add_one_odd_iff (x : Fin 4 → Bool) :
    (∏ i : Fin 4, (boolToInt (x i) + 1)) % 2 = 1 ↔ x = fun _ ↦ false := by
  revert x
  decide

/-- Section 8.2 (`main.tex:1020-1021`): modulo `16`,
`8(σ₁ + σ₂ + σ₃ + σ₄) ≡ 8(σ₁ - σ₂ + σ₃ - σ₄) ≡ 8 · [x ≠ 0] (mod 16)`. -/
theorem eight_esymm_mod_sixteen (x : Fin 4 → Bool) :
    8 * (esymm4 x 1 + esymm4 x 2 + esymm4 x 3 + esymm4 x 4) ≡
      8 * (esymm4 x 1 - esymm4 x 2 + esymm4 x 3 - esymm4 x 4) [ZMOD 16] ∧
    8 * (esymm4 x 1 - esymm4 x 2 + esymm4 x 3 - esymm4 x 4) ≡
      (if x = fun _ ↦ false then (0 : ℤ) else 8) [ZMOD 16] := by
  obtain ⟨h1, h2, h3, h4⟩ := esymm4_values x
  rw [h1, h2, h3, h4]
  constructor <;> (revert x; decide)

/-! #### Explicit 18-CNOT, 15-`√T`, Nearest-Neighbor 4-Qubit Grover Zero-Flip Circuit -/

/-- The `√T` gate (`π / 16` rotation in Nielsen–Chuang convention, `main.tex:966, 1023`):
`diag(1, exp(i π / 8))`. -/
noncomputable def phaseSqrtTGate : Gate 1 :=
  diagPhaseGate (fun b : Fin 1 → Bool ↦ if b 0 then Complex.exp (Complex.I * (Real.pi / 8)) else 1)
    (fun b ↦ by
      split_ifs
      · simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using norm_exp_I_mul_real (Real.pi / 8)
      · simp)

/-- `phaseSqrtTGate ^ 2 = Gate.phaseT` (`main.tex:966`). -/
theorem phaseSqrtTGate_sq :
    (phaseSqrtTGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (phaseSqrtTGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  rw [Matrix.mul_apply, Gate.phaseT_apply]
  have hsum :
      (∑ z : Fin 1 → Bool,
        (phaseSqrtTGate : Matrix _ _ ℂ) y z * (phaseSqrtTGate : Matrix _ _ ℂ) z x) =
      (phaseSqrtTGate : Matrix _ _ ℂ) y y * (phaseSqrtTGate : Matrix _ _ ℂ) y x := by
    refine Finset.sum_eq_single y (fun z _ hzy ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [phaseSqrtTGate, diagPhaseGate_apply]
    simp [Ne.symm hzy]
  rw [hsum, phaseSqrtTGate, diagPhaseGate_apply, diagPhaseGate_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    cases h0 : y 0
    · simp
    · simp only [↓reduceIte, ← Complex.exp_add]
      congr 1
      ring
  · have h0 : y 0 ≠ x 0 := by
      intro h0
      apply hyx
      funext i; fin_cases i; exact h0
    simp [hyx, h0]

/-- Elementary operations for a 4-qubit CNOT + `√T` phase-polynomial circuit. -/
inductive CnotSqrtTOp where
  /-- Controlled-NOT gate from control `c` to target `t` (`c ≠ t`). -/
  | cnot (c t : Fin 4) (h : c ≠ t)
  /-- `√T` phase gate on wire `j`. -/
  | sqrtT (j : Fin 4)

/-- Nearest-neighbor predicate on the 4-qubit linear chain `0 — 1 — 2 — 3` (`main.tex:871`). -/
def CnotSqrtTOp.isNearestNeighbor : CnotSqrtTOp → Bool
  | .cnot c t _ => decide (c.val + 1 = t.val ∨ t.val + 1 = c.val)
  | .sqrtT _ => true

/-- Realize a `CnotSqrtTOp` as a `PlacedGate 4`. -/
noncomputable def CnotSqrtTOp.toPlacedGate : CnotSqrtTOp → PlacedGate 4
  | .cnot c t h => ⟨2, Gate.cnot, finPairEmb c t h⟩
  | .sqrtT j => ⟨1, phaseSqrtTGate, singleEmb j⟩

/-- Basis-state update of a single `CnotSqrtTOp`. -/
def CnotSqrtTOp.stepState : CnotSqrtTOp → (Fin 4 → Bool) → (Fin 4 → Bool)
  | .cnot c t _, x => Function.update x t (x t ^^ x c)
  | .sqrtT _, x => x

/-- Phase exponent (in multiples of `π / 8`) accumulated by a single `CnotSqrtTOp`. -/
def CnotSqrtTOp.stepPhase : CnotSqrtTOp → (Fin 4 → Bool) → ℕ
  | .cnot _ _ _, _ => 0
  | .sqrtT j, x => if x j then 1 else 0

/-- Symbolic execution of a `List CnotSqrtTOp` returning `(finalState, totalPhaseMultiple)`. -/
def runCnotSqrtTOps : List CnotSqrtTOp → (Fin 4 → Bool) → (Fin 4 → Bool) × ℕ
  | [], x => (x, 0)
  | op :: ops, x =>
    let res := runCnotSqrtTOps ops (op.stepState x)
    (res.1, op.stepPhase x + res.2)

/-- Quantum evaluation of a `List CnotSqrtTOp` on `ket x` matches `runCnotSqrtTOps`. -/
theorem eval_cnotSqrtTOps_ket (ops : List CnotSqrtTOp) (x : Fin 4 → Bool) :
    Circuit.eval (ops.map CnotSqrtTOp.toPlacedGate : Circuit 4) (ket x) =
      Complex.exp (Complex.I * (((runCnotSqrtTOps ops x).2 : ℕ) * (Real.pi / 8 : ℂ))) •
        ket (runCnotSqrtTOps ops x).1 := by
  induction ops generalizing x with
  | nil => simp [runCnotSqrtTOps]
  | cons op ops ih =>
    simp only [List.map_cons, Circuit.eval_cons, runCnotSqrtTOps]
    cases op with
    | cnot c t h =>
      have hact : (CnotSqrtTOp.cnot c t h).toPlacedGate.eval (ket x) =
          ket (Function.update x t (x t ^^ x c)) := by
        simpa [CnotSqrtTOp.toPlacedGate, RevGate.toPlacedGate, RevGate.eval] using
          RevGate.eval_toPlacedGate_ket (RevGate.cnot c t h) x
      rw [hact]
      simpa [CnotSqrtTOp.stepState, CnotSqrtTOp.stepPhase] using
        ih (Function.update x t (x t ^^ x c))
    | sqrtT j =>
      have hact : (CnotSqrtTOp.sqrtT j).toPlacedGate.eval (ket x) =
          (if x j then Complex.exp (Complex.I * (Real.pi / 8 : ℂ)) else 1) • ket x := by
        rw [CnotSqrtTOp.toPlacedGate, phaseSqrtTGate, eval_placed_diagPhaseGate_ket]
        rfl
      rw [hact, map_smul, ih x, smul_smul]
      congr 1
      cases hx : x j
      · simp [CnotSqrtTOp.stepState, CnotSqrtTOp.stepPhase, hx]
      · simp only [CnotSqrtTOp.stepState, CnotSqrtTOp.stepPhase, hx, ↓reduceIte,
          ← Complex.exp_add, Nat.cast_add, Nat.cast_one]
        congr 1
        ring

/-- Section 8.2 (`main.tex:1026-1027`, Fig. 9): explicit ancilla-free, **nearest-neighbor**
4-qubit Grover zero-phase-flip schedule using **18 CNOTs** and **15 `√T` gates**, visiting every
nonzero linear combination `s · x` (`s ∈ {1, ..., 15}`) exactly once and restoring all four wires
to `(x₀, x₁, x₂, x₃)`. -/
def groverZeroFlip4Ops : List CnotSqrtTOp :=
  [ .sqrtT 0, .sqrtT 1, .sqrtT 2, .sqrtT 3,
    .cnot 0 1 (by decide), .sqrtT 1,
    .cnot 2 1 (by decide), .sqrtT 1,
    .cnot 1 0 (by decide), .sqrtT 0,
    .cnot 3 2 (by decide), .sqrtT 2,
    .cnot 2 1 (by decide), .sqrtT 1,
    .cnot 0 1 (by decide), .sqrtT 1,
    .cnot 3 2 (by decide), .cnot 2 1 (by decide), .sqrtT 1,
    .cnot 1 0 (by decide), .sqrtT 0,
    .cnot 3 2 (by decide), .cnot 2 1 (by decide), .sqrtT 1,
    .cnot 0 1 (by decide), .sqrtT 1,
    .cnot 3 2 (by decide), .cnot 2 1 (by decide), .sqrtT 1,
    .cnot 1 0 (by decide), .cnot 3 2 (by decide), .cnot 2 1 (by decide), .cnot 3 2 (by decide) ]

/-- Every gate in `groverZeroFlip4Ops` satisfies the nearest-neighbor constraint
(`main.tex:871`). -/
theorem groverZeroFlip4Ops_nearestNeighbor :
    ∀ op ∈ groverZeroFlip4Ops, op.isNearestNeighbor = true := by
  decide

/-- `groverZeroFlip4Ops` uses exactly 18 nearest-neighbor CNOTs (`main.tex:1027`) and 15 `√T`
gates (`main.tex:1023`). -/
theorem groverZeroFlip4Ops_gate_counts :
    (groverZeroFlip4Ops.filter fun op ↦ match op with | .cnot _ _ _ => true | _ => false).length =
      18 ∧
    (groverZeroFlip4Ops.filter fun op ↦ match op with | .sqrtT _ => true | _ => false).length =
      15 := by
  decide

/-- The 4-qubit ancilla-free nearest-neighbor Grover zero-phase-flip quantum circuit. -/
noncomputable def groverZeroFlip4Circuit : Circuit 4 :=
  groverZeroFlip4Ops.map CnotSqrtTOp.toPlacedGate

/-- Symbolic verification of `groverZeroFlip4Ops` on all 16 four-bit basis states:
restores `x` and accumulates phase `0` on `0000` and `8` (`8 · π/8 = π`) on every `x ≠ 0000`. -/
private theorem runCnotSqrtTOps_groverZeroFlip4 (x : Fin 4 → Bool) :
    (runCnotSqrtTOps groverZeroFlip4Ops x).1 = x ∧
    (runCnotSqrtTOps groverZeroFlip4Ops x).2 = if x = fun _ ↦ false then 0 else 8 := by
  revert x
  decide

/-- Section 8.2 (`main.tex:1023`): `groverZeroFlip4Circuit` maps `|0000⟩ ↦ |0000⟩` and
`|x⟩ ↦ -|x⟩` for every `x ≠ 0000`. -/
theorem eval_groverZeroFlip4Circuit_ket (x : Fin 4 → Bool) :
    groverZeroFlip4Circuit.eval (ket x) =
      (if x = fun _ ↦ false then (1 : ℂ) else -1) • ket x := by
  rw [groverZeroFlip4Circuit, eval_cnotSqrtTOps_ket]
  obtain ⟨hst, hph⟩ := runCnotSqrtTOps_groverZeroFlip4 x
  rw [hst, hph]
  split_ifs
  · simp
  · have hpi : Complex.I * (((8 : ℕ) : ℂ) * (Real.pi / 8 : ℂ)) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_mul_I]

/-- Section 8.2 (`main.tex:1023`): `groverZeroFlip4Circuit` implements `zeroPhaseFlipGate 4` up
to the global phase `-1`. -/
theorem eval_groverZeroFlip4Circuit (ψ : Qubits 4) :
    groverZeroFlip4Circuit.eval ψ =
      -((fullPlacedGate (zeroPhaseFlipGate 4)).eval ψ) := by
  conv_lhs => rw [← sum_smul_ket ψ]
  conv_rhs => rw [← sum_smul_ket ψ]
  rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, eval_groverZeroFlip4Circuit_ket, eval_zeroPhaseFlipGate_ket,
    smul_smul, smul_smul, ← neg_smul]
  congr 1
  split_ifs <;> ring

/-! ### Section 8.3: Forward-Path Removal and Reduced 4-Qubit QNR17 Circuit -/

/-- Section 8.3 (`main.tex:1050-1053`): **Forward-path removal**. Any classical reversible
permutation `σ : Equiv.Perm (Fin n → Bool)` leaves the uniform superposition `H^{⊗ n}|0⟩`
(`|+⟩^{⊗ n}`) completely invariant. -/
theorem eval_ofPerm_hadamardZero (n : ℕ) (σ : Equiv.Perm (Fin n → Bool)) :
    (fullPlacedGate (Gate.ofPerm σ)).eval ((hadamardLayer n).eval (ket (fun _ ↦ false))) =
      (hadamardLayer n).eval (ket (fun _ ↦ false)) := by
  conv_lhs => rw [← sum_smul_ket ((hadamardLayer n).eval (ket (fun _ ↦ false)))]
  rw [map_sum]
  have hterm :
      (∑ x : Fin n → Bool,
        (fullPlacedGate (Gate.ofPerm σ)).eval
          (((hadamardLayer n).eval (ket (fun _ ↦ false))).ofLp x • ket x)) =
      ∑ x : Fin n → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n • ket (σ x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, eval_hadamardLayer_zero, eval_fullPlacedGate_ofPerm_ket]
  rw [hterm, Equiv.sum_comp σ (fun y ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n • ket y)]
  conv_rhs => rw [← sum_smul_ket ((hadamardLayer n).eval (ket (fun _ ↦ false)))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [eval_hadamardLayer_zero]

/-- In particular, the forward indicator permutation `qnr17IndicatorCircuit` fixes `|+⟩^{⊗ 4}`
(`main.tex:1050-1053`). -/
theorem eval_qnr17IndicatorCircuit_hadamardZero :
    qnr17IndicatorCircuit.eval ((hadamardLayer 4).eval (ket (fun _ ↦ false))) =
      (hadamardLayer 4).eval (ket (fun _ ↦ false)) := by
  have heq : qnr17IndicatorCircuit.eval ((hadamardLayer 4).eval (ket (fun _ ↦ false))) =
      (fullPlacedGate (Gate.ofPerm qnr17Perm)).eval
        ((hadamardLayer 4).eval (ket (fun _ ↦ false))) := by
    conv_lhs => rw [← sum_smul_ket ((hadamardLayer 4).eval (ket (fun _ ↦ false)))]
    conv_rhs => rw [← sum_smul_ket ((hadamardLayer 4).eval (ket (fun _ ↦ false)))]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, map_smul, eval_qnr17IndicatorCircuit_ket, eval_fullPlacedGate_ofPerm_ket]
  rw [heq, eval_ofPerm_hadamardZero]

/-- Phase layer `CZ(0, 1)` followed by `S(1)` on 4 qubits (`main.tex:942, 1053`). -/
noncomputable def qnr17PhaseLayer : Circuit 4 :=
  [ ⟨2, czGate, finPairEmb 0 1 (by decide)⟩,
    ⟨1, phaseSGate, singleEmb 1⟩ ]

/-- Section 8.3 (`main.tex:1053`, Fig. 10): the reduced 4-qubit QNR17 circuit with forward-path
removal and ancilla-free nearest-neighbor Grover diffusion:
`H^{⊗ 4} → CZ(0, 1) → S(1) → I_17⁻¹ → H^{⊗ 4} → GroverZeroFlip4 → H^{⊗ 4}`. -/
noncomputable def qnr17ReducedCircuit : Circuit 4 :=
  hadamardLayer 4 ++
    qnr17PhaseLayer ++
    qnr17IndicatorCircuit.reverse ++
    hadamardLayer 4 ++
    groverZeroFlip4Circuit ++
    hadamardLayer 4

/-- Action of `qnr17PhaseLayer` on a computational basis state `ket y`. -/
private theorem eval_qnr17PhaseLayer_ket (y : Fin 4 → Bool) :
    qnr17PhaseLayer.eval (ket y) =
      (if y 1 then (if y 0 then -Complex.I else Complex.I) else 1) • ket y := by
  simp only [qnr17PhaseLayer, Circuit.eval_cons, Circuit.eval_nil]
  rw [czGate_eq_diagPhaseGate, eval_placed_diagPhaseGate_ket, map_smul,
    eval_phaseSGate_ket, smul_smul]
  congr 1
  have h0 : (y ∘ finPairEmb 0 1 (by decide)) 0 = y 0 := rfl
  have h1 : (y ∘ finPairEmb 0 1 (by decide)) 1 = y 1 := rfl
  have hs : y (singleEmb 1 0) = y 1 := rfl
  rw [h0, h1, hs]
  cases y 0 <;> cases y 1 <;> simp

/-- Before Grover diffusion, `qnr17ReducedCircuit` prepares the exact state `qnrRotatedState 17 4`
despite omitting the forward indicator circuit `I_17`. -/
theorem qnr17Reduced_preDiffusion_eq :
    (hadamardLayer 4 ++ qnr17PhaseLayer ++ qnr17IndicatorCircuit.reverse).eval
        (ket (fun _ ↦ false)) =
      qnrRotatedState 17 4 := by
  have hθ : qnrRotationAngle 17 4 = Real.pi / 2 := by
    simpa [fermatNumber_two] using fermat_reduced_width_angle 2
  have hstate :
      (hadamardLayer 4 ++ qnr17PhaseLayer ++ qnr17IndicatorCircuit.reverse).eval
          (ket (fun _ ↦ false)) =
        ∑ y : Fin 4 → Bool,
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4 *
            (if y 1 then (if y 0 then -Complex.I else Complex.I) else 1)) •
              ket (qnr17Perm.symm y) := by
    rw [Circuit.eval_append, Circuit.eval_append]
    have hH : (hadamardLayer 4).eval (ket (fun _ ↦ false)) =
        ∑ y : Fin 4 → Bool, ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4) • ket y := by
      conv_lhs => rw [← sum_smul_ket ((hadamardLayer 4).eval (ket (fun _ ↦ false)))]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [eval_hadamardLayer_zero]
    rw [hH, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, eval_qnr17PhaseLayer_ket, map_smul, map_smul,
      eval_qnr17IndicatorCircuit_reverse_ket, smul_smul, mul_comm]
  rw [hstate]
  ext x
  rw [WithLp.ofLp_sum, Finset.sum_apply, qnrRotatedState_apply]
  rw [Finset.sum_eq_single (qnr17Perm x)]
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, ket_apply,
      ↓reduceIte, mul_one, qnr17Perm_one, qnr17Perm_zero]
    rw [mul_comm]
    congr 1
    have hl : lowBit x = x 0 := lowBit_of_pos (by decide : 0 < 4) x
    cases hq : qnrIndicator 17 4 x
    · simp [qnrPhaseFactor_of_false hq]
    · cases hx0 : x 0
      · rw [qnrPhaseFactor_of_true_false hq (by rw [hl, hx0]), hθ]
        simp only [↓reduceIte, Bool.false_eq_true, Complex.ofReal_div, Complex.ofReal_ofNat]
        rw [mul_comm Complex.I, Complex.exp_pi_div_two_mul_I]
      · rw [qnrPhaseFactor_of_true_true hq (by rw [hl, hx0]), hθ]
        simp only [↓reduceIte, Complex.ofReal_div, Complex.ofReal_ofNat]
        have hneg : -Complex.I * ((Real.pi : ℂ) / 2) = -(Real.pi / 2 * Complex.I) := by ring
        rw [hneg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  · intro y _ hne
    have hne' : x ≠ qnr17Perm.symm y := by
      intro heq
      apply hne
      rw [heq, Equiv.apply_symm_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, hne', ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Section 8.3 (`main.tex:1053`): running `qnr17ReducedCircuit` on `|0000⟩` produces the exact
same final quantum state as `qnrAmplifyCircuit 17 4` up to the global phase `-1`. -/
theorem qnr17ReducedCircuit_run_eq_neg :
    qnr17ReducedCircuit.run (fun _ ↦ false) =
      -((qnrAmplifyCircuit 17 4).run (fun _ ↦ false)) := by
  rw [Circuit.run, qnr17ReducedCircuit, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_append, qnr17Reduced_preDiffusion_eq, eval_groverZeroFlip4Circuit, map_neg,
    qnrAmplifyCircuit_run_eq, eval_groverDiffusion_eq]

/-- Section 8.3 (`main.tex:1053`): exact measurement probabilities of `qnr17ReducedCircuit` on
`|0000⟩` are `1 / 8` on each of the 8 QNRs modulo `17` and `0` on every non-QNR. -/
theorem qnr17ReducedCircuit_prob_apply (x : Fin 4 → Bool) :
    ‖(qnr17ReducedCircuit.run (fun _ ↦ false)).ofLp x‖ ^ 2 =
      if qnrIndicator 17 4 x then (1 / 8 : ℝ) else 0 := by
  let _ : Fact (Nat.Prime 17) := ⟨prime_seventeen⟩
  rw [qnr17ReducedCircuit_run_eq_neg]
  have hneg : ‖(-((qnrAmplifyCircuit 17 4).run (fun _ ↦ false))).ofLp x‖ =
      ‖((qnrAmplifyCircuit 17 4).run (fun _ ↦ false)).ofLp x‖ := by
    simp
  rw [hneg, qnrAmplify_prob_apply (p := 17) (n := 4)
    (by decide) (by decide) (by decide) (by decide)]
  norm_num

/-- Section 8.3 (`main.tex:1053`): measuring the output of `qnr17ReducedCircuit` yields the **exact
uniform distribution** over the 8 quadratic nonresidues modulo `17`. -/
theorem qnr17ReducedCircuit_measure_eq_uniform :
    Circuit.measure qnr17ReducedCircuit (fun _ ↦ false) =
      Cslib.Probability.PMF.uniformOfFinset
        (Finset.univ.filter fun x : Fin 4 → Bool ↦ qnrIndicator 17 4 x = true)
        (Finset.card_pos.mp (by rw [qnr17_card]; decide)) := by
  refine Cslib.Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const _
    (c := ENNReal.ofReal (1 / 8)) fun x ↦ ?_
  rw [Circuit.measure_apply, qnr17ReducedCircuit_prob_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

/-! ### Section 9: Classical Reversibility Attack on Indicator Permutations -/

/-- Section 9 (`main.tex:1098, 1135`): **General Reversibility Attack**.
For ANY `n`-bit permutation `σ` computing a balanced predicate `g` on output wire `j`, clamping
wire `j` to `true` and choosing the remaining `n - 1` bits uniformly, applying `σ.symm` ALWAYS
produces an element satisfying `g` and yields the exact uniform distribution over
`{x | g x = true}`. -/
theorem inv_perm_uniform_of_balanced_coord {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (j : Fin n) (g : (Fin n → Bool) → Bool) (hcoord : ∀ x, σ x j = g x) :
    (∀ y : Fin n → Bool, y j = true → g (σ.symm y) = true) ∧
    (Cslib.Probability.PMF.uniformOfFinset
        (Finset.univ.filter fun y : Fin n → Bool ↦ y j = true)
        (show (Finset.univ.filter fun y : Fin n → Bool ↦ y j = true).Nonempty from
          ⟨fun _ ↦ true, by simp⟩)).map σ.symm =
      Cslib.Probability.PMF.uniformOfFinset
        (Finset.univ.filter fun x : Fin n → Bool ↦ g x = true)
        (show (Finset.univ.filter fun x : Fin n → Bool ↦ g x = true).Nonempty from
          ⟨σ.symm (fun _ ↦ true), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hcoord, Equiv.apply_symm_apply]⟩) := by
  have halways : ∀ y : Fin n → Bool, y j = true → g (σ.symm y) = true := by
    intro y hy
    rw [← hcoord, Equiv.apply_symm_apply, hy]
  refine ⟨halways, ?_⟩
  let S : Finset (Fin n → Bool) := Finset.univ.filter fun y ↦ y j = true
  refine Cslib.Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const _
    (c := (S.card : ℝ≥0∞)⁻¹) fun x ↦ ?_
  rw [PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single (σ x)]
  · simp only [Equiv.symm_apply_apply, ↓reduceIte]
    rw [Cslib.Probability.PMF.uniformOfFinset_apply]
    simp [hcoord x, S]
  · intro y _ hne
    have hne' : x ≠ σ.symm y := by
      intro h; apply hne; rw [h, Equiv.apply_symm_apply]
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Section 9 (`main.tex:1098, 1134-1135`, Fig. 11): clamping wire `1` to `true` and feeding any
three bits `(a, b, c)` into the reversed indicator permutation `qnr17Perm.symm` classically
generates quadratic nonresidues modulo `17` with certainty and uniformly over `Q_17`. -/
theorem qnr17Perm_symm_uniform_qnr :
    (∀ y : Fin 4 → Bool, y 1 = true → qnrIndicator 17 4 (qnr17Perm.symm y) = true) ∧
    (Cslib.Probability.PMF.uniformOfFinset
        (Finset.univ.filter fun y : Fin 4 → Bool ↦ y 1 = true)
        (show (Finset.univ.filter fun y : Fin 4 → Bool ↦ y 1 = true).Nonempty from
          ⟨fun _ ↦ true, by simp⟩)).map qnr17Perm.symm =
      Cslib.Probability.PMF.uniformOfFinset
        (Finset.univ.filter fun x : Fin 4 → Bool ↦ qnrIndicator 17 4 x = true)
        (Finset.card_pos.mp (by rw [qnr17_card]; decide)) :=
  inv_perm_uniform_of_balanced_coord qnr17Perm 1 (qnrIndicator 17 4) qnr17Perm_one

/-! ### Section 11: Pearson Chi-Square Uniformity Test and `p`-Value -/

/-- Section 11 (`main.tex:1214`): Pearson chi-square statistic for `m` observed category counts
`O : Fin m → ℝ` against the uniform expectation `k / m` (`m = 8` for `Q_17`). -/
noncomputable def pearsonChiSquare {m : ℕ} (O : Fin m → ℝ) (k : ℝ) : ℝ :=
  ∑ i : Fin m, (O i - k / m) ^ 2 / (k / m)

/-- The Pearson chi-square statistic is nonnegative whenever `k > 0` and `m > 0`. -/
theorem pearsonChiSquare_nonneg {m : ℕ} (O : Fin m → ℝ) {k : ℝ} (hk : 0 < k) :
    0 ≤ pearsonChiSquare O k := by
  unfold pearsonChiSquare
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hm : m = 0
  · subst hm; exact Fin.elim0 i
  · have hden : 0 < k / (m : ℝ) := div_pos hk (Nat.cast_pos.2 (Nat.pos_of_ne_zero hm))
    exact div_nonneg (sq_nonneg _) hden.le

/-- The Pearson chi-square statistic vanishes iff every observed count equals the uniform
expectation `k / m` (`main.tex:1212-1214`). -/
theorem pearsonChiSquare_eq_zero_iff {m : ℕ} (hm : 0 < m) (O : Fin m → ℝ) {k : ℝ} (hk : 0 < k) :
    pearsonChiSquare O k = 0 ↔ ∀ i : Fin m, O i = k / m := by
  have hden : 0 < k / (m : ℝ) := div_pos hk (Nat.cast_pos.2 hm)
  unfold pearsonChiSquare
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ div_nonneg (sq_nonneg _) hden.le)]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    rw [div_eq_zero_iff] at hi
    rcases hi with hsq | hd
    · exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    · linarith
  · intro h i _
    rw [h i, sub_self, zero_pow (by norm_num), zero_div]

/-- Exact relation between Draper's Section 11 Pearson `χ²` statistic (`main.tex:1214`) and
`Cslib.Probability.PMF.chiSquare`: for nonnegative counts `O : Fin m → ℝ` summing to `k > 0`,
`pearsonChiSquare O k = k * PMF.chiSquare emp uniform`. -/
theorem pearsonChiSquare_eq_mul_pmf_chiSquare {m : ℕ} (hm : 0 < m) (O : Fin m → ℝ)
    (hO : ∀ i, 0 ≤ O i) {k : ℝ} (hk : 0 < k) (hsum : ∑ i : Fin m, O i = k) :
    let emp : PMF (Fin m) := ⟨fun i ↦ ENNReal.ofReal (O i / k), by
      have htsum : (∑ i : Fin m, ENNReal.ofReal (O i / k)) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (hO i) hk.le),
          ← Finset.sum_div, hsum, div_self hk.ne', ENNReal.ofReal_one]
      exact htsum ▸ hasSum_fintype _⟩
    let unif : PMF (Fin m) :=
      Cslib.Probability.PMF.uniformOfFinset Finset.univ
        (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
    pearsonChiSquare O k = k * Cslib.Probability.PMF.chiSquare emp unif := by
  dsimp only
  set emp : PMF (Fin m) := ⟨fun i ↦ ENNReal.ofReal (O i / k), _⟩
  set unif : PMF (Fin m) :=
    Cslib.Probability.PMF.uniformOfFinset Finset.univ
      (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
  have hsupp : emp.support ⊆ unif.support := by
    intro i _
    rw [PMF.mem_support_iff]
    simp only [unif, Cslib.Probability.PMF.uniformOfFinset_apply, Finset.mem_univ, ↓reduceIte,
      Finset.card_univ, Fintype.card_fin]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top m)
  rw [Cslib.Probability.PMF.chiSquare_eq_sum hsupp, Finset.mul_sum]
  unfold pearsonChiSquare
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hemp : (emp i).toReal = O i / k :=
    ENNReal.toReal_ofReal (div_nonneg (hO i) hk.le)
  have hunif : (unif i).toReal = 1 / (m : ℝ) := by
    simp only [unif, Cslib.Probability.PMF.uniformOfFinset_apply, Finset.mem_univ, ↓reduceIte,
      Finset.card_univ, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  rw [hemp, hunif]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  field_simp [hk.ne', hm0]

/-- Section 11 (`main.tex:1215-1216`): upper-tail chi-square `p`-value
`P(X ≥ t)` for `X ~ χ²(df)` (with `df = 7` for the 8 QNRs modulo `17`), defined via
`TauCeti.Probability.chiSquaredMeasure`. -/
noncomputable def chiSquarePValue (df : ℝ) (t : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredMeasure df (Set.Ici t)).toReal

/-- Section 11 (`main.tex:1218`): the `χ²` `p`-value lies in `[0, 1]` for every `df ≥ 0`. -/
theorem chiSquarePValue_mem_Icc {df : ℝ} (hdf : 0 ≤ df) (t : ℝ) :
    chiSquarePValue df t ∈ Set.Icc (0 : ℝ) 1 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [chiSquarePValue]
  have hle : TauCeti.Probability.chiSquaredMeasure df (Set.Ici t) ≤ 1 :=
    MeasureTheory.prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- Larger `χ²` statistics yield smaller (or equal) `p`-values (`main.tex:1216, 1225`). -/
theorem chiSquarePValue_antitone {df : ℝ} (hdf : 0 ≤ df) :
    Antitone (chiSquarePValue df) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf
  intro s t hst
  unfold chiSquarePValue
  exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_mono (Set.Ici_subset_Ici.2 hst))

/-- A nonpositive `χ²` statistic (in particular `χ² = 0` for perfectly uniform counts) has
`p`-value `1`. -/
theorem chiSquarePValue_of_nonpos {df : ℝ} (hdf : 0 ≤ df) {t : ℝ} (ht : t ≤ 0) :
    chiSquarePValue df t = 1 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf
  unfold chiSquarePValue
  have hae : ∀ᵐ x ∂TauCeti.Probability.chiSquaredMeasure df, x ∈ Set.Ici t :=
    (TauCeti.Probability.ae_nonneg_chiSquaredMeasure df).mono fun _ hx ↦ le_trans ht hx
  have hcomp : TauCeti.Probability.chiSquaredMeasure df (Set.Ici t)ᶜ = 0 :=
    MeasureTheory.ae_iff.1 hae
  have huniv : TauCeti.Probability.chiSquaredMeasure df (Set.Ici t) = 1 := by
    have hadd := MeasureTheory.measure_add_measure_compl
      (μ := TauCeti.Probability.chiSquaredMeasure df) (s := Set.Ici t) measurableSet_Ici
    rw [hcomp, add_zero, MeasureTheory.measure_univ] at hadd
    exact hadd
  rw [huniv, ENNReal.toReal_one]

end Papers.arxiv_2110_09483
