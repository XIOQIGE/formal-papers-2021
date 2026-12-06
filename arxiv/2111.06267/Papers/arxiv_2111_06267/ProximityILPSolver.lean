module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.ProximityILP
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.Rat.Floor
import Mathlib.GroupTheory.Perm.Fin

/-!
# Executable Proximity-Based Fixed-Dimension ILP Solver

This module turns the rational LP vertex attainment theorem (`lp_exists_bfs_optimal`) and
Cook–Gerards–Schrijver–Tardos proximity theorem (`cgst_proximity`) from `ProximityILP.lean` into
an executable, polynomial-time-on-padded-inputs decision procedure `solveSmallILP` for bounded
integer linear programs `A z ≤ b`, `c · z ≥ target` with `{-1, 0, 1}` constraint matrix `A`.

## Main definitions

* `SmallILP`, `encSmallILP`: finite list-encoded integer linear program with unary dimension `p`.
* `smallILPExp`: explicit polynomial exponent `p * m + p ^ 3 + 3 * p ^ 2 + 4 * p + 4`.
* `solveSmallILP`: executable Cramer + proximity-box solver parameterized by a unary budget `N`.

## Main results

* `solveSmallILP_eq_true_iff`: exact soundness and completeness when `N ≥ 2 ^ smallILPExp p m`.
* `computableInPolyTime_solveSmallILP`: polynomial-time computability in `(inst, N)` with `N`
  encoded in unary.
* `mem_FPT_of_padded_decider`: general FPT membership wrapper via `exists_computableInO_pad`.
-/

public section

namespace Papers.arxiv_2111_06267

open Matrix BigOperators Turing.MultiTapeTM Cslib.Complexity

/-! ### Small-coefficient ILP instances and encoding -/

/-- A list-encoded integer linear program `A z ≤ b`, `target ≤ c · z` in `p` integer variables. -/
@[ext]
structure SmallILP where
  /-- Number of integer variables. -/
  p : ℕ
  /-- Rows of the constraint matrix `A`. -/
  A : List (List ℤ)
  /-- Right-hand side vector `b`. -/
  b : List ℤ
  /-- Objective vector `c`. -/
  c : List ℤ
  /-- Lower bound target for `c · z`. -/
  target : ℤ
  deriving DecidableEq

/-- Canonical tuple encoding of `SmallILP` with `p` in unary and matrix/vector entries in binary
signed integers (`encIntBin`). -/
def encSmallILP : SmallILP ↪ List Bool :=
  let encTup :=
    encPair encUnary
      (encPair (encList (encList encIntBin))
        (encPair (encList encIntBin) (encPair (encList encIntBin) encIntBin)))
  ⟨fun inst => encTup (inst.p, (inst.A, (inst.b, (inst.c, inst.target)))), fun x y h => by
    have h' := encTup.injective h
    rcases x with ⟨px, Ax, bx, cx, tx⟩
    rcases y with ⟨py, Ay, by_, cy, ty⟩
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
    rfl⟩

/-- Matrix view of `inst.A`. -/
@[expose] def SmallILP.toMatrix (inst : SmallILP) : Matrix (Fin inst.A.length) (Fin inst.p) ℤ :=
  fun i j => (inst.A.getD i.val []).getD j.val 0

/-- Equation lemma for `SmallILP.toMatrix`. -/
theorem SmallILP.toMatrix_def (inst : SmallILP) (i : Fin inst.A.length) (j : Fin inst.p) :
    inst.toMatrix i j = (inst.A.getD i.val []).getD j.val 0 := rfl

/-- Vector view of `inst.b`. -/
@[expose] def SmallILP.toB (inst : SmallILP) : Fin inst.A.length → ℤ :=
  fun i => inst.b.getD i.val 0

/-- Equation lemma for `SmallILP.toB`. -/
theorem SmallILP.toB_def (inst : SmallILP) (i : Fin inst.A.length) :
    inst.toB i = inst.b.getD i.val 0 := rfl

/-- Vector view of `inst.c`. -/
@[expose] def SmallILP.toC (inst : SmallILP) : Fin inst.p → ℤ :=
  fun j => inst.c.getD j.val 0

/-- Equation lemma for `SmallILP.toC`. -/
theorem SmallILP.toC_def (inst : SmallILP) (j : Fin inst.p) :
    inst.toC j = inst.c.getD j.val 0 := rfl

/-- Validity of a `SmallILP` instance: matching dimensions and `{-1, 0, 1}` matrix entries. -/
@[expose] def SmallILP.IsValid (inst : SmallILP) : Prop :=
  inst.b.length = inst.A.length ∧
  inst.c.length = inst.p ∧
  ∀ r ∈ inst.A, r.length = inst.p ∧ ∀ a ∈ r, |a| ≤ 1

/-- Integer feasibility with objective at least `inst.target`. -/
@[expose] def SmallILP.IsFeasibleInt (inst : SmallILP) (z : Fin inst.p → ℤ) : Prop :=
  (∀ i : Fin inst.A.length, ∑ j : Fin inst.p, inst.toMatrix i j * z j ≤ inst.toB i) ∧
  inst.target ≤ ∑ j : Fin inst.p, inst.toC j * z j

/-- Characterization lemma for `SmallILP.IsFeasibleInt`. -/
theorem SmallILP.IsFeasibleInt_def (inst : SmallILP) (z : Fin inst.p → ℤ) :
    inst.IsFeasibleInt z ↔
      (∀ i : Fin inst.A.length, ∑ j : Fin inst.p, inst.toMatrix i j * z j ≤ inst.toB i) ∧
      inst.target ≤ ∑ j : Fin inst.p, inst.toC j * z j := Iff.rfl

/-- Trivial recession cone condition for the LP polyhedron `{x | A x ≤ b}` (equivalent to
boundedness of the feasible region when nonempty). -/
@[expose] def SmallILP.HasBoundedRecession (inst : SmallILP) : Prop :=
  ∀ d : Fin inst.p → ℚ, d ≠ 0 →
    ∃ i : Fin inst.A.length, 0 < ∑ j : Fin inst.p, (inst.toMatrix i j : ℚ) * d j

/-- Any `SmallILP` whose matrix contains `+e_j` and `-e_j` rows for every coordinate `j` has
trivial recession cone. -/
theorem SmallILP.hasBoundedRecession_of_unit_rows (inst : SmallILP)
    (hpos : ∀ j : Fin inst.p, ∃ i : Fin inst.A.length,
      ∀ k : Fin inst.p, inst.toMatrix i k = if k = j then 1 else 0)
    (hneg : ∀ j : Fin inst.p, ∃ i : Fin inst.A.length,
      ∀ k : Fin inst.p, inst.toMatrix i k = if k = j then -1 else 0) :
    inst.HasBoundedRecession := by
  intro d hd
  have hex : ∃ j : Fin inst.p, d j ≠ 0 := by
    by_contra hall; push Not at hall; exact hd (funext hall)
  obtain ⟨j, hj⟩ := hex
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · obtain ⟨i, hi⟩ := hneg j
    refine ⟨i, ?_⟩
    have hsum : ∑ k : Fin inst.p, (inst.toMatrix i k : ℚ) * d k = -d j := by
      rw [Finset.sum_eq_single j]
      · simp [hi j]
      · intro k _ hkj; simp [hi k, hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    linarith
  · obtain ⟨i, hi⟩ := hpos j
    refine ⟨i, ?_⟩
    have hsum : ∑ k : Fin inst.p, (inst.toMatrix i k : ℚ) * d k = d j := by
      rw [Finset.sum_eq_single j]
      · simp [hi j]
      · intro k _ hkj; simp [hi k, hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    linarith

/-! ### Base-`B` digit encoding/decoding and factorial cap -/

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The `j`-th base-`base` digit of `code`, written with a redundant `min base ·` so its unary
output bound is syntactic for `ComputableInPolyTime.binary_min_unary'`. -/
@[expose] def digit (base code j : ℕ) : ℕ :=
  min base ((code / base ^ j) % base)

/-- Equation lemma for `digit`. -/
theorem digit_def (base code j : ℕ) :
    digit base code j = min base ((code / base ^ j) % base) := rfl

/-- `digit` equals the ordinary base-`base` digit `(code / base ^ j) % base` whenever `0 < base`. -/
theorem digit_eq {base : ℕ} (hb : 0 < base) (code j : ℕ) :
    digit base code j = (code / base ^ j) % base := by
  unfold digit
  exact Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt _ hb))

/-- Decode `len` base-`base` digits of `code`. -/
@[expose] def decodeDigits (base len code : ℕ) : List ℕ :=
  (List.range len).map fun j => digit base code j

/-- Encode a list of digits in base `base` (least significant first). -/
def encodeDigitsList (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + base * encodeDigitsList base ds

/-- Encoding digits strictly below `base` produces a code strictly below `base ^ ds.length`. -/
theorem encodeDigitsList_lt (base : ℕ) (ds : List ℕ) (h : ∀ d ∈ ds, d < base) :
    encodeDigitsList base ds < base ^ ds.length := by
  induction ds with
  | nil => simp [encodeDigitsList]
  | cons d ds ih =>
    have hd : d < base := h d (by simp)
    have hds : encodeDigitsList base ds < base ^ ds.length :=
      ih fun x hx => h x (by simp [hx])
    simp only [encodeDigitsList, List.length_cons, pow_succ']
    calc d + base * encodeDigitsList base ds
        < base + base * encodeDigitsList base ds := Nat.add_lt_add_right hd _
      _ = base * (encodeDigitsList base ds + 1) := by ring
      _ ≤ base * base ^ ds.length := Nat.mul_le_mul_left base (Nat.succ_le_of_lt hds)

/-- Extracting the `j`-th base-`base` digit recovers `ds.getD j 0`. -/
theorem digit_encodeDigitsList (base : ℕ) (ds : List ℕ) (h : ∀ d ∈ ds, d < base)
    (j : ℕ) (hj : j < ds.length) :
    digit base (encodeDigitsList base ds) j = ds.getD j 0 := by
  induction ds generalizing j with
  | nil => simp at hj
  | cons d ds ih =>
    have hd : d < base := h d (by simp)
    have hb : 0 < base := Nat.lt_of_le_of_lt (Nat.zero_le _) hd
    rw [digit_eq hb]
    cases j with
    | zero =>
      simp only [encodeDigitsList, pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    | succ j =>
      simp only [encodeDigitsList, pow_succ', List.getD_cons_succ]
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hd,
        Nat.zero_add]
      have hih := ih (fun x hx => h x (by simp [hx])) j (by simpa using hj)
      rwa [digit_eq hb] at hih

private theorem encodeDigitsList_decodeDigits (base len code : ℕ) (hb : 0 < base)
    (hcode : code < base ^ len) :
    encodeDigitsList base (decodeDigits base len code) = code := by
  induction len generalizing code with
  | zero =>
    simp only [pow_zero] at hcode
    have hc : code = 0 := by omega
    subst hc; simp [decodeDigits, encodeDigitsList]
  | succ len ih =>
    have hdiv_lt : code / base < base ^ len := by
      rw [Nat.div_lt_iff_lt_mul hb, ← pow_succ]
      exact hcode
    have hdec : decodeDigits base (len + 1) code =
        (code % base) :: decodeDigits base len (code / base) := by
      unfold decodeDigits
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [digit_eq hb]
      · refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply, digit_eq hb, pow_succ', Nat.div_div_eq_div_mul]
    rw [hdec, encodeDigitsList, ih (code / base) hdiv_lt, Nat.mod_add_div]

private theorem decodeDigits_getD {base len code j : ℕ} (hj : j < len) :
    (decodeDigits base len code).getD j 0 = digit base code j := by
  unfold decodeDigits
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- Capped factorial `min (p!) N` computed by a unary-bounded left fold. -/
def factCap (p N : ℕ) : ℕ :=
  (List.range p).foldl (fun acc j => min (acc * (j + 1)) N) 1

private theorem factCap_eq_of_le (p N : ℕ) (h : p.factorial ≤ N) :
    factCap p N = p.factorial := by
  induction p with
  | zero => simp [factCap]
  | succ p ih =>
    have hp : p.factorial ≤ N :=
      (Nat.factorial_le (Nat.le_succ p)).trans h
    unfold factCap at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih hp]
    have hmul : p.factorial * (p + 1) = (p + 1).factorial := by
      rw [Nat.factorial_succ, Nat.mul_comm]
    rw [hmul, Nat.min_eq_left h]

/-! ### Executable Leibniz determinant and proximity ILP solver -/

/-- Check whether `σ : List ℕ` represents a permutation of `{0, ..., p - 1}` (surjectivity onto
`List.range p`). -/
def isPerm (p : ℕ) (σ : List ℕ) : Bool :=
  (List.range p).all fun j => (List.range p).any fun i => decide (σ.getD i 0 = j)

/-- Sign of a permutation `σ` of `{0, ..., p - 1}`, as `∏_{i < j} (if σ(i) < σ(j) then 1 else -1)`
matching `Equiv.Perm.sign_eq_prod_prod_Ioi`. -/
def permSign (p : ℕ) (σ : List ℕ) : ℤ :=
  ((List.range p).map fun i =>
    ((List.range p).map fun j =>
      if decide (i < j) then
        if decide (σ.getD i 0 < σ.getD j 0) then (1 : ℤ) else -1
      else 1).prod).prod

/-- Single Leibniz summand for code `code` in `detList`. -/
def detTerm (p : ℕ) (M : List (List ℤ)) (code : ℕ) : ℤ :=
  if decide (code < p ^ p) then
    let σ := decodeDigits p p code
    if isPerm p σ then
      permSign p σ *
        ((List.range p).map fun i => (M.getD (σ.getD i 0) []).getD i 0).prod
    else 0
  else 0

/-- Executable Leibniz determinant of a `p × p` integer matrix stored as `List (List ℤ)`, given
unary search budget `N` (exact whenever `p ≥ 1` and `p ^ p ≤ N`). -/
def detList (p N : ℕ) (M : List (List ℤ)) : ℤ :=
  ((List.range N).map (detTerm p M)).sum

/-- Check whether `z : List ℤ` satisfies `A z ≤ b` and `target ≤ c · z`. -/
def checkIntSol (inst : SmallILP) (z : List ℤ) : Bool :=
  (List.range inst.A.length).all (fun i =>
    decide (((List.range inst.p).map fun j =>
      (inst.A.getD i []).getD j 0 * z.getD j 0).sum ≤ inst.b.getD i 0)) &&
  decide (inst.target ≤
    ((List.range inst.p).map fun j => inst.c.getD j 0 * z.getD j 0).sum)

/-- Build the `j`-th Cramer matrix (replacing column `j` of `B` with `b ∘ rows`). -/
def cramerMatrix (inst : SmallILP) (rows : List ℕ) (B : List (List ℤ)) (j : ℕ) :
    List (List ℤ) :=
  (List.range inst.p).map fun i =>
    (List.range inst.p).map fun k =>
      if decide (k = j) then inst.b.getD (rows.getD i 0) 0 else (B.getD i []).getD k 0

/-- Candidate integer vector around a Cramer base point `base` with offset code `δCode`. -/
def boxCandidate (p rad baseBox : ℕ) (base : List ℤ) (δCode : ℕ) : List ℤ :=
  (List.range p).map fun j =>
    base.getD j 0 + ((digit baseBox δCode j : ℤ) - (rad : ℤ))

/-- Check a single row selection `σCode` in `solveSmallILP`. -/
def solveSigmaStep (inst : SmallILP) (N σCode : ℕ) : Bool :=
  if decide (σCode < inst.A.length ^ inst.p) then
    let rows := decodeDigits inst.A.length inst.p σCode
    let B := rows.map fun r => inst.A.getD r []
    let detB := detList inst.p N B
    if decide (detB = 0) then false
    else
      let rad := min (inst.p * factCap inst.p N + 1) N
      let baseBox := 2 * rad + 1
      let base := (List.range inst.p).map fun j =>
        Rat.floor (Rat.divInt (detList inst.p N (cramerMatrix inst rows B j)) detB)
      (List.range N).any fun δCode =>
        checkIntSol inst (boxCandidate inst.p rad baseBox base δCode)
  else false

/-- Executable proximity-based solver for `SmallILP` with unary search budget `N`. -/
def solveSmallILP (inst : SmallILP) (N : ℕ) : Bool :=
  if decide (inst.p = 0) then
    checkIntSol inst []
  else
    (List.range N).any (solveSigmaStep inst N)

/-- Explicit exponent `p * m + p ^ 3 + 3 * p ^ 2 + 4 * p + 4` guaranteeing that `2 ^ smallILPExp`
bounds `p ^ p`, `m ^ p`, and `(2 * (p * p! + 1) + 1) ^ p`. -/
@[expose] def smallILPExp (p m : ℕ) : ℕ :=
  p * m + p ^ 3 + 3 * p ^ 2 + 4 * p + 4

/-- Equation lemma for `smallILPExp`. -/
theorem smallILPExp_def (p m : ℕ) :
    smallILPExp p m = p * m + p ^ 3 + 3 * p ^ 2 + 4 * p + 4 := rfl

/-! ### Arithmetic bounds for `smallILPExp` -/

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n :=
  Nat.le_of_lt n.lt_two_pow_self

private theorem pow_self_le_two_pow_exp (p m : ℕ) : p ^ p ≤ 2 ^ smallILPExp p m := by
  calc p ^ p ≤ (2 ^ p) ^ p := Nat.pow_le_pow_left (nat_le_two_pow p) p
    _ = 2 ^ (p * p) := (Nat.pow_mul 2 p p).symm
    _ ≤ 2 ^ smallILPExp p m := by
        apply Nat.pow_le_pow_right (by omega)
        unfold smallILPExp
        have : p * p = p ^ 2 := by ring
        omega

private theorem pow_le_two_pow_exp (p m : ℕ) : m ^ p ≤ 2 ^ smallILPExp p m := by
  calc m ^ p ≤ (2 ^ m) ^ p := Nat.pow_le_pow_left (nat_le_two_pow m) p
    _ = 2 ^ (m * p) := (Nat.pow_mul 2 m p).symm
    _ ≤ 2 ^ smallILPExp p m := by
        apply Nat.pow_le_pow_right (by omega)
        unfold smallILPExp
        have : m * p = p * m := Nat.mul_comm m p
        omega

private theorem factorial_le_pow_self (p : ℕ) : p.factorial ≤ p ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.factorial_succ]
    calc (p + 1) * p.factorial ≤ (p + 1) * p ^ p := Nat.mul_le_mul_left _ ih
      _ ≤ (p + 1) * (p + 1) ^ p :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ p) p)
      _ = (p + 1) ^ (p + 1) := by rw [pow_succ']

private theorem box_pow_le_two_pow_exp (p m : ℕ) :
    (2 * (p * p.factorial + 1) + 1) ^ p ≤ 2 ^ smallILPExp p m := by
  have hfact : p.factorial ≤ 2 ^ (p ^ 2) := by
    calc p.factorial ≤ p ^ p := factorial_le_pow_self p
      _ ≤ (2 ^ p) ^ p := Nat.pow_le_pow_left (nat_le_two_pow p) p
      _ = 2 ^ (p ^ 2) := by rw [← Nat.pow_mul, sq]
  have hbase : 2 * (p * p.factorial + 1) + 1 ≤ 2 ^ (p ^ 2 + p + 3) := by
    have hp : p ≤ 2 ^ p := nat_le_two_pow p
    have hmul : p * p.factorial ≤ 2 ^ (p ^ 2 + p) := by
      calc p * p.factorial ≤ 2 ^ p * 2 ^ (p ^ 2) := Nat.mul_le_mul hp hfact
        _ = 2 ^ (p + p ^ 2) := (Nat.pow_add 2 p (p ^ 2)).symm
        _ = 2 ^ (p ^ 2 + p) := by rw [Nat.add_comm]
    have h1 : 1 ≤ 2 ^ (p ^ 2 + p) := Nat.one_le_two_pow
    have hpow : 2 ^ (p ^ 2 + p + 3) = 8 * 2 ^ (p ^ 2 + p) := by
      rw [Nat.pow_add]; ring
    omega
  calc (2 * (p * p.factorial + 1) + 1) ^ p
      ≤ (2 ^ (p ^ 2 + p + 3)) ^ p := Nat.pow_le_pow_left hbase p
    _ = 2 ^ ((p ^ 2 + p + 3) * p) := (Nat.pow_mul 2 _ p).symm
    _ ≤ 2 ^ smallILPExp p m := by
        apply Nat.pow_le_pow_right (by omega)
        unfold smallILPExp
        have hlin : (p ^ 2 + p + 3) * p = p ^ 3 + p ^ 2 + 3 * p := by ring
        omega

private theorem rad_le_two_pow_exp (p m : ℕ) (hp : 1 ≤ p) :
    p * p.factorial + 1 ≤ 2 ^ smallILPExp p m := by
  have h1 : p * p.factorial + 1 ≤ 2 * (p * p.factorial + 1) + 1 := by omega
  have h2 : (2 * (p * p.factorial + 1) + 1) ^ 1 ≤ (2 * (p * p.factorial + 1) + 1) ^ p :=
    Nat.pow_le_pow_right (by omega) hp
  exact (h1.trans (by simpa using h2)).trans (box_pow_le_two_pow_exp p m)

private theorem fact_le_two_pow_exp (p m : ℕ) : p.factorial ≤ 2 ^ smallILPExp p m := by
  by_cases hp : p = 0
  · subst hp; simp [smallILPExp]
  · have h1 : p.factorial ≤ p * p.factorial + 1 := by
      have : 1 * p.factorial ≤ p * p.factorial := Nat.mul_le_mul_right _ (by omega)
      omega
    exact h1.trans (rad_le_two_pow_exp p m (by omega))

/-! ### Correctness of `detList`, `checkIntSol`, and `solveSmallILP` -/

private lemma list_sum_range_map {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Fin.sum_univ_castSucc]
    rfl

private lemma list_prod_range_map {α : Type*} [CommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih, Fin.prod_univ_castSucc]
    rfl

private lemma permSign_eq_sign {p : ℕ} (σ : Equiv.Perm (Fin p)) (l : List ℕ)
    (hl : ∀ i : Fin p, l.getD i.val 0 = (σ i).val) :
    permSign p l = (Equiv.Perm.sign σ : ℤ) := by
  unfold permSign
  rw [list_prod_range_map]
  simp_rw [list_prod_range_map]
  have hsign := Equiv.Perm.sign_eq_prod_prod_Ioi σ
  rw [hsign, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.coe_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun j : Fin p => i < j)]
  have hnot : ∏ j ∈ Finset.univ.filter (fun j : Fin p => ¬ i < j),
      (if decide (i.val < j.val) then
        if decide (l.getD i.val 0 < l.getD j.val 0) then (1 : ℤ) else -1
      else 1) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hnj : ¬ i.val < j.val := (Finset.mem_filter.mp hj).2
    simp [hnj]
  rw [hnot, mul_one]
  have hIoi : Finset.univ.filter (fun j : Fin p => i < j) = Finset.Ioi i := by
    ext j; simp [Finset.mem_Ioi]
  rw [hIoi]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hij : i.val < j.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
  simp only [hij, decide_true, ↓reduceIte, hl i, hl j]
  by_cases hσ : σ i < σ j
  · have hlt : (σ i).val < (σ j).val := hσ
    simp [hσ, hlt]
  · have hlt : ¬ (σ i).val < (σ j).val := hσ
    simp [hσ, hlt]

private lemma detList_eq_det {p N : ℕ} (hp : 1 ≤ p) (hN : p ^ p ≤ N)
    (M : List (List ℤ)) (B : Matrix (Fin p) (Fin p) ℤ)
    (hMB : ∀ i j : Fin p, (M.getD i.val []).getD j.val 0 = B i j) :
    detList p N M = B.det := by
  unfold detList
  rw [list_sum_range_map, Matrix.det_apply]
  have hpos : 0 < p := by omega
  let listOfPerm : Equiv.Perm (Fin p) → List ℕ := fun σ => List.ofFn fun i : Fin p => (σ i).val
  have hlist_lt : ∀ (σ : Equiv.Perm (Fin p)) (d : ℕ), d ∈ listOfPerm σ → d < p := by
    intro σ d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact (σ i).isLt
  have hcode_lt : ∀ σ : Equiv.Perm (Fin p), encodeDigitsList p (listOfPerm σ) < p ^ p := by
    intro σ
    have hlt := encodeDigitsList_lt p (listOfPerm σ) (hlist_lt σ)
    simpa [listOfPerm, List.length_ofFn] using hlt
  let encP : Equiv.Perm (Fin p) → Fin N := fun σ =>
    ⟨encodeDigitsList p (listOfPerm σ), lt_of_lt_of_le (hcode_lt σ) hN⟩
  have hdec_encP : ∀ (σ : Equiv.Perm (Fin p)) (i : Fin p),
      (decodeDigits p p (encP σ).val).getD i.val 0 = (σ i).val := by
    intro σ i
    rw [decodeDigits_getD i.isLt,
      digit_encodeDigitsList p (listOfPerm σ) (hlist_lt σ) i.val (by simp [listOfPerm])]
    simp [listOfPerm, List.getD_eq_getElem?_getD]
  have hisPerm_encP : ∀ σ : Equiv.Perm (Fin p),
      isPerm p (decodeDigits p p (encP σ).val) = true := by
    intro σ
    unfold isPerm
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [List.any_eq_true]
    refine ⟨(σ.symm ⟨j, hj⟩).val, List.mem_range.mpr (σ.symm ⟨j, hj⟩).isLt, ?_⟩
    rw [decide_eq_true_eq, hdec_encP σ (σ.symm ⟨j, hj⟩)]
    simp
  have hS_eq : ∀ code : Fin N,
      (code.val < p ^ p ∧ isPerm p (decodeDigits p p code.val) = true) ↔
        code ∈ (Finset.univ.image encP) := by
    intro code
    constructor
    · rintro ⟨hlt, hperm⟩
      have hdigit_lt : ∀ i : Fin p, (decodeDigits p p code.val).getD i.val 0 < p := by
        intro i
        rw [decodeDigits_getD i.isLt, digit_eq hpos]
        exact Nat.mod_lt _ hpos
      let f : Fin p → Fin p := fun i => ⟨(decodeDigits p p code.val).getD i.val 0, hdigit_lt i⟩
      have hsurj : Function.Surjective f := by
        intro j
        unfold isPerm at hperm
        rw [List.all_eq_true] at hperm
        have hj := hperm j.val (List.mem_range.mpr j.isLt)
        rw [List.any_eq_true] at hj
        obtain ⟨i, hi, heq⟩ := hj
        rw [List.mem_range] at hi
        rw [decide_eq_true_eq] at heq
        exact ⟨⟨i, hi⟩, Fin.ext heq⟩
      let σ : Equiv.Perm (Fin p) :=
        Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, Fin.ext ?_⟩
      change encodeDigitsList p (listOfPerm σ) = code.val
      have hlist_eq : listOfPerm σ = decodeDigits p p code.val := by
        apply List.ext_getElem
        · simp [listOfPerm, decodeDigits]
        · intro i h1 h2
          have hi : i < p := by simpa [listOfPerm] using h1
          have hget := decodeDigits_getD (base := p) (len := p) (code := code.val) hi
          simp only [listOfPerm, List.getElem_ofFn, σ, Equiv.ofBijective_apply, f,
            decodeDigits, List.getElem_map, List.getElem_range]
          exact hget
      rw [hlist_eq, encodeDigitsList_decodeDigits p p code.val hpos hlt]
    · intro hmem
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨hcode_lt σ, hisPerm_encP σ⟩
  have hencP_inj : Function.Injective encP := by
    intro σ₁ σ₂ h
    ext i
    have hval : (encP σ₁).val = (encP σ₂).val := congrArg Fin.val h
    have h1 := hdec_encP σ₁ i
    have h2 := hdec_encP σ₂ i
    rw [hval] at h1
    exact h1.symm.trans h2
  have hsub : ∑ code : Fin N, detTerm p M code.val =
      ∑ code ∈ Finset.univ.image encP, detTerm p M code.val := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun code _ hnot => ?_).symm
    unfold detTerm
    by_cases hlt : code.val < p ^ p
    · have hnp : isPerm p (decodeDigits p p code.val) ≠ true :=
        fun hp' => hnot ((hS_eq code).mp ⟨hlt, hp'⟩)
      have hpf : isPerm p (decodeDigits p p code.val) = false := by
        cases h : isPerm p (decodeDigits p p code.val)
        · rfl
        · exact (hnp h).elim
      simp [hlt, hpf]
    · simp [hlt]
  rw [hsub, Finset.sum_image (fun a _ b _ hab => hencP_inj hab)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold detTerm
  have hltσ : (encP σ).val < p ^ p := hcode_lt σ
  simp only [hltσ, decide_true, ↓reduceIte, hisPerm_encP σ, Units.smul_def, zsmul_eq_mul]
  rw [permSign_eq_sign σ _ (hdec_encP σ), list_prod_range_map]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hdec_encP σ i, hMB (σ i) i]

private lemma checkIntSol_eq_true_iff (inst : SmallILP) (z : List ℤ) :
    checkIntSol inst z = true ↔
      inst.IsFeasibleInt (fun j : Fin inst.p => z.getD j.val 0) := by
  unfold checkIntSol SmallILP.IsFeasibleInt SmallILP.toMatrix SmallILP.toB SmallILP.toC
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    list_sum_range_map]
  constructor
  · rintro ⟨hrows, hobj⟩
    exact ⟨fun i => hrows i.val i.isLt, hobj⟩
  · rintro ⟨hrows, hobj⟩
    exact ⟨fun i hi => hrows ⟨i, hi⟩, hobj⟩

/-- **Exactness of the proximity ILP solver.** Whenever `inst` is a valid `{-1, 0, 1}` ILP with
trivial recession cone and unary budget `N ≥ 2 ^ smallILPExp inst.p inst.A.length` (with `m ≥ 1`
when `p ≥ 1`), `solveSmallILP inst N = true` iff `inst` has an integer solution achieving at least
`inst.target`. -/
theorem solveSmallILP_eq_true_iff (inst : SmallILP) (N : ℕ)
    (hvalid : inst.IsValid) (hbdd : inst.HasBoundedRecession)
    (hm : inst.p = 0 ∨ 1 ≤ inst.A.length)
    (hN : 2 ^ smallILPExp inst.p inst.A.length ≤ N) :
    solveSmallILP inst N = true ↔ ∃ z : Fin inst.p → ℤ, inst.IsFeasibleInt z := by
  by_cases hp0 : inst.p = 0
  · unfold solveSmallILP
    simp only [hp0, decide_true, ↓reduceIte, checkIntSol_eq_true_iff]
    constructor
    · intro h; exact ⟨_, h⟩
    · rintro ⟨z, hz⟩
      convert hz using 1
      ext j; exact (Nat.not_lt_zero j.val (hp0 ▸ j.isLt)).elim
  have hp1 : 1 ≤ inst.p := Nat.pos_of_ne_zero hp0
  have hm1 : 1 ≤ inst.A.length := hm.resolve_left hp0
  constructor
  · intro hsolve
    unfold solveSmallILP at hsolve
    simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
      List.mem_range] at hsolve
    obtain ⟨σCode, _, hσ⟩ := hsolve
    unfold solveSigmaStep at hσ
    dsimp only at hσ
    by_cases hσlt : σCode < inst.A.length ^ inst.p
    · simp only [hσlt, decide_true, ↓reduceIte] at hσ
      by_cases hdet0 : detList inst.p N ((decodeDigits inst.A.length inst.p σCode).map
          fun r => inst.A.getD r []) = 0
      · simp only [hdet0, decide_true, ↓reduceIte, Bool.false_eq_true] at hσ
      · simp only [hdet0, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.any_eq_true] at hσ
        obtain ⟨δCode, _, hchk⟩ := hσ
        exact ⟨_, (checkIntSol_eq_true_iff inst _).mp hchk⟩
    · simp [hσlt] at hσ
  · rintro ⟨z0, hz0_rows, hz0_obj⟩
    have hA_entries : ∀ i j, |inst.toMatrix i j| ≤ 1 := by
      intro i j
      unfold SmallILP.toMatrix
      have hi : i.val < inst.A.length := i.isLt
      rw [list_getD_eq_getElem _ _ _ hi]
      have hrow := hvalid.2.2 (inst.A[i.val]) (List.getElem_mem hi)
      have hj : j.val < inst.A[i.val].length := hrow.1.symm ▸ j.isLt
      rw [list_getD_eq_getElem _ _ _ hj]
      exact hrow.2 _ (List.getElem_mem hj)
    have hz0_lp : IsLPFeasible inst.toMatrix inst.toB (fun j => (z0 j : ℚ)) := by
      intro i
      have h := hz0_rows i
      have hq : ((∑ j : Fin inst.p, inst.toMatrix i j * z0 j : ℤ) : ℚ) ≤ (inst.toB i : ℚ) := by
        exact_mod_cast h
      simpa using hq
    obtain ⟨xStar, hxStar_bfs, hxStar_opt⟩ :=
      lp_exists_bfs_optimal inst.toMatrix inst.toB inst.toC hbdd ⟨fun j => (z0 j : ℚ), hz0_lp⟩
    obtain ⟨zStar, hzStar_lp, hzStar_obj, hzStar_prox⟩ :=
      cgst_proximity inst.toMatrix inst.toB inst.toC hA_entries hxStar_bfs.1 hxStar_opt hz0_lp
    obtain ⟨σ, hdet_int_ne, hmul⟩ := hxStar_bfs.2
    have hcramer := bfs_eq_cramer inst.toMatrix inst.toB σ hdet_int_ne xStar hmul
    -- Encode σ as σCode < m ^ p ≤ N
    let rowList : List ℕ := List.ofFn fun i : Fin inst.p => (σ i).val
    have hrowList_lt : ∀ r ∈ rowList, r < inst.A.length := by
      intro r hr; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact (σ i).isLt
    let σCode : ℕ := encodeDigitsList inst.A.length rowList
    have hσCode_lt_pow : σCode < inst.A.length ^ inst.p := by
      have hlt := encodeDigitsList_lt inst.A.length rowList hrowList_lt
      simpa [σCode, rowList, List.length_ofFn] using hlt
    have hσCode_lt_N : σCode < N :=
      lt_of_lt_of_le hσCode_lt_pow ((pow_le_two_pow_exp inst.p inst.A.length).trans hN)
    have hrows_get : ∀ i : Fin inst.p,
        (decodeDigits inst.A.length inst.p σCode).getD i.val 0 = (σ i).val := by
      intro i
      rw [decodeDigits_getD i.isLt,
        digit_encodeDigitsList inst.A.length rowList hrowList_lt i.val (by simp [rowList])]
      simp [rowList, List.getD_eq_getElem?_getD]
    let rows := decodeDigits inst.A.length inst.p σCode
    let Blist := rows.map fun r => inst.A.getD r []
    have hB_agree : ∀ i j : Fin inst.p,
        (Blist.getD i.val []).getD j.val 0 = (inst.toMatrix.submatrix σ id) i j := by
      intro i j
      have hlen_rows : rows.length = inst.p := by simp [rows, decodeDigits]
      have hi_rows : i.val < rows.length := hlen_rows.symm ▸ i.isLt
      have hi : i.val < Blist.length := by simp [Blist, hlen_rows]
      rw [list_getD_eq_getElem _ _ _ hi]
      simp only [Blist, List.getElem_map]
      have hri : rows[i.val]'hi_rows = (σ i).val := by
        have h := hrows_get i
        rwa [list_getD_eq_getElem _ _ _ hi_rows] at h
      rw [hri]
      rfl
    have hpp_le_N : inst.p ^ inst.p ≤ N :=
      (pow_self_le_two_pow_exp inst.p inst.A.length).trans hN
    have hdetB_eq : detList inst.p N Blist = (inst.toMatrix.submatrix σ id).det :=
      detList_eq_det hp1 hpp_le_N Blist (inst.toMatrix.submatrix σ id) hB_agree
    have hBj_eq : ∀ j : Fin inst.p,
        detList inst.p N (cramerMatrix inst rows Blist j.val) =
          ((inst.toMatrix.submatrix σ id).updateCol j (inst.toB ∘ σ)).det := by
      intro j
      refine detList_eq_det hp1 hpp_le_N _ _ fun i k => ?_
      have houter : ((cramerMatrix inst rows Blist j.val).getD i.val []) =
          (List.range inst.p).map (fun k' =>
            if decide (k' = j.val) then inst.b.getD (rows.getD i.val 0) 0
            else (Blist.getD i.val []).getD k' 0) := by
        unfold cramerMatrix
        rw [list_getD_eq_getElem _ _ _ (by simp), List.getElem_map, List.getElem_range]
      rw [houter, list_getD_eq_getElem _ _ _ (by simp), List.getElem_map, List.getElem_range]
      by_cases hkj : k = j
      · subst hkj
        simp only [decide_true, ↓reduceIte, Matrix.updateCol_self]
        rw [hrows_get i]; rfl
      · have hkj_val : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        simp only [hkj_val, decide_false, Bool.false_eq_true, ↓reduceIte,
          Matrix.updateCol_ne hkj, hB_agree i k]
    have hfact_eq : factCap inst.p N = inst.p.factorial :=
      factCap_eq_of_le inst.p N ((fact_le_two_pow_exp inst.p inst.A.length).trans hN)
    have hrad_eq : min (inst.p * factCap inst.p N + 1) N = inst.p * inst.p.factorial + 1 := by
      rw [hfact_eq]
      exact Nat.min_eq_left ((rad_le_two_pow_exp inst.p inst.A.length hp1).trans hN)
    let rad := inst.p * inst.p.factorial + 1
    let baseBox := 2 * rad + 1
    let baseList := (List.range inst.p).map fun j =>
      Rat.floor (Rat.divInt (detList inst.p N (cramerMatrix inst rows Blist j))
        (detList inst.p N Blist))
    have hbase_eq : ∀ j : Fin inst.p, baseList.getD j.val 0 = ⌊xStar j⌋ := by
      intro j
      rw [list_getD_eq_getElem _ _ _ (by simp [baseList])]
      simp only [baseList, List.getElem_map, List.getElem_range]
      rw [hBj_eq j, hdetB_eq, Rat.divInt_eq_div, hcramer j]
      rfl
    have hδ_bounds : ∀ j : Fin inst.p,
        0 ≤ (zStar j - baseList.getD j.val 0) + (rad : ℤ) ∧
        (zStar j - baseList.getD j.val 0) + (rad : ℤ) < (baseBox : ℤ) := by
      intro j
      rw [hbase_eq j]
      have hfl1 : ((⌊xStar j⌋ : ℤ) : ℚ) ≤ xStar j := Int.floor_le (xStar j)
      have hfl2 : xStar j < ((⌊xStar j⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one (xStar j)
      have hprox := hzStar_prox j
      rw [abs_le] at hprox
      have hq1 : -((rad : ℤ) : ℚ) ≤ ((zStar j - ⌊xStar j⌋ : ℤ) : ℚ) := by
        dsimp only [rad]
        push_cast
        linarith
      have hq2 : ((zStar j - ⌊xStar j⌋ : ℤ) : ℚ) ≤ ((rad : ℤ) : ℚ) := by
        dsimp only [rad]
        push_cast
        linarith
      have h1 : -(rad : ℤ) ≤ zStar j - ⌊xStar j⌋ := by exact_mod_cast hq1
      have h2 : zStar j - ⌊xStar j⌋ ≤ (rad : ℤ) := by exact_mod_cast hq2
      dsimp only [baseBox]
      omega
    let δDigits : List ℕ :=
      List.ofFn fun j : Fin inst.p => ((zStar j - baseList.getD j.val 0) + (rad : ℤ)).toNat
    have hδDigits_lt : ∀ d ∈ δDigits, d < baseBox := by
      intro d hd
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
      have ⟨h1, h2⟩ := hδ_bounds j
      omega
    let δCode : ℕ := encodeDigitsList baseBox δDigits
    have hδCode_lt_pow : δCode < baseBox ^ inst.p := by
      have hlt := encodeDigitsList_lt baseBox δDigits hδDigits_lt
      simpa [δCode, δDigits, List.length_ofFn] using hlt
    have hδCode_lt_N : δCode < N :=
      lt_of_lt_of_le hδCode_lt_pow ((box_pow_le_two_pow_exp inst.p inst.A.length).trans hN)
    unfold solveSmallILP
    simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range]
    refine ⟨σCode, hσCode_lt_N, ?_⟩
    unfold solveSigmaStep
    simp only [hσCode_lt_pow, decide_true, ↓reduceIte]
    change (if decide (detList inst.p N Blist = 0) then false
      else (List.range N).any fun δCode' =>
        checkIntSol inst (boxCandidate inst.p (min (inst.p * factCap inst.p N + 1) N)
          (2 * min (inst.p * factCap inst.p N + 1) N + 1) baseList δCode')) = true
    simp only [hdetB_eq, hdet_int_ne, decide_false, Bool.false_eq_true, ↓reduceIte, hrad_eq,
      List.any_eq_true]
    refine ⟨δCode, List.mem_range.mpr hδCode_lt_N, ?_⟩
    rw [checkIntSol_eq_true_iff]
    have hz_eq : (fun j : Fin inst.p =>
        (boxCandidate inst.p rad baseBox baseList δCode).getD j.val 0) = zStar := by
      ext j
      unfold boxCandidate
      rw [list_getD_eq_getElem _ _ _ (by simp), List.getElem_map, List.getElem_range]
      rw [digit_encodeDigitsList baseBox δDigits hδDigits_lt j.val (by simp [δDigits])]
      have hdig : δDigits.getD j.val 0 = ((zStar j - baseList.getD j.val 0) + (rad : ℤ)).toNat := by
        rw [list_getD_eq_getElem _ _ _ (by simp [δDigits])]
        simp [δDigits]
      rw [hdig]
      have ⟨h1, _⟩ := hδ_bounds j
      omega
    rw [hz_eq]
    refine ⟨fun i => ?_, le_trans hz0_obj hzStar_obj⟩
    have hq := hzStar_lp i
    have hq' : ((∑ j : Fin inst.p, inst.toMatrix i j * zStar j : ℤ) : ℚ) ≤ (inst.toB i : ℚ) := by
      simpa using hq
    exact_mod_cast hq'

/-! ### Polynomial-time computability of `solveSmallILP` and FPT wrapper -/

section PolyTimeSolver

open ComputableInPolyTime

private abbrev SmallILPTup : Type :=
  ℕ × (List (List ℤ) × (List ℤ × (List ℤ × ℤ)))

private abbrev encSmallILPTup : SmallILPTup ↪ List Bool :=
  encPair encUnary
    (encPair (encList (encList encIntBin))
      (encPair (encList encIntBin) (encPair (encList encIntBin) encIntBin)))

private theorem smallILP_toTup :
    ComputableInPolyTime
      (fun inst : SmallILP => (inst.p, (inst.A, (inst.b, (inst.c, inst.target)))))
      encSmallILP encSmallILPTup :=
  of_eq fun _ => rfl

/-- Projecting `inst.p` (in unary) is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_smallILP_p :
    ComputableInPolyTime SmallILP.p encSmallILP encUnary :=
  smallILP_toTup.fst'

/-- Projecting `inst.A` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_smallILP_A :
    ComputableInPolyTime SmallILP.A encSmallILP (encList (encList encIntBin)) :=
  smallILP_toTup.snd'.fst'

/-- Projecting `inst.b` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_smallILP_b :
    ComputableInPolyTime SmallILP.b encSmallILP (encList encIntBin) :=
  smallILP_toTup.snd'.snd'.fst'

/-- Projecting `inst.c` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_smallILP_c :
    ComputableInPolyTime SmallILP.c encSmallILP (encList encIntBin) :=
  smallILP_toTup.snd'.snd'.snd'.fst'

/-- Projecting `inst.target` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_smallILP_target :
    ComputableInPolyTime SmallILP.target encSmallILP encIntBin :=
  smallILP_toTup.snd'.snd'.snd'.snd'

/-- Constructing a `SmallILP` from its fields is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_smallILP_mk {α : Type} {enc : α ↪ List Bool}
    {p : α → ℕ} {A : α → List (List ℤ)} {b c : α → List ℤ} {target : α → ℤ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hA : ComputableInPolyTime A enc (encList (encList encIntBin)))
    (hb : ComputableInPolyTime b enc (encList encIntBin))
    (hc : ComputableInPolyTime c enc (encList encIntBin))
    (ht : ComputableInPolyTime target enc encIntBin) :
    ComputableInPolyTime (fun x => SmallILP.mk (p x) (A x) (b x) (c x) (target x))
      enc encSmallILP :=
  (hp.prod (hA.prod (hb.prod (hc.prod ht)))).of_enc_eq fun _ => rfl

attribute [local irreducible] encSmallILP encIntBin encNat encUnary encRat encList encPair encBool

/-- `smallILPExp` is computable in unary in polynomial time from unary `p` and `m`. -/
theorem computableInPolyTime_smallILPExp :
    ComputableInPolyTime (fun q : ℕ × ℕ => smallILPExp q.1 q.2)
      (encPair encUnary encUnary) encUnary := by
  unfold smallILPExp
  have h1 : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 * q.2)
      (encPair encUnary encUnary) encUnary :=
    unary_mul' (fst encUnary encUnary) (snd encUnary encUnary)
  have h2 : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 ^ 3)
      (encPair encUnary encUnary) encUnary := (unary_pow 3).comp (fst encUnary encUnary)
  have h3 : ComputableInPolyTime (fun q : ℕ × ℕ => 3 * q.1 ^ 2)
      (encPair encUnary encUnary) encUnary :=
    unary_mul' (const 3) ((unary_pow 2).comp (fst encUnary encUnary))
  have h4 : ComputableInPolyTime (fun q : ℕ × ℕ => 4 * q.1)
      (encPair encUnary encUnary) encUnary :=
    unary_mul' (const 4) (fst encUnary encUnary)
  exact unary_add' (unary_add' (unary_add' (unary_add' h1 h2) h3) h4) (const 4)

private theorem computableInPolyTime_digit :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => digit q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold digit
  have hbase : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (fst encUnary encUnary).comp (fst _ _)
  have hcode : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have hj : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := snd _ _
  have hpow : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 ^ q.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    binary_pow' (unary_to_binary.comp hbase) hj
  have hdiv : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2 / q.1.1 ^ q.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    binary_div' (unary_to_binary.comp hcode) hpow
  have hmod : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => (q.1.2 / q.1.1 ^ q.2) % q.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    binary_mod' hdiv (unary_to_binary.comp hbase)
  exact binary_min_unary' hbase hmod

attribute [local irreducible] digit

private theorem computableInPolyTime_decodeDigits :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => decodeDigits q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) := by
  unfold decodeDigits
  exact mapWithInput (range.comp ((snd encUnary encUnary).comp (fst _ _)))
    (computableInPolyTime_digit.comp
      ((((fst encUnary encUnary).comp ((fst _ _).comp (fst _ _))).prod
        ((snd _ _).comp (fst _ _))).prod (snd _ _)))

attribute [local irreducible] decodeDigits

private theorem computableInPolyTime_factCap :
    ComputableInPolyTime (fun q : ℕ × ℕ => factCap q.1 q.2)
      (encPair encUnary encUnary) encUnary := by
  unfold factCap
  have hstep : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => min (x.1.2 * (x.2 + 1)) x.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    refine unary_min.comp ((unary_mul' ?_ (unary_add' ?_ (const 1))).prod ?_)
    · exact (snd encUnary encUnary).comp (fst _ _)
    · exact snd _ _
    · exact (fst encUnary encUnary).comp (fst _ _)
  have hgrowth : PolyBounded (fun q : ℕ × ℕ => (encPair encUnary encUnary q).length)
      (fun q : ℕ × ℕ => (encPair encUnary encUnary q).length) := .self
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (par := fun q : ℕ × ℕ => q.2) (list := fun q => List.range q.1)
    (init := fun _ => 1) (step := fun N acc j => min (acc * (j + 1)) N)
    (snd encUnary encUnary) (range.comp (fst encUnary encUnary))
    (const 1) hstep hgrowth (fun q acc j _ => by
      have h1 : (encUnary (min (acc * (j + 1)) q.2)).length ≤ (encUnary q.2).length := by
        simp [encUnary_apply]
      have h2 := length_le_encPair_right encUnary encUnary q
      omega)

attribute [local irreducible] factCap

/-- Polynomial-time `List.all` with input capture (dual to `anyWithInput`). -/
theorem allWithInput {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {test : γ → α → Bool} {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2)
      (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool :=
  allWith htest id' hlist

private theorem computableInPolyTime_isPerm :
    ComputableInPolyTime (fun q : ℕ × List ℕ => isPerm q.1 q.2)
      (encPair encUnary (encList encUnary)) encBool := by
  unfold isPerm
  refine allWithInput (range.comp (fst encUnary (encList encUnary))) ?_
  refine anyWithInput (range.comp ((fst encUnary (encList encUnary)).comp (fst _ _))) ?_
  have hget : ComputableInPolyTime
      (fun y : ((ℕ × List ℕ) × ℕ) × ℕ => y.1.1.2.getD y.2 0)
      (encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary) encUnary :=
    listGetDWithInput ((snd encUnary (encList encUnary)).comp ((fst _ _).comp (fst _ _)))
      (snd _ _) 0
  have hj : ComputableInPolyTime (fun y : ((ℕ × List ℕ) × ℕ) × ℕ => y.1.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  exact (unary_beq hget hj).of_enc_eq fun _ => by simp [beq_eq_decide]

attribute [local irreducible] isPerm

private theorem computableInPolyTime_permSign :
    ComputableInPolyTime (fun q : ℕ × List ℕ => permSign q.1 q.2)
      (encPair encUnary (encList encUnary)) encIntBin := by
  unfold permSign
  refine intBin_prod.comp (mapWithInput (range.comp (fst encUnary (encList encUnary))) ?_)
  refine intBin_prod.comp (mapWithInput
    (range.comp ((fst encUnary (encList encUnary)).comp (fst _ _))) ?_)
  have hi : ComputableInPolyTime (fun y : ((ℕ × List ℕ) × ℕ) × ℕ => y.1.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hj : ComputableInPolyTime (fun y : ((ℕ × List ℕ) × ℕ) × ℕ => y.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary) encUnary :=
    snd _ _
  have hσ : ComputableInPolyTime (fun y : ((ℕ × List ℕ) × ℕ) × ℕ => y.1.1.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary)
      (encList encUnary) :=
    (snd encUnary (encList encUnary)).comp ((fst _ _).comp (fst _ _))
  have hlt_ij : ComputableInPolyTime (fun y : ((ℕ × List ℕ) × ℕ) × ℕ => decide (y.1.2 < y.2))
      (encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary) encBool :=
    binary_lt' (unary_to_binary.comp hi) (unary_to_binary.comp hj)
  have hlt_σ : ComputableInPolyTime
      (fun y : ((ℕ × List ℕ) × ℕ) × ℕ => decide (y.1.1.2.getD y.1.2 0 < y.1.1.2.getD y.2 0))
      (encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary) encBool :=
    binary_lt' (unary_to_binary.comp (listGetDWithInput hσ hi 0))
      (unary_to_binary.comp (listGetDWithInput hσ hj 0))
  exact hlt_ij.ite' (hlt_σ.ite' (const (1 : ℤ)) (const (-1 : ℤ))) (const (1 : ℤ))

attribute [local irreducible] permSign

private abbrev DetTermIn : Type := (ℕ × List (List ℤ)) × ℕ

private abbrev encDetTermIn : DetTermIn ↪ List Bool :=
  encPair (encPair encUnary (encList (encList encIntBin))) encUnary

private theorem computableInPolyTime_detTerm :
    ComputableInPolyTime (fun x : DetTermIn => detTerm x.1.1 x.1.2 x.2) encDetTermIn encIntBin := by
  unfold detTerm
  dsimp only
  have hp : ComputableInPolyTime (fun x : DetTermIn => x.1.1) encDetTermIn encUnary :=
    (fst _ _).comp (fst _ _)
  have hM : ComputableInPolyTime (fun x : DetTermIn => x.1.2)
      encDetTermIn (encList (encList encIntBin)) :=
    (snd _ _).comp (fst _ _)
  have hcode : ComputableInPolyTime (fun x : DetTermIn => x.2) encDetTermIn encUnary := snd _ _
  have hlt : ComputableInPolyTime (fun x : DetTermIn => decide (x.2 < x.1.1 ^ x.1.1))
      encDetTermIn encBool :=
    binary_lt' (unary_to_binary.comp hcode) (binary_pow' (unary_to_binary.comp hp) hp)
  have hσ : ComputableInPolyTime (fun x : DetTermIn => decodeDigits x.1.1 x.1.1 x.2)
      encDetTermIn (encList encUnary) :=
    computableInPolyTime_decodeDigits.comp ((hp.prod hp).prod hcode)
  have hisP : ComputableInPolyTime
      (fun x : DetTermIn => isPerm x.1.1 (decodeDigits x.1.1 x.1.1 x.2))
      encDetTermIn encBool :=
    computableInPolyTime_isPerm.comp (hp.prod hσ)
  have hsign : ComputableInPolyTime
      (fun x : DetTermIn => permSign x.1.1 (decodeDigits x.1.1 x.1.1 x.2))
      encDetTermIn encIntBin :=
    computableInPolyTime_permSign.comp (hp.prod hσ)
  have hprod : ComputableInPolyTime
      (fun x : DetTermIn =>
        ((List.range x.1.1).map fun i =>
          (x.1.2.getD ((decodeDigits x.1.1 x.1.1 x.2).getD i 0) []).getD i 0).prod)
      encDetTermIn encIntBin := by
    refine intBin_prod.comp (mapWithInput (range.comp hp) ?_)
    exact listGetDWithInput
      (listGetDWithInput (hM.comp (fst _ _)) (listGetDWithInput (hσ.comp (fst _ _)) (snd _ _) 0) [])
      (snd _ _) 0
  exact hlt.ite' (hisP.ite' (intBin_mul' hsign hprod) (const (0 : ℤ))) (const (0 : ℤ))

attribute [local irreducible] detTerm

private abbrev DetIn : Type := (ℕ × ℕ) × List (List ℤ)

private abbrev encDetIn : DetIn ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encList (encList encIntBin))

private theorem computableInPolyTime_detList :
    ComputableInPolyTime (fun q : DetIn => detList q.1.1 q.1.2 q.2) encDetIn encIntBin := by
  unfold detList
  refine intBin_sum.comp (mapWithInput
    (range.comp ((snd encUnary encUnary).comp (fst _ _))) ?_)
  exact computableInPolyTime_detTerm.comp
    ((((fst encUnary encUnary).comp ((fst _ _).comp (fst _ _))).prod
      ((snd _ _).comp (fst _ _))).prod (snd _ _))

attribute [local irreducible] detList

private theorem computableInPolyTime_checkIntSol :
    ComputableInPolyTime (fun q : SmallILP × List ℤ => checkIntSol q.1 q.2)
      (encPair encSmallILP (encList encIntBin)) encBool := by
  unfold checkIntSol
  have hinst : ComputableInPolyTime (fun q : SmallILP × List ℤ => q.1)
      (encPair encSmallILP (encList encIntBin)) encSmallILP := fst _ _
  have hz : ComputableInPolyTime (fun q : SmallILP × List ℤ => q.2)
      (encPair encSmallILP (encList encIntBin)) (encList encIntBin) := snd _ _
  have hA : ComputableInPolyTime (fun q : SmallILP × List ℤ => q.1.A)
      (encPair encSmallILP (encList encIntBin)) (encList (encList encIntBin)) :=
    computableInPolyTime_smallILP_A.comp hinst
  have hm : ComputableInPolyTime (fun q : SmallILP × List ℤ => q.1.A.length)
      (encPair encSmallILP (encList encIntBin)) encUnary :=
    (length_list (encList encIntBin)).comp hA
  have hrows : ComputableInPolyTime
      (fun q : SmallILP × List ℤ =>
        (List.range q.1.A.length).all fun i =>
          decide (((List.range q.1.p).map fun j =>
            (q.1.A.getD i []).getD j 0 * q.2.getD j 0).sum ≤ q.1.b.getD i 0))
      (encPair encSmallILP (encList encIntBin)) encBool := by
    refine allWithInput (range.comp hm) ?_
    have hsum : ComputableInPolyTime
        (fun x : (SmallILP × List ℤ) × ℕ =>
          ((List.range x.1.1.p).map fun j =>
            (x.1.1.A.getD x.2 []).getD j 0 * x.1.2.getD j 0).sum)
        (encPair (encPair encSmallILP (encList encIntBin)) encUnary) encIntBin := by
      refine intBin_sum.comp (mapWithInput
        (range.comp (computableInPolyTime_smallILP_p.comp (hinst.comp (fst _ _)))) ?_)
      have hA' : ComputableInPolyTime
          (fun y : ((SmallILP × List ℤ) × ℕ) × ℕ => y.1.1.1.A)
          (encPair (encPair (encPair encSmallILP (encList encIntBin)) encUnary) encUnary)
          (encList (encList encIntBin)) :=
        hA.comp ((fst _ _).comp (fst _ _))
      have hz' : ComputableInPolyTime
          (fun y : ((SmallILP × List ℤ) × ℕ) × ℕ => y.1.1.2)
          (encPair (encPair (encPair encSmallILP (encList encIntBin)) encUnary) encUnary)
          (encList encIntBin) :=
        hz.comp ((fst _ _).comp (fst _ _))
      have hi : ComputableInPolyTime (fun y : ((SmallILP × List ℤ) × ℕ) × ℕ => y.1.2)
          (encPair (encPair (encPair encSmallILP (encList encIntBin)) encUnary) encUnary)
          encUnary := (snd _ _).comp (fst _ _)
      have hj : ComputableInPolyTime (fun y : ((SmallILP × List ℤ) × ℕ) × ℕ => y.2)
          (encPair (encPair (encPair encSmallILP (encList encIntBin)) encUnary) encUnary)
          encUnary := snd _ _
      exact intBin_mul'
        (listGetDWithInput (listGetDWithInput hA' hi []) hj 0)
        (listGetDWithInput hz' hj 0)
    have hbi : ComputableInPolyTime
        (fun x : (SmallILP × List ℤ) × ℕ => x.1.1.b.getD x.2 0)
        (encPair (encPair encSmallILP (encList encIntBin)) encUnary) encIntBin :=
      listGetDWithInput (computableInPolyTime_smallILP_b.comp (hinst.comp (fst _ _))) (snd _ _) 0
    exact intBin_le' hsum hbi
  have hobj : ComputableInPolyTime
      (fun q : SmallILP × List ℤ =>
        decide (q.1.target ≤
          ((List.range q.1.p).map fun j => q.1.c.getD j 0 * q.2.getD j 0).sum))
      (encPair encSmallILP (encList encIntBin)) encBool := by
    have hsum : ComputableInPolyTime
        (fun q : SmallILP × List ℤ =>
          ((List.range q.1.p).map fun j => q.1.c.getD j 0 * q.2.getD j 0).sum)
        (encPair encSmallILP (encList encIntBin)) encIntBin := by
      refine intBin_sum.comp (mapWithInput
        (range.comp (computableInPolyTime_smallILP_p.comp hinst)) ?_)
      have hc' : ComputableInPolyTime (fun y : (SmallILP × List ℤ) × ℕ => y.1.1.c)
          (encPair (encPair encSmallILP (encList encIntBin)) encUnary) (encList encIntBin) :=
        computableInPolyTime_smallILP_c.comp (hinst.comp (fst _ _))
      have hz' : ComputableInPolyTime (fun y : (SmallILP × List ℤ) × ℕ => y.1.2)
          (encPair (encPair encSmallILP (encList encIntBin)) encUnary) (encList encIntBin) :=
        hz.comp (fst _ _)
      have hj : ComputableInPolyTime (fun y : (SmallILP × List ℤ) × ℕ => y.2)
          (encPair (encPair encSmallILP (encList encIntBin)) encUnary) encUnary := snd _ _
      exact intBin_mul' (listGetDWithInput hc' hj 0) (listGetDWithInput hz' hj 0)
    exact intBin_le' (computableInPolyTime_smallILP_target.comp hinst) hsum
  exact bool_and' hrows hobj

attribute [local irreducible] checkIntSol

private abbrev CramerIn : Type := ((SmallILP × List ℕ) × List (List ℤ)) × ℕ

private abbrev encCramerIn : CramerIn ↪ List Bool :=
  encPair (encPair (encPair encSmallILP (encList encUnary)) (encList (encList encIntBin))) encUnary

private theorem computableInPolyTime_cramerMatrix :
    ComputableInPolyTime (fun q : CramerIn => cramerMatrix q.1.1.1 q.1.1.2 q.1.2 q.2)
      encCramerIn (encList (encList encIntBin)) := by
  unfold cramerMatrix
  have hp : ComputableInPolyTime (fun q : CramerIn => q.1.1.1.p) encCramerIn encUnary :=
    computableInPolyTime_smallILP_p.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  refine mapWithInput (range.comp hp) (mapWithInput (range.comp (hp.comp (fst _ _))) ?_)
  have hk : ComputableInPolyTime (fun y : (CramerIn × ℕ) × ℕ => y.2)
      (encPair (encPair encCramerIn encUnary) encUnary) encUnary := snd _ _
  have hj : ComputableInPolyTime (fun y : (CramerIn × ℕ) × ℕ => y.1.1.2)
      (encPair (encPair encCramerIn encUnary) encUnary) encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hi : ComputableInPolyTime (fun y : (CramerIn × ℕ) × ℕ => y.1.2)
      (encPair (encPair encCramerIn encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hcond : ComputableInPolyTime (fun y : (CramerIn × ℕ) × ℕ => decide (y.2 = y.1.1.2))
      (encPair (encPair encCramerIn encUnary) encUnary) encBool :=
    (unary_beq hk hj).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hb_entry : ComputableInPolyTime
      (fun y : (CramerIn × ℕ) × ℕ => y.1.1.1.1.1.b.getD (y.1.1.1.1.2.getD y.1.2 0) 0)
      (encPair (encPair encCramerIn encUnary) encUnary) encIntBin :=
    listGetDWithInput
      (computableInPolyTime_smallILP_b.comp
        ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))))
      (listGetDWithInput
        ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))) hi 0)
      0
  have hB_entry : ComputableInPolyTime
      (fun y : (CramerIn × ℕ) × ℕ => (y.1.1.1.2.getD y.1.2 []).getD y.2 0)
      (encPair (encPair encCramerIn encUnary) encUnary) encIntBin :=
    listGetDWithInput
      (listGetDWithInput
        ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))) hi [])
      hk 0
  exact hcond.ite' hb_entry hB_entry

attribute [local irreducible] cramerMatrix

private abbrev BoxIn : Type := (((ℕ × ℕ) × ℕ) × List ℤ) × ℕ

private abbrev encBoxIn : BoxIn ↪ List Bool :=
  encPair (encPair (encPair (encPair encUnary encUnary) encUnary) (encList encIntBin)) encUnary

private theorem computableInPolyTime_boxCandidate :
    ComputableInPolyTime (fun w : BoxIn => boxCandidate w.1.1.1.1 w.1.1.1.2 w.1.1.2 w.1.2 w.2)
      encBoxIn (encList encIntBin) := by
  unfold boxCandidate
  have hp : ComputableInPolyTime (fun w : BoxIn => w.1.1.1.1) encBoxIn encUnary :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  refine mapWithInput (range.comp hp) ?_
  have hrad : ComputableInPolyTime (fun y : BoxIn × ℕ => y.1.1.1.1.2)
      (encPair encBoxIn encUnary) encUnary :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have hbox : ComputableInPolyTime (fun y : BoxIn × ℕ => y.1.1.1.2)
      (encPair encBoxIn encUnary) encUnary :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hbase : ComputableInPolyTime (fun y : BoxIn × ℕ => y.1.1.2)
      (encPair encBoxIn encUnary) (encList encIntBin) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hδ : ComputableInPolyTime (fun y : BoxIn × ℕ => y.1.2)
      (encPair encBoxIn encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hj : ComputableInPolyTime (fun y : BoxIn × ℕ => y.2)
      (encPair encBoxIn encUnary) encUnary := snd _ _
  exact intBin_add' (listGetDWithInput hbase hj 0)
    (intBin_sub'
      (intBin_natCast_unary.comp (computableInPolyTime_digit.comp ((hbox.prod hδ).prod hj)))
      (intBin_natCast_unary.comp hrad))

attribute [local irreducible] boxCandidate

private abbrev SigmaIn : Type := (SmallILP × ℕ) × ℕ

private abbrev encSigmaIn : SigmaIn ↪ List Bool :=
  encPair (encPair encSmallILP encUnary) encUnary

private theorem computableInPolyTime_solveSigmaStep :
    ComputableInPolyTime (fun x : SigmaIn => solveSigmaStep x.1.1 x.1.2 x.2)
      encSigmaIn encBool := by
  unfold solveSigmaStep
  dsimp only
  have hinst : ComputableInPolyTime (fun x : SigmaIn => x.1.1) encSigmaIn encSmallILP :=
    (fst _ _).comp (fst _ _)
  have hN : ComputableInPolyTime (fun x : SigmaIn => x.1.2) encSigmaIn encUnary :=
    (snd _ _).comp (fst _ _)
  have hp : ComputableInPolyTime (fun x : SigmaIn => x.1.1.p) encSigmaIn encUnary :=
    computableInPolyTime_smallILP_p.comp hinst
  have hA : ComputableInPolyTime (fun x : SigmaIn => x.1.1.A)
      encSigmaIn (encList (encList encIntBin)) :=
    computableInPolyTime_smallILP_A.comp hinst
  have hm : ComputableInPolyTime (fun x : SigmaIn => x.1.1.A.length) encSigmaIn encUnary :=
    (length_list (encList encIntBin)).comp hA
  have hσCode : ComputableInPolyTime (fun x : SigmaIn => x.2) encSigmaIn encUnary := snd _ _
  have hσlt : ComputableInPolyTime (fun x : SigmaIn => decide (x.2 < x.1.1.A.length ^ x.1.1.p))
      encSigmaIn encBool :=
    binary_lt' (unary_to_binary.comp hσCode) (binary_pow' (unary_to_binary.comp hm) hp)
  refine hσlt.ite' ?_ (const false)
  have hrows : ComputableInPolyTime
      (fun x : SigmaIn => decodeDigits x.1.1.A.length x.1.1.p x.2)
      encSigmaIn (encList encUnary) :=
    computableInPolyTime_decodeDigits.comp ((hm.prod hp).prod hσCode)
  have hB : ComputableInPolyTime
      (fun x : SigmaIn =>
        (decodeDigits x.1.1.A.length x.1.1.p x.2).map fun r => x.1.1.A.getD r [])
      encSigmaIn (encList (encList encIntBin)) :=
    mapWithInput hrows (listGetDWithInput (hA.comp (fst _ _)) (snd _ _) [])
  have hdetB : ComputableInPolyTime
      (fun x : SigmaIn =>
        detList x.1.1.p x.1.2
          ((decodeDigits x.1.1.A.length x.1.1.p x.2).map fun r => x.1.1.A.getD r []))
      encSigmaIn encIntBin :=
    computableInPolyTime_detList.comp ((hp.prod hN).prod hB)
  have hdet0 : ComputableInPolyTime
      (fun x : SigmaIn =>
        decide (detList x.1.1.p x.1.2
          ((decodeDigits x.1.1.A.length x.1.1.p x.2).map fun r => x.1.1.A.getD r []) = 0))
      encSigmaIn encBool :=
    (intBin_isZero.comp hdetB).of_enc_eq fun _ => rfl
  refine hdet0.ite' (const false) ?_
  have hrad : ComputableInPolyTime
      (fun x : SigmaIn => min (x.1.1.p * factCap x.1.1.p x.1.2 + 1) x.1.2)
      encSigmaIn encUnary :=
    unary_min.comp
      ((unary_add' (unary_mul' hp (computableInPolyTime_factCap.comp (hp.prod hN)))
        (const 1)).prod hN)
  have hbox : ComputableInPolyTime
      (fun x : SigmaIn => 2 * min (x.1.1.p * factCap x.1.1.p x.1.2 + 1) x.1.2 + 1)
      encSigmaIn encUnary :=
    unary_add' (unary_mul' (const 2) hrad) (const 1)
  have hbase : ComputableInPolyTime
      (fun x : SigmaIn =>
        (List.range x.1.1.p).map fun j =>
          Rat.floor (Rat.divInt
            (detList x.1.1.p x.1.2
              (cramerMatrix x.1.1 (decodeDigits x.1.1.A.length x.1.1.p x.2)
                ((decodeDigits x.1.1.A.length x.1.1.p x.2).map fun r => x.1.1.A.getD r []) j))
            (detList x.1.1.p x.1.2
              ((decodeDigits x.1.1.A.length x.1.1.p x.2).map fun r => x.1.1.A.getD r []))))
      encSigmaIn (encList encIntBin) := by
    refine mapWithInput (range.comp hp) ?_
    have hnum := computableInPolyTime_detList.comp
      (((hp.comp (fst _ _)).prod (hN.comp (fst _ _))).prod
        (computableInPolyTime_cramerMatrix.comp
          ((((hinst.comp (fst _ _)).prod (hrows.comp (fst _ _))).prod
            (hB.comp (fst _ _))).prod (snd _ _))))
    exact rat_floor' (rat_divInt' hnum (hdetB.comp (fst _ _)))
  refine anyWithInput (range.comp hN) ?_
  have hcand := computableInPolyTime_boxCandidate.comp
    (((((hp.comp (fst _ _)).prod (hrad.comp (fst _ _))).prod (hbox.comp (fst _ _))).prod
      (hbase.comp (fst _ _))).prod (snd _ _))
  exact computableInPolyTime_checkIntSol.comp ((hinst.comp (fst _ _)).prod hcand)

attribute [local irreducible] solveSigmaStep

/-- **Polynomial-time computability of `solveSmallILP`** when the search budget `N` is encoded in
unary (`encUnary`). -/
theorem computableInPolyTime_solveSmallILP :
    ComputableInPolyTime (fun q : SmallILP × ℕ => solveSmallILP q.1 q.2)
      (encPair encSmallILP encUnary) encBool := by
  unfold solveSmallILP
  have hinst : ComputableInPolyTime (fun q : SmallILP × ℕ => q.1)
      (encPair encSmallILP encUnary) encSmallILP := fst _ _
  have hN : ComputableInPolyTime (fun q : SmallILP × ℕ => q.2)
      (encPair encSmallILP encUnary) encUnary := snd _ _
  have hp : ComputableInPolyTime (fun q : SmallILP × ℕ => q.1.p)
      (encPair encSmallILP encUnary) encUnary :=
    computableInPolyTime_smallILP_p.comp hinst
  have hp0 : ComputableInPolyTime (fun q : SmallILP × ℕ => decide (q.1.p = 0))
      (encPair encSmallILP encUnary) encBool :=
    (unary_beq hp (const 0)).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hnil : ComputableInPolyTime (fun q : SmallILP × ℕ => checkIntSol q.1 [])
      (encPair encSmallILP encUnary) encBool :=
    computableInPolyTime_checkIntSol.comp (hinst.prod (const []))
  exact hp0.ite' hnil (anyWithInput (range.comp hN) computableInPolyTime_solveSigmaStep)

end PolyTimeSolver

/-! ### General FPT membership from a padded polynomial-time decider -/

/-- **Padded-decider FPT principle.** If `dec : α × ℕ → Bool` is polynomial-time with its second
argument in unary, `ν : α → ℕ` is computable in unary in polynomial time and bounded by `F (κ a)`,
and `dec (a, 2 ^ ν a)` decides `A`, then `A ∈ FPT enc κ`. -/
theorem mem_FPT_of_padded_decider {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α}
    {dec : α × ℕ → Bool} {ν : α → ℕ} (F : ℕ → ℕ)
    (hdec : ComputableInPolyTime dec (encPair enc encUnary) encBool)
    (hν : ComputableInPolyTime ν enc encUnary)
    (hν_le : ∀ a, ν a ≤ F (κ a))
    (hcorr : ∀ a, dec (a, 2 ^ ν a) = true ↔ a ∈ A) :
    A ∈ FPT enc κ := by
  obtain ⟨C, D, hO⟩ := hdec.exists_computableInO_pad hν
  refine ⟨fun k => C * 2 ^ (D * F k), D,
    DecidableInTimeO.of_computableInO hO (fun a => (hcorr a).symm) fun a => ?_⟩
  have hpow : 2 ^ (D * ν a) ≤ 2 ^ (D * F (κ a)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left D (hν_le a))
  have hmul : C * 2 ^ (D * ν a) * ((enc a).length + 1) ^ D ≤
      C * 2 ^ (D * F (κ a)) * ((enc a).length + 1) ^ D :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hpow)
  exact_mod_cast hmul

end Papers.arxiv_2111_06267
