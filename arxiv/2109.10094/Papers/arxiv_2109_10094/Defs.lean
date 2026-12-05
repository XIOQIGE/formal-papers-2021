module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Raja, Sumukha Bharadwaj G V, "On the
   Hardness of the Determinant: Sum of Regular Set-Multilinear Circuits", arXiv:2109.10094,
   https://arxiv.org/abs/2109.10094. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Circuit
public import CslibFrontier.Computability.Circuit.InnerSize
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinear
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Regular Set-Multilinear Circuits and Determinants

This module formalizes the foundational definitions and basic algebraic facts of
`arXiv:2109.10094` (*On the Hardness of the Determinant: Sum of Regular Set-Multilinear Circuits*,
by S. Raja and Sumukha Bharadwaj G V):

* **Definition 1** (`main.tex:164-167`): Regular set-multilinear arithmetic circuits with respect
  to a variable partition `blk : Fin m → Fin d` and permutation `σ : Equiv.Perm (Fin d)`,
  encoded via contiguous intervals `RegInterval d` on `Cslib.Circuits.Circuit (arithSignature K)`.
* **Definition 2** (`main.tex:196-206`): Commutative determinant `DET_n` and permanent `PERM_n`
  (directly reusing `Cslib.Circuits.Arithmetic.genericMatrix`), together with the noncommutative
  Cayley determinant `cayleyDet` and Cayley permanent `cayleyPerm` in
  `FreeAlgebra K (Fin (n * n))`.
* **Facts 1–3** (`main.tex:214-216`): Multiplicativity of `Matrix.det`, determinant of permutation
  matrices in `{1, -1}`, and multiplicativity of `Equiv.Perm.sign`.
* **Soundness & Abelianization Injectivity**: Every regular set-multilinear circuit computes a
  set-multilinear polynomial (`MvPolynomial.IsSetMultilinear`), and for `σ = 1` its noncommutative
  polynomial is uniquely determined by its commutative polynomial; hence computing commutative
  `DET_n` w.r.t. the identity ordering implies computing noncommutative `cayleyDet`.

## Main definitions

* `Papers.arxiv_2109_10094.rowBlock`: row-wise partition of the `n * n` matrix variables.
* `Papers.arxiv_2109_10094.RegInterval`: contiguous intervals `[lo, hi)` (or empty) in `Fin d`.
* `Papers.arxiv_2109_10094.wireInterval`: bottom-up interval assignment on an arithmetic program.
* `Papers.arxiv_2109_10094.IsRegularSetMultilinear`: syntactic regular set-multilinear predicate.
* `Papers.arxiv_2109_10094.RegularCircuit`: bundled regular set-multilinear circuit over `n × n`
  matrix variables.
* `Papers.arxiv_2109_10094.cayleyDet`, `Papers.arxiv_2109_10094.cayleyPerm`: noncommutative
  Cayley determinant and permanent in `FreeAlgebra K (Fin (n * n))`.

## Main results

* `Papers.arxiv_2109_10094.det_genericMatrix_eq_sum`,
  `Papers.arxiv_2109_10094.permanent_genericMatrix_eq_sum`: explicit Leibniz and permanent sums.
* `Papers.arxiv_2109_10094.fact1_det_mul`, `Papers.arxiv_2109_10094.fact2_det_permMatrix`,
  `Papers.arxiv_2109_10094.fact3_sign_mul`: Facts 1–3 of `main.tex:214-216`.
* `Papers.arxiv_2109_10094.IsRegularSetMultilinear.isSetMultilinear_polynomial`: semantic
  set-multilinearity of regular set-multilinear circuits.
* `Papers.arxiv_2109_10094.IsRegularSetMultilinear.noncommPolynomial_eq_cayleyDet`: a regular
  set-multilinear circuit w.r.t. `1` computing `DET_n` computes `cayleyDet` noncommutatively.
-/

public section

namespace Papers.arxiv_2109_10094

open Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Row-wise Variable Partition -/

/-- Row-wise partition of the `n * n` matrix variables (in row-major order `finProdFinEquiv`):
variable `x_{i, j}` belongs to block `i`. -/
@[expose] def rowBlock (n : ℕ) (k : Fin (n * n)) : Fin n :=
  (finProdFinEquiv.symm k).1

/-- Evaluating `rowBlock` on `finProdFinEquiv (i, j)` recovers the row index `i`. -/
@[simp] theorem rowBlock_finProdFinEquiv (n : ℕ) (i j : Fin n) :
    rowBlock n (finProdFinEquiv (i, j)) = i := by
  simp [rowBlock]

/-! ### Contiguous Intervals in a Permutation Ordering -/

/-- A contiguous interval of positions in `{0, ..., d - 1}`: either empty (`empty`) or a nonempty
half-open range `[lo, hi)` with `lo < hi ≤ d`. -/
inductive RegInterval (d : ℕ) : Type
  /-- The empty interval (corresponding to field constants). -/
  | empty : RegInterval d
  /-- The nonempty contiguous interval `[lo, hi)`. -/
  | range (lo hi : ℕ) (hlo : lo < hi) (hhi : hi ≤ d) : RegInterval d
  deriving DecidableEq

namespace RegInterval

variable {d : ℕ}

/-- The singleton interval `{p}` at position `p : Fin d`. -/
def singleton (p : Fin d) : RegInterval d :=
  .range p.val (p.val + 1) (Nat.lt_succ_self p.val) p.isLt

/-- The full interval covering all `d` positions `{0, ..., d - 1}` (empty when `d = 0`). -/
def full (d : ℕ) : RegInterval d :=
  if h : 0 < d then .range 0 d h le_rfl else .empty

/-- Concatenation of two adjacent intervals in left-to-right order. The empty interval acts as a
two-sided identity; two nonempty intervals concatenate iff the first ends where the second
starts. -/
def append? : RegInterval d → RegInterval d → Option (RegInterval d)
  | .empty, I => some I
  | I, .empty => some I
  | .range a b hab _, .range c e hce he =>
      if _ : b = c then some (.range a e (by omega) he) else none

/-- Reversing an interval inside `{0, ..., d - 1}` sends `[a, b)` to `[d - b, d - a)`. -/
def rev : RegInterval d → RegInterval d
  | .empty => .empty
  | .range a b hab hb => .range (d - b) (d - a) (by omega) (by omega)

/-- The ordered list of block indices in `I` under the permutation ordering
`(σ 0, σ 1, ..., σ (d - 1))`. -/
def toList (σ : Equiv.Perm (Fin d)) : RegInterval d → List (Fin d)
  | .empty => []
  | .range a b _ hb => List.ofFn fun i : Fin (b - a) ↦ σ ⟨a + i.val, by omega⟩

/-- The finite set of block indices belonging to `I` under `σ`. -/
def toFinset (σ : Equiv.Perm (Fin d)) (I : RegInterval d) : Finset (Fin d) :=
  (I.toList σ).toFinset

/-- Reversing the permutation ordering `(σ 0, ..., σ (d - 1))` to `(σ (d - 1), ..., σ 0)`. -/
def revPerm (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d) :=
  Fin.revPerm.trans σ

@[simp] theorem revPerm_apply (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    revPerm σ i = σ i.rev := by
  rfl

@[simp] theorem revPerm_symm_apply (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    (revPerm σ).symm i = (σ.symm i).rev := by
  rfl

@[simp] theorem append?_empty_left (I : RegInterval d) : append? .empty I = some I := by
  cases I <;> rfl

@[simp] theorem append?_empty_right (I : RegInterval d) : append? I .empty = some I := by
  cases I <;> rfl

/-- Definitional characterization of `RegInterval.singleton`. -/
theorem singleton_eq (p : Fin d) :
    singleton p = .range p.val (p.val + 1) (Nat.lt_succ_self p.val) p.isLt := by
  rfl

/-- `RegInterval.full 0 = .empty`. -/
@[simp] theorem full_zero : full 0 = .empty := by
  simp [full]

/-- `RegInterval.full d = .range 0 d h le_rfl` for `0 < d`. -/
theorem full_of_pos {d : ℕ} (h : 0 < d) : full d = .range 0 d h le_rfl := by
  simp [full, h]

/-- Concatenation formula on two nonempty ranges. -/
theorem append?_range {a b c e : ℕ} (hab : a < b) (hb : b ≤ d) (hce : c < e) (he : e ≤ d) :
    (RegInterval.range a b hab hb).append? (.range c e hce he) =
      if _ : b = c then some (.range a e (by omega) he) else none := by
  rfl

/-- Reversal formula on a nonempty range. -/
theorem rev_range {a b : ℕ} (hab : a < b) (hb : b ≤ d) :
    (RegInterval.range a b hab hb).rev = .range (d - b) (d - a) (by omega) (by omega) := by
  rfl

/-- Reversal is involutive on `RegInterval d`. -/
@[simp] theorem rev_rev (I : RegInterval d) : I.rev.rev = I := by
  cases I with
  | empty => rfl
  | range a b hab hb =>
    simp only [rev]
    congr 1 <;> omega

/-- Reversal is injective on `RegInterval d`. -/
theorem rev_injective : Function.Injective (RegInterval.rev : RegInterval d → RegInterval d) :=
  Function.LeftInverse.injective rev_rev

@[simp] theorem rev_empty : (RegInterval.empty : RegInterval d).rev = .empty := by
  rfl

@[simp] theorem rev_singleton (p : Fin d) : (singleton p).rev = singleton p.rev := by
  simp only [singleton, rev, Fin.val_rev]
  congr 1; omega

@[simp] theorem rev_full (d : ℕ) : (full d).rev = full d := by
  unfold full
  split_ifs with h
  · simp only [rev, Nat.sub_self, Nat.sub_zero]
  · rfl

/-- Reversal swaps the order of interval concatenation. -/
theorem append?_rev {I₁ I₂ I : RegInterval d} (h : I₁.append? I₂ = some I) :
    I₂.rev.append? I₁.rev = some I.rev := by
  cases I₁ with
  | empty =>
    simp only [append?_empty_left, Option.some.injEq] at h
    subst h
    simp
  | range a b hab hb =>
    cases I₂ with
    | empty =>
      simp only [append?_empty_right, Option.some.injEq] at h
      subst h
      simp
    | range c e hce he =>
      simp only [append?] at h
      split_ifs at h with hbc
      · obtain rfl := Option.some.inj h
        simp only [rev, append?]
        rw [dite_eq_left (by omega)]

/-- Exact `Option`-level commutation between reversal and concatenation. -/
theorem append?_rev_eq (I₁ I₂ : RegInterval d) :
    I₂.rev.append? I₁.rev = (I₁.append? I₂).map RegInterval.rev := by
  cases h : I₁.append? I₂ with
  | some I =>
    simp only [Option.map_some]
    exact append?_rev h
  | none =>
    simp only [Option.map_none]
    cases h' : I₂.rev.append? I₁.rev with
    | none => rfl
    | some J =>
      have hback := append?_rev h'
      rw [rev_rev, rev_rev, h] at hback
      nomatch hback

@[simp] theorem toList_empty (σ : Equiv.Perm (Fin d)) :
    (RegInterval.empty : RegInterval d).toList σ = [] := by
  rfl

@[simp] theorem toList_singleton (σ : Equiv.Perm (Fin d)) (p : Fin d) :
    (singleton p).toList σ = [σ p] := by
  simp only [singleton, toList]
  have h1 : p.val + 1 - p.val = 1 := by omega
  refine List.ext_getElem (by simp [h1]) fun i hi _ ↦ ?_
  have hi0 : i = 0 := by simp [h1] at hi; omega
  subst hi0
  simp

/-- The full interval lists all blocks in the `σ`-ordering `List.ofFn σ`. -/
theorem toList_full (σ : Equiv.Perm (Fin d)) :
    (full d).toList σ = List.ofFn σ := by
  unfold full
  split_ifs with h
  · refine List.ext_getElem (by simp [toList]) fun i hi _ ↦ ?_
    simp [toList]
  · have hd : d = 0 := by omega
    subst hd
    rfl

/-- Concatenating adjacent intervals concatenates their ordered block lists. -/
theorem toList_of_append? {I₁ I₂ I : RegInterval d} (h : I₁.append? I₂ = some I)
    (σ : Equiv.Perm (Fin d)) :
    I.toList σ = I₁.toList σ ++ I₂.toList σ := by
  cases I₁ with
  | empty =>
    simp only [append?_empty_left, Option.some.injEq] at h
    subst h
    simp
  | range a b hab hb =>
    cases I₂ with
    | empty =>
      simp only [append?_empty_right, Option.some.injEq] at h
      subst h
      simp
    | range c e hce he =>
      simp only [append?] at h
      split_ifs at h with hbc
      · obtain rfl := Option.some.inj h
        subst hbc
        refine List.ext_getElem (by simp [toList]; omega) fun i hi _ ↦ ?_
        simp only [toList, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
        split_ifs with hilt
        · rfl
        · congr 1
          ext
          dsimp only
          omega

/-- The ordered block list of a reversed interval under `revPerm σ` is the reversed list. -/
theorem toList_rev (σ : Equiv.Perm (Fin d)) (I : RegInterval d) :
    I.rev.toList (revPerm σ) = (I.toList σ).reverse := by
  cases I with
  | empty => rfl
  | range a b hab hb =>
    refine List.ext_getElem (by simp [rev, toList]; omega) fun i hi _ ↦ ?_
    have hi' : i < b - a := by
      simp only [rev, toList, List.length_ofFn] at hi
      omega
    simp only [rev, toList, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn,
      revPerm_apply, Fin.rev]
    congr 1
    ext
    dsimp only
    omega

/-- The block list of any interval has no duplicate blocks. -/
theorem toList_nodup (σ : Equiv.Perm (Fin d)) (I : RegInterval d) :
    (I.toList σ).Nodup := by
  cases I with
  | empty => exact List.nodup_nil
  | range a b hab hb =>
    rw [toList, List.nodup_ofFn]
    intro i j hij
    have hval := congrArg Fin.val (σ.injective hij)
    ext
    dsimp only at hval
    omega

/-- Concatenating adjacent intervals produces disjoint block sets. -/
theorem disjoint_toFinset_of_append? {I₁ I₂ I : RegInterval d} (h : I₁.append? I₂ = some I)
    (σ : Equiv.Perm (Fin d)) :
    Disjoint (I₁.toFinset σ) (I₂.toFinset σ) := by
  have hnodup := toList_nodup σ I
  rw [toList_of_append? h σ, List.nodup_append] at hnodup
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [toFinset, List.mem_toFinset] at hx₁ hx₂
  exact hnodup.2.2 x hx₁ x hx₂ rfl

/-- The block set of a concatenated interval is the union of the component block sets. -/
theorem toFinset_of_append? {I₁ I₂ I : RegInterval d} (h : I₁.append? I₂ = some I)
    (σ : Equiv.Perm (Fin d)) :
    I.toFinset σ = I₁.toFinset σ ∪ I₂.toFinset σ := by
  ext x
  simp only [toFinset, toList_of_append? h σ, List.mem_toFinset, List.mem_append,
    Finset.mem_union]

@[simp] theorem toFinset_empty (σ : Equiv.Perm (Fin d)) :
    (RegInterval.empty : RegInterval d).toFinset σ = ∅ := by
  rfl

@[simp] theorem toFinset_singleton (σ : Equiv.Perm (Fin d)) (p : Fin d) :
    (singleton p).toFinset σ = {σ p} := by
  simp [toFinset]

@[simp] theorem toFinset_full (σ : Equiv.Perm (Fin d)) :
    (full d).toFinset σ = Finset.univ := by
  ext x
  simp only [toFinset, toList_full, List.mem_toFinset, List.mem_ofFn, Finset.mem_univ, iff_true]
  exact ⟨σ.symm x, σ.apply_symm_apply x⟩

end RegInterval

/-! ### Regular Set-Multilinear Arithmetic Circuits (Definition 1, `main.tex:164-167`) -/

section RegularCircuits

variable {K : Type*} {m d g : ℕ}

/-- Interval-tracking interpretation on the arithmetic signature: constants receive the empty
interval, sum gates require identical child intervals, and product gates concatenate adjacent
intervals in left-to-right order (`main.tex:174-181`). -/
def regIntervalInterp (K : Type*) (d : ℕ) :
    Interpretation (arithSignature K) (Option (RegInterval d))
  | .const _, _ => some .empty
  | .add, x =>
      match x 0, x 1 with
      | some I₁, some I₂ => if I₁ = I₂ then some I₁ else none
      | _, _ => none
  | .mul, x =>
      match x 0, x 1 with
      | some I₁, some I₂ => I₁.append? I₂
      | _, _ => none

/-- Evaluating `regIntervalInterp` on a constant gate returns `some .empty`. -/
@[simp] theorem regIntervalInterp_const (K : Type*) (d : ℕ) (a : K)
    (x : Fin 0 → Option (RegInterval d)) :
    regIntervalInterp K d (.const a) x = some .empty := by
  rfl

/-- Evaluating `regIntervalInterp` on an addition gate checks child interval equality. -/
@[simp] theorem regIntervalInterp_add (K : Type*) (d : ℕ)
    (x : Fin 2 → Option (RegInterval d)) :
    regIntervalInterp K d .add x =
      match x 0, x 1 with
      | some I₁, some I₂ => if I₁ = I₂ then some I₁ else none
      | _, _ => none := by
  rfl

/-- Evaluating `regIntervalInterp` on a multiplication gate concatenates child intervals. -/
@[simp] theorem regIntervalInterp_mul (K : Type*) (d : ℕ)
    (x : Fin 2 → Option (RegInterval d)) :
    regIntervalInterp K d .mul x =
      match x 0, x 1 with
      | some I₁, some I₂ => I₁.append? I₂
      | _, _ => none := by
  rfl

/-- The interval associated with each wire of an arithmetic program `p` under block partition
`blk : Fin m → Fin d` and permutation `σ : Equiv.Perm (Fin d)`. Returns `none` if a gate violates
the regular set-multilinear interval discipline. -/
def wireInterval (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p : Program (arithSignature K) m g) (w : Wire m g) : Option (RegInterval d) :=
  p.trace (regIntervalInterp K d) (fun k ↦ some (RegInterval.singleton (σ.symm (blk k)))) w

@[simp] theorem wireInterval_input (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p : Program (arithSignature K) m g) (k : Fin m) :
    wireInterval blk σ p (.input k) = some (RegInterval.singleton (σ.symm (blk k))) := by
  rfl

@[simp] theorem wireInterval_gate_castSucc (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p : Program (arithSignature K) m g) (line : Line (arithSignature K) m g) (w : Wire m g) :
    wireInterval blk σ (p.gate line) w.castSucc = wireInterval blk σ p w :=
  p.trace_gate_castSucc line _ _ w

/-- Evaluating `wireInterval` on the last gate of a program applies `regIntervalInterp` to its
input wires. -/
theorem wireInterval_gate_last (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p : Program (arithSignature K) m g) (line : Line (arithSignature K) m g) :
    wireInterval blk σ (p.gate line) (.gate (Fin.last g)) =
      regIntervalInterp K d line.op (wireInterval blk σ p ∘ line.wires) := by
  change (p.gate line).eval _ _ (Fin.last g) = _
  rw [Program.eval_gate_last]
  rfl

/-- Appending a second program preserves `wireInterval` on wires of the first program. -/
theorem wireInterval_append_castAdd {g₁ g₂ : ℕ} (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p₁ : Program (arithSignature K) m g₁) (p₂ : Program (arithSignature K) m g₂) (w : Wire m g₁) :
    wireInterval blk σ (p₁.append Wire.input p₂) (w.castAdd g₂) = wireInterval blk σ p₁ w :=
  Program.trace_append_castAdd p₁ Wire.input _ _ p₂ w

/-- Appending a second program on shared inputs preserves `wireInterval` on wires of the second
program. -/
theorem wireInterval_append_appendedWire {g₁ g₂ : ℕ} (blk : Fin m → Fin d)
    (σ : Equiv.Perm (Fin d)) (p₁ : Program (arithSignature K) m g₁)
    (p₂ : Program (arithSignature K) m g₂) (w : Wire m g₂) :
    wireInterval blk σ (p₁.append Wire.input p₂) (Program.appendedWire Wire.input w) =
      wireInterval blk σ p₂ w :=
  Program.trace_append_appendedWire p₁ Wire.input _ _ p₂ w

/-- Relabeling inputs of a program preserves `wireInterval` whenever the relabeling matches the
block-and-permutation input assignment. -/
theorem wireInterval_mapInputs {m' : ℕ} {blk : Fin m → Fin d} {blk' : Fin m' → Fin d}
    {σ σ' : Equiv.Perm (Fin d)} (f : Fin m → Fin m')
    (hf : ∀ k, σ'.symm (blk' (f k)) = σ.symm (blk k))
    (p : Program (arithSignature K) m g) (w : Wire m g) :
    wireInterval blk' σ' (p.mapInputs f) (w.mapInputs f) = wireInterval blk σ p w := by
  cases w with
  | input k =>
    simp [wireInterval_input, hf k]
  | gate k =>
    change (p.mapInputs f).eval (regIntervalInterp K d)
        (fun j ↦ some (RegInterval.singleton (σ'.symm (blk' j)))) k =
      p.eval (regIntervalInterp K d) (fun j ↦ some (RegInterval.singleton (σ.symm (blk j)))) k
    rw [Program.eval_mapInputs]
    congr 1
    funext j
    simp [hf j]

/-- **Definition 1 (`main.tex:164-167`)**: A straight-line arithmetic program `p` is *regular
set-multilinear* w.r.t. `(blk, σ)` if every internal gate has a valid contiguous interval under
`σ`. -/
def IsRegularProgram (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p : Program (arithSignature K) m g) : Prop :=
  ∀ k : Fin g, (wireInterval blk σ p (.gate k)).isSome

/-- Construct `IsRegularProgram` from per-gate interval validity. -/
theorem isRegularProgram_of_forall {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    {p : Program (arithSignature K) m g}
    (h : ∀ k : Fin g, (wireInterval blk σ p (.gate k)).isSome) :
    IsRegularProgram blk σ p :=
  h

/-- Every internal gate of a regular program carries a valid interval. -/
theorem IsRegularProgram.gate_isSome {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    {p : Program (arithSignature K) m g} (hp : IsRegularProgram blk σ p) (k : Fin g) :
    (wireInterval blk σ p (.gate k)).isSome :=
  hp k

/-- Every wire of a regular program carries a valid interval. -/
theorem IsRegularProgram.wire_isSome {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    {p : Program (arithSignature K) m g} (hp : IsRegularProgram blk σ p) (w : Wire m g) :
    (wireInterval blk σ p w).isSome := by
  cases w with
  | input k => simp [wireInterval]
  | gate k => exact hp k

/-- The empty program is vacuously regular. -/
theorem isRegularProgram_empty (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d)) :
    IsRegularProgram blk σ (.empty : Program (arithSignature K) m 0) :=
  fun k ↦ k.elim0

/-- Appending a valid gate to a regular program yields a regular program. -/
theorem isRegularProgram_gate_iff {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    {p : Program (arithSignature K) m g} {line : Line (arithSignature K) m g} :
    IsRegularProgram blk σ (p.gate line) ↔
      IsRegularProgram blk σ p ∧
        (regIntervalInterp K d line.op (wireInterval blk σ p ∘ line.wires)).isSome := by
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hk := h k.castSucc
      rwa [← Wire.castSucc_gate, wireInterval_gate_castSucc] at hk
    · have hlast := h (Fin.last g)
      rwa [wireInterval_gate_last] at hlast
  · rintro ⟨hp, hlast⟩ k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rwa [wireInterval_gate_last]
    · rw [← Wire.castSucc_gate, wireInterval_gate_castSucc]
      exact hp j

/-- **Definition 1 (`main.tex:164-167`)**: An arithmetic circuit `c` is a *regular set-multilinear
circuit* with respect to variable partition `blk : Fin m → Fin d` and permutation
`σ : Equiv.Perm (Fin d)` if every internal gate carries a valid `σ`-interval and the output wire
carries the full interval `[0, d)`. -/
structure IsRegularSetMultilinear (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (c : Circuit (arithSignature K) m 1) : Prop where
  /-- Every internal gate of `c.program` carries a valid `σ`-interval. -/
  program_regular : IsRegularProgram blk σ c.program
  /-- The output wire carries the full interval `[0, d)`. -/
  output_full : wireInterval blk σ c.program (c.outputs 0) = some (RegInterval.full d)

/-- Adding a constant gate does not change the number of inner gates of an arithmetic program. -/
theorem card_innerGates_gate_const {m g : ℕ} (p : Program (arithSignature K) m g) (a : K) :
    (p.gate ⟨.const a, Fin.elim0⟩).innerGates.card = p.innerGates.card := by
  have heq : (p.gate ⟨.const a, Fin.elim0⟩).innerGates = p.innerGates.map Fin.castSuccEmb := by
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [Program.innerGates]
    · simp [Program.innerGates]
  rw [heq, Finset.card_map]

/-- Adding an addition gate increases `innerGates.card` by `1`. -/
theorem card_innerGates_gate_add {m g : ℕ} (p : Program (arithSignature K) m g)
    (wires : Fin 2 → Wire m g) :
    (p.gate ⟨.add, wires⟩).innerGates.card = p.innerGates.card + 1 := by
  have heq : (p.gate ⟨.add, wires⟩).innerGates =
      insert (Fin.last g) (p.innerGates.map Fin.castSuccEmb) := by
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [Program.innerGates]
    · simp [Program.innerGates, Fin.castSucc_ne_last]
  rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map]

/-- Adding a multiplication gate increases `innerGates.card` by `1`. -/
theorem card_innerGates_gate_mul {m g : ℕ} (p : Program (arithSignature K) m g)
    (wires : Fin 2 → Wire m g) :
    (p.gate ⟨.mul, wires⟩).innerGates.card = p.innerGates.card + 1 := by
  have heq : (p.gate ⟨.mul, wires⟩).innerGates =
      insert (Fin.last g) (p.innerGates.map Fin.castSuccEmb) := by
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [Program.innerGates]
    · simp [Program.innerGates, Fin.castSucc_ne_last]
  rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map]

/-- Appending two programs sums their inner-gate counts. -/
theorem card_innerGates_append {σ : Signature} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) :
    (p.append feed q).innerGates.card = p.innerGates.card + q.innerGates.card := by
  induction q with
  | empty =>
    rw [Program.append]
    simp [Program.innerGates]
  | @gate g₂ q line ih =>
    have hstep (r : Program σ n (g₁ + g₂)) (l : Line σ n (g₁ + g₂)) :
        (r.gate l).innerGates.card = r.innerGates.card + if σ.Arity l.op ≠ 0 then 1 else 0 := by
      split_ifs with hne
      · have heq : (r.gate l).innerGates =
            insert (Fin.last (g₁ + g₂)) (r.innerGates.map Fin.castSuccEmb) := by
          ext j
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simp [Program.innerGates, hne]
          · simp [Program.innerGates, Fin.castSucc_ne_last]
        rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map]
      · have heq : (r.gate l).innerGates = r.innerGates.map Fin.castSuccEmb := by
          ext j
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simp [Program.innerGates, hne]
          · simp [Program.innerGates]
        rw [heq, Finset.card_map, Nat.add_zero]
    have hqstep : (q.gate line).innerGates.card =
        q.innerGates.card + if σ.Arity line.op ≠ 0 then 1 else 0 := by
      split_ifs with hne
      · have heq : (q.gate line).innerGates =
            insert (Fin.last g₂) (q.innerGates.map Fin.castSuccEmb) := by
          ext j
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simp [Program.innerGates, hne]
          · simp [Program.innerGates, Fin.castSucc_ne_last]
        rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map]
      · have heq : (q.gate line).innerGates = q.innerGates.map Fin.castSuccEmb := by
          ext j
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simp [Program.innerGates, hne]
          · simp [Program.innerGates]
        rw [heq, Finset.card_map, Nat.add_zero]
    rw [Program.append, hstep, hqstep, ih, Line.mapWires_op, Nat.add_assoc]

/-- A bundled regular set-multilinear circuit over the `n × n` matrix variables partitioned by
rows (`rowBlock n`). -/
structure RegularCircuit (K : Type*) (n : ℕ) where
  /-- The ordering permutation `σ ∈ S_n`. -/
  perm : Equiv.Perm (Fin n)
  /-- The underlying arithmetic circuit on `n * n` variables. -/
  circuit : Circuit (arithSignature K) (n * n) 1
  /-- Proof that `circuit` is regular set-multilinear w.r.t. `(rowBlock n, perm)`. -/
  isRegular : IsRegularSetMultilinear (rowBlock n) perm circuit

/-- The inner size (count of `+` and `×` gates) of a sum `C₁ + ⋯ + C_k` of `k` regular
set-multilinear circuits, including the `k - 1` top-level addition gates. -/
def sumInnerSize {K : Type*} {n k : ℕ} (Cs : Fin k → RegularCircuit K n) : ℕ :=
  (∑ r : Fin k, (Cs r).circuit.innerSize) + (k - 1)

/-- The total gate count (including constant leaves) of a sum `C₁ + ⋯ + C_k` of `k` regular
set-multilinear circuits, including the `k - 1` top-level addition gates. -/
def sumTotalSize {K : Type*} {n k : ℕ} (Cs : Fin k → RegularCircuit K n) : ℕ :=
  (∑ r : Fin k, (Cs r).circuit.size) + (k - 1)

/-- Expansion formula for `sumInnerSize`. -/
theorem sumInnerSize_eq {K : Type*} {n k : ℕ} (Cs : Fin k → RegularCircuit K n) :
    sumInnerSize Cs = (∑ r : Fin k, (Cs r).circuit.innerSize) + (k - 1) := by
  rfl

/-- Expansion formula for `sumTotalSize`. -/
theorem sumTotalSize_eq {K : Type*} {n k : ℕ} (Cs : Fin k → RegularCircuit K n) :
    sumTotalSize Cs = (∑ r : Fin k, (Cs r).circuit.size) + (k - 1) := by
  rfl

end RegularCircuits

/-! ### Commutative & Noncommutative Determinant and Permanent (Definition 2 & Facts 1–3) -/

section DetPerm

variable {K : Type*}

/-- **Definition 2 (`main.tex:200`)**: The commutative determinant of `genericMatrix K n` expands
as `∑ σ ∈ S_n, sgn(σ) • ∏ i, x_{i, σ(i)}`. -/
theorem det_genericMatrix_eq_sum [CommRing K] (n : ℕ) :
    (genericMatrix K n).det =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        ∏ i : Fin n,
          (MvPolynomial.X (finProdFinEquiv (i, σ i)) : MvPolynomial (Fin (n * n)) K) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rfl

/-- **Definition 2 (`main.tex:201`)**: The commutative permanent of `genericMatrix K n` expands
as `∑ σ ∈ S_n, ∏ i, x_{i, σ(i)}`. -/
theorem permanent_genericMatrix_eq_sum [CommSemiring K] (n : ℕ) :
    (genericMatrix K n).permanent =
      ∑ σ : Equiv.Perm (Fin n),
        ∏ i : Fin n,
          (MvPolynomial.X (finProdFinEquiv (i, σ i)) : MvPolynomial (Fin (n * n)) K) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rfl

/-- **Fact 1 (`main.tex:214`)**: `det (A * B) = det A * det B`. -/
theorem fact1_det_mul [CommRing K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

/-- **Fact 2 (`main.tex:215`)**: The determinant of a permutation matrix is `1` or `-1`. -/
theorem fact2_det_permMatrix [CommRing K] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.permMatrix K).det = 1 ∨ (σ.permMatrix K).det = -1 := by
  have hsub : σ.permMatrix K = (1 : Matrix (Fin n) (Fin n) K).submatrix σ id := by
    ext i j
    simp [Equiv.Perm.permMatrix, Matrix.one_apply, eq_comm]
  rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- **Fact 3 (`main.tex:216`)**: `sign (τ * σ) = sign τ * sign σ`. -/
theorem fact3_sign_mul {n : ℕ} (τ σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (τ * σ) = Equiv.Perm.sign τ * Equiv.Perm.sign σ :=
  map_mul Equiv.Perm.sign τ σ

/-- The noncommutative **Cayley determinant** `CDET_n(X)` in `FreeAlgebra K (Fin (n * n))`
(`main.tex:206`): products are ordered by increasing row index `0, 1, ..., n - 1`. -/
noncomputable def cayleyDet (K : Type*) [CommRing K] (n : ℕ) :
    FreeAlgebra K (Fin (n * n)) :=
  ∑ σ : Equiv.Perm (Fin n),
    Equiv.Perm.sign σ •
      (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι K (finProdFinEquiv (i, σ i))).prod

/-- Expansion formula for `cayleyDet`. -/
theorem cayleyDet_eq_sum [CommRing K] (n : ℕ) :
    cayleyDet K n = ∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ •
        (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι K (finProdFinEquiv (i, σ i))).prod := by
  rfl

/-- The noncommutative **Cayley permanent** `CPERM_n(Y)` in `FreeAlgebra K (Fin (n * n))`
(`main.tex:244`): products are ordered by increasing row index `0, 1, ..., n - 1`. -/
noncomputable def cayleyPerm (K : Type*) [CommSemiring K] (n : ℕ) :
    FreeAlgebra K (Fin (n * n)) :=
  ∑ σ : Equiv.Perm (Fin n),
    (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι K (finProdFinEquiv (i, σ i))).prod

/-- Expansion formula for `cayleyPerm`. -/
theorem cayleyPerm_eq_sum [CommSemiring K] (n : ℕ) :
    cayleyPerm K n = ∑ σ : Equiv.Perm (Fin n),
      (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι K (finProdFinEquiv (i, σ i))).prod := by
  rfl

/-- Helper: product of `List.ofFn f` in a commutative monoid equals `∏ i, f i`. -/
private theorem list_prod_ofFn_eq_finset_prod {M : Type*} [CommMonoid M] :
    ∀ {n : ℕ} (f : Fin n → M), (List.ofFn f).prod = ∏ i : Fin n, f i
  | 0, _ => by simp
  | _ + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, list_prod_ofFn_eq_finset_prod]

/-- Abelianizing `cayleyDet K n` recovers the commutative determinant `(genericMatrix K n).det`. -/
theorem lift_X_cayleyDet [CommRing K] (n : ℕ) :
    FreeAlgebra.lift K MvPolynomial.X (cayleyDet K n) = (genericMatrix K n).det := by
  rw [cayleyDet, det_genericMatrix_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_list_prod, List.map_ofFn,
    list_prod_ofFn_eq_finset_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Abelianizing `cayleyPerm K n` recovers the commutative permanent
`(genericMatrix K n).permanent`. -/
theorem lift_X_cayleyPerm [CommSemiring K] (n : ℕ) :
    FreeAlgebra.lift K MvPolynomial.X (cayleyPerm K n) = (genericMatrix K n).permanent := by
  rw [cayleyPerm, permanent_genericMatrix_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_list_prod, List.map_ofFn, list_prod_ofFn_eq_finset_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- `cayleyDet K 0 = 1`. -/
@[simp] theorem cayleyDet_zero [CommRing K] : cayleyDet K 0 = 1 := by
  simp [cayleyDet]

/-- `cayleyPerm K 0 = 1`. -/
@[simp] theorem cayleyPerm_zero [CommSemiring K] : cayleyPerm K 0 = 1 := by
  simp [cayleyPerm]

end DetPerm

/-! ### Semantic Soundness and Abelianization Injectivity -/

section Soundness

variable {K : Type*} [CommSemiring K] {m d g : ℕ}

/-- Every wire of an arithmetic program with a valid `σ`-interval computes a set-multilinear
polynomial on that interval's block set. -/
theorem isSetMultilinear_of_wireInterval {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    (p : Program (arithSignature K) m g) (w : Wire m g) {I : RegInterval d}
    (hI : wireInterval blk σ p w = some I) :
    MvPolynomial.IsSetMultilinear blk (I.toFinset σ)
      (p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w) := by
  induction p generalizing I with
  | empty =>
    cases w with
    | input k =>
      simp only [wireInterval_input, Option.some.injEq] at hI
      subst hI
      simpa [Program.trace, RegInterval.toFinset_singleton] using
        MvPolynomial.isSetMultilinear_X blk k
    | gate k => exact k.elim0
  | gate p line ih =>
    induction w using Wire.lastCases with
    | castSucc w =>
      rw [wireInterval_gate_castSucc] at hI
      rw [Program.trace_gate_castSucc]
      exact ih w hI
    | last =>
      rw [wireInterval_gate_last] at hI
      change MvPolynomial.IsSetMultilinear blk (I.toFinset σ)
        ((p.gate line).eval _ _ (Fin.last _))
      rw [Program.eval_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const a =>
        simp only [regIntervalInterp, Option.some.injEq] at hI
        subst hI
        simpa [Line.eval, arithInterpretationWith] using MvPolynomial.isSetMultilinear_C blk a
      | add =>
        simp only [regIntervalInterp, Function.comp_apply] at hI
        cases h0 : wireInterval blk σ p (wires 0) with
        | none => simp [h0] at hI
        | some I₁ =>
          cases h1 : wireInterval blk σ p (wires 1) with
          | none => simp [h0, h1] at hI
          | some I₂ =>
            simp only [h0, h1] at hI
            split_ifs at hI with heq
            · obtain rfl := Option.some.inj hI
              subst heq
              exact (ih (wires 0) h0).add (ih (wires 1) h1)
      | mul =>
        simp only [regIntervalInterp, Function.comp_apply] at hI
        cases h0 : wireInterval blk σ p (wires 0) with
        | none => simp [h0] at hI
        | some I₁ =>
          cases h1 : wireInterval blk σ p (wires 1) with
          | none => simp [h0, h1] at hI
          | some I₂ =>
            simp only [h0, h1] at hI
            rw [RegInterval.toFinset_of_append? hI σ]
            exact (ih (wires 0) h0).mul (ih (wires 1) h1)
              (RegInterval.disjoint_toFinset_of_append? hI σ)

/-- Every regular set-multilinear circuit computes a set-multilinear polynomial on all `d`
blocks. -/
theorem IsRegularSetMultilinear.isSetMultilinear_polynomial {blk : Fin m → Fin d}
    {σ : Equiv.Perm (Fin d)} {c : Circuit (arithSignature K) m 1}
    (hc : IsRegularSetMultilinear blk σ c) :
    MvPolynomial.IsSetMultilinear blk Finset.univ (c.polynomial 0) := by
  have h := isSetMultilinear_of_wireInterval c.program (c.outputs 0) hc.2
  rwa [RegInterval.toFinset_full] at h

/-- Every wire of an arithmetic program with a valid `σ`-interval computes a noncommutative
polynomial whose supported words all have block sequence equal to `I.toList σ`. -/
theorem noncomm_word_blocks_of_wireInterval {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    (p : Program (arithSignature K) m g) (w : Wire m g) {I : RegInterval d}
    (hI : wireInterval blk σ p w = some I) :
    ∀ word : FreeMonoid (Fin m),
      FreeAlgebra.coeff word
        (p.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w) ≠ 0 →
        word.toList.map blk = I.toList σ := by
  induction p generalizing I with
  | empty =>
    cases w with
    | input k =>
      simp only [wireInterval_input, Option.some.injEq] at hI
      subst hI
      intro word hword
      rw [Program.trace_input, FreeAlgebra.coeff_ι] at hword
      have heq : word = FreeMonoid.of k := by
        by_contra hne
        exact hword (Finsupp.single_eq_of_ne hne)
      subst heq
      simp
    | gate k => exact k.elim0
  | gate p line ih =>
    induction w using Wire.lastCases with
    | castSucc w =>
      rw [wireInterval_gate_castSucc] at hI
      rw [Program.trace_gate_castSucc]
      exact ih w hI
    | last =>
      rw [wireInterval_gate_last] at hI
      intro word hword
      change FreeAlgebra.coeff word ((p.gate line).eval _ _ (Fin.last _)) ≠ 0 at hword
      rw [Program.eval_gate_last] at hword
      rcases line with ⟨op, wires⟩
      cases op with
      | const a =>
        simp only [regIntervalInterp, Option.some.injEq] at hI
        subst hI
        change FreeAlgebra.coeff word (algebraMap K (FreeAlgebra K (Fin m)) a) ≠ 0 at hword
        rw [FreeAlgebra.coeff_algebraMap] at hword
        have heq : word = 1 := by
          by_contra hne
          exact hword (Finsupp.single_eq_of_ne hne)
        subst heq
        rfl
      | add =>
        simp only [regIntervalInterp, Function.comp_apply] at hI
        cases h0 : wireInterval blk σ p (wires 0) with
        | none => simp [h0] at hI
        | some I₁ =>
          cases h1 : wireInterval blk σ p (wires 1) with
          | none => simp [h0, h1] at hI
          | some I₂ =>
            simp only [h0, h1] at hI
            split_ifs at hI with heq
            · obtain rfl := Option.some.inj hI
              subst heq
              change FreeAlgebra.coeff word
                (p.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (wires 0) +
                 p.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (wires 1))
                ≠ 0 at hword
              rw [map_add] at hword
              by_cases hleft : FreeAlgebra.coeff word
                  (p.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K)
                    (wires 0)) ≠ 0
              · exact ih _ h0 word hleft
              · push Not at hleft
                rw [hleft, zero_add] at hword
                exact ih _ h1 word hword
      | mul =>
        simp only [regIntervalInterp, Function.comp_apply] at hI
        cases h0 : wireInterval blk σ p (wires 0) with
        | none => simp [h0] at hI
        | some I₁ =>
          cases h1 : wireInterval blk σ p (wires 1) with
          | none => simp [h0, h1] at hI
          | some I₂ =>
            simp only [h0, h1] at hI
            change FreeAlgebra.coeff word
              (p.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (wires 0) *
               p.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (wires 1))
              ≠ 0 at hword
            rw [FreeAlgebra.coeff_mul] at hword
            obtain ⟨i, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hword
            have h1' := ih _ h0 _ (left_ne_zero_of_mul hne)
            have h2' := ih _ h1 _ (right_ne_zero_of_mul hne)
            rw [RegInterval.toList_of_append? hI σ, ← h1', ← h2', ← List.map_append]
            simp

/-- The commutative exponent vector of a noncommutative word `w : FreeMonoid (Fin m)`. -/
private noncomputable def wordMonomial (w : FreeMonoid (Fin m)) : Fin m →₀ ℕ :=
  (w.toList.map fun v ↦ Finsupp.single v 1).sum

private theorem lift_X_freeMonoid_lift (w : FreeMonoid (Fin m)) :
    FreeAlgebra.lift K (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K)
        (FreeMonoid.lift (FreeAlgebra.ι K) w) =
      MvPolynomial.monomial (wordMonomial w) (1 : K) := by
  induction w with
  | one => simp [wordMonomial]
  | of x =>
    rw [FreeMonoid.lift_eval_of, FreeAlgebra.lift_ι_apply, MvPolynomial.X]
    congr 1
    simp [wordMonomial]
  | mul x y ihx ihy =>
    rw [map_mul, map_mul, ihx, ihy, MvPolynomial.monomial_mul_monomial, one_mul]
    congr 1
    simp [wordMonomial]

private theorem mem_toList_of_wordMonomial_pos {w : FreeMonoid (Fin m)} {v : Fin m}
    (h : 0 < wordMonomial w v) : v ∈ w.toList := by
  induction w with
  | one => simp [wordMonomial] at h
  | of x =>
    simp only [wordMonomial, FreeMonoid.toList_of, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h
    by_cases hxv : x = v
    · subst hxv
      simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm hxv)] at h
      omega
  | mul x y ihx ihy =>
    have hadd : wordMonomial (x * y) = wordMonomial x + wordMonomial y := by
      simp [wordMonomial]
    rw [hadd, Finsupp.add_apply] at h
    rw [FreeMonoid.toList_mul, List.mem_append]
    by_cases hx : 0 < wordMonomial x v
    · exact Or.inl (ihx hx)
    · exact Or.inr (ihy (by omega))

private theorem wordMonomial_pos_of_mem_toList {w : FreeMonoid (Fin m)} {v : Fin m}
    (hv : v ∈ w.toList) : 0 < wordMonomial w v := by
  induction w with
  | one => simp at hv
  | of x =>
    simp only [FreeMonoid.toList_of, List.mem_singleton] at hv
    subst hv
    simp [wordMonomial]
  | mul x y ihx ihy =>
    have hadd : wordMonomial (x * y) = wordMonomial x + wordMonomial y := by
      simp [wordMonomial]
    rw [hadd, Finsupp.add_apply]
    rw [FreeMonoid.toList_mul, List.mem_append] at hv
    rcases hv with hx | hy
    · have := ihx hx; omega
    · have := ihy hy; omega

private theorem word_eq_of_wordMonomial_eq {blk : Fin m → Fin d} {L : List (Fin d)}
    (hL : L.Nodup) {w₁ w₂ : FreeMonoid (Fin m)}
    (h1 : w₁.toList.map blk = L) (h2 : w₂.toList.map blk = L)
    (hm : wordMonomial w₁ = wordMonomial w₂) : w₁ = w₂ := by
  apply FreeMonoid.ext
  have hlen1 : w₁.toList.length = L.length := by rw [← h1, List.length_map]
  have hlen2 : w₂.toList.length = L.length := by rw [← h2, List.length_map]
  refine List.ext_getElem (hlen1.trans hlen2.symm) fun p hp₁ hp₂ ↦ ?_
  have hpos : 0 < wordMonomial w₂ (w₁.toList[p]) := by
    rw [← hm]
    exact wordMonomial_pos_of_mem_toList (List.getElem_mem hp₁)
  have hmem : w₁.toList[p] ∈ w₂.toList := mem_toList_of_wordMonomial_pos hpos
  obtain ⟨q, hq, hqw⟩ := List.getElem_of_mem hmem
  have hblk_eq : L[q]'(hlen2 ▸ hq) = L[p]'(hlen1 ▸ hp₁) := by
    have hq' : (w₂.toList.map blk)[q]'(by simp [hq]) = L[q]'(hlen2 ▸ hq) := by simp [h2]
    have hp' : (w₁.toList.map blk)[p]'(by simp [hp₁]) = L[p]'(hlen1 ▸ hp₁) := by simp [h1]
    rw [← hq', ← hp', List.getElem_map, List.getElem_map, hqw]
  have hpq : q = p := (List.Nodup.getElem_inj_iff hL).mp hblk_eq
  subst hpq
  exact hqw.symm

private theorem coeff_lift_X_wordMonomial {blk : Fin m → Fin d} {L : List (Fin d)}
    (hL : L.Nodup) {a : FreeAlgebra K (Fin m)}
    (ha : ∀ w, FreeAlgebra.coeff w a ≠ 0 → w.toList.map blk = L)
    {w : FreeMonoid (Fin m)} (hw : w.toList.map blk = L) :
    (FreeAlgebra.lift K (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K) a).coeff
        (wordMonomial w) = FreeAlgebra.coeff w a := by
  classical
  let b := FreeAlgebra.basisFreeMonoid K (Fin m)
  let r : FreeMonoid (Fin m) →₀ K := b.repr a
  have hexp : a = ∑ u ∈ r.support, r u • FreeMonoid.lift (FreeAlgebra.ι K) u := by
    have h : (Finsupp.linearCombination K b) (b.repr a) = a := b.linearCombination_repr a
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [FreeAlgebra.basisFreeMonoid_apply]
  have hcoeff : ∀ v : FreeMonoid (Fin m), FreeAlgebra.coeff v a = r v := by
    intro v
    conv_lhs => rw [hexp]
    rw [map_sum]
    by_cases hv : v ∈ r.support
    · rw [Finset.sum_eq_single v]
      · rw [map_smul, FreeAlgebra.coeff_lift_ι, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro u _ huv
        rw [map_smul, FreeAlgebra.coeff_lift_ι, Finsupp.single_eq_of_ne (Ne.symm huv), smul_zero]
      · intro hnot
        exact (hnot hv).elim
    · rw [Finsupp.notMem_support_iff.mp hv]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
      rw [map_smul, FreeAlgebra.coeff_lift_ι, Finsupp.single_eq_of_ne (Ne.symm huv), smul_zero]
  conv_lhs => rw [hexp, map_sum]
  rw [MvPolynomial.coeff_sum, hcoeff w]
  by_cases hmem : w ∈ r.support
  · rw [Finset.sum_eq_single w]
    · rw [map_smul, lift_X_freeMonoid_lift, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro u hu huw
      rw [map_smul, lift_X_freeMonoid_lift, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      have hu_ne : FreeAlgebra.coeff u a ≠ 0 := by
        rw [hcoeff u]
        exact Finsupp.mem_support_iff.mp hu
      have hne : wordMonomial u ≠ wordMonomial w := fun hm ↦
        huw (word_eq_of_wordMonomial_eq hL (ha u hu_ne) hw hm)
      rw [ite_eq_right hne, smul_zero]
    · intro hnot
      exact (hnot hmem).elim
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [map_smul, lift_X_freeMonoid_lift, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
    have hu_ne : FreeAlgebra.coeff u a ≠ 0 := by
      rw [hcoeff u]
      exact Finsupp.mem_support_iff.mp hu
    have hne : wordMonomial u ≠ wordMonomial w := fun hm ↦
      hmem (word_eq_of_wordMonomial_eq hL (ha u hu_ne) hw hm ▸ hu)
    rw [ite_eq_right hne, smul_zero]

/-- **Abelianization injectivity on ordered set-multilinear words**: two noncommutative
polynomials supported solely on words with the same duplicate-free block sequence `L` are equal
whenever their commutative images agree. -/
theorem eq_of_lift_X_eq_of_word_blocks {blk : Fin m → Fin d} {L : List (Fin d)} (hL : L.Nodup)
    {a b : FreeAlgebra K (Fin m)}
    (ha : ∀ w, FreeAlgebra.coeff w a ≠ 0 → w.toList.map blk = L)
    (hb : ∀ w, FreeAlgebra.coeff w b ≠ 0 → w.toList.map blk = L)
    (heq : FreeAlgebra.lift K (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K) a =
      FreeAlgebra.lift K (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K) b) :
    a = b := by
  refine FreeAlgebra.ext_coeff fun w ↦ ?_
  by_cases hw : w.toList.map blk = L
  · rw [← coeff_lift_X_wordMonomial (K := K) hL ha hw,
      ← coeff_lift_X_wordMonomial (K := K) hL hb hw, heq]
  · have h1 : FreeAlgebra.coeff w a = 0 := by_contra fun h ↦ hw (ha w h)
    have h2 : FreeAlgebra.coeff w b = 0 := by_contra fun h ↦ hw (hb w h)
    rw [h1, h2]

private theorem freeMonoid_lift_ofFn {R : Type*} [CommSemiring R] {α : Type*} {n : ℕ}
    (f : Fin n → α) :
    (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι R (f i)).prod =
      FreeMonoid.lift (FreeAlgebra.ι R) (FreeMonoid.ofFn f) := by
  have h : List.ofFn (fun i : Fin n ↦ FreeAlgebra.ι R (f i)) =
      (List.ofFn f).map (FreeAlgebra.ι R) := by rw [List.map_ofFn]; rfl
  rw [h, FreeMonoid.ofFn]
  induction List.ofFn f with
  | nil => rfl
  | cons x xs ih =>
    have hsplit : FreeMonoid.ofList (x :: xs) = FreeMonoid.of x * FreeMonoid.ofList xs := rfl
    rw [List.map_cons, List.prod_cons, hsplit, map_mul, FreeMonoid.lift_eval_of, ih]

private theorem cayleyDet_word_blocks {R : Type*} [CommRing R] (n : ℕ) :
    ∀ w : FreeMonoid (Fin (n * n)),
      FreeAlgebra.coeff w (cayleyDet R n) ≠ 0 → w.toList.map (rowBlock n) = List.finRange n := by
  intro w hw
  rw [cayleyDet, map_sum] at hw
  obtain ⟨σ, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [Units.smul_def, map_zsmul] at hne
  have hprod : FreeAlgebra.coeff w
      (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι R (finProdFinEquiv (i, σ i))).prod ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hne
    exact hne rfl
  rw [freeMonoid_lift_ofFn, FreeAlgebra.coeff_lift_ι] at hprod
  have hweq : w = FreeMonoid.ofFn fun i : Fin n ↦ finProdFinEquiv (i, σ i) := by
    by_contra hneq
    exact hprod (Finsupp.single_eq_of_ne hneq)
  subst hweq
  have hcomp : (rowBlock n ∘ fun i : Fin n ↦ finProdFinEquiv (i, σ i)) = id := by
    funext i; simp
  rw [FreeMonoid.ofFn, FreeMonoid.toList_ofList, List.map_ofFn, hcomp, List.ofFn_id]

/-- **Bridge from commutative regular circuits to noncommutative Cayley determinant**
(`main.tex:185, 241`): a regular set-multilinear circuit w.r.t. the identity permutation `1 ∈ S_n`
whose commutative polynomial is `DET_n` automatically computes `cayleyDet` as a noncommutative
circuit. -/
theorem IsRegularSetMultilinear.noncommPolynomial_eq_cayleyDet {R : Type*} [CommRing R] {n : ℕ}
    {c : Circuit (arithSignature R) (n * n) 1}
    (hc : IsRegularSetMultilinear (rowBlock n) 1 c)
    (hdet : c.polynomial 0 = (genericMatrix R n).det) :
    c.noncommPolynomial 0 = cayleyDet R n := by
  have hblocks : ∀ w : FreeMonoid (Fin (n * n)),
      FreeAlgebra.coeff w (c.noncommPolynomial 0) ≠ 0 →
        w.toList.map (rowBlock n) = List.finRange n := by
    intro w hw
    rw [Circuit.noncommPolynomial_eq_eval] at hw
    have h := noncomm_word_blocks_of_wireInterval c.program (c.outputs 0) hc.2 w hw
    rwa [RegInterval.toList_full, Equiv.Perm.coe_one, List.ofFn_id] at h
  refine eq_of_lift_X_eq_of_word_blocks (List.nodup_finRange n) hblocks
    (cayleyDet_word_blocks n) ?_
  rw [c.lift_X_noncommPolynomial, hdet, lift_X_cayleyDet]

end Soundness

end Papers.arxiv_2109_10094
