module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Dal Lago, Reinhard Kahle, and Isabel
   Oitavem, "A Recursion-Theoretic Characterization of the Probabilistic Class PP",
   lipics-mfcs-2021-35, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.35. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2021_35.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# `ST_P` Combinators, Polynomial-Length Terms (Remark 4(2)), and Clocked Tuple Operations

This module develops closure rules and clocked safe string/tuple combinators inside `ST_P`:

* Basic closure rules: constants, `S₀`, `S₁`, `P`, `C`, variable reindexing, `lastBitW`.
* **Remark 4(2)**: exact polynomial-length terms in `ST_P` for both multivariate polynomials
  (`MvPolynomial (Fin m) ℕ`) and univariate polynomials in `∑ i, |x_i|`.
* Fixed-width binary tag encoding/dispatch (`pushTag`, `readTag`, `dropBits`, `MemSTP.caseTag`).
* Clocked safe word operations (`dropClock`, `drop2Clock`, `revClock`, `appendClock`,
  `frameClock`, `encPiClock`) and 2-bit-token tuple packing/extraction (`packTuple`,
  `packTupleClock`, `extractFieldClock`) used to simulate multi-tape Turing machines in `ST_P`.

## Main results

* `remark4_2_mvPoly`, `remark4_2_poly`: Remark 4(2) (polynomial-length terms in `ST_P`).
* `MemSTP.caseTag`: finite-width binary tag dispatch inside `ST_P`.
* `memSTP_encPiClock`, `encPiClock_eq`: computing `encPi encBits` in `ST_P` under a normal clock.
* `memSTP_packTupleClock`, `packTupleClock_eq`, `memSTP_extractFieldClock`,
  `extractFieldClock_packTuple`: 2-bit-token tuple packing and extraction in `ST_P`.
-/

public section

namespace Papers.lipics_mfcs_2021_35

open Turing.MultiTapeTM

/-! ### Basic `ST_P` Closure Combinators -/

namespace MemSTP

/-- Constant empty word in `ST_P(m; n)`. -/
theorem const_eps {m n : ℕ} : MemSTP (m := m) (n := n) (fun _ _ => eps) := by
  have h : (fun (_ : Fin m → Word) (_ : Fin n → Word) => eps) =
      sortedComp (fun _ _ => eps) Fin.elim0 Fin.elim0 := rfl
  rw [h]
  exact .comp (.of_initial .eps) (fun i => i.elim0) (fun j => j.elim0)

/-- Projection of normal variable `i`. -/
theorem projN {m n : ℕ} (i : Fin m) : MemSTP (m := m) (n := n) (fun x _ => x i) :=
  .of_initial (.projNormal i)

/-- Projection of safe variable `j`. -/
theorem projS {m n : ℕ} (j : Fin n) : MemSTP (m := m) (n := n) (fun _ y => y j) :=
  .of_initial (.projSafe j)

/-- Closure under `S₀`. -/
theorem s0_comp {m n : ℕ} {f : SortedFun m n} (hf : MemSTP f) :
    MemSTP (fun x y => s0 (f x y)) := by
  have h : (fun x y => s0 (f x y)) =
      sortedComp (fun (_ : Fin 0 → Word) (z : Fin 1 → Word) => s0 (z 0)) Fin.elim0 (fun _ => f) :=
    rfl
  rw [h]
  exact .comp (.of_initial .s0) (fun i => i.elim0) (fun _ => hf)

/-- Closure under `S₁`. -/
theorem s1_comp {m n : ℕ} {f : SortedFun m n} (hf : MemSTP f) :
    MemSTP (fun x y => s1 (f x y)) := by
  have h : (fun x y => s1 (f x y)) =
      sortedComp (fun (_ : Fin 0 → Word) (z : Fin 1 → Word) => s1 (z 0)) Fin.elim0 (fun _ => f) :=
    rfl
  rw [h]
  exact .comp (.of_initial .s1) (fun i => i.elim0) (fun _ => hf)

/-- Closure under `P`. -/
theorem pred_comp {m n : ℕ} {f : SortedFun m n} (hf : MemSTP f) :
    MemSTP (fun x y => predW (f x y)) := by
  have h : (fun x y => predW (f x y)) =
      sortedComp (fun (_ : Fin 0 → Word) (z : Fin 1 → Word) => predW (z 0))
        Fin.elim0 (fun _ => f) :=
    rfl
  rw [h]
  exact .comp (.of_initial .pred) (fun i => i.elim0) (fun _ => hf)

/-- Closure under `C`. -/
theorem cond_comp {m n : ℕ} {fz fx f0 f1 : SortedFun m n}
    (hz : MemSTP fz) (hx : MemSTP fx) (h0 : MemSTP f0) (h1 : MemSTP f1) :
    MemSTP (fun x y => condW (fz x y) (fx x y) (f0 x y) (f1 x y)) := by
  have h : (fun x y => condW (fz x y) (fx x y) (f0 x y) (f1 x y)) =
      sortedComp (fun (_ : Fin 0 → Word) (z : Fin 4 → Word) => condW (z 0) (z 1) (z 2) (z 3))
        Fin.elim0 ![fz, fx, f0, f1] := rfl
  rw [h]
  refine .comp (.of_initial .cond) (fun i => i.elim0) (fun j => ?_)
  fin_cases j
  · exact hz
  · exact hx
  · exact h0
  · exact h1

/-- Any fixed word `w` is a constant function in `ST_P(m; n)`. -/
theorem const {m n : ℕ} (w : Word) : MemSTP (m := m) (n := n) (fun _ _ => w) := by
  induction w using List.reverseRecOn with
  | nil => exact const_eps
  | append_singleton w' b ih =>
    cases b
    · exact s0_comp ih
    · exact s1_comp ih

/-- Reindexing normal and safe variables preserves `ST_P`. -/
theorem reindex {m n k l : ℕ} {f : SortedFun k l} (hf : MemSTP f)
    (σ : Fin k → Fin m) (τ : Fin l → Fin n) :
    MemSTP (fun (x : Fin m → Word) (y : Fin n → Word) => f (x ∘ σ) (y ∘ τ)) := by
  have h : (fun (x : Fin m → Word) (y : Fin n → Word) => f (x ∘ σ) (y ∘ τ)) =
      sortedComp f (fun i x _ => x (σ i)) (fun j _ y => y (τ j)) := rfl
  rw [h]
  exact .comp hf (fun i => projN (σ i)) (fun j => projS (τ j))

/-- Appending a fixed bit `b` preserves `ST_P`. -/
theorem append_bit {m n : ℕ} {f : SortedFun m n} (hf : MemSTP f) (b : Bool) :
    MemSTP (fun x y => f x y ++ [b]) := by
  cases b
  · exact s0_comp hf
  · exact s1_comp hf

/-- Extracting the last bit as a 1-bit word (`[true]` if `lastBit = true`, `[false]` otherwise)
preserves `ST_P`. -/
theorem lastBitW_comp {m n : ℕ} {f : SortedFun m n} (hf : MemSTP f) :
    MemSTP (fun x y => if lastBit (f x y) then [true] else [false]) := by
  have heq : (fun x y => if lastBit (f x y) then [true] else [false]) =
      fun x y => condW (f x y) [false] [false] [true] := by
    funext x y
    rw [condW_eq_getLast?, lastBit_eq_getLastD]
    cases (f x y).getLast? with
    | none => rfl
    | some b => cases b <;> rfl
  rw [heq]
  exact cond_comp hf (const [false]) (const [false]) (const [true])

/-- Dropping `k` bits from the right preserves `ST_P`. -/
theorem pred_iter {m n : ℕ} (k : ℕ) {f : SortedFun m n} (hf : MemSTP f) :
    MemSTP (fun x y => predW^[k] (f x y)) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    have heq : (fun x y => predW^[k + 1] (f x y)) = fun x y => predW (predW^[k] (f x y)) := by
      funext x y
      exact Function.iterate_succ_apply' predW k (f x y)
    rw [heq]
    exact pred_comp ih

/-- Substituting `ST_P` functions into normal and safe positions of an `ST_P` function. -/
theorem comp_apply {m n k l : ℕ} {h : SortedFun k l} {r : Fin k → SortedFun m 0}
    {s : Fin l → SortedFun m n} (hh : MemSTP h) (hr : ∀ i, MemSTP (r i))
    (hs : ∀ j, MemSTP (s j)) :
    MemSTP (fun x y => h (fun i => r i x ![]) (fun j => s j x y)) :=
  .comp hh hr hs

/-- Composition helper for `h : Word → Word → Word` in `ST_P(1; 1)`. -/
theorem comp1_1 {m n : ℕ} {h : Word → Word → Word}
    (hh : MemSTP (m := 1) (n := 1) (fun x y => h (x 0) (y 0)))
    {r : SortedFun m 0} {s : SortedFun m n} (hr : MemSTP r) (hs : MemSTP s) :
    MemSTP (fun x y => h (r x ![]) (s x y)) := by
  have heq : (fun x y => h (r x ![]) (s x y)) =
      sortedComp (fun (u : Fin 1 → Word) (v : Fin 1 → Word) => h (u 0) (v 0))
        (fun _ => r) (fun _ => s) := rfl
  rw [heq]
  exact .comp hh (fun _ => hr) (fun _ => hs)

/-- Composition helper for `h : Word → Word → Word` in `ST_P(2; 0)`. -/
theorem comp2_0 {m n : ℕ} {h : Word → Word → Word}
    (hh : MemSTP (m := 2) (n := 0) (fun x _ => h (x 0) (x 1)))
    {r0 r1 : SortedFun m 0} (hr0 : MemSTP r0) (hr1 : MemSTP r1) :
    MemSTP (m := m) (n := n) (fun x _ => h (r0 x ![]) (r1 x ![])) := by
  have heq : (fun (x : Fin m → Word) (_ : Fin n → Word) => h (r0 x ![]) (r1 x ![])) =
      sortedComp (fun (u : Fin 2 → Word) (_ : Fin 0 → Word) => h (u 0) (u 1))
        ![r0, r1] Fin.elim0 := rfl
  rw [heq]
  refine .comp hh (fun i => ?_) (fun j => j.elim0)
  fin_cases i
  · exact hr0
  · exact hr1

/-- Composition helper for `h : Word → Word → Word` in `ST_P(0; 2)`. -/
theorem comp0_2 {m n : ℕ} {h : Word → Word → Word}
    (hh : MemSTP (m := 0) (n := 2) (fun _ y => h (y 0) (y 1)))
    {s0 s1 : SortedFun m n} (hs0 : MemSTP s0) (hs1 : MemSTP s1) :
    MemSTP (fun x y => h (s0 x y) (s1 x y)) := by
  have heq : (fun x y => h (s0 x y) (s1 x y)) =
      sortedComp (fun (_ : Fin 0 → Word) (v : Fin 2 → Word) => h (v 0) (v 1))
        Fin.elim0 ![s0, s1] := rfl
  rw [heq]
  refine .comp hh (fun i => i.elim0) (fun j => ?_)
  fin_cases j
  · exact hs0
  · exact hs1

/-- Composition helper for `h : Word → Word → Word → Word` in `ST_P(1; 2)`. -/
theorem comp1_2 {m n : ℕ} {h : Word → Word → Word → Word}
    (hh : MemSTP (m := 1) (n := 2) (fun x y => h (x 0) (y 0) (y 1)))
    {r : SortedFun m 0} {s0 s1 : SortedFun m n}
    (hr : MemSTP r) (hs0 : MemSTP s0) (hs1 : MemSTP s1) :
    MemSTP (fun x y => h (r x ![]) (s0 x y) (s1 x y)) := by
  have heq : (fun x y => h (r x ![]) (s0 x y) (s1 x y)) =
      sortedComp (fun (u : Fin 1 → Word) (v : Fin 2 → Word) => h (u 0) (v 0) (v 1))
        (fun _ => r) ![s0, s1] := rfl
  rw [heq]
  refine .comp hh (fun _ => hr) (fun j => ?_)
  fin_cases j
  · exact hs0
  · exact hs1

/-- Simple `SR` wrapper when the recursion step is given directly on `(z, xs, ys, acc)`. -/
theorem srec_apply {m n : ℕ}
    {g : Word → (Fin m → Word) → (Fin n → Word) → Word}
    {h : Word → (Fin m → Word) → (Fin n → Word) → Word → Word}
    (hg : MemSTP (fun (x : Fin (m + 1) → Word) (y : Fin n → Word) =>
      g (x 0) (fun i => x i.succ) y))
    (hh : MemSTP (fun (x : Fin (m + 1) → Word) (y : Fin (n + 1) → Word) =>
      h (x 0) (fun i => x i.succ) (fun j => y j.castSucc) (y (Fin.last n)))) :
    MemSTP (fun (x : Fin (m + 1) → Word) (y : Fin n → Word) =>
      recNotation g h (x 0) (fun i => x i.succ) y) := by
  have heq :
      (fun (x : Fin (m + 1) → Word) (y : Fin n → Word) =>
        recNotation g h (x 0) (fun i => x i.succ) y) =
      sortedRec
        (fun x y => g (x 0) (fun i => x i.succ) y)
        (fun x y => h (x 0) (fun i => x i.succ) (fun j => y j.castSucc) (y (Fin.last n))) := by
    funext x y
    rw [sortedRec_eval]
    congr 1
    funext z xs ys acc; simp
  rw [heq]
  exact .srec hg hh

end MemSTP

/-! ### Remark 4(2): Exact Polynomial-Length Terms in `ST_P` -/

/-- Pad a safe word `y` with `|z|` trailing `0` bits (`SR` on `z`). -/
@[expose] def padZeros (z y : Word) : Word :=
  recNotation (m := 0) (n := 1) (fun _ _ ys => ys 0) (fun _ _ _ acc => s0 acc) z ![] ![y]

theorem length_padZeros (z y : Word) : (padZeros z y).length = z.length + y.length := by
  unfold padZeros
  induction z using List.reverseRecOn with
  | nil => simp
  | append_singleton z' b ih =>
    simp [ih]
    omega

theorem memSTP_padZeros : MemSTP (m := 1) (n := 1) (fun x y => padZeros (x 0) (y 0)) := by
  have heq : (fun (x : Fin 1 → Word) (y : Fin 1 → Word) => padZeros (x 0) (y 0)) =
      fun x y => recNotation (m := 0) (n := 1) (fun _ _ ys => ys 0) (fun _ _ _ acc => s0 acc)
        (x 0) (fun i => x i.succ) y := by
    funext x y
    unfold padZeros
    have h0 : (fun i : Fin 0 => x i.succ) = ![] := funext fun i => i.elim0
    have hy : y = ![y 0] := funext fun j => by fin_cases j; rfl
    rw [h0, ← hy]
  rw [heq]
  exact MemSTP.srec_apply (MemSTP.projS 0) (MemSTP.s0_comp (MemSTP.projS (Fin.last 1)))

/-- Word of `0`s of length `|z| * |w|` (`SR` on `z` calling `padZeros`). -/
@[expose] def mulZeros (z w : Word) : Word :=
  recNotation (m := 1) (n := 0) (fun _ _ _ => eps)
    (fun _ xs _ acc => padZeros (xs 0) acc) z ![w] ![]

theorem length_mulZeros (z w : Word) : (mulZeros z w).length = z.length * w.length := by
  unfold mulZeros
  induction z using List.reverseRecOn with
  | nil => simp [eps_eq_nil]
  | append_singleton z' b ih =>
    simp only [recNotation_append_singleton, Matrix.cons_val_zero, length_padZeros, ih,
      List.length_append, List.length_singleton]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem memSTP_mulZeros : MemSTP (m := 2) (n := 0) (fun x _ => mulZeros (x 0) (x 1)) := by
  have heq : (fun (x : Fin 2 → Word) (y : Fin 0 → Word) => mulZeros (x 0) (x 1)) =
      fun x y => recNotation (m := 1) (n := 0) (fun _ _ _ => eps)
        (fun _ xs _ acc => padZeros (xs 0) acc) (x 0) (fun i => x i.succ) y := by
    funext x y
    unfold mulZeros
    have hxs : (fun i : Fin 1 => x i.succ) = ![x 1] := funext fun i => by fin_cases i; rfl
    have hy : y = ![] := funext fun j => j.elim0
    rw [hxs, hy]
  rw [heq]
  refine MemSTP.srec_apply MemSTP.const_eps ?_
  exact MemSTP.comp1_1 memSTP_padZeros (MemSTP.projN 1) (MemSTP.projS 0)

/-- Sum of lengths via `padZeros` inside `ST_P(m; 0)`. -/
theorem MemSTP.padZeros_comp {m : ℕ} {f g : SortedFun m 0} (hf : MemSTP f) (hg : MemSTP g) :
    MemSTP (m := m) (n := 0) (fun x _ => padZeros (f x ![]) (g x ![])) := by
  have h := MemSTP.comp1_1 memSTP_padZeros hf hg
  have heq : (fun (x : Fin m → Word) (y : Fin 0 → Word) => padZeros (f x ![]) (g x y)) =
      fun x _ => padZeros (f x ![]) (g x ![]) := by
    funext x y
    have hy : y = ![] := funext fun j => j.elim0
    rw [hy]
  exact heq ▸ h

/-- Product of lengths via `mulZeros` inside `ST_P(m; 0)`. -/
theorem MemSTP.mulZeros_comp {m : ℕ} {f g : SortedFun m 0} (hf : MemSTP f) (hg : MemSTP g) :
    MemSTP (m := m) (n := 0) (fun x _ => mulZeros (f x ![]) (g x ![])) :=
  MemSTP.comp2_0 memSTP_mulZeros hf hg

/-- **Remark 4(2) (multivariate)**: for every multivariate polynomial `q` with natural
coefficients, there exists `t ∈ ST_P(m; 0)` such that `|t(x̄; )| = q(|x₁|, ..., |xₘ|)` for all
inputs `x̄`. -/
theorem remark4_2_mvPoly {m : ℕ} (q : MvPolynomial (Fin m) ℕ) :
    ∃ t : SortedFun m 0, MemSTP t ∧
      ∀ x, (t x ![]).length = MvPolynomial.eval (fun i => (x i).length) q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun _ _ => List.replicate a false, MemSTP.const _, fun x => ?_⟩
    simp
  | add p q ihp ihq =>
    obtain ⟨tp, htp, hplen⟩ := ihp
    obtain ⟨tq, htq, hqlen⟩ := ihq
    refine ⟨fun x _ => padZeros (tp x ![]) (tq x ![]), htp.padZeros_comp htq, fun x => ?_⟩
    simp [length_padZeros, hplen, hqlen]
  | mul_X p i ihp =>
    obtain ⟨tp, htp, hplen⟩ := ihp
    refine ⟨fun x _ => mulZeros (tp x ![]) (x i), htp.mulZeros_comp (MemSTP.projN i), fun x => ?_⟩
    simp [length_mulZeros, hplen]

private theorem eval_aeval_sumX {m : ℕ} (v : Fin m → ℕ) (q : Polynomial ℕ) :
    MvPolynomial.eval v (Polynomial.aeval (∑ i : Fin m, MvPolynomial.X i) q) =
      q.eval (∑ i : Fin m, v i) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | monomial n a => simp [map_pow, map_sum, MvPolynomial.eval_X]

/-- **Remark 4(2) (univariate on total input length)**: for every polynomial `q : Polynomial ℕ`,
there exists `t ∈ ST_P(m; 0)` such that `|t(x̄; )| = q(∑ i, |x_i|)` for all inputs `x̄`. -/
theorem remark4_2_poly {m : ℕ} (q : Polynomial ℕ) :
    ∃ t : SortedFun m 0, MemSTP t ∧
      ∀ x, (t x ![]).length = q.eval (∑ i : Fin m, (x i).length) := by
  let mvQ : MvPolynomial (Fin m) ℕ := Polynomial.aeval (∑ i : Fin m, MvPolynomial.X i) q
  obtain ⟨t, ht, hlen⟩ := remark4_2_mvPoly mvQ
  exact ⟨t, ht, fun x => (hlen x).trans (eval_aeval_sumX (fun i => (x i).length) q)⟩

/-! ### Fixed-Width Binary Tag Encoding and Finite Dispatch in `ST_P` -/

/-- Append a `B`-bit tag encoding `k : Fin (2 ^ B)` to the right of `w` (MSB of tag first, LSB
rightmost). -/
@[expose] def pushTag : ∀ (B : ℕ), Fin (2 ^ B) → Word → Word
  | 0, _, w => w
  | B + 1, k, w =>
    let q : Fin (2 ^ B) := ⟨k.val / 2, by
      have hk : k.val < 2 ^ B * 2 := by simpa [Nat.pow_succ] using k.isLt
      omega⟩
    let b : Bool := decide (k.val % 2 = 1)
    pushTag B q w ++ [b]

@[simp] theorem pushTag_zero (k : Fin (2 ^ 0)) (w : Word) : pushTag 0 k w = w := rfl

theorem pushTag_succ (B : ℕ) (k : Fin (2 ^ (B + 1))) (w : Word) :
    pushTag (B + 1) k w =
      pushTag B ⟨k.val / 2, by
        have hk : k.val < 2 ^ B * 2 := by simpa [Nat.pow_succ] using k.isLt
        omega⟩ w ++ [decide (k.val % 2 = 1)] := rfl

/-- Read a `B`-bit tag from the rightmost `B` bits of `w` (missing bits default to `0`). -/
@[expose] def readTag : ∀ (B : ℕ), Word → Fin (2 ^ B)
  | 0, _ => ⟨0, by decide⟩
  | B + 1, w =>
    let hi := readTag B (predW w)
    let lo : ℕ := if lastBit w then 1 else 0
    ⟨2 * hi.val + lo, by
      have hhi : hi.val < 2 ^ B := hi.isLt
      have hlo : lo ≤ 1 := by dsimp only [lo]; split_ifs <;> omega
      rw [Nat.pow_succ]
      omega⟩

/-- Drop the rightmost `B` bits of `w`. -/
@[expose] def dropBits (B : ℕ) (w : Word) : Word := predW^[B] w

@[simp] theorem length_pushTag (B : ℕ) (k : Fin (2 ^ B)) (w : Word) :
    (pushTag B k w).length = w.length + B := by
  induction B generalizing w with
  | zero => simp [pushTag]
  | succ B ih =>
    simp only [pushTag, List.length_append, List.length_singleton, ih]
    omega

@[simp] theorem dropBits_pushTag (B : ℕ) (k : Fin (2 ^ B)) (w : Word) :
    dropBits B (pushTag B k w) = w := by
  induction B generalizing w with
  | zero => rfl
  | succ B ih =>
    have hq : k.val / 2 < 2 ^ B := by
      have hk : k.val < 2 ^ B * 2 := by simpa [Nat.pow_succ] using k.isLt
      omega
    change predW^[B + 1] (pushTag B ⟨k.val / 2, hq⟩ w ++ [decide (k.val % 2 = 1)]) = w
    rw [Function.iterate_succ_apply]
    have hpred : predW (pushTag B ⟨k.val / 2, hq⟩ w ++ [decide (k.val % 2 = 1)]) =
        pushTag B ⟨k.val / 2, hq⟩ w := predW_append_singleton _ _
    rw [hpred]
    exact ih ⟨k.val / 2, hq⟩ w

@[simp] theorem readTag_pushTag (B : ℕ) (k : Fin (2 ^ B)) (w : Word) :
    readTag B (pushTag B k w) = k := by
  induction B generalizing w with
  | zero =>
    apply Fin.ext
    have hk : k.val < 1 := by simp
    change 0 = k.val
    omega
  | succ B ih =>
    have hqlt : k.val / 2 < 2 ^ B := by
      have hk : k.val < 2 ^ B * 2 := by simpa [Nat.pow_succ] using k.isLt
      omega
    apply Fin.ext
    simp only [pushTag, readTag, predW_append_singleton, lastBit_append_singleton]
    have hq := congrArg Fin.val (ih ⟨k.val / 2, hqlt⟩ w)
    change 2 * (readTag B (pushTag B ⟨k.val / 2, hqlt⟩ w)).val +
      (if decide (k.val % 2 = 1) then 1 else 0) = k.val
    rw [hq]
    by_cases hodd : k.val % 2 = 1 <;> simp [hodd] <;> omega

theorem readTag_nil (B : ℕ) : (readTag B []).val = 0 := by
  induction B with
  | zero => rfl
  | succ B ih =>
    change 2 * (readTag B (predW [])).val + (if lastBit [] then 1 else 0) = 0
    have hpred : predW [] = [] := rfl
    rw [hpred, ih]
    rfl

/-- Pushing a fixed `B`-bit tag preserves `ST_P`. -/
theorem MemSTP.pushTag_comp {m n : ℕ} (B : ℕ) (k : Fin (2 ^ B)) {f : SortedFun m n}
    (hf : MemSTP f) :
    MemSTP (fun x y => pushTag B k (f x y)) := by
  induction B with
  | zero => exact hf
  | succ B ih => exact MemSTP.append_bit (ih _) _

/-- Dropping `B` bits preserves `ST_P`. -/
theorem MemSTP.dropBits_comp {m n : ℕ} (B : ℕ) {f : SortedFun m n} (hf : MemSTP f) :
    MemSTP (fun x y => dropBits B (f x y)) :=
  MemSTP.pred_iter B hf

/-- Finite-width tag dispatch in `ST_P`: branching on the last `B` bits of an `ST_P` word across
`2 ^ B` `ST_P` branches stays in `ST_P`. -/
theorem MemSTP.caseTag {m n : ℕ} (B : ℕ) {fw : SortedFun m n} (hfw : MemSTP fw)
    {branch : Fin (2 ^ B) → SortedFun m n} (hbr : ∀ k, MemSTP (branch k)) :
    MemSTP (fun x y => branch (readTag B (fw x y)) x y) := by
  induction B generalizing fw with
  | zero =>
    have heq : (fun x y => branch (readTag 0 (fw x y)) x y) = branch ⟨0, by decide⟩ := rfl
    rw [heq]
    exact hbr ⟨0, by decide⟩
  | succ B ih =>
    let br0 : Fin (2 ^ B) → SortedFun m n := fun k =>
      branch ⟨2 * k.val, by have := k.isLt; rw [Nat.pow_succ]; omega⟩
    let br1 : Fin (2 ^ B) → SortedFun m n := fun k =>
      branch ⟨2 * k.val + 1, by have := k.isLt; rw [Nat.pow_succ]; omega⟩
    have h0 : MemSTP (fun x y => br0 (readTag B (predW (fw x y))) x y) :=
      ih (MemSTP.pred_comp hfw) (fun k => hbr _)
    have h1 : MemSTP (fun x y => br1 (readTag B (predW (fw x y))) x y) :=
      ih (MemSTP.pred_comp hfw) (fun k => hbr _)
    have heq : (fun x y => branch (readTag (B + 1) (fw x y)) x y) =
        fun x y => condW (fw x y) (branch ⟨0, Nat.two_pow_pos _⟩ x y)
          (br0 (readTag B (predW (fw x y))) x y)
          (br1 (readTag B (predW (fw x y))) x y) := by
      funext x y
      cases hw : fw x y using List.reverseRecOn with
      | nil =>
        have hzero : readTag (B + 1) [] = ⟨0, Nat.two_pow_pos _⟩ :=
          Fin.ext (readTag_nil (B + 1))
        simp [hzero]
      | append_singleton w' b =>
        rw [condW_append_singleton]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, br0]
          congr 1
          apply Fin.ext
          change 2 * (readTag B (predW (w' ++ [false]))).val +
            (if lastBit (w' ++ [false]) then 1 else 0) = _
          simp [lastBit_append_singleton]
        · simp only [↓reduceIte, br1]
          congr 1
          apply Fin.ext
          change 2 * (readTag B (predW (w' ++ [true]))).val +
            (if lastBit (w' ++ [true]) then 1 else 0) = _
          simp [lastBit_append_singleton]
    rw [heq]
    exact MemSTP.cond_comp hfw (hbr ⟨0, Nat.two_pow_pos _⟩) h0 h1

/-! ### Clocked Safe Word Operations in `ST_P` -/

/-- Drop `|c|` bits from the right of safe word `w` using `SR` on normal clock `c`. -/
@[expose] def dropClock (c w : Word) : Word :=
  recNotation (m := 0) (n := 1) (fun _ _ ys => ys 0) (fun _ _ _ acc => predW acc) c ![] ![w]

theorem dropClock_eq (c w : Word) : dropClock c w = w.take (w.length - c.length) := by
  unfold dropClock
  induction c using List.reverseRecOn with
  | nil => simp
  | append_singleton c' b ih =>
    rw [recNotation_append_singleton, ih, predW_eq_dropLast, List.dropLast_eq_take, List.take_take]
    simp only [List.length_take, List.length_append, List.length_singleton]
    congr 1
    omega

theorem memSTP_dropClock : MemSTP (m := 1) (n := 1) (fun x y => dropClock (x 0) (y 0)) := by
  have heq : (fun (x : Fin 1 → Word) (y : Fin 1 → Word) => dropClock (x 0) (y 0)) =
      fun x y => recNotation (m := 0) (n := 1) (fun _ _ ys => ys 0)
        (fun _ _ _ acc => predW acc) (x 0) (fun i => x i.succ) y := by
    funext x y
    unfold dropClock
    have h0 : (fun i : Fin 0 => x i.succ) = ![] := funext fun i => i.elim0
    have hy : y = ![y 0] := funext fun j => by fin_cases j; rfl
    rw [h0, ← hy]
  rw [heq]
  exact MemSTP.srec_apply (MemSTP.projS 0) (MemSTP.pred_comp (MemSTP.projS (Fin.last 1)))

/-- Drop `2 * |c|` bits from the right of safe word `w` using `SR` on normal clock `c`. -/
@[expose] def drop2Clock (c w : Word) : Word :=
  recNotation (m := 0) (n := 1) (fun _ _ ys => ys 0)
    (fun _ _ _ acc => predW (predW acc)) c ![] ![w]

theorem drop2Clock_eq (c w : Word) : drop2Clock c w = w.take (w.length - 2 * c.length) := by
  unfold drop2Clock
  induction c using List.reverseRecOn with
  | nil => simp
  | append_singleton c' b ih =>
    rw [recNotation_append_singleton, ih, predW_eq_dropLast, predW_eq_dropLast,
      List.dropLast_eq_take, List.dropLast_eq_take, List.take_take, List.take_take]
    simp only [List.length_take, List.length_append, List.length_singleton]
    congr 1
    omega

theorem memSTP_drop2Clock : MemSTP (m := 1) (n := 1) (fun x y => drop2Clock (x 0) (y 0)) := by
  have heq : (fun (x : Fin 1 → Word) (y : Fin 1 → Word) => drop2Clock (x 0) (y 0)) =
      fun x y => recNotation (m := 0) (n := 1) (fun _ _ ys => ys 0)
        (fun _ _ _ acc => predW (predW acc)) (x 0) (fun i => x i.succ) y := by
    funext x y
    unfold drop2Clock
    have h0 : (fun i : Fin 0 => x i.succ) = ![] := funext fun i => i.elim0
    have hy : y = ![y 0] := funext fun j => by fin_cases j; rfl
    rw [h0, ← hy]
  rw [heq]
  exact MemSTP.srec_apply (MemSTP.projS 0)
    (MemSTP.pred_comp (MemSTP.pred_comp (MemSTP.projS (Fin.last 1))))

private theorem take_sub_succ_eq_append (w : Word) {m : ℕ} (hm : m < w.length) :
    w.take (w.length - m) =
      w.take (w.length - m - 1) ++ [w[w.length - m - 1]'(by omega)] := by
  have hk : w.length - m - 1 < w.length := by omega
  have hkm : w.length - m = (w.length - m - 1) + 1 := by omega
  conv_lhs => rw [hkm]
  exact List.take_succ_eq_append_getElem hk

private theorem drop_sub_succ_eq_cons (w : Word) {m : ℕ} (hm : m < w.length) :
    w.drop (w.length - (m + 1)) =
      w[w.length - m - 1]'(by omega) :: w.drop (w.length - m) := by
  have hk : w.length - m - 1 < w.length := by omega
  have h1 : w.length - (m + 1) = w.length - m - 1 := by omega
  have h2 : w.length - m = (w.length - m - 1) + 1 := by omega
  rw [h1]
  conv_rhs => arg 2; rw [h2]
  exact List.drop_eq_getElem_cons hk

/-- Reverse the rightmost `|c|` bits of `w` onto initial accumulator `u` (using `SR` on `c`). -/
@[expose] def appendRevClock (c u w : Word) : Word :=
  recNotation (m := 0) (n := 2) (fun _ _ ys => ys 0)
    (fun z _ ys acc =>
      let cur := dropClock (predW z) (ys 1)
      condW cur acc (s0 acc) (s1 acc))
    c ![] ![u, w]

theorem appendRevClock_eq_prefix (c u w : Word) :
    appendRevClock c u w = u ++ (w.drop (w.length - c.length)).reverse := by
  unfold appendRevClock
  induction c using List.reverseRecOn with
  | nil => simp
  | append_singleton c' b ih =>
    simp only [recNotation_append_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, ih]
    have hpred : predW (c' ++ [b]) = c' := predW_append_singleton c' b
    rw [hpred, dropClock_eq]
    simp only [List.length_append, List.length_singleton]
    by_cases hlt : c'.length < w.length
    · rw [take_sub_succ_eq_append w hlt, condW_append_singleton,
        drop_sub_succ_eq_cons w hlt, List.reverse_cons]
      cases w[w.length - c'.length - 1]'(by omega) <;>
        simp [s0_eq_append, s1_eq_append, List.append_assoc]
    · have h0 : w.length - c'.length = 0 := by omega
      have h1 : w.length - (c'.length + 1) = 0 := by omega
      rw [h0, h1, List.take_zero]
      simp

theorem memSTP_appendRevClock :
    MemSTP (m := 1) (n := 2) (fun x y => appendRevClock (x 0) (y 0) (y 1)) := by
  have heq : (fun (x : Fin 1 → Word) (y : Fin 2 → Word) => appendRevClock (x 0) (y 0) (y 1)) =
      fun x y => recNotation (m := 0) (n := 2) (fun _ _ ys => ys 0)
        (fun z _ ys acc =>
          let cur := dropClock (predW z) (ys 1)
          condW cur acc (s0 acc) (s1 acc))
        (x 0) (fun i => x i.succ) y := by
    funext x y
    unfold appendRevClock
    have h0 : (fun i : Fin 0 => x i.succ) = ![] := funext fun i => i.elim0
    have hy : y = ![y 0, y 1] := funext fun j => by fin_cases j <;> rfl
    rw [h0, ← hy]
  rw [heq]
  refine MemSTP.srec_apply (MemSTP.projS 0) ?_
  have hcur : MemSTP (m := 1) (n := 3) (fun x y => dropClock (predW (x 0)) (y 1)) :=
    MemSTP.comp1_1 memSTP_dropClock (MemSTP.pred_comp (MemSTP.projN 0)) (MemSTP.projS 1)
  exact MemSTP.cond_comp hcur (MemSTP.projS 2) (MemSTP.s0_comp (MemSTP.projS 2))
    (MemSTP.s1_comp (MemSTP.projS 2))

/-- Clocked reversal of a safe word `w`: equals `w.reverse` whenever `w.length ≤ c.length`. -/
@[expose] def revClock (c w : Word) : Word := appendRevClock c eps w

theorem revClock_eq {c w : Word} (h : w.length ≤ c.length) : revClock c w = w.reverse := by
  rw [revClock, appendRevClock_eq_prefix, show w.length - c.length = 0 by omega]
  simp [eps_eq_nil]

theorem memSTP_revClock : MemSTP (m := 1) (n := 1) (fun x y => revClock (x 0) (y 0)) :=
  MemSTP.comp1_2 memSTP_appendRevClock (MemSTP.projN 0) MemSTP.const_eps (MemSTP.projS 0)

/-- Clocked concatenation `u ++ v`: equals `u ++ v` whenever `v.length ≤ c.length`. -/
@[expose] def appendClock (c u v : Word) : Word := appendRevClock c u (revClock c v)

theorem appendClock_eq {c u v : Word} (h : v.length ≤ c.length) : appendClock c u v = u ++ v := by
  rw [appendClock, revClock_eq h, appendRevClock_eq_prefix]
  simp [show v.length - c.length = 0 by omega]

theorem memSTP_appendClock :
    MemSTP (m := 1) (n := 2) (fun x y => appendClock (x 0) (y 0) (y 1)) :=
  MemSTP.comp1_2 memSTP_appendRevClock (MemSTP.projN 0) (MemSTP.projS 0)
    (MemSTP.comp1_1 memSTP_revClock (MemSTP.projN 0) (MemSTP.projS 1))

/-- Encode every bit `b` of `w` as `[true, b]` in reverse order using normal clock `c`. -/
@[expose] def encodeTokenRevClock (c w : Word) : Word :=
  recNotation (m := 0) (n := 1) (fun _ _ _ => eps)
    (fun z _ ys acc =>
      let cur := dropClock (predW z) (ys 0)
      condW cur acc (s0 (s1 acc)) (s1 (s1 acc)))
    c ![] ![w]

theorem encodeTokenRevClock_eq_prefix (c w : Word) :
    encodeTokenRevClock c w =
      (w.drop (w.length - c.length)).reverse.flatMap (fun b => [true, b]) := by
  unfold encodeTokenRevClock
  induction c using List.reverseRecOn with
  | nil => simp [eps_eq_nil]
  | append_singleton c' b ih =>
    simp only [recNotation_append_singleton, Matrix.cons_val_zero, ih]
    have hpred : predW (c' ++ [b]) = c' := predW_append_singleton c' b
    rw [hpred, dropClock_eq]
    simp only [List.length_append, List.length_singleton]
    by_cases hlt : c'.length < w.length
    · rw [take_sub_succ_eq_append w hlt, condW_append_singleton,
        drop_sub_succ_eq_cons w hlt, List.reverse_cons, List.flatMap_append]
      cases w[w.length - c'.length - 1]'(by omega) <;>
        simp [s0_eq_append, s1_eq_append, List.append_assoc]
    · have h0 : w.length - c'.length = 0 := by omega
      have h1 : w.length - (c'.length + 1) = 0 := by omega
      rw [h0, h1, List.take_zero]
      simp

theorem memSTP_encodeTokenRevClock :
    MemSTP (m := 1) (n := 1) (fun x y => encodeTokenRevClock (x 0) (y 0)) := by
  have heq : (fun (x : Fin 1 → Word) (y : Fin 1 → Word) => encodeTokenRevClock (x 0) (y 0)) =
      fun x y => recNotation (m := 0) (n := 1) (fun _ _ _ => eps)
        (fun z _ ys acc =>
          let cur := dropClock (predW z) (ys 0)
          condW cur acc (s0 (s1 acc)) (s1 (s1 acc)))
        (x 0) (fun i => x i.succ) y := by
    funext x y
    unfold encodeTokenRevClock
    have h0 : (fun i : Fin 0 => x i.succ) = ![] := funext fun i => i.elim0
    have hy : y = ![y 0] := funext fun j => by fin_cases j; rfl
    rw [h0, ← hy]
  rw [heq]
  refine MemSTP.srec_apply MemSTP.const_eps ?_
  have hcur : MemSTP (m := 1) (n := 2) (fun x y => dropClock (predW (x 0)) (y 0)) :=
    MemSTP.comp1_1 memSTP_dropClock (MemSTP.pred_comp (MemSTP.projN 0)) (MemSTP.projS 0)
  exact MemSTP.cond_comp hcur (MemSTP.projS 1)
    (MemSTP.s0_comp (MemSTP.s1_comp (MemSTP.projS 1)))
    (MemSTP.s1_comp (MemSTP.s1_comp (MemSTP.projS 1)))

/-- 2-bit token encoding of a word: each bit `b` maps to `[true, b]`. -/
@[expose] def encodeTokenWord (w : Word) : Word :=
  w.flatMap (fun b => [true, b])

/-- Semantic characterization of `encodeTokenWord`. -/
theorem encodeTokenWord_eq_flatMap (w : Word) :
    encodeTokenWord w = w.flatMap (fun b => [true, b]) := rfl

@[simp] theorem length_encodeTokenWord (w : Word) :
    (encodeTokenWord w).length = 2 * w.length := by
  induction w with
  | nil => simp [encodeTokenWord]
  | cons b bs ih =>
    simp only [encodeTokenWord, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- Clocked `encodeTokenWord`: equals `encodeTokenWord w` whenever `w.length ≤ c.length`. -/
@[expose] def encodeTokenClock (c w : Word) : Word :=
  encodeTokenRevClock c (revClock c w)

theorem encodeTokenClock_eq {c w : Word} (h : w.length ≤ c.length) :
    encodeTokenClock c w = encodeTokenWord w := by
  rw [encodeTokenClock, revClock_eq h, encodeTokenRevClock_eq_prefix]
  simp [encodeTokenWord, show w.length - c.length = 0 by omega]

theorem memSTP_encodeTokenClock :
    MemSTP (m := 1) (n := 1) (fun x y => encodeTokenClock (x 0) (y 0)) :=
  MemSTP.comp1_1 memSTP_encodeTokenRevClock (MemSTP.projN 0) memSTP_revClock

/-- Clocked `Turing.MultiTapeTM.frame`: equals `frame w` whenever `w.length ≤ c.length`. -/
@[expose] def frameClock (c w : Word) : Word := s0 (encodeTokenClock c w)

private theorem frame_eq_encodeTokenWord_s0 (w : Word) :
    frame w = encodeTokenWord w ++ [false] := by
  induction w with
  | nil => rfl
  | cons b bs _ =>
    simp [frame, encodeTokenWord]

theorem frameClock_eq {c w : Word} (h : w.length ≤ c.length) :
    frameClock c w = frame w := by
  rw [frameClock, encodeTokenClock_eq h, frame_eq_encodeTokenWord_s0, s0_eq_append]

theorem memSTP_frameClock : MemSTP (m := 1) (n := 1) (fun x y => frameClock (x 0) (y 0)) :=
  MemSTP.s0_comp memSTP_encodeTokenClock

/-- Clocked computation of `encList encBits (List.ofFn w)` for a fixed tuple width `m`. -/
@[expose] def encListClock : ∀ (m : ℕ), Word → (Fin m → Word) → Word
  | 0, _, _ => eps
  | m + 1, c, w =>
    appendClock c (frameClock c (w 0)) (encListClock m c (fun i => w i.succ))

theorem encListClock_eq {m : ℕ} {c : Word} {w : Fin m → Word}
    (h : (encList encBits (List.ofFn w)).length ≤ c.length) :
    encListClock m c w = encList encBits (List.ofFn w) := by
  induction m with
  | zero => simp [encListClock, eps_eq_nil, encList_nil]
  | succ m ih =>
    rw [List.ofFn_succ, encList_cons, encBits_apply] at h ⊢
    rw [encListClock]
    have hhead : (w 0).length ≤ c.length := by
      have hlen : (frame (w 0)).length = 2 * (w 0).length + 1 := by
        rw [frame_eq_encodeTokenWord_s0]
        simp
      simp only [List.length_append] at h
      omega
    have htail : (encList encBits (List.ofFn fun i : Fin m => w i.succ)).length ≤ c.length := by
      simp only [List.length_append] at h
      omega
    rw [frameClock_eq hhead, ih htail, appendClock_eq htail]

theorem memSTP_encListClock (m : ℕ) :
    MemSTP (m := 1) (n := m) (fun x y => encListClock m (x 0) y) := by
  induction m with
  | zero => exact MemSTP.const_eps
  | succ m ih =>
    have hframe : MemSTP (m := 1) (n := m + 1) (fun x y => frameClock (x 0) (y 0)) :=
      MemSTP.comp1_1 memSTP_frameClock (MemSTP.projN 0) (MemSTP.projS 0)
    have htail : MemSTP (m := 1) (n := m + 1)
        (fun x y => encListClock m (x 0) (fun i => y i.succ)) :=
      MemSTP.reindex ih id Fin.succ
    exact MemSTP.comp1_2 memSTP_appendClock (MemSTP.projN 0) hframe htail

/-- Clocked computation of `encPi encBits` matching the exact index order of `encPi`. -/
@[expose] noncomputable def encPiClock (m : ℕ) (c : Word) (w : Fin m → Word) : Word :=
  encListClock (Fintype.card (Fin m)) c (fun i => w ((Fintype.equivFin (Fin m)).symm i))

theorem encPiClock_eq {m : ℕ} {c : Word} {w : Fin m → Word}
    (h : (encPi encBits w).length ≤ c.length) :
    encPiClock m c w = encPi encBits w := by
  rw [encPi_apply] at h ⊢
  exact encListClock_eq h

theorem memSTP_encPiClock (m : ℕ) :
    MemSTP (m := 1) (n := m) (fun x y => encPiClock m (x 0) y) :=
  MemSTP.reindex (memSTP_encListClock (Fintype.card (Fin m))) id (Fintype.equivFin (Fin m)).symm

/-! ### 2-Bit-Token Tuple Packing and Extraction in `ST_P` -/

/-- Pack a fixed `d`-tuple of words as `encodeTokenWord (u 0) ++ 00 ++ ... ++ 00`. -/
@[expose] def packTuple : ∀ {d : ℕ}, (Fin d → Word) → Word
  | 0, _ => []
  | _ + 1, u => encodeTokenWord (u 0) ++ [false, false] ++ packTuple (fun i => u i.succ)

theorem length_packTuple {d : ℕ} (u : Fin d → Word) :
    (packTuple u).length = 2 * (∑ i : Fin d, (u i).length + d) := by
  induction d with
  | zero => simp [packTuple]
  | succ d ih =>
    simp only [packTuple, List.length_append, length_encodeTokenWord, List.length_cons,
      List.length_nil, ih, Fin.sum_univ_succ]
    omega

/-- Clocked tuple packer: equals `packTuple u` whenever `(packTuple u).length ≤ c.length`. -/
@[expose] def packTupleClock : ∀ (d : ℕ), Word → (Fin d → Word) → Word
  | 0, _, _ => eps
  | d + 1, c, u =>
    appendClock c (s0 (s0 (encodeTokenClock c (u 0))))
      (packTupleClock d c (fun i => u i.succ))

theorem packTupleClock_eq {d : ℕ} {c : Word} {u : Fin d → Word}
    (h : (packTuple u).length ≤ c.length) :
    packTupleClock d c u = packTuple u := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [packTuple, List.length_append, length_encodeTokenWord, List.length_cons,
      List.length_nil] at h
    have h0 : (u 0).length ≤ c.length := by omega
    have htail : (packTuple (fun i : Fin d => u i.succ)).length ≤ c.length := by omega
    rw [packTupleClock, encodeTokenClock_eq h0, ih htail, appendClock_eq htail]
    simp [packTuple, s0_eq_append, List.append_assoc]

theorem memSTP_packTupleClock (d : ℕ) :
    MemSTP (m := 1) (n := d) (fun x y => packTupleClock d (x 0) y) := by
  induction d with
  | zero => exact MemSTP.const_eps
  | succ d ih =>
    have h0 : MemSTP (m := 1) (n := d + 1) (fun x y => s0 (s0 (encodeTokenClock (x 0) (y 0)))) :=
      MemSTP.s0_comp (MemSTP.s0_comp
        (MemSTP.comp1_1 memSTP_encodeTokenClock (MemSTP.projN 0) (MemSTP.projS 0)))
    have htail : MemSTP (m := 1) (n := d + 1)
        (fun x y => packTupleClock d (x 0) (fun i => y i.succ)) :=
      MemSTP.reindex ih id Fin.succ
    exact MemSTP.comp1_2 memSTP_appendClock (MemSTP.projN 0) h0 htail

/-- Bit width needed to store separator counts `0, 1, ..., d + 1`. -/
@[expose] def tagWidth (d : ℕ) : ℕ := Nat.log2 (d + 1) + 1

theorem lt_two_pow_tagWidth (d : ℕ) : d + 1 < 2 ^ tagWidth d :=
  Nat.lt_log2_self

/-- One right-to-left 2-bit-token step when scanning `W` for field `j` (`target = d - j.val`).
The accumulator stores `rev_field ++ tag(sepCount)` with tag width `tagWidth d`. -/
@[expose] def scanFieldStep (d : ℕ) (target : ℕ) (cur acc : Word) : Word :=
  let B := tagWidth d
  let k := readTag B acc
  let body := dropBits B acc
  condW cur acc
    (condW (predW cur) acc
      (let nextK : Fin (2 ^ B) :=
        ⟨min (k.val + 1) (d + 1), lt_of_le_of_lt (Nat.min_le_right _ _) (lt_two_pow_tagWidth d)⟩
       pushTag B nextK body)
      (if k.val = target then pushTag B k (s0 body) else acc))
    (if k.val = target then pushTag B k (s1 body) else acc)

private theorem memSTP_scanFieldStep (d target : ℕ) :
    MemSTP (m := 0) (n := 2) (fun _ y => scanFieldStep d target (y 0) (y 1)) := by
  let B := tagWidth d
  let branch : Fin (2 ^ B) → SortedFun 0 2 := fun k _ y =>
    let body := dropBits B (y 1)
    let nextK : Fin (2 ^ B) :=
      ⟨min (k.val + 1) (d + 1), lt_of_le_of_lt (Nat.min_le_right _ _) (lt_two_pow_tagWidth d)⟩
    condW (y 0) (y 1)
      (condW (predW (y 0)) (y 1) (pushTag B nextK body)
        (if k.val = target then pushTag B k (s0 body) else y 1))
      (if k.val = target then pushTag B k (s1 body) else y 1)
  have heq : (fun (_ : Fin 0 → Word) (y : Fin 2 → Word) => scanFieldStep d target (y 0) (y 1)) =
      fun x y => branch (readTag B (y 1)) x y := rfl
  rw [heq]
  refine MemSTP.caseTag B (m := 0) (n := 2) (MemSTP.projS 1) (fun k => ?_)
  have hbody : MemSTP (m := 0) (n := 2) (fun _ y => dropBits B (y 1)) :=
    MemSTP.dropBits_comp B (MemSTP.projS 1)
  let nextK : Fin (2 ^ B) :=
    ⟨min (k.val + 1) (d + 1), lt_of_le_of_lt (Nat.min_le_right _ _) (lt_two_pow_tagWidth d)⟩
  have hsep : MemSTP (m := 0) (n := 2) (fun _ y => pushTag B nextK (dropBits B (y 1))) :=
    MemSTP.pushTag_comp B nextK hbody
  have hbit0 : MemSTP (m := 0) (n := 2)
      (fun _ y => if k.val = target then pushTag B k (s0 (dropBits B (y 1))) else y 1) := by
    by_cases ht : k.val = target
    · simpa [ht] using MemSTP.pushTag_comp B k (MemSTP.s0_comp hbody)
    · simpa [ht] using MemSTP.projS 1
  have hbit1 : MemSTP (m := 0) (n := 2)
      (fun _ y => if k.val = target then pushTag B k (s1 (dropBits B (y 1))) else y 1) := by
    by_cases ht : k.val = target
    · simpa [ht] using MemSTP.pushTag_comp B k (MemSTP.s1_comp hbody)
    · simpa [ht] using MemSTP.projS 1
  have hzero : MemSTP (m := 0) (n := 2)
      (fun _ y => condW (predW (y 0)) (y 1) (pushTag B nextK (dropBits B (y 1)))
        (if k.val = target then pushTag B k (s0 (dropBits B (y 1))) else y 1)) :=
    MemSTP.cond_comp (MemSTP.pred_comp (MemSTP.projS 0)) (MemSTP.projS 1) hsep hbit0
  exact MemSTP.cond_comp (MemSTP.projS 0) (MemSTP.projS 1) hzero hbit1

/-- Clocked scan extracting field `j` (reversed, with tag) from `W`. -/
@[expose] def scanFieldClock (d : ℕ) (target : ℕ) (c W : Word) : Word :=
  recNotation (m := 0) (n := 1)
    (fun _ _ _ => pushTag (tagWidth d) ⟨0, Nat.two_pow_pos _⟩ eps)
    (fun z _ ys acc => scanFieldStep d target (drop2Clock (predW z) (ys 0)) acc)
    c ![] ![W]

theorem memSTP_scanFieldClock (d target : ℕ) :
    MemSTP (m := 1) (n := 1) (fun x y => scanFieldClock d target (x 0) (y 0)) := by
  have heq : (fun (x : Fin 1 → Word) (y : Fin 1 → Word) => scanFieldClock d target (x 0) (y 0)) =
      fun x y => recNotation (m := 0) (n := 1)
        (fun _ _ _ => pushTag (tagWidth d) ⟨0, Nat.two_pow_pos _⟩ eps)
        (fun z _ ys acc => scanFieldStep d target (drop2Clock (predW z) (ys 0)) acc)
        (x 0) (fun i => x i.succ) y := by
    funext x y
    unfold scanFieldClock
    have h0 : (fun i : Fin 0 => x i.succ) = ![] := funext fun i => i.elim0
    have hy : y = ![y 0] := funext fun j => by fin_cases j; rfl
    rw [h0, ← hy]
  rw [heq]
  refine MemSTP.srec_apply (MemSTP.const _) ?_
  have hcur : MemSTP (m := 1) (n := 2) (fun x y => drop2Clock (predW (x 0)) (y 0)) :=
    MemSTP.comp1_1 memSTP_drop2Clock (MemSTP.pred_comp (MemSTP.projN 0)) (MemSTP.projS 0)
  exact MemSTP.comp0_2 (memSTP_scanFieldStep d target) hcur (MemSTP.projS 1)

/-- Clocked tuple field extractor: recovers `u j` from `packTuple u` whenever
`(packTuple u).length ≤ c.length`. -/
@[expose] def extractFieldClock (d : ℕ) (j : Fin d) (c W : Word) : Word :=
  revClock c (dropBits (tagWidth d) (scanFieldClock d (d - j.val) c W))

theorem memSTP_extractFieldClock (d : ℕ) (j : Fin d) :
    MemSTP (m := 1) (n := 1) (fun x y => extractFieldClock d j (x 0) (y 0)) :=
  MemSTP.comp1_1 memSTP_revClock (MemSTP.projN 0)
    (MemSTP.dropBits_comp (tagWidth d) (memSTP_scanFieldClock d (d - j.val)))

private theorem scanFieldStep_sep (d target : ℕ) (pref : Word)
    (k : Fin (2 ^ tagWidth d)) (body : Word) :
    scanFieldStep d target (pref ++ [false, false]) (pushTag (tagWidth d) k body) =
      pushTag (tagWidth d)
        ⟨min (k.val + 1) (d + 1), lt_of_le_of_lt (Nat.min_le_right _ _) (lt_two_pow_tagWidth d)⟩
        body := by
  have h1 : pref ++ [false, false] = (pref ++ [false]) ++ [false] := by simp [List.append_assoc]
  dsimp only [scanFieldStep]
  simp only [readTag_pushTag, dropBits_pushTag, h1, condW_append_singleton, Bool.false_eq_true,
    ↓reduceIte, predW_append_singleton]

private theorem scanFieldStep_bit (d target : ℕ) (pref : Word) (b : Bool)
    (k : Fin (2 ^ tagWidth d)) (body : Word) :
    scanFieldStep d target (pref ++ [true, b]) (pushTag (tagWidth d) k body) =
      pushTag (tagWidth d) k (if k.val = target then body ++ [b] else body) := by
  have h1 : pref ++ [true, b] = (pref ++ [true]) ++ [b] := by simp [List.append_assoc]
  dsimp only [scanFieldStep]
  simp only [readTag_pushTag, dropBits_pushTag, h1, condW_append_singleton]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, predW_append_singleton, condW_append_singleton]
    split_ifs <;> rfl
  · simp only [↓reduceIte]
    split_ifs <;> rfl

private theorem scanFieldStep_nil (d target : ℕ) (acc : Word) :
    scanFieldStep d target [] acc = acc := by
  simp [scanFieldStep]

private theorem scanFieldClock_step_eq (d target : ℕ) (W : Word) (c : Word) :
    scanFieldClock d target c W =
      (List.range c.length).foldl (fun acc i =>
        scanFieldStep d target (W.take (W.length - 2 * i)) acc)
        (pushTag (tagWidth d) ⟨0, Nat.two_pow_pos _⟩ eps) := by
  unfold scanFieldClock
  induction c using List.reverseRecOn with
  | nil => simp
  | append_singleton c' b ih =>
    simp only [recNotation_append_singleton, Matrix.cons_val_zero, List.length_append,
      List.length_singleton, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih, predW_append_singleton, drop2Clock_eq]

private theorem foldl_congr_eq {α β : Type*} {f g : β → α → β} {l : List α} {init : β}
    (h : ∀ b, ∀ a ∈ l, f b a = g b a) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [h init a (List.mem_cons_self ..)]
    exact ih fun b x hx => h b x (List.mem_cons_of_mem a hx)

private theorem foldl_range_scan_append (d target : ℕ) (A B : Word)
    (hBeven : ∃ m, B.length = 2 * m) (init : Word) (n : ℕ) (hn : B.length / 2 ≤ n) :
    (List.range n).foldl (fun acc i =>
      scanFieldStep d target ((A ++ B).take ((A ++ B).length - 2 * i)) acc) init =
    (List.range (n - B.length / 2)).foldl (fun acc i =>
      scanFieldStep d target (A.take (A.length - 2 * i)) acc)
      ((List.range (B.length / 2)).foldl (fun acc i =>
        scanFieldStep d target ((A ++ B).take ((A ++ B).length - 2 * i)) acc) init) := by
  obtain ⟨m, hm⟩ := hBeven
  have hdiv : B.length / 2 = m := by omega
  rw [hdiv] at hn ⊢
  have hsplit : List.range n = List.range m ++ (List.range (n - m)).map (fun i => i + m) := by
    have hn' : n = m + (n - m) := by omega
    conv_lhs => rw [hn', List.range_add]
    congr 1
    exact List.map_congr_left fun i _ => Nat.add_comm m i
  rw [hsplit, List.foldl_append, List.foldl_map]
  refine foldl_congr_eq fun acc i _ => ?_
  have hlen : (A ++ B).length - 2 * (i + m) = A.length - 2 * i := by
    simp only [List.length_append, hm]; omega
  rw [hlen, List.take_append_of_le_length (Nat.sub_le _ _)]

private theorem foldl_range_scan_sep (d target : ℕ) (A : Word)
    (k : Fin (2 ^ tagWidth d)) (body : Word) :
    (List.range 1).foldl (fun acc i =>
      scanFieldStep d target
        ((A ++ [false, false]).take ((A ++ [false, false]).length - 2 * i)) acc)
      (pushTag (tagWidth d) k body) =
    pushTag (tagWidth d)
      ⟨min (k.val + 1) (d + 1), lt_of_le_of_lt (Nat.min_le_right _ _) (lt_two_pow_tagWidth d)⟩
      body := by
  simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.sub_zero,
    List.take_length]
  exact scanFieldStep_sep d target A k body

private theorem foldl_range_scan_encodeToken (d target : ℕ) (A w : Word)
    (k : Fin (2 ^ tagWidth d)) (body : Word) :
    (List.range w.length).foldl (fun acc i =>
      scanFieldStep d target
        ((A ++ encodeTokenWord w).take ((A ++ encodeTokenWord w).length - 2 * i)) acc)
      (pushTag (tagWidth d) k body) =
    pushTag (tagWidth d) k (if k.val = target then body ++ w.reverse else body) := by
  induction w using List.reverseRecOn generalizing body with
  | nil =>
    simp [encodeTokenWord]
  | append_singleton w' b ih =>
    have htok : encodeTokenWord (w' ++ [b]) = encodeTokenWord w' ++ [true, b] := by
      simp [encodeTokenWord]
    rw [htok, ← List.append_assoc]
    have hsplit : (w' ++ [b]).length = w'.length + 1 := by simp
    rw [hsplit]
    have h1 := foldl_range_scan_append d target (A ++ encodeTokenWord w') [true, b]
      ⟨1, rfl⟩ (pushTag (tagWidth d) k body) (w'.length + 1) (by simp)
    simp only [List.length_cons, List.length_nil, show (2 : ℕ) / 2 = 1 by rfl,
      Nat.add_sub_cancel] at h1
    rw [h1]
    have hstep :
        (List.range 1).foldl (fun acc i =>
          scanFieldStep d target
            (((A ++ encodeTokenWord w') ++ [true, b]).take
              (((A ++ encodeTokenWord w') ++ [true, b]).length - 2 * i)) acc)
          (pushTag (tagWidth d) k body) =
        pushTag (tagWidth d) k (if k.val = target then body ++ [b] else body) := by
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.sub_zero,
        List.take_length]
      exact scanFieldStep_bit d target (A ++ encodeTokenWord w') b k body
    rw [hstep, ih]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    split_ifs <;> simp [List.append_assoc]

private theorem foldl_range_scan_nil (d target : ℕ) (n : ℕ) (acc : Word) :
    (List.range n).foldl (fun a i =>
      scanFieldStep d target (([] : Word).take (([] : Word).length - 2 * i)) a) acc = acc := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [scanFieldStep_nil]

private theorem foldl_range_scan_packTuple (d target : ℕ) :
    ∀ (r : ℕ), r ≤ d → ∀ (A : Word) (u : Fin r → Word)
      (k : Fin (2 ^ tagWidth d)) (hk : k.val + r ≤ d) (body : Word)
      (n : ℕ), (packTuple u).length / 2 ≤ n →
    (List.range n).foldl (fun acc i =>
      scanFieldStep d target ((A ++ packTuple u).take ((A ++ packTuple u).length - 2 * i)) acc)
      (pushTag (tagWidth d) k body) =
    (List.range (n - (packTuple u).length / 2)).foldl (fun acc i =>
      scanFieldStep d target (A.take (A.length - 2 * i)) acc)
      (pushTag (tagWidth d)
        ⟨k.val + r, lt_of_le_of_lt (by omega) (lt_two_pow_tagWidth d)⟩
        (if h : k.val < target ∧ target ≤ k.val + r then
          body ++ (u ⟨k.val + r - target, by omega⟩).reverse
        else body)) := by
  intro r
  induction r with
  | zero =>
    intro _ A u k _ body n _
    simp only [packTuple, List.append_nil, List.length_nil, Nat.zero_div, Nat.sub_zero,
      Nat.add_zero]
    have hnot : ¬ (k.val < target ∧ target ≤ k.val) := by omega
    simp only [hnot, ↓reduceDIte]
  | succ r ih =>
    intro hr A u k hk body n hn
    have hpack : A ++ packTuple u =
        ((A ++ encodeTokenWord (u 0)) ++ [false, false]) ++
          packTuple (fun i : Fin r => u i.succ) := by
      simp [packTuple, List.append_assoc]
    have hlen_u0 : ∃ m, (encodeTokenWord (u 0)).length = 2 * m :=
      ⟨(u 0).length, length_encodeTokenWord _⟩
    have hlen_full : (packTuple u).length / 2 =
        (u 0).length + 1 + (packTuple (fun i : Fin r => u i.succ)).length / 2 := by
      simp only [packTuple, List.length_append, length_encodeTokenWord, List.length_cons,
        List.length_nil, length_packTuple]
      omega
    rw [hpack]
    have hstep1 := ih (by omega) ((A ++ encodeTokenWord (u 0)) ++ [false, false])
      (fun i => u i.succ) k (by omega) body n (by omega)
    rw [hstep1]
    set k1 : Fin (2 ^ tagWidth d) :=
      ⟨k.val + r, lt_of_le_of_lt (by omega) (lt_two_pow_tagWidth d)⟩
    set body1 : Word :=
      if h : k.val < target ∧ target ≤ k.val + r then
        body ++ (u (Fin.succ ⟨k.val + r - target, by omega⟩)).reverse
      else body
    have hstep2 := foldl_range_scan_append d target (A ++ encodeTokenWord (u 0)) [false, false]
      ⟨1, rfl⟩ (pushTag (tagWidth d) k1 body1)
      (n - (packTuple (fun i : Fin r => u i.succ)).length / 2) (by simp; omega)
    rw [hstep2]
    simp only [List.length_cons, List.length_nil, show (2 : ℕ) / 2 = 1 by rfl]
    rw [foldl_range_scan_sep]
    have hmin : min (k1.val + 1) (d + 1) = k.val + (r + 1) := by
      dsimp only [k1]; omega
    have hstep3 := foldl_range_scan_append d target A (encodeTokenWord (u 0))
      hlen_u0 (pushTag (tagWidth d)
        ⟨min (k1.val + 1) (d + 1), lt_of_le_of_lt (Nat.min_le_right _ _) (lt_two_pow_tagWidth d)⟩
        body1)
      (n - (packTuple (fun i : Fin r => u i.succ)).length / 2 - 1)
      (by rw [length_encodeTokenWord]; omega)
    rw [hstep3]
    have hdiv_u0 : (encodeTokenWord (u 0)).length / 2 = (u 0).length := by
      rw [length_encodeTokenWord]; omega
    rw [hdiv_u0, foldl_range_scan_encodeToken]
    have hrem : n - (packTuple (fun i : Fin r => u i.succ)).length / 2 - 1 - (u 0).length =
        n - (packTuple u).length / 2 := by omega
    rw [hrem]
    congr 2
    · exact Fin.ext hmin
    · dsimp only [body1]
      simp only [hmin]
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · omega
      · congr 3; apply Fin.ext; simp only [Fin.val_zero]; omega
      · omega
      · congr 3; apply Fin.ext; simp only [Fin.val_succ]; omega
      · omega
      · omega
      · rfl

/-- Correctness of `extractFieldClock`: recovers `u j` from `packTuple u` whenever
`(packTuple u).length ≤ c.length`. -/
theorem extractFieldClock_packTuple {d : ℕ} (j : Fin d) {c : Word} {u : Fin d → Word}
    (h : (packTuple u).length ≤ c.length) :
    extractFieldClock d j c (packTuple u) = u j := by
  have hscan := scanFieldClock_step_eq d (d - j.val) (packTuple u) c
  have hmain := foldl_range_scan_packTuple d (d - j.val) d le_rfl [] u
    ⟨0, Nat.two_pow_pos _⟩ (by simp) eps c.length (by omega)
  simp only [List.nil_append] at hmain
  rw [extractFieldClock, hscan, hmain, foldl_range_scan_nil, dropBits_pushTag]
  have hj : 0 < d - j.val ∧ d - j.val ≤ 0 + d := by have := j.isLt; omega
  rw [dite_eq_left hj]
  simp only [eps_eq_nil, List.nil_append]
  have hidx : (⟨0 + d - (d - j.val), by have := j.isLt; omega⟩ : Fin d) = j :=
    Fin.ext (by change 0 + d - (d - j.val) = j.val; have := j.isLt; omega)
  rw [hidx]
  have hlen : (u j).length ≤ c.length := by
    have h1 := length_packTuple u
    have h2 : (u j).length ≤ ∑ i : Fin d, (u i).length :=
      Finset.single_le_sum (f := fun i : Fin d => (u i).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  rw [revClock_eq (by simpa using hlen), List.reverse_reverse]

end Papers.lipics_mfcs_2021_35
