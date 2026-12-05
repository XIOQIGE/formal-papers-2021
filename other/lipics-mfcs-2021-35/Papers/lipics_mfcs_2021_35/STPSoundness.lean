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
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Soundness of `ST_P`: Polymax Length Bound, `ST_P ⊆ FPTIME`, and Polytime `⊞`

This module proves the soundness direction of Bellantoni–Cook's characterization of `FPTIME`:
every function in `ST_P` satisfies a polymax length bound and is computable in polynomial time
on `CslibFrontier`'s multi-tape Turing machines (`ComputableInPolyTime`). It also proves that
the fixed tree-recursion step function `⊞` (`boxplus`) is computable in polynomial time.

## Main results

* `MemSTP.polymax`: every `f ∈ ST_P(m; n)` satisfies
  `|f(x̄; ȳ)| ≤ p(∑ |x_i|) + max_j |y_j|` for some polynomial `p : Polynomial ℕ`.
* `MemSTP.computableInPolyTime`: every `f ∈ ST_P(m; n)` is computable in polynomial time.
* `MemSTP.computableInPolyTime_normal`: normal-input specialization `ST_P(m; 0) ⊆ FPTIME`.
* `computableInPolyTime_boxplus`: `⊞` is computable in polynomial time.
-/

public section

namespace Papers.lipics_mfcs_2021_35

open Cslib Turing.MultiTapeTM

/-! ### Polymax Length Bound for `ST_P` -/

private theorem polynomial_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private theorem eval_finset_sum_nat {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) (a : ℕ) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- **Bellantoni–Cook Polymax Bounding Lemma**: every `f ∈ ST_P(m; n)` has a polynomial
`p : Polynomial ℕ` such that `|f(x̄; ȳ)| ≤ p(∑ i, |x_i|) + max_j |y_j|` for all inputs. -/
theorem MemSTP.polymax {m n : ℕ} {f : SortedFun m n} (hf : MemSTP f) :
    ∃ p : Polynomial ℕ, ∀ (x : Fin m → Word) (y : Fin n → Word),
      (f x y).length ≤ p.eval (∑ i : Fin m, (x i).length) +
        Finset.univ.sup (fun j : Fin n => (y j).length) := by
  induction hf with
  | of_initial h =>
    cases h with
    | eps => exact ⟨0, fun _ _ => by simp⟩
    | s0 =>
      refine ⟨1, fun _ y => ?_⟩
      have h0 : (y 0).length ≤ Finset.univ.sup (fun j : Fin 1 => (y j).length) :=
        Finset.le_sup (f := fun j : Fin 1 => (y j).length) (Finset.mem_univ (0 : Fin 1))
      simp only [length_s0, Polynomial.eval_one]
      omega
    | s1 =>
      refine ⟨1, fun _ y => ?_⟩
      have h0 : (y 0).length ≤ Finset.univ.sup (fun j : Fin 1 => (y j).length) :=
        Finset.le_sup (f := fun j : Fin 1 => (y j).length) (Finset.mem_univ (0 : Fin 1))
      simp only [length_s1, Polynomial.eval_one]
      omega
    | pred =>
      refine ⟨0, fun _ y => ?_⟩
      have h0 : (y 0).length ≤ Finset.univ.sup (fun j : Fin 1 => (y j).length) :=
        Finset.le_sup (f := fun j : Fin 1 => (y j).length) (Finset.mem_univ (0 : Fin 1))
      simp only [length_predW, Polynomial.eval_zero, zero_add]
      omega
    | cond =>
      refine ⟨0, fun _ y => ?_⟩
      have h1 : (y 1).length ≤ Finset.univ.sup (fun j : Fin 4 => (y j).length) :=
        Finset.le_sup (f := fun j : Fin 4 => (y j).length) (Finset.mem_univ (1 : Fin 4))
      have h2 : (y 2).length ≤ Finset.univ.sup (fun j : Fin 4 => (y j).length) :=
        Finset.le_sup (f := fun j : Fin 4 => (y j).length) (Finset.mem_univ (2 : Fin 4))
      have h3 : (y 3).length ≤ Finset.univ.sup (fun j : Fin 4 => (y j).length) :=
        Finset.le_sup (f := fun j : Fin 4 => (y j).length) (Finset.mem_univ (3 : Fin 4))
      have hc := length_condW_le (y 0) (y 1) (y 2) (y 3)
      simp only [Polynomial.eval_zero, zero_add]
      omega
    | projNormal i =>
      refine ⟨Polynomial.X, fun x _ => ?_⟩
      have hi : (x i).length ≤ ∑ k, (x k).length :=
        Finset.single_le_sum (f := fun k => (x k).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      simp only [Polynomial.eval_X]
      omega
    | projSafe j =>
      refine ⟨0, fun _ y => ?_⟩
      have hj : (y j).length ≤ Finset.univ.sup (fun k => (y k).length) :=
        Finset.le_sup (f := fun k => (y k).length) (Finset.mem_univ j)
      simp only [Polynomial.eval_zero, zero_add]
      exact hj
  | @comp m n k l h r s _ _ _ ihh ihr ihs =>
    obtain ⟨ph, hph⟩ := ihh
    choose pr hpr using ihr
    choose ps hps using ihs
    let sumR : Polynomial ℕ := ∑ i : Fin k, pr i
    let sumS : Polynomial ℕ := ∑ j : Fin l, ps j
    refine ⟨ph.comp sumR + sumS, fun x y => ?_⟩
    have hmain := hph (fun i => r i x ![]) (fun j => s j x y)
    have hsum_r : (∑ i : Fin k, (r i x ![]).length) ≤ sumR.eval (∑ t : Fin m, (x t).length) := by
      rw [eval_finset_sum_nat]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa using hpr i x ![]
    have hph_le : ph.eval (∑ i : Fin k, (r i x ![]).length) ≤
        (ph.comp sumR).eval (∑ t : Fin m, (x t).length) := by
      rw [Polynomial.eval_comp]
      exact polynomial_eval_mono ph hsum_r
    have hsup_s : Finset.univ.sup (fun j : Fin l => (s j x y).length) ≤
        sumS.eval (∑ t : Fin m, (x t).length) +
          Finset.univ.sup (fun t : Fin n => (y t).length) := by
      refine Finset.sup_le fun j _ => ?_
      have hj := hps j x y
      have hpsj : (ps j).eval (∑ t : Fin m, (x t).length) ≤
          sumS.eval (∑ t : Fin m, (x t).length) := by
        rw [eval_finset_sum_nat]
        exact Finset.single_le_sum (f := fun j' => (ps j').eval _)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    simp only [sortedComp_eval, Polynomial.eval_add]
    omega
  | @srec m n g h _ _ ihg ihh =>
    obtain ⟨pg, hpg⟩ := ihg
    obtain ⟨ph, hph⟩ := ihh
    refine ⟨pg + Polynomial.X * ph, fun x y => ?_⟩
    have hmain : ∀ (z : Word) (xs : Fin m → Word),
        (sortedRec g h (Fin.cons z xs) y).length ≤
          pg.eval (∑ i : Fin m, (xs i).length) +
            z.length * ph.eval (z.length + ∑ i : Fin m, (xs i).length) +
            Finset.univ.sup (fun j : Fin n => (y j).length) := by
      intro z xs
      induction z using List.reverseRecOn with
      | nil =>
        rw [sortedRec_nil]
        have hg := hpg (Fin.cons [] xs) y
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, List.length_nil, zero_add,
          Nat.zero_mul, add_zero] at hg ⊢
        exact hg
      | append_singleton z' b ih =>
        rw [sortedRec_append_singleton]
        have hh := hph (Fin.cons (z' ++ [b]) xs) (Fin.snoc y (sortedRec g h (Fin.cons z' xs) y))
        have hsum_eq : (∑ i : Fin (m + 1),
            ((Fin.cons (z' ++ [b]) xs : Fin (m + 1) → Word) i).length) =
            (z' ++ [b]).length + ∑ i : Fin m, (xs i).length := by
          simp [Fin.sum_univ_succ]
        rw [hsum_eq] at hh
        have hsup_snoc :
            Finset.univ.sup (fun j : Fin (n + 1) =>
              ((Fin.snoc y (sortedRec g h (Fin.cons z' xs) y) : Fin (n + 1) → Word) j).length) ≤
            max (Finset.univ.sup (fun j : Fin n => (y j).length))
              (sortedRec g h (Fin.cons z' xs) y).length := by
          refine Finset.sup_le fun j _ => ?_
          refine Fin.lastCases ?_ (fun j₀ => ?_) j
          · simp only [Fin.snoc_last]; exact le_max_right _ _
          · simp only [Fin.snoc_castSucc]
            exact (Finset.le_sup (f := fun k => (y k).length) (Finset.mem_univ j₀)).trans
              (le_max_left _ _)
        have hmono : ph.eval (z'.length + ∑ i : Fin m, (xs i).length) ≤
            ph.eval ((z' ++ [b]).length + ∑ i : Fin m, (xs i).length) :=
          polynomial_eval_mono ph (by simp)
        have hlen_z : (z' ++ [b]).length = z'.length + 1 := by simp
        have hmul : z'.length * ph.eval (z'.length + ∑ i : Fin m, (xs i).length) ≤
            z'.length * ph.eval ((z' ++ [b]).length + ∑ i : Fin m, (xs i).length) :=
          Nat.mul_le_mul_left _ hmono
        rw [hlen_z, Nat.add_mul, Nat.one_mul]
        rw [← hlen_z]
        omega
    have hx : x = Fin.cons (x 0) (fun i : Fin m => x i.succ) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    have hbound := hmain (x 0) (fun i => x i.succ)
    rw [← hx] at hbound
    have hsum_x : (∑ i : Fin (m + 1), (x i).length) =
        (x 0).length + ∑ i : Fin m, (x i.succ).length :=
      Fin.sum_univ_succ _
    have hpg_mono : pg.eval (∑ i : Fin m, (x i.succ).length) ≤
        pg.eval (∑ i : Fin (m + 1), (x i).length) :=
      polynomial_eval_mono pg (by omega)
    have hmul_mono : (x 0).length * ph.eval ((x 0).length + ∑ i : Fin m, (x i.succ).length) ≤
        (∑ i : Fin (m + 1), (x i).length) * ph.eval (∑ i : Fin (m + 1), (x i).length) := by
      rw [← hsum_x]
      exact Nat.mul_le_mul_right _ (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    omega

/-! ### Polynomial-Time Computability of Word Primitives and `ST_P` -/

private theorem computableInPolyTime_predW :
    ComputableInPolyTime predW encBits encBits := by
  have heq : predW = fun w : List Bool => w.take (w.length - 1) := by
    funext w
    exact List.dropLast_eq_take
  rw [heq]
  have hlen : ComputableInPolyTime (fun w : List Bool => w.length - 1) encBits encUnary :=
    ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.encoding_length encBits).prod (.const 1))
  exact ComputableInPolyTime.bitsTakeWithInput .id' hlen

private theorem computableInPolyTime_isEmptyBits :
    ComputableInPolyTime (List.isEmpty (α := Bool)) encBits encBool := by
  have h1 : (List.isEmpty (α := Bool)) = fun w : List Bool => decide (w.length = 0) := by
    funext w; cases w <;> simp
  rw [h1]
  exact (ComputableInPolyTime.encoding_length encBits).decide_eq'
    (ComputableInPolyTime.const 0)

private theorem computableInPolyTime_lastBit :
    ComputableInPolyTime lastBit encBits encBool := by
  have heq : lastBit = fun w : List Bool => if w.isEmpty then false else w.reverse.headD false := by
    funext w
    cases w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w' b => simp
  rw [heq]
  have hrev : ComputableInPolyTime (fun w : List Bool => w.reverse) encBits encBits :=
    ComputableInPolyTime.bitsReverseWithInput .id'
  have hhead : ComputableInPolyTime (fun w : List Bool => w.reverse.headD false) encBits encBool :=
    (ComputableInPolyTime.headD (encL := encBits) false).comp hrev
  exact ComputableInPolyTime.ite computableInPolyTime_isEmptyBits (.const false) hhead

private theorem computableInPolyTime_condW :
    ComputableInPolyTime (fun y : Fin 4 → Word => condW (y 0) (y 1) (y 2) (y 3))
      (encPi encBits) encBits := by
  have heq : (fun y : Fin 4 → Word => condW (y 0) (y 1) (y 2) (y 3)) =
      fun y => if (y 0).isEmpty then y 1 else if lastBit (y 0) then y 3 else y 2 := by
    funext y
    cases hy : y 0 using List.reverseRecOn with
    | nil => simp
    | append_singleton w' b =>
      rw [condW_append_singleton, lastBit_append_singleton]
      simp
  rw [heq]
  have hy0 : ComputableInPolyTime (fun y : Fin 4 → Word => y 0) (encPi encBits) encBits :=
    ComputableInPolyTime.pi_apply encBits 0
  have hy1 : ComputableInPolyTime (fun y : Fin 4 → Word => y 1) (encPi encBits) encBits :=
    ComputableInPolyTime.pi_apply encBits 1
  have hy2 : ComputableInPolyTime (fun y : Fin 4 → Word => y 2) (encPi encBits) encBits :=
    ComputableInPolyTime.pi_apply encBits 2
  have hy3 : ComputableInPolyTime (fun y : Fin 4 → Word => y 3) (encPi encBits) encBits :=
    ComputableInPolyTime.pi_apply encBits 3
  exact ComputableInPolyTime.ite (computableInPolyTime_isEmptyBits.comp hy0) hy1
    (ComputableInPolyTime.ite (computableInPolyTime_lastBit.comp hy0) hy3 hy2)

private theorem sum_length_le_encPi {m : ℕ} (x : Fin m → Word) :
    (∑ i : Fin m, (x i).length) ≤ m * (encPi encBits x).length := by
  calc (∑ i : Fin m, (x i).length)
      ≤ ∑ _i : Fin m, (encPi encBits x).length :=
        Finset.sum_le_sum fun i _ => by simpa [encBits_apply] using length_le_encPi encBits x i
    _ = m * (encPi encBits x).length := by simp

private theorem sup_length_le_encPi {n : ℕ} (y : Fin n → Word) :
    Finset.univ.sup (fun j : Fin n => (y j).length) ≤ (encPi encBits y).length := by
  refine Finset.sup_le fun j _ => ?_
  simpa [encBits_apply] using length_le_encPi encBits y j

/-- **Soundness of `ST_P`**: every function in `ST_P(m; n)` is computable in polynomial time. -/
theorem MemSTP.computableInPolyTime {m n : ℕ} {f : SortedFun m n} (hf : MemSTP f) :
    ComputableInPolyTime (fun p : (Fin m → Word) × (Fin n → Word) => f p.1 p.2)
      (encPair (encPi encBits) (encPi encBits)) encBits := by
  induction hf with
  | of_initial h =>
    cases h with
    | eps => exact .const eps
    | s0 =>
      have hy0 : ComputableInPolyTime (fun p : (Fin 0 → Word) × (Fin 1 → Word) => p.2 0)
          (encPair (encPi encBits) (encPi encBits)) encBits :=
        (ComputableInPolyTime.pi_apply encBits 0).comp (.snd _ _)
      exact ComputableInPolyTime.bitsAppend hy0 (.const [false])
    | s1 =>
      have hy0 : ComputableInPolyTime (fun p : (Fin 0 → Word) × (Fin 1 → Word) => p.2 0)
          (encPair (encPi encBits) (encPi encBits)) encBits :=
        (ComputableInPolyTime.pi_apply encBits 0).comp (.snd _ _)
      exact ComputableInPolyTime.bitsAppend hy0 (.const [true])
    | pred =>
      have hy0 : ComputableInPolyTime (fun p : (Fin 0 → Word) × (Fin 1 → Word) => p.2 0)
          (encPair (encPi encBits) (encPi encBits)) encBits :=
        (ComputableInPolyTime.pi_apply encBits 0).comp (.snd _ _)
      exact computableInPolyTime_predW.comp hy0
    | cond =>
      exact computableInPolyTime_condW.comp (.snd _ _)
    | projNormal i =>
      exact (ComputableInPolyTime.pi_apply encBits i).comp (.fst _ _)
    | projSafe j =>
      exact (ComputableInPolyTime.pi_apply encBits j).comp (.snd _ _)
  | @comp m n k l h r s _ _ _ ihh ihr ihs =>
    have hr' : ComputableInPolyTime
        (fun p : (Fin m → Word) × (Fin n → Word) => fun i : Fin k => r i p.1 ![])
        (encPair (encPi encBits) (encPi encBits)) (encPi encBits) := by
      refine ComputableInPolyTime.pi fun i => ?_
      exact (ihr i).comp ((ComputableInPolyTime.fst _ _).prod (.const ![]))
    have hs' : ComputableInPolyTime
        (fun p : (Fin m → Word) × (Fin n → Word) => fun j : Fin l => s j p.1 p.2)
        (encPair (encPi encBits) (encPi encBits)) (encPi encBits) :=
      ComputableInPolyTime.pi ihs
    exact ihh.comp (hr'.prod hs')
  | @srec m n g h hg hh ihg ihh =>
    -- Express `sortedRec g h x y` via `List.foldl` over `x 0` using `foldlWith`.
    obtain ⟨pRec, hpRec⟩ := (MemSTP.srec hg hh).polymax
    let parFn : (Fin (m + 1) → Word) × (Fin n → Word) → (Fin m → Word) × (Fin n → Word) :=
      fun p => (fun i => p.1 i.succ, p.2)
    let listFn : (Fin (m + 1) → Word) × (Fin n → Word) → List Bool :=
      fun p => p.1 0
    let initFn : (Fin (m + 1) → Word) × (Fin n → Word) → Word × Word :=
      fun p => ([], g (Fin.cons [] (fun i => p.1 i.succ)) p.2)
    let stepFn : ((Fin m → Word) × (Fin n → Word)) → (Word × Word) → Bool → (Word × Word) :=
      fun par st b =>
        (st.1 ++ [b], h (Fin.cons (st.1 ++ [b]) par.1) (Fin.snoc par.2 st.2))
    have hpar : ComputableInPolyTime parFn
        (encPair (encPi encBits) (encPi encBits))
        (encPair (encPi encBits) (encPi encBits)) := by
      refine (ComputableInPolyTime.pi fun i => ?_).prod (.snd _ _)
      exact (ComputableInPolyTime.pi_apply encBits i.succ).comp (.fst _ _)
    have hlist : ComputableInPolyTime listFn
        (encPair (encPi encBits) (encPi encBits)) encBits :=
      (ComputableInPolyTime.pi_apply encBits 0).comp (.fst _ _)
    have hinit : ComputableInPolyTime initFn
        (encPair (encPi encBits) (encPi encBits)) (encPair encBits encBits) := by
      have harg : ComputableInPolyTime
          (fun p : (Fin (m + 1) → Word) × (Fin n → Word) =>
            ((Fin.cons ([] : Word) (fun i : Fin m => p.1 i.succ) : Fin (m + 1) → Word), p.2))
          (encPair (encPi encBits) (encPi encBits))
          (encPair (encPi encBits) (encPi encBits)) := by
        refine (ComputableInPolyTime.pi fun i => ?_).prod (.snd _ _)
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using ComputableInPolyTime.const ([] : Word)
        · simpa only [Fin.cons_succ, Function.comp_def] using
            (ComputableInPolyTime.pi_apply encBits j.succ).comp
              (ComputableInPolyTime.fst (encPi encBits) (encPi encBits))
      exact (ComputableInPolyTime.const []).prod (ihg.comp harg)
    have hstep : ComputableInPolyTime
        (fun q : (((Fin m → Word) × (Fin n → Word)) × (Word × Word)) × Bool =>
          stepFn q.1.1 q.1.2 q.2)
        (encPair (encPair (encPair (encPi encBits) (encPi encBits)) (encPair encBits encBits))
          encBool)
        (encPair encBits encBits) := by
      have hparQ : ComputableInPolyTime
          (fun q : (((Fin m → Word) × (Fin n → Word)) × (Word × Word)) × Bool => q.1.1)
          (encPair (encPair (encPair (encPi encBits) (encPi encBits)) (encPair encBits encBits))
            encBool)
          (encPair (encPi encBits) (encPi encBits)) :=
        (ComputableInPolyTime.fst _ _).comp (.fst _ _)
      have hstQ : ComputableInPolyTime
          (fun q : (((Fin m → Word) × (Fin n → Word)) × (Word × Word)) × Bool => q.1.2)
          (encPair (encPair (encPair (encPi encBits) (encPi encBits)) (encPair encBits encBits))
            encBool)
          (encPair encBits encBits) :=
        (ComputableInPolyTime.snd _ _).comp (.fst _ _)
      have hbQ : ComputableInPolyTime
          (fun q : (((Fin m → Word) × (Fin n → Word)) × (Word × Word)) × Bool => q.2)
          (encPair (encPair (encPair (encPi encBits) (encPi encBits)) (encPair encBits encBits))
            encBool)
          encBool :=
        .snd _ _
      have hpref' : ComputableInPolyTime
          (fun q : (((Fin m → Word) × (Fin n → Word)) × (Word × Word)) × Bool =>
            q.1.2.1 ++ [q.2])
          (encPair (encPair (encPair (encPi encBits) (encPi encBits)) (encPair encBits encBits))
            encBool)
          encBits :=
        ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.fst _ _).comp hstQ)
          (hbQ.of_enc_eq fun _ => rfl)
      have hxsQ : ComputableInPolyTime
          (fun q : (((Fin m → Word) × (Fin n → Word)) × (Word × Word)) × Bool => q.1.1.1)
          _ (encPi encBits) := (ComputableInPolyTime.fst _ _).comp hparQ
      have hysQ : ComputableInPolyTime
          (fun q : (((Fin m → Word) × (Fin n → Word)) × (Word × Word)) × Bool => q.1.1.2)
          _ (encPi encBits) := (ComputableInPolyTime.snd _ _).comp hparQ
      have haccQ : ComputableInPolyTime
          (fun q : (((Fin m → Word) × (Fin n → Word)) × (Word × Word)) × Bool => q.1.2.2)
          _ encBits := (ComputableInPolyTime.snd _ _).comp hstQ
      let encQ :=
        encPair (encPair (encPair (encPi (Index := Fin m) encBits) (encPi (Index := Fin n) encBits))
          (encPair encBits encBits)) encBool
      have hcons : ComputableInPolyTime
          (fun q : (((Fin m → Word) × (Fin n → Word)) × (Word × Word)) × Bool =>
            (Fin.cons (q.1.2.1 ++ [q.2]) q.1.1.1 : Fin (m + 1) → Word))
          encQ (encPi encBits) := by
        refine ComputableInPolyTime.pi fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using hpref'
        · simpa only [Fin.cons_succ, Function.comp_def] using
            (ComputableInPolyTime.pi_apply encBits j).comp hxsQ
      have hsnoc : ComputableInPolyTime
          (fun q : (((Fin m → Word) × (Fin n → Word)) × (Word × Word)) × Bool =>
            (Fin.snoc q.1.1.2 q.1.2.2 : Fin (n + 1) → Word))
          encQ (encPi encBits) := by
        refine ComputableInPolyTime.pi fun j => ?_
        refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · simpa only [Fin.snoc_last] using haccQ
        · simpa only [Fin.snoc_castSucc, Function.comp_def] using
            (ComputableInPolyTime.pi_apply encBits j₀).comp hysQ
      exact hpref'.prod (ihh.comp (hcons.prod hsnoc))
    -- Prefix fold invariant
    have hfold_eq : ∀ (p : (Fin (m + 1) → Word) × (Fin n → Word)) (w : Word),
        w.foldl (stepFn (parFn p)) (initFn p) =
          (w, sortedRec g h (Fin.cons w (fun i => p.1 i.succ)) p.2) := by
      intro p w
      induction w using List.reverseRecOn with
      | nil => simp [initFn]
      | append_singleton w' b ih =>
        rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, sortedRec_append_singleton]
    -- Polynomial size bound for all reachable prefixes
    let B : (Fin (m + 1) → Word) × (Fin n → Word) → ℕ := fun p =>
      2 * (encPair (encPi encBits) (encPi encBits) p).length + 1 +
        (pRec.eval ((m + 1) * (encPair (encPi encBits) (encPi encBits) p).length) +
          (encPair (encPi encBits) (encPi encBits) p).length)
    have hpolyB : PolyBounded (fun p => (encPair (encPi encBits) (encPi encBits) p).length) B := by
      let q : ℕ → ℕ := fun L => 2 * L + 1 + (pRec.eval ((m + 1) * L) + L)
      have hq : PolynomiallyBounded q := by
        dsimp only [q]
        have hpq : PolynomiallyBounded (fun L => pRec.eval ((m + 1) * L)) := by
          obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp
            (show PolynomiallyBounded (fun L => pRec.eval L) by
              have hdeg : ∀ k : ℕ, pRec.eval k ≤
                  (∑ i ∈ Finset.range (pRec.natDegree + 1), pRec.coeff i) *
                    (k + 1) ^ pRec.natDegree := by
                intro k
                rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
                refine Finset.sum_le_sum fun i hi => ?_
                have hlt : i ≤ pRec.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                exact Nat.mul_le_mul_left _
                  ((Nat.pow_le_pow_left (Nat.le_succ k) i).trans
                    (Nat.pow_le_pow_right (Nat.succ_pos k) hlt))
              exact polynomiallyBounded_iff_le.mpr ⟨_, _, hdeg⟩)
          refine polynomiallyBounded_iff_le.mpr ⟨c * (m + 1) ^ d, d, fun L => ?_⟩
          have h1 := hcd ((m + 1) * L)
          have h2 : (m + 1) * L + 1 ≤ (m + 1) * (L + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          calc pRec.eval ((m + 1) * L)
              ≤ c * ((m + 1) * L + 1) ^ d := h1
            _ ≤ c * ((m + 1) * (L + 1)) ^ d :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 d)
            _ = c * (m + 1) ^ d * (L + 1) ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]
        fun_prop
      exact PolyBounded.of_polynomiallyBounded _ hq
    have hfold := ComputableInPolyTime.foldlWith (encA := encBool) (encL := encBits)
      (encB := encPair encBits encBits) hpar hlist hinit hstep hpolyB (fun p i _ => by
        rw [hfold_eq p ((p.1 0).take i), length_encPair, encBits_apply, encBits_apply]
        have htake_le : ((p.1 0).take i).length ≤ (p.1 0).length := by simp
        have hlen_in1 : (encPi encBits p.1).length ≤
            (encPair (encPi encBits) (encPi encBits) p).length :=
          length_le_encPair_left _ _ p
        have hlen_in2 : (encPi encBits p.2).length ≤
            (encPair (encPi encBits) (encPi encBits) p).length :=
          length_le_encPair_right _ _ p
        have hp0_le : (p.1 0).length ≤ (encPi encBits p.1).length := by
          simpa [encBits_apply] using length_le_encPi encBits p.1 0
        have hrec_len := hpRec (Fin.cons ((p.1 0).take i) (fun j => p.1 j.succ)) p.2
        have hsum_le : (∑ j : Fin (m + 1),
            ((Fin.cons ((p.1 0).take i) (fun r => p.1 r.succ) : Fin (m + 1) → Word) j).length) ≤
            (m + 1) * (encPair (encPi encBits) (encPi encBits) p).length := by
          have h1 : (∑ j : Fin (m + 1),
              ((Fin.cons ((p.1 0).take i) (fun r => p.1 r.succ) : Fin (m + 1) → Word) j).length) ≤
              ∑ j : Fin (m + 1), (p.1 j).length := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
          exact h1.trans ((sum_length_le_encPi p.1).trans (Nat.mul_le_mul_left _ hlen_in1))
        have hsup_le : Finset.univ.sup (fun j : Fin n => (p.2 j).length) ≤
            (encPair (encPi encBits) (encPi encBits) p).length :=
          (sup_length_le_encPi p.2).trans hlen_in2
        have hpeval : pRec.eval (∑ j : Fin (m + 1),
            ((Fin.cons ((p.1 0).take i) (fun r => p.1 r.succ) : Fin (m + 1) → Word) j).length) ≤
            pRec.eval ((m + 1) * (encPair (encPi encBits) (encPi encBits) p).length) :=
          polynomial_eval_mono pRec hsum_le
        dsimp only [B]
        omega)
    have hres := (ComputableInPolyTime.snd encBits encBits).comp hfold
    have heq : (fun p : (Fin (m + 1) → Word) × (Fin n → Word) =>
        ((p.1 0).foldl (stepFn (parFn p)) (initFn p)).2) =
        fun p => sortedRec g h p.1 p.2 := by
      funext p
      rw [hfold_eq p (p.1 0)]
      have hx : (Fin.cons (p.1 0) (fun i : Fin m => p.1 i.succ) : Fin (m + 1) → Word) = p.1 := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hx]
    exact heq ▸ hres

/-- Normal-input soundness of `ST_P`: every `f ∈ ST_P(m; 0)` is computable in polynomial time. -/
theorem MemSTP.computableInPolyTime_normal {m : ℕ} {f : SortedFun m 0} (hf : MemSTP f) :
    ComputableInPolyTime (fun x : Fin m → Word => f x ![]) (encPi encBits) encBits :=
  hf.computableInPolyTime.comp (.prod .id' (.const ![]))

/-! ### Polynomial-Time Computability of `⊞` (`boxplus`) -/

private theorem computableInPolyTime_wordToNat :
    ComputableInPolyTime wordToNat encBits encNat := by
  have heq : wordToNat = fun w : Word =>
      if w.headD false then
        w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0
      else 0 := by
    funext w
    cases w with
    | nil => rfl
    | cons b rest =>
      cases b <;> simp [wordToNat_cons_true]
  rw [heq]
  have hhead : ComputableInPolyTime (fun w : Word => w.headD false) encBits encBool :=
    ComputableInPolyTime.headD (encL := encBits) false
  have hstep : ComputableInPolyTime
      (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0)
      (encPair encNat encBool) encNat := by
    have h2a : ComputableInPolyTime (fun p : ℕ × Bool => 2 * p.1)
        (encPair encNat encBool) encNat :=
      ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod (.fst _ _))
    have hb : ComputableInPolyTime (fun p : ℕ × Bool => if p.2 then (1 : ℕ) else 0)
        (encPair encNat encBool) encNat :=
      ComputableInPolyTime.ite (.snd _ _) (.const 1) (.const 0)
    exact ComputableInPolyTime.binary_add' h2a hb
  have hfold : ComputableInPolyTime
      (fun w : Word => w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0)
      encBits encNat := by
    refine ComputableInPolyTime.foldl_of_bounded_growth (encA := encBool) (encL := encBits)
      (growth := 2) .id' (.const 0) hstep (fun acc b => ?_)
    have hlen : ∀ n : ℕ, (encNat n).length = (Nat.bits n).length := fun n => by
      simp [encNat_apply]
    rw [hlen, hlen]
    cases acc with
    | zero =>
      cases b <;> decide
    | succ k =>
      have hbit : 2 * (k + 1) + (if b then 1 else 0) = Nat.bit b (k + 1) := by
        cases b <;> simp [Nat.bit]
      rw [hbit, Nat.bits_append_bit (k + 1) b (by omega), List.length_cons]
      omega
  exact ComputableInPolyTime.ite hhead hfold (.const 0)

private theorem computableInPolyTime_natToWord :
    ComputableInPolyTime natToWord encNat encBits := by
  have heq : natToWord = fun n : ℕ => if decide (0 < n) then (Nat.bits n).reverse else [false] := by
    funext n
    cases n <;> simp [natToWord_succ]
  rw [heq]
  exact ComputableInPolyTime.ite ComputableInPolyTime.binary_pos
    (ComputableInPolyTime.bitsReverseWithInput ComputableInPolyTime.natBits)
    (.const [false])

private theorem computableInPolyTime_readW :
    ComputableInPolyTime readW encBits encBits :=
  ComputableInPolyTime.ite computableInPolyTime_lastBit (.const [true, false]) (.const [false])

private theorem computableInPolyTime_addW :
    ComputableInPolyTime (fun p : Word × Word => addW p.1 p.2) (encPair encBits encBits) encBits :=
  computableInPolyTime_natToWord.comp
    (ComputableInPolyTime.binary_add'
      (computableInPolyTime_wordToNat.comp (.fst _ _))
      (computableInPolyTime_wordToNat.comp (.snd _ _)))

private theorem computableInPolyTime_xorPlusW :
    ComputableInPolyTime (fun p : Word × Word => xorPlusW p.1 p.2)
      (encPair encBits encBits) encBits :=
  computableInPolyTime_addW.comp
    ((computableInPolyTime_readW.comp (.fst _ _)).prod
      (computableInPolyTime_readW.comp (.snd _ _)))

private theorem computableInPolyTime_twoPowW :
    ComputableInPolyTime twoPowW encBits encBits := by
  have heq : twoPowW = fun z : Word => [true] ++ List.replicate z.length false := by
    funext z; rfl
  rw [heq]
  exact ComputableInPolyTime.bitsAppend (.const [true])
    ((ComputableInPolyTime.bitsReplicate false).comp
      (ComputableInPolyTime.encoding_length encBits))

private theorem lexGt_eq_foldl (w v : Word) (hlen : w.length = v.length) :
    lexGt w v =
      ((w.zip v).foldl (fun st p =>
        if st.1 then st else if p.1 == p.2 then (false, false) else (true, p.1 && !p.2))
        (false, false)).2 := by
  have hdec : ∀ (l : List (Bool × Bool)) (r : Bool),
      l.foldl (fun st p =>
        if st.1 then st else if p.1 == p.2 then (false, false) else (true, p.1 && !p.2))
        (true, r) = (true, r) := by
    intro l r
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases v with
    | nil => simp at hlen
    | cons c cs =>
      simp only [lexGt_cons_cons, List.zip_cons_cons, List.foldl_cons, Bool.false_eq_true,
        ↓reduceIte]
      by_cases hbc : (b == c) = true
      · simp only [hbc, ↓reduceIte]
        exact ih cs (by simpa using hlen)
      · simp only [hbc, Bool.false_eq_true, ↓reduceIte]
        rw [hdec]

private theorem computableInPolyTime_shortlexGt :
    ComputableInPolyTime (fun p : Word × Word => shortlexGt p.1 p.2)
      (encPair encBits encBits) encBool := by
  let lexFold : Word × Word → Bool := fun p =>
    ((p.1.zip p.2).foldl (fun st q =>
      if st.1 then st else if q.1 == q.2 then (false, false) else (true, q.1 && !q.2))
      (false, false)).2
  have heq : (fun p : Word × Word => shortlexGt p.1 p.2) = fun p =>
      decide (p.2.length < p.1.length) || (decide (p.1.length = p.2.length) && lexFold p) := by
    funext p
    rw [shortlexGt_eq_or]
    by_cases h : p.1.length = p.2.length
    · simp [h, lexFold, lexGt_eq_foldl p.1 p.2 h]
    · simp [h]
  rw [heq]
  have hwLen : ComputableInPolyTime (fun p : Word × Word => p.1.length)
      (encPair encBits encBits) encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp (.fst _ _)
  have hvLen : ComputableInPolyTime (fun p : Word × Word => p.2.length)
      (encPair encBits encBits) encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp (.snd _ _)
  have hlt : ComputableInPolyTime (fun p : Word × Word => decide (p.2.length < p.1.length))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.unary_lt.comp (hvLen.prod hwLen)
  have hlenEq : ComputableInPolyTime (fun p : Word × Word => decide (p.1.length = p.2.length))
      (encPair encBits encBits) encBool :=
    hwLen.decide_eq' hvLen
  have hzip : ComputableInPolyTime (fun p : Word × Word => p.1.zip p.2)
      (encPair encBits encBits) (encList (encPair encBool encBool)) :=
    (ComputableInPolyTime.zip encBool encBool).comp
      ((ComputableInPolyTime.bitsToList.comp (.fst _ _)).prod
        (ComputableInPolyTime.bitsToList.comp (.snd _ _)))
  have hstep : ComputableInPolyTime
      (fun r : (Bool × Bool) × (Bool × Bool) =>
        if r.1.1 then r.1 else if r.2.1 == r.2.2 then (false, false) else (true, r.2.1 && !r.2.2))
      (encPair (encPair encBool encBool) (encPair encBool encBool))
      (encPair encBool encBool) :=
    ComputableInPolyTime.of_finite _
  have hlex : ComputableInPolyTime lexFold (encPair encBits encBits) encBool := by
    refine (ComputableInPolyTime.snd encBool encBool).comp ?_
    exact ComputableInPolyTime.foldl_of_bounded_growth
      (encA := encPair encBool encBool) (encL := encList (encPair encBool encBool))
      (growth := 0) hzip (.const (false, false)) hstep (fun st _ => by
        cases st.1 <;> cases st.2 <;> simp [encBool_apply])
  exact ComputableInPolyTime.bool_or' hlt
    (ComputableInPolyTime.bool_and.comp (hlenEq.prod hlex))

private theorem computableInPolyTime_threshW :
    ComputableInPolyTime (fun p : Word × Word => threshW p.1 p.2)
      (encPair encBits encBits) encBits :=
  ComputableInPolyTime.ite
    (computableInPolyTime_shortlexGt.comp
      ((ComputableInPolyTime.snd _ _).prod (computableInPolyTime_twoPowW.comp (.fst _ _))))
    (.const [true]) (.const [false])

/-- The fixed tree-recursion step function `⊞` (`boxplus`) is computable in polynomial time
(Section 3.1). -/
theorem computableInPolyTime_boxplus :
    ComputableInPolyTime (fun x : Fin 4 → Word => boxplus (x 0) (x 1) (x 2) (x 3))
      (encPi encBits) encBits := by
  have heq : (fun x : Fin 4 → Word => boxplus (x 0) (x 1) (x 2) (x 3)) = fun x =>
      if decide ((x 1).length = 0) then [false]
      else if decide ((x 1).length = 1) then
        if (x 0).isEmpty then threshW (x 1) (xorPlusW (x 2) (x 3)) else xorPlusW (x 2) (x 3)
      else
        if (x 0).isEmpty then threshW (x 1) (addW (x 2) (x 3)) else addW (x 2) (x 3) := by
    funext x
    cases h1 : x 1 with
    | nil => simp [boxplus_length_zero]
    | cons a rest =>
      cases rest with
      | nil => simp [boxplus_length_one]
      | cons b zs => simp [boxplus_length_ge_two]
  rw [heq]
  have hx0 : ComputableInPolyTime (fun x : Fin 4 → Word => x 0) (encPi encBits) encBits :=
    ComputableInPolyTime.pi_apply encBits 0
  have hx1 : ComputableInPolyTime (fun x : Fin 4 → Word => x 1) (encPi encBits) encBits :=
    ComputableInPolyTime.pi_apply encBits 1
  have hx2 : ComputableInPolyTime (fun x : Fin 4 → Word => x 2) (encPi encBits) encBits :=
    ComputableInPolyTime.pi_apply encBits 2
  have hx3 : ComputableInPolyTime (fun x : Fin 4 → Word => x 3) (encPi encBits) encBits :=
    ComputableInPolyTime.pi_apply encBits 3
  have hlen1 : ComputableInPolyTime (fun x : Fin 4 → Word => (x 1).length)
      (encPi encBits) encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp hx1
  have hlen0 : ComputableInPolyTime (fun x : Fin 4 → Word => decide ((x 1).length = 0))
      (encPi encBits) encBool :=
    hlen1.decide_eq' (ComputableInPolyTime.const 0)
  have hlenEq1 : ComputableInPolyTime (fun x : Fin 4 → Word => decide ((x 1).length = 1))
      (encPi encBits) encBool :=
    hlen1.decide_eq' (ComputableInPolyTime.const 1)
  have hpEmpty : ComputableInPolyTime (fun x : Fin 4 → Word => (x 0).isEmpty)
      (encPi encBits) encBool :=
    computableInPolyTime_isEmptyBits.comp hx0
  have hxor : ComputableInPolyTime (fun x : Fin 4 → Word => xorPlusW (x 2) (x 3))
      (encPi encBits) encBits :=
    computableInPolyTime_xorPlusW.comp (hx2.prod hx3)
  have hadd : ComputableInPolyTime (fun x : Fin 4 → Word => addW (x 2) (x 3))
      (encPi encBits) encBits :=
    computableInPolyTime_addW.comp (hx2.prod hx3)
  have htx : ComputableInPolyTime (fun x : Fin 4 → Word => threshW (x 1) (xorPlusW (x 2) (x 3)))
      (encPi encBits) encBits :=
    computableInPolyTime_threshW.comp (hx1.prod hxor)
  have hta : ComputableInPolyTime (fun x : Fin 4 → Word => threshW (x 1) (addW (x 2) (x 3)))
      (encPi encBits) encBits :=
    computableInPolyTime_threshW.comp (hx1.prod hadd)
  exact ComputableInPolyTime.ite hlen0 (.const [false])
    (ComputableInPolyTime.ite hlenEq1
      (ComputableInPolyTime.ite hpEmpty htx hxor)
      (ComputableInPolyTime.ite hpEmpty hta hadd))

end Papers.lipics_mfcs_2021_35
