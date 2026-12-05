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
public import Papers.lipics_mfcs_2021_35.STPCombinators
public import Papers.lipics_mfcs_2021_35.STPSoundness
public import Papers.lipics_mfcs_2021_35.BellantoniCook
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Oitavem Characterization of `FPSPACE` (`ST_FPSPACE = FPSPACE`)

This module proves the `FPSPACE` half of **Proposition 3(1)** (Oitavem 2001): the safe tree
recursion algebra `ST_FPSPACE` characterizes the polynomial-space computable functions
(`Turing.MultiTapeTM.ComputableInPolySpace`).

## Main results

* `MemSTFPSPACE.polymax`: polymax length bound for every `f ∈ ST_FPSPACE(m; n)`.
* `MemSTFPSPACE.computableInPolySpace`: soundness (`ST_FPSPACE ⊆ FPSPACE`) via an explicit
  polynomial-space DFS stack simulation of `STR` using `ComputableInPolySpace.iterate`.
* `PSPACE_subset_STFPSPACE`: every `PSPACE` predicate is decided in `ST_FPSPACE`, proved via
  `Cslib.Complexity.exists_isGameVerifier_of_mem_PSPACE` (`AP = PSPACE`) and one `STR` tree.
* `FPSPACE_subset_STFPSPACE`: completeness (`FPSPACE ⊆ ST_FPSPACE`) by assembling output bits
  via `SR` from two `PSPACE` predicates.
* `STFPSPACE_eq_FPSPACE`: **Proposition 3(1) (FPSPACE part)**, `ST_FPSPACE(m; 0) = FPSPACE`.
-/

public section

namespace Papers.lipics_mfcs_2021_35

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Polymax Length Bound for `ST_FPSPACE` -/

private theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private theorem eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) (a : ℕ) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem poly_eval_polynomiallyBounded (p : Polynomial ℕ) :
    Cslib.PolynomiallyBounded (fun N => p.eval N) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.add hq
  | monomial d c =>
    simpa only [Polynomial.eval_monomial] using
      (Cslib.PolynomiallyBounded.const c).mul (Cslib.PolynomiallyBounded.id.pow d)

/-- Polymax length bound for `ST_FPSPACE`: every `f ∈ ST_FPSPACE(m; n)` has a polynomial
`p : Polynomial ℕ` such that `|f(x̄; ȳ)| ≤ p(∑ |x_i|) + max_j |y_j|`. -/
theorem MemSTFPSPACE.polymax {m n : ℕ} {f : SortedFun m n} (hf : MemSTFPSPACE f) :
    ∃ p : Polynomial ℕ, ∀ (x : Fin m → Word) (y : Fin n → Word),
      (f x y).length ≤ p.eval (∑ i : Fin m, (x i).length) +
        Finset.univ.sup (fun j : Fin n => (y j).length) := by
  induction hf with
  | of_initial h =>
    exact MemSTP.polymax (.of_initial h)
  | @comp m n k l h r s _ _ _ ihh ihr ihs =>
    obtain ⟨ph, hph⟩ := ihh
    choose pr hpr using ihr
    choose ps hps using ihs
    let sumR : Polynomial ℕ := ∑ i : Fin k, pr i
    let sumS : Polynomial ℕ := ∑ j : Fin l, ps j
    refine ⟨ph.comp sumR + sumS, fun x y => ?_⟩
    have hmain := hph (fun i => r i x ![]) (fun j => s j x y)
    have hsum_r : (∑ i : Fin k, (r i x ![]).length) ≤ sumR.eval (∑ t : Fin m, (x t).length) := by
      rw [eval_finset_sum]
      exact Finset.sum_le_sum fun i _ => by simpa using hpr i x ![]
    have hph_le : ph.eval (∑ i : Fin k, (r i x ![]).length) ≤
        (ph.comp sumR).eval (∑ t : Fin m, (x t).length) := by
      rw [Polynomial.eval_comp]
      exact poly_eval_mono ph hsum_r
    have hsup_s : Finset.univ.sup (fun j : Fin l => (s j x y).length) ≤
        sumS.eval (∑ t : Fin m, (x t).length) +
          Finset.univ.sup (fun t : Fin n => (y t).length) := by
      refine Finset.sup_le fun j _ => ?_
      have hj := hps j x y
      have hpsj : (ps j).eval (∑ t : Fin m, (x t).length) ≤
          sumS.eval (∑ t : Fin m, (x t).length) := by
        rw [eval_finset_sum]
        exact Finset.single_le_sum (f := fun j' => (ps j').eval _)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    simp only [sortedComp_eval, Polynomial.eval_add]
    omega
  | @treeRec m n g h _ _ ihg ihh =>
    obtain ⟨pg, hpg⟩ := ihg
    obtain ⟨ph, hph⟩ := ihh
    refine ⟨pg + Polynomial.X * ph, fun x y => ?_⟩
    have htree : ∀ (z p : Word) (xs : Fin m → Word),
        (sortedTreeRec g h (Fin.cons p (Fin.cons z xs)) y).length ≤
          pg.eval (p.length + z.length + ∑ i : Fin m, (xs i).length) +
          z.length * ph.eval (p.length + z.length + ∑ i : Fin m, (xs i).length) +
          Finset.univ.sup (fun j : Fin n => (y j).length) := by
      intro z
      induction z using List.reverseRecOn with
      | nil =>
        intro p xs
        rw [sortedTreeRec_nil]
        have hg := hpg (Fin.cons p (Fin.cons [] xs)) y
        have hsum : (∑ i : Fin (m + 2),
            ((Fin.cons p (Fin.cons [] xs) : Fin (m + 2) → Word) i).length) =
            p.length + ([] : Word).length + ∑ i : Fin m, (xs i).length := by
          simp [Fin.sum_univ_succ]
        rw [hsum] at hg
        simp only [List.length_nil, Nat.zero_mul, add_zero] at hg ⊢
        exact hg
      | append_singleton z' b ih =>
        intro p xs
        rw [sortedTreeRec_append_singleton]
        set S := p.length + (z' ++ [b]).length + ∑ i : Fin m, (xs i).length
        have hSL : (p ++ [false]).length + z'.length + ∑ i : Fin m, (xs i).length = S := by
          simp only [S, List.length_append, List.length_singleton]; omega
        have hSR : (p ++ [true]).length + z'.length + ∑ i : Fin m, (xs i).length = S := by
          simp only [S, List.length_append, List.length_singleton]; omega
        have hL := ih (p ++ [false]) xs
        have hR := ih (p ++ [true]) xs
        rw [hSL] at hL
        rw [hSR] at hR
        set wL := sortedTreeRec g h (Fin.cons (p ++ [false]) (Fin.cons z' xs)) y
        set wR := sortedTreeRec g h (Fin.cons (p ++ [true]) (Fin.cons z' xs)) y
        have hh := hph (Fin.cons p (Fin.cons (z' ++ [b]) xs)) (Fin.snoc (Fin.snoc y wL) wR)
        have hsum : (∑ i : Fin (m + 2),
            ((Fin.cons p (Fin.cons (z' ++ [b]) xs) : Fin (m + 2) → Word) i).length) = S := by
          simp [S, Fin.sum_univ_succ, Nat.add_assoc]
        rw [hsum] at hh
        have hsup : Finset.univ.sup (fun j : Fin (n + 2) =>
            ((Fin.snoc (Fin.snoc y wL) wR : Fin (n + 2) → Word) j).length) ≤
            pg.eval S + z'.length * ph.eval S +
              Finset.univ.sup (fun j : Fin n => (y j).length) := by
          refine Finset.sup_le fun j _ => ?_
          refine Fin.lastCases ?_ (fun j1 => ?_) j
          · simp only [Fin.snoc_last]; exact hR
          · simp only [Fin.snoc_castSucc]
            refine Fin.lastCases ?_ (fun j0 => ?_) j1
            · simp only [Fin.snoc_last]; exact hL
            · simp only [Fin.snoc_castSucc]
              have hyj := Finset.le_sup (f := fun k => (y k).length) (Finset.mem_univ j0)
              omega
        have hlen : (z' ++ [b]).length = z'.length + 1 := by simp
        rw [hlen, Nat.add_mul, Nat.one_mul]
        omega
    have hx : x = Fin.cons (x 0) (Fin.cons (x 1) (fun i : Fin m => x i.succ.succ)) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.cases rfl (fun _ => rfl) j
    have hsum_x : (∑ i : Fin (m + 2), (x i).length) =
        (x 0).length + (x 1).length + ∑ i : Fin m, (x i.succ.succ).length := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h1 : (Fin.succ 0 : Fin (m + 2)) = 1 := rfl
      rw [h1]; omega
    have hbound := htree (x 1) (x 0) (fun i => x i.succ.succ)
    rw [← hx, ← hsum_x] at hbound
    have hmul_le : (x 1).length * ph.eval (∑ i : Fin (m + 2), (x i).length) ≤
        (∑ i : Fin (m + 2), (x i).length) * ph.eval (∑ i : Fin (m + 2), (x i).length) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    omega

/-! ### Polynomial-Space Soundness (`ST_FPSPACE ⊆ FPSPACE`) -/

private theorem computableInPolySpace_list_ofFn {α : Type} {encIn : α ↪ List Bool} :
    ∀ {k : ℕ} {f : Fin k → α → Word},
      (∀ i, ComputableInPolySpace (f i) encIn encBits) →
      ComputableInPolySpace (fun a => List.ofFn fun i => f i a) encIn (encList encBits)
  | 0, _, _ =>
    (ComputableInPolySpace.of_polyTime (.const [])).congr fun _ => by simp
  | k + 1, f, hf => by
    have ih := computableInPolySpace_list_ofFn (f := fun i : Fin k => f i.succ) (fun i => hf i.succ)
    have hcons := (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.cons encBits)).comp
      ((hf 0).prod ih)
    exact hcons.congr fun a => by rw [List.ofFn_succ]

private theorem computableInPolySpace_pi {α : Type} {encIn : α ↪ List Bool}
    {k : ℕ} {f : Fin k → α → Word} (hf : ∀ i, ComputableInPolySpace (f i) encIn encBits) :
    ComputableInPolySpace (fun a => fun i : Fin k => f i a) encIn (encPi encBits) := by
  let e := Fintype.equivFin (Fin k)
  have hlist :=
    computableInPolySpace_list_ofFn (f := fun j => f (e.symm j)) (fun j => hf (e.symm j))
  have hcast : ComputableInPolyTime (fun l : List Word => fun i : Fin k => l.getD (e i).val [])
      (encList encBits) (encPi encBits) := by
    refine ComputableInPolyTime.pi fun i => ?_
    exact (ComputableInPolyTime.listGetD (encA := encBits) ([] : Word)).comp
      (ComputableInPolyTime.id'.prod (.const (e i).val))
  exact (ComputableInPolySpace.of_polyTime hcast).comp hlist |>.congr fun a => by
    funext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, (e i).isLt, ↓reduceDIte, Fin.eta,
      Equiv.symm_apply_apply, Option.getD_some]

private theorem length_encBits_frame_le (w : Word) : (frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [frame]; omega

private theorem length_encList_option_le {M : ℕ} (st : List (Option Word))
    (hM : ∀ o ∈ st, ∀ w ∈ o, w.length ≤ M) :
    (encList (encOption encBits) st).length ≤ st.length * (2 * M + 3) := by
  induction st with
  | nil => simp [encList_nil]
  | cons o os ih =>
    simp only [encList_cons, List.length_append, List.length_cons, length_encBits_frame_le]
    have htail := ih (fun o' ho' => hM o' (List.mem_cons_of_mem _ ho'))
    have hhead : (encOption encBits o).length ≤ M + 1 := by
      cases o with
      | none => simp [encOption_none]
      | some w =>
        have hw := hM (some w) (List.mem_cons_self ..) w rfl
        simp [encOption_some, encBits_apply]
        omega
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- DFS stack state for evaluating `sortedTreeRec g h` in polynomial space. -/
private abbrev DFSState (m n : ℕ) :=
  ((Fin (m + 2) → Word) × (Fin n → Word)) × (Bool × (Word × (Word × List (Option Word))))

private noncomputable def encDFS (m n : ℕ) : DFSState m n ↪ List Bool :=
  encPair (encPair (encPi encBits) (encPi encBits))
    (encPair encBool (encPair encBits (encPair encBits (encList (encOption encBits)))))

private theorem length_encDFS {m n : ℕ} (s : DFSState m n) :
    (encDFS m n s).length =
      2 * (encPair (encPi encBits) (encPi encBits) s.1).length + 1 +
      (2 * (encBool s.2.1).length + 1 +
        (2 * s.2.2.1.length + 1 +
          (2 * s.2.2.2.1.length + 1 + (encList (encOption encBits) s.2.2.2.2).length))) := by
  unfold encDFS
  rw [length_encPair]
  congr 1
  simp only [length_encPair, encBits_apply]

/-- Exact number of DFS steps for a subtree of depth `d`: `T(0) = 1`, `T(d + 1) = 2 * T(d) + 3`. -/
private def dfsSteps (d : ℕ) : ℕ := 4 * 2 ^ d - 3

private theorem dfsSteps_zero : dfsSteps 0 = 1 := rfl

private theorem dfsSteps_succ (d : ℕ) : dfsSteps (d + 1) = 2 * dfsSteps d + 3 := by
  have hpos := Nat.two_pow_pos d
  simp only [dfsSteps, Nat.pow_succ]
  omega

private theorem dfsSteps_le (d : ℕ) : dfsSteps d ≤ 4 * 2 ^ d := Nat.sub_le _ _

/-- Single step of the explicit post-order DFS evaluator for `sortedTreeRec g h`. -/
private def dfsStep {m n : ℕ} (g : SortedFun (m + 2) n) (h : SortedFun (m + 2) (n + 2))
    (st : DFSState m n) : DFSState m n :=
  let x := st.1.1
  let y := st.1.2
  let mode := st.2.1
  let path := st.2.2.1
  let val := st.2.2.2.1
  let stack := st.2.2.2.2
  let xs : Fin m → Word := fun i => x i.succ.succ
  if !mode then
    if path.length < (x 1).length then
      (st.1, (false, (path ++ [false], ([], none :: stack))))
    else
      let v := g (Fin.cons (x 0 ++ path) (Fin.cons [] xs)) y
      (st.1, (true, (path, (v, stack))))
  else if stack.isEmpty then
    st
  else
    let top := stack.headD none
    let rest := stack.tail
    let u := path.take (path.length - 1)
    if !top.isSome then
      (st.1, (false, (u ++ [true], ([], some val :: rest))))
    else
      let wL := top.getD []
      let zP := (x 1).take ((x 1).length - u.length)
      let v := h (Fin.cons (x 0 ++ u) (Fin.cons zP xs)) (Fin.snoc (Fin.snoc y wL) val)
      (st.1, (true, (u, (v, rest))))

private theorem computableInPolySpace_dfsStep {m n : ℕ}
    {g : SortedFun (m + 2) n} {h : SortedFun (m + 2) (n + 2)}
    (ihg : ComputableInPolySpace (fun p : (Fin (m + 2) → Word) × (Fin n → Word) => g p.1 p.2)
      (encPair (encPi encBits) (encPi encBits)) encBits)
    (ihh : ComputableInPolySpace (fun p : (Fin (m + 2) → Word) × (Fin (n + 2) → Word) => h p.1 p.2)
      (encPair (encPi encBits) (encPi encBits)) encBits) :
    ComputableInPolySpace (dfsStep g h) (encDFS m n) (encDFS m n) := by
  let encS := encDFS m n
  have hXY : ComputableInPolyTime (fun st : DFSState m n => st.1) encS
      (encPair (encPi encBits) (encPi encBits)) := .fst _ _
  have hX : ComputableInPolyTime (fun st : DFSState m n => st.1.1) encS (encPi encBits) :=
    (ComputableInPolyTime.fst _ _).comp hXY
  have hY : ComputableInPolyTime (fun st : DFSState m n => st.1.2) encS (encPi encBits) :=
    (ComputableInPolyTime.snd _ _).comp hXY
  have hR1 : ComputableInPolyTime (fun st : DFSState m n => st.2) encS
      (encPair encBool (encPair encBits (encPair encBits (encList (encOption encBits))))) :=
    .snd _ _
  have hMode : ComputableInPolyTime (fun st : DFSState m n => st.2.1) encS encBool :=
    (ComputableInPolyTime.fst _ _).comp hR1
  have hR2 : ComputableInPolyTime (fun st : DFSState m n => st.2.2) encS
      (encPair encBits (encPair encBits (encList (encOption encBits)))) :=
    (ComputableInPolyTime.snd _ _).comp hR1
  have hPath : ComputableInPolyTime (fun st : DFSState m n => st.2.2.1) encS encBits :=
    (ComputableInPolyTime.fst _ _).comp hR2
  have hR3 : ComputableInPolyTime (fun st : DFSState m n => st.2.2.2) encS
      (encPair encBits (encList (encOption encBits))) :=
    (ComputableInPolyTime.snd _ _).comp hR2
  have hVal : ComputableInPolyTime (fun st : DFSState m n => st.2.2.2.1) encS encBits :=
    (ComputableInPolyTime.fst _ _).comp hR3
  have hStack : ComputableInPolyTime (fun st : DFSState m n => st.2.2.2.2) encS
      (encList (encOption encBits)) :=
    (ComputableInPolyTime.snd _ _).comp hR3
  have hX0 : ComputableInPolyTime (fun st : DFSState m n => st.1.1 0) encS encBits :=
    (ComputableInPolyTime.pi_apply encBits 0).comp hX
  have hX1 : ComputableInPolyTime (fun st : DFSState m n => st.1.1 1) encS encBits :=
    (ComputableInPolyTime.pi_apply encBits 1).comp hX
  have hCondDown : ComputableInPolyTime (fun st : DFSState m n => !st.2.1) encS encBool :=
    ComputableInPolyTime.bool_not.comp hMode
  have hCondLt : ComputableInPolyTime
      (fun st : DFSState m n => decide (st.2.2.1.length < (st.1.1 1).length)) encS encBool :=
    ComputableInPolyTime.unary_lt.comp
      (((ComputableInPolyTime.encoding_length encBits).comp hPath).prod
        ((ComputableInPolyTime.encoding_length encBits).comp hX1))
  have hDescLeft : ComputableInPolySpace
      (fun st : DFSState m n => (st.1, (false, (st.2.2.1 ++ [false], ([], none :: st.2.2.2.2)))))
      encS encS := by
    refine .of_polyTime ?_
    have hP0 := ComputableInPolyTime.bitsAppend hPath (.const [false])
    have hSt0 := (ComputableInPolyTime.cons (encOption encBits)).comp
      ((ComputableInPolyTime.const none).prod hStack)
    exact hXY.prod ((ComputableInPolyTime.const false).prod
      (hP0.prod ((ComputableInPolyTime.const []).prod hSt0)))
  have hLeaf : ComputableInPolySpace
      (fun st : DFSState m n =>
        (st.1, (true, (st.2.2.1,
          (g (Fin.cons (st.1.1 0 ++ st.2.2.1) (Fin.cons [] (fun i : Fin m => st.1.1 i.succ.succ)))
            st.1.2, st.2.2.2.2)))))
      encS encS := by
    have hArgX : ComputableInPolyTime
        (fun st : DFSState m n =>
          (Fin.cons (st.1.1 0 ++ st.2.2.1)
            (Fin.cons [] (fun i : Fin m => st.1.1 i.succ.succ)) : Fin (m + 2) → Word))
        encS (encPi encBits) := by
      refine ComputableInPolyTime.pi fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using ComputableInPolyTime.bitsAppend hX0 hPath
      · refine Fin.cases ?_ (fun r => ?_) j
        · simpa only [Fin.cons_succ, Fin.cons_zero] using ComputableInPolyTime.const []
        · simpa only [Fin.cons_succ, Function.comp_def] using
            (ComputableInPolyTime.pi_apply encBits r.succ.succ).comp hX
    have hG : ComputableInPolySpace
        (fun st : DFSState m n =>
          g (Fin.cons (st.1.1 0 ++ st.2.2.1) (Fin.cons [] (fun i : Fin m => st.1.1 i.succ.succ)))
            st.1.2) encS encBits :=
      ihg.comp (.of_polyTime (hArgX.prod hY))
    exact (ComputableInPolySpace.of_polyTime hXY).prod
      ((ComputableInPolySpace.of_polyTime (.const true)).prod
        ((ComputableInPolySpace.of_polyTime hPath).prod
          (hG.prod (ComputableInPolySpace.of_polyTime hStack))))
  have hEmpty : ComputableInPolyTime (fun st : DFSState m n => st.2.2.2.2.isEmpty) encS encBool :=
    (ComputableInPolyTime.listIsEmpty' (encOption encBits)).comp hStack
  have hTop : ComputableInPolyTime (fun st : DFSState m n => st.2.2.2.2.headD none) encS
      (encOption encBits) :=
    ComputableInPolyTime.listHeadDWithInput hStack (.const none)
  have hRest : ComputableInPolyTime (fun st : DFSState m n => st.2.2.2.2.tail) encS
      (encList (encOption encBits)) :=
    (ComputableInPolyTime.listTail (encOption encBits)).comp hStack
  have hU : ComputableInPolyTime
      (fun st : DFSState m n => st.2.2.1.take (st.2.2.1.length - 1)) encS encBits :=
    ComputableInPolyTime.bitsTakeWithInput hPath
      (ComputableInPolyTime.unary_sub.comp
        (((ComputableInPolyTime.encoding_length encBits).comp hPath).prod (.const 1)))
  have hNotSome : ComputableInPolyTime
      (fun st : DFSState m n => !(st.2.2.2.2.headD none).isSome) encS encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome hTop)
  have hGoRight : ComputableInPolySpace
      (fun st : DFSState m n =>
        (st.1, (false, (st.2.2.1.take (st.2.2.1.length - 1) ++ [true],
          ([], some st.2.2.2.1 :: st.2.2.2.2.tail))))) encS encS := by
    refine .of_polyTime ?_
    have hP1 := ComputableInPolyTime.bitsAppend hU (.const [true])
    have hSt1 := (ComputableInPolyTime.cons (encOption encBits)).comp
      (((ComputableInPolyTime.optionSome encBits).comp hVal).prod hRest)
    exact hXY.prod ((ComputableInPolyTime.const false).prod
      (hP1.prod ((ComputableInPolyTime.const []).prod hSt1)))
  have hCombine : ComputableInPolySpace
      (fun st : DFSState m n =>
        let u := st.2.2.1.take (st.2.2.1.length - 1)
        let wL := (st.2.2.2.2.headD none).getD []
        let zP := (st.1.1 1).take ((st.1.1 1).length - u.length)
        let v := h (Fin.cons (st.1.1 0 ++ u) (Fin.cons zP (fun i : Fin m => st.1.1 i.succ.succ)))
          (Fin.snoc (Fin.snoc st.1.2 wL) st.2.2.2.1)
        (st.1, (true, (u, (v, st.2.2.2.2.tail))))) encS encS := by
    have hWL : ComputableInPolyTime
        (fun st : DFSState m n => (st.2.2.2.2.headD none).getD []) encS encBits :=
      ComputableInPolyTime.optionGetDWithInput hTop (.const [])
    have hZP : ComputableInPolyTime
        (fun st : DFSState m n =>
          (st.1.1 1).take ((st.1.1 1).length - (st.2.2.1.take (st.2.2.1.length - 1)).length))
        encS encBits :=
      ComputableInPolyTime.bitsTakeWithInput hX1
        (ComputableInPolyTime.unary_sub.comp
          (((ComputableInPolyTime.encoding_length encBits).comp hX1).prod
            ((ComputableInPolyTime.encoding_length encBits).comp hU)))
    have hArgX : ComputableInPolyTime
        (fun st : DFSState m n =>
          (Fin.cons (st.1.1 0 ++ st.2.2.1.take (st.2.2.1.length - 1))
            (Fin.cons
              ((st.1.1 1).take ((st.1.1 1).length - (st.2.2.1.take (st.2.2.1.length - 1)).length))
              (fun i : Fin m => st.1.1 i.succ.succ)) : Fin (m + 2) → Word))
        encS (encPi encBits) := by
      refine ComputableInPolyTime.pi fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using ComputableInPolyTime.bitsAppend hX0 hU
      · refine Fin.cases ?_ (fun r => ?_) j
        · simpa only [Fin.cons_succ, Fin.cons_zero] using hZP
        · simpa only [Fin.cons_succ, Function.comp_def] using
            (ComputableInPolyTime.pi_apply encBits r.succ.succ).comp hX
    have hArgY : ComputableInPolyTime
        (fun st : DFSState m n =>
          (Fin.snoc (Fin.snoc st.1.2 ((st.2.2.2.2.headD none).getD []))
            st.2.2.2.1 : Fin (n + 2) → Word))
        encS (encPi encBits) := by
      refine ComputableInPolyTime.pi fun j => ?_
      refine Fin.lastCases ?_ (fun j1 => ?_) j
      · simpa only [Fin.snoc_last] using hVal
      · simp only [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun j0 => ?_) j1
        · simpa only [Fin.snoc_last] using hWL
        · simpa only [Fin.snoc_castSucc, Function.comp_def] using
            (ComputableInPolyTime.pi_apply encBits j0).comp hY
    have hH : ComputableInPolySpace
        (fun st : DFSState m n =>
          let u := st.2.2.1.take (st.2.2.1.length - 1)
          let wL := (st.2.2.2.2.headD none).getD []
          let zP := (st.1.1 1).take ((st.1.1 1).length - u.length)
          h (Fin.cons (st.1.1 0 ++ u) (Fin.cons zP (fun i : Fin m => st.1.1 i.succ.succ)))
            (Fin.snoc (Fin.snoc st.1.2 wL) st.2.2.2.1)) encS encBits :=
      ihh.comp (.of_polyTime (hArgX.prod hArgY))
    exact (ComputableInPolySpace.of_polyTime hXY).prod
      ((ComputableInPolySpace.of_polyTime (.const true)).prod
        ((ComputableInPolySpace.of_polyTime hU).prod
          (hH.prod (ComputableInPolySpace.of_polyTime hRest))))
  have hDown := ComputableInPolySpace.ite (.of_polyTime hCondLt) hDescLeft hLeaf
  have hUpNonEmpty := ComputableInPolySpace.ite (.of_polyTime hNotSome) hGoRight hCombine
  have hUp := ComputableInPolySpace.ite (.of_polyTime hEmpty) .id' hUpNonEmpty
  exact (ComputableInPolySpace.ite (.of_polyTime hCondDown) hDown hUp).congr fun st => by
    unfold dfsStep
    simp only [Bool.not_eq_true', decide_eq_true_eq]

/-- Correctness and intermediate size invariant for the DFS stack evaluator of `sortedTreeRec`. -/
private theorem dfsStep_iterate_spec {m n : ℕ}
    (g : SortedFun (m + 2) n) (h : SortedFun (m + 2) (n + 2))
    (x : Fin (m + 2) → Word) (y : Fin n → Word) (M : ℕ)
    (hBound : ∀ (u : Word) (d : ℕ), u.length + d = (x 1).length →
      (sortedTreeRec g h
        (Fin.cons (x 0 ++ u) (Fin.cons ((x 1).take d) (fun i => x i.succ.succ))) y).length ≤ M) :
    ∀ (d : ℕ) (u : Word) (st : List (Option Word)),
      u.length + d = (x 1).length →
      st.length = u.length →
      (∀ o ∈ st, ∀ w ∈ o, w.length ≤ M) →
      (dfsStep g h)^[dfsSteps d] ((x, y), (false, (u, ([], st)))) =
        ((x, y), (true, (u, (sortedTreeRec g h
          (Fin.cons (x 0 ++ u) (Fin.cons ((x 1).take d) (fun i => x i.succ.succ))) y, st)))) ∧
      ∀ k ≤ dfsSteps d,
        let s := (dfsStep g h)^[k] ((x, y), (false, (u, ([], st))))
        s.1 = (x, y) ∧ s.2.2.1.length ≤ (x 1).length ∧ s.2.2.2.1.length ≤ M ∧
          s.2.2.2.2.length ≤ (x 1).length ∧ ∀ o ∈ s.2.2.2.2, ∀ w ∈ o, w.length ≤ M := by
  intro d
  induction d with
  | zero =>
    intro u st hud hstlen hstM
    have hu_eq : u.length = (x 1).length := by omega
    have hstep1 : dfsStep g h ((x, y), (false, (u, ([], st)))) =
        ((x, y), (true, (u, (sortedTreeRec g h
          (Fin.cons (x 0 ++ u) (Fin.cons ((x 1).take 0) (fun i => x i.succ.succ))) y, st)))) := by
      simp only [dfsStep, Bool.not_false, ↓reduceIte, hu_eq, lt_self_iff_false,
        List.take_zero, sortedTreeRec_nil]
    refine ⟨by simpa only [dfsSteps_zero, Function.iterate_one] using hstep1, fun k hk => ?_⟩
    rw [dfsSteps_zero] at hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · rw [Function.iterate_zero_apply]
      dsimp only
      exact ⟨rfl, by omega, by simp, by omega, hstM⟩
    · rw [Function.iterate_one, hstep1]
      dsimp only
      exact ⟨rfl, by omega, hBound u 0 hud, by omega, hstM⟩
  | succ d ih =>
    intro u st hud hstlen hstM
    have hult : u.length < (x 1).length := by omega
    have hstep_down : dfsStep g h ((x, y), (false, (u, ([], st)))) =
        ((x, y), (false, (u ++ [false], ([], none :: st)))) := by
      simp [dfsStep, hult]
    have hLlen : (u ++ [false]).length + d = (x 1).length := by simp; omega
    have hLspec := ih (u ++ [false]) (none :: st) hLlen (by simp [hstlen]) (by
      intro o ho w hw
      rcases List.mem_cons.mp ho with rfl | ho'
      · cases hw
      · exact hstM o ho' w hw)
    set wL := sortedTreeRec g h
      (Fin.cons (x 0 ++ (u ++ [false])) (Fin.cons ((x 1).take d) (fun i => x i.succ.succ))) y
    have hwL_le : wL.length ≤ M := hBound (u ++ [false]) d hLlen
    have hstep_mid : dfsStep g h ((x, y), (true, (u ++ [false], (wL, none :: st)))) =
        ((x, y), (false, (u ++ [true], ([], some wL :: st)))) := by
      simp [dfsStep]
    have hRlen : (u ++ [true]).length + d = (x 1).length := by simp; omega
    have hRspec := ih (u ++ [true]) (some wL :: st) hRlen (by simp [hstlen]) (by
      intro o ho w hw
      rcases List.mem_cons.mp ho with rfl | ho'
      · cases hw; exact hwL_le
      · exact hstM o ho' w hw)
    set wR := sortedTreeRec g h
      (Fin.cons (x 0 ++ (u ++ [true])) (Fin.cons ((x 1).take d) (fun i => x i.succ.succ))) y
    have htake_d1 : (x 1).take (d + 1) = (x 1).take d ++ [(x 1)[d]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have hstep_up : dfsStep g h ((x, y), (true, (u ++ [true], (wR, some wL :: st)))) =
        ((x, y), (true, (u, (sortedTreeRec g h
          (Fin.cons (x 0 ++ u) (Fin.cons ((x 1).take (d + 1)) (fun i => x i.succ.succ))) y,
          st)))) := by
      have htakeU : (u ++ [true]).take ((u ++ [true]).length - 1) = u := by
        simp [List.take_left']
      have hsub : (x 1).length - u.length = d + 1 := by omega
      simp only [dfsStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
        List.headD_cons, List.tail_cons, htakeU, Option.isSome_some, Option.getD_some, hsub,
        htake_d1, sortedTreeRec_append_singleton, wL, wR, List.append_assoc]
    have hAfterL : (dfsStep g h)^[1 + dfsSteps d] ((x, y), (false, (u, ([], st)))) =
        ((x, y), (true, (u ++ [false], (wL, none :: st)))) := by
      rw [Nat.add_comm 1 (dfsSteps d), Function.iterate_add_apply, Function.iterate_one,
        hstep_down, hLspec.1]
    have hAfterMid : (dfsStep g h)^[2 + dfsSteps d] ((x, y), (false, (u, ([], st)))) =
        ((x, y), (false, (u ++ [true], ([], some wL :: st)))) := by
      rw [show 2 + dfsSteps d = 1 + (1 + dfsSteps d) by omega,
        Function.iterate_add_apply, Function.iterate_one, hAfterL, hstep_mid]
    have hAfterR : (dfsStep g h)^[2 + 2 * dfsSteps d] ((x, y), (false, (u, ([], st)))) =
        ((x, y), (true, (u ++ [true], (wR, some wL :: st)))) := by
      rw [show 2 + 2 * dfsSteps d = dfsSteps d + (2 + dfsSteps d) by omega,
        Function.iterate_add_apply, hAfterMid, hRspec.1]
    have hFinal : (dfsStep g h)^[dfsSteps (d + 1)] ((x, y), (false, (u, ([], st)))) =
        ((x, y), (true, (u, (sortedTreeRec g h
          (Fin.cons (x 0 ++ u) (Fin.cons ((x 1).take (d + 1)) (fun i => x i.succ.succ))) y,
          st)))) := by
      rw [dfsSteps_succ, show 2 * dfsSteps d + 3 = 1 + (2 + 2 * dfsSteps d) by omega,
        Function.iterate_add_apply, Function.iterate_one, hAfterR, hstep_up]
    refine ⟨hFinal, fun k hk => ?_⟩
    rw [dfsSteps_succ] at hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [Function.iterate_zero_apply]
      dsimp only
      exact ⟨rfl, by omega, by simp, by omega, hstM⟩
    · by_cases hk1 : k ≤ 1 + dfsSteps d
      · have hsplit : k = (k - 1) + 1 := by omega
        rw [hsplit, Function.iterate_add_apply, Function.iterate_one, hstep_down]
        exact hLspec.2 (k - 1) (by omega)
      · by_cases hk2 : k ≤ 2 + 2 * dfsSteps d
        · have hsplit : k = (k - (2 + dfsSteps d)) + (2 + dfsSteps d) := by omega
          rw [hsplit, Function.iterate_add_apply, hAfterMid]
          exact hRspec.2 (k - (2 + dfsSteps d)) (by omega)
        · have hkeq : k = dfsSteps (d + 1) := by rw [dfsSteps_succ]; omega
          rw [hkeq, hFinal]
          dsimp only
          exact ⟨rfl, by omega, hBound u (d + 1) hud, by omega, hstM⟩

private theorem sum_length_le_encPi_ps {m : ℕ} (x : Fin m → Word) :
    (∑ i : Fin m, (x i).length) ≤ m * (encPi encBits x).length := by
  calc (∑ i : Fin m, (x i).length)
      ≤ ∑ _i : Fin m, (encPi encBits x).length :=
        Finset.sum_le_sum fun i _ => by simpa [encBits_apply] using length_le_encPi encBits x i
    _ = m * (encPi encBits x).length := by simp

private theorem sup_length_le_encPi_ps {n : ℕ} (y : Fin n → Word) :
    Finset.univ.sup (fun j : Fin n => (y j).length) ≤ (encPi encBits y).length := by
  refine Finset.sup_le fun j _ => ?_
  simpa [encBits_apply] using length_le_encPi encBits y j

/-- **Soundness of `ST_FPSPACE`**: every function in `ST_FPSPACE(m; n)` is computable in
polynomial space (`ComputableInPolySpace`). -/
theorem MemSTFPSPACE.computableInPolySpace {m n : ℕ} {f : SortedFun m n}
    (hf : MemSTFPSPACE f) :
    ComputableInPolySpace (fun p : (Fin m → Word) × (Fin n → Word) => f p.1 p.2)
      (encPair (encPi encBits) (encPi encBits)) encBits := by
  induction hf with
  | of_initial h =>
    exact .of_polyTime (MemSTP.computableInPolyTime (.of_initial h))
  | @comp m n k l h r s _ _ _ ihh ihr ihs =>
    have hr' : ComputableInPolySpace
        (fun p : (Fin m → Word) × (Fin n → Word) => fun i : Fin k => r i p.1 ![])
        (encPair (encPi encBits) (encPi encBits)) (encPi encBits) := by
      refine computableInPolySpace_pi fun i => ?_
      exact (ihr i).comp (.of_polyTime ((ComputableInPolyTime.fst _ _).prod (.const ![])))
    have hs' : ComputableInPolySpace
        (fun p : (Fin m → Word) × (Fin n → Word) => fun j : Fin l => s j p.1 p.2)
        (encPair (encPi encBits) (encPi encBits)) (encPi encBits) :=
      computableInPolySpace_pi ihs
    exact ihh.comp (hr'.prod hs')
  | @treeRec m n g h hg hh ihg ihh =>
    -- Simulate `sortedTreeRec g h` via our explicit DFS stack machine and `iterate`.
    obtain ⟨pTR, hpTR⟩ := (MemSTFPSPACE.treeRec hg hh).polymax
    let encIn := encPair (encPi (Index := Fin (m + 2)) encBits) (encPi (Index := Fin n) encBits)
    let countFn : ((Fin (m + 2) → Word) × (Fin n → Word)) → ℕ :=
      fun p => 4 * 2 ^ (p.1 1).length
    let initFn : ((Fin (m + 2) → Word) × (Fin n → Word)) → DFSState m n :=
      fun p => (p, (false, ([], ([], []))))
    have hcount : ComputableInPolyTime countFn encIn encNat :=
      ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.const 4).prod
          (ComputableInPolyTime.binary_two_pow.comp
            ((ComputableInPolyTime.encoding_length encBits).comp
              ((ComputableInPolyTime.pi_apply encBits 1).comp (.fst _ _)))))
    have hinit : ComputableInPolySpace initFn encIn (encDFS m n) :=
      .of_polyTime (.prod .id'
        ((ComputableInPolyTime.const false).prod
          ((ComputableInPolyTime.const []).prod
            ((ComputableInPolyTime.const []).prod (.const [])))))
    have hstep : ComputableInPolySpace (dfsStep g h) (encDFS m n) (encDFS m n) :=
      computableInPolySpace_dfsStep ihg ihh
    let Mfn : ((Fin (m + 2) → Word) × (Fin n → Word)) → ℕ :=
      fun p => pTR.eval ((m + 2) * (encIn p).length) + (encIn p).length
    let B : ((Fin (m + 2) → Word) × (Fin n → Word)) → ℕ :=
      fun p => 2 * (encIn p).length + 2 * (1 + 2 * ((encIn p).length +
        2 * (Mfn p + (encIn p).length * (2 * Mfn p + 3) + 1) + 1) + 1) + 1
    have hPolyP : Cslib.PolynomiallyBounded (fun N => pTR.eval ((m + 2) * N)) := by
      obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp (poly_eval_polynomiallyBounded pTR)
      refine Cslib.polynomiallyBounded_iff_le.mpr ⟨c * (m + 2 + 1) ^ d, d, fun N => ?_⟩
      calc pTR.eval ((m + 2) * N)
          ≤ c * ((m + 2) * N + 1) ^ d := hcd _
        _ ≤ c * ((m + 2 + 1) * (N + 1)) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) d)
        _ = c * (m + 2 + 1) ^ d * (N + 1) ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]
    have hMpoly : PolyBounded (fun p => (encIn p).length) Mfn :=
      (PolyBounded.of_polynomiallyBounded _ hPolyP).add .self
    have hB : PolyBounded (fun p => (encIn p).length) B := by
      have hStackB : PolyBounded (fun p => (encIn p).length)
          (fun p => (encIn p).length * (2 * Mfn p + 3)) :=
        PolyBounded.self.mul (((PolyBounded.const 2).mul hMpoly).add (.const 3))
      have hInner : PolyBounded (fun p => (encIn p).length)
          (fun p => Mfn p + (encIn p).length * (2 * Mfn p + 3) + 1) :=
        (hMpoly.add hStackB).add (.const 1)
      have hMid : PolyBounded (fun p => (encIn p).length)
          (fun p => (encIn p).length +
            2 * (Mfn p + (encIn p).length * (2 * Mfn p + 3) + 1) + 1) :=
        (PolyBounded.self.add ((PolyBounded.const 2).mul hInner)).add (.const 1)
      have hOut : PolyBounded (fun p => (encIn p).length)
          (fun p => 1 + 2 * ((encIn p).length +
            2 * (Mfn p + (encIn p).length * (2 * Mfn p + 3) + 1) + 1) + 1) :=
        ((PolyBounded.const 1).add ((PolyBounded.const 2).mul hMid)).add (.const 1)
      exact (((PolyBounded.const 2).mul .self).add ((PolyBounded.const 2).mul hOut)).add (.const 1)
    have hTreeBound : ∀ p : (Fin (m + 2) → Word) × (Fin n → Word),
        ∀ (u : Word) (d : ℕ), u.length + d = (p.1 1).length →
        (sortedTreeRec g h
          (Fin.cons (p.1 0 ++ u) (Fin.cons ((p.1 1).take d) (fun i => p.1 i.succ.succ)))
          p.2).length ≤ Mfn p := by
      intro p u d hud
      have hlenIn : (encPi encBits p.1).length ≤ (encIn p).length ∧
          (encPi encBits p.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      have hsum_eq : (∑ i : Fin (m + 2),
          ((Fin.cons (p.1 0 ++ u)
            (Fin.cons ((p.1 1).take d)
              (fun i => p.1 i.succ.succ)) : Fin (m + 2) → Word) i).length) =
          ∑ i : Fin (m + 2), (p.1 i).length := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, List.length_append, List.length_take]
        have h1 : (Fin.succ 0 : Fin (m + 2)) = 1 := rfl
        rw [h1]
        omega
      have hsum_le : (∑ i : Fin (m + 2), (p.1 i).length) ≤ (m + 2) * (encIn p).length := by
        have hs := sum_length_le_encPi_ps p.1
        have hmul := Nat.mul_le_mul_left (m + 2) hlenIn.1
        omega
      have hp := hpTR (Fin.cons (p.1 0 ++ u)
        (Fin.cons ((p.1 1).take d) (fun i => p.1 i.succ.succ))) p.2
      rw [hsum_eq] at hp
      have hpm := poly_eval_mono pTR hsum_le
      have hsup := sup_length_le_encPi_ps p.2
      dsimp only [Mfn]
      omega
    have hSpec : ∀ p,
        (dfsStep g h)^[dfsSteps (p.1 1).length] (initFn p) =
          (p, (true, ([], (sortedTreeRec g h p.1 p.2, [])))) ∧
        ∀ k ≤ dfsSteps (p.1 1).length,
          let s := (dfsStep g h)^[k] (initFn p)
          s.1 = p ∧ s.2.2.1.length ≤ (p.1 1).length ∧ s.2.2.2.1.length ≤ Mfn p ∧
            s.2.2.2.2.length ≤ (p.1 1).length ∧ ∀ o ∈ s.2.2.2.2, ∀ w ∈ o, w.length ≤ Mfn p := by
      intro p
      have h0 := dfsStep_iterate_spec g h p.1 p.2 (Mfn p) (hTreeBound p)
        (p.1 1).length [] [] (by simp) rfl (by simp)
      have hxEq : Fin.cons (p.1 0 ++ [])
          (Fin.cons ((p.1 1).take (p.1 1).length) (fun i : Fin m => p.1 i.succ.succ)) = p.1 := by
        funext i
        refine Fin.cases (by simp) (fun j => ?_) i
        refine Fin.cases (by simp) (fun _ => rfl) j
      rw [hxEq] at h0
      exact h0
    have hFreeze : ∀ p k, dfsSteps (p.1 1).length ≤ k →
        (dfsStep g h)^[k] (initFn p) =
          (p, (true, ([], (sortedTreeRec g h p.1 p.2, [])))) := by
      intro p k hk
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction r with
      | zero => simpa using (hSpec p).1
      | succ r ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega)]
        simp [dfsStep]
    have hStateLen : ∀ p, ∀ k ≤ countFn p,
        (encDFS m n ((dfsStep g h)^[k] (initFn p))).length ≤ B p := by
      intro p k _
      have hzLen : (p.1 1).length ≤ (encIn p).length := by
        have h1 := length_le_encPi encBits p.1 1
        simp only [encBits_apply] at h1
        simp only [encIn, length_encPair]
        omega
      have hInv : let s := (dfsStep g h)^[k] (initFn p)
          s.1 = p ∧ s.2.2.1.length ≤ (p.1 1).length ∧ s.2.2.2.1.length ≤ Mfn p ∧
            s.2.2.2.2.length ≤ (p.1 1).length ∧
            ∀ o ∈ s.2.2.2.2, ∀ w ∈ o, w.length ≤ Mfn p := by
        by_cases hk : k ≤ dfsSteps (p.1 1).length
        · exact (hSpec p).2 k hk
        · rw [hFreeze p k (by omega)]
          have hroot : (sortedTreeRec g h p.1 p.2).length ≤ Mfn p := by
            have h0 := hTreeBound p [] (p.1 1).length (by simp)
            have hxEq : Fin.cons (p.1 0 ++ [])
                (Fin.cons ((p.1 1).take (p.1 1).length) (fun i : Fin m => p.1 i.succ.succ)) =
                p.1 := by
              funext i
              refine Fin.cases (by simp) (fun j => ?_) i
              refine Fin.cases (by simp) (fun _ => rfl) j
            rwa [hxEq] at h0
          exact ⟨rfl, by simp, hroot, by simp, by simp⟩
      set s := (dfsStep g h)^[k] (initFn p)
      obtain ⟨hs1, hpath, hval, hstlen, hstM⟩ := hInv
      have hStEnc : (encList (encOption encBits) s.2.2.2.2).length ≤
          (encIn p).length * (2 * Mfn p + 3) := by
        have h1 := length_encList_option_le s.2.2.2.2 hstM
        have h2 := Nat.mul_le_mul_right (2 * Mfn p + 3) (hstlen.trans hzLen)
        omega
      have hBoolLen : (encBool s.2.1).length = 1 := by cases s.2.1 <;> rfl
      rw [length_encDFS, hs1, hBoolLen]
      change 2 * (encIn p).length + 1 +
        (2 * 1 + 1 + (2 * s.2.2.1.length + 1 +
          (2 * s.2.2.2.1.length + 1 + (encList (encOption encBits) s.2.2.2.2).length))) ≤ B p
      dsimp only [B]
      omega
    have hRun := ComputableInPolySpace.iterate hcount hinit hstep hB hStateLen
    have hOut := (ComputableInPolySpace.of_polyTime
      ((ComputableInPolyTime.fst encBits (encList (encOption encBits))).comp
        ((ComputableInPolyTime.snd encBits (encPair encBits (encList (encOption encBits)))).comp
          ((ComputableInPolyTime.snd encBool _).comp
            (ComputableInPolyTime.snd encIn _))))).comp hRun
    exact hOut.congr fun p => by
      simp only [Function.comp_apply, hFreeze p (countFn p) (dfsSteps_le (p.1 1).length)]

/-- Normal-input specialization of `MemSTFPSPACE.computableInPolySpace`. -/
theorem MemSTFPSPACE.computableInPolySpace_normal {m : ℕ} {f : SortedFun m 0}
    (hf : MemSTFPSPACE f) :
    ComputableInPolySpace (fun x : Fin m → Word => f x ![]) (encPi encBits) encBits :=
  hf.computableInPolySpace.comp (.of_polyTime (ComputableInPolyTime.id'.prod (.const ![])))

/-! ### Completeness (`FPSPACE ⊆ ST_FPSPACE`) via `AP = PSPACE` -/

/-- Parity bit of word length in `ST_P(1; 0)`: `[true]` if `Even |w|`, `[false]` if `Odd |w|`. -/
private def evenLenW (w : Word) : Word :=
  recNotation (m := 0) (n := 0) (fun _ _ _ => [true])
    (fun _ _ _ acc => condW acc [true] [true] [false]) w ![] ![]

private theorem evenLenW_eq (w : Word) :
    evenLenW w = if Even w.length then [true] else [false] := by
  unfold evenLenW
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w' b ih =>
    rw [recNotation_append_singleton, ih]
    simp only [List.length_append, List.length_singleton, Nat.even_add_one]
    by_cases h : Even w'.length
    · simp [h]
    · simp [h]

private theorem memSTP_evenLenW : MemSTP (m := 1) (n := 0) (fun x _ => evenLenW (x 0)) := by
  have heq : (fun (x : Fin 1 → Word) (y : Fin 0 → Word) => evenLenW (x 0)) =
      fun x y => recNotation (m := 0) (n := 0) (fun _ _ _ => [true])
        (fun _ _ _ acc => condW acc [true] [true] [false]) (x 0) (fun i => x i.succ) y := by
    funext x y
    unfold evenLenW
    have hx : (fun i : Fin 0 => x i.succ) = ![] := funext fun i => i.elim0
    have hy : y = ![] := funext fun j => j.elim0
    rw [hx, hy]
  rw [heq]
  exact MemSTP.srec_apply (MemSTP.const [true])
    (MemSTP.cond_comp (MemSTP.projS 0) (MemSTP.const [true]) (MemSTP.const [true])
      (MemSTP.const [false]))

/-- Alternating Boolean combine step for game-tree evaluation: `OR` on even `|p|`, `AND` on odd
`|p|`. -/
private def altStep (p l r : Word) : Word :=
  condW (evenLenW p)
    (condW l (condW r [false] [false] [true]) (condW r [false] [false] [true]) [true])
    (condW l [false] [false] (condW r [false] [false] [true]))
    (condW l (condW r [false] [false] [true]) (condW r [false] [false] [true]) [true])

private theorem altStep_eq (p l r : Word) :
    altStep p l r =
      if (if Even p.length then lastBit l || lastBit r else lastBit l && lastBit r)
      then [true] else [false] := by
  unfold altStep
  rw [evenLenW_eq]
  have hcond_r : condW r [false] [false] [true] = if lastBit r then [true] else [false] := by
    rw [condW_eq_getLast?, lastBit_eq_getLastD]
    cases r.getLast? with
    | none => rfl
    | some b => cases b <;> rfl
  rw [hcond_r]
  by_cases hp : Even p.length
  · simp only [hp, ↓reduceIte, condW_singleton]
    rw [condW_eq_getLast? l, lastBit_eq_getLastD l]
    cases l.getLast? with
    | none => simp
    | some b => cases b <;> simp
  · simp only [hp, ↓reduceIte, condW_singleton, Bool.false_eq_true]
    rw [condW_eq_getLast? l, lastBit_eq_getLastD l]
    cases l.getLast? with
    | none => simp
    | some b => cases b <;> simp

private theorem memSTP_altStep (m : ℕ) :
    MemSTP (m := m + 2) (n := 2) (fun x y => altStep (x 0) (y 0) (y 1)) := by
  unfold altStep
  have heven : MemSTP (m := m + 2) (n := 2) (fun x _ => evenLenW (x 0)) :=
    MemSTP.comp_apply (h := fun x _ => evenLenW (x 0)) (s := Fin.elim0) memSTP_evenLenW
      (fun _ => MemSTP.projN 0) (fun j => j.elim0)
  have hR : MemSTP (m := m + 2) (n := 2) (fun _ y => condW (y 1) [false] [false] [true]) :=
    MemSTP.cond_comp (MemSTP.projS 1) (MemSTP.const [false]) (MemSTP.const [false])
      (MemSTP.const [true])
  have hOr := MemSTP.cond_comp (MemSTP.projS 0) hR hR (MemSTP.const [true])
  have hAnd := MemSTP.cond_comp (MemSTP.projS 0) (MemSTP.const [false]) (MemSTP.const [false]) hR
  exact MemSTP.cond_comp heven hOr hAnd hOr

/-- Closure of `ST_FPSPACE` under safe recursion on notation `SR` (embedding `SR` into `STR`). -/
private theorem memSTFPSPACE_srec {m n : ℕ}
    {g : SortedFun (m + 1) n} {h : SortedFun (m + 1) (n + 1)}
    (hg : MemSTFPSPACE g) (hh : MemSTFPSPACE h) : MemSTFPSPACE (sortedRec g h) := by
  let g' : SortedFun (m + 2) n :=
    sortedComp g (fun i => fun x _ => x i.succ) (fun j => fun _ y => y j)
  let h' : SortedFun (m + 2) (n + 2) :=
    sortedComp h (fun i => fun x _ => x i.succ)
      (Fin.snoc (fun j : Fin n => fun _ (y : Fin (n + 2) → Word) => y j.castSucc.castSucc)
        (fun _ (y : Fin (n + 2) → Word) => y (Fin.castSucc (Fin.last n))))
  have hg' : MemSTFPSPACE g' :=
    .comp hg (fun i => .of_initial (.projNormal i.succ)) (fun j => .of_initial (.projSafe j))
  have hh' : MemSTFPSPACE h' := by
    refine .comp hh (fun i => .of_initial (.projNormal i.succ)) (fun j => ?_)
    refine Fin.lastCases ?_ (fun j₀ => ?_) j
    · simpa only [Fin.snoc_last] using
        MemSTFPSPACE.of_initial (.projSafe (Fin.castSucc (Fin.last n)))
    · simpa only [Fin.snoc_castSucc] using
        MemSTFPSPACE.of_initial (.projSafe j₀.castSucc.castSucc)
  have htr : MemSTFPSPACE (sortedTreeRec g' h') := .treeRec hg' hh'
  let epsM : SortedFun (m + 1) 0 := sortedComp (fun _ _ => eps) Fin.elim0 Fin.elim0
  have hepsM : MemSTFPSPACE epsM := .comp (.of_initial .eps) (fun i => i.elim0) (fun j => j.elim0)
  have hcomp : MemSTFPSPACE (sortedComp (sortedTreeRec g' h')
      (Fin.cons epsM (fun i => fun x _ => x i)) (fun j => fun _ y => y j)) :=
    .comp htr (fun i => Fin.cases hepsM (fun j => .of_initial (.projNormal j)) i)
      (fun j => .of_initial (.projSafe j))
  have heq :
      sortedComp (sortedTreeRec g' h')
        (Fin.cons epsM (fun i => fun x _ => x i)) (fun j => fun _ y => y j) =
      sortedRec g h := by
    funext x y
    have hmain : ∀ (z p : Word) (xs : Fin m → Word),
        sortedTreeRec g' h' (Fin.cons p (Fin.cons z xs)) y =
          sortedRec g h (Fin.cons z xs) y := by
      intro z
      induction z using List.reverseRecOn with
      | nil =>
        intro p xs
        rw [sortedTreeRec_nil, sortedRec_nil]
        rfl
      | append_singleton z' b ih =>
        intro p xs
        rw [sortedTreeRec_append_singleton, sortedRec_append_singleton]
        change h (Fin.cons (z' ++ [b]) xs)
            (fun j => Fin.snoc (α := fun _ => SortedFun (m + 2) (n + 2))
              (fun j₀ : Fin n => fun _ (v : Fin (n + 2) → Word) => v j₀.castSucc.castSucc)
              (fun _ (v : Fin (n + 2) → Word) => v (Fin.castSucc (Fin.last n))) j
              (Fin.cons p (Fin.cons (z' ++ [b]) xs))
              (Fin.snoc (Fin.snoc y
                (sortedTreeRec g' h' (Fin.cons (p ++ [false]) (Fin.cons z' xs)) y))
                (sortedTreeRec g' h' (Fin.cons (p ++ [true]) (Fin.cons z' xs)) y))) = _
        congr 1
        funext j
        refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact ih (p ++ [false]) xs
        · simp only [Fin.snoc_castSucc]
    have hx : x = Fin.cons (x 0) (fun i => x i.succ) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    change sortedTreeRec g' h' (Fin.cons [] x) y = sortedRec g h x y
    rw [hx]
    exact hmain (x 0) [] (fun i => x i.succ)
  exact heq ▸ hcomp

/-- Every `PSPACE` predicate on `Fin m → Word` is decided by a normal-input boolean-valued
function in `ST_FPSPACE(m; 0)`. -/
theorem PSPACE_subset_STFPSPACE {m : ℕ} {A : Set (Fin m → Word)}
    (hA : A ∈ Cslib.Complexity.PSPACE (encPi encBits)) :
    ∃ f : SortedFun m 0, MemSTFPSPACE f ∧ IsBooleanValued f ∧
      ∀ x : Fin m → Word, x ∈ A ↔ f x ![] = [true] := by
  classical
  obtain ⟨p, V, hV, hGame⟩ := exists_isGameVerifier_of_mem_PSPACE hA
  -- Convert `V` into a polytime word function on `Fin (m + 2) → Word` taking `(path, z, x̄)`.
  let Vword : (Fin (m + 2) → Word) → Word := fun u =>
    if V (fun i => u i.succ.succ, u 0) then [true] else [false]
  have hVword : ComputableInPolyTime Vword (encPi encBits) encBits := by
    have hPair : ComputableInPolyTime
        (fun u : Fin (m + 2) → Word => ((fun i : Fin m => u i.succ.succ), u 0))
        (encPi encBits) (encPair (encPi encBits) encBits) := by
      refine (ComputableInPolyTime.pi fun i => ?_).prod (ComputableInPolyTime.pi_apply encBits 0)
      exact ComputableInPolyTime.pi_apply encBits i.succ.succ
    exact ComputableInPolyTime.ite (hV.comp hPair) (.const [true]) (.const [false])
  have hgSTP : MemSTP (m := m + 2) (n := 0) (fun u _ => Vword u) := remark4_1 hVword
  let gLeaf : SortedFun (m + 2) 0 := fun u _ => Vword u
  let hNode : SortedFun (m + 2) 2 := fun u y => altStep (u 0) (y 0) (y 1)
  have hTR : MemSTFPSPACE (sortedTreeRec gLeaf hNode) :=
    .treeRec (STP_subset_STFPSPACE _ _ hgSTP) (STP_subset_STFPSPACE _ _ (memSTP_altStep m))
  -- Correctness of `sortedTreeRec gLeaf hNode` against `Alternation`.
  have hEval : ∀ (z path : Word) (x : Fin m → Word),
      sortedTreeRec gLeaf hNode (Fin.cons path (Fin.cons z x)) ![] =
        if Alternation (decide (Even path.length)) (List.replicate z.length 1)
          (fun w => V (x, path ++ w) = true) then [true] else [false] := by
    intro z
    induction z using List.reverseRecOn with
    | nil =>
      intro path x
      rw [sortedTreeRec_nil]
      simp only [gLeaf, Vword, Fin.cons_zero, Fin.cons_succ, List.length_nil, List.replicate_zero,
        alternation_nil, List.append_nil]
    | append_singleton z' b ih =>
      intro path x
      rw [sortedTreeRec_append_singleton]
      rw [ih (path ++ [false]) x, ih (path ++ [true]) x]
      dsimp only [hNode]
      rw [Fin.cons_zero, altStep_eq]
      have hlen : (z' ++ [b]).length = z'.length + 1 := by simp
      rw [hlen, List.replicate_succ]
      have hEvenF : decide (Even (path ++ [false]).length) = !decide (Even path.length) := by
        by_cases h : Even path.length <;> simp [h, Nat.even_add_one]
      have hEvenT : decide (Even (path ++ [true]).length) = !decide (Even path.length) := by
        by_cases h : Even path.length <;> simp [h, Nat.even_add_one]
      rw [hEvenF, hEvenT]
      have hsn0 : ∀ a b : Word,
          (Fin.snoc (Fin.snoc (![] : Fin 0 → Word) a) b : Fin 2 → Word) 0 = a := fun _ _ => rfl
      have hsn1 : ∀ a b : Word,
          (Fin.snoc (Fin.snoc (![] : Fin 0 → Word) a) b : Fin 2 → Word) 1 = b := fun _ _ => rfl
      have hLB : ∀ P : Prop, [Decidable P] →
          lastBit (if P then [true] else [false]) = decide P := fun P _ => by
        by_cases hP : P <;> simp [hP]
      rw [hsn0, hsn1, hLB, hLB]
      by_cases hp : Even path.length
      · simp only [hp, decide_true, Bool.not_true, ↓reduceIte, alternation_true_one_cons]
        have hiff : (decide (Alternation false (List.replicate z'.length 1)
              (fun w => V (x, path ++ [false] ++ w) = true)) ||
            decide (Alternation false (List.replicate z'.length 1)
              (fun w => V (x, path ++ [true] ++ w) = true))) = true ↔
            ∃ c : Bool, Alternation false (List.replicate z'.length 1)
              (fun v => V (x, path ++ c :: v) = true) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.exists_bool, List.append_assoc,
            List.singleton_append]
        simp only [hiff]
      · simp only [hp, decide_false, Bool.not_false, ↓reduceIte, alternation_false_one_cons]
        have hiff : (decide (Alternation true (List.replicate z'.length 1)
              (fun w => V (x, path ++ [false] ++ w) = true)) &&
            decide (Alternation true (List.replicate z'.length 1)
              (fun w => V (x, path ++ [true] ++ w) = true))) = true ↔
            ∀ c : Bool, Alternation true (List.replicate z'.length 1)
              (fun v => V (x, path ++ c :: v) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.forall_bool, List.append_assoc,
            List.singleton_append]
        simp only [hiff]
  -- Build exact clock term `clk ∈ ST_P(m; 0)` of length `2 * p.eval (encPi encBits x).length`.
  let clkPoly : Polynomial ℕ :=
    Polynomial.C 2 * p.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C m)
  obtain ⟨clk, hclk, hclkLen⟩ := remark4_2_poly (m := m) clkPoly
  let rSub : Fin (m + 2) → SortedFun m 0 :=
    Fin.cons (fun _ _ => eps) (Fin.cons clk (fun i x _ => x i))
  have hrSub : ∀ i, MemSTFPSPACE (rSub i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · dsimp only [rSub]; rw [Fin.cons_zero]; exact STP_subset_STFPSPACE _ _ MemSTP.const_eps
    · refine Fin.cases ?_ (fun r => ?_) j
      · dsimp only [rSub]; rw [Fin.cons_succ, Fin.cons_zero]; exact STP_subset_STFPSPACE _ _ hclk
      · dsimp only [rSub]; rw [Fin.cons_succ, Fin.cons_succ]
        exact MemSTFPSPACE.of_initial (.projNormal r)
  have hMain : ∀ x : Fin m → Word,
      sortedComp (n := 0) (sortedTreeRec gLeaf hNode) rSub Fin.elim0 x ![] =
        if x ∈ A then [true] else [false] := by
    intro x
    have hSubEq : (fun i : Fin (m + 2) => rSub i x ![]) = Fin.cons [] (Fin.cons (clk x ![]) x) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.cases rfl (fun _ => rfl) j
    change sortedTreeRec gLeaf hNode (fun i => rSub i x ![]) ![] = _
    rw [hSubEq, hEval]
    have hLenEnc : (encPi encBits x).length = 2 * (∑ i : Fin m, (x i).length) + m := by
      rw [encPi_apply]
      have hlist : ∀ l : List Word,
          (encList encBits l).length = 2 * (l.map List.length).sum + l.length := by
        intro l
        induction l with
        | nil => simp [encList_nil]
        | cons a as ih =>
          simp only [encList_cons, encBits_apply, List.length_append, List.map_cons, List.sum_cons,
            List.length_cons, ih, length_encBits_frame_le]
          omega
      rw [hlist, List.map_ofFn, List.length_ofFn, List.sum_ofFn]
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp (Fintype.equivFin (Fin m)).symm (fun i : Fin m => (x i).length),
        Fintype.card_fin]
    have hClkVal : (clk x ![]).length = 2 * p.eval (encPi encBits x).length := by
      rw [hclkLen x]
      simp only [clkPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, hLenEnc]
    simp only [List.length_nil, Even.zero, decide_true, List.nil_append, hClkVal]
    have hG := hGame x
    by_cases hx : x ∈ A
    · have hA1 : Alternation true (List.replicate (2 * p.eval (encPi encBits x).length) 1)
          (fun w => V (x, w) = true) := hG.mp hx
      simp only [hx, hA1, ↓reduceIte]
    · have hA0 : ¬ Alternation true (List.replicate (2 * p.eval (encPi encBits x).length) 1)
          (fun w => V (x, w) = true) := fun h => hx (hG.mpr h)
      simp only [hx, hA0, ↓reduceIte]
  refine ⟨sortedComp (n := 0) (sortedTreeRec gLeaf hNode) rSub Fin.elim0,
    .comp hTR hrSub (fun j => j.elim0), fun x y => ?_, fun x => ?_⟩
  · have hy : y = ![] := funext fun j => j.elim0
    subst hy
    rw [hMain x]
    split_ifs <;> simp
  · rw [hMain x]
    by_cases hx : x ∈ A <;> simp [hx]

/-- **Completeness of `ST_FPSPACE`**: every polynomial-space computable function
`F : (Fin m → Word) → Word` belongs to `ST_FPSPACE(m; 0)`. -/
theorem FPSPACE_subset_STFPSPACE {m : ℕ} {F : (Fin m → Word) → Word}
    (hF : ComputableInPolySpace F (encPi encBits) encBits) :
    MemSTFPSPACE (m := m) (n := 0) (fun x _ => F x) := by
  obtain ⟨cL, dL, hLenB⟩ := hF.polyBounded_length.exists_le
  -- Define the two `PSPACE` predicates on `Fin (m + 1) → Word` (using index `(u 0).length - 1`).
  let Ahas : Set (Fin (m + 1) → Word) :=
    {u | (u 0).length - 1 < (F (fun i => u i.succ)).length}
  let Abit : Set (Fin (m + 1) → Word) :=
    {u | (F (fun i => u i.succ)).getD ((u 0).length - 1) false = true}
  have hTail : ComputableInPolyTime
      (fun u : Fin (m + 1) → Word => fun i : Fin m => u i.succ)
      (encPi encBits) (encPi encBits) :=
    ComputableInPolyTime.pi fun i => ComputableInPolyTime.pi_apply encBits i.succ
  have hIdx : ComputableInPolyTime
      (fun u : Fin (m + 1) → Word => (u 0).length - 1) (encPi encBits) encUnary :=
    ComputableInPolyTime.unary_sub.comp
      (((ComputableInPolyTime.encoding_length encBits).comp
        (ComputableInPolyTime.pi_apply encBits 0)).prod (.const 1))
  have hFtail : ComputableInPolySpace
      (fun u : Fin (m + 1) → Word => F (fun i => u i.succ)) (encPi encBits) encBits :=
    hF.comp (.of_polyTime hTail)
  have hAhas : Ahas ∈ Cslib.Complexity.PSPACE (encPi encBits) := by
    refine ⟨fun u => decide ((u 0).length - 1 < (F (fun i => u i.succ)).length), ?_,
      fun u => by simp [Ahas]⟩
    have hLenF : ComputableInPolySpace
        (fun u : Fin (m + 1) → Word => (F (fun i => u i.succ)).length)
        (encPi encBits) encUnary :=
      (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.encoding_length encBits)).comp hFtail
    exact (ComputableInPolySpace.of_polyTime ComputableInPolyTime.unary_lt).comp
      ((ComputableInPolySpace.of_polyTime hIdx).prod hLenF)
  have hAbit : Abit ∈ Cslib.Complexity.PSPACE (encPi encBits) := by
    refine ⟨fun u => (F (fun i => u i.succ)).getD ((u 0).length - 1) false, ?_, fun _ => Iff.rfl⟩
    have hGet : ComputableInPolyTime (fun p : Word × ℕ => p.1.getD p.2 false)
        (encPair encBits encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (.fst _ _) (.snd _ _) false
    exact (ComputableInPolySpace.of_polyTime hGet).comp (hFtail.prod (.of_polyTime hIdx))
  obtain ⟨fHas, hfHas, hHasBool, hHasSpec⟩ := PSPACE_subset_STFPSPACE hAhas
  obtain ⟨fBit, hfBit, hBitBool, hBitSpec⟩ := PSPACE_subset_STFPSPACE hAbit
  -- Assemble `F x` bit-by-bit via `SR` over `t`.
  let gBase : SortedFun (m + 1) 0 := fun _ _ => eps
  let hStep : SortedFun (m + 1) 1 := fun u y =>
    condW (fHas u ![]) (y 0) (y 0) (condW (fBit u ![]) (y 0) (s0 (y 0)) (s1 (y 0)))
  have hfHas1 : MemSTFPSPACE (m := m + 1) (n := 1) (fun u _ => fHas u ![]) := by
    have heq : (fun (u : Fin (m + 1) → Word) (_ : Fin 1 → Word) => fHas u ![]) =
        sortedComp (n := 1) fHas (fun i u _ => u i) Fin.elim0 := by
      funext u y; rw [sortedComp_eval]; congr 1; funext j; exact j.elim0
    rw [heq]
    exact .comp hfHas (fun i => .of_initial (.projNormal i)) (fun j => j.elim0)
  have hfBit1 : MemSTFPSPACE (m := m + 1) (n := 1) (fun u _ => fBit u ![]) := by
    have heq : (fun (u : Fin (m + 1) → Word) (_ : Fin 1 → Word) => fBit u ![]) =
        sortedComp (n := 1) fBit (fun i u _ => u i) Fin.elim0 := by
      funext u y; rw [sortedComp_eval]; congr 1; funext j; exact j.elim0
    rw [heq]
    exact .comp hfBit (fun i => .of_initial (.projNormal i)) (fun j => j.elim0)
  have hCond : ∀ {f0 f1 f2 f3 : SortedFun (m + 1) 1},
      MemSTFPSPACE f0 → MemSTFPSPACE f1 → MemSTFPSPACE f2 → MemSTFPSPACE f3 →
      MemSTFPSPACE (fun u y => condW (f0 u y) (f1 u y) (f2 u y) (f3 u y)) := by
    intro f0 f1 f2 f3 h0 h1 h2 h3
    have heq : (fun u y => condW (f0 u y) (f1 u y) (f2 u y) (f3 u y)) =
        sortedComp (fun (_ : Fin 0 → Word) (z : Fin 4 → Word) => condW (z 0) (z 1) (z 2) (z 3))
          Fin.elim0 ![f0, f1, f2, f3] := rfl
    rw [heq]
    refine .comp (.of_initial .cond) (fun i => i.elim0) (fun j => ?_)
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hhStep : MemSTFPSPACE hStep := by
    have hY0 : MemSTFPSPACE (m := m + 1) (n := 1) (fun _ y => y 0) := .of_initial (.projSafe 0)
    have hS0 : MemSTFPSPACE (m := m + 1) (n := 1) (fun _ y => s0 (y 0)) := by
      have heq : (fun (_ : Fin (m + 1) → Word) (y : Fin 1 → Word) => s0 (y 0)) =
          sortedComp (fun (_ : Fin 0 → Word) (z : Fin 1 → Word) => s0 (z 0))
            Fin.elim0 (fun _ => fun _ y => y 0) := rfl
      rw [heq]
      exact .comp (.of_initial .s0) (fun i => i.elim0) (fun _ => hY0)
    have hS1 : MemSTFPSPACE (m := m + 1) (n := 1) (fun _ y => s1 (y 0)) := by
      have heq : (fun (_ : Fin (m + 1) → Word) (y : Fin 1 → Word) => s1 (y 0)) =
          sortedComp (fun (_ : Fin 0 → Word) (z : Fin 1 → Word) => s1 (z 0))
            Fin.elim0 (fun _ => fun _ y => y 0) := rfl
      rw [heq]
      exact .comp (.of_initial .s1) (fun i => i.elim0) (fun _ => hY0)
    exact hCond hfHas1 hY0 hY0 (hCond hfBit1 hY0 hS0 hS1)
  have hgBase : MemSTFPSPACE gBase := by
    have heq : gBase = sortedComp (n := 0) (fun (_ : Fin 0 → Word) (_ : Fin 0 → Word) => eps)
        Fin.elim0 Fin.elim0 := rfl
    rw [heq]
    exact .comp (.of_initial .eps) (fun i => i.elim0) (fun j => j.elim0)
  have hRec : MemSTFPSPACE (sortedRec gBase hStep) := memSTFPSPACE_srec hgBase hhStep
  have hTake : ∀ (t : Word) (x : Fin m → Word),
      sortedRec gBase hStep (Fin.cons t x) ![] = (F x).take t.length := by
    intro t x
    induction t using List.reverseRecOn with
    | nil => simp [gBase, eps_eq_nil]
    | append_singleton t' b ih =>
      rw [sortedRec_append_singleton, ih]
      dsimp only [hStep]
      have hsn0 : (Fin.snoc (![] : Fin 0 → Word) ((F x).take t'.length) : Fin 1 → Word) 0 =
          (F x).take t'.length := rfl
      rw [hsn0]
      have hidx : ((Fin.cons (t' ++ [b]) x : Fin (m + 1) → Word) 0).length - 1 = t'.length := by
        simp
      have htail : (fun i : Fin m => (Fin.cons (t' ++ [b]) x : Fin (m + 1) → Word) i.succ) = x :=
        funext fun _ => rfl
      by_cases hlt : t'.length < (F x).length
      · have hmem : Fin.cons (t' ++ [b]) x ∈ Ahas := by
          change ((Fin.cons (t' ++ [b]) x : Fin (m + 1) → Word) 0).length - 1 <
            (F (fun i => (Fin.cons (t' ++ [b]) x : Fin (m + 1) → Word) i.succ)).length
          rw [hidx, htail]; exact hlt
        have hHasEq : fHas (Fin.cons (t' ++ [b]) x) ![] = [true] := (hHasSpec _).mp hmem
        rw [hHasEq]
        simp only [condW_singleton, ↓reduceIte]
        have hget : (F x).getD t'.length false = (F x)[t'.length] := by
          simp [List.getD_eq_getElem?_getD, hlt]
        have hlen : (t' ++ [b]).length = t'.length + 1 := by simp
        rw [hlen, List.take_succ_eq_append_getElem hlt]
        cases hbit : (F x)[t'.length] with
        | false =>
          have hnb : Fin.cons (t' ++ [b]) x ∉ Abit := by
            change ¬ ((F (fun i => (Fin.cons (t' ++ [b]) x : Fin (m + 1) → Word) i.succ)).getD
              (((Fin.cons (t' ++ [b]) x : Fin (m + 1) → Word) 0).length - 1) false = true)
            rw [hidx, htail, hget, hbit]
            simp
          have hBitEq : fBit (Fin.cons (t' ++ [b]) x) ![] = [false] := by
            rcases hBitBool (Fin.cons (t' ++ [b]) x) ![] with h0 | h1
            · exact h0
            · exact absurd ((hBitSpec _).mpr h1) hnb
          rw [hBitEq]; rfl
        | true =>
          have hb : Fin.cons (t' ++ [b]) x ∈ Abit := by
            change (F (fun i => (Fin.cons (t' ++ [b]) x : Fin (m + 1) → Word) i.succ)).getD
              (((Fin.cons (t' ++ [b]) x : Fin (m + 1) → Word) 0).length - 1) false = true
            rw [hidx, htail, hget, hbit]
          have hBitEq : fBit (Fin.cons (t' ++ [b]) x) ![] = [true] := (hBitSpec _).mp hb
          rw [hBitEq]; rfl
      · have hnmem : Fin.cons (t' ++ [b]) x ∉ Ahas := by
          change ¬ (((Fin.cons (t' ++ [b]) x : Fin (m + 1) → Word) 0).length - 1 <
            (F (fun i => (Fin.cons (t' ++ [b]) x : Fin (m + 1) → Word) i.succ)).length)
          rw [hidx, htail]; exact hlt
        have hHasEq : fHas (Fin.cons (t' ++ [b]) x) ![] = [false] := by
          rcases hHasBool (Fin.cons (t' ++ [b]) x) ![] with h0 | h1
          · exact h0
          · exact absurd ((hHasSpec _).mpr h1) hnmem
        rw [hHasEq]
        simp only [condW_singleton, Bool.false_eq_true, ↓reduceIte]
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by simp; omega)]
  -- Substitute a clock of length `cL * (2 * ∑ |x_i| + m + 1) ^ dL ≥ |(F x)|`.
  let boundPoly : Polynomial ℕ :=
    Polynomial.C cL * (Polynomial.C 2 * Polynomial.X + Polynomial.C (m + 1)) ^ dL
  obtain ⟨clk, hclk, hclkLen⟩ := remark4_2_poly (m := m) boundPoly
  let rSub : Fin (m + 1) → SortedFun m 0 := Fin.cons clk (fun i x _ => x i)
  have hrSub : ∀ i, MemSTFPSPACE (rSub i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · dsimp only [rSub]; rw [Fin.cons_zero]; exact STP_subset_STFPSPACE _ _ hclk
    · dsimp only [rSub]; rw [Fin.cons_succ]; exact MemSTFPSPACE.of_initial (.projNormal j)
  have hComp : MemSTFPSPACE (m := m) (n := 0)
      (sortedComp (n := 0) (sortedRec gBase hStep) rSub Fin.elim0) :=
    .comp hRec hrSub (fun j => j.elim0)
  have heq : sortedComp (n := 0) (sortedRec gBase hStep) rSub Fin.elim0 =
      fun x _ => F x := by
    funext x y
    have hy : y = ![] := funext fun j => j.elim0
    subst hy
    have hSubEq : (fun i : Fin (m + 1) => rSub i x ![]) = Fin.cons (clk x ![]) x := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    change sortedRec gBase hStep (fun i => rSub i x ![]) ![] = F x
    rw [hSubEq, hTake]
    have hLenEnc : (encPi encBits x).length = 2 * (∑ i : Fin m, (x i).length) + m := by
      rw [encPi_apply]
      have hlist : ∀ l : List Word,
          (encList encBits l).length = 2 * (l.map List.length).sum + l.length := by
        intro l
        induction l with
        | nil => simp [encList_nil]
        | cons a as ih =>
          simp only [encList_cons, encBits_apply, List.length_append, List.map_cons, List.sum_cons,
            List.length_cons, ih, length_encBits_frame_le]
          omega
      rw [hlist, List.map_ofFn, List.length_ofFn, List.sum_ofFn]
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp (Fintype.equivFin (Fin m)).symm (fun i : Fin m => (x i).length),
        Fintype.card_fin]
    have hClkGe : (F x).length ≤ (clk x ![]).length := by
      have hb := hLenB x
      simp only [encBits_apply] at hb
      rw [hclkLen x]
      simp only [boundPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X]
      rw [hLenEnc] at hb
      simpa [Nat.add_assoc] using hb
    exact List.take_of_length_le hClkGe
  exact heq ▸ hComp

/-- **Proposition 3(1) (Oitavem 2001)**: `ST_FPSPACE` characterizes `FPSPACE`. -/
theorem STFPSPACE_eq_FPSPACE (m : ℕ) :
    {F : (Fin m → Word) → Word | (fun x _ => F x) ∈ STFPSPACE m 0} =
      {F : (Fin m → Word) → Word | ComputableInPolySpace F (encPi encBits) encBits} := by
  ext F
  exact ⟨fun h => h.computableInPolySpace_normal, fun h => FPSPACE_subset_STFPSPACE h⟩

end Papers.lipics_mfcs_2021_35
