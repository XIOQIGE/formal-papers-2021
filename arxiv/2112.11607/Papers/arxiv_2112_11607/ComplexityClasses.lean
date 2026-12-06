module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Space
public import Papers.arxiv_2112_11607.ReductionEquivalence
public import Papers.arxiv_2112_11607.ReversibleSimulation

import CslibFrontier.Computability.Complexity.Classes.Oracle.Space
import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Section 3: Complexity Classes and Their Equivalences

This module formalizes Section 3 of David Eppstein, *The Complexity of Iterated Reversible
Computation* (`arXiv:2112.11607`):

* **Definition 3 (`IBClass`)**: The nine iterated-bijection functional complexity classes
  `IBClass x y` for `x ∈ {none, manyOne, turing}` and `y ∈ {bijective, invertible, reversible}`.
* **`FP_PSPACE`** and its exact equivalence with `ComputableInPolySpace` on bitstrings
  (`computableInPolySpace_iff_mem_FP_PSPACE`).
* **Observation 4 (`obs_invertible_to_reversible`)**: `IB_{T,i} = IB_{T,r}` and
  `IB_{M,i} = IB_{M,r}`.
* **Lemma 5 (`lem_reduction_equivalence`)**: `IB_{T,b} = IB_{M,b}` and `IB_{T,i} = IB_{M,i}`.
* **Observation 6 (`obs_inversion_by_iteration`)**: Every polynomial-time bijection belongs to
  `IB_{M,i}`.
* **Lemma 7 (`lem_iterated_inversion`)**: `IB_{-,b} ⊆ IB_{M,i}`.
* **Theorem 8 (`thm_6way`)**: All six classes `IB_{x,y}` for `x ∈ {M, T}` and
  `y ∈ {b, i, r}` are equal (`IB_canon`).
* **Observation 9 (`obs_fp_pspace`)**: `IB_canon ⊆ FP_PSPACE`.
* **Observation 10 (`obs_circuit_completeness`)**: The iterated reversible logic circuit evaluation
  problem `iterRevCircuitProblem` is complete for `IB_canon` under both many-one and Turing
  reductions.
-/

public section

namespace Papers.arxiv_2112_11607

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

private theorem computableInPolyTime_unary_eq :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encPair encUnary encUnary) encBool :=
  (ComputableInPolyTime.bool_and.comp
    (ComputableInPolyTime.unary_le.prod
      (ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.snd encUnary encUnary).prod
          (ComputableInPolyTime.fst encUnary encUnary))))).of_enc_eq fun p => by
    congr 1; rcases p with ⟨a, b⟩
    by_cases h : a = b
    · subst h; simp
    · simp only [h, decide_false]
      by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp_all
      omega

private theorem computableInPolyTime_binary_eq :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encPair encNat encNat) encBool :=
  (ComputableInPolyTime.bool_and.comp
    (ComputableInPolyTime.binary_le.prod
      (ComputableInPolyTime.binary_le.comp
        ((ComputableInPolyTime.snd encNat encNat).prod
          (ComputableInPolyTime.fst encNat encNat))))).of_enc_eq fun p => by
    congr 1; rcases p with ⟨a, b⟩
    by_cases h : a = b
    · subst h; simp
    · simp only [h, decide_false]
      by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp_all
      omega

/-! ### Definition 3: The nine iterated-bijection complexity classes -/

/-- The three reduction types in Definition 3 (`def:9`):
none (`-`), many-one (`M`), and Turing (`T`). -/
inductive ReductionKind where
  | none
  | manyOne
  | turing
  deriving DecidableEq, Repr

/-- The three bijection types in Definition 3 (`def:9`): bijective (`b`), invertible (`i`),
reversible (`r`). -/
inductive FunctionKind where
  | bijective
  | invertible
  | reversible
  deriving DecidableEq, Repr

/-- Predicate characterizing whether a bijection `g` belongs to the bijection class `y`. -/
@[expose] def HasFunctionKind (y : FunctionKind) (g : List Bool → List Bool) : Prop :=
  match y with
  | .bijective => IsPolyTimeBijection g
  | .invertible => IsPolyTimeInvertibleBijection g
  | .reversible => IsPolyTimeReversible g

theorem HasFunctionKind.toBijection {y : FunctionKind} {g : List Bool → List Bool}
    (hg : HasFunctionKind y g) : IsPolyTimeBijection g := by
  cases y with
  | bijective => exact hg
  | invertible => exact hg.1
  | reversible => exact hg.isPolyTimeInvertibleBijection.1

/-- **Definition 3 (`def:9`)**: The nine iterated-bijection complexity classes `IB_{x,y}`.
* `IBClass .none y` consists of functions `iterFunc g` where `g` satisfies `HasFunctionKind y g`.
* `IBClass .manyOne y` consists of functions with a polynomial-time functional many-one reduction
  to some function in `IBClass .none y`.
* `IBClass .turing y` consists of functions with a polynomial-time functional Turing reduction
  to some function in `IBClass .none y`. -/
@[expose] def IBClass (x : ReductionKind) (y : FunctionKind) : Set (List Bool → List Bool) :=
  let base : Set (List Bool → List Bool) := { F | ∃ g, HasFunctionKind y g ∧ F = iterFunc g }
  match x with
  | .none => base
  | .manyOne => { F | ∃ G ∈ base, PolyTimeManyOneFuncRed F G }
  | .turing => { F | ∃ G ∈ base, PolyTimeTuringFuncRed F G }

/-- Canonical representative of the six equivalent classes of Theorem 8 (`thm:6way`). -/
@[expose] def IB_canon : Set (List Bool → List Bool) :=
  IBClass .manyOne .reversible

/-- `FP^PSPACE`: functional problems on bitstrings computable in polynomial time with access to a
`PSPACE` oracle language. -/
@[expose] def FP_PSPACE : Set (List Bool → List Bool) :=
  { f | ∃ A : Set (List Bool), A ∈ PSPACE encBits ∧
      ComputableInPolyTimeWithOracle A f encBits encBits }

/-! ### Characterization of `FP^PSPACE` via `ComputableInPolySpace` -/

/-- A function `f : List Bool → List Bool` is computable in polynomial space (with polynomially
bounded output) if and only if `f ∈ FP_PSPACE`. -/
theorem computableInPolySpace_iff_mem_FP_PSPACE {f : List Bool → List Bool} :
    ComputableInPolySpace f encBits encBits ↔ f ∈ FP_PSPACE := by
  constructor
  · intro hf
    obtain ⟨c, d, hlen⟩ := hf.polyBounded_length.exists_le
    let bound (x : List Bool) : ℕ := c * (x.length + 1) ^ d
    let D := Decoder.pair Decoder.bits (Decoder.pair Decoder.unary Decoder.bool)
    let qDec (w : List Bool) : Bool :=
      let q := D.decode w
      if q.2.2 then decide (q.2.1 < (f q.1).length) else (f q.1).getD q.2.1 false
    let A : Set (List Bool) := { w | qDec w = true }
    have hA_ps : A ∈ PSPACE encBits := by
      have hD : ComputableInPolyTime D.decode encBits
          (encPair encBits (encPair encUnary encBool)) := D.computableInPolyTime
      have hfq : ComputableInPolySpace (fun w => f (D.decode w).1) encBits encBits :=
        hf.comp (.of_polyTime ((ComputableInPolyTime.fst _ _).comp hD))
      have hiq : ComputableInPolyTime (fun w => (D.decode w).2.1) encBits encUnary :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hD)
      have htag : ComputableInPolyTime (fun w => (D.decode w).2.2) encBits encBool :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hD)
      have hlt : ComputableInPolySpace
          (fun w => decide ((D.decode w).2.1 < (f (D.decode w).1).length)) encBits encBool :=
        (ComputableInPolySpace.of_polyTime ComputableInPolyTime.unary_lt).comp
          ((ComputableInPolySpace.of_polyTime hiq).prod
            ((ComputableInPolySpace.of_polyTime ComputableInPolyTime.length_bits).comp hfq))
      have hget : ComputableInPolySpace
          (fun w => (f (D.decode w).1).getD (D.decode w).2.1 false) encBits encBool :=
        (ComputableInPolySpace.of_polyTime
          (ComputableInPolyTime.bitsGetDWithInput (.fst encBits encUnary)
            (.snd encBits encUnary) false)).comp
          (hfq.prod (.of_polyTime hiq))
      have hqDec : ComputableInPolySpace qDec encBits encBool :=
        ComputableInPolySpace.ite (.of_polyTime htag) hlt hget
      exact ⟨qDec, hqDec, fun _ => Iff.rfl⟩
    refine ⟨A, hA_ps, ?_⟩
    let req (x : List Bool) (j : ℕ) : List Bool :=
      if j < bound x then encPair encBits (encPair encUnary encBool) (x, j, true)
      else encPair encBits (encPair encUnary encBool) (x, j - bound x, false)
    let count (x : List Bool) : ℕ := 2 * bound x
    have hbound_pt : ComputableInPolyTime bound encBits encUnary :=
      ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
        ComputableInPolyTime.length_bits).of_enc_eq fun x => by simp [bound]
    have hcount_pt : ComputableInPolyTime count encBits encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const (encOut := encUnary) 2).prod hbound_pt)
    have hreq_pt : ComputableInPolyTime (fun p : List Bool × ℕ => req p.1 p.2)
        (encPair encBits encUnary) encBits := by
      let E := encPair encBits encUnary
      have hx : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) E encBits := .fst _ _
      have hj : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) E encUnary := .snd _ _
      have hb : ComputableInPolyTime (fun p : List Bool × ℕ => bound p.1) E encUnary :=
        hbound_pt.comp hx
      have hlt := ComputableInPolyTime.unary_lt.comp (hj.prod hb)
      have h1 : ComputableInPolyTime
          (fun p : List Bool × ℕ => encPair encBits (encPair encUnary encBool) (p.1, p.2, true))
          E encBits :=
        (ComputableInPolyTime.of_eq (f := encPair encBits (encPair encUnary encBool))
          (encOut := encBits) fun _ => rfl).comp
          (hx.prod (hj.prod (ComputableInPolyTime.const (encOut := encBool) true)))
      have h2 : ComputableInPolyTime
          (fun p : List Bool × ℕ =>
            encPair encBits (encPair encUnary encBool) (p.1, p.2 - bound p.1, false))
          E encBits :=
        (ComputableInPolyTime.of_eq (f := encPair encBits (encPair encUnary encBool))
          (encOut := encBits) fun _ => rfl).comp
          (hx.prod ((ComputableInPolyTime.unary_sub.comp (hj.prod hb)).prod
            (ComputableInPolyTime.const (encOut := encBool) false)))
      exact (ComputableInPolyTime.ite hlt h1 h2).of_enc_eq fun p => by
        by_cases h : p.2 < bound p.1 <;> simp [req, h]
    let post (x : List Bool) (out : List Bool) : List Bool :=
      (out.drop (bound x)).take ((out.take (bound x)).count true)
    have hpost_pt : ComputableInPolyTime (fun p : List Bool × List Bool => post p.1 p.2)
        (encPair encBits encBits) encBits := by
      let E := encPair encBits encBits
      have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) E encBits := .fst _ _
      have ho : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) E encBits := .snd _ _
      have hb : ComputableInPolyTime (fun p : List Bool × List Bool => bound p.1) E encUnary :=
        hbound_pt.comp hx
      have hcnt : ComputableInPolyTime
          (fun p : List Bool × List Bool => (p.2.take (bound p.1)).count true) E encUnary :=
        ComputableInPolyTime.bitsCountWithInput (ComputableInPolyTime.bitsTakeWithInput ho hb)
          (ComputableInPolyTime.const (encOut := encBool) true)
      exact ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput ho hb) hcnt
    refine ⟨fun x => post x <$> readBitsProgram req count x, ?_, fun x => ?_⟩
    · simpa only [OracleComp.interpret_map] using
        (isOraclePPTOn_readBitsProgram hreq_pt hcount_pt).map_with hpost_pt
    · rw [OracleComp.interpret_map, interpret_readBitsProgram]
      set out := List.ofFn fun j : Fin (count x) => decide (req x j ∈ A)
      have hout_len : out.length = 2 * bound x := by simp [out, count]
      have hfx_le : (f x).length ≤ bound x := by
        simpa [bound, encBits_apply] using hlen x
      have htake : out.take (bound x) =
          List.ofFn fun i : Fin (bound x) => decide (i.val < (f x).length) := by
        refine List.ext_getElem (by simp [hout_len]; omega) fun i hi₁ hi₂ => ?_
        have hi : i < bound x := by simpa using hi₂
        simp only [List.getElem_take, out, List.getElem_ofFn, req, hi, ↓reduceIte, A,
          Set.mem_ofPred_eq, qDec, D.decode_enc]
        simp
      have hcount_eq : (out.take (bound x)).count true = (f x).length := by
        rw [htake]
        have haux : ∀ m k, k ≤ m →
            (List.ofFn fun i : Fin m => decide (i.val < k)).count true = k := by
          intro m k hk
          induction m generalizing k with
          | zero =>
            have : k = 0 := by omega
            subst this; simp
          | succ m ih =>
            rw [List.ofFn_succ_last, List.count_append, List.count_singleton]
            by_cases hkm : k ≤ m
            · have hlt : ¬ (m < k) := by omega
              simp [hlt, ih k hkm]
            · have hkeq : k = m + 1 := by omega
              subst hkeq
              have hcongr : (List.ofFn fun i : Fin m => decide (i.castSucc.val < m + 1)) =
                  List.ofFn fun i : Fin m => decide (i.val < m) := by
                refine List.ext_getElem (by simp) fun j hj₁ _ => ?_
                have hj : j < m := by simpa using hj₁
                simp only [List.getElem_ofFn, Fin.val_castSucc]
                simp [hj, show j < m + 1 by omega]
              rw [hcongr, ih m le_rfl]
              simp
        exact haux (bound x) (f x).length hfx_le
      have hdrop : out.drop (bound x) =
          List.ofFn fun i : Fin (bound x) => (f x).getD i.val false := by
        refine List.ext_getElem (by simp [hout_len]; omega) fun i hi₁ hi₂ => ?_
        have hi : i < bound x := by simpa using hi₂
        have hnot : ¬ (bound x + i < bound x) := by omega
        simp only [List.getElem_drop, out, List.getElem_ofFn, req, hnot, ↓reduceIte,
          Nat.add_sub_cancel_left, A, Set.mem_ofPred_eq, qDec, D.decode_enc, Bool.false_eq_true]
        simp
      simp only [Functor.map, post]
      refine (show ∀ l : List Bool, l = out →
          (l.drop (bound x)).take ((l.take (bound x)).count true) = f x from by
        rintro _ rfl
        rw [hcount_eq, hdrop]
        refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
        simp [List.getD_eq_getElem?_getD, hi₂]) _ ?_
      refine List.ext_getElem (by simp [out]) fun i hi₁ hi₂ => ?_
      simp [out]
  · rintro ⟨A, hA, hf⟩
    obtain ⟨_, S, hS, hO⟩ := hf.exists_computableInO hA
    exact ComputableInPolySpace.of_inSpace hS (ComputableInSpace.of_inO hO)

/-! ### Basic inclusions among the nine classes -/

theorem IBClass_none_subset_manyOne (y : FunctionKind) :
    IBClass .none y ⊆ IBClass .manyOne y :=
  fun _ hF => ⟨_, hF, PolyTimeManyOneFuncRed.refl _⟩

theorem IBClass_manyOne_subset_turing (y : FunctionKind) :
    IBClass .manyOne y ⊆ IBClass .turing y := by
  rintro F ⟨G, ⟨g, hg, rfl⟩, hred⟩
  exact ⟨iterFunc g, ⟨g, hg, rfl⟩,
    PolyTimeTuringFuncRed.of_manyOne_iterFunc hg.toBijection.1.1 hred⟩

theorem IBClass_reversible_subset_invertible (x : ReductionKind) :
    IBClass x .reversible ⊆ IBClass x .invertible := by
  cases x with
  | none =>
    rintro F ⟨g, hg, rfl⟩
    exact ⟨g, hg.isPolyTimeInvertibleBijection, rfl⟩
  | manyOne =>
    rintro F ⟨G, ⟨g, hg, rfl⟩, hred⟩
    exact ⟨iterFunc g, ⟨g, hg.isPolyTimeInvertibleBijection, rfl⟩, hred⟩
  | turing =>
    rintro F ⟨G, ⟨g, hg, rfl⟩, hred⟩
    exact ⟨iterFunc g, ⟨g, hg.isPolyTimeInvertibleBijection, rfl⟩, hred⟩

theorem IBClass_invertible_subset_bijective (x : ReductionKind) :
    IBClass x .invertible ⊆ IBClass x .bijective := by
  cases x with
  | none =>
    rintro F ⟨g, hg, rfl⟩
    exact ⟨g, hg.1, rfl⟩
  | manyOne =>
    rintro F ⟨G, ⟨g, hg, rfl⟩, hred⟩
    exact ⟨iterFunc g, ⟨g, hg.1, rfl⟩, hred⟩
  | turing =>
    rintro F ⟨G, ⟨g, hg, rfl⟩, hred⟩
    exact ⟨iterFunc g, ⟨g, hg.1, rfl⟩, hred⟩

/-! ### Observation 4 (`obs:invertible-to-reversible`) -/

private theorem iterFunc_invertible_manyOne_reversible {g : List Bool → List Bool}
    (hg : IsPolyTimeInvertibleBijection g) :
    ∃ g' : List Bool → List Bool, IsPolyTimeReversible g' ∧
      PolyTimeManyOneFuncRed (iterFunc g) (iterFunc g') := by
  obtain ⟨p, g', hg'_rev, hpad⟩ := lem_invertible_to_reversible hg
  refine ⟨g', hg'_rev, ?_⟩
  have hpad_iter : ∀ n (s : List Bool),
      g'^[n] (pad (p.eval s.length) s) = pad (p.eval s.length) (g^[n] s) := by
    intro n s
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      have hlen : (g^[n] s).length = s.length := length_iterate_of_len_eq hg.1.1.1 n s
      simpa [hlen] using hpad (g^[n] s)
  -- Recover original length `k` from `L = p.eval k + k`? No, `p` might not be monotone!
  -- Wait: use `padSentinel`? No, `g'` operates on `pad (p.eval k) s` directly!
  -- To unpad from `g'^[n] (pad (p.eval k) s) = pad (p.eval k) (g^[n] s)` without knowing `k`,
  -- simply find the smallest `k ≤ u.length` with `p.eval k + k = u.length`?
  -- WAIT: `p` is a `Polynomial ℕ`, so `p.eval` IS monotone on `ℕ`, hence `k ↦ p.eval k + k` IS
  -- strictly monotone on `ℕ`!
  have hp_mono : ∀ {a b : ℕ}, a ≤ b → p.eval a ≤ p.eval b := by
    intro a b hab
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
  have hstrict : StrictMono (fun k => p.eval k + k) := fun a b hab => by
    dsimp only; have := hp_mono (Nat.le_of_lt hab); omega
  let findK (m : ℕ) : ℕ :=
    ((List.range (m + 1)).filter fun k => decide (p.eval k + k = m)).headD 0
  have hfindK_spec : ∀ k, findK (p.eval k + k) = k := by
    intro k
    set m := p.eval k + k
    have hmem : ∀ k', k' ∈ (List.range (m + 1)).filter (fun k' => decide (p.eval k' + k' = m)) ↔
        k' = k := by
      intro k'
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun ⟨_, heq⟩ => hstrict.injective heq, fun h => h ▸ ⟨by omega, rfl⟩⟩
    cases hf : (List.range (m + 1)).filter (fun k' => decide (p.eval k' + k' = m)) with
    | nil => exact False.elim (by simpa [hf] using (hmem k).mpr rfl)
    | cons a tl =>
      have ha : a = k := (hmem a).mp (by simp [hf])
      subst ha
      dsimp only [findK]; rw [hf]; rfl
  let r₂ (w : List Bool) : List Bool :=
    let q := decodeIterInput w
    encPair encNat encBits (q.1, pad (p.eval q.2.length) q.2)
  let r₁ (u : List Bool) : List Bool :=
    u.drop (p.eval (findK u.length))
  have hr₂_pt : ComputableInPolyTime r₂ encBits encBits := by
    have h1 := computableInPolyTime_decodeIterInput_fst
    have h2 := computableInPolyTime_decodeIterInput_snd
    have hp := (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.length_bits.comp h2)
    have hpad_pt : ComputableInPolyTime (fun w => pad (p.eval (decodeIterInput w).2.length)
        (decodeIterInput w).2) encBits encBits :=
      ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hp) h2
    exact (ComputableInPolyTime.of_eq (f := encPair encNat encBits) (encOut := encBits)
      fun _ => rfl).comp (h1.prod hpad_pt)
  have hr₁_pt : ComputableInPolyTime r₁ encBits encBits := by
    have hrg : ComputableInPolyTime (fun m : ℕ => List.range (m + 1)) encUnary (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.id' : ComputableInPolyTime id encUnary encUnary).prod
            (ComputableInPolyTime.const (encOut := encUnary) 1)))
    have hpred : ComputableInPolyTime (fun q : ℕ × ℕ => decide (p.eval q.2 + q.2 = q.1))
        (encPair encUnary encUnary) encBool :=
      computableInPolyTime_unary_eq.comp
        ((ComputableInPolyTime.unary_add.comp
          (((ComputableInPolyTime.unary_eval p).comp (.snd _ _)).prod (.snd _ _))).prod (.fst _ _))
    have hfind : ComputableInPolyTime findK encUnary encUnary :=
      (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp
        (ComputableInPolyTime.filterWithInput hrg hpred)
    exact ComputableInPolyTime.bitsDropWithInput .id'
      ((ComputableInPolyTime.unary_eval p).comp (hfind.comp ComputableInPolyTime.length_bits))
  refine ⟨r₁, r₂, hr₁_pt, hr₂_pt, fun w => ?_⟩
  simp only [r₂, iterFunc_encPair, hpad_iter]
  have hlen : (pad (p.eval (decodeIterInput w).2.length)
      (g^[(decodeIterInput w).1] (decodeIterInput w).2)).length =
      p.eval (decodeIterInput w).2.length + (decodeIterInput w).2.length := by
    rw [length_pad, length_iterate_of_len_eq hg.1.1.1]
  dsimp only [r₁]
  rw [hlen, hfindK_spec, pad_def, List.drop_left' (List.length_replicate ..)]
  rfl

/-- **Observation 4 (`obs:invertible-to-reversible`)**:
`IB_{T,i} = IB_{T,r}` and `IB_{M,i} = IB_{M,r}`. -/
theorem obs_invertible_to_reversible :
    IBClass .turing .invertible = IBClass .turing .reversible ∧
    IBClass .manyOne .invertible = IBClass .manyOne .reversible := by
  have hm : IBClass .manyOne .invertible = IBClass .manyOne .reversible := by
    refine Set.Subset.antisymm ?_ (IBClass_reversible_subset_invertible .manyOne)
    rintro F ⟨G, ⟨g, hg, rfl⟩, hred⟩
    obtain ⟨g', hg', hgg'⟩ := iterFunc_invertible_manyOne_reversible hg
    exact ⟨iterFunc g', ⟨g', hg', rfl⟩, hred.trans hgg'⟩
  have ht : IBClass .turing .invertible = IBClass .turing .reversible := by
    refine Set.Subset.antisymm ?_ (IBClass_reversible_subset_invertible .turing)
    rintro F ⟨G, ⟨g, hg, rfl⟩, hred⟩
    obtain ⟨g', hg', hgg'⟩ := iterFunc_invertible_manyOne_reversible hg
    exact ⟨iterFunc g', ⟨g', hg', rfl⟩,
      hred.trans (PolyTimeTuringFuncRed.of_manyOne_iterFunc hg'.1.1 hgg')⟩
  exact ⟨ht, hm⟩

/-! ### Lemma 5 (`lem:reduction-equivalence`) -/

/-- **Lemma 5 (`lem:reduction-equivalence`)**:
`IB_{T,b} = IB_{M,b}` and `IB_{T,i} = IB_{M,i}`. -/
theorem lem_reduction_equivalence :
    IBClass .turing .bijective = IBClass .manyOne .bijective ∧
    IBClass .turing .invertible = IBClass .manyOne .invertible := by
  constructor
  · refine Set.Subset.antisymm ?_ (IBClass_manyOne_subset_turing .bijective)
    rintro F ⟨G, ⟨g, hg, rfl⟩, hred⟩
    obtain ⟨h, hh, _, hfh⟩ := lem_reduction_equivalence_core hg hred
    exact ⟨iterFunc h, ⟨h, hh, rfl⟩, hfh⟩
  · refine Set.Subset.antisymm ?_ (IBClass_manyOne_subset_turing .invertible)
    rintro F ⟨G, ⟨g, hg, rfl⟩, hred⟩
    obtain ⟨h, _, hh_inv, hfh⟩ := lem_reduction_equivalence_core hg.1 hred
    exact ⟨iterFunc h, ⟨h, hh_inv hg, rfl⟩, hfh⟩

/-! ### Observation 6 (`obs:inversion-by-iteration`) -/

/-- **Observation 6 (`obs:inversion-by-iteration`)**:
Every polynomial-time bijection belongs to `IB_{M,i}`. -/
theorem obs_inversion_by_iteration {f : List Bool → List Bool} (hf : IsPolyTimeBijection f) :
    f ∈ IBClass .manyOne .invertible := by
  rcases hf with ⟨⟨hf_len, _⟩, hf_pt⟩
  let g (w : List Bool) : List Bool :=
    if w.length % 3 = 0 then
      let k := w.length / 3
      let x := w.take k
      let a := (w.drop k).take k
      let b := w.drop (2 * k)
      x ++ incBits a ++ if decide (a = x) then xorBits b (f x) else b
    else w
  let ginv (w : List Bool) : List Bool :=
    if w.length % 3 = 0 then
      let k := w.length / 3
      let x := w.take k
      let a' := decBits ((w.drop k).take k)
      let b := w.drop (2 * k)
      x ++ a' ++ if decide (a' = x) then xorBits b (f x) else b
    else w
  have hg_len : ∀ w, (g w).length = w.length := by
    intro w
    dsimp only [g]
    by_cases h3 : w.length % 3 = 0
    · simp only [h3, ↓reduceIte]
      set k := w.length / 3
      have hk : 3 * k = w.length := by omega
      have hx : (w.take k).length = k := by simp; omega
      have ha : ((w.drop k).take k).length = k := by simp; omega
      have hb : (w.drop (2 * k)).length = k := by simp; omega
      have hfx : (f (w.take k)).length = k := by rw [hf_len, hx]
      simp only [List.length_append, hx, length_incBits, ha]
      split_ifs <;> simp [length_xorBits (hb.trans hfx.symm), hb] <;> omega
    · simp [h3]
  have hginv_len : ∀ w, (ginv w).length = w.length := by
    intro w
    dsimp only [ginv]
    by_cases h3 : w.length % 3 = 0
    · simp only [h3, ↓reduceIte]
      set k := w.length / 3
      have hk : 3 * k = w.length := by omega
      have hx : (w.take k).length = k := by simp; omega
      have ha : ((w.drop k).take k).length = k := by simp; omega
      have hb : (w.drop (2 * k)).length = k := by simp; omega
      have hfx : (f (w.take k)).length = k := by rw [hf_len, hx]
      simp only [List.length_append, hx, length_decBits, ha]
      split_ifs <;> simp [length_xorBits (hb.trans hfx.symm), hb] <;> omega
    · simp [h3]
  have htriple : ∀ (x a b : List Bool), x.length = a.length → a.length = b.length →
      (x ++ a ++ b).take x.length = x ∧
      ((x ++ a ++ b).drop x.length).take x.length = a ∧
      (x ++ a ++ b).drop (2 * x.length) = b := by
    intro x a b hxa hab
    refine ⟨?_, ?_, ?_⟩
    · rw [List.append_assoc, List.take_left]
    · rw [List.append_assoc, List.drop_left, hxa, List.take_left]
    · rw [show 2 * x.length = (x ++ a).length by simp [hxa]; omega, List.drop_left]
  have hleft : Function.LeftInverse ginv g := by
    intro w
    dsimp only [ginv]
    rw [hg_len w]
    by_cases h3 : w.length % 3 = 0
    · simp only [h3, ↓reduceIte]
      have hgw : g w =
        w.take (w.length / 3) ++ incBits ((w.drop (w.length / 3)).take (w.length / 3)) ++
          if decide ((w.drop (w.length / 3)).take (w.length / 3) = w.take (w.length / 3)) then
            xorBits (w.drop (2 * (w.length / 3))) (f (w.take (w.length / 3)))
          else w.drop (2 * (w.length / 3)) := by simp [g, h3]
      rw [hgw]
      set k := w.length / 3
      have hk : 3 * k = w.length := by omega
      set x := w.take k; set a := (w.drop k).take k; set b := w.drop (2 * k)
      have hx : x.length = k := by simp [x]; omega
      have ha : a.length = k := by simp [a]; omega
      have hb : b.length = k := by simp [b]; omega
      have hfx : (f x).length = k := by rw [hf_len, hx]
      have hblen : (if decide (a = x) then xorBits b (f x) else b).length = k := by
        split_ifs <;> simp [length_xorBits (hb.trans hfx.symm), hb]
      obtain ⟨ht1, ht2, ht3⟩ := htriple x (incBits a)
        (if decide (a = x) then xorBits b (f x) else b)
        (by rw [hx, length_incBits, ha]) (by rw [length_incBits, ha, hblen])
      rw [hx] at ht1 ht2 ht3
      rw [ht1, ht2, ht3, decBits_incBits]
      have hcancel : (if decide (a = x) then
          xorBits (if decide (a = x) then xorBits b (f x) else b) (f x)
          else if decide (a = x) then xorBits b (f x) else b) = b := by
        split_ifs with hax
        · exact xorBits_xorBits_right (hb.trans hfx.symm)
        · rfl
      rw [hcancel]
      have hrecon : x ++ a ++ b = w := by
        dsimp only [x, a, b]
        have h1 : w.take k ++ w.drop k = w := List.take_append_drop k w
        have h2 : (w.drop k).take k ++ (w.drop k).drop k = w.drop k :=
          List.take_append_drop k (w.drop k)
        have h3' : (w.drop k).drop k = w.drop (2 * k) := by
          rw [List.drop_drop, show k + k = 2 * k by omega]
        rw [List.append_assoc, ← h3', h2, h1]
      exact hrecon
    · simp [g, h3]
  have hright : Function.RightInverse ginv g := by
    intro w
    dsimp only [g]
    rw [hginv_len w]
    by_cases h3 : w.length % 3 = 0
    · simp only [h3, ↓reduceIte]
      have hgw : ginv w =
        w.take (w.length / 3) ++ decBits ((w.drop (w.length / 3)).take (w.length / 3)) ++
          if decide (decBits ((w.drop (w.length / 3)).take (w.length / 3)) =
            w.take (w.length / 3)) then
            xorBits (w.drop (2 * (w.length / 3))) (f (w.take (w.length / 3)))
          else w.drop (2 * (w.length / 3)) := by simp [ginv, h3]
      rw [hgw]
      set k := w.length / 3
      have hk : 3 * k = w.length := by omega
      set x := w.take k; set a := (w.drop k).take k; set b := w.drop (2 * k)
      have hx : x.length = k := by simp [x]; omega
      have ha : a.length = k := by simp [a]; omega
      have hb : b.length = k := by simp [b]; omega
      have hfx : (f x).length = k := by rw [hf_len, hx]
      have hblen : (if decide (decBits a = x) then xorBits b (f x) else b).length = k := by
        split_ifs <;> simp [length_xorBits (hb.trans hfx.symm), hb]
      obtain ⟨ht1, ht2, ht3⟩ := htriple x (decBits a)
        (if decide (decBits a = x) then xorBits b (f x) else b)
        (by rw [hx, length_decBits, ha]) (by rw [length_decBits, ha, hblen])
      rw [hx] at ht1 ht2 ht3
      rw [ht1, ht2, ht3, incBits_decBits]
      have hcancel : (if decide (decBits a = x) then
          xorBits (if decide (decBits a = x) then xorBits b (f x) else b) (f x)
          else if decide (decBits a = x) then xorBits b (f x) else b) = b := by
        split_ifs
        · exact xorBits_xorBits_right (hb.trans hfx.symm)
        · rfl
      rw [hcancel]
      dsimp only [x, a, b]
      have h1 : w.take k ++ w.drop k = w := List.take_append_drop k w
      have h2 : (w.drop k).take k ++ (w.drop k).drop k = w.drop k :=
        List.take_append_drop k (w.drop k)
      have h3' : (w.drop k).drop k = w.drop (2 * k) := by
        rw [List.drop_drop, show k + k = 2 * k by omega]
      rw [List.append_assoc, ← h3', h2, h1]
    · simp [ginv, h3]
  have hdiv3 : ComputableInPolyTime (fun w : List Bool => w.length / 3) encBits encUnary :=
    ComputableInPolyTime.unary_div.comp
      (ComputableInPolyTime.length_bits.prod (ComputableInPolyTime.const (encOut := encUnary) 3))
  have hmod3 : ComputableInPolyTime (fun w : List Bool => decide (w.length % 3 = 0))
      encBits encBool :=
    computableInPolyTime_unary_eq.comp
      ((ComputableInPolyTime.unary_mod.comp
        (ComputableInPolyTime.length_bits.prod
          (ComputableInPolyTime.const (encOut := encUnary) 3))).prod
        (ComputableInPolyTime.const (encOut := encUnary) 0))
  have hx_pt := ComputableInPolyTime.bitsTakeWithInput .id' hdiv3
  have ha_pt := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput .id' hdiv3) hdiv3
  have hb_pt := ComputableInPolyTime.bitsDropWithInput .id'
    (ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encOut := encUnary) 2).prod hdiv3))
  have hg_pt : ComputableInPolyTime g encBits encBits :=
    (ComputableInPolyTime.ite hmod3
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend hx_pt (computableInPolyTime_incBits.comp ha_pt))
        (ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' ha_pt hx_pt)
          (computableInPolyTime_xorBits.comp (hb_pt.prod (hf_pt.comp hx_pt))) hb_pt))
      .id').of_enc_eq fun w => by by_cases h : w.length % 3 = 0 <;> simp [g, h]
  have hginv_pt : ComputableInPolyTime ginv encBits encBits := by
    have ha'_pt := computableInPolyTime_decBits.comp ha_pt
    exact (ComputableInPolyTime.ite hmod3
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend hx_pt ha'_pt)
        (ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' ha'_pt hx_pt)
          (computableInPolyTime_xorBits.comp (hb_pt.prod (hf_pt.comp hx_pt))) hb_pt))
      .id').of_enc_eq fun w => by by_cases h : w.length % 3 = 0 <;> simp [ginv, h]
  have hg_inv : IsPolyTimeInvertibleBijection g :=
    ⟨⟨⟨hg_len, Function.bijective_iff_has_inverse.mpr ⟨ginv, hleft, hright⟩⟩, hg_pt⟩,
      ginv, hleft, hright, hginv_pt⟩
  -- Build many-one reduction to `iterFunc g`
  let r₂ (x : List Bool) : List Bool :=
    encPair encNat encBits (ofBits (List.replicate x.length false ++ [true]),
      x ++ List.replicate (2 * x.length) false)
  let r₁ (u : List Bool) : List Bool := u.drop (2 * (u.length / 3))
  have hr₂_pt : ComputableInPolyTime r₂ encBits encBits := by
    have hpow : ComputableInPolyTime
        (fun x : List Bool => ofBits (List.replicate x.length false ++ [true])) encBits encNat :=
      ComputableInPolyTime.bitsToNat.comp
        (ComputableInPolyTime.bitsAppend
          ((ComputableInPolyTime.bitsReplicate false).comp ComputableInPolyTime.length_bits)
          (ComputableInPolyTime.const (encOut := encBits) [true]))
    have hst : ComputableInPolyTime
        (fun x : List Bool => x ++ List.replicate (2 * x.length) false) encBits encBits :=
      ComputableInPolyTime.bitsAppend .id'
        ((ComputableInPolyTime.bitsReplicate false).comp
          (ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const (encOut := encUnary) 2).prod
              ComputableInPolyTime.length_bits)))
    exact (ComputableInPolyTime.of_eq (f := encPair encNat encBits) (encOut := encBits)
      fun _ => rfl).comp (hpow.prod hst)
  have hr₁_pt : ComputableInPolyTime r₁ encBits encBits := hb_pt
  refine ⟨iterFunc g, ⟨g, hg_inv, rfl⟩, r₁, r₂, hr₁_pt, hr₂_pt, fun x => ?_⟩
  set k := x.length
  have hsteps : ofBits (List.replicate k false ++ [true]) = 2 ^ k := by
    rw [ofBits_replicate_false_append]; simp [ofBits]
  have hiter : ∀ t ≤ 2 ^ k,
      g^[t] (x ++ List.replicate (2 * k) false) =
        x ++ Cslib.BitString.lowBits k t ++
          if ofBits x < t then f x else List.replicate k false := by
    intro t ht
    induction t with
    | zero =>
      simp only [Function.iterate_zero, id_eq, lowBits_zero_eq_replicate, Nat.not_lt_zero,
        ↓reduceIte, List.append_assoc, ← List.replicate_add]
      congr 2; omega
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      set a := Cslib.BitString.lowBits k t
      set b := if ofBits x < t then f x else List.replicate k false
      have ha : a.length = k := Cslib.BitString.length_lowBits k t
      have hb : b.length = k := by dsimp [b]; split_ifs <;> simp [hf_len, k]
      have hlen3 : (x ++ a ++ b).length = 3 * k := by simp [ha, hb, k]; omega
      have hmod : (x ++ a ++ b).length % 3 = 0 := by rw [hlen3]; omega
      have hdiv : (x ++ a ++ b).length / 3 = k := by rw [hlen3]; omega
      obtain ⟨ht1, ht2, ht3⟩ := htriple x a b (by simp [k, ha]) (by rw [ha, hb])
      simp only [g, hmod, ↓reduceIte, hdiv, show k = x.length from rfl, ht1, ht2, ht3]
      rw [show incBits a = Cslib.BitString.lowBits k (t + 1) from incBits_lowBits k t]
      congr 1
      by_cases hax : a = x
      · have hval : ofBits x = t := by
          have := congrArg ofBits hax
          rw [ofBits_lowBits_mod, Nat.mod_eq_of_lt (by omega)] at this
          exact this.symm
        have hlt1 : ¬ (ofBits x < t) := by omega
        have hlt2 : ofBits x < t + 1 := by omega
        simp only [hax, decide_true, ↓reduceIte, b, hlt1, hlt2]
        simpa [hf_len, k] using xorBits_zero_left (u := f x)
      · have hne : ofBits x ≠ t := by
          intro heq
          apply hax
          exact eq_of_ofBits_eq_of_length_eq (by rw [ha]) (by
            rw [ofBits_lowBits_mod, Nat.mod_eq_of_lt (by omega), heq])
        have hiff : ofBits x < t + 1 ↔ ofBits x < t := by omega
        simp [hax, b, hiff]; rfl
  simp only [r₂, iterFunc_encPair]
  rw [show x.length = k from rfl, hsteps, hiter (2 ^ k) le_rfl]
  simp only [show ofBits x < 2 ^ k from ofBits_lt_two_pow x, ↓reduceIte]
  have hlen3 : (x ++ Cslib.BitString.lowBits k (2 ^ k) ++ f x).length = 3 * k := by
    simp [Cslib.BitString.length_lowBits, hf_len, k]; omega
  simp only [r₁, hlen3, show 3 * k / 3 = k by omega]
  have hpref : (x ++ Cslib.BitString.lowBits k (2 ^ k)).length = 2 * k := by
    simp [Cslib.BitString.length_lowBits, k]; omega
  rw [← hpref, List.drop_left]

/-! ### Lemma 7 (`lem:iterated-inversion`) -/

section Lemma7

private def l7Body (f : List Bool → List Bool) (k : ℕ) (w : List Bool) : List Bool :=
  let c2 := w.take (k + 2)
  let a := (w.drop (k + 2)).take k
  let b := (w.drop (2 * k + 2)).take k
  let c := w.drop (3 * k + 2)
  let t := ofBits c2
  let bound := ofBits (List.replicate k false ++ [true]) + 2
  if t = 0 then
    c2 ++ a ++ xorBits b (f a) ++ c
  else if t = 1 then
    c2 ++ xorBits a b ++ b ++ c
  else if t < bound then
    c2 ++ (if decide (f c = b) then xorBits a c else a) ++ b ++ incBits c
  else if t = bound then
    c2 ++ a ++ xorBits b a ++ c
  else w

private def l7BodyInv (f : List Bool → List Bool) (k : ℕ) (w : List Bool) : List Bool :=
  let c2 := w.take (k + 2)
  let a := (w.drop (k + 2)).take k
  let b := (w.drop (2 * k + 2)).take k
  let c := w.drop (3 * k + 2)
  let t := ofBits c2
  let bound := ofBits (List.replicate k false ++ [true]) + 2
  if t = 0 then
    c2 ++ a ++ xorBits b (f a) ++ c
  else if t = 1 then
    c2 ++ xorBits a b ++ b ++ c
  else if t < bound then
    let c' := decBits c
    c2 ++ (if decide (f c' = b) then xorBits a c' else a) ++ b ++ c'
  else if t = bound then
    c2 ++ a ++ xorBits b a ++ c
  else w

private def l7Step (f : List Bool → List Bool) (w : List Bool) : List Bool :=
  if 2 ≤ w.length ∧ (w.length - 2) % 4 = 0 then
    let k := (w.length - 2) / 4
    let u := l7Body f k w
    incBits (u.take (k + 2)) ++ u.drop (k + 2)
  else w

private def l7StepInv (f : List Bool → List Bool) (w : List Bool) : List Bool :=
  if 2 ≤ w.length ∧ (w.length - 2) % 4 = 0 then
    let k := (w.length - 2) / 4
    let u := decBits (w.take (k + 2)) ++ w.drop (k + 2)
    l7BodyInv f k u
  else w

private theorem l7_quad_slices {k : ℕ} {c2 a b c : List Bool}
    (hc2 : c2.length = k + 2) (ha : a.length = k) (hb : b.length = k) (hc : c.length = k) :
    (c2 ++ a ++ b ++ c).length = 4 * k + 2 ∧
    (c2 ++ a ++ b ++ c).take (k + 2) = c2 ∧
    ((c2 ++ a ++ b ++ c).drop (k + 2)).take k = a ∧
    ((c2 ++ a ++ b ++ c).drop (2 * k + 2)).take k = b ∧
    (c2 ++ a ++ b ++ c).drop (3 * k + 2) = c := by
  refine ⟨by simp [hc2, ha, hb, hc]; omega, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.append_assoc, ← hc2, List.take_left]
  · rw [List.append_assoc, List.append_assoc, ← hc2, List.drop_left, ← ha, List.take_left]
  · rw [List.append_assoc, show 2 * k + 2 = (c2 ++ a).length by simp [hc2, ha]; omega,
      List.drop_left, ← hb, List.take_left]
  · rw [show 3 * k + 2 = (c2 ++ a ++ b).length by simp [hc2, ha, hb]; omega, List.drop_left]

private theorem l7_recon {k : ℕ} {w : List Bool} :
    w.take (k + 2) ++ (w.drop (k + 2)).take k ++ (w.drop (2 * k + 2)).take k ++
      w.drop (3 * k + 2) = w := by
  have h1 := List.take_append_drop (k + 2) w
  have h2 := List.take_append_drop k (w.drop (k + 2))
  have h3 := List.take_append_drop k (w.drop (2 * k + 2))
  have hd1 : (w.drop (k + 2)).drop k = w.drop (2 * k + 2) := by
    rw [List.drop_drop, show k + 2 + k = 2 * k + 2 by omega]
  have hd2 : (w.drop (2 * k + 2)).drop k = w.drop (3 * k + 2) := by
    rw [List.drop_drop, show 2 * k + 2 + k = 3 * k + 2 by omega]
  rw [List.append_assoc, List.append_assoc, ← hd2, h3, ← hd1, h2, h1]

private theorem length_l7Body {f : List Bool → List Bool} (hf_len : ∀ x, (f x).length = x.length)
    {k : ℕ} {w : List Bool} (hw : w.length = 4 * k + 2) :
    (l7Body f k w).length = w.length := by
  unfold l7Body; dsimp only
  have hc2 : (w.take (k + 2)).length = k + 2 := by simp; omega
  have ha : ((w.drop (k + 2)).take k).length = k := by simp; omega
  have hb : ((w.drop (2 * k + 2)).take k).length = k := by simp; omega
  have hc : (w.drop (3 * k + 2)).length = k := by simp; omega
  have hfa : (f ((w.drop (k + 2)).take k)).length = k := by rw [hf_len, ha]
  split_ifs
  · simp [hc2, ha, length_xorBits (hb.trans hfa.symm), hb, hc, hw]; omega
  · simp [hc2, length_xorBits (ha.trans hb.symm), ha, hb, hc, hw]; omega
  · simp [hc2, length_xorBits (ha.trans hc.symm), ha, hb, hc, hw]; omega
  · simp [hc2, ha, hb, hc, hw]; omega
  · simp [hc2, ha, length_xorBits (hb.trans ha.symm), hb, hc, hw]; omega
  · rfl

private theorem length_l7BodyInv {f : List Bool → List Bool}
    (hf_len : ∀ x, (f x).length = x.length) {k : ℕ} {w : List Bool} (hw : w.length = 4 * k + 2) :
    (l7BodyInv f k w).length = w.length := by
  unfold l7BodyInv; dsimp only
  have hc2 : (w.take (k + 2)).length = k + 2 := by simp; omega
  have ha : ((w.drop (k + 2)).take k).length = k := by simp; omega
  have hb : ((w.drop (2 * k + 2)).take k).length = k := by simp; omega
  have hc : (w.drop (3 * k + 2)).length = k := by simp; omega
  have hfa : (f ((w.drop (k + 2)).take k)).length = k := by rw [hf_len, ha]
  split_ifs
  · simp [hc2, ha, length_xorBits (hb.trans hfa.symm), hb, hc, hw]; omega
  · simp [hc2, length_xorBits (ha.trans hb.symm), ha, hb, hc, hw]; omega
  · simp [hc2, length_xorBits (ha.trans (by rw [length_decBits, hc])), ha, hb, hc, hw]; omega
  · simp [hc2, ha, hb, hc, hw]; omega
  · simp [hc2, ha, length_xorBits (hb.trans ha.symm), hb, hc, hw]; omega
  · rfl

private theorem l7Body_quad {f : List Bool → List Bool} {k : ℕ}
    {c2 a b c : List Bool} (hc2 : c2.length = k + 2) (ha : a.length = k)
    (hb : b.length = k) (hc : c.length = k) :
    l7Body f k (c2 ++ a ++ b ++ c) =
      if ofBits c2 = 0 then c2 ++ a ++ xorBits b (f a) ++ c
      else if ofBits c2 = 1 then c2 ++ xorBits a b ++ b ++ c
      else if ofBits c2 < ofBits (List.replicate k false ++ [true]) + 2 then
        c2 ++ (if decide (f c = b) then xorBits a c else a) ++ b ++ incBits c
      else if ofBits c2 = ofBits (List.replicate k false ++ [true]) + 2 then
        c2 ++ a ++ xorBits b a ++ c
      else c2 ++ a ++ b ++ c := by
  obtain ⟨_, s1, s2, s3, s4⟩ := l7_quad_slices hc2 ha hb hc
  unfold l7Body; dsimp +zetaHave only
  rw [s1, s2, s3, s4]

private theorem l7BodyInv_quad {f : List Bool → List Bool} {k : ℕ}
    {c2 a b c : List Bool} (hc2 : c2.length = k + 2) (ha : a.length = k)
    (hb : b.length = k) (hc : c.length = k) :
    l7BodyInv f k (c2 ++ a ++ b ++ c) =
      if ofBits c2 = 0 then c2 ++ a ++ xorBits b (f a) ++ c
      else if ofBits c2 = 1 then c2 ++ xorBits a b ++ b ++ c
      else if ofBits c2 < ofBits (List.replicate k false ++ [true]) + 2 then
        c2 ++ (if decide (f (decBits c) = b) then xorBits a (decBits c) else a) ++ b ++ decBits c
      else if ofBits c2 = ofBits (List.replicate k false ++ [true]) + 2 then
        c2 ++ a ++ xorBits b a ++ c
      else c2 ++ a ++ b ++ c := by
  obtain ⟨_, s1, s2, s3, s4⟩ := l7_quad_slices hc2 ha hb hc
  unfold l7BodyInv; dsimp +zetaHave only
  rw [s1, s2, s3, s4]

private theorem l7BodyInv_l7Body {f : List Bool → List Bool}
    (hf_len : ∀ x, (f x).length = x.length) {k : ℕ} {w : List Bool} (hw : w.length = 4 * k + 2) :
    l7BodyInv f k (l7Body f k w) = w := by
  set c2 := w.take (k + 2)
  set a := (w.drop (k + 2)).take k
  set b := (w.drop (2 * k + 2)).take k
  set c := w.drop (3 * k + 2)
  have hc2 : c2.length = k + 2 := by simp [c2]; omega
  have ha : a.length = k := by simp [a]; omega
  have hb : b.length = k := by simp [b]; omega
  have hc : c.length = k := by simp [c]; omega
  have hfa : (f a).length = k := by rw [hf_len, ha]
  have hrec : c2 ++ a ++ b ++ c = w := l7_recon
  rw [← hrec, l7Body_quad hc2 ha hb hc]
  split_ifs with h0 h1 hlt hcond heq
  · rw [l7BodyInv_quad hc2 ha (length_xorBits (hb.trans hfa.symm) |>.trans hb) hc]
    simp [h0, xorBits_xorBits_right (hb.trans hfa.symm)]
  · rw [l7BodyInv_quad hc2 (length_xorBits (ha.trans hb.symm) |>.trans ha) hb hc]
    simp [h1, xorBits_xorBits_right (ha.trans hb.symm)]
  · rw [l7BodyInv_quad hc2 (length_xorBits (ha.trans hc.symm) |>.trans ha) hb
      (by rw [length_incBits, hc])]
    simp [h0, h1, hlt, decBits_incBits, hcond, xorBits_xorBits_right (ha.trans hc.symm)]
  · rw [l7BodyInv_quad hc2 ha hb (by rw [length_incBits, hc])]
    simp [h0, h1, hlt, decBits_incBits, hcond]
  · rw [l7BodyInv_quad hc2 ha (length_xorBits (hb.trans ha.symm) |>.trans hb) hc]
    simp [heq, xorBits_xorBits_right (hb.trans ha.symm)]
  · rw [l7BodyInv_quad hc2 ha hb hc]
    simp [h0, h1, hlt, heq]

private theorem l7Body_l7BodyInv {f : List Bool → List Bool}
    (hf_len : ∀ x, (f x).length = x.length) {k : ℕ} {w : List Bool} (hw : w.length = 4 * k + 2) :
    l7Body f k (l7BodyInv f k w) = w := by
  set c2 := w.take (k + 2)
  set a := (w.drop (k + 2)).take k
  set b := (w.drop (2 * k + 2)).take k
  set c := w.drop (3 * k + 2)
  have hc2 : c2.length = k + 2 := by simp [c2]; omega
  have ha : a.length = k := by simp [a]; omega
  have hb : b.length = k := by simp [b]; omega
  have hc : c.length = k := by simp [c]; omega
  have hfa : (f a).length = k := by rw [hf_len, ha]
  have hrec : c2 ++ a ++ b ++ c = w := l7_recon
  rw [← hrec, l7BodyInv_quad hc2 ha hb hc]
  split_ifs with h0 h1 hlt hcond heq
  · rw [l7Body_quad hc2 ha (length_xorBits (hb.trans hfa.symm) |>.trans hb) hc]
    simp [h0, xorBits_xorBits_right (hb.trans hfa.symm)]
  · rw [l7Body_quad hc2 (length_xorBits (ha.trans hb.symm) |>.trans ha) hb hc]
    simp [h1, xorBits_xorBits_right (ha.trans hb.symm)]
  · rw [l7Body_quad hc2 (length_xorBits (ha.trans (by rw [length_decBits, hc])) |>.trans ha) hb
      (by rw [length_decBits, hc])]
    simp [h0, h1, hlt, hcond, incBits_decBits,
      xorBits_xorBits_right (ha.trans (by rw [length_decBits, hc]))]
  · rw [l7Body_quad hc2 ha hb (by rw [length_decBits, hc])]
    simp [h0, h1, hlt, hcond, incBits_decBits]
  · rw [l7Body_quad hc2 ha (length_xorBits (hb.trans ha.symm) |>.trans hb) hc]
    simp [heq, xorBits_xorBits_right (hb.trans ha.symm)]
  · rw [l7Body_quad hc2 ha hb hc]
    simp [h0, h1, hlt, heq]

private theorem l7Step_bijective {f : List Bool → List Bool}
    (hf_len : ∀ x, (f x).length = x.length) :
    (∀ w, (l7Step f w).length = w.length) ∧
    Function.LeftInverse (l7StepInv f) (l7Step f) ∧
    Function.RightInverse (l7StepInv f) (l7Step f) := by
  have hlen : ∀ w, (l7Step f w).length = w.length := fun w => by
    unfold l7Step
    split_ifs with h
    · set k := (w.length - 2) / 4
      have hw : w.length = 4 * k + 2 := by omega
      have hb := length_l7Body hf_len hw
      simp [hb]; omega
    · rfl
  have hlenI : ∀ w, (l7StepInv f w).length = w.length := fun w => by
    unfold l7StepInv
    split_ifs with h
    · set k := (w.length - 2) / 4
      have hw : w.length = 4 * k + 2 := by omega
      have hu : (decBits (w.take (k + 2)) ++ w.drop (k + 2)).length = 4 * k + 2 := by simp; omega
      rw [length_l7BodyInv hf_len hu, hu, hw]
    · rfl
  refine ⟨hlen, fun w => ?_, fun w => ?_⟩
  · unfold l7StepInv
    rw [hlen w]
    by_cases h : 2 ≤ w.length ∧ (w.length - 2) % 4 = 0
    · simp only [h, and_self, ↓reduceIte]
      set k := (w.length - 2) / 4
      have hw : w.length = 4 * k + 2 := by omega
      have hs : l7Step f w =
          incBits ((l7Body f k w).take (k + 2)) ++ (l7Body f k w).drop (k + 2) := by
        simp [l7Step, h, k]
      rw [hs]
      have hb := length_l7Body hf_len hw
      have ht : (incBits ((l7Body f k w).take (k + 2))).length = k + 2 := by
        rw [length_incBits, List.length_take_of_le (by omega)]
      rw [List.take_left' ht, List.drop_left' ht, decBits_incBits, List.take_append_drop]
      exact l7BodyInv_l7Body hf_len hw
    · simp [l7Step, h]
  · unfold l7Step
    rw [hlenI w]
    by_cases h : 2 ≤ w.length ∧ (w.length - 2) % 4 = 0
    · simp only [h, and_self, ↓reduceIte]
      set k := (w.length - 2) / 4
      have hw : w.length = 4 * k + 2 := by omega
      have hs : l7StepInv f w = l7BodyInv f k (decBits (w.take (k + 2)) ++ w.drop (k + 2)) := by
        simp [l7StepInv, h, k]
      rw [hs]
      have hu : (decBits (w.take (k + 2)) ++ w.drop (k + 2)).length = 4 * k + 2 := by simp; omega
      rw [l7Body_l7BodyInv hf_len hu]
      have ht : (decBits (w.take (k + 2))).length = k + 2 := by
        rw [length_decBits, List.length_take_of_le (by omega)]
      rw [List.take_left' ht, List.drop_left' ht, incBits_decBits, List.take_append_drop]
    · simp [l7StepInv, h]

private theorem computableInPolyTime_l7Step {f : List Bool → List Bool}
    (hf_len : ∀ x, (f x).length = x.length)
    (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (l7Step f) encBits encBits ∧
    ComputableInPolyTime (l7StepInv f) encBits encBits := by
  have hcond : ComputableInPolyTime
      (fun w : List Bool => decide (2 ≤ w.length) && decide ((w.length - 2) % 4 = 0))
      encBits encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.const (encOut := encUnary) 2).prod
          ComputableInPolyTime.length_bits)).prod
        (computableInPolyTime_unary_eq.comp
          ((ComputableInPolyTime.unary_mod.comp
            ((ComputableInPolyTime.unary_sub.comp
              (ComputableInPolyTime.length_bits.prod
                (ComputableInPolyTime.const (encOut := encUnary) 2))).prod
              (ComputableInPolyTime.const (encOut := encUnary) 4))).prod
            (ComputableInPolyTime.const (encOut := encUnary) 0))))
  have hk : ComputableInPolyTime (fun w : List Bool => (w.length - 2) / 4) encBits encUnary :=
    ComputableInPolyTime.unary_div.comp
      ((ComputableInPolyTime.unary_sub.comp
        (ComputableInPolyTime.length_bits.prod
          (ComputableInPolyTime.const (encOut := encUnary) 2))).prod
        (ComputableInPolyTime.const (encOut := encUnary) 4))
  have hk2 := ComputableInPolyTime.unary_add.comp
    (hk.prod (ComputableInPolyTime.const (encOut := encUnary) 2))
  have h2k2 := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encOut := encUnary) 2).prod hk)).prod
      (ComputableInPolyTime.const (encOut := encUnary) 2))
  have h3k2 := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encOut := encUnary) 3).prod hk)).prod
      (ComputableInPolyTime.const (encOut := encUnary) 2))
  have hbody_gen : ∀ (inv : Bool),
      ComputableInPolyTime
        (fun w : List Bool => if inv then l7BodyInv f ((w.length - 2) / 4) w
          else l7Body f ((w.length - 2) / 4) w) encBits encBits := by
    intro inv
    have hc2 := ComputableInPolyTime.bitsTakeWithInput .id' hk2
    have ha := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput .id' hk2) hk
    have hb := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput .id' h2k2) hk
    have hc := ComputableInPolyTime.bitsDropWithInput .id' h3k2
    have ht := ComputableInPolyTime.bitsToNat.comp hc2
    have hbd : ComputableInPolyTime
        (fun w : List Bool => ofBits (List.replicate ((w.length - 2) / 4) false ++ [true]) + 2)
        encBits encNat :=
      ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.bitsToNat.comp
          (ComputableInPolyTime.bitsAppend
            ((ComputableInPolyTime.bitsReplicate false).comp hk)
            (ComputableInPolyTime.const (encOut := encBits) [true]))).prod
          (ComputableInPolyTime.const (encOut := encNat) 2))
    have ht0 := computableInPolyTime_binary_eq.comp
      (ht.prod (ComputableInPolyTime.const (encOut := encNat) 0))
    have ht1 := computableInPolyTime_binary_eq.comp
      (ht.prod (ComputableInPolyTime.const (encOut := encNat) 1))
    have htlt := ComputableInPolyTime.binary_lt' ht hbd
    have hteq := computableInPolyTime_binary_eq.comp (ht.prod hbd)
    have hbr0 := ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hc2 ha)
        (computableInPolyTime_xorBits.comp (hb.prod (hf.comp ha)))) hc
    have hbr1 := ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend hc2 (computableInPolyTime_xorBits.comp (ha.prod hb))) hb)
      hc
    have hbrEnd := ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hc2 ha)
        (computableInPolyTime_xorBits.comp (hb.prod ha))) hc
    cases inv
    · have hbrMid := ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsAppend hc2
            (ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' (hf.comp hc) hb)
              (computableInPolyTime_xorBits.comp (ha.prod hc)) ha)) hb)
        (computableInPolyTime_incBits.comp hc)
      exact (ComputableInPolyTime.ite ht0 hbr0
        (ComputableInPolyTime.ite ht1 hbr1
          (ComputableInPolyTime.ite htlt hbrMid
            (ComputableInPolyTime.ite hteq hbrEnd .id')))).of_enc_eq fun w => by
        simp [l7Body]
    · let hc' := computableInPolyTime_decBits.comp hc
      have hbrMid := ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsAppend hc2
            (ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' (hf.comp hc') hb)
              (computableInPolyTime_xorBits.comp (ha.prod hc')) ha)) hb) hc'
      exact (ComputableInPolyTime.ite ht0 hbr0
        (ComputableInPolyTime.ite ht1 hbr1
          (ComputableInPolyTime.ite htlt hbrMid
            (ComputableInPolyTime.ite hteq hbrEnd .id')))).of_enc_eq fun w => by
        simp [l7BodyInv]
  have hbody := (hbody_gen false).of_enc_eq fun _ => rfl
  have hbodyInv := (hbody_gen true).of_enc_eq fun _ => rfl
  have hincHead : ComputableInPolyTime
      (fun u : List Bool => incBits (u.take ((u.length - 2) / 4 + 2)) ++
        u.drop ((u.length - 2) / 4 + 2)) encBits encBits :=
    ComputableInPolyTime.bitsAppend
      (computableInPolyTime_incBits.comp (ComputableInPolyTime.bitsTakeWithInput .id' hk2))
      (ComputableInPolyTime.bitsDropWithInput .id' hk2)
  have hdecHead : ComputableInPolyTime
      (fun w : List Bool => decBits (w.take ((w.length - 2) / 4 + 2)) ++
        w.drop ((w.length - 2) / 4 + 2)) encBits encBits :=
    ComputableInPolyTime.bitsAppend
      (computableInPolyTime_decBits.comp (ComputableInPolyTime.bitsTakeWithInput .id' hk2))
      (ComputableInPolyTime.bitsDropWithInput .id' hk2)
  have hstep_pt : ComputableInPolyTime (l7Step f) encBits encBits :=
    (ComputableInPolyTime.ite hcond (hincHead.comp hbody) .id').of_enc_eq fun w => by
      by_cases h : 2 ≤ w.length ∧ (w.length - 2) % 4 = 0
      · have hw : w.length = 4 * ((w.length - 2) / 4) + 2 := by omega
        have hb : (l7Body f ((w.length - 2) / 4) w).length = w.length := length_l7Body hf_len hw
        simp [l7Step, h, hb]
      · simp [l7Step, h]
  have hstepInv_pt : ComputableInPolyTime (l7StepInv f) encBits encBits :=
    (ComputableInPolyTime.ite hcond (hbodyInv.comp hdecHead) .id').of_enc_eq fun w => by
      by_cases h : 2 ≤ w.length ∧ (w.length - 2) % 4 = 0
      · have hd : (decBits (w.take ((w.length - 2) / 4 + 2)) ++
            w.drop ((w.length - 2) / 4 + 2)).length = w.length := by simp; omega
        simp [l7StepInv, h, hd]
      · simp [l7StepInv, h]
  exact ⟨hstep_pt, hstepInv_pt⟩

private theorem l7Step_block {f : List Bool → List Bool}
    (hf_len : ∀ x, (f x).length = x.length) (hf_inj : Function.Injective f)
    (a₀ : List Bool) :
    (l7Step f)^[2 ^ (a₀.length + 2)]
      (List.replicate (a₀.length + 2) false ++ a₀ ++
        List.replicate a₀.length false ++ List.replicate a₀.length false) =
      List.replicate (a₀.length + 2) false ++ f a₀ ++
        List.replicate a₀.length false ++ List.replicate a₀.length false := by
  set k := a₀.length
  set M := 2 ^ (k + 2)
  have hbd_eq : ofBits (List.replicate k false ++ [true]) = 2 ^ k := by
    rw [ofBits_replicate_false_append]; simp [ofBits]
  have hpow_lt : 2 ^ k + 2 < M := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : M = 4 * 2 ^ k := by dsimp [M]; ring
    omega
  have hfa_len : (f a₀).length = k := hf_len a₀
  have hxor_len : (xorBits a₀ (f a₀)).length = k :=
    length_xorBits (show a₀.length = (f a₀).length by rw [hfa_len])
  have hinv : ∀ t ≤ M,
      (l7Step f)^[t]
        (List.replicate (k + 2) false ++ a₀ ++ List.replicate k false ++ List.replicate k false) =
      Cslib.BitString.lowBits (k + 2) t ++
        (if t = 0 then a₀
         else if t = 1 then a₀
         else if t ≤ 2 + ofBits a₀ then xorBits a₀ (f a₀)
         else f a₀) ++
        (if t = 0 then List.replicate k false
         else if t ≤ 2 ^ k + 2 then f a₀
         else List.replicate k false) ++
        (if t ≤ 2 then List.replicate k false
         else if t ≤ 2 ^ k + 2 then Cslib.BitString.lowBits k (t - 2)
         else List.replicate k false) := by
    intro t ht
    induction t with
    | zero => simp [lowBits_zero_eq_replicate]
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      set c2 := Cslib.BitString.lowBits (k + 2) t
      set a := if t = 0 then a₀ else if t = 1 then a₀
        else if t ≤ 2 + ofBits a₀ then xorBits a₀ (f a₀) else f a₀
      set b := if t = 0 then List.replicate k false else if t ≤ 2 ^ k + 2 then f a₀
        else List.replicate k false
      set c := if t ≤ 2 then List.replicate k false
        else if t ≤ 2 ^ k + 2 then Cslib.BitString.lowBits k (t - 2)
        else List.replicate k false
      have hc2 : c2.length = k + 2 := Cslib.BitString.length_lowBits _ _
      have ha : a.length = k := by dsimp [a]; split_ifs <;> simp [k, hfa_len, hxor_len]
      have hb : b.length = k := by dsimp [b]; split_ifs <;> simp [hfa_len]
      have hc : c.length = k := by
        dsimp [c]; split_ifs <;> simp [Cslib.BitString.length_lowBits]
      have htot := (l7_quad_slices hc2 ha hb hc).1
      have hcond : 2 ≤ (c2 ++ a ++ b ++ c).length ∧ ((c2 ++ a ++ b ++ c).length - 2) % 4 = 0 := by
        rw [htot]; omega
      have hk_rec : ((c2 ++ a ++ b ++ c).length - 2) / 4 = k := by rw [htot]; omega
      have hof : ofBits c2 = t := by
        rw [ofBits_lowBits_mod, Nat.mod_eq_of_lt (by omega)]
      have ha0_lt : ofBits a₀ < 2 ^ k := ofBits_lt_two_pow a₀
      have hstep_quad : ∀ a' b' c' : List Bool,
          l7Body f k (c2 ++ a ++ b ++ c) = c2 ++ a' ++ b' ++ c' →
          l7Step f (c2 ++ a ++ b ++ c) =
            Cslib.BitString.lowBits (k + 2) (t + 1) ++ a' ++ b' ++ c' := by
        intro a' b' c' hbeq
        unfold l7Step; dsimp +zetaHave only
        simp only [hcond, and_self, ↓reduceIte, hk_rec, hbeq]
        rw [List.append_assoc, List.append_assoc, List.take_left' hc2, List.drop_left' hc2,
          incBits_lowBits (k + 2) t]
        simp only [List.append_assoc]
      by_cases ht0 : t = 0
      · subst ht0
        have ha0 : a = a₀ := rfl
        have hb0 : b = List.replicate k false := rfl
        have hc0 : c = List.replicate k false := rfl
        have hbody : l7Body f k (c2 ++ a ++ b ++ c) =
          c2 ++ a₀ ++ f a₀ ++ List.replicate k false := by
          rw [l7Body_quad hc2 ha hb hc]
          simp only [hof, ↓reduceIte, ha0, hb0, hc0]
          congr 2; rw [← hfa_len, xorBits_zero_left]
        rw [hstep_quad _ _ _ hbody]
        simp
      · by_cases ht1 : t = 1
        · subst ht1
          have ha1 : a = a₀ := rfl
          have hb1 : b = f a₀ := by simp [b]
          have hc1 : c = List.replicate k false := rfl
          have hbody : l7Body f k (c2 ++ a ++ b ++ c) =
              c2 ++ xorBits a₀ (f a₀) ++ f a₀ ++ List.replicate k false := by
            rw [l7Body_quad hc2 ha hb hc]
            simp only [hof, one_ne_zero, ↓reduceIte, ha1, hb1, hc1]
          rw [hstep_quad _ _ _ hbody]
          simp
        · by_cases htmid : t < 2 ^ k + 2
          · have hbM : b = f a₀ := by
              have hle : t ≤ 2 ^ k + 2 := by omega
              simp [b, ht0, hle]
            have hcM : c = Cslib.BitString.lowBits k (t - 2) := by
              by_cases ht2 : t = 2
              · subst ht2; simp [c, lowBits_zero_eq_replicate]
              · have hgt : ¬ (t ≤ 2) := by omega
                have hle : t ≤ 2 ^ k + 2 := by omega
                simp [c, hgt, hle]
            have hc_inc : incBits c = Cslib.BitString.lowBits k (t + 1 - 2) := by
              rw [hcM, incBits_lowBits, show t - 2 + 1 = t + 1 - 2 by omega]
            have hfc_iff : f c = b ↔ t = 2 + ofBits a₀ := by
              rw [hbM, hf_inj.eq_iff, hcM]
              constructor
              · intro heq
                have := congrArg ofBits heq
                rw [ofBits_lowBits_mod, Nat.mod_eq_of_lt (by omega)] at this
                omega
              · intro hteq
                exact eq_of_ofBits_eq_of_length_eq (Cslib.BitString.length_lowBits k _) (by
                  rw [ofBits_lowBits_mod, Nat.mod_eq_of_lt (by omega)]; omega)
            have hbody : l7Body f k (c2 ++ a ++ b ++ c) =
                c2 ++ (if t + 1 ≤ 2 + ofBits a₀ then xorBits a₀ (f a₀) else f a₀) ++
                  f a₀ ++ Cslib.BitString.lowBits k (t + 1 - 2) := by
              rw [l7Body_quad hc2 ha hb hc]
              simp only [hof, hbd_eq, ht0, ht1, htmid, ↓reduceIte, hbM, hc_inc]
              congr 2
              congr 1
              by_cases hhit : t = 2 + ofBits a₀
              · have hfc : f c = f a₀ := by rw [← hbM]; exact hfc_iff.mpr hhit
                have ha_cur : a = xorBits a₀ (f a₀) := by
                  simp [a, hhit, show 2 + ofBits a₀ ≠ 1 by omega]
                have hc_eq : c = a₀ := hf_inj hfc
                have hnot : ¬ (t + 1 ≤ 2 + ofBits a₀) := by omega
                simp only [hc_eq, decide_true, ↓reduceIte, ha_cur, hnot]
                have hcomm : xorBits (xorBits a₀ (f a₀)) a₀ = f a₀ := by
                  refine List.ext_getElem (by simp [xorBits_def, hfa_len, k]) fun i hi₁ hi₂ => ?_
                  simp only [xorBits_def, List.getElem_zipWith]
                  cases a₀[i] <;> cases (f a₀)[i] <;> rfl
                exact hcomm
              · have hfc : ¬ (f c = f a₀) := fun h => hhit (hfc_iff.mp (by rwa [hbM]))
                have hiff : t + 1 ≤ 2 + ofBits a₀ ↔ t ≤ 2 + ofBits a₀ := by omega
                simp [hfc, a, ht0, ht1, hiff]
            rw [hstep_quad _ _ _ hbody]
            have ht1_2 : ¬ (t + 1 ≤ 2) := by omega
            have ht1_le : t + 1 ≤ 2 ^ k + 2 := by omega
            simp [ht1_2, ht1_le, ht0]
          · by_cases hteq : t = 2 ^ k + 2
            · subst hteq
              have hlt_a : ¬ (2 ^ k + 2 ≤ 2 + ofBits a₀) := by omega
              have haE : a = f a₀ := by
                have h1 : 2 ^ k + 2 ≠ 1 := by omega
                simp [a, h1, hlt_a]
              have hbE : b = f a₀ := by simp [b]
              have hcE : c = List.replicate k false := by
                have h2 : ¬ (2 ^ k + 2 ≤ 2) := by have := Nat.one_le_two_pow (n := k); omega
                simp [c, h2, lowBits_two_pow]
              have hbody : l7Body f k (c2 ++ a ++ b ++ c) =
                  c2 ++ f a₀ ++ List.replicate k false ++ List.replicate k false := by
                have h0 : 2 ^ k + 2 ≠ 0 := by omega
                have h1 : 2 ^ k + 2 ≠ 1 := by omega
                have hlt : ¬ (2 ^ k + 2 < 2 ^ k + 2) := lt_irrefl _
                rw [l7Body_quad hc2 ha hb hc]
                simp only [hof, hbd_eq, h0, h1, hlt, ↓reduceIte, haE, hbE, hcE, xorBits_self,
                  hfa_len]
              rw [hstep_quad _ _ _ hbody]
              have h2' : ¬ (2 ^ k + 2 + 1 ≤ 2) := by omega
              have h3' : ¬ (2 ^ k + 2 + 1 ≤ 2 + ofBits a₀) := by omega
              have h4' : ¬ (2 ^ k + 2 + 1 ≤ 2 ^ k + 2) := by omega
              simp [h2', h3', h4']
            · have hgt : 2 ^ k + 2 < t := by omega
              have hlt_a : ¬ (t ≤ 2 + ofBits a₀) := by omega
              have hle_b : ¬ (t ≤ 2 ^ k + 2) := by omega
              have h2 : ¬ (t ≤ 2) := by omega
              have haF : a = f a₀ := by simp [a, ht0, ht1, hlt_a]
              have hbF : b = List.replicate k false := by simp [b, ht0, hle_b]
              have hcF : c = List.replicate k false := by simp [c, h2, hle_b]
              have hbody : l7Body f k (c2 ++ a ++ b ++ c) = c2 ++ a ++ b ++ c := by
                rw [l7Body_quad hc2 ha hb hc]
                simp only [hof, hbd_eq, ht0, ht1, htmid, hteq, ↓reduceIte]
              rw [hstep_quad _ _ _ hbody, haF, hbF, hcF]
              have h2' : ¬ (t + 1 ≤ 2) := by omega
              have h3' : ¬ (t + 1 ≤ 2 + ofBits a₀) := by omega
              have h4' : ¬ (t + 1 ≤ 2 ^ k + 2) := by omega
              simp [h2', h3', h4', ht0]
  have hM := hinv M le_rfl
  rw [lowBits_two_pow] at hM
  have ha0_lt : ofBits a₀ < 2 ^ k := ofBits_lt_two_pow a₀
  have hM0 : M ≠ 0 := by omega
  have hM1 : M ≠ 1 := by omega
  have hM2 : ¬ (M ≤ 2) := by omega
  have hM3 : ¬ (M ≤ 2 + ofBits a₀) := by omega
  have hM4 : ¬ (M ≤ 2 ^ k + 2) := by omega
  simpa [hM0, hM1, hM2, hM3, hM4] using hM

end Lemma7

/-- **Lemma 7 (`lem:iterated-inversion`)**:
`IB_{-,b} ⊆ IB_{M,i}`. -/
theorem lem_iterated_inversion :
    IBClass .none .bijective ⊆ IBClass .manyOne .invertible := by
  rintro F ⟨f, ⟨⟨hf_len, hf_bij⟩, hf_pt⟩, rfl⟩
  obtain ⟨hg_len, hleft, hright⟩ := l7Step_bijective hf_len
  obtain ⟨hg_pt, hginv_pt⟩ := computableInPolyTime_l7Step hf_len hf_pt
  have hg_inv : IsPolyTimeInvertibleBijection (l7Step f) :=
    ⟨⟨⟨hg_len, Function.bijective_iff_has_inverse.mpr ⟨l7StepInv f, hleft, hright⟩⟩, hg_pt⟩,
      l7StepInv f, hleft, hright, hginv_pt⟩
  let r₂ (w : List Bool) : List Bool :=
    let q := decodeIterInput w
    let k := q.2.length
    encPair encNat encBits (ofBits (List.replicate (k + 2) false ++ encNat q.1),
      List.replicate (k + 2) false ++ q.2 ++ List.replicate k false ++ List.replicate k false)
  let r₁ (u : List Bool) : List Bool :=
    let k := (u.length - 2) / 4
    (u.drop (k + 2)).take k
  have hr₂_pt : ComputableInPolyTime r₂ encBits encBits := by
    have hq1 := computableInPolyTime_decodeIterInput_fst
    have hq2 := computableInPolyTime_decodeIterInput_snd
    have hk := ComputableInPolyTime.length_bits.comp hq2
    have hk2 := ComputableInPolyTime.unary_add.comp
      (hk.prod (ComputableInPolyTime.const (encOut := encUnary) 2))
    have hsteps : ComputableInPolyTime
        (fun w => ofBits (List.replicate ((decodeIterInput w).2.length + 2) false ++
          encNat (decodeIterInput w).1)) encBits encNat :=
      ComputableInPolyTime.bitsToNat.comp
        (ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hk2)
          ((ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ => rfl).comp hq1))
    have hst : ComputableInPolyTime
        (fun w => List.replicate ((decodeIterInput w).2.length + 2) false ++
          (decodeIterInput w).2 ++ List.replicate (decodeIterInput w).2.length false ++
          List.replicate (decodeIterInput w).2.length false) encBits encBits :=
      ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsAppend
            ((ComputableInPolyTime.bitsReplicate false).comp hk2) hq2)
          ((ComputableInPolyTime.bitsReplicate false).comp hk))
        ((ComputableInPolyTime.bitsReplicate false).comp hk)
    exact (ComputableInPolyTime.of_eq (f := encPair encNat encBits) (encOut := encBits)
      fun _ => rfl).comp (hsteps.prod hst)
  have hr₁_pt : ComputableInPolyTime r₁ encBits encBits := by
    have hk : ComputableInPolyTime (fun u : List Bool => (u.length - 2) / 4) encBits encUnary :=
      ComputableInPolyTime.unary_div.comp
        ((ComputableInPolyTime.unary_sub.comp
          (ComputableInPolyTime.length_bits.prod
            (ComputableInPolyTime.const (encOut := encUnary) 2))).prod
          (ComputableInPolyTime.const (encOut := encUnary) 4))
    have hk2 := ComputableInPolyTime.unary_add.comp
      (hk.prod (ComputableInPolyTime.const (encOut := encUnary) 2))
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput .id' hk2) hk
  refine ⟨iterFunc (l7Step f), ⟨l7Step f, hg_inv, rfl⟩, r₁, r₂, hr₁_pt, hr₂_pt, fun w => ?_⟩
  set n := (decodeIterInput w).1
  set s := (decodeIterInput w).2
  set k := s.length
  have hsteps : ofBits (List.replicate (k + 2) false ++ encNat n) = n * 2 ^ (k + 2) := by
    rw [ofBits_replicate_false_append, ofBits_encNat, Nat.mul_comm]
  have hiter_n : ∀ m,
      (l7Step f)^[m * 2 ^ (k + 2)]
        (List.replicate (k + 2) false ++ s ++ List.replicate k false ++ List.replicate k false) =
      List.replicate (k + 2) false ++ f^[m] s ++
        List.replicate k false ++ List.replicate k false := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_mul, one_mul, Nat.add_comm (m * _), Function.iterate_add_apply, ih,
        Function.iterate_succ_apply']
      have hlen : (f^[m] s).length = k := length_iterate_of_len_eq hf_len m s
      simpa [hlen] using l7Step_block hf_len hf_bij.injective (f^[m] s)
  change iterFunc f w =
    r₁ (iterFunc (l7Step f) (encPair encNat encBits
      (ofBits (List.replicate (k + 2) false ++ encNat n),
        List.replicate (k + 2) false ++ s ++
          List.replicate k false ++ List.replicate k false)))
  rw [iterFunc_encPair, hsteps, hiter_n n]
  have hflen : (f^[n] s).length = k := length_iterate_of_len_eq hf_len n s
  obtain ⟨htot, _, s2, _, _⟩ := l7_quad_slices (k := k)
    (List.length_replicate (n := k + 2) (a := false)) hflen
    (List.length_replicate (n := k) (a := false)) (List.length_replicate (n := k) (a := false))
  dsimp only [r₁]
  rw [htot, show (4 * k + 2 - 2) / 4 = k by omega, s2]
  rfl

/-! ### Theorem 8 (`thm:6way`): Six-way equivalence -/

/-- **Theorem 8 (`thm:6way`)**: For `x ∈ {manyOne, turing}` and
`y ∈ {bijective, invertible, reversible}`, all six complexity classes `IBClass x y` are equal. -/
theorem thm_6way :
    ∀ (x : ReductionKind), x ≠ .none →
    ∀ (y : FunctionKind), IBClass x y = IB_canon := by
  have htop_sub_bot : IBClass .turing .bijective ⊆ IB_canon := by
    rintro F ⟨G, ⟨g, hg, rfl⟩, hred⟩
    have hgi : iterFunc g ∈ IBClass .manyOne .invertible :=
      lem_iterated_inversion ⟨g, hg, rfl⟩
    rcases hgi with ⟨H, ⟨h, hh, rfl⟩, hgh⟩
    have hFt : F ∈ IBClass .turing .invertible :=
      ⟨iterFunc h, ⟨h, hh, rfl⟩,
        hred.trans (PolyTimeTuringFuncRed.of_manyOne_iterFunc hh.1.1.1 hgh)⟩
    have hFm : F ∈ IBClass .manyOne .invertible := by
      rw [← lem_reduction_equivalence.2]; exact hFt
    rw [obs_invertible_to_reversible.2] at hFm
    exact hFm
  intro x hx y
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.Subset.trans ?_ htop_sub_bot
    cases x with
    | none => exact absurd rfl hx
    | manyOne =>
      exact (IBClass_manyOne_subset_turing y).trans (by
        cases y with
        | bijective => exact Set.Subset.rfl
        | invertible => exact IBClass_invertible_subset_bijective .turing
        | reversible =>
          exact (IBClass_reversible_subset_invertible .turing).trans
            (IBClass_invertible_subset_bijective .turing))
    | turing =>
      cases y with
      | bijective => exact Set.Subset.rfl
      | invertible => exact IBClass_invertible_subset_bijective .turing
      | reversible =>
        exact (IBClass_reversible_subset_invertible .turing).trans
          (IBClass_invertible_subset_bijective .turing)
  · cases x with
    | none => exact absurd rfl hx
    | manyOne =>
      cases y with
      | reversible => exact Set.Subset.rfl
      | invertible => exact IBClass_reversible_subset_invertible .manyOne
      | bijective =>
        exact (IBClass_reversible_subset_invertible .manyOne).trans
          (IBClass_invertible_subset_bijective .manyOne)
    | turing =>
      refine (IBClass_manyOne_subset_turing .reversible).trans ?_
      cases y with
      | reversible => exact Set.Subset.rfl
      | invertible => exact IBClass_reversible_subset_invertible .turing
      | bijective =>
        exact (IBClass_reversible_subset_invertible .turing).trans
          (IBClass_invertible_subset_bijective .turing)

/-! ### Observation 9 (`obs:fp-pspace`) -/

/-- **Observation 9 (`obs:fp-pspace`)**: `IB_canon ⊆ FP_PSPACE`. -/
theorem obs_fp_pspace : IB_canon ⊆ FP_PSPACE := by
  rintro f ⟨G, ⟨g, hg, rfl⟩, r₁, r₂, hr₁, hr₂, hfg⟩
  have hg_bij := hg.isPolyTimeInvertibleBijection.1
  have hiter_ps : ComputableInPolySpace (iterFunc g) encBits encBits := by
    have h1 := computableInPolyTime_decodeIterInput_fst
    have h2 := computableInPolyTime_decodeIterInput_snd
    exact ComputableInPolySpace.iterate (encIn := encBits) (encOut := encBits)
      (n := fun w => (decodeIterInput w).1) (init := fun w => (decodeIterInput w).2)
      (step := g) h1 (.of_polyTime h2) (.of_polyTime hg_bij.2)
      (B := List.length) (PolyBounded.of_forall_le 1 1 fun w => by simp)
      fun w k _ => by
        simp only [encBits_apply, length_iterate_of_len_eq hg_bij.1.1]
        exact length_snd_decodeIterInput_le w
  have hf_ps : ComputableInPolySpace f encBits encBits :=
    ((ComputableInPolySpace.of_polyTime hr₁).comp
      (hiter_ps.comp (.of_polyTime hr₂))).congr fun x => (hfg x).symm
  exact computableInPolySpace_iff_mem_FP_PSPACE.mp hf_ps

end Papers.arxiv_2112_11607
