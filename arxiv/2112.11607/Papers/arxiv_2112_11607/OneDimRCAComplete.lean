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

public import Papers.arxiv_2112_11607.OneDimRCADimRedux
public import Papers.arxiv_2112_11607.BilliardBall

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial

/-!
# Section 5.6: Completeness of 1D Reversible Cellular Automata (Theorem 20)

This module proves **Theorem 20 (`thm:1d-rca-completeness`)** of David Eppstein,
*The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`):
there exists a fixed, unconditionally reversible 1D cellular automaton (`univ1DRCA`, obtained by
applying Theorem 19's dimension-reduction automaton `dimReduxRCA` to the Margolus billiard-ball
block bijection `bbmBlockPerm`) whose periodic-tape iteration problem `oneDimRCAProblem` is
complete for `IB_canon` under both polynomial-time functional many-one reductions and
polynomial-time functional Turing reductions.
-/

public section

namespace Papers.arxiv_2112_11607

open Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Part 1: Universal 1D Reversible Cellular Automaton and Periodic-Tape Evolution -/

/-- The Margolus billiard-ball `2 × 2` block rule as a permutation of `Bool × Bool × Bool × Bool`.
-/
@[expose] def bbmBlockPerm : Equiv.Perm (Bool × Bool × Bool × Bool) where
  toFun q := bbmBlock q.1 q.2.1 q.2.2.1 q.2.2.2
  invFun q := bbmBlock q.1 q.2.1 q.2.2.1 q.2.2.2
  left_inv q := by rcases q with ⟨a, b, c, d⟩; exact bbmBlock_involutive a b c d
  right_inv q := by rcases q with ⟨a, b, c, d⟩; exact bbmBlock_involutive a b c d

/-- Fixed finite cell state type of the universal 1D reversible cellular automaton. -/
abbrev Univ1DState := DimReduxCell Bool

/-- Default cell state used only for out-of-bounds `List.getD` totalization. -/
@[expose] def univ1DDefault : Univ1DState := (false, false, false, strobeDefault)

/-- The fixed universal 1D reversible cellular automaton obtained by applying Theorem 19
(`dimReduxRCA`) to the Margolus billiard-ball block bijection `bbmBlockPerm`. -/
noncomputable def univ1DRCA : OneDimRCA Univ1DState :=
  dimReduxRCA bbmBlockPerm

/-- One forward step of `univ1DRCA` on a finite spatially periodic tape `tape`. -/
noncomputable def univ1DStep (tape : List Univ1DState) : List Univ1DState :=
  let p := tape.length
  let r := univ1DRCA.radius
  if p = 0 then []
  else (List.range p).map fun j =>
    univ1DRCA.loc fun k : Fin (2 * r + 1) =>
      tape.getD ((j + r * p - r + k.val) % p) univ1DDefault

/-- One inverse step of `univ1DRCA` on a finite spatially periodic tape `tape`. -/
noncomputable def univ1DInvStep (tape : List Univ1DState) : List Univ1DState :=
  let p := tape.length
  let r := univ1DRCA.radius
  if p = 0 then []
  else (List.range p).map fun j =>
    univ1DRCA.invLoc fun k : Fin (2 * r + 1) =>
      tape.getD ((j + r * p - r + k.val) % p) univ1DDefault

@[simp] theorem length_univ1DStep (tape : List Univ1DState) :
    (univ1DStep tape).length = tape.length := by
  unfold univ1DStep
  dsimp only
  split_ifs with h <;> simp [h]

@[simp] theorem length_univ1DInvStep (tape : List Univ1DState) :
    (univ1DInvStep tape).length = tape.length := by
  unfold univ1DInvStep
  dsimp only
  split_ifs with h <;> simp [h]

theorem length_univ1DStep_iter (n : ℕ) (tape : List Univ1DState) :
    (univ1DStep^[n] tape).length = tape.length := by
  induction n generalizing tape with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, length_univ1DStep]

private theorem repeatPat_mod_shift {p : ℕ} (hp : 0 < p) (tape : List Univ1DState)
    (hlen : tape.length = p) (r j : ℕ) (k : Fin (2 * r + 1)) :
    tape.getD ((j + r * p - r + k.val) % p) univ1DDefault =
      repeatPat tape univ1DDefault ((j : ℤ) + (k.val : ℤ) - (r : ℤ)) := by
  simp only [repeatPat_def]
  rw [hlen]
  simp only [show p ≠ 0 by omega, ↓reduceIte]
  congr 1
  have hrp : r ≤ r * p := Nat.le_mul_of_pos_right r hp
  have h1 : (((j + r * p - r + k.val : ℕ) : ℤ) % (p : ℤ)) =
      (((j : ℤ) + (k.val : ℤ) - (r : ℤ)) % (p : ℤ)) := by
    have hadd : ((j + r * p - r + k.val : ℕ) : ℤ) =
        ((j : ℤ) + (k.val : ℤ) - (r : ℤ)) + (p : ℤ) * (r : ℤ) := by
      have hnat : j + r * p - r + k.val + r = j + k.val + p * r := by
        have := Nat.sub_add_cancel (by omega : r ≤ j + r * p)
        nlinarith
      omega
    rw [hadd, Int.add_mul_emod_self_left]
  have h2 : (((j + r * p - r + k.val) % p : ℕ) : ℤ) =
      (((j + r * p - r + k.val : ℕ) : ℤ) % (p : ℤ)) := by norm_cast
  have hnn : 0 ≤ ((j : ℤ) + (k.val : ℤ) - (r : ℤ)) % (p : ℤ) := Int.emod_nonneg _ (by omega)
  omega

private theorem spatiallyRepeating_eq_mod {α : Type} {p : ℕ} (hp : 0 < p) {f : ℤ → α}
    (hf : SpatiallyRepeating p f) (i : ℤ) : f i = f ((i % (p : ℤ)).toNat : ℤ) := by
  set j : ℕ := (i % (p : ℤ)).toNat
  have hi_eq : i = (j : ℤ) + (p : ℤ) * (i / (p : ℤ)) := by
    have hdiv := Int.emod_add_mul_ediv i (p : ℤ)
    have hnn : 0 ≤ i % (p : ℤ) := Int.emod_nonneg i (by omega)
    omega
  have hmul : ∀ m : ℤ, f ((j : ℤ) + (p : ℤ) * m) = f (j : ℤ) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show (j : ℤ) + (p : ℤ) * ((m : ℤ) + 1) = ((j : ℤ) + (p : ℤ) * m) + (p : ℤ) by ring,
        hf, ih]
    | pred m ih =>
      have := hf ((j : ℤ) + (p : ℤ) * (-(m : ℤ) - 1))
      rw [show ((j : ℤ) + (p : ℤ) * (-(m : ℤ) - 1)) + (p : ℤ) =
        (j : ℤ) + (p : ℤ) * (-(m : ℤ)) by ring] at this
      rw [← this, ih]
  rw [hi_eq, hmul]

private theorem repeatPat_univ1DStep (tape : List Univ1DState) (hne : tape ≠ []) :
    repeatPat (univ1DStep tape) univ1DDefault = univ1DRCA.step (repeatPat tape univ1DDefault) := by
  have hp : 0 < tape.length := List.length_pos_of_ne_nil hne
  have hper_step : SpatiallyRepeating tape.length (univ1DRCA.step (repeatPat tape univ1DDefault)) :=
    univ1DRCA.step_spatiallyRepeating (repeatPat_spatiallyRepeating tape univ1DDefault)
  have hper_lhs : SpatiallyRepeating tape.length (repeatPat (univ1DStep tape) univ1DDefault) := by
    simpa [length_univ1DStep] using repeatPat_spatiallyRepeating (univ1DStep tape) univ1DDefault
  funext i
  set p := tape.length
  set j : ℕ := (i % (p : ℤ)).toNat
  have hj_lt : j < p := by
    have := Int.emod_nonneg i (by omega : (p : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < p); omega
  rw [spatiallyRepeating_eq_mod hp hper_lhs i, spatiallyRepeating_eq_mod hp hper_step i]
  have hlhs : repeatPat (univ1DStep tape) univ1DDefault (j : ℤ) =
      (univ1DStep tape).getD j univ1DDefault := by
    simp only [repeatPat_def]; rw [length_univ1DStep]
    simp only [show tape.length ≠ 0 by omega, ↓reduceIte,
      Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ j) (by omega : (j : ℤ) < tape.length),
      Int.toNat_natCast]
  rw [hlhs]; unfold univ1DStep; dsimp only
  simp only [show tape.length ≠ 0 by omega, ↓reduceIte]
  set r := univ1DRCA.radius
  have hlt_map : j < ((List.range tape.length).map fun j =>
      univ1DRCA.loc fun k : Fin (2 * r + 1) =>
        tape.getD ((j + r * tape.length - r + k.val) % tape.length) univ1DDefault).length := by
    simp [p, hj_lt]
  rw [List.getD, List.getElem?_eq_getElem hlt_map, Option.getD_some,
    List.getElem_map, List.getElem_range]
  simp only [OneDimRCA.step_def]; congr 1; funext k
  exact repeatPat_mod_shift hp tape rfl r j k

private theorem repeatPat_univ1DInvStep (tape : List Univ1DState) (hne : tape ≠ []) :
    repeatPat (univ1DInvStep tape) univ1DDefault =
      univ1DRCA.invStep (repeatPat tape univ1DDefault) := by
  have hp : 0 < tape.length := List.length_pos_of_ne_nil hne
  have hper_step :
      SpatiallyRepeating tape.length (univ1DRCA.invStep (repeatPat tape univ1DDefault)) := by
    intro i; simp only [OneDimRCA.invStep_def]; congr 1; funext k
    have hper0 := repeatPat_spatiallyRepeating tape univ1DDefault
    rw [show i + (tape.length : ℤ) + (k.val : ℤ) - (univ1DRCA.radius : ℤ) =
        (i + (k.val : ℤ) - (univ1DRCA.radius : ℤ)) + (tape.length : ℤ) by ring, hper0]
  have hper_lhs : SpatiallyRepeating tape.length
      (repeatPat (univ1DInvStep tape) univ1DDefault) := by
    simpa [length_univ1DInvStep] using
      repeatPat_spatiallyRepeating (univ1DInvStep tape) univ1DDefault
  funext i
  set p := tape.length
  set j : ℕ := (i % (p : ℤ)).toNat
  have hj_lt : j < p := by
    have := Int.emod_nonneg i (by omega : (p : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < p); omega
  rw [spatiallyRepeating_eq_mod hp hper_lhs i, spatiallyRepeating_eq_mod hp hper_step i]
  have hlhs : repeatPat (univ1DInvStep tape) univ1DDefault (j : ℤ) =
      (univ1DInvStep tape).getD j univ1DDefault := by
    simp only [repeatPat_def]; rw [length_univ1DInvStep]
    simp only [show tape.length ≠ 0 by omega, ↓reduceIte,
      Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ j) (by omega : (j : ℤ) < tape.length),
      Int.toNat_natCast]
  rw [hlhs]; unfold univ1DInvStep; dsimp only
  simp only [show tape.length ≠ 0 by omega, ↓reduceIte]
  set r := univ1DRCA.radius
  have hlt_map : j < ((List.range tape.length).map fun j =>
      univ1DRCA.invLoc fun k : Fin (2 * r + 1) =>
        tape.getD ((j + r * tape.length - r + k.val) % tape.length) univ1DDefault).length := by
    simp [p, hj_lt]
  rw [List.getD, List.getElem?_eq_getElem hlt_map, Option.getD_some,
    List.getElem_map, List.getElem_range]
  simp only [OneDimRCA.invStep_def]; congr 1; funext k
  exact repeatPat_mod_shift hp tape rfl r j k

private theorem list_eq_of_repeatPat_eq {a b : List Univ1DState}
    (hlen : a.length = b.length)
    (hrep : repeatPat a univ1DDefault = repeatPat b univ1DDefault) : a = b := by
  apply List.ext_getElem hlen
  intro j hj1 hj2
  have hval := congrFun hrep (j : ℤ)
  simp only [repeatPat_def] at hval
  have hne1 : a.length ≠ 0 := by omega
  have hne2 : b.length ≠ 0 := by omega
  simp only [hne1, hne2, ↓reduceIte,
    Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ j) (by omega : (j : ℤ) < a.length),
    Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ j) (by omega : (j : ℤ) < b.length),
    Int.toNat_natCast] at hval
  rwa [List.getD, List.getElem?_eq_getElem hj1, Option.getD_some,
    List.getD, List.getElem?_eq_getElem hj2, Option.getD_some] at hval

theorem univ1DInvStep_univ1DStep (tape : List Univ1DState) :
    univ1DInvStep (univ1DStep tape) = tape := by
  by_cases hne : tape = []
  · subst hne; simp [univ1DStep, univ1DInvStep]
  · have hne' : univ1DStep tape ≠ [] := by
      intro h
      exact hne (List.eq_nil_of_length_eq_zero (by simpa [h] using (length_univ1DStep tape).symm))
    apply list_eq_of_repeatPat_eq (by rw [length_univ1DInvStep, length_univ1DStep])
    rw [repeatPat_univ1DInvStep _ hne', repeatPat_univ1DStep _ hne, univ1DRCA.invStep_step]

theorem univ1DStep_univ1DInvStep (tape : List Univ1DState) :
    univ1DStep (univ1DInvStep tape) = tape := by
  by_cases hne : tape = []
  · subst hne; simp [univ1DStep, univ1DInvStep]
  · have hne' : univ1DInvStep tape ≠ [] := by
      intro h
      exact hne (List.eq_nil_of_length_eq_zero
        (by simpa [h] using (length_univ1DInvStep tape).symm))
    apply list_eq_of_repeatPat_eq (by rw [length_univ1DStep, length_univ1DInvStep])
    rw [repeatPat_univ1DStep _ hne', repeatPat_univ1DInvStep _ hne, univ1DRCA.step_invStep]

theorem repeatPat_univ1DStep_iter (n : ℕ) (tape : List Univ1DState) (hne : tape ≠ []) :
    repeatPat (univ1DStep^[n] tape) univ1DDefault =
      univ1DRCA.step^[n] (repeatPat tape univ1DDefault) := by
  induction n generalizing tape with
  | zero => rfl
  | succ n ih =>
    have hne' : univ1DStep tape ≠ [] := by
      intro h
      exact hne (List.eq_nil_of_length_eq_zero (by simpa [h] using (length_univ1DStep tape).symm))
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih _ hne',
      repeatPat_univ1DStep _ hne]

/-! ### Part 2: Fixed-Width Bit Encoding, Strict Decoder, and `oneDimRCAProblem ∈ IB_canon` -/

/-- Fixed bit width sufficient to encode every `Univ1DState` in fixed length. -/
noncomputable def stateBitsLen : ℕ :=
  Nat.clog 2 (Nat.card Univ1DState) + 1

private theorem card_lt_two_pow_stateBitsLen :
    Nat.card Univ1DState < 2 ^ stateBitsLen := by
  unfold stateBitsLen
  have hle := Nat.le_pow_clog (by omega : 1 < 2) (Nat.card Univ1DState)
  have hpos : 0 < 2 ^ Nat.clog 2 (Nat.card Univ1DState) := Nat.pow_pos (by omega)
  rw [Nat.pow_succ]
  omega

/-- Fixed-length bit vector type for `Univ1DState`. -/
abbrev StateVec := Fin stateBitsLen → Bool

/-- Canonical embedding of `StateVec` into fixed-length bitstrings. -/
private noncomputable def encStateVec : StateVec ↪ List Bool where
  toFun v := (List.finRange stateBitsLen).map v
  inj' u v h := by
    funext r
    have hget := congrArg (fun l => l.getD r.val false) h
    have hr : r.val < ((List.finRange stateBitsLen).map u).length := by simp
    have hr' : r.val < ((List.finRange stateBitsLen).map v).length := by simp
    simp only [List.getD, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hr',
      Option.getD_some, List.getElem_map, List.getElem_finRange] at hget
    simpa using hget

private theorem encStateVec_apply (v : StateVec) :
    encStateVec v = (List.finRange stateBitsLen).map v := rfl

/-- Inject `Univ1DState` into fixed-length bit vectors via LSB binary digits. -/
private noncomputable def stateToVec : Univ1DState ↪ StateVec where
  toFun a :=
    let _ := Fintype.ofFinite Univ1DState
    fun r => ((Fintype.equivFin Univ1DState a).val).testBit r.val
  inj' a b h := by
    let _ := Fintype.ofFinite Univ1DState
    apply (Fintype.equivFin Univ1DState).injective
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < stateBitsLen
    · exact congrFun h ⟨k, hk⟩
    · have ha : (Fintype.equivFin Univ1DState a).val < 2 ^ stateBitsLen := by
        calc (Fintype.equivFin Univ1DState a).val < Fintype.card Univ1DState :=
          (Fintype.equivFin _ _).isLt
          _ = Nat.card Univ1DState := (Nat.card_eq_fintype_card).symm
          _ < 2 ^ stateBitsLen := card_lt_two_pow_stateBitsLen
      have hb : (Fintype.equivFin Univ1DState b).val < 2 ^ stateBitsLen := by
        calc (Fintype.equivFin Univ1DState b).val < Fintype.card Univ1DState :=
          (Fintype.equivFin _ _).isLt
          _ = Nat.card Univ1DState := (Nat.card_eq_fintype_card).symm
          _ < 2 ^ stateBitsLen := card_lt_two_pow_stateBitsLen
      have hpow : 2 ^ stateBitsLen ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]

/-- Partial inverse of `stateToVec` on `StateVec`. -/
private noncomputable def vecToState (v : StateVec) : Option Univ1DState := by
  classical
  exact if h : ∃ a : Univ1DState, stateToVec a = v then some h.choose else none

private theorem vecToState_stateToVec (a : Univ1DState) :
    vecToState (stateToVec a) = some a := by
  unfold vecToState
  have hex : ∃ b : Univ1DState, stateToVec b = stateToVec a := ⟨a, rfl⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  exact stateToVec.injective hex.choose_spec

/-- Fixed-length bitstring encoding of `Univ1DState`. -/
noncomputable def encStateFixed : Univ1DState ↪ List Bool :=
  stateToVec.trans encStateVec

@[simp] theorem length_encStateFixed (a : Univ1DState) :
    (encStateFixed a).length = stateBitsLen := by
  rw [encStateFixed, Function.Embedding.trans_apply, encStateVec_apply,
    List.length_map, List.length_finRange]

theorem length_encList_encStateFixed (tape : List Univ1DState) :
    (encList encStateFixed tape).length = tape.length * (2 * stateBitsLen + 1) := by
  induction tape with
  | nil => simp [encList_nil]
  | cons a rest ih =>
    rw [encList_cons, List.length_append, length_frame, length_encStateFixed, ih, List.length_cons]
    ring

private theorem computableInPolyTime_of_enc_eq_bits {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β} {g : α → List Bool}
    (hg : ComputableInPolyTime g encIn encBits) (heq : ∀ a, encOut (f a) = g a) :
    ComputableInPolyTime f encIn encOut := by
  obtain ⟨t, s, ht, hs, k, St, hfin, tm, htm⟩ := hg
  exact ⟨t, s, ht, hs, k, St, hfin, tm, fun a => by rw [heq a]; exact htm a⟩

/-- Strict polynomial-time partial decoder for `encStateFixed`. -/
private noncomputable def decStateFixed : PartialDecoder encStateFixed :=
  let chunkToOptVec (chunk : List Bool) : Option StateVec :=
    if chunk.length = stateBitsLen then some (fun r => chunk.getD r.val false) else none
  let cand (chunk : List Bool) : Option Univ1DState :=
    (chunkToOptVec chunk).bind vecToState
  PartialDecoder.checked cand
    (fun a => by
      dsimp only [cand, chunkToOptVec]
      have hlen : (encStateFixed a).length = stateBitsLen := length_encStateFixed a
      simp only [hlen, ↓reduceIte, Option.bind_some]
      have hvec : (fun r : Fin stateBitsLen => (encStateFixed a).getD r.val false) =
          stateToVec a := by
        funext r
        have hr : r.val < (encStateFixed a).length := by rw [hlen]; exact r.isLt
        rw [List.getD, List.getElem?_eq_getElem hr, Option.getD_some]
        simp only [encStateFixed, Function.Embedding.trans_apply, encStateVec_apply,
          List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
      rw [hvec, vecToState_stateToVec])
    (by
      have hlen : ComputableInPolyTime (fun chunk : List Bool => chunk.length) encBits encUnary :=
        ComputableInPolyTime.length_bits
      have heqLen : ComputableInPolyTime
          (fun chunk : List Bool => decide (chunk.length = stateBitsLen))
          encBits encBool :=
        ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const stateBitsLen)
      have hraw : ComputableInPolyTime
          (fun chunk : List Bool =>
            if chunk.length = stateBitsLen then true :: chunk else [])
          encBits encBits :=
        (ComputableInPolyTime.ite heqLen
          (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) .id')
          (ComputableInPolyTime.const [])).of_enc_eq fun chunk =>
            congrArg encBits (by by_cases h : chunk.length = stateBitsLen <;> simp [h])
      have hoptVec : ComputableInPolyTime chunkToOptVec encBits (encOption encStateVec) := by
        refine computableInPolyTime_of_enc_eq_bits hraw fun chunk => ?_
        dsimp only [chunkToOptVec]
        by_cases h : chunk.length = stateBitsLen
        · simp only [h, ↓reduceIte, encOption_some, encStateVec_apply]
          congr 1
          apply List.ext_getElem (by rw [List.length_map, List.length_finRange, h])
          intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast,
            List.getD, List.getElem?_eq_getElem hj2, Option.getD_some]
        · simp only [h, ↓reduceIte, encOption_none]
      have hbind : ComputableInPolyTime (fun o : Option StateVec => o.bind vecToState)
          (encOption encStateVec) (encOption encStateFixed) :=
        ComputableInPolyTime.of_finite _
      exact (hbind.comp hoptVec).of_enc_eq fun _ => by simp only [Function.comp_apply, cand])

/-- Strict polynomial-time partial decoder for periodic tapes encoded by `encList encStateFixed`. -/
noncomputable def decTapeFixed : PartialDecoder (encList encStateFixed) :=
  PartialDecoder.list decStateFixed

/-- Canonical encoding of a periodic 1D RCA instance `(steps, tape)`. -/
@[expose] noncomputable def enc1DRCAInstance (p : ℕ × List Univ1DState) : List Bool :=
  encPair encNat (encList encStateFixed) p

/-- Iterated 1D reversible cellular automaton problem (`oneDimRCAProblem`):
decodes `(n, tape)` (with `n` in binary and `tape` encoded via `encList encStateFixed`), checks
`encTape.length ≤ w.length`, and returns `encList encStateFixed (univ1DStep^[n] tape)` (or `[]`
on malformed inputs). -/
noncomputable def oneDimRCAProblem (w : List Bool) : List Bool :=
  let D := Decoder.pair Decoder.nat Decoder.bits
  let p := D.decode w
  if p.2.length ≤ w.length then
    match decTapeFixed.decode p.2 with
    | some tape => encList encStateFixed (univ1DStep^[p.1] tape)
    | none => []
  else []

theorem oneDimRCAProblem_enc (n : ℕ) (tape : List Univ1DState) :
    oneDimRCAProblem (enc1DRCAInstance (n, tape)) =
      encList encStateFixed (univ1DStep^[n] tape) := by
  unfold oneDimRCAProblem enc1DRCAInstance
  dsimp only
  have hdec : (Decoder.pair Decoder.nat Decoder.bits).decode
      (encPair encNat (encList encStateFixed) (n, tape)) =
      (n, encList encStateFixed tape) := by
    simpa [encPair] using (Decoder.pair Decoder.nat Decoder.bits).decode_enc
      (n, encList encStateFixed tape)
  rw [hdec]
  have hle : (encList encStateFixed tape).length ≤
      (encPair encNat (encList encStateFixed) (n, tape)).length := by
    simp only [length_encPair]
    omega
  simp only [hle, ↓reduceIte, decTapeFixed.decode_enc]

theorem length_oneDimRCAProblem_le (w : List Bool) :
    (oneDimRCAProblem w).length ≤ w.length := by
  unfold oneDimRCAProblem
  dsimp only
  split_ifs with hle
  · cases hd : decTapeFixed.decode ((Decoder.pair Decoder.nat Decoder.bits).decode w).2 with
    | none => exact Nat.zero_le _
    | some tape =>
      have hcan := (decTapeFixed.decode_eq_some_iff _ _).mp hd
      rw [length_encList_encStateFixed, length_univ1DStep_iter, ← length_encList_encStateFixed,
        hcan]
      exact hle
  · exact Nat.zero_le _

private theorem computableInPolyTime_univ1DLocalStep (r : ℕ)
    (rule : (Fin (2 * r + 1) → Univ1DState) → Univ1DState) :
    ComputableInPolyTime
      (fun tape : List Univ1DState =>
        let p := tape.length
        if p = 0 then []
        else (List.range p).map fun j =>
          rule fun k : Fin (2 * r + 1) =>
            tape.getD ((j + r * p - r + k.val) % p) univ1DDefault)
      (encList encStateFixed) (encList encStateFixed) := by
  let encS := encStateFixed
  let encL := encList encS
  have hlen : ComputableInPolyTime (fun L : List Univ1DState => L.length) encL encUnary :=
    ComputableInPolyTime.length_list encS
  have his0 : ComputableInPolyTime (fun L : List Univ1DState => decide (L.length = 0))
      encL encBool :=
    ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 0)
  have hrng : ComputableInPolyTime (fun L : List Univ1DState => List.range L.length)
      encL (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  let encQ := encPair encL encUnary
  have hL : ComputableInPolyTime (fun q : List Univ1DState × ℕ => q.1) encQ encL :=
    ComputableInPolyTime.fst encL encUnary
  have hj : ComputableInPolyTime (fun q : List Univ1DState × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd encL encUnary
  have hp : ComputableInPolyTime (fun q : List Univ1DState × ℕ => q.1.length) encQ encUnary :=
    hlen.comp hL
  have hbase : ComputableInPolyTime (fun q : List Univ1DState × ℕ => q.2 + r * q.1.length - r)
      encQ encUnary :=
    ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.unary_add.comp
        (hj.prod (ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const r).prod hp)))).prod
        (ComputableInPolyTime.const r))
  have hgetAt (d : ℕ) :
      ComputableInPolyTime
        (fun q : List Univ1DState × ℕ =>
          q.1.getD ((q.2 + r * q.1.length - r + d) % q.1.length) univ1DDefault)
        encQ encS :=
    ComputableInPolyTime.listGetDWithInput hL
      (ComputableInPolyTime.unary_mod.comp
        ((ComputableInPolyTime.unary_add.comp (hbase.prod (ComputableInPolyTime.const d))).prod hp))
      univ1DDefault
  let encNB : (Fin (2 * r + 1) → Univ1DState) ↪ List Bool :=
    ⟨fun f => encList encS ((List.finRange (2 * r + 1)).map f), fun f g h => by
      have hlist := (encList encS).injective h
      funext k
      have hget := congrArg (fun l => l.getD k.val univ1DDefault) hlist
      have hk1 : k.val < ((List.finRange (2 * r + 1)).map f).length := by
        rw [List.length_map, List.length_finRange]; exact k.isLt
      have hk2 : k.val < ((List.finRange (2 * r + 1)).map g).length := by
        rw [List.length_map, List.length_finRange]; exact k.isLt
      simp only [List.getD, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
        Option.getD_some, List.getElem_map, List.getElem_finRange] at hget
      simpa using hget⟩
  have hnbList : ComputableInPolyTime
      (fun q : List Univ1DState × ℕ =>
        (List.finRange (2 * r + 1)).map fun k : Fin (2 * r + 1) =>
          q.1.getD ((q.2 + r * q.1.length - r + k.val) % q.1.length) univ1DDefault)
      encQ (encList encS) :=
    ComputableInPolyTime.mapConst (List.finRange (2 * r + 1)) fun k _ => hgetAt k.val
  have hnb : ComputableInPolyTime
      (fun q : List Univ1DState × ℕ =>
        fun k : Fin (2 * r + 1) =>
          q.1.getD ((q.2 + r * q.1.length - r + k.val) % q.1.length) univ1DDefault)
      encQ encNB :=
    hnbList.of_enc_eq fun _ => rfl
  have hrule : ComputableInPolyTime rule encNB encS := ComputableInPolyTime.of_finite rule
  have hbody : ComputableInPolyTime
      (fun p : List Univ1DState × ℕ =>
        rule fun k : Fin (2 * r + 1) =>
          p.1.getD ((p.2 + r * p.1.length - r + k.val) % p.1.length) univ1DDefault)
      (encPair encL encUnary) encS :=
    (hrule.comp hnb).of_enc_eq fun _ => rfl
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (L : List Univ1DState) (j : ℕ) =>
      rule fun k : Fin (2 * r + 1) =>
        L.getD ((j + r * L.length - r + k.val) % L.length) univ1DDefault)
    hrng hbody
  exact (ComputableInPolyTime.ite his0 (ComputableInPolyTime.const []) hmap).of_enc_eq fun L =>
    congrArg encL (by by_cases h : L.length = 0 <;> simp [h])

theorem computableInPolyTime_univ1DStep :
    ComputableInPolyTime univ1DStep (encList encStateFixed) (encList encStateFixed) :=
  computableInPolyTime_univ1DLocalStep univ1DRCA.radius univ1DRCA.loc

theorem computableInPolyTime_univ1DInvStep :
    ComputableInPolyTime univ1DInvStep (encList encStateFixed) (encList encStateFixed) :=
  computableInPolyTime_univ1DLocalStep univ1DRCA.radius univ1DRCA.invLoc

/-- `oneDimRCAProblem ∈ IB_canon`. -/
theorem oneDimRCAProblem_mem_IB : oneDimRCAProblem ∈ IB_canon := by
  let encL := encList encStateFixed
  let step1D (s : List Bool) : List Bool :=
    (decTapeFixed.decode s).elim s fun tape => encL (univ1DStep tape)
  let step1DInv (s : List Bool) : List Bool :=
    (decTapeFixed.decode s).elim s fun tape => encL (univ1DInvStep tape)
  have hlen_fwd : ∀ s, (step1D s).length = s.length := by
    intro s; dsimp only [step1D]
    cases hd : decTapeFixed.decode s with
    | none => rfl
    | some tape =>
      have hcan := (decTapeFixed.decode_eq_some_iff s tape).mp hd
      simp only [Option.elim_some, encL]
      rw [length_encList_encStateFixed, length_univ1DStep, ← length_encList_encStateFixed, hcan]
  have hleft : Function.LeftInverse step1DInv step1D := by
    intro s; dsimp only [step1D, step1DInv]
    cases hd : decTapeFixed.decode s with
    | none => simp [hd]
    | some tape =>
      have hcan := (decTapeFixed.decode_eq_some_iff s tape).mp hd
      simp only [Option.elim_some, encL, decTapeFixed.decode_enc, univ1DInvStep_univ1DStep, hcan]
  have hright : Function.RightInverse step1DInv step1D := by
    intro s; dsimp only [step1D, step1DInv]
    cases hd : decTapeFixed.decode s with
    | none => simp [hd]
    | some tape =>
      have hcan := (decTapeFixed.decode_eq_some_iff s tape).mp hd
      simp only [Option.elim_some, encL, decTapeFixed.decode_enc, univ1DStep_univ1DInvStep, hcan]
  have hstep_pt : ComputableInPolyTime step1D encBits encBits :=
    decTapeFixed.computable.optionElimWithInput .id'
      (((ComputableInPolyTime.of_eq (f := encL) (encOut := encBits) fun _ => rfl).comp
        (computableInPolyTime_univ1DStep.comp (ComputableInPolyTime.snd encBits encL))).of_enc_eq
        fun _ => by simp only [Function.comp_apply])
  have hstepInv_pt : ComputableInPolyTime step1DInv encBits encBits :=
    decTapeFixed.computable.optionElimWithInput .id'
      (((ComputableInPolyTime.of_eq (f := encL) (encOut := encBits) fun _ => rfl).comp
        (computableInPolyTime_univ1DInvStep.comp (ComputableInPolyTime.snd encBits encL))).of_enc_eq
        fun _ => by simp only [Function.comp_apply])
  have hstep_inv : IsPolyTimeInvertibleBijection step1D :=
    ⟨⟨⟨hlen_fwd, Function.bijective_iff_has_inverse.mpr ⟨step1DInv, hleft, hright⟩⟩,
      hstep_pt⟩, step1DInv, hleft, hright, hstepInv_pt⟩
  have hiter : ∀ (n : ℕ) (tape : List Univ1DState),
      step1D^[n] (encL tape) = encL (univ1DStep^[n] tape) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro tape
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have h1 : step1D (encL tape) = encL (univ1DStep tape) := by
        dsimp only [step1D, encL]; rw [decTapeFixed.decode_enc]; rfl
      rw [h1, ih]
  let D := Decoder.pair Decoder.nat Decoder.bits
  let r₂ (w : List Bool) : List Bool :=
    let p := D.decode w
    if p.2.length ≤ w.length ∧ (decTapeFixed.decode p.2).isSome then
      encPair encNat encBits (p.1, p.2)
    else
      encPair encNat encBits (0, [])
  have hr₂_pt : ComputableInPolyTime r₂ encBits encBits := by
    have hD := D.computableInPolyTime
    have hn := hD.fst'
    have hs := hD.snd'
    have hle : ComputableInPolyTime (fun w => decide ((D.decode w).2.length ≤ w.length))
        encBits encBool :=
      ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.length_bits.comp hs).prod ComputableInPolyTime.length_bits)
    have hsome : ComputableInPolyTime (fun w => (decTapeFixed.decode (D.decode w).2).isSome)
        encBits encBool :=
      ComputableInPolyTime.optionIsSome (decTapeFixed.computable.comp hs)
    have hcond := ComputableInPolyTime.bool_and.comp (hle.prod hsome)
    have htrue : ComputableInPolyTime
        (fun w => encPair encNat encBits ((D.decode w).1, (D.decode w).2))
        encBits encBits :=
      ((ComputableInPolyTime.of_eq (f := encPair encNat encBits) (encOut := encBits)
        fun _ => rfl).comp (hn.prod hs)).of_enc_eq fun _ => by simp only [Function.comp_apply]
    have hfalse : ComputableInPolyTime (fun _ : List Bool => encPair encNat encBits (0, []))
        encBits encBits :=
      ComputableInPolyTime.const (encPair encNat encBits (0, []))
    exact (ComputableInPolyTime.ite hcond htrue hfalse).of_enc_eq fun w =>
      congrArg encBits (by
        dsimp only [r₂]
        by_cases h1 : (D.decode w).2.length ≤ w.length <;>
          cases h2 : decTapeFixed.decode (D.decode w).2 <;> simp [h1, h2])
  have hmem_mi : oneDimRCAProblem ∈ IBClass .manyOne .invertible := by
    refine ⟨iterFunc step1D, ⟨step1D, hstep_inv, rfl⟩, id, r₂, .id', hr₂_pt, fun w => ?_⟩
    unfold oneDimRCAProblem
    dsimp only [r₂, id_eq]
    set p := D.decode w
    by_cases h1 : p.2.length ≤ w.length
    · cases h2 : decTapeFixed.decode p.2 with
      | none =>
        simp only [h1, Option.isSome_none, Bool.false_eq_true, and_false, ↓reduceIte,
          iterFunc_encPair, Function.iterate_zero_apply]
      | some tape =>
        have hcan := (decTapeFixed.decode_eq_some_iff p.2 tape).mp h2
        simp only [h1, Option.isSome_some, and_self, ↓reduceIte, iterFunc_encPair]
        rw [← hcan, hiter p.1 tape]
    · simp only [h1, false_and, ↓reduceIte, iterFunc_encPair, Function.iterate_zero_apply]
  rw [obs_invertible_to_reversible.2] at hmem_mi
  exact hmem_mi

/-! ### Part 3: Embedding Confined 2D BBM into Helical Margolus (`p = 2 * W * W`) -/

/-- Periodic 2-track helical representation of a `2W × 2W` BBM configuration `c` with period
`p = 2 * W * W` (`q = (i % p) / (2W)`, `x = (i % p) % (2W)`). -/
@[expose] def helicalOfBBM (W : ℕ) (c : BBMConfig) : ℤ → Bool × Bool :=
  fun i =>
    let p : ℕ := 2 * W * W
    if p = 0 then (false, false)
    else
      let idx : ℕ := (i % (p : ℤ)).toNat
      let q : ℕ := idx / (2 * W)
      let x : ℕ := idx % (2 * W)
      (c (x, 2 * q), c (x, 2 * q + 1))

private theorem helicalOfBBM_spatiallyRepeating (W : ℕ) (c : BBMConfig) :
    SpatiallyRepeating (2 * W * W) (helicalOfBBM W c) := by
  intro i
  unfold helicalOfBBM
  dsimp only
  split_ifs with hp
  · rfl
  · simp only [Int.add_emod_right]

private theorem helicalOfBBM_apply {W : ℕ} (hW : 0 < W) (c : BBMConfig)
    {q x : ℕ} (hq : q < W) (hx : x < 2 * W) :
    helicalOfBBM W c ((q * (2 * W) + x : ℕ) : ℤ) = (c (x, 2 * q), c (x, 2 * q + 1)) := by
  unfold helicalOfBBM
  have hp_pos : 0 < 2 * W * W := by nlinarith
  have hlt : q * (2 * W) + x < 2 * W * W := by nlinarith
  simp only [show 2 * W * W ≠ 0 by omega, ↓reduceIte,
    Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (q * (2 * W) + x : ℕ))
      (by omega : ((q * (2 * W) + x : ℕ) : ℤ) < (2 * W * W : ℕ)),
    Int.toNat_natCast]
  have hdiv : (q * (2 * W) + x) / (2 * W) = q := by
    rw [Nat.mul_comm q (2 * W), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, add_zero]
  have hmod : (q * (2 * W) + x) % (2 * W) = x := by
    rw [Nat.mul_comm q (2 * W), Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  rw [hdiv, hmod]

private theorem bbm_false_of_not_inner {W : ℕ} {c : BBMConfig} (hconf : ConfinedIn W W c)
    {x y : ℤ} (h : ¬(2 ≤ x ∧ x < 2 * W - 2 ∧ 2 ≤ y ∧ y < 2 * W - 2)) :
    c (x, y) = false := by
  cases hc : c (x, y)
  · rfl
  · exfalso; exact h (hconf x y hc)

private theorem helicalOfBBM_false_of_x_border {W : ℕ} (hW : 0 < W) {c : BBMConfig}
    (hconf : ConfinedIn W W c) (z : ℤ)
    (hx : z % (2 * W : ℤ) < 2 ∨ 2 * (W : ℤ) - 2 ≤ z % (2 * W : ℤ)) :
    helicalOfBBM W c z = (false, false) := by
  unfold helicalOfBBM
  have hp_pos : 0 < 2 * W * W := by nlinarith
  simp only [show 2 * W * W ≠ 0 by omega, ↓reduceIte]
  set idx : ℕ := (z % ((2 * W * W : ℕ) : ℤ)).toNat
  have hmod_eq : ((idx % (2 * W) : ℕ) : ℤ) = z % (2 * W : ℤ) := by
    have hnn : 0 ≤ z % ((2 * W * W : ℕ) : ℤ) := Int.emod_nonneg z (by omega)
    have hidxZ : (idx : ℤ) = z % ((2 * W * W : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
    have hdvd : (2 * W : ℤ) ∣ ((2 * W * W : ℕ) : ℤ) := ⟨(W : ℤ), by push_cast; ring⟩
    calc ((idx % (2 * W) : ℕ) : ℤ)
        = (idx : ℤ) % (2 * W : ℤ) := by norm_cast
      _ = (z % ((2 * W * W : ℕ) : ℤ)) % (2 * W : ℤ) := by rw [hidxZ]
      _ = z % (2 * W : ℤ) := Int.emod_emod_of_dvd z hdvd
  exact Prod.ext
    (bbm_false_of_not_inner hconf (by omega))
    (bbm_false_of_not_inner hconf (by omega))

private theorem helicalOfBBM_false_of_q_border {W : ℕ} (hW : 0 < W) {c : BBMConfig}
    (hconf : ConfinedIn W W c) {q x : ℕ} (hq : q = 0 ∨ q = W - 1) (hx : x < 2 * W) :
    helicalOfBBM W c ((q * (2 * W) + x : ℕ) : ℤ) = (false, false) := by
  rw [helicalOfBBM_apply hW c (by omega) hx]
  exact Prod.ext
    (bbm_false_of_not_inner hconf (by omega))
    (bbm_false_of_not_inner hconf (by omega))

private theorem helicalOfBBM_false_of_shift {W : ℕ} (hW : 0 < W) {c : BBMConfig}
    (hconf : ConfinedIn W W c) {q x : ℕ} (hq : q < W) (hx : x < 2 * W)
    (dy dx : ℤ) (hdx : -1 ≤ dx ∧ dx ≤ 1)
    (hcond : (x = 0 ∨ x = 2 * W - 1) ∨
      (q = 0 ∧ (dy = -1 ∨ dy = 0)) ∨ (q = W - 1 ∧ (dy = 0 ∨ dy = 1))) :
    helicalOfBBM W c (((q * (2 * W) + x : ℕ) : ℤ) + dy * (2 * W : ℤ) + dx) = (false, false) := by
  have hxb_proof : (x = 0 ∨ x = 2 * W - 1) →
      helicalOfBBM W c (((q * (2 * W) + x : ℕ) : ℤ) + dy * (2 * W : ℤ) + dx) = (false, false) := by
    intro hxb
    apply helicalOfBBM_false_of_x_border hW hconf
    have hmod : (((q * (2 * W) + x : ℕ) : ℤ) + dy * (2 * W : ℤ) + dx) % (2 * W : ℤ) =
        ((x : ℤ) + dx) % (2 * W : ℤ) := by
      rw [show ((q * (2 * W) + x : ℕ) : ℤ) + dy * (2 * W : ℤ) + dx =
          ((x : ℤ) + dx) + (2 * W : ℤ) * ((q : ℤ) + dy) by push_cast; ring,
        Int.add_mul_emod_self_left]
    rw [hmod]
    rcases hxb with rfl | hxlast
    · by_cases hd : dx = -1
      · subst hd
        rw [show ((0 : ℕ) : ℤ) + (-1) = (2 * (W : ℤ) - 1) + (2 * W : ℤ) * (-1) by ring,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · by_cases hd : dx = 1
      · subst hd
        rw [show (x : ℤ) + 1 = 0 + (2 * W : ℤ) * 1 by omega,
          Int.add_mul_emod_self_left, Int.zero_emod]
        omega
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  rcases hcond with hxb | hqb
  · exact hxb_proof hxb
  · by_cases hx0 : x = 0 ∨ x = 2 * W - 1
    · exact hxb_proof hx0
    · have hxin : 0 ≤ (x : ℤ) + dx ∧ (x : ℤ) + dx < 2 * W := by omega
      set x' : ℕ := ((x : ℤ) + dx).toNat
      have hx'_lt : x' < 2 * W := by omega
      have hx'_eq : (x' : ℤ) = (x : ℤ) + dx := by omega
      rcases hqb with ⟨rfl, rfl | rfl⟩ | ⟨hqW, rfl | rfl⟩
      · have hwrap : (((0 * (2 * W) + x : ℕ) : ℤ) + (-1) * (2 * W : ℤ) + dx) +
            ((2 * W * W : ℕ) : ℤ) = (((W - 1) * (2 * W) + x' : ℕ) : ℤ) := by
          zify [hW]; linarith
        rw [← helicalOfBBM_spatiallyRepeating W c, hwrap]
        exact helicalOfBBM_false_of_q_border hW hconf (Or.inr rfl) hx'_lt
      · have hwrap : (((0 * (2 * W) + x : ℕ) : ℤ) + 0 * (2 * W : ℤ) + dx) =
            ((0 * (2 * W) + x' : ℕ) : ℤ) := by omega
        rw [hwrap]
        exact helicalOfBBM_false_of_q_border hW hconf (Or.inl rfl) hx'_lt
      · have hwrap : (((q * (2 * W) + x : ℕ) : ℤ) + 0 * (2 * W : ℤ) + dx) =
            (((W - 1) * (2 * W) + x' : ℕ) : ℤ) := by rw [hqW]; push_cast; omega
        rw [hwrap]
        exact helicalOfBBM_false_of_q_border hW hconf (Or.inr rfl) hx'_lt
      · have hwrap : (((q * (2 * W) + x : ℕ) : ℤ) + 1 * (2 * W : ℤ) + dx) =
            ((0 * (2 * W) + x' : ℕ) : ℤ) + ((2 * W * W : ℕ) : ℤ) := by
          rw [hqW]; zify [hW]; linarith
        rw [hwrap, helicalOfBBM_spatiallyRepeating W c]
        exact helicalOfBBM_false_of_q_border hW hconf (Or.inl rfl) hx'_lt

private theorem bbmStep_true_border_false {W : ℕ} {c : BBMConfig} (hconf : ConfinedIn W W c)
    {x y : ℤ} (hx : x ≤ 0 ∨ 2 * W - 1 ≤ x ∨ y ≤ 0 ∨ 2 * W - 1 ≤ y) :
    bbmStep true c (x, y) = false := by
  simp only [bbmStep_def, blkOrigin_def, phaseOff_true]
  set ox := 2 * ((x - 1) / 2) + 1
  set oy := 2 * ((y - 1) / 2) + 1
  have hox : ox ≤ x ∧ x ≤ ox + 1 := by omega
  have hoy : oy ≤ y ∧ y ≤ oy + 1 := by omega
  have h00 : c (ox, oy) = false := bbm_false_of_not_inner hconf (by omega)
  have h10 : c (ox + 1, oy) = false := bbm_false_of_not_inner hconf (by omega)
  have h01 : c (ox, oy + 1) = false := bbm_false_of_not_inner hconf (by omega)
  have h11 : c (ox + 1, oy + 1) = false := bbm_false_of_not_inner hconf (by omega)
  rw [h00, h10, h01, h11]
  have hdx : x - ox = 0 ∨ x - ox = 1 := by omega
  have hdy : y - oy = 0 ∨ y - oy = 1 := by omega
  rcases hdx with hdx | hdx <;> rcases hdy with hdy | hdy <;> simp [pickCorner_def, hdx, hdy]

private theorem helicalMargolusStep_of_confined {W : ℕ} (hW : 0 < W) (ph : Bool)
    (c : BBMConfig) (hconf : ConfinedIn W W c) :
    helicalMargolusStep bbmBlockPerm (2 * W) ph (helicalOfBBM W c) =
      helicalOfBBM W (bbmStep ph c) := by
  have hp_pos : 0 < 2 * W * W := by nlinarith
  have hp_even : (2 * W * W) % 2 = 0 := by
    rw [Nat.mul_assoc]; exact Nat.mul_mod_right 2 (W * W)
  have hper1 : SpatiallyRepeating (2 * W * W)
      (helicalMargolusStep bbmBlockPerm (2 * W) ph (helicalOfBBM W c)) :=
    helicalMargolusStep_spatiallyRepeating bbmBlockPerm hp_even ph
      (helicalOfBBM_spatiallyRepeating W c)
  have hper2 : SpatiallyRepeating (2 * W * W) (helicalOfBBM W (bbmStep ph c)) :=
    helicalOfBBM_spatiallyRepeating W (bbmStep ph c)
  funext i
  set p := 2 * W * W
  set idx : ℕ := (i % (p : ℤ)).toNat
  have hidx_lt : idx < p := by
    have hnn : 0 ≤ i % (p : ℤ) := Int.emod_nonneg i (by omega)
    have hlt : i % (p : ℤ) < p := Int.emod_lt_of_pos i (by omega)
    omega
  have hi_eq : i = (idx : ℤ) + (p : ℤ) * (i / (p : ℤ)) := by
    have hdiv := Int.emod_add_mul_ediv i (p : ℤ)
    have hnn : 0 ≤ i % (p : ℤ) := Int.emod_nonneg i (by omega)
    omega
  have hshift : ∀ f : ℤ → Bool × Bool, SpatiallyRepeating p f → f i = f (idx : ℤ) := by
    intro f hf
    have hmul : ∀ m : ℤ, f ((idx : ℤ) + (p : ℤ) * m) = f (idx : ℤ) := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [show (idx : ℤ) + (p : ℤ) * ((m : ℤ) + 1) = ((idx : ℤ) + (p : ℤ) * m) + (p : ℤ) by ring,
          hf, ih]
      | pred m ih =>
        have := hf (((idx : ℤ) + (p : ℤ) * (-(m : ℤ) - 1)))
        rw [show ((idx : ℤ) + (p : ℤ) * (-(m : ℤ) - 1)) + (p : ℤ) =
          (idx : ℤ) + (p : ℤ) * (-(m : ℤ)) by ring] at this
        rw [← this, ih]
    rw [hi_eq, hmul]
  rw [hshift _ hper1, hshift _ hper2]
  set q := idx / (2 * W)
  set x := idx % (2 * W)
  have hq_lt : q < W := Nat.div_lt_of_lt_mul (by change idx < 2 * W * W at hidx_lt; linarith)
  have hx_lt : x < 2 * W := Nat.mod_lt idx (by omega)
  have hidx_eq : idx = q * (2 * W) + x := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod idx (2 * W)).symm
  have hidxZ : (idx : ℤ) = ((q * (2 * W) + x : ℕ) : ℤ) := by rw [hidx_eq]
  rw [hidxZ, helicalOfBBM_apply hW (bbmStep ph c) hq_lt hx_lt]
  simp only [helicalMargolusStep_def]
  have hq2W : ((q * (2 * W) + x : ℕ) : ℤ) = (x : ℤ) + 2 * ((q * W : ℕ) : ℤ) := by
    push_cast; ring
  cases ph
  · -- Phase `false`
    simp only [Bool.not_false, ↓reduceIte]
    have hmod_x : (((q * (2 * W) + x : ℕ) : ℤ) % 2 = 0) ↔ x % 2 = 0 := by
      rw [hq2W, Int.add_mul_emod_self_left]; omega
    by_cases hxe : x % 2 = 0
    · have hi0 : (((q * (2 * W) + x : ℕ) : ℤ) % 2 = 0) := hmod_x.mpr hxe
      simp only [hi0, ↓reduceIte]
      have hx1 : x + 1 < 2 * W := by omega
      have hplus1 : ((q * (2 * W) + x : ℕ) : ℤ) + 1 = ((q * (2 * W) + (x + 1) : ℕ) : ℤ) := by omega
      rw [hplus1, helicalOfBBM_apply hW c hq_lt hx_lt, helicalOfBBM_apply hW c hq_lt hx1]
      unfold bbmBlockPerm; simp only [bbmStep_def, blkOrigin_def, phaseOff_false,
        pickCorner_def]
      have hox : 2 * (((x : ℤ) - 0) / 2) + 0 = (x : ℤ) := by omega
      have hoy0 : 2 * (((2 * (q : ℤ)) - 0) / 2) + 0 = 2 * (q : ℤ) := by omega
      have hoy1 : 2 * (((2 * (q : ℤ) + 1) - 0) / 2) + 0 = 2 * (q : ℤ) := by omega
      simp only [Nat.cast_add, Nat.cast_one, hox, hoy0, hoy1, sub_self, add_sub_cancel_left]
      rfl
    · have hi1 : ¬(((q * (2 * W) + x : ℕ) : ℤ) % 2 = 0) := fun h => hxe (hmod_x.mp h)
      simp only [hi1, ↓reduceIte]
      have hxm1 : x - 1 < 2 * W := by omega
      have hminus1 : ((q * (2 * W) + x : ℕ) : ℤ) - 1 = ((q * (2 * W) + (x - 1) : ℕ) : ℤ) := by
        omega
      rw [hminus1, helicalOfBBM_apply hW c hq_lt hx_lt, helicalOfBBM_apply hW c hq_lt hxm1]
      unfold bbmBlockPerm; simp only [bbmStep_def, blkOrigin_def, phaseOff_false,
        pickCorner_def]
      have hox : 2 * (((x : ℤ) - 0) / 2) + 0 = (x : ℤ) - 1 := by omega
      have hoy0 : 2 * (((2 * (q : ℤ)) - 0) / 2) + 0 = 2 * (q : ℤ) := by omega
      have hoy1 : 2 * (((2 * (q : ℤ) + 1) - 0) / 2) + 0 = 2 * (q : ℤ) := by omega
      have hxm : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
      have hxm1' : (x : ℤ) - 1 + 1 = (x : ℤ) := by omega
      have hdx : (x : ℤ) - ((x : ℤ) - 1) = 1 := by omega
      simp only [hox, hoy0, hoy1, hxm, hxm1', hdx, sub_self, add_sub_cancel_left]
      rfl
  · -- Phase `true`
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hmod_x : (((q * (2 * W) + x : ℕ) : ℤ) % 2 = 1) ↔ x % 2 = 1 := by
      rw [hq2W, Int.add_mul_emod_self_left]; omega
    set base : ℤ := ((q * (2 * W) + x : ℕ) : ℤ)
    have hsh := fun dy dx hdx hcond =>
      helicalOfBBM_false_of_shift hW hconf hq_lt hx_lt dy dx hdx hcond
    by_cases hxo : x % 2 = 1
    · have hi1 : (base % 2 = 1) := hmod_x.mpr hxo
      simp only [hi1, ↓reduceIte]
      apply Prod.ext <;> dsimp only
      · by_cases hbd : q = 0 ∨ x = 2 * W - 1
        · rw [bbmStep_true_border_false hconf (by omega)]
          have hc1 : helicalOfBBM W c (base - (2 * W : ℕ)) = (false, false) := by
            rw [show base - (2 * W : ℕ) = base + (-1) * (2 * W : ℤ) + 0 by push_cast; ring]
            exact hsh (-1) 0 (by omega) (by rcases hbd with h | h <;> simp [h])
          have hc2 : helicalOfBBM W c (base - (2 * W : ℕ) + 1) = (false, false) := by
            rw [show base - (2 * W : ℕ) + 1 = base + (-1) * (2 * W : ℤ) + 1 by push_cast; ring]
            exact hsh (-1) 1 (by omega) (by rcases hbd with h | h <;> simp [h])
          have hc3 : helicalOfBBM W c base = (false, false) := by
            rw [show base = base + 0 * (2 * W : ℤ) + 0 by ring]
            exact hsh 0 0 (by omega) (by rcases hbd with h | h <;> simp [h])
          have hc4 : helicalOfBBM W c (base + 1) = (false, false) := by
            rw [show base + 1 = base + 0 * (2 * W : ℤ) + 1 by ring]
            exact hsh 0 1 (by omega) (by rcases hbd with h | h <;> simp [h])
          rw [hc1, hc2, hc3, hc4]; rfl
        · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => hbd (Or.inl hq0)
          have hx1 : x + 1 < 2 * W := by omega
          have he1 : base - (2 * W : ℕ) = (((q - 1) * (2 * W) + x : ℕ) : ℤ) := by
            dsimp only [base]; zify [hq1]; ring
          have he2 : base - (2 * W : ℕ) + 1 = (((q - 1) * (2 * W) + (x + 1) : ℕ) : ℤ) := by
            dsimp only [base]; zify [hq1]; ring
          have he4 : base + 1 = ((q * (2 * W) + (x + 1) : ℕ) : ℤ) := by omega
          rw [he2, he1, he4,
            helicalOfBBM_apply hW c (by omega) hx_lt,
            helicalOfBBM_apply hW c (by omega) hx1,
            helicalOfBBM_apply hW c hq_lt hx_lt,
            helicalOfBBM_apply hW c hq_lt hx1]
          unfold bbmBlockPerm; simp only [bbmStep_def, blkOrigin_def, phaseOff_true,
            pickCorner_def]
          have hox : 2 * (((x : ℤ) - 1) / 2) + 1 = (x : ℤ) := by omega
          have hoy : 2 * (((2 * (q : ℤ)) - 1) / 2) + 1 = 2 * ((q - 1 : ℕ) : ℤ) + 1 := by omega
          have hoy1 : 2 * ((q - 1 : ℕ) : ℤ) + 1 + 1 = 2 * (q : ℤ) := by omega
          have hdy : 2 * (q : ℤ) - (2 * ((q - 1 : ℕ) : ℤ) + 1) = 1 := by omega
          simp only [Nat.cast_add, Nat.cast_one, hox, hoy, hoy1, hdy, sub_self]
          rfl
      · by_cases hbd : q = W - 1 ∨ x = 2 * W - 1
        · rw [bbmStep_true_border_false hconf (by omega)]
          have hc1 : helicalOfBBM W c base = (false, false) := by
            rw [show base = base + 0 * (2 * W : ℤ) + 0 by ring]
            exact hsh 0 0 (by omega) (by rcases hbd with h | h <;> simp [h])
          have hc2 : helicalOfBBM W c (base + 1) = (false, false) := by
            rw [show base + 1 = base + 0 * (2 * W : ℤ) + 1 by ring]
            exact hsh 0 1 (by omega) (by rcases hbd with h | h <;> simp [h])
          have hc3 : helicalOfBBM W c (base + (2 * W : ℕ)) = (false, false) := by
            rw [show base + (2 * W : ℕ) = base + 1 * (2 * W : ℤ) + 0 by push_cast; ring]
            exact hsh 1 0 (by omega) (by rcases hbd with h | h <;> simp [h])
          have hc4 : helicalOfBBM W c (base + 1 + (2 * W : ℕ)) = (false, false) := by
            rw [show base + 1 + (2 * W : ℕ) = base + 1 * (2 * W : ℤ) + 1 by push_cast; ring]
            exact hsh 1 1 (by omega) (by rcases hbd with h | h <;> simp [h])
          rw [hc1, hc2, hc3, hc4]; rfl
        · have hq1 : q + 1 < W := by omega
          have hx1 : x + 1 < 2 * W := by omega
          have he2 : base + 1 = ((q * (2 * W) + (x + 1) : ℕ) : ℤ) := by omega
          have he3 : base + (2 * W : ℕ) = (((q + 1) * (2 * W) + x : ℕ) : ℤ) := by
            dsimp only [base]; push_cast; ring
          have he4 : base + 1 + (2 * W : ℕ) = (((q + 1) * (2 * W) + (x + 1) : ℕ) : ℤ) := by
            dsimp only [base]; push_cast; ring
          rw [he4, he3, he2,
            helicalOfBBM_apply hW c hq_lt hx_lt,
            helicalOfBBM_apply hW c hq_lt hx1,
            helicalOfBBM_apply hW c hq1 hx_lt,
            helicalOfBBM_apply hW c hq1 hx1]
          unfold bbmBlockPerm; simp only [bbmStep_def, blkOrigin_def, phaseOff_true,
            pickCorner_def]
          have hox : 2 * (((x : ℤ) - 1) / 2) + 1 = (x : ℤ) := by omega
          have hoy : 2 * (((2 * (q : ℤ) + 1) - 1) / 2) + 1 = 2 * (q : ℤ) + 1 := by omega
          have hoy1 : 2 * (q : ℤ) + 1 + 1 = 2 * ((q + 1 : ℕ) : ℤ) := by push_cast; ring
          simp only [Nat.cast_add, Nat.cast_one, hox, hoy, hoy1, sub_self]
          rfl
    · have hi0 : ¬(base % 2 = 1) := fun h => hxo (hmod_x.mp h)
      simp only [hi0, ↓reduceIte]
      apply Prod.ext <;> dsimp only
      · by_cases hbd : q = 0 ∨ x = 0
        · rw [bbmStep_true_border_false hconf (by omega)]
          have hc1 : helicalOfBBM W c (base - (2 * W : ℕ) - 1) = (false, false) := by
            rw [show base - (2 * W : ℕ) - 1 = base + (-1) * (2 * W : ℤ) + (-1) by push_cast; ring]
            exact hsh (-1) (-1) (by omega) (by rcases hbd with h | h <;> simp [h])
          have hc2 : helicalOfBBM W c (base - (2 * W : ℕ)) = (false, false) := by
            rw [show base - (2 * W : ℕ) = base + (-1) * (2 * W : ℤ) + 0 by push_cast; ring]
            exact hsh (-1) 0 (by omega) (by rcases hbd with h | h <;> simp [h])
          have hc3 : helicalOfBBM W c (base - 1) = (false, false) := by
            rw [show base - 1 = base + 0 * (2 * W : ℤ) + (-1) by ring]
            exact hsh 0 (-1) (by omega) (by rcases hbd with h | h <;> simp [h])
          have hc4 : helicalOfBBM W c base = (false, false) := by
            rw [show base = base + 0 * (2 * W : ℤ) + 0 by ring]
            exact hsh 0 0 (by omega) (by rcases hbd with h | h <;> simp [h])
          rw [hc1, hc2, hc3, hc4]; rfl
        · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => hbd (Or.inl hq0)
          have hx1 : 1 ≤ x := by omega
          have he1 : base - (2 * W : ℕ) - 1 = (((q - 1) * (2 * W) + (x - 1) : ℕ) : ℤ) := by
            dsimp only [base]; zify [hq1, hx1]; ring
          have he2 : base - (2 * W : ℕ) = (((q - 1) * (2 * W) + x : ℕ) : ℤ) := by
            dsimp only [base]; zify [hq1]; ring
          have he3 : base - 1 = ((q * (2 * W) + (x - 1) : ℕ) : ℤ) := by omega
          rw [he1, he2, he3,
            helicalOfBBM_apply hW c (by omega) (by omega),
            helicalOfBBM_apply hW c (by omega) hx_lt,
            helicalOfBBM_apply hW c hq_lt (by omega),
            helicalOfBBM_apply hW c hq_lt hx_lt]
          unfold bbmBlockPerm; simp only [bbmStep_def, blkOrigin_def, phaseOff_true,
            pickCorner_def]
          have hox : 2 * (((x : ℤ) - 1) / 2) + 1 = ((x - 1 : ℕ) : ℤ) := by omega
          have hox1 : ((x - 1 : ℕ) : ℤ) + 1 = (x : ℤ) := by omega
          have hoy : 2 * (((2 * (q : ℤ)) - 1) / 2) + 1 = 2 * ((q - 1 : ℕ) : ℤ) + 1 := by omega
          have hoy1 : 2 * ((q - 1 : ℕ) : ℤ) + 1 + 1 = 2 * (q : ℤ) := by omega
          have hdx : (x : ℤ) - ((x - 1 : ℕ) : ℤ) = 1 := by omega
          have hdy : 2 * (q : ℤ) - (2 * ((q - 1 : ℕ) : ℤ) + 1) = 1 := by omega
          simp only [hox, hox1, hoy, hoy1, hdx, hdy]
          rfl
      · by_cases hbd : q = W - 1 ∨ x = 0
        · rw [bbmStep_true_border_false hconf (by omega)]
          have hc1 : helicalOfBBM W c (base - 1) = (false, false) := by
            rw [show base - 1 = base + 0 * (2 * W : ℤ) + (-1) by ring]
            exact hsh 0 (-1) (by omega) (by rcases hbd with h | h <;> simp [h])
          have hc2 : helicalOfBBM W c base = (false, false) := by
            rw [show base = base + 0 * (2 * W : ℤ) + 0 by ring]
            exact hsh 0 0 (by omega) (by rcases hbd with h | h <;> simp [h])
          have hc3 : helicalOfBBM W c (base - 1 + (2 * W : ℕ)) = (false, false) := by
            rw [show base - 1 + (2 * W : ℕ) = base + 1 * (2 * W : ℤ) + (-1) by push_cast; ring]
            exact hsh 1 (-1) (by omega) (by rcases hbd with h | h <;> simp [h])
          have hc4 : helicalOfBBM W c (base + (2 * W : ℕ)) = (false, false) := by
            rw [show base + (2 * W : ℕ) = base + 1 * (2 * W : ℤ) + 0 by push_cast; ring]
            exact hsh 1 0 (by omega) (by rcases hbd with h | h <;> simp [h])
          rw [hc1, hc2, hc3, hc4]; rfl
        · have hq1 : q + 1 < W := by omega
          have hx1 : 1 ≤ x := by omega
          have he1 : base - 1 = ((q * (2 * W) + (x - 1) : ℕ) : ℤ) := by omega
          have he3 : base - 1 + (2 * W : ℕ) = (((q + 1) * (2 * W) + (x - 1) : ℕ) : ℤ) := by
            dsimp only [base]; zify [hx1]; ring
          have he4 : base + (2 * W : ℕ) = (((q + 1) * (2 * W) + x : ℕ) : ℤ) := by
            dsimp only [base]; push_cast; ring
          rw [he3, he4, he1,
            helicalOfBBM_apply hW c hq_lt (by omega),
            helicalOfBBM_apply hW c hq_lt hx_lt,
            helicalOfBBM_apply hW c hq1 (by omega),
            helicalOfBBM_apply hW c hq1 hx_lt]
          unfold bbmBlockPerm; simp only [bbmStep_def, blkOrigin_def, phaseOff_true,
            pickCorner_def]
          have hox : 2 * (((x : ℤ) - 1) / 2) + 1 = ((x - 1 : ℕ) : ℤ) := by omega
          have hox1 : ((x - 1 : ℕ) : ℤ) + 1 = (x : ℤ) := by omega
          have hoy : 2 * (((2 * (q : ℤ) + 1) - 1) / 2) + 1 = 2 * (q : ℤ) + 1 := by omega
          have hoy1 : 2 * (q : ℤ) + 1 + 1 = 2 * ((q + 1 : ℕ) : ℤ) := by push_cast; ring
          have hdx : (x : ℤ) - ((x - 1 : ℕ) : ℤ) = 1 := by omega
          simp only [hox, hox1, hoy, hoy1, hdx, sub_self]
          rfl

private theorem helicalMargolusRun_of_confined {W : ℕ} (hW : 0 < W) :
    ∀ (m : ℕ) (ph : Bool) (c : BBMConfig),
      (∀ j < m, ConfinedIn W W (bbmRunFrom j ph c)) →
      helicalMargolusRun bbmBlockPerm (2 * W) ph m (helicalOfBBM W c) =
        helicalOfBBM W (bbmRunFrom m ph c) := by
  intro m
  induction m with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    intro ph c hconf
    simp only [helicalMargolusRun_succ, bbmRunFrom_succ]
    rw [helicalMargolusStep_of_confined hW ph c (hconf 0 (Nat.zero_lt_succ m))]
    exact ih (!ph) (bbmStep ph c) (fun j hj => hconf (j + 1) (Nat.succ_lt_succ hj))

/-! ### Part 4: Polynomial-Time Reduction and Theorem 20 (`thm:1d-rca-completeness`) -/

/-- Recover `W` from `p = 2 * W * W` in unary polynomial time without `Nat.sqrt`. -/
@[expose] def findHalfSqrt (p : ℕ) : ℕ :=
  ((List.range (p + 1)).filter fun w => decide (2 * w * w = p)).getD 0 0

private theorem findHalfSqrt_sq (W : ℕ) : findHalfSqrt (2 * W * W) = W := by
  unfold findHalfSqrt
  have hmem : W ∈ (List.range (2 * W * W + 1)).filter fun w => decide (2 * w * w = 2 * W * W) := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨by rcases W with _ | W <;> nlinarith, by simp⟩
  have hall : ∀ w ∈ (List.range (2 * W * W + 1)).filter fun w => decide (2 * w * w = 2 * W * W),
      w = W := by
    intro w hw
    rw [List.mem_filter] at hw
    have heq : 2 * w * w = 2 * W * W := of_decide_eq_true hw.2
    nlinarith
  cases hf : (List.range (2 * W * W + 1)).filter fun w => decide (2 * w * w = 2 * W * W) with
  | nil => rw [hf] at hmem; simp at hmem
  | cons a rest =>
    rw [hf] at hall
    exact hall a List.mem_cons_self

private theorem computableInPolyTime_findHalfSqrt :
    ComputableInPolyTime findHalfSqrt encUnary encUnary := by
  have hrng : ComputableInPolyTime (fun p : ℕ => List.range (p + 1)) encUnary (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1)))
  have hp : ComputableInPolyTime (fun q : ℕ × ℕ => q.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have hw : ComputableInPolyTime (fun q : ℕ × ℕ => q.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have h2ww : ComputableInPolyTime (fun q : ℕ × ℕ => 2 * q.2 * q.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hw)).prod hw)
  have htest := ComputableInPolyTime.decide_eq' h2ww hp
  have hfilt : ComputableInPolyTime
      (fun p : ℕ => (List.range (p + 1)).filter fun w => decide (2 * w * w = p))
      encUnary (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrng htest
  exact ComputableInPolyTime.listGetDWithInput hfilt (ComputableInPolyTime.const 0) 0

/-- Extract the row-major `4 * W * W` BBM bitstring from a length-`(2 * W * W)` 1D tape. -/
noncomputable def oneDimExtractBBMBits (tape : List Univ1DState) : List Bool :=
  let W := findHalfSqrt tape.length
  let rw := 2 * W
  (List.range (4 * W * W)).map fun idx =>
    let x := idx % rw
    let y := idx / rw
    let q := y / 2
    let cell := tape.getD (q * rw + x) univ1DDefault
    if y % 2 = 0 then cell.1 else cell.2.1

/-- Output post-processor `r₁` for Theorem 20: decodes the final periodic 1D tape, extracts its
`2W × 2W` BBM grid bits, and applies `bbmReadOutput`. -/
noncomputable def oneDimReadOutput (u : List Bool) : List Bool :=
  match decTapeFixed.decode u with
  | some tape => bbmReadOutput (oneDimExtractBBMBits tape)
  | none => []

private theorem computableInPolyTime_oneDimExtractBBMBits :
    ComputableInPolyTime oneDimExtractBBMBits (encList encStateFixed) encBits := by
  let encL := encList encStateFixed
  have hW : ComputableInPolyTime (fun tape : List Univ1DState => findHalfSqrt tape.length)
      encL encUnary :=
    computableInPolyTime_findHalfSqrt.comp (ComputableInPolyTime.length_list encStateFixed)
  have h4WW : ComputableInPolyTime
      (fun tape : List Univ1DState => 4 * findHalfSqrt tape.length * findHalfSqrt tape.length)
      encL encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 4).prod hW)).prod hW)
  have hrng : ComputableInPolyTime
      (fun tape : List Univ1DState =>
        List.range (4 * findHalfSqrt tape.length * findHalfSqrt tape.length))
      encL (encList encUnary) :=
    ComputableInPolyTime.range.comp h4WW
  let encQ := encPair encL encUnary
  have hL : ComputableInPolyTime (fun q : List Univ1DState × ℕ => q.1) encQ encL :=
    ComputableInPolyTime.fst encL encUnary
  have hidx : ComputableInPolyTime (fun q : List Univ1DState × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd encL encUnary
  have hrw : ComputableInPolyTime (fun q : List Univ1DState × ℕ => 2 * findHalfSqrt q.1.length)
      encQ encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod (hW.comp hL))
  have hx := ComputableInPolyTime.unary_mod.comp (hidx.prod hrw)
  have hy := ComputableInPolyTime.unary_div.comp (hidx.prod hrw)
  have hq := ComputableInPolyTime.unary_div.comp (hy.prod (ComputableInPolyTime.const 2))
  have hpos := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp (hq.prod hrw)).prod hx)
  have hcell := ComputableInPolyTime.listGetDWithInput hL hpos univ1DDefault
  have hyEven : ComputableInPolyTime
      (fun q : List Univ1DState × ℕ => decide ((q.2 / (2 * findHalfSqrt q.1.length)) % 2 = 0))
      encQ encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_mod.comp (hy.prod (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.const 0)
  have hpick : ComputableInPolyTime
      (fun p : Bool × Univ1DState => if p.1 then p.2.1 else p.2.2.1)
      (encPair encBool encStateFixed) encBool :=
    ComputableInPolyTime.of_finite _
  have hbody : ComputableInPolyTime
      (fun q : List Univ1DState × ℕ =>
        (fun (L : List Univ1DState) (idx : ℕ) =>
          let rw := 2 * findHalfSqrt L.length
          let x := idx % rw
          let y := idx / rw
          let cell := L.getD (y / 2 * rw + x) univ1DDefault
          if y % 2 = 0 then cell.1 else cell.2.1) q.1 q.2)
      encQ encBool :=
    (hpick.comp (hyEven.prod hcell)).of_enc_eq fun q => congrArg encBool (by
      simp only [Function.comp_apply]
      by_cases h : (q.2 / (2 * findHalfSqrt q.1.length)) % 2 = 0 <;> simp [h])
  have hlist : ComputableInPolyTime oneDimExtractBBMBits encL (encList encBool) :=
    (ComputableInPolyTime.mapWithInput hrng hbody).of_enc_eq fun _ =>
      congrArg (encList encBool) rfl
  exact ((bits_encList_polyTime encBool).2.comp hlist).of_enc_eq fun _ => by
    simp only [Function.comp_apply]

private theorem computableInPolyTime_oneDimReadOutput :
    ComputableInPolyTime oneDimReadOutput encBits encBits := by
  let encL := encList encStateFixed
  have hbody : ComputableInPolyTime
      (fun p : List Bool × List Univ1DState =>
        (fun (_ : List Bool) (tape : List Univ1DState) =>
          bbmReadOutput (oneDimExtractBBMBits tape)) p.1 p.2)
      (encPair encBits encL) encBits :=
    (computableInPolyTime_bbmReadOutput.comp
      (computableInPolyTime_oneDimExtractBBMBits.comp
        (ComputableInPolyTime.snd encBits encL))).of_enc_eq fun _ => rfl
  exact (decTapeFixed.computable.optionElimWithInput (ComputableInPolyTime.const [])
    hbody).of_enc_eq fun u => congrArg encBits (by
    unfold oneDimReadOutput
    cases decTapeFixed.decode u <;> rfl)

/-- Build the initial length-`(2 * W * W)` 1D tape from `(W, bits)` using `strobePattern`. -/
noncomputable def buildInit1DTape (W : ℕ) (bits : List Bool) : List Univ1DState :=
  let p := 2 * W * W
  let rw := 2 * W
  let stPat := strobePattern p (W + 1)
  (List.range p).map fun j =>
    let q := j / rw
    let x := j % rw
    let top := bits.getD ((2 * q) * rw + x) false
    let bot := bits.getD ((2 * q + 1) * rw + x) false
    (top, bot, decide (j % 2 = 0), stPat.getD j strobeDefault)

/-- Input reduction `r₂` for Theorem 20: composes Theorem 14's `bbmHardReduceTuple` with
Theorem 19's helical 1D encoding and strobe pattern. -/
noncomputable def oneDimHardReduce (w : List Bool) : List Bool :=
  let t := bbmHardReduceTuple w
  let W := t.1
  let steps := t.2.1
  let bits := t.2.2
  enc1DRCAInstance (steps * (W + 1), buildInit1DTape W bits)

private theorem computableInPolyTime_buildInit1DTape :
    ComputableInPolyTime (fun p : ℕ × List Bool => buildInit1DTape p.1 p.2)
      (encPair encUnary encBits) (encList encStateFixed) := by
  let encP := encPair encUnary encBits
  have hW : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encP encUnary :=
    ComputableInPolyTime.fst encUnary encBits
  have hbits : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encP encBits :=
    ComputableInPolyTime.snd encUnary encBits
  have hp : ComputableInPolyTime (fun p : ℕ × List Bool => 2 * p.1 * p.1) encP encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hW)).prod hW)
  have hW1 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 1) encP encUnary :=
    ComputableInPolyTime.unary_add.comp (hW.prod (ComputableInPolyTime.const 1))
  have hstPat : ComputableInPolyTime
      (fun p : ℕ × List Bool => strobePattern (2 * p.1 * p.1) (p.1 + 1))
      encP (encList (encFinite StrobeCell)) :=
    (computableInPolyTime_strobePattern.comp (hp.prod hW1)).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  let encCtx := encPair encUnary (encPair encBits (encList (encFinite StrobeCell)))
  have hctx : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.1, p.2, strobePattern (2 * p.1 * p.1) (p.1 + 1)))
      encP encCtx :=
    hW.prod (hbits.prod hstPat)
  let encQ := encPair encCtx encUnary
  have hqW : ComputableInPolyTime (fun q : (ℕ × List Bool × List StrobeCell) × ℕ => q.1.1)
      encQ encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst encCtx encUnary)
  have hqB : ComputableInPolyTime (fun q : (ℕ × List Bool × List StrobeCell) × ℕ => q.1.2.1)
      encQ encBits :=
    (ComputableInPolyTime.fst encBits _).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst encCtx encUnary))
  have hqS : ComputableInPolyTime (fun q : (ℕ × List Bool × List StrobeCell) × ℕ => q.1.2.2)
      encQ (encList (encFinite StrobeCell)) :=
    (ComputableInPolyTime.snd encBits _).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst encCtx encUnary))
  have hqj : ComputableInPolyTime (fun q : (ℕ × List Bool × List StrobeCell) × ℕ => q.2)
      encQ encUnary :=
    ComputableInPolyTime.snd encCtx encUnary
  have hqrw := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hqW)
  have hqq := ComputableInPolyTime.unary_div.comp (hqj.prod hqrw)
  have hqx := ComputableInPolyTime.unary_mod.comp (hqj.prod hqrw)
  have h2q := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hqq)
  have h2q1 := ComputableInPolyTime.unary_add.comp (h2q.prod (ComputableInPolyTime.const 1))
  have htop := ComputableInPolyTime.bitsGetDWithInput hqB
    (ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (h2q.prod hqrw)).prod hqx)) false
  have hbot := ComputableInPolyTime.bitsGetDWithInput hqB
    (ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (h2q1.prod hqrw)).prod hqx)) false
  have hpar := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.unary_mod.comp (hqj.prod (ComputableInPolyTime.const 2)))
    (ComputableInPolyTime.const 0)
  have hst := ComputableInPolyTime.listGetDWithInput hqS hqj strobeDefault
  have hmk : ComputableInPolyTime (fun x : Univ1DState => x)
      (encPair encBool (encPair encBool (encPair encBool (encFinite StrobeCell)))) encStateFixed :=
    ComputableInPolyTime.of_finite id
  have hcell : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List StrobeCell) × ℕ =>
        let rw := 2 * q.1.1
        let qq := q.2 / rw
        let x := q.2 % rw
        (q.1.2.1.getD ((2 * qq) * rw + x) false,
         q.1.2.1.getD ((2 * qq + 1) * rw + x) false,
         decide (q.2 % 2 = 0),
         q.1.2.2.getD q.2 strobeDefault))
      encQ encStateFixed :=
    (hmk.comp (htop.prod (hbot.prod (hpar.prod hst)))).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  exact (ComputableInPolyTime.mapWith hcell hctx (ComputableInPolyTime.range.comp hp)).of_enc_eq
    fun _ => congrArg (encList encStateFixed) (by
      simp only [Function.comp_apply]
      unfold buildInit1DTape
      rfl)

private theorem computableInPolyTime_oneDimHardReduce :
    ComputableInPolyTime oneDimHardReduce encBits encBits := by
  have ht := computableInPolyTime_bbmHardReduceTuple
  have hW := ht.fst'
  have hsteps := ht.snd'.fst'
  have hbits := ht.snd'.snd'
  have hW1Bin : ComputableInPolyTime (fun w => (bbmHardReduceTuple w).1 + 1) encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp (hW.prod (ComputableInPolyTime.const 1)))
  have htotalSteps := ComputableInPolyTime.binary_mul.comp (hsteps.prod hW1Bin)
  have htape := computableInPolyTime_buildInit1DTape.comp (hW.prod hbits)
  exact ((ComputableInPolyTime.of_eq (f := enc1DRCAInstance) (encOut := encBits)
    fun _ => rfl).comp (htotalSteps.prod htape)).of_enc_eq fun _ => by
      simp only [Function.comp_apply, oneDimHardReduce]

/-- **Theorem 20 (`thm:1d-rca-completeness`)**: Iterating the fixed, unconditionally reversible
one-dimensional cellular automaton `univ1DRCA` on finite spatially periodic tapes
(`oneDimRCAProblem`) is complete for `IB_canon` under both polynomial-time functional many-one
reductions and polynomial-time functional Turing reductions. -/
public theorem thm_1d_rca_completeness :
    oneDimRCAProblem ∈ IB_canon ∧
    (∀ F ∈ IB_canon, PolyTimeManyOneFuncRed F oneDimRCAProblem) ∧
    (∀ F ∈ IB_canon, PolyTimeTuringFuncRed F oneDimRCAProblem) := by
  have hred : PolyTimeManyOneFuncRed iterRevCircuitProblem oneDimRCAProblem := by
    refine ⟨oneDimReadOutput, oneDimHardReduce,
      computableInPolyTime_oneDimReadOutput, computableInPolyTime_oneDimHardReduce, fun w => ?_⟩
    obtain ⟨hW, cfg, heven, hbits, hconf, hread⟩ := bbmHardReduceTuple_spec w
    unfold oneDimHardReduce
    set t := bbmHardReduceTuple w
    set W := t.1
    set steps := t.2.1
    set bits := t.2.2
    set p := 2 * W * W
    have hp_pos : 0 < p := by change 0 < 2 * W * W; nlinarith
    have hp_even : p % 2 = 0 := by
      change (2 * W * W) % 2 = 0; rw [Nat.mul_assoc]; exact Nat.mul_mod_right 2 (W * W)
    have hpt : W + 1 ≤ 3 * p := by change W + 1 ≤ 3 * (2 * W * W); nlinarith
    rw [oneDimRCAProblem_enc (steps * (W + 1)) (buildInit1DTape W bits)]
    unfold oneDimReadOutput
    rw [decTapeFixed.decode_enc]
    have hlen_init : (buildInit1DTape W bits).length = p := by
      simp [buildInit1DTape, p]
    have hne_init : buildInit1DTape W bits ≠ [] := by
      intro h; rw [h] at hlen_init; simp at hlen_init; omega
    set finalTape := univ1DStep^[steps * (W + 1)] (buildInit1DTape W bits)
    have hlen_final : finalTape.length = p := by
      rw [length_univ1DStep_iter, hlen_init]
    have hrep_init : repeatPat (buildInit1DTape W bits) univ1DDefault =
        fun i : ℤ =>
          ((helicalOfBBM W cfg i).1, (helicalOfBBM W cfg i).2,
           decide (i % 2 = 0), repeatPat (strobePattern p (W + 1)) strobeDefault i) := by
      have hperL : SpatiallyRepeating p (repeatPat (buildInit1DTape W bits) univ1DDefault) := by
        simpa [hlen_init] using repeatPat_spatiallyRepeating (buildInit1DTape W bits) univ1DDefault
      have hperR : SpatiallyRepeating p (fun i : ℤ =>
          ((helicalOfBBM W cfg i).1, (helicalOfBBM W cfg i).2,
           decide (i % 2 = 0), repeatPat (strobePattern p (W + 1)) strobeDefault i)) := by
        intro i
        have hg : helicalOfBBM W cfg (i + (p : ℤ)) = helicalOfBBM W cfg i :=
          helicalOfBBM_spatiallyRepeating W cfg i
        have hs : SpatiallyRepeating p (repeatPat (strobePattern p (W + 1)) strobeDefault) := by
          simpa [length_strobePattern] using
            repeatPat_spatiallyRepeating (strobePattern p (W + 1)) strobeDefault
        have hpar : decide ((i + (p : ℤ)) % 2 = 0) = decide (i % 2 = 0) := by
          rw [show (i + (p : ℤ)) % 2 = i % 2 by omega]
        dsimp only
        rw [hg, hpar, hs i]
      funext i
      set j : ℕ := (i % (p : ℤ)).toNat
      have hj_lt : j < p := by
        have hnn : 0 ≤ i % (p : ℤ) := Int.emod_nonneg i (by omega)
        have hlt : i % (p : ℤ) < p := Int.emod_lt_of_pos i (by omega)
        omega
      rw [spatiallyRepeating_eq_mod hp_pos hperL i, spatiallyRepeating_eq_mod hp_pos hperR i]
      have hL : repeatPat (buildInit1DTape W bits) univ1DDefault (j : ℤ) =
          (buildInit1DTape W bits).getD j univ1DDefault := by
        simp only [repeatPat_def]
        rw [hlen_init]
        simp only [show p ≠ 0 by omega, ↓reduceIte,
          Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ j) (by omega : (j : ℤ) < p), Int.toNat_natCast]
      have hS : repeatPat (strobePattern p (W + 1)) strobeDefault (j : ℤ) =
          (strobePattern p (W + 1)).getD j strobeDefault := by
        simp only [repeatPat_def]
        rw [length_strobePattern]
        simp only [show p ≠ 0 by omega, ↓reduceIte,
          Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ j) (by omega : (j : ℤ) < p), Int.toNat_natCast]
      rw [hL, hS]
      unfold buildInit1DTape
      have hj_map : j < ((List.range p).map fun j =>
          let q := j / (2 * W)
          let x := j % (2 * W)
          (bits.getD ((2 * q) * (2 * W) + x) false,
           bits.getD ((2 * q + 1) * (2 * W) + x) false,
           decide (j % 2 = 0),
           (strobePattern p (W + 1)).getD j strobeDefault)).length := by simp [hj_lt]
      rw [List.getD, List.getElem?_eq_getElem hj_map, Option.getD_some,
        List.getElem_map, List.getElem_range]
      set q := j / (2 * W)
      set x := j % (2 * W)
      have hq_lt : q < W := Nat.div_lt_of_lt_mul (by change j < 2 * W * W at hj_lt; linarith)
      have hx_lt : x < 2 * W := Nat.mod_lt j (by omega)
      have hj_eq : j = q * (2 * W) + x := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod j (2 * W)).symm
      have hg_j : helicalOfBBM W cfg (j : ℤ) = (cfg (x, 2 * q), cfg (x, 2 * q + 1)) := by
        rw [show (j : ℤ) = ((q * (2 * W) + x : ℕ) : ℤ) by rw [hj_eq]]
        exact helicalOfBBM_apply hW cfg hq_lt hx_lt
      rw [hg_j]
      have htop_eq : bits.getD ((2 * q) * (2 * W) + x) false = cfg (x, 2 * q) := by
        rw [hbits]
        simp only [bitsOfBBMGrid_def, restrictGrid_cell]
        have hlt_b : (2 * q) * (2 * W) + x < 4 * W * W := by nlinarith
        have hlt_m : (2 * q) * (2 * W) + x <
            (List.map (fun idx => if h : idx < 4 * W * W then
              ({ cell := fun x y => cfg (x.val, y.val) } : BBMGrid W W).cell
                ⟨idx % (2 * W), Nat.mod_lt _ (by omega)⟩
                ⟨idx / (2 * W), Nat.div_lt_of_lt_mul (by nlinarith)⟩ else false)
              (List.range (4 * W * W))).length := by simp [hlt_b]
        rw [List.getD, List.getElem?_eq_getElem hlt_m, Option.getD_some,
          List.getElem_map, List.getElem_range]
        simp only [hlt_b, ↓reduceDIte]
        have hd : ((2 * q) * (2 * W) + x) / (2 * W) = 2 * q := by
          rw [Nat.mul_comm (2 * q) (2 * W), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt hx_lt, add_zero]
        have hm : ((2 * q) * (2 * W) + x) % (2 * W) = x := by
          rw [Nat.mul_comm (2 * q) (2 * W), Nat.mul_add_mod, Nat.mod_eq_of_lt hx_lt]
        rw [hd, hm]; push_cast; rfl
      have hbot_eq : bits.getD ((2 * q + 1) * (2 * W) + x) false = cfg (x, 2 * q + 1) := by
        rw [hbits]; simp only [bitsOfBBMGrid_def, restrictGrid_cell]
        have hlt_b : (2 * q + 1) * (2 * W) + x < 4 * W * W := by nlinarith
        have hlt_m : (2 * q + 1) * (2 * W) + x <
            (List.map (fun idx => if h : idx < 4 * W * W then
              ({ cell := fun x y => cfg (x.val, y.val) } : BBMGrid W W).cell
                ⟨idx % (2 * W), Nat.mod_lt _ (by omega)⟩
                ⟨idx / (2 * W), Nat.div_lt_of_lt_mul (by nlinarith)⟩ else false)
              (List.range (4 * W * W))).length := by simp [hlt_b]
        rw [List.getD, List.getElem?_eq_getElem hlt_m, Option.getD_some,
          List.getElem_map, List.getElem_range]
        simp only [hlt_b, ↓reduceDIte]
        have hd : ((2 * q + 1) * (2 * W) + x) / (2 * W) = 2 * q + 1 := by
          rw [Nat.mul_comm (2 * q + 1) (2 * W), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt hx_lt, add_zero]
        have hm : ((2 * q + 1) * (2 * W) + x) % (2 * W) = x := by
          rw [Nat.mul_comm (2 * q + 1) (2 * W), Nat.mul_add_mod, Nat.mod_eq_of_lt hx_lt]
        rw [hd, hm]; push_cast; rfl
      have hpar_eq : decide (j % 2 = 0) = decide ((j : ℤ) % 2 = 0) := by
        simp only [decide_eq_decide]; omega
      dsimp only; rw [htop_eq, hbot_eq, hpar_eq]
    have hdim := thm_dim_redux bbmBlockPerm hW hp_pos hpt (helicalOfBBM W cfg)
    have hhel := helicalMargolusRun_of_confined hW steps false cfg hconf
    have hextract : oneDimExtractBBMBits finalTape =
        bitsOfBBMGrid hW hW (restrictGrid W W (bbmRun steps cfg)) := by
      unfold oneDimExtractBBMBits; simp only [bitsOfBBMGrid_def, restrictGrid_cell]
      rw [hlen_final, findHalfSqrt_sq W]
      apply List.map_congr_left
      intro idx hidx; rw [List.mem_range] at hidx
      set x := idx % (2 * W); set y := idx / (2 * W); set q := y / 2
      have hx_lt : x < 2 * W := Nat.mod_lt idx (by omega)
      have hy_lt : y < 2 * W := Nat.div_lt_of_lt_mul (by nlinarith)
      have hq_lt : q < W := by omega
      have hpos_lt : q * (2 * W) + x < p := by change q * (2 * W) + x < 2 * W * W; nlinarith
      have hcell_eq : finalTape.getD (q * (2 * W) + x) univ1DDefault =
          (dimReduxRCA bbmBlockPerm).step^[steps * (W + 1)]
            (repeatPat (buildInit1DTape W bits) univ1DDefault)
            ((q * (2 * W) + x : ℕ) : ℤ) := by
        have hrep := repeatPat_univ1DStep_iter (steps * (W + 1)) (buildInit1DTape W bits) hne_init
        change repeatPat finalTape univ1DDefault =
          (dimReduxRCA bbmBlockPerm).step^[steps * (W + 1)]
            (repeatPat (buildInit1DTape W bits) univ1DDefault) at hrep
        have hval := congrFun hrep ((q * (2 * W) + x : ℕ) : ℤ)
        simp only [repeatPat_def] at hval; rw [hlen_final] at hval
        simp only [show p ≠ 0 by omega, ↓reduceIte,
          Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (q * (2 * W) + x : ℕ))
            (by omega : ((q * (2 * W) + x : ℕ) : ℤ) < p), Int.toNat_natCast] at hval
        exact hval
      simp only [hidx, ↓reduceDIte]
      rw [hcell_eq, hrep_init]
      have hsim := hdim.1 steps ((q * (2 * W) + x : ℕ) : ℤ)
      simp only [heven, ↓reduceIte] at hsim
      rw [hhel] at hsim
      have hg_fin := helicalOfBBM_apply hW (bbmRunFrom steps false cfg) hq_lt hx_lt
      by_cases hye : y % 2 = 0
      · simp only [hye, ↓reduceIte]; rw [hsim.1, hg_fin]; simp only [bbmRun_def]
        congr 1; exact Prod.ext rfl (by omega)
      · simp only [hye, ↓reduceIte]; rw [hsim.2, hg_fin]; simp only [bbmRun_def]
        congr 1; exact Prod.ext rfl (by omega)
    dsimp only; rw [hextract, hread]
  have hm_hard : ∀ F ∈ IB_canon, PolyTimeManyOneFuncRed F oneDimRCAProblem :=
    fun F hF => (obs_circuit_completeness.2.1 F hF).trans hred
  have ht_hard : ∀ F ∈ IB_canon, PolyTimeTuringFuncRed F oneDimRCAProblem :=
    fun F hF => PolyTimeTuringFuncRed.of_manyOne_of_len_le length_oneDimRCAProblem_le (hm_hard F hF)
  exact ⟨oneDimRCAProblem_mem_IB, hm_hard, ht_hard⟩

end Papers.arxiv_2112_11607
