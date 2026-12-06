module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Devillers, Ronny Tredup, "Some
   Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues",
   arXiv:2112.03605, https://arxiv.org/abs/2112.03605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2112_03605.EllipsoidLP
public import Papers.arxiv_2112_03605.FinLTS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Separation Synthesis and Witness Extraction (Lemma 2(4))

This module proves Lemma 2 (`lem:badouel`), part 4 of Devillers and Tredup (`arXiv:2112.03605`):
for finite deterministic LTSs (`FinLTS`), deciding SSP, ESSP, and realization belongs to `P`, and
exact `ℕ`-valued witness region sets can be synthesized in polynomial time via Khachiyan's
ellipsoid decider and exact rational witness extraction (`Papers.arxiv_2112_03605.EllipsoidLP`).

## Main definitions

* `FinRegion`, `encFinRegion`: encodable `ℕ`-valued region `(sup, con, pro)`.
* `FinLTS.hasSSPBool`, `FinLTS.hasESSPBool`, `FinLTS.hasSepPropBool`: polynomial-time deciders.
* `FinLTS.computeSSPWitness`, `FinLTS.computeESSPWitness`, `FinLTS.computeRealizationWitness`:
  polynomial-time region witness synthesizers.
* `FinLTS.SSPProblem`, `FinLTS.ESSPProblem`, `FinLTS.RealizationProblem`: decision problems.

## Main results

* `FinLTS.SSPProblem_mem_P`, `FinLTS.ESSPProblem_mem_P`, `FinLTS.RealizationProblem_mem_P`:
  Lemma 2 (`lem:badouel`), part 4 (decision in `P`).
* `FinLTS.computeSSPWitness_spec`, `FinLTS.computeSSPWitness_sound`,
  `FinLTS.computeESSPWitness_spec`, `FinLTS.computeESSPWitness_sound`,
  `FinLTS.computeRealizationWitness_spec`, and their `ComputableInPolyTime` certificates:
  Lemma 2 (`lem:badouel`), part 4 (polynomial-time witness synthesis).

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
* E. Badouel, L. Bernardinello, and P. Darondeau, *Petri Net Synthesis*, Springer (2015).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Finset
open Turing.MultiTapeTM ComputableInPolyTime
open EllipsoidLP

/-- Encodable finite representation of a region `R = (sup, con, pro)` with binary `ℕ` entries. -/
@[ext]
structure FinRegion where
  /-- Support values `sup(0), ..., sup(|S|-1)`. -/
  sup : List ℕ
  /-- Consume weights `con(0), ..., con(|E|-1)`. -/
  con : List ℕ
  /-- Produce weights `pro(0), ..., pro(|E|-1)`. -/
  pro : List ℕ
  deriving DecidableEq, Repr

/-- Multi-tape encoding of `FinRegion`. -/
enc_structure encFinRegion : FinRegion where
  sup : (encList encNat),
  con : (encList encNat),
  pro : (encList encNat)

namespace FinRegion

/-- Validation predicate for a `FinRegion` against `A`. -/
@[expose] def IsValidFor (R : FinRegion) (A : FinLTS) : Prop :=
  R.sup.length = A.numStates ∧
  R.con.length = A.numEvents ∧
  R.pro.length = A.numEvents ∧
  ∀ t ∈ A.edges,
    R.con.getD t.2.1 0 ≤ R.sup.getD t.1 0 ∧
    R.sup.getD t.2.2 0 = R.sup.getD t.1 0 - R.con.getD t.2.1 0 + R.pro.getD t.2.1 0

/-- Build a semantic `Region (A.toDetLTS h.1)` from a validated `FinRegion`. -/
@[expose] def toRegion {A : FinLTS} (h : A.WellFormed)
    (R : FinRegion) (hR : R.IsValidFor A) : Region (A.toDetLTS h.1) where
  sup s := R.sup.getD s.1 0
  con e := R.con.getD e.1 0
  pro e := R.pro.getD e.1 0
  edge_le s e s' hedge := (hR.2.2.2 _ ((FinLTS.toDetLTS_hasEdge_iff h s s' e).mp hedge)).1
  edge_eq s e s' hedge := (hR.2.2.2 _ ((FinLTS.toDetLTS_hasEdge_iff h s s' e).mp hedge)).2

end FinRegion

namespace FinLTS

/-! ### Region LP encoding and SSP/ESSP deciders -/

/-- Total number of LP variables for a region of `A`: `sup(0..nS-1), con(0..nE-1), pro(0..nE-1)`.
-/
@[expose] def regionVarCount (A : FinLTS) : ℕ :=
  A.numStates + 2 * A.numEvents

/-- Indicator coefficient `(if j == idx then c else 0)`. -/
@[expose] def indCoeff (j idx : ℕ) (c : ℤ) : ℤ :=
  if j == idx then c else 0

/-- Inequality `con(e) - sup(s) ≤ 0` for an edge `(s, e, s')`. -/
@[expose] def edgeLeIneq (nS nE : ℕ) (t : FinEdge) : LinearInequality :=
  ⟨(List.range (nS + 2 * nE)).map fun j =>
      indCoeff j (nS + t.2.1) 1 - indCoeff j t.1 1, 0⟩

/-- Inequality `sup(s') - sup(s) + con(e) - pro(e) ≤ 0` for an edge `(s, e, s')`. -/
@[expose] def edgeEqPosIneq (nS nE : ℕ) (t : FinEdge) : LinearInequality :=
  ⟨(List.range (nS + 2 * nE)).map fun j =>
      indCoeff j t.2.2 1 - indCoeff j t.1 1 + indCoeff j (nS + t.2.1) 1 -
        indCoeff j (nS + nE + t.2.1) 1, 0⟩

/-- Base region inequality system (excluding nonnegativity) for all edges of `A`. -/
@[expose] def regionBaseLP (A : FinLTS) : List LinearInequality :=
  A.edges.flatMap fun t =>
    [edgeLeIneq A.numStates A.numEvents t,
     edgeEqPosIneq A.numStates A.numEvents t,
     negateIneq (edgeEqPosIneq A.numStates A.numEvents t)]

/-- Separation inequality `sup(s₂) - sup(s₁) ≤ -1` (i.e. `sup(s₁) ≥ sup(s₂) + 1`). -/
@[expose] def ssaSepIneq (nS nE s₁ s₂ : ℕ) : LinearInequality :=
  ⟨(List.range (nS + 2 * nE)).map fun j =>
      indCoeff j s₂ 1 - indCoeff j s₁ 1, -1⟩

/-- Separation inequality `sup(s) - con(e) ≤ -1` (i.e. `con(e) ≥ sup(s) + 1`). -/
@[expose] def essaSepIneq (nS nE e s : ℕ) : LinearInequality :=
  ⟨(List.range (nS + 2 * nE)).map fun j =>
      indCoeff j s 1 - indCoeff j (nS + e) 1, -1⟩

/-- Region LP for solving SSA `(s₁, s₂)` with `sup(s₁) ≥ sup(s₂) + 1`. -/
@[expose] def ssaLP (A : FinLTS) (s₁ s₂ : ℕ) : List LinearInequality :=
  ssaSepIneq A.numStates A.numEvents s₁ s₂ :: regionBaseLP A

/-- Region LP for solving ESSA `(e, s)` with `con(e) ≥ sup(s) + 1`. -/
@[expose] def essaLP (A : FinLTS) (e s : ℕ) : List LinearInequality :=
  essaSepIneq A.numStates A.numEvents e s :: regionBaseLP A

/-- Polynomial-time decider for solvability of SSA `(s₁, s₂)` in `A`. -/
@[expose] def solvesSSABool (A : FinLTS) (s₁ s₂ : ℕ) : Bool :=
  lpFeasible (ssaLP A s₁ s₂ ++ nonnegRows (regionVarCount A)) ||
    lpFeasible (ssaLP A s₂ s₁ ++ nonnegRows (regionVarCount A))

/-- Polynomial-time decider for `HasSSP` on `A`. -/
@[expose] def hasSSPBool (A : FinLTS) : Bool :=
  (List.range A.numStates).all fun s₁ =>
    (List.range A.numStates).all fun s₂ =>
      decide (s₁ = s₂) || solvesSSABool A s₁ s₂

/-- Polynomial-time decider for solvability of ESSA `(e, s)` in `A`. -/
@[expose] def solvesESSABool (A : FinLTS) (e s : ℕ) : Bool :=
  lpFeasible (essaLP A e s ++ nonnegRows (regionVarCount A))

/-- Polynomial-time decider for `HasESSP` on `A`. -/
@[expose] def hasESSPBool (A : FinLTS) : Bool :=
  (List.range A.numEvents).all fun e =>
    (List.range A.numStates).all fun s =>
      (A.deltaNat s e).isSome || solvesESSABool A e s

/-- Polynomial-time decider for the separation property corresponding to `kind`. -/
@[expose] def hasSepPropBool (kind : ImplKind) (A : FinLTS) : Bool :=
  match kind with
  | .embedding => A.hasSSPBool
  | .langSim => A.hasESSPBool
  | .realization => A.hasSSPBool && A.hasESSPBool

private lemma sum_indCoeff_mul {N idx : ℕ} (hidx : idx < N) (c : ℤ) (x : ℕ → ℚ) :
    ∑ j ∈ Finset.range N, (indCoeff j idx c : ℚ) * x j = (c : ℚ) * x idx := by
  have hterm : ∀ j ∈ Finset.range N,
      (indCoeff j idx c : ℚ) * x j = if j = idx then (c : ℚ) * x idx else 0 := by
    intro j _
    unfold indCoeff
    by_cases h : j = idx
    · subst h; simp
    · have hb : (j == idx) = false := beq_false_of_ne h
      simp [h, hb]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hidx)]

private lemma eval_edgeLeIneq {nS nE : ℕ} {t : FinEdge}
    (hs : t.1 < nS) (he : t.2.1 < nE) (x : ℕ → ℚ) :
    ∑ j ∈ Finset.range (edgeLeIneq nS nE t).coeffs.length,
      ((edgeLeIneq nS nE t).coeffs.getD j 0 : ℚ) * x j =
      x (nS + t.2.1) - x t.1 := by
  simp only [edgeLeIneq, List.length_map, List.length_range]
  have hterm : ∀ j ∈ Finset.range (nS + 2 * nE),
      (((List.range (nS + 2 * nE)).map fun j =>
        indCoeff j (nS + t.2.1) 1 - indCoeff j t.1 1).getD j 0 : ℚ) * x j =
        (indCoeff j (nS + t.2.1) 1 : ℚ) * x j - (indCoeff j t.1 1 : ℚ) * x j := by
    intro j hj
    have hj' : j < nS + 2 * nE := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_map, List.getElem_range]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    sum_indCoeff_mul (by omega : nS + t.2.1 < nS + 2 * nE),
    sum_indCoeff_mul (by omega : t.1 < nS + 2 * nE)]
  simp

private lemma eval_edgeEqPosIneq {nS nE : ℕ} {t : FinEdge}
    (hs : t.1 < nS) (he : t.2.1 < nE) (hs' : t.2.2 < nS) (x : ℕ → ℚ) :
    ∑ j ∈ Finset.range (edgeEqPosIneq nS nE t).coeffs.length,
      ((edgeEqPosIneq nS nE t).coeffs.getD j 0 : ℚ) * x j =
      x t.2.2 - x t.1 + x (nS + t.2.1) - x (nS + nE + t.2.1) := by
  simp only [edgeEqPosIneq, List.length_map, List.length_range]
  have hterm : ∀ j ∈ Finset.range (nS + 2 * nE),
      (((List.range (nS + 2 * nE)).map fun j =>
        indCoeff j t.2.2 1 - indCoeff j t.1 1 + indCoeff j (nS + t.2.1) 1 -
          indCoeff j (nS + nE + t.2.1) 1).getD j 0 : ℚ) * x j =
        ((indCoeff j t.2.2 1 : ℚ) * x j - (indCoeff j t.1 1 : ℚ) * x j) +
          (indCoeff j (nS + t.2.1) 1 : ℚ) * x j -
          (indCoeff j (nS + nE + t.2.1) 1 : ℚ) * x j := by
    intro j hj
    have hj' : j < nS + 2 * nE := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_map, List.getElem_range]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib,
    sum_indCoeff_mul (by omega : t.2.2 < nS + 2 * nE),
    sum_indCoeff_mul (by omega : t.1 < nS + 2 * nE),
    sum_indCoeff_mul (by omega : nS + t.2.1 < nS + 2 * nE),
    sum_indCoeff_mul (by omega : nS + nE + t.2.1 < nS + 2 * nE)]
  simp

private lemma eval_negateIneq' (c : LinearInequality) (x : ℕ → ℚ) :
    ∑ j ∈ Finset.range (negateIneq c).coeffs.length,
      ((negateIneq c).coeffs.getD j 0 : ℚ) * x j =
      -(∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j) := by
  simp only [negateIneq, List.length_map, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < c.coeffs.length := Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getD_eq_getElem _ _ hj',
    List.getElem_map]
  push_cast; ring

private lemma eval_ssaSepIneq {nS nE s₁ s₂ : ℕ} (h1 : s₁ < nS) (h2 : s₂ < nS)
    (x : ℕ → ℚ) :
    ∑ j ∈ Finset.range (ssaSepIneq nS nE s₁ s₂).coeffs.length,
      ((ssaSepIneq nS nE s₁ s₂).coeffs.getD j 0 : ℚ) * x j =
      x s₂ - x s₁ := by
  simp only [ssaSepIneq, List.length_map, List.length_range]
  have hterm : ∀ j ∈ Finset.range (nS + 2 * nE),
      (((List.range (nS + 2 * nE)).map fun j =>
        indCoeff j s₂ 1 - indCoeff j s₁ 1).getD j 0 : ℚ) * x j =
        (indCoeff j s₂ 1 : ℚ) * x j - (indCoeff j s₁ 1 : ℚ) * x j := by
    intro j hj
    have hj' : j < nS + 2 * nE := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_map, List.getElem_range]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    sum_indCoeff_mul (by omega : s₂ < nS + 2 * nE),
    sum_indCoeff_mul (by omega : s₁ < nS + 2 * nE)]
  simp

private lemma eval_essaSepIneq {nS nE e s : ℕ} (he : e < nE) (hs : s < nS) (x : ℕ → ℚ) :
    ∑ j ∈ Finset.range (essaSepIneq nS nE e s).coeffs.length,
      ((essaSepIneq nS nE e s).coeffs.getD j 0 : ℚ) * x j =
      x s - x (nS + e) := by
  simp only [essaSepIneq, List.length_map, List.length_range]
  have hterm : ∀ j ∈ Finset.range (nS + 2 * nE),
      (((List.range (nS + 2 * nE)).map fun j =>
        indCoeff j s 1 - indCoeff j (nS + e) 1).getD j 0 : ℚ) * x j =
        (indCoeff j s 1 : ℚ) * x j - (indCoeff j (nS + e) 1 : ℚ) * x j := by
    intro j hj
    have hj' : j < nS + 2 * nE := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_map, List.getElem_range]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    sum_indCoeff_mul (by omega : s < nS + 2 * nE),
    sum_indCoeff_mul (by omega : nS + e < nS + 2 * nE)]
  simp

private lemma satisfies_regionBaseLP_iff {A : FinLTS} (h : A.WellFormed) (x : ℕ → ℚ) :
    (∀ c ∈ regionBaseLP A,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j ≤ c.bound) ↔
      ∀ t ∈ A.edges,
        x (A.numStates + t.2.1) ≤ x t.1 ∧
        x t.2.2 = x t.1 - x (A.numStates + t.2.1) + x (A.numStates + A.numEvents + t.2.1) := by
  unfold regionBaseLP
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hc t ht
    have hbd := h.2.1 t ht
    have h1 := hc _ ⟨t, ht, Or.inl rfl⟩
    have h2 := hc _ ⟨t, ht, Or.inr (Or.inl rfl)⟩
    have h3 := hc _ ⟨t, ht, Or.inr (Or.inr rfl)⟩
    rw [eval_edgeLeIneq hbd.1 hbd.2.1] at h1
    rw [eval_edgeEqPosIneq hbd.1 hbd.2.1 hbd.2.2] at h2
    rw [eval_negateIneq', eval_edgeEqPosIneq hbd.1 hbd.2.1 hbd.2.2] at h3
    simp only [edgeLeIneq, edgeEqPosIneq, negateIneq, neg_zero, Int.cast_zero] at h1 h2 h3
    exact ⟨by linarith, by linarith⟩
  · rintro hedge c ⟨t, ht, rfl | rfl | rfl⟩
    · have hbd := h.2.1 t ht
      rw [eval_edgeLeIneq hbd.1 hbd.2.1]
      simp only [edgeLeIneq, Int.cast_zero]
      linarith [(hedge t ht).1]
    · have hbd := h.2.1 t ht
      rw [eval_edgeEqPosIneq hbd.1 hbd.2.1 hbd.2.2]
      simp only [edgeEqPosIneq, Int.cast_zero]
      linarith [(hedge t ht).2]
    · have hbd := h.2.1 t ht
      rw [eval_negateIneq', eval_edgeEqPosIneq hbd.1 hbd.2.1 hbd.2.2]
      simp only [edgeEqPosIneq, negateIneq, neg_zero, Int.cast_zero]
      linarith [(hedge t ht).2]

private lemma satisfies_nonnegRows_iff' (n : ℕ) (x : ℕ → ℚ) :
    (∀ c ∈ nonnegRows n,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j ≤ c.bound) ↔
      ∀ j < n, 0 ≤ x j := by
  simp only [nonnegRows, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  have heval (j : ℕ) (hj : j < n) :
      ∑ k ∈ Finset.range n,
        (((List.range n).map fun k => if k == j then (-1 : ℤ) else 0).getD k 0 : ℚ) * x k =
        -x j := by
    have hterm : ∀ k ∈ Finset.range n,
        (((List.range n).map fun k => if k == j then (-1 : ℤ) else 0).getD k 0 : ℚ) * x k =
          if k = j then -x j else 0 := by
      intro k hk
      have hk' : k < n := Finset.mem_range.mp hk
      rw [List.getD_eq_getElem _ _ (by simp [hk']), List.getElem_map, List.getElem_range]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hbeq : (k == j) = false := beq_false_of_ne hkj
        simp [hkj, hbeq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hj)]
  constructor
  · intro h j hj
    have h1 := h j hj
    simp only [List.length_map, List.length_range, Int.cast_zero] at h1
    rw [heval j hj] at h1
    linarith
  · intro h j hj
    simp only [List.length_map, List.length_range, Int.cast_zero]
    rw [heval j hj]
    linarith [h j hj]

private lemma width_regionBaseLP (A : FinLTS) :
    ∀ c ∈ regionBaseLP A, c.coeffs.length ≤ regionVarCount A := by
  intro c hc
  unfold regionBaseLP at hc
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨t, _, rfl | rfl | rfl⟩ <;>
    simp [edgeLeIneq, edgeEqPosIneq, negateIneq, regionVarCount]

/-- Product of all denominators of a rational list (always `≥ 1`). -/
@[expose] def denomProd (xs : List ℚ) : ℕ :=
  xs.foldl (fun acc q => acc * q.den) 1

/-- Clear denominators of a nonnegative rational vector, yielding a `List ℕ` scaling `x` by
`denomProd xs ≥ 1`. -/
@[expose] def clearDenoms (xs : List ℚ) : List ℕ :=
  let D := denomProd xs
  xs.map fun q => q.num.toNat * (D / q.den)

private lemma denomProd_foldl_pos (xs : List ℚ) (acc : ℕ) (hacc : 0 < acc) :
    0 < xs.foldl (fun a q => a * q.den) acc := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons q qs ih => exact ih (acc * q.den) (Nat.mul_pos hacc q.den_pos)

private lemma denomProd_pos (xs : List ℚ) : 0 < denomProd xs :=
  denomProd_foldl_pos xs 1 Nat.one_pos

private lemma denomProd_foldl_dvd_acc (xs : List ℚ) (acc d : ℕ) (hd : d ∣ acc) :
    d ∣ xs.foldl (fun a q => a * q.den) acc := by
  induction xs generalizing acc with
  | nil => exact hd
  | cons q qs ih => exact ih (acc * q.den) (dvd_mul_of_dvd_left hd q.den)

private lemma den_dvd_denomProd {xs : List ℚ} {q : ℚ} (hq : q ∈ xs) :
    q.den ∣ denomProd xs := by
  unfold denomProd
  suffices h : ∀ (l : List ℚ) (acc : ℕ),
      q ∈ l → q.den ∣ l.foldl (fun a r => a * r.den) acc from h xs 1 hq
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons r rs ih =>
    intro acc hmem
    simp only [List.foldl_cons, List.mem_cons] at hmem ⊢
    rcases hmem with rfl | hmem'
    · exact denomProd_foldl_dvd_acc rs (acc * q.den) q.den (dvd_mul_left q.den acc)
    · exact ih (acc * r.den) hmem'

private lemma clearDenoms_cast {xs : List ℚ} {j : ℕ} (hj : j < xs.length)
    (hnn : 0 ≤ xs.getD j 0) :
    ((clearDenoms xs).getD j 0 : ℚ) = (denomProd xs : ℚ) * xs.getD j 0 := by
  have hj' : j < (clearDenoms xs).length := by simp [clearDenoms, hj]
  rw [List.getD_eq_getElem (clearDenoms xs) 0 hj', List.getD_eq_getElem xs 0 hj]
  have helem : (clearDenoms xs)[j] = xs[j].num.toNat * (denomProd xs / xs[j].den) := by
    simp only [clearDenoms, List.getElem_map]
  rw [helem]
  set q := xs[j]
  have hq_nn : 0 ≤ q := by rwa [List.getD_eq_getElem xs 0 hj] at hnn
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nn
  have hnum_cast : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  have hdvd : q.den ∣ denomProd xs := den_dvd_denomProd (List.getElem_mem hj)
  have hmul : (denomProd xs / q.den) * q.den = denomProd xs := Nat.div_mul_cancel hdvd
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmulQ : ((denomProd xs / q.den : ℕ) : ℚ) * (q.den : ℚ) = (denomProd xs : ℚ) := by
    exact_mod_cast hmul
  rw [Nat.cast_mul, hnum_cast]
  calc (q.num : ℚ) * ((denomProd xs / q.den : ℕ) : ℚ)
      = ((q.num : ℚ) / (q.den : ℚ)) *
          (((denomProd xs / q.den : ℕ) : ℚ) * (q.den : ℚ)) := by
        field_simp [hden_ne]
    _ = q * (denomProd xs : ℚ) := by rw [← hq_eq, hmulQ]
    _ = (denomProd xs : ℚ) * q := mul_comm _ _

/-- Slice a flat `List ℕ` of length `nS + 2 * nE` into a `FinRegion`. -/
@[expose] def vecToFinRegion (nS nE : ℕ) (ys : List ℕ) : FinRegion where
  sup := (List.range nS).map fun s => ys.getD s 0
  con := (List.range nE).map fun e => ys.getD (nS + e) 0
  pro := (List.range nE).map fun e => ys.getD (nS + nE + e) 0

private lemma vecToFinRegion_isValidFor {A : FinLTS} (h : A.WellFormed) {xs : List ℚ}
    (hlen : xs.length = regionVarCount A) (hnn : ∀ j < regionVarCount A, 0 ≤ xs.getD j 0)
    (hbase : ∀ c ∈ regionBaseLP A,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * xs.getD j 0 ≤ c.bound) :
    (vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).IsValidFor A := by
  have hedgeQ := (satisfies_regionBaseLP_iff h (fun j => xs.getD j 0)).mp hbase
  have hD_pos : (0 : ℚ) < denomProd xs := Nat.cast_pos.mpr (denomProd_pos xs)
  refine ⟨by simp [vecToFinRegion], by simp [vecToFinRegion], by simp [vecToFinRegion], ?_⟩
  intro t ht
  have hbd := h.2.1 t ht
  have hleQ := (hedgeQ t ht).1
  have heqQ := (hedgeQ t ht).2
  have hsup_s : ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).sup.getD t.1 0 : ℚ) =
      (denomProd xs : ℚ) * xs.getD t.1 0 := by
    simp only [vecToFinRegion]
    rw [List.getD_eq_getElem _ _ (by simp [hbd.1]), List.getElem_map, List.getElem_range]
    exact clearDenoms_cast (by rw [hlen]; unfold regionVarCount; omega)
      (hnn t.1 (by unfold regionVarCount; omega))
  have hsup_s' :
      ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).sup.getD t.2.2 0 : ℚ) =
      (denomProd xs : ℚ) * xs.getD t.2.2 0 := by
    simp only [vecToFinRegion]
    rw [List.getD_eq_getElem _ _ (by simp [hbd.2.2]), List.getElem_map, List.getElem_range]
    exact clearDenoms_cast (by rw [hlen]; unfold regionVarCount; omega)
      (hnn t.2.2 (by unfold regionVarCount; omega))
  have hcon_e :
      ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).con.getD t.2.1 0 : ℚ) =
      (denomProd xs : ℚ) * xs.getD (A.numStates + t.2.1) 0 := by
    simp only [vecToFinRegion]
    rw [List.getD_eq_getElem _ _ (by simp [hbd.2.1]), List.getElem_map, List.getElem_range]
    exact clearDenoms_cast (by rw [hlen]; unfold regionVarCount; omega)
      (hnn (A.numStates + t.2.1) (by unfold regionVarCount; omega))
  have hpro_e :
      ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).pro.getD t.2.1 0 : ℚ) =
      (denomProd xs : ℚ) * xs.getD (A.numStates + A.numEvents + t.2.1) 0 := by
    simp only [vecToFinRegion]
    rw [List.getD_eq_getElem _ _ (by simp [hbd.2.1]), List.getElem_map, List.getElem_range]
    exact clearDenoms_cast (by rw [hlen]; unfold regionVarCount; omega)
      (hnn (A.numStates + A.numEvents + t.2.1) (by unfold regionVarCount; omega))
  have hleN : (vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).con.getD t.2.1 0 ≤
      (vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).sup.getD t.1 0 := by
    have : ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).con.getD t.2.1 0 : ℚ) ≤
        ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).sup.getD t.1 0 : ℚ) := by
      rw [hcon_e, hsup_s]
      exact mul_le_mul_of_nonneg_left hleQ hD_pos.le
    exact_mod_cast this
  refine ⟨hleN, ?_⟩
  have heqQ' : ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).sup.getD t.2.2 0 : ℚ) +
      ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).con.getD t.2.1 0 : ℚ) =
      ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).sup.getD t.1 0 : ℚ) +
        ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).pro.getD t.2.1 0 : ℚ) := by
    rw [hsup_s', hcon_e, hsup_s, hpro_e, heqQ]; ring
  have heqN : (vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).sup.getD t.2.2 0 +
      (vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).con.getD t.2.1 0 =
      (vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).sup.getD t.1 0 +
        (vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).pro.getD t.2.1 0 := by
    exact_mod_cast heqQ'
  omega

private lemma region_to_rat_vec {A : FinLTS} (h : A.WellFormed) (R : Region (A.toDetLTS h.1)) :
    let x : ℕ → ℚ := fun j =>
      if hj : j < A.numStates then (R.sup ⟨j, hj⟩ : ℚ)
      else if hj2 : j - A.numStates < A.numEvents then (R.con ⟨j - A.numStates, hj2⟩ : ℚ)
      else if hj3 : j - (A.numStates + A.numEvents) < A.numEvents then
        (R.pro ⟨j - (A.numStates + A.numEvents), hj3⟩ : ℚ)
      else 0
    (∀ j < regionVarCount A, 0 ≤ x j) ∧
    (∀ c ∈ regionBaseLP A,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j ≤ c.bound) := by
  intro x
  have hsup (s : Fin A.numStates) : x s.1 = (R.sup s : ℚ) := by simp [x, s.2]
  have hcon (e : Fin A.numEvents) : x (A.numStates + e.1) = (R.con e : ℚ) := by
    have h1 : ¬ A.numStates + e.1 < A.numStates := by omega
    simp [x, h1, e.2]
  have hpro (e : Fin A.numEvents) : x (A.numStates + A.numEvents + e.1) = (R.pro e : ℚ) := by
    have h1 : ¬ A.numStates + A.numEvents + e.1 < A.numStates := by omega
    have h2 : ¬ A.numStates + A.numEvents + e.1 - A.numStates < A.numEvents := by omega
    simp [x, h1, h2, e.2]
  refine ⟨fun j _ => by dsimp only [x]; split_ifs <;> positivity, ?_⟩
  rw [satisfies_regionBaseLP_iff h]
  intro t ht
  have hbd := h.2.1 t ht
  let s : Fin A.numStates := ⟨t.1, hbd.1⟩
  let e : Fin A.numEvents := ⟨t.2.1, hbd.2.1⟩
  let s' : Fin A.numStates := ⟨t.2.2, hbd.2.2⟩
  have hedge : (A.toDetLTS h.1).HasEdge s e s' := (toDetLTS_hasEdge_iff h s s' e).mpr ht
  rw [hsup s, hsup s', hcon e, hpro e]
  have hle := R.edge_le s e s' hedge
  have heq := R.edge_eq s e s' hedge
  refine ⟨by exact_mod_cast hle, ?_⟩
  have heqZ : (R.sup s' : ℚ) + (R.con e : ℚ) = (R.sup s : ℚ) + (R.pro e : ℚ) := by
    exact_mod_cast (by omega : R.sup s' + R.con e = R.sup s + R.pro e)
  linarith

private lemma mem_LPFeasibility_append_nonneg_iff (n : ℕ) (C : List LinearInequality) :
    (C ++ nonnegRows n) ∈ LPFeasibility ↔
      ∃ x : ℕ → ℚ, (∀ j < n, 0 ≤ x j) ∧
        ∀ c ∈ C, ∑ j ∈ Finset.range c.coeffs.length,
          (c.coeffs.getD j 0 : ℚ) * x j ≤ c.bound := by
  simp only [LPFeasibility, Set.mem_ofPred_eq, List.mem_append]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (satisfies_nonnegRows_iff' _ x).mp fun c hc => hx c (Or.inr hc),
      fun c hc => hx c (Or.inl hc)⟩
  · rintro ⟨x, hnn, hC⟩
    exact ⟨x, fun c hc => hc.elim (hC c) ((satisfies_nonnegRows_iff' _ x).mpr hnn c)⟩

private lemma width_ssaLP (A : FinLTS) (s₁ s₂ : ℕ) :
    ∀ c ∈ ssaLP A s₁ s₂, c.coeffs.length ≤ regionVarCount A := by
  intro c hc; simp only [ssaLP, List.mem_cons] at hc
  rcases hc with rfl | hc'
  · simp [ssaSepIneq, regionVarCount]
  · exact width_regionBaseLP A c hc'

private lemma width_essaLP (A : FinLTS) (e s : ℕ) :
    ∀ c ∈ essaLP A e s, c.coeffs.length ≤ regionVarCount A := by
  intro c hc; simp only [essaLP, List.mem_cons] at hc
  rcases hc with rfl | hc'
  · simp [essaSepIneq, regionVarCount]
  · exact width_regionBaseLP A c hc'

private lemma ssaLP_extract {A : FinLTS} (h : A.WellFormed) (u v : Fin A.numStates)
    {xs : List ℚ} (hxs : pointedLPWitness (regionVarCount A, ssaLP A u.1 v.1) = some xs) :
    ∃ hr : (vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).IsValidFor A,
      ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).toRegion h hr).sup v <
        ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).toRegion h hr).sup u := by
  have hspec := pointedLPWitness_spec (regionVarCount A) (ssaLP A u.1 v.1) (width_ssaLP A u.1 v.1)
  obtain ⟨hxlen, hnn, hsat⟩ := hspec.1 xs hxs
  have hsep := hsat _ (List.mem_cons_self ..)
  have hval := vecToFinRegion_isValidFor h hxlen hnn
    fun c hc => hsat c (List.mem_cons_of_mem _ hc)
  refine ⟨hval, ?_⟩
  rw [eval_ssaSepIneq u.2 v.2] at hsep
  simp only [ssaSepIneq, Int.cast_neg, Int.cast_one] at hsep
  set R := (vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).toRegion h hval
  have hu : (R.sup u : ℚ) = (denomProd xs : ℚ) * xs.getD u.1 0 := by
    simp only [R, FinRegion.toRegion, vecToFinRegion]
    rw [List.getD_eq_getElem _ _ (by simp [u.2]), List.getElem_map, List.getElem_range]
    exact clearDenoms_cast (by rw [hxlen]; unfold regionVarCount; omega)
      (hnn u.1 (by unfold regionVarCount; omega))
  have hv : (R.sup v : ℚ) = (denomProd xs : ℚ) * xs.getD v.1 0 := by
    simp only [R, FinRegion.toRegion, vecToFinRegion]
    rw [List.getD_eq_getElem _ _ (by simp [v.2]), List.getElem_map, List.getElem_range]
    exact clearDenoms_cast (by rw [hxlen]; unfold regionVarCount; omega)
      (hnn v.1 (by unfold regionVarCount; omega))
  have hD : (0 : ℚ) < denomProd xs := Nat.cast_pos.mpr (denomProd_pos xs)
  have hltQ : (R.sup v : ℚ) < (R.sup u : ℚ) := by rw [hu, hv]; nlinarith
  exact_mod_cast hltQ

private lemma essaLP_extract {A : FinLTS} (h : A.WellFormed) (e : Fin A.numEvents)
    (s : Fin A.numStates) {xs : List ℚ}
    (hxs : pointedLPWitness (regionVarCount A, essaLP A e.1 s.1) = some xs) :
    ∃ hr : (vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).IsValidFor A,
      ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).toRegion h hr).sup s <
        ((vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).toRegion h hr).con e := by
  have hspec := pointedLPWitness_spec (regionVarCount A) (essaLP A e.1 s.1) (width_essaLP A e.1 s.1)
  obtain ⟨hxlen, hnn, hsat⟩ := hspec.1 xs hxs
  have hsep := hsat _ (List.mem_cons_self ..)
  have hval := vecToFinRegion_isValidFor h hxlen hnn
    fun c hc => hsat c (List.mem_cons_of_mem _ hc)
  refine ⟨hval, ?_⟩
  rw [eval_essaSepIneq e.2 s.2] at hsep
  simp only [essaSepIneq, Int.cast_neg, Int.cast_one] at hsep
  set R := (vecToFinRegion A.numStates A.numEvents (clearDenoms xs)).toRegion h hval
  have hsQ : (R.sup s : ℚ) = (denomProd xs : ℚ) * xs.getD s.1 0 := by
    simp only [R, FinRegion.toRegion, vecToFinRegion]
    rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_range]
    exact clearDenoms_cast (by rw [hxlen]; unfold regionVarCount; omega)
      (hnn s.1 (by unfold regionVarCount; omega))
  have heQ : (R.con e : ℚ) = (denomProd xs : ℚ) * xs.getD (A.numStates + e.1) 0 := by
    simp only [R, FinRegion.toRegion, vecToFinRegion]
    rw [List.getD_eq_getElem _ _ (by simp [e.2]), List.getElem_map, List.getElem_range]
    exact clearDenoms_cast (by rw [hxlen]; unfold regionVarCount; omega)
      (hnn (A.numStates + e.1) (by unfold regionVarCount; omega))
  have hD : (0 : ℚ) < denomProd xs := Nat.cast_pos.mpr (denomProd_pos xs)
  have hltQ : (R.sup s : ℚ) < (R.con e : ℚ) := by rw [hsQ, heQ]; nlinarith
  exact_mod_cast hltQ

private lemma ssaLP_feasible_iff {A : FinLTS} (h : A.WellFormed) (s₁ s₂ : Fin A.numStates) :
    lpFeasible (ssaLP A s₁.1 s₂.1 ++ nonnegRows (regionVarCount A)) = true ↔
      ∃ R : Region (A.toDetLTS h.1), R.sup s₂ < R.sup s₁ := by
  rw [← lpFeasible_eq_true_iff, mem_LPFeasibility_append_nonneg_iff]
  constructor
  · intro hex
    have hspec :=
      pointedLPWitness_spec (regionVarCount A) (ssaLP A s₁.1 s₂.1) (width_ssaLP A s₁.1 s₂.1)
    cases hw : pointedLPWitness (regionVarCount A, ssaLP A s₁.1 s₂.1) with
    | none => exact absurd hex (hspec.2.mp hw)
    | some xs =>
      obtain ⟨hr, hlt⟩ := ssaLP_extract h s₁ s₂ hw
      exact ⟨_, hlt⟩
  · rintro ⟨R, hlt⟩
    obtain ⟨hnn, hbase⟩ := region_to_rat_vec h R
    refine ⟨_, hnn, fun c hc => ?_⟩
    simp only [ssaLP, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · rw [eval_ssaSepIneq s₁.2 s₂.2]
      simp only [ssaSepIneq, Int.cast_neg, Int.cast_one, s₁.2, s₂.2, ↓reduceDIte]
      have hltQ : (R.sup s₂ : ℚ) + 1 ≤ (R.sup s₁ : ℚ) := by exact_mod_cast hlt
      linarith
    · exact hbase c hc'

theorem solvesSSABool_eq_true_iff {A : FinLTS} (h : A.WellFormed) (s₁ s₂ : Fin A.numStates) :
    A.solvesSSABool s₁.1 s₂.1 = true ↔
      ∃ R : Region (A.toDetLTS h.1), R.sup s₁ ≠ R.sup s₂ := by
  unfold solvesSSABool
  rw [Bool.or_eq_true, ssaLP_feasible_iff h s₁ s₂, ssaLP_feasible_iff h s₂ s₁]
  constructor
  · rintro (⟨R, hlt⟩ | ⟨R, hlt⟩)
    · exact ⟨R, hlt.ne'⟩
    · exact ⟨R, hlt.ne⟩
  · rintro ⟨R, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨R, hlt⟩
    · exact Or.inl ⟨R, hgt⟩

theorem solvesESSABool_eq_true_iff {A : FinLTS} (h : A.WellFormed) (e : Fin A.numEvents)
    (s : Fin A.numStates) :
    A.solvesESSABool e.1 s.1 = true ↔ ∃ R : Region (A.toDetLTS h.1), R.sup s < R.con e := by
  unfold solvesESSABool
  rw [← lpFeasible_eq_true_iff, mem_LPFeasibility_append_nonneg_iff]
  constructor
  · intro hex
    have hspec :=
      pointedLPWitness_spec (regionVarCount A) (essaLP A e.1 s.1) (width_essaLP A e.1 s.1)
    cases hw : pointedLPWitness (regionVarCount A, essaLP A e.1 s.1) with
    | none => exact absurd hex (hspec.2.mp hw)
    | some xs =>
      obtain ⟨hr, hlt⟩ := essaLP_extract h e s hw
      exact ⟨_, hlt⟩
  · rintro ⟨R, hlt⟩
    obtain ⟨hnn, hbase⟩ := region_to_rat_vec h R
    refine ⟨_, hnn, fun c hc => ?_⟩
    simp only [essaLP, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · rw [eval_essaSepIneq e.2 s.2]
      have h1 : ¬ A.numStates + e.1 < A.numStates := by omega
      simp only [essaSepIneq, Int.cast_neg, Int.cast_one, s.2, h1, e.2, ↓reduceDIte,
        Nat.add_sub_cancel_left]
      have hltQ : (R.sup s : ℚ) + 1 ≤ (R.con e : ℚ) := by exact_mod_cast hlt
      linarith
    · exact hbase c hc'

theorem hasSSPBool_eq_true_iff {A : FinLTS} (h : A.WellFormed) :
    A.hasSSPBool = true ↔ (A.toDetLTS h.1).HasSSP := by
  unfold hasSSPBool
  rw [DetLTS.hasSSP_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro hall s₁ s₂ hne
    rcases hall s₁.1 s₁.2 s₂.1 s₂.2 with heq | hsol
    · exact absurd (Fin.ext heq) hne
    · exact (solvesSSABool_eq_true_iff h s₁ s₂).mp hsol
  · intro hssp s₁ hs₁ s₂ hs₂
    by_cases heq : s₁ = s₂
    · exact Or.inl heq
    · refine Or.inr ((solvesSSABool_eq_true_iff h ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩).mpr ?_)
      exact hssp ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ (fun hfin => heq (congrArg Fin.val hfin))

theorem hasESSPBool_eq_true_iff {A : FinLTS} (h : A.WellFormed) :
    A.hasESSPBool = true ↔ (A.toDetLTS h.1).HasESSP := by
  unfold hasESSPBool
  rw [DetLTS.hasESSP_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · intro hall e s hnot
    have hnone : A.deltaNat s.1 e.1 = none := (toDetLTS_notOccurs_iff h s e).mp hnot
    rcases hall e.1 e.2 s.1 s.2 with hsome | hsol
    · rw [hnone] at hsome; simp at hsome
    · exact (solvesESSABool_eq_true_iff h e s).mp hsol
  · intro hessP e he s hs
    cases hd : A.deltaNat s e with
    | some _ => exact Or.inl rfl
    | none =>
      refine Or.inr ((solvesESSABool_eq_true_iff h ⟨e, he⟩ ⟨s, hs⟩).mpr ?_)
      exact hessP ⟨e, he⟩ ⟨s, hs⟩
        ((toDetLTS_notOccurs_iff h ⟨s, hs⟩ ⟨e, he⟩).mpr hd)

theorem hasSepPropBool_eq_true_iff (kind : ImplKind) {A : FinLTS} (h : A.WellFormed) :
    A.hasSepPropBool kind = true ↔ (A.toDetLTS h.1).HasSepProp kind := by
  cases kind
  · rw [DetLTS.hasSepProp_embedding]; exact hasSSPBool_eq_true_iff h
  · rw [DetLTS.hasSepProp_langSim]; exact hasESSPBool_eq_true_iff h
  · rw [DetLTS.hasSepProp_realization]
    simp only [hasSepPropBool, Bool.and_eq_true, hasSSPBool_eq_true_iff h,
      hasESSPBool_eq_true_iff h]

/-! ### Polynomial-time witness synthesis (Lemma 2(4)) -/

/-- Compute an exact `ℕ`-valued witness `FinRegion` solving SSA `(s₁, s₂)` if one exists. -/
@[expose] def computeSSAWitness (A : FinLTS) (s₁ s₂ : ℕ) : Option FinRegion :=
  match pointedLPWitness (regionVarCount A, ssaLP A s₁ s₂) with
  | some xs => some (vecToFinRegion A.numStates A.numEvents (clearDenoms xs))
  | none =>
    (pointedLPWitness (regionVarCount A, ssaLP A s₂ s₁)).map fun xs =>
      vecToFinRegion A.numStates A.numEvents (clearDenoms xs)

/-- Compute an exact `ℕ`-valued witness `FinRegion` solving ESSA `(e, s)` if one exists. -/
@[expose] def computeESSAWitness (A : FinLTS) (e s : ℕ) : Option FinRegion :=
  (pointedLPWitness (regionVarCount A, essaLP A e s)).map fun xs =>
    vecToFinRegion A.numStates A.numEvents (clearDenoms xs)

/-- Compute a finite list of regions witnessing SSP for `A`, or `none` if `A` lacks SSP. -/
@[expose] def computeSSPWitness (A : FinLTS) : Option (List FinRegion) :=
  if !A.hasSSPBool then none
  else
    some ((List.range A.numStates).flatMap fun s₁ =>
      (List.range A.numStates).flatMap fun s₂ =>
        if decide (s₁ = s₂) then []
        else (computeSSAWitness A s₁ s₂).elim [] fun r => [r])

/-- Compute a finite list of regions witnessing ESSP for `A`, or `none` if `A` lacks ESSP. -/
@[expose] def computeESSPWitness (A : FinLTS) : Option (List FinRegion) :=
  if !A.hasESSPBool then none
  else
    some ((List.range A.numEvents).flatMap fun e =>
      (List.range A.numStates).flatMap fun s =>
        if (A.deltaNat s e).isSome then []
        else (computeESSAWitness A e s).elim [] fun r => [r])

/-- Compute a finite list of regions witnessing both SSP and ESSP (realization) for `A`. -/
@[expose] def computeRealizationWitness (A : FinLTS) : Option (List FinRegion) :=
  (computeSSPWitness A).elim none fun rs₁ =>
    (computeESSPWitness A).map fun rs₂ => rs₁ ++ rs₂

private lemma computeSSAWitness_spec {A : FinLTS} (h : A.WellFormed) (s₁ s₂ : Fin A.numStates) :
    (∀ r, computeSSAWitness A s₁.1 s₂.1 = some r →
      ∃ hr : r.IsValidFor A, (r.toRegion h hr).sup s₁ ≠ (r.toRegion h hr).sup s₂) ∧
    (computeSSAWitness A s₁.1 s₂.1 = none ↔
      ¬ ∃ R : Region (A.toDetLTS h.1), R.sup s₁ ≠ R.sup s₂) := by
  have hspec1 :=
    pointedLPWitness_spec (regionVarCount A) (ssaLP A s₁.1 s₂.1) (width_ssaLP A s₁.1 s₂.1)
  have hspec2 :=
    pointedLPWitness_spec (regionVarCount A) (ssaLP A s₂.1 s₁.1) (width_ssaLP A s₂.1 s₁.1)
  unfold computeSSAWitness
  cases h1 : pointedLPWitness (regionVarCount A, ssaLP A s₁.1 s₂.1) with
  | some xs =>
    obtain ⟨hr, hlt⟩ := ssaLP_extract h s₁ s₂ h1
    refine ⟨fun r hrEq => ?_, ?_⟩
    · injection hrEq with hEq; subst hEq; exact ⟨hr, hlt.ne'⟩
    · simp only [reduceCtorEq, false_iff, not_not]; exact ⟨_, hlt.ne'⟩
  | none =>
    cases h2 : pointedLPWitness (regionVarCount A, ssaLP A s₂.1 s₁.1) with
    | some xs =>
      obtain ⟨hr, hlt⟩ := ssaLP_extract h s₂ s₁ h2
      refine ⟨fun r hrEq => ?_, ?_⟩
      · simp only [Option.map_some, Option.some.injEq] at hrEq
        subst hrEq; exact ⟨hr, hlt.ne⟩
      · simp only [Option.map_some, reduceCtorEq, false_iff, not_not]; exact ⟨_, hlt.ne⟩
    | none =>
      refine ⟨fun _ h => by simp at h, ?_⟩
      simp only [Option.map_none, true_iff]
      rintro ⟨R, hne⟩
      obtain ⟨hnn, hbase⟩ := region_to_rat_vec h R
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply hspec2.2.mp h2
        refine ⟨_, hnn, fun c hc => ?_⟩
        simp only [ssaLP, List.mem_cons] at hc
        rcases hc with rfl | hc'
        · rw [eval_ssaSepIneq s₂.2 s₁.2]
          simp only [ssaSepIneq, Int.cast_neg, Int.cast_one, s₁.2, s₂.2, ↓reduceDIte]
          have : (R.sup s₁ : ℚ) + 1 ≤ (R.sup s₂ : ℚ) := by exact_mod_cast hlt
          linarith
        · exact hbase c hc'
      · apply hspec1.2.mp h1
        refine ⟨_, hnn, fun c hc => ?_⟩
        simp only [ssaLP, List.mem_cons] at hc
        rcases hc with rfl | hc'
        · rw [eval_ssaSepIneq s₁.2 s₂.2]
          simp only [ssaSepIneq, Int.cast_neg, Int.cast_one, s₁.2, s₂.2, ↓reduceDIte]
          have : (R.sup s₂ : ℚ) + 1 ≤ (R.sup s₁ : ℚ) := by exact_mod_cast hgt
          linarith
        · exact hbase c hc'

private lemma computeESSAWitness_spec {A : FinLTS} (h : A.WellFormed) (e : Fin A.numEvents)
    (s : Fin A.numStates) :
    (∀ r, computeESSAWitness A e.1 s.1 = some r →
      ∃ hr : r.IsValidFor A, (r.toRegion h hr).sup s < (r.toRegion h hr).con e) ∧
    (computeESSAWitness A e.1 s.1 = none ↔
      ¬ ∃ R : Region (A.toDetLTS h.1), R.sup s < R.con e) := by
  have hspec :=
    pointedLPWitness_spec (regionVarCount A) (essaLP A e.1 s.1) (width_essaLP A e.1 s.1)
  unfold computeESSAWitness
  cases h1 : pointedLPWitness (regionVarCount A, essaLP A e.1 s.1) with
  | some xs =>
    obtain ⟨hr, hlt⟩ := essaLP_extract h e s h1
    refine ⟨fun r hrEq => ?_, ?_⟩
    · simp only [Option.map_some, Option.some.injEq] at hrEq
      subst hrEq; exact ⟨hr, hlt⟩
    · simp only [Option.map_some, reduceCtorEq, false_iff, not_not]; exact ⟨_, hlt⟩
  | none =>
    refine ⟨fun _ h => by simp at h, ?_⟩
    simp only [Option.map_none, true_iff]
    rintro ⟨R, hlt⟩
    obtain ⟨hnn, hbase⟩ := region_to_rat_vec h R
    apply hspec.2.mp h1
    refine ⟨_, hnn, fun c hc => ?_⟩
    simp only [essaLP, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · rw [eval_essaSepIneq e.2 s.2]
      have h1' : ¬ A.numStates + e.1 < A.numStates := by omega
      simp only [essaSepIneq, Int.cast_neg, Int.cast_one, s.2, h1', e.2, ↓reduceDIte,
        Nat.add_sub_cancel_left]
      have : (R.sup s : ℚ) + 1 ≤ (R.con e : ℚ) := by exact_mod_cast hlt
      linarith
    · exact hbase c hc'

/-- **Lemma 2 (`lem:badouel`), part 4 (SSP witness completeness)**. -/
theorem computeSSPWitness_spec {A : FinLTS} (h : A.WellFormed) :
    (computeSSPWitness A).isSome ↔ (A.toDetLTS h.1).HasSSP := by
  unfold computeSSPWitness
  by_cases hssp : A.hasSSPBool = true
  · simp [hssp, (hasSSPBool_eq_true_iff h).mp hssp]
  · have hf : A.hasSSPBool = false := Bool.eq_false_iff.mpr hssp
    simp only [hf, Bool.not_false, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun hS => hssp ((hasSSPBool_eq_true_iff h).mpr hS)

/-- **Lemma 2 (`lem:badouel`), part 4 (SSP witness soundness)**. -/
theorem computeSSPWitness_sound {A : FinLTS} (h : A.WellFormed) {rs : List FinRegion}
    (hrs : computeSSPWitness A = some rs) :
    (∀ r ∈ rs, r.IsValidFor A) ∧
      ∃ ℛ : Finset (Region (A.toDetLTS h.1)),
        (A.toDetLTS h.1).IsSSPWitness ℛ ∧
        ∀ R ∈ ℛ, ∃ r ∈ rs, ∃ hr : r.IsValidFor A, R = r.toRegion h hr := by
  classical
  unfold computeSSPWitness at hrs
  by_cases hssp : A.hasSSPBool = true
  · simp only [hssp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrs
    subst hrs
    have hA_ssp : (A.toDetLTS h.1).HasSSP := (hasSSPBool_eq_true_iff h).mp hssp
    have hall_val : ∀ r ∈ ((List.range A.numStates).flatMap fun s₁ =>
        (List.range A.numStates).flatMap fun s₂ =>
          if decide (s₁ = s₂) then []
          else (computeSSAWitness A s₁ s₂).elim [] fun r => [r]), r.IsValidFor A := by
      intro r hr
      simp only [List.mem_flatMap, List.mem_range] at hr
      obtain ⟨s₁, hs₁, s₂, hs₂, hmem⟩ := hr
      split_ifs at hmem with heq
      · cases hmem
      · cases hw : computeSSAWitness A s₁ s₂ with
        | none => rw [hw] at hmem; cases hmem
        | some r0 =>
          rw [hw] at hmem
          simp only [Option.elim_some, List.mem_singleton] at hmem
          subst hmem
          exact ((computeSSAWitness_spec h ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩).1 r hw).1
    let rs0 := (List.range A.numStates).flatMap fun s₁ =>
      (List.range A.numStates).flatMap fun s₂ =>
        if decide (s₁ = s₂) then []
        else (computeSSAWitness A s₁ s₂).elim [] fun r => [r]
    let ℛ : Finset (Region (A.toDetLTS h.1)) :=
      (rs0.attach.map fun ⟨r, hr⟩ => r.toRegion h (hall_val r hr)).toFinset
    refine ⟨hall_val, ℛ, ?_, ?_⟩
    · intro s₁ s₂ hne
      have hspec := computeSSAWitness_spec h s₁ s₂
      cases hw : computeSSAWitness A s₁.1 s₂.1 with
      | none => exact absurd (hA_ssp s₁ s₂ hne) (hspec.2.mp hw)
      | some r =>
        obtain ⟨hr, hsep⟩ := hspec.1 r hw
        have hr_mem : r ∈ rs0 := by
          simp only [rs0, List.mem_flatMap, List.mem_range]
          refine ⟨s₁.1, s₁.2, s₂.1, s₂.2, ?_⟩
          have hne' : s₁.1 ≠ s₂.1 := fun heq => hne (Fin.ext heq)
          simp [hne', hw]
        refine ⟨r.toRegion h (hall_val r hr_mem), ?_, hsep⟩
        simp only [ℛ, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
        exact ⟨r, hr_mem, rfl⟩
    · intro R hR
      simp only [ℛ, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
        Subtype.exists] at hR
      obtain ⟨r, hr_mem, rfl⟩ := hR
      exact ⟨r, hr_mem, hall_val r hr_mem, rfl⟩
  · have hf : A.hasSSPBool = false := Bool.eq_false_iff.mpr hssp
    simp [hf] at hrs

/-- **Lemma 2 (`lem:badouel`), part 4 (ESSP witness completeness)**. -/
theorem computeESSPWitness_spec {A : FinLTS} (h : A.WellFormed) :
    (computeESSPWitness A).isSome ↔ (A.toDetLTS h.1).HasESSP := by
  unfold computeESSPWitness
  by_cases hess : A.hasESSPBool = true
  · simp [hess, (hasESSPBool_eq_true_iff h).mp hess]
  · have hf : A.hasESSPBool = false := Bool.eq_false_iff.mpr hess
    simp only [hf, Bool.not_false, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun hE => hess ((hasESSPBool_eq_true_iff h).mpr hE)

/-- **Lemma 2 (`lem:badouel`), part 4 (ESSP witness soundness)**. -/
theorem computeESSPWitness_sound {A : FinLTS} (h : A.WellFormed) {rs : List FinRegion}
    (hrs : computeESSPWitness A = some rs) :
    (∀ r ∈ rs, r.IsValidFor A) ∧
      ∃ ℛ : Finset (Region (A.toDetLTS h.1)),
        (A.toDetLTS h.1).IsESSPWitness ℛ ∧
        ∀ R ∈ ℛ, ∃ r ∈ rs, ∃ hr : r.IsValidFor A, R = r.toRegion h hr := by
  classical
  unfold computeESSPWitness at hrs
  by_cases hess : A.hasESSPBool = true
  · simp only [hess, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrs
    subst hrs
    have hA_essp : (A.toDetLTS h.1).HasESSP := (hasESSPBool_eq_true_iff h).mp hess
    have hall_val : ∀ r ∈ ((List.range A.numEvents).flatMap fun e =>
        (List.range A.numStates).flatMap fun s =>
          if (A.deltaNat s e).isSome then []
          else (computeESSAWitness A e s).elim [] fun r => [r]), r.IsValidFor A := by
      intro r hr
      simp only [List.mem_flatMap, List.mem_range] at hr
      obtain ⟨e, he, s, hs, hmem⟩ := hr
      split_ifs at hmem with hocc
      · cases hmem
      · cases hw : computeESSAWitness A e s with
        | none => rw [hw] at hmem; cases hmem
        | some r0 =>
          rw [hw] at hmem
          simp only [Option.elim_some, List.mem_singleton] at hmem
          subst hmem
          exact ((computeESSAWitness_spec h ⟨e, he⟩ ⟨s, hs⟩).1 r hw).1
    let rs0 := (List.range A.numEvents).flatMap fun e =>
      (List.range A.numStates).flatMap fun s =>
        if (A.deltaNat s e).isSome then []
        else (computeESSAWitness A e s).elim [] fun r => [r]
    let ℛ : Finset (Region (A.toDetLTS h.1)) :=
      (rs0.attach.map fun ⟨r, hr⟩ => r.toRegion h (hall_val r hr)).toFinset
    refine ⟨hall_val, ℛ, ?_, ?_⟩
    · intro e s hnot
      have hspec := computeESSAWitness_spec h e s
      cases hw : computeESSAWitness A e.1 s.1 with
      | none => exact absurd (hA_essp e s hnot) (hspec.2.mp hw)
      | some r =>
        obtain ⟨hr, hsep⟩ := hspec.1 r hw
        have hr_mem : r ∈ rs0 := by
          simp only [rs0, List.mem_flatMap, List.mem_range]
          refine ⟨e.1, e.2, s.1, s.2, ?_⟩
          have hnone : A.deltaNat s.1 e.1 = none := (toDetLTS_notOccurs_iff h s e).mp hnot
          simp [hnone, hw]
        refine ⟨r.toRegion h (hall_val r hr_mem), ?_, hsep⟩
        simp only [ℛ, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
        exact ⟨r, hr_mem, rfl⟩
    · intro R hR
      simp only [ℛ, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
        Subtype.exists] at hR
      obtain ⟨r, hr_mem, rfl⟩ := hR
      exact ⟨r, hr_mem, hall_val r hr_mem, rfl⟩
  · have hf : A.hasESSPBool = false := Bool.eq_false_iff.mpr hess
    simp [hf] at hrs

/-- **Lemma 2 (`lem:badouel`), part 4 (realization witness completeness)**. -/
theorem computeRealizationWitness_spec {A : FinLTS} (h : A.WellFormed) :
    (computeRealizationWitness A).isSome ↔
      (A.toDetLTS h.1).HasSSP ∧ (A.toDetLTS h.1).HasESSP := by
  unfold computeRealizationWitness
  cases h1 : computeSSPWitness A with
  | none =>
    simp only [Option.elim_none, Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨hS, _⟩
    have := (computeSSPWitness_spec h).mpr hS
    rw [h1] at this; simp at this
  | some rs₁ =>
    cases h2 : computeESSPWitness A with
    | none =>
      simp only [Option.elim_some, Option.map_none, Option.isSome_none, Bool.false_eq_true,
        false_iff]
      rintro ⟨_, hE⟩
      have := (computeESSPWitness_spec h).mpr hE
      rw [h2] at this; simp at this
    | some rs₂ =>
      simp only [Option.elim_some, Option.map_some, Option.isSome_some, true_iff]
      exact ⟨(computeSSPWitness_spec h).mp (by simp [h1]),
        (computeESSPWitness_spec h).mp (by simp [h2])⟩

/-! ### Polynomial-time computability of decision and witness synthesis -/

private lemma poly_indCoeff (c : ℤ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => indCoeff p.1 p.2 c)
      (encPair encUnary encUnary) encIntBin := by
  unfold indCoeff
  exact (unary_beq (fst encUnary encUnary) (snd encUnary encUnary)).ite' (const c) (const 0)

private lemma poly_edgeLeIneq :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × FinEdge => edgeLeIneq p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encFinEdge) encLinearInequality := by
  unfold edgeLeIneq
  set P := encPair encUnary encUnary
  set E := encPair P encFinEdge
  have hnS : ComputableInPolyTime (fun p : (ℕ × ℕ) × FinEdge => p.1.1) E encUnary :=
    (fst encUnary encUnary).comp (fst P encFinEdge)
  have hnE : ComputableInPolyTime (fun p : (ℕ × ℕ) × FinEdge => p.1.2) E encUnary :=
    (snd encUnary encUnary).comp (fst P encFinEdge)
  have hN := unary_add.comp (hnS.prod (unary_mul.comp ((const 2).prod hnE)))
  have hcoeffs : ComputableInPolyTime (fun p : (ℕ × ℕ) × FinEdge =>
      (List.range (p.1.1 + 2 * p.1.2)).map fun j =>
        indCoeff j (p.1.1 + p.2.2.1) 1 - indCoeff j p.2.1 1)
      E (encList encIntBin) := by
    refine mapWithInput (range.comp hN) ?_
    have hj := snd E encUnary
    have hs := ((fst encUnary (encPair encUnary encUnary)).comp (snd P encFinEdge)).comp
      (fst E encUnary)
    have he := ((fst encUnary encUnary).comp
      ((snd encUnary (encPair encUnary encUnary)).comp (snd P encFinEdge))).comp (fst E encUnary)
    have hidx := unary_add.comp ((hnS.comp (fst E encUnary)).prod he)
    exact intBin_sub' ((poly_indCoeff 1).comp (hj.prod hidx)) ((poly_indCoeff 1).comp (hj.prod hs))
  exact encLinearInequality_mk_polyTime hcoeffs (const 0)

private lemma poly_edgeEqPosIneq :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × FinEdge => edgeEqPosIneq p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encFinEdge) encLinearInequality := by
  unfold edgeEqPosIneq
  set P := encPair encUnary encUnary
  set E := encPair P encFinEdge
  have hnS : ComputableInPolyTime (fun p : (ℕ × ℕ) × FinEdge => p.1.1) E encUnary :=
    (fst encUnary encUnary).comp (fst P encFinEdge)
  have hnE : ComputableInPolyTime (fun p : (ℕ × ℕ) × FinEdge => p.1.2) E encUnary :=
    (snd encUnary encUnary).comp (fst P encFinEdge)
  have hN := unary_add.comp (hnS.prod (unary_mul.comp ((const 2).prod hnE)))
  have hcoeffs : ComputableInPolyTime (fun p : (ℕ × ℕ) × FinEdge =>
      (List.range (p.1.1 + 2 * p.1.2)).map fun j =>
        indCoeff j p.2.2.2 1 - indCoeff j p.2.1 1 + indCoeff j (p.1.1 + p.2.2.1) 1 -
          indCoeff j (p.1.1 + p.1.2 + p.2.2.1) 1)
      E (encList encIntBin) := by
    refine mapWithInput (range.comp hN) ?_
    have hj := snd E encUnary
    have hs := ((fst encUnary (encPair encUnary encUnary)).comp (snd P encFinEdge)).comp
      (fst E encUnary)
    have he := ((fst encUnary encUnary).comp
      ((snd encUnary (encPair encUnary encUnary)).comp (snd P encFinEdge))).comp (fst E encUnary)
    have hs' := ((snd encUnary encUnary).comp
      ((snd encUnary (encPair encUnary encUnary)).comp (snd P encFinEdge))).comp (fst E encUnary)
    have hnS' := hnS.comp (fst E encUnary)
    have hnE' := hnE.comp (fst E encUnary)
    have hconIdx := unary_add.comp (hnS'.prod he)
    have hproIdx := unary_add.comp ((unary_add.comp (hnS'.prod hnE')).prod he)
    exact intBin_sub'
      (intBin_add'
        (intBin_sub' ((poly_indCoeff 1).comp (hj.prod hs')) ((poly_indCoeff 1).comp (hj.prod hs)))
        ((poly_indCoeff 1).comp (hj.prod hconIdx)))
      ((poly_indCoeff 1).comp (hj.prod hproIdx))
  exact encLinearInequality_mk_polyTime hcoeffs (const 0)

private lemma poly_negateIneq' :
    ComputableInPolyTime negateIneq encLinearInequality encLinearInequality := by
  unfold negateIneq
  have hc : ComputableInPolyTime (fun c : LinearInequality => c.coeffs.map (-·))
      encLinearInequality (encList encIntBin) :=
    mapWithInput (by fun_prop) (intBin_neg.comp (snd encLinearInequality encIntBin))
  have hb : ComputableInPolyTime (fun c : LinearInequality => -c.bound)
      encLinearInequality encIntBin := intBin_neg.comp (by fun_prop)
  exact encLinearInequality_mk_polyTime hc hb

private lemma poly_regionBaseLP :
    ComputableInPolyTime regionBaseLP encFinLTS LPFeasibility.encSystem := by
  have hdim : ComputableInPolyTime (fun p : FinLTS × FinEdge => (p.1.numStates, p.1.numEvents))
      (encPair encFinLTS encFinEdge) (encPair encUnary encUnary) :=
    (encFinLTS_numStates_polyTime (fst encFinLTS encFinEdge)).prod
      (encFinLTS_numEvents_polyTime (fst encFinLTS encFinEdge))
  have h1 : ComputableInPolyTime
      (fun p : FinLTS × FinEdge => edgeLeIneq p.1.numStates p.1.numEvents p.2)
      (encPair encFinLTS encFinEdge) encLinearInequality :=
    (poly_edgeLeIneq.comp (hdim.prod (snd encFinLTS encFinEdge))).of_enc_eq fun _ => rfl
  have h2 : ComputableInPolyTime
      (fun p : FinLTS × FinEdge => edgeEqPosIneq p.1.numStates p.1.numEvents p.2)
      (encPair encFinLTS encFinEdge) encLinearInequality :=
    (poly_edgeEqPosIneq.comp (hdim.prod (snd encFinLTS encFinEdge))).of_enc_eq fun _ => rfl
  have h3 : ComputableInPolyTime
      (fun p : FinLTS × FinEdge => negateIneq (edgeEqPosIneq p.1.numStates p.1.numEvents p.2))
      (encPair encFinLTS encFinEdge) encLinearInequality :=
    (poly_negateIneq'.comp h2).of_enc_eq fun _ => rfl
  have hbody : ComputableInPolyTime
      (fun p : FinLTS × FinEdge =>
        [edgeLeIneq p.1.numStates p.1.numEvents p.2,
          edgeEqPosIneq p.1.numStates p.1.numEvents p.2,
          negateIneq (edgeEqPosIneq p.1.numStates p.1.numEvents p.2)])
      (encPair encFinLTS encFinEdge) (encList encLinearInequality) :=
    ((ComputableInPolyTime.cons encLinearInequality).comp (h1.prod
      ((ComputableInPolyTime.cons encLinearInequality).comp (h2.prod
        ((ComputableInPolyTime.cons encLinearInequality).comp (h3.prod (const []))))))).of_enc_eq
      fun _ => rfl
  exact (flatMapWithInput (encFinLTS_edges_polyTime id') hbody).of_enc_eq fun _ => rfl

private lemma poly_regionVarCount :
    ComputableInPolyTime regionVarCount encFinLTS encUnary := by
  unfold regionVarCount
  exact unary_add.comp ((encFinLTS_numStates_polyTime id').prod
    (unary_mul.comp ((const 2).prod (encFinLTS_numEvents_polyTime id'))))

private lemma poly_nonnegRows' :
    ComputableInPolyTime nonnegRows encUnary LPFeasibility.encSystem := by
  unfold nonnegRows
  refine mapWithInput (range.comp id') ?_
  have hcoeffs : ComputableInPolyTime (fun p : ℕ × ℕ =>
      (List.range p.1).map fun k => if k == p.2 then (-1 : ℤ) else 0)
      (encPair encUnary encUnary) (encList encIntBin) := by
    refine mapWithInput (range.comp (fst encUnary encUnary)) ?_
    exact (unary_beq (snd (encPair encUnary encUnary) encUnary)
      ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary))).ite'
      (const (-1)) (const 0)
  exact encLinearInequality_mk_polyTime hcoeffs (const 0)

private lemma poly_ssaLP :
    ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => ssaLP p.1 p.2.1 p.2.2)
      (encPair encFinLTS (encPair encUnary encUnary)) LPFeasibility.encSystem := by
  set E := encPair encFinLTS (encPair encUnary encUnary)
  have hA : ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => p.1) E encFinLTS :=
    fst encFinLTS (encPair encUnary encUnary)
  have hs₁ : ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => p.2.1) E encUnary :=
    (fst encUnary encUnary).comp (snd encFinLTS (encPair encUnary encUnary))
  have hs₂ : ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => p.2.2) E encUnary :=
    (snd encUnary encUnary).comp (snd encFinLTS (encPair encUnary encUnary))
  have hN : ComputableInPolyTime
      (fun p : FinLTS × (ℕ × ℕ) => regionVarCount p.1) E encUnary :=
    (poly_regionVarCount.comp hA).of_enc_eq fun _ => rfl
  have hsep : ComputableInPolyTime
      (fun p : FinLTS × (ℕ × ℕ) => ssaSepIneq p.1.numStates p.1.numEvents p.2.1 p.2.2)
      E encLinearInequality := by
    unfold ssaSepIneq
    refine encLinearInequality_mk_polyTime ?_ (const (-1))
    refine (mapWithInput (range.comp hN) ?_).of_enc_eq fun _ => rfl
    exact intBin_sub'
      ((poly_indCoeff 1).comp ((snd E encUnary).prod (hs₂.comp (fst E encUnary))))
      ((poly_indCoeff 1).comp ((snd E encUnary).prod (hs₁.comp (fst E encUnary))))
  have hbase : ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => regionBaseLP p.1)
      E (encList encLinearInequality) :=
    (poly_regionBaseLP.comp hA).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.cons encLinearInequality).comp (hsep.prod hbase)).of_enc_eq
    fun _ => rfl

private lemma poly_essaLP :
    ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => essaLP p.1 p.2.1 p.2.2)
      (encPair encFinLTS (encPair encUnary encUnary)) LPFeasibility.encSystem := by
  set E := encPair encFinLTS (encPair encUnary encUnary)
  have hA : ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => p.1) E encFinLTS :=
    fst encFinLTS (encPair encUnary encUnary)
  have he : ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => p.2.1) E encUnary :=
    (fst encUnary encUnary).comp (snd encFinLTS (encPair encUnary encUnary))
  have hs : ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => p.2.2) E encUnary :=
    (snd encUnary encUnary).comp (snd encFinLTS (encPair encUnary encUnary))
  have hN : ComputableInPolyTime
      (fun p : FinLTS × (ℕ × ℕ) => regionVarCount p.1) E encUnary :=
    (poly_regionVarCount.comp hA).of_enc_eq fun _ => rfl
  have hsep : ComputableInPolyTime
      (fun p : FinLTS × (ℕ × ℕ) => essaSepIneq p.1.numStates p.1.numEvents p.2.1 p.2.2)
      E encLinearInequality := by
    unfold essaSepIneq
    refine encLinearInequality_mk_polyTime ?_ (const (-1))
    refine (mapWithInput (range.comp hN) ?_).of_enc_eq fun _ => rfl
    have hidx := unary_add.comp
      ((encFinLTS_numStates_polyTime (hA.comp (fst E encUnary))).prod (he.comp (fst E encUnary)))
    exact intBin_sub'
      ((poly_indCoeff 1).comp ((snd E encUnary).prod (hs.comp (fst E encUnary))))
      ((poly_indCoeff 1).comp ((snd E encUnary).prod hidx))
  have hbase : ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => regionBaseLP p.1)
      E (encList encLinearInequality) :=
    (poly_regionBaseLP.comp hA).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.cons encLinearInequality).comp (hsep.prod hbase)).of_enc_eq
    fun _ => rfl

/-- `FinLTS.hasSSPBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hasSSPBool :
    ComputableInPolyTime hasSSPBool encFinLTS encBool := by
  unfold hasSSPBool solvesSSABool
  refine allWithInput (range.comp (encFinLTS_numStates_polyTime id')) ?_
  refine allWithInput (range.comp (encFinLTS_numStates_polyTime (fst encFinLTS encUnary))) ?_
  set E2 := encPair (encPair encFinLTS encUnary) encUnary
  have hA : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.1.1) E2 encFinLTS :=
    (fst encFinLTS encUnary).comp (fst (encPair encFinLTS encUnary) encUnary)
  have hs₁ : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.1.2) E2 encUnary :=
    (snd encFinLTS encUnary).comp (fst (encPair encFinLTS encUnary) encUnary)
  have hs₂ : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.2) E2 encUnary :=
    snd (encPair encFinLTS encUnary) encUnary
  have hnn := poly_nonnegRows'.comp (poly_regionVarCount.comp hA)
  have hf1 := computableInPolyTime_lpFeasible.comp
    ((listAppend encLinearInequality).comp
      ((poly_ssaLP.comp (hA.prod (hs₁.prod hs₂))).prod hnn))
  have hf2 := computableInPolyTime_lpFeasible.comp
    ((listAppend encLinearInequality).comp
      ((poly_ssaLP.comp (hA.prod (hs₂.prod hs₁))).prod hnn))
  exact bool_or.comp ((unary_eq' hs₁ hs₂).prod (bool_or.comp (hf1.prod hf2)))

/-- `FinLTS.hasESSPBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hasESSPBool :
    ComputableInPolyTime hasESSPBool encFinLTS encBool := by
  unfold hasESSPBool solvesESSABool
  refine allWithInput (range.comp (encFinLTS_numEvents_polyTime id')) ?_
  refine allWithInput (range.comp (encFinLTS_numStates_polyTime (fst encFinLTS encUnary))) ?_
  set E2 := encPair (encPair encFinLTS encUnary) encUnary
  have hA : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.1.1) E2 encFinLTS :=
    (fst encFinLTS encUnary).comp (fst (encPair encFinLTS encUnary) encUnary)
  have he : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.1.2) E2 encUnary :=
    (snd encFinLTS encUnary).comp (fst (encPair encFinLTS encUnary) encUnary)
  have hs : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.2) E2 encUnary :=
    snd (encPair encFinLTS encUnary) encUnary
  have hocc := optionIsSome (computableInPolyTime_deltaNat.comp (hA.prod (hs.prod he)))
  have hnn := poly_nonnegRows'.comp (poly_regionVarCount.comp hA)
  have hf := computableInPolyTime_lpFeasible.comp
    ((listAppend encLinearInequality).comp
      ((poly_essaLP.comp (hA.prod (he.prod hs))).prod hnn))
  exact bool_or.comp (hocc.prod hf)

/-- `FinLTS.hasSepPropBool kind` is computable in polynomial time for every `ImplKind`. -/
@[fun_prop]
theorem computableInPolyTime_hasSepPropBool (kind : ImplKind) :
    ComputableInPolyTime (hasSepPropBool kind) encFinLTS encBool := by
  cases kind with
  | embedding => exact computableInPolyTime_hasSSPBool
  | langSim => exact computableInPolyTime_hasESSPBool
  | realization =>
    exact bool_and.comp (computableInPolyTime_hasSSPBool.prod computableInPolyTime_hasESSPBool)

/-- Decision problem: valid finite LTSs having SSP. -/
@[expose] def SSPProblem : Set FinLTS :=
  {A | ∃ h : A.WellFormed, (A.toDetLTS h.1).IsReachable ∧ (A.toDetLTS h.1).HasSSP}

/-- Decision problem: valid finite LTSs having ESSP. -/
@[expose] def ESSPProblem : Set FinLTS :=
  {A | ∃ h : A.WellFormed, (A.toDetLTS h.1).IsReachable ∧ (A.toDetLTS h.1).HasESSP}

/-- Decision problem: valid finite LTSs having both SSP and ESSP (realizable). -/
@[expose] def RealizationProblem : Set FinLTS :=
  {A | ∃ h : A.WellFormed, (A.toDetLTS h.1).IsReachable ∧
    (A.toDetLTS h.1).HasSSP ∧ (A.toDetLTS h.1).HasESSP}

/-- **Lemma 2 (`lem:badouel`), part 4**: deciding SSP belongs to `P`. -/
theorem SSPProblem_mem_P : SSPProblem ∈ P encFinLTS := by
  refine ⟨fun A => A.isValidBool && A.hasSSPBool,
    bool_and.comp (computableInPolyTime_isValidBool.prod computableInPolyTime_hasSSPBool),
    fun A => ?_⟩
  simp only [SSPProblem, Set.mem_ofPred_eq, Bool.and_eq_true, isValidBool_eq_true_iff, valid_iff]
  constructor
  · rintro ⟨hwf, hr, hssp⟩
    exact ⟨⟨hwf, hr⟩, (hasSSPBool_eq_true_iff hwf).mpr hssp⟩
  · rintro ⟨⟨hwf, hr⟩, hssp⟩
    exact ⟨hwf, hr, (hasSSPBool_eq_true_iff hwf).mp hssp⟩

/-- **Lemma 2 (`lem:badouel`), part 4**: deciding ESSP belongs to `P`. -/
theorem ESSPProblem_mem_P : ESSPProblem ∈ P encFinLTS := by
  refine ⟨fun A => A.isValidBool && A.hasESSPBool,
    bool_and.comp (computableInPolyTime_isValidBool.prod computableInPolyTime_hasESSPBool),
    fun A => ?_⟩
  simp only [ESSPProblem, Set.mem_ofPred_eq, Bool.and_eq_true, isValidBool_eq_true_iff, valid_iff]
  constructor
  · rintro ⟨hwf, hr, hess⟩
    exact ⟨⟨hwf, hr⟩, (hasESSPBool_eq_true_iff hwf).mpr hess⟩
  · rintro ⟨⟨hwf, hr⟩, hess⟩
    exact ⟨hwf, hr, (hasESSPBool_eq_true_iff hwf).mp hess⟩

/-- **Lemma 2 (`lem:badouel`), part 4**: deciding realizability (SSP ∧ ESSP) belongs to `P`. -/
theorem RealizationProblem_mem_P : RealizationProblem ∈ P encFinLTS := by
  refine ⟨fun A => A.isValidBool && A.hasSepPropBool .realization,
    bool_and.comp (computableInPolyTime_isValidBool.prod
      (computableInPolyTime_hasSepPropBool .realization)),
    fun A => ?_⟩
  simp only [RealizationProblem, Set.mem_ofPred_eq, Bool.and_eq_true, isValidBool_eq_true_iff,
    valid_iff]
  constructor
  · rintro ⟨hwf, hr, hssp, hess⟩
    exact ⟨⟨hwf, hr⟩, (hasSepPropBool_eq_true_iff .realization hwf).mpr ⟨hssp, hess⟩⟩
  · rintro ⟨⟨hwf, hr⟩, hboth⟩
    obtain ⟨hssp, hess⟩ := (hasSepPropBool_eq_true_iff .realization hwf).mp hboth
    exact ⟨hwf, hr, hssp, hess⟩

private lemma poly_denomProd :
    ComputableInPolyTime denomProd (encList encRat) encNat := by
  unfold denomProd
  have hstep : ComputableInPolyTime (fun p : (Bool × ℕ) × ℚ => p.1.2 * p.2.den)
      (encPair (encPair encBool encNat) encRat) encNat :=
    binary_mul'
      ((snd encBool encNat).comp (fst (encPair encBool encNat) encRat))
      (rat_den.comp (snd (encPair encBool encNat) encRat))
  have hfold0 : ComputableInPolyTime
      (fun xs : List ℚ => xs.foldl (fun acc q => acc * q.den) 1)
      (encList encRat) encNat := by
    refine foldlWith_of_bounded_growth (encIn := encList encRat) (encA := encRat)
      (encL := encList encRat) (encB := encNat) (encP := encBool)
      (par := fun _ => false) (list := fun xs => xs) (init := fun _ => 1)
      (step := fun _ acc q => acc * q.den)
      (const false) id' (const 1) hstep
      (growth := fun xs => (encList encRat xs).length) PolyBounded.self ?_
    intro xs acc q hq
    have h1 := length_encNat_mul_le acc q.den
    have h2 := (length_encRat_den_le q).trans (length_le_encList_of_mem encRat hq)
    omega
  exact hfold0.of_enc_eq fun _ => rfl

private lemma poly_clearDenoms :
    ComputableInPolyTime clearDenoms (encList encRat) (encList encNat) := by
  unfold clearDenoms
  refine mapWithInput id' ?_
  have hD := poly_denomProd.comp (fst (encList encRat) encRat)
  have hnum := intBin_toNat.comp (rat_num.comp (snd (encList encRat) encRat))
  have hden := rat_den.comp (snd (encList encRat) encRat)
  exact binary_mul' hnum (binary_div' hD hden)

private lemma poly_vecToFinRegion :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => vecToFinRegion p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encNat)) encFinRegion := by
  unfold vecToFinRegion
  set P := encPair encUnary encUnary
  set E := encPair P (encList encNat)
  have hnS : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.1) E encUnary :=
    (fst encUnary encUnary).comp (fst P (encList encNat))
  have hnE : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.2) E encUnary :=
    (snd encUnary encUnary).comp (fst P (encList encNat))
  have hys : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2) E (encList encNat) :=
    snd P (encList encNat)
  have hsup : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ =>
      (List.range p.1.1).map fun s => p.2.getD s 0) E (encList encNat) :=
    mapWithInput (range.comp hnS)
      (listGetDWithInput (hys.comp (fst E encUnary)) (snd E encUnary) 0)
  have hcon : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ =>
      (List.range p.1.2).map fun e => p.2.getD (p.1.1 + e) 0) E (encList encNat) :=
    mapWithInput (range.comp hnE)
      (listGetDWithInput (hys.comp (fst E encUnary))
        (unary_add.comp ((hnS.comp (fst E encUnary)).prod (snd E encUnary))) 0)
  have hpro : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ =>
      (List.range p.1.2).map fun e => p.2.getD (p.1.1 + p.1.2 + e) 0) E (encList encNat) :=
    mapWithInput (range.comp hnE)
      (listGetDWithInput (hys.comp (fst E encUnary))
        (unary_add.comp
          ((unary_add.comp ((hnS.comp (fst E encUnary)).prod (hnE.comp (fst E encUnary)))).prod
            (snd E encUnary))) 0)
  exact encFinRegion_mk_polyTime hsup hcon hpro

private lemma poly_mapWitness :
    ComputableInPolyTime (fun p : (FinLTS × (ℕ × ℕ)) × List ℚ =>
      some (vecToFinRegion p.1.1.numStates p.1.1.numEvents (clearDenoms p.2)))
      (encPair (encPair encFinLTS (encPair encUnary encUnary)) (encList encRat))
      (encOption encFinRegion) := by
  set E := encPair encFinLTS (encPair encUnary encUnary)
  have hA := fst encFinLTS (encPair encUnary encUnary)
  have hdim := (encFinLTS_numStates_polyTime hA).prod (encFinLTS_numEvents_polyTime hA)
  exact ((optionSome encFinRegion).comp (poly_vecToFinRegion.comp
    ((hdim.comp (fst E (encList encRat))).prod
      (poly_clearDenoms.comp (snd E (encList encRat)))))).of_enc_eq fun _ => rfl

private lemma poly_computeSSAWitness :
    ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => computeSSAWitness p.1 p.2.1 p.2.2)
      (encPair encFinLTS (encPair encUnary encUnary)) (encOption encFinRegion) := by
  set E := encPair encFinLTS (encPair encUnary encUnary)
  have hA := fst encFinLTS (encPair encUnary encUnary)
  have hs₁ := (fst encUnary encUnary).comp (snd encFinLTS (encPair encUnary encUnary))
  have hs₂ := (snd encUnary encUnary).comp (snd encFinLTS (encPair encUnary encUnary))
  have hw1 : ComputableInPolyTime
      (fun p : FinLTS × (ℕ × ℕ) =>
        pointedLPWitness (regionVarCount p.1, ssaLP p.1 p.2.1 p.2.2))
      E (encOption (encList encRat)) :=
    (computableInPolyTime_pointedLPWitness.comp
      ((poly_regionVarCount.comp hA).prod poly_ssaLP)).of_enc_eq fun _ => rfl
  have hw2 : ComputableInPolyTime
      (fun p : FinLTS × (ℕ × ℕ) =>
        pointedLPWitness (regionVarCount p.1, ssaLP p.1 p.2.2 p.2.1))
      E (encOption (encList encRat)) :=
    (computableInPolyTime_pointedLPWitness.comp
      ((poly_regionVarCount.comp hA).prod
        (poly_ssaLP.comp (hA.prod (hs₂.prod hs₁))))).of_enc_eq fun _ => rfl
  have hfb : ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) =>
      (pointedLPWitness (regionVarCount p.1, ssaLP p.1 p.2.2 p.2.1)).map fun xs =>
        vecToFinRegion p.1.numStates p.1.numEvents (clearDenoms xs))
      E (encOption encFinRegion) :=
    (optionElimWithInput
      (body := fun (p : FinLTS × (ℕ × ℕ)) (xs : List ℚ) =>
        some (vecToFinRegion p.1.numStates p.1.numEvents (clearDenoms xs)))
      hw2 (const none) poly_mapWitness).of_enc_eq fun p => by
      cases pointedLPWitness (regionVarCount p.1, ssaLP p.1 p.2.2 p.2.1) <;> rfl
  exact (optionElimWithInput
    (body := fun (p : FinLTS × (ℕ × ℕ)) (xs : List ℚ) =>
      some (vecToFinRegion p.1.numStates p.1.numEvents (clearDenoms xs)))
    hw1 hfb poly_mapWitness).of_enc_eq fun p => by
    dsimp only [computeSSAWitness]
    cases pointedLPWitness (regionVarCount p.1, ssaLP p.1 p.2.1 p.2.2) <;> rfl

private lemma poly_computeESSAWitness :
    ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => computeESSAWitness p.1 p.2.1 p.2.2)
      (encPair encFinLTS (encPair encUnary encUnary)) (encOption encFinRegion) := by
  set E := encPair encFinLTS (encPair encUnary encUnary)
  have hA := fst encFinLTS (encPair encUnary encUnary)
  have hw : ComputableInPolyTime
      (fun p : FinLTS × (ℕ × ℕ) =>
        pointedLPWitness (regionVarCount p.1, essaLP p.1 p.2.1 p.2.2))
      E (encOption (encList encRat)) :=
    (computableInPolyTime_pointedLPWitness.comp
      ((poly_regionVarCount.comp hA).prod poly_essaLP)).of_enc_eq fun _ => rfl
  exact (optionElimWithInput
    (body := fun (p : FinLTS × (ℕ × ℕ)) (xs : List ℚ) =>
      some (vecToFinRegion p.1.numStates p.1.numEvents (clearDenoms xs)))
    hw (const none) poly_mapWitness).of_enc_eq fun p => by
    dsimp only [computeESSAWitness]
    cases pointedLPWitness (regionVarCount p.1, essaLP p.1 p.2.1 p.2.2) <;> rfl

/-- **Lemma 2 (`lem:badouel`), part 4**: polynomial-time SSP witness synthesis. -/
@[fun_prop]
theorem computableInPolyTime_computeSSPWitness :
    ComputableInPolyTime computeSSPWitness encFinLTS (encOption (encList encFinRegion)) := by
  unfold computeSSPWitness
  refine (bool_not.comp computableInPolyTime_hasSSPBool).ite' (const none) ?_
  refine (optionSome (encList encFinRegion)).comp ?_
  refine flatMapWithInput (range.comp (encFinLTS_numStates_polyTime id')) ?_
  refine flatMapWithInput (range.comp (encFinLTS_numStates_polyTime (fst encFinLTS encUnary))) ?_
  set E2 := encPair (encPair encFinLTS encUnary) encUnary
  have hA : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.1.1) E2 encFinLTS :=
    (fst encFinLTS encUnary).comp (fst (encPair encFinLTS encUnary) encUnary)
  have hs₁ : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.1.2) E2 encUnary :=
    (snd encFinLTS encUnary).comp (fst (encPair encFinLTS encUnary) encUnary)
  have hs₂ : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.2) E2 encUnary :=
    snd (encPair encFinLTS encUnary) encUnary
  have hw := poly_computeSSAWitness.comp (hA.prod (hs₁.prod hs₂))
  have hsing := (ComputableInPolyTime.cons encFinRegion).comp
    ((snd E2 encFinRegion).prod (const []))
  exact (unary_eq' hs₁ hs₂).ite' (const []) (optionElimWithInput hw (const []) hsing)

/-- **Lemma 2 (`lem:badouel`), part 4**: polynomial-time ESSP witness synthesis. -/
@[fun_prop]
theorem computableInPolyTime_computeESSPWitness :
    ComputableInPolyTime computeESSPWitness encFinLTS (encOption (encList encFinRegion)) := by
  unfold computeESSPWitness
  refine (bool_not.comp computableInPolyTime_hasESSPBool).ite' (const none) ?_
  refine (optionSome (encList encFinRegion)).comp ?_
  refine flatMapWithInput (range.comp (encFinLTS_numEvents_polyTime id')) ?_
  refine flatMapWithInput (range.comp (encFinLTS_numStates_polyTime (fst encFinLTS encUnary))) ?_
  set E2 := encPair (encPair encFinLTS encUnary) encUnary
  have hA : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.1.1) E2 encFinLTS :=
    (fst encFinLTS encUnary).comp (fst (encPair encFinLTS encUnary) encUnary)
  have he : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.1.2) E2 encUnary :=
    (snd encFinLTS encUnary).comp (fst (encPair encFinLTS encUnary) encUnary)
  have hs : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.2) E2 encUnary :=
    snd (encPair encFinLTS encUnary) encUnary
  have hocc := optionIsSome (computableInPolyTime_deltaNat.comp (hA.prod (hs.prod he)))
  have hw := poly_computeESSAWitness.comp (hA.prod (he.prod hs))
  have hsing := (ComputableInPolyTime.cons encFinRegion).comp
    ((snd E2 encFinRegion).prod (const []))
  exact hocc.ite' (const []) (optionElimWithInput hw (const []) hsing)

/-- **Lemma 2 (`lem:badouel`), part 4**: polynomial-time realization witness synthesis. -/
@[fun_prop]
theorem computableInPolyTime_computeRealizationWitness :
    ComputableInPolyTime computeRealizationWitness encFinLTS
      (encOption (encList encFinRegion)) := by
  unfold computeRealizationWitness
  refine optionElimWithInput computableInPolyTime_computeSSPWitness (const none) ?_
  have hw2 := computableInPolyTime_computeESSPWitness.comp
    (fst encFinLTS (encList encFinRegion))
  have happ : ComputableInPolyTime (fun q : (FinLTS × List FinRegion) × List FinRegion =>
      some (q.1.2 ++ q.2))
      (encPair (encPair encFinLTS (encList encFinRegion)) (encList encFinRegion))
      (encOption (encList encFinRegion)) :=
    (optionSome (encList encFinRegion)).comp
      ((listAppend encFinRegion).comp
        (((snd encFinLTS (encList encFinRegion)).comp
          (fst (encPair encFinLTS (encList encFinRegion)) (encList encFinRegion))).prod
          (snd (encPair encFinLTS (encList encFinRegion)) (encList encFinRegion))))
  exact (optionElimWithInput
    (body := fun (q : FinLTS × List FinRegion) (rs₂ : List FinRegion) => some (q.2 ++ rs₂))
    hw2 (const none) happ).of_enc_eq fun q => by
    dsimp only [Function.comp_apply]
    cases computeESSPWitness q.1 <;> rfl

end FinLTS

end Papers.arxiv_2112_03605
