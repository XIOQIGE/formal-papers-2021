module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03025.Construction
public import Papers.arxiv_2109_03025.Smoothing
public import Papers.arxiv_2109_03025.IntLinearSolve
public import Papers.arxiv_2109_03025.EllipsoidLPPoly
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Output
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD

/-!
# Binary Encodings, Logspace Reduction, `ℤ`-Solvability in `P`, and Reversibility in `P`

This module defines concrete binary representations for finite sets of data vectors and hypergraphs
over the countable data domain `D = ℕ` (with integer weights in binary `encIntBin`, data values in
binary `encNat`, and vector dimension `d` in unary `encUnary`), and proves:

- **Lemma 3.2 (`lem_red`)**: logarithmic-space many-one reduction from `zSolvability k` to
  `hypergraphZSum k` via a 1-register streaming counter program.
- **Theorem 2.1 (`thm_problem2`)**: for every fixed arity `k ≥ 1`, `zSolvability k ∈ P`, combining
  the local characterization Theorem 3.4 (`dataVec_zSum_iff_locallyZSum`) with our polynomial-time
  integer linear system solver `IntLinearSolve.intLinearSolve`.
- **Corollary 11.11 (`cor_fast_test`)**: testing nonreversibility of a vector `y` in `Perm(I)` is
  in `P` (polynomially in both `k` and `d`), combining Lemma 11.10
  (`lem_reversibility_characterisation`) and `isReversible_iff_ratNonneg` with our polynomial-time
  Khachiyan LP decider `EllipsoidLPPoly.lpDecide`.
-/

public section

namespace Papers.arxiv_2109_03025

open Cslib.Complexity Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Matrix IntTable

/-! ### 1. Finite binary representations, decoders, and decision problems -/

/-- A raw finitely-supported data vector over `D = ℕ`: a list of `(edge, weight)` pairs, where
`edge : List ℕ` lists vertices of a `k`-set and `weight : List ℤ` lists its `d` integer
coordinates (padded by `0`). Entries whose vertex set does not have cardinality `k` are ignored,
and repeated `k`-sets sum their weights. -/
abbrev RawDataVec : Type := List (List ℕ × List ℤ)

/-- Binary encoding of `RawDataVec`: binary data values (`encNat`) and binary integer weights
(`encIntBin`). -/
abbrev encRawDataVec : RawDataVec ↪ List Bool :=
  encList (encPair (encList encNat) (encList encIntBin))

/-- An instance `(d, I, v)` of the `ℤ`-solvability and `ℕ`-solvability problems for fixed arity `k`:
`d` is the vector dimension, `I` is the finite list of generator data vectors, and `v` is the
target data vector. -/
abbrev SolvabilityInstance : Type := ℕ × (List RawDataVec × RawDataVec)

/-- Standard binary encoding of `SolvabilityInstance`: dimension `d` in unary (since every
`d`-tuple has `d` coordinates), data values and integer weights in binary. -/
abbrev encSolvabilityInstance : SolvabilityInstance ↪ List Bool :=
  encPair encUnary (encPair (encList encRawDataVec) encRawDataVec)

/-- A raw weighted hypergraph over `D = ℕ`: an explicit list of vertices together with a raw
weighted edge list. -/
abbrev RawHypergraph : Type := List ℕ × RawDataVec

/-- Binary encoding of `RawHypergraph`. -/
abbrev encRawHypergraph : RawHypergraph ↪ List Bool :=
  encPair (encList encNat) encRawDataVec

/-- An instance `(d, ℋ, H)` of the hypergraph `ℤ`-sum problem for fixed arity `k`. -/
abbrev HypergraphSumInstance : Type := ℕ × (List RawHypergraph × RawHypergraph)

/-- Binary encoding of `HypergraphSumInstance`. -/
abbrev encHypergraphSumInstance : HypergraphSumInstance ↪ List Bool :=
  encPair encUnary (encPair (encList encRawHypergraph) encRawHypergraph)

/-- An instance `(k, d, I, y)` of the nonreversibility decision problem (Corollary 11.11), with
arity `k` and dimension `d` as part of the input. -/
abbrev NonrevInstance : Type := ℕ × (ℕ × (List RawDataVec × RawDataVec))

/-- Binary encoding of `NonrevInstance` (`k`, `d` in unary, data and weights in binary). -/
abbrev encNonrevInstance : NonrevInstance ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList encRawDataVec) encRawDataVec))

/-- Decode a single `(edge, weight)` pair into a `DataVec ℕ k d`. -/
@[expose] noncomputable def decodeEntry (k d : ℕ) (p : List ℕ × List ℤ) : DataVec ℕ k d :=
  if h : p.1.toFinset.card = k then
    Finsupp.single ⟨p.1.toFinset, h⟩ (fun j : Fin d => p.2.getD j.val 0)
  else 0

/-- Decode a `RawDataVec` into a `DataVec ℕ k d` by summing its entries. -/
@[expose] noncomputable def decodeDataVec (k d : ℕ) (raw : RawDataVec) : DataVec ℕ k d :=
  (raw.map (decodeEntry k d)).sum

/-- Decode a finite list of raw data vectors into a `Finset (DataVec ℕ k d)`. -/
@[expose] noncomputable def decodeDataVecFinset (k d : ℕ) (I : List RawDataVec) :
    Finset (DataVec ℕ k d) :=
  (I.map (decodeDataVec k d)).toFinset

/-- Decode a `RawHypergraph` into a `Hypergraph ℕ k d`. Its vertex set is the union of the
explicit vertex list and the support vertices of its edge list. -/
@[expose] noncomputable def decodeHypergraph (k d : ℕ) (raw : RawHypergraph) :
    Hypergraph ℕ k d where
  verts := raw.1.toFinset ∪ (decodeDataVec k d raw.2).supportVerts
  weight e := if h : e.card = k then decodeDataVec k d raw.2 ⟨e, h⟩ else 0
  weight_eq_zero e he := by
    rcases he with hcard | hsub
    · simp [hcard]
    · split_ifs with hcard
      · by_contra hne
        apply hsub
        intro a ha
        exact Finset.mem_union_right _ (DataVec.mem_supportVerts_iff.mpr ⟨⟨e, hcard⟩, ha, hne⟩)
      · rfl

/-- **The `ℤ`-solvability decision problem** (Section 2): given `(d, I, v)`, decide whether
`v ∈ ℤ-Sums(Perm(I))`. -/
@[expose] def zSolvability (k : ℕ) : Set SolvabilityInstance :=
  {inst | decodeDataVec k inst.1 inst.2.2 ∈
    zSums (DataVec.permClosure (decodeDataVecFinset k inst.1 inst.2.1 : Set (DataVec ℕ k inst.1)))}

/-- **The `ℕ`-solvability decision problem** (Section 2): given `(d, I, v)`, decide whether
`v ∈ ℕ-Sums(Perm(I))`. -/
@[expose] def nSolvability (k : ℕ) : Set SolvabilityInstance :=
  {inst | decodeDataVec k inst.1 inst.2.2 ∈
    nSums (DataVec.permClosure (decodeDataVecFinset k inst.1 inst.2.1 : Set (DataVec ℕ k inst.1)))}

/-- **The hypergraph `ℤ`-sum decision problem** (Section 3): given `(d, ℋ, H)`, decide whether
`H ∈ ℤ-Sums(Eq(ℋ))`. -/
@[expose] def hypergraphZSum (k : ℕ) : Set HypergraphSumInstance :=
  {inst | Hypergraph.InZSums
    (Hypergraph.eqClass {H : Hypergraph ℕ k inst.1 |
      ∃ r ∈ inst.2.1, decodeHypergraph k inst.1 r = H})
    (decodeHypergraph k inst.1 inst.2.2)}

/-- **The nonreversibility decision problem** (Corollary 11.11): given `(k, d, I, y)`, decide
whether `y` is nonreversible in `Perm(I ∪ {y})` (which coincides with `Perm(I)` whenever `y ∈ I`).
-/
@[expose] def nonrevProblem : Set NonrevInstance :=
  {inst | ¬ DataVec.IsReversible
    ((insert (decodeDataVec inst.1 inst.2.1 inst.2.2.2)
      (decodeDataVecFinset inst.1 inst.2.1 inst.2.2.1) : Finset (DataVec ℕ inst.1 inst.2.1)) :
      Set (DataVec ℕ inst.1 inst.2.1))
    (decodeDataVec inst.1 inst.2.1 inst.2.2.2)}

theorem decodeEntry_eq (k d : ℕ) (p : List ℕ × List ℤ) :
    decodeEntry k d p =
      if h : p.1.toFinset.card = k then
        Finsupp.single ⟨p.1.toFinset, h⟩ (fun j : Fin d => p.2.getD j.val 0)
      else 0 := rfl

theorem decodeDataVec_eq (k d : ℕ) (raw : RawDataVec) :
    decodeDataVec k d raw = (raw.map (decodeEntry k d)).sum := rfl

theorem mem_decodeDataVecFinset_iff {k d : ℕ} {I : List RawDataVec} {v : DataVec ℕ k d} :
    v ∈ decodeDataVecFinset k d I ↔ ∃ r ∈ I, decodeDataVec k d r = v := by
  simp [decodeDataVecFinset]

theorem mem_zSolvability_iff {k : ℕ} {inst : SolvabilityInstance} :
    inst ∈ zSolvability k ↔
      decodeDataVec k inst.1 inst.2.2 ∈
        zSums (DataVec.permClosure
          (decodeDataVecFinset k inst.1 inst.2.1 : Set (DataVec ℕ k inst.1))) := Iff.rfl

theorem mem_nSolvability_iff {k : ℕ} {inst : SolvabilityInstance} :
    inst ∈ nSolvability k ↔
      decodeDataVec k inst.1 inst.2.2 ∈
        nSums (DataVec.permClosure
          (decodeDataVecFinset k inst.1 inst.2.1 : Set (DataVec ℕ k inst.1))) := Iff.rfl

theorem mem_hypergraphZSum_iff {k : ℕ} {inst : HypergraphSumInstance} :
    inst ∈ hypergraphZSum k ↔
      Hypergraph.InZSums
        (Hypergraph.eqClass {H : Hypergraph ℕ k inst.1 |
          ∃ r ∈ inst.2.1, decodeHypergraph k inst.1 r = H})
        (decodeHypergraph k inst.1 inst.2.2) := Iff.rfl

theorem mem_nonrevProblem_iff {inst : NonrevInstance} :
    inst ∈ nonrevProblem ↔
      ¬ DataVec.IsReversible
        ((insert (decodeDataVec inst.1 inst.2.1 inst.2.2.2)
          (decodeDataVecFinset inst.1 inst.2.1 inst.2.2.1) : Finset (DataVec ℕ inst.1 inst.2.1)) :
          Set (DataVec ℕ inst.1 inst.2.1))
        (decodeDataVec inst.1 inst.2.1 inst.2.2.2) := Iff.rfl

theorem decodeDataVec_nil (k d : ℕ) : decodeDataVec k d [] = 0 := rfl

theorem decodeDataVec_cons (k d : ℕ) (p : List ℕ × List ℤ) (raw : RawDataVec) :
    decodeDataVec k d (p :: raw) = decodeEntry k d p + decodeDataVec k d raw := by
  simp [decodeDataVec]

theorem decodeDataVec_append (k d : ℕ) (r₁ r₂ : RawDataVec) :
    decodeDataVec k d (r₁ ++ r₂) = decodeDataVec k d r₁ + decodeDataVec k d r₂ := by
  simp [decodeDataVec]

theorem decodeHypergraph_nil_eq_ofDataVec (k d : ℕ) (raw : RawDataVec) :
    decodeHypergraph k d ([], raw) = Hypergraph.ofDataVec (decodeDataVec k d raw) := by
  ext x <;> simp [decodeHypergraph, Hypergraph.ofDataVec_verts, Hypergraph.ofDataVec_weight_apply]

/-- Every `DataVec ℕ k d` is represented by some `RawDataVec`. -/
theorem decodeDataVec_surjective (k d : ℕ) : Function.Surjective (decodeDataVec k d) := by
  intro v
  classical
  refine ⟨v.support.toList.map fun x => (x.1.toList, List.ofFn (v x)), ?_⟩
  have hsum : decodeDataVec k d (v.support.toList.map fun x => (x.1.toList, List.ofFn (v x))) =
      ∑ x ∈ v.support, Finsupp.single x (v x) := by
    unfold decodeDataVec
    rw [List.map_map]
    have hpt : ∀ x ∈ v.support.toList,
        (decodeEntry k d ∘ fun x : KSet ℕ k => (x.1.toList, List.ofFn (v x))) x =
        Finsupp.single x (v x) := by
      intro x _
      have htl : x.1.toList.toFinset = x.1 := by ext a; simp
      simp only [Function.comp_apply, decodeEntry, htl, x.2, ↓reduceDIte, Subtype.coe_eta]
      congr 1
      funext j
      simp [j.isLt]
    rw [List.map_congr_left hpt]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum]
  exact Finsupp.sum_single v

/-- Every `Hypergraph ℕ k d` is represented by some `RawHypergraph`. -/
theorem decodeHypergraph_surjective (k d : ℕ) : Function.Surjective (decodeHypergraph k d) := by
  intro H
  classical
  obtain ⟨raw, hraw⟩ := decodeDataVec_surjective k d (Hypergraph.toDataVec H)
  refine ⟨(H.verts.toList, raw), ?_⟩
  have htl : H.verts.toList.toFinset = H.verts := by ext a; simp
  ext x
  · simp only [decodeHypergraph, htl, hraw, Finset.mem_union]
    refine ⟨?_, Or.inl⟩
    rintro (hx | hx)
    · exact hx
    · rw [DataVec.mem_supportVerts_iff] at hx
      rcases hx with ⟨e, hxe, hne⟩
      have hsub : e.1 ⊆ H.verts := by
        by_contra hnot
        exact hne (by simpa [Hypergraph.toDataVec_apply] using H.weight_eq_zero_of_not_subset hnot)
      exact hsub hxe
  · simp only [decodeHypergraph, hraw, Hypergraph.toDataVec_apply]
    split_ifs with hc
    · rfl
    · exact congrFun (H.weight_eq_zero_of_card_ne hc).symm _

/-! ### 2. Lemma 3.2 (`lem:red`): Logspace reduction from `ℤ`-solvability to hypergraph `ℤ`-sum -/

/-- The reduction map sending `(d, I, v)` to `(d, I.map (([], ·)), ([], v))`. -/
@[expose] def solvabilityToHypergraph (inst : SolvabilityInstance) : HypergraphSumInstance :=
  (inst.1, inst.2.1.map fun r => ([], r), ([], inst.2.2))

theorem solvabilityToHypergraph_eq (inst : SolvabilityInstance) :
    solvabilityToHypergraph inst = (inst.1, inst.2.1.map fun r => ([], r), ([], inst.2.2)) := rfl

section LogSpaceRed

open Turing CounterProgram CounterProgram.Instr CounterProgram.Expr

/-- A 1-register streaming counter program transforming `encList enc l` into
`encList (encPair (encList encNat) enc) (l.map fun r => ([], r))` by prefixing each framed element
with `[true, false]` (the framed encoding of `encList encNat [] = []`). -/
private def prefixFrameListProgram : CounterProgram where
  registers := 1
  code := [
    .read (reg 0) 1 5 11,                     -- 0: start of next framed element (or EOF → halt)
    .emit true 2,                             -- 1: nonempty elem: emit `true`
    .emit false 3,                            -- 2: emit `false`
    .emit true 4,                             -- 3: emit first `true` of original frame
    .assign 0 (add (reg 0) (const 1)) 6,      -- 4: advance past `true` tag → copy payload bit
    .emit true 9,                             -- 5: empty elem (`frame [] = [false]`): emit `true`
    .read (reg 0) 7 8 11,                     -- 6: read payload bit
    .emit true 12,                            -- 7: emit `true`
    .emit false 12,                           -- 8: emit `false`
    .emit false 10,                           -- 9: emit `false`
    .emit false 14,                           -- 10: emit terminating `false` of frame
    .halt [],                                 -- 11: halt
    .assign 0 (add (reg 0) (const 1)) 13,     -- 12: advance past payload bit → continue frame
    .read (reg 0) 15 10 11,                   -- 13: read next frame tag (`true` → 15, `false` → 10)
    .assign 0 (add (reg 0) (const 1)) 0,      -- 14: advance past terminating `false` → next elem
    .emit true 4                              -- 15: emit `true` tag → advance & copy payload
  ]

private theorem regBound_single {B p : ℕ} (hp : p ≤ B) : ∀ r ∈ ([p] : List ℕ), r ≤ B :=
  fun _ hr => by simp only [List.mem_singleton] at hr; exact hr ▸ hp

private theorem prefixFrameListProgram_tail (w wfull : List Bool) (p B : ℕ)
    (hget : ∀ i < (MultiTapeTM.frame w).length, wfull[p + i]? = (MultiTapeTM.frame w)[i]?)
    (hp : p + (MultiTapeTM.frame w).length ≤ B) :
    prefixFrameListProgram.ReachesOut wfull (prefixFrameListProgram.Active B)
      (13, [p]) (0, [p + (MultiTapeTM.frame w).length]) (MultiTapeTM.frame w) := by
  induction w generalizing p with
  | nil =>
    have h0 : wfull[p]? = some false := by
      simpa [MultiTapeTM.frame] using hget 0 (by simp [MultiTapeTM.frame])
    have hpB : p ≤ B := by simp [MultiTapeTM.frame] at hp; omega
    have h3 := ReachesOut.assign
      (show prefixFrameListProgram.instr 14 = .assign 0 (add (reg 0) (const 1)) 0 from rfl)
      (regBound_single hpB) (ReachesOut.refl (P := prefixFrameListProgram) (w := wfull)
        (Q := prefixFrameListProgram.Active B) _)
    have h2 := ReachesOut.emit
      (show prefixFrameListProgram.instr 10 = .emit false 14 from rfl)
      (regBound_single hpB) h3
    have h1 := ReachesOut.read (w := wfull)
      (show prefixFrameListProgram.instr 13 = .read (reg 0) 15 10 11 from rfl)
      (regBound_single hpB) (by simpa only [eval_reg, List.getD_cons_zero, h0, readLabel] using h2)
    simpa [MultiTapeTM.frame, eval_reg, eval_add, eval_const] using h1
  | cons b ws ih =>
    have hlen : (MultiTapeTM.frame (b :: ws)).length = 2 + (MultiTapeTM.frame ws).length := by
      simp [MultiTapeTM.frame]; omega
    have h0 : wfull[p]? = some true := by
      simpa [MultiTapeTM.frame] using hget 0 (by simp [MultiTapeTM.frame])
    have h1b : wfull[p + 1]? = some b := by
      simpa [MultiTapeTM.frame] using hget 1 (by simp [MultiTapeTM.frame])
    have hpB : p ≤ B := by omega
    have hp1B : p + 1 ≤ B := by omega
    have hrest := ih (p + 2) (fun i hi => by
      have := hget (i + 2) (by omega)
      simpa [MultiTapeTM.frame, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
      (by omega)
    have h12 : prefixFrameListProgram.ReachesOut wfull (prefixFrameListProgram.Active B)
        (12, [p + 1]) (0, [p + 2 + (MultiTapeTM.frame ws).length]) (MultiTapeTM.frame ws) :=
      ReachesOut.assign
        (show prefixFrameListProgram.instr 12 = .assign 0 (add (reg 0) (const 1)) 13 from rfl)
        (regBound_single hp1B)
        (by simpa [eval_reg, eval_add, eval_const, Nat.add_assoc] using hrest)
    have hpay : prefixFrameListProgram.ReachesOut wfull (prefixFrameListProgram.Active B)
        (6, [p + 1]) (0, [p + 2 + (MultiTapeTM.frame ws).length]) (b :: MultiTapeTM.frame ws) := by
      cases b with
      | true =>
        have h7 := ReachesOut.emit
          (show prefixFrameListProgram.instr 7 = .emit true 12 from rfl)
          (regBound_single hp1B) h12
        exact ReachesOut.read (w := wfull)
          (show prefixFrameListProgram.instr 6 = .read (reg 0) 7 8 11 from rfl)
          (regBound_single hp1B)
          (by simpa only [eval_reg, List.getD_cons_zero, h1b, readLabel] using h7)
      | false =>
        have h8 := ReachesOut.emit
          (show prefixFrameListProgram.instr 8 = .emit false 12 from rfl)
          (regBound_single hp1B) h12
        exact ReachesOut.read (w := wfull)
          (show prefixFrameListProgram.instr 6 = .read (reg 0) 7 8 11 from rfl)
          (regBound_single hp1B)
          (by simpa only [eval_reg, List.getD_cons_zero, h1b, readLabel] using h8)
    have h4 := ReachesOut.assign
      (show prefixFrameListProgram.instr 4 = .assign 0 (add (reg 0) (const 1)) 6 from rfl)
      (regBound_single hpB) (by simpa [eval_reg, eval_add, eval_const] using hpay)
    have h15 := ReachesOut.emit
      (show prefixFrameListProgram.instr 15 = .emit true 4 from rfl)
      (regBound_single hpB) h4
    have h13 := ReachesOut.read (w := wfull)
      (show prefixFrameListProgram.instr 13 = .read (reg 0) 15 10 11 from rfl)
      (regBound_single hpB) (by simpa only [eval_reg, List.getD_cons_zero, h0, readLabel] using h15)
    have heq : p + 2 + (2 * ws.length + 1) = p + (MultiTapeTM.frame (b :: ws)).length := by
      simp [MultiTapeTM.frame]; omega
    rw [heq] at h13
    exact h13

private theorem prefixFrameListProgram_elem (w wfull : List Bool) (p B : ℕ)
    (hget : ∀ i < (MultiTapeTM.frame w).length, wfull[p + i]? = (MultiTapeTM.frame w)[i]?)
    (hp : p + (MultiTapeTM.frame w).length ≤ B) :
    prefixFrameListProgram.ReachesOut wfull (prefixFrameListProgram.Active B)
      (0, [p]) (0, [p + (MultiTapeTM.frame w).length]) (true :: false :: MultiTapeTM.frame w) := by
  cases w with
  | nil =>
    have h0 : wfull[p]? = some false := by
      simpa [MultiTapeTM.frame] using hget 0 (by simp [MultiTapeTM.frame])
    have hpB : p ≤ B := by simp [MultiTapeTM.frame] at hp; omega
    have h14 := ReachesOut.assign
      (show prefixFrameListProgram.instr 14 = .assign 0 (add (reg 0) (const 1)) 0 from rfl)
      (regBound_single hpB) (ReachesOut.refl (P := prefixFrameListProgram) (w := wfull)
        (Q := prefixFrameListProgram.Active B) _)
    have h10 := ReachesOut.emit
      (show prefixFrameListProgram.instr 10 = .emit false 14 from rfl)
      (regBound_single hpB) h14
    have h9 := ReachesOut.emit
      (show prefixFrameListProgram.instr 9 = .emit false 10 from rfl)
      (regBound_single hpB) h10
    have h5 := ReachesOut.emit
      (show prefixFrameListProgram.instr 5 = .emit true 9 from rfl)
      (regBound_single hpB) h9
    have h0r := ReachesOut.read (w := wfull)
      (show prefixFrameListProgram.instr 0 = .read (reg 0) 1 5 11 from rfl)
      (regBound_single hpB) (by simpa only [eval_reg, List.getD_cons_zero, h0, readLabel] using h5)
    simpa [MultiTapeTM.frame, eval_reg, eval_add, eval_const] using h0r
  | cons b ws =>
    have hlen : (MultiTapeTM.frame (b :: ws)).length = 2 + (MultiTapeTM.frame ws).length := by
      simp [MultiTapeTM.frame]; omega
    have h0 : wfull[p]? = some true := by
      simpa [MultiTapeTM.frame] using hget 0 (by simp [MultiTapeTM.frame])
    have h1b : wfull[p + 1]? = some b := by
      simpa [MultiTapeTM.frame] using hget 1 (by simp [MultiTapeTM.frame])
    have hpB : p ≤ B := by omega
    have hp1B : p + 1 ≤ B := by omega
    have hrest := prefixFrameListProgram_tail ws wfull (p + 2) B (fun i hi => by
      have := hget (i + 2) (by omega)
      simpa [MultiTapeTM.frame, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
      (by omega)
    have h12 : prefixFrameListProgram.ReachesOut wfull (prefixFrameListProgram.Active B)
        (12, [p + 1]) (0, [p + 2 + (MultiTapeTM.frame ws).length]) (MultiTapeTM.frame ws) :=
      ReachesOut.assign
        (show prefixFrameListProgram.instr 12 = .assign 0 (add (reg 0) (const 1)) 13 from rfl)
        (regBound_single hp1B)
        (by simpa [eval_reg, eval_add, eval_const, Nat.add_assoc] using hrest)
    have hpay : prefixFrameListProgram.ReachesOut wfull (prefixFrameListProgram.Active B)
        (6, [p + 1]) (0, [p + 2 + (MultiTapeTM.frame ws).length]) (b :: MultiTapeTM.frame ws) := by
      cases b with
      | true =>
        have h7 := ReachesOut.emit
          (show prefixFrameListProgram.instr 7 = .emit true 12 from rfl)
          (regBound_single hp1B) h12
        exact ReachesOut.read (w := wfull)
          (show prefixFrameListProgram.instr 6 = .read (reg 0) 7 8 11 from rfl)
          (regBound_single hp1B)
          (by simpa only [eval_reg, List.getD_cons_zero, h1b, readLabel] using h7)
      | false =>
        have h8 := ReachesOut.emit
          (show prefixFrameListProgram.instr 8 = .emit false 12 from rfl)
          (regBound_single hp1B) h12
        exact ReachesOut.read (w := wfull)
          (show prefixFrameListProgram.instr 6 = .read (reg 0) 7 8 11 from rfl)
          (regBound_single hp1B)
          (by simpa only [eval_reg, List.getD_cons_zero, h1b, readLabel] using h8)
    have h4 := ReachesOut.assign
      (show prefixFrameListProgram.instr 4 = .assign 0 (add (reg 0) (const 1)) 6 from rfl)
      (regBound_single hpB) (by simpa [eval_reg, eval_add, eval_const] using hpay)
    have h3 := ReachesOut.emit
      (show prefixFrameListProgram.instr 3 = .emit true 4 from rfl)
      (regBound_single hpB) h4
    have h2 := ReachesOut.emit
      (show prefixFrameListProgram.instr 2 = .emit false 3 from rfl)
      (regBound_single hpB) h3
    have h1 := ReachesOut.emit
      (show prefixFrameListProgram.instr 1 = .emit true 2 from rfl)
      (regBound_single hpB) h2
    have h0r := ReachesOut.read (w := wfull)
      (show prefixFrameListProgram.instr 0 = .read (reg 0) 1 5 11 from rfl)
      (regBound_single hpB) (by simpa only [eval_reg, List.getD_cons_zero, h0, readLabel] using h1)
    have heq : p + 2 + (2 * ws.length + 1) = p + (MultiTapeTM.frame (b :: ws)).length := by
      simp [MultiTapeTM.frame]; omega
    rw [heq] at h0r
    exact h0r

private theorem prefixFrameListProgram_list (l : List RawDataVec) (wfull : List Bool) (p B : ℕ)
    (hget : ∀ i < (encList encRawDataVec l).length,
      wfull[p + i]? = (encList encRawDataVec l)[i]?)
    (hp : p + (encList encRawDataVec l).length ≤ B) :
    prefixFrameListProgram.ReachesOut wfull (prefixFrameListProgram.Active B)
      (0, [p]) (0, [p + (encList encRawDataVec l).length])
      (encList encRawHypergraph (l.map fun r => ([], r))) := by
  induction l generalizing p with
  | nil =>
    simpa [encList_nil] using ReachesOut.refl (P := prefixFrameListProgram) (w := wfull)
      (Q := prefixFrameListProgram.Active B) (0, [p])
  | cons r rs ih =>
    have hlen : (encList encRawDataVec (r :: rs)).length =
        (MultiTapeTM.frame (encRawDataVec r)).length + (encList encRawDataVec rs).length := by
      simp [encList_cons]
    have helem := prefixFrameListProgram_elem (encRawDataVec r) wfull p B
      (fun i hi => by
        have h := hget i (by omega)
        simp only [encList_cons, List.getElem?_append_left hi] at h
        exact h)
      (by omega)
    have htail := ih (p + (MultiTapeTM.frame (encRawDataVec r)).length)
      (fun i hi => by
        have h := hget ((MultiTapeTM.frame (encRawDataVec r)).length + i) (by omega)
        simp only [encList_cons, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left] at h
        simpa [Nat.add_assoc] using h)
      (by omega)
    have hcomb := helem.trans htail
    rw [Nat.add_assoc, ← hlen] at hcomb
    have hout : (true :: false :: MultiTapeTM.frame (encRawDataVec r)) ++
        encList encRawHypergraph (rs.map fun r => ([], r)) =
        encList encRawHypergraph ((r :: rs).map fun r => ([], r)) := by
      simp [List.map_cons, encList_cons, encPair_apply, encList_nil, MultiTapeTM.frame]
    rwa [hout] at hcomb

private theorem listMapNilPair_logSpace :
    ComputableInLogSpace (fun I : List RawDataVec => I.map fun r => ([], r))
      (encList encRawDataVec) (encList encRawHypergraph) := by
  refine prefixFrameListProgram.computableInLogSpace_of_reachesOut 1 fun I => ?_
  set w := encList encRawDataVec I
  have hB : w.length ≤ (w.length + 1) ^ 1 := by simp
  have hlist := prefixFrameListProgram_list I w 0 ((w.length + 1) ^ 1)
    (fun i _ => by simp [w]) (by simp [w])
  rw [Nat.zero_add] at hlist
  have heof : w[w.length]? = none := List.getElem?_eq_none (le_refl _)
  have hhalt := ReachesOut.read (w := w)
    (show prefixFrameListProgram.instr 0 = .read (reg 0) 1 5 11 from rfl)
    (regBound_single hB) (by
      simpa only [eval_reg, List.getD_cons_zero, heof, readLabel] using
        ReachesOut.refl (P := prefixFrameListProgram) (w := w)
          (Q := prefixFrameListProgram.Active ((w.length + 1) ^ 1)) (11, [w.length]))
  refine ⟨(11, [w.length]), encList encRawHypergraph (I.map fun r => ([], r)), [], ?_, rfl,
    by simp, regBound_single hB⟩
  simpa [CounterProgram.init, prefixFrameListProgram, w] using hlist.trans hhalt

private theorem solvabilityToHypergraph_logSpace :
    ComputableInLogSpace solvabilityToHypergraph
      encSolvabilityInstance encHypergraphSumInstance := by
  unfold solvabilityToHypergraph
  have hd : ComputableInLogSpace (fun inst : SolvabilityInstance => inst.1)
      encSolvabilityInstance encUnary :=
    ComputableInLogSpace.fst encUnary (encPair (encList encRawDataVec) encRawDataVec)
  have hI : ComputableInLogSpace (fun inst : SolvabilityInstance => inst.2.1)
      encSolvabilityInstance (encList encRawDataVec) :=
    (ComputableInLogSpace.fst (encList encRawDataVec) encRawDataVec).comp'
      (ComputableInLogSpace.snd encUnary (encPair (encList encRawDataVec) encRawDataVec))
  have hv : ComputableInLogSpace (fun inst : SolvabilityInstance => inst.2.2)
      encSolvabilityInstance encRawDataVec :=
    (ComputableInLogSpace.snd (encList encRawDataVec) encRawDataVec).comp'
      (ComputableInLogSpace.snd encUnary (encPair (encList encRawDataVec) encRawDataVec))
  have hI' : ComputableInLogSpace
      (fun inst : SolvabilityInstance => inst.2.1.map fun r => ([], r))
      encSolvabilityInstance (encList encRawHypergraph) :=
    listMapNilPair_logSpace.comp' hI
  have hv' : ComputableInLogSpace
      (fun inst : SolvabilityInstance => (([], inst.2.2) : RawHypergraph))
      encSolvabilityInstance encRawHypergraph :=
    ComputableInLogSpace.pair (ComputableInLogSpace.const []) hv
  exact ComputableInLogSpace.pair hd (ComputableInLogSpace.pair hI' hv')

end LogSpaceRed

/-- **Lemma 3.2 (`lem:red`)**: For every arity `k`, the `ℤ`-solvability problem reduces in
logarithmic space to the hypergraph `ℤ`-sum problem, preserving arity and dimension. -/
theorem lem_red (k : ℕ) :
    Cslib.Complexity.LogSpaceReducible encSolvabilityInstance encHypergraphSumInstance
      (zSolvability k) (hypergraphZSum k) := by
  refine ⟨solvabilityToHypergraph, solvabilityToHypergraph_logSpace, fun inst => ?_⟩
  simp only [zSolvability, hypergraphZSum, Set.mem_ofPred_eq, solvabilityToHypergraph,
    decodeHypergraph_nil_eq_ofDataVec]
  have himg : {H : Hypergraph ℕ k inst.1 |
      ∃ r ∈ inst.2.1.map (fun r => (([], r) : RawHypergraph)),
        decodeHypergraph k inst.1 r = H} =
      Hypergraph.ofDataVec '' (decodeDataVecFinset k inst.1 inst.2.1 :
        Set (DataVec ℕ k inst.1)) := by
    ext H
    simp [decodeDataVecFinset, decodeHypergraph_nil_eq_ofDataVec]
  rw [himg]
  exact Hypergraph.dataVec_mem_zSums_perm_iff_inZSums

/-! ### 3. Executable local-characterization decider and Theorem 2.1 (`thm:problem2`) -/

/-- Deduplicate a list of natural numbers using `List.eraseDupsBy`. -/
@[expose] def natDedup (l : List ℕ) : List ℕ :=
  l.eraseDupsBy fun a b => decide (a = b)

theorem natDedup_eq (l : List ℕ) : natDedup l = l.eraseDupsBy fun a b => decide (a = b) := rfl

theorem natDedup_nodup (l : List ℕ) : (natDedup l).Nodup :=
  List.nodup_eraseDupsBy_eq l

theorem mem_natDedup {l : List ℕ} {x : ℕ} : x ∈ natDedup l ↔ x ∈ l :=
  List.mem_eraseDupsBy_eq

theorem natDedup_length_eq_toFinset_card (l : List ℕ) :
    (natDedup l).length = l.toFinset.card := by
  have h1 : (natDedup l).toFinset = l.toFinset := by
    ext x; simp [mem_natDedup]
  rw [← h1, List.toFinset_card_of_nodup (natDedup_nodup l)]

/-- Enumerate all `m`-tuples over a list `l : List ℕ`. -/
@[expose] def tuplesOfLen : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | m + 1, l => (l.map fun x => (tuplesOfLen m l).map (x :: ·)).flatten

theorem mem_tuplesOfLen {m : ℕ} {l X : List ℕ} :
    X ∈ tuplesOfLen m l ↔ X.length = m ∧ ∀ a ∈ X, a ∈ l := by
  induction m generalizing X with
  | zero =>
    cases X <;> simp [tuplesOfLen]
  | succ m ih =>
    cases X with
    | nil => simp [tuplesOfLen]
    | cons x xs =>
      simp only [tuplesOfLen, List.mem_flatten, List.mem_map, List.length_cons,
        List.mem_cons, forall_eq_or_imp, Nat.succ.injEq]
      constructor
      · rintro ⟨l', ⟨y, hy, rfl⟩, hmem⟩
        rcases List.mem_map.mp hmem with ⟨ys, hys, heq⟩
        injection heq with hxy hxs
        subst hxy hxs
        obtain ⟨hlen, hmem⟩ := ih.mp hys
        exact ⟨hlen, hy, hmem⟩
      · rintro ⟨hlen, hx, hxs⟩
        exact ⟨(tuplesOfLen m l).map (x :: ·), ⟨x, hx, rfl⟩,
          List.mem_map.mpr ⟨xs, ih.mpr ⟨hlen, hxs⟩, rfl⟩⟩

/-- All nodup `m`-tuples (representing `m`-element subsets) drawn from `l`. -/
@[expose] def kSubsetsList (m : ℕ) (l : List ℕ) : List (List ℕ) :=
  (tuplesOfLen m l).filter fun X => decide X.Nodup

theorem mem_kSubsetsList {m : ℕ} {l X : List ℕ} :
    X ∈ kSubsetsList m l ↔ X.length = m ∧ X.Nodup ∧ ∀ a ∈ X, a ∈ l := by
  simp only [kSubsetsList, List.mem_filter, mem_tuplesOfLen, decide_eq_true_eq]
  tauto

/-- All distinct vertices appearing anywhere in a `RawDataVec`. -/
@[expose] def rawVerts (raw : RawDataVec) : List ℕ :=
  natDedup (raw.map Prod.fst).flatten

theorem rawVerts_eq (raw : RawDataVec) : rawVerts raw = natDedup (raw.map Prod.fst).flatten := rfl

/-- Executable subset weight `Λ_X(ofDataVec (decodeDataVec k d raw))` as a length-`d` list of
integers. -/
@[expose] def rawSubWeight (k d : ℕ) (raw : RawDataVec) (X : List ℕ) : List ℤ :=
  (List.range d).map fun j =>
    (raw.map fun p =>
      if decide ((natDedup p.1).length = k) && X.all (fun a => p.1.any fun b => decide (a = b))
      then p.2.getD j 0 else 0).sum

theorem rawSubWeight_eq (k d : ℕ) (raw : RawDataVec) (X : List ℕ) :
    rawSubWeight k d raw X =
      (List.range d).map fun j =>
        (raw.map fun p =>
          if decide ((natDedup p.1).length = k) &&
            X.all (fun a => p.1.any fun b => decide (a = b))
          then p.2.getD j 0 else 0).sum := rfl

/-- Executable data projection `𝔓(decodeDataVec k d raw)` as a length-`d` list of integers
(coincides with `rawSubWeight k d raw []`). -/
@[expose] def rawDataProj (k d : ℕ) (raw : RawDataVec) : List ℤ :=
  rawSubWeight k d raw []

theorem rawDataProj_eq (k d : ℕ) (raw : RawDataVec) :
    rawDataProj k d raw = rawSubWeight k d raw [] := rfl

theorem supportVerts_decodeDataVec_subset_rawVerts (k d : ℕ) (raw : RawDataVec) :
    (decodeDataVec k d raw).supportVerts ⊆ (rawVerts raw).toFinset := by
  intro a ha
  rw [DataVec.mem_supportVerts_iff] at ha
  rcases ha with ⟨x, hax, hxne⟩
  rw [List.mem_toFinset, rawVerts, mem_natDedup, List.mem_flatten]
  by_contra hnot
  apply hxne
  have hzero : ∀ p ∈ raw, decodeEntry k d p x = 0 := by
    intro p hp
    unfold decodeEntry
    split_ifs with hc
    · rw [Finsupp.single_apply]
      split_ifs with heq
      · exfalso
        apply hnot
        have ha1 : a ∈ p.1 := by
          have h1 : p.1.toFinset = x.1 := congrArg Subtype.val heq
          exact List.mem_toFinset.mp (h1 ▸ hax)
        exact ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, ha1⟩
      · rfl
    · rfl
  have hsum0 : ∀ rs : RawDataVec, (∀ p ∈ rs, decodeEntry k d p x = 0) →
      decodeDataVec k d rs x = 0 := by
    intro rs hrs
    induction rs with
    | nil => simp [decodeDataVec]
    | cons p ps ih =>
      simp only [decodeDataVec_cons, Finsupp.add_apply, hrs p (List.mem_cons_self ..), zero_add]
      exact ih fun q hq => hrs q (List.mem_cons_of_mem _ hq)
  exact hsum0 raw hzero

theorem rawSubWeight_eq_subWeight (k d : ℕ) (raw : RawDataVec) (X : List ℕ) (j : Fin d) :
    (rawSubWeight k d raw X).getD j.val 0 =
      (Hypergraph.ofDataVec (decodeDataVec k d raw)).subWeight X.toFinset j := by
  have hget : ∀ r : RawDataVec, (rawSubWeight k d r X).getD j.val 0 =
      (r.map fun p =>
        if decide ((natDedup p.1).length = k) && X.all (fun a => p.1.any fun b => decide (a = b))
        then p.2.getD j.val 0 else 0).sum := fun r => by
    simp [rawSubWeight, j.isLt]
  rw [hget raw]
  have hsub_add : ∀ (v₁ v₂ : DataVec ℕ k d) (S : Finset ℕ),
      (Hypergraph.ofDataVec (v₁ + v₂)).subWeight S =
        (Hypergraph.ofDataVec v₁).subWeight S + (Hypergraph.ofDataVec v₂).subWeight S := by
    intro v₁ v₂ S
    have h := Hypergraph.subWeight_add S (Hypergraph.ofDataVec v₁) (Hypergraph.ofDataVec v₂)
    have heq : (Hypergraph.ofDataVec (v₁ + v₂)).weight =
        (Hypergraph.ofDataVec v₁ + Hypergraph.ofDataVec v₂).weight := by
      funext e
      simp only [Hypergraph.ofDataVec_weight_apply, Hypergraph.add_weight, Finsupp.add_apply]
      split_ifs <;> simp
    rw [Hypergraph.subWeight_eq_of_weight_eq heq S, h]
  induction raw with
  | nil =>
    simp [decodeDataVec, Hypergraph.ofDataVec_verts, Hypergraph.ofDataVec_weight_apply,
      Hypergraph.subWeight_eq]
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, decodeDataVec_cons, hsub_add, Pi.add_apply, ih]
    congr 1
    rw [natDedup_length_eq_toFinset_card]
    have hall : X.all (fun a => p.1.any fun b => decide (a = b)) = true ↔
        X.toFinset ⊆ p.1.toFinset := by
      simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq, Finset.subset_iff,
        List.mem_toFinset]
      constructor
      · intro h a ha
        obtain ⟨b, hb, rfl⟩ := h a ha
        exact hb
      · intro h a ha
        exact ⟨a, h ha, rfl⟩
    unfold decodeEntry
    by_cases hc : p.1.toFinset.card = k
    · simp only [hc, decide_true, Bool.true_and, ↓reduceDIte]
      set e : KSet ℕ k := ⟨p.1.toFinset, hc⟩
      have hsw :
          (Hypergraph.ofDataVec (Finsupp.single e (fun i : Fin d => p.2.getD i.val 0))).subWeight
            X.toFinset j = if X.toFinset ⊆ e.1 then p.2.getD j.val 0 else 0 := by
        rw [Hypergraph.subWeight_eq]
        simp only [Finset.sum_apply, Hypergraph.ofDataVec_verts, Hypergraph.ofDataVec_weight_apply]
        by_cases hsub : X.toFinset ⊆ e.1
        · simp only [hsub, ↓reduceIte]
          by_cases hw0 : (fun i : Fin d => p.2.getD i.val 0) = 0
          · have hj0 : p.2.getD j.val 0 = 0 := congrFun hw0 j
            rw [hj0]
            refine Finset.sum_eq_zero fun y _ => ?_
            split_ifs
            · rw [hw0]; simp
            · rfl
          · rw [Finset.sum_eq_single e.1]
            · simp [hc, e]
            · intro y hy hyne
              have hycard : y.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hy).1).2
              have hyne' : (⟨y, hycard⟩ : KSet ℕ k) ≠ e := fun h => hyne (congrArg Subtype.val h)
              simp [hycard, hyne']
            · intro hnot
              exfalso
              apply hnot
              rw [Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨⟨fun a ha => ?_, hc⟩, hsub⟩
              exact DataVec.mem_supportVerts_iff.mpr ⟨e, ha, by simpa using hw0⟩
        · simp only [hsub, ↓reduceIte]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hsuby : X.toFinset ⊆ y := (Finset.mem_filter.mp hy).2
          have hycard : y.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hy).1).2
          have hyne : (⟨y, hycard⟩ : KSet ℕ k) ≠ e := by
            intro h
            exact hsub (congrArg Subtype.val h ▸ hsuby)
          simp [hycard, hyne]
      rw [hsw]
      by_cases hsub : X.toFinset ⊆ p.1.toFinset
      · simp [hall.mpr hsub, hsub, e]
      · have hf : X.all (fun a => p.1.any fun b => decide (a = b)) = false :=
          Bool.eq_false_iff.mpr fun h => hsub (hall.mp h)
        simp [hf, hsub, e]
    · simp [hc, Hypergraph.ofDataVec_verts, Hypergraph.ofDataVec_weight_apply,
        Hypergraph.subWeight_eq]

theorem rawDataProj_eq_dataProj (k d : ℕ) (raw : RawDataVec) (j : Fin d) :
    (rawDataProj k d raw).getD j.val 0 = DataVec.dataProj (decodeDataVec k d raw) j := by
  have hget : ∀ r : RawDataVec, (rawDataProj k d r).getD j.val 0 =
      (r.map fun p => if (natDedup p.1).length = k then p.2.getD j.val 0 else 0).sum := fun r => by
    simp [rawDataProj, rawSubWeight, j.isLt]
  rw [hget raw]
  induction raw with
  | nil => simp [decodeDataVec]
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, decodeDataVec_cons, map_add, Pi.add_apply, ih]
    congr 1
    rw [natDedup_length_eq_toFinset_card]
    unfold decodeEntry
    split_ifs with hc
    · simp [DataVec.dataProj_apply, Finsupp.sum_single_index]
    · simp

/-- Generator columns `Λ_{X'}(g)` for all `g ∈ I` and `m`-element subsets `X'` of `rawVerts g`. -/
@[expose] def localCols (k m d : ℕ) (I : List RawDataVec) : List (List ℤ) :=
  (I.map fun g => (kSubsetsList m (rawVerts g)).map (rawSubWeight k d g)).flatten

/-- Build an integer linear system `A * x = rhs` whose columns are `cols` and row dimension `d`. -/
@[expose] def buildIntLinearSystem (d : ℕ) (cols : List (List ℤ)) (rhs : List ℤ) :
    IntLinearSystem :=
  (⟨d, cols.length, Cslib.tabulateTable d cols.length fun i j => (cols.getD j []).getD i 0⟩, rhs)

/-- Executable polynomial-time decider for `zSolvability k` (Theorem 2.1): checks for every
`0 ≤ m ≤ k` and every `m`-subset `X` of `rawVerts v` that `Λ_X(v)` is an integer linear
combination of `localCols k m d I` using `intLinearSolve`. -/
@[expose] def zSolvabilityDecide (k : ℕ) (inst : SolvabilityInstance) : Bool :=
  (List.range (k + 1)).all fun m =>
    let cols := localCols k m inst.1 inst.2.1
    (kSubsetsList m (rawVerts inst.2.2)).all fun X =>
      intLinearSolve (buildIntLinearSystem inst.1 cols (rawSubWeight k inst.1 inst.2.2 X))

private theorem intLinearSolvable_build_iff (d : ℕ) (cols : List (List ℤ)) (rhs : List ℤ) :
    buildIntLinearSystem d cols rhs ∈ IntLinearSolvable ↔
      (fun i : Fin d => rhs.getD i.val 0) ∈
        zSums (Set.range fun j : Fin cols.length =>
          fun i : Fin d => (cols.getD j.val []).getD i.val 0) := by
  simp only [mem_intLinearSolvable_iff, buildIntLinearSystem]
  let A : IntTable :=
    ⟨d, cols.length, Cslib.tabulateTable d cols.length fun i j => (cols.getD j []).getD i 0⟩
  have hAent : ∀ (i : Fin d) (j : Fin cols.length),
      A.toMatrix i j = (cols.getD j.val []).getD i.val 0 := fun i j => by
    change Cslib.rowEntry A.rows i.val j.val = _
    exact Cslib.rowEntry_tabulateTable_of_lt _ i.isLt j.isLt
  constructor
  · rintro ⟨x, hx⟩
    have heq : (fun i : Fin d => rhs.getD i.val 0) =
        ∑ j : Fin cols.length, x j • (fun i : Fin d => (cols.getD j.val []).getD i.val 0) := by
      funext i
      have hi := congrFun hx i
      simp only [Matrix.mulVec, dotProduct] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hi]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show A.toMatrix i j = (cols.getD j.val []).getD i.val 0 from hAent i j, mul_comm]
    rw [heq]
    exact sum_mem_zSums fun j _ =>
      zsmul_mem_zSums (mem_zSums_of_mem (Set.mem_range_self j)) (x j)
  · intro hmem
    have hgen : ∀ w ∈ zSums (Set.range fun j : Fin cols.length =>
          fun i : Fin d => (cols.getD j.val []).getD i.val 0),
        ∃ x : Fin cols.length → ℤ, A.toMatrix *ᵥ x = w := by
      intro w hw
      induction hw using AddSubgroup.closure_induction with
      | mem u hu =>
        rcases hu with ⟨j₀, rfl⟩
        refine ⟨Pi.single j₀ 1, ?_⟩
        funext i
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j₀]
        · rw [Pi.single_eq_same, mul_one]
          exact hAent i j₀
        · intro j _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      | zero =>
        exact ⟨0, by funext i; simp [Matrix.mulVec, dotProduct]⟩
      | add a b _ _ iha ihb =>
        obtain ⟨xa, hxa⟩ := iha
        obtain ⟨xb, hxb⟩ := ihb
        refine ⟨xa + xb, ?_⟩
        rw [Matrix.mulVec_add, hxa, hxb]
      | neg a _ iha =>
        obtain ⟨xa, hxa⟩ := iha
        refine ⟨-xa, ?_⟩
        rw [Matrix.mulVec_neg, hxa]
    exact hgen _ hmem

private theorem zSums_insert_zero {G : Type*} [AddCommGroup G] (S : Set G) :
    zSums (insert (0 : G) S) = zSums S := by
  apply le_antisymm
  · rw [zSums_eq, zSums_eq, SetLike.coe_subset_coe, AddSubgroup.closure_le]
    rintro x (rfl | hx)
    · exact zero_mem_zSums S
    · exact mem_zSums_of_mem hx
  · exact zSums_mono (Set.subset_insert 0 S)

private theorem localCols_zSums_eq (k m d : ℕ) (I : List RawDataVec) :
    zSums (Set.range fun j : Fin (localCols k m d I).length =>
        fun i : Fin d => ((localCols k m d I).getD j.val []).getD i.val 0) =
      zSums (Hypergraph.levelWeights
        (Hypergraph.ofDataVec '' (decodeDataVecFinset k d I : Set (DataVec ℕ k d))) m) := by
  have hsub1 : (Set.range fun j : Fin (localCols k m d I).length =>
      fun i : Fin d => ((localCols k m d I).getD j.val []).getD i.val 0) ⊆
      insert 0 (Hypergraph.levelWeights
        (Hypergraph.ofDataVec '' (decodeDataVecFinset k d I : Set (DataVec ℕ k d))) m) := by
    rintro w ⟨j, rfl⟩
    have hmem : (localCols k m d I).getD j.val [] ∈ localCols k m d I := by
      rw [List.getD_eq_getElem _ _ j.isLt]
      exact List.getElem_mem j.isLt
    simp only [localCols, List.mem_flatten, List.mem_map] at hmem
    rcases hmem with ⟨l', ⟨g, hgI, rfl⟩, hmem'⟩
    rcases List.mem_map.mp hmem' with ⟨X', hX'mem, heq⟩
    obtain ⟨hXlen, hXnd, _⟩ := mem_kSubsetsList.mp hX'mem
    have heq' : (localCols k m d I).getD j.val [] = rawSubWeight k d g X' := heq.symm
    have hvec : (fun i : Fin d => ((localCols k m d I).getD j.val []).getD i.val 0) =
        (Hypergraph.ofDataVec (decodeDataVec k d g)).subWeight X'.toFinset := by
      funext i
      rw [heq', rawSubWeight_eq_subWeight]
    dsimp only
    rw [hvec]
    by_cases hXsub : X'.toFinset ⊆ (Hypergraph.ofDataVec (decodeDataVec k d g)).verts
    · right
      refine ⟨Hypergraph.ofDataVec (decodeDataVec k d g),
        ⟨decodeDataVec k d g, by simp only [Finset.mem_coe, decodeDataVecFinset,
          List.mem_toFinset, List.mem_map]; exact ⟨g, hgI, rfl⟩, rfl⟩,
        X'.toFinset, hXsub, by rw [List.toFinset_card_of_nodup hXnd, hXlen], rfl⟩
    · left
      exact Hypergraph.subWeight_eq_zero_of_not_subset _ hXsub
  have hsub2 : Hypergraph.levelWeights
      (Hypergraph.ofDataVec '' (decodeDataVecFinset k d I : Set (DataVec ℕ k d))) m ⊆
      Set.range fun j : Fin (localCols k m d I).length =>
        fun i : Fin d => ((localCols k m d I).getD j.val []).getD i.val 0 := by
    rintro w ⟨_, ⟨_, hgI, rfl⟩, S, hSsub, hScard, rfl⟩
    simp only [Finset.mem_coe, decodeDataVecFinset, List.mem_toFinset, List.mem_map] at hgI
    rcases hgI with ⟨g, hgI, rfl⟩
    have hSto : S.toList ∈ kSubsetsList m (rawVerts g) := by
      rw [mem_kSubsetsList]
      refine ⟨by simpa using hScard, S.nodup_toList, fun a ha => ?_⟩
      have haV : a ∈ (decodeDataVec k d g).supportVerts := hSsub (Finset.mem_toList.mp ha)
      exact List.mem_toFinset.mp (supportVerts_decodeDataVec_subset_rawVerts k d g haV)
    have hcol_mem : rawSubWeight k d g S.toList ∈ localCols k m d I := by
      simp only [localCols, List.mem_flatten, List.mem_map]
      exact ⟨(kSubsetsList m (rawVerts g)).map (rawSubWeight k d g), ⟨g, hgI, rfl⟩,
        List.mem_map.mpr ⟨S.toList, hSto, rfl⟩⟩
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hcol_mem
    refine ⟨⟨j, hj⟩, ?_⟩
    funext i
    have htl : S.toList.toFinset = S := by ext a; simp
    simp only [List.getD_eq_getElem _ _ hj, hjeq, rawSubWeight_eq_subWeight, htl]
  apply le_antisymm
  · rw [← zSums_insert_zero (Hypergraph.levelWeights
      (Hypergraph.ofDataVec '' (decodeDataVecFinset k d I : Set (DataVec ℕ k d))) m)]
    exact zSums_mono hsub1
  · exact zSums_mono hsub2

/-- Soundness and completeness of `zSolvabilityDecide` for every `k ≥ 1`. -/
theorem zSolvabilityDecide_eq_true_iff {k : ℕ} (hk : 1 ≤ k) (inst : SolvabilityInstance) :
    zSolvabilityDecide k inst = true ↔ inst ∈ zSolvability k := by
  simp only [zSolvability, Set.mem_ofPred_eq]
  rw [Hypergraph.dataVec_zSum_iff_locallyZSum hk]
  simp only [zSolvabilityDecide, List.all_eq_true, List.mem_range, intLinearSolve_eq_true_iff,
    intLinearSolvable_build_iff, localCols_zSums_eq]
  constructor
  · intro h X hXsub hXcard
    have hm : X.card < k + 1 := Nat.lt_succ_of_le hXcard
    have hXmem : X.toList ∈ kSubsetsList X.card (rawVerts inst.2.2) := by
      rw [mem_kSubsetsList]
      refine ⟨by simp, X.nodup_toList, fun a ha => ?_⟩
      have haV : a ∈ (decodeDataVec k inst.1 inst.2.2).supportVerts :=
        hXsub (Finset.mem_toList.mp ha)
      exact List.mem_toFinset.mp (supportVerts_decodeDataVec_subset_rawVerts k inst.1 inst.2.2 haV)
    have hsol := h X.card hm X.toList hXmem
    have htl : X.toList.toFinset = X := by ext a; simp
    have heq : (fun i : Fin inst.1 => (rawSubWeight k inst.1 inst.2.2 X.toList).getD i.val 0) =
        (Hypergraph.ofDataVec (decodeDataVec k inst.1 inst.2.2)).subWeight X := by
      funext i
      rw [rawSubWeight_eq_subWeight, htl]
    rw [heq] at hsol
    exact hsol
  · intro hloc m hm X hXmem
    obtain ⟨hXlen, hXnd, _⟩ := mem_kSubsetsList.mp hXmem
    have heq : (fun i : Fin inst.1 => (rawSubWeight k inst.1 inst.2.2 X).getD i.val 0) =
        (Hypergraph.ofDataVec (decodeDataVec k inst.1 inst.2.2)).subWeight X.toFinset := by
      funext i
      exact rawSubWeight_eq_subWeight k inst.1 inst.2.2 X i
    rw [heq]
    by_cases hsub : X.toFinset ⊆ (Hypergraph.ofDataVec (decodeDataVec k inst.1 inst.2.2)).verts
    · have hcard : X.toFinset.card = m := by rw [List.toFinset_card_of_nodup hXnd, hXlen]
      have := hloc X.toFinset hsub (by omega)
      rwa [hcard] at this
    · rw [Hypergraph.subWeight_eq_zero_of_not_subset _ hsub]
      exact zero_mem_zSums _

/-! ### 4. Polynomial-time certificates for `zSolvabilityDecide` and Theorem 2.1 -/

private theorem intTable_mk_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℤ) => (⟨p.1.1, p.1.2, p.2⟩ : IntTable))
      (encPair (encPair encUnary encUnary) Cslib.encIntTable) IntTable.enc := by
  fun_prop

private theorem linIneq_mk_poly :
    ComputableInPolyTime (fun p : List ℤ × ℤ => LinearInequality.mk p.1 p.2)
      (encPair (encList encIntBin) encIntBin) encLinearInequality := by
  fun_prop

private theorem listLen_nat_poly :
    ComputableInPolyTime (fun l : List ℕ => l.length) (encList encNat) encUnary := by
  fun_prop

private theorem listLen_listInt_poly :
    ComputableInPolyTime (fun l : List (List ℤ) => l.length)
      (encList (encList encIntBin)) encUnary := by
  fun_prop

attribute [local irreducible] encIntBin encNat encUnary encBool encList encPair encOption
  encLinearInequality IntTable.enc

private theorem natDedup_poly :
    ComputableInPolyTime natDedup (encList encNat) (encList encNat) := by
  unfold natDedup
  refine eraseDupsByWithInput id' ?_
  exact ((snd (encList encNat) encNat).comp (fst _ encNat)).decide_eq' (snd _ encNat)

private theorem tuplesOfLen_poly (m : ℕ) :
    ComputableInPolyTime (tuplesOfLen m) (encList encNat) (encList (encList encNat)) := by
  induction m with
  | zero => exact const [[]]
  | succ m ih =>
    change ComputableInPolyTime
      (fun l : List ℕ => (l.map fun x => (tuplesOfLen m l).map (x :: ·)).flatten)
      (encList encNat) (encList (encList encNat))
    refine (flatten (encList encNat)).comp (mapWithInput id' ?_)
    have hrec : ComputableInPolyTime (fun p : List ℕ × ℕ => tuplesOfLen m p.1)
        (encPair (encList encNat) encNat) (encList (encList encNat)) :=
      ih.comp (fst (encList encNat) encNat)
    refine mapWithInput hrec ?_
    have hx : ComputableInPolyTime (fun q : (List ℕ × ℕ) × List ℕ => q.1.2)
        (encPair (encPair (encList encNat) encNat) (encList encNat)) encNat :=
      (snd (encList encNat) encNat).comp (fst _ (encList encNat))
    exact (cons encNat).comp (hx.prod (snd _ (encList encNat)))

private theorem kSubsetsList_poly (m : ℕ) :
    ComputableInPolyTime (kSubsetsList m) (encList encNat) (encList (encList encNat)) := by
  unfold kSubsetsList
  refine filterWithInput (tuplesOfLen_poly m) ?_
  exact decide_nodup (snd (encList encNat) (encList encNat))

private theorem rawVerts_poly :
    ComputableInPolyTime rawVerts encRawDataVec (encList encNat) := by
  unfold rawVerts
  refine natDedup_poly.comp ((flatten encNat).comp (mapWithInput id' ?_))
  exact (fst (encList encNat) (encList encIntBin)).comp (snd encRawDataVec _)

private theorem rawSubWeight_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × RawDataVec) × List ℕ => rawSubWeight p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encRawDataVec) (encList encNat))
      (encList encIntBin) := by
  unfold rawSubWeight
  let encI := encPair (encPair (encPair encUnary encUnary) encRawDataVec) (encList encNat)
  have hk : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RawDataVec) × List ℕ => p.1.1.1)
      encI encUnary :=
    (fst encUnary encUnary).comp ((fst _ encRawDataVec).comp (fst _ (encList encNat)))
  have hd : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RawDataVec) × List ℕ => p.1.1.2)
      encI encUnary :=
    (snd encUnary encUnary).comp ((fst _ encRawDataVec).comp (fst _ (encList encNat)))
  have hraw : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RawDataVec) × List ℕ => p.1.2)
      encI encRawDataVec :=
    (snd _ encRawDataVec).comp (fst _ (encList encNat))
  have hX : ComputableInPolyTime (fun p : ((ℕ × ℕ) × RawDataVec) × List ℕ => p.2)
      encI (encList encNat) :=
    snd _ (encList encNat)
  refine mapWithInput (unary_range' hd) ?_
  let encJ := encPair encI encUnary
  have hIf := fst encI encUnary
  have hj := snd encI encUnary
  refine intBin_sum.comp (mapWithInput (hraw.comp hIf) ?_)
  let encE := encPair encJ (encPair (encList encNat) (encList encIntBin))
  have hJf := fst encJ (encPair (encList encNat) (encList encIntBin))
  have hp := snd encJ (encPair (encList encNat) (encList encIntBin))
  have hp1 := (fst (encList encNat) (encList encIntBin)).comp hp
  have hp2 := (snd (encList encNat) (encList encIntBin)).comp hp
  have hlenk : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × RawDataVec) × List ℕ) × ℕ) × (List ℕ × List ℤ)) =>
        decide ((natDedup q.2.1).length = q.1.1.1.1.1)) encE encBool :=
    (listLen_nat_poly.comp (natDedup_poly.comp hp1)).decide_eq' (hk.comp (hIf.comp hJf))
  have hsub : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × RawDataVec) × List ℕ) × ℕ) × (List ℕ × List ℤ)) =>
        q.1.1.2.all fun a => q.2.1.any fun b => decide (a = b)) encE encBool := by
    refine allWithInput (hX.comp (hIf.comp hJf)) ?_
    refine anyWithInput (hp1.comp (fst encE encNat)) ?_
    exact ((snd encE encNat).comp (fst _ encNat)).decide_eq' (snd _ encNat)
  have hval : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × RawDataVec) × List ℕ) × ℕ) × (List ℕ × List ℤ)) =>
        q.2.2.getD q.1.2 0) encE encIntBin :=
    (listGetD (encA := encIntBin) 0).comp (hp2.prod (hj.comp hJf))
  exact (bool_and' hlenk hsub).ite' hval (const (0 : ℤ))

private theorem rawDataProj_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × RawDataVec => rawDataProj p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encRawDataVec) (encList encIntBin) :=
  rawSubWeight_poly.comp (id'.prod (const []))

private theorem localCols_poly (k m : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List RawDataVec => localCols k m p.1 p.2)
      (encPair encUnary (encList encRawDataVec)) (encList (encList encIntBin)) := by
  unfold localCols
  let encI := encPair encUnary (encList encRawDataVec)
  refine (flatten (encList encIntBin)).comp (mapWithInput (snd encUnary (encList encRawDataVec)) ?_)
  let encG := encPair encI encRawDataVec
  have hIf := fst encI encRawDataVec
  have hg := snd encI encRawDataVec
  have hsubs := (kSubsetsList_poly m).comp (rawVerts_poly.comp hg)
  refine mapWithInput hsubs ?_
  have hGf := fst encG (encList encNat)
  have hX := snd encG (encList encNat)
  have hd := (fst encUnary (encList encRawDataVec)).comp (hIf.comp hGf)
  exact rawSubWeight_poly.comp ((((const k).prod hd).prod (hg.comp hGf)).prod hX)

private theorem buildIntLinearSystem_poly :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × List ℤ => buildIntLinearSystem p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encIntBin))) (encList encIntBin))
      IntLinearSystem.enc := by
  unfold buildIntLinearSystem
  let encI := encPair (encPair encUnary (encList (encList encIntBin))) (encList encIntBin)
  have hd : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ => p.1.1) encI encUnary :=
    (fst encUnary (encList (encList encIntBin))).comp (fst _ (encList encIntBin))
  have hcols : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ => p.1.2)
      encI (encList (encList encIntBin)) :=
    (snd encUnary (encList (encList encIntBin))).comp (fst _ (encList encIntBin))
  have hrhs : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ => p.2)
      encI (encList encIntBin) :=
    snd _ (encList encIntBin)
  have hnc := listLen_listInt_poly.comp hcols
  have htab : ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × List ℤ =>
        Cslib.tabulateTable p.1.1 p.1.2.length fun i j => (p.1.2.getD j []).getD i 0)
      encI Cslib.encIntTable := by
    refine Cslib.computableInPolyTime_tabulateTable hd hnc ?_
    let encT := encPair (encPair encI encUnary) encUnary
    have hctx : ComputableInPolyTime (fun t : Cslib.TableIndex _ => t.ctx) encT encI :=
      (fst encI encUnary).comp (fst _ encUnary)
    have hrow : ComputableInPolyTime (fun t : Cslib.TableIndex _ => t.row) encT encUnary :=
      (snd encI encUnary).comp (fst _ encUnary)
    have hcol : ComputableInPolyTime (fun t : Cslib.TableIndex _ => t.col) encT encUnary :=
      snd _ encUnary
    have hcolj := (listGetD (encA := encList encIntBin) []).comp ((hcols.comp hctx).prod hcol)
    exact (listGetD (encA := encIntBin) 0).comp (hcolj.prod hrow)
  exact (intTable_mk_poly.comp ((hd.prod hnc).prod htab)).prod hrhs

/-- For every fixed `k`, `zSolvabilityDecide k` is computable in polynomial time. -/
theorem zSolvabilityDecide_poly (k : ℕ) :
    ComputableInPolyTime (zSolvabilityDecide k) encSolvabilityInstance encBool := by
  unfold zSolvabilityDecide
  refine allConst (List.range (k + 1)) fun m _ => ?_
  have hd : ComputableInPolyTime (fun inst : SolvabilityInstance => inst.1)
      encSolvabilityInstance encUnary :=
    fst encUnary (encPair (encList encRawDataVec) encRawDataVec)
  have hI : ComputableInPolyTime (fun inst : SolvabilityInstance => inst.2.1)
      encSolvabilityInstance (encList encRawDataVec) :=
    (fst (encList encRawDataVec) encRawDataVec).comp
      (snd encUnary (encPair (encList encRawDataVec) encRawDataVec))
  have hv : ComputableInPolyTime (fun inst : SolvabilityInstance => inst.2.2)
      encSolvabilityInstance encRawDataVec :=
    (snd (encList encRawDataVec) encRawDataVec).comp
      (snd encUnary (encPair (encList encRawDataVec) encRawDataVec))
  have hcols := (localCols_poly k m).comp (hd.prod hI)
  have hXs := (kSubsetsList_poly m).comp (rawVerts_poly.comp hv)
  refine allWithInput hXs ?_
  have hinst := fst encSolvabilityInstance (encList encNat)
  have hX := snd encSolvabilityInstance (encList encNat)
  have hrhs := rawSubWeight_poly.comp
    ((((const k).prod (hd.comp hinst)).prod (hv.comp hinst)).prod hX)
  exact intLinearSolve_computableInPolyTime.comp
    (buildIntLinearSystem_poly.comp (((hd.comp hinst).prod (hcols.comp hinst)).prod hrhs))

/-- **Theorem 2.1 (`thm:problem2`)**: For every fixed arity `k ≥ 1`, the `ℤ`-solvability problem
is in `P`. -/
theorem thm_problem2 {k : ℕ} (hk : 1 ≤ k) :
    zSolvability k ∈ Cslib.Complexity.P encSolvabilityInstance :=
  ⟨zSolvabilityDecide k, zSolvabilityDecide_poly k, fun inst =>
    (zSolvabilityDecide_eq_true_iff hk inst).symm⟩

/-! ### 5. Corollary 11.11 (`cor:fast test`): Nonreversibility testing in `P` -/

/-- Build the rational LP system encoding `-𝔓(y) ∈ ℚ_+-Sums(𝔓(I ∪ {y}))`:
`A x ≤ -𝔓(y)`, `-A x ≤ 𝔓(y)`, `-x ≤ 0`, where the columns of `A` are `𝔓(g)` for `g ∈ y :: I`. -/
@[expose] def reversibilityLP (inst : NonrevInstance) : List LinearInequality :=
  let k := inst.1
  let d := inst.2.1
  let I' := inst.2.2.2 :: inst.2.2.1
  let cols := I'.map (rawDataProj k d)
  let m := cols.length
  let py := rawDataProj k d inst.2.2.2
  let upper := (List.range d).map fun i =>
    LinearInequality.mk (cols.map fun c => c.getD i 0) (-(py.getD i 0))
  let lower := (List.range d).map fun i =>
    LinearInequality.mk (cols.map fun c => -(c.getD i 0)) (py.getD i 0)
  let nonneg := (List.range m).map fun j =>
    LinearInequality.mk ((List.range m).map fun l => if l = j then -1 else 0) 0
  upper ++ (lower ++ nonneg)

/-- Executable polynomial-time decider for `nonrevProblem`: returns `true` iff the LP for
reversibility of `y` in `Perm(I ∪ {y})` is infeasible. -/
@[expose] def isNonrevDecide (inst : NonrevInstance) : Bool :=
  !lpDecide (reversibilityLP inst)

private theorem reversibilityLP_mem_LPFeasibility_iff (inst : NonrevInstance) :
    reversibilityLP inst ∈ Cslib.Complexity.LPFeasibility ↔
      DataVec.IsReversible
        ((insert (decodeDataVec inst.1 inst.2.1 inst.2.2.2)
          (decodeDataVecFinset inst.1 inst.2.1 inst.2.2.1) :
            Finset (DataVec ℕ inst.1 inst.2.1)) : Set (DataVec ℕ inst.1 inst.2.1))
        (decodeDataVec inst.1 inst.2.1 inst.2.2.2) := by
  classical
  set k := inst.1
  set d := inst.2.1
  set y := decodeDataVec k d inst.2.2.2
  set I_fin : Finset (DataVec ℕ k d) := insert y (decodeDataVecFinset k d inst.2.2.1)
  have hyI : y ∈ I_fin := Finset.mem_insert_self y _
  rw [lem_reversibility_characterisation I_fin hyI]
  set U : Finset (Fin d → ℤ) := I_fin.image DataVec.dataProj
  have hpyU : DataVec.dataProj y ∈ U := Finset.mem_image_of_mem _ hyI
  rw [← Finset.coe_image, isReversible_iff_ratNonneg U hpyU]
  set I' := inst.2.2.2 :: inst.2.2.1
  set cols := I'.map (rawDataProj k d)
  set m := cols.length
  set py := rawDataProj k d inst.2.2.2
  have hm_eq : m = I'.length := by simp [m, cols]
  have hcol_eq : ∀ (j : ℕ) (hj : j < m) (i : Fin d),
      (cols.getD j []).getD i.val 0 =
        DataVec.dataProj (decodeDataVec k d (I'[j]'(hm_eq ▸ hj))) i := by
    intro j hj i
    rw [List.getD_eq_getElem _ _ hj]
    simp only [cols, List.getElem_map]
    exact rawDataProj_eq_dataProj k d _ i
  have hU_eq : ∀ u : Fin d → ℤ, u ∈ U ↔
      ∃ j : Fin m, (fun i : Fin d => (cols.getD j.val []).getD i.val 0) = u := by
    intro u
    simp only [U, I_fin, decodeDataVecFinset, Finset.mem_image, Finset.mem_insert,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨v, (rfl | ⟨r, hr, rfl⟩), rfl⟩
      · refine ⟨⟨0, by simp [m, cols, I']⟩, ?_⟩
        funext i
        exact hcol_eq 0 (by simp [m, cols, I']) i
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        refine ⟨⟨j + 1, by simp [m, cols, I']; omega⟩, ?_⟩
        funext i
        exact hcol_eq (j + 1) (by simp [m, cols, I']; omega) i
    · rintro ⟨j, rfl⟩
      have hj' : j.val < I'.length := hm_eq ▸ j.isLt
      refine ⟨decodeDataVec k d I'[j.val], ?_, by funext i; exact (hcol_eq j.val j.isLt i).symm⟩
      rcases List.mem_cons.mp (List.getElem_mem hj') with heq | hmem
      · exact Or.inl (heq ▸ rfl)
      · exact Or.inr ⟨I'[j.val], hmem, rfl⟩
  constructor
  · rintro ⟨x, hx⟩
    have hx_nn : ∀ j < m, 0 ≤ x j := by
      intro j hj
      have hc : LinearInequality.mk ((List.range m).map fun l => if l = j then -1 else 0) 0 ∈
          reversibilityLP inst := by
        simp only [reversibilityLP, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
      have h := hx _ hc
      simp only [List.length_map, List.length_range] at h
      have hsum : ∑ l ∈ Finset.range m,
          ((((List.range m).map fun l => if l = j then (-1 : ℤ) else 0).getD l 0 : ℤ) : ℚ) * x l =
          -x j := by
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro l hl hlj
          have hlt : l < m := Finset.mem_range.mp hl
          simp [hlt, hlj]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
      rw [hsum] at h
      push_cast at h
      linarith
    have hx_eq : ∀ i : Fin d,
        ∑ j : Fin m, x j.val * (((cols.getD j.val []).getD i.val 0 : ℤ) : ℚ) =
          -((DataVec.dataProj y i : ℤ) : ℚ) := by
      intro i
      have hup : LinearInequality.mk (cols.map fun c => c.getD i.val 0) (-(py.getD i.val 0)) ∈
          reversibilityLP inst := by
        simp only [reversibilityLP, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨i.val, i.isLt, rfl⟩
      have hlo : LinearInequality.mk (cols.map fun c => -(c.getD i.val 0)) (py.getD i.val 0) ∈
          reversibilityLP inst := by
        simp only [reversibilityLP, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr (Or.inl ⟨i.val, i.isLt, rfl⟩)
      have h1 := hx _ hup
      have h2 := hx _ hlo
      simp only [List.length_map] at h1 h2
      have hsum1 : ∑ j ∈ Finset.range cols.length,
          (((cols.map fun c => c.getD i.val 0).getD j 0 : ℤ) : ℚ) * x j =
          ∑ j : Fin m, x j.val * (((cols.getD j.val []).getD i.val 0 : ℤ) : ℚ) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map,
          List.getD_eq_getElem _ _ j.isLt, mul_comm]
      have hsum2 : ∑ j ∈ Finset.range cols.length,
          (((cols.map fun c => -(c.getD i.val 0)).getD j 0 : ℤ) : ℚ) * x j =
          -(∑ j : Fin m, x j.val * (((cols.getD j.val []).getD i.val 0 : ℤ) : ℚ)) := by
        rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map,
          List.getD_eq_getElem _ _ j.isLt]
        push_cast; ring
      rw [hsum1] at h1
      rw [hsum2] at h2
      have hpy : py.getD i.val 0 = DataVec.dataProj y i := rawDataProj_eq_dataProj k d _ i
      rw [hpy] at h1 h2
      push_cast at h1 h2
      linarith
    -- Group `x j` by `u = cols[j] ∈ U`
    let f : Fin m → ↥U := fun j =>
      ⟨fun i : Fin d => (cols.getD j.val []).getD i.val 0, (hU_eq _).mpr ⟨j, rfl⟩⟩
    refine ⟨fun u => ∑ j ∈ Finset.univ.filter (fun j => f j = u), x j.val,
      fun u => Finset.sum_nonneg fun j _ => hx_nn j.val j.isLt, ?_⟩
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    rw [← hx_eq i]
    have hfiber : ∑ u : ↥U, (∑ j ∈ Finset.univ.filter (fun j => f j = u), x j.val) * (u.1 i : ℚ) =
        ∑ u : ↥U, ∑ j ∈ Finset.univ.filter (fun j => f j = u), x j.val * ((f j).1 i : ℚ) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [hfiber, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  · rintro ⟨q, hq0, hqsum⟩
    -- Choose one index `idx u : Fin m` for each `u ∈ U`
    have hpick : ∀ u : ↥U, ∃ j : Fin m,
        (fun i : Fin d => (cols.getD j.val []).getD i.val 0) = u.1 :=
      fun u => (hU_eq u.1).mp u.2
    choose idx hidx using hpick
    let x : ℕ → ℚ := fun j =>
      if h : j < m then ∑ u ∈ Finset.univ.filter (fun u : ↥U => idx u = ⟨j, h⟩), q u else 0
    refine ⟨x, fun c hc => ?_⟩
    simp only [reversibilityLP, List.mem_append, List.mem_map, List.mem_range] at hc
    have hsum_x : ∀ i : Fin d,
        ∑ j ∈ Finset.range m, (((cols.getD j []).getD i.val 0 : ℤ) : ℚ) * x j =
          -((py.getD i.val 0 : ℤ) : ℚ) := by
      intro i
      rw [← Fin.sum_univ_eq_sum_range]
      have hterm : ∀ j : Fin m,
          (((cols.getD j.val []).getD i.val 0 : ℤ) : ℚ) * x j.val =
          ∑ u ∈ Finset.univ.filter (fun u : ↥U => idx u = j), q u * (u.1 i : ℚ) := by
        intro j
        simp only [x, j.isLt, ↓reduceDIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have heq := (Finset.mem_filter.mp hu).2
        have hci : (cols.getD j.val []).getD i.val 0 = u.1 i := by
          rw [← heq]; exact congrFun (hidx u) i
        rw [hci, mul_comm]
      simp_rw [hterm]
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      have hi := congrFun hqsum i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hi
      rw [hi, rawDataProj_eq_dataProj]
    rcases hc with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · change ∑ l ∈ Finset.range (cols.map fun c => c.getD i 0).length,
          (((cols.map fun c => c.getD i 0).getD l 0 : ℤ) : ℚ) * x l ≤ (-(py.getD i 0) : ℤ)
      rw [List.length_map]
      have h1 : ∑ l ∈ Finset.range cols.length,
          (((cols.map fun c => c.getD i 0).getD l 0 : ℤ) : ℚ) * x l =
          ∑ l ∈ Finset.range m, (((cols.getD l []).getD i 0 : ℤ) : ℚ) * x l := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlt : l < cols.length := Finset.mem_range.mp hl
        rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map,
          List.getD_eq_getElem _ _ hlt]
      rw [h1, hsum_x ⟨i, hi⟩]
      push_cast; linarith
    · change ∑ l ∈ Finset.range (cols.map fun c => -(c.getD i 0)).length,
          (((cols.map fun c => -(c.getD i 0)).getD l 0 : ℤ) : ℚ) * x l ≤ (py.getD i 0 : ℤ)
      rw [List.length_map]
      have h1 : ∑ l ∈ Finset.range cols.length,
          (((cols.map fun c => -(c.getD i 0)).getD l 0 : ℤ) : ℚ) * x l =
          -(∑ l ∈ Finset.range m, (((cols.getD l []).getD i 0 : ℤ) : ℚ) * x l) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlt : l < cols.length := Finset.mem_range.mp hl
        rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map,
          List.getD_eq_getElem _ _ hlt]
        push_cast; ring
      rw [h1, hsum_x ⟨i, hi⟩]
      linarith
    · have hj' : j < m := hj
      change ∑ l ∈ Finset.range ((List.range m).map fun l => if l = j then (-1 : ℤ) else 0).length,
          ((((List.range m).map fun l => if l = j then (-1 : ℤ) else 0).getD l 0 : ℤ) : ℚ) * x l ≤
          ((0 : ℤ) : ℚ)
      rw [List.length_map, List.length_range]
      have h1 : ∑ l ∈ Finset.range m,
          ((((List.range m).map fun l => if l = j then (-1 : ℤ) else 0).getD l 0 : ℤ) : ℚ) * x l =
          -x j := by
        rw [Finset.sum_eq_single j]
        · simp [hj']
        · intro l hl hlj
          have hlt : l < m := Finset.mem_range.mp hl
          simp [hlt, hlj]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj') hnot
      rw [h1]
      have hnn : 0 ≤ x j := by
        simp only [x, hj', ↓reduceDIte]
        exact Finset.sum_nonneg fun u _ => hq0 u
      push_cast; linarith

/-- Soundness and completeness of `isNonrevDecide` for `nonrevProblem`. -/
theorem isNonrevDecide_eq_true_iff (inst : NonrevInstance) :
    isNonrevDecide inst = true ↔ inst ∈ nonrevProblem := by
  simp only [isNonrevDecide, Bool.not_eq_true', nonrevProblem, Set.mem_ofPred_eq]
  rw [← Bool.not_eq_true, lpDecide_eq_true_iff, reversibilityLP_mem_LPFeasibility_iff]

private theorem reversibilityLP_poly :
    ComputableInPolyTime reversibilityLP encNonrevInstance LPFeasibility.encSystem := by
  unfold reversibilityLP
  have hk : ComputableInPolyTime (fun inst : NonrevInstance => inst.1) encNonrevInstance encUnary :=
    fst encUnary _
  have hd : ComputableInPolyTime (fun inst : NonrevInstance => inst.2.1)
      encNonrevInstance encUnary :=
    (fst encUnary _).comp (snd encUnary _)
  have hI : ComputableInPolyTime (fun inst : NonrevInstance => inst.2.2.1)
      encNonrevInstance (encList encRawDataVec) :=
    (fst (encList encRawDataVec) encRawDataVec).comp ((snd encUnary _).comp (snd encUnary _))
  have hy : ComputableInPolyTime (fun inst : NonrevInstance => inst.2.2.2)
      encNonrevInstance encRawDataVec :=
    (snd (encList encRawDataVec) encRawDataVec).comp ((snd encUnary _).comp (snd encUnary _))
  have hI' : ComputableInPolyTime (fun inst : NonrevInstance => inst.2.2.2 :: inst.2.2.1)
      encNonrevInstance (encList encRawDataVec) :=
    (cons encRawDataVec).comp (hy.prod hI)
  have hcols : ComputableInPolyTime
      (fun inst : NonrevInstance => (inst.2.2.2 :: inst.2.2.1).map (rawDataProj inst.1 inst.2.1))
      encNonrevInstance (encList (encList encIntBin)) := by
    refine mapWithInput hI' ?_
    have hf := fst encNonrevInstance encRawDataVec
    exact rawDataProj_poly.comp (((hk.comp hf).prod (hd.comp hf)).prod (snd _ _))
  have hm := listLen_listInt_poly.comp hcols
  have hpy : ComputableInPolyTime
      (fun inst : NonrevInstance => rawDataProj inst.1 inst.2.1 inst.2.2.2)
      encNonrevInstance (encList encIntBin) :=
    rawDataProj_poly.comp ((hk.prod hd).prod hy)
  have hupper : ComputableInPolyTime
      (fun inst : NonrevInstance =>
        (List.range inst.2.1).map fun i =>
          LinearInequality.mk
            (((inst.2.2.2 :: inst.2.2.1).map (rawDataProj inst.1 inst.2.1)).map fun c =>
              c.getD i 0)
            (-((rawDataProj inst.1 inst.2.1 inst.2.2.2).getD i 0)))
      encNonrevInstance LPFeasibility.encSystem := by
    refine mapWithInput (unary_range' hd) ?_
    have hf := fst encNonrevInstance encUnary
    have hi := snd encNonrevInstance encUnary
    have hrow : ComputableInPolyTime
        (fun q : NonrevInstance × ℕ =>
          ((q.1.2.2.2 :: q.1.2.2.1).map (rawDataProj q.1.1 q.1.2.1)).map fun c => c.getD q.2 0)
        (encPair encNonrevInstance encUnary) (encList encIntBin) := by
      refine mapWithInput (hcols.comp hf) ?_
      exact (listGetD (encA := encIntBin) 0).comp
        ((snd _ (encList encIntBin)).prod (hi.comp (fst _ _)))
    have hb := intBin_neg.comp ((listGetD (encA := encIntBin) 0).comp ((hpy.comp hf).prod hi))
    exact linIneq_mk_poly.comp (hrow.prod hb)
  have hlower : ComputableInPolyTime
      (fun inst : NonrevInstance =>
        (List.range inst.2.1).map fun i =>
          LinearInequality.mk
            (((inst.2.2.2 :: inst.2.2.1).map (rawDataProj inst.1 inst.2.1)).map fun c =>
              -(c.getD i 0))
            ((rawDataProj inst.1 inst.2.1 inst.2.2.2).getD i 0))
      encNonrevInstance LPFeasibility.encSystem := by
    refine mapWithInput (unary_range' hd) ?_
    have hf := fst encNonrevInstance encUnary
    have hi := snd encNonrevInstance encUnary
    have hrow : ComputableInPolyTime
        (fun q : NonrevInstance × ℕ =>
          ((q.1.2.2.2 :: q.1.2.2.1).map (rawDataProj q.1.1 q.1.2.1)).map fun c => -(c.getD q.2 0))
        (encPair encNonrevInstance encUnary) (encList encIntBin) := by
      refine mapWithInput (hcols.comp hf) ?_
      exact intBin_neg.comp ((listGetD (encA := encIntBin) 0).comp
        ((snd _ (encList encIntBin)).prod (hi.comp (fst _ _))))
    have hb := (listGetD (encA := encIntBin) 0).comp ((hpy.comp hf).prod hi)
    exact linIneq_mk_poly.comp (hrow.prod hb)
  have hnonneg : ComputableInPolyTime
      (fun inst : NonrevInstance =>
        (List.range ((inst.2.2.2 :: inst.2.2.1).map (rawDataProj inst.1 inst.2.1)).length).map
          fun j =>
            LinearInequality.mk
              ((List.range
                ((inst.2.2.2 :: inst.2.2.1).map (rawDataProj inst.1 inst.2.1)).length).map
                fun l => if l = j then -1 else 0) 0)
      encNonrevInstance LPFeasibility.encSystem := by
    refine mapWithInput (unary_range' hm) ?_
    have hf := fst encNonrevInstance encUnary
    have hj := snd encNonrevInstance encUnary
    have hrow : ComputableInPolyTime
        (fun q : NonrevInstance × ℕ =>
          (List.range ((q.1.2.2.2 :: q.1.2.2.1).map (rawDataProj q.1.1 q.1.2.1)).length).map
            fun l => if l = q.2 then (-1 : ℤ) else 0)
        (encPair encNonrevInstance encUnary) (encList encIntBin) := by
      refine mapWithInput (unary_range' (hm.comp hf)) ?_
      exact ((snd _ encUnary).decide_eq' (hj.comp (fst _ encUnary))).ite_decide
        (const (-1 : ℤ)) (const (0 : ℤ))
    exact linIneq_mk_poly.comp (hrow.prod (const (0 : ℤ)))
  exact (listAppend encLinearInequality).comp
    (hupper.prod ((listAppend encLinearInequality).comp (hlower.prod hnonneg)))

/-- `isNonrevDecide` is computable in polynomial time (uniformly in `k` and `d`). -/
theorem isNonrevDecide_poly :
    ComputableInPolyTime isNonrevDecide encNonrevInstance encBool :=
  bool_not.comp (lpDecide_computableInPolyTime.comp reversibilityLP_poly)

/-- **Corollary 11.11 (`cor:fast test`)**: Testing whether a vector `y` is nonreversible in
`Perm(I ∪ {y})` (in particular, for `y ∈ I`, nonreversible in `Perm(I)`) is in `P`, with running
time polynomial in both the arity `k` and the dimension `d`. -/
theorem cor_fast_test :
    nonrevProblem ∈ Cslib.Complexity.P encNonrevInstance :=
  ⟨isNonrevDecide, isNonrevDecide_poly, fun inst => (isNonrevDecide_eq_true_iff inst).symm⟩

end Papers.arxiv_2109_03025

end
