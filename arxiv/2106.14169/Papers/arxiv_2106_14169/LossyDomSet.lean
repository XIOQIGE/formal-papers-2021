module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Manne, Geevarghese Philip, Saket
   Saurabh, Prafullkumar Tale, "$\alpha$-approximate Reductions: a Novel Source of Heuristics
   for Better Approximation Algorithms", arXiv:2106.14169, https://arxiv.org/abs/2106.14169.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14169.IsolatedPendantAlg
public import Papers.arxiv_2106_14169.DDegAlg
public import CslibFrontier.Computability.WordRAM.Turing.ListOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.WordRAM.Native

/-!
# Instantiated Approximate Reduction Rules for Dominating Set and Non-Vacuity Witnesses

This module connects the concrete Word-RAM algorithms of **Lemma 3.3** (`IsolatedPendantAlg.lean`)
and **Lemma 3.5** (`DDegAlg.lean`) directly into the §2.2 lossy kernelization framework of
`Preliminaries.lean` (`ParameterizedMinProblem`, `StrictApproxReductionRule`,
`ApproxReductionRule`), via `Cslib.WordRAM.Program.ComputesListInTime.turingComputableInPolyTime`:

* `encCSRGraph`: injective bitstring encoding of `CSRBlueRedGraph` via `encList encNat ∘ encodeCSR`.
* `dsMinProblem`: the Generalized Dominating Set minimization problem on
  `(CSRBlueRedGraph, List Bool)` matching `dsValue` and `dsOpt` (`dsMinProblem_opt`).
* `isolatedPendantWords_polyTime` and `dDegWords_polyTime`: multi-tape Turing-machine
  polynomial-time certificates transported directly from `isolatedPendantProgram` and `dDegProgram`.
* `isolatedPendantRule : StrictApproxReductionRule dsMinProblem 1`: genuine strict `1`-approximate
  reduction rule applying Reduction Rules 3.1 and 3.2 exhaustively.
* `dDegRule : ApproxReductionRule dsMinProblem 2`: genuine `2`-approximate reduction rule applying
  Reduction Rule 3.3 via the greedy `O(n log n + m)` algorithm.
* `combinedDSReductionRule : ApproxReductionRule dsMinProblem 2`: sequential composition of
  `isolatedPendantRule` followed by `dDegRule`.
* Concrete non-degenerate joint-hypothesis witnesses on a 7-vertex graph `witnessGraph7` exercising
  every main definition, reduction rule, and theorem non-vacuously.

## Main definitions

* `Papers.arxiv_2106_14169.encCSRGraph`, `Papers.arxiv_2106_14169.decodeSubset`,
  `Papers.arxiv_2106_14169.encodeSubset`, `Papers.arxiv_2106_14169.dsMinProblem`.
* `Papers.arxiv_2106_14169.isolatedPendantRule`, `Papers.arxiv_2106_14169.dDegRule`,
  `Papers.arxiv_2106_14169.combinedDSReductionRule`.
* `Papers.arxiv_2106_14169.witnessGraph7`: concrete 7-vertex non-vacuity witness.

## Main results

* `Papers.arxiv_2106_14169.dsMinProblem_opt`: exact equality between `dsMinProblem.opt` and
  `dsOpt`.
* `Papers.arxiv_2106_14169.isolatedPendantWords_polyTime`,
  `Papers.arxiv_2106_14169.dDegWords_polyTime`.
* `Papers.arxiv_2106_14169.witnessGraph7_nonvacuous`: joint non-vacuity theorem.
-/

public section

namespace Papers.arxiv_2106_14169

open Turing.MultiTapeTM
open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.DFS

/-! ### Bitstring Encoding of `CSRBlueRedGraph` and `dsMinProblem` -/

section ProblemEncoding

theorem CSRBlueRedGraph.encodeCSR_injective : Function.Injective CSRBlueRedGraph.encodeCSR := by
  intro G1 G2 h
  have hn : G1.n = G2.n := by
    have h1 := G1.init_n (r := 1)
    have h2 := G2.init_n (r := 1)
    rw [h] at h1
    exact h1.symm.trans h2
  cases G1 with
  | mk n1 adj1 nd1 ll1 sy1 blue1 =>
    cases G2 with
    | mk n2 adj2 nd2 ll2 sy2 blue2 =>
      dsimp only at hn
      subst hn
      let g1 : CSRBlueRedGraph := ⟨n1, adj1, nd1, ll1, sy1, blue1⟩
      let g2 : CSRBlueRedGraph := ⟨n1, adj2, nd2, ll2, sy2, blue2⟩
      have hmem : (Data.init g1.encodeCSR : Data 1).mem = (Data.init g2.encodeCSR : Data 1).mem :=
        congrArg (fun L => (Data.init L : Data 1).mem) h
      have h2m : g1.twoM = g2.twoM := by
        have h1 := g1.init_twoM (r := 1)
        have h2 := g2.init_twoM (r := 1)
        rw [hmem] at h1
        exact h1.symm.trans h2
      have hoff : ∀ i ≤ n1, csrOffset adj1 i = csrOffset adj2 i := fun i hi => by
        have h1 := (g1.csrAt_init (r := 1)).1 i hi
        have h2 := (g2.csrAt_init (r := 1)).1 i hi
        rw [hmem] at h1
        exact h1.symm.trans h2
      have hadj : adj1 = adj2 := by
        funext v
        have hlen1 := g1.csrOffset_succ_eq v
        have hlen2 := g2.csrOffset_succ_eq v
        have hlen : (adj1 v).length = (adj2 v).length := by
          have ho0 := hoff v.val (Nat.le_of_lt v.isLt)
          have ho1 := hoff (v.val + 1) (show v.val + 1 ≤ n1 by omega)
          dsimp only [g1, g2] at hlen1 hlen2
          omega
        refine List.ext_getElem hlen fun k hk1 hk2 => Fin.ext ?_
        have h1 := (g1.csrAt_init (r := 1)).2 v k hk1
        have h2 := (g2.csrAt_init (r := 1)).2 v k hk2
        have ho0 := hoff v.val (Nat.le_of_lt v.isLt)
        dsimp only [g1, g2] at h1 h2
        rw [hmem, ho0] at h1
        exact h1.symm.trans h2
      have hblue : blue1 = blue2 := by
        funext v
        have h1 := g1.init_blue (r := 1) v
        have h2 := g2.init_blue (r := 1) v
        dsimp only [g1, g2] at h1 h2
        rw [hmem, h2m] at h1
        have heq := h1.symm.trans h2
        cases a : blue1 v <;> cases b : blue2 v <;> simp_all
      clear g1 g2 hmem h2m hoff
      subst hadj; subst hblue; rfl

/-- Canonical bitstring encoding of `CSRBlueRedGraph` via `encList encNat ∘ encodeCSR`. -/
@[expose] def encCSRGraph : CSRBlueRedGraph ↪ List Bool :=
  ⟨fun G => encList encNat G.encodeCSR,
    (encList encNat).injective.comp CSRBlueRedGraph.encodeCSR_injective⟩

theorem length_encodeCSR_le_encCSRGraph (G : CSRBlueRedGraph) :
    G.encodeCSR.length ≤ (encCSRGraph G).length :=
  length_le_length_encList encNat G.encodeCSR

theorem size_le_encCSRGraph (G : CSRBlueRedGraph) :
    G.n + G.m + 2 ≤ (encCSRGraph G).length := by
  have h1 := length_encodeCSR_le_encCSRGraph G
  have h2 := G.length_encodeCSR
  have h3 := G.twoM_eq_two_mul_m
  omega

/-- Decode a candidate bitstring `bs : List Bool` into a vertex subset of `Fin G.n`. -/
@[expose] def decodeSubset (G : CSRBlueRedGraph) (bs : List Bool) : Finset (Fin G.n) :=
  Finset.univ.filter fun v : Fin G.n => bs.getD v.val false = true

/-- Encode a vertex subset `S : Finset (Fin G.n)` into its `n`-bit characteristic vector. -/
@[expose] def encodeSubset (G : CSRBlueRedGraph) (S : Finset (Fin G.n)) : List Bool :=
  (List.finRange G.n).map fun v => decide (v ∈ S)

theorem length_encodeSubset (G : CSRBlueRedGraph) (S : Finset (Fin G.n)) :
    (encodeSubset G S).length = G.n := by
  simp [encodeSubset]

theorem decodeSubset_encodeSubset (G : CSRBlueRedGraph) (S : Finset (Fin G.n)) :
    decodeSubset G (encodeSubset G S) = S := by
  ext v
  rw [decodeSubset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, encodeSubset, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp)]
  simp

/-- Generalized Dominating Set (`main.tex:531-540`) as a `ParameterizedMinProblem` over
`CSRBlueRedGraph` instances and raw bitstring solutions `encBits`. -/
@[expose] noncomputable def dsMinProblem : ParameterizedMinProblem encCSRGraph encBits where
  val G _ bs := dsValue G.toBlueRedGraph (decodeSubset G bs)

theorem dsMinProblem_isSolution_encodeSubset (G : CSRBlueRedGraph) (k : ℕ)
    (S : Finset (Fin G.n)) :
    dsMinProblem.IsSolution G k (encodeSubset G S) := by
  change (encBits (encodeSubset G S)).length ≤ (encCSRGraph G).length + k
  have h1 := size_le_encCSRGraph G
  simp only [encBits_apply, length_encodeSubset]
  omega

/-- The parameterized minimum value `dsMinProblem.opt G k` equals `dsOpt G.toBlueRedGraph`. -/
theorem dsMinProblem_opt (G : CSRBlueRedGraph) (k : ℕ) :
    dsMinProblem.opt G k = (dsOpt G.toBlueRedGraph : ENNReal) := by
  rw [dsOpt_eq_sInf]
  apply le_antisymm
  · refine le_sInf ?_
    rintro v ⟨S, rfl⟩
    exact sInf_le ⟨encodeSubset G S, dsMinProblem_isSolution_encodeSubset G k S, by
      simp [dsMinProblem, decodeSubset_encodeSubset]⟩
  · refine le_sInf ?_
    rintro v ⟨bs, _, rfl⟩
    exact sInf_le ⟨decodeSubset G bs, rfl⟩

end ProblemEncoding

/-! ### Polynomial-Time Transport from Word-RAM to Multi-Tape Turing Machines -/

section PolyTimeTransport

private theorem fits_of_logWidth_seven (G : CSRBlueRedGraph) {w : ℕ}
    (hw : logWidth 7 (G.n + G.m + 2) ≤ w) :
    Fits w (G.n * G.n + 24 * (G.n + G.m + 2)) := by
  rw [fits_iff]
  set s := G.n + G.m + 2
  have hs2 : 2 ≤ s := by omega
  have hlog : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by decide) s
  have hbase : s + 1 ≤ 2 ^ (Nat.log 2 s + 1) := hlog
  have hpow7 : (s + 1) ^ 7 ≤ 2 ^ (logWidth 7 s) := by
    have hmul : 2 ^ (logWidth 7 s) = (2 ^ (Nat.log 2 s + 1)) ^ 7 := by
      simp only [logWidth, Nat.mul_comm 7, pow_mul]
    rw [hmul]
    exact Nat.pow_le_pow_left hbase 7
  have hmono : 2 ^ (logWidth 7 s) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hs3 : 3 ≤ s + 1 := by omega
  have h3_5 : 243 ≤ (s + 1) ^ 5 := by
    calc 243 = 3 ^ 5 := by norm_num
      _ ≤ (s + 1) ^ 5 := Nat.pow_le_pow_left hs3 5
  have hsq : 243 * (s + 1) ^ 2 ≤ (s + 1) ^ 7 := by
    calc 243 * (s + 1) ^ 2 ≤ (s + 1) ^ 5 * (s + 1) ^ 2 := Nat.mul_le_mul_right _ h3_5
      _ = (s + 1) ^ 7 := by rw [← pow_add]
  have hgn : G.n ≤ s := by omega
  have hgn2 : G.n * G.n ≤ s * s := Nat.mul_le_mul hgn hgn
  have htarget : G.n * G.n + 24 * s < 243 * (s + 1) ^ 2 := by
    have hs_sq : s * s ≤ (s + 1) ^ 2 := by nlinarith
    have hs_lin : s ≤ (s + 1) ^ 2 := by nlinarith
    nlinarith
  exact lt_of_lt_of_le htarget (hsq.trans (hpow7.trans hmono))

private theorem size_polyBounded :
    PolyBounded (fun G : CSRBlueRedGraph => (encCSRGraph G).length) (fun G => G.n + G.m + 2) :=
  PolyBounded.of_forall_le 1 1 fun G => by
    have h := size_le_encCSRGraph G
    simp only [Nat.one_mul, pow_one]; omega

private theorem encodeCSR_polyTime :
    ComputableInPolyTime CSRBlueRedGraph.encodeCSR encCSRGraph (encList encNat) :=
  ComputableInPolyTime.of_enc_eq (f := id) ComputableInPolyTime.id' fun _ => rfl

/-- Multi-tape Turing-machine polynomial-time certificate for `isolatedPendantWords`,
transported directly from the `O(n + m)` Word-RAM program `isolatedPendantProgram`. -/
theorem isolatedPendantWords_polyTime :
    ComputableInPolyTime isolatedPendantWords encCSRGraph (encList encNat) := by
  have hT : Cslib.PolynomiallyBounded (fun s : ℕ => 50 * s) :=
    Cslib.polynomiallyBounded_iff_le.mpr ⟨50, 1, fun n => by simp⟩
  have hlen : PolyBounded (fun G : CSRBlueRedGraph => (encCSRGraph G).length)
      (fun G => (isolatedPendantWords G).length) :=
    PolyBounded.of_forall_le 2 1 fun G => by
      have h := size_le_encCSRGraph G
      rw [length_isolatedPendantWords]; simp only [pow_one]; omega
  have hram : isolatedPendantProgram.ComputesListInTime
      (fun _ G => G.encodeCSR) (fun G _ => 50 * (G.n + G.m + 2))
      (fun G w => logWidth 7 (G.n + G.m + 2) ≤ w) isolatedPendantWords := by
    intro G w hw hinf
    have hfit := (fits_of_logWidth_seven G hw).of_le (by omega : 8 * (G.n + G.m + 2) ≤ _)
    obtain ⟨t, ht, hle⟩ := computesListInTime_isolatedPendantProgram G w hfit hinf
    exact ⟨t, ht, by dsimp only at hle ⊢; omega⟩
  exact hram.turingComputableInPolyTime checkedOp_polyTime hT size_polyBounded encodeCSR_polyTime
    hlen

/-- Multi-tape Turing-machine polynomial-time certificate for `dDegWords`, transported directly
from the `O(n log n + m)` Word-RAM program `dDegProgram`. -/
theorem dDegWords_polyTime :
    ComputableInPolyTime dDegWords encCSRGraph (encList encNat) := by
  have hT : Cslib.PolynomiallyBounded (fun s : ℕ => 420 * (s * s + s)) := by
    refine Cslib.polynomiallyBounded_iff_le.mpr ⟨840, 2, fun n => ?_⟩
    nlinarith
  have hlen : PolyBounded (fun G : CSRBlueRedGraph => (encCSRGraph G).length)
      (fun G => (dDegWords G).length) :=
    PolyBounded.of_forall_le 3 1 fun G => by
      have h := size_le_encCSRGraph G
      rw [length_dDegWords]; simp only [pow_one]; omega
  have hram : dDegProgram.ComputesListInTime
      (fun _ G => G.encodeCSR) (fun G _ => 420 * ((G.n + G.m + 2) * (G.n + G.m + 2) +
        (G.n + G.m + 2)))
      (fun G w => logWidth 7 (G.n + G.m + 2) ≤ w) dDegWords := by
    intro G w hw hinf
    have hfit := fits_of_logWidth_seven G hw
    obtain ⟨t, ht, hle⟩ := computesListInTime_dDegProgram G w hfit hinf
    have hclog : Nat.clog 2 G.n ≤ G.n :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
    have hmul : G.n * Nat.clog 2 G.n ≤ (G.n + G.m + 2) * (G.n + G.m + 2) :=
      Nat.mul_le_mul (by omega) (hclog.trans (by omega))
    exact ⟨t, ht, by dsimp only at hle ⊢; omega⟩
  exact hram.turingComputableInPolyTime checkedOp_polyTime hT size_polyBounded encodeCSR_polyTime
    hlen

/-- The vertex count `G.n` is computable in unary in polynomial time from `encCSRGraph G`. -/
private theorem n_unary_polyTime :
    ComputableInPolyTime (fun G : CSRBlueRedGraph => G.n) encCSRGraph encUnary := by
  have h3 : ComputableInPolyTime (fun G : CSRBlueRedGraph => (dDegWords G).length)
      encCSRGraph encUnary :=
    (ComputableInPolyTime.length encNat).comp dDegWords_polyTime
  have h2 : ComputableInPolyTime (fun G : CSRBlueRedGraph => (isolatedPendantWords G).length)
      encCSRGraph encUnary :=
    (ComputableInPolyTime.length encNat).comp isolatedPendantWords_polyTime
  have hsub := ComputableInPolyTime.unary_sub' h3 h2
  refine hsub.of_enc_eq fun G => ?_
  have heq : (dDegWords G).length - (isolatedPendantWords G).length = G.n := by
    rw [length_dDegWords, length_isolatedPendantWords]; omega
  rw [heq]

/-- Generic polynomial-time CSR recoloring: replacing `G.blue` with the first `G.n` words of a
polytime word list `words G`. -/
private theorem withBlue_polyTime {f : CSRBlueRedGraph → CSRBlueRedGraph}
    {words : CSRBlueRedGraph → List ℕ}
    (hwords : ComputableInPolyTime words encCSRGraph (encList encNat))
    (henc : ∀ G, (f G).encodeCSR =
      G.encodeCSR.take (G.encodeCSR.length - G.n) ++ (words G).take G.n) :
    ComputableInPolyTime f encCSRGraph encCSRGraph := by
  have hlen_csr : ComputableInPolyTime (fun G : CSRBlueRedGraph => G.encodeCSR.length)
      encCSRGraph encUnary :=
    (ComputableInPolyTime.length encNat).comp encodeCSR_polyTime
  have hpref : ComputableInPolyTime
      (fun G : CSRBlueRedGraph => G.encodeCSR.take (G.encodeCSR.length - G.n))
      encCSRGraph (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput encodeCSR_polyTime
      (ComputableInPolyTime.unary_sub' hlen_csr n_unary_polyTime)
  have hsuf : ComputableInPolyTime (fun G : CSRBlueRedGraph => (words G).take G.n)
      encCSRGraph (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput hwords n_unary_polyTime
  have hcat := ComputableInPolyTime.listAppend' hpref hsuf
  exact hcat.of_enc_eq fun G => by
    change encList encNat ((f G).encodeCSR) = _
    rw [henc G]

/-- Generic polynomial-time solution lifting: OR-ing `bs'` bit-by-bit with the `n`-word indicator
at offset `G.n` inside `words G`. -/
private theorem lift_union_polyTime {words : CSRBlueRedGraph → List ℕ}
    (hwords : ComputableInPolyTime words encCSRGraph (encList encNat)) :
    let encP := encPair encCSRGraph encUnary
    let encIn := encPair encP (encPair encP encBits)
    ComputableInPolyTime
      (fun q : (CSRBlueRedGraph × ℕ) × (CSRBlueRedGraph × ℕ) × List Bool =>
        (List.range q.1.1.n).map fun i =>
          q.2.2.getD i false || decide ((words q.1.1).getD (q.1.1.n + i) 0 ≠ 0))
      encIn encBits := by
  intro encP encIn
  have hG : ComputableInPolyTime
      (fun q : (CSRBlueRedGraph × ℕ) × (CSRBlueRedGraph × ℕ) × List Bool => q.1.1)
      encIn encCSRGraph :=
    (ComputableInPolyTime.fst encCSRGraph encUnary).comp
      (ComputableInPolyTime.fst encP (encPair encP encBits))
  have hbs : ComputableInPolyTime
      (fun q : (CSRBlueRedGraph × ℕ) × (CSRBlueRedGraph × ℕ) × List Bool => q.2.2)
      encIn encBits :=
    (ComputableInPolyTime.snd encP encBits).comp
      (ComputableInPolyTime.snd encP (encPair encP encBits))
  have hn : ComputableInPolyTime
      (fun q : (CSRBlueRedGraph × ℕ) × (CSRBlueRedGraph × ℕ) × List Bool => q.1.1.n)
      encIn encUnary := n_unary_polyTime.comp hG
  have hw : ComputableInPolyTime
      (fun q : (CSRBlueRedGraph × ℕ) × (CSRBlueRedGraph × ℕ) × List Bool => words q.1.1)
      encIn (encList encNat) := hwords.comp hG
  have hrange : ComputableInPolyTime
      (fun q : (CSRBlueRedGraph × ℕ) × (CSRBlueRedGraph × ℕ) × List Bool => List.range q.1.1.n)
      encIn (encList encUnary) := ComputableInPolyTime.range.comp hn
  -- Map `i ↦ bs'.getD i false || decide ((words G).getD (G.n + i) 0 ≠ 0)` via `mapWithInput`.
  have hbody : ComputableInPolyTime
      (fun p : ((CSRBlueRedGraph × ℕ) × (CSRBlueRedGraph × ℕ) × List Bool) × ℕ =>
        p.1.2.2.getD p.2 false || decide ((words p.1.1.1).getD (p.1.1.1.n + p.2) 0 ≠ 0))
      (encPair encIn encUnary) encBool := by
    have hq := ComputableInPolyTime.fst encIn encUnary
    have hi := ComputableInPolyTime.snd encIn encUnary
    have hb1 : ComputableInPolyTime
        (fun p : ((CSRBlueRedGraph × ℕ) × (CSRBlueRedGraph × ℕ) × List Bool) × ℕ =>
          p.1.2.2.getD p.2 false)
        (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (hbs.comp hq) hi false
    have hval : ComputableInPolyTime
        (fun p : ((CSRBlueRedGraph × ℕ) × (CSRBlueRedGraph × ℕ) × List Bool) × ℕ =>
          (words p.1.1.1).getD (p.1.1.1.n + p.2) 0)
        (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (hw.comp hq)
        (ComputableInPolyTime.unary_add' (hn.comp hq) hi) 0
    have hneq0 : ComputableInPolyTime
        (fun p : ((CSRBlueRedGraph × ℕ) × (CSRBlueRedGraph × ℕ) × List Bool) × ℕ =>
          decide ((words p.1.1.1).getD (p.1.1.1.n + p.2) 0 ≠ 0))
        (encPair encIn encUnary) encBool := by
      have heq0 := ComputableInPolyTime.beq hval (ComputableInPolyTime.const 0)
      exact (ComputableInPolyTime.bool_not.comp heq0).of_enc_eq fun p => by
        simp only [Function.comp_apply]
        congr 1
    exact ComputableInPolyTime.bool_or.comp (hb1.prod hneq0)
  have hlist : ComputableInPolyTime
      (fun q : (CSRBlueRedGraph × ℕ) × (CSRBlueRedGraph × ℕ) × List Bool =>
        (List.range q.1.1.n).map fun i =>
          q.2.2.getD i false || decide ((words q.1.1).getD (q.1.1.n + i) 0 ≠ 0))
      encIn (encList encBool) :=
    ComputableInPolyTime.mapWithInput hrange hbody
  exact (bits_encList_polyTime encBool).2.comp hlist

end PolyTimeTransport

/-! ### Instantiated Strict `1`-Approximate and `2`-Approximate Reduction Rules -/

section Rules

/-- Reduced `CSRBlueRedGraph` produced by exhaustively applying Reduction Rules 3.1 and 3.2. -/
@[expose] def isolatedPendantCSR (G : CSRBlueRedGraph) : CSRBlueRedGraph :=
  G.withBlue (isolatedPendantFinal G).blue

/-- Reduced `CSRBlueRedGraph` produced by the greedy Reduction Rule 3.3 algorithm. -/
@[expose] def dDegCSR (G : CSRBlueRedGraph) : CSRBlueRedGraph :=
  G.withBlue (dDegFinal G).blue

/-- **Strict `1`-Approximate Reduction Rule (RR 3.1 + RR 3.2, Lemmas 3.1–3.3)** instantiated on
`dsMinProblem`, with polynomial-time `reduce` and `lift` certified directly from
`isolatedPendantProgram`. -/
noncomputable def isolatedPendantRule : StrictApproxReductionRule dsMinProblem 1 where
  one_le_alpha := le_rfl
  alpha_ne_top := ENNReal.one_ne_top
  reduce p := (isolatedPendantCSR p.1, p.2)
  lift q :=
    (List.range q.1.1.n).map fun i =>
      q.2.2.getD i false || decide ((isolatedPendantWords q.1.1).getD (q.1.1.n + i) 0 ≠ 0)
  reduce_polyTime := by
    have hr : ComputableInPolyTime isolatedPendantCSR encCSRGraph encCSRGraph :=
      withBlue_polyTime isolatedPendantWords_polyTime fun G => by
        rw [isolatedPendantCSR, CSRBlueRedGraph.encodeCSR_withBlue, isolatedPendantWords_take]
    exact (hr.comp (ComputableInPolyTime.fst encCSRGraph encUnary)).prod
      (ComputableInPolyTime.snd encCSRGraph encUnary)
  lift_polyTime := lift_union_polyTime isolatedPendantWords_polyTime
  lift_isSolution G k bs' _ := by
    change (encBits ((List.range G.n).map _)).length ≤ (encCSRGraph G).length + k
    have h1 := size_le_encCSRGraph G
    simp only [encBits_apply, List.length_map, List.length_range]
    omega
  strict_ratio_le G k bs' _ := by
    rw [dsMinProblem_opt G k, dsMinProblem_opt (isolatedPendantCSR G) k]
    dsimp only [dsMinProblem]
    have hdec : decodeSubset G
        ((List.range G.n).map fun i =>
          bs'.getD i false || decide ((isolatedPendantWords G).getD (G.n + i) 0 ≠ 0)) =
        decodeSubset G bs' ∪ isolatedPendantLifted G := by
      ext v
      rw [Finset.mem_union, decodeSubset, decodeSubset, Finset.mem_filter, Finset.mem_filter,
        mem_isolatedPendantLifted]
      simp only [Finset.mem_univ, true_and, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simp), Option.getD_some]
      simp only [List.getElem_map, List.getElem_range, Bool.or_eq_true, decide_eq_true_eq]
      have hget : (isolatedPendantWords G).getD (G.n + v.val) 0 =
          ((isolatedPendantFinal G).lifted v).toNat := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_isolatedPendantWords]; omega), Option.getD_some]
        exact getElem_isolatedPendantWords_lifted G v
      rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, hget]
      cases (isolatedPendantFinal G).lifted v <;> simp
    rw [hdec]
    exact isolatedPendantFinal_strict_one_approx G (decodeSubset G bs')

/-- **`2`-Approximate Reduction Rule (RR 3.3, Lemmas 3.4–3.5)** instantiated on `dsMinProblem`,
with polynomial-time `reduce` and `lift` certified directly from `dDegProgram`. -/
noncomputable def dDegRule : ApproxReductionRule dsMinProblem 2 where
  one_le_alpha := by norm_num
  alpha_ne_top := by simp
  reduce p := (dDegCSR p.1, p.2)
  lift q :=
    (List.range q.1.1.n).map fun i =>
      q.2.2.getD i false || decide ((dDegWords q.1.1).getD (q.1.1.n + i) 0 ≠ 0)
  reduce_polyTime := by
    have hr : ComputableInPolyTime dDegCSR encCSRGraph encCSRGraph :=
      withBlue_polyTime dDegWords_polyTime fun G => by
        rw [dDegCSR, CSRBlueRedGraph.encodeCSR_withBlue, dDegWords_take]
    exact (hr.comp (ComputableInPolyTime.fst encCSRGraph encUnary)).prod
      (ComputableInPolyTime.snd encCSRGraph encUnary)
  lift_polyTime := lift_union_polyTime dDegWords_polyTime
  lift_isSolution G k bs' _ := by
    change (encBits ((List.range G.n).map _)).length ≤ (encCSRGraph G).length + k
    have h1 := size_le_encCSRGraph G
    simp only [encBits_apply, List.length_map, List.length_range]
    omega
  ratio_le G k bs' _ := by
    rw [dsMinProblem_opt G k, dsMinProblem_opt (dDegCSR G) k]
    dsimp only [dsMinProblem]
    have hdec : decodeSubset G
        ((List.range G.n).map fun i =>
          bs'.getD i false || decide ((dDegWords G).getD (G.n + i) 0 ≠ 0)) =
        liftDDeg (dDegX G) (decodeSubset G bs') := by
      ext v
      rw [mem_liftDDeg, decodeSubset, decodeSubset, Finset.mem_filter, Finset.mem_filter,
        mem_dDegX]
      simp only [Finset.mem_univ, true_and, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simp), Option.getD_some]
      simp only [List.getElem_map, List.getElem_range, Bool.or_eq_true, decide_eq_true_eq]
      have hget : (dDegWords G).getD (G.n + v.val) 0 = ((dDegFinal G).inX v).toNat := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_dDegWords]; omega), Option.getD_some,
          getElem_dDegWords_inX G (by omega) (by omega)]
        simp
      rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, hget]
      cases (dDegFinal G).inX v <;> simp
    rw [hdec]
    exact dDegFinal_two_approx G (decodeSubset G bs')

/-- Sequential composition of exhaustive RR 3.1+3.2 (`1`-approx) followed by RR 3.3 (`2`-approx),
giving a combined `2`-approximate reduction rule on `dsMinProblem` (`1 * 2 = 2`). -/
noncomputable def combinedDSReductionRule : ApproxReductionRule dsMinProblem 2 :=
  let R := isolatedPendantRule.toApproxReductionRule.comp dDegRule
  { one_le_alpha := by norm_num
    alpha_ne_top := by simp
    reduce := R.reduce
    lift := R.lift
    reduce_polyTime := R.reduce_polyTime
    lift_polyTime := R.lift_polyTime
    lift_isSolution := R.lift_isSolution
    ratio_le := fun I k S' hS' => by simpa [R] using R.ratio_le I k S' hS' }

end Rules

/-! ### Concrete Non-Degenerate Intended-Domain Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete 7-vertex blue-red graph (`V = Fin 7`, `V_b = V`, `V_r = ∅`) with an isolated vertex
`0`, a pendant edge `1–2`, and two disjoint edges `3–4` and `5–6`. -/
@[expose] def witnessGraph7 : CSRBlueRedGraph where
  n := 7
  adj
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => [⟨2, by omega⟩]
    | ⟨2, _⟩ => [⟨1, by omega⟩]
    | ⟨3, _⟩ => [⟨4, by omega⟩]
    | ⟨4, _⟩ => [⟨3, by omega⟩]
    | ⟨5, _⟩ => [⟨6, by omega⟩]
    | ⟨6, _⟩ => [⟨5, by omega⟩]
  blue _ := true
  nodup v := by fin_cases v <;> decide
  loopless v := by fin_cases v <;> decide
  symm u v := by fin_cases u <;> fin_cases v <;> decide

/-- Helper vertex constructor for `witnessGraph7`. -/
abbrev witnessVertex7 (k : ℕ) (hk : k < witnessGraph7.n := by decide) :
    Fin witnessGraph7.n := ⟨k, hk⟩

/-- Explicit `|X| = 2` witness `X = {1, 3}` with `ψ(1) = 0, ψ(3) = 5` on `witnessGraph7`. -/
@[expose] def witnessX7 : Finset (Fin witnessGraph7.n) := {witnessVertex7 1, witnessVertex7 3}

/-- Witness map `ψ` pairing `1 ↦ 0` and `3 ↦ 5` on `witnessGraph7`. -/
@[expose] def witnessPsi7 (v : Fin witnessGraph7.n) : Fin witnessGraph7.n :=
  if v.val = 1 then witnessVertex7 0 else if v.val = 3 then witnessVertex7 5 else v

/-- Joint non-vacuity certificate on the non-degenerate 7-vertex graph `witnessGraph7`:
simultaneously exhibits an isolated blue vertex (`0`, RR 3.1), a pendant blue vertex (`1` adjacent
to `2`, RR 3.2), an explicit `|X| = 2` valid RR 3.3 witness `(witnessX7, witnessPsi7)` satisfying
`IsValidDDegWitness`, a nonempty greedy output `dDegX witnessGraph7`, and valid Word-RAM input fit
for both `isolatedPendantProgram` and `dDegProgram` at word size `w = 16`. -/
theorem witnessGraph7_nonvacuous :
    witnessGraph7.n = 7 ∧ witnessGraph7.m = 3 ∧
    witnessVertex7 0 ∈ isolatedBlue witnessGraph7.toBlueRedGraph ∧
    (witnessVertex7 1 ∈ witnessGraph7.toBlueRedGraph.blue ∧
      IsPendant witnessGraph7.toSimpleGraph (witnessVertex7 1) ∧
      witnessGraph7.toSimpleGraph.Adj (witnessVertex7 1) (witnessVertex7 2)) ∧
    witnessX7.card = 2 ∧
    IsValidDDegWitness witnessGraph7.toBlueRedGraph witnessX7 witnessPsi7 ∧
    (dDegX witnessGraph7).Nonempty ∧
    Fits 16 (witnessGraph7.n * witnessGraph7.n + 24 * (witnessGraph7.n + witnessGraph7.m + 2)) ∧
    InputFits 16 witnessGraph7.encodeCSR := by
  have h2 : witnessGraph7.twoM = 6 := by decide
  have hm : witnessGraph7.m = 3 := by
    have h2m := witnessGraph7.twoM_eq_two_mul_m
    omega
  have hadj0 : witnessGraph7.adj (witnessVertex7 0) = [] := rfl
  have hadj1 : witnessGraph7.adj (witnessVertex7 1) = [witnessVertex7 2] := rfl
  have hadj3 : witnessGraph7.adj (witnessVertex7 3) = [witnessVertex7 4] := rfl
  have hadj5 : witnessGraph7.adj (witnessVertex7 5) = [witnessVertex7 6] := rfl
  have hpsi1 : witnessPsi7 (witnessVertex7 1) = witnessVertex7 0 := rfl
  have hpsi3 : witnessPsi7 (witnessVertex7 3) = witnessVertex7 5 := rfl
  have hblue_all : ∀ v : Fin witnessGraph7.n, v ∈ witnessGraph7.toBlueRedGraph.blue := fun v => by
    change v ∈ Finset.univ.filter fun u : Fin witnessGraph7.n => witnessGraph7.blue u = true
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ v, rfl⟩
  refine ⟨rfl, hm, ?_, ⟨hblue_all _, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_⟩
  · rw [mem_isolatedBlue_iff]
    refine ⟨hblue_all _, ?_⟩
    change witnessGraph7.toSimpleGraph.IsIsolated (witnessVertex7 0)
    rw [witnessGraph7.isIsolated_iff, hadj0]
    rfl
  · rw [witnessGraph7.isPendant_iff, hadj1]
    rfl
  · change witnessVertex7 2 ∈ witnessGraph7.adj (witnessVertex7 1)
    rw [hadj1]
    simp
  · refine
      { subset_blue := fun x _ => hblue_all x
        mapsTo_blue_sdiff := fun x hx => by
          rw [Finset.mem_sdiff]
          refine ⟨hblue_all _, ?_⟩
          intro hmem
          rw [witnessX7, Finset.mem_insert, Finset.mem_singleton] at hx hmem
          rcases hx with rfl | rfl <;>
            simp [hpsi1, hpsi3, witnessVertex7, Fin.ext_iff] at hmem
        injOn := fun x hx y hy hxy => by
          change x ∈ witnessX7 at hx
          change y ∈ witnessX7 at hy
          rw [witnessX7, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · rfl
          · simp only [hpsi1, hpsi3, witnessVertex7, Fin.ext_iff] at hxy; omega
          · simp only [hpsi1, hpsi3, witnessVertex7, Fin.ext_iff] at hxy; omega
          · rfl
        outside_nbr := fun x hx hmem => by
          rw [mem_closedNeighborFinset] at hmem
          rw [witnessX7, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;>
            simp [hpsi1, hpsi3, CSRBlueRedGraph.toBlueRedGraph_graph,
              CSRBlueRedGraph.toSimpleGraph_adj, hadj1, hadj3, witnessVertex7, Fin.ext_iff] at hmem
        no_edges := fun x1 hx1 x2 hx2 hmem => by
          rw [SimpleGraph.mem_neighborFinset] at hmem
          rw [witnessX7, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
            simp [hpsi1, hpsi3, CSRBlueRedGraph.toBlueRedGraph_graph,
              CSRBlueRedGraph.toSimpleGraph_adj, hadj1, hadj3, witnessVertex7, Fin.ext_iff] at hmem
        no_intersect := fun x1 hx1 x2 hx2 hne => by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          rw [mem_closedNeighborFinset] at hw1 hw2
          rw [witnessX7, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
          · exact hne rfl
          · simp only [hpsi1, hpsi3, CSRBlueRedGraph.toBlueRedGraph_graph,
              CSRBlueRedGraph.toSimpleGraph_adj, hadj0, hadj5, List.not_mem_nil,
              List.mem_singleton, or_false] at hw1 hw2
            rcases hw2 with rfl | rfl <;> simp [witnessVertex7, Fin.ext_iff] at hw1
          · simp only [hpsi1, hpsi3, CSRBlueRedGraph.toBlueRedGraph_graph,
              CSRBlueRedGraph.toSimpleGraph_adj, hadj0, hadj5, List.not_mem_nil,
              List.mem_singleton, or_false] at hw1 hw2
            rcases hw1 with rfl | rfl <;> simp [witnessVertex7, Fin.ext_iff] at hw2
          · exact hne rfl }
  · exact dDegFinal_nonempty_of_nonadjacent witnessGraph7
      (x := witnessVertex7 1) (z := witnessVertex7 3)
      (hblue_all _) (hblue_all _)
      (by simp [witnessVertex7, Fin.ext_iff])
      (by
        change witnessVertex7 3 ∉ witnessGraph7.adj (witnessVertex7 1)
        rw [hadj1]
        simp [witnessVertex7, Fin.ext_iff])
  · rw [fits_iff, hm]; norm_num [witnessGraph7]
  · exact witnessGraph7.inputFits_encodeCSR (B := 100)
      (by rw [CSRBlueRedGraph.workBase_eq, h2]; simp [witnessGraph7])
      (by rw [fits_iff]; norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2106_14169
