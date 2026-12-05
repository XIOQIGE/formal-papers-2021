module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.SolverBitsMachine
public import Papers.arxiv_2104_06547.AlgorithmBranchTM2

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Complexity of State Operations, `solverStepBits`, and Input Reductions

This module proves deterministic polynomial-time computability (`ComputableInPolyTime`) over
finite stack alphabets (`Turing.FinTM2`) for fixed-width state slicing and assembly (`sliceBits`,
`emptyFrameBits`, `assembleC4Flat`, `assembleStateBits`, `state*` readers), the solver
initialization and transition step (`solverInitBits`, `solverStepBits`), and the bit-level input
validators and Corollary 2 maximum-degree reduction (`degBits`, `maxDegVertexBits`,
`fixVertexListBits`, `fixVertexMaxDegBits`, `checkMinDegGe6Bits`, `checkLowDegList2Bits`).

## Main declarations

- **State layout and slicing**: `computableInPolyTime_sliceBits`,
  `computableInPolyTime_emptyFrameBits`, `computableInPolyTime_assembleC4Flat`,
  `computableInPolyTime_assembleStateBits`, `computableInPolyTime_nOfStateBits`, and
  `computableInPolyTime_state*`.
- **Solver initialization and single step**: `computableInPolyTime_solverInitBits`,
  `computableInPolyTime_solverStepBits`.
- **Validators and Corollary 2 reduction**: `computableInPolyTime_degBits`,
  `computableInPolyTime_maxDegVertexBits`, `computableInPolyTime_fixVertexListBits`,
  `computableInPolyTime_fixVertexMaxDegBits`, `computableInPolyTime_checkMinDegGe6Bits`,
  `computableInPolyTime_checkLowDegList2Bits`.

## Source correspondence

Supports the `Turing.FinTM2` step complexity and input reductions for Theorem 1, Corollary 2, and
Theorem 3 in `main.tex` (`arXiv:2104.06547v1`, `main.tex:178--534`).
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph Computability

/-! ### 1. Private Polynomial-Time Combinators -/

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma prep [Finite αΓ] (fn : α → ℕ) (b : Bool)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ List.replicate (fn x) b) :=
  (hn.prodMk (pconst b)).comp computableInPolyTime_list_replicate

end LocalCombinators

/-! ### 2. Fixed-Width Slicing, State Assembly, and Field Readers -/

section StateLayoutTM2

/-- Polynomial-time computability of fixed-length slicing `sliceBits`. -/
theorem computableInPolyTime_sliceBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fxs : α → List Bool} {foff flen : α → ℕ}
    (hxs : ComputableInPolyTime ea id fxs)
    (hoff : ComputableInPolyTime ea unaryUnit foff)
    (hlen : ComputableInPolyTime ea unaryUnit flen) :
    ComputableInPolyTime ea id (fun x ↦ sliceBits (fxs x) (foff x) (flen x)) :=
  (hlen.build_bool_list (pgetD (pfst.comp hxs) (padd (pfst.comp hoff) psnd))).of_eq fun x ↦
    (sliceBits_def (fxs x) (foff x) (flen x)).symm

private lemma pframeLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fn : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ frameLen (fn x)) :=
  (padd (pconst 1) (pmul (pconst 4) hn)).of_eq fun x ↦ (frameLen_def (fn x)).symm

private lemma pstkSlots {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fn : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ stkSlots (fn x)) :=
  (padd (pmul (pconst 3) hn) (pconst 6)).of_eq fun x ↦ (stkSlots_def (fn x)).symm

private lemma pstkOff {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fn : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ stkOff (fn x)) :=
  (padd (pconst 3) (pmul hn hn)).of_eq fun x ↦ (stkOff_def (fn x)).symm

private lemma pslotOff {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fn fi : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ slotOff (fn x) (fi x)) :=
  (padd (pstkOff hn) (pmul hi (pframeLen hn))).of_eq fun x ↦ (slotOff_def (fn x) (fi x)).symm

private lemma pc4Off {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fn : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ c4Off (fn x)) :=
  (padd (pstkOff hn) (pmul (pstkSlots hn) (pframeLen hn))).of_eq fun x ↦ (c4Off_def (fn x)).symm

private lemma pstateTotalLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fn : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ stateTotalLen (fn x)) :=
  let s := padd (pmul (pconst 4) hn) (pconst 6)
  (pmul s s).of_eq fun x ↦ by rw [stateTotalLen_def, sq]

private lemma pstateUsedLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fn : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ stateUsedLen (fn x)) :=
  (padd (padd (pc4Off hn) (pmul (pconst 8) hn)) (pconst 1)).of_eq fun x ↦
    (stateUsedLen_def (fn x)).symm

/-- Polynomial-time computability of `emptyFrameBits`. -/
theorem computableInPolyTime_emptyFrameBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ emptyFrameBits (fn x)) :=
  (prep _ false (pframeLen hn)).of_eq fun x ↦ (emptyFrameBits_def (fn x)).symm

/-- Polynomial-time computability of packed Case 4 buffer assembly `assembleC4Flat`. -/
theorem computableInPolyTime_assembleC4Flat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fcS fcL fcX1 fcY1 fcY2 fcM : α → List Bool} {fn : α → ℕ}
    (hcS : ComputableInPolyTime ea id fcS)
    (hcL : ComputableInPolyTime ea id fcL)
    (hcX1 : ComputableInPolyTime ea id fcX1)
    (hcY1 : ComputableInPolyTime ea id fcY1)
    (hcY2 : ComputableInPolyTime ea id fcY2)
    (hcM : ComputableInPolyTime ea id fcM)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id
      (fun x ↦ assembleC4Flat (fcS x) (fcL x) (fcX1 x) (fcY1 x) (fcY2 x) (fcM x) (fn x)) :=
  (papp (papp (papp (papp (papp
    (computableInPolyTime_sliceBits hcS (pconst 0) hn)
    (computableInPolyTime_sliceBits hcL (pconst 0) (pmul (pconst 3) hn)))
    (computableInPolyTime_sliceBits hcX1 (pconst 0) hn))
    (computableInPolyTime_sliceBits hcY1 (pconst 0) hn))
    (computableInPolyTime_sliceBits hcY2 (pconst 0) hn))
    (computableInPolyTime_sliceBits hcM (pconst 0) (padd hn (pconst 1)))).of_eq fun x ↦
      (assembleC4Flat_def (fcS x) (fcL x) (fcX1 x) (fcY1 x) (fcY2 x) (fcM x) (fn x)).symm

/-- Polynomial-time computability of full state packet assembly `assembleStateBits`. -/
theorem computableInPolyTime_assembleStateBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fb0 fb1 fb2 : α → Bool} {fadj fstk fc4 : α → List Bool} {fn : α → ℕ}
    (hb0 : ComputableInPolyTime ea encodeBool fb0)
    (hb1 : ComputableInPolyTime ea encodeBool fb1)
    (hb2 : ComputableInPolyTime ea encodeBool fb2)
    (hadj : ComputableInPolyTime ea id fadj)
    (hstk : ComputableInPolyTime ea id fstk)
    (hc4 : ComputableInPolyTime ea id fc4)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id
      (fun x ↦ assembleStateBits (fb0 x) (fb1 x) (fb2 x) (fadj x) (fstk x) (fc4 x) (fn x)) := by
  have hhdr : ComputableInPolyTime ea id (fun x ↦ [fb0 x, fb1 x, fb2 x]) :=
    (hb0.prodMk ((hb1.prodMk ((hb2.prodMk (pconst [])).comp
      computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons)).comp
      computableInPolyTime_list_cons
  have hadjS := computableInPolyTime_sliceBits hadj (pconst 0) (pmul hn hn)
  have hstkS := computableInPolyTime_sliceBits hstk (pconst 0) (pmul (pstkSlots hn) (pframeLen hn))
  have hc4S := computableInPolyTime_sliceBits hc4 (pconst 0) (padd (pmul (pconst 8) hn) (pconst 1))
  have hpad := prep _ false (psub (pstateTotalLen hn) (pstateUsedLen hn))
  exact (papp (papp (papp (papp hhdr hadjS) hstkS) hc4S) hpad).of_eq fun x ↦
    (assembleStateBits_def (fb0 x) (fb1 x) (fb2 x) (fadj x) (fstk x) (fc4 x) (fn x)).symm

/-- Polynomial-time computability of decoding vertex count `nOfStateBits`. -/
theorem computableInPolyTime_nOfStateBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} (hst : ComputableInPolyTime ea id fst) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ nOfStateBits (fst x)) :=
  (pdiv (psub ((hst.comp (computableInPolyTime_length (id : List Bool → List Bool))).comp
    computableInPolyTime_isqrt_unary) (pconst 6)) (pconst 4)).of_eq fun x ↦
      (nOfStateBits_def (fst x)).symm

/-- Polynomial-time computability of `stateDone`. -/
theorem computableInPolyTime_stateDone {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} (hst : ComputableInPolyTime ea id fst) :
    ComputableInPolyTime ea encodeBool (fun x ↦ stateDone (fst x)) :=
  (pgetD hst (pconst 0)).of_eq fun x ↦ (stateDone_def (fst x)).symm

/-- Polynomial-time computability of `stateAns`. -/
theorem computableInPolyTime_stateAns {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} (hst : ComputableInPolyTime ea id fst) :
    ComputableInPolyTime ea encodeBool (fun x ↦ stateAns (fst x)) :=
  (pgetD hst (pconst 1)).of_eq fun x ↦ (stateAns_def (fst x)).symm

/-- Polynomial-time computability of `stateC4Active`. -/
theorem computableInPolyTime_stateC4Active {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} (hst : ComputableInPolyTime ea id fst) :
    ComputableInPolyTime ea encodeBool (fun x ↦ stateC4Active (fst x)) :=
  (pgetD hst (pconst 2)).of_eq fun x ↦ (stateC4Active_def (fst x)).symm

/-- Polynomial-time computability of `stateAdj`. -/
theorem computableInPolyTime_stateAdj {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} {fn : α → ℕ} (hst : ComputableInPolyTime ea id fst)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ stateAdj (fst x) (fn x)) :=
  (computableInPolyTime_sliceBits hst (pconst 3) (pmul hn hn)).of_eq fun x ↦ by
    rw [stateAdj_def, adjOff_def]

/-- Polynomial-time computability of `stateStkFlat`. -/
theorem computableInPolyTime_stateStkFlat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} {fn : α → ℕ} (hst : ComputableInPolyTime ea id fst)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ stateStkFlat (fst x) (fn x)) :=
  (computableInPolyTime_sliceBits hst (pstkOff hn)
    (pmul (pstkSlots hn) (pframeLen hn))).of_eq fun x ↦ (stateStkFlat_def (fst x) (fn x)).symm

/-- Polynomial-time computability of `stateSlot`. -/
theorem computableInPolyTime_stateSlot {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} {fn fi : α → ℕ} (hst : ComputableInPolyTime ea id fst)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea id (fun x ↦ stateSlot (fst x) (fn x) (fi x)) :=
  (computableInPolyTime_sliceBits hst (pslotOff hn hi) (pframeLen hn)).of_eq fun x ↦
    (stateSlot_def (fst x) (fn x) (fi x)).symm

/-- Polynomial-time computability of `stateC4Flat`. -/
theorem computableInPolyTime_stateC4Flat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} {fn : α → ℕ} (hst : ComputableInPolyTime ea id fst)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ stateC4Flat (fst x) (fn x)) :=
  (computableInPolyTime_sliceBits hst (pc4Off hn) (padd (pmul (pconst 8) hn) (pconst 1))).of_eq
    fun x ↦ (stateC4Flat_def (fst x) (fn x)).symm

/-- Polynomial-time computability of `stateC4S`. -/
theorem computableInPolyTime_stateC4S {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} {fn : α → ℕ} (hst : ComputableInPolyTime ea id fst)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ stateC4S (fst x) (fn x)) :=
  (computableInPolyTime_sliceBits hst (pc4Off hn) hn).of_eq fun x ↦ by
    rw [stateC4S_def, c4SOff_def]

/-- Polynomial-time computability of `stateC4L`. -/
theorem computableInPolyTime_stateC4L {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} {fn : α → ℕ} (hst : ComputableInPolyTime ea id fst)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ stateC4L (fst x) (fn x)) :=
  (computableInPolyTime_sliceBits hst (padd (pc4Off hn) hn) (pmul (pconst 3) hn)).of_eq fun x ↦ by
    rw [stateC4L_def, c4LOff_def]

/-- Polynomial-time computability of `stateC4X1`. -/
theorem computableInPolyTime_stateC4X1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} {fn : α → ℕ} (hst : ComputableInPolyTime ea id fst)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ stateC4X1 (fst x) (fn x)) :=
  (computableInPolyTime_sliceBits hst (padd (pc4Off hn) (pmul (pconst 4) hn)) hn).of_eq fun x ↦ by
    rw [stateC4X1_def, c4X1Off_def]

/-- Polynomial-time computability of `stateC4Y1`. -/
theorem computableInPolyTime_stateC4Y1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} {fn : α → ℕ} (hst : ComputableInPolyTime ea id fst)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ stateC4Y1 (fst x) (fn x)) :=
  (computableInPolyTime_sliceBits hst (padd (pc4Off hn) (pmul (pconst 5) hn)) hn).of_eq fun x ↦ by
    rw [stateC4Y1_def, c4Y1Off_def]

/-- Polynomial-time computability of `stateC4Y2`. -/
theorem computableInPolyTime_stateC4Y2 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} {fn : α → ℕ} (hst : ComputableInPolyTime ea id fst)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ stateC4Y2 (fst x) (fn x)) :=
  (computableInPolyTime_sliceBits hst (padd (pc4Off hn) (pmul (pconst 6) hn)) hn).of_eq fun x ↦ by
    rw [stateC4Y2_def, c4Y2Off_def]

/-- Polynomial-time computability of `stateC4Mask`. -/
theorem computableInPolyTime_stateC4Mask {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fst : α → List Bool} {fn : α → ℕ} (hst : ComputableInPolyTime ea id fst)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ stateC4Mask (fst x) (fn x)) :=
  (computableInPolyTime_sliceBits hst (padd (pc4Off hn) (pmul (pconst 7) hn))
    (padd hn (pconst 1))).of_eq fun x ↦ by
    rw [stateC4Mask_def, c4MaskOff_def]

end StateLayoutTM2

/-! ### 3. Polynomial-Time `solverInitBits` and `solverStepBits` -/

section SolverStepTM2

/-- Polynomial-time computability of `solverInitBits`. -/
theorem computableInPolyTime_solverInitBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) solverInitBits := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hadj : ComputableInPolyTime enc id (fun p : List Bool × List Bool ↦ p.1) := pfst
  have hlBits : ComputableInPolyTime enc id (fun p : List Bool × List Bool ↦ p.2) := psnd
  have hn : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × List Bool ↦ Nat.sqrt p.1.length) :=
    (hadj.comp (computableInPolyTime_length (id : List Bool → List Bool))).comp
      computableInPolyTime_isqrt_unary
  have hraw : ComputableInPolyTime enc id
      (fun p ↦ mkFrameBits true (Nat.sqrt p.1.length) (fun _ ↦ true)
        (fun v c ↦ p.2.getD (v * 3 + c) false)) :=
    computableInPolyTime_mkFrameBits (pconst true) hn (pconst true)
      (pgetD ((pfst.comp pfst).comp hlBits) (padd (pmul (pfst.comp psnd) (pconst 3)) psnd))
  have hfr : ComputableInPolyTime enc id
      (fun p ↦ postSimplifyBits p.1 (Nat.sqrt p.1.length)
        (mkFrameBits true (Nat.sqrt p.1.length) (fun _ ↦ true)
          (fun v c ↦ p.2.getD (v * 3 + c) false))) :=
    computableInPolyTime_postSimplifyBits hadj hn hraw
  have hempStk := prep _ false (pmul (pstkSlots hn) (pframeLen hn))
  have hempC4 := prep _ false (padd (pmul (pconst 8) hn) (pconst 1))
  have hNotAct : ComputableInPolyTime enc encodeBool
      (fun p ↦ !((postSimplifyBits p.1 (Nat.sqrt p.1.length)
        (mkFrameBits true (Nat.sqrt p.1.length) (fun _ ↦ true)
          (fun v c ↦ p.2.getD (v * 3 + c) false))).getD 0 false)) :=
    (pgetD hfr (pconst 0)).not
  have hNoV : ComputableInPolyTime enc encodeBool
      (fun p ↦ !((List.range (Nat.sqrt p.1.length)).any fun v ↦
        frameS (postSimplifyBits p.1 (Nat.sqrt p.1.length)
          (mkFrameBits true (Nat.sqrt p.1.length) (fun _ ↦ true)
            (fun v c ↦ p.2.getD (v * 3 + c) false))) v)) :=
    (hn.exists_lt (computableInPolyTime_frameS (pfst.comp hfr) psnd)).not
  have hstk : ComputableInPolyTime enc id
      (fun p ↦ sliceBits (postSimplifyBits p.1 (Nat.sqrt p.1.length)
          (mkFrameBits true (Nat.sqrt p.1.length) (fun _ ↦ true)
            (fun v c ↦ p.2.getD (v * 3 + c) false))) 0 (frameLen (Nat.sqrt p.1.length)) ++
        List.replicate ((stkSlots (Nat.sqrt p.1.length) - 1) *
          frameLen (Nat.sqrt p.1.length)) false) :=
    papp (computableInPolyTime_sliceBits hfr (pconst 0) (pframeLen hn))
      (prep _ false (pmul (psub (pstkSlots hn) (pconst 1)) (pframeLen hn)))
  exact (ComputableInPolyTime.ite hNotAct
    (computableInPolyTime_assembleStateBits (pconst true) (pconst false) (pconst false)
      hadj hempStk hempC4 hn)
    (ComputableInPolyTime.ite hNoV
      (computableInPolyTime_assembleStateBits (pconst true) (pconst true) (pconst false)
        hadj hempStk hempC4 hn)
      (computableInPolyTime_assembleStateBits (pconst false) (pconst false) (pconst false)
        hadj hstk hempC4 hn))).of_eq fun p ↦ (solverInitBits_def p).symm

/-- Polynomial-time computability of a single solver transition `solverStepBits`. -/
theorem computableInPolyTime_solverStepBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      solverStepBits := by
  have hst : ComputableInPolyTime (id : List Bool → List Bool) id (fun st ↦ st) :=
    computableInPolyTime_id id
  have hdone := computableInPolyTime_stateDone hst
  have hc4Act := computableInPolyTime_stateC4Active hst
  have hn := computableInPolyTime_nOfStateBits hst
  have hadj := computableInPolyTime_stateAdj hst hn
  have hstk := computableInPolyTime_stateStkFlat hst hn
  have hc4Flat := computableInPolyTime_stateC4Flat hst hn
  have hc4S := computableInPolyTime_stateC4S hst hn
  have hc4L := computableInPolyTime_stateC4L hst hn
  have hc4X1 := computableInPolyTime_stateC4X1 hst hn
  have hc4Y1 := computableInPolyTime_stateC4Y1 hst hn
  have hc4Y2 := computableInPolyTime_stateC4Y2 hst hn
  have hc4M := computableInPolyTime_stateC4Mask hst hn
  have hK : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun st ↦ ((List.range (nOfStateBits st)).filter
          fun a ↦ (stateC4X1 st (nOfStateBits st)).getD a false).length +
        ((List.range (nOfStateBits st)).filter
          fun a ↦ (stateC4Y2 st (nOfStateBits st)).getD a false).length) :=
    padd (hn.count_lt (pgetD (pfst.comp hc4X1) psnd))
      (hn.count_lt (pgetD (pfst.comp hc4Y2) psnd))
  have hMaskBitNot : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun st ↦ !((stateC4Mask st (nOfStateBits st)).getD
        (((List.range (nOfStateBits st)).filter
          fun a ↦ (stateC4X1 st (nOfStateBits st)).getD a false).length +
        ((List.range (nOfStateBits st)).filter
          fun a ↦ (stateC4Y2 st (nOfStateBits st)).getD a false).length) false)) :=
    (pgetD hc4M hK).not
  have hTwoList : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun st ↦ decideAtMostTwoListBits 3
        (maskAdjBits (stateAdj st (nOfStateBits st)) (stateC4S st (nOfStateBits st))
          (nOfStateBits st),
         padTwoListBits (stateAdj st (nOfStateBits st)) (stateC4S st (nOfStateBits st))
           (stateC4L st (nOfStateBits st)) (stateC4X1 st (nOfStateBits st))
           (stateC4Y1 st (nOfStateBits st)) (stateC4Y2 st (nOfStateBits st))
           (stateC4Mask st (nOfStateBits st)) (nOfStateBits st))) :=
    ((computableInPolyTime_maskAdjBits hadj hc4S hn).prodMk
      (computableInPolyTime_padTwoListBits hadj hc4S hc4L hc4X1 hc4Y1 hc4Y2 hc4M hn)).comp
      (computableInPolyTime_decideAtMostTwoListBits 3)
  have hC4Branch :=
    ComputableInPolyTime.ite hMaskBitNot
      (ComputableInPolyTime.ite hTwoList
        (computableInPolyTime_assembleStateBits (pconst true) (pconst true) (pconst false)
          hadj hstk hc4Flat hn)
        (computableInPolyTime_assembleStateBits (pconst false) (pconst false) (pconst true)
          hadj hstk
          (computableInPolyTime_assembleC4Flat hc4S hc4L hc4X1 hc4Y1 hc4Y2
            (computableInPolyTime_incMaskBits hc4M) hn) hn))
      (computableInPolyTime_assembleStateBits (pconst false) (pconst false) (pconst false)
        hadj hstk hc4Flat hn)
  have hfr0 := computableInPolyTime_stateSlot hst hn (pconst 0)
  have hempStk := prep _ false (pmul (pstkSlots hn) (pframeLen hn))
  have hNotAct0 : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun st ↦ !((stateSlot st (nOfStateBits st) 0).getD 0 false)) :=
    (pgetD hfr0 (pconst 0)).not
  have hNoS0 : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun st ↦ !((List.range (nOfStateBits st)).any
        fun v ↦ frameS (stateSlot st (nOfStateBits st) 0) v)) :=
    (hn.exists_lt (computableInPolyTime_frameS (pfst.comp hfr0) psnd)).not
  have hv := computableInPolyTime_pickBranchBits hadj hfr0 hn
  have hrestTail := papp
    (computableInPolyTime_sliceBits hst (pslotOff hn (pconst 1))
      (pmul (psub (pstkSlots hn) (pconst 1)) (pframeLen hn)))
    (computableInPolyTime_emptyFrameBits hn)
  let mkPack : ℕ → List Bool → List Bool := fun d st ↦
    let n := nOfStateBits st
    let c := branchChildBits (stateAdj st n) (stateSlot st n 0) n
      (pickBranchBits (stateAdj st n) (stateSlot st n 0) n) d
    if c.getD 0 false then sliceBits c 0 (frameLen n) else []
  have hmkPack : ∀ d : ℕ, ComputableInPolyTime (id : List Bool → List Bool) id (mkPack d) := by
    intro d
    have hc := computableInPolyTime_branchChildBits hadj hfr0 hn hv (pconst d)
    exact ComputableInPolyTime.ite (pgetD hc (pconst 0))
      (computableInPolyTime_sliceBits hc (pconst 0) (pframeLen hn)) (pconst [])
  have hnewStk := computableInPolyTime_sliceBits
    (papp (papp (papp (hmkPack 0) (hmkPack 1)) (hmkPack 2)) hrestTail)
    (pconst 0) (pmul (pstkSlots hn) (pframeLen hn))
  have hx1 := computableInPolyTime_greedyExtendBits hadj hfr0 hn
  have hy1 := computableInPolyTime_case4Y1Bits hadj hfr0 hx1 hn
  have hy2 := computableInPolyTime_case4Y2Bits hfr0 hy1 hn
  have hnewC4 := computableInPolyTime_assembleC4Flat
    (computableInPolyTime_sliceBits hfr0 (pconst 1) hn)
    (computableInPolyTime_sliceBits hfr0 (padd (pconst 1) hn) (pmul (pconst 3) hn))
    hx1 hy1 hy2 (prep _ false (padd hn (pconst 1))) hn
  have hStkBranch :=
    ComputableInPolyTime.ite hNotAct0
      (computableInPolyTime_assembleStateBits (pconst true) (pconst false) (pconst false)
        hadj hempStk hc4Flat hn)
      (ComputableInPolyTime.ite hNoS0
        (computableInPolyTime_assembleStateBits (pconst true) (pconst true) (pconst false)
          hadj hempStk hc4Flat hn)
        (ComputableInPolyTime.ite (plt hv hn)
          (computableInPolyTime_assembleStateBits (pconst false) (pconst false) (pconst false)
            hadj hnewStk hc4Flat hn)
          (computableInPolyTime_assembleStateBits (pconst false) (pconst false) (pconst true)
            hadj hrestTail hnewC4 hn)))
  exact (ComputableInPolyTime.ite hdone hst
    (ComputableInPolyTime.ite hc4Act hC4Branch hStkBranch)).of_eq fun st ↦ by
    rw [solverStepBits_def]; dsimp only [mkPack]; simp only [decide_eq_true_eq]

end SolverStepTM2

/-! ### 4. Input Validators and Corollary 2 Reduction -/

section ValidatorsTM2

/-- Polynomial-time computability of vertex degree `degBits`. -/
theorem computableInPolyTime_degBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj : α → List Bool} {fn fv : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ degBits (fadj x) (fn x) (fv x)) :=
  (hn.count_lt
    (pgetD (pfst.comp hadj) (padd (pmul (pfst.comp hv) (pfst.comp hn)) psnd))).of_eq fun x ↦
    (degBits_def (fadj x) (fn x) (fv x)).symm

/-- Polynomial-time computability of maximum-degree vertex selection `maxDegVertexBits`. -/
theorem computableInPolyTime_maxDegVertexBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj : α → List Bool} {fn : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ maxDegVertexBits (fadj x) (fn x)) :=
  (computableInPolyTime_firstIdx hn
    ((pfst.comp hn).forall_lt
      (ple (computableInPolyTime_degBits ((pfst.comp pfst).comp hadj) ((pfst.comp pfst).comp hn)
        psnd)
        (computableInPolyTime_degBits ((pfst.comp pfst).comp hadj) ((pfst.comp pfst).comp hn)
          (pfst.comp psnd))))).of_eq fun x ↦ (maxDegVertexBits_def (fadj x) (fn x)).symm

/-- Polynomial-time computability of `fixVertexListBits`. -/
theorem computableInPolyTime_fixVertexListBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj : α → List Bool} {fn fv0 : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv0 : ComputableInPolyTime ea unaryUnit fv0) :
    ComputableInPolyTime ea id (fun x ↦ fixVertexListBits (fadj x) (fn x) (fv0 x)) :=
  ((pmul (pconst 3) hn).build_bool_list
    (ComputableInPolyTime.ite (peq (pdiv psnd (pconst 3)) (pfst.comp hv0))
      (peq (pmod psnd (pconst 3)) (pconst 0))
      (ComputableInPolyTime.ite
        (pgetD (pfst.comp hadj) (padd (pmul (pfst.comp hv0) (pfst.comp hn)) (pdiv psnd (pconst 3))))
        ((peq (pmod psnd (pconst 3)) (pconst 1)).or (peq (pmod psnd (pconst 3)) (pconst 2)))
        (pconst true)))).of_eq fun x ↦ by
    rw [fixVertexListBits_def]
    congr 1; funext idx
    simp only [Function.comp_apply, decide_eq_true_eq]
    by_cases h0 : idx / 3 = fv0 x <;> simp [h0]

/-- Polynomial-time computability of the Corollary 2 pair reduction `fixVertexMaxDegBits`. -/
theorem computableInPolyTime_fixVertexMaxDegBits :
    ComputableInPolyTime (id : List Bool → List Bool)
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      fixVertexMaxDegBits := by
  have hadj : ComputableInPolyTime (id : List Bool → List Bool) id (fun a ↦ a) :=
    computableInPolyTime_id id
  have hn : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun a ↦ Nat.sqrt a.length) :=
    (computableInPolyTime_length id).comp computableInPolyTime_isqrt_unary
  exact (hadj.prodMk (computableInPolyTime_fixVertexListBits hadj hn
    (computableInPolyTime_maxDegVertexBits hadj hn))).of_eq fun adj ↦
    (fixVertexMaxDegBits_def adj).symm

/-- Polynomial-time computability of `checkMinDegGe6Bits`. -/
theorem computableInPolyTime_checkMinDegGe6Bits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool checkMinDegGe6Bits := by
  have hadj : ComputableInPolyTime (id : List Bool → List Bool) id (fun a ↦ a) :=
    computableInPolyTime_id id
  have hn : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun a ↦ Nat.sqrt a.length) :=
    (computableInPolyTime_length id).comp computableInPolyTime_isqrt_unary
  exact ((peq (computableInPolyTime_length id) (pmul hn hn)).and
    (hn.forall_lt (ple (pconst 6)
      (computableInPolyTime_degBits (pfst.comp hadj) (pfst.comp hn) psnd)))).of_eq fun adj ↦
    (checkMinDegGe6Bits_def adj).symm

/-- Polynomial-time computability of `checkLowDegList2Bits`. -/
theorem computableInPolyTime_checkLowDegList2Bits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ checkLowDegList2Bits p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hadj : ComputableInPolyTime enc id (fun p : List Bool × List Bool ↦ p.1) := pfst
  have hlBits : ComputableInPolyTime enc id (fun p : List Bool × List Bool ↦ p.2) := psnd
  have hn : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × List Bool ↦ Nat.sqrt p.1.length) :=
    (hadj.comp (computableInPolyTime_length id)).comp computableInPolyTime_isqrt_unary
  have hlenOk := (peq (hadj.comp (computableInPolyTime_length id)) (pmul hn hn)).and
    (peq (hlBits.comp (computableInPolyTime_length id)) (pmul (pconst 3) hn))
  let encV := encodeProdList enc unaryUnit
  have hdeg : ComputableInPolyTime encV unaryUnit
      (fun q : (List Bool × List Bool) × ℕ ↦ degBits q.1.1 (Nat.sqrt q.1.1.length) q.2) :=
    computableInPolyTime_degBits (pfst.comp hadj) (pfst.comp hn) psnd
  have hlv : ComputableInPolyTime encV unaryUnit
      (fun q : (List Bool × List Bool) × ℕ ↦
        ((List.range 3).filter fun c ↦ q.1.2.getD (q.2 * 3 + c) false).length) :=
    (pconst 3).count_lt
      (pgetD ((pfst.comp pfst).comp hlBits) (padd (pmul (pfst.comp psnd) (pconst 3)) psnd))
  have hlw : ComputableInPolyTime (encodeProdList encV unaryUnit) unaryUnit
      (fun r : ((List Bool × List Bool) × ℕ) × ℕ ↦
        ((List.range 3).filter fun c ↦ r.1.1.2.getD (r.2 * 3 + c) false).length) :=
    (pconst 3).count_lt
      (pgetD (((pfst.comp pfst).comp pfst).comp hlBits)
        (padd (pmul (pfst.comp psnd) (pconst 3)) psnd))
  have hNbr2 : ComputableInPolyTime encV unaryUnit
      (fun q : (List Bool × List Bool) × ℕ ↦
        ((List.range (Nat.sqrt q.1.1.length)).filter fun w ↦
          q.1.1.getD (q.2 * Nat.sqrt q.1.1.length + w) false &&
            decide (((List.range 3).filter fun c ↦
              q.1.2.getD (w * 3 + c) false).length = 2)).length) :=
    (pfst.comp hn).count_lt
      ((pgetD ((pfst.comp pfst).comp hadj)
        (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hn)) psnd)).and
        (peq hlw (pconst 2)))
  exact (hlenOk.and (hn.forall_lt
    (((ple hdeg (pconst 5)).and (peq hlv (pconst 3))).not.or
      (ple (pconst 3) hNbr2)))).of_eq fun p ↦ (checkLowDegList2Bits_def p.1 p.2).symm

end ValidatorsTM2

end Papers.arxiv_2104_06547
