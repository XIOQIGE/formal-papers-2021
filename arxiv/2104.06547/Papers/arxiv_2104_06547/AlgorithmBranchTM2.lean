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

public import Papers.arxiv_2104_06547.SolverBitsStep
public import Papers.arxiv_2104_06547.AlgorithmSimplifierTM2

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Complexity of Bit-Level Branching, Case 4, and Mask Operations

This module establishes deterministic polynomial-time computability (`ComputableInPolyTime`) over
finite stack alphabets (`Turing.FinTM2`) for all bit-level branching selectors, child-frame
builders, Case 4 twin-seed / greedy partitioning loops, and binary-mask leaf decoding operations
defined in `SolverBitsStep`:

- **Branch dispatch and children**: `computableInPolyTime_isTwinBridgeBits`,
  `computableInPolyTime_findCase1Bits`, `computableInPolyTime_findCase2Bits`,
  `computableInPolyTime_findCase3Bits`, `computableInPolyTime_pickBranchBits`,
  `computableInPolyTime_rawChildBits`, `computableInPolyTime_branchChildBits`.
- **Case 4 greedy partitioning**: `length_twinSeedStepBits`, `length_twinSeedBits`,
  `computableInPolyTime_twinSeedStepBits`, `computableInPolyTime_twinSeedBits`,
  `computableInPolyTime_isSize3NbrOfSetBits`, `computableInPolyTime_greedyAddOkBits`,
  `length_greedyStepBits`, `length_greedyExtendBits`, `computableInPolyTime_greedyStepBits`,
  `computableInPolyTime_greedyExtendBits`, `computableInPolyTime_case4Y1Bits`,
  `computableInPolyTime_case4Y2Bits`.
- **Leaf mask decoding and increment**: `computableInPolyTime_rankInSetBits`,
  `computableInPolyTime_pickTwoColorBits`, `computableInPolyTime_incMaskBits`,
  `computableInPolyTime_padTwoListBits`, `computableInPolyTime_maskAdjBits`.

## Source correspondence

Supports the `Turing.FinTM2` bit-array implementation of Cases 1–4 in
`main.tex` (`arXiv:2104.06547v1`), Section 2 (`main.tex:200--534`).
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

private lemma pne {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≠ g x)) :=
  (peq hf hg).not.of_eq fun x ↦ by simp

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

end LocalCombinators

/-! ### 2. Branch Dispatch and Child Frame Builders -/

section BranchTM2

/-- Polynomial-time computability of the twin-bridge predicate `isTwinBridgeBits`. -/
theorem computableInPolyTime_isTwinBridgeBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn fv : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ isTwinBridgeBits (fadj x) (ffr x) (fn x) (fv x)) := by
  have hHead : ComputableInPolyTime ea encodeBool
      (fun x ↦ frameS (ffr x) (fv x) && decide (frameLCard (ffr x) (fn x) (fv x) = 3) &&
        decide (frameNbrs3Count (fadj x) (ffr x) (fn x) (fv x) = 4) &&
        decide (frameNbrsLe2Count (fadj x) (ffr x) (fn x) (fv x) = 2)) :=
    (((computableInPolyTime_frameS hfr hv).and
      (peq (computableInPolyTime_frameLCard hfr hn hv) (pconst 3))).and
      (peq (computableInPolyTime_frameNbrs3Count hadj hfr hn hv) (pconst 4))).and
      (peq (computableInPolyTime_frameNbrsLe2Count hadj hfr hn hv) (pconst 2))
  let fu1 : α → ℕ := fun x ↦
    firstIdx (fn x) fun w ↦ frameNbr (fadj x) (ffr x) (fn x) (fv x) w &&
      decide (frameLCard (ffr x) (fn x) w ≤ 2)
  have hu1 : ComputableInPolyTime ea unaryUnit fu1 :=
    computableInPolyTime_firstIdx hn
      ((computableInPolyTime_frameNbr (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
        (pfst.comp hv) psnd).and
        (ple (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd) (pconst 2)))
  let fu2 : α → ℕ := fun x ↦
    firstIdx (fn x) fun w ↦ decide (fu1 x < w) && frameNbr (fadj x) (ffr x) (fn x) (fv x) w &&
      decide (frameLCard (ffr x) (fn x) w ≤ 2)
  have hu2 : ComputableInPolyTime ea unaryUnit fu2 :=
    computableInPolyTime_firstIdx hn
      (((plt (pfst.comp hu1) psnd).and
        (computableInPolyTime_frameNbr (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
          (pfst.comp hv) psnd)).and
        (ple (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd) (pconst 2)))
  let fpCount : α → ℕ := fun x ↦
    ((List.range (fn x)).filter fun w ↦
      frameNbr (fadj x) (ffr x) (fn x) (fu1 x) w && decide (w ≠ fv x)).length
  have hpCount : ComputableInPolyTime ea unaryUnit fpCount :=
    hn.count_lt
      ((computableInPolyTime_frameNbr (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
        (pfst.comp hu1) psnd).and (pne psnd (pfst.comp hv)))
  let fp : α → ℕ := fun x ↦
    firstIdx (fn x) fun w ↦ frameNbr (fadj x) (ffr x) (fn x) (fu1 x) w && decide (w ≠ fv x)
  have hp : ComputableInPolyTime ea unaryUnit fp :=
    computableInPolyTime_firstIdx hn
      ((computableInPolyTime_frameNbr (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
        (pfst.comp hu1) psnd).and (pne psnd (pfst.comp hv)))
  have hL12 : ComputableInPolyTime ea encodeBool
      (fun x ↦ (List.range 3).all fun c ↦
        frameL (ffr x) (fn x) (fu1 x) c == frameL (ffr x) (fn x) (fu2 x) c) :=
    (pconst 3).forall_lt
      ((computableInPolyTime_frameL (pfst.comp hfr) (pfst.comp hn) (pfst.comp hu1) psnd).beq_bool
        (computableInPolyTime_frameL (pfst.comp hfr) (pfst.comp hn) (pfst.comp hu2) psnd))
  have hNu1 : ComputableInPolyTime ea encodeBool
      (fun x ↦ (List.range (fn x)).all fun w ↦
        frameNbr (fadj x) (ffr x) (fn x) (fu1 x) w ==
          (decide (w = fv x) || decide (w = fp x))) :=
    hn.forall_lt
      ((computableInPolyTime_frameNbr (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
        (pfst.comp hu1) psnd).beq_bool
        ((peq psnd (pfst.comp hv)).or (peq psnd (pfst.comp hp))))
  have hNu2 : ComputableInPolyTime ea encodeBool
      (fun x ↦ (List.range (fn x)).all fun w ↦
        frameNbr (fadj x) (ffr x) (fn x) (fu2 x) w ==
          (decide (w = fv x) || decide (w = fp x))) :=
    hn.forall_lt
      ((computableInPolyTime_frameNbr (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
        (pfst.comp hu2) psnd).beq_bool
        ((peq psnd (pfst.comp hv)).or (peq psnd (pfst.comp hp))))
  have hPart1 :=
    (((((((hHead.and (plt hu1 hu2)).and (plt hu2 hn)).and (peq hpCount (pconst 1))).and
      (plt hp hn)).and hL12).and
      (peq (computableInPolyTime_frameLCard hfr hn hu1) (pconst 2))).and
      (computableInPolyTime_frameS hfr hp))
  have hPart2 :=
    ((((((hPart1.and (pne hp hv)).and
      (peq (computableInPolyTime_frameLCard hfr hn hp) (pconst 3))).and
      (pgetD hadj (padd (pmul hv hn) hp)).not).and hNu1).and hNu2).and
      (ple (computableInPolyTime_frameDeg hadj hfr hn hp) (pconst 6))).and
      (ple (computableInPolyTime_frameNbrsLe2Count hadj hfr hn hp) (pconst 3))
  exact hPart2.of_eq fun x ↦ (isTwinBridgeBits_def (fadj x) (ffr x) (fn x) (fv x)).symm

/-- Polynomial-time computability of Case 1 vertex selection `findCase1Bits`. -/
theorem computableInPolyTime_findCase1Bits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ findCase1Bits (fadj x) (ffr x) (fn x)) :=
  (computableInPolyTime_firstIdx hn
    (((computableInPolyTime_frameS (pfst.comp hfr) psnd).and
      (peq (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd) (pconst 3))).and
      (ple (pconst 6)
        (computableInPolyTime_frameNbrs3Count (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
          psnd)))).of_eq fun x ↦ (findCase1Bits_def (fadj x) (ffr x) (fn x)).symm

/-- Polynomial-time computability of Case 2 vertex selection `findCase2Bits`. -/
theorem computableInPolyTime_findCase2Bits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ findCase2Bits (fadj x) (ffr x) (fn x)) :=
  (computableInPolyTime_firstIdx hn
    (((computableInPolyTime_frameS (pfst.comp hfr) psnd).and
      (peq (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd) (pconst 3))).and
      (peq (computableInPolyTime_frameNbrs3Count (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
        psnd) (pconst 5)))).of_eq fun x ↦ (findCase2Bits_def (fadj x) (ffr x) (fn x)).symm

/-- Polynomial-time computability of Case 3 vertex selection `findCase3Bits`. -/
theorem computableInPolyTime_findCase3Bits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ findCase3Bits (fadj x) (ffr x) (fn x)) :=
  (computableInPolyTime_firstIdx hn
    ((((computableInPolyTime_frameS (pfst.comp hfr) psnd).and
      (peq (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd) (pconst 3))).and
      (peq (computableInPolyTime_frameNbrs3Count (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
        psnd) (pconst 4))).and
      (computableInPolyTime_isTwinBridgeBits (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
        psnd).not)).of_eq fun x ↦ (findCase3Bits_def (fadj x) (ffr x) (fn x)).symm

/-- Polynomial-time computability of the overall branch selector `pickBranchBits`. -/
theorem computableInPolyTime_pickBranchBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ pickBranchBits (fadj x) (ffr x) (fn x)) := by
  have hv1 := computableInPolyTime_findCase1Bits hadj hfr hn
  have hv2 := computableInPolyTime_findCase2Bits hadj hfr hn
  have hv3 := computableInPolyTime_findCase3Bits hadj hfr hn
  exact (ComputableInPolyTime.ite (plt hv1 hn) hv1
    (ComputableInPolyTime.ite (plt hv2 hn) hv2 hv3)).of_eq fun x ↦ by
      rw [pickBranchBits_def]; simp only [decide_eq_true_eq]

/-- Polynomial-time computability of unsimplified child frame construction `rawChildBits`. -/
theorem computableInPolyTime_rawChildBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn fv fd : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv : ComputableInPolyTime ea unaryUnit fv)
    (hd : ComputableInPolyTime ea unaryUnit fd) :
    ComputableInPolyTime ea id (fun x ↦ rawChildBits (fadj x) (ffr x) (fn x) (fv x) (fd x)) := by
  have hsF : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ frameS (ffr q.1) q.2 && decide (q.2 ≠ fv q.1)) :=
    (computableInPolyTime_frameS (pfst.comp hfr) psnd).and (pne psnd (pfst.comp hv))
  have hlF : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool (fun r : (α × ℕ) × ℕ ↦
        frameL (ffr r.1.1) (fn r.1.1) r.1.2 r.2 &&
          !((fadj r.1.1).getD (fv r.1.1 * fn r.1.1 + r.1.2) false && decide (r.2 = fd r.1.1))) :=
    (computableInPolyTime_frameL ((pfst.comp pfst).comp hfr) ((pfst.comp pfst).comp hn)
      (pfst.comp psnd) psnd).and
      (((pgetD ((pfst.comp pfst).comp hadj)
        (padd (pmul ((pfst.comp pfst).comp hv) ((pfst.comp pfst).comp hn)) (pfst.comp psnd))).and
        (peq psnd ((pfst.comp pfst).comp hd))).not)
  exact (computableInPolyTime_mkFrameBits (pconst true) hn hsF hlF).of_eq fun x ↦
    (rawChildBits_def (fadj x) (ffr x) (fn x) (fv x) (fd x)).symm

/-- Polynomial-time computability of post-simplified branch child frames `branchChildBits`. -/
theorem computableInPolyTime_branchChildBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn fv fd : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv : ComputableInPolyTime ea unaryUnit fv)
    (hd : ComputableInPolyTime ea unaryUnit fd) :
    ComputableInPolyTime ea id
      (fun x ↦ branchChildBits (fadj x) (ffr x) (fn x) (fv x) (fd x)) :=
  (computableInPolyTime_postSimplifyBits hadj hn
    (computableInPolyTime_rawChildBits hadj hfr hn hv hd)).of_eq fun x ↦
      (branchChildBits_def (fadj x) (ffr x) (fn x) (fv x) (fd x)).symm

end BranchTM2

/-! ### 3. Case 4 Partitioning and Binary-Mask Leaf Operations -/

section Case4TM2

/-- Length invariance of `twinSeedStepBits`. -/
@[simp] theorem length_twinSeedStepBits (q : ((List Bool × List Bool) × ℕ) × ℕ)
    (xBits : List Bool) : (twinSeedStepBits q xBits).length = xBits.length := by
  rw [twinSeedStepBits_def]
  dsimp only
  split_ifs <;> simp

/-- Exact output length `n` of `twinSeedBits`. -/
@[simp] theorem length_twinSeedBits (adj fr : List Bool) (n : ℕ) :
    (twinSeedBits adj fr n).length = n := by
  rw [twinSeedBits_def]
  have hlen : ∀ k, (iterUnary (fun p ↦ twinSeedStepBits p.1 p.2)
      (fun p ↦ List.replicate p.2 false) ((adj, fr), n) k).length = n := fun k ↦ by
    induction k with
    | zero => rw [iterUnary_zero]; simp
    | succ k ih => rw [iterUnary_succ, length_twinSeedStepBits, ih]
  exact hlen n

/-- Polynomial-time computability of one twin-seed iteration step `twinSeedStepBits`. -/
theorem computableInPolyTime_twinSeedStepBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr fxBits : α → List Bool} {fn fv : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv : ComputableInPolyTime ea unaryUnit fv)
    (hx : ComputableInPolyTime ea id fxBits) :
    ComputableInPolyTime ea id
      (fun x ↦ twinSeedStepBits (((fadj x, ffr x), fn x), fv x) (fxBits x)) := by
  have hcand : ComputableInPolyTime ea encodeBool
      (fun x ↦ frameS (ffr x) (fv x) && isTwinBridgeBits (fadj x) (ffr x) (fn x) (fv x)) :=
    (computableInPolyTime_frameS hfr hv).and
      (computableInPolyTime_isTwinBridgeBits hadj hfr hn hv)
  have hhasNbr : ComputableInPolyTime ea encodeBool
      (fun x ↦ (List.range (fn x)).any fun a ↦
        (fxBits x).getD a false && (fadj x).getD (a * fn x + fv x) false) :=
    hn.exists_lt
      ((pgetD (pfst.comp hx) psnd).and
        (pgetD (pfst.comp hadj) (padd (pmul psnd (pfst.comp hn)) (pfst.comp hv))))
  let fu1 : α → ℕ := fun x ↦
    firstIdx (fn x) fun w ↦
      frameNbr (fadj x) (ffr x) (fn x) (fv x) w && decide (frameLCard (ffr x) (fn x) w ≤ 2)
  have hu1 : ComputableInPolyTime ea unaryUnit fu1 :=
    computableInPolyTime_firstIdx hn
      ((computableInPolyTime_frameNbr (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
        (pfst.comp hv) psnd).and
        (ple (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd) (pconst 2)))
  have hset : ComputableInPolyTime ea id (fun x ↦ (fxBits x).set (fu1 x) true) :=
    ((hx.prodMk hu1).prodMk (pconst true)).comp computableInPolyTime_list_set
  exact (ComputableInPolyTime.ite (hcand.and hhasNbr.not)
    (ComputableInPolyTime.ite (plt hu1 hn) hset hx) hx).of_eq fun x ↦ by
      rw [twinSeedStepBits_def]; dsimp only [fu1]
      simp only [Bool.and_assoc, decide_eq_true_eq]

/-- Polynomial-time computability of `twinSeedBits`. -/
theorem computableInPolyTime_twinSeedBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ twinSeedBits (fadj x) (ffr x) (fn x)) := by
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦
    twinSeedStepBits (((fadj p.1.1, ffr p.1.1), fn p.1.1), p.1.2) p.2
  let init : α → List Bool := fun x ↦ List.replicate (fn x) false
  have hinv : ∀ x k, iterUnary step init x k =
      iterUnary (fun p ↦ twinSeedStepBits p.1 p.2)
        (fun p ↦ List.replicate p.2 false) ((fadj x, ffr x), fn x) k := fun x k ↦ by
    induction k with
    | zero => rw [iterUnary_zero, iterUnary_zero]
    | succ k ih => rw [iterUnary_succ, iterUnary_succ, ih]
  have hinit : ComputableInPolyTime ea id init :=
    (hn.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    computableInPolyTime_twinSeedStepBits ((pfst.comp pfst).comp hadj)
      ((pfst.comp pfst).comp hfr) ((pfst.comp pfst).comp hn) (pfst.comp psnd) psnd
  rcases hn.exists_output_length_poly with ⟨Pn, hPn⟩
  have hS : ∀ x j, j ≤ fn x → (iterUnary step init x j).length ≤ Pn.eval (ea x).length := by
    intro x j _
    have hlen : ∀ k, (iterUnary step init x k).length = fn x := fun k ↦ by
      induction k with
      | zero => rw [iterUnary_zero]; simp [init]
      | succ k ih => rw [iterUnary_succ, show (step ((x, k), iterUnary step init x k)).length =
          (iterUnary step init x k).length from length_twinSeedStepBits _ _, ih]
    rw [hlen j]
    simpa [length_unaryUnit] using hPn x
  exact (hn.iterate_unary hinit hstep Pn hS).of_eq fun x ↦ by
    rw [twinSeedBits_def, hinv x (fn x)]

/-- Polynomial-time computability of `isSize3NbrOfSetBits`. -/
theorem computableInPolyTime_isSize3NbrOfSetBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr fxBits : α → List Bool} {fn fv : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hx : ComputableInPolyTime ea id fxBits)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ isSize3NbrOfSetBits (fadj x) (ffr x) (fxBits x) (fn x) (fv x)) :=
  (((computableInPolyTime_frameS hfr hv).and
    (peq (computableInPolyTime_frameLCard hfr hn hv) (pconst 3))).and
    (hn.exists_lt ((pgetD (pfst.comp hx) psnd).and
      (pgetD (pfst.comp hadj) (padd (pmul psnd (pfst.comp hn)) (pfst.comp hv)))))).of_eq fun x ↦
    (isSize3NbrOfSetBits_def (fadj x) (ffr x) (fxBits x) (fn x) (fv x)).symm

/-- Polynomial-time computability of `greedyAddOkBits`. -/
theorem computableInPolyTime_greedyAddOkBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr fxBits : α → List Bool} {fn fa : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hx : ComputableInPolyTime ea id fxBits)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (ha : ComputableInPolyTime ea unaryUnit fa) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ greedyAddOkBits (fadj x) (ffr x) (fxBits x) (fn x) (fa x)) :=
  ((((computableInPolyTime_frameS hfr ha).and
    (peq (computableInPolyTime_frameLCard hfr hn ha) (pconst 2))).and
    (pgetD hx ha).not).and
    (ple (pconst 2) (hn.count_lt
      ((((computableInPolyTime_frameS (pfst.comp hfr) psnd).and
        (peq (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd)
          (pconst 3))).and
        (pgetD (pfst.comp hadj) (padd (pmul (pfst.comp ha) (pfst.comp hn)) psnd))).and
        (computableInPolyTime_isSize3NbrOfSetBits (pfst.comp hadj) (pfst.comp hfr)
          (pfst.comp hx) (pfst.comp hn) psnd).not)))).of_eq fun x ↦
    (greedyAddOkBits_def (fadj x) (ffr x) (fxBits x) (fn x) (fa x)).symm

/-- Length invariance of `greedyStepBits`. -/
@[simp] theorem length_greedyStepBits (q : ((List Bool × List Bool) × ℕ) × ℕ)
    (xBits : List Bool) : (greedyStepBits q xBits).length = xBits.length := by
  rw [greedyStepBits_def]
  dsimp only
  split_ifs <;> simp

/-- Exact output length `n` of `greedyExtendBits`. -/
@[simp] theorem length_greedyExtendBits (adj fr : List Bool) (n : ℕ) :
    (greedyExtendBits adj fr n).length = n := by
  rw [greedyExtendBits_def]
  have hlen : ∀ k, (iterUnary (fun p ↦ greedyStepBits p.1 p.2)
      (fun p ↦ twinSeedBits p.1.1 p.1.2 p.2) ((adj, fr), n) k).length = n := fun k ↦ by
    induction k with
    | zero => rw [iterUnary_zero]; simp
    | succ k ih => rw [iterUnary_succ, length_greedyStepBits, ih]
  exact hlen n

/-- Polynomial-time computability of one greedy Case 4 step `greedyStepBits`. -/
theorem computableInPolyTime_greedyStepBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr fxBits : α → List Bool} {fn fa : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (faP : ComputableInPolyTime ea unaryUnit fa)
    (hx : ComputableInPolyTime ea id fxBits) :
    ComputableInPolyTime ea id
      (fun x ↦ greedyStepBits (((fadj x, ffr x), fn x), fa x) (fxBits x)) :=
  (ComputableInPolyTime.ite (computableInPolyTime_greedyAddOkBits hadj hfr hx hn faP)
    (((hx.prodMk faP).prodMk (pconst true)).comp computableInPolyTime_list_set) hx).of_eq
    fun x ↦ (greedyStepBits_def (((fadj x, ffr x), fn x), fa x) (fxBits x)).symm

/-- Polynomial-time computability of the Case 4 greedy partition `greedyExtendBits`. -/
theorem computableInPolyTime_greedyExtendBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ greedyExtendBits (fadj x) (ffr x) (fn x)) := by
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦
    greedyStepBits (((fadj p.1.1, ffr p.1.1), fn p.1.1), p.1.2) p.2
  let init : α → List Bool := fun x ↦ twinSeedBits (fadj x) (ffr x) (fn x)
  have hinv : ∀ x k, iterUnary step init x k =
      iterUnary (fun p ↦ greedyStepBits p.1 p.2)
        (fun p ↦ twinSeedBits p.1.1 p.1.2 p.2) ((fadj x, ffr x), fn x) k := fun x k ↦ by
    induction k with
    | zero => rw [iterUnary_zero, iterUnary_zero]
    | succ k ih => rw [iterUnary_succ, iterUnary_succ, ih]
  have hinit : ComputableInPolyTime ea id init := computableInPolyTime_twinSeedBits hadj hfr hn
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    computableInPolyTime_greedyStepBits ((pfst.comp pfst).comp hadj)
      ((pfst.comp pfst).comp hfr) ((pfst.comp pfst).comp hn) (pfst.comp psnd) psnd
  rcases hn.exists_output_length_poly with ⟨Pn, hPn⟩
  have hS : ∀ x j, j ≤ fn x → (iterUnary step init x j).length ≤ Pn.eval (ea x).length := by
    intro x j _
    have hlen : ∀ k, (iterUnary step init x k).length = fn x := fun k ↦ by
      induction k with
      | zero => rw [iterUnary_zero]; exact length_twinSeedBits _ _ _
      | succ k ih => rw [iterUnary_succ, show (step ((x, k), iterUnary step init x k)).length =
          (iterUnary step init x k).length from length_greedyStepBits _ _, ih]
    rw [hlen j]
    simpa [length_unaryUnit] using hPn x
  exact (hn.iterate_unary hinit hstep Pn hS).of_eq fun x ↦ by
    rw [greedyExtendBits_def, hinv x (fn x)]

/-- Polynomial-time computability of `case4Y1Bits`. -/
theorem computableInPolyTime_case4Y1Bits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr fx1 : α → List Bool} {fn : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hx1 : ComputableInPolyTime ea id fx1)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ case4Y1Bits (fadj x) (ffr x) (fx1 x) (fn x)) :=
  (hn.build_bool_list
    (((computableInPolyTime_frameS (pfst.comp hfr) psnd).and
      (peq (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd) (pconst 3))).and
      ((pfst.comp hn).exists_lt
        ((pgetD ((pfst.comp pfst).comp hx1) psnd).and
          (pgetD ((pfst.comp pfst).comp hadj)
            (padd (pmul psnd ((pfst.comp pfst).comp hn)) (pfst.comp psnd))))))).of_eq fun x ↦
    (case4Y1Bits_def (fadj x) (ffr x) (fx1 x) (fn x)).symm

/-- Polynomial-time computability of `case4Y2Bits`. -/
theorem computableInPolyTime_case4Y2Bits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {ffr fy1 : α → List Bool} {fn : α → ℕ}
    (hfr : ComputableInPolyTime ea id ffr)
    (hy1 : ComputableInPolyTime ea id fy1)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ case4Y2Bits (ffr x) (fy1 x) (fn x)) :=
  (hn.build_bool_list
    (((computableInPolyTime_frameS (pfst.comp hfr) psnd).and
      (peq (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd) (pconst 3))).and
      (pgetD (pfst.comp hy1) psnd).not)).of_eq fun x ↦
    (case4Y2Bits_def (ffr x) (fy1 x) (fn x)).symm

/-- Polynomial-time computability of `rankInSetBits`. -/
theorem computableInPolyTime_rankInSetBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fset : α → List Bool} {fv : α → ℕ}
    (hset : ComputableInPolyTime ea id fset)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ rankInSetBits (fset x) (fv x)) :=
  (hv.count_lt (pgetD (pfst.comp hset) psnd)).of_eq fun x ↦
    (rankInSetBits_def (fset x) (fv x)).symm

/-- Polynomial-time computability of `pickTwoColorBits`. -/
theorem computableInPolyTime_pickTwoColorBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fl : α → List Bool} {fv : α → ℕ} {fb : α → Bool}
    (hl : ComputableInPolyTime ea id fl)
    (hv : ComputableInPolyTime ea unaryUnit fv)
    (hb : ComputableInPolyTime ea encodeBool fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ pickTwoColorBits (fl x) (fv x) (fb x)) :=
  (ComputableInPolyTime.ite hb
    (ComputableInPolyTime.ite (pgetD hl (padd (pmul hv (pconst 3)) (pconst 2)))
      (pconst 2) (pconst 1))
    (ComputableInPolyTime.ite (pgetD hl (pmul hv (pconst 3)))
      (pconst 0) (pconst 1))).of_eq fun x ↦
    (pickTwoColorBits_def (fl x) (fv x) (fb x)).symm

/-- Polynomial-time computability of fixed-width binary increment `incMaskBits`. -/
theorem computableInPolyTime_incMaskBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fm : α → List Bool} (hm : ComputableInPolyTime ea id fm) :
    ComputableInPolyTime ea id (fun x ↦ incMaskBits (fm x)) := by
  have hlen : ComputableInPolyTime ea unaryUnit (fun x ↦ (fm x).length) :=
    hm.comp (computableInPolyTime_length (id : List Bool → List Bool))
  let fz : α → ℕ := fun x ↦ firstIdx (fm x).length fun j ↦ !((fm x).getD j false)
  have hz : ComputableInPolyTime ea unaryUnit fz :=
    computableInPolyTime_firstIdx hlen (pgetD (pfst.comp hm) psnd).not
  exact (hlen.build_bool_list
    (ComputableInPolyTime.ite (plt psnd (pfst.comp hz)) (pconst false)
      (ComputableInPolyTime.ite (peq psnd (pfst.comp hz)) (pconst true)
        (pgetD (pfst.comp hm) psnd)))).of_eq fun x ↦ by
    rw [incMaskBits_def]; dsimp only [fz]
    simp only [Function.comp_apply, decide_eq_true_eq]

/-- Polynomial-time computability of the Case 4 padded 2-list encoding `padTwoListBits`. -/
theorem computableInPolyTime_padTwoListBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj fs fl fx1 fy1 fy2 fm : α → List Bool} {fn : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hs : ComputableInPolyTime ea id fs)
    (hl : ComputableInPolyTime ea id fl)
    (hx1 : ComputableInPolyTime ea id fx1)
    (hy1 : ComputableInPolyTime ea id fy1)
    (hy2 : ComputableInPolyTime ea id fy2)
    (hm : ComputableInPolyTime ea id fm)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦
      padTwoListBits (fadj x) (fs x) (fl x) (fx1 x) (fy1 x) (fy2 x) (fm x) (fn x)) := by
  let fx1Cnt : α → ℕ := fun x ↦ ((List.range (fn x)).filter fun a ↦ (fx1 x).getD a false).length
  have hx1Cnt : ComputableInPolyTime ea unaryUnit fx1Cnt :=
    hn.count_lt (pgetD (pfst.comp hx1) psnd)
  let px : α × ℕ → ℕ := fun q ↦ q.2 / 3
  let pc : α × ℕ → ℕ := fun q ↦ q.2 % 3
  have hpx : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit px :=
    pdiv psnd (pconst 3)
  have hpc : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit pc :=
    pmod psnd (pconst 3)
  have hNotS : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ !((fs q.1).getD (px q) false)) :=
    (pgetD (pfst.comp hs) hpx).not
  have hInX1 : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ (fx1 q.1).getD (px q) false) :=
    pgetD (pfst.comp hx1) hpx
  have hColX1 : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ decide (pc q = pickTwoColorBits (fl q.1) (px q)
        ((fm q.1).getD (rankInSetBits (fx1 q.1) (px q)) false))) :=
    peq hpc (computableInPolyTime_pickTwoColorBits (pfst.comp hl) hpx
      (pgetD (pfst.comp hm) (computableInPolyTime_rankInSetBits (pfst.comp hx1) hpx)))
  have hInY1 : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ (fy1 q.1).getD (px q) false) :=
    pgetD (pfst.comp hy1) hpx
  have hLval : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ (fl q.1).getD (px q * 3 + pc q) false) :=
    pgetD (pfst.comp hl) (padd (pmul hpx (pconst 3)) hpc)
  have hNbrForb : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ (List.range (fn q.1)).any fun a ↦
        (fx1 q.1).getD a false && (fadj q.1).getD (a * fn q.1 + px q) false &&
          decide (pc q = pickTwoColorBits (fl q.1) a
            ((fm q.1).getD (rankInSetBits (fx1 q.1) a) false))) :=
    (pfst.comp hn).exists_lt
      (((pgetD ((pfst.comp pfst).comp hx1) psnd).and
        (pgetD ((pfst.comp pfst).comp hadj)
          (padd (pmul psnd ((pfst.comp pfst).comp hn)) (pfst.comp hpx)))).and
        (peq (pfst.comp hpc)
          (computableInPolyTime_pickTwoColorBits ((pfst.comp pfst).comp hl) psnd
            (pgetD ((pfst.comp pfst).comp hm)
              (computableInPolyTime_rankInSetBits ((pfst.comp pfst).comp hx1) psnd)))))
  have hInY2 : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ (fy2 q.1).getD (px q) false) :=
    pgetD (pfst.comp hy2) hpx
  have hColY2 : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ (fm q.1).getD
        (fx1Cnt q.1 + rankInSetBits (fy2 q.1) (px q)) false == decide (pc q = 0)) :=
    (pgetD (pfst.comp hm)
      (padd (pfst.comp hx1Cnt) (computableInPolyTime_rankInSetBits (pfst.comp hy2) hpx))).beq_bool
      (peq hpc (pconst 0))
  exact ((pmul (pconst 3) hn).build_bool_list
    (ComputableInPolyTime.ite hNotS (peq hpc (pconst 0))
      (ComputableInPolyTime.ite hInX1 hColX1
        (ComputableInPolyTime.ite hInY1 (hLval.and hNbrForb.not)
          (ComputableInPolyTime.ite hInY2 (hLval.and hColY2) hLval))))).of_eq fun x ↦
    (padTwoListBits_def (fadj x) (fs x) (fl x) (fx1 x) (fy1 x) (fy2 x) (fm x) (fn x)).symm

/-- Polynomial-time computability of the Case 4 masked adjacency matrix `maskAdjBits`. -/
theorem computableInPolyTime_maskAdjBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj fs : α → List Bool} {fn : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hs : ComputableInPolyTime ea id fs)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea id (fun x ↦ maskAdjBits (fadj x) (fs x) (fn x)) :=
  ((pmul hn hn).build_bool_list
    (((pgetD (pfst.comp hs) (pdiv psnd (pfst.comp hn))).and
      (pgetD (pfst.comp hs) (pmod psnd (pfst.comp hn)))).and
      (pgetD (pfst.comp hadj) psnd))).of_eq fun x ↦
    (maskAdjBits_def (fadj x) (fs x) (fn x)).symm

end Case4TM2

end Papers.arxiv_2104_06547
