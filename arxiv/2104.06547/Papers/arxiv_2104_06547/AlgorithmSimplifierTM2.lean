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

public import Papers.arxiv_2104_06547.SolverBitsCore
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Complexity of Bit-Level Unit Propagation and Post-Simplification

This module proves deterministic polynomial-time computability (`ComputableInPolyTime`) over
finite stack alphabets (`Turing.FinTM2`) for the bit-array layout selectors, frame counters,
unit-propagation closure (`unitStepBits`, `unitCloseBits`), safe structural post-simplification
checks (`isPureColorBits`, `isLowDegLeTwoRuleBits`, `isDegOneHighSlackRuleBits`,
`isFalseTwinRuleBits`, `safePostRuleBits`), and full post-simplification loop (`postStepBits`,
`postSimplifyBits`), together with explicit output-length bounds on `unitStepBits` and
`postStepBits`.

## Main declarations

- **Layout and frame-counter combinators**: `computableInPolyTime_firstIdx`,
  `computableInPolyTime_mkFrameBits`, `computableInPolyTime_frameS`,
  `computableInPolyTime_frameL`, `computableInPolyTime_frameLCard`,
  `computableInPolyTime_frameNbr`, `computableInPolyTime_frameDeg`,
  `computableInPolyTime_frameNbrs3Count`, `computableInPolyTime_frameNbrsLe2Count`.
- **Unit propagation**: `length_unitStepBits_le`, `length_iterate_unitStepBits_le`,
  `computableInPolyTime_unitStepBits`, `computableInPolyTime_unitCloseBits`.
- **Safe post-simplification checks**: `computableInPolyTime_isPureColorBits`,
  `computableInPolyTime_isLowDegLeTwoRuleBits`, `computableInPolyTime_isDegOneHighSlackRuleBits`,
  `computableInPolyTime_isFalseTwinRuleBits`, `computableInPolyTime_safePostRuleBits`.
- **Post-simplifier**: `length_postStepBits_le`, `length_iterate_postStepBits_le`,
  `length_postSimplifyBits_le`, `computableInPolyTime_postStepBits`,
  `computableInPolyTime_postSimplifyBits`.

## Source correspondence

Supports the polynomial-time bit-array Turing machine implementation of preprocessing and
simplification rules `R1`–`R4` in `main.tex` (`arXiv:2104.06547v1`,
Section 2, `main.tex:200--534`).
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

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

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

end LocalCombinators

/-! ### 2. Higher-Order Layout and Frame-Counter Combinators -/

section LayoutCombinators

/-- Polynomial-time computability of bounded first-index selection `firstIdx`. -/
theorem computableInPolyTime_firstIdx {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fbound : α → ℕ} {P : α × ℕ → Bool}
    (hb : ComputableInPolyTime ea unaryUnit fbound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstIdx (fbound x) fun u ↦ P (x, u)) := by
  have hQ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ !((List.range (q.2 + 1)).any fun j ↦ P (q.1, j))) :=
    ((psnd.comp computableInPolyTime_succ_unary).exists_lt
      (((pfst.comp pfst).prodMk psnd).comp hP)).not
  exact (hb.count_lt hQ).of_eq fun x ↦ (firstIdx_def (fbound x) fun u ↦ P (x, u)).symm

/-- Polynomial-time computability of constructing normalized `(1 + 4 * n)`-bit frames
`mkFrameBits`. -/
theorem computableInPolyTime_mkFrameBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {hok : α → Bool} {fn : α → ℕ} {hsF : α × ℕ → Bool} {hlF : (α × ℕ) × ℕ → Bool}
    (hokP : ComputableInPolyTime ea encodeBool hok)
    (hnP : ComputableInPolyTime ea unaryUnit fn)
    (hsP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool hsF)
    (hlP : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool hlF) :
    ComputableInPolyTime ea id
      (fun x ↦ mkFrameBits (hok x) (fn x) (fun v ↦ hsF (x, v)) (fun v c ↦ hlF ((x, v), c))) := by
  have hS : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (fn x)).map fun v ↦ hsF (x, v)) :=
    hnP.build_bool_list hsP
  have hlIdx : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ hlF ((q.1, q.2 / 3), q.2 % 3)) :=
    ((pfst.prodMk (pdiv psnd (pconst 3))).prodMk (pmod psnd (pconst 3))).comp hlP
  have hL : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (3 * fn x)).map fun idx ↦ hlF ((x, idx / 3), idx % 3)) :=
    (pmul (pconst 3) hnP).build_bool_list hlIdx
  have hApp : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ ((List.range (fn x)).map fun v ↦ hsF (x, v)) ++
        (List.range (3 * fn x)).map fun idx ↦ hlF ((x, idx / 3), idx % 3)) :=
    (hS.prodMk hL).comp computableInPolyTime_list_append
  exact ((hokP.prodMk hApp).comp computableInPolyTime_list_cons).of_eq fun x ↦
    (mkFrameBits_def (hok x) (fn x) (fun v ↦ hsF (x, v)) (fun v c ↦ hlF ((x, v), c))).symm

/-- Polynomial-time computability of vertex-membership lookup `frameS`. -/
theorem computableInPolyTime_frameS {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {ffr : α → List Bool} {fv : α → ℕ}
    (hfr : ComputableInPolyTime ea id ffr)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ frameS (ffr x) (fv x)) :=
  (pgetD hfr (padd (pconst 1) hv)).of_eq fun x ↦ (frameS_def (ffr x) (fv x)).symm

/-- Polynomial-time computability of color-list membership lookup `frameL`. -/
theorem computableInPolyTime_frameL {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {ffr : α → List Bool} {fn fv fc : α → ℕ}
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv : ComputableInPolyTime ea unaryUnit fv)
    (hc : ComputableInPolyTime ea unaryUnit fc) :
    ComputableInPolyTime ea encodeBool (fun x ↦ frameL (ffr x) (fn x) (fv x) (fc x)) :=
  (pgetD hfr (padd (padd (padd (pconst 1) hn) (pmul hv (pconst 3))) hc)).of_eq fun x ↦
    (frameL_def (ffr x) (fn x) (fv x) (fc x)).symm

/-- Polynomial-time computability of vertex color-list cardinality `frameLCard`. -/
theorem computableInPolyTime_frameLCard {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {ffr : α → List Bool} {fn fv : α → ℕ}
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ frameLCard (ffr x) (fn x) (fv x)) :=
  ((pconst 3).count_lt
    (computableInPolyTime_frameL (pfst.comp hfr) (pfst.comp hn) (pfst.comp hv) psnd)).of_eq
    fun x ↦ (frameLCard_def (ffr x) (fn x) (fv x)).symm

/-- Polynomial-time computability of active neighbor test `frameNbr`. -/
theorem computableInPolyTime_frameNbr {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn fv fw : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv : ComputableInPolyTime ea unaryUnit fv)
    (hw : ComputableInPolyTime ea unaryUnit fw) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ frameNbr (fadj x) (ffr x) (fn x) (fv x) (fw x)) :=
  ((computableInPolyTime_frameS hfr hw).and (pgetD hadj (padd (pmul hv hn) hw))).of_eq fun x ↦
    (frameNbr_def (fadj x) (ffr x) (fn x) (fv x) (fw x)).symm

/-- Polynomial-time computability of induced vertex degree `frameDeg`. -/
theorem computableInPolyTime_frameDeg {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn fv : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ frameDeg (fadj x) (ffr x) (fn x) (fv x)) :=
  (hn.count_lt
    (computableInPolyTime_frameNbr (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
      (pfst.comp hv) psnd)).of_eq
    fun x ↦ (frameDeg_def (fadj x) (ffr x) (fn x) (fv x)).symm

/-- Polynomial-time computability of size-`3` induced neighbor count `frameNbrs3Count`. -/
theorem computableInPolyTime_frameNbrs3Count {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn fv : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ frameNbrs3Count (fadj x) (ffr x) (fn x) (fv x)) :=
  (hn.count_lt
    ((computableInPolyTime_frameNbr (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
      (pfst.comp hv) psnd).and
      (peq (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd)
        (pconst 3)))).of_eq
    fun x ↦ (frameNbrs3Count_def (fadj x) (ffr x) (fn x) (fv x)).symm

/-- Polynomial-time computability of size-`≤ 2` induced neighbor count `frameNbrsLe2Count`. -/
theorem computableInPolyTime_frameNbrsLe2Count {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn fv : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ frameNbrsLe2Count (fadj x) (ffr x) (fn x) (fv x)) :=
  (hn.count_lt
    ((computableInPolyTime_frameNbr (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
      (pfst.comp hv) psnd).and
      (ple (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd)
        (pconst 2)))).of_eq
    fun x ↦ (frameNbrsLe2Count_def (fadj x) (ffr x) (fn x) (fv x)).symm

end LayoutCombinators

/-! ### 3. Unit Propagation Length Bounds and Polynomial-Time Complexity -/

section UnitPropagationTM2

/-- Output length bound for a single unit-propagation step `unitStepBits`. -/
theorem length_unitStepBits_le (adj : List Bool) (n : ℕ) (fr : List Bool) :
    (unitStepBits adj n fr).length ≤ max fr.length (1 + 4 * n) := by
  rw [unitStepBits_def]
  dsimp only
  split_ifs
  · exact le_max_left _ _
  · rw [length_mkFrameBits]; exact le_max_right _ _
  · rw [length_mkFrameBits]; exact le_max_right _ _
  · exact le_max_left _ _

/-- Output length bound for `k` iterated steps of `unitStepBits`. -/
theorem length_iterate_unitStepBits_le (adj : List Bool) (n k : ℕ) (fr : List Bool) :
    ((unitStepBits adj n)^[k] fr).length ≤ max fr.length (1 + 4 * n) := by
  induction k generalizing fr with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (unitStepBits adj n fr)).trans (max_le (length_unitStepBits_le adj n fr)
      (le_max_right _ _))

/-- Polynomial-time computability of a single bit-level unit-propagation step `unitStepBits`. -/
theorem computableInPolyTime_unitStepBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj : α → List Bool} {fn : α → ℕ} {ffr : α → List Bool}
    (hadj : ComputableInPolyTime ea id fadj)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hfr : ComputableInPolyTime ea id ffr) :
    ComputableInPolyTime ea id (fun x ↦ unitStepBits (fadj x) (fn x) (ffr x)) := by
  have hNotAct : ComputableInPolyTime ea encodeBool (fun x ↦ !((ffr x).getD 0 false)) :=
    (pgetD hfr (pconst 0)).not
  have hHasEmpty : ComputableInPolyTime ea encodeBool
      (fun x ↦ (List.range (fn x)).any fun z ↦
        frameS (ffr x) z && !((List.range 3).any fun c ↦ frameL (ffr x) (fn x) z c)) :=
    hn.exists_lt
      ((computableInPolyTime_frameS (pfst.comp hfr) psnd).and
        (((pconst 3).exists_lt
          (computableInPolyTime_frameL ((pfst.comp pfst).comp hfr) ((pfst.comp pfst).comp hn)
            (pfst.comp psnd) psnd)).not))
  have hFail : ComputableInPolyTime ea id
      (fun x ↦ mkFrameBits false (fn x) (fun _ ↦ false) (fun _ _ ↦ false)) :=
    computableInPolyTime_mkFrameBits (pconst false) hn (pconst false) (pconst false)
  let fu : α → ℕ := fun x ↦
    firstIdx (fn x) fun v ↦ frameS (ffr x) v && decide (frameLCard (ffr x) (fn x) v = 1)
  have hu : ComputableInPolyTime ea unaryUnit fu :=
    computableInPolyTime_firstIdx hn
      ((computableInPolyTime_frameS (pfst.comp hfr) psnd).and
        (peq (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd) (pconst 1)))
  let fc : α → ℕ := fun x ↦ firstIdx 3 fun d ↦ frameL (ffr x) (fn x) (fu x) d
  have hc : ComputableInPolyTime ea unaryUnit fc :=
    computableInPolyTime_firstIdx (pconst 3)
      (computableInPolyTime_frameL (pfst.comp hfr) (pfst.comp hn) (pfst.comp hu) psnd)
  have hsF : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ frameS (ffr q.1) q.2 && decide (q.2 ≠ fu q.1)) :=
    ((computableInPolyTime_frameS (pfst.comp hfr) psnd).and
      ((peq psnd (pfst.comp hu)).not)).of_eq fun ⟨x, y⟩ ↦ by
        simp
  have hlF : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool (fun r : (α × ℕ) × ℕ ↦
        frameL (ffr r.1.1) (fn r.1.1) r.1.2 r.2 &&
          !((fadj r.1.1).getD (fu r.1.1 * fn r.1.1 + r.1.2) false &&
            decide (r.2 = fc r.1.1))) :=
    (computableInPolyTime_frameL ((pfst.comp pfst).comp hfr) ((pfst.comp pfst).comp hn)
      (pfst.comp psnd) psnd).and
      (((pgetD ((pfst.comp pfst).comp hadj)
        (padd (pmul ((pfst.comp pfst).comp hu) ((pfst.comp pfst).comp hn)) (pfst.comp psnd))).and
        (peq psnd ((pfst.comp pfst).comp hc))).not)
  have hStep : ComputableInPolyTime ea id
      (fun x ↦ mkFrameBits true (fn x) (fun y ↦ frameS (ffr x) y && decide (y ≠ fu x))
        (fun y d ↦ frameL (ffr x) (fn x) y d &&
          !((fadj x).getD (fu x * fn x + y) false && decide (d = fc x)))) :=
    computableInPolyTime_mkFrameBits (pconst true) hn hsF hlF
  have hBranch := ComputableInPolyTime.ite hNotAct hfr
    (ComputableInPolyTime.ite hHasEmpty hFail (ComputableInPolyTime.ite (plt hu hn) hStep hfr))
  exact hBranch.of_eq fun x ↦ by
    rw [unitStepBits_def]
    simp only [decide_eq_true_eq, fu, fc]

/-- Polynomial-time computability of bit-level unit-propagation closure `unitCloseBits`. -/
theorem computableInPolyTime_unitCloseBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj : α → List Bool} {fn : α → ℕ} {ffr : α → List Bool}
    (hadj : ComputableInPolyTime ea id fadj)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hfr : ComputableInPolyTime ea id ffr) :
    ComputableInPolyTime ea id (fun x ↦ unitCloseBits (fadj x) (fn x) (ffr x)) := by
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦
    unitStepBits (fadj p.1.1) (fn p.1.1) p.2
  have hinv : ∀ x k, iterUnary step ffr x k = (unitStepBits (fadj x) (fn x))^[k] (ffr x) := by
    intro x k
    induction k with
    | zero => rw [iterUnary_zero, Function.iterate_zero_apply]
    | succ k ih =>
      rw [iterUnary_succ, Function.iterate_succ_apply', ih]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    computableInPolyTime_unitStepBits ((pfst.comp pfst).comp hadj) ((pfst.comp pfst).comp hn) psnd
  rcases hn.exists_output_length_poly with ⟨Pn, hPn⟩
  rcases hfr.exists_output_length_poly with ⟨Pfr, hPfr⟩
  let S : Polynomial ℕ := Pfr + Polynomial.C 1 + Polynomial.C 4 * Pn
  have hS : ∀ x j, j ≤ fn x → (iterUnary step ffr x j).length ≤ S.eval (ea x).length := by
    intro x j _
    rw [hinv x j]
    have hlen := length_iterate_unitStepBits_le (fadj x) (fn x) j (ffr x)
    have hn_le : fn x ≤ Pn.eval (ea x).length := by
      simpa [length_unaryUnit] using hPn x
    have hfr_le : (ffr x).length ≤ Pfr.eval (ea x).length := by
      simpa [id_eq] using hPfr x
    have hSev : S.eval (ea x).length =
        Pfr.eval (ea x).length + 1 + 4 * Pn.eval (ea x).length := by
      simp [S]
    omega
  exact (hn.iterate_unary hfr hstep S hS).of_eq fun x ↦ by
    rw [unitCloseBits_def, hinv x (fn x)]

end UnitPropagationTM2

/-! ### 4. Safe Post-Simplification Rule Checks -/

section SafePostRulesTM2

/-- Polynomial-time computability of the pure-color vertex check `isPureColorBits`. -/
theorem computableInPolyTime_isPureColorBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj ffr : α → List Bool} {fn fu : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hu : ComputableInPolyTime ea unaryUnit fu) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ isPureColorBits (fadj x) (ffr x) (fn x) (fu x)) := by
  have hL : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ frameL (ffr q.1) (fn q.1) (fu q.1) q.2) :=
    computableInPolyTime_frameL (pfst.comp hfr) (pfst.comp hn) (pfst.comp hu) psnd
  have hAll : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ (List.range (fn q.1)).all fun w ↦
        !(frameNbr (fadj q.1) (ffr q.1) (fn q.1) (fu q.1) w) ||
          !(frameL (ffr q.1) (fn q.1) w q.2)) :=
    (pfst.comp hn).forall_lt
      (((computableInPolyTime_frameNbr ((pfst.comp pfst).comp hadj) ((pfst.comp pfst).comp hfr)
        ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hu) psnd).not).or
        ((computableInPolyTime_frameL ((pfst.comp pfst).comp hfr) ((pfst.comp pfst).comp hn)
          psnd (pfst.comp psnd)).not))
  exact ((pconst 3).exists_lt (hL.and hAll)).of_eq fun x ↦
    (isPureColorBits_def (fadj x) (ffr x) (fn x) (fu x)).symm

/-- Polynomial-time computability of `isLowDegLeTwoRuleBits`. -/
theorem computableInPolyTime_isLowDegLeTwoRuleBits {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {fadj ffr : α → List Bool} {fn fu : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hu : ComputableInPolyTime ea unaryUnit fu) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ isLowDegLeTwoRuleBits (fadj x) (ffr x) (fn x) (fu x)) := by
  have hCard : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (2 ≤ frameLCard (ffr x) (fn x) (fu x))) :=
    ple (pconst 2) (computableInPolyTime_frameLCard hfr hn hu)
  have hDeg : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (frameDeg (fadj x) (ffr x) (fn x) (fu x) ≤ 1)) :=
    ple (computableInPolyTime_frameDeg hadj hfr hn hu) (pconst 1)
  have hAll : ComputableInPolyTime ea encodeBool
      (fun x ↦ (List.range (fn x)).all fun w ↦
        !(frameNbr (fadj x) (ffr x) (fn x) (fu x) w) ||
          decide (frameLCard (ffr x) (fn x) w ≤ 2)) :=
    hn.forall_lt
      (((computableInPolyTime_frameNbr (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
        (pfst.comp hu) psnd).not).or
        (ple (computableInPolyTime_frameLCard (pfst.comp hfr) (pfst.comp hn) psnd) (pconst 2)))
  exact ((hCard.and hDeg).and hAll).of_eq fun x ↦
    (isLowDegLeTwoRuleBits_def (fadj x) (ffr x) (fn x) (fu x)).symm

/-- Polynomial-time computability of `isDegOneHighSlackRuleBits`. -/
theorem computableInPolyTime_isDegOneHighSlackRuleBits {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {fadj ffr : α → List Bool} {fn fu : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hu : ComputableInPolyTime ea unaryUnit fu) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ isDegOneHighSlackRuleBits (fadj x) (ffr x) (fn x) (fu x)) := by
  have hCard : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (2 ≤ frameLCard (ffr x) (fn x) (fu x))) :=
    ple (pconst 2) (computableInPolyTime_frameLCard hfr hn hu)
  have hDeg : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (frameDeg (fadj x) (ffr x) (fn x) (fu x) = 1)) :=
    peq (computableInPolyTime_frameDeg hadj hfr hn hu) (pconst 1)
  have hSlack : ComputableInPolyTime ea encodeBool
      (fun x ↦ (List.range (fn x)).any fun p ↦
        frameNbr (fadj x) (ffr x) (fn x) (fu x) p &&
          (decide (7 ≤ frameDeg (fadj x) (ffr x) (fn x) p) ||
            decide (4 ≤ frameNbrsLe2Count (fadj x) (ffr x) (fn x) p))) :=
    hn.exists_lt
      ((computableInPolyTime_frameNbr (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
        (pfst.comp hu) psnd).and
        ((ple (pconst 7)
          (computableInPolyTime_frameDeg (pfst.comp hadj) (pfst.comp hfr) (pfst.comp hn)
            psnd)).or
          (ple (pconst 4)
            (computableInPolyTime_frameNbrsLe2Count (pfst.comp hadj) (pfst.comp hfr)
              (pfst.comp hn) psnd))))
  exact ((hCard.and hDeg).and hSlack).of_eq fun x ↦
    (isDegOneHighSlackRuleBits_def (fadj x) (ffr x) (fn x) (fu x)).symm

/-- Polynomial-time computability of the false-twin rule check `isFalseTwinRuleBits`. -/
theorem computableInPolyTime_isFalseTwinRuleBits {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {fadj ffr : α → List Bool} {fn fu : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hu : ComputableInPolyTime ea unaryUnit fu) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ isFalseTwinRuleBits (fadj x) (ffr x) (fn x) (fu x)) := by
  have hS : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ frameS (ffr q.1) q.2) :=
    computableInPolyTime_frameS (pfst.comp hfr) psnd
  have hNe : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ decide (q.2 ≠ fu q.1)) :=
    ((peq psnd (pfst.comp hu)).not).of_eq fun ⟨x, u₁⟩ ↦ by simp
  have hLSub : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ (List.range 3).all fun c ↦
        !(frameL (ffr q.1) (fn q.1) q.2 c) || frameL (ffr q.1) (fn q.1) (fu q.1) c) :=
    (pconst 3).forall_lt
      (((computableInPolyTime_frameL ((pfst.comp pfst).comp hfr) ((pfst.comp pfst).comp hn)
        (pfst.comp psnd) psnd).not).or
        (computableInPolyTime_frameL ((pfst.comp pfst).comp hfr) ((pfst.comp pfst).comp hn)
          ((pfst.comp pfst).comp hu) psnd))
  have hNSub : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ (List.range (fn q.1)).all fun w ↦
        !(frameNbr (fadj q.1) (ffr q.1) (fn q.1) (fu q.1) w) ||
          frameNbr (fadj q.1) (ffr q.1) (fn q.1) q.2 w) :=
    (pfst.comp hn).forall_lt
      (((computableInPolyTime_frameNbr ((pfst.comp pfst).comp hadj) ((pfst.comp pfst).comp hfr)
        ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hu) psnd).not).or
        (computableInPolyTime_frameNbr ((pfst.comp pfst).comp hadj) ((pfst.comp pfst).comp hfr)
          ((pfst.comp pfst).comp hn) (pfst.comp psnd) psnd))
  have hN2 : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ (List.range (fn q.1)).all fun w ↦
        !(frameNbr (fadj q.1) (ffr q.1) (fn q.1) (fu q.1) w) ||
          decide (frameLCard (ffr q.1) (fn q.1) w ≤ 2)) :=
    (pfst.comp hn).forall_lt
      (((computableInPolyTime_frameNbr ((pfst.comp pfst).comp hadj) ((pfst.comp pfst).comp hfr)
        ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hu) psnd).not).or
        (ple (computableInPolyTime_frameLCard ((pfst.comp pfst).comp hfr)
          ((pfst.comp pfst).comp hn) psnd) (pconst 2)))
  exact (hn.exists_lt ((((hS.and hNe).and hLSub).and hNSub).and hN2)).of_eq fun x ↦
    (isFalseTwinRuleBits_def (fadj x) (ffr x) (fn x) (fu x)).symm

/-- Polynomial-time computability of the combined safe post-rule check `safePostRuleBits`. -/
theorem computableInPolyTime_safePostRuleBits {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {fadj ffr : α → List Bool} {fn fu : α → ℕ}
    (hadj : ComputableInPolyTime ea id fadj)
    (hfr : ComputableInPolyTime ea id ffr)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hu : ComputableInPolyTime ea unaryUnit fu) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ safePostRuleBits (fadj x) (ffr x) (fn x) (fu x)) :=
  ((((computableInPolyTime_isPureColorBits hadj hfr hn hu).or
    (computableInPolyTime_isLowDegLeTwoRuleBits hadj hfr hn hu)).or
    (computableInPolyTime_isDegOneHighSlackRuleBits hadj hfr hn hu)).or
    (computableInPolyTime_isFalseTwinRuleBits hadj hfr hn hu)).of_eq fun x ↦
    (safePostRuleBits_def (fadj x) (ffr x) (fn x) (fu x)).symm

end SafePostRulesTM2

/-! ### 5. Post-Simplifier Length Bounds and Polynomial-Time Complexity -/

section PostSimplifierTM2

/-- Output length bound for a single post-simplification step `postStepBits`. -/
theorem length_postStepBits_le (adj : List Bool) (n : ℕ) (fr : List Bool) :
    (postStepBits adj n fr).length ≤ max fr.length (1 + 4 * n) := by
  have huc : (unitCloseBits adj n fr).length ≤ max fr.length (1 + 4 * n) := by
    rw [unitCloseBits_def]
    exact length_iterate_unitStepBits_le adj n n fr
  rw [postStepBits_def]
  dsimp only
  split_ifs
  · exact huc
  · rw [length_mkFrameBits]; exact le_max_right _ _
  · exact huc

/-- Output length bound for `k` iterated steps of `postStepBits`. -/
theorem length_iterate_postStepBits_le (adj : List Bool) (n k : ℕ) (fr : List Bool) :
    ((postStepBits adj n)^[k] fr).length ≤ max fr.length (1 + 4 * n) := by
  induction k generalizing fr with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (postStepBits adj n fr)).trans (max_le (length_postStepBits_le adj n fr)
      (le_max_right _ _))

/-- Output length bound for the full bit-level post-simplifier `postSimplifyBits`. -/
theorem length_postSimplifyBits_le (adj : List Bool) (n : ℕ) (fr : List Bool) :
    (postSimplifyBits adj n fr).length ≤ max fr.length (1 + 4 * n) := by
  rw [postSimplifyBits_def]
  exact length_iterate_postStepBits_le adj n n fr

/-- Polynomial-time computability of a single bit-level post-simplification step `postStepBits`. -/
theorem computableInPolyTime_postStepBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj : α → List Bool} {fn : α → ℕ} {ffr : α → List Bool}
    (hadj : ComputableInPolyTime ea id fadj)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hfr : ComputableInPolyTime ea id ffr) :
    ComputableInPolyTime ea id (fun x ↦ postStepBits (fadj x) (fn x) (ffr x)) := by
  let fr1 : α → List Bool := fun x ↦ unitCloseBits (fadj x) (fn x) (ffr x)
  have hfr1 : ComputableInPolyTime ea id fr1 :=
    computableInPolyTime_unitCloseBits hadj hn hfr
  have hNotAct : ComputableInPolyTime ea encodeBool (fun x ↦ !((fr1 x).getD 0 false)) :=
    (pgetD hfr1 (pconst 0)).not
  let fu : α → ℕ := fun x ↦
    firstIdx (fn x) fun v ↦ frameS (fr1 x) v && safePostRuleBits (fadj x) (fr1 x) (fn x) v
  have hu : ComputableInPolyTime ea unaryUnit fu :=
    computableInPolyTime_firstIdx hn
      ((computableInPolyTime_frameS (pfst.comp hfr1) psnd).and
        (computableInPolyTime_safePostRuleBits (pfst.comp hadj) (pfst.comp hfr1)
          (pfst.comp hn) psnd))
  have hsF : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ frameS (fr1 q.1) q.2 && decide (q.2 ≠ fu q.1)) :=
    ((computableInPolyTime_frameS (pfst.comp hfr1) psnd).and
      ((peq psnd (pfst.comp hu)).not)).of_eq fun ⟨x, y⟩ ↦ by
        simp
  have hlF : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool (fun r : (α × ℕ) × ℕ ↦ frameL (fr1 r.1.1) (fn r.1.1) r.1.2 r.2) :=
    computableInPolyTime_frameL ((pfst.comp pfst).comp hfr1) ((pfst.comp pfst).comp hn)
      (pfst.comp psnd) psnd
  have hNext : ComputableInPolyTime ea id
      (fun x ↦ mkFrameBits true (fn x) (fun y ↦ frameS (fr1 x) y && decide (y ≠ fu x))
        (fun y d ↦ frameL (fr1 x) (fn x) y d)) :=
    computableInPolyTime_mkFrameBits (pconst true) hn hsF hlF
  have hBranch := ComputableInPolyTime.ite hNotAct hfr1
    (ComputableInPolyTime.ite (plt hu hn) hNext hfr1)
  exact hBranch.of_eq fun x ↦ by
    rw [postStepBits_def]
    simp only [decide_eq_true_eq, fr1, fu]

/-- Polynomial-time computability of the full bit-level post-simplifier `postSimplifyBits`. -/
theorem computableInPolyTime_postSimplifyBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fadj : α → List Bool} {fn : α → ℕ} {ffr : α → List Bool}
    (hadj : ComputableInPolyTime ea id fadj)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hfr : ComputableInPolyTime ea id ffr) :
    ComputableInPolyTime ea id (fun x ↦ postSimplifyBits (fadj x) (fn x) (ffr x)) := by
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦
    postStepBits (fadj p.1.1) (fn p.1.1) p.2
  have hinv : ∀ x k, iterUnary step ffr x k = (postStepBits (fadj x) (fn x))^[k] (ffr x) := by
    intro x k
    induction k with
    | zero => rw [iterUnary_zero, Function.iterate_zero_apply]
    | succ k ih =>
      rw [iterUnary_succ, Function.iterate_succ_apply', ih]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    computableInPolyTime_postStepBits ((pfst.comp pfst).comp hadj) ((pfst.comp pfst).comp hn) psnd
  rcases hn.exists_output_length_poly with ⟨Pn, hPn⟩
  rcases hfr.exists_output_length_poly with ⟨Pfr, hPfr⟩
  let S : Polynomial ℕ := Pfr + Polynomial.C 1 + Polynomial.C 4 * Pn
  have hS : ∀ x j, j ≤ fn x → (iterUnary step ffr x j).length ≤ S.eval (ea x).length := by
    intro x j _
    rw [hinv x j]
    have hlen := length_iterate_postStepBits_le (fadj x) (fn x) j (ffr x)
    have hn_le : fn x ≤ Pn.eval (ea x).length := by
      simpa [length_unaryUnit] using hPn x
    have hfr_le : (ffr x).length ≤ Pfr.eval (ea x).length := by
      simpa [id_eq] using hPfr x
    have hSev : S.eval (ea x).length =
        Pfr.eval (ea x).length + 1 + 4 * Pn.eval (ea x).length := by
      simp [S]
    omega
  exact (hn.iterate_unary hfr hstep S hS).of_eq fun x ↦ by
    rw [postSimplifyBits_def, hinv x (fn x)]

end PostSimplifierTM2

end Papers.arxiv_2104_06547
