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

public import Papers.arxiv_2104_06547.SolverBitsLayout

/-!
# Bit-Level Unit Propagation and Post-Simplification Engine

This module implements the computable `List Bool` unit-propagation closure (`unitStepBits`,
`unitCloseBits`), the safe structural post-simplification checks (`isPureColorBits`,
`isLowDegLeTwoRuleBits`, `isDegOneHighSlackRuleBits`, `isFalseTwinRuleBits`,
`safePostRuleBits`), and the full bit-level post-simplifier (`postStepBits`, `postSimplifyBits`),
proving exact frame simulation of `unitCloseFin` and `postSimplifyFin`.

## Main declarations

- **Unit propagation**: `unitStepBits`, `unitCloseBits`, `unitStepBits_none`,
  `unitCloseBits_none`, `unitCloseBits_spec`.
- **Safe post-rule checks**: `isPureColorBits`, `isLowDegLeTwoRuleBits`,
  `isDegOneHighSlackRuleBits`, `isFalseTwinRuleBits`, `safePostRuleBits`,
  `safePostRuleBits_eq_true_iff`.
- **Post-simplifier**: `postStepBits`, `postSimplifyBits`, `postStepBits_none`,
  `postSimplifyBits_spec`.

## Source correspondence

Supports the `Turing.FinTM2` bit-array implementation of the preprocessing and `R1`–`R4` reduction
rules of `main.tex` (`arXiv:2104.06547v1`, Section 2,
`main.tex:200--498`).
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

/-! ### 1. Bit-Level Unit Propagation (`unitCloseBits`) -/

section UnitPropagationBits

/-- Bit-level single step of `unitCloseFin`: fails on an empty list or assigns and removes the
least-index unit-list vertex. -/
def unitStepBits (adj : List Bool) (n : ℕ) (fr : List Bool) : List Bool :=
  if !(fr.getD 0 false) then fr
  else
    let hasEmpty := (List.range n).any fun z ↦
      frameS fr z && !((List.range 3).any fun c ↦ frameL fr n z c)
    if hasEmpty then mkFrameBits false n (fun _ ↦ false) (fun _ _ ↦ false)
    else
      let u := firstIdx n fun v ↦ frameS fr v && decide (frameLCard fr n v = 1)
      if u < n then
        let c := firstIdx 3 fun d ↦ frameL fr n u d
        mkFrameBits true n
          (fun x ↦ frameS fr x && decide (x ≠ u))
          (fun x d ↦ frameL fr n x d && !(adj.getD (u * n + x) false && decide (d = c)))
      else fr

/-- Bit-level unit-propagation closure running `n` iterations of `unitStepBits`. -/
def unitCloseBits (adj : List Bool) (n : ℕ) (fr : List Bool) : List Bool :=
  (unitStepBits adj n)^[n] fr

lemma unitStepBits_def (adj : List Bool) (n : ℕ) (fr : List Bool) :
    unitStepBits adj n fr =
      if !(fr.getD 0 false) then fr
      else
        let hasEmpty := (List.range n).any fun z ↦
          frameS fr z && !((List.range 3).any fun c ↦ frameL fr n z c)
        if hasEmpty then mkFrameBits false n (fun _ ↦ false) (fun _ _ ↦ false)
        else
          let u := firstIdx n fun v ↦ frameS fr v && decide (frameLCard fr n v = 1)
          if u < n then
            let c := firstIdx 3 fun d ↦ frameL fr n u d
            mkFrameBits true n
              (fun x ↦ frameS fr x && decide (x ≠ u))
              (fun x d ↦ frameL fr n x d && !(adj.getD (u * n + x) false && decide (d = c)))
          else fr := by rfl

lemma unitCloseBits_def (adj : List Bool) (n : ℕ) (fr : List Bool) :
    unitCloseBits adj n fr = (unitStepBits adj n)^[n] fr := by rfl

theorem unitStepBits_none {n : ℕ} (adj : List Bool) {fr : List Bool}
    (hfr : FrameBitsRel (n := n) none fr) :
    unitStepBits adj n fr = fr := by
  dsimp only [unitStepBits]
  rw [hfr.getD_zero_none]
  rfl

theorem unitCloseBits_none {n : ℕ} (adj : List Bool) (k : ℕ) {fr : List Bool}
    (hfr : FrameBitsRel (n := n) none fr) :
    (unitStepBits adj n)^[k] fr = fr := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, unitStepBits_none adj hfr, ih]

private lemma unitCloseBits_aux {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) :
    ∀ (m : ℕ) (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) (fr : List Bool),
      S.card ≤ m → FrameBitsRel (some (S, L)) fr →
      FrameBitsRel (unitCloseFin G S L) ((unitStepBits adj n)^[m] fr) := by
  intro m
  induction m with
  | zero =>
    intro S L fr hcard hfr
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hS
    rw [unitCloseFin_of_normal (by simp), Function.iterate_zero_apply]
    exact hfr
  | succ m ih =>
    intro S L fr hcard hfr
    let emptyPred : Fin n → Bool := fun z ↦ decide (z ∈ S ∧ L z = ∅)
    let unitPred : Fin n → Bool := fun u ↦ decide (u ∈ S ∧ (L u).card = 1)
    let emptyBitPred : ℕ → Bool := fun z ↦
      frameS fr z && !((List.range 3).any fun c ↦ frameL fr n z c)
    let unitBitPred : ℕ → Bool := fun v ↦ frameS fr v && decide (frameLCard fr n v = 1)
    have hEmpty_iff :
        (List.range n).any emptyBitPred = ((List.finRange n).find? emptyPred).isSome := by
      have hL : (List.range n).any emptyBitPred = true ↔ ∃ z ∈ S, L z = ∅ := by
        simp only [List.any_eq_true, List.mem_range, emptyBitPred, Bool.and_eq_true,
          Bool.not_eq_true']
        constructor
        · rintro ⟨z, hz, hzS, hno⟩
          let z' : Fin n := ⟨z, hz⟩
          have hzS' : z' ∈ S := by
            have hz1 : frameS fr z'.1 = true := hzS
            rw [hfr.frameS_eq z', decide_eq_true_eq] at hz1
            exact hz1
          refine ⟨z', hzS', Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_⟩
          have hLzc : frameL fr n z c.1 = true := by
            rw [hfr.frameL_eq z' c]; simpa using hc
          have hany : (List.range 3).any (fun d ↦ frameL fr n z d) = true :=
            List.any_eq_true.mpr ⟨c.1, List.mem_range.mpr c.2, hLzc⟩
          rw [hany] at hno; cases hno
        · rintro ⟨z, hzS, hLz⟩
          refine ⟨z.1, z.2, ?_, ?_⟩
          · rw [hfr.frameS_eq z]; simp [hzS]
          · rw [Bool.eq_false_iff]; intro hany
            rcases List.any_eq_true.mp hany with ⟨c, hc, hLc⟩
            let c' : Fin 3 := ⟨c, List.mem_range.mp hc⟩
            rw [hfr.frameL_eq z c', decide_eq_true_eq, hLz] at hLc
            exact Finset.notMem_empty c' hLc
      have hR : ((List.finRange n).find? emptyPred).isSome = true ↔ ∃ z ∈ S, L z = ∅ := by
        rw [List.find?_isSome]
        simp only [List.mem_finRange, emptyPred, decide_eq_true_eq, true_and]
      cases h1 : (List.range n).any emptyBitPred <;>
          cases h2 : ((List.finRange n).find? emptyPred).isSome
      · rfl
      · exact absurd (hR.mp h2) (fun h ↦ by have := hL.mpr h; rw [h1] at this; cases this)
      · exact absurd (hL.mp h1) (fun h ↦ by have := hR.mpr h; rw [h2] at this; cases this)
      · rfl
    have hUnit_eq : (List.finRange n).find? unitPred =
        if h : firstIdx n unitBitPred < n then some ⟨firstIdx n unitBitPred, h⟩ else none := by
      refine find?_finRange_eq_firstIdx unitPred unitBitPred fun v ↦ ?_
      simp only [unitPred, unitBitPred, hfr.frameS_eq v, frameLCard_eq hfr v, Bool.decide_and]
    rw [Function.iterate_succ_apply]
    by_cases hEm : ((List.finRange n).find? emptyPred).isSome = true
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hEm
      have hz' := decide_eq_true_eq.mp (List.find?_some (p := emptyPred) hz)
      have hfr0 : fr.getD 0 false = true := hfr.getD_zero_some
      have hem1 : ((List.range n).any fun z ↦
          frameS fr z && !((List.range 3).any fun c ↦ frameL fr n z c)) = true :=
        hEmpty_iff.trans hEm
      have hstep : unitStepBits adj n fr =
          mkFrameBits false n (fun _ ↦ false) (fun _ _ ↦ false) := by
        dsimp only [unitStepBits]
        simp only [hfr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hem1]
      have hfailFrame : FrameBitsRel (n := n) none
          (mkFrameBits false n (fun _ ↦ false) (fun _ _ ↦ false)) :=
        FrameBitsRel.of_none (length_mkFrameBits _ _ _ _) (getD_mkFrameBits_zero _ _ _ _)
      rw [hstep, unitCloseFin_of_empty ⟨z, hz'⟩, unitCloseBits_none adj m hfailFrame]
      exact hfailFrame
    · have hEm_f : ((List.range n).any fun z ↦
          frameS fr z && !((List.range 3).any fun c ↦ frameL fr n z c)) = false := by
        change (List.range n).any emptyBitPred = false
        rw [hEmpty_iff]; exact Bool.eq_false_iff.mpr hEm
      have hFindEmpty_none : (List.finRange n).find? emptyPred = none :=
        Option.not_isSome_iff_eq_none.mp (by simpa using hEm)
      cases hU : (List.finRange n).find? unitPred with
      | none =>
        have hNotLt : ¬ firstIdx n unitBitPred < n := by
          rw [hU] at hUnit_eq
          by_cases hlt : firstIdx n unitBitPred < n
          · simp [hlt] at hUnit_eq
          · exact hlt
        have hfr0 : fr.getD 0 false = true := hfr.getD_zero_some
        have hstep : unitStepBits adj n fr = fr := by
          dsimp only [unitStepBits]
          change (if !(fr.getD 0 false) then fr else if ((List.range n).any fun z ↦
              frameS fr z && !((List.range 3).any fun c ↦ frameL fr n z c)) then _ else
            if firstIdx n unitBitPred < n then _ else fr) = fr
          simp only [hfr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEm_f, hNotLt]
        have hnorm : ∀ x ∈ S, 2 ≤ (L x).card := fun x hx ↦ by
          by_contra hlt
          have hle : (L x).card ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hc0 | hc1
          · have hf := List.find?_eq_none.mp hFindEmpty_none x (List.mem_finRange x)
            simp [emptyPred, hx, Finset.card_eq_zero.mp hc0] at hf
          · have hf := List.find?_eq_none.mp hU x (List.mem_finRange x)
            simp [unitPred, hx, hc1] at hf
        rw [unitCloseFin_of_normal hnorm]
        have hfix : ∀ k, (unitStepBits adj n)^[k] fr = fr := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply, hstep, ihk]
        rw [hstep, hfix m]
        exact hfr
      | some u =>
        have hLt : firstIdx n unitBitPred < n := by
          rw [hU] at hUnit_eq
          by_cases hlt : firstIdx n unitBitPred < n
          · exact hlt
          · simp [hlt] at hUnit_eq
        have hu_idx : u = ⟨firstIdx n unitBitPred, hLt⟩ := by
          simp only [hLt, ↓reduceDIte] at hUnit_eq
          rw [hU, Option.some.injEq] at hUnit_eq
          exact hUnit_eq
        have hu_val : u.1 = firstIdx n unitBitPred := congrArg Fin.val hu_idx
        have huSpec : u ∈ S ∧ (L u).card = 1 :=
          decide_eq_true_eq.mp (List.find?_some (p := unitPred) hU)
        let cChosen := Classical.choose (Finset.card_eq_one.mp huSpec.2)
        have hLu_chosen : L u = {cChosen} :=
          Classical.choose_spec (Finset.card_eq_one.mp huSpec.2)
        let cIdx := firstIdx 3 fun d ↦ frameL fr n u.1 d
        have hc_lt : cIdx < 3 := by
          rw [firstIdx_lt_iff]
          refine ⟨cChosen.1, cChosen.2, ?_⟩
          rw [hfr.frameL_eq u cChosen, decide_eq_true_eq, hLu_chosen]
          exact Finset.mem_singleton_self _
        have hc_mem : (⟨cIdx, hc_lt⟩ : Fin 3) ∈ L u := by
          have hp : frameL fr n u.1 cIdx = true := P_firstIdx hc_lt
          have hL := hfr.frameL_eq u ⟨cIdx, hc_lt⟩
          dsimp only at hL
          rw [hL, decide_eq_true_eq] at hp
          exact hp
        have hc_eq : (⟨cIdx, hc_lt⟩ : Fin 3) = cChosen := by
          rw [hLu_chosen] at hc_mem
          exact Finset.mem_singleton.mp hc_mem
        have hcIdx_val : cIdx = cChosen.1 := congrArg Fin.val hc_eq
        let fr' := mkFrameBits true n
          (fun x ↦ frameS fr x && decide (x ≠ u.1))
          (fun x d ↦ frameL fr n x d && !(adj.getD (u.1 * n + x) false && decide (d = cIdx)))
        have hfr0 : fr.getD 0 false = true := hfr.getD_zero_some
        have hu_val' : (firstIdx n fun v ↦ frameS fr v && decide (frameLCard fr n v = 1)) = u.1 :=
          hu_val.symm
        have hstep : unitStepBits adj n fr = fr' := by
          dsimp only [unitStepBits]
          simp only [hfr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEm_f]
          change (if firstIdx n unitBitPred < n then _ else fr) = fr'
          simp only [hLt, ↓reduceIte, fr']
          simp only [hu_val', cIdx]
        have hfr' : FrameBitsRel (some (S.erase u, colorUpdate G u cChosen L)) fr' := by
          refine FrameBitsRel.of_some (length_mkFrameBits _ _ _ _)
            (getD_mkFrameBits_zero _ _ _ _) (fun x ↦ ?_) (fun x d ↦ ?_)
          · rw [getD_mkFrameBits_S _ _ _ _ x.2, hfr.frameS_eq x]
            by_cases hxu : x = u
            · subst hxu; simp
            · have hxval : x.1 ≠ u.1 := fun h ↦ hxu (Fin.ext h)
              simp [hxu, hxval]
          · rw [getD_mkFrameBits_L _ _ _ _ x.2 d.2, hfr.frameL_eq x d, hadj.getD_eq u x]
            classical
            by_cases hadj_ux : G.Adj u x
            · rw [decideAdj_eq_true.mpr hadj_ux]
              by_cases hdc : d = cChosen
              · subst hdc; simp [hadj_ux, hcIdx_val]
              · have hdc_val : d.1 ≠ cIdx := fun h ↦ hdc (Fin.ext (h.trans hcIdx_val))
                simp [hadj_ux, hdc, hdc_val]
            · rw [Bool.eq_false_iff.mpr (fun hd ↦ hadj_ux (decideAdj_eq_true.mp hd))]
              simp [hadj_ux]
        have huc_step : unitCloseFin G S L =
            unitCloseFin G (S.erase u) (colorUpdate G u cChosen L) :=
          unitCloseFin_step G S L hFindEmpty_none hU
        have hcard' : (S.erase u).card ≤ m := by
          have := Finset.card_erase_lt_of_mem huSpec.1
          omega
        rw [hstep, huc_step]
        exact ih (S.erase u) (colorUpdate G u cChosen L) fr' hcard' hfr'

theorem unitCloseBits_spec {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3))
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) :
    FrameBitsRel (unitCloseFin G S L) (unitCloseBits adj n fr) :=
  unitCloseBits_aux hadj n S L fr (by simpa using S.card_le_univ) hfr

end UnitPropagationBits

/-! ### 2. Safe Post-Simplifier Rules and `postSimplifyBits` -/

section PostSimplifierBits

/-- Bit-level check for `IsPureColorVertex G S L u`. -/
def isPureColorBits (adj fr : List Bool) (n u : ℕ) : Bool :=
  (List.range 3).any fun c ↦
    frameL fr n u c && (List.range n).all fun w ↦ !(frameNbr adj fr n u w) || !(frameL fr n w c)

/-- Bit-level check for `IsLowDegLeTwoRule G S L u`. -/
def isLowDegLeTwoRuleBits (adj fr : List Bool) (n u : ℕ) : Bool :=
  decide (2 ≤ frameLCard fr n u) && decide (frameDeg adj fr n u ≤ 1) &&
    (List.range n).all fun w ↦ !(frameNbr adj fr n u w) || decide (frameLCard fr n w ≤ 2)

/-- Bit-level check for `IsDegOneHighSlackRule G S L u`. -/
def isDegOneHighSlackRuleBits (adj fr : List Bool) (n u : ℕ) : Bool :=
  decide (2 ≤ frameLCard fr n u) && decide (frameDeg adj fr n u = 1) &&
    (List.range n).any fun p ↦
      frameNbr adj fr n u p &&
        (decide (7 ≤ frameDeg adj fr n p) || decide (4 ≤ frameNbrsLe2Count adj fr n p))

/-- Bit-level check for `IsFalseTwinRule G S L u`. -/
def isFalseTwinRuleBits (adj fr : List Bool) (n u : ℕ) : Bool :=
  (List.range n).any fun u₁ ↦
    frameS fr u₁ && decide (u₁ ≠ u) &&
      ((List.range 3).all fun c ↦ !(frameL fr n u₁ c) || frameL fr n u c) &&
      ((List.range n).all fun w ↦ !(frameNbr adj fr n u w) || frameNbr adj fr n u₁ w) &&
      ((List.range n).all fun w ↦ !(frameNbr adj fr n u w) || decide (frameLCard fr n w ≤ 2))

/-- Combined bit-level check for `SafePostRule G S L u`. -/
def safePostRuleBits (adj fr : List Bool) (n u : ℕ) : Bool :=
  isPureColorBits adj fr n u || isLowDegLeTwoRuleBits adj fr n u ||
    isDegOneHighSlackRuleBits adj fr n u || isFalseTwinRuleBits adj fr n u

lemma isPureColorBits_def (adj fr : List Bool) (n u : ℕ) :
    isPureColorBits adj fr n u =
      (List.range 3).any fun c ↦
        frameL fr n u c &&
          (List.range n).all fun w ↦ !(frameNbr adj fr n u w) || !(frameL fr n w c) := by
  rfl

lemma isLowDegLeTwoRuleBits_def (adj fr : List Bool) (n u : ℕ) :
    isLowDegLeTwoRuleBits adj fr n u =
      (decide (2 ≤ frameLCard fr n u) && decide (frameDeg adj fr n u ≤ 1) &&
        (List.range n).all fun w ↦
          !(frameNbr adj fr n u w) || decide (frameLCard fr n w ≤ 2)) := by
  rfl

lemma isDegOneHighSlackRuleBits_def (adj fr : List Bool) (n u : ℕ) :
    isDegOneHighSlackRuleBits adj fr n u =
      (decide (2 ≤ frameLCard fr n u) && decide (frameDeg adj fr n u = 1) &&
        (List.range n).any fun p ↦
          frameNbr adj fr n u p &&
            (decide (7 ≤ frameDeg adj fr n p) ||
              decide (4 ≤ frameNbrsLe2Count adj fr n p))) := by
  rfl

lemma isFalseTwinRuleBits_def (adj fr : List Bool) (n u : ℕ) :
    isFalseTwinRuleBits adj fr n u =
      (List.range n).any fun u₁ ↦
        frameS fr u₁ && decide (u₁ ≠ u) &&
          ((List.range 3).all fun c ↦ !(frameL fr n u₁ c) || frameL fr n u c) &&
          ((List.range n).all fun w ↦ !(frameNbr adj fr n u w) || frameNbr adj fr n u₁ w) &&
          ((List.range n).all fun w ↦
            !(frameNbr adj fr n u w) || decide (frameLCard fr n w ≤ 2)) := by
  rfl

lemma safePostRuleBits_def (adj fr : List Bool) (n u : ℕ) :
    safePostRuleBits adj fr n u =
      (isPureColorBits adj fr n u || isLowDegLeTwoRuleBits adj fr n u ||
        isDegOneHighSlackRuleBits adj fr n u || isFalseTwinRuleBits adj fr n u) := by
  rfl

theorem isPureColorBits_eq_true_iff {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (u : Fin n) :
    isPureColorBits adj fr n u.1 = true ↔ IsPureColorVertex G S L u := by
  rw [isPureColorVertex_def]
  simp only [isPureColorBits, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨c, hc, hLc, hall⟩
    let c' : Fin 3 := ⟨c, hc⟩
    refine ⟨c', ?_, fun w hw hcw ↦ ?_⟩
    · rw [hfr.frameL_eq u c', decide_eq_true_eq] at hLc; exact hLc
    · rcases hall w.1 w.2 with hnot | hnot
      · rw [frameNbr_eq hadj hfr u w] at hnot; simp [hw] at hnot
      · rw [hfr.frameL_eq w c'] at hnot; simp [hcw] at hnot
  · rintro ⟨c, hcL, hcN⟩
    refine ⟨c.1, c.2, ?_, fun w hw ↦ ?_⟩
    · rw [hfr.frameL_eq u c, decide_eq_true_eq]; exact hcL
    · let w' : Fin n := ⟨w, hw⟩
      by_cases hwN : w' ∈ subNeighbors G S u
      · right; rw [hfr.frameL_eq w' c, decide_eq_false_iff_not]; exact hcN w' hwN
      · left; rw [frameNbr_eq hadj hfr u w', decide_eq_false_iff_not]; exact hwN

theorem isLowDegLeTwoRuleBits_eq_true_iff {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (u : Fin n) :
    isLowDegLeTwoRuleBits adj fr n u.1 = true ↔ IsLowDegLeTwoRule G S L u := by
  rw [isLowDegLeTwoRule_def]
  simp only [isLowDegLeTwoRuleBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', frameLCard_eq hfr u,
    frameDeg_eq hadj hfr u]
  constructor
  · rintro ⟨⟨hLu, hdeg⟩, hall⟩
    refine ⟨hLu, hdeg, fun w hw ↦ ?_⟩
    rcases hall w.1 w.2 with hnot | hle
    · rw [frameNbr_eq hadj hfr u w] at hnot; simp [hw] at hnot
    · simpa [frameLCard_eq hfr w] using hle
  · rintro ⟨hLu, hdeg, hN2⟩
    refine ⟨⟨hLu, hdeg⟩, fun w hw ↦ ?_⟩
    let w' : Fin n := ⟨w, hw⟩
    by_cases hwN : w' ∈ subNeighbors G S u
    · right; rw [frameLCard_eq hfr w']; exact hN2 w' hwN
    · left; rw [frameNbr_eq hadj hfr u w', decide_eq_false_iff_not]; exact hwN

theorem isDegOneHighSlackRuleBits_eq_true_iff {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (u : Fin n) :
    isDegOneHighSlackRuleBits adj fr n u.1 = true ↔ IsDegOneHighSlackRule G S L u := by
  classical
  rw [isDegOneHighSlackRule_def]
  simp only [isDegOneHighSlackRuleBits, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, Bool.or_eq_true, frameLCard_eq hfr u, frameDeg_eq hadj hfr u]
  constructor
  · rintro ⟨⟨hLu, hdeg1⟩, p, hp, hpN, hslack⟩
    let p' : Fin n := ⟨p, hp⟩
    rw [frameNbr_eq hadj hfr u p', decide_eq_true_eq] at hpN
    rcases Finset.card_eq_one.mp hdeg1 with ⟨q, hq⟩
    have hpq : p' = q := Finset.mem_singleton.mp (hq ▸ hpN)
    refine ⟨hLu, p', by rw [← hpq] at hq; convert hq, ?_⟩
    rcases hslack with h7 | h4
    · left; rwa [← frameDeg_eq hadj hfr p']
    · right; rwa [← frameNbrsLe2Count_eq hadj hfr p']
  · rintro ⟨hLu, p, hNu, hslack⟩
    have hdeg1 : (subNeighbors G S u).card = 1 := by
      have : subNeighbors G S u = {p} := by convert hNu
      simp [this]
    have hpN : p ∈ subNeighbors G S u := by
      have : subNeighbors G S u = {p} := by convert hNu
      rw [this]; exact Finset.mem_singleton_self p
    refine ⟨⟨hLu, hdeg1⟩, p.1, p.2, ?_, ?_⟩
    · rw [frameNbr_eq hadj hfr u p, decide_eq_true_eq]; exact hpN
    · rcases hslack with h7 | h4
      · left; rwa [frameDeg_eq hadj hfr p]
      · right; rwa [frameNbrsLe2Count_eq hadj hfr p]

theorem isFalseTwinRuleBits_eq_true_iff {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (u : Fin n) :
    isFalseTwinRuleBits adj fr n u.1 = true ↔ IsFalseTwinRule G S L u := by
  rw [isFalseTwinRule_def]
  simp only [isFalseTwinRuleBits, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨u₁, hu₁, ⟨⟨⟨hu₁S, hne⟩, hLsub⟩, hNsub⟩, hN2⟩
    let u₁' : Fin n := ⟨u₁, hu₁⟩
    refine ⟨u₁', ?_, fun h ↦ hne (congrArg Fin.val h), fun c hc ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [hfr.frameS_eq u₁', decide_eq_true_eq] at hu₁S; exact hu₁S
    · rcases hLsub c.1 c.2 with hnot | hmem
      · rw [hfr.frameL_eq u₁' c] at hnot; simp [hc] at hnot
      · rw [hfr.frameL_eq u c, decide_eq_true_eq] at hmem; exact hmem
    · rcases hNsub w.1 w.2 with hnot | hmem
      · rw [frameNbr_eq hadj hfr u w] at hnot; simp [hw] at hnot
      · rw [frameNbr_eq hadj hfr u₁' w, decide_eq_true_eq] at hmem; exact hmem
    · rcases hN2 w.1 w.2 with hnot | hle
      · rw [frameNbr_eq hadj hfr u w] at hnot; simp [hw] at hnot
      · simpa [frameLCard_eq hfr w] using hle
  · rintro ⟨u₁, hu₁S, hne, hLsub, hNsub, hN2⟩
    refine ⟨u₁.1, u₁.2, ⟨⟨⟨?_, fun h ↦ hne (Fin.ext h)⟩, fun c hc ↦ ?_⟩, fun w hw ↦ ?_⟩,
      fun w hw ↦ ?_⟩
    · rw [hfr.frameS_eq u₁, decide_eq_true_eq]; exact hu₁S
    · let c' : Fin 3 := ⟨c, hc⟩
      by_cases hc1 : c' ∈ L u₁
      · right; rw [hfr.frameL_eq u c', decide_eq_true_eq]; exact hLsub hc1
      · left; rw [hfr.frameL_eq u₁ c', decide_eq_false_iff_not]; exact hc1
    · let w' : Fin n := ⟨w, hw⟩
      by_cases hwN : w' ∈ subNeighbors G S u
      · right; rw [frameNbr_eq hadj hfr u₁ w', decide_eq_true_eq]; exact hNsub hwN
      · left; rw [frameNbr_eq hadj hfr u w', decide_eq_false_iff_not]; exact hwN
    · let w' : Fin n := ⟨w, hw⟩
      by_cases hwN : w' ∈ subNeighbors G S u
      · right; rw [frameLCard_eq hfr w']; exact hN2 w' hwN
      · left; rw [frameNbr_eq hadj hfr u w', decide_eq_false_iff_not]; exact hwN

theorem safePostRuleBits_eq_true_iff {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (u : Fin n) :
    safePostRuleBits adj fr n u.1 = true ↔ SafePostRule G S L u := by
  rw [safePostRule_def, safePostRuleBits]
  simp only [Bool.or_eq_true, isPureColorBits_eq_true_iff hadj hfr u,
    isLowDegLeTwoRuleBits_eq_true_iff hadj hfr u,
    isDegOneHighSlackRuleBits_eq_true_iff hadj hfr u,
    isFalseTwinRuleBits_eq_true_iff hadj hfr u, or_assoc]

/-- Bit-level single step of `postSimplifyFin`. -/
def postStepBits (adj : List Bool) (n : ℕ) (fr : List Bool) : List Bool :=
  let fr1 := unitCloseBits adj n fr
  if !(fr1.getD 0 false) then fr1
  else
    let u := firstIdx n fun v ↦ frameS fr1 v && safePostRuleBits adj fr1 n v
    if u < n then
      mkFrameBits true n (fun x ↦ frameS fr1 x && decide (x ≠ u)) (fun x d ↦ frameL fr1 n x d)
    else fr1

/-- Bit-level post-simplifier iterating `postStepBits` `n` times. -/
def postSimplifyBits (adj : List Bool) (n : ℕ) (fr : List Bool) : List Bool :=
  (postStepBits adj n)^[n] fr

lemma postStepBits_def (adj : List Bool) (n : ℕ) (fr : List Bool) :
    postStepBits adj n fr =
      let fr1 := unitCloseBits adj n fr
      if !(fr1.getD 0 false) then fr1
      else
        let u := firstIdx n fun v ↦ frameS fr1 v && safePostRuleBits adj fr1 n v
        if u < n then
          mkFrameBits true n
            (fun x ↦ frameS fr1 x && decide (x ≠ u)) (fun x d ↦ frameL fr1 n x d)
        else fr1 := by
  rfl

lemma postSimplifyBits_def (adj : List Bool) (n : ℕ) (fr : List Bool) :
    postSimplifyBits adj n fr = (postStepBits adj n)^[n] fr := by
  rfl

theorem postStepBits_none {n : ℕ} (adj : List Bool) {fr : List Bool}
    (hfr : FrameBitsRel (n := n) none fr) :
    postStepBits adj n fr = fr := by
  dsimp only [postStepBits]
  rw [unitCloseBits, unitCloseBits_none adj n hfr, hfr.getD_zero_none]
  rfl

private lemma postSimplifyBits_none {n : ℕ} (adj : List Bool) (k : ℕ) {fr : List Bool}
    (hfr : FrameBitsRel (n := n) none fr) :
    (postStepBits adj n)^[k] fr = fr := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, postStepBits_none adj hfr, ih]

private lemma postSimplifyBits_aux {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) :
    ∀ (m : ℕ) (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) (fr : List Bool),
      S.card ≤ m → FrameBitsRel (some (S, L)) fr →
      FrameBitsRel (postSimplifyFin G S L) ((postStepBits adj n)^[m] fr) := by
  intro m
  induction m with
  | zero =>
    intro S L fr hcard hfr
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hS
    have huc : unitCloseFin G ∅ L = some (∅, L) := unitCloseFin_of_normal (by simp)
    have hfind : (List.finRange n).find? (fun u ↦
        @decide (u ∈ (∅ : Finset (Fin n)) ∧ SafePostRule G ∅ L u)
          (Classical.propDecidable _)) = none := by
      rw [List.find?_eq_none]; intro u _ hu; simp at hu
    rw [postSimplifyFin_eq_some_of_find_none G ∅ L huc hfind, Function.iterate_zero_apply]
    exact hfr
  | succ m ih =>
    intro S L fr hcard hfr
    have hucBits := unitCloseBits_spec hadj S L hfr
    rw [Function.iterate_succ_apply]
    cases huc : unitCloseFin G S L with
    | none =>
      rw [huc] at hucBits
      have hstep : postStepBits adj n fr = unitCloseBits adj n fr := by
        dsimp only [postStepBits]
        rw [hucBits.getD_zero_none]
        rfl
      rw [postSimplifyFin_eq_none_of_unitCloseFin_none G S L huc, hstep,
        postSimplifyBits_none adj m hucBits]
      exact hucBits
    | some p =>
      rcases p with ⟨S₁, L₁⟩
      rw [huc] at hucBits
      let fr₁ := unitCloseBits adj n fr
      let postBitPred : ℕ → Bool := fun v ↦
        frameS fr₁ v && safePostRuleBits adj fr₁ n v
      let postPred : Fin n → Bool := fun u ↦
        @decide (u ∈ S₁ ∧ SafePostRule G S₁ L₁ u) (Classical.propDecidable _)
      have hfind_eq : (List.finRange n).find? postPred =
          if h : firstIdx n postBitPred < n then some ⟨firstIdx n postBitPred, h⟩ else none := by
        refine find?_finRange_eq_firstIdx postPred postBitPred fun v ↦ ?_
        dsimp only [postPred, postBitPred]
        rw [hucBits.frameS_eq v]
        by_cases hv : v ∈ S₁
        · have hvT : @decide (v ∈ S₁ ∧ SafePostRule G S₁ L₁ v) (Classical.propDecidable _) =
              @decide (SafePostRule G S₁ L₁ v) (Classical.propDecidable _) := by
            classical simp [hv]
          rw [decide_eq_true hv, Bool.true_and]
          by_cases hs : SafePostRule G S₁ L₁ v
          · have hsafeT : safePostRuleBits adj fr₁ n v.1 = true :=
              (safePostRuleBits_eq_true_iff hadj hucBits v).mpr hs
            have hdecT : @decide (v ∈ S₁ ∧ SafePostRule G S₁ L₁ v)
                (Classical.propDecidable _) = true := by
              classical simp [hv, hs]
            rw [hdecT, hsafeT]
          · have hsafeF : safePostRuleBits adj fr₁ n v.1 = false :=
              Bool.eq_false_iff.mpr fun h ↦ hs ((safePostRuleBits_eq_true_iff hadj hucBits v).mp h)
            have hdecF : @decide (v ∈ S₁ ∧ SafePostRule G S₁ L₁ v)
                (Classical.propDecidable _) = false := by
              classical simp [hv, hs]
            rw [hdecF, hsafeF]
        · have hdecF : @decide (v ∈ S₁ ∧ SafePostRule G S₁ L₁ v)
              (Classical.propDecidable _) = false := by
            classical simp [hv]
          rw [hdecF, decide_eq_false hv, Bool.false_and]
      cases hpfind : (List.finRange n).find? postPred with
      | none =>
        have hNotLt : ¬ firstIdx n postBitPred < n := by
          rw [hpfind] at hfind_eq
          by_cases hlt : firstIdx n postBitPred < n
          · simp [hlt] at hfind_eq
          · exact hlt
        have hfr₁0 : fr₁.getD 0 false = true := hucBits.getD_zero_some
        have hstep : postStepBits adj n fr = fr₁ := by
          dsimp only [postStepBits]
          change (if !(fr₁.getD 0 false) then fr₁ else
            if firstIdx n postBitPred < n then _ else fr₁) = fr₁
          simp only [hfr₁0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNotLt]
        have hucSpec := unitCloseFin_spec G S L
        rw [huc] at hucSpec
        have hnorm₁ : ∀ x ∈ S₁, 2 ≤ (L₁ x).card := hucSpec.2.2.2.2.1
        have huc_fix : unitCloseFin G S₁ L₁ = some (S₁, L₁) := unitCloseFin_of_normal hnorm₁
        have hSelf : unitCloseBits adj n fr₁ = fr₁ := by
          have hn : unitStepBits adj n fr₁ = fr₁ := by
            have hEm : ((List.range n).any fun z ↦
                frameS fr₁ z && !((List.range 3).any fun c ↦ frameL fr₁ n z c)) = false := by
              rw [Bool.eq_false_iff]; intro hany
              rcases List.any_eq_true.mp hany with ⟨z, hz, hboth⟩
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hboth
              let z' : Fin n := ⟨z, List.mem_range.mp hz⟩
              have hzS' : z' ∈ S₁ := by
                have hz1 : frameS fr₁ z'.1 = true := hboth.1
                rw [hucBits.frameS_eq z', decide_eq_true_eq] at hz1
                exact hz1
              have h2 := hnorm₁ z' hzS'
              have hpos : 0 < (L₁ z').card := by omega
              rcases Finset.card_pos.mp hpos with ⟨c, hc⟩
              have hLzc : frameL fr₁ n z c.1 = true := by
                rw [hucBits.frameL_eq z' c]; simpa using hc
              have hany2 : (List.range 3).any (fun d ↦ frameL fr₁ n z d) = true :=
                List.any_eq_true.mpr ⟨c.1, List.mem_range.mpr c.2, hLzc⟩
              rw [hany2] at hboth; cases hboth.2
            have hNoUnit : ¬ firstIdx n (fun v ↦ frameS fr₁ v &&
                decide (frameLCard fr₁ n v = 1)) < n := by
              rw [firstIdx_lt_iff]; rintro ⟨v, hv, hboth⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
              let v' : Fin n := ⟨v, hv⟩
              have hvS' : v' ∈ S₁ := by
                have hv1 : frameS fr₁ v'.1 = true := hboth.1
                rw [hucBits.frameS_eq v', decide_eq_true_eq] at hv1
                exact hv1
              have := hnorm₁ v' hvS'
              rw [frameLCard_eq hucBits v'] at hboth
              omega
            dsimp only [unitStepBits]
            simp only [hfr₁0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEm, hNoUnit]
          have hiter : ∀ k, (unitStepBits adj n)^[k] fr₁ = fr₁ := fun k ↦ by
            induction k with
            | zero => rfl
            | succ k ihk => rw [Function.iterate_succ_apply, hn, ihk]
          exact hiter n
        have hfix_step : postStepBits adj n fr₁ = fr₁ := by
          dsimp only [postStepBits]
          rw [hSelf]
          change (if !(fr₁.getD 0 false) then fr₁ else
            if firstIdx n postBitPred < n then _ else fr₁) = fr₁
          simp only [hfr₁0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNotLt]
        have hfix : ∀ k, (postStepBits adj n)^[k] fr₁ = fr₁ := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply, hfix_step, ihk]
        rw [postSimplifyFin_eq_some_of_find_none G S L huc hpfind, hstep, hfix m]
        exact hucBits
      | some u =>
        have hLt : firstIdx n postBitPred < n := by
          rw [hpfind] at hfind_eq
          by_cases hlt : firstIdx n postBitPred < n
          · exact hlt
          · simp [hlt] at hfind_eq
        have hu_idx : u = ⟨firstIdx n postBitPred, hLt⟩ := by
          simp only [hLt, ↓reduceDIte] at hfind_eq
          rw [hpfind, Option.some.injEq] at hfind_eq
          exact hfind_eq
        have hu_val : u.1 = firstIdx n postBitPred := congrArg Fin.val hu_idx
        have huMem : u ∈ S₁ := by
          have hs := List.find?_some (p := postPred) hpfind
          dsimp only [postPred] at hs
          exact (@of_decide_eq_true _ (Classical.propDecidable _) hs).1
        let fr' := mkFrameBits true n
          (fun x ↦ frameS fr₁ x && decide (x ≠ u.1))
          (fun x d ↦ frameL fr₁ n x d)
        have hfr₁0 : fr₁.getD 0 false = true := hucBits.getD_zero_some
        have hstep : postStepBits adj n fr = fr' := by
          dsimp only [postStepBits]
          change (if !(fr₁.getD 0 false) then fr₁ else
            if firstIdx n postBitPred < n then
              mkFrameBits true n (fun x ↦ frameS fr₁ x && decide (x ≠ firstIdx n postBitPred))
                (fun x d ↦ frameL fr₁ n x d)
            else fr₁) = fr'
          simp only [hfr₁0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLt, fr']
          rw [← hu_val]
        have hfr' : FrameBitsRel (some (S₁.erase u, L₁)) fr' := by
          refine FrameBitsRel.of_some (length_mkFrameBits _ _ _ _)
            (getD_mkFrameBits_zero _ _ _ _) (fun x ↦ ?_) (fun x d ↦ ?_)
          · rw [getD_mkFrameBits_S _ _ _ _ x.2, hucBits.frameS_eq x]
            by_cases hxu : x = u
            · subst hxu; simp
            · have hxval : x.1 ≠ u.1 := fun h ↦ hxu (Fin.ext h)
              simp [hxu, hxval]
          · rw [getD_mkFrameBits_L _ _ _ _ x.2 d.2]
            exact hucBits.frameL_eq x d
        have hucSpec := unitCloseFin_spec G S L
        rw [huc] at hucSpec
        have hcard' : (S₁.erase u).card ≤ m := by
          have h1 := Finset.card_erase_lt_of_mem huMem
          have h2 := Finset.card_le_card hucSpec.2.1
          omega
        rw [postSimplifyFin_step G S L huc hpfind, hstep]
        exact ih (S₁.erase u) L₁ fr' hcard' hfr'

theorem postSimplifyBits_spec {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3))
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) :
    FrameBitsRel (postSimplifyFin G S L) (postSimplifyBits adj n fr) :=
  postSimplifyBits_aux hadj n S L fr (by simpa using S.card_le_univ) hfr

end PostSimplifierBits

end Papers.arxiv_2104_06547
