module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.AtomicSumEvaluation
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Chronological Line Encoding of Radical Polynomial Calculus Proofs (§7.3 of `arXiv:2105.07531`)

This module encodes reversed `PCRadProof` derivations via `ChronLineData` and `chronLineAt`
(`exists_chronLineData`) and provides the pure-index coefficient congruence helper
`same_coeffs_f01` used in Theorem `the:prop_soundness_PCrad`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_07531


open MvPolynomial

section PropSoundnessPCRad

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Rule code and premise indices witnessing the `r`-th chronological line of a `PCRadProof`. -/
structure ChronLineData (d : ℕ) (s_m : ℕ) (S_m : ℕ → MvPolynomial ℕ R)
    (line : ℕ → MvPolynomial ℕ R) (r : ℕ) where
  /-- Rule tag (`0` zero, `1` axiom, `2` linear combination, `3` variable mul, `4` radical). -/
  tag : ℕ
  /-- Initial axiom index when `tag = 1`. -/
  axIdx : ℕ
  /-- First premise line index. -/
  pred1 : ℕ
  /-- Second premise line index. -/
  pred2 : ℕ
  /-- First scalar coefficient when `tag = 2`. -/
  coeffA : R
  /-- Second scalar coefficient when `tag = 2`. -/
  coeffB : R
  /-- Variable index when `tag = 3`. -/
  varIdx : ℕ
  /-- Bound `tag < 5`. -/
  htag : tag < 5
  /-- Step correctness specification at chronological index `r`. -/
  hspec :
    (tag = 0 → line r = 0) ∧
    (tag = 1 → axIdx ≤ s_m ∧ line r = S_m axIdx) ∧
    (tag = 2 → pred1 < r ∧ pred2 < r ∧ line r = C coeffA * line pred1 + C coeffB * line pred2) ∧
    (tag = 3 → pred1 < r ∧ line r = X varIdx * line pred1 ∧ 1 ≤ d ∧
      (line pred1).totalDegree ≤ d - 1) ∧
    (tag = 4 → pred1 < r ∧ line pred1 = line r ^ 2 ∧ (line r).totalDegree ≤ d / 2)

/-- Chronological (`r`-th reversed) line of a `PCRadProof` list, padded by `0`. -/
@[expose] noncomputable def chronLineAt (ls : List (MvPolynomial ℕ R)) (r : ℕ) : MvPolynomial ℕ R :=
  if hr : r < ls.reverse.length then ls.reverse[r] else 0

omit [IsDomain R] in
theorem chronLineAt_eq_dite (ls : List (MvPolynomial ℕ R)) (r : ℕ) :
    chronLineAt ls r = if hr : r < ls.reverse.length then ls.reverse[r] else 0 := rfl

omit [IsDomain R] in
private theorem chronLineAt_cons_lt (p : MvPolynomial ℕ R) (tl : List (MvPolynomial ℕ R))
    {r : ℕ} (hr : r < tl.reverse.length) :
    chronLineAt (p :: tl) r = chronLineAt tl r := by
  have hr' : r < (tl.reverse ++ [p]).length := by
    rw [List.length_append, List.length_singleton]; omega
  dsimp only [chronLineAt]
  simp only [List.reverse_cons, dite_eq_left hr', dite_eq_left hr, List.getElem_append_left hr]

omit [IsDomain R] in
private theorem chronLineAt_cons_last (p : MvPolynomial ℕ R) (tl : List (MvPolynomial ℕ R)) :
    chronLineAt (p :: tl) tl.reverse.length = p := by
  have hr' : tl.reverse.length < (tl.reverse ++ [p]).length := by
    rw [List.length_append, List.length_singleton]; omega
  dsimp only [chronLineAt]
  simp only [List.reverse_cons, dite_eq_left hr', List.getElem_append_right le_rfl, Nat.sub_self,
    List.getElem_cons_zero]

theorem exists_chronLineData {d s_m : ℕ} {S_m : ℕ → MvPolynomial ℕ R}
    {ls : List (MvPolynomial ℕ R)}
    (hprf : PCRadProof { p | ∃ i ≤ s_m, p = S_m i } ls)
    (hdeg : proofDegree ls ≤ d) :
    ∀ r < ls.reverse.length, Nonempty (ChronLineData d s_m S_m (chronLineAt ls) r) := by
  induction hprf with
  | nil => intro r hr; simp at hr
  | @zero tl _ ih =>
    have hdeg_tl : proofDegree tl ≤ d := (le_max_right _ _).trans hdeg
    intro r hr
    rw [List.reverse_cons, List.length_append, List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · obtain ⟨D⟩ := ih hdeg_tl r hlt
      have heq_r := chronLineAt_cons_lt 0 tl hlt
      exact ⟨{
        tag := D.tag, axIdx := D.axIdx, pred1 := D.pred1, pred2 := D.pred2,
        coeffA := D.coeffA, coeffB := D.coeffB, varIdx := D.varIdx, htag := D.htag,
        hspec := by
          refine ⟨fun h ↦ heq_r.trans (D.hspec.1 h), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
            fun h ↦ ?_⟩
          · obtain ⟨h1, h2⟩ := D.hspec.2.1 h; exact ⟨h1, heq_r.trans h2⟩
          · obtain ⟨h1, h2, h3⟩ := D.hspec.2.2.1 h
            rw [heq_r, chronLineAt_cons_lt 0 tl (h1.trans hlt),
              chronLineAt_cons_lt 0 tl (h2.trans hlt)]
            exact ⟨h1, h2, h3⟩
          · obtain ⟨h1, h2, h3, h4⟩ := D.hspec.2.2.2.1 h
            rw [heq_r, chronLineAt_cons_lt 0 tl (h1.trans hlt)]
            exact ⟨h1, h2, h3, h4⟩
          · obtain ⟨h1, h2, h3⟩ := D.hspec.2.2.2.2 h
            rw [heq_r, chronLineAt_cons_lt 0 tl (h1.trans hlt)]
            exact ⟨h1, h2, h3⟩ }⟩
    · exact ⟨{
        tag := 0, axIdx := 0, pred1 := 0, pred2 := 0, coeffA := 0, coeffB := 0, varIdx := 0,
        htag := by decide,
        hspec := ⟨fun _ ↦ chronLineAt_cons_last 0 tl, by simp, by simp, by simp, by simp⟩ }⟩
  | @ax tl p _ hp ih =>
    have hdeg_tl : proofDegree tl ≤ d := (le_max_right _ _).trans hdeg
    intro r hr
    rw [List.reverse_cons, List.length_append, List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · obtain ⟨D⟩ := ih hdeg_tl r hlt
      have heq_r := chronLineAt_cons_lt p tl hlt
      exact ⟨{
        tag := D.tag, axIdx := D.axIdx, pred1 := D.pred1, pred2 := D.pred2,
        coeffA := D.coeffA, coeffB := D.coeffB, varIdx := D.varIdx, htag := D.htag,
        hspec := by
          refine ⟨fun h ↦ heq_r.trans (D.hspec.1 h), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
            fun h ↦ ?_⟩
          · obtain ⟨h1, h2⟩ := D.hspec.2.1 h; exact ⟨h1, heq_r.trans h2⟩
          · obtain ⟨h1, h2, h3⟩ := D.hspec.2.2.1 h
            rw [heq_r, chronLineAt_cons_lt p tl (h1.trans hlt),
              chronLineAt_cons_lt p tl (h2.trans hlt)]
            exact ⟨h1, h2, h3⟩
          · obtain ⟨h1, h2, h3, h4⟩ := D.hspec.2.2.2.1 h
            rw [heq_r, chronLineAt_cons_lt p tl (h1.trans hlt)]
            exact ⟨h1, h2, h3, h4⟩
          · obtain ⟨h1, h2, h3⟩ := D.hspec.2.2.2.2 h
            rw [heq_r, chronLineAt_cons_lt p tl (h1.trans hlt)]
            exact ⟨h1, h2, h3⟩ }⟩
    · obtain ⟨i₀, hi₀, hp_eq⟩ := hp
      exact ⟨{
        tag := 1, axIdx := i₀, pred1 := 0, pred2 := 0, coeffA := 0, coeffB := 0, varIdx := 0,
        htag := by decide,
        hspec := ⟨by simp, fun _ ↦ ⟨hi₀, (chronLineAt_cons_last p tl).trans hp_eq⟩,
          by simp, by simp, by simp⟩ }⟩
  | @add tl p₁ p₂ a b _ hp₁ hp₂ ih =>
    have hdeg_tl : proofDegree tl ≤ d := (le_max_right _ _).trans hdeg
    intro r hr
    rw [List.reverse_cons, List.length_append, List.length_singleton] at hr
    let hd := C a * p₁ + C b * p₂
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · obtain ⟨D⟩ := ih hdeg_tl r hlt
      have heq_r := chronLineAt_cons_lt hd tl hlt
      exact ⟨{
        tag := D.tag, axIdx := D.axIdx, pred1 := D.pred1, pred2 := D.pred2,
        coeffA := D.coeffA, coeffB := D.coeffB, varIdx := D.varIdx, htag := D.htag,
        hspec := by
          refine ⟨fun h ↦ heq_r.trans (D.hspec.1 h), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
            fun h ↦ ?_⟩
          · obtain ⟨h1, h2⟩ := D.hspec.2.1 h; exact ⟨h1, heq_r.trans h2⟩
          · obtain ⟨h1, h2, h3⟩ := D.hspec.2.2.1 h
            rw [heq_r, chronLineAt_cons_lt hd tl (h1.trans hlt),
              chronLineAt_cons_lt hd tl (h2.trans hlt)]
            exact ⟨h1, h2, h3⟩
          · obtain ⟨h1, h2, h3, h4⟩ := D.hspec.2.2.2.1 h
            rw [heq_r, chronLineAt_cons_lt hd tl (h1.trans hlt)]
            exact ⟨h1, h2, h3, h4⟩
          · obtain ⟨h1, h2, h3⟩ := D.hspec.2.2.2.2 h
            rw [heq_r, chronLineAt_cons_lt hd tl (h1.trans hlt)]
            exact ⟨h1, h2, h3⟩ }⟩
    · obtain ⟨i₁, hi₁, eq₁⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hp₁)
      obtain ⟨i₂, hi₂, eq₂⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hp₂)
      have hc₁ : chronLineAt (hd :: tl) i₁ = p₁ := by
        rw [chronLineAt_cons_lt hd tl hi₁, chronLineAt, dite_eq_left hi₁, eq₁]
      have hc₂ : chronLineAt (hd :: tl) i₂ = p₂ := by
        rw [chronLineAt_cons_lt hd tl hi₂, chronLineAt, dite_eq_left hi₂, eq₂]
      exact ⟨{
        tag := 2, axIdx := 0, pred1 := i₁, pred2 := i₂, coeffA := a, coeffB := b, varIdx := 0,
        htag := by decide,
        hspec := ⟨by simp, by simp,
          fun _ ↦ ⟨hi₁, hi₂, by rw [chronLineAt_cons_last hd tl, hc₁, hc₂]⟩,
          by simp, by simp⟩ }⟩
  | @mulVar tl p₁ v _ hp₁ ih =>
    have hdeg_tl : proofDegree tl ≤ d := (le_max_right _ _).trans hdeg
    have hhd_deg : (X v * p₁).totalDegree ≤ d := (le_max_left _ _).trans hdeg
    intro r hr
    rw [List.reverse_cons, List.length_append, List.length_singleton] at hr
    let hd := X v * p₁
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · obtain ⟨D⟩ := ih hdeg_tl r hlt
      have heq_r := chronLineAt_cons_lt hd tl hlt
      exact ⟨{
        tag := D.tag, axIdx := D.axIdx, pred1 := D.pred1, pred2 := D.pred2,
        coeffA := D.coeffA, coeffB := D.coeffB, varIdx := D.varIdx, htag := D.htag,
        hspec := by
          refine ⟨fun h ↦ heq_r.trans (D.hspec.1 h), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
            fun h ↦ ?_⟩
          · obtain ⟨h1, h2⟩ := D.hspec.2.1 h; exact ⟨h1, heq_r.trans h2⟩
          · obtain ⟨h1, h2, h3⟩ := D.hspec.2.2.1 h
            rw [heq_r, chronLineAt_cons_lt hd tl (h1.trans hlt),
              chronLineAt_cons_lt hd tl (h2.trans hlt)]
            exact ⟨h1, h2, h3⟩
          · obtain ⟨h1, h2, h3, h4⟩ := D.hspec.2.2.2.1 h
            rw [heq_r, chronLineAt_cons_lt hd tl (h1.trans hlt)]
            exact ⟨h1, h2, h3, h4⟩
          · obtain ⟨h1, h2, h3⟩ := D.hspec.2.2.2.2 h
            rw [heq_r, chronLineAt_cons_lt hd tl (h1.trans hlt)]
            exact ⟨h1, h2, h3⟩ }⟩
    · by_cases hhd0 : hd = 0
      · exact ⟨{
          tag := 0, axIdx := 0, pred1 := 0, pred2 := 0, coeffA := 0, coeffB := 0, varIdx := 0,
          htag := by decide,
          hspec := ⟨fun _ ↦ (chronLineAt_cons_last hd tl).trans hhd0,
            by simp, by simp, by simp, by simp⟩ }⟩
      · obtain ⟨i₁, hi₁, eq₁⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hp₁)
        have hc₁ : chronLineAt (hd :: tl) i₁ = p₁ := by
          rw [chronLineAt_cons_lt hd tl hi₁, chronLineAt, dite_eq_left hi₁, eq₁]
        have hXv_ne : (X v : MvPolynomial ℕ R) ≠ 0 := fun h ↦ hhd0 (by dsimp [hd]; rw [h,
          zero_mul])
        have hp₁_ne : p₁ ≠ 0 := fun h ↦ hhd0 (by dsimp [hd]; rw [h, mul_zero])
        have hX_deg : 1 ≤ (X v : MvPolynomial ℕ R).totalDegree := by
          have hm : Finsupp.single v 1 ∈ (X v : MvPolynomial ℕ R).support :=
            mem_support_iff.mpr (by rw [coeff_X_same]; exact one_ne_zero)
          have hle := le_totalDegree hm
          rwa [Finsupp.sum_single_index rfl] at hle
        have hsum_deg : (X v : MvPolynomial ℕ R).totalDegree + p₁.totalDegree ≤ d := by
          rwa [← totalDegree_mul_of_isDomain hXv_ne hp₁_ne]
        exact ⟨{
          tag := 3, axIdx := 0, pred1 := i₁, pred2 := 0, coeffA := 0, coeffB := 0, varIdx := v,
          htag := by decide,
          hspec := ⟨by simp, by simp, by simp,
            fun _ ↦ ⟨hi₁, by rw [chronLineAt_cons_last hd tl, hc₁], by omega,
              by rw [hc₁]; omega⟩, by simp⟩ }⟩
  | @rad tl p _ hp2 ih =>
    have hdeg_tl : proofDegree tl ≤ d := (le_max_right _ _).trans hdeg
    intro r hr
    rw [List.reverse_cons, List.length_append, List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · obtain ⟨D⟩ := ih hdeg_tl r hlt
      have heq_r := chronLineAt_cons_lt p tl hlt
      exact ⟨{
        tag := D.tag, axIdx := D.axIdx, pred1 := D.pred1, pred2 := D.pred2,
        coeffA := D.coeffA, coeffB := D.coeffB, varIdx := D.varIdx, htag := D.htag,
        hspec := by
          refine ⟨fun h ↦ heq_r.trans (D.hspec.1 h), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
            fun h ↦ ?_⟩
          · obtain ⟨h1, h2⟩ := D.hspec.2.1 h; exact ⟨h1, heq_r.trans h2⟩
          · obtain ⟨h1, h2, h3⟩ := D.hspec.2.2.1 h
            rw [heq_r, chronLineAt_cons_lt p tl (h1.trans hlt),
              chronLineAt_cons_lt p tl (h2.trans hlt)]
            exact ⟨h1, h2, h3⟩
          · obtain ⟨h1, h2, h3, h4⟩ := D.hspec.2.2.2.1 h
            rw [heq_r, chronLineAt_cons_lt p tl (h1.trans hlt)]
            exact ⟨h1, h2, h3, h4⟩
          · obtain ⟨h1, h2, h3⟩ := D.hspec.2.2.2.2 h
            rw [heq_r, chronLineAt_cons_lt p tl (h1.trans hlt)]
            exact ⟨h1, h2, h3⟩ }⟩
    · by_cases hp0 : p = 0
      · exact ⟨{
          tag := 0, axIdx := 0, pred1 := 0, pred2 := 0, coeffA := 0, coeffB := 0, varIdx := 0,
          htag := by decide,
          hspec := ⟨fun _ ↦ (chronLineAt_cons_last p tl).trans hp0,
            by simp, by simp, by simp, by simp⟩ }⟩
      · obtain ⟨i₁, hi₁, eq₁⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hp2)
        have hc₁ : chronLineAt (p :: tl) i₁ = p ^ 2 := by
          rw [chronLineAt_cons_lt p tl hi₁, chronLineAt, dite_eq_left hi₁, eq₁]
        have hp2_deg : (p ^ 2).totalDegree ≤ d := (proofDegree_le_iff.mp hdeg_tl) _ hp2
        have h2p : p.totalDegree + p.totalDegree ≤ d := by
          have hsq : p ^ 2 = p * p := sq p
          rwa [hsq, totalDegree_mul_of_isDomain hp0 hp0] at hp2_deg
        exact ⟨{
          tag := 4, axIdx := 0, pred1 := i₁, pred2 := 0, coeffA := 0, coeffB := 0, varIdx := 0,
          htag := by decide,
          hspec := ⟨by simp, by simp, by simp, by simp,
            fun _ ↦ ⟨hi₁, by rw [chronLineAt_cons_last p tl, hc₁],
              by rw [chronLineAt_cons_last p tl]; omega⟩⟩ }⟩

omit [IsDomain R] in
/-- Pure-index hypothesis wrapper around `lm_eval_same_coeffs` at `![.fvar 0, .fvar 1]`. -/
theorem same_coeffs_f01 {Δ : List (Formula R)} (hΔ : ∀ ψ ∈ Δ, ψ.IsLC)
    {H : Formula R} (hH : TPCCtx R Δ H) (hpure : H.isPureIndex = true) (hfr : H.freeRingVars = ∅)
    (d₁ d₂ : ℕ) (P Q : (Fin 2 → ℕ) → MvPolynomial ℕ R)
    (hP : ∀ w, (P w).totalDegree ≤ d₁) (hQ : ∀ w, (Q w).totalDegree ≤ d₂)
    (heq : ∀ (A : ℕ → R) (α : Assignment R),
      SatisfiesStd A α H → P ![α.ind 0, α.ind 1] = Q ![α.ind 0, α.ind 1]) :
    TPCCtx R Δ
      (.eqRing (polyFamilyEvalTerm d₁ P ![.fvar 0, .fvar 1])
        (polyFamilyEvalTerm d₂ Q ![.fvar 0, .fvar 1])) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hf01_lc : ∀ q : Fin 2, (![IndTerm.fvar 0, .fvar 1] q).IsLC := fun q ↦ by
    fin_cases q <;> trivial
  have hMax_lc : (IndTerm.app 2
      (fun v ↦ max (polyIdxBound (P v)) (polyIdxBound (Q v))) ![.fvar 0, .fvar 1]).IsLC := hf01_lc
  refine lm_eval_same_coeffs hΔ d₁ d₂ P Q hP hQ hf01_lc fun j ↦ ?_
  let Δj := (Formula.ltInd (R := R) (.fvar j) (.app 2
    (fun v ↦ max (polyIdxBound (P v)) (polyIdxBound (Q v))) ![.fvar 0, .fvar 1])) :: Δ
  have hΔj : ∀ ψ ∈ Δj, ψ.IsLC := List.forall_mem_cons.mpr
    ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMax_lc, hΔ⟩
  have himp : TPCCtx R Δj
      (H.imp
        (.eqRing
          (.app 3 (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last 2))))
            (Fin.snoc ![.fvar 0, .fvar 1] (.fvar j)))
          (.app 3 (fun w ↦ (Q (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last 2))))
            (Fin.snoc ![.fvar 0, .fvar 1] (.fvar j))))) := by
    refine tpcCtx_of_pureIndex_valid hΔj
      ⟨hH.2.1, ⟨snoc_isLCAt hf01_lc trivial, snoc_isLCAt hf01_lc trivial⟩⟩
      (by
        dsimp only [Formula.imp_eq_not_or, Formula.not, Formula.or, Formula.isPureIndex_eqInd,
          Formula.isPureIndex_eqRing, Formula.isPureIndex_not, Formula.isPureIndex_or,
          Formula.isPureIndex_and, Formula.isPureIndex_forallInd, Formula.isPureIndex_existsInd,
          Formula.isPureIndex_forallRing, Formula.isPureIndex_existsRing,
          RingTerm.isPureIndex_fvar, RingTerm.isPureIndex_bvar, RingTerm.isPureIndex_oracle,
          RingTerm.isPureIndex_app, RingTerm.isPureIndex_add, RingTerm.isPureIndex_neg,
          RingTerm.isPureIndex_mul, RingTerm.isPureIndex_bigSum]
        simp [hpure])
      (by
        dsimp only [Formula.imp_eq_not_or, Formula.not, Formula.or, Formula.freeRingVars_eqInd,
          Formula.freeRingVars_eqRing, Formula.freeRingVars_not, Formula.freeRingVars_or,
          Formula.freeRingVars_and, Formula.freeRingVars_forallInd,
          Formula.freeRingVars_existsInd, Formula.freeRingVars_forallRing,
          Formula.freeRingVars_existsRing, RingTerm.freeRingVars_fvar,
          RingTerm.freeRingVars_bvar, RingTerm.freeRingVars_oracle, RingTerm.freeRingVars_app,
          RingTerm.freeRingVars_add, RingTerm.freeRingVars_neg, RingTerm.freeRingVars_mul,
          RingTerm.freeRingVars_bigSum]
        simp [hfr])
      fun A α ↦ ?_
    change (¬ SatisfiesAlgAt A α [] [] H) ∨ evalAlgRingAt A α [] [] _ = evalAlgRingAt A α [] [] _
    by_cases hsat : SatisfiesStd A α H
    · right
      have hf01_ev : (fun r : Fin 2 ↦ evalIndTermAt α.ind [] (![IndTerm.fvar 0, .fvar 1] r)) =
          ![α.ind 0, α.ind 1] := by funext r; fin_cases r <;> rfl
      simp only [evalAlgRingAt_app, Fin.snoc_castSucc, Fin.snoc_last, hf01_ev, heq A α hsat]
    · exact Or.inl hsat
  exact CtxNoRingQ.mp hAx himp
    (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔj hH)

end PropSoundnessPCRad

end Papers.arxiv_2105_07531
