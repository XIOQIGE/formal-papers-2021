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

public import Papers.arxiv_2105_07531.ResolutionSimulation
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.TseitinExpander
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation of $\mathsf{TSoS}_\ge$ from $\mathsf{TSoS}$ on Resolution-Refutable CNFs (§9.1)

In Section 9.1 (`BA-SoS-full-version.tex:3213-3233`), the surrounding discussion and proof of
Proposition `pro:simulate_resolution` work in the inequality theory $\mathsf{TSoS}_\ge$
(`pro_simulate_resolution`), whereas line 3232 contains a literal macro typo `\tsos` in place of
`\tsoso`. Using Schoenebeck's linear $\mathsf{SoS}$ degree lower bound for Tseitin parity systems
over expanders (`Cslib.Logic.PL.ParitySystem.exists_forall_sos_refutableInDegree_le`) together with
Theorem `the:SoS_translation`, this module proves `not_tsos_refutes_all_resolution`: there exists an
explicit sequence of unsatisfiable bounded-width CNFs (all refutable in Resolution) whose
first-order
satisfaction statement is **not** refuted by $\mathsf{TSoS}$. All results are proved under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.kLitFalsifiedTerm`, `Papers.arxiv_2105_07531.clauseDisjFormula`,
  `Papers.arxiv_2105_07531.kCnfSatFormula`: $\Phi_=^{\mathbb{R}}$ encoding of bounded-width CNF
  satisfaction.
* `Papers.arxiv_2105_07531.litFalsifiedPoly`: polynomial factor of a literal (`1 - X v` or `X v`).

## Main results

* `Papers.arxiv_2105_07531.not_tsos_refutes_all_resolution`: $\mathsf{TSoS}$ does not refute every
  sequence of Resolution-refutable CNF formulas (`BA-SoS-full-version.tex:3232` vs. `3213-3220`).
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

/-! ### 1. Bounded-Width CNF Encoding in $\Phi_=^{\mathbb{R}}$ & Contravariant Implication -/

/-- Ring term vanishing iff the `r₀`-th literal of `(C n)[j]` holds under `X` (and equal to
`1 + 0 * X(0)` when `j ≥ (C n).length` or `r₀ ≥ ((C n)[j]).length`). -/
@[expose] def kLitFalsifiedTerm (C : ℕ → Cslib.Logic.PL.CNF ℕ)
    (s_n s_j : IndTerm) (r₀ : ℕ) : RingTerm ℝ :=
  .add
    (.app 2 (fun w ↦
      if h : r₀ < (cnfClAt C (w 0) (w 1)).length then
        if ((cnfClAt C (w 0) (w 1))[r₀]).2 then 1 else 0
      else 1) ![s_n, s_j])
    (.mul
      (.app 2 (fun w ↦
        if h : r₀ < (cnfClAt C (w 0) (w 1)).length then
          if ((cnfClAt C (w 0) (w 1))[r₀]).2 then -1 else 1
        else 0) ![s_n, s_j])
      (.oracle (.app 2 (fun w ↦
        if h : r₀ < (cnfClAt C (w 0) (w 1)).length then
          ((cnfClAt C (w 0) (w 1))[r₀]).1
        else 0) ![s_n, s_j])))

/-- Bounded-width disjunction of literal equations `kLitFalsifiedTerm C s_n s_j r₀ = 0` for
`r₀ < W`. -/
@[expose] def clauseDisjFormula : ℕ → (ℕ → Cslib.Logic.PL.CNF ℕ) → IndTerm → IndTerm → Formula ℝ
  | 0, _, _, _ => .eqRing (.one ℝ) (.zero ℝ)
  | W + 1, C, s_n, s_j =>
    (clauseDisjFormula W C s_n s_j).or (.eqRing (kLitFalsifiedTerm C s_n s_j W) (.zero ℝ))

/-- $\Phi_=^{\mathbb{R}}$ encoding of bounded-width `W`-CNF satisfaction by `X`. -/
@[expose] def kCnfSatFormula (W : ℕ) (C : ℕ → Cslib.Logic.PL.CNF ℕ) (i : ℕ) : Formula ℝ :=
  .forallInd 0 ((Formula.ltInd (.bvar 0)
      (.app 1 (fun u ↦ (C (u 0)).length) ![.fvar i])).imp
    (clauseDisjFormula W C (.fvar i) (.bvar 0)))

private theorem clauseDisjFormula_props (W : ℕ) (C : ℕ → Cslib.Logic.PL.CNF ℕ)
    (s_n s_j : IndTerm) {di dr : ℕ} (hn : s_n.IsLCAt di) (hj : s_j.IsLCAt di) :
    (clauseDisjFormula W C s_n s_j).IsLCAt di dr ∧
      (clauseDisjFormula W C s_n s_j).IsIndPC ∧
      (clauseDisjFormula W C s_n s_j).NoRingQuantifiers ∧
      (clauseDisjFormula W C s_n s_j).freeRingVars = ∅ ∧
      (clauseDisjFormula W C s_n s_j).freeIndVars ⊆ s_n.freeIndVars ∪ s_j.freeIndVars := by
  have h2 : ∀ q : Fin 2, (![s_n, s_j] q).IsLCAt di := fun q ↦ by fin_cases q <;> assumption
  have h2_fv : (Finset.univ.biUnion fun q : Fin 2 ↦ (![s_n, s_j] q).freeIndVars) ⊆
      s_n.freeIndVars ∪ s_j.freeIndVars := by
    intro v hv
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hv
    fin_cases q
    · exact Finset.mem_union_left _ hq
    · exact Finset.mem_union_right _ hq
  induction W with
  | zero =>
    refine ⟨⟨RingTerm.const_isLCAt 1 di dr, RingTerm.const_isLCAt 0 di dr⟩, .eqRing _ _, trivial,
      rfl, ?_⟩
    simp [clauseDisjFormula, RingTerm.one_eq_const, RingTerm.zero_eq_const,
      RingTerm.const_eq_app, Formula.freeIndVars_eqRing, RingTerm.freeIndVars_app]
  | succ W ih =>
    refine ⟨⟨ih.1, ⟨⟨h2, ⟨h2, h2⟩⟩, RingTerm.const_isLCAt 0 di dr⟩⟩,
      .or ih.2.1 (.eqRing _ _), ⟨ih.2.2.1, trivial⟩, ?_, ?_⟩
    · simp [clauseDisjFormula, kLitFalsifiedTerm, RingTerm.zero_eq_const,
      RingTerm.const_eq_app, Formula.freeRingVars_eqRing, Formula.freeRingVars_or,
      RingTerm.freeRingVars_oracle, RingTerm.freeRingVars_app, RingTerm.freeRingVars_add,
      RingTerm.freeRingVars_mul, ih.2.2.2.1]
    · intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2'
      · exact ih.2.2.2.2 h1
      · simp only [kLitFalsifiedTerm, RingTerm.zero_eq_const, RingTerm.const_eq_app,
        Formula.freeIndVars_eqRing, RingTerm.freeIndVars_oracle, RingTerm.freeIndVars_app,
        RingTerm.freeIndVars_add, RingTerm.freeIndVars_mul, Finset.univ_eq_empty,
        Finset.biUnion_empty, Finset.union_empty] at h2'
        rcases Finset.mem_union.mp h2' with ha | hb
        · exact h2_fv ha
        · rcases Finset.mem_union.mp hb with hb1 | hb2
          · exact h2_fv hb1
          · exact h2_fv hb2

private theorem kCnfSatFormula_props (W : ℕ) (C : ℕ → Cslib.Logic.PL.CNF ℕ) (i : ℕ) :
    (kCnfSatFormula W C i).IsLC ∧
      (kCnfSatFormula W C i).IsIndPC ∧
      (kCnfSatFormula W C i).NoRingQuantifiers ∧
      (kCnfSatFormula W C i).freeRingVars = ∅ ∧
      (kCnfSatFormula W C i).freeIndVars ⊆ {i} := by
  have hc := clauseDisjFormula_props W C (.fvar i) (.bvar 0) (di := 1) (dr := 0)
    trivial Nat.zero_lt_one
  have h1 : ∀ q : Fin 1, (![IndTerm.fvar i] q).IsLCAt 1 := fun q ↦ by fin_cases q; trivial
  refine ⟨⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one h1, IndTerm.const_isLCAt 1 1⟩, hc.1⟩,
    .forallInd 0 (.or (.pure rfl) hc.2.1), ⟨trivial, hc.2.2.1⟩, ?_, ?_⟩
  · simp [kCnfSatFormula, Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd,
    Formula.freeRingVars_eqInd, Formula.freeRingVars_not, Formula.freeRingVars_or,
    Formula.freeRingVars_forallInd, hc.2.2.2.1]
  · intro v hv
    simp only [kCnfSatFormula, Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd,
      IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
      IndTerm.const_eq_app, Formula.freeIndVars_eqInd, Formula.freeIndVars_not,
      Formula.freeIndVars_or, Formula.freeIndVars_forallInd, IndTerm.freeIndVars_app] at hv
    rcases Finset.mem_union.mp hv with hlt | hcl
    · rcases Finset.mem_union.mp hlt with hlt1 | hlt2
      · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hlt1
        by_cases hq0 : q.val = 0
        · simp [hq0, IndTerm.freeIndVars_bvar] at hq
        · simp only [hq0, ↓reduceIte, IndTerm.freeIndVars_app] at hq
          obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hq
          fin_cases r; exact hr
      · obtain ⟨x, _, _⟩ := Finset.mem_biUnion.mp hlt2
        exact Fin.elim0 x
    · have hsub := hc.2.2.2.2 hcl
      simpa [IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar,
        IndTerm.freeIndVars_app] using hsub

private theorem clauseDisjFormula_openInd (W : ℕ) (C : ℕ → Cslib.Logic.PL.CNF ℕ)
    (k : ℕ) (u s_n s_j : IndTerm) :
    (clauseDisjFormula W C s_n s_j).openInd k u =
      clauseDisjFormula W C (s_n.openInd k u) (s_j.openInd k u) := by
  have h2 : (fun q : Fin 2 ↦ (![s_n, s_j] q).openInd k u) =
      ![s_n.openInd k u, s_j.openInd k u] := by funext q; fin_cases q <;> rfl
  induction W with
  | zero =>
    simp [clauseDisjFormula, Formula.openInd_eqRing,
      RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) (Nat.zero_le k),
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC ℝ) (Nat.zero_le k)]
  | succ W ih =>
    simp [clauseDisjFormula, kLitFalsifiedTerm, Formula.openInd_eqRing, Formula.openInd_or,
      RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
      RingTerm.openInd_mul, IndTerm.openInd_app, h2, ih,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC ℝ) (Nat.zero_le k)]

/-- `kCnfSatFormula W C i` provably implies `cnfSatFormula C i` in `TPCCtx ℝ`: if some position
`r₀ < W` has `kLitFalsifiedTerm = 0`, then `r₀ < (cnfClAt C i j).length` (since out-of-range
positions evaluate to `1 ≠ 0`) and `clLitValTerm ... (.const r₀) = 1`. -/
private theorem tpcCtx_cnfSat_of_kCnfSat (W : ℕ) (C : ℕ → Cslib.Logic.PL.CNF ℕ) (i : ℕ) :
    TPCCtx ℝ [kCnfSatFormula W C i] (cnfSatFormula C i) := by
  classical
  have hAx : ∀ χ, TPCAxiomNoRingQ ℝ χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let Γ : List (Formula ℝ) := [kCnfSatFormula W C i]
  have hΓ : ∀ ψ ∈ Γ, ψ.IsLC := List.forall_mem_singleton.mpr (kCnfSatFormula_props W C i).1
  let lenC : IndTerm := .app 1 (fun u ↦ (C (u 0)).length) ![.fvar i]
  have hlenC_lc : lenC.IsLC := fun q ↦ by fin_cases q; trivial
  let bodyC : Formula ℝ := (Formula.ltInd (.bvar 0) lenC).imp
    (clHasSatLit (cnfClAt C) (.fvar i) (.bvar 1))
  have hbC_lc : bodyC.IsLCAt 1 0 := cnfSatFormula_isLC C i
  let j := freshVarOfFinset (bodyC.freeIndVars ∪ {i} ∪
    Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hj_ex, hj_Γ⟩ := notMem_ctx_of_fresh (Γ := Γ) (extra := bodyC.freeIndVars ∪ {i})
  have hj_bC : j ∉ bodyC.freeIndVars := fun h ↦ hj_ex (Finset.mem_union_left _ h)
  refine CtxNoRingQ.forallInd_intro hAx 0 j hbC_lc hj_Γ hj_bC ?_
  have hop_C : bodyC.openInd 0 (.fvar j) =
      (Formula.ltInd (.fvar j) lenC).imp (clHasSatLit (cnfClAt C) (.fvar i) (.fvar j)) := by
    change ((Formula.ltInd (.bvar 0) lenC).openInd 0 (.fvar j)).imp _ = _
    rw [openInd_ltInd_bvar0 hlenC_lc]
    congr 1
    dsimp only [clHasSatLit_eq_existsInd, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
      Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
    congr 1
    have h2_op : (fun r' : Fin 2 ↦ (![IndTerm.fvar i, .bvar 1] r').openInd 1 (.fvar j)) =
        ![.fvar i, .fvar j] := by funext q; fin_cases q <;> rfl
    dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
      Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
      Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing,
      Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.openInd_fvar, IndTerm.openInd_bvar, IndTerm.openInd_app, RingTerm.openInd_fvar,
      RingTerm.openInd_bvar, RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
      RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum]
    rw [IndTerm.openInd_of_isLCAt IndTerm.one_isLC (Nat.zero_le 1) (.fvar j),
      clLitValTerm_openInd,
      RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) (Nat.zero_le 1) (.fvar j)]
    congr 2; congr 1; funext q
    by_cases hq0 : q.val = 0
    · simp [hq0, IndTerm.openInd_bvar]
    · simp [hq0, IndTerm.openInd_app, h2_op]
  rw [hop_C]
  refine CtxNoRingQ.imp_intro ?_
  let Γj := (Formula.ltInd (.fvar j) lenC) :: Γ
  have hΓj : ∀ ψ ∈ Γj, ψ.IsLC := List.forall_mem_cons.mpr
    ⟨Formula.ltInd_isLC (s₁ := .fvar j) trivial hlenC_lc, hΓ⟩
  let bodyK : Formula ℝ := (Formula.ltInd (.bvar 0) lenC).imp
    (clauseDisjFormula W C (.fvar i) (.bvar 0))
  have hbK_lc : bodyK.IsLCAt 1 0 := (kCnfSatFormula_props W C i).1
  have hinst := CtxNoRingQ.forallInd_elim hAx 0 (s := .fvar j) (body := bodyK) trivial hbK_lc
    (CtxNoRingQ.hyp hΓj (List.mem_cons_of_mem _ List.mem_cons_self))
  have hop_K : bodyK.openInd 0 (.fvar j) =
      (Formula.ltInd (.fvar j) lenC).imp (clauseDisjFormula W C (.fvar i) (.fvar j)) := by
    change ((Formula.ltInd (.bvar 0) lenC).openInd 0 (.fvar j)).imp _ = _
    rw [openInd_ltInd_bvar0 hlenC_lc]
    dsimp only [Formula.imp_eq_not_or, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
      Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
    rw [clauseDisjFormula_openInd]; rfl
  rw [hop_K] at hinst
  have hdisj_W := CtxNoRingQ.mp hAx hinst (CtxNoRingQ.hyp hΓj List.mem_cons_self)
  have hsat_lc : (clHasSatLit (cnfClAt C) (.fvar i) (.fvar j)).IsLC :=
    clHasSatLit_isLC (cnfClAt C) (s_n := .fvar i) (s_idx := .fvar j) trivial trivial
  have hrec : ∀ m : ℕ, TPCCtx ℝ [clauseDisjFormula m C (.fvar i) (.fvar j)]
      (clHasSatLit (cnfClAt C) (.fvar i) (.fvar j)) := by
    intro m
    induction m with
    | zero =>
      let Δ0 : List (Formula ℝ) := [Formula.eqRing (.one ℝ) (.zero ℝ)]
      have hΔ0 : ∀ ψ ∈ Δ0, ψ.IsLC :=
        List.forall_mem_singleton.mpr ⟨RingTerm.one_isLC ℝ, RingTerm.zero_isLC ℝ⟩
      have h10_not : TPCCtx ℝ Δ0 ((Formula.eqRing (.one ℝ) (.zero ℝ)).not) :=
        tpcCtx_of_pureIndex_valid hΔ0 ⟨RingTerm.one_isLC ℝ, RingTerm.zero_isLC ℝ⟩ rfl rfl
          fun _ _ ↦ by
            simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
              satisfiesAlgAt_not, evalAlgRingAt_app, RingTerm.one_eq_const,
              RingTerm.zero_eq_const, RingTerm.const_eq_app]
      exact CtxNoRingQ.exfalso hAx (CtxNoRingQ.hyp hΔ0 List.mem_cons_self) h10_not hsat_lc
    | succ m ih =>
      have hm_lc := (clauseDisjFormula_props m C (.fvar i) (.fvar j) (di := 0) (dr := 0)
        trivial trivial).1
      have h2_ij : ∀ r' : Fin 2, (![IndTerm.fvar i, .fvar j] r').IsLC :=
        fun r' ↦ by fin_cases r' <;> trivial
      have hfals_lc : (RingTerm.IsLC (kLitFalsifiedTerm C (.fvar i) (.fvar j) m)) :=
        ⟨h2_ij, ⟨h2_ij, h2_ij⟩⟩
      let Δs : List (Formula ℝ) := [clauseDisjFormula (m + 1) C (.fvar i) (.fvar j)]
      have hΔs : ∀ ψ ∈ Δs, ψ.IsLC :=
        List.forall_mem_singleton.mpr ⟨hm_lc, ⟨hfals_lc, RingTerm.zero_isLC ℝ⟩⟩
      refine CtxNoRingQ.or_elim hAx (CtxNoRingQ.hyp hΔs List.mem_cons_self)
        (CtxNoRingQ.weaken hAx
          (fun _ hmem ↦ by rw [List.mem_singleton.mp hmem]; exact List.mem_cons_self)
          (List.forall_mem_cons.mpr ⟨hm_lc, hΔs⟩) ih) ?_
      let Δf := (Formula.eqRing (kLitFalsifiedTerm C (.fvar i) (.fvar j) m) (.zero ℝ)) :: Δs
      have hΔf : ∀ ψ ∈ Δf, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨⟨hfals_lc, RingTerm.zero_isLC ℝ⟩, hΔs⟩
      have hfals0 : TPCCtx ℝ Δf (.eqRing (kLitFalsifiedTerm C (.fvar i) (.fvar j) m) (.zero ℝ)) :=
        CtxNoRingQ.hyp hΔf List.mem_cons_self
      let lenCl : IndTerm := .app 2 (fun w ↦ (cnfClAt C (w 0) (w 1)).length) ![.fvar i, .fvar j]
      have hlenCl_lc : lenCl.IsLC := h2_ij
      have hlt_m_lc : (Formula.ltInd (R := ℝ) (.const m) lenCl).IsLC :=
        Formula.ltInd_isLC (IndTerm.const_isLC m) hlenCl_lc
      have hlem_lt : TPCCtx ℝ Δf
          (((Formula.ltInd (.const m) lenCl).not).or (.ltInd (.const m) lenCl)) :=
        CtxNoRingQ.ofFOL hAx hΔf (.lem hlt_m_lc)
      let cFals : RingTerm ℝ := .app 2 (fun w ↦
        if h : m < (cnfClAt C (w 0) (w 1)).length then
          if ((cnfClAt C (w 0) (w 1))[m]).2 then 1 else 0
        else 1) ![.fvar i, .fvar j]
      let sFals : RingTerm ℝ := .app 2 (fun w ↦
        if h : m < (cnfClAt C (w 0) (w 1)).length then
          if ((cnfClAt C (w 0) (w 1))[m]).2 then -1 else 1
        else 0) ![.fvar i, .fvar j]
      let vFals : IndTerm := .app 2 (fun w ↦
        if h : m < (cnfClAt C (w 0) (w 1)).length then ((cnfClAt C (w 0) (w 1))[m]).1 else 0)
        ![.fvar i, .fvar j]
      refine CtxNoRingQ.or_elim hAx hlem_lt ?_ ?_
      · -- Out-of-bounds `¬ (m < lenCl)`: `cFals = 1` and `sFals = 0`, contradicting `= 0`:
        let Εout := ((Formula.ltInd (.const m) lenCl).not) :: Δf
        have hΕout : ∀ ψ ∈ Εout, ψ.IsLC := List.forall_mem_cons.mpr ⟨hlt_m_lc, hΔf⟩
        have hnout : TPCCtx ℝ Εout ((Formula.ltInd (.const m) lenCl).not) :=
          CtxNoRingQ.hyp hΕout List.mem_cons_self
        have hc1 : TPCCtx ℝ Εout (.eqRing cFals (.one ℝ)) := by
          refine CtxNoRingQ.mp hAx (tpcCtx_of_pureIndex_valid hΕout
            (φ := ((Formula.ltInd (.const m) lenCl).not).imp (.eqRing cFals (.one ℝ)))
            ⟨hlt_m_lc, ⟨h2_ij, RingTerm.one_isLC ℝ⟩⟩ rfl rfl fun _ α ↦ ?_) hnout
          simp only [Formula.imp_eq_not_or, satisfiesStd_eq_satisfiesAlg,
            satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing, satisfiesAlgAt_not,
            satisfiesAlgAt_or]
          refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
          have hns := not_not.mp h
          have hnlt : ¬ (m < (cnfClAt C (α.ind i) (α.ind j)).length) := by
            intro hlt'
            exact hns (by simp [lenCl, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
              IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
              satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, hlt'])
          simp [cFals, RingTerm.one_eq_const, RingTerm.const_eq_app, evalAlgRingAt_app,
            evalIndTermAt_fvar, hnlt]
        have hs0 : TPCCtx ℝ Εout (.eqRing sFals (.zero ℝ)) := by
          refine CtxNoRingQ.mp hAx (tpcCtx_of_pureIndex_valid hΕout
            (φ := ((Formula.ltInd (.const m) lenCl).not).imp (.eqRing sFals (.zero ℝ)))
            ⟨hlt_m_lc, ⟨h2_ij, RingTerm.zero_isLC ℝ⟩⟩ rfl rfl fun _ α ↦ ?_) hnout
          simp only [Formula.imp_eq_not_or, satisfiesStd_eq_satisfiesAlg,
            satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing, satisfiesAlgAt_not,
            satisfiesAlgAt_or]
          refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
          have hns := not_not.mp h
          have hnlt : ¬ (m < (cnfClAt C (α.ind i) (α.ind j)).length) := by
            intro hlt'
            exact hns (by simp [lenCl, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
              IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
              satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, hlt'])
          simp [sFals, RingTerm.zero_eq_const, RingTerm.const_eq_app, evalAlgRingAt_app,
            evalIndTermAt_fvar, hnlt]
        have hfals_eq1 : TPCCtx ℝ Εout
            (.eqRing (kLitFalsifiedTerm C (.fvar i) (.fvar j) m) (.one ℝ)) :=
          tpc_eqRing_trans
            (tpc_congr_add hc1
              (tpc_eqRing_trans (tpc_congr_mul hs0 (tpc_eqRing_refl hΕout (t := .oracle vFals)
                h2_ij)) (tpc_zero_mul hΕout (a := .oracle vFals) h2_ij)))
            (tpc_add_zero hΕout (RingTerm.one_isLC ℝ))
        have h10 : TPCCtx ℝ Εout (.eqRing (.one ℝ) (.zero ℝ)) :=
          tpc_eqRing_trans (tpc_eqRing_symm hfals_eq1)
            (CtxNoRingQ.weaken hAx (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΕout hfals0)
        have h10_not : TPCCtx ℝ Εout ((Formula.eqRing (.one ℝ) (.zero ℝ)).not) :=
          tpcCtx_of_pureIndex_valid hΕout ⟨RingTerm.one_isLC ℝ, RingTerm.zero_isLC ℝ⟩ rfl rfl
            fun _ _ ↦ by
              simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
                satisfiesAlgAt_eqRing, satisfiesAlgAt_not, evalAlgRingAt_app,
                RingTerm.one_eq_const, RingTerm.zero_eq_const, RingTerm.const_eq_app]
        exact CtxNoRingQ.exfalso hAx h10 h10_not hsat_lc
      · -- In-bounds `m < lenCl`: `kLitFalsifiedTerm + clLitValTerm ... (.const m) = 1`:
        let Εin := (Formula.ltInd (.const m) lenCl) :: Δf
        have hΕin : ∀ ψ ∈ Εin, ψ.IsLC := List.forall_mem_cons.mpr ⟨hlt_m_lc, hΔf⟩
        have hin : TPCCtx ℝ Εin (.ltInd (.const m) lenCl) :=
          CtxNoRingQ.hyp hΕin List.mem_cons_self
        have h3_ijm : ∀ r' : Fin 3, (![IndTerm.fvar i, .fvar j, .const m] r').IsLC := fun r' ↦ by
          fin_cases r'
          · exact trivial
          · exact trivial
          · exact IndTerm.const_isLC m
        let cVal : RingTerm ℝ := .app 3 (clLitConst (cnfClAt C)) ![.fvar i, .fvar j, .const m]
        let sVal : RingTerm ℝ := .app 3 (clLitSign (cnfClAt C)) ![.fvar i, .fvar j, .const m]
        let vVal : IndTerm := .app 3 (clLitVar (cnfClAt C)) ![.fvar i, .fvar j, .const m]
        have hc_sum1 : TPCCtx ℝ Εin (.eqRing (.add cFals cVal) (.one ℝ)) := by
          refine CtxNoRingQ.mp hAx (tpcCtx_of_pureIndex_valid hΕin
            (φ := (Formula.ltInd (.const m) lenCl).imp (.eqRing (.add cFals cVal) (.one ℝ)))
            ⟨hlt_m_lc, ⟨⟨h2_ij, h3_ijm⟩, RingTerm.one_isLC ℝ⟩⟩ rfl rfl fun _ α ↦ ?_) hin
          simp only [Formula.imp_eq_not_or, satisfiesStd_eq_satisfiesAlg,
            satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing, satisfiesAlgAt_not,
            satisfiesAlgAt_or]
          refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
          have hs := not_not.mp h
          have hml : m < (cnfClAt C (α.ind i) (α.ind j)).length := by
            simp only [lenCl, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
              IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
              satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
              Fin.val_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
              Matrix.cons_val_one] at hs
            by_contra hge; rw [ite_eq_right hge] at hs; exact Nat.zero_ne_one hs
          simp only [evalAlgRingAt_app, evalAlgRingAt_add, RingTerm.one_eq_const,
            RingTerm.const_eq_app, Algebra.algebraMap_self, RingHom.id_apply]
          change (if h : m < (cnfClAt C (α.ind i) (α.ind j)).length then
              if ((cnfClAt C (α.ind i) (α.ind j))[m]).2 then (1 : ℝ) else 0 else 1) +
            (if h : m < (cnfClAt C (α.ind i) (α.ind j)).length then
              if ((cnfClAt C (α.ind i) (α.ind j))[m]).2 then 0 else 1 else 0) = 1
          rw [dite_eq_left hml, dite_eq_left hml]
          cases ((cnfClAt C (α.ind i) (α.ind j))[m]).2 <;> norm_num
        have hs_sum0 : TPCCtx ℝ Εin (.eqRing (.add sFals sVal) (.zero ℝ)) := by
          refine CtxNoRingQ.mp hAx (tpcCtx_of_pureIndex_valid hΕin
            (φ := (Formula.ltInd (.const m) lenCl).imp (.eqRing (.add sFals sVal) (.zero ℝ)))
            ⟨hlt_m_lc, ⟨⟨h2_ij, h3_ijm⟩, RingTerm.zero_isLC ℝ⟩⟩ rfl rfl fun _ α ↦ ?_) hin
          simp only [Formula.imp_eq_not_or, satisfiesStd_eq_satisfiesAlg,
            satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing, satisfiesAlgAt_not,
            satisfiesAlgAt_or]
          refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
          have hs := not_not.mp h
          have hml : m < (cnfClAt C (α.ind i) (α.ind j)).length := by
            simp only [lenCl, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
              IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
              satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
              Fin.val_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
              Matrix.cons_val_one] at hs
            by_contra hge; rw [ite_eq_right hge] at hs; exact Nat.zero_ne_one hs
          simp only [evalAlgRingAt_app, evalAlgRingAt_add, RingTerm.zero_eq_const,
            RingTerm.const_eq_app, Algebra.algebraMap_self, RingHom.id_apply]
          change (if h : m < (cnfClAt C (α.ind i) (α.ind j)).length then
              if ((cnfClAt C (α.ind i) (α.ind j))[m]).2 then (-1 : ℝ) else 1 else 0) +
            (if h : m < (cnfClAt C (α.ind i) (α.ind j)).length then
              if ((cnfClAt C (α.ind i) (α.ind j))[m]).2 then 1 else -1 else 0) = 0
          rw [dite_eq_left hml, dite_eq_left hml]
          cases ((cnfClAt C (α.ind i) (α.ind j))[m]).2 <;> norm_num
        have hv_eq : TPCCtx ℝ Εin (.eqInd vFals vVal) :=
          tpcCtx_of_pureIndex_valid hΕin ⟨h2_ij, h3_ijm⟩ rfl rfl fun _ _ ↦ rfl
        have hor_v_eq : TPCCtx ℝ Εin (.eqRing (.oracle vFals) (.oracle vVal)) :=
          CtxNoRingQ.mp hAx (CtxNoRingQ.ofFOL hAx hΕin (.congr_oracle h2_ij h3_ijm)) hv_eq
        let xV : RingTerm ℝ := .oracle vVal
        have hxV : xV.IsLC := h3_ijm
        have hval_lc : (clLitValTerm (cnfClAt C) (.fvar i) (.fvar j) (.const m)).IsLC :=
          ⟨h3_ijm, ⟨h3_ijm, h3_ijm⟩⟩
        have hsum_terms : TPCCtx ℝ Εin
            (.eqRing (.add (kLitFalsifiedTerm C (.fvar i) (.fvar j) m)
                (clLitValTerm (cnfClAt C) (.fvar i) (.fvar j) (.const m)))
              (.one ℝ)) := by
          have step1 := tpc_congr_add
            (tpc_congr_add (tpc_eqRing_refl hΕin (t := cFals) h2_ij)
              (tpc_congr_mul (tpc_eqRing_refl hΕin (t := sFals) h2_ij) hor_v_eq))
            (tpc_eqRing_refl hΕin hval_lc)
          have a1 := tpc_basic hΕin (.add_assoc (t₁ := cFals) (t₂ := .mul sFals xV)
            (t₃ := .add cVal (.mul sVal xV)) h2_ij ⟨h2_ij, hxV⟩ ⟨h3_ijm, ⟨h3_ijm, hxV⟩⟩)
          have a2 := tpc_congr_add (tpc_eqRing_refl hΕin (t := cFals) h2_ij)
            (tpc_eqRing_trans
              (tpc_eqRing_symm (tpc_basic hΕin (.add_assoc (t₁ := .mul sFals xV) (t₂ := cVal)
                (t₃ := .mul sVal xV) ⟨h2_ij, hxV⟩ h3_ijm ⟨h3_ijm, hxV⟩)))
              (tpc_eqRing_trans
                (tpc_congr_add (tpc_add_comm hΕin (a := .mul sFals xV) (b := cVal) ⟨h2_ij, hxV⟩
                    h3_ijm)
                  (tpc_eqRing_refl hΕin (t := .mul sVal xV) ⟨h3_ijm, hxV⟩))
                (tpc_basic hΕin (.add_assoc (t₁ := cVal) (t₂ := .mul sFals xV)
                  (t₃ := .mul sVal xV) h3_ijm ⟨h2_ij, hxV⟩ ⟨h3_ijm, hxV⟩))))
          have a3 := tpc_eqRing_symm
            (tpc_basic hΕin (.add_assoc (t₁ := cFals) (t₂ := cVal)
              (t₃ := .add (.mul sFals xV) (.mul sVal xV))
              h2_ij h3_ijm ⟨⟨h2_ij, hxV⟩, ⟨h3_ijm, hxV⟩⟩))
          have a4 := tpc_congr_add hc_sum1
            (tpc_eqRing_trans
              (tpc_eqRing_symm (tpc_right_distrib hΕin (a := sFals) (b := sVal) (c := xV)
                h2_ij h3_ijm hxV))
              (tpc_eqRing_trans (tpc_congr_mul hs_sum0 (tpc_eqRing_refl hΕin hxV))
                (tpc_zero_mul hΕin hxV)))
          exact tpc_eqRing_trans step1
            (tpc_eqRing_trans a1 (tpc_eqRing_trans a2
              (tpc_eqRing_trans a3 (tpc_eqRing_trans a4
                (tpc_add_zero hΕin (RingTerm.one_isLC ℝ))))))
        have hval_eq1 : TPCCtx ℝ Εin
            (.eqRing (clLitValTerm (cnfClAt C) (.fvar i) (.fvar j) (.const m)) (.one ℝ)) :=
          tpc_eqRing_trans
            (tpc_eqRing_symm (tpc_zero_add hΕin hval_lc))
            (tpc_eqRing_trans
              (tpc_congr_add (tpc_eqRing_symm
                (CtxNoRingQ.weaken hAx (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΕin hfals0))
                (tpc_eqRing_refl hΕin hval_lc))
              hsum_terms)
        let exBody : Formula ℝ :=
          (Formula.ltInd (.bvar 0) lenCl).and
            (.eqRing (clLitValTerm (cnfClAt C) (.fvar i) (.fvar j) (.bvar 0)) (.one ℝ))
        have hex_lc : exBody.IsLCAt 1 0 := hsat_lc
        have hop_ex : exBody.openInd 0 (.const m) =
            (Formula.ltInd (.const m) lenCl).and
              (.eqRing (clLitValTerm (cnfClAt C) (.fvar i) (.fvar j) (.const m)) (.one ℝ)) := by
          change ((Formula.ltInd (.bvar 0) lenCl).openInd 0 (.const m)).and _ = _
          rw [openInd_ltInd_bvar0 hlenCl_lc]
          dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
            Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
            Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
          rw [clLitValTerm_openInd, RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) le_rfl]
          rfl
        refine CtxNoRingQ.existsInd_intro hAx 1 (s := .const m) (body := exBody)
          (IndTerm.const_isLC m) hex_lc ?_
        rw [hop_ex]
        exact CtxNoRingQ.and_intro hAx hin hval_eq1
  exact CtxNoRingQ.mp hAx
    (CtxNoRingQ.weaken hAx (by simp) hΓj (CtxNoRingQ.imp_intro (hrec W))) hdisj_W

/-! ### 2. Propositional Translation of `kCnfSatFormula` -/

/-- Polynomial factor for literal `l = (v, b)` in the propositional translation of a clause:
`1 - X v` for `(v, true)` and `X v` for `(v, false)`. -/
noncomputable def litFalsifiedPoly (l : Cslib.Logic.PL.Literal ℕ) : MvPolynomial ℕ ℝ :=
  if l.2 then 1 - X l.1 else X l.1

private theorem transFormula_clauseDisjFormula (W : ℕ) (C : ℕ → Cslib.Logic.PL.CNF ℕ)
    (α : Assignment ℝ) (s_n s_j : IndTerm) :
    transFormula α (clauseDisjFormula W C s_n s_j) =
      {∏ r₀ ∈ Finset.range W,
        if h : r₀ < (cnfClAt C (evalIndTerm α.ind s_n) (evalIndTerm α.ind s_j)).length then
          litFalsifiedPoly ((cnfClAt C (evalIndTerm α.ind s_n) (evalIndTerm α.ind s_j))[r₀])
        else 1} := by
  classical
  induction W with
  | zero =>
    have hpure : (clauseDisjFormula 0 C s_n s_j).isPureIndex = true := rfl
    have hnsat : ¬ SatisfiesStd (fun _ ↦ 0) α (clauseDisjFormula 0 C s_n s_j) := by
      simp [clauseDisjFormula, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
        satisfiesAlgAt_eqRing, evalAlgRingAt_app, RingTerm.one_eq_const,
        RingTerm.zero_eq_const, RingTerm.const_eq_app]
    rw [transFormula_of_isPureIndex_unsat α hpure hnsat, Finset.prod_range_zero]
  | succ W ih =>
    dsimp only [clauseDisjFormula]
    rw [transFormula_or, ih]
    let eqW : Formula ℝ := .eqRing (kLitFalsifiedTerm C s_n s_j W) (.zero ℝ)
    have hpureW : eqW.isPureIndex = false := by
      simp [eqW, kLitFalsifiedTerm, RingTerm.zero_eq_const, RingTerm.const_eq_app,
        Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle, RingTerm.isPureIndex_app,
        RingTerm.isPureIndex_add, RingTerm.isPureIndex_mul]
    have htrW : transFormula α eqW =
        {if h : W < (cnfClAt C (evalIndTerm α.ind s_n) (evalIndTerm α.ind s_j)).length then
          litFalsifiedPoly ((cnfClAt C (evalIndTerm α.ind s_n) (evalIndTerm α.ind s_j))[W])
        else 1} := by
      rw [transFormula_eqRing_of_not_isPureIndex α (by rw [hpureW]; decide)]
      refine congrArg Set.singleton ?_
      let cl := cnfClAt C (evalIndTerm α.ind s_n) (evalIndTerm α.ind s_j)
      change algebraMap ℝ (MvPolynomial ℕ ℝ)
          (if h : W < cl.length then if (cl[W]).2 then 1 else 0 else 1) +
        algebraMap ℝ (MvPolynomial ℕ ℝ)
          (if h : W < cl.length then if (cl[W]).2 then -1 else 1 else 0) *
          X (if h : W < cl.length then (cl[W]).1 else 0) -
        algebraMap ℝ (MvPolynomial ℕ ℝ) 0 =
        if h : W < cl.length then litFalsifiedPoly (cl[W]) else 1
      by_cases hlt : W < cl.length
      · rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
        cases h_pol : (cl[W]).2
        · simp [litFalsifiedPoly, h_pol]
        · simp [litFalsifiedPoly, h_pol]; ring
      · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right hlt, dite_eq_right hlt]
        simp
    rw [htrW, Finset.prod_range_succ]
    ext p
    simp [eqSetMul_eq_setOf]

private theorem prod_range_eq_list_prod {W : ℕ} (c : Cslib.Logic.PL.Clause ℕ)
    (hw : c.length ≤ W) :
    (∏ r₀ ∈ Finset.range W,
      if h : r₀ < c.length then litFalsifiedPoly (c[r₀]) else 1) =
      (c.map litFalsifiedPoly).prod := by
  rw [← Finset.prod_subset (Finset.range_mono hw) fun r₀ _ hr₀ ↦ by
    have hge : ¬ r₀ < c.length := fun h ↦ hr₀ (Finset.mem_range.mpr h)
    simp [hge]]
  conv_rhs => rw [← List.ofFn_getElem (xs := c)]
  rw [List.map_ofFn, List.prod_ofFn, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun r₀ _ ↦ dite_eq_left r₀.isLt

private theorem mem_transFormula_kCnfSatFormula (W : ℕ) (C : ℕ → Cslib.Logic.PL.CNF ℕ)
    (hw : ∀ n, ∀ c ∈ C n, c.length ≤ W + 1) (i n : ℕ)
    {p : MvPolynomial ℕ ℝ}
    (hp : p ∈ transFormula ((Assignment.default ℝ).updateInd i n) (kCnfSatFormula (W + 1) C i)) :
    p = 0 ∨ ∃ c ∈ C n, p = (c.map litFalsifiedPoly).prod := by
  classical
  let α := (Assignment.default ℝ).updateInd i n
  let lenC : IndTerm := .app 1 (fun u ↦ (C (u 0)).length) ![.fvar i]
  have hlenC_lc : lenC.IsLC := fun q ↦ by fin_cases q; trivial
  let body := (Formula.ltInd (.bvar 0) lenC).imp
    (clauseDisjFormula (W + 1) C (.fvar i) (.bvar 0))
  have hpure_all : (Formula.forallInd 0 body).isPureIndex = false := by
    simp [body, Formula.imp_eq_not_or, clauseDisjFormula, kLitFalsifiedTerm,
      RingTerm.zero_eq_const, RingTerm.const_eq_app, Formula.isPureIndex_eqRing,
      Formula.isPureIndex_not, Formula.isPureIndex_or, Formula.isPureIndex_forallInd,
      RingTerm.isPureIndex_oracle, RingTerm.isPureIndex_app, RingTerm.isPureIndex_add,
      RingTerm.isPureIndex_mul]
  change p ∈ transFormula α (.forallInd 0 body) at hp
  let j' := body.freshIndVar
  have hj'_not : j' ∉ body.freeIndVars := body.freshIndVar_notMem
  rw [transFormula_forallInd α 0 hj'_not (by rw [hpure_all]; decide)] at hp
  obtain ⟨j_val, hj_mem⟩ := Set.mem_iUnion.mp hp
  have hi_in_body : i ∈ body.freeIndVars := by
    dsimp only [body, Formula.imp_eq_not_or, lenC, Formula.ltInd_eq_eqInd,
      IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, Formula.freeIndVars_eqInd,
      Formula.freeIndVars_eqRing, Formula.freeIndVars_not, Formula.freeIndVars_or,
      Formula.freeIndVars_and, Formula.freeIndVars_forallInd, Formula.freeIndVars_existsInd,
      Formula.freeIndVars_forallRing, Formula.freeIndVars_existsRing, IndTerm.freeIndVars_fvar,
      IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app]
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨⟨1, by decide⟩, Finset.mem_univ _, ?_⟩))
    simp only [one_ne_zero, ↓reduceIte, IndTerm.freeIndVars_app]
    exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, Finset.mem_singleton_self i⟩
  have hj'_ne_i : j' ≠ i := fun h ↦ hj'_not (h ▸ hi_in_body)
  let β := α.updateInd j' j_val
  have hβ_i : β.ind i = n := by
    simp [β, α, Assignment.updateInd_eq_mk, Ne.symm hj'_ne_i]
  have hβ_j : β.ind j' = j_val := by simp [β, Assignment.updateInd_eq_mk]
  have hop_body : body.openInd 0 (.fvar j') =
      ((Formula.ltInd (.fvar j') lenC).not).or
        (clauseDisjFormula (W + 1) C (.fvar i) (.fvar j')) := by
    change ((Formula.ltInd (.bvar 0) lenC).openInd 0 (.fvar j')).not.or _ = _
    rw [openInd_ltInd_bvar0 hlenC_lc, clauseDisjFormula_openInd]
    rfl
  rw [hop_body, transFormula_or] at hj_mem
  obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hj_mem
  have hpure_lt : ((Formula.ltInd (R := ℝ) (.fvar j') lenC).not).isPureIndex = true := rfl
  by_cases hj_lt : j_val < (C n).length
  · have hnsat : ¬ SatisfiesStd (fun _ ↦ 0) β ((Formula.ltInd (.fvar j') lenC).not) := by
      simp [lenC, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
        satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_not, evalIndTermAt_fvar,
        evalIndTermAt_app, hβ_i, hβ_j, hj_lt]
    rw [transFormula_of_isPureIndex_unsat β hpure_lt hnsat] at hp₁
    rw [Set.mem_singleton_iff.mp hp₁, one_mul]
    rw [transFormula_clauseDisjFormula] at hp₂
    have hev_i : evalIndTerm β.ind (.fvar i) = n := hβ_i
    have hev_j : evalIndTerm β.ind (.fvar j') = j_val := hβ_j
    rw [hev_i, hev_j, Set.mem_singleton_iff] at hp₂
    have hcl_eq : cnfClAt C n j_val = (C n)[j_val] := dite_eq_left hj_lt
    rw [hcl_eq] at hp₂
    exact Or.inr ⟨(C n)[j_val], List.getElem_mem hj_lt,
      hp₂.trans (prod_range_eq_list_prod _ (hw n _ (List.getElem_mem hj_lt)))⟩
  · have hsat : SatisfiesStd (fun _ ↦ 0) β ((Formula.ltInd (.fvar j') lenC).not) := by
      simp [lenC, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
        satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_not, evalIndTermAt_fvar,
        evalIndTermAt_app, hβ_i, hβ_j, hj_lt]
    rw [transFormula_of_isPureIndex_sat β hpure_lt hsat] at hp₁
    exact Or.inl (by rw [Set.mem_singleton_iff.mp hp₁, zero_mul])

/-! ### 3. Algebraic Pullback from $0/1$ Clauses to $\pm 1$ Parity Systems -/

private theorem totalDegree_aeval_le_of_le_one {σ τ : Type*}
    (f : σ → MvPolynomial τ ℝ) (hf : ∀ v, (f v).totalDegree ≤ 1)
    (p : MvPolynomial σ ℝ) :
    (aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd m.support fun v ↦ f v ^ m v).trans ?_
  have hsum : (∑ v ∈ m.support, (f v ^ m v).totalDegree) ≤ m.degree := by
    rw [Finsupp.degree]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    exact (totalDegree_pow (f v) (m v)).trans
      ((Nat.mul_le_mul_left (m v) (hf v)).trans (Nat.mul_one (m v)).le)
  exact hsum.trans (le_totalDegree hm)

/-- Forbidden-assignment factor $\frac{1}{2}(1 + (-1)^{\sigma(u)} Y_u)$ on $\pm 1$ variables. -/
private noncomputable def pmFactor {m : ℕ} (σ_sign : Fin m → Bool) (u : Fin m) :
    MvPolynomial (Fin m) ℝ :=
  C (1 / 2 : ℝ) * (1 + C ((-1 : ℝ) ^ (σ_sign u).toNat) * X u)

private theorem totalDegree_pmFactor_le {m : ℕ} (σ_sign : Fin m → Bool) (u : Fin m) :
    (pmFactor σ_sign u).totalDegree ≤ 1 := by
  dsimp only [pmFactor]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_X_le u

private theorem totalDegree_prod_pmFactor_le {m : ℕ} (S : Finset (Fin m))
    (σ_sign : Fin m → Bool) :
    (∏ u ∈ S, pmFactor σ_sign u).totalDegree ≤ S.card := by
  refine (totalDegree_finsetProd S _).trans ?_
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun u _ ↦ totalDegree_pmFactor_le σ_sign u

private theorem totalDegree_prod_X_le {m : ℕ} (S : Finset (Fin m)) :
    (∏ u ∈ S, (X u : MvPolynomial (Fin m) ℝ)).totalDegree ≤ S.card := by
  refine (totalDegree_finsetProd S _).trans ?_
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun u _ ↦ totalDegree_X_le u

/-- Telescoping $\pm 1$ identity: for any `S : Finset (Fin m)` and `σ_sign : Fin m → Bool`,
$(\prod_{u \in S} Y_u) \cdot \prod_{u \in S} \mathrm{pmFactor}(\sigma, u)$ equals
$(-1)^{\mathrm{parityOn}(S, \sigma)} \prod_{u \in S} \mathrm{pmFactor}(\sigma, u)$ modulo the
Boolean hypercube equations $Y_u^2 - 1$, with all products bounded in degree by $2|S| + 1$. -/
private theorem prod_X_mul_pmFactor_decomp {m : ℕ} (S : Finset (Fin m))
    (σ_sign : Fin m → Bool) :
    ∃ L : List (MvPolynomial (Fin m) ℝ × Fin m),
      (∏ u ∈ S, X u) * (∏ u ∈ S, pmFactor σ_sign u) =
        C ((-1 : ℝ) ^ (Cslib.parityOn S σ_sign).toNat) * (∏ u ∈ S, pmFactor σ_sign u) +
          (L.map fun p ↦ p.1 * (X p.2 ^ 2 - 1)).sum ∧
      ∀ p ∈ L, (p.1 * (X p.2 ^ 2 - 1)).totalDegree ≤ 2 * S.card + 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert u S hu ih =>
    obtain ⟨L, hId, hDeg⟩ := ih
    let su : ℝ := (-1 : ℝ) ^ (σ_sign u).toNat
    have hsu_sq : su * su = 1 := by dsimp only [su]; cases σ_sign u <;> norm_num
    have hone_var : X u * pmFactor σ_sign u =
        C su * pmFactor σ_sign u + C (su / 2 : ℝ) * (X u ^ 2 - 1) := by
      dsimp only [pmFactor]
      have hc1 : C (su / 2 : ℝ) = (C su * C (1 / 2 : ℝ) : MvPolynomial (Fin m) ℝ) := by
        rw [← map_mul]; congr 1; ring
      have hc2 : C su * C su = (1 : MvPolynomial (Fin m) ℝ) := by
        rw [← map_mul, hsu_sq, map_one]
      rw [hc1]
      calc
        X u * (C (1 / 2 : ℝ) * (1 + C su * X u))
          = C (1 / 2 : ℝ) * X u + C (1 / 2 : ℝ) * C su * X u ^ 2 := by ring
        _ = C (1 / 2 : ℝ) * (C su * C su) * X u + C (1 / 2 : ℝ) * C su * X u ^ 2 := by
              rw [hc2, mul_one]
        _ = C su * (C (1 / 2 : ℝ) * (1 + C su * X u)) +
              C su * C (1 / 2 : ℝ) * (X u ^ 2 - 1) := by ring
    let P_S := ∏ w ∈ S, pmFactor σ_sign w
    let X_S := ∏ w ∈ S, (X w : MvPolynomial (Fin m) ℝ)
    let headMul : MvPolynomial (Fin m) ℝ := C (su / 2 : ℝ) * X_S * P_S
    let L' : List (MvPolynomial (Fin m) ℝ × Fin m) :=
      (headMul, u) :: L.map (fun p ↦ (C su * pmFactor σ_sign u * p.1, p.2))
    refine ⟨L', ?_, ?_⟩
    · rw [Finset.prod_insert hu, Finset.prod_insert hu, Cslib.parityOn_insert hu,
      Cslib.BitString.neg_one_pow_toNat_xor, map_mul]
      change (X u * X_S) * (pmFactor σ_sign u * P_S) =
        (C su * C ((-1 : ℝ) ^ (Cslib.parityOn S σ_sign).toNat)) * (pmFactor σ_sign u * P_S) +
          (L'.map fun p ↦ p.1 * (X p.2 ^ 2 - 1)).sum
      have hmap_sum : ∀ L_sub : List (MvPolynomial (Fin m) ℝ × Fin m),
          ((L_sub.map fun p ↦ (C su * pmFactor σ_sign u * p.1, p.2)).map
            fun p ↦ p.1 * (X p.2 ^ 2 - 1)).sum =
            C su * pmFactor σ_sign u * (L_sub.map fun p ↦ p.1 * (X p.2 ^ 2 - 1)).sum := by
        intro L_sub
        induction L_sub with
        | nil => simp
        | cons p xs ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
          ring
      simp only [L', List.map_cons, List.sum_cons, hmap_sum L]
      calc
        (X u * X_S) * (pmFactor σ_sign u * P_S)
          = (X u * pmFactor σ_sign u) * (X_S * P_S) := by ring
        _ = (C su * pmFactor σ_sign u + C (su / 2 : ℝ) * (X u ^ 2 - 1)) * (X_S * P_S) := by
              rw [hone_var]
        _ = C su * pmFactor σ_sign u * (X_S * P_S) + headMul * (X u ^ 2 - 1) := by
              dsimp only [headMul]; ring
        _ = C su * pmFactor σ_sign u *
              (C ((-1 : ℝ) ^ (Cslib.parityOn S σ_sign).toNat) * P_S +
                (L.map fun p ↦ p.1 * (X p.2 ^ 2 - 1)).sum) +
              headMul * (X u ^ 2 - 1) := by rw [hId]
        _ = (C su * C ((-1 : ℝ) ^ (Cslib.parityOn S σ_sign).toNat)) * (pmFactor σ_sign u * P_S) +
              (headMul * (X u ^ 2 - 1) +
                C su * pmFactor σ_sign u * (L.map fun p ↦ p.1 * (X p.2 ^ 2 - 1)).sum) := by ring
    · intro p hp
      rw [Finset.card_insert_of_notMem hu]
      rcases List.mem_cons.mp hp with rfl | hmem
      · have hd_hm : headMul.totalDegree ≤ S.card + S.card := by
          dsimp only [headMul]
          refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (totalDegree_prod_pmFactor_le S _))
          refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_C, zero_add]
          exact totalDegree_prod_X_le S
        have hd_x2 : (X u ^ 2 - 1 : MvPolynomial (Fin m) ℝ).totalDegree ≤ 2 := by
          refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
          exact (totalDegree_pow _ _).trans (by have := totalDegree_X_le (R := ℝ) u; omega)
        have htot := (totalDegree_mul headMul (X u ^ 2 - 1)).trans (Nat.add_le_add hd_hm hd_x2)
        dsimp only
        omega
      · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hmem
        have heq_mul : (C su * pmFactor σ_sign u * p₀.1) * (X p₀.2 ^ 2 - 1) =
            (C su * pmFactor σ_sign u) * (p₀.1 * (X p₀.2 ^ 2 - 1)) := by ring
        rw [heq_mul]
        have hd1 : (C su * pmFactor σ_sign u).totalDegree ≤ 1 :=
          (totalDegree_mul _ _).trans (by
            rw [totalDegree_C, zero_add]; exact totalDegree_pmFactor_le _ _)
        have htot := (totalDegree_mul _ _).trans (Nat.add_le_add hd1 (hDeg p₀ hp₀))
        omega

/-- Extension of a local assignment `τ : S → Bool` by `false` outside `S`. -/
private def extParityAssign {m : ℕ} (S : Finset (Fin m)) (τ : S → Bool) (u : Fin m) : Bool :=
  if hu : u ∈ S then τ ⟨u, hu⟩ else false

/-- Clause on `ℕ` forbidding local assignment `τ : S → Bool`. -/
private noncomputable def forbidClause {m : ℕ} (S : Finset (Fin m)) (τ : S → Bool) :
    Cslib.Logic.PL.Clause ℕ :=
  S.toList.map fun u ↦ (u.val, !(extParityAssign S τ u))

/-- CNF encoding of a single parity equation `e : ParityEquation (Fin m)`. -/
private noncomputable def parityEqCNF {m : ℕ} (e : Cslib.Logic.PL.ParityEquation (Fin m)) :
    Cslib.Logic.PL.CNF ℕ :=
  ((Finset.univ : Finset (e.vars → Bool)).filter fun τ ↦
    Cslib.parityOn e.vars (extParityAssign e.vars τ) != e.rhs).toList.map (forbidClause e.vars)

/-- CNF encoding of a parity system `P : ParitySystem (Fin m)`. -/
private noncomputable def paritySystemCNF {m : ℕ} (P : Cslib.Logic.PL.ParitySystem (Fin m)) :
    Cslib.Logic.PL.CNF ℕ :=
  P.flatMap parityEqCNF

private theorem paritySystemCNF_unsat {m : ℕ} {P : Cslib.Logic.PL.ParitySystem (Fin m)}
    (hunsat : ∀ a : Fin m → Bool, ¬ P.Holds a) :
    ¬ (paritySystemCNF P).Satisfiable := by
  rintro ⟨σ, hσ⟩
  let a : Fin m → Bool := fun u ↦ σ u.val
  have hnot := hunsat a
  dsimp only [Cslib.Logic.PL.ParitySystem.Holds] at hnot
  push Not at hnot
  obtain ⟨e, he_mem, he_ne⟩ := hnot
  let τ : e.vars → Bool := fun u ↦ a u.1
  have hpar_eq : Cslib.parityOn e.vars (extParityAssign e.vars τ) = Cslib.parityOn e.vars a :=
    Cslib.parityOn_congr fun u hu ↦ by simp [extParityAssign, hu, τ]
  have hτ_mem : τ ∈ (Finset.univ : Finset (e.vars → Bool)).filter (fun τ' ↦
      Cslib.parityOn e.vars (extParityAssign e.vars τ') != e.rhs) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ τ, bne_iff_ne.mpr (hpar_eq.trans_ne he_ne)⟩
  have hcl_mem : forbidClause e.vars τ ∈ paritySystemCNF P :=
    List.mem_flatMap.mpr ⟨e, he_mem, List.mem_map.mpr ⟨τ, Finset.mem_toList.mpr hτ_mem, rfl⟩⟩
  have hcl_ev := (Cslib.Logic.PL.CNF.eval_eq_true_iff σ _).mp hσ _ hcl_mem
  obtain ⟨l, hl_mem, hl_ev⟩ := (Cslib.Logic.PL.Clause.eval_eq_true_iff σ _).mp hcl_ev
  obtain ⟨u, hu_list, rfl⟩ := List.mem_map.mp hl_mem
  have hu_S : u ∈ e.vars := Finset.mem_toList.mp hu_list
  simp only [extParityAssign, hu_S, ↓reduceDIte, τ, a] at hl_ev
  cases σ u.val <;> simp at hl_ev

private theorem paritySystemCNF_width_le {m W : ℕ} {P : Cslib.Logic.PL.ParitySystem (Fin m)}
    (hw : ∀ e ∈ P, e.vars.card ≤ W) :
    ∀ c ∈ paritySystemCNF P, c.length ≤ W := by
  intro c hc
  obtain ⟨e, he_mem, hc_eq⟩ := List.mem_flatMap.mp hc
  obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hc_eq
  simp only [forbidClause, List.length_map, Finset.length_toList]
  exact hw e he_mem

/-! ### 4. Main Counterexample Theorem (`not_tsos_refutes_all_resolution`) -/

/-- **Counterexample to Literal `\tsos` in Proposition `pro:simulate_resolution`**
(`BA-SoS-full-version.tex:3232` vs. `3213-3220`): there exists an explicit sequence
`C : ℕ → Cslib.Logic.PL.CNF ℕ` of CNF formulas such that every `C(n)` is refutable in Resolution
(`∃ s, (C n).RefutableInSize s`), yet $\mathsf{TSoS}$ does **not** prove
`∀ i, ¬ cnfSatFormula C i`. -/
theorem not_tsos_refutes_all_resolution (i : ℕ) :
    ∃ C : ℕ → Cslib.Logic.PL.CNF ℕ,
      (∀ n : ℕ, ∃ s : ℕ, (C n).RefutableInSize s) ∧
      ¬ TSoSProvable (.mkForallInd i (cnfSatFormula C i).not) := by
  classical
  have hex_P := fun n : ℕ ↦
    Cslib.Logic.PL.ParitySystem.exists_forall_sos_refutableInDegree_le (max n 2) (le_max_right n 2)
  let m_of (n : ℕ) : ℕ := (hex_P n).choose
  let P_of (n : ℕ) : Cslib.Logic.PL.ParitySystem (Fin (m_of n)) :=
    (hex_P n).choose_spec.2.choose
  have hP_width : ∀ n, ∀ e ∈ P_of n, e.vars.card ≤ 120 :=
    fun n ↦ (hex_P n).choose_spec.2.choose_spec.2.1
  have hP_unsat : ∀ n, ∀ a : Fin (m_of n) → Bool, ¬ (P_of n).Holds a :=
    fun n ↦ (hex_P n).choose_spec.2.choose_spec.2.2.1
  have hP_lb : ∀ n d, Cslib.Logic.PL.SOS.RefutableInDegree ((P_of n).toPolys ℝ) d →
      max n 2 ≤ 18000 * d :=
    fun n d hd ↦ (hex_P n).choose_spec.2.choose_spec.2.2.2 ℝ d hd
  let cnfSeq (n : ℕ) : Cslib.Logic.PL.CNF ℕ := paritySystemCNF (P_of n)
  have hC_width : ∀ n, ∀ c ∈ cnfSeq n, c.length ≤ 119 + 1 :=
    fun n ↦ paritySystemCNF_width_le (hP_width n)
  refine ⟨cnfSeq, fun n ↦ Cslib.Logic.PL.CNF.exists_refutableInSize_iff_not_satisfiable.mpr
    (paritySystemCNF_unsat (hP_unsat n)), fun htsos ↦ ?_⟩
  -- Step 1: Instantiate `∀ i, ¬ cnfSatFormula cnfSeq i` and deduce `¬ kCnfSatFormula 120`:
  have hf_lc : (cnfSatFormula cnfSeq i).IsLC := cnfSatFormula_isLC cnfSeq i
  have hnot_cnf_i : TSoSProvable (cnfSatFormula cnfSeq i).not := by
    have hop : (((cnfSatFormula cnfSeq i).not).closeInd 0 i).openInd 0 (.fvar i) =
        (cnfSatFormula cnfSeq i).not := by
      rw [Formula.openInd_closeInd (φ := (cnfSatFormula cnfSeq i).not) hf_lc i (.fvar i),
        Formula.substInd_eq_psubst, Function.update_eq_self]
      exact Formula.psubst_id _
    have hel := FOLProvable.forallInd_elim (Ax := TSoSAxiom)
      i (s := .fvar i) (body := ((cnfSatFormula cnfSeq i).not).closeInd 0 i)
      trivial (Formula.closeInd_isLCAt i (φ := (cnfSatFormula cnfSeq i).not) hf_lc)
    rw [hop] at hel
    exact .mp hel htsos
  have hk_props := kCnfSatFormula_props 120 cnfSeq i
  have hk_lc : (kCnfSatFormula 120 cnfSeq i).IsLC := hk_props.1
  have himp_fol : TSoSProvable ((kCnfSatFormula 120 cnfSeq i).imp (cnfSatFormula cnfSeq i)) :=
    (CtxNoRingQ.toFOL
      (CtxNoRingQ.imp_intro (tpcCtx_cnfSat_of_kCnfSat 120 cnfSeq i).toTSoSCtx)).toFOLProvable
      fun _ ha ↦ ha.toTSoSAxiom
  have hnot_k_i : TSoSProvable (kCnfSatFormula 120 cnfSeq i).not := by
    have h1 : TSoSProvable
        ((kCnfSatFormula 120 cnfSeq i).not.imp (kCnfSatFormula 120 cnfSeq i).not) :=
      .lem (φ := (kCnfSatFormula 120 cnfSeq i).not) hk_lc
    have h2 : TSoSProvable ((cnfSatFormula cnfSeq i).imp (kCnfSatFormula 120 cnfSeq i).not) :=
      .mp (.mp (.imp_s (φ := cnfSatFormula cnfSeq i) (ψ := (cnfSatFormula cnfSeq i).not)
          (χ := (kCnfSatFormula 120 cnfSeq i).not) hf_lc hf_lc hk_lc)
        (.absurd_imp (φ := cnfSatFormula cnfSeq i)
          (ψ := (kCnfSatFormula 120 cnfSeq i).not) hf_lc hk_lc))
        (.mp (.or_inr (φ := (cnfSatFormula cnfSeq i).not)
            (ψ := (cnfSatFormula cnfSeq i).not) hf_lc hf_lc)
          hnot_cnf_i)
    exact .mp (.or_elim h1 h2) himp_fol
  -- Step 2: Apply forward translation into constant-degree `SoS + Bool` refutations:
  obtain ⟨d, hd⟩ := transTSoS_sosBool hk_props.2.1 hnot_k_i
  let D : ℕ := d + 241
  let n : ℕ := 18000 * D + 2
  suffices href_n : Cslib.Logic.PL.SOS.RefutableInDegree ((P_of n).toPolys ℝ) D by
    have hle := hP_lb n D href_n
    omega
  -- Step 3: Pull back the degree-`d` `SoSBoolRefutable` certificate along `x_v ↦ (1 - Y_v) / 2`:
  let α_n := (Assignment.default ℝ).updateInd i n
  obtain ⟨L, sqL, hL, hsq, heq_sos⟩ := hd α_n
  let m := m_of n
  let P := P_of n
  let φMap : ℕ → MvPolynomial (Fin m) ℝ := fun v ↦
    if hv : v < m then C (1 / 2 : ℝ) * (1 - X ⟨v, hv⟩) else 0
  let Φ : MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ := aeval φMap
  have hφ_deg : ∀ v, (φMap v).totalDegree ≤ 1 := fun v ↦ by
    dsimp only [φMap]
    split_ifs with hv
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le _))
    · simp
  have hΦ_deg : ∀ q, (Φ q).totalDegree ≤ q.totalDegree :=
    totalDegree_aeval_le_of_le_one φMap hφ_deg
  -- Decompose `Φ (p.1 * p.2)` for every `p ∈ L` into `P.toPolys ℝ` combinations of degree `≤ D`:
  have hterm_decomp : ∀ p : MvPolynomial ℕ ℝ × MvPolynomial ℕ ℝ,
      p.2 ∈ transFormula α_n (kCnfSatFormula 120 cnfSeq i) ∪ boolAxiomSet ℕ ℝ ∧
        (p.1 * p.2).totalDegree ≤ d →
      ∃ Lp : List (MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ),
        (∀ r ∈ Lp, r.2 ∈ P.toPolys ℝ ∧ (r.1 * r.2).totalDegree ≤ D) ∧
        (Lp.map fun r ↦ r.1 * r.2).sum = Φ (p.1 * p.2) := by
    rintro ⟨q, f⟩ ⟨hf, hqf_deg⟩
    by_cases hqf0 : q * f = 0
    · exact ⟨[], by simp, by simp [hqf0]⟩
    have hq0 : q ≠ 0 := left_ne_zero_of_mul hqf0
    have hf0 : f ≠ 0 := right_ne_zero_of_mul hqf0
    have hq_deg : q.totalDegree ≤ d := by
      dsimp only at hqf_deg
      have hmul_eq := totalDegree_mul_of_isDomain hq0 hf0
      omega
    rcases hf with hf_tr | ⟨v, rfl⟩
    · rcases mem_transFormula_kCnfSatFormula 119 cnfSeq hC_width i n hf_tr with
        rfl | ⟨c, hc_mem, rfl⟩
      · exact False.elim (hf0 rfl)
      obtain ⟨e, he_mem, hc_eq⟩ := List.mem_flatMap.mp hc_mem
      obtain ⟨τ, hτ_mem, rfl⟩ := List.mem_map.mp hc_eq
      have he_card : e.vars.card ≤ 120 := hP_width n e he_mem
      let σ_sign := extParityAssign e.vars τ
      have hpar_ne : Cslib.parityOn e.vars σ_sign ≠ e.rhs :=
        bne_iff_ne.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hτ_mem)).2
      have hΦ_forbid : Φ (((forbidClause e.vars τ).map litFalsifiedPoly).prod) =
          ∏ u ∈ e.vars, pmFactor σ_sign u := by
        dsimp only [forbidClause]
        rw [map_list_prod, List.map_map, List.map_map]
        have hfn_eq : ((Φ ∘ litFalsifiedPoly) ∘ fun u : Fin m ↦ (u.val, !(σ_sign u))) =
            pmFactor σ_sign := by
          have hhalf :
              (1 : MvPolynomial (Fin m) ℝ) = C (1 / 2 : ℝ) + C (1 / 2 : ℝ) := by
            rw [← map_one (C : ℝ →+* MvPolynomial (Fin m) ℝ), ← map_add]; congr 1; norm_num
          have hsub : (1 : MvPolynomial (Fin m) ℝ) - C (1 / 2 : ℝ) = C (1 / 2 : ℝ) := by
            nth_rw 1 [hhalf]; ring
          funext u
          dsimp only [Function.comp_apply, Φ, litFalsifiedPoly, pmFactor, φMap]
          cases hsu : σ_sign u
          · simp only [Bool.not_false, ↓reduceIte, map_sub, map_one, aeval_X, u.isLt,
            ↓reduceDIte, Fin.eta, Bool.toNat_false, pow_zero]
            calc
              1 - C (1 / 2 : ℝ) * (1 - X u)
                = (1 - C (1 / 2 : ℝ)) + C (1 / 2 : ℝ) * X u := by ring
              _ = _ := by rw [hsub]; ring
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, aeval_X, u.isLt,
            ↓reduceDIte, Fin.eta, Bool.toNat_true, pow_one, map_neg, map_one]
            ring
        rw [hfn_eq]
        exact e.vars.prod_map_toList (pmFactor σ_sign)
      obtain ⟨Le, hLe_id, hLe_deg⟩ := prod_X_mul_pmFactor_decomp e.vars σ_sign
      let pfProd := ∏ u ∈ e.vars, pmFactor σ_sign u
      let parPoly := Cslib.Logic.PL.ParitySystem.parityPoly ℝ e.vars e.rhs
      let s_τ : ℝ := (-1 : ℝ) ^ (Cslib.parityOn e.vars σ_sign).toNat
      let s_rhs : ℝ := (-1 : ℝ) ^ e.rhs.toNat
      let δ : ℝ := s_τ - s_rhs
      have hδ_ne : δ ≠ 0 := by
        dsimp only [δ, s_τ, s_rhs]
        cases h1 : Cslib.parityOn e.vars σ_sign <;> cases h2 : e.rhs
        · exact False.elim (hpar_ne (h1.trans h2.symm))
        · norm_num
        · norm_num
        · exact False.elim (hpar_ne (h1.trans h2.symm))
      have hC_inv : (C δ⁻¹ * C δ : MvPolynomial (Fin m) ℝ) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hδ_ne, map_one]
      have hpar_id : parPoly * pfProd =
          C δ * pfProd + (Le.map fun r ↦ r.1 * (X r.2 ^ 2 - 1)).sum := by
        dsimp only [parPoly, Cslib.Logic.PL.ParitySystem.parityPoly, δ, s_rhs]
        rw [sub_mul, hLe_id, map_sub]
        ring
      let qf_img := Φ (q * ((forbidClause e.vars τ).map litFalsifiedPoly).prod)
      let headPair : MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ :=
        (C δ⁻¹ * qf_img, parPoly)
      let tailPairs : List (MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ) :=
        Le.map fun r ↦ (-(C δ⁻¹ * Φ q * r.1), X r.2 ^ 2 - 1)
      refine ⟨headPair :: tailPairs, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · refine ⟨Cslib.Logic.PL.ParitySystem.parityPoly_mem_toPolys (P := P)
            (S := e.vars) (b := e.rhs) (by simpa using he_mem), ?_⟩
          have hd_qf : (C δ⁻¹ * qf_img).totalDegree ≤ d :=
            (totalDegree_mul _ _).trans (by
              rw [totalDegree_C, zero_add]
              exact (hΦ_deg _).trans hqf_deg)
          have hd_par : parPoly.totalDegree ≤ 120 :=
            (Cslib.Logic.PL.ParitySystem.totalDegree_parityPoly_le (R := ℝ)
              e.vars e.rhs).trans he_card
          exact ((totalDegree_mul _ _).trans (Nat.add_le_add hd_qf hd_par)).trans (by omega)
        · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hmem
          refine ⟨Cslib.Logic.PL.ParitySystem.X_sq_sub_one_mem_toPolys P r₀.2, ?_⟩
          have hassoc : -(C δ⁻¹ * Φ q * r₀.1) * (X r₀.2 ^ 2 - 1) =
              -(C δ⁻¹ * Φ q) * (r₀.1 * (X r₀.2 ^ 2 - 1)) := by ring
          rw [hassoc]
          have hd_left : (-(C δ⁻¹ * Φ q)).totalDegree ≤ d := by
            rw [totalDegree_neg]
            exact (totalDegree_mul _ _).trans (by
              rw [totalDegree_C, zero_add]; exact (hΦ_deg q).trans hq_deg)
          have hd_right : (r₀.1 * (X r₀.2 ^ 2 - 1)).totalDegree ≤ 2 * e.vars.card + 1 :=
            hLe_deg r₀ hr₀
          have htot := (totalDegree_mul _ _).trans (Nat.add_le_add hd_left hd_right)
          omega
      · have hqf_split : qf_img = Φ q * pfProd := by
          dsimp only [qf_img, pfProd]
          rw [map_mul, hΦ_forbid]
        have htail_sum : ∀ L_sub : List (MvPolynomial (Fin m) ℝ × Fin m),
            ((L_sub.map fun r ↦ (-(C δ⁻¹ * Φ q * r.1), X r.2 ^ 2 - 1)).map
              fun r ↦ r.1 * r.2).sum =
              -(C δ⁻¹ * Φ q) * (L_sub.map fun r ↦ r.1 * (X r.2 ^ 2 - 1)).sum := by
          intro L_sub
          induction L_sub with
          | nil => simp
          | cons r rs ih =>
            rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
            ring
        simp only [headPair, tailPairs, List.map_cons, List.sum_cons, hqf_split]
        rw [htail_sum Le]
        calc
          C δ⁻¹ * (Φ q * pfProd) * parPoly +
              -(C δ⁻¹ * Φ q) * (Le.map fun r ↦ r.1 * (X r.2 ^ 2 - 1)).sum
            = C δ⁻¹ * Φ q * (parPoly * pfProd - (Le.map fun r ↦ r.1 * (X r.2 ^ 2 - 1)).sum) := by
                ring
          _ = C δ⁻¹ * Φ q * (C δ * pfProd) := by rw [hpar_id]; ring
          _ = (C δ⁻¹ * C δ) * (Φ q * pfProd) := by ring
          _ = Φ q * pfProd := by rw [hC_inv, one_mul]
          _ = qf_img := hqf_split.symm
    · by_cases hv : v < m
      · have hΦ_bool : Φ (X v ^ 2 - X v) = C (1 / 4 : ℝ) * (X ⟨v, hv⟩ ^ 2 - 1) := by
          have hc2 :
              (C (1 / 2 : ℝ) : MvPolynomial (Fin m) ℝ) = C (1 / 4 : ℝ) * C (2 : ℝ) := by
            rw [← map_mul]; congr 1; norm_num
          have hc2_sq :
              (C (1 / 2 : ℝ) : MvPolynomial (Fin m) ℝ) * C (1 / 2 : ℝ) = C (1 / 4 : ℝ) := by
            rw [← map_mul]; congr 1; norm_num
          have htwo : (C (2 : ℝ) : MvPolynomial (Fin m) ℝ) = 2 := map_ofNat C 2
          calc
            Φ (X v ^ 2 - X v)
              = (C (1 / 2 : ℝ) * (1 - X ⟨v, hv⟩)) ^ 2 - C (1 / 2 : ℝ) * (1 - X ⟨v, hv⟩) := by
                  dsimp only [Φ, φMap]; rw [map_sub, map_pow, aeval_X, dite_eq_left hv]
            _ = (C (1 / 2 : ℝ) * C (1 / 2 : ℝ)) * (1 - 2 * X ⟨v, hv⟩ + X ⟨v, hv⟩ ^ 2) -
                  C (1 / 2 : ℝ) * (1 - X ⟨v, hv⟩) := by ring
            _ = C (1 / 4 : ℝ) * (X ⟨v, hv⟩ ^ 2 - 1) := by rw [hc2_sq, hc2, htwo]; ring
        have hprod_eq : (Φ q * C (1 / 4 : ℝ)) * (X ⟨v, hv⟩ ^ 2 - 1) = Φ (q * (X v ^ 2 - X v)) := by
          rw [map_mul, hΦ_bool]; ring
        refine ⟨[(Φ q * C (1 / 4 : ℝ), X ⟨v, hv⟩ ^ 2 - 1)], ?_,
          by simp only [List.map_singleton, List.sum_singleton]; exact hprod_eq⟩
        intro r hr
        rw [List.mem_singleton.mp hr]
        refine ⟨Cslib.Logic.PL.ParitySystem.X_sq_sub_one_mem_toPolys P ⟨v, hv⟩, ?_⟩
        dsimp only
        rw [hprod_eq]
        exact ((hΦ_deg _).trans hqf_deg).trans (Nat.le_add_right d 241)
      · have hΦ_bool0 : Φ (X v ^ 2 - X v) = 0 := by
          dsimp only [Φ]
          rw [map_sub, map_pow, aeval_X]
          dsimp only [φMap]
          rw [dite_eq_right hv]
          ring
        exact ⟨[], by simp, by simp [map_mul, hΦ_bool0]⟩
  -- Concatenate the per-term lists across `L`:
  have hL_all : ∀ L₀ : List (MvPolynomial ℕ ℝ × MvPolynomial ℕ ℝ),
      (∀ p ∈ L₀, p.2 ∈ transFormula α_n (kCnfSatFormula 120 cnfSeq i) ∪ boolAxiomSet ℕ ℝ ∧
        (p.1 * p.2).totalDegree ≤ d) →
      ∃ L' : List (MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ),
        (∀ r ∈ L', r.2 ∈ P.toPolys ℝ ∧ (r.1 * r.2).totalDegree ≤ D) ∧
        (L'.map fun r ↦ r.1 * r.2).sum = Φ ((L₀.map fun p ↦ p.1 * p.2).sum) := by
    intro L₀
    induction L₀ with
    | nil => intro _; exact ⟨[], by simp, by simp⟩
    | cons p L₀ ih =>
      intro hL₀
      obtain ⟨Lp, hLp_mem, hLp_sum⟩ := hterm_decomp p (hL₀ p List.mem_cons_self)
      obtain ⟨Lrest, hLr_mem, hLr_sum⟩ :=
        ih (fun p' hp' ↦ hL₀ p' (List.mem_cons_of_mem _ hp'))
      refine ⟨Lp ++ Lrest, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with h1 | h2
        · exact hLp_mem r h1
        · exact hLr_mem r h2
      · simp [List.map_append, List.sum_append, hLp_sum, hLr_sum, map_add]
  obtain ⟨L_final, hLf_mem, hLf_sum⟩ := hL_all L hL
  let sq_final : List (ℝ × MvPolynomial (Fin m) ℝ) := sqL.map fun s ↦ ((1 : ℝ), Φ s)
  refine Cslib.Logic.PL.SOS.RefutableInDegree.of_list L_final hLf_mem sq_final
    (List.forall_mem_map.mpr fun _ _ ↦ zero_le_one)
    (List.forall_mem_map.mpr fun s hs ↦
      (Nat.mul_le_mul_left 2 (hΦ_deg s)).trans ((hsq s hs).trans (Nat.le_add_right d 241))) ?_
  have hsq_sum : (sq_final.map fun p ↦ C p.1 * p.2 ^ 2).sum =
      Φ ((sqL.map fun s ↦ s ^ 2).sum) := by
    dsimp only [sq_final]
    rw [List.map_map, map_list_sum, List.map_map]
    congr 1; refine List.map_congr_left fun s _ ↦ by simp
  rw [hLf_sum, hsq_sum, ← map_add, heq_sos, map_neg, map_one]

end Papers.arxiv_2105_07531
