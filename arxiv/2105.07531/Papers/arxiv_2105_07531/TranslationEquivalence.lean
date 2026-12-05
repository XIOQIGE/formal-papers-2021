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

public import Papers.arxiv_2105_07531.FormalSoundness
public import Papers.arxiv_2105_07531.FormulaEvaluation

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Translation Equivalence for $\mathsf{TPC}_{\mathcal{R}}$ and $\mathsf{TSoS}$ (§7.4 & §8)

This module completes Section 7 (`BA-SoS-full-version.tex:2705-2713`, `3025-3037`) and Section 8
(`BA-SoS-full-version.tex:3044-3125`) of *First-Order Reasoning and Efficient Semi-Algebraic Proofs*
(`arXiv:2105.07531`) by Fedor Part, Neil Thapen, and Iddo Tzameret:

* `the_PCrad_completeness`, `the_PCrad_completeness_tpc`: **Theorem `the:PCrad_completeness`**
  (`BA-SoS-full-version.tex:2705-2713`) over any integral domain `R`, plus the full field-level
  biconditional `pcrad_refutable_iff_tpcNoRingQProvable` and infinite-field biconditional
  `pcrad_refutable_iff_tpcProvable_infinite`;
* `TSoSAxiomNoRingQ`, `TSoSCtx`: ring-quantifier-free deduction context for $\mathsf{TSoS}$;
* `tsos_prop_soundness_sosBool`, `the_SoS_translation`: **Theorem `the:SoS_translation`**
  (`BA-SoS-full-version.tex:3074-3080`), establishing the exact equivalence between constant-degree
  $\mathsf{SoS + Bool}$ refutability of $\langle \varphi \rangle_{[i \mapsto n]}$ and provability
  of $\forall i\, \neg \varphi(i)$ in $\mathsf{TSoS}$.

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.TSoSAxiomNoRingQ`: ring-quantifier-free axiom schema of
  $\mathsf{TSoS}$.
* `Papers.arxiv_2105_07531.TSoSCtx`: context deduction relation for `TSoSAxiomNoRingQ`.

## Main results

* `Papers.arxiv_2105_07531.the_PCrad_completeness`: Theorem `the:PCrad_completeness`.
* `Papers.arxiv_2105_07531.pcrad_refutable_iff_tpcNoRingQProvable`: bidirectional equivalence
  between constant-degree `PCRad` refutability and `TPCNoRingQProvable`.
* `Papers.arxiv_2105_07531.tsos_prop_soundness_sosBool`: converse direction of
  Theorem `the:SoS_translation`.
* `Papers.arxiv_2105_07531.the_SoS_translation`: Theorem `the:SoS_translation`.
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

/-! ### 1. Theorem `the:PCrad_completeness` & Bidirectional Equivalence (§7.4) -/

private theorem tpcNoRingQ_mkForallInd_of_provable {R : Type*} [CommRing R] (i : ℕ)
    {φ : Formula R} (hprov : TPCNoRingQProvable R φ) :
    TPCNoRingQProvable R (.mkForallInd i φ) := by
  have hLC : φ.IsLC := hprov.isLC fun _ ha ↦ ha.isLC
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hop : (φ.closeInd 0 i).openInd 0 (.fvar i) = φ := by
    rw [φ.openInd_closeInd hLC i (.fvar i), Formula.substInd_eq_psubst, Function.update_eq_self]
    exact φ.psubst_id
  refine CtxNoRingQ.toFOL
    (CtxNoRingQ.forallInd_intro hAx i i (hLC.closeInd_isLCAt i) (by simp)
      (Formula.notMem_freeIndVars_closeInd_self φ 0 i) ?_)
  rw [hop]
  exact CtxNoRingQ.ofFOL hAx (by simp) hprov

private theorem tpcNoRingQ_elim_mkForallInd {R : Type*} [CommRing R] {i : ℕ} {φ : Formula R}
    (hLC : φ.IsLC) (hprov : TPCNoRingQProvable R (.mkForallInd i φ)) :
    TPCNoRingQProvable R φ := by
  have hop : (φ.closeInd 0 i).openInd 0 (.fvar i) = φ := by
    rw [φ.openInd_closeInd hLC i (.fvar i), Formula.substInd_eq_psubst, Function.update_eq_self]
    exact φ.psubst_id
  have hel := FOLProvableNoRingQ.forallInd_elim (Ax := TPCAxiomNoRingQ R)
    i (s := .fvar i) (body := φ.closeInd 0 i) trivial (hLC.closeInd_isLCAt i)
  rw [hop] at hel
  exact .mp hel hprov

private theorem folProvable_elim_mkForallInd {R : Type*} {Ax : Formula R → Prop} {i : ℕ}
    {φ : Formula R} (hLC : φ.IsLC) (hprov : FOLProvable Ax (.mkForallInd i φ)) :
    FOLProvable Ax φ := by
  have hop : (φ.closeInd 0 i).openInd 0 (.fvar i) = φ := by
    rw [φ.openInd_closeInd hLC i (.fvar i), Formula.substInd_eq_psubst, Function.update_eq_self]
    exact φ.psubst_id
  have hel := FOLProvable.forallInd_elim (Ax := Ax)
    i (s := .fvar i) (body := φ.closeInd 0 i) trivial (hLC.closeInd_isLCAt i)
  rw [hop] at hel
  exact .mp hel hprov

private theorem folProvable_mkForallInd_of_provable {R : Type*} {Ax : Formula R → Prop}
    (hAx : ∀ χ, Ax χ → χ.IsLC) (i : ℕ) {φ : Formula R} (hprov : FOLProvable Ax φ) :
    FOLProvable Ax (.mkForallInd i φ) := by
  have hLC : φ.IsLC := hprov.isLC hAx
  have hop : (φ.closeInd 0 i).openInd 0 (.fvar i) = φ := by
    rw [φ.openInd_closeInd hLC i (.fvar i), Formula.substInd_eq_psubst, Function.update_eq_self]
    exact φ.psubst_id
  have himp : FOLProvable Ax ((Formula.verum R).imp ((φ.closeInd 0 i).openInd 0 (.fvar i))) := by
    rw [hop]
    exact .mp (.or_inr (Formula.verum_isLC R) hLC) hprov
  have hvi : i ∉ (Formula.verum R).freeIndVars := by
    simp [Formula.verum_eq_eqInd, IndTerm.zero_eq_const, IndTerm.const_eq_app,
      Formula.freeIndVars_eqInd, IndTerm.freeIndVars_app]
  exact .mp (.genInd i i (Formula.verum_isLC R) (hLC.closeInd_isLCAt i) hvi
    (Formula.notMem_freeIndVars_closeInd_self φ 0 i) himp) (.eqInd_refl IndTerm.zero_isLC)

/-- **Theorem `the:PCrad_completeness`** (`BA-SoS-full-version.tex:2705-2713`, proved directly in
`TPCNoRingQProvable R`): let `φ` be any locally closed $\Phi_=^{\mathcal{R}}$ formula over an
integral domain `R` with no ring quantifiers, no free ring variables, and `i` as its only free index
variable (`φ.freeIndVars ⊆ {i}`). If there exists a fixed degree `d` such that every set of
equations $\langle \varphi \rangle_{[i \mapsto n]}$ is refutable in
$\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$ in degree `d`, then
$\mathsf{TPC}_{\mathcal{R}} \vdash \forall i\, \neg \varphi(i)$ without ring quantifiers. -/
theorem the_PCrad_completeness {R : Type*} [CommRing R] [IsDomain R] {i : ℕ} {φ : Formula R}
    (hLC : φ.IsLC) (hφ : φ.IsIndPC) (hno : φ.NoRingQuantifiers) (hfr : φ.freeRingVars = ∅)
    (hfi : φ.freeIndVars ⊆ {i})
    (href : ∃ d : ℕ, ∀ n : ℕ,
      PCRadRefutable (transFormula ((Assignment.default R).updateInd i n) φ) d) :
    TPCNoRingQProvable R (.mkForallInd i φ.not) := by
  classical
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  obtain ⟨d, hd⟩ := href
  let D : ℕ := max d φ.eqDeg
  have hinj_i : Function.Injective (![i] : Fin 1 → ℕ) := fun a b _ ↦ Subsingleton.elim a b
  let S_seq (m c : ℕ) : MvPolynomial ℕ R :=
    selectTransPoly (assignOfVars R ![i] ![m]) φ c
  have hrange_eq : ∀ m : ℕ,
      transFormula ((Assignment.default R).updateInd i m) φ = Set.range (S_seq m) := fun m ↦ by
    have htr_cg : transFormula ((Assignment.default R).updateInd i m) φ =
        transFormula (assignOfVars R ![i] ![m]) φ :=
      transFormula_congr
        (fun x hx ↦ by
          rw [Finset.mem_singleton.mp (hfi hx)]
          have h := assignOfVars_ind_apply R hinj_i ![m] 0
          simpa using h.symm)
        (fun y hy ↦ by rw [hfr] at hy; exact False.elim (Finset.notMem_empty y hy))
    exact htr_cg.trans (transFormula_eq_range_selectTransPoly hφ hno _)
  have hS_deg : ∀ m c : ℕ, (S_seq m c).totalDegree ≤ D := fun m c ↦
    (totalDegree_le_eqDeg_of_mem_transFormula hφ _
      (selectTransPoly_mem_transFormula hφ hno _ _)).trans (le_max_right _ _)
  have hex_s : ∀ m : ℕ, ∃ s_m : ℕ, PCRadRefutable { p | ∃ c ≤ s_m, p = S_seq m c } D := by
    intro m
    obtain ⟨ls, hls, h1, hdeg_ls⟩ := hd m
    rw [hrange_eq m] at hls
    obtain ⟨S', hsub, hls'⟩ := pcradProof_iff_exists_finset.mp hls
    let cOf : { p // p ∈ S' } → ℕ := fun p ↦ Classical.choose (hsub p.2)
    let s_m : ℕ := S'.attach.sup cOf
    refine ⟨s_m, ls, hls'.mono fun p hp ↦ ?_, h1, hdeg_ls.trans (le_max_left _ _)⟩
    have hc_le : cOf ⟨p, hp⟩ ≤ s_m := Finset.le_sup (f := cOf) (Finset.mem_attach _ _)
    exact ⟨cOf ⟨p, hp⟩, hc_le, (Classical.choose_spec (hsub hp)).symm⟩
  let s (m : ℕ) : ℕ := (hex_s m).choose
  have hs_ref : ∀ m : ℕ, PCRadRefutable { p | ∃ c ≤ s m, p = S_seq m c } D :=
    fun m ↦ (hex_s m).choose_spec
  have hsound := the_prop_soundness_PCrad 0 0 D s S_seq (fun m c _ ↦ hS_deg m c) hs_ref
  -- Derive `¬ φ` in `TPCNoRingQProvable R`, then close over `i`:
  suffices hnot_φ : TPCNoRingQProvable R φ.not from tpcNoRingQ_mkForallInd_of_provable i hnot_φ
  refine CtxNoRingQ.toFOL (CtxNoRingQ.not_intro hAx ?_)
  let Γ : List (Formula R) := [φ]
  have hΓ : ∀ ψ ∈ Γ, ψ.IsLC := List.forall_mem_singleton.mpr hLC
  let exBody_m : Formula R :=
    (Formula.leInd R (.bvar 0) (.app 1 (fun u ↦ s (u 0)) (fun _ ↦ .bvar 1))).and
      ((Formula.eqRing
        (polyFamilyEvalTerm D (fun w ↦ S_seq (w 0) (w 1)) ![.bvar 1, .bvar 0])
        (.zero R)).not)
  have hex_outer_lc : (Formula.existsInd 0 exBody_m).IsLCAt 1 0 := by
    have hfull := hsound.isLC hAx
    exact hfull
  have hel_i := CtxNoRingQ.forallInd_elim hAx 0 (s := .fvar i) trivial hex_outer_lc
    (CtxNoRingQ.ofFOL hAx hΓ hsound)
  let s_i : IndTerm := .app 1 (fun u ↦ s (u 0)) (fun _ ↦ .fvar i)
  let exBody_i : Formula R :=
    (Formula.leInd R (.bvar 0) s_i).and
      ((Formula.eqRing
        (polyFamilyEvalTerm D (fun w ↦ S_seq (w 0) (w 1)) ![.fvar i, .bvar 0])
        (.zero R)).not)
  have hop_i : (Formula.existsInd 0 exBody_m).openInd 0 (.fvar i) = .existsInd 0 exBody_i := by
    dsimp only [exBody_m, exBody_i, s_i, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
      Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
    congr 1; congr 1
    · dsimp only [Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.one_eq_const, IndTerm.const_eq_app, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
      Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing,
      IndTerm.openInd_fvar, IndTerm.openInd_bvar, IndTerm.openInd_app]
      congr 1
      · congr 1; funext q; by_cases hq : q.val = 0
        · simp [hq, IndTerm.openInd_bvar]
        · simp only [hq, ↓reduceIte, IndTerm.openInd_app]; congr 1; funext z
          by_cases hz : z.val = 0
          · simp [hz, IndTerm.openInd_bvar, IndTerm.openInd_app]
          · simp only [hz, ↓reduceIte,
            IndTerm.openInd_app]; congr 1; funext x; exact Fin.elim0 x
      · congr 1; funext x; exact Fin.elim0 x
    · rw [polyFamilyEvalTerm_openInd D 1 _ _ (u := .fvar i) trivial,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 1) (.fvar i)]
      congr 1; congr 1; congr 1; funext q; fin_cases q <;> rfl
  rw [hop_i] at hel_i
  have hex_i_lc : exBody_i.IsLCAt 1 0 := by
    have h := Formula.openInd_isLCAt hex_outer_lc (u := .fvar i) trivial
    rwa [hop_i] at h
  let j := freshVarOfFinset ({i} ∪ φ.freeIndVars ∪ exBody_i.freeIndVars)
  have hj_not : j ∉ {i} ∪ φ.freeIndVars ∪ exBody_i.freeIndVars := freshVarOfFinset_notMem _
  have hj_φ : j ∉ φ.freeIndVars :=
    fun h ↦ hj_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hj_ex : j ∉ exBody_i.freeIndVars := fun h ↦ hj_not (Finset.mem_union_right _ h)
  have hj_fls : j ∉ (Formula.falsum R).freeIndVars := by
    simp [Formula.falsum_eq_not_verum, Formula.verum_eq_eqInd, IndTerm.zero_eq_const,
      IndTerm.const_eq_app, Formula.freeIndVars_eqInd, Formula.freeIndVars_not,
      IndTerm.freeIndVars_app]
  refine CtxNoRingQ.existsInd_elim hAx 0 j hex_i_lc
    (fun χ hχ ↦ by rw [List.mem_singleton.mp hχ]; exact hj_φ) hj_ex hj_fls hel_i ?_
  have hop_j : exBody_i.openInd 0 (.fvar j) =
      (Formula.leInd R (.fvar j) s_i).and
        ((Formula.eqRing
          (polyFamilyEvalTerm D (fun w ↦ S_seq (w 0) (w 1)) ![.fvar i, .fvar j])
          (.zero R)).not) := by
    change ((Formula.leInd R (.bvar 0) s_i).openInd 0 (.fvar j)).and _ = _
    have hsi_lc : s_i.IsLC := fun _ ↦ trivial
    rw [openInd_leInd_bvar0 hsi_lc]
    dsimp only [Formula.not, Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
      Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
      Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
    rw [polyFamilyEvalTerm_openInd D 0 _ _ (u := .fvar j) trivial,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar j)]
    congr 2; congr 1; congr 1; funext q; fin_cases q <;> simp [IndTerm.openInd_fvar,
      IndTerm.openInd_bvar]
  rw [hop_j]
  let Δ : List (Formula R) :=
    ((Formula.leInd R (.fvar j) s_i).and
      ((Formula.eqRing
        (polyFamilyEvalTerm D (fun w ↦ S_seq (w 0) (w 1)) ![.fvar i, .fvar j])
        (.zero R)).not)) :: Γ
  have hΔ : ∀ ψ ∈ Δ, ψ.IsLC := List.forall_mem_cons.mpr
    ⟨⟨Formula.leInd_isLC (R := R) (s₁ := .fvar j) trivial (fun _ ↦ trivial),
      ⟨polyEvalTerm_isLCAt D _ _ (fun q ↦ by fin_cases q <;> trivial), RingTerm.zero_isLC R⟩⟩, hΓ⟩
  have hneq_zero : TPCCtx R Δ
      ((Formula.eqRing (polyFamilyEvalTerm D (fun w ↦ S_seq (w 0) (w 1)) ![.fvar i, .fvar j])
        (.zero R)).not) :=
    CtxNoRingQ.and_right hAx (CtxNoRingQ.hyp hΔ List.mem_cons_self)
  have hφ_Δ : TPCCtx R Δ φ :=
    CtxNoRingQ.hyp hΔ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hf_zero := formula_selectTransPoly_eval_zero hinj_i hφ hno hfr
    (fun x hx ↦ ⟨0, by simp [Finset.mem_singleton.mp (hfi hx)]⟩) hφ_Δ (u_c := .fvar j) trivial
  have hsnoc_ij_lc : ∀ q : Fin 2,
      (Fin.snoc (α := fun _ ↦ IndTerm) (fun r : Fin 1 ↦ .fvar (![i] r)) (.fvar j) q).IsLC :=
    snoc_isLCAt (fun _ ↦ trivial) trivial
  have hpad_D := lm_eval_deg_eq hΔ D φ.eqDeg
    (fun w : Fin 2 → ℕ ↦
      selectTransPoly (assignOfVars R ![i] (fun r ↦ w r.castSucc)) φ (w (Fin.last 1)))
    (fun w ↦ (totalDegree_le_eqDeg_of_mem_transFormula hφ _
      (selectTransPoly_mem_transFormula hφ hno _ _)).trans (le_max_right _ _))
    (fun w ↦ totalDegree_le_eqDeg_of_mem_transFormula hφ _
      (selectTransPoly_mem_transFormula hφ hno _ _))
    hsnoc_ij_lc
  have hfam_eq : (fun w : Fin 2 → ℕ ↦ S_seq (w 0) (w 1)) =
      fun w : Fin 2 → ℕ ↦
        selectTransPoly (assignOfVars R ![i] (fun r ↦ w r.castSucc)) φ (w (Fin.last 1)) := by
    funext w
    dsimp only [S_seq]
    congr 2
    funext r; fin_cases r; rfl
  have hargs_eq : (![IndTerm.fvar i, .fvar j] : Fin 2 → IndTerm) =
      Fin.snoc (fun r : Fin 1 ↦ .fvar (![i] r)) (.fvar j) := by
    funext q; fin_cases q <;> rfl
  rw [← hfam_eq, ← hargs_eq] at hpad_D hf_zero
  exact CtxNoRingQ.exfalso hAx (tpc_eqRing_trans hpad_D hf_zero) hneq_zero (Formula.falsum_isLC R)

/-- **Theorem `the:PCrad_completeness`** lifted to full `TPCProvable R`
(`BA-SoS-full-version.tex:2705-2713`). -/
theorem the_PCrad_completeness_tpc {R : Type*} [CommRing R] [IsDomain R] {i : ℕ} {φ : Formula R}
    (hLC : φ.IsLC) (hφ : φ.IsIndPC) (hno : φ.NoRingQuantifiers) (hfr : φ.freeRingVars = ∅)
    (hfi : φ.freeIndVars ⊆ {i})
    (href : ∃ d : ℕ, ∀ n : ℕ,
      PCRadRefutable (transFormula ((Assignment.default R).updateInd i n) φ) d) :
    TPCProvable R (.mkForallInd i φ.not) :=
  (the_PCrad_completeness hLC hφ hno hfr hfi href).toTPCProvable

/-- **Bidirectional Translation Equivalence for Ring-Quantifier-Free $\mathsf{TPC}_{\mathcal{R}}$**
(combining Theorem `thm:transTPC` and Theorem `the:PCrad_completeness` over any field `R`):
uniform constant-degree `PCRad` refutability of $\langle \varphi \rangle_{[i \mapsto n]}$ is
equivalent to provability of $\forall i\, \neg \varphi(i)$ in `TPCNoRingQProvable R`. -/
theorem pcrad_refutable_iff_tpcNoRingQProvable {R : Type*} [Field R] {i : ℕ} {φ : Formula R}
    (hLC : φ.IsLC) (hφ : φ.IsIndPC) (hno : φ.NoRingQuantifiers) (hfr : φ.freeRingVars = ∅)
    (hfi : φ.freeIndVars ⊆ {i}) :
    (∃ d : ℕ, ∀ n : ℕ,
      PCRadRefutable (transFormula ((Assignment.default R).updateInd i n) φ) d) ↔
      TPCNoRingQProvable R (.mkForallInd i φ.not) := by
  refine ⟨the_PCrad_completeness hLC hφ hno hfr hfi, fun hprov ↦ ?_⟩
  obtain ⟨d, hd⟩ := transTPC_noRingQ hφ (tpcNoRingQ_elim_mkForallInd hLC hprov)
  exact ⟨d, fun n ↦ hd ((Assignment.default R).updateInd i n)⟩

/-- **Bidirectional Translation Equivalence for Full $\mathsf{TPC}_{\mathcal{R}}$ over an Infinite
Field** (combining `transTPC_field_infinite` and `the_PCrad_completeness_tpc`). -/
theorem pcrad_refutable_iff_tpcProvable_infinite {R : Type*} [Field R] [Infinite R] {i : ℕ}
    {φ : Formula R} (hLC : φ.IsLC) (hφ : φ.IsIndPC) (hno : φ.NoRingQuantifiers)
    (hfr : φ.freeRingVars = ∅) (hfi : φ.freeIndVars ⊆ {i}) :
    (∃ d : ℕ, ∀ n : ℕ,
      PCRadRefutable (transFormula ((Assignment.default R).updateInd i n) φ) d) ↔
      TPCProvable R (.mkForallInd i φ.not) := by
  refine ⟨the_PCrad_completeness_tpc hLC hφ hno hfr hfi, fun hprov ↦ ?_⟩
  obtain ⟨d, hd⟩ := transTPC_field_infinite hφ (folProvable_elim_mkForallInd hLC hprov)
  exact ⟨d, fun n ↦ hd ((Assignment.default R).updateInd i n)⟩

/-! ### 2. Section 8: Translations To and From Constant-Degree $\mathsf{SoS}$ (`sec:TSoS`) -/

/-- Ring-quantifier-free axiom set of $\mathsf{TSoS}$, allowing reuse of `CtxNoRingQ` combinators
for $\mathsf{TSoS}$ deductions. -/
inductive TSoSAxiomNoRingQ : Formula ℝ → Prop
  | tpc {φ : Formula ℝ} (h : TPCAxiomNoRingQ ℝ φ) : TSoSAxiomNoRingQ φ
  | boolean {s : IndTerm} (hs : s.IsLC) :
      TSoSAxiomNoRingQ (.eqRing (.mul (.oracle s) (.sub (.one ℝ) (.oracle s))) (.zero ℝ))
  | sos (v : ℕ) {s_j s_n : IndTerm} {body : RingTerm ℝ}
      (hj : s_j.IsLC) (hn : s_n.IsLC) (hb : body.IsLCAt 1 0) :
      TSoSAxiomNoRingQ (((Formula.eqRing (.bigSum v s_n (.sq body)) (.zero ℝ)).and
        (.ltInd s_j s_n)).imp (.eqRing (body.openInd 0 s_j) (.zero ℝ)))

theorem TSoSAxiomNoRingQ.isLC {φ : Formula ℝ} (h : TSoSAxiomNoRingQ φ) : φ.IsLC := by
  cases h with
  | tpc ht => exact ht.isLC
  | boolean hs => exact ⟨⟨hs, ⟨RingTerm.one_isLC ℝ, hs⟩⟩, RingTerm.zero_isLC ℝ⟩
  | sos _ hj hn hb =>
    exact ⟨⟨⟨⟨hn, ⟨hb, hb⟩⟩, RingTerm.zero_isLC ℝ⟩, Formula.ltInd_isLC hj hn⟩,
      ⟨RingTerm.openInd_isLCAt hb hj, RingTerm.zero_isLC ℝ⟩⟩

theorem TSoSAxiomNoRingQ.toTSoSAxiom {φ : Formula ℝ} (h : TSoSAxiomNoRingQ φ) :
    TSoSAxiom φ := by
  cases h with
  | tpc ht => exact .tpc ht.toTPCAxiom
  | boolean hs => exact .boolean hs
  | sos v hj hn hb => exact .sos v hj hn hb

/-- Context deduction relation for `TSoSAxiomNoRingQ`. -/
abbrev TSoSCtx (Γ : List (Formula ℝ)) (φ : Formula ℝ) : Prop :=
  CtxNoRingQ TSoSAxiomNoRingQ Γ φ

theorem FOLProvableNoRingQ.mapAx {R : Type*} {Ax₁ Ax₂ : Formula R → Prop}
    (f : ∀ χ, Ax₁ χ → Ax₂ χ) {φ : Formula R} (h : FOLProvableNoRingQ Ax₁ φ) :
    FOLProvableNoRingQ Ax₂ φ := by
  induction h with
  | ax ha => exact .ax (f _ ha)
  | lem hφ => exact .lem hφ
  | imp_s h₁ h₂ h₃ => exact .imp_s h₁ h₂ h₃
  | or_inl h₁ h₂ => exact .or_inl h₁ h₂
  | or_inr h₁ h₂ => exact .or_inr h₁ h₂
  | or_elim _ _ i₁ i₂ => exact .or_elim i₁ i₂
  | not_not_elim hφ => exact .not_not_elim hφ
  | absurd_imp h₁ h₂ => exact .absurd_imp h₁ h₂
  | and_intro_imp h₁ h₂ => exact .and_intro_imp h₁ h₂
  | and_left h₁ h₂ => exact .and_left h₁ h₂
  | and_right h₁ h₂ => exact .and_right h₁ h₂
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂
  | forallInd_elim v hs hb => exact .forallInd_elim v hs hb
  | existsInd_intro v hs hb => exact .existsInd_intro v hs hb
  | genInd v i' hψ hb hi₁ hi₂ _ ih => exact .genInd v i' hψ hb hi₁ hi₂ ih
  | existsInd_elim v i' hb hψ hi₁ hi₂ _ ih => exact .existsInd_elim v i' hb hψ hi₁ hi₂ ih
  | eqInd_refl hs => exact .eqInd_refl hs
  | eqRing_refl ht => exact .eqRing_refl ht
  | eqInd_symm h₁ h₂ => exact .eqInd_symm h₁ h₂
  | eqRing_symm h₁ h₂ => exact .eqRing_symm h₁ h₂
  | eqInd_trans h₁ h₂ h₃ => exact .eqInd_trans h₁ h₂ h₃
  | eqRing_trans h₁ h₂ h₃ => exact .eqRing_trans h₁ h₂ h₃
  | congr_indApp k g h₁ h₂ => exact .congr_indApp k g h₁ h₂
  | congr_ringApp k g h₁ h₂ => exact .congr_ringApp k g h₁ h₂
  | congr_oracle h₁ h₂ => exact .congr_oracle h₁ h₂
  | congr_add h₁ h₁' h₂ h₂' => exact .congr_add h₁ h₁' h₂ h₂'
  | congr_neg h₁ h₂ => exact .congr_neg h₁ h₂
  | congr_mul h₁ h₁' h₂ h₂' => exact .congr_mul h₁ h₁' h₂ h₂'
  | congr_bigSum_bound v h₁ h₂ hb => exact .congr_bigSum_bound v h₁ h₂ hb

theorem TPCCtx.toTSoSCtx {Γ : List (Formula ℝ)} {φ : Formula ℝ} (h : TPCCtx ℝ Γ φ) :
    TSoSCtx Γ φ :=
  ⟨h.1, h.2.1, h.2.2.mapAx fun _ ha ↦ .tpc ha⟩

theorem tsos_eqRing_trans {Γ : List (Formula ℝ)} {t₁ t₂ t₃ : RingTerm ℝ}
    (h₁ : TSoSCtx Γ (.eqRing t₁ t₂)) (h₂ : TSoSCtx Γ (.eqRing t₂ t₃)) :
    TSoSCtx Γ (.eqRing t₁ t₃) := by
  have hAx : ∀ χ, TSoSAxiomNoRingQ χ → χ.IsLC := fun _ ha ↦ ha.isLC
  exact CtxNoRingQ.mp hAx
    (CtxNoRingQ.ofFOL hAx h₁.1 (.eqRing_trans h₁.2.1.1 h₁.2.1.2 h₂.2.1.2))
    (CtxNoRingQ.and_intro hAx h₁ h₂)

theorem tsos_eqRing_symm {Γ : List (Formula ℝ)} {t₁ t₂ : RingTerm ℝ}
    (h : TSoSCtx Γ (.eqRing t₁ t₂)) : TSoSCtx Γ (.eqRing t₂ t₁) := by
  have hAx : ∀ χ, TSoSAxiomNoRingQ χ → χ.IsLC := fun _ ha ↦ ha.isLC
  exact CtxNoRingQ.mp hAx (CtxNoRingQ.ofFOL hAx h.1 (.eqRing_symm h.2.1.1 h.2.1.2)) h

theorem tsos_congr_add {Γ : List (Formula ℝ)} {a a' b b' : RingTerm ℝ}
    (h₁ : TSoSCtx Γ (.eqRing a a')) (h₂ : TSoSCtx Γ (.eqRing b b')) :
    TSoSCtx Γ (.eqRing (.add a b) (.add a' b')) := by
  have hAx : ∀ χ, TSoSAxiomNoRingQ χ → χ.IsLC := fun _ ha ↦ ha.isLC
  exact CtxNoRingQ.mp hAx
    (CtxNoRingQ.ofFOL hAx h₁.1 (.congr_add h₁.2.1.1 h₁.2.1.2 h₂.2.1.1 h₂.2.1.2))
    (CtxNoRingQ.and_intro hAx h₁ h₂)

theorem tsos_congr_mul {Γ : List (Formula ℝ)} {a a' b b' : RingTerm ℝ}
    (h₁ : TSoSCtx Γ (.eqRing a a')) (h₂ : TSoSCtx Γ (.eqRing b b')) :
    TSoSCtx Γ (.eqRing (.mul a b) (.mul a' b')) := by
  have hAx : ∀ χ, TSoSAxiomNoRingQ χ → χ.IsLC := fun _ ha ↦ ha.isLC
  exact CtxNoRingQ.mp hAx
    (CtxNoRingQ.ofFOL hAx h₁.1 (.congr_mul h₁.2.1.1 h₁.2.1.2 h₂.2.1.1 h₂.2.1.2))
    (CtxNoRingQ.and_intro hAx h₁ h₂)

theorem tsos_bigSum_congr_of_fresh (v₁ v₂ : ℕ) {Γ : List (Formula ℝ)}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) {n : IndTerm} {s t : RingTerm ℝ}
    (hn : n.IsLC) (hs : s.IsLCAt 1 0) (ht : t.IsLCAt 1 0) (avoid : Finset ℕ)
    (hpt : ∀ j : ℕ, j ∉ avoid → TSoSCtx ((Formula.ltInd (.fvar j) n) :: Γ)
      (.eqRing (s.openInd 0 (.fvar j)) (t.openInd 0 (.fvar j)))) :
    TSoSCtx Γ (.eqRing (.bigSum v₁ n s) (.bigSum v₂ n t)) := by
  have hAx : ∀ χ, TSoSAxiomNoRingQ χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let extra := avoid ∪ n.freeIndVars ∪ s.freeIndVars ∪ t.freeIndVars
  let j := freshVarOfFinset (extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hj_ex, hj_Γ⟩ := notMem_ctx_of_fresh (Γ := Γ) (extra := extra)
  have hj_av : j ∉ avoid :=
    fun h ↦ hj_ex (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hj_n : j ∉ n.freeIndVars :=
    fun h ↦ hj_ex (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hj_s : j ∉ s.freeIndVars :=
    fun h ↦ hj_ex (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hj_t : j ∉ t.freeIndVars := fun h ↦ hj_ex (Finset.mem_union_right _ h)
  let bodyImp : Formula ℝ := (Formula.ltInd (.bvar 0) n).imp (.eqRing s t)
  have hb_lc : bodyImp.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hn 1),
        IndTerm.const_isLCAt 1 1⟩, ⟨hs, ht⟩⟩
  have hj_b : j ∉ bodyImp.freeIndVars := by
    simp [bodyImp, Formula.imp_eq_not_or, freeIndVars_ltInd, Formula.freeIndVars_eqRing,
      Formula.freeIndVars_not, Formula.freeIndVars_or, IndTerm.freeIndVars_bvar, hj_n, hj_s,
      hj_t]
  have hop_j : bodyImp.openInd 0 (.fvar j) =
      (Formula.ltInd (.fvar j) n).imp (.eqRing (s.openInd 0 (.fvar j)) (t.openInd 0 (.fvar j)))
        := by
    change ((Formula.ltInd (.bvar 0) n).openInd 0 (.fvar j)).imp _ = _
    rw [openInd_ltInd_bvar0 hn]; rfl
  have himp_j : TSoSCtx Γ (bodyImp.openInd 0 (.fvar j)) := by
    rw [hop_j]; exact CtxNoRingQ.imp_intro (hpt j hj_av)
  have hall := CtxNoRingQ.forallInd_intro hAx 0 j hb_lc hj_Γ hj_b himp_j
  let H_all : Formula ℝ := .forallInd 0 bodyImp
  have hHall_lc : H_all.IsLC := hb_lc
  have htpc_step : TPCCtx ℝ [H_all] (.eqRing (.bigSum v₁ n s) (.bigSum v₂ n t)) :=
    bigSum_congr_provable v₁ v₂ hn hs ht
      (CtxNoRingQ.hyp (List.forall_mem_singleton.mpr hHall_lc) List.mem_cons_self)
  exact CtxNoRingQ.mp hAx
    (CtxNoRingQ.weaken hAx (fun _ hm ↦ False.elim (List.not_mem_nil hm)) hΓ
      (CtxNoRingQ.imp_intro htpc_step.toTSoSCtx))
    hall

/-- Provability of `X(s)^2 - X(s) = 0` inside `TSoSCtx Γ` from `TSoSAxiomNoRingQ.boolean`. -/
theorem tsos_oracle_sq_sub_eq_zero {Γ : List (Formula ℝ)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {s : IndTerm} (hs : s.IsLC) :
    TSoSCtx Γ (.eqRing (.sub (.sq (.oracle s)) (.oracle s)) (.zero ℝ)) := by
  have hAx : ∀ χ, TSoSAxiomNoRingQ χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let xs : RingTerm ℝ := .oracle s
  have hxs : xs.IsLC := hs
  have h1 : (RingTerm.one ℝ).IsLC := RingTerm.one_isLC ℝ
  have hbool : TSoSCtx Γ (.eqRing (.mul xs (.sub (.one ℝ) xs)) (.zero ℝ)) :=
    CtxNoRingQ.ofFOL hAx hΓ (.ax (.boolean hs))
  -- Ring identity in `TPCCtx ℝ`: `xs^2 - xs = -(xs * (1 - xs))`:
  have hring : TPCCtx ℝ Γ
      (.eqRing (.sub xs.sq xs) (.neg (.mul xs (.sub (.one ℝ) xs)))) := by
    have d1 := tpc_left_distrib hΓ hxs h1 (c := .neg xs) hxs
    have d2 := tpc_congr_add (tpc_mul_one hΓ hxs) (tpc_mul_neg hΓ hxs hxs)
    have d3 := tpc_neg_add_distrib hΓ hxs (b := .neg xs.sq) ⟨hxs, hxs⟩
    have d4 := tpc_congr_add (tpc_eqRing_refl hΓ (t := .neg xs) hxs)
      (tpc_neg_neg hΓ (a := xs.sq) ⟨hxs, hxs⟩)
    have d5 := tpc_add_comm hΓ (a := .neg xs) (b := xs.sq) hxs ⟨hxs, hxs⟩
    exact tpc_eqRing_symm
      (tpc_eqRing_trans (tpc_congr_neg (tpc_eqRing_trans d1 d2))
        (tpc_eqRing_trans d3 (tpc_eqRing_trans d4 d5)))
  have hneg0 : TPCCtx ℝ Γ (.eqRing (.neg (.zero ℝ)) (.zero ℝ)) := tpc_neg_zero hΓ
  have hneg_congr : TSoSCtx Γ
      (.eqRing (.neg (.mul xs (.sub (.one ℝ) xs))) (.neg (.zero ℝ))) :=
    CtxNoRingQ.mp hAx
      (CtxNoRingQ.ofFOL hAx hΓ (.congr_neg ⟨hxs, ⟨h1, hxs⟩⟩ (RingTerm.zero_isLC ℝ))) hbool
  exact tsos_eqRing_trans hring.toTSoSCtx (tsos_eqRing_trans hneg_congr hneg0.toTSoSCtx)

/-- **Converse of Theorem `the:SoS_translation`** (`BA-SoS-full-version.tex:3119-3124`): if for
some fixed degree `d`, every equation set $\langle \varphi \rangle_{[i \mapsto n]}$ has a degree-`d`
$\mathsf{SoS + Bool}$ refutation, then $\mathsf{TSoS} \vdash \forall i\, \neg \varphi(i)$. -/
theorem tsos_prop_soundness_sosBool {i : ℕ} {φ : Formula ℝ}
    (hLC : φ.IsLC) (hφ : φ.IsIndPC) (hno : φ.NoRingQuantifiers) (hfr : φ.freeRingVars = ∅)
    (hfi : φ.freeIndVars ⊆ {i})
    (href : ∃ d : ℕ, ∀ n : ℕ,
      SoSBoolRefutable (transFormula ((Assignment.default ℝ).updateInd i n) φ) d) :
    TSoSProvable (.mkForallInd i φ.not) := by
  classical
  have hAx : ∀ χ, TSoSAxiomNoRingQ χ → χ.IsLC := fun _ ha ↦ ha.isLC
  obtain ⟨d, hd⟩ := href
  let D : ℕ := max d (max φ.eqDeg 2)
  have hd_le_D : d ≤ D := le_max_left _ _
  have hinj_i : Function.Injective (![i] : Fin 1 → ℕ) := fun a b _ ↦ Subsingleton.elim a b
  let S_seq (m c : ℕ) : MvPolynomial ℕ ℝ :=
    selectTransPoly (assignOfVars ℝ ![i] ![m]) φ c
  have hrange_eq : ∀ m : ℕ,
      transFormula ((Assignment.default ℝ).updateInd i m) φ = Set.range (S_seq m) := fun m ↦ by
    have htr_cg : transFormula ((Assignment.default ℝ).updateInd i m) φ =
        transFormula (assignOfVars ℝ ![i] ![m]) φ :=
      transFormula_congr
        (fun x hx ↦ by
          rw [Finset.mem_singleton.mp (hfi hx)]
          have h := assignOfVars_ind_apply ℝ hinj_i ![m] 0
          simpa using h.symm)
        (fun y hy ↦ by rw [hfr] at hy; exact False.elim (Finset.notMem_empty y hy))
    exact htr_cg.trans (transFormula_eq_range_selectTransPoly hφ hno _)
  -- Extract filtered nonzero axiom-product lists `L' m` and square lists `sqL m`:
  have hex_cert : ∀ m : ℕ,
      ∃ (L' : List (MvPolynomial ℕ ℝ × MvPolynomial ℕ ℝ)) (sqL : List (MvPolynomial ℕ ℝ)),
        (∀ p ∈ L', p.2 ∈ Set.range (S_seq m) ∪ boolAxiomSet ℕ ℝ ∧
          p.1.totalDegree ≤ D ∧ p.2.totalDegree ≤ D) ∧
        (∀ s ∈ sqL, s.totalDegree ≤ D) ∧
        (1 : MvPolynomial ℕ ℝ) + (L'.map fun p ↦ p.1 * p.2).sum +
          (sqL.map fun s ↦ s ^ 2).sum = 0 := by
    intro m
    obtain ⟨L₀, sqL, hL₀, hsq₀, heq₀⟩ := hd m
    rw [hrange_eq m] at hL₀
    let pred : MvPolynomial ℕ ℝ × MvPolynomial ℕ ℝ → Bool :=
      fun p ↦ decide (p.1 * p.2 ≠ 0)
    have hsum_eq : (List.map (fun p ↦ p.1 * p.2) (L₀.filter pred)).sum =
        (L₀.map fun p ↦ p.1 * p.2).sum := by
      clear hL₀ heq₀
      induction L₀ with
      | nil => rfl
      | cons hd₀ tl ih =>
        by_cases hne : hd₀.1 * hd₀.2 ≠ 0
        · have hp_t : pred hd₀ = true := decide_eq_true hne
          rw [List.filter_cons_of_pos hp_t, List.map_cons, List.sum_cons, List.map_cons,
            List.sum_cons, ih]
        · push Not at hne
          have hp_f : ¬ pred hd₀ = true := by dsimp only [pred]; rw [hne]; decide
          rw [List.filter_cons_of_neg hp_f, List.map_cons, List.sum_cons, hne, zero_add, ih]
    let L' := L₀.filter pred
    refine ⟨L', sqL, fun p hp ↦ ?_, fun s hs ↦ ?_, ?_⟩
    · obtain ⟨hp_mem, hp_ne⟩ := List.mem_filter.mp hp
      have hmul_ne : p.1 * p.2 ≠ 0 := of_decide_eq_true hp_ne
      have hp1_ne : p.1 ≠ 0 := fun h ↦ hmul_ne (by rw [h, zero_mul])
      have hp2_ne : p.2 ≠ 0 := fun h ↦ hmul_ne (by rw [h, mul_zero])
      obtain ⟨hmem_ax, htd_mul⟩ := hL₀ p hp_mem
      have hsum_td : p.1.totalDegree + p.2.totalDegree ≤ D := by
        rw [← totalDegree_mul_of_isDomain hp1_ne hp2_ne]
        exact htd_mul.trans hd_le_D
      exact ⟨hmem_ax, by omega, by omega⟩
    · have h2s := (hsq₀ s hs).trans hd_le_D
      omega
    · rw [hsum_eq, add_assoc, heq₀, add_neg_cancel]
  let L_of (m : ℕ) := (hex_cert m).choose
  let sq_of (m : ℕ) := (hex_cert m).choose_spec.choose
  have hL_spec : ∀ m, ∀ p ∈ L_of m,
      p.2 ∈ Set.range (S_seq m) ∪ boolAxiomSet ℕ ℝ ∧
        p.1.totalDegree ≤ D ∧ p.2.totalDegree ≤ D :=
    fun m ↦ (hex_cert m).choose_spec.choose_spec.1
  have hsq_spec : ∀ m, ∀ s ∈ sq_of m, s.totalDegree ≤ D :=
    fun m ↦ (hex_cert m).choose_spec.choose_spec.2.1
  have hpoly_id : ∀ m : ℕ,
      (1 : MvPolynomial ℕ ℝ) + ((L_of m).map fun p ↦ p.1 * p.2).sum +
        ((sq_of m).map fun s ↦ s ^ 2).sum = 0 :=
    fun m ↦ (hex_cert m).choose_spec.choose_spec.2.2
  let lenL (m : ℕ) : ℕ := (L_of m).length
  let lenSq (m : ℕ) : ℕ := (sq_of m).length
  let qAt (m j : ℕ) : MvPolynomial ℕ ℝ := if hj : j < lenL m then ((L_of m)[j]).1 else 0
  let aAt (m j : ℕ) : MvPolynomial ℕ ℝ := if hj : j < lenL m then ((L_of m)[j]).2 else 0
  let sAt (m r : ℕ) : MvPolynomial ℕ ℝ := if hr : r < lenSq m then (sq_of m)[r] else 0
  have hqAt_deg : ∀ m j, (qAt m j).totalDegree ≤ D := fun m j ↦ by
    dsimp only [qAt]; split_ifs with hj
    · exact (hL_spec m _ (List.getElem_mem hj)).2.1
    · simp
  have haAt_deg : ∀ m j, (aAt m j).totalDegree ≤ D := fun m j ↦ by
    dsimp only [aAt]; split_ifs with hj
    · exact (hL_spec m _ (List.getElem_mem hj)).2.2
    · simp
  have hsAt_deg : ∀ m r, (sAt m r).totalDegree ≤ D := fun m r ↦ by
    dsimp only [sAt]; split_ifs with hr
    · exact hsq_spec m _ (List.getElem_mem hr)
    · simp
  -- Classify each `aAt m j` as either tag `0` (`S_seq m (cIdx m j)`) or tag `1` (`X v^2 - X v`):
  have ha_tag_ex : ∀ m j, ∃ (tg idx : ℕ), tg < 2 ∧
      (j < lenL m →
        (tg = 0 → aAt m j = S_seq m idx) ∧
        (tg = 1 → aAt m j = X idx ^ 2 - X idx)) := by
    intro m j
    by_cases hj : j < lenL m
    · have hmem := (hL_spec m _ (List.getElem_mem hj)).1
      have ha_eq : aAt m j = ((L_of m)[j]).2 := by dsimp [aAt]; rw [dite_eq_left hj]
      rcases hmem with ⟨c, hc⟩ | ⟨v, hv⟩
      · exact ⟨0, c, by decide, fun _ ↦ ⟨fun _ ↦ ha_eq.trans hc.symm, by simp⟩⟩
      · exact ⟨1, v, by decide, fun _ ↦ ⟨by simp, fun _ ↦ ha_eq.trans hv⟩⟩
    · exact ⟨0, 0, by decide, fun h ↦ False.elim (hj h)⟩
  let axTag (m j : ℕ) : ℕ := (ha_tag_ex m j).choose
  let axParam (m j : ℕ) : ℕ := (ha_tag_ex m j).choose_spec.choose
  have haxTag_lt : ∀ m j, axTag m j < 2 := fun m j ↦ (ha_tag_ex m j).choose_spec.choose_spec.1
  have haxTag_spec : ∀ m j, j < lenL m →
      (axTag m j = 0 → aAt m j = S_seq m (axParam m j)) ∧
      (axTag m j = 1 → aAt m j = X (axParam m j) ^ 2 - X (axParam m j)) :=
    fun m j ↦ (ha_tag_ex m j).choose_spec.choose_spec.2
  have hsumL_range : ∀ m, ∑ j ∈ Finset.range (lenL m), qAt m j * aAt m j =
      ((L_of m).map fun p ↦ p.1 * p.2).sum := fun m ↦ by
    conv_rhs => rw [← List.ofFn_getElem (xs := L_of m)]
    rw [List.map_ofFn, Fin.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [qAt, aAt, lenL, Function.comp_apply]
    rw [dite_eq_left j.isLt, dite_eq_left j.isLt]
  have hsumSq_range : ∀ m, ∑ r ∈ Finset.range (lenSq m), sAt m r * sAt m r =
      ((sq_of m).map fun s ↦ s ^ 2).sum := fun m ↦ by
    conv_rhs => rw [← List.ofFn_getElem (xs := sq_of m)]
    rw [List.map_ofFn, Fin.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [sAt, lenSq, Function.comp_apply]
    rw [dite_eq_left r.isLt, sq]
  -- Prove `TSoSProvable φ.not`, then close universally over `i`:
  suffices hnot_φ : TSoSProvable φ.not from
    folProvable_mkForallInd_of_provable (fun _ ha ↦ ha.isLC) i hnot_φ
  have hnot_nrq : TSoSCtx [] φ.not := by
    refine CtxNoRingQ.not_intro hAx ?_
    let Γ : List (Formula ℝ) := [φ]
    have hΓ : ∀ ψ ∈ Γ, ψ.IsLC := List.forall_mem_singleton.mpr hLC
    let f_i : Fin 1 → IndTerm := fun _ ↦ .fvar i
    have hfi_lc : ∀ r : Fin 1, (f_i r).IsLC := fun _ ↦ trivial
    have hsnoc_fi_op : ∀ (u : IndTerm) (q : Fin 2),
        (Fin.snoc (α := fun _ ↦ IndTerm) f_i (.bvar 0) q).openInd 0 u =
          Fin.snoc (α := fun _ ↦ IndTerm) f_i u q := fun u q ↦ by
      refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
      · rw [Fin.snoc_last, Fin.snoc_last]; rfl
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    let sumL_fam : (Fin 1 → ℕ) → MvPolynomial ℕ ℝ :=
      fun v ↦ ∑ j ∈ Finset.range (lenL (v 0)), qAt (v 0) j * aAt (v 0) j
    let sumSq_fam : (Fin 1 → ℕ) → MvPolynomial ℕ ℝ :=
      fun v ↦ ∑ r ∈ Finset.range (lenSq (v 0)), sAt (v 0) r * sAt (v 0) r
    have hsumL_deg : ∀ v, (sumL_fam v).totalDegree ≤ D + D := fun v ↦
      totalDegree_finsetSum_le fun j _ ↦
        (totalDegree_mul _ _).trans (Nat.add_le_add (hqAt_deg _ _) (haAt_deg _ _))
    have hsumSq_deg : ∀ v, (sumSq_fam v).totalDegree ≤ D + D := fun v ↦
      totalDegree_finsetSum_le fun r _ ↦
        (totalDegree_mul _ _).trans (Nat.add_le_add (hsAt_deg _ _) (hsAt_deg _ _))
    -- 1. `(1 + sumL + sumSq)[X]_{D + D} = 0`:
    have hid_zero_tpc : TPCCtx ℝ Γ
        (.eqRing
          (polyFamilyEvalTerm (max (max 0 (D + D)) (D + D))
            (fun v ↦ MvPolynomial.C (1 : ℝ) + sumL_fam v + sumSq_fam v) f_i)
          (.zero ℝ)) := by
      have hfun0 : (fun v : Fin 1 → ℕ ↦ MvPolynomial.C (1 : ℝ) + sumL_fam v + sumSq_fam v) =
          fun _ ↦ MvPolynomial.C (0 : ℝ) := by
        funext v
        simpa [sumL_fam, sumSq_fam, hsumL_range, hsumSq_range] using hpoly_id (v 0)
      rw [hfun0]
      exact tpc_eqRing_trans (constPoly_eval_eq hΓ _ (fun _ ↦ (0 : ℝ)) hfi_lc)
        (tpcCtx_of_pureIndex_valid hΓ ⟨hfi_lc, RingTerm.zero_isLC ℝ⟩ rfl rfl fun _ _ ↦ rfl)
    have hadd_outer := lm_eval_add hΓ (max 0 (D + D)) (D + D)
      (fun v ↦ MvPolynomial.C (1 : ℝ) + sumL_fam v) sumSq_fam
      (fun v ↦ (totalDegree_add _ _).trans (max_le_max (by simp) (hsumL_deg v)))
      hsumSq_deg hfi_lc
    have hadd_inner := lm_eval_add hΓ 0 (D + D)
      (fun _ ↦ MvPolynomial.C (1 : ℝ)) sumL_fam (by simp) hsumL_deg hfi_lc
    have hc1_eval : TPCCtx ℝ Γ
        (.eqRing (polyFamilyEvalTerm 0 (fun _ : Fin 1 → ℕ ↦ MvPolynomial.C (1 : ℝ)) f_i)
          (.one ℝ)) :=
      tpc_eqRing_trans (constPoly_eval_eq hΓ 0 (fun _ ↦ (1 : ℝ)) hfi_lc)
        (tpcCtx_of_pureIndex_valid hΓ ⟨hfi_lc, RingTerm.one_isLC ℝ⟩ rfl rfl fun _ _ ↦ rfl)
    -- 2. Show `sumL_fam[X]_{D + D} = 0` in `TSoSCtx Γ`:
    let prodPair : (Fin 2 → ℕ) → MvPolynomial ℕ ℝ :=
      fun w ↦ qAt (w 0) (w 1) * aAt (w 0) (w 1)
    have hsumL_big := polyFamilySum_eval_eq_bigSum hΓ 0 (D + D) (fun v ↦ lenL (v 0)) prodPair
      hfi_lc
    have hsumL_eq_fam : (fun v : Fin 1 → ℕ ↦
        ∑ j ∈ Finset.range (lenL (v 0)), prodPair (Fin.snoc v j)) = sumL_fam := by
      funext v
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [prodPair]
      have h0 : Fin.snoc (α := fun _ ↦ ℕ) v j 0 = v 0 := by
        change Fin.snoc (α := fun _ ↦ ℕ) v j ((0 : Fin 1).castSucc) = v 0
        exact Fin.snoc_castSucc _ _ _
      have h1 : Fin.snoc (α := fun _ ↦ ℕ) v j 1 = j := by
        change Fin.snoc (α := fun _ ↦ ℕ) v j (Fin.last 1) = j
        exact Fin.snoc_last _ _
      rw [h0, h1]
    rw [hsumL_eq_fam] at hsumL_big
    let nLTerm : IndTerm := .app 1 (fun v ↦ lenL (v 0)) f_i
    have hnL_lc : nLTerm.IsLC := hfi_lc
    have hsumL_zero : TSoSCtx Γ
        (.eqRing (polyFamilyEvalTerm (D + D) sumL_fam f_i) (.zero ℝ)) := by
      refine tsos_eqRing_trans hsumL_big.toTSoSCtx ?_
      refine tsos_eqRing_trans
        (tsos_bigSum_congr_of_fresh 0 0 hΓ hnL_lc
          (polyEvalTerm_isLCAt (D + D) _ _
            (snoc_isLCAt (fun r ↦ IndTerm.isLCAt_of_isLC (hfi_lc r) 1) Nat.zero_lt_one))
          (RingTerm.const_isLCAt 0 1 0) ∅ fun j _ ↦ ?_)
        (bigSum_zero_const_provable 0 hΓ hnL_lc).toTSoSCtx
      let Γj := (Formula.ltInd (.fvar j) nLTerm) :: Γ
      have hΓj : ∀ ψ ∈ Γj, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := ℝ) (s₁ := .fvar j) trivial hnL_lc, hΓ⟩
      have hop_prod : (polyFamilyEvalTerm (D + D) prodPair
          (Fin.snoc f_i (.bvar 0))).openInd 0 (.fvar j) =
          polyFamilyEvalTerm (D + D) prodPair (Fin.snoc f_i (.fvar j)) := by
        rw [polyFamilyEvalTerm_openInd (D + D) 0 _ _ (u := .fvar j) trivial]
        exact congrArg (polyFamilyEvalTerm (D + D) prodPair) (funext (hsnoc_fi_op (.fvar j)))
      rw [hop_prod, RingTerm.openInd_of_isLCAt (RingTerm.const_isLC (0 : ℝ)) le_rfl (.fvar j)]
      have hfij_lc : ∀ q : Fin 2, (Fin.snoc (α := fun _ ↦ IndTerm) f_i (.fvar j) q).IsLC :=
        snoc_isLCAt hfi_lc trivial
      have hmul_qa := lm_eval_mul hΓj D D
        (fun w ↦ qAt (w 0) (w 1)) (fun w ↦ aAt (w 0) (w 1))
        (fun w ↦ hqAt_deg _ _) (fun w ↦ haAt_deg _ _) hfij_lc
      let qEval := polyFamilyEvalTerm D (fun w ↦ qAt (w 0) (w 1)) (Fin.snoc f_i (.fvar j))
      have hqEval_lc : qEval.IsLC := polyEvalTerm_isLCAt D _ _ hfij_lc
      -- Suffices to show `(aAt)[X]_D = 0` in `TSoSCtx Γj`:
      suffices ha_zero : TSoSCtx Γj
          (.eqRing (polyFamilyEvalTerm D (fun w ↦ aAt (w 0) (w 1)) (Fin.snoc f_i (.fvar j)))
            (.zero ℝ)) from
        tsos_eqRing_trans hmul_qa.toTSoSCtx
          (tsos_eqRing_trans
            (tsos_congr_mul (tpc_eqRing_refl hΓj hqEval_lc).toTSoSCtx ha_zero)
            (tpc_mul_zero hΓj hqEval_lc).toTSoSCtx)
      let tgTerm : IndTerm := .app 2 (fun w ↦ axTag (w 0) (w 1)) (Fin.snoc f_i (.fvar j))
      let prmTerm : IndTerm := .app 2 (fun w ↦ axParam (w 0) (w 1)) (Fin.snoc f_i (.fvar j))
      have htg_lc : tgTerm.IsLC := hfij_lc
      have hprm_lc : prmTerm.IsLC := hfij_lc
      have hs0 : Fin.snoc (α := fun _ ↦ IndTerm) f_i (.fvar j) 0 = .fvar i := by
        change Fin.snoc (α := fun _ ↦ IndTerm) f_i (.fvar j) ((0 : Fin 1).castSucc) = .fvar i
        exact Fin.snoc_castSucc _ _ _
      have hs1 : Fin.snoc (α := fun _ ↦ IndTerm) f_i (.fvar j) 1 = .fvar j := by
        change Fin.snoc (α := fun _ ↦ IndTerm) f_i (.fvar j) (Fin.last 1) = .fvar j
        exact Fin.snoc_last _ _
      have htg_or : TPCCtx ℝ Γj
          ((Formula.eqInd tgTerm (.const 0)).or (.eqInd tgTerm (.const 1))) := by
        refine tpcCtx_of_pureIndex_valid hΓj
          ⟨⟨htg_lc, IndTerm.const_isLC 0⟩, ⟨htg_lc, IndTerm.const_isLC 1⟩⟩ rfl rfl fun _ α ↦ ?_
        have hlt2 := haxTag_lt (α.ind i) (α.ind j)
        have htg_ev : evalIndTermAt α.ind [] tgTerm = axTag (α.ind i) (α.ind j) := by
          dsimp only [tgTerm, evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app]
          rw [hs0, hs1]; rfl
        simp only [IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
          satisfiesAlgAt_eqInd, satisfiesAlgAt_or, htg_ev, evalIndTermAt_app]
        omega
      refine CtxNoRingQ.or_elim hAx htg_or.toTSoSCtx ?_ ?_
      · -- Case `axTag = 0`: `aAt = S_seq m (axParam m j)`
        let Δ0 := (Formula.eqInd (R := ℝ) tgTerm (.const 0)) :: Γj
        have hΔ0 : ∀ ψ ∈ Δ0, ψ.IsLC :=
          List.forall_mem_cons.mpr ⟨⟨htg_lc, IndTerm.const_isLC 0⟩, hΓj⟩
        have hH0 : TPCCtx ℝ Δ0
            ((Formula.ltInd (.fvar j) nLTerm).and (.eqInd tgTerm (.const 0))) :=
          CtxNoRingQ.and_intro (fun _ ha ↦ ha.isLC)
            (CtxNoRingQ.hyp hΔ0 (List.mem_cons_of_mem _ List.mem_cons_self))
            (CtxNoRingQ.hyp hΔ0 List.mem_cons_self)
        have hsame0 : TPCCtx ℝ Δ0
            (.eqRing (polyFamilyEvalTerm D (fun w ↦ aAt (w 0) (w 1)) (Fin.snoc f_i (.fvar j)))
              (polyFamilyEvalTerm φ.eqDeg (fun w ↦ S_seq (w 0) (axParam (w 0) (w 1)))
                (Fin.snoc f_i (.fvar j)))) := by
          refine lm_eval_same_coeffs hΔ0 D φ.eqDeg _ _ (fun _ ↦ haAt_deg _ _)
            (fun _ ↦ totalDegree_le_eqDeg_of_mem_transFormula hφ _
              (selectTransPoly_mem_transFormula hφ hno _ _)) hfij_lc fun k_idx ↦ ?_
          let Δk := (Formula.ltInd (R := ℝ) (.fvar k_idx)
            (.app 2 (fun v ↦ max (polyIdxBound (aAt (v 0) (v 1)))
                (polyIdxBound (S_seq (v 0) (axParam (v 0) (v 1)))))
              (Fin.snoc f_i (.fvar j)))) :: Δ0
          have hΔk : ∀ ψ ∈ Δk, ψ.IsLC := List.forall_mem_cons.mpr
            ⟨Formula.ltInd_isLC (R := ℝ) (s₁ := .fvar k_idx) trivial hfij_lc, hΔ0⟩
          have himp : TPCCtx ℝ Δk
              (((Formula.ltInd (.fvar j) nLTerm).and (.eqInd tgTerm (.const 0))).imp
                (.eqRing
                  (.app 3 (fun w ↦ (aAt (w 0) (w 1)).coeff (monomialAt (w (Fin.last 2))))
                    (Fin.snoc (Fin.snoc f_i (.fvar j)) (.fvar k_idx)))
                  (.app 3 (fun w ↦ (S_seq (w 0) (axParam (w 0) (w 1))).coeff
                      (monomialAt (w (Fin.last 2))))
                    (Fin.snoc (Fin.snoc f_i (.fvar j)) (.fvar k_idx))))) := by
            refine tpcCtx_of_pureIndex_valid hΔk
              ⟨hH0.2.1, ⟨snoc_isLCAt hfij_lc trivial, snoc_isLCAt hfij_lc trivial⟩⟩
              rfl rfl fun A α ↦ ?_
            change (¬ SatisfiesAlgAt A α [] [] _) ∨ evalAlgRingAt A α [] [] _ = _
            by_cases hsat : SatisfiesStd A α
                ((Formula.ltInd (.fvar j) nLTerm).and (.eqInd tgTerm (.const 0)))
            · right
              obtain ⟨hs1_sat, hs2_sat⟩ := hsat
              have hj_lt : α.ind j < lenL (α.ind i) := by
                simp only [nLTerm, f_i, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
                  IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
                  satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
                  Fin.val_one, one_ne_zero, ↓reduceIte] at hs1_sat
                by_contra hge; rw [ite_eq_right hge] at hs1_sat; exact Nat.zero_ne_one hs1_sat
              have htg0 : axTag (α.ind i) (α.ind j) = 0 := by
                have htg_ev : evalIndTermAt α.ind [] tgTerm = axTag (α.ind i) (α.ind j) := by
                  dsimp only [tgTerm, evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app]
                  rw [hs0, hs1]; rfl
                simpa [htg_ev, IndTerm.const_eq_app, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing,
                  satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
                  satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
                  satisfiesAlgAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar,
                  evalIndTermAt_app] using hs2_sat
              have heq_a := (haxTag_spec (α.ind i) (α.ind j) hj_lt).1 htg0
              have hkc0 : Fin.snoc (α := fun _ ↦ IndTerm)
                  (Fin.snoc f_i (.fvar j)) (.fvar k_idx) (Fin.castSucc 0) = IndTerm.fvar i :=
                (Fin.snoc_castSucc _ _ _).trans hs0
              have hkc1 : Fin.snoc (α := fun _ ↦ IndTerm)
                  (Fin.snoc f_i (.fvar j)) (.fvar k_idx) (Fin.castSucc 1) = IndTerm.fvar j :=
                (Fin.snoc_castSucc _ _ _).trans hs1
              have hk0 : Fin.snoc (α := fun _ ↦ IndTerm)
                  (Fin.snoc f_i (.fvar j)) (.fvar k_idx) 0 = IndTerm.fvar i := hkc0
              have hk1 : Fin.snoc (α := fun _ ↦ IndTerm)
                  (Fin.snoc f_i (.fvar j)) (.fvar k_idx) 1 = IndTerm.fvar j := hkc1
              have hk2 : Fin.snoc (α := fun _ ↦ IndTerm)
                  (Fin.snoc f_i (.fvar j)) (.fvar k_idx) (Fin.last 2) = IndTerm.fvar k_idx :=
                Fin.snoc_last _ _
              dsimp only [evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle,
                evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul,
                evalAlgRingAt_bigSum]
              rw [hk0, hk1, hk2]
              dsimp only [evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app]
              rw [heq_a]
            · exact Or.inl hsat
          exact CtxNoRingQ.mp (fun _ ha ↦ ha.isLC) himp
            (CtxNoRingQ.weaken (fun _ ha ↦ ha.isLC)
              (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔk hH0)
        let idxFn0 : Fin 2 → (Fin 2 → ℕ) → ℕ := ![fun w ↦ w 0, fun w ↦ axParam (w 0) (w 1)]
        have hcomp0 := polyFamilyEvalTerm_comp_args hΔ0 φ.eqDeg
          (fun w : Fin 2 → ℕ ↦
            selectTransPoly (assignOfVars ℝ ![i] (fun r ↦ w r.castSucc)) φ (w (Fin.last 1)))
          idxFn0 hfij_lc (snoc_isLCAt hfi_lc hprm_lc) fun α_ind q ↦ by
            refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
            · rw [Fin.snoc_last]
              change evalIndTermAt α_ind [] prmTerm =
                idxFn0 1 (fun r ↦ evalIndTermAt α_ind []
                  (Fin.snoc (α := fun _ ↦ IndTerm) f_i (IndTerm.fvar j) r))
              dsimp only [idxFn0, prmTerm, Matrix.cons_val_one, Matrix.cons_val_zero,
                evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app]
            · rw [Subsingleton.elim r₀ 0, Fin.snoc_castSucc]
              change evalIndTermAt α_ind [] (f_i 0) =
                idxFn0 0 (fun r ↦ evalIndTermAt α_ind []
                  (Fin.snoc (α := fun _ ↦ IndTerm) f_i (IndTerm.fvar j) r))
              dsimp only [idxFn0, Matrix.cons_val_zero]
              rw [hs0]
        have hfam_s0 : (fun w : Fin 2 → ℕ ↦ S_seq (w 0) (axParam (w 0) (w 1))) =
            fun v : Fin 2 → ℕ ↦
              selectTransPoly (assignOfVars ℝ ![i]
                (fun r ↦ (fun q ↦ idxFn0 q v) r.castSucc))
                φ ((fun q ↦ idxFn0 q v) (Fin.last 1)) := by
          funext v; dsimp only [S_seq, idxFn0]; congr 2; funext r; fin_cases r; rfl
        rw [← hfam_s0] at hcomp0
        have hf0_zero := formula_selectTransPoly_eval_zero hinj_i hφ hno hfr
          (fun x hx ↦ ⟨0, by simp [Finset.mem_singleton.mp (hfi hx)]⟩)
          (CtxNoRingQ.hyp hΔ0
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          hprm_lc
        have hfi_eq : (fun r : Fin 1 ↦ IndTerm.fvar (![i] r)) = f_i := by
          funext r; fin_cases r; rfl
        rw [hfi_eq] at hf0_zero
        exact (tpc_eqRing_trans hsame0 (tpc_eqRing_trans hcomp0 hf0_zero)).toTSoSCtx
      · -- Case `axTag = 1`: `aAt = X(axParam)^2 - X(axParam)`
        let Δ1 := (Formula.eqInd (R := ℝ) tgTerm (.const 1)) :: Γj
        have hΔ1 : ∀ ψ ∈ Δ1, ψ.IsLC :=
          List.forall_mem_cons.mpr ⟨⟨htg_lc, IndTerm.const_isLC 1⟩, hΓj⟩
        have hH1 : TPCCtx ℝ Δ1
            ((Formula.ltInd (.fvar j) nLTerm).and (.eqInd tgTerm (.const 1))) :=
          CtxNoRingQ.and_intro (fun _ ha ↦ ha.isLC)
            (CtxNoRingQ.hyp hΔ1 (List.mem_cons_of_mem _ List.mem_cons_self))
            (CtxNoRingQ.hyp hΔ1 List.mem_cons_self)
        let bPoly : (Fin 2 → ℕ) → MvPolynomial ℕ ℝ :=
          fun w ↦ X (axParam (w 0) (w 1)) * X (axParam (w 0) (w 1)) +
            MvPolynomial.C (-1 : ℝ) * X (axParam (w 0) (w 1))
        have hbPoly_deg : ∀ w, (bPoly w).totalDegree ≤ max (1 + 1) (0 + 1) := fun w ↦ by
          dsimp only [bPoly]
          refine (totalDegree_add _ _).trans (max_le_max ?_ ?_)
          · exact (totalDegree_mul _ _).trans
              (Nat.add_le_add (totalDegree_X_le _) (totalDegree_X_le _))
          · exact (totalDegree_mul _ _).trans (Nat.add_le_add (by simp) (totalDegree_X_le _))
        have hsame1 : TPCCtx ℝ Δ1
            (.eqRing (polyFamilyEvalTerm D (fun w ↦ aAt (w 0) (w 1)) (Fin.snoc f_i (.fvar j)))
              (polyFamilyEvalTerm (max (1 + 1) (0 + 1)) bPoly (Fin.snoc f_i (.fvar j)))) := by
          refine lm_eval_same_coeffs hΔ1 D _ _ _ (fun _ ↦ haAt_deg _ _) hbPoly_deg hfij_lc
            fun k_idx ↦ ?_
          let Δk := (Formula.ltInd (R := ℝ) (.fvar k_idx)
            (.app 2 (fun v ↦ max (polyIdxBound (aAt (v 0) (v 1))) (polyIdxBound (bPoly v)))
              (Fin.snoc f_i (.fvar j)))) :: Δ1
          have hΔk : ∀ ψ ∈ Δk, ψ.IsLC := List.forall_mem_cons.mpr
            ⟨Formula.ltInd_isLC (R := ℝ) (s₁ := .fvar k_idx) trivial hfij_lc, hΔ1⟩
          have himp : TPCCtx ℝ Δk
              (((Formula.ltInd (.fvar j) nLTerm).and (.eqInd tgTerm (.const 1))).imp
                (.eqRing
                  (.app 3 (fun w ↦ (aAt (w 0) (w 1)).coeff (monomialAt (w (Fin.last 2))))
                    (Fin.snoc (Fin.snoc f_i (.fvar j)) (.fvar k_idx)))
                  (.app 3 (fun w ↦ (bPoly (fun q ↦ w q.castSucc)).coeff
                      (monomialAt (w (Fin.last 2))))
                    (Fin.snoc (Fin.snoc f_i (.fvar j)) (.fvar k_idx))))) := by
            refine tpcCtx_of_pureIndex_valid hΔk
              ⟨hH1.2.1, ⟨snoc_isLCAt hfij_lc trivial, snoc_isLCAt hfij_lc trivial⟩⟩
              rfl rfl fun A α ↦ ?_
            change (¬ SatisfiesAlgAt A α [] [] _) ∨ evalAlgRingAt A α [] [] _ = _
            by_cases hsat : SatisfiesStd A α
                ((Formula.ltInd (.fvar j) nLTerm).and (.eqInd tgTerm (.const 1)))
            · right
              obtain ⟨hs1_sat, hs2_sat⟩ := hsat
              have hj_lt : α.ind j < lenL (α.ind i) := by
                simp only [nLTerm, f_i, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
                  IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
                  satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
                  Fin.val_one, one_ne_zero, ↓reduceIte] at hs1_sat
                by_contra hge; rw [ite_eq_right hge] at hs1_sat; exact Nat.zero_ne_one hs1_sat
              have htg1 : axTag (α.ind i) (α.ind j) = 1 := by
                have htg_ev : evalIndTermAt α.ind [] tgTerm = axTag (α.ind i) (α.ind j) := by
                  dsimp only [tgTerm, evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app]
                  rw [hs0, hs1]; rfl
                simpa [htg_ev, IndTerm.const_eq_app, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing,
                  satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
                  satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
                  satisfiesAlgAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar,
                  evalIndTermAt_app] using hs2_sat
              have heq_a := (haxTag_spec (α.ind i) (α.ind j) hj_lt).2 htg1
              have hb_rew : X (axParam (α.ind i) (α.ind j)) ^ 2 -
                  X (axParam (α.ind i) (α.ind j)) =
                  X (axParam (α.ind i) (α.ind j)) * X (axParam (α.ind i) (α.ind j)) +
                    MvPolynomial.C (-1 : ℝ) * X (axParam (α.ind i) (α.ind j)) := by
                simp [sq, sub_eq_add_neg]
              have hkc0 : Fin.snoc (α := fun _ ↦ IndTerm)
                  (Fin.snoc f_i (.fvar j)) (.fvar k_idx) (Fin.castSucc 0) = IndTerm.fvar i :=
                (Fin.snoc_castSucc _ _ _).trans hs0
              have hkc1 : Fin.snoc (α := fun _ ↦ IndTerm)
                  (Fin.snoc f_i (.fvar j)) (.fvar k_idx) (Fin.castSucc 1) = IndTerm.fvar j :=
                (Fin.snoc_castSucc _ _ _).trans hs1
              have hk0 : Fin.snoc (α := fun _ ↦ IndTerm)
                  (Fin.snoc f_i (.fvar j)) (.fvar k_idx) 0 = IndTerm.fvar i := hkc0
              have hk1 : Fin.snoc (α := fun _ ↦ IndTerm)
                  (Fin.snoc f_i (.fvar j)) (.fvar k_idx) 1 = IndTerm.fvar j := hkc1
              have hk2 : Fin.snoc (α := fun _ ↦ IndTerm)
                  (Fin.snoc f_i (.fvar j)) (.fvar k_idx) (Fin.last 2) = IndTerm.fvar k_idx :=
                Fin.snoc_last _ _
              dsimp only [evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle,
                evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul,
                evalAlgRingAt_bigSum, bPoly]
              rw [hk0, hk1, hkc0, hkc1, hk2]
              dsimp only [evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app]
              rw [heq_a, hb_rew]
            · exact Or.inl hsat
          exact CtxNoRingQ.mp (fun _ ha ↦ ha.isLC) himp
            (CtxNoRingQ.weaken (fun _ ha ↦ ha.isLC)
              (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔk hH1)
        -- Evaluate `bPoly` to `X(prmTerm)^2 - X(prmTerm)`:
        have hb_add := lm_eval_add hΔ1 (1 + 1) (0 + 1)
          (fun w ↦ X (axParam (w 0) (w 1)) * X (axParam (w 0) (w 1)))
          (fun w ↦ MvPolynomial.C (-1 : ℝ) * X (axParam (w 0) (w 1)))
          (fun _ ↦ (totalDegree_mul _ _).trans
            (Nat.add_le_add (totalDegree_X_le _) (totalDegree_X_le _)))
          (fun _ ↦ (totalDegree_mul _ _).trans
            (Nat.add_le_add (by simp) (totalDegree_X_le _))) hfij_lc
        have hb_mul1 := lm_eval_mul hΔ1 1 1
          (fun w ↦ X (axParam (w 0) (w 1))) (fun w ↦ X (axParam (w 0) (w 1)))
          (fun _ ↦ totalDegree_X_le _) (fun _ ↦ totalDegree_X_le _) hfij_lc
        have hb_mul2 := lm_eval_mul hΔ1 0 1
          (fun _ ↦ MvPolynomial.C (-1 : ℝ)) (fun w ↦ X (axParam (w 0) (w 1)))
          (by simp) (fun _ ↦ totalDegree_X_le _) hfij_lc
        have hx_ev := varPoly_eval_eq hΔ1 (le_rfl : 1 ≤ 1)
          (fun w ↦ axParam (w 0) (w 1)) hfij_lc
        have hc_m1 : TPCCtx ℝ Δ1
            (.eqRing (polyFamilyEvalTerm 0 (fun _ : Fin 2 → ℕ ↦ MvPolynomial.C (-1 : ℝ))
                (Fin.snoc f_i (.fvar j)))
              (.const (-1 : ℝ))) :=
          tpc_eqRing_trans (constPoly_eval_eq hΔ1 0 (fun _ ↦ (-1 : ℝ)) hfij_lc)
            (tpcCtx_of_pureIndex_valid hΔ1 ⟨hfij_lc, RingTerm.const_isLC (-1)⟩ rfl rfl
              fun _ _ ↦ rfl)
        have hneg_x : TPCCtx ℝ Δ1
            (.eqRing (.mul (.const (-1 : ℝ)) (.oracle prmTerm)) (.neg (.oracle prmTerm))) := by
          have hm1_eq : TPCCtx ℝ Δ1 (.eqRing (.const (-1 : ℝ)) (.neg (.one ℝ))) :=
            tpc_eqRing_symm (tpc_basic hΔ1 (.const_neg 1))
          exact tpc_eqRing_trans
            (tpc_congr_mul hm1_eq (tpc_eqRing_refl hΔ1 (t := .oracle prmTerm) hprm_lc))
            (tpc_eqRing_trans (tpc_neg_mul hΔ1 (RingTerm.one_isLC ℝ) hprm_lc)
              (tpc_congr_neg (tpc_one_mul hΔ1 hprm_lc)))
        have hbPoly_eval : TPCCtx ℝ Δ1
            (.eqRing (polyFamilyEvalTerm (max (1 + 1) (0 + 1)) bPoly (Fin.snoc f_i (.fvar j)))
              (.sub (.sq (.oracle prmTerm)) (.oracle prmTerm))) :=
          tpc_eqRing_trans hb_add
            (tpc_congr_add
              (tpc_eqRing_trans hb_mul1 (tpc_congr_mul hx_ev hx_ev))
              (tpc_eqRing_trans hb_mul2
                (tpc_eqRing_trans (tpc_congr_mul hc_m1 hx_ev) hneg_x)))
        exact tsos_eqRing_trans (tpc_eqRing_trans hsame1 hbPoly_eval).toTSoSCtx
          (tsos_oracle_sq_sub_eq_zero hΔ1 hprm_lc)
    -- 3. Evaluate `sumSq_fam[X]_{D + D}` to `∑_{r < lenSq(i)} ((sAt)[X]_D)^2`:
    let sqPair : (Fin 2 → ℕ) → MvPolynomial ℕ ℝ :=
      fun w ↦ sAt (w 0) (w 1) * sAt (w 0) (w 1)
    let sFam : (Fin 2 → ℕ) → MvPolynomial ℕ ℝ := fun w ↦ sAt (w 0) (w 1)
    let nSqTerm : IndTerm := .app 1 (fun v ↦ lenSq (v 0)) f_i
    have hnSq_lc : nSqTerm.IsLC := hfi_lc
    have hsumSq_big := polyFamilySum_eval_eq_bigSum hΓ 0 (D + D) (fun v ↦ lenSq (v 0)) sqPair
      hfi_lc
    have hsumSq_eq_fam : (fun v : Fin 1 → ℕ ↦
        ∑ r ∈ Finset.range (lenSq (v 0)), sqPair (Fin.snoc v r)) = sumSq_fam := by
      funext v
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [sqPair]
      have h0 : Fin.snoc (α := fun _ ↦ ℕ) v r 0 = v 0 := by
        change Fin.snoc (α := fun _ ↦ ℕ) v r ((0 : Fin 1).castSucc) = v 0
        exact Fin.snoc_castSucc _ _ _
      have h1 : Fin.snoc (α := fun _ ↦ ℕ) v r 1 = r := by
        change Fin.snoc (α := fun _ ↦ ℕ) v r (Fin.last 1) = r
        exact Fin.snoc_last _ _
      rw [h0, h1]
    rw [hsumSq_eq_fam] at hsumSq_big
    let sEvalBody : RingTerm ℝ := polyFamilyEvalTerm D sFam (Fin.snoc f_i (.bvar 0))
    have hsEvalBody_lc : sEvalBody.IsLCAt 1 0 :=
      polyEvalTerm_isLCAt D _ _
        (snoc_isLCAt (fun r ↦ IndTerm.isLCAt_of_isLC (hfi_lc r) 1) Nat.zero_lt_one)
    have hsumSq_sq : TPCCtx ℝ Γ
        (.eqRing (polyFamilyEvalTerm (D + D) sumSq_fam f_i)
          (.bigSum 0 nSqTerm (.sq sEvalBody))) := by
      refine tpc_eqRing_trans hsumSq_big ?_
      refine bigSum_congr_of_fresh 0 0 hΓ hnSq_lc
        (polyEvalTerm_isLCAt (D + D) _ _
          (snoc_isLCAt (fun r ↦ IndTerm.isLCAt_of_isLC (hfi_lc r) 1) Nat.zero_lt_one))
        ⟨hsEvalBody_lc, hsEvalBody_lc⟩ ∅ fun r _ ↦ ?_
      let Γr := (Formula.ltInd (.fvar r) nSqTerm) :: Γ
      have hΓr : ∀ ψ ∈ Γr, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := ℝ) (s₁ := .fvar r) trivial hnSq_lc, hΓ⟩
      have hop1 : (polyFamilyEvalTerm (D + D) sqPair
          (Fin.snoc f_i (.bvar 0))).openInd 0 (.fvar r) =
          polyFamilyEvalTerm (D + D) sqPair (Fin.snoc f_i (.fvar r)) := by
        rw [polyFamilyEvalTerm_openInd (D + D) 0 _ _ (u := .fvar r) trivial]
        exact congrArg (polyFamilyEvalTerm (D + D) sqPair) (funext (hsnoc_fi_op (.fvar r)))
      have hop2 : (RingTerm.sq sEvalBody).openInd 0 (.fvar r) =
          .sq (polyFamilyEvalTerm D sFam (Fin.snoc f_i (.fvar r))) := by
        dsimp only [RingTerm.sq_eq_mul_self, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
          RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
          RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum, sEvalBody]
        rw [polyFamilyEvalTerm_openInd D 0 _ _ (u := .fvar r) trivial,
          show (fun q ↦ (Fin.snoc (α := fun _ ↦ IndTerm) f_i (.bvar 0) q).openInd 0 (.fvar r)) =
            Fin.snoc f_i (.fvar r) from funext (hsnoc_fi_op (.fvar r))]
      rw [hop1, hop2]
      exact lm_eval_mul hΓr D D sFam sFam (fun _ ↦ hsAt_deg _ _) (fun _ ↦ hsAt_deg _ _)
        (snoc_isLCAt hfi_lc trivial)
    -- 4. Combine to get `1 + ∑_{r < nSqTerm} sEvalBody(r)^2 = 0` in `TSoSCtx Γ`:
    have hone_plus_sq : TSoSCtx Γ
        (.eqRing (.add (.bigSum 0 nSqTerm (.sq sEvalBody)) (.one ℝ)) (.zero ℝ)) := by
      have step_sum : TSoSCtx Γ
          (.eqRing
            (.add (.add (.one ℝ) (.zero ℝ)) (.bigSum 0 nSqTerm (.sq sEvalBody)))
            (.zero ℝ)) :=
        tsos_eqRing_trans
          (tsos_congr_add
            (tsos_eqRing_trans
              (tsos_congr_add (tsos_eqRing_symm hc1_eval.toTSoSCtx)
                (tsos_eqRing_symm hsumL_zero))
              (tsos_eqRing_symm hadd_inner.toTSoSCtx))
            (tsos_eqRing_symm hsumSq_sq.toTSoSCtx))
          (tsos_eqRing_trans (tsos_eqRing_symm hadd_outer.toTSoSCtx) hid_zero_tpc.toTSoSCtx)
      have hcomm1 : TPCCtx ℝ Γ
          (.eqRing (.add (.bigSum 0 nSqTerm (.sq sEvalBody)) (.one ℝ))
            (.add (.add (.one ℝ) (.zero ℝ)) (.bigSum 0 nSqTerm (.sq sEvalBody)))) :=
        tpc_eqRing_trans
          (tpc_add_comm hΓ (a := .bigSum 0 nSqTerm (.sq sEvalBody)) ⟨hnSq_lc, ⟨hsEvalBody_lc,
            hsEvalBody_lc⟩⟩ (RingTerm.one_isLC ℝ))
          (tpc_congr_add (tpc_eqRing_symm (tpc_add_zero hΓ (RingTerm.one_isLC ℝ)))
            (tpc_eqRing_refl hΓ (t := .bigSum 0 nSqTerm (.sq sEvalBody))
              ⟨hnSq_lc, ⟨hsEvalBody_lc, hsEvalBody_lc⟩⟩))
      exact tsos_eqRing_trans hcomm1.toTSoSCtx step_sum
    -- 5. Append `1 = 1^2` as the `nSqTerm`-th term of a sum of `nSqTerm + 1` squares, and apply
    --    `TSoSAxiomNoRingQ.sos`:
    let cLt (s_r : IndTerm) : RingTerm ℝ :=
      .app 2 (fun w ↦ if w 1 < lenSq (w 0) then (1 : ℝ) else 0) (Fin.snoc f_i s_r)
    let cGe (s_r : IndTerm) : RingTerm ℝ :=
      .app 2 (fun w ↦ if w 1 < lenSq (w 0) then (0 : ℝ) else 1) (Fin.snoc f_i s_r)
    let extBody : RingTerm ℝ :=
      .add (.mul (cLt (.bvar 0)) sEvalBody) (.mul (cGe (.bvar 0)) (.one ℝ))
    have hext_lc : extBody.IsLCAt 1 0 :=
      ⟨⟨snoc_isLCAt (fun r ↦ IndTerm.isLCAt_of_isLC (hfi_lc r) 1) Nat.zero_lt_one, hsEvalBody_lc⟩,
        ⟨snoc_isLCAt (fun r ↦ IndTerm.isLCAt_of_isLC (hfi_lc r) 1) Nat.zero_lt_one,
          RingTerm.const_isLCAt 1 1 0⟩⟩
    have hop_ext : ∀ u : IndTerm, u.IsLC → extBody.openInd 0 u =
        .add (.mul (cLt u) (polyFamilyEvalTerm D sFam (Fin.snoc f_i u)))
          (.mul (cGe u) (.one ℝ)) := fun u hu ↦ by
      dsimp only [extBody, cLt, cGe, sEvalBody, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
        RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
        RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum]
      rw [polyFamilyEvalTerm_openInd D 0 _ _ hu,
        RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) le_rfl u,
        show (fun q ↦ (Fin.snoc (α := fun _ ↦ IndTerm) f_i (.bvar 0) q).openInd 0 u) =
          Fin.snoc f_i u from funext (hsnoc_fi_op u)]
    have hprefix_eq : TPCCtx ℝ Γ
        (.eqRing (.bigSum 0 nSqTerm (.sq extBody)) (.bigSum 0 nSqTerm (.sq sEvalBody))) := by
      refine bigSum_congr_of_fresh 0 0 hΓ hnSq_lc ⟨hext_lc, hext_lc⟩
        ⟨hsEvalBody_lc, hsEvalBody_lc⟩ ∅ fun r _ ↦ ?_
      let Γr := (Formula.ltInd (.fvar r) nSqTerm) :: Γ
      have hΓr : ∀ ψ ∈ Γr, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := ℝ) (s₁ := .fvar r) trivial hnSq_lc, hΓ⟩
      have hop_s : sEvalBody.openInd 0 (.fvar r) =
          polyFamilyEvalTerm D sFam (Fin.snoc f_i (.fvar r)) := by
        dsimp only [sEvalBody]
        rw [polyFamilyEvalTerm_openInd D 0 _ _ (u := .fvar r) trivial]
        exact congrArg (polyFamilyEvalTerm D sFam) (funext (hsnoc_fi_op (.fvar r)))
      have hs_r_lc : (polyFamilyEvalTerm D sFam (Fin.snoc f_i (.fvar r))).IsLC :=
        polyEvalTerm_isLCAt D _ _ (snoc_isLCAt hfi_lc trivial)
      have hcLt_1 : TPCCtx ℝ Γr (.eqRing (cLt (.fvar r)) (.one ℝ)) := by
        have himp : TPCCtx ℝ Γr
            ((Formula.ltInd (.fvar r) nSqTerm).imp (.eqRing (cLt (.fvar r)) (.one ℝ))) := by
          refine tpcCtx_of_pureIndex_valid hΓr
            ⟨Formula.ltInd_isLC (R := ℝ) (s₁ := .fvar r) trivial hnSq_lc,
              ⟨snoc_isLCAt hfi_lc trivial, RingTerm.one_isLC ℝ⟩⟩ rfl rfl fun A α ↦ ?_
          change (¬ SatisfiesAlgAt A α [] [] _) ∨ evalAlgRingAt A α [] [] _ = _
          by_cases hr_lt : α.ind r < lenSq (α.ind i)
          · right
            have hc0 : Fin.snoc (α := fun _ ↦ IndTerm) f_i (.fvar r) 0 = .fvar i := rfl
            have hc1 : Fin.snoc (α := fun _ ↦ IndTerm) f_i (.fvar r) 1 = .fvar r := rfl
            dsimp only [cLt, RingTerm.one_eq_const, RingTerm.const_eq_app, evalAlgRingAt_fvar,
              evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
              evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum]
            simp only [hc0, hc1, evalIndTermAt_fvar, hr_lt, ↓reduceIte]
          · left
            simp [nSqTerm, f_i, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
              IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
              satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, hr_lt]
        exact CtxNoRingQ.mp (fun _ ha ↦ ha.isLC) himp (CtxNoRingQ.hyp hΓr List.mem_cons_self)
      have hcGe_0 : TPCCtx ℝ Γr (.eqRing (cGe (.fvar r)) (.zero ℝ)) := by
        have himp : TPCCtx ℝ Γr
            ((Formula.ltInd (.fvar r) nSqTerm).imp (.eqRing (cGe (.fvar r)) (.zero ℝ))) := by
          refine tpcCtx_of_pureIndex_valid hΓr
            ⟨Formula.ltInd_isLC (R := ℝ) (s₁ := .fvar r) trivial hnSq_lc,
              ⟨snoc_isLCAt hfi_lc trivial, RingTerm.zero_isLC ℝ⟩⟩ rfl rfl fun A α ↦ ?_
          change (¬ SatisfiesAlgAt A α [] [] _) ∨ evalAlgRingAt A α [] [] _ = _
          by_cases hr_lt : α.ind r < lenSq (α.ind i)
          · right
            have hc0 : Fin.snoc (α := fun _ ↦ IndTerm) f_i (.fvar r) 0 = .fvar i := rfl
            have hc1 : Fin.snoc (α := fun _ ↦ IndTerm) f_i (.fvar r) 1 = .fvar r := rfl
            dsimp only [cGe, RingTerm.zero_eq_const, RingTerm.const_eq_app, evalAlgRingAt_fvar,
              evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
              evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum]
            simp only [hc0, hc1, evalIndTermAt_fvar, hr_lt, ↓reduceIte]
          · left
            simp [nSqTerm, f_i, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
              IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
              satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, hr_lt]
        exact CtxNoRingQ.mp (fun _ ha ↦ ha.isLC) himp (CtxNoRingQ.hyp hΓr List.mem_cons_self)
      have hext_r : TPCCtx ℝ Γr
          (.eqRing (extBody.openInd 0 (.fvar r)) (sEvalBody.openInd 0 (.fvar r))) := by
        rw [hop_ext (.fvar r) trivial, hop_s]
        exact tpc_eqRing_trans
          (tpc_congr_add
            (tpc_eqRing_trans (tpc_congr_mul hcLt_1 (tpc_eqRing_refl hΓr hs_r_lc))
              (tpc_one_mul hΓr hs_r_lc))
            (tpc_eqRing_trans (tpc_congr_mul hcGe_0 (tpc_eqRing_refl hΓr (RingTerm.one_isLC ℝ)))
              (tpc_zero_mul hΓr (RingTerm.one_isLC ℝ))))
          (tpc_add_zero hΓr hs_r_lc)
      exact tpc_congr_mul hext_r hext_r
    have hext_last : TPCCtx ℝ Γ (.eqRing (extBody.openInd 0 nSqTerm) (.one ℝ)) := by
      rw [hop_ext nSqTerm hnSq_lc]
      have hs_last_lc : (polyFamilyEvalTerm D sFam (Fin.snoc f_i nSqTerm)).IsLC :=
        polyEvalTerm_isLCAt D _ _ (snoc_isLCAt hfi_lc hnSq_lc)
      have hcLt_0 : TPCCtx ℝ Γ (.eqRing (cLt nSqTerm) (.zero ℝ)) := by
        refine tpcCtx_of_pureIndex_valid hΓ ⟨snoc_isLCAt hfi_lc hnSq_lc, RingTerm.zero_isLC ℝ⟩
          rfl rfl fun _ α ↦ ?_
        have hc0 : Fin.snoc (α := fun _ ↦ IndTerm) f_i nSqTerm 0 = .fvar i := rfl
        have hc1 : Fin.snoc (α := fun _ ↦ IndTerm) f_i nSqTerm 1 = nSqTerm := rfl
        dsimp only [cLt, RingTerm.zero_eq_const, RingTerm.const_eq_app,
          satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
          satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
          satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
          satisfiesAlgAt_existsRing, evalAlgRingAt_fvar, evalAlgRingAt_bvar,
          evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg,
          evalAlgRingAt_mul, evalAlgRingAt_bigSum]
        simp [hc0, hc1, nSqTerm, f_i, evalIndTermAt_fvar, evalIndTermAt_app]
      have hcGe_1 : TPCCtx ℝ Γ (.eqRing (cGe nSqTerm) (.one ℝ)) := by
        refine tpcCtx_of_pureIndex_valid hΓ ⟨snoc_isLCAt hfi_lc hnSq_lc, RingTerm.one_isLC ℝ⟩
          rfl rfl fun _ α ↦ ?_
        have hc0 : Fin.snoc (α := fun _ ↦ IndTerm) f_i nSqTerm 0 = .fvar i := rfl
        have hc1 : Fin.snoc (α := fun _ ↦ IndTerm) f_i nSqTerm 1 = nSqTerm := rfl
        dsimp only [cGe, RingTerm.one_eq_const, RingTerm.const_eq_app,
          satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
          satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
          satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
          satisfiesAlgAt_existsRing, evalAlgRingAt_fvar, evalAlgRingAt_bvar,
          evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg,
          evalAlgRingAt_mul, evalAlgRingAt_bigSum]
        simp [hc0, hc1, nSqTerm, f_i, evalIndTermAt_fvar, evalIndTermAt_app]
      exact tpc_eqRing_trans
        (tpc_congr_add
          (tpc_eqRing_trans (tpc_congr_mul hcLt_0 (tpc_eqRing_refl hΓ hs_last_lc))
            (tpc_zero_mul hΓ hs_last_lc))
          (tpc_eqRing_trans (tpc_congr_mul hcGe_1 (tpc_eqRing_refl hΓ (RingTerm.one_isLC ℝ)))
            (tpc_one_mul hΓ (RingTerm.one_isLC ℝ))))
        (tpc_zero_add hΓ (RingTerm.one_isLC ℝ))
    have hext_last_sq : TPCCtx ℝ Γ
        (.eqRing ((RingTerm.sq extBody).openInd 0 nSqTerm) (.one ℝ)) := by
      rw [RingTerm.sq_eq_mul_self, RingTerm.openInd_mul]
      exact tpc_eqRing_trans (tpc_congr_mul hext_last hext_last)
        (tpc_mul_one hΓ (RingTerm.one_isLC ℝ))
    have hsucc_sum : TPCCtx ℝ Γ
        (.eqRing (.bigSum 0 (.succ nSqTerm) (.sq extBody))
          (.add (.bigSum 0 nSqTerm (.sq sEvalBody)) (.one ℝ))) :=
      tpc_eqRing_trans (tpc_basic hΓ (.bigSum_succ 0 hnSq_lc ⟨hext_lc, hext_lc⟩))
        (tpc_congr_add hprefix_eq hext_last_sq)
    have hbig_zero : TSoSCtx Γ
        (.eqRing (.bigSum 0 (.succ nSqTerm) (.sq extBody)) (.zero ℝ)) :=
      tsos_eqRing_trans hsucc_sum.toTSoSCtx hone_plus_sq
    have hlt_succ : TPCCtx ℝ Γ (.ltInd nSqTerm (.succ nSqTerm)) := by
      refine tpcCtx_of_pureIndex_valid hΓ
        (Formula.ltInd_isLC (R := ℝ) hnSq_lc (IndTerm.succ_isLC hnSq_lc)) rfl rfl fun _ α ↦ ?_
      simp only [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one,
        IndTerm.add_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
        IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
        satisfiesAlgAt_eqInd, evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero,
        ↓reduceIte]
      exact ite_eq_left (Nat.lt_succ_self _)
    have hsos_ax : TSoSCtx Γ
        (((Formula.eqRing (.bigSum 0 (.succ nSqTerm) (.sq extBody)) (.zero ℝ)).and
          (.ltInd nSqTerm (.succ nSqTerm))).imp
          (.eqRing (extBody.openInd 0 nSqTerm) (.zero ℝ))) :=
      CtxNoRingQ.ofFOL hAx hΓ (.ax (.sos 0 hnSq_lc (IndTerm.succ_isLC hnSq_lc) hext_lc))
    have hext_last_zero : TSoSCtx Γ (.eqRing (extBody.openInd 0 nSqTerm) (.zero ℝ)) :=
      CtxNoRingQ.mp hAx hsos_ax (CtxNoRingQ.and_intro hAx hbig_zero hlt_succ.toTSoSCtx)
    have hone_eq_zero : TSoSCtx Γ (.eqRing (.one ℝ) (.zero ℝ)) :=
      tsos_eqRing_trans (tsos_eqRing_symm hext_last.toTSoSCtx) hext_last_zero
    have hone_ne_zero : TPCCtx ℝ Γ ((Formula.eqRing (.one ℝ) (.zero ℝ)).not) := by
      refine tpcCtx_of_pureIndex_valid hΓ ⟨RingTerm.one_isLC ℝ, RingTerm.zero_isLC ℝ⟩
        rfl rfl fun _ _ ↦ ?_
      simp [RingTerm.one_eq_const, RingTerm.zero_eq_const, RingTerm.const_eq_app,
        satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
        satisfiesAlgAt_not, evalAlgRingAt_app, one_ne_zero]
    exact CtxNoRingQ.exfalso hAx hone_eq_zero hone_ne_zero.toTSoSCtx (Formula.falsum_isLC ℝ)
  exact (CtxNoRingQ.toFOL hnot_nrq).toFOLProvable fun _ ha ↦ ha.toTSoSAxiom

/-- **Theorem `the:SoS_translation`** (`BA-SoS-full-version.tex:3074-3080`): let `φ` be any locally
closed $\Phi_=^{\mathbb{R}}$ formula with no ring quantifiers, no free ring variables, and `i` as
its only free index variable (`φ.freeIndVars ⊆ {i}`). Then every equation set
$\mathcal{S}_n := \langle \varphi \rangle_{[i \mapsto n]}$ is refutable in $\mathsf{SoS + Bool}$ in
some fixed constant degree if and only if $\mathsf{TSoS} \vdash \forall i\, \neg \varphi(i)$. -/
theorem the_SoS_translation {i : ℕ} {φ : Formula ℝ}
    (hLC : φ.IsLC) (hφ : φ.IsIndPC) (hno : φ.NoRingQuantifiers) (hfr : φ.freeRingVars = ∅)
    (hfi : φ.freeIndVars ⊆ {i}) :
    (∃ d : ℕ, ∀ n : ℕ,
      SoSBoolRefutable (transFormula ((Assignment.default ℝ).updateInd i n) φ) d) ↔
      TSoSProvable (.mkForallInd i φ.not) := by
  refine ⟨tsos_prop_soundness_sosBool hLC hφ hno hfr hfi, fun hprov ↦ ?_⟩
  obtain ⟨d, hd⟩ := transTSoS_sosBool hφ (folProvable_elim_mkForallInd hLC hprov)
  exact ⟨d, fun n ↦ hd ((Assignment.default ℝ).updateInd i n)⟩

/-- Arbitrary-assignment corollary of **Theorem `the:SoS_translation`**. -/
theorem the_SoS_translation_all_assign {i : ℕ} {φ : Formula ℝ}
    (hLC : φ.IsLC) (hφ : φ.IsIndPC) (hno : φ.NoRingQuantifiers) (hfr : φ.freeRingVars = ∅)
    (hfi : φ.freeIndVars ⊆ {i}) :
    (∃ d : ℕ, ∀ α : Assignment ℝ, SoSBoolRefutable (transFormula α φ) d) ↔
      TSoSProvable (.mkForallInd i φ.not) := by
  rw [← the_SoS_translation hLC hφ hno hfr hfi]
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨d, fun n ↦ hd _⟩, fun ⟨d, hd⟩ ↦ ⟨d, fun α ↦ ?_⟩⟩
  have hcg : transFormula α φ = transFormula ((Assignment.default ℝ).updateInd i (α.ind i)) φ :=
    transFormula_congr
      (fun x hx ↦ by rw [Finset.mem_singleton.mp (hfi hx)]; simp)
      (fun y hy ↦ by rw [hfr] at hy; exact False.elim (Finset.notMem_empty y hy))
  rw [hcg]
  exact hd (α.ind i)

end Papers.arxiv_2105_07531
