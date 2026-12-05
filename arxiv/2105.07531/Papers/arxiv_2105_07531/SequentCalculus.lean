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

public import Papers.arxiv_2105_07531.TwoSortedSequent

/-!
# Two-Sorted Sequent Calculi $\mathsf{LKR}$ and $\mathsf{LKSos}$ (§§6.1, 8 of `arXiv:2105.07531`)

This module formalizes the two-sorted Gentzen sequent calculi of Section 6.1
(`BA-SoS-full-version.tex:2100-2166`) and Section 8 (`3083-3118`) of *First-Order Reasoning and
Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`) by Fedor Part, Neil Thapen, and Iddo
Tzameret:
* the free-cut rank `Formula.freeCutRank` distinguishing $\Phi_=^{\mathcal{R}}$ formulas from
  non-$\Phi_=^{\mathcal{R}}$ formulas;
* the parameterized two-sorted Gentzen sequent calculus `LKSeqAt` specializing to $\mathsf{LKR}$
  (`LKRAt`) and $\mathsf{LKSos}$ (`LKSosAt`), together with height-preserving substitution;
* Lemma `lem:first_order_to_sequent` translating `TPCProvable` and `TSoSProvable` into sequent
  derivations (`tpcProvable_to_lkr`, `tpcProvable_not_to_lkr`, `tsosProvable_to_lkSos`,
  `tsosProvable_not_to_lkSos`).

Free-cut elimination and the $\Phi_=^{\mathcal{R}}$ subformula property are proved in
`FreeCutElimination.lean`. All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.Formula.freeCutRank`: cut rank equal to `0` iff `φ ∈ Φ_=^R`, else
  `φ.logicalSize + 1`.
* `Papers.arxiv_2105_07531.LKSeqAt`, `Papers.arxiv_2105_07531.LKRAt`,
  `Papers.arxiv_2105_07531.LKSosAt`: height- and cut-rank-indexed sequent calculi.

## Main results

* `Papers.arxiv_2105_07531.LKSeqAt.psubst`: height- and cut-rank-preserving substitution.
* `Papers.arxiv_2105_07531.tpcProvable_to_lkr`,
  `Papers.arxiv_2105_07531.tpcProvable_not_to_lkr`: Lemma `lem:first_order_to_sequent`.
* `Papers.arxiv_2105_07531.tsosProvable_to_lkSos`,
  `Papers.arxiv_2105_07531.tsosProvable_not_to_lkSos`: Section 8 Hilbert-to-sequent translation.
-/

public section

namespace Papers.arxiv_2105_07531
/-! ### 4. Hilbert-to-Sequent Translation (`lem:first_order_to_sequent`) -/

theorem lkSeq_imp_right {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx)
    {c h : ℕ} {φ ψ : Formula R} {Γ Δ : List (Formula R)}
    (d : LKSeqAt R ExtraAx allowRingQ c h (φ :: Γ) (ψ :: Δ)) :
    ∃ h', LKSeqAt R ExtraAx allowRingQ c h' Γ ((φ.imp ψ) :: Δ) := by
  have hlc := d.isLC hValid
  have hφ : φ.IsLC := hlc.1 φ List.mem_cons_self
  have hψ : ψ.IsLC := hlc.2 ψ List.mem_cons_self
  have hΓ : ∀ χ ∈ Γ, χ.IsLC := fun χ hχ ↦ hlc.1 χ (List.mem_cons_of_mem _ hχ)
  have hΔ : ∀ χ ∈ Δ, χ.IsLC := fun χ hχ ↦ hlc.2 χ (List.mem_cons_of_mem _ hχ)
  have d₁ : LKSeqAt R ExtraAx allowRingQ c (h + 1) Γ (φ.not :: ψ :: Δ) := .not_right d
  exact ⟨h + 2, .or_right d₁⟩

theorem freeIndVars_closeInd_subset {R : Type*} (χ : Formula R) (i d : ℕ) :
    (χ.closeInd d i).freeIndVars ⊆ χ.freeIndVars := by
  have hit : ∀ (s : IndTerm) (d : ℕ), (s.closeInd d i).freeIndVars ⊆ s.freeIndVars := by
    intro s; induction s with
    | fvar w =>
      intro d; by_cases hwi : w =
        i <;> simp [IndTerm.closeInd_fvar, IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar,
          hwi]
    | bvar _ => intro _; exact (fun _ h ↦ h)
    | app _ _ _ ihs =>
      intro d x hx; obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ihs r d hr⟩
  have hrt : ∀ (t : RingTerm R) (d : ℕ),
      (t.closeInd d i).freeIndVars ⊆ t.freeIndVars := by
    intro t; induction t with
    | fvar _ | bvar _ => intro _; exact (fun _ h ↦ h)
    | oracle s => exact hit s
    | app _ _ args =>
      intro d x hx; obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hit (args r) d hr⟩
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d x hx; rcases Finset.mem_union.mp hx with h₁ | h₂
      · exact Finset.mem_union_left _ (ih₁ d h₁)
      · exact Finset.mem_union_right _ (ih₂ d h₂)
    | neg _ iht => exact iht
    | bigSum _ b _ iht =>
      intro d x hx; rcases Finset.mem_union.mp hx with h₁ | h₂
      · exact Finset.mem_union_left _ (hit b d h₁)
      · exact Finset.mem_union_right _ (iht (d + 1) h₂)
  induction χ generalizing d with
  | eqInd _ _ =>
    intro x hx; rcases Finset.mem_union.mp hx with h₁ | h₂
    · exact Finset.mem_union_left _ (hit _ d h₁)
    · exact Finset.mem_union_right _ (hit _ d h₂)
  | eqRing _ _ =>
    intro x hx; rcases Finset.mem_union.mp hx with h₁ | h₂
    · exact Finset.mem_union_left _ (hrt _ d h₁)
    · exact Finset.mem_union_right _ (hrt _ d h₂)
  | not _ ihχ | forallRing _ _ ihχ | existsRing _ _ ihχ => exact ihχ d
  | forallInd _ _ ihχ | existsInd _ _ ihχ => exact ihχ (d + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    intro x hx; rcases Finset.mem_union.mp hx with h₁ | h₂
    · exact Finset.mem_union_left _ (ih₁ d h₁)
    · exact Finset.mem_union_right _ (ih₂ d h₂)

private theorem freeRingVars_closeRing_subset {R : Type*} (χ : Formula R) (y d : ℕ) :
    (χ.closeRing d y).freeRingVars ⊆ χ.freeRingVars := by
  have hrt : ∀ (t : RingTerm R) (d : ℕ),
      (t.closeRing d y).freeRingVars ⊆ t.freeRingVars := by
    intro t; induction t with
    | fvar z =>
      intro d; by_cases hzy : z =
        y <;> simp [RingTerm.closeRing_fvar, RingTerm.freeRingVars_fvar,
          RingTerm.freeRingVars_bvar, hzy]
    | bvar _ | oracle _ | app _ _ _ => intro _; exact (fun _ h ↦ h)
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d x hx; rcases Finset.mem_union.mp hx with h₁ | h₂
      · exact Finset.mem_union_left _ (ih₁ d h₁)
      · exact Finset.mem_union_right _ (ih₂ d h₂)
    | neg _ iht | bigSum _ _ _ iht => intro d; exact iht d
  induction χ generalizing d with
  | eqInd _ _ => exact (fun _ h ↦ h)
  | eqRing _ _ =>
    intro x hx; rcases Finset.mem_union.mp hx with h₁ | h₂
    · exact Finset.mem_union_left _ (hrt _ d h₁)
    · exact Finset.mem_union_right _ (hrt _ d h₂)
  | not _ ihχ | forallInd _ _ ihχ | existsInd _ _ ihχ => exact ihχ d
  | forallRing _ _ ihχ | existsRing _ _ ihχ => exact ihχ (d + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    intro x hx; rcases Finset.mem_union.mp hx with h₁ | h₂
    · exact Finset.mem_union_left _ (ih₁ d h₁)
    · exact Finset.mem_union_right _ (ih₂ d h₂)

theorem lkSeq_fold_and_left {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx)
    {k : ℕ} (args₁ args₂ : Fin k → IndTerm) :
    ∀ (l : List (Fin k)) {Γ Δ : List (Formula R)} {h : ℕ},
      LKSeqAt R ExtraAx allowRingQ 1 h ((l.map fun j ↦ Formula.eqInd (args₁ j) (args₂ j)) ++ Γ) Δ →
      ∃ h', LKSeqAt R ExtraAx allowRingQ 1 h'
        ((l.foldr (fun j acc ↦ (Formula.eqInd (args₁ j) (args₂ j)).and acc) (.verum R)) :: Γ)
        Δ := by
  intro l; induction l with
  | nil =>
    intro Γ Δ h d
    have hlc := d.isLC hValid
    exact ⟨h + 1, .struct (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) (fun χ hχ ↦ hχ)
      (List.forall_mem_cons.mpr ⟨Formula.verum_isLC R, hlc.1⟩) hlc.2 d⟩
  | cons j l ihl =>
    intro Γ Δ h d
    simp only [List.map_cons, List.cons_append] at d
    have hlc := d.isLC hValid
    have d_sw : LKSeqAt R ExtraAx allowRingQ 1 (h + 1)
        ((l.map fun r ↦ Formula.eqInd (args₁ r) (args₂ r)) ++
          (Formula.eqInd (args₁ j) (args₂ j) :: Γ)) Δ :=
      .struct (fun χ hχ ↦ by
          rcases List.mem_cons.mp hχ with rfl | hχ
          · exact List.mem_append_right _ List.mem_cons_self
          · rcases List.mem_append.mp hχ with hL | hR
            · exact List.mem_append_left _ hL
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR))
        (fun χ hχ ↦ hχ)
        (fun χ hχ ↦ by
          rcases List.mem_append.mp hχ with hL | hR
          · exact hlc.1 χ (List.mem_cons_of_mem _ (List.mem_append_left _ hL))
          · rcases List.mem_cons.mp hR with rfl | hR'
            · exact hlc.1 _ List.mem_cons_self
            · exact hlc.1 χ (List.mem_cons_of_mem _ (List.mem_append_right _ hR')))
        hlc.2 d
    obtain ⟨h₁', d₁'⟩ := ihl d_sw
    have hlc' := d₁'.isLC hValid
    have d_sw2 : LKSeqAt R ExtraAx allowRingQ 1 (h₁' + 1)
        (Formula.eqInd (args₁ j) (args₂ j) ::
          (l.foldr (fun r acc ↦ (Formula.eqInd (args₁ r) (args₂ r)).and acc) (.verum R)) :: Γ)
        Δ :=
      .struct (fun χ hχ ↦ by
          rcases List.mem_cons.mp hχ with rfl | hχ
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hχ with rfl | hχ
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))
        (fun χ hχ ↦ hχ)
        (List.forall_mem_cons.mpr ⟨hlc'.1 _ (List.mem_cons_of_mem _ List.mem_cons_self),
          List.forall_mem_cons.mpr ⟨hlc'.1 _ List.mem_cons_self,
            fun χ hχ ↦ hlc'.1 χ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))⟩⟩)
        hlc'.2 d₁'
    exact ⟨h₁' + 2, .and_left d_sw2⟩

private theorem tpcAxiom_to_lkSeq {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} (hValid : IsValidSeqAx ExtraAx)
    {φ : Formula R} (hax : TPCAxiom R φ) :
    ∃ c h, LKSeqAt R ExtraAx True c h [] [φ] := by
  induction hax with
  | basic hb => exact ⟨1, 0, .basic hb⟩
  | @domain t₁ t₂ h₁ h₂ =>
    let eq₁ : Formula R := .eqRing t₁ (.zero R)
    let eq₂ : Formula R := .eqRing t₂ (.zero R)
    let eqm : Formula R := .eqRing (.mul t₁ t₂) (.zero R)
    have d0 : LKSeqAt R ExtraAx True 1 0 [eqm] [eq₁, eq₂] := .domain h₁ h₂
    have d1 : LKSeqAt R ExtraAx True 1 1 [eqm] [eq₁.or eq₂] := .or_right d0
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid d1
    exact ⟨1, h', dh'⟩
  | @induction v n i' body hLC hφ hi' =>
    let stepF : Formula R := .forallInd v (Formula.indStepBody i' body)
    let zeroF : Formula R := body.openInd 0 .zero
    have hstepLC : (Formula.indStepBody i' body).IsLCAt 1 0 :=
      Formula.indStepBody_isLCAt i' hLC
    let j := freshVarOfFinset (body.freeIndVars ∪ {i'})
    have hj_not := freshVarOfFinset_notMem (body.freeIndVars ∪ {i'})
    have hj_b : j ∉ body.freeIndVars := fun hm ↦ hj_not (Finset.mem_union_left _ hm)
    let bj : Formula R := body.openInd 0 (.fvar j)
    let bjs : Formula R := body.openInd 0 (.succ (.fvar j))
    have hbj_lc : bj.IsLC := hLC.openInd_isLCAt trivial
    have hbjs_lc : bjs.IsLC := hLC.openInd_isLCAt (IndTerm.succ_isLC trivial)
    have d_s : LKSeqAt R ExtraAx True 1 1 [bj] [bj, bjs] :=
      .struct (fun _ h ↦ h) (List.forall_mem_singleton.mpr List.mem_cons_self)
        (List.forall_mem_singleton.mpr hbj_lc)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hbj_lc, hbjs_lc])
        (.id hbj_lc)
    have d_left : LKSeqAt R ExtraAx True 1 2 [bj.not, bj] [bjs] := .not_left d_s
    have d_right : LKSeqAt R ExtraAx True 1 1 [bjs, bj] [bjs] :=
      .struct (fun _ h ↦ by simp [List.mem_singleton.mp h]) (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hbjs_lc, hbj_lc])
        (List.forall_mem_singleton.mpr hbjs_lc) (.id hbjs_lc)
    have d_imp : LKSeqAt R ExtraAx True 1 _ [bj.imp bjs, bj] [bjs] := .or_left d_left d_right
    have hop_step : (Formula.indStepBody i' body).openInd 0 (.fvar j) = bj.imp bjs :=
      Formula.openInd_indStepBody hLC hi' trivial
    have d_all : LKSeqAt R ExtraAx True 1 _ [stepF, bj] [bjs] :=
      .forallInd_left v (s := .fvar j) trivial hstepLC (hop_step.symm ▸ d_imp)
    have d_sw : LKSeqAt R ExtraAx True 1 _ [bj, stepF] [bjs] :=
      .struct
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl) <;> simp)
        (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hbj_lc, hstepLC])
        (List.forall_mem_singleton.mpr hbjs_lc) d_all
    let k := freshVarOfFinset (body.freeIndVars ∪ stepF.freeIndVars)
    have hk_not := freshVarOfFinset_notMem (body.freeIndVars ∪ stepF.freeIndVars)
    have hk_b : k ∉ body.freeIndVars := fun hm ↦ hk_not (Finset.mem_union_left _ hm)
    have hk_s : k ∉ stepF.freeIndVars := fun hm ↦ hk_not (Finset.mem_union_right _ hm)
    have hj_s : j ∉ stepF.freeIndVars := by
      simp only [stepF, Formula.freeIndVars_forallInd, Formula.indStepBody_eq_closeInd]
      intro hm
      by_cases hji' : j = i'
      · rw [hji'] at hm; exact Formula.notMem_freeIndVars_closeInd_self _ 0 i' hm
      · have hopen_sub : ∀ (u : IndTerm), (u.freeIndVars ⊆ {i'}) →
            ((body.openInd 0 u).freeIndVars) ⊆ body.freeIndVars ∪ {i'} :=
          fun u hu x hx ↦ by
            rcases Finset.mem_union.mp (body.freeIndVars_openInd_subset 0 u hx) with h₁ | h₂
            · exact Finset.mem_union_left _ h₁
            · exact Finset.mem_union_right _ (hu h₂)
        have hm' := freeIndVars_closeInd_subset _ i' 0 hm
        rcases Finset.mem_union.mp hm' with hm₁ | hm₂
        · exact hj_not (hopen_sub (.fvar i') (fun _ h ↦ h) hm₁)
        · exact hj_not (hopen_sub (.succ (.fvar i')) (fun x hx ↦ by
            obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hx
            by_cases hr0 : r.val = 0
            · simpa [hr0, IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar,
              IndTerm.freeIndVars_app] using hr
            · simp [hr0, IndTerm.one_eq_const, IndTerm.const_eq_app,
              IndTerm.freeIndVars_app] at hr) hm₂)
    have d_ind : LKSeqAt R ExtraAx True 1 _ [zeroF, stepF] [body.openInd 0 (.fvar k)] :=
      .ind j (s := .fvar k) trivial hLC hφ hj_b (List.forall_mem_singleton.mpr hj_s) (by simp) d_sw
    have d_and : LKSeqAt R ExtraAx True 1 _ [zeroF.and stepF] [body.openInd 0 (.fvar k)] :=
      .and_left d_ind
    have d_fall : LKSeqAt R ExtraAx True 1 _ [zeroF.and stepF] [.forallInd n body] :=
      .forallInd_right n k hLC hk_b
        (List.forall_mem_singleton.mpr fun hm ↦ by
          rcases Finset.mem_union.mp hm with h₁ | h₂
          · rcases Finset.mem_union.mp (body.freeIndVars_openInd_subset 0 .zero h₁) with ha | hb
            · exact hk_b ha
            · simp [IndTerm.zero_eq_const, IndTerm.const_eq_app, IndTerm.freeIndVars_app] at hb
          · exact hk_s h₂)
        (by simp) d_and
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid d_fall
    exact ⟨1, h', dh'⟩
  | @forallInd_closure i ψ hax ih =>
    obtain ⟨c, h, dh⟩ := ih
    let i' := ψ.freshIndVar
    have hi' : i' ∉ ψ.freeIndVars := ψ.freshIndVar_notMem
    have hsub := dh.psubst hValid
      (σ_i := Function.update IndTerm.fvar i (.fvar i')) (σ_r := RingTerm.fvar)
      (fun w ↦ by
        by_cases hw : w = i <;> simp only [Function.update_apply, hw, ↓reduceIte]
        exacts [trivial, trivial])
      (fun _ ↦ trivial)
    simp only [List.map_nil, List.map_cons] at hsub
    have hop : (ψ.closeInd 0 i).openInd 0 (.fvar i') =
        ψ.psubst (Function.update IndTerm.fvar i (.fvar i')) RingTerm.fvar :=
      ψ.openInd_closeInd hax.isLC i (.fvar i')
    rw [← hop] at hsub
    have hi'_close : i' ∉ (ψ.closeInd 0 i).freeIndVars :=
      fun hm ↦ hi' (freeIndVars_closeInd_subset ψ i 0 hm)
    exact ⟨c, h + 1, .forallInd_right i i' (hax.isLC.closeInd_isLCAt i) hi'_close
      (by simp) (by simp) hsub⟩
  | @forallRing_closure y ψ hax ih =>
    obtain ⟨c, h, dh⟩ := ih
    let y' := ψ.freshRingVar
    have hy' : y' ∉ ψ.freeRingVars := ψ.freshRingVar_notMem
    have hsub := dh.psubst hValid
      (σ_i := IndTerm.fvar) (σ_r := Function.update RingTerm.fvar y (.fvar y'))
      (fun _ ↦ trivial)
      (fun z ↦ by
        by_cases hz : z = y <;> simp only [Function.update_apply, hz, ↓reduceIte]
        exacts [trivial, trivial])
    simp only [List.map_nil, List.map_cons] at hsub
    have hop : (ψ.closeRing 0 y).openRing 0 (.fvar y') =
        ψ.psubst IndTerm.fvar (Function.update RingTerm.fvar y (.fvar y')) :=
      ψ.openRing_closeRing hax.isLC y (.fvar y')
    rw [← hop] at hsub
    have hy'_close : y' ∉ (ψ.closeRing 0 y).freeRingVars :=
      fun hm ↦ hy' (freeRingVars_closeRing_subset ψ y 0 hm)
    exact ⟨c, h + 1, .forallRing_right y y' trivial (hax.isLC.closeRing_isLCAt y) hy'_close
      (by simp) (by simp) hsub⟩

/-- General Hilbert-to-Sequent translation for any axiom predicate `Ax` derivable in `LKSeqAt`. -/
theorem folProvable_to_lkSeq {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} (hValid : IsValidSeqAx ExtraAx)
    {Ax : Formula R → Prop}
    (hAx : ∀ χ, Ax χ → ∃ c h, LKSeqAt R ExtraAx True c h [] [χ])
    {φ : Formula R} (hprov : FOLProvable Ax φ) :
    ∃ c h, LKSeqAt R ExtraAx True c h [] [φ] := by
  have himp_elim : ∀ {c h : ℕ} {A B : Formula R},
      LKSeqAt R ExtraAx True c h [] [A.imp B] →
      ∃ c' h', LKSeqAt R ExtraAx True c' h' [A] [B] := by
    intro c h A B d
    have hlc := (d.isLC hValid).2 _ List.mem_cons_self
    have hA : A.IsLC := hlc.1
    have hB : B.IsLC := hlc.2
    let c' := max c ((A.imp B).freeCutRank + 1)
    have d' : LKSeqAt R ExtraAx True c' (h + 1) [A] [A.imp B, B] :=
      LKSeqAt.struct (by simp) (List.forall_mem_singleton.mpr List.mem_cons_self)
        (List.forall_mem_singleton.mpr hA)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hlc, hB])
        (d.mono_cutRank (le_max_left _ _))
    have d_l : LKSeqAt R ExtraAx True c' 2 [A.not, A] [B] :=
      .not_left (.struct (fun _ h ↦ h) (List.forall_mem_singleton.mpr List.mem_cons_self)
        (List.forall_mem_singleton.mpr hA)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hA, hB])
        (.id hA))
    have d_r : LKSeqAt R ExtraAx True c' 1 [B, A] [B] :=
      .struct (List.forall_mem_singleton.mpr List.mem_cons_self) (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hB, hA])
        (List.forall_mem_singleton.mpr hB) (.id hB)
    have d_or : LKSeqAt R ExtraAx True c' _ [A.imp B, A] [B] := .or_left d_l d_r
    exact ⟨c', _, .cut (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) d' d_or⟩
  induction hprov with
  | ax ha => exact hAx _ ha
  | @lem A hA =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.id hA (c := 1))
    exact ⟨1, h', dh'⟩
  | @imp_s A B C hA hB hC =>
    have use_imp : ∀ {P Q : Formula R} {Γ Δ : List (Formula R)} {h₁ h₂ : ℕ},
        LKSeqAt R ExtraAx True 1 h₁ Γ (P :: Δ) →
        LKSeqAt R ExtraAx True 1 h₂ (Q :: Γ) Δ →
        LKSeqAt R ExtraAx True 1 (max (h₁ + 1) h₂ + 1) ((P.imp Q) :: Γ) Δ :=
      fun dP dQ ↦ .or_left (.not_left dP) dQ
    have dBC_C : LKSeqAt R ExtraAx True 1 _ [B.imp C, B, A] [C] :=
      use_imp
        (.struct (List.forall_mem_singleton.mpr List.mem_cons_self)
          (List.forall_mem_singleton.mpr List.mem_cons_self)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro _ (rfl | rfl); exacts [hB, hA])
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro _ (rfl | rfl); exacts [hB, hC])
          (.id hB))
        (.struct (List.forall_mem_singleton.mpr List.mem_cons_self) (fun _ h ↦ h)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro _ (rfl | rfl | rfl); exacts [hC, hB, hA])
          (List.forall_mem_singleton.mpr hC) (.id hC))
    have dABC_C : LKSeqAt R ExtraAx True 1 _ [A.imp (B.imp C), B, A] [C] :=
      use_imp
        (.struct (List.forall_mem_singleton.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
          (List.forall_mem_singleton.mpr List.mem_cons_self)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro _ (rfl | rfl); exacts [hB, hA])
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro _ (rfl | rfl); exacts [hA, hC])
          (.id hA))
        dBC_C
    have dABC_sw : LKSeqAt R ExtraAx True 1 _ [B, A, A.imp (B.imp C)] [C] :=
      .struct
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl | rfl) <;> simp)
        (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl | rfl); exacts [hB, hA, ⟨hA, ⟨hB, hC⟩⟩])
        (List.forall_mem_singleton.mpr hC) dABC_C
    have dAB_all : LKSeqAt R ExtraAx True 1 _ [A.imp B, A, A.imp (B.imp C)] [C] :=
      use_imp
        (.struct (List.forall_mem_singleton.mpr List.mem_cons_self)
          (List.forall_mem_singleton.mpr List.mem_cons_self)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro _ (rfl | rfl); exacts [hA, ⟨hA, ⟨hB, hC⟩⟩])
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro _ (rfl | rfl); exacts [hA, hC])
          (.id hA))
        dABC_sw
    have d_perm : LKSeqAt R ExtraAx True 1 _ [A, A.imp B, A.imp (B.imp C)] [C] :=
      .struct
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl | rfl) <;> simp)
        (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl | rfl); exacts [hA, ⟨hA, hB⟩, ⟨hA, ⟨hB, hC⟩⟩])
        (List.forall_mem_singleton.mpr hC) dAB_all
    obtain ⟨_, s1⟩ := lkSeq_imp_right hValid d_perm
    obtain ⟨_, s2⟩ := lkSeq_imp_right hValid s1
    obtain ⟨h', s3⟩ := lkSeq_imp_right hValid s2
    exact ⟨1, h', s3⟩
  | @or_inl A B hA hB =>
    have d0 : LKSeqAt R ExtraAx True 1 1 [A] [A, B] :=
      .struct (fun _ h ↦ h) (List.forall_mem_singleton.mpr List.mem_cons_self)
        (List.forall_mem_singleton.mpr hA)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hA, hB])
        (.id hA)
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.or_right d0)
    exact ⟨1, h', dh'⟩
  | @or_inr A B hA hB =>
    have d0 : LKSeqAt R ExtraAx True 1 1 [B] [A, B] :=
      .struct (fun _ h ↦ h)
        (List.forall_mem_singleton.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
        (List.forall_mem_singleton.mpr hB)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hA, hB])
        (.id hB)
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.or_right d0)
    exact ⟨1, h', dh'⟩
  | or_elim _ _ ih₁ ih₂ =>
    obtain ⟨_, _, d₁⟩ := ih₁; obtain ⟨_, _, d₂⟩ := ih₂
    obtain ⟨c₁', _, e₁⟩ := himp_elim d₁; obtain ⟨c₂', _, e₂⟩ := himp_elim d₂
    let c := max c₁' c₂'
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid
      (LKSeqAt.or_left (e₁.mono_cutRank (le_max_left _ _)) (e₂.mono_cutRank (le_max_right _ _)))
    exact ⟨c, h', dh'⟩
  | @not_not_elim A hA =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.not_left (.not_right (.id hA (c := 1))))
    exact ⟨1, h', dh'⟩
  | @absurd_imp A B hA hB =>
    have d_s : LKSeqAt R ExtraAx True 1 1 [A] [A, B] :=
      .struct (fun _ h ↦ h) (List.forall_mem_singleton.mpr List.mem_cons_self)
        (List.forall_mem_singleton.mpr hA)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hA, hB])
        (.id hA)
    obtain ⟨_, s1⟩ := lkSeq_imp_right hValid (.not_left d_s)
    obtain ⟨h', s2⟩ := lkSeq_imp_right hValid s1
    exact ⟨1, h', s2⟩
  | @and_intro_imp A B hA hB =>
    have d₁ : LKSeqAt R ExtraAx True 1 1 [B, A] [A] :=
      .struct (List.forall_mem_singleton.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hB, hA])
        (List.forall_mem_singleton.mpr hA) (.id hA)
    have d₂ : LKSeqAt R ExtraAx True 1 1 [B, A] [B] :=
      .struct (List.forall_mem_singleton.mpr List.mem_cons_self) (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hB, hA])
        (List.forall_mem_singleton.mpr hB) (.id hB)
    obtain ⟨_, s1⟩ := lkSeq_imp_right hValid (.and_right d₁ d₂)
    obtain ⟨h', s2⟩ := lkSeq_imp_right hValid s1
    exact ⟨1, h', s2⟩
  | @and_left A B hA hB =>
    have d_s : LKSeqAt R ExtraAx True 1 1 [A, B] [A] :=
      .struct (List.forall_mem_singleton.mpr List.mem_cons_self) (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hA, hB])
        (List.forall_mem_singleton.mpr hA) (.id hA)
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.and_left d_s)
    exact ⟨1, h', dh'⟩
  | @and_right A B hA hB =>
    have d_s : LKSeqAt R ExtraAx True 1 1 [A, B] [B] :=
      .struct (List.forall_mem_singleton.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hA, hB])
        (List.forall_mem_singleton.mpr hB) (.id hB)
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.and_left d_s)
    exact ⟨1, h', dh'⟩
  | @mp A B _ _ ih_imp ih_A =>
    obtain ⟨_, _, d₁⟩ := ih_imp; obtain ⟨c₂, _, d₂⟩ := ih_A
    obtain ⟨c₁', _, e₁⟩ := himp_elim d₁
    let c := max (max c₁' c₂) (A.freeCutRank + 1)
    have hlcA := (d₂.isLC hValid).2 A List.mem_cons_self
    have hlcB := (e₁.isLC hValid).2 B List.mem_cons_self
    have d₂' : LKSeqAt R ExtraAx True c _ [] [A, B] :=
      LKSeqAt.struct (by simp) (List.forall_mem_singleton.mpr List.mem_cons_self)
        (by simp)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hlcA, hlcB])
        (d₂.mono_cutRank ((le_max_right _ _).trans (le_max_left _ _)))
    exact ⟨c, _, .cut (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) d₂'
      (e₁.mono_cutRank ((le_max_left _ _).trans (le_max_left _ _)))⟩
  | eqInd_refl hs => exact ⟨1, 0, .eqInd_refl hs⟩
  | eqRing_refl ht => exact ⟨1, 0, .eqRing_refl ht⟩
  | eqInd_symm h₁ h₂ =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.eqInd_symm h₁ h₂ (c := 1))
    exact ⟨1, h', dh'⟩
  | eqRing_symm h₁ h₂ =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.eqRing_symm h₁ h₂ (c := 1))
    exact ⟨1, h', dh'⟩
  | eqInd_trans h₁ h₂ h₃ =>
    obtain ⟨h', d⟩ := lkSeq_imp_right hValid (.and_left (.eqInd_trans h₁ h₂ h₃ (c := 1)))
    exact ⟨1, h', d⟩
  | eqRing_trans h₁ h₂ h₃ =>
    obtain ⟨h', d⟩ := lkSeq_imp_right hValid (.and_left (.eqRing_trans h₁ h₂ h₃ (c := 1)))
    exact ⟨1, h', d⟩
  | @congr_indApp k f args₁ args₂ h₁ h₂ =>
    have d0 : LKSeqAt R ExtraAx True 1 0
        (((List.finRange k).map fun j ↦ Formula.eqInd (args₁ j) (args₂ j)) ++ [])
        [.eqInd (.app k f args₁) (.app k f args₂)] := by
      simpa using LKSeqAt.congr_indApp k f h₁ h₂ (R := R) (ExtraAx := ExtraAx)
        (allowRingQ := True) (c := 1)
    obtain ⟨_, df⟩ := lkSeq_fold_and_left hValid args₁ args₂ (List.finRange k) d0
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid df
    exact ⟨1, h', dh'⟩
  | @congr_ringApp k f args₁ args₂ h₁ h₂ =>
    have d0 : LKSeqAt R ExtraAx True 1 0
        (((List.finRange k).map fun j ↦ Formula.eqInd (args₁ j) (args₂ j)) ++ [])
        [.eqRing (.app k f args₁) (.app k f args₂)] := by
      simpa using LKSeqAt.congr_ringApp k f h₁ h₂ (R := R) (ExtraAx := ExtraAx)
        (allowRingQ := True) (c := 1)
    obtain ⟨_, df⟩ := lkSeq_fold_and_left hValid args₁ args₂ (List.finRange k) d0
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid df
    exact ⟨1, h', dh'⟩
  | congr_oracle h₁ h₂ =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.congr_oracle h₁ h₂ (c := 1))
    exact ⟨1, h', dh'⟩
  | congr_add h₁ h₁' h₂ h₂' =>
    obtain ⟨h', d⟩ := lkSeq_imp_right hValid (.and_left (.congr_add h₁ h₁' h₂ h₂' (c := 1)))
    exact ⟨1, h', d⟩
  | congr_neg h₁ h₂ =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.congr_neg h₁ h₂ (c := 1))
    exact ⟨1, h', dh'⟩
  | congr_mul h₁ h₁' h₂ h₂' =>
    obtain ⟨h', d⟩ := lkSeq_imp_right hValid (.and_left (.congr_mul h₁ h₁' h₂ h₂' (c := 1)))
    exact ⟨1, h', d⟩
  | congr_bigSum_bound v h₁ h₂ hb =>
    obtain ⟨h', d⟩ := lkSeq_imp_right hValid (.congr_bigSum_bound v h₁ h₂ hb (c := 1))
    exact ⟨1, h', d⟩
  | forallInd_elim v hs hb =>
    obtain ⟨h', d⟩ := lkSeq_imp_right hValid
      (.forallInd_left v hs hb (.id (hb.openInd_isLCAt hs) (c := 1)))
    exact ⟨1, h', d⟩
  | forallRing_elim y ht hb =>
    obtain ⟨h', d⟩ := lkSeq_imp_right hValid
      (.forallRing_left y trivial ht hb (.id (hb.openRing_isLCAt ht) (c := 1)))
    exact ⟨1, h', d⟩
  | existsInd_intro v hs hb =>
    obtain ⟨h', d⟩ := lkSeq_imp_right hValid
      (.existsInd_right v hs hb (.id (hb.openInd_isLCAt hs) (c := 1)))
    exact ⟨1, h', d⟩
  | existsRing_intro y ht hb =>
    obtain ⟨h', d⟩ := lkSeq_imp_right hValid
      (.existsRing_right y trivial ht hb (.id (hb.openRing_isLCAt ht) (c := 1)))
    exact ⟨1, h', d⟩
  | genInd v i' _ hb hi₁ hi₂ _ ih =>
    obtain ⟨_, _, d⟩ := ih
    obtain ⟨c', _, e⟩ := himp_elim d
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid
      (.forallInd_right v i' hb hi₂ (List.forall_mem_singleton.mpr hi₁) (by simp) e)
    exact ⟨c', h', dh'⟩
  | genRing y y' _ hb hy₁ hy₂ _ ih =>
    obtain ⟨_, _, d⟩ := ih
    obtain ⟨c', _, e⟩ := himp_elim d
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid
      (.forallRing_right y y' trivial hb hy₂ (List.forall_mem_singleton.mpr hy₁) (by simp) e)
    exact ⟨c', h', dh'⟩
  | existsInd_elim v i' hb _ hi₁ hi₂ _ ih =>
    obtain ⟨_, _, d⟩ := ih
    obtain ⟨c', _, e⟩ := himp_elim d
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid
      (.existsInd_left v i' hb hi₂ (by simp) (List.forall_mem_singleton.mpr hi₁) e)
    exact ⟨c', h', dh'⟩
  | existsRing_elim y y' hb _ hy₁ hy₂ _ ih =>
    obtain ⟨_, _, d⟩ := ih
    obtain ⟨c', _, e⟩ := himp_elim d
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid
      (.existsRing_left y y' trivial hb hy₂ (by simp) (List.forall_mem_singleton.mpr hy₁) e)
    exact ⟨c', h', dh'⟩

/-- **Lemma `lem:first_order_to_sequent`** (`BA-SoS-full-version.tex:2150-2156`): if the universal
closure of `φ` (or `φ` itself) is provable in $\mathsf{TPC}_{\mathcal{R}}$, then `[] ⟶ [φ]` is
derivable in $\mathsf{LKR}$. -/
theorem tpcProvable_to_lkr {R : Type*} [CommRing R] {φ : Formula R} (h : TPCProvable R φ) :
    LKRDerivable R [] [φ] :=
  folProvable_to_lkSeq (isValidSeqAx_empty R)
    (fun _ ha ↦ tpcAxiom_to_lkSeq (isValidSeqAx_empty R) ha) h

/-- Second part of **Lemma `lem:first_order_to_sequent`** (`BA-SoS-full-version.tex:2154-2156`):
if $\mathsf{TPC}_{\mathcal{R}} \vdash \neg \psi$, then `[ψ] ⟶ []` is derivable in $\mathsf{LKR}$. -/
theorem tpcProvable_not_to_lkr {R : Type*} [CommRing R] {ψ : Formula R}
    (h : TPCProvable R ψ.not) : LKRDerivable R [ψ] [] := by
  obtain ⟨c, h₀, d₀⟩ := tpcProvable_to_lkr h
  have hψ : ψ.IsLC := (d₀.isLC (isValidSeqAx_empty R)).2 ψ.not List.mem_cons_self
  let c' := max c (ψ.not.freeCutRank + 1)
  have d₁ : LKRAt R c' (h₀ + 1) [ψ] [ψ.not] :=
    .struct (by simp) (by simp) (List.forall_mem_singleton.mpr hψ)
      (List.forall_mem_singleton.mpr hψ) (d₀.mono_cutRank (le_max_left _ _))
  have d₂ : LKRAt R c' 1 [ψ.not, ψ] [] := .not_left (.id hψ)
  exact ⟨c', _, .cut (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) d₁ d₂⟩

/-- Universal-instantiation helper on sequents: if `[] ⟶ [mkForallInd i φ]` is derivable, so is
`[] ⟶ [φ]`. -/
theorem lkSeq_elim_mkForallInd {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (_hValid : IsValidSeqAx ExtraAx)
    {i : ℕ} {φ : Formula R} (hφ : φ.IsLC) {c h : ℕ}
    (d : LKSeqAt R ExtraAx allowRingQ c h [] [.mkForallInd i φ]) :
    ∃ c' h', LKSeqAt R ExtraAx allowRingQ c' h' [] [φ] := by
  let f := Formula.mkForallInd i φ
  let c' := max c (f.freeCutRank + 1)
  have d₁ : LKSeqAt R ExtraAx allowRingQ c' (h + 1) [] [f, φ] :=
    .struct (by simp) (List.forall_mem_singleton.mpr List.mem_cons_self) (by simp)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro _ (rfl | rfl); exacts [hφ.closeInd_isLCAt i, hφ])
      (d.mono_cutRank (le_max_left _ _))
  have hop : (φ.closeInd 0 i).openInd 0 (.fvar i) = φ := by
    rw [φ.openInd_closeInd hφ i (.fvar i), Formula.substInd_eq_psubst, Function.update_eq_self]
    exact φ.psubst_id
  have d₂ : LKSeqAt R ExtraAx allowRingQ c' 1 [f] [φ] :=
    .forallInd_left i (s := .fvar i) trivial (hφ.closeInd_isLCAt i) (by rw [hop]; exact .id hφ)
  exact ⟨c', _, .cut (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) d₁ d₂⟩

/-- Analog of Lemma `lem:first_order_to_sequent` for $\mathsf{TSoS}$ and $\mathsf{LKSos}$
(`BA-SoS-full-version.tex:3083-3118`). -/
theorem tsosProvable_to_lkSos {φ : Formula ℝ} (h : TSoSProvable φ) :
    LKSosDerivable [] [φ] := by
  refine folProvable_to_lkSeq isValidSeqAx_sos (fun ψ ha ↦ ?_) h
  induction ha with
  | tpc ht => exact tpcAxiom_to_lkSeq isValidSeqAx_sos ht
  | boolean hs => exact ⟨1, 0, .extra (.boolean hs)⟩
  | @sos v s_j s_n body hj hn hb =>
    have d0 : LKSosAt 1 0 [.eqRing (.bigSum v s_n (.sq body)) (.zero ℝ), .ltInd s_j s_n]
        [.eqRing (body.openInd 0 s_j) (.zero ℝ)] :=
      .extra (.sos v hj hn hb)
    obtain ⟨h', dh'⟩ := lkSeq_imp_right isValidSeqAx_sos (.and_left d0)
    exact ⟨1, h', dh'⟩
  | @forallInd_closure i ψ hax ih =>
    obtain ⟨c, h₀, dh⟩ := ih
    let i' := ψ.freshIndVar
    have hi' : i' ∉ ψ.freeIndVars := ψ.freshIndVar_notMem
    have hsub := dh.psubst isValidSeqAx_sos
      (σ_i := Function.update IndTerm.fvar i (.fvar i')) (σ_r := RingTerm.fvar)
      (fun w ↦ by
        by_cases hw : w = i <;> simp only [Function.update_apply, hw, ↓reduceIte]
        exacts [trivial, trivial])
      (fun _ ↦ trivial)
    simp only [List.map_nil, List.map_cons] at hsub
    have hop : (ψ.closeInd 0 i).openInd 0 (.fvar i') =
        ψ.psubst (Function.update IndTerm.fvar i (.fvar i')) RingTerm.fvar :=
      ψ.openInd_closeInd hax.isLC i (.fvar i')
    rw [← hop] at hsub
    have hi'_close : i' ∉ (ψ.closeInd 0 i).freeIndVars :=
      fun hm ↦ hi' (freeIndVars_closeInd_subset ψ i 0 hm)
    exact ⟨c, h₀ + 1, .forallInd_right i i' (hax.isLC.closeInd_isLCAt i) hi'_close
      (by simp) (by simp) hsub⟩
  | @forallRing_closure y ψ hax ih =>
    obtain ⟨c, h₀, dh⟩ := ih
    let y' := ψ.freshRingVar
    have hy' : y' ∉ ψ.freeRingVars := ψ.freshRingVar_notMem
    have hsub := dh.psubst isValidSeqAx_sos
      (σ_i := IndTerm.fvar) (σ_r := Function.update RingTerm.fvar y (.fvar y'))
      (fun _ ↦ trivial)
      (fun z ↦ by
        by_cases hz : z = y <;> simp only [Function.update_apply, hz, ↓reduceIte]
        exacts [trivial, trivial])
    simp only [List.map_nil, List.map_cons] at hsub
    have hop : (ψ.closeRing 0 y).openRing 0 (.fvar y') =
        ψ.psubst IndTerm.fvar (Function.update RingTerm.fvar y (.fvar y')) :=
      ψ.openRing_closeRing hax.isLC y (.fvar y')
    rw [← hop] at hsub
    have hy'_close : y' ∉ (ψ.closeRing 0 y).freeRingVars :=
      fun hm ↦ hy' (freeRingVars_closeRing_subset ψ y 0 hm)
    exact ⟨c, h₀ + 1, .forallRing_right y y' trivial (hax.isLC.closeRing_isLCAt y) hy'_close
      (by simp) (by simp) hsub⟩

theorem tsosProvable_not_to_lkSos {ψ : Formula ℝ} (h : TSoSProvable ψ.not) :
    LKSosDerivable [ψ] [] := by
  obtain ⟨c, h₀, d₀⟩ := tsosProvable_to_lkSos h
  have hψ : ψ.IsLC := (d₀.isLC isValidSeqAx_sos).2 ψ.not List.mem_cons_self
  let c' := max c (ψ.not.freeCutRank + 1)
  have d₁ : LKSosAt c' (h₀ + 1) [ψ] [ψ.not] :=
    .struct (by simp) (by simp) (List.forall_mem_singleton.mpr hψ)
      (List.forall_mem_singleton.mpr hψ) (d₀.mono_cutRank (le_max_left _ _))
  have d₂ : LKSosAt c' 1 [ψ.not, ψ] [] := .not_left (.id hψ)
  exact ⟨c', _, .cut (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) d₁ d₂⟩

end Papers.arxiv_2105_07531
