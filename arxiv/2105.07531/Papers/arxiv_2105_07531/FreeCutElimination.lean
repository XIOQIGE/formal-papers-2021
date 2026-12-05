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

public import Papers.arxiv_2105_07531.SequentPrincipalReduction

/-!
# Two-Sorted Gentzen Multi-Cut (`mix`) Elimination (§6.1 of `arXiv:2105.07531`)

This module proves Gentzen's two-sorted free-cut elimination theorem and extracts the anchored
$\Phi_=^{\mathcal{R}}$ sequent derivation `LKIndPC` used by the propositional translation of
Section 6.2 (`BA-SoS-full-version.tex:2208-2227`) and Section 8 (`3083-3118`) of *First-Order
Reasoning and Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`) by Fedor Part, Neil Thapen,
and Iddo Tzameret. We also formalize the ring-quantifier-free Hilbert fragment
`TPCNoRingQProvable`, whose free-cut-free $\mathsf{LKR}$ translations never invoke ring
quantifier rules (`allowRingQ = False`). All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.LKIndPC`: free-cut-free sequent derivations restricted to formulas in
  $\Phi_=^{\mathcal{R}}$.
* `Papers.arxiv_2105_07531.TPCAxiomNoRingQ`, `Papers.arxiv_2105_07531.FOLProvableNoRingQ`,
  `Papers.arxiv_2105_07531.TPCNoRingQProvable`: ring-quantifier-free deductive fragment of
  $\mathsf{TPC}_{\mathcal{R}}$.

## Main results

* `Papers.arxiv_2105_07531.LKSeqAt.eliminate_free_cuts`: two-sorted free-cut elimination
  reducing any `LKSeqAt` derivation to cut-rank bound `1` (all cuts in $\Phi_=^{\mathcal{R}}$).
* `Papers.arxiv_2105_07531.LKSeqAt.toLKIndPC`: $\Phi_=^{\mathcal{R}}$ subformula extraction for
  free-cut-free derivations.
* `Papers.arxiv_2105_07531.tpcNoRingQProvable_to_lkrNoRingQ`: Hilbert-to-sequent translation for
  the ring-quantifier-free fragment of $\mathsf{TPC}_{\mathcal{R}}$.
-/

public section

namespace Papers.arxiv_2105_07531
theorem lkSeq_mix {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx) {c : ℕ} {ψ : Formula R}
    (hpos : 0 < ψ.freeCutRank) (hrk : ψ.freeCutRank ≤ c) :
    ∀ (n : ℕ) {h₁ h₂ : ℕ} {Γ₁ Δ₁ Γ₂ Δ₂ : List (Formula R)},
      h₁ + h₂ ≤ n →
      LKSeqAt R ExtraAx allowRingQ c h₁ Γ₁ Δ₁ →
      LKSeqAt R ExtraAx allowRingQ c h₂ Γ₂ Δ₂ →
      ∃ h', LKSeqAt R ExtraAx allowRingQ c h'
        (Γ₁ ++ removeFormula ψ Γ₂) (removeFormula ψ Δ₁ ++ Δ₂) := by
  have hnotInd : ¬ ψ.IsIndPC := Formula.not_isIndPC_of_pos_freeCutRank hpos
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h₁ h₂ Γ₁ Δ₁ Γ₂ Δ₂ hsum d₁ d₂
    have hlc₁ := d₁.isLC hValid
    have hlc₂ := d₂.isLC hValid
    have h_ante_lc : ∀ χ ∈ Γ₁ ++ removeFormula ψ Γ₂, χ.IsLC :=
      isLC_append hlc₁.1 (isLC_removeFormula hlc₂.1)
    have h_succ_lc : ∀ χ ∈ removeFormula ψ Δ₁ ++ Δ₂, χ.IsLC :=
      isLC_append (isLC_removeFormula hlc₁.2) hlc₂.2
    by_cases hψΔ₁ : ψ ∈ Δ₁
    · by_cases hψΓ₂ : ψ ∈ Γ₂
      · -- Helper for Phase B once `d₁` is reduced to `RightPrincipal`:
        have phaseB : ∀ {Δ₁₀ : List (Formula R)},
            RightPrincipal ExtraAx allowRingQ c h₁ Γ₁ ψ Δ₁₀ →
            ∃ h', LKSeqAt R ExtraAx allowRingQ c h'
              (Γ₁ ++ removeFormula ψ Γ₂) (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂) := by
          intro Δ₁₀ rp
          have d₁_full : LKSeqAt R ExtraAx allowRingQ c h₁ Γ₁ (ψ :: Δ₁₀) := rp.toLKSeqAt
          have hlc₁_full := d₁_full.isLC hValid
          have h_succ_lc' : ∀ χ ∈ removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂, χ.IsLC :=
            isLC_append (isLC_removeFormula (ψ := ψ) hlc₁_full.2) hlc₂.2
          cases d₂ with
          | id hφ =>
            rcases List.mem_singleton.mp hψΓ₂ with rfl
            refine ⟨h₁ + 1, .struct (fun χ hχ ↦ List.mem_append_left _ hχ) (fun χ hχ ↦ ?_)
              h_ante_lc h_succ_lc' d₁_full⟩
            by_cases hχψ : χ = ψ
            · subst hχψ; exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_cons.mp hχ with rfl | hχ'
              · exact False.elim (hχψ rfl)
              · exact List.mem_append_left _
                  (mem_removeFormula_iff.mpr ⟨List.mem_cons_of_mem _ hχ', hχψ⟩)
          | basic _ | eqInd_refl _ | eqRing_refl _ => simp at hψΓ₂
          | domain _ _ =>
            rcases List.mem_singleton.mp hψΓ₂ with rfl
            exact False.elim (hnotInd (.eqRing _ _))
          | eqInd_symm _ _ | congr_oracle _ _ | congr_bigSum_bound _ _ _ _ =>
            rcases List.mem_singleton.mp hψΓ₂ with rfl
            exact False.elim (hnotInd (.eqInd _ _))
          | eqRing_symm _ _ | congr_neg _ _ =>
            rcases List.mem_singleton.mp hψΓ₂ with rfl
            exact False.elim (hnotInd (.eqRing _ _))
          | eqInd_trans _ _ _ =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hψΓ₂
            rcases hψΓ₂ with rfl | rfl <;> exact False.elim (hnotInd (.eqInd _ _))
          | eqRing_trans _ _ _ | congr_add _ _ _ _ | congr_mul _ _ _ _ =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hψΓ₂
            rcases hψΓ₂ with rfl | rfl <;> exact False.elim (hnotInd (.eqRing _ _))
          | congr_indApp _ _ _ _ | congr_ringApp _ _ _ _ =>
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψΓ₂
            exact False.elim (hnotInd (.eqInd _ _))
          | extra hex =>
            exact False.elim (hnotInd ((hValid.isIndPC hex).1 ψ hψΓ₂))
          | @struct h₂₀ Γ₂₀ Δ₂₀ _ _ hΓ_s hΔ_s _ _ d₂₀ =>
            obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀
            refine ⟨h' + 1, .struct (fun χ hχ ↦ ?_) (fun χ hχ ↦ ?_) h_ante_lc h_succ_lc' e⟩
            · rcases List.mem_append.mp hχ with hL | hR
              · exact List.mem_append_left _ hL
              · obtain ⟨hm, hne⟩ := mem_removeFormula_iff.mp hR
                exact List.mem_append_right _ (mem_removeFormula_iff.mpr ⟨hΓ_s χ hm, hne⟩)
            · rcases List.mem_append.mp hχ with hL | hR
              · exact List.mem_append_left _ hL
              · exact List.mem_append_right _ (hΔ_s χ hR)
          | @not_right h₂₀ B _ Δ₂₀ d₂₀ =>
            have hB : B.IsLC := (d₂₀.isLC hValid).1 B List.mem_cons_self
            obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀
            have e₁ := lkSeq_weaken_ante_mid hValid hB e
            have e₂ : LKSeqAt R ExtraAx allowRingQ c (h' + 2)
                (Γ₁ ++ removeFormula ψ Γ₂) (B.not :: (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂₀)) :=
              .not_right e₁
            refine ⟨h' + 3, .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ ?_) h_ante_lc h_succ_lc' e₂⟩
            rcases List.mem_cons.mp hχ with rfl | hχ'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp hχ' with hL | hR
              · exact List.mem_append_left _ hL
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
          | @or_right h₂₀ A B _ Δ₂₀ d₂₀ =>
            obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀
            have hlc_e := e.isLC hValid
            have e₁ : LKSeqAt R ExtraAx allowRingQ c (h' + 1)
                (Γ₁ ++ removeFormula ψ Γ₂)
                (A :: B :: (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂₀)) := by
              refine .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ ?_) hlc_e.1 ?_ e
              · rcases List.mem_append.mp hχ with hL | hR
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ hL))
                · rcases List.mem_cons.mp hR with rfl | hR'
                  · exact List.mem_cons_self
                  · rcases List.mem_cons.mp hR' with rfl | hR''
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_append_right _ hR''))
              · have hAB := hlc₂.2 _ List.mem_cons_self
                exact List.forall_mem_cons.mpr ⟨hAB.1, List.forall_mem_cons.mpr ⟨hAB.2,
                  isLC_append (isLC_removeFormula (ψ := ψ) hlc₁_full.2)
                    (fun χ hχ ↦ hlc₂.2 χ (List.mem_cons_of_mem _ hχ))⟩⟩
            have e₂ := LKSeqAt.or_right e₁
            refine ⟨_, .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ ?_) h_ante_lc h_succ_lc' e₂⟩
            rcases List.mem_cons.mp hχ with rfl | hχ'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp hχ' with hL | hR
              · exact List.mem_append_left _ hL
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
          | @and_right h₂₁ h₂₂ A B _ Δ₂₀ d₂₁ d₂₂ =>
            obtain ⟨ha, ea⟩ := ih (h₁ + h₂₁) (by omega) le_rfl d₁_full d₂₁
            obtain ⟨hb, eb⟩ := ih (h₁ + h₂₂) (by omega) le_rfl d₁_full d₂₂
            have hAB := hlc₂.2 _ List.mem_cons_self
            have hrest := isLC_append (isLC_removeFormula (ψ := ψ) hlc₁_full.2)
              (fun χ hχ ↦ hlc₂.2 χ (List.mem_cons_of_mem _ hχ))
            have ea' : LKSeqAt R ExtraAx allowRingQ c (ha + 1)
                (Γ₁ ++ removeFormula ψ Γ₂) (A :: (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂₀)) :=
              .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ by
                  rcases List.mem_append.mp hχ with hL | hR
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                  · rcases List.mem_cons.mp hR with rfl | hR'
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                h_ante_lc (List.forall_mem_cons.mpr ⟨hAB.1, hrest⟩) ea
            have eb' : LKSeqAt R ExtraAx allowRingQ c (hb + 1)
                (Γ₁ ++ removeFormula ψ Γ₂) (B :: (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂₀)) :=
              .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ by
                  rcases List.mem_append.mp hχ with hL | hR
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                  · rcases List.mem_cons.mp hR with rfl | hR'
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                h_ante_lc (List.forall_mem_cons.mpr ⟨hAB.2, hrest⟩) eb
            have e_and := LKSeqAt.and_right ea' eb'
            refine ⟨_, .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ ?_) h_ante_lc h_succ_lc' e_and⟩
            rcases List.mem_cons.mp hχ with rfl | hχ'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp hχ' with hL | hR
              · exact List.mem_append_left _ hL
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
          | @forallInd_right v i' h₂₀ body _ Δ₂₀ hb hi'_b hi'_Γ₂ hi'_Δ₂₀ d₂₀ =>
            let avoid := body.freeIndVars ∪
              unionFreeIndVars (Γ₁ ++ (ψ :: Δ₁₀) ++ Γ₂ ++ Δ₂₀)
            let i'' := freshVarOfFinset avoid
            have hi''_not := freshVarOfFinset_notMem avoid
            have hi''_b : i'' ∉ body.freeIndVars :=
              fun hm ↦ hi''_not (Finset.mem_union_left _ hm)
            have hi''_all : ∀ χ ∈ Γ₁ ++ (ψ :: Δ₁₀) ++ Γ₂ ++ Δ₂₀, i'' ∉ χ.freeIndVars :=
              fun χ hχ hm ↦ hi''_not (Finset.mem_union_right _ (mem_unionFreeIndVars hχ hm))
            have d₂₀_sub := d₂₀.psubst hValid
              (σ_i := Function.update IndTerm.fvar i' (.fvar i'')) (σ_r := RingTerm.fvar)
              (fun w ↦ by
  by_cases hw : w = i' <;> simp only [Function.update_apply, hw, ↓reduceIte]
  exacts [trivial, trivial])
              (fun _ ↦ trivial)
            have hΓ₂_eq : (Γ₂.map fun χ ↦ χ.substInd i' (.fvar i'')) = Γ₂ :=
              map_substInd_of_notMem hi'_Γ₂ _
            have hΔ₂_eq : (Δ₂₀.map fun χ ↦ χ.substInd i' (.fvar i'')) = Δ₂₀ :=
              map_substInd_of_notMem hi'_Δ₂₀ _
            have hop_eq : (body.openInd 0 (.fvar i')).substInd i' (.fvar i'') =
                body.openInd 0 (.fvar i'') :=
              Formula.substInd_openInd_fvar 0 hi'_b trivial
            change LKSeqAt R ExtraAx allowRingQ c h₂₀
              (Γ₂.map fun χ ↦ χ.substInd i' (.fvar i''))
              (((body.openInd 0 (.fvar i')).substInd i' (.fvar i'')) ::
                (Δ₂₀.map fun χ ↦ χ.substInd i' (.fvar i''))) at d₂₀_sub
            rw [hΓ₂_eq, hΔ₂_eq, hop_eq] at d₂₀_sub
            obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀_sub
            have hrest := isLC_append (isLC_removeFormula (ψ := ψ) hlc₁_full.2)
              (fun χ hχ ↦ hlc₂.2 χ (List.mem_cons_of_mem _ hχ))
            have e₁ : LKSeqAt R ExtraAx allowRingQ c (h' + 1)
                (Γ₁ ++ removeFormula ψ Γ₂)
                ((body.openInd 0 (.fvar i'')) :: (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂₀)) :=
              .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ by
                  rcases List.mem_append.mp hχ with hL | hR
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                  · rcases List.mem_cons.mp hR with rfl | hR'
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                h_ante_lc (List.forall_mem_cons.mpr ⟨hb.openInd_isLCAt trivial, hrest⟩) e
            have e₂ := LKSeqAt.forallInd_right v i'' hb hi''_b
              (fun χ hχ ↦ by
                rcases List.mem_append.mp hχ with hL | hR
                · exact hi''_all χ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hL)))
                · exact hi''_all χ (List.mem_append_left _ (List.mem_append_right _
                    (mem_removeFormula_iff.mp hR).1)))
              (fun χ hχ ↦ by
                rcases List.mem_append.mp hχ with hL | hR
                · exact hi''_all χ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ (mem_removeFormula_iff.mp hL).1)))
                · exact hi''_all χ (List.mem_append_right _ hR)) e₁
            refine ⟨_, .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ ?_) h_ante_lc h_succ_lc' e₂⟩
            rcases List.mem_cons.mp hχ with rfl | hχ'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp hχ' with hL | hR
              · exact List.mem_append_left _ hL
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
          | @existsInd_right v h₂₀ s body _ Δ₂₀ hs hb d₂₀ =>
            obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀
            have hrest := isLC_append (isLC_removeFormula (ψ := ψ) hlc₁_full.2)
              (fun χ hχ ↦ hlc₂.2 χ (List.mem_cons_of_mem _ hχ))
            have e₁ : LKSeqAt R ExtraAx allowRingQ c (h' + 1)
                (Γ₁ ++ removeFormula ψ Γ₂)
                ((body.openInd 0 s) :: (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂₀)) :=
              .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ by
                  rcases List.mem_append.mp hχ with hL | hR
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                  · rcases List.mem_cons.mp hR with rfl | hR'
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                h_ante_lc (List.forall_mem_cons.mpr ⟨hb.openInd_isLCAt hs, hrest⟩) e
            have e₂ := LKSeqAt.existsInd_right v hs hb e₁
            refine ⟨_, .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ ?_) h_ante_lc h_succ_lc' e₂⟩
            rcases List.mem_cons.mp hχ with rfl | hχ'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp hχ' with hL | hR
              · exact List.mem_append_left _ hL
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
          | @forallRing_right y y' h₂₀ body _ Δ₂₀ hrq hb hy'_b hy'_Γ₂ hy'_Δ₂₀ d₂₀ =>
            let avoid := body.freeRingVars ∪
              unionFreeRingVars (Γ₁ ++ (ψ :: Δ₁₀) ++ Γ₂ ++ Δ₂₀)
            let y'' := freshVarOfFinset avoid
            have hy''_not := freshVarOfFinset_notMem avoid
            have hy''_b : y'' ∉ body.freeRingVars :=
              fun hm ↦ hy''_not (Finset.mem_union_left _ hm)
            have hy''_all : ∀ χ ∈ Γ₁ ++ (ψ :: Δ₁₀) ++ Γ₂ ++ Δ₂₀, y'' ∉ χ.freeRingVars :=
              fun χ hχ hm ↦ hy''_not (Finset.mem_union_right _ (mem_unionFreeRingVars hχ hm))
            have d₂₀_sub := d₂₀.psubst hValid
              (σ_i := IndTerm.fvar) (σ_r := Function.update RingTerm.fvar y' (.fvar y''))
              (fun _ ↦ trivial)
              (fun z ↦ by
  by_cases hz : z = y' <;> simp only [Function.update_apply, hz, ↓reduceIte]
  exacts [trivial, trivial])
            have hΓ₂_eq : (Γ₂.map fun χ ↦ χ.substRing y' (.fvar y'')) = Γ₂ :=
              map_substRing_of_notMem hy'_Γ₂ _
            have hΔ₂_eq : (Δ₂₀.map fun χ ↦ χ.substRing y' (.fvar y'')) = Δ₂₀ :=
              map_substRing_of_notMem hy'_Δ₂₀ _
            have hop_eq : (body.openRing 0 (.fvar y')).substRing y' (.fvar y'') =
                body.openRing 0 (.fvar y'') :=
              Formula.substRing_openRing_fvar 0 hy'_b trivial
            change LKSeqAt R ExtraAx allowRingQ c h₂₀
              (Γ₂.map fun χ ↦ χ.substRing y' (.fvar y''))
              (((body.openRing 0 (.fvar y')).substRing y' (.fvar y'')) ::
                (Δ₂₀.map fun χ ↦ χ.substRing y' (.fvar y''))) at d₂₀_sub
            rw [hΓ₂_eq, hΔ₂_eq, hop_eq] at d₂₀_sub
            obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀_sub
            have hrest := isLC_append (isLC_removeFormula (ψ := ψ) hlc₁_full.2)
              (fun χ hχ ↦ hlc₂.2 χ (List.mem_cons_of_mem _ hχ))
            have e₁ : LKSeqAt R ExtraAx allowRingQ c (h' + 1)
                (Γ₁ ++ removeFormula ψ Γ₂)
                ((body.openRing 0 (.fvar y'')) :: (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂₀)) :=
              .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ by
                  rcases List.mem_append.mp hχ with hL | hR
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                  · rcases List.mem_cons.mp hR with rfl | hR'
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                h_ante_lc (List.forall_mem_cons.mpr ⟨hb.openRing_isLCAt trivial, hrest⟩) e
            have e₂ := LKSeqAt.forallRing_right y y'' hrq hb hy''_b
              (fun χ hχ ↦ by
                rcases List.mem_append.mp hχ with hL | hR
                · exact hy''_all χ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hL)))
                · exact hy''_all χ (List.mem_append_left _ (List.mem_append_right _
                    (mem_removeFormula_iff.mp hR).1)))
              (fun χ hχ ↦ by
                rcases List.mem_append.mp hχ with hL | hR
                · exact hy''_all χ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ (mem_removeFormula_iff.mp hL).1)))
                · exact hy''_all χ (List.mem_append_right _ hR)) e₁
            refine ⟨_, .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ ?_) h_ante_lc h_succ_lc' e₂⟩
            rcases List.mem_cons.mp hχ with rfl | hχ'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp hχ' with hL | hR
              · exact List.mem_append_left _ hL
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
          | @existsRing_right y h₂₀ t body _ Δ₂₀ hrq ht hb d₂₀ =>
            obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀
            have hrest := isLC_append (isLC_removeFormula (ψ := ψ) hlc₁_full.2)
              (fun χ hχ ↦ hlc₂.2 χ (List.mem_cons_of_mem _ hχ))
            have e₁ : LKSeqAt R ExtraAx allowRingQ c (h' + 1)
                (Γ₁ ++ removeFormula ψ Γ₂)
                ((body.openRing 0 t) :: (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂₀)) :=
              .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ by
                  rcases List.mem_append.mp hχ with hL | hR
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                  · rcases List.mem_cons.mp hR with rfl | hR'
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                h_ante_lc (List.forall_mem_cons.mpr ⟨hb.openRing_isLCAt ht, hrest⟩) e
            have e₂ := LKSeqAt.existsRing_right y hrq ht hb e₁
            refine ⟨_, .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ ?_) h_ante_lc h_succ_lc' e₂⟩
            rcases List.mem_cons.mp hχ with rfl | hχ'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp hχ' with hL | hR
              · exact List.mem_append_left _ hL
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
          | @ind i' h₂₀ s body Γ₂₀ Δ₂₀ hs hb hInd hi'_b hi'_Γ₂₀ hi'_Δ₂₀ d₂₀ =>
            have h0_ne : body.openInd 0 .zero ≠ ψ :=
              fun heq ↦ hnotInd (heq ▸ hInd.openInd 0 .zero)
            have hi_ne : ∀ u, body.openInd 0 u ≠ ψ :=
              fun u heq ↦ hnotInd (heq ▸ hInd.openInd 0 u)
            let avoid := body.freeIndVars ∪
              unionFreeIndVars (Γ₁ ++ (ψ :: Δ₁₀) ++ Γ₂₀ ++ Δ₂₀)
            let i'' := freshVarOfFinset avoid
            have hi''_not := freshVarOfFinset_notMem avoid
            have hi''_b : i'' ∉ body.freeIndVars :=
              fun hm ↦ hi''_not (Finset.mem_union_left _ hm)
            have hi''_all : ∀ χ ∈ Γ₁ ++ (ψ :: Δ₁₀) ++ Γ₂₀ ++ Δ₂₀, i'' ∉ χ.freeIndVars :=
              fun χ hχ hm ↦ hi''_not (Finset.mem_union_right _ (mem_unionFreeIndVars hχ hm))
            have d₂₀_sub := d₂₀.psubst hValid
              (σ_i := Function.update IndTerm.fvar i' (.fvar i'')) (σ_r := RingTerm.fvar)
              (fun w ↦ by
  by_cases hw : w = i' <;> simp only [Function.update_apply, hw, ↓reduceIte]
  exacts [trivial, trivial])
              (fun _ ↦ trivial)
            have hΓ₂_eq : (Γ₂₀.map fun χ ↦ χ.substInd i' (.fvar i'')) = Γ₂₀ :=
              map_substInd_of_notMem hi'_Γ₂₀ _
            have hΔ₂_eq : (Δ₂₀.map fun χ ↦ χ.substInd i' (.fvar i'')) = Δ₂₀ :=
              map_substInd_of_notMem hi'_Δ₂₀ _
            have hop1 : (body.openInd 0 (.fvar i')).substInd i' (.fvar i'') =
                body.openInd 0 (.fvar i'') :=
              Formula.substInd_openInd_fvar 0 hi'_b trivial
            have hop2 := substInd_openInd_succ_fvar (i'' := i'') hi'_b
            change LKSeqAt R ExtraAx allowRingQ c h₂₀
              (((body.openInd 0 (.fvar i')).substInd i' (.fvar i'')) ::
                (Γ₂₀.map fun χ ↦ χ.substInd i' (.fvar i'')))
              (((body.openInd 0 (.succ (.fvar i'))).substInd i' (.fvar i'')) ::
                (Δ₂₀.map fun χ ↦ χ.substInd i' (.fvar i''))) at d₂₀_sub
            rw [hΓ₂_eq, hΔ₂_eq, hop1, hop2] at d₂₀_sub
            obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀_sub
            rw [removeFormula_cons_of_ne (hi_ne _)] at e
            have hrest_ante : ∀ χ ∈ Γ₁ ++ removeFormula ψ Γ₂₀, χ.IsLC :=
              isLC_append hlc₁_full.1 (isLC_removeFormula
                (fun χ hχ ↦ hlc₂.1 χ (List.mem_cons_of_mem _ hχ)))
            have hrest_succ : ∀ χ ∈ removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂₀, χ.IsLC :=
              isLC_append (isLC_removeFormula (ψ := ψ) hlc₁_full.2)
                (fun χ hχ ↦ hlc₂.2 χ (List.mem_cons_of_mem _ hχ))
            have e₁ : LKSeqAt R ExtraAx allowRingQ c (h' + 1)
                ((body.openInd 0 (.fvar i'')) :: (Γ₁ ++ removeFormula ψ Γ₂₀))
                ((body.openInd 0 (.succ (.fvar i''))) :: (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂₀)) :=
              .struct (fun χ hχ ↦ by
                  rcases List.mem_append.mp hχ with hL | hR
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                  · rcases List.mem_cons.mp hR with rfl | hR'
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                (fun χ hχ ↦ by
                  rcases List.mem_append.mp hχ with hL | hR
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                  · rcases List.mem_cons.mp hR with rfl | hR'
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                (List.forall_mem_cons.mpr ⟨hb.openInd_isLCAt trivial, hrest_ante⟩)
                (List.forall_mem_cons.mpr ⟨hb.openInd_isLCAt (IndTerm.succ_isLC trivial),
                  hrest_succ⟩) e
            have e_ind := LKSeqAt.ind i'' hs hb hInd hi''_b
              (fun χ hχ ↦ by
                rcases List.mem_append.mp hχ with hL | hR
                · exact hi''_all χ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hL)))
                · exact hi''_all χ (List.mem_append_left _ (List.mem_append_right _
                    (mem_removeFormula_iff.mp hR).1)))
              (fun χ hχ ↦ by
                rcases List.mem_append.mp hχ with hL | hR
                · exact hi''_all χ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ (mem_removeFormula_iff.mp hL).1)))
                · exact hi''_all χ (List.mem_append_right _ hR)) e₁
            rw [removeFormula_cons_of_ne h0_ne] at h_ante_lc ⊢
            refine ⟨_, .struct (fun χ hχ ↦ ?_) (fun χ hχ ↦ ?_) h_ante_lc h_succ_lc' e_ind⟩
            · rcases List.mem_cons.mp hχ with rfl | hχ'
              · exact List.mem_append_right _ List.mem_cons_self
              · rcases List.mem_append.mp hχ' with hL | hR
                · exact List.mem_append_left _ hL
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
            · rcases List.mem_cons.mp hχ with rfl | hχ'
              · exact List.mem_append_right _ List.mem_cons_self
              · rcases List.mem_append.mp hχ' with hL | hR
                · exact List.mem_append_left _ hL
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
          | @cut h₂₁ h₂₂ ξ _ _ hcut₂ d₂₁ d₂₂ =>
            obtain ⟨ha, ea⟩ := ih (h₁ + h₂₁) (by omega) le_rfl d₁_full d₂₁
            obtain ⟨hb, eb⟩ := ih (h₁ + h₂₂) (by omega) le_rfl d₁_full d₂₂
            by_cases hξ : ξ = ψ
            · subst hξ
              rw [removeFormula_cons_self] at eb
              exact ⟨hb, eb⟩
            · rw [removeFormula_cons_of_ne hξ] at eb
              have ea' : LKSeqAt R ExtraAx allowRingQ c (ha + 1)
                  (Γ₁ ++ removeFormula ψ Γ₂)
                  (ξ :: (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂)) :=
                .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ by
                    rcases List.mem_append.mp hχ with hL | hR
                    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                    · rcases List.mem_cons.mp hR with rfl | hR'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                  h_ante_lc (List.forall_mem_cons.mpr
                    ⟨(d₂₁.isLC hValid).2 ξ List.mem_cons_self, h_succ_lc'⟩) ea
              have eb' : LKSeqAt R ExtraAx allowRingQ c (hb + 1)
                  (ξ :: (Γ₁ ++ removeFormula ψ Γ₂))
                  (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂) :=
                .struct (fun χ hχ ↦ by
                    rcases List.mem_append.mp hχ with hL | hR
                    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                    · rcases List.mem_cons.mp hR with rfl | hR'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                  (fun χ hχ ↦ hχ)
                  (List.forall_mem_cons.mpr ⟨(d₂₁.isLC hValid).2 ξ List.mem_cons_self, h_ante_lc⟩)
                  h_succ_lc' eb
              exact ⟨_, .cut hcut₂ ea' eb'⟩
          -- Now the 7 left logical rules of `d₂`:
          | @not_left h₂₀ B Γ₂₀ _ d₂₀ =>
            by_cases hprin : B.not = ψ
            · -- PRINCIPAL `¬B = ψ`:
              subst hprin
              cases rp with
              | @not_right h₁₀ _ _ _ d₁₀ =>
                have hne : B ≠ B.not := fun heq ↦ by
                  have := congrArg Formula.logicalSize heq
                  simp [Formula.logicalSize_not] at this
                obtain ⟨ha, ea⟩ := ih (h₁₀ + (h₂₀ + 1)) (by omega) le_rfl d₁₀
                  (LKSeqAt.not_left d₂₀)
                obtain ⟨hb, eb⟩ := ih ((h₁₀ + 1) + h₂₀) (by omega) le_rfl
                  (LKSeqAt.not_right d₁₀) d₂₀
                rw [removeFormula_cons_self] at ea eb h_succ_lc'
                rw [removeFormula_cons_self, removeFormula_cons_self]
                have hB_lc : B.IsLC := (d₁₀.isLC hValid).1 B List.mem_cons_self
                have h_goal_ante : ∀ χ ∈ Γ₁ ++ removeFormula B.not Γ₂₀, χ.IsLC :=
                  isLC_append hlc₁_full.1 (isLC_removeFormula
                    (fun χ hχ ↦ hlc₂.1 χ (List.mem_cons_of_mem _ hχ)))
                have h_goal_succ : ∀ χ ∈ removeFormula B.not Δ₁₀ ++ Δ₂, χ.IsLC := h_succ_lc'
                have eb' : LKSeqAt R ExtraAx allowRingQ c (hb + 1)
                    (Γ₁ ++ removeFormula B.not Γ₂₀)
                    (B :: (removeFormula B.not Δ₁₀ ++ Δ₂)) :=
                  .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ by
                      rcases List.mem_append.mp hχ with hL | hR
                      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                      · rcases List.mem_cons.mp hR with rfl | hR'
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                    h_goal_ante (List.forall_mem_cons.mpr ⟨hB_lc, h_goal_succ⟩) eb
                have ea' : LKSeqAt R ExtraAx allowRingQ c (ha + 1)
                    (B :: (Γ₁ ++ removeFormula B.not Γ₂₀))
                    (removeFormula B.not Δ₁₀ ++ Δ₂) :=
                  .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ hχ)
                    (List.forall_mem_cons.mpr ⟨hB_lc, h_goal_ante⟩) h_goal_succ ea
                exact ⟨_, .cut (lt_of_lt_of_le (Formula.freeCutRank_lt_of_not hnotInd) hrk)
                  eb' ea'⟩
            · -- Non-principal `B.not ≠ ψ`:
              rw [removeFormula_cons_of_ne hprin]
              obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀
              have hB_lc : B.IsLC := (d₂₀.isLC hValid).2 B List.mem_cons_self
              have h_ante₀ : ∀ χ ∈ Γ₁ ++ removeFormula ψ Γ₂₀, χ.IsLC :=
                isLC_append hlc₁_full.1 (isLC_removeFormula
                  (fun χ hχ ↦ hlc₂.1 χ (List.mem_cons_of_mem _ hχ)))
              have e₁ : LKSeqAt R ExtraAx allowRingQ c (h' + 1)
                  (Γ₁ ++ removeFormula ψ Γ₂₀)
                  (B :: (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂)) :=
                .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ by
                    rcases List.mem_append.mp hχ with hL | hR
                    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                    · rcases List.mem_cons.mp hR with rfl | hR'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                  h_ante₀ (List.forall_mem_cons.mpr ⟨hB_lc, h_succ_lc'⟩) e
              exact ⟨h' + 3, lkSeq_swap_ante_head hValid (.not_left e₁)⟩
          | @or_left h₂₁ h₂₂ A B Γ₂₀ _ d₂₁ d₂₂ =>
            by_cases hprin : A.or B = ψ
            · -- PRINCIPAL `A ∨ B = ψ`:
              subst hprin
              cases rp with
              | @or_right h₁₀ _ _ _ _ d₁₀ =>
                have hA_ne : A ≠ A.or B := fun heq ↦ by
                  have := congrArg Formula.logicalSize heq
                  simp [Formula.logicalSize_or] at this; omega
                have hB_ne : B ≠ A.or B := fun heq ↦ by
                  have := congrArg Formula.logicalSize heq
                  simp [Formula.logicalSize_or] at this; omega
                obtain ⟨h₀, e₀⟩ := ih (h₁₀ + (max h₂₁ h₂₂ + 1)) (by omega) le_rfl d₁₀
                  (LKSeqAt.or_left d₂₁ d₂₂)
                obtain ⟨ha, ea⟩ := ih ((h₁₀ + 1) + h₂₁) (by omega) le_rfl
                  (LKSeqAt.or_right d₁₀) d₂₁
                obtain ⟨hb, eb⟩ := ih ((h₁₀ + 1) + h₂₂) (by omega) le_rfl
                  (LKSeqAt.or_right d₁₀) d₂₂
                rw [removeFormula_cons_self, removeFormula_cons_of_ne hA_ne,
                  removeFormula_cons_of_ne hB_ne] at e₀
                rw [removeFormula_cons_self, removeFormula_cons_of_ne hA_ne] at ea
                rw [removeFormula_cons_self, removeFormula_cons_of_ne hB_ne] at eb
                rw [removeFormula_cons_self] at h_succ_lc'
                rw [removeFormula_cons_self, removeFormula_cons_self]
                have hAB := hlc₁_full.2 _ List.mem_cons_self
                have h_goal_ante : ∀ χ ∈ Γ₁ ++ removeFormula (A.or B) Γ₂₀, χ.IsLC :=
                  isLC_append hlc₁_full.1 (isLC_removeFormula
                    (fun χ hχ ↦ hlc₂.1 χ (List.mem_cons_of_mem _ hχ)))
                have h_goal_succ : ∀ χ ∈ removeFormula (A.or B) Δ₁₀ ++ Δ₂, χ.IsLC := h_succ_lc'
                have ea_hd : LKSeqAt R ExtraAx allowRingQ c (ha + 1)
                    (A :: (Γ₁ ++ removeFormula (A.or B) Γ₂₀))
                    (B :: (removeFormula (A.or B) Δ₁₀ ++ Δ₂)) :=
                  .struct (fun χ hχ ↦ by
                      rcases List.mem_append.mp hχ with hL | hR
                      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                      · rcases List.mem_cons.mp hR with rfl | hR'
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                    (fun χ hχ ↦ List.mem_cons_of_mem _ hχ)
                    (List.forall_mem_cons.mpr ⟨hAB.1, h_goal_ante⟩)
                    (List.forall_mem_cons.mpr ⟨hAB.2, h_goal_succ⟩) ea
                have hlt := Formula.freeCutRank_lt_of_or hnotInd
                have e_mid : LKSeqAt R ExtraAx allowRingQ c _
                    (Γ₁ ++ removeFormula (A.or B) Γ₂₀)
                    (B :: (removeFormula (A.or B) Δ₁₀ ++ Δ₂)) :=
                  .cut (lt_of_lt_of_le hlt.1 hrk) e₀ ea_hd
                have eb_hd : LKSeqAt R ExtraAx allowRingQ c (hb + 1)
                    (B :: (Γ₁ ++ removeFormula (A.or B) Γ₂₀))
                    (removeFormula (A.or B) Δ₁₀ ++ Δ₂) :=
                  .struct (fun χ hχ ↦ by
                      rcases List.mem_append.mp hχ with hL | hR
                      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                      · rcases List.mem_cons.mp hR with rfl | hR'
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                    (fun χ hχ ↦ hχ)
                    (List.forall_mem_cons.mpr ⟨hAB.2, h_goal_ante⟩) h_goal_succ eb
                exact ⟨_, .cut (lt_of_lt_of_le hlt.2 hrk) e_mid eb_hd⟩
            · -- Non-principal `A.or B ≠ ψ`:
              rw [removeFormula_cons_of_ne hprin]
              obtain ⟨ha, ea⟩ := ih (h₁ + h₂₁) (by omega) le_rfl d₁_full d₂₁
              obtain ⟨hb, eb⟩ := ih (h₁ + h₂₂) (by omega) le_rfl d₁_full d₂₂
              have hAB := hlc₂.1 _ List.mem_cons_self
              have ea' := lkSeq_weaken_ante_mid hValid hAB.1 ea
              have eb' := lkSeq_weaken_ante_mid hValid hAB.2 eb
              exact ⟨_, lkSeq_swap_ante_head hValid (.or_left ea' eb')⟩
          | @and_left h₂₀ A B Γ₂₀ _ d₂₀ =>
            by_cases hprin : A.and B = ψ
            · -- PRINCIPAL `A ∧ B = ψ`:
              subst hprin
              cases rp with
              | @and_right h₁₁ h₁₂ _ _ _ _ d₁₁ d₁₂ =>
                have hA_ne : A ≠ A.and B := fun heq ↦ by
                  have := congrArg Formula.logicalSize heq
                  simp [Formula.logicalSize_and] at this; omega
                have hB_ne : B ≠ A.and B := fun heq ↦ by
                  have := congrArg Formula.logicalSize heq
                  simp [Formula.logicalSize_and] at this; omega
                obtain ⟨ha, ea⟩ := ih (h₁₁ + (h₂₀ + 1)) (by omega) le_rfl d₁₁
                  (LKSeqAt.and_left d₂₀)
                obtain ⟨hb, eb⟩ := ih (h₁₂ + (h₂₀ + 1)) (by omega) le_rfl d₁₂
                  (LKSeqAt.and_left d₂₀)
                obtain ⟨h₀, e₀⟩ := ih ((max h₁₁ h₁₂ + 1) + h₂₀) (by omega) le_rfl
                  (LKSeqAt.and_right d₁₁ d₁₂) d₂₀
                rw [removeFormula_cons_self, removeFormula_cons_of_ne hA_ne] at ea
                rw [removeFormula_cons_self, removeFormula_cons_of_ne hB_ne] at eb
                rw [removeFormula_cons_self, removeFormula_cons_of_ne hA_ne,
                  removeFormula_cons_of_ne hB_ne] at e₀
                rw [removeFormula_cons_self] at h_succ_lc'
                rw [removeFormula_cons_self, removeFormula_cons_self]
                have hAB := hlc₁_full.2 _ List.mem_cons_self
                have h_goal_ante : ∀ χ ∈ Γ₁ ++ removeFormula (A.and B) Γ₂₀, χ.IsLC :=
                  isLC_append hlc₁_full.1 (isLC_removeFormula
                    (fun χ hχ ↦ hlc₂.1 χ (List.mem_cons_of_mem _ hχ)))
                have h_goal_succ : ∀ χ ∈ removeFormula (A.and B) Δ₁₀ ++ Δ₂, χ.IsLC := h_succ_lc'
                have e₀_B : LKSeqAt R ExtraAx allowRingQ c (h₀ + 1)
                    (B :: A :: (Γ₁ ++ removeFormula (A.and B) Γ₂₀))
                    (removeFormula (A.and B) Δ₁₀ ++ Δ₂) :=
                  .struct (fun χ hχ ↦ by
                      rcases List.mem_append.mp hχ with hL | hR
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_append_left _ hL))
                      · rcases List.mem_cons.mp hR with rfl | hR'
                        · exact List.mem_cons_of_mem _ List.mem_cons_self
                        · rcases List.mem_cons.mp hR' with rfl | hR''
                          · exact List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_append_right _ hR'')))
                    (fun χ hχ ↦ hχ)
                    (List.forall_mem_cons.mpr ⟨hAB.2,
                      List.forall_mem_cons.mpr ⟨hAB.1, h_goal_ante⟩⟩) h_goal_succ e₀
                have eb_w : LKSeqAt R ExtraAx allowRingQ c (hb + 1)
                    (A :: (Γ₁ ++ removeFormula (A.and B) Γ₂₀))
                    (B :: (removeFormula (A.and B) Δ₁₀ ++ Δ₂)) :=
                  .struct (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) (fun χ hχ ↦ hχ)
                    (List.forall_mem_cons.mpr ⟨hAB.1, h_goal_ante⟩)
                    (List.forall_mem_cons.mpr ⟨hAB.2, h_goal_succ⟩) eb
                have hlt := Formula.freeCutRank_lt_of_and hnotInd
                have e_mid : LKSeqAt R ExtraAx allowRingQ c _
                    (A :: (Γ₁ ++ removeFormula (A.and B) Γ₂₀))
                    (removeFormula (A.and B) Δ₁₀ ++ Δ₂) :=
                  .cut (lt_of_lt_of_le hlt.2 hrk) eb_w e₀_B
                exact ⟨_, .cut (lt_of_lt_of_le hlt.1 hrk) ea e_mid⟩
            · -- Non-principal `A.and B ≠ ψ`:
              rw [removeFormula_cons_of_ne hprin]
              obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀
              have hAB := hlc₂.1 _ List.mem_cons_self
              have h_ante₀ : ∀ χ ∈ Γ₁ ++ removeFormula ψ Γ₂₀, χ.IsLC :=
                isLC_append hlc₁_full.1 (isLC_removeFormula
                  (fun χ hχ ↦ hlc₂.1 χ (List.mem_cons_of_mem _ hχ)))
              have e₁ : LKSeqAt R ExtraAx allowRingQ c (h' + 1)
                  (A :: B :: (Γ₁ ++ removeFormula ψ Γ₂₀))
                  (removeFormula ψ (ψ :: Δ₁₀) ++ Δ₂) :=
                .struct (fun χ hχ ↦ by
                    rcases List.mem_append.mp hχ with hL | hR
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_append_left _ hL))
                    · obtain ⟨hm, hne⟩ := mem_removeFormula_iff.mp hR
                      rcases List.mem_cons.mp hm with rfl | hm'
                      · exact List.mem_cons_self
                      · rcases List.mem_cons.mp hm' with rfl | hm''
                        · exact List.mem_cons_of_mem _ List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_append_right _ (mem_removeFormula_iff.mpr ⟨hm'', hne⟩))))
                  (fun χ hχ ↦ hχ)
                  (List.forall_mem_cons.mpr ⟨hAB.1, List.forall_mem_cons.mpr ⟨hAB.2, h_ante₀⟩⟩)
                  h_succ_lc' e
              exact ⟨_, lkSeq_swap_ante_head hValid (.and_left e₁)⟩
          | @forallInd_left v h₂₀ s body Γ₂₀ _ hs hb d₂₀ =>
            by_cases hprin : Formula.forallInd v body = ψ
            · -- PRINCIPAL `∀i body = ψ`:
              subst hprin
              cases rp with
              | @forallInd_right _ i' h₁₀ _ _ _ _ hi'_b hi'_Γ₁ hi'_Δ₁₀ d₁₀ =>
                have d₁₀_s := d₁₀.psubst hValid
                  (σ_i := Function.update IndTerm.fvar i' s) (σ_r := RingTerm.fvar)
                  (fun w ↦ by
  by_cases hw : w = i' <;> simp only [Function.update_apply, hw, ↓reduceIte]
  exacts [hs, trivial])
                  (fun _ ↦ trivial)
                have hΓ₁_eq : (Γ₁.map fun χ ↦ χ.substInd i' s) = Γ₁ :=
                  map_substInd_of_notMem hi'_Γ₁ _
                have hΔ₁_eq : (Δ₁₀.map fun χ ↦ χ.substInd i' s) = Δ₁₀ :=
                  map_substInd_of_notMem hi'_Δ₁₀ _
                have hop_s : (body.openInd 0 (.fvar i')).substInd i' s = body.openInd 0 s :=
                  Formula.substInd_openInd_fvar 0 hi'_b hs
                change LKSeqAt R ExtraAx allowRingQ c h₁₀
                  (Γ₁.map fun χ ↦ χ.substInd i' s)
                  (((body.openInd 0 (.fvar i')).substInd i' s) ::
                    (Δ₁₀.map fun χ ↦ χ.substInd i' s)) at d₁₀_s
                rw [hΓ₁_eq, hΔ₁_eq, hop_s] at d₁₀_s
                have hθ_ne : body.openInd 0 s ≠ .forallInd v body := fun heq ↦ by
                  have := congrArg Formula.logicalSize heq; simp [
                    Formula.logicalSize_forallInd] at this
                obtain ⟨ha, ea⟩ := ih (h₁₀ + (h₂₀ + 1)) (by omega) le_rfl d₁₀_s
                  (LKSeqAt.forallInd_left v hs hb d₂₀)
                obtain ⟨hb', eb⟩ := ih ((h₁₀ + 1) + h₂₀) (by omega) le_rfl d₁_full d₂₀
                rw [removeFormula_cons_self, removeFormula_cons_of_ne hθ_ne] at ea eb
                rw [removeFormula_cons_self] at h_succ_lc'
                rw [removeFormula_cons_self, removeFormula_cons_self]
                have h_goal_ante :
                    ∀ χ ∈ Γ₁ ++ removeFormula (Formula.forallInd v body) Γ₂₀, χ.IsLC :=
                  isLC_append hlc₁_full.1 (isLC_removeFormula
                    (fun χ hχ ↦ hlc₂.1 χ (List.mem_cons_of_mem _ hχ)))
                have eb_hd : LKSeqAt R ExtraAx allowRingQ c (hb' + 1)
                    ((body.openInd 0 s) :: (Γ₁ ++ removeFormula (Formula.forallInd v body) Γ₂₀))
                    (removeFormula (Formula.forallInd v body) Δ₁₀ ++ Δ₂) :=
                  .struct (fun χ hχ ↦ by
                      rcases List.mem_append.mp hχ with hL | hR
                      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                      · rcases List.mem_cons.mp hR with rfl | hR'
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                    (fun χ hχ ↦ hχ)
                    (List.forall_mem_cons.mpr ⟨hb.openInd_isLCAt hs, h_goal_ante⟩) h_succ_lc' eb
                exact ⟨_, .cut (lt_of_lt_of_le
                  (Formula.freeCutRank_lt_of_forallInd hnotInd s) hrk) ea eb_hd⟩
            · -- Non-principal `∀i body ≠ ψ`:
              rw [removeFormula_cons_of_ne hprin]
              obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀
              have e₁ := lkSeq_weaken_ante_mid hValid (hb.openInd_isLCAt hs) e
              exact ⟨_, lkSeq_swap_ante_head hValid (.forallInd_left v hs hb e₁)⟩
          | @existsInd_left v i' h₂₀ body Γ₂₀ _ hb hi'_b hi'_Γ₂₀ hi'_Δ₂ d₂₀ =>
            by_cases hprin : Formula.existsInd v body = ψ
            · -- PRINCIPAL `∃i body = ψ`:
              subst hprin
              cases rp with
              | @existsInd_right _ h₁₀ s _ _ _ hs _ d₁₀ =>
                have d₂₀_s := d₂₀.psubst hValid
                  (σ_i := Function.update IndTerm.fvar i' s) (σ_r := RingTerm.fvar)
                  (fun w ↦ by
                    by_cases hw : w = i' <;> simp only [Function.update_apply, hw, ↓reduceIte]
                    exacts [hs, trivial])
                  (fun _ ↦ trivial)
                have hΓ₂_eq : (Γ₂₀.map fun χ ↦ χ.substInd i' s) = Γ₂₀ :=
                  map_substInd_of_notMem hi'_Γ₂₀ _
                have hΔ₂_eq : (Δ₂.map fun χ ↦ χ.substInd i' s) = Δ₂ :=
                  map_substInd_of_notMem hi'_Δ₂ _
                have hop_s : (body.openInd 0 (.fvar i')).substInd i' s = body.openInd 0 s :=
                  Formula.substInd_openInd_fvar 0 hi'_b hs
                change LKSeqAt R ExtraAx allowRingQ c h₂₀
                  (((body.openInd 0 (.fvar i')).substInd i' s) ::
                    (Γ₂₀.map fun χ ↦ χ.substInd i' s))
                  (Δ₂.map fun χ ↦ χ.substInd i' s) at d₂₀_s
                rw [hΓ₂_eq, hΔ₂_eq, hop_s] at d₂₀_s
                have hθ_ne : body.openInd 0 s ≠ .existsInd v body := fun heq ↦ by
                  have := congrArg Formula.logicalSize heq; simp [
                    Formula.logicalSize_existsInd] at this
                obtain ⟨ha, ea⟩ := ih (h₁₀ + (h₂₀ + 1)) (by omega) le_rfl d₁₀
                  (LKSeqAt.existsInd_left v i' hb hi'_b hi'_Γ₂₀ hi'_Δ₂ d₂₀)
                obtain ⟨hb', eb⟩ := ih ((h₁₀ + 1) + h₂₀) (by omega) le_rfl d₁_full d₂₀_s
                rw [removeFormula_cons_self, removeFormula_cons_of_ne hθ_ne] at ea eb
                rw [removeFormula_cons_self] at h_succ_lc'
                rw [removeFormula_cons_self, removeFormula_cons_self]
                have h_goal_ante :
                    ∀ χ ∈ Γ₁ ++ removeFormula (Formula.existsInd v body) Γ₂₀, χ.IsLC :=
                  isLC_append hlc₁_full.1 (isLC_removeFormula
                    (fun χ hχ ↦ hlc₂.1 χ (List.mem_cons_of_mem _ hχ)))
                have eb_hd : LKSeqAt R ExtraAx allowRingQ c (hb' + 1)
                    ((body.openInd 0 s) :: (Γ₁ ++ removeFormula (Formula.existsInd v body) Γ₂₀))
                    (removeFormula (Formula.existsInd v body) Δ₁₀ ++ Δ₂) :=
                  .struct (fun χ hχ ↦ by
                      rcases List.mem_append.mp hχ with hL | hR
                      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                      · rcases List.mem_cons.mp hR with rfl | hR'
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                    (fun χ hχ ↦ hχ)
                    (List.forall_mem_cons.mpr ⟨hb.openInd_isLCAt hs, h_goal_ante⟩) h_succ_lc' eb
                exact ⟨_, .cut (lt_of_lt_of_le
                  (Formula.freeCutRank_lt_of_existsInd hnotInd s) hrk) ea eb_hd⟩
            · -- Non-principal `∃i body ≠ ψ`:
              rw [removeFormula_cons_of_ne hprin]
              let avoid := body.freeIndVars ∪
                unionFreeIndVars (Γ₁ ++ (ψ :: Δ₁₀) ++ Γ₂₀ ++ Δ₂)
              let i'' := freshVarOfFinset avoid
              have hi''_not := freshVarOfFinset_notMem avoid
              have hi''_b : i'' ∉ body.freeIndVars :=
                fun hm ↦ hi''_not (Finset.mem_union_left _ hm)
              have hi''_all : ∀ χ ∈ Γ₁ ++ (ψ :: Δ₁₀) ++ Γ₂₀ ++ Δ₂, i'' ∉ χ.freeIndVars :=
                fun χ hχ hm ↦ hi''_not (Finset.mem_union_right _ (mem_unionFreeIndVars hχ hm))
              have d₂₀_sub := d₂₀.psubst hValid
                (σ_i := Function.update IndTerm.fvar i' (.fvar i'')) (σ_r := RingTerm.fvar)
                (fun w ↦ by
                  by_cases hw : w = i' <;> simp only [Function.update_apply, hw, ↓reduceIte]
                  exacts [trivial, trivial])
                (fun _ ↦ trivial)
              have hΓ₂_eq : (Γ₂₀.map fun χ ↦ χ.substInd i' (.fvar i'')) = Γ₂₀ :=
                map_substInd_of_notMem hi'_Γ₂₀ _
              have hΔ₂_eq : (Δ₂.map fun χ ↦ χ.substInd i' (.fvar i'')) = Δ₂ :=
                map_substInd_of_notMem hi'_Δ₂ _
              have hop_eq : (body.openInd 0 (.fvar i')).substInd i' (.fvar i'') =
                  body.openInd 0 (.fvar i'') :=
                Formula.substInd_openInd_fvar 0 hi'_b trivial
              change LKSeqAt R ExtraAx allowRingQ c h₂₀
                (((body.openInd 0 (.fvar i')).substInd i' (.fvar i'')) ::
                  (Γ₂₀.map fun χ ↦ χ.substInd i' (.fvar i'')))
                (Δ₂.map fun χ ↦ χ.substInd i' (.fvar i'')) at d₂₀_sub
              rw [hΓ₂_eq, hΔ₂_eq, hop_eq] at d₂₀_sub
              obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀_sub
              have e₁ := lkSeq_weaken_ante_mid hValid (hb.openInd_isLCAt (u := .fvar i'') trivial) e
              have e₂ := LKSeqAt.existsInd_left v i'' hb hi''_b
                (fun χ hχ ↦ by
                  rcases List.mem_append.mp hχ with hL | hR
                  · exact hi''_all χ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_left _ hL)))
                  · exact hi''_all χ (List.mem_append_left _ (List.mem_append_right _
                      (mem_removeFormula_iff.mp hR).1)))
                (fun χ hχ ↦ by
                  rcases List.mem_append.mp hχ with hL | hR
                  · exact hi''_all χ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_right _ (mem_removeFormula_iff.mp hL).1)))
                  · exact hi''_all χ (List.mem_append_right _ hR)) e₁
              exact ⟨_, lkSeq_swap_ante_head hValid e₂⟩
          | @forallRing_left y h₂₀ t body Γ₂₀ _ hrq ht hb d₂₀ =>
            by_cases hprin : Formula.forallRing y body = ψ
            · -- PRINCIPAL `∀y body = ψ`:
              subst hprin
              cases rp with
              | @forallRing_right _ y' h₁₀ _ _ _ _ _ hy'_b hy'_Γ₁ hy'_Δ₁₀ d₁₀ =>
                have d₁₀_t := d₁₀.psubst hValid
                  (σ_i := IndTerm.fvar) (σ_r := Function.update RingTerm.fvar y' t)
                  (fun _ ↦ trivial)
                  (fun z ↦ by
                    by_cases hz : z = y' <;> simp only [Function.update_apply, hz, ↓reduceIte]
                    exacts [ht, trivial])
                have hΓ₁_eq : (Γ₁.map fun χ ↦ χ.substRing y' t) = Γ₁ :=
                  map_substRing_of_notMem hy'_Γ₁ _
                have hΔ₁_eq : (Δ₁₀.map fun χ ↦ χ.substRing y' t) = Δ₁₀ :=
                  map_substRing_of_notMem hy'_Δ₁₀ _
                have hop_t : (body.openRing 0 (.fvar y')).substRing y' t = body.openRing 0 t :=
                  Formula.substRing_openRing_fvar 0 hy'_b ht
                change LKSeqAt R ExtraAx allowRingQ c h₁₀
                  (Γ₁.map fun χ ↦ χ.substRing y' t)
                  (((body.openRing 0 (.fvar y')).substRing y' t) ::
                    (Δ₁₀.map fun χ ↦ χ.substRing y' t)) at d₁₀_t
                rw [hΓ₁_eq, hΔ₁_eq, hop_t] at d₁₀_t
                have hθ_ne : body.openRing 0 t ≠ .forallRing y body := fun heq ↦ by
                  have := congrArg Formula.logicalSize heq; simp [
                    Formula.logicalSize_forallRing] at this
                obtain ⟨ha, ea⟩ := ih (h₁₀ + (h₂₀ + 1)) (by omega) le_rfl d₁₀_t
                  (LKSeqAt.forallRing_left y hrq ht hb d₂₀)
                obtain ⟨hb', eb⟩ := ih ((h₁₀ + 1) + h₂₀) (by omega) le_rfl d₁_full d₂₀
                rw [removeFormula_cons_self, removeFormula_cons_of_ne hθ_ne] at ea eb
                rw [removeFormula_cons_self] at h_succ_lc'
                rw [removeFormula_cons_self, removeFormula_cons_self]
                have h_goal_ante :
                    ∀ χ ∈ Γ₁ ++ removeFormula (Formula.forallRing y body) Γ₂₀, χ.IsLC :=
                  isLC_append hlc₁_full.1 (isLC_removeFormula
                    (fun χ hχ ↦ hlc₂.1 χ (List.mem_cons_of_mem _ hχ)))
                have eb_hd : LKSeqAt R ExtraAx allowRingQ c (hb' + 1)
                    ((body.openRing 0 t) :: (Γ₁ ++ removeFormula (Formula.forallRing y body) Γ₂₀))
                    (removeFormula (Formula.forallRing y body) Δ₁₀ ++ Δ₂) :=
                  .struct (fun χ hχ ↦ by
                      rcases List.mem_append.mp hχ with hL | hR
                      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                      · rcases List.mem_cons.mp hR with rfl | hR'
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                    (fun χ hχ ↦ hχ)
                    (List.forall_mem_cons.mpr ⟨hb.openRing_isLCAt ht, h_goal_ante⟩) h_succ_lc' eb
                exact ⟨_, .cut (lt_of_lt_of_le
                  (Formula.freeCutRank_lt_of_forallRing hnotInd t) hrk) ea eb_hd⟩
            · -- Non-principal `∀y body ≠ ψ`:
              rw [removeFormula_cons_of_ne hprin]
              obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀
              have e₁ := lkSeq_weaken_ante_mid hValid (hb.openRing_isLCAt ht) e
              exact ⟨_, lkSeq_swap_ante_head hValid (.forallRing_left y hrq ht hb e₁)⟩
          | @existsRing_left y y' h₂₀ body Γ₂₀ _ hrq hb hy'_b hy'_Γ₂₀ hy'_Δ₂ d₂₀ =>
            by_cases hprin : Formula.existsRing y body = ψ
            · -- PRINCIPAL `∃y body = ψ`:
              subst hprin
              cases rp with
              | @existsRing_right _ h₁₀ t _ _ _ _ ht _ d₁₀ =>
                have d₂₀_t := d₂₀.psubst hValid
                  (σ_i := IndTerm.fvar) (σ_r := Function.update RingTerm.fvar y' t)
                  (fun _ ↦ trivial)
                  (fun z ↦ by
                    by_cases hz : z = y' <;> simp only [Function.update_apply, hz, ↓reduceIte]
                    exacts [ht, trivial])
                have hΓ₂_eq : (Γ₂₀.map fun χ ↦ χ.substRing y' t) = Γ₂₀ :=
                  map_substRing_of_notMem hy'_Γ₂₀ _
                have hΔ₂_eq : (Δ₂.map fun χ ↦ χ.substRing y' t) = Δ₂ :=
                  map_substRing_of_notMem hy'_Δ₂ _
                have hop_t : (body.openRing 0 (.fvar y')).substRing y' t = body.openRing 0 t :=
                  Formula.substRing_openRing_fvar 0 hy'_b ht
                change LKSeqAt R ExtraAx allowRingQ c h₂₀
                  (((body.openRing 0 (.fvar y')).substRing y' t) ::
                    (Γ₂₀.map fun χ ↦ χ.substRing y' t))
                  (Δ₂.map fun χ ↦ χ.substRing y' t) at d₂₀_t
                rw [hΓ₂_eq, hΔ₂_eq, hop_t] at d₂₀_t
                have hθ_ne : body.openRing 0 t ≠ .existsRing y body := fun heq ↦ by
                  have := congrArg Formula.logicalSize heq; simp [
                    Formula.logicalSize_existsRing] at this
                obtain ⟨ha, ea⟩ := ih (h₁₀ + (h₂₀ + 1)) (by omega) le_rfl d₁₀
                  (LKSeqAt.existsRing_left y y' hrq hb hy'_b hy'_Γ₂₀ hy'_Δ₂ d₂₀)
                obtain ⟨hb', eb⟩ := ih ((h₁₀ + 1) + h₂₀) (by omega) le_rfl d₁_full d₂₀_t
                rw [removeFormula_cons_self, removeFormula_cons_of_ne hθ_ne] at ea eb
                rw [removeFormula_cons_self] at h_succ_lc'
                rw [removeFormula_cons_self, removeFormula_cons_self]
                have h_goal_ante :
                    ∀ χ ∈ Γ₁ ++ removeFormula (Formula.existsRing y body) Γ₂₀, χ.IsLC :=
                  isLC_append hlc₁_full.1 (isLC_removeFormula
                    (fun χ hχ ↦ hlc₂.1 χ (List.mem_cons_of_mem _ hχ)))
                have eb_hd : LKSeqAt R ExtraAx allowRingQ c (hb' + 1)
                    ((body.openRing 0 t) :: (Γ₁ ++ removeFormula (Formula.existsRing y body) Γ₂₀))
                    (removeFormula (Formula.existsRing y body) Δ₁₀ ++ Δ₂) :=
                  .struct (fun χ hχ ↦ by
                      rcases List.mem_append.mp hχ with hL | hR
                      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
                      · rcases List.mem_cons.mp hR with rfl | hR'
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
                    (fun χ hχ ↦ hχ)
                    (List.forall_mem_cons.mpr ⟨hb.openRing_isLCAt ht, h_goal_ante⟩) h_succ_lc' eb
                exact ⟨_, .cut (lt_of_lt_of_le
                  (Formula.freeCutRank_lt_of_existsRing hnotInd t) hrk) ea eb_hd⟩
            · -- Non-principal `∃y body ≠ ψ`:
              rw [removeFormula_cons_of_ne hprin]
              let avoid := body.freeRingVars ∪
                unionFreeRingVars (Γ₁ ++ (ψ :: Δ₁₀) ++ Γ₂₀ ++ Δ₂)
              let y'' := freshVarOfFinset avoid
              have hy''_not := freshVarOfFinset_notMem avoid
              have hy''_b : y'' ∉ body.freeRingVars :=
                fun hm ↦ hy''_not (Finset.mem_union_left _ hm)
              have hy''_all : ∀ χ ∈ Γ₁ ++ (ψ :: Δ₁₀) ++ Γ₂₀ ++ Δ₂, y'' ∉ χ.freeRingVars :=
                fun χ hχ hm ↦ hy''_not (Finset.mem_union_right _ (mem_unionFreeRingVars hχ hm))
              have d₂₀_sub := d₂₀.psubst hValid
                (σ_i := IndTerm.fvar) (σ_r := Function.update RingTerm.fvar y' (.fvar y''))
                (fun _ ↦ trivial)
                (fun z ↦ by
                  by_cases hz : z = y' <;> simp only [Function.update_apply, hz, ↓reduceIte]
                  exacts [trivial, trivial])
              have hΓ₂_eq : (Γ₂₀.map fun χ ↦ χ.substRing y' (.fvar y'')) = Γ₂₀ :=
                map_substRing_of_notMem hy'_Γ₂₀ _
              have hΔ₂_eq : (Δ₂.map fun χ ↦ χ.substRing y' (.fvar y'')) = Δ₂ :=
                map_substRing_of_notMem hy'_Δ₂ _
              have hop_eq : (body.openRing 0 (.fvar y')).substRing y' (.fvar y'') =
                  body.openRing 0 (.fvar y'') :=
                Formula.substRing_openRing_fvar 0 hy'_b trivial
              change LKSeqAt R ExtraAx allowRingQ c h₂₀
                (((body.openRing 0 (.fvar y')).substRing y' (.fvar y'')) ::
                  (Γ₂₀.map fun χ ↦ χ.substRing y' (.fvar y'')))
                (Δ₂.map fun χ ↦ χ.substRing y' (.fvar y'')) at d₂₀_sub
              rw [hΓ₂_eq, hΔ₂_eq, hop_eq] at d₂₀_sub
              obtain ⟨h', e⟩ := ih (h₁ + h₂₀) (by omega) le_rfl d₁_full d₂₀_sub
              have e₁ := lkSeq_weaken_ante_mid hValid
                (hb.openRing_isLCAt (r := .fvar y'') trivial) e
              have e₂ := LKSeqAt.existsRing_left y y'' hrq hb hy''_b
                (fun χ hχ ↦ by
                  rcases List.mem_append.mp hχ with hL | hR
                  · exact hy''_all χ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_left _ hL)))
                  · exact hy''_all χ (List.mem_append_left _ (List.mem_append_right _
                      (mem_removeFormula_iff.mp hR).1)))
                (fun χ hχ ↦ by
                  rcases List.mem_append.mp hχ with hL | hR
                  · exact hy''_all χ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_right _ (mem_removeFormula_iff.mp hL).1)))
                  · exact hy''_all χ (List.mem_append_right _ hR)) e₁
              exact ⟨_, lkSeq_swap_ante_head hValid e₂⟩
        -- Phase A: inspect `d₁`:
        cases d₁ with
        | id hφ =>
          rcases List.mem_singleton.mp hψΔ₁ with rfl
          refine ⟨h₂ + 1, .struct (fun χ hχ ↦ ?_) (fun χ hχ ↦ List.mem_append_right _ hχ)
            h_ante_lc h_succ_lc d₂⟩
          by_cases hχψ : χ = ψ
          · subst hχψ; exact List.mem_append_left _ List.mem_cons_self
          · exact List.mem_append_right _ (mem_removeFormula_iff.mpr ⟨hχ, hχψ⟩)
        | basic hb =>
          rcases List.mem_singleton.mp hψΔ₁ with rfl
          exact False.elim (hnotInd hb.isIndPC)
        | domain _ _ =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hψΔ₁
          rcases hψΔ₁ with rfl | rfl <;> exact False.elim (hnotInd (.eqRing _ _))
        | eqInd_refl _ | eqInd_symm _ _ | eqInd_trans _ _ _ | congr_indApp _ _ _ _ =>
          rcases List.mem_singleton.mp hψΔ₁ with rfl
          exact False.elim (hnotInd (.eqInd _ _))
        | eqRing_refl _ | eqRing_symm _ _ | eqRing_trans _ _ _ | congr_ringApp _ _ _ _
        | congr_oracle _ _ | congr_add _ _ _ _ | congr_neg _ _ | congr_mul _ _ _ _
        | congr_bigSum_bound _ _ _ _ =>
          rcases List.mem_singleton.mp hψΔ₁ with rfl
          exact False.elim (hnotInd (.eqRing _ _))
        | extra hex =>
          exact False.elim (hnotInd ((hValid.isIndPC hex).2 ψ hψΔ₁))
        | @struct h₁₀ Γ₁₀ Δ₁₀ _ _ hΓ_s hΔ_s _ _ d₁₀ =>
          obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀ d₂
          refine ⟨h' + 1, .struct (fun χ hχ ↦ ?_) (fun χ hχ ↦ ?_) h_ante_lc h_succ_lc e⟩
          · rcases List.mem_append.mp hχ with hL | hR
            · exact List.mem_append_left _ (hΓ_s χ hL)
            · exact List.mem_append_right _ hR
          · rcases List.mem_append.mp hχ with hL | hR
            · obtain ⟨hm, hne⟩ := mem_removeFormula_iff.mp hL
              exact List.mem_append_left _ (mem_removeFormula_iff.mpr ⟨hΔ_s χ hm, hne⟩)
            · exact List.mem_append_right _ hR
        | @not_left h₁₀ A Γ₁₀ _ d₁₀ =>
          obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀ d₂
          have hA : A.IsLC := (d₁₀.isLC hValid).2 A List.mem_cons_self
          have e₁ := lkSeq_weaken_succ_head hValid hA e
          exact ⟨h' + 2, .not_left e₁⟩
        | @or_left h₁₁ h₁₂ A B Γ₁₀ _ d₁₁ d₁₂ =>
          obtain ⟨ha, ea⟩ := ih (h₁₁ + h₂) (by omega) le_rfl d₁₁ d₂
          obtain ⟨hb, eb⟩ := ih (h₁₂ + h₂) (by omega) le_rfl d₁₂ d₂
          exact ⟨_, .or_left ea eb⟩
        | @and_left h₁₀ A B Γ₁₀ _ d₁₀ =>
          obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀ d₂
          exact ⟨h' + 1, .and_left e⟩
        | @forallInd_left v h₁₀ s body Γ₁₀ _ hs hb d₁₀ =>
          obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀ d₂
          exact ⟨h' + 1, .forallInd_left v hs hb e⟩
        | @existsInd_left v i' h₁₀ body Γ₁₀ _ hb hi'_b hi'_Γ₁₀ hi'_Δ₁ d₁₀ =>
          let avoid := body.freeIndVars ∪ unionFreeIndVars (Γ₁₀ ++ Δ₁ ++ Γ₂ ++ Δ₂)
          let i'' := freshVarOfFinset avoid
          have hi''_not := freshVarOfFinset_notMem avoid
          have hi''_b : i'' ∉ body.freeIndVars :=
            fun hm ↦ hi''_not (Finset.mem_union_left _ hm)
          have hi''_all : ∀ χ ∈ Γ₁₀ ++ Δ₁ ++ Γ₂ ++ Δ₂, i'' ∉ χ.freeIndVars :=
            fun χ hχ hm ↦ hi''_not (Finset.mem_union_right _ (mem_unionFreeIndVars hχ hm))
          have d₁₀_sub := d₁₀.psubst hValid
            (σ_i := Function.update IndTerm.fvar i' (.fvar i'')) (σ_r := RingTerm.fvar)
            (fun w ↦ by
  by_cases hw : w = i' <;> simp only [Function.update_apply, hw, ↓reduceIte]
  exacts [trivial, trivial])
            (fun _ ↦ trivial)
          have hΓ₁_eq : (Γ₁₀.map fun χ ↦ χ.substInd i' (.fvar i'')) = Γ₁₀ :=
            map_substInd_of_notMem hi'_Γ₁₀ _
          have hΔ₁_eq : (Δ₁.map fun χ ↦ χ.substInd i' (.fvar i'')) = Δ₁ :=
            map_substInd_of_notMem hi'_Δ₁ _
          have hop_eq : (body.openInd 0 (.fvar i')).substInd i' (.fvar i'') =
              body.openInd 0 (.fvar i'') :=
            Formula.substInd_openInd_fvar 0 hi'_b trivial
          change LKSeqAt R ExtraAx allowRingQ c h₁₀
            (((body.openInd 0 (.fvar i')).substInd i' (.fvar i'')) ::
              (Γ₁₀.map fun χ ↦ χ.substInd i' (.fvar i'')))
            (Δ₁.map fun χ ↦ χ.substInd i' (.fvar i'')) at d₁₀_sub
          rw [hΓ₁_eq, hΔ₁_eq, hop_eq] at d₁₀_sub
          obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀_sub d₂
          exact ⟨h' + 1, .existsInd_left v i'' hb hi''_b
            (fun χ hχ ↦ by
              rcases List.mem_append.mp hχ with hL | hR
              · exact hi''_all χ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ hL)))
              · exact hi''_all χ (List.mem_append_left _ (List.mem_append_right _
                  (mem_removeFormula_iff.mp hR).1)))
            (fun χ hχ ↦ by
              rcases List.mem_append.mp hχ with hL | hR
              · exact hi''_all χ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_removeFormula_iff.mp hL).1)))
              · exact hi''_all χ (List.mem_append_right _ hR)) e⟩
        | @forallRing_left y h₁₀ t body Γ₁₀ _ hrq ht hb d₁₀ =>
          obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀ d₂
          exact ⟨h' + 1, .forallRing_left y hrq ht hb e⟩
        | @existsRing_left y y' h₁₀ body Γ₁₀ _ hrq hb hy'_b hy'_Γ₁₀ hy'_Δ₁ d₁₀ =>
          let avoid := body.freeRingVars ∪ unionFreeRingVars (Γ₁₀ ++ Δ₁ ++ Γ₂ ++ Δ₂)
          let y'' := freshVarOfFinset avoid
          have hy''_not := freshVarOfFinset_notMem avoid
          have hy''_b : y'' ∉ body.freeRingVars :=
            fun hm ↦ hy''_not (Finset.mem_union_left _ hm)
          have hy''_all : ∀ χ ∈ Γ₁₀ ++ Δ₁ ++ Γ₂ ++ Δ₂, y'' ∉ χ.freeRingVars :=
            fun χ hχ hm ↦ hy''_not (Finset.mem_union_right _ (mem_unionFreeRingVars hχ hm))
          have d₁₀_sub := d₁₀.psubst hValid
            (σ_i := IndTerm.fvar) (σ_r := Function.update RingTerm.fvar y' (.fvar y''))
            (fun _ ↦ trivial)
            (fun z ↦ by
  by_cases hz : z = y' <;> simp only [Function.update_apply, hz, ↓reduceIte]
  exacts [trivial, trivial])
          have hΓ₁_eq : (Γ₁₀.map fun χ ↦ χ.substRing y' (.fvar y'')) = Γ₁₀ :=
            map_substRing_of_notMem hy'_Γ₁₀ _
          have hΔ₁_eq : (Δ₁.map fun χ ↦ χ.substRing y' (.fvar y'')) = Δ₁ :=
            map_substRing_of_notMem hy'_Δ₁ _
          have hop_eq : (body.openRing 0 (.fvar y')).substRing y' (.fvar y'') =
              body.openRing 0 (.fvar y'') :=
            Formula.substRing_openRing_fvar 0 hy'_b trivial
          change LKSeqAt R ExtraAx allowRingQ c h₁₀
            (((body.openRing 0 (.fvar y')).substRing y' (.fvar y'')) ::
              (Γ₁₀.map fun χ ↦ χ.substRing y' (.fvar y'')))
            (Δ₁.map fun χ ↦ χ.substRing y' (.fvar y'')) at d₁₀_sub
          rw [hΓ₁_eq, hΔ₁_eq, hop_eq] at d₁₀_sub
          obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀_sub d₂
          exact ⟨h' + 1, .existsRing_left y y'' hrq hb hy''_b
            (fun χ hχ ↦ by
              rcases List.mem_append.mp hχ with hL | hR
              · exact hy''_all χ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ hL)))
              · exact hy''_all χ (List.mem_append_left _ (List.mem_append_right _
                  (mem_removeFormula_iff.mp hR).1)))
            (fun χ hχ ↦ by
              rcases List.mem_append.mp hχ with hL | hR
              · exact hy''_all χ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_removeFormula_iff.mp hL).1)))
              · exact hy''_all χ (List.mem_append_right _ hR)) e⟩
        | @ind i' h₁₀ s body Γ₁₀ Δ₁₀ hs hb hInd hi'_b hi'_Γ₁₀ hi'_Δ₁₀ d₁₀ =>
          have hs_ne : body.openInd 0 s ≠ ψ := fun heq ↦ hnotInd (heq ▸ hInd.openInd 0 s)
          have hsucc_ne : ∀ u, body.openInd 0 u ≠ ψ := fun u heq ↦ hnotInd (heq ▸ hInd.openInd 0 u)
          let avoid := body.freeIndVars ∪ unionFreeIndVars (Γ₁₀ ++ Δ₁₀ ++ Γ₂ ++ Δ₂)
          let i'' := freshVarOfFinset avoid
          have hi''_not := freshVarOfFinset_notMem avoid
          have hi''_b : i'' ∉ body.freeIndVars :=
            fun hm ↦ hi''_not (Finset.mem_union_left _ hm)
          have hi''_all : ∀ χ ∈ Γ₁₀ ++ Δ₁₀ ++ Γ₂ ++ Δ₂, i'' ∉ χ.freeIndVars :=
            fun χ hχ hm ↦ hi''_not (Finset.mem_union_right _ (mem_unionFreeIndVars hχ hm))
          have d₁₀_sub := d₁₀.psubst hValid
            (σ_i := Function.update IndTerm.fvar i' (.fvar i'')) (σ_r := RingTerm.fvar)
            (fun w ↦ by
  by_cases hw : w = i' <;> simp only [Function.update_apply, hw, ↓reduceIte]
  exacts [trivial, trivial])
            (fun _ ↦ trivial)
          have hΓ₁_eq : (Γ₁₀.map fun χ ↦ χ.substInd i' (.fvar i'')) = Γ₁₀ :=
            map_substInd_of_notMem hi'_Γ₁₀ _
          have hΔ₁_eq : (Δ₁₀.map fun χ ↦ χ.substInd i' (.fvar i'')) = Δ₁₀ :=
            map_substInd_of_notMem hi'_Δ₁₀ _
          have hop1 : (body.openInd 0 (.fvar i')).substInd i' (.fvar i'') =
              body.openInd 0 (.fvar i'') :=
            Formula.substInd_openInd_fvar 0 hi'_b trivial
          have hop2 := substInd_openInd_succ_fvar (i'' := i'') hi'_b
          change LKSeqAt R ExtraAx allowRingQ c h₁₀
            (((body.openInd 0 (.fvar i')).substInd i' (.fvar i'')) ::
              (Γ₁₀.map fun χ ↦ χ.substInd i' (.fvar i'')))
            (((body.openInd 0 (.succ (.fvar i'))).substInd i' (.fvar i'')) ::
              (Δ₁₀.map fun χ ↦ χ.substInd i' (.fvar i''))) at d₁₀_sub
          rw [hΓ₁_eq, hΔ₁_eq, hop1, hop2] at d₁₀_sub
          obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀_sub d₂
          rw [removeFormula_cons_of_ne (hsucc_ne _)] at e
          rw [removeFormula_cons_of_ne hs_ne]
          exact ⟨h' + 1, .ind i'' hs hb hInd hi''_b
            (fun χ hχ ↦ by
              rcases List.mem_append.mp hχ with hL | hR
              · exact hi''_all χ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ hL)))
              · exact hi''_all χ (List.mem_append_left _ (List.mem_append_right _
                  (mem_removeFormula_iff.mp hR).1)))
            (fun χ hχ ↦ by
              rcases List.mem_append.mp hχ with hL | hR
              · exact hi''_all χ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_removeFormula_iff.mp hL).1)))
              · exact hi''_all χ (List.mem_append_right _ hR)) e⟩
        | @cut h₁₁ h₁₂ ξ _ _ hcut₁ d₁₁ d₁₂ =>
          obtain ⟨ha, ea⟩ := ih (h₁₁ + h₂) (by omega) le_rfl d₁₁ d₂
          obtain ⟨hb, eb⟩ := ih (h₁₂ + h₂) (by omega) le_rfl d₁₂ d₂
          by_cases hξ : ξ = ψ
          · subst hξ; rw [removeFormula_cons_self] at ea; exact ⟨ha, ea⟩
          · rw [removeFormula_cons_of_ne hξ] at ea; exact ⟨_, .cut hcut₁ ea eb⟩
        | @not_right h₁₀ A _ Δ₁₀ d₁₀ =>
          by_cases hprin : A.not = ψ
          · subst hprin; exact phaseB (.not_right d₁₀)
          · rw [removeFormula_cons_of_ne hprin]
            obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀ d₂
            exact ⟨h' + 1, .not_right e⟩
        | @or_right h₁₀ A B _ Δ₁₀ d₁₀ =>
          by_cases hprin : A.or B = ψ
          · subst hprin; exact phaseB (.or_right d₁₀)
          · rw [removeFormula_cons_of_ne hprin]
            obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀ d₂
            have hAB := hlc₁.2 _ List.mem_cons_self
            exact ⟨h' + 2, .or_right (.struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ by
                rcases List.mem_append.mp hχ with hL | hR
                · obtain ⟨hm, hne⟩ := mem_removeFormula_iff.mp hL
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · exact List.mem_cons_self
                  · rcases List.mem_cons.mp hm' with rfl | hm''
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_append_left _ (mem_removeFormula_iff.mpr ⟨hm'', hne⟩)))
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_right _ hR)))
              h_ante_lc (List.forall_mem_cons.mpr ⟨hAB.1, List.forall_mem_cons.mpr ⟨hAB.2,
                isLC_append (isLC_removeFormula
                  (fun χ hχ ↦ hlc₁.2 χ (List.mem_cons_of_mem _ hχ))) hlc₂.2⟩⟩) e)⟩
        | @and_right h₁₁ h₁₂ A B _ Δ₁₀ d₁₁ d₁₂ =>
          by_cases hprin : A.and B = ψ
          · subst hprin; exact phaseB (.and_right d₁₁ d₁₂)
          · rw [removeFormula_cons_of_ne hprin]
            obtain ⟨_, ea⟩ := ih (h₁₁ + h₂) (by omega) le_rfl d₁₁ d₂
            obtain ⟨_, eb⟩ := ih (h₁₂ + h₂) (by omega) le_rfl d₁₂ d₂
            have hAB := hlc₁.2 _ List.mem_cons_self
            exact ⟨_, .and_right (lkSeq_weaken_succ_head hValid hAB.1 ea)
              (lkSeq_weaken_succ_head hValid hAB.2 eb)⟩
        | @forallInd_right v i' h₁₀ body _ Δ₁₀ hb hi'_b hi'_Γ₁ hi'_Δ₁₀ d₁₀ =>
          by_cases hprin : Formula.forallInd v body = ψ
          · subst hprin; exact phaseB (.forallInd_right v i' hb hi'_b hi'_Γ₁ hi'_Δ₁₀ d₁₀)
          · rw [removeFormula_cons_of_ne hprin]
            let avoid := body.freeIndVars ∪ unionFreeIndVars (Γ₁ ++ Δ₁₀ ++ Γ₂ ++ Δ₂)
            let i'' := freshVarOfFinset avoid
            have hi''_not := freshVarOfFinset_notMem avoid
            have hi''_b : i'' ∉ body.freeIndVars :=
              fun hm ↦ hi''_not (Finset.mem_union_left _ hm)
            have hi''_all : ∀ χ ∈ Γ₁ ++ Δ₁₀ ++ Γ₂ ++ Δ₂, i'' ∉ χ.freeIndVars :=
              fun χ hχ hm ↦ hi''_not (Finset.mem_union_right _ (mem_unionFreeIndVars hχ hm))
            have d₁₀_sub := d₁₀.psubst hValid
              (σ_i := Function.update IndTerm.fvar i' (.fvar i'')) (σ_r := RingTerm.fvar)
              (fun w ↦ by
                by_cases hw : w = i' <;> simp only [Function.update_apply, hw, ↓reduceIte]
                exacts [trivial, trivial])
              (fun _ ↦ trivial)
            have hΓ₁_eq : (Γ₁.map fun χ ↦ χ.substInd i' (.fvar i'')) = Γ₁ :=
              map_substInd_of_notMem hi'_Γ₁ _
            have hΔ₁_eq : (Δ₁₀.map fun χ ↦ χ.substInd i' (.fvar i'')) = Δ₁₀ :=
              map_substInd_of_notMem hi'_Δ₁₀ _
            have hop_eq : (body.openInd 0 (.fvar i')).substInd i' (.fvar i'') =
                body.openInd 0 (.fvar i'') :=
              Formula.substInd_openInd_fvar 0 hi'_b trivial
            change LKSeqAt R ExtraAx allowRingQ c h₁₀
              (Γ₁.map fun χ ↦ χ.substInd i' (.fvar i''))
              (((body.openInd 0 (.fvar i')).substInd i' (.fvar i'')) ::
                (Δ₁₀.map fun χ ↦ χ.substInd i' (.fvar i''))) at d₁₀_sub
            rw [hΓ₁_eq, hΔ₁_eq, hop_eq] at d₁₀_sub
            obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀_sub d₂
            have e₁ := lkSeq_weaken_succ_head hValid (hb.openInd_isLCAt (u := .fvar i'') trivial) e
            exact ⟨h' + 2, .forallInd_right v i'' hb hi''_b
              (fun χ hχ ↦ by
                rcases List.mem_append.mp hχ with hL | hR
                · exact hi''_all χ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hL)))
                · exact hi''_all χ (List.mem_append_left _ (List.mem_append_right _
                    (mem_removeFormula_iff.mp hR).1)))
              (fun χ hχ ↦ by
                rcases List.mem_append.mp hχ with hL | hR
                · exact hi''_all χ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ (mem_removeFormula_iff.mp hL).1)))
                · exact hi''_all χ (List.mem_append_right _ hR)) e₁⟩
        | @existsInd_right v h₁₀ s body _ Δ₁₀ hs hb d₁₀ =>
          by_cases hprin : Formula.existsInd v body = ψ
          · subst hprin; exact phaseB (.existsInd_right v hs hb d₁₀)
          · rw [removeFormula_cons_of_ne hprin]
            obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀ d₂
            exact ⟨h' + 2, .existsInd_right v hs hb
              (lkSeq_weaken_succ_head hValid (hb.openInd_isLCAt hs) e)⟩
        | @forallRing_right y y' h₁₀ body _ Δ₁₀ hrq hb hy'_b hy'_Γ₁ hy'_Δ₁₀ d₁₀ =>
          by_cases hprin : Formula.forallRing y body = ψ
          · subst hprin; exact phaseB (.forallRing_right y y' hrq hb hy'_b hy'_Γ₁ hy'_Δ₁₀ d₁₀)
          · rw [removeFormula_cons_of_ne hprin]
            let avoid := body.freeRingVars ∪ unionFreeRingVars (Γ₁ ++ Δ₁₀ ++ Γ₂ ++ Δ₂)
            let y'' := freshVarOfFinset avoid
            have hy''_not := freshVarOfFinset_notMem avoid
            have hy''_b : y'' ∉ body.freeRingVars :=
              fun hm ↦ hy''_not (Finset.mem_union_left _ hm)
            have hy''_all : ∀ χ ∈ Γ₁ ++ Δ₁₀ ++ Γ₂ ++ Δ₂, y'' ∉ χ.freeRingVars :=
              fun χ hχ hm ↦ hy''_not (Finset.mem_union_right _ (mem_unionFreeRingVars hχ hm))
            have d₁₀_sub := d₁₀.psubst hValid
              (σ_i := IndTerm.fvar) (σ_r := Function.update RingTerm.fvar y' (.fvar y''))
              (fun _ ↦ trivial)
              (fun z ↦ by
                by_cases hz : z = y' <;> simp only [Function.update_apply, hz, ↓reduceIte]
                exacts [trivial, trivial])
            have hΓ₁_eq : (Γ₁.map fun χ ↦ χ.substRing y' (.fvar y'')) = Γ₁ :=
              map_substRing_of_notMem hy'_Γ₁ _
            have hΔ₁_eq : (Δ₁₀.map fun χ ↦ χ.substRing y' (.fvar y'')) = Δ₁₀ :=
              map_substRing_of_notMem hy'_Δ₁₀ _
            have hop_eq : (body.openRing 0 (.fvar y')).substRing y' (.fvar y'') =
                body.openRing 0 (.fvar y'') :=
              Formula.substRing_openRing_fvar 0 hy'_b trivial
            change LKSeqAt R ExtraAx allowRingQ c h₁₀
              (Γ₁.map fun χ ↦ χ.substRing y' (.fvar y''))
              (((body.openRing 0 (.fvar y')).substRing y' (.fvar y'')) ::
                (Δ₁₀.map fun χ ↦ χ.substRing y' (.fvar y''))) at d₁₀_sub
            rw [hΓ₁_eq, hΔ₁_eq, hop_eq] at d₁₀_sub
            obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀_sub d₂
            have e₁ := lkSeq_weaken_succ_head hValid (hb.openRing_isLCAt (r := .fvar y'') trivial) e
            exact ⟨h' + 2, .forallRing_right y y'' hrq hb hy''_b
              (fun χ hχ ↦ by
                rcases List.mem_append.mp hχ with hL | hR
                · exact hy''_all χ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hL)))
                · exact hy''_all χ (List.mem_append_left _ (List.mem_append_right _
                    (mem_removeFormula_iff.mp hR).1)))
              (fun χ hχ ↦ by
                rcases List.mem_append.mp hχ with hL | hR
                · exact hy''_all χ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ (mem_removeFormula_iff.mp hL).1)))
                · exact hy''_all χ (List.mem_append_right _ hR)) e₁⟩
        | @existsRing_right y h₁₀ t body _ Δ₁₀ hrq ht hb d₁₀ =>
          by_cases hprin : Formula.existsRing y body = ψ
          · subst hprin; exact phaseB (.existsRing_right y hrq ht hb d₁₀)
          · rw [removeFormula_cons_of_ne hprin]
            obtain ⟨h', e⟩ := ih (h₁₀ + h₂) (by omega) le_rfl d₁₀ d₂
            exact ⟨h' + 2, .existsRing_right y hrq ht hb
              (lkSeq_weaken_succ_head hValid (hb.openRing_isLCAt ht) e)⟩
      · -- `ψ ∉ Γ₂`: weaken `d₂` directly!
        exact ⟨h₂ + 1, .struct
          (fun χ hχ ↦ List.mem_append_right _
            (mem_removeFormula_iff.mpr ⟨hχ, fun heq ↦ hψΓ₂ (heq ▸ hχ)⟩))
          (fun χ hχ ↦ List.mem_append_right _ hχ) h_ante_lc h_succ_lc d₂⟩
    · -- `ψ ∉ Δ₁`: weaken `d₁` directly!
      exact ⟨h₁ + 1, .struct (fun χ hχ ↦ List.mem_append_left _ hχ)
        (fun χ hχ ↦ List.mem_append_left _
          (mem_removeFormula_iff.mpr ⟨hχ, fun heq ↦ hψΔ₁ (heq ▸ hχ)⟩))
        h_ante_lc h_succ_lc d₁⟩

end Papers.arxiv_2105_07531
