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

public import Papers.arxiv_2105_07531.FreeCutElimination

/-!
# Free-Cut Elimination and $\Phi_=^{\mathcal{R}}$ Subformula Calculus (§6.1 of `arXiv:2105.07531`)

This module completes two-sorted free-cut elimination from `lkSeq_mix`, extracts the anchored
$\Phi_=^{\mathcal{R}}$ sequent calculus `LKIndPC`, and establishes the ring-quantifier-free
deductive fragment `TPCNoRingQProvable` of *First-Order Reasoning and Efficient Semi-Algebraic
Proofs* (`arXiv:2105.07531`) by Fedor Part, Neil Thapen, and Iddo Tzameret. All results are proved
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.LKIndPC`: free-cut-free sequent derivations restricted to formulas in
  $\Phi_=^{\mathcal{R}}$.
* `Papers.arxiv_2105_07531.TPCAxiomNoRingQ`, `Papers.arxiv_2105_07531.FOLProvableNoRingQ`,
  `Papers.arxiv_2105_07531.TPCNoRingQProvable`: ring-quantifier-free deductive fragment of
  $\mathsf{TPC}_{\mathcal{R}}$.

## Main results

* `Papers.arxiv_2105_07531.LKSeqAt.eliminate_free_cuts`: two-sorted free-cut elimination.
* `Papers.arxiv_2105_07531.LKSeqAt.toLKIndPC`: $\Phi_=^{\mathcal{R}}$ subformula extraction.
* `Papers.arxiv_2105_07531.tpcNoRingQProvable_to_lkrNoRingQ`: Hilbert-to-sequent translation for
  the ring-quantifier-free fragment of $\mathsf{TPC}_{\mathcal{R}}$.
-/

public section

namespace Papers.arxiv_2105_07531

/-! ### 1. Cut-Rank Reduction & Free-Cut Elimination (`BA-SoS-full-version.tex:2215-2217`) -/

private theorem lkSeq_reduce_cutRank {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx) {c : ℕ} (hc : 1 ≤ c) {h : ℕ} {Γ Δ : List (Formula R)}
    (d : LKSeqAt R ExtraAx allowRingQ (c + 1) h Γ Δ) :
    ∃ h', LKSeqAt R ExtraAx allowRingQ c h' Γ Δ := by
  induction d with
  | id hφ => exact ⟨0, .id hφ⟩
  | basic hb => exact ⟨0, .basic hb⟩
  | domain h₁ h₂ => exact ⟨0, .domain h₁ h₂⟩
  | eqInd_refl hs => exact ⟨0, .eqInd_refl hs⟩
  | eqRing_refl ht => exact ⟨0, .eqRing_refl ht⟩
  | eqInd_symm h₁ h₂ => exact ⟨0, .eqInd_symm h₁ h₂⟩
  | eqRing_symm h₁ h₂ => exact ⟨0, .eqRing_symm h₁ h₂⟩
  | eqInd_trans h₁ h₂ h₃ => exact ⟨0, .eqInd_trans h₁ h₂ h₃⟩
  | eqRing_trans h₁ h₂ h₃ => exact ⟨0, .eqRing_trans h₁ h₂ h₃⟩
  | congr_indApp k f h₁ h₂ => exact ⟨0, .congr_indApp k f h₁ h₂⟩
  | congr_ringApp k f h₁ h₂ => exact ⟨0, .congr_ringApp k f h₁ h₂⟩
  | congr_oracle h₁ h₂ => exact ⟨0, .congr_oracle h₁ h₂⟩
  | congr_add h₁ h₁' h₂ h₂' => exact ⟨0, .congr_add h₁ h₁' h₂ h₂'⟩
  | congr_neg h₁ h₂ => exact ⟨0, .congr_neg h₁ h₂⟩
  | congr_mul h₁ h₁' h₂ h₂' => exact ⟨0, .congr_mul h₁ h₁' h₂ h₂'⟩
  | congr_bigSum_bound v h₁ h₂ hb => exact ⟨0, .congr_bigSum_bound v h₁ h₂ hb⟩
  | extra hex => exact ⟨0, .extra hex⟩
  | struct hΓ hΔ hΓ_lc hΔ_lc _ ih =>
    obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .struct hΓ hΔ hΓ_lc hΔ_lc e⟩
  | not_left _ ih => obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .not_left e⟩
  | not_right _ ih => obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .not_right e⟩
  | or_left _ _ ih₁ ih₂ =>
    obtain ⟨h₁', e₁⟩ := ih₁; obtain ⟨h₂', e₂⟩ := ih₂; exact ⟨_, .or_left e₁ e₂⟩
  | or_right _ ih => obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .or_right e⟩
  | and_left _ ih => obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .and_left e⟩
  | and_right _ _ ih₁ ih₂ =>
    obtain ⟨h₁', e₁⟩ := ih₁; obtain ⟨h₂', e₂⟩ := ih₂; exact ⟨_, .and_right e₁ e₂⟩
  | forallInd_left v hs hb _ ih =>
    obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .forallInd_left v hs hb e⟩
  | forallInd_right v i' hb hi₁ hi₂ hi₃ _ ih =>
    obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .forallInd_right v i' hb hi₁ hi₂ hi₃ e⟩
  | existsInd_left v i' hb hi₁ hi₂ hi₃ _ ih =>
    obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .existsInd_left v i' hb hi₁ hi₂ hi₃ e⟩
  | existsInd_right v hs hb _ ih =>
    obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .existsInd_right v hs hb e⟩
  | forallRing_left y hrq ht hb _ ih =>
    obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .forallRing_left y hrq ht hb e⟩
  | forallRing_right y y' hrq hb hy₁ hy₂ hy₃ _ ih =>
    obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .forallRing_right y y' hrq hb hy₁ hy₂ hy₃ e⟩
  | existsRing_left y y' hrq hb hy₁ hy₂ hy₃ _ ih =>
    obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .existsRing_left y y' hrq hb hy₁ hy₂ hy₃ e⟩
  | existsRing_right y hrq ht hb _ ih =>
    obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .existsRing_right y hrq ht hb e⟩
  | ind i' hs hb hInd hi₁ hi₂ hi₃ _ ih =>
    obtain ⟨h', e⟩ := ih; exact ⟨h' + 1, .ind i' hs hb hInd hi₁ hi₂ hi₃ e⟩
  | @cut _ _ ψ Γ₀ Δ₀ hcut _ _ ih₁ ih₂ =>
    obtain ⟨h₁', e₁⟩ := ih₁
    obtain ⟨h₂', e₂⟩ := ih₂
    rcases Nat.lt_succ_iff_lt_or_eq.mp hcut with hlt | heq
    · exact ⟨_, .cut hlt e₁ e₂⟩
    · have hpos : 0 < ψ.freeCutRank := by omega
      have hrk : ψ.freeCutRank ≤ c := by omega
      obtain ⟨h', emix⟩ := lkSeq_mix hValid hpos hrk (h₁' + h₂') le_rfl e₁ e₂
      rw [removeFormula_cons_self, removeFormula_cons_self] at emix
      have hlc₁ := e₁.isLC hValid
      have hΔ₀_lc : ∀ χ ∈ Δ₀, χ.IsLC := fun χ hχ ↦ hlc₁.2 χ (List.mem_cons_of_mem _ hχ)
      refine ⟨h' + 1, .struct (fun χ hχ ↦ ?_) (fun χ hχ ↦ ?_) hlc₁.1 hΔ₀_lc emix⟩
      · rcases List.mem_append.mp hχ with hL | hR
        · exact hL
        · exact (mem_removeFormula_iff.mp hR).1
      · rcases List.mem_append.mp hχ with hL | hR
        · exact (mem_removeFormula_iff.mp hL).1
        · exact hR

/-- **Two-Sorted Free-Cut Elimination** (`BA-SoS-full-version.tex:2215-2217`, `3087-3092`):
every `LKSeqAt` derivation can be transformed into a free-cut-free derivation (`c = 1`, where
every remaining cut formula belongs to $\Phi_=^{\mathcal{R}}$). -/
theorem LKSeqAt.eliminate_free_cuts {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx) {c h : ℕ} {Γ Δ : List (Formula R)}
    (d : LKSeqAt R ExtraAx allowRingQ c h Γ Δ) :
    ∃ h', LKSeqAt R ExtraAx allowRingQ 1 h' Γ Δ := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact ⟨h, d.mono_cutRank (Nat.zero_le 1)⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc
    clear hc
    revert h d
    induction k with
    | zero => intro h d; exact ⟨h, d⟩
    | succ k ih =>
      intro h d
      obtain ⟨h₁, d₁⟩ := lkSeq_reduce_cutRank hValid (Nat.le_add_left 1 k) d
      exact ih d₁

/-! ### 2. The $\Phi_=^{\mathcal{R}}$ Subformula Calculus `LKIndPC`
(`BA-SoS-full-version.tex:2217-2222`) -/

/-- Free-cut-free sequent derivations in which **every** formula in every sequent belongs to
$\Phi_=^{\mathcal{R}}$ (`IsIndPC`) (`BA-SoS-full-version.tex:2189-2191`, `2219-2221`). Note that
`existsRing` never appears because no formula of the form `∃ y, body` belongs to
$\Phi_=^{\mathcal{R}}$, while `not` and `existsInd` appear only on pure-index formulas. -/
inductive LKIndPC (R : Type*) [CommRing R]
    (ExtraAx : List (Formula R) → List (Formula R) → Prop) (allowRingQ : Prop) :
    List (Formula R) → List (Formula R) → Prop
  | id {φ : Formula R} (hφ : φ.IsLC) (hInd : φ.IsIndPC) :
      LKIndPC R ExtraAx allowRingQ [φ] [φ]
  | basic {φ : Formula R} (hb : TPCBasicIndPCAxiom R φ) :
      LKIndPC R ExtraAx allowRingQ [] [φ]
  | domain {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      LKIndPC R ExtraAx allowRingQ [.eqRing (.mul t₁ t₂) (.zero R)]
        [.eqRing t₁ (.zero R), .eqRing t₂ (.zero R)]
  | eqInd_refl {s : IndTerm} (hs : s.IsLC) :
      LKIndPC R ExtraAx allowRingQ [] [.eqInd s s]
  | eqRing_refl {t : RingTerm R} (ht : t.IsLC) :
      LKIndPC R ExtraAx allowRingQ [] [.eqRing t t]
  | eqInd_symm {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
      LKIndPC R ExtraAx allowRingQ [.eqInd s₁ s₂] [.eqInd s₂ s₁]
  | eqRing_symm {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      LKIndPC R ExtraAx allowRingQ [.eqRing t₁ t₂] [.eqRing t₂ t₁]
  | eqInd_trans {s₁ s₂ s₃ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) (h₃ : s₃.IsLC) :
      LKIndPC R ExtraAx allowRingQ [.eqInd s₁ s₂, .eqInd s₂ s₃] [.eqInd s₁ s₃]
  | eqRing_trans {t₁ t₂ t₃ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) (h₃ : t₃.IsLC) :
      LKIndPC R ExtraAx allowRingQ [.eqRing t₁ t₂, .eqRing t₂ t₃] [.eqRing t₁ t₃]
  | congr_indApp (k : ℕ) (f : (Fin k → ℕ) → ℕ) {args₁ args₂ : Fin k → IndTerm}
      (h₁ : ∀ j, (args₁ j).IsLC) (h₂ : ∀ j, (args₂ j).IsLC) :
      LKIndPC R ExtraAx allowRingQ
        ((List.finRange k).map fun j ↦ Formula.eqInd (args₁ j) (args₂ j))
        [.eqInd (.app k f args₁) (.app k f args₂)]
  | congr_ringApp (k : ℕ) (f : (Fin k → ℕ) → R) {args₁ args₂ : Fin k → IndTerm}
      (h₁ : ∀ j, (args₁ j).IsLC) (h₂ : ∀ j, (args₂ j).IsLC) :
      LKIndPC R ExtraAx allowRingQ
        ((List.finRange k).map fun j ↦ Formula.eqInd (args₁ j) (args₂ j))
        [.eqRing (.app k f args₁) (.app k f args₂)]
  | congr_oracle {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
      LKIndPC R ExtraAx allowRingQ [.eqInd s₁ s₂] [.eqRing (.oracle s₁) (.oracle s₂)]
  | congr_add {t₁ t₁' t₂ t₂' : RingTerm R}
      (h₁ : t₁.IsLC) (h₁' : t₁'.IsLC) (h₂ : t₂.IsLC) (h₂' : t₂'.IsLC) :
      LKIndPC R ExtraAx allowRingQ [.eqRing t₁ t₁', .eqRing t₂ t₂']
        [.eqRing (.add t₁ t₂) (.add t₁' t₂')]
  | congr_neg {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      LKIndPC R ExtraAx allowRingQ [.eqRing t₁ t₂] [.eqRing (.neg t₁) (.neg t₂)]
  | congr_mul {t₁ t₁' t₂ t₂' : RingTerm R}
      (h₁ : t₁.IsLC) (h₁' : t₁'.IsLC) (h₂ : t₂.IsLC) (h₂' : t₂'.IsLC) :
      LKIndPC R ExtraAx allowRingQ [.eqRing t₁ t₁', .eqRing t₂ t₂']
        [.eqRing (.mul t₁ t₂) (.mul t₁' t₂')]
  | congr_bigSum_bound (v : ℕ) {s₁ s₂ : IndTerm} {body : RingTerm R}
      (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) (hb : body.IsLCAt 1 0) :
      LKIndPC R ExtraAx allowRingQ [.eqInd s₁ s₂]
        [.eqRing (.bigSum v s₁ body) (.bigSum v s₂ body)]
  | extra {Γ Δ} (hex : ExtraAx Γ Δ) :
      LKIndPC R ExtraAx allowRingQ Γ Δ
  | struct {Γ₀ Δ₀ Γ Δ}
      (hΓ : ∀ φ ∈ Γ₀, φ ∈ Γ) (hΔ : ∀ ψ ∈ Δ₀, ψ ∈ Δ)
      (hΓ_lc : ∀ φ ∈ Γ, φ.IsLC) (hΔ_lc : ∀ ψ ∈ Δ, ψ.IsLC)
      (hΓ_ind : ∀ φ ∈ Γ, φ.IsIndPC) (hΔ_ind : ∀ ψ ∈ Δ, ψ.IsIndPC)
      (d : LKIndPC R ExtraAx allowRingQ Γ₀ Δ₀) :
      LKIndPC R ExtraAx allowRingQ Γ Δ
  | not_left {φ Γ Δ} (hpure : φ.isPureIndex = true)
      (d : LKIndPC R ExtraAx allowRingQ Γ (φ :: Δ)) :
      LKIndPC R ExtraAx allowRingQ (φ.not :: Γ) Δ
  | not_right {φ Γ Δ} (hpure : φ.isPureIndex = true)
      (d : LKIndPC R ExtraAx allowRingQ (φ :: Γ) Δ) :
      LKIndPC R ExtraAx allowRingQ Γ (φ.not :: Δ)
  | or_left {φ ψ Γ Δ}
      (d₁ : LKIndPC R ExtraAx allowRingQ (φ :: Γ) Δ)
      (d₂ : LKIndPC R ExtraAx allowRingQ (ψ :: Γ) Δ) :
      LKIndPC R ExtraAx allowRingQ ((φ.or ψ) :: Γ) Δ
  | or_right {φ ψ Γ Δ}
      (d : LKIndPC R ExtraAx allowRingQ Γ (φ :: ψ :: Δ)) :
      LKIndPC R ExtraAx allowRingQ Γ ((φ.or ψ) :: Δ)
  | and_left {φ ψ Γ Δ}
      (d : LKIndPC R ExtraAx allowRingQ (φ :: ψ :: Γ) Δ) :
      LKIndPC R ExtraAx allowRingQ ((φ.and ψ) :: Γ) Δ
  | and_right {φ ψ Γ Δ}
      (d₁ : LKIndPC R ExtraAx allowRingQ Γ (φ :: Δ))
      (d₂ : LKIndPC R ExtraAx allowRingQ Γ (ψ :: Δ)) :
      LKIndPC R ExtraAx allowRingQ Γ ((φ.and ψ) :: Δ)
  | forallInd_left (v : ℕ) {s body Γ Δ} (hs : s.IsLC) (hb : body.IsLCAt 1 0)
      (hb_ind : body.IsIndPC)
      (d : LKIndPC R ExtraAx allowRingQ ((body.openInd 0 s) :: Γ) Δ) :
      LKIndPC R ExtraAx allowRingQ ((.forallInd v body) :: Γ) Δ
  | forallInd_right (v i' : ℕ) {body Γ Δ} (hb : body.IsLCAt 1 0) (hb_ind : body.IsIndPC)
      (hi'_b : i' ∉ body.freeIndVars)
      (hi'_Γ : ∀ χ ∈ Γ, i' ∉ χ.freeIndVars) (hi'_Δ : ∀ χ ∈ Δ, i' ∉ χ.freeIndVars)
      (d : LKIndPC R ExtraAx allowRingQ Γ ((body.openInd 0 (.fvar i')) :: Δ)) :
      LKIndPC R ExtraAx allowRingQ Γ ((.forallInd v body) :: Δ)
  | existsInd_left (v i' : ℕ) {body Γ Δ} (hb : body.IsLCAt 1 0) (hpure : body.isPureIndex = true)
      (hi'_b : i' ∉ body.freeIndVars)
      (hi'_Γ : ∀ χ ∈ Γ, i' ∉ χ.freeIndVars) (hi'_Δ : ∀ χ ∈ Δ, i' ∉ χ.freeIndVars)
      (d : LKIndPC R ExtraAx allowRingQ ((body.openInd 0 (.fvar i')) :: Γ) Δ) :
      LKIndPC R ExtraAx allowRingQ ((.existsInd v body) :: Γ) Δ
  | existsInd_right (v : ℕ) {s body Γ Δ} (hs : s.IsLC) (hb : body.IsLCAt 1 0)
      (hpure : body.isPureIndex = true)
      (d : LKIndPC R ExtraAx allowRingQ Γ ((body.openInd 0 s) :: Δ)) :
      LKIndPC R ExtraAx allowRingQ Γ ((.existsInd v body) :: Δ)
  | forallRing_left (y : ℕ) {t body Γ Δ} (hrq : allowRingQ) (ht : t.IsLC)
      (hb : body.IsLCAt 0 1) (hb_ind : body.IsIndPC)
      (d : LKIndPC R ExtraAx allowRingQ ((body.openRing 0 t) :: Γ) Δ) :
      LKIndPC R ExtraAx allowRingQ ((.forallRing y body) :: Γ) Δ
  | forallRing_right (y y' : ℕ) {body Γ Δ} (hrq : allowRingQ) (hb : body.IsLCAt 0 1)
      (hb_ind : body.IsIndPC) (hy'_b : y' ∉ body.freeRingVars)
      (hy'_Γ : ∀ χ ∈ Γ, y' ∉ χ.freeRingVars) (hy'_Δ : ∀ χ ∈ Δ, y' ∉ χ.freeRingVars)
      (d : LKIndPC R ExtraAx allowRingQ Γ ((body.openRing 0 (.fvar y')) :: Δ)) :
      LKIndPC R ExtraAx allowRingQ Γ ((.forallRing y body) :: Δ)
  | ind (i' : ℕ) {s : IndTerm} {body : Formula R} {Γ Δ : List (Formula R)}
      (hs : s.IsLC) (hb : body.IsLCAt 1 0) (hInd : body.IsIndPC)
      (hi'_b : i' ∉ body.freeIndVars)
      (hi'_Γ : ∀ χ ∈ Γ, i' ∉ χ.freeIndVars) (hi'_Δ : ∀ χ ∈ Δ, i' ∉ χ.freeIndVars)
      (d : LKIndPC R ExtraAx allowRingQ ((body.openInd 0 (.fvar i')) :: Γ)
        ((body.openInd 0 (.succ (.fvar i'))) :: Δ)) :
      LKIndPC R ExtraAx allowRingQ ((body.openInd 0 .zero) :: Γ) ((body.openInd 0 s) :: Δ)
  | cut {ψ Γ Δ} (hψ_lc : ψ.IsLC) (hψ_ind : ψ.IsIndPC)
      (d₁ : LKIndPC R ExtraAx allowRingQ Γ (ψ :: Δ))
      (d₂ : LKIndPC R ExtraAx allowRingQ (ψ :: Γ) Δ) :
      LKIndPC R ExtraAx allowRingQ Γ Δ

theorem LKIndPC.isLC_and_isIndPC {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx) {Γ Δ : List (Formula R)}
    (d : LKIndPC R ExtraAx allowRingQ Γ Δ) :
    (∀ φ ∈ Γ, φ.IsLC ∧ φ.IsIndPC) ∧ (∀ ψ ∈ Δ, ψ.IsLC ∧ ψ.IsIndPC) := by
  induction d with
  | id hφ hInd =>
    exact ⟨List.forall_mem_singleton.mpr ⟨hφ, hInd⟩, List.forall_mem_singleton.mpr ⟨hφ, hInd⟩⟩
  | basic hb => exact ⟨by simp, List.forall_mem_singleton.mpr ⟨hb.isLC, hb.isIndPC⟩⟩
  | domain h₁ h₂ =>
    refine ⟨List.forall_mem_singleton.mpr ⟨⟨⟨h₁, h₂⟩, RingTerm.zero_isLC R⟩, .eqRing _ _⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨⟨‹_›, RingTerm.zero_isLC R⟩, .eqRing _ _⟩
  | eqInd_refl hs => exact ⟨by simp, List.forall_mem_singleton.mpr ⟨⟨hs, hs⟩, .eqInd _ _⟩⟩
  | eqRing_refl ht => exact ⟨by simp, List.forall_mem_singleton.mpr ⟨⟨ht, ht⟩, .eqRing _ _⟩⟩
  | eqInd_symm h₁ h₂ =>
    exact ⟨List.forall_mem_singleton.mpr ⟨⟨h₁, h₂⟩, .eqInd _ _⟩,
      List.forall_mem_singleton.mpr ⟨⟨h₂, h₁⟩, .eqInd _ _⟩⟩
  | eqRing_symm h₁ h₂ =>
    exact ⟨List.forall_mem_singleton.mpr ⟨⟨h₁, h₂⟩, .eqRing _ _⟩,
      List.forall_mem_singleton.mpr ⟨⟨h₂, h₁⟩, .eqRing _ _⟩⟩
  | eqInd_trans h₁ h₂ h₃ =>
    refine ⟨?_, List.forall_mem_singleton.mpr ⟨⟨h₁, h₃⟩, .eqInd _ _⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exacts [⟨⟨h₁, h₂⟩, .eqInd _ _⟩, ⟨⟨h₂, h₃⟩, .eqInd _ _⟩]
  | eqRing_trans h₁ h₂ h₃ =>
    refine ⟨?_, List.forall_mem_singleton.mpr ⟨⟨h₁, h₃⟩, .eqRing _ _⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exacts [⟨⟨h₁, h₂⟩, .eqRing _ _⟩, ⟨⟨h₂, h₃⟩, .eqRing _ _⟩]
  | congr_indApp _ _ h₁ h₂ =>
    exact ⟨List.forall_mem_map.mpr fun j _ ↦ ⟨⟨h₁ j, h₂ j⟩, .eqInd _ _⟩,
      List.forall_mem_singleton.mpr ⟨⟨h₁, h₂⟩, .eqInd _ _⟩⟩
  | congr_ringApp _ _ h₁ h₂ =>
    exact ⟨List.forall_mem_map.mpr fun j _ ↦ ⟨⟨h₁ j, h₂ j⟩, .eqInd _ _⟩,
      List.forall_mem_singleton.mpr ⟨⟨h₁, h₂⟩, .eqRing _ _⟩⟩
  | congr_oracle h₁ h₂ =>
    exact ⟨List.forall_mem_singleton.mpr ⟨⟨h₁, h₂⟩, .eqInd _ _⟩,
      List.forall_mem_singleton.mpr ⟨⟨h₁, h₂⟩, .eqRing _ _⟩⟩
  | congr_add h₁ h₁' h₂ h₂' =>
    refine ⟨?_, List.forall_mem_singleton.mpr ⟨⟨⟨h₁, h₂⟩, ⟨h₁', h₂'⟩⟩, .eqRing _ _⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exacts [⟨⟨h₁, h₁'⟩, .eqRing _ _⟩, ⟨⟨h₂, h₂'⟩, .eqRing _ _⟩]
  | congr_neg h₁ h₂ =>
    exact ⟨List.forall_mem_singleton.mpr ⟨⟨h₁, h₂⟩, .eqRing _ _⟩,
      List.forall_mem_singleton.mpr ⟨⟨h₁, h₂⟩, .eqRing _ _⟩⟩
  | congr_mul h₁ h₁' h₂ h₂' =>
    refine ⟨?_, List.forall_mem_singleton.mpr ⟨⟨⟨h₁, h₂⟩, ⟨h₁', h₂'⟩⟩, .eqRing _ _⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exacts [⟨⟨h₁, h₁'⟩, .eqRing _ _⟩, ⟨⟨h₂, h₂'⟩, .eqRing _ _⟩]
  | congr_bigSum_bound _ h₁ h₂ hb =>
    exact ⟨List.forall_mem_singleton.mpr ⟨⟨h₁, h₂⟩, .eqInd _ _⟩,
      List.forall_mem_singleton.mpr ⟨⟨⟨h₁, hb⟩, ⟨h₂, hb⟩⟩, .eqRing _ _⟩⟩
  | extra hex =>
    exact ⟨fun φ hφ ↦ ⟨(hValid.isLC hex).1 φ hφ, (hValid.isIndPC hex).1 φ hφ⟩,
      fun ψ hψ ↦ ⟨(hValid.isLC hex).2 ψ hψ, (hValid.isIndPC hex).2 ψ hψ⟩⟩
  | struct _ _ hΓ_lc hΔ_lc hΓ_ind hΔ_ind _ _ =>
    exact ⟨fun φ hφ ↦ ⟨hΓ_lc φ hφ, hΓ_ind φ hφ⟩, fun ψ hψ ↦ ⟨hΔ_lc ψ hψ, hΔ_ind ψ hψ⟩⟩
  | @not_left φ _ _ hpure _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨⟨(ih.2 φ List.mem_cons_self).1, .pure hpure⟩, ih.1⟩,
      fun ψ hψ ↦ ih.2 ψ (List.mem_cons_of_mem _ hψ)⟩
  | @not_right φ _ _ hpure _ ih =>
    exact ⟨fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ hχ),
      List.forall_mem_cons.mpr ⟨⟨(ih.1 φ List.mem_cons_self).1, .pure hpure⟩, ih.2⟩⟩
  | or_left _ _ ih₁ ih₂ =>
    have h₁ := ih₁.1 _ List.mem_cons_self
    have h₂ := ih₂.1 _ List.mem_cons_self
    exact ⟨List.forall_mem_cons.mpr ⟨⟨⟨h₁.1, h₂.1⟩, .or h₁.2 h₂.2⟩,
      fun χ hχ ↦ ih₁.1 χ (List.mem_cons_of_mem _ hχ)⟩, ih₁.2⟩
  | or_right _ ih =>
    have h₁ := ih.2 _ List.mem_cons_self
    have h₂ := ih.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨ih.1, List.forall_mem_cons.mpr ⟨⟨⟨h₁.1, h₂.1⟩, .or h₁.2 h₂.2⟩,
      fun χ hχ ↦ ih.2 χ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))⟩⟩
  | and_left _ ih =>
    have h₁ := ih.1 _ List.mem_cons_self
    have h₂ := ih.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨List.forall_mem_cons.mpr ⟨⟨⟨h₁.1, h₂.1⟩, .and h₁.2 h₂.2⟩,
      fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))⟩, ih.2⟩
  | and_right _ _ ih₁ ih₂ =>
    have h₁ := ih₁.2 _ List.mem_cons_self
    have h₂ := ih₂.2 _ List.mem_cons_self
    exact ⟨ih₁.1, List.forall_mem_cons.mpr ⟨⟨⟨h₁.1, h₂.1⟩, .and h₁.2 h₂.2⟩,
      fun χ hχ ↦ ih₁.2 χ (List.mem_cons_of_mem _ hχ)⟩⟩
  | forallInd_left v _ hb hb_ind _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨⟨hb, .forallInd v hb_ind⟩,
      fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ hχ)⟩, ih.2⟩
  | forallInd_right v _ hb hb_ind _ _ _ _ ih =>
    exact ⟨ih.1, List.forall_mem_cons.mpr ⟨⟨hb, .forallInd v hb_ind⟩,
      fun χ hχ ↦ ih.2 χ (List.mem_cons_of_mem _ hχ)⟩⟩
  | existsInd_left _ _ hb hpure _ _ _ _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨⟨hb, .pure hpure⟩,
      fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ hχ)⟩, ih.2⟩
  | existsInd_right _ _ hb hpure _ ih =>
    exact ⟨ih.1, List.forall_mem_cons.mpr ⟨⟨hb, .pure hpure⟩,
      fun χ hχ ↦ ih.2 χ (List.mem_cons_of_mem _ hχ)⟩⟩
  | forallRing_left y _ _ hb hb_ind _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨⟨hb, .forallRing y hb_ind⟩,
      fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ hχ)⟩, ih.2⟩
  | forallRing_right y _ _ hb hb_ind _ _ _ _ ih =>
    exact ⟨ih.1, List.forall_mem_cons.mpr ⟨⟨hb, .forallRing y hb_ind⟩,
      fun χ hχ ↦ ih.2 χ (List.mem_cons_of_mem _ hχ)⟩⟩
  | @ind _ s _ _ _ hs hb hInd _ _ _ _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨⟨hb.openInd_isLCAt IndTerm.zero_isLC, hInd.openInd 0 .zero⟩,
        fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ hχ)⟩,
      List.forall_mem_cons.mpr ⟨⟨hb.openInd_isLCAt hs, hInd.openInd 0 s⟩,
        fun χ hχ ↦ ih.2 χ (List.mem_cons_of_mem _ hχ)⟩⟩
  | cut _ _ _ _ ih₁ _ =>
    exact ⟨ih₁.1, fun χ hχ ↦ ih₁.2 χ (List.mem_cons_of_mem _ hχ)⟩

/-- **$\Phi_=^{\mathcal{R}}$ Subformula Extraction** (`BA-SoS-full-version.tex:2217-2222`):
in a free-cut-free (`c = 1`) derivation whose end-sequent consists of $\Phi_=^{\mathcal{R}}$
formulas, every formula in the derivation belongs to $\Phi_=^{\mathcal{R}}$. -/
theorem LKSeqAt.toLKIndPC {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx) {h : ℕ} {Γ Δ : List (Formula R)}
    (d : LKSeqAt R ExtraAx allowRingQ 1 h Γ Δ)
    (hΓ : ∀ φ ∈ Γ, φ.IsIndPC) (hΔ : ∀ ψ ∈ Δ, ψ.IsIndPC) :
    LKIndPC R ExtraAx allowRingQ Γ Δ := by
  induction d with
  | id hφ => exact .id hφ (hΓ _ List.mem_cons_self)
  | basic hb => exact .basic hb
  | domain h₁ h₂ => exact .domain h₁ h₂
  | eqInd_refl hs => exact .eqInd_refl hs
  | eqRing_refl ht => exact .eqRing_refl ht
  | eqInd_symm h₁ h₂ => exact .eqInd_symm h₁ h₂
  | eqRing_symm h₁ h₂ => exact .eqRing_symm h₁ h₂
  | eqInd_trans h₁ h₂ h₃ => exact .eqInd_trans h₁ h₂ h₃
  | eqRing_trans h₁ h₂ h₃ => exact .eqRing_trans h₁ h₂ h₃
  | congr_indApp k f h₁ h₂ => exact .congr_indApp k f h₁ h₂
  | congr_ringApp k f h₁ h₂ => exact .congr_ringApp k f h₁ h₂
  | congr_oracle h₁ h₂ => exact .congr_oracle h₁ h₂
  | congr_add h₁ h₁' h₂ h₂' => exact .congr_add h₁ h₁' h₂ h₂'
  | congr_neg h₁ h₂ => exact .congr_neg h₁ h₂
  | congr_mul h₁ h₁' h₂ h₂' => exact .congr_mul h₁ h₁' h₂ h₂'
  | congr_bigSum_bound v h₁ h₂ hb => exact .congr_bigSum_bound v h₁ h₂ hb
  | extra hex => exact .extra hex
  | struct hΓ_s hΔ_s hΓ_lc hΔ_lc _ ih =>
    exact .struct hΓ_s hΔ_s hΓ_lc hΔ_lc hΓ hΔ
      (ih (fun φ hφ ↦ hΓ φ (hΓ_s φ hφ)) (fun ψ hψ ↦ hΔ ψ (hΔ_s ψ hψ)))
  | not_left _ ih =>
    have hpure := Formula.isPureIndex_of_not_isIndPC (hΓ _ List.mem_cons_self)
    exact .not_left hpure (ih (fun φ hφ ↦ hΓ φ (List.mem_cons_of_mem _ hφ))
      (List.forall_mem_cons.mpr ⟨.pure hpure, hΔ⟩))
  | not_right _ ih =>
    have hpure := Formula.isPureIndex_of_not_isIndPC (hΔ _ List.mem_cons_self)
    exact .not_right hpure (ih (List.forall_mem_cons.mpr ⟨.pure hpure, hΓ⟩)
      (fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)))
  | @or_left _ _ _ _ Γ₀ _ _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_or (hΓ _ List.mem_cons_self)
    have hΓ' : ∀ φ ∈ Γ₀, φ.IsIndPC := fun φ hφ ↦ hΓ φ (List.mem_cons_of_mem _ hφ)
    exact .or_left (ih₁ (List.forall_mem_cons.mpr ⟨h₁, hΓ'⟩) hΔ)
      (ih₂ (List.forall_mem_cons.mpr ⟨h₂, hΓ'⟩) hΔ)
  | @or_right _ _ _ _ Δ₀ _ ih =>
    obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_or (hΔ _ List.mem_cons_self)
    have hΔ' : ∀ ψ ∈ Δ₀, ψ.IsIndPC := fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)
    exact .or_right (ih hΓ (List.forall_mem_cons.mpr ⟨h₁, List.forall_mem_cons.mpr ⟨h₂, hΔ'⟩⟩))
  | @and_left _ _ _ Γ₀ _ _ ih =>
    obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_and (hΓ _ List.mem_cons_self)
    have hΓ' : ∀ φ ∈ Γ₀, φ.IsIndPC := fun φ hφ ↦ hΓ φ (List.mem_cons_of_mem _ hφ)
    exact .and_left (ih (List.forall_mem_cons.mpr ⟨h₁, List.forall_mem_cons.mpr ⟨h₂, hΓ'⟩⟩) hΔ)
  | @and_right _ _ _ _ _ Δ₀ _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_and (hΔ _ List.mem_cons_self)
    have hΔ' : ∀ ψ ∈ Δ₀, ψ.IsIndPC := fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)
    exact .and_right (ih₁ hΓ (List.forall_mem_cons.mpr ⟨h₁, hΔ'⟩))
      (ih₂ hΓ (List.forall_mem_cons.mpr ⟨h₂, hΔ'⟩))
  | @forallInd_left v _ s _ _ _ hs hb _ ih =>
    have hb_ind := Formula.isIndPC_of_forallInd (hΓ _ List.mem_cons_self)
    exact .forallInd_left v hs hb hb_ind
      (ih (List.forall_mem_cons.mpr ⟨hb_ind.openInd 0 s,
        fun φ hφ ↦ hΓ φ (List.mem_cons_of_mem _ hφ)⟩) hΔ)
  | forallInd_right v i' hb hi₁ hi₂ hi₃ _ ih =>
    have hb_ind := Formula.isIndPC_of_forallInd (hΔ _ List.mem_cons_self)
    exact .forallInd_right v i' hb hb_ind hi₁ hi₂ hi₃
      (ih hΓ (List.forall_mem_cons.mpr ⟨hb_ind.openInd 0 (.fvar i'),
        fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)⟩))
  | @existsInd_left v i' _ body _ _ hb hi₁ hi₂ hi₃ _ ih =>
    have hpure := Formula.isPureIndex_of_existsInd_isIndPC (hΓ _ List.mem_cons_self)
    have hop_pure : (body.openInd 0 (.fvar i')).isPureIndex = true :=
      (body.isPureIndex_openInd 0 (.fvar i')).trans hpure
    exact .existsInd_left v i' hb hpure hi₁ hi₂ hi₃
      (ih (List.forall_mem_cons.mpr ⟨.pure hop_pure,
        fun φ hφ ↦ hΓ φ (List.mem_cons_of_mem _ hφ)⟩) hΔ)
  | @existsInd_right v _ s body _ _ hs hb _ ih =>
    have hpure := Formula.isPureIndex_of_existsInd_isIndPC (hΔ _ List.mem_cons_self)
    have hop_pure : (body.openInd 0 s).isPureIndex = true :=
      (body.isPureIndex_openInd 0 s).trans hpure
    exact .existsInd_right v hs hb hpure
      (ih hΓ (List.forall_mem_cons.mpr ⟨.pure hop_pure,
        fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)⟩))
  | @forallRing_left y _ t _ _ _ hrq ht hb _ ih =>
    have hb_ind := Formula.isIndPC_of_forallRing (hΓ _ List.mem_cons_self)
    exact .forallRing_left y hrq ht hb hb_ind
      (ih (List.forall_mem_cons.mpr ⟨hb_ind.openRing 0 t,
        fun φ hφ ↦ hΓ φ (List.mem_cons_of_mem _ hφ)⟩) hΔ)
  | forallRing_right y y' hrq hb hy₁ hy₂ hy₃ _ ih =>
    have hb_ind := Formula.isIndPC_of_forallRing (hΔ _ List.mem_cons_self)
    exact .forallRing_right y y' hrq hb hb_ind hy₁ hy₂ hy₃
      (ih hΓ (List.forall_mem_cons.mpr ⟨hb_ind.openRing 0 (.fvar y'),
        fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)⟩))
  | existsRing_left _ _ _ _ _ _ _ _ _ =>
    exact False.elim (Formula.false_of_existsRing_isIndPC (hΓ _ List.mem_cons_self))
  | existsRing_right _ _ _ _ _ _ =>
    exact False.elim (Formula.false_of_existsRing_isIndPC (hΔ _ List.mem_cons_self))
  | ind i' hs hb hInd hi₁ hi₂ hi₃ _ ih =>
    exact .ind i' hs hb hInd hi₁ hi₂ hi₃
      (ih (List.forall_mem_cons.mpr ⟨hInd.openInd 0 (.fvar i'),
          fun φ hφ ↦ hΓ φ (List.mem_cons_of_mem _ hφ)⟩)
        (List.forall_mem_cons.mpr ⟨hInd.openInd 0 (.succ (.fvar i')),
          fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)⟩))
  | @cut _ _ ψ _ _ hcut d₁ _ ih₁ ih₂ =>
    have hψ_ind : ψ.IsIndPC := Formula.freeCutRank_eq_zero_iff.mp (Nat.lt_one_iff.mp hcut)
    have hψ_lc : ψ.IsLC := (d₁.isLC hValid).2 ψ List.mem_cons_self
    exact .cut hψ_lc hψ_ind
      (ih₁ hΓ (List.forall_mem_cons.mpr ⟨hψ_ind, hΔ⟩))
      (ih₂ (List.forall_mem_cons.mpr ⟨hψ_ind, hΓ⟩) hΔ)

/-! ### 3. Ring-Quantifier-Free Deductive Fragment `TPCNoRingQProvable` -/

/-- Non-logical axioms of $\mathsf{TPC}_{\mathcal{R}}$ closed only under index universal
quantification (`allowRingQ = False`). -/
inductive TPCAxiomNoRingQ (R : Type*) [CommRing R] : Formula R → Prop
  | basic {φ : Formula R} (h : TPCBasicIndPCAxiom R φ) : TPCAxiomNoRingQ R φ
  | domain {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      TPCAxiomNoRingQ R ((Formula.eqRing (.mul t₁ t₂) (.zero R)).imp
        ((Formula.eqRing t₁ (.zero R)).or (Formula.eqRing t₂ (.zero R))))
  | induction (v n i' : ℕ) {body : Formula R}
      (hLC : body.IsLCAt 1 0) (hφ : body.IsIndPC) (hi' : i' ∉ body.freeIndVars) :
      TPCAxiomNoRingQ R (((body.openInd 0 .zero).and
        (.forallInd v (Formula.indStepBody i' body))).imp
        (.forallInd n body))
  | forallInd_closure (i : ℕ) {φ : Formula R} (h : TPCAxiomNoRingQ R φ) :
      TPCAxiomNoRingQ R (.mkForallInd i φ)

theorem TPCAxiomNoRingQ.toTPCAxiom {R : Type*} [CommRing R] {φ : Formula R}
    (h : TPCAxiomNoRingQ R φ) : TPCAxiom R φ := by
  induction h with
  | basic hb => exact .basic hb
  | domain h₁ h₂ => exact .domain h₁ h₂
  | induction v n i' hLC hφ hi' => exact .induction v n i' hLC hφ hi'
  | forallInd_closure i _ ih => exact .forallInd_closure i ih

theorem TPCAxiomNoRingQ.isLC {R : Type*} [CommRing R] {φ : Formula R}
    (h : TPCAxiomNoRingQ R φ) : φ.IsLC :=
  h.toTPCAxiom.isLC

/-- Classical first-order deductive system over index quantifiers and schematic ring/index
equality (without ring-quantifier introduction or elimination rules). -/
inductive FOLProvableNoRingQ {R : Type*} (Ax : Formula R → Prop) : Formula R → Prop
  | ax {φ : Formula R} (h : Ax φ) : FOLProvableNoRingQ Ax φ
  | lem {φ : Formula R} (hφ : φ.IsLC) : FOLProvableNoRingQ Ax (φ.imp φ)
  | imp_s {φ ψ χ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) (hχ : χ.IsLC) :
      FOLProvableNoRingQ Ax ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | or_inl {φ ψ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLProvableNoRingQ Ax (φ.imp (φ.or ψ))
  | or_inr {φ ψ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLProvableNoRingQ Ax (ψ.imp (φ.or ψ))
  | or_elim {φ ψ χ : Formula R}
      (h₁ : FOLProvableNoRingQ Ax (φ.imp χ)) (h₂ : FOLProvableNoRingQ Ax (ψ.imp χ)) :
      FOLProvableNoRingQ Ax ((φ.or ψ).imp χ)
  | not_not_elim {φ : Formula R} (hφ : φ.IsLC) :
      FOLProvableNoRingQ Ax (φ.not.not.imp φ)
  | absurd_imp {φ ψ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLProvableNoRingQ Ax (φ.imp (φ.not.imp ψ))
  | and_intro_imp {φ ψ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLProvableNoRingQ Ax (φ.imp (ψ.imp (φ.and ψ)))
  | and_left {φ ψ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLProvableNoRingQ Ax ((φ.and ψ).imp φ)
  | and_right {φ ψ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLProvableNoRingQ Ax ((φ.and ψ).imp ψ)
  | mp {φ ψ : Formula R}
      (himp : FOLProvableNoRingQ Ax (φ.imp ψ)) (hφ : FOLProvableNoRingQ Ax φ) :
      FOLProvableNoRingQ Ax ψ
  | forallInd_elim (v : ℕ) {s : IndTerm} {body : Formula R}
      (hs : s.IsLC) (hb : body.IsLCAt 1 0) :
      FOLProvableNoRingQ Ax ((Formula.forallInd v body).imp (body.openInd 0 s))
  | existsInd_intro (v : ℕ) {s : IndTerm} {body : Formula R}
      (hs : s.IsLC) (hb : body.IsLCAt 1 0) :
      FOLProvableNoRingQ Ax ((body.openInd 0 s).imp (.existsInd v body))
  | genInd (v i' : ℕ) {ψ body : Formula R}
      (hψ : ψ.IsLC) (hb : body.IsLCAt 1 0)
      (hi₁ : i' ∉ ψ.freeIndVars) (hi₂ : i' ∉ body.freeIndVars)
      (h : FOLProvableNoRingQ Ax (ψ.imp (body.openInd 0 (.fvar i')))) :
      FOLProvableNoRingQ Ax (ψ.imp (.forallInd v body))
  | existsInd_elim (v i' : ℕ) {body ψ : Formula R}
      (hb : body.IsLCAt 1 0) (hψ : ψ.IsLC)
      (hi₁ : i' ∉ ψ.freeIndVars) (hi₂ : i' ∉ body.freeIndVars)
      (h : FOLProvableNoRingQ Ax ((body.openInd 0 (.fvar i')).imp ψ)) :
      FOLProvableNoRingQ Ax ((Formula.existsInd v body).imp ψ)
  | eqInd_refl {s : IndTerm} (hs : s.IsLC) :
      FOLProvableNoRingQ Ax (.eqInd s s)
  | eqRing_refl {t : RingTerm R} (ht : t.IsLC) :
      FOLProvableNoRingQ Ax (.eqRing t t)
  | eqInd_symm {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
      FOLProvableNoRingQ Ax ((Formula.eqInd s₁ s₂).imp (.eqInd s₂ s₁))
  | eqRing_symm {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      FOLProvableNoRingQ Ax ((Formula.eqRing t₁ t₂).imp (.eqRing t₂ t₁))
  | eqInd_trans {s₁ s₂ s₃ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) (h₃ : s₃.IsLC) :
      FOLProvableNoRingQ Ax
        (((Formula.eqInd s₁ s₂).and (.eqInd s₂ s₃)).imp (.eqInd s₁ s₃))
  | eqRing_trans {t₁ t₂ t₃ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) (h₃ : t₃.IsLC) :
      FOLProvableNoRingQ Ax
        (((Formula.eqRing t₁ t₂).and (.eqRing t₂ t₃)).imp (.eqRing t₁ t₃))
  | congr_indApp (k : ℕ) (f : (Fin k → ℕ) → ℕ) {args₁ args₂ : Fin k → IndTerm}
      (h₁ : ∀ j, (args₁ j).IsLC) (h₂ : ∀ j, (args₂ j).IsLC) :
      FOLProvableNoRingQ Ax
        (((List.finRange k).foldr
          (fun j acc ↦ (Formula.eqInd (args₁ j) (args₂ j)).and acc) (.verum R)).imp
          (.eqInd (.app k f args₁) (.app k f args₂)))
  | congr_ringApp (k : ℕ) (f : (Fin k → ℕ) → R) {args₁ args₂ : Fin k → IndTerm}
      (h₁ : ∀ j, (args₁ j).IsLC) (h₂ : ∀ j, (args₂ j).IsLC) :
      FOLProvableNoRingQ Ax
        (((List.finRange k).foldr
          (fun j acc ↦ (Formula.eqInd (args₁ j) (args₂ j)).and acc) (.verum R)).imp
          (.eqRing (.app k f args₁) (.app k f args₂)))
  | congr_oracle {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
      FOLProvableNoRingQ Ax ((Formula.eqInd s₁ s₂).imp (.eqRing (.oracle s₁) (.oracle s₂)))
  | congr_add {t₁ t₁' t₂ t₂' : RingTerm R}
      (h₁ : t₁.IsLC) (h₁' : t₁'.IsLC) (h₂ : t₂.IsLC) (h₂' : t₂'.IsLC) :
      FOLProvableNoRingQ Ax
        (((Formula.eqRing t₁ t₁').and (.eqRing t₂ t₂')).imp
          (.eqRing (.add t₁ t₂) (.add t₁' t₂')))
  | congr_neg {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      FOLProvableNoRingQ Ax ((Formula.eqRing t₁ t₂).imp (.eqRing (.neg t₁) (.neg t₂)))
  | congr_mul {t₁ t₁' t₂ t₂' : RingTerm R}
      (h₁ : t₁.IsLC) (h₁' : t₁'.IsLC) (h₂ : t₂.IsLC) (h₂' : t₂'.IsLC) :
      FOLProvableNoRingQ Ax
        (((Formula.eqRing t₁ t₁').and (.eqRing t₂ t₂')).imp
          (.eqRing (.mul t₁ t₂) (.mul t₁' t₂')))
  | congr_bigSum_bound (v : ℕ) {s₁ s₂ : IndTerm} {body : RingTerm R}
      (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) (hb : body.IsLCAt 1 0) :
      FOLProvableNoRingQ Ax
        ((Formula.eqInd s₁ s₂).imp (.eqRing (.bigSum v s₁ body) (.bigSum v s₂ body)))

/-- Ring-quantifier-free provability in $\mathsf{TPC}_{\mathcal{R}}$. -/
abbrev TPCNoRingQProvable (R : Type*) [CommRing R] (φ : Formula R) : Prop :=
  FOLProvableNoRingQ (TPCAxiomNoRingQ R) φ

theorem FOLProvableNoRingQ.toFOLProvable {R : Type*} {Ax₁ Ax₂ : Formula R → Prop}
    (hAx : ∀ χ, Ax₁ χ → Ax₂ χ) {φ : Formula R} (h : FOLProvableNoRingQ Ax₁ φ) :
    FOLProvable Ax₂ φ := by
  induction h with
  | ax ha => exact .ax (hAx _ ha)
  | lem hφ => exact .lem hφ
  | imp_s h₁ h₂ h₃ => exact .imp_s h₁ h₂ h₃
  | or_inl h₁ h₂ => exact .or_inl h₁ h₂
  | or_inr h₁ h₂ => exact .or_inr h₁ h₂
  | or_elim _ _ ih₁ ih₂ => exact .or_elim ih₁ ih₂
  | not_not_elim hφ => exact .not_not_elim hφ
  | absurd_imp h₁ h₂ => exact .absurd_imp h₁ h₂
  | and_intro_imp h₁ h₂ => exact .and_intro_imp h₁ h₂
  | and_left h₁ h₂ => exact .and_left h₁ h₂
  | and_right h₁ h₂ => exact .and_right h₁ h₂
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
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
  | congr_indApp k f h₁ h₂ => exact .congr_indApp k f h₁ h₂
  | congr_ringApp k f h₁ h₂ => exact .congr_ringApp k f h₁ h₂
  | congr_oracle h₁ h₂ => exact .congr_oracle h₁ h₂
  | congr_add h₁ h₁' h₂ h₂' => exact .congr_add h₁ h₁' h₂ h₂'
  | congr_neg h₁ h₂ => exact .congr_neg h₁ h₂
  | congr_mul h₁ h₁' h₂ h₂' => exact .congr_mul h₁ h₁' h₂ h₂'
  | congr_bigSum_bound v h₁ h₂ hb => exact .congr_bigSum_bound v h₁ h₂ hb

theorem TPCNoRingQProvable.toTPCProvable {R : Type*} [CommRing R] {φ : Formula R}
    (h : TPCNoRingQProvable R φ) : TPCProvable R φ :=
  h.toFOLProvable fun _ ha ↦ ha.toTPCAxiom

private theorem tpcAxiomNoRingQ_to_lkSeq {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx) {φ : Formula R} (hax : TPCAxiomNoRingQ R φ) :
    ∃ c h, LKSeqAt R ExtraAx allowRingQ c h [] [φ] := by
  induction hax with
  | basic hb => exact ⟨1, 0, .basic hb⟩
  | @domain t₁ t₂ h₁ h₂ =>
    have d0 : LKSeqAt R ExtraAx allowRingQ 1 0
        [.eqRing (.mul t₁ t₂) (.zero R)] [.eqRing t₁ (.zero R), .eqRing t₂ (.zero R)] :=
      .domain h₁ h₂
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.or_right d0)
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
    have d_s : LKSeqAt R ExtraAx allowRingQ 1 1 [bj] [bj, bjs] :=
      .struct (fun _ h ↦ h) (List.forall_mem_singleton.mpr List.mem_cons_self)
        (List.forall_mem_singleton.mpr hbj_lc)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hbj_lc, hbjs_lc])
        (.id hbj_lc)
    have d_left : LKSeqAt R ExtraAx allowRingQ 1 2 [bj.not, bj] [bjs] := .not_left d_s
    have d_right : LKSeqAt R ExtraAx allowRingQ 1 1 [bjs, bj] [bjs] :=
      .struct (fun _ h ↦ by simp [List.mem_singleton.mp h]) (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hbjs_lc, hbj_lc])
        (List.forall_mem_singleton.mpr hbjs_lc) (.id hbjs_lc)
    have d_imp : LKSeqAt R ExtraAx allowRingQ 1 _ [bj.imp bjs, bj] [bjs] := .or_left d_left d_right
    have hop_step : (Formula.indStepBody i' body).openInd 0 (.fvar j) = bj.imp bjs :=
      Formula.openInd_indStepBody hLC hi' trivial
    have d_all : LKSeqAt R ExtraAx allowRingQ 1 _ [stepF, bj] [bjs] :=
      .forallInd_left v (s := .fvar j) trivial hstepLC (hop_step.symm ▸ d_imp)
    have d_sw : LKSeqAt R ExtraAx allowRingQ 1 _ [bj, stepF] [bjs] :=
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
    have d_ind : LKSeqAt R ExtraAx allowRingQ 1 _ [zeroF, stepF] [body.openInd 0 (.fvar k)] :=
      .ind j (s := .fvar k) trivial hLC hφ hj_b (List.forall_mem_singleton.mpr hj_s) (by simp) d_sw
    have d_fall : LKSeqAt R ExtraAx allowRingQ 1 _ [zeroF.and stepF] [.forallInd n body] :=
      .forallInd_right n k hLC hk_b
        (List.forall_mem_singleton.mpr fun hm ↦ by
          rcases Finset.mem_union.mp hm with h₁ | h₂
          · rcases Finset.mem_union.mp (body.freeIndVars_openInd_subset 0 .zero h₁) with ha | hb
            · exact hk_b ha
            · simp [IndTerm.zero_eq_const, IndTerm.const_eq_app, IndTerm.freeIndVars_app] at hb
          · exact hk_s h₂)
        (by simp) (.and_left d_ind)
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

/-- Ring-quantifier-free Hilbert-to-Sequent translation (valid for arbitrary `allowRingQ`). -/
theorem folProvableNoRingQ_to_lkSeq {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx) {Ax : Formula R → Prop}
    (hAx : ∀ χ, Ax χ → ∃ c h, LKSeqAt R ExtraAx allowRingQ c h [] [χ])
    {φ : Formula R} (hprov : FOLProvableNoRingQ Ax φ) :
    ∃ c h, LKSeqAt R ExtraAx allowRingQ c h [] [φ] := by
  have himp_elim : ∀ {c h : ℕ} {A B : Formula R},
      LKSeqAt R ExtraAx allowRingQ c h [] [A.imp B] →
      ∃ c' h', LKSeqAt R ExtraAx allowRingQ c' h' [A] [B] := by
    intro c h A B d
    have hlc := (d.isLC hValid).2 _ List.mem_cons_self
    have hA : A.IsLC := hlc.1
    have hB : B.IsLC := hlc.2
    let c' := max c ((A.imp B).freeCutRank + 1)
    have d' : LKSeqAt R ExtraAx allowRingQ c' (h + 1) [A] [A.imp B, B] :=
      LKSeqAt.struct (by simp) (List.forall_mem_singleton.mpr List.mem_cons_self)
        (List.forall_mem_singleton.mpr hA)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hlc, hB])
        (d.mono_cutRank (le_max_left _ _))
    have d_l : LKSeqAt R ExtraAx allowRingQ c' 2 [A.not, A] [B] :=
      .not_left (.struct (fun _ h ↦ h) (List.forall_mem_singleton.mpr List.mem_cons_self)
        (List.forall_mem_singleton.mpr hA)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hA, hB])
        (.id hA))
    have d_r : LKSeqAt R ExtraAx allowRingQ c' 1 [B, A] [B] :=
      .struct (List.forall_mem_singleton.mpr List.mem_cons_self) (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hB, hA])
        (List.forall_mem_singleton.mpr hB) (.id hB)
    exact ⟨c', _, .cut (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      d' (.or_left d_l d_r)⟩
  induction hprov with
  | ax ha => exact hAx _ ha
  | @lem A hA =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.id hA (c := 1))
    exact ⟨1, h', dh'⟩
  | @imp_s A B C hA hB hC =>
    have use_imp : ∀ {P Q : Formula R} {Γ Δ : List (Formula R)} {h₁ h₂ : ℕ},
        LKSeqAt R ExtraAx allowRingQ 1 h₁ Γ (P :: Δ) →
        LKSeqAt R ExtraAx allowRingQ 1 h₂ (Q :: Γ) Δ →
        LKSeqAt R ExtraAx allowRingQ 1 (max (h₁ + 1) h₂ + 1) ((P.imp Q) :: Γ) Δ :=
      fun dP dQ ↦ .or_left (.not_left dP) dQ
    have dBC_C : LKSeqAt R ExtraAx allowRingQ 1 _ [B.imp C, B, A] [C] :=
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
    have dABC_C : LKSeqAt R ExtraAx allowRingQ 1 _ [A.imp (B.imp C), B, A] [C] :=
      use_imp
        (.struct (List.forall_mem_singleton.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
          (List.forall_mem_singleton.mpr List.mem_cons_self)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro _ (rfl | rfl); exacts [hB, hA])
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro _ (rfl | rfl); exacts [hA, hC])
          (.id hA))
        dBC_C
    have dABC_sw : LKSeqAt R ExtraAx allowRingQ 1 _ [B, A, A.imp (B.imp C)] [C] :=
      .struct
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl | rfl) <;> simp)
        (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl | rfl); exacts [hB, hA, ⟨hA, ⟨hB, hC⟩⟩])
        (List.forall_mem_singleton.mpr hC) dABC_C
    have dAB_all : LKSeqAt R ExtraAx allowRingQ 1 _ [A.imp B, A, A.imp (B.imp C)] [C] :=
      use_imp
        (.struct (List.forall_mem_singleton.mpr List.mem_cons_self)
          (List.forall_mem_singleton.mpr List.mem_cons_self)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro _ (rfl | rfl); exacts [hA, ⟨hA, ⟨hB, hC⟩⟩])
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro _ (rfl | rfl); exacts [hA, hC])
          (.id hA))
        dABC_sw
    have d_perm : LKSeqAt R ExtraAx allowRingQ 1 _ [A, A.imp B, A.imp (B.imp C)] [C] :=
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
    have d0 : LKSeqAt R ExtraAx allowRingQ 1 1 [A] [A, B] :=
      .struct (fun _ h ↦ h) (List.forall_mem_singleton.mpr List.mem_cons_self)
        (List.forall_mem_singleton.mpr hA)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hA, hB])
        (.id hA)
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.or_right d0)
    exact ⟨1, h', dh'⟩
  | @or_inr A B hA hB =>
    have d0 : LKSeqAt R ExtraAx allowRingQ 1 1 [B] [A, B] :=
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
    have d_s : LKSeqAt R ExtraAx allowRingQ 1 1 [A] [A, B] :=
      .struct (fun _ h ↦ h) (List.forall_mem_singleton.mpr List.mem_cons_self)
        (List.forall_mem_singleton.mpr hA)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hA, hB])
        (.id hA)
    obtain ⟨_, s1⟩ := lkSeq_imp_right hValid (.not_left d_s)
    obtain ⟨h', s2⟩ := lkSeq_imp_right hValid s1
    exact ⟨1, h', s2⟩
  | @and_intro_imp A B hA hB =>
    have d₁ : LKSeqAt R ExtraAx allowRingQ 1 1 [B, A] [A] :=
      .struct (List.forall_mem_singleton.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hB, hA])
        (List.forall_mem_singleton.mpr hA) (.id hA)
    have d₂ : LKSeqAt R ExtraAx allowRingQ 1 1 [B, A] [B] :=
      .struct (List.forall_mem_singleton.mpr List.mem_cons_self) (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hB, hA])
        (List.forall_mem_singleton.mpr hB) (.id hB)
    obtain ⟨_, s1⟩ := lkSeq_imp_right hValid (.and_right d₁ d₂)
    obtain ⟨h', s2⟩ := lkSeq_imp_right hValid s1
    exact ⟨1, h', s2⟩
  | @and_left A B hA hB =>
    have d_s : LKSeqAt R ExtraAx allowRingQ 1 1 [A, B] [A] :=
      .struct (List.forall_mem_singleton.mpr List.mem_cons_self) (fun _ h ↦ h)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hA, hB])
        (List.forall_mem_singleton.mpr hA) (.id hA)
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.and_left d_s)
    exact ⟨1, h', dh'⟩
  | @and_right A B hA hB =>
    have d_s : LKSeqAt R ExtraAx allowRingQ 1 1 [A, B] [B] :=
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
    have d₂' : LKSeqAt R ExtraAx allowRingQ c _ [] [A, B] :=
      LKSeqAt.struct (by simp) (List.forall_mem_singleton.mpr List.mem_cons_self)
        (by simp)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl); exacts [hlcA, hlcB])
        (d₂.mono_cutRank ((le_max_right _ _).trans (le_max_left _ _)))
    exact ⟨c, _, .cut (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) d₂'
      (e₁.mono_cutRank ((le_max_left _ _).trans (le_max_left _ _)))⟩
  | @forallInd_elim v s body hs hb =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid
      (.forallInd_left v (s := s) hs hb (.id (hb.openInd_isLCAt hs) (c := 1)))
    exact ⟨1, h', dh'⟩
  | @existsInd_intro v s body hs hb =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid
      (.existsInd_right v (s := s) hs hb (.id (hb.openInd_isLCAt hs) (c := 1)))
    exact ⟨1, h', dh'⟩
  | genInd v i' _ hb hi₁ hi₂ _ ih =>
    obtain ⟨_, _, d⟩ := ih; obtain ⟨c', _, e⟩ := himp_elim d
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid
      (.forallInd_right v i' hb hi₂ (List.forall_mem_singleton.mpr hi₁) (by simp) e)
    exact ⟨c', h', dh'⟩
  | existsInd_elim v i' hb _ hi₁ hi₂ _ ih =>
    obtain ⟨_, _, d⟩ := ih; obtain ⟨c', _, e⟩ := himp_elim d
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid
      (.existsInd_left v i' hb hi₂ (by simp) (List.forall_mem_singleton.mpr hi₁) e)
    exact ⟨c', h', dh'⟩
  | eqInd_refl hs => exact ⟨1, 0, .eqInd_refl hs⟩
  | eqRing_refl ht => exact ⟨1, 0, .eqRing_refl ht⟩
  | eqInd_symm h₁ h₂ =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.eqInd_symm h₁ h₂ (c := 1))
    exact ⟨1, h', dh'⟩
  | eqRing_symm h₁ h₂ =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.eqRing_symm h₁ h₂ (c := 1))
    exact ⟨1, h', dh'⟩
  | eqInd_trans h₁ h₂ h₃ =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.and_left (.eqInd_trans h₁ h₂ h₃ (c := 1)))
    exact ⟨1, h', dh'⟩
  | eqRing_trans h₁ h₂ h₃ =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.and_left (.eqRing_trans h₁ h₂ h₃ (c := 1)))
    exact ⟨1, h', dh'⟩
  | @congr_indApp k f args₁ args₂ h₁ h₂ =>
    have d0 : LKSeqAt R ExtraAx allowRingQ 1 0
        (((List.finRange k).map fun j ↦ Formula.eqInd (args₁ j) (args₂ j)) ++ [])
        [.eqInd (.app k f args₁) (.app k f args₂)] := by
      simpa using LKSeqAt.congr_indApp k f h₁ h₂ (R := R) (ExtraAx := ExtraAx)
        (allowRingQ := allowRingQ) (c := 1)
    obtain ⟨_, df⟩ := lkSeq_fold_and_left hValid args₁ args₂ (List.finRange k) d0
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid df
    exact ⟨1, h', dh'⟩
  | @congr_ringApp k f args₁ args₂ h₁ h₂ =>
    have d0 : LKSeqAt R ExtraAx allowRingQ 1 0
        (((List.finRange k).map fun j ↦ Formula.eqInd (args₁ j) (args₂ j)) ++ [])
        [.eqRing (.app k f args₁) (.app k f args₂)] := by
      simpa using LKSeqAt.congr_ringApp k f h₁ h₂ (R := R) (ExtraAx := ExtraAx)
        (allowRingQ := allowRingQ) (c := 1)
    obtain ⟨_, df⟩ := lkSeq_fold_and_left hValid args₁ args₂ (List.finRange k) d0
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid df
    exact ⟨1, h', dh'⟩
  | congr_oracle h₁ h₂ =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.congr_oracle h₁ h₂ (c := 1))
    exact ⟨1, h', dh'⟩
  | congr_add h₁ h₁' h₂ h₂' =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.and_left (.congr_add h₁ h₁' h₂ h₂' (c := 1)))
    exact ⟨1, h', dh'⟩
  | congr_neg h₁ h₂ =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.congr_neg h₁ h₂ (c := 1))
    exact ⟨1, h', dh'⟩
  | congr_mul h₁ h₁' h₂ h₂' =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.and_left (.congr_mul h₁ h₁' h₂ h₂' (c := 1)))
    exact ⟨1, h', dh'⟩
  | congr_bigSum_bound v h₁ h₂ hb =>
    obtain ⟨h', dh'⟩ := lkSeq_imp_right hValid (.congr_bigSum_bound v h₁ h₂ hb (c := 1))
    exact ⟨1, h', dh'⟩

theorem tpcNoRingQProvable_to_lkrNoRingQ {R : Type*} [CommRing R] {φ : Formula R}
    (h : TPCNoRingQProvable R φ) : LKRNoRingQDerivable R [] [φ] :=
  folProvableNoRingQ_to_lkSeq (isValidSeqAx_empty R)
    (fun _ ha ↦ tpcAxiomNoRingQ_to_lkSeq (isValidSeqAx_empty R) ha) h

theorem tpcNoRingQProvable_not_to_lkrNoRingQ {R : Type*} [CommRing R] {ψ : Formula R}
    (h : TPCNoRingQProvable R ψ.not) : LKRNoRingQDerivable R [ψ] [] := by
  obtain ⟨c, h₀, d₀⟩ := tpcNoRingQProvable_to_lkrNoRingQ h
  have hψ : ψ.IsLC := (d₀.isLC (isValidSeqAx_empty R)).2 ψ.not List.mem_cons_self
  let c' := max c (ψ.not.freeCutRank + 1)
  have d₁ : LKRNoRingQAt R c' (h₀ + 1) [ψ] [ψ.not] :=
    .struct (by simp) (by simp) (List.forall_mem_singleton.mpr hψ)
      (List.forall_mem_singleton.mpr hψ) (d₀.mono_cutRank (le_max_left _ _))
  have d₂ : LKRNoRingQAt R c' 1 [ψ.not, ψ] [] := .not_left (.id hψ)
  exact ⟨c', _, .cut (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) d₁ d₂⟩

end Papers.arxiv_2105_07531
