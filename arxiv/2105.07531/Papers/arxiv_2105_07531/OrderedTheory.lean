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

public import Papers.arxiv_2105_07531.OrderedLanguage
import Mathlib.Tactic.Ring

/-!
# Theory $\mathsf{TSoS}_\ge$: Axioms, Soundness & Deduction Combinators (§9.1 of `arXiv:2105.07531`)

This module formalizes the theory $\mathsf{TSoS}_\ge$ (`TSoSGeAxiom`, `FOLGeProvable`,
`TSoSGeProvable`), its semantic soundness (`tsosGeProvable_sound_std`) and consistency
(`tsosGe_consistent`), natural-deduction context combinators (`TSoSGeCtx`), and ordered-ring /
bounded-sum inequality lemmas (`tsosGe_bigSum_nonneg`, `tsosGe_bigSum_ge_term`) from Section 9.1
(`sec:tsos_strong`, lines 3188--3207 and 3245--3252 of `BA-SoS-full-version.tex`) of
`arXiv:2105.07531`. All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.TSoSGeAxiom`, `Papers.arxiv_2105_07531.FOLGeProvable`,
  `Papers.arxiv_2105_07531.TSoSGeProvable`, `Papers.arxiv_2105_07531.TSoSGeCtx`: axioms and
  deductive system of $\mathsf{TSoS}_\ge$.

## Main results

* `Papers.arxiv_2105_07531.TSoSProvable.toTSoSGeProvable`: lifting $\mathsf{TSoS}$ proofs into
  $\mathsf{TSoS}_\ge$.
* `Papers.arxiv_2105_07531.tsosGeProvable_sound_std`,
  `Papers.arxiv_2105_07531.tsosGe_consistent`: semantic soundness and consistency of
  $\mathsf{TSoS}_\ge$.
* `Papers.arxiv_2105_07531.tsosGe_bigSum_nonneg`,
  `Papers.arxiv_2105_07531.tsosGe_bigSum_ge_term`: bounded-sum inequality principles by
  $\Phi_\ge$-induction.
-/

public section

namespace Papers.arxiv_2105_07531

/-! ### 2. Theory $\mathsf{TSoS}_\ge$, Soundness, Consistency & Lifting from $\mathsf{TSoS}$ -/

/-- Non-logical axiom instances of $\mathsf{TSoS}_\ge$ (`BA-SoS-full-version.tex:3188-3207`):
all axioms of $\mathsf{TSoS}$ together with partially ordered ring axioms (i)--(iv), background
truth in $\mathcal{L}_\ge$, and $\Phi_\ge$-induction. -/
inductive TSoSGeAxiom : FormulaGe → Prop
  | tsos {φ : Formula ℝ} (h : TSoSAxiom φ) : TSoSGeAxiom (embedFormula φ)
  | ge_refl {t : RingTerm ℝ} (ht : t.IsLC) : TSoSGeAxiom (.geRing t t)
  | ge_antisymm {t₁ t₂ : RingTerm ℝ} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      TSoSGeAxiom (((FormulaGe.geRing t₁ t₂).and (.geRing t₂ t₁)).imp (.eqRing t₁ t₂))
  | ge_trans {t₁ t₂ t₃ : RingTerm ℝ} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) (h₃ : t₃.IsLC) :
      TSoSGeAxiom (((FormulaGe.geRing t₁ t₂).and (.geRing t₂ t₃)).imp (.geRing t₁ t₃))
  | ge_add_right {t₁ t₂ t₃ : RingTerm ℝ} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) (h₃ : t₃.IsLC) :
      TSoSGeAxiom ((FormulaGe.geRing t₁ t₂).imp (.geRing (.add t₁ t₃) (.add t₂ t₃)))
  | ge_mul_nonneg {t₁ t₂ : RingTerm ℝ} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      TSoSGeAxiom (((FormulaGe.geRing t₁ (.zero ℝ)).and (.geRing t₂ (.zero ℝ))).imp
        (.geRing (.mul t₁ t₂) (.zero ℝ)))
  | sq_nonneg {t : RingTerm ℝ} (ht : t.IsLC) : TSoSGeAxiom (.geRing (.sq t) (.zero ℝ))
  | background {σ : FormulaGe} (hbg : TrueInBackgroundGe σ) : TSoSGeAxiom σ
  | induction (v n i' : ℕ) {body : FormulaGe}
      (hLC : body.IsLCAt 1 0) (hφ : body.IsIndSoS) (hi' : i' ∉ body.freeIndVars) :
      TSoSGeAxiom (((body.openInd 0 .zero).and (.forallInd v (FormulaGe.indStepBody i' body))).imp
        (.forallInd n body))
  | forallInd_closure (i : ℕ) {φ : FormulaGe} (h : TSoSGeAxiom φ) :
      TSoSGeAxiom (.mkForallInd i φ)
  | forallRing_closure (y : ℕ) {φ : FormulaGe} (h : TSoSGeAxiom φ) :
      TSoSGeAxiom (.mkForallRing y φ)

theorem TSoSGeAxiom.isLC {φ : FormulaGe} (h : TSoSGeAxiom φ) : φ.IsLC := by
  induction h with
  | tsos ht => exact (embedFormula_isLCAt _ 0 0).mpr ht.isLC
  | ge_refl ht => exact ⟨ht, ht⟩
  | ge_antisymm h₁ h₂ => exact ⟨⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩, ⟨h₁, h₂⟩⟩
  | ge_trans h₁ h₂ h₃ => exact ⟨⟨⟨h₁, h₂⟩, ⟨h₂, h₃⟩⟩, ⟨h₁, h₃⟩⟩
  | ge_add_right h₁ h₂ h₃ => exact ⟨⟨h₁, h₂⟩, ⟨⟨h₁, h₃⟩, ⟨h₂, h₃⟩⟩⟩
  | ge_mul_nonneg h₁ h₂ =>
    exact ⟨⟨⟨h₁, RingTerm.zero_isLC ℝ⟩, ⟨h₂, RingTerm.zero_isLC ℝ⟩⟩,
      ⟨⟨h₁, h₂⟩, RingTerm.zero_isLC ℝ⟩⟩
  | sq_nonneg ht => exact ⟨⟨ht, ht⟩, RingTerm.zero_isLC ℝ⟩
  | background hbg => exact hbg.1
  | induction _ _ i' hLC _ _ =>
    exact ⟨⟨FormulaGe.openInd_isLCAt hLC IndTerm.zero_isLC, FormulaGe.indStepBody_isLCAt i' hLC⟩,
      hLC⟩
  | forallInd_closure i _ ih => exact FormulaGe.closeInd_isLCAt i ih
  | forallRing_closure y _ ih => exact FormulaGe.closeRing_isLCAt y ih

/-- Two-sorted classical Hilbert deductive system over locally closed $\mathcal{L}_\ge$ formulas
(including equality congruence for `geRing`). -/
inductive FOLGeProvable (Ax : FormulaGe → Prop) : FormulaGe → Prop
  | ax {φ} (h : Ax φ) : FOLGeProvable Ax φ
  | lem {φ : FormulaGe} (hφ : φ.IsLC) : FOLGeProvable Ax (φ.imp φ)
  | imp_s {φ ψ χ : FormulaGe} (hφ : φ.IsLC) (hψ : ψ.IsLC) (hχ : χ.IsLC) :
      FOLGeProvable Ax ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | or_inl {φ ψ : FormulaGe} (hφ : φ.IsLC) (hψ : ψ.IsLC) : FOLGeProvable Ax (φ.imp (φ.or ψ))
  | or_inr {φ ψ : FormulaGe} (hφ : φ.IsLC) (hψ : ψ.IsLC) : FOLGeProvable Ax (ψ.imp (φ.or ψ))
  | or_elim {φ ψ χ : FormulaGe}
      (h₁ : FOLGeProvable Ax (φ.imp χ)) (h₂ : FOLGeProvable Ax (ψ.imp χ)) :
      FOLGeProvable Ax ((φ.or ψ).imp χ)
  | not_not_elim {φ : FormulaGe} (hφ : φ.IsLC) : FOLGeProvable Ax ((φ.not.not).imp φ)
  | absurd_imp {φ ψ : FormulaGe} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLGeProvable Ax (φ.imp (φ.not.imp ψ))
  | and_intro_imp {φ ψ : FormulaGe} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLGeProvable Ax (φ.imp (ψ.imp (φ.and ψ)))
  | and_left {φ ψ : FormulaGe} (hφ : φ.IsLC) (hψ : ψ.IsLC) : FOLGeProvable Ax ((φ.and ψ).imp φ)
  | and_right {φ ψ : FormulaGe} (hφ : φ.IsLC) (hψ : ψ.IsLC) : FOLGeProvable Ax ((φ.and ψ).imp ψ)
  | mp {φ ψ : FormulaGe} (himp : FOLGeProvable Ax (φ.imp ψ)) (hφ : FOLGeProvable Ax φ) :
      FOLGeProvable Ax ψ
  | forallInd_elim (v : ℕ) {s : IndTerm} {body : FormulaGe} (hs : s.IsLC) (hb : body.IsLCAt 1 0) :
      FOLGeProvable Ax ((FormulaGe.forallInd v body).imp (body.openInd 0 s))
  | forallRing_elim (y : ℕ) {t : RingTerm ℝ} {body : FormulaGe}
      (ht : t.IsLC) (hb : body.IsLCAt 0 1) :
      FOLGeProvable Ax ((FormulaGe.forallRing y body).imp (body.openRing 0 t))
  | existsInd_intro (v : ℕ) {s : IndTerm} {body : FormulaGe} (hs : s.IsLC) (hb : body.IsLCAt 1 0) :
      FOLGeProvable Ax ((body.openInd 0 s).imp (FormulaGe.existsInd v body))
  | existsRing_intro (y : ℕ) {t : RingTerm ℝ} {body : FormulaGe}
      (ht : t.IsLC) (hb : body.IsLCAt 0 1) :
      FOLGeProvable Ax ((body.openRing 0 t).imp (FormulaGe.existsRing y body))
  | genInd (v i' : ℕ) {ψ body : FormulaGe} (hψ : ψ.IsLC) (hb : body.IsLCAt 1 0)
      (hi'_ψ : i' ∉ ψ.freeIndVars) (hi'_b : i' ∉ body.freeIndVars)
      (h : FOLGeProvable Ax (ψ.imp (body.openInd 0 (.fvar i')))) :
      FOLGeProvable Ax (ψ.imp (.forallInd v body))
  | genRing (y y' : ℕ) {ψ body : FormulaGe} (hψ : ψ.IsLC) (hb : body.IsLCAt 0 1)
      (hy'_ψ : y' ∉ ψ.freeRingVars) (hy'_b : y' ∉ body.freeRingVars)
      (h : FOLGeProvable Ax (ψ.imp (body.openRing 0 (.fvar y')))) :
      FOLGeProvable Ax (ψ.imp (.forallRing y body))
  | existsInd_elim (v i' : ℕ) {body ψ : FormulaGe} (hb : body.IsLCAt 1 0) (hψ : ψ.IsLC)
      (hi'_ψ : i' ∉ ψ.freeIndVars) (hi'_b : i' ∉ body.freeIndVars)
      (h : FOLGeProvable Ax ((body.openInd 0 (.fvar i')).imp ψ)) :
      FOLGeProvable Ax ((FormulaGe.existsInd v body).imp ψ)
  | existsRing_elim (y y' : ℕ) {body ψ : FormulaGe} (hb : body.IsLCAt 0 1) (hψ : ψ.IsLC)
      (hy'_ψ : y' ∉ ψ.freeRingVars) (hy'_b : y' ∉ body.freeRingVars)
      (h : FOLGeProvable Ax ((body.openRing 0 (.fvar y')).imp ψ)) :
      FOLGeProvable Ax ((FormulaGe.existsRing y body).imp ψ)
  | eqInd_refl {s : IndTerm} (hs : s.IsLC) : FOLGeProvable Ax (.eqInd s s)
  | eqRing_refl {t : RingTerm ℝ} (ht : t.IsLC) : FOLGeProvable Ax (.eqRing t t)
  | eqInd_symm {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
      FOLGeProvable Ax ((FormulaGe.eqInd s₁ s₂).imp (.eqInd s₂ s₁))
  | eqRing_symm {t₁ t₂ : RingTerm ℝ} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      FOLGeProvable Ax ((FormulaGe.eqRing t₁ t₂).imp (.eqRing t₂ t₁))
  | eqInd_trans {s₁ s₂ s₃ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) (h₃ : s₃.IsLC) :
      FOLGeProvable Ax (((FormulaGe.eqInd s₁ s₂).and (.eqInd s₂ s₃)).imp (.eqInd s₁ s₃))
  | eqRing_trans {t₁ t₂ t₃ : RingTerm ℝ} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) (h₃ : t₃.IsLC) :
      FOLGeProvable Ax (((FormulaGe.eqRing t₁ t₂).and (.eqRing t₂ t₃)).imp (.eqRing t₁ t₃))
  | congr_indApp (k : ℕ) (f : (Fin k → ℕ) → ℕ) {args₁ args₂ : Fin k → IndTerm}
      (h₁ : ∀ j, (args₁ j).IsLC) (h₂ : ∀ j, (args₂ j).IsLC) :
      FOLGeProvable Ax
        (((List.finRange k).foldr (fun j acc ↦ (FormulaGe.eqInd (args₁ j) (args₂ j)).and acc)
            .verum).imp
          (.eqInd (.app k f args₁) (.app k f args₂)))
  | congr_ringApp (k : ℕ) (f : (Fin k → ℕ) → ℝ) {args₁ args₂ : Fin k → IndTerm}
      (h₁ : ∀ j, (args₁ j).IsLC) (h₂ : ∀ j, (args₂ j).IsLC) :
      FOLGeProvable Ax
        (((List.finRange k).foldr (fun j acc ↦ (FormulaGe.eqInd (args₁ j) (args₂ j)).and acc)
            .verum).imp
          (.eqRing (.app k f args₁) (.app k f args₂)))
  | congr_oracle {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
      FOLGeProvable Ax ((FormulaGe.eqInd s₁ s₂).imp (.eqRing (.oracle s₁) (.oracle s₂)))
  | congr_add {t₁ t₁' t₂ t₂' : RingTerm ℝ}
      (h₁ : t₁.IsLC) (h₁' : t₁'.IsLC) (h₂ : t₂.IsLC) (h₂' : t₂'.IsLC) :
      FOLGeProvable Ax
        (((FormulaGe.eqRing t₁ t₁').and (.eqRing t₂ t₂')).imp
          (.eqRing (.add t₁ t₂) (.add t₁' t₂')))
  | congr_neg {t₁ t₂ : RingTerm ℝ} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      FOLGeProvable Ax ((FormulaGe.eqRing t₁ t₂).imp (.eqRing (.neg t₁) (.neg t₂)))
  | congr_mul {t₁ t₁' t₂ t₂' : RingTerm ℝ}
      (h₁ : t₁.IsLC) (h₁' : t₁'.IsLC) (h₂ : t₂.IsLC) (h₂' : t₂'.IsLC) :
      FOLGeProvable Ax
        (((FormulaGe.eqRing t₁ t₁').and (.eqRing t₂ t₂')).imp
          (.eqRing (.mul t₁ t₂) (.mul t₁' t₂')))
  | congr_bigSum_bound (v : ℕ) {s₁ s₂ : IndTerm} {body : RingTerm ℝ}
      (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) (hb : body.IsLCAt 1 0) :
      FOLGeProvable Ax
        ((FormulaGe.eqInd s₁ s₂).imp (.eqRing (.bigSum v s₁ body) (.bigSum v s₂ body)))
  | congr_geRing {t₁ t₁' t₂ t₂' : RingTerm ℝ}
      (h₁ : t₁.IsLC) (h₁' : t₁'.IsLC) (h₂ : t₂.IsLC) (h₂' : t₂'.IsLC) :
      FOLGeProvable Ax
        ((((FormulaGe.eqRing t₁ t₁').and (.eqRing t₂ t₂')).and (.geRing t₁ t₂)).imp
          (.geRing t₁' t₂'))

/-- Provability in $\mathsf{TSoS}_\ge$ (`BA-SoS-full-version.tex:3188-3207`). -/
@[expose] def TSoSGeProvable (φ : FormulaGe) : Prop :=
  FOLGeProvable TSoSGeAxiom φ

theorem FOLGeProvable.isLC {Ax : FormulaGe → Prop} (hAx : ∀ ψ, Ax ψ → ψ.IsLC)
    {φ : FormulaGe} (h : FOLGeProvable Ax φ) : φ.IsLC := by
  induction h with
  | ax ha => exact hAx _ ha
  | lem hφ => exact ⟨hφ, hφ⟩
  | imp_s hφ hψ hχ => exact ⟨⟨hφ, ⟨hψ, hχ⟩⟩, ⟨⟨hφ, hψ⟩, ⟨hφ, hχ⟩⟩⟩
  | or_inl hφ hψ => exact ⟨hφ, ⟨hφ, hψ⟩⟩
  | or_inr hφ hψ => exact ⟨hψ, ⟨hφ, hψ⟩⟩
  | or_elim _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, ih₁.2⟩
  | not_not_elim hφ => exact ⟨hφ, hφ⟩
  | absurd_imp hφ hψ => exact ⟨hφ, ⟨hφ, hψ⟩⟩
  | and_intro_imp hφ hψ => exact ⟨hφ, ⟨hψ, ⟨hφ, hψ⟩⟩⟩
  | and_left hφ hψ => exact ⟨⟨hφ, hψ⟩, hφ⟩
  | and_right hφ hψ => exact ⟨⟨hφ, hψ⟩, hψ⟩
  | mp _ _ ih_imp _ => exact ih_imp.2
  | forallInd_elim _ hs hb => exact ⟨hb, FormulaGe.openInd_isLCAt hb hs⟩
  | forallRing_elim _ ht hb => exact ⟨hb, FormulaGe.openRing_isLCAt hb ht⟩
  | existsInd_intro _ hs hb => exact ⟨FormulaGe.openInd_isLCAt hb hs, hb⟩
  | existsRing_intro _ ht hb => exact ⟨FormulaGe.openRing_isLCAt hb ht, hb⟩
  | genInd _ _ hψ hb _ _ _ _ => exact ⟨hψ, hb⟩
  | genRing _ _ hψ hb _ _ _ _ => exact ⟨hψ, hb⟩
  | existsInd_elim _ _ hb hψ _ _ _ _ => exact ⟨hb, hψ⟩
  | existsRing_elim _ _ hb hψ _ _ _ _ => exact ⟨hb, hψ⟩
  | eqInd_refl hs => exact ⟨hs, hs⟩
  | eqRing_refl ht => exact ⟨ht, ht⟩
  | eqInd_symm h₁ h₂ => exact ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩
  | eqRing_symm h₁ h₂ => exact ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩
  | eqInd_trans h₁ h₂ h₃ => exact ⟨⟨⟨h₁, h₂⟩, ⟨h₂, h₃⟩⟩, ⟨h₁, h₃⟩⟩
  | eqRing_trans h₁ h₂ h₃ => exact ⟨⟨⟨h₁, h₂⟩, ⟨h₂, h₃⟩⟩, ⟨h₁, h₃⟩⟩
  | @congr_indApp k _ args₁ args₂ h₁ h₂ =>
    have hfold : ∀ l : List (Fin k),
        (l.foldr (fun j acc ↦ (FormulaGe.eqInd (args₁ j) (args₂ j)).and acc) .verum).IsLC := by
      intro l; induction l with
      | nil => exact FormulaGe.verum_isLC
      | cons j _ ihl => exact ⟨⟨h₁ j, h₂ j⟩, ihl⟩
    exact ⟨hfold _, h₁, h₂⟩
  | @congr_ringApp k _ args₁ args₂ h₁ h₂ =>
    have hfold : ∀ l : List (Fin k),
        (l.foldr (fun j acc ↦ (FormulaGe.eqInd (args₁ j) (args₂ j)).and acc) .verum).IsLC := by
      intro l; induction l with
      | nil => exact FormulaGe.verum_isLC
      | cons j _ ihl => exact ⟨⟨h₁ j, h₂ j⟩, ihl⟩
    exact ⟨hfold _, h₁, h₂⟩
  | congr_oracle h₁ h₂ => exact ⟨⟨h₁, h₂⟩, ⟨h₁, h₂⟩⟩
  | congr_add h₁ h₁' h₂ h₂' => exact ⟨⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩, ⟨⟨h₁, h₂⟩, ⟨h₁', h₂'⟩⟩⟩
  | congr_neg h₁ h₂ => exact ⟨⟨h₁, h₂⟩, ⟨h₁, h₂⟩⟩
  | congr_mul h₁ h₁' h₂ h₂' => exact ⟨⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩, ⟨⟨h₁, h₂⟩, ⟨h₁', h₂'⟩⟩⟩
  | congr_bigSum_bound _ h₁ h₂ hb => exact ⟨⟨h₁, h₂⟩, ⟨⟨h₁, hb⟩, ⟨h₂, hb⟩⟩⟩
  | congr_geRing h₁ h₁' h₂ h₂' => exact ⟨⟨⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩, ⟨h₁, h₂⟩⟩, ⟨h₁', h₂'⟩⟩

/-- Lifting any $\mathsf{TSoS}$ proof into $\mathsf{TSoS}_\ge$ via `embedFormula`. -/
theorem TSoSProvable.toTSoSGeProvable {φ : Formula ℝ} (h : TSoSProvable φ) :
    TSoSGeProvable (embedFormula φ) := by
  unfold TSoSGeProvable
  induction h with
  | ax ha => exact .ax (.tsos ha)
  | lem hφ => exact .lem ((embedFormula_isLCAt _ 0 0).mpr hφ)
  | imp_s h₁ h₂ h₃ =>
    exact .imp_s ((embedFormula_isLCAt _ 0 0).mpr h₁) ((embedFormula_isLCAt _ 0 0).mpr h₂)
      ((embedFormula_isLCAt _ 0 0).mpr h₃)
  | or_inl h₁ h₂ =>
    exact .or_inl ((embedFormula_isLCAt _ 0 0).mpr h₁) ((embedFormula_isLCAt _ 0 0).mpr h₂)
  | or_inr h₁ h₂ =>
    exact .or_inr ((embedFormula_isLCAt _ 0 0).mpr h₁) ((embedFormula_isLCAt _ 0 0).mpr h₂)
  | or_elim _ _ ih₁ ih₂ => exact .or_elim ih₁ ih₂
  | not_not_elim hφ => exact .not_not_elim ((embedFormula_isLCAt _ 0 0).mpr hφ)
  | absurd_imp h₁ h₂ =>
    exact .absurd_imp ((embedFormula_isLCAt _ 0 0).mpr h₁) ((embedFormula_isLCAt _ 0 0).mpr h₂)
  | and_intro_imp h₁ h₂ =>
    exact .and_intro_imp ((embedFormula_isLCAt _ 0 0).mpr h₁) ((embedFormula_isLCAt _ 0 0).mpr h₂)
  | and_left h₁ h₂ =>
    exact .and_left ((embedFormula_isLCAt _ 0 0).mpr h₁) ((embedFormula_isLCAt _ 0 0).mpr h₂)
  | and_right h₁ h₂ =>
    exact .and_right ((embedFormula_isLCAt _ 0 0).mpr h₁) ((embedFormula_isLCAt _ 0 0).mpr h₂)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | forallInd_elim v hs hb =>
    simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
      embedFormula_and, embedFormula_forallInd, embedFormula_existsInd, embedFormula_forallRing,
      embedFormula_existsRing] using
      FOLGeProvable.forallInd_elim v hs ((embedFormula_isLCAt _ 1 0).mpr hb)
  | forallRing_elim y ht hb =>
    simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
      embedFormula_and, embedFormula_forallInd, embedFormula_existsInd, embedFormula_forallRing,
      embedFormula_existsRing] using
      FOLGeProvable.forallRing_elim y ht ((embedFormula_isLCAt _ 0 1).mpr hb)
  | existsInd_intro v hs hb =>
    simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
      embedFormula_and, embedFormula_forallInd, embedFormula_existsInd, embedFormula_forallRing,
      embedFormula_existsRing] using
      FOLGeProvable.existsInd_intro v hs ((embedFormula_isLCAt _ 1 0).mpr hb)
  | existsRing_intro y ht hb =>
    simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
      embedFormula_and, embedFormula_forallInd, embedFormula_existsInd, embedFormula_forallRing,
      embedFormula_existsRing] using
      FOLGeProvable.existsRing_intro y ht ((embedFormula_isLCAt _ 0 1).mpr hb)
  | genInd v i' hψ hb hi₁ hi₂ _ ih =>
    refine .genInd v i' ((embedFormula_isLCAt _ 0 0).mpr hψ) ((embedFormula_isLCAt _ 1 0).mpr hb)
      (by simpa using hi₁) (by simpa using hi₂) ?_
    simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
      embedFormula_and, embedFormula_forallInd, embedFormula_existsInd, embedFormula_forallRing,
      embedFormula_existsRing] using ih
  | genRing y y' hψ hb hy₁ hy₂ _ ih =>
    refine .genRing y y' ((embedFormula_isLCAt _ 0 0).mpr hψ) ((embedFormula_isLCAt _ 0 1).mpr hb)
      (by simpa using hy₁) (by simpa using hy₂) ?_
    simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
      embedFormula_and, embedFormula_forallInd, embedFormula_existsInd, embedFormula_forallRing,
      embedFormula_existsRing] using ih
  | existsInd_elim v i' hb hψ hi₁ hi₂ _ ih =>
    refine .existsInd_elim v i' ((embedFormula_isLCAt _ 1 0).mpr hb)
      ((embedFormula_isLCAt _ 0 0).mpr hψ) (by simpa using hi₁) (by simpa using hi₂) ?_
    simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
      embedFormula_and, embedFormula_forallInd, embedFormula_existsInd, embedFormula_forallRing,
      embedFormula_existsRing] using ih
  | existsRing_elim y y' hb hψ hy₁ hy₂ _ ih =>
    refine .existsRing_elim y y' ((embedFormula_isLCAt _ 0 1).mpr hb)
      ((embedFormula_isLCAt _ 0 0).mpr hψ) (by simpa using hy₁) (by simpa using hy₂) ?_
    simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
      embedFormula_and, embedFormula_forallInd, embedFormula_existsInd, embedFormula_forallRing,
      embedFormula_existsRing] using ih
  | eqInd_refl hs => exact .eqInd_refl hs
  | eqRing_refl ht => exact .eqRing_refl ht
  | eqInd_symm h₁ h₂ => exact .eqInd_symm h₁ h₂
  | eqRing_symm h₁ h₂ => exact .eqRing_symm h₁ h₂
  | eqInd_trans h₁ h₂ h₃ => exact .eqInd_trans h₁ h₂ h₃
  | eqRing_trans h₁ h₂ h₃ => exact .eqRing_trans h₁ h₂ h₃
  | @congr_indApp k f args₁ args₂ h₁ h₂ =>
    have hfold : ∀ l : List (Fin k),
        embedFormula (l.foldr (fun j acc ↦ (Formula.eqInd (args₁ j) (args₂ j)).and acc)
          (.verum ℝ)) =
        l.foldr (fun j acc ↦ (FormulaGe.eqInd (args₁ j) (args₂ j)).and acc) .verum := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ihl => simp [embedFormula_eqInd, embedFormula_and, ihl]
    simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
      embedFormula_and, embedFormula_forallInd, embedFormula_existsInd, embedFormula_forallRing,
      embedFormula_existsRing, hfold] using FOLGeProvable.congr_indApp k f h₁ h₂
  | @congr_ringApp k f args₁ args₂ h₁ h₂ =>
    have hfold : ∀ l : List (Fin k),
        embedFormula (l.foldr (fun j acc ↦ (Formula.eqInd (args₁ j) (args₂ j)).and acc)
          (.verum ℝ)) =
        l.foldr (fun j acc ↦ (FormulaGe.eqInd (args₁ j) (args₂ j)).and acc) .verum := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ihl => simp [embedFormula_eqInd, embedFormula_and, ihl]
    simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
      embedFormula_and, embedFormula_forallInd, embedFormula_existsInd, embedFormula_forallRing,
      embedFormula_existsRing, hfold] using FOLGeProvable.congr_ringApp k f h₁ h₂
  | congr_oracle h₁ h₂ => exact .congr_oracle h₁ h₂
  | congr_add h₁ h₁' h₂ h₂' => exact .congr_add h₁ h₁' h₂ h₂'
  | congr_neg h₁ h₂ => exact .congr_neg h₁ h₂
  | congr_mul h₁ h₁' h₂ h₂' => exact .congr_mul h₁ h₁' h₂ h₂'
  | congr_bigSum_bound v h₁ h₂ hb => exact .congr_bigSum_bound v h₁ h₂ hb

/-- Semantic soundness of $\mathsf{TSoS}_\ge$ in every Boolean standard ordered model
$\langle \mathbb{N}, \mathbb{R}, \ge, A \rangle$ (`∀ m, A m * (1 - A m) = 0`). -/
theorem tsosGeProvable_sound_std (A : ℕ → ℝ) (hBool : ∀ m, A m * (1 - A m) = 0)
    {φ : FormulaGe} (hprov : TSoSGeProvable φ) (α : Assignment ℝ) :
    SatisfiesStdGe A α φ := by
  classical
  have hAx_sound : ∀ ψ, TSoSGeAxiom ψ → ∀ β : Assignment ℝ, SatisfiesStdGe A β ψ := by
    intro ψ hax
    induction hax with
    | tsos ht =>
      intro β
      exact (satisfiesStdGe_embedFormula A β _).mpr (tsosProvable_sound_std A hBool (.ax ht) β)
    | ge_refl _ => intro _; exact le_rfl
    | ge_antisymm _ _ =>
      intro β; simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil,
        satisfiesGeAt_eqRing, satisfiesGeAt_geRing, satisfiesGeAt_not, satisfiesGeAt_or,
        satisfiesGeAt_and]
      exact Classical.or_iff_not_imp_left.mpr fun h ↦
        le_antisymm (Decidable.not_not.mp h).2 (Decidable.not_not.mp h).1
    | ge_trans _ _ _ =>
      intro β; simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil,
        satisfiesGeAt_geRing, satisfiesGeAt_not, satisfiesGeAt_or, satisfiesGeAt_and]
      exact Classical.or_iff_not_imp_left.mpr fun h ↦
        (Decidable.not_not.mp h).2.trans (Decidable.not_not.mp h).1
    | ge_add_right _ _ _ =>
      intro β; simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil,
        satisfiesGeAt_geRing, satisfiesGeAt_not, satisfiesGeAt_or, evalAlgRingAt_add]
      exact Classical.or_iff_not_imp_left.mpr fun h ↦ add_le_add_left (Decidable.not_not.mp h) _
    | ge_mul_nonneg _ _ =>
      intro β; simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil,
        satisfiesGeAt_geRing, satisfiesGeAt_not, satisfiesGeAt_or, satisfiesGeAt_and,
        evalAlgRingAt_app, evalAlgRingAt_mul, RingTerm.zero_eq_const, RingTerm.const_eq_app,
        map_zero]
      exact Classical.or_iff_not_imp_left.mpr fun h ↦
        mul_nonneg (Decidable.not_not.mp h).1 (Decidable.not_not.mp h).2
    | sq_nonneg _ =>
      intro β; simp only [satisfiesStdGe_eq_at_nil, satisfiesGeAt_geRing, evalAlgRingAt_app,
        evalAlgRingAt_mul, RingTerm.sq_eq_mul_self, RingTerm.zero_eq_const,
        RingTerm.const_eq_app, map_zero]
      exact mul_self_nonneg _
    | background hbg => intro β; exact hbg.2.2.2.2 A β
    | @induction _ _ i' body hLC _ hi' =>
      intro β; simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil,
        satisfiesGeAt_not, satisfiesGeAt_or, satisfiesGeAt_and, satisfiesGeAt_forallInd]
      refine Classical.or_iff_not_imp_left.mpr fun h m ↦ ?_
      obtain ⟨hbase, hstep⟩ := Decidable.not_not.mp h
      induction m with
      | zero =>
        have hb0 := (satisfiesGeAt_openInd A β [] [] IndTerm.zero_isLC hLC).mp hbase
        simpa [IndTerm.zero_eq_const, IndTerm.const_eq_app, evalIndTerm_eq_at_nil,
          evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app] using hb0
      | succ k ihk =>
        have hk_eq : [k] = ([] : List ℕ) ++ [evalIndTerm β.ind (.const k)] := rfl
        have hstep_k := hstep k
        rw [hk_eq, ← satisfiesGeAt_openInd A β [] [] (IndTerm.const_isLC k)
          (FormulaGe.indStepBody_isLCAt i' hLC)] at hstep_k
        dsimp only [List.length_nil] at hstep_k
        rw [FormulaGe.openInd_indStepBody hLC hi' (IndTerm.const_isLC k)] at hstep_k
        have hik_open : SatisfiesGeAt A β [] [] (body.openInd 0 (.const k)) :=
          (satisfiesGeAt_openInd A β [] [] (IndTerm.const_isLC k) hLC).mpr ihk
        rcases hstep_k with hn | hnext
        · exact False.elim (hn hik_open)
        · have hnext' := (satisfiesGeAt_openInd A β [] []
            (IndTerm.succ_isLC (IndTerm.const_isLC k)) hLC).mp hnext
          have hsucc_eval : evalIndTerm β.ind (.succ (.const k)) = k + 1 := rfl
          rwa [List.nil_append, hsucc_eval] at hnext'
    | @forallInd_closure i _ hax ih =>
      intro β m
      exact (satisfiesGeAt_closeInd A β [] [] i m hax.isLC).mpr (ih (β.updateInd i m))
    | @forallRing_closure y _ hax ih =>
      intro β a
      exact (satisfiesGeAt_closeRing A β [] [] y a hax.isLC).mpr (ih (β.updateRing y a))
  induction hprov generalizing α with
  | ax ha => exact hAx_sound _ ha α
  | lem _ => exact Classical.em _ |> Or.symm
  | imp_s _ _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or]
    refine Classical.or_iff_not_imp_left.mpr fun h1 ↦
      Classical.or_iff_not_imp_left.mpr fun h2 ↦
      Classical.or_iff_not_imp_left.mpr fun hφ ↦ ?_
    have hp := Decidable.not_not.mp hφ
    rcases Decidable.not_not.mp h1 with hnφ | hψχ
    · exact False.elim (hnφ hp)
    · rcases Decidable.not_not.mp h2 with hnφ | hψ
      · exact False.elim (hnφ hp)
      · rcases hψχ with hnψ | hχ
        · exact False.elim (hnψ hψ)
        · exact hχ
  | or_inl _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ Or.inl (Decidable.not_not.mp h)
  | or_inr _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ Or.inr (Decidable.not_not.mp h)
  | or_elim _ _ ih₁ ih₂ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or]
    refine Classical.or_iff_not_imp_left.mpr fun hnot ↦ ?_
    rcases Decidable.not_not.mp hnot with h₁ | h₂
    · exact (Classical.or_iff_not_imp_left.mp (ih₁ α)) (Decidable.not_not.mpr h₁)
    · exact (Classical.or_iff_not_imp_left.mp (ih₂ α)) (Decidable.not_not.mpr h₂)
  | not_not_elim _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ Decidable.not_not.mp (Decidable.not_not.mp h)
  | absurd_imp _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦
      Or.inl (Decidable.not_not.mpr (Decidable.not_not.mp h))
  | and_intro_imp _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or, satisfiesGeAt_and]
    exact Classical.or_iff_not_imp_left.mpr fun h₁ ↦
      Classical.or_iff_not_imp_left.mpr fun h₂ ↦
        ⟨Decidable.not_not.mp h₁, Decidable.not_not.mp h₂⟩
  | and_left _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or, satisfiesGeAt_and]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ (Decidable.not_not.mp h).1
  | and_right _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or, satisfiesGeAt_and]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ (Decidable.not_not.mp h).2
  | mp _ _ ih_imp ih_φ =>
    rcases ih_imp α with hn | hψ
    · exact False.elim (hn (ih_φ α))
    · exact hψ
  | @forallInd_elim _ s body hs hb =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or, satisfiesGeAt_forallInd]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    simpa using (satisfiesGeAt_openInd A α [] [] hs hb).mpr
      ((Decidable.not_not.mp h) (evalIndTerm α.ind s))
  | @forallRing_elim _ t body ht hb =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or, satisfiesGeAt_forallRing]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    simpa using (satisfiesGeAt_openRing A α [] [] ht hb).mpr
      ((Decidable.not_not.mp h) (evalAlgRing A α t))
  | @existsInd_intro _ s body hs hb =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or, satisfiesGeAt_existsInd]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦
      ⟨evalIndTerm α.ind s, (satisfiesGeAt_openInd A α [] [] hs hb).mp (Decidable.not_not.mp h)⟩
  | @existsRing_intro _ t body ht hb =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or, satisfiesGeAt_existsRing]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦
      ⟨evalAlgRing A α t, (satisfiesGeAt_openRing A α [] [] ht hb).mp (Decidable.not_not.mp h)⟩
  | @genInd _ i' ψ body _ hb hi'_ψ hi'_b _ ih =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or, satisfiesGeAt_forallInd]
    refine Classical.or_iff_not_imp_left.mpr fun hψ m ↦ ?_
    have hψ_upd : SatisfiesStdGe A (α.updateInd i' m) ψ :=
      (satisfiesGeAt_congr A [] [] (α₁ := α) (α₂ := α.updateInd i' m) (φ := ψ) (fun v hv ↦ by
        have hne : v ≠ i' := fun h ↦ hi'_ψ (h ▸ hv)
        simp [hne]) (fun _ _ ↦ rfl)).mp (Decidable.not_not.mp hψ)
    rcases ih (α.updateInd i' m) with hn | hopen
    · exact False.elim (hn hψ_upd)
    · have h1 := (satisfiesGeAt_openInd A (α.updateInd i' m) [] []
        (u := .fvar i') trivial hb).mp hopen
      simp only [List.nil_append, evalIndTerm_eq_at_nil, evalIndTermAt_fvar,
        Assignment.updateInd_ind_self] at h1
      exact (satisfiesGeAt_congr A [m] [] (α₁ := α.updateInd i' m) (α₂ := α) (φ := body)
        (fun v hv ↦ by
          have hne : v ≠ i' := fun h ↦ hi'_b (h ▸ hv)
          simp [hne]) (fun _ _ ↦ rfl)).mp h1
  | @genRing _ y' ψ body _ hb hy'_ψ hy'_b _ ih =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or, satisfiesGeAt_forallRing]
    refine Classical.or_iff_not_imp_left.mpr fun hψ a ↦ ?_
    have hψ_upd : SatisfiesStdGe A (α.updateRing y' a) ψ :=
      (satisfiesGeAt_congr A [] [] (α₁ := α) (α₂ := α.updateRing y' a) (φ := ψ) (fun _ _ ↦ rfl)
        (fun z hz ↦ by
          have hne : z ≠ y' := fun h ↦ hy'_ψ (h ▸ hz)
          simp [hne])).mp (Decidable.not_not.mp hψ)
    rcases ih (α.updateRing y' a) with hn | hopen
    · exact False.elim (hn hψ_upd)
    · have h1 := (satisfiesGeAt_openRing A (α.updateRing y' a) [] []
        (r := .fvar y') trivial hb).mp hopen
      simp only [List.nil_append, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
        Assignment.updateRing_ring_self] at h1
      exact (satisfiesGeAt_congr A [] [a] (α₁ := α.updateRing y' a) (α₂ := α) (φ := body)
        (fun _ _ ↦ rfl) (fun z hz ↦ by
          have hne : z ≠ y' := fun h ↦ hy'_b (h ▸ hz)
          simp [hne])).mp h1
  | @existsInd_elim _ i' body ψ hb _ hi'_ψ hi'_b _ ih =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or, satisfiesGeAt_existsInd]
    refine Classical.or_iff_not_imp_left.mpr fun hex ↦ ?_
    obtain ⟨m, hm⟩ := Decidable.not_not.mp hex
    have hm_open : SatisfiesStdGe A (α.updateInd i' m) (body.openInd 0 (.fvar i')) := by
      refine (satisfiesGeAt_openInd A (α.updateInd i' m) [] [] (u := .fvar i') trivial hb).mpr ?_
      simp only [List.nil_append, evalIndTerm_eq_at_nil, evalIndTermAt_fvar,
        Assignment.updateInd_ind_self]
      exact (satisfiesGeAt_congr A [m] [] (α₁ := α) (α₂ := α.updateInd i' m) (φ := body)
        (fun v hv ↦ by
          have hne : v ≠ i' := fun h ↦ hi'_b (h ▸ hv)
          simp [hne]) (fun _ _ ↦ rfl)).mp hm
    rcases ih (α.updateInd i' m) with hn | hψ
    · exact False.elim (hn hm_open)
    · exact (satisfiesGeAt_congr A [] [] (α₁ := α.updateInd i' m) (α₂ := α) (φ := ψ)
        (fun v hv ↦ by
          have hne : v ≠ i' := fun h ↦ hi'_ψ (h ▸ hv)
          simp [hne]) (fun _ _ ↦ rfl)).mp hψ
  | @existsRing_elim _ y' body ψ hb _ hy'_ψ hy'_b _ ih =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
      satisfiesGeAt_or, satisfiesGeAt_existsRing]
    refine Classical.or_iff_not_imp_left.mpr fun hex ↦ ?_
    obtain ⟨a, ha⟩ := Decidable.not_not.mp hex
    have ha_open : SatisfiesStdGe A (α.updateRing y' a) (body.openRing 0 (.fvar y')) := by
      refine (satisfiesGeAt_openRing A (α.updateRing y' a) [] [] (r := .fvar y') trivial hb).mpr ?_
      simp only [List.nil_append, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
        Assignment.updateRing_ring_self]
      exact (satisfiesGeAt_congr A [] [a] (α₁ := α) (α₂ := α.updateRing y' a) (φ := body)
        (fun _ _ ↦ rfl) (fun z hz ↦ by
          have hne : z ≠ y' := fun h ↦ hy'_b (h ▸ hz)
          simp [hne])).mp ha
    rcases ih (α.updateRing y' a) with hn | hψ
    · exact False.elim (hn ha_open)
    · exact (satisfiesGeAt_congr A [] [] (α₁ := α.updateRing y' a) (α₂ := α) (φ := ψ)
        (fun _ _ ↦ rfl) (fun z hz ↦ by
          have hne : z ≠ y' := fun h ↦ hy'_ψ (h ▸ hz)
          simp [hne])).mp hψ
  | eqInd_refl _ | eqRing_refl _ => rfl
  | eqInd_symm _ _ | eqRing_symm _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd,
      satisfiesGeAt_eqRing, satisfiesGeAt_not, satisfiesGeAt_or]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ (Decidable.not_not.mp h).symm
  | eqInd_trans _ _ _ | eqRing_trans _ _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd,
      satisfiesGeAt_eqRing, satisfiesGeAt_not, satisfiesGeAt_or, satisfiesGeAt_and]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦
      (Decidable.not_not.mp h).1.trans (Decidable.not_not.mp h).2
  | @congr_indApp k _ args₁ args₂ _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd,
      satisfiesGeAt_not, satisfiesGeAt_or, evalIndTermAt_app]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    have hall := Decidable.not_not.mp h
    have h_each : ∀ l : List (Fin k),
        SatisfiesGeAt A α [] []
          (l.foldr (fun j acc ↦ (FormulaGe.eqInd (args₁ j) (args₂ j)).and acc) .verum) →
        ∀ j ∈ l, evalIndTermAt α.ind [] (args₁ j) = evalIndTermAt α.ind [] (args₂ j) := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ihl =>
        intro hc j hj; rcases List.mem_cons.mp hj with rfl | hj
        · exact hc.1
        · exact ihl hc.2 j hj
    congr 1; funext j; exact h_each (List.finRange k) hall j (List.mem_finRange j)
  | @congr_ringApp k _ args₁ args₂ _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqRing,
      satisfiesGeAt_not, satisfiesGeAt_or, evalAlgRingAt_app]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    have hall := Decidable.not_not.mp h
    have h_each : ∀ l : List (Fin k),
        SatisfiesGeAt A α [] []
          (l.foldr (fun j acc ↦ (FormulaGe.eqInd (args₁ j) (args₂ j)).and acc) .verum) →
        ∀ j ∈ l, evalIndTermAt α.ind [] (args₁ j) = evalIndTermAt α.ind [] (args₂ j) := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ihl =>
        intro hc j hj; rcases List.mem_cons.mp hj with rfl | hj
        · exact hc.1
        · exact ihl hc.2 j hj
    congr 2; funext j; exact h_each (List.finRange k) hall j (List.mem_finRange j)
  | congr_oracle _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd,
      satisfiesGeAt_eqRing, satisfiesGeAt_not, satisfiesGeAt_or, evalAlgRingAt_oracle]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ congrArg A (Decidable.not_not.mp h)
  | congr_add _ _ _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqRing,
      satisfiesGeAt_not, satisfiesGeAt_or, satisfiesGeAt_and, evalAlgRingAt_add]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    rcases Decidable.not_not.mp h with ⟨h₁, h₂⟩; rw [h₁, h₂]
  | congr_neg _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqRing,
      satisfiesGeAt_not, satisfiesGeAt_or, evalAlgRingAt_neg]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ congrArg Neg.neg (Decidable.not_not.mp h)
  | congr_mul _ _ _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqRing,
      satisfiesGeAt_not, satisfiesGeAt_or, satisfiesGeAt_and, evalAlgRingAt_mul]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    rcases Decidable.not_not.mp h with ⟨h₁, h₂⟩; rw [h₁, h₂]
  | congr_bigSum_bound _ _ _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd,
      satisfiesGeAt_eqRing, satisfiesGeAt_not, satisfiesGeAt_or, evalAlgRingAt_bigSum]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    rw [Decidable.not_not.mp h]
  | congr_geRing _ _ _ _ =>
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqRing,
      satisfiesGeAt_geRing, satisfiesGeAt_not, satisfiesGeAt_or, satisfiesGeAt_and]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    obtain ⟨⟨h₁, h₂⟩, hge⟩ := Decidable.not_not.mp h
    rwa [← h₁, ← h₂]

/-- Consistency of $\mathsf{TSoS}_\ge$: `FormulaGe.falsum` is not provable in
$\mathsf{TSoS}_\ge$. -/
theorem tsosGe_consistent : ¬ TSoSGeProvable .falsum := fun h ↦ by
  have hs := tsosGeProvable_sound_std (fun _ ↦ 0) (fun _ ↦ by ring) h (Assignment.default ℝ)
  exact hs rfl

/-! ### 3. Context Deduction Combinators for $\mathsf{TSoS}_\ge$ (`TSoSGeCtx`) -/

/-- Natural-deduction context judgment `Γ ⊢ φ` in $\mathsf{TSoS}_\ge$. -/
@[expose] def TSoSGeCtx (Γ : List FormulaGe) (φ : FormulaGe) : Prop :=
  (∀ ψ ∈ Γ, ψ.IsLC) ∧ φ.IsLC ∧ TSoSGeProvable (FormulaGe.ctxImp Γ φ)

theorem TSoSCtx.toTSoSGeCtx {Γ : List (Formula ℝ)} {φ : Formula ℝ} (h : TSoSCtx Γ φ) :
    TSoSGeCtx (Γ.map embedFormula) (embedFormula φ) := by
  refine ⟨fun _ hmem ↦ ?_, (embedFormula_isLCAt _ 0 0).mpr h.2.1, ?_⟩
  · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hmem
    exact (embedFormula_isLCAt _ 0 0).mpr (h.1 ψ hψ)
  · rw [← embedFormula_ctxImp]
    exact TSoSProvable.toTSoSGeProvable (h.2.2.toFOLProvable fun _ ha ↦ ha.toTSoSAxiom)

theorem TPCCtx.toTSoSGeCtx {Γ : List (Formula ℝ)} {φ : Formula ℝ} (h : TPCCtx ℝ Γ φ) :
    TSoSGeCtx (Γ.map embedFormula) (embedFormula φ) :=
  h.toTSoSCtx.toTSoSGeCtx

namespace TSoSGeCtx

private theorem imp_k {φ ψ : FormulaGe} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
    TSoSGeProvable (φ.imp (ψ.imp φ)) := .or_inr hψ hφ

private theorem ctxImp_eq_foldr_reverse (Γ : List FormulaGe) (φ : FormulaGe) :
    FormulaGe.ctxImp Γ φ = Γ.reverse.foldr FormulaGe.imp φ := by
  induction Γ generalizing φ with
  | nil => rfl
  | cons ψ Γ ih =>
    change FormulaGe.ctxImp Γ (ψ.imp φ) = _
    rw [ih (ψ.imp φ)]; simp [List.foldr_append]

private theorem foldr_imp_isLC {Δ : List FormulaGe} {φ : FormulaGe}
    (hΔ : ∀ ψ ∈ Δ, ψ.IsLC) (hφ : φ.IsLC) : (Δ.foldr FormulaGe.imp φ).IsLC := by
  induction Δ with
  | nil => exact hφ
  | cons ψ Δ ih =>
    exact ⟨hΔ ψ List.mem_cons_self, ih fun χ hχ ↦ hΔ χ (List.mem_cons_of_mem _ hχ)⟩

private theorem foldr_const {Δ : List FormulaGe} {φ : FormulaGe}
    (hΔ : ∀ ψ ∈ Δ, ψ.IsLC) (hφ : φ.IsLC) (h : TSoSGeProvable φ) :
    TSoSGeProvable (Δ.foldr FormulaGe.imp φ) := by
  induction Δ with
  | nil => exact h
  | cons δ Δ ih =>
    have hΔ' : ∀ ψ ∈ Δ, ψ.IsLC := fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)
    exact .mp (imp_k (foldr_imp_isLC hΔ' hφ) (hΔ δ List.mem_cons_self)) (ih hΔ')

private theorem foldr_mp {Δ : List FormulaGe} {φ ψ : FormulaGe}
    (hΔ : ∀ χ ∈ Δ, χ.IsLC) (hφ : φ.IsLC) (hψ : ψ.IsLC) :
    TSoSGeProvable ((Δ.foldr FormulaGe.imp (φ.imp ψ)).imp
      ((Δ.foldr FormulaGe.imp φ).imp (Δ.foldr FormulaGe.imp ψ))) := by
  induction Δ with
  | nil => exact .lem ⟨hφ, hψ⟩
  | cons δ Δ ih =>
    have hδ := hΔ δ List.mem_cons_self
    have hΔ' : ∀ χ ∈ Δ, χ.IsLC := fun χ hχ ↦ hΔ χ (List.mem_cons_of_mem _ hχ)
    let A := Δ.foldr FormulaGe.imp (φ.imp ψ)
    let B := Δ.foldr FormulaGe.imp φ
    let C := Δ.foldr FormulaGe.imp ψ
    have hA : A.IsLC := foldr_imp_isLC hΔ' ⟨hφ, hψ⟩
    have hB : B.IsLC := foldr_imp_isLC hΔ' hφ
    have hC : C.IsLC := foldr_imp_isLC hΔ' hψ
    have hBC : (B.imp C).IsLC := ⟨hB, hC⟩
    have hABC : (A.imp (B.imp C)).IsLC := ⟨hA, hBC⟩
    have hδA : (δ.imp A).IsLC := ⟨hδ, hA⟩
    have hδBC : (δ.imp (B.imp C)).IsLC := ⟨hδ, hBC⟩
    have hδB_δC : ((δ.imp B).imp (δ.imp C)).IsLC := ⟨⟨hδ, hB⟩, ⟨hδ, hC⟩⟩
    have hs2_lc : ((δ.imp (B.imp C)).imp ((δ.imp B).imp (δ.imp C))).IsLC := ⟨hδBC, hδB_δC⟩
    have s1 : TSoSGeProvable ((δ.imp A).imp (δ.imp (B.imp C))) :=
      .mp (.imp_s hδ hA hBC) (.mp (imp_k hABC hδ) (ih hΔ'))
    have s2 : TSoSGeProvable ((δ.imp (B.imp C)).imp ((δ.imp B).imp (δ.imp C))) :=
      .imp_s hδ hB hC
    exact .mp (.mp (.imp_s hδA hδBC hδB_δC) (.mp (imp_k hs2_lc hδA) s2)) s1

theorem ofFOL {Γ : List FormulaGe} {φ : FormulaGe} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    (h : TSoSGeProvable φ) : TSoSGeCtx Γ φ := by
  have hφ := h.isLC fun _ ha ↦ ha.isLC
  refine ⟨hΓ, hφ, ?_⟩
  rw [ctxImp_eq_foldr_reverse]
  exact foldr_const (fun ψ hψ ↦ hΓ ψ (List.mem_reverse.mp hψ)) hφ h

theorem toFOL {φ : FormulaGe} (h : TSoSGeCtx [] φ) : TSoSGeProvable φ := h.2.2

theorem imp_intro {Γ : List FormulaGe} {φ ψ : FormulaGe} (h : TSoSGeCtx (φ :: Γ) ψ) :
    TSoSGeCtx Γ (φ.imp ψ) :=
  ⟨fun χ hχ ↦ h.1 χ (List.mem_cons_of_mem _ hχ), ⟨h.1 φ List.mem_cons_self, h.2.1⟩, h.2.2⟩

theorem mp {Γ : List FormulaGe} {φ ψ : FormulaGe}
    (h₁ : TSoSGeCtx Γ (φ.imp ψ)) (h₂ : TSoSGeCtx Γ φ) : TSoSGeCtx Γ ψ := by
  refine ⟨h₁.1, h₁.2.1.2, ?_⟩
  have h₁' := h₁.2.2
  have h₂' := h₂.2.2
  rw [ctxImp_eq_foldr_reverse] at h₁' h₂' ⊢
  have hrev : ∀ χ ∈ Γ.reverse, χ.IsLC := fun χ hχ ↦ h₁.1 χ (List.mem_reverse.mp hχ)
  exact .mp (.mp (foldr_mp hrev h₂.2.1 h₁.2.1.2) h₁') h₂'

theorem hyp {Γ : List FormulaGe} {φ : FormulaGe} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) (hmem : φ ∈ Γ) :
    TSoSGeCtx Γ φ := by
  have hφ : φ.IsLC := hΓ φ hmem
  refine ⟨hΓ, hφ, ?_⟩
  rw [ctxImp_eq_foldr_reverse]
  have hrev : ∀ ψ ∈ Γ.reverse, ψ.IsLC := fun ψ hψ ↦ hΓ ψ (List.mem_reverse.mp hψ)
  have himp_self : ∀ {Δ : List FormulaGe}, (∀ ψ ∈ Δ, ψ.IsLC) →
      TSoSGeProvable (φ.imp (Δ.foldr FormulaGe.imp φ)) := by
    intro Δ; induction Δ with
    | nil => intro _; exact .lem hφ
    | cons δ Δ ih =>
      intro hΔ
      have hδ := hΔ δ List.mem_cons_self
      have hΔ' : ∀ ψ ∈ Δ, ψ.IsLC := fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)
      let F := Δ.foldr FormulaGe.imp φ
      have hF : F.IsLC := foldr_imp_isLC hΔ' hφ
      have step : TSoSGeProvable ((φ.imp F).imp (φ.imp (δ.imp F))) :=
        .mp (.imp_s hφ hF ⟨hδ, hF⟩) (.mp (imp_k ⟨hF, ⟨hδ, hF⟩⟩ hφ) (imp_k hF hδ))
      exact .mp step (ih hΔ')
  have hfold : ∀ (Δ : List FormulaGe), (∀ ψ ∈ Δ, ψ.IsLC) → φ ∈ Δ →
      TSoSGeProvable (Δ.foldr FormulaGe.imp φ) := by
    intro Δ; induction Δ with
    | nil => simp
    | cons δ Δ ih =>
      intro hΔ hm
      have hδ := hΔ δ List.mem_cons_self
      have hΔ' : ∀ ψ ∈ Δ, ψ.IsLC := fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)
      rcases List.mem_cons.mp hm with rfl | hm
      · exact himp_self hΔ'
      · exact .mp (imp_k (foldr_imp_isLC hΔ' hφ) hδ) (ih hΔ' hm)
  exact hfold Γ.reverse hrev (List.mem_reverse.mpr hmem)

theorem weaken {Γ₁ Γ₂ : List FormulaGe} {φ : FormulaGe}
    (hsub : ∀ ψ ∈ Γ₁, ψ ∈ Γ₂) (hΓ₂ : ∀ ψ ∈ Γ₂, ψ.IsLC) (h : TSoSGeCtx Γ₁ φ) :
    TSoSGeCtx Γ₂ φ := by
  induction Γ₁ generalizing φ with
  | nil => exact ofFOL hΓ₂ (toFOL h)
  | cons ψ Γ₁ ih =>
    exact mp (ih (fun χ hχ ↦ hsub χ (List.mem_cons_of_mem _ hχ)) (imp_intro h))
      (hyp hΓ₂ (hsub ψ List.mem_cons_self))

theorem and_intro {Γ : List FormulaGe} {φ ψ : FormulaGe}
    (h₁ : TSoSGeCtx Γ φ) (h₂ : TSoSGeCtx Γ ψ) : TSoSGeCtx Γ (φ.and ψ) :=
  mp (mp (ofFOL h₁.1 (.and_intro_imp h₁.2.1 h₂.2.1)) h₁) h₂

theorem and_left {Γ : List FormulaGe} {φ ψ : FormulaGe}
    (h : TSoSGeCtx Γ (φ.and ψ)) : TSoSGeCtx Γ φ :=
  mp (ofFOL h.1 (.and_left h.2.1.1 h.2.1.2)) h

theorem and_right {Γ : List FormulaGe} {φ ψ : FormulaGe}
    (h : TSoSGeCtx Γ (φ.and ψ)) : TSoSGeCtx Γ ψ :=
  mp (ofFOL h.1 (.and_right h.2.1.1 h.2.1.2)) h

theorem or_inl {Γ : List FormulaGe} {φ ψ : FormulaGe}
    (h : TSoSGeCtx Γ φ) (hψ : ψ.IsLC) : TSoSGeCtx Γ (φ.or ψ) :=
  mp (ofFOL h.1 (.or_inl h.2.1 hψ)) h

theorem or_inr {Γ : List FormulaGe} {φ ψ : FormulaGe}
    (hφ : φ.IsLC) (h : TSoSGeCtx Γ ψ) : TSoSGeCtx Γ (φ.or ψ) :=
  mp (ofFOL h.1 (.or_inr hφ h.2.1)) h

theorem or_elim {Γ : List FormulaGe} {φ ψ χ : FormulaGe}
    (hor : TSoSGeCtx Γ (φ.or ψ)) (h₁ : TSoSGeCtx (φ :: Γ) χ) (h₂ : TSoSGeCtx (ψ :: Γ) χ) :
    TSoSGeCtx Γ χ := by
  have hi₁ := imp_intro h₁
  have hi₂ := imp_intro h₂
  have hφ : φ.IsLC := hor.2.1.1
  have hψ : ψ.IsLC := hor.2.1.2
  have hχ : χ.IsLC := h₁.2.1
  let Z : FormulaGe := (φ.imp χ).imp ((ψ.imp χ).imp χ)
  have hφZ : TSoSGeProvable (φ.imp Z) := by
    let Δ₁ : List FormulaGe := [ψ.imp χ, φ.imp χ, φ]
    have hΔ₁ : ∀ ξ ∈ Δ₁, ξ.IsLC := by
      simp only [Δ₁, List.mem_cons, List.not_mem_nil, or_false]
      rintro ξ (rfl | rfl | rfl); exacts [⟨hψ, hχ⟩, ⟨hφ, hχ⟩, hφ]
    exact toFOL (imp_intro (imp_intro (imp_intro
      (mp (hyp (φ := φ.imp χ) hΔ₁ (List.mem_cons_of_mem _ List.mem_cons_self))
        (hyp (φ := φ) hΔ₁
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hψZ : TSoSGeProvable (ψ.imp Z) := by
    let Δ₂ : List FormulaGe := [ψ.imp χ, φ.imp χ, ψ]
    have hΔ₂ : ∀ ξ ∈ Δ₂, ξ.IsLC := by
      simp only [Δ₂, List.mem_cons, List.not_mem_nil, or_false]
      rintro ξ (rfl | rfl | rfl); exacts [⟨hψ, hχ⟩, ⟨hφ, hχ⟩, hψ]
    exact toFOL (imp_intro (imp_intro (imp_intro
      (mp (hyp (φ := ψ.imp χ) hΔ₂ List.mem_cons_self)
        (hyp (φ := ψ) hΔ₂
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have horZ : TSoSGeProvable ((φ.or ψ).imp Z) := .or_elim hφZ hψZ
  have hcomb : TSoSGeProvable ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ))) := by
    let Δ₃ : List FormulaGe := [φ.or ψ, ψ.imp χ, φ.imp χ]
    have hΔ₃ : ∀ ξ ∈ Δ₃, ξ.IsLC := by
      simp only [Δ₃, List.mem_cons, List.not_mem_nil, or_false]
      rintro ξ (rfl | rfl | rfl); exacts [⟨hφ, hψ⟩, ⟨hψ, hχ⟩, ⟨hφ, hχ⟩]
    have cZ : TSoSGeCtx Δ₃ Z :=
      mp (ofFOL hΔ₃ horZ) (hyp (φ := φ.or ψ) hΔ₃ List.mem_cons_self)
    have cχ : TSoSGeCtx Δ₃ χ :=
      mp (mp cZ (hyp (φ := φ.imp χ) hΔ₃
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (hyp (φ := ψ.imp χ) hΔ₃ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact toFOL (imp_intro (imp_intro (imp_intro cχ)))
  exact mp (mp (mp (ofFOL hor.1 hcomb) hi₁) hi₂) hor

theorem exfalso {Γ : List FormulaGe} {φ ψ : FormulaGe}
    (h₁ : TSoSGeCtx Γ φ) (h₂ : TSoSGeCtx Γ φ.not) (hψ : ψ.IsLC) : TSoSGeCtx Γ ψ :=
  mp (mp (ofFOL h₁.1 (.absurd_imp h₁.2.1 hψ)) h₁) h₂

theorem not_intro {Γ : List FormulaGe} {φ : FormulaGe}
    (h : TSoSGeCtx (φ :: Γ) .falsum) : TSoSGeCtx Γ φ.not := by
  have hφ : φ.IsLC := h.1 φ List.mem_cons_self
  have hΓ : ∀ ψ ∈ Γ, ψ.IsLC := (imp_intro h).1
  exact or_elim (ofFOL hΓ (.lem hφ))
    (hyp (List.forall_mem_cons.mpr ⟨hφ, hΓ⟩) List.mem_cons_self)
    (exfalso (ofFOL h.1 (.eqInd_refl IndTerm.zero_isLC)) h hφ)

theorem by_contra {Γ : List FormulaGe} {φ : FormulaGe}
    (h : TSoSGeCtx (φ.not :: Γ) .falsum) : TSoSGeCtx Γ φ := by
  have hφ : φ.IsLC := h.1 φ.not List.mem_cons_self
  have hΓ : ∀ ψ ∈ Γ, ψ.IsLC := (imp_intro h).1
  exact or_elim (ofFOL hΓ (.lem hφ))
    (exfalso (ofFOL h.1 (.eqInd_refl IndTerm.zero_isLC)) h hφ)
    (hyp (List.forall_mem_cons.mpr ⟨hφ, hΓ⟩) List.mem_cons_self)

private def ctxConj (Γ : List FormulaGe) : FormulaGe :=
  Γ.foldr FormulaGe.and .verum

private theorem ctxConj_isLC {Γ : List FormulaGe} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) :
    (ctxConj Γ).IsLC := by
  induction Γ with
  | nil => exact FormulaGe.verum_isLC
  | cons ψ Γ ih =>
    exact ⟨hΓ ψ List.mem_cons_self, ih fun χ hχ ↦ hΓ χ (List.mem_cons_of_mem _ hχ)⟩

private theorem ctxConj_freeIndVars_sub {Γ : List FormulaGe} {i' : ℕ}
    (hi' : ∀ ψ ∈ Γ, i' ∉ ψ.freeIndVars) : i' ∉ (ctxConj Γ).freeIndVars := by
  induction Γ with
  | nil => simp [ctxConj, FormulaGe.verum_eq_eqInd, IndTerm.zero_eq_const,
    IndTerm.const_eq_app, FormulaGe.freeIndVars_eqInd, IndTerm.freeIndVars_app]
  | cons ψ Γ ih =>
    intro hm
    rcases Finset.mem_union.mp hm with h₁ | h₂
    · exact hi' ψ List.mem_cons_self h₁
    · exact ih (fun χ hχ ↦ hi' χ (List.mem_cons_of_mem _ hχ)) h₂

private theorem ctx_to_conj_imp {Γ : List FormulaGe} {φ : FormulaGe}
    (h : TSoSGeCtx Γ φ) : TSoSGeProvable ((ctxConj Γ).imp φ) := by
  induction Γ generalizing φ with
  | nil =>
    exact toFOL (imp_intro (weaken (fun _ hm ↦ False.elim (List.not_mem_nil hm))
      (List.forall_mem_singleton.mpr FormulaGe.verum_isLC) h))
  | cons ψ Γ ih =>
    have hψ : ψ.IsLC := h.1 ψ List.mem_cons_self
    have hΓ : ∀ χ ∈ Γ, χ.IsLC := fun χ hχ ↦ h.1 χ (List.mem_cons_of_mem _ hχ)
    have himp := ih (imp_intro h)
    let C : FormulaGe := ψ.and (ctxConj Γ)
    have hC : C.IsLC := ⟨hψ, ctxConj_isLC hΓ⟩
    have hC_ctx : TSoSGeCtx [C] φ := by
      have hhyp : TSoSGeCtx [C] C := hyp (List.forall_mem_singleton.mpr hC) List.mem_cons_self
      exact mp (mp (ofFOL (List.forall_mem_singleton.mpr hC) himp) (and_right hhyp))
        (and_left hhyp)
    exact toFOL (imp_intro hC_ctx)

private theorem conj_of_ctx {Γ : List FormulaGe} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) :
    TSoSGeCtx Γ (ctxConj Γ) := by
  induction Γ with
  | nil => exact ofFOL (by simp) (.eqInd_refl IndTerm.zero_isLC)
  | cons ψ Γ ih =>
    have hΓ' : ∀ χ ∈ Γ, χ.IsLC := fun χ hχ ↦ hΓ χ (List.mem_cons_of_mem _ hχ)
    exact and_intro (hyp hΓ List.mem_cons_self)
      (weaken (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓ (ih hΓ'))

theorem forallInd_intro (v i' : ℕ) {Γ : List FormulaGe} {body : FormulaGe}
    (hb : body.IsLCAt 1 0) (hi'_Γ : ∀ ψ ∈ Γ, i' ∉ ψ.freeIndVars) (hi'_b : i' ∉ body.freeIndVars)
    (h : TSoSGeCtx Γ (body.openInd 0 (.fvar i'))) :
    TSoSGeCtx Γ (.forallInd v body) :=
  mp (ofFOL h.1 (.genInd v i' (ctxConj_isLC h.1) hb (ctxConj_freeIndVars_sub hi'_Γ) hi'_b
    (ctx_to_conj_imp h))) (conj_of_ctx h.1)

theorem forallInd_elim (v : ℕ) {Γ : List FormulaGe} {s : IndTerm} {body : FormulaGe}
    (hs : s.IsLC) (hb : body.IsLCAt 1 0) (h : TSoSGeCtx Γ (.forallInd v body)) :
    TSoSGeCtx Γ (body.openInd 0 s) :=
  mp (ofFOL h.1 (.forallInd_elim v hs hb)) h

theorem existsInd_intro (v : ℕ) {Γ : List FormulaGe} {s : IndTerm} {body : FormulaGe}
    (hs : s.IsLC) (hb : body.IsLCAt 1 0) (h : TSoSGeCtx Γ (body.openInd 0 s)) :
    TSoSGeCtx Γ (.existsInd v body) :=
  mp (ofFOL h.1 (.existsInd_intro v hs hb)) h

theorem existsInd_elim (v i' : ℕ) {Γ : List FormulaGe} {body ψ : FormulaGe}
    (hb : body.IsLCAt 1 0) (hi'_Γ : ∀ χ ∈ Γ, i' ∉ χ.freeIndVars)
    (hi'_b : i' ∉ body.freeIndVars) (hi'_ψ : i' ∉ ψ.freeIndVars)
    (hex : TSoSGeCtx Γ (.existsInd v body))
    (hstep : TSoSGeCtx (body.openInd 0 (.fvar i') :: Γ) ψ) :
    TSoSGeCtx Γ ψ := by
  have hΓ : ∀ χ ∈ Γ, χ.IsLC := hex.1
  have hψ : ψ.IsLC := hstep.2.1
  have hop : (body.openInd 0 (.fvar i')).IsLC := FormulaGe.openInd_isLCAt hb trivial
  let C := ctxConj Γ
  have hC : C.IsLC := ctxConj_isLC hΓ
  have h_open_imp : TSoSGeProvable ((body.openInd 0 (.fvar i')).imp (C.imp ψ)) := by
    have hc1 := ctx_to_conj_imp hstep
    let Δ : List FormulaGe := [C, body.openInd 0 (.fvar i')]
    have hΔ : ∀ ξ ∈ Δ, ξ.IsLC := by
      simp only [Δ, List.mem_cons, List.not_mem_nil, or_false]
      rintro ξ (rfl | rfl); exacts [hC, hop]
    have hboth : TSoSGeCtx Δ ((body.openInd 0 (.fvar i')).and C) :=
      and_intro (hyp hΔ (List.mem_cons_of_mem _ List.mem_cons_self)) (hyp hΔ List.mem_cons_self)
    exact toFOL (imp_intro (imp_intro (mp (ofFOL hΔ hc1) hboth)))
  have hi'_Cψ : i' ∉ (C.imp ψ).freeIndVars := by
    intro hm
    rcases Finset.mem_union.mp hm with h₁ | h₂
    · exact ctxConj_freeIndVars_sub hi'_Γ h₁
    · exact hi'_ψ h₂
  have hex_imp : TSoSGeProvable ((FormulaGe.existsInd v body).imp (C.imp ψ)) :=
    .existsInd_elim v i' hb ⟨hC, hψ⟩ hi'_Cψ hi'_b h_open_imp
  exact mp (mp (ofFOL hΓ hex_imp) hex) (conj_of_ctx hΓ)

/-- $\Phi_\ge$-induction combinator in `TSoSGeCtx`: from `Γ ⊢ body(0)` and
`body(i') :: Γ ⊢ body(i' + 1)` for fresh `i'`, deduce `Γ ⊢ body(s)`. -/
theorem ind_on (i' : ℕ) {Γ : List FormulaGe} {body : FormulaGe} {s : IndTerm}
    (hLC : body.IsLCAt 1 0) (hInd : body.IsIndSoS) (hs : s.IsLC)
    (hi'_Γ : ∀ ψ ∈ Γ, i' ∉ ψ.freeIndVars) (hi'_b : i' ∉ body.freeIndVars)
    (hbase : TSoSGeCtx Γ (body.openInd 0 .zero))
    (hstep : TSoSGeCtx (body.openInd 0 (.fvar i') :: Γ) (body.openInd 0 (.succ (.fvar i')))) :
    TSoSGeCtx Γ (body.openInd 0 s) := by
  have hstep_imp : TSoSGeCtx Γ ((FormulaGe.indStepBody i' body).openInd 0 (.fvar i')) := by
    rw [FormulaGe.openInd_indStepBody hLC hi'_b (u := .fvar i') trivial]
    exact imp_intro hstep
  have hi'_sb : i' ∉ (FormulaGe.indStepBody i' body).freeIndVars := by
    intro hm
    exact (Finset.mem_erase.mp (FormulaGe.freeIndVars_closeInd_subset _ 0 i' hm)).1 rfl
  have hall_step : TSoSGeCtx Γ (.forallInd 0 (FormulaGe.indStepBody i' body)) :=
    forallInd_intro 0 i' (FormulaGe.indStepBody_isLCAt i' hLC) hi'_Γ hi'_sb hstep_imp
  have hax : TSoSGeCtx Γ
      (((body.openInd 0 .zero).and (.forallInd 0 (FormulaGe.indStepBody i' body))).imp
        (.forallInd 0 body)) :=
    ofFOL hbase.1 (.ax (.induction 0 0 i' hLC hInd hi'_b))
  exact forallInd_elim 0 hs hLC (mp hax (and_intro hbase hall_step))

end TSoSGeCtx

theorem freshVarOfFinset_notMem_geCtx (Γ : List FormulaGe) (extra : Finset ℕ) :
    let allVars := extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅
    let v := freshVarOfFinset allVars
    v ∉ extra ∧ ∀ χ ∈ Γ, v ∉ χ.freeIndVars := by
  intro allVars v
  have hv : v ∉ allVars := freshVarOfFinset_notMem allVars
  refine ⟨fun h ↦ hv (Finset.mem_union_left _ h), ?_⟩
  have hmem_fold : ∀ (Δ : List FormulaGe) (χ : FormulaGe), χ ∈ Δ →
      χ.freeIndVars ⊆ Δ.foldr (fun ξ acc ↦ ξ.freeIndVars ∪ acc) ∅ := by
    intro Δ; induction Δ with
    | nil => simp
    | cons ξ Δ ih =>
      intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact Finset.subset_union_left
      · exact (ih χ hχ).trans Finset.subset_union_right
  intro χ hχ hm
  exact hv (Finset.mem_union_right _ (hmem_fold Γ χ hχ hm))

/-! ### 4. Ordered-Ring & Pure-Index Lemmas in `TSoSGeCtx` -/

theorem tsosGeCtx_of_pureIndex_valid {Γ : List FormulaGe} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {φ : FormulaGe} (hLC : φ.IsLC) (hpure : φ.isPureIndex = true) (hfr : φ.freeRingVars = ∅)
    (hvalid : ∀ (A : ℕ → ℝ) (α : Assignment ℝ), SatisfiesStdGe A α φ) :
    TSoSGeCtx Γ φ := by
  -- Close all free index variables of `φ` into a `TrueInBackgroundGe` sentence, then instantiate:
  let vs : List ℕ := φ.freeIndVars.toList
  have hrec : ∀ (l : List ℕ) (ψ : FormulaGe),
      ψ.IsLC → ψ.isPureIndex = true → ψ.freeRingVars = ∅ →
      (∀ v ∈ ψ.freeIndVars, v ∈ l) →
      (∀ (A : ℕ → ℝ) (α : Assignment ℝ), SatisfiesStdGe A α ψ) →
      TSoSGeCtx Γ ψ := by
    intro l
    induction l with
    | nil =>
      intro ψ hψ_lc hψ_p hψ_fr hψ_sub hψ_val
      have hfi_emp : ψ.freeIndVars = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ List.not_mem_nil (hψ_sub v hv)
      exact TSoSGeCtx.ofFOL hΓ (.ax (.background ⟨hψ_lc, hψ_p, hfi_emp, hψ_fr, hψ_val⟩))
    | cons v l ih =>
      intro ψ hψ_lc hψ_p hψ_fr hψ_sub hψ_val
      let closed : FormulaGe := .mkForallInd v ψ
      have hc_lc : closed.IsLC := FormulaGe.closeInd_isLCAt v hψ_lc
      have hc_p : closed.isPureIndex = true := by
        simpa [closed, FormulaGe.mkForallInd_eq_forallInd, FormulaGe.isPureIndex_eqInd,
          FormulaGe.isPureIndex_eqRing, FormulaGe.isPureIndex_geRing, FormulaGe.isPureIndex_not,
          FormulaGe.isPureIndex_or, FormulaGe.isPureIndex_and, FormulaGe.isPureIndex_forallInd,
          FormulaGe.isPureIndex_existsInd, FormulaGe.isPureIndex_forallRing,
          FormulaGe.isPureIndex_existsRing] using hψ_p
      have hc_fr : closed.freeRingVars = ∅ := by
        simpa [closed, FormulaGe.mkForallInd_eq_forallInd, FormulaGe.freeRingVars_eqInd,
          FormulaGe.freeRingVars_eqRing, FormulaGe.freeRingVars_geRing,
          FormulaGe.freeRingVars_not, FormulaGe.freeRingVars_or, FormulaGe.freeRingVars_and,
          FormulaGe.freeRingVars_forallInd, FormulaGe.freeRingVars_existsInd,
          FormulaGe.freeRingVars_forallRing, FormulaGe.freeRingVars_existsRing] using hψ_fr
      have hc_sub : ∀ w ∈ closed.freeIndVars, w ∈ l := by
        intro w hw
        have hw' := FormulaGe.freeIndVars_closeInd_subset ψ 0 v hw
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hw'
        rcases List.mem_cons.mp (hψ_sub w hm) with rfl | hmem
        · exact False.elim (hne rfl)
        · exact hmem
      have hc_val : ∀ (A : ℕ → ℝ) (α : Assignment ℝ), SatisfiesStdGe A α closed := by
        intro A α m
        exact (satisfiesGeAt_closeInd A α [] [] v m hψ_lc).mpr (hψ_val A (α.updateInd v m))
      have hclosed_ctx := ih closed hc_lc hc_p hc_fr hc_sub hc_val
      have helim := TSoSGeCtx.forallInd_elim v (s := .fvar v) trivial
        (FormulaGe.closeInd_isLCAt v hψ_lc) hclosed_ctx
      have hop : (ψ.closeInd 0 v).openInd 0 (.fvar v) = ψ := by
        rw [FormulaGe.openInd_closeInd hψ_lc v (.fvar v), FormulaGe.substInd_eq_psubst,
          Function.update_eq_self, FormulaGe.psubst_id]
      rwa [hop] at helim
  exact hrec vs φ hLC hpure hfr (fun v hv ↦ Finset.mem_toList.mpr hv) hvalid

theorem tsosGe_eqRing_symm {Γ : List FormulaGe} {t₁ t₂ : RingTerm ℝ}
    (h : TSoSGeCtx Γ (.eqRing t₁ t₂)) : TSoSGeCtx Γ (.eqRing t₂ t₁) :=
  TSoSGeCtx.mp (TSoSGeCtx.ofFOL h.1 (.eqRing_symm h.2.1.1 h.2.1.2)) h

theorem tsosGe_eqRing_trans {Γ : List FormulaGe} {t₁ t₂ t₃ : RingTerm ℝ}
    (h₁ : TSoSGeCtx Γ (.eqRing t₁ t₂)) (h₂ : TSoSGeCtx Γ (.eqRing t₂ t₃)) :
    TSoSGeCtx Γ (.eqRing t₁ t₃) :=
  TSoSGeCtx.mp (TSoSGeCtx.ofFOL h₁.1 (.eqRing_trans h₁.2.1.1 h₁.2.1.2 h₂.2.1.2))
    (TSoSGeCtx.and_intro h₁ h₂)

theorem tsosGe_ge_refl {Γ : List FormulaGe} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) {t : RingTerm ℝ}
    (ht : t.IsLC) : TSoSGeCtx Γ (.geRing t t) :=
  TSoSGeCtx.ofFOL hΓ (.ax (.ge_refl ht))

theorem tsosGe_ge_trans {Γ : List FormulaGe} {t₁ t₂ t₃ : RingTerm ℝ}
    (h₁ : TSoSGeCtx Γ (.geRing t₁ t₂)) (h₂ : TSoSGeCtx Γ (.geRing t₂ t₃)) :
    TSoSGeCtx Γ (.geRing t₁ t₃) :=
  TSoSGeCtx.mp (TSoSGeCtx.ofFOL h₁.1 (.ax (.ge_trans h₁.2.1.1 h₁.2.1.2 h₂.2.1.2)))
    (TSoSGeCtx.and_intro h₁ h₂)

theorem tsosGe_ge_antisymm {Γ : List FormulaGe} {t₁ t₂ : RingTerm ℝ}
    (h₁ : TSoSGeCtx Γ (.geRing t₁ t₂)) (h₂ : TSoSGeCtx Γ (.geRing t₂ t₁)) :
    TSoSGeCtx Γ (.eqRing t₁ t₂) :=
  TSoSGeCtx.mp (TSoSGeCtx.ofFOL h₁.1 (.ax (.ge_antisymm h₁.2.1.1 h₁.2.1.2)))
    (TSoSGeCtx.and_intro h₁ h₂)

theorem tsosGe_congr_ge {Γ : List FormulaGe} {t₁ t₁' t₂ t₂' : RingTerm ℝ}
    (he₁ : TSoSGeCtx Γ (.eqRing t₁ t₁')) (he₂ : TSoSGeCtx Γ (.eqRing t₂ t₂'))
    (hge : TSoSGeCtx Γ (.geRing t₁ t₂)) : TSoSGeCtx Γ (.geRing t₁' t₂') :=
  TSoSGeCtx.mp (TSoSGeCtx.ofFOL he₁.1
    (.congr_geRing he₁.2.1.1 he₁.2.1.2 he₂.2.1.1 he₂.2.1.2))
    (TSoSGeCtx.and_intro (TSoSGeCtx.and_intro he₁ he₂) hge)

theorem tsosGe_ge_of_eq {Γ : List FormulaGe} {t₁ t₂ : RingTerm ℝ}
    (h : TSoSGeCtx Γ (.eqRing t₁ t₂)) : TSoSGeCtx Γ (.geRing t₁ t₂) :=
  tsosGe_congr_ge
    (TSoSGeCtx.ofFOL h.1 (.eqRing_refl h.2.1.1)) h (tsosGe_ge_refl h.1 h.2.1.1)

theorem tsosGe_add_ge_add {Γ : List FormulaGe} {a b c d : RingTerm ℝ}
    (hab : TSoSGeCtx Γ (.geRing a b)) (hcd : TSoSGeCtx Γ (.geRing c d)) :
    TSoSGeCtx Γ (.geRing (.add a c) (.add b d)) := by
  have hΓ := hab.1
  have ha := hab.2.1.1; have hb := hab.2.1.2; have hc := hcd.2.1.1; have hd := hcd.2.1.2
  have s1 : TSoSGeCtx Γ (.geRing (.add a c) (.add b c)) :=
    TSoSGeCtx.mp (TSoSGeCtx.ofFOL hΓ (.ax (.ge_add_right ha hb hc))) hab
  have s2_raw : TSoSGeCtx Γ (.geRing (.add c b) (.add d b)) :=
    TSoSGeCtx.mp (TSoSGeCtx.ofFOL hΓ (.ax (.ge_add_right hc hd hb))) hcd
  have hcomm1 : TSoSGeCtx Γ (.eqRing (.add c b) (.add b c)) :=
    TSoSGeCtx.weaken (by simp) hΓ ((tpc_add_comm (Γ := []) (by simp) hc hb).toTSoSGeCtx)
  have hcomm2 : TSoSGeCtx Γ (.eqRing (.add d b) (.add b d)) :=
    TSoSGeCtx.weaken (by simp) hΓ ((tpc_add_comm (Γ := []) (by simp) hd hb).toTSoSGeCtx)
  exact tsosGe_ge_trans s1 (tsosGe_congr_ge hcomm1 hcomm2 s2_raw)

theorem tsosGe_one_ge_zero {Γ : List FormulaGe} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) :
    TSoSGeCtx Γ (.geRing (.one ℝ) (.zero ℝ)) :=
  tsosGeCtx_of_pureIndex_valid hΓ ⟨RingTerm.one_isLC ℝ, RingTerm.zero_isLC ℝ⟩ rfl rfl fun _ _ ↦ by
    simp [satisfiesStdGe_eq_at_nil, satisfiesGeAt_geRing, evalAlgRingAt_app,
      RingTerm.one_eq_const, RingTerm.zero_eq_const, RingTerm.const_eq_app]

theorem tsosGe_not_zero_ge_one {Γ : List FormulaGe} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) :
    TSoSGeCtx Γ ((FormulaGe.geRing (.zero ℝ) (.one ℝ)).not) :=
  tsosGeCtx_of_pureIndex_valid hΓ ⟨RingTerm.zero_isLC ℝ, RingTerm.one_isLC ℝ⟩ rfl rfl fun _ _ ↦ by
    simp [satisfiesStdGe_eq_at_nil, satisfiesGeAt_geRing, satisfiesGeAt_not,
      evalAlgRingAt_app, RingTerm.one_eq_const, RingTerm.zero_eq_const, RingTerm.const_eq_app]

/-- Provability of `X(s) = 0 ∨ X(s) = 1` in `TSoSCtx Γ` from the Boolean and integral-domain
axioms (`BA-SoS-full-version.tex:3210-3211`, `3245`). -/
theorem tsos_oracle_zero_or_one {Γ : List (Formula ℝ)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {s : IndTerm} (hs : s.IsLC) :
    TSoSCtx Γ ((Formula.eqRing (.oracle s) (.zero ℝ)).or
      (Formula.eqRing (.oracle s) (.one ℝ))) := by
  have hAx : ∀ χ, TSoSAxiomNoRingQ χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let xs : RingTerm ℝ := .oracle s
  have hxs : xs.IsLC := hs
  have h1 : (RingTerm.one ℝ).IsLC := RingTerm.one_isLC ℝ
  have h0 : (RingTerm.zero ℝ).IsLC := RingTerm.zero_isLC ℝ
  have hbool : TSoSCtx Γ (.eqRing (.mul xs (.sub (.one ℝ) xs)) (.zero ℝ)) :=
    CtxNoRingQ.ofFOL hAx hΓ (.ax (.boolean hs))
  have hdom : TSoSCtx Γ ((Formula.eqRing (.mul xs (.sub (.one ℝ) xs)) (.zero ℝ)).imp
      ((Formula.eqRing xs (.zero ℝ)).or (Formula.eqRing (.sub (.one ℝ) xs) (.zero ℝ)))) :=
    CtxNoRingQ.ofFOL hAx hΓ (.ax (.tpc (.domain hxs ⟨h1, hxs⟩)))
  have hor := CtxNoRingQ.mp hAx hdom hbool
  refine CtxNoRingQ.or_elim hAx hor
    (CtxNoRingQ.or_inl hAx
      (CtxNoRingQ.hyp (List.forall_mem_cons.mpr ⟨⟨hxs, h0⟩, hΓ⟩) List.mem_cons_self) ⟨hxs, h1⟩) ?_
  let Δ := (Formula.eqRing (.sub (.one ℝ) xs) (.zero ℝ)) :: Γ
  have hΔ : ∀ ψ ∈ Δ, ψ.IsLC := List.forall_mem_cons.mpr ⟨⟨⟨h1, hxs⟩, h0⟩, hΓ⟩
  have hsub0 : TSoSCtx Δ (.eqRing (.sub (.one ℝ) xs) (.zero ℝ)) :=
    CtxNoRingQ.hyp hΔ List.mem_cons_self
  -- `(1 - xs) + xs = 1` in `TPCCtx ℝ Δ`:
  have hid : TPCCtx ℝ Δ (.eqRing (.add (.sub (.one ℝ) xs) xs) (.one ℝ)) :=
    tpc_eqRing_trans (tpc_basic hΔ (.add_assoc h1 hxs hxs))
      (tpc_eqRing_trans
        (tpc_congr_add (tpc_eqRing_refl hΔ h1)
          (tpc_eqRing_trans (tpc_add_comm hΔ (a := .neg xs) hxs hxs) (tpc_basic hΔ (.add_neg hxs))))
        (tpc_add_zero hΔ h1))
  have hxs_eq_1 : TSoSCtx Δ (.eqRing xs (.one ℝ)) :=
    tsos_eqRing_trans
      (tpc_eqRing_symm (tpc_zero_add hΔ hxs)).toTSoSCtx
      (tsos_eqRing_trans
        (tsos_congr_add (tsos_eqRing_symm hsub0) (tpc_eqRing_refl hΔ hxs).toTSoSCtx)
        hid.toTSoSCtx)
  exact CtxNoRingQ.or_inr hAx ⟨hxs, h0⟩ hxs_eq_1

/-- Nonnegativity of bounded sums of nonnegative terms in `TSoSGeCtx`, proved by
$\Phi_\ge$-induction on the upper bound `s_m`. -/
theorem tsosGe_bigSum_nonneg {Γ : List FormulaGe} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {s_m : IndTerm} {body : RingTerm ℝ} (hm : s_m.IsLC) (hb : body.IsLCAt 1 0)
    (avoid : Finset ℕ)
    (hnonneg : ∀ r : ℕ, r ∉ avoid → TSoSGeCtx Γ (.geRing (body.openInd 0 (.fvar r)) (.zero ℝ))) :
    TSoSGeCtx Γ (.geRing (.bigSum 0 s_m body) (.zero ℝ)) := by
  let indBody : FormulaGe := .geRing (.bigSum 0 (.bvar 0) body) (.zero ℝ)
  have hb2 : body.IsLCAt 2 0 := hb.isLCAt_mono (Nat.le_succ 1) le_rfl
  have hind_lc : indBody.IsLCAt 1 0 := ⟨⟨Nat.zero_lt_one, hb2⟩, RingTerm.const_isLCAt 0 1 0⟩
  have hind_sos : indBody.IsIndSoS := .geRing _ _
  let extra := avoid ∪ s_m.freeIndVars ∪ body.freeIndVars
  let r := freshVarOfFinset (extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hr_ex, hr_Γ⟩ := freshVarOfFinset_notMem_geCtx Γ extra
  have hr_av : r ∉ avoid :=
    fun h ↦ hr_ex (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hr_b : r ∉ body.freeIndVars := fun h ↦ hr_ex (Finset.mem_union_right _ h)
  have hr_ind : r ∉ indBody.freeIndVars := by
    simp [indBody, FormulaGe.freeIndVars_geRing, RingTerm.freeIndVars_bigSum,
      IndTerm.freeIndVars_bvar, hr_b]
  have hop : ∀ u : IndTerm, indBody.openInd 0 u = .geRing (.bigSum 0 u body) (.zero ℝ) := by
    intro u
    simp only [indBody, FormulaGe.openInd_geRing, RingTerm.openInd_bigSum,
      IndTerm.openInd_bvar, ↓reduceIte, RingTerm.openInd_of_isLCAt hb le_rfl u,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC ℝ) le_rfl u]
  have hbase : TSoSGeCtx Γ (indBody.openInd 0 .zero) := by
    rw [hop]
    exact tsosGe_ge_of_eq
      (TSoSGeCtx.weaken (by simp) hΓ ((tpc_basic (Γ :=
        []) (by simp) (.bigSum_zero 0 hb)).toTSoSGeCtx))
  have hstep : TSoSGeCtx (indBody.openInd 0 (.fvar r) :: Γ)
      (indBody.openInd 0 (.succ (.fvar r))) := by
    rw [hop (.fvar r), hop (.succ (.fvar r))]
    let Δ := (FormulaGe.geRing (.bigSum 0 (.fvar r) body) (.zero ℝ)) :: Γ
    have hΔ : ∀ ψ ∈ Δ, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨⟨⟨trivial, hb⟩, RingTerm.zero_isLC ℝ⟩, hΓ⟩
    have hih : TSoSGeCtx Δ (.geRing (.bigSum 0 (.fvar r) body) (.zero ℝ)) :=
      TSoSGeCtx.hyp hΔ List.mem_cons_self
    have hterm : TSoSGeCtx Δ (.geRing (body.openInd 0 (.fvar r)) (.zero ℝ)) :=
      TSoSGeCtx.weaken (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΔ (hnonneg r hr_av)
    have hsucc_eq : TSoSGeCtx Δ
        (.eqRing (.bigSum 0 (.succ (.fvar r)) body)
          (.add (.bigSum 0 (.fvar r) body) (body.openInd 0 (.fvar r)))) :=
      TSoSGeCtx.weaken (by simp) hΔ
        ((tpc_basic (Γ := []) (by simp) (.bigSum_succ 0 (s := .fvar r) trivial hb)).toTSoSGeCtx)
    have h00 : TSoSGeCtx Δ (.eqRing (.add (.zero ℝ) (.zero ℝ)) (.zero ℝ)) :=
      TSoSGeCtx.weaken (by simp) hΔ
        ((tpc_add_zero (Γ := []) (by simp) (RingTerm.zero_isLC ℝ)).toTSoSGeCtx)
    exact tsosGe_congr_ge (tsosGe_eqRing_symm hsucc_eq) h00 (tsosGe_add_ge_add hih hterm)
  have hres := TSoSGeCtx.ind_on r hind_lc hind_sos hm hr_Γ hr_ind hbase hstep
  rwa [hop s_m] at hres

/-- A bounded sum of nonnegative terms dominates any term at an in-range index `s_q < s_m`, proved
by $\Phi_\ge$-induction on `s_m`. -/
theorem tsosGe_bigSum_ge_term {Γ : List FormulaGe} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {s_q s_m : IndTerm} {body : RingTerm ℝ} (hq : s_q.IsLC) (hm : s_m.IsLC) (hb : body.IsLCAt 1 0)
    (avoid : Finset ℕ)
    (hnonneg : ∀ r : ℕ, r ∉ avoid → TSoSGeCtx Γ (.geRing (body.openInd 0 (.fvar r)) (.zero ℝ)))
    (hlt : TSoSGeCtx Γ (.ltInd s_q s_m)) :
    TSoSGeCtx Γ (.geRing (.bigSum 0 s_m body) (body.openInd 0 s_q)) := by
  let bodyQ := body.openInd 0 s_q
  have hbQ_lc : bodyQ.IsLC := hb.openInd_isLCAt hq
  let indBody : FormulaGe :=
    (FormulaGe.ltInd s_q (.bvar 0)).imp (.geRing (.bigSum 0 (.bvar 0) body) bodyQ)
  have hsq_1 : s_q.IsLCAt 1 := hq.isLCAt_mono (Nat.zero_le 1)
  have hb2 : body.IsLCAt 2 0 := hb.isLCAt_mono (Nat.le_succ 1) le_rfl
  have hind_lc : indBody.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ hsq_1 Nat.zero_lt_one, IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨Nat.zero_lt_one, hb2⟩, hbQ_lc.isLCAt_mono (Nat.zero_le 1) le_rfl⟩⟩
  have hind_sos : indBody.IsIndSoS := .or (.pure rfl) (.geRing _ _)
  let extra := avoid ∪ s_q.freeIndVars ∪ s_m.freeIndVars ∪ body.freeIndVars ∪ bodyQ.freeIndVars
  let r := freshVarOfFinset (extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hr_ex, hr_Γ⟩ := freshVarOfFinset_notMem_geCtx Γ extra
  have hr_av : r ∉ avoid :=
    fun h ↦ hr_ex (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
  have hr_q : r ∉ s_q.freeIndVars :=
    fun h ↦ hr_ex (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
  have hr_b : r ∉ body.freeIndVars :=
    fun h ↦ hr_ex (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hr_bQ : r ∉ bodyQ.freeIndVars := fun h ↦ hr_ex (Finset.mem_union_right _ h)
  have hr_ind : r ∉ indBody.freeIndVars := by
    simp [indBody, FormulaGe.imp_eq_not_or, FormulaGe.ltInd_eq_eqInd,
      IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
      IndTerm.const_eq_app, FormulaGe.freeIndVars_eqInd, FormulaGe.freeIndVars_geRing,
      FormulaGe.freeIndVars_not, FormulaGe.freeIndVars_or, RingTerm.freeIndVars_bigSum,
      IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app, hr_q, hr_b, hr_bQ]
  have hop_lt : ∀ u : IndTerm, (FormulaGe.ltInd s_q (.bvar 0)).openInd 0 u = .ltInd s_q u := by
    intro u
    dsimp only [FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
      FormulaGe.openInd_eqInd, FormulaGe.openInd_eqRing, FormulaGe.openInd_geRing,
      FormulaGe.openInd_not, FormulaGe.openInd_or, FormulaGe.openInd_and,
      FormulaGe.openInd_forallInd, FormulaGe.openInd_existsInd, FormulaGe.openInd_forallRing,
      FormulaGe.openInd_existsRing, IndTerm.openInd_fvar, IndTerm.openInd_bvar,
      IndTerm.openInd_app]
    rw [IndTerm.openInd_of_isLCAt IndTerm.one_isLC le_rfl u]
    congr 1; congr 1; funext j
    by_cases hj : j.val = 0
    · simp [hj, hq.openInd_of_isLCAt le_rfl u]
    · simp [hj, IndTerm.openInd_bvar]
  have hop : ∀ u : IndTerm, indBody.openInd 0 u =
      (FormulaGe.ltInd s_q u).imp (.geRing (.bigSum 0 u body) bodyQ) := by
    intro u
    change ((FormulaGe.ltInd s_q (.bvar 0)).openInd 0 u).not.or _ = _
    rw [hop_lt u]
    simp only [FormulaGe.imp_eq_not_or, FormulaGe.openInd_geRing, RingTerm.openInd_bigSum,
      IndTerm.openInd_bvar, ↓reduceIte, RingTerm.openInd_of_isLCAt hb le_rfl u,
      RingTerm.openInd_of_isLCAt hbQ_lc le_rfl u]
  have hbase : TSoSGeCtx Γ (indBody.openInd 0 .zero) := by
    rw [hop .zero]
    have hnlt0 : TSoSGeCtx Γ ((FormulaGe.ltInd s_q .zero).not) :=
      tsosGeCtx_of_pureIndex_valid hΓ (FormulaGe.ltInd_isLC hq IndTerm.zero_isLC) rfl rfl
        fun _ _ ↦ by
          simp [FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
            IndTerm.zero_eq_const, IndTerm.one_eq_const, IndTerm.const_eq_app,
            satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd, satisfiesGeAt_not,
            evalIndTermAt_app]
    exact TSoSGeCtx.or_inl hnlt0 ⟨⟨IndTerm.zero_isLC, hb⟩, hbQ_lc⟩
  have hstep : TSoSGeCtx (indBody.openInd 0 (.fvar r) :: Γ)
      (indBody.openInd 0 (.succ (.fvar r))) := by
    rw [hop (.fvar r), hop (.succ (.fvar r))]
    let Δ := ((FormulaGe.ltInd s_q (.succ (.fvar r))) ::
      ((FormulaGe.ltInd s_q (.fvar r)).imp (.geRing (.bigSum 0 (.fvar r) body) bodyQ)) :: Γ)
    have hΔ : ∀ ψ ∈ Δ, ψ.IsLC := List.forall_mem_cons.mpr
      ⟨FormulaGe.ltInd_isLC hq (IndTerm.succ_isLC trivial),
        List.forall_mem_cons.mpr ⟨⟨FormulaGe.ltInd_isLC hq trivial, ⟨⟨trivial, hb⟩, hbQ_lc⟩⟩, hΓ⟩⟩
    refine TSoSGeCtx.imp_intro ?_
    have hlt_succ : TSoSGeCtx Δ (.ltInd s_q (.succ (.fvar r))) :=
      TSoSGeCtx.hyp hΔ List.mem_cons_self
    have hsplit : TSoSGeCtx Δ
        ((FormulaGe.ltInd s_q (.succ (.fvar r))).imp
          ((FormulaGe.ltInd s_q (.fvar r)).or (.eqInd s_q (.fvar r)))) :=
      tsosGeCtx_of_pureIndex_valid hΔ
        ⟨FormulaGe.ltInd_isLC hq (IndTerm.succ_isLC trivial),
          ⟨FormulaGe.ltInd_isLC hq trivial, ⟨hq, trivial⟩⟩⟩
        rfl rfl fun _ α ↦ by
          simp only [FormulaGe.imp_eq_not_or, FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
            IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
            IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesStdGe_eq_at_nil,
            satisfiesGeAt_eqInd, satisfiesGeAt_not, satisfiesGeAt_or, evalIndTermAt_fvar,
            evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
          refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
          have hs := Decidable.not_not.mp h
          have hlt' : evalIndTermAt α.ind [] s_q < α.ind r + 1 := by
            by_contra hge; rw [ite_eq_right hge] at hs; exact Nat.zero_ne_one hs
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt') with h1 | h2
          · exact Or.inl (ite_eq_left h1)
          · exact Or.inr h2
    have hsucc_eq : TSoSGeCtx Δ
        (.eqRing (.bigSum 0 (.succ (.fvar r)) body)
          (.add (.bigSum 0 (.fvar r) body) (body.openInd 0 (.fvar r)))) :=
      TSoSGeCtx.weaken (by simp) hΔ
        ((tpc_basic (Γ := []) (by simp) (.bigSum_succ 0 (s := .fvar r) trivial hb)).toTSoSGeCtx)
    refine TSoSGeCtx.or_elim (TSoSGeCtx.mp hsplit hlt_succ) ?_ ?_
    · let Δ1 := (FormulaGe.ltInd s_q (.fvar r)) :: Δ
      have hΔ1 : ∀ ψ ∈ Δ1, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨FormulaGe.ltInd_isLC hq trivial, hΔ⟩
      have hih_imp : TSoSGeCtx Δ1
          ((FormulaGe.ltInd s_q (.fvar r)).imp (.geRing (.bigSum 0 (.fvar r) body) bodyQ)) :=
        TSoSGeCtx.hyp hΔ1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hih := TSoSGeCtx.mp hih_imp (TSoSGeCtx.hyp hΔ1 List.mem_cons_self)
      have hterm := TSoSGeCtx.weaken
        (fun _ hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
        hΔ1 (hnonneg r hr_av)
      have hadd0 : TSoSGeCtx Δ1 (.eqRing (.add bodyQ (.zero ℝ)) bodyQ) :=
        TSoSGeCtx.weaken (by simp) hΔ1 ((tpc_add_zero (Γ := []) (by simp) hbQ_lc).toTSoSGeCtx)
      exact tsosGe_congr_ge
        (tsosGe_eqRing_symm (TSoSGeCtx.weaken (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΔ1 hsucc_eq))
        hadd0 (tsosGe_add_ge_add hih hterm)
    · let Δ2 := (FormulaGe.eqInd s_q (.fvar r)) :: Δ
      have hΔ2 : ∀ ψ ∈ Δ2, ψ.IsLC := List.forall_mem_cons.mpr ⟨⟨hq, trivial⟩, hΔ⟩
      have hsum_nn : TSoSGeCtx Δ2 (.geRing (.bigSum 0 (.fvar r) body) (.zero ℝ)) :=
        TSoSGeCtx.weaken
          (fun _ hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
          hΔ2 (tsosGe_bigSum_nonneg hΓ (s_m := .fvar r) trivial hb avoid hnonneg)
      -- Congruence `s_q = r ⊢ body(r) = body(s_q)` in `TPCCtx ℝ`:
      have heq_open_tpc : TPCCtx ℝ [Formula.eqInd s_q (.fvar r)]
          (.eqRing (body.openInd 0 (.fvar r)) bodyQ) := by
        have heq_sym : TPCCtx ℝ [Formula.eqInd s_q (.fvar r)] (.eqInd (.fvar r) s_q) :=
          CtxNoRingQ.mp (fun _ ha ↦ ha.isLC)
            (CtxNoRingQ.ofFOL (fun _ ha ↦ ha.isLC) (List.forall_mem_singleton.mpr ⟨hq, trivial⟩)
              (.eqInd_symm hq trivial))
            (CtxNoRingQ.hyp (List.forall_mem_singleton.mpr ⟨hq, trivial⟩) List.mem_cons_self)
        exact eqInd_subst_ringTerm heq_sym hb
      have heq_open : TSoSGeCtx Δ2 (.eqRing (body.openInd 0 (.fvar r)) bodyQ) :=
        TSoSGeCtx.weaken
          (fun _ hm ↦ by rw [List.mem_singleton.mp hm]; exact List.mem_cons_self)
          hΔ2 heq_open_tpc.toTSoSGeCtx
      have h0add : TSoSGeCtx Δ2 (.eqRing (.add (.zero ℝ) bodyQ) bodyQ) :=
        TSoSGeCtx.weaken (by simp) hΔ2 ((tpc_zero_add (Γ := []) (by simp) hbQ_lc).toTSoSGeCtx)
      exact tsosGe_congr_ge
        (tsosGe_eqRing_symm (TSoSGeCtx.weaken (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΔ2 hsucc_eq))
        h0add (tsosGe_add_ge_add hsum_nn (tsosGe_ge_of_eq heq_open))
  have hres := TSoSGeCtx.ind_on r hind_lc hind_sos hm hr_Γ hr_ind hbase hstep
  rw [hop s_m] at hres
  exact TSoSGeCtx.mp hres hlt

end Papers.arxiv_2105_07531
