module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioana Leustean, Bogdan Macovei, "DELP:
   Dynamic Epistemic Logic for Security Protocols", arXiv:2109.05599,
   https://arxiv.org/abs/2109.05599. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05599.Semantics

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Zorn

/-!
# Soundness and Finite-Model Completeness of Repaired Star-Free DELP

Whereas `Temporal.lean` proves that the paper's temporal-model equivalence (Theorem 2,
`main.tex:602-610`) cannot hold for any satisfaction relation on `ET(M)`, this module establishes
the genuine **soundness and finite-model completeness** sought at `main.tex:611` for the repaired
star-free DELP deductive system (`DelpHilbert`, combining the S5 and star-free PDL axioms of
Section 3.1.3 with the repaired action-to-knowledge axioms `[send_a]φ → K_a φ`,
`[recv_a]φ → K_a φ` matching Section 4.2 `knowsendf`/`knowreceivef`) with respect to finite S5
`RepairedDelpModel`s (`~_a ⊆ V(send_a)` and `~_a ⊆ V(recv_a)`).

The completeness proof uses Zorn's lemma (Lindenbaum extension to maximal consistent sets),
a generic normal-modality existence lemma, and a finite S5-and-inclusion-preserving filtration
transported onto `Fin n`.

## Main definitions

- `Papers.arxiv_2109_05599.DelpHilbert`: star-free DELP Hilbert calculus (`main.tex:482-495`,
  `701-702`).
- `Papers.arxiv_2109_05599.HilbertDerives`: syntactic derivability from a formula set `Γ`.
- `Papers.arxiv_2109_05599.HilbertConsistent`: syntactic consistency of a formula set.

## Main results

- `Papers.arxiv_2109_05599.delpHilbert_action_mesg_know`: derivation of the specific DELP axiom
  `[send_a]@m ∨ [recv_a]@m → K_a @m` (`main.tex:494`) in `DelpHilbert`.
- `Papers.arxiv_2109_05599.delpHilbert_progAnd`: derivation of `[α](φ ∧ ψ) ↔ [α]φ ∧ [α]ψ`
  (`main.tex:488`).
- `Papers.arxiv_2109_05599.delpHilbert_sound`: soundness of `DelpHilbert` over all
  `RepairedDelpModel`s.
- `Papers.arxiv_2109_05599.delpHilbert_complete_fin`: finite-model completeness of `DelpHilbert`
  over `Fin n` `RepairedDelpModel`s for every star-free formula.
- `Papers.arxiv_2109_05599.delpHilbert_sound_and_complete`: combined soundness and finite-model
  completeness biconditional.
-/

public section

namespace Papers.arxiv_2109_05599

universe u v w

/-- Hilbert deductive system for star-free DELP (`main.tex:482-495` and `701-702`): classical
propositional logic (Łukasiewicz basis), S5 epistemic axioms (`K`, `T`, `4`, `5`), star-free PDL
axioms (`K`, `∪`, `;`), action-to-knowledge axioms (`[send_a]φ → K_a φ`, `[recv_a]φ → K_a φ`),
and rules Modus Ponens, epistemic necessitation `(NEC)`, and dynamic generalization `(GEN)`. -/
inductive DelpHilbert {Atom : Type u} {Agent : Type v} {Msg : Type w} :
    DelpFormula Atom Agent Msg → Prop where
  /-- Propositional axiom `K`: `φ → (ψ → φ)`. -/
  | propK {φ ψ} : DelpHilbert (.imp φ (.imp ψ φ))
  /-- Propositional axiom `S`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | propS {φ ψ χ} :
      DelpHilbert (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  /-- Classical contraposition: `(¬φ → ¬ψ) → (ψ → φ)`. -/
  | propContra {φ ψ} : DelpHilbert (.imp (.imp (.neg φ) (.neg ψ)) (.imp ψ φ))
  /-- Epistemic distribution `K_a (φ → ψ) → (K_a φ → K_a ψ)` (`main.tex:483`). -/
  | knowK {a φ ψ} :
      DelpHilbert (.imp (.know a (.imp φ ψ)) (.imp (.know a φ) (.know a ψ)))
  /-- Epistemic truth `K_a φ → φ` (`main.tex:484`). -/
  | knowT {a φ} : DelpHilbert (.imp (.know a φ) φ)
  /-- Positive introspection `K_a φ → K_a K_a φ` (`main.tex:485`). -/
  | knowFour {a φ} : DelpHilbert (.imp (.know a φ) (.know a (.know a φ)))
  /-- Negative introspection `¬K_a φ → K_a ¬K_a φ` (`main.tex:486`). -/
  | knowFive {a φ} :
      DelpHilbert (.imp (.neg (.know a φ)) (.know a (.neg (.know a φ))))
  /-- Dynamic distribution `[α](φ → ψ) → ([α]φ → [α]ψ)` (`main.tex:487`). -/
  | progK {α φ ψ} :
      DelpHilbert (.imp (.prog α (.imp φ ψ)) (.imp (.prog α φ) (.prog α ψ)))
  /-- Dynamic choice `[α ∪ β]φ ↔ [α]φ ∧ [β]φ` (`main.tex:489`, typo repaired). -/
  | progUnion {α β φ} :
      DelpHilbert ((DelpFormula.prog (.union α β) φ).iff
        ((DelpFormula.prog α φ).and (.prog β φ)))
  /-- Dynamic sequence `[α ; β]φ ↔ [α][β]φ` (`main.tex:490`). -/
  | progSeq {α β φ} :
      DelpHilbert ((DelpFormula.prog (.seq α β) φ).iff (.prog α (.prog β φ)))
  /-- Send-to-knowledge axiom `[send_a]φ → K_a φ` (`main.tex:494, 702`). -/
  | sendKnow {a φ} : DelpHilbert (.imp (.prog (.send a) φ) (.know a φ))
  /-- Receive-to-knowledge axiom `[recv_a]φ → K_a φ` (`main.tex:494, 701`). -/
  | recvKnow {a φ} : DelpHilbert (.imp (.prog (.recv a) φ) (.know a φ))
  /-- Modus Ponens `(MP)` (`main.tex:398`). -/
  | mp {φ ψ} : DelpHilbert (.imp φ ψ) → DelpHilbert φ → DelpHilbert ψ
  /-- Epistemic necessitation `(NEC)` (`main.tex:398`). -/
  | nec {a φ} : DelpHilbert φ → DelpHilbert (.know a φ)
  /-- Dynamic generalization `(GEN)` (`main.tex:398`). -/
  | gen {α φ} : DelpHilbert φ → DelpHilbert (.prog α φ)

/-- Syntactic derivability `Γ ⊢ φ` from a set of local premises `Γ` using theorems of
`DelpHilbert` and Modus Ponens. -/
inductive HilbertDerives {Atom : Type u} {Agent : Type v} {Msg : Type w}
    (Γ : Set (DelpFormula Atom Agent Msg)) : DelpFormula Atom Agent Msg → Prop where
  /-- Premise rule: `φ ∈ Γ` implies `Γ ⊢ φ`. -/
  | ax {φ} : φ ∈ Γ → HilbertDerives Γ φ
  /-- Any theorem of `DelpHilbert` is derivable in every context `Γ`. -/
  | thm {φ} : DelpHilbert φ → HilbertDerives Γ φ
  /-- Local Modus Ponens. -/
  | mp {φ ψ} : HilbertDerives Γ (.imp φ ψ) → HilbertDerives Γ φ → HilbertDerives Γ ψ

/-- A set of DELP formulas is syntactically consistent if no formula and its negation are both
derivable from it. -/
def HilbertConsistent {Atom : Type u} {Agent : Type v} {Msg : Type w}
    (Γ : Set (DelpFormula Atom Agent Msg)) : Prop :=
  ∀ φ, ¬ (HilbertDerives Γ φ ∧ HilbertDerives Γ (.neg φ))

section SoundnessAndCompleteness

variable {Atom : Type u} {Agent : Type v} {Msg : Type w}

/-- **Soundness of `DelpHilbert`**: every derivable formula is valid in every finite S5
`RepairedDelpModel`. -/
theorem delpHilbert_sound {World : Type*}
    (M : RepairedDelpModel World Atom Agent Msg) {φ : DelpFormula Atom Agent Msg}
    (h : DelpHilbert φ) : M.toDelpBaseModel.Valid φ := by
  induction h with
  | propK =>
    rw [DelpBaseModel.valid_iff]
    intro s
    rw [DelpBaseModel.satisfies_imp_iff]
    intro hφ
    rw [DelpBaseModel.satisfies_imp_iff]
    intro _
    exact hφ
  | propS =>
    rw [DelpBaseModel.valid_iff]
    intro s
    simp only [DelpBaseModel.satisfies_imp_iff]
    intro h₁ h₂ hφ
    exact h₁ hφ (h₂ hφ)
  | propContra =>
    rw [DelpBaseModel.valid_iff]
    intro s
    simp only [DelpBaseModel.satisfies_imp_iff, DelpBaseModel.satisfies_neg_iff]
    intro h hψ
    classical
    by_contra hnφ
    exact h hnφ hψ
  | @knowK a φ ψ =>
    exact M.toDelpBaseModel.valid_know_dist a φ ψ
  | @knowT a φ =>
    exact M.toDelpBaseModel.valid_know_truth a (fun s ↦ (M.rel_equiv a).refl s) φ
  | @knowFour a φ =>
    exact M.toDelpBaseModel.valid_know_four a (fun _ _ _ h₁ h₂ ↦ (M.rel_equiv a).trans h₁ h₂) φ
  | @knowFive a φ =>
    exact M.toDelpBaseModel.valid_know_five a
      (fun _ _ h ↦ (M.rel_equiv a).symm h)
      (fun _ _ _ h₁ h₂ ↦ (M.rel_equiv a).trans h₁ h₂) φ
  | @progK α φ ψ =>
    exact M.toDelpBaseModel.valid_prog_dist α φ ψ
  | @progUnion α β φ =>
    exact M.toDelpBaseModel.valid_prog_union α β φ
  | @progSeq α β φ =>
    exact M.toDelpBaseModel.valid_prog_seq α β φ
  | @sendKnow a φ =>
    rw [DelpBaseModel.valid_iff]
    intro s
    rw [DelpBaseModel.satisfies_imp_iff, DelpBaseModel.satisfies_prog_iff,
      DelpBaseModel.satisfies_know_iff]
    intro hsend t hst
    exact hsend t ((DelpBaseModel.evalProg_send _ _ _ _).mpr (M.rel_sub_send a s t hst))
  | @recvKnow a φ =>
    rw [DelpBaseModel.valid_iff]
    intro s
    rw [DelpBaseModel.satisfies_imp_iff, DelpBaseModel.satisfies_prog_iff,
      DelpBaseModel.satisfies_know_iff]
    intro hrecv t hst
    exact hrecv t ((DelpBaseModel.evalProg_recv _ _ _ _).mpr (M.rel_sub_recv a s t hst))
  | mp _ _ ih₁ ih₂ =>
    exact M.toDelpBaseModel.valid_mp ih₁ ih₂
  | @nec a _ _ ih =>
    exact M.toDelpBaseModel.valid_nec a ih
  | @gen α _ _ ih =>
    exact M.toDelpBaseModel.valid_gen α ih

/-! ### Deduction Theorem, Propositional Toolkit, and Lindenbaum's Lemma -/

private theorem hilbert_id (φ : DelpFormula Atom Agent Msg) : DelpHilbert (.imp φ φ) :=
  .mp (.mp .propS .propK) (.propK (ψ := φ))

private theorem hilbertDerives_mono {Γ Δ : Set (DelpFormula Atom Agent Msg)}
    {φ : DelpFormula Atom Agent Msg} (hsub : Γ ⊆ Δ) (h : HilbertDerives Γ φ) :
    HilbertDerives Δ φ := by
  induction h with
  | ax hm => exact .ax (hsub hm)
  | thm ht => exact .thm ht
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private theorem hilbertDerives_empty_iff {φ : DelpFormula Atom Agent Msg} :
    HilbertDerives (∅ : Set _) φ ↔ DelpHilbert φ := by
  constructor
  · intro h
    induction h with
    | ax hm => exact False.elim hm
    | thm ht => exact ht
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  · exact .thm

private theorem hilbertDerives_deduction {Γ : Set (DelpFormula Atom Agent Msg)}
    {ψ φ : DelpFormula Atom Agent Msg} :
    HilbertDerives (insert ψ Γ) φ ↔ HilbertDerives Γ (.imp ψ φ) := by
  constructor
  · intro h
    induction h with
    | ax hm =>
      rcases Set.mem_insert_iff.mp hm with rfl | hΓ
      · exact .thm (hilbert_id _)
      · exact .mp (.thm .propK) (.ax hΓ)
    | thm ht =>
      exact .mp (.thm .propK) (.thm ht)
    | mp _ _ ih₁ ih₂ =>
      exact .mp (.mp (.thm .propS) ih₁) ih₂
  · intro h
    exact .mp (hilbertDerives_mono (Set.subset_insert ψ Γ) h) (.ax (Set.mem_insert ψ Γ))

private theorem hilbert_exFalso (φ ψ : DelpFormula Atom Agent Msg) :
    DelpHilbert (.imp (.neg φ) (.imp φ ψ)) := by
  apply hilbertDerives_empty_iff.mp
  rw [← hilbertDerives_deduction, ← hilbertDerives_deduction]
  have h1 : HilbertDerives (insert φ (insert (.neg φ) ∅)) (.imp (.neg ψ) (.neg φ)) :=
    .mp (.thm .propK)
      (.ax (Set.mem_insert_of_mem φ (Set.mem_insert (DelpFormula.neg φ) ∅)))
  exact .mp (.mp (.thm .propContra) h1) (.ax (Set.mem_insert φ _))

private theorem hilbert_imp_neg_elim (φ : DelpFormula Atom Agent Msg) :
    DelpHilbert (.imp (.imp (.neg φ) φ) φ) := by
  apply hilbertDerives_empty_iff.mp
  rw [← hilbertDerives_deduction]
  have hsub : HilbertDerives (insert (.neg φ) (insert (.imp (.neg φ) φ) ∅))
      (.neg (.imp (.neg φ) φ)) := by
    have hφ : HilbertDerives (insert (.neg φ) (insert (.imp (.neg φ) φ) ∅)) φ :=
      .mp (.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.ax (Set.mem_insert _ _))
    exact .mp (.mp (.thm (hilbert_exFalso φ (.neg (.imp (.neg φ) φ))))
      (.ax (Set.mem_insert _ _))) hφ
  have himp := hilbertDerives_deduction.mp hsub
  exact .mp (.mp (.thm .propContra) himp) (.ax (Set.mem_insert _ _))

private theorem hilbert_dne (φ : DelpFormula Atom Agent Msg) :
    DelpHilbert (.imp (.neg (.neg φ)) φ) := by
  apply hilbertDerives_empty_iff.mp
  rw [← hilbertDerives_deduction]
  have hsub : HilbertDerives (insert (.neg φ) (insert (.neg (.neg φ)) ∅)) φ :=
    .mp (.mp (.thm (hilbert_exFalso (.neg φ) φ))
      (.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (.ax (Set.mem_insert _ _))
  exact .mp (.thm (hilbert_imp_neg_elim φ)) (hilbertDerives_deduction.mp hsub)

private theorem hilbert_dni (φ : DelpFormula Atom Agent Msg) :
    DelpHilbert (.imp φ (.neg (.neg φ))) :=
  .mp .propContra (hilbert_dne (.neg φ))

private theorem hilbert_and_left (φ ψ : DelpFormula Atom Agent Msg) :
    DelpHilbert (.imp (φ.and ψ) φ) := by
  apply hilbertDerives_empty_iff.mp
  rw [← hilbertDerives_deduction]
  have hsub : HilbertDerives (insert (.neg φ) (insert (φ.and ψ) ∅)) (.neg (φ.and ψ)) :=
    .mp (.thm (hilbert_dni (.imp φ (.neg ψ))))
      (.mp (.thm (hilbert_exFalso φ (.neg ψ))) (.ax (Set.mem_insert _ _)))
  exact .mp (.mp (.thm .propContra) (hilbertDerives_deduction.mp hsub)) (.ax (Set.mem_insert _ _))

private theorem hilbert_and_right (φ ψ : DelpFormula Atom Agent Msg) :
    DelpHilbert (.imp (φ.and ψ) ψ) := by
  apply hilbertDerives_empty_iff.mp
  rw [← hilbertDerives_deduction]
  have hsub : HilbertDerives (insert (.neg ψ) (insert (φ.and ψ) ∅)) (.neg (φ.and ψ)) :=
    .mp (.thm (hilbert_dni (.imp φ (.neg ψ))))
      (.mp (.thm .propK) (.ax (Set.mem_insert _ _)))
  exact .mp (.mp (.thm .propContra) (hilbertDerives_deduction.mp hsub)) (.ax (Set.mem_insert _ _))

private theorem hilbert_and_intro (φ ψ : DelpFormula Atom Agent Msg) :
    DelpHilbert (.imp φ (.imp ψ (φ.and ψ))) := by
  apply hilbertDerives_empty_iff.mp
  rw [← hilbertDerives_deduction, ← hilbertDerives_deduction]
  have hsub : HilbertDerives (insert (.neg (φ.and ψ)) (insert ψ (insert φ ∅))) (φ.and ψ) := by
    have himp : HilbertDerives (insert (.neg (φ.and ψ)) (insert ψ (insert φ ∅)))
        (.imp φ (.neg ψ)) :=
      .mp (.thm (hilbert_dne (.imp φ (.neg ψ)))) (.ax (Set.mem_insert _ _))
    have hnψ : HilbertDerives (insert (.neg (φ.and ψ)) (insert ψ (insert φ ∅))) (.neg ψ) :=
      .mp himp (.ax (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    exact .mp (.mp (.thm (hilbert_exFalso ψ (φ.and ψ))) hnψ)
      (.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  exact .mp (.thm (hilbert_imp_neg_elim (φ.and ψ))) (hilbertDerives_deduction.mp hsub)

private theorem hilbert_or_elim {φ ψ χ : DelpFormula Atom Agent Msg}
    (h₁ : DelpHilbert (.imp φ χ)) (h₂ : DelpHilbert (.imp ψ χ)) :
    DelpHilbert (.imp (φ.or ψ) χ) := by
  apply hilbertDerives_empty_iff.mp
  rw [← hilbertDerives_deduction]
  have hsub : HilbertDerives (insert (.neg χ) (insert (φ.or ψ) ∅)) χ := by
    have hcontra : HilbertDerives (insert (.neg χ) (insert (φ.or ψ) ∅)) (.neg φ) := by
      have h1 : HilbertDerives (insert φ (insert (.neg χ) (insert (φ.or ψ) ∅))) (.neg φ) :=
        .mp (.mp (.thm (hilbert_exFalso χ (.neg φ)))
          (.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
          (.mp (.thm h₁) (.ax (Set.mem_insert _ _)))
      have h2 : HilbertDerives (insert (.neg (.neg φ)) (insert (.neg χ) (insert (φ.or ψ) ∅)))
          (.neg φ) :=
        .mp (hilbertDerives_mono (Set.subset_insert _ _) (hilbertDerives_deduction.mp h1))
          (.mp (.thm (hilbert_dne φ)) (.ax (Set.mem_insert _ _)))
      exact .mp (.thm (hilbert_imp_neg_elim (.neg φ))) (hilbertDerives_deduction.mp h2)
    have hψ : HilbertDerives (insert (.neg χ) (insert (φ.or ψ) ∅)) ψ :=
      .mp (.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hcontra
    exact .mp (.thm h₂) hψ
  exact .mp (.thm (hilbert_imp_neg_elim χ)) (hilbertDerives_deduction.mp hsub)

/-- Derivation of the paper's specific axiom `[send_a]@m ∨ [recv_a]@m → K_a @m`
(`main.tex:494`) in `DelpHilbert`. -/
theorem delpHilbert_action_mesg_know (a : Agent) (m : Msg) :
    DelpHilbert (Atom := Atom)
      (.imp ((DelpFormula.prog (.send a) (.mesg m)).or (.prog (.recv a) (.mesg m)))
        (.know a (.mesg m))) :=
  hilbert_or_elim .sendKnow .recvKnow

/-- Derivation of the dynamic conjunction axiom `[α](φ ∧ ψ) ↔ [α]φ ∧ [α]ψ` (`main.tex:488`)
in `DelpHilbert`. -/
theorem delpHilbert_progAnd (α : DelpProgram Agent) (φ ψ : DelpFormula Atom Agent Msg) :
    DelpHilbert ((DelpFormula.prog α (φ.and ψ)).iff
      ((DelpFormula.prog α φ).and (.prog α ψ))) := by
  have hL : DelpHilbert (.imp (.prog α (φ.and ψ)) (.prog α φ)) :=
    .mp .progK (.gen (hilbert_and_left φ ψ))
  have hR : DelpHilbert (.imp (.prog α (φ.and ψ)) (.prog α ψ)) :=
    .mp .progK (.gen (hilbert_and_right φ ψ))
  have hFwd : DelpHilbert (.imp (.prog α (φ.and ψ)) ((DelpFormula.prog α φ).and (.prog α ψ))) := by
    apply hilbertDerives_empty_iff.mp
    rw [← hilbertDerives_deduction]
    exact .mp (.mp (.thm (hilbert_and_intro _ _)) (.mp (.thm hL) (.ax (Set.mem_insert _ _))))
      (.mp (.thm hR) (.ax (Set.mem_insert _ _)))
  have hBwd : DelpHilbert (.imp ((DelpFormula.prog α φ).and (.prog α ψ)) (.prog α (φ.and ψ))) := by
    apply hilbertDerives_empty_iff.mp
    rw [← hilbertDerives_deduction]
    have h1 : HilbertDerives (insert ((DelpFormula.prog α φ).and (.prog α ψ)) ∅) (.prog α φ) :=
      .mp (.thm (hilbert_and_left _ _)) (.ax (Set.mem_insert _ _))
    have h2 : HilbertDerives (insert ((DelpFormula.prog α φ).and (.prog α ψ)) ∅) (.prog α ψ) :=
      .mp (.thm (hilbert_and_right _ _)) (.ax (Set.mem_insert _ _))
    have hK1 : DelpHilbert (.imp (.prog α φ) (.prog α (.imp ψ (φ.and ψ)))) :=
      .mp .progK (.gen (hilbert_and_intro φ ψ))
    exact .mp (.mp (.thm .progK) (.mp (.thm hK1) h1)) h2
  exact .mp (.mp (hilbert_and_intro _ _) hFwd) hBwd

private theorem hilbertDerives_compact {Γ : Set (DelpFormula Atom Agent Msg)}
    {φ : DelpFormula Atom Agent Msg} (h : HilbertDerives Γ φ) :
    ∃ F : Finset (DelpFormula Atom Agent Msg),
      (↑F : Set _) ⊆ Γ ∧ HilbertDerives (↑F : Set _) φ := by
  classical
  induction h with
  | @ax ψ hm =>
    exact ⟨{ψ}, by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hm,
      .ax (by simp only [Finset.coe_singleton, Set.mem_singleton_iff])⟩
  | thm ht =>
    exact ⟨∅, by simp only [Finset.coe_empty]; exact Set.empty_subset Γ, .thm ht⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hd₁⟩ := ih₁
    obtain ⟨F₂, hF₂, hd₂⟩ := ih₂
    refine ⟨F₁ ∪ F₂, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hF₁ hF₂
    · rw [Finset.coe_union]
      exact .mp (hilbertDerives_mono Set.subset_union_left hd₁)
        (hilbertDerives_mono Set.subset_union_right hd₂)

private theorem hilbertConsistent_insert_neg_iff {Γ : Set (DelpFormula Atom Agent Msg)}
    {φ : DelpFormula Atom Agent Msg} :
    HilbertConsistent (insert (.neg φ) Γ) ↔ ¬ HilbertDerives Γ φ := by
  constructor
  · intro hcon hφ
    exact hcon φ ⟨hilbertDerives_mono (Set.subset_insert (.neg φ) Γ) hφ,
      .ax (Set.mem_insert (.neg φ) Γ)⟩
  · intro hnd χ ⟨hχ, hnχ⟩
    have hφ : HilbertDerives (insert (.neg φ) Γ) φ :=
      .mp (.mp (.thm (hilbert_exFalso χ φ)) hnχ) hχ
    exact hnd (.mp (.thm (hilbert_imp_neg_elim φ)) (hilbertDerives_deduction.mp hφ))

private structure MaxConsistent (Atom : Type u) (Agent : Type v) (Msg : Type w) where
  formulas : Set (DelpFormula Atom Agent Msg)
  consistent : HilbertConsistent formulas
  maximal : ∀ Δ, formulas ⊆ Δ → HilbertConsistent Δ → Δ = formulas

private theorem exists_maxConsistent_supset {Γ : Set (DelpFormula Atom Agent Msg)}
    (hΓ : HilbertConsistent Γ) :
    ∃ M : MaxConsistent Atom Agent Msg, Γ ⊆ M.formulas := by
  classical
  let S : Set (Set (DelpFormula Atom Agent Msg)) := {Δ | Γ ⊆ Δ ∧ HilbertConsistent Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs⟩ := hne
      exact Set.Subset.trans (hc hs).1 (Set.subset_sUnion_of_mem hs)
    · intro φ ⟨hd₁, hd₂⟩
      obtain ⟨F₁, hF₁, hd₁'⟩ := hilbertDerives_compact hd₁
      obtain ⟨F₂, hF₂, hd₂'⟩ := hilbertDerives_compact hd₂
      have hexMem : ∀ F : Finset (DelpFormula Atom Agent Msg),
          (↑F : Set _) ⊆ ⋃₀ c → ∃ s ∈ c, (↑F : Set _) ⊆ s := by
        intro F
        induction F using Finset.induction_on with
        | empty =>
          intro _
          obtain ⟨s, hs⟩ := hne
          exact ⟨s, hs, by simp only [Finset.coe_empty]; exact Set.empty_subset s⟩
        | @insert a F _ ihF =>
          intro hsub
          have ha : a ∈ ⋃₀ c := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self a F))
          obtain ⟨s₁, hs₁, has₁⟩ := Set.mem_sUnion.mp ha
          obtain ⟨s₂, hs₂, hFs₂⟩ := ihF (Set.Subset.trans
            (Finset.coe_subset.mpr (Finset.subset_insert a F)) hsub)
          rcases hch.total hs₁ hs₂ with h12 | h21
          · refine ⟨s₂, hs₂, fun x hx ↦ ?_⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxF
            · exact h12 has₁
            · exact hFs₂ (Finset.mem_coe.mpr hxF)
          · refine ⟨s₁, hs₁, fun x hx ↦ ?_⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxF
            · exact has₁
            · exact h21 (hFs₂ (Finset.mem_coe.mpr hxF))
      obtain ⟨s, hs, hsub⟩ := hexMem (F₁ ∪ F₂)
        (by rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂)
      rw [Finset.coe_union] at hsub
      exact (hc hs).2 φ
        ⟨hilbertDerives_mono (Set.Subset.trans Set.subset_union_left hsub) hd₁',
         hilbertDerives_mono (Set.Subset.trans Set.subset_union_right hsub) hd₂'⟩
  obtain ⟨M, hΓM, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.refl Γ, hΓ⟩
  have hMS : M ∈ S := hmax.prop
  refine ⟨⟨M, hMS.2, fun Δ hMΔ hΔcon ↦ ?_⟩, hΓM⟩
  exact (hmax.eq_of_subset ⟨Set.Subset.trans hΓM hMΔ, hΔcon⟩ hMΔ).symm

private theorem mcs_mem_iff_derives (M : MaxConsistent Atom Agent Msg)
    {φ : DelpFormula Atom Agent Msg} :
    φ ∈ M.formulas ↔ HilbertDerives M.formulas φ := by
  constructor
  · exact .ax
  · intro hd
    have hcon : HilbertConsistent (insert φ M.formulas) := by
      intro χ ⟨hχ, hnχ⟩
      exact M.consistent χ ⟨.mp (hilbertDerives_deduction.mp hχ) hd,
        .mp (hilbertDerives_deduction.mp hnχ) hd⟩
    have heq := M.maximal (insert φ M.formulas) (Set.subset_insert φ M.formulas) hcon
    rw [← heq]
    exact Set.mem_insert φ M.formulas

private theorem mcs_mem_of_hilbert (M : MaxConsistent Atom Agent Msg)
    {φ : DelpFormula Atom Agent Msg} (h : DelpHilbert φ) : φ ∈ M.formulas :=
  (mcs_mem_iff_derives M).mpr (.thm h)

private theorem mcs_mp (M : MaxConsistent Atom Agent Msg) {φ ψ : DelpFormula Atom Agent Msg}
    (himp : .imp φ ψ ∈ M.formulas) (hφ : φ ∈ M.formulas) : ψ ∈ M.formulas :=
  (mcs_mem_iff_derives M).mpr (.mp (.ax himp) (.ax hφ))

private theorem mcs_neg_iff (M : MaxConsistent Atom Agent Msg) (φ : DelpFormula Atom Agent Msg) :
    .neg φ ∈ M.formulas ↔ φ ∉ M.formulas := by
  constructor
  · intro hn hφ
    exact M.consistent φ ⟨.ax hφ, .ax hn⟩
  · intro hnot
    have hcon : HilbertConsistent (insert (.neg φ) M.formulas) :=
      hilbertConsistent_insert_neg_iff.mpr (fun hd ↦ hnot ((mcs_mem_iff_derives M).mpr hd))
    have heq := M.maximal (insert (.neg φ) M.formulas) (Set.subset_insert (.neg φ) M.formulas) hcon
    rw [← heq]
    exact Set.mem_insert (.neg φ) M.formulas

private theorem mcs_imp_iff (M : MaxConsistent Atom Agent Msg)
    (φ ψ : DelpFormula Atom Agent Msg) :
    .imp φ ψ ∈ M.formulas ↔ (φ ∈ M.formulas → ψ ∈ M.formulas) := by
  constructor
  · exact mcs_mp M
  · intro h
    classical
    by_cases hφ : φ ∈ M.formulas
    · exact mcs_mp M (mcs_mem_of_hilbert M .propK) (h hφ)
    · exact mcs_mp M (mcs_mem_of_hilbert M (hilbert_exFalso φ ψ)) ((mcs_neg_iff M φ).mpr hφ)

private theorem mcs_iff_iff (M : MaxConsistent Atom Agent Msg)
    {φ ψ : DelpFormula Atom Agent Msg} (h : DelpHilbert (φ.iff ψ)) :
    φ ∈ M.formulas ↔ ψ ∈ M.formulas := by
  have hmem := mcs_mem_of_hilbert M h
  have h1 := mcs_mp M (mcs_mem_of_hilbert M (hilbert_and_left (.imp φ ψ) (.imp ψ φ))) hmem
  have h2 := mcs_mp M (mcs_mem_of_hilbert M (hilbert_and_right (.imp φ ψ) (.imp ψ φ))) hmem
  exact ⟨mcs_mp M h1, mcs_mp M h2⟩

private theorem mcs_and_iff (M : MaxConsistent Atom Agent Msg)
    (φ ψ : DelpFormula Atom Agent Msg) :
    φ.and ψ ∈ M.formulas ↔ φ ∈ M.formulas ∧ ψ ∈ M.formulas := by
  constructor
  · intro h
    exact ⟨mcs_mp M (mcs_mem_of_hilbert M (hilbert_and_left φ ψ)) h,
      mcs_mp M (mcs_mem_of_hilbert M (hilbert_and_right φ ψ)) h⟩
  · rintro ⟨hφ, hψ⟩
    exact mcs_mp M (mcs_mp M (mcs_mem_of_hilbert M (hilbert_and_intro φ ψ)) hφ) hψ

private theorem hilbertDerives_box_lift
    (box : DelpFormula Atom Agent Msg → DelpFormula Atom Agent Msg)
    (hK : ∀ φ ψ, DelpHilbert (.imp (box (.imp φ ψ)) (.imp (box φ) (box ψ))))
    (hGen : ∀ φ, DelpHilbert φ → DelpHilbert (box φ))
    {Γ : Set (DelpFormula Atom Agent Msg)} {φ : DelpFormula Atom Agent Msg}
    (h : HilbertDerives {ψ | box ψ ∈ Γ} φ) :
    HilbertDerives Γ (box φ) := by
  induction h with
  | ax hm => exact .ax hm
  | thm ht => exact .thm (hGen _ ht)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.thm (hK _ _)) ih₁) ih₂

private theorem mcs_box_exists
    (box : DelpFormula Atom Agent Msg → DelpFormula Atom Agent Msg)
    (hK : ∀ φ ψ, DelpHilbert (.imp (box (.imp φ ψ)) (.imp (box φ) (box ψ))))
    (hGen : ∀ φ, DelpHilbert φ → DelpHilbert (box φ))
    (Γ : MaxConsistent Atom Agent Msg) {φ : DelpFormula Atom Agent Msg}
    (hnot : box φ ∉ Γ.formulas) :
    ∃ Δ : MaxConsistent Atom Agent Msg,
      (∀ ψ, box ψ ∈ Γ.formulas → ψ ∈ Δ.formulas) ∧ φ ∉ Δ.formulas := by
  have hnd : ¬ HilbertDerives {ψ | box ψ ∈ Γ.formulas} φ := fun h ↦
    hnot ((mcs_mem_iff_derives Γ).mpr (hilbertDerives_box_lift box hK hGen h))
  obtain ⟨Δ, hsub⟩ := exists_maxConsistent_supset (hilbertConsistent_insert_neg_iff.mpr hnd)
  refine ⟨Δ, fun ψ hψ ↦ hsub (Set.mem_insert_of_mem _ hψ), ?_⟩
  exact (mcs_neg_iff Δ φ).mp (hsub (Set.mem_insert _ _))

/-! ### Finite Fischer–Ladner Closure and S5 + Inclusion Filtration -/

private def progWeight : DelpProgram Agent → ℕ
  | .send _ => 2
  | .recv _ => 2
  | .union α β => progWeight α + progWeight β + 1
  | .seq α β => progWeight α + progWeight β + 1
  | .star α => progWeight α + 1

private def formWeight : DelpFormula Atom Agent Msg → ℕ
  | .atom _ => 1
  | .mesg _ => 1
  | .neg φ => formWeight φ + 1
  | .imp φ ψ => formWeight φ + formWeight ψ + 1
  | .know _ φ => formWeight φ + 1
  | .prog α φ => progWeight α + formWeight φ

private def closureSet : DelpFormula Atom Agent Msg → Set (DelpFormula Atom Agent Msg)
  | .atom p => {.atom p}
  | .mesg m => {.mesg m}
  | .neg φ => insert (.neg φ) (closureSet φ)
  | .imp φ ψ => insert (.imp φ ψ) (closureSet φ ∪ closureSet ψ)
  | .know a φ => insert (.know a φ) (closureSet φ)
  | .prog (.send a) φ => insert (.prog (.send a) φ) (insert (.know a φ) (closureSet φ))
  | .prog (.recv a) φ => insert (.prog (.recv a) φ) (insert (.know a φ) (closureSet φ))
  | .prog (.union α β) φ =>
      insert (.prog (.union α β) φ) (closureSet (.prog α φ) ∪ closureSet (.prog β φ))
  | .prog (.seq α β) φ => insert (.prog (.seq α β) φ) (closureSet (.prog α (.prog β φ)))
  | .prog (.star α) φ => {.prog (.star α) φ}
termination_by φ => formWeight φ
decreasing_by
  all_goals simp only [formWeight, progWeight]; omega

private theorem mem_closureSet_self (φ : DelpFormula Atom Agent Msg) : φ ∈ closureSet φ := by
  cases φ with
  | atom p => rw [closureSet]; exact Set.mem_singleton _
  | mesg m => rw [closureSet]; exact Set.mem_singleton _
  | neg φ => rw [closureSet]; exact Set.mem_insert _ _
  | imp φ ψ => rw [closureSet]; exact Set.mem_insert _ _
  | know a φ => rw [closureSet]; exact Set.mem_insert _ _
  | prog α φ =>
    cases α with
    | send a => rw [closureSet]; exact Set.mem_insert _ _
    | recv a => rw [closureSet]; exact Set.mem_insert _ _
    | union α β => rw [closureSet]; exact Set.mem_insert _ _
    | seq α β => rw [closureSet]; exact Set.mem_insert _ _
    | star α => rw [closureSet]; exact Set.mem_singleton _

private theorem closureSet_finite (φ : DelpFormula Atom Agent Msg) : (closureSet φ).Finite := by
  have ih_strong : ∀ n (ψ : DelpFormula Atom Agent Msg), formWeight ψ = n →
      (closureSet ψ).Finite := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ψ hwn
      subst hwn
      cases ψ with
      | atom p => rw [closureSet]; exact Set.finite_singleton _
      | mesg m => rw [closureSet]; exact Set.finite_singleton _
      | neg χ =>
        rw [closureSet]
        exact (ih (formWeight χ) (by simp only [formWeight]; omega) χ rfl).insert _
      | imp χ₁ χ₂ =>
        rw [closureSet]
        exact ((ih (formWeight χ₁) (by simp only [formWeight]; omega) χ₁ rfl).union
          (ih (formWeight χ₂) (by simp only [formWeight]; omega) χ₂ rfl)).insert _
      | know a χ =>
        rw [closureSet]
        exact (ih (formWeight χ) (by simp only [formWeight]; omega) χ rfl).insert _
      | prog α χ =>
        cases α with
        | send a =>
          rw [closureSet]
          exact ((ih (formWeight χ) (by simp only [formWeight, progWeight]; omega) χ rfl).insert
            _).insert _
        | recv a =>
          rw [closureSet]
          exact ((ih (formWeight χ) (by simp only [formWeight, progWeight]; omega) χ rfl).insert
            _).insert _
        | union β₁ β₂ =>
          rw [closureSet]
          exact ((ih (formWeight (.prog β₁ χ)) (by simp only [formWeight, progWeight]; omega)
              (.prog β₁ χ) rfl).union
            (ih (formWeight (.prog β₂ χ)) (by simp only [formWeight, progWeight]; omega)
              (.prog β₂ χ) rfl)).insert _
        | seq β₁ β₂ =>
          rw [closureSet]
          exact (ih (formWeight (.prog β₁ (.prog β₂ χ)))
            (by simp only [formWeight, progWeight]; omega) (.prog β₁ (.prog β₂ χ)) rfl).insert _
        | star β =>
          rw [closureSet]; exact Set.finite_singleton _
  exact ih_strong (formWeight φ) φ rfl

/-- One-step Fischer–Ladner subformula relation `Step ψ χ`: `χ` must belong to any closed set
containing `ψ`. -/
private def FlStep : DelpFormula Atom Agent Msg → DelpFormula Atom Agent Msg → Prop
  | .neg φ, χ => χ = φ
  | .imp φ ψ, χ => χ = φ ∨ χ = ψ
  | .know _ φ, χ => χ = φ
  | .prog (.send a) φ, χ => χ = φ ∨ χ = .know a φ
  | .prog (.recv a) φ, χ => χ = φ ∨ χ = .know a φ
  | .prog (.union α β) φ, χ => χ = .prog α φ ∨ χ = .prog β φ
  | .prog (.seq α β) φ, χ => χ = .prog α (.prog β φ)
  | _, _ => False

private def FlClosed (S : Set (DelpFormula Atom Agent Msg)) : Prop :=
  ∀ ψ χ, ψ ∈ S → FlStep ψ χ → χ ∈ S

private theorem flClosed_union {S₁ S₂ : Set (DelpFormula Atom Agent Msg)}
    (h₁ : FlClosed S₁) (h₂ : FlClosed S₂) : FlClosed (S₁ ∪ S₂) := by
  intro ψ χ hmem hstep
  rcases hmem with h | h
  · exact Or.inl (h₁ ψ χ h hstep)
  · exact Or.inr (h₂ ψ χ h hstep)

private theorem flClosed_insert {S : Set (DelpFormula Atom Agent Msg)} (hS : FlClosed S)
    {φ : DelpFormula Atom Agent Msg} (hφ : ∀ χ, FlStep φ χ → χ ∈ S) :
    FlClosed (insert φ S) := by
  intro ψ χ hmem hstep
  rcases Set.mem_insert_iff.mp hmem with rfl | hmem'
  · exact Set.mem_insert_of_mem _ (hφ χ hstep)
  · exact Set.mem_insert_of_mem _ (hS ψ χ hmem' hstep)

private theorem closureSet_flClosed (φ : DelpFormula Atom Agent Msg) :
    FlClosed (closureSet φ) := by
  have ih_strong : ∀ n (ψ : DelpFormula Atom Agent Msg), formWeight ψ = n →
      FlClosed (closureSet ψ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ψ hwn
      subst hwn
      cases ψ with
      | atom p =>
        intro a b hm hs
        rw [closureSet, Set.mem_singleton_iff] at hm
        subst hm; exact False.elim hs
      | mesg m =>
        intro a b hm hs
        rw [closureSet, Set.mem_singleton_iff] at hm
        subst hm; exact False.elim hs
      | neg χ =>
        rw [closureSet]
        refine flClosed_insert (ih (formWeight χ) (by simp only [formWeight]; omega) χ rfl)
          (fun b hb ↦ by rw [hb]; exact mem_closureSet_self χ)
      | imp χ₁ χ₂ =>
        rw [closureSet]
        refine flClosed_insert
          (flClosed_union
            (ih (formWeight χ₁) (by simp only [formWeight]; omega) χ₁ rfl)
            (ih (formWeight χ₂) (by simp only [formWeight]; omega) χ₂ rfl))
          (fun b hb ↦ ?_)
        rcases hb with rfl | rfl
        · exact Or.inl (mem_closureSet_self _)
        · exact Or.inr (mem_closureSet_self _)
      | know a χ =>
        rw [closureSet]
        refine flClosed_insert (ih (formWeight χ) (by simp only [formWeight]; omega) χ rfl)
          (fun b hb ↦ by rw [hb]; exact mem_closureSet_self χ)
      | prog α χ =>
        cases α with
        | send a =>
          rw [closureSet]
          have hinner : FlClosed (insert (.know a χ) (closureSet χ)) :=
            flClosed_insert (ih (formWeight χ) (by simp only [formWeight, progWeight]; omega) χ rfl)
              (fun b hb ↦ by rw [hb]; exact mem_closureSet_self χ)
          refine flClosed_insert hinner (fun b hb ↦ ?_)
          rcases hb with rfl | rfl
          · exact Set.mem_insert_of_mem _ (mem_closureSet_self _)
          · exact Set.mem_insert _ _
        | recv a =>
          rw [closureSet]
          have hinner : FlClosed (insert (.know a χ) (closureSet χ)) :=
            flClosed_insert (ih (formWeight χ) (by simp only [formWeight, progWeight]; omega) χ rfl)
              (fun b hb ↦ by rw [hb]; exact mem_closureSet_self χ)
          refine flClosed_insert hinner (fun b hb ↦ ?_)
          rcases hb with rfl | rfl
          · exact Set.mem_insert_of_mem _ (mem_closureSet_self _)
          · exact Set.mem_insert _ _
        | union β₁ β₂ =>
          rw [closureSet]
          refine flClosed_insert
            (flClosed_union
              (ih (formWeight (.prog β₁ χ)) (by simp only [formWeight, progWeight]; omega)
                (.prog β₁ χ) rfl)
              (ih (formWeight (.prog β₂ χ)) (by simp only [formWeight, progWeight]; omega)
                (.prog β₂ χ) rfl))
            (fun b hb ↦ ?_)
          rcases hb with rfl | rfl
          · exact Or.inl (mem_closureSet_self _)
          · exact Or.inr (mem_closureSet_self _)
        | seq β₁ β₂ =>
          rw [closureSet]
          exact flClosed_insert
            (ih (formWeight (.prog β₁ (.prog β₂ χ))) (by simp only [formWeight, progWeight]; omega)
              (.prog β₁ (.prog β₂ χ)) rfl)
            (fun b hb ↦ by rw [hb]; exact mem_closureSet_self _)
        | star β =>
          intro a b hm hs
          rw [closureSet, Set.mem_singleton_iff] at hm
          subst hm; exact False.elim hs
  exact ih_strong (formWeight φ) φ rfl

private def mcsSetoid (S : Set (DelpFormula Atom Agent Msg)) :
    Setoid (MaxConsistent Atom Agent Msg) where
  r Γ Δ := ∀ ψ ∈ S, ψ ∈ Γ.formulas ↔ ψ ∈ Δ.formulas
  iseqv :=
    ⟨fun _ _ _ ↦ Iff.rfl,
      fun h ψ hψ ↦ (h ψ hψ).symm,
      fun h₁ h₂ ψ hψ ↦ (h₁ ψ hψ).trans (h₂ ψ hψ)⟩

private abbrev FiltWorld (S : Set (DelpFormula Atom Agent Msg)) :=
  Quotient (mcsSetoid S)

private theorem filtWorld_finite {S : Set (DelpFormula Atom Agent Msg)} (hS : S.Finite) :
    Finite (FiltWorld S) := by
  classical
  have : Fintype {ψ // ψ ∈ S} := hS.fintype
  have : Finite ({ψ // ψ ∈ S} → Bool) := Finite.of_fintype _
  let enc : FiltWorld S → ({ψ // ψ ∈ S} → Bool) := fun w ψ ↦
    Quotient.liftOn w (fun Γ ↦ decide (ψ.1 ∈ Γ.formulas)) (by
      intro Γ Δ h
      simp only [decide_eq_decide]
      exact h ψ.1 ψ.2)
  have hinj : Function.Injective enc := by
    intro w₁ w₂ heq
    refine Quotient.inductionOn₂ w₁ w₂ (fun Γ Δ h ↦ ?_) heq
    apply Quotient.sound
    intro ψ hψ
    have hpt := congrFun h ⟨ψ, hψ⟩
    simpa only [enc, Quotient.liftOn_mk, decide_eq_decide] using hpt
  exact Finite.of_injective enc hinj

private def filtRel (φ₀ : DelpFormula Atom Agent Msg) (a : Agent) :
    FiltWorld (closureSet φ₀) → FiltWorld (closureSet φ₀) → Prop :=
  Quotient.lift₂
    (fun (Γ Δ : MaxConsistent Atom Agent Msg) ↦
      ∀ ψ : DelpFormula Atom Agent Msg,
        DelpFormula.know a ψ ∈ closureSet φ₀ →
        (DelpFormula.know a ψ ∈ Γ.formulas ↔ DelpFormula.know a ψ ∈ Δ.formulas))
    (fun _ _ _ _ h₁ h₂ ↦ propext ⟨fun h ψ hψ ↦ by rw [← h₁ _ hψ, ← h₂ _ hψ]; exact h ψ hψ,
      fun h ψ hψ ↦ by rw [h₁ _ hψ, h₂ _ hψ]; exact h ψ hψ⟩)

private def filtSend (φ₀ : DelpFormula Atom Agent Msg) (a : Agent) :
    FiltWorld (closureSet φ₀) → FiltWorld (closureSet φ₀) → Prop :=
  Quotient.lift₂
    (fun (Γ Δ : MaxConsistent Atom Agent Msg) ↦
      ∀ ψ : DelpFormula Atom Agent Msg,
        DelpFormula.prog (.send a) ψ ∈ closureSet φ₀ →
        DelpFormula.prog (.send a) ψ ∈ Γ.formulas → ψ ∈ Δ.formulas)
    (fun _ _ _ _ h₁ h₂ ↦ by
      have hcl : FlClosed (closureSet φ₀) := closureSet_flClosed φ₀
      exact propext
        ⟨fun h ψ hψ hs ↦ (h₂ _ (hcl _ _ hψ (Or.inl rfl))).mp (h ψ hψ ((h₁ _ hψ).mpr hs)),
         fun h ψ hψ hs ↦ (h₂ _ (hcl _ _ hψ (Or.inl rfl))).mpr (h ψ hψ ((h₁ _ hψ).mp hs))⟩)

private def filtRecv (φ₀ : DelpFormula Atom Agent Msg) (a : Agent) :
    FiltWorld (closureSet φ₀) → FiltWorld (closureSet φ₀) → Prop :=
  Quotient.lift₂
    (fun (Γ Δ : MaxConsistent Atom Agent Msg) ↦
      ∀ ψ : DelpFormula Atom Agent Msg,
        DelpFormula.prog (.recv a) ψ ∈ closureSet φ₀ →
        DelpFormula.prog (.recv a) ψ ∈ Γ.formulas → ψ ∈ Δ.formulas)
    (fun _ _ _ _ h₁ h₂ ↦ by
      have hcl : FlClosed (closureSet φ₀) := closureSet_flClosed φ₀
      exact propext
        ⟨fun h ψ hψ hs ↦ (h₂ _ (hcl _ _ hψ (Or.inl rfl))).mp (h ψ hψ ((h₁ _ hψ).mpr hs)),
         fun h ψ hψ hs ↦ (h₂ _ (hcl _ _ hψ (Or.inl rfl))).mpr (h ψ hψ ((h₁ _ hψ).mp hs))⟩)

private noncomputable def filtrationModel (φ₀ : DelpFormula Atom Agent Msg) :
    RepairedDelpModel (FiltWorld (closureSet φ₀)) Atom Agent Msg where
  rel := filtRel φ₀
  valAtom p :=
    {w | Quotient.liftOn w
      (fun (Γ : MaxConsistent Atom Agent Msg) ↦
        DelpFormula.atom p ∈ closureSet φ₀ ∧ DelpFormula.atom p ∈ Γ.formulas)
      (fun _ _ h ↦ propext ⟨fun ⟨hS, hm⟩ ↦ ⟨hS, (h _ hS).mp hm⟩,
        fun ⟨hS, hm⟩ ↦ ⟨hS, (h _ hS).mpr hm⟩⟩)}
  valSend := filtSend φ₀
  valRecv := filtRecv φ₀
  exp w :=
    {m | Quotient.liftOn w
      (fun (Γ : MaxConsistent Atom Agent Msg) ↦
        DelpFormula.mesg m ∈ closureSet φ₀ ∧ DelpFormula.mesg m ∈ Γ.formulas)
      (fun _ _ h ↦ propext ⟨fun ⟨hS, hm⟩ ↦ ⟨hS, (h _ hS).mp hm⟩,
        fun ⟨hS, hm⟩ ↦ ⟨hS, (h _ hS).mpr hm⟩⟩)}
  finite_world := filtWorld_finite (closureSet_finite φ₀)
  rel_equiv a :=
    ⟨fun w ↦ Quotient.inductionOn w (fun _ _ _ ↦ Iff.rfl),
     fun {w₁ w₂} h ↦ Quotient.inductionOn₂ w₁ w₂ (fun _ _ h' ψ hψ ↦ (h' ψ hψ).symm) h,
     fun {w₁ w₂ w₃} h₁ h₂ ↦
       Quotient.inductionOn₃ w₁ w₂ w₃
         (fun _ _ _ h₁' h₂' ψ hψ ↦ (h₁' ψ hψ).trans (h₂' ψ hψ)) h₁ h₂⟩
  rel_sub_send a w₁ w₂ hrel :=
    Quotient.inductionOn₂ w₁ w₂ (fun Γ Δ h ψ hψ hsend ↦ by
      have hcl : FlClosed (closureSet φ₀) := closureSet_flClosed φ₀
      have hkS : DelpFormula.know a ψ ∈ closureSet φ₀ := hcl _ _ hψ (Or.inr rfl)
      have hkΓ : DelpFormula.know a ψ ∈ Γ.formulas :=
        mcs_mp Γ (mcs_mem_of_hilbert Γ .sendKnow) hsend
      have hkΔ : DelpFormula.know a ψ ∈ Δ.formulas := (h ψ hkS).mp hkΓ
      exact mcs_mp Δ (mcs_mem_of_hilbert Δ .knowT) hkΔ) hrel
  rel_sub_recv a w₁ w₂ hrel :=
    Quotient.inductionOn₂ w₁ w₂ (fun Γ Δ h ψ hψ hrecv ↦ by
      have hcl : FlClosed (closureSet φ₀) := closureSet_flClosed φ₀
      have hkS : DelpFormula.know a ψ ∈ closureSet φ₀ := hcl _ _ hψ (Or.inr rfl)
      have hkΓ : DelpFormula.know a ψ ∈ Γ.formulas :=
        mcs_mp Γ (mcs_mem_of_hilbert Γ .recvKnow) hrecv
      have hkΔ : DelpFormula.know a ψ ∈ Δ.formulas := (h ψ hkS).mp hkΓ
      exact mcs_mp Δ (mcs_mem_of_hilbert Δ .knowT) hkΔ) hrel

private theorem filtration_truth_lemma (φ₀ : DelpFormula Atom Agent Msg) :
    ∀ n (ψ : DelpFormula Atom Agent Msg), formWeight ψ = n →
      ψ ∈ closureSet φ₀ → ψ.IsStarFree →
      ∀ (Γ : MaxConsistent Atom Agent Msg),
        (filtrationModel φ₀).toDelpBaseModel.Satisfies
          (Quotient.mk (mcsSetoid (closureSet φ₀)) Γ) ψ ↔ ψ ∈ Γ.formulas := by
  have hcl : FlClosed (closureSet φ₀) := closureSet_flClosed φ₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ψ hwn hψS hsf Γ
    subst hwn
    cases ψ with
    | atom p =>
      rw [DelpBaseModel.satisfies_atom_iff]
      change .atom p ∈ closureSet φ₀ ∧ .atom p ∈ Γ.formulas ↔ .atom p ∈ Γ.formulas
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hψS, h⟩⟩
    | mesg m =>
      rw [DelpBaseModel.satisfies_mesg_iff]
      change .mesg m ∈ closureSet φ₀ ∧ .mesg m ∈ Γ.formulas ↔ .mesg m ∈ Γ.formulas
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hψS, h⟩⟩
    | neg χ =>
      rw [DelpBaseModel.satisfies_neg_iff, mcs_neg_iff]
      have hχ := ih (formWeight χ) (by simp only [formWeight]; omega) χ rfl (hcl _ _ hψS rfl)
        ((DelpFormula.isStarFree_neg_iff χ).mp hsf) Γ
      exact not_congr hχ
    | imp χ₁ χ₂ =>
      rw [DelpBaseModel.satisfies_imp_iff, mcs_imp_iff]
      have ⟨hsf₁, hsf₂⟩ := (DelpFormula.isStarFree_imp_iff).mp hsf
      have h₁ := ih (formWeight χ₁) (by simp only [formWeight]; omega) χ₁ rfl
        (hcl _ _ hψS (Or.inl rfl)) hsf₁ Γ
      have h₂ := ih (formWeight χ₂) (by simp only [formWeight]; omega) χ₂ rfl
        (hcl _ _ hψS (Or.inr rfl)) hsf₂ Γ
      exact imp_congr h₁ h₂
    | know a χ =>
      rw [DelpBaseModel.satisfies_know_iff]
      have hχsf := (DelpFormula.isStarFree_know_iff a χ).mp hsf
      have hχS := hcl _ _ hψS rfl
      constructor
      · intro hsat
        classical
        by_contra hnot
        obtain ⟨Δ, hacc, hχΔ⟩ := mcs_box_exists (.know a) (fun _ _ ↦ .knowK)
          (fun _ h ↦ .nec h) Γ hnot
        have hrel : (filtrationModel φ₀).rel a
            (Quotient.mk (mcsSetoid (closureSet φ₀)) Γ)
            (Quotient.mk (mcsSetoid (closureSet φ₀)) Δ) := by
          intro δ _
          constructor
          · intro hkΓ
            exact hacc (.know a δ) (mcs_mp Γ (mcs_mem_of_hilbert Γ .knowFour) hkΓ)
          · intro hkΔ
            by_contra hnkΓ
            have hneg : .neg (.know a δ) ∈ Γ.formulas := (mcs_neg_iff Γ _).mpr hnkΓ
            have h5 : .know a (.neg (.know a δ)) ∈ Γ.formulas :=
              mcs_mp Γ (mcs_mem_of_hilbert Γ .knowFive) hneg
            have hnegΔ : .neg (.know a δ) ∈ Δ.formulas := hacc _ h5
            exact (mcs_neg_iff Δ _).mp hnegΔ hkΔ
        have hΔsat := hsat (Quotient.mk (mcsSetoid (closureSet φ₀)) Δ) hrel
        exact hχΔ ((ih (formWeight χ) (by simp only [formWeight]; omega) χ rfl hχS hχsf Δ).mp
          hΔsat)
      · intro hkΓ w hrel
        refine Quotient.inductionOn w (fun Δ hrel' ↦ ?_) hrel
        have hkΔ : .know a χ ∈ Δ.formulas := (hrel' χ hψS).mp hkΓ
        have hχΔ : χ ∈ Δ.formulas := mcs_mp Δ (mcs_mem_of_hilbert Δ .knowT) hkΔ
        exact (ih (formWeight χ) (by simp only [formWeight]; omega) χ rfl hχS hχsf Δ).mpr hχΔ
    | prog α χ =>
      have ⟨hαsf, hχsf⟩ := (DelpFormula.isStarFree_prog_iff).mp hsf
      cases α with
      | send a =>
        rw [DelpBaseModel.satisfies_prog_iff]
        have hχS := hcl _ _ hψS (Or.inl rfl)
        constructor
        · intro hsat
          classical
          by_contra hnot
          obtain ⟨Δ, hacc, hχΔ⟩ := mcs_box_exists (.prog (.send a)) (fun _ _ ↦ .progK)
            (fun _ h ↦ .gen h) Γ hnot
          have htr : (filtrationModel φ₀).toDelpBaseModel.evalProg (.send a)
              (Quotient.mk (mcsSetoid (closureSet φ₀)) Γ)
              (Quotient.mk (mcsSetoid (closureSet φ₀)) Δ) := by
            rw [DelpBaseModel.evalProg_send]
            intro δ _ hδ
            exact hacc δ hδ
          have hΔsat := hsat (Quotient.mk (mcsSetoid (closureSet φ₀)) Δ) htr
          exact hχΔ ((ih (formWeight χ) (by simp only [formWeight, progWeight]; omega)
            χ rfl hχS hχsf Δ).mp hΔsat)
        · intro hsΓ w htr
          rw [DelpBaseModel.evalProg_send] at htr
          refine Quotient.inductionOn w (fun Δ htr' ↦ ?_) htr
          have hχΔ : χ ∈ Δ.formulas := htr' χ hψS hsΓ
          exact (ih (formWeight χ) (by simp only [formWeight, progWeight]; omega)
            χ rfl hχS hχsf Δ).mpr hχΔ
      | recv a =>
        rw [DelpBaseModel.satisfies_prog_iff]
        have hχS := hcl _ _ hψS (Or.inl rfl)
        constructor
        · intro hsat
          classical
          by_contra hnot
          obtain ⟨Δ, hacc, hχΔ⟩ := mcs_box_exists (.prog (.recv a)) (fun _ _ ↦ .progK)
            (fun _ h ↦ .gen h) Γ hnot
          have htr : (filtrationModel φ₀).toDelpBaseModel.evalProg (.recv a)
              (Quotient.mk (mcsSetoid (closureSet φ₀)) Γ)
              (Quotient.mk (mcsSetoid (closureSet φ₀)) Δ) := by
            rw [DelpBaseModel.evalProg_recv]
            intro δ _ hδ
            exact hacc δ hδ
          have hΔsat := hsat (Quotient.mk (mcsSetoid (closureSet φ₀)) Δ) htr
          exact hχΔ ((ih (formWeight χ) (by simp only [formWeight, progWeight]; omega)
            χ rfl hχS hχsf Δ).mp hΔsat)
        · intro hrΓ w htr
          rw [DelpBaseModel.evalProg_recv] at htr
          refine Quotient.inductionOn w (fun Δ htr' ↦ ?_) htr
          have hχΔ : χ ∈ Δ.formulas := htr' χ hψS hrΓ
          exact (ih (formWeight χ) (by simp only [formWeight, progWeight]; omega)
            χ rfl hχS hχsf Δ).mpr hχΔ
      | union β₁ β₂ =>
        have ⟨hβ₁, hβ₂⟩ := (DelpProgram.isStarFree_union_iff).mp hαsf
        have hsem : (filtrationModel φ₀).toDelpBaseModel.Satisfies
            (Quotient.mk (mcsSetoid (closureSet φ₀)) Γ) (.prog (.union β₁ β₂) χ) ↔
            (filtrationModel φ₀).toDelpBaseModel.Satisfies
              (Quotient.mk (mcsSetoid (closureSet φ₀)) Γ) (.prog β₁ χ) ∧
            (filtrationModel φ₀).toDelpBaseModel.Satisfies
              (Quotient.mk (mcsSetoid (closureSet φ₀)) Γ) (.prog β₂ χ) := by
          have hv := (DelpBaseModel.valid_iff _ _).mp
            ((filtrationModel φ₀).toDelpBaseModel.valid_prog_union β₁ β₂ χ)
            (Quotient.mk (mcsSetoid (closureSet φ₀)) Γ)
          rw [DelpBaseModel.satisfies_iff_iff, DelpBaseModel.satisfies_and_iff] at hv
          exact hv
        have ih₁ := ih (formWeight (.prog β₁ χ)) (by simp only [formWeight, progWeight]; omega)
          (.prog β₁ χ) rfl (hcl _ _ hψS (Or.inl rfl))
          ((DelpFormula.isStarFree_prog_iff).mpr ⟨hβ₁, hχsf⟩) Γ
        have ih₂ := ih (formWeight (.prog β₂ χ)) (by simp only [formWeight, progWeight]; omega)
          (.prog β₂ χ) rfl (hcl _ _ hψS (Or.inr rfl))
          ((DelpFormula.isStarFree_prog_iff).mpr ⟨hβ₂, hχsf⟩) Γ
        have hmcs : (.prog (.union β₁ β₂) χ) ∈ Γ.formulas ↔
            (.prog β₁ χ) ∈ Γ.formulas ∧ (.prog β₂ χ) ∈ Γ.formulas := by
          rw [mcs_iff_iff Γ .progUnion, mcs_and_iff]
        rw [hsem, ih₁, ih₂, hmcs]
      | seq β₁ β₂ =>
        have ⟨hβ₁, hβ₂⟩ := (DelpProgram.isStarFree_seq_iff).mp hαsf
        have hsem : (filtrationModel φ₀).toDelpBaseModel.Satisfies
            (Quotient.mk (mcsSetoid (closureSet φ₀)) Γ) (.prog (.seq β₁ β₂) χ) ↔
            (filtrationModel φ₀).toDelpBaseModel.Satisfies
              (Quotient.mk (mcsSetoid (closureSet φ₀)) Γ) (.prog β₁ (.prog β₂ χ)) := by
          have hv := (DelpBaseModel.valid_iff _ _).mp
            ((filtrationModel φ₀).toDelpBaseModel.valid_prog_seq β₁ β₂ χ)
            (Quotient.mk (mcsSetoid (closureSet φ₀)) Γ)
          rw [DelpBaseModel.satisfies_iff_iff] at hv
          exact hv
        have ihs := ih (formWeight (.prog β₁ (.prog β₂ χ)))
          (by simp only [formWeight, progWeight]; omega)
          (.prog β₁ (.prog β₂ χ)) rfl (hcl _ _ hψS rfl)
          ((DelpFormula.isStarFree_prog_iff).mpr
            ⟨hβ₁, (DelpFormula.isStarFree_prog_iff).mpr ⟨hβ₂, hχsf⟩⟩) Γ
        have hmcs : (.prog (.seq β₁ β₂) χ) ∈ Γ.formulas ↔
            (.prog β₁ (.prog β₂ χ)) ∈ Γ.formulas :=
          mcs_iff_iff Γ .progSeq
        rw [hsem, ihs, hmcs]
      | star β =>
        exact False.elim (DelpProgram.not_isStarFree_star β hαsf)

private def transportRepairedModel {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : RepairedDelpModel W₂ Atom Agent Msg) :
    RepairedDelpModel W₁ Atom Agent Msg where
  rel a s t := M.rel a (e s) (e t)
  valAtom p := {s | e s ∈ M.valAtom p}
  valSend a s t := M.valSend a (e s) (e t)
  valRecv a s t := M.valRecv a (e s) (e t)
  exp s := M.exp (e s)
  finite_world := Finite.of_equiv W₂ e.symm (h := M.finite_world)
  rel_equiv a :=
    ⟨fun s ↦ (M.rel_equiv a).refl (e s),
     fun h ↦ (M.rel_equiv a).symm h,
     fun h₁ h₂ ↦ (M.rel_equiv a).trans h₁ h₂⟩
  rel_sub_send a s t h := M.rel_sub_send a (e s) (e t) h
  rel_sub_recv a s t h := M.rel_sub_recv a (e s) (e t) h

private theorem transportRepairedModel_evalProg {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : RepairedDelpModel W₂ Atom Agent Msg) (α : DelpProgram Agent) :
    ∀ s t, (transportRepairedModel e M).toDelpBaseModel.evalProg α s t ↔
      M.toDelpBaseModel.evalProg α (e s) (e t) := by
  induction α with
  | send a =>
    intro s t
    simp only [DelpBaseModel.evalProg_send]
    rfl
  | recv a =>
    intro s t
    simp only [DelpBaseModel.evalProg_recv]
    rfl
  | union α β ihα ihβ =>
    intro s t
    simp only [DelpBaseModel.evalProg_union_iff, ihα, ihβ]
  | seq α β ihα ihβ =>
    intro s t
    simp only [DelpBaseModel.evalProg_seq_iff]
    constructor
    · rintro ⟨u, hu₁, hu₂⟩
      exact ⟨e u, (ihα s u).mp hu₁, (ihβ u t).mp hu₂⟩
    · rintro ⟨u', hu₁', hu₂'⟩
      refine ⟨e.symm u', (ihα s (e.symm u')).mpr ?_, (ihβ (e.symm u') t).mpr ?_⟩
      · simpa only [Equiv.apply_symm_apply] using hu₁'
      · simpa only [Equiv.apply_symm_apply] using hu₂'
  | star α ihα =>
    intro s t
    simp only [DelpBaseModel.evalProg_star_iff]
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((ihα _ _).mp hstep)
    · intro h
      have hgen : ∀ u v, Relation.ReflTransGen (M.toDelpBaseModel.evalProg α) u v →
          Relation.ReflTransGen ((transportRepairedModel e M).toDelpBaseModel.evalProg α)
            (e.symm u) (e.symm v) := by
        intro u v huv
        induction huv with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          refine Relation.ReflTransGen.tail ih ((ihα _ _).mpr ?_)
          simpa only [Equiv.apply_symm_apply] using hstep
      simpa only [Equiv.symm_apply_apply] using hgen (e s) (e t) h

private theorem transportRepairedModel_satisfies {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : RepairedDelpModel W₂ Atom Agent Msg) (φ : DelpFormula Atom Agent Msg) :
    ∀ s, (transportRepairedModel e M).toDelpBaseModel.Satisfies s φ ↔
      M.toDelpBaseModel.Satisfies (e s) φ := by
  induction φ with
  | atom p =>
    intro s
    simp only [DelpBaseModel.satisfies_atom_iff]
    rfl
  | mesg m =>
    intro s
    simp only [DelpBaseModel.satisfies_mesg_iff]
    rfl
  | neg φ ih =>
    intro s
    simp only [DelpBaseModel.satisfies_neg_iff, ih]
  | imp φ ψ ihφ ihψ =>
    intro s
    simp only [DelpBaseModel.satisfies_imp_iff, ihφ, ihψ]
  | know a φ ih =>
    intro s
    simp only [DelpBaseModel.satisfies_know_iff]
    constructor
    · intro h t' ht'
      have := h (e.symm t') (by simpa only [transportRepairedModel, Equiv.apply_symm_apply]
        using ht')
      simpa only [ih, Equiv.apply_symm_apply] using this
    · intro h t ht
      exact (ih t).mpr (h (e t) ht)
  | prog α φ ih =>
    intro s
    simp only [DelpBaseModel.satisfies_prog_iff]
    constructor
    · intro h t' ht'
      have := h (e.symm t') ((transportRepairedModel_evalProg e M α s (e.symm t')).mpr
        (by simpa only [Equiv.apply_symm_apply] using ht'))
      simpa only [ih, Equiv.apply_symm_apply] using this
    · intro h t ht
      exact (ih t).mpr (h (e t) ((transportRepairedModel_evalProg e M α s t).mp ht))

/-- **Finite-Model Completeness of Repaired Star-Free DELP (`main.tex:611`)**: every star-free
DELP formula valid in all finite `Fin n` S5 `RepairedDelpModel`s is derivable in `DelpHilbert`. -/
theorem delpHilbert_complete_fin {φ : DelpFormula Atom Agent Msg} (hsf : φ.IsStarFree)
    (hvalid : ∀ (n : ℕ) (M : RepairedDelpModel (Fin n) Atom Agent Msg),
      M.toDelpBaseModel.Valid φ) :
    DelpHilbert φ := by
  classical
  by_contra hnot
  have hnd : ¬ HilbertDerives (∅ : Set _) φ := fun hd ↦ hnot (hilbertDerives_empty_iff.mp hd)
  have hcon : HilbertConsistent (insert (.neg φ) (∅ : Set _)) :=
    hilbertConsistent_insert_neg_iff.mpr hnd
  obtain ⟨Γ, hsub⟩ := exists_maxConsistent_supset hcon
  have hnotφ : φ ∉ Γ.formulas := (mcs_neg_iff Γ φ).mp (hsub (Set.mem_insert _ _))
  have : Finite (FiltWorld (closureSet φ)) := filtWorld_finite (closureSet_finite φ)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (FiltWorld (closureSet φ))
  let Mfin : RepairedDelpModel (Fin n) Atom Agent Msg :=
    transportRepairedModel e.symm (filtrationModel φ)
  have hsatFin : Mfin.toDelpBaseModel.Satisfies
      (e (Quotient.mk (mcsSetoid (closureSet φ)) Γ)) φ :=
    (DelpBaseModel.valid_iff _ _).mp (hvalid n Mfin)
      (e (Quotient.mk (mcsSetoid (closureSet φ)) Γ))
  have hsatFilt : (filtrationModel φ).toDelpBaseModel.Satisfies
      (Quotient.mk (mcsSetoid (closureSet φ)) Γ) φ := by
    simpa only [Mfin, transportRepairedModel_satisfies, Equiv.symm_apply_apply] using hsatFin
  exact hnotφ ((filtration_truth_lemma φ (formWeight φ) φ rfl (mem_closureSet_self φ) hsf Γ).mp
    hsatFilt)

/-- **Combined Soundness and Finite-Model Completeness** of star-free `DelpHilbert` with respect
to finite S5 `RepairedDelpModel`s. -/
theorem delpHilbert_sound_and_complete {φ : DelpFormula Atom Agent Msg} (hsf : φ.IsStarFree) :
    DelpHilbert φ ↔
      ∀ (n : ℕ) (M : RepairedDelpModel (Fin n) Atom Agent Msg), M.toDelpBaseModel.Valid φ :=
  ⟨fun h _ M ↦ delpHilbert_sound M h, delpHilbert_complete_fin hsf⟩

end SoundnessAndCompleteness

end Papers.arxiv_2109_05599
