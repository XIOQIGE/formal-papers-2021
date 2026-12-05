module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, Shuya Matsumoto, Shin
   Quawai, "Hypersequent Calculi for Intermediate Predicate Logics", arXiv:2109.09591v1,
   https://arxiv.org/abs/2109.09591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09591.Defs
public import Papers.arxiv_2109_09591.RuleBridges

/-!
# First-Order Hypersequent Soundness (`∀INT`, `∀INT + LIN`, `∀INT + CD`, `∀GD`, and `∀CL`)

General syntactic soundness of first-order hypersequent derivations (`FOHyperDeriv`) into the
intuitionistic and classical first-order Hilbert calculi (`IntBoundedFormula.Provable`), together
with the soundness theorems and universal-closure consequences from Sections 1–4 of *Hypersequent
Calculi for Intermediate Predicate Logics* (`arXiv:2109.09591v1`).

## Main declarations

- `Papers.arxiv_2109_09591.foHyperDeriv_sound`,
  `Papers.arxiv_2109_09591.foHyperProves_sound`,
  `Papers.arxiv_2109_09591.foHyperProves_sound_univCloseList`: general soundness of
  `FOHyperDeriv r G` and `FOHyperProves r G` (and their universal closures) into
  `IntBoundedFormula.Provable Ax` under `dneSchemas L α ⊆ Ax` when `(→-R)` is unrestricted and
  multi-conclusion, `linSchemas L α ⊆ Ax` when `(com)`, `(rs)`, or `(ls)` is enabled, and
  `cdSchemas L α ⊆ Ax` or `dneSchemas L α ⊆ Ax` when `(∀-R_ms)`, `(∃-L_m)`, `(∀-R_mm)`, or
  `(∀-R_sm)` is enabled.
- `Papers.arxiv_2109_09591.fact_1_4_sound`: soundness of `∀HLJ` and `∀HLJ'` with respect to
  `∀INT` (`IntFOProvable`), including universal closures.
- `Papers.arxiv_2109_09591.fact_1_5_sound`: soundness of `∀HLJ + (∀-R_ms) + (com)` and
  `∀HLJ' + (∀-R_ms) + (com)` with respect to `∀GD` (`GdFOProvable`), including universal closures.
- `Papers.arxiv_2109_09591.sec1_exLM_com_sound`,
  `Papers.arxiv_2109_09591.rem_1_7_frobenius_int_valid`: soundness of `∀HLJ + (∃-L_m) + (com)`
  and `∀HLJ' + (∃-L_m) + (com)` with respect to `∀GD`, and `∀INT`-provability of the Frobenius
  schema.
- `Papers.arxiv_2109_09591.thm_2_3_fo_rs_sound`,
  `Papers.arxiv_2109_09591.thm_2_6_fo_ls_sound`: soundness of `∀HLJ' + (∀-R_ms) + (rs)` and
  `∀HLJ' + (∀-R_ms) + (ls)` with respect to `∀GD`, including universal closures.
- `Papers.arxiv_2109_09591.thm_3_2_com_sound`: soundness of `∀HLJ + (com)` and
  `∀HLJ' + (com)` with respect to `∀INT + LIN` (`LinFOProvable`), including universal closures.
- `Papers.arxiv_2109_09591.sec4_allRMm_exLM_sound`,
  `Papers.arxiv_2109_09591.sec4_allRSm_sound`,
  `Papers.arxiv_2109_09591.sec4_allRMm_exLM_com_sound`: soundness of `∀HLJ' + (∀-R_mm) + (∃-L_m)`
  and `∀HLJ' + (∀-R_sm)` with respect to `∀INT + CD`, and of `∀HLJ' + (∀-R_mm) + (∃-L_m) + (com)`
  with respect to `∀GD`.
- `Papers.arxiv_2109_09591.forallHlk_sound`: soundness of `HLK + Table 2` and `∀HLK` with
  respect to classical predicate logic `∀CL` (`ClFOProvable`), including universal closures.

## Source correspondence

- `proc.tex` (`arXiv:2109.09591v1`):
  - Section 1 (``): Fact 1.4(1)–(2) (``,
    `fact_1_4_sound`), Fact 1.5(1)–(2) (``, `fact_1_5_sound`),
    `(∃-L_m) + (com)` soundness (`sec1_exLM_com_sound`), and Remark 1.7
    (`rem_1_7_frobenius_int_valid`).
  - Section 2 (``): Theorem 2.3(2) (`thm_2_3_fo_rs_sound`) and
    Theorem 2.6(2) (`thm_2_6_fo_ls_sound`).
  - Section 3 (``): Theorem 3.2(1)–(2) (`thm_3_2_com_sound`) and classical
    `∀HLK` soundness (`forallHlk_sound`, Remark 3.5).
  - Section 4 (``): `(∀-R_mm) + (∃-L_m)` soundness
    (`sec4_allRMm_exLM_sound`), `(∀-R_sm)` soundness (`sec4_allRSm_sound`), and
    `(∀-R_mm) + (∃-L_m) + (com)` soundness (`sec4_allRMm_exLM_com_sound`).

## Formalization Notes

Soundness of `(∃-L_m)`, `(∀-R_mm)`, and `(∀-R_sm)` relies on the standard eigenvariable freshness
side conditions in `FOHyperDeriv` (`Defs.lean`), omitted from the displayed schemas on lines 337,
625, and 629 of `proc.tex` (`arXiv:2109.09591v1`); see `README.md#formalization-notes` and
`errata_quantifier_unrestricted_unsound` in `StrongSoundness.lean`.
-/

public section

universe u u' v

namespace Papers.arxiv_2109_09591

open FirstOrder FirstOrder.Language
open IntBoundedFormula

/-! ### 1. Heyting Propositional Lifting and Formula-Interpretation Bridges -/

section Helpers

variable {L : Language.{u, v}} {α : Type u'}

private abbrev pv {k : ℕ} (i : Fin k) : IntFormula (Fin k) := IntFormula.var i

private lemma provable_of_heyting {k : ℕ} {Ax : Set (L.IntFormula α)}
    (v : Fin k → L.IntFormula α) (θ : IntFormula (Fin k))
    (h : ∀ (H : Type) [HeytingAlgebra H] (w : Fin k → H), θ.eval w = ⊤) :
    Provable Ax (θ.toFirstOrder v) :=
  IntFormula.provable_toFirstOrder v
    (IntProvable.iff_forall_eval_eq_top.mpr fun H _ w _ ↦ h H w)

private lemma provable_imp_of_heyting {k : ℕ} {Ax : Set (L.IntFormula α)}
    (v : Fin k → L.IntFormula α) (a b : IntFormula (Fin k))
    (h : ∀ (H : Type) [HeytingAlgebra H] (w : Fin k → H), a.eval w ≤ b.eval w) :
    Provable Ax ((a.toFirstOrder v).imp (b.toFirstOrder v)) :=
  provable_of_heyting v (a.imp b) fun H _ w ↦ by
    rw [IntFormula.eval_imp, himp_eq_top_iff]; exact h H w

private lemma and_mono {Ax : Set (L.IntFormula α)} {A₁ A₂ B₁ B₂ : L.IntFormula α}
    (hA : Provable Ax (A₁.imp A₂)) (hB : Provable Ax (B₁.imp B₂)) :
    Provable Ax ((A₁.and B₁).imp (A₂.and B₂)) :=
  Provable.imp_and_iff.mpr
    ⟨Provable.imp_trans (.propC1 A₁ B₁) hA, Provable.imp_trans (.propC2 A₁ B₁) hB⟩

private lemma or_mono {Ax : Set (L.IntFormula α)} {A₁ A₂ B₁ B₂ : L.IntFormula α}
    (hA : Provable Ax (A₁.imp A₂)) (hB : Provable Ax (B₁.imp B₂)) :
    Provable Ax ((A₁.or B₁).imp (A₂.or B₂)) :=
  Provable.or_imp_iff.mpr
    ⟨Provable.imp_trans hA (.propD1 A₂ B₂), Provable.imp_trans hB (.propD2 A₂ B₂)⟩

private lemma imp_mono {Ax : Set (L.IntFormula α)} {A₁ A₂ B₁ B₂ : L.IntFormula α}
    (hA : Provable Ax (A₂.imp A₁)) (hB : Provable Ax (B₁.imp B₂)) :
    Provable Ax ((A₁.imp B₁).imp (A₂.imp B₂)) :=
  Provable.and_imp_iff.mp (Provable.imp_trans (and_mono (Provable.imp_refl (A₁.imp B₁)) hA)
    (Provable.imp_trans (Provable.and_imp_iff.mpr (Provable.imp_refl (A₁.imp B₁))) hB))

private lemma and_assoc_imp (Ax : Set (L.IntFormula α)) (A B C : L.IntFormula α) :
    Provable Ax ((A.and (B.and C)).imp ((A.and B).and C)) :=
  provable_imp_of_heyting ![A, B, C] ((pv 0).and ((pv 1).and (pv 2)))
    (((pv 0).and (pv 1)).and (pv 2)) fun _ _ w ↦ by simp [inf_assoc]

private lemma and_assoc_rev_imp (Ax : Set (L.IntFormula α)) (A B C : L.IntFormula α) :
    Provable Ax (((A.and B).and C).imp (A.and (B.and C))) :=
  provable_imp_of_heyting ![A, B, C] (((pv 0).and (pv 1)).and (pv 2))
    ((pv 0).and ((pv 1).and (pv 2))) fun _ _ w ↦ by simp [inf_assoc]

private lemma or_assoc_imp (Ax : Set (L.IntFormula α)) (A B C : L.IntFormula α) :
    Provable Ax ((A.or (B.or C)).imp ((A.or B).or C)) :=
  provable_imp_of_heyting ![A, B, C] ((pv 0).or ((pv 1).or (pv 2)))
    (((pv 0).or (pv 1)).or (pv 2)) fun _ _ w ↦ by simp [sup_assoc]

private lemma or_assoc_rev_imp (Ax : Set (L.IntFormula α)) (A B C : L.IntFormula α) :
    Provable Ax (((A.or B).or C).imp (A.or (B.or C))) :=
  provable_imp_of_heyting ![A, B, C] (((pv 0).or (pv 1)).or (pv 2))
    ((pv 0).or ((pv 1).or (pv 2))) fun _ _ w ↦ by simp [sup_assoc]

private lemma foBigAndList_cons_imp (Ax : Set (L.IntFormula α))
    (φ : L.IntFormula α) (Γ : List (L.IntFormula α)) :
    Provable Ax ((foBigAndList (φ :: Γ)).imp (φ.and (foBigAndList Γ))) := by
  cases Γ with
  | nil =>
    rw [foBigAndList_singleton, foBigAndList_nil]
    exact Provable.imp_and_iff.mpr ⟨Provable.imp_refl φ, .mp (.propI1 top φ) Provable.top⟩
  | cons _ _ => rw [foBigAndList_cons_cons]; exact Provable.imp_refl _

private lemma foBigAndList_imp_cons (Ax : Set (L.IntFormula α))
    (φ : L.IntFormula α) (Γ : List (L.IntFormula α)) :
    Provable Ax ((φ.and (foBigAndList Γ)).imp (foBigAndList (φ :: Γ))) := by
  cases Γ with
  | nil => rw [foBigAndList_singleton, foBigAndList_nil]; exact .propC1 φ top
  | cons _ _ => rw [foBigAndList_cons_cons]; exact Provable.imp_refl _

private lemma foBigAndList_append_imp (Ax : Set (L.IntFormula α))
    (Γ₁ Γ₂ : List (L.IntFormula α)) :
    Provable Ax ((foBigAndList (Γ₁ ++ Γ₂)).imp ((foBigAndList Γ₁).and (foBigAndList Γ₂))) := by
  induction Γ₁ with
  | nil =>
    rw [List.nil_append, foBigAndList_nil]
    exact Provable.imp_and_iff.mpr ⟨.mp (.propI1 top _) Provable.top, Provable.imp_refl _⟩
  | cons φ Γ₁ ih =>
    rw [List.cons_append]
    exact Provable.imp_trans (foBigAndList_cons_imp Ax φ (Γ₁ ++ Γ₂))
      (Provable.imp_trans (and_mono (Provable.imp_refl φ) ih)
        (Provable.imp_trans (and_assoc_imp Ax φ _ _)
          (and_mono (foBigAndList_imp_cons Ax φ Γ₁) (Provable.imp_refl _))))

private lemma foBigAndList_imp_append (Ax : Set (L.IntFormula α))
    (Γ₁ Γ₂ : List (L.IntFormula α)) :
    Provable Ax (((foBigAndList Γ₁).and (foBigAndList Γ₂)).imp (foBigAndList (Γ₁ ++ Γ₂))) := by
  induction Γ₁ with
  | nil => rw [List.nil_append, foBigAndList_nil]; exact .propC2 top (foBigAndList Γ₂)
  | cons φ Γ₁ ih =>
    rw [List.cons_append]
    exact Provable.imp_trans (and_mono (foBigAndList_cons_imp Ax φ Γ₁) (Provable.imp_refl _))
      (Provable.imp_trans (and_assoc_rev_imp Ax φ _ _)
        (Provable.imp_trans (and_mono (Provable.imp_refl φ) ih)
          (foBigAndList_imp_cons Ax φ (Γ₁ ++ Γ₂))))

private lemma foBigAndList_perm_imp (Ax : Set (L.IntFormula α))
    {Γ₁ Γ₂ : List (L.IntFormula α)} (h : Γ₁.Perm Γ₂) :
    Provable Ax ((foBigAndList Γ₁).imp (foBigAndList Γ₂)) := by
  induction h with
  | nil => exact Provable.imp_refl _
  | cons x _ ih =>
    exact Provable.imp_trans (foBigAndList_cons_imp Ax x _)
      (Provable.imp_trans (and_mono (Provable.imp_refl x) ih) (foBigAndList_imp_cons Ax x _))
  | swap x y l =>
    have hswap : Provable Ax ((y.and (x.and (foBigAndList l))).imp
        (x.and (y.and (foBigAndList l)))) :=
      provable_imp_of_heyting ![x, y, foBigAndList l]
        ((pv 1).and ((pv 0).and (pv 2))) ((pv 0).and ((pv 1).and (pv 2)))
        fun _ _ w ↦ by simp [inf_left_comm]
    exact Provable.imp_trans (foBigAndList_cons_imp Ax y _)
      (Provable.imp_trans (and_mono (Provable.imp_refl y) (foBigAndList_cons_imp Ax x l))
        (Provable.imp_trans hswap (Provable.imp_trans
          (and_mono (Provable.imp_refl x) (foBigAndList_imp_cons Ax y l))
          (foBigAndList_imp_cons Ax x _))))
  | trans _ _ ih₁ ih₂ => exact Provable.imp_trans ih₁ ih₂

private lemma foBigOrList_cons_imp (Ax : Set (L.IntFormula α))
    (φ : L.IntFormula α) (Δ : List (L.IntFormula α)) :
    Provable Ax ((foBigOrList (φ :: Δ)).imp (φ.or (foBigOrList Δ))) := by
  cases Δ with
  | nil => rw [foBigOrList_singleton, foBigOrList_nil]; exact .propD1 φ falsum
  | cons _ _ => rw [foBigOrList_cons_cons]; exact Provable.imp_refl _

private lemma foBigOrList_imp_cons (Ax : Set (L.IntFormula α))
    (φ : L.IntFormula α) (Δ : List (L.IntFormula α)) :
    Provable Ax ((φ.or (foBigOrList Δ)).imp (foBigOrList (φ :: Δ))) := by
  cases Δ with
  | nil =>
    rw [foBigOrList_singleton, foBigOrList_nil]
    exact Provable.or_imp_iff.mpr ⟨Provable.imp_refl φ, .propEFQ φ⟩
  | cons _ _ => rw [foBigOrList_cons_cons]; exact Provable.imp_refl _

private lemma foBigOrList_append_imp (Ax : Set (L.IntFormula α))
    (Δ₁ Δ₂ : List (L.IntFormula α)) :
    Provable Ax ((foBigOrList (Δ₁ ++ Δ₂)).imp ((foBigOrList Δ₁).or (foBigOrList Δ₂))) := by
  induction Δ₁ with
  | nil => rw [List.nil_append, foBigOrList_nil]; exact .propD2 falsum (foBigOrList Δ₂)
  | cons φ Δ₁ ih =>
    rw [List.cons_append]
    exact Provable.imp_trans (foBigOrList_cons_imp Ax φ (Δ₁ ++ Δ₂))
      (Provable.imp_trans (or_mono (Provable.imp_refl φ) ih)
        (Provable.imp_trans (or_assoc_imp Ax φ _ _)
          (or_mono (foBigOrList_imp_cons Ax φ Δ₁) (Provable.imp_refl _))))

private lemma foBigOrList_imp_append (Ax : Set (L.IntFormula α))
    (Δ₁ Δ₂ : List (L.IntFormula α)) :
    Provable Ax (((foBigOrList Δ₁).or (foBigOrList Δ₂)).imp (foBigOrList (Δ₁ ++ Δ₂))) := by
  induction Δ₁ with
  | nil =>
    rw [List.nil_append, foBigOrList_nil]
    exact Provable.or_imp_iff.mpr ⟨.propEFQ _, Provable.imp_refl _⟩
  | cons φ Δ₁ ih =>
    rw [List.cons_append]
    exact Provable.imp_trans (or_mono (foBigOrList_cons_imp Ax φ Δ₁) (Provable.imp_refl _))
      (Provable.imp_trans (or_assoc_rev_imp Ax φ _ _)
        (Provable.imp_trans (or_mono (Provable.imp_refl φ) ih)
          (foBigOrList_imp_cons Ax φ (Δ₁ ++ Δ₂))))

private lemma foBigOrList_perm_imp (Ax : Set (L.IntFormula α))
    {Δ₁ Δ₂ : List (L.IntFormula α)} (h : Δ₁.Perm Δ₂) :
    Provable Ax ((foBigOrList Δ₁).imp (foBigOrList Δ₂)) := by
  induction h with
  | nil => exact Provable.imp_refl _
  | cons x _ ih =>
    exact Provable.imp_trans (foBigOrList_cons_imp Ax x _)
      (Provable.imp_trans (or_mono (Provable.imp_refl x) ih) (foBigOrList_imp_cons Ax x _))
  | swap x y l =>
    have hswap : Provable Ax ((y.or (x.or (foBigOrList l))).imp
        (x.or (y.or (foBigOrList l)))) :=
      provable_imp_of_heyting ![x, y, foBigOrList l]
        ((pv 1).or ((pv 0).or (pv 2))) ((pv 0).or ((pv 1).or (pv 2)))
        fun _ _ w ↦ by simp [sup_left_comm]
    exact Provable.imp_trans (foBigOrList_cons_imp Ax y _)
      (Provable.imp_trans (or_mono (Provable.imp_refl y) (foBigOrList_cons_imp Ax x l))
        (Provable.imp_trans hswap (Provable.imp_trans
          (or_mono (Provable.imp_refl x) (foBigOrList_imp_cons Ax y l))
          (foBigOrList_imp_cons Ax x _))))
  | trans _ _ ih₁ ih₂ => exact Provable.imp_trans ih₁ ih₂

private lemma foHyper_cons_imp (Ax : Set (L.IntFormula α))
    (S : FOSequent L α) (G : FOHypersequent L α) :
    Provable Ax ((FOHypersequent.toFormula (S :: G)).imp (S.toFormula.or G.toFormula)) := by
  simp only [FOHypersequent.toFormula_def, List.map_cons]
  exact foBigOrList_cons_imp Ax _ _

private lemma foHyper_imp_cons (Ax : Set (L.IntFormula α))
    (S : FOSequent L α) (G : FOHypersequent L α) :
    Provable Ax ((S.toFormula.or G.toFormula).imp (FOHypersequent.toFormula (S :: G))) := by
  simp only [FOHypersequent.toFormula_def, List.map_cons]
  exact foBigOrList_imp_cons Ax _ _

private lemma foHyper_perm_imp (Ax : Set (L.IntFormula α))
    {G₁ G₂ : FOHypersequent L α} (h : G₁.Perm G₂) :
    Provable Ax (G₁.toFormula.imp G₂.toFormula) := by
  rw [FOHypersequent.toFormula_def, FOHypersequent.toFormula_def]
  exact foBigOrList_perm_imp Ax (h.map _)

private lemma seq_to_cons_andL (Ax : Set (L.IntFormula α))
    (ψ : L.IntFormula α) (Γ Δ : List (L.IntFormula α)) :
    Provable Ax ((FOSequent.toFormula (ψ :: Γ, Δ)).imp
      ((ψ.and (foBigAndList Γ)).imp (foBigOrList Δ))) := by
  rw [FOSequent.toFormula_mk]
  exact imp_mono (foBigAndList_imp_cons Ax ψ Γ) (Provable.imp_refl _)

private lemma seq_of_cons_andL (Ax : Set (L.IntFormula α))
    (ψ : L.IntFormula α) (Γ Δ : List (L.IntFormula α)) :
    Provable Ax (((ψ.and (foBigAndList Γ)).imp (foBigOrList Δ)).imp
      (FOSequent.toFormula (ψ :: Γ, Δ))) := by
  rw [FOSequent.toFormula_mk]
  exact imp_mono (foBigAndList_cons_imp Ax ψ Γ) (Provable.imp_refl _)

private lemma seq_to_append_orR (Ax : Set (L.IntFormula α))
    (Γ Δ : List (L.IntFormula α)) (ψ : L.IntFormula α) :
    Provable Ax ((FOSequent.toFormula (Γ, Δ ++ [ψ])).imp
      ((foBigAndList Γ).imp ((foBigOrList Δ).or ψ))) := by
  rw [FOSequent.toFormula_mk, ← foBigOrList_singleton ψ]
  exact imp_mono (Provable.imp_refl _) (foBigOrList_append_imp Ax Δ [ψ])

private lemma seq_of_append_orR (Ax : Set (L.IntFormula α))
    (Γ Δ : List (L.IntFormula α)) (ψ : L.IntFormula α) :
    Provable Ax (((foBigAndList Γ).imp ((foBigOrList Δ).or ψ)).imp
      (FOSequent.toFormula (Γ, Δ ++ [ψ]))) := by
  rw [FOSequent.toFormula_mk, ← foBigOrList_singleton ψ]
  exact imp_mono (Provable.imp_refl _) (foBigOrList_imp_append Ax Δ [ψ])

private lemma seq_to_append_andL (Ax : Set (L.IntFormula α))
    (Γ₁ Γ₂ Θ : List (L.IntFormula α)) :
    Provable Ax ((FOSequent.toFormula (Γ₁ ++ Γ₂, Θ)).imp
      (((foBigAndList Γ₁).and (foBigAndList Γ₂)).imp (foBigOrList Θ))) := by
  rw [FOSequent.toFormula_mk]
  exact imp_mono (foBigAndList_imp_append Ax Γ₁ Γ₂) (Provable.imp_refl _)

private lemma seq_of_append_andL (Ax : Set (L.IntFormula α))
    (Γ₁ Γ₂ Θ : List (L.IntFormula α)) :
    Provable Ax ((((foBigAndList Γ₁).and (foBigAndList Γ₂)).imp (foBigOrList Θ)).imp
      (FOSequent.toFormula (Γ₁ ++ Γ₂, Θ))) := by
  rw [FOSequent.toFormula_mk]
  exact imp_mono (foBigAndList_append_imp Ax Γ₁ Γ₂) (Provable.imp_refl _)

private lemma foHyper_step1 {Ax : Set (L.IntFormula α)}
    {S₁ S₂ : FOSequent L α} {G : FOHypersequent L α}
    (h : Provable Ax (S₁.toFormula.imp S₂.toFormula))
    (hd : Provable Ax (FOHypersequent.toFormula (S₁ :: G))) :
    Provable Ax (FOHypersequent.toFormula (S₂ :: G)) :=
  .mp (foHyper_imp_cons Ax S₂ G)
    (.mp (or_mono h (Provable.imp_refl G.toFormula))
      (.mp (foHyper_cons_imp Ax S₁ G) hd))

private lemma foHyper_monoL {Ax : Set (L.IntFormula α)}
    {Γ₁ Γ₂ Δ : List (L.IntFormula α)} {G : FOHypersequent L α}
    (h : Provable Ax ((foBigAndList Γ₂).imp (foBigAndList Γ₁)))
    (hd : Provable Ax (FOHypersequent.toFormula ((Γ₁, Δ) :: G))) :
    Provable Ax (FOHypersequent.toFormula ((Γ₂, Δ) :: G)) :=
  foHyper_step1 (by rw [FOSequent.toFormula_mk, FOSequent.toFormula_mk]
                    exact imp_mono h (Provable.imp_refl _)) hd

private lemma foHyper_monoR {Ax : Set (L.IntFormula α)}
    {Γ Δ₁ Δ₂ : List (L.IntFormula α)} {G : FOHypersequent L α}
    (h : Provable Ax ((foBigOrList Δ₁).imp (foBigOrList Δ₂)))
    (hd : Provable Ax (FOHypersequent.toFormula ((Γ, Δ₁) :: G))) :
    Provable Ax (FOHypersequent.toFormula ((Γ, Δ₂) :: G)) :=
  foHyper_step1 (by rw [FOSequent.toFormula_mk, FOSequent.toFormula_mk]
                    exact imp_mono (Provable.imp_refl _) h) hd

private lemma provable_or_step2 {Ax : Set (L.IntFormula α)} {A B C η : L.IntFormula α}
    (h : Provable Ax (A.imp (B.imp C))) (h₁ : Provable Ax (A.or η))
    (h₂ : Provable Ax (B.or η)) : Provable Ax (C.or η) := by
  have ht := provable_of_heyting (Ax := Ax) ![A, B, C, η]
    (((pv 0).imp ((pv 1).imp (pv 2))).imp
      (((pv 0).or (pv 3)).imp (((pv 1).or (pv 3)).imp ((pv 2).or (pv 3)))))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_or,
        IntFormula.eval_var, pv, himp_eq_top_iff, le_himp_iff]
      rw [inf_sup_left, sup_le_iff]
      refine ⟨?_, inf_le_right.trans le_sup_right⟩
      rw [inf_sup_left, inf_sup_right, sup_le_iff]
      refine ⟨le_sup_of_le_left ?_, le_sup_of_le_right (inf_le_left.trans inf_le_right)⟩
      calc ((w 0 ⇨ w 1 ⇨ w 2) ⊓ w 0) ⊓ w 1
        _ ≤ (w 1 ⇨ w 2) ⊓ w 1 := inf_le_inf_right _ himp_inf_le
        _ ≤ w 2 := himp_inf_le
  exact .mp (.mp (.mp ht h) h₁) h₂

private lemma foHyper_step2 {Ax : Set (L.IntFormula α)}
    {S₁ S₂ S₃ : FOSequent L α} {G : FOHypersequent L α}
    (h : Provable Ax (S₁.toFormula.imp (S₂.toFormula.imp S₃.toFormula)))
    (hd₁ : Provable Ax (FOHypersequent.toFormula (S₁ :: G)))
    (hd₂ : Provable Ax (FOHypersequent.toFormula (S₂ :: G))) :
    Provable Ax (FOHypersequent.toFormula (S₃ :: G)) :=
  .mp (foHyper_imp_cons Ax S₃ G)
    (provable_or_step2 h (.mp (foHyper_cons_imp Ax S₁ G) hd₁)
      (.mp (foHyper_cons_imp Ax S₂ G) hd₂))

private lemma foHyper_to_head {Ax : Set (L.IntFormula α)}
    {S : FOSequent L α} {A : L.IntFormula α} {G : FOHypersequent L α}
    (h : Provable Ax (S.toFormula.imp A))
    (hd : Provable Ax (FOHypersequent.toFormula (S :: G))) :
    Provable Ax (A.or G.toFormula) :=
  .mp (or_mono h (Provable.imp_refl G.toFormula)) (.mp (foHyper_cons_imp Ax S G) hd)

private lemma foHyper_of_head {Ax : Set (L.IntFormula α)}
    {S : FOSequent L α} {A : L.IntFormula α} {G : FOHypersequent L α}
    (h : Provable Ax (A.imp S.toFormula)) (hd : Provable Ax (A.or G.toFormula)) :
    Provable Ax (FOHypersequent.toFormula (S :: G)) :=
  .mp (foHyper_imp_cons Ax S G) (.mp (or_mono h (Provable.imp_refl G.toFormula)) hd)

private lemma foHyper_of_or_split {Ax : Set (L.IntFormula α)}
    {S₁ S₂ : FOSequent L α} {G : FOHypersequent L α}
    (hd : Provable Ax ((S₁.toFormula.or S₂.toFormula).or G.toFormula)) :
    Provable Ax (FOHypersequent.toFormula (S₁ :: S₂ :: G)) :=
  .mp (foHyper_imp_cons Ax S₁ (S₂ :: G))
    (.mp (or_mono (Provable.imp_refl S₁.toFormula) (foHyper_imp_cons Ax S₂ G))
      (.mp (or_assoc_rev_imp Ax S₁.toFormula S₂.toFormula G.toFormula) hd))

private lemma seq_cut_imp (Ax : Set (L.IntFormula α)) (δ : L.IntFormula α)
    (Γ₀ Γ₁ Δ₀ Δ₁ : List (L.IntFormula α)) :
    Provable Ax ((FOSequent.toFormula (Γ₀, Δ₀ ++ [δ])).imp
      ((FOSequent.toFormula (δ :: Γ₁, Δ₁)).imp
        (FOSequent.toFormula (Γ₀ ++ Γ₁, Δ₀ ++ Δ₁)))) := by
  have hcut := provable_of_heyting (Ax := Ax)
    ![foBigAndList Γ₀, foBigAndList Γ₁, foBigOrList Δ₀, foBigOrList Δ₁, δ]
    (((pv 0).imp ((pv 2).or (pv 4))).imp
      ((((pv 4).and (pv 1)).imp (pv 3)).imp (((pv 0).and (pv 1)).imp ((pv 2).or (pv 3)))))
    fun _ _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_and,
        IntFormula.eval_or, IntFormula.eval_var, pv, himp_eq_top_iff, le_himp_iff]
      calc ((w 0 ⇨ w 2 ⊔ w 4) ⊓ (w 4 ⊓ w 1 ⇨ w 3)) ⊓ (w 0 ⊓ w 1)
        _ = ((w 0 ⇨ w 2 ⊔ w 4) ⊓ w 0) ⊓ w 1 ⊓ (w 4 ⊓ w 1 ⇨ w 3) := by ac_rfl
        _ ≤ (w 2 ⊔ w 4) ⊓ w 1 ⊓ (w 4 ⊓ w 1 ⇨ w 3) :=
            inf_le_inf_right _ (inf_le_inf_right _ himp_inf_le)
        _ = (w 2 ⊓ w 1 ⊓ (w 4 ⊓ w 1 ⇨ w 3)) ⊔ ((w 4 ⊓ w 1) ⊓ (w 4 ⊓ w 1 ⇨ w 3)) := by
            rw [inf_sup_right, inf_sup_right]
        _ ≤ w 2 ⊔ w 3 := sup_le ((inf_le_left.trans inf_le_left).trans le_sup_left)
            (inf_himp_le.trans le_sup_right)
  have hR : Provable Ax ((((foBigAndList Γ₀).and (foBigAndList Γ₁)).imp
      ((foBigOrList Δ₀).or (foBigOrList Δ₁))).imp
      (FOSequent.toFormula (Γ₀ ++ Γ₁, Δ₀ ++ Δ₁))) := by
    rw [FOSequent.toFormula_mk]
    exact imp_mono (foBigAndList_append_imp Ax Γ₀ Γ₁) (foBigOrList_imp_append Ax Δ₀ Δ₁)
  exact Provable.imp_trans (seq_to_append_orR Ax Γ₀ Δ₀ δ)
    (Provable.imp_trans hcut (imp_mono (seq_to_cons_andL Ax δ Γ₁ Δ₁) hR))

private lemma seq_andR_imp (Ax : Set (L.IntFormula α))
    (φ₁ φ₂ : L.IntFormula α) (Γ Δ : List (L.IntFormula α)) :
    Provable Ax ((FOSequent.toFormula (Γ, Δ ++ [φ₁])).imp
      ((FOSequent.toFormula (Γ, Δ ++ [φ₂])).imp (FOSequent.toFormula (Γ, Δ ++ [φ₁.and φ₂])))) := by
  have hand := provable_of_heyting (Ax := Ax) ![foBigAndList Γ, foBigOrList Δ, φ₁, φ₂]
    (((pv 0).imp ((pv 1).or (pv 2))).imp (((pv 0).imp ((pv 1).or (pv 3))).imp
      ((pv 0).imp ((pv 1).or ((pv 2).and (pv 3))))))
    fun _ _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_or,
        IntFormula.eval_and, IntFormula.eval_var, pv, himp_eq_top_iff, le_himp_iff]
      rw [sup_inf_left]
      exact le_inf ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
        ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)
  exact Provable.imp_trans (seq_to_append_orR Ax Γ Δ φ₁)
    (Provable.imp_trans hand (imp_mono (seq_to_append_orR Ax Γ Δ φ₂)
      (seq_of_append_orR Ax Γ Δ (φ₁.and φ₂))))

private lemma seq_orL_imp (Ax : Set (L.IntFormula α))
    (φ₁ φ₂ : L.IntFormula α) (Γ Δ : List (L.IntFormula α)) :
    Provable Ax ((FOSequent.toFormula (φ₁ :: Γ, Δ)).imp
      ((FOSequent.toFormula (φ₂ :: Γ, Δ)).imp (FOSequent.toFormula (φ₁.or φ₂ :: Γ, Δ)))) := by
  have hor := provable_of_heyting (Ax := Ax) ![φ₁, φ₂, foBigAndList Γ, foBigOrList Δ]
    ((((pv 0).and (pv 2)).imp (pv 3)).imp ((((pv 1).and (pv 2)).imp (pv 3)).imp
      ((((pv 0).or (pv 1)).and (pv 2)).imp (pv 3))))
    fun _ _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_and,
        IntFormula.eval_or, IntFormula.eval_var, pv, himp_eq_top_iff, le_himp_iff,
        inf_sup_right, inf_sup_left]
      exact sup_le ((inf_le_inf_right (w 0 ⊓ w 2) inf_le_left).trans himp_inf_le)
        ((inf_le_inf_right (w 1 ⊓ w 2) inf_le_right).trans himp_inf_le)
  exact Provable.imp_trans (seq_to_cons_andL Ax φ₁ Γ Δ)
    (Provable.imp_trans hor (imp_mono (seq_to_cons_andL Ax φ₂ Γ Δ)
      (seq_of_cons_andL Ax (φ₁.or φ₂) Γ Δ)))

private lemma seq_impL_imp (Ax : Set (L.IntFormula α))
    (φ ψ : L.IntFormula α) (Γ Δ : List (L.IntFormula α)) :
    Provable Ax ((FOSequent.toFormula (Γ, Δ ++ [φ])).imp
      ((FOSequent.toFormula (ψ :: Γ, Δ)).imp (FOSequent.toFormula (φ.imp ψ :: Γ, Δ)))) := by
  have himpL := provable_of_heyting (Ax := Ax) ![φ, ψ, foBigAndList Γ, foBigOrList Δ]
    (((pv 2).imp ((pv 3).or (pv 0))).imp ((((pv 1).and (pv 2)).imp (pv 3)).imp
      ((((pv 0).imp (pv 1)).and (pv 2)).imp (pv 3))))
    fun _ _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_and,
        IntFormula.eval_or, IntFormula.eval_var, pv, himp_eq_top_iff, le_himp_iff]
      set g := w 2; set d := w 3; set a := w 0; set b := w 1
      calc ((g ⇨ d ⊔ a) ⊓ (b ⊓ g ⇨ d)) ⊓ ((a ⇨ b) ⊓ g)
        _ = ((g ⇨ d ⊔ a) ⊓ g) ⊓ (a ⇨ b) ⊓ g ⊓ (b ⊓ g ⇨ d) := by rw [← inf_idem g]; ac_rfl
        _ ≤ (d ⊔ a) ⊓ (a ⇨ b) ⊓ g ⊓ (b ⊓ g ⇨ d) :=
            inf_le_inf_right _ (inf_le_inf_right _ (inf_le_inf_right _ himp_inf_le))
        _ = ((d ⊓ (a ⇨ b)) ⊔ (a ⊓ (a ⇨ b))) ⊓ g ⊓ (b ⊓ g ⇨ d) := by rw [inf_sup_right]
        _ ≤ (d ⊔ b) ⊓ g ⊓ (b ⊓ g ⇨ d) := inf_le_inf_right _ (inf_le_inf_right _
            (sup_le (inf_le_left.trans le_sup_left) (inf_himp_le.trans le_sup_right)))
        _ = (d ⊓ g ⊓ (b ⊓ g ⇨ d)) ⊔ ((b ⊓ g) ⊓ (b ⊓ g ⇨ d)) := by
            rw [inf_sup_right, inf_sup_right]
        _ ≤ d := sup_le (inf_le_left.trans inf_le_left) inf_himp_le
  exact Provable.imp_trans (seq_to_append_orR Ax Γ Δ φ)
    (Provable.imp_trans himpL (imp_mono (seq_to_cons_andL Ax ψ Γ Δ)
      (seq_of_cons_andL Ax (φ.imp ψ) Γ Δ)))

end Helpers

/-! ### 2. General Inductive Soundness Theorem -/

section GeneralSoundness

/-- General syntactic soundness of first-order hypersequent derivations `FOHyperDeriv r G` into
`IntBoundedFormula.Provable Ax G.toFormula`:
- `hImp`: when `(→-R)` is unrestricted (`r.restrictedImpR = false`) and the calculus is
  multi-conclusion (`r.singleConclusion = false`), `dneSchemas L α ⊆ Ax`;
- `hLin`: Dummett prelinearity `linSchemas L α ⊆ Ax` whenever `(com)`, `(rs)`, or `(ls)` is
  enabled;
- `hCd`: either `cdSchemas L α ⊆ Ax` or `dneSchemas L α ⊆ Ax` whenever `(∀-R_ms)`, `(∃-L_m)`,
  `(∀-R_mm)`, or `(∀-R_sm)` is enabled. -/
theorem foHyperDeriv_sound {L : Language.{u, v}} {α : Type u'} {r : FOHyperRules}
    {Ax : Set (L.IntFormula α)}
    (hImp : (r.restrictedImpR = false ∧ r.singleConclusion = false) → dneSchemas L α ⊆ Ax)
    (hLin : (r.allowCom = true ∨ r.allowRs = true ∨ r.allowLs = true) → linSchemas L α ⊆ Ax)
    (hCd : (r.allowAllRMs = true ∨ r.allowExLM = true ∨ r.allowAllRMm = true ∨
      r.allowAllRSm = true) → cdSchemas L α ⊆ Ax ∨ dneSchemas L α ⊆ Ax)
    {G : FOHypersequent L α} (d : FOHyperDeriv r G) :
    Provable Ax G.toFormula := by
  induction d with
  | id φ =>
    rw [FOHypersequent.toFormula_singleton, FOSequent.toFormula_mk,
      foBigAndList_singleton, foBigOrList_singleton]
    exact Provable.imp_refl φ
  | bot φ =>
    rw [FOHypersequent.toFormula_singleton, FOSequent.toFormula_mk,
      foBigAndList_singleton, foBigOrList_singleton]
    exact .propEFQ φ
  | ew S _ _ ih =>
    exact .mp (foHyper_imp_cons Ax S _) (.mp (.propD2 S.toFormula _) ih)
  | @ec S G _ ih =>
    have hdup : Provable Ax ((S.toFormula.or (S.toFormula.or G.toFormula)).imp
        (S.toFormula.or G.toFormula)) :=
      provable_imp_of_heyting ![S.toFormula, G.toFormula]
        ((pv 0).or ((pv 0).or (pv 1))) ((pv 0).or (pv 1)) fun _ _ w ↦ by simp
    exact .mp (foHyper_imp_cons Ax S G) (.mp hdup
      (.mp (or_mono (Provable.imp_refl S.toFormula) (foHyper_cons_imp Ax S G))
        (.mp (foHyper_cons_imp Ax S (S :: G)) ih)))
  | ee G₁ S T G₂ _ ih =>
    exact .mp (foHyper_perm_imp Ax ((List.Perm.swap T S G₂).append_left G₁)) ih
  | iwL φ _ ih =>
    exact foHyper_monoL (Provable.imp_trans (foBigAndList_cons_imp Ax φ _) (.propC2 φ _)) ih
  | iwR ψ _ _ ih =>
    refine foHyper_monoR ?_ ih
    rw [← foBigOrList_singleton ψ]
    exact Provable.imp_trans (.propD1 _ _) (foBigOrList_imp_append Ax _ [ψ])
  | @icL φ Γ _ _ _ ih =>
    have hdup : Provable Ax ((φ.and (foBigAndList Γ)).imp
        (φ.and (φ.and (foBigAndList Γ)))) :=
      provable_imp_of_heyting ![φ, foBigAndList Γ]
        ((pv 0).and (pv 1)) ((pv 0).and ((pv 0).and (pv 1))) fun _ _ w ↦ by simp
    exact foHyper_monoL (Provable.imp_trans (foBigAndList_cons_imp Ax φ Γ)
      (Provable.imp_trans hdup (Provable.imp_trans
        (and_mono (Provable.imp_refl φ) (foBigAndList_imp_cons Ax φ Γ))
        (foBigAndList_imp_cons Ax φ _)))) ih
  | @icR ψ _ Δ _ _ _ ih =>
    have hdup : Provable Ax (((foBigOrList Δ).or (ψ.or ψ)).imp ((foBigOrList Δ).or ψ)) :=
      provable_imp_of_heyting ![foBigOrList Δ, ψ]
        ((pv 0).or ((pv 1).or (pv 1))) ((pv 0).or (pv 1)) fun _ _ w ↦ by simp
    refine foHyper_monoR ?_ ih
    exact Provable.imp_trans (foBigOrList_append_imp Ax Δ [ψ, ψ])
      (Provable.imp_trans (or_mono (Provable.imp_refl _) (foBigOrList_cons_imp Ax ψ [ψ]))
        (Provable.imp_trans hdup (foBigOrList_imp_append Ax Δ [ψ])))
  | ieL Γ₁ Γ₂ φ ψ _ ih =>
    exact foHyper_monoL (foBigAndList_perm_imp Ax ((List.Perm.swap φ ψ Γ₂).append_left Γ₁)) ih
  | ieR Δ₁ Δ₂ φ ψ _ _ ih =>
    exact foHyper_monoR (foBigOrList_perm_imp Ax ((List.Perm.swap ψ φ Δ₂).append_left Δ₁)) ih
  | @cut δ Γ₀ Γ₁ Δ₀ Δ₁ _ _ _ _ ih₁ ih₂ =>
    exact foHyper_step2 (seq_cut_imp Ax δ Γ₀ Γ₁ Δ₀ Δ₁) ih₁ ih₂
  | andL₁ φ₁ φ₂ _ ih =>
    exact foHyper_monoL (Provable.imp_trans (foBigAndList_cons_imp Ax (φ₁.and φ₂) _)
      (Provable.imp_trans (and_mono (.propC1 φ₁ φ₂) (Provable.imp_refl _))
        (foBigAndList_imp_cons Ax φ₁ _))) ih
  | andL₂ φ₁ φ₂ _ ih =>
    exact foHyper_monoL (Provable.imp_trans (foBigAndList_cons_imp Ax (φ₁.and φ₂) _)
      (Provable.imp_trans (and_mono (.propC2 φ₁ φ₂) (Provable.imp_refl _))
        (foBigAndList_imp_cons Ax φ₂ _))) ih
  | @andR φ₁ φ₂ Γ Δ _ _ _ _ ih₁ ih₂ =>
    exact foHyper_step2 (seq_andR_imp Ax φ₁ φ₂ Γ Δ) ih₁ ih₂
  | @orL φ₁ φ₂ Γ Δ _ _ _ ih₁ ih₂ =>
    exact foHyper_step2 (seq_orL_imp Ax φ₁ φ₂ Γ Δ) ih₁ ih₂
  | orR₁ φ₁ φ₂ _ _ ih =>
    refine foHyper_monoR ?_ ih
    exact Provable.imp_trans (foBigOrList_append_imp Ax _ [φ₁])
      (Provable.imp_trans (or_mono (Provable.imp_refl _) (.propD1 φ₁ φ₂))
        (foBigOrList_imp_append Ax _ [φ₁.or φ₂]))
  | orR₂ φ₁ φ₂ _ _ ih =>
    refine foHyper_monoR ?_ ih
    exact Provable.imp_trans (foBigOrList_append_imp Ax _ [φ₂])
      (Provable.imp_trans (or_mono (Provable.imp_refl _) (.propD2 φ₁ φ₂))
        (foBigOrList_imp_append Ax _ [φ₁.or φ₂]))
  | @impL φ ψ Γ Δ G' _ _ ih₁ ih₂ =>
    have ih₁' : Provable Ax (FOHypersequent.toFormula ((Γ, Δ ++ [φ]) :: G')) := by
      cases hsc : r.singleConclusion
      · simpa [hsc] using ih₁
      · simp only [hsc, ↓reduceIte, List.nil_append] at ih₁
        refine foHyper_monoR ?_ ih₁
        rw [foBigOrList_singleton, ← foBigOrList_singleton φ]
        exact Provable.imp_trans (.propD2 (foBigOrList Δ) φ) (foBigOrList_imp_append Ax Δ [φ])
    exact foHyper_step2 (seq_impL_imp Ax φ ψ Γ Δ) ih₁' ih₂
  | @impR φ ψ Γ Δ G h _ ih =>
    by_cases hri : r.restrictedImpR = true ∨ r.singleConclusion = true
    · have hΔ := h hri
      subst hΔ
      simp only [List.nil_append] at ih ⊢
      refine foHyper_step1 ?_ ih
      rw [FOSequent.toFormula_mk, FOSequent.toFormula_mk, foBigOrList_singleton,
        foBigOrList_singleton]
      have hcur : Provable Ax (((φ.and (foBigAndList Γ)).imp ψ).imp
          ((foBigAndList Γ).imp (φ.imp ψ))) :=
        provable_imp_of_heyting ![φ, foBigAndList Γ, ψ]
          (((pv 0).and (pv 1)).imp (pv 2)) ((pv 1).imp ((pv 0).imp (pv 2))) fun _ _ w ↦ by
            simp only [IntFormula.eval_imp, IntFormula.eval_and,
              IntFormula.eval_var, pv, le_himp_iff]
            rw [inf_assoc, inf_comm (w 1)]
            exact himp_inf_le
      exact Provable.imp_trans (imp_mono (foBigAndList_imp_cons Ax φ Γ) (Provable.imp_refl ψ)) hcur
    · have hfalse : r.restrictedImpR = false ∧ r.singleConclusion = false := by
        revert hri
        cases r.restrictedImpR <;> cases r.singleConclusion <;> simp
      have hdne : dneSchemas L α ⊆ Ax := hImp hfalse
      refine foHyper_step1 ?_ ih
      have h1 : Provable Ax ((FOSequent.toFormula (φ :: Γ, Δ ++ [ψ])).imp
          ((φ.and (foBigAndList Γ)).imp ((foBigOrList Δ).or ψ))) :=
        Provable.imp_trans (seq_to_cons_andL Ax φ Γ (Δ ++ [ψ]))
          (imp_mono (Provable.imp_refl _)
            (by rw [← foBigOrList_singleton ψ]; exact foBigOrList_append_imp Ax Δ [ψ]))
      have hcur : Provable Ax (((φ.and (foBigAndList Γ)).imp ((foBigOrList Δ).or ψ)).imp
          ((foBigAndList Γ).imp (φ.imp ((foBigOrList Δ).or ψ)))) :=
        provable_imp_of_heyting ![φ, foBigAndList Γ, (foBigOrList Δ).or ψ]
          (((pv 0).and (pv 1)).imp (pv 2)) ((pv 1).imp ((pv 0).imp (pv 2))) fun _ _ w ↦ by
            simp only [IntFormula.eval_imp, IntFormula.eval_and,
              IntFormula.eval_var, pv, le_himp_iff]
            rw [inf_assoc, inf_comm (w 1)]
            exact himp_inf_le
      have hexp : Provable Ax (((foBigAndList Γ).imp (φ.imp ((foBigOrList Δ).or ψ))).imp
          ((foBigAndList Γ).imp ((foBigOrList Δ).or (φ.imp ψ)))) :=
        imp_mono (Provable.imp_refl _) (provable_imp_or_export_of_dne hdne φ (foBigOrList Δ) ψ)
      exact Provable.imp_trans h1
        (Provable.imp_trans hcur (Provable.imp_trans hexp (seq_of_append_orR Ax Γ Δ (φ.imp ψ))))
  | @allL φ t Γ Δ G _ ih =>
    exact foHyper_of_head (seq_of_cons_andL Ax φ.all Γ Δ)
      (provable_allL_or t (foHyper_to_head (seq_to_cons_andL Ax (φ.substLast t) Γ Δ) ih))
  | @allRSs _ x φ Γ hΓ _ ih =>
    rw [FOHypersequent.toFormula_singleton, FOSequent.toFormula_mk, foBigOrList_singleton] at ih ⊢
    exact provable_allR_ss x (notMem_freeVarFinset_foBigAndList hΓ) ih
  | @exLs _ x φ Γ Δ hΓ hΔ _ ih =>
    rw [FOHypersequent.toFormula_singleton] at ih ⊢
    exact .mp (seq_of_cons_andL Ax (φ.abstractVar x).ex Γ Δ)
      (provable_exL_s x (notMem_freeVarFinset_foBigAndList hΓ)
        (notMem_freeVarFinset_foBigOrList hΔ) (.mp (seq_to_cons_andL Ax φ Γ Δ) ih))
  | @exR φ t Γ Δ G _ _ ih =>
    exact foHyper_of_head (seq_of_append_orR Ax Γ Δ φ.ex)
      (provable_exR_or t (foHyper_to_head (seq_to_append_orR Ax Γ Δ (φ.substLast t)) ih))
  | @allRMs _ x φ Γ G hr hΓ hG _ ih =>
    have h1 : Provable Ax (((foBigAndList Γ).imp φ).or G.toFormula) := by
      have h' := foHyper_to_head (Provable.imp_refl (FOSequent.toFormula (Γ, [φ]))) ih
      rwa [FOSequent.toFormula_mk, foBigOrList_singleton] at h'
    have hcdFn := (hCd (Or.inl hr)).elim provable_cdFormula_of_subset
      provable_cdFormula_of_dne_subset
    have h2 := provable_allR_ms hcdFn x (notMem_freeVarFinset_foBigAndList hΓ)
      (notMem_freeVarFinset_toFormula hG) h1
    rw [← foBigOrList_singleton (φ.abstractVar x).all, ← FOSequent.toFormula_mk] at h2
    exact foHyper_of_head (Provable.imp_refl _) h2
  | @exLM _ x φ Γ Δ G hr hΓ hΔ hG _ ih =>
    have hcdFn := (hCd (Or.inr (Or.inl hr))).elim provable_cdFormula_of_subset
      provable_cdFormula_of_dne_subset
    exact foHyper_of_head (seq_of_cons_andL Ax (φ.abstractVar x).ex Γ Δ)
      (provable_exL_m hcdFn x (notMem_freeVarFinset_foBigAndList hΓ)
        (notMem_freeVarFinset_foBigOrList hΔ) (notMem_freeVarFinset_toFormula hG)
        (foHyper_to_head (seq_to_cons_andL Ax φ Γ Δ) ih))
  | @allRMm _ x φ Γ Δ G hr _ hΓ hΔ hG _ ih =>
    have hcdFn := (hCd (Or.inr (Or.inr (Or.inl hr)))).elim provable_cdFormula_of_subset
      provable_cdFormula_of_dne_subset
    exact foHyper_of_head (seq_of_append_orR Ax Γ Δ (φ.abstractVar x).all)
      (provable_allR_mm hcdFn x (notMem_freeVarFinset_foBigAndList hΓ)
        (notMem_freeVarFinset_foBigOrList hΔ) (notMem_freeVarFinset_toFormula hG)
        (foHyper_to_head (seq_to_append_orR Ax Γ Δ φ) ih))
  | @allRSm _ x φ Γ Δ hr _ hΓ hΔ _ ih =>
    have hcdFn := (hCd (Or.inr (Or.inr (Or.inr hr)))).elim provable_cdFormula_of_subset
      provable_cdFormula_of_dne_subset
    rw [FOHypersequent.toFormula_singleton] at ih ⊢
    exact .mp (seq_of_append_orR Ax Γ Δ (φ.abstractVar x).all)
      (provable_allR_sm hcdFn x (notMem_freeVarFinset_foBigAndList hΓ)
        (notMem_freeVarFinset_foBigOrList hΔ) (.mp (seq_to_append_orR Ax Γ Δ φ) ih))
  | @com Γ Δ Γ' Δ' Θ Θ' G hc _ _ ih₁ ih₂ =>
    have hcom := provable_com_or (hLin (Or.inl hc))
      (foHyper_to_head (seq_to_append_andL Ax Γ Δ Θ) ih₁)
      (foHyper_to_head (seq_to_append_andL Ax Γ' Δ' Θ') ih₂)
    exact .mp (foHyper_imp_cons Ax (Γ ++ Δ', Θ) ((Γ' ++ Δ, Θ') :: G))
      (.mp (or_mono (seq_of_append_andL Ax Γ Δ' Θ)
        (Provable.imp_trans (or_mono (seq_of_append_andL Ax Γ' Δ Θ')
          (Provable.imp_refl G.toFormula)) (foHyper_imp_cons Ax (Γ' ++ Δ, Θ') G))) hcom)
  | @rs Γ Δ₁ Δ₂ G hr _ ih =>
    have hseq : Provable Ax ((FOSequent.toFormula (Γ, Δ₁ ++ Δ₂)).imp
        ((foBigAndList Γ).imp ((foBigOrList Δ₁).or (foBigOrList Δ₂)))) := by
      rw [FOSequent.toFormula_mk]
      exact imp_mono (Provable.imp_refl _) (foBigOrList_append_imp Ax Δ₁ Δ₂)
    exact foHyper_of_or_split
      (provable_rs_or (hLin (Or.inr (Or.inl hr))) (foHyper_to_head hseq ih))
  | @ls Γ₁ Γ₂ Δ G hr _ ih =>
    exact foHyper_of_or_split (provable_ls_or (hLin (Or.inr (Or.inr hr)))
      (foHyper_to_head (seq_to_append_andL Ax Γ₁ Γ₂ Δ) ih))

/-- General syntactic soundness of `FOHyperProves r G` into `IntBoundedFormula.Provable Ax`. -/
theorem foHyperProves_sound {L : Language.{u, v}} {α : Type u'} {r : FOHyperRules}
    {Ax : Set (L.IntFormula α)}
    (hImp : (r.restrictedImpR = false ∧ r.singleConclusion = false) → dneSchemas L α ⊆ Ax)
    (hLin : (r.allowCom = true ∨ r.allowRs = true ∨ r.allowLs = true) → linSchemas L α ⊆ Ax)
    (hCd : (r.allowAllRMs = true ∨ r.allowExLM = true ∨ r.allowAllRMm = true ∨
      r.allowAllRSm = true) → cdSchemas L α ⊆ Ax ∨ dneSchemas L α ⊆ Ax)
    {G : FOHypersequent L α} (h : FOHyperProves r G) :
    Provable Ax G.toFormula := by
  rcases foHyperProves_iff.mp h with ⟨d⟩
  exact foHyperDeriv_sound hImp hLin hCd d

/-- Universal-closure soundness of `FOHyperProves r G` into `IntBoundedFormula.Provable Ax`. -/
theorem foHyperProves_sound_univCloseList {L : Language.{u, v}} {α : Type u'} [DecidableEq α]
    {r : FOHyperRules} {Ax : Set (L.IntFormula α)}
    (hImp : (r.restrictedImpR = false ∧ r.singleConclusion = false) → dneSchemas L α ⊆ Ax)
    (hLin : (r.allowCom = true ∨ r.allowRs = true ∨ r.allowLs = true) → linSchemas L α ⊆ Ax)
    (hCd : (r.allowAllRMs = true ∨ r.allowExLM = true ∨ r.allowAllRMm = true ∨
      r.allowAllRSm = true) → cdSchemas L α ⊆ Ax ∨ dneSchemas L α ⊆ Ax)
    (xs : List α) {G : FOHypersequent L α} (h : FOHyperProves r G) :
    Provable Ax (G.toFormula.univCloseList xs) :=
  (provable_univCloseList_iff Ax G.toFormula xs).mpr (foHyperProves_sound hImp hLin hCd h)

end GeneralSoundness

/-! ### 3. Soundness Theorems for Named First-Order Hypersequent Calculi -/

section PaperSoundness

private lemma not_false_false_of_restricted {r : FOHyperRules}
    (hImp : r.restrictedImpR = true ∨ r.singleConclusion = true)
    (hfalse : r.restrictedImpR = false ∧ r.singleConclusion = false) : False := by
  rcases hImp with h | h
  · exact absurd (hfalse.1.symm.trans h) (by decide)
  · exact absurd (hfalse.2.symm.trans h) (by decide)

private lemma sound_int_pair {L : Language.{u, v}} {α : Type u'} (r : FOHyperRules)
    (hImp : r.restrictedImpR = true ∨ r.singleConclusion = true)
    (hNoLin : r.allowCom = false ∧ r.allowRs = false ∧ r.allowLs = false)
    (hNoCd : r.allowAllRMs = false ∧ r.allowExLM = false ∧ r.allowAllRMm = false ∧
      r.allowAllRSm = false)
    (G : FOHypersequent L α) (h : FOHyperProves r G) :
    IntFOProvable L α G.toFormula ∧
      ∀ [DecidableEq α] (xs : List α), IntFOProvable L α (G.toFormula.univCloseList xs) := by
  have hImp' : (r.restrictedImpR = false ∧ r.singleConclusion = false) →
      dneSchemas L α ⊆ (∅ : Set (L.IntFormula α)) :=
    fun hfalse ↦ False.elim (not_false_false_of_restricted hImp hfalse)
  have hLin : (r.allowCom = true ∨ r.allowRs = true ∨ r.allowLs = true) →
      linSchemas L α ⊆ (∅ : Set (L.IntFormula α)) := by
    rintro (hc | hs | hl)
    · exact absurd (hNoLin.1.symm.trans hc) (by decide)
    · exact absurd (hNoLin.2.1.symm.trans hs) (by decide)
    · exact absurd (hNoLin.2.2.symm.trans hl) (by decide)
  have hCd : (r.allowAllRMs = true ∨ r.allowExLM = true ∨ r.allowAllRMm = true ∨
      r.allowAllRSm = true) →
      cdSchemas L α ⊆ (∅ : Set (L.IntFormula α)) ∨
        dneSchemas L α ⊆ (∅ : Set (L.IntFormula α)) := by
    rintro (h1 | h2 | h3 | h4)
    · exact absurd (hNoCd.1.symm.trans h1) (by decide)
    · exact absurd (hNoCd.2.1.symm.trans h2) (by decide)
    · exact absurd (hNoCd.2.2.1.symm.trans h3) (by decide)
    · exact absurd (hNoCd.2.2.2.symm.trans h4) (by decide)
  exact ⟨intFOProvable_iff.mpr (foHyperProves_sound hImp' hLin hCd h),
    fun xs ↦ intFOProvable_iff.mpr (foHyperProves_sound_univCloseList hImp' hLin hCd xs h)⟩

private lemma sound_lin_pair {L : Language.{u, v}} {α : Type u'} (r : FOHyperRules)
    (hImp : r.restrictedImpR = true ∨ r.singleConclusion = true)
    (hNoCd : r.allowAllRMs = false ∧ r.allowExLM = false ∧ r.allowAllRMm = false ∧
      r.allowAllRSm = false)
    (G : FOHypersequent L α) (h : FOHyperProves r G) :
    LinFOProvable L α G.toFormula ∧
      ∀ [DecidableEq α] (xs : List α), LinFOProvable L α (G.toFormula.univCloseList xs) := by
  have hImp' : (r.restrictedImpR = false ∧ r.singleConclusion = false) →
      dneSchemas L α ⊆ linSchemas L α :=
    fun hfalse ↦ False.elim (not_false_false_of_restricted hImp hfalse)
  have hCd : (r.allowAllRMs = true ∨ r.allowExLM = true ∨ r.allowAllRMm = true ∨
      r.allowAllRSm = true) →
      cdSchemas L α ⊆ linSchemas L α ∨ dneSchemas L α ⊆ linSchemas L α := by
    rintro (h1 | h2 | h3 | h4)
    · exact absurd (hNoCd.1.symm.trans h1) (by decide)
    · exact absurd (hNoCd.2.1.symm.trans h2) (by decide)
    · exact absurd (hNoCd.2.2.1.symm.trans h3) (by decide)
    · exact absurd (hNoCd.2.2.2.symm.trans h4) (by decide)
  exact ⟨linFOProvable_iff.mpr (foHyperProves_sound hImp' (fun _ ↦ Set.Subset.rfl) hCd h),
    fun xs ↦ linFOProvable_iff.mpr
      (foHyperProves_sound_univCloseList hImp' (fun _ ↦ Set.Subset.rfl) hCd xs h)⟩

private lemma sound_cd_pair {L : Language.{u, v}} {α : Type u'} (r : FOHyperRules)
    (hImp : r.restrictedImpR = true ∨ r.singleConclusion = true)
    (hNoLin : r.allowCom = false ∧ r.allowRs = false ∧ r.allowLs = false)
    (G : FOHypersequent L α) (h : FOHyperProves r G) :
    Provable (cdSchemas L α) G.toFormula ∧
      ∀ [DecidableEq α] (xs : List α), Provable (cdSchemas L α) (G.toFormula.univCloseList xs) := by
  have hImp' : (r.restrictedImpR = false ∧ r.singleConclusion = false) →
      dneSchemas L α ⊆ cdSchemas L α :=
    fun hfalse ↦ False.elim (not_false_false_of_restricted hImp hfalse)
  have hLin : (r.allowCom = true ∨ r.allowRs = true ∨ r.allowLs = true) →
      linSchemas L α ⊆ cdSchemas L α := by
    rintro (hc | hs | hl)
    · exact absurd (hNoLin.1.symm.trans hc) (by decide)
    · exact absurd (hNoLin.2.1.symm.trans hs) (by decide)
    · exact absurd (hNoLin.2.2.symm.trans hl) (by decide)
  exact ⟨foHyperProves_sound hImp' hLin (fun _ ↦ Or.inl Set.Subset.rfl) h,
    fun xs ↦ foHyperProves_sound_univCloseList hImp' hLin (fun _ ↦ Or.inl Set.Subset.rfl) xs h⟩

private lemma sound_gd_pair {L : Language.{u, v}} {α : Type u'} (r : FOHyperRules)
    (hImp : r.restrictedImpR = true ∨ r.singleConclusion = true)
    (G : FOHypersequent L α) (h : FOHyperProves r G) :
    GdFOProvable L α G.toFormula ∧
      ∀ [DecidableEq α] (xs : List α), GdFOProvable L α (G.toFormula.univCloseList xs) :=
  let hImp' : (r.restrictedImpR = false ∧ r.singleConclusion = false) →
      dneSchemas L α ⊆ linSchemas L α ∪ cdSchemas L α :=
    fun hfalse ↦ False.elim (not_false_false_of_restricted hImp hfalse)
  ⟨gdFOProvable_iff.mpr (foHyperProves_sound hImp' (fun _ ↦ Set.subset_union_left)
    (fun _ ↦ Or.inl Set.subset_union_right) h),
   fun xs ↦ gdFOProvable_iff.mpr (foHyperProves_sound_univCloseList hImp'
     (fun _ ↦ Set.subset_union_left) (fun _ ↦ Or.inl Set.subset_union_right) xs h)⟩

private lemma sound_cl_pair {L : Language.{u, v}} {α : Type u'} (r : FOHyperRules)
    (hNoLin : r.allowCom = false ∧ r.allowRs = false ∧ r.allowLs = false)
    (G : FOHypersequent L α) (h : FOHyperProves r G) :
    ClFOProvable L α G.toFormula ∧
      ∀ [DecidableEq α] (xs : List α), ClFOProvable L α (G.toFormula.univCloseList xs) := by
  have hLin : (r.allowCom = true ∨ r.allowRs = true ∨ r.allowLs = true) →
      linSchemas L α ⊆ dneSchemas L α := by
    rintro (hc | hs | hl)
    · exact absurd (hNoLin.1.symm.trans hc) (by decide)
    · exact absurd (hNoLin.2.1.symm.trans hs) (by decide)
    · exact absurd (hNoLin.2.2.symm.trans hl) (by decide)
  exact ⟨clFOProvable_iff.mpr
      (foHyperProves_sound (fun _ ↦ Set.Subset.rfl) hLin (fun _ ↦ Or.inr Set.Subset.rfl) h),
    fun xs ↦ clFOProvable_iff.mpr (foHyperProves_sound_univCloseList
      (fun _ ↦ Set.Subset.rfl) hLin (fun _ ↦ Or.inr Set.Subset.rfl) xs h)⟩

/-- **Fact 1.4(1)–(2)** (`arXiv:2109.09591v1`, Section 1, ``):
Soundness of `∀HLJ` and `∀HLJ'` with respect to intuitionistic predicate logic `∀INT`
(`IntFOProvable`), for both open hypersequent translations and their universal closures. -/
theorem fact_1_4_sound {L : Language.{u, v}} {α : Type u'} :
    (∀ G : FOHypersequent L α, FOHyperProves forallHljRules G →
      IntFOProvable L α G.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), IntFOProvable L α (G.toFormula.univCloseList xs)) ∧
    (∀ G : FOHypersequent L α, FOHyperProves forallHlj'Rules G →
      IntFOProvable L α G.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), IntFOProvable L α (G.toFormula.univCloseList xs)) :=
  ⟨sound_int_pair forallHljRules (by decide) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩,
   sound_int_pair forallHlj'Rules (by decide) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Fact 1.5(1)–(2)** (`arXiv:2109.09591v1`, Section 1, ``):
Soundness of `∀HLJ + (∀-R_ms) + (com)` and `∀HLJ' + (∀-R_ms) + (com)` with respect to
Gödel–Dummett predicate logic `∀GD` (`GdFOProvable`), including universal closures. -/
theorem fact_1_5_sound {L : Language.{u, v}} {α : Type u'} :
    (∀ G : FOHypersequent L α, FOHyperProves forallHljAllRMsComRules G →
      GdFOProvable L α G.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), GdFOProvable L α (G.toFormula.univCloseList xs)) ∧
    (∀ G : FOHypersequent L α, FOHyperProves forallHlj'AllRMsComRules G →
      GdFOProvable L α G.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), GdFOProvable L α (G.toFormula.univCloseList xs)) :=
  ⟨sound_gd_pair forallHljAllRMsComRules (by decide),
   sound_gd_pair forallHlj'AllRMsComRules (by decide)⟩

/-- **Section 1 `(∃-L_m) + (com)` Soundness** (`arXiv:2109.09591v1`, Section 1):
Soundness of `∀HLJ + (∃-L_m) + (com)` and `∀HLJ' + (∃-L_m) + (com)` with respect to
Gödel–Dummett predicate logic `∀GD` (`GdFOProvable`), including universal closures. -/
theorem sec1_exLM_com_sound {L : Language.{u, v}} {α : Type u'} :
    (∀ G : FOHypersequent L α, FOHyperProves forallHljExLMComRules G →
      GdFOProvable L α G.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), GdFOProvable L α (G.toFormula.univCloseList xs)) ∧
    (∀ G : FOHypersequent L α, FOHyperProves forallHlj'ExLMComRules G →
      GdFOProvable L α G.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), GdFOProvable L α (G.toFormula.univCloseList xs)) :=
  ⟨sound_gd_pair forallHljExLMComRules (by decide),
   sound_gd_pair forallHlj'ExLMComRules (by decide)⟩

/-- **Remark 1.7 (`∀INT`-provability of Frobenius)** (`arXiv:2109.09591v1`, Section 1):
For every formula `φ` without the bound variable `x` and every `1`-bound formula `ψ`, the Frobenius
implication `(φ ∧ ∃ x, ψ(x)) → ∃ x, (φ ∧ ψ(x))` is `∀INT`-provable. -/
theorem rem_1_7_frobenius_int_valid {L : Language.{u, v}} {α : Type u'} :
    ∀ (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1),
      IntFOProvable L α (frobeniusFormula φ ψ) :=
  fun φ ψ ↦ intFOProvable_iff.mpr (provable_frobenius φ ψ)

/-- **Theorem 2.3(2)** (`arXiv:2109.09591v1`, Section 2):
Soundness of `∀HLJ' + (∀-R_ms) + (rs)` with respect to Gödel–Dummett predicate logic `∀GD`
(`GdFOProvable`), for both open hypersequents and their universal closures. -/
theorem thm_2_3_fo_rs_sound {L : Language.{u, v}} {α : Type u'} (G : FOHypersequent L α)
    (h : FOHyperProves forallHlj'AllRMsRsRules G) :
    GdFOProvable L α G.toFormula ∧
      ∀ [DecidableEq α] (xs : List α), GdFOProvable L α (G.toFormula.univCloseList xs) :=
  sound_gd_pair forallHlj'AllRMsRsRules (by decide) G h

/-- **Theorem 2.6(2)** (`arXiv:2109.09591v1`, Section 2):
Soundness of `∀HLJ' + (∀-R_ms) + (ls)` with respect to Gödel–Dummett predicate logic `∀GD`
(`GdFOProvable`), for both open hypersequents and their universal closures. -/
theorem thm_2_6_fo_ls_sound {L : Language.{u, v}} {α : Type u'} (G : FOHypersequent L α)
    (h : FOHyperProves forallHlj'AllRMsLsRules G) :
    GdFOProvable L α G.toFormula ∧
      ∀ [DecidableEq α] (xs : List α), GdFOProvable L α (G.toFormula.univCloseList xs) :=
  sound_gd_pair forallHlj'AllRMsLsRules (by decide) G h

/-- **Theorem 3.2(1)–(2)** (`arXiv:2109.09591v1`, Section 3):
Soundness of `∀HLJ + (com)` and `∀HLJ' + (com)` with respect to `∀INT + LIN` (`LinFOProvable`),
including universal closures. -/
theorem thm_3_2_com_sound {L : Language.{u, v}} {α : Type u'} :
    (∀ G : FOHypersequent L α, FOHyperProves forallHljComRules G →
      LinFOProvable L α G.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), LinFOProvable L α (G.toFormula.univCloseList xs)) ∧
    (∀ G : FOHypersequent L α, FOHyperProves forallHlj'ComRules G →
      LinFOProvable L α G.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), LinFOProvable L α (G.toFormula.univCloseList xs)) :=
  ⟨sound_lin_pair forallHljComRules (by decide) ⟨rfl, rfl, rfl, rfl⟩,
   sound_lin_pair forallHlj'ComRules (by decide) ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Section 4 `(∀-R_mm) + (∃-L_m)` Soundness** (`arXiv:2109.09591v1`, Section 4):
Soundness of `∀HLJ' + (∀-R_mm) + (∃-L_m)` with respect to `∀INT + CD`
(`IntBoundedFormula.Provable (cdSchemas L α)`), including universal closures. -/
theorem sec4_allRMm_exLM_sound {L : Language.{u, v}} {α : Type u'} (G : FOHypersequent L α)
    (h : FOHyperProves forallHlj'AllRMmExLMRules G) :
    Provable (cdSchemas L α) G.toFormula ∧
      ∀ [DecidableEq α] (xs : List α),
        Provable (cdSchemas L α) (G.toFormula.univCloseList xs) :=
  sound_cd_pair forallHlj'AllRMmExLMRules (by decide) ⟨rfl, rfl, rfl⟩ G h

/-- **Section 4 `(∀-R_sm)` Soundness** (`arXiv:2109.09591v1`, Section 4):
Soundness of `∀HLJ' + (∀-R_sm)` with respect to `∀INT + CD`
(`IntBoundedFormula.Provable (cdSchemas L α)`), including universal closures. -/
theorem sec4_allRSm_sound {L : Language.{u, v}} {α : Type u'} (G : FOHypersequent L α)
    (h : FOHyperProves forallHlj'AllRSmRules G) :
    Provable (cdSchemas L α) G.toFormula ∧
      ∀ [DecidableEq α] (xs : List α),
        Provable (cdSchemas L α) (G.toFormula.univCloseList xs) :=
  sound_cd_pair forallHlj'AllRSmRules (by decide) ⟨rfl, rfl, rfl⟩ G h

/-- **Section 4 `(∀-R_mm) + (∃-L_m) + (com)` Soundness** (`arXiv:2109.09591v1`, Section 4):
Soundness of `∀HLJ' + (∀-R_mm) + (∃-L_m) + (com)` with respect to Gödel–Dummett predicate logic
`∀GD` (`GdFOProvable`), including universal closures. -/
theorem sec4_allRMm_exLM_com_sound {L : Language.{u, v}} {α : Type u'} (G : FOHypersequent L α)
    (h : FOHyperProves forallHlj'AllRMmExLMComRules G) :
    GdFOProvable L α G.toFormula ∧
      ∀ [DecidableEq α] (xs : List α), GdFOProvable L α (G.toFormula.univCloseList xs) :=
  sound_gd_pair forallHlj'AllRMmExLMComRules (by decide) G h

/-- **Classical Hypersequent Soundness (`HLK + Table 2` and `∀HLK`)** (`arXiv:2109.09591v1`,
Sections 1 and 3, Remark 3.5): soundness of `HLK + Table 2` (`forallHlkBaseRules`) and `∀HLK`
(`forallHlkRules`) with respect to classical predicate logic `∀CL` (`ClFOProvable`), including
universal closures. -/
theorem forallHlk_sound {L : Language.{u, v}} {α : Type u'} :
    (∀ G : FOHypersequent L α, FOHyperProves forallHlkBaseRules G →
      ClFOProvable L α G.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), ClFOProvable L α (G.toFormula.univCloseList xs)) ∧
    (∀ G : FOHypersequent L α, FOHyperProves forallHlkRules G →
      ClFOProvable L α G.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), ClFOProvable L α (G.toFormula.univCloseList xs)) :=
  ⟨sound_cl_pair forallHlkBaseRules ⟨rfl, rfl, rfl⟩,
   sound_cl_pair forallHlkRules ⟨rfl, rfl, rfl⟩⟩

end PaperSoundness

end Papers.arxiv_2109_09591
