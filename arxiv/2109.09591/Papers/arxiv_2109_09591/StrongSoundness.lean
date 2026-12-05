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

public import Papers.arxiv_2109_09591.SeqDefs
public import Papers.arxiv_2109_09591.RuleBridges
public import PaperLib.Logic.Intuitionistic.Predicate.Kripke

/-!
# Strong Soundness, Proof-Extraction Complexity, and Section 4 Sequent Equivalence

Soundness of first-order Gentzen/Maehara sequent calculi (`∀LK`, `LK + Table 2`, `∀LJ`, `∀LJ'`,
and `∀LJ' + (∀-R_sm)`), complexity-preserving strong soundness for `∀HLJ + (∀-R_ms) + (∃-L_m)` and
`∀HLJ' + (∀-R_ms) + (∃-L_m)` (Theorem 3.4), strong soundness for `∀HLK`, `HLK + Table 2`, `∀HLJ`,
and `∀HLJ'` vs. communication/splitting counterexamples (Remark 3.5), and the Section 4 equivalence
between `∀HLJ' + (∀-R_mm) + (∃-L_m)` and `∀LJ' + (∀-R_sm)` (`arXiv:2109.09591v1`).

## Main declarations

- `Papers.arxiv_2109_09591.FOSeqDeriv.sound`,
  `Papers.arxiv_2109_09591.FOSeqDeriv.sound_classical`,
  `Papers.arxiv_2109_09591.forallLkBase_sound`, `Papers.arxiv_2109_09591.forallLk_sound`,
  `Papers.arxiv_2109_09591.forallLj_sound`, `Papers.arxiv_2109_09591.forallLj'_sound`,
  `Papers.arxiv_2109_09591.forallLj'AllRSm_sound`: soundness of first-order sequent calculi.
- `Papers.arxiv_2109_09591.foHyperDeriv_extract_foSeqDeriv`,
  `Papers.arxiv_2109_09591.thm_3_4_extract_single`,
  `Papers.arxiv_2109_09591.thm_3_4_extract_multi`,
  `Papers.arxiv_2109_09591.thm_3_4_strong_soundness_single`,
  `Papers.arxiv_2109_09591.thm_3_4_strong_soundness_multi`,
  `Papers.arxiv_2109_09591.thm_3_4_strong_soundness`: Theorem 3.4 complexity-preserving
  extraction and strong soundness for `∀HLJ + (∀-R_ms) + (∃-L_m)` and
  `∀HLJ' + (∀-R_ms) + (∃-L_m)` (`IntFOProvable`).
- `Papers.arxiv_2109_09591.sec4_seq_to_hyper`,
  `Papers.arxiv_2109_09591.sec4_extract_allRMm_exLM`,
  `Papers.arxiv_2109_09591.sec4_proves_iff_seq`,
  `Papers.arxiv_2109_09591.sec4_strong_soundness_allRMm_exLM`: Section 4 equivalence and
  strong soundness for `∀HLJ' + (∀-R_mm) + (∃-L_m)` and `∀LJ' + (∀-R_sm)`.
- `Papers.arxiv_2109_09591.rem_3_5_extract_forallHlkBase`,
  `Papers.arxiv_2109_09591.rem_3_5_extract_forallHlk`,
  `Papers.arxiv_2109_09591.rem_3_5_fo_strong_soundness`,
  `Papers.arxiv_2109_09591.oneWorldKripke`,
  `Papers.arxiv_2109_09591.not_provable_classical_sequent_of_oneWorld`,
  `Papers.arxiv_2109_09591.rem_3_5_fo_not_strong_sound`: Remark 3.5 extraction and strong
  soundness for `HLK + Table 2`, `∀HLK`, `∀HLJ`, and `∀HLJ'` (`ClFOProvable` / `IntFOProvable`),
  and Kripke counterexamples for communication and splitting rules.
- `Papers.arxiv_2109_09591.errata_quantifier_unrestricted_unsound`: counterexample showing that
  omitting the eigenvariable freshness side condition on `(∃-L_m)` (`proc.tex` line 337) or
  `(∀-R_mm)`/`(∀-R_sm)` (`proc.tex` lines 625 and 629) invalidates `∀CL` and `∀GD` soundness.

## Source correspondence

- `proc.tex` (`arXiv:2109.09591v1`):
  - Section 3 (``): Theorem 3.4 (`` ->
    `thm_3_4_extract_single`, `thm_3_4_extract_multi`, `thm_3_4_strong_soundness_single`,
    `thm_3_4_strong_soundness_multi`, `thm_3_4_strong_soundness`) and Remark 3.5
    (`rem_3_5_extract_forallHlkBase`, `rem_3_5_extract_forallHlk`,
    `rem_3_5_fo_strong_soundness`, `rem_3_5_fo_not_strong_sound`).
  - Section 4 (``): `sec4_seq_to_hyper`, `sec4_extract_allRMm_exLM`,
    `sec4_proves_iff_seq`, `sec4_strong_soundness_allRMm_exLM`.

## Formalization Notes

Displayed inference figures for `(∃-L_m)` (`proc.tex` line 337) and `(∀-R_mm)`/`(∀-R_sm)`
(`proc.tex` lines 625 and 629) in `arXiv:2109.09591v1` omit repeating the standard eigenvariable
freshness side condition (`x ∉ FV(Γ, Δ, G)` / `x ∉ FV(Γ, Δ)`). Without that condition, `[Q(x)] ⇒
[Q(x)]` yields `[∃ x, Q(x)] ⇒ [Q(x)]` and `[Q(x)] ⇒ [∀ x, Q(x)]`, whose universal closures fail in
`∀CL` and `∀GD` (`errata_quantifier_unrestricted_unsound`); see `README.md#formalization-notes`.
-/

@[expose] public section

universe u u' v z

namespace Papers.arxiv_2109_09591

open FirstOrder FirstOrder.Language
open IntBoundedFormula

/-! ### 1. Soundness of First-Order Sequent Calculi -/

section SeqSoundness

variable {L : Language.{u, v}} {α : Type u'}

private lemma provable_of_heyting {k : ℕ} {Ax : Set (L.IntFormula α)}
    (v : Fin k → L.IntFormula α) (θ : IntFormula (Fin k))
    (h : ∀ (H : Type) [HeytingAlgebra H] (w : Fin k → H), θ.eval w = ⊤) :
    Provable Ax (θ.toFirstOrder v) :=
  IntFormula.provable_toFirstOrder v
    (IntProvable.iff_forall_eval_eq_top.mpr fun H _ w _ ↦ h H w)

private lemma provable_biimp_of_heyting {k : ℕ} {Ax : Set (L.IntFormula α)}
    (v : Fin k → L.IntFormula α) (θ₁ θ₂ : IntFormula (Fin k))
    (h : ∀ (H : Type) [HeytingAlgebra H] (w : Fin k → H), θ₁.eval w = θ₂.eval w) :
    Provable Ax ((θ₁.toFirstOrder v).biimp (θ₂.toFirstOrder v)) := by
  simpa using provable_of_heyting (Ax := Ax) v (θ₁.biimp θ₂) fun H _ w ↦ by
    rw [IntFormula.eval_biimp_eq_top_iff]; exact h H w

private lemma provable_biimp_refl (Ax : Set (L.IntFormula α)) (φ : L.IntFormula α) :
    Provable Ax (φ.biimp φ) := by
  rw [biimp_def]
  exact Provable.and_intro (Provable.imp_refl φ) (Provable.imp_refl φ)

private lemma provable_biimp_symm {Ax : Set (L.IntFormula α)} {φ ψ : L.IntFormula α}
    (h : Provable Ax (φ.biimp ψ)) : Provable Ax (ψ.biimp φ) := by
  rw [biimp_def] at h ⊢
  exact Provable.and_intro (Provable.and_elim_right h) (Provable.and_elim_left h)

private lemma provable_biimp_trans {Ax : Set (L.IntFormula α)} {φ ψ χ : L.IntFormula α}
    (h₁ : Provable Ax (φ.biimp ψ)) (h₂ : Provable Ax (ψ.biimp χ)) :
    Provable Ax (φ.biimp χ) := by
  rw [biimp_def] at h₁ h₂ ⊢
  exact Provable.and_intro
    (Provable.imp_trans (Provable.and_elim_left h₁) (Provable.and_elim_left h₂))
    (Provable.imp_trans (Provable.and_elim_right h₂) (Provable.and_elim_right h₁))

private lemma provable_and_congr {Ax : Set (L.IntFormula α)} {φ₁ φ₂ ψ₁ ψ₂ : L.IntFormula α}
    (h₁ : Provable Ax (φ₁.biimp φ₂)) (h₂ : Provable Ax (ψ₁.biimp ψ₂)) :
    Provable Ax ((φ₁.and ψ₁).biimp (φ₂.and ψ₂)) := by
  let v0 : IntFormula (Fin 4) := IntFormula.var 0
  let v1 : IntFormula (Fin 4) := IntFormula.var 1
  let v2 : IntFormula (Fin 4) := IntFormula.var 2
  let v3 : IntFormula (Fin 4) := IntFormula.var 3
  have ht := provable_of_heyting (Ax := Ax) ![φ₁, φ₂, ψ₁, ψ₂]
    ((v0.biimp v1).imp ((v2.biimp v3).imp ((v0.and v2).biimp (v1.and v3))))
    fun H _ w ↦ by
      simp only [v0, v1, v2, v3, IntFormula.eval_imp, IntFormula.eval_biimp,
        IntFormula.eval_and, IntFormula.eval_var, himp_eq_top_iff, le_himp_iff]
      refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
      · refine le_inf ?_ ?_
        · exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
            (inf_le_right.trans inf_le_left)).trans himp_inf_le
        · exact (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
            (inf_le_right.trans inf_le_right)).trans himp_inf_le
      · refine le_inf ?_ ?_
        · exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
            (inf_le_right.trans inf_le_left)).trans himp_inf_le
        · exact (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
            (inf_le_right.trans inf_le_right)).trans himp_inf_le
  exact .mp (.mp ht h₁) h₂

private lemma provable_or_congr {Ax : Set (L.IntFormula α)} {φ₁ φ₂ ψ₁ ψ₂ : L.IntFormula α}
    (h₁ : Provable Ax (φ₁.biimp φ₂)) (h₂ : Provable Ax (ψ₁.biimp ψ₂)) :
    Provable Ax ((φ₁.or ψ₁).biimp (φ₂.or ψ₂)) := by
  let v0 : IntFormula (Fin 4) := IntFormula.var 0
  let v1 : IntFormula (Fin 4) := IntFormula.var 1
  let v2 : IntFormula (Fin 4) := IntFormula.var 2
  let v3 : IntFormula (Fin 4) := IntFormula.var 3
  have ht := provable_of_heyting (Ax := Ax) ![φ₁, φ₂, ψ₁, ψ₂]
    ((v0.biimp v1).imp ((v2.biimp v3).imp ((v0.or v2).biimp (v1.or v3))))
    fun H _ w ↦ by
      simp only [v0, v1, v2, v3, IntFormula.eval_imp, IntFormula.eval_biimp,
        IntFormula.eval_or, IntFormula.eval_var, himp_eq_top_iff, le_himp_iff]
      have h01 : (w 0 ⇨ w 1) ⊓ w 0 ≤ w 1 := himp_inf_le
      have h23 : (w 2 ⇨ w 3) ⊓ w 2 ≤ w 3 := himp_inf_le
      have h10 : (w 1 ⇨ w 0) ⊓ w 1 ≤ w 0 := himp_inf_le
      have h32 : (w 3 ⇨ w 2) ⊓ w 3 ≤ w 2 := himp_inf_le
      have p0 : ((w 0 ⇨ w 1) ⊓ (w 1 ⇨ w 0)) ⊓ ((w 2 ⇨ w 3) ⊓ (w 3 ⇨ w 2)) ⊓ w 0 ≤ w 1 :=
        (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right).trans h01
      have p2 : ((w 0 ⇨ w 1) ⊓ (w 1 ⇨ w 0)) ⊓ ((w 2 ⇨ w 3) ⊓ (w 3 ⇨ w 2)) ⊓ w 2 ≤ w 3 :=
        (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left)) inf_le_right).trans h23
      have p1 : ((w 0 ⇨ w 1) ⊓ (w 1 ⇨ w 0)) ⊓ ((w 2 ⇨ w 3) ⊓ (w 3 ⇨ w 2)) ⊓ w 1 ≤ w 0 :=
        (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) inf_le_right).trans h10
      have p3 : ((w 0 ⇨ w 1) ⊓ (w 1 ⇨ w 0)) ⊓ ((w 2 ⇨ w 3) ⊓ (w 3 ⇨ w 2)) ⊓ w 3 ≤ w 2 :=
        (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right)) inf_le_right).trans h32
      refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
      · rw [inf_sup_left]
        exact sup_le (p0.trans le_sup_left) (p2.trans le_sup_right)
      · rw [inf_sup_left]
        exact sup_le (p1.trans le_sup_left) (p3.trans le_sup_right)
  exact .mp (.mp ht h₁) h₂

private lemma provable_foBigAndList_cons_biimp (Ax : Set (L.IntFormula α))
    (φ : L.IntFormula α) (Γ : List (L.IntFormula α)) :
    Provable Ax ((foBigAndList (φ :: Γ)).biimp (φ.and (foBigAndList Γ))) := by
  cases Γ with
  | nil =>
    exact provable_biimp_of_heyting (Ax := Ax) ![φ]
      (IntFormula.var 0) ((IntFormula.var 0).and .top)
      fun H _ w ↦ by simp [IntFormula.eval_top]
  | cons ψ Γ => exact provable_biimp_refl Ax _

private lemma provable_foBigOrList_cons_biimp (Ax : Set (L.IntFormula α))
    (φ : L.IntFormula α) (Δ : List (L.IntFormula α)) :
    Provable Ax ((foBigOrList (φ :: Δ)).biimp (φ.or (foBigOrList Δ))) := by
  cases Δ with
  | nil =>
    exact provable_biimp_of_heyting (Ax := Ax) ![φ]
      (IntFormula.var 0) ((IntFormula.var 0).or .bot)
      fun H _ w ↦ by simp
  | cons ψ Δ => exact provable_biimp_refl Ax _

private lemma provable_foBigAndList_append_biimp (Ax : Set (L.IntFormula α))
    (Γ₁ Γ₂ : List (L.IntFormula α)) :
    Provable Ax ((foBigAndList (Γ₁ ++ Γ₂)).biimp ((foBigAndList Γ₁).and (foBigAndList Γ₂))) := by
  induction Γ₁ with
  | nil =>
    exact provable_biimp_of_heyting (Ax := Ax) ![foBigAndList Γ₂]
      (IntFormula.var 0) (.and .top (IntFormula.var 0))
      fun H _ w ↦ by simp [IntFormula.eval_top]
  | cons φ Γ₁ ih =>
    have h₁ := provable_foBigAndList_cons_biimp Ax φ (Γ₁ ++ Γ₂)
    have h₂ := provable_and_congr (provable_biimp_refl Ax φ) ih
    let v0 : IntFormula (Fin 3) := IntFormula.var 0
    let v1 : IntFormula (Fin 3) := IntFormula.var 1
    let v2 : IntFormula (Fin 3) := IntFormula.var 2
    have h₃ := provable_biimp_of_heyting (Ax := Ax) ![φ, foBigAndList Γ₁, foBigAndList Γ₂]
      (v0.and (v1.and v2)) ((v0.and v1).and v2)
      fun H _ w ↦ by simp [v0, v1, v2, inf_assoc]
    have h₄ := provable_and_congr (provable_biimp_symm (provable_foBigAndList_cons_biimp Ax φ Γ₁))
      (provable_biimp_refl Ax (foBigAndList Γ₂))
    exact provable_biimp_trans h₁ (provable_biimp_trans h₂ (provable_biimp_trans h₃ h₄))

private lemma provable_foBigOrList_append_biimp (Ax : Set (L.IntFormula α))
    (Δ₁ Δ₂ : List (L.IntFormula α)) :
    Provable Ax ((foBigOrList (Δ₁ ++ Δ₂)).biimp ((foBigOrList Δ₁).or (foBigOrList Δ₂))) := by
  induction Δ₁ with
  | nil =>
    exact provable_biimp_of_heyting (Ax := Ax) ![foBigOrList Δ₂]
      (IntFormula.var 0) (.or .bot (IntFormula.var 0))
      fun H _ w ↦ by simp
  | cons φ Δ₁ ih =>
    have h₁ := provable_foBigOrList_cons_biimp Ax φ (Δ₁ ++ Δ₂)
    have h₂ := provable_or_congr (provable_biimp_refl Ax φ) ih
    let v0 : IntFormula (Fin 3) := IntFormula.var 0
    let v1 : IntFormula (Fin 3) := IntFormula.var 1
    let v2 : IntFormula (Fin 3) := IntFormula.var 2
    have h₃ := provable_biimp_of_heyting (Ax := Ax) ![φ, foBigOrList Δ₁, foBigOrList Δ₂]
      (v0.or (v1.or v2)) ((v0.or v1).or v2)
      fun H _ w ↦ by simp [v0, v1, v2, sup_assoc]
    have h₄ := provable_or_congr (provable_biimp_symm (provable_foBigOrList_cons_biimp Ax φ Δ₁))
      (provable_biimp_refl Ax (foBigOrList Δ₂))
    exact provable_biimp_trans h₁ (provable_biimp_trans h₂ (provable_biimp_trans h₃ h₄))

private lemma provable_foBigAndList_perm_biimp (Ax : Set (L.IntFormula α))
    {Γ₁ Γ₂ : List (L.IntFormula α)} (h : Γ₁.Perm Γ₂) :
    Provable Ax ((foBigAndList Γ₁).biimp (foBigAndList Γ₂)) := by
  induction h with
  | nil => exact provable_biimp_refl Ax _
  | cons x _ ih =>
    exact provable_biimp_trans (provable_foBigAndList_cons_biimp Ax x _)
      (provable_biimp_trans (provable_and_congr (provable_biimp_refl Ax x) ih)
        (provable_biimp_symm (provable_foBigAndList_cons_biimp Ax x _)))
  | swap x y l =>
    have h₁ := provable_foBigAndList_cons_biimp Ax y (x :: l)
    have h₂ := provable_and_congr (provable_biimp_refl Ax y)
      (provable_foBigAndList_cons_biimp Ax x l)
    let v0 : IntFormula (Fin 3) := IntFormula.var 0
    let v1 : IntFormula (Fin 3) := IntFormula.var 1
    let v2 : IntFormula (Fin 3) := IntFormula.var 2
    have h₃ := provable_biimp_of_heyting (Ax := Ax) ![y, x, foBigAndList l]
      (v0.and (v1.and v2)) (v1.and (v0.and v2))
      fun H _ w ↦ by simp [v0, v1, v2, inf_left_comm]
    have h₄ := provable_and_congr (provable_biimp_refl Ax x)
      (provable_biimp_symm (provable_foBigAndList_cons_biimp Ax y l))
    have h₅ := provable_biimp_symm (provable_foBigAndList_cons_biimp Ax x (y :: l))
    exact provable_biimp_trans h₁ (provable_biimp_trans h₂
      (provable_biimp_trans h₃ (provable_biimp_trans h₄ h₅)))
  | trans _ _ ih₁ ih₂ => exact provable_biimp_trans ih₁ ih₂

private lemma provable_foBigOrList_perm_biimp (Ax : Set (L.IntFormula α))
    {Δ₁ Δ₂ : List (L.IntFormula α)} (h : Δ₁.Perm Δ₂) :
    Provable Ax ((foBigOrList Δ₁).biimp (foBigOrList Δ₂)) := by
  induction h with
  | nil => exact provable_biimp_refl Ax _
  | cons x _ ih =>
    exact provable_biimp_trans (provable_foBigOrList_cons_biimp Ax x _)
      (provable_biimp_trans (provable_or_congr (provable_biimp_refl Ax x) ih)
        (provable_biimp_symm (provable_foBigOrList_cons_biimp Ax x _)))
  | swap x y l =>
    have h₁ := provable_foBigOrList_cons_biimp Ax y (x :: l)
    have h₂ := provable_or_congr (provable_biimp_refl Ax y)
      (provable_foBigOrList_cons_biimp Ax x l)
    let v0 : IntFormula (Fin 3) := IntFormula.var 0
    let v1 : IntFormula (Fin 3) := IntFormula.var 1
    let v2 : IntFormula (Fin 3) := IntFormula.var 2
    have h₃ := provable_biimp_of_heyting (Ax := Ax) ![y, x, foBigOrList l]
      (v0.or (v1.or v2)) (v1.or (v0.or v2))
      fun H _ w ↦ by simp [v0, v1, v2, sup_left_comm]
    have h₄ := provable_or_congr (provable_biimp_refl Ax x)
      (provable_biimp_symm (provable_foBigOrList_cons_biimp Ax y l))
    have h₅ := provable_biimp_symm (provable_foBigOrList_cons_biimp Ax x (y :: l))
    exact provable_biimp_trans h₁ (provable_biimp_trans h₂
      (provable_biimp_trans h₃ (provable_biimp_trans h₄ h₅)))
  | trans _ _ ih₁ ih₂ => exact provable_biimp_trans ih₁ ih₂

private lemma provable_imp_congr_left {Ax : Set (L.IntFormula α)} {a a' b : L.IntFormula α}
    (hbi : Provable Ax (a.biimp a')) (h : Provable Ax (a.imp b)) :
    Provable Ax (a'.imp b) := by
  rw [biimp_def] at hbi
  exact Provable.imp_trans (Provable.and_elim_right hbi) h

private lemma provable_imp_congr_right {Ax : Set (L.IntFormula α)} {a b b' : L.IntFormula α}
    (hbi : Provable Ax (b.biimp b')) (h : Provable Ax (a.imp b)) :
    Provable Ax (a.imp b') := by
  rw [biimp_def] at hbi
  exact Provable.imp_trans h (Provable.and_elim_left hbi)

private lemma provable_cut_step {Ax : Set (L.IntFormula α)} {g₀ g₁ d₀ d₁ δ : L.IntFormula α}
    (h₁ : Provable Ax (g₀.imp (d₀.or δ))) (h₂ : Provable Ax ((δ.and g₁).imp d₁)) :
    Provable Ax ((g₀.and g₁).imp (d₀.or d₁)) := by
  let v0 : IntFormula (Fin 5) := IntFormula.var 0
  let v1 : IntFormula (Fin 5) := IntFormula.var 1
  let v2 : IntFormula (Fin 5) := IntFormula.var 2
  let v3 : IntFormula (Fin 5) := IntFormula.var 3
  let v4 : IntFormula (Fin 5) := IntFormula.var 4
  have ht := provable_of_heyting (Ax := Ax) ![g₀, g₁, d₀, d₁, δ]
    ((v0.imp (v2.or v4)).imp (((v4.and v1).imp v3).imp ((v0.and v1).imp (v2.or v3))))
    fun H _ w ↦ by
      simp only [v0, v1, v2, v3, v4, IntFormula.eval_imp, IntFormula.eval_and,
        IntFormula.eval_or, IntFormula.eval_var, himp_eq_top_iff, le_himp_iff]
      calc ((w 0 ⇨ (w 2 ⊔ w 4)) ⊓ ((w 4 ⊓ w 1) ⇨ w 3)) ⊓ (w 0 ⊓ w 1)
          = ((w 0 ⇨ (w 2 ⊔ w 4)) ⊓ w 0) ⊓ w 1 ⊓ ((w 4 ⊓ w 1) ⇨ w 3) := by ac_rfl
        _ ≤ (w 2 ⊔ w 4) ⊓ w 1 ⊓ ((w 4 ⊓ w 1) ⇨ w 3) :=
            inf_le_inf_right _ (inf_le_inf_right _ himp_inf_le)
        _ = (w 2 ⊓ w 1 ⊓ ((w 4 ⊓ w 1) ⇨ w 3)) ⊔ ((w 4 ⊓ w 1) ⊓ ((w 4 ⊓ w 1) ⇨ w 3)) := by
            rw [inf_sup_right, inf_sup_right]
        _ ≤ w 2 ⊔ w 3 := sup_le ((inf_le_left.trans inf_le_left).trans le_sup_left)
            (inf_himp_le.trans le_sup_right)
  exact .mp (.mp ht h₁) h₂

private lemma provable_impL_step {Ax : Set (L.IntFormula α)} {φ ψ g d d' : L.IntFormula α}
    (hd : Provable Ax (d'.imp d)) (h₁ : Provable Ax (g.imp (d'.or φ)))
    (h₂ : Provable Ax ((ψ.and g).imp d)) :
    Provable Ax (((φ.imp ψ).and g).imp d) := by
  let v0 : IntFormula (Fin 5) := IntFormula.var 0
  let v1 : IntFormula (Fin 5) := IntFormula.var 1
  let v2 : IntFormula (Fin 5) := IntFormula.var 2
  let v3 : IntFormula (Fin 5) := IntFormula.var 3
  let v4 : IntFormula (Fin 5) := IntFormula.var 4
  have ht := provable_of_heyting (Ax := Ax) ![φ, ψ, g, d, d']
    ((v4.imp v3).imp ((v2.imp (v4.or v0)).imp
      (((v1.and v2).imp v3).imp (((v0.imp v1).and v2).imp v3))))
    fun H _ w ↦ by
      simp only [v0, v1, v2, v3, v4, IntFormula.eval_imp, IntFormula.eval_and,
        IntFormula.eval_or, IntFormula.eval_var, himp_eq_top_iff, le_himp_iff]
      have h12 : w 1 ⊓ (w 2 ⊓ ((w 1 ⊓ w 2) ⇨ w 3)) ≤ w 1 ⊓ w 2 :=
        le_inf inf_le_left (inf_le_right.trans inf_le_left)
      calc (((w 4 ⇨ w 3) ⊓ (w 2 ⇨ (w 4 ⊔ w 0))) ⊓ ((w 1 ⊓ w 2) ⇨ w 3)) ⊓ ((w 0 ⇨ w 1) ⊓ w 2)
          = ((w 2 ⇨ (w 4 ⊔ w 0)) ⊓ w 2) ⊓ (w 0 ⇨ w 1) ⊓ (w 2 ⊓ ((w 1 ⊓ w 2) ⇨ w 3)) ⊓
              (w 4 ⇨ w 3) := by rw [← inf_idem (w 2)]; ac_rfl
        _ ≤ (w 4 ⊔ w 0) ⊓ (w 0 ⇨ w 1) ⊓ (w 2 ⊓ ((w 1 ⊓ w 2) ⇨ w 3)) ⊓ (w 4 ⇨ w 3) :=
            inf_le_inf_right _ (inf_le_inf_right _ (inf_le_inf_right _ himp_inf_le))
        _ = ((w 4 ⊓ (w 0 ⇨ w 1)) ⊔ (w 0 ⊓ (w 0 ⇨ w 1))) ⊓ (w 2 ⊓ ((w 1 ⊓ w 2) ⇨ w 3)) ⊓
              (w 4 ⇨ w 3) := by rw [inf_sup_right]
        _ ≤ (w 4 ⊔ w 1) ⊓ (w 2 ⊓ ((w 1 ⊓ w 2) ⇨ w 3)) ⊓ (w 4 ⇨ w 3) :=
            inf_le_inf_right _ (inf_le_inf_right _
              (sup_le (inf_le_left.trans le_sup_left) (inf_himp_le.trans le_sup_right)))
        _ = (w 4 ⊓ (w 2 ⊓ ((w 1 ⊓ w 2) ⇨ w 3)) ⊓ (w 4 ⇨ w 3)) ⊔
              ((w 1 ⊓ (w 2 ⊓ ((w 1 ⊓ w 2) ⇨ w 3))) ⊓ (w 4 ⇨ w 3)) := by
            rw [inf_sup_right, inf_sup_right]
        _ ≤ w 3 := sup_le
            (calc w 4 ⊓ (w 2 ⊓ ((w 1 ⊓ w 2) ⇨ w 3)) ⊓ (w 4 ⇨ w 3)
                ≤ (w 4 ⇨ w 3) ⊓ w 4 := le_inf inf_le_right (inf_le_left.trans inf_le_left)
              _ ≤ w 3 := himp_inf_le)
            (calc w 1 ⊓ (w 2 ⊓ ((w 1 ⊓ w 2) ⇨ w 3)) ⊓ (w 4 ⇨ w 3)
                ≤ (w 1 ⊓ w 2) ⊓ ((w 1 ⊓ w 2) ⇨ w 3) :=
                  inf_le_left.trans (le_inf h12 (inf_le_right.trans inf_le_right))
              _ ≤ w 3 := inf_himp_le)
  exact .mp (.mp (.mp ht hd) h₁) h₂

private lemma provable_andR_step {Ax : Set (L.IntFormula α)} {g d φ₁ φ₂ : L.IntFormula α}
    (h₁ : Provable Ax (g.imp (d.or φ₁))) (h₂ : Provable Ax (g.imp (d.or φ₂))) :
    Provable Ax (g.imp (d.or (φ₁.and φ₂))) := by
  let v0 : IntFormula (Fin 4) := IntFormula.var 0
  let v1 : IntFormula (Fin 4) := IntFormula.var 1
  let v2 : IntFormula (Fin 4) := IntFormula.var 2
  let v3 : IntFormula (Fin 4) := IntFormula.var 3
  have ht := provable_of_heyting (Ax := Ax) ![g, d, φ₁, φ₂]
    ((v0.imp (v1.or v2)).imp ((v0.imp (v1.or v3)).imp (v0.imp (v1.or (v2.and v3)))))
    fun H _ w ↦ by
      simp only [v0, v1, v2, v3, IntFormula.eval_imp, IntFormula.eval_and,
        IntFormula.eval_or, IntFormula.eval_var, himp_eq_top_iff, le_himp_iff]
      calc ((w 0 ⇨ (w 1 ⊔ w 2)) ⊓ (w 0 ⇨ (w 1 ⊔ w 3))) ⊓ w 0
          = ((w 0 ⇨ (w 1 ⊔ w 2)) ⊓ w 0) ⊓ ((w 0 ⇨ (w 1 ⊔ w 3)) ⊓ w 0) := by
            rw [← inf_idem (w 0)]; ac_rfl
        _ ≤ (w 1 ⊔ w 2) ⊓ (w 1 ⊔ w 3) := inf_le_inf himp_inf_le himp_inf_le
        _ = w 1 ⊔ (w 2 ⊓ w 3) := sup_inf_left _ _ _ |>.symm
  exact .mp (.mp ht h₁) h₂

private lemma provable_orL_step {Ax : Set (L.IntFormula α)} {φ₁ φ₂ g d : L.IntFormula α}
    (h₁ : Provable Ax ((φ₁.and g).imp d)) (h₂ : Provable Ax ((φ₂.and g).imp d)) :
    Provable Ax (((φ₁.or φ₂).and g).imp d) := by
  let v0 : IntFormula (Fin 4) := IntFormula.var 0
  let v1 : IntFormula (Fin 4) := IntFormula.var 1
  let v2 : IntFormula (Fin 4) := IntFormula.var 2
  let v3 : IntFormula (Fin 4) := IntFormula.var 3
  have ht := provable_of_heyting (Ax := Ax) ![φ₁, φ₂, g, d]
    (((v0.and v2).imp v3).imp (((v1.and v2).imp v3).imp (((v0.or v1).and v2).imp v3)))
    fun H _ w ↦ by
      simp only [v0, v1, v2, v3, IntFormula.eval_imp, IntFormula.eval_and,
        IntFormula.eval_or, IntFormula.eval_var, himp_eq_top_iff, le_himp_iff,
        inf_sup_right, inf_sup_left]
      exact sup_le
        ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
        ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)
  exact .mp (.mp ht h₁) h₂

private lemma provable_mono_ant_head {Ax : Set (L.IntFormula α)} {a b g d : L.IntFormula α}
    (hab : Provable Ax (a.imp b)) (h : Provable Ax ((b.and g).imp d)) :
    Provable Ax ((a.and g).imp d) := by
  let v0 : IntFormula (Fin 4) := IntFormula.var 0
  let v1 : IntFormula (Fin 4) := IntFormula.var 1
  let v2 : IntFormula (Fin 4) := IntFormula.var 2
  let v3 : IntFormula (Fin 4) := IntFormula.var 3
  have ht := provable_of_heyting (Ax := Ax) ![a, b, g, d]
    ((v0.imp v1).imp (((v1.and v2).imp v3).imp ((v0.and v2).imp v3)))
    fun H _ w ↦ by
      simp only [v0, v1, v2, v3, IntFormula.eval_imp, IntFormula.eval_and,
        IntFormula.eval_var, himp_eq_top_iff, le_himp_iff]
      calc ((w 0 ⇨ w 1) ⊓ ((w 1 ⊓ w 2) ⇨ w 3)) ⊓ (w 0 ⊓ w 2)
          = (((w 0 ⇨ w 1) ⊓ w 0) ⊓ w 2) ⊓ ((w 1 ⊓ w 2) ⇨ w 3) := by ac_rfl
        _ ≤ (w 1 ⊓ w 2) ⊓ ((w 1 ⊓ w 2) ⇨ w 3) :=
            inf_le_inf_right _ (inf_le_inf_right _ himp_inf_le)
        _ ≤ w 3 := inf_himp_le
  exact .mp (.mp ht hab) h

private lemma provable_mono_succ_tail {Ax : Set (L.IntFormula α)} {g d a b : L.IntFormula α}
    (hab : Provable Ax (a.imp b)) (h : Provable Ax (g.imp (d.or a))) :
    Provable Ax (g.imp (d.or b)) := by
  let v0 : IntFormula (Fin 4) := IntFormula.var 0
  let v1 : IntFormula (Fin 4) := IntFormula.var 1
  let v2 : IntFormula (Fin 4) := IntFormula.var 2
  let v3 : IntFormula (Fin 4) := IntFormula.var 3
  have ht := provable_of_heyting (Ax := Ax) ![a, b, g, d]
    ((v0.imp v1).imp ((v2.imp (v3.or v0)).imp (v2.imp (v3.or v1))))
    fun H _ w ↦ by
      simp only [v0, v1, v2, v3, IntFormula.eval_imp, IntFormula.eval_or,
        IntFormula.eval_var, himp_eq_top_iff, le_himp_iff]
      calc ((w 0 ⇨ w 1) ⊓ (w 2 ⇨ (w 3 ⊔ w 0))) ⊓ w 2
          = (w 0 ⇨ w 1) ⊓ ((w 2 ⇨ (w 3 ⊔ w 0)) ⊓ w 2) := inf_assoc _ _ _
        _ ≤ (w 0 ⇨ w 1) ⊓ (w 3 ⊔ w 0) := inf_le_inf_left _ himp_inf_le
        _ ≤ w 3 ⊔ w 1 := by
          rw [inf_sup_left]
          exact sup_le (inf_le_right.trans le_sup_left) (himp_inf_le.trans le_sup_right)
  exact .mp (.mp ht hab) h

private lemma foSeqDeriv_sound_aux {r : FOSeqRules} {Ax : Set (L.IntFormula α)}
    (himpR : (r.restrictedImpR = true ∨ r.singleConclusion = true) ∨
      (∀ φ δ ψ : L.IntFormula α, Provable Ax ((φ.imp (δ.or ψ)).imp (δ.or (φ.imp ψ)))))
    (hcd : r.allowAllRSm = true →
      ∀ (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1), Provable Ax (cdFormula φ ψ))
    {S : FOSequent L α} (d : FOSeqDeriv r S) :
    Provable Ax S.toFormula := by
  induction d with
  | id φ => exact Provable.imp_refl φ
  | bot φ => exact .propEFQ φ
  | iwL φ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    refine provable_imp_congr_left (provable_biimp_symm (provable_foBigAndList_cons_biimp Ax _ _))
      ?_
    exact Provable.imp_trans (.propC2 _ _) ih
  | iwR ψ _ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    refine provable_imp_congr_right
      (provable_biimp_symm (provable_foBigOrList_append_biimp Ax _ [ψ])) ?_
    exact Provable.imp_trans ih (.propD1 _ _)
  | @icL φ Γ _ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    have h₁ := provable_imp_congr_left (provable_foBigAndList_cons_biimp Ax φ _) ih
    have h₂ := provable_imp_congr_left
      (provable_and_congr (provable_biimp_refl Ax φ) (provable_foBigAndList_cons_biimp Ax φ _)) h₁
    let v0 : IntFormula (Fin 2) := IntFormula.var 0
    let v1 : IntFormula (Fin 2) := IntFormula.var 1
    have hdup := provable_of_heyting (Ax := Ax) ![φ, foBigAndList Γ]
      ((v0.and v1).imp (v0.and (v0.and v1)))
      fun H _ w ↦ by simp [v0, v1]
    exact provable_imp_congr_left (provable_biimp_symm (provable_foBigAndList_cons_biimp Ax φ _))
      (Provable.imp_trans hdup h₂)
  | @icR ψ _ Δ _ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    have h₁ := provable_imp_congr_right (provable_foBigOrList_append_biimp Ax _ [ψ, ψ]) ih
    have h₂ := provable_imp_congr_right
      (provable_or_congr (provable_biimp_refl Ax _) (provable_foBigOrList_cons_biimp Ax ψ [ψ])) h₁
    let v0 : IntFormula (Fin 2) := IntFormula.var 0
    let v1 : IntFormula (Fin 2) := IntFormula.var 1
    have hdup := provable_of_heyting (Ax := Ax) ![foBigOrList Δ, ψ]
      ((v0.or (v1.or v1)).imp (v0.or v1))
      fun H _ w ↦ by simp [v0, v1]
    exact provable_imp_congr_right
      (provable_biimp_symm (provable_foBigOrList_append_biimp Ax _ [ψ]))
      (Provable.imp_trans h₂ hdup)
  | ieL Γ₁ Γ₂ φ ψ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    exact provable_imp_congr_left
      (provable_foBigAndList_perm_biimp Ax ((List.Perm.swap φ ψ Γ₂).symm.append_left Γ₁)) ih
  | ieR Δ₁ Δ₂ φ ψ _ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    exact provable_imp_congr_right
      (provable_foBigOrList_perm_biimp Ax ((List.Perm.swap φ ψ Δ₂).symm.append_left Δ₁)) ih
  | cut δ _ _ _ ih₁ ih₂ =>
    rw [FOSequent.toFormula_mk] at ih₁ ih₂ ⊢
    have h₁ := provable_imp_congr_right (provable_foBigOrList_append_biimp Ax _ [δ]) ih₁
    have h₂ := provable_imp_congr_left (provable_foBigAndList_cons_biimp Ax δ _) ih₂
    have hcut := provable_cut_step h₁ h₂
    exact provable_imp_congr_left (provable_biimp_symm (provable_foBigAndList_append_biimp Ax _ _))
      (provable_imp_congr_right (provable_biimp_symm (provable_foBigOrList_append_biimp Ax _ _))
        hcut)
  | andL₁ φ₁ φ₂ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    have h₁ := provable_imp_congr_left (provable_foBigAndList_cons_biimp Ax φ₁ _) ih
    exact provable_imp_congr_left
      (provable_biimp_symm (provable_foBigAndList_cons_biimp Ax (φ₁.and φ₂) _))
      (provable_mono_ant_head (.propC1 φ₁ φ₂) h₁)
  | andL₂ φ₁ φ₂ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    have h₁ := provable_imp_congr_left (provable_foBigAndList_cons_biimp Ax φ₂ _) ih
    exact provable_imp_congr_left
      (provable_biimp_symm (provable_foBigAndList_cons_biimp Ax (φ₁.and φ₂) _))
      (provable_mono_ant_head (.propC2 φ₁ φ₂) h₁)
  | andR φ₁ φ₂ _ _ _ ih₁ ih₂ =>
    rw [FOSequent.toFormula_mk] at ih₁ ih₂ ⊢
    have h₁ := provable_imp_congr_right (provable_foBigOrList_append_biimp Ax _ [φ₁]) ih₁
    have h₂ := provable_imp_congr_right (provable_foBigOrList_append_biimp Ax _ [φ₂]) ih₂
    exact provable_imp_congr_right
      (provable_biimp_symm (provable_foBigOrList_append_biimp Ax _ [φ₁.and φ₂]))
      (provable_andR_step h₁ h₂)
  | orL φ₁ φ₂ _ _ ih₁ ih₂ =>
    rw [FOSequent.toFormula_mk] at ih₁ ih₂ ⊢
    have h₁ := provable_imp_congr_left (provable_foBigAndList_cons_biimp Ax φ₁ _) ih₁
    have h₂ := provable_imp_congr_left (provable_foBigAndList_cons_biimp Ax φ₂ _) ih₂
    exact provable_imp_congr_left
      (provable_biimp_symm (provable_foBigAndList_cons_biimp Ax (φ₁.or φ₂) _))
      (provable_orL_step h₁ h₂)
  | orR₁ φ₁ φ₂ _ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    have h₁ := provable_imp_congr_right (provable_foBigOrList_append_biimp Ax _ [φ₁]) ih
    exact provable_imp_congr_right
      (provable_biimp_symm (provable_foBigOrList_append_biimp Ax _ [φ₁.or φ₂]))
      (provable_mono_succ_tail (.propD1 φ₁ φ₂) h₁)
  | orR₂ φ₁ φ₂ _ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    have h₁ := provable_imp_congr_right (provable_foBigOrList_append_biimp Ax _ [φ₂]) ih
    exact provable_imp_congr_right
      (provable_biimp_symm (provable_foBigOrList_append_biimp Ax _ [φ₁.or φ₂]))
      (provable_mono_succ_tail (.propD2 φ₁ φ₂) h₁)
  | @impL φ ψ Γ Δ _ _ ih₁ ih₂ =>
    rw [FOSequent.toFormula_mk] at ih₁ ih₂ ⊢
    have hd : Provable Ax ((foBigOrList (if r.singleConclusion then [] else Δ)).imp
        (foBigOrList Δ)) := by
      cases r.singleConclusion
      · exact Provable.imp_refl _
      · exact .propEFQ _
    have h₁ := provable_imp_congr_right (provable_foBigOrList_append_biimp Ax _ [φ]) ih₁
    have h₂ := provable_imp_congr_left (provable_foBigAndList_cons_biimp Ax ψ _) ih₂
    exact provable_imp_congr_left
      (provable_biimp_symm (provable_foBigAndList_cons_biimp Ax (φ.imp ψ) _))
      (provable_impL_step hd h₁ h₂)
  | @impR φ ψ Γ Δ h _ ih =>
    rcases himpR with hr | hexp
    · rcases h hr with rfl
      rw [FOSequent.toFormula_mk, List.nil_append, foBigOrList_singleton] at ih ⊢
      have h₁ := provable_imp_congr_left (provable_foBigAndList_cons_biimp Ax φ _) ih
      let v0 : IntFormula (Fin 2) := IntFormula.var 0
      let v1 : IntFormula (Fin 2) := IntFormula.var 1
      exact Provable.and_imp_iff.mp (provable_imp_congr_left
        (provable_biimp_of_heyting (Ax := Ax) ![foBigAndList Γ, φ]
          (v1.and v0) (v0.and v1) fun H _ w ↦ by simp [v0, v1, inf_comm]) h₁)
    · rw [FOSequent.toFormula_mk] at ih ⊢
      have h₁ := provable_imp_congr_left (provable_foBigAndList_cons_biimp Ax φ _) ih
      have h₂ := provable_imp_congr_right (provable_foBigOrList_append_biimp Ax Δ [ψ]) h₁
      let v0 : IntFormula (Fin 2) := IntFormula.var 0
      let v1 : IntFormula (Fin 2) := IntFormula.var 1
      have h₃ := Provable.and_imp_iff.mp (provable_imp_congr_left
        (provable_biimp_of_heyting (Ax := Ax) ![foBigAndList Γ, φ]
          (v1.and v0) (v0.and v1) fun H _ w ↦ by simp [v0, v1, inf_comm]) h₂)
      exact provable_imp_congr_right
        (provable_biimp_symm (provable_foBigOrList_append_biimp Ax Δ [φ.imp ψ]))
        (Provable.imp_trans h₃ (hexp φ (foBigOrList Δ) ψ))
  | allL φ t _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    have h₁ := provable_imp_congr_left (provable_foBigAndList_cons_biimp Ax (φ.substLast t) _) ih
    exact provable_imp_congr_left
      (provable_biimp_symm (provable_foBigAndList_cons_biimp Ax φ.all _))
      (provable_mono_ant_head (.allInst φ t) h₁)
  | allRSs x φ hΓ _ ih =>
    rw [FOSequent.toFormula_mk, foBigOrList_singleton] at ih ⊢
    exact provable_allR_ss x (notMem_freeVarFinset_foBigAndList hΓ) ih
  | exLs x φ hΓ hΔ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    have h₁ := provable_imp_congr_left (provable_foBigAndList_cons_biimp Ax φ _) ih
    have h₂ := provable_exL_s x (notMem_freeVarFinset_foBigAndList hΓ)
      (notMem_freeVarFinset_foBigOrList hΔ) h₁
    exact provable_imp_congr_left
      (provable_biimp_symm (provable_foBigAndList_cons_biimp Ax (φ.abstractVar x).ex _)) h₂
  | exR φ t _ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    have h₁ := provable_imp_congr_right
      (provable_foBigOrList_append_biimp Ax _ [φ.substLast t]) ih
    exact provable_imp_congr_right
      (provable_biimp_symm (provable_foBigOrList_append_biimp Ax _ [φ.ex]))
      (provable_mono_succ_tail (.exIntro φ t) h₁)
  | allRSm x φ hsm _ hΓ hΔ _ ih =>
    rw [FOSequent.toFormula_mk] at ih ⊢
    have h₁ := provable_imp_congr_right (provable_foBigOrList_append_biimp Ax _ [φ]) ih
    have h₂ := provable_allR_sm (hcd hsm) x (notMem_freeVarFinset_foBigAndList hΓ)
      (notMem_freeVarFinset_foBigOrList hΔ) h₁
    exact provable_imp_congr_right
      (provable_biimp_symm (provable_foBigOrList_append_biimp Ax _ [(φ.abstractVar x).all])) h₂

/-- Soundness of first-order sequent derivations `FOSeqDeriv r S` with respect to
`IntBoundedFormula.Provable Ax S.toFormula`. -/
theorem FOSeqDeriv.sound {r : FOSeqRules}
    (hr : r.restrictedImpR = true ∨ r.singleConclusion = true)
    {Ax : Set (L.IntFormula α)} (hcd : r.allowAllRSm = true → cdSchemas L α ⊆ Ax)
    {S : FOSequent L α} (d : FOSeqDeriv r S) :
    Provable Ax S.toFormula :=
  foSeqDeriv_sound_aux (Or.inl hr) (fun hsm ↦ provable_cdFormula_of_subset (hcd hsm)) d

/-- Classical soundness of first-order sequent derivations `FOSeqDeriv r S` (including
unrestricted `(→-R)` and `(∀-R_sm)`) with respect to `IntBoundedFormula.Provable Ax S.toFormula`
whenever `dneSchemas L α ⊆ Ax`. -/
theorem FOSeqDeriv.sound_classical {r : FOSeqRules}
    {Ax : Set (L.IntFormula α)} (hdne : dneSchemas L α ⊆ Ax)
    {S : FOSequent L α} (d : FOSeqDeriv r S) :
    Provable Ax S.toFormula :=
  foSeqDeriv_sound_aux (Or.inr (provable_imp_or_export_of_dne hdne))
    (fun _ ↦ provable_cdFormula_of_dne_subset hdne) d

/-- Soundness of `LK + Table 2`: every derivable sequent is `∀CL`-provable. -/
theorem forallLkBase_sound {S : FOSequent L α} (h : FOSeqProves forallLkBaseRules S) :
    ClFOProvable L α S.toFormula :=
  let ⟨d⟩ := h
  clFOProvable_iff.mpr (d.sound_classical Set.Subset.rfl)

/-- Soundness of `∀LK`: every `∀LK`-derivable sequent is `∀CL`-provable. -/
theorem forallLk_sound {S : FOSequent L α} (h : FOSeqProves forallLkRules S) :
    ClFOProvable L α S.toFormula :=
  let ⟨d⟩ := h
  clFOProvable_iff.mpr (d.sound_classical Set.Subset.rfl)

/-- Soundness of `∀LJ`: every `∀LJ`-derivable sequent is `∀INT`-provable. -/
theorem forallLj_sound {S : FOSequent L α} (h : FOSeqProves forallLjRules S) :
    IntFOProvable L α S.toFormula :=
  let ⟨d⟩ := h
  intFOProvable_iff.mpr (d.sound (Or.inl rfl) fun h' ↦ absurd h' Bool.false_ne_true)

/-- Soundness of `∀LJ'`: every `∀LJ'`-derivable sequent is `∀INT`-provable. -/
theorem forallLj'_sound {S : FOSequent L α} (h : FOSeqProves forallLj'Rules S) :
    IntFOProvable L α S.toFormula :=
  let ⟨d⟩ := h
  intFOProvable_iff.mpr (d.sound (Or.inl rfl) fun h' ↦ absurd h' Bool.false_ne_true)

/-- Soundness of `∀LJ' + (∀-R_sm)`: every derivable sequent is provable in `∀INT + CD`. -/
theorem forallLj'AllRSm_sound {S : FOSequent L α} (h : FOSeqProves forallLj'AllRSmRules S) :
    Provable (cdSchemas L α) S.toFormula :=
  let ⟨d⟩ := h
  d.sound (Or.inl rfl) fun _ ↦ Set.Subset.rfl

end SeqSoundness

/-! ### 4. Theorem 3.4 and Section 4 Proof Extraction & Strong Soundness -/

section ExtractionAndStrongSoundness

variable {L : Language.{u, v}} {α : Type u'}

private lemma extract_unary_step {rs : FOSeqRules} {S S' : FOSequent L α}
    {G : FOHypersequent L α} {steps₁ : ℕ} {weight₁ : (FOSequent L α → ℕ) → ℕ}
    (ih : ∃ T ∈ S' :: G, ∃ d' : FOSeqDeriv rs T,
      d'.steps ≤ steps₁ ∧ ∀ w : FOSequent L α → ℕ, d'.weight w ≤ weight₁ w)
    (f : FOSeqDeriv rs S' → FOSeqDeriv rs S)
    (hf_steps : ∀ d', (f d').steps = d'.steps + 1)
    (hf_weight : ∀ d' w, (f d').weight w = w S + d'.weight w) :
    ∃ T ∈ S :: G, ∃ d' : FOSeqDeriv rs T,
      d'.steps ≤ steps₁ + 1 ∧
      ∀ w : FOSequent L α → ℕ, d'.weight w ≤ (w S + (G.map w).sum) + weight₁ w := by
  rcases ih with ⟨T, hT, d', hst, hw⟩
  rcases List.mem_cons.mp hT with rfl | hTG
  · refine ⟨S, List.mem_cons_self, f d', ?_, fun w ↦ ?_⟩
    · rw [hf_steps]; exact Nat.add_le_add_right hst 1
    · rw [hf_weight]; exact Nat.add_le_add (Nat.le_add_right _ _) (hw w)
  · refine ⟨T, List.mem_cons_of_mem _ hTG, d', Nat.le_succ_of_le hst, fun w ↦ ?_⟩
    exact le_trans (hw w) (Nat.le_add_left _ _)

private lemma extract_binary_step {rs : FOSeqRules} {S₁ S₂ S : FOSequent L α}
    {G : FOHypersequent L α} {steps₁ steps₂ : ℕ} {weight₁ weight₂ : (FOSequent L α → ℕ) → ℕ}
    (ih₁ : ∃ T ∈ S₁ :: G, ∃ d' : FOSeqDeriv rs T,
      d'.steps ≤ steps₁ ∧ ∀ w : FOSequent L α → ℕ, d'.weight w ≤ weight₁ w)
    (ih₂ : ∃ T ∈ S₂ :: G, ∃ d' : FOSeqDeriv rs T,
      d'.steps ≤ steps₂ ∧ ∀ w : FOSequent L α → ℕ, d'.weight w ≤ weight₂ w)
    (f : FOSeqDeriv rs S₁ → FOSeqDeriv rs S₂ → FOSeqDeriv rs S)
    (hf_steps : ∀ d₁ d₂, (f d₁ d₂).steps = d₁.steps + d₂.steps + 1)
    (hf_weight : ∀ d₁ d₂ w, (f d₁ d₂).weight w = w S + d₁.weight w + d₂.weight w) :
    ∃ T ∈ S :: G, ∃ d' : FOSeqDeriv rs T,
      d'.steps ≤ steps₁ + steps₂ + 1 ∧
      ∀ w : FOSequent L α → ℕ, d'.weight w ≤ (w S + (G.map w).sum) + weight₁ w + weight₂ w := by
  rcases ih₁ with ⟨T₁, hT₁, d₁', hst₁, hw₁⟩
  rcases List.mem_cons.mp hT₁ with rfl | hT₁G
  · rcases ih₂ with ⟨T₂, hT₂, d₂', hst₂, hw₂⟩
    rcases List.mem_cons.mp hT₂ with rfl | hT₂G
    · refine ⟨S, List.mem_cons_self, f d₁' d₂', ?_, fun w ↦ ?_⟩
      · rw [hf_steps]; omega
      · rw [hf_weight]
        exact Nat.add_le_add (Nat.add_le_add (Nat.le_add_right _ _) (hw₁ w)) (hw₂ w)
    · refine ⟨T₂, List.mem_cons_of_mem _ hT₂G, d₂', by omega, fun w ↦ ?_⟩
      exact le_trans (hw₂ w) (Nat.le_add_left _ _)
  · refine ⟨T₁, List.mem_cons_of_mem _ hT₁G, d₁', by omega, fun w ↦ ?_⟩
    exact le_trans (hw₁ w) (by omega)

/-- General syntactic proof extraction from any non-communicating / non-splitting hypersequent
derivation `d : FOHyperDeriv rh G` to a component sequent derivation `FOSeqDeriv rs S` without
increasing steps or arbitrary additive sequent weights. -/
theorem foHyperDeriv_extract_foSeqDeriv {rh : FOHyperRules} {rs : FOSeqRules}
    (hsc_eq : rs.singleConclusion = rh.singleConclusion)
    (hrimp : rs.restrictedImpR = true → rh.restrictedImpR = true)
    (hno : rh.allowCom = false ∧ rh.allowRs = false ∧ rh.allowLs = false)
    (hallMm : rh.allowAllRMm = true → rs.allowAllRSm = true)
    (hallSm : rh.allowAllRSm = true → rs.allowAllRSm = true)
    {G : FOHypersequent L α} (d : FOHyperDeriv rh G) :
    ∃ S ∈ G, ∃ d' : FOSeqDeriv rs S,
      d'.steps ≤ d.steps ∧ ∀ w : FOSequent L α → ℕ, d'.weight w ≤ d.weight w := by
  induction d with
  | id φ =>
    exact ⟨([φ], [φ]), List.mem_cons_self, .id φ, by simp, fun w ↦ by simp⟩
  | bot φ =>
    exact ⟨([.falsum], [φ]), List.mem_cons_self, .bot φ, by simp, fun w ↦ by simp⟩
  | ew S _ d₁ ih =>
    rcases ih with ⟨T, hT, d', hst, hw⟩
    exact ⟨T, List.mem_cons_of_mem S hT, d',
      by simpa using Nat.le_succ_of_le hst,
      fun w ↦ le_trans (hw w) (by simp)⟩
  | ec d₁ ih =>
    rcases ih with ⟨T, hT, d', hst, hw⟩
    rcases List.mem_cons.mp hT with rfl | hT'
    · exact ⟨T, List.mem_cons_self, d',
        by simpa using Nat.le_succ_of_le hst,
        fun w ↦ le_trans (hw w) (by simp)⟩
    · exact ⟨T, hT', d',
        by simpa using Nat.le_succ_of_le hst,
        fun w ↦ le_trans (hw w) (by simp)⟩
  | ee _ _ _ _ d₁ ih =>
    rcases ih with ⟨U, hU, d', hst, hw⟩
    exact ⟨U, by simpa [List.mem_append, List.mem_cons, or_left_comm, or_assoc] using hU,
      d', by simpa using Nat.le_succ_of_le hst,
      fun w ↦ le_trans (hw w) (by simp)⟩
  | iwL φ _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ .iwL φ d') (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | iwR ψ h _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ .iwR ψ (fun hrs ↦ h (hsc_eq ▸ hrs)) d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | icL φ _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ .icL φ d') (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | icR ψ h _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ .icR ψ (hsc_eq.trans h) d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | ieL Γ₁ Γ₂ φ ψ _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ .ieL Γ₁ Γ₂ φ ψ d') (fun _ ↦ by simp)
        (fun _ _ ↦ by simp)
  | ieR Δ₁ Δ₂ φ ψ h _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ .ieR Δ₁ Δ₂ φ ψ (hsc_eq.trans h) d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | cut δ h _ _ ih₁ ih₂ =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_binary_step ih₁ ih₂
        (fun d₁' d₂' ↦ .cut δ (fun hrs ↦ h (hsc_eq ▸ hrs)) d₁' d₂')
        (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  | andL₁ φ₁ φ₂ _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ .andL₁ φ₁ φ₂ d') (fun _ ↦ by simp)
        (fun _ _ ↦ by simp)
  | andL₂ φ₁ φ₂ _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ .andL₂ φ₁ φ₂ d') (fun _ ↦ by simp)
        (fun _ _ ↦ by simp)
  | andR φ₁ φ₂ h _ _ ih₁ ih₂ =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_binary_step ih₁ ih₂
        (fun d₁' d₂' ↦ .andR φ₁ φ₂ (fun hrs ↦ h (hsc_eq ▸ hrs)) d₁' d₂')
        (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  | orL φ₁ φ₂ _ _ ih₁ ih₂ =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_binary_step ih₁ ih₂ (fun d₁' d₂' ↦ .orL φ₁ φ₂ d₁' d₂')
        (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  | orR₁ φ₁ φ₂ h _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ .orR₁ φ₁ φ₂ (fun hrs ↦ h (hsc_eq ▸ hrs)) d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | orR₂ φ₁ φ₂ h _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ .orR₂ φ₁ φ₂ (fun hrs ↦ h (hsc_eq ▸ hrs)) d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | @impL φ ψ Γ Δ _ _ _ ih₁ ih₂ =>
    have hEq : (if rh.singleConclusion then [] else Δ) ++ [φ] =
        (if rs.singleConclusion then [] else Δ) ++ [φ] := by rw [hsc_eq]
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_binary_step ih₁ ih₂
        (fun d₁' d₂' ↦ .impL φ ψ (d₁'.castR hEq) d₂')
        (fun d₁' d₂' ↦ by simp)
        (fun d₁' d₂' w ↦ by simp)
  | impR φ ψ h _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih
        (fun d' ↦ .impR φ ψ (fun hr ↦ h (hr.elim (fun h1 ↦ Or.inl (hrimp h1))
          (fun h2 ↦ Or.inr (hsc_eq ▸ h2)))) d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | allL φ t _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ .allL φ t d') (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | @allRSs inst x φ Γ hΓ _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ @FOSeqDeriv.allRSs _ _ _ inst x φ Γ hΓ d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | @exLs inst x φ Γ Δ hΓ hΔ _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ @FOSeqDeriv.exLs _ _ _ inst x φ Γ Δ hΓ hΔ d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | exR φ t h _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ .exR φ t (fun hrs ↦ h (hsc_eq ▸ hrs)) d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | @allRMs inst x φ Γ _ _ hΓ _ _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ @FOSeqDeriv.allRSs _ _ _ inst x φ Γ hΓ d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | @exLM inst x φ Γ Δ _ _ hΓ hΔ _ _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih (fun d' ↦ @FOSeqDeriv.exLs _ _ _ inst x φ Γ Δ hΓ hΔ d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | @allRMm inst x φ Γ Δ _ hmm hsc hΓ hΔ _ _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih
        (fun d' ↦ @FOSeqDeriv.allRSm _ _ _ inst x φ Γ Δ (hallMm hmm) (hsc_eq.trans hsc) hΓ hΔ d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | @allRSm inst x φ Γ Δ hsm hsc hΓ hΔ _ ih =>
    simpa [-List.mem_cons, -exists_eq_or_imp, -Prod.exists] using
      extract_unary_step ih
        (fun d' ↦ @FOSeqDeriv.allRSm _ _ _ inst x φ Γ Δ (hallSm hsm) (hsc_eq.trans hsc) hΓ hΔ d')
        (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  | com _ _ _ _ _ _ hc _ _ => exact absurd hc (by simp [hno.1])
  | rs _ _ _ hr _ => exact absurd hr (by simp [hno.2.1])
  | ls _ _ _ hl _ => exact absurd hl (by simp [hno.2.2])

/-- **Theorem 3.4 (Syntactic Extraction, Single-Conclusion)** (`arXiv:2109.09591v1`,
``): every derivation in `∀HLJ + (∀-R_ms) + (∃-L_m)` extracts to a
`∀LJ` derivation of one of its component sequents without increasing steps, formula occurrences,
or symbol size. -/
theorem thm_3_4_extract_single {G : FOHypersequent L α}
    (d : FOHyperDeriv forallHljAllRMsExLMRules G) :
    ∃ S ∈ G, ∃ d' : FOSeqDeriv forallLjRules S,
      d'.steps ≤ d.steps ∧ d'.formulaCount ≤ d.formulaCount ∧ d'.symSize ≤ d.symSize := by
  rcases foHyperDeriv_extract_foSeqDeriv (rh := forallHljAllRMsExLMRules) (rs := forallLjRules)
      rfl (fun _ ↦ rfl) ⟨rfl, rfl, rfl⟩ (fun h ↦ absurd h Bool.false_ne_true)
      (fun h ↦ absurd h Bool.false_ne_true) d with ⟨S, hSG, d', hst, hw⟩
  exact ⟨S, hSG, d', hst, hw FOSequent.formulaCount, hw FOSequent.symSize⟩

/-- **Theorem 3.4 (Syntactic Extraction, Multi-Conclusion)** (`arXiv:2109.09591v1`,
``): every derivation in `∀HLJ' + (∀-R_ms) + (∃-L_m)` extracts to a
`∀LJ'` derivation of one of its component sequents without increasing steps, formula occurrences,
or symbol size. -/
theorem thm_3_4_extract_multi {G : FOHypersequent L α}
    (d : FOHyperDeriv forallHlj'AllRMsExLMRules G) :
    ∃ S ∈ G, ∃ d' : FOSeqDeriv forallLj'Rules S,
      d'.steps ≤ d.steps ∧ d'.formulaCount ≤ d.formulaCount ∧ d'.symSize ≤ d.symSize := by
  rcases foHyperDeriv_extract_foSeqDeriv (rh := forallHlj'AllRMsExLMRules) (rs := forallLj'Rules)
      rfl (fun _ ↦ rfl) ⟨rfl, rfl, rfl⟩ (fun h ↦ absurd h Bool.false_ne_true)
      (fun h ↦ absurd h Bool.false_ne_true) d with ⟨S, hSG, d', hst, hw⟩
  exact ⟨S, hSG, d', hst, hw FOSequent.formulaCount, hw FOSequent.symSize⟩

/-- **Theorem 3.4(1) (Strong Soundness, Single-Conclusion)** (`arXiv:2109.09591v1`,
``): every `∀HLJ + (∀-R_ms) + (∃-L_m)`-provable hypersequent
contains a single-conclusion component sequent provable in `∀INT`. -/
theorem thm_3_4_strong_soundness_single {G : FOHypersequent L α}
    (h : FOHyperProves forallHljAllRMsExLMRules G) :
    ∃ S ∈ G, S.2.length ≤ 1 ∧ IntFOProvable L α S.toFormula := by
  rcases h with ⟨d⟩
  rcases thm_3_4_extract_single d with ⟨S, hSG, d', _⟩
  exact ⟨S, hSG, d.singleConclusion_length_le_one rfl S hSG, forallLj_sound ⟨d'⟩⟩

/-- **Theorem 3.4(2) (Strong Soundness, Multi-Conclusion)** (`arXiv:2109.09591v1`,
``): every `∀HLJ' + (∀-R_ms) + (∃-L_m)`-provable hypersequent
contains a component sequent provable in `∀INT`. -/
theorem thm_3_4_strong_soundness_multi {G : FOHypersequent L α}
    (h : FOHyperProves forallHlj'AllRMsExLMRules G) :
    ∃ S ∈ G, IntFOProvable L α S.toFormula := by
  rcases h with ⟨d⟩
  rcases thm_3_4_extract_multi d with ⟨S, hSG, d', _⟩
  exact ⟨S, hSG, forallLj'_sound ⟨d'⟩⟩

/-- **Theorem 3.4 (Strong Soundness with Universal Closure)** (`arXiv:2109.09591v1`,
``):
1. If `∀HLJ + (∀-R_ms) + (∃-L_m) ⊢ G`, then some single-conclusion component sequent `S ∈ G`
   and all of its universal closures are provable in `∀INT`.
2. If `∀HLJ' + (∀-R_ms) + (∃-L_m) ⊢ G`, then some component sequent `S ∈ G` and all of its
   universal closures are provable in `∀INT`. -/
theorem thm_3_4_strong_soundness :
    (∀ G : FOHypersequent L α, FOHyperProves forallHljAllRMsExLMRules G →
      ∃ S ∈ G, S.2.length ≤ 1 ∧ IntFOProvable L α S.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), IntFOProvable L α (S.toFormula.univCloseList xs)) ∧
    (∀ G : FOHypersequent L α, FOHyperProves forallHlj'AllRMsExLMRules G →
      ∃ S ∈ G, IntFOProvable L α S.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), IntFOProvable L α (S.toFormula.univCloseList xs)) := by
  refine ⟨fun G h ↦ ?_, fun G h ↦ ?_⟩
  · rcases thm_3_4_strong_soundness_single h with ⟨S, hSG, hlen, hval⟩
    exact ⟨S, hSG, hlen, hval, fun xs ↦
      intFOProvable_iff.mpr ((provable_univCloseList_iff _ _ xs).mpr (intFOProvable_iff.mp hval))⟩
  · rcases thm_3_4_strong_soundness_multi h with ⟨S, hSG, hval⟩
    exact ⟨S, hSG, hval, fun xs ↦
      intFOProvable_iff.mpr ((provable_univCloseList_iff _ _ xs).mpr (intFOProvable_iff.mp hval))⟩

/-- **Section 4 Embedding** (`arXiv:2109.09591v1`, ``): every
`∀LJ' + (∀-R_sm)` sequent derivation embeds into `∀HLJ' + (∀-R_mm) + (∃-L_m)`. -/
def sec4_seq_to_hyper {S : FOSequent L α} (d : FOSeqDeriv forallLj'AllRSmRules S) :
    FOHyperDeriv forallHlj'AllRMmExLMRules [S] :=
  d.toFOHyperDeriv rfl (fun _ ↦ rfl) (fun _ ↦ Or.inr rfl)

/-- **Section 4 Extraction** (`arXiv:2109.09591v1`, ``): every derivation in
`∀HLJ' + (∀-R_mm) + (∃-L_m)` extracts to a `∀LJ' + (∀-R_sm)` derivation of one of its component
sequents without increasing steps, formula occurrences, or symbol size. -/
theorem sec4_extract_allRMm_exLM {G : FOHypersequent L α}
    (d : FOHyperDeriv forallHlj'AllRMmExLMRules G) :
    ∃ S ∈ G, ∃ d' : FOSeqDeriv forallLj'AllRSmRules S,
      d'.steps ≤ d.steps ∧ d'.formulaCount ≤ d.formulaCount ∧ d'.symSize ≤ d.symSize := by
  rcases foHyperDeriv_extract_foSeqDeriv (rh := forallHlj'AllRMmExLMRules)
      (rs := forallLj'AllRSmRules) rfl (fun _ ↦ rfl) ⟨rfl, rfl, rfl⟩
      (fun _ ↦ rfl) (fun _ ↦ rfl) d with ⟨S, hSG, d', hst, hw⟩
  exact ⟨S, hSG, d', hst, hw FOSequent.formulaCount, hw FOSequent.symSize⟩

/-- **Section 4 Sequent Equivalence** (`arXiv:2109.09591v1`, ``):
`∀HLJ' + (∀-R_mm) + (∃-L_m)` proves a single-component hypersequent `[S]` if and only if
`∀LJ' + (∀-R_sm)` proves `S`. -/
theorem sec4_proves_iff_seq (S : FOSequent L α) :
    FOHyperProves forallHlj'AllRMmExLMRules [S] ↔ FOSeqProves forallLj'AllRSmRules S := by
  refine ⟨fun ⟨d⟩ ↦ ?_, fun ⟨d⟩ ↦ ⟨sec4_seq_to_hyper d⟩⟩
  rcases sec4_extract_allRMm_exLM d with ⟨T, hT, d', _⟩
  rcases List.mem_singleton.mp hT with rfl
  exact ⟨d'⟩

/-- **Section 4 Strong Soundness** (`arXiv:2109.09591v1`, ``): every
`∀HLJ' + (∀-R_mm) + (∃-L_m)`-provable hypersequent contains a component sequent whose open form
and all universal closures are provable in `∀INT + CD`. -/
theorem sec4_strong_soundness_allRMm_exLM
    {G : FOHypersequent L α} (h : FOHyperProves forallHlj'AllRMmExLMRules G) :
    ∃ S ∈ G, Provable (cdSchemas L α) S.toFormula ∧
      ∀ [DecidableEq α] (xs : List α),
        Provable (cdSchemas L α) (S.toFormula.univCloseList xs) := by
  rcases h with ⟨d⟩
  rcases sec4_extract_allRMm_exLM d with ⟨S, hSG, d', _⟩
  have hprov := forallLj'AllRSm_sound ⟨d'⟩
  exact ⟨S, hSG, hprov, fun xs ↦ (provable_univCloseList_iff _ _ xs).mpr hprov⟩

end ExtractionAndStrongSoundness

/-! ### 5. Remark 3.5: Strong Soundness vs. Communication and Splitting Counterexamples -/

section Remark35

variable {L : Language.{u, v}} {α : Type u'}

/-- **Remark 3.5 (Syntactic Extraction, `HLK + Table 2`)** (`arXiv:2109.09591v1`, Section 3):
every derivation in `HLK + Table 2` extracts to an `LK + Table 2` derivation of one of its
component sequents without increasing steps, formula occurrences, or symbol size. -/
theorem rem_3_5_extract_forallHlkBase {G : FOHypersequent L α}
    (d : FOHyperDeriv forallHlkBaseRules G) :
    ∃ S ∈ G, ∃ d' : FOSeqDeriv forallLkBaseRules S,
      d'.steps ≤ d.steps ∧ d'.formulaCount ≤ d.formulaCount ∧ d'.symSize ≤ d.symSize := by
  rcases foHyperDeriv_extract_foSeqDeriv (rh := forallHlkBaseRules) (rs := forallLkBaseRules)
      rfl id ⟨rfl, rfl, rfl⟩ id id d with ⟨S, hSG, d', hst, hw⟩
  exact ⟨S, hSG, d', hst, hw FOSequent.formulaCount, hw FOSequent.symSize⟩

/-- **Remark 3.5 (Syntactic Extraction, `∀HLK`)** (`arXiv:2109.09591v1`, Section 3): every
derivation in `∀HLK` extracts to a `∀LK` derivation of one of its component sequents without
increasing steps, formula occurrences, or symbol size. -/
theorem rem_3_5_extract_forallHlk {G : FOHypersequent L α}
    (d : FOHyperDeriv forallHlkRules G) :
    ∃ S ∈ G, ∃ d' : FOSeqDeriv forallLkRules S,
      d'.steps ≤ d.steps ∧ d'.formulaCount ≤ d.formulaCount ∧ d'.symSize ≤ d.symSize := by
  rcases foHyperDeriv_extract_foSeqDeriv (rh := forallHlkRules) (rs := forallLkRules)
      rfl id ⟨rfl, rfl, rfl⟩ id id d with ⟨S, hSG, d', hst, hw⟩
  exact ⟨S, hSG, d', hst, hw FOSequent.formulaCount, hw FOSequent.symSize⟩

/-- **Remark 3.5 (Predicate Strong Soundness)** (`arXiv:2109.09591v1`, Section 3, `proc.tex`
lines 608–610): `HLK + Table 2`, `∀HLK`, `∀HLJ`, and `∀HLJ'` satisfy strong soundness: every
derivable hypersequent contains a component sequent whose open form and all universal closures are
provable in `∀CL` (respectively `∀INT`). -/
theorem rem_3_5_fo_strong_soundness :
    (∀ G : FOHypersequent L α, FOHyperProves forallHlkBaseRules G →
      ∃ S ∈ G, ClFOProvable L α S.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), ClFOProvable L α (S.toFormula.univCloseList xs)) ∧
    (∀ G : FOHypersequent L α, FOHyperProves forallHlkRules G →
      ∃ S ∈ G, ClFOProvable L α S.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), ClFOProvable L α (S.toFormula.univCloseList xs)) ∧
    (∀ G : FOHypersequent L α, FOHyperProves forallHljRules G →
      ∃ S ∈ G, S.2.length ≤ 1 ∧ IntFOProvable L α S.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), IntFOProvable L α (S.toFormula.univCloseList xs)) ∧
    (∀ G : FOHypersequent L α, FOHyperProves forallHlj'Rules G →
      ∃ S ∈ G, IntFOProvable L α S.toFormula ∧
        ∀ [DecidableEq α] (xs : List α), IntFOProvable L α (S.toFormula.univCloseList xs)) := by
  refine ⟨fun _ ⟨d⟩ ↦ ?_, fun _ ⟨d⟩ ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_⟩
  · rcases rem_3_5_extract_forallHlkBase d with ⟨S, hSG, d', _⟩
    have hcl := forallLkBase_sound ⟨d'⟩
    exact ⟨S, hSG, hcl, fun xs ↦
      clFOProvable_iff.mpr ((provable_univCloseList_iff _ _ xs).mpr (clFOProvable_iff.mp hcl))⟩
  · rcases rem_3_5_extract_forallHlk d with ⟨S, hSG, d', _⟩
    have hcl := forallLk_sound ⟨d'⟩
    exact ⟨S, hSG, hcl, fun xs ↦
      clFOProvable_iff.mpr ((provable_univCloseList_iff _ _ xs).mpr (clFOProvable_iff.mp hcl))⟩
  · exact thm_3_4_strong_soundness.1 _ (h.mono forallHljRules_le_forallHljAllRMsExLMRules)
  · exact thm_3_4_strong_soundness.2 _ (h.mono forallHlj'Rules_le_forallHlj'AllRMsExLMRules)

private def foHljComSwap (φ ψ : L.IntFormula α) :
    FOHyperDeriv forallHljComRules [([φ], [ψ]), ([ψ], [φ])] :=
  FOHyperDeriv.com (r := forallHljComRules) [] [ψ] [] [φ] [ψ] [φ] rfl (.id ψ) (.id φ)

private def foHlj'RsSwap (φ ψ : L.IntFormula α) :
    FOHyperDeriv forallHlj'RsRules [([φ], [ψ]), ([ψ], [φ])] := by
  have drs : FOHyperDeriv forallHlj'RsRules [([φ.or ψ], [φ]), ([φ.or ψ], [ψ])] :=
    .rs [φ.or ψ] [φ] [ψ] rfl (.orL φ ψ (.iwR ψ (fun h ↦ by cases h) (.id φ))
      (.ieR [] [] ψ φ rfl (.iwR φ (fun h ↦ by cases h) (.id ψ))))
  have dc1 : FOHyperDeriv forallHlj'RsRules [([ψ], [φ]), ([φ.or ψ], [ψ])] :=
    FOHyperDeriv.castHeadL (by simp) (.cut (φ.or ψ) (Γ₀ := [ψ]) (Γ₁ := []) (Δ₀ := [])
      (Δ₁ := [φ]) (fun h ↦ by cases h) (.ee [] _ _ [] (.ew _ (fun h ↦ by cases h)
        (.orR₂ (Δ := []) φ ψ (fun h ↦ by cases h) (.id ψ)))) drs)
  exact FOHyperDeriv.castHeadL (by simp) (.cut (φ.or ψ) (Γ₀ := [φ]) (Γ₁ := [])
    (Δ₀ := []) (Δ₁ := [ψ]) (fun h ↦ by cases h) (.ee [] _ _ [] (.ew _ (fun h ↦ by cases h)
      (.orR₁ (Δ := []) φ ψ (fun h ↦ by cases h) (.id φ)))) (.ee [] _ _ [] dc1))

private def foHlj'LsSwap (φ ψ : L.IntFormula α) :
    FOHyperDeriv forallHlj'LsRules [([φ], [ψ]), ([ψ], [φ])] := by
  have dls : FOHyperDeriv forallHlj'LsRules [([φ], [φ.and ψ]), ([ψ], [φ.and ψ])] :=
    .ls [φ] [ψ] [φ.and ψ] rfl (.andR (Δ := []) φ ψ (fun h ↦ by cases h)
      (.ieL [] [] ψ φ (.iwL ψ (.id φ))) (.iwL φ (.id ψ)))
  have dc1 : FOHyperDeriv forallHlj'LsRules [([φ], [ψ]), ([ψ], [φ.and ψ])] :=
    FOHyperDeriv.castHeadL (by simp) (.cut (φ.and ψ) (Γ₀ := [φ]) (Γ₁ := []) (Δ₀ := [])
      (Δ₁ := [ψ]) (fun h ↦ by cases h) dls (.ee [] _ _ [] (.ew _ (fun h ↦ by cases h)
        (.andL₂ φ ψ (.id ψ)))))
  exact .ee [] _ _ [] (FOHyperDeriv.castHeadL (by simp) (.cut (φ.and ψ) (Γ₀ := [ψ]) (Γ₁ := [])
    (Δ₀ := []) (Δ₁ := [φ]) (fun h ↦ by cases h) (.ee [] _ _ [] dc1) (.ee [] _ _ [] (.ew _
      (fun h ↦ by cases h) (.andL₁ φ ψ (.id φ))))))

/-- Single-world constant-domain classical Kripke carrier built from a first-order `L`-structure
`S` on domain `D`. -/
abbrev oneWorldKripke (D : Type z) (S : L.Structure D) : IntKripkeCarrier L Unit where
  domain _ := D
  struct _ := S
  trans _ := id

/-- Any nonempty single-world carrier `oneWorldKripke D S` satisfies `IsIntKripke`. -/
instance instIsIntKripkeOneWorld (D : Type z) [Nonempty D] (S : L.Structure D) :
    IsIntKripke (oneWorldKripke D S) where
  nonempty_domain _ := ‹Nonempty D›
  trans_refl _ := rfl
  trans_comp _ _ _ := rfl
  trans_funMap _ _ _ _ := rfl
  trans_relMap _ _ _ _ h := h

/-- Any single-world carrier `oneWorldKripke D S` satisfies `IsConstantDomain`. -/
instance instIsConstantDomainOneWorld (D : Type z) (S : L.Structure D) :
    IsConstantDomain (oneWorldKripke D S) where
  trans_surjective _ _ _ := Function.surjective_id

/-- A single-world Kripke model refuting `FOSequent.toFormula ([φ], [ψ])` witnesses unprovability
even from `linSchemas L α ∪ cdSchemas L α ∪ dneSchemas L α`, and hence in `∀CL`, `∀GD`,
`∀INT + LIN`, `∀INT + CD`, and `∀INT`. -/
theorem not_provable_classical_sequent_of_oneWorld (D : Type z) [Nonempty D]
    (S : L.Structure D) (v : α → D) {φ ψ : L.IntFormula α}
    (hφ : (oneWorldKripke D S).Forces () v Fin.elim0 φ)
    (hψ : ¬ (oneWorldKripke D S).Forces () v Fin.elim0 ψ) :
    ¬ Provable (linSchemas L α ∪ cdSchemas L α ∪ dneSchemas L α)
        (FOSequent.toFormula ([φ], [ψ])) := by
  intro hprov
  have hvalid : (oneWorldKripke D S).ValidInKripke (FOSequent.toFormula ([φ], [ψ])) := by
    refine Provable.validInKripke ?_ hprov
    rintro θ ((hlin | hcd) | hdne)
    · exact validInKripke_linSchemas_of_isUpwardLinear
        (fun _ _ _ _ _ ↦ Or.inl le_rfl) θ hlin
    · exact validInKripke_cdSchemas_of_isConstantDomain θ hcd
    · exact validInKripke_dneSchemas_of_symm (fun _ _ _ ↦ le_rfl) θ hdne
  have hforce := hvalid () v Fin.elim0
  rw [FOSequent.toFormula_mk, foBigAndList_singleton, foBigOrList_singleton,
    IntKripkeCarrier.forces_imp] at hforce
  exact hψ (hforce le_rfl hφ)

@[instance_reducible]
private def swapCounterStruct (pVal qVal : Prop) : cdCounterLang.Structure Unit where
  funMap := fun {_} f ↦ Empty.elim f
  RelMap := fun {n} R _ ↦ match n, R with
    | 0, .p => pVal
    | 1, .q => qVal

/-- **Remark 3.5 (Failure of Predicate Strong Soundness with Communication / Splitting)**
(`arXiv:2109.09591v1`, Section 3): for `φ = p` and `ψ = ∃ x, Q(x)` over `cdCounterLang`, the
hypersequent `φ ⇒ ψ | ψ ⇒ φ` is derivable in `∀HLJ + (com)`, `∀HLJ' + (com)`,
`∀HLJ + (∀-R_ms) + (com)`, `∀HLJ' + (∀-R_ms) + (com)`, `∀HLJ' + (rs)`, `∀HLJ' + (ls)`,
`∀HLJ' + (∀-R_ms) + (rs)`, and `∀HLJ' + (∀-R_ms) + (ls)`, yet neither component sequent is
provable in `∀INT`, `∀INT + CD`, `∀INT + LIN`, `∀GD`, `∀CL`, or
`∀INT + LIN + CD + DNE`. -/
theorem rem_3_5_fo_not_strong_sound :
    let φ : cdCounterLang.IntFormula α := rel cdCounterLang.p Fin.elim0
    let ψ : cdCounterLang.IntFormula α := (rel cdCounterLang.Q ![Term.var (.inr 0)]).ex
    let G : FOHypersequent cdCounterLang α := [([φ], [ψ]), ([ψ], [φ])]
    FOHyperProves forallHljComRules G ∧
    FOHyperProves forallHlj'ComRules G ∧
    FOHyperProves forallHljAllRMsComRules G ∧
    FOHyperProves forallHlj'AllRMsComRules G ∧
    FOHyperProves forallHlj'RsRules G ∧
    FOHyperProves forallHlj'LsRules G ∧
    FOHyperProves forallHlj'AllRMsRsRules G ∧
    FOHyperProves forallHlj'AllRMsLsRules G ∧
    (∀ S ∈ G,
      ¬ Provable (linSchemas cdCounterLang α ∪ cdSchemas cdCounterLang α ∪
          dneSchemas cdCounterLang α) S.toFormula ∧
      ¬ ClFOProvable cdCounterLang α S.toFormula ∧
      ¬ GdFOProvable cdCounterLang α S.toFormula ∧
      ¬ LinFOProvable cdCounterLang α S.toFormula ∧
      ¬ Provable (cdSchemas cdCounterLang α) S.toFormula ∧
      ¬ IntFOProvable cdCounterLang α S.toFormula) := by
  intro φ ψ G
  have hcom : FOHyperProves forallHljComRules G := ⟨foHljComSwap φ ψ⟩
  have hrs : FOHyperProves forallHlj'RsRules G := ⟨foHlj'RsSwap φ ψ⟩
  have hls : FOHyperProves forallHlj'LsRules G := ⟨foHlj'LsSwap φ ψ⟩
  refine ⟨hcom, hcom.mono forallHljComRules_le_forallHlj'ComRules,
    hcom.mono forallHljComRules_le_forallHljAllRMsComRules,
    (hcom.mono forallHljComRules_le_forallHljAllRMsComRules).mono
      forallHljAllRMsComRules_le_forallHlj'AllRMsComRules,
    hrs, hls, hrs.mono forallHlj'RsRules_le_forallHlj'AllRMsRsRules,
    hls.mono forallHlj'LsRules_le_forallHlj'AllRMsLsRules, fun S hS ↦ ?_⟩
  have hNotCl : ¬ Provable (linSchemas cdCounterLang α ∪ cdSchemas cdCounterLang α ∪
      dneSchemas cdCounterLang α) S.toFormula := by
    rcases List.mem_cons.mp hS with rfl | hS'
    · refine not_provable_classical_sequent_of_oneWorld Unit (swapCounterStruct True False)
        (fun _ ↦ ()) ?_ ?_
      · exact trivial
      · rw [IntKripkeCarrier.forces_ex]; rintro ⟨_, hfalse⟩; exact hfalse
    · rcases List.mem_cons.mp hS' with rfl | hnil
      · refine not_provable_classical_sequent_of_oneWorld Unit (swapCounterStruct False True)
          (fun _ ↦ ()) ?_ ?_
        · rw [IntKripkeCarrier.forces_ex]; exact ⟨(), trivial⟩
        · exact fun hfalse ↦ hfalse
      · exact False.elim ((List.mem_nil_iff _).mp hnil)
  exact ⟨hNotCl,
    fun h ↦ hNotCl ((clFOProvable_iff.mp h).mono Set.subset_union_right),
    fun h ↦ hNotCl ((gdFOProvable_iff.mp h).mono Set.subset_union_left),
    fun h ↦ hNotCl ((linFOProvable_iff.mp h).mono
      (Set.subset_union_left.trans Set.subset_union_left)),
    fun h ↦ hNotCl (h.mono (Set.subset_union_right.trans Set.subset_union_left)),
    fun h ↦ hNotCl ((intFOProvable_iff.mp h).mono (Set.empty_subset _))⟩

@[instance_reducible]
private def boolUnaryCounterStruct : cdCounterLang.Structure Bool where
  funMap := fun {_} f ↦ Empty.elim f
  RelMap := fun {n} R xs ↦ match n, R with
    | 0, .p => True
    | 1, .q => xs 0 = true

/-- **Eigenvariable Freshness Erratum Counterexample** (`proc.tex` lines 337, 625, and 629,
`arXiv:2109.09591v1`): over `cdCounterLang` with `Q(x)`, the identity premise `[Q(x)] ⇒ [Q(x)]`
is derivable in `∀HLJ`, whereas omitting the eigenvariable freshness side condition allows
`(∃-L_m)` to conclude `[∃ x, Q(x)] ⇒ [Q(x)]` and `(∀-R_mm)`/`(∀-R_sm)` to conclude
`[Q(x)] ⇒ [∀ x, Q(x)]`, both of whose open translations and universal closures fail in `∀CL` and
`∀GD` (refuted in a 1-world 2-element `Bool` constant-domain model). -/
theorem errata_quantifier_unrestricted_unsound [DecidableEq α] (x : α) :
    let qx : cdCounterLang.IntFormula α := rel cdCounterLang.Q ![Term.var (.inl x)]
    let G_prem : FOHypersequent cdCounterLang α := [([qx], [qx])]
    let G_ex : FOHypersequent cdCounterLang α := [([(qx.abstractVar x).ex], [qx])]
    let G_all : FOHypersequent cdCounterLang α := [([qx], [(qx.abstractVar x).all])]
    FOHyperProves forallHljRules G_prem ∧
    ¬ ClFOProvable cdCounterLang α G_ex.toFormula ∧
    ¬ ClFOProvable cdCounterLang α (G_ex.toFormula.univCloseList [x]) ∧
    ¬ ClFOProvable cdCounterLang α G_all.toFormula ∧
    ¬ ClFOProvable cdCounterLang α (G_all.toFormula.univCloseList [x]) ∧
    ¬ GdFOProvable cdCounterLang α G_ex.toFormula ∧
    ¬ GdFOProvable cdCounterLang α (G_ex.toFormula.univCloseList [x]) ∧
    ¬ GdFOProvable cdCounterLang α G_all.toFormula ∧
    ¬ GdFOProvable cdCounterLang α (G_all.toFormula.univCloseList [x]) := by
  intro qx G_prem G_ex G_all
  have hq : qx.abstractVar x = rel cdCounterLang.Q ![Term.var (.inr 0)] := by
    simp only [qx, abstractVar_def, abstractIdx]
    congr 1; funext i; fin_cases i; simp [abstractIdxVar]
  let M := oneWorldKripke Bool boolUnaryCounterStruct
  have hnot_cl_ex : ¬ ClFOProvable cdCounterLang α G_ex.toFormula := by
    intro hcl
    have hforce := hcl.validInKripke_of_symm (M := M) (fun _ _ _ ↦ le_rfl)
      () (fun _ : α ↦ false) Fin.elim0
    rw [FOHypersequent.toFormula_singleton, FOSequent.toFormula_mk, foBigAndList_singleton,
      foBigOrList_singleton, hq, IntKripkeCarrier.forces_imp] at hforce
    have hex : M.Forces () (M.trans le_rfl ∘ fun _ : α ↦ false) (M.trans le_rfl ∘ Fin.elim0)
        (rel cdCounterLang.Q ![Term.var (.inr 0)]).ex := by
      rw [IntKripkeCarrier.forces_ex]
      exact ⟨true, rfl⟩
    have hf : (false : Bool) = true := hforce le_rfl hex
    exact Bool.false_ne_true hf
  have hnot_cl_all : ¬ ClFOProvable cdCounterLang α G_all.toFormula := by
    intro hcl
    have hforce := hcl.validInKripke_of_symm (M := M) (fun _ _ _ ↦ le_rfl)
      () (fun _ : α ↦ true) Fin.elim0
    rw [FOHypersequent.toFormula_singleton, FOSequent.toFormula_mk, foBigAndList_singleton,
      foBigOrList_singleton, hq, IntKripkeCarrier.forces_imp] at hforce
    have hall := hforce le_rfl (rfl : (true : Bool) = true)
    rw [IntKripkeCarrier.forces_all] at hall
    have hf : (false : Bool) = true := hall le_rfl false
    exact Bool.false_ne_true hf
  have hnot_cl_ex_cl : ¬ ClFOProvable cdCounterLang α (G_ex.toFormula.univCloseList [x]) :=
    fun h ↦ hnot_cl_ex (clFOProvable_iff.mpr
      ((provable_univCloseList_iff _ _ [x]).mp (clFOProvable_iff.mp h)))
  have hnot_cl_all_cl : ¬ ClFOProvable cdCounterLang α (G_all.toFormula.univCloseList [x]) :=
    fun h ↦ hnot_cl_all (clFOProvable_iff.mpr
      ((provable_univCloseList_iff _ _ [x]).mp (clFOProvable_iff.mp h)))
  exact ⟨⟨.id qx⟩, hnot_cl_ex, hnot_cl_ex_cl, hnot_cl_all, hnot_cl_all_cl,
    fun h ↦ hnot_cl_ex h.clFOProvable, fun h ↦ hnot_cl_ex_cl h.clFOProvable,
    fun h ↦ hnot_cl_all h.clFOProvable, fun h ↦ hnot_cl_all_cl h.clFOProvable⟩

end Remark35

end Papers.arxiv_2109_09591
