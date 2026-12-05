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

/-!
# Syntactic Rule Soundness Bridges for Hypersequent and Sequent Calculi

First-order Hilbert derivations validating the hypersequent and sequent rules of
*Hypersequent Calculi for Intermediate Predicate Logics* (`arXiv:2109.09591v1`), including the
Section 1 `(∃-L_m)` soundness derivation (`proc.tex` lines 339–345), the Section 2 right- and
left-splitting formula derivations (`proc.tex` lines 437–443 and 481–483), Avron's communication
rule bridge (`proc.tex` lines 514–517), and the Section 3–4 quantifier rule bridges (`(∀-R_ss)`,
`(∃-L_s)`, `(∀-R_ms)`, `(∀-R_mm)`, `(∀-R_sm)`, `(∀-L)`, `(∃-R)`).

## Main declarations

- `Papers.arxiv_2109_09591.rsFormula`,
  `Papers.arxiv_2109_09591.provable_rsFormula_of_lin`: right-splitting implication distribution
  formula `(γ → (δ₁ ∨ δ₂)) → ((γ → δ₁) ∨ (γ → δ₂))` and its derivation from `linSchemas` (used in
  Theorem 2.3(2)).
- `Papers.arxiv_2109_09591.provable_com_or`, `Papers.arxiv_2109_09591.provable_rs_or`,
  `Papers.arxiv_2109_09591.provable_ls_or`: hypersequent side-context soundness bridges for
  `(com)`, `(rs)`, and `(ls)` under `linSchemas`.
- `Papers.arxiv_2109_09591.provable_allR_ss`, `Papers.arxiv_2109_09591.provable_exL_s`,
  `Papers.arxiv_2109_09591.provable_allL_or`, `Papers.arxiv_2109_09591.provable_exR_or`:
  intuitionistic quantifier rule soundness bridges.
- `Papers.arxiv_2109_09591.provable_allR_ms`, `Papers.arxiv_2109_09591.provable_exL_m`,
  `Papers.arxiv_2109_09591.provable_allR_mm`, `Papers.arxiv_2109_09591.provable_allR_sm`,
  `Papers.arxiv_2109_09591.provable_cdSchemas_of_dneSchemas`: constant-domain quantifier rule
  soundness bridges (including classical `dneSchemas` instantiation).

## Source correspondence

- `proc.tex` (`arXiv:2109.09591v1`):
  - Section 1 (`lines 335–347`): `(∃-L_m)` soundness derivation via `CD` (`provable_exL_m`).
  - Section 2 (`lines 426–443`, `lines 470–483`): `(rs)` and `(ls)` soundness derivations
    (`rsFormula`, `provable_rsFormula_of_lin`, `provable_rs_or`, `provable_ls_or`).
  - Section 3 (`lines 504–517`, `lines 530–610`): `(com)` and Gentzen quantifier rule soundness
    bridges (`provable_com_or`, `provable_allR_ss`, `provable_exL_s`).
  - Section 4 (`lines 621–636`): `(∀-R_mm)` and `(∀-R_sm)` soundness bridges
    (`provable_allR_mm`, `provable_allR_sm`).
-/

public section

universe u u' v

namespace Papers.arxiv_2109_09591

open FirstOrder FirstOrder.Language FirstOrder.Language.IntBoundedFormula

section RuleSoundnessBridges

variable {L : Language.{u, v}} {α : Type u'}

private lemma provable_heyting {k : ℕ} {Ax : Set (L.IntFormula α)} {n : ℕ}
    (v : Fin k → L.IntBoundedFormula α n) (θ : IntFormula (Fin k))
    (h : ∀ (H : Type) [HeytingAlgebra H] (w : Fin k → H), θ.eval w = ⊤) :
    Provable Ax (θ.toFirstOrder v) :=
  IntFormula.provable_toFirstOrder v
    (IntProvable.iff_forall_eval_eq_top.mpr fun H _ w _ ↦ h H w)

private lemma provable_or_imp_left {Ax : Set (L.IntFormula α)} {φ φ' η : L.IntFormula α}
    (himp : Provable Ax (φ.imp φ')) (h : Provable Ax (φ.or η)) :
    Provable Ax (φ'.or η) :=
  Provable.or_elim (Provable.imp_trans himp (.propD1 φ' η)) (.propD2 φ' η) h

private lemma provable_or_comm {Ax : Set (L.IntFormula α)} {n : ℕ}
    (φ ψ : L.IntBoundedFormula α n) :
    Provable Ax ((φ.or ψ).imp (ψ.or φ)) :=
  Provable.or_imp_iff.mpr ⟨.propD2 ψ φ, .propD1 ψ φ⟩

private lemma provable_all_imp_all {Ax : Set (L.IntFormula α)} {n : ℕ}
    {φ ψ : L.IntBoundedFormula α (n + 1)} (h : Provable Ax (φ.imp ψ)) :
    Provable Ax (φ.all.imp ψ.all) :=
  .mp (.allDist φ ψ) (.gen h)

/-- Right-splitting formula `(γ → (δ₁ ∨ δ₂)) → ((γ → δ₁) ∨ (γ → δ₂))` from Theorem 2.3
(`arXiv:2109.09591v1`, Section 2). -/
def rsFormula {n : ℕ} (γ δ₁ δ₂ : L.IntBoundedFormula α n) : L.IntBoundedFormula α n :=
  (γ.imp (δ₁.or δ₂)).imp ((γ.imp δ₁).or (γ.imp δ₂))

/-- Definitional unfolding of `rsFormula`. -/
lemma rsFormula_def {n : ℕ} (γ δ₁ δ₂ : L.IntBoundedFormula α n) :
    rsFormula γ δ₁ δ₂ = (γ.imp (δ₁.or δ₂)).imp ((γ.imp δ₁).or (γ.imp δ₂)) := by rfl

/-- Right-splitting schema `(γ → (δ₁ ∨ δ₂)) → ((γ → δ₁) ∨ (γ → δ₂))` is provable from
`linSchemas L α` (Theorem 2.3 proof, `proc.tex` lines 437–443). -/
theorem provable_rsFormula_of_lin (γ δ₁ δ₂ : L.IntFormula α) :
    Provable (linSchemas L α) (rsFormula γ δ₁ δ₂) := by
  have hlin : Provable (linSchemas L α)
      ((IntFormula.dummett (.var 1) (.var 2)).toFirstOrder ![γ, δ₁, δ₂]) := by
    simpa [dummettFormula_def] using
      (Provable.hyp (dummettFormula_mem_linSchemas δ₁ δ₂))
  have ht := provable_heyting (Ax := linSchemas L α) ![γ, δ₁, δ₂]
    ((IntFormula.dummett (.var 1) (.var 2)).imp
      (((IntFormula.var 0).imp ((IntFormula.var 1).or (IntFormula.var 2))).imp
        (((IntFormula.var 0).imp (IntFormula.var 1)).or
          ((IntFormula.var 0).imp (IntFormula.var 2)))))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_or, IntFormula.eval_var,
        IntFormula.dummett_def, himp_eq_top_iff]
      rw [le_himp_iff, inf_sup_right]
      refine sup_le ?_ ?_
      · refine le_sup_of_le_right (le_himp_iff.mpr ?_)
        calc
          ((w 1 ⇨ w 2) ⊓ (w 0 ⇨ (w 1 ⊔ w 2))) ⊓ w 0
            = (w 1 ⇨ w 2) ⊓ ((w 0 ⇨ (w 1 ⊔ w 2)) ⊓ w 0) := inf_assoc _ _ _
          _ ≤ (w 1 ⇨ w 2) ⊓ (w 1 ⊔ w 2) := inf_le_inf_left _ himp_inf_le
          _ = ((w 1 ⇨ w 2) ⊓ w 1) ⊔ ((w 1 ⇨ w 2) ⊓ w 2) := inf_sup_left _ _ _
          _ ≤ w 2 := sup_le himp_inf_le inf_le_right
      · refine le_sup_of_le_left (le_himp_iff.mpr ?_)
        calc
          ((w 2 ⇨ w 1) ⊓ (w 0 ⇨ (w 1 ⊔ w 2))) ⊓ w 0
            = (w 2 ⇨ w 1) ⊓ ((w 0 ⇨ (w 1 ⊔ w 2)) ⊓ w 0) := inf_assoc _ _ _
          _ ≤ (w 2 ⇨ w 1) ⊓ (w 1 ⊔ w 2) := inf_le_inf_left _ himp_inf_le
          _ = ((w 2 ⇨ w 1) ⊓ w 1) ⊔ ((w 2 ⇨ w 1) ⊓ w 2) := inf_sup_left _ _ _
          _ ≤ w 1 := sup_le inf_le_right himp_inf_le
  simpa [rsFormula_def] using Provable.mp ht hlin

/-- Soundness of Avron's hypersequent communication rule `(com)` with side context `η` under
`linSchemas L α ⊆ Ax` (Theorem 3.2 proof, `proc.tex` lines 514–517). -/
theorem provable_com_or {Ax : Set (L.IntFormula α)} (hlin : linSchemas L α ⊆ Ax)
    {γ δ θ γ' δ' θ' η : L.IntFormula α}
    (h₁ : Provable Ax (((γ.and δ).imp θ).or η))
    (h₂ : Provable Ax (((γ'.and δ').imp θ').or η)) :
    Provable Ax (((γ.and δ').imp θ).or (((γ'.and δ).imp θ').or η)) := by
  let v : Fin 7 → L.IntFormula α := ![γ, δ, θ, γ', δ', θ', η]
  have hdum : Provable Ax ((IntFormula.dummett (.var 1) (.var 4)).toFirstOrder v) := by
    simpa [v, dummettFormula_def] using
      (Provable.hyp (hlin (dummettFormula_mem_linSchemas δ δ')))
  have ht := provable_heyting (Ax := Ax) v
    ((IntFormula.dummett (.var 1) (.var 4)).imp
      (((((IntFormula.var 0).and (IntFormula.var 1)).imp
            (IntFormula.var 2)).or (IntFormula.var 6)).imp
        (((((IntFormula.var 3).and (IntFormula.var 4)).imp
              (IntFormula.var 5)).or (IntFormula.var 6)).imp
          ((((IntFormula.var 0).and (IntFormula.var 4)).imp
              (IntFormula.var 2)).or
            (((((IntFormula.var 3).and (IntFormula.var 1)).imp
                  (IntFormula.var 5)).or (IntFormula.var 6)))))))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_or,
        IntFormula.eval_var, IntFormula.dummett_def, himp_eq_top_iff]
      rw [le_himp_iff, le_himp_iff]
      have hleft : (w 4 ⇨ w 1) ⊓ (((w 0 ⊓ w 1) ⇨ w 2) ⊔ w 6) ≤
          ((w 0 ⊓ w 4) ⇨ w 2) ⊔ (((w 3 ⊓ w 1) ⇨ w 5) ⊔ w 6) := by
        rw [inf_sup_left]
        refine sup_le ?_ (le_sup_of_le_right (le_sup_of_le_right inf_le_right))
        refine le_sup_of_le_left (le_himp_iff.mpr ?_)
        calc
          ((w 4 ⇨ w 1) ⊓ ((w 0 ⊓ w 1) ⇨ w 2)) ⊓ (w 0 ⊓ w 4)
            = (w 0 ⊓ ((w 4 ⇨ w 1) ⊓ w 4)) ⊓ ((w 0 ⊓ w 1) ⇨ w 2) := by ac_rfl
          _ ≤ (w 0 ⊓ w 1) ⊓ ((w 0 ⊓ w 1) ⇨ w 2) :=
            inf_le_inf_right _ (inf_le_inf_left _ himp_inf_le)
          _ ≤ w 2 := inf_himp_le
      have hright : (w 1 ⇨ w 4) ⊓ (((w 3 ⊓ w 4) ⇨ w 5) ⊔ w 6) ≤
          ((w 0 ⊓ w 4) ⇨ w 2) ⊔ (((w 3 ⊓ w 1) ⇨ w 5) ⊔ w 6) := by
        rw [inf_sup_left]
        refine sup_le ?_ (le_sup_of_le_right (le_sup_of_le_right inf_le_right))
        refine le_sup_of_le_right (le_sup_of_le_left (le_himp_iff.mpr ?_))
        calc
          ((w 1 ⇨ w 4) ⊓ ((w 3 ⊓ w 4) ⇨ w 5)) ⊓ (w 3 ⊓ w 1)
            = (w 3 ⊓ ((w 1 ⇨ w 4) ⊓ w 1)) ⊓ ((w 3 ⊓ w 4) ⇨ w 5) := by ac_rfl
          _ ≤ (w 3 ⊓ w 4) ⊓ ((w 3 ⊓ w 4) ⇨ w 5) :=
            inf_le_inf_right _ (inf_le_inf_left _ himp_inf_le)
          _ ≤ w 5 := inf_himp_le
      rw [inf_sup_right, inf_sup_right]
      exact sup_le ((inf_le_inf_right _ inf_le_left).trans hright) (inf_le_left.trans hleft)
  exact Provable.mp (Provable.mp (Provable.mp ht hdum) h₁) h₂

/-- Soundness of the hypersequent right-split rule `(rs)` with side context `η` under
`linSchemas L α ⊆ Ax` (Theorem 2.3(2), `proc.tex` lines 437–443). -/
theorem provable_rs_or {Ax : Set (L.IntFormula α)} (hlin : linSchemas L α ⊆ Ax)
    {γ δ₁ δ₂ η : L.IntFormula α} (h : Provable Ax ((γ.imp (δ₁.or δ₂)).or η)) :
    Provable Ax (((γ.imp δ₁).or (γ.imp δ₂)).or η) :=
  provable_or_imp_left ((provable_rsFormula_of_lin γ δ₁ δ₂).mono hlin) h

/-- Soundness of the hypersequent left-split rule `(ls)` with side context `η` under
`linSchemas L α ⊆ Ax` (Theorem 2.6(2), `proc.tex` lines 481–483). -/
theorem provable_ls_or {Ax : Set (L.IntFormula α)} (hlin : linSchemas L α ⊆ Ax)
    {γ₁ γ₂ δ η : L.IntFormula α} (h : Provable Ax (((γ₁.and γ₂).imp δ).or η)) :
    Provable Ax (((γ₁.imp δ).or (γ₂.imp δ)).or η) :=
  provable_or_imp_left ((provable_gdmFormula_of_lin γ₁ γ₂ δ).mono hlin) h

/-- Soundness of the single-component single-conclusioned `∀`-right rule `(∀-R_ss)`:
if `x ∉ γ.freeVarFinset` and `Ax ⊢ γ → φ`, then `Ax ⊢ γ → ∀ x, φ`. -/
theorem provable_allR_ss [DecidableEq α] {Ax : Set (L.IntFormula α)} (x : α)
    {γ φ : L.IntFormula α} (hγ : x ∉ γ.freeVarFinset) (h : Provable Ax (γ.imp φ)) :
    Provable Ax (γ.imp (φ.abstractVar x).all) := by
  have hgen : Provable Ax ((γ.imp φ).abstractVar x).all := .genFree x h
  rw [abstractVar_imp, abstractVar_liftAt_one_zero x γ hγ] at hgen
  exact Provable.imp_trans (.allVac γ) (.mp (.allDist (γ.liftAt 1 0) (φ.abstractVar x)) hgen)

/-- Soundness of the single-component `∃`-left rule `(∃-L_s)`:
if `x ∉ γ.freeVarFinset`, `x ∉ δ.freeVarFinset`, and `Ax ⊢ (φ ∧ γ) → δ`, then
`Ax ⊢ ((∃ x, φ) ∧ γ) → δ`. -/
theorem provable_exL_s [DecidableEq α] {Ax : Set (L.IntFormula α)} (x : α)
    {φ γ δ : L.IntFormula α} (hγ : x ∉ γ.freeVarFinset) (hδ : x ∉ δ.freeVarFinset)
    (h : Provable Ax ((φ.and γ).imp δ)) :
    Provable Ax (((φ.abstractVar x).ex.and γ).imp δ) := by
  have h₁ : Provable Ax (φ.imp (γ.imp δ)) := Provable.and_imp_iff.mp h
  have hfresh : x ∉ (γ.imp δ).freeVarFinset := by simp [hγ, hδ]
  have hgen : Provable Ax ((φ.imp (γ.imp δ)).abstractVar x).all := .genFree x h₁
  rw [abstractVar_imp, abstractVar_liftAt_one_zero x (γ.imp δ) hfresh] at hgen
  exact Provable.and_imp_iff.mpr (.mp (.exElim (φ.abstractVar x) (γ.imp δ)) hgen)

private lemma provable_all_or_of_cdFn [DecidableEq α] {Ax : Set (L.IntFormula α)}
    (hcd : ∀ (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1), Provable Ax (cdFormula φ ψ))
    (x : α) {A η : L.IntFormula α} (hη : x ∉ η.freeVarFinset) (h : Provable Ax (A.or η)) :
    Provable Ax ((A.abstractVar x).all.or η) := by
  have hgen : Provable Ax ((A.or η).abstractVar x).all := .genFree x h
  rw [abstractVar_or, abstractVar_liftAt_one_zero x η hη] at hgen
  have hswap : Provable Ax ((η.liftAt 1 0).or (A.abstractVar x)).all :=
    .mp (provable_all_imp_all (provable_or_comm (A.abstractVar x) (η.liftAt 1 0))) hgen
  have hcdInst : Provable Ax (cdFormula η (A.abstractVar x)) := hcd η (A.abstractVar x)
  rw [cdFormula_def] at hcdInst
  exact .mp (provable_or_comm η (A.abstractVar x).all) (.mp hcdInst hswap)

private lemma provable_imp_imp_trans {Ax : Set (L.IntFormula α)}
    {α₀ β₀ γ₀ : L.IntFormula α}
    (h₁ : Provable Ax (β₀.imp γ₀)) (h₂ : Provable Ax (α₀.imp β₀)) :
    Provable Ax (α₀.imp γ₀) :=
  Provable.imp_trans h₂ h₁

/-- Soundness of the multi-component single-conclusioned `∀`-right rule `(∀-R_ms)` whenever `Ax`
proves all depth-`0` `cdFormula` instances. -/
theorem provable_allR_ms [DecidableEq α] {Ax : Set (L.IntFormula α)}
    (hcd : ∀ (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1), Provable Ax (cdFormula φ ψ))
    (x : α) {γ φ η : L.IntFormula α}
    (hγ : x ∉ γ.freeVarFinset) (hη : x ∉ η.freeVarFinset)
    (h : Provable Ax ((γ.imp φ).or η)) :
    Provable Ax ((γ.imp (φ.abstractVar x).all).or η) := by
  have hall := provable_all_or_of_cdFn hcd x hη h
  rw [abstractVar_imp, abstractVar_liftAt_one_zero x γ hγ] at hall
  have himp : Provable Ax
      (((γ.liftAt 1 0).imp (φ.abstractVar x)).all.imp (γ.imp (φ.abstractVar x).all)) := by
    have hd : Provable Ax (((γ.liftAt 1 0).imp (φ.abstractVar x)).all.imp
        ((γ.liftAt 1 0).all.imp (φ.abstractVar x).all)) := .allDist _ _
    have ht := provable_heyting (Ax := Ax)
      ![((γ.liftAt 1 0).imp (φ.abstractVar x)).all, γ, (γ.liftAt 1 0).all,
        (φ.abstractVar x).all]
      (((IntFormula.var 0).imp ((IntFormula.var 2).imp (IntFormula.var 3))).imp
        (((IntFormula.var 1).imp (IntFormula.var 2)).imp
          ((IntFormula.var 0).imp ((IntFormula.var 1).imp (IntFormula.var 3)))))
      fun H _ w ↦ by
        simp only [IntFormula.eval_imp, IntFormula.eval_var, himp_eq_top_iff]
        rw [le_himp_iff, le_himp_iff, le_himp_iff]
        calc
          (((w 0 ⇨ (w 2 ⇨ w 3)) ⊓ (w 1 ⇨ w 2)) ⊓ w 0) ⊓ w 1
            = ((w 0 ⇨ (w 2 ⇨ w 3)) ⊓ w 0) ⊓ ((w 1 ⇨ w 2) ⊓ w 1) := by ac_rfl
          _ ≤ (w 2 ⇨ w 3) ⊓ w 2 := inf_le_inf himp_inf_le himp_inf_le
          _ ≤ w 3 := himp_inf_le
    exact .mp (.mp ht hd) (.allVac γ)
  exact provable_or_imp_left himp hall

/-- Soundness of the multi-component `∃`-left rule `(∃-L_m)` whenever `Ax` proves all depth-`0`
`cdFormula` instances (`proc.tex` Section 1, lines 339–345). -/
theorem provable_exL_m [DecidableEq α] {Ax : Set (L.IntFormula α)}
    (hcd : ∀ (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1), Provable Ax (cdFormula φ ψ))
    (x : α) {φ γ δ η : L.IntFormula α}
    (hγ : x ∉ γ.freeVarFinset) (hδ : x ∉ δ.freeVarFinset) (hη : x ∉ η.freeVarFinset)
    (h : Provable Ax (((φ.and γ).imp δ).or η)) :
    Provable Ax ((((φ.abstractVar x).ex.and γ).imp δ).or η) := by
  have hall := provable_all_or_of_cdFn hcd x hη h
  rw [abstractVar_imp, abstractVar_and, abstractVar_liftAt_one_zero x γ hγ,
    abstractVar_liftAt_one_zero x δ hδ] at hall
  have hcurry : Provable Ax
      ((((φ.abstractVar x).and (γ.liftAt 1 0)).imp (δ.liftAt 1 0)).imp
        ((φ.abstractVar x).imp ((γ.imp δ).liftAt 1 0))) := by
    rw [liftAt_imp]
    exact provable_heyting ![(φ.abstractVar x), (γ.liftAt 1 0), (δ.liftAt 1 0)]
      ((((IntFormula.var 0).and (IntFormula.var 1)).imp (IntFormula.var 2)).imp
        ((IntFormula.var 0).imp ((IntFormula.var 1).imp (IntFormula.var 2))))
      fun H _ w ↦ by
        simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_var, himp_eq_top_iff]
        rw [le_himp_iff, le_himp_iff, inf_assoc]
        exact himp_inf_le
  have hex : Provable Ax
      ((((φ.abstractVar x).and (γ.liftAt 1 0)).imp (δ.liftAt 1 0)).all.imp
        ((φ.abstractVar x).ex.imp (γ.imp δ))) :=
    Provable.imp_trans (provable_all_imp_all hcurry) (.exElim (φ.abstractVar x) (γ.imp δ))
  have huncurry : Provable Ax
      (((φ.abstractVar x).ex.imp (γ.imp δ)).imp (((φ.abstractVar x).ex.and γ).imp δ)) :=
    provable_heyting ![(φ.abstractVar x).ex, γ, δ]
      (((IntFormula.var 0).imp ((IntFormula.var 1).imp (IntFormula.var 2))).imp
        (((IntFormula.var 0).and (IntFormula.var 1)).imp (IntFormula.var 2)))
      fun H _ w ↦ by
        simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_var, himp_eq_top_iff]
        rw [le_himp_iff, ← inf_assoc]
        exact (inf_le_inf_right _ himp_inf_le).trans himp_inf_le
  exact provable_or_imp_left (Provable.imp_trans hex huncurry) hall

private lemma provable_all_imp_or_to_imp_or_all {Ax : Set (L.IntFormula α)}
    (hcd : ∀ (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1), Provable Ax (cdFormula φ ψ))
    (γ δ : L.IntFormula α) (A : L.IntBoundedFormula α 1) :
    Provable Ax (((γ.liftAt 1 0).imp ((δ.liftAt 1 0).or A)).all.imp (γ.imp (δ.or A.all))) := by
  have hd : Provable Ax (((γ.liftAt 1 0).imp ((δ.liftAt 1 0).or A)).all.imp
      ((γ.liftAt 1 0).all.imp ((δ.liftAt 1 0).or A).all)) := .allDist _ _
  have hcdInst : Provable Ax (cdFormula δ A) := hcd δ A
  rw [cdFormula_def] at hcdInst
  have ht := provable_heyting (Ax := Ax)
    ![((γ.liftAt 1 0).imp ((δ.liftAt 1 0).or A)).all, γ, (γ.liftAt 1 0).all,
      ((δ.liftAt 1 0).or A).all, δ.or A.all]
    (((IntFormula.var 0).imp ((IntFormula.var 2).imp (IntFormula.var 3))).imp
      (((IntFormula.var 1).imp (IntFormula.var 2)).imp
        (((IntFormula.var 3).imp (IntFormula.var 4)).imp
          ((IntFormula.var 0).imp ((IntFormula.var 1).imp (IntFormula.var 4))))))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_var, himp_eq_top_iff]
      rw [le_himp_iff, le_himp_iff, le_himp_iff, le_himp_iff]
      calc
        ((((w 0 ⇨ (w 2 ⇨ w 3)) ⊓ (w 1 ⇨ w 2)) ⊓ (w 3 ⇨ w 4)) ⊓ w 0) ⊓ w 1
          = (((w 0 ⇨ (w 2 ⇨ w 3)) ⊓ w 0) ⊓ ((w 1 ⇨ w 2) ⊓ w 1)) ⊓ (w 3 ⇨ w 4) := by ac_rfl
        _ ≤ ((w 2 ⇨ w 3) ⊓ w 2) ⊓ (w 3 ⇨ w 4) :=
          inf_le_inf_right _ (inf_le_inf himp_inf_le himp_inf_le)
        _ ≤ w 3 ⊓ (w 3 ⇨ w 4) := inf_le_inf_right _ himp_inf_le
        _ ≤ w 4 := inf_himp_le
  exact .mp (.mp (.mp ht hd) (.allVac γ)) hcdInst

/-- Soundness of the multi-component multi-conclusioned `∀`-right rule `(∀-R_mm)` whenever `Ax`
proves all depth-`0` `cdFormula` instances (Section 4, `proc.tex` line 625). -/
theorem provable_allR_mm [DecidableEq α] {Ax : Set (L.IntFormula α)}
    (hcd : ∀ (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1), Provable Ax (cdFormula φ ψ))
    (x : α) {γ δ φ η : L.IntFormula α}
    (hγ : x ∉ γ.freeVarFinset) (hδ : x ∉ δ.freeVarFinset) (hη : x ∉ η.freeVarFinset)
    (h : Provable Ax ((γ.imp (δ.or φ)).or η)) :
    Provable Ax ((γ.imp (δ.or (φ.abstractVar x).all)).or η) := by
  have hall := provable_all_or_of_cdFn hcd x hη h
  rw [abstractVar_imp, abstractVar_or, abstractVar_liftAt_one_zero x γ hγ,
    abstractVar_liftAt_one_zero x δ hδ] at hall
  exact provable_or_imp_left (provable_all_imp_or_to_imp_or_all hcd γ δ (φ.abstractVar x)) hall

/-- Soundness of the single-component multi-conclusioned `∀`-right rule `(∀-R_sm)` whenever `Ax`
proves all depth-`0` `cdFormula` instances (Section 4, `proc.tex` line 629). -/
theorem provable_allR_sm [DecidableEq α] {Ax : Set (L.IntFormula α)}
    (hcd : ∀ (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1), Provable Ax (cdFormula φ ψ))
    (x : α) {γ δ φ : L.IntFormula α}
    (hγ : x ∉ γ.freeVarFinset) (hδ : x ∉ δ.freeVarFinset)
    (h : Provable Ax (γ.imp (δ.or φ))) :
    Provable Ax (γ.imp (δ.or (φ.abstractVar x).all)) := by
  have hgen : Provable Ax ((γ.imp (δ.or φ)).abstractVar x).all := .genFree x h
  rw [abstractVar_imp, abstractVar_or, abstractVar_liftAt_one_zero x γ hγ,
    abstractVar_liftAt_one_zero x δ hδ] at hgen
  exact .mp (provable_all_imp_or_to_imp_or_all hcd γ δ (φ.abstractVar x)) hgen

/-- Soundness of the hypersequent `∀`-left rule `(∀-L)` with side context `η`. -/
theorem provable_allL_or {Ax : Set (L.IntFormula α)}
    {φ : L.IntBoundedFormula α 1} (t : L.Term (α ⊕ Fin 0)) {γ δ η : L.IntFormula α}
    (h : Provable Ax ((((φ.substLast t).and γ).imp δ).or η)) :
    Provable Ax (((φ.all.and γ).imp δ).or η) := by
  have ht := provable_heyting (Ax := Ax) ![φ.all, φ.substLast t, γ, δ, η]
    (((IntFormula.var 0).imp (IntFormula.var 1)).imp
      (((((IntFormula.var 1).and (IntFormula.var 2)).imp
            (IntFormula.var 3)).or (IntFormula.var 4)).imp
        (((((IntFormula.var 0).and (IntFormula.var 2)).imp
              (IntFormula.var 3)).or (IntFormula.var 4)))))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_or,
        IntFormula.eval_var, himp_eq_top_iff]
      rw [le_himp_iff, inf_sup_left]
      refine sup_le ?_ (le_sup_of_le_right inf_le_right)
      refine le_sup_of_le_left (le_himp_iff.mpr ?_)
      calc
        ((w 0 ⇨ w 1) ⊓ ((w 1 ⊓ w 2) ⇨ w 3)) ⊓ (w 0 ⊓ w 2)
          = (((w 0 ⇨ w 1) ⊓ w 0) ⊓ w 2) ⊓ ((w 1 ⊓ w 2) ⇨ w 3) := by ac_rfl
        _ ≤ (w 1 ⊓ w 2) ⊓ ((w 1 ⊓ w 2) ⇨ w 3) :=
          inf_le_inf_right _ (inf_le_inf_right _ himp_inf_le)
        _ ≤ w 3 := inf_himp_le
  exact Provable.mp (Provable.mp ht (.allInst φ t)) h

/-- Soundness of the hypersequent `∃`-right rule `(∃-R)` with side context `η`. -/
theorem provable_exR_or {Ax : Set (L.IntFormula α)}
    {φ : L.IntBoundedFormula α 1} (t : L.Term (α ⊕ Fin 0)) {γ δ η : L.IntFormula α}
    (h : Provable Ax ((γ.imp (δ.or (φ.substLast t))).or η)) :
    Provable Ax ((γ.imp (δ.or φ.ex)).or η) := by
  have ht := provable_heyting (Ax := Ax) ![φ.substLast t, φ.ex, γ, δ, η]
    (((IntFormula.var 0).imp (IntFormula.var 1)).imp
      ((((IntFormula.var 2).imp ((IntFormula.var 3).or
            (IntFormula.var 0))).or (IntFormula.var 4)).imp
        (((IntFormula.var 2).imp ((IntFormula.var 3).or
            (IntFormula.var 1))).or (IntFormula.var 4))))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_or, IntFormula.eval_var, himp_eq_top_iff]
      rw [le_himp_iff, inf_sup_left]
      refine sup_le ?_ (le_sup_of_le_right inf_le_right)
      refine le_sup_of_le_left (le_himp_iff.mpr ?_)
      calc
        ((w 0 ⇨ w 1) ⊓ (w 2 ⇨ (w 3 ⊔ w 0))) ⊓ w 2
          = (w 0 ⇨ w 1) ⊓ ((w 2 ⇨ (w 3 ⊔ w 0)) ⊓ w 2) := inf_assoc _ _ _
        _ ≤ (w 0 ⇨ w 1) ⊓ (w 3 ⊔ w 0) := inf_le_inf_left _ himp_inf_le
        _ ≤ w 3 ⊔ w 1 := by
          rw [inf_sup_left]
          exact sup_le (inf_le_right.trans le_sup_left) (himp_inf_le.trans le_sup_right)
  exact Provable.mp (Provable.mp ht (.exIntro φ t)) h

/-- Every depth-`0` `cdFormula` instance is provable from `cdSchemas L α ⊆ Ax`. -/
theorem provable_cdFormula_of_subset {Ax : Set (L.IntFormula α)}
    (hcd : cdSchemas L α ⊆ Ax) (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    Provable Ax (cdFormula φ ψ) :=
  .hyp (hcd (cdFormula_mem_cdSchemas φ ψ))

/-- Every depth-`0` `cdFormula` instance is classically provable from `dneSchemas L α ⊆ Ax`. -/
theorem provable_cdFormula_of_dne_subset {Ax : Set (L.IntFormula α)}
    (hdne : dneSchemas L α ⊆ Ax) (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    Provable Ax (cdFormula φ ψ) := by
  have hgd : GdFOProvable L α (cdFormula φ ψ) :=
    gdFOProvable_iff.mpr (.hyp (Or.inr (cdFormula_mem_cdSchemas φ ψ)))
  exact (clFOProvable_iff.mp hgd.clFOProvable).mono hdne

/-- Classical implication exportation `(φ → (δ ∨ ψ)) → (δ ∨ (φ → ψ))` is provable from
`dneSchemas L α ⊆ Ax`. -/
theorem provable_imp_or_export_of_dne {Ax : Set (L.IntFormula α)}
    (hdne : dneSchemas L α ⊆ Ax) (φ δ ψ : L.IntFormula α) :
    Provable Ax ((φ.imp (δ.or ψ)).imp (δ.or (φ.imp ψ))) := by
  have hem : Provable Ax (φ.or φ.neg) := (provable_em_of_dneSchemas φ).mono hdne
  have ht := provable_heyting (Ax := Ax) ![φ, δ, ψ]
    (((IntFormula.var 0).or (IntFormula.var 0).neg).imp
      (((IntFormula.var 0).imp ((IntFormula.var 1).or (IntFormula.var 2))).imp
        ((IntFormula.var 1).or ((IntFormula.var 0).imp (IntFormula.var 2)))))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_or, IntFormula.eval_neg,
        IntFormula.eval_var, himp_eq_top_iff]
      rw [le_himp_iff, inf_sup_right]
      refine sup_le ?_ ?_
      · calc
          w 0 ⊓ (w 0 ⇨ (w 1 ⊔ w 2)) ≤ w 1 ⊔ w 2 := inf_himp_le
          _ ≤ w 1 ⊔ (w 0 ⇨ w 2) := sup_le_sup_left (le_himp_iff.mpr inf_le_left) _
      · refine le_sup_of_le_right (le_himp_iff.mpr ?_)
        calc
          (w 0)ᶜ ⊓ (w 0 ⇨ (w 1 ⊔ w 2)) ⊓ w 0
            = ((w 0)ᶜ ⊓ w 0) ⊓ (w 0 ⇨ (w 1 ⊔ w 2)) := by ac_rfl
          _ = ⊥ := by rw [compl_inf_eq_bot, bot_inf_eq]
          _ ≤ w 2 := bot_le
  exact .mp ht hem

end RuleSoundnessBridges

end Papers.arxiv_2109_09591
