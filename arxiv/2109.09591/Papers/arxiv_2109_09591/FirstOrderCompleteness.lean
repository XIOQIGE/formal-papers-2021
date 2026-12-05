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
public import PaperLib.Logic.Intuitionistic.Predicate.Kripke
import Papers.arxiv_2109_09591.FirstOrderSoundness

/-!
# Explicit Rule Derivations and Completeness for First-Order Hypersequent Calculi

Explicit hypersequent proof trees for intermediate predicate axioms (`LIN`, `CD`, Frobenius, `GDM`),
completeness theorems for first-order hypersequent calculi (`∀HLJ`, `∀HLJ'`, communication,
splitting rules `rs` / `ls`, and multi-conclusion `∀`-right rules), non-derivability of
`(∀-R_ms)` in `∀HLJ` and `∀HLJ'` (Corollary 3.3), and global-vs-local variable translations from
Sections 1–4 of *Hypersequent Calculi for Intermediate Predicate Logics* (`arXiv:2109.09591v1`).

## Main declarations

- `Papers.arxiv_2109_09591.deriv_lin`,
  `Papers.arxiv_2109_09591.deriv_cd_mid_com_fresh`,
  `Papers.arxiv_2109_09591.deriv_cd_allRMs_com_fresh`,
  `Papers.arxiv_2109_09591.deriv_cd_allRMs_com_var`,
  `Papers.arxiv_2109_09591.deriv_cd_allRMs_com`,
  `Papers.arxiv_2109_09591.rem_1_7_deriv_frobenius_exLM_com_fresh`,
  `Papers.arxiv_2109_09591.rem_1_7_deriv_frobenius_exLM_com`,
  `Papers.arxiv_2109_09591.rem_1_7_frobenius_hlj`: explicit derivations of `LIN`, `CD`, and the
  Frobenius principle in communication-based calculi and `∀HLJ`.
- `Papers.arxiv_2109_09591.deriv_lin_rs`,
  `Papers.arxiv_2109_09591.thm_2_1_fo_rs_cd_fresh`,
  `Papers.arxiv_2109_09591.thm_2_1_fo_rs_cd`,
  `Papers.arxiv_2109_09591.deriv_gdm_ls`,
  `Papers.arxiv_2109_09591.deriv_lin_ls`: explicit derivations of `LIN`, `CD`, and `GDM` using
  the right and left splitting rules `(rs)` and `(ls)`.
- `Papers.arxiv_2109_09591.deriv_cd_allRSm_fresh`,
  `Papers.arxiv_2109_09591.deriv_cd_allRSm`,
  `Papers.arxiv_2109_09591.deriv_cd_allRMm_fresh`,
  `Papers.arxiv_2109_09591.deriv_cd_allRMm`,
  `Papers.arxiv_2109_09591.sec4_allRMm_exLM_cd_deriv`: explicit derivations of `CD` via
  `(∀-R_sm)` and `(∀-R_mm)`.
- `Papers.arxiv_2109_09591.provable_to_foHyperProves`,
  `Papers.arxiv_2109_09591.fact_1_4_complete`,
  `Papers.arxiv_2109_09591.sec1_allRMs_exLM_complete`,
  `Papers.arxiv_2109_09591.fact_1_5_complete`,
  `Papers.arxiv_2109_09591.cor_2_2_fo_rs_complete`,
  `Papers.arxiv_2109_09591.cor_2_5_fo_ls_complete`,
  `Papers.arxiv_2109_09591.thm_3_1_com_complete`,
  `Papers.arxiv_2109_09591.sec4_allRSm_complete`,
  `Papers.arxiv_2109_09591.sec4_allRMm_exLM_complete`,
  `Papers.arxiv_2109_09591.sec4_allRMm_exLM_com_complete`: Hilbert-to-hypersequent completeness
  for `∀INT`, `∀INT + LIN`, `∀INT + CD`, and `∀GD`.
- `Papers.arxiv_2109_09591.cor_3_3_allRMs_not_derivable_instance`,
  `Papers.arxiv_2109_09591.cor_3_3_allRMs_not_derivable`,
  `Papers.arxiv_2109_09591.cor_3_3_allRMs_not_admissible_with_com`: non-derivability of the
  `(∀-R_ms)` rule in `∀HLJ` and `∀HLJ'` (Corollary 3.3).
- `Papers.arxiv_2109_09591.FOHypersequent.toGlobalFormula`,
  `Papers.arxiv_2109_09591.FOHypersequent.toLocalFormula`,
  `Papers.arxiv_2109_09591.sec4_global_to_local_iff_cd`: global-variable vs. local-variable
  hypersequent translations and correspondence with `CD` in Section 4.

## Source correspondence

- `proc.tex` (`arXiv:2109.09591v1`):
  - Section 1 (``): `` (`deriv_lin`),
    `` (`fact_1_4_complete`), Section 1.2 summary (`proc.tex` lines
    384–386, `sec1_allRMs_exLM_complete`), ``
    (`deriv_cd_mid_com_fresh`, `deriv_cd_allRMs_com_fresh`, `deriv_cd_allRMs_com`,
    `fact_1_5_complete`), Remark 1.7 (`rem_1_7_deriv_frobenius_exLM_com_fresh`,
    `rem_1_7_deriv_frobenius_exLM_com`, `rem_1_7_frobenius_hlj`).
  - Section 2 (``): Theorem 2.1(1)–(2) (`deriv_lin_rs`,
    `thm_2_1_fo_rs_cd_fresh`, `thm_2_1_fo_rs_cd`), Corollary 2.2(2) (`cor_2_2_fo_rs_complete`),
    Theorem 2.4 (`deriv_gdm_ls`, `deriv_lin_ls`), Corollary 2.5(2) (`cor_2_5_fo_ls_complete`).
  - Section 3 (``): Theorem 3.1 (`thm_3_1_com_complete`) and
    Corollary 3.3 (`cor_3_3_allRMs_not_derivable_instance`, `cor_3_3_allRMs_not_derivable`,
    `cor_3_3_allRMs_not_admissible_with_com`).
  - Section 4 (``): `(∀-R_sm)` and `(∀-R_mm)` derivations and
    completeness (`deriv_cd_allRSm`, `deriv_cd_allRMm`, `sec4_allRMm_exLM_cd_deriv`,
    `sec4_allRSm_complete`, `sec4_allRMm_exLM_complete`, `sec4_allRMm_exLM_com_complete`), and
    global-vs-local variable translation (`FOHypersequent.toGlobalFormula`,
    `FOHypersequent.toLocalFormula`, `sec4_global_to_local_iff_cd`).

## Formalization Notes

None.
-/

public section

universe u u' v

namespace Papers.arxiv_2109_09591

open FirstOrder FirstOrder.Language
open IntBoundedFormula

/-! ### 1. Explicit Hypersequent Derivations (`LIN`, `CD`, Frobenius, `GDM`) -/

section ExplicitDerivations

variable {L : Language.{u, v}} {α : Type u'}

private def finishDummett {r : FOHyperRules} {φ ψ : L.IntFormula α}
    (d : FOHyperDeriv r [([ψ], [φ]), ([φ], [ψ])]) :
    FOHyperDeriv r [([], [dummettFormula φ ψ])] :=
  dummettFormula_def φ ψ ▸
    .ec (.orR₂ (φ.imp ψ) (ψ.imp φ) (fun _ ↦ rfl) (.ee [] _ _ []
      (.orR₁ (φ.imp ψ) (ψ.imp φ) (fun _ ↦ rfl)
        (.impR φ ψ (fun _ ↦ rfl) (.ee [] _ _ [] (.impR ψ φ (fun _ ↦ rfl) d))))))

private def finishCD {r : FOHyperRules} {φ : L.IntFormula α} {ψ : L.IntBoundedFormula α 1}
    (d : FOHyperDeriv r [([((φ.liftAt 1 0).or ψ).all], [ψ.all]),
      ([((φ.liftAt 1 0).or ψ).all], [φ])]) :
    FOHyperDeriv r [([], [cdFormula φ ψ])] :=
  cdFormula_def φ ψ ▸
    .impR ((φ.liftAt 1 0).or ψ).all (φ.or ψ.all) (fun _ ↦ rfl)
      (.ec (.orR₁ φ ψ.all (fun _ ↦ rfl) (.ee [] _ _ []
        (.orR₂ φ ψ.all (fun _ ↦ rfl) d))))

private def allRMmOpenVar [DecidableEq α] {r : FOHyperRules} (x : α)
    (φ : L.IntBoundedFormula α 1) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α}
    (hr : r.allowAllRMm = true) (hsc : r.singleConclusion = false)
    (hφ : x ∉ φ.freeVarFinset) (hΓ : ∀ γ ∈ Γ, x ∉ γ.freeVarFinset)
    (hΔ : ∀ δ ∈ Δ, x ∉ δ.freeVarFinset)
    (hG : ∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset))
    (d : FOHyperDeriv r ((Γ, Δ ++ [φ.openVar x]) :: G)) :
    FOHyperDeriv r ((Γ, Δ ++ [φ.all]) :: G) :=
  IntBoundedFormula.abstractVar_openVar x φ hφ ▸
    .allRMm x (φ.openVar x) hr hsc hΓ hΔ hG d

private def allRSmOpenVar [DecidableEq α] {r : FOHyperRules} (x : α)
    (φ : L.IntBoundedFormula α 1) {Γ Δ : List (L.IntFormula α)}
    (hr : r.allowAllRSm = true) (hsc : r.singleConclusion = false)
    (hφ : x ∉ φ.freeVarFinset) (hΓ : ∀ γ ∈ Γ, x ∉ γ.freeVarFinset)
    (hΔ : ∀ δ ∈ Δ, x ∉ δ.freeVarFinset)
    (d : FOHyperDeriv r [(Γ, Δ ++ [φ.openVar x])]) :
    FOHyperDeriv r [(Γ, Δ ++ [φ.all])] :=
  IntBoundedFormula.abstractVar_openVar x φ hφ ▸
    .allRSm x (φ.openVar x) hr hsc hΓ hΔ d

private lemma openVar_lift_or (x : α) (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    ((φ.liftAt 1 0).or ψ).substLast (Term.var (.inl x)) = φ.or (ψ.openVar x) := by
  rw [← openVar_def, openVar_or, openVar_liftAt_one_zero]

private lemma openVar_lift_and (x : α) (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    ((φ.liftAt 1 0).and ψ).substLast (Term.var (.inl x)) = φ.and (ψ.openVar x) := by
  rw [← openVar_def, openVar_and, openVar_liftAt_one_zero]

private lemma fresh_of_mem_singleton_freeVar [DecidableEq α] {x : α} {θ : L.IntFormula α}
    (hx : x ∉ θ.freeVarFinset) : ∀ γ ∈ [θ], x ∉ γ.freeVarFinset := by
  intro γ hγ
  rw [List.mem_singleton] at hγ
  rwa [hγ]

private def cd_mid_pair {r : FOHyperRules} (hsc : r.singleConclusion = false)
    (x : α) (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    FOHyperDeriv r [([((φ.liftAt 1 0).or ψ).all], [φ, ψ.openVar x])] := by
  have h1 : FOHyperDeriv r [([φ], [φ, ψ.openVar x])] :=
    .iwR (ψ.openVar x) (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true) (.id φ)
  have h2 : FOHyperDeriv r [([ψ.openVar x], [φ, ψ.openVar x])] :=
    .ieR [] [] (ψ.openVar x) φ hsc
      (.iwR φ (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true) (.id (ψ.openVar x)))
  have h3 : FOHyperDeriv r [([φ.or (ψ.openVar x)], [φ, ψ.openVar x])] := .orL φ (ψ.openVar x) h1 h2
  rw [← openVar_lift_or x φ ψ] at h3
  exact .allL ((φ.liftAt 1 0).or ψ) (Term.var (.inl x)) h3

/-- Explicit hypersequent derivation of Dummett's prelinearity schema `(φ → ψ) ∨ (ψ → φ)` using
the communication rule `(com)`. -/
def deriv_lin {r : FOHyperRules} (hr : r.allowCom = true) (φ ψ : L.IntFormula α) :
    FOHyperDeriv r [([], [dummettFormula φ ψ])] :=
  finishDummett (.com [] [φ] [] [ψ] [φ] [ψ] hr (.id φ) (.id ψ))

/-- Intermediate communication-only derivation before applying `(∀-R_ms)` in the proof of
`cdFormula φ ψ` (`Fact 1.5`). -/
def deriv_cd_mid_com_fresh {r : FOHyperRules} (hr : r.allowCom = true) (x : α)
    (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    FOHyperDeriv r [([((φ.liftAt 1 0).or ψ).all], [ψ.openVar x]),
      ([((φ.liftAt 1 0).or ψ).all], [φ])] := by
  let A : L.IntBoundedFormula α 1 := (φ.liftAt 1 0).or ψ
  let ψx : L.IntFormula α := ψ.openVar x
  have d1 : FOHyperDeriv r [([φ], [φ]), ([φ], [ψx])] :=
    .ee [] _ _ [] (.ew ([φ], [ψx]) (fun _ ↦ by simp) (.id φ))
  have d2 : FOHyperDeriv r [([ψx], [φ]), ([φ], [ψx])] :=
    .com [] [φ] [] [ψx] [φ] [ψx] hr (.id φ) (.id ψx)
  have d3 : FOHyperDeriv r [([φ.or ψx], [φ]), ([φ], [ψx])] := .orL φ ψx d1 d2
  have d4 : FOHyperDeriv r [([φ], [ψx]), ([φ.or ψx], [φ])] := .ee [] _ _ [] d3
  have d5 : FOHyperDeriv r [([ψx], [ψx]), ([φ.or ψx], [φ])] :=
    .ee [] _ _ [] (.ew ([φ.or ψx], [φ]) (fun _ ↦ by simp) (.id ψx))
  have d6 : FOHyperDeriv r [([φ.or ψx], [ψx]), ([φ.or ψx], [φ])] := .orL φ ψx d4 d5
  have d7 : FOHyperDeriv r [([A.all], [ψx]), ([φ.or ψx], [φ])] :=
    .allL A (Term.var (.inl x))
      (FOHyperDeriv.castHeadL (congrArg List.singleton (openVar_lift_or x φ ψ).symm) d6)
  have d8 : FOHyperDeriv r [([A.all], [φ]), ([A.all], [ψx])] :=
    .allL A (Term.var (.inl x))
      (FOHyperDeriv.castHeadL (congrArg List.singleton (openVar_lift_or x φ ψ).symm)
        (.ee [] _ _ [] d7))
  exact .ee [] _ _ [] d8

/-- Explicit hypersequent derivation of the constant-domain schema `cdFormula φ ψ` in any calculus
with `(com)` and `(∀-R_ms)`, given a fresh eigenvariable `x`. -/
def deriv_cd_allRMs_com_fresh [DecidableEq α] {r : FOHyperRules} (hr : r.allowCom = true)
    (hall : r.allowAllRMs = true) (x : α) (φ : L.IntFormula α)
    (ψ : L.IntBoundedFormula α 1) (hφ : x ∉ φ.freeVarFinset)
    (hψ : x ∉ ψ.freeVarFinset) :
    FOHyperDeriv r [([], [cdFormula φ ψ])] := by
  let A : L.IntBoundedFormula α 1 := (φ.liftAt 1 0).or ψ
  have hA : x ∉ A.all.freeVarFinset := by
    simp only [A, freeVarFinset_all, freeVarFinset_or, freeVarFinset_liftAt, Finset.mem_union,
      not_or]
    exact ⟨hφ, hψ⟩
  have d9 : FOHyperDeriv r [([A.all], [ψ.all]), ([A.all], [φ])] := by
    refine .allRMsOpenVar x ψ hall hψ (fresh_of_mem_singleton_freeVar hA) ?_
      (deriv_cd_mid_com_fresh hr x φ ψ)
    intro S hS
    rw [List.mem_singleton] at hS
    subst hS
    exact ⟨fresh_of_mem_singleton_freeVar hA, fresh_of_mem_singleton_freeVar hφ⟩
  exact finishCD d9

/-- Variable-abstracted derivation of `cdFormulaVar x φ ψ` using `(com)` and `(∀-R_ms)` whenever
`x ∉ φ.freeVarFinset`. -/
def deriv_cd_allRMs_com_var [DecidableEq α] {r : FOHyperRules} (hr : r.allowCom = true)
    (hall : r.allowAllRMs = true) {x : α} {φ ψ : L.IntFormula α}
    (hx : x ∉ φ.freeVarFinset) :
    FOHyperDeriv r [([], [cdFormulaVar x φ ψ])] := by
  rw [cdFormulaVar_eq_cdFormula hx]
  exact deriv_cd_allRMs_com_fresh hr hall x φ (ψ.abstractVar x) hx
    (notMem_freeVarFinset_abstractVar x ψ)

/-- Provability of the constant-domain schema `cdFormula φ ψ` in any calculus with `(com)` and
`(∀-R_ms)` over an infinite free-variable carrier. -/
theorem deriv_cd_allRMs_com [Infinite α] {r : FOHyperRules} (hr : r.allowCom = true)
    (hall : r.allowAllRMs = true) (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    FOHyperProves r [([], [cdFormula φ ψ])] := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (φ.freeVarFinset ∪ ψ.freeVarFinset)
  rw [Finset.mem_union, not_or] at hx
  exact ⟨deriv_cd_allRMs_com_fresh hr hall x φ ψ hx.1 hx.2⟩

/-- Explicit dual derivation of the Frobenius schema `(φ ∧ ∃ x, ψ(x)) → ∃ x, (φ ∧ ψ(x))` using
`(com)` and `(∃-L_m)` with an explicit fresh eigenvariable `x`. -/
def rem_1_7_deriv_frobenius_exLM_com_fresh [DecidableEq α] {r : FOHyperRules}
    (hr : r.allowCom = true) (hex : r.allowExLM = true) (x : α) (φ : L.IntFormula α)
    (ψ : L.IntBoundedFormula α 1) (hφ : x ∉ φ.freeVarFinset)
    (hψ : x ∉ ψ.freeVarFinset) :
    FOHyperDeriv r [([], [frobeniusFormula φ ψ])] := by
  let B : L.IntBoundedFormula α 1 := (φ.liftAt 1 0).and ψ
  let ψx : L.IntFormula α := ψ.openVar x
  have hB : x ∉ B.ex.freeVarFinset := by
    simp only [B, freeVarFinset_ex, freeVarFinset_and, freeVarFinset_liftAt, Finset.mem_union,
      not_or]
    exact ⟨hφ, hψ⟩
  have d1 : FOHyperDeriv r [([φ], [φ]), ([ψx], [φ])] :=
    .ee [] _ _ [] (.ew ([ψx], [φ]) (fun _ ↦ by simp) (.id φ))
  have d2 : FOHyperDeriv r [([φ], [ψx]), ([ψx], [φ])] :=
    .com [] [ψx] [] [φ] [ψx] [φ] hr (.id ψx) (.id φ)
  have d3 : FOHyperDeriv r [([φ], [φ.and ψx]), ([ψx], [φ])] := .andR φ ψx (fun _ ↦ rfl) d1 d2
  have d4 : FOHyperDeriv r [([ψx], [ψx]), ([φ], [φ.and ψx])] :=
    .ee [] _ _ [] (.ew ([φ], [φ.and ψx]) (fun _ ↦ by simp) (.id ψx))
  have d5 : FOHyperDeriv r [([ψx], [φ.and ψx]), ([φ], [φ.and ψx])] :=
    .andR φ ψx (fun _ ↦ rfl) (.ee [] _ _ [] d3) d4
  have d6 : FOHyperDeriv r [([ψx], [B.ex]), ([φ], [φ.and ψx])] :=
    .exR B (Term.var (.inl x)) (fun _ ↦ rfl)
      (FOHyperDeriv.castHeadR (congrArg List.singleton (openVar_lift_and x φ ψ).symm) d5)
  have d7 : FOHyperDeriv r [([φ], [B.ex]), ([ψx], [B.ex])] :=
    .exR B (Term.var (.inl x)) (fun _ ↦ rfl)
      (FOHyperDeriv.castHeadR (congrArg List.singleton (openVar_lift_and x φ ψ).symm)
        (.ee [] _ _ [] d6))
  have d8 : FOHyperDeriv r [([ψ.ex], [B.ex]), ([φ], [B.ex])] := by
    refine .exLMOpenVar x ψ hex hψ (fun _ h ↦ nomatch h) (fresh_of_mem_singleton_freeVar hB) ?_
      (.ee [] _ _ [] d7)
    intro S hS
    rw [List.mem_singleton] at hS
    subst hS
    exact ⟨fresh_of_mem_singleton_freeVar hφ, fresh_of_mem_singleton_freeVar hB⟩
  have d9 : FOHyperDeriv r [([φ.and ψ.ex], [B.ex]), ([φ.and ψ.ex], [B.ex])] :=
    .andL₁ φ ψ.ex (.ee [] _ _ [] (.andL₂ φ ψ.ex d8))
  rw [frobeniusFormula_def]
  exact .impR (φ.and ψ.ex) B.ex (fun _ ↦ rfl) (.ec d9)

/-- Provability of the Frobenius schema in any calculus with `(com)` and `(∃-L_m)` over an infinite
free-variable carrier. -/
theorem rem_1_7_deriv_frobenius_exLM_com [Infinite α] {r : FOHyperRules} (hr : r.allowCom = true)
    (hex : r.allowExLM = true) (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    FOHyperProves r [([], [frobeniusFormula φ ψ])] := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (φ.freeVarFinset ∪ ψ.freeVarFinset)
  rw [Finset.mem_union, not_or] at hx
  exact ⟨rem_1_7_deriv_frobenius_exLM_com_fresh hr hex x φ ψ hx.1 hx.2⟩

/-- Explicit hypersequent derivation of Dummett's prelinearity schema `(φ → ψ) ∨ (ψ → φ)` using
the right splitting rule `(rs)`. -/
def deriv_lin_rs {r : FOHyperRules} (hsc : r.singleConclusion = false) (hrs : r.allowRs = true)
    (φ ψ : L.IntFormula α) :
    FOHyperDeriv r [([], [dummettFormula φ ψ])] := by
  have drs : FOHyperDeriv r [([φ.or ψ], [φ]), ([φ.or ψ], [ψ])] :=
    .rs [φ.or ψ] [φ] [ψ] hrs
      (.orL φ ψ (.iwR ψ (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true) (.id φ))
        (.ieR [] [] ψ φ hsc
          (.iwR φ (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true) (.id ψ))))
  have dc1 : FOHyperDeriv r [([ψ], [φ]), ([φ.or ψ], [ψ])] :=
    .castHeadL (by simp) (.cut (φ.or ψ) (Γ₀ := [ψ]) (Γ₁ := []) (Δ₀ := []) (Δ₁ := [φ])
      (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true)
      (.ee [] _ _ [] (.ew ([φ.or ψ], [ψ]) (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true)
        (.orR₂ (Δ := []) φ ψ (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true) (.id ψ))))
      drs)
  have dswap : FOHyperDeriv r [([ψ], [φ]), ([φ], [ψ])] :=
    .ee [] _ _ [] (.castHeadL (by simp) (.cut (φ.or ψ) (Γ₀ := [φ]) (Γ₁ := []) (Δ₀ := [])
      (Δ₁ := [ψ]) (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true)
      (.ee [] _ _ [] (.ew ([ψ], [φ]) (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true)
        (.orR₁ (Δ := []) φ ψ (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true) (.id φ))))
      (.ee [] _ _ [] dc1)))
  exact finishDummett dswap

/-- Explicit hypersequent derivation of the constant-domain schema `cdFormula φ ψ` using `(rs)` and
`(∀-R_ms)` with an explicit fresh eigenvariable `x`. -/
def thm_2_1_fo_rs_cd_fresh [DecidableEq α] {r : FOHyperRules} (hsc : r.singleConclusion = false)
    (hrs : r.allowRs = true) (hall : r.allowAllRMs = true) (x : α) (φ : L.IntFormula α)
    (ψ : L.IntBoundedFormula α 1) (hφ : x ∉ φ.freeVarFinset)
    (hψ : x ∉ ψ.freeVarFinset) :
    FOHyperDeriv r [([], [cdFormula φ ψ])] := by
  let A : L.IntBoundedFormula α 1 := (φ.liftAt 1 0).or ψ
  have hA : x ∉ A.all.freeVarFinset := by
    simp only [A, freeVarFinset_all, freeVarFinset_or, freeVarFinset_liftAt, Finset.mem_union,
      not_or]
    exact ⟨hφ, hψ⟩
  have drs : FOHyperDeriv r [([A.all], [ψ.openVar x]), ([A.all], [φ])] :=
    .ee [] _ _ [] (.rs [A.all] [φ] [ψ.openVar x] hrs (cd_mid_pair hsc x φ ψ))
  have d9 : FOHyperDeriv r [([A.all], [ψ.all]), ([A.all], [φ])] := by
    refine .allRMsOpenVar x ψ hall hψ (fresh_of_mem_singleton_freeVar hA) ?_ drs
    intro S hS
    rw [List.mem_singleton] at hS
    subst hS
    exact ⟨fresh_of_mem_singleton_freeVar hA, fresh_of_mem_singleton_freeVar hφ⟩
  exact finishCD d9

/-- Provability of the constant-domain schema `cdFormula φ ψ` in `∀HLJ' + (∀-R_ms) + (rs)` over an
infinite free-variable carrier. -/
theorem thm_2_1_fo_rs_cd [Infinite α] (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    FOHyperProves forallHlj'AllRMsRsRules [([], [cdFormula φ ψ])] := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (φ.freeVarFinset ∪ ψ.freeVarFinset)
  rw [Finset.mem_union, not_or] at hx
  exact ⟨thm_2_1_fo_rs_cd_fresh rfl rfl rfl x φ ψ hx.1 hx.2⟩

/-- Explicit hypersequent derivation of the generalized De Morgan schema `gdmFormula γ₁ γ₂ δ` using
the left splitting rule `(ls)`. -/
noncomputable def deriv_gdm_ls {r : FOHyperRules} (hsc : r.singleConclusion = false)
    (hls : r.allowLs = true) (γ₁ γ₂ δ : L.IntFormula α) :
    FOHyperDeriv r [([], [gdmFormula γ₁ γ₂ δ])] := by
  have dand : FOHyperDeriv r [([γ₁, γ₂], [γ₁.and γ₂])] :=
    .andR (Δ := []) γ₁ γ₂ (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true)
      (FOHyperDeriv.idMemL (by simp)) (FOHyperDeriv.idMemL (by simp))
  have dand' :
      FOHyperDeriv r [([γ₁, γ₂], (if r.singleConclusion then [] else [δ]) ++ [γ₁.and γ₂])] := by
    simp only [hsc, Bool.false_eq_true, ↓reduceIte]
    exact FOHyperDeriv.weakRList hsc [δ] dand
  have dimp := FOHyperDeriv.impL (γ₁.and γ₂) δ dand'
    (FOHyperDeriv.idMemL (Γ := [δ, γ₁, γ₂]) (by simp))
  let θ := (γ₁.and γ₂).imp δ
  have dswap : FOHyperDeriv r [([γ₁, θ, γ₂, θ], [δ])] :=
    FOHyperDeriv.permL (List.Perm.swap γ₁ θ [γ₂, θ]) (.iwL θ
      (FOHyperDeriv.permL ((List.Perm.swap γ₁ θ [γ₂]).trans
        (.cons γ₁ (List.Perm.swap γ₂ θ []))) dimp))
  have dr1 := FOHyperDeriv.impR γ₁ δ (fun _ ↦ rfl) (.ls [γ₁, θ] [γ₂, θ] [δ] hls dswap)
  have dor2 := FOHyperDeriv.orR₂ (γ₁.imp δ) (γ₂.imp δ) (fun _ ↦ rfl)
    (.impR γ₂ δ (fun _ ↦ rfl) (.ee [] _ _ [] dr1))
  rw [gdmFormula_def]
  exact .impR θ ((γ₁.imp δ).or (γ₂.imp δ)) (fun _ ↦ rfl)
    (.ec (.orR₁ (γ₁.imp δ) (γ₂.imp δ) (fun _ ↦ rfl) (.ee [] _ _ [] dor2)))

/-- Explicit hypersequent derivation of Dummett's prelinearity schema `(φ → ψ) ∨ (ψ → φ)` using
the left splitting rule `(ls)`. -/
def deriv_lin_ls {r : FOHyperRules} (hsc : r.singleConclusion = false) (hls : r.allowLs = true)
    (φ ψ : L.IntFormula α) :
    FOHyperDeriv r [([], [dummettFormula φ ψ])] := by
  have dls : FOHyperDeriv r [([φ], [φ.and ψ]), ([ψ], [φ.and ψ])] :=
    .ls [φ] [ψ] [φ.and ψ] hls (.andR (Δ := []) φ ψ
      (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true)
      (.ieL [] [] ψ φ (.iwL ψ (.id φ))) (.iwL φ (.id ψ)))
  have dc1 : FOHyperDeriv r [([φ], [ψ]), ([ψ], [φ.and ψ])] :=
    .castHeadL (by simp) (.cut (φ.and ψ) (Γ₀ := [φ]) (Γ₁ := []) (Δ₀ := []) (Δ₁ := [ψ])
      (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true) dls
      (.ee [] _ _ [] (.ew ([ψ], [φ.and ψ]) (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true)
        (.andL₂ φ ψ (.id ψ)))))
  have dswap : FOHyperDeriv r [([ψ], [φ]), ([φ], [ψ])] :=
    .castHeadL (by simp) (.cut (φ.and ψ) (Γ₀ := [ψ]) (Γ₁ := []) (Δ₀ := []) (Δ₁ := [φ])
      (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true) (.ee [] _ _ [] dc1)
      (.ee [] _ _ [] (.ew ([φ], [ψ]) (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true)
        (.andL₁ φ ψ (.id φ)))))
  exact finishDummett dswap

private def finishMultiCD {r : FOHyperRules} (hsc : r.singleConclusion = false)
    {φ : L.IntFormula α} {ψ : L.IntBoundedFormula α 1}
    (d : FOHyperDeriv r [([((φ.liftAt 1 0).or ψ).all], [φ, ψ.all])]) :
    FOHyperDeriv r [([], [cdFormula φ ψ])] := by
  have h1 : FOHyperDeriv r [([((φ.liftAt 1 0).or ψ).all], [φ, φ.or ψ.all])] :=
    .orR₂ (Δ := [φ]) φ ψ.all (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true) d
  have h2 : FOHyperDeriv r [([((φ.liftAt 1 0).or ψ).all], [φ.or ψ.all, φ])] :=
    .ieR [] [] φ (φ.or ψ.all) hsc h1
  have h3 : FOHyperDeriv r [([((φ.liftAt 1 0).or ψ).all], [φ.or ψ.all, φ.or ψ.all])] :=
    .orR₁ (Δ := [φ.or ψ.all]) φ ψ.all (fun h ↦ absurd (hsc.symm.trans h) Bool.false_ne_true) h2
  have h4 : FOHyperDeriv r [([((φ.liftAt 1 0).or ψ).all], [φ.or ψ.all])] :=
    .icR (Δ := []) (φ.or ψ.all) hsc h3
  rw [cdFormula_def]
  exact .impR ((φ.liftAt 1 0).or ψ).all (φ.or ψ.all) (fun _ ↦ rfl) h4

/-- Explicit hypersequent derivation of the constant-domain schema `cdFormula φ ψ` using `(∀-R_sm)`
with an explicit fresh eigenvariable `x`. -/
def deriv_cd_allRSm_fresh [DecidableEq α] {r : FOHyperRules} (hsc : r.singleConclusion = false)
    (hall : r.allowAllRSm = true) (x : α) (φ : L.IntFormula α)
    (ψ : L.IntBoundedFormula α 1) (hφ : x ∉ φ.freeVarFinset)
    (hψ : x ∉ ψ.freeVarFinset) :
    FOHyperDeriv r [([], [cdFormula φ ψ])] := by
  have hA : x ∉ ((φ.liftAt 1 0).or ψ).all.freeVarFinset := by
    simp only [freeVarFinset_all, freeVarFinset_or, freeVarFinset_liftAt, Finset.mem_union, not_or]
    exact ⟨hφ, hψ⟩
  exact finishMultiCD hsc
    (allRSmOpenVar x ψ hall hsc hψ (fresh_of_mem_singleton_freeVar hA)
      (fresh_of_mem_singleton_freeVar hφ) (cd_mid_pair hsc x φ ψ))

/-- Provability of the constant-domain schema `cdFormula φ ψ` in any multi-conclusion calculus with
`(∀-R_sm)` over an infinite free-variable carrier. -/
theorem deriv_cd_allRSm [Infinite α] {r : FOHyperRules} (hsc : r.singleConclusion = false)
    (hall : r.allowAllRSm = true) (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    FOHyperProves r [([], [cdFormula φ ψ])] := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (φ.freeVarFinset ∪ ψ.freeVarFinset)
  rw [Finset.mem_union, not_or] at hx
  exact ⟨deriv_cd_allRSm_fresh hsc hall x φ ψ hx.1 hx.2⟩

/-- Explicit hypersequent derivation of the constant-domain schema `cdFormula φ ψ` using `(∀-R_mm)`
with an explicit fresh eigenvariable `x`. -/
def deriv_cd_allRMm_fresh [DecidableEq α] {r : FOHyperRules} (hsc : r.singleConclusion = false)
    (hall : r.allowAllRMm = true) (x : α) (φ : L.IntFormula α)
    (ψ : L.IntBoundedFormula α 1) (hφ : x ∉ φ.freeVarFinset)
    (hψ : x ∉ ψ.freeVarFinset) :
    FOHyperDeriv r [([], [cdFormula φ ψ])] := by
  have hA : x ∉ ((φ.liftAt 1 0).or ψ).all.freeVarFinset := by
    simp only [freeVarFinset_all, freeVarFinset_or, freeVarFinset_liftAt, Finset.mem_union, not_or]
    exact ⟨hφ, hψ⟩
  exact finishMultiCD hsc
    (allRMmOpenVar x ψ hall hsc hψ (fresh_of_mem_singleton_freeVar hA)
      (fresh_of_mem_singleton_freeVar hφ) (fun _ h ↦ nomatch h) (cd_mid_pair hsc x φ ψ))

/-- Provability of the constant-domain schema `cdFormula φ ψ` in any multi-conclusion calculus with
`(∀-R_mm)` over an infinite free-variable carrier. -/
theorem deriv_cd_allRMm [Infinite α] {r : FOHyperRules} (hsc : r.singleConclusion = false)
    (hall : r.allowAllRMm = true) (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    FOHyperProves r [([], [cdFormula φ ψ])] := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (φ.freeVarFinset ∪ ψ.freeVarFinset)
  rw [Finset.mem_union, not_or] at hx
  exact ⟨deriv_cd_allRMm_fresh hsc hall x φ ψ hx.1 hx.2⟩

/-- Provability of the constant-domain schema `cdFormula φ ψ` in `∀HLJ' + (∀-R_mm) + (∃-L_m)`. -/
theorem sec4_allRMm_exLM_cd_deriv [Infinite α] (φ : L.IntFormula α)
    (ψ : L.IntBoundedFormula α 1) :
    FOHyperProves forallHlj'AllRMmExLMRules [([], [cdFormula φ ψ])] :=
  deriv_cd_allRMm rfl rfl φ ψ

end ExplicitDerivations

/-! ### 3. General Hilbert-to-Hypersequent Completeness Engine -/

section HilbertCompletenessEngine

variable {L : Language.{u, v}} {α : Type u'}

private noncomputable def foAxI2 (φ ψ χ : L.IntFormula α) :
    FOHyperDeriv forallHljRules [([], [(φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))])] := by
  refine .impR _ _ (fun _ ↦ rfl) (.impR _ _ (fun _ ↦ rfl) (.impR _ _ (fun _ ↦ rfl) ?_))
  refine FOHyperDeriv.permL ((List.Perm.swap φ (φ.imp (ψ.imp χ)) [φ.imp ψ]).trans
      (.cons φ (List.Perm.swap (φ.imp ψ) (φ.imp (ψ.imp χ)) []))) (.impL (r := forallHljRules) φ
      (ψ.imp χ) (FOHyperDeriv.idMemL (φ := φ) (Γ := [φ, φ.imp ψ]) (by simp)) ?_)
  refine FOHyperDeriv.permL ((List.Perm.swap (ψ.imp χ) (φ.imp ψ) [φ]).trans
      (.cons (ψ.imp χ) (List.Perm.swap φ (φ.imp ψ) []))) (.impL (r := forallHljRules) φ ψ
      (FOHyperDeriv.idMemL (φ := φ) (Γ := [ψ.imp χ, φ]) (by simp)) ?_)
  exact .ieL [] [φ] (ψ.imp χ) ψ (.impL (r := forallHljRules) ψ χ
    (FOHyperDeriv.idMemL (φ := ψ) (Γ := [ψ, φ]) (by simp))
    (FOHyperDeriv.idMemL (φ := χ) (Γ := [χ, ψ, φ]) (by simp)))

private noncomputable def foAxD3 (φ ψ χ : L.IntFormula α) :
    FOHyperDeriv forallHljRules [([], [(φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ))])] := by
  refine .impR _ _ (fun _ ↦ rfl) (.impR _ _ (fun _ ↦ rfl) (.impR _ _ (fun _ ↦ rfl)
    (.orL φ ψ ?_ ?_)))
  · exact FOHyperDeriv.permL ((List.Perm.swap φ (φ.imp χ) [ψ.imp χ]).trans
        (.cons φ (List.Perm.swap (ψ.imp χ) (φ.imp χ) []))) (.impL (r := forallHljRules) φ χ
      (FOHyperDeriv.idMemL (φ := φ) (Γ := [φ, ψ.imp χ]) (by simp))
      (FOHyperDeriv.idMemL (φ := χ) (Γ := [χ, φ, ψ.imp χ]) (by simp)))
  · exact .ieL [] [φ.imp χ] (ψ.imp χ) ψ (.impL (r := forallHljRules) ψ χ
      (FOHyperDeriv.idMemL (φ := ψ) (Γ := [ψ, φ.imp χ]) (by simp))
      (FOHyperDeriv.idMemL (φ := χ) (Γ := [χ, ψ, φ.imp χ]) (by simp)))

private lemma liftAt_snoc_term {γ : Type*} {k n' m : ℕ} (hmk : m ≤ k)
    (hEq : k + 1 + n' = k + n' + 1) (σ : Fin (k + n') → γ) (a : γ) :
    ((Fin.snoc σ a ∘ Fin.cast hEq) ∘
        fun i : Fin (k + 1) ↦ if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') =
      Fin.snoc (σ ∘ fun i : Fin k ↦ if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') a := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Function.comp_apply, Fin.val_last, Fin.snoc_last]
    split_ifs with hlt
    · omega
    · exact (congrArg (Fin.snoc σ a) (Fin.ext (by dsimp))).trans (Fin.snoc_last _ _)
  · simp only [Function.comp_apply, Fin.val_castSucc, Fin.snoc_castSucc]
    split_ifs <;>
    · exact (congrArg (Fin.snoc σ a) (Fin.ext (by simp))).trans (Fin.snoc_castSucc _ _ _)

private lemma substBound_castLE {m a b : ℕ} (h : a = b) (h' : a ≤ b)
    (ρ : Fin b → L.Term (α ⊕ Fin m)) (φ : L.IntBoundedFormula α a) :
    (φ.castLE h').substBound ρ = φ.substBound (ρ ∘ Fin.cast h) := by
  subst h
  simp

private lemma term_substBound_liftAt {m n n' m_idx : ℕ}
    (ρ : Fin (n + n') → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin n)) :
    (t.liftAt n' m_idx).substBound ρ =
      t.substBound (ρ ∘ fun i : Fin n ↦
        if ↑i < m_idx then Fin.castAdd n' i else Fin.addNat i n') := by
  induction t with
  | var x => cases x <;> simp [Term.liftAt]
  | func f ts ih =>
    change (Term.func f (fun i ↦ (ts i).liftAt n' m_idx)).substBound ρ =
      Term.func f (fun i ↦ (ts i).substBound _)
    simp only [Term.substBound_func]
    exact congrArg (Term.func f) (funext ih)

private lemma substBound_liftAt {m n n' m_idx : ℕ} (hmn : m_idx ≤ n)
    (ρ : Fin (n + n') → L.Term (α ⊕ Fin m)) (φ : L.IntBoundedFormula α n) :
    (φ.liftAt n' m_idx).substBound ρ =
      φ.substBound (ρ ∘ fun i : Fin n ↦
        if ↑i < m_idx then Fin.castAdd n' i else Fin.addNat i n') := by
  induction φ generalizing m with
  | falsum => simp
  | rel => simp [term_substBound_liftAt]
  | and _ _ ih₁ ih₂ => simp [ih₁ hmn, ih₂ hmn]
  | or _ _ ih₁ ih₂ => simp [ih₁ hmn, ih₂ hmn]
  | imp _ _ ih₁ ih₂ => simp [ih₁ hmn, ih₂ hmn]
  | @all k ψ ih =>
    have hEq : k + 1 + n' = k + n' + 1 := by rw [add_assoc, add_comm 1 n', ← add_assoc]
    simp only [liftAt_all, substBound_all, substBound_castLE hEq]
    rw [ih (hmn.trans k.le_succ), liftAt_snoc_term hmn hEq]
    rfl
  | @ex k ψ ih =>
    have hEq : k + 1 + n' = k + n' + 1 := by rw [add_assoc, add_comm 1 n', ← add_assoc]
    simp only [liftAt_ex, substBound_ex, substBound_castLE hEq]
    rw [ih (hmn.trans k.le_succ), liftAt_snoc_term hmn hEq]
    rfl

private lemma substBound_liftAt_one_self {m n : ℕ}
    (ρ : Fin (n + 1) → L.Term (α ⊕ Fin m)) (φ : L.IntBoundedFormula α n) :
    (φ.liftAt 1 n).substBound ρ = φ.substBound (ρ ∘ Fin.castSucc) := by
  rw [substBound_liftAt le_rfl]
  have hfn : (fun i : Fin n ↦ if ↑i < n then Fin.castAdd 1 i else Fin.addNat i 1) =
      Fin.castSucc := by
    funext i
    rw [ite_eq_left i.isLt]
    rfl
  rw [hfn]

private def substVarInl {n : ℕ} (ρ : Fin n → L.Term α) : Fin n → L.Term (α ⊕ Fin 0) :=
  fun i ↦ (ρ i).relabel Sum.inl

private def openSubst {n : ℕ} (ρ : Fin n → L.Term α) (φ : L.IntBoundedFormula α n) :
    L.IntFormula α :=
  φ.substBound (substVarInl ρ)

private def liftSnocOne {n : ℕ} (ρ : Fin n → L.Term α) : Fin (n + 1) → L.Term (α ⊕ Fin 1) :=
  Fin.snoc (fun i ↦ (ρ i).relabel Sum.inl) (Term.var (.inr 0))

private lemma openSubst_zero (ρ : Fin 0 → L.Term α) (φ : L.IntFormula α) :
    openSubst ρ φ = φ := by
  have h : substVarInl ρ = fun i : Fin 0 ↦ Term.var (.inr i) := funext fun i ↦ Fin.elim0 i
  rw [openSubst, h, substBound_id]

private lemma openSubst_and {n : ℕ} (ρ : Fin n → L.Term α) (φ ψ : L.IntBoundedFormula α n) :
    openSubst ρ (φ.and ψ) = (openSubst ρ φ).and (openSubst ρ ψ) :=
  substBound_and (substVarInl ρ) φ ψ

private lemma openSubst_or {n : ℕ} (ρ : Fin n → L.Term α) (φ ψ : L.IntBoundedFormula α n) :
    openSubst ρ (φ.or ψ) = (openSubst ρ φ).or (openSubst ρ ψ) :=
  substBound_or (substVarInl ρ) φ ψ

private lemma openSubst_imp {n : ℕ} (ρ : Fin n → L.Term α) (φ ψ : L.IntBoundedFormula α n) :
    openSubst ρ (φ.imp ψ) = (openSubst ρ φ).imp (openSubst ρ ψ) :=
  substBound_imp (substVarInl ρ) φ ψ

private lemma openSubst_falsum {n : ℕ} (ρ : Fin n → L.Term α) :
    openSubst ρ (IntBoundedFormula.falsum : L.IntBoundedFormula α n) = IntBoundedFormula.falsum :=
  rfl

private lemma openSubst_liftAt_one_self {n : ℕ} (ρ : Fin (n + 1) → L.Term α)
    (φ : L.IntBoundedFormula α n) :
    openSubst ρ (φ.liftAt 1 n) = openSubst (ρ ∘ Fin.castSucc) φ := by
  rw [openSubst, substBound_liftAt_one_self]
  rfl

private lemma openSubst_all {n : ℕ} (ρ : Fin n → L.Term α) (φ : L.IntBoundedFormula α (n + 1)) :
    openSubst ρ φ.all = (φ.substBound (liftSnocOne ρ)).all := by
  rw [openSubst, substBound_all]
  congr 2
  funext i
  refine Fin.lastCases (by simp [liftSnocOne]) (fun j ↦ ?_) i
  simp [liftSnocOne, substVarInl, Term.relabel_relabel]
  rfl

private lemma openSubst_ex {n : ℕ} (ρ : Fin n → L.Term α) (φ : L.IntBoundedFormula α (n + 1)) :
    openSubst ρ φ.ex = (φ.substBound (liftSnocOne ρ)).ex := by
  rw [openSubst, substBound_ex]
  congr 2
  funext i
  refine Fin.lastCases (by simp [liftSnocOne]) (fun j ↦ ?_) i
  simp [liftSnocOne, substVarInl, Term.relabel_relabel]
  rfl

private lemma term_relabel_inl_substBound {m k : ℕ} (τ : Fin m → L.Term (α ⊕ Fin k))
    (t : L.Term α) :
    (t.relabel Sum.inl : L.Term (α ⊕ Fin m)).substBound τ = t.relabel Sum.inl := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    change (Term.func f (fun i ↦ (ts i).relabel Sum.inl)).substBound τ =
      Term.func f (fun i ↦ (ts i).relabel Sum.inl)
    simp only [Term.substBound_func]
    exact congrArg (Term.func f) (funext ih)

private lemma substLast_substBound_liftSnocOne {n : ℕ} (ρ : Fin n → L.Term α)
    (φ : L.IntBoundedFormula α (n + 1)) (u : L.Term (α ⊕ Fin 0)) :
    (φ.substBound (liftSnocOne ρ)).substLast u =
      φ.substBound (Fin.snoc (substVarInl ρ) u) := by
  rw [substLast_eq_substBound, substBound_substBound]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    have h1 : liftSnocOne ρ (Fin.last n) = Term.var (.inr (Fin.last 0)) := by
      simp [liftSnocOne]
    rw [h1]
    rfl
  · simp [liftSnocOne, substVarInl, term_relabel_inl_substBound]

private lemma openVar_substBound_liftSnocOne {n : ℕ} (ρ : Fin n → L.Term α)
    (φ : L.IntBoundedFormula α (n + 1)) (x : α) :
    (φ.substBound (liftSnocOne ρ)).openVar x =
      openSubst (Fin.snoc ρ (Term.var x)) φ := by
  rw [openVar_def, substLast_substBound_liftSnocOne]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j ↦ by simp [substVarInl]) i
  simp only [Fin.snoc_last, substVarInl, Term.relabel]

private lemma substLast_lift_substBound_liftSnocOne {n : ℕ} (ρ : Fin n → L.Term α)
    (φ : L.IntBoundedFormula α n) (u : L.Term (α ⊕ Fin 0)) :
    ((φ.liftAt 1 n).substBound (liftSnocOne ρ)).substLast u = openSubst ρ φ := by
  rw [substLast_substBound_liftSnocOne, substBound_liftAt_one_self, Fin.snoc_comp_castSucc]
  rfl

private lemma openVar_lift_substBound_liftSnocOne {n : ℕ} (ρ : Fin n → L.Term α)
    (φ : L.IntBoundedFormula α n) (x : α) :
    ((φ.liftAt 1 n).substBound (liftSnocOne ρ)).openVar x = openSubst ρ φ := by
  rw [openVar_def, substLast_lift_substBound_liftSnocOne]

private lemma provable_to_foHyperProves_aux [Infinite α] {r : FOHyperRules}
    (hr : forallHljRules ≤ r) {Ax : Set (L.IntFormula α)}
    (hAx : ∀ θ ∈ Ax, FOHyperProves r [([], [θ])]) {n : ℕ} {φ : L.IntBoundedFormula α n}
    (h : IntBoundedFormula.Provable Ax φ) :
    ∀ ρ : Fin n → L.Term α, FOHyperProves r [([], [openSubst ρ φ])] := by
  classical
  induction h with
  | hyp hm => intro ρ; rw [openSubst_zero]; exact hAx _ hm
  | mp _ _ ih₁ ih₂ =>
    intro ρ
    rcases ih₁ ρ with ⟨d₁⟩
    rcases ih₂ ρ with ⟨d₂⟩
    rw [openSubst_imp] at d₁
    exact ⟨d₁.mp d₂⟩
  | @gen k ψ _ ih =>
    intro ρ
    let ψ' : L.IntBoundedFormula α 1 := ψ.substBound (liftSnocOne ρ)
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ψ'.freeVarFinset
    have hopen : ψ'.openVar x = openSubst (Fin.snoc ρ (Term.var x)) ψ :=
      openVar_substBound_liftSnocOne ρ ψ x
    rcases ih (Fin.snoc ρ (Term.var x)) with ⟨d⟩
    rw [← hopen] at d
    rw [openSubst_all]
    exact ⟨FOHyperDeriv.allRSsOpenVar x ψ' hx (fun _ hmem ↦ nomatch hmem) d⟩
  | @genFree inst₁ x ψ _ ih =>
    intro ρ
    rcases ih Fin.elim0 with ⟨d⟩
    rw [openSubst_zero] at d ⊢
    exact ⟨@FOHyperDeriv.allRSs L α r inst₁ x ψ [] (fun _ hmem ↦ nomatch hmem) d⟩
  | @weaken k ψ _ ih =>
    intro ρ
    rcases ih (ρ ∘ Fin.castSucc) with ⟨d⟩
    exact ⟨openSubst_liftAt_one_self ρ ψ ▸ d⟩
  | propI1 a b =>
    intro ρ
    rw [openSubst_imp, openSubst_imp]
    exact ⟨(FOHyperDeriv.impR (r := forallHljRules) (openSubst ρ a)
      ((openSubst ρ b).imp (openSubst ρ a)) (fun _ ↦ rfl)
      (.impR (openSubst ρ b) (openSubst ρ a) (fun _ ↦ rfl)
        (.iwL (openSubst ρ b) (.id (openSubst ρ a))))).mono hr⟩
  | propI2 a b c =>
    intro ρ
    rw [openSubst_imp, openSubst_imp, openSubst_imp, openSubst_imp, openSubst_imp]
    exact ⟨(foAxI2 (openSubst ρ a) (openSubst ρ b) (openSubst ρ c)).mono hr⟩
  | propC1 a b =>
    intro ρ
    rw [openSubst_imp, openSubst_and]
    exact ⟨(FOHyperDeriv.impR (r := forallHljRules) _ _ (fun _ ↦ rfl)
      (.andL₁ (openSubst ρ a) (openSubst ρ b) (.id (openSubst ρ a)))).mono hr⟩
  | propC2 a b =>
    intro ρ
    rw [openSubst_imp, openSubst_and]
    exact ⟨(FOHyperDeriv.impR (r := forallHljRules) _ _ (fun _ ↦ rfl)
      (.andL₂ (openSubst ρ a) (openSubst ρ b) (.id (openSubst ρ b)))).mono hr⟩
  | propC3 a b =>
    intro ρ
    rw [openSubst_imp, openSubst_imp, openSubst_and]
    exact ⟨(FOHyperDeriv.impR (r := forallHljRules) (openSubst ρ a)
      ((openSubst ρ b).imp ((openSubst ρ a).and (openSubst ρ b))) (fun _ ↦ rfl)
      (.impR (openSubst ρ b) ((openSubst ρ a).and (openSubst ρ b)) (fun _ ↦ rfl)
        (.andR (openSubst ρ a) (openSubst ρ b) (fun _ ↦ rfl)
          (FOHyperDeriv.idMemL (by simp)) (FOHyperDeriv.idMemL (by simp))))).mono hr⟩
  | propD1 a b =>
    intro ρ
    rw [openSubst_imp, openSubst_or]
    exact ⟨(FOHyperDeriv.impR (r := forallHljRules) _ _ (fun _ ↦ rfl)
      (.orR₁ (openSubst ρ a) (openSubst ρ b) (fun _ ↦ rfl) (.id (openSubst ρ a)))).mono hr⟩
  | propD2 a b =>
    intro ρ
    rw [openSubst_imp, openSubst_or]
    exact ⟨(FOHyperDeriv.impR (r := forallHljRules) _ _ (fun _ ↦ rfl)
      (.orR₂ (openSubst ρ a) (openSubst ρ b) (fun _ ↦ rfl) (.id (openSubst ρ b)))).mono hr⟩
  | propD3 a b c =>
    intro ρ
    simp only [openSubst_imp, openSubst_or]
    exact ⟨(foAxD3 (openSubst ρ a) (openSubst ρ b) (openSubst ρ c)).mono hr⟩
  | propEFQ a =>
    intro ρ
    rw [openSubst_imp, openSubst_falsum]
    exact ⟨(FOHyperDeriv.impR (r := forallHljRules) _ _ (fun _ ↦ rfl)
      (.bot (openSubst ρ a))).mono hr⟩
  | @allInst k ψ t =>
    intro ρ
    let ψ' : L.IntBoundedFormula α 1 := ψ.substBound (liftSnocOne ρ)
    let u : L.Term (α ⊕ Fin 0) := t.substBound (substVarInl ρ)
    have hsub : ψ'.substLast u = openSubst ρ (ψ.substLast t) := by
      rw [substLast_substBound_liftSnocOne, openSubst, substLast_eq_substBound,
        substBound_substBound]
      congr 1
      funext i
      refine Fin.lastCases (by simp [u]) (fun j ↦ by simp [substVarInl]) i
    have d : FOHyperDeriv forallHljRules [([], [ψ'.all.imp (ψ'.substLast u)])] :=
      .impR ψ'.all (ψ'.substLast u) (fun _ ↦ rfl) (.allL ψ' u (.id (ψ'.substLast u)))
    rw [openSubst_imp, openSubst_all, ← hsub]
    exact ⟨d.mono hr⟩
  | @allDist k a b =>
    intro ρ
    let a' : L.IntBoundedFormula α 1 := a.substBound (liftSnocOne ρ)
    let b' : L.IntBoundedFormula α 1 := b.substBound (liftSnocOne ρ)
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
      ((a'.imp b').all.freeVarFinset ∪ a'.all.freeVarFinset ∪ b'.freeVarFinset)
    simp only [Finset.mem_union, not_or] at hx
    rcases hx with ⟨⟨hxab, hxa⟩, hxb⟩
    have d1 : FOHyperDeriv forallHljRules [([a'.all], [a'.openVar x])] :=
      .allL a' (Term.var (.inl x)) (.id (a'.openVar x))
    have d2 : FOHyperDeriv forallHljRules [([b'.openVar x, a'.all], [b'.openVar x])] :=
      FOHyperDeriv.idMemL (by simp)
    have d3 : FOHyperDeriv forallHljRules [([(a'.imp b').openVar x, a'.all], [b'.openVar x])] :=
      by rw [openVar_imp]; exact .impL (a'.openVar x) (b'.openVar x) d1 d2
    have d4 : FOHyperDeriv forallHljRules [([a'.all, (a'.imp b').all], [b'.openVar x])] :=
      .ieL [] [] (a'.imp b').all a'.all (.allL (a'.imp b') (Term.var (.inl x)) d3)
    have d5 : FOHyperDeriv forallHljRules [([a'.all, (a'.imp b').all], [b'.all])] := by
      refine FOHyperDeriv.allRSsOpenVar x b' hxb ?_ d4
      intro γ hγ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl
      exacts [hxa, hxab]
    have d6 : FOHyperDeriv forallHljRules [([], [(a'.imp b').all.imp (a'.all.imp b'.all)])] :=
      .impR (a'.imp b').all (a'.all.imp b'.all) (fun _ ↦ rfl) (.impR a'.all b'.all (fun _ ↦ rfl) d5)
    rw [openSubst_imp, openSubst_imp, openSubst_all, openSubst_all, openSubst_all, substBound_imp]
    exact ⟨d6.mono hr⟩
  | @allVac k ψ =>
    intro ρ
    let ψ₁ : L.IntBoundedFormula α 1 := (ψ.liftAt 1 k).substBound (liftSnocOne ρ)
    let ψ₀ : L.IntFormula α := openSubst ρ ψ
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (ψ₁.freeVarFinset ∪ ψ₀.freeVarFinset)
    rw [Finset.mem_union, not_or] at hx
    have hopen : ψ₁.openVar x = ψ₀ := openVar_lift_substBound_liftSnocOne ρ ψ x
    have d : FOHyperDeriv forallHljRules [([], [ψ₀.imp ψ₁.all])] := by
      refine .impR ψ₀ ψ₁.all (fun _ ↦ rfl)
        (.allRSsOpenVar x ψ₁ hx.1 (fresh_of_mem_singleton_freeVar hx.2) ?_)
      rw [hopen]
      exact .id ψ₀
    rw [openSubst_imp, openSubst_all]
    exact ⟨d.mono hr⟩
  | @allNonempty k ψ =>
    intro ρ
    obtain ⟨x, _⟩ := Infinite.exists_notMem_finset (∅ : Finset α)
    let ψ₁ : L.IntBoundedFormula α 1 := (ψ.liftAt 1 k).substBound (liftSnocOne ρ)
    let ψ₀ : L.IntFormula α := openSubst ρ ψ
    have hsub : ψ₁.substLast (Term.var (.inl x)) = ψ₀ :=
      substLast_lift_substBound_liftSnocOne ρ ψ (Term.var (.inl x))
    have d : FOHyperDeriv forallHljRules [([], [ψ₁.all.imp ψ₀])] := by
      refine .impR ψ₁.all ψ₀ (fun _ ↦ rfl) (.allL ψ₁ (Term.var (.inl x)) ?_)
      rw [hsub]
      exact .id ψ₀
    rw [openSubst_imp, openSubst_all]
    exact ⟨d.mono hr⟩
  | @exIntro k ψ t =>
    intro ρ
    let ψ' : L.IntBoundedFormula α 1 := ψ.substBound (liftSnocOne ρ)
    let u : L.Term (α ⊕ Fin 0) := t.substBound (substVarInl ρ)
    have hsub : ψ'.substLast u = openSubst ρ (ψ.substLast t) := by
      rw [substLast_substBound_liftSnocOne, openSubst, substLast_eq_substBound,
        substBound_substBound]
      congr 1
      funext i
      refine Fin.lastCases (by simp [u]) (fun j ↦ by simp [substVarInl]) i
    have d : FOHyperDeriv forallHljRules [([], [(ψ'.substLast u).imp ψ'.ex])] :=
      .impR (ψ'.substLast u) ψ'.ex (fun _ ↦ rfl) (.exR ψ' u (fun _ ↦ rfl) (.id (ψ'.substLast u)))
    rw [openSubst_imp, openSubst_ex, ← hsub]
    exact ⟨d.mono hr⟩
  | @exElim k a b =>
    intro ρ
    let a' : L.IntBoundedFormula α 1 := a.substBound (liftSnocOne ρ)
    let b' : L.IntBoundedFormula α 1 := (b.liftAt 1 k).substBound (liftSnocOne ρ)
    let b₀ : L.IntFormula α := openSubst ρ b
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
      (a'.freeVarFinset ∪ (a'.imp b').all.freeVarFinset ∪ b₀.freeVarFinset)
    simp only [Finset.mem_union, not_or] at hx
    rcases hx with ⟨⟨hxa, hxab⟩, hxb⟩
    have hbopen : b'.openVar x = b₀ := openVar_lift_substBound_liftSnocOne ρ b x
    have d1 : FOHyperDeriv forallHljRules [([a'.openVar x], [a'.openVar x])] := .id _
    have d2 : FOHyperDeriv forallHljRules [([b₀, a'.openVar x], [b₀])] :=
      FOHyperDeriv.idMemL (by simp)
    have d3 : FOHyperDeriv forallHljRules [([(a'.imp b').openVar x, a'.openVar x], [b₀])] := by
      rw [openVar_imp, hbopen]
      exact .impL (a'.openVar x) b₀ d1 d2
    have d4 : FOHyperDeriv forallHljRules [([a'.openVar x, (a'.imp b').all], [b₀])] :=
      .ieL [] [] (a'.imp b').all (a'.openVar x) (.allL (a'.imp b') (Term.var (.inl x)) d3)
    have d5 : FOHyperDeriv forallHljRules [([a'.ex, (a'.imp b').all], [b₀])] :=
      FOHyperDeriv.exLsOpenVar x a' hxa (fresh_of_mem_singleton_freeVar hxab)
        (fresh_of_mem_singleton_freeVar hxb) d4
    have d6 : FOHyperDeriv forallHljRules [([], [(a'.imp b').all.imp (a'.ex.imp b₀)])] :=
      .impR (a'.imp b').all (a'.ex.imp b₀) (fun _ ↦ rfl) (.impR a'.ex b₀ (fun _ ↦ rfl) d5)
    rw [openSubst_imp, openSubst_imp, openSubst_all, openSubst_ex, substBound_imp]
    exact ⟨d6.mono hr⟩

/-- General Hilbert-to-hypersequent completeness theorem: over an infinite free-variable carrier,
any extension `r` of `∀HLJ` deriving every axiom in `Ax` proves every Hilbert theorem of `Ax`. -/
theorem provable_to_foHyperProves [Infinite α] {r : FOHyperRules} (hr : forallHljRules ≤ r)
    {Ax : Set (L.IntFormula α)} (hAx : ∀ θ ∈ Ax, FOHyperProves r [([], [θ])])
    {φ : L.IntFormula α} (h : IntBoundedFormula.Provable Ax φ) :
    FOHyperProves r [([], [φ])] := by
  have h0 := provable_to_foHyperProves_aux hr hAx h Fin.elim0
  rwa [openSubst_zero] at h0

end HilbertCompletenessEngine

/-! ### 4. Completeness Theorems (`∀INT`, `∀INT + LIN`, `∀INT + CD`, `∀GD`) -/

section CompletenessTheorems

variable {L : Language.{u, v}} {α : Type u'}

private def linSchemas₀ (L : Language.{u, v}) (α : Type u') : Set (L.IntFormula α) :=
  {θ | ∃ φ ψ : L.IntFormula α, θ = dummettFormula φ ψ}

private def cdSchemas₀ (L : Language.{u, v}) (α : Type u') : Set (L.IntFormula α) :=
  {θ | ∃ (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1), θ = cdFormula φ ψ}

private lemma provable_linSchemas_to_depthZero [Infinite α] {φ : L.IntFormula α}
    (h : Provable (linSchemas L α) φ) : Provable (linSchemas₀ L α) φ :=
  h.of_forall_provable (provable_linSchemas_of_depthZero fun a b ↦ .hyp ⟨a, b, rfl⟩)

private lemma provable_cdSchemas_to_depthZero [Infinite α] {φ : L.IntFormula α}
    (h : Provable (cdSchemas L α) φ) : Provable (cdSchemas₀ L α) φ :=
  h.of_forall_provable (provable_cdSchemas_of_depthZero fun a b ↦ .hyp ⟨a, b, rfl⟩)

private lemma provable_gdSchemas_to_depthZero [Infinite α] {φ : L.IntFormula α}
    (h : Provable (linSchemas L α ∪ cdSchemas L α) φ) :
    Provable (linSchemas₀ L α ∪ cdSchemas₀ L α) φ := by
  refine h.of_forall_provable ?_
  rintro θ (hlin | hcd)
  · exact provable_linSchemas_of_depthZero (fun a b ↦ .hyp (Or.inl ⟨a, b, rfl⟩)) θ hlin
  · exact provable_cdSchemas_of_depthZero (fun a b ↦ .hyp (Or.inr ⟨a, b, rfl⟩)) θ hcd

/-- Completeness of `∀HLJ` and `∀HLJ'` with respect to intuitionistic first-order logic `∀INT`. -/
theorem fact_1_4_complete [Infinite α] (φ : L.IntFormula α) (h : IntFOProvable L α φ) :
    FOHyperProves forallHljRules [([], [φ])] ∧ FOHyperProves forallHlj'Rules [([], [φ])] := by
  rw [intFOProvable_iff] at h
  have h1 : FOHyperProves forallHljRules [([], [φ])] :=
    provable_to_foHyperProves le_rfl (fun _ hm ↦ False.elim hm) h
  exact ⟨h1, h1.mono forallHljRules_le_forallHlj'Rules⟩

/-- Provability of the Frobenius principle in `∀HLJ` over an infinite free-variable carrier. -/
theorem rem_1_7_frobenius_hlj [Infinite α] (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    FOHyperProves forallHljRules [([], [frobeniusFormula φ ψ])] :=
  (fact_1_4_complete (frobeniusFormula φ ψ)
    (intFOProvable_iff.mpr (provable_frobenius φ ψ))).1

/-- Completeness of `∀HLJ + (∀-R_ms) + (∃-L_m)` and `∀HLJ' + (∀-R_ms) + (∃-L_m)` with respect to
intuitionistic first-order logic `∀INT` (`proc.tex` Section 1.2, lines 384–386). -/
theorem sec1_allRMs_exLM_complete [Infinite α] (φ : L.IntFormula α)
    (h : IntFOProvable L α φ) :
    FOHyperProves forallHljAllRMsExLMRules [([], [φ])] ∧
      FOHyperProves forallHlj'AllRMsExLMRules [([], [φ])] :=
  let h14 := fact_1_4_complete φ h
  ⟨h14.1.mono forallHljRules_le_forallHljAllRMsExLMRules,
   h14.2.mono forallHlj'Rules_le_forallHlj'AllRMsExLMRules⟩

/-- Completeness of `∀HLJ + (∀-R_ms) + (com)` and `∀HLJ' + (∀-R_ms) + (com)` with respect to
Gödel–Dummett predicate logic `∀GD`. -/
theorem fact_1_5_complete [Infinite α] (φ : L.IntFormula α) (h : GdFOProvable L α φ) :
    FOHyperProves forallHljAllRMsComRules [([], [φ])] ∧
      FOHyperProves forallHlj'AllRMsComRules [([], [φ])] := by
  rw [gdFOProvable_iff] at h
  have h1 : FOHyperProves forallHljAllRMsComRules [([], [φ])] := by
    refine provable_to_foHyperProves
      (forallHljRules_le_forallHljComRules.trans forallHljComRules_le_forallHljAllRMsComRules)
      ?_ (provable_gdSchemas_to_depthZero h)
    rintro θ (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩)
    · exact ⟨deriv_lin rfl a b⟩
    · exact deriv_cd_allRMs_com rfl rfl a b
  exact ⟨h1, h1.mono forallHljAllRMsComRules_le_forallHlj'AllRMsComRules⟩

/-- Completeness of `∀HLJ' + (∀-R_ms) + (rs)` with respect to Gödel–Dummett predicate logic
`∀GD`. -/
theorem cor_2_2_fo_rs_complete [Infinite α] (φ : L.IntFormula α) (h : GdFOProvable L α φ) :
    FOHyperProves forallHlj'AllRMsRsRules [([], [φ])] := by
  rw [gdFOProvable_iff] at h
  refine provable_to_foHyperProves
    (forallHljRules_le_forallHlj'Rules.trans forallHlj'Rules_le_forallHlj'AllRMsRsRules) ?_
    (provable_gdSchemas_to_depthZero h)
  rintro θ (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩)
  · exact ⟨deriv_lin_rs rfl rfl a b⟩
  · exact thm_2_1_fo_rs_cd a b

/-- Completeness of `∀HLJ' + (∀-R_ms) + (ls)` with respect to `∀INT + LIN`. -/
theorem cor_2_5_fo_ls_complete [Infinite α] (φ : L.IntFormula α) (h : LinFOProvable L α φ) :
    FOHyperProves forallHlj'AllRMsLsRules [([], [φ])] := by
  rw [linFOProvable_iff] at h
  refine provable_to_foHyperProves
    (forallHljRules_le_forallHlj'Rules.trans forallHlj'Rules_le_forallHlj'AllRMsLsRules) ?_
    (provable_linSchemas_to_depthZero h)
  rintro θ ⟨a, b, rfl⟩
  exact ⟨deriv_lin_ls rfl rfl a b⟩

/-- Completeness of `∀HLJ + (com)` and `∀HLJ' + (com)` with respect to `∀INT + LIN`. -/
theorem thm_3_1_com_complete [Infinite α] (φ : L.IntFormula α) (h : LinFOProvable L α φ) :
    FOHyperProves forallHljComRules [([], [φ])] ∧
      FOHyperProves forallHlj'ComRules [([], [φ])] := by
  rw [linFOProvable_iff] at h
  have h1 : FOHyperProves forallHljComRules [([], [φ])] := by
    refine provable_to_foHyperProves forallHljRules_le_forallHljComRules ?_
      (provable_linSchemas_to_depthZero h)
    rintro θ ⟨a, b, rfl⟩
    exact ⟨deriv_lin rfl a b⟩
  exact ⟨h1, h1.mono forallHljComRules_le_forallHlj'ComRules⟩

/-- Completeness of `∀HLJ' + (∀-R_sm)` with respect to `∀INT + CD`. -/
theorem sec4_allRSm_complete [Infinite α] (φ : L.IntFormula α)
    (h : IntBoundedFormula.Provable (cdSchemas L α) φ) :
    FOHyperProves forallHlj'AllRSmRules [([], [φ])] := by
  refine provable_to_foHyperProves forallHljRules_le_forallHlj'AllRSmRules ?_
    (provable_cdSchemas_to_depthZero h)
  rintro θ ⟨a, b, rfl⟩
  exact deriv_cd_allRSm rfl rfl a b

/-- Completeness of `∀HLJ' + (∀-R_mm) + (∃-L_m)` with respect to `∀INT + CD`. -/
theorem sec4_allRMm_exLM_complete [Infinite α] (φ : L.IntFormula α)
    (h : IntBoundedFormula.Provable (cdSchemas L α) φ) :
    FOHyperProves forallHlj'AllRMmExLMRules [([], [φ])] := by
  refine provable_to_foHyperProves forallHljRules_le_forallHlj'AllRMmExLMRules ?_
    (provable_cdSchemas_to_depthZero h)
  rintro θ ⟨a, b, rfl⟩
  exact sec4_allRMm_exLM_cd_deriv a b

/-- Completeness of `∀HLJ' + (∀-R_mm) + (∃-L_m) + (com)` with respect to `∀GD`. -/
theorem sec4_allRMm_exLM_com_complete [Infinite α] (φ : L.IntFormula α)
    (h : GdFOProvable L α φ) :
    FOHyperProves forallHlj'AllRMmExLMComRules [([], [φ])] := by
  rw [gdFOProvable_iff] at h
  refine provable_to_foHyperProves forallHljRules_le_forallHlj'AllRMmExLMComRules ?_
    (provable_gdSchemas_to_depthZero h)
  rintro θ (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩)
  · exact ⟨deriv_lin rfl a b⟩
  · exact (sec4_allRMm_exLM_cd_deriv a b).mono
      forallHlj'AllRMmExLMRules_le_forallHlj'AllRMmExLMComRules

end CompletenessTheorems

/-! ### 5. Corollary 3.3: Non-Derivability of `(∀-R_ms)` in `∀HLJ` and `∀HLJ'` -/

section Corollary33

private noncomputable def cdCounterLangULift : Language.{u, v} :=
  ⟨fun _ ↦ PEmpty.{u + 1}, fun n ↦ ULift.{v} (CdCounterRel n)⟩

private noncomputable def cdCounterP : cdCounterLangULift.{u, v}.Relations 0 :=
  ULift.up CdCounterRel.p

private noncomputable def cdCounterQ : cdCounterLangULift.{u, v}.Relations 1 :=
  ULift.up CdCounterRel.q

@[instance_reducible]
private noncomputable def cdCounterStructULift :
    ∀ w : Bool, cdCounterLangULift.{u, v}.Structure (cdCounterDomain w)
  | false =>
    { funMap := fun {_} f ↦ PEmpty.elim f
      RelMap := fun {n} R _ ↦ match n, R.down with
        | 0, .p => False
        | 1, .q => True }
  | true =>
    { funMap := fun {_} f ↦ PEmpty.elim f
      RelMap := fun {n} R xs ↦ match n, R.down with
        | 0, .p => True
        | 1, .q => xs 0 = false }

private noncomputable def cdCounterCarrierULift :
    IntKripkeCarrier cdCounterLangULift.{u, v} Bool where
  domain := cdCounterDomain
  struct := cdCounterStructULift.{u, v}
  trans := cdCounterTrans

private lemma isIntKripke_cdCounterCarrierULift :
    IsIntKripke cdCounterCarrierULift.{u, v} where
  nonempty_domain w := by cases w <;> exact ⟨by first | exact (0 : Fin 1) | exact false⟩
  trans_refl {w} a := by cases w <;> rfl
  trans_comp {w₁ w₂ w₃} hwu huv a := by
    cases w₁ <;> cases w₂ <;> cases w₃ <;>
      first | rfl | exact absurd hwu (by decide) | exact absurd huv (by decide)
  trans_funMap {w₁ w₂} _ {_} f := PEmpty.elim f
  trans_relMap {w₁ w₂} hwu {l} R xs hrel := by
    cases w₁ <;> cases w₂
    · exact hrel
    · rcases R with ⟨R⟩
      cases R with
      | p => exact hrel.elim
      | q => rfl
    · exact absurd hwu (by decide)
    · exact hrel

private lemma not_forces_cdCounterULift_cdFormula (α : Type u') :
    ¬ cdCounterCarrierULift.{u, v}.ValidInKripke
      (cdFormula (rel cdCounterP.{u, v} Fin.elim0)
        (rel cdCounterQ.{u, v} ![Term.var (Sum.inr 0)]) :
          cdCounterLangULift.{u, v}.IntFormula α) := by
  let := isIntKripke_cdCounterCarrierULift.{u, v}
  intro hvalid
  let v₀ : α → cdCounterCarrierULift.{u, v}.domain false := fun _ ↦ (0 : Fin 1)
  let σ₀ : Fin 0 → cdCounterCarrierULift.{u, v}.domain false := Fin.elim0
  have hfalse := hvalid false v₀ σ₀
  rw [cdFormula_def, IntKripkeCarrier.forces_imp] at hfalse
  have hant : cdCounterCarrierULift.{u, v}.Forces false
      (cdCounterCarrierULift.{u, v}.trans le_rfl ∘ v₀)
      (cdCounterCarrierULift.{u, v}.trans le_rfl ∘ σ₀)
      (((rel cdCounterP.{u, v} Fin.elim0).liftAt 1 0).or
        (rel cdCounterQ.{u, v} ![Term.var (Sum.inr 0)])).all := by
    rw [IntKripkeCarrier.forces_all]
    intro w hwu a
    rw [IntKripkeCarrier.forces_or, IntKripkeCarrier.forces_liftAt_one_self]
    cases w
    · right; trivial
    · left; trivial
  have hconc := hfalse le_rfl hant
  rw [IntKripkeCarrier.forces_or] at hconc
  rcases hconc with hp | hq
  · exact hp
  · rw [IntKripkeCarrier.forces_all] at hq
    have htrue := hq (Bool.false_le true) true
    change (true : Bool) = false at htrue
    exact Bool.false_ne_true htrue.symm

private lemma not_linFOProvable_cdFormula_ulift (α : Type u') :
    ¬ LinFOProvable cdCounterLangULift.{u, v} α
      (cdFormula (rel cdCounterP.{u, v} Fin.elim0)
        (rel cdCounterQ.{u, v} ![Term.var (Sum.inr 0)])) := by
  let := isIntKripke_cdCounterCarrierULift.{u, v}
  exact fun h ↦ not_forces_cdCounterULift_cdFormula α
    (h.validInKripke_of_isUpwardLinear isUpwardLinear_bool)

private lemma linFOProvable_cd_of_com {L : Language.{u, v}} {α : Type u'}
    {φ : L.IntFormula α} {ψ : L.IntBoundedFormula α 1}
    (h : FOHyperProves forallHlj'ComRules [([], [cdFormula φ ψ])]) :
    LinFOProvable L α (cdFormula φ ψ) := by
  have h1 : Provable (linSchemas L α) (IntBoundedFormula.top.imp (cdFormula φ ψ)) := by
    simpa [FOHypersequent.toFormula_singleton, FOSequent.toFormula_mk] using
      (thm_3_2_com_sound.2 _ h).1
  exact .mp h1 Provable.top

private lemma cor_3_3_allRMs_not_derivable_instance_ulift {α : Type u'} [DecidableEq α] (x : α)
    {r : FOHyperRules} (hle : r ≤ forallHlj'ComRules) :
    let p0 : cdCounterLangULift.{u, v}.IntFormula α := rel cdCounterP.{u, v} Fin.elim0
    let qx : cdCounterLangULift.{u, v}.IntFormula α :=
      rel cdCounterQ.{u, v} ![Term.var (.inl x)]
    let A : cdCounterLangULift.{u, v}.IntBoundedFormula α 1 :=
      (p0.liftAt 1 0).or (qx.abstractVar x)
    IsEmpty (FOHyperDerivFrom r
      [([A.all], [qx]), ([A.all], [p0])]
      [([A.all], [(qx.abstractVar x).all]), ([A.all], [p0])]) := by
  intro p0 qx A
  refine ⟨fun d ↦ ?_⟩
  have dCom : FOHyperDerivFrom forallHlj'ComRules
      [([A.all], [qx]), ([A.all], [p0])]
      [([A.all], [(qx.abstractVar x).all]), ([A.all], [p0])] := d.mono hle
  have hmid : FOHyperDeriv forallHlj'ComRules [([A.all], [qx]), ([A.all], [p0])] := by
    have h := deriv_cd_mid_com_fresh (r := forallHlj'ComRules) rfl x p0 (qx.abstractVar x)
    rwa [openVar_abstractVar] at h
  have hlin := linFOProvable_cd_of_com ⟨finishCD (dCom.plug hmid)⟩
  have hq : qx.abstractVar x = rel cdCounterQ.{u, v} ![Term.var (.inr 0)] := by
    simp only [qx, abstractVar_def, abstractIdx]
    congr 1; funext i; fin_cases i; simp [abstractIdxVar]
  rw [hq] at hlin
  exact not_linFOProvable_cdFormula_ulift α hlin

/-- **Corollary 3.3 (Concrete Non-Derivability Witness)** (`arXiv:2109.09591v1`, Section 3):
over `cdCounterLang` with `φ = p` and `ψ = Q(x)`, the `(∀-R_ms)` rule transition
`([φ ∨ ψ], [ψ]) | ([φ ∨ ψ], [φ]) ⊢ ([φ ∨ ψ], [∀ x, ψ]) | ([φ ∨ ψ], [φ])` is not a derived
rule of any subsystem `r ≤ forallHlj'ComRules` (in particular, neither `∀HLJ` nor `∀HLJ'`). -/
theorem cor_3_3_allRMs_not_derivable_instance {α : Type u'} [DecidableEq α] (x : α)
    {r : FOHyperRules} (hle : r ≤ forallHlj'ComRules) :
    let p0 : cdCounterLang.IntFormula α := rel cdCounterLang.p Fin.elim0
    let qx : cdCounterLang.IntFormula α := rel cdCounterLang.Q ![Term.var (.inl x)]
    let A : cdCounterLang.IntBoundedFormula α 1 := (p0.liftAt 1 0).or (qx.abstractVar x)
    IsEmpty (FOHyperDerivFrom r
      [([A.all], [qx]), ([A.all], [p0])]
      [([A.all], [(qx.abstractVar x).all]), ([A.all], [p0])]) := by
  intro p0 qx A
  refine ⟨fun d ↦ ?_⟩
  have dCom : FOHyperDerivFrom forallHlj'ComRules
      [([A.all], [qx]), ([A.all], [p0])]
      [([A.all], [(qx.abstractVar x).all]), ([A.all], [p0])] := d.mono hle
  have hmid : FOHyperDeriv forallHlj'ComRules [([A.all], [qx]), ([A.all], [p0])] := by
    have h := deriv_cd_mid_com_fresh (r := forallHlj'ComRules) rfl x p0 (qx.abstractVar x)
    rwa [openVar_abstractVar] at h
  have hlin := linFOProvable_cd_of_com ⟨finishCD (dCom.plug hmid)⟩
  have hq : qx.abstractVar x = rel cdCounterLang.Q ![Term.var (.inr 0)] := by
    simp only [qx, abstractVar_def, abstractIdx]
    congr 1; funext i; fin_cases i; simp [abstractIdxVar]
  rw [hq] at hlin
  exact not_linFOProvable_cdFormula α hlin

/-- **Corollary 3.3** (`arXiv:2109.09591v1`, Section 3): when the free-variable carrier `α` is
nonempty, the multi-component single-conclusioned `∀`-right rule `(∀-R_ms)` is not derived in
`∀HLJ` or `∀HLJ'` (nor in any subsystem `r ≤ forallHlj'ComRules`). -/
theorem cor_3_3_allRMs_not_derivable {α : Type u'} [Nonempty α] :
    ¬ (∀ (L : Language.{u, v}) [DecidableEq α] (x : α) (φ : L.IntFormula α)
        (Γ : List (L.IntFormula α)) (G : FOHypersequent L α),
        (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) →
        (∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset)) →
        Nonempty (FOHyperDerivFrom forallHljRules ((Γ, [φ]) :: G)
          ((Γ, [(φ.abstractVar x).all]) :: G))) ∧
    ¬ (∀ (L : Language.{u, v}) [DecidableEq α] (x : α) (φ : L.IntFormula α)
        (Γ : List (L.IntFormula α)) (G : FOHypersequent L α),
        (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) →
        (∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset)) →
        Nonempty (FOHyperDerivFrom forallHlj'Rules ((Γ, [φ]) :: G)
          ((Γ, [(φ.abstractVar x).all]) :: G))) := by
  classical
  obtain ⟨x⟩ := ‹Nonempty α›
  let p0 : cdCounterLangULift.{u, v}.IntFormula α := rel cdCounterP.{u, v} Fin.elim0
  let qx : cdCounterLangULift.{u, v}.IntFormula α :=
    rel cdCounterQ.{u, v} ![Term.var (.inl x)]
  let A : cdCounterLangULift.{u, v}.IntBoundedFormula α 1 :=
    (p0.liftAt 1 0).or (qx.abstractVar x)
  have hA : x ∉ A.all.freeVarFinset := by
    simp only [A, freeVarFinset_all, freeVarFinset_or, freeVarFinset_liftAt, Finset.mem_union,
      not_or]
    exact ⟨by simp [p0], notMem_freeVarFinset_abstractVar x qx⟩
  have hp0 : x ∉ p0.freeVarFinset := by simp [p0]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h cdCounterLangULift.{u, v} x qx [A.all] [([A.all], [p0])]
        (fresh_of_mem_singleton_freeVar hA)
        (fun S hS ↦ by
          rw [List.mem_singleton] at hS; subst hS
          exact ⟨fresh_of_mem_singleton_freeVar hA, fresh_of_mem_singleton_freeVar hp0⟩) with ⟨d⟩
    exact (cor_3_3_allRMs_not_derivable_instance_ulift.{u, u', v} x
      (forallHljRules_le_forallHljComRules.trans forallHljComRules_le_forallHlj'ComRules)).false d
  · rcases h cdCounterLangULift.{u, v} x qx [A.all] [([A.all], [p0])]
        (fresh_of_mem_singleton_freeVar hA)
        (fun S hS ↦ by
          rw [List.mem_singleton] at hS; subst hS
          exact ⟨fresh_of_mem_singleton_freeVar hA, fresh_of_mem_singleton_freeVar hp0⟩) with ⟨d⟩
    exact (cor_3_3_allRMs_not_derivable_instance_ulift.{u, u', v} x
      forallHlj'Rules_le_forallHlj'ComRules).false d

/-- **Corollary 3.3 (Admissibility Form with `(com)`)** (`arXiv:2109.09591v1`, Section 3):
`(∀-R_ms)` is not even admissible in `∀HLJ + (com)` or `∀HLJ' + (com)` when `Nonempty α`. -/
theorem cor_3_3_allRMs_not_admissible_with_com {α : Type u'} [Nonempty α] :
    ¬ (∀ (L : Language.{u, v}) [DecidableEq α] (x : α) (φ : L.IntFormula α)
        (Γ : List (L.IntFormula α)) (G : FOHypersequent L α),
        (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) →
        (∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset)) →
        FOHyperProves forallHljComRules ((Γ, [φ]) :: G) →
        FOHyperProves forallHljComRules ((Γ, [(φ.abstractVar x).all]) :: G)) ∧
    ¬ (∀ (L : Language.{u, v}) [DecidableEq α] (x : α) (φ : L.IntFormula α)
        (Γ : List (L.IntFormula α)) (G : FOHypersequent L α),
        (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) →
        (∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset)) →
        FOHyperProves forallHlj'ComRules ((Γ, [φ]) :: G) →
        FOHyperProves forallHlj'ComRules ((Γ, [(φ.abstractVar x).all]) :: G)) := by
  classical
  obtain ⟨x⟩ := ‹Nonempty α›
  let p0 : cdCounterLangULift.{u, v}.IntFormula α := rel cdCounterP.{u, v} Fin.elim0
  let qx : cdCounterLangULift.{u, v}.IntFormula α :=
    rel cdCounterQ.{u, v} ![Term.var (.inl x)]
  let A : cdCounterLangULift.{u, v}.IntBoundedFormula α 1 :=
    (p0.liftAt 1 0).or (qx.abstractVar x)
  have hA : x ∉ A.all.freeVarFinset := by
    simp only [A, freeVarFinset_all, freeVarFinset_or, freeVarFinset_liftAt, Finset.mem_union,
      not_or]
    exact ⟨by simp [p0], notMem_freeVarFinset_abstractVar x qx⟩
  have hp0 : x ∉ p0.freeVarFinset := by simp [p0]
  have hq : qx.abstractVar x = rel cdCounterQ.{u, v} ![Term.var (.inr 0)] := by
    simp only [qx, abstractVar_def, abstractIdx]
    congr 1; funext i; fin_cases i; simp [abstractIdxVar]
  refine ⟨fun hadm ↦ ?_, fun hadm ↦ ?_⟩
  · have hprem : FOHyperProves forallHljComRules [([A.all], [qx]), ([A.all], [p0])] := by
      have h := deriv_cd_mid_com_fresh (r := forallHljComRules) rfl x p0 (qx.abstractVar x)
      rw [openVar_abstractVar] at h
      exact ⟨h⟩
    rcases hadm cdCounterLangULift.{u, v} x qx [A.all] [([A.all], [p0])]
        (fresh_of_mem_singleton_freeVar hA)
        (fun S hS ↦ by
          rw [List.mem_singleton] at hS; subst hS
          exact ⟨fresh_of_mem_singleton_freeVar hA, fresh_of_mem_singleton_freeVar hp0⟩)
        hprem with ⟨d⟩
    have hlin := linFOProvable_cd_of_com
      (FOHyperProves.mono forallHljComRules_le_forallHlj'ComRules ⟨finishCD d⟩)
    rw [hq] at hlin
    exact not_linFOProvable_cdFormula_ulift α hlin
  · have hprem : FOHyperProves forallHlj'ComRules [([A.all], [qx]), ([A.all], [p0])] := by
      have h := deriv_cd_mid_com_fresh (r := forallHlj'ComRules) rfl x p0 (qx.abstractVar x)
      rw [openVar_abstractVar] at h
      exact ⟨h⟩
    rcases hadm cdCounterLangULift.{u, v} x qx [A.all] [([A.all], [p0])]
        (fresh_of_mem_singleton_freeVar hA)
        (fun S hS ↦ by
          rw [List.mem_singleton] at hS; subst hS
          exact ⟨fresh_of_mem_singleton_freeVar hA, fresh_of_mem_singleton_freeVar hp0⟩)
        hprem with ⟨d⟩
    have hlin := linFOProvable_cd_of_com ⟨finishCD d⟩
    rw [hq] at hlin
    exact not_linFOProvable_cdFormula_ulift α hlin

end Corollary33

/-! ### 6. Section 4: Global-Variable vs. Local-Variable Hypersequent Translations -/

section GlobalLocalTranslation

variable {L : Language.{u, v}} {α : Type u'}

/-- Global-variable translation `∀ x⃗, ⋁_{i=1}^n (⋀ Γᵢ(x⃗) → ⋁ Δᵢ(x⃗))` of a hypersequent
(`arXiv:2109.09591v1`, Section 4). -/
@[expose] def FOHypersequent.toGlobalFormula [DecidableEq α] (xs : List α)
    (G : FOHypersequent L α) : L.IntFormula α :=
  G.toFormula.univCloseList xs

/-- Definitional unfolding of `FOHypersequent.toGlobalFormula`. -/
lemma FOHypersequent.toGlobalFormula_def [DecidableEq α] (xs : List α) (G : FOHypersequent L α) :
    G.toGlobalFormula xs = G.toFormula.univCloseList xs := rfl

/-- Local-variable translation `⋁_{i=1}^n ∀ x⃗, (⋀ Γᵢ(x⃗) → ⋁ Δᵢ(x⃗))` of a hypersequent
(`arXiv:2109.09591v1`, Section 4). -/
@[expose] def FOHypersequent.toLocalFormula [DecidableEq α] (xs : List α)
    (G : FOHypersequent L α) : L.IntFormula α :=
  foBigOrList (G.map fun S ↦ S.toFormula.univCloseList xs)

/-- Definitional unfolding of `FOHypersequent.toLocalFormula`. -/
lemma FOHypersequent.toLocalFormula_def [DecidableEq α] (xs : List α) (G : FOHypersequent L α) :
    G.toLocalFormula xs = foBigOrList (G.map fun S ↦ S.toFormula.univCloseList xs) := rfl

private lemma provable_top_imp_biimp {Ax : Set (L.IntFormula α)} (φ : L.IntFormula α) :
    Provable Ax ((IntBoundedFormula.top.imp φ).biimp φ) := by
  have htop : Provable Ax (IntBoundedFormula.top : L.IntFormula α) := by
    rw [top_def]; exact Provable.imp_refl _
  rw [biimp_def]
  exact Provable.and_intro
    (Provable.mp
      (Provable.mp (.propI2 (IntBoundedFormula.top.imp φ) IntBoundedFormula.top φ)
        (Provable.imp_refl (IntBoundedFormula.top.imp φ)))
      (.mp (.propI1 IntBoundedFormula.top (IntBoundedFormula.top.imp φ)) htop))
    (.propI1 φ IntBoundedFormula.top)

/-- **Section 4 Global-to-Local Conversion Correspondence** (`arXiv:2109.09591v1`, Section 4):
for the two-component hypersequent `H = (⇒ φ | ⇒ ψ(x))` with `x` not free in `φ`, the
global-to-local translation implication `H.toGlobalFormula [x] → H.toLocalFormula [x]` is
intuitionistically (`∀INT`) deductively equivalent to the constant-domain axiom instance
`cdFormula φ (ψ.abstractVar x)`. -/
theorem sec4_global_to_local_iff_cd [DecidableEq α] (x : α) (φ ψ : L.IntFormula α)
    (hx : x ∉ φ.freeVarFinset) :
    let H : FOHypersequent L α := [([], [φ]), ([], [ψ])]
    (IntFOProvable L α ((H.toGlobalFormula [x]).imp (H.toLocalFormula [x])) ↔
      IntFOProvable L α (cdFormula φ (ψ.abstractVar x))) ∧
    (∀ (Ax : Set (L.IntFormula α)),
      Provable Ax ((H.toGlobalFormula [x]).imp (H.toLocalFormula [x])) ↔
        Provable Ax (cdFormula φ (ψ.abstractVar x))) := by
  intro H
  suffices hAx : ∀ Ax : Set (L.IntFormula α),
      Provable Ax ((H.toGlobalFormula [x]).imp (H.toLocalFormula [x])) ↔
        Provable Ax (cdFormula φ (ψ.abstractVar x)) by
    exact ⟨hAx ∅, hAx⟩
  intro Ax
  have hG : H.toGlobalFormula [x] =
      (((IntBoundedFormula.top.imp φ).or (IntBoundedFormula.top.imp ψ)).abstractVar x).all := by
    simp [H, FOHypersequent.toGlobalFormula_def, FOHypersequent.toFormula_def,
      FOSequent.toFormula_mk]
  have hL : H.toLocalFormula [x] =
      ((IntBoundedFormula.top.imp φ).abstractVar x).all.or
        ((IntBoundedFormula.top.imp ψ).abstractVar x).all := by
    simp [H, FOHypersequent.toLocalFormula_def, FOSequent.toFormula_mk]
  have h1 : Provable Ax ((IntBoundedFormula.top.imp φ).imp φ) :=
    Provable.and_elim_left (provable_top_imp_biimp φ)
  have h1' : Provable Ax (φ.imp (IntBoundedFormula.top.imp φ)) :=
    Provable.and_elim_right (provable_top_imp_biimp φ)
  have h2 : Provable Ax ((IntBoundedFormula.top.imp ψ).imp ψ) :=
    Provable.and_elim_left (provable_top_imp_biimp ψ)
  have h2' : Provable Ax (ψ.imp (IntBoundedFormula.top.imp ψ)) :=
    Provable.and_elim_right (provable_top_imp_biimp ψ)
  have hor₁ : Provable Ax
      (((IntBoundedFormula.top.imp φ).or (IntBoundedFormula.top.imp ψ)).imp (φ.or ψ)) :=
    Provable.or_imp_iff.mpr
      ⟨Provable.imp_trans h1 (.propD1 φ ψ), Provable.imp_trans h2 (.propD2 φ ψ)⟩
  have hor₂ : Provable Ax
      ((φ.or ψ).imp ((IntBoundedFormula.top.imp φ).or (IntBoundedFormula.top.imp ψ))) :=
    Provable.or_imp_iff.mpr
      ⟨Provable.imp_trans h1' (.propD1 _ _), Provable.imp_trans h2' (.propD2 _ _)⟩
  have hant₁ : Provable Ax
      ((((IntBoundedFormula.top.imp φ).or (IntBoundedFormula.top.imp ψ)).abstractVar x).all.imp
        ((φ.liftAt 1 0).or (ψ.abstractVar x)).all) := by
    have hg := Provable.genFree x hor₁
    rw [abstractVar_imp, abstractVar_or x φ ψ, abstractVar_liftAt_one_zero x φ hx] at hg
    exact Provable.mp (.allDist _ _) hg
  have hant₂ : Provable Ax
      (((φ.liftAt 1 0).or (ψ.abstractVar x)).all.imp
        (((IntBoundedFormula.top.imp φ).or (IntBoundedFormula.top.imp ψ)).abstractVar x).all) := by
    have hg := Provable.genFree x hor₂
    rw [abstractVar_imp, abstractVar_or x φ ψ, abstractVar_liftAt_one_zero x φ hx] at hg
    exact Provable.mp (.allDist _ _) hg
  have hφ_all₁ : Provable Ax (((IntBoundedFormula.top.imp φ).abstractVar x).all.imp φ) := by
    have hg := Provable.genFree x h1
    rw [abstractVar_imp, abstractVar_liftAt_one_zero x φ hx] at hg
    exact Provable.imp_trans (Provable.mp (.allDist _ _) hg) (.allNonempty φ)
  have hφ_all₂ : Provable Ax (φ.imp ((IntBoundedFormula.top.imp φ).abstractVar x).all) := by
    have hg := Provable.genFree x h1'
    rw [abstractVar_imp, abstractVar_liftAt_one_zero x φ hx] at hg
    exact Provable.imp_trans (.allVac φ) (Provable.mp (.allDist _ _) hg)
  have hψ_all₁ : Provable Ax
      (((IntBoundedFormula.top.imp ψ).abstractVar x).all.imp (ψ.abstractVar x).all) := by
    have hg := Provable.genFree x h2
    rw [abstractVar_imp] at hg
    exact Provable.mp (.allDist _ _) hg
  have hψ_all₂ : Provable Ax
      ((ψ.abstractVar x).all.imp ((IntBoundedFormula.top.imp ψ).abstractVar x).all) := by
    have hg := Provable.genFree x h2'
    rw [abstractVar_imp] at hg
    exact Provable.mp (.allDist _ _) hg
  have hsuc₁ : Provable Ax (H.toLocalFormula [x] |>.imp (φ.or (ψ.abstractVar x).all)) := by
    rw [hL]
    exact Provable.or_imp_iff.mpr
      ⟨Provable.imp_trans hφ_all₁ (.propD1 _ _), Provable.imp_trans hψ_all₁ (.propD2 _ _)⟩
  have hsuc₂ : Provable Ax ((φ.or (ψ.abstractVar x).all).imp (H.toLocalFormula [x])) := by
    rw [hL]
    exact Provable.or_imp_iff.mpr
      ⟨Provable.imp_trans hφ_all₂ (.propD1 _ _), Provable.imp_trans hψ_all₂ (.propD2 _ _)⟩
  rw [hG, cdFormula_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact Provable.imp_trans hant₂ (Provable.imp_trans h hsuc₁)
  · exact Provable.imp_trans hant₁ (Provable.imp_trans h hsuc₂)

end GlobalLocalTranslation

end Papers.arxiv_2109_09591
