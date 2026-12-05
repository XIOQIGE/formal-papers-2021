module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McAllester, "Dependent Type Theory as
   Related to the Bourbaki Notions of Structure and Isomorphism", arXiv:2104.08958,
   https://arxiv.org/abs/2104.08958. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08958.Parametricity

/-!
# BTT Judgment Rules, Context Weakening, and Well-Formed Syntactic Substitution

This module establishes the foundational structural metatheory of Bourbaki Type Theory on top of
the Fundamental Theorem of Parametricity (`Papers.arxiv_2104_08958.Parametricity`):

1. **Basic judgment constructors** for contexts, variables, `Set`, `Bool`, `Σ`, `Π`, pairs,
   projections, lambdas, applications, subsets/subclasses, equality, isomorphism, quantifiers,
   Boolean connectives, and definite descriptions.
2. **Context weakening** (`wfExpr_weaken_decl`, `wfExpr_weaken_assume`, `wfExpr_weaken_append`,
   `hasType_weaken_append`, `isClass_weaken_append`, `isType_weaken_append`,
   `isType_of_lookupVar`, `hasType_var_of_lookupVar`).
3. **Unconditional syntactic substitution** (`wfExpr_subst0`, `hasType_subst0`, `isClass_subst0`,
   `isType_subst0`, `hasType_snd`, `hasType_app`) valid in both consistent and inconsistent
   contexts.

## Main definitions

- `shiftCtx`: shifts context entries above an inserted declaration.
- `Env.dropAt`: removes a variable slot from an environment.
- `substCtx`: substitutes a term `u` into a context suffix `Δ` above `.decl σ₀ :: Γ`.

## Main results

- `wfExpr_weaken_append`, `hasType_weaken_append`, `isClass_weaken_append`,
  `isType_weaken_append`: weakening across arbitrary well-formed context extensions `Δ ++ Γ`.
- `wfExpr_subst0`, `hasType_subst0`, `isClass_subst0`, `isType_subst0`: well-formedness and
  typing preservation under syntactic substitution `subst0 u e`.
- `hasType_snd`, `hasType_app`: dependent second-projection and application typing rules.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1–3.2 and 4.1–4.2.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section BasicJudgments

/-- Well-formedness of the empty context. -/
theorem wfCtx_nil : WfCtx.{u} [] :=
  ⟨1, trivial⟩

/-- Context extension by a well-formed type `Γ ⊨ σ : U_i`. -/
theorem wfCtx_cons_decl {Γ : Ctx} {σ : Expr} (hσ : IsType.{u} Γ σ) :
    WfCtx.{u} (.decl σ :: Γ) :=
  (wf_iff_wfStep (.ctx (.decl σ :: Γ))).mpr hσ

/-- Context extension by a well-formed Boolean assumption `Γ ⊨ φ : Bool`. -/
theorem wfCtx_cons_assume {Γ : Ctx} {φ : Expr} (hφ : HasType.{u} Γ φ .boolType) :
    WfCtx.{u} (.assume φ :: Γ) :=
  (wf_iff_wfStep (.ctx (.assume φ :: Γ))).mpr hφ

/-- Every well-formed expression inhabits a well-formed context. -/
theorem wfCtx_of_wfExpr {Γ : Ctx} {e : Expr} (h : WfExpr.{u} Γ e) : WfCtx.{u} Γ := by
  obtain ⟨k, hk⟩ := h; exact ⟨k, wfAt_ctx_of_expr hk⟩

/-- Tail of a well-formed context is well-formed. -/
theorem wfCtx_tail {entry : CtxEntry} {Γ : Ctx} (h : WfCtx.{u} (entry :: Γ)) : WfCtx.{u} Γ := by
  have hs := (wf_iff_wfStep (.ctx (entry :: Γ))).mp h
  cases entry with
  | decl σ => rcases hs with h1 | h1 <;> exact h1.1
  | assume φ => exact hs.1

/-- Tail of an appended well-formed context `Δ ++ Γ` is well-formed. -/
theorem wfCtx_append_right : ∀ {Δ Γ : Ctx}, WfCtx.{u} (Δ ++ Γ) → WfCtx.{u} Γ
  | [], _, h => h
  | _ :: Δ, _, h => wfCtx_append_right (Δ := Δ) (wfCtx_tail h)

/-- Variable well-formedness from `lookupVar`. -/
theorem wfExpr_var {Γ : Ctx} {i : ℕ} (hΓ : WfCtx.{u} Γ) (hl : (lookupVar Γ i).isSome = true) :
    WfExpr.{u} Γ (.var i) :=
  (wf_iff_wfStep (.expr Γ (.var i))).mpr ⟨hΓ, hl⟩

/-- `Set` is well-formed in any well-formed context. -/
theorem wfExpr_setType {Γ : Ctx} (hΓ : WfCtx.{u} Γ) : WfExpr.{u} Γ .setType :=
  (wf_iff_wfStep (.expr Γ .setType)).mpr hΓ

/-- `Γ ⊨ Set : Class` for any well-formed context. -/
theorem isClass_setType {Γ : Ctx} (hΓ : WfCtx.{u} Γ) : IsClass.{u} Γ .setType :=
  ⟨hΓ, wfExpr_setType hΓ, rfl⟩

/-- `Bool` is well-formed in any well-formed context. -/
theorem wfExpr_boolType {Γ : Ctx} (hΓ : WfCtx.{u} Γ) : WfExpr.{u} Γ .boolType :=
  (wf_iff_wfStep (.expr Γ .boolType)).mpr hΓ

/-- `Γ ⊨ Bool : Set` for any well-formed context. -/
theorem hasType_boolType {Γ : Ctx} (hΓ : WfCtx.{u} Γ) : HasType.{u} Γ .boolType .setType :=
  ⟨hΓ, wfExpr_boolType hΓ, wfExpr_setType hΓ, fun _ _ ↦ by
    simpa [evalElem_eq_toElem, eval_boolType, eval_setType] using semBool_mem_semSett.{u}⟩

/-- `Γ ⊨ b : Bool` for any Boolean literal `b`. -/
theorem hasType_boolLit {Γ : Ctx} (hΓ : WfCtx.{u} Γ) (b : Bool) :
    HasType.{u} Γ (.boolLit b) .boolType :=
  ⟨hΓ, (wf_iff_wfStep (.expr Γ (.boolLit b))).mpr hΓ, wfExpr_boolType hΓ, fun _ _ ↦ by
    rw [eval_boolType, bttMem_semBool]; exact ⟨b, by simp⟩⟩

/-- Well-formedness of `Σ_{x:σ} τ`. -/
theorem wfExpr_sigma {Γ : Ctx} {σ τ : Expr}
    (hσ : IsType.{u} Γ σ) (hτ : IsType.{u} (.decl σ :: Γ) τ) :
    WfExpr.{u} Γ (.sigma σ τ) :=
  (wf_iff_wfStep (.expr Γ (.sigma σ τ))).mpr ⟨hσ, hτ⟩

/-- Set-level `Σ` typing when neither component is a class expression. -/
theorem hasType_sigma_set {Γ : Ctx} {s u : Expr}
    (hs : HasType.{u} Γ s .setType) (hu : HasType.{u} (.decl s :: Γ) u .setType)
    (hns : isClassShape s = false) (hnu : isClassShape u = false) :
    HasType.{u} Γ (.sigma s u) .setType := by
  have hgs := goodSet_sigma (hasType_setType_goodSet hs) (hasType_setType_goodSet hu) hns hnu
  exact ⟨hs.1, wfExpr_sigma (Or.inl hs) (Or.inl hu), wfExpr_setType hs.1,
    fun ρ hρ ↦ by rw [eval_setType]; exact hgs.isSet ρ hρ⟩

/-- Class-level `Σ` typing when at least one component has class shape. -/
theorem isClass_sigma {Γ : Ctx} {σ τ : Expr}
    (hσ : IsType.{u} Γ σ) (hτ : IsType.{u} (.decl σ :: Γ) τ)
    (hc : (isClassShape σ || isClassShape τ) = true) :
    IsClass.{u} Γ (.sigma σ τ) := by
  have hΓ : WfCtx.{u} Γ := by rcases hσ with h | h <;> exact h.1
  exact ⟨hΓ, wfExpr_sigma hσ hτ, hc⟩

/-- General `Σ` type formation: if `Γ ⊨ σ : U_i` and `Γ; x:σ ⊨ τ : U_j` then
`Γ ⊨ Σ_{x:σ} τ : U_k`. -/
theorem isType_sigma {Γ : Ctx} {σ τ : Expr}
    (hσ : IsType.{u} Γ σ) (hτ : IsType.{u} (.decl σ :: Γ) τ) :
    IsType.{u} Γ (.sigma σ τ) := by
  by_cases hc : (isClassShape σ || isClassShape τ) = true
  · exact Or.inr (isClass_sigma hσ hτ hc)
  · have hns : isClassShape σ = false := by cases h1 : isClassShape σ <;> simp_all
    have hnu : isClassShape τ = false := by cases h2 : isClassShape τ <;> simp_all
    have hs : HasType.{u} Γ σ .setType := hσ.elim id fun h ↦ absurd h.2.2 (by rw [hns]; decide)
    have hu : HasType.{u} (.decl σ :: Γ) τ .setType :=
      hτ.elim id fun h ↦ absurd h.2.2 (by rw [hnu]; decide)
    exact Or.inl (hasType_sigma_set hs hu hns hnu)

/-- Dependent pair introduction `Γ ⊨ ⟨a, b⟩ : Σ_{x:σ} τ`. -/
theorem hasType_pair {Γ : Ctx} {σ τ a b : Expr}
    (hσ : IsType.{u} Γ σ) (hτ : IsType.{u} (.decl σ :: Γ) τ)
    (ha : HasType.{u} Γ a σ) (hb : HasType.{u} Γ b (subst0 a τ)) :
    HasType.{u} Γ (.pair a b) (.sigma σ τ) := by
  refine ⟨ha.1, (wf_iff_wfStep (.expr Γ (.pair a b))).mpr ⟨σ, τ, hσ, hτ, ha, hb⟩,
    wfExpr_sigma hσ hτ, fun ρ hρ ↦ ?_⟩
  rw [eval_sigma, bttMem_semSigma]
  refine ⟨evalElem ρ a, evalElem ρ b, by simp, ha.2.2.2 ρ hρ, ?_⟩
  have hτw : WfExpr.{u} (.decl σ :: Γ) τ := by rcases hτ with h | h <;> exact h.2.1
  rw [← eval_subst0_of_wf hσ ha hτw hρ]
  exact hb.2.2.2 ρ hρ

/-- First projection typing `Γ ⊨ π₁(r) : σ`. -/
theorem hasType_fst {Γ : Ctx} {σ τ r : Expr}
    (hσ : IsType.{u} Γ σ) (hτ : IsType.{u} (.decl σ :: Γ) τ)
    (hr : HasType.{u} Γ r (.sigma σ τ)) :
    HasType.{u} Γ (.fst r) σ := by
  have hσw : WfExpr.{u} Γ σ := by rcases hσ with h | h <;> exact h.2.1
  refine ⟨hr.1, (wf_iff_wfStep (.expr Γ (.fst r))).mpr ⟨σ, τ, hσ, hτ, hr⟩, hσw, fun ρ hρ ↦ ?_⟩
  have hm := hr.2.2.2 ρ hρ
  rw [eval_sigma, bttMem_semSigma] at hm
  obtain ⟨a, b, hab, ha, _⟩ := hm
  have hf : evalElem ρ (.fst r) = a := by
    simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
    exact (congrArg fstVal hab).trans (fstVal_valPair a b)
  rwa [hf]

/-- Set-level `Π` formation `Γ ⊨ Π_{x:s} u : Set`. -/
theorem hasType_pi {Γ : Ctx} {s u : Expr}
    (hs : HasType.{u} Γ s .setType) (hu : HasType.{u} (.decl s :: Γ) u .setType) :
    HasType.{u} Γ (.pi s u) .setType :=
  ⟨hs.1, (wf_iff_wfStep (.expr Γ (.pi s u))).mpr ⟨hs, hu⟩, wfExpr_setType hs.1, fun ρ _ ↦ by
    rw [eval_setType, bttMem_semSett, evalElem_eq_toElem, eval_pi, SemVal.toElem_elem]
    exact ⟨_, rfl⟩⟩

/-- Lambda introduction `Γ ⊨ (λ x:s. e) : Π_{x:s} u`. -/
theorem hasType_lam {Γ : Ctx} {s u e : Expr}
    (hs : HasType.{u} Γ s .setType) (hu : HasType.{u} (.decl s :: Γ) u .setType)
    (he : HasType.{u} (.decl s :: Γ) e u) :
    HasType.{u} Γ (.lam s e) (.pi s u) := by
  refine ⟨hs.1, (wf_iff_wfStep (.expr Γ (.lam s e))).mpr ⟨u, hs, hu, he⟩,
    (hasType_pi hs hu).2.1, fun ρ hρ ↦ ?_⟩
  rw [eval_pi, bttMem_valSet]; simp only [evalElem_eq_toElem, eval_lam, SemVal.toElem_elem]
  refine mkFunVal_mem_semPiSet.mpr fun a ha ↦ ?_
  have hsSet : bttMem (evalElem ρ s) semSett := by simpa [eval_setType] using hs.2.2.2 ρ hρ
  have ham := (bttMem_iff_mem_unSetVal hsSet a).mpr (by simpa only [evalElem_eq_toElem] using ha)
  have huSet : bttMem (evalElem (Env.cons a ρ) u) semSett := by
    simpa [eval_setType] using hu.2.2.2 (Env.cons a ρ) (sat_cons_decl.mpr ⟨hρ, ham⟩)
  simpa only [evalElem_eq_toElem] using
    (bttMem_iff_mem_unSetVal huSet _).mp (he.2.2.2 (Env.cons a ρ) (sat_cons_decl.mpr ⟨hρ, ham⟩))

/-- Well-formedness of subset/subclass comprehension `S_{x:σ} φ`. -/
theorem wfExpr_sub {Γ : Ctx} {σ φ : Expr}
    (hσ : IsType.{u} Γ σ) (hφ : HasType.{u} (.decl σ :: Γ) φ .boolType) :
    WfExpr.{u} Γ (.sub σ φ) :=
  (wf_iff_wfStep (.expr Γ (.sub σ φ))).mpr ⟨hσ, hφ⟩

/-- Subset typing `Γ ⊨ S_{x:s} φ : Set` when `isClassShape s = false`. -/
theorem hasType_sub_set {Γ : Ctx} {s φ : Expr}
    (hs : HasType.{u} Γ s .setType) (hφ : HasType.{u} (.decl s :: Γ) φ .boolType)
    (hns : isClassShape s = false) :
    HasType.{u} Γ (.sub s φ) .setType := by
  refine ⟨hs.1, wfExpr_sub (Or.inl hs) hφ, wfExpr_setType hs.1, fun ρ hρ ↦ ?_⟩
  have hmem := hs.2.2.2 ρ hρ
  rw [eval_setType, bttMem_semSett] at hmem ⊢
  obtain ⟨S, hS⟩ := hmem
  have hse : eval ρ s = .elem (valSet S) := by
    rw [eval_eq_elem_of_not_isClassShape hns, hS]
  rw [evalElem_eq_toElem, eval_sub, hse, semSub_valSet, SemVal.toElem_elem]
  exact ⟨_, rfl⟩

/-- Subclass typing `Γ ⊨ S_{x:σ} φ : Class`. -/
theorem isClass_sub {Γ : Ctx} {σ φ : Expr}
    (hσ : IsClass.{u} Γ σ) (hφ : HasType.{u} (.decl σ :: Γ) φ .boolType) :
    IsClass.{u} Γ (.sub σ φ) :=
  ⟨hσ.1, wfExpr_sub (Or.inr hσ) hφ, hσ.2.2⟩

/-- General comprehension type formation `Γ ⊨ S_{x:σ} φ : U_i`. -/
theorem isType_sub {Γ : Ctx} {σ φ : Expr}
    (hσ : IsType.{u} Γ σ) (hφ : HasType.{u} (.decl σ :: Γ) φ .boolType) :
    IsType.{u} Γ (.sub σ φ) := by
  by_cases hc : isClassShape σ = true
  · have hσ' : IsClass.{u} Γ σ := hσ.elim (fun h ↦ ⟨h.1, h.2.1, hc⟩) id
    exact Or.inr (isClass_sub hσ' hφ)
  · have hnc : isClassShape σ = false := Bool.eq_false_iff.mpr hc
    have hs : HasType.{u} Γ σ .setType := hσ.elim id fun h ↦ absurd h.2.2 hc
    exact Or.inl (hasType_sub_set hs hφ hnc)

/-- Comprehension elimination: `Γ ⊨ e : S_{x:σ} φ` implies `Γ ⊨ e : σ`. -/
theorem hasType_sub_elim {Γ : Ctx} {e σ φ : Expr}
    (hσ : WfExpr.{u} Γ σ) (he : HasType.{u} Γ e (.sub σ φ)) :
    HasType.{u} Γ e σ :=
  ⟨he.1, he.2.1, hσ, fun ρ hρ ↦ by
    have hm := he.2.2.2 ρ hρ
    rw [eval_sub, bttMem_semSub] at hm
    exact hm.1⟩

/-- Equality formula typing `Γ ⊨ (a = b) : Bool`. -/
theorem hasType_eq {Γ : Ctx} {s a b : Expr}
    (hs : HasType.{u} Γ s .setType) (ha : HasType.{u} Γ a s) (hb : HasType.{u} Γ b s) :
    HasType.{u} Γ (.eq a b) .boolType :=
  ⟨hs.1, (wf_iff_wfStep (.expr Γ (.eq a b))).mpr ⟨s, hs, ha, hb⟩, wfExpr_boolType hs.1,
    fun _ _ ↦ by
      rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_eq,
        SemVal.toElem_elem]
      exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _)⟩

/-- Isomorphism formula typing `Γ ⊨ (n =_σ m) : Bool`. -/
theorem hasType_isoEq {Γ : Ctx} {σ n m : Expr}
    (hσ : IsClass.{u} Γ σ) (hn : HasType.{u} Γ n σ) (hm : HasType.{u} Γ m σ) :
    HasType.{u} Γ (.isoEq σ n m) .boolType :=
  ⟨hσ.1, (wf_iff_wfStep (.expr Γ (.isoEq σ n m))).mpr ⟨hσ, hn, hm⟩, wfExpr_boolType hσ.1,
    fun _ _ ↦ by
      rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_isoEq,
        SemVal.toElem_elem]
      exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _)⟩

/-- Universal quantifier typing `Γ ⊨ (∀ x:σ. φ) : Bool`. -/
theorem hasType_forallE {Γ : Ctx} {σ φ : Expr}
    (hσ : IsType.{u} Γ σ) (hφ : HasType.{u} (.decl σ :: Γ) φ .boolType) :
    HasType.{u} Γ (.forallE σ φ) .boolType := by
  have hΓ : WfCtx.{u} Γ := by rcases hσ with h | h <;> exact h.1
  exact ⟨hΓ, (wf_iff_wfStep (.expr Γ (.forallE σ φ))).mpr ⟨hσ, hφ⟩, wfExpr_boolType hΓ,
    fun _ _ ↦ by
      rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_forallE,
        SemVal.toElem_elem]
      exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _)⟩

/-- Existential quantifier typing `Γ ⊨ (∃ x:σ. φ) : Bool`. -/
theorem hasType_existsE {Γ : Ctx} {σ φ : Expr}
    (hσ : IsType.{u} Γ σ) (hφ : HasType.{u} (.decl σ :: Γ) φ .boolType) :
    HasType.{u} Γ (.existsE σ φ) .boolType := by
  have hΓ : WfCtx.{u} Γ := by rcases hσ with h | h <;> exact h.1
  exact ⟨hΓ, (wf_iff_wfStep (.expr Γ (.existsE σ φ))).mpr ⟨hσ, hφ⟩, wfExpr_boolType hΓ,
    fun _ _ ↦ by
      rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_existsE,
        SemVal.toElem_elem]
      exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _)⟩

/-- Negation typing `Γ ⊨ ¬φ : Bool`. -/
theorem hasType_notE {Γ : Ctx} {φ : Expr} (hφ : HasType.{u} Γ φ .boolType) :
    HasType.{u} Γ (.notE φ) .boolType :=
  ⟨hφ.1, (wf_iff_wfStep (.expr Γ (.notE φ))).mpr hφ, wfExpr_boolType hφ.1, fun _ _ ↦ by
    rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_notE,
      SemVal.toElem_elem]
    exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _)⟩

/-- Disjunction typing `Γ ⊨ (φ ∨ ψ) : Bool`. -/
theorem hasType_orE {Γ : Ctx} {φ ψ : Expr}
    (hφ : HasType.{u} Γ φ .boolType) (hψ : HasType.{u} Γ ψ .boolType) :
    HasType.{u} Γ (.orE φ ψ) .boolType :=
  ⟨hφ.1, (wf_iff_wfStep (.expr Γ (.orE φ ψ))).mpr ⟨hφ, hψ⟩, wfExpr_boolType hφ.1, fun _ _ ↦ by
    rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_orE, SemVal.toElem_elem]
    exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _)⟩

/-- Conjunction typing `Γ ⊨ (φ ∧ ψ) : Bool`. -/
theorem hasType_andE {Γ : Ctx} {φ ψ : Expr}
    (hφ : HasType.{u} Γ φ .boolType) (hψ : HasType.{u} Γ ψ .boolType) :
    HasType.{u} Γ (.andE φ ψ) .boolType :=
  ⟨hφ.1, (wf_iff_wfStep (.expr Γ (.andE φ ψ))).mpr ⟨hφ, hψ⟩, wfExpr_boolType hφ.1, fun _ _ ↦ by
    rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_andE,
      SemVal.toElem_elem]
    exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _)⟩

/-- Implication typing `Γ ⊨ (φ → ψ) : Bool`. -/
theorem hasType_impE {Γ : Ctx} {φ ψ : Expr}
    (hφ : HasType.{u} Γ φ .boolType) (hψ : HasType.{u} Γ ψ .boolType) :
    HasType.{u} Γ (.impE φ ψ) .boolType :=
  ⟨hφ.1, (wf_iff_wfStep (.expr Γ (.impE φ ψ))).mpr ⟨hφ, hψ⟩, wfExpr_boolType hφ.1, fun _ _ ↦ by
    rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_impE,
      SemVal.toElem_elem]
    exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _)⟩

/-- Biconditional typing `Γ ⊨ (φ ↔ ψ) : Bool`. -/
theorem hasType_iffE {Γ : Ctx} {φ ψ : Expr}
    (hφ : HasType.{u} Γ φ .boolType) (hψ : HasType.{u} Γ ψ .boolType) :
    HasType.{u} Γ (.iffE φ ψ) .boolType :=
  ⟨hφ.1, (wf_iff_wfStep (.expr Γ (.iffE φ ψ))).mpr ⟨hφ, hψ⟩, wfExpr_boolType hφ.1, fun _ _ ↦ by
    rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_iffE,
      SemVal.toElem_elem]
    exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _)⟩

/-- Definite description typing `Γ ⊨ (ι x:s. φ) : s`. -/
theorem hasType_theE {Γ : Ctx} {s φ : Expr}
    (hs : HasType.{u} Γ s .setType) (hφ : HasType.{u} (.decl s :: Γ) φ .boolType)
    (huniq : ∀ ρ : Env.{u}, Sat Γ ρ →
      ∃! a, bttMem a (eval ρ s) ∧ eval (Env.cons a ρ) φ = .elem (valBool true)) :
    HasType.{u} Γ (.theE s φ) s :=
  ⟨hs.1, (wf_iff_wfStep (.expr Γ (.theE s φ))).mpr ⟨hs, hφ, huniq⟩, hs.2.1, fun ρ hρ ↦ by
    obtain ⟨a, ha, _⟩ := huniq ρ hρ
    simpa [evalElem_eq_toElem, eval_theE] using
      (theVal_spec (P := fun x ↦ bttMem x (eval ρ s) ∧
        eval (Env.cons x ρ) φ = .elem (valBool true)) ⟨a, ha⟩).1⟩

end BasicJudgments

section ContextWeakening

/-- Shifts all free references to outer context variables past prefix `Δ` by `d` starting at `c`. -/
@[expose, simp] def shiftCtx (d c : ℕ) : Ctx → Ctx
  | [] => []
  | .decl σ :: Δ => .decl (shift d (c + numVars Δ) σ) :: shiftCtx d c Δ
  | .assume φ :: Δ => .assume (shift d (c + numVars Δ) φ) :: shiftCtx d c Δ

/-- `shiftCtx` preserves the number of variable declarations. -/
@[simp] theorem numVars_shiftCtx (d c : ℕ) : ∀ Δ : Ctx, numVars (shiftCtx d c Δ) = numVars Δ
  | [] => rfl
  | .decl _ :: Δ => congrArg Nat.succ (numVars_shiftCtx d c Δ)
  | .assume _ :: Δ => numVars_shiftCtx d c Δ

/-- Drops variable slot `c` from an environment `ρ`. -/
@[expose] def Env.dropAt (c : ℕ) (ρ : Env.{u}) : Env.{u} :=
  fun i ↦ if i < c then ρ i else ρ (i + 1)

/-- Pointwise evaluation of `Env.dropAt`. -/
theorem Env.dropAt_at (c : ℕ) (ρ : Env.{u}) (i : ℕ) :
    Env.dropAt c ρ i = if i < c then ρ i else ρ (i + 1) := rfl

/-- Reinserting `ρ c` at slot `c` after `Env.dropAt c ρ` recovers `ρ`. -/
theorem Env.insertAt_dropAt (c : ℕ) (ρ : Env.{u}) :
    Env.insertAt c (ρ c) (Env.dropAt c ρ) = ρ := by
  funext i; simp only [Env.insertAt_at, Env.dropAt]
  by_cases h1 : i < c
  · simp [h1]
  · by_cases h2 : i = c
    · subst h2; simp
    · have hlt : ¬ i - 1 < c := by omega
      have heq : i - 1 + 1 = i := by omega
      simp [h1, h2, hlt, heq]

/-- `Env.cons a (Env.dropAt c ρ) = Env.dropAt (c + 1) (Env.cons a ρ)`. -/
theorem Env.cons_dropAt (a : ZFSet.{u}) (c : ℕ) (ρ : Env.{u}) :
    Env.cons a (Env.dropAt c ρ) = Env.dropAt (c + 1) (Env.cons a ρ) := by
  funext i; cases i with
  | zero => simp [Env.dropAt]
  | succ i => by_cases h : i < c <;> simp [Env.dropAt, h]

/-- Evaluating `shift 1 c e` in `ρ` equals evaluating `e` in `Env.dropAt c ρ`. -/
theorem eval_shift_one_eq_dropAt (c : ℕ) (ρ : Env.{u}) (e : Expr) :
    eval ρ (shift 1 c e) = eval (Env.dropAt c ρ) e := by
  have h := eval_insertAt_shift c (ρ c) (Env.dropAt c ρ) e
  rwa [Env.insertAt_dropAt] at h

/-- Commutation of `shift 1 c` with `subst0`. -/
theorem shift_one_subst0 (c : ℕ) (u τ : Expr) :
    shift 1 c (subst0 u τ) = subst0 (shift 1 c u) (shift 1 (c + 1) τ) := by
  rw [subst0_eq_psubst, subst0_eq_psubst]
  rw [shift_one_psubst, psubst_shift_one]
  congr 1; funext i; cases i with
  | zero => simp
  | succ i =>
    by_cases h : c ≤ i
    · have h' : c + 1 ≤ i + 1 := Nat.succ_le_succ h
      simp [h, h']
    · have h' : ¬ c + 1 ≤ i + 1 := by omega
      simp [h, h']

private lemma lookupVar_shiftCtx_decl (σ₀ : Expr) :
    ∀ (Δ Γ : Ctx) (i : ℕ),
    lookupVar (shiftCtx 1 0 Δ ++ .decl σ₀ :: Γ) (if numVars Δ ≤ i then i + 1 else i) =
      (lookupVar (Δ ++ Γ) i).map (shift 1 (numVars Δ))
  | [], Γ, i => by
      simp only [shiftCtx, numVars, List.nil_append, Nat.zero_le, ↓reduceIte, lookupVar]
  | .decl σ :: Δ, Γ, i => by
      cases i with
      | zero =>
        simp only [shiftCtx, numVars, List.cons_append, Nat.not_le.mpr (Nat.succ_pos _),
          ↓reduceIte, lookupVar, Option.map_some, Nat.zero_add]
        exact congrArg some (shift_one_comm (numVars Δ) σ).symm
      | succ i =>
        simp only [shiftCtx, numVars, List.cons_append]
        have hiff : numVars Δ + 1 ≤ i + 1 ↔ numVars Δ ≤ i := Nat.succ_le_succ_iff
        by_cases h : numVars Δ ≤ i
        · have h' : numVars Δ + 1 ≤ i + 1 := hiff.mpr h
          simp only [h', ↓reduceIte, lookupVar_cons_decl_succ]
          have ih := lookupVar_shiftCtx_decl σ₀ Δ Γ i
          simp only [h, ↓reduceIte] at ih
          rw [ih, Option.map_map, Option.map_map]
          congr 1; funext e; exact (shift_one_comm (numVars Δ) e).symm
        · have h' : ¬ numVars Δ + 1 ≤ i + 1 := by omega
          simp only [h', ↓reduceIte, lookupVar_cons_decl_succ]
          have ih := lookupVar_shiftCtx_decl σ₀ Δ Γ i
          simp only [h, ↓reduceIte] at ih
          rw [ih, Option.map_map, Option.map_map]
          congr 1; funext e; exact (shift_one_comm (numVars Δ) e).symm
  | .assume _ :: Δ, Γ, i => lookupVar_shiftCtx_decl σ₀ Δ Γ i

private lemma sat_shiftCtx_decl_imp (σ₀ : Expr) :
    ∀ (Δ Γ : Ctx) (ρ : Env.{u}),
    Sat (shiftCtx 1 0 Δ ++ .decl σ₀ :: Γ) ρ → Sat (Δ ++ Γ) (Env.dropAt (numVars Δ) ρ)
  | [], Γ, ρ, h => by
      simp only [numVars, List.nil_append]
      have ht : Env.dropAt 0 ρ = ρ.tail := by funext i; simp [Env.dropAt, Env.tail_at]
      rw [ht]; exact h.1
  | .decl σ :: Δ, Γ, ρ, ⟨h1, h2⟩ => by
      have hdrop : (Env.dropAt (numVars Δ + 1) ρ).tail = Env.dropAt (numVars Δ) ρ.tail := by
        funext i; by_cases h : i < numVars Δ <;> simp [Env.tail_at, Env.dropAt, h]
      refine ⟨?_, ?_⟩
      · rw [numVars_cons_decl, hdrop]; exact sat_shiftCtx_decl_imp σ₀ Δ Γ ρ.tail h1
      · rw [numVars_cons_decl, hdrop]
        have h0 : Env.dropAt (numVars Δ + 1) ρ 0 = ρ 0 := by simp [Env.dropAt]
        rw [h0, ← eval_shift_one_eq_dropAt (numVars Δ) ρ.tail σ]
        simpa [shiftCtx, Nat.zero_add] using h2
  | .assume φ :: Δ, Γ, ρ, ⟨h1, h2⟩ => by
      rw [List.cons_append, sat_cons_assume, numVars_cons_assume]
      refine ⟨sat_shiftCtx_decl_imp σ₀ Δ Γ ρ h1, ?_⟩
      rw [← eval_shift_one_eq_dropAt (numVars Δ) ρ φ]
      simpa [shiftCtx, Nat.zero_add] using h2

private lemma lookupVar_append_assume (φ₀ : Expr) :
    ∀ (Δ Γ : Ctx) (i : ℕ), lookupVar (Δ ++ .assume φ₀ :: Γ) i = lookupVar (Δ ++ Γ) i
  | [], _, _ => rfl
  | .decl _ :: Δ, Γ, 0 => rfl
  | .decl _ :: Δ, Γ, i + 1 => by
      simp only [List.cons_append, lookupVar, lookupVar_append_assume φ₀ Δ Γ i]
  | .assume _ :: Δ, Γ, i => lookupVar_append_assume φ₀ Δ Γ i

private lemma sat_append_assume_imp (φ₀ : Expr) :
    ∀ (Δ Γ : Ctx) (ρ : Env.{u}), Sat (Δ ++ .assume φ₀ :: Γ) ρ → Sat (Δ ++ Γ) ρ
  | [], _, _, h => h.1
  | .decl _ :: Δ, Γ, ρ, ⟨h1, h2⟩ => ⟨sat_append_assume_imp φ₀ Δ Γ ρ.tail h1, h2⟩
  | .assume _ :: Δ, Γ, ρ, ⟨h1, h2⟩ => ⟨sat_append_assume_imp φ₀ Δ Γ ρ h1, h2⟩

private lemma wfAt_weaken_decl {Γ : Ctx} {σ₀ : Expr} {k₀ : ℕ}
    (hΓ₀ : WfAt.{u} k₀ (.ctx (.decl σ₀ :: Γ))) :
    ∀ k (Δ : Ctx),
    (WfAt.{u} k (.ctx (Δ ++ Γ)) →
      WfAt.{u} (k₀ + k) (.ctx (shiftCtx 1 0 Δ ++ .decl σ₀ :: Γ))) ∧
    (∀ e, WfAt.{u} k (.expr (Δ ++ Γ) e) →
      WfAt.{u} (k₀ + k) (.expr (shiftCtx 1 0 Δ ++ .decl σ₀ :: Γ) (shift 1 (numVars Δ) e))) := by
  intro k; induction k with
  | zero => intro Δ; exact ⟨fun h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  | succ k ih =>
    have ihHT : ∀ Δ e σ, HasTypeFrom.{u} (WfAt.{u} k) (Δ ++ Γ) e σ →
        HasTypeFrom.{u} (WfAt.{u} (k₀ + k)) (shiftCtx 1 0 Δ ++ .decl σ₀ :: Γ)
          (shift 1 (numVars Δ) e) (shift 1 (numVars Δ) σ) := by
      rintro Δ e σ ⟨h1, h2, h3, h4⟩
      refine ⟨(ih Δ).1 h1, (ih Δ).2 e h2, (ih Δ).2 σ h3, fun ρ hρ ↦ ?_⟩
      simp only [evalElem_eq_toElem, eval_shift_one_eq_dropAt]
      exact h4 _ (sat_shiftCtx_decl_imp σ₀ Δ Γ ρ hρ)
    have ihIC : ∀ Δ σ, IsClassFrom (WfAt.{u} k) (Δ ++ Γ) σ →
        IsClassFrom (WfAt.{u} (k₀ + k)) (shiftCtx 1 0 Δ ++ .decl σ₀ :: Γ)
          (shift 1 (numVars Δ) σ) := by
      rintro Δ σ ⟨h1, h2, h3⟩
      exact ⟨(ih Δ).1 h1, (ih Δ).2 σ h2, by rw [isClassShape_shift]; exact h3⟩
    have ihIT : ∀ Δ σ, IsTypeFrom.{u} (WfAt.{u} k) (Δ ++ Γ) σ →
        IsTypeFrom.{u} (WfAt.{u} (k₀ + k)) (shiftCtx 1 0 Δ ++ .decl σ₀ :: Γ)
          (shift 1 (numVars Δ) σ) :=
      fun Δ σ h ↦ h.imp (ihHT Δ σ .setType) (ihIC Δ σ)
    intro Δ; constructor
    · intro hctx
      cases Δ with
      | nil =>
        simp only [shiftCtx, List.nil_append]
        exact wfAt_mono (Nat.le_add_right k₀ (k + 1)) _ hΓ₀
      | cons entry Δ =>
        rw [Nat.add_succ]
        cases entry with
        | decl σ =>
          rw [shiftCtx, List.cons_append, wfAt_succ, Nat.zero_add]
          exact ihIT Δ σ hctx
        | assume φ =>
          rw [shiftCtx, List.cons_append, wfAt_succ, Nat.zero_add]
          exact ihHT Δ φ .boolType hctx
    · intro e he
      rw [Nat.add_succ]
      cases e with
      | var i =>
        refine ⟨(ih Δ).1 he.1, ?_⟩
        have hl := lookupVar_shiftCtx_decl σ₀ Δ Γ i
        rw [hl, Option.isSome_map]; exact he.2
      | setType | boolType | boolLit _ => exact (ih Δ).1 he
      | sigma τ γ =>
        refine ⟨ihIT Δ τ he.1, ?_⟩
        simpa [shiftCtx, Nat.zero_add] using ihIT (.decl τ :: Δ) γ he.2
      | pair a b =>
        obtain ⟨σ, τ, h1, h2, h3, h4⟩ := he
        refine ⟨shift 1 (numVars Δ) σ, shift 1 (numVars Δ + 1) τ, ihIT Δ σ h1,
          by simpa [shiftCtx, Nat.zero_add] using ihIT (.decl σ :: Δ) τ h2,
          ihHT Δ a σ h3, ?_⟩
        rw [← shift_one_subst0]; exact ihHT Δ b (subst0 a τ) h4
      | fst r | snd r =>
        obtain ⟨σ, τ, h1, h2, h3⟩ := he
        exact ⟨shift 1 (numVars Δ) σ, shift 1 (numVars Δ + 1) τ, ihIT Δ σ h1,
          by simpa [shiftCtx, Nat.zero_add] using ihIT (.decl σ :: Δ) τ h2,
          ihHT Δ r (.sigma σ τ) h3⟩
      | pi v w =>
        exact ⟨ihHT Δ v .setType he.1,
          by simpa [shiftCtx, Nat.zero_add] using
            ihHT (.decl v :: Δ) w .setType he.2⟩
      | lam s body =>
        obtain ⟨u, h1, h2, h3⟩ := he
        exact ⟨shift 1 (numVars Δ + 1) u, ihHT Δ s .setType h1,
          by simpa [shiftCtx, Nat.zero_add] using
            ihHT (.decl s :: Δ) u .setType h2,
          by simpa [shiftCtx, Nat.zero_add] using ihHT (.decl s :: Δ) body u h3⟩
      | app f a =>
        obtain ⟨s, u, h1, h2, h3, h4⟩ := he
        exact ⟨shift 1 (numVars Δ) s, shift 1 (numVars Δ + 1) u, ihHT Δ s .setType h1,
          by simpa [shiftCtx, Nat.zero_add] using
            ihHT (.decl s :: Δ) u .setType h2,
          ihHT Δ f (.pi s u) h3, ihHT Δ a s h4⟩
      | sub τ φ | forallE τ φ | existsE τ φ =>
        exact ⟨ihIT Δ τ he.1,
          by simpa [shiftCtx, Nat.zero_add] using
            ihHT (.decl τ :: Δ) φ .boolType he.2⟩
      | eq a b =>
        obtain ⟨s, h1, h2, h3⟩ := he
        exact ⟨shift 1 (numVars Δ) s, ihHT Δ s .setType h1, ihHT Δ a s h2, ihHT Δ b s h3⟩
      | isoEq τ n m =>
        exact ⟨ihIC Δ τ he.1, ihHT Δ n τ he.2.1, ihHT Δ m τ he.2.2⟩
      | notE φ => exact ihHT Δ φ .boolType he
      | orE φ ψ | andE φ ψ | impE φ ψ | iffE φ ψ =>
        exact ⟨ihHT Δ φ .boolType he.1, ihHT Δ ψ .boolType he.2⟩
      | theE s φ =>
        refine ⟨ihHT Δ s .setType he.1,
          by simpa [shiftCtx, Nat.zero_add] using
            ihHT (.decl s :: Δ) φ .boolType he.2.1,
          fun ρ hρ ↦ ?_⟩
        have hsat := sat_shiftCtx_decl_imp σ₀ Δ Γ ρ hρ
        obtain ⟨a, ⟨ha1, ha2⟩, huniq⟩ := he.2.2 _ hsat
        refine ⟨a, ⟨?_, ?_⟩, fun b ⟨hb1, hb2⟩ ↦ huniq b ⟨?_, ?_⟩⟩
        · rwa [eval_shift_one_eq_dropAt]
        · rwa [eval_shift_one_eq_dropAt, ← Env.cons_dropAt]
        · rwa [eval_shift_one_eq_dropAt] at hb1
        · rwa [eval_shift_one_eq_dropAt, ← Env.cons_dropAt] at hb2

private lemma wfAt_weaken_assume {Γ : Ctx} {φ₀ : Expr} {k₀ : ℕ}
    (hΓ₀ : WfAt.{u} k₀ (.ctx (.assume φ₀ :: Γ))) :
    ∀ k (Δ : Ctx),
    (WfAt.{u} k (.ctx (Δ ++ Γ)) → WfAt.{u} (k₀ + k) (.ctx (Δ ++ .assume φ₀ :: Γ))) ∧
    (∀ e, WfAt.{u} k (.expr (Δ ++ Γ) e) →
      WfAt.{u} (k₀ + k) (.expr (Δ ++ .assume φ₀ :: Γ) e)) := by
  intro k; induction k with
  | zero => intro Δ; exact ⟨fun h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  | succ k ih =>
    have ihHT : ∀ Δ e σ, HasTypeFrom.{u} (WfAt.{u} k) (Δ ++ Γ) e σ →
        HasTypeFrom.{u} (WfAt.{u} (k₀ + k)) (Δ ++ .assume φ₀ :: Γ) e σ :=
      fun Δ e σ ⟨h1, h2, h3, h4⟩ ↦
        ⟨(ih Δ).1 h1, (ih Δ).2 e h2, (ih Δ).2 σ h3,
          fun ρ hρ ↦ h4 ρ (sat_append_assume_imp φ₀ Δ Γ ρ hρ)⟩
    have ihIC : ∀ Δ σ, IsClassFrom (WfAt.{u} k) (Δ ++ Γ) σ →
        IsClassFrom (WfAt.{u} (k₀ + k)) (Δ ++ .assume φ₀ :: Γ) σ :=
      fun Δ σ ⟨h1, h2, h3⟩ ↦ ⟨(ih Δ).1 h1, (ih Δ).2 σ h2, h3⟩
    have ihIT : ∀ Δ σ, IsTypeFrom.{u} (WfAt.{u} k) (Δ ++ Γ) σ →
        IsTypeFrom.{u} (WfAt.{u} (k₀ + k)) (Δ ++ .assume φ₀ :: Γ) σ :=
      fun Δ σ h ↦ h.imp (ihHT Δ σ .setType) (ihIC Δ σ)
    intro Δ; constructor
    · intro hctx
      cases Δ with
      | nil => exact wfAt_mono (Nat.le_add_right k₀ (k + 1)) _ hΓ₀
      | cons entry Δ =>
        rw [Nat.add_succ]
        cases entry with
        | decl σ => exact ihIT Δ σ hctx
        | assume φ => exact ihHT Δ φ .boolType hctx
    · intro e he
      rw [Nat.add_succ]
      cases e with
      | var i => exact ⟨(ih Δ).1 he.1, by rw [lookupVar_append_assume]; exact he.2⟩
      | setType | boolType | boolLit _ => exact (ih Δ).1 he
      | sigma τ γ => exact ⟨ihIT Δ τ he.1, ihIT (.decl τ :: Δ) γ he.2⟩
      | pair a b =>
        obtain ⟨σ, τ, h1, h2, h3, h4⟩ := he
        exact ⟨σ, τ, ihIT Δ σ h1, ihIT (.decl σ :: Δ) τ h2, ihHT Δ a σ h3,
          ihHT Δ b (subst0 a τ) h4⟩
      | fst r | snd r =>
        obtain ⟨σ, τ, h1, h2, h3⟩ := he
        exact ⟨σ, τ, ihIT Δ σ h1, ihIT (.decl σ :: Δ) τ h2, ihHT Δ r (.sigma σ τ) h3⟩
      | pi v w => exact ⟨ihHT Δ v .setType he.1, ihHT (.decl v :: Δ) w .setType he.2⟩
      | lam s body =>
        obtain ⟨u, h1, h2, h3⟩ := he
        exact ⟨u, ihHT Δ s .setType h1, ihHT (.decl s :: Δ) u .setType h2,
          ihHT (.decl s :: Δ) body u h3⟩
      | app f a =>
        obtain ⟨s, u, h1, h2, h3, h4⟩ := he
        exact ⟨s, u, ihHT Δ s .setType h1, ihHT (.decl s :: Δ) u .setType h2,
          ihHT Δ f (.pi s u) h3, ihHT Δ a s h4⟩
      | sub τ φ | forallE τ φ | existsE τ φ =>
        exact ⟨ihIT Δ τ he.1, ihHT (.decl τ :: Δ) φ .boolType he.2⟩
      | eq a b =>
        obtain ⟨s, h1, h2, h3⟩ := he
        exact ⟨s, ihHT Δ s .setType h1, ihHT Δ a s h2, ihHT Δ b s h3⟩
      | isoEq τ n m => exact ⟨ihIC Δ τ he.1, ihHT Δ n τ he.2.1, ihHT Δ m τ he.2.2⟩
      | notE φ => exact ihHT Δ φ .boolType he
      | orE φ ψ | andE φ ψ | impE φ ψ | iffE φ ψ =>
        exact ⟨ihHT Δ φ .boolType he.1, ihHT Δ ψ .boolType he.2⟩
      | theE s φ =>
        exact ⟨ihHT Δ s .setType he.1, ihHT (.decl s :: Δ) φ .boolType he.2.1,
          fun ρ hρ ↦ he.2.2 ρ (sat_append_assume_imp φ₀ Δ Γ ρ hρ)⟩

/-- Context weakening by inserting `.decl τ` beneath an arbitrary prefix `Δ`. -/
theorem wfCtx_weaken_mid_decl {Δ Γ : Ctx} {τ : Expr}
    (hΓ : WfCtx.{u} (.decl τ :: Γ)) (hΔ : WfCtx.{u} (Δ ++ Γ)) :
    WfCtx.{u} (shiftCtx 1 0 Δ ++ .decl τ :: Γ) := by
  obtain ⟨k₀, hk₀⟩ := hΓ; obtain ⟨k, hk⟩ := hΔ
  exact ⟨k₀ + k, (wfAt_weaken_decl hk₀ k Δ).1 hk⟩

/-- Expression weakening by inserting `.decl τ` beneath an arbitrary prefix `Δ`. -/
theorem wfExpr_weaken_mid_decl {Δ Γ : Ctx} {τ e : Expr}
    (hΓ : WfCtx.{u} (.decl τ :: Γ)) (he : WfExpr.{u} (Δ ++ Γ) e) :
    WfExpr.{u} (shiftCtx 1 0 Δ ++ .decl τ :: Γ) (shift 1 (numVars Δ) e) := by
  obtain ⟨k₀, hk₀⟩ := hΓ; obtain ⟨k, hk⟩ := he
  exact ⟨k₀ + k, (wfAt_weaken_decl hk₀ k Δ).2 e hk⟩

/-- Typing weakening by inserting `.decl τ` beneath an arbitrary prefix `Δ`. -/
theorem hasType_weaken_mid_decl {Δ Γ : Ctx} {τ e σ : Expr}
    (hΓ : WfCtx.{u} (.decl τ :: Γ)) (he : HasType.{u} (Δ ++ Γ) e σ) :
    HasType.{u} (shiftCtx 1 0 Δ ++ .decl τ :: Γ)
      (shift 1 (numVars Δ) e) (shift 1 (numVars Δ) σ) :=
  ⟨wfCtx_weaken_mid_decl hΓ he.1, wfExpr_weaken_mid_decl hΓ he.2.1,
    wfExpr_weaken_mid_decl hΓ he.2.2.1, fun ρ hρ ↦ by
      simp only [evalElem_eq_toElem, eval_shift_one_eq_dropAt]
      exact he.2.2.2 _ (sat_shiftCtx_decl_imp τ Δ Γ ρ hρ)⟩

/-- Class weakening by inserting `.decl τ` beneath an arbitrary prefix `Δ`. -/
theorem isClass_weaken_mid_decl {Δ Γ : Ctx} {τ σ : Expr}
    (hΓ : WfCtx.{u} (.decl τ :: Γ)) (hσ : IsClass.{u} (Δ ++ Γ) σ) :
    IsClass.{u} (shiftCtx 1 0 Δ ++ .decl τ :: Γ) (shift 1 (numVars Δ) σ) :=
  ⟨wfCtx_weaken_mid_decl hΓ hσ.1, wfExpr_weaken_mid_decl hΓ hσ.2.1,
    by rw [isClassShape_shift]; exact hσ.2.2⟩

/-- Type weakening by inserting `.decl τ` beneath an arbitrary prefix `Δ`. -/
theorem isType_weaken_mid_decl {Δ Γ : Ctx} {τ σ : Expr}
    (hΓ : WfCtx.{u} (.decl τ :: Γ)) (hσ : IsType.{u} (Δ ++ Γ) σ) :
    IsType.{u} (shiftCtx 1 0 Δ ++ .decl τ :: Γ) (shift 1 (numVars Δ) σ) :=
  hσ.imp (hasType_weaken_mid_decl hΓ) (isClass_weaken_mid_decl hΓ)

/-- Context weakening by inserting `.assume φ` beneath an arbitrary prefix `Δ`. -/
theorem wfCtx_weaken_mid_assume {Δ Γ : Ctx} {φ : Expr}
    (hΓ : WfCtx.{u} (.assume φ :: Γ)) (hΔ : WfCtx.{u} (Δ ++ Γ)) :
    WfCtx.{u} (Δ ++ .assume φ :: Γ) := by
  obtain ⟨k₀, hk₀⟩ := hΓ; obtain ⟨k, hk⟩ := hΔ
  exact ⟨k₀ + k, (wfAt_weaken_assume hk₀ k Δ).1 hk⟩

/-- Expression weakening by inserting `.assume φ` beneath an arbitrary prefix `Δ`. -/
theorem wfExpr_weaken_mid_assume {Δ Γ : Ctx} {φ e : Expr}
    (hΓ : WfCtx.{u} (.assume φ :: Γ)) (he : WfExpr.{u} (Δ ++ Γ) e) :
    WfExpr.{u} (Δ ++ .assume φ :: Γ) e := by
  obtain ⟨k₀, hk₀⟩ := hΓ; obtain ⟨k, hk⟩ := he
  exact ⟨k₀ + k, (wfAt_weaken_assume hk₀ k Δ).2 e hk⟩

/-- Typing weakening by inserting `.assume φ` beneath an arbitrary prefix `Δ`. -/
theorem hasType_weaken_mid_assume {Δ Γ : Ctx} {φ e σ : Expr}
    (hΓ : WfCtx.{u} (.assume φ :: Γ)) (he : HasType.{u} (Δ ++ Γ) e σ) :
    HasType.{u} (Δ ++ .assume φ :: Γ) e σ :=
  ⟨wfCtx_weaken_mid_assume hΓ he.1, wfExpr_weaken_mid_assume hΓ he.2.1,
    wfExpr_weaken_mid_assume hΓ he.2.2.1,
    fun ρ hρ ↦ he.2.2.2 ρ (sat_append_assume_imp φ Δ Γ ρ hρ)⟩

/-- Expression weakening across a single variable declaration `.decl σ :: Γ`. -/
theorem wfExpr_weaken_decl {Γ : Ctx} {σ e : Expr}
    (hΓ : WfCtx.{u} (.decl σ :: Γ)) (he : WfExpr.{u} Γ e) :
    WfExpr.{u} (.decl σ :: Γ) (shift 1 0 e) := by
  obtain ⟨k₀, hk₀⟩ := hΓ; obtain ⟨k, hk⟩ := he
  exact ⟨k₀ + k, (wfAt_weaken_decl hk₀ k []).2 e hk⟩

/-- Expression weakening across a single Boolean assumption `.assume φ :: Γ`. -/
theorem wfExpr_weaken_assume {Γ : Ctx} {φ e : Expr}
    (hΓ : WfCtx.{u} (.assume φ :: Γ)) (he : WfExpr.{u} Γ e) :
    WfExpr.{u} (.assume φ :: Γ) e := by
  obtain ⟨k₀, hk₀⟩ := hΓ; obtain ⟨k, hk⟩ := he
  exact ⟨k₀ + k, (wfAt_weaken_assume hk₀ k []).2 e hk⟩

/-- Typing weakening across a single variable declaration `.decl τ :: Γ`. -/
theorem hasType_weaken_decl {Γ : Ctx} {τ e σ : Expr}
    (hΓ : WfCtx.{u} (.decl τ :: Γ)) (he : HasType.{u} Γ e σ) :
    HasType.{u} (.decl τ :: Γ) (shift 1 0 e) (shift 1 0 σ) :=
  ⟨hΓ, wfExpr_weaken_decl hΓ he.2.1, wfExpr_weaken_decl hΓ he.2.2.1, fun ρ hρ ↦ by
    simp only [evalElem_eq_toElem, eval_shift_one_eq_dropAt]
    have ht : Env.dropAt 0 ρ = ρ.tail := by funext i; simp [Env.dropAt, Env.tail_at]
    rw [ht]; exact he.2.2.2 ρ.tail hρ.1⟩

/-- Typing weakening across a single Boolean assumption `.assume φ :: Γ`. -/
theorem hasType_weaken_assume {Γ : Ctx} {φ e σ : Expr}
    (hΓ : WfCtx.{u} (.assume φ :: Γ)) (he : HasType.{u} Γ e σ) :
    HasType.{u} (.assume φ :: Γ) e σ :=
  ⟨hΓ, wfExpr_weaken_assume hΓ he.2.1, wfExpr_weaken_assume hΓ he.2.2.1,
    fun ρ hρ ↦ he.2.2.2 ρ hρ.1⟩

/-- Class weakening across a single variable declaration `.decl τ :: Γ`. -/
theorem isClass_weaken_decl {Γ : Ctx} {τ σ : Expr}
    (hΓ : WfCtx.{u} (.decl τ :: Γ)) (hσ : IsClass.{u} Γ σ) :
    IsClass.{u} (.decl τ :: Γ) (shift 1 0 σ) :=
  ⟨hΓ, wfExpr_weaken_decl hΓ hσ.2.1, by rw [isClassShape_shift]; exact hσ.2.2⟩

/-- Class weakening across a single Boolean assumption `.assume φ :: Γ`. -/
theorem isClass_weaken_assume {Γ : Ctx} {φ σ : Expr}
    (hΓ : WfCtx.{u} (.assume φ :: Γ)) (hσ : IsClass.{u} Γ σ) :
    IsClass.{u} (.assume φ :: Γ) σ :=
  ⟨hΓ, wfExpr_weaken_assume hΓ hσ.2.1, hσ.2.2⟩

/-- Type weakening across a single variable declaration `.decl τ :: Γ`. -/
theorem isType_weaken_decl {Γ : Ctx} {τ σ : Expr}
    (hΓ : WfCtx.{u} (.decl τ :: Γ)) (hσ : IsType.{u} Γ σ) :
    IsType.{u} (.decl τ :: Γ) (shift 1 0 σ) :=
  hσ.imp (hasType_weaken_decl hΓ) (isClass_weaken_decl hΓ)

/-- Type weakening across a single Boolean assumption `.assume φ :: Γ`. -/
theorem isType_weaken_assume {Γ : Ctx} {φ σ : Expr}
    (hΓ : WfCtx.{u} (.assume φ :: Γ)) (hσ : IsType.{u} Γ σ) :
    IsType.{u} (.assume φ :: Γ) σ :=
  hσ.imp (hasType_weaken_assume hΓ) (isClass_weaken_assume hΓ)

/-- `Sat (Δ ++ Γ) ρ` implies `Sat Γ (fun j ↦ ρ (numVars Δ + j))`. -/
theorem sat_append_right : ∀ {Δ Γ : Ctx} {ρ : Env.{u}},
    Sat (Δ ++ Γ) ρ → Sat Γ (fun j ↦ ρ (numVars Δ + j))
  | [], _, _, h => by simpa [numVars] using h
  | .decl _ :: Δ, _, _, ⟨h1, _⟩ => by
      have ih := sat_append_right (Δ := Δ) h1
      simpa [Env.tail_at, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih
  | .assume _ :: Δ, _, _, ⟨h1, _⟩ => sat_append_right (Δ := Δ) h1

/-- Shifting by `d₁` then `d₂` at cutoff `0` equals shifting by `d₂ + d₁`. -/
theorem shift_add_zero (d₁ d₂ : ℕ) (e : Expr) :
    shift d₂ 0 (shift d₁ 0 e) = shift (d₂ + d₁) 0 e := by
  have aux : ∀ (c : ℕ) (e : Expr), shift d₂ c (shift d₁ c e) = shift (d₂ + d₁) c e := by
    intro c e; induction e generalizing c with
    | var i =>
      by_cases h : c ≤ i
      · have h' : c ≤ i + d₁ := by omega
        simp [h, h']; omega
      · simp [h]
    | setType | boolType | boolLit _ => rfl
    | sigma _ _ iha ihb | pi _ _ iha ihb | lam _ _ iha ihb | sub _ _ iha ihb
    | forallE _ _ iha ihb | existsE _ _ iha ihb | theE _ _ iha ihb =>
      simp [iha c, ihb (c + 1)]
    | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
    | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
      simp [iha c, ihb c]
    | fst _ ihe | snd _ ihe | notE _ ihe => simp [ihe c]
    | isoEq _ _ _ iha ihb ihc => simp [iha c, ihb c, ihc c]
  exact aux 0 e

/-- General expression weakening across an arbitrary well-formed context extension `Δ ++ Γ`. -/
theorem wfExpr_weaken_append : ∀ {Δ Γ : Ctx} {e : Expr},
    WfCtx.{u} (Δ ++ Γ) → WfExpr.{u} Γ e → WfExpr.{u} (Δ ++ Γ) (shift (numVars Δ) 0 e)
  | [], _, _, _, he => by simpa [numVars, shift_zero] using he
  | .decl _ :: Δ, _, _, hctx, he => by
      have ih := wfExpr_weaken_append (Δ := Δ) (wfCtx_tail hctx) he
      have hw := wfExpr_weaken_decl hctx ih
      simpa [shift_add_zero, Nat.add_comm] using hw
  | .assume _ :: Δ, _, _, hctx, he =>
      wfExpr_weaken_assume hctx (wfExpr_weaken_append (Δ := Δ) (wfCtx_tail hctx) he)

/-- General typing weakening across an arbitrary well-formed context extension `Δ ++ Γ`. -/
theorem hasType_weaken_append {Δ Γ : Ctx} {e σ : Expr}
    (hctx : WfCtx.{u} (Δ ++ Γ)) (he : HasType.{u} Γ e σ) :
    HasType.{u} (Δ ++ Γ) (shift (numVars Δ) 0 e) (shift (numVars Δ) 0 σ) :=
  ⟨hctx, wfExpr_weaken_append hctx he.2.1, wfExpr_weaken_append hctx he.2.2.1, fun ρ hρ ↦ by
    have hρ' := sat_append_right hρ
    rw [evalElem_eq_toElem, eval_shift_add_eq (numVars Δ) ρ (fun j ↦ ρ (numVars Δ +
      j)) e (fun _ ↦ rfl), eval_shift_add_eq (numVars Δ) ρ (fun j ↦ ρ (numVars Δ +
        j)) σ (fun _ ↦ rfl)]
    exact he.2.2.2 _ hρ'⟩

/-- General class weakening across an arbitrary well-formed context extension `Δ ++ Γ`. -/
theorem isClass_weaken_append {Δ Γ : Ctx} {σ : Expr}
    (hctx : WfCtx.{u} (Δ ++ Γ)) (hσ : IsClass.{u} Γ σ) :
    IsClass.{u} (Δ ++ Γ) (shift (numVars Δ) 0 σ) :=
  ⟨hctx, wfExpr_weaken_append hctx hσ.2.1, by rw [isClassShape_shift]; exact hσ.2.2⟩

/-- General type weakening across an arbitrary well-formed context extension `Δ ++ Γ`. -/
theorem isType_weaken_append {Δ Γ : Ctx} {σ : Expr}
    (hctx : WfCtx.{u} (Δ ++ Γ)) (hσ : IsType.{u} Γ σ) :
    IsType.{u} (Δ ++ Γ) (shift (numVars Δ) 0 σ) :=
  hσ.imp (hasType_weaken_append hctx) (isClass_weaken_append hctx)

/-- Variable `0` has its shifted declared type in `.decl σ :: Γ`. -/
theorem hasType_var_zero {Γ : Ctx} {σ : Expr} (hσ : IsType.{u} Γ σ) :
    HasType.{u} (.decl σ :: Γ) (.var 0) (shift 1 0 σ) := by
  have hctx := wfCtx_cons_decl hσ
  have hσw : WfExpr.{u} Γ σ := by rcases hσ with h | h <;> exact h.2.1
  refine ⟨hctx, wfExpr_var hctx rfl, wfExpr_weaken_decl hctx hσw, fun ρ hρ ↦ ?_⟩
  rw [eval_shift_one_eq_dropAt]
  have ht : Env.dropAt 0 ρ = ρ.tail := by funext i; simp [Env.dropAt, Env.tail_at]
  rw [ht]; simpa using hρ.2

/-- Every declared variable in a well-formed context has a well-formed type. -/
theorem isType_of_lookupVar : ∀ {Γ : Ctx} {i : ℕ} {σ : Expr},
    WfCtx.{u} Γ → lookupVar Γ i = some σ → IsType.{u} Γ σ
  | [], _, _, _, hl => by simp [lookupVar] at hl
  | .decl τ :: Γ, 0, σ, hctx, hl => by
      simp only [lookupVar, Option.some.injEq] at hl; subst hl
      exact isType_weaken_decl hctx ((wf_iff_wfStep (.ctx (.decl τ :: Γ))).mp hctx)
  | .decl _ :: _, _ + 1, _, hctx, hl => by
      simp only [lookupVar, Option.map_eq_some_iff] at hl
      obtain ⟨_, hl₀, rfl⟩ := hl
      exact isType_weaken_decl hctx (isType_of_lookupVar (wfCtx_tail hctx) hl₀)
  | .assume _ :: _, _, _, hctx, hl =>
      isType_weaken_assume hctx (isType_of_lookupVar (wfCtx_tail hctx) hl)

/-- Every bound variable `lookupVar Γ i = some σ` satisfies `Γ ⊨ .var i : σ`. -/
theorem hasType_var_of_lookupVar : ∀ {Γ : Ctx} {i : ℕ} {σ : Expr},
    WfCtx.{u} Γ → lookupVar Γ i = some σ → HasType.{u} Γ (.var i) σ
  | [], _, _, _, hl => by simp [lookupVar] at hl
  | .decl τ :: Γ, 0, σ, hctx, hl => by
      simp only [lookupVar, Option.some.injEq] at hl; subst hl
      exact hasType_var_zero ((wf_iff_wfStep (.ctx (.decl τ :: Γ))).mp hctx)
  | .decl _ :: _, _ + 1, _, hctx, hl => by
      simp only [lookupVar, Option.map_eq_some_iff] at hl
      obtain ⟨_, hl₀, rfl⟩ := hl
      simpa using
        hasType_weaken_decl hctx (hasType_var_of_lookupVar (wfCtx_tail hctx) hl₀)
  | .assume _ :: _, _, _, hctx, hl =>
      hasType_weaken_assume hctx (hasType_var_of_lookupVar (wfCtx_tail hctx) hl)

/-- Sort paths shift under arbitrary context extensions `Δ ++ Γ`. -/
theorem isSortPath_weaken_append : ∀ {Δ Γ : Ctx} {i : ℕ} {p : List Bool},
    IsSortPath Γ i p → IsSortPath (Δ ++ Γ) (numVars Δ + i) p
  | [], _, _, _, hp => by simpa [numVars] using hp
  | .decl _ :: Δ, _, _, _, hp => by
      have ih := isSortPath_weaken_append (Δ := Δ) hp
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        isSortPath_decl_succ ih
  | .assume _ :: Δ, _, _, _, hp => isSortPath_assume (isSortPath_weaken_append (Δ := Δ) hp)

end ContextWeakening

section SyntacticSubstitution

/-- Commutation of `psubst (substAt d u)` with `subst0`. -/
theorem psubst_substAt_subst0 (d : ℕ) (u a τ : Expr) :
    psubst (substAt d u) (subst0 a τ) =
      subst0 (psubst (substAt d u) a) (psubst (substAt (d + 1) u) τ) := by
  rw [subst0_eq_psubst, subst0_eq_psubst]
  rw [psubst_comp, psubst_comp]
  congr 1; funext i; cases i with
  | zero => simp [substAt_at]
  | succ i =>
    by_cases h1 : i < d
    · have h1' : i + 1 < d + 1 := Nat.succ_lt_succ h1
      simp [substAt_at, h1, h1']
    · by_cases h2 : i = d
      · subst h2
        have hsh : shift (i + 1) 0 u = shift 1 0 (shift i 0 u) := by
          rw [shift_add_zero, Nat.add_comm]
        simp [substAt_at, ↓reduceIte, hsh, psubst_shift_one]
      · have h1' : ¬ i + 1 < d + 1 := by omega
        cases i with
        | zero => omega
        | succ j => simp [substAt_at, h1, h2, h1']

/-- Any substitution preserves `isClassShape σ = true`. -/
theorem isClassShape_psubst_of_true (sub : ℕ → Expr) {σ : Expr}
    (h : isClassShape σ = true) : isClassShape (psubst sub σ) = true := by
  induction σ generalizing sub with
  | setType => rfl
  | sub τ _ ihτ _ => exact ihτ sub h
  | sigma τ γ ihτ ihγ =>
    simp only [isClassShape_sigma, Bool.or_eq_true] at h
    simpa [Bool.or_eq_true] using h.imp (ihτ sub) (ihγ (liftSub sub))
  | _ => cases h

/-- Substitutes `u` into the context suffix `Δ` sitting above `.decl σ₀ :: Γ`. -/
@[expose, simp] def substCtx (u : Expr) : Ctx → Ctx
  | [] => []
  | .decl τ :: Δ => .decl (psubst (substAt (numVars Δ) u) τ) :: substCtx u Δ
  | .assume φ :: Δ => .assume (psubst (substAt (numVars Δ) u) φ) :: substCtx u Δ

/-- `substCtx` preserves the number of variable declarations. -/
@[simp] theorem numVars_substCtx (u : Expr) : ∀ Δ : Ctx, numVars (substCtx u Δ) = numVars Δ
  | [] => rfl
  | .decl _ :: Δ => congrArg Nat.succ (numVars_substCtx u Δ)
  | .assume _ :: Δ => numVars_substCtx u Δ

/-- `shiftCtx` on the empty context. -/
theorem shiftCtx_nil (d c : ℕ) : shiftCtx d c [] = [] := rfl

/-- `shiftCtx` on a `.decl` entry. -/
theorem shiftCtx_cons_decl (d c : ℕ) (σ : Expr) (Δ : Ctx) :
    shiftCtx d c (.decl σ :: Δ) = .decl (shift d (c + numVars Δ) σ) :: shiftCtx d c Δ := rfl

/-- `substCtx` on the empty context. -/
theorem substCtx_nil (u : Expr) : substCtx u [] = [] := rfl

/-- `substCtx` on a `.decl` entry. -/
theorem substCtx_cons_decl (u σ : Expr) (Δ : Ctx) :
    substCtx u (.decl σ :: Δ) = .decl (psubst (substAt (numVars Δ) u) σ) :: substCtx u Δ := rfl

private lemma lookupVar_append_decl_eq (σ₀ : Expr) :
    ∀ (Δ Γ : Ctx), lookupVar (Δ ++ .decl σ₀ :: Γ) (numVars Δ) =
      some (shift (numVars Δ + 1) 0 σ₀)
  | [], _ => by simp [numVars, lookupVar]
  | .decl _ :: Δ, Γ => by
      rw [numVars, List.cons_append, lookupVar, lookupVar_append_decl_eq σ₀ Δ Γ]
      simp [shift_add_zero, Nat.add_comm]
  | .assume _ :: Δ, Γ => lookupVar_append_decl_eq σ₀ Δ Γ

private lemma lookupVar_substCtx_isSome (u σ₀ : Expr) :
    ∀ (Δ Γ : Ctx) (i : ℕ), i ≠ numVars Δ →
    (lookupVar (Δ ++ .decl σ₀ :: Γ) i).isSome = true →
    (lookupVar (substCtx u Δ ++ Γ) (if i < numVars Δ then i else i - 1)).isSome = true
  | [], _, i, hne, hl => by
      cases i with
      | zero => exact absurd rfl hne
      | succ i =>
        simp only [substCtx, numVars, List.nil_append, Nat.not_lt_zero, ↓reduceIte,
          Nat.add_sub_cancel]
        simp only [List.nil_append, lookupVar, Option.isSome_map] at hl
        exact hl
  | .decl _ :: Δ, Γ, i, hne, hl => by
      cases i with
      | zero => simp [substCtx, numVars, lookupVar]
      | succ i =>
        simp only [numVars] at hne ⊢
        have hne' : i ≠ numVars Δ := by omega
        simp only [List.cons_append, lookupVar_cons_decl_succ, Option.isSome_map] at hl
        have ih := lookupVar_substCtx_isSome u σ₀ Δ Γ i hne' hl
        by_cases hlt : i < numVars Δ
        · have hlt' : i + 1 < numVars Δ + 1 := Nat.succ_lt_succ hlt
          simp only [hlt, ↓reduceIte] at ih
          simpa [hlt', ↓reduceIte, substCtx, List.cons_append, Option.isSome_map] using ih
        · have hlt' : ¬ i + 1 < numVars Δ + 1 := by omega
          simp only [hlt, ↓reduceIte] at ih
          cases i with
          | zero => omega
          | succ j =>
            simpa [hlt', ↓reduceIte, substCtx, List.cons_append, Option.isSome_map] using ih
  | .assume _ :: Δ, Γ, i, hne, hl => lookupVar_substCtx_isSome u σ₀ Δ Γ i hne hl

private lemma isSortPath_append_decl_self {Γ : Ctx} {σ₀ : Expr} (Δ : Ctx) {p : List Bool}
    (hp : IsSortPath (Δ ++ .decl σ₀ :: Γ) (numVars Δ) p) :
    ∃ τ₀, walkClassType p σ₀ = some τ₀ ∧ stripSub τ₀ = .setType := by
  obtain ⟨_, τ₁, hl, hw, hs⟩ := hp
  rw [lookupVar_append_decl_eq] at hl
  simp only [Option.some.injEq] at hl; subst hl
  rw [walkClassType_shift] at hw
  cases h : walkClassType p σ₀ with
  | none => rw [h] at hw; cases hw
  | some τ₀ =>
    rw [h, Option.map_some, Option.some.injEq] at hw; subst hw
    rw [stripSub_shift] at hs
    have hs₀ : stripSub τ₀ = .setType := by
      cases h' : stripSub τ₀ with
      | setType => rfl
      | _ => rw [h'] at hs; cases hs
    exact ⟨τ₀, rfl, hs₀⟩

private lemma wf_substCtx_consistent {Γ : Ctx} {σ₀ u : Expr}
    (hu : HasType.{u} Γ u σ₀) (hnc_u : isClassShape u = false)
    (hSortU : ∀ p τ₀, walkClassType p σ₀ = some τ₀ → stripSub τ₀ = .setType →
      GoodSet.{u} Γ (applyProjPath p u)) :
    ∀ (k : ℕ) (Δ : Ctx),
    (WfAt.{u} k (.ctx (Δ ++ .decl σ₀ :: Γ)) →
      WfCtx.{u} (substCtx u Δ ++ Γ) ∧
      ∀ ρ : Env.{u}, Sat (substCtx u Δ ++ Γ) ρ →
        Sat (Δ ++ .decl σ₀ :: Γ)
          (Env.insertAt (numVars Δ) (evalElem (fun j ↦ ρ (numVars Δ + j)) u) ρ)) ∧
    (∀ e, WfAt.{u} k (.expr (Δ ++ .decl σ₀ :: Γ) e) →
      WfExpr.{u} (substCtx u Δ ++ Γ) (psubst (substAt (numVars Δ) u) e) ∧
      ∀ ρ : Env.{u}, Sat (substCtx u Δ ++ Γ) ρ →
        eval ρ (psubst (substAt (numVars Δ) u) e) =
          eval (Env.insertAt (numVars Δ) (evalElem (fun j ↦ ρ (numVars Δ + j)) u) ρ) e) := by
  intro k; induction k with
  | zero => intro Δ; exact ⟨fun h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  | succ k ih =>
    have ihHT : ∀ Δ e σ, HasTypeFrom.{u} (WfAt.{u} k) (Δ ++ .decl σ₀ :: Γ) e σ →
        HasType.{u} (substCtx u Δ ++ Γ)
          (psubst (substAt (numVars Δ) u) e) (psubst (substAt (numVars Δ) u) σ) := by
      rintro Δ e σ ⟨h1, h2, h3, h4⟩
      have hc := (ih Δ).1 h1; have he := (ih Δ).2 e h2; have hs := (ih Δ).2 σ h3
      refine ⟨hc.1, he.1, hs.1, fun ρ hρ ↦ ?_⟩
      simp only [evalElem_eq_toElem, he.2 ρ hρ, hs.2 ρ hρ]; exact h4 _ (hc.2 ρ hρ)
    have ihIC : ∀ Δ σ, IsClassFrom (WfAt.{u} k) (Δ ++ .decl σ₀ :: Γ) σ →
        IsClass.{u} (substCtx u Δ ++ Γ) (psubst (substAt (numVars Δ) u) σ) :=
      fun Δ σ ⟨h1, h2, h3⟩ ↦ ⟨((ih Δ).1 h1).1, ((ih Δ).2 σ h2).1,
        by rw [isClassShape_psubst (isClassShape_substAt hnc_u)]; exact h3⟩
    have ihIT : ∀ Δ σ, IsTypeFrom.{u} (WfAt.{u} k) (Δ ++ .decl σ₀ :: Γ) σ →
        IsType.{u} (substCtx u Δ ++ Γ) (psubst (substAt (numVars Δ) u) σ) :=
      fun Δ σ h ↦ h.imp (ihHT Δ σ .setType) (ihIC Δ σ)
    have hctx_step : ∀ Δ, WfAt.{u} (k + 1) (.ctx (Δ ++ .decl σ₀ :: Γ)) →
        WfCtx.{u} (substCtx u Δ ++ Γ) ∧
        ∀ ρ : Env.{u}, Sat (substCtx u Δ ++ Γ) ρ →
          Sat (Δ ++ .decl σ₀ :: Γ)
            (Env.insertAt (numVars Δ) (evalElem (fun j ↦ ρ (numVars Δ + j)) u) ρ) := by
      intro Δ hctx
      cases Δ with
      | nil =>
        refine ⟨hu.1, fun ρ hρ ↦ ?_⟩
        simpa [Env.insertAt_zero] using sat_cons_decl.mpr ⟨hρ, hu.2.2.2 ρ hρ⟩
      | cons entry Δ =>
        cases entry with
        | decl τ =>
          have hτ : IsTypeFrom.{u} (WfAt.{u} k) (Δ ++ .decl σ₀ :: Γ) τ := hctx
          have hΔw : WfAt.{u} k (.ctx (Δ ++ .decl σ₀ :: Γ)) := by
            rcases hτ with h | h <;> exact h.1
          have hτw : WfAt.{u} k (.expr (Δ ++ .decl σ₀ :: Γ) τ) := by
            rcases hτ with h | h <;> exact h.2.1
          refine ⟨wfCtx_cons_decl (ihIT Δ τ hτ), fun ρ hρ ↦ ?_⟩
          have hsatΔ := ((ih Δ).1 hΔw).2 ρ.tail hρ.1
          have htail : (fun j ↦ ρ (numVars Δ + 1 + j)) = (fun j ↦ ρ.tail (numVars Δ + j)) := by
            funext j; simp only [Env.tail_at]; congr 1; omega
          have heq_ins : Env.insertAt (numVars Δ + 1)
              (evalElem (fun j ↦ ρ (numVars Δ + 1 + j)) u) ρ =
              Env.cons (ρ 0) (Env.insertAt (numVars Δ)
                (evalElem (fun j ↦ ρ.tail (numVars Δ + j)) u) ρ.tail) := by
            rw [htail, Env.cons_insertAt]; funext j; cases j with
            | zero => simp [Env.insertAt_at]
            | succ n =>
              have hcons0 : Env.cons (ρ 0) ρ.tail n = ρ n := by cases n <;> rfl
              by_cases h1 : n < numVars Δ
              · simp [Env.insertAt_at, Env.tail_at, h1]
              · by_cases h2 : n = numVars Δ
                · subst h2; simp [Env.insertAt_at]
                · simp [Env.insertAt_at, h1, h2, hcons0]
          rw [numVars_cons_decl, heq_ins]
          refine sat_cons_decl.mpr ⟨hsatΔ, ?_⟩
          rw [← ((ih Δ).2 τ hτw).2 ρ.tail hρ.1]; exact hρ.2
        | assume φ =>
          have hφ : HasTypeFrom.{u} (WfAt.{u} k) (Δ ++ .decl σ₀ :: Γ) φ .boolType := hctx
          refine ⟨wfCtx_cons_assume (ihHT Δ φ .boolType hφ), fun ρ hρ ↦ ?_⟩
          have hsatΔ := ((ih Δ).1 hφ.1).2 ρ hρ.1
          rw [List.cons_append, sat_cons_assume, numVars_cons_assume]
          refine ⟨hsatΔ, ?_⟩
          rw [← ((ih Δ).2 φ hφ.2.1).2 ρ hρ.1]; exact hρ.2
    intro Δ; refine ⟨hctx_step Δ, fun e he ↦ ?_⟩
    have hsat_ev : ∀ ρ : Env.{u}, Sat (substCtx u Δ ++ Γ) ρ →
        eval ρ (psubst (substAt (numVars Δ) u) e) =
          eval (Env.insertAt (numVars Δ) (evalElem (fun j ↦ ρ (numVars Δ + j)) u) ρ) e := by
      intro ρ hρ
      have hsat := (hctx_step Δ (wfAt_ctx_of_expr he)).2 ρ hρ
      have hρ₀ : Sat Γ (fun j ↦ ρ (numVars Δ + j)) := by
        have := sat_append_right hρ; rwa [numVars_substCtx] at this
      exact (paramAt (k + 1)).substEval (σ := σ₀) he hρ₀ hsat (fun _ ↦ rfl) hnc_u hSortU
        (fun _ hp ↦ isSortPath_append_decl_self Δ hp)
    refine ⟨?_, hsat_ev⟩
    cases e with
    | var i =>
      have hctx := ((ih Δ).1 he.1).1
      change WfExpr.{u} _ (substAt (numVars Δ) u i)
      rw [substAt_at]
      by_cases h1 : i < numVars Δ
      · simp only [h1, ↓reduceIte]
        have hl := lookupVar_substCtx_isSome u σ₀ Δ Γ i (by omega) he.2
        simp only [h1, ↓reduceIte] at hl; exact wfExpr_var hctx hl
      · by_cases h2 : i = numVars Δ
        · subst h2; simp only [lt_irrefl, ↓reduceIte]
          simpa [numVars_substCtx] using wfExpr_weaken_append (Δ := substCtx u Δ) hctx hu.2.1
        · simp only [h1, h2, ↓reduceIte]
          have hl := lookupVar_substCtx_isSome u σ₀ Δ Γ i h2 he.2
          simp only [h1, ↓reduceIte] at hl; exact wfExpr_var hctx hl
    | setType => exact wfExpr_setType ((ih Δ).1 he).1
    | boolType => exact wfExpr_boolType ((ih Δ).1 he).1
    | boolLit b => exact (hasType_boolLit ((ih Δ).1 he).1 b).2.1
    | sigma τ γ =>
      have hγ := ihIT (.decl τ :: Δ) γ he.2
      simp only [substCtx, List.cons_append, numVars_cons_decl] at hγ
      rw [psubst_sigma, liftSub_substAt]; exact wfExpr_sigma (ihIT Δ τ he.1) hγ
    | pair a b =>
      obtain ⟨σ, τ, h1, h2, h3, h4⟩ := he
      have h2' := ihIT (.decl σ :: Δ) τ h2
      simp only [substCtx, List.cons_append, numVars_cons_decl] at h2'
      have h4' := ihHT Δ b (subst0 a τ) h4
      rw [psubst_substAt_subst0] at h4'
      exact (hasType_pair (ihIT Δ σ h1) h2' (ihHT Δ a σ h3) h4').2.1
    | fst r =>
      obtain ⟨σ, τ, h1, h2, h3⟩ := he
      have h2' := ihIT (.decl σ :: Δ) τ h2
      simp only [substCtx, List.cons_append, numVars_cons_decl] at h2'
      have h3' := ihHT Δ r (.sigma σ τ) h3
      rw [psubst_sigma, liftSub_substAt] at h3'
      exact (hasType_fst (ihIT Δ σ h1) h2' h3').2.1
    | snd r =>
      obtain ⟨σ, τ, h1, h2, h3⟩ := he
      have h2' := ihIT (.decl σ :: Δ) τ h2
      simp only [substCtx, List.cons_append, numVars_cons_decl] at h2'
      have h3' := ihHT Δ r (.sigma σ τ) h3
      rw [psubst_sigma, liftSub_substAt] at h3'
      exact (wf_iff_wfStep _).mpr ⟨_, _, ihIT Δ σ h1, h2', h3'⟩
    | pi v w =>
      have hw := ihHT (.decl v :: Δ) w .setType he.2
      simp only [substCtx, List.cons_append, numVars_cons_decl] at hw
      rw [psubst_pi, liftSub_substAt]; exact (hasType_pi (ihHT Δ v .setType he.1) hw).2.1
    | lam s body =>
      obtain ⟨u', h1, h2, h3⟩ := he
      have h2' := ihHT (.decl s :: Δ) u' .setType h2
      have h3' := ihHT (.decl s :: Δ) body u' h3
      simp only [substCtx, List.cons_append, numVars_cons_decl] at h2' h3'
      rw [psubst_lam, liftSub_substAt]; exact (hasType_lam (ihHT Δ s .setType h1) h2' h3').2.1
    | app f a =>
      obtain ⟨s, u', h1, h2, h3, h4⟩ := he
      have h2' := ihHT (.decl s :: Δ) u' .setType h2
      simp only [substCtx, List.cons_append, numVars_cons_decl] at h2'
      have h3' := ihHT Δ f (.pi s u') h3
      rw [psubst_pi, liftSub_substAt] at h3'
      exact (wf_iff_wfStep _).mpr ⟨_, _, ihHT Δ s .setType h1, h2', h3', ihHT Δ a s h4⟩
    | sub τ φ =>
      have hφ := ihHT (.decl τ :: Δ) φ .boolType he.2
      simp only [substCtx, List.cons_append, numVars_cons_decl] at hφ
      rw [psubst_sub, liftSub_substAt]; exact wfExpr_sub (ihIT Δ τ he.1) hφ
    | eq a b =>
      obtain ⟨s, h1, h2, h3⟩ := he
      exact (hasType_eq (ihHT Δ s .setType h1) (ihHT Δ a s h2) (ihHT Δ b s h3)).2.1
    | isoEq τ n m =>
      exact (hasType_isoEq (ihIC Δ τ he.1) (ihHT Δ n τ he.2.1) (ihHT Δ m τ he.2.2)).2.1
    | forallE τ φ =>
      have hφ := ihHT (.decl τ :: Δ) φ .boolType he.2
      simp only [substCtx, List.cons_append, numVars_cons_decl] at hφ
      rw [psubst_forallE, liftSub_substAt]; exact (hasType_forallE (ihIT Δ τ he.1) hφ).2.1
    | existsE τ φ =>
      have hφ := ihHT (.decl τ :: Δ) φ .boolType he.2
      simp only [substCtx, List.cons_append, numVars_cons_decl] at hφ
      rw [psubst_existsE, liftSub_substAt]; exact (hasType_existsE (ihIT Δ τ he.1) hφ).2.1
    | notE φ => exact (hasType_notE (ihHT Δ φ .boolType he)).2.1
    | orE φ ψ => exact (hasType_orE (ihHT Δ φ .boolType he.1) (ihHT Δ ψ .boolType he.2)).2.1
    | andE φ ψ => exact (hasType_andE (ihHT Δ φ .boolType he.1) (ihHT Δ ψ .boolType he.2)).2.1
    | impE φ ψ => exact (hasType_impE (ihHT Δ φ .boolType he.1) (ihHT Δ ψ .boolType he.2)).2.1
    | iffE φ ψ => exact (hasType_iffE (ihHT Δ φ .boolType he.1) (ihHT Δ ψ .boolType he.2)).2.1
    | theE s φ =>
      obtain ⟨h1, h2, huniq⟩ := he
      have h2' := ihHT (.decl s :: Δ) φ .boolType h2
      simp only [substCtx, List.cons_append, numVars_cons_decl] at h2'
      rw [psubst_theE, liftSub_substAt]
      refine (hasType_theE (ihHT Δ s .setType h1) h2' fun ρ hρ ↦ ?_).2.1
      have hsat := ((ih Δ).1 h1.1).2 ρ hρ
      have hse := ((ih Δ).2 s h1.2.1).2 ρ hρ
      obtain ⟨a, ⟨ha1, ha2⟩, huq⟩ := huniq _ hsat
      have hφeq : ∀ b, bttMem b (eval ρ (psubst (substAt (numVars Δ) u) s)) →
          eval (Env.cons b ρ) (psubst (substAt (numVars Δ + 1) u) φ) =
            eval (Env.cons b (Env.insertAt (numVars Δ)
              (evalElem (fun j ↦ ρ (numVars Δ + j)) u) ρ)) φ := by
        intro b hb
        have h' := ((ih (.decl s :: Δ)).2 φ h2.2.1).2 (Env.cons b ρ) (sat_cons_decl.mpr ⟨hρ, hb⟩)
        have htail : (fun j ↦ Env.cons b ρ (numVars Δ + 1 + j)) =
            (fun j ↦ ρ (numVars Δ + j)) := by
          funext j; rw [show numVars Δ + 1 + j = (numVars Δ + j) + 1 by omega, Env.cons_succ]
        simpa [htail, Env.cons_insertAt] using h'
      refine ⟨a, ⟨hse.symm ▸ ha1, (hφeq a (hse.symm ▸ ha1)).trans ha2⟩, fun b ⟨hb1, hb2⟩ ↦ ?_⟩
      exact huq b ⟨hse ▸ hb1, (hφeq b hb1).symm.trans hb2⟩

private lemma wf_substCtx_unsat {Γ : Ctx} {σ₀ u : Expr}
    (hu : HasType.{u} Γ u σ₀) (hUnsat : ∀ ρ : Env.{u}, ¬ Sat Γ ρ) :
    ∀ (k : ℕ) (Δ : Ctx),
    (WfAt.{u} k (.ctx (Δ ++ .decl σ₀ :: Γ)) → WfCtx.{u} (substCtx u Δ ++ Γ)) ∧
    (∀ e, WfAt.{u} k (.expr (Δ ++ .decl σ₀ :: Γ) e) →
      WfExpr.{u} (substCtx u Δ ++ Γ) (psubst (substAt (numVars Δ) u) e)) := by
  intro k; induction k with
  | zero => intro Δ; exact ⟨fun h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  | succ k ih =>
    have ihHT : ∀ Δ e σ, HasTypeFrom.{u} (WfAt.{u} k) (Δ ++ .decl σ₀ :: Γ) e σ →
        HasType.{u} (substCtx u Δ ++ Γ)
          (psubst (substAt (numVars Δ) u) e) (psubst (substAt (numVars Δ) u) σ) :=
      fun Δ e σ ⟨h1, h2, h3, _⟩ ↦
        ⟨(ih Δ).1 h1, (ih Δ).2 e h2, (ih Δ).2 σ h3,
          fun _ hρ ↦ False.elim (hUnsat _ (sat_append_right hρ))⟩
    have ihIC : ∀ Δ σ, IsClassFrom (WfAt.{u} k) (Δ ++ .decl σ₀ :: Γ) σ →
        IsClass.{u} (substCtx u Δ ++ Γ) (psubst (substAt (numVars Δ) u) σ) :=
      fun Δ σ ⟨h1, h2, h3⟩ ↦
        ⟨(ih Δ).1 h1, (ih Δ).2 σ h2, isClassShape_psubst_of_true _ h3⟩
    have ihIT : ∀ Δ σ, IsTypeFrom.{u} (WfAt.{u} k) (Δ ++ .decl σ₀ :: Γ) σ →
        IsType.{u} (substCtx u Δ ++ Γ) (psubst (substAt (numVars Δ) u) σ) :=
      fun Δ σ h ↦ h.imp (ihHT Δ σ .setType) (ihIC Δ σ)
    intro Δ; constructor
    · intro hctx
      cases Δ with
      | nil => exact hu.1
      | cons entry Δ =>
        cases entry with
        | decl τ => exact wfCtx_cons_decl (ihIT Δ τ hctx)
        | assume φ => exact wfCtx_cons_assume (ihHT Δ φ .boolType hctx)
    · intro e he
      cases e with
      | var i =>
        have hctx := (ih Δ).1 he.1
        change WfExpr.{u} _ (substAt (numVars Δ) u i)
        rw [substAt_at]
        by_cases h1 : i < numVars Δ
        · simp only [h1, ↓reduceIte]
          have hl := lookupVar_substCtx_isSome u σ₀ Δ Γ i (by omega) he.2
          simp only [h1, ↓reduceIte] at hl; exact wfExpr_var hctx hl
        · by_cases h2 : i = numVars Δ
          · subst h2; simp only [lt_irrefl, ↓reduceIte]
            simpa [numVars_substCtx] using wfExpr_weaken_append (Δ := substCtx u Δ) hctx hu.2.1
          · simp only [h1, h2, ↓reduceIte]
            have hl := lookupVar_substCtx_isSome u σ₀ Δ Γ i h2 he.2
            simp only [h1, ↓reduceIte] at hl; exact wfExpr_var hctx hl
      | setType => exact wfExpr_setType ((ih Δ).1 he)
      | boolType => exact wfExpr_boolType ((ih Δ).1 he)
      | boolLit b => exact (hasType_boolLit ((ih Δ).1 he) b).2.1
      | sigma τ γ =>
        have hγ := ihIT (.decl τ :: Δ) γ he.2
        simp only [substCtx, List.cons_append, numVars_cons_decl] at hγ
        rw [psubst_sigma, liftSub_substAt]; exact wfExpr_sigma (ihIT Δ τ he.1) hγ
      | pair a b =>
        obtain ⟨σ, τ, h1, h2, h3, h4⟩ := he
        have h2' := ihIT (.decl σ :: Δ) τ h2
        simp only [substCtx, List.cons_append, numVars_cons_decl] at h2'
        have h4' := ihHT Δ b (subst0 a τ) h4
        rw [psubst_substAt_subst0] at h4'
        exact (hasType_pair (ihIT Δ σ h1) h2' (ihHT Δ a σ h3) h4').2.1
      | fst r =>
        obtain ⟨σ, τ, h1, h2, h3⟩ := he
        have h2' := ihIT (.decl σ :: Δ) τ h2
        simp only [substCtx, List.cons_append, numVars_cons_decl] at h2'
        have h3' := ihHT Δ r (.sigma σ τ) h3
        rw [psubst_sigma, liftSub_substAt] at h3'
        exact (hasType_fst (ihIT Δ σ h1) h2' h3').2.1
      | snd r =>
        obtain ⟨σ, τ, h1, h2, h3⟩ := he
        have h2' := ihIT (.decl σ :: Δ) τ h2
        simp only [substCtx, List.cons_append, numVars_cons_decl] at h2'
        have h3' := ihHT Δ r (.sigma σ τ) h3
        rw [psubst_sigma, liftSub_substAt] at h3'
        exact (wf_iff_wfStep _).mpr ⟨_, _, ihIT Δ σ h1, h2', h3'⟩
      | pi v w =>
        have hw := ihHT (.decl v :: Δ) w .setType he.2
        simp only [substCtx, List.cons_append, numVars_cons_decl] at hw
        rw [psubst_pi, liftSub_substAt]; exact (hasType_pi (ihHT Δ v .setType he.1) hw).2.1
      | lam s body =>
        obtain ⟨u', h1, h2, h3⟩ := he
        have h2' := ihHT (.decl s :: Δ) u' .setType h2
        have h3' := ihHT (.decl s :: Δ) body u' h3
        simp only [substCtx, List.cons_append, numVars_cons_decl] at h2' h3'
        rw [psubst_lam, liftSub_substAt]; exact (hasType_lam (ihHT Δ s .setType h1) h2' h3').2.1
      | app f a =>
        obtain ⟨s, u', h1, h2, h3, h4⟩ := he
        have h2' := ihHT (.decl s :: Δ) u' .setType h2
        simp only [substCtx, List.cons_append, numVars_cons_decl] at h2'
        have h3' := ihHT Δ f (.pi s u') h3
        rw [psubst_pi, liftSub_substAt] at h3'
        exact (wf_iff_wfStep _).mpr ⟨_, _, ihHT Δ s .setType h1, h2', h3', ihHT Δ a s h4⟩
      | sub τ φ =>
        have hφ := ihHT (.decl τ :: Δ) φ .boolType he.2
        simp only [substCtx, List.cons_append, numVars_cons_decl] at hφ
        rw [psubst_sub, liftSub_substAt]; exact wfExpr_sub (ihIT Δ τ he.1) hφ
      | eq a b =>
        obtain ⟨s, h1, h2, h3⟩ := he
        exact (hasType_eq (ihHT Δ s .setType h1) (ihHT Δ a s h2) (ihHT Δ b s h3)).2.1
      | isoEq τ n m =>
        exact (hasType_isoEq (ihIC Δ τ he.1) (ihHT Δ n τ he.2.1) (ihHT Δ m τ he.2.2)).2.1
      | forallE τ φ =>
        have hφ := ihHT (.decl τ :: Δ) φ .boolType he.2
        simp only [substCtx, List.cons_append, numVars_cons_decl] at hφ
        rw [psubst_forallE, liftSub_substAt]; exact (hasType_forallE (ihIT Δ τ he.1) hφ).2.1
      | existsE τ φ =>
        have hφ := ihHT (.decl τ :: Δ) φ .boolType he.2
        simp only [substCtx, List.cons_append, numVars_cons_decl] at hφ
        rw [psubst_existsE, liftSub_substAt]; exact (hasType_existsE (ihIT Δ τ he.1) hφ).2.1
      | notE φ => exact (hasType_notE (ihHT Δ φ .boolType he)).2.1
      | orE φ ψ => exact (hasType_orE (ihHT Δ φ .boolType he.1) (ihHT Δ ψ .boolType he.2)).2.1
      | andE φ ψ => exact (hasType_andE (ihHT Δ φ .boolType he.1) (ihHT Δ ψ .boolType he.2)).2.1
      | impE φ ψ => exact (hasType_impE (ihHT Δ φ .boolType he.1) (ihHT Δ ψ .boolType he.2)).2.1
      | iffE φ ψ => exact (hasType_iffE (ihHT Δ φ .boolType he.1) (ihHT Δ ψ .boolType he.2)).2.1
      | theE s φ =>
        have h2' := ihHT (.decl s :: Δ) φ .boolType he.2.1
        simp only [substCtx, List.cons_append, numVars_cons_decl] at h2'
        rw [psubst_theE, liftSub_substAt]
        exact (hasType_theE (ihHT Δ s .setType he.1) h2'
          (fun _ hρ ↦ False.elim (hUnsat _ (sat_append_right hρ)))).2.1

/-- Internal helper bundling `substAt` context/expression preservation and evaluation. -/
private lemma wf_substAt_aux {Γ : Ctx} {σ u : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) :
    ∀ (Δ : Ctx),
      (WfCtx.{u} (Δ ++ .decl σ :: Γ) →
        WfCtx.{u} (substCtx u Δ ++ Γ) ∧
        ∀ ρ : Env.{u}, Sat (substCtx u Δ ++ Γ) ρ →
          Sat (Δ ++ .decl σ :: Γ)
            (Env.insertAt (numVars Δ) (evalElem (fun j ↦ ρ (numVars Δ + j)) u) ρ)) ∧
      (∀ e, WfExpr.{u} (Δ ++ .decl σ :: Γ) e →
        WfExpr.{u} (substCtx u Δ ++ Γ) (psubst (substAt (numVars Δ) u) e) ∧
        ∀ ρ : Env.{u}, Sat (substCtx u Δ ++ Γ) ρ →
          eval ρ (psubst (substAt (numVars Δ) u) e) =
            eval (Env.insertAt (numVars Δ) (evalElem (fun j ↦ ρ (numVars Δ + j)) u) ρ) e) := by
  intro Δ
  by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
  · obtain ⟨ρ, hρ⟩ := hSat
    have hP := wfCtx_ctxParam hu.1
    have hgσ := isType_goodType hσ
    have hnc_u : isClassShape u = false := by
      by_contra hc
      have hc' : isClassShape u = true := by cases h' : isClassShape u <;> simp_all
      obtain ⟨θf, _, _, hfr⟩ := ctxParam_exists_fresh hP hρ {∅}
      have his := eval_isCls_eq_isClassShape u θf.env₂
      rw [hc'] at his
      cases hev : eval θf.env₂ u with
      | elem _ => rw [hev] at his; simp at his
      | cls _ =>
        have hm := hu.2.2.2 θf.env₂ hfr.1
        rw [show evalElem θf.env₂ u = ∅ by simp [evalElem_eq_toElem, hev]] at hm
        exact not_bttMem_empty_of_goodType hgσ hfr hm
    have hSortU : ∀ p τ₀, walkClassType p σ = some τ₀ → stripSub τ₀ = .setType →
        GoodSet.{u} Γ (applyProjPath p u) := fun p τ₀ hw hst ↦ by
      obtain ⟨k1, hk1⟩ := hu.1
      obtain ⟨k2, hk2⟩ := hu.2.1
      let m := max k1 k2
      have hm1 := wfAt_mono (le_trans (le_max_left k1 k2) (Nat.le_succ m)) _ hk1
      have hm2 := wfAt_mono (le_trans (le_max_right k1 k2) (Nat.le_succ m)) _ hk2
      exact (paramAt_proj_setGood (paramAt m) u p hm1 hm2 fun ρ' hρ' ↦
        bttMem_followPath_of_walkClassType p σ τ₀ ρ' _ hw hst (hu.2.2.2 ρ' hρ')).1
    exact ⟨fun ⟨k, hk⟩ ↦ (wf_substCtx_consistent hu hnc_u hSortU k Δ).1 hk,
      fun e ⟨k, hk⟩ ↦ (wf_substCtx_consistent hu hnc_u hSortU k Δ).2 e hk⟩
  · have hUnsat : ∀ ρ : Env.{u}, ¬ Sat Γ ρ := fun ρ hρ ↦ hSat ⟨ρ, hρ⟩
    have hUnsatSub : ∀ ρ : Env.{u}, ¬ Sat (substCtx u Δ ++ Γ) ρ := fun ρ hρ ↦
      hUnsat _ (sat_append_right hρ)
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨(wf_substCtx_unsat hu hUnsat k Δ).1 hk,
        fun ρ hρ ↦ False.elim (hUnsatSub ρ hρ)⟩,
      fun e ⟨k, hk⟩ ↦ ⟨(wf_substCtx_unsat hu hUnsat k Δ).2 e hk,
        fun ρ hρ ↦ False.elim (hUnsatSub ρ hρ)⟩⟩

/-- Context preservation under substitution at depth `numVars Δ`. -/
theorem wfCtx_substAt {Δ Γ : Ctx} {σ u : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) (hctx : WfCtx.{u} (Δ ++ .decl σ :: Γ)) :
    WfCtx.{u} (substCtx u Δ ++ Γ) :=
  ((wf_substAt_aux hσ hu Δ).1 hctx).1

/-- Expression well-formedness preservation under substitution at depth `numVars Δ`. -/
theorem wfExpr_substAt {Δ Γ : Ctx} {σ u e : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) (he : WfExpr.{u} (Δ ++ .decl σ :: Γ) e) :
    WfExpr.{u} (substCtx u Δ ++ Γ) (psubst (substAt (numVars Δ) u) e) :=
  ((wf_substAt_aux hσ hu Δ).2 e he).1

/-- Evaluation of `psubst (substAt (numVars Δ) u) e` on well-formed expressions. -/
theorem eval_substAt_of_wf {Δ Γ : Ctx} {σ u e : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) (he : WfExpr.{u} (Δ ++ .decl σ :: Γ) e)
    {ρ : Env.{u}} (hρ : Sat (substCtx u Δ ++ Γ) ρ) :
    eval ρ (psubst (substAt (numVars Δ) u) e) =
      eval (Env.insertAt (numVars Δ) (evalElem (fun j ↦ ρ (numVars Δ + j)) u) ρ) e :=
  ((wf_substAt_aux hσ hu Δ).2 e he).2 ρ hρ

/-- Typing preservation under substitution at depth `numVars Δ`. -/
theorem hasType_substAt {Δ Γ : Ctx} {σ u e τ : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) (he : HasType.{u} (Δ ++ .decl σ :: Γ) e τ) :
    HasType.{u} (substCtx u Δ ++ Γ)
      (psubst (substAt (numVars Δ) u) e) (psubst (substAt (numVars Δ) u) τ) :=
  ⟨wfCtx_substAt hσ hu he.1, wfExpr_substAt hσ hu he.2.1, wfExpr_substAt hσ hu he.2.2.1,
    fun ρ hρ ↦ by
      simp only [evalElem_eq_toElem, eval_substAt_of_wf hσ hu he.2.1 hρ,
        eval_substAt_of_wf hσ hu he.2.2.1 hρ]
      exact he.2.2.2 _ (((wf_substAt_aux hσ hu Δ).1 he.1).2 ρ hρ)⟩

/-- Class preservation under substitution at depth `numVars Δ`. -/
theorem isClass_substAt {Δ Γ : Ctx} {σ u τ : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) (hτ : IsClass.{u} (Δ ++ .decl σ :: Γ) τ) :
    IsClass.{u} (substCtx u Δ ++ Γ) (psubst (substAt (numVars Δ) u) τ) :=
  ⟨wfCtx_substAt hσ hu hτ.1, wfExpr_substAt hσ hu hτ.2.1, isClassShape_psubst_of_true _ hτ.2.2⟩

/-- Type preservation under substitution at depth `numVars Δ`. -/
theorem isType_substAt {Δ Γ : Ctx} {σ u τ : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) (hτ : IsType.{u} (Δ ++ .decl σ :: Γ) τ) :
    IsType.{u} (substCtx u Δ ++ Γ) (psubst (substAt (numVars Δ) u) τ) :=
  hτ.imp (hasType_substAt hσ hu) (isClass_substAt hσ hu)

/-- **Syntactic Substitution of Well-Formedness**: if `Γ ⊨ σ : U_i`, `Γ ⊨ u : σ`, and
`Γ; x:σ ⊨ e` is well-formed, then `Γ ⊨ e[u]` is well-formed. -/
theorem wfExpr_subst0 {Γ : Ctx} {σ u e : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) (he : WfExpr.{u} (.decl σ :: Γ) e) :
    WfExpr.{u} Γ (subst0 u e) := by
  rw [← psubst_substAt_zero]
  exact wfExpr_substAt (Δ := []) hσ hu he

/-- Typing preservation under syntactic substitution `subst0 u`. -/
theorem hasType_subst0 {Γ : Ctx} {σ u e τ : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) (he : HasType.{u} (.decl σ :: Γ) e τ) :
    HasType.{u} Γ (subst0 u e) (subst0 u τ) :=
  ⟨hu.1, wfExpr_subst0 hσ hu he.2.1, wfExpr_subst0 hσ hu he.2.2.1, fun ρ hρ ↦ by
    simp only [evalElem_eq_toElem, eval_subst0_of_wf hσ hu he.2.1 hρ,
      eval_subst0_of_wf hσ hu he.2.2.1 hρ]
    exact he.2.2.2 (Env.cons (evalElem ρ u) ρ) (sat_cons_decl.mpr ⟨hρ, hu.2.2.2 ρ hρ⟩)⟩

/-- Class preservation under syntactic substitution `subst0 u`. -/
theorem isClass_subst0 {Γ : Ctx} {σ u τ : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) (hτ : IsClass.{u} (.decl σ :: Γ) τ) :
    IsClass.{u} Γ (subst0 u τ) :=
  ⟨hu.1, wfExpr_subst0 hσ hu hτ.2.1, isClassShape_psubst_of_true _ hτ.2.2⟩

/-- Type preservation under syntactic substitution `subst0 u`. -/
theorem isType_subst0 {Γ : Ctx} {σ u τ : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) (hτ : IsType.{u} (.decl σ :: Γ) τ) :
    IsType.{u} Γ (subst0 u τ) :=
  hτ.imp (hasType_subst0 hσ hu) (isClass_subst0 hσ hu)

/-- Second projection typing `Γ ⊨ π₂(r) : τ[π₁(r)]`. -/
theorem hasType_snd {Γ : Ctx} {σ τ r : Expr}
    (hσ : IsType.{u} Γ σ) (hτ : IsType.{u} (.decl σ :: Γ) τ)
    (hr : HasType.{u} Γ r (.sigma σ τ)) :
    HasType.{u} Γ (.snd r) (subst0 (.fst r) τ) := by
  have hτw : WfExpr.{u} (.decl σ :: Γ) τ := by rcases hτ with h | h <;> exact h.2.1
  have hfst := hasType_fst hσ hτ hr
  refine ⟨hr.1, (wf_iff_wfStep (.expr Γ (.snd r))).mpr ⟨σ, τ, hσ, hτ, hr⟩,
    wfExpr_subst0 hσ hfst hτw, fun ρ hρ ↦ ?_⟩
  rw [eval_subst0_of_wf hσ hfst hτw hρ]
  have hm := hr.2.2.2 ρ hρ
  rw [eval_sigma, bttMem_semSigma] at hm
  obtain ⟨a, b, hab, _, hb⟩ := hm
  have hf : evalElem ρ (.fst r) = a := by
    simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
    exact (congrArg fstVal hab).trans (fstVal_valPair a b)
  have hs : evalElem ρ (.snd r) = b := by
    simp only [evalElem_eq_toElem, eval_snd, SemVal.toElem_elem]
    exact (congrArg sndVal hab).trans (sndVal_valPair a b)
  rwa [hf, hs]

/-- Application typing `Γ ⊨ f(a) : u[a]`. -/
theorem hasType_app {Γ : Ctx} {s u f a : Expr}
    (hs : HasType.{u} Γ s .setType) (hu : HasType.{u} (.decl s :: Γ) u .setType)
    (hf : HasType.{u} Γ f (.pi s u)) (ha : HasType.{u} Γ a s) :
    HasType.{u} Γ (.app f a) (subst0 a u) := by
  refine ⟨hs.1, (wf_iff_wfStep (.expr Γ (.app f a))).mpr ⟨s, u, hs, hu, hf, ha⟩,
    wfExpr_subst0 (Or.inl hs) ha hu.2.1, fun ρ hρ ↦ ?_⟩
  rw [eval_subst0_of_wf (Or.inl hs) ha hu.2.1 hρ]
  have hsSet : bttMem (evalElem ρ s) semSett := by simpa [eval_setType] using hs.2.2.2 ρ hρ
  have ham := ha.2.2.2 ρ hρ
  have hau := (bttMem_iff_mem_unSetVal hsSet _).mp ham
  have hfm := hf.2.2.2 ρ hρ
  rw [eval_pi, bttMem_valSet] at hfm
  have huSet : bttMem (evalElem (Env.cons (evalElem ρ a) ρ) u) semSett := by
    simpa [eval_setType] using hu.2.2.2 _ (sat_cons_decl.mpr ⟨hρ, ham⟩)
  have happ := appVal_mem_of_mem_semPiSet hfm (by simpa only [evalElem_eq_toElem] using hau)
  simp only [evalElem_eq_toElem, eval_app, SemVal.toElem_elem]
  exact (bttMem_iff_mem_unSetVal huSet _).mpr (by simpa only [evalElem_eq_toElem] using happ)

end SyntacticSubstitution

end

end Papers.arxiv_2104_08958
