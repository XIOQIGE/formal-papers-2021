module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Romero, Alejandro Díaz-Caro, "A Note
   on Confluence in Typed Probabilistic Lambda Calculi", arXiv:2106.06633,
   https://arxiv.org/abs/2106.06633, DOI: https://doi.org/10.4204/EPTCS.357.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Context
public import Papers.arxiv_2106_06633.Reduction

/-! # Type Systems for $\lambda_\circ$

Simply typed (Section 2, Table 2 `tab:TS`), affine (Section 3.3, Table 3 `tab:AffineTS`), and
sub-affine (Section 4, rule `if_s`) type systems for $\lambda_\circ$, together with weakening,
substitution, subject reduction, and canonical forms.

## Main definitions

* `Ctx`: typing contexts reusing `Cslib.LambdaCalculus.LocallyNameless.Context Var Ty`.
* `CtxSplit`: disjoint context splitting `Γ, Δ = Θ` up to permutation.
* `HasType`: simple type system for $\lambda_\circ$ (Table 2).
* `HasAffineType`: affine type system for $\lambda_\circ$ (Table 3).
* `HasSubAffineType`: sub-affine type system for $\lambda_\circ$ (Section 4).

## Main results

* `HasAffineType.toSubAffine`, `HasSubAffineType.toSimple`: inclusion hierarchy of type systems.
* `HasType.subject_reduction`, `HasAffineType.subject_reduction`,
  `HasSubAffineType.subject_reduction`: type preservation under `Step`.
* `canonical_bool`, `canonical_arrow`: canonical forms for closed normal typed terms.
* `counterexampleTerm_hasType`: the Figure 1 term is well-typed in simply typed $\lambda_\circ$.
-/

public section

namespace Papers.arxiv_2106_06633

universe u

/-- Typing contexts for $\lambda_\circ$, reusing Cslib's locally nameless `Context`. -/
public abbrev Ctx (Var : Type u) : Type u :=
  Cslib.LambdaCalculus.LocallyNameless.Context Var Ty

/-- Membership in a context's domain `dom Γ` coincides with membership in `Γ.keys`. -/
theorem mem_ctxDom_iff {Var : Type u} [DecidableEq Var] {Γ : Ctx Var} {x : Var} :
    x ∈ Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ ↔ x ∈ Γ.keys := by
  simp

section ContextSplit

variable {Var : Type u}

/-- Characterization of `NodupKeys` for appended contexts. -/
theorem nodupKeys_append_iff {l₁ l₂ : Ctx Var} :
    (l₁ ++ l₂).NodupKeys ↔
      l₁.NodupKeys ∧ l₂.NodupKeys ∧ ∀ x, x ∈ l₁.keys → x ∉ l₂.keys := by
  simp only [List.NodupKeys, List.keys_append, List.nodup_append]
  constructor
  · rintro ⟨h1, h2, hdisj⟩
    exact ⟨h1, h2, fun x hx1 hx2 ↦ hdisj x hx1 x hx2 rfl⟩
  · rintro ⟨h1, h2, hdisj⟩
    exact ⟨h1, h2, fun x hx1 y hx2 hxy ↦ hdisj x hx1 (hxy ▸ hx2)⟩

/-- Disjoint context splitting: `Θ` has no duplicate keys and is a permutation of `Γ ++ Δ`. -/
@[expose] def CtxSplit (Γ Δ Θ : Ctx Var) : Prop :=
  Θ.NodupKeys ∧ Θ.Perm (Γ ++ Δ)

/-- `CtxSplit` implies the left component has no duplicate keys. -/
theorem CtxSplit.nodup_left {Γ Δ Θ : Ctx Var} (h : CtxSplit Γ Δ Θ) : Γ.NodupKeys := by
  have hgd : (Γ ++ Δ).NodupKeys := (List.perm_nodupKeys h.2).mp h.1
  exact (nodupKeys_append_iff.mp hgd).1

/-- `CtxSplit` implies the right component has no duplicate keys. -/
theorem CtxSplit.nodup_right {Γ Δ Θ : Ctx Var} (h : CtxSplit Γ Δ Θ) : Δ.NodupKeys := by
  have hgd : (Γ ++ Δ).NodupKeys := (List.perm_nodupKeys h.2).mp h.1
  exact (nodupKeys_append_iff.mp hgd).2.1

/-- `CtxSplit` implies `Γ` and `Δ` have disjoint domains. -/
theorem CtxSplit.disjoint [DecidableEq Var] {Γ Δ Θ : Ctx Var} (h : CtxSplit Γ Δ Θ) :
    Disjoint (Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ)
      (Cslib.LambdaCalculus.LocallyNameless.Context.dom Δ) := by
  have hgd : (Γ ++ Δ).NodupKeys := (List.perm_nodupKeys h.2).mp h.1
  have hdisj := (nodupKeys_append_iff.mp hgd).2.2
  rw [Finset.disjoint_left]
  intro x hxΓ hxΔ
  simp only [mem_ctxDom_iff] at hxΓ hxΔ
  exact hdisj x hxΓ hxΔ

/-- `CtxSplit` is preserved by permuting the combined context. -/
theorem CtxSplit.perm_out {Γ Δ Θ Θ' : Ctx Var} (h : CtxSplit Γ Δ Θ) (hp : Θ.Perm Θ') :
    CtxSplit Γ Δ Θ' :=
  ⟨(List.perm_nodupKeys hp).mp h.1, hp.symm.trans h.2⟩

/-- `CtxSplit` is symmetric in `Γ` and `Δ`. -/
theorem CtxSplit.symm {Γ Δ Θ : Ctx Var} (h : CtxSplit Γ Δ Θ) : CtxSplit Δ Γ Θ :=
  ⟨h.1, h.2.trans List.perm_append_comm⟩

/-- Splitting the empty context forces both parts to be empty. -/
theorem CtxSplit.eq_nil {Γ Δ : Ctx Var} (h : CtxSplit Γ Δ []) : Γ = [] ∧ Δ = [] := by
  have := h.2.nil_eq
  exact List.append_eq_nil_iff.mp this.symm

/-- Splitting `Γ` with an empty right context. -/
theorem CtxSplit.nil_right {Γ : Ctx Var} (hΓ : Γ.NodupKeys) : CtxSplit Γ [] Γ :=
  ⟨hΓ, by simp⟩

/-- Weakening the left side of a `CtxSplit`. -/
theorem CtxSplit.weaken_left {Γ Δ Θ Ξ : Ctx Var} (h : CtxSplit Γ Δ Θ)
    (hok : (Θ ++ Ξ).NodupKeys) :
    CtxSplit (Γ ++ Ξ) Δ (Θ ++ Ξ) := by
  refine ⟨hok, ?_⟩
  have h1 : (Θ ++ Ξ).Perm ((Γ ++ Δ) ++ Ξ) := h.2.append_right Ξ
  have h2 : ((Γ ++ Δ) ++ Ξ).Perm ((Γ ++ Ξ) ++ Δ) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left Γ List.perm_append_comm
  exact h1.trans h2

/-- Pulling an entry `⟨x, A⟩` out of a `CtxSplit`: it belongs to either `Γ` or `Δ`
(and is absent from the other's keys). -/
theorem CtxSplit.extract_mem {Γ Δ Θ Θ' : Ctx Var} {x : Var} {A : Ty}
    (h : CtxSplit Γ Δ Θ) (hp : Θ.Perm (⟨x, A⟩ :: Θ')) :
    (∃ Γ', Γ.Perm (⟨x, A⟩ :: Γ') ∧ x ∉ Δ.keys ∧ CtxSplit Γ' Δ Θ') ∨
    (∃ Δ', Δ.Perm (⟨x, A⟩ :: Δ') ∧ x ∉ Γ.keys ∧ CtxSplit Γ Δ' Θ') := by
  classical
  have hmem : (⟨x, A⟩ : (_ : Var) × Ty) ∈ Γ ++ Δ := (h.2.symm.trans hp).symm.subset (by simp)
  have hgd : (Γ ++ Δ).NodupKeys := (List.perm_nodupKeys h.2).mp h.1
  have hdisj := (nodupKeys_append_iff.mp hgd).2.2
  have hnodup' : Θ'.NodupKeys :=
    (List.nodupKeys_cons.mp ((List.perm_nodupKeys hp).mp h.1)).2
  rw [List.mem_append] at hmem
  rcases hmem with hΓ | hΔ
  · left
    have hΓ' := List.perm_cons_erase hΓ
    refine ⟨Γ.erase ⟨x, A⟩, hΓ', ?_, hnodup', ?_⟩
    · intro hxΔ
      exact hdisj x (List.mem_keys.mpr ⟨A, hΓ⟩) hxΔ
    · have hcomb : (⟨x, A⟩ :: Θ').Perm (⟨x, A⟩ :: (Γ.erase ⟨x, A⟩ ++ Δ)) :=
        hp.symm.trans (h.2.trans (hΓ'.append_right Δ))
      exact (List.perm_cons ⟨x, A⟩).mp hcomb
  · right
    have hΔ' := List.perm_cons_erase hΔ
    refine ⟨Δ.erase ⟨x, A⟩, hΔ', ?_, hnodup', ?_⟩
    · intro hxΓ
      exact hdisj x hxΓ (List.mem_keys.mpr ⟨A, hΔ⟩)
    · have hcomb : (⟨x, A⟩ :: Θ').Perm (⟨x, A⟩ :: (Γ ++ Δ.erase ⟨x, A⟩)) :=
        (hp.symm.trans h.2).trans ((List.Perm.append_left Γ hΔ').trans List.perm_middle)
      exact (List.perm_cons ⟨x, A⟩).mp hcomb

/-- Lookup uniqueness in a `NodupKeys` context. -/
theorem mem_ctx_unique {Γ : Ctx Var} {x : Var} {A B : Ty}
    (hok : Γ.NodupKeys) (hA : ⟨x, A⟩ ∈ Γ) (hB : ⟨x, B⟩ ∈ Γ) : A = B := by
  induction Γ with
  | nil => cases hA
  | cons p tl ih =>
    have hcons := List.nodupKeys_cons.mp hok
    rcases List.mem_cons.mp hA with hAeq | hA' <;>
      rcases List.mem_cons.mp hB with hBeq | hB'
    · have hEq : (⟨x, A⟩ : (_ : Var) × Ty) = ⟨x, B⟩ := hAeq.trans hBeq.symm
      cases hEq; rfl
    · subst hAeq
      have hm : x ∈ tl.keys := List.mem_keys.mpr ⟨B, hB'⟩
      exact absurd hm hcons.1
    · subst hBeq
      have hm : x ∈ tl.keys := List.mem_keys.mpr ⟨A, hA'⟩
      exact absurd hm hcons.1
    · exact ih hcons.2 hA' hB'

end ContextSplit

/-! ### The Three Type Systems -/

section TypeSystems

variable {Var : Type u}

/-- Simple type system for $\lambda_\circ$ (Section 2, Table 2 `tab:TS`). -/
inductive HasType : Ctx Var → Term Var → Ty → Prop
  /-- Variable axiom `ax`. -/
  | var {Γ : Ctx Var} {x : Var} {A : Ty} (hok : Γ.NodupKeys) (hmem : ⟨x, A⟩ ∈ Γ) :
      HasType Γ (Term.fvar x) A
  /-- Abstraction introduction `→_i`. -/
  | abs (L : Finset Var) {Γ : Ctx Var} {t : Term Var} {A B : Ty}
      (h : ∀ x ∉ L, HasType (⟨x, A⟩ :: Γ) (Term.open' t (Term.fvar x)) B) :
      HasType Γ (Term.abs t) (.arrow A B)
  /-- Application elimination `→_e`. -/
  | app {Γ : Ctx Var} {t r : Term Var} {A B : Ty}
      (ht : HasType Γ t (.arrow A B)) (hr : HasType Γ r A) :
      HasType Γ (Term.app t r) B
  /-- Boolean constant `ax_1`. -/
  | one {Γ : Ctx Var} (hok : Γ.NodupKeys) : HasType Γ Term.one Ty.bool
  /-- Boolean constant `ax_0`. -/
  | zero {Γ : Ctx Var} (hok : Γ.NodupKeys) : HasType Γ Term.zero Ty.bool
  /-- Coin constant `ax_○`. -/
  | coin {Γ : Ctx Var} (hok : Γ.NodupKeys) : HasType Γ Term.coin Ty.bool
  /-- Conditional `if`. -/
  | ite {Γ : Ctx Var} {c u v : Term Var} {A : Ty}
      (hc : HasType Γ c Ty.bool) (hu : HasType Γ u A) (hv : HasType Γ v A) :
      HasType Γ (Term.ite c u v) A

/-- Affine type system for $\lambda_\circ$ (Section 3.3, Table 3 `tab:AffineTS`).
Application splits contexts disjointly (`Γ, Δ`); conditional splits into three pairwise
disjoint contexts (`Γ, Δ₁, Δ₂`). -/
inductive HasAffineType : Ctx Var → Term Var → Ty → Prop
  /-- Variable axiom `ax`. -/
  | var {Γ : Ctx Var} {x : Var} {A : Ty} (hok : Γ.NodupKeys) (hmem : ⟨x, A⟩ ∈ Γ) :
      HasAffineType Γ (Term.fvar x) A
  /-- Abstraction introduction `→_i`. -/
  | abs (L : Finset Var) {Γ : Ctx Var} {t : Term Var} {A B : Ty}
      (h : ∀ x ∉ L, HasAffineType (⟨x, A⟩ :: Γ) (Term.open' t (Term.fvar x)) B) :
      HasAffineType Γ (Term.abs t) (.arrow A B)
  /-- Affine application elimination `→_e`. -/
  | app {Γ Δ Θ : Ctx Var} {t r : Term Var} {A B : Ty}
      (hsplit : CtxSplit Γ Δ Θ)
      (ht : HasAffineType Γ t (.arrow A B)) (hr : HasAffineType Δ r A) :
      HasAffineType Θ (Term.app t r) B
  /-- Boolean constant `ax_1`. -/
  | one {Γ : Ctx Var} (hok : Γ.NodupKeys) : HasAffineType Γ Term.one Ty.bool
  /-- Boolean constant `ax_0`. -/
  | zero {Γ : Ctx Var} (hok : Γ.NodupKeys) : HasAffineType Γ Term.zero Ty.bool
  /-- Coin constant `ax_○`. -/
  | coin {Γ : Ctx Var} (hok : Γ.NodupKeys) : HasAffineType Γ Term.coin Ty.bool
  /-- Affine conditional `if`. -/
  | ite {Γ Δ₁ Δ₂ Δ₁₂ Θ : Ctx Var} {c u v : Term Var} {A : Ty}
      (hsplit₁ : CtxSplit Γ Δ₁₂ Θ) (hsplit₂ : CtxSplit Δ₁ Δ₂ Δ₁₂)
      (hc : HasAffineType Γ c Ty.bool) (hu : HasAffineType Δ₁ u A)
      (hv : HasAffineType Δ₂ v A) :
      HasAffineType Θ (Term.ite c u v) A

/-- Sub-affine type system for $\lambda_\circ$ (Section 4, rule `if_s`).
Application splits contexts disjointly (`Γ, Δ`), while the two branches of `if` may share
a common context `Δ` disjoint from the guard context `Γ`. -/
inductive HasSubAffineType : Ctx Var → Term Var → Ty → Prop
  /-- Variable axiom `ax`. -/
  | var {Γ : Ctx Var} {x : Var} {A : Ty} (hok : Γ.NodupKeys) (hmem : ⟨x, A⟩ ∈ Γ) :
      HasSubAffineType Γ (Term.fvar x) A
  /-- Abstraction introduction `→_i`. -/
  | abs (L : Finset Var) {Γ : Ctx Var} {t : Term Var} {A B : Ty}
      (h : ∀ x ∉ L, HasSubAffineType (⟨x, A⟩ :: Γ) (Term.open' t (Term.fvar x)) B) :
      HasSubAffineType Γ (Term.abs t) (.arrow A B)
  /-- Sub-affine application elimination `→_e`. -/
  | app {Γ Δ Θ : Ctx Var} {t r : Term Var} {A B : Ty}
      (hsplit : CtxSplit Γ Δ Θ)
      (ht : HasSubAffineType Γ t (.arrow A B)) (hr : HasSubAffineType Δ r A) :
      HasSubAffineType Θ (Term.app t r) B
  /-- Boolean constant `ax_1`. -/
  | one {Γ : Ctx Var} (hok : Γ.NodupKeys) : HasSubAffineType Γ Term.one Ty.bool
  /-- Boolean constant `ax_0`. -/
  | zero {Γ : Ctx Var} (hok : Γ.NodupKeys) : HasSubAffineType Γ Term.zero Ty.bool
  /-- Coin constant `ax_○`. -/
  | coin {Γ : Ctx Var} (hok : Γ.NodupKeys) : HasSubAffineType Γ Term.coin Ty.bool
  /-- Sub-affine conditional `if_s`: shared branch context `Δ`, disjoint from guard `Γ`. -/
  | ite {Γ Δ Θ : Ctx Var} {c u v : Term Var} {A : Ty}
      (hsplit : CtxSplit Γ Δ Θ)
      (hc : HasSubAffineType Γ c Ty.bool) (hu : HasSubAffineType Δ u A)
      (hv : HasSubAffineType Δ v A) :
      HasSubAffineType Θ (Term.ite c u v) A

/-! ### Basic Structural Properties: Simple Types (`HasType`) -/

/-- Well-typed contexts have no duplicate keys. -/
theorem HasType.nodupKeys [Cslib.HasFresh Var] {Γ : Ctx Var} {t : Term Var} {A : Ty}
    (h : HasType Γ t A) : Γ.NodupKeys := by
  induction h with
  | var hok _ | one hok | zero hok | coin hok => exact hok
  | abs L _ ih =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists L
    exact (List.nodupKeys_cons.mp (ih x hx)).2
  | app _ _ ih _ => exact ih
  | ite _ _ _ ih _ _ => exact ih

/-- Simply typed terms are locally closed. -/
theorem HasType.lc {Γ : Ctx Var} {t : Term Var} {A : Ty} (h : HasType Γ t A) : Term.LC t := by
  induction h with
  | var _ _ => exact Term.LC.fvar _
  | abs L _ ih => exact Term.LC.abs L ih
  | app _ _ ih1 ih2 => exact Term.LC.app ih1 ih2
  | one _ => exact Term.LC.one
  | zero _ => exact Term.LC.zero
  | coin _ => exact Term.LC.coin
  | ite _ _ _ ih1 ih2 ih3 => exact Term.LC.ite ih1 ih2 ih3

/-- Permutation invariance for `HasType`. -/
theorem HasType.perm {Γ Δ : Ctx Var} {t : Term Var} {A : Ty}
    (h : HasType Γ t A) (hp : Γ.Perm Δ) : HasType Δ t A := by
  induction h generalizing Δ with
  | var hok hmem => exact HasType.var ((List.perm_nodupKeys hp).mp hok) (hp.subset hmem)
  | abs L _ ih => exact HasType.abs L fun x hx ↦ ih x hx (hp.cons _)
  | app _ _ ih1 ih2 => exact HasType.app (ih1 hp) (ih2 hp)
  | one hok => exact HasType.one ((List.perm_nodupKeys hp).mp hok)
  | zero hok => exact HasType.zero ((List.perm_nodupKeys hp).mp hok)
  | coin hok => exact HasType.coin ((List.perm_nodupKeys hp).mp hok)
  | ite _ _ _ ih1 ih2 ih3 => exact HasType.ite (ih1 hp) (ih2 hp) (ih3 hp)

/-- Free variables of a simply typed term lie in the context domain. -/
theorem HasType.fv_subset [DecidableEq Var] [Cslib.HasFresh Var]
    {Γ : Ctx Var} {t : Term Var} {A : Ty} (h : HasType Γ t A) :
    t.fv ⊆ Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ := by
  induction h with
  | var _ hmem =>
    intro z hz
    simp only [Term.fv_fvar, Finset.mem_singleton] at hz
    subst hz
    simp only [mem_ctxDom_iff, List.mem_keys]
    exact ⟨_, hmem⟩
  | @abs L Γ t A B _ ih =>
    intro z hz
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ {z})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    have hsub := ih x hx.1
    have hz1 : z ∈ (Term.open' t (Term.fvar x)).fv := Term.fv_subset_fv_open' _ _ hz
    have hz2 := hsub hz1
    simp only [mem_ctxDom_iff, List.keys_cons, List.mem_cons] at hz2 ⊢
    rcases hz2 with rfl | hz2
    · exact absurd rfl hx.2
    · exact hz2
  | app _ _ ih1 ih2 => exact Finset.union_subset ih1 ih2
  | one _ | zero _ | coin _ => simp
  | ite _ _ _ ih1 ih2 ih3 => exact Finset.union_subset (Finset.union_subset ih1 ih2) ih3

/-- Weakening for `HasType`. -/
theorem HasType.weaken {Γ Δ : Ctx Var} {t : Term Var} {A : Ty}
    (h : HasType Γ t A) (hok : (Γ ++ Δ).NodupKeys) : HasType (Γ ++ Δ) t A := by
  classical
  induction h generalizing Δ with
  | var _ hmem => exact HasType.var hok (List.mem_append_left Δ hmem)
  | @abs L Γ t A B _ ih =>
    refine HasType.abs (L ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom (Γ ++ Δ)) fun x hx ↦ ?_
    simp only [Finset.mem_union, mem_ctxDom_iff, not_or] at hx
    exact ih x hx.1 (List.nodupKeys_cons.mpr ⟨hx.2, hok⟩)
  | app _ _ ih1 ih2 => exact HasType.app (ih1 hok) (ih2 hok)
  | one _ => exact HasType.one hok
  | zero _ => exact HasType.zero hok
  | coin _ => exact HasType.coin hok
  | ite _ _ _ ih1 ih2 ih3 => exact HasType.ite (ih1 hok) (ih2 hok) (ih3 hok)

/-- Substitution lemma for `HasType`. -/
theorem HasType.subst [DecidableEq Var] [Cslib.HasFresh Var]
    {Γ Θ : Ctx Var} {x : Var} {t r : Term Var} {A B : Ty}
    (ht : HasType Θ t B) (hp : Θ.Perm (⟨x, A⟩ :: Γ)) (hr : HasType Γ r A) :
    HasType Γ (Term.subst t x r) B := by
  induction ht generalizing Γ with
  | @var Θ' y B' hok hmem =>
    have hcons : (⟨x, A⟩ :: Γ).NodupKeys := (List.perm_nodupKeys hp).mp hok
    have hmem' : ⟨y, B'⟩ ∈ ⟨x, A⟩ :: Γ := hp.subset hmem
    rcases List.mem_cons.mp hmem' with hEq | htl
    · cases hEq
      simpa using hr
    · have hne : x ≠ y := by
        rintro rfl
        exact (List.nodupKeys_cons.mp hcons).1 (List.mem_keys.mpr ⟨B', htl⟩)
      simp only [Term.subst_fvar, hne, ↓reduceIte]
      exact HasType.var (List.nodupKeys_cons.mp hcons).2 htl
  | @abs L Θ' t' B₁ B₂ _ ih =>
    refine HasType.abs (L ∪ {x} ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ) fun y hy ↦ ?_
    simp only [Finset.mem_union, Finset.mem_singleton,
      mem_ctxDom_iff, not_or] at hy
    rw [← Term.subst_open_var t' r (Ne.symm hy.1.2) hr.lc]
    have hperm : (⟨y, B₁⟩ :: Θ').Perm (⟨x, A⟩ :: ⟨y, B₁⟩ :: Γ) :=
      (hp.cons _).trans (List.Perm.swap _ _ Γ)
    have hr' : HasType (⟨y, B₁⟩ :: Γ) r A := by
      have hp1 : (Γ ++ ([⟨y, B₁⟩] : Ctx Var)).Perm (⟨y, B₁⟩ :: Γ) := List.perm_append_comm
      have hok1 : (⟨y, B₁⟩ :: Γ).NodupKeys := List.nodupKeys_cons.mpr ⟨hy.2, hr.nodupKeys⟩
      have hok : (Γ ++ ([⟨y, B₁⟩] : Ctx Var)).NodupKeys := (List.perm_nodupKeys hp1.symm).mp hok1
      exact (hr.weaken hok).perm hp1
    exact ih y hy.1.1 hperm hr'
  | app _ _ ih1 ih2 => exact HasType.app (ih1 hp hr) (ih2 hp hr)
  | one hok => exact HasType.one (List.nodupKeys_cons.mp ((List.perm_nodupKeys hp).mp hok)).2
  | zero hok => exact HasType.zero (List.nodupKeys_cons.mp ((List.perm_nodupKeys hp).mp hok)).2
  | coin hok => exact HasType.coin (List.nodupKeys_cons.mp ((List.perm_nodupKeys hp).mp hok)).2
  | ite _ _ _ ih1 ih2 ih3 => exact HasType.ite (ih1 hp hr) (ih2 hp hr) (ih3 hp hr)

/-- Type preservation for opening in `HasType`. -/
theorem HasType.preservation_open [Cslib.HasFresh Var]
    {L : Finset Var} {Γ : Ctx Var} {t r : Term Var} {A B : Ty}
    (ht : ∀ x ∉ L, HasType (⟨x, A⟩ :: Γ) (Term.open' t (Term.fvar x)) B)
    (hr : HasType Γ r A) :
    HasType Γ (Term.open' t r) B := by
  classical
  obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ t.fv)
  simp only [Finset.mem_union, not_or] at hx
  rw [Term.subst_intro t r hx.2 hr.lc]
  exact (ht x hx.1).subst (List.Perm.refl _) hr

/-- Subject reduction for simply typed $\lambda_\circ$. -/
theorem HasType.subject_reduction [Cslib.HasFresh Var]
    {Γ : Ctx Var} {t r : Term Var} {A : Ty} {μ : PMF (Term Var)}
    (ht : HasType Γ t A) (hstep : Step t μ) (hr : r ∈ μ.support) :
    HasType Γ r A := by
  classical
  induction ht generalizing r μ with
  | var _ _ => cases hstep
  | @abs L Γ t A B hbody ih =>
    cases hstep with
    | @abs_det L' _ t' hstep' =>
      rw [PMF.mem_support_pure_iff] at hr
      subst hr
      refine HasType.abs (L ∪ L') fun x hx ↦ ?_
      simp only [Finset.mem_union, not_or] at hx
      exact ih x hx.1 (hstep' x hx.2) (by simp)
    | @abs_coin L' _ t₁ t₀ hstep' =>
      rw [support_halfPMF] at hr
      rcases hr with rfl | rfl
      · refine HasType.abs (L ∪ L') fun x hx ↦ ?_
        simp only [Finset.mem_union, not_or] at hx
        exact ih x hx.1 (hstep' x hx.2) (by simp)
      · refine HasType.abs (L ∪ L') fun x hx ↦ ?_
        simp only [Finset.mem_union, not_or] at hx
        exact ih x hx.1 (hstep' x hx.2) (by simp)
  | @app Γ fn arg A B hfn harg ih1 ih2 =>
    cases hstep with
    | beta _ _ =>
      rw [PMF.mem_support_pure_iff] at hr
      subst hr
      cases hfn with
      | abs L hbody => exact HasType.preservation_open hbody harg
    | app_left h1 _ =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨u, hu, rfl⟩ := hr
      exact HasType.app (ih1 h1 hu) harg
    | app_right _ h2 =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨u, hu, rfl⟩ := hr
      exact HasType.app hfn (ih2 h2 hu)
  | one _ => cases hstep
  | zero _ => cases hstep
  | coin hok =>
    cases hstep with
    | coin =>
      rw [support_coinPMF] at hr
      rcases hr with rfl | rfl
      · exact HasType.one hok
      · exact HasType.zero hok
  | @ite Γ c u v A hc hu hv ih1 ih2 ih3 =>
    cases hstep with
    | ite_one _ _ =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr; exact hu
    | ite_zero _ _ =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr; exact hv
    | ite_cond h1 _ _ =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      exact HasType.ite (ih1 h1 hw) hu hv
    | ite_then _ h2 _ =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      exact HasType.ite hc (ih2 h2 hw) hv
    | ite_else _ _ h3 =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      exact HasType.ite hc hu (ih3 h3 hw)

/-! ### Basic Structural Properties: Affine & Sub-Affine Types -/

/-- Well-formedness of affine typing contexts. -/
theorem HasAffineType.nodupKeys [Cslib.HasFresh Var] {Γ : Ctx Var} {t : Term Var} {A : Ty}
    (h : HasAffineType Γ t A) : Γ.NodupKeys := by
  induction h with
  | var hok _ | one hok | zero hok | coin hok => exact hok
  | abs L _ ih =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists L
    exact (List.nodupKeys_cons.mp (ih x hx)).2
  | app hsplit _ _ _ _ => exact hsplit.1
  | ite hsplit _ _ _ _ _ _ _ => exact hsplit.1

/-- Affine-typed terms are locally closed. -/
theorem HasAffineType.lc {Γ : Ctx Var} {t : Term Var} {A : Ty} (h : HasAffineType Γ t A) :
    Term.LC t := by
  induction h with
  | var _ _ => exact Term.LC.fvar _
  | abs L _ ih => exact Term.LC.abs L ih
  | app _ _ _ ih1 ih2 => exact Term.LC.app ih1 ih2
  | one _ => exact Term.LC.one
  | zero _ => exact Term.LC.zero
  | coin _ => exact Term.LC.coin
  | ite _ _ _ _ _ ih1 ih2 ih3 => exact Term.LC.ite ih1 ih2 ih3

/-- Permutation invariance for `HasAffineType`. -/
theorem HasAffineType.perm {Γ Δ : Ctx Var} {t : Term Var} {A : Ty}
    (h : HasAffineType Γ t A) (hp : Γ.Perm Δ) : HasAffineType Δ t A := by
  induction h generalizing Δ with
  | var hok hmem => exact HasAffineType.var ((List.perm_nodupKeys hp).mp hok) (hp.subset hmem)
  | abs L _ ih => exact HasAffineType.abs L fun x hx ↦ ih x hx (hp.cons _)
  | app hsplit ht hr _ _ => exact HasAffineType.app (hsplit.perm_out hp) ht hr
  | one hok => exact HasAffineType.one ((List.perm_nodupKeys hp).mp hok)
  | zero hok => exact HasAffineType.zero ((List.perm_nodupKeys hp).mp hok)
  | coin hok => exact HasAffineType.coin ((List.perm_nodupKeys hp).mp hok)
  | ite hs1 hs2 hc hu hv _ _ _ => exact HasAffineType.ite (hs1.perm_out hp) hs2 hc hu hv

/-- Weakening for `HasAffineType`. -/
theorem HasAffineType.weaken {Γ Δ : Ctx Var} {t : Term Var} {A : Ty}
    (h : HasAffineType Γ t A) (hok : (Γ ++ Δ).NodupKeys) : HasAffineType (Γ ++ Δ) t A := by
  classical
  induction h generalizing Δ with
  | var _ hmem => exact HasAffineType.var hok (List.mem_append_left Δ hmem)
  | @abs L Γ t A B _ ih =>
    refine HasAffineType.abs (L ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom (Γ ++ Δ))
      fun x hx ↦ ?_
    simp only [Finset.mem_union, mem_ctxDom_iff, not_or] at hx
    exact ih x hx.1 (List.nodupKeys_cons.mpr ⟨hx.2, hok⟩)
  | app hsplit _ hr ih1 _ =>
    have hsp' := hsplit.weaken_left hok
    exact HasAffineType.app hsp' (ih1 hsp'.nodup_left) hr
  | one _ => exact HasAffineType.one hok
  | zero _ => exact HasAffineType.zero hok
  | coin _ => exact HasAffineType.coin hok
  | ite hs1 hs2 _ hu hv ih1 _ _ =>
    have hs1' := hs1.weaken_left hok
    exact HasAffineType.ite hs1' hs2 (ih1 hs1'.nodup_left) hu hv

/-- Well-formedness of sub-affine typing contexts. -/
theorem HasSubAffineType.nodupKeys [Cslib.HasFresh Var] {Γ : Ctx Var} {t : Term Var} {A : Ty}
    (h : HasSubAffineType Γ t A) : Γ.NodupKeys := by
  induction h with
  | var hok _ | one hok | zero hok | coin hok => exact hok
  | abs L _ ih =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists L
    exact (List.nodupKeys_cons.mp (ih x hx)).2
  | app hsplit _ _ _ _ => exact hsplit.1
  | ite hsplit _ _ _ _ _ _ => exact hsplit.1

/-- Sub-affine-typed terms are locally closed. -/
theorem HasSubAffineType.lc {Γ : Ctx Var} {t : Term Var} {A : Ty} (h : HasSubAffineType Γ t A) :
    Term.LC t := by
  induction h with
  | var _ _ => exact Term.LC.fvar _
  | abs L _ ih => exact Term.LC.abs L ih
  | app _ _ _ ih1 ih2 => exact Term.LC.app ih1 ih2
  | one _ => exact Term.LC.one
  | zero _ => exact Term.LC.zero
  | coin _ => exact Term.LC.coin
  | ite _ _ _ _ ih1 ih2 ih3 => exact Term.LC.ite ih1 ih2 ih3

/-- Permutation invariance for `HasSubAffineType`. -/
theorem HasSubAffineType.perm {Γ Δ : Ctx Var} {t : Term Var} {A : Ty}
    (h : HasSubAffineType Γ t A) (hp : Γ.Perm Δ) : HasSubAffineType Δ t A := by
  induction h generalizing Δ with
  | var hok hmem => exact HasSubAffineType.var ((List.perm_nodupKeys hp).mp hok) (hp.subset hmem)
  | abs L _ ih => exact HasSubAffineType.abs L fun x hx ↦ ih x hx (hp.cons _)
  | app hsplit ht hr _ _ => exact HasSubAffineType.app (hsplit.perm_out hp) ht hr
  | one hok => exact HasSubAffineType.one ((List.perm_nodupKeys hp).mp hok)
  | zero hok => exact HasSubAffineType.zero ((List.perm_nodupKeys hp).mp hok)
  | coin hok => exact HasSubAffineType.coin ((List.perm_nodupKeys hp).mp hok)
  | ite hs hc hu hv _ _ _ => exact HasSubAffineType.ite (hs.perm_out hp) hc hu hv

/-- Weakening for `HasSubAffineType`. -/
theorem HasSubAffineType.weaken {Γ Δ : Ctx Var} {t : Term Var} {A : Ty}
    (h : HasSubAffineType Γ t A) (hok : (Γ ++ Δ).NodupKeys) : HasSubAffineType (Γ ++ Δ) t A := by
  classical
  induction h generalizing Δ with
  | var _ hmem => exact HasSubAffineType.var hok (List.mem_append_left Δ hmem)
  | @abs L Γ t A B _ ih =>
    refine HasSubAffineType.abs (L ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom (Γ ++ Δ))
      fun x hx ↦ ?_
    simp only [Finset.mem_union, mem_ctxDom_iff, not_or] at hx
    exact ih x hx.1 (List.nodupKeys_cons.mpr ⟨hx.2, hok⟩)
  | app hsplit _ hr ih1 _ =>
    have hsp' := hsplit.weaken_left hok
    exact HasSubAffineType.app hsp' (ih1 hsp'.nodup_left) hr
  | one _ => exact HasSubAffineType.one hok
  | zero _ => exact HasSubAffineType.zero hok
  | coin _ => exact HasSubAffineType.coin hok
  | ite hs _ hu hv ih1 _ _ =>
    have hs' := hs.weaken_left hok
    exact HasSubAffineType.ite hs' (ih1 hs'.nodup_left) hu hv

/-- Every affine typing derivation embeds into the sub-affine type system. -/
theorem HasAffineType.toSubAffine {Γ : Ctx Var} {t : Term Var} {A : Ty}
    (h : HasAffineType Γ t A) : HasSubAffineType Γ t A := by
  induction h with
  | var hok hmem => exact HasSubAffineType.var hok hmem
  | abs L _ ih => exact HasSubAffineType.abs L ih
  | app hsplit _ _ ih1 ih2 => exact HasSubAffineType.app hsplit ih1 ih2
  | one hok => exact HasSubAffineType.one hok
  | zero hok => exact HasSubAffineType.zero hok
  | coin hok => exact HasSubAffineType.coin hok
  | @ite Γ Δ₁ Δ₂ Δ₁₂ Θ c u v A hs1 hs2 _ _ _ ih1 ih2 ih3 =>
    have hok12 : (Δ₁ ++ Δ₂).NodupKeys := (List.perm_nodupKeys hs2.2).mp hs2.1
    have hok21 : (Δ₂ ++ Δ₁).NodupKeys :=
      (List.perm_nodupKeys List.perm_append_comm).mp hok12
    have hu' : HasSubAffineType Δ₁₂ u A := (ih2.weaken hok12).perm hs2.2.symm
    have hv' : HasSubAffineType Δ₁₂ v A :=
      (ih3.weaken hok21).perm (List.perm_append_comm.trans hs2.2.symm)
    exact HasSubAffineType.ite hs1 ih1 hu' hv'

/-- Every sub-affine typing derivation embeds into the simple type system. -/
theorem HasSubAffineType.toSimple {Γ : Ctx Var} {t : Term Var} {A : Ty}
    (h : HasSubAffineType Γ t A) : HasType Γ t A := by
  induction h with
  | var hok hmem => exact HasType.var hok hmem
  | abs L _ ih => exact HasType.abs L ih
  | @app Γ Δ Θ t r A B hsplit _ _ ih1 ih2 =>
    have hok12 : (Γ ++ Δ).NodupKeys := (List.perm_nodupKeys hsplit.2).mp hsplit.1
    have hok21 : (Δ ++ Γ).NodupKeys :=
      (List.perm_nodupKeys List.perm_append_comm).mp hok12
    have ht' : HasType Θ t (.arrow A B) := (ih1.weaken hok12).perm hsplit.2.symm
    have hr' : HasType Θ r A :=
      (ih2.weaken hok21).perm (List.perm_append_comm.trans hsplit.2.symm)
    exact HasType.app ht' hr'
  | one hok => exact HasType.one hok
  | zero hok => exact HasType.zero hok
  | coin hok => exact HasType.coin hok
  | @ite Γ Δ Θ c u v A hsplit _ _ _ ih1 ih2 ih3 =>
    have hok12 : (Γ ++ Δ).NodupKeys := (List.perm_nodupKeys hsplit.2).mp hsplit.1
    have hok21 : (Δ ++ Γ).NodupKeys :=
      (List.perm_nodupKeys List.perm_append_comm).mp hok12
    have hc' : HasType Θ c Ty.bool := (ih1.weaken hok12).perm hsplit.2.symm
    have hu' : HasType Θ u A :=
      (ih2.weaken hok21).perm (List.perm_append_comm.trans hsplit.2.symm)
    have hv' : HasType Θ v A :=
      (ih3.weaken hok21).perm (List.perm_append_comm.trans hsplit.2.symm)
    exact HasType.ite hc' hu' hv'

/-- Free variables of an affine-typed term lie in the context domain. -/
theorem HasAffineType.fv_subset [DecidableEq Var] [Cslib.HasFresh Var]
    {Γ : Ctx Var} {t : Term Var} {A : Ty} (h : HasAffineType Γ t A) :
    t.fv ⊆ Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ :=
  h.toSubAffine.toSimple.fv_subset

/-- Free variables of a sub-affine-typed term lie in the context domain. -/
theorem HasSubAffineType.fv_subset [DecidableEq Var] [Cslib.HasFresh Var]
    {Γ : Ctx Var} {t : Term Var} {A : Ty} (h : HasSubAffineType Γ t A) :
    t.fv ⊆ Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ :=
  h.toSimple.fv_subset

/-- Substitution lemma for `HasAffineType`. -/
theorem HasAffineType.subst [DecidableEq Var] [Cslib.HasFresh Var]
    {Γ Δ Θ Θ' : Ctx Var} {x : Var} {t r : Term Var} {A B : Ty}
    (ht : HasAffineType Θ t B) (hp : Θ.Perm (⟨x, A⟩ :: Γ))
    (hsplit : CtxSplit Γ Δ Θ') (hr : HasAffineType Δ r A) :
    HasAffineType Θ' (Term.subst t x r) B := by
  induction ht generalizing Γ Δ Θ' with
  | @var Θ₁ y B₁ hok hmem =>
    have hcons : (⟨x, A⟩ :: Γ).NodupKeys := (List.perm_nodupKeys hp).mp hok
    have hmem' : ⟨y, B₁⟩ ∈ ⟨x, A⟩ :: Γ := hp.subset hmem
    rcases List.mem_cons.mp hmem' with hEq | htl
    · cases hEq
      have hok' : (Δ ++ Γ).NodupKeys :=
        (List.perm_nodupKeys (hsplit.2.trans List.perm_append_comm)).mp hsplit.1
      simpa using (hr.weaken hok').perm (List.perm_append_comm.trans hsplit.2.symm)
    · have hne : x ≠ y := by
        rintro rfl
        exact (List.nodupKeys_cons.mp hcons).1 (List.mem_keys.mpr ⟨B₁, htl⟩)
      simp only [Term.subst_fvar, hne, ↓reduceIte]
      exact HasAffineType.var hsplit.1 (hsplit.2.symm.subset (List.mem_append_left Δ htl))
  | @abs L Θ₁ t₁ B₁ B₂ _ ih =>
    refine HasAffineType.abs
      (L ∪ {x} ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom Θ') fun y hy ↦ ?_
    simp only [Finset.mem_union, Finset.mem_singleton,
      mem_ctxDom_iff, not_or] at hy
    rw [← Term.subst_open_var t₁ r (Ne.symm hy.1.2) hr.lc]
    have hperm : (⟨y, B₁⟩ :: Θ₁).Perm (⟨x, A⟩ :: ⟨y, B₁⟩ :: Γ) :=
      (hp.cons _).trans (List.Perm.swap _ _ Γ)
    have hsplit' : CtxSplit (⟨y, B₁⟩ :: Γ) Δ (⟨y, B₁⟩ :: Θ') :=
      ⟨List.nodupKeys_cons.mpr ⟨hy.2, hsplit.1⟩, hsplit.2.cons _⟩
    exact ih y hy.1.1 hperm hsplit' hr
  | @app S₁ S₂ Θ₁ fn arg B₁ B₂ hsp hfn harg ih1 ih2 =>
    rcases hsp.extract_mem hp with
      ⟨S₁', hS₁', hx2, hsp'⟩ | ⟨S₂', hS₂', hx1, hsp'⟩
    · have hxarg : x ∉ arg.fv := by
        intro hxmem
        have hsub := harg.fv_subset hxmem
        simp only [mem_ctxDom_iff] at hsub
        exact hx2 hsub
      rw [Term.subst_app, Term.subst_fresh arg hxarg]
      have hperm : Θ'.Perm ((S₁' ++ Δ) ++ S₂) :=
        (hsplit.2.trans (hsp'.2.append_right Δ)).trans (by
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left S₁' List.perm_append_comm)
      have hok1d : (S₁' ++ Δ).NodupKeys :=
        (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm).mp hsplit.1)).1
      exact HasAffineType.app ⟨hsplit.1, hperm⟩ (ih1 hS₁' ⟨hok1d, List.Perm.refl _⟩ hr) harg
    · have hxfn : x ∉ fn.fv := by
        intro hxmem
        have hsub := hfn.fv_subset hxmem
        simp only [mem_ctxDom_iff] at hsub
        exact hx1 hsub
      rw [Term.subst_app, Term.subst_fresh fn hxfn]
      have hperm : Θ'.Perm (S₁ ++ (S₂' ++ Δ)) := by
        rw [← List.append_assoc]
        exact hsplit.2.trans (hsp'.2.append_right Δ)
      have hok2d : (S₂' ++ Δ).NodupKeys :=
        (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm).mp hsplit.1)).2.1
      exact HasAffineType.app ⟨hsplit.1, hperm⟩ hfn (ih2 hS₂' ⟨hok2d, List.Perm.refl _⟩ hr)
  | one _ => exact HasAffineType.one hsplit.1
  | zero _ => exact HasAffineType.zero hsplit.1
  | coin _ => exact HasAffineType.coin hsplit.1
  | @ite S₁ S₂ S₃ S₂₃ Θ₁ c u v B' hs1 hs2 hc hu hv ih1 ih2 ih3 =>
    rcases hs1.extract_mem hp with
      ⟨S₁', hS₁', hx23, hs1'⟩ | ⟨S₂₃', hS₂₃', hx1, hs1'⟩
    · have hxu : x ∉ u.fv := by
        intro hxmem
        have hsub := hu.fv_subset hxmem
        simp only [mem_ctxDom_iff] at hsub
        have hmem23 : x ∈ (S₂ ++ S₃).keys := by
          rw [List.keys_append, List.mem_append]; exact Or.inl hsub
        exact hx23 ((hs2.2.map Sigma.fst).symm.subset hmem23)
      have hxv : x ∉ v.fv := by
        intro hxmem
        have hsub := hv.fv_subset hxmem
        simp only [mem_ctxDom_iff] at hsub
        have hmem23 : x ∈ (S₂ ++ S₃).keys := by
          rw [List.keys_append, List.mem_append]; exact Or.inr hsub
        exact hx23 ((hs2.2.map Sigma.fst).symm.subset hmem23)
      rw [Term.subst_ite, Term.subst_fresh u hxu, Term.subst_fresh v hxv]
      have hperm : Θ'.Perm ((S₁' ++ Δ) ++ S₂₃) :=
        (hsplit.2.trans (hs1'.2.append_right Δ)).trans (by
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left S₁' List.perm_append_comm)
      have hok1d : (S₁' ++ Δ).NodupKeys :=
        (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm).mp hsplit.1)).1
      exact HasAffineType.ite ⟨hsplit.1, hperm⟩ hs2
        (ih1 hS₁' ⟨hok1d, List.Perm.refl _⟩ hr) hu hv
    · have hxc : x ∉ c.fv := by
        intro hxmem
        have hsub := hc.fv_subset hxmem
        simp only [mem_ctxDom_iff] at hsub
        exact hx1 hsub
      rcases hs2.extract_mem hS₂₃' with
        ⟨S₂', hS₂', hx3, hs2'⟩ | ⟨S₃', hS₃', hx2, hs2'⟩
      · have hxv : x ∉ v.fv := by
          intro hxmem
          have hsub := hv.fv_subset hxmem
          simp only [mem_ctxDom_iff] at hsub
          exact hx3 hsub
        rw [Term.subst_ite, Term.subst_fresh c hxc, Term.subst_fresh v hxv]
        have hperm1 : Θ'.Perm (S₁ ++ (S₂₃' ++ Δ)) := by
          rw [← List.append_assoc]
          exact hsplit.2.trans (hs1'.2.append_right Δ)
        have hok23d : (S₂₃' ++ Δ).NodupKeys :=
          (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm1).mp hsplit.1)).2.1
        have hperm2 : (S₂₃' ++ Δ).Perm ((S₂' ++ Δ) ++ S₃) :=
          (hs2'.2.append_right Δ).trans (by
            rw [List.append_assoc, List.append_assoc]
            exact List.Perm.append_left S₂' List.perm_append_comm)
        have hok2d : (S₂' ++ Δ).NodupKeys :=
          (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm2).mp hok23d)).1
        exact HasAffineType.ite ⟨hsplit.1, hperm1⟩ ⟨hok23d, hperm2⟩ hc
          (ih2 hS₂' ⟨hok2d, List.Perm.refl _⟩ hr) hv
      · have hxu : x ∉ u.fv := by
          intro hxmem
          have hsub := hu.fv_subset hxmem
          simp only [mem_ctxDom_iff] at hsub
          exact hx2 hsub
        rw [Term.subst_ite, Term.subst_fresh c hxc, Term.subst_fresh u hxu]
        have hperm1 : Θ'.Perm (S₁ ++ (S₂₃' ++ Δ)) := by
          rw [← List.append_assoc]
          exact hsplit.2.trans (hs1'.2.append_right Δ)
        have hok23d : (S₂₃' ++ Δ).NodupKeys :=
          (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm1).mp hsplit.1)).2.1
        have hperm2 : (S₂₃' ++ Δ).Perm (S₂ ++ (S₃' ++ Δ)) := by
          rw [← List.append_assoc]
          exact hs2'.2.append_right Δ
        have hok3d : (S₃' ++ Δ).NodupKeys :=
          (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm2).mp hok23d)).2.1
        exact HasAffineType.ite ⟨hsplit.1, hperm1⟩ ⟨hok23d, hperm2⟩ hc hu
          (ih3 hS₃' ⟨hok3d, List.Perm.refl _⟩ hr)

/-- Type preservation for opening in `HasAffineType`. -/
theorem HasAffineType.preservation_open [Cslib.HasFresh Var]
    {L : Finset Var} {Γ Δ Θ : Ctx Var} {t r : Term Var} {A B : Ty}
    (hsplit : CtxSplit Γ Δ Θ)
    (ht : ∀ x ∉ L, HasAffineType (⟨x, A⟩ :: Γ) (Term.open' t (Term.fvar x)) B)
    (hr : HasAffineType Δ r A) :
    HasAffineType Θ (Term.open' t r) B := by
  classical
  obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ t.fv)
  simp only [Finset.mem_union, not_or] at hx
  rw [Term.subst_intro t r hx.2 hr.lc]
  exact (ht x hx.1).subst (List.Perm.refl _) hsplit hr

/-- Subject reduction for affine $\lambda_\circ$. -/
theorem HasAffineType.subject_reduction [Cslib.HasFresh Var]
    {Γ : Ctx Var} {t r : Term Var} {A : Ty} {μ : PMF (Term Var)}
    (ht : HasAffineType Γ t A) (hstep : Step t μ) (hr : r ∈ μ.support) :
    HasAffineType Γ r A := by
  classical
  induction ht generalizing r μ with
  | var _ _ => cases hstep
  | @abs L Γ t A B hbody ih =>
    cases hstep with
    | @abs_det L' _ t' hstep' =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      refine HasAffineType.abs (L ∪ L') fun x hx ↦ ?_
      simp only [Finset.mem_union, not_or] at hx
      exact ih x hx.1 (hstep' x hx.2) (by simp)
    | @abs_coin L' _ t₁ t₀ hstep' =>
      rw [support_halfPMF] at hr
      rcases hr with rfl | rfl <;>
      · refine HasAffineType.abs (L ∪ L') fun x hx ↦ ?_
        simp only [Finset.mem_union, not_or] at hx
        exact ih x hx.1 (hstep' x hx.2) (by simp)
  | @app Γ Δ Θ fn arg A B hsplit hfn harg ih1 ih2 =>
    cases hstep with
    | beta _ _ =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      cases hfn with
      | abs L hbody => exact HasAffineType.preservation_open hsplit hbody harg
    | app_left h1 _ =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨u, hu, rfl⟩ := hr
      exact HasAffineType.app hsplit (ih1 h1 hu) harg
    | app_right _ h2 =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨u, hu, rfl⟩ := hr
      exact HasAffineType.app hsplit hfn (ih2 h2 hu)
  | one _ => cases hstep
  | zero _ => cases hstep
  | coin hok =>
    cases hstep with
    | coin =>
      rw [support_coinPMF] at hr
      rcases hr with rfl | rfl
      · exact HasAffineType.one hok
      · exact HasAffineType.zero hok
  | @ite Γ Δ₁ Δ₂ Δ₁₂ Θ c u v A hs1 hs2 hc hu hv ih1 ih2 ih3 =>
    cases hstep with
    | ite_one _ _ =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      have hperm : Θ.Perm (Δ₁ ++ (Δ₂ ++ Γ)) := by
        rw [← List.append_assoc]
        exact (hs1.2.trans List.perm_append_comm).trans (hs2.2.append_right Γ)
      have hok : (Δ₁ ++ (Δ₂ ++ Γ)).NodupKeys := (List.perm_nodupKeys hperm).mp hs1.1
      exact (hu.weaken hok).perm hperm.symm
    | ite_zero _ _ =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      have hperm : Θ.Perm (Δ₂ ++ (Δ₁ ++ Γ)) := by
        rw [← List.append_assoc]
        exact ((hs1.2.trans List.perm_append_comm).trans (hs2.2.append_right Γ)).trans
          (List.perm_append_comm.append_right Γ)
      have hok : (Δ₂ ++ (Δ₁ ++ Γ)).NodupKeys := (List.perm_nodupKeys hperm).mp hs1.1
      exact (hv.weaken hok).perm hperm.symm
    | ite_cond h1 _ _ =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      exact HasAffineType.ite hs1 hs2 (ih1 h1 hw) hu hv
    | ite_then _ h2 _ =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      exact HasAffineType.ite hs1 hs2 hc (ih2 h2 hw) hv
    | ite_else _ _ h3 =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      exact HasAffineType.ite hs1 hs2 hc hu (ih3 h3 hw)

/-- Substitution lemma for `HasSubAffineType`. -/
theorem HasSubAffineType.subst [DecidableEq Var] [Cslib.HasFresh Var]
    {Γ Δ Θ Θ' : Ctx Var} {x : Var} {t r : Term Var} {A B : Ty}
    (ht : HasSubAffineType Θ t B) (hp : Θ.Perm (⟨x, A⟩ :: Γ))
    (hsplit : CtxSplit Γ Δ Θ') (hr : HasSubAffineType Δ r A) :
    HasSubAffineType Θ' (Term.subst t x r) B := by
  induction ht generalizing Γ Δ Θ' with
  | @var Θ₁ y B₁ hok hmem =>
    have hcons : (⟨x, A⟩ :: Γ).NodupKeys := (List.perm_nodupKeys hp).mp hok
    have hmem' : ⟨y, B₁⟩ ∈ ⟨x, A⟩ :: Γ := hp.subset hmem
    rcases List.mem_cons.mp hmem' with hEq | htl
    · cases hEq
      have hok' : (Δ ++ Γ).NodupKeys :=
        (List.perm_nodupKeys (hsplit.2.trans List.perm_append_comm)).mp hsplit.1
      simpa using (hr.weaken hok').perm (List.perm_append_comm.trans hsplit.2.symm)
    · have hne : x ≠ y := by
        rintro rfl
        exact (List.nodupKeys_cons.mp hcons).1 (List.mem_keys.mpr ⟨B₁, htl⟩)
      simp only [Term.subst_fvar, hne, ↓reduceIte]
      exact HasSubAffineType.var hsplit.1 (hsplit.2.symm.subset (List.mem_append_left Δ htl))
  | @abs L Θ₁ t₁ B₁ B₂ _ ih =>
    refine HasSubAffineType.abs
      (L ∪ {x} ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom Θ') fun y hy ↦ ?_
    simp only [Finset.mem_union, Finset.mem_singleton,
      mem_ctxDom_iff, not_or] at hy
    rw [← Term.subst_open_var t₁ r (Ne.symm hy.1.2) hr.lc]
    have hperm : (⟨y, B₁⟩ :: Θ₁).Perm (⟨x, A⟩ :: ⟨y, B₁⟩ :: Γ) :=
      (hp.cons _).trans (List.Perm.swap _ _ Γ)
    have hsplit' : CtxSplit (⟨y, B₁⟩ :: Γ) Δ (⟨y, B₁⟩ :: Θ') :=
      ⟨List.nodupKeys_cons.mpr ⟨hy.2, hsplit.1⟩, hsplit.2.cons _⟩
    exact ih y hy.1.1 hperm hsplit' hr
  | @app S₁ S₂ Θ₁ fn arg B₁ B₂ hsp hfn harg ih1 ih2 =>
    rcases hsp.extract_mem hp with
      ⟨S₁', hS₁', hx2, hsp'⟩ | ⟨S₂', hS₂', hx1, hsp'⟩
    · have hxarg : x ∉ arg.fv := by
        intro hxmem
        have hsub := harg.fv_subset hxmem
        simp only [mem_ctxDom_iff] at hsub
        exact hx2 hsub
      rw [Term.subst_app, Term.subst_fresh arg hxarg]
      have hperm : Θ'.Perm ((S₁' ++ Δ) ++ S₂) :=
        (hsplit.2.trans (hsp'.2.append_right Δ)).trans (by
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left S₁' List.perm_append_comm)
      have hok1d : (S₁' ++ Δ).NodupKeys :=
        (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm).mp hsplit.1)).1
      exact HasSubAffineType.app ⟨hsplit.1, hperm⟩ (ih1 hS₁' ⟨hok1d, List.Perm.refl _⟩ hr) harg
    · have hxfn : x ∉ fn.fv := by
        intro hxmem
        have hsub := hfn.fv_subset hxmem
        simp only [mem_ctxDom_iff] at hsub
        exact hx1 hsub
      rw [Term.subst_app, Term.subst_fresh fn hxfn]
      have hperm : Θ'.Perm (S₁ ++ (S₂' ++ Δ)) := by
        rw [← List.append_assoc]
        exact hsplit.2.trans (hsp'.2.append_right Δ)
      have hok2d : (S₂' ++ Δ).NodupKeys :=
        (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm).mp hsplit.1)).2.1
      exact HasSubAffineType.app ⟨hsplit.1, hperm⟩ hfn (ih2 hS₂' ⟨hok2d, List.Perm.refl _⟩ hr)
  | one _ => exact HasSubAffineType.one hsplit.1
  | zero _ => exact HasSubAffineType.zero hsplit.1
  | coin _ => exact HasSubAffineType.coin hsplit.1
  | @ite S₁ S₂ Θ₁ c u v B' hsp hc hu hv ih1 ih2 ih3 =>
    rcases hsp.extract_mem hp with
      ⟨S₁', hS₁', hx2, hsp'⟩ | ⟨S₂', hS₂', hx1, hsp'⟩
    · have hxu : x ∉ u.fv := by
        intro hxmem
        have hsub := hu.fv_subset hxmem
        simp only [mem_ctxDom_iff] at hsub
        exact hx2 hsub
      have hxv : x ∉ v.fv := by
        intro hxmem
        have hsub := hv.fv_subset hxmem
        simp only [mem_ctxDom_iff] at hsub
        exact hx2 hsub
      rw [Term.subst_ite, Term.subst_fresh u hxu, Term.subst_fresh v hxv]
      have hperm : Θ'.Perm ((S₁' ++ Δ) ++ S₂) :=
        (hsplit.2.trans (hsp'.2.append_right Δ)).trans (by
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left S₁' List.perm_append_comm)
      have hok1d : (S₁' ++ Δ).NodupKeys :=
        (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm).mp hsplit.1)).1
      exact HasSubAffineType.ite ⟨hsplit.1, hperm⟩ (ih1 hS₁' ⟨hok1d, List.Perm.refl _⟩ hr) hu hv
    · have hxc : x ∉ c.fv := by
        intro hxmem
        have hsub := hc.fv_subset hxmem
        simp only [mem_ctxDom_iff] at hsub
        exact hx1 hsub
      rw [Term.subst_ite, Term.subst_fresh c hxc]
      have hperm : Θ'.Perm (S₁ ++ (S₂' ++ Δ)) := by
        rw [← List.append_assoc]
        exact hsplit.2.trans (hsp'.2.append_right Δ)
      have hok2d : (S₂' ++ Δ).NodupKeys :=
        (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm).mp hsplit.1)).2.1
      exact HasSubAffineType.ite ⟨hsplit.1, hperm⟩ hc
        (ih2 hS₂' ⟨hok2d, List.Perm.refl _⟩ hr)
        (ih3 hS₂' ⟨hok2d, List.Perm.refl _⟩ hr)

/-- Type preservation for opening in `HasSubAffineType`. -/
theorem HasSubAffineType.preservation_open [Cslib.HasFresh Var]
    {L : Finset Var} {Γ Δ Θ : Ctx Var} {t r : Term Var} {A B : Ty}
    (hsplit : CtxSplit Γ Δ Θ)
    (ht : ∀ x ∉ L, HasSubAffineType (⟨x, A⟩ :: Γ) (Term.open' t (Term.fvar x)) B)
    (hr : HasSubAffineType Δ r A) :
    HasSubAffineType Θ (Term.open' t r) B := by
  classical
  obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ t.fv)
  simp only [Finset.mem_union, not_or] at hx
  rw [Term.subst_intro t r hx.2 hr.lc]
  exact (ht x hx.1).subst (List.Perm.refl _) hsplit hr

/-- Subject reduction for sub-affine $\lambda_\circ$. -/
theorem HasSubAffineType.subject_reduction [Cslib.HasFresh Var]
    {Γ : Ctx Var} {t r : Term Var} {A : Ty} {μ : PMF (Term Var)}
    (ht : HasSubAffineType Γ t A) (hstep : Step t μ) (hr : r ∈ μ.support) :
    HasSubAffineType Γ r A := by
  classical
  induction ht generalizing r μ with
  | var _ _ => cases hstep
  | @abs L Γ t A B hbody ih =>
    cases hstep with
    | @abs_det L' _ t' hstep' =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      refine HasSubAffineType.abs (L ∪ L') fun x hx ↦ ?_
      simp only [Finset.mem_union, not_or] at hx
      exact ih x hx.1 (hstep' x hx.2) (by simp)
    | @abs_coin L' _ t₁ t₀ hstep' =>
      rw [support_halfPMF] at hr
      rcases hr with rfl | rfl <;>
      · refine HasSubAffineType.abs (L ∪ L') fun x hx ↦ ?_
        simp only [Finset.mem_union, not_or] at hx
        exact ih x hx.1 (hstep' x hx.2) (by simp)
  | @app Γ Δ Θ fn arg A B hsplit hfn harg ih1 ih2 =>
    cases hstep with
    | beta _ _ =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      cases hfn with
      | abs L hbody => exact HasSubAffineType.preservation_open hsplit hbody harg
    | app_left h1 _ =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨u, hu, rfl⟩ := hr
      exact HasSubAffineType.app hsplit (ih1 h1 hu) harg
    | app_right _ h2 =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨u, hu, rfl⟩ := hr
      exact HasSubAffineType.app hsplit hfn (ih2 h2 hu)
  | one _ => cases hstep
  | zero _ => cases hstep
  | coin hok =>
    cases hstep with
    | coin =>
      rw [support_coinPMF] at hr
      rcases hr with rfl | rfl
      · exact HasSubAffineType.one hok
      · exact HasSubAffineType.zero hok
  | @ite Γ Δ Θ c u v A hs hc hu hv ih1 ih2 ih3 =>
    cases hstep with
    | ite_one _ _ =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      have hperm : Θ.Perm (Δ ++ Γ) := hs.2.trans List.perm_append_comm
      have hok : (Δ ++ Γ).NodupKeys := (List.perm_nodupKeys hperm).mp hs.1
      exact (hu.weaken hok).perm hperm.symm
    | ite_zero _ _ =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      have hperm : Θ.Perm (Δ ++ Γ) := hs.2.trans List.perm_append_comm
      have hok : (Δ ++ Γ).NodupKeys := (List.perm_nodupKeys hperm).mp hs.1
      exact (hv.weaken hok).perm hperm.symm
    | ite_cond h1 _ _ =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      exact HasSubAffineType.ite hs (ih1 h1 hw) hu hv
    | ite_then _ h2 _ =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      exact HasSubAffineType.ite hs hc (ih2 h2 hw) hv
    | ite_else _ _ h3 =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      exact HasSubAffineType.ite hs hc hu (ih3 h3 hw)

/-! ### Canonical Forms for Closed Normal Typed Terms -/

/-- Combined canonical forms for closed normal simply-typed terms:
boolean terms are `1` or `0`; arrow terms are lambda abstractions. -/
private theorem canonical_forms_aux {Γ : Ctx Var} {t : Term Var} {A : Ty}
    (ht : HasType Γ t A) (hΓ : Γ = []) (hn : Relation.Normal (BaseRed (Var := Var)) t) :
    match A with
    | .base () => t = Term.one ∨ t = Term.zero
    | .arrow _ _ => ∃ body, t = Term.abs body := by
  induction ht with
  | var _ hmem => subst hΓ; cases hmem
  | abs _ _ => exact ⟨_, rfl⟩
  | @app Γ' fn arg C D hfn harg ih1 _ =>
    subst hΓ
    have hfn_norm : Relation.Normal (BaseRed (Var := Var)) fn := by
      rw [normal_baseRel_iff] at hn ⊢
      intro μ hstep
      exact hn _ (Step.app_left hstep harg.lc)
    obtain ⟨body, rfl⟩ := ih1 rfl hfn_norm
    exact ((normal_baseRel_iff _ _).mp hn _ (Step.beta hfn.lc harg.lc)).elim
  | one _ => exact Or.inl rfl
  | zero _ => exact Or.inr rfl
  | coin _ => exact ((normal_baseRel_iff _ _).mp hn _ Step.coin).elim
  | @ite Γ' c u v C hc hu hv ih1 _ _ =>
    subst hΓ
    have hc_norm : Relation.Normal (BaseRed (Var := Var)) c := by
      rw [normal_baseRel_iff] at hn ⊢
      intro μ hstep
      exact hn _ (Step.ite_cond hstep hu.lc hv.lc)
    rcases ih1 rfl hc_norm with rfl | rfl
    · exact ((normal_baseRel_iff _ _).mp hn _ (Step.ite_one hu.lc hv.lc)).elim
    · exact ((normal_baseRel_iff _ _).mp hn _ (Step.ite_zero hu.lc hv.lc)).elim

/-- Closed normal forms of boolean type `𝔹` are `1` or `0`. -/
theorem canonical_bool {t : Term Var} (ht : HasType [] t Ty.bool)
    (hn : Relation.Normal (BaseRed (Var := Var)) t) :
    t = Term.one ∨ t = Term.zero :=
  canonical_forms_aux ht rfl hn

/-- Closed normal forms of arrow type `A → B` are lambda abstractions. -/
theorem canonical_arrow {t : Term Var} {A B : Ty} (ht : HasType [] t (.arrow A B))
    (hn : Relation.Normal (BaseRed (Var := Var)) t) :
    ∃ body, t = Term.abs body :=
  canonical_forms_aux ht rfl hn

/-- The Figure 1 counterexample term `(λx. λy. y x x) ○` is well-typed in simply typed
$\lambda_\circ$ with type `(𝔹 → 𝔹 → 𝔹) → 𝔹`. -/
theorem counterexampleTerm_hasType :
    HasType [] counterexampleTerm
      (.arrow (.arrow Ty.bool (.arrow Ty.bool Ty.bool)) Ty.bool) := by
  refine HasType.app ?_ (HasType.coin List.nodupKeys_nil)
  refine HasType.abs ∅ fun x _ ↦ ?_
  simp only [Term.open'_abs, Term.openRec_app, Term.openRec_bvar,
    show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  refine HasType.abs {x} fun y hy ↦ ?_
  have hyx : y ≠ x := by simpa using hy
  have hok : ([⟨y, .arrow Ty.bool (.arrow Ty.bool Ty.bool)⟩, ⟨x, Ty.bool⟩] : Ctx ℕ).NodupKeys := by
    simp [hyx]
  simp only [Term.open'_app, Term.open'_bvar, Term.open'_fvar, ↓reduceIte]
  have hy_ty : HasType [⟨y, .arrow Ty.bool (.arrow Ty.bool Ty.bool)⟩, ⟨x, Ty.bool⟩] (Term.fvar y)
      (.arrow Ty.bool (.arrow Ty.bool Ty.bool)) := HasType.var hok (by simp)
  have hx_ty : HasType [⟨y, .arrow Ty.bool (.arrow Ty.bool Ty.bool)⟩, ⟨x, Ty.bool⟩] (Term.fvar x)
      Ty.bool := HasType.var hok (by simp)
  exact HasType.app (HasType.app hy_ty hx_ty) hx_ty

end TypeSystems

end Papers.arxiv_2106_06633
