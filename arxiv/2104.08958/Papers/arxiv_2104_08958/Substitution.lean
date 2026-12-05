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

public import Papers.arxiv_2104_08958.TupleSubst

/-!
# BTT Parallel Substitution Semantics and Projection Head Properties

This module proves semantic substitution laws for Bourbaki Type Theory (`arXiv:2104.08958`):
unconditional substitution for `isoDepth = 0` expressions and for tuple-expression substitutions
(including all variable renamings, `swap01`, and `saTransform` substitutions) at arbitrary
isomorphism depth, together with semantic preservation under `projHead`.

## Main definitions

- `IsoTree.hasSort`: detects sort bijection leaves inside an `IsoTree`.
- `IsoTreeEquiv`: equivalence of `IsoTree`s modulo restructuring sort-free subtrees.

## Main results

- `eval_psubst_of_isoDepth_zero`: parallel substitution law for `isoDepth = 0` expressions.
- `eval_psubst_of_isTuple`: parallel substitution law for tuple-expression substitutions at
  arbitrary `isoDepth`.
- `eval_swap01`: environment-swap law for `swap01`.
- `mem_unSetVal_projHead`: set membership preservation under `projHead`.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1, 3.4, and 4.1.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section SubstitutionSemantics

/-- `IsoTree.hasSort` detects whether an `IsoTree` contains any `.sort` leaf. -/
def IsoTree.hasSort : IsoTree.{u} → Bool
  | .fixed _ _ => false
  | .sort _ _ _ => true
  | .pair t₁ t₂ => t₁.hasSort || t₂.hasSort

private lemma IsoTree.hasSort_fst {t : IsoTree.{u}} (h : t.hasSort = false) :
    t.fst.hasSort = false := by
  cases t with
  | fixed _ _ => rfl
  | sort _ _ _ => simp [IsoTree.hasSort] at h
  | pair t₁ t₂ =>
    change t₁.hasSort = false
    simp only [IsoTree.hasSort, Bool.or_eq_false_iff] at h
    exact h.1

private lemma IsoTree.hasSort_snd {t : IsoTree.{u}} (h : t.hasSort = false) :
    t.snd.hasSort = false := by
  cases t with
  | fixed _ _ => rfl
  | sort _ _ _ => simp [IsoTree.hasSort] at h
  | pair t₁ t₂ =>
    change t₂.hasSort = false
    simp only [IsoTree.hasSort, Bool.or_eq_false_iff] at h
    exact h.2

/-- Equivalence of `IsoTree`s modulo restructuring sort-free subtrees. -/
inductive IsoTreeEquiv : IsoTree.{u} → IsoTree.{u} → Prop where
  /-- Any two sort-free trees are equivalent for transport. -/
  | noSort {t₁ t₂ : IsoTree.{u}} : t₁.hasSort = false → t₂.hasSort = false → IsoTreeEquiv t₁ t₂
  /-- Identical sort leaves are equivalent. -/
  | sort (A₁ A₂ f : ZFSet.{u}) : IsoTreeEquiv (.sort A₁ A₂ f) (.sort A₁ A₂ f)
  /-- Componentwise pair congruence. -/
  | pair {a₁ a₂ b₁ b₂ : IsoTree.{u}} :
      IsoTreeEquiv a₁ a₂ → IsoTreeEquiv b₁ b₂ → IsoTreeEquiv (.pair a₁ b₁) (.pair a₂ b₂)

private lemma isoTreeEquiv_refl : ∀ t : IsoTree.{u}, IsoTreeEquiv t t
  | .fixed _ _ => .noSort rfl rfl
  | .sort A₁ A₂ f => .sort A₁ A₂ f
  | .pair a b => .pair (isoTreeEquiv_refl a) (isoTreeEquiv_refl b)

private lemma isoTreeEquiv_fst {t₁ t₂ : IsoTree.{u}} (h : IsoTreeEquiv t₁ t₂) :
    IsoTreeEquiv t₁.fst t₂.fst := by
  cases h with
  | noSort h1 h2 => exact .noSort (IsoTree.hasSort_fst h1) (IsoTree.hasSort_fst h2)
  | sort _ _ _ => exact .noSort rfl rfl
  | pair ha _ => exact ha

private lemma isoTreeEquiv_snd {t₁ t₂ : IsoTree.{u}} (h : IsoTreeEquiv t₁ t₂) :
    IsoTreeEquiv t₁.snd t₂.snd := by
  cases h with
  | noSort h1 h2 => exact .noSort (IsoTree.hasSort_snd h1) (IsoTree.hasSort_snd h2)
  | sort _ _ _ => exact .noSort rfl rfl
  | pair _ hb => exact hb

private lemma applyIsoProj_eq_of_isoTreeEquiv {θ₁ θ₂ : IsoEnv.{u}} {e₁ e₂ : Expr}
    (h : IsoTreeEquiv (isoProj θ₁ e₁) (isoProj θ₂ e₂)) (y : ZFSet.{u}) :
    applyIsoProj θ₁ e₁ y = applyIsoProj θ₂ e₂ y := by
  generalize hp1 : isoProj θ₁ e₁ = t₁ at h
  generalize hp2 : isoProj θ₂ e₂ = t₂ at h
  cases h with
  | noSort h1 h2 =>
    have hn1 : ∀ A₁ A₂ f, isoProj θ₁ e₁ ≠ .sort A₁ A₂ f := fun _ _ _ he ↦ by
      rw [he] at hp1; subst hp1; simp [IsoTree.hasSort] at h1
    have hn2 : ∀ A₁ A₂ f, isoProj θ₂ e₂ ≠ .sort A₁ A₂ f := fun _ _ _ he ↦ by
      rw [he] at hp2; subst hp2; simp [IsoTree.hasSort] at h2
    rw [applyIsoProj_of_not_sort hn1, applyIsoProj_of_not_sort hn2]
  | sort A₁ A₂ f =>
    rw [applyIsoProj_sort hp1, applyIsoProj_sort hp2]
  | pair _ _ =>
    have hn1 : ∀ A₁ A₂ f, isoProj θ₁ e₁ ≠ .sort A₁ A₂ f := fun _ _ _ he ↦ by
      rw [he] at hp1; cases hp1
    have hn2 : ∀ A₁ A₂ f, isoProj θ₂ e₂ ≠ .sort A₁ A₂ f := fun _ _ _ he ↦ by
      rw [he] at hp2; cases hp2
    rw [applyIsoProj_of_not_sort hn1, applyIsoProj_of_not_sort hn2]

private lemma isoProj_ofEnv_hasSort (ρ : Env.{u}) : ∀ e : Expr,
    (isoProj (IsoEnv.ofEnv ρ) e).hasSort = false
  | .var _ => rfl
  | .pair a b => by
      simp [isoProj, IsoTree.hasSort, isoProj_ofEnv_hasSort ρ a, isoProj_ofEnv_hasSort ρ b]
  | .fst e => IsoTree.hasSort_fst (isoProj_ofEnv_hasSort ρ e)
  | .snd e => IsoTree.hasSort_snd (isoProj_ofEnv_hasSort ρ e)
  | .setType | .boolType | .boolLit _ | .sigma _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .sub _ _ | .eq _ _ | .isoEq _ _ _ | .forallE _ _ | .existsE _ _ | .notE _ | .orE _ _
  | .andE _ _ | .impE _ _ | .iffE _ _ | .theE _ _ => rfl

private lemma isoProj_cons_shift_one (t : IsoTree.{u}) (θ : IsoEnv.{u}) :
    ∀ e : Expr, isoProj (IsoEnv.cons t θ) (shift 1 0 e) = isoProj θ e
  | .var _ => rfl
  | .pair a b => by
      simp [shift, isoProj, isoProj_cons_shift_one t θ a, isoProj_cons_shift_one t θ b]
  | .fst e => by simp [shift, isoProj, isoProj_cons_shift_one t θ e]
  | .snd e => by simp [shift, isoProj, isoProj_cons_shift_one t θ e]
  | .setType | .boolType | .boolLit _ | .sigma _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .sub _ _ | .eq _ _ | .isoEq _ _ _ | .forallE _ _ | .existsE _ _ | .notE _ | .orE _ _
  | .andE _ _ | .impE _ _ | .iffE _ _ | .theE _ _ => rfl

private lemma isoProj_projHeadFuel_of_isTuple (θ : IsoEnv.{u}) :
    ∀ n {e : Expr}, IsTupleExpr e → isoProj θ (projHeadFuel n e) = isoProj θ e
  | 0, _, _ => rfl
  | _ + 1, .var _, _ => rfl
  | _ + 1, .boolLit _, _ => rfl
  | _ + 1, .pair _ _, _ => rfl
  | n + 1, .fst e, he => by
      simp only [projHeadFuel_succ_fst]
      have ih := isoProj_projHeadFuel_of_isTuple θ n (e := e) he
      have ht := isTupleExpr_projHeadFuel n (e := e) he
      cases h : projHeadFuel n e with
      | pair a b =>
        rw [h] at ih ht
        rw [isoProj_projHeadFuel_of_isTuple θ n ht.1]
        simp only [isoProj_pair, isoProj_fst] at ih ⊢
        rw [← ih]; rfl
      | _ =>
        dsimp only; rw [isoProj_fst, ← h, ih]; rfl
  | n + 1, .snd e, he => by
      simp only [projHeadFuel_succ_snd]
      have ih := isoProj_projHeadFuel_of_isTuple θ n (e := e) he
      have ht := isTupleExpr_projHeadFuel n (e := e) he
      cases h : projHeadFuel n e with
      | pair a b =>
        rw [h] at ih ht
        rw [isoProj_projHeadFuel_of_isTuple θ n ht.2]
        simp only [isoProj_pair, isoProj_snd] at ih ⊢
        rw [← ih]; rfl
      | _ =>
        dsimp only; rw [isoProj_snd, ← h, ih]; rfl
  | _ + 1, .setType, h | _ + 1, .boolType, h | _ + 1, .sigma _ _, h | _ + 1, .pi _ _, h
  | _ + 1, .lam _ _, h | _ + 1, .app _ _, h | _ + 1, .sub _ _, h | _ + 1, .eq _ _, h
  | _ + 1, .isoEq _ _ _, h | _ + 1, .forallE _ _, h | _ + 1, .existsE _ _, h
  | _ + 1, .notE _, h | _ + 1, .orE _ _, h | _ + 1, .andE _ _, h | _ + 1, .impE _ _, h
  | _ + 1, .iffE _ _, h | _ + 1, .theE _ _, h => False.elim h

private lemma isoProj_projHead_of_isTuple (θ : IsoEnv.{u}) {e : Expr} (he : IsTupleExpr e) :
    isoProj θ (projHead e) = isoProj θ e :=
  isoProj_projHeadFuel_of_isTuple θ (exprSize e) he

private lemma isoProj_psubst_equiv {σ : ℕ → Expr} {θ₁ θ₂ : IsoEnv.{u}}
    (hrel : ∀ k, IsoTreeEquiv (isoProj θ₁ (σ k)) (θ₂ k)) :
    ∀ e : Expr, IsoTreeEquiv (isoProj θ₁ (psubst σ e)) (isoProj θ₂ e)
  | .var i => hrel i
  | .pair a b => .pair (isoProj_psubst_equiv hrel a) (isoProj_psubst_equiv hrel b)
  | .fst e => isoTreeEquiv_fst (isoProj_psubst_equiv hrel e)
  | .snd e => isoTreeEquiv_snd (isoProj_psubst_equiv hrel e)
  | .setType | .boolType | .boolLit _ | .sigma _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .sub _ _ | .eq _ _ | .isoEq _ _ _ | .forallE _ _ | .existsE _ _ | .notE _ | .orE _ _
  | .andE _ _ | .impE _ _ | .iffE _ _ | .theE _ _ => .noSort rfl rfl

/-- `eval ρ e` is always an element (`.elem`) whenever `IsTupleExpr e`. -/
theorem eval_eq_elem_of_isTupleExpr (ρ : Env.{u}) {e : Expr} (h : IsTupleExpr e) :
    eval ρ e = .elem (evalElem ρ e) := by
  cases e with
  | var _ => simp [eval_var, evalElem_eq_toElem]
  | boolLit _ => simp [eval_boolLit, evalElem_eq_toElem]
  | pair a b => simp [eval_pair, evalElem_eq_toElem]
  | fst e => simp [eval_fst, evalElem_eq_toElem]
  | snd e => simp [eval_snd, evalElem_eq_toElem]
  | _ => exact False.elim h

/-- `eval_psubst` for `isoDepth = 0` expressions and element-valued substitutions `σ`. -/
theorem eval_psubst_of_isoDepth_zero {ρ : Env.{u}} {σ : ℕ → Expr}
    (hσ : ∀ k, eval ρ (σ k) = .elem (evalElem ρ (σ k))) :
    ∀ {e : Expr}, isoDepth e = 0 →
      eval ρ (psubst σ e) = eval (fun k ↦ evalElem ρ (σ k)) e := by
  have hcons : ∀ (a : ZFSet.{u}) (ρ : Env.{u}) (σ : ℕ → Expr),
      (fun k ↦ evalElem (Env.cons a ρ) (liftSub σ k)) =
        Env.cons a (fun k ↦ evalElem ρ (σ k)) := by
    intro a ρ σ; funext k; cases k with
    | zero => simp [evalElem_eq_toElem, eval_var]
    | succ k => simp [evalElem_shift_one]
  have hlift : ∀ (a : ZFSet.{u}) {ρ : Env.{u}} {σ : ℕ → Expr},
      (∀ k, eval ρ (σ k) = .elem (evalElem ρ (σ k))) →
      ∀ k, eval (Env.cons a ρ) (liftSub σ k) = .elem (evalElem (Env.cons a ρ) (liftSub σ k)) := by
    intro a ρ σ h k; cases k with
    | zero => simp [eval_var, evalElem_eq_toElem]
    | succ k => simp only [liftSub_succ, eval_shift_one, evalElem_shift_one]; exact h k
  intro e he
  induction e generalizing ρ σ with
  | var i => simp only [psubst_var_apply, eval_var]; exact hσ i
  | setType => simp [eval_setType]
  | boolType => simp [eval_boolType]
  | boolLit _ => simp [eval_boolLit]
  | sigma a b iha ihb =>
    have he := Nat.max_eq_zero_iff.mp he
    simp only [psubst_sigma, eval_sigma, iha hσ he.1]
    congr 1; funext x; rw [ihb (hlift x hσ) he.2, hcons]
  | pair a b iha ihb =>
    simp at he
    simp [eval_pair, evalElem_eq_toElem, iha hσ he.1, ihb hσ he.2]
  | fst e ihe =>
    simp at he
    simp [eval_fst, evalElem_eq_toElem, ihe hσ he]
  | snd e ihe =>
    simp at he
    simp [eval_snd, evalElem_eq_toElem, ihe hσ he]
  | pi s u ihs ihu =>
    have he := Nat.max_eq_zero_iff.mp he
    have hu : ∀ x, evalElem (Env.cons x ρ) (psubst (liftSub σ) u) =
        evalElem (Env.cons x (fun k ↦ evalElem ρ (σ k))) u := fun x ↦ by
      rw [evalElem_eq_toElem]; rw [ihu (hlift x hσ) he.2, hcons]; rfl
    simp only [psubst_pi, eval_pi, evalElem_eq_toElem, ihs hσ he.1]
    congr 2; apply congrArg (semPiSet _); funext x
    exact congrArg unSetVal (hu x)
  | lam s e ihs ihe =>
    have he := Nat.max_eq_zero_iff.mp he
    have he' : ∀ x, evalElem (Env.cons x ρ) (psubst (liftSub σ) e) =
        evalElem (Env.cons x (fun k ↦ evalElem ρ (σ k))) e := fun x ↦ by
      rw [evalElem_eq_toElem]; rw [ihe (hlift x hσ) he.2, hcons]; rfl
    simp only [psubst_lam, eval_lam, evalElem_eq_toElem, ihs hσ he.1]
    congr 1; exact mkFunVal_congr fun x _ ↦ he' x
  | app f e ihf ihe =>
    simp at he
    simp [eval_app, evalElem_eq_toElem, ihf hσ he.1, ihe hσ he.2]
  | sub a φ iha ihφ =>
    have he := Nat.max_eq_zero_iff.mp he
    simp only [psubst_sub, eval_sub, iha hσ he.1]
    congr 1; funext x; rw [ihφ (hlift x hσ) he.2, hcons]
  | eq a b iha ihb =>
    simp at he
    simp [eval_eq, evalElem_eq_toElem, iha hσ he.1, ihb hσ he.2]
  | isoEq _ _ _ _ _ _ => simp at he
  | forallE a φ iha ihφ =>
    have he := Nat.max_eq_zero_iff.mp he
    simp only [psubst_forallE, eval_forallE, iha hσ he.1]
    congr 1; apply valProp_congr
    exact forall_congr' fun x ↦ imp_congr_right fun _ ↦ by rw [ihφ (hlift x hσ) he.2, hcons]
  | existsE a φ iha ihφ =>
    have he := Nat.max_eq_zero_iff.mp he
    simp only [psubst_existsE, eval_existsE, iha hσ he.1]
    congr 1; apply valProp_congr
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ by rw [ihφ (hlift x hσ) he.2, hcons]
  | notE φ ihφ =>
    simp at he; simp [eval_notE, ihφ hσ he]
  | orE φ ψ ihφ ihψ =>
    simp at he
    simp [eval_orE, ihφ hσ he.1, ihψ hσ he.2]
  | andE φ ψ ihφ ihψ =>
    simp at he
    simp [eval_andE, ihφ hσ he.1, ihψ hσ he.2]
  | impE φ ψ ihφ ihψ =>
    simp at he
    simp [eval_impE, ihφ hσ he.1, ihψ hσ he.2]
  | iffE φ ψ ihφ ihψ =>
    simp at he
    simp [eval_iffE, ihφ hσ he.1, ihψ hσ he.2]
  | theE s φ ihs ihφ =>
    have he := Nat.max_eq_zero_iff.mp he
    simp only [psubst_theE, eval_theE, ihs hσ he.1]
    congr 1; apply theVal_congr; intro x; rw [ihφ (hlift x hσ) he.2, hcons]

private def NonHeadTag (t : Expr) : Prop :=
  t ≠ .boolType ∧ t ≠ .setType ∧ (∀ v w, t ≠ .sigma v w) ∧ (∀ v w, t ≠ .pi v w)

private lemma nonHeadTag_of_isTuple {t : Expr} (ht : IsTupleExpr t) : NonHeadTag t := by
  cases t with
  | var _ | boolLit _ | pair _ _ | fst _ | snd _ =>
    exact ⟨by simp, by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  | _ => exact False.elim ht

private lemma projHead_fst_of_not_pair {e : Expr} (h : ∀ a b, projHead e ≠ .pair a b) :
    projHead (.fst e) = .fst (projHead e) := by
  rw [projHead_fst]
  cases hp : projHead e with
  | pair a b => exact absurd hp (h a b)
  | _ => rfl

private lemma projHead_snd_of_not_pair {e : Expr} (h : ∀ a b, projHead e ≠ .pair a b) :
    projHead (.snd e) = .snd (projHead e) := by
  rw [projHead_snd]
  cases hp : projHead e with
  | pair a b => exact absurd hp (h a b)
  | _ => rfl

private lemma projHead_psubst_of_isTuple {σ : ℕ → Expr} (hσ : ∀ k, IsTupleExpr (σ k)) :
    ∀ e : Expr,
      match projHead e with
      | .boolType => projHead (psubst σ e) = .boolType
      | .setType => projHead (psubst σ e) = .setType
      | .sigma v w => projHead (psubst σ e) = .sigma (psubst σ v) (psubst (liftSub σ) w)
      | .pi v w => projHead (psubst σ e) = .pi (psubst σ v) (psubst (liftSub σ) w)
      | .pair a b => projHead (psubst σ e) = .pair (psubst σ a) (psubst σ b)
      | e' =>
        NonHeadTag (projHead (psubst σ e)) ∧
        (IsTupleExpr (projHead (psubst σ e)) ∨ ∀ a b, projHead (psubst σ e) ≠ .pair a b) ∧
        ∀ θ : IsoEnv.{u}, isoProj θ (projHead (psubst σ e)) = isoProj θ (psubst σ e') := by
  have nonTag : ∀ t : Expr, t ≠ .boolType → t ≠ .setType → (∀ v w, t ≠ .sigma v w) →
      (∀ v w, t ≠ .pi v w) → NonHeadTag t := fun _ h1 h2 h3 h4 ↦ ⟨h1, h2, h3, h4⟩
  have stepFst : ∀ {e e' : Expr},
      (IsTupleExpr (projHead (psubst σ e)) ∨ ∀ a b, projHead (psubst σ e) ≠ .pair a b) →
      (∀ θ : IsoEnv.{u}, isoProj θ (projHead (psubst σ e)) = isoProj θ (psubst σ e')) →
      NonHeadTag (projHead (.fst (psubst σ e))) ∧
        (IsTupleExpr (projHead (.fst (psubst σ e))) ∨
          ∀ a b, projHead (.fst (psubst σ e)) ≠ .pair a b) ∧
        ∀ θ : IsoEnv.{u}, isoProj θ (projHead (.fst (psubst σ e))) =
          isoProj θ (psubst σ (.fst e')) := by
    intro e e' hpair hiso
    by_cases hpe : ∃ a b, projHead (psubst σ e) = .pair a b
    · obtain ⟨a, b, hpe⟩ := hpe
      rw [projHead_fst, hpe]
      rw [hpe] at hpair
      have hta : IsTupleExpr a := by
        rcases hpair with ht | hnp
        · exact ht.1
        · exact absurd rfl (hnp a b)
      have hpa : IsTupleExpr (projHead a) := isTupleExpr_projHeadFuel _ hta
      refine ⟨nonHeadTag_of_isTuple hpa, Or.inl hpa, fun θ ↦ ?_⟩
      rw [isoProj_projHead_of_isTuple θ hta]
      have h1 := hiso θ; rw [hpe] at h1
      simp [← h1]
    · have hnp : ∀ a b, projHead (psubst σ e) ≠ .pair a b := fun a b h ↦ hpe ⟨a, b, h⟩
      rw [projHead_fst_of_not_pair hnp]
      refine ⟨nonTag _ (by simp) (by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp),
        Or.inr (fun _ _ ↦ by simp), fun θ ↦ ?_⟩
      simp [hiso θ]
  have stepSnd : ∀ {e e' : Expr},
      (IsTupleExpr (projHead (psubst σ e)) ∨ ∀ a b, projHead (psubst σ e) ≠ .pair a b) →
      (∀ θ : IsoEnv.{u}, isoProj θ (projHead (psubst σ e)) = isoProj θ (psubst σ e')) →
      NonHeadTag (projHead (.snd (psubst σ e))) ∧
        (IsTupleExpr (projHead (.snd (psubst σ e))) ∨
          ∀ a b, projHead (.snd (psubst σ e)) ≠ .pair a b) ∧
        ∀ θ : IsoEnv.{u}, isoProj θ (projHead (.snd (psubst σ e))) =
          isoProj θ (psubst σ (.snd e')) := by
    intro e e' hpair hiso
    by_cases hpe : ∃ a b, projHead (psubst σ e) = .pair a b
    · obtain ⟨a, b, hpe⟩ := hpe
      rw [projHead_snd, hpe]
      rw [hpe] at hpair
      have htb : IsTupleExpr b := by
        rcases hpair with ht | hnp
        · exact ht.2
        · exact absurd rfl (hnp a b)
      have hpb : IsTupleExpr (projHead b) := isTupleExpr_projHeadFuel _ htb
      refine ⟨nonHeadTag_of_isTuple hpb, Or.inl hpb, fun θ ↦ ?_⟩
      rw [isoProj_projHead_of_isTuple θ htb]
      have h1 := hiso θ; rw [hpe] at h1
      simp [← h1]
    · have hnp : ∀ a b, projHead (psubst σ e) ≠ .pair a b := fun a b h ↦ hpe ⟨a, b, h⟩
      rw [projHead_snd_of_not_pair hnp]
      refine ⟨nonTag _ (by simp) (by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp),
        Or.inr (fun _ _ ↦ by simp), fun θ ↦ ?_⟩
      simp [hiso θ]
  have aux : ∀ n (e : Expr), exprSize e ≤ n →
      match projHead e with
      | .boolType => projHead (psubst σ e) = .boolType
      | .setType => projHead (psubst σ e) = .setType
      | .sigma v w => projHead (psubst σ e) = .sigma (psubst σ v) (psubst (liftSub σ) w)
      | .pi v w => projHead (psubst σ e) = .pi (psubst σ v) (psubst (liftSub σ) w)
      | .pair a b => projHead (psubst σ e) = .pair (psubst σ a) (psubst σ b)
      | e' =>
        NonHeadTag (projHead (psubst σ e)) ∧
        (IsTupleExpr (projHead (psubst σ e)) ∨ ∀ a b, projHead (psubst σ e) ≠ .pair a b) ∧
        ∀ θ : IsoEnv.{u}, isoProj θ (projHead (psubst σ e)) = isoProj θ (psubst σ e') := by
    intro n; induction n with
    | zero => intro e he; have hp := exprSize_pos e; omega
    | succ n ih =>
      intro e he
      cases e with
      | sub t φ =>
        simp at he
        simp only [projHead_sub, psubst_sub]
        exact ih t (by omega)
      | var i =>
        simp only [projHead_var, psubst_var_apply]
        have ht : IsTupleExpr (projHead (σ i)) := isTupleExpr_projHeadFuel _ (hσ i)
        exact ⟨nonHeadTag_of_isTuple ht, Or.inl ht, fun θ ↦ isoProj_projHead_of_isTuple θ (hσ i)⟩
      | boolType => simp [projHead_boolType]
      | setType => simp [projHead_setType]
      | sigma v w => simp [projHead_sigma]
      | pi v w => simp [projHead_pi]
      | pair a b => simp [projHead_pair]
      | fst e =>
        simp at he
        have ihe := ih e (by omega)
        have hsz := exprSize_projHead_le e
        simp only [psubst_fst]
        rw [projHead_fst (e := e)]
        cases hp : projHead e with
        | pair a b =>
          rw [hp] at ihe hsz; simp at hsz
          rw [projHead_fst, ihe]
          exact ih a (by omega)
        | boolType | setType | sigma _ _ | pi _ _ =>
          rw [hp] at ihe
          exact stepFst (Or.inr (by rw [ihe]; simp)) (fun _ ↦ by simp [ihe])
        | _ =>
          rw [hp] at ihe
          exact stepFst ihe.2.1 ihe.2.2
      | snd e =>
        simp at he
        have ihe := ih e (by omega)
        have hsz := exprSize_projHead_le e
        simp only [psubst_snd]
        rw [projHead_snd (e := e)]
        cases hp : projHead e with
        | pair a b =>
          rw [hp] at ihe hsz; simp at hsz
          rw [projHead_snd, ihe]
          exact ih b (by omega)
        | boolType | setType | sigma _ _ | pi _ _ =>
          rw [hp] at ihe
          exact stepSnd (Or.inr (by rw [ihe]; simp)) (fun _ ↦ by simp [ihe])
        | _ =>
          rw [hp] at ihe
          exact stepSnd ihe.2.1 ihe.2.2
      | boolLit _ | lam _ _ | app _ _ | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _
      | notE _ | orE _ _ | andE _ _ | impE _ _ | iffE _ _ | theE _ _ =>
        exact ⟨nonTag _ (fun h ↦ by cases h) (fun h ↦ by cases h)
            (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h),
          Or.inr (fun _ _ h ↦ by cases h), fun _ ↦ rfl⟩
  intro e; exact aux (exprSize e) e le_rfl

private lemma evalTransport_psubst_of_isTuple {d : ℕ}
    (ih : ∀ (ρ : Env.{u}) (σ : ℕ → Expr) (e : Expr),
      isoDepth e ≤ d → (∀ k, IsTupleExpr (σ k)) →
      eval ρ (psubst σ e) = eval (fun k ↦ evalElem ρ (σ k)) e) :
    ∀ n (σ : ℕ → Expr) (θ₁ θ₂ : IsoEnv.{u}) (s : Expr) (y : ZFSet.{u}),
      exprSize s ≤ n →
      isoDepth s ≤ d →
      (∀ k, IsTupleExpr (σ k)) →
      θ₂.env₁ = (fun k ↦ evalElem θ₁.env₁ (σ k)) →
      θ₂.env₂ = (fun k ↦ evalElem θ₁.env₂ (σ k)) →
      (∀ k, IsoTreeEquiv (isoProj θ₁ (σ k)) (θ₂ k)) →
      evalTransport θ₁ (psubst σ s) y = evalTransport θ₂ s y := by
  have hconsEnv : ∀ (a : ZFSet.{u}) (ρ : Env.{u}) (σ : ℕ → Expr),
      Env.cons a (fun k ↦ evalElem ρ (σ k)) =
        (fun k ↦ evalElem (Env.cons a ρ) (liftSub σ k)) := by
    intro a ρ σ; funext k; cases k with
    | zero => simp [evalElem_eq_toElem, eval_var]
    | succ k => simp [evalElem_shift_one]
  have hconsRel : ∀ (t : IsoTree.{u}) {σ : ℕ → Expr} {θ₁ θ₂ : IsoEnv.{u}},
      t.hasSort = false →
      (∀ k, IsoTreeEquiv (isoProj θ₁ (σ k)) (θ₂ k)) →
      ∀ k, IsoTreeEquiv (isoProj (IsoEnv.cons t θ₁) (liftSub σ k)) (IsoEnv.cons t θ₂ k) := by
    intro t σ θ₁ θ₂ ht hrel k; cases k with
    | zero => exact .noSort ht ht
    | succ k =>
      simp only [liftSub_succ, IsoEnv.cons_succ, isoProj_cons_shift_one]
      exact hrel k
  intro n; induction n with
  | zero => intro _ _ _ s _ hsz; have hp := exprSize_pos s; omega
  | succ n ihn =>
    intro σ θ₁ θ₂ s y hsz hdp hσ he1 he2 hrel
    have hph := projHead_psubst_of_isTuple hσ s
    have hphSz := exprSize_projHead_le s
    have hphDp := le_trans (isoDepth_projHead_le s) hdp
    cases hs : projHead s with
    | boolType =>
      rw [hs] at hph
      rw [evalTransport_boolType θ₁ hph, evalTransport_boolType θ₂ hs]
    | setType =>
      rw [hs] at hph
      rw [evalTransport_setType θ₁ hph, evalTransport_setType θ₂ hs]
    | sigma v w =>
      rw [hs] at hph hphSz hphDp
      simp at hphSz
      simp at hphDp
      rw [evalTransport_sigma θ₁ hph, evalTransport_sigma θ₂ hs]
      have hv := ihn σ θ₁ θ₂ v (fstVal y) (by omega) (by omega) hσ he1 he2 hrel
      rw [hv]; congr 1
      refine ihn (liftSub σ) _ _ w (sndVal y) (by omega) (by omega) (isTupleSub_liftSub hσ)
        ?_ ?_ (hconsRel _ rfl hrel)
      · simp only [IsoEnv.env₁_cons, isoTree_val₁_fixed, he1, hconsEnv]
      · simp only [IsoEnv.env₂_cons, isoTree_val₂_fixed, he2, hconsEnv]
    | pi v w =>
      rw [hs] at hph hphSz hphDp
      simp at hphSz
      simp at hphDp
      rw [evalTransport_pi θ₁ hph, evalTransport_pi θ₂ hs]
      have hv1 : evalElem θ₁.env₁ (psubst σ v) = evalElem θ₂.env₁ v := by
        rw [evalElem_eq_toElem, evalElem_eq_toElem, ih θ₁.env₁ σ v (by omega) hσ, he1]
      have hv2 : evalElem θ₁.env₂ (psubst σ v) = evalElem θ₂.env₂ v := by
        rw [evalElem_eq_toElem, evalElem_eq_toElem, ih θ₁.env₂ σ v (by omega) hσ, he2]
      rw [hv1, hv2]
      apply mkFunVal_congr; intro z' _
      have htv : evalTransport θ₁ (psubst σ v) = evalTransport θ₂ v := by
        funext x; exact ihn σ θ₁ θ₂ v x (by omega) (by omega) hσ he1 he2 hrel
      rw [htv]
      refine ihn (liftSub σ) _ _ w _ (by omega) (by omega) (isTupleSub_liftSub hσ)
        ?_ ?_ (hconsRel _ rfl hrel)
      · simp only [IsoEnv.env₁_cons, isoTree_val₁_fixed, he1, hconsEnv]
      · simp only [IsoEnv.env₂_cons, isoTree_val₂_fixed, he2, hconsEnv]
    | pair a b =>
      rw [hs] at hph
      have h1 := evalTransport_applyIsoProj θ₁ hph
        ⟨by simp, by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩ y
      have h2 := evalTransport_applyIsoProj θ₂ hs
        ⟨by simp, by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩ y
      rw [h1, h2]
      exact applyIsoProj_eq_of_isoTreeEquiv
        (e₁ := .pair (psubst σ a) (psubst σ b)) (e₂ := .pair a b)
        (.pair (isoProj_psubst_equiv hrel a) (isoProj_psubst_equiv hrel b)) y
    | var _ | boolLit _ | fst _ | snd _ | lam _ _ | app _ _ | sub _ _ | eq _ _ | isoEq _ _ _
    | forallE _ _ | existsE _ _ | notE _ | orE _ _ | andE _ _ | impE _ _ | iffE _ _ | theE _ _ =>
      rw [hs] at hph
      rcases hph with ⟨hnot, _, hiso⟩
      have h1 := evalTransport_applyIsoProj θ₁ rfl hnot y
      have h2 := evalTransport_applyIsoProj θ₂ hs
        ⟨by simp, by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩ y
      rw [h1, h2]
      have hrel' : IsoTreeEquiv (isoProj θ₁ (projHead (psubst σ s))) (isoProj θ₂ (projHead s)) := by
        rw [hs, hiso θ₁]
        exact isoProj_psubst_equiv hrel _
      rw [← hs]
      exact applyIsoProj_eq_of_isoTreeEquiv hrel' y

/-- Parallel substitution law for all tuple-expression substitutions (including all renamings,
`shift`, `swap01`, and `saTransform` substitutions) at arbitrary `isoDepth`. -/
theorem eval_psubst_of_isTuple {σ : ℕ → Expr} (hσ : ∀ k, IsTupleExpr (σ k))
    (ρ : Env.{u}) (e : Expr) :
    eval ρ (psubst σ e) = eval (fun k ↦ evalElem ρ (σ k)) e := by
  have hcons : ∀ (a : ZFSet.{u}) (ρ : Env.{u}) (σ : ℕ → Expr),
      (fun k ↦ evalElem (Env.cons a ρ) (liftSub σ k)) =
        Env.cons a (fun k ↦ evalElem ρ (σ k)) := by
    intro a ρ σ; funext k; cases k with
    | zero => simp [evalElem_eq_toElem, eval_var]
    | succ k => simp [evalElem_shift_one]
  have aux : ∀ d (ρ : Env.{u}) (σ : ℕ → Expr) (e : Expr),
      isoDepth e ≤ d → (∀ k, IsTupleExpr (σ k)) →
      eval ρ (psubst σ e) = eval (fun k ↦ evalElem ρ (σ k)) e := by
    intro d; induction d with
    | zero =>
      intro ρ σ e he hσ
      exact eval_psubst_of_isoDepth_zero
        (fun k ↦ eval_eq_elem_of_isTupleExpr ρ (hσ k)) (Nat.eq_zero_of_le_zero he)
    | succ d ihd =>
      intro ρ σ e he hσ
      induction e generalizing ρ σ with
      | var i =>
        simp only [psubst_var_apply, eval_var]
        exact eval_eq_elem_of_isTupleExpr ρ (hσ i)
      | setType => simp [eval_setType]
      | boolType => simp [eval_boolType]
      | boolLit _ => simp [eval_boolLit]
      | sigma a b iha ihb =>
        simp at he
        simp only [psubst_sigma, eval_sigma, iha ρ σ (by omega) hσ]
        congr 1; funext x; rw [ihb (Env.cons x ρ) (liftSub σ) (by omega) (isTupleSub_liftSub hσ),
          hcons]
      | pair a b iha ihb =>
        simp at he
        simp [eval_pair, evalElem_eq_toElem, iha ρ σ (by omega) hσ, ihb ρ σ (by omega) hσ]
      | fst e ihe =>
        simp at he
        simp [eval_fst, evalElem_eq_toElem, ihe ρ σ he hσ]
      | snd e ihe =>
        simp at he
        simp [eval_snd, evalElem_eq_toElem, ihe ρ σ he hσ]
      | pi s u ihs ihu =>
        simp at he
        have hu : ∀ x, evalElem (Env.cons x ρ) (psubst (liftSub σ) u) =
            evalElem (Env.cons x (fun k ↦ evalElem ρ (σ k))) u := fun x ↦ by
          rw [evalElem_eq_toElem]
          rw [ihu (Env.cons x ρ) (liftSub σ) (by omega) (isTupleSub_liftSub hσ), hcons]; rfl
        simp only [psubst_pi, eval_pi, evalElem_eq_toElem, ihs ρ σ (by omega) hσ]
        congr 2; apply congrArg (semPiSet _); funext x
        exact congrArg unSetVal (hu x)
      | lam s e ihs ihe =>
        simp at he
        have he' : ∀ x, evalElem (Env.cons x ρ) (psubst (liftSub σ) e) =
            evalElem (Env.cons x (fun k ↦ evalElem ρ (σ k))) e := fun x ↦ by
          rw [evalElem_eq_toElem]
          rw [ihe (Env.cons x ρ) (liftSub σ) (by omega) (isTupleSub_liftSub hσ), hcons]; rfl
        simp only [psubst_lam, eval_lam, evalElem_eq_toElem, ihs ρ σ (by omega) hσ]
        congr 1; exact mkFunVal_congr fun x _ ↦ he' x
      | app f e ihf ihe =>
        simp at he
        simp [eval_app, evalElem_eq_toElem, ihf ρ σ (by omega) hσ, ihe ρ σ (by omega) hσ]
      | sub a φ iha ihφ =>
        simp at he
        simp only [psubst_sub, eval_sub, iha ρ σ (by omega) hσ]
        congr 1; funext x
        rw [ihφ (Env.cons x ρ) (liftSub σ) (by omega) (isTupleSub_liftSub hσ), hcons]
      | eq a b iha ihb =>
        simp at he
        simp [eval_eq, evalElem_eq_toElem, iha ρ σ (by omega) hσ, ihb ρ σ (by omega) hσ]
      | isoEq τ n m _ _ _ =>
        simp at he
        have hSA := saTransform_psubst_of_isTuple hσ τ
        have hTdp := isoDepth_saTransform τ
        have hn : evalElem ρ (psubst σ n) = evalElem (fun k ↦ evalElem ρ (σ k)) n :=
          congrArg SemVal.toElem (ihd ρ σ n (by omega) hσ)
        have hm : evalElem ρ (psubst σ m) = evalElem (fun k ↦ evalElem ρ (σ k)) m :=
          congrArg SemVal.toElem (ihd ρ σ m (by omega) hσ)
        have hto : ∀ v, evalElem (Env.cons v ρ) (saTransform τ).toSA =
            evalElem (Env.cons v (fun k ↦ evalElem ρ (σ k))) (saTransform τ).toSA := by
          intro v
          have hc := (closedUnder_saTransform τ).1
          have hsub : psubst (liftSub σ) (saTransform τ).toSA = (saTransform τ).toSA :=
            psubst_id_of_closedUnder hc (fun i hi ↦ by
              cases i with
              | zero => rfl
              | succ _ => omega)
          have hev := ihd (Env.cons v ρ) (liftSub σ) (saTransform τ).toSA (by omega)
            (isTupleSub_liftSub hσ)
          rw [hsub, hcons] at hev
          exact congrArg SemVal.toElem hev
        change eval ρ (.isoEq (psubst σ τ) (psubst σ n) (psubst σ m)) = _
        simp only [eval_isoEq, hSA.1, hSA.2.1, hSA.2.2.2.1, hn, hm, hto]
        congr 1; apply valProp_congr
        refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
        have htr := evalTransport_psubst_of_isTuple ihd (exprSize (saTransform τ).sig)
          (liftSub σ)
          (IsoEnv.cons (IsoTree.ofSetPow (saTransform τ).sorts
            (fstVal (evalElem (Env.cons (evalElem (fun k ↦ evalElem ρ (σ k)) n)
              (fun k ↦ evalElem ρ (σ k))) (saTransform τ).toSA))
            (fstVal (evalElem (Env.cons (evalElem (fun k ↦ evalElem ρ (σ k)) m)
              (fun k ↦ evalElem ρ (σ k))) (saTransform τ).toSA)) f) (IsoEnv.ofEnv ρ))
          (IsoEnv.cons (IsoTree.ofSetPow (saTransform τ).sorts
            (fstVal (evalElem (Env.cons (evalElem (fun k ↦ evalElem ρ (σ k)) n)
              (fun k ↦ evalElem ρ (σ k))) (saTransform τ).toSA))
            (fstVal (evalElem (Env.cons (evalElem (fun k ↦ evalElem ρ (σ k)) m)
              (fun k ↦ evalElem ρ (σ k))) (saTransform τ).toSA)) f)
            (IsoEnv.ofEnv (fun k ↦ evalElem ρ (σ k))))
          (saTransform τ).sig
          (sndVal (evalElem (Env.cons (evalElem (fun k ↦ evalElem ρ (σ k)) n)
            (fun k ↦ evalElem ρ (σ k))) (saTransform τ).toSA))
          le_rfl (by omega) (isTupleSub_liftSub hσ)
          (by simp only [IsoEnv.env₁_cons, IsoEnv.env₁_ofEnv, hcons])
          (by simp only [IsoEnv.env₂_cons, IsoEnv.env₂_ofEnv, hcons])
          (fun k ↦ by
            cases k with
            | zero => exact isoTreeEquiv_refl _
            | succ k =>
              simp only [liftSub_succ, IsoEnv.cons_succ, IsoEnv.ofEnv_at, isoProj_cons_shift_one]
              exact .noSort (isoProj_ofEnv_hasSort ρ (σ k)) rfl)
        rw [htr]
      | forallE a φ iha ihφ =>
        simp at he
        simp only [psubst_forallE, eval_forallE, iha ρ σ (by omega) hσ]
        congr 1; apply valProp_congr
        exact forall_congr' fun x ↦ imp_congr_right fun _ ↦ by
          rw [ihφ (Env.cons x ρ) (liftSub σ) (by omega) (isTupleSub_liftSub hσ), hcons]
      | existsE a φ iha ihφ =>
        simp at he
        simp only [psubst_existsE, eval_existsE, iha ρ σ (by omega) hσ]
        congr 1; apply valProp_congr
        exact exists_congr fun x ↦ and_congr_right fun _ ↦ by
          rw [ihφ (Env.cons x ρ) (liftSub σ) (by omega) (isTupleSub_liftSub hσ), hcons]
      | notE φ ihφ =>
        simp at he; simp [eval_notE, ihφ ρ σ he hσ]
      | orE φ ψ ihφ ihψ =>
        simp at he
        simp [eval_orE, ihφ ρ σ (by omega) hσ, ihψ ρ σ (by omega) hσ]
      | andE φ ψ ihφ ihψ =>
        simp at he
        simp [eval_andE, ihφ ρ σ (by omega) hσ, ihψ ρ σ (by omega) hσ]
      | impE φ ψ ihφ ihψ =>
        simp at he
        simp [eval_impE, ihφ ρ σ (by omega) hσ, ihψ ρ σ (by omega) hσ]
      | iffE φ ψ ihφ ihψ =>
        simp at he
        simp [eval_iffE, ihφ ρ σ (by omega) hσ, ihψ ρ σ (by omega) hσ]
      | theE s φ ihs ihφ =>
        simp at he
        simp only [psubst_theE, eval_theE, ihs ρ σ (by omega) hσ]
        congr 1; apply theVal_congr; intro x
        rw [ihφ (Env.cons x ρ) (liftSub σ) (by omega) (isTupleSub_liftSub hσ), hcons]
  exact aux (isoDepth e) ρ σ e le_rfl hσ

/-- Element-level parallel substitution law for tuple-expression substitutions. -/
theorem evalElem_psubst_of_isTuple {σ : ℕ → Expr} (hσ : ∀ k, IsTupleExpr (σ k))
    (ρ : Env.{u}) (e : Expr) :
    evalElem ρ (psubst σ e) = evalElem (fun k ↦ evalElem ρ (σ k)) e :=
  congrArg SemVal.toElem (eval_psubst_of_isTuple hσ ρ e)

/-- Evaluation of `swap01 e` swaps the top two entries of the environment. -/
theorem eval_swap01 (a b : ZFSet.{u}) (ρ : Env.{u}) (e : Expr) :
    eval (Env.cons a (Env.cons b ρ)) (swap01 e) = eval (Env.cons b (Env.cons a ρ)) e := by
  rw [eval_psubst_of_isTuple (by rintro (_ | _ | _) <;> trivial)]
  congr 1; funext k; match k with
  | 0 => simp [evalElem_eq_toElem, eval_var]
  | 1 => simp [evalElem_eq_toElem, eval_var]
  | k + 2 => simp [evalElem_eq_toElem, eval_var]

/-- Evaluation of `subst0 u e` when `u` is a tuple expression. -/
theorem eval_subst0_of_isTuple {u : Expr} (hu : IsTupleExpr u) (ρ : Env.{u}) (e : Expr) :
    eval ρ (subst0 u e) = eval (Env.cons (evalElem ρ u) ρ) e := by
  rw [subst0_eq_psubst]
  rw [eval_psubst_of_isTuple (by rintro (_ | _) <;> [exact hu; exact trivial])]
  congr 1; funext k; cases k with
  | zero => simp
  | succ k => simp [evalElem_eq_toElem, eval_var]

/-- Evaluation of `subst0 u e` for `isoDepth e = 0` when `u` evaluates to an element. -/
theorem eval_subst0_of_isoDepth_zero {u e : Expr} {ρ : Env.{u}}
    (hu : eval ρ u = .elem (evalElem ρ u)) (he : isoDepth e = 0) :
    eval ρ (subst0 u e) = eval (Env.cons (evalElem ρ u) ρ) e := by
  rw [subst0_eq_psubst]
  rw [eval_psubst_of_isoDepth_zero
    (by
      intro k; cases k with
      | zero => exact hu
      | succ k => simp [eval_var, evalElem_eq_toElem]) he]
  congr 1; funext k; cases k with
  | zero => simp
  | succ k => simp [evalElem_eq_toElem, eval_var]

private lemma projHeadFuel_sem (ρ : Env.{u}) : ∀ n (s : Expr),
    (∀ y, y ∈ unSetVal (evalElem ρ s) → y ∈ unSetVal (evalElem ρ (projHeadFuel n s))) ∧
    (∀ a b, evalElem ρ s = valPair a b → evalElem ρ (projHeadFuel n s) = valPair a b) := by
  have hfst : ∀ e : Expr, evalElem ρ (.fst e) = fstVal (evalElem ρ e) := fun e ↦ by
    simp [evalElem_eq_toElem, eval_fst]
  have hsnd : ∀ e : Expr, evalElem ρ (.snd e) = sndVal (evalElem ρ e) := fun e ↦ by
    simp [evalElem_eq_toElem, eval_snd]
  have hpair : ∀ a b : Expr, evalElem ρ (.pair a b) = valPair (evalElem ρ a) (evalElem ρ b) :=
    fun a b ↦ by simp [evalElem_eq_toElem, eval_pair]
  intro n; induction n with
  | zero => intro s; exact ⟨fun _ hy ↦ hy, fun _ _ h ↦ h⟩
  | succ n ih =>
    intro s
    cases s with
    | sub t φ =>
      simp only [projHeadFuel_succ_sub]
      constructor
      · intro y hy
        apply (ih t).1
        simp only [evalElem_eq_toElem, eval_sub] at hy
        cases ht : eval ρ t with
        | cls C =>
          rw [ht, semSub_cls, SemVal.toElem_cls, unSetVal_empty] at hy
          exact absurd hy (ZFSet.notMem_empty _)
        | elem v =>
          by_cases hv : ∃ S, v = valSet S
          · obtain ⟨S, rfl⟩ := hv
            rw [ht, semSub_valSet, SemVal.toElem_elem, unSetVal_valSet, ZFSet.mem_sep] at hy
            simp only [evalElem_eq_toElem, ht, SemVal.toElem_elem, unSetVal_valSet]; exact hy.1
          · rw [ht, semSub_of_not_valSet (fun S h ↦ hv ⟨S, h⟩), SemVal.toElem_elem] at hy
            simp only [evalElem_eq_toElem, ht, SemVal.toElem_elem]; exact hy
      · intro a b hab
        apply (ih t).2
        simp only [evalElem_eq_toElem, eval_sub] at hab
        cases ht : eval ρ t with
        | cls C =>
          rw [ht, semSub_cls, SemVal.toElem_cls] at hab
          exact absurd hab.symm (valPair_ne_empty a b)
        | elem v =>
          by_cases hv : ∃ S, v = valSet S
          · obtain ⟨S, rfl⟩ := hv
            rw [ht, semSub_valSet, SemVal.toElem_elem] at hab
            exact absurd hab (valPair_ne_valSet a b _).symm
          · rw [ht, semSub_of_not_valSet (fun S h ↦ hv ⟨S, h⟩), SemVal.toElem_elem] at hab
            simp only [evalElem_eq_toElem, ht, SemVal.toElem_elem]; exact hab
    | fst e =>
      simp only [projHeadFuel_succ_fst]
      have hne : ∀ {v : ZFSet.{u}}, evalElem ρ (.fst e) = v → v ≠ ∅ →
          ∃ x₂, evalElem ρ e = valPair v x₂ := by
        intro v hv hne0
        by_cases hp : ∃ x₁ x₂, evalElem ρ e = valPair x₁ x₂
        · obtain ⟨x₁, x₂, hpe⟩ := hp
          rw [hfst, hpe, fstVal_valPair] at hv
          exact ⟨x₂, hv ▸ hpe⟩
        · have hf : fstVal (evalElem ρ e) = ∅ :=
            fstVal_of_not_valPair (fun x₁ x₂ h ↦ hp ⟨x₁, x₂, h⟩)
          rw [hfst, hf] at hv
          exact absurd hv.symm hne0
      constructor
      · intro y hy
        have hne0 : evalElem ρ (.fst e) ≠ ∅ := by
          intro h0; rw [h0, unSetVal_empty] at hy; exact ZFSet.notMem_empty _ hy
        obtain ⟨x₂, he⟩ := hne rfl hne0
        have he' := (ih e).2 _ _ he
        cases hp : projHeadFuel n e with
        | pair a b =>
          rw [hp, hpair, valPair_inj] at he'
          exact (ih a).1 y (he'.1.symm ▸ hy)
        | _ =>
          rw [hp] at he'
          rw [hfst, he', fstVal_valPair]
          exact hy
      · intro a b hab
        obtain ⟨x₂, he⟩ := hne hab (valPair_ne_empty a b)
        have he' := (ih e).2 _ _ he
        cases hp : projHeadFuel n e with
        | pair u w =>
          rw [hp, hpair, valPair_inj] at he'
          exact (ih u).2 a b he'.1
        | _ =>
          rw [hp] at he'
          rw [hfst, he', fstVal_valPair]
    | snd e =>
      simp only [projHeadFuel_succ_snd]
      have hne : ∀ {v : ZFSet.{u}}, evalElem ρ (.snd e) = v → v ≠ ∅ →
          ∃ x₁, evalElem ρ e = valPair x₁ v := by
        intro v hv hne0
        by_cases hp : ∃ x₁ x₂, evalElem ρ e = valPair x₁ x₂
        · obtain ⟨x₁, x₂, hpe⟩ := hp
          rw [hsnd, hpe, sndVal_valPair] at hv
          exact ⟨x₁, hv ▸ hpe⟩
        · have hs : sndVal (evalElem ρ e) = ∅ :=
            sndVal_of_not_valPair (fun x₁ x₂ h ↦ hp ⟨x₁, x₂, h⟩)
          rw [hsnd, hs] at hv
          exact absurd hv.symm hne0
      constructor
      · intro y hy
        have hne0 : evalElem ρ (.snd e) ≠ ∅ := by
          intro h0; rw [h0, unSetVal_empty] at hy; exact ZFSet.notMem_empty _ hy
        obtain ⟨x₁, he⟩ := hne rfl hne0
        have he' := (ih e).2 _ _ he
        cases hp : projHeadFuel n e with
        | pair a b =>
          rw [hp, hpair, valPair_inj] at he'
          exact (ih b).1 y (he'.2.symm ▸ hy)
        | _ =>
          rw [hp] at he'
          rw [hsnd, he', sndVal_valPair]
          exact hy
      · intro a b hab
        obtain ⟨x₁, he⟩ := hne hab (valPair_ne_empty a b)
        have he' := (ih e).2 _ _ he
        cases hp : projHeadFuel n e with
        | pair u w =>
          rw [hp, hpair, valPair_inj] at he'
          exact (ih w).2 a b he'.2
        | _ =>
          rw [hp] at he'
          rw [hsnd, he', sndVal_valPair]
    | _ => exact ⟨fun _ hy ↦ hy, fun _ _ h ↦ h⟩

/-- Any element of `unSetVal (evalElem ρ s)` also belongs to
`unSetVal (evalElem ρ (projHead s))`. -/
theorem mem_unSetVal_projHead (ρ : Env.{u}) (s : Expr) {y : ZFSet.{u}}
    (hy : y ∈ unSetVal (evalElem ρ s)) : y ∈ unSetVal (evalElem ρ (projHead s)) :=
  (projHeadFuel_sem ρ (exprSize s) s).1 y hy

/-- `isoProj` commutes with parallel substitution on tuple expressions. -/
theorem isoProj_psubst_of_isTuple {σ : ℕ → Expr} {θ₁ θ₂ : IsoEnv.{u}}
    (hrel : ∀ k, isoProj θ₁ (σ k) = θ₂ k) :
    ∀ {e : Expr}, IsTupleExpr e → isoProj θ₁ (psubst σ e) = isoProj θ₂ e
  | .var k, _ => hrel k
  | .boolLit _, _ => rfl
  | .pair a b, h => by
      simp only [IsTupleExpr] at h
      simp only [psubst, isoProj, isoProj_psubst_of_isTuple hrel h.1,
        isoProj_psubst_of_isTuple hrel h.2]
  | .fst a, h => by
      simp only [IsTupleExpr] at h
      simp only [psubst, isoProj, isoProj_psubst_of_isTuple hrel h]
  | .snd a, h => by
      simp only [IsTupleExpr] at h
      simp only [psubst, isoProj, isoProj_psubst_of_isTuple hrel h]
  | .setType, h | .boolType, h | .sigma _ _, h | .pi _ _, h | .lam _ _, h
  | .app _ _, h | .sub _ _, h | .eq _ _, h | .isoEq _ _ _, h | .forallE _ _, h | .existsE _ _, h
  | .notE _, h | .orE _ _, h | .andE _ _, h | .impE _ _, h | .iffE _ _, h | .theE _ _, h =>
      False.elim h

/-- Transport substitution law for arbitrary tuple-expression substitutions at arbitrary
`isoDepth`. -/
theorem evalTransport_psubst_of_isTuple_eq {σ : ℕ → Expr} {θ₁ θ₂ : IsoEnv.{u}} (s : Expr)
    (y : ZFSet.{u}) (hσ : ∀ k, IsTupleExpr (σ k))
    (he1 : θ₂.env₁ = fun k ↦ evalElem θ₁.env₁ (σ k))
    (he2 : θ₂.env₂ = fun k ↦ evalElem θ₁.env₂ (σ k))
    (hrel : ∀ k, isoProj θ₁ (σ k) = θ₂ k) :
    evalTransport θ₁ (psubst σ s) y = evalTransport θ₂ s y :=
  evalTransport_psubst_of_isTuple
    (fun ρ _ e _ hτ ↦ eval_psubst_of_isTuple hτ ρ e)
    (exprSize s) σ θ₁ θ₂ s y le_rfl le_rfl hσ he1 he2 (fun k ↦ hrel k ▸ isoTreeEquiv_refl _)

end SubstitutionSemantics

end

end Papers.arxiv_2104_08958




