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

public import Papers.arxiv_2104_08958.SACorrespondence

/-!
# Type-Isomorphism Infrastructure, `GoodType`, and `isoOfTerm` Algebra

This module supplies the core semantic helpers for the stage-`k` parametricity induction:
semantic congruence lemmas (`semPiSet_congr`, `semSub_congr`, `semSigma_congr`), `IsoEnv.restrict`
(shape uniformity and bijection validity on bound variables), `GoodType` (well-behavedness of sets
and classes), `exists_typeIso_left`, `typeIso_eq_of_replace_idTrees`, and the algebra of
`isoOfTerm` (`symm`, `trans`, `IsIdTree`).

## Main definitions

- `IsoEnv.restrict`: replaces unbound slots `≥ n` with `.fixed` while preserving `env₁`/`env₂`.
- `GoodType`: structural well-behavedness of a set or class expression in a context `Γ`.
- `classDepth`: depth of outer class `.sub`/`.sigma` constructors.
- `liftSubN`: iterated parallel-substitution lifting.

## Main results

- `semSigma_congr`, `semSub_congr`, `semPiSet_congr`: semantic congruence lemmas.
- `goodType_ctxParam`, `typeIso_restrict`, `exists_typeIso_left`, `typeIso_eq_of_replace_idTrees`:
  core closure and invariance theorems for `GoodType`.
- `isoOfTerm_symm`, `isoOfTerm_trans`, `isoOfTerm_isIdTree_and_typeIso`: functoriality and
  identity-tree soundness of `isoOfTerm`.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1, 3.7, and 4.1.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section BasicHelpers

/-- Every `GoodSet` holds vacuously in an inconsistent context. -/
theorem goodSet_of_not_sat {Γ : Ctx} {s : Expr} (h : ¬ ∃ ρ : Env.{u}, Sat Γ ρ) :
    GoodSet.{u} Γ s where
  isSet ρ hρ := False.elim (h ⟨ρ, hρ⟩)
  mapMem θ hθ := False.elim (h ⟨θ.env₁, (ctxIso_sat hθ).1⟩)
  symmLeft θ hθ := False.elim (h ⟨θ.env₁, (ctxIso_sat hθ).1⟩)
  symmRight θ hθ := False.elim (h ⟨θ.env₁, (ctxIso_sat hθ).1⟩)
  transEq θ₁ _ hθ₁ := False.elim (h ⟨θ₁.env₁, (ctxIso_sat hθ₁).1⟩)
  idEq θ hθ := False.elim (h ⟨θ.env₁, (ctxIso_sat hθ).1⟩)
  ofEnvEq ρ hρ := False.elim (h ⟨ρ, hρ⟩)
  freshNoValSet _ ρ hfr := False.elim (h ⟨ρ, hfr.1⟩)

/-- Every `CtxParam` holds vacuously in an inconsistent context. -/
theorem ctxParam_of_not_sat {Γ : Ctx} (h : ¬ ∃ ρ : Env.{u}, Sat Γ ρ) : CtxParam.{u} Γ where
  symm θ hθ := False.elim (h ⟨θ.env₁, (ctxIso_sat hθ).1⟩)
  trans θ₁ _ hθ₁ := False.elim (h ⟨θ₁.env₁, (ctxIso_sat hθ₁).1⟩)
  lift ρ _ hρ := False.elim (h ⟨ρ, hρ⟩)
  idIso ρ hρ := False.elim (h ⟨ρ, hρ⟩)

/-- Congruence for `semPiSet`. -/
theorem semPiSet_congr {s₁ s₂ : ZFSet.{u}} {u₁ u₂ : ZFSet.{u} → ZFSet.{u}}
    (hs : s₁ = s₂) (hu : ∀ a ∈ s₁, u₁ a = u₂ a) :
    semPiSet s₁ u₁ = semPiSet s₂ u₂ := by
  subst hs
  apply ZFSet.ext; intro f
  constructor <;> intro hf
  · rw [eq_mkFunVal_of_mem_semPiSet hf]
    exact mkFunVal_mem_semPiSet.mpr fun a ha ↦ hu a ha ▸ appVal_mem_of_mem_semPiSet hf ha
  · rw [eq_mkFunVal_of_mem_semPiSet hf]
    exact mkFunVal_mem_semPiSet.mpr fun a ha ↦ (hu a ha).symm ▸ appVal_mem_of_mem_semPiSet hf ha

/-- Congruence for `semSub` when the predicate agrees on elements of the carrier. -/
theorem semSub_congr {A₁ A₂ : SemVal.{u}} {P₁ P₂ : ZFSet.{u} → Prop}
    (hA : A₁ = A₂) (hP : ∀ x, bttMem x A₁ → (P₁ x ↔ P₂ x)) :
    semSub A₁ P₁ = semSub A₂ P₂ := by
  subst hA
  cases A₁ with
  | cls C =>
    rw [semSub_cls, semSub_cls]
    congr 1; ext x
    exact and_congr_right fun hx ↦ hP x (by simpa using hx)
  | elem v =>
    by_cases hv : ∃ s, v = valSet s
    · obtain ⟨s, rfl⟩ := hv
      rw [semSub_valSet, semSub_valSet]
      congr 2; apply ZFSet.ext; intro x
      simp only [ZFSet.mem_sep]
      exact and_congr_right fun hx ↦ hP x (by simpa using hx)
    · have hnv : ∀ s, v ≠ valSet s := fun s h ↦ hv ⟨s, h⟩
      rw [semSub_of_not_valSet hnv, semSub_of_not_valSet hnv]

/-- Congruence for `semSigma` on semantic types (`cls` or `valSet`) when the fiber agrees on
elements of the base and has uniform `isCls` status. -/
theorem semSigma_congr {A₁ A₂ : SemVal.{u}} {B₁ B₂ : ZFSet.{u} → SemVal.{u}}
    (hA : A₁ = A₂)
    (hAtype : A₁.isCls = true ∨ ∃ s, A₁ = .elem (valSet s))
    (hB : ∀ x, bttMem x A₁ → B₁ x = B₂ x)
    (hBcls : ((∀ x, (B₁ x).isCls = false ∧ (B₂ x).isCls = false) ∧
        ∀ x, bttMem x A₁ → ∃ t, B₁ x = .elem (valSet t)) ∨
      (∃ x, (B₁ x).isCls = true) ∧ (∃ x, (B₂ x).isCls = true)) :
    semSigma A₁ B₁ = semSigma A₂ B₂ := by
  subst hA
  rcases hAtype with hAcls | ⟨s, rfl⟩
  · have h1 := semSigma_isCls_of_left (τ := B₁) hAcls
    have h2 := semSigma_isCls_of_left (τ := B₂) hAcls
    cases hc1 : semSigma A₁ B₁ with
    | elem _ => rw [hc1] at h1; simp at h1
    | cls C₁ =>
      cases hc2 : semSigma A₁ B₂ with
      | elem _ => rw [hc2] at h2; simp at h2
      | cls C₂ =>
        congr 1; ext p
        have hm1 : p ∈ C₁ ↔ bttMem p (semSigma A₁ B₁) := by rw [hc1]; simp
        have hm2 : p ∈ C₂ ↔ bttMem p (semSigma A₁ B₂) := by rw [hc2]; simp
        rw [hm1, hm2, bttMem_semSigma, bttMem_semSigma]
        exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
          and_congr_right fun ha ↦ by rw [hB a ha]
  · rcases hBcls with ⟨hnc, hBset⟩ | ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    · have hB1 : ∀ a ∈ s, ∃ t, B₁ a = .elem (valSet t) := fun a ha ↦ hBset a (by simpa using ha)
      have hB2 : ∀ a ∈ s, ∃ t, B₂ a = .elem (valSet t) := fun a ha ↦
        (hB a (by simpa using ha)) ▸ hB1 a ha
      rw [semSigma_valSet_of_mem (fun a ↦ (hnc a).1) hB1,
        semSigma_valSet_of_mem (fun a ↦ (hnc a).2) hB2]
      congr 2; apply ZFSet.ext; intro p
      simp only [mem_semSigmaSet]
      exact exists_congr fun a ↦ and_congr_right fun ha ↦
        exists_congr fun b ↦ and_congr_left fun _ ↦ by rw [hB a (by simpa using ha)]
    · have h1 := semSigma_isCls_of_right (σ := .elem (valSet s)) hx₁
      have h2 := semSigma_isCls_of_right (σ := .elem (valSet s)) hx₂
      cases hc1 : semSigma (.elem (valSet s)) B₁ with
      | elem _ => rw [hc1] at h1; simp at h1
      | cls C₁ =>
        cases hc2 : semSigma (.elem (valSet s)) B₂ with
        | elem _ => rw [hc2] at h2; simp at h2
        | cls C₂ =>
          congr 1; ext p
          have hm1 : p ∈ C₁ ↔ bttMem p (semSigma (.elem (valSet s)) B₁) := by rw [hc1]; simp
          have hm2 : p ∈ C₂ ↔ bttMem p (semSigma (.elem (valSet s)) B₂) := by rw [hc2]; simp
          rw [hm1, hm2, bttMem_semSigma, bttMem_semSigma]
          exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
            and_congr_right fun ha ↦ by rw [hB a ha]

/-- `mkFunVal` of `evalTransport` on a `GoodSet` belongs to `semBijSet`. -/
theorem goodSet_mkFunVal_mem_semBijSet {Γ : Ctx} {s : Expr} {θ : IsoEnv.{u}}
    (hΓ : CtxParam.{u} Γ) (gs : GoodSet.{u} Γ s) (hθ : CtxIso Γ θ) :
    mkFunVal (unSetVal (evalElem θ.env₁ s)) (evalTransport θ s) ∈
      semBijSet (unSetVal (evalElem θ.env₁ s)) (unSetVal (evalElem θ.env₂ s)) := by
  have hθs := hΓ.symm θ hθ
  have hS1 := gs.isSet θ.env₁ (ctxIso_sat hθ).1
  have hS2 := gs.isSet θ.env₂ (ctxIso_sat hθ).2
  rw [mem_semBijSet]
  refine ⟨mkFunVal_mem_semPiSet.mpr fun x hx ↦ (bttMem_iff_mem_unSetVal hS2 _).mp
      (gs.mapMem θ hθ x ((bttMem_iff_mem_unSetVal hS1 x).mpr hx)),
    fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [appVal_mkFunVal hx, appVal_mkFunVal hy] at hxy
    have hxm := (bttMem_iff_mem_unSetVal hS1 x).mpr hx
    have hym := (bttMem_iff_mem_unSetVal hS1 y).mpr hy
    rw [← gs.symmLeft θ hθ hθs x hxm, ← gs.symmLeft θ hθ hθs y hym, hxy]
  · have hym := (bttMem_iff_mem_unSetVal hS2 y).mpr hy
    have hxm : bttMem (evalTransport θ.symm s y) (eval θ.env₁ s) := by
      have := gs.mapMem θ.symm hθs y (by simpa using hym); simpa using this
    have hx : evalTransport θ.symm s y ∈ unSetVal (evalElem θ.env₁ s) :=
      (bttMem_iff_mem_unSetVal hS1 _).mp hxm
    exact ⟨evalTransport θ.symm s y, hx, by
      rw [appVal_mkFunVal hx]; exact gs.symmRight θ hθ hθs y hym⟩

/-- Inverse of `mkFunVal A₁ (evalTransport θ s)` on a `GoodSet` equals
`mkFunVal A₂ (evalTransport θ.symm s)`. -/
theorem invBij_mkFunVal_eq {Γ : Ctx} {s : Expr} {θ : IsoEnv.{u}}
    (hΓ : CtxParam.{u} Γ) (gs : GoodSet.{u} Γ s) (hθ : CtxIso Γ θ) :
    invBij (unSetVal (evalElem θ.env₁ s)) (unSetVal (evalElem θ.env₂ s))
        (mkFunVal (unSetVal (evalElem θ.env₁ s)) (evalTransport θ s)) =
      mkFunVal (unSetVal (evalElem θ.env₂ s)) (evalTransport θ.symm s) := by
  have hθs := hΓ.symm θ hθ
  have hbij := goodSet_mkFunVal_mem_semBijSet hΓ gs hθ
  have hS1 := gs.isSet θ.env₁ (ctxIso_sat hθ).1
  have hS2 := gs.isSet θ.env₂ (ctxIso_sat hθ).2
  refine ext_semPiSet (mem_semBijSet.mp (invBij_mem_semBijSet hbij)).1
    (mkFunVal_mem_semPiSet.mpr fun y hy ↦ (bttMem_iff_mem_unSetVal hS1 _).mp (by
      have := gs.mapMem θ.symm hθs y (by simpa using (bttMem_iff_mem_unSetVal hS2 y).mpr hy)
      simpa using this)) fun y hy ↦ ?_
  rw [appVal_mkFunVal hy]
  have hym := (bttMem_iff_mem_unSetVal hS2 y).mpr hy
  have hxm : bttMem (evalTransport θ.symm s y) (eval θ.env₁ s) := by
    have := gs.mapMem θ.symm hθs y (by simpa using hym); simpa using this
  have hx : evalTransport θ.symm s y ∈ unSetVal (evalElem θ.env₁ s) :=
    (bttMem_iff_mem_unSetVal hS1 _).mp hxm
  have hfx : appVal (mkFunVal (unSetVal (evalElem θ.env₁ s)) (evalTransport θ s))
      (evalTransport θ.symm s y) = y := by
    rw [appVal_mkFunVal hx]; exact gs.symmRight θ hθ hθs y hym
  conv_lhs => rw [← hfx]
  exact appVal_invBij_apply hbij hx

/-- Composition of `mkFunVal` transports on a `GoodSet` equals the composed transport. -/
theorem compBij_mkFunVal_eq {Γ : Ctx} {s : Expr} {θ₁ θ₂ : IsoEnv.{u}}
    (hΓ : CtxParam.{u} Γ) (gs : GoodSet.{u} Γ s)
    (hθ₁ : CtxIso Γ θ₁) (hθ₂ : CtxIso Γ θ₂)
    (hmid : θ₁.env₂ = θ₂.env₁) (hsh : ∀ k, SameShape (θ₁ k) (θ₂ k)) :
    compBij (unSetVal (evalElem θ₁.env₁ s))
        (mkFunVal (unSetVal (evalElem θ₁.env₁ s)) (evalTransport θ₁ s))
        (mkFunVal (unSetVal (evalElem θ₂.env₁ s)) (evalTransport θ₂ s)) =
      mkFunVal (unSetVal (evalElem (θ₁.trans θ₂).env₁ s))
        (evalTransport (θ₁.trans θ₂) s) := by
  have hθt := hΓ.trans θ₁ θ₂ hθ₁ hθ₂ hmid hsh
  have h1 := goodSet_mkFunVal_mem_semBijSet hΓ gs hθ₁
  have h2 := goodSet_mkFunVal_mem_semBijSet hΓ gs hθ₂
  have ht := goodSet_mkFunVal_mem_semBijSet hΓ gs hθt
  have hS1 := gs.isSet θ₁.env₁ (ctxIso_sat hθ₁).1
  have hS2 := gs.isSet θ₂.env₁ (ctxIso_sat hθ₂).1
  have he1 : (θ₁.trans θ₂).env₁ = θ₁.env₁ := (isoEnv_env_trans hsh).1
  have he2 : (θ₁.trans θ₂).env₂ = θ₂.env₂ := (isoEnv_env_trans hsh).2
  rw [he1] at ht ⊢
  rw [he2] at ht
  have hcmp := compBij_mem_semBijSet (hmid ▸ h1) h2
  refine ext_semPiSet (mem_semBijSet.mp hcmp).1 (mem_semBijSet.mp ht).1 fun x hx ↦ ?_
  rw [appVal_compBij hx, appVal_mkFunVal hx, appVal_mkFunVal hx]
  have hxm := (bttMem_iff_mem_unSetVal hS1 x).mpr hx
  have h1x : evalTransport θ₁ s x ∈ unSetVal (evalElem θ₂.env₁ s) :=
    (bttMem_iff_mem_unSetVal hS2 _).mp (hmid ▸ gs.mapMem θ₁ hθ₁ x hxm)
  rw [appVal_mkFunVal h1x]
  exact (gs.transEq θ₁ θ₂ hθ₁ hθ₂ hθt hmid hsh x hxm).symm

/-- Non-class `substAt d u` maps every index to a non-class expression. -/
theorem isClassShape_substAt {d : ℕ} {u : Expr} (hu : isClassShape u = false) (k : ℕ) :
    isClassShape (substAt d u k) = false := by
  simp only [substAt_at]
  split_ifs
  · rfl
  · rw [isClassShape_shift]; exact hu
  · rfl

/-- Parallel substitution commutes with `stripSub` on class-shaped expressions. -/
theorem stripSub_psubst {sub : ℕ → Expr} : ∀ e : Expr,
    isClassShape e = true → stripSub (psubst sub e) = psubst sub (stripSub e)
  | .setType, _ => rfl
  | .sub τ _, h => stripSub_psubst τ h
  | .sigma _ _, _ => rfl
  | .var _, h | .boolType, h | .boolLit _, h | .pair _ _, h | .fst _, h | .snd _, h
  | .pi _ _, h | .lam _ _, h | .app _ _, h | .eq _ _, h | .isoEq _ _ _, h
  | .forallE _ _, h | .existsE _ _, h | .notE _, h | .orE _ _, h | .andE _ _, h
  | .impE _ _, h | .iffE _ _, h | .theE _ _, h => Bool.noConfusion h

/-- Iterated `liftSub` for substitution under `n` binders. -/
@[expose] def liftSubN : ℕ → (ℕ → Expr) → (ℕ → Expr)
  | 0, sub => sub
  | n + 1, sub => liftSub (liftSubN n sub)

/-- Non-class property is preserved by `liftSubN`. -/
theorem isClassShape_liftSubN {sub : ℕ → Expr} (hsub : ∀ k, isClassShape (sub k) = false) :
    ∀ n k, isClassShape (liftSubN n sub k) = false
  | 0, k => hsub k
  | n + 1, 0 => rfl
  | n + 1, k + 1 => by
      simp [liftSubN, liftSub, isClassShape_shift, isClassShape_liftSubN hsub n k]

/-- Non-class parallel substitution commutes with `walkClassType`. -/
theorem walkClassType_psubst {sub : ℕ → Expr} (hsub : ∀ k, isClassShape (sub k) = false) :
    ∀ (p : List Bool) (σ : Expr),
      walkClassType p (psubst sub σ) =
        (walkClassType p σ).map (psubst (liftSubN (p.count true) sub)) := by
  intro p
  induction p generalizing sub with
  | nil => intro σ; simp [liftSubN]
  | cons d p ih =>
    intro σ
    induction σ with
    | sub τ φ ihτ _ =>
      by_cases hc : isClassShape τ = true
      · simpa [isClassShape_psubst hsub τ, hc] using ihτ
      · have hnc : isClassShape τ = false := Bool.eq_false_iff.mpr hc
        simp [isClassShape_psubst hsub τ, hnc]
    | sigma τ γ _ _ =>
      have hlift : ∀ k, isClassShape (liftSub sub k) = false := fun k ↦ by
        cases k with
        | zero => rfl
        | succ k => simp [isClassShape_shift, hsub k]
      cases d with
      | false =>
        by_cases hc : (isClassShape τ || isClassShape γ) = true
        · have hc' :
              (isClassShape (psubst sub τ) || isClassShape (psubst (liftSub sub) γ)) = true := by
            simpa [isClassShape_psubst hsub τ, isClassShape_psubst hlift γ] using hc
          simpa [hc, hc', List.count] using ih hsub τ
        · have hnc : (isClassShape τ || isClassShape γ) = false := Bool.eq_false_iff.mpr hc
          have hnc' :
              (isClassShape (psubst sub τ) || isClassShape (psubst (liftSub sub) γ)) = false := by
            simpa [isClassShape_psubst hsub τ, isClassShape_psubst hlift γ] using hnc
          simp [hnc, hnc']
      | true =>
        by_cases hc : (isClassShape τ || isClassShape γ) = true
        · have hc' :
              (isClassShape (psubst sub τ) || isClassShape (psubst (liftSub sub) γ)) = true := by
            simpa [isClassShape_psubst hsub τ, isClassShape_psubst hlift γ] using hc
          have h1 := ih hlift γ
          have hL : ∀ n (s : ℕ → Expr), liftSubN n (liftSub s) = liftSubN (n + 1) s := by
            intro n; induction n with
            | zero => intro _; rfl
            | succ n ihn => intro s; simp only [liftSubN, ihn]
          simpa [hc, hc', List.count, hL] using h1
        · have hnc : (isClassShape τ || isClassShape γ) = false := Bool.eq_false_iff.mpr hc
          have hnc' :
              (isClassShape (psubst sub τ) || isClassShape (psubst (liftSub sub) γ)) = false := by
            simpa [isClassShape_psubst hsub τ, isClassShape_psubst hlift γ] using hnc
          simp [hnc, hnc']
    | var k =>
      have hnc : isClassShape (sub k) = false := hsub k
      change walkClassType (d :: p) (sub k) = none
      cases hs : sub k with
      | sub τ _ =>
        rw [hs] at hnc
        have hnc' : isClassShape τ = false := by simpa using hnc
        cases d <;> simp [hnc']
      | sigma τ γ =>
        rw [hs] at hnc
        have hnc' : isClassShape τ = false ∧ isClassShape γ = false := by
          simpa [Bool.or_eq_false_iff] using hnc
        cases d <;> simp [hnc'.1, hnc'.2]
      | _ => cases d <;> rfl
    | setType | boolType | boolLit _ | pair _ _ | fst _ | snd _ | pi _ _ | lam _ _ | app _ _
    | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _ | notE _ | orE _ _ | andE _ _
    | impE _ _ | iffE _ _ | theE _ _ => cases d <;> rfl

/-- Depth of outer class constructors (`.sub` and `.sigma`), invariant under non-class
substitution. -/
@[expose] def classDepth : Expr → ℕ
  | .sub τ _ => if isClassShape τ then classDepth τ + 1 else 0
  | .sigma τ γ => if isClassShape τ || isClassShape γ then max (classDepth τ) (classDepth γ) + 1
      else 0
  | _ => 0

/-- Non-class parallel substitution preserves `classDepth`. -/
theorem classDepth_psubst {sub : ℕ → Expr} (hsub : ∀ k, isClassShape (sub k) = false) :
    ∀ σ : Expr, classDepth (psubst sub σ) = classDepth σ
  | .var k => by
      have hnc := hsub k
      change classDepth (sub k) = 0
      cases hs : sub k with
      | sub τ _ =>
        rw [hs] at hnc
        have hnc' : isClassShape τ = false := by simpa using hnc
        simp [classDepth, hnc']
      | sigma τ γ =>
        rw [hs] at hnc
        have hnc' : isClassShape τ = false ∧ isClassShape γ = false := by
          simpa [Bool.or_eq_false_iff] using hnc
        simp [classDepth, hnc'.1, hnc'.2]
      | _ => rfl
  | .sub τ _ => by
      simp [classDepth, isClassShape_psubst hsub τ, classDepth_psubst hsub τ]
  | .sigma τ γ => by
      have hlift : ∀ k, isClassShape (liftSub sub k) = false := fun k ↦ by
        cases k with
        | zero => rfl
        | succ k => simp [isClassShape_shift, hsub k]
      simp [classDepth, isClassShape_psubst hsub τ, isClassShape_psubst hlift γ,
        classDepth_psubst hsub τ, classDepth_psubst hlift γ]
  | .setType | .boolType | .boolLit _ | .pair _ _ | .fst _ | .snd _ | .pi _ _ | .lam _ _
  | .app _ _ | .eq _ _ | .isoEq _ _ _ | .forallE _ _ | .existsE _ _ | .notE _ | .orE _ _
  | .andE _ _ | .impE _ _ | .iffE _ _ | .theE _ _ => rfl

/-- `applyProjPath` distributes over list append. -/
theorem applyProjPath_append : ∀ (p q : List Bool) (e : Expr),
    applyProjPath (p ++ q) e = applyProjPath q (applyProjPath p e)
  | [], _, _ => rfl
  | false :: p, q, e => applyProjPath_append p q (.fst e)
  | true :: p, q, e => applyProjPath_append p q (.snd e)

/-- `followPath` distributes over list append. -/
theorem followPath_append : ∀ (p q : List Bool) (v : ZFSet.{u}),
    followPath (p ++ q) v = followPath q (followPath p v)
  | [], _, _ => by simp
  | false :: p, q, v => by simp [followPath_append p q (fstVal v)]
  | true :: p, q, v => by simp [followPath_append p q (sndVal v)]

/-- `projHead` of `applyProjPath p` depends only on `projHead` of the argument. -/
theorem projHead_applyProjPath_eq : ∀ (p : List Bool) {a b : Expr},
    projHead a = projHead b → projHead (applyProjPath p a) = projHead (applyProjPath p b)
  | [], _, _, h => h
  | false :: p, a, b, h =>
      projHead_applyProjPath_eq p (by rw [projHead_fst, projHead_fst, h])
  | true :: p, a, b, h =>
      projHead_applyProjPath_eq p (by rw [projHead_snd, projHead_snd, h])

/-- `exprSize (applyProjPath p e) = exprSize e + p.length`. -/
theorem exprSize_applyProjPath : ∀ (p : List Bool) (e : Expr),
    exprSize (applyProjPath p e) = exprSize e + p.length
  | [], _ => by simp [applyProjPath]
  | false :: p, e => by
      simp only [applyProjPath, List.length_cons, exprSize_applyProjPath p (.fst e), exprSize]
      omega
  | true :: p, e => by
      simp only [applyProjPath, List.length_cons, exprSize_applyProjPath p (.snd e), exprSize]
      omega

/-- Evaluating `applyProjPath p e` yields `.elem (followPath p (evalElem ρ e))` whenever
`followPath p (evalElem ρ e)` belongs to `eval ρ .setType`. -/
theorem eval_applyProjPath_of_mem_setType (ρ : Env.{u}) : ∀ (p : List Bool) (e : Expr),
    bttMem (followPath p (evalElem ρ e)) (eval ρ .setType) →
    eval ρ (applyProjPath p e) = .elem (followPath p (evalElem ρ e))
  | [], e, h => by
      cases he : eval ρ e with
      | elem v => simp [applyProjPath, evalElem, he]
      | cls P =>
        simp only [followPath_nil, evalElem, he, SemVal.toElem_cls, eval_setType,
          bttMem_semSett] at h
        obtain ⟨S, hS⟩ := h
        exact absurd hS.symm (valSet_ne_empty S)
  | false :: p, e, h => by
      have h1 : eval ρ (applyProjPath p (.fst e)) =
          .elem (followPath p (evalElem ρ (.fst e))) := by
        cases p with
        | nil => simp
        | cons d p' =>
          have hmem : bttMem (followPath (d :: p') (evalElem ρ (.fst e))) (eval ρ .setType) := by
            simpa using h
          exact eval_applyProjPath_of_mem_setType ρ (d :: p') (.fst e) hmem
      simpa using h1
  | true :: p, e, h => by
      have h1 : eval ρ (applyProjPath p (.snd e)) =
          .elem (followPath p (evalElem ρ (.snd e))) := by
        cases p with
        | nil => simp
        | cons d p' =>
          have hmem : bttMem (followPath (d :: p') (evalElem ρ (.snd e))) (eval ρ .setType) := by
            simpa using h
          exact eval_applyProjPath_of_mem_setType ρ (d :: p') (.snd e) hmem
      simpa using h1

/-- `eval ρ e = .elem (evalElem ρ e)` for every non-class expression `e`. -/
theorem eval_eq_elem_of_not_isClassShape {e : Expr} (hnc : isClassShape e = false) (ρ : Env.{u}) :
    eval ρ e = .elem (evalElem ρ e) := by
  have h := eval_isCls_eq_isClassShape e ρ
  rw [hnc] at h
  cases he : eval ρ e with
  | elem v => simp [evalElem_eq_toElem, he]
  | cls _ => rw [he] at h; simp at h

/-- Restricts an `IsoEnv` outside the first `n` bound variables to `.fixed` slots, preserving
`env₁` and `env₂`. -/
@[expose] def IsoEnv.restrict (n : ℕ) (θ : IsoEnv.{u}) : IsoEnv.{u} :=
  fun k ↦ if k < n then θ k else .fixed (θ k).val₁ (θ k).val₂

/-- Pointwise evaluation of `IsoEnv.restrict`. -/
theorem IsoEnv.restrict_at (n : ℕ) (θ : IsoEnv.{u}) (k : ℕ) :
    θ.restrict n k = if k < n then θ k else .fixed (θ k).val₁ (θ k).val₂ := rfl

/-- `IsoEnv.restrict` preserves `env₁`. -/
@[simp] theorem isoEnv_env₁_restrict (n : ℕ) (θ : IsoEnv.{u}) :
    (θ.restrict n).env₁ = θ.env₁ := by
  funext k; simp only [IsoEnv.env₁_at, IsoEnv.restrict]; split_ifs <;> rfl

/-- `IsoEnv.restrict` preserves `env₂`. -/
@[simp] theorem isoEnv_env₂_restrict (n : ℕ) (θ : IsoEnv.{u}) :
    (θ.restrict n).env₂ = θ.env₂ := by
  funext k; simp only [IsoEnv.env₂_at, IsoEnv.restrict]; split_ifs <;> rfl

/-- `IsoEnv.restrict` commutes with `IsoEnv.symm`. -/
theorem isoEnv_symm_restrict (n : ℕ) (θ : IsoEnv.{u}) :
    (θ.restrict n).symm = θ.symm.restrict n := by
  funext k; simp only [IsoEnv.symm_at, IsoEnv.restrict]
  split_ifs
  · rfl
  · simp

/-- `IsoEnv.restrict` preserves `IsIdTree`. -/
theorem isIdTree_restrict {n : ℕ} {θ : IsoEnv.{u}} (h : ∀ k, IsIdTree (θ k)) (k : ℕ) :
    IsIdTree (θ.restrict n k) := by
  simp only [IsoEnv.restrict]
  split_ifs
  · exact h k
  · rw [isIdTree_val_eq (h k)]; exact .fixed _

/-- `lookupVar Γ k = some _` implies `k < numVars Γ`. -/
theorem lt_numVars_of_lookupVar_some {Γ : Ctx} : ∀ {k : ℕ} {ty : Expr},
    lookupVar Γ k = some ty → k < numVars Γ := by
  induction Γ with
  | nil => intro k ty h; simp at h
  | cons entry Γ ih =>
    intro k ty h
    cases entry with
    | decl _ =>
      cases k with
      | zero => exact Nat.zero_lt_succ _
      | succ k =>
        simp only [lookupVar_cons_decl_succ, Option.map_eq_some_iff] at h
        obtain ⟨ty₀, h0, _⟩ := h
        exact Nat.succ_lt_succ (ih h0)
    | assume _ => exact ih h

/-- `k < numVars Γ` implies `(lookupVar Γ k).isSome = true`. -/
theorem lookupVar_isSome_of_lt_numVars {Γ : Ctx} : ∀ {k : ℕ},
    k < numVars Γ → (lookupVar Γ k).isSome = true := by
  induction Γ with
  | nil => intro k h; simp at h
  | cons entry Γ ih =>
    intro k h
    cases entry with
    | decl _ =>
      cases k with
      | zero => rfl
      | succ k =>
        have hk : k < numVars Γ := by simpa using h
        simpa [lookupVar_cons_decl_succ] using ih hk
    | assume _ => exact ih h

/-- `IsoEnv.restrict` beyond `numVars Γ` leaves `evalTransport` invariant on `SetShape Γ s`. -/
theorem evalTransport_restrict : ∀ {Γ : Ctx} {s : Expr},
    SetShape.{u} Γ s → GoodSet.{u} Γ s → CtxParam.{u} Γ →
    ∀ {n : ℕ}, numVars Γ ≤ n → ∀ {θ : IsoEnv.{u}} {y : ZFSet.{u}},
      CtxIso Γ θ → bttMem y (eval θ.env₁ s) →
      evalTransport (θ.restrict n) s y = evalTransport θ s y := by
  intro Γ s sh
  induction sh with
  | boolType h =>
    intro _ _ _ _ _ _ _ _; rw [evalTransport_boolType _ h, evalTransport_boolType _ h]
  | @sortPath Γ s i p hph hp =>
    intro _ _ n hn θ y _ _
    have hlt : i < n := by
      obtain ⟨_, _, hl, _, _⟩ := hp
      exact lt_of_lt_of_le (lt_numVars_of_lookupVar_some hl) hn
    have hne := applyProjPath_var_ne_forms p i
    have hnot : applyProjPath p (.var i) ≠ .boolType ∧ applyProjPath p (.var i) ≠ .setType ∧
        (∀ v w, applyProjPath p (.var i) ≠ .sigma v w) ∧
        (∀ v w, applyProjPath p (.var i) ≠ .pi v w) :=
      ⟨hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2⟩
    rw [evalTransport_applyIsoProj _ hph hnot, evalTransport_applyIsoProj _ hph hnot]
    have hip : isoProj (θ.restrict n) (applyProjPath p (.var i)) =
        isoProj θ (applyProjPath p (.var i)) := by
      simp [isoProj_applyProjPath, IsoEnv.restrict, hlt]
    cases htr : isoProj θ (applyProjPath p (.var i)) with
    | sort A₁ A₂ f => rw [applyIsoProj_sort (hip.trans htr), applyIsoProj_sort htr]
    | fixed _ _ =>
      rw [applyIsoProj_of_not_sort (fun _ _ _ h ↦ by rw [hip, htr] at h; cases h),
        applyIsoProj_of_not_sort (fun _ _ _ h ↦ by rw [htr] at h; cases h)]
    | pair _ _ =>
      rw [applyIsoProj_of_not_sort (fun _ _ _ h ↦ by rw [hip, htr] at h; cases h),
        applyIsoProj_of_not_sort (fun _ _ _ h ↦ by rw [htr] at h; cases h)]
  | @sigma Γ s v w hph hnv hnw gv gw _ _ _ _ ihv ihw =>
    intro gs hParam n hn θ y hθ hy
    have hgs := goodSet_sigma gv gw hnv hnw
    have hym : bttMem y (eval θ.env₁ (.sigma v w)) :=
      (bttMem_iff_mem_unSetVal (hgs.isSet _ (ctxIso_sat hθ).1) y).mpr
        (hph ▸ mem_unSetVal_projHead _ s
          ((bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ).1) y).mp hy))
    rw [eval_sigma, bttMem_semSigma] at hym
    obtain ⟨a, b, rfl, ha, hb⟩ := hym
    rw [evalTransport_sigma _ hph, evalTransport_sigma _ hph, fstVal_valPair, sndVal_valPair,
      ihv gv hParam hn hθ ha]
    congr 1
    set a' := evalTransport θ v a
    have hcons : IsoEnv.cons (.fixed a a') (θ.restrict n) =
        (IsoEnv.cons (.fixed a a') θ).restrict (n + 1) := by
      funext k; cases k with
      | zero => simp [IsoEnv.restrict]
      | succ k => simp [IsoEnv.restrict]
    have hθ' : CtxIso (.decl v :: Γ) (IsoEnv.cons (.fixed a a') θ) :=
      ctxIso_cons hθ ((typeIso_of_not_isClassShape hnv).mpr
        ⟨a, a', rfl, ha, gv.mapMem _ hθ a ha, rfl⟩)
    rw [hcons]
    exact ihw gw (ctxParam_decl_set hParam gv hnv)
      (by simpa using Nat.succ_le_succ hn) hθ' (by simpa using hb)
  | @pi Γ s v w hph hnv gv gw _ _ _ _ ihv ihw =>
    intro gs hParam n hn θ y hθ hy
    have hgs := goodSet_pi gv gw hnv hParam.symm
    have hym : bttMem y (eval θ.env₁ (.pi v w)) :=
      (bttMem_iff_mem_unSetVal (hgs.isSet _ (ctxIso_sat hθ).1) y).mpr
        (hph ▸ mem_unSetVal_projHead _ s
          ((bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ).1) y).mp hy))
    rw [eval_pi, bttMem_valSet] at hym
    rw [evalTransport_pi _ hph, evalTransport_pi _ hph, isoEnv_env₁_restrict, isoEnv_env₂_restrict]
    apply mkFunVal_congr; intro z' hz'
    have hθs := hParam.symm _ hθ
    have hz'm : bttMem z' (eval θ.env₂ v) :=
      (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ).2) z').mpr hz'
    have ham : bttMem (evalTransport θ.symm v z') (eval θ.env₁ v) := by
      have := gv.mapMem _ hθs z' (by simpa using hz'm); simpa using this
    have ha : evalTransport θ.symm v z' ∈ unSetVal (evalElem θ.env₁ v) :=
      (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ).1) _).mp ham
    set a := evalTransport θ.symm v z'
    have htr_z' : evalTransport θ v a = z' := gv.symmRight _ hθ hθs z' hz'm
    have hdom : ∀ x ∈ unSetVal (evalElem θ.env₁ v),
        evalTransport (θ.restrict n) v x = evalTransport θ v x := fun x hx ↦
      ihv gv hParam hn hθ ((bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ).1) x).mpr hx)
    have hinv1 : invOnSet (unSetVal (evalElem θ.env₁ v)) (evalTransport (θ.restrict n) v) z' =
        a := by
      rw [← htr_z', ← hdom a ha]
      refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
      rw [hdom x hx, hdom y hy] at hxy
      have hxm := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ).1) x).mpr hx
      have hym := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ).1) y).mpr hy
      rw [← gv.symmLeft _ hθ hθs x hxm, ← gv.symmLeft _ hθ hθs y hym, hxy]
    have hinv2 : invOnSet (unSetVal (evalElem θ.env₁ v)) (evalTransport θ v) z' = a := by
      rw [← htr_z']
      refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
      have hxm := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ).1) x).mpr hx
      have hym := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ).1) y).mpr hy
      rw [← gv.symmLeft _ hθ hθs x hxm, ← gv.symmLeft _ hθ hθs y hym, hxy]
    dsimp only; rw [hinv1, hinv2]
    have hcons : IsoEnv.cons (.fixed a z') (θ.restrict n) =
        (IsoEnv.cons (.fixed a z') θ).restrict (n + 1) := by
      funext k; cases k with
      | zero => simp [IsoEnv.restrict]
      | succ k => simp [IsoEnv.restrict]
    have hθ' : CtxIso (.decl v :: Γ) (IsoEnv.cons (.fixed a z') θ) := by
      have hc := ctxIso_cons hθ ((typeIso_of_not_isClassShape hnv).mpr
        ⟨a, evalTransport θ v a, rfl, ham, gv.mapMem _ hθ a ham, rfl⟩)
      rwa [htr_z'] at hc
    have hfa := appVal_mem_of_mem_semPiSet hym ha
    have hfam : bttMem (appVal y a) (eval (IsoEnv.cons (.fixed a z') θ).env₁ w) := by
      simpa using (bttMem_iff_mem_unSetVal
        (gw.isSet _ (sat_cons_decl.mpr ⟨(ctxIso_sat hθ).1, ham⟩)) _).mpr hfa
    rw [hcons]
    exact ihw gw (ctxParam_decl_set hParam gv hnv)
      (by simpa using Nat.succ_le_succ hn) hθ' hfam
  | emptyCtx h => intro _ _ _ _ _ _ hθ _; exact False.elim (h _ (ctxIso_sat hθ).1)

/-- `IsoEnv.restrict` at `numVars Γ` gives `SameShape` between any two composable `CtxIso Γ`
environments and `ValidIsoTree` on every slot. -/
theorem sameShape_and_valid_restrict : ∀ {Γ : Ctx} {θ₁ θ₂ : IsoEnv.{u}},
    CtxIso Γ θ₁ → CtxIso Γ θ₂ → θ₁.env₂ = θ₂.env₁ →
    ∀ k, SameShape (θ₁.restrict (numVars Γ) k) (θ₂.restrict (numVars Γ) k) ∧
      ValidIsoTree (θ₁.restrict (numVars Γ) k) := by
  intro Γ θ₁ θ₂ h1 h2 hmid k
  by_cases hlt : k < numVars Γ
  · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp (lookupVar_isSome_of_lt_numVars hlt)
    have ht1 := typeIso_of_lookupVar h1 hty
    have ht2 := typeIso_of_lookupVar h2 hty
    simp only [IsoEnv.restrict, hlt, ↓reduceIte]
    exact ⟨typeIso_sameShape ht1 ht2 (congrFun hmid k), validIsoTree_of_typeIso ht1⟩
  · simp only [IsoEnv.restrict, hlt, ↓reduceIte]
    exact ⟨.fixed _ _ _ _, .fixed _ _⟩

end BasicHelpers

section GoodTypeSection

/-- Structural well-behavedness of a set or class type `σ` in context `Γ`. -/
@[expose] def GoodType (Γ : Ctx) : Expr → Prop
  | .setType => True
  | .sub τ φ =>
      if isClassShape τ then
        GoodType Γ τ ∧
          (∀ θ : IsoEnv.{u}, CtxIso (.decl τ :: Γ) θ → eval θ.env₁ φ = eval θ.env₂ φ)
      else GoodSet.{u} Γ (.sub τ φ) ∧ SetShape.{u} Γ (.sub τ φ)
  | .sigma τ γ =>
      if isClassShape τ || isClassShape γ then
        GoodType Γ τ ∧ CtxParam.{u} (.decl τ :: Γ) ∧ GoodType (.decl τ :: Γ) γ
      else GoodSet.{u} Γ (.sigma τ γ) ∧ SetShape.{u} Γ (.sigma τ γ)
  | s => GoodSet.{u} Γ s ∧ SetShape.{u} Γ s

/-- `GoodType` on `.setType`. -/
@[simp] theorem goodType_setType (Γ : Ctx) : GoodType.{u} Γ .setType := trivial

/-- `GoodType` on a subclass `.sub τ φ`. -/
theorem goodType_sub_iff (Γ : Ctx) (τ φ : Expr) :
    GoodType.{u} Γ (.sub τ φ) ↔
      if isClassShape τ then
        GoodType.{u} Γ τ ∧
          (∀ θ : IsoEnv.{u}, CtxIso (.decl τ :: Γ) θ → eval θ.env₁ φ = eval θ.env₂ φ)
      else GoodSet.{u} Γ (.sub τ φ) ∧ SetShape.{u} Γ (.sub τ φ) := Iff.rfl

/-- `GoodType` on a dependent pair `.sigma τ γ`. -/
theorem goodType_sigma_iff (Γ : Ctx) (τ γ : Expr) :
    GoodType.{u} Γ (.sigma τ γ) ↔
      if isClassShape τ || isClassShape γ then
        GoodType.{u} Γ τ ∧ CtxParam.{u} (.decl τ :: Γ) ∧ GoodType.{u} (.decl τ :: Γ) γ
      else GoodSet.{u} Γ (.sigma τ γ) ∧ SetShape.{u} Γ (.sigma τ γ) := Iff.rfl

/-- On a non-class expression, `GoodType Γ s` is `GoodSet Γ s ∧ SetShape Γ s`. -/
theorem goodType_of_not_isClassShape {Γ : Ctx} {s : Expr} (hnc : isClassShape s = false) :
    GoodType.{u} Γ s ↔ GoodSet.{u} Γ s ∧ SetShape.{u} Γ s := by
  cases s with
  | setType => simp at hnc
  | sub τ φ => simp at hnc; simp [GoodType, hnc]
  | sigma τ γ =>
    simp [Bool.or_eq_false_iff] at hnc
    simp [GoodType, hnc.1, hnc.2]
  | _ => rfl

/-- `GoodType Γ σ` together with `CtxParam Γ` yields `CtxParam (.decl σ :: Γ)`. -/
theorem goodType_ctxParam : ∀ {Γ : Ctx} {σ : Expr},
    CtxParam.{u} Γ → GoodType.{u} Γ σ → CtxParam.{u} (.decl σ :: Γ)
  | _, .setType, hΓ, _ => ctxParam_decl_setType hΓ
  | _, .sub τ φ, hΓ, hg => by
      by_cases hc : isClassShape τ = true
      · simp only [GoodType, hc, ↓reduceIte] at hg
        exact ctxParam_decl_sub (goodType_ctxParam hΓ hg.1) hc hg.2
      · have hnc : isClassShape τ = false := Bool.eq_false_iff.mpr hc
        simp only [GoodType, hnc, Bool.false_eq_true, ↓reduceIte] at hg
        exact ctxParam_decl_set hΓ hg.1 (by simp [hnc])
  | _, .sigma τ γ, hΓ, hg => by
      by_cases hc : (isClassShape τ || isClassShape γ) = true
      · simp only [GoodType, hc, ↓reduceIte] at hg
        exact ctxParam_decl_sigma (goodType_ctxParam hg.2.1 hg.2.2) hc
      · have hnc : (isClassShape τ || isClassShape γ) = false := Bool.eq_false_iff.mpr hc
        simp only [GoodType, hnc, Bool.false_eq_true, ↓reduceIte] at hg
        exact ctxParam_decl_set hΓ hg.1 (by simp [hnc])
  | _, .var _, hΓ, hg | _, .boolType, hΓ, hg | _, .boolLit _, hΓ, hg
  | _, .pair _ _, hΓ, hg | _, .fst _, hΓ, hg | _, .snd _, hΓ, hg
  | _, .pi _ _, hΓ, hg | _, .lam _ _, hΓ, hg | _, .app _ _, hΓ, hg
  | _, .eq _ _, hΓ, hg | _, .isoEq _ _ _, hΓ, hg | _, .forallE _ _, hΓ, hg
  | _, .existsE _ _, hΓ, hg | _, .notE _, hΓ, hg | _, .orE _ _, hΓ, hg
  | _, .andE _ _, hΓ, hg | _, .impE _ _, hΓ, hg | _, .iffE _ _, hΓ, hg
  | _, .theE _ _, hΓ, hg => ctxParam_decl_set hΓ hg.1 rfl

/-- `IsoEnv.restrict` at `≥ numVars Γ` preserves `TypeIso` on any `GoodType Γ σ`. -/
theorem typeIso_restrict : ∀ {Γ : Ctx} {σ : Expr} {θ : IsoEnv.{u}} {t : IsoTree.{u}} {n : ℕ},
    CtxParam.{u} Γ → GoodType.{u} Γ σ → CtxIso Γ θ → numVars Γ ≤ n →
    (TypeIso (θ.restrict n) σ t ↔ TypeIso θ σ t) := by
  intro Γ σ
  induction σ generalizing Γ with
  | setType => intro _ _ _ _ _ _ _; rw [typeIso_setType, typeIso_setType]
  | sub τ φ ihτ _ =>
    intro θ t n hΓ hg hθ hn
    by_cases hc : isClassShape τ = true
    · simp only [GoodType, hc, ↓reduceIte] at hg
      rw [typeIso_sub_of_isClassShape hc, typeIso_sub_of_isClassShape hc,
        isoEnv_env₁_restrict, isoEnv_env₂_restrict, ihτ hΓ hg.1 hθ hn]
    · have hncs : isClassShape (.sub τ φ) = false := by
        simp [Bool.eq_false_iff.mpr hc]
      rw [goodType_of_not_isClassShape hncs] at hg
      rw [typeIso_of_not_isClassShape hncs, typeIso_of_not_isClassShape hncs,
        isoEnv_env₁_restrict, isoEnv_env₂_restrict]
      exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
        and_congr_right fun ha ↦ and_congr_right fun _ ↦ by
          rw [evalTransport_restrict hg.2 hg.1 hΓ hn hθ ha]
  | sigma τ γ ihτ ihγ =>
    intro θ t n hΓ hg hθ hn
    by_cases hc : (isClassShape τ || isClassShape γ) = true
    · simp only [GoodType, hc, ↓reduceIte] at hg
      rw [typeIso_sigma_of_isClassShape hc, typeIso_sigma_of_isClassShape hc]
      refine exists_congr fun t₁ ↦ exists_congr fun t₂ ↦ and_congr_right fun _ ↦ ?_
      have h1 := ihτ hΓ hg.1 hθ hn (t := t₁)
      have hcons : IsoEnv.cons t₁ (θ.restrict n) = (IsoEnv.cons t₁ θ).restrict (n + 1) := by
        funext k; cases k with
        | zero => simp [IsoEnv.restrict]
        | succ k => simp [IsoEnv.restrict]
      refine ⟨fun ⟨ht1, ht2⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ?_⟩
      · have ht1' := h1.mp ht1
        rw [hcons] at ht2
        exact ⟨ht1', (ihγ hg.2.1 hg.2.2 (ctxIso_cons hθ ht1')
          (by simpa using Nat.succ_le_succ hn)).mp ht2⟩
      · rw [hcons]
        exact ⟨h1.mpr ht1, (ihγ hg.2.1 hg.2.2 (ctxIso_cons hθ ht1)
          (by simpa using Nat.succ_le_succ hn)).mpr ht2⟩
    · have hncs : isClassShape (.sigma τ γ) = false := by
        simpa using Bool.eq_false_iff.mpr hc
      rw [goodType_of_not_isClassShape hncs] at hg
      rw [typeIso_of_not_isClassShape hncs, typeIso_of_not_isClassShape hncs,
        isoEnv_env₁_restrict, isoEnv_env₂_restrict]
      exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
        and_congr_right fun ha ↦ and_congr_right fun _ ↦ by
          rw [evalTransport_restrict hg.2 hg.1 hΓ hn hθ ha]
  | _ =>
    intro θ t n hΓ hg hθ hn
    rw [typeIso_of_not_isClassShape rfl, typeIso_of_not_isClassShape rfl,
      isoEnv_env₁_restrict, isoEnv_env₂_restrict]
    exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
      and_congr_right fun ha ↦ and_congr_right fun _ ↦ by
        rw [evalTransport_restrict hg.2 hg.1 hΓ hn hθ ha]

/-- Existential lifting across a `CtxIso Γ θ`: every `a₁ ∈ eval θ.env₁ σ` lifts to a `TypeIso`
witness `t` with `t.val₁ = a₁`. -/
theorem exists_typeIso_left : ∀ {Γ : Ctx} {σ : Expr} {θ : IsoEnv.{u}} {a₁ : ZFSet.{u}},
    GoodType.{u} Γ σ → CtxIso Γ θ → bttMem a₁ (eval θ.env₁ σ) →
    ∃ t : IsoTree.{u}, TypeIso θ σ t ∧ t.val₁ = a₁ := by
  intro Γ σ
  induction σ generalizing Γ with
  | setType =>
    intro θ a₁ _ _ ha₁
    rw [eval_setType, bttMem_semSett] at ha₁
    obtain ⟨A, rfl⟩ := ha₁
    exact ⟨.sort A A (idBij A),
      typeIso_setType.mpr ⟨A, A, idBij A, rfl, idBij_mem_semBijSet A⟩, rfl⟩
  | sub τ φ ihτ _ =>
    intro θ a₁ hg hθ ha₁
    by_cases hc : isClassShape τ = true
    · simp only [GoodType, hc, ↓reduceIte] at hg
      rw [eval_sub, bttMem_semSub] at ha₁
      obtain ⟨t, ht, hv1⟩ := ihτ hg.1 hθ ha₁.1
      have hφ := hg.2 (IsoEnv.cons t θ) (ctxIso_cons hθ ht)
      simp only [IsoEnv.env₁_cons, IsoEnv.env₂_cons, hv1] at hφ
      exact ⟨t, (typeIso_sub_of_isClassShape hc).mpr
        ⟨ht, hv1.symm ▸ ha₁.2, hφ.symm.trans ha₁.2⟩, hv1⟩
    · have hnc : isClassShape (.sub τ φ) = false := by
        simp [Bool.eq_false_iff.mpr hc]
      rw [goodType_of_not_isClassShape hnc] at hg
      exact ⟨.fixed a₁ (evalTransport θ (.sub τ φ) a₁),
        (typeIso_of_not_isClassShape hnc).mpr
          ⟨a₁, evalTransport θ (.sub τ φ) a₁, rfl, ha₁, hg.1.mapMem θ hθ a₁ ha₁, rfl⟩, rfl⟩
  | sigma τ γ ihτ ihγ =>
    intro θ a₁ hg hθ ha₁
    by_cases hc : (isClassShape τ || isClassShape γ) = true
    · simp only [GoodType, hc, ↓reduceIte] at hg
      rw [eval_sigma, bttMem_semSigma] at ha₁
      obtain ⟨x₁, y₁, rfl, hx₁, hy₁⟩ := ha₁
      obtain ⟨t₁, ht₁, hv1⟩ := ihτ hg.1 hθ hx₁
      obtain ⟨t₂, ht₂, hv2⟩ :=
        ihγ hg.2.2 (ctxIso_cons hθ ht₁) (by rw [IsoEnv.env₁_cons, hv1]; exact hy₁)
      exact ⟨.pair t₁ t₂, (typeIso_sigma_of_isClassShape hc).mpr ⟨t₁, t₂, rfl, ht₁, ht₂⟩,
        by simp [hv1, hv2]⟩
    · have hnc : isClassShape (.sigma τ γ) = false := by
        simpa using Bool.eq_false_iff.mpr hc
      rw [goodType_of_not_isClassShape hnc] at hg
      exact ⟨.fixed a₁ (evalTransport θ (.sigma τ γ) a₁),
        (typeIso_of_not_isClassShape hnc).mpr
          ⟨a₁, evalTransport θ (.sigma τ γ) a₁, rfl, ha₁, hg.1.mapMem θ hθ a₁ ha₁, rfl⟩, rfl⟩
  | _ =>
    intro θ a₁ hg hθ ha₁
    exact ⟨.fixed a₁ (evalTransport θ _ a₁),
      (typeIso_of_not_isClassShape rfl).mpr
        ⟨a₁, evalTransport θ _ a₁, rfl, ha₁, hg.1.mapMem θ hθ a₁ ha₁, rfl⟩, rfl⟩

/-- Replacing any subset of `IsIdTree` slots in a `CtxIso Γ θ₁` with `.fixed` preserves `TypeIso`
on every `GoodType Γ σ`. -/
theorem typeIso_eq_of_replace_idTrees : ∀ {Γ : Ctx} {σ : Expr} {θ₁ θ₂ : IsoEnv.{u}}
    {t : IsoTree.{u}},
    CtxParam.{u} Γ → GoodType.{u} Γ σ → CtxIso Γ θ₁ →
    (∀ k, θ₂ k = θ₁ k ∨ (IsIdTree (θ₁ k) ∧ θ₂ k = .fixed (θ₁ k).val₁ (θ₁ k).val₁)) →
    (TypeIso θ₂ σ t ↔ TypeIso θ₁ σ t) := by
  have henv : ∀ {θ₁ θ₂ : IsoEnv.{u}},
      (∀ k, θ₂ k = θ₁ k ∨ (IsIdTree (θ₁ k) ∧ θ₂ k = .fixed (θ₁ k).val₁ (θ₁ k).val₁)) →
      θ₂.env₁ = θ₁.env₁ ∧ θ₂.env₂ = θ₁.env₂ := by
    intro θ₁ θ₂ hrep
    constructor <;> funext k <;> rcases hrep k with h | ⟨hid, h⟩
    · simp [IsoEnv.env₁_at, h]
    · simp [IsoEnv.env₁_at, h]
    · simp [IsoEnv.env₂_at, h]
    · simp [IsoEnv.env₂_at, h, isIdTree_val_eq hid]
  intro Γ σ
  induction σ generalizing Γ with
  | setType => intro _ _ _ _ _ _ _; rw [typeIso_setType, typeIso_setType]
  | sub τ φ ihτ _ =>
    intro θ₁ θ₂ t hΓ hg hθ₁ hrep
    obtain ⟨he1, he2⟩ := henv hrep
    by_cases hc : isClassShape τ = true
    · simp only [GoodType, hc, ↓reduceIte] at hg
      rw [typeIso_sub_of_isClassShape hc, typeIso_sub_of_isClassShape hc, he1, he2,
        ihτ hΓ hg.1 hθ₁ hrep]
    · have hnc : isClassShape (.sub τ φ) = false := by
        simp [Bool.eq_false_iff.mpr hc]
      rw [goodType_of_not_isClassShape hnc] at hg
      rw [typeIso_of_not_isClassShape hnc, typeIso_of_not_isClassShape hnc, he1, he2]
      exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
        and_congr_right fun ha ↦ and_congr_right fun _ ↦ by
          rw [evalTransport_eq_of_replace_idTrees hg.2 hg.1 hΓ hθ₁ hrep ha]
  | sigma τ γ ihτ ihγ =>
    intro θ₁ θ₂ t hΓ hg hθ₁ hrep
    obtain ⟨he1, he2⟩ := henv hrep
    by_cases hc : (isClassShape τ || isClassShape γ) = true
    · simp only [GoodType, hc, ↓reduceIte] at hg
      rw [typeIso_sigma_of_isClassShape hc, typeIso_sigma_of_isClassShape hc]
      refine exists_congr fun t₁ ↦ exists_congr fun t₂ ↦ and_congr_right fun _ ↦ ?_
      have h1 := ihτ hΓ hg.1 hθ₁ hrep (t := t₁)
      have hrep' : ∀ k, IsoEnv.cons t₁ θ₂ k = IsoEnv.cons t₁ θ₁ k ∨
          (IsIdTree (IsoEnv.cons t₁ θ₁ k) ∧ IsoEnv.cons t₁ θ₂ k =
            .fixed (IsoEnv.cons t₁ θ₁ k).val₁ (IsoEnv.cons t₁ θ₁ k).val₁) := by
        intro k; cases k with
        | zero => exact Or.inl rfl
        | succ k => exact hrep k
      refine ⟨fun ⟨ht1, ht2⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ?_⟩
      · have ht1' := h1.mp ht1
        exact ⟨ht1', (ihγ hg.2.1 hg.2.2 (ctxIso_cons hθ₁ ht1') hrep').mp ht2⟩
      · exact ⟨h1.mpr ht1, (ihγ hg.2.1 hg.2.2 (ctxIso_cons hθ₁ ht1) hrep').mpr ht2⟩
    · have hnc : isClassShape (.sigma τ γ) = false := by
        simpa using Bool.eq_false_iff.mpr hc
      rw [goodType_of_not_isClassShape hnc] at hg
      rw [typeIso_of_not_isClassShape hnc, typeIso_of_not_isClassShape hnc, he1, he2]
      exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
        and_congr_right fun ha ↦ and_congr_right fun _ ↦ by
          rw [evalTransport_eq_of_replace_idTrees hg.2 hg.1 hΓ hθ₁ hrep ha]
  | _ =>
    intro θ₁ θ₂ t hΓ hg hθ₁ hrep
    obtain ⟨he1, he2⟩ := henv hrep
    rw [typeIso_of_not_isClassShape rfl, typeIso_of_not_isClassShape rfl, he1, he2]
    exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
      and_congr_right fun ha ↦ and_congr_right fun _ ↦ by
        rw [evalTransport_eq_of_replace_idTrees hg.2 hg.1 hΓ hθ₁ hrep ha]

/-- Under a fresh environment avoiding `∅`, `∅` belongs to no `GoodType`. -/
theorem not_bttMem_empty_of_goodType {Γ : Ctx} {σ : Expr} {ρ : Env.{u}}
    (hg : GoodType.{u} Γ σ) (hfr : FreshEnv Γ {∅} ρ) : ¬ bttMem ∅ (eval ρ σ) := by
  by_cases hc : isClassShape σ = true
  · exact not_bttMem_class_empty hc ρ
  · have hnc : isClassShape σ = false := Bool.eq_false_iff.mpr hc
    rw [goodType_of_not_isClassShape hnc] at hg
    intro hmem
    exact (hg.1.freshNoValSet {∅} ρ hfr ∅ hmem).2 (ZFSet.mem_singleton.mpr rfl) rfl

end GoodTypeSection

section IsoOfTermAlgebra

/-- Shifting a term by `1` under `IsoEnv.cons` leaves `isoOfTerm` unchanged (the type `σ` is only
inspected for its class-tree shape). -/
theorem isoOfTerm_cons_shift_one (t₀ : IsoTree.{u}) (θ : IsoEnv.{u}) :
    ∀ (σ e : Expr), isoOfTerm (IsoEnv.cons t₀ θ) (shift 1 0 e) σ = isoOfTerm θ e σ
  | .setType, e => by
      simp only [isoOfTerm, IsoEnv.env₁_cons, IsoEnv.env₂_cons, evalElem_shift_one]
      congr 1; apply mkFunVal_congr; intro y _
      exact evalTransport_shift_one t₀ θ e y
  | .sub τ _, e => by
      simp only [isoOfTerm]
      split_ifs
      · exact isoOfTerm_cons_shift_one t₀ θ τ e
      · simp [IsoEnv.env₁_cons, IsoEnv.env₂_cons]
  | .sigma τ γ, e => by
      simp only [isoOfTerm]
      split_ifs
      · exact congrArg₂ IsoTree.pair (isoOfTerm_cons_shift_one t₀ θ τ (.fst e))
          (isoOfTerm_cons_shift_one t₀ θ γ (.snd e))
      · simp [IsoEnv.env₁_cons, IsoEnv.env₂_cons]
  | .var _, _ | .boolType, _ | .boolLit _, _ | .pair _ _, _ | .fst _, _ | .snd _, _
  | .pi _ _, _ | .lam _ _, _ | .app _ _, _ | .eq _ _, _ | .isoEq _ _ _, _
  | .forallE _ _, _ | .existsE _ _, _ | .notE _, _ | .orE _ _, _ | .andE _ _, _
  | .impE _ _, _ | .iffE _ _, _ | .theE _ _, _ => by
      simp [isoOfTerm, IsoEnv.env₁_cons, IsoEnv.env₂_cons]

/-- Non-class substitution in the type argument does not alter `isoOfTerm`. -/
theorem isoOfTerm_psubst_type (θ : IsoEnv.{u}) {sub : ℕ → Expr}
    (hsub : ∀ k, isClassShape (sub k) = false) :
    ∀ (σ e : Expr), isoOfTerm θ e (psubst sub σ) = isoOfTerm θ e σ
  | .setType, _ => rfl
  | .sub τ _, e => by
      simp only [psubst, isoOfTerm, isClassShape_psubst hsub τ]
      split_ifs
      · exact isoOfTerm_psubst_type θ hsub τ e
      · rfl
  | .sigma τ γ, e => by
      have hlift : ∀ k, isClassShape (liftSub sub k) = false := fun k ↦ by
        cases k with
        | zero => rfl
        | succ k => simp [isClassShape_shift, hsub k]
      by_cases hc : (isClassShape τ || isClassShape γ) = true
      · have hc' :
            (isClassShape (psubst sub τ) || isClassShape (psubst (liftSub sub) γ)) = true := by
          simpa [isClassShape_psubst hsub τ, isClassShape_psubst hlift γ] using hc
        simpa [hc, hc'] using
          ⟨isoOfTerm_psubst_type θ hsub τ (.fst e), isoOfTerm_psubst_type θ hlift γ (.snd e)⟩
      · have hnc : (isClassShape τ || isClassShape γ) = false := Bool.eq_false_iff.mpr hc
        have hnc' :
            (isClassShape (psubst sub τ) || isClassShape (psubst (liftSub sub) γ)) = false := by
          simpa [isClassShape_psubst hsub τ, isClassShape_psubst hlift γ] using hnc
        simp [hnc, hnc']
  | .var k, e => by
      change isoOfTerm θ e (sub k) = .fixed (evalElem θ.env₁ e) (evalElem θ.env₂ e)
      exact isoOfTerm_of_not_isClassShape (hsub k)
  | .boolType, _ | .boolLit _, _ | .pair _ _, _ | .fst _, _ | .snd _, _
  | .pi _ _, _ | .lam _ _, _ | .app _ _, _ | .eq _ _, _ | .isoEq _ _ _, _
  | .forallE _ _, _ | .existsE _ _, _ | .notE _, _ | .orE _ _, _ | .andE _ _, _
  | .impE _ _, _ | .iffE _ _, _ | .theE _ _, _ => rfl

/-- `isoOfTerm` depends only on `projHead` and `evalElem` at `θ.env₁`/`θ.env₂` on every
projection path. -/
theorem isoOfTerm_eq_of_projHead_eval_eq (θ : IsoEnv.{u}) :
    ∀ (σ e₁ e₂ : Expr),
    projHead e₁ = projHead e₂ →
    evalElem θ.env₁ e₁ = evalElem θ.env₁ e₂ →
    evalElem θ.env₂ e₁ = evalElem θ.env₂ e₂ →
    isoOfTerm θ e₁ σ = isoOfTerm θ e₂ σ
  | .setType, e₁, e₂, hph, he1, he2 => by
      simp only [isoOfTerm, he1, he2]
      congr 1; apply mkFunVal_congr; intro y _
      exact evalTransport_eq_of_projHead_eq θ hph y
  | .sub τ _, e₁, e₂, hph, he1, he2 => by
      simp only [isoOfTerm]
      split_ifs
      · exact isoOfTerm_eq_of_projHead_eval_eq θ τ e₁ e₂ hph he1 he2
      · simp [he1, he2]
  | .sigma τ γ, e₁, e₂, hph, he1, he2 => by
      simp only [isoOfTerm]
      split_ifs
      · exact congrArg₂ IsoTree.pair
          (isoOfTerm_eq_of_projHead_eval_eq θ τ (.fst e₁) (.fst e₂)
            (by rw [projHead_fst, projHead_fst, hph])
            (by simp only [evalElem, eval_fst, SemVal.toElem_elem]; exact congrArg fstVal he1)
            (by simp only [evalElem, eval_fst, SemVal.toElem_elem]; exact congrArg fstVal he2))
          (isoOfTerm_eq_of_projHead_eval_eq θ γ (.snd e₁) (.snd e₂)
            (by rw [projHead_snd, projHead_snd, hph])
            (by simp only [evalElem, eval_snd, SemVal.toElem_elem]; exact congrArg sndVal he1)
            (by simp only [evalElem, eval_snd, SemVal.toElem_elem]; exact congrArg sndVal he2))
      · simp [he1, he2]
  | .var _, _, _, _, he1, he2 | .boolType, _, _, _, he1, he2 | .boolLit _, _, _, _, he1, he2
  | .pair _ _, _, _, _, he1, he2 | .fst _, _, _, _, he1, he2 | .snd _, _, _, _, he1, he2
  | .pi _ _, _, _, _, he1, he2 | .lam _ _, _, _, _, he1, he2 | .app _ _, _, _, _, he1, he2
  | .eq _ _, _, _, _, he1, he2 | .isoEq _ _ _, _, _, _, he1, he2
  | .forallE _ _, _, _, _, he1, he2 | .existsE _ _, _, _, _, he1, he2
  | .notE _, _, _, _, he1, he2 | .orE _ _, _, _, _, he1, he2 | .andE _ _, _, _, _, he1, he2
  | .impE _ _, _, _, _, he1, he2 | .iffE _ _, _, _, _, he1, he2
  | .theE _ _, _, _, _, he1, he2 => by simp [isoOfTerm, he1, he2]

/-- `isoOfTerm` produces trees of the same shape for composable environments at the same term
and type. -/
theorem isoOfTerm_sameShape {θ₁ θ₂ : IsoEnv.{u}} (hmid : θ₁.env₂ = θ₂.env₁) :
    ∀ (σ e : Expr), SameShape (isoOfTerm θ₁ e σ) (isoOfTerm θ₂ e σ)
  | .setType, e => by
      simp only [isoOfTerm, hmid]; exact .sort _ _ _ _ _
  | .sub τ _, e => by
      simp only [isoOfTerm]; split_ifs
      · exact isoOfTerm_sameShape hmid τ e
      · exact .fixed _ _ _ _
  | .sigma τ γ, e => by
      simp only [isoOfTerm]; split_ifs
      · exact .pair (isoOfTerm_sameShape hmid τ (.fst e)) (isoOfTerm_sameShape hmid γ (.snd e))
      · exact .fixed _ _ _ _
  | .var _, _ | .boolType, _ | .boolLit _, _ | .pair _ _, _ | .fst _, _
  | .snd _, _ | .pi _ _, _ | .lam _ _, _ | .app _ _, _ | .eq _ _, _
  | .isoEq _ _ _, _ | .forallE _ _, _ | .existsE _ _, _ | .notE _, _
  | .orE _ _, _ | .andE _ _, _ | .impE _ _, _ | .iffE _ _, _
  | .theE _ _, _ => .fixed _ _ _ _

/-- `isoOfTerm` commutes with `.symm` when every sort projection of `u` is a `GoodSet`. -/
theorem isoOfTerm_symm {Γ : Ctx} {θ : IsoEnv.{u}} (hΓ : CtxParam.{u} Γ) (hθ : CtxIso Γ θ) :
    ∀ (σ u : Expr),
    (∀ p τ, walkClassType p σ = some τ → stripSub τ = .setType →
      GoodSet.{u} Γ (applyProjPath p u)) →
    (isoOfTerm θ u σ).symm = isoOfTerm θ.symm u σ
  | .setType, u, hgs => by
      have gs : GoodSet.{u} Γ u := hgs [] .setType rfl rfl
      simp [isoEnv_env₁_symm, isoEnv_env₂_symm, invBij_mkFunVal_eq hΓ gs hθ]
  | .sub τ _, u, hgs => by
      by_cases hc : isClassShape τ = true
      · have ih := isoOfTerm_symm hΓ hθ τ u fun p τ₀ hw hst ↦ by
          cases p with
          | nil =>
            have h : τ = τ₀ := by simpa using hw
            subst h; exact hgs [] (.sub τ _) rfl hst
          | cons d p => exact hgs (d :: p) τ₀ (by simp [hc, hw]) hst
        simpa [hc] using ih
      · have hnc : isClassShape τ = false := Bool.eq_false_iff.mpr hc
        simp [hnc]
  | .sigma τ γ, u, hgs => by
      by_cases hc : (isClassShape τ || isClassShape γ) = true
      · have ih1 := isoOfTerm_symm hΓ hθ τ (.fst u) fun p τ₀ hw hst ↦
          hgs (false :: p) τ₀ (by simp [hc, hw]) hst
        have ih2 := isoOfTerm_symm hΓ hθ γ (.snd u) fun p τ₀ hw hst ↦
          hgs (true :: p) τ₀ (by simp [hc, hw]) hst
        simpa [hc] using ⟨ih1, ih2⟩
      · have hnc : (isClassShape τ || isClassShape γ) = false := Bool.eq_false_iff.mpr hc
        simp [hnc]
  | .var _, _, _ | .boolType, _, _ | .boolLit _, _, _ | .pair _ _, _, _ | .fst _, _, _
  | .snd _, _, _ | .pi _ _, _, _ | .lam _ _, _, _ | .app _ _, _, _ | .eq _ _, _, _
  | .isoEq _ _ _, _, _ | .forallE _ _, _, _ | .existsE _ _, _, _ | .notE _, _, _
  | .orE _ _, _, _ | .andE _ _, _, _ | .impE _ _, _, _ | .iffE _ _, _, _
  | .theE _ _, _, _ => by simp

/-- `isoOfTerm` commutes with `.trans` when every sort projection of `u` is a `GoodSet`. -/
theorem isoOfTerm_trans {Γ : Ctx} {θ₁ θ₂ : IsoEnv.{u}} (hΓ : CtxParam.{u} Γ)
    (hθ₁ : CtxIso Γ θ₁) (hθ₂ : CtxIso Γ θ₂)
    (hmid : θ₁.env₂ = θ₂.env₁) (hsh : ∀ k, SameShape (θ₁ k) (θ₂ k)) :
    ∀ (σ u : Expr),
    (∀ p τ, walkClassType p σ = some τ → stripSub τ = .setType →
      GoodSet.{u} Γ (applyProjPath p u)) →
    (isoOfTerm θ₁ u σ).trans (isoOfTerm θ₂ u σ) = isoOfTerm (θ₁.trans θ₂) u σ
  | .setType, u, hgs => by
      have gs : GoodSet.{u} Γ u := hgs [] .setType rfl rfl
      have he := isoEnv_env_trans hsh
      have hcmp :
          compBij (unSetVal (evalElem θ₁.env₁ u))
            (mkFunVal (unSetVal (evalElem θ₁.env₁ u)) (evalTransport θ₁ u))
            (mkFunVal (unSetVal (evalElem θ₁.env₂ u)) (evalTransport θ₂ u)) =
          mkFunVal (unSetVal (evalElem θ₁.env₁ u)) (evalTransport (θ₁.trans θ₂) u) := by
        simpa [he.1, hmid] using compBij_mkFunVal_eq hΓ gs hθ₁ hθ₂ hmid hsh
      simp [he.1, he.2, ← hmid, hcmp]
  | .sub τ _, u, hgs => by
      by_cases hc : isClassShape τ = true
      · have ih := isoOfTerm_trans hΓ hθ₁ hθ₂ hmid hsh τ u fun p τ₀ hw hst ↦ by
          cases p with
          | nil =>
            have h : τ = τ₀ := by simpa using hw
            subst h; exact hgs [] (.sub τ _) rfl hst
          | cons d p => exact hgs (d :: p) τ₀ (by simp [hc, hw]) hst
        simpa [hc] using ih
      · have hnc : isClassShape τ = false := Bool.eq_false_iff.mpr hc
        have he := isoEnv_env_trans hsh
        simp [hnc, he.1, he.2]
  | .sigma τ γ, u, hgs => by
      by_cases hc : (isClassShape τ || isClassShape γ) = true
      · have ih1 := isoOfTerm_trans hΓ hθ₁ hθ₂ hmid hsh τ (.fst u) fun p τ₀ hw hst ↦
          hgs (false :: p) τ₀ (by simp [hc, hw]) hst
        have ih2 := isoOfTerm_trans hΓ hθ₁ hθ₂ hmid hsh γ (.snd u) fun p τ₀ hw hst ↦
          hgs (true :: p) τ₀ (by simp [hc, hw]) hst
        simpa [hc] using ⟨ih1, ih2⟩
      · have hnc : (isClassShape τ || isClassShape γ) = false := Bool.eq_false_iff.mpr hc
        have he := isoEnv_env_trans hsh
        simp [hnc, he.1, he.2]
  | .var _, _, _ | .boolType, _, _ | .boolLit _, _, _ | .pair _ _, _, _ | .fst _, _, _
  | .snd _, _, _ | .pi _ _, _, _ | .lam _ _, _, _ | .app _ _, _, _ | .eq _ _, _, _
  | .isoEq _ _ _, _, _ | .forallE _ _, _, _ | .existsE _ _, _, _ | .notE _, _, _
  | .orE _ _, _, _ | .andE _ _, _, _ | .impE _ _, _, _ | .iffE _ _, _, _
  | .theE _ _, _, _ => by
      have he := isoEnv_env_trans hsh; simp [he.1, he.2]

/-- On an `IsIdTree` environment `θ`, `isoOfTerm θ u σ` is an `IsIdTree` and satisfies
`TypeIso θ σ (isoOfTerm θ u σ)`. -/
theorem isoOfTerm_isIdTree_and_typeIso : ∀ {Γ : Ctx} {σ u : Expr} {θ : IsoEnv.{u}},
    GoodType.{u} Γ σ → CtxIso Γ θ → (∀ k, IsIdTree (θ k)) →
    bttMem (evalElem θ.env₁ u) (eval θ.env₁ σ) →
    (∀ p τ, walkClassType p σ = some τ → stripSub τ = .setType →
      GoodSet.{u} Γ (applyProjPath p u)) →
    IsIdTree (isoOfTerm θ u σ) ∧ TypeIso θ σ (isoOfTerm θ u σ) := by
  intro Γ σ
  induction σ generalizing Γ with
  | setType =>
    intro u θ _ hθ hid hu hgs
    have heq : θ.env₁ = θ.env₂ := funext fun k ↦ isIdTree_val_eq (hid k)
    have gs : GoodSet.{u} Γ u := hgs [] .setType rfl rfl
    have hS1 := gs.isSet θ.env₁ (ctxIso_sat hθ).1
    have hmk : mkFunVal (unSetVal (evalElem θ.env₁ u)) (evalTransport θ u) =
        idBij (unSetVal (evalElem θ.env₁ u)) := by
      refine ext_semPiSet
        (mkFunVal_mem_semPiSet.mpr fun y hy ↦ by
          rw [gs.idEq θ hθ hid y ((bttMem_iff_mem_unSetVal hS1 y).mpr hy)]; exact hy)
        (mem_semBijSet.mp (idBij_mem_semBijSet _)).1 fun y hy ↦ ?_
      rw [appVal_mkFunVal hy, appVal_idBij hy]
      exact gs.idEq θ hθ hid y ((bttMem_iff_mem_unSetVal hS1 y).mpr hy)
    have hiso : isoOfTerm θ u .setType = .sort (unSetVal (evalElem θ.env₁ u))
        (unSetVal (evalElem θ.env₁ u)) (idBij (unSetVal (evalElem θ.env₁ u))) := by
      simp [← heq, hmk]
    rw [hiso]
    exact ⟨.sort _, typeIso_setType.mpr ⟨_, _, idBij _, rfl, idBij_mem_semBijSet _⟩⟩
  | sub τ φ ihτ _ =>
    intro u θ hg hθ hid hu hgs
    have heq : θ.env₁ = θ.env₂ := funext fun k ↦ isIdTree_val_eq (hid k)
    by_cases hc : isClassShape τ = true
    · simp only [GoodType, hc, ↓reduceIte] at hg
      rw [eval_sub, bttMem_semSub] at hu
      obtain ⟨h1, h2⟩ := ihτ hg.1 hθ hid hu.1 fun p τ₀ hw hst ↦ by
        cases p with
        | nil =>
          have h : τ = τ₀ := by simpa using hw
          subst h; exact hgs [] (.sub τ φ) rfl hst
        | cons d p => exact hgs (d :: p) τ₀ (by simp [hc, hw]) hst
      have hvals := isoOfTerm_vals (θ := θ) (e := u) (σ := τ) hu.1 (heq ▸ hu.1)
      have hiso : isoOfTerm θ u (.sub τ φ) = isoOfTerm θ u τ := by simp [hc]
      rw [hiso]
      exact ⟨h1, (typeIso_sub_of_isClassShape hc).mpr
        ⟨h2, hvals.1.symm ▸ hu.2, by rw [hvals.2, ← heq]; exact hu.2⟩⟩
    · have hnc : isClassShape (.sub τ φ) = false := by
        simp [Bool.eq_false_iff.mpr hc]
      rw [goodType_of_not_isClassShape hnc] at hg
      rw [isoOfTerm_of_not_isClassShape hnc, ← heq]
      exact ⟨.fixed _, (typeIso_of_not_isClassShape hnc).mpr
        ⟨_, _, rfl, hu, heq ▸ hu, (hg.1.idEq θ hθ hid _ hu).symm⟩⟩
  | sigma τ γ ihτ ihγ =>
    intro u θ hg hθ hid hu hgs
    have heq : θ.env₁ = θ.env₂ := funext fun k ↦ isIdTree_val_eq (hid k)
    by_cases hc : (isClassShape τ || isClassShape γ) = true
    · simp only [GoodType, hc, ↓reduceIte] at hg
      rw [eval_sigma, bttMem_semSigma] at hu
      obtain ⟨a, b, hab, ha, hb⟩ := hu
      have hfst : evalElem θ.env₁ (.fst u) = a := by
        simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
        exact (congrArg fstVal hab).trans (fstVal_valPair a b)
      have hsnd : evalElem θ.env₁ (.snd u) = b := by
        simp only [evalElem_eq_toElem, eval_snd, SemVal.toElem_elem]
        exact (congrArg sndVal hab).trans (sndVal_valPair a b)
      obtain ⟨h1id, h1ti⟩ := ihτ hg.1 hθ hid (hfst.symm ▸ ha) fun p τ₀ hw hst ↦
        hgs (false :: p) τ₀ (by simp [hc, hw]) hst
      have h1v := isoOfTerm_vals (θ := θ) (e := .fst u) (σ := τ)
        (hfst.symm ▸ ha) (heq ▸ hfst.symm ▸ ha)
      have hθ' : CtxIso (.decl τ :: Γ) (IsoEnv.cons (isoOfTerm θ (.fst u) τ) θ) :=
        ctxIso_cons hθ h1ti
      have hid' : ∀ k, IsIdTree (IsoEnv.cons (isoOfTerm θ (.fst u) τ) θ k) := fun k ↦ by
        cases k with
        | zero => exact h1id
        | succ k => exact hid k
      have hb' : bttMem (evalElem (IsoEnv.cons (isoOfTerm θ (.fst u) τ) θ).env₁
          (shift 1 0 (.snd u))) (eval (IsoEnv.cons (isoOfTerm θ (.fst u) τ) θ).env₁ γ) := by
        simp only [IsoEnv.env₁_cons, evalElem_shift_one, h1v.1, hfst, hsnd]; exact hb
      obtain ⟨h2id, h2ti⟩ := ihγ hg.2.2 hθ' hid' hb' fun p τ₀ hw hst ↦ by
        rw [← shift_applyProjPath]
        exact goodSet_weaken_decl (hgs (true :: p) τ₀ (by simp [hc, hw]) hst)
      rw [isoOfTerm_cons_shift_one] at h2id h2ti
      have hiso : isoOfTerm θ u (.sigma τ γ) =
          .pair (isoOfTerm θ (.fst u) τ) (isoOfTerm θ (.snd u) γ) := by simp [hc]
      rw [hiso]
      exact ⟨.pair h1id h2id, (typeIso_sigma_of_isClassShape hc).mpr ⟨_, _, rfl, h1ti, h2ti⟩⟩
    · have hnc : isClassShape (.sigma τ γ) = false := by
        simpa using Bool.eq_false_iff.mpr hc
      rw [goodType_of_not_isClassShape hnc] at hg
      rw [isoOfTerm_of_not_isClassShape hnc, ← heq]
      exact ⟨.fixed _, (typeIso_of_not_isClassShape hnc).mpr
        ⟨_, _, rfl, hu, heq ▸ hu, (hg.1.idEq θ hθ hid _ hu).symm⟩⟩
  | _ =>
    intro u θ hg hθ hid hu _
    have heq : θ.env₁ = θ.env₂ := funext fun k ↦ isIdTree_val_eq (hid k)
    rw [isoOfTerm_of_not_isClassShape rfl, ← heq]
    exact ⟨.fixed _, (typeIso_of_not_isClassShape rfl).mpr
      ⟨_, _, rfl, hu, heq ▸ hu, (hg.1.idEq θ hθ hid _ hu).symm⟩⟩

end IsoOfTermAlgebra

end

end Papers.arxiv_2104_08958
