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

public import Papers.arxiv_2104_08958.Isomorphism

/-!
# Section 3.7: Cayley's Theorem in Bourbaki Type Theory

Formalizes Section 3.7 of McAllester (2021) (`main.tex:753-767`):

- Predicate comprehension `predSet` (`PredSet(Q) ≡ S_{x:s} Q(x)`, `main.tex:758`),
  composition-closed endomorphism predicates `compClosedPred`, and the class `ccfPredClass`
  (`CCFPred ≡ Σ_{α:Set} S_{P:(α→α)→Bool} CompClosed(P)`, `main.tex:754`).
- The magma representation `cayleyMagmaExpr` (`⟨PredSet(π₂(P)), Comp(π₂(P))⟩`) and its typing
  `hasType_cayley_magma` (`P : CCFPred ⊨ ⟨PredSet(π₂(P)), Comp(π₂(P))⟩ : Magma`, `main.tex:757`).
- Counterexample `not_wfExpr_cayley_isoEq_group_unguarded` witnessing that under the abbreviated
  `CCFPred` of `main.tex:754` (which only asserts closure under composition), the empty predicate
  yields a magma without an identity element, so `G =_Group ⟨PredSet(π₂(P)), Comp(π₂(P))⟩` is not
  well-formed directly over unguarded `CCFPred`, whereas both:
  1. `cayley_theorem_magma`: `∀ G : Group, ∃ P : CCFPred, G =_Magma ⟨PredSet(π₂(P)), Comp(π₂(P))⟩`,
     and
  2. `cayley_theorem_group`:
     `∀ G : Group, ∃ P : GroupCCFPred, G =_Group ⟨PredSet(π₂(P)), Comp(π₂(P))⟩`
  are unconditionally well-formed and valid in the empty context (`main.tex:763-767`).
- Concrete non-degenerate witness instantiating Cayley's theorem on `ℤ/2ℤ` (`z2GroupVal`).

## Main definitions

- `predSet`, `endoType`, `endoPredType`, `compClosedPred`, `ccfPredClass`: Section 3.7
  composition-closed function predicates (`main.tex:754-758`).
- `cayleyCarrier`, `cayleyCompOp`, `cayleyMagmaExpr`: the composition magma of a `CCFPred`
  (`main.tex:757`).
- `groupCCFPredClass`: subclass of `CCFPred` whose induced composition magma satisfies
  `groupAxioms`.

## Main results

- `isClass_ccfPred`, `hasType_cayley_magma`: typing of `CCFPred` and its magma construction
  (`main.tex:754, 757`).
- `not_wfExpr_cayley_isoEq_group_unguarded`: counterexample for unguarded `=_Group` over `CCFPred`.
- `cayley_theorem_magma`, `cayley_theorem_group`: Cayley's theorem in BTT (`main.tex:763-767`).
- `cayley_z2_witness`: non-degenerate witness instantiating Cayley's theorem on `ℤ/2ℤ`.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Section 3.7.
-/

namespace Papers.arxiv_2104_08958

public section

universe u

section CayleyDefinitions

/-- Predicate comprehension `PredSet(Q) := S_{x:s} Q(x)` (`main.tex:758`). -/
@[expose] def predSet (s Q : Expr) : Expr :=
  .sub s (.app (shift 1 0 Q) (.var 0))

/-- Endomorphism function space `α → α`. -/
@[expose] def endoType (α : Expr) : Expr :=
  .pi α (shift 1 0 α)

/-- Endomorphism predicate space `(α → α) → Bool`. -/
@[expose] def endoPredType (α : Expr) : Expr :=
  .pi (endoType α) .boolType

/-- Composition-closure predicate `CompClosed(P)` in context `α : Set; P : (α → α) → Bool`
(`main.tex:754-755`): `∀ f, g : α → α, (P(f) ∧ P(g)) → P(λ x:α, f(g(x)))`. -/
@[expose] def compClosedPred : Expr :=
  .forallE (endoType (.var 1))
    (.forallE (endoType (.var 2))
      (.impE
        (.andE (.app (.var 2) (.var 1)) (.app (.var 2) (.var 0)))
        (.app (.var 2) (.lam (.var 3) (.app (.var 2) (.app (.var 1) (.var 0)))))))

/-- The class of composition-closed function predicates
`CCFPred := Σ_{α:Set} S_{P:(α→α)→Bool} CompClosed(P)` (`main.tex:754`). -/
@[expose] def ccfPredClass : Expr :=
  .sigma .setType (.sub (endoPredType (.var 0)) compClosedPred)

/-- Carrier set `PredSet(π₂(P))` in context `P : CCFPred` (`main.tex:757-758`). -/
@[expose] def cayleyCarrier : Expr :=
  predSet (endoType (.fst (.var 0))) (.snd (.var 0))

/-- Composition binary operation `Comp(π₂(P))` on `PredSet(π₂(P))` in context `P : CCFPred`
(`main.tex:757-759`). -/
@[expose] def cayleyCompOp : Expr :=
  .lam (.sigma cayleyCarrier (shift 1 0 cayleyCarrier))
    (.lam (.fst (.var 1)) (.app (.fst (.var 1)) (.app (.snd (.var 1)) (.var 0))))

/-- Magma `⟨PredSet(π₂(P)), Comp(π₂(P))⟩` induced by `P : CCFPred` (`main.tex:757`). -/
@[expose] def cayleyMagmaExpr : Expr :=
  .pair cayleyCarrier cayleyCompOp

/-- Subclass `GroupCCFPred := S_{P:CCFPred} GroupAxioms(⟨PredSet(π₂(P)), Comp(π₂(P))⟩)` of
composition-closed function predicates whose induced composition magma is a group. -/
@[expose] def groupCCFPredClass : Expr :=
  .sub ccfPredClass (subst0 cayleyMagmaExpr groupAxioms)

theorem shift_ccfPredClass (d c : ℕ) : shift d c ccfPredClass = ccfPredClass := by
  simp [ccfPredClass, endoPredType, endoType, compClosedPred]

theorem shift_magmaClass (d c : ℕ) : shift d c magmaClass = magmaClass := by
  simp [magmaClass_eq]

theorem shift_groupClass (d c : ℕ) : shift d c groupClass = groupClass := by
  simp [groupClass_eq, magmaClass_eq, groupAxioms_eq]

end CayleyDefinitions

section CayleyTyping

private theorem hasType_endoType {Γ : Ctx} {α : Expr} (hα : HasType.{u} Γ α .setType) :
    HasType.{u} Γ (endoType α) .setType :=
  hasType_pi hα (by simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hα)) hα)

private theorem hasType_endoPredType {Γ : Ctx} {α : Expr} (hα : HasType.{u} Γ α .setType) :
    HasType.{u} Γ (endoPredType α) .setType :=
  hasType_pi (hasType_endoType hα)
    (hasType_boolType (wfCtx_cons_decl (Or.inl (hasType_endoType hα))))

theorem hasType_predSet {Γ : Ctx} {s Q : Expr}
    (hs : HasType.{u} Γ s .setType) (hQ : HasType.{u} Γ Q (.pi s .boolType)) :
    HasType.{u} Γ (predSet s Q) .setType := by
  have hctx := wfCtx_cons_decl (Or.inl hs)
  have hs1 : HasType.{u} (.decl s :: Γ) (shift 1 0 s) .setType := by
    simpa using hasType_weaken_decl hctx hs
  have hB1 : HasType.{u} (.decl (shift 1 0 s) :: .decl s :: Γ) .boolType .setType :=
    hasType_boolType (wfCtx_cons_decl (Or.inl hs1))
  have hQ1 : HasType.{u} (.decl s :: Γ) (shift 1 0 Q) (.pi (shift 1 0 s) .boolType) := by
    simpa using hasType_weaken_decl hctx hQ
  have hv0 : HasType.{u} (.decl s :: Γ) (.var 0) (shift 1 0 s) := hasType_var_zero (Or.inl hs)
  have happ : HasType.{u} (.decl s :: Γ) (.app (shift 1 0 Q) (.var 0)) .boolType := by
    simpa [subst0_eq_psubst] using hasType_app hs1 hB1 hQ1 hv0
  exact hasType_sub_set_uncond hs happ

/-- `CCFPred` is a well-formed class in every well-formed context `Γ` (`main.tex:754`). -/
theorem isClass_ccfPred {Γ : Ctx} (hΓ : WfCtx.{u} Γ) : IsClass.{u} Γ ccfPredClass := by
  have hS := isClass_setType hΓ
  have hctx1 := wfCtx_cons_decl (Or.inr hS)
  have hα1 : HasType.{u} (.decl .setType :: Γ) (.var 0) .setType := by
    simpa using hasType_var_zero (Or.inr hS)
  have hEP1 := hasType_endoPredType hα1
  have hctx2 := wfCtx_cons_decl (Or.inl hEP1)
  have hα2 : HasType.{u} (.decl (endoPredType (.var 0)) :: .decl .setType :: Γ)
      (.var 1) .setType := by
    simpa using hasType_weaken_decl hctx2 hα1
  have hE2 := hasType_endoType hα2
  have hctx3 := wfCtx_cons_decl (Or.inl hE2)
  have hα3 : HasType.{u} (.decl (endoType (.var 1)) :: .decl (endoPredType (.var 0)) ::
      .decl .setType :: Γ) (.var 2) .setType := by
    simpa using hasType_weaken_decl hctx3 hα2
  have hE3 := hasType_endoType hα3
  have hctx4 := wfCtx_cons_decl (Or.inl hE3)
  let Γ₄ : Ctx := .decl (endoType (.var 2)) :: .decl (endoType (.var 1)) ::
    .decl (endoPredType (.var 0)) :: .decl .setType :: Γ
  have hα4 : HasType.{u} Γ₄ (.var 3) .setType := by
    simpa [Γ₄] using hasType_weaken_decl hctx4 hα3
  have hE4 := hasType_endoType hα4
  have hP4 : HasType.{u} Γ₄ (.var 2) (endoPredType (.var 3)) :=
    hasType_var_of_lookupVar hctx4 (by simp [Γ₄, endoPredType, endoType])
  have hf4 : HasType.{u} Γ₄ (.var 1) (endoType (.var 3)) :=
    hasType_var_of_lookupVar hctx4 (by simp [Γ₄, endoType])
  have hg4 : HasType.{u} Γ₄ (.var 0) (endoType (.var 3)) :=
    hasType_var_of_lookupVar hctx4 (by simp [Γ₄, endoType])
  have hB4 : HasType.{u} (.decl (endoType (.var 3)) :: Γ₄) .boolType .setType :=
    hasType_boolType (wfCtx_cons_decl (Or.inl hE4))
  have hPf : HasType.{u} Γ₄ (.app (.var 2) (.var 1)) .boolType := by
    simpa [subst0_eq_psubst] using hasType_app hE4 hB4 hP4 hf4
  have hPg : HasType.{u} Γ₄ (.app (.var 2) (.var 0)) .boolType := by
    simpa [subst0_eq_psubst] using hasType_app hE4 hB4 hP4 hg4
  have hctx5 := wfCtx_cons_decl (Or.inl hα4)
  have hα5 : HasType.{u} (.decl (.var 3) :: Γ₄) (.var 4) .setType := by
    simpa using hasType_weaken_decl hctx5 hα4
  have hα5' : HasType.{u} (.decl (.var 4) :: .decl (.var 3) :: Γ₄) (.var 5) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hα5)) hα5
  have hx5 : HasType.{u} (.decl (.var 3) :: Γ₄) (.var 0) (.var 4) := by
    simpa using hasType_var_zero (Or.inl hα4)
  have hg5 : HasType.{u} (.decl (.var 3) :: Γ₄) (.var 1) (endoType (.var 4)) := by
    simpa [endoType] using hasType_weaken_decl hctx5 hg4
  have hf5 : HasType.{u} (.decl (.var 3) :: Γ₄) (.var 2) (endoType (.var 4)) := by
    simpa [endoType] using hasType_weaken_decl hctx5 hf4
  have hgx : HasType.{u} (.decl (.var 3) :: Γ₄) (.app (.var 1) (.var 0)) (.var 4) := by
    simpa [subst0_eq_psubst] using hasType_app hα5 hα5' hg5 hx5
  have hfgx : HasType.{u} (.decl (.var 3) :: Γ₄)
      (.app (.var 2) (.app (.var 1) (.var 0))) (.var 4) := by
    simpa [subst0_eq_psubst] using hasType_app hα5 hα5' hf5 hgx
  have hcomp : HasType.{u} Γ₄ (.lam (.var 3) (.app (.var 2) (.app (.var 1) (.var 0))))
      (endoType (.var 3)) :=
    hasType_lam hα4 hα5 hfgx
  have hPfg : HasType.{u} Γ₄
      (.app (.var 2) (.lam (.var 3) (.app (.var 2) (.app (.var 1) (.var 0))))) .boolType := by
    simpa [subst0_eq_psubst] using hasType_app hE4 hB4 hP4 hcomp
  have hcc : HasType.{u} (.decl (endoPredType (.var 0)) :: .decl .setType :: Γ)
      compClosedPred .boolType :=
    hasType_forallE (Or.inl hE2) (hasType_forallE (Or.inl hE3)
      (hasType_impE (hasType_andE hPf hPg) hPfg))
  exact isClass_sigma (Or.inr hS) (Or.inl (hasType_sub_set_uncond hEP1 hcc)) rfl

/-- **Magma Typing for `CCFPred` (`main.tex:757`)**:
`Γ; P : CCFPred ⊨ ⟨PredSet(π₂(P)), Comp(π₂(P))⟩ : Magma`. -/
theorem hasType_cayley_magma {Γ : Ctx} (hΓ : WfCtx.{u} Γ) :
    HasType.{u} (.decl ccfPredClass :: Γ) cayleyMagmaExpr magmaClass := by
  have hCC0 := isClass_ccfPred hΓ
  have hctx1 := wfCtx_cons_decl (Or.inr hCC0)
  have hCC1 := isClass_ccfPred hctx1
  have hstepCC := (wf_iff_wfStep (.expr (.decl ccfPredClass :: Γ) ccfPredClass)).mp hCC1.2.1
  have hP0 : HasType.{u} (.decl ccfPredClass :: Γ) (.var 0) ccfPredClass := by
    simpa [shift_ccfPredClass] using hasType_var_zero (Or.inr hCC0)
  have hα : HasType.{u} (.decl ccfPredClass :: Γ) (.fst (.var 0)) .setType :=
    hasType_fst hstepCC.1 hstepCC.2 hP0
  have hQsub : HasType.{u} (.decl ccfPredClass :: Γ) (.snd (.var 0))
      (subst0 (.fst (.var 0)) (.sub (endoPredType (.var 0)) compClosedPred)) :=
    hasType_snd hstepCC.1 hstepCC.2 hP0
  have hEPα := hasType_endoPredType hα
  have hQ : HasType.{u} (.decl ccfPredClass :: Γ) (.snd (.var 0))
      (endoPredType (.fst (.var 0))) := by
    let sub0 : ℕ → Expr := fun k ↦ match k with | 0 => .fst (.var 0) | k + 1 => .var k
    have hsub : subst0 (.fst (.var 0)) (.sub (endoPredType (.var 0)) compClosedPred) =
        .sub (endoPredType (.fst (.var 0))) (psubst (liftSub sub0) compClosedPred) := by
      simp [subst0_eq_psubst, sub0, endoPredType, endoType]; rfl
    rw [hsub] at hQsub
    exact hasType_sub_elim hEPα.2.1 hQsub
  have hEα := hasType_endoType hα
  have hS : HasType.{u} (.decl ccfPredClass :: Γ) cayleyCarrier .setType :=
    hasType_predSet hEα hQ
  have hctxS := wfCtx_cons_decl (Or.inl hS)
  have hS1 : HasType.{u} (.decl cayleyCarrier :: .decl ccfPredClass :: Γ)
      (shift 1 0 cayleyCarrier) .setType := by
    simpa using hasType_weaken_decl hctxS hS
  have hSS : HasType.{u} (.decl ccfPredClass :: Γ)
      (.sigma cayleyCarrier (shift 1 0 cayleyCarrier)) .setType :=
    hasType_sigma_set hS hS1 rfl rfl
  have hctxSS := wfCtx_cons_decl (Or.inl hSS)
  let Γ_SS : Ctx := .decl (.sigma cayleyCarrier (shift 1 0 cayleyCarrier)) ::
    .decl ccfPredClass :: Γ
  have hS_SS : HasType.{u} Γ_SS (shift 1 0 cayleyCarrier) .setType := by
    simpa [Γ_SS] using hasType_weaken_decl hctxSS hS
  have hS1_SS : HasType.{u} (.decl (shift 1 0 cayleyCarrier) :: Γ_SS)
      (shift 1 0 (shift 1 0 cayleyCarrier)) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hS_SS)) hS_SS
  have hp0 : HasType.{u} Γ_SS (.var 0)
      (.sigma (shift 1 0 cayleyCarrier) (shift 1 0 (shift 1 0 cayleyCarrier))) := by
    have h := hasType_var_zero (Or.inl hSS)
    have hsh : shift 1 0 (.sigma cayleyCarrier (shift 1 0 cayleyCarrier)) =
        .sigma (shift 1 0 cayleyCarrier) (shift 1 0 (shift 1 0 cayleyCarrier)) :=
      congrArg (Expr.sigma (shift 1 0 cayleyCarrier))
        (shift_shift_comm_le 1 1 0 0 cayleyCarrier (Nat.zero_le 0))
    rwa [hsh] at h
  have hf_S : HasType.{u} Γ_SS (.fst (.var 0)) (shift 1 0 cayleyCarrier) :=
    hasType_fst (Or.inl hS_SS) (Or.inl hS1_SS) hp0
  have hg_S : HasType.{u} Γ_SS (.snd (.var 0)) (shift 1 0 cayleyCarrier) := by
    simpa [subst0_shift_one] using hasType_snd (Or.inl hS_SS) (Or.inl hS1_SS) hp0
  have hα_SS : HasType.{u} Γ_SS (.fst (.var 1)) .setType := by
    simpa [Γ_SS] using hasType_weaken_decl hctxSS hα
  have hE_SS := hasType_endoType hα_SS
  have hS_SS_eq : shift 1 0 cayleyCarrier =
      predSet (endoType (.fst (.var 1))) (.snd (.var 1)) := by
    simp [cayleyCarrier, predSet, endoType]
  have hf_E : HasType.{u} Γ_SS (.fst (.var 0)) (endoType (.fst (.var 1))) := by
    rw [hS_SS_eq] at hf_S; exact hasType_sub_elim hE_SS.2.1 hf_S
  have hg_E : HasType.{u} Γ_SS (.snd (.var 0)) (endoType (.fst (.var 1))) := by
    rw [hS_SS_eq] at hg_S; exact hasType_sub_elim hE_SS.2.1 hg_S
  have hctxX := wfCtx_cons_decl (Or.inl hα_SS)
  have hα_X : HasType.{u} (.decl (.fst (.var 1)) :: Γ_SS) (.fst (.var 2)) .setType := by
    simpa using hasType_weaken_decl hctxX hα_SS
  have hα_X' : HasType.{u} (.decl (.fst (.var 2)) :: .decl (.fst (.var 1)) :: Γ_SS)
      (.fst (.var 3)) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hα_X)) hα_X
  have hx_X : HasType.{u} (.decl (.fst (.var 1)) :: Γ_SS) (.var 0) (.fst (.var 2)) := by
    simpa using hasType_var_zero (Or.inl hα_SS)
  have hf_X : HasType.{u} (.decl (.fst (.var 1)) :: Γ_SS)
      (.fst (.var 1)) (endoType (.fst (.var 2))) := by
    simpa [endoType] using hasType_weaken_decl hctxX hf_E
  have hg_X : HasType.{u} (.decl (.fst (.var 1)) :: Γ_SS)
      (.snd (.var 1)) (endoType (.fst (.var 2))) := by
    simpa [endoType] using hasType_weaken_decl hctxX hg_E
  have hgx : HasType.{u} (.decl (.fst (.var 1)) :: Γ_SS)
      (.app (.snd (.var 1)) (.var 0)) (.fst (.var 2)) := by
    simpa [subst0_eq_psubst] using hasType_app hα_X hα_X' hg_X hx_X
  have hfgx : HasType.{u} (.decl (.fst (.var 1)) :: Γ_SS)
      (.app (.fst (.var 1)) (.app (.snd (.var 1)) (.var 0))) (.fst (.var 2)) := by
    simpa [subst0_eq_psubst] using hasType_app hα_X hα_X' hf_X hgx
  have hcomp_E : HasType.{u} Γ_SS
      (.lam (.fst (.var 1)) (.app (.fst (.var 1)) (.app (.snd (.var 1)) (.var 0))))
      (endoType (.fst (.var 1))) :=
    hasType_lam hα_SS hα_X hfgx
  have hcomp_S : HasType.{u} Γ_SS
      (.lam (.fst (.var 1)) (.app (.fst (.var 1)) (.app (.snd (.var 1)) (.var 0))))
      (shift 1 0 cayleyCarrier) := by
    refine ⟨hctxSS, hcomp_E.2.1, hS_SS.2.1, fun ρ hρ ↦ ?_⟩
    rw [hS_SS_eq, predSet, eval_sub, bttMem_semSub]
    refine ⟨hcomp_E.2.2.2 ρ hρ, ?_⟩
    have hPmem := hρ.1.2
    rw [ccfPredClass, eval_sigma, bttMem_semSigma] at hPmem
    obtain ⟨A_val, Q_val, hPQ, hA_mem, hQ_mem⟩ := hPmem
    rw [eval_setType, bttMem_semSett] at hA_mem
    obtain ⟨A, rfl⟩ := hA_mem
    rw [eval_sub, bttMem_semSub] at hQ_mem
    have hcc := hQ_mem.2
    simp only [compClosedPred, endoType, shift_var, Nat.zero_le, ↓reduceIte, eval_forallE,
      eval_impE, eval_andE, eval_app, eval_var, eval_lam, eval_pi, SemVal.elem.injEq,
      valProp_eq_true, Env.cons_zero, Env.cons_succ, evalElem_eq_toElem, SemVal.toElem_elem,
      unSetVal_valSet, bttMem_valSet] at hcc
    have hρ1 : ρ 1 = valPair (valSet A) Q_val := hPQ
    have hf_m := hf_S.2.2.2 ρ hρ
    have hg_m := hg_S.2.2.2 ρ hρ
    rw [hS_SS_eq, predSet, eval_sub, bttMem_semSub] at hf_m hg_m
    have hf_dom : evalElem ρ (.fst (.var 0)) ∈ semPiSet A (fun _ ↦ A) := by
      have hm := hf_m.1
      simpa [endoType, eval_pi, eval_fst, eval_var, evalElem_eq_toElem, hρ1, bttMem_valSet,
        unSetVal_valSet] using hm
    have hg_dom : evalElem ρ (.snd (.var 0)) ∈ semPiSet A (fun _ ↦ A) := by
      have hm := hg_m.1
      simpa [endoType, eval_pi, eval_fst, eval_var, evalElem_eq_toElem, hρ1, bttMem_valSet,
        unSetVal_valSet] using hm
    have hQf : appVal Q_val (evalElem ρ (.fst (.var 0))) = valBool true := by
      have h := hf_m.2
      simp [Env.cons_zero, Env.cons_succ, ↓reduceIte, hρ1, sndVal_valPair,
        SemVal.elem.injEq] at h
      simpa using h
    have hQg : appVal Q_val (evalElem ρ (.snd (.var 0))) = valBool true := by
      have h := hg_m.2
      simp [Env.cons_zero, Env.cons_succ, ↓reduceIte, hρ1, sndVal_valPair,
        SemVal.elem.injEq] at h
      simpa using h
    have hres := hcc _ hf_dom _ hg_dom ⟨hQf, hQg⟩
    have hlam_eq : evalElem ρ
        (.lam (.fst (.var 1)) (.app (.fst (.var 1)) (.app (.snd (.var 1)) (.var 0)))) =
        mkFunVal A (fun x ↦ appVal (evalElem ρ (.fst (.var 0)))
          (appVal (evalElem ρ (.snd (.var 0))) x)) := by
      simp only [evalElem_eq_toElem, eval_lam, eval_fst, eval_var, hρ1, fstVal_valPair,
        unSetVal_valSet, SemVal.toElem_elem]
      apply mkFunVal_congr; intro x _
      simp
    simp only [eval_app, evalElem_eq_toElem, eval_shift_one, eval_snd, eval_var, SemVal.toElem_elem,
      Env.cons_zero, hρ1, sndVal_valPair, SemVal.elem.injEq]
    rw [← evalElem_eq_toElem, hlam_eq]; exact hres
  have hcomp_op : HasType.{u} (.decl ccfPredClass :: Γ) cayleyCompOp
      (.pi (.sigma cayleyCarrier (shift 1 0 cayleyCarrier)) (shift 1 0 cayleyCarrier)) :=
    hasType_lam hSS hS_SS hcomp_S
  have hM := isClass_magma hctx1
  have hstepM := (wf_iff_wfStep (.expr (.decl ccfPredClass :: Γ) magmaClass)).mp hM.2.1
  refine hasType_pair hstepM.1 hstepM.2 hS ?_
  have hsub : subst0 cayleyCarrier (.pi (.sigma (.var 0) (.var 1)) (.var 1)) =
      .pi (.sigma cayleyCarrier (shift 1 0 cayleyCarrier)) (shift 1 0 cayleyCarrier) := by
    simp [subst0_eq_psubst]
  rwa [hsub]

/-- `GroupCCFPred` is a well-formed class in every well-formed context `Γ`. -/
theorem isClass_groupCCFPred {Γ : Ctx} (hΓ : WfCtx.{u} Γ) :
    IsClass.{u} Γ groupCCFPredClass := by
  have hCC := isClass_ccfPred hΓ
  have hctx1 := wfCtx_cons_decl (Or.inr hCC)
  have hM := isClass_magma hctx1
  have hstepG := (wf_iff_wfStep (.expr (.decl ccfPredClass :: Γ) groupClass)).mp
    (isClass_group hctx1).2.1
  have hax : HasType.{u} (.decl ccfPredClass :: Γ) (subst0 cayleyMagmaExpr groupAxioms)
      .boolType := by
    simpa [subst0_eq_psubst] using
      hasType_subst0 (Or.inr hM) (hasType_cayley_magma hΓ) hstepG.2
  exact isClass_sub hCC hax

/-- `GroupCCFPred` yields a well-formed `Group`:
`Γ; P : GroupCCFPred ⊨ ⟨PredSet(π₂(P)), Comp(π₂(P))⟩ : Group`. -/
theorem hasType_cayley_group {Γ : Ctx} (hΓ : WfCtx.{u} Γ) :
    HasType.{u} (.decl groupCCFPredClass :: Γ) cayleyMagmaExpr groupClass := by
  have hCC := isClass_ccfPred hΓ
  have hGCC := isClass_groupCCFPred hΓ
  have hctx := wfCtx_cons_decl (Or.inr hGCC)
  have hstepGCC := (wf_iff_wfStep (.expr Γ groupCCFPredClass)).mp hGCC.2.1
  have hmag := hasType_narrow_sub (Or.inr hCC) hstepGCC.2 (hasType_cayley_magma hΓ)
  refine ⟨hctx, hmag.2.1, (isClass_group hctx).2.1, fun ρ hρ ↦ ?_⟩
  rw [groupClass_eq, eval_sub, bttMem_semSub]
  refine ⟨hmag.2.2.2 ρ hρ, ?_⟩
  have hPm := hρ.2
  rw [groupCCFPredClass, eval_sub, bttMem_semSub] at hPm
  have hax_eq := eval_subst0_of_wf (Or.inr (isClass_magma (wfCtx_cons_decl (Or.inr hCC))))
    (hasType_cayley_magma hΓ)
    ((wf_iff_wfStep (.expr (.decl ccfPredClass :: Γ) groupClass)).mp
      (isClass_group (wfCtx_cons_decl (Or.inr hCC))).2.1).2.2.1
    ⟨hρ.1, hPm.1⟩
  have hax_val := hPm.2
  rw [Env.cons_self_tail, hax_eq] at hax_val
  exact hax_val

private theorem unSetVal_semBool_toElem : unSetVal semBool.{u}.toElem = semBoolSet.{u} := by
  apply ZFSet.ext; intro x
  have h := bttMem_iff_mem_unSetVal (ρ := fun _ ↦ ∅) (s := .boolType)
    (by rw [evalElem_eq_toElem, eval_boolType]; exact semBool_mem_semSett) x
  simp only [eval_boolType, evalElem_eq_toElem, bttMem_semBool] at h
  rw [← h, mem_semBoolSet]

/-- Counterexample showing why the abbreviated `CCFPred` of `main.tex:754` (closure under
composition alone) does not make `⟨PredSet(π₂(P)), Comp(π₂(P))⟩` a `Group`, so the unguarded
expression `G =_Group ⟨PredSet(π₂(P)), Comp(π₂(P))⟩` is not well-formed in context
`G : Group; P : CCFPred`: the empty predicate on `Bool` is vacuously composition-closed, yet its
induced magma has empty carrier and therefore no identity element. -/
theorem not_wfExpr_cayley_isoEq_group_unguarded :
    ¬ WfExpr.{u} [.decl ccfPredClass, .decl groupClass]
      (.isoEq groupClass (.var 1) cayleyMagmaExpr) := by
  intro hwf
  have hstep := (wf_iff_wfStep (.expr [.decl ccfPredClass, .decl groupClass]
    (.isoEq groupClass (.var 1) cayleyMagmaExpr))).mp hwf
  have hmagG := hstep.2.2
  let P_empty : ZFSet.{u} :=
    valPair (valSet semBoolSet)
      (mkFunVal (semPiSet semBoolSet (fun _ ↦ semBoolSet)) (fun _ ↦ valBool false))
  let ρ : Env.{u} := Env.cons P_empty (Env.cons z2GroupVal (fun _ ↦ ∅))
  have hsat : Sat [.decl ccfPredClass, .decl groupClass] ρ := by
    refine sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨trivial, z2GroupVal_mem_groupClass _⟩, ?_⟩
    rw [ccfPredClass, eval_sigma, bttMem_semSigma]
    refine ⟨valSet semBoolSet,
      mkFunVal (semPiSet semBoolSet (fun _ ↦ semBoolSet)) (fun _ ↦ valBool false),
      rfl, by rw [eval_setType, bttMem_semSett]; exact ⟨semBoolSet, rfl⟩, ?_⟩
    rw [eval_sub, bttMem_semSub]
    refine ⟨?_, ?_⟩
    · simp only [endoPredType, endoType, shift_var, Nat.zero_le, ↓reduceIte, eval_pi, eval_boolType,
        unSetVal_semBool_toElem, eval_var, evalElem_eq_toElem, SemVal.toElem_elem, Env.cons_zero,
        Env.cons_succ, unSetVal_valSet, bttMem_valSet]
      exact mkFunVal_mem_semPiSet.mpr fun _ _ ↦ (mem_semBoolSet _).mpr ⟨false, rfl⟩
    · simp only [compClosedPred, endoType, shift_var, Nat.zero_le, ↓reduceIte, eval_forallE,
        eval_impE, eval_andE, eval_app, eval_var, eval_pi, evalElem_eq_toElem, SemVal.toElem_elem,
        Env.cons_zero, Env.cons_succ, unSetVal_valSet, bttMem_valSet, SemVal.elem.injEq,
        valProp_eq_true]
      intro f hf _ _ ⟨hPf, _⟩
      rw [appVal_mkFunVal hf] at hPf
      exact Bool.noConfusion (valBool_inj.mp hPf)
  have hGmem := hmagG.2.2.2 ρ hsat
  rw [groupClass_eq, eval_sub, bttMem_semSub] at hGmem
  have hax := hGmem.2
  simp only [groupAxioms_eq, eval_andE, eval_existsE, eval_fst, eval_var, evalElem_eq_toElem,
    SemVal.toElem_elem, Env.cons_zero, SemVal.elem.injEq, valProp_eq_true] at hax
  obtain ⟨_, e, he, _⟩ := hax
  have hcar : fstVal (evalElem ρ cayleyMagmaExpr) =
      valSet (ZFSet.sep (fun x ↦ appVal (mkFunVal (semPiSet semBoolSet (fun _ ↦ semBoolSet))
        (fun _ ↦ valBool false)) x = valBool true) (semPiSet semBoolSet (fun _ ↦ semBoolSet))) := by
    simp [cayleyMagmaExpr, cayleyCarrier, predSet, endoType, ↓reduceIte,
      evalElem_eq_toElem, eval_pair, eval_sub, eval_pi, eval_app, eval_fst, eval_snd, eval_var,
        SemVal.toElem_elem, Env.cons_zero, Env.cons_succ, ρ, P_empty, fstVal_valPair,
          sndVal_valPair, unSetVal_valSet, semSub_valSet]
  change bttMem e (.elem (fstVal (evalElem ρ cayleyMagmaExpr))) at he
  rw [hcar, bttMem_valSet, ZFSet.mem_sep] at he
  rw [appVal_mkFunVal he.1] at he
  exact Bool.noConfusion (valBool_inj.mp he.2)

end CayleyTyping

section CayleyProof

/-- Semantic left-regular representation constructing a `CCFPred` witness and a `Magma`/`Group`
`TypeIso` for any semantic group `G ∈ groupClass`. -/
private theorem cayley_sem_witness {Γ : Ctx} (hΓ : WfCtx.{u} Γ) {ρ : Env.{u}} (hρ : Sat Γ ρ)
    {G : ZFSet.{u}} (hG : bttMem G (eval ρ groupClass)) :
    ∃ P_val : ZFSet.{u},
      bttMem P_val (eval ρ ccfPredClass) ∧
      bttMem P_val (eval ρ groupCCFPredClass) ∧
      eval (Env.cons P_val (Env.cons G ρ)) (.isoEq magmaClass (.var 1) cayleyMagmaExpr) =
        .elem (valBool true) ∧
      eval (Env.cons P_val (Env.cons G ρ)) (.isoEq groupClass (.var 1) cayleyMagmaExpr) =
        .elem (valBool true) := by
  have hG0 := hG
  rw [groupClass_eq, eval_sub, bttMem_semSub] at hG0
  obtain ⟨hGm, hGax⟩ := hG0
  rw [magmaClass_eq, eval_sigma, bttMem_semSigma] at hGm
  obtain ⟨A_val, m, rfl, hA_mem, hm_mem⟩ := hGm
  rw [eval_setType, bttMem_semSett] at hA_mem
  obtain ⟨A, rfl⟩ := hA_mem
  have hm_pi : m ∈ semPiSet (semSigmaSet A (fun _ ↦ A)) (fun _ ↦ A) := by
    simpa [eval_pi, eval_sigma, eval_var, evalElem_eq_toElem, SemVal.toElem_elem, Env.cons_zero,
      Env.cons_succ, unSetVal_valSet, bttMem_valSet, semSigma_valSet] using hm_mem
  let mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun a b ↦ appVal m (valPair a b)
  have hmul_mem : ∀ a ∈ A, ∀ b ∈ A, mul a b ∈ A := fun a ha b hb ↦
    appVal_mem_of_mem_semPiSet hm_pi (mem_semSigmaSet.mpr ⟨a, ha, b, hb, rfl⟩)
  simp only [groupAxioms_eq, eval_andE, eval_forallE, eval_existsE, eval_eq, eval_app, eval_pair,
    eval_fst, eval_snd, eval_var, evalElem_eq_toElem, SemVal.toElem_elem, Env.cons_zero,
    Env.cons_succ, fstVal_valPair, sndVal_valPair, bttMem_valSet, SemVal.elem.injEq,
    valProp_eq_true] at hGax
  obtain ⟨hassoc, e, heA, hident, _⟩ := hGax
  let E := semPiSet A (fun _ ↦ A)
  let L : ZFSet.{u} → ZFSet.{u} := fun a ↦ mkFunVal A (fun x ↦ mul a x)
  have hL_mem : ∀ a ∈ A, L a ∈ E := fun a ha ↦
    mkFunVal_mem_semPiSet.mpr fun x hx ↦ hmul_mem a ha x hx
  have hL_app : ∀ a ∈ A, ∀ x ∈ A, appVal (L a) x = mul a x := fun _ _ _ hx ↦ appVal_mkFunVal hx
  have hL_inj : ∀ a ∈ A, ∀ b ∈ A, L a = L b → a = b := fun a ha b hb hab ↦ by
    have h1 := congrArg (fun f ↦ appVal f e) hab
    rw [hL_app a ha e heA, hL_app b hb e heA] at h1
    simp only [mul] at h1
    rw [(hident a ha).2, (hident b hb).2] at h1
    exact h1
  have hL_comp : ∀ a ∈ A, ∀ b ∈ A,
      mkFunVal A (fun x ↦ appVal (L a) (appVal (L b) x)) = L (mul a b) := fun a ha b hb ↦ by
    refine ext_semPiSet (mkFunVal_mem_semPiSet.mpr fun x hx ↦ by
      rw [hL_app b hb x hx, hL_app a ha _ (hmul_mem b hb x hx)]
      exact hmul_mem a ha _ (hmul_mem b hb x hx))
      (hL_mem _ (hmul_mem a ha b hb)) fun x hx ↦ ?_
    rw [appVal_mkFunVal hx, hL_app b hb x hx, hL_app a ha _ (hmul_mem b hb x hx),
      hL_app _ (hmul_mem a ha b hb) x hx]
    simp only [mul]
    exact (hassoc a ha b hb x hx).symm
  let Q_val : ZFSet.{u} := mkFunVal E (fun f ↦ valProp (∃ a ∈ A, f = L a))
  let P_val : ZFSet.{u} := valPair (valSet A) Q_val
  have hQ_pi : Q_val ∈ semPiSet E (fun _ ↦ semBoolSet) :=
    mkFunVal_mem_semPiSet.mpr fun _ _ ↦ valProp_mem_semBoolSet _
  have hQ_true : ∀ f ∈ E, appVal Q_val f = valBool true ↔ ∃ a ∈ A, f = L a := fun f hf ↦ by
    rw [appVal_mkFunVal hf, valProp_eq_true]
  have hP_ccf : bttMem P_val (eval ρ ccfPredClass) := by
    rw [ccfPredClass, eval_sigma, bttMem_semSigma]
    refine ⟨valSet A, Q_val, rfl, by rw [eval_setType, bttMem_semSett]; exact ⟨A, rfl⟩, ?_⟩
    rw [eval_sub, bttMem_semSub]
    refine ⟨?_, ?_⟩
    · simpa [endoPredType, endoType, eval_pi, eval_boolType, unSetVal_semBool_toElem, eval_var,
      evalElem_eq_toElem, SemVal.toElem_elem, Env.cons_zero, Env.cons_succ, unSetVal_valSet,
        bttMem_valSet, E] using hQ_pi
    · simp only [compClosedPred, endoType, shift_var, Nat.zero_le, ↓reduceIte, eval_forallE,
        eval_impE, eval_andE, eval_app, eval_lam, eval_var, eval_pi, evalElem_eq_toElem,
        SemVal.toElem_elem, Env.cons_zero, Env.cons_succ, unSetVal_valSet, bttMem_valSet,
        SemVal.elem.injEq, valProp_eq_true]
      intro f hf g hg ⟨hQf, hQg⟩
      obtain ⟨a, ha, rfl⟩ := (hQ_true f hf).mp hQf
      obtain ⟨b, hb, rfl⟩ := (hQ_true g hg).mp hQg
      have hlam : mkFunVal A (fun x ↦ appVal (L a) (appVal (L b) x)) = L (mul a b) :=
        hL_comp a ha b hb
      rw [hlam]
      exact (hQ_true _ (hL_mem _ (hmul_mem a ha b hb))).mpr ⟨mul a b, hmul_mem a ha b hb, rfl⟩
  let ρ₂ : Env.{u} := Env.cons P_val (Env.cons (valPair (valSet A) m) ρ)
  let S_P : ZFSet.{u} := ZFSet.sep (fun f ↦ appVal Q_val f = valBool true) E
  have hmem_SP : ∀ f, f ∈ S_P ↔ ∃ a ∈ A, f = L a := fun f ↦ by
    simp only [S_P, ZFSet.mem_sep]
    exact ⟨fun ⟨hfE, hQf⟩ ↦ (hQ_true f hfE).mp hQf,
      fun ⟨a, ha, hfa⟩ ↦ ⟨hfa ▸ hL_mem a ha, (hQ_true f (hfa ▸ hL_mem a ha)).mpr ⟨a, ha, hfa⟩⟩⟩
  have hcar_ev : evalElem ρ₂ cayleyCarrier = valSet S_P := by
    simp [cayleyCarrier, predSet, endoType, ↓reduceIte, evalElem_eq_toElem, eval_sub,
      eval_pi, eval_app, eval_fst, eval_snd, eval_var, SemVal.toElem_elem, Env.cons_zero,
        Env.cons_succ, ρ₂, P_val, fstVal_valPair, sndVal_valPair, unSetVal_valSet, semSub_valSet]
    rfl
  let comp_P : ZFSet.{u} := evalElem ρ₂ cayleyCompOp
  have hmag_ev : evalElem ρ₂ cayleyMagmaExpr = valPair (valSet S_P) comp_P := by
    rw [cayleyMagmaExpr, evalElem_pair]
    exact congrArg (fun u ↦ valPair u comp_P) hcar_ev
  have hcomp_app : ∀ f ∈ S_P, ∀ g ∈ S_P,
      appVal comp_P (valPair f g) = mkFunVal A (fun x ↦ appVal f (appVal g x)) := fun f hf g hg ↦ by
    have hcar_val : eval ρ₂ cayleyCarrier = .elem (valSet S_P) := by
      have h1 : evalElem ρ₂ cayleyCarrier = valSet S_P := hcar_ev
      cases hv : eval ρ₂ cayleyCarrier with
      | elem z => rw [evalElem_eq_toElem, hv, SemVal.toElem_elem] at h1; rw [h1]
      | cls _ =>
        have hhis := eval_isCls_eq_isClassShape cayleyCarrier ρ₂
        rw [hv] at hhis; simp [cayleyCarrier, predSet, endoType] at hhis
    have hcomp_eq : comp_P = mkFunVal (semSigmaSet S_P (fun _ ↦ S_P))
        (fun p ↦ mkFunVal A (fun x ↦ appVal (fstVal p) (appVal (sndVal p) x))) := by
      simp only [comp_P, cayleyCompOp, evalElem_eq_toElem, eval_lam, eval_sigma, eval_shift_one,
        hcar_val, semSigma_valSet, unSetVal_valSet, SemVal.toElem_elem]
      apply mkFunVal_congr; intro p _
      simp only [eval_fst, eval_var, evalElem_eq_toElem, SemVal.toElem_elem, Env.cons_zero,
        Env.cons_succ, ρ₂, P_val, fstVal_valPair, unSetVal_valSet]
      apply mkFunVal_congr; intro x _
      simp
    rw [hcomp_eq, appVal_mkFunVal (mem_semSigmaSet.mpr ⟨f, hf, g, hg, rfl⟩),
      fstVal_valPair, sndVal_valPair]
  let φ : ZFSet.{u} := mkFunVal A L
  have hφ_bij : φ ∈ semBijSet A S_P := by
    rw [mem_semBijSet]
    refine ⟨mkFunVal_mem_semPiSet.mpr fun a ha ↦ (hmem_SP (L a)).mpr ⟨a, ha, rfl⟩,
      fun a ha b hb hab ↦ ?_, fun y hy ↦ ?_⟩
    · rw [appVal_mkFunVal ha, appVal_mkFunVal hb] at hab; exact hL_inj a ha b hb hab
    · obtain ⟨a, ha, rfl⟩ := (hmem_SP y).mp hy
      exact ⟨a, ha, appVal_mkFunVal ha⟩
  have hP_ccf_cons : bttMem P_val (eval (Env.cons (valPair (valSet A) m) ρ) ccfPredClass) := by
    have hsh := eval_shift_one (valPair (valSet A) m) ρ ccfPredClass
    rw [shift_ccfPredClass] at hsh; rwa [hsh]
  have hsat_full : Sat (.decl ccfPredClass :: .decl groupClass :: Γ) ρ₂ :=
    sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, hG⟩, hP_ccf_cons⟩
  have hcomp_pi : comp_P ∈ semPiSet (semSigmaSet S_P (fun _ ↦ S_P)) (fun _ ↦ S_P) := by
    have hmag_ty := hasType_cayley_magma (Γ := .decl groupClass :: Γ)
      (wfCtx_cons_decl (Or.inr (isClass_group hΓ)))
    have hm2 := hmag_ty.2.2.2 ρ₂ hsat_full
    rw [hmag_ev, magmaClass_eq, eval_sigma, bttMem_semSigma] at hm2
    obtain ⟨_, _, hpq, _, hcm⟩ := hm2
    obtain ⟨h1, h2⟩ := valPair_inj.mp hpq
    rw [← h1, ← h2] at hcm
    simpa [eval_pi, eval_sigma, eval_var, evalElem_eq_toElem, SemVal.toElem_elem, Env.cons_zero,
      Env.cons_succ, unSetVal_valSet, bttMem_valSet, semSigma_valSet] using hcm
  let t : IsoTree.{u} := .pair (.sort A S_P φ) (.fixed m comp_P)
  have htr_m : evalTransport (IsoEnv.cons (.sort A S_P φ) (IsoEnv.ofEnv ρ₂))
      (.pi (.sigma (.var 0) (.var 1)) (.var 1)) m = comp_P := by
    rw [evalTransport_pi _ rfl]
    have hdom1 : unSetVal (evalElem (IsoEnv.cons (.sort A S_P φ) (IsoEnv.ofEnv ρ₂)).env₁
        (.sigma (.var 0) (.var 1))) = semSigmaSet A (fun _ ↦ A) := by
      simp [evalElem_eq_toElem, eval_sigma, eval_var, IsoEnv.env₁_cons, semSigma_valSet]
    have hdom2 : unSetVal (evalElem (IsoEnv.cons (.sort A S_P φ) (IsoEnv.ofEnv ρ₂)).env₂
        (.sigma (.var 0) (.var 1))) = semSigmaSet S_P (fun _ ↦ S_P) := by
      simp [evalElem_eq_toElem, eval_sigma, eval_var, IsoEnv.env₂_cons, semSigma_valSet]
    rw [hdom1, hdom2]
    have htr_pair : ∀ x ∈ semSigmaSet A (fun _ ↦ A),
        evalTransport (IsoEnv.cons (.sort A S_P φ) (IsoEnv.ofEnv ρ₂))
          (.sigma (.var 0) (.var 1)) x =
        valPair (appVal φ (fstVal x)) (appVal φ (sndVal x)) := fun x _ ↦ by
      rw [evalTransport_sigma _ rfl]
      have h1 : evalTransport (IsoEnv.cons (.sort A S_P φ) (IsoEnv.ofEnv ρ₂)) (.var 0)
          (fstVal x) = appVal φ (fstVal x) :=
        evalTransport_sort (IsoEnv.cons (.sort A S_P φ) (IsoEnv.ofEnv ρ₂)) (s := .var 0)
          (e' := .var 0) (A₁ := A) (A₂ := S_P) rfl (by simp) (by simp)
          (fstVal x)
      have h2 : evalTransport (IsoEnv.cons (.fixed (fstVal x) (appVal φ (fstVal x)))
          (IsoEnv.cons (.sort A S_P φ) (IsoEnv.ofEnv ρ₂))) (.var 1) (sndVal x) =
          appVal φ (sndVal x) :=
        evalTransport_sort _ (s := .var 1) (e' := .var 1) (A₁ := A) (A₂ := S_P) rfl (by simp)
          (by simp) (sndVal x)
      rw [h1, h2]
    have hinv_ab : ∀ a ∈ A, ∀ b ∈ A,
        invOnSet (semSigmaSet A (fun _ ↦ A))
          (evalTransport (IsoEnv.cons (.sort A S_P φ) (IsoEnv.ofEnv ρ₂))
            (.sigma (.var 0) (.var 1))) (valPair (L a) (L b)) = valPair a b := fun a ha b hb ↦ by
      have hab_mem : valPair a b ∈ semSigmaSet A (fun _ ↦ A) :=
        mem_semSigmaSet.mpr ⟨a, ha, b, hb, rfl⟩
      have hval : evalTransport (IsoEnv.cons (.sort A S_P φ) (IsoEnv.ofEnv ρ₂))
          (.sigma (.var 0) (.var 1)) (valPair a b) = valPair (L a) (L b) := by
        rw [htr_pair _ hab_mem, fstVal_valPair, sndVal_valPair, appVal_mkFunVal ha,
          appVal_mkFunVal hb]
      rw [← hval]
      refine invOnSet_apply hab_mem fun x hx y hy hxy ↦ ?_
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := mem_semSigmaSet.mp hx
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := mem_semSigmaSet.mp hy
      rw [htr_pair _ hx, htr_pair _ hy, fstVal_valPair, sndVal_valPair, fstVal_valPair,
        sndVal_valPair, valPair_inj] at hxy
      exact congrArg₂ valPair
        ((mem_semBijSet.mp hφ_bij).2.1 x1 hx1 y1 hy1 hxy.1)
        ((mem_semBijSet.mp hφ_bij).2.1 x2 hx2 y2 hy2 hxy.2)
    refine ext_semPiSet (mkFunVal_mem_semPiSet.mpr fun p' hp' ↦ ?_) hcomp_pi fun p' hp' ↦ ?_
    · obtain ⟨f', hf', g', hg', rfl⟩ := mem_semSigmaSet.mp hp'
      obtain ⟨a, ha, rfl⟩ := (hmem_SP f').mp hf'
      obtain ⟨b, hb, rfl⟩ := (hmem_SP g').mp hg'
      rw [hinv_ab a ha b hb]
      have htr1 : evalTransport (IsoEnv.cons (.fixed (valPair a b) (valPair (L a) (L b)))
          (IsoEnv.cons (.sort A S_P φ) (IsoEnv.ofEnv ρ₂))) (.var 1) (mul a b) =
          L (mul a b) := by
        rw [evalTransport_sort _ (s := .var 1) (e' := .var 1) (A₁ := A) (A₂ := S_P) (f := φ)
          rfl (by simp) (by simp) (mul a b),
          appVal_mkFunVal (hmul_mem a ha b hb)]
      rw [htr1]; exact (hmem_SP _).mpr ⟨mul a b, hmul_mem a ha b hb, rfl⟩
    · obtain ⟨f', hf', g', hg', rfl⟩ := mem_semSigmaSet.mp hp'
      obtain ⟨a, ha, rfl⟩ := (hmem_SP f').mp hf'
      obtain ⟨b, hb, rfl⟩ := (hmem_SP g').mp hg'
      rw [appVal_mkFunVal hp', hinv_ab a ha b hb]
      have htr1 : evalTransport (IsoEnv.cons (.fixed (valPair a b) (valPair (L a) (L b)))
          (IsoEnv.cons (.sort A S_P φ) (IsoEnv.ofEnv ρ₂))) (.var 1) (mul a b) =
          L (mul a b) := by
        rw [evalTransport_sort _ (s := .var 1) (e' := .var 1) (A₁ := A) (A₂ := S_P) (f := φ)
          rfl (by simp) (by simp) (mul a b),
          appVal_mkFunVal (hmul_mem a ha b hb)]
      rw [htr1, hcomp_app _ hf' _ hg', hL_comp a ha b hb]
  have ht_mag : TypeIso (IsoEnv.ofEnv ρ₂) magmaClass t := by
    rw [magmaClass_eq, typeIso_sigma_of_isClassShape rfl]
    refine ⟨.sort A S_P φ, .fixed m comp_P, rfl, typeIso_setType.mpr ⟨A, S_P, φ, rfl, hφ_bij⟩, ?_⟩
    rw [typeIso_of_not_isClassShape rfl]
    refine ⟨m, comp_P, rfl, ?_, ?_, htr_m.symm⟩
    · simpa [IsoEnv.env₁_cons, eval_pi, eval_sigma, eval_var, evalElem_eq_toElem,
      SemVal.toElem_elem, Env.cons_zero, Env.cons_succ, unSetVal_valSet, bttMem_valSet,
        semSigma_valSet] using hm_pi
    · simpa [IsoEnv.env₂_cons, eval_pi, eval_sigma, eval_var, evalElem_eq_toElem,
      SemVal.toElem_elem, Env.cons_zero, Env.cons_succ, unSetVal_valSet, bttMem_valSet,
        semSigma_valSet]
        using hcomp_pi
  have hM_gax : eval (Env.cons (valPair (valSet S_P) comp_P) ρ₂) groupAxioms =
      .elem (valBool true) := by
    have hctx₂ := wfCtx_cons_decl (Or.inr (isClass_ccfPred
      (wfCtx_cons_decl (Or.inr (isClass_group hΓ)))))
    obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hctx₂).idIso ρ₂ hsat_full
    have hrep : ∀ k, IsoEnv.ofEnv ρ₂ k = θ_id k ∨
        (IsIdTree (θ_id k) ∧ IsoEnv.ofEnv ρ₂ k = .fixed (θ_id k).val₁ (θ_id k).val₁) := fun k ↦
      Or.inr ⟨hid k, by
        have hk : (θ_id k).val₁ = ρ₂ k := congrFun he1 k
        simp [IsoEnv.ofEnv_at, hk]⟩
    have ht_id : TypeIso θ_id magmaClass t :=
      (typeIso_eq_of_replace_idTrees (wfCtx_ctxParam hctx₂)
        (isType_goodType (Or.inr (isClass_magma hctx₂))) hθ_id hrep).mp ht_mag
    have hstepG := (wf_iff_wfStep (.expr (.decl ccfPredClass :: .decl groupClass :: Γ)
      groupClass)).mp (isClass_group hctx₂).2.1
    have hpar := parametricity_bool hstepG.2 (ctxIso_cons hθ_id ht_id)
    have hev1 : (IsoEnv.cons t θ_id).env₁ = Env.cons (valPair (valSet A) m) ρ₂ := by
      simp [t, IsoEnv.env₁_cons, he1]
    have hev2 : (IsoEnv.cons t θ_id).env₂ = Env.cons (valPair (valSet S_P) comp_P) ρ₂ := by
      simp [t, IsoEnv.env₂_cons, he2]
    rw [hev1, hev2] at hpar
    have hGax' : eval (Env.cons (valPair (valSet A) m) ρ₂) groupAxioms = .elem (valBool true) := by
      have hsh := eval_shift_at_eq 2 1 groupAxioms
        (ρ₁ := Env.cons (valPair (valSet A) m) ρ₂)
        (ρ₂ := Env.cons (valPair (valSet A) m) ρ)
        (fun k ↦ by cases k with | zero => rfl | succ k => rfl)
      have hfix : shift 2 1 groupAxioms = groupAxioms := by simp [groupAxioms_eq]
      rw [hfix] at hsh; rw [hsh]
      have hG0' := hG
      rw [groupClass_eq, eval_sub, bttMem_semSub] at hG0'
      exact hG0'.2
    exact hpar.symm.trans hGax'
  have hP_gccf : bttMem P_val (eval ρ groupCCFPredClass) := by
    rw [groupCCFPredClass, eval_sub, bttMem_semSub]
    refine ⟨hP_ccf, ?_⟩
    have hCC := isClass_ccfPred hΓ
    have hstepG := (wf_iff_wfStep (.expr (.decl ccfPredClass :: Γ) groupClass)).mp
      (isClass_group (wfCtx_cons_decl (Or.inr hCC))).2.1
    rw [eval_subst0_of_wf (Or.inr (isClass_magma (wfCtx_cons_decl (Or.inr hCC))))
      (hasType_cayley_magma hΓ) hstepG.2.2.1 (sat_cons_decl.mpr ⟨hρ, hP_ccf⟩)]
    have hcar1 : evalElem (Env.cons P_val ρ) cayleyMagmaExpr = valPair (valSet S_P) comp_P := by
      have hfix : shift 1 1 cayleyMagmaExpr = cayleyMagmaExpr := by
        simp [cayleyMagmaExpr, cayleyCarrier, cayleyCompOp, predSet, endoType]
      have hsh := eval_shift_at_eq 1 1 cayleyMagmaExpr (ρ₁ := ρ₂) (ρ₂ := Env.cons P_val ρ)
        (fun k ↦ by cases k with | zero => rfl | succ k => rfl)
      rw [hfix] at hsh
      exact (congrArg SemVal.toElem hsh).symm.trans hmag_ev
    rw [hcar1]
    have hsh3 := eval_shift_at_eq 1 1 groupAxioms
      (ρ₁ := Env.cons (valPair (valSet S_P) comp_P) (Env.cons P_val ρ))
      (ρ₂ := Env.cons (valPair (valSet S_P) comp_P) ρ)
      (fun k ↦ by cases k with | zero => rfl | succ k => rfl)
    have hfix3 : shift 1 1 groupAxioms = groupAxioms := by simp [groupAxioms_eq]
    have hsh4 := eval_shift_at_eq 2 1 groupAxioms
      (ρ₁ := Env.cons (valPair (valSet S_P) comp_P) ρ₂)
      (ρ₂ := Env.cons (valPair (valSet S_P) comp_P) ρ)
      (fun k ↦ by cases k with | zero => rfl | succ k => rfl)
    have hfix2 : shift 2 1 groupAxioms = groupAxioms := by simp [groupAxioms_eq]
    rw [hfix3] at hsh3; rw [hfix2] at hsh4
    rw [hsh3, ← hsh4]; exact hM_gax
  have hM_mag_mem : bttMem (evalElem ρ₂ cayleyMagmaExpr) (eval ρ₂ magmaClass) := by
    have hmag_ty := hasType_cayley_magma (Γ := .decl groupClass :: Γ)
      (wfCtx_cons_decl (Or.inr (isClass_group hΓ)))
    exact hmag_ty.2.2.2 ρ₂ hsat_full
  have hG_mag_mem : bttMem (evalElem ρ₂ (.var 1)) (eval ρ₂ magmaClass) := by
    have hG0' := hG
    rw [groupClass_eq, eval_sub, bttMem_semSub] at hG0'
    have hsh : eval ρ₂ magmaClass = eval ρ magmaClass := by
      have h1 := eval_shift_add_eq 2 ρ₂ ρ magmaClass (fun j ↦ by simp [ρ₂, Nat.add_comm])
      simpa [shift_magmaClass] using h1
    rw [hsh]; simpa [ρ₂] using hG0'.1
  have hG_grp_mem : bttMem (evalElem ρ₂ (.var 1)) (eval ρ₂ groupClass) := by
    have hsh : eval ρ₂ groupClass = eval ρ groupClass := by
      have h1 := eval_shift_add_eq 2 ρ₂ ρ groupClass (fun j ↦ by simp [ρ₂, Nat.add_comm])
      simpa [shift_groupClass] using h1
    rw [hsh]; simpa [ρ₂] using hG
  have hM_grp_mem : bttMem (evalElem ρ₂ cayleyMagmaExpr) (eval ρ₂ groupClass) := by
    rw [groupClass_eq, eval_sub, bttMem_semSub]
    exact ⟨hM_mag_mem, by rw [hmag_ev]; exact hM_gax⟩
  have hiso_mag : eval ρ₂ (.isoEq magmaClass (.var 1) cayleyMagmaExpr) = .elem (valBool true) := by
    rw [eval_isoEq_eq_true_iff_exists_typeIso rfl hG_mag_mem hM_mag_mem]
    exact ⟨t, ht_mag, by simp [t, ρ₂], by simp [t, hmag_ev]⟩
  have hiso_grp : eval ρ₂ (.isoEq groupClass (.var 1) cayleyMagmaExpr) = .elem (valBool true) := by
    rw [eval_isoEq_eq_true_iff_exists_typeIso rfl hG_grp_mem hM_grp_mem]
    refine ⟨t, ?_, by simp [t, ρ₂], by simp [t, hmag_ev]⟩
    rw [groupClass_eq, typeIso_sub_of_isClassShape rfl]
    have hGax2 : eval (Env.cons (valPair (valSet A) m) ρ₂) groupAxioms = .elem (valBool true) := by
      have hsh := eval_shift_at_eq 2 1 groupAxioms
        (ρ₁ := Env.cons (valPair (valSet A) m) ρ₂) (ρ₂ := Env.cons (valPair (valSet A) m) ρ)
        (fun k ↦ by cases k with | zero => rfl | succ k => rfl)
      have hfix : shift 2 1 groupAxioms = groupAxioms := by simp [groupAxioms_eq]
      rw [hfix] at hsh; rw [hsh]
      have hG0' := hG; rw [groupClass_eq, eval_sub, bttMem_semSub] at hG0'; exact hG0'.2
    exact ⟨ht_mag, by simpa [t, IsoEnv.ofEnv_at] using hGax2, by simpa [t,
      IsoEnv.ofEnv_at] using hM_gax⟩
  exact ⟨P_val, hP_ccf, hP_gccf, hiso_mag, hiso_grp⟩

/-- **Cayley's Theorem in BTT over `CCFPred` (`main.tex:763-767`)**:
`⊨ ∀ G : Group, ∃ P : CCFPred, G =_Magma ⟨PredSet(π₂(P)), Comp(π₂(P))⟩`. -/
theorem cayley_theorem_magma :
    Valid.{u} [] (.forallE groupClass (.existsE ccfPredClass
      (.isoEq magmaClass (.var 1) cayleyMagmaExpr))) := by
  have hG0 := isClass_group wfCtx_nil.{u}
  have hctx1 := wfCtx_cons_decl (Or.inr hG0)
  have hCC1 := isClass_ccfPred hctx1
  have hctx2 := wfCtx_cons_decl (Or.inr hCC1)
  have hM2 := isClass_magma hctx2
  have hG_mag : HasType.{u} [.decl ccfPredClass, .decl groupClass] (.var 1) magmaClass := by
    have hG_var : HasType.{u} [.decl ccfPredClass, .decl groupClass] (.var 1) groupClass :=
      hasType_var_of_lookupVar hctx2 (by simp)
    exact hasType_sub_elim hM2.2.1 hG_var
  have hP_mag := hasType_cayley_magma hctx1
  have hbody := hasType_isoEq hM2 hG_mag hP_mag
  have hty := hasType_forallE (Or.inr hG0) (hasType_existsE (Or.inr hCC1) hbody)
  refine ⟨hty, fun ρ _ ↦ ?_⟩
  simp only [eval_forallE, eval_existsE, SemVal.elem.injEq, valProp_eq_true]
  intro G hG
  obtain ⟨P_val, hP_ccf, _, hiso_mag, _⟩ := cayley_sem_witness wfCtx_nil trivial hG
  refine ⟨P_val, ?_, hiso_mag⟩
  have hsh := eval_shift_one G ρ ccfPredClass
  rw [shift_ccfPredClass] at hsh; rwa [hsh]

/-- **Cayley's Theorem in BTT with `=_Group` (`main.tex:763-767`)**:
`⊨ ∀ G : Group, ∃ P : GroupCCFPred, G =_Group ⟨PredSet(π₂(P)), Comp(π₂(P))⟩`. -/
theorem cayley_theorem_group :
    Valid.{u} [] (.forallE groupClass (.existsE groupCCFPredClass
      (.isoEq groupClass (.var 1) cayleyMagmaExpr))) := by
  have hG0 := isClass_group wfCtx_nil.{u}
  have hctx1 := wfCtx_cons_decl (Or.inr hG0)
  have hGCC1 := isClass_groupCCFPred hctx1
  have hctx2 := wfCtx_cons_decl (Or.inr hGCC1)
  have hG2 := isClass_group hctx2
  have hG_var : HasType.{u} [.decl groupCCFPredClass, .decl groupClass] (.var 1) groupClass :=
    hasType_var_of_lookupVar hctx2 (by simp)
  have hP_grp := hasType_cayley_group hctx1
  have hbody := hasType_isoEq hG2 hG_var hP_grp
  have hty := hasType_forallE (Or.inr hG0) (hasType_existsE (Or.inr hGCC1) hbody)
  refine ⟨hty, fun ρ _ ↦ ?_⟩
  simp only [eval_forallE, eval_existsE, SemVal.elem.injEq, valProp_eq_true]
  intro G hG
  obtain ⟨P_val, _, hP_gccf, _, hiso_grp⟩ := cayley_sem_witness wfCtx_nil trivial hG
  refine ⟨P_val, ?_, hiso_grp⟩
  have hsh_gcc : shift 1 0 groupCCFPredClass = groupCCFPredClass := by
    simp [groupCCFPredClass, shift_ccfPredClass, cayleyMagmaExpr, cayleyCarrier, cayleyCompOp,
      predSet, endoType, groupAxioms_eq, subst0_eq_psubst]
  have hsh := eval_shift_one G ρ groupCCFPredClass
  rw [hsh_gcc] at hsh; rwa [hsh]

/-- Non-degenerate witness instantiating Cayley's theorem on the concrete 2-element cyclic group
`ℤ/2ℤ` (`z2GroupVal`). -/
theorem cayley_z2_witness :
    ∃ P_val : ZFSet.{u},
      bttMem P_val (eval (fun _ ↦ ∅) groupCCFPredClass) ∧
      eval (Env.cons P_val (Env.cons z2GroupVal (fun _ ↦ ∅)))
        (.isoEq groupClass (.var 1) cayleyMagmaExpr) = .elem (valBool true) := by
  obtain ⟨P_val, _, hP_gccf, _, hiso_grp⟩ :=
    cayley_sem_witness wfCtx_nil trivial (z2GroupVal_mem_groupClass (fun _ ↦ ∅))
  exact ⟨P_val, hP_gccf, hiso_grp⟩

end CayleyProof

end

end Papers.arxiv_2104_08958
