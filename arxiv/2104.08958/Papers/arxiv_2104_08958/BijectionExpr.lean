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

public import Papers.arxiv_2104_08958.HigherOrderMacros

/-!
# Section 4.1: Syntactic Bijections, Sort-Isomorphism Sets, `Trans`, and `Subst` Definitions

Defines the syntactic bijection, sort-isomorphism, transport, and substitution expressions of
Section 4.1 of McAllester (2021) (`main.tex:887-934`), together with their typing, evaluation,
projection-path, and substitution-coherence infrastructure:
- `bijExpr A B` (`Bi[A, B]`): BTT set expression denoting `semBijSet A B`.
- `invBijExpr A B f` (`f⁻¹`): BTT lambda expression denoting `invBij A B f` via `The`.
- `idBijExpr A`, `compBijExpr A f g`: syntactic identity and composition of bijections.
- `idSetPowExpr n A A'` (`Id(Set^n, A, A')`) and `reflSetPowExpr n A` (`Refl(Set^n, A)`).
- `transExpr` and `substExpr` (`main.tex:895-925`): defined by well-founded recursion on
  `(ctorSize u + ctorSize s, ctorSize s)` matching `main.tex:922-923`.
- Helper algebra (`hasType_subst2`, `eval_subst2_of_wf`, `hasType_uncurryExpr`,
  `hasType_bij_of_lam_transport`, `hasType_projHead_subterms`) supporting the soundness proofs
  in `Papers.arxiv_2104_08958.TransportExpr`.
-/

namespace Papers.arxiv_2104_08958

public section

universe u

section BijectionAndSetPowExprs

/-- Shifting commutation helper for `c₂ ≤ c₁`. -/
theorem shift_shift_comm_le (d₁ d₂ c₁ c₂ : ℕ) (e : Expr) (h : c₂ ≤ c₁) :
    shift d₁ (c₁ + d₂) (shift d₂ c₂ e) = shift d₂ c₂ (shift d₁ c₁ e) := by
  rw [shift_eq_psubst d₂ c₂ e, shift_eq_psubst d₁ (c₁ + d₂), shift_eq_psubst d₁ c₁ e,
    shift_eq_psubst d₂ c₂, psubst_comp, psubst_comp]
  congr 1; funext k
  simp only [psubst_var_apply]
  split_ifs <;> first | rfl | (congr 1; omega)

/-- Syntactic BTT set expression `Bi[A, B]` denoting the set of bijections from `A` to `B`
(`main.tex:929`). -/
@[expose] def bijExpr (A B : Expr) : Expr :=
  let fSpace : Expr := .pi A (shift 1 0 B)
  let inj : Expr :=
    .forallE (shift 1 0 A)
      (.forallE (shift 2 0 A)
        (.impE (.eq (.app (.var 2) (.var 1)) (.app (.var 2) (.var 0)))
          (.eq (.var 1) (.var 0))))
  let surj : Expr :=
    .forallE (shift 1 0 B)
      (.existsE (shift 2 0 A)
        (.eq (.app (.var 2) (.var 0)) (.var 1)))
  .sub fSpace (.andE inj surj)

/-- Syntactic inverse bijection `f⁻¹ := λ y:B, The_{x:A} (f(x) = y)` (`main.tex:916`). -/
@[expose] def invBijExpr (A B f : Expr) : Expr :=
  .lam B (.theE (shift 1 0 A) (.eq (.app (shift 2 0 f) (.var 0)) (.var 1)))

/-- Syntactic identity bijection `λ x:A, x`. -/
@[expose] def idBijExpr (A : Expr) : Expr :=
  .lam A (.var 0)

/-- Characterization of `idBijExpr`. -/
theorem idBijExpr_eq (A : Expr) : idBijExpr A = .lam A (.var 0) := rfl

/-- `evalTransport` strips the outer bijection subset of `bijExpr A B`. -/
theorem evalTransport_bijExpr (θ : IsoEnv.{u}) (A B : Expr) (y : ZFSet.{u}) :
    evalTransport θ (bijExpr A B) y = evalTransport θ (.pi A (shift 1 0 B)) y :=
  evalTransport_sub θ _ _ y

/-- Syntactic composition of bijections `λ x:A, g(f(x))`. -/
@[expose] def compBijExpr (A f g : Expr) : Expr :=
  .lam A (.app (shift 1 0 g) (.app (shift 1 0 f) (.var 0)))

/-- Syntactic sort-tuple isomorphism set `Id(Set^n, A, A')` (`main.tex:823, 889`). -/
@[expose, simp] def idSetPowExpr : ℕ → Expr → Expr → Expr
  | 0, A, A' => bijExpr A A'
  | n + 1, A, A' =>
    .sigma (bijExpr (.fst A) (.fst A')) (shift 1 0 (idSetPowExpr n (.snd A) (.snd A')))

/-- Syntactic identity sort-tuple isomorphism `Refl(Set^n, A)`. -/
@[expose, simp] def reflSetPowExpr : ℕ → Expr → Expr
  | 0, A => idBijExpr A
  | n + 1, A => .pair (idBijExpr (.fst A)) (reflSetPowExpr n (.snd A))

/-- `idSetPowExpr` at `0`. -/
theorem idSetPowExpr_zero (A A' : Expr) : idSetPowExpr 0 A A' = bijExpr A A' := rfl

/-- `idSetPowExpr` at `n + 1`. -/
theorem idSetPowExpr_succ (n : ℕ) (A A' : Expr) :
    idSetPowExpr (n + 1) A A' =
      .sigma (bijExpr (.fst A) (.fst A')) (shift 1 0 (idSetPowExpr n (.snd A) (.snd A'))) := rfl

/-- `reflSetPowExpr` at `0`. -/
theorem reflSetPowExpr_zero (A : Expr) : reflSetPowExpr 0 A = idBijExpr A := rfl

/-- `reflSetPowExpr` at `n + 1`. -/
theorem reflSetPowExpr_succ (n : ℕ) (A : Expr) :
    reflSetPowExpr (n + 1) A = .pair (idBijExpr (.fst A)) (reflSetPowExpr n (.snd A)) := rfl

theorem isClassShape_bijExpr (A B : Expr) : isClassShape (bijExpr A B) = false := rfl

theorem isClassShape_idSetPowExpr : ∀ (n : ℕ) (A A' : Expr),
    isClassShape (idSetPowExpr n A A') = false
  | 0, _, _ => rfl
  | n + 1, A, A' => by
    simp [idSetPowExpr, isClassShape, isClassShape_bijExpr, isClassShape_shift,
      isClassShape_idSetPowExpr n]

theorem shift_bijExpr (d c : ℕ) (A B : Expr) :
    shift d c (bijExpr A B) = bijExpr (shift d c A) (shift d c B) := by
  simp [bijExpr]
  have h1 : ∀ e, shift d (c + 1) (shift 1 0 e) = shift 1 0 (shift d c e) := fun e ↦
    shift_shift_comm_le d 1 c 0 e (Nat.zero_le c)
  have h2 : ∀ e, shift d (c + 2) (shift 2 0 e) = shift 2 0 (shift d c e) := fun e ↦
    shift_shift_comm_le d 2 c 0 e (Nat.zero_le c)
  simp [h1, h2, Nat.add_assoc]

theorem shift_idSetPowExpr (d c : ℕ) : ∀ (n : ℕ) (A A' : Expr),
    shift d c (idSetPowExpr n A A') = idSetPowExpr n (shift d c A) (shift d c A')
  | 0, A, A' => shift_bijExpr d c A A'
  | n + 1, A, A' => by
    simp only [idSetPowExpr, shift, shift_bijExpr]
    congr 1
    have hc := shift_shift_comm_le d 1 c 0 (idSetPowExpr n (.snd A) (.snd A')) (Nat.zero_le c)
    simpa [shift_idSetPowExpr d c n (.snd A) (.snd A')] using hc

theorem eval_bijExpr {ρ : Env.{u}} {A B : Expr} {SA SB : ZFSet.{u}}
    (hA : eval ρ A = .elem (valSet SA)) (hB : eval ρ B = .elem (valSet SB)) :
    eval ρ (bijExpr A B) = .elem (valSet (semBijSet SA SB)) := by
  have hsh : ∀ (k : ℕ) (ρ' : Env.{u}) (e : Expr),
      eval ρ' (shift k 0 e) = eval (fun i ↦ ρ' (i + k)) e := fun k ρ' e ↦
    eval_shift_add_eq k ρ' (fun i ↦ ρ' (i + k)) e (fun j ↦ by rw [Nat.add_comm])
  simp only [bijExpr, eval_sub, eval_pi, eval_andE, eval_forallE, eval_existsE, eval_impE, eval_eq,
    eval_app, eval_var, hsh, hA, hB, evalElem_eq_toElem, SemVal.toElem_elem, Env.cons_zero,
      Env.cons_succ, unSetVal_valSet, semSub_valSet]
  congr 1; congr 1
  apply ZFSet.ext; intro f
  simp only [ZFSet.mem_sep, mem_semBijSet, bttMem_valSet, SemVal.elem.injEq, valProp_eq_true]

theorem hasType_bijExpr {Γ : Ctx} {A B : Expr}
    (hA : HasType.{u} Γ A .setType) (hB : HasType.{u} Γ B .setType) :
    HasType.{u} Γ (bijExpr A B) .setType := by
  have hctxA := wfCtx_cons_decl (Or.inl hA)
  have hB1 : HasType.{u} (.decl A :: Γ) (shift 1 0 B) .setType := by
    simpa using hasType_weaken_decl hctxA hB
  have hpi := hasType_pi hA hB1
  have hctxF := wfCtx_cons_decl (Or.inl hpi)
  have hA1 : HasType.{u} (.decl (.pi A (shift 1 0 B)) :: Γ) (shift 1 0 A) .setType := by
    simpa using hasType_weaken_decl hctxF hA
  have hB1F : HasType.{u} (.decl (.pi A (shift 1 0 B)) :: Γ) (shift 1 0 B) .setType := by
    simpa using hasType_weaken_decl hctxF hB
  -- injectivity
  have hctxFA := wfCtx_cons_decl (Or.inl hA1)
  have hA2 : HasType.{u} (.decl (shift 1 0 A) :: .decl (.pi A (shift 1 0 B)) :: Γ)
      (shift 2 0 A) .setType := by
    simpa [shift_add_zero] using hasType_weaken_decl hctxFA hA1
  have hctxFAA := wfCtx_cons_decl (Or.inl hA2)
  have hA3 : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 A) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (shift 3 0 A) .setType := by
    simpa [shift_add_zero] using hasType_weaken_decl hctxFAA hA2
  have hB3 : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 A) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (shift 3 0 B) .setType := by
    have h1 := hasType_weaken_decl hctxFA hB1F
    have h2 := hasType_weaken_decl hctxFAA h1
    simpa [shift_add_zero] using h2
  have hB3' : HasType.{u} (.decl (shift 3 0 A) :: .decl (shift 2 0 A) :: .decl (shift 1 0 A) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (shift 1 0 (shift 3 0 B)) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hA3)) hB3
  have hf3 : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 A) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (.var 2) (.pi (shift 3 0 A) (shift 1 0 (shift 3 0 B))) := by
    have h := hasType_var_of_lookupVar (i := 2) (σ := shift 3 0 (.pi A (shift 1 0 B))) hctxFAA
      (by simp only [lookupVar_cons_decl_succ, lookupVar_cons_decl_zero, Option.map_some,
        shift_add_zero])
    have hsh : shift 3 0 (.pi A (shift 1 0 B)) = .pi (shift 3 0 A) (shift 1 0 (shift 3 0 B)) := by
      rw [shift_pi]; exact congrArg (Expr.pi _) (shift_shift_comm_le 3 1 0 0 B (Nat.zero_le 0))
    rwa [hsh] at h
  have hv1_3 : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 A) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (.var 1) (shift 3 0 A) :=
    hasType_var_of_lookupVar (i := 1) hctxFAA (by simp [shift_add_zero])
  have hv0_3 : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 A) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (.var 0) (shift 3 0 A) :=
    hasType_var_of_lookupVar (i := 0) hctxFAA (by simp [shift_add_zero])
  have hfx1 : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 A) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (.app (.var 2) (.var 1)) (shift 3 0 B) := by
    simpa [subst0_shift_one] using hasType_app hA3 hB3' hf3 hv1_3
  have hfx0 : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 A) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (.app (.var 2) (.var 0)) (shift 3 0 B) := by
    simpa [subst0_shift_one] using hasType_app hA3 hB3' hf3 hv0_3
  have hinj : HasType.{u} (.decl (.pi A (shift 1 0 B)) :: Γ) _ .boolType :=
    hasType_forallE (Or.inl hA1) (hasType_forallE (Or.inl hA2)
      (hasType_impE (hasType_eq hB3 hfx1 hfx0) (hasType_eq hA3 hv1_3 hv0_3)))
  -- surjectivity
  have hctxFB := wfCtx_cons_decl (Or.inl hB1F)
  have hA2B : HasType.{u} (.decl (shift 1 0 B) :: .decl (.pi A (shift 1 0 B)) :: Γ)
      (shift 2 0 A) .setType := by
    simpa [shift_add_zero] using hasType_weaken_decl hctxFB hA1
  have hctxFBA := wfCtx_cons_decl (Or.inl hA2B)
  have hA3B : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 B) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (shift 3 0 A) .setType := by
    simpa [shift_add_zero] using hasType_weaken_decl hctxFBA hA2B
  have hB3B : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 B) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (shift 3 0 B) .setType := by
    have h1 := hasType_weaken_decl hctxFB hB1F
    have h2 := hasType_weaken_decl hctxFBA h1
    simpa [shift_add_zero] using h2
  have hB3B' : HasType.{u} (.decl (shift 3 0 A) :: .decl (shift 2 0 A) :: .decl (shift 1 0 B) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (shift 1 0 (shift 3 0 B)) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hA3B)) hB3B
  have hf3B : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 B) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (.var 2)
      (.pi (shift 3 0 A) (shift 1 0 (shift 3 0 B))) := by
    have h := hasType_var_of_lookupVar (i := 2) (σ := shift 3 0 (.pi A (shift 1 0 B))) hctxFBA
      (by simp only [lookupVar_cons_decl_succ, lookupVar_cons_decl_zero, Option.map_some,
        shift_add_zero])
    have hsh : shift 3 0 (.pi A (shift 1 0 B)) = .pi (shift 3 0 A) (shift 1 0 (shift 3 0 B)) := by
      rw [shift_pi]; exact congrArg (Expr.pi _) (shift_shift_comm_le 3 1 0 0 B (Nat.zero_le 0))
    rwa [hsh] at h
  have hv0_3B : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 B) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (.var 0) (shift 3 0 A) :=
    hasType_var_of_lookupVar (i := 0) hctxFBA (by simp [shift_add_zero])
  have hv1_3B : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 B) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (.var 1) (shift 3 0 B) :=
    hasType_var_of_lookupVar (i := 1) hctxFBA (by simp [shift_add_zero])
  have hfx0B : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 B) ::
      .decl (.pi A (shift 1 0 B)) :: Γ) (.app (.var 2) (.var 0)) (shift 3 0 B) := by
    simpa [subst0_shift_one] using hasType_app hA3B hB3B' hf3B hv0_3B
  have hsurj : HasType.{u} (.decl (.pi A (shift 1 0 B)) :: Γ) _ .boolType :=
    hasType_forallE (Or.inl hB1F) (hasType_existsE (Or.inl hA2B) (hasType_eq hB3B hfx0B hv1_3B))
  exact hasType_sub_set_uncond hpi (hasType_andE hinj hsurj)

theorem hasType_of_bijExpr {Γ : Ctx} {A B f : Expr}
    (hA : HasType.{u} Γ A .setType) (hB : HasType.{u} Γ B .setType)
    (hf : HasType.{u} Γ f (bijExpr A B)) :
    HasType.{u} Γ f (.pi A (shift 1 0 B)) := by
  have hB1 : HasType.{u} (.decl A :: Γ) (shift 1 0 B) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hA)) hB
  exact hasType_sub_elim (hasType_pi hA hB1).2.1 hf

theorem mem_semBijSet_of_hasType_bijExpr {Γ : Ctx} {A B f : Expr}
    (hA : HasType.{u} Γ A .setType) (hB : HasType.{u} Γ B .setType)
    (hf : HasType.{u} Γ f (bijExpr A B)) {ρ : Env.{u}} (hρ : Sat Γ ρ) :
    ∃ SA SB : ZFSet.{u}, eval ρ A = .elem (valSet SA) ∧ eval ρ B = .elem (valSet SB) ∧
      evalElem ρ f ∈ semBijSet SA SB := by
  have hAe := eval_eq_valSet_of_bttMem_semSett (by simpa [eval_setType] using hA.2.2.2 ρ hρ)
  have hBe := eval_eq_valSet_of_bttMem_semSett (by simpa [eval_setType] using hB.2.2.2 ρ hρ)
  have hmf := hf.2.2.2 ρ hρ
  rw [eval_bijExpr hAe hBe, bttMem_valSet] at hmf
  exact ⟨_, _, hAe, hBe, hmf⟩

theorem evalElem_invBijExpr {Γ : Ctx} {A B f : Expr}
    (hA : HasType.{u} Γ A .setType) (hB : HasType.{u} Γ B .setType)
    (hf : HasType.{u} Γ f (bijExpr A B)) {ρ : Env.{u}} (hρ : Sat Γ ρ)
    {SA SB : ZFSet.{u}} (hAe : eval ρ A = .elem (valSet SA))
    (hBe : eval ρ B = .elem (valSet SB)) :
    evalElem ρ (invBijExpr A B f) = invBij SA SB (evalElem ρ f) := by
  obtain ⟨SA', SB', hAe', hBe', hmf⟩ := mem_semBijSet_of_hasType_bijExpr hA hB hf hρ
  rw [hAe] at hAe'; simp only [SemVal.elem.injEq, valSet_inj] at hAe'; subst hAe'
  rw [hBe] at hBe'; simp only [SemVal.elem.injEq, valSet_inj] at hBe'; subst hBe'
  obtain ⟨_, hfInj, hfSurj⟩ := mem_semBijSet.mp hmf
  have hshA : ∀ y, eval (Env.cons y ρ) (shift 1 0 A) = .elem (valSet SA) := fun y ↦ by
    rw [eval_shift_one]; exact hAe
  have hshf : ∀ x y, eval (Env.cons x (Env.cons y ρ)) (shift 2 0 f) = eval ρ f := fun x y ↦
    eval_shift_add_eq 2 (Env.cons x (Env.cons y ρ)) ρ f (fun j ↦ by simp [Nat.add_comm])
  have hthe_eq : ∀ y ∈ SB,
      theVal (fun a ↦ bttMem a (eval (Env.cons y ρ) (shift 1 0 A)) ∧
        eval (Env.cons a (Env.cons y ρ)) (.eq (.app (shift 2 0 f) (.var 0)) (.var 1)) =
        .elem (valBool true)) = appVal (invBij SA SB (evalElem ρ f)) y := fun y hy ↦ by
    obtain ⟨x, hx, hfx⟩ := hfSurj y hy
    have huniq : theVal (fun a ↦ bttMem a (eval (Env.cons y ρ) (shift 1 0 A)) ∧
        eval (Env.cons a (Env.cons y ρ)) (.eq (.app (shift 2 0 f) (.var 0)) (.var 1)) =
        .elem (valBool true)) = x := by
      refine theVal_eq_of_unique
        ⟨by rw [hshA, bttMem_valSet]; exact hx, by
          simp only [eval_eq, evalElem_eq_toElem, eval_app, eval_var, hshf, SemVal.toElem_elem,
            Env.cons_zero, Env.cons_succ, SemVal.elem.injEq, valProp_eq_true]
          exact hfx⟩
        fun x' ⟨hx', hfx'⟩ ↦ ?_
      rw [hshA, bttMem_valSet] at hx'
      simp only [eval_eq, evalElem_eq_toElem, eval_app, eval_var, hshf, SemVal.toElem_elem,
        Env.cons_zero, Env.cons_succ, SemVal.elem.injEq, valProp_eq_true] at hfx'
      exact hfInj x' hx' x hx (hfx'.trans hfx.symm)
    rw [huniq, ← hfx, appVal_invBij_apply hmf hx]
  have hlam : evalElem ρ (invBijExpr A B f) =
      mkFunVal SB (fun y ↦ theVal (fun a ↦ bttMem a (eval (Env.cons y ρ) (shift 1 0 A)) ∧
        eval (Env.cons a (Env.cons y ρ)) (.eq (.app (shift 2 0 f) (.var 0)) (.var 1)) =
        .elem (valBool true))) := by
    simp only [invBijExpr, evalElem_eq_toElem, eval_lam, hBe, unSetVal_valSet, SemVal.toElem_elem]
    apply mkFunVal_congr; intro y _
    simp [eval_theE]
  rw [hlam]
  refine ext_semPiSet (mkFunVal_mem_semPiSet.mpr fun y hy ↦ ?_)
    (mem_semBijSet.mp (invBij_mem_semBijSet hmf)).1 fun y hy ↦ ?_
  · rw [hthe_eq y hy]
    exact appVal_mem_of_mem_semPiSet (mem_semBijSet.mp (invBij_mem_semBijSet hmf)).1 hy
  · rw [appVal_mkFunVal hy, hthe_eq y hy]

theorem hasType_invBijExpr {Γ : Ctx} {A B f : Expr}
    (hA : HasType.{u} Γ A .setType) (hB : HasType.{u} Γ B .setType)
    (hf : HasType.{u} Γ f (bijExpr A B)) :
    HasType.{u} Γ (invBijExpr A B f) (bijExpr B A) := by
  have hctxB := wfCtx_cons_decl (Or.inl hB)
  have hA1 : HasType.{u} (.decl B :: Γ) (shift 1 0 A) .setType := by
    simpa using hasType_weaken_decl hctxB hA
  have hB1 : HasType.{u} (.decl B :: Γ) (shift 1 0 B) .setType := by
    simpa using hasType_weaken_decl hctxB hB
  have hctxBA := wfCtx_cons_decl (Or.inl hA1)
  have hA2 : HasType.{u} (.decl (shift 1 0 A) :: .decl B :: Γ) (shift 2 0 A) .setType := by
    simpa [shift_add_zero] using hasType_weaken_decl hctxBA hA1
  have hB2 : HasType.{u} (.decl (shift 1 0 A) :: .decl B :: Γ) (shift 2 0 B) .setType := by
    simpa [shift_add_zero] using hasType_weaken_decl hctxBA hB1
  have hB2' : HasType.{u} (.decl (shift 2 0 A) :: .decl (shift 1 0 A) :: .decl B :: Γ)
      (shift 1 0 (shift 2 0 B)) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hA2)) hB2
  have hfpi := hasType_of_bijExpr hA hB hf
  have hf2 : HasType.{u} (.decl (shift 1 0 A) :: .decl B :: Γ) (shift 2 0 f)
      (.pi (shift 2 0 A) (shift 1 0 (shift 2 0 B))) := by
    have h1 := hasType_weaken_decl hctxB hfpi
    have h2 := hasType_weaken_decl hctxBA h1
    have hsh : shift 2 0 (.pi A (shift 1 0 B)) = .pi (shift 2 0 A) (shift 1 0 (shift 2 0 B)) := by
      rw [shift_pi]; exact congrArg (Expr.pi _) (shift_shift_comm_le 2 1 0 0 B (Nat.zero_le 0))
    rw [shift_add_zero, shift_add_zero, hsh] at h2
    exact h2
  have hv0 : HasType.{u} (.decl (shift 1 0 A) :: .decl B :: Γ) (.var 0) (shift 2 0 A) :=
    hasType_var_of_lookupVar (i := 0) hctxBA (by simp [shift_add_zero])
  have hv1 : HasType.{u} (.decl (shift 1 0 A) :: .decl B :: Γ) (.var 1) (shift 2 0 B) :=
    hasType_var_of_lookupVar (i := 1) hctxBA (by simp [shift_add_zero])
  have hfx : HasType.{u} (.decl (shift 1 0 A) :: .decl B :: Γ)
      (.app (shift 2 0 f) (.var 0)) (shift 2 0 B) := by
    simpa [subst0_shift_one] using hasType_app hA2 hB2' hf2 hv0
  have heq_ty : HasType.{u} (.decl (shift 1 0 A) :: .decl B :: Γ)
      (.eq (.app (shift 2 0 f) (.var 0)) (.var 1)) .boolType :=
    hasType_eq hB2 hfx hv1
  have hthe : HasType.{u} (.decl B :: Γ)
      (.theE (shift 1 0 A) (.eq (.app (shift 2 0 f) (.var 0)) (.var 1))) (shift 1 0 A) := by
    refine hasType_theE hA1 heq_ty fun ρ hρ ↦ ?_
    obtain ⟨SA, SB, hAe, hBe, hmf⟩ := mem_semBijSet_of_hasType_bijExpr hA hB hf hρ.1
    obtain ⟨_, hfInj, hfSurj⟩ := mem_semBijSet.mp hmf
    have hy : ρ 0 ∈ SB := by have h0 := hρ.2; rw [hBe, bttMem_valSet] at h0; exact h0
    obtain ⟨x, hx, hfx'⟩ := hfSurj (ρ 0) hy
    have hshA : eval ρ (shift 1 0 A) = .elem (valSet SA) := by
      rw [eval_shift_one_eq_dropAt]; exact hAe
    have hshf : ∀ a, eval (Env.cons a ρ) (shift 2 0 f) = eval ρ.tail f := fun a ↦
      eval_shift_add_eq 2 (Env.cons a ρ) ρ.tail f (fun j ↦ by simp [Env.tail_at, Nat.add_comm])
    refine ⟨x, ⟨by rw [hshA, bttMem_valSet]; exact hx, ?_⟩, fun x' ⟨hx', hfx2⟩ ↦ ?_⟩
    · simp only [eval_eq, evalElem_eq_toElem, eval_app, eval_var, hshf, SemVal.toElem_elem,
      Env.cons_zero, Env.cons_succ, SemVal.elem.injEq, valProp_eq_true]
      exact hfx'
    · rw [hshA, bttMem_valSet] at hx'
      simp only [eval_eq, evalElem_eq_toElem, eval_app, eval_var, hshf, SemVal.toElem_elem,
        Env.cons_zero, Env.cons_succ, SemVal.elem.injEq, valProp_eq_true] at hfx2
      exact hfInj x' hx' x hx (hfx2.trans hfx'.symm)
  have hlam := hasType_lam hB hA1 hthe
  refine ⟨hA.1, hlam.2.1, (hasType_bijExpr hB hA).2.1, fun ρ hρ ↦ ?_⟩
  obtain ⟨SA, SB, hAe, hBe, hmf⟩ := mem_semBijSet_of_hasType_bijExpr hA hB hf hρ
  rw [eval_bijExpr hBe hAe, bttMem_valSet, evalElem_invBijExpr hA hB hf hρ hAe hBe]
  exact invBij_mem_semBijSet hmf

theorem evalElem_idBijExpr {ρ : Env.{u}} {A : Expr} {SA : ZFSet.{u}}
    (hAe : eval ρ A = .elem (valSet SA)) :
    evalElem ρ (idBijExpr A) = idBij SA := by
  have hlam : evalElem ρ (idBijExpr A) = mkFunVal SA (fun x ↦ x) := by
    simp only [idBijExpr, evalElem_eq_toElem, eval_lam, hAe, unSetVal_valSet, SemVal.toElem_elem]
    apply mkFunVal_congr; intro x _; simp [eval_var]
  rw [hlam]
  refine ext_semPiSet (mkFunVal_mem_semPiSet.mpr fun x hx ↦ hx)
    (mem_semBijSet.mp (idBij_mem_semBijSet SA)).1 fun x hx ↦ ?_
  rw [appVal_mkFunVal hx, appVal_idBij hx]

theorem hasType_idBijExpr {Γ : Ctx} {A : Expr} (hA : HasType.{u} Γ A .setType) :
    HasType.{u} Γ (idBijExpr A) (bijExpr A A) := by
  have hctxA := wfCtx_cons_decl (Or.inl hA)
  have hA1 : HasType.{u} (.decl A :: Γ) (shift 1 0 A) .setType := by
    simpa using hasType_weaken_decl hctxA hA
  have hlam := hasType_lam hA hA1 (hasType_var_zero (Or.inl hA))
  refine ⟨hA.1, hlam.2.1, (hasType_bijExpr hA hA).2.1, fun ρ hρ ↦ ?_⟩
  have hAe := eval_eq_valSet_of_bttMem_semSett (by simpa [eval_setType] using hA.2.2.2 ρ hρ)
  rw [eval_bijExpr hAe hAe, bttMem_valSet, evalElem_idBijExpr hAe]
  exact idBij_mem_semBijSet _

theorem eval_idSetPowExpr : ∀ (n : ℕ) {ρ : Env.{u}} {A A' : Expr},
    bttMem (evalElem ρ A) (eval ρ (setPow n)) →
    bttMem (evalElem ρ A') (eval ρ (setPow n)) →
    eval ρ (idSetPowExpr n A A') = .elem (valSet (idSetPowSem n (evalElem ρ A) (evalElem ρ A')))
  | 0, ρ, A, A', hA, hA' => by
    have hAe := eval_eq_valSet_of_bttMem_semSett (by simpa [eval_setType] using hA)
    have hAe' := eval_eq_valSet_of_bttMem_semSett (by simpa [eval_setType] using hA')
    rw [idSetPowExpr_zero, idSetPowSem_zero]
    exact eval_bijExpr hAe hAe'
  | n + 1, ρ, A, A', hA, hA' => by
    obtain ⟨SA, b, hab, hb⟩ := (bttMem_eval_setPow (n + 1) ρ (evalElem ρ A)).mp hA
    obtain ⟨SA', b', hab', hb'⟩ := (bttMem_eval_setPow (n + 1) ρ (evalElem ρ A')).mp hA'
    have hfstA : eval ρ (.fst A) = .elem (valSet SA) := by
      simp [eval_fst, hab, fstVal_valPair]
    have hfstA' : eval ρ (.fst A') = .elem (valSet SA') := by
      simp [eval_fst, hab', fstVal_valPair]
    have hsndA : bttMem (evalElem ρ (.snd A)) (eval ρ (setPow n)) := by
      rw [evalElem_snd, hab, sndVal_valPair]; exact hb
    have hsndA' : bttMem (evalElem ρ (.snd A')) (eval ρ (setPow n)) := by
      rw [evalElem_snd, hab', sndVal_valPair]; exact hb'
    have ih := eval_idSetPowExpr n hsndA hsndA'
    simp only [idSetPowExpr, eval_sigma, eval_bijExpr hfstA hfstA', hab, hab', fstVal_valPair,
      sndVal_valPair, unSetVal_valSet, eval_shift_one, ih, evalElem_snd, idSetPowSem_succ,
      semSigma_valSet]

theorem hasType_idSetPowExpr : ∀ (n : ℕ) {Γ : Ctx} {A A' : Expr},
    HasType.{u} Γ A (setPow n) → HasType.{u} Γ A' (setPow n) →
    HasType.{u} Γ (idSetPowExpr n A A') .setType
  | 0, _, _, _, hA, hA' => hasType_bijExpr hA hA'
  | n + 1, Γ, A, A', hA, hA' => by
    have hPn := isClass_setPow hA.1 n
    have hS := isClass_setType hA.1
    have hPns : IsClass.{u} (.decl .setType :: Γ) (shift 1 0 (setPow n)) :=
      isClass_weaken_decl (wfCtx_cons_decl (Or.inr hS)) hPn
    have hfstA : HasType.{u} Γ (.fst A) .setType := hasType_fst (Or.inr hS) (Or.inr hPns) hA
    have hfstA' : HasType.{u} Γ (.fst A') .setType := hasType_fst (Or.inr hS) (Or.inr hPns) hA'
    have hsub_sp : ∀ e, subst0 e (shift 1 0 (setPow n)) = setPow n := fun e ↦ subst0_shift_one e _
    have hsndA : HasType.{u} Γ (.snd A) (setPow n) := by
      have h := hasType_snd (Or.inr hS) (Or.inr hPns) hA
      rwa [hsub_sp] at h
    have hsndA' : HasType.{u} Γ (.snd A') (setPow n) := by
      have h := hasType_snd (Or.inr hS) (Or.inr hPns) hA'
      rwa [hsub_sp] at h
    have hbij := hasType_bijExpr hfstA hfstA'
    have hidn := hasType_idSetPowExpr n hsndA hsndA'
    have hidn1 : HasType.{u} (.decl (bijExpr (.fst A) (.fst A')) :: Γ)
        (shift 1 0 (idSetPowExpr n (.snd A) (.snd A'))) .setType := by
      simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hbij)) hidn
    exact hasType_sigma_set hbij hidn1 (isClassShape_bijExpr _ _)
      (by rw [isClassShape_shift]; exact isClassShape_idSetPowExpr n _ _)

theorem hasType_reflSetPowExpr : ∀ (n : ℕ) {Γ : Ctx} {A : Expr},
    HasType.{u} Γ A (setPow n) →
    HasType.{u} Γ (reflSetPowExpr n A) (idSetPowExpr n A A)
  | 0, _, _, hA => hasType_idBijExpr hA
  | n + 1, Γ, A, hA => by
    have hS := isClass_setType hA.1
    have hPns : IsClass.{u} (.decl .setType :: Γ) (shift 1 0 (setPow n)) :=
      isClass_weaken_decl (wfCtx_cons_decl (Or.inr hS)) (isClass_setPow hA.1 n)
    have hfstA : HasType.{u} Γ (.fst A) .setType := hasType_fst (Or.inr hS) (Or.inr hPns) hA
    have hsndA : HasType.{u} Γ (.snd A) (setPow n) := by
      have h := hasType_snd (Or.inr hS) (Or.inr hPns) hA
      rwa [subst0_shift_one] at h
    have hbij := hasType_bijExpr hfstA hfstA
    have hidn := hasType_idSetPowExpr n hsndA hsndA
    have hidn1 : HasType.{u} (.decl (bijExpr (.fst A) (.fst A)) :: Γ)
        (shift 1 0 (idSetPowExpr n (.snd A) (.snd A))) .setType := by
      simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hbij)) hidn
    exact hasType_pair (Or.inl hbij) (Or.inl hidn1) (hasType_idBijExpr hfstA)
      (by simpa [subst0_shift_one] using hasType_reflSetPowExpr n hsndA)

theorem isIdTree_ofSetPow_reflSetPowExpr : ∀ (n : ℕ) {ρ : Env.{u}} {A : Expr},
    bttMem (evalElem ρ A) (eval ρ (setPow n)) →
    IsIdTree (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A)
      (evalElem ρ (reflSetPowExpr n A)))
  | 0, ρ, A, hA => by
    have hAe := eval_eq_valSet_of_bttMem_semSett (by simpa [eval_setType] using hA)
    rw [reflSetPowExpr_zero, isoTree_ofSetPow_zero, evalElem_idBijExpr hAe]
    exact .sort _
  | n + 1, ρ, A, hA => by
    obtain ⟨SA, b, hab, hb⟩ := (bttMem_eval_setPow (n + 1) ρ (evalElem ρ A)).mp hA
    have hfstA : eval ρ (.fst A) = .elem (valSet SA) := by simp [eval_fst, hab, fstVal_valPair]
    have hsndA : bttMem (evalElem ρ (.snd A)) (eval ρ (setPow n)) := by
      rw [evalElem_snd, hab, sndVal_valPair]; exact hb
    have h1 : evalElem ρ (idBijExpr (.fst A)) = idBij SA := evalElem_idBijExpr hfstA
    have h2 : evalElem ρ (reflSetPowExpr (n + 1) A) =
        valPair (idBij SA) (evalElem ρ (reflSetPowExpr n (.snd A))) := by
      simp only [reflSetPowExpr, evalElem_eq_toElem, eval_pair, SemVal.toElem_elem]
      rw [← evalElem_eq_toElem, h1]
    simp only [h2, isoTree_ofSetPow_succ, hab, fstVal_valPair, sndVal_valPair, unSetVal_valSet]
    refine .pair (.sort SA) ?_
    have ih := isIdTree_ofSetPow_reflSetPowExpr n hsndA
    rwa [evalElem_snd, hab, sndVal_valPair] at ih

end BijectionAndSetPowExprs

section ProjectionPathsAndTransDef

/-- Extract variable index and projection path from a `.fst`/`.snd` chain over `.var k`. -/
@[expose] def extractProjPath : Expr → Option (ℕ × List Bool)
  | .var k => some (k, [])
  | .fst e => (extractProjPath e).map fun ⟨k, p⟩ ↦ (k, p ++ [false])
  | .snd e => (extractProjPath e).map fun ⟨k, p⟩ ↦ (k, p ++ [true])
  | _ => none

/-- Check whether `p` is a valid sort-extraction path into `setPow n`. -/
@[expose] def isValidSetPowPath : ℕ → List Bool → Bool
  | 0, [] => true
  | _ + 1, [false] => true
  | n + 1, true :: p => isValidSetPowPath n p
  | _, _ => false

theorem extractProjPath_applyProjPath (p : List Bool) (k : ℕ) :
    extractProjPath (applyProjPath p (.var k)) = some (k, p) := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p b ih =>
    rw [applyProjPath_append]
    cases b <;> simp [extractProjPath, ih]

theorem eq_applyProjPath_of_extractProjPath : ∀ {e : Expr} {k : ℕ} {p : List Bool},
    extractProjPath e = some (k, p) → e = applyProjPath p (.var k)
  | .var j, k, p, h => by
    simp only [extractProjPath, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | .fst e, k, p, h => by
    cases he : extractProjPath e with
    | none => simp [extractProjPath, he] at h
    | some kp =>
      simp only [extractProjPath, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [applyProjPath_append, applyProjPath, ← eq_applyProjPath_of_extractProjPath he]; rfl
  | .snd e, k, p, h => by
    cases he : extractProjPath e with
    | none => simp [extractProjPath, he] at h
    | some kp =>
      simp only [extractProjPath, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [applyProjPath_append, applyProjPath, ← eq_applyProjPath_of_extractProjPath he]; rfl
  | .setType, _, _, h | .boolType, _, _, h | .boolLit _, _, _, h | .sigma _ _, _, _, h
  | .pair _ _, _, _, h | .pi _ _, _, _, h | .lam _ _, _, _, h | .app _ _, _, _, h
  | .sub _ _, _, _, h | .eq _ _, _, _, h | .isoEq _ _ _, _, _, h | .forallE _ _, _, _, h
  | .existsE _ _, _, _, h | .notE _, _, _, h | .orE _ _, _, _, h | .andE _ _, _, _, h
  | .impE _ _, _, _, h | .iffE _ _, _, _, h | .theE _ _, _, _, h => by cases h

theorem isValidSetPowPath_of_walkClassType : ∀ (n : ℕ) (p : List Bool) (τ : Expr),
    walkClassType p (setPow n) = some τ → stripSub τ = .setType →
    isValidSetPowPath n p = true
  | 0, [], _, _, _ => rfl
  | 0, false :: _, _, hw, _ => by simp [setPow, walkClassType] at hw
  | 0, true :: _, _, hw, _ => by simp [setPow, walkClassType] at hw
  | _ + 1, [], _, hw, hst => by
    simp only [setPow, prodE, walkClassType, Option.some.injEq] at hw
    subst hw; simp [stripSub] at hst
  | _ + 1, [false], _, _, _ => rfl
  | _ + 1, false :: _ :: _, _, hw, _ => by simp [setPow, prodE, walkClassType] at hw
  | n + 1, true :: p, τ, hw, hst => by
    simp only [setPow, prodE, walkClassType, isClassShape, Bool.true_or, ↓reduceIte,
      shift_setPow] at hw
    exact isValidSetPowPath_of_walkClassType n p τ hw hst

theorem hasType_applyProjPath_setPow : ∀ (n : ℕ) (p : List Bool) {Γ : Ctx} {A A' f : Expr},
    isValidSetPowPath n p = true →
    HasType.{u} Γ A (setPow n) → HasType.{u} Γ A' (setPow n) →
    HasType.{u} Γ f (idSetPowExpr n A A') →
    HasType.{u} Γ (applyProjPath p A) .setType ∧
    HasType.{u} Γ (applyProjPath p A') .setType ∧
    HasType.{u} Γ (applyProjPath p f) (bijExpr (applyProjPath p A) (applyProjPath p A'))
  | 0, [], _, _, _, _, _, hA, hA', hf => ⟨hA, hA', hf⟩
  | 0, _ :: _, _, _, _, _, hp, _, _, _ => by cases hp
  | _ + 1, [], _, _, _, _, hp, _, _, _ => by cases hp
  | n + 1, [false], Γ, A, A', f, _, hA, hA', hf => by
    have hS := isClass_setType hA.1
    have hPns : IsClass.{u} (.decl .setType :: Γ) (shift 1 0 (setPow n)) :=
      isClass_weaken_decl (wfCtx_cons_decl (Or.inr hS)) (isClass_setPow hA.1 n)
    have hfstA := hasType_fst (Or.inr hS) (Or.inr hPns) hA
    have hfstA' := hasType_fst (Or.inr hS) (Or.inr hPns) hA'
    have hsndA : HasType.{u} Γ (.snd A) (setPow n) := by
      have h := hasType_snd (Or.inr hS) (Or.inr hPns) hA; rwa [subst0_shift_one] at h
    have hsndA' : HasType.{u} Γ (.snd A') (setPow n) := by
      have h := hasType_snd (Or.inr hS) (Or.inr hPns) hA'; rwa [subst0_shift_one] at h
    have hbij := hasType_bijExpr hfstA hfstA'
    have hidn1 : HasType.{u} (.decl (bijExpr (.fst A) (.fst A')) :: Γ)
        (shift 1 0 (idSetPowExpr n (.snd A) (.snd A'))) .setType := by
      simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hbij))
        (hasType_idSetPowExpr n hsndA hsndA')
    exact ⟨hfstA, hfstA', hasType_fst (Or.inl hbij) (Or.inl hidn1) hf⟩
  | _ + 1, false :: _ :: _, _, _, _, _, hp, _, _, _ => by cases hp
  | n + 1, true :: p, Γ, A, A', f, hp, hA, hA', hf => by
    have hS := isClass_setType hA.1
    have hPns : IsClass.{u} (.decl .setType :: Γ) (shift 1 0 (setPow n)) :=
      isClass_weaken_decl (wfCtx_cons_decl (Or.inr hS)) (isClass_setPow hA.1 n)
    have hfstA := hasType_fst (Or.inr hS) (Or.inr hPns) hA
    have hfstA' := hasType_fst (Or.inr hS) (Or.inr hPns) hA'
    have hsndA : HasType.{u} Γ (.snd A) (setPow n) := by
      have h := hasType_snd (Or.inr hS) (Or.inr hPns) hA; rwa [subst0_shift_one] at h
    have hsndA' : HasType.{u} Γ (.snd A') (setPow n) := by
      have h := hasType_snd (Or.inr hS) (Or.inr hPns) hA'; rwa [subst0_shift_one] at h
    have hbij := hasType_bijExpr hfstA hfstA'
    have hidn1 : HasType.{u} (.decl (bijExpr (.fst A) (.fst A')) :: Γ)
        (shift 1 0 (idSetPowExpr n (.snd A) (.snd A'))) .setType := by
      simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hbij))
        (hasType_idSetPowExpr n hsndA hsndA')
    have hsndf : HasType.{u} Γ (.snd f) (idSetPowExpr n (.snd A) (.snd A')) := by
      simpa [subst0_shift_one] using hasType_snd (Or.inl hbij) (Or.inl hidn1) hf
    exact hasType_applyProjPath_setPow n p hp hsndA hsndA' hsndf

/-- Simultaneous substitution of `A` for `var 1` (`α`) and `X` for `var 0` (`x`). -/
@[expose] def subst2 (e A X : Expr) : Expr :=
  psubst (fun | 0 => X | 1 => A | k + 2 => .var k) e

/-- Parallel-substitution characterization of `subst2`. -/
theorem subst2_eq_psubst (e A X : Expr) :
    subst2 e A X = psubst (fun | 0 => X | 1 => A | k + 2 => .var k) e := rfl

/-- Uncurry transformation `w̃[α, ⟨x, z⟩] := w[α, x, z]` (`main.tex:910, 917`). -/
@[expose] def uncurryExpr (w : Expr) : Expr :=
  psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1)) w

/-- Parallel-substitution characterization of `uncurryExpr`. -/
theorem uncurryExpr_eq_psubst (w : Expr) :
    uncurryExpr w =
      psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1)) w := rfl

theorem ctorSize_uncurryExpr (w : Expr) : ctorSize (uncurryExpr w) = ctorSize w :=
  ctorSize_psubst_of_zero (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) w

theorem subst2_shift_one (u A X : Expr) : subst2 (shift 1 0 u) A X = subst0 A u := by
  rw [subst2_eq_psubst, subst0_eq_psubst]
  rw [psubst_shift_one]
  congr 1; funext k; cases k <;> rfl

theorem subst2_applyProjPath_var1 (p : List Bool) (A X : Expr) :
    subst2 (applyProjPath p (.var 1)) A X = applyProjPath p A := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p b ih =>
    rw [applyProjPath_append, applyProjPath_append]
    cases b <;> simp [subst2] at ih ⊢

/-- **Syntactic Transport `Trans(Set^n, A, A', f, u, X, s)` (`main.tex:887-925`)**:
explicit BTT λ-expression transporting elements of `s[A, X]` to `s[A', Subst(f, u)(X)]`,
defined by well-founded recursion on `(ctorSize u + ctorSize s, ctorSize s)` (`main.tex:922-923`).
Context convention: `A, A', f, X` live in `Γ`; `u` lives in `Γ; α : Set^n`; `s` lives in
`Γ; α : Set^n; x : u[α]` (De Bruijn `0 = x`, `1 = α`). -/
@[expose] def transExpr (n : ℕ) (A A' f u X s : Expr) : Expr :=
  match hp : projHead s with
  | .sigma v w =>
    have hle := ctorSize_projHead_le s
    have hsz : ctorSize v + ctorSize w + 1 ≤ ctorSize s := by
      rw [hp] at hle; exact hle
    let Tv := transExpr n A A' f u X v
    let u' := Expr.sigma (shift 1 1 u) (shift 1 2 v)
    let w' := shift 1 2 (uncurryExpr w)
    let Tw := transExpr n (shift 1 0 A) (shift 1 0 A') (shift 1 0 f) u'
      (.pair (shift 1 0 X) (.fst (.var 0))) w'
    .lam (subst2 s A X) (.pair (.app (shift 1 0 Tv) (.fst (.var 0))) (.app Tw (.snd (.var 0))))
  | .pi v w =>
    have hle := ctorSize_projHead_le s
    have hsz : ctorSize v + ctorSize w + 1 ≤ ctorSize s := by
      rw [hp] at hle; exact hle
    let su := transExpr n A A' f .boolType (.boolLit true) (shift 1 0 u)
    let X' := Expr.app su X
    let Tv := transExpr n A A' f u X v
    let TvInv := invBijExpr (subst2 v A X) (subst2 v A' X') Tv
    let u' := Expr.sigma (shift 2 1 u) (shift 2 2 v)
    let w' := shift 2 2 (uncurryExpr w)
    let z := Expr.app (shift 2 0 TvInv) (.var 0)
    let Tw := transExpr n (shift 2 0 A) (shift 2 0 A') (shift 2 0 f) u'
      (.pair (shift 2 0 X) z) w'
    .lam (subst2 s A X)
      (.lam (shift 1 0 (subst2 v A' X'))
        (.app Tw (.app (.var 1) z)))
  | h =>
    match extractProjPath h with
    | some (1, p) =>
      if isValidSetPowPath n p then
        .lam (subst2 s A X) (.app (shift 1 0 (applyProjPath p f)) (.var 0))
      else
        .lam (subst2 s A X) (.var 0)
    | _ => .lam (subst2 s A X) (.var 0)
termination_by (ctorSize u + ctorSize s, ctorSize s)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · simp only [ctorSize_sigma, ctorSize_shift, ctorSize_uncurryExpr]
    by_cases heq : ctorSize v + ctorSize w + 1 = ctorSize s
    · have hsum : ctorSize u + ctorSize v + 1 + ctorSize w = ctorSize u + ctorSize s := by omega
      rw [hsum]; exact Prod.Lex.right _ (by omega)
    · exact Prod.Lex.left _ _ (by omega)
  · simp only [ctorSize_boolType, ctorSize_shift]
    exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · simp only [ctorSize_sigma, ctorSize_shift, ctorSize_uncurryExpr]
    by_cases heq : ctorSize v + ctorSize w + 1 = ctorSize s
    · have hsum : ctorSize u + ctorSize v + 1 + ctorSize w = ctorSize u + ctorSize s := by omega
      rw [hsum]; exact Prod.Lex.right _ (by omega)
    · exact Prod.Lex.left _ _ (by omega)

/-- **Syntactic Substitution `Subst(Set^n, A, A', f, s)` (`main.tex:897-898`)**:
defined directly in terms of `transExpr` with dummy `u = Bool`, `X = true`. -/
@[expose] def substExpr (n : ℕ) (A A' f s : Expr) : Expr :=
  transExpr n A A' f .boolType (.boolLit true) (shift 1 0 s)

/-- Characterization of `substExpr` in terms of `transExpr`. -/
theorem substExpr_eq_transExpr (n : ℕ) (A A' f s : Expr) :
    substExpr n A A' f s = transExpr n A A' f .boolType (.boolLit true) (shift 1 0 s) := rfl

/-- Unfolding step for `transExpr` by case on `projHead s`. -/
theorem transExpr_unfold (n : ℕ) (A A' f u X s : Expr) :
    transExpr n A A' f u X s =
      match projHead s with
      | .sigma v w =>
        let Tv := transExpr n A A' f u X v
        let u' := Expr.sigma (shift 1 1 u) (shift 1 2 v)
        let w' := shift 1 2 (uncurryExpr w)
        let Tw := transExpr n (shift 1 0 A) (shift 1 0 A') (shift 1 0 f) u'
          (.pair (shift 1 0 X) (.fst (.var 0))) w'
        .lam (subst2 s A X) (.pair (.app (shift 1 0 Tv) (.fst (.var 0))) (.app Tw (.snd (.var 0))))
      | .pi v w =>
        let su := transExpr n A A' f .boolType (.boolLit true) (shift 1 0 u)
        let X' := Expr.app su X
        let Tv := transExpr n A A' f u X v
        let TvInv := invBijExpr (subst2 v A X) (subst2 v A' X') Tv
        let u' := Expr.sigma (shift 2 1 u) (shift 2 2 v)
        let w' := shift 2 2 (uncurryExpr w)
        let z := Expr.app (shift 2 0 TvInv) (.var 0)
        let Tw := transExpr n (shift 2 0 A) (shift 2 0 A') (shift 2 0 f) u'
          (.pair (shift 2 0 X) z) w'
        .lam (subst2 s A X) (.lam (shift 1 0 (subst2 v A' X')) (.app Tw (.app (.var 1) z)))
      | h =>
        match extractProjPath h with
        | some (1, p) =>
          if isValidSetPowPath n p then
            .lam (subst2 s A X) (.app (shift 1 0 (applyProjPath p f)) (.var 0))
          else
            .lam (subst2 s A X) (.var 0)
        | _ => .lam (subst2 s A X) (.var 0) := by
  rw [transExpr]
  split <;> simp_all

end ProjectionPathsAndTransDef

section TransSupportLemmas

/-- Semantic `IsoTree` for `setPow n` built from a tuple of bijections `f ∈ idSetPowSem n A A'`. -/
theorem typeIso_ofSetPow_setPow : ∀ (n : ℕ) (θ : IsoEnv.{u}) (A A' f : ZFSet.{u}),
    bttMem A (eval θ.env₁ (setPow n)) → bttMem A' (eval θ.env₂ (setPow n)) →
    f ∈ idSetPowSem n A A' →
    TypeIso θ (setPow n) (IsoTree.ofSetPow n A A' f) ∧
    (IsoTree.ofSetPow n A A' f).val₁ = A ∧
    (IsoTree.ofSetPow n A A' f).val₂ = A'
  | 0, θ, A, A', f, hA, hA', hf => by
    obtain ⟨SA, rfl⟩ := (bttMem_eval_setPow 0 θ.env₁ A).mp hA
    obtain ⟨SA', rfl⟩ := (bttMem_eval_setPow 0 θ.env₂ A').mp hA'
    simp only [idSetPowSem_zero, unSetVal_valSet] at hf
    refine ⟨?_, by simp, by simp⟩
    rw [setPow_zero, typeIso_setType]
    exact ⟨SA, SA', f, by simp, hf⟩
  | n + 1, θ, A, A', f, hA, hA', hf => by
    obtain ⟨SA, b, rfl, hb⟩ := (bttMem_eval_setPow (n + 1) θ.env₁ A).mp hA
    obtain ⟨SA', b', rfl, hb'⟩ := (bttMem_eval_setPow (n + 1) θ.env₂ A').mp hA'
    simp only [idSetPowSem_succ, fstVal_valPair, sndVal_valPair, unSetVal_valSet] at hf
    obtain ⟨g, hg, r, hr, rfl⟩ := mem_semSigmaSet.mp hf
    obtain ⟨ihT, ih1, ih2⟩ := typeIso_ofSetPow_setPow n θ b b' r hb hb' hr
    simp only [setPow_succ, isoTree_ofSetPow_succ, fstVal_valPair, sndVal_valPair, unSetVal_valSet]
    refine ⟨?_, ?_, ?_⟩
    · rw [typeIso_sigma_of_isClassShape (by simp)]
      refine ⟨.sort SA SA' g, IsoTree.ofSetPow n b b' r, rfl, ?_, ?_⟩
      · rw [typeIso_setType]; exact ⟨SA, SA', g, rfl, hg⟩
      · rw [← shift_setPow 1 0 n, typeIso_shift_one]; exact ihT
    · simp [ih1]
    · simp [ih2]

/-- Following any valid `setPow n` sort path in `IsoTree.ofSetPow` extracts the corresponding
sort bijection `followPath p f`. -/
theorem followIsoTree_ofSetPow :
    ∀ (n : ℕ) (p : List Bool) (A A' f : ZFSet.{u}),
    isValidSetPowPath n p = true →
    ∃ S₁ S₂, followIsoTree p (IsoTree.ofSetPow n A A' f) = .sort S₁ S₂ (followPath p f)
  | 0, [], A, A', f, _ => ⟨unSetVal A, unSetVal A', by simp [IsoTree.ofSetPow, followIsoTree]⟩
  | 0, _ :: _, _, _, _, hp => by cases hp
  | _ + 1, [], _, _, _, hp => by cases hp
  | n + 1, [false], A, A', f, _ =>
    ⟨unSetVal (fstVal A), unSetVal (fstVal A'), by
      simp [followIsoTree, IsoTree.ofSetPow, IsoTree.fst]⟩
  | _ + 1, false :: _ :: _, _, _, _, hp => by cases hp
  | n + 1, true :: p, A, A', f, hp => by
    simpa [followIsoTree, IsoTree.ofSetPow, IsoTree.snd] using
      followIsoTree_ofSetPow n p (sndVal A) (sndVal A') (sndVal f) hp

theorem eval_shift_at_eq (d c : ℕ) {ρ₁ ρ₂ : Env.{u}} (e : Expr)
    (h : ∀ i, ρ₁ (if c ≤ i then i + d else i) = ρ₂ i) :
    eval ρ₁ (shift d c e) = eval ρ₂ e := by
  rw [shift_eq_psubst d c e,
    eval_psubst_of_isTuple (σ := fun i ↦ .var (if c ≤ i then i + d else i)) (fun _ ↦ trivial)]
  congr 1; funext i; simpa using h i

theorem evalTransport_shift_at_eq (d c : ℕ) {θ₁ θ₂ : IsoEnv.{u}} (s : Expr) (y : ZFSet.{u})
    (h : ∀ i, θ₁ (if c ≤ i then i + d else i) = θ₂ i) :
    evalTransport θ₁ (shift d c s) y = evalTransport θ₂ s y := by
  rw [shift_eq_psubst]
  refine evalTransport_psubst_of_isTuple_eq s y (fun _ ↦ trivial) ?_ ?_ (fun i ↦ by
    simpa using h i)
  · funext i; simpa [IsoEnv.env₁_at] using congrArg IsoTree.val₁ (h i).symm
  · funext i; simpa [IsoEnv.env₂_at] using congrArg IsoTree.val₂ (h i).symm

theorem subst0_shift_d_one (d : ℕ) (A u : Expr) :
    subst0 (shift d 0 A) (shift d 1 u) = shift d 0 (subst0 A u) := by
  rw [subst0_eq_psubst, subst0_eq_psubst]
  rw [shift_eq_psubst d 1 u, psubst_comp, shift_eq_psubst d 0 (psubst _ u), psubst_comp]
  congr 1; funext k; cases k with
  | zero => simp [shift_eq_psubst]
  | succ k =>
    have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have h2 : k + 1 + d = (k + d) + 1 := by omega
    simp [h1, h2]

theorem subst2_eq_subst0_lift (A X v : Expr) :
    subst0 X (psubst (liftSub (fun | 0 => A | k + 1 => .var k)) v) = subst2 v A X := by
  rw [subst0_eq_psubst, subst2_eq_psubst]
  rw [psubst_comp]
  congr 1; funext k; match k with
  | 0 => simp
  | 1 => simp [psubst_shift_one, psubst_var]
  | k + 2 => simp

theorem subst0_lift_shift_d_two (d : ℕ) (A v : Expr) :
    psubst (liftSub (fun | 0 => shift d 0 A | k + 1 => .var k)) (shift d 2 v) =
      shift d 1 (psubst (liftSub (fun | 0 => A | k + 1 => .var k)) v) := by
  rw [shift_eq_psubst d 2 v, psubst_comp, shift_eq_psubst d 1 (psubst _ v), psubst_comp]
  congr 1; funext k; match k with
  | 0 => simp
  | 1 =>
    simp only [psubst_var_apply, liftSub_succ, Nat.not_ofNat_le_one, ↓reduceIte]
    rw [shift_eq_psubst 1 0 (shift d 0 A), shift_eq_psubst 1 0 A, shift_eq_psubst d 0 A,
      psubst_comp, psubst_comp]
    congr 1; funext j
    have h1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    have h2 : j + d + 1 = j + 1 + d := by omega
    simp [h1, h2]
  | k + 2 =>
    have h2 : 2 ≤ k + 2 := by omega
    have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have h3 : k + 2 + d = (k + d + 1) + 1 := by omega
    have h4 : k + 1 + d = k + d + 1 := by omega
    simp [h2, h1, h3, h4]

/-- 2-variable `HasType` specialization for `subst2`. -/
theorem hasType_subst2 {Γ : Ctx} {σ τ A X e γ : Expr}
    (hσ : IsType.{u} Γ σ) (hτ : IsType.{u} (.decl σ :: Γ) τ)
    (hA : HasType.{u} Γ A σ) (hX : HasType.{u} Γ X (subst0 A τ))
    (he : HasType.{u} (.decl τ :: .decl σ :: Γ) e γ) :
    HasType.{u} Γ (subst2 e A X) (subst2 γ A X) := by
  have hX' : HasType.{u} Γ X (psubst (fun | 0 => A | k + 1 => .var (k + 0)) τ) := by
    have hteq : psubst (fun | 0 => A | k + 1 => .var (k + 0)) τ = subst0 A τ := by
      rw [subst0_eq_psubst]; congr 1
    rwa [hteq]
  have h := hasType_psubst2 (Δ := []) (d := 0) rfl hA.1 hσ hτ
    (by simpa [shift_zero] using hA) hX' he
  have hsub : ∀ t, subst2 t A X = psubst (fun | 0 => X | 1 => A | k + 2 => .var (k + 0)) t :=
    fun t ↦ by unfold subst2; congr 1
  rw [hsub e, hsub γ]; exact h

/-- 2-variable evaluation specialization for `subst2`. -/
theorem eval_subst2_of_wf {Γ : Ctx} {σ τ A X e : Expr}
    (hσ : IsType.{u} Γ σ) (hτ : IsType.{u} (.decl σ :: Γ) τ)
    (hA : HasType.{u} Γ A σ) (hX : HasType.{u} Γ X (subst0 A τ))
    (he : WfExpr.{u} (.decl τ :: .decl σ :: Γ) e) {ρ : Env.{u}} (hρ : Sat Γ ρ) :
    eval ρ (subst2 e A X) = eval (Env.cons (evalElem ρ X) (Env.cons (evalElem ρ A) ρ)) e := by
  have hX' : HasType.{u} Γ X (psubst (fun | 0 => A | k + 1 => .var (k + 0)) τ) := by
    have hteq : psubst (fun | 0 => A | k + 1 => .var (k + 0)) τ = subst0 A τ := by
      rw [subst0_eq_psubst]; congr 1
    rwa [hteq]
  have h := eval_psubst2_of_wf (Δ := []) (d := 0) rfl hA.1 hσ hτ
    (by simpa [shift_zero] using hA) hX' he hρ
  have hsub : subst2 e A X = psubst (fun | 0 => X | 1 => A | k + 2 => .var (k + 0)) e := by
    unfold subst2; congr 1
  rw [hsub]
  convert h using 2
  funext k; cases k with | zero => rfl | succ k => cases k <;> simp

theorem hasType_sigma_set_or_unsat {Γ : Ctx} {s t : Expr}
    (hs : HasType.{u} Γ s .setType) (ht : HasType.{u} (.decl s :: Γ) t .setType)
    (h : (isClassShape s = false ∧ isClassShape t = false) ∨ (∀ ρ : Env.{u}, ¬ Sat Γ ρ)) :
    HasType.{u} Γ (.sigma s t) .setType := by
  rcases h with ⟨hns, hnt⟩ | hunsat
  · exact hasType_sigma_set hs ht hns hnt
  · exact ⟨hs.1, wfExpr_sigma (Or.inl hs) (Or.inl ht), wfExpr_setType hs.1,
      fun ρ hρ ↦ False.elim (hunsat ρ hρ)⟩

theorem hasType_uncurryExpr {Γ : Ctx} {u v w : Expr}
    (hu : HasType.{u} Γ u .setType) (hv : HasType.{u} (.decl u :: Γ) v .setType)
    (huv : HasType.{u} Γ (.sigma u v) .setType)
    (hw : HasType.{u} (.decl v :: .decl u :: Γ) w .setType) :
    HasType.{u} (.decl (.sigma u v) :: Γ) (uncurryExpr w) .setType := by
  have hctx := wfCtx_cons_decl (Or.inl huv)
  have hv0 : HasType.{u} (.decl (.sigma u v) :: Γ) (.var 0)
      (.sigma (shift 1 0 u) (shift 1 1 v)) := by
    simpa using hasType_var_zero (Or.inl huv)
  have hu1 : HasType.{u} (.decl (.sigma u v) :: Γ) (shift 1 0 u) .setType := by
    simpa using hasType_weaken_decl hctx hu
  have hv1 : HasType.{u} (.decl (shift 1 0 u) :: .decl (.sigma u v) :: Γ)
      (shift 1 1 v) .setType := by
    simpa using
      hasType_weaken_mid_decl (Δ := [.decl u]) hctx hv
  have hfst : HasType.{u} (.decl (.sigma u v) :: Γ) (.fst (.var 0)) (shift 1 0 u) :=
    hasType_fst (Or.inl hu1) (Or.inl hv1) hv0
  have hsnd : HasType.{u} (.decl (.sigma u v) :: Γ) (.snd (.var 0))
      (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) v) := by
    have h := hasType_snd (Or.inl hu1) (Or.inl hv1) hv0
    have hteq : subst0 (.fst (.var 0)) (shift 1 1 v) =
        psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) v := by
      rw [subst0_shift_at_one]; congr 1
    rwa [hteq] at h
  have h := hasType_psubst2 (Δ := [.decl (.sigma u v)]) (d := 1) rfl hctx
    (Or.inl hu) (Or.inl hv) hfst hsnd hw
  have hsub : uncurryExpr w =
      psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1)) w := rfl
  rw [hsub]; exact h

theorem evalTransport_shift_d_two_uncurry (d : ℕ) {θ₁ θ₂ : IsoEnv.{u}}
    {x₁ x₂ z₁ z₂ : ZFSet.{u}} {t_f : IsoTree.{u}} (w : Expr) (y : ZFSet.{u})
    (hθ : ∀ j, θ₁ (j + d) = θ₂ j) :
    evalTransport (IsoEnv.cons (.fixed (valPair x₁ z₁) (valPair x₂ z₂)) (IsoEnv.cons t_f θ₁))
      (shift d 2 (uncurryExpr w)) y =
    evalTransport (IsoEnv.cons (.fixed z₁ z₂) (IsoEnv.cons (.fixed x₁ x₂) (IsoEnv.cons t_f θ₂)))
      w y := by
  have hsh : shift d 2 (uncurryExpr w) =
      psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | 2 => .var 1
                  | k + 3 => .var (k + 2 + d)) w := by
    unfold uncurryExpr
    rw [shift_eq_psubst d 2, psubst_comp]
    congr 1; funext k; match k with
    | 0 | 1 | 2 => simp
    | k + 3 =>
      have h2 : 2 ≤ k + 2 := by omega
      simp [h2]
  rw [hsh]
  refine evalTransport_psubst_of_isTuple_eq w y
    (fun k ↦ by match k with | 0 | 1 | 2 | _ + 3 => trivial) ?_ ?_ ?_
  · funext k; match k with
    | 0 => simp [IsoEnv.env₁_at, sndVal_valPair]
    | 1 => simp [IsoEnv.env₁_at, fstVal_valPair]
    | 2 => simp [IsoEnv.env₁_at]
    | k + 3 =>
      simp only [IsoEnv.env₁_cons, isoTree_val₁_fixed, Env.cons_succ, evalElem_var]
      have hk : k + 2 + d = (k + d) + 2 := by omega
      rw [hk]; exact congrArg IsoTree.val₁ (hθ k).symm
  · funext k; match k with
    | 0 => simp [IsoEnv.env₂_at, sndVal_valPair]
    | 1 => simp [IsoEnv.env₂_at, fstVal_valPair]
    | 2 => simp [IsoEnv.env₂_at]
    | k + 3 =>
      simp only [IsoEnv.env₂_cons, isoTree_val₂_fixed, Env.cons_succ, evalElem_var]
      have hk : k + 2 + d = (k + d) + 2 := by omega
      rw [hk]; exact congrArg IsoTree.val₂ (hθ k).symm
  · intro k; match k with
    | 0 => simp [sndVal_valPair]
    | 1 => simp [fstVal_valPair]
    | 2 => simp
    | k + 3 =>
      simp only [isoProj_var, IsoEnv.cons_succ]
      have hk : k + 2 + d = (k + d) + 2 := by omega
      rw [hk]; exact hθ k

theorem hasType_bij_of_lam_transport {Γ Γs : Ctx} {S₁ S₂ body s : Expr}
    (hS₁ : HasType.{u} Γ S₁ .setType) (hS₂ : HasType.{u} Γ S₂ .setType)
    (hlam : WfExpr.{u} Γ (.lam S₁ body)) (hs : HasType.{u} Γs s .setType)
    (hsem : ∀ ρ : Env.{u}, Sat Γ ρ →
      ∃ θ : IsoEnv.{u}, CtxIso Γs θ ∧
        eval θ.env₁ s = eval ρ S₁ ∧ eval θ.env₂ s = eval ρ S₂ ∧
        ∀ y, bttMem y (eval ρ S₁) → evalElem (Env.cons y ρ) body = evalTransport θ s y) :
    HasType.{u} Γ (.lam S₁ body) (bijExpr S₁ S₂) := by
  refine ⟨hS₁.1, hlam, (hasType_bijExpr hS₁ hS₂).2.1, fun ρ hρ ↦ ?_⟩
  obtain ⟨θ, hθ, he1, he2, hbody⟩ := hsem ρ hρ
  have hS₁m : bttMem (evalElem ρ S₁) semSett := by simpa [eval_setType] using hS₁.2.2.2 ρ hρ
  have hS₂m : bttMem (evalElem ρ S₂) semSett := by simpa [eval_setType] using hS₂.2.2.2 ρ hρ
  have hS₁e := eval_eq_valSet_of_bttMem_semSett hS₁m
  have hS₂e := eval_eq_valSet_of_bttMem_semSett hS₂m
  set A₁ := unSetVal (evalElem ρ S₁)
  set A₂ := unSetVal (evalElem ρ S₂)
  rw [eval_bijExpr hS₁e hS₂e, bttMem_valSet, mem_semBijSet]
  have hlam_ev : evalElem ρ (.lam S₁ body) =
      mkFunVal A₁ (fun y ↦ evalElem (Env.cons y ρ) body) := by
    simp [evalElem_eq_toElem, eval_lam, A₁]
  rw [hlam_ev]
  have gs := hasType_setType_goodSet hs
  have hP := wfCtx_ctxParam hs.1
  have hθs := hP.symm θ hθ
  have hmem : ∀ y ∈ A₁, evalElem (Env.cons y ρ) body ∈ A₂ := fun y hy ↦ by
    have hy1 : bttMem y (eval ρ S₁) := by rw [hS₁e, bttMem_valSet]; exact hy
    rw [hbody y hy1]
    have hm := gs.mapMem θ hθ y (he1.symm ▸ hy1)
    rw [he2, hS₂e, bttMem_valSet] at hm; exact hm
  refine ⟨mkFunVal_mem_semPiSet.mpr hmem, fun y₁ hy₁ y₂ hy₂ hEq ↦ ?_, fun y' hy' ↦ ?_⟩
  · rw [appVal_mkFunVal hy₁, appVal_mkFunVal hy₂] at hEq
    have hy₁' : bttMem y₁ (eval ρ S₁) := by rw [hS₁e, bttMem_valSet]; exact hy₁
    have hy₂' : bttMem y₂ (eval ρ S₁) := by rw [hS₁e, bttMem_valSet]; exact hy₂
    rw [hbody y₁ hy₁', hbody y₂ hy₂'] at hEq
    have hL₁ := gs.symmLeft θ hθ hθs y₁ (he1.symm ▸ hy₁')
    have hL₂ := gs.symmLeft θ hθ hθs y₂ (he1.symm ▸ hy₂')
    rw [← hL₁, ← hL₂, hEq]
  · have hy'2 : bttMem y' (eval θ.env₂ s) := by rw [he2, hS₂e, bttMem_valSet]; exact hy'
    have hym : bttMem (evalTransport θ.symm s y') (eval θ.env₁ s) := by
      simpa using gs.mapMem θ.symm hθs y' (by simpa using hy'2)
    have hy1 : evalTransport θ.symm s y' ∈ A₁ := by rw [he1, hS₁e, bttMem_valSet] at hym; exact hym
    refine ⟨evalTransport θ.symm s y', hy1, ?_⟩
    rw [appVal_mkFunVal hy1, hbody _ (he1 ▸ hym)]
    exact gs.symmRight θ hθ hθs y' hy'2

theorem ctxIso_cons_id_set {Γ : Ctx} {S : Expr} (hS : HasType.{u} Γ S .setType)
    {ρ : Env.{u}} {y : ZFSet.{u}} {θ_id : IsoEnv.{u}}
    (hρ : Sat Γ ρ) (hy : bttMem y (eval ρ S))
    (hθ_id : CtxIso Γ θ_id) (he1 : θ_id.env₁ = ρ) (he2 : θ_id.env₂ = ρ)
    (hid : ∀ k, IsIdTree (θ_id k)) :
    CtxIso (.decl S :: Γ) (IsoEnv.cons (.fixed y y) θ_id) := by
  have hns := isClassShape_false_of_bttMem_setType (hS.2.2.2 ρ hρ)
  refine ctxIso_cons hθ_id ((typeIso_of_not_isClassShape hns).mpr
    ⟨y, y, rfl, he1.symm ▸ hy, he2.symm ▸ hy, ?_⟩)
  exact ((hasType_setType_goodSet hS).idEq θ_id hθ_id hid y (he1.symm ▸ hy)).symm

theorem isClassShape_false_of_hasType_setType {Γ : Ctx} {s : Expr}
    (hs : HasType.{u} Γ s .setType) (hsat : ∃ ρ : Env.{u}, Sat Γ ρ) :
    isClassShape s = false := by
  obtain ⟨ρ, hρ⟩ := hsat
  exact isClassShape_false_of_bttMem_setType (hs.2.2.2 ρ hρ)

theorem hasType_projHead_subterms {Γ : Ctx} {s v w : Expr}
    (hs : HasType.{u} Γ s .setType) (hph : projHead s = .sigma v w ∨ projHead s = .pi v w) :
    HasType.{u} Γ v .setType ∧ HasType.{u} (.decl v :: Γ) w .setType := by
  obtain ⟨k, hk⟩ := hs.2.1
  have hsub := wfAt_projHead_subterms hk hph
  have sh := hasType_setType_setShape hs
  cases sh with
  | boolType hb => rcases hph with h | h <;> rw [hb] at h <;> cases h
  | @sortPath _ _ i p hp _ =>
    have hne := applyProjPath_var_ne_forms p i
    rcases hph with h | h <;> rw [hp] at h
    · exact absurd h (hne.2.2.2.1 v w)
    · exact absurd h (hne.2.2.2.2 v w)
  | @sigma _ _ v' w' h _ _ gv gw _ _ _ _ =>
    rcases hph with h' | h'
    · rw [h] at h'; rcases Expr.sigma.inj h' with ⟨rfl, rfl⟩
      have hv : HasType.{u} Γ v' .setType :=
        ⟨hs.1, ⟨k, hsub.1⟩, wfExpr_setType hs.1,
          fun ρ hρ ↦ by rw [eval_setType]; exact gv.isSet ρ hρ⟩
      exact ⟨hv, wfCtx_cons_decl (Or.inl hv), ⟨k, hsub.2⟩,
        wfExpr_setType (wfCtx_cons_decl (Or.inl hv)),
        fun ρ hρ ↦ by rw [eval_setType]; exact gw.isSet ρ hρ⟩
    · rw [h] at h'; cases h'
  | @pi _ _ v' w' h _ gv gw _ _ _ _ =>
    rcases hph with h' | h'
    · rw [h] at h'; cases h'
    · rw [h] at h'; rcases Expr.pi.inj h' with ⟨rfl, rfl⟩
      have hv : HasType.{u} Γ v' .setType :=
        ⟨hs.1, ⟨k, hsub.1⟩, wfExpr_setType hs.1,
          fun ρ hρ ↦ by rw [eval_setType]; exact gv.isSet ρ hρ⟩
      exact ⟨hv, wfCtx_cons_decl (Or.inl hv), ⟨k, hsub.2⟩,
        wfExpr_setType (wfCtx_cons_decl (Or.inl hv)),
        fun ρ hρ ↦ by rw [eval_setType]; exact gw.isSet ρ hρ⟩
  | emptyCtx hEmpty =>
    have hv : HasType.{u} Γ v .setType :=
      ⟨hs.1, ⟨k, hsub.1⟩, wfExpr_setType hs.1, fun ρ hρ ↦ False.elim (hEmpty ρ hρ)⟩
    exact ⟨hv, wfCtx_cons_decl (Or.inl hv), ⟨k, hsub.2⟩,
      wfExpr_setType (wfCtx_cons_decl (Or.inl hv)),
      fun ρ hρ ↦ False.elim (hEmpty ρ.tail hρ.1)⟩

end TransSupportLemmas

end

end Papers.arxiv_2104_08958
