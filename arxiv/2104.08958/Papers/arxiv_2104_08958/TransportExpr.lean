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

public import Papers.arxiv_2104_08958.BijectionExpr

/-!
# Section 4.1: Soundness of `Trans` and `Subst`

Proves the typing and exact semantic agreement theorems for syntactic Bourbaki transport
`transExpr` (`Trans`) and substitution `substExpr` (`Subst`) from Section 4.1 of McAllester (2021)
(`main.tex:887-934`):

## Main results

- `hasType_transExpr_gen`: generalized soundness and semantic agreement of `transExpr` for an
  arbitrary target element `X'` semantically equal to `Subst(f, u)(X)`, proved by well-founded
  induction on `(ctorSize u + ctorSize s, ctorSize s)`.
- `hasType_substExpr_and_eval` (`main.tex:932`):
  `Γ ⊨ Subst(Set^n, A, A', f, s) : Bi[s[A], s[A']]` and pointwise agreement with `evalTransport`.
- `hasType_transExpr_and_eval` (Equation `eq:transport`, `main.tex:929`):
  `Γ ⊨ Trans(Set^n, A, A', f, u, X, s) : Bi[s[A, X], s[A', Subst(Set^n, A, A', f, u)(X)]]` and
  pointwise agreement with `evalTransport`.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Section 4.1.
-/

namespace Papers.arxiv_2104_08958

public section

universe u

section TransSoundnessHelpers

/-- Evaluation of `liftSub (0 ↦ X, 1 ↦ A, k+2 ↦ var k)` applied to a well-formed expression in
`.decl γ :: .decl τ :: .decl σ :: Γ`. -/
theorem eval_subst2_lift_of_wf {Γ : Ctx} {σ τ γ A X e : Expr}
    (hσ : IsType.{u} Γ σ) (hτ : IsType.{u} (.decl σ :: Γ) τ)
    (hγ : IsType.{u} (.decl τ :: .decl σ :: Γ) γ)
    (hA : HasType.{u} Γ A σ) (hX : HasType.{u} Γ X (subst0 A τ))
    (he : WfExpr.{u} (.decl γ :: .decl τ :: .decl σ :: Γ) e)
    {ρ : Env.{u}} (hρ : Sat Γ ρ) {z : ZFSet.{u}} (hz : bttMem z (eval ρ (subst2 γ A X))) :
    eval (Env.cons z ρ) (psubst (liftSub (fun | 0 => X | 1 => A | k + 2 => .var k)) e) =
      eval (Env.cons z (Env.cons (evalElem ρ X) (Env.cons (evalElem ρ A) ρ))) e := by
  have hcomp : psubst (liftSub (fun | 0 => X | 1 => A | k + 2 => .var k)) e =
      psubst (substAt 1 X) (psubst (substAt 2 A) e) := by
    rw [psubst_comp]
    congr 1; funext k; match k with
    | 0 => simp [substAt_at]
    | 1 => simp [substAt_at]
    | 2 =>
      simp only [liftSub_succ, substAt_at, Nat.not_lt_of_ge (le_refl 2), ↓reduceIte]
      rw [shift_eq_psubst 2 0 A, shift_eq_psubst 1 0 A, psubst_comp]
      apply congrArg (fun f ↦ psubst f A); funext j
      have h1 : ¬ (j + 2 < 1) := by omega
      have h2 : j + 2 ≠ 1 := by omega
      have h3 : j + 2 - 1 = j + 1 := by omega
      simp [substAt_at, h1, h2, h3]
    | k + 3 =>
      have h1 : ¬ (k + 3 < 2) := by omega
      have h2 : k + 3 ≠ 2 := by omega
      have h3 : k + 3 - 1 = k + 2 := by omega
      have h4 : ¬ (k + 2 < 1) := by omega
      have h5 : k + 2 ≠ 1 := by omega
      have h6 : k + 2 - 1 = k + 1 := by omega
      simp [substAt_at, h1, h2, h3, h4, h5, h6]
  rw [hcomp]
  have hτA : IsType.{u} Γ (subst0 A τ) := isType_subst0 hσ hA hτ
  have he₁ : WfExpr.{u} (.decl (psubst (substAt 1 A) γ) :: .decl (subst0 A τ) :: Γ)
      (psubst (substAt 2 A) e) := by
    simpa [psubst_substAt_zero] using
      wfExpr_substAt (Δ := [.decl γ, .decl τ]) hσ hA he
  have hγA : IsType.{u} (.decl (subst0 A τ) :: Γ) (psubst (substAt 1 A) γ) := by
    simpa [psubst_substAt_zero] using
      isType_substAt (Δ := [.decl τ]) hσ hA hγ
  have hsub2_eq : subst0 X (psubst (substAt 1 A) γ) = subst2 γ A X := by
    rw [subst0_eq_psubst, subst2_eq_psubst]; rw [psubst_comp]
    congr 1; funext k; match k with
    | 0 => simp [substAt_at]
    | 1 => simp [substAt_at, psubst_shift_one, psubst_var]
    | k + 2 =>
      have h1 : ¬ (k + 2 < 1) := by omega
      have h2 : k + 2 ≠ 1 := by omega
      have h3 : k + 2 - 1 = k + 1 := by omega
      simp [substAt_at, h1, h2, h3]
  have hsat₁ : Sat (.decl (subst0 X (psubst (substAt 1 A) γ)) :: Γ) (Env.cons z ρ) :=
    sat_cons_decl.mpr ⟨hρ, hsub2_eq.symm ▸ hz⟩
  have hev₁ := eval_substAt_of_wf (Δ := [.decl (psubst (substAt 1 A) γ)]) (ρ := Env.cons z ρ)
    hτA hX he₁ (by simpa [psubst_substAt_zero, List.cons_append, List.nil_append] using hsat₁)
  simp only [numVars_cons_decl, numVars_nil] at hev₁
  rw [hev₁]
  have hsat₂ : Sat (.decl (psubst (substAt 1 A) γ) :: .decl (subst0 A τ) :: Γ)
      (Env.cons z (Env.cons (evalElem ρ X) ρ)) := by
    refine sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, hX.2.2.2 ρ hρ⟩, ?_⟩
    rw [← eval_subst0_of_wf hτA hX (by rcases hγA with h | h <;> exact h.2.1) hρ, hsub2_eq]
    exact hz
  have hev₂ := eval_substAt_of_wf (Δ := [.decl γ, .decl τ])
    (ρ := Env.cons z (Env.cons (evalElem ρ X) ρ)) hσ hA he
    (by simpa [psubst_substAt_zero, List.cons_append, List.nil_append] using hsat₂)
  simp only [numVars_cons_decl, numVars_nil] at hev₂
  have hins₁ : Env.insertAt 1 (evalElem (fun j ↦ Env.cons z ρ (1 + j)) X) (Env.cons z ρ) =
      Env.cons z (Env.cons (evalElem ρ X) ρ) := by
    funext k; match k with
    | 0 => simp [Env.insertAt_at]
    | 1 =>
      simp only [Env.insertAt_at, lt_irrefl, ↓reduceIte, Env.cons_succ, Env.cons_zero]
      congr 1; funext j; rw [Nat.add_comm]; rfl
    | k + 2 =>
      have h1 : ¬ (k + 2 < 1) := by omega
      have h2 : k + 2 ≠ 1 := by omega
      simp [Env.insertAt_at, h1, h2]
  rw [hins₁, hev₂]
  congr 1; funext k; match k with
  | 0 => simp [Env.insertAt_at]
  | 1 => simp [Env.insertAt_at]
  | 2 =>
    simp only [Env.insertAt_at, lt_irrefl, ↓reduceIte, Env.cons_succ, Env.cons_zero]
    congr 1; funext j; rw [Nat.add_comm]; rfl
  | k + 3 =>
    have h1 : ¬ (k + 3 < 2) := by omega
    have h2 : k + 3 ≠ 2 := by omega
    simp [Env.insertAt_at, h1, h2]

/-- Evaluation of `subst2 (shift d 2 (uncurryExpr w)) (shift d 0 A) (.pair (shift d 0 X) z)` in
an extended context `Δ₀ ++ Γ` (`numVars Δ₀ = d`). -/
private theorem subst0_sigma_shift (d : ℕ) (A u v : Expr) :
    subst0 (shift d 0 A) (.sigma (shift d 1 u) (shift d 2 v)) =
      .sigma (shift d 0 (subst0 A u))
        (shift d 1 (psubst (liftSub (fun | 0 => A | k + 1 => .var k)) v)) := by
  change Expr.sigma (subst0 (shift d 0 A) (shift d 1 u))
    (psubst (liftSub (fun | 0 => shift d 0 A | k + 1 => .var k)) (shift d 2 v)) = _
  rw [subst0_shift_d_one]
  congr 1
  convert subst0_lift_shift_d_two d A v using 2
  · congr 1
  · congr 1

private theorem subst0_shift_d_lift (d : ℕ) (A X v : Expr) :
    subst0 (shift d 0 X) (shift d 1 (psubst (liftSub (fun | 0 => A | k + 1 => .var k)) v)) =
      shift d 0 (subst2 v A X) := by
  rw [subst0_shift_d_one]
  congr 1
  convert subst2_eq_subst0_lift A X v using 3
  funext k; cases k <;> rfl

private theorem eval_subst2_shift_uncurry {Δ₀ Γ : Ctx} {d n : ℕ} {A X u' w z : Expr}
    (_hd : numVars Δ₀ = d) (hA : HasType.{u} (Δ₀ ++ Γ) (shift d 0 A) (setPow n))
    (hu' : HasType.{u} (.decl (setPow n) :: (Δ₀ ++ Γ)) u' .setType)
    (hXp : HasType.{u} (Δ₀ ++ Γ) (.pair (shift d 0 X) z) (subst0 (shift d 0 A) u'))
    (hw' : WfExpr.{u} (.decl u' :: .decl (setPow n) :: (Δ₀ ++ Γ)) (shift d 2 (uncurryExpr w)))
    {ρ_d : Env.{u}} (hρ_d : Sat (Δ₀ ++ Γ) ρ_d) :
    let ρ : Env.{u} := fun j ↦ ρ_d (d + j)
    eval ρ_d (subst2 (shift d 2 (uncurryExpr w)) (shift d 0 A) (.pair (shift d 0 X) z)) =
      eval (Env.cons (evalElem ρ_d z) (Env.cons (evalElem ρ X) (Env.cons (evalElem ρ A) ρ))) w := by
  intro ρ
  have hPn := isClass_setPow hA.1 n
  have hsh : ∀ e : Expr, evalElem ρ_d (shift d 0 e) = evalElem ρ e := fun e ↦
    congrArg SemVal.toElem (eval_shift_add_eq d ρ_d ρ e fun _ ↦ rfl)
  rw [eval_subst2_of_wf (Or.inr hPn) (Or.inl hu') hA hXp hw' hρ_d]
  rw [eval_shift_at_eq d 2 (uncurryExpr w)
    (ρ₂ := Env.cons (valPair (evalElem ρ X) (evalElem ρ_d z)) (Env.cons (evalElem ρ A) ρ))
    (fun i ↦ by
      match i with
      | 0 =>
        simp only [Nat.not_le.mpr (by omega : 0 < 2), ↓reduceIte, Env.cons_zero, evalElem_eq_toElem,
          eval_pair, SemVal.toElem_elem]
        exact congrArg (fun a ↦ valPair a _) (hsh X)
      | 1 => exact hsh A
      | k + 2 =>
        have h2 : 2 ≤ k + 2 := by omega
        simp only [h2, ↓reduceIte, Env.cons_succ]
        rw [show k + 2 + d = (k + d) + 2 by omega, Env.cons_succ, Env.cons_succ, Nat.add_comm])]
  rw [uncurryExpr_eq_psubst]
  rw [eval_psubst_of_isTuple (fun k ↦ by match k with | 0 | 1 | _ + 2 => trivial)]
  congr 1; funext k; match k with
  | 0 => simp [sndVal_valPair]
  | 1 => simp [fstVal_valPair]
  | k + 2 => simp

/-- Helper: `isClassShape u = false ∧ isClassShape v = false` or `∀ ρ, ¬ Sat Γ ρ`. -/
private theorem not_isClassShape_uv_or_unsat {Γ : Ctx} {n : ℕ} {A u X v : Expr}
    (hA : HasType.{u} Γ A (setPow n)) (hu : HasType.{u} (.decl (setPow n) :: Γ) u .setType)
    (hX : HasType.{u} Γ X (subst0 A u))
    (hv : HasType.{u} (.decl u :: .decl (setPow n) :: Γ) v .setType) :
    (isClassShape u = false ∧ isClassShape v = false) ∨ (∀ ρ : Env.{u}, ¬ Sat Γ ρ) := by
  by_cases hsat : ∃ ρ : Env.{u}, Sat Γ ρ
  · left
    obtain ⟨ρ, hρ⟩ := hsat
    have hPn := isClass_setPow hA.1 n
    have hρA : Sat (.decl (setPow n) :: Γ) (Env.cons (evalElem ρ A) ρ) :=
      sat_cons_decl.mpr ⟨hρ, hA.2.2.2 ρ hρ⟩
    have hρX : Sat (.decl u :: .decl (setPow n) :: Γ)
        (Env.cons (evalElem ρ X) (Env.cons (evalElem ρ A) ρ)) :=
      sat_cons_decl.mpr ⟨hρA, by
        rw [← eval_subst0_of_wf (Or.inr hPn) hA hu.2.1 hρ]; exact hX.2.2.2 ρ hρ⟩
    exact ⟨isClassShape_false_of_hasType_setType hu ⟨_, hρA⟩,
      isClassShape_false_of_hasType_setType hv ⟨_, hρX⟩⟩
  · right; exact fun ρ hρ ↦ hsat ⟨ρ, hρ⟩

/-- Helper: `HasType (.decl u :: .decl (setPow n) :: Γ) (.sigma v w) .setType` when
`projHead s = .sigma v w`. -/
private theorem hasType_sigma_of_projHead {Γ : Ctx} {n : ℕ} {A u X s v w : Expr}
    (hA : HasType.{u} Γ A (setPow n)) (hu : HasType.{u} (.decl (setPow n) :: Γ) u .setType)
    (hX : HasType.{u} Γ X (subst0 A u))
    (hs : HasType.{u} (.decl u :: .decl (setPow n) :: Γ) s .setType)
    (hp : projHead s = .sigma v w)
    (hv : HasType.{u} (.decl u :: .decl (setPow n) :: Γ) v .setType)
    (hw : HasType.{u} (.decl v :: .decl u :: .decl (setPow n) :: Γ) w .setType) :
    HasType.{u} (.decl u :: .decl (setPow n) :: Γ) (.sigma v w) .setType := by
  refine hasType_sigma_set_or_unsat hv hw ?_
  by_cases hsat : ∃ ρ : Env.{u}, Sat Γ ρ
  · left
    obtain ⟨ρ, hρ⟩ := hsat
    have hPn := isClass_setPow hA.1 n
    have hρA : Sat (.decl (setPow n) :: Γ) (Env.cons (evalElem ρ A) ρ) :=
      sat_cons_decl.mpr ⟨hρ, hA.2.2.2 ρ hρ⟩
    have hρX : Sat (.decl u :: .decl (setPow n) :: Γ)
        (Env.cons (evalElem ρ X) (Env.cons (evalElem ρ A) ρ)) :=
      sat_cons_decl.mpr ⟨hρA, by
        rw [← eval_subst0_of_wf (Or.inr hPn) hA hu.2.1 hρ]; exact hX.2.2.2 ρ hρ⟩
    have sh := hasType_setType_setShape hs
    cases sh with
    | @sigma _ _ v' w' h hnv hnw _ _ _ _ _ _ =>
      rw [hp] at h; rcases Expr.sigma.inj h with ⟨rfl, rfl⟩; exact ⟨hnv, hnw⟩
    | emptyCtx hE => exact False.elim (hE _ hρX)
    | boolType h => rw [hp] at h; cases h
    | @sortPath _ _ i p h _ =>
      rw [hp] at h; exact False.elim ((applyProjPath_var_ne_forms p i).2.2.2.1 v w h.symm)
    | pi h _ _ _ _ _ _ _ => rw [hp] at h; cases h
  · right; intro ρ hρ; exact hsat ⟨ρ.tail.tail, hρ.1.1⟩

end TransSoundnessHelpers

section TransSoundness

/-- Core generalized soundness and semantic agreement of `transExpr` (`main.tex:887-929`),
parameterized by an arbitrary target element `X'` semantically equal to `Subst(f, u)(X)`.
Proved by well-founded induction on `(ctorSize u + ctorSize s, ctorSize s)`. -/
theorem hasType_transExpr_gen :
    ∀ (m : ℕ × ℕ) {Γ : Ctx} {n : ℕ} {A A' f u X X' s : Expr},
    m = (ctorSize u + ctorSize s, ctorSize s) →
    HasType.{u} Γ A (setPow n) →
    HasType.{u} Γ A' (setPow n) →
    HasType.{u} Γ f (idSetPowExpr n A A') →
    HasType.{u} (.decl (setPow n) :: Γ) u .setType →
    HasType.{u} Γ X (subst0 A u) →
    HasType.{u} Γ X' (subst0 A' u) →
    (∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
      CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
      evalElem ρ X' =
        evalTransport (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A')
          (evalElem ρ f)) θ_id) u (evalElem ρ X)) →
    HasType.{u} (.decl u :: .decl (setPow n) :: Γ) s .setType →
    HasType.{u} Γ (transExpr n A A' f u X s) (bijExpr (subst2 s A X) (subst2 s A' X')) ∧
    ∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
      CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
      ∀ y, bttMem y (eval ρ (subst2 s A X)) →
        appVal (evalElem ρ (transExpr n A A' f u X s)) y =
          evalTransport
            (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
              (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
                θ_id))
            s y := by
  intro m
  have hwf_lex : WellFounded (Prod.Lex (· < ·) (· < ·) : (ℕ × ℕ) → (ℕ × ℕ) → Prop) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  induction m using WellFounded.induction hwf_lex with
  | h m ih =>
    intro Γ n A A' f u X X' s hm hA hA' hf hu hX hX' hX'sem hs
    have hPn := isClass_setPow hA.1 n
    have hS₁ : HasType.{u} Γ (subst2 s A X) .setType :=
      hasType_subst2 (Or.inr hPn) (Or.inl hu) hA hX hs
    have hS₂ : HasType.{u} Γ (subst2 s A' X') .setType :=
      hasType_subst2 (Or.inr hPn) (Or.inl hu) hA' hX' hs
    have hctx₁ := wfCtx_cons_decl (Or.inl hS₁)
    have mkθ : ∀ {ρ : Env.{u}} (hρ : Sat Γ ρ) {θ_id : IsoEnv.{u}},
        CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
        let t_f := IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f)
        let θ := IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X')) (IsoEnv.cons t_f θ_id)
        CtxIso (.decl u :: .decl (setPow n) :: Γ) θ ∧
        eval θ.env₁ s = eval ρ (subst2 s A X) ∧
        eval θ.env₂ s = eval ρ (subst2 s A' X') ∧
        evalElem ρ f ∈ idSetPowSem n (evalElem ρ A) (evalElem ρ A') := by
      intro ρ hρ θ_id hθ_id he1 he2 hid
      have hfm : evalElem ρ f ∈ idSetPowSem n (evalElem ρ A) (evalElem ρ A') := by
        have hm := hf.2.2.2 ρ hρ
        rw [eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ), bttMem_valSet] at hm; exact hm
      obtain ⟨htf, htv1, htv2⟩ := typeIso_ofSetPow_setPow n θ_id (evalElem ρ A) (evalElem ρ A')
        (evalElem ρ f) (he1.symm ▸ hA.2.2.2 ρ hρ) (he2.symm ▸ hA'.2.2.2 ρ hρ) hfm
      have hθ1 := ctxIso_cons hθ_id htf
      have hnu : isClassShape u = false :=
        isClassShape_false_of_bttMem_setType (hu.2.2.2 (Env.cons (evalElem ρ A) ρ)
          (sat_cons_decl.mpr ⟨hρ, hA.2.2.2 ρ hρ⟩))
      have hX1 : bttMem (evalElem ρ X) (eval (Env.cons (evalElem ρ A) ρ) u) := by
        rw [← eval_subst0_of_wf (Or.inr hPn) hA hu.2.1 hρ]; exact hX.2.2.2 ρ hρ
      have hX2 : bttMem (evalElem ρ X') (eval (Env.cons (evalElem ρ A') ρ) u) := by
        rw [← eval_subst0_of_wf (Or.inr hPn) hA' hu.2.1 hρ]; exact hX'.2.2.2 ρ hρ
      have hθ : CtxIso (.decl u :: .decl (setPow n) :: Γ)
          (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
            (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
              θ_id)) := by
        refine ctxIso_cons hθ1 ((typeIso_of_not_isClassShape hnu).mpr
          ⟨evalElem ρ X, evalElem ρ X', rfl, ?_, ?_, hX'sem ρ hρ θ_id hθ_id he1 he2 hid⟩)
        · simpa [IsoEnv.env₁_cons, htv1, he1] using hX1
        · simpa [IsoEnv.env₂_cons, htv2, he2] using hX2
      have hs1 := eval_subst2_of_wf (Or.inr hPn) (Or.inl hu) hA hX hs.2.1 hρ
      have hs2 := eval_subst2_of_wf (Or.inr hPn) (Or.inl hu) hA' hX' hs.2.1 hρ
      refine ⟨hθ, ?_, ?_, hfm⟩
      · simpa [IsoEnv.env₁_cons, htv1, he1] using hs1.symm
      · simpa [IsoEnv.env₂_cons, htv2, he2] using hs2.symm
    have hfinish : ∀ body : Expr,
        WfExpr.{u} (.decl (subst2 s A X) :: Γ) body →
        (∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
          CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
          ∀ y, bttMem y (eval ρ (subst2 s A X)) →
            evalElem (Env.cons y ρ) body =
              evalTransport
                (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
                  (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
                    θ_id))
                s y) →
        HasType.{u} Γ (.lam (subst2 s A X) body) (bijExpr (subst2 s A X) (subst2 s A' X')) ∧
        ∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
          CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
          ∀ y, bttMem y (eval ρ (subst2 s A X)) →
            appVal (evalElem ρ (.lam (subst2 s A X) body)) y =
              evalTransport
                (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
                  (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
                    θ_id))
                s y := by
      intro body hbody_wf hbody
      have hbody_ty : HasType.{u} (.decl (subst2 s A X) :: Γ) body
          (shift 1 0 (subst2 s A' X')) := by
        refine ⟨hctx₁, hbody_wf, wfExpr_weaken_decl hctx₁ hS₂.2.1, fun ρ₁ hρ₁ ↦ ?_⟩
        obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hA.1).idIso ρ₁.tail hρ₁.1
        obtain ⟨hθ, hs1, hs2, _⟩ := mkθ hρ₁.1 hθ_id he1 he2 hid
        have hcons : Env.cons (ρ₁ 0) ρ₁.tail = ρ₁ := funext fun j ↦ by cases j <;> rfl
        have hval := hbody ρ₁.tail hρ₁.1 θ_id hθ_id he1 he2 hid (ρ₁ 0) hρ₁.2
        rw [hcons] at hval
        rw [hval, eval_shift_one_eq_dropAt]
        have ht : Env.dropAt 0 ρ₁ = ρ₁.tail := by funext j; simp [Env.dropAt_at, Env.tail_at]
        rw [ht, ← hs2]
        exact (hasType_setType_goodSet hs).mapMem _ hθ (ρ₁ 0) (hs1.symm ▸ hρ₁.2)
      have hlam_wf := (hasType_lam hS₁ (by simpa using hasType_weaken_decl hctx₁ hS₂)
        hbody_ty).2.1
      refine ⟨hasType_bij_of_lam_transport hS₁ hS₂ hlam_wf hs fun ρ hρ ↦ ?_,
        fun ρ hρ θ_id hθ_id he1 he2 hid y hy ↦ ?_⟩
      · obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hA.1).idIso ρ hρ
        obtain ⟨hθ, hs1, hs2, _⟩ := mkθ hρ hθ_id he1 he2 hid
        exact ⟨_, hθ, hs1, hs2, hbody ρ hρ θ_id hθ_id he1 he2 hid⟩
      · have hS₁m : bttMem (evalElem ρ (subst2 s A X)) semSett := by
          simpa [eval_setType] using hS₁.2.2.2 ρ hρ
        have hyu : y ∈ unSetVal (evalElem ρ (subst2 s A X)) :=
          (bttMem_iff_mem_unSetVal hS₁m y).mp hy
        rw [evalElem_lam, appVal_mkFunVal hyu]
        exact hbody ρ hρ θ_id hθ_id he1 he2 hid y hy
    rw [transExpr_unfold]
    split
    · -- Case 1: `projHead s = .sigma v w`
      rename_i v w hp
      have hle := ctorSize_projHead_le s
      have hsz : ctorSize v + ctorSize w + 1 ≤ ctorSize s := by
        rw [hp] at hle; simpa using hle
      obtain ⟨hv, hw⟩ := hasType_projHead_subterms hs (Or.inl hp)
      have hV₁ : HasType.{u} Γ (subst2 v A X) .setType :=
        hasType_subst2 (Or.inr hPn) (Or.inl hu) hA hX hv
      have hV₂ : HasType.{u} Γ (subst2 v A' X') .setType :=
        hasType_subst2 (Or.inr hPn) (Or.inl hu) hA' hX' hv
      -- IH on `Tv`
      have hTv_ih := ih (ctorSize u + ctorSize v, ctorSize v)
        (by rw [hm]; exact Prod.Lex.left _ _ (by omega))
        rfl hA hA' hf hu hX hX' hX'sem hv
      set Tv := transExpr n A A' f u X v
      -- Weakened data in `Γ₁ = .decl (subst2 s A X) :: Γ`
      have hPn₁ := isClass_setPow hctx₁ n
      have hA₁ : HasType.{u} (.decl (subst2 s A X) :: Γ) (shift 1 0 A) (setPow n) := by
        simpa [shift_setPow] using hasType_weaken_decl hctx₁ hA
      have hA'₁ : HasType.{u} (.decl (subst2 s A X) :: Γ) (shift 1 0 A') (setPow n) := by
        simpa [shift_setPow] using hasType_weaken_decl hctx₁ hA'
      have hf₁ : HasType.{u} (.decl (subst2 s A X) :: Γ) (shift 1 0 f)
          (idSetPowExpr n (shift 1 0 A) (shift 1 0 A')) := by
        simpa [shift_idSetPowExpr] using hasType_weaken_decl hctx₁ hf
      have hu₁ : HasType.{u} (.decl (setPow n) :: .decl (subst2 s A X) :: Γ) (shift 1 1 u)
          .setType := by
        simpa [shift_setPow] using
          hasType_weaken_mid_decl (Δ := [.decl (setPow n)]) hctx₁ hu
      have hv₁ : HasType.{u} (.decl (shift 1 1 u) :: .decl (setPow n) :: .decl (subst2 s A X) :: Γ)
          (shift 1 2 v) .setType := by
        simpa [shift_setPow] using
          hasType_weaken_mid_decl (Δ := [.decl u, .decl (setPow n)]) hctx₁ hv
      have huv_cls := not_isClassShape_uv_or_unsat hA hu hX hv
      have hu' : HasType.{u} (.decl (setPow n) :: .decl (subst2 s A X) :: Γ)
          (.sigma (shift 1 1 u) (shift 1 2 v)) .setType :=
        hasType_sigma_set_or_unsat hu₁ hv₁ (huv_cls.imp
          (fun ⟨h1, h2⟩ ↦ by rw [isClassShape_shift, isClassShape_shift]; exact ⟨h1, h2⟩)
          (fun huns ρ hρ ↦ huns ρ.tail.tail hρ.1.1))
      have huv : HasType.{u} (.decl (setPow n) :: Γ) (.sigma u v) .setType :=
        hasType_sigma_set_or_unsat hu hv (huv_cls.imp id (fun huns ρ hρ ↦ huns ρ.tail hρ.1))
      set u' := Expr.sigma (shift 1 1 u) (shift 1 2 v)
      set w' := shift 1 2 (uncurryExpr w)
      have hw' : HasType.{u} (.decl u' :: .decl (setPow n) :: .decl (subst2 s A X) :: Γ) w'
          .setType := by
        simpa [u', w', shift_setPow] using
          hasType_weaken_mid_decl (Δ := [.decl (.sigma u v), .decl (setPow n)]) hctx₁
            (hasType_uncurryExpr hu hv huv hw)
      -- Typing `.fst (.var 0)` and `.snd (.var 0)`
      have hvw_ty := hasType_sigma_of_projHead hA hu hX hs hp hv hw
      have hvw_sub : HasType.{u} Γ (subst2 (.sigma v w) A X) .setType :=
        hasType_subst2 (Or.inr hPn) (Or.inl hu) hA hX hvw_ty
      have hvar0_sig : HasType.{u} (.decl (subst2 s A X) :: Γ) (.var 0)
          (shift 1 0 (subst2 (.sigma v w) A X)) := by
        refine ⟨hctx₁, wfExpr_var hctx₁ rfl, wfExpr_weaken_decl hctx₁ hvw_sub.2.1, fun ρ hρ ↦ ?_⟩
        rw [eval_shift_one_eq_dropAt]
        have ht : Env.dropAt 0 ρ = ρ.tail := by funext j; simp [Env.dropAt_at, Env.tail_at]
        rw [ht]
        have hs_ev := eval_subst2_of_wf (Or.inr hPn) (Or.inl hu) hA hX hs.2.1 hρ.1
        have hvw_ev := eval_subst2_of_wf (Or.inr hPn) (Or.inl hu) hA hX hvw_ty.2.1 hρ.1
        have hS₁m : bttMem (evalElem ρ.tail (subst2 s A X)) semSett := by
          simpa [eval_setType] using hS₁.2.2.2 ρ.tail hρ.1
        have hvm : bttMem (evalElem ρ.tail (subst2 (.sigma v w) A X)) semSett := by
          simpa [eval_setType] using hvw_sub.2.2.2 ρ.tail hρ.1
        have hyu' : ρ 0 ∈ unSetVal (evalElem (Env.cons (evalElem ρ.tail X)
            (Env.cons (evalElem ρ.tail A) ρ.tail)) (.sigma v w)) := by
          rw [← hp]
          exact mem_unSetVal_projHead _ s (by
            simpa [evalElem_eq_toElem, hs_ev] using (bttMem_iff_mem_unSetVal hS₁m (ρ 0)).mp hρ.2)
        have hmem := (bttMem_iff_mem_unSetVal hvm (ρ 0)).mpr
          (by simpa [evalElem_eq_toElem, hvw_ev] using hyu')
        simpa using hmem
      have hvw_wf := (wf_iff_wfStep (.expr _ (shift 1 0 (subst2 (.sigma v w) A X)))).mp
        (wfExpr_weaken_decl hctx₁ hvw_sub.2.1)
      have hvw_eq : shift 1 0 (subst2 (.sigma v w) A X) =
          .sigma (shift 1 0 (subst2 v A X))
            (shift 1 1 (psubst (liftSub (fun | 0 => X | 1 => A | k + 2 => .var k)) w)) := rfl
      rw [hvw_eq] at hvw_wf hvar0_sig
      have hfst0 : HasType.{u} (.decl (subst2 s A X) :: Γ) (.fst (.var 0))
          (shift 1 0 (subst2 v A X)) := hasType_fst hvw_wf.1 hvw_wf.2 hvar0_sig
      have hsnd0_raw := hasType_snd hvw_wf.1 hvw_wf.2 hvar0_sig
      -- Pair terms `X_pair` and `X_pair'`
      have hX₁ := hasType_weaken_decl hctx₁ hX
      have hX'₁ := hasType_weaken_decl hctx₁ hX'
      have hTv₁ : HasType.{u} (.decl (subst2 s A X) :: Γ) (shift 1 0 Tv)
          (bijExpr (shift 1 0 (subst2 v A X)) (shift 1 0 (subst2 v A' X'))) := by
        simpa [shift_bijExpr] using hasType_weaken_decl hctx₁ hTv_ih.1
      have hV₁_1 : HasType.{u} (.decl (subst2 s A X) :: Γ) (shift 1 0 (subst2 v A X)) .setType := by
        simpa using hasType_weaken_decl hctx₁ hV₁
      have hV₂_1 : HasType.{u} (.decl (subst2 s A X) :: Γ)
          (shift 1 0 (subst2 v A' X')) .setType := by
        simpa using hasType_weaken_decl hctx₁ hV₂
      have hV₂_1' : HasType.{u} (.decl (shift 1 0 (subst2 v A X)) :: .decl (subst2 s A X) :: Γ)
          (shift 1 0 (shift 1 0 (subst2 v A' X'))) .setType := by
        simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hV₁_1)) hV₂_1
      have hTvfst : HasType.{u} (.decl (subst2 s A X) :: Γ) (.app (shift 1 0 Tv) (.fst (.var 0)))
          (shift 1 0 (subst2 v A' X')) := by
        simpa [subst0_shift_one] using
          hasType_app hV₁_1 hV₂_1' (hasType_of_bijExpr hV₁_1 hV₂_1 hTv₁) hfst0
      have hu'A_wf := (wf_iff_wfStep (.expr _ (subst0 (shift 1 0 A) u'))).mp
        (hasType_subst0 (Or.inr hPn₁) hA₁ hu').2.1
      have hu'A'_wf := (wf_iff_wfStep (.expr _ (subst0 (shift 1 0 A') u'))).mp
        (hasType_subst0 (Or.inr hPn₁) hA'₁ hu').2.1
      rw [show subst0 (shift 1 0 A) u' = _ from subst0_sigma_shift 1 A u v] at hu'A_wf
      rw [show subst0 (shift 1 0 A') u' = _ from subst0_sigma_shift 1 A' u v] at hu'A'_wf
      have hX_pair : HasType.{u} (.decl (subst2 s A X) :: Γ)
          (.pair (shift 1 0 X) (.fst (.var 0))) (subst0 (shift 1 0 A) u') := by
        rw [show subst0 (shift 1 0 A) u' = _ from subst0_sigma_shift 1 A u v]
        refine hasType_pair hu'A_wf.1 hu'A_wf.2 hX₁ ?_
        rw [subst0_shift_d_lift]; exact hfst0
      have hX_pair' : HasType.{u} (.decl (subst2 s A X) :: Γ)
          (.pair (shift 1 0 X') (.app (shift 1 0 Tv) (.fst (.var 0))))
          (subst0 (shift 1 0 A') u') := by
        rw [show subst0 (shift 1 0 A') u' = _ from subst0_sigma_shift 1 A' u v]
        refine hasType_pair hu'A'_wf.1 hu'A'_wf.2 hX'₁ ?_
        rw [subst0_shift_d_lift]; exact hTvfst
      have hX_pair'_sem : ∀ (ρ₁ : Env.{u}) (hρ₁ : Sat (.decl (subst2 s A X) :: Γ) ρ₁)
          (θ_id₁ : IsoEnv.{u}), CtxIso (.decl (subst2 s A X) :: Γ) θ_id₁ →
          θ_id₁.env₁ = ρ₁ → θ_id₁.env₂ = ρ₁ → (∀ k, IsIdTree (θ_id₁ k)) →
          evalElem ρ₁ (.pair (shift 1 0 X') (.app (shift 1 0 Tv) (.fst (.var 0)))) =
            evalTransport (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ₁ (shift 1 0 A))
              (evalElem ρ₁ (shift 1 0 A')) (evalElem ρ₁ (shift 1 0 f))) θ_id₁)
              u' (evalElem ρ₁ (.pair (shift 1 0 X) (.fst (.var 0)))) := by
        intro ρ₁ hρ₁ θ_id₁ hθ_id₁ he1₁ he2₁ hid₁
        let θ_id : IsoEnv.{u} := fun k ↦ θ_id₁ (k + 1)
        have hθ_id : CtxIso Γ θ_id := hθ_id₁.1
        have he1 : θ_id.env₁ = ρ₁.tail := funext fun k ↦ congrFun he1₁ (k + 1)
        have he2 : θ_id.env₂ = ρ₁.tail := funext fun k ↦ congrFun he2₁ (k + 1)
        have hid : ∀ k, IsIdTree (θ_id k) := fun k ↦ hid₁ (k + 1)
        have hsh : ∀ e : Expr, evalElem ρ₁ (shift 1 0 e) = evalElem ρ₁.tail e := fun e ↦ by
          rw [evalElem_eq_toElem, eval_shift_one_eq_dropAt]; rfl
        rw [evalTransport_sigma _ (projHead_sigma (shift 1 1 u) (shift 1 2 v))]
        simp only [evalElem_eq_toElem, eval_pair, eval_app, eval_fst, eval_var, SemVal.toElem_elem,
          fstVal_valPair, sndVal_valPair]
        simp only [← evalElem_eq_toElem]
        rw [hsh A, hsh A', hsh f, hsh X, hsh X', hsh Tv]
        set t_f := IsoTree.ofSetPow n (evalElem ρ₁.tail A)
          (evalElem ρ₁.tail A') (evalElem ρ₁.tail f)
        have hu_tr : evalTransport (IsoEnv.cons t_f θ_id₁) (shift 1 1 u) (evalElem ρ₁.tail X) =
            evalElem ρ₁.tail X' := by
          rw [evalTransport_shift_at_eq 1 1 u (evalElem ρ₁.tail X)
            (θ₂ := IsoEnv.cons t_f θ_id) (fun i ↦ by cases i <;> rfl)]
          exact (hX'sem ρ₁.tail hρ₁.1 θ_id hθ_id he1 he2 hid).symm
        rw [hu_tr]; congr 1
        have hfst_mem : bttMem (fstVal (ρ₁ 0)) (eval ρ₁.tail (subst2 v A X)) := by
          have hm := hfst0.2.2.2 ρ₁ hρ₁
          rw [eval_shift_one_eq_dropAt] at hm
          have ht : Env.dropAt 0 ρ₁ = ρ₁.tail := funext fun j ↦ by simp [Env.dropAt_at, Env.tail_at]
          rw [ht] at hm
          simpa using hm
        rw [hTv_ih.2 ρ₁.tail hρ₁.1 θ_id hθ_id he1 he2 hid (fstVal (ρ₁ 0)) hfst_mem]
        exact (evalTransport_shift_at_eq 1 2 v (fstVal (ρ₁ 0))
          (θ₂ := IsoEnv.cons (.fixed (evalElem ρ₁.tail X) (evalElem ρ₁.tail X'))
            (IsoEnv.cons t_f θ_id))
          (fun i ↦ by match i with | 0 | 1 | _ + 2 => rfl)).symm
      -- IH on `Tw`
      have hTw_ih := ih (ctorSize u' + ctorSize w', ctorSize w')
        (by
          rw [hm]; simp only [u', w', ctorSize_sigma, ctorSize_shift, ctorSize_uncurryExpr]
          by_cases heq : ctorSize v + ctorSize w + 1 = ctorSize s
          · have hsum : ctorSize u + ctorSize v + 1 + ctorSize w = ctorSize u + ctorSize s := by
              omega
            rw [hsum]; exact Prod.Lex.right _ (by omega)
          · exact Prod.Lex.left _ _ (by omega))
        rfl hA₁ hA'₁ hf₁ hu' hX_pair hX_pair' hX_pair'_sem hw'
      set Tw := transExpr n (shift 1 0 A) (shift 1 0 A') (shift 1 0 f) u'
        (.pair (shift 1 0 X) (.fst (.var 0))) w'
      have hW₁ : HasType.{u} (.decl (subst2 s A X) :: Γ)
          (subst2 w' (shift 1 0 A) (.pair (shift 1 0 X) (.fst (.var 0)))) .setType :=
        hasType_subst2 (Or.inr hPn₁) (Or.inl hu') hA₁ hX_pair hw'
      have hW₂ : HasType.{u} (.decl (subst2 s A X) :: Γ)
          (subst2 w' (shift 1 0 A') (.pair (shift 1 0 X') (.app (shift 1 0 Tv) (.fst (.var 0)))))
          .setType :=
        hasType_subst2 (Or.inr hPn₁) (Or.inl hu') hA'₁ hX_pair' hw'
      have hsnd0 : HasType.{u} (.decl (subst2 s A X) :: Γ) (.snd (.var 0))
          (subst2 w' (shift 1 0 A) (.pair (shift 1 0 X) (.fst (.var 0)))) := by
        refine ⟨hctx₁, hsnd0_raw.2.1, hW₁.2.1, fun ρ₁ hρ₁ ↦ ?_⟩
        have hm := hsnd0_raw.2.2.2 ρ₁ hρ₁
        have hevW := eval_subst2_shift_uncurry (Δ₀ := [.decl (subst2 s A X)]) (d := 1) rfl
          hA₁ hu' hX_pair hw'.2.1 hρ₁
        have htail : (fun j ↦ ρ₁ (1 + j)) = ρ₁.tail := funext fun j ↦ by
          rw [Nat.add_comm]; rfl
        rw [hevW, htail]
        have hwf_s : WfExpr.{u} (.decl (shift 1 0 (subst2 v A X)) :: .decl (subst2 s A X) :: Γ)
            (shift 1 1 (psubst (liftSub (fun | 0 => X | 1 => A | k + 2 => .var k)) w)) := by
          rcases hvw_wf.2 with h | h <;> exact h.2.1
        have hfst_mem : bttMem (fstVal (ρ₁ 0)) (eval ρ₁.tail (subst2 v A X)) := by
          have hm' := hfst0.2.2.2 ρ₁ hρ₁
          rw [eval_shift_one_eq_dropAt] at hm'
          have ht : Env.dropAt 0 ρ₁ = ρ₁.tail := funext fun j ↦ by simp [Env.dropAt_at, Env.tail_at]
          rw [ht] at hm'
          simpa using hm'
        have hty : eval ρ₁ (subst0 (.fst (.var 0))
            (shift 1 1 (psubst (liftSub (fun | 0 => X | 1 => A | k + 2 => .var k)) w))) =
            eval (Env.cons (evalElem ρ₁ (.fst (.var 0))) (Env.cons (evalElem ρ₁.tail X)
              (Env.cons (evalElem ρ₁.tail A) ρ₁.tail))) w := by
          rw [eval_subst0_of_wf (Or.inl hV₁_1) hfst0 hwf_s hρ₁]
          rw [eval_shift_at_eq 1 1 _ (ρ₂ := Env.cons (evalElem ρ₁ (.fst (.var 0))) ρ₁.tail)
            (fun i ↦ by cases i <;> rfl)]
          exact eval_subst2_lift_of_wf (Or.inr hPn) (Or.inl hu) (Or.inl hv) hA hX hw.2.1 hρ₁.1
            (by simpa using hfst_mem)
        rwa [hty] at hm
      have hW₂' : HasType.{u} (.decl (subst2 w' (shift 1 0 A) (.pair (shift 1 0 X) (.fst (.var 0))))
          :: .decl (subst2 s A X) :: Γ)
          (shift 1 0 (subst2 w' (shift 1 0 A')
            (.pair (shift 1 0 X') (.app (shift 1 0 Tv) (.fst (.var 0)))))) .setType := by
        simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hW₁)) hW₂
      have hTwsnd : HasType.{u} (.decl (subst2 s A X) :: Γ) (.app Tw (.snd (.var 0)))
          (subst2 w' (shift 1 0 A')
            (.pair (shift 1 0 X') (.app (shift 1 0 Tv) (.fst (.var 0))))) := by
        simpa [subst0_shift_one] using
          hasType_app hW₁ hW₂' (hasType_of_bijExpr hW₁ hW₂ hTw_ih.1) hsnd0
      have hvw2_wf := (wf_iff_wfStep (.expr _ (shift 1 0 (subst2 (.sigma v w) A' X')))).mp
        (wfExpr_weaken_decl hctx₁ (hasType_subst2 (Or.inr hPn) (Or.inl hu) hA' hX' hvw_ty).2.1)
      have hvw2_eq : shift 1 0 (subst2 (.sigma v w) A' X') =
          .sigma (shift 1 0 (subst2 v A' X'))
            (shift 1 1 (psubst (liftSub (fun | 0 => X' | 1 => A' | k + 2 => .var k)) w)) := rfl
      rw [hvw2_eq] at hvw2_wf
      have hpair_wf : WfExpr.{u} (.decl (subst2 s A X) :: Γ)
          (.pair (.app (shift 1 0 Tv) (.fst (.var 0))) (.app Tw (.snd (.var 0)))) := by
        refine (hasType_pair hvw2_wf.1 hvw2_wf.2 hTvfst ⟨hctx₁, hTwsnd.2.1,
          wfExpr_subst0 hvw2_wf.1 hTvfst (by rcases hvw2_wf.2 with h | h <;> exact h.2.1),
          fun ρ₁ hρ₁ ↦ ?_⟩).2.1
        have hm := hTwsnd.2.2.2 ρ₁ hρ₁
        have hevW2 := eval_subst2_shift_uncurry (Δ₀ := [.decl (subst2 s A X)]) (d := 1) rfl
          hA'₁ hu' hX_pair' hw'.2.1 hρ₁
        have htail : (fun j ↦ ρ₁ (1 + j)) = ρ₁.tail := funext fun j ↦ by
          rw [Nat.add_comm]; rfl
        rw [hevW2, htail] at hm
        rw [eval_subst0_of_wf hvw2_wf.1 hTvfst
          (by rcases hvw2_wf.2 with h | h <;> exact h.2.1) hρ₁]
        rw [eval_shift_at_eq 1 1 _
          (ρ₂ := Env.cons (evalElem ρ₁ (.app (shift 1 0 Tv) (.fst (.var 0)))) ρ₁.tail)
          (fun i ↦ by cases i <;> rfl)]
        have htm : bttMem (evalElem ρ₁ (.app (shift 1 0 Tv) (.fst (.var 0))))
            (eval ρ₁.tail (subst2 v A' X')) := by
          have h' := hTvfst.2.2.2 ρ₁ hρ₁
          rw [eval_shift_one_eq_dropAt] at h'
          have ht : Env.dropAt 0 ρ₁ = ρ₁.tail := funext fun j ↦ by simp [Env.dropAt_at, Env.tail_at]
          rwa [ht] at h'
        rw [eval_subst2_lift_of_wf (Or.inr hPn) (Or.inl hu) (Or.inl hv) hA' hX' hw.2.1 hρ₁.1 htm]
        exact hm
      refine hfinish _ hpair_wf fun ρ hρ θ_id hθ_id he1 he2 hid y hy ↦ ?_
      have hρ₁ : Sat (.decl (subst2 s A X) :: Γ) (Env.cons y ρ) := sat_cons_decl.mpr ⟨hρ, hy⟩
      have hθ_id₁ := ctxIso_cons_id_set hS₁ hρ hy hθ_id he1 he2 hid
      have hy_fst : bttMem (fstVal y) (eval ρ (subst2 v A X)) := by
        have hm := hfst0.2.2.2 (Env.cons y ρ) hρ₁
        rw [eval_shift_one] at hm; simpa using hm
      have hy_snd : bttMem (sndVal y)
          (eval (Env.cons y ρ)
            (subst2 w' (shift 1 0 A) (.pair (shift 1 0 X) (.fst (.var 0))))) := by
        simpa using hsnd0.2.2.2 (Env.cons y ρ) hρ₁
      have hTv_eq := hTv_ih.2 ρ hρ θ_id hθ_id he1 he2 hid (fstVal y) hy_fst
      have hTw_eq := hTw_ih.2 (Env.cons y ρ) hρ₁ (IsoEnv.cons (.fixed y y) θ_id) hθ_id₁
        (by funext k; cases k with | zero => rfl | succ k => exact congrFun he1 k)
        (by funext k; cases k with | zero => rfl | succ k => exact congrFun he2 k)
        (fun k ↦ by cases k with | zero => exact .fixed _ | succ k => exact hid k)
        (sndVal y) hy_snd
      rw [evalTransport_sigma _ hp]
      simp only [evalElem_eq_toElem, eval_pair, eval_app, eval_fst, eval_snd, eval_var,
        SemVal.toElem_elem, Env.cons_zero]
      simp only [← evalElem_eq_toElem]
      rw [evalElem_shift_one, hTv_eq]
      congr 1
      rw [hTw_eq]
      simp only [evalElem_eq_toElem, eval_pair, eval_app, eval_fst, eval_var, SemVal.toElem_elem,
        Env.cons_zero]
      simp only [← evalElem_eq_toElem]
      simp only [evalElem_shift_one, hTv_eq]
      exact evalTransport_shift_d_two_uncurry 1 w (sndVal y) (fun _ ↦ rfl)
    · -- Case 2: `projHead s = .pi v w`
      rename_i v w hp
      have hle := ctorSize_projHead_le s
      have hsz : ctorSize v + ctorSize w + 1 ≤ ctorSize s := by
        rw [hp] at hle; simpa using hle
      obtain ⟨hv, hw⟩ := hasType_projHead_subterms hs (Or.inr hp)
      -- IH on `su = transExpr n A A' f .boolType (.boolLit true) (shift 1 0 u)`
      have hbool := hasType_boolType (wfCtx_cons_decl (Or.inr hPn))
      have htrue : HasType.{u} Γ (.boolLit true) (subst0 A .boolType) := hasType_boolLit hA.1 true
      have hu_sh : HasType.{u} (.decl .boolType :: .decl (setPow n) :: Γ)
          (shift 1 0 u) .setType := by
        simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hbool)) hu
      have hsu_ih := ih (ctorSize .boolType + ctorSize (shift 1 0 u), ctorSize (shift 1 0 u))
        (by
          rw [hm]; simp only [ctorSize_boolType, ctorSize_shift]
          exact Prod.Lex.left _ _ (by omega))
        rfl hA hA' hf hbool htrue htrue
        (fun _ _ _ _ _ _ _ ↦ by rw [evalTransport_boolType _ rfl]) hu_sh
      set su := transExpr n A A' f .boolType (.boolLit true) (shift 1 0 u)
      set X'_syn := Expr.app su X
      have hsu : HasType.{u} Γ su (bijExpr (subst0 A u) (subst0 A' u)) := by
        simpa [subst2_shift_one] using hsu_ih.1
      have huA : HasType.{u} Γ (subst0 A u) .setType := hasType_subst0 (Or.inr hPn) hA hu
      have huA' : HasType.{u} Γ (subst0 A' u) .setType := hasType_subst0 (Or.inr hPn) hA' hu
      have huA'_1 : HasType.{u} (.decl (subst0 A u) :: Γ) (shift 1 0 (subst0 A' u)) .setType := by
        simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl huA)) huA'
      have hX'_syn : HasType.{u} Γ X'_syn (subst0 A' u) := by
        simpa [subst0_shift_one] using hasType_app huA huA'_1 (hasType_of_bijExpr huA huA' hsu) hX
      have hX'_syn_sem : ∀ (ρ : Env.{u}) (hρ : Sat Γ ρ) (θ_id : IsoEnv.{u}),
          CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
          evalElem ρ X'_syn =
            evalTransport (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A')
              (evalElem ρ f)) θ_id) u (evalElem ρ X) := by
        intro ρ hρ θ_id hθ_id he1 he2 hid
        have hXm : bttMem (evalElem ρ X) (eval ρ (subst2 (shift 1 0 u) A (.boolLit true))) := by
          rw [subst2_shift_one]; exact hX.2.2.2 ρ hρ
        have heq := hsu_ih.2 ρ hρ θ_id hθ_id he1 he2 hid (evalElem ρ X) hXm
        simp only [X'_syn, evalElem_eq_toElem, eval_app, SemVal.toElem_elem]
        simp only [← evalElem_eq_toElem]
        rw [heq]
        exact evalTransport_shift_at_eq 1 0 u (evalElem ρ X) (fun _ ↦ rfl)
      have hX'_eq : ∀ (ρ : Env.{u}), Sat Γ ρ → evalElem ρ X'_syn = evalElem ρ X' := fun ρ hρ ↦ by
        obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hA.1).idIso ρ hρ
        exact (hX'_syn_sem ρ hρ θ_id hθ_id he1 he2 hid).trans
          (hX'sem ρ hρ θ_id hθ_id he1 he2 hid).symm
      -- IH on `Tv` with `X'_syn`
      have hV₁ : HasType.{u} Γ (subst2 v A X) .setType :=
        hasType_subst2 (Or.inr hPn) (Or.inl hu) hA hX hv
      have hV₂s : HasType.{u} Γ (subst2 v A' X'_syn) .setType :=
        hasType_subst2 (Or.inr hPn) (Or.inl hu) hA' hX'_syn hv
      have hTv_ih := ih (ctorSize u + ctorSize v, ctorSize v)
        (by rw [hm]; exact Prod.Lex.left _ _ (by omega))
        rfl hA hA' hf hu hX hX'_syn hX'_syn_sem hv
      set Tv := transExpr n A A' f u X v
      set TvInv := invBijExpr (subst2 v A X) (subst2 v A' X'_syn) Tv
      have hTvInv := hasType_invBijExpr hV₁ hV₂s hTv_ih.1
      -- Build `Γ₂ = Δ₀ ++ Γ`
      have hV₂s_1 : HasType.{u} (.decl (subst2 s A X) :: Γ) (shift 1 0 (subst2 v A' X'_syn))
          .setType := by
        simpa using hasType_weaken_decl hctx₁ hV₂s
      have hctx₂ := wfCtx_cons_decl (Or.inl hV₂s_1)
      let Δ₀ : Ctx := [.decl (shift 1 0 (subst2 v A' X'_syn)), .decl (subst2 s A X)]
      have hctx₂' : WfCtx.{u} (Δ₀ ++ Γ) := hctx₂
      have hPn₂ := isClass_setPow hctx₂ n
      have hA₂ : HasType.{u} (Δ₀ ++ Γ) (shift 2 0 A) (setPow n) := by
        simpa [Δ₀, shift_setPow] using hasType_weaken_append hctx₂' hA
      have hA'₂ : HasType.{u} (Δ₀ ++ Γ) (shift 2 0 A') (setPow n) := by
        simpa [Δ₀, shift_setPow] using hasType_weaken_append hctx₂' hA'
      have hf₂ : HasType.{u} (Δ₀ ++ Γ) (shift 2 0 f)
          (idSetPowExpr n (shift 2 0 A) (shift 2 0 A')) := by
        simpa [Δ₀, shift_idSetPowExpr] using hasType_weaken_append hctx₂' hf
      have hu₂ : HasType.{u} (.decl (setPow n) :: (Δ₀ ++ Γ)) (shift 2 1 u) .setType := by
        simpa [Δ₀, shift_setPow] using
          hasType_weaken_mid_append (Δ₀ := Δ₀) (Δ := [.decl (setPow n)]) hctx₂' hu
      have hv₂ : HasType.{u} (.decl (shift 2 1 u) :: .decl (setPow n) :: (Δ₀ ++ Γ))
          (shift 2 2 v) .setType := by
        simpa [Δ₀, shift_setPow] using
          hasType_weaken_mid_append (Δ₀ := Δ₀) (Δ := [.decl u, .decl (setPow n)]) hctx₂' hv
      have huv_cls := not_isClassShape_uv_or_unsat hA hu hX hv
      have hu' : HasType.{u} (.decl (setPow n) :: (Δ₀ ++ Γ))
          (.sigma (shift 2 1 u) (shift 2 2 v)) .setType :=
        hasType_sigma_set_or_unsat hu₂ hv₂ (huv_cls.imp
          (fun ⟨h1, h2⟩ ↦ by rw [isClassShape_shift, isClassShape_shift]; exact ⟨h1, h2⟩)
          (fun huns ρ hρ ↦ huns ρ.tail.tail.tail hρ.1.1.1))
      have huv : HasType.{u} (.decl (setPow n) :: Γ) (.sigma u v) .setType :=
        hasType_sigma_set_or_unsat hu hv (huv_cls.imp id (fun huns ρ hρ ↦ huns ρ.tail hρ.1))
      set u' := Expr.sigma (shift 2 1 u) (shift 2 2 v)
      set w' := shift 2 2 (uncurryExpr w)
      have hw' : HasType.{u} (.decl u' :: .decl (setPow n) :: (Δ₀ ++ Γ)) w' .setType := by
        simpa [u', w', Δ₀, shift_setPow] using
          hasType_weaken_mid_append (Δ₀ := Δ₀) (Δ := [.decl (.sigma u v), .decl (setPow n)])
            hctx₂' (hasType_uncurryExpr hu hv huv hw)
      -- Typing `z`, `X_pair`, `X_pair'`
      have hV₁_2 : HasType.{u} (Δ₀ ++ Γ) (shift 2 0 (subst2 v A X)) .setType := by
        simpa [Δ₀] using hasType_weaken_append hctx₂' hV₁
      have hV₂s_2 : HasType.{u} (Δ₀ ++ Γ) (shift 2 0 (subst2 v A' X'_syn)) .setType := by
        simpa [Δ₀] using hasType_weaken_append hctx₂' hV₂s
      have hV₁_2' : HasType.{u} (.decl (shift 2 0 (subst2 v A' X'_syn)) :: (Δ₀ ++ Γ))
          (shift 1 0 (shift 2 0 (subst2 v A X))) .setType := by
        simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hV₂s_2)) hV₁_2
      have hTvInv₂ : HasType.{u} (Δ₀ ++ Γ) (shift 2 0 TvInv)
          (bijExpr (shift 2 0 (subst2 v A' X'_syn)) (shift 2 0 (subst2 v A X))) := by
        simpa [Δ₀, shift_bijExpr] using hasType_weaken_append hctx₂' hTvInv
      have hv0₂ : HasType.{u} (Δ₀ ++ Γ) (.var 0) (shift 2 0 (subst2 v A' X'_syn)) := by
        simpa [Δ₀, shift_add_zero] using hasType_var_zero (Or.inl hV₂s_1)
      set z := Expr.app (shift 2 0 TvInv) (.var 0)
      have hz : HasType.{u} (Δ₀ ++ Γ) z (shift 2 0 (subst2 v A X)) := by
        simpa [subst0_shift_one] using
          hasType_app hV₂s_2 hV₁_2' (hasType_of_bijExpr hV₂s_2 hV₁_2 hTvInv₂) hv0₂
      have hX₂ : HasType.{u} (Δ₀ ++ Γ) (shift 2 0 X) (shift 2 0 (subst0 A u)) := by
        simpa [Δ₀] using hasType_weaken_append hctx₂' hX
      have hX's₂ : HasType.{u} (Δ₀ ++ Γ) (shift 2 0 X'_syn) (shift 2 0 (subst0 A' u)) := by
        simpa [Δ₀] using hasType_weaken_append hctx₂' hX'_syn
      have hu'A_wf := (wf_iff_wfStep (.expr _ (subst0 (shift 2 0 A) u'))).mp
        (hasType_subst0 (Or.inr hPn₂) hA₂ hu').2.1
      have hu'A'_wf := (wf_iff_wfStep (.expr _ (subst0 (shift 2 0 A') u'))).mp
        (hasType_subst0 (Or.inr hPn₂) hA'₂ hu').2.1
      rw [show subst0 (shift 2 0 A) u' = _ from subst0_sigma_shift 2 A u v] at hu'A_wf
      rw [show subst0 (shift 2 0 A') u' = _ from subst0_sigma_shift 2 A' u v] at hu'A'_wf
      have hX_pair : HasType.{u} (Δ₀ ++ Γ) (.pair (shift 2 0 X) z) (subst0 (shift 2 0 A) u') := by
        rw [show subst0 (shift 2 0 A) u' = _ from subst0_sigma_shift 2 A u v]
        refine hasType_pair hu'A_wf.1 hu'A_wf.2 hX₂ ?_
        rw [subst0_shift_d_lift]; exact hz
      have hX_pair' : HasType.{u} (Δ₀ ++ Γ) (.pair (shift 2 0 X'_syn) (.var 0))
          (subst0 (shift 2 0 A') u') := by
        rw [show subst0 (shift 2 0 A') u' = _ from subst0_sigma_shift 2 A' u v]
        refine hasType_pair hu'A'_wf.1 hu'A'_wf.2 hX's₂ ?_
        rw [subst0_shift_d_lift]; exact hv0₂
      have htail2 : ∀ (ρ₂ : Env.{u}) j, ρ₂ (2 + j) = ρ₂.tail.tail j := fun ρ₂ j ↦ by
        simp only [Env.tail_at]; congr 1; omega
      have hz_inv : ∀ (ρ₂ : Env.{u}) (hρ₂ : Sat (Δ₀ ++ Γ) ρ₂) (θ_id : IsoEnv.{u}),
          CtxIso Γ θ_id → θ_id.env₁ = ρ₂.tail.tail → θ_id.env₂ = ρ₂.tail.tail →
          (∀ k, IsIdTree (θ_id k)) →
          let ρ := ρ₂.tail.tail
          let t_f := IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f)
          let θ := IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'_syn)) (IsoEnv.cons t_f θ_id)
          evalElem ρ₂ z =
            invOnSet (unSetVal (evalElem ρ (subst2 v A X))) (evalTransport θ v) (ρ₂ 0) ∧
          evalTransport θ v (evalElem ρ₂ z) = ρ₂ 0 := by
        intro ρ₂ hρ₂ θ_id hθ_id he1 he2 hid
        set ρ := ρ₂.tail.tail
        have hρ : Sat Γ ρ := hρ₂.1.1
        obtain ⟨V₁, V₂, hV₁e, hV₂e, hmf⟩ :=
          mem_semBijSet_of_hasType_bijExpr hV₁ hV₂s hTv_ih.1 hρ
        have hsh_TvInv : evalElem ρ₂ (shift 2 0 TvInv) = evalElem ρ TvInv :=
          congrArg SemVal.toElem (eval_shift_add_eq 2 ρ₂ ρ TvInv (htail2 ρ₂))
        have hTvInv_ev := evalElem_invBijExpr hV₁ hV₂s hTv_ih.1 hρ hV₁e hV₂e
        have hz'm : ρ₂ 0 ∈ V₂ := by
          have h0 := hρ₂.2
          rw [eval_shift_one_eq_dropAt] at h0
          have ht : Env.dropAt 0 ρ₂.tail = ρ := funext fun j ↦ by
            simp only [Env.dropAt_at, Nat.not_lt_zero, ↓reduceIte]; rfl
          rw [ht, hV₂e, bttMem_valSet] at h0; exact h0
        have hz_eq : evalElem ρ₂ z = appVal (invBij V₁ V₂ (evalElem ρ Tv)) (ρ₂ 0) := by
          rw [show z = .app (shift 2 0 TvInv) (.var 0) from rfl, evalElem_app, hsh_TvInv, hTvInv_ev]
          simp
        have hz_mem : evalElem ρ₂ z ∈ V₁ := by
          rw [hz_eq]
          exact appVal_mem_of_mem_semPiSet (mem_semBijSet.mp (invBij_mem_semBijSet hmf)).1 hz'm
        have htr_eq : ∀ x ∈ V₁, evalTransport
            (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'_syn))
              (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
                θ_id)) v x = appVal (evalElem ρ Tv) x := fun x hx ↦
          (hTv_ih.2 ρ hρ θ_id hθ_id he1 he2 hid x (by rw [hV₁e, bttMem_valSet]; exact hx)).symm
        have htr_z : evalTransport
            (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'_syn))
              (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
                θ_id)) v (evalElem ρ₂ z) = ρ₂ 0 :=
          (htr_eq _ hz_mem).trans (by rw [hz_eq]; exact appVal_apply_invBij hmf hz'm)
        have hun : unSetVal (evalElem ρ (subst2 v A X)) = V₁ := by
          simp [evalElem_eq_toElem, hV₁e, unSetVal_valSet]
        refine ⟨?_, htr_z⟩
        rw [hun, ← htr_z]
        exact (invOnSet_apply hz_mem fun a ha b hb hab ↦ by
          rw [htr_eq a ha, htr_eq b hb] at hab
          exact (mem_semBijSet.mp hmf).2.1 a ha b hb hab).symm
      have hX_pair'_sem : ∀ (ρ₂ : Env.{u}) (hρ₂ : Sat (Δ₀ ++ Γ) ρ₂) (θ_id₂ : IsoEnv.{u}),
          CtxIso (Δ₀ ++ Γ) θ_id₂ → θ_id₂.env₁ = ρ₂ → θ_id₂.env₂ = ρ₂ →
          (∀ k, IsIdTree (θ_id₂ k)) →
          evalElem ρ₂ (.pair (shift 2 0 X'_syn) (.var 0)) =
            evalTransport (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ₂ (shift 2 0 A))
              (evalElem ρ₂ (shift 2 0 A')) (evalElem ρ₂ (shift 2 0 f))) θ_id₂)
              u' (evalElem ρ₂ (.pair (shift 2 0 X) z)) := by
        intro ρ₂ hρ₂ θ_id₂ hθ_id₂ he1₂ he2₂ hid₂
        set ρ := ρ₂.tail.tail
        let θ_id : IsoEnv.{u} := fun k ↦ θ_id₂ (k + 2)
        have hθ_id : CtxIso Γ θ_id := hθ_id₂.1.1
        have he1 : θ_id.env₁ = ρ := funext fun k ↦ congrFun he1₂ (k + 2)
        have he2 : θ_id.env₂ = ρ := funext fun k ↦ congrFun he2₂ (k + 2)
        have hid : ∀ k, IsIdTree (θ_id k) := fun k ↦ hid₂ (k + 2)
        have hsh : ∀ e : Expr, evalElem ρ₂ (shift 2 0 e) = evalElem ρ e := fun e ↦
          congrArg SemVal.toElem (eval_shift_add_eq 2 ρ₂ ρ e (htail2 ρ₂))
        rw [evalTransport_sigma _ (projHead_sigma (shift 2 1 u) (shift 2 2 v))]
        simp only [evalElem_eq_toElem, eval_pair, eval_var, SemVal.toElem_elem, fstVal_valPair,
          sndVal_valPair]
        simp only [← evalElem_eq_toElem]
        rw [hsh A, hsh A', hsh f, hsh X, hsh X'_syn]
        set t_f := IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f)
        have hu_tr : evalTransport (IsoEnv.cons t_f θ_id₂) (shift 2 1 u) (evalElem ρ X) =
            evalElem ρ X'_syn := by
          rw [evalTransport_shift_at_eq 2 1 u (evalElem ρ X)
            (θ₂ := IsoEnv.cons t_f θ_id) (fun i ↦ by cases i <;> rfl)]
          exact (hX'_syn_sem ρ hρ₂.1.1 θ_id hθ_id he1 he2 hid).symm
        rw [hu_tr]; congr 1
        rw [evalTransport_shift_at_eq 2 2 v (evalElem ρ₂ z)
          (θ₂ := IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'_syn))
            (IsoEnv.cons t_f θ_id))
          (fun i ↦ by match i with | 0 | 1 => rfl | k + 2 => simp [θ_id])]
        exact (hz_inv ρ₂ hρ₂ θ_id hθ_id he1 he2 hid).2.symm
      -- IH on `Tw`
      have hTw_ih := ih (ctorSize u' + ctorSize w', ctorSize w')
        (by
          rw [hm]; simp only [u', w', ctorSize_sigma, ctorSize_shift, ctorSize_uncurryExpr]
          by_cases heq : ctorSize v + ctorSize w + 1 = ctorSize s
          · have hsum : ctorSize u + ctorSize v + 1 + ctorSize w = ctorSize u + ctorSize s := by
              omega
            rw [hsum]; exact Prod.Lex.right _ (by omega)
          · exact Prod.Lex.left _ _ (by omega))
        rfl hA₂ hA'₂ hf₂ hu' hX_pair hX_pair' hX_pair'_sem hw'
      set Tw := transExpr n (shift 2 0 A) (shift 2 0 A') (shift 2 0 f) u'
        (.pair (shift 2 0 X) z) w'
      have hW₁ : HasType.{u} (Δ₀ ++ Γ)
          (subst2 w' (shift 2 0 A) (.pair (shift 2 0 X) z)) .setType :=
        hasType_subst2 (Or.inr hPn₂) (Or.inl hu') hA₂ hX_pair hw'
      have hW₂ : HasType.{u} (Δ₀ ++ Γ)
          (subst2 w' (shift 2 0 A') (.pair (shift 2 0 X'_syn) (.var 0))) .setType :=
        hasType_subst2 (Or.inr hPn₂) (Or.inl hu') hA'₂ hX_pair' hw'
      have hv1_pi : HasType.{u} (Δ₀ ++ Γ) (.var 1) (shift 2 0 (subst2 (.pi v w) A X)) := by
        have hpi_sub : HasType.{u} Γ (subst2 (.pi v w) A X) .setType :=
          hasType_subst2 (Or.inr hPn) (Or.inl hu) hA hX (hasType_pi hv hw)
        have hv1 : HasType.{u} (Δ₀ ++ Γ) (.var 1) (shift 2 0 (subst2 s A X)) :=
          hasType_var_of_lookupVar (i := 1) hctx₂' (by simp [Δ₀, shift_add_zero])
        refine ⟨hctx₂', hv1.2.1, wfExpr_weaken_append hctx₂' hpi_sub.2.1, fun ρ₂ hρ₂ ↦ ?_⟩
        set ρ := ρ₂.tail.tail
        rw [eval_shift_add_eq 2 ρ₂ ρ _ (htail2 ρ₂)]
        have hs_ev := eval_subst2_of_wf (Or.inr hPn) (Or.inl hu) hA hX hs.2.1 hρ₂.1.1
        have hpi_ev := eval_subst2_of_wf (Or.inr hPn) (Or.inl hu) hA hX (hasType_pi hv hw).2.1
          hρ₂.1.1
        have hS₁m : bttMem (evalElem ρ (subst2 s A X)) semSett := by
          simpa [eval_setType] using hS₁.2.2.2 ρ hρ₂.1.1
        have hpm : bttMem (evalElem ρ (subst2 (.pi v w) A X)) semSett := by
          simpa [eval_setType] using hpi_sub.2.2.2 ρ hρ₂.1.1
        have hyu' : ρ₂ 1 ∈ unSetVal (evalElem (Env.cons (evalElem ρ X)
            (Env.cons (evalElem ρ A) ρ)) (.pi v w)) := by
          rw [← hp]
          have h1 : ρ₂ 1 ∈ unSetVal (evalElem ρ (subst2 s A X)) :=
            (bttMem_iff_mem_unSetVal hS₁m (ρ₂ 1)).mp hρ₂.1.2
          have h1' : ρ₂ 1 ∈ unSetVal (evalElem (Env.cons (evalElem ρ X)
              (Env.cons (evalElem ρ A) ρ)) s) := by
            rwa [evalElem_eq_toElem, hs_ev] at h1
          exact mem_unSetVal_projHead _ s h1'
        have hyu2 : ρ₂ 1 ∈ unSetVal (evalElem ρ (subst2 (.pi v w) A X)) := by
          rw [evalElem_eq_toElem, hpi_ev]; exact hyu'
        simpa using (bttMem_iff_mem_unSetVal hpm (ρ₂ 1)).mpr hyu2
      have hpi_sub_wf := (wf_iff_wfStep (.expr _ (shift 2 0 (subst2 (.pi v w) A X)))).mp
        hv1_pi.2.2.1
      have hpi_eq : shift 2 0 (subst2 (.pi v w) A X) =
          .pi (shift 2 0 (subst2 v A X))
            (shift 2 1 (psubst (liftSub (fun | 0 => X | 1 => A | k + 2 => .var k)) w)) := rfl
      rw [hpi_eq] at hpi_sub_wf hv1_pi
      have hv1_app_raw := hasType_app hpi_sub_wf.1 hpi_sub_wf.2 hv1_pi hz
      have hv1_app : HasType.{u} (Δ₀ ++ Γ) (.app (.var 1) z)
          (subst2 w' (shift 2 0 A) (.pair (shift 2 0 X) z)) := by
        refine ⟨hctx₂', hv1_app_raw.2.1, hW₁.2.1, fun ρ₂ hρ₂ ↦ ?_⟩
        have hm := hv1_app_raw.2.2.2 ρ₂ hρ₂
        set ρ := ρ₂.tail.tail
        have hevW := eval_subst2_shift_uncurry (Δ₀ := Δ₀) (d := 2) rfl hA₂ hu' hX_pair hw'.2.1 hρ₂
        have htail : (fun j ↦ ρ₂ (2 + j)) = ρ := funext (htail2 ρ₂)
        rw [hevW, htail]
        have hwf_s : WfExpr.{u} (.decl (shift 2 0 (subst2 v A X)) :: (Δ₀ ++ Γ))
            (shift 2 1 (psubst (liftSub (fun | 0 => X | 1 => A | k + 2 => .var k)) w)) :=
          hpi_sub_wf.2.2.1
        have hzm : bttMem (evalElem ρ₂ z) (eval ρ (subst2 v A X)) := by
          have h' := hz.2.2.2 ρ₂ hρ₂
          rwa [eval_shift_add_eq 2 ρ₂ ρ _ (htail2 ρ₂)] at h'
        have hty : eval ρ₂ (subst0 z
            (shift 2 1 (psubst (liftSub (fun | 0 => X | 1 => A | k + 2 => .var k)) w))) =
            eval (Env.cons (evalElem ρ₂ z) (Env.cons (evalElem ρ X) (Env.cons (evalElem ρ A) ρ)))
              w := by
          rw [eval_subst0_of_wf (Or.inl hV₁_2) hz hwf_s hρ₂]
          rw [eval_shift_at_eq 2 1 _ (ρ₂ := Env.cons (evalElem ρ₂ z) ρ)
            (fun i ↦ by
              cases i with
              | zero => rfl
              | succ i =>
                simp only [Nat.succ_le_succ (Nat.zero_le i), ↓reduceIte, Env.cons_succ]
                rw [Nat.add_comm]; exact htail2 ρ₂ i)]
          exact eval_subst2_lift_of_wf (Or.inr hPn) (Or.inl hu) (Or.inl hv) hA hX hw.2.1 hρ₂.1.1 hzm
        rwa [hty] at hm
      have hW₂' : HasType.{u} (.decl (subst2 w' (shift 2 0 A) (.pair (shift 2 0 X) z)) :: (Δ₀ ++ Γ))
          (shift 1 0 (subst2 w' (shift 2 0 A') (.pair (shift 2 0 X'_syn) (.var 0)))) .setType := by
        simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hW₁)) hW₂
      have hTw_app : HasType.{u} (Δ₀ ++ Γ) (.app Tw (.app (.var 1) z))
          (subst2 w' (shift 2 0 A') (.pair (shift 2 0 X'_syn) (.var 0))) := by
        simpa [subst0_shift_one] using
          hasType_app hW₁ hW₂' (hasType_of_bijExpr hW₁ hW₂ hTw_ih.1) hv1_app
      have hinner_wf := (hasType_lam hV₂s_1 hW₂ hTw_app).2.1
      refine hfinish _ hinner_wf fun ρ hρ θ_id hθ_id he1 he2 hid y hy ↦ ?_
      have hρ₁ : Sat (.decl (subst2 s A X) :: Γ) (Env.cons y ρ) := sat_cons_decl.mpr ⟨hρ, hy⟩
      have hθ_id₁ := ctxIso_cons_id_set hS₁ hρ hy hθ_id he1 he2 hid
      have hXeq := hX'_eq ρ hρ
      have hV₂eq : evalElem ρ (subst2 v A' X'_syn) = evalElem ρ (subst2 v A' X') := by
        apply congrArg SemVal.toElem
        rw [eval_subst2_of_wf (Or.inr hPn) (Or.inl hu) hA' hX'_syn hv.2.1 hρ,
          eval_subst2_of_wf (Or.inr hPn) (Or.inl hu) hA' hX' hv.2.1 hρ, hXeq]
      obtain ⟨_, _, _, hfm⟩ := mkθ hρ hθ_id he1 he2 hid
      obtain ⟨_, htv1, htv2⟩ := typeIso_ofSetPow_setPow n θ_id (evalElem ρ A) (evalElem ρ A')
        (evalElem ρ f) (he1.symm ▸ hA.2.2.2 ρ hρ) (he2.symm ▸ hA'.2.2.2 ρ hρ) hfm
      have hv1_ev : evalElem (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
          (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
            θ_id)).env₁ v = evalElem ρ (subst2 v A X) := by
        apply congrArg SemVal.toElem
        rw [eval_subst2_of_wf (Or.inr hPn) (Or.inl hu) hA hX hv.2.1 hρ]
        simp [IsoEnv.env₁_cons, htv1, he1]
      have hv2_ev : evalElem (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
          (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
            θ_id)).env₂ v = evalElem ρ (subst2 v A' X') := by
        apply congrArg SemVal.toElem
        rw [eval_subst2_of_wf (Or.inr hPn) (Or.inl hu) hA' hX' hv.2.1 hρ]
        simp [IsoEnv.env₂_cons, htv2, he2]
      rw [evalTransport_pi _ hp, evalElem_lam, evalElem_shift_one, hV₂eq, hv2_ev]
      apply mkFunVal_congr; intro z' hz'
      have hV₂m : bttMem (evalElem ρ (subst2 v A' X'_syn)) semSett := by
        simpa [eval_setType] using hV₂s.2.2.2 ρ hρ
      have hz'm : bttMem z' (eval (Env.cons y ρ) (shift 1 0 (subst2 v A' X'_syn))) := by
        rw [eval_shift_one, bttMem_iff_mem_unSetVal hV₂m, hV₂eq]; exact hz'
      have hρ₂ : Sat (Δ₀ ++ Γ) (Env.cons z' (Env.cons y ρ)) := sat_cons_decl.mpr ⟨hρ₁, hz'm⟩
      have hθ_id₂ := ctxIso_cons_id_set hV₂s_1 hρ₁ hz'm hθ_id₁
        (by funext k; cases k with | zero => rfl | succ k => exact congrFun he1 k)
        (by funext k; cases k with | zero => rfl | succ k => exact congrFun he2 k)
        (fun k ↦ by cases k with | zero => exact .fixed _ | succ k => exact hid k)
      have hTw_eq := hTw_ih.2 (Env.cons z' (Env.cons y ρ)) hρ₂
        (IsoEnv.cons (.fixed z' z') (IsoEnv.cons (.fixed y y) θ_id)) hθ_id₂
        (by funext k; match k with | 0 | 1 => rfl | k + 2 => exact congrFun he1 k)
        (by funext k; match k with | 0 | 1 => rfl | k + 2 => exact congrFun he2 k)
        (fun k ↦ by match k with | 0 | 1 => exact .fixed _ | k + 2 => exact hid k)
        (evalElem (Env.cons z' (Env.cons y ρ)) (.app (.var 1) z)) (hv1_app.2.2.2 _ hρ₂)
      rw [evalElem_app, hTw_eq]
      have hsh2 : ∀ e : Expr, evalElem (Env.cons z' (Env.cons y ρ)) (shift 2 0 e) = evalElem ρ e :=
        fun e ↦ congrArg SemVal.toElem (eval_shift_add_eq 2 (Env.cons z' (Env.cons y ρ)) ρ e
          (fun j ↦ by simp [Nat.add_comm]))
      have hp1 : evalElem (Env.cons z' (Env.cons y ρ)) (.pair (shift 2 0 X) z) =
          valPair (evalElem ρ X) (evalElem (Env.cons z' (Env.cons y ρ)) z) := by
        rw [evalElem_pair, hsh2 X]
      have hp2 : evalElem (Env.cons z' (Env.cons y ρ)) (.pair (shift 2 0 X'_syn) (.var 0)) =
          valPair (evalElem ρ X') z' := by
        rw [evalElem_pair, hsh2 X'_syn, hXeq]
        simp
      rw [hsh2 A, hsh2 A', hsh2 f, hp1, hp2]
      rw [evalTransport_shift_d_two_uncurry 2 w _ (θ₂ := θ_id) (fun _ ↦ rfl), hv1_ev]
      have hz_eq := (hz_inv (Env.cons z' (Env.cons y ρ)) hρ₂ θ_id hθ_id he1 he2 hid).1
      simp only [Env.cons_zero] at hz_eq
      have hz_eq' : evalElem (Env.cons z' (Env.cons y ρ)) z =
          invOnSet (unSetVal (evalElem ρ (subst2 v A X)))
            (evalTransport (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
              (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A')
                (evalElem ρ f)) θ_id)) v) z' := by
        simpa [hXeq] using hz_eq
      have happ1 : evalElem (Env.cons z' (Env.cons y ρ)) (.app (.var 1) z) =
          appVal y (evalElem (Env.cons z' (Env.cons y ρ)) z) := by
        rw [evalElem_app, evalElem_var, Env.cons_succ, Env.cons_zero]
      rw [happ1, hz_eq']
    · -- Case 3: base cases (`projHead s` is neither `.sigma` nor `.pi`)
      rename_i hnsig hnpi
      set h := projHead s
      have hp : projHead s = h := rfl
      have hnot_var1 : (∀ p, h = applyProjPath p (.var 1) → isValidSetPowPath n p = false) →
          ∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
            CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
            ∀ y, bttMem y (eval ρ (subst2 s A X)) →
              evalElem (Env.cons y ρ) (.var 0) =
                evalTransport
                  (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
                    (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
                      θ_id))
                  s y := by
        intro hnv1 ρ hρ θ_id hθ_id he1 he2 hid y hy
        simp only [evalElem_eq_toElem, eval_var, SemVal.toElem_elem, Env.cons_zero]
        obtain ⟨hθ, hs1, _, _⟩ := mkθ hρ hθ_id he1 he2 hid
        have sh := hasType_setType_setShape hs
        cases sh with
        | boolType hb => exact (evalTransport_boolType _ hb y).symm
        | sigma h' _ _ _ _ _ _ _ _ => exact False.elim (hnsig _ _ (hp.symm.trans h'))
        | pi h' _ _ _ _ _ _ _ => exact False.elim (hnpi _ _ (hp.symm.trans h'))
        | emptyCtx hE => exact False.elim (hE _ (ctxIso_sat hθ).1)
        | @sortPath _ _ i p hph hsp =>
          cases i with
          | zero =>
            have hnu := isClassShape_false_of_bttMem_setType (hu.2.2.2 (Env.cons (evalElem ρ A) ρ)
              (sat_cons_decl.mpr ⟨hρ, hA.2.2.2 ρ hρ⟩))
            exact False.elim (not_isSortPath_decl_zero_of_not_isClassShape hnu hsp)
          | succ i =>
            cases i with
            | zero =>
              have hsp0 := isSortPath_of_decl_succ hsp
              obtain ⟨σ, τ, hl, hw, hst⟩ := hsp0
              have hσeq : σ = setPow n := by simpa [shift_setPow] using hl.symm
              subst hσeq
              have hval := isValidSetPowPath_of_walkClassType n p τ hw hst
              have hbad := hnv1 p (hp.symm.trans hph)
              rw [hval] at hbad; cases hbad
            | succ k =>
              have hne := applyProjPath_var_ne_forms p (k + 2)
              have hnot : applyProjPath p (.var (k + 2)) ≠ .boolType ∧
                  applyProjPath p (.var (k + 2)) ≠ .setType ∧
                  (∀ v w, applyProjPath p (.var (k + 2)) ≠ .sigma v w) ∧
                  (∀ v w, applyProjPath p (.var (k + 2)) ≠ .pi v w) :=
                ⟨hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2⟩
              obtain ⟨S₁, S₂, g, htree, _, hv1, _⟩ := ctxIso_sort_of_isSortPath hθ hsp
              have hidP : IsIdTree (followIsoTree p (θ_id k)) := isIdTree_followIsoTree p (hid k)
              rw [isoProj_applyProjPath, isoProj_var] at htree
              change followIsoTree p (θ_id k) = .sort S₁ S₂ g at htree
              rw [htree] at hidP
              cases hidP
              rw [evalTransport_sort _ hph hnot
                (by simpa [isoProj_applyProjPath] using htree)]
              have gs := hasType_setType_goodSet hs
              have hyu : y ∈ S₁ := by
                have hm := hph ▸ mem_unSetVal_projHead _ s
                  ((bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ).1) y).mp (hs1.symm ▸ hy))
                rwa [hv1, unSetVal_valSet] at hm
              exact (appVal_idBij hyu).symm
      cases hex : extractProjPath h with
      | none =>
        exact hfinish (.var 0) (wfExpr_var hctx₁ rfl) (hnot_var1 fun p heq ↦ by
          rw [heq, extractProjPath_applyProjPath] at hex; cases hex)
      | some kp =>
        rcases kp with ⟨k, p⟩
        cases k with
        | zero =>
          exact hfinish (.var 0) (wfExpr_var hctx₁ rfl) (hnot_var1 fun p' heq ↦ by
            rw [heq, extractProjPath_applyProjPath] at hex; cases hex)
        | succ k =>
          cases k with
          | zero =>
            by_cases hval : isValidSetPowPath n p = true
            · simp only [hval, ↓reduceIte]
              have hpeq : projHead s = applyProjPath p (.var 1) :=
                hp.trans (eq_applyProjPath_of_extractProjPath hex)
              obtain ⟨hpA, hpA', hpf⟩ := hasType_applyProjPath_setPow n p hval hA hA' hf
              have hpA₁ : HasType.{u} (.decl (subst2 s A X) :: Γ) (shift 1 0 (applyProjPath p A))
                  .setType := by
                simpa using hasType_weaken_decl hctx₁ hpA
              have hpA'₁ : HasType.{u} (.decl (subst2 s A X) :: Γ) (shift 1 0 (applyProjPath p A'))
                  .setType := by
                simpa using hasType_weaken_decl hctx₁ hpA'
              have hpA'₁' : HasType.{u} (.decl (shift 1 0 (applyProjPath p A)) ::
                  .decl (subst2 s A X) :: Γ) (shift 1 0 (shift 1 0 (applyProjPath p A')))
                  .setType := by
                simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hpA₁)) hpA'₁
              have hpf₁ : HasType.{u} (.decl (subst2 s A X) :: Γ) (shift 1 0 (applyProjPath p f))
                  (bijExpr (shift 1 0 (applyProjPath p A)) (shift 1 0 (applyProjPath p A'))) := by
                simpa [shift_bijExpr] using hasType_weaken_decl hctx₁ hpf
              have hv0_pA : HasType.{u} (.decl (subst2 s A X) :: Γ) (.var 0)
                  (shift 1 0 (applyProjPath p A)) := by
                refine ⟨hctx₁, wfExpr_var hctx₁ rfl, hpA₁.2.1, fun ρ₁ hρ₁ ↦ ?_⟩
                rw [eval_shift_one_eq_dropAt]
                have ht : Env.dropAt 0 ρ₁ = ρ₁.tail := by
                  funext j; simp [Env.dropAt_at, Env.tail_at]
                rw [ht]
                have hs_ev := eval_subst2_of_wf (Or.inr hPn) (Or.inl hu) hA hX hs.2.1 hρ₁.1
                have hS₁m : bttMem (evalElem ρ₁.tail (subst2 s A X)) semSett := by
                  simpa [eval_setType] using hS₁.2.2.2 ρ₁.tail hρ₁.1
                have hpAm : bttMem (evalElem ρ₁.tail (applyProjPath p A)) semSett := by
                  simpa [eval_setType] using hpA.2.2.2 ρ₁.tail hρ₁.1
                have hyu' : ρ₁ 0 ∈ unSetVal (evalElem (Env.cons (evalElem ρ₁.tail X)
                    (Env.cons (evalElem ρ₁.tail A) ρ₁.tail)) (applyProjPath p (.var 1))) := by
                  rw [← hpeq]
                  exact mem_unSetVal_projHead _ s (by
                    simpa [evalElem_eq_toElem,
                      hs_ev] using (bttMem_iff_mem_unSetVal hS₁m (ρ₁ 0)).mp hρ₁.2)
                have hpe : evalElem (Env.cons (evalElem ρ₁.tail X)
                    (Env.cons (evalElem ρ₁.tail A) ρ₁.tail)) (applyProjPath p (.var 1)) =
                    evalElem ρ₁.tail (applyProjPath p A) := by
                  rw [evalElem_applyProjPath, evalElem_applyProjPath]
                  simp
                rw [hpe] at hyu'
                simpa using (bttMem_iff_mem_unSetVal hpAm (ρ₁ 0)).mpr hyu'
              have happ_wf : WfExpr.{u} (.decl (subst2 s A X) :: Γ)
                  (.app (shift 1 0 (applyProjPath p f)) (.var 0)) :=
                (hasType_app hpA₁ hpA'₁' (hasType_of_bijExpr hpA₁ hpA'₁ hpf₁) hv0_pA).2.1
              have hne := applyProjPath_var_ne_forms p 1
              have hnot : applyProjPath p (.var 1) ≠ .boolType ∧
                  applyProjPath p (.var 1) ≠ .setType ∧
                  (∀ v w, applyProjPath p (.var 1) ≠ .sigma v w) ∧
                  (∀ v w, applyProjPath p (.var 1) ≠ .pi v w) :=
                ⟨hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2⟩
              refine hfinish _ happ_wf fun ρ _ θ_id _ _ _ _ y _ ↦ ?_
              obtain ⟨S₁, S₂, hfl⟩ := followIsoTree_ofSetPow n p (evalElem ρ A) (evalElem ρ A')
                (evalElem ρ f) hval
              have htree : isoProj (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
                  (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
                    θ_id)) (applyProjPath p (.var 1)) =
                  .sort S₁ S₂ (followPath p (evalElem ρ f)) := by
                rw [isoProj_applyProjPath, isoProj_var]; exact hfl
              rw [evalTransport_sort _ hpeq hnot htree]
              rw [evalElem_app, evalElem_shift_one, evalElem_applyProjPath]
              simp
            · simp only [hval]
              exact hfinish (.var 0) (wfExpr_var hctx₁ rfl) (hnot_var1 fun p' heq ↦ by
                rw [heq, extractProjPath_applyProjPath] at hex
                simp only [Option.some.injEq, Prod.mk.injEq] at hex
                rcases hex with ⟨_, rfl⟩
                exact Bool.eq_false_iff.mpr hval)
          | succ k =>
            exact hfinish (.var 0) (wfExpr_var hctx₁ rfl) (hnot_var1 fun p' heq ↦ by
              rw [heq, extractProjPath_applyProjPath] at hex; cases hex)

/-- **Soundness of `Subst` (`main.tex:932`)**: `Γ ⊨ Subst(Set^n, A, A', f, s) : Bi[s[A], s[A']]`,
together with exact pointwise agreement with semantic `evalTransport` (both over any `idIso` and
over `IsoEnv.ofEnv ρ`). -/
theorem hasType_substExpr_and_eval {Γ : Ctx} {n : ℕ} {A A' f s : Expr}
    (hA : HasType.{u} Γ A (setPow n)) (hA' : HasType.{u} Γ A' (setPow n))
    (hf : HasType.{u} Γ f (idSetPowExpr n A A'))
    (hs : HasType.{u} (.decl (setPow n) :: Γ) s .setType) :
    HasType.{u} Γ (substExpr n A A' f s) (bijExpr (subst0 A s) (subst0 A' s)) ∧
    (∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
      CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
      ∀ y, bttMem y (eval ρ (subst0 A s)) →
        appVal (evalElem ρ (substExpr n A A' f s)) y =
          evalTransport
            (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f)) θ_id)
            s y) ∧
    (∀ (ρ : Env.{u}), Sat Γ ρ → ∀ y, bttMem y (eval ρ (subst0 A s)) →
      appVal (evalElem ρ (substExpr n A A' f s)) y =
        evalTransport
          (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
            (IsoEnv.ofEnv ρ))
          s y) := by
  have hPn := isClass_setPow hA.1 n
  have hbool := hasType_boolType (wfCtx_cons_decl (Or.inr hPn))
  have htrue : HasType.{u} Γ (.boolLit true) (subst0 A .boolType) := hasType_boolLit hA.1 true
  have hs_sh : HasType.{u} (.decl .boolType :: .decl (setPow n) :: Γ) (shift 1 0 s) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hbool)) hs
  have h := hasType_transExpr_gen _ rfl hA hA' hf hbool htrue htrue
    (fun _ _ _ _ _ _ _ ↦ by rw [evalTransport_boolType _ rfl]) hs_sh
  refine ⟨by simpa [substExpr_eq_transExpr, subst2_shift_one] using h.1,
    fun ρ hρ θ_id hθ_id he1 he2 hid y hy ↦ ?_,
    fun ρ hρ y hy ↦ ?_⟩
  · have hy' : bttMem y (eval ρ (subst2 (shift 1 0 s) A (.boolLit true))) := by
      rwa [subst2_shift_one]
    exact (h.2 ρ hρ θ_id hθ_id he1 he2 hid y hy').trans
      (evalTransport_shift_at_eq 1 0 s y
        (θ₂ := IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
          θ_id)
        (fun _ ↦ rfl))
  · obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hA.1).idIso ρ hρ
    have hy' : bttMem y (eval ρ (subst2 (shift 1 0 s) A (.boolLit true))) := by
      rwa [subst2_shift_one]
    have heq := (h.2 ρ hρ θ_id hθ_id he1 he2 hid y hy').trans
      (evalTransport_shift_at_eq 1 0 s y
        (θ₂ := IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
          θ_id)
        (fun _ ↦ rfl))
    rw [substExpr_eq_transExpr]
    rw [heq]
    have hfm : evalElem ρ f ∈ idSetPowSem n (evalElem ρ A) (evalElem ρ A') := by
      have hm := hf.2.2.2 ρ hρ
      rw [eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ), bttMem_valSet] at hm; exact hm
    obtain ⟨htf, htv1, _⟩ := typeIso_ofSetPow_setPow n θ_id (evalElem ρ A) (evalElem ρ A')
      (evalElem ρ f) (he1.symm ▸ hA.2.2.2 ρ hρ) (he2.symm ▸ hA'.2.2.2 ρ hρ) hfm
    have hθ1 := ctxIso_cons hθ_id htf
    have hy1 : bttMem y (eval (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A')
        (evalElem ρ f)) θ_id).env₁ s) := by
      rw [eval_subst0_of_wf (Or.inr hPn) hA hs.2.1 hρ] at hy
      simpa [IsoEnv.env₁_cons, htv1, he1] using hy
    exact (evalTransport_eq_of_replace_idTrees (hasType_setType_setShape hs)
      (hasType_setType_goodSet hs) (wfCtx_ctxParam hs.1) hθ1 (fun k ↦ by
        cases k with
        | zero => exact Or.inl rfl
        | succ k =>
          right
          refine ⟨hid k, ?_⟩
          have hk : (θ_id k).val₁ = ρ k := congrFun he1 k
          simp [IsoEnv.ofEnv_at, hk]) hy1).symm

/-- **Soundness of `Trans` (Equation `eq:transport`, `main.tex:929`)**:
`Γ ⊨ Trans(Set^n, A, A', f, u, X, s) : Bi[s[A, X], s[A', Subst(Set^n, A, A', f, u)(X)]]`,
together with exact pointwise agreement with semantic `evalTransport`. -/
theorem hasType_transExpr_and_eval {Γ : Ctx} {n : ℕ} {A A' f u X s : Expr}
    (hA : HasType.{u} Γ A (setPow n)) (hA' : HasType.{u} Γ A' (setPow n))
    (hf : HasType.{u} Γ f (idSetPowExpr n A A'))
    (hu : HasType.{u} (.decl (setPow n) :: Γ) u .setType)
    (hX : HasType.{u} Γ X (subst0 A u))
    (hs : HasType.{u} (.decl u :: .decl (setPow n) :: Γ) s .setType) :
    HasType.{u} Γ (transExpr n A A' f u X s)
      (bijExpr (subst2 s A X) (subst2 s A' (.app (substExpr n A A' f u) X))) ∧
    ∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
      CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
      ∀ y, bttMem y (eval ρ (subst2 s A X)) →
        appVal (evalElem ρ (transExpr n A A' f u X s)) y =
          evalTransport
            (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ (.app (substExpr n A A' f u) X)))
              (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
                θ_id))
            s y := by
  have hPn := isClass_setPow hA.1 n
  have hsu := hasType_substExpr_and_eval hA hA' hf hu
  have huA : HasType.{u} Γ (subst0 A u) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn) hA hu
  have huA' : HasType.{u} Γ (subst0 A' u) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn) hA' hu
  have huA'1 : HasType.{u} (.decl (subst0 A u) :: Γ) (shift 1 0 (subst0 A' u)) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl huA)) huA'
  have hX' : HasType.{u} Γ (.app (substExpr n A A' f u) X) (subst0 A' u) := by
    simpa [subst0_shift_one] using hasType_app huA huA'1 (hasType_of_bijExpr huA huA' hsu.1) hX
  exact hasType_transExpr_gen _ rfl hA hA' hf hu hX hX'
    (fun ρ hρ θ_id hθ_id he1 he2 hid ↦ by
      simp only [evalElem_eq_toElem, eval_app, SemVal.toElem_elem]
      rw [← evalElem_eq_toElem]
      exact hsu.2.1 ρ hρ θ_id hθ_id he1 he2 hid (evalElem ρ X) (hX.2.2.2 ρ hρ)) hs

end TransSoundness

end

end Papers.arxiv_2104_08958
