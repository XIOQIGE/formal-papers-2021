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

public import Papers.arxiv_2104_08958.TransportExpr
public import Papers.arxiv_2104_08958.SignatureAxiom

/-!
# Bourbaki Isomorphism Sets and Soundness of Substitution of Isomorphics

Formalizes Sections 4.0 and 4.2 of McAllester (2021) (`main.tex:780-828, 936-971`):

- Explicit Bourbaki isomorphism set expressions `idSAExpr` (Equation `eq:id`, `main.tex:823`),
  `idExpr` (Equation `eq:geniso`, `main.tex:805`), and identity isomorphism `reflIsoExpr`
  (`Refl(σ, N)`).
- Exact equivalence between BTT's semantic isomorphism judgment `N =_σ M` and inhabitation of
  `Id(σ, N, M)` (`eval_isoEq_iff_exists_idExpr`, `valid_isoEq_iff_exists_idExpr`, `main.tex:826`),
  plus reflexivity, symmetry, and transitivity of `=_σ`.
- Explicit transport of sort-tuple isomorphisms `buildSetPowTrans` and `substIsoWitness` (`f_τ`,
  `main.tex:960-961`), the composition identity `substExpr_comp_eq_transExpr` (`main.tex:968-970`),
  `hasType_substIsoWitness` (`main.tex:963`), and the main theorem **`soundness_of_substitution`**
  (`main.tex:786-792`), together with set-level and Boolean corollaries and a non-degenerate group
  witness.

## Main definitions

- `idSAExpr`, `idExpr`, `reflIsoExpr`: syntactic isomorphism sets and reflexivity witness.
- `buildSetPowTrans`, `substIsoWitness`: explicit syntactic construction of `f_τ` from `f_σ`.

## Main results

- `hasType_idExpr`, `bttMem_eval_idExpr`, `eval_isoEq_iff_exists_idExpr`,
  `valid_isoEq_iff_exists_idExpr`: typing and semantic exactness of `Id(σ, N, M)`.
- `hasType_reflIsoExpr`, `isoEq_refl`, `isoEq_symm`, `isoEq_trans`: equivalence laws for `=_σ`.
- `substExpr_comp_eq_transExpr`: composition of `Subst` with `f_τ` equals `Trans`
  (`main.tex:968-970`).
- `hasType_substIsoWitness`: `Γ ⊨ f_τ : Id(τ, g[N], g[N'])` (`main.tex:963`).
- `soundness_of_substitution`: `Γ ⊨ g[N] =_τ g[N']` from `Γ ⊨ N =_σ N'` (`main.tex:786-792`).

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 4.0 and 4.2.
-/

namespace Papers.arxiv_2104_08958

public section

universe u

section SubstShiftHelpers

theorem subst0_shift_one_one (e s : Expr) :
    subst0 (shift 1 0 e) (shift 1 1 s) = shift 1 0 (subst0 e s) := by
  simp only [subst0_eq_psubst, shift_eq_psubst, psubst_comp]
  exact congrArg (fun f ↦ psubst f s) (funext fun k ↦ by
    cases k with
    | zero => simp
    | succ j =>
      have h1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      have h0 : 0 ≤ j := Nat.zero_le j
      simp [h1, h0])

theorem subst2_subst0_shift21 (B A X s : Expr) :
    subst2 (subst0 B (shift 2 1 s)) A X = subst0 (subst2 B A X) s := by
  simp only [subst2_eq_psubst, subst0_eq_psubst, shift_eq_psubst, psubst_comp]
  exact congrArg (fun f ↦ psubst f s) (funext fun k ↦ by
    cases k with
    | zero => simp
    | succ j =>
      have h1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      simp [h1])

theorem subst0_shift_one_at (d : ℕ) (u e : Expr) :
    subst0 (shift d 0 u) (shift d 1 e) = shift d 0 (subst0 u e) := by
  simp only [subst0_eq_psubst, shift_eq_psubst, psubst_comp]
  exact congrArg (fun f ↦ psubst f e) (funext fun k ↦ by
    cases k with
    | zero => simp
    | succ j =>
      have h1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      have h0 : 0 ≤ j := Nat.zero_le j
      have hgt : j + 1 + d = (j + d) + 1 := by omega
      simp [h1, h0, hgt])

theorem evalElem_subst0_of_wf {Γ : Ctx} {σ u e : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) (he : WfExpr.{u} (.decl σ :: Γ) e)
    {ρ : Env.{u}} (hρ : Sat Γ ρ) :
    evalElem ρ (subst0 u e) = evalElem (Env.cons (evalElem ρ u) ρ) e :=
  congrArg SemVal.toElem (eval_subst0_of_wf hσ hu he hρ)

theorem evalElem_subst2_of_wf {Γ : Ctx} {σ₁ σ₂ A X e : Expr}
    (hσ₁ : IsType.{u} Γ σ₁) (hσ₂ : IsType.{u} (.decl σ₁ :: Γ) σ₂)
    (hA : HasType.{u} Γ A σ₁) (hX : HasType.{u} Γ X (subst0 A σ₂))
    (he : WfExpr.{u} (.decl σ₂ :: .decl σ₁ :: Γ) e) {ρ : Env.{u}} (hρ : Sat Γ ρ) :
    evalElem ρ (subst2 e A X) = evalElem (Env.cons (evalElem ρ X) (Env.cons (evalElem ρ A) ρ)) e :=
  congrArg SemVal.toElem (eval_subst2_of_wf hσ₁ hσ₂ hA hX he hρ)

end SubstShiftHelpers

section IsomorphismSets

/-- Explicit signature-axiom isomorphism set expression `Id(Σ_{α:Set^n} S_{x:s[α]} Φ, N, M)`
(Equation `eq:id`, `main.tex:823`). -/
@[expose] def idSAExpr (n : ℕ) (s N M : Expr) : Expr :=
  .sub (idSetPowExpr n (.fst N) (.fst M))
    (.eq (.app (substExpr n (shift 1 0 (.fst N)) (shift 1 0 (.fst M)) (.var 0) (shift 1 1 s))
            (shift 1 0 (.snd N)))
         (shift 1 0 (.snd M)))

/-- Explicit Bourbaki isomorphism set expression `Id(σ, N, M)` for an arbitrary class `σ`,
defined via the well-formed signature-axiom transform `saTransformWF σ`
(Equation `eq:geniso`, `main.tex:805`). -/
@[expose] def idExpr (σ N M : Expr) : Expr :=
  let T := saTransformWF σ
  idSAExpr T.sorts T.sig (subst0 N T.toSA) (subst0 M T.toSA)

/-- Explicit reflexivity isomorphism `Refl(σ, N)` (`main.tex:985, 1014`). -/
@[expose] def reflIsoExpr (σ N : Expr) : Expr :=
  let T := saTransformWF σ
  reflSetPowExpr T.sorts (.fst (subst0 N T.toSA))

/-- Characterization of `reflIsoExpr`. -/
theorem reflIsoExpr_eq (σ N : Expr) :
    reflIsoExpr σ N =
      reflSetPowExpr (saTransformWF σ).sorts (.fst (subst0 N (saTransformWF σ).toSA)) := rfl

/-- `evalTransport` strips the outer equation subset of `idSAExpr`. -/
theorem evalTransport_idSAExpr (θ : IsoEnv.{u}) (n : ℕ) (s N M : Expr) (y : ZFSet.{u}) :
    evalTransport θ (idSAExpr n s N M) y =
      evalTransport θ (idSetPowExpr n (.fst N) (.fst M)) y :=
  evalTransport_sub θ _ _ y

theorem isClassShape_idSAExpr (n : ℕ) (s N M : Expr) :
    isClassShape (idSAExpr n s N M) = false :=
  isClassShape_idSetPowExpr n (.fst N) (.fst M)

theorem isClassShape_idExpr (σ N M : Expr) :
    isClassShape (idExpr σ N M) = false :=
  isClassShape_idSAExpr _ _ _ _

/-- Typing and exact semantic membership characterization of `idSAExpr n s N M`
(Equation `eq:id`, `main.tex:823`). -/
theorem hasType_idSAExpr_and_mem {Γ : Ctx} {n : ℕ} {s N M : Expr}
    (hA : HasType.{u} Γ (.fst N) (setPow n))
    (hA' : HasType.{u} Γ (.fst M) (setPow n))
    (hs : HasType.{u} (.decl (setPow n) :: Γ) s .setType)
    (hX : HasType.{u} Γ (.snd N) (subst0 (.fst N) s))
    (hX' : HasType.{u} Γ (.snd M) (subst0 (.fst M) s)) :
    HasType.{u} Γ (idSAExpr n s N M) .setType ∧
    (∀ (ρ : Env.{u}), Sat Γ ρ → ∀ f : ZFSet.{u},
      bttMem f (eval ρ (idSAExpr n s N M)) ↔
        f ∈ idSetPowSem n (evalElem ρ (.fst N)) (evalElem ρ (.fst M)) ∧
        evalTransport
          (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ (.fst N)) (evalElem ρ (.fst M)) f)
            (IsoEnv.ofEnv ρ))
          s (evalElem ρ (.snd N)) = evalElem ρ (.snd M)) ∧
    (∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
      CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
      ∀ f : ZFSet.{u},
        bttMem f (eval ρ (idSAExpr n s N M)) ↔
          f ∈ idSetPowSem n (evalElem ρ (.fst N)) (evalElem ρ (.fst M)) ∧
          evalTransport
            (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ (.fst N)) (evalElem ρ (.fst M)) f)
              θ_id)
            s (evalElem ρ (.snd N)) = evalElem ρ (.snd M)) := by
  have hPn := isClass_setPow hA.1 n
  have hIdSet := hasType_idSetPowExpr n hA hA'
  have hctx₁ := wfCtx_cons_decl (Or.inl hIdSet)
  have hA1 : HasType.{u} (.decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ)
      (shift 1 0 (.fst N)) (setPow n) := by
    simpa [shift_setPow] using hasType_weaken_decl hctx₁ hA
  have hA'1 : HasType.{u} (.decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ)
      (shift 1 0 (.fst M)) (setPow n) := by
    simpa [shift_setPow] using hasType_weaken_decl hctx₁ hA'
  have hf0 : HasType.{u} (.decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ) (.var 0)
      (idSetPowExpr n (shift 1 0 (.fst N)) (shift 1 0 (.fst M))) := by
    simpa [shift_idSetPowExpr] using hasType_var_zero (Or.inl hIdSet)
  have hs1 : HasType.{u} (.decl (setPow n) :: .decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ)
      (shift 1 1 s) .setType := by
    have h := hasType_weaken_mid_decl (Δ := [.decl (setPow n)]) hctx₁ hs
    simpa [shift_setPow] using h
  have hsub := hasType_substExpr_and_eval hA1 hA'1 hf0 hs1
  have hsN : HasType.{u} Γ (subst0 (.fst N) s) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn) hA hs
  have hsM : HasType.{u} Γ (subst0 (.fst M) s) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn) hA' hs
  have hsN1 : HasType.{u} (.decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ)
      (subst0 (shift 1 0 (.fst N)) (shift 1 1 s)) .setType := by
    rw [subst0_shift_one_one]; simpa using hasType_weaken_decl hctx₁ hsN
  have hsM1 : HasType.{u} (.decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ)
      (subst0 (shift 1 0 (.fst M)) (shift 1 1 s)) .setType := by
    rw [subst0_shift_one_one]; simpa using hasType_weaken_decl hctx₁ hsM
  have hsM1' : HasType.{u} (.decl (subst0 (shift 1 0 (.fst N)) (shift 1 1 s)) ::
      .decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ)
      (shift 1 0 (subst0 (shift 1 0 (.fst M)) (shift 1 1 s))) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hsN1)) hsM1
  have hX1 : HasType.{u} (.decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ)
      (shift 1 0 (.snd N)) (subst0 (shift 1 0 (.fst N)) (shift 1 1 s)) := by
    rw [subst0_shift_one_one]; exact hasType_weaken_decl hctx₁ hX
  have hX'1 : HasType.{u} (.decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ)
      (shift 1 0 (.snd M)) (subst0 (shift 1 0 (.fst M)) (shift 1 1 s)) := by
    rw [subst0_shift_one_one]; exact hasType_weaken_decl hctx₁ hX'
  have happ : HasType.{u} (.decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ)
      (.app (substExpr n (shift 1 0 (.fst N)) (shift 1 0 (.fst M)) (.var 0) (shift 1 1 s))
        (shift 1 0 (.snd N)))
      (subst0 (shift 1 0 (.fst M)) (shift 1 1 s)) := by
    simpa [subst0_shift_one] using hasType_app hsN1 hsM1' (hasType_of_bijExpr hsN1 hsM1 hsub.1) hX1
  have hpred := hasType_eq hsM1 happ hX'1
  refine ⟨hasType_sub_set_uncond hIdSet hpred, fun ρ hρ f ↦ ?_,
    fun ρ hρ θ_id hθ_id he1 he2 hid f ↦ ?_⟩
  · rw [idSAExpr, eval_sub, bttMem_semSub, eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ),
      bttMem_valSet]
    refine and_congr_right fun hf ↦ ?_
    have hρ₁ : Sat (.decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ) (Env.cons f ρ) :=
      sat_cons_decl.mpr ⟨hρ, by
        rw [eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ), bttMem_valSet]; exact hf⟩
    have hX1m : bttMem (evalElem (Env.cons f ρ) (shift 1 0 (.snd N)))
        (eval (Env.cons f ρ) (subst0 (shift 1 0 (.fst N)) (shift 1 1 s))) := hX1.2.2.2 _ hρ₁
    have htr := hsub.2.2 (Env.cons f ρ) hρ₁ _ hX1m
    simp only [eval_eq, valProp_eq_true, SemVal.elem.injEq]
    have happ_ev : evalElem (Env.cons f ρ)
        (.app (substExpr n (shift 1 0 (.fst N)) (shift 1 0 (.fst M)) (.var 0) (shift 1 1 s))
          (shift 1 0 (.snd N))) =
        appVal (evalElem (Env.cons f ρ)
          (substExpr n (shift 1 0 (.fst N)) (shift 1 0 (.fst M)) (.var 0) (shift 1 1 s)))
          (evalElem (Env.cons f ρ) (shift 1 0 (.snd N))) := by
      simp
    rw [happ_ev, htr, evalElem_shift_one, evalElem_shift_one, evalElem_shift_one,
      evalElem_shift_one]
    have hv0 : evalElem (Env.cons f ρ) (.var 0) = f := by simp
    rw [hv0, evalTransport_shift_at_eq 1 1 s (evalElem ρ (.snd N))
      (θ₂ := IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ (.fst N)) (evalElem ρ (.fst M)) f)
        (IsoEnv.ofEnv ρ))
      (fun k ↦ by cases k <;> rfl)]
  · rw [idSAExpr, eval_sub, bttMem_semSub, eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ),
      bttMem_valSet]
    refine and_congr_right fun hf ↦ ?_
    have hρ₁ : Sat (.decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ) (Env.cons f ρ) :=
      sat_cons_decl.mpr ⟨hρ, by
        rw [eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ), bttMem_valSet]; exact hf⟩
    have hθ₁ : CtxIso (.decl (idSetPowExpr n (.fst N) (.fst M)) :: Γ)
        (IsoEnv.cons (.fixed f f) θ_id) := by
      refine ctxIso_cons hθ_id ((typeIso_of_not_isClassShape (isClassShape_idSetPowExpr n _ _)).mpr
        ⟨f, f, rfl, ?_, ?_, ?_⟩)
      · rw [he1, eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ), bttMem_valSet]; exact hf
      · rw [he2, eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ), bttMem_valSet]; exact hf
      · exact ((hasType_setType_goodSet hIdSet).idEq θ_id hθ_id hid f
          (by rw [he1, eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ), bttMem_valSet]
              exact hf)).symm
    have hX1m : bttMem (evalElem (Env.cons f ρ) (shift 1 0 (.snd N)))
        (eval (Env.cons f ρ) (subst0 (shift 1 0 (.fst N)) (shift 1 1 s))) := hX1.2.2.2 _ hρ₁
    have htr := hsub.2.1 (Env.cons f ρ) hρ₁ (IsoEnv.cons (.fixed f f) θ_id) hθ₁
      (by simp [IsoEnv.env₁_cons, he1]) (by simp [IsoEnv.env₂_cons, he2])
      (fun k ↦ by cases k with | zero => exact .fixed f | succ k => exact hid k) _ hX1m
    simp only [eval_eq, valProp_eq_true, SemVal.elem.injEq]
    have happ_ev : evalElem (Env.cons f ρ)
        (.app (substExpr n (shift 1 0 (.fst N)) (shift 1 0 (.fst M)) (.var 0) (shift 1 1 s))
          (shift 1 0 (.snd N))) =
        appVal (evalElem (Env.cons f ρ)
          (substExpr n (shift 1 0 (.fst N)) (shift 1 0 (.fst M)) (.var 0) (shift 1 1 s)))
          (evalElem (Env.cons f ρ) (shift 1 0 (.snd N))) := by
      simp
    rw [happ_ev, htr, evalElem_shift_one, evalElem_shift_one, evalElem_shift_one,
      evalElem_shift_one]
    have hv0 : evalElem (Env.cons f ρ) (.var 0) = f := by simp
    rw [hv0, evalTransport_shift_at_eq 1 1 s (evalElem ρ (.snd N))
      (θ₂ := IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ (.fst N)) (evalElem ρ (.fst M)) f) θ_id)
      (fun k ↦ by cases k <;> rfl)]

private theorem hasType_sa_components {Γ : Ctx} {σ N : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) :
    let T := saTransformWF σ
    HasType.{u} Γ (subst0 N T.toSA) T.saClass ∧
    HasType.{u} Γ (.fst (subst0 N T.toSA)) (setPow T.sorts) ∧
    HasType.{u} Γ (.snd (subst0 N T.toSA)) (subst0 (.fst (subst0 N T.toSA)) (.sub T.sig T.ax)) ∧
    HasType.{u} Γ (.snd (subst0 N T.toSA)) (subst0 (.fst (subst0 N T.toSA)) T.sig) := by
  obtain ⟨hsig, hax, hto, _⟩ := saTransformWF_wf hσ
  set T := saTransformWF σ
  have hPn := isClass_setPow hσ.1 T.sorts
  have hη : HasType.{u} (.decl (setPow T.sorts) :: Γ) (.sub T.sig T.ax) .setType :=
    hasType_sub_set_uncond hsig hax
  have hNsa : HasType.{u} Γ (subst0 N T.toSA) T.saClass := by
    simpa only [subst0_shift_one] using hasType_subst0 (Or.inr hσ) hN hto
  have hfst : HasType.{u} Γ (.fst (subst0 N T.toSA)) (setPow T.sorts) :=
    hasType_fst (Or.inr hPn) (Or.inl hη) hNsa
  have hsnd_sub : HasType.{u} Γ (.snd (subst0 N T.toSA))
      (subst0 (.fst (subst0 N T.toSA)) (.sub T.sig T.ax)) :=
    hasType_snd (Or.inr hPn) (Or.inl hη) hNsa
  have hsN : HasType.{u} Γ (subst0 (.fst (subst0 N T.toSA)) T.sig) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn) hfst hsig
  have hsnd : HasType.{u} Γ (.snd (subst0 N T.toSA))
      (subst0 (.fst (subst0 N T.toSA)) T.sig) :=
    hasType_sub_elim hsN.2.1 (by simpa [subst0_eq_psubst] using hsnd_sub)
  exact ⟨hNsa, hfst, hsnd_sub, hsnd⟩

/-- Typing and exact semantic characterization of `idExpr σ N M`
(Equations `eq:geniso` and `eq:id`, `main.tex:805, 823`). -/
theorem hasType_idExpr {Γ : Ctx} {σ N M : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hM : HasType.{u} Γ M σ) :
    HasType.{u} Γ (idExpr σ N M) .setType := by
  obtain ⟨hsig, _, _, _⟩ := saTransformWF_wf hσ
  obtain ⟨_, hfstN, _, hsndN⟩ := hasType_sa_components hσ hN
  obtain ⟨_, hfstM, _, hsndM⟩ := hasType_sa_components hσ hM
  exact (hasType_idSAExpr_and_mem hfstN hfstM hsig hsndN hsndM).1

/-- Exact semantic membership characterization of `idExpr σ N M`. -/
theorem bttMem_eval_idExpr {Γ : Ctx} {σ N M : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hM : HasType.{u} Γ M σ)
    {ρ : Env.{u}} (hρ : Sat Γ ρ) (f : ZFSet.{u}) :
    bttMem f (eval ρ (idExpr σ N M)) ↔
      f ∈ idSetPowSem (saTransformWF σ).sorts
        (evalElem ρ (.fst (subst0 N (saTransformWF σ).toSA)))
        (evalElem ρ (.fst (subst0 M (saTransformWF σ).toSA))) ∧
      evalTransport
        (IsoEnv.cons (IsoTree.ofSetPow (saTransformWF σ).sorts
          (evalElem ρ (.fst (subst0 N (saTransformWF σ).toSA)))
          (evalElem ρ (.fst (subst0 M (saTransformWF σ).toSA))) f) (IsoEnv.ofEnv ρ))
        (saTransformWF σ).sig (evalElem ρ (.snd (subst0 N (saTransformWF σ).toSA))) =
        evalElem ρ (.snd (subst0 M (saTransformWF σ).toSA)) := by
  obtain ⟨hsig, _, _, _⟩ := saTransformWF_wf hσ
  obtain ⟨_, hfstN, _, hsndN⟩ := hasType_sa_components hσ hN
  obtain ⟨_, hfstM, _, hsndM⟩ := hasType_sa_components hσ hM
  exact (hasType_idSAExpr_and_mem hfstN hfstM hsig hsndN hsndM).2.1 ρ hρ f

/-- Exact semantic membership characterization of `idExpr σ N M` with any `idIso`. -/
theorem bttMem_eval_idExpr_idIso {Γ : Ctx} {σ N M : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hM : HasType.{u} Γ M σ)
    {ρ : Env.{u}} (hρ : Sat Γ ρ) {θ_id : IsoEnv.{u}}
    (hθ_id : CtxIso Γ θ_id) (he1 : θ_id.env₁ = ρ) (he2 : θ_id.env₂ = ρ)
    (hid : ∀ k, IsIdTree (θ_id k)) (f : ZFSet.{u}) :
    bttMem f (eval ρ (idExpr σ N M)) ↔
      f ∈ idSetPowSem (saTransformWF σ).sorts
        (evalElem ρ (.fst (subst0 N (saTransformWF σ).toSA)))
        (evalElem ρ (.fst (subst0 M (saTransformWF σ).toSA))) ∧
      evalTransport
        (IsoEnv.cons (IsoTree.ofSetPow (saTransformWF σ).sorts
          (evalElem ρ (.fst (subst0 N (saTransformWF σ).toSA)))
          (evalElem ρ (.fst (subst0 M (saTransformWF σ).toSA))) f) θ_id)
        (saTransformWF σ).sig (evalElem ρ (.snd (subst0 N (saTransformWF σ).toSA))) =
        evalElem ρ (.snd (subst0 M (saTransformWF σ).toSA)) := by
  obtain ⟨hsig, _, _, _⟩ := saTransformWF_wf hσ
  obtain ⟨_, hfstN, _, hsndN⟩ := hasType_sa_components hσ hN
  obtain ⟨_, hfstM, _, hsndM⟩ := hasType_sa_components hσ hM
  exact (hasType_idSAExpr_and_mem hfstN hfstM hsig hsndN hsndM).2.2 ρ hρ θ_id hθ_id he1 he2 hid f

/-- **Exact Characterization of `N =_σ M` via `Id(σ, N, M)` (`main.tex:826`)**:
`N =_σ M` evaluates to `true` iff there exists `f ∈ Id(σ, N, M)`. -/
theorem eval_isoEq_iff_exists_idExpr {Γ : Ctx} {σ N M : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hM : HasType.{u} Γ M σ)
    {ρ : Env.{u}} (hρ : Sat Γ ρ) :
    eval ρ (.isoEq σ N M) = .elem (valBool true) ↔
      ∃ f : ZFSet.{u}, bttMem f (eval ρ (idExpr σ N M)) := by
  obtain ⟨_, _, hto, _⟩ := saTransformWF_wf hσ
  have hcore := saTransformWF_eq_core σ
  have hsem := (saTransformWF_sem_equiv σ).2
  have hevN : evalElem ρ (subst0 N (saTransformWF σ).toSA) =
      evalElem (Env.cons (evalElem ρ N) ρ) (saTransform σ).toSA := by
    rw [evalElem_subst0_of_wf (Or.inr hσ) hN hto.2.1 hρ, hcore.2.1]
  have hevM : evalElem ρ (subst0 M (saTransformWF σ).toSA) =
      evalElem (Env.cons (evalElem ρ M) ρ) (saTransform σ).toSA := by
    rw [evalElem_subst0_of_wf (Or.inr hσ) hM hto.2.1 hρ, hcore.2.1]
  have hfN : evalElem ρ (.fst (subst0 N (saTransformWF σ).toSA)) =
      fstVal (evalElem (Env.cons (evalElem ρ N) ρ) (saTransform σ).toSA) := by
    rw [evalElem_fst]; exact congrArg fstVal hevN
  have hfM : evalElem ρ (.fst (subst0 M (saTransformWF σ).toSA)) =
      fstVal (evalElem (Env.cons (evalElem ρ M) ρ) (saTransform σ).toSA) := by
    rw [evalElem_fst]; exact congrArg fstVal hevM
  have hsN : evalElem ρ (.snd (subst0 N (saTransformWF σ).toSA)) =
      sndVal (evalElem (Env.cons (evalElem ρ N) ρ) (saTransform σ).toSA) := by
    rw [evalElem_snd]; exact congrArg sndVal hevN
  have hsM : evalElem ρ (.snd (subst0 M (saTransformWF σ).toSA)) =
      sndVal (evalElem (Env.cons (evalElem ρ M) ρ) (saTransform σ).toSA) := by
    rw [evalElem_snd]; exact congrArg sndVal hevM
  rw [eval_isoEq, SemVal.elem.injEq, valProp_eq_true]
  refine exists_congr fun f ↦ ?_
  rw [bttMem_eval_idExpr hσ hN hM hρ f, hcore.1, hfN, hfM, hsN, hsM, hsem]

/-- Object-language equivalence `Γ ⊨ (N =_σ M) ↔ (∃ f : Id(σ, N, M), true)` (`main.tex:826`). -/
theorem valid_isoEq_iff_exists_idExpr {Γ : Ctx} {σ N M : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hM : HasType.{u} Γ M σ) :
    Valid.{u} Γ (.iffE (.isoEq σ N M) (.existsE (idExpr σ N M) (.boolLit true))) := by
  have hid := hasType_idExpr hσ hN hM
  have hex := hasType_existsE (Or.inl hid) (hasType_boolLit (wfCtx_cons_decl (Or.inl hid)) true)
  have hiso := hasType_isoEq hσ hN hM
  refine ⟨hasType_iffE hiso hex, fun ρ hρ ↦ ?_⟩
  rw [eval_iffE, SemVal.elem.injEq, valProp_eq_true, eval_isoEq_iff_exists_idExpr hσ hN hM hρ]
  simp only [eval_existsE, eval_boolLit, SemVal.elem.injEq, valProp_eq_true, and_true]

/-- **Reflexivity witness (`Refl(σ, N)`)**: `Γ ⊨ Refl(σ, N) : Id(σ, N, N)` (`main.tex:985`). -/
theorem hasType_reflIsoExpr {Γ : Ctx} {σ N : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) :
    HasType.{u} Γ (reflIsoExpr σ N) (idExpr σ N N) := by
  obtain ⟨hsig, _, _, _⟩ := saTransformWF_wf hσ
  obtain ⟨_, hfstN, _, hsndN⟩ := hasType_sa_components hσ hN
  set T := saTransformWF σ
  have hrefl := hasType_reflSetPowExpr T.sorts hfstN
  have hid := hasType_idExpr hσ hN hN
  refine ⟨hN.1, hrefl.2.1, hid.2.1, fun ρ hρ ↦ ?_⟩
  obtain ⟨θ_id, hθ_id, he1, he2, hid_t⟩ := (wfCtx_ctxParam hN.1).idIso ρ hρ
  rw [bttMem_eval_idExpr_idIso hσ hN hN hρ hθ_id he1 he2 hid_t]
  have hfm : evalElem ρ (reflSetPowExpr T.sorts (.fst (subst0 N T.toSA))) ∈
      idSetPowSem T.sorts (evalElem ρ (.fst (subst0 N T.toSA)))
        (evalElem ρ (.fst (subst0 N T.toSA))) := by
    have hm := hrefl.2.2.2 ρ hρ
    rw [eval_idSetPowExpr T.sorts (hfstN.2.2.2 ρ hρ) (hfstN.2.2.2 ρ hρ), bttMem_valSet] at hm
    exact hm
  refine ⟨hfm, ?_⟩
  obtain ⟨htf, htv1, _⟩ := typeIso_ofSetPow_setPow T.sorts θ_id
    (evalElem ρ (.fst (subst0 N T.toSA))) (evalElem ρ (.fst (subst0 N T.toSA)))
    (evalElem ρ (reflSetPowExpr T.sorts (.fst (subst0 N T.toSA))))
    (he1.symm ▸ hfstN.2.2.2 ρ hρ) (he2.symm ▸ hfstN.2.2.2 ρ hρ) hfm
  have hθ1 := ctxIso_cons hθ_id htf
  have hid1 : ∀ k, IsIdTree (IsoEnv.cons (IsoTree.ofSetPow T.sorts
      (evalElem ρ (.fst (subst0 N T.toSA))) (evalElem ρ (.fst (subst0 N T.toSA)))
      (evalElem ρ (reflSetPowExpr T.sorts (.fst (subst0 N T.toSA))))) θ_id k) := fun k ↦ by
    cases k with
    | zero => exact isIdTree_ofSetPow_reflSetPowExpr T.sorts (hfstN.2.2.2 ρ hρ)
    | succ k => exact hid_t k
  have hx1 : bttMem (evalElem ρ (.snd (subst0 N T.toSA)))
      (eval (IsoEnv.cons (IsoTree.ofSetPow T.sorts (evalElem ρ (.fst (subst0 N T.toSA)))
        (evalElem ρ (.fst (subst0 N T.toSA)))
        (evalElem ρ (reflSetPowExpr T.sorts (.fst (subst0 N T.toSA))))) θ_id).env₁ T.sig) := by
    have hm := hsndN.2.2.2 ρ hρ
    rw [eval_subst0_of_wf (Or.inr (isClass_setPow hσ.1 T.sorts)) hfstN hsig.2.1 hρ] at hm
    simpa only [IsoEnv.env₁_cons, htv1, he1] using hm
  exact (hasType_setType_goodSet hsig).idEq _ hθ1 hid1 _ hx1

/-- **Reflexivity of `=_σ`**: `Γ ⊨ N =_σ N`. -/
theorem isoEq_refl {Γ : Ctx} {σ N : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) :
    Valid.{u} Γ (.isoEq σ N N) := by
  refine ⟨hasType_isoEq hσ hN hN, fun ρ hρ ↦ ?_⟩
  rw [eval_isoEq_iff_exists_idExpr hσ hN hN hρ]
  exact ⟨evalElem ρ (reflIsoExpr σ N), (hasType_reflIsoExpr hσ hN).2.2.2 ρ hρ⟩

private theorem isIdTree_symm' : ∀ {t : IsoTree.{u}}, IsIdTree t → IsIdTree t.symm
  | _, .fixed v => .fixed v
  | _, .sort A => by
    change IsIdTree (.sort A A (invBij A A (idBij A)))
    have h : invBij A A (idBij A) = idBij A := by
      refine ext_semPiSet (mem_semBijSet.mp (invBij_mem_semBijSet (idBij_mem_semBijSet A))).1
        (mem_semBijSet.mp (idBij_mem_semBijSet A)).1 fun x hx ↦ ?_
      have h1 := appVal_invBij_apply (idBij_mem_semBijSet A) hx
      rw [appVal_idBij hx] at h1
      exact h1.trans (appVal_idBij hx).symm
    rw [h]; exact .sort A
  | _, .pair ha hb => .pair (isIdTree_symm' ha) (isIdTree_symm' hb)

private theorem sameShape_of_isIdTree' : ∀ {t : IsoTree.{u}}, IsIdTree t → SameShape t t
  | _, .fixed v => .fixed v v v v
  | _, .sort A => .sort A A A (idBij A) (idBij A)
  | _, .pair ha hb => .pair (sameShape_of_isIdTree' ha) (sameShape_of_isIdTree' hb)

private theorem isIdTree_trans_self' : ∀ {t : IsoTree.{u}}, IsIdTree t → IsIdTree (t.trans t)
  | _, .fixed v => .fixed v
  | _, .sort A => by
    change IsIdTree (.sort A A (compBij A (idBij A) (idBij A)))
    have h : compBij A (idBij A) (idBij A) = idBij A := by
      refine ext_semPiSet
        (mem_semBijSet.mp (compBij_mem_semBijSet (idBij_mem_semBijSet A)
          (idBij_mem_semBijSet A))).1
        (mem_semBijSet.mp (idBij_mem_semBijSet A)).1 fun x hx ↦ ?_
      rw [appVal_compBij hx, appVal_idBij hx, appVal_idBij hx]
    rw [h]; exact .sort A
  | _, .pair ha hb => .pair (isIdTree_trans_self' ha) (isIdTree_trans_self' hb)

private lemma typeIso_ofEnv_iff_idIso {Γ : Ctx} {σ : Expr} (hσ : IsClass.{u} Γ σ)
    {ρ : Env.{u}} {θ_id : IsoEnv.{u}} (hθ_id : CtxIso Γ θ_id) (he1 : θ_id.env₁ = ρ)
    (hid : ∀ k, IsIdTree (θ_id k)) {t : IsoTree.{u}} :
    TypeIso (IsoEnv.ofEnv ρ) σ t ↔ TypeIso θ_id σ t :=
  typeIso_eq_of_replace_idTrees (wfCtx_ctxParam hσ.1) (isType_goodType (Or.inr hσ)) hθ_id fun k ↦
    Or.inr ⟨hid k, by
      have hk : (θ_id k).val₁ = ρ k := congrFun he1 k
      simp [IsoEnv.ofEnv_at, hk]⟩

/-- **Symmetry of `=_σ`**: if `Γ ⊨ N =_σ M` then `Γ ⊨ M =_σ N`. -/
theorem isoEq_symm {Γ : Ctx} {σ N M : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hM : HasType.{u} Γ M σ)
    (hNM : Valid.{u} Γ (.isoEq σ N M)) :
    Valid.{u} Γ (.isoEq σ M N) := by
  refine ⟨hasType_isoEq hσ hM hN, fun ρ hρ ↦ ?_⟩
  obtain ⟨t, ht, hv1, hv2⟩ :=
    (eval_isoEq_eq_true_iff_exists_typeIso hσ.2.2 (hN.2.2.2 ρ hρ) (hM.2.2.2 ρ hρ)).mp
      (hNM.2 ρ hρ)
  obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hσ.1).idIso ρ hρ
  have hPσ := isClass_ctxParam hσ
  have ht' : TypeIso θ_id σ t := (typeIso_ofEnv_iff_idIso hσ hθ_id he1 hid).mp ht
  have hts : TypeIso θ_id.symm σ t.symm :=
    (hPσ.symm (IsoEnv.cons t θ_id) (ctxIso_cons hθ_id ht')).2
  have hts' : TypeIso (IsoEnv.ofEnv ρ) σ t.symm :=
    (typeIso_ofEnv_iff_idIso hσ ((wfCtx_ctxParam hσ.1).symm _ hθ_id)
      (by rw [isoEnv_env₁_symm, he2]) (fun k ↦ isIdTree_symm' (hid k))).mpr hts
  rw [eval_isoEq_eq_true_iff_exists_typeIso hσ.2.2 (hM.2.2.2 ρ hρ) (hN.2.2.2 ρ hρ)]
  exact ⟨t.symm, hts', by rw [isoTree_val₁_symm, hv2], by rw [isoTree_val₂_symm, hv1]⟩

/-- **Transitivity of `=_σ`**: if `Γ ⊨ N =_σ M` and `Γ ⊨ M =_σ K` then `Γ ⊨ N =_σ K`. -/
theorem isoEq_trans {Γ : Ctx} {σ N M K : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hM : HasType.{u} Γ M σ)
    (hK : HasType.{u} Γ K σ)
    (hNM : Valid.{u} Γ (.isoEq σ N M)) (hMK : Valid.{u} Γ (.isoEq σ M K)) :
    Valid.{u} Γ (.isoEq σ N K) := by
  refine ⟨hasType_isoEq hσ hN hK, fun ρ hρ ↦ ?_⟩
  obtain ⟨t₁, ht₁, h1v1, h1v2⟩ :=
    (eval_isoEq_eq_true_iff_exists_typeIso hσ.2.2 (hN.2.2.2 ρ hρ) (hM.2.2.2 ρ hρ)).mp (hNM.2 ρ hρ)
  obtain ⟨t₂, ht₂, h2v1, h2v2⟩ :=
    (eval_isoEq_eq_true_iff_exists_typeIso hσ.2.2 (hM.2.2.2 ρ hρ) (hK.2.2.2 ρ hρ)).mp (hMK.2 ρ hρ)
  obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hσ.1).idIso ρ hρ
  have ht₁' : TypeIso θ_id σ t₁ := (typeIso_ofEnv_iff_idIso hσ hθ_id he1 hid).mp ht₁
  have ht₂' : TypeIso θ_id σ t₂ := (typeIso_ofEnv_iff_idIso hσ hθ_id he1 hid).mp ht₂
  have hsh : SameShape t₁ t₂ := typeIso_sameShape ht₁' ht₂' (h1v2.trans h2v1.symm)
  have hPσ := isClass_ctxParam hσ
  have hmid : (IsoEnv.cons t₁ θ_id).env₂ = (IsoEnv.cons t₂ θ_id).env₁ := by
    rw [IsoEnv.env₂_cons, IsoEnv.env₁_cons, h1v2, h2v1, he1, he2]
  have hshEnv : ∀ k, SameShape (IsoEnv.cons t₁ θ_id k) (IsoEnv.cons t₂ θ_id k) := fun k ↦ by
    cases k with
    | zero => exact hsh
    | succ k => exact sameShape_of_isIdTree' (hid k)
  have htr : TypeIso (θ_id.trans θ_id) σ (t₁.trans t₂) :=
    (hPσ.trans _ _ (ctxIso_cons hθ_id ht₁') (ctxIso_cons hθ_id ht₂') hmid hshEnv).2
  have hθtr : CtxIso Γ (θ_id.trans θ_id) :=
    (wfCtx_ctxParam hσ.1).trans θ_id θ_id hθ_id hθ_id (he2.trans he1.symm)
      (fun k ↦ sameShape_of_isIdTree' (hid k))
  have htr' : TypeIso (IsoEnv.ofEnv ρ) σ (t₁.trans t₂) := by
    have hrep2 : ∀ k, IsoEnv.ofEnv ρ k = (θ_id.trans θ_id) k ∨
        (IsIdTree ((θ_id.trans θ_id) k) ∧
          IsoEnv.ofEnv ρ k = .fixed ((θ_id.trans θ_id) k).val₁ ((θ_id.trans θ_id) k).val₁) :=
      fun k ↦ Or.inr ⟨isIdTree_trans_self' (hid k), by
        have hv : ((θ_id.trans θ_id) k).val₁ = ρ k := by
          have h1 := congrFun (isoEnv_env_trans (fun j ↦ sameShape_of_isIdTree' (hid j))).1 k
          have h2 : (θ_id k).val₁ = ρ k := congrFun he1 k
          exact h1.trans h2
        simp [IsoEnv.ofEnv_at, hv]⟩
    exact (typeIso_eq_of_replace_idTrees (wfCtx_ctxParam hσ.1) (isType_goodType (Or.inr hσ))
      hθtr hrep2).mpr htr
  rw [eval_isoEq_eq_true_iff_exists_typeIso hσ.2.2 (hN.2.2.2 ρ hρ) (hK.2.2.2 ρ hρ)]
  exact ⟨t₁.trans t₂, htr',
    by rw [(isoTree_val_trans hsh).1, h1v1], by rw [(isoTree_val_trans hsh).2, h2v2]⟩

end IsomorphismSets

section SoundnessOfSubstitution

/-- Recursive construction of the transported sort-tuple isomorphism `f_τ`
(`main.tex:960-961`): for `B : Set^(m+1)` in `Γ; α:Set^n; x:η[α]`, applies `transExpr` to each
sort projection of `B`. -/
@[expose] def buildSetPowTrans (n : ℕ) (A A' f η X : Expr) : ℕ → Expr → Expr
  | 0, B => transExpr n A A' f η X B
  | m + 1, B =>
    .pair (transExpr n A A' f η X (.fst B)) (buildSetPowTrans n A A' f η X m (.snd B))

/-- Typing and `IsoTree` exactness of `buildSetPowTrans` (`main.tex:959-961`):
`buildSetPowTrans n A A' f η X m B` has type `Id(Set^m, B[A, X], B[A', X'])` and its
`IsoTree.ofSetPow` equals `isoOfTerm θ_σ B (setPow m)` for every `idIso` `θ_id`. -/
theorem hasType_buildSetPowTrans_gen {Γ : Ctx} {n : ℕ} {A A' f η X X' : Expr}
    (hA : HasType.{u} Γ A (setPow n)) (hA' : HasType.{u} Γ A' (setPow n))
    (hf : HasType.{u} Γ f (idSetPowExpr n A A'))
    (hη : HasType.{u} (.decl (setPow n) :: Γ) η .setType)
    (hX : HasType.{u} Γ X (subst0 A η))
    (hX' : HasType.{u} Γ X' (subst0 A' η))
    (hX'eq : ∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
      CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
      evalElem ρ X' = evalTransport
        (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f)) θ_id)
        η (evalElem ρ X)) :
    ∀ (m : ℕ) {B : Expr},
    HasType.{u} (.decl η :: .decl (setPow n) :: Γ) B (setPow m) →
    HasType.{u} Γ (buildSetPowTrans n A A' f η X m B)
      (idSetPowExpr m (subst2 B A X) (subst2 B A' X')) ∧
    ∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
      CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
      IsoTree.ofSetPow m (evalElem ρ (subst2 B A X)) (evalElem ρ (subst2 B A' X'))
        (evalElem ρ (buildSetPowTrans n A A' f η X m B)) =
      isoOfTerm
        (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
          (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f)) θ_id))
        B (setPow m)
  | 0, B, hB => by
    have hPn := isClass_setPow hA.1 n
    have htr := hasType_transExpr_gen _ rfl hA hA' hf hη hX hX' hX'eq hB
    refine ⟨htr.1, fun ρ hρ θ_id hθ_id he1 he2 hid ↦ ?_⟩
    have hfm : evalElem ρ f ∈ idSetPowSem n (evalElem ρ A) (evalElem ρ A') := by
      have hm := hf.2.2.2 ρ hρ
      rw [eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ), bttMem_valSet] at hm; exact hm
    obtain ⟨htA, htv1, htv2⟩ := typeIso_ofSetPow_setPow n θ_id (evalElem ρ A) (evalElem ρ A')
      (evalElem ρ f) (he1.symm ▸ hA.2.2.2 ρ hρ) (he2.symm ▸ hA'.2.2.2 ρ hρ) hfm
    have hev1 : evalElem ρ (subst2 B A X) =
        evalElem (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
          (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
            θ_id)).env₁ B := by
      rw [evalElem_subst2_of_wf (Or.inr hPn) (Or.inl hη) hA hX hB.2.1 hρ]
      simp [IsoEnv.env₁_cons, htv1, he1]
    have hev2 : evalElem ρ (subst2 B A' X') =
        evalElem (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
          (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
            θ_id)).env₂ B := by
      rw [evalElem_subst2_of_wf (Or.inr hPn) (Or.inl hη) hA' hX' hB.2.1 hρ]
      simp [IsoEnv.env₂_cons, htv2, he2]
    have hB1 : HasType.{u} Γ (subst2 B A X) .setType := by
      simpa [subst2_eq_psubst] using hasType_subst2 (Or.inr hPn) (Or.inl hη) hA hX hB
    have hB2 : HasType.{u} Γ (subst2 B A' X') .setType := by
      simpa [subst2_eq_psubst] using hasType_subst2 (Or.inr hPn) (Or.inl hη) hA' hX' hB
    obtain ⟨S1, S2, hS1e, hS2e, hmf⟩ := mem_semBijSet_of_hasType_bijExpr hB1 hB2 htr.1 hρ
    have hS1u : unSetVal (evalElem ρ (subst2 B A X)) = S1 := by simp [evalElem_eq_toElem, hS1e]
    have hS2u : unSetVal (evalElem ρ (subst2 B A' X')) = S2 := by simp [evalElem_eq_toElem, hS2e]
    simp only [buildSetPowTrans, isoTree_ofSetPow_zero, setPow_zero, isoOfTerm_setType, ← hev1,
      ← hev2, hS1u, hS2u]
    congr 1
    refine ext_semPiSet (mem_semBijSet.mp hmf).1
      (mkFunVal_mem_semPiSet.mpr fun y hy ↦ ?_) fun y hy ↦ ?_
    · have hym : bttMem y (eval ρ (subst2 B A X)) := by rw [hS1e, bttMem_valSet]; exact hy
      rw [← htr.2 ρ hρ θ_id hθ_id he1 he2 hid y hym]
      exact appVal_mem_of_mem_semPiSet (mem_semBijSet.mp hmf).1 hy
    · have hym : bttMem y (eval ρ (subst2 B A X)) := by rw [hS1e, bttMem_valSet]; exact hy
      rw [appVal_mkFunVal hy]
      exact htr.2 ρ hρ θ_id hθ_id he1 he2 hid y hym
  | m + 1, B, hB => by
    have hPn := isClass_setPow hA.1 n
    have hctx₂ := hB.1
    have hS := isClass_setType hctx₂
    have hPm := isClass_setPow (wfCtx_cons_decl (Or.inr hS)) m
    have hPms : IsClass.{u} (.decl .setType :: .decl η :: .decl (setPow n) :: Γ)
        (shift 1 0 (setPow m)) := by
      simpa [shift_setPow] using hPm
    have hB' : HasType.{u} (.decl η :: .decl (setPow n) :: Γ) B
        (.sigma .setType (shift 1 0 (setPow m))) := by
      rw [setPow_succ, ← shift_setPow 1 0 m] at hB; exact hB
    have hfstB : HasType.{u} (.decl η :: .decl (setPow n) :: Γ) (.fst B) .setType :=
      hasType_fst (Or.inr hS) (Or.inr hPms) hB'
    have hsndB : HasType.{u} (.decl η :: .decl (setPow n) :: Γ) (.snd B) (setPow m) := by
      simpa [subst0_eq_psubst, psubst_setPow] using hasType_snd (Or.inr hS) (Or.inr hPms) hB'
    have htr0 := hasType_transExpr_gen _ rfl hA hA' hf hη hX hX' hX'eq hfstB
    have ihm := hasType_buildSetPowTrans_gen hA hA' hf hη hX hX' hX'eq m hsndB
    have hfB1 : HasType.{u} Γ (.fst (subst2 B A X)) .setType := by
      simpa [subst2_eq_psubst] using hasType_subst2 (Or.inr hPn) (Or.inl hη) hA hX hfstB
    have hfB2 : HasType.{u} Γ (.fst (subst2 B A' X')) .setType := by
      simpa [subst2_eq_psubst] using hasType_subst2 (Or.inr hPn) (Or.inl hη) hA' hX' hfstB
    have hsB1 : HasType.{u} Γ (.snd (subst2 B A X)) (setPow m) := by
      simpa [subst2_eq_psubst, psubst_setPow] using
        hasType_subst2 (Or.inr hPn) (Or.inl hη) hA hX hsndB
    have hsB2 : HasType.{u} Γ (.snd (subst2 B A' X')) (setPow m) := by
      simpa [subst2_eq_psubst, psubst_setPow] using
        hasType_subst2 (Or.inr hPn) (Or.inl hη) hA' hX' hsndB
    have hbij := hasType_bijExpr hfB1 hfB2
    have hidm := hasType_idSetPowExpr m hsB1 hsB2
    have hidm1 : HasType.{u} (.decl (bijExpr (.fst (subst2 B A X)) (.fst (subst2 B A' X'))) :: Γ)
        (shift 1 0 (idSetPowExpr m (.snd (subst2 B A X)) (.snd (subst2 B A' X')))) .setType := by
      simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hbij)) hidm
    have hpair : HasType.{u} Γ (buildSetPowTrans n A A' f η X (m + 1) B)
        (idSetPowExpr (m + 1) (subst2 B A X) (subst2 B A' X')) := by
      refine hasType_pair (Or.inl hbij) (Or.inl hidm1) ?_ ?_
      · simpa [subst2_eq_psubst] using htr0.1
      · simpa [subst0_shift_one, subst2_eq_psubst] using ihm.1
    refine ⟨hpair, fun ρ hρ θ_id hθ_id he1 he2 hid ↦ ?_⟩
    have h0 := (hasType_buildSetPowTrans_gen hA hA' hf hη hX hX' hX'eq 0 hfstB).2
      ρ hρ θ_id hθ_id he1 he2 hid
    have hm := ihm.2 ρ hρ θ_id hθ_id he1 he2 hid
    have hfst_eq1 : fstVal (evalElem ρ (subst2 B A X)) = evalElem ρ (subst2 (.fst B) A X) := by
      simp [subst2_eq_psubst]
    have hfst_eq2 : fstVal (evalElem ρ (subst2 B A' X')) = evalElem ρ (subst2 (.fst B) A' X') := by
      simp [subst2_eq_psubst]
    have hsnd_eq1 : sndVal (evalElem ρ (subst2 B A X)) = evalElem ρ (subst2 (.snd B) A X) := by
      simp [subst2_eq_psubst]
    have hsnd_eq2 : sndVal (evalElem ρ (subst2 B A' X')) = evalElem ρ (subst2 (.snd B) A' X') := by
      simp [subst2_eq_psubst]
    have hpair_ev : evalElem ρ (buildSetPowTrans n A A' f η X (m + 1) B) =
        valPair (evalElem ρ (transExpr n A A' f η X (.fst B)))
          (evalElem ρ (buildSetPowTrans n A A' f η X m (.snd B))) := by
      simp [buildSetPowTrans]
    rw [hpair_ev, isoTree_ofSetPow_succ, fstVal_valPair, sndVal_valPair, hfst_eq1, hfst_eq2,
      hsnd_eq1, hsnd_eq2, setPow_succ, isoOfTerm_sigma_of_isClassShape (by simp)]
    exact congrArg₂ IsoTree.pair h0 hm

/-- General `evalTransport` commutation with `subst0` for arbitrary well-formed `u : σ` and
set expression `s` in `.decl σ :: Γ`. -/
theorem evalTransport_subst0_of_wf {Γ : Ctx} {σ u s : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ)
    (hs : HasType.{u} (.decl σ :: Γ) s .setType)
    {θ : IsoEnv.{u}} (hθ : CtxIso Γ θ)
    {y : ZFSet.{u}} (hy : bttMem y (eval (IsoEnv.cons (isoOfTerm θ u σ) θ).env₁ s)) :
    evalTransport θ (subst0 u s) y = evalTransport (IsoEnv.cons (isoOfTerm θ u σ) θ) s y := by
  have hP := wfCtx_ctxParam hu.1
  have hgσ := isType_goodType hσ
  have hnc_u : isClassShape u = false := by
    by_contra hc
    have hc' : isClassShape u = true := by cases h' : isClassShape u <;> simp_all
    obtain ⟨θf, _, _, hfr⟩ := ctxParam_exists_fresh hP (ctxIso_sat hθ).1 {∅}
    have his := eval_isCls_eq_isClassShape u θf.env₂
    rw [hc'] at his
    cases hev : eval θf.env₂ u with
    | elem _ => rw [hev] at his; simp at his
    | cls _ =>
      have hm := hu.2.2.2 θf.env₂ hfr.1
      rw [show evalElem θf.env₂ u = ∅ by simp [evalElem_eq_toElem, hev]] at hm
      exact not_bttMem_empty_of_goodType hgσ hfr hm
  obtain ⟨k1, hk1⟩ := hu.1
  obtain ⟨k2, hk2⟩ := hu.2.1
  let k0 := max k1 k2
  have hSortU : ∀ p τ₀, walkClassType p σ = some τ₀ → stripSub τ₀ = .setType →
      GoodSet.{u} Γ (applyProjPath p u) := fun p τ₀ hw hst ↦
    (paramAt_proj_setGood (paramAt k0) u p
      (wfAt_mono (le_trans (le_max_left k1 k2) (Nat.le_succ k0)) _ hk1)
      (wfAt_mono (le_trans (le_max_right k1 k2) (Nat.le_succ k0)) _ hk2) fun ρ' hρ' ↦
        bttMem_followPath_of_walkClassType p σ τ₀ ρ' _ hw hst (hu.2.2.2 ρ' hρ')).1
  have ht := parametricity_typeIso hσ hu hθ
  have htv := isoOfTerm_vals (hu.2.2.2 _ (ctxIso_sat hθ).1) (hu.2.2.2 _ (ctxIso_sat hθ).2)
  refine evalTransport_subst0 (P := fun Γ' sub ↦ WfExpr.{u} Γ' sub)
    (fun _ _ _ _ ⟨k, hk⟩ hph ↦
      ⟨⟨k, (wfAt_projHead_subterms hk hph).1⟩, ⟨k, (wfAt_projHead_subterms hk hph).2⟩⟩)
    htv.1 htv.2 (hasType_setType_setShape hs) (hasType_setType_goodSet hs)
    (wfCtx_ctxParam hs.1) hs.2.1 (ctxIso_cons hθ ht)
    (fun Γ' d sub ρ' ⟨k, hk⟩ hsat hsp htail ↦
      (paramAt k).substEval (σ := σ) hk (ctxIso_sat hθ).1 hsat htail hnc_u hSortU hsp)
    (fun Γ' d sub ρ' ⟨k, hk⟩ hsat hsp htail ↦
      (paramAt k).substEval (σ := σ) hk (ctxIso_sat hθ).2 hsat htail hnc_u hSortU hsp)
    hy

/-- **Composition Identity for `Subst` and `Trans` (`main.tex:968-970`)**:
For `B : Set^m` in `Γ; α:Set^n; x:η[α]` and `s_τ : Set` in `Γ; β:Set^m`, with
`X' = Subst(Set^n, A, A', f_σ, η)(X)` and `f_τ = buildSetPowTrans n A A' f_σ η X m B`,
the syntactic bijections `Subst(Set^m, B[A, X], B[A', X'], f_τ, s_τ)` and
`Trans(Set^n, A, A', f_σ, η, X, s_τ[B[α, x]])` are equal in `Γ`. -/
theorem substExpr_comp_eq_transExpr {Γ : Ctx} {n m : ℕ} {A A' fσ η X B sτ : Expr}
    (hA : HasType.{u} Γ A (setPow n)) (hA' : HasType.{u} Γ A' (setPow n))
    (hf : HasType.{u} Γ fσ (idSetPowExpr n A A'))
    (hη : HasType.{u} (.decl (setPow n) :: Γ) η .setType)
    (hX : HasType.{u} Γ X (subst0 A η))
    (hB : HasType.{u} (.decl η :: .decl (setPow n) :: Γ) B (setPow m))
    (hsτ : HasType.{u} (.decl (setPow m) :: Γ) sτ .setType) :
    let X' := Expr.app (substExpr n A A' fσ η) X
    let fτ := buildSetPowTrans n A A' fσ η X m B
    Valid.{u} Γ (.eq (substExpr m (subst2 B A X) (subst2 B A' X') fτ sτ)
      (transExpr n A A' fσ η X (subst0 B (shift 2 1 sτ)))) := by
  intro X' fτ
  have hPn := isClass_setPow hA.1 n
  have hPm := isClass_setPow hA.1 m
  have hsu := hasType_substExpr_and_eval hA hA' hf hη
  have hηA : HasType.{u} Γ (subst0 A η) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn) hA hη
  have hηA' : HasType.{u} Γ (subst0 A' η) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn) hA' hη
  have hηA'1 : HasType.{u} (.decl (subst0 A η) :: Γ) (shift 1 0 (subst0 A' η)) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hηA)) hηA'
  have hX' : HasType.{u} Γ X' (subst0 A' η) := by
    simpa [X', subst0_shift_one] using hasType_app hηA hηA'1 (hasType_of_bijExpr hηA hηA' hsu.1) hX
  have hX'eq : ∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
      CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
      evalElem ρ X' = evalTransport
        (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ fσ)) θ_id)
        η (evalElem ρ X) := fun ρ hρ θ_id hθ_id he1 he2 hid ↦ by
    simp only [X', evalElem_eq_toElem, eval_app, SemVal.toElem_elem]
    rw [← evalElem_eq_toElem]
    exact hsu.2.1 ρ hρ θ_id hθ_id he1 he2 hid (evalElem ρ X) (hX.2.2.2 ρ hρ)
  have hfτ := hasType_buildSetPowTrans_gen hA hA' hf hη hX hX' hX'eq m hB
  have hB1 : HasType.{u} Γ (subst2 B A X) (setPow m) := by
    simpa [subst2_eq_psubst, psubst_setPow] using hasType_subst2 (Or.inr hPn) (Or.inl hη) hA hX hB
  have hB2 : HasType.{u} Γ (subst2 B A' X') (setPow m) := by
    simpa [subst2_eq_psubst, psubst_setPow] using hasType_subst2 (Or.inr hPn) (Or.inl hη) hA' hX' hB
  have hLHS := hasType_substExpr_and_eval hB1 hB2 hfτ.1 hsτ
  have hsτ2 : HasType.{u} (.decl (setPow m) :: .decl η :: .decl (setPow n) :: Γ)
      (shift 2 1 sτ) .setType := by
    have h := hasType_weaken_mid_append (Δ₀ := [.decl η, .decl (setPow n)])
      (Δ := [.decl (setPow m)]) hB.1 hsτ
    simpa [shift_setPow] using h
  have hsB : HasType.{u} (.decl η :: .decl (setPow n) :: Γ) (subst0 B (shift 2 1 sτ)) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr (isClass_setPow hB.1 m)) hB hsτ2
  have hRHS := hasType_transExpr_and_eval hA hA' hf hη hX hsB
  have hRHS1 : HasType.{u} Γ (transExpr n A A' fσ η X (subst0 B (shift 2 1 sτ)))
      (bijExpr (subst0 (subst2 B A X) sτ) (subst0 (subst2 B A' X') sτ)) := by
    simpa [X', subst2_subst0_shift21] using hRHS.1
  have hs1 : HasType.{u} Γ (subst0 (subst2 B A X) sτ) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPm) hB1 hsτ
  have hs2 : HasType.{u} Γ (subst0 (subst2 B A' X') sτ) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPm) hB2 hsτ
  have hbij := hasType_bijExpr hs1 hs2
  refine ⟨hasType_eq hbij hLHS.1 hRHS1, fun ρ hρ ↦ ?_⟩
  rw [eval_eq, SemVal.elem.injEq, valProp_eq_true]
  obtain ⟨S1, S2, hS1e, hS2e, hmfL⟩ := mem_semBijSet_of_hasType_bijExpr hs1 hs2 hLHS.1 hρ
  obtain ⟨S1', S2', hS1e', hS2e', hmfR⟩ := mem_semBijSet_of_hasType_bijExpr hs1 hs2 hRHS1 hρ
  rw [hS1e] at hS1e'; simp only [SemVal.elem.injEq, valSet_inj] at hS1e'; subst hS1e'
  rw [hS2e] at hS2e'; simp only [SemVal.elem.injEq, valSet_inj] at hS2e'; subst hS2e'
  obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hA.1).idIso ρ hρ
  refine ext_semPiSet (mem_semBijSet.mp hmfL).1 (mem_semBijSet.mp hmfR).1 fun y hy ↦ ?_
  have hym : bttMem y (eval ρ (subst0 (subst2 B A X) sτ)) := by
    rw [hS1e, bttMem_valSet]; exact hy
  have hL := hLHS.2.1 ρ hρ θ_id hθ_id he1 he2 hid y hym
  have hR := hRHS.2 ρ hρ θ_id hθ_id he1 he2 hid y (by rwa [subst2_subst0_shift21])
  rw [hL, hR]
  have hfm : evalElem ρ fσ ∈ idSetPowSem n (evalElem ρ A) (evalElem ρ A') := by
    have hm := hf.2.2.2 ρ hρ
    rw [eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ), bttMem_valSet] at hm; exact hm
  obtain ⟨htA, htv1, htv2⟩ := typeIso_ofSetPow_setPow n θ_id (evalElem ρ A) (evalElem ρ A')
    (evalElem ρ fσ) (he1.symm ▸ hA.2.2.2 ρ hρ) (he2.symm ▸ hA'.2.2.2 ρ hρ) hfm
  have hθσ : CtxIso (.decl η :: .decl (setPow n) :: Γ)
      (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
        (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ fσ))
          θ_id)) := by
    have hnη := isClassShape_false_of_bttMem_setType (hη.2.2.2 (Env.cons (evalElem ρ A) ρ)
      (sat_cons_decl.mpr ⟨hρ, hA.2.2.2 ρ hρ⟩))
    refine ctxIso_cons (ctxIso_cons hθ_id htA) ((typeIso_of_not_isClassShape hnη).mpr
      ⟨evalElem ρ X, evalElem ρ X', rfl, ?_, ?_, hX'eq ρ hρ θ_id hθ_id he1 he2 hid⟩)
    · have hm := hX.2.2.2 ρ hρ
      rw [eval_subst0_of_wf (Or.inr hPn) hA hη.2.1 hρ] at hm
      simpa [IsoEnv.env₁_cons, htv1, he1] using hm
    · have hm := hX'.2.2.2 ρ hρ
      rw [eval_subst0_of_wf (Or.inr hPn) hA' hη.2.1 hρ] at hm
      simpa [IsoEnv.env₂_cons, htv2, he2] using hm
  have htB : IsoTree.ofSetPow m (evalElem ρ (subst2 B A X)) (evalElem ρ (subst2 B A' X'))
      (evalElem ρ fτ) =
      isoOfTerm (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
        (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ fσ)) θ_id))
        B (setPow m) := hfτ.2 ρ hρ θ_id hθ_id he1 he2 hid
  have hy2 : bttMem y (eval (IsoEnv.cons (isoOfTerm (IsoEnv.cons (.fixed (evalElem ρ X)
      (evalElem ρ X')) (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A')
        (evalElem ρ fσ)) θ_id)) B (setPow m))
      (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
        (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ fσ))
          θ_id))).env₁ (shift 2 1 sτ)) := by
    have hv1 := (isoOfTerm_vals (hB.2.2.2 _ (ctxIso_sat hθσ).1) (hB.2.2.2 _ (ctxIso_sat hθσ).2)).1
    have hevB : evalElem (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
        (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ fσ))
          θ_id)).env₁ B = evalElem ρ (subst2 B A X) := by
      rw [evalElem_subst2_of_wf (Or.inr hPn) (Or.inl hη) hA hX hB.2.1 hρ]
      simp [IsoEnv.env₁_cons, htv1, he1]
    rw [eval_shift_at_eq 2 1 sτ (ρ₂ := Env.cons (evalElem ρ (subst2 B A X)) ρ) (fun k ↦ by
      cases k with
      | zero =>
        simp only [show ¬(1 ≤ 0) by decide, ↓reduceIte, IsoEnv.env₁_cons, Env.cons_zero]
        exact hv1.trans hevB
      | succ k => simp [IsoEnv.env₁_cons, he1])]
    rwa [eval_subst0_of_wf (Or.inr hPm) hB1 hsτ.2.1 hρ] at hym
  rw [evalTransport_subst0_of_wf (Or.inr (isClass_setPow hB.1 m)) hB hsτ2 hθσ hy2, ← htB]
  exact (evalTransport_shift_at_eq 2 1 sτ y
    (θ₂ := IsoEnv.cons (IsoTree.ofSetPow m (evalElem ρ (subst2 B A X))
      (evalElem ρ (subst2 B A' X')) (evalElem ρ fτ)) θ_id)
    (fun k ↦ by cases k <;> rfl)).symm

/-- Explicit syntactic transported isomorphism `f_τ` from `f_σ : Id(σ, N, N')` along `g : σ → τ`
(`main.tex:960-961`). -/
@[expose] def substIsoWitness (σ τ g N N' fσ : Expr) : Expr :=
  let Tσ := saTransformWF σ
  let Tτ := saTransformWF τ
  let η := Expr.sub Tσ.sig Tσ.ax
  let A := Expr.fst (subst0 N Tσ.toSA)
  let X := Expr.snd (subst0 N Tσ.toSA)
  let A' := Expr.fst (subst0 N' Tσ.toSA)
  let xσ := psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) Tσ.fromSA
  let gSA := subst0 (subst0 xσ (shift 2 1 g)) (shift 2 1 Tτ.toSA)
  buildSetPowTrans Tσ.sorts A A' fσ η X Tτ.sorts (.fst gSA)

/-- **Witness Soundness for Substitution (`main.tex:963`)**:
If `Γ ⊨ σ, τ : Class`, `Γ; x:σ ⊨ g : τ`, `Γ ⊨ N, N' : σ`, and `Γ ⊨ f_σ : Id(σ, N, N')`, then
`Γ ⊨ substIsoWitness σ τ g N N' f_σ : Id(τ, g[N], g[N'])`. -/
theorem hasType_substIsoWitness {Γ : Ctx} {σ τ g N N' fσ : Expr}
    (hσ : IsClass.{u} Γ σ) (hτ : IsClass.{u} Γ τ)
    (hg : HasType.{u} (.decl σ :: Γ) g (shift 1 0 τ))
    (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ fσ (idExpr σ N N')) :
    HasType.{u} Γ (substIsoWitness σ τ g N N' fσ) (idExpr τ (subst0 N g) (subst0 N' g)) := by
  obtain ⟨hsigσ, haxσ, htoσ, hfromσ⟩ := saTransformWF_wf hσ
  obtain ⟨hsigτ, haxτ, htoτ, _⟩ := saTransformWF_wf hτ
  set Tσ := saTransformWF σ
  set Tτ := saTransformWF τ
  set η := Expr.sub Tσ.sig Tσ.ax
  set A := Expr.fst (subst0 N Tσ.toSA)
  set X := Expr.snd (subst0 N Tσ.toSA)
  set A' := Expr.fst (subst0 N' Tσ.toSA)
  set X' := Expr.snd (subst0 N' Tσ.toSA)
  have hPn := isClass_setPow hσ.1 Tσ.sorts
  have hPm := isClass_setPow hτ.1 Tτ.sorts
  have hη : HasType.{u} (.decl (setPow Tσ.sorts) :: Γ) η .setType :=
    hasType_sub_set_uncond hsigσ haxσ
  have hTσ_sa : IsClass.{u} Γ Tσ.saClass :=
    isClass_sigma (Or.inr hPn) (Or.inl hη) (by simp [isClassShape_setPow])
  have hTτ_sa : IsClass.{u} Γ Tτ.saClass :=
    isClass_sigma (Or.inr hPm) (Or.inl (hasType_sub_set_uncond hsigτ haxτ))
      (by simp [isClassShape_setPow])
  obtain ⟨hNsa, hA, hX, _⟩ := hasType_sa_components hσ hN
  obtain ⟨hN'sa, hA', hX', _⟩ := hasType_sa_components hσ hN'
  have hf_sp : HasType.{u} Γ fσ (idSetPowExpr Tσ.sorts A A') :=
    hasType_sub_elim (hasType_idSetPowExpr Tσ.sorts hA hA').2.1 hf
  let Δ₂ : Ctx := [.decl η, .decl (setPow Tσ.sorts)]
  have hctx₂ : WfCtx.{u} (Δ₂ ++ Γ) := wfCtx_cons_decl (Or.inl hη)
  have hv1 : HasType.{u} (Δ₂ ++ Γ) (.var 1) (setPow Tσ.sorts) :=
    hasType_var_of_lookupVar hctx₂ (by simp [Δ₂, shift_setPow])
  have hv0 : HasType.{u} (Δ₂ ++ Γ) (.var 0) (shift 1 0 η) := hasType_var_zero (Or.inl hη)
  have hTσ_sa2 := isClass_weaken_append hctx₂ hTσ_sa
  have hstepSA := (wf_iff_wfStep (.expr (Δ₂ ++ Γ) (shift 2 0 Tσ.saClass))).mp hTσ_sa2.2.1
  have hpair : HasType.{u} (Δ₂ ++ Γ) (.pair (.var 1) (.var 0)) (shift 2 0 Tσ.saClass) := by
    rw [shift_sigma, shift_setPow] at hstepSA ⊢
    refine hasType_pair hstepSA.1 hstepSA.2 hv1 ?_
    rw [Nat.zero_add, subst0_var1_shift21]; exact hv0
  let xσ : Expr := psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) Tσ.fromSA
  have hxσ : HasType.{u} (Δ₂ ++ Γ) xσ (shift 2 0 σ) := by
    have h := hasType_psubst1 (Δ := Δ₂) (d := 2) rfl hctx₂ (Or.inr hTσ_sa) hpair hfromσ
    rwa [psubst1_shift_one] at h
  have hg2 : HasType.{u} (.decl (shift 2 0 σ) :: Δ₂ ++ Γ) (shift 2 1 g)
      (shift 1 0 (shift 2 0 τ)) := by
    have h := hasType_weaken_mid_append (Δ₀ := Δ₂) (Δ := [.decl σ]) hctx₂ hg
    simpa [Δ₂, shift_shift_comm_le 2 1 0 0 τ (Nat.zero_le 0)] using h
  have hσ2 : IsClass.{u} (Δ₂ ++ Γ) (shift 2 0 σ) := isClass_weaken_append hctx₂ hσ
  have hg' : HasType.{u} (Δ₂ ++ Γ) (subst0 xσ (shift 2 1 g)) (shift 2 0 τ) := by
    simpa [subst0_shift_one] using hasType_subst0 (Or.inr hσ2) hxσ hg2
  have htoτ2 : HasType.{u} (.decl (shift 2 0 τ) :: Δ₂ ++ Γ) (shift 2 1 Tτ.toSA)
      (shift 1 0 (shift 2 0 Tτ.saClass)) := by
    have h := hasType_weaken_mid_append (Δ₀ := Δ₂) (Δ := [.decl τ]) hctx₂ htoτ
    change HasType (.decl (shift 2 0 τ) :: Δ₂ ++ Γ) (shift 2 1 Tτ.toSA)
      (shift 2 1 (shift 1 0 Tτ.saClass)) at h
    rwa [shift_shift_comm_le 2 1 0 0 Tτ.saClass (Nat.zero_le 0)] at h
  have hτ2 : IsClass.{u} (Δ₂ ++ Γ) (shift 2 0 τ) := isClass_weaken_append hctx₂ hτ
  let gSA : Expr := subst0 (subst0 xσ (shift 2 1 g)) (shift 2 1 Tτ.toSA)
  have hgSA : HasType.{u} (Δ₂ ++ Γ) gSA (shift 2 0 Tτ.saClass) := by
    simpa only [subst0_shift_one] using hasType_subst0 (Or.inr hτ2) hg' htoτ2
  have hTτ_sa2 := isClass_weaken_append hctx₂ hTτ_sa
  have hstepTτ := (wf_iff_wfStep (.expr (Δ₂ ++ Γ) (shift 2 0 Tτ.saClass))).mp hTτ_sa2.2.1
  have hgSA' : HasType.{u} (Δ₂ ++ Γ) gSA
      (.sigma (setPow Tτ.sorts) (shift 2 1 (.sub Tτ.sig Tτ.ax))) := by
    simpa [shift_setPow] using hgSA
  have hB : HasType.{u} (.decl η :: .decl (setPow Tσ.sorts) :: Γ) (.fst gSA) (setPow Tτ.sorts) := by
    rw [shift_sigma, shift_setPow] at hstepTτ
    exact hasType_fst hstepTτ.1 hstepTτ.2 hgSA'
  have hX'eq : ∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
      CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
      evalElem ρ X' =
        evalTransport (IsoEnv.cons (IsoTree.ofSetPow Tσ.sorts (evalElem ρ A) (evalElem ρ A')
          (evalElem ρ fσ)) θ_id) η (evalElem ρ X) := fun ρ hρ θ_id hθ_id he1 he2 hid ↦ by
    have hmem := (bttMem_eval_idExpr_idIso hσ hN hN' hρ hθ_id he1 he2 hid (evalElem ρ fσ)).mp
      (hf.2.2.2 ρ hρ)
    rw [evalTransport_sub]; exact hmem.2.symm
  have hfτ := hasType_buildSetPowTrans_gen hA hA' hf_sp hη hX hX' hX'eq Tτ.sorts hB
  have hgN : HasType.{u} Γ (subst0 N g) τ := by
    simpa [subst0_shift_one] using hasType_subst0 (Or.inr hσ) hN hg
  have hgN' : HasType.{u} Γ (subst0 N' g) τ := by
    simpa [subst0_shift_one] using hasType_subst0 (Or.inr hσ) hN' hg
  have hidτ := hasType_idExpr hτ hgN hgN'
  have hgSA_eval : ∀ (M : Expr) (hM : HasType.{u} Γ M σ) (ρ : Env.{u}) (hρ : Sat Γ ρ),
      evalElem (Env.cons (evalElem ρ (.snd (subst0 M Tσ.toSA)))
        (Env.cons (evalElem ρ (.fst (subst0 M Tσ.toSA))) ρ)) gSA =
      evalElem ρ (subst0 (subst0 M g) Tτ.toSA) := fun M hM ρ hρ ↦ by
    obtain ⟨hMsa, hMA, hMX, _⟩ := hasType_sa_components hσ hM
    set ρ₂ := Env.cons (evalElem ρ (.snd (subst0 M Tσ.toSA)))
      (Env.cons (evalElem ρ (.fst (subst0 M Tσ.toSA))) ρ)
    have hρ₂ : Sat (Δ₂ ++ Γ) ρ₂ :=
      sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, hMA.2.2.2 ρ hρ⟩, by
        have hm := hMX.2.2.2 ρ hρ
        rwa [eval_subst0_of_wf (Or.inr hPn) hMA hη.2.1 hρ] at hm⟩
    have hxσ_ev : evalElem ρ₂ xσ = evalElem ρ M := by
      have hcore := saTransformWF_eq_core σ
      have hMsa_ev := evalElem_subst0_of_wf (Or.inr hσ) hM htoσ.2.1 hρ
      have hpM : valPair (evalElem ρ (.fst (subst0 M Tσ.toSA)))
          (evalElem ρ (.snd (subst0 M Tσ.toSA))) =
          evalElem (Env.cons (evalElem ρ M) ρ) (saTransform σ).toSA := by
        have hm := hMsa.2.2.2 ρ hρ
        rw [eval_sigma, bttMem_semSigma] at hm
        obtain ⟨a, b, hab, _, _⟩ := hm
        have hf : evalElem ρ (.fst (subst0 M Tσ.toSA)) = a := by
          rw [evalElem_fst]
          exact (congrArg fstVal hab).trans (fstVal_valPair a b)
        have hs : evalElem ρ (.snd (subst0 M Tσ.toSA)) = b := by
          rw [evalElem_snd]
          exact (congrArg sndVal hab).trans (sndVal_valPair a b)
        rw [hf, hs, ← hab, hMsa_ev, hcore.2.1]
      have hfrom_ev : evalElem ρ₂ xσ = evalElem (Env.cons (valPair
          (evalElem ρ (.fst (subst0 M Tσ.toSA)))
          (evalElem ρ (.snd (subst0 M Tσ.toSA)))) ρ) Tσ.fromSA := by
        have h := eval_psubst1_of_wf (Δ := Δ₂) (d := 2) rfl hctx₂ (Or.inr hTσ_sa) hpair
          hfromσ.2.1 hρ₂
        have hrhs := congrArg SemVal.toElem h
        change evalElem ρ₂ xσ = _ at hrhs
        have htail : (fun j ↦ ρ₂ (2 + j)) = ρ := by
          funext j; rw [Nat.add_comm]; rfl
        have hpair_ev : evalElem ρ₂ (.pair (.var 1) (.var 0)) =
            valPair (evalElem ρ (.fst (subst0 M Tσ.toSA)))
              (evalElem ρ (.snd (subst0 M Tσ.toSA))) := by
          simp [ρ₂]
        rw [hrhs, htail, ← evalElem_eq_toElem, hpair_ev]
      rw [hfrom_ev, hpM, hcore.2.2]
      exact ((eval_sa_equiv σ ρ hσ.2.2).1 (evalElem ρ M) (hM.2.2.2 ρ hρ)).2
    have hg'_ev : evalElem ρ₂ (subst0 xσ (shift 2 1 g)) = evalElem ρ (subst0 M g) := by
      rw [evalElem_subst0_of_wf (Or.inr hσ2) hxσ hg2.2.1 hρ₂, hxσ_ev,
        evalElem_subst0_of_wf (Or.inr hσ) hM hg.2.1 hρ]
      exact congrArg SemVal.toElem (eval_shift_at_eq 2 1 g (ρ₂ := Env.cons (evalElem ρ M) ρ)
        fun k ↦ by cases k with | zero => rfl | succ k => rfl)
    rw [evalElem_subst0_of_wf (Or.inr hτ2) hg' htoτ2.2.1 hρ₂, hg'_ev,
      evalElem_subst0_of_wf (Or.inr hτ)
        (by simpa [subst0_shift_one] using hasType_subst0 (Or.inr hσ) hM hg) htoτ.2.1 hρ]
    exact congrArg SemVal.toElem (eval_shift_at_eq 2 1 Tτ.toSA
      (ρ₂ := Env.cons (evalElem ρ (subst0 M g)) ρ)
      fun k ↦ by cases k with | zero => rfl | succ k => rfl)
  refine ⟨hN.1, hfτ.1.2.1, hidτ.2.1, fun ρ hρ ↦ ?_⟩
  obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hN.1).idIso ρ hρ
  rw [bttMem_eval_idExpr_idIso hτ hgN hgN' hρ hθ_id he1 he2 hid]
  have hfm : evalElem ρ fσ ∈ idSetPowSem Tσ.sorts (evalElem ρ A) (evalElem ρ A') := by
    have hm := hf_sp.2.2.2 ρ hρ
    rw [eval_idSetPowExpr Tσ.sorts (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ), bttMem_valSet] at hm; exact hm
  obtain ⟨htA, htv1, htv2⟩ := typeIso_ofSetPow_setPow Tσ.sorts θ_id (evalElem ρ A) (evalElem ρ A')
    (evalElem ρ fσ) (he1.symm ▸ hA.2.2.2 ρ hρ) (he2.symm ▸ hA'.2.2.2 ρ hρ) hfm
  let θσ : IsoEnv.{u} := IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
    (IsoEnv.cons (IsoTree.ofSetPow Tσ.sorts (evalElem ρ A) (evalElem ρ A') (evalElem ρ fσ)) θ_id)
  have hθσ : CtxIso (Δ₂ ++ Γ) θσ := by
    have hnη := isClassShape_false_of_bttMem_setType (hη.2.2.2 (Env.cons (evalElem ρ A) ρ)
      (sat_cons_decl.mpr ⟨hρ, hA.2.2.2 ρ hρ⟩))
    refine ctxIso_cons (ctxIso_cons hθ_id htA) ((typeIso_of_not_isClassShape hnη).mpr
      ⟨evalElem ρ X, evalElem ρ X', rfl, ?_, ?_, hX'eq ρ hρ θ_id hθ_id he1 he2 hid⟩)
    · have hm := hX.2.2.2 ρ hρ
      rw [eval_subst0_of_wf (Or.inr hPn) hA hη.2.1 hρ] at hm
      simpa only [IsoEnv.env₁_cons, htv1, he1] using hm
    · have hm := hX'.2.2.2 ρ hρ
      rw [eval_subst0_of_wf (Or.inr hPn) hA' hη.2.1 hρ] at hm
      simpa only [IsoEnv.env₂_cons, htv2, he2] using hm
  have hθ1 : θσ.env₁ = Env.cons (evalElem ρ X) (Env.cons (evalElem ρ A) ρ) := by
    simp [θσ, IsoEnv.env₁_cons, htv1, he1]
  have hθ2 : θσ.env₂ = Env.cons (evalElem ρ X') (Env.cons (evalElem ρ A') ρ) := by
    simp [θσ, IsoEnv.env₂_cons, htv2, he2]
  have hg1 : evalElem θσ.env₁ gSA = evalElem ρ (subst0 (subst0 N g) Tτ.toSA) := by
    rw [hθ1]; exact hgSA_eval N hN ρ hρ
  have hg2' : evalElem θσ.env₂ gSA = evalElem ρ (subst0 (subst0 N' g) Tτ.toSA) := by
    rw [hθ2]; exact hgSA_eval N' hN' ρ hρ
  have hB1_eq : evalElem ρ (subst2 (.fst gSA) A X) =
      evalElem ρ (.fst (subst0 (subst0 N g) Tτ.toSA)) := by
    rw [evalElem_subst2_of_wf (Or.inr hPn) (Or.inl hη) hA hX hB.2.1 hρ, ← hθ1,
      evalElem_fst, evalElem_fst]
    exact congrArg fstVal hg1
  have hB2_eq : evalElem ρ (subst2 (.fst gSA) A' X') =
      evalElem ρ (.fst (subst0 (subst0 N' g) Tτ.toSA)) := by
    rw [evalElem_subst2_of_wf (Or.inr hPn) (Or.inl hη) hA' hX' hB.2.1 hρ, ← hθ2,
      evalElem_fst, evalElem_fst]
    exact congrArg fstVal hg2'
  have hfτ_mem : evalElem ρ (substIsoWitness σ τ g N N' fσ) ∈
      idSetPowSem Tτ.sorts (evalElem ρ (.fst (subst0 (subst0 N g) Tτ.toSA)))
        (evalElem ρ (.fst (subst0 (subst0 N' g) Tτ.toSA))) := by
    have hm := hfτ.1.2.2.2 ρ hρ
    have hB1t : HasType.{u} Γ (subst2 (.fst gSA) A X) (setPow Tτ.sorts) := by
      simpa [subst2_eq_psubst, psubst_setPow] using hasType_subst2 (Or.inr hPn) (Or.inl hη) hA hX hB
    have hB2t : HasType.{u} Γ (subst2 (.fst gSA) A' X') (setPow Tτ.sorts) := by
      simpa [subst2_eq_psubst,
        psubst_setPow] using hasType_subst2 (Or.inr hPn) (Or.inl hη) hA' hX' hB
    rw [eval_idSetPowExpr Tτ.sorts (hB1t.2.2.2 ρ hρ) (hB2t.2.2.2 ρ hρ), bttMem_valSet,
      hB1_eq, hB2_eq] at hm
    exact hm
  refine ⟨hfτ_mem, ?_⟩
  have hparam := parametricity_typeIso (Or.inr hTτ_sa2) hgSA hθσ
  rw [shift_sigma, shift_setPow, show numVars Δ₂ = 2 from rfl, Nat.zero_add] at hparam
  have hsh_sa : (isClassShape (setPow Tτ.sorts) ||
      isClassShape (shift 2 1 (.sub Tτ.sig Tτ.ax))) = true := by
    simp [isClassShape_setPow]
  rw [typeIso_sigma_of_isClassShape hsh_sa, isoOfTerm_sigma_of_isClassShape hsh_sa] at hparam
  obtain ⟨t1, t2, hpair_eq, _, ht2⟩ := hparam
  simp only [IsoTree.pair.injEq] at hpair_eq
  obtain ⟨rfl, rfl⟩ := hpair_eq
  have hnητ : isClassShape (shift 2 1 (.sub Tτ.sig Tτ.ax)) = false := by
    rw [isClassShape_shift, isClassShape_sub]
    exact isClassShape_false_of_bttMem_setType
      (hsigτ.2.2.2 (Env.cons (evalElem ρ (.fst (subst0 (subst0 N g) Tτ.toSA))) ρ)
        (sat_cons_decl.mpr ⟨hρ, (hasType_sa_components hτ hgN).2.1.2.2.2 ρ hρ⟩))
  rw [isoOfTerm_of_not_isClassShape hnητ, typeIso_of_not_isClassShape hnητ] at ht2
  obtain ⟨y1, y2, hfx, _, _, htr⟩ := ht2
  simp only [IsoTree.fixed.injEq] at hfx
  rw [← hfx.1, ← hfx.2, evalTransport_shift_at_eq 2 1 (.sub Tτ.sig Tτ.ax) _
    (θ₂ := IsoEnv.cons (isoOfTerm θσ (.fst gSA) (setPow Tτ.sorts)) θ_id)
    (fun k ↦ by cases k <;> rfl), evalTransport_sub] at htr
  have htB : isoOfTerm θσ (.fst gSA) (setPow Tτ.sorts) =
      IsoTree.ofSetPow Tτ.sorts (evalElem ρ (.fst (subst0 (subst0 N g) Tτ.toSA)))
        (evalElem ρ (.fst (subst0 (subst0 N' g) Tτ.toSA)))
        (evalElem ρ (substIsoWitness σ τ g N N' fσ)) := by
    have h := hfτ.2 ρ hρ θ_id hθ_id he1 he2 hid
    rw [hB1_eq, hB2_eq] at h; exact h.symm
  have hy1_eq : evalElem θσ.env₁ (.snd gSA) = evalElem ρ (.snd (subst0 (subst0 N g) Tτ.toSA)) := by
    rw [evalElem_snd, evalElem_snd]
    exact congrArg sndVal hg1
  have hy2_eq : evalElem θσ.env₂ (.snd gSA) =
      evalElem ρ (.snd (subst0 (subst0 N' g) Tτ.toSA)) := by
    rw [evalElem_snd, evalElem_snd]
    exact congrArg sndVal hg2'
  rw [htB, hy1_eq, hy2_eq] at htr
  exact htr.symm

/-- **Main Theorem — Soundness of the Substitution of Isomorphics (`main.tex:786-792`)**:
If `Γ ⊨ σ : Class`, `Γ ⊨ τ : Class`, `Γ; x:σ ⊨ g[x] : τ`, `Γ ⊨ N, N' : σ`, and `Γ ⊨ N =_σ N'`,
then `Γ ⊨ g[N] =_τ g[N']`. -/
theorem soundness_of_substitution {Γ : Ctx} {σ τ g N N' : Expr}
    (hσ : IsClass.{u} Γ σ) (hτ : IsClass.{u} Γ τ)
    (hg : HasType.{u} (.decl σ :: Γ) g (shift 1 0 τ))
    (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hiso : Valid.{u} Γ (.isoEq σ N N')) :
    Valid.{u} Γ (.isoEq τ (subst0 N g) (subst0 N' g)) := by
  have hgN : HasType.{u} Γ (subst0 N g) τ := by
    simpa [subst0_shift_one] using hasType_subst0 (Or.inr hσ) hN hg
  have hgN' : HasType.{u} Γ (subst0 N' g) τ := by
    simpa [subst0_shift_one] using hasType_subst0 (Or.inr hσ) hN' hg
  refine ⟨hasType_isoEq hτ hgN hgN', fun ρ hρ ↦ ?_⟩
  obtain ⟨t, ht, hv1, hv2⟩ :=
    (eval_isoEq_eq_true_iff_exists_typeIso hσ.2.2 (hN.2.2.2 ρ hρ) (hN'.2.2.2 ρ hρ)).mp
      (hiso.2 ρ hρ)
  obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hσ.1).idIso ρ hρ
  have ht' : TypeIso θ_id σ t := (typeIso_ofEnv_iff_idIso hσ hθ_id he1 hid).mp ht
  have htg := parametricity_typeIso (Or.inr (isClass_weaken_decl (wfCtx_cons_decl (Or.inr hσ)) hτ))
    hg (ctxIso_cons hθ_id ht')
  have htg_shift : TypeIso θ_id τ (isoOfTerm (IsoEnv.cons t θ_id) g (shift 1 0 τ)) := by
    simpa [typeIso_shift_one] using htg
  have htg_env : TypeIso (IsoEnv.ofEnv ρ) τ (isoOfTerm (IsoEnv.cons t θ_id) g (shift 1 0 τ)) :=
    (typeIso_ofEnv_iff_idIso hτ hθ_id he1 hid).mpr htg_shift
  have hvals := isoOfTerm_vals (hg.2.2.2 _ (ctxIso_sat (ctxIso_cons hθ_id ht')).1)
    (hg.2.2.2 _ (ctxIso_sat (ctxIso_cons hθ_id ht')).2)
  rw [eval_isoEq_eq_true_iff_exists_typeIso hτ.2.2 (hgN.2.2.2 ρ hρ) (hgN'.2.2.2 ρ hρ)]
  refine ⟨isoOfTerm (IsoEnv.cons t θ_id) g (shift 1 0 τ), htg_env, ?_, ?_⟩
  · rw [hvals.1, evalElem_subst0_of_wf (Or.inr hσ) hN hg.2.1 hρ]
    simp [IsoEnv.env₁_cons, hv1, he1]
  · rw [hvals.2, evalElem_subst0_of_wf (Or.inr hσ) hN' hg.2.1 hρ]
    simp [IsoEnv.env₂_cons, hv2, he2]

/-- **Boolean Substitution of Isomorphics**:
If `Γ ⊨ σ : Class`, `Γ; x:σ ⊨ φ[x] : Bool`, `Γ ⊨ N, N' : σ`, and `Γ ⊨ N =_σ N'`,
then `Γ ⊨ φ[N] ↔ φ[N']`. -/
theorem soundness_of_substitution_bool {Γ : Ctx} {σ φ N N' : Expr}
    (hσ : IsClass.{u} Γ σ) (hφ : HasType.{u} (.decl σ :: Γ) φ .boolType)
    (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hiso : Valid.{u} Γ (.isoEq σ N N')) :
    Valid.{u} Γ (.iffE (subst0 N φ) (subst0 N' φ)) := by
  have hφN : HasType.{u} Γ (subst0 N φ) .boolType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hσ) hN hφ
  have hφN' : HasType.{u} Γ (subst0 N' φ) .boolType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hσ) hN' hφ
  refine ⟨hasType_iffE hφN hφN', fun ρ hρ ↦ ?_⟩
  obtain ⟨t, ht, hv1, hv2⟩ :=
    (eval_isoEq_eq_true_iff_exists_typeIso hσ.2.2 (hN.2.2.2 ρ hρ) (hN'.2.2.2 ρ hρ)).mp
      (hiso.2 ρ hρ)
  obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hσ.1).idIso ρ hρ
  have ht' : TypeIso θ_id σ t := (typeIso_ofEnv_iff_idIso hσ hθ_id he1 hid).mp ht
  have heq := parametricity_bool hφ (ctxIso_cons hθ_id ht')
  rw [eval_iffE, SemVal.elem.injEq, valProp_eq_true,
    eval_subst0_of_wf (Or.inr hσ) hN hφ.2.1 hρ, eval_subst0_of_wf (Or.inr hσ) hN' hφ.2.1 hρ]
  have h1 : Env.cons (evalElem ρ N) ρ = (IsoEnv.cons t θ_id).env₁ := by
    simp [IsoEnv.env₁_cons, hv1, he1]
  have h2 : Env.cons (evalElem ρ N') ρ = (IsoEnv.cons t θ_id).env₂ := by
    simp [IsoEnv.env₂_cons, hv2, he2]
  rw [h1, h2, heq]

/-- **Set-Level Substitution of Isomorphics**:
If `Γ ⊨ σ : Class`, `Γ; x:σ ⊨ s[x] : Set`, `Γ ⊨ N, N' : σ`, and `Γ ⊨ N =_σ N'`,
then `Γ ⊨ s[N] =_Set s[N']` (equivalently, `∃ f : Bi[s[N], s[N']], true`). -/
theorem soundness_of_substitution_set {Γ : Ctx} {σ s N N' : Expr}
    (hσ : IsClass.{u} Γ σ) (hs : HasType.{u} (.decl σ :: Γ) s .setType)
    (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hiso : Valid.{u} Γ (.isoEq σ N N')) :
    Valid.{u} Γ (.isoEq .setType (subst0 N s) (subst0 N' s)) :=
  soundness_of_substitution hσ (isClass_setType hσ.1) hs hN hN' hiso

end SoundnessOfSubstitution

section NonDegenerateWitness

/-- Non-degenerate witness instantiating `hasType_substIsoWitness`, `soundness_of_substitution`,
and `valid_isoEq_iff_exists_idExpr` on the forgetful functor `Group → Magma` over the concrete
2-element cyclic group `ℤ/2ℤ` (`z2GroupVal`). -/
theorem soundness_of_substitution_group_witness :
    let Γ : Ctx := [.decl groupClass]
    let g : Expr := .var 0
    Sat Γ (Env.cons z2GroupVal (fun _ ↦ ∅)) ∧
    HasType.{u} Γ (substIsoWitness groupClass magmaClass g (.var 0) (.var 0)
        (reflIsoExpr groupClass (.var 0)))
      (idExpr magmaClass (subst0 (.var 0) g) (subst0 (.var 0) g)) ∧
    Valid.{u} Γ (.isoEq magmaClass (subst0 (.var 0) g) (subst0 (.var 0) g)) := by
  intro Γ g
  have hG0 := isClass_group wfCtx_nil.{u}
  have hctx := wfCtx_cons_decl (Or.inr hG0)
  have hG := isClass_group hctx
  have hM := isClass_magma hctx
  have hctx2 := wfCtx_cons_decl (Or.inr hG)
  have hv0 : HasType.{u} Γ (.var 0) groupClass := by
    simpa [Γ, groupClass_eq, magmaClass_eq, groupAxioms_eq] using hasType_var_zero (Or.inr hG0)
  have hg : HasType.{u} (.decl groupClass :: Γ) g (shift 1 0 magmaClass) := by
    have hv := hasType_var_zero (Or.inr hG)
    have hM1 : IsClass.{u} (.decl groupClass :: Γ) (shift 1 0 magmaClass) :=
      isClass_weaken_decl hctx2 hM
    refine ⟨hctx2, hv.2.1, hM1.2.1, fun ρ hρ ↦ ?_⟩
    have hm := hρ.2; rw [groupClass_eq, eval_sub, bttMem_semSub] at hm
    have hsh : eval ρ (shift 1 0 magmaClass) = eval ρ.tail magmaClass := by
      rw [eval_shift_one_eq_dropAt]; rfl
    rw [hsh]; simpa [g] using hm.1
  have hsat : Sat Γ (Env.cons z2GroupVal (fun _ ↦ ∅)) :=
    sat_cons_decl.mpr ⟨trivial, z2GroupVal_mem_groupClass (fun _ ↦ ∅)⟩
  refine ⟨hsat,
    hasType_substIsoWitness hG hM hg hv0 hv0 (hasType_reflIsoExpr hG hv0),
    soundness_of_substitution hG hM hg hv0 hv0 (isoEq_refl hG hv0)⟩

end NonDegenerateWitness

end

end Papers.arxiv_2104_08958
