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

public import Papers.arxiv_2104_08958.WellFormed

/-!
# Tagged ZFC Bijection Algebra, Tuple Fragment, and SA Commutation

This module establishes the foundational semantic lemmas linking syntax, tagged ZFC bijections,
parallel substitution, and the signature-axiom (SA) transformation of Section 3.4 of
David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
Isomorphism* (`arXiv:2104.08958`).

## Main definitions

- `tagFresh`: fresh von Neumann tag (`4`) disjoint from all four BTT value tags.
- `idSetPowId`, `idSetPowInv`, `idSetPowComp`: groupoid operations on `idSetPowSem`.
- `IsTupleExpr`: syntactic fragment built from variables, Boolean literals, pairs, and projections.
- `ClosedUnder`: de Bruijn free-variable bound predicate.

## Main results

- `exists_fresh_bij`: for any sets `A, B`, there exists a bijection `f ∈ semBijSet A A'` whose
  codomain `A'` is disjoint from `B` and from all tagged Booleans, pairs, functions, and sets.
- `saTransform_psubst`: commutation of `saTransform` with arbitrary non-class substitutions.
- `eval_psubst_of_isoDepth_zero`: general parallel substitution law for `isoDepth = 0` expressions.
- `eval_psubst_of_isTuple`: parallel substitution law for all tuple-expression substitutions
  (including all variable renamings and `swap01`) at arbitrary `isoDepth`.
- `eval_sa_equiv`: full semantic round-trip and membership equivalence between any class expression
  `σ` (`isClassShape σ = true`) and its signature-axiom transform `(saTransform σ).saClass`.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1, 3.4, and 4.1.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section IdSetPowAlgebra

/-- Identity tuple of bijections in `idSetPowSem n A A`. -/
noncomputable def idSetPowId : (n : ℕ) → ZFSet.{u} → ZFSet.{u}
  | 0, A => idBij (unSetVal A)
  | n + 1, A => valPair (idBij (unSetVal (fstVal A))) (idSetPowId n (sndVal A))

/-- Inverse tuple of bijections in `idSetPowSem n A₂ A₁`. -/
noncomputable def idSetPowInv : (n : ℕ) → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
  | 0, A₁, A₂, f => invBij (unSetVal A₁) (unSetVal A₂) f
  | n + 1, A₁, A₂, f =>
    valPair (invBij (unSetVal (fstVal A₁)) (unSetVal (fstVal A₂)) (fstVal f))
      (idSetPowInv n (sndVal A₁) (sndVal A₂) (sndVal f))

/-- Composition of two tuples of bijections in `idSetPowSem n A₁ A₃`. -/
noncomputable def idSetPowComp : (n : ℕ) → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
  | 0, A₁, f, g => compBij (unSetVal A₁) f g
  | n + 1, A₁, f, g =>
    valPair (compBij (unSetVal (fstVal A₁)) (fstVal f) (fstVal g))
      (idSetPowComp n (sndVal A₁) (sndVal f) (sndVal g))

/-- Characterization of `bttMem A (eval ρ (setPow n))`. -/
theorem bttMem_eval_setPow : ∀ (n : ℕ) (ρ : Env.{u}) (A : ZFSet.{u}),
    bttMem A (eval ρ (setPow n)) ↔
      match n with
      | 0 => ∃ S, A = valSet S
      | n + 1 => ∃ S B, A = valPair (valSet S) B ∧ bttMem B (eval ρ (setPow n))
  | 0, ρ, A => by simp [setPow, bttMem_semSett]
  | n + 1, ρ, A => by
    simp only [setPow, prodE, eval_sigma, eval_setType, eval_shift_one, bttMem_semSigma]
    constructor
    · rintro ⟨a, b, rfl, ha, hb⟩
      obtain ⟨S, rfl⟩ := (bttMem_semSett _).mp ha
      exact ⟨S, b, rfl, hb⟩
    · rintro ⟨S, B, rfl, hB⟩
      exact ⟨valSet S, B, rfl, (bttMem_semSett _).mpr ⟨S, rfl⟩, hB⟩

/-- `idSetPowId n A` belongs to `idSetPowSem n A A`. -/
theorem idSetPowId_mem : ∀ (n : ℕ) (A : ZFSet.{u}), idSetPowId n A ∈ idSetPowSem n A A
  | 0, A => idBij_mem_semBijSet (unSetVal A)
  | n + 1, A =>
    mem_semSigmaSet.mpr ⟨idBij (unSetVal (fstVal A)), idBij_mem_semBijSet _,
      idSetPowId n (sndVal A), idSetPowId_mem n (sndVal A), rfl⟩

/-- `idSetPowInv n A₁ A₂ f` belongs to `idSetPowSem n A₂ A₁`. -/
theorem idSetPowInv_mem : ∀ (n : ℕ) {A₁ A₂ f : ZFSet.{u}},
    f ∈ idSetPowSem n A₁ A₂ → idSetPowInv n A₁ A₂ f ∈ idSetPowSem n A₂ A₁
  | 0, _, _, _, hf => invBij_mem_semBijSet hf
  | n + 1, A₁, A₂, f, hf => by
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := mem_semSigmaSet.mp hf
    simp only [idSetPowInv, fstVal_valPair, sndVal_valPair]
    exact mem_semSigmaSet.mpr ⟨_, invBij_mem_semBijSet hf₁, _, idSetPowInv_mem n hf₂, rfl⟩

/-- `idSetPowComp n A₁ f g` belongs to `idSetPowSem n A₁ A₃`. -/
theorem idSetPowComp_mem : ∀ (n : ℕ) {A₁ A₂ A₃ f g : ZFSet.{u}},
    f ∈ idSetPowSem n A₁ A₂ → g ∈ idSetPowSem n A₂ A₃ →
      idSetPowComp n A₁ f g ∈ idSetPowSem n A₁ A₃
  | 0, _, _, _, _, _, hf, hg => compBij_mem_semBijSet hf hg
  | n + 1, A₁, A₂, A₃, f, g, hf, hg => by
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := mem_semSigmaSet.mp hf
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := mem_semSigmaSet.mp hg
    simp only [idSetPowComp, fstVal_valPair, sndVal_valPair]
    exact mem_semSigmaSet.mpr ⟨_, compBij_mem_semBijSet hf₁ hg₁,
      _, idSetPowComp_mem n hf₂ hg₂, rfl⟩

/-- `val₁` of `IsoTree.ofSetPow` equals `A₁` whenever `A₁ ∈ setPow n`. -/
theorem IsoTree.val₁_ofSetPow : ∀ (n : ℕ) {ρ : Env.{u}} {A₁ A₂ f : ZFSet.{u}},
    bttMem A₁ (eval ρ (setPow n)) → (IsoTree.ofSetPow n A₁ A₂ f).val₁ = A₁
  | 0, ρ, A₁, _, _, hA => by
    obtain ⟨S, rfl⟩ := (bttMem_eval_setPow 0 ρ A₁).mp hA
    simp
  | n + 1, ρ, A₁, A₂, f, hA => by
    obtain ⟨S, B, rfl, hB⟩ := (bttMem_eval_setPow (n + 1) ρ A₁).mp hA
    simp only [isoTree_ofSetPow_succ, isoTree_val₁_sort, isoTree_val₁_pair, fstVal_valPair,
      sndVal_valPair, unSetVal_valSet]
    exact congrArg (valPair (valSet S)) (IsoTree.val₁_ofSetPow n hB)

/-- `val₂` of `IsoTree.ofSetPow` equals `A₂` whenever `A₂ ∈ setPow n`. -/
theorem IsoTree.val₂_ofSetPow : ∀ (n : ℕ) {ρ : Env.{u}} {A₁ A₂ f : ZFSet.{u}},
    bttMem A₂ (eval ρ (setPow n)) → (IsoTree.ofSetPow n A₁ A₂ f).val₂ = A₂
  | 0, ρ, _, A₂, _, hA => by
    obtain ⟨S, rfl⟩ := (bttMem_eval_setPow 0 ρ A₂).mp hA
    simp
  | n + 1, ρ, A₁, A₂, f, hA => by
    obtain ⟨S, B, rfl, hB⟩ := (bttMem_eval_setPow (n + 1) ρ A₂).mp hA
    simp only [isoTree_ofSetPow_succ, isoTree_val₂_sort, isoTree_val₂_pair, fstVal_valPair,
      sndVal_valPair, unSetVal_valSet]
    exact congrArg (valPair (valSet S)) (IsoTree.val₂_ofSetPow n hB)

/-- `symm` commutes with `IsoTree.ofSetPow` and `idSetPowInv`. -/
theorem IsoTree.symm_ofSetPow : ∀ (n : ℕ) (A₁ A₂ f : ZFSet.{u}),
    (IsoTree.ofSetPow n A₁ A₂ f).symm = IsoTree.ofSetPow n A₂ A₁ (idSetPowInv n A₁ A₂ f)
  | 0, _, _, _ => rfl
  | n + 1, A₁, A₂, f => by
    simp only [IsoTree.ofSetPow, IsoTree.symm, idSetPowInv, fstVal_valPair, sndVal_valPair]
    exact congrArg (IsoTree.pair _) (IsoTree.symm_ofSetPow n (sndVal A₁) (sndVal A₂) (sndVal f))

/-- `trans` commutes with `IsoTree.ofSetPow` and `idSetPowComp`. -/
theorem IsoTree.trans_ofSetPow : ∀ (n : ℕ) (A₁ A₂ A₃ f g : ZFSet.{u}),
    (IsoTree.ofSetPow n A₁ A₂ f).trans (IsoTree.ofSetPow n A₂ A₃ g) =
      IsoTree.ofSetPow n A₁ A₃ (idSetPowComp n A₁ f g)
  | 0, _, _, _, _, _ => rfl
  | n + 1, A₁, A₂, A₃, f, g => by
    simp only [IsoTree.ofSetPow, IsoTree.trans, idSetPowComp, fstVal_valPair, sndVal_valPair]
    exact congrArg (IsoTree.pair _)
      (IsoTree.trans_ofSetPow n (sndVal A₁) (sndVal A₂) (sndVal A₃) (sndVal f) (sndVal g))

end IdSetPowAlgebra

section TupleAndClosedness

/-- Syntactic fragment built purely from variables, Boolean literals, pairs, and projections.
Substitutions into this fragment commute unconditionally with `eval` at arbitrary `isoDepth`. -/
@[expose] def IsTupleExpr : Expr → Prop
  | .var _ => True
  | .boolLit _ => True
  | .pair a b => IsTupleExpr a ∧ IsTupleExpr b
  | .fst e => IsTupleExpr e
  | .snd e => IsTupleExpr e
  | _ => False

/-- Every variable is a tuple expression. -/
@[simp] theorem isTupleExpr_var (i : ℕ) : IsTupleExpr (.var i) := trivial

/-- Every Boolean literal is a tuple expression. -/
@[simp] theorem isTupleExpr_boolLit (b : Bool) : IsTupleExpr (.boolLit b) := trivial

/-- `IsTupleExpr` on `.pair`. -/
theorem isTupleExpr_pair_iff (a b : Expr) :
    IsTupleExpr (.pair a b) ↔ IsTupleExpr a ∧ IsTupleExpr b := Iff.rfl

/-- `IsTupleExpr` on `.fst`. -/
@[simp] theorem isTupleExpr_fst_iff (e : Expr) : IsTupleExpr (.fst e) ↔ IsTupleExpr e := Iff.rfl

/-- `IsTupleExpr` on `.snd`. -/
@[simp] theorem isTupleExpr_snd_iff (e : Expr) : IsTupleExpr (.snd e) ↔ IsTupleExpr e := Iff.rfl

/-- Predicate stating that every free variable index of `e` is strictly less than `c`. -/
def ClosedUnder : ℕ → Expr → Prop
  | c, .var i => i < c
  | _, .setType | _, .boolType | _, .boolLit _ => True
  | c, .sigma a b | c, .pi a b | c, .lam a b | c, .sub a b
  | c, .forallE a b | c, .existsE a b | c, .theE a b =>
      ClosedUnder c a ∧ ClosedUnder (c + 1) b
  | c, .pair a b | c, .app a b | c, .eq a b | c, .orE a b
  | c, .andE a b | c, .impE a b | c, .iffE a b => ClosedUnder c a ∧ ClosedUnder c b
  | c, .fst e | c, .snd e | c, .notE e => ClosedUnder c e
  | c, .isoEq a b d => ClosedUnder c a ∧ ClosedUnder c b ∧ ClosedUnder c d

/-- `IsTupleExpr` implies `isClassShape = false`. -/
theorem isClassShape_of_isTupleExpr {e : Expr} (h : IsTupleExpr e) : isClassShape e = false := by
  cases e <;> simp [IsTupleExpr] at h <;> rfl

/-- `IsTupleExpr` implies `isoDepth = 0`. -/
theorem isoDepth_of_isTupleExpr {e : Expr} (h : IsTupleExpr e) : isoDepth e = 0 := by
  induction e with
  | var _ | boolLit _ => rfl
  | pair a b iha ihb => simp [iha h.1, ihb h.2]
  | fst _ ih | snd _ ih => exact ih h
  | _ => exact False.elim h

/-- `IsTupleExpr` is preserved by `shift`. -/
theorem isTupleExpr_shift (d c : ℕ) {e : Expr} (h : IsTupleExpr e) :
    IsTupleExpr (shift d c e) := by
  induction e with
  | var _ | boolLit _ => trivial
  | pair _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | fst _ ih | snd _ ih => exact ih h
  | _ => exact False.elim h

/-- `IsTupleExpr` is preserved by `psubst` when every substituted expression is `IsTupleExpr`. -/
theorem isTupleExpr_psubst {σ : ℕ → Expr} (hσ : ∀ k, IsTupleExpr (σ k)) {e : Expr}
    (h : IsTupleExpr e) : IsTupleExpr (psubst σ e) := by
  induction e with
  | var i => exact hσ i
  | boolLit _ => trivial
  | pair _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | fst _ ih | snd _ ih => exact ih h
  | _ => exact False.elim h

/-- `IsTupleExpr` is preserved by `projHeadFuel`. -/
theorem isTupleExpr_projHeadFuel : ∀ n {e : Expr}, IsTupleExpr e → IsTupleExpr (projHeadFuel n e)
  | 0, _, h => h
  | _ + 1, .var _, _ => trivial
  | _ + 1, .boolLit _, _ => trivial
  | _ + 1, .pair _ _, h => h
  | n + 1, .fst e, he => by
      simp only [projHeadFuel_succ_fst]
      have ih := isTupleExpr_projHeadFuel n (e := e) he
      cases h : projHeadFuel n e with
      | pair a b => rw [h] at ih; exact isTupleExpr_projHeadFuel n ih.1
      | _ => rw [h] at ih; exact ih
  | n + 1, .snd e, he => by
      simp only [projHeadFuel_succ_snd]
      have ih := isTupleExpr_projHeadFuel n (e := e) he
      cases h : projHeadFuel n e with
      | pair a b => rw [h] at ih; exact isTupleExpr_projHeadFuel n ih.2
      | _ => rw [h] at ih; exact ih
  | _ + 1, .setType, h | _ + 1, .boolType, h | _ + 1, .sigma _ _, h | _ + 1, .pi _ _, h
  | _ + 1, .lam _ _, h | _ + 1, .app _ _, h | _ + 1, .sub _ _, h | _ + 1, .eq _ _, h
  | _ + 1, .isoEq _ _ _, h | _ + 1, .forallE _ _, h | _ + 1, .existsE _ _, h
  | _ + 1, .notE _, h | _ + 1, .orE _ _, h | _ + 1, .andE _ _, h | _ + 1, .impE _ _, h
  | _ + 1, .iffE _ _, h | _ + 1, .theE _ _, h => False.elim h

/-- `liftSub` preserves tuple-expression substitutions. -/
theorem isTupleSub_liftSub {σ : ℕ → Expr} (hσ : ∀ k, IsTupleExpr (σ k)) :
    ∀ k, IsTupleExpr (liftSub σ k)
  | 0 => trivial
  | k + 1 => isTupleExpr_shift 1 0 (hσ k)

/-- `concatSorts` preserves `IsTupleExpr`. -/
theorem isTupleExpr_concatSorts : ∀ n {a b : Expr},
    IsTupleExpr a → IsTupleExpr b → IsTupleExpr (concatSorts n a b)
  | 0, _, _, ha, hb => ⟨ha, hb⟩
  | n + 1, _, _, ha, hb => ⟨ha, isTupleExpr_concatSorts n ha hb⟩

/-- `splitSortsLeft` preserves `IsTupleExpr`. -/
theorem isTupleExpr_splitSortsLeft : ∀ n {e : Expr},
    IsTupleExpr e → IsTupleExpr (splitSortsLeft n e)
  | 0, _, he => he
  | n + 1, _, he => ⟨he, isTupleExpr_splitSortsLeft n he⟩

/-- `splitSortsRight` preserves `IsTupleExpr`. -/
theorem isTupleExpr_splitSortsRight : ∀ n {e : Expr},
    IsTupleExpr e → IsTupleExpr (splitSortsRight n e)
  | 0, _, he => he
  | n + 1, _, he => isTupleExpr_splitSortsRight n he

/-- Every `saTransform σ` has `IsTupleExpr` functors `toSA` and `fromSA`. -/
theorem isTupleExpr_saTransform : ∀ σ : Expr,
    IsTupleExpr (saTransform σ).toSA ∧ IsTupleExpr (saTransform σ).fromSA
  | .setType => ⟨⟨trivial, trivial⟩, trivial⟩
  | .sub τ _ => isTupleExpr_saTransform τ
  | .sigma τ γ => by
      unfold saTransform
      have hτ := isTupleExpr_saTransform τ
      have hγ := isTupleExpr_saTransform γ
      cases isClassShape τ <;> cases isClassShape γ
      · exact ⟨⟨trivial, trivial⟩, trivial⟩
      · refine ⟨⟨?_, trivial, ?_⟩, trivial, ?_⟩
        · exact isTupleExpr_psubst (by rintro (_ | _ | _) <;> trivial) hγ.1
        · exact isTupleExpr_psubst (by rintro (_ | _ | _) <;> trivial) hγ.1
        · exact isTupleExpr_psubst (by rintro (_ | _ | _) <;> simp [IsTupleExpr]) hγ.2
      · refine ⟨⟨?_, ?_, trivial⟩, ?_, trivial⟩
        · exact isTupleExpr_psubst (by rintro (_ | _) <;> trivial) hτ.1
        · exact isTupleExpr_psubst (by rintro (_ | _) <;> trivial) hτ.1
        · exact isTupleExpr_psubst (by rintro (_ | _) <;> simp [IsTupleExpr]) hτ.2
      · have hW1 : IsTupleExpr
            (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) (saTransform τ).toSA) :=
          isTupleExpr_psubst (by rintro (_ | _) <;> trivial) hτ.1
        have hW2 : IsTupleExpr
            (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
              (saTransform γ).toSA) :=
          isTupleExpr_psubst (by rintro (_ | _ | _) <;> trivial) hγ.1
        have hN1 : IsTupleExpr
            (psubst (fun
              | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.fst (.var 0)))
                  (.fst (.snd (.var 0)))
              | k + 1 => .var (k + 1)) (saTransform τ).fromSA) :=
          isTupleExpr_psubst (by
            rintro (_ | _)
            · exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
            · trivial) hτ.2
        have hN2 : IsTupleExpr
            (psubst (fun
              | 0 => .pair (splitSortsRight (saTransform τ).sorts (.fst (.var 0)))
                  (.snd (.snd (.var 0)))
              | 1 => psubst (fun
                  | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.fst (.var 0)))
                      (.fst (.snd (.var 0)))
                  | k + 1 => .var (k + 1)) (saTransform τ).fromSA
              | k + 2 => .var (k + 1)) (saTransform γ).fromSA) :=
          isTupleExpr_psubst (by
            rintro (_ | _ | _)
            · exact ⟨isTupleExpr_splitSortsRight _ trivial, trivial⟩
            · exact hN1
            · trivial) hγ.2
        exact ⟨⟨isTupleExpr_concatSorts _ hW1 hW2, hW1, hW2⟩, hN1, hN2⟩
  | .var _ | .boolType | .boolLit _ | .pair _ _ | .fst _ | .snd _ | .pi _ _ | .lam _ _
  | .app _ _ | .eq _ _ | .isoEq _ _ _ | .forallE _ _ | .existsE _ _ | .notE _ | .orE _ _
  | .andE _ _ | .impE _ _ | .iffE _ _ | .theE _ _ => ⟨⟨trivial, trivial⟩, trivial⟩

/-- Shifting increases the `ClosedUnder` bound by `1`. -/
theorem closedUnder_shift_one : ∀ {c m : ℕ} {e : Expr},
    ClosedUnder c e → ClosedUnder (c + 1) (shift 1 m e) := by
  intro c m e he
  induction e generalizing c m with
  | var i => simp [ClosedUnder] at he ⊢; split_ifs <;> omega
  | setType | boolType | boolLit _ => trivial
  | sigma _ _ iha ihb | pi _ _ iha ihb | lam _ _ iha ihb | sub _ _ iha ihb
  | forallE _ _ iha ihb | existsE _ _ iha ihb | theE _ _ iha ihb =>
    exact ⟨iha he.1, ihb he.2⟩
  | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
  | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
    exact ⟨iha he.1, ihb he.2⟩
  | fst _ ihe | snd _ ihe | notE _ ihe => exact ihe he
  | isoEq _ _ _ iha ihb ihc => exact ⟨iha he.1, ihb he.2.1, ihc he.2.2⟩

/-- `psubst` preserves `ClosedUnder` when substituted terms respect the target bound. -/
theorem closedUnder_psubst : ∀ {c d : ℕ} {σ : ℕ → Expr} {e : Expr},
    (∀ i < c, ClosedUnder d (σ i)) → ClosedUnder c e → ClosedUnder d (psubst σ e) := by
  have hlift : ∀ {c d : ℕ} {τ : ℕ → Expr}, (∀ i < c, ClosedUnder d (τ i)) →
      ∀ i < c + 1, ClosedUnder (d + 1) (liftSub τ i) := by
    intro c d τ h i hi
    cases i with
    | zero => exact Nat.zero_lt_succ d
    | succ i => exact closedUnder_shift_one (h i (Nat.lt_of_succ_lt_succ hi))
  intro c d σ e hσ he
  induction e generalizing c d σ with
  | var i => exact hσ i he
  | setType | boolType | boolLit _ => trivial
  | sigma _ _ iha ihb | pi _ _ iha ihb | lam _ _ iha ihb | sub _ _ iha ihb
  | forallE _ _ iha ihb | existsE _ _ iha ihb | theE _ _ iha ihb =>
    exact ⟨iha hσ he.1, ihb (hlift hσ) he.2⟩
  | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
  | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
    exact ⟨iha hσ he.1, ihb hσ he.2⟩
  | fst _ ihe | snd _ ihe | notE _ ihe => exact ihe hσ he
  | isoEq _ _ _ iha ihb ihc => exact ⟨iha hσ he.1, ihb hσ he.2.1, ihc hσ he.2.2⟩

/-- Substitutions agreeing below `c` produce identical results on `ClosedUnder c` expressions. -/
theorem psubst_eq_of_closedUnder {σ₁ σ₂ : ℕ → Expr} :
    ∀ {c : ℕ} {e : Expr}, ClosedUnder c e → (∀ i < c, σ₁ i = σ₂ i) →
      psubst σ₁ e = psubst σ₂ e := by
  have hlift : ∀ {c : ℕ} {τ₁ τ₂ : ℕ → Expr}, (∀ i < c, τ₁ i = τ₂ i) →
      ∀ i < c + 1, liftSub τ₁ i = liftSub τ₂ i := by
    intro c τ₁ τ₂ h i hi
    cases i with
    | zero => rfl
    | succ i => simp [h i (Nat.lt_of_succ_lt_succ hi)]
  intro c e hc h
  induction e generalizing c σ₁ σ₂ with
  | var i => exact h i hc
  | setType | boolType | boolLit _ => rfl
  | sigma _ _ iha ihb | pi _ _ iha ihb | lam _ _ iha ihb | sub _ _ iha ihb
  | forallE _ _ iha ihb | existsE _ _ iha ihb | theE _ _ iha ihb =>
    simp [iha hc.1 h, ihb hc.2 (hlift h)]
  | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
  | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
    simp [iha hc.1 h, ihb hc.2 h]
  | fst _ ihe | snd _ ihe | notE _ ihe => simp [ihe hc h]
  | isoEq _ _ _ iha ihb ihc => simp [iha hc.1 h, ihb hc.2.1 h, ihc hc.2.2 h]

/-- If `ClosedUnder c e` and `σ` fixes all indices `< c`, then `psubst σ e = e`. -/
theorem psubst_id_of_closedUnder {c : ℕ} {σ : ℕ → Expr} {e : Expr}
    (hc : ClosedUnder c e) (h : ∀ i < c, σ i = .var i) : psubst σ e = e := by
  rw [psubst_eq_of_closedUnder hc h, psubst_var]

/-- `concatSorts` preserves `ClosedUnder`. -/
theorem closedUnder_concatSorts : ∀ n {c : ℕ} {a b : Expr},
    ClosedUnder c a → ClosedUnder c b → ClosedUnder c (concatSorts n a b)
  | 0, _, _, _, ha, hb => ⟨ha, hb⟩
  | n + 1, _, _, _, ha, hb => ⟨ha, closedUnder_concatSorts n ha hb⟩

/-- `splitSortsLeft` preserves `ClosedUnder`. -/
theorem closedUnder_splitSortsLeft : ∀ n {c : ℕ} {e : Expr},
    ClosedUnder c e → ClosedUnder c (splitSortsLeft n e)
  | 0, _, _, he => he
  | n + 1, _, _, he => ⟨he, closedUnder_splitSortsLeft n he⟩

/-- `splitSortsRight` preserves `ClosedUnder`. -/
theorem closedUnder_splitSortsRight : ∀ n {c : ℕ} {e : Expr},
    ClosedUnder c e → ClosedUnder c (splitSortsRight n e)
  | 0, _, _, he => he
  | n + 1, _, _, he => closedUnder_splitSortsRight n he

/-- Both `toSA` and `fromSA` of `saTransform σ` only reference free variable `0`. -/
theorem closedUnder_saTransform : ∀ σ : Expr,
    ClosedUnder 1 (saTransform σ).toSA ∧ ClosedUnder 1 (saTransform σ).fromSA
  | .setType => ⟨⟨Nat.zero_lt_one, trivial⟩, Nat.zero_lt_one⟩
  | .sub τ _ => closedUnder_saTransform τ
  | .sigma τ γ => by
      unfold saTransform
      have hτ := closedUnder_saTransform τ
      have hγ := closedUnder_saTransform γ
      cases isClassShape τ <;> cases isClassShape γ
      · exact ⟨⟨Nat.zero_lt_one, trivial⟩, Nat.zero_lt_one⟩
      · refine ⟨⟨?_, Nat.zero_lt_one, ?_⟩, Nat.zero_lt_one, ?_⟩
        · exact closedUnder_psubst (fun i hi ↦ by
            cases i with
            | zero => exact Nat.zero_lt_one
            | succ _ => omega) hγ.1
        · exact closedUnder_psubst (fun i hi ↦ by
            cases i with
            | zero => exact Nat.zero_lt_one
            | succ _ => omega) hγ.1
        · exact closedUnder_psubst (fun i hi ↦ by
            cases i with
            | zero => exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
            | succ _ => omega) hγ.2
      · refine ⟨⟨?_, ?_, Nat.zero_lt_one⟩, ?_, Nat.zero_lt_one⟩
        · exact closedUnder_psubst (fun i hi ↦ by
            cases i with
            | zero => exact Nat.zero_lt_one
            | succ _ => omega) hτ.1
        · exact closedUnder_psubst (fun i hi ↦ by
            cases i with
            | zero => exact Nat.zero_lt_one
            | succ _ => omega) hτ.1
        · exact closedUnder_psubst (fun i hi ↦ by
            cases i with
            | zero => exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
            | succ _ => omega) hτ.2
      · have hW1 : ClosedUnder 1
            (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) (saTransform τ).toSA) :=
          closedUnder_psubst (fun i hi ↦ by
            cases i with
            | zero => exact Nat.zero_lt_one
            | succ _ => omega) hτ.1
        have hW2 : ClosedUnder 1
            (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
              (saTransform γ).toSA) :=
          closedUnder_psubst (fun i hi ↦ by
            cases i with
            | zero => exact Nat.zero_lt_one
            | succ _ => omega) hγ.1
        have hN1 : ClosedUnder 1
            (psubst (fun
              | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.fst (.var 0)))
                  (.fst (.snd (.var 0)))
              | k + 1 => .var (k + 1)) (saTransform τ).fromSA) :=
          closedUnder_psubst (fun i hi ↦ by
            cases i with
            | zero => exact ⟨closedUnder_splitSortsLeft _ Nat.zero_lt_one, Nat.zero_lt_one⟩
            | succ _ => omega) hτ.2
        have hN2 : ClosedUnder 1
            (psubst (fun
              | 0 => .pair (splitSortsRight (saTransform τ).sorts (.fst (.var 0)))
                  (.snd (.snd (.var 0)))
              | 1 => psubst (fun
                  | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.fst (.var 0)))
                      (.fst (.snd (.var 0)))
                  | k + 1 => .var (k + 1)) (saTransform τ).fromSA
              | k + 2 => .var (k + 1)) (saTransform γ).fromSA) :=
          closedUnder_psubst (fun i hi ↦ by
            cases i with
            | zero => exact ⟨closedUnder_splitSortsRight _ Nat.zero_lt_one, Nat.zero_lt_one⟩
            | succ _ => omega) hγ.2
        exact ⟨⟨closedUnder_concatSorts _ hW1 hW2, hW1, hW2⟩, hN1, hN2⟩
  | .var _ | .boolType | .boolLit _ | .pair _ _ | .fst _ | .snd _ | .pi _ _ | .lam _ _
  | .app _ _ | .eq _ _ | .isoEq _ _ _ | .forallE _ _ | .existsE _ _ | .notE _ | .orE _ _
  | .andE _ _ | .impE _ _ | .iffE _ _ | .theE _ _ => ⟨⟨Nat.zero_lt_one, trivial⟩, Nat.zero_lt_one⟩

/-- Composition of parallel substitutions. -/
theorem psubst_comp (σ τ : ℕ → Expr) (e : Expr) :
    psubst σ (psubst τ e) = psubst (fun k ↦ psubst σ (τ k)) e := by
  have hlift : ∀ (σ τ : ℕ → Expr),
      (fun k ↦ psubst (liftSub σ) (liftSub τ k)) = liftSub (fun k ↦ psubst σ (τ k)) := by
    intro σ τ; funext k; cases k with
    | zero => rfl
    | succ k =>
      change psubst (liftSub σ) (shift 1 0 (τ k)) = shift 1 0 (psubst σ (τ k))
      rw [psubst_shift_one, shift_one_psubst]; rfl
  induction e generalizing σ τ with
  | var _ => rfl
  | setType | boolType | boolLit _ => rfl
  | sigma _ _ iha ihb => simp only [psubst_sigma, iha, ihb, hlift]
  | pi _ _ iha ihb => simp only [psubst_pi, iha, ihb, hlift]
  | lam _ _ iha ihb => simp only [psubst_lam, iha, ihb, hlift]
  | sub _ _ iha ihb => simp only [psubst_sub, iha, ihb, hlift]
  | forallE _ _ iha ihb => simp only [psubst_forallE, iha, ihb, hlift]
  | existsE _ _ iha ihb => simp only [psubst_existsE, iha, ihb, hlift]
  | theE _ _ iha ihb => simp only [psubst_theE, iha, ihb, hlift]
  | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
  | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
    simp [iha, ihb]
  | fst _ ihe | snd _ ihe | notE _ ihe => simp [ihe]
  | isoEq _ _ _ iha ihb ihc => simp [iha, ihb, ihc]

/-- `isClassShape` is invariant under parallel substitution by non-class expressions. -/
theorem isClassShape_psubst {σ : ℕ → Expr} (hσ : ∀ k, isClassShape (σ k) = false) :
    ∀ e : Expr, isClassShape (psubst σ e) = isClassShape e := by
  have hlift : ∀ {τ : ℕ → Expr}, (∀ k, isClassShape (τ k) = false) →
      ∀ k, isClassShape (liftSub τ k) = false := by
    intro τ hτ k; cases k with
    | zero => rfl
    | succ k => simp [hτ k]
  intro e
  induction e generalizing σ with
  | var i => exact hσ i
  | setType => rfl
  | sigma a b iha ihb => simp [iha hσ, ihb (hlift hσ)]
  | sub a b iha _ => simp [iha hσ]
  | boolType | boolLit _ | pair _ _ | fst _ | snd _ | pi _ _ | lam _ _ | app _ _
  | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _ | notE _ | orE _ _ | andE _ _
  | impE _ _ | iffE _ _ | theE _ _ => rfl

private lemma psubst_splitSortsLeft (n : ℕ) (σ : ℕ → Expr) (e : Expr) :
    psubst σ (splitSortsLeft n e) = splitSortsLeft n (psubst σ e) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => simp [ih]

private lemma psubst_splitSortsRight (n : ℕ) (σ : ℕ → Expr) (e : Expr) :
    psubst σ (splitSortsRight n e) = splitSortsRight n (psubst σ e) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => simp [ih]

private lemma shift_one_eq_psubst (e : Expr) :
    shift 1 0 e = psubst (fun i ↦ .var (i + 1)) e := by
  rw [← psubst_var (shift 1 0 e), psubst_shift_one]; rfl

private lemma psubst_shift_one_zero (σ : ℕ → Expr) (e : Expr) :
    psubst σ (shift 1 0 e) = psubst (fun i ↦ σ (i + 1)) e := by
  rw [psubst_shift_one]; simp

private lemma psubst_shift_one_eq (a : Expr) (e : Expr) :
    psubst (fun | 0 => a | m + 1 => .var (m + 1)) (shift 1 0 e) = shift 1 0 e := by
  rw [psubst_shift_one_zero, shift_one_eq_psubst e]

private lemma psubst_shift_two_eq (a b : Expr) (e : Expr) :
    psubst (fun | 0 => a | 1 => b | m + 2 => .var (m + 2)) (shift 1 0 (shift 1 0 e)) =
      shift 1 0 (shift 1 0 e) := by
  rw [psubst_shift_one_zero, psubst_shift_one_zero, shift_one_eq_psubst (shift 1 0 e),
    shift_one_eq_psubst e, psubst_comp]
  rfl

private lemma liftSub_shift_two (σ : ℕ → Expr) (k : ℕ) (a : Expr) :
    psubst (fun | 0 => a | m + 1 => .var (m + 2)) (shift 1 0 (σ k)) =
      liftSub (liftSub σ) (k + 2) := by
  rw [psubst_shift_one_zero]
  change _ = shift 1 0 (shift 1 0 (σ k))
  rw [shift_one_eq_psubst (shift 1 0 (σ k)), shift_one_eq_psubst (σ k), psubst_comp]
  rfl

private lemma liftSub_three_shift (σ : ℕ → Expr) (k : ℕ) (a b c : Expr) :
    psubst (fun | 0 => a | 1 => b | 2 => c | m + 3 => .var (m + 2))
        (shift 1 0 (shift 1 0 (shift 1 0 (σ k)))) =
      liftSub (liftSub σ) (k + 2) := by
  rw [psubst_shift_one_zero, psubst_shift_one_zero, psubst_shift_one_zero]
  change _ = shift 1 0 (shift 1 0 (σ k))
  rw [shift_one_eq_psubst (shift 1 0 (σ k)), shift_one_eq_psubst (σ k), psubst_comp]
  rfl

private lemma saTransform_of_isTupleExpr {e : Expr} (h : IsTupleExpr e) :
    saTransform e =
      { sorts := 0
        sig := .boolType
        ax := .boolLit true
        toSA := .pair (.var 0) (.boolLit true)
        fromSA := .fst (.var 0) } := by
  cases e <;> simp [IsTupleExpr] at h <;> rfl

private abbrev SATransformPSubst (σ : ℕ → Expr) (e : Expr) : Prop :=
  (saTransform (psubst σ e)).sorts = (saTransform e).sorts ∧
  (saTransform (psubst σ e)).toSA = (saTransform e).toSA ∧
  (saTransform (psubst σ e)).fromSA = (saTransform e).fromSA ∧
  (saTransform (psubst σ e)).sig = psubst (liftSub σ) (saTransform e).sig ∧
  (saTransform (psubst σ e)).ax = psubst (liftSub (liftSub σ)) (saTransform e).ax

private lemma saTransform_psubst_sub_step {σ : ℕ → Expr} {τ φ : Expr}
    (hτ : SATransformPSubst σ τ) : SATransformPSubst σ (.sub τ φ) := by
  obtain ⟨hs, hto, hfr, hsig, hax⟩ := hτ
  let x₀ := psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
    (saTransform τ).fromSA
  have hφ : psubst (fun | 0 => x₀ | k + 1 => .var (k + 2)) (psubst (liftSub σ) φ) =
      psubst (liftSub (liftSub σ))
        (psubst (fun | 0 => x₀ | k + 1 => .var (k + 2)) φ) := by
    rw [psubst_comp, psubst_comp]; congr 1; funext k; cases k with
    | zero =>
      have hx : ClosedUnder 2 x₀ :=
        closedUnder_psubst (fun i hi ↦ by
          cases i with
          | zero => exact ⟨show 1 < 2 by omega, show 0 < 2 by omega⟩
          | succ _ => omega) (closedUnder_saTransform τ).2
      simpa using (psubst_id_of_closedUnder hx (fun i hi ↦ by
        match i with | 0 => rfl | 1 => rfl)).symm
    | succ k => simpa using liftSub_shift_two σ k _
  refine ⟨hs, hto, hfr, hsig, ?_⟩
  change Expr.andE _ _ = psubst _ (Expr.andE _ _)
  rw [psubst_andE, hax]
  congr 1
  refine Eq.trans ?_ (hφ.trans (by congr 1))
  congr 1; funext k; cases k with
  | zero =>
    change psubst _ (saTransform (psubst σ τ)).fromSA = x₀
    rw [hfr]; congr 1
  | succ _ => rfl

private lemma saTransform_psubst_sigma_set_cls {σ : ℕ → Expr} {τ γ : Expr}
    (hτ : isClassShape τ = false) (hγ : isClassShape γ = true)
    (hτ' : isClassShape (psubst σ τ) = false)
    (hγ' : isClassShape (psubst (liftSub σ) γ) = true)
    (hG : SATransformPSubst (liftSub σ) γ) : SATransformPSubst σ (.sigma τ γ) := by
  obtain ⟨hsG, htoG, hfrG, hsigG, haxG⟩ := hG
  have h1 : shift 1 0 (psubst σ τ) = psubst (liftSub σ) (shift 1 0 τ) := by
    rw [shift_one_psubst, psubst_shift_one_zero]; rfl
  have h2 : swap01 (psubst (liftSub (liftSub σ)) (saTransform γ).sig) =
      psubst (liftSub (liftSub σ)) (swap01 (saTransform γ).sig) := by
    rw [psubst_comp]
    change psubst _ (psubst _ _) = _
    rw [psubst_comp]; congr 1; funext k; match k with
    | 0 => rfl
    | 1 => simp
    | k + 2 =>
      have hsw : swap01 (shift 1 0 (shift 1 0 (σ k))) = shift 1 0 (shift 1 0 (σ k)) := by
        change psubst _ (shift 1 0 (shift 1 0 (σ k))) = _
        rw [psubst_shift_one_zero, psubst_shift_one_zero,
          shift_one_eq_psubst (shift 1 0 (σ k)), shift_one_eq_psubst (σ k), psubst_comp]; rfl
      simpa using hsw
  let f3 : ℕ → Expr := fun
    | 0 => .snd (.var 0) | 1 => .var 1 | 2 => .fst (.var 0) | k + 3 => .var (k + 2)
  have h3 : psubst f3 (psubst (liftSub (liftSub (liftSub σ))) (saTransform γ).ax) =
      psubst (liftSub (liftSub σ)) (psubst f3 (saTransform γ).ax) := by
    rw [psubst_comp, psubst_comp]; congr 1; funext k; match k with
    | 0 | 1 | 2 => rfl
    | k + 3 => simpa [f3] using liftSub_three_shift σ k (.snd (.var 0)) (.var 1) (.fst (.var 0))
  simpa [SATransformPSubst, hτ, hγ, hτ', hγ', hsG, htoG, hfrG, hsigG, haxG, f3] using
    ⟨⟨h1, h2⟩, h3⟩

private lemma saTransform_psubst_sigma_cls_set {σ : ℕ → Expr} {τ γ : Expr}
    (hτ : isClassShape τ = true) (hγ : isClassShape γ = false)
    (hτ' : isClassShape (psubst σ τ) = true)
    (hγ' : isClassShape (psubst (liftSub σ) γ) = false)
    (hT : SATransformPSubst σ τ) : SATransformPSubst σ (.sigma τ γ) := by
  obtain ⟨hsT, htoT, hfrT, hsigT, haxT⟩ := hT
  let x₀ := psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
    (saTransform τ).fromSA
  have h1 : psubst (fun | 0 => x₀ | k + 1 => .var (k + 2)) (psubst (liftSub σ) γ) =
      psubst (liftSub (liftSub σ))
        (psubst (fun | 0 => x₀ | k + 1 => .var (k + 2)) γ) := by
    rw [psubst_comp, psubst_comp]; congr 1; funext k; cases k with
    | zero =>
      have hx : ClosedUnder 2 x₀ :=
        closedUnder_psubst (fun i hi ↦ by
          cases i with
          | zero => exact ⟨show 1 < 2 by omega, show 0 < 2 by omega⟩
          | succ _ => omega) (closedUnder_saTransform τ).2
      simpa using (psubst_id_of_closedUnder hx (fun i hi ↦ by
        match i with | 0 => rfl | 1 => rfl)).symm
    | succ k => simpa using liftSub_shift_two σ k _
  let f2 : ℕ → Expr := fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2)
  have h2 : psubst f2 (psubst (liftSub (liftSub σ)) (saTransform τ).ax) =
      psubst (liftSub (liftSub σ)) (psubst f2 (saTransform τ).ax) := by
    rw [psubst_comp, psubst_comp]; congr 1; funext k; match k with
    | 0 | 1 => rfl
    | k + 2 => simpa [f2] using psubst_shift_two_eq (.fst (.var 0)) (.var 1) (σ k)
  simpa [SATransformPSubst, hτ, hγ, hτ', hγ', hsT, htoT, hfrT, hsigT, haxT, x₀, f2] using
    ⟨h1, h2⟩

private lemma saTransform_psubst_sigma_cls_cls {σ : ℕ → Expr} {τ γ : Expr}
    (hτ : isClassShape τ = true) (hγ : isClassShape γ = true)
    (hτ' : isClassShape (psubst σ τ) = true)
    (hγ' : isClassShape (psubst (liftSub σ) γ) = true)
    (hT : SATransformPSubst σ τ) (hG : SATransformPSubst (liftSub σ) γ) :
    SATransformPSubst σ (.sigma τ γ) := by
  obtain ⟨hsT, htoT, hfrT, hsigT, haxT⟩ := hT
  obtain ⟨hsG, htoG, hfrG, hsigG, haxG⟩ := hG
  let f1 : ℕ → Expr := fun
    | 0 => splitSortsLeft (saTransform τ).sorts (.var 0) | k + 1 => .var (k + 1)
  let f2 : ℕ → Expr := fun
    | 0 => .var 0 | 1 => splitSortsLeft (saTransform τ).sorts (.var 1) | k + 2 => .var (k + 2)
  let xw : Expr := psubst (fun
    | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.var 1)) (.var 0)
    | k + 1 => .var (k + 2)) (saTransform τ).fromSA
  let f3 : ℕ → Expr := fun
    | 0 => splitSortsRight (saTransform τ).sorts (.var 1) | 1 => xw | k + 2 => .var (k + 2)
  let fa1 : ℕ → Expr := fun
    | 0 => .fst (.var 0) | 1 => splitSortsLeft (saTransform τ).sorts (.var 1)
    | k + 2 => .var (k + 2)
  let xz : Expr := psubst (fun
    | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.var 1)) (.fst (.var 0))
    | k + 1 => .var (k + 2)) (saTransform τ).fromSA
  let fa2 : ℕ → Expr := fun
    | 0 => .snd (.var 0) | 1 => splitSortsRight (saTransform τ).sorts (.var 1)
    | 2 => xz | k + 3 => .var (k + 2)
  have hs1 : psubst f1 (psubst (liftSub σ) (saTransform τ).sig) =
      psubst (liftSub σ) (psubst f1 (saTransform τ).sig) := by
    rw [psubst_comp, psubst_comp]; congr 1; funext k; cases k with
    | zero => simp [f1, psubst_splitSortsLeft]
    | succ k =>
      simpa [f1] using psubst_shift_one_eq (splitSortsLeft (saTransform τ).sorts (.var 0)) (σ k)
  have hΦ1 : psubst f2 (psubst (liftSub (liftSub σ)) (saTransform τ).ax) =
      psubst (liftSub (liftSub σ)) (psubst f2 (saTransform τ).ax) := by
    rw [psubst_comp, psubst_comp]; congr 1; funext k; match k with
    | 0 => rfl
    | 1 => simp [f2, psubst_splitSortsLeft]
    | k + 2 =>
      simpa [f2] using
        psubst_shift_two_eq (.var 0) (splitSortsLeft (saTransform τ).sorts (.var 1)) (σ k)
  have hs2 : psubst f3 (psubst (liftSub (liftSub σ)) (saTransform γ).sig) =
      psubst (liftSub (liftSub σ)) (psubst f3 (saTransform γ).sig) := by
    rw [psubst_comp, psubst_comp]; congr 1; funext k; match k with
    | 0 => simp [f3, psubst_splitSortsRight]
    | 1 =>
      have hx : ClosedUnder 2 xw :=
        closedUnder_psubst (fun i hi ↦ by
          cases i with
          | zero => exact ⟨closedUnder_splitSortsLeft _ (show 1 < 2 by omega), show 0 < 2 by omega⟩
          | succ _ => omega) (closedUnder_saTransform τ).2
      simpa [f3] using (psubst_id_of_closedUnder hx (fun i hi ↦ by
        match i with | 0 => rfl | 1 => rfl)).symm
    | k + 2 =>
      simpa [f3] using
        psubst_shift_two_eq (splitSortsRight (saTransform τ).sorts (.var 1)) xw (σ k)
  have ha1 : psubst fa1 (psubst (liftSub (liftSub σ)) (saTransform τ).ax) =
      psubst (liftSub (liftSub σ)) (psubst fa1 (saTransform τ).ax) := by
    rw [psubst_comp, psubst_comp]; congr 1; funext k; match k with
    | 0 => rfl
    | 1 => simp [fa1, psubst_splitSortsLeft]
    | k + 2 =>
      simpa [fa1] using
        psubst_shift_two_eq (.fst (.var 0)) (splitSortsLeft (saTransform τ).sorts (.var 1)) (σ k)
  have ha2 : psubst fa2 (psubst (liftSub (liftSub (liftSub σ))) (saTransform γ).ax) =
      psubst (liftSub (liftSub σ)) (psubst fa2 (saTransform γ).ax) := by
    rw [psubst_comp, psubst_comp]; congr 1; funext k; match k with
    | 0 => rfl
    | 1 => simp [fa2, psubst_splitSortsRight]
    | 2 =>
      have hx : ClosedUnder 2 xz :=
        closedUnder_psubst (fun i hi ↦ by
          cases i with
          | zero => exact ⟨closedUnder_splitSortsLeft _ (show 1 < 2 by omega), show 0 < 2 by omega⟩
          | succ _ => omega) (closedUnder_saTransform τ).2
      simpa [fa2] using (psubst_id_of_closedUnder hx (fun i hi ↦ by
        match i with | 0 => rfl | 1 => rfl)).symm
    | k + 3 =>
      simpa [fa2] using
        liftSub_three_shift σ k (.snd (.var 0)) (splitSortsRight (saTransform τ).sorts (.var 1)) xz
  simpa [SATransformPSubst, hτ, hγ, hτ', hγ', hsT, htoT, hfrT, hsigT, haxT, hsG, htoG, hfrG, hsigG,
    haxG, f1, f2, f3, fa1, fa2, xw, xz] using ⟨⟨⟨hs1, hΦ1⟩, hs2⟩, ⟨ha1, ha2⟩⟩

/-- Commutation of `saTransform` with any tuple-expression parallel substitution. -/
theorem saTransform_psubst_of_isTuple {σ : ℕ → Expr} (hσ : ∀ k, IsTupleExpr (σ k)) :
    ∀ e : Expr,
      (saTransform (psubst σ e)).sorts = (saTransform e).sorts ∧
      (saTransform (psubst σ e)).toSA = (saTransform e).toSA ∧
      (saTransform (psubst σ e)).fromSA = (saTransform e).fromSA ∧
      (saTransform (psubst σ e)).sig = psubst (liftSub σ) (saTransform e).sig ∧
      (saTransform (psubst σ e)).ax = psubst (liftSub (liftSub σ)) (saTransform e).ax := by
  intro e
  induction e generalizing σ with
  | var i => simp [saTransform_of_isTupleExpr (hσ i)]
  | setType | boolType | boolLit _ | pair _ _ | fst _ | snd _ | pi _ _ | lam _ _ | app _ _
  | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _ | notE _ | orE _ _ | andE _ _
  | impE _ _ | iffE _ _ | theE _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | sub τ φ ihτ _ => exact saTransform_psubst_sub_step (ihτ hσ)
  | sigma τ γ ihτ ihγ =>
    have hnc : ∀ k, isClassShape (σ k) = false := fun k ↦ isClassShape_of_isTupleExpr (hσ k)
    have hlift_nc : ∀ k, isClassShape (liftSub σ k) = false :=
      fun k ↦ isClassShape_of_isTupleExpr (isTupleSub_liftSub hσ k)
    have hτ' : isClassShape (psubst σ τ) = isClassShape τ := isClassShape_psubst hnc τ
    have hγ' : isClassShape (psubst (liftSub σ) γ) = isClassShape γ :=
      isClassShape_psubst hlift_nc γ
    cases hτ : isClassShape τ <;> cases hγ : isClassShape γ
    · rw [hτ] at hτ'; rw [hγ] at hγ'
      simp [hτ, hγ, hτ', hγ']
    · exact saTransform_psubst_sigma_set_cls hτ hγ (hτ'.trans hτ) (hγ'.trans hγ)
        (ihγ (isTupleSub_liftSub hσ))
    · exact saTransform_psubst_sigma_cls_set hτ hγ (hτ'.trans hτ) (hγ'.trans hγ) (ihτ hσ)
    · exact saTransform_psubst_sigma_cls_cls hτ hγ (hτ'.trans hτ) (hγ'.trans hγ)
        (ihτ hσ) (ihγ (isTupleSub_liftSub hσ))

/-- Commutation of `saTransform` with any parallel substitution `σ` whose outputs are non-class
(`∀ k, isClassShape (σ k) = false`), on any class-shaped expression `e`. -/
theorem saTransform_psubst_of_isClassShape {σ : ℕ → Expr} (hσ : ∀ k, isClassShape (σ k) = false) :
    ∀ {e : Expr}, isClassShape e = true →
      (saTransform (psubst σ e)).sorts = (saTransform e).sorts ∧
      (saTransform (psubst σ e)).toSA = (saTransform e).toSA ∧
      (saTransform (psubst σ e)).fromSA = (saTransform e).fromSA ∧
      (saTransform (psubst σ e)).sig = psubst (liftSub σ) (saTransform e).sig ∧
      (saTransform (psubst σ e)).ax = psubst (liftSub (liftSub σ)) (saTransform e).ax := by
  have hlift_nc : ∀ {f : ℕ → Expr}, (∀ k, isClassShape (f k) = false) →
      ∀ k, isClassShape (liftSub f k) = false := by
    intro f hf k; cases k with
    | zero => rfl
    | succ k => simpa [isClassShape_shift] using hf k
  intro e he
  induction e generalizing σ with
  | setType => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | sub τ φ ihτ _ => exact saTransform_psubst_sub_step (ihτ hσ (by simpa using he))
  | sigma τ γ ihτ ihγ =>
    simp only [isClassShape_sigma, Bool.or_eq_true] at he
    have hlift := hlift_nc hσ
    have hτ' : isClassShape (psubst σ τ) = isClassShape τ := isClassShape_psubst hσ τ
    have hγ' : isClassShape (psubst (liftSub σ) γ) = isClassShape γ :=
      isClassShape_psubst hlift γ
    cases hτ : isClassShape τ <;> cases hγ : isClassShape γ
    · rw [hτ, hγ] at he; simp at he
    · exact saTransform_psubst_sigma_set_cls hτ hγ (hτ'.trans hτ) (hγ'.trans hγ) (ihγ hlift hγ)
    · exact saTransform_psubst_sigma_cls_set hτ hγ (hτ'.trans hτ) (hγ'.trans hγ) (ihτ hσ hτ)
    · exact saTransform_psubst_sigma_cls_cls hτ hγ (hτ'.trans hτ) (hγ'.trans hγ)
        (ihτ hσ hτ) (ihγ hlift hγ)
  | var _ | boolType | boolLit _ | pair _ _ | fst _ | snd _ | pi _ _ | lam _ _ | app _ _
  | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _ | notE _ | orE _ _ | andE _ _
  | impE _ _ | iffE _ _ | theE _ _ => exact Bool.noConfusion he

end TupleAndClosedness

end

end Papers.arxiv_2104_08958
