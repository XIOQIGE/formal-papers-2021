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

public import Papers.arxiv_2104_08958.Substitution

/-!
# Signature-Axiom Semantics and Signature Simplification Laws

This module proves the semantic equivalence between any BTT class expression and its
signature-axiom (SA) transformation (Section 3.4 of `arXiv:2104.08958`), together with the two
set-theoretic signature simplification identities of Section 3.5 (`main.tex:693, 695`).

## Main definitions

- `concatSortsVal`, `splitSortsLeftVal`, `splitSortsRightVal`: semantic tuple operations on
  `setPow n` matching `concatSorts`, `splitSortsLeft`, and `splitSortsRight`.

## Main results

- `eval_isCls_of_isClassShape`: every class-shaped expression evaluates to a proper class
  (`SemVal.isCls = true`), never to a tagged set.
- `eval_sa_equiv`: for any `σ` with `isClassShape σ = true`, `toSA` and `fromSA` induce mutually
  inverse semantic bijections between `eval ρ σ` and `eval ρ (saTransform σ).saClass`.
- `semSigmaSet_sep_sep`, `eval_sig_simplify_sigma`: Section 3.5 `Σ`-comprehension simplification
  (`main.tex:693`).
- `semPiSet_sep`, `eval_sig_simplify_pi`: Section 3.5 `Π`-comprehension simplification
  (`main.tex:695`).

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.4 and 3.5.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section ClassShapeSemantics

/-- Every class-shaped expression evaluates to a semantic class (`SemVal.isCls = true`). -/
theorem eval_isCls_of_isClassShape : ∀ (σ : Expr) (ρ : Env.{u}),
    isClassShape σ = true → (eval ρ σ).isCls = true
  | .setType, _, _ => by simp [eval_setType]
  | .sub τ φ, ρ, h => by
      simp only [isClassShape] at h
      have ih := eval_isCls_of_isClassShape τ ρ h
      rw [eval_sub]
      cases hτ : eval ρ τ with
      | elem _ => rw [hτ] at ih; simp at ih
      | cls C => rw [semSub_cls, SemVal.isCls_cls]
  | .sigma τ γ, ρ, h => by
      simp only [isClassShape_sigma, Bool.or_eq_true] at h
      rw [eval_sigma]
      rcases h with hτ | hγ
      · exact semSigma_isCls_of_left (eval_isCls_of_isClassShape τ ρ hτ)
      · exact semSigma_isCls_of_right (a := ∅) (eval_isCls_of_isClassShape γ (Env.cons ∅ ρ) hγ)
  | .var _, _, h | .boolType, _, h | .boolLit _, _, h | .pair _ _, _, h | .fst _, _, h
  | .snd _, _, h | .pi _ _, _, h | .lam _ _, _, h | .app _ _, _, h | .eq _ _, _, h
  | .isoEq _ _ _, _, h | .forallE _ _, _, h | .existsE _ _, _, h | .notE _, _, h
  | .orE _ _, _, h | .andE _ _, _, h | .impE _ _, _, h | .iffE _ _, _, h
  | .theE _ _, _, h => Bool.noConfusion h

/-- No class-shaped expression ever evaluates to an element of `Set` (`semSett`). -/
theorem not_bttMem_semSett_of_isClassShape {σ : Expr} (ρ : Env.{u})
    (h : isClassShape σ = true) : ¬ bttMem (evalElem ρ σ) semSett.{u} := by
  have hcls := eval_isCls_of_isClassShape σ ρ h
  cases hv : eval ρ σ with
  | elem _ => rw [hv] at hcls; simp at hcls
  | cls C =>
    simp only [evalElem_eq_toElem, hv, SemVal.toElem_cls, bttMem_semSett]
    rintro ⟨s, hs⟩
    exact valSet_ne_empty s hs.symm

end ClassShapeSemantics

section SortTupleSemantics

/-- Semantic concatenation of a `Set^(n+1)` tuple `a` and a `Set^(m+1)` tuple `b`. -/
@[expose, simp] noncomputable def concatSortsVal : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
  | 0, a, b => valPair a b
  | n + 1, a, b => valPair (fstVal a) (concatSortsVal n (sndVal a) b)

/-- Semantic extraction of the first `n + 1` sorts from a `Set^(n+m+2)` tuple. -/
@[expose, simp] noncomputable def splitSortsLeftVal : ℕ → ZFSet.{u} → ZFSet.{u}
  | 0, c => fstVal c
  | n + 1, c => valPair (fstVal c) (splitSortsLeftVal n (sndVal c))

/-- Semantic extraction of the remaining sorts after the first `n + 1` sorts. -/
@[expose, simp] noncomputable def splitSortsRightVal : ℕ → ZFSet.{u} → ZFSet.{u}
  | 0, c => sndVal c
  | n + 1, c => splitSortsRightVal n (sndVal c)

/-- `evalElem` of `concatSorts` equals `concatSortsVal`. -/
theorem evalElem_concatSorts (ρ : Env.{u}) : ∀ (n : ℕ) (a b : Expr),
    evalElem ρ (concatSorts n a b) = concatSortsVal n (evalElem ρ a) (evalElem ρ b)
  | 0, a, b => by simp [concatSorts, concatSortsVal, evalElem, eval_pair]
  | n + 1, a, b => by
      simp only [concatSorts, concatSortsVal, evalElem, eval_pair, eval_fst, SemVal.toElem_elem]
      have ih := evalElem_concatSorts ρ n (.snd a) b
      simp only [evalElem_eq_toElem, eval_snd, SemVal.toElem_elem] at ih
      exact congrArg (valPair (fstVal (eval ρ a).toElem)) ih

/-- `evalElem` of `splitSortsLeft` equals `splitSortsLeftVal`. -/
theorem evalElem_splitSortsLeft (ρ : Env.{u}) : ∀ (n : ℕ) (e : Expr),
    evalElem ρ (splitSortsLeft n e) = splitSortsLeftVal n (evalElem ρ e)
  | 0, e => by simp [splitSortsLeft, splitSortsLeftVal, evalElem, eval_fst]
  | n + 1, e => by
      simp only [splitSortsLeft, splitSortsLeftVal, evalElem, eval_pair, eval_fst,
        SemVal.toElem_elem]
      have ih := evalElem_splitSortsLeft ρ n (.snd e)
      simp only [evalElem_eq_toElem, eval_snd, SemVal.toElem_elem] at ih
      exact congrArg (valPair (fstVal (eval ρ e).toElem)) ih

/-- `evalElem` of `splitSortsRight` equals `splitSortsRightVal`. -/
theorem evalElem_splitSortsRight (ρ : Env.{u}) : ∀ (n : ℕ) (e : Expr),
    evalElem ρ (splitSortsRight n e) = splitSortsRightVal n (evalElem ρ e)
  | 0, e => by simp [splitSortsRight, splitSortsRightVal, evalElem, eval_snd]
  | n + 1, e => by
      simp only [splitSortsRight, splitSortsRightVal]
      have ih := evalElem_splitSortsRight ρ n (.snd e)
      simpa [evalElem_eq_toElem, eval_snd] using ih

/-- `setPow m` evaluates independently of the variable environment. -/
theorem eval_setPow_eq (ρ₁ ρ₂ : Env.{u}) : ∀ m : ℕ,
    eval ρ₁ (setPow m) = eval ρ₂ (setPow m)
  | 0 => by simp [setPow, eval_setType]
  | m + 1 => by
      simp only [setPow, prodE, eval_sigma, eval_setType, eval_shift_one]
      congr 1; funext _; exact eval_setPow_eq ρ₁ ρ₂ m

/-- `concatSortsVal` maps `Set^(n+1)` and `Set^(m+1)` into `Set^(n+m+2)` and round-trips with
`splitSortsLeftVal` and `splitSortsRightVal`. -/
theorem concatSortsVal_mem_and_split (ρ : Env.{u}) : ∀ (n m : ℕ) {a b : ZFSet.{u}},
    bttMem a (eval ρ (setPow n)) → bttMem b (eval ρ (setPow m)) →
      bttMem (concatSortsVal n a b) (eval ρ (setPow (n + m + 1))) ∧
      splitSortsLeftVal n (concatSortsVal n a b) = a ∧
      splitSortsRightVal n (concatSortsVal n a b) = b
  | 0, m, a, b, ha, hb => by
      obtain ⟨S, rfl⟩ := (bttMem_eval_setPow 0 ρ a).mp ha
      rw [Nat.zero_add]
      refine ⟨(bttMem_eval_setPow (m + 1) ρ _).mpr ⟨S, b, rfl, hb⟩, ?_, ?_⟩ <;>
        simp [concatSortsVal, splitSortsLeftVal, splitSortsRightVal]
  | n + 1, m, a, b, ha, hb => by
      obtain ⟨S, a', rfl, ha'⟩ := (bttMem_eval_setPow (n + 1) ρ a).mp ha
      obtain ⟨hmem, hl, hr⟩ := concatSortsVal_mem_and_split ρ n m ha' hb
      have heq : n + 1 + m + 1 = (n + m + 1) + 1 := by omega
      rw [heq]
      refine ⟨(bttMem_eval_setPow _ ρ _).mpr ⟨S, concatSortsVal n a' b, ?_, hmem⟩, ?_, ?_⟩
      · simp [concatSortsVal]
      · simp [concatSortsVal, splitSortsLeftVal, hl]
      · simp [concatSortsVal, splitSortsRightVal, hr]

/-- Splitting a member of `Set^(n+m+2)` yields valid `Set^(n+1)` and `Set^(m+1)` components that
reconstruct the original tuple under `concatSortsVal`. -/
theorem splitSortsVal_mem_and_concat (ρ : Env.{u}) : ∀ (n m : ℕ) {c : ZFSet.{u}},
    bttMem c (eval ρ (setPow (n + m + 1))) →
      bttMem (splitSortsLeftVal n c) (eval ρ (setPow n)) ∧
      bttMem (splitSortsRightVal n c) (eval ρ (setPow m)) ∧
      concatSortsVal n (splitSortsLeftVal n c) (splitSortsRightVal n c) = c
  | 0, m, c, hc => by
      rw [Nat.zero_add] at hc
      obtain ⟨S, B, rfl, hB⟩ := (bttMem_eval_setPow (m + 1) ρ c).mp hc
      refine ⟨(bttMem_eval_setPow 0 ρ _).mpr ⟨S, by simp [splitSortsLeftVal]⟩, ?_, ?_⟩
      · simpa [splitSortsRightVal] using hB
      · simp [concatSortsVal, splitSortsLeftVal, splitSortsRightVal]
  | n + 1, m, c, hc => by
      have heq : n + 1 + m + 1 = (n + m + 1) + 1 := by omega
      rw [heq] at hc
      obtain ⟨S, c', rfl, hc'⟩ := (bttMem_eval_setPow _ ρ c).mp hc
      obtain ⟨hl, hr, hcat⟩ := splitSortsVal_mem_and_concat ρ n m hc'
      refine ⟨(bttMem_eval_setPow (n + 1) ρ _).mpr ⟨S, splitSortsLeftVal n c', ?_, hl⟩, ?_, ?_⟩
      · simp [splitSortsLeftVal]
      · simpa [splitSortsRightVal] using hr
      · simp [concatSortsVal, splitSortsLeftVal, splitSortsRightVal, hcat]

end SortTupleSemantics

section SignatureAxiomEquivalence

private lemma eval_saClass_iff (ρ : Env.{u}) (T : SATransform) (w : ZFSet.{u}) :
    bttMem w (eval ρ T.saClass) ↔
      ∃ α x, w = valPair α x ∧ bttMem α (eval ρ (setPow T.sorts)) ∧
        bttMem x (eval (Env.cons α ρ) T.sig) ∧
        eval (Env.cons x (Env.cons α ρ)) T.ax = .elem (valBool true) := by
  simp only [eval_sigma, eval_sub, bttMem_semSigma, bttMem_semSub]

private lemma evalElem_pair_eq (ρ : Env.{u}) (a b : Expr) :
    evalElem ρ (.pair a b) = valPair (evalElem ρ a) (evalElem ρ b) := by
  simp [evalElem_eq_toElem, eval_pair]

private lemma evalElem_fst_eq (ρ : Env.{u}) (a : Expr) :
    evalElem ρ (.fst a) = fstVal (evalElem ρ a) := by
  simp [evalElem_eq_toElem, eval_fst]

private lemma evalElem_snd_eq (ρ : Env.{u}) (a : Expr) :
    evalElem ρ (.snd a) = sndVal (evalElem ρ a) := by
  simp [evalElem_eq_toElem, eval_snd]

/-- Full semantic equivalence between any class expression `σ` (`isClassShape σ = true`) and its
signature-axiom class `(saTransform σ).saClass`: `toSA` and `fromSA` are mutually inverse
bijections between `eval ρ σ` and `eval ρ (saTransform σ).saClass` (`main.tex:602-686`). -/
theorem eval_sa_equiv : ∀ (σ : Expr) (ρ : Env.{u}), isClassShape σ = true →
    (∀ v, bttMem v (eval ρ σ) →
      bttMem (evalElem (Env.cons v ρ) (saTransform σ).toSA) (eval ρ (saTransform σ).saClass) ∧
      evalElem (Env.cons (evalElem (Env.cons v ρ) (saTransform σ).toSA) ρ)
        (saTransform σ).fromSA = v) ∧
    (∀ w, bttMem w (eval ρ (saTransform σ).saClass) →
      bttMem (evalElem (Env.cons w ρ) (saTransform σ).fromSA) (eval ρ σ) ∧
      evalElem (Env.cons (evalElem (Env.cons w ρ) (saTransform σ).fromSA) ρ)
        (saTransform σ).toSA = w)
  | .setType, ρ, _ => by
      constructor
      · intro v hv
        rw [eval_saClass_iff]
        refine ⟨⟨v, valBool true, by simp, ?_, ?_, ?_⟩, ?_⟩
        · simpa [eval_setType] using hv
        · simp [eval_boolType]
        · simp [eval_var]
        · simp
      · intro w hw
        rw [eval_saClass_iff] at hw
        obtain ⟨α, x, rfl, hα, hx, hax⟩ := hw
        have hax : x = valBool true := by
          simpa [eval_var, Env.cons_zero, SemVal.elem.injEq] using hax
        subst hax
        refine ⟨?_, ?_⟩
        · simpa using hα
        · simp
  | .sub τ φ, ρ, h => by
      rw [isClassShape_sub] at h
      obtain ⟨hFwd, hBwd⟩ := eval_sa_equiv τ ρ h
      have hxτ : ∀ α x,
          evalElem (Env.cons x (Env.cons α ρ))
            (psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
              (saTransform τ).fromSA) =
          evalElem (Env.cons (valPair α x) ρ) (saTransform τ).fromSA := by
        intro α x
        rw [evalElem_psubst_of_isTuple (by rintro (_ | _) <;> simp [isTupleExpr_pair_iff])]
        congr 1; funext k; cases k with
        | zero => simp
        | succ k => simp
      have hφ' : ∀ α x,
          eval (Env.cons x (Env.cons α ρ))
            (psubst (fun
              | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                  (saTransform τ).fromSA
              | k + 1 => .var (k + 2)) φ) =
          eval (Env.cons (evalElem (Env.cons (valPair α x) ρ) (saTransform τ).fromSA) ρ) φ := by
        intro α x
        have ht : IsTupleExpr
            (psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
              (saTransform τ).fromSA) :=
          isTupleExpr_psubst (by rintro (_ | _) <;> simp [isTupleExpr_pair_iff])
            (isTupleExpr_saTransform τ).2
        rw [eval_psubst_of_isTuple (by rintro (_ | _) <;> [exact ht; exact trivial])]
        congr 1; funext k; cases k with
        | zero => simp only [Env.cons_zero]; exact hxτ α x
        | succ k => simp
      constructor
      · intro v hv
        rw [eval_sub, bttMem_semSub] at hv
        obtain ⟨hmem, hrt⟩ := hFwd v hv.1
        rw [eval_saClass_iff] at hmem
        obtain ⟨α, x, heq, hα, hx, hax⟩ := hmem
        refine ⟨?_, hrt⟩
        rw [eval_saClass_iff]
        refine ⟨α, x, heq, hα, hx, ?_⟩
        change eval _ (.andE _ _) = _
        rw [eval_andE, SemVal.elem.injEq, valProp_eq_true]
        refine ⟨hax, (hφ' α x).trans ?_⟩
        rw [← heq, hrt]; exact hv.2
      · intro w hw
        rw [eval_saClass_iff] at hw
        obtain ⟨α, x, rfl, hα, hx, hax⟩ := hw
        change eval _ (.andE _ _) = _ at hax
        rw [eval_andE, SemVal.elem.injEq, valProp_eq_true] at hax
        have hwT : bttMem (valPair α x) (eval ρ (saTransform τ).saClass) :=
          (eval_saClass_iff ρ (saTransform τ) _).mpr ⟨α, x, rfl, hα, hx, hax.1⟩
        obtain ⟨hmem, hrt⟩ := hBwd (valPair α x) hwT
        refine ⟨?_, hrt⟩
        rw [eval_sub, bttMem_semSub]
        exact ⟨hmem, (hφ' α x).symm.trans hax.2⟩
  | .sigma τ γ, ρ, h => by
      simp only [isClassShape_sigma, Bool.or_eq_true] at h
      cases hτ : isClassShape τ <;> cases hγ : isClassShape γ
      · rw [hτ, hγ] at h; simp at h
      · -- Case: τ is a set, γ is a class (`main.tex:660-666`)
        have hW : ∀ p {f : ℕ → Expr},
            (∀ k, f k = match k with
              | 0 => .snd (.var 0)
              | 1 => .fst (.var 0)
              | k + 2 => .var (k + 1)) →
            evalElem (Env.cons p ρ) (psubst f (saTransform γ).toSA) =
            evalElem (Env.cons (sndVal p) (Env.cons (fstVal p) ρ)) (saTransform γ).toSA := by
          intro p f hf
          rw [evalElem_psubst_of_isTuple (by intro k; rw [hf]; rcases k with _ | _ | _ <;> trivial)]
          congr 1; funext k; rw [hf]; match k with
          | 0 => simp [evalElem_eq_toElem, eval_snd, eval_var]
          | 1 => simp [evalElem_eq_toElem, eval_fst, eval_var]
          | k + 2 => simp [evalElem_eq_toElem, eval_var]
        have hM : ∀ w {f : ℕ → Expr},
            (∀ k, f k = match k with
              | 0 => .pair (.fst (.var 0)) (.snd (.snd (.var 0)))
              | 1 => .fst (.snd (.var 0))
              | k + 2 => .var (k + 1)) →
            evalElem (Env.cons w ρ) (psubst f (saTransform γ).fromSA) =
            evalElem (Env.cons (valPair (fstVal w) (sndVal (sndVal w)))
              (Env.cons (fstVal (sndVal w)) ρ)) (saTransform γ).fromSA := by
          intro w f hf
          rw [evalElem_psubst_of_isTuple (by intro k; rw [hf]; rcases k with _ | _ | _ <;> trivial)]
          congr 1; funext k; rw [hf]; match k with
          | 0 => simp [evalElem_eq_toElem, eval_pair, eval_fst, eval_snd, eval_var]
          | 1 => simp [evalElem_eq_toElem, eval_fst, eval_snd, eval_var]
          | k + 2 => simp [evalElem_eq_toElem, eval_var]
        have haxG : ∀ β z {f : ℕ → Expr},
            (∀ k, f k = match k with
              | 0 => .snd (.var 0)
              | 1 => .var 1
              | 2 => .fst (.var 0)
              | k + 3 => .var (k + 2)) →
            eval (Env.cons z (Env.cons β ρ)) (psubst f (saTransform γ).ax) =
            eval (Env.cons (sndVal z) (Env.cons β (Env.cons (fstVal z) ρ)))
              (saTransform γ).ax := by
          intro β z f hf
          rw [eval_psubst_of_isTuple (by intro k; rw [hf]; rcases k with _ | _ | _ | _ <;> trivial)]
          congr 1; funext k; rw [hf]; match k with
          | 0 => simp [evalElem_eq_toElem, eval_snd, eval_var]
          | 1 => simp [evalElem_eq_toElem, eval_var]
          | 2 => simp [evalElem_eq_toElem, eval_fst, eval_var]
          | k + 3 => simp [evalElem_eq_toElem, eval_var]
        have hSorts : (saTransform (.sigma τ γ)).sorts = (saTransform γ).sorts := by simp [hτ, hγ]
        have hSig : (saTransform (.sigma τ γ)).sig =
            .sigma (shift 1 0 τ) (swap01 (saTransform γ).sig) := by simp [hτ, hγ]
        have hAx : (saTransform (.sigma τ γ)).ax =
            psubst (fun
              | 0 => .snd (.var 0)
              | 1 => .var 1
              | 2 => .fst (.var 0)
              | k + 3 => .var (k + 2)) (saTransform γ).ax := by simp [hτ, hγ]; rfl
        have hTo : (saTransform (.sigma τ γ)).toSA =
            .pair (.fst (psubst (fun
                | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
                (saTransform γ).toSA))
              (.pair (.fst (.var 0)) (.snd (psubst (fun
                | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
                (saTransform γ).toSA))) := by simp [hτ, hγ]; rfl
        have hFrom : (saTransform (.sigma τ γ)).fromSA =
            .pair (.fst (.snd (.var 0)))
              (psubst (fun
                | 0 => .pair (.fst (.var 0)) (.snd (.snd (.var 0)))
                | 1 => .fst (.snd (.var 0))
                | k + 2 => .var (k + 1))
                (saTransform γ).fromSA) := by simp [hτ, hγ]; rfl
        constructor
        · intro v hv
          rw [eval_sigma, bttMem_semSigma] at hv
          obtain ⟨a, b, rfl, ha, hb⟩ := hv
          obtain ⟨hFwd, _⟩ := eval_sa_equiv γ (Env.cons a ρ) hγ
          obtain ⟨hmemG, hrtG⟩ := hFwd b hb
          rw [eval_saClass_iff] at hmemG
          obtain ⟨β, y, heqG, hβ, hy, hax⟩ := hmemG
          have htoVal : evalElem (Env.cons (valPair a b) ρ) (saTransform (.sigma τ γ)).toSA =
              valPair β (valPair a y) := by
            rw [hTo]
            simp only [evalElem_pair, evalElem_fst, evalElem_snd, evalElem_var, Env.cons_zero]
            rw [hW (valPair a b) (by rintro (_ | _ | _) <;> rfl)]
            simp [heqG]
          refine ⟨?_, ?_⟩
          · rw [htoVal, eval_saClass_iff]
            refine ⟨β, valPair a y, rfl, ?_, ?_, ?_⟩
            · rw [hSorts]
              rwa [eval_setPow_eq ρ (Env.cons a ρ)]
            · simp [hτ, hγ, eval_sigma, bttMem_semSigma, eval_swap01, ha, hy]
            · rw [hAx, haxG β (valPair a y) (by rintro (_ | _ | _ | _) <;> rfl)]
              simpa using hax
          · rw [htoVal, hFrom]
            simp only [evalElem_pair, evalElem_fst, evalElem_snd, evalElem_var, Env.cons_zero]
            rw [hM (valPair β (valPair a y)) (by rintro (_ | _ | _) <;> rfl)]
            simp [← heqG, hrtG]
        · intro w hw
          rw [eval_saClass_iff] at hw
          obtain ⟨β, z, rfl, hβ, hz, hax⟩ := hw
          rw [hSig, eval_sigma, bttMem_semSigma] at hz
          obtain ⟨a, y, rfl, ha, hy⟩ := hz
          rw [eval_shift_one] at ha
          rw [eval_swap01] at hy
          rw [hSorts] at hβ
          rw [hAx, haxG β (valPair a y) (by rintro (_ | _ | _ | _) <;> rfl)] at hax
          simp only [fstVal_valPair, sndVal_valPair] at hax
          obtain ⟨_, hBwd⟩ := eval_sa_equiv γ (Env.cons a ρ) hγ
          have hwG : bttMem (valPair β y) (eval (Env.cons a ρ) (saTransform γ).saClass) :=
            (eval_saClass_iff _ (saTransform γ) _).mpr
              ⟨β, y, rfl, (eval_setPow_eq (Env.cons a ρ) ρ _).symm ▸ hβ, hy, hax⟩
          obtain ⟨hmemG, hrtG⟩ := hBwd (valPair β y) hwG
          have hfrVal : evalElem (Env.cons (valPair β (valPair a y)) ρ)
              (saTransform (.sigma τ γ)).fromSA =
              valPair a (evalElem (Env.cons (valPair β y) (Env.cons a ρ))
                (saTransform γ).fromSA) := by
            rw [hFrom]
            simp only [evalElem_pair, evalElem_fst, evalElem_snd, evalElem_var, Env.cons_zero]
            rw [hM (valPair β (valPair a y)) (by rintro (_ | _ | _) <;> rfl)]
            simp
          refine ⟨?_, ?_⟩
          · rw [hfrVal, eval_sigma, bttMem_semSigma]
            exact ⟨a, _, rfl, ha, hmemG⟩
          · rw [hfrVal, hTo]
            simp only [evalElem_pair, evalElem_fst, evalElem_snd, evalElem_var, Env.cons_zero]
            rw [hW _ (by rintro (_ | _ | _) <;> rfl)]
            simp [hrtG]
      · -- Case: τ is a class, γ is a set (`main.tex:649-659`)
        obtain ⟨hFwd, hBwd⟩ := eval_sa_equiv τ ρ hτ
        have hxτ : ∀ α x,
            evalElem (Env.cons x (Env.cons α ρ))
              (psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                (saTransform τ).fromSA) =
            evalElem (Env.cons (valPair α x) ρ) (saTransform τ).fromSA := by
          intro α x
          rw [evalElem_psubst_of_isTuple (by rintro (_ | _) <;> simp [isTupleExpr_pair_iff])]
          congr 1; funext k; cases k with
          | zero => simp [evalElem_eq_toElem, eval_pair, eval_var]
          | succ k => simp [evalElem_eq_toElem, eval_var]
        have hγ' : ∀ α x,
            eval (Env.cons x (Env.cons α ρ))
              (psubst (fun
                | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                    (saTransform τ).fromSA
                | k + 1 => .var (k + 2)) γ) =
            eval (Env.cons (evalElem (Env.cons (valPair α x) ρ) (saTransform τ).fromSA) ρ) γ := by
          intro α x
          have ht : IsTupleExpr
              (psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                (saTransform τ).fromSA) :=
            isTupleExpr_psubst (by rintro (_ | _) <;> simp [isTupleExpr_pair_iff])
              (isTupleExpr_saTransform τ).2
          rw [eval_psubst_of_isTuple (by rintro (_ | _) <;> [exact ht; exact trivial])]
          congr 1; funext k; cases k with
          | zero => simp only [Env.cons_zero]; exact hxτ α x
          | succ k => simp [evalElem_eq_toElem, eval_var]
        have hW : ∀ p {f : ℕ → Expr},
            (∀ k, f k = match k with | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) →
            evalElem (Env.cons p ρ) (psubst f (saTransform τ).toSA) =
            evalElem (Env.cons (fstVal p) ρ) (saTransform τ).toSA := by
          intro p f hf
          rw [evalElem_psubst_of_isTuple (by intro k; rw [hf]; rcases k with _ | _ <;> trivial)]
          congr 1; funext k; rw [hf]; cases k with
          | zero => simp [evalElem_eq_toElem, eval_fst, eval_var]
          | succ k => simp [evalElem_eq_toElem, eval_var]
        have hN1 : ∀ w {f : ℕ → Expr},
            (∀ k, f k = match k with
              | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0)))
              | k + 1 => .var (k + 1)) →
            evalElem (Env.cons w ρ) (psubst f (saTransform τ).fromSA) =
            evalElem (Env.cons (valPair (fstVal w) (fstVal (sndVal w))) ρ)
              (saTransform τ).fromSA := by
          intro w f hf
          rw [evalElem_psubst_of_isTuple (by intro k; rw [hf]; rcases k with _ | _ <;> trivial)]
          congr 1; funext k; rw [hf]; cases k with
          | zero => simp [evalElem_eq_toElem, eval_pair, eval_fst, eval_snd, eval_var]
          | succ k => simp [evalElem_eq_toElem, eval_var]
        have hax' : ∀ α z {f : ℕ → Expr},
            (∀ k, f k = match k with | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2)) →
            eval (Env.cons z (Env.cons α ρ)) (psubst f (saTransform τ).ax) =
            eval (Env.cons (fstVal z) (Env.cons α ρ)) (saTransform τ).ax := by
          intro α z f hf
          rw [eval_psubst_of_isTuple (by intro k; rw [hf]; rcases k with _ | _ | _ <;> trivial)]
          congr 1; funext k; rw [hf]; match k with
          | 0 => simp [evalElem_eq_toElem, eval_fst, eval_var]
          | 1 => simp [evalElem_eq_toElem, eval_var]
          | k + 2 => simp [evalElem_eq_toElem, eval_var]
        have hSorts : (saTransform (.sigma τ γ)).sorts = (saTransform τ).sorts := by simp [hτ, hγ]
        have hSig : (saTransform (.sigma τ γ)).sig =
            .sigma (.sub (saTransform τ).sig (saTransform τ).ax)
              (psubst (fun
                | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                  (saTransform τ).fromSA
                | k + 1 => .var (k + 2)) γ) := by simp [hτ, hγ]; rfl
        have hAx : (saTransform (.sigma τ γ)).ax =
            psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2))
              (saTransform τ).ax := by simp [hτ, hγ]; rfl
        have hTo : (saTransform (.sigma τ γ)).toSA =
            .pair (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
                (saTransform τ).toSA))
              (.pair (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
                (saTransform τ).toSA)) (.snd (.var 0))) := by simp [hτ, hγ]; rfl
        have hFrom : (saTransform (.sigma τ γ)).fromSA =
            .pair (psubst (fun
                | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0)))
                | k + 1 => .var (k + 1)) (saTransform τ).fromSA)
              (.snd (.snd (.var 0))) := by simp [hτ, hγ]; rfl
        constructor
        · intro v hv
          rw [eval_sigma, bttMem_semSigma] at hv
          obtain ⟨a, b, rfl, ha, hb⟩ := hv
          obtain ⟨hmemT, hrtT⟩ := hFwd a ha
          rw [eval_saClass_iff] at hmemT
          obtain ⟨α, x, heqT, hα, hx, hax⟩ := hmemT
          have htoVal : evalElem (Env.cons (valPair a b) ρ) (saTransform (.sigma τ γ)).toSA =
              valPair α (valPair x b) := by
            rw [hTo]
            simp only [evalElem_pair, evalElem_fst, evalElem_snd, evalElem_var, Env.cons_zero]
            rw [hW (valPair a b) (by rintro (_ | _) <;> rfl)]
            simp [heqT]
          refine ⟨?_, ?_⟩
          · rw [htoVal, eval_saClass_iff]
            refine ⟨α, valPair x b, rfl, ?_, ?_, ?_⟩
            · rw [hSorts]; exact hα
            · rw [hSig, eval_sigma, bttMem_semSigma]
              refine ⟨x, b, rfl, ?_, ?_⟩
              · rw [eval_sub, bttMem_semSub]; exact ⟨hx, hax⟩
              · exact (hγ' α x).symm ▸ (by rw [← heqT, hrtT]; exact hb)
            · rw [hAx, hax' α (valPair x b) (by rintro (_ | _ | _) <;> rfl)]
              simpa using hax
          · rw [htoVal, hFrom]
            simp only [evalElem_pair, evalElem_snd, evalElem_var, Env.cons_zero]
            rw [hN1 (valPair α (valPair x b)) (by rintro (_ | _) <;> rfl)]
            simp [← heqT, hrtT]
        · intro w hw
          rw [eval_saClass_iff] at hw
          obtain ⟨α, z, rfl, hα, hz, _⟩ := hw
          rw [hSorts] at hα
          rw [hSig, eval_sigma, bttMem_semSigma] at hz
          obtain ⟨x, b, rfl, hxb, hb⟩ := hz
          rw [eval_sub, bttMem_semSub] at hxb
          obtain ⟨hx, haxT⟩ := hxb
          have hb' : bttMem b (eval (Env.cons
              (evalElem (Env.cons (valPair α x) ρ) (saTransform τ).fromSA) ρ) γ) :=
            (hγ' α x) ▸ hb
          have hwT : bttMem (valPair α x) (eval ρ (saTransform τ).saClass) :=
            (eval_saClass_iff ρ (saTransform τ) _).mpr ⟨α, x, rfl, hα, hx, haxT⟩
          obtain ⟨hmemT, hrtT⟩ := hBwd (valPair α x) hwT
          have hfrVal : evalElem (Env.cons (valPair α (valPair x b)) ρ)
              (saTransform (.sigma τ γ)).fromSA =
              valPair (evalElem (Env.cons (valPair α x) ρ) (saTransform τ).fromSA) b := by
            rw [hFrom]
            simp only [evalElem_pair, evalElem_snd, evalElem_var, Env.cons_zero]
            rw [hN1 (valPair α (valPair x b)) (by rintro (_ | _) <;> rfl)]
            simp
          refine ⟨?_, ?_⟩
          · rw [hfrVal, eval_sigma, bttMem_semSigma]
            exact ⟨_, b, rfl, hmemT, hb'⟩
          · rw [hfrVal, hTo]
            simp only [evalElem_pair, evalElem_fst, evalElem_snd, evalElem_var, Env.cons_zero]
            rw [hW _ (by rintro (_ | _) <;> rfl)]
            simp [hrtT]
      · -- Case: both τ and γ are classes (`main.tex:667-684`)
        obtain ⟨hFwdT, hBwdT⟩ := eval_sa_equiv τ ρ hτ
        have hs1 : ∀ γs,
            eval (Env.cons γs ρ)
              (psubst (fun
                | 0 => splitSortsLeft (saTransform τ).sorts (.var 0)
                | k + 1 => .var (k + 1)) (saTransform τ).sig) =
            eval (Env.cons (splitSortsLeftVal (saTransform τ).sorts γs) ρ)
              (saTransform τ).sig := by
          intro γs
          rw [eval_psubst_of_isTuple (by
            rintro (_ | _)
            · exact isTupleExpr_splitSortsLeft _ trivial
            · trivial)]
          congr 1; funext k; cases k with
          | zero => simp [evalElem_splitSortsLeft]
          | succ k => simp
        have hΦ1 : ∀ γs x,
            eval (Env.cons x (Env.cons γs ρ))
              (psubst (fun
                | 0 => .var 0
                | 1 => splitSortsLeft (saTransform τ).sorts (.var 1)
                | k + 2 => .var (k + 2)) (saTransform τ).ax) =
            eval (Env.cons x (Env.cons (splitSortsLeftVal (saTransform τ).sorts γs) ρ))
              (saTransform τ).ax := by
          intro γs x
          rw [eval_psubst_of_isTuple (by
            rintro (_ | _ | _)
            · trivial
            · exact isTupleExpr_splitSortsLeft _ trivial
            · trivial)]
          congr 1; funext k; match k with
          | 0 => simp [evalElem_eq_toElem, eval_var]
          | 1 =>
            simp only [Env.cons_succ, Env.cons_zero, evalElem_splitSortsLeft]
            simp [evalElem_eq_toElem, eval_var]
          | k + 2 => simp [evalElem_eq_toElem, eval_var]
        have hxw : ∀ γs x,
            evalElem (Env.cons x (Env.cons γs ρ))
              (psubst (fun
                | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.var 1)) (.var 0)
                | k + 1 => .var (k + 2)) (saTransform τ).fromSA) =
            evalElem (Env.cons (valPair (splitSortsLeftVal (saTransform τ).sorts γs) x) ρ)
              (saTransform τ).fromSA := by
          intro γs x
          rw [evalElem_psubst_of_isTuple (by
            rintro (_ | _)
            · exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
            · trivial)]
          congr 1; funext k; cases k with
          | zero =>
            simp only [Env.cons_zero, evalElem_eq_toElem, eval_pair, SemVal.toElem_elem]
            change valPair (evalElem _ (splitSortsLeft _ (.var 1))) _ = _
            rw [evalElem_splitSortsLeft]; simp [evalElem_eq_toElem, eval_var]
          | succ k => simp [evalElem_eq_toElem, eval_var]
        have hs2 : ∀ γs x,
            eval (Env.cons x (Env.cons γs ρ))
              (psubst (fun
                | 0 => splitSortsRight (saTransform τ).sorts (.var 1)
                | 1 => psubst (fun
                    | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.var 1)) (.var 0)
                    | k + 1 => .var (k + 2)) (saTransform τ).fromSA
                | k + 2 => .var (k + 2)) (saTransform γ).sig) =
            eval (Env.cons (splitSortsRightVal (saTransform τ).sorts γs)
              (Env.cons (evalElem (Env.cons
                (valPair (splitSortsLeftVal (saTransform τ).sorts γs) x) ρ)
                (saTransform τ).fromSA) ρ)) (saTransform γ).sig := by
          intro γs x
          have htx : IsTupleExpr
              (psubst (fun
                | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.var 1)) (.var 0)
                | k + 1 => .var (k + 2)) (saTransform τ).fromSA) :=
            isTupleExpr_psubst (by
              rintro (_ | _)
              · exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
              · trivial) (isTupleExpr_saTransform τ).2
          rw [eval_psubst_of_isTuple (by
            rintro (_ | _ | _)
            · exact isTupleExpr_splitSortsRight _ trivial
            · exact htx
            · trivial)]
          congr 1; funext k; match k with
          | 0 =>
            simp only [Env.cons_zero, evalElem_splitSortsRight]; simp [evalElem_eq_toElem, eval_var]
          | 1 => simp only [Env.cons_succ, Env.cons_zero]; exact hxw γs x
          | k + 2 => simp [evalElem_eq_toElem, eval_var]
        have hΦ1z : ∀ γs z,
            eval (Env.cons z (Env.cons γs ρ))
              (psubst (fun
                | 0 => .fst (.var 0)
                | 1 => splitSortsLeft (saTransform τ).sorts (.var 1)
                | k + 2 => .var (k + 2)) (saTransform τ).ax) =
            eval (Env.cons (fstVal z) (Env.cons (splitSortsLeftVal (saTransform τ).sorts γs) ρ))
              (saTransform τ).ax := by
          intro γs z
          rw [eval_psubst_of_isTuple (by
            rintro (_ | _ | _)
            · trivial
            · exact isTupleExpr_splitSortsLeft _ trivial
            · trivial)]
          congr 1; funext k; match k with
          | 0 => simp [evalElem_eq_toElem, eval_fst, eval_var]
          | 1 =>
            simp only [Env.cons_succ, Env.cons_zero, evalElem_splitSortsLeft]
            simp [evalElem_eq_toElem, eval_var]
          | k + 2 => simp [evalElem_eq_toElem, eval_var]
        have hΨ2z : ∀ γs z,
            eval (Env.cons z (Env.cons γs ρ))
              (psubst (fun
                | 0 => .snd (.var 0)
                | 1 => splitSortsRight (saTransform τ).sorts (.var 1)
                | 2 => psubst (fun
                    | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.var 1)) (.fst (.var 0))
                    | k + 1 => .var (k + 2)) (saTransform τ).fromSA
                | k + 3 => .var (k + 2)) (saTransform γ).ax) =
            eval (Env.cons (sndVal z) (Env.cons (splitSortsRightVal (saTransform τ).sorts γs)
              (Env.cons (evalElem (Env.cons
                (valPair (splitSortsLeftVal (saTransform τ).sorts γs) (fstVal z)) ρ)
                (saTransform τ).fromSA) ρ))) (saTransform γ).ax := by
          intro γs z
          have htx : IsTupleExpr
              (psubst (fun
                | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.var 1)) (.fst (.var 0))
                | k + 1 => .var (k + 2)) (saTransform τ).fromSA) :=
            isTupleExpr_psubst (by
              rintro (_ | _)
              · exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
              · trivial) (isTupleExpr_saTransform τ).2
          rw [eval_psubst_of_isTuple (by
            rintro (_ | _ | _ | _)
            · trivial
            · exact isTupleExpr_splitSortsRight _ trivial
            · exact htx
            · trivial)]
          congr 1; funext k; match k with
          | 0 => simp [evalElem_eq_toElem, eval_snd, eval_var]
          | 1 =>
            simp only [Env.cons_succ, Env.cons_zero, evalElem_splitSortsRight]
            simp [evalElem_eq_toElem, eval_var]
          | 2 =>
            simp only [Env.cons_succ, Env.cons_zero]
            rw [evalElem_psubst_of_isTuple (by
              rintro (_ | _)
              · exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
              · trivial)]
            congr 1; funext j; cases j with
            | zero =>
              simp only [Env.cons_zero, evalElem_eq_toElem, eval_pair, SemVal.toElem_elem]
              change valPair (evalElem _ (splitSortsLeft _ (.var 1))) _ = _
              rw [evalElem_splitSortsLeft]; simp [evalElem_eq_toElem, eval_fst, eval_var]
            | succ j => simp [evalElem_eq_toElem, eval_var]
          | k + 3 => simp [evalElem_eq_toElem, eval_var]
        have hW1 : ∀ p {f : ℕ → Expr},
            (∀ k, f k = match k with | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) →
            evalElem (Env.cons p ρ) (psubst f (saTransform τ).toSA) =
            evalElem (Env.cons (fstVal p) ρ) (saTransform τ).toSA := by
          intro p f hf
          rw [evalElem_psubst_of_isTuple (by intro k; rw [hf]; rcases k with _ | _ <;> trivial)]
          congr 1; funext k; rw [hf]; cases k with
          | zero => simp [evalElem_eq_toElem, eval_fst, eval_var]
          | succ k => simp [evalElem_eq_toElem, eval_var]
        have hW2 : ∀ p {f : ℕ → Expr},
            (∀ k, f k = match k with
              | 0 => .snd (.var 0)
              | 1 => .fst (.var 0)
              | k + 2 => .var (k + 1)) →
            evalElem (Env.cons p ρ) (psubst f (saTransform γ).toSA) =
            evalElem (Env.cons (sndVal p) (Env.cons (fstVal p) ρ)) (saTransform γ).toSA := by
          intro p f hf
          rw [evalElem_psubst_of_isTuple (by intro k; rw [hf]; rcases k with _ | _ | _ <;> trivial)]
          congr 1; funext k; rw [hf]; match k with
          | 0 => simp [evalElem_eq_toElem, eval_snd, eval_var]
          | 1 => simp [evalElem_eq_toElem, eval_fst, eval_var]
          | k + 2 => simp [evalElem_eq_toElem, eval_var]
        have hN1 : ∀ w,
            evalElem (Env.cons w ρ)
              (psubst (fun
                | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.fst (.var 0)))
                    (.fst (.snd (.var 0)))
                | k + 1 => .var (k + 1)) (saTransform τ).fromSA) =
            evalElem (Env.cons (valPair (splitSortsLeftVal (saTransform τ).sorts (fstVal w))
              (fstVal (sndVal w))) ρ) (saTransform τ).fromSA := by
          intro w
          rw [evalElem_psubst_of_isTuple (by
            rintro (_ | _)
            · exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
            · trivial)]
          congr 1; funext k; cases k with
          | zero =>
            simp only [Env.cons_zero, evalElem_eq_toElem, eval_pair, SemVal.toElem_elem]
            change valPair (evalElem _ (splitSortsLeft _ (.fst (.var 0)))) _ = _
            rw [evalElem_splitSortsLeft]; simp [evalElem_eq_toElem, eval_fst, eval_snd, eval_var]
          | succ k => simp [evalElem_eq_toElem, eval_var]
        have hN2 : ∀ w,
            evalElem (Env.cons w ρ)
              (psubst (fun
                | 0 => .pair (splitSortsRight (saTransform τ).sorts (.fst (.var 0)))
                    (.snd (.snd (.var 0)))
                | 1 => psubst (fun
                    | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.fst (.var 0)))
                        (.fst (.snd (.var 0)))
                    | k + 1 => .var (k + 1)) (saTransform τ).fromSA
                | k + 2 => .var (k + 1)) (saTransform γ).fromSA) =
            evalElem (Env.cons (valPair (splitSortsRightVal (saTransform τ).sorts (fstVal w))
                (sndVal (sndVal w)))
              (Env.cons (evalElem (Env.cons
                (valPair (splitSortsLeftVal (saTransform τ).sorts (fstVal w)) (fstVal (sndVal w)))
                ρ) (saTransform τ).fromSA) ρ)) (saTransform γ).fromSA := by
          intro w
          have htN1 : IsTupleExpr
              (psubst (fun
                | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.fst (.var 0)))
                    (.fst (.snd (.var 0)))
                | k + 1 => .var (k + 1)) (saTransform τ).fromSA) :=
            isTupleExpr_psubst (by
              rintro (_ | _)
              · exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
              · trivial) (isTupleExpr_saTransform τ).2
          rw [evalElem_psubst_of_isTuple (by
            rintro (_ | _ | _)
            · exact ⟨isTupleExpr_splitSortsRight _ trivial, trivial⟩
            · exact htN1
            · trivial)]
          congr 1; funext k; match k with
          | 0 =>
            simp only [Env.cons_zero, evalElem_eq_toElem, eval_pair, SemVal.toElem_elem]
            change valPair (evalElem _ (splitSortsRight _ (.fst (.var 0)))) _ = _
            rw [evalElem_splitSortsRight]; simp [evalElem_eq_toElem, eval_fst, eval_snd, eval_var]
          | 1 => simp only [Env.cons_succ, Env.cons_zero]; exact hN1 w
          | k + 2 => simp [evalElem_eq_toElem, eval_var]
        have hSorts : (saTransform (.sigma τ γ)).sorts =
            (saTransform τ).sorts + (saTransform γ).sorts + 1 := by simp [hτ, hγ]
        have hSig : (saTransform (.sigma τ γ)).sig =
            .sigma
              (.sub (psubst (fun
                  | 0 => splitSortsLeft (saTransform τ).sorts (.var 0)
                  | k + 1 => .var (k + 1)) (saTransform τ).sig)
                (psubst (fun
                  | 0 => .var 0
                  | 1 => splitSortsLeft (saTransform τ).sorts (.var 1)
                  | k + 2 => .var (k + 2)) (saTransform τ).ax))
              (psubst (fun
                | 0 => splitSortsRight (saTransform τ).sorts (.var 1)
                | 1 => psubst (fun
                    | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.var 1)) (.var 0)
                    | k + 1 => .var (k + 2)) (saTransform τ).fromSA
                | k + 2 => .var (k + 2)) (saTransform γ).sig) := by
          simpa [hτ, hγ] using ⟨⟨rfl, rfl⟩, rfl⟩
        have hAx : (saTransform (.sigma τ γ)).ax =
            .andE
              (psubst (fun
                | 0 => .fst (.var 0)
                | 1 => splitSortsLeft (saTransform τ).sorts (.var 1)
                | k + 2 => .var (k + 2)) (saTransform τ).ax)
              (psubst (fun
                | 0 => .snd (.var 0)
                | 1 => splitSortsRight (saTransform τ).sorts (.var 1)
                | 2 => psubst (fun
                    | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.var 1)) (.fst (.var 0))
                    | k + 1 => .var (k + 2)) (saTransform τ).fromSA
                | k + 3 => .var (k + 2)) (saTransform γ).ax) := by
          simpa [hτ, hγ] using ⟨rfl, rfl⟩
        have hTo : (saTransform (.sigma τ γ)).toSA =
            .pair
              (concatSorts (saTransform τ).sorts
                (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
                  (saTransform τ).toSA))
                (.fst (psubst (fun
                  | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
                  (saTransform γ).toSA)))
              (.pair
                (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
                  (saTransform τ).toSA))
                (.snd (psubst (fun
                  | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
                  (saTransform γ).toSA))) := by
          simpa [hτ, hγ] using ⟨rfl, ⟨rfl, rfl⟩⟩
        have hFrom : (saTransform (.sigma τ γ)).fromSA =
            .pair
              (psubst (fun
                | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.fst (.var 0)))
                    (.fst (.snd (.var 0)))
                | k + 1 => .var (k + 1)) (saTransform τ).fromSA)
              (psubst (fun
                | 0 => .pair (splitSortsRight (saTransform τ).sorts (.fst (.var 0)))
                    (.snd (.snd (.var 0)))
                | 1 => psubst (fun
                    | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.fst (.var 0)))
                        (.fst (.snd (.var 0)))
                    | k + 1 => .var (k + 1)) (saTransform τ).fromSA
                | k + 2 => .var (k + 1)) (saTransform γ).fromSA) := by
          simpa [hτ, hγ] using ⟨rfl, rfl⟩
        constructor
        · intro v hv
          rw [eval_sigma, bttMem_semSigma] at hv
          obtain ⟨a, b, rfl, ha, hb⟩ := hv
          obtain ⟨hmemT, hrtT⟩ := hFwdT a ha
          rw [eval_saClass_iff] at hmemT
          obtain ⟨α, x, heqT, hα, hx, haxT⟩ := hmemT
          obtain ⟨hFwdG, _⟩ := eval_sa_equiv γ (Env.cons a ρ) hγ
          obtain ⟨hmemG, hrtG⟩ := hFwdG b hb
          rw [eval_saClass_iff] at hmemG
          obtain ⟨β, y, heqG, hβ, hy, haxG⟩ := hmemG
          rw [eval_setPow_eq (Env.cons a ρ) ρ] at hβ
          obtain ⟨hcatMem, hcatL, hcatR⟩ :=
            concatSortsVal_mem_and_split ρ (saTransform τ).sorts (saTransform γ).sorts hα hβ
          have htoVal : evalElem (Env.cons (valPair a b) ρ) (saTransform (.sigma τ γ)).toSA =
              valPair (concatSortsVal (saTransform τ).sorts α β) (valPair x y) := by
            rw [hTo]
            simp only [evalElem_pair, evalElem_concatSorts, evalElem_fst, evalElem_snd]
            rw [hW1 (valPair a b) (by rintro (_ | _) <;> rfl),
              hW2 (valPair a b) (by rintro (_ | _ | _) <;> rfl)]
            simp [heqT, heqG]
          refine ⟨?_, ?_⟩
          · rw [htoVal, eval_saClass_iff]
            refine ⟨concatSortsVal (saTransform τ).sorts α β, valPair x y, rfl, ?_, ?_, ?_⟩
            · rw [hSorts]; exact hcatMem
            · rw [hSig, eval_sigma, bttMem_semSigma]
              refine ⟨x, y, rfl, ?_, ?_⟩
              · rw [eval_sub, bttMem_semSub]
                exact ⟨(hs1 _).symm ▸ (hcatL.symm ▸ hx),
                  (hΦ1 _ x).trans (by rw [hcatL]; exact haxT)⟩
              · exact (hs2 _ x).symm ▸ (by rw [hcatL, hcatR, ← heqT, hrtT]; exact hy)
            · rw [hAx, eval_andE, SemVal.elem.injEq, valProp_eq_true]
              refine ⟨?_, ?_⟩
              · exact (hΦ1z _ (valPair x y)).trans (by simp [hcatL, haxT])
              · exact (hΨ2z _ (valPair x y)).trans (by simp [hcatL, hcatR, ← heqT, hrtT, haxG])
          · rw [htoVal, hFrom, evalElem_pair]
            exact congrArg₂ valPair
              ((hN1 _).trans (by simp [hcatL, ← heqT, hrtT]))
              ((hN2 _).trans (by simp [hcatL, hcatR, ← heqT, hrtT, ← heqG, hrtG]))
        · intro w hw
          rw [eval_saClass_iff] at hw
          obtain ⟨γs, z, rfl, hγs, hz, hax⟩ := hw
          rw [hSorts] at hγs
          obtain ⟨hα, hβ, hcat⟩ :=
            splitSortsVal_mem_and_concat ρ (saTransform τ).sorts (saTransform γ).sorts hγs
          rw [hSig, eval_sigma, bttMem_semSigma] at hz
          obtain ⟨x, y, rfl, hxy, hy⟩ := hz
          rw [eval_sub, bttMem_semSub] at hxy
          obtain ⟨hx, haxT⟩ := hxy
          have hx' : bttMem x (eval (Env.cons (splitSortsLeftVal (saTransform τ).sorts γs) ρ)
              (saTransform τ).sig) := (hs1 γs) ▸ hx
          have haxT' : eval (Env.cons x (Env.cons (splitSortsLeftVal (saTransform τ).sorts γs) ρ))
              (saTransform τ).ax = .elem (valBool true) := (hΦ1 γs x).symm.trans haxT
          have hy' : bttMem y (eval (Env.cons (splitSortsRightVal (saTransform τ).sorts γs)
              (Env.cons (evalElem (Env.cons
                (valPair (splitSortsLeftVal (saTransform τ).sorts γs) x) ρ)
                (saTransform τ).fromSA) ρ)) (saTransform γ).sig) := (hs2 γs x) ▸ hy
          rw [hAx, eval_andE, SemVal.elem.injEq, valProp_eq_true] at hax
          have haxG' := (hΨ2z γs (valPair x y)).symm.trans hax.2
          simp only [fstVal_valPair, sndVal_valPair] at haxG'
          let α := splitSortsLeftVal (saTransform τ).sorts γs
          let β := splitSortsRightVal (saTransform τ).sorts γs
          have hwT : bttMem (valPair α x) (eval ρ (saTransform τ).saClass) :=
            (eval_saClass_iff ρ (saTransform τ) _).mpr ⟨α, x, rfl, hα, hx', haxT'⟩
          obtain ⟨hmemT, hrtT⟩ := hBwdT (valPair α x) hwT
          let a := evalElem (Env.cons (valPair α x) ρ) (saTransform τ).fromSA
          obtain ⟨_, hBwdG⟩ := eval_sa_equiv γ (Env.cons a ρ) hγ
          have hwG : bttMem (valPair β y) (eval (Env.cons a ρ) (saTransform γ).saClass) :=
            (eval_saClass_iff _ (saTransform γ) _).mpr
              ⟨β, y, rfl, (eval_setPow_eq (Env.cons a ρ) ρ _).symm ▸ hβ, hy', haxG'⟩
          obtain ⟨hmemG, hrtG⟩ := hBwdG (valPair β y) hwG
          let b := evalElem (Env.cons (valPair β y) (Env.cons a ρ)) (saTransform γ).fromSA
          have hfrVal : evalElem (Env.cons (valPair γs (valPair x y)) ρ)
              (saTransform (.sigma τ γ)).fromSA = valPair a b := by
            rw [hFrom, evalElem_pair]
            exact congrArg₂ valPair
              ((hN1 (valPair γs (valPair x y))).trans (by simp [α, a]))
              ((hN2 (valPair γs (valPair x y))).trans (by simp [α, β, a, b]))
          refine ⟨?_, ?_⟩
          · rw [hfrVal, eval_sigma, bttMem_semSigma]
            exact ⟨a, b, rfl, hmemT, hmemG⟩
          · rw [hfrVal, hTo]
            simp only [evalElem_pair, evalElem_concatSorts, evalElem_fst, evalElem_snd]
            rw [hW1 (valPair a b) (by rintro (_ | _) <;> rfl),
              hW2 (valPair a b) (by rintro (_ | _ | _) <;> rfl)]
            simp only [fstVal_valPair, sndVal_valPair, a, b, hrtT, hrtG]
            exact congrArg (fun u ↦ valPair u (valPair x y)) hcat
  | .var _, _, h | .boolType, _, h | .boolLit _, _, h | .pair _ _, _, h | .fst _, _, h
  | .snd _, _, h | .pi _ _, _, h | .lam _ _, _, h | .app _ _, _, h | .eq _ _, _, h
  | .isoEq _ _ _, _, h | .forallE _ _, _, h | .existsE _ _, _, h | .notE _, _, h
  | .orE _ _, _, h | .andE _ _, _, h | .impE _ _, _, h | .iffE _ _, _, h
  | .theE _ _, _, h => Bool.noConfusion h

end SignatureAxiomEquivalence

section SignatureSimplification

/-- Section 3.5 set-theoretic `Σ`-comprehension simplification (`main.tex:693`):
`Σ_{x : S_{z:s} Φ[z]} S_{y:u} Ψ[x, y] = S_{p : s × u} (Φ[π₁ p] ∧ Ψ[π₁ p, π₂ p])`. -/
theorem semSigmaSet_sep_sep (s u : ZFSet.{u}) (Φ : ZFSet.{u} → Prop)
    (Ψ : ZFSet.{u} → ZFSet.{u} → Prop) :
    semSigmaSet (ZFSet.sep Φ s) (fun x ↦ ZFSet.sep (Ψ x) u) =
      ZFSet.sep (fun p ↦ Φ (fstVal p) ∧ Ψ (fstVal p) (sndVal p))
        (semSigmaSet s (fun _ ↦ u)) := by
  ext p
  simp only [mem_semSigmaSet, ZFSet.mem_sep]
  constructor
  · rintro ⟨a, ⟨ha, hΦ⟩, b, ⟨hb, hΨ⟩, rfl⟩
    exact ⟨⟨a, ha, b, hb, rfl⟩, by simpa using hΦ, by simpa using hΨ⟩
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hΦ, hΨ⟩
    exact ⟨a, ⟨ha, by simpa using hΦ⟩, b, ⟨hb, by simpa using hΨ⟩, rfl⟩

/-- Section 3.5 set-theoretic `Π`-comprehension simplification (`main.tex:695`):
`Π_{x:s} S_{y:u} Φ[x, y] = S_{f : s → u} (∀ x:s. Φ[x, f(x)])`. -/
theorem semPiSet_sep (s u : ZFSet.{u}) (Φ : ZFSet.{u} → ZFSet.{u} → Prop) :
    semPiSet s (fun x ↦ ZFSet.sep (Φ x) u) =
      ZFSet.sep (fun f ↦ ∀ x ∈ s, Φ x (appVal f x)) (semPiSet s (fun _ ↦ u)) := by
  ext f
  simp only [ZFSet.mem_sep]
  constructor
  · intro hf
    have hf' : f ∈ semPiSet s (fun _ ↦ u) := by
      rw [eq_mkFunVal_of_mem_semPiSet hf, mkFunVal_mem_semPiSet]
      intro a ha
      have hfa : appVal f a ∈ ZFSet.sep (Φ a) u := appVal_mem_of_mem_semPiSet hf ha
      exact (ZFSet.mem_sep.mp hfa).1
    refine ⟨hf', fun x hx ↦ ?_⟩
    have hfx : appVal f x ∈ ZFSet.sep (Φ x) u := appVal_mem_of_mem_semPiSet hf hx
    exact (ZFSet.mem_sep.mp hfx).2
  · rintro ⟨hf, hΦ⟩
    rw [eq_mkFunVal_of_mem_semPiSet hf, mkFunVal_mem_semPiSet]
    intro a ha
    exact ZFSet.mem_sep.mpr ⟨appVal_mem_of_mem_semPiSet hf ha, hΦ a ha⟩

/-- Section 3.5 BTT expression-level `Σ`-signature simplification (`main.tex:693`):
when `s` and `u` denote sets (with `u` not depending on `x`),
`Σ_{x : S_{z:s} Φ[z]} S_{y:u} Ψ[x, y]` has the same denotation as
`S_{p : s × u} (Φ[π₁ p] ∧ Ψ[π₁ p, π₂ p])`. -/
theorem eval_sig_simplify_sigma (ρ : Env.{u}) {s u φ ψ : Expr}
    (hs : ∃ S, eval ρ s = .elem (valSet S)) (hu : ∃ U, eval ρ u = .elem (valSet U)) :
    eval ρ (.sigma (.sub s φ) (.sub (shift 1 0 u) ψ)) =
      eval ρ (.sub (prodE s u) (.andE
        (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) φ)
        (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1)) ψ))) := by
  obtain ⟨S, hS⟩ := hs
  obtain ⟨U, hU⟩ := hu
  simp only [eval_sigma, eval_sub, eval_shift_one, hS, hU, semSub_valSet, semSigma_valSet]
  congr 2
  rw [semSigmaSet_sep_sep]
  apply congrArg (fun P ↦ ZFSet.sep P (semSigmaSet S (fun _ ↦ U)))
  funext p
  simp only [eval_andE, SemVal.elem.injEq, valProp_eq_true]
  have h1 : eval (Env.cons p ρ) (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) φ) =
      eval (Env.cons (fstVal p) ρ) φ := by
    rw [eval_psubst_of_isTuple (by rintro (_ | _) <;> trivial)]
    congr 1; funext k; cases k <;> simp
  have h2 : eval (Env.cons p ρ)
      (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1)) ψ) =
      eval (Env.cons (sndVal p) (Env.cons (fstVal p) ρ)) ψ := by
    rw [eval_psubst_of_isTuple (by rintro (_ | _ | _) <;> trivial)]
    congr 1; funext k; match k with
    | 0 => simp
    | 1 => simp
    | k + 2 => simp
  rw [h1, h2]

/-- Section 3.5 BTT expression-level `Π`-signature simplification (`main.tex:695`):
when `s` and `u` denote sets (with `u` not depending on `x`) and `isoDepth φ = 0`,
`eval ρ (Π_{x:s} S_{y:u} Φ[x, y]) = eval ρ (S_{f : s → u} ∀ x:s. Φ[x, f(x)])`. -/
theorem eval_sig_simplify_pi (ρ : Env.{u}) {s u φ : Expr}
    (hs : ∃ S, eval ρ s = .elem (valSet S)) (hu : ∃ U, eval ρ u = .elem (valSet U))
    (hφ : isoDepth φ = 0) :
    eval ρ (.pi s (.sub (shift 1 0 u) φ)) =
      eval ρ (.sub (arrowE s u) (.forallE (shift 1 0 s)
        (psubst (fun | 0 => .app (.var 1) (.var 0) | 1 => .var 0 | k + 2 => .var (k + 2)) φ))) := by
  obtain ⟨S, hS⟩ := hs
  obtain ⟨U, hU⟩ := hu
  simp only [eval_pi, eval_sub, eval_shift_one, evalElem_eq_toElem, hS, hU, semSub_valSet,
    SemVal.toElem_elem, unSetVal_valSet]
  congr 2
  rw [semPiSet_sep]
  apply congrArg (fun P ↦ ZFSet.sep P (semPiSet S (fun _ ↦ U)))
  funext f
  simp only [eval_forallE, eval_shift_one, hS, bttMem_valSet, SemVal.elem.injEq, valProp_eq_true]
  refine propext (forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_)
  have hsub : eval (Env.cons x (Env.cons f ρ))
      (psubst (fun | 0 => .app (.var 1) (.var 0) | 1 => .var 0 | k + 2 => .var (k + 2)) φ) =
      eval (Env.cons (appVal f x) (Env.cons x ρ)) φ := by
    rw [eval_psubst_of_isoDepth_zero (by
      intro k; match k with
      | 0 => simp [eval_app, evalElem_eq_toElem]
      | 1 => simp [eval_var, evalElem_eq_toElem]
      | k + 2 => simp [eval_var, evalElem_eq_toElem]) hφ]
    congr 1; funext k; match k with
    | 0 => simp [evalElem_eq_toElem, eval_app, eval_var]
    | 1 => simp [evalElem_eq_toElem, eval_var]
    | k + 2 => simp [evalElem_eq_toElem, eval_var]
  rw [hsub]

end SignatureSimplification

end

end Papers.arxiv_2104_08958
