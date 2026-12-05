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

public import Papers.arxiv_2104_08958.CtxParamClass

/-!
# Signature-Axiom Isomorphism Correspondence

This module establishes the unconditional bijection between structured `TypeIso` trees and
signature-axiom sort-bijection tuples (`isoTree_sa_correspondence`), yielding a direct semantic
characterization of `.isoEq σ n m` in terms of `TypeIso` (`eval_isoEq_eq_true_iff_exists_typeIso`).

## Main results

- `isoTree_ofSetPow_vals`, `isoProj_splitSortsLeft_ofSetPow`, `isoProj_splitSortsRight_ofSetPow`:
  sort-power `IsoTree` value and projection laws.
- `concatSortsVal_mem_idSetPowSem`, `splitSortsVal_mem_idSetPowSem`: sort-bijection tuple
  concatenation and splitting.
- `isoTree_sa_correspondence`: exact bijection between `TypeIso θ σ t` and signature-axiom
  isomorphism witnesses `(f ∈ idSetPowSem N A₁ A₂, evalTransport ... sa.sig x₁ = x₂)`.
- `eval_isoEq_eq_true_iff_exists_typeIso`: characterizes `eval ρ (.isoEq σ n m) = valBool true`
  directly in terms of `∃ t, TypeIso (IsoEnv.ofEnv ρ) σ t`.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1, 3.3, and 4.1.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section SACorrespondence

/-- Left and right values of `IsoTree.ofSetPow n A₁ A₂ f` recover `A₁` and `A₂` when both belong
to `setPow n`. -/
theorem isoTree_ofSetPow_vals (ρ : Env.{u}) : ∀ (n : ℕ) {A₁ A₂ f : ZFSet.{u}},
    bttMem A₁ (eval ρ (setPow n)) → bttMem A₂ (eval ρ (setPow n)) →
    (IsoTree.ofSetPow n A₁ A₂ f).val₁ = A₁ ∧ (IsoTree.ofSetPow n A₁ A₂ f).val₂ = A₂
  | 0, _, _, _, h1, h2 => by
      obtain ⟨S₁, rfl⟩ := (bttMem_eval_setPow 0 ρ _).mp h1
      obtain ⟨S₂, rfl⟩ := (bttMem_eval_setPow 0 ρ _).mp h2
      simp
  | n + 1, _, _, f, h1, h2 => by
      obtain ⟨S₁, B₁, rfl, hB₁⟩ := (bttMem_eval_setPow (n + 1) ρ _).mp h1
      obtain ⟨S₂, B₂, rfl, hB₂⟩ := (bttMem_eval_setPow (n + 1) ρ _).mp h2
      obtain ⟨ih1, ih2⟩ := isoTree_ofSetPow_vals ρ n (f := sndVal f) hB₁ hB₂
      simp [ih1, ih2]

/-- `isoProj` of `splitSortsLeft` on an `IsoTree.ofSetPow` extracts the left `IsoTree.ofSetPow`. -/
theorem isoProj_splitSortsLeft_ofSetPow (θ : IsoEnv.{u}) :
    ∀ (n m : ℕ) (e : Expr) (C₁ C₂ h : ZFSet.{u}),
    isoProj θ e = IsoTree.ofSetPow (n + m + 1) C₁ C₂ h →
    isoProj θ (splitSortsLeft n e) =
      IsoTree.ofSetPow n (splitSortsLeftVal n C₁) (splitSortsLeftVal n C₂) (splitSortsLeftVal n h)
  | 0, m, e, C₁, C₂, h, he => by
      rw [Nat.zero_add] at he
      simp only [splitSortsLeft, splitSortsLeftVal, isoProj, he, IsoTree.ofSetPow, IsoTree.fst]
  | n + 1, m, e, C₁, C₂, h, he => by
      have heq : n + 1 + m + 1 = (n + m + 1) + 1 := by omega
      rw [heq] at he
      have hsnd : isoProj θ (.snd e) =
          IsoTree.ofSetPow (n + m + 1) (sndVal C₁) (sndVal C₂) (sndVal h) := by
        simp [he]
      have ih := isoProj_splitSortsLeft_ofSetPow θ n m (.snd e) (sndVal C₁) (sndVal C₂) (sndVal h)
        hsnd
      simpa [he] using ih

/-- `isoProj` of `splitSortsRight` on `IsoTree.ofSetPow` extracts the right `IsoTree.ofSetPow`. -/
theorem isoProj_splitSortsRight_ofSetPow (θ : IsoEnv.{u}) :
    ∀ (n m : ℕ) (e : Expr) (C₁ C₂ h : ZFSet.{u}),
    isoProj θ e = IsoTree.ofSetPow (n + m + 1) C₁ C₂ h →
    isoProj θ (splitSortsRight n e) =
      IsoTree.ofSetPow m (splitSortsRightVal n C₁) (splitSortsRightVal n C₂)
        (splitSortsRightVal n h)
  | 0, m, e, C₁, C₂, h, he => by
      rw [Nat.zero_add] at he
      simp only [splitSortsRight, splitSortsRightVal, isoProj, he, IsoTree.ofSetPow, IsoTree.snd]
  | n + 1, m, e, C₁, C₂, h, he => by
      have heq : n + 1 + m + 1 = (n + m + 1) + 1 := by omega
      rw [heq] at he
      have hsnd : isoProj θ (.snd e) =
          IsoTree.ofSetPow (n + m + 1) (sndVal C₁) (sndVal C₂) (sndVal h) := by
        simp [he]
      exact isoProj_splitSortsRight_ofSetPow θ n m (.snd e) (sndVal C₁) (sndVal C₂) (sndVal h) hsnd

/-- `concatSortsVal` combines `idSetPowSem n` and `idSetPowSem m` into `idSetPowSem (n+m+1)`. -/
theorem concatSortsVal_mem_idSetPowSem :
    ∀ (n m : ℕ) {A₁ A₂ B₁ B₂ f g : ZFSet.{u}},
    f ∈ idSetPowSem n A₁ A₂ → g ∈ idSetPowSem m B₁ B₂ →
    concatSortsVal n f g ∈
      idSetPowSem (n + m + 1) (concatSortsVal n A₁ B₁) (concatSortsVal n A₂ B₂) ∧
    splitSortsLeftVal n (concatSortsVal n f g) = f ∧
    splitSortsRightVal n (concatSortsVal n f g) = g
  | 0, m, A₁, A₂, B₁, B₂, f, g, hf, hg => by
      rw [Nat.zero_add]
      simp only [concatSortsVal, splitSortsLeftVal, splitSortsRightVal, idSetPowSem,
        fstVal_valPair, sndVal_valPair, valPair_mem_semSigmaSet] at hf ⊢
      exact ⟨⟨hf, hg⟩, trivial, trivial⟩
  | n + 1, m, A₁, A₂, B₁, B₂, f, g, hf, hg => by
      have heq : n + 1 + m + 1 = (n + m + 1) + 1 := by omega
      rw [heq]
      rw [idSetPowSem_succ, mem_semSigmaSet] at hf
      obtain ⟨f₀, hf₀, f', hf', rfl⟩ := hf
      obtain ⟨hm, hl, hr⟩ := concatSortsVal_mem_idSetPowSem n m hf' hg
      refine ⟨?_, by simpa using hl, by simpa using hr⟩
      simpa [idSetPowSem_succ, valPair_mem_semSigmaSet] using ⟨hf₀, hm⟩

/-- Splitting a member of `idSetPowSem (n+m+1)` produces valid left and right bijection tuples. -/
theorem splitSortsVal_mem_idSetPowSem :
    ∀ (n m : ℕ) {C₁ C₂ h : ZFSet.{u}},
    h ∈ idSetPowSem (n + m + 1) C₁ C₂ →
    splitSortsLeftVal n h ∈ idSetPowSem n (splitSortsLeftVal n C₁) (splitSortsLeftVal n C₂) ∧
    splitSortsRightVal n h ∈ idSetPowSem m (splitSortsRightVal n C₁) (splitSortsRightVal n C₂) ∧
    concatSortsVal n (splitSortsLeftVal n h) (splitSortsRightVal n h) = h
  | 0, m, C₁, C₂, h, hh => by
      rw [Nat.zero_add] at hh
      rw [idSetPowSem_succ, mem_semSigmaSet] at hh
      obtain ⟨h₀, hh₀, h', hh', rfl⟩ := hh
      exact ⟨by simpa using hh₀, by simpa using hh', by simp⟩
  | n + 1, m, C₁, C₂, h, hh => by
      have heq : n + 1 + m + 1 = (n + m + 1) + 1 := by omega
      rw [heq] at hh
      rw [idSetPowSem_succ, mem_semSigmaSet] at hh
      obtain ⟨h₀, hh₀, h', hh', rfl⟩ := hh
      obtain ⟨hl, hr, hcat⟩ := splitSortsVal_mem_idSetPowSem n m hh'
      refine ⟨?_, by simpa using hr, by simpa using hcat⟩
      simpa [idSetPowSem_succ, valPair_mem_semSigmaSet] using ⟨hh₀, hl⟩

private lemma evalElem_pair_eq' (ρ : Env.{u}) (a b : Expr) :
    evalElem ρ (.pair a b) = valPair (evalElem ρ a) (evalElem ρ b) := by
  simp

private lemma evalElem_fst_eq' (ρ : Env.{u}) (a : Expr) :
    evalElem ρ (.fst a) = fstVal (evalElem ρ a) := by
  simp

private lemma evalElem_snd_eq' (ρ : Env.{u}) (a : Expr) :
    evalElem ρ (.snd a) = sndVal (evalElem ρ a) := by
  simp

/-- **Unconditional Signature-Axiom Isomorphism Correspondence**: for EVERY class-shaped expression
`σ`, EVERY `IsoEnv` `θ`, and EVERY `a ∈ eval θ.env₁ σ`, `b ∈ eval θ.env₂ σ`, structured `TypeIso`
trees `t` with `(t.val₁, t.val₂) = (a, b)` correspond bijectively via `saTransform σ` to tuples of
sort bijections `f ∈ idSetPowSem (saTransform σ).sorts A₁ A₂` transporting the signature component
`x₁` to `x₂`, with `fromSA` reconstructing `t` literally. -/
theorem isoTree_sa_correspondence :
    ∀ (σ : Expr), isClassShape σ = true →
    ∀ (θ : IsoEnv.{u}) (a b : ZFSet.{u}),
    bttMem a (eval θ.env₁ σ) → bttMem b (eval θ.env₂ σ) →
    let sa := saTransform σ
    let p₁ := evalElem (Env.cons a θ.env₁) sa.toSA
    let p₂ := evalElem (Env.cons b θ.env₂) sa.toSA
    let A₁ := fstVal p₁; let x₁ := sndVal p₁
    let A₂ := fstVal p₂; let x₂ := sndVal p₂
    (∀ t : IsoTree.{u}, TypeIso θ σ t → t.val₁ = a → t.val₂ = b →
      ∃ f ∈ idSetPowSem sa.sorts A₁ A₂,
        evalTransport (IsoEnv.cons (IsoTree.ofSetPow sa.sorts A₁ A₂ f) θ) sa.sig x₁ = x₂ ∧
        isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow sa.sorts A₁ A₂ f) (.fixed x₁ x₂)) θ)
          sa.fromSA = t) ∧
    (∀ f ∈ idSetPowSem sa.sorts A₁ A₂,
      evalTransport (IsoEnv.cons (IsoTree.ofSetPow sa.sorts A₁ A₂ f) θ) sa.sig x₁ = x₂ →
      let t := isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow sa.sorts A₁ A₂ f) (.fixed x₁ x₂)) θ)
        sa.fromSA
      TypeIso θ σ t ∧ t.val₁ = a ∧ t.val₂ = b)
  | .setType, _, θ, a, b, ha, hb => by
      rw [eval_setType, bttMem_semSett] at ha hb
      obtain ⟨S₁, rfl⟩ := ha; obtain ⟨S₂, rfl⟩ := hb
      have hp1 : evalElem (Env.cons (valSet S₁) θ.env₁) (saTransform .setType).toSA =
          valPair (valSet S₁) (valBool true) := by
        simp
      have hp2 : evalElem (Env.cons (valSet S₂) θ.env₂) (saTransform .setType).toSA =
          valPair (valSet S₂) (valBool true) := by
        simp
      dsimp only
      rw [hp1, hp2, fstVal_valPair, sndVal_valPair, fstVal_valPair, sndVal_valPair]
      constructor
      · intro t ht hv1 hv2
        rw [typeIso_setType] at ht
        obtain ⟨U₁, U₂, f, rfl, hf⟩ := ht
        simp only [isoTree_val₁_sort, isoTree_val₂_sort, valSet_inj] at hv1 hv2
        subst hv1; subst hv2
        refine ⟨f, by simpa using hf, ?_, ?_⟩
        · exact evalTransport_boolType _ rfl _
        · simp
      · intro f hf _
        have hf' : f ∈ semBijSet S₁ S₂ := by simpa [unSetVal_valSet] using hf
        simpa [unSetVal_valSet] using typeIso_setType.mpr ⟨S₁, S₂, f, rfl, hf'⟩
  | .sub τ φ, hc, θ, a, b, ha, hb => by
      rw [isClassShape_sub] at hc
      rw [eval_sub, bttMem_semSub] at ha hb
      obtain ⟨hFwd, hBwd⟩ := isoTree_sa_correspondence τ hc θ a b ha.1 hb.1
      dsimp only at hFwd hBwd ⊢
      constructor
      · intro t ht hv1 hv2
        rw [typeIso_sub_of_isClassShape hc] at ht
        exact hFwd t ht.1 hv1 hv2
      · intro f hf htr
        obtain ⟨ht, hv1, hv2⟩ := hBwd f hf htr
        exact ⟨(typeIso_sub_of_isClassShape hc).mpr ⟨ht, hv1.symm ▸ ha.2, hv2.symm ▸ hb.2⟩,
          hv1, hv2⟩
  | .sigma τ γ, hc, θ, a, b, ha, hb => by
      simp only [isClassShape_sigma, Bool.or_eq_true] at hc
      rw [eval_sigma, bttMem_semSigma] at ha hb
      obtain ⟨a₁, a₂, rfl, ha₁, ha₂⟩ := ha
      obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := hb
      cases hτ : isClassShape τ <;> cases hγ : isClassShape γ
      · rw [hτ, hγ] at hc; simp at hc
      · -- Case: τ is a set, γ is a class
        have hW : ∀ (ρ : Env.{u}) (x y : ZFSet.{u}) {sub : ℕ → Expr},
            (∀ k, sub k = match k with
              | 0 => .snd (.var 0)
              | 1 => .fst (.var 0)
              | k + 2 => .var (k + 1)) →
            evalElem (Env.cons (valPair x y) ρ) (psubst sub (saTransform γ).toSA) =
              evalElem (Env.cons y (Env.cons x ρ)) (saTransform γ).toSA := by
          intro ρ x y sub hsub
          rw [evalElem_psubst_of_isTuple
            (by intro k; rw [hsub]; rcases k with _ | _ | _ <;> trivial)]
          congr 1; funext k; rw [hsub]; match k with
          | 0 => simp
          | 1 => simp
          | k + 2 => simp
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
                | 1 => .fst (.snd (.var 0)) | k + 2 => .var (k + 1))
                (saTransform γ).fromSA) := by simp [hτ, hγ]; rfl
        have hSig : (saTransform (.sigma τ γ)).sig =
            .sigma (shift 1 0 τ) (swap01 (saTransform γ).sig) := by simp [hτ, hγ]
        have hp1 : evalElem (Env.cons (valPair a₁ a₂) θ.env₁) (saTransform (.sigma τ γ)).toSA =
            valPair (fstVal (evalElem (Env.cons a₂ (Env.cons a₁ θ.env₁)) (saTransform γ).toSA))
              (valPair a₁
                (sndVal (evalElem (Env.cons a₂ (Env.cons a₁ θ.env₁)) (saTransform γ).toSA))) := by
          rw [hTo]
          simp only [evalElem_pair, evalElem_fst, evalElem_snd, evalElem_var, Env.cons_zero]
          rw [hW θ.env₁ a₁ a₂ (by rintro (_ | _ | _) <;> rfl)]
          simp
        have hp2 : evalElem (Env.cons (valPair b₁ b₂) θ.env₂) (saTransform (.sigma τ γ)).toSA =
            valPair (fstVal (evalElem (Env.cons b₂ (Env.cons b₁ θ.env₂)) (saTransform γ).toSA))
              (valPair b₁
                (sndVal (evalElem (Env.cons b₂ (Env.cons b₁ θ.env₂)) (saTransform γ).toSA))) := by
          rw [hTo]
          simp only [evalElem_pair, evalElem_fst, evalElem_snd, evalElem_var, Env.cons_zero]
          rw [hW θ.env₂ b₁ b₂ (by rintro (_ | _ | _) <;> rfl)]
          simp
        set p₁γ := evalElem (Env.cons a₂ (Env.cons a₁ θ.env₁)) (saTransform γ).toSA
        set p₂γ := evalElem (Env.cons b₂ (Env.cons b₁ θ.env₂)) (saTransform γ).toSA
        set A₁ := fstVal p₁γ; set x₁ := sndVal p₁γ
        set A₂ := fstVal p₂γ; set x₂ := sndVal p₂γ
        have hA1 : bttMem A₁ (eval (Env.cons a₁ θ.env₁) (setPow (saTransform γ).sorts)) := by
          have hmem := ((eval_sa_equiv γ (Env.cons a₁ θ.env₁) hγ).1 a₂ ha₂).1
          simp only [eval_sigma, bttMem_semSigma] at hmem
          obtain ⟨α, _, hαeq, hα, _⟩ := hmem
          have : A₁ = α := by simp [A₁, p₁γ, hαeq]
          rwa [this]
        have hA2 : bttMem A₂ (eval (Env.cons b₁ θ.env₂) (setPow (saTransform γ).sorts)) := by
          have hmem := ((eval_sa_equiv γ (Env.cons b₁ θ.env₂) hγ).1 b₂ hb₂).1
          simp only [eval_sigma, bttMem_semSigma] at hmem
          obtain ⟨α, _, hαeq, hα, _⟩ := hmem
          have : A₂ = α := by simp [A₂, p₂γ, hαeq]
          rwa [this]
        have hM : ∀ (f : ZFSet.{u}) {sub : ℕ → Expr},
            (∀ k, sub k = match k with
              | 0 => .pair (.fst (.var 0)) (.snd (.snd (.var 0)))
              | 1 => .fst (.snd (.var 0))
              | k + 2 => .var (k + 1)) →
            isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (saTransform γ).sorts A₁ A₂ f)
                (.fixed (valPair a₁ x₁) (valPair b₁ x₂))) θ)
              (psubst sub (saTransform γ).fromSA) =
            isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (saTransform γ).sorts A₁ A₂ f)
                (.fixed x₁ x₂)) (IsoEnv.cons (.fixed a₁ b₁) θ))
              (saTransform γ).fromSA := by
          intro f sub hsub
          refine isoProj_psubst_of_isTuple (fun k ↦ ?_) (isTupleExpr_saTransform γ).2
          rw [hsub]; match k with
          | 0 => simp
          | 1 => simp
          | k + 2 => simp
        have htr_eq : ∀ f : ZFSet.{u},
            evalTransport (IsoEnv.cons (IsoTree.ofSetPow (saTransform γ).sorts A₁ A₂ f) θ)
              (saTransform (.sigma τ γ)).sig (valPair a₁ x₁) =
            valPair (evalTransport θ τ a₁)
              (evalTransport (IsoEnv.cons (IsoTree.ofSetPow (saTransform γ).sorts A₁ A₂ f)
                (IsoEnv.cons (.fixed a₁ (evalTransport θ τ a₁)) θ)) (saTransform γ).sig x₁) := by
          intro f
          rw [hSig]
          rw [evalTransport_sigma _ rfl, fstVal_valPair, sndVal_valPair, evalTransport_shift_one]
          congr 1
          refine evalTransport_psubst_of_isTuple_eq (saTransform γ).sig x₁
            (by rintro (_ | _ | _) <;> trivial) ?_ ?_ ?_
          · funext k; match k with
            | 0 => simp [IsoEnv.env₁_at]
            | 1 => simp [IsoEnv.env₁_at]
            | k + 2 => simp [IsoEnv.env₁_at]
          · funext k; match k with
            | 0 => simp [IsoEnv.env₂_at]
            | 1 => simp [IsoEnv.env₂_at]
            | k + 2 => simp [IsoEnv.env₂_at]
          · rintro (_ | _ | k) <;> simp
        dsimp only
        rw [hp1, hp2, fstVal_valPair, sndVal_valPair, fstVal_valPair, sndVal_valPair]
        constructor
        · intro t ht hv1 hv2
          rw [typeIso_sigma_of_isClassShape (by simp [hγ])] at ht
          obtain ⟨t₁, t₂, rfl, ht₁, ht₂⟩ := ht
          rw [typeIso_of_not_isClassShape hτ] at ht₁
          obtain ⟨v₁, v₂, rfl, _, _, htr1⟩ := ht₁
          simp only [isoTree_val₁_pair, isoTree_val₁_fixed, isoTree_val₂_pair,
            isoTree_val₂_fixed, valPair_inj] at hv1 hv2
          obtain ⟨hva, hvb⟩ := hv1; obtain ⟨hvc, hvd⟩ := hv2
          subst hva; subst hvc
          have hγc := (isoTree_sa_correspondence γ hγ (IsoEnv.cons (.fixed v₁ v₂) θ)
            a₂ b₂ (by simpa using ha₂) (by simpa using hb₂)).1 t₂ ht₂ hvb hvd
          obtain ⟨f, hf, htr2, hfrom2⟩ := hγc
          simp only [IsoEnv.env₁_cons, IsoEnv.env₂_cons, isoTree_val₁_fixed,
            isoTree_val₂_fixed] at hf htr2 hfrom2
          have hsorts : (saTransform (.sigma τ γ)).sorts = (saTransform γ).sorts := by
            simp [hτ, hγ]
          refine ⟨f, by rwa [hsorts], ?_, ?_⟩
          · rw [hsorts, htr_eq f, ← htr1, htr2]
          · rw [hsorts, hFrom, isoProj_pair, hM f (by rintro (_ | _ | _) <;> rfl), hfrom2]
            simp
        · intro f hf htr
          have hsorts : (saTransform (.sigma τ γ)).sorts = (saTransform γ).sorts := by
            simp [hτ, hγ]
          rw [hsorts] at hf htr
          rw [htr_eq f, valPair_inj] at htr
          obtain ⟨hb1_eq, htr2⟩ := htr
          rw [hb1_eq] at htr2
          have hγb := (isoTree_sa_correspondence γ hγ (IsoEnv.cons (.fixed a₁ b₁) θ)
            a₂ b₂ (by simpa using ha₂) (by simpa using hb₂)).2 f (by simpa using hf)
              (by simpa using htr2)
          simp only [IsoEnv.env₁_cons, IsoEnv.env₂_cons, isoTree_val₁_fixed,
            isoTree_val₂_fixed] at hγb
          obtain ⟨ht₂, h2v1, h2v2⟩ := hγb
          have hfrom_eq : isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (saTransform γ).sorts
              A₁ A₂ f) (.fixed (valPair a₁ x₁) (valPair b₁ x₂))) θ)
              (saTransform (.sigma τ γ)).fromSA =
            .pair (.fixed a₁ b₁) (isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow
              (saTransform γ).sorts A₁ A₂ f) (.fixed x₁ x₂)) (IsoEnv.cons (.fixed a₁ b₁) θ))
              (saTransform γ).fromSA) := by
            rw [hFrom, isoProj_pair, hM f (by rintro (_ | _ | _) <;> rfl)]
            simp
          rw [hsorts, hfrom_eq]
          refine ⟨(typeIso_sigma_of_isClassShape (by simp [hγ])).mpr
            ⟨.fixed a₁ b₁, _, rfl, (typeIso_of_not_isClassShape hτ).mpr
              ⟨a₁, b₁, rfl, ha₁, hb₁, hb1_eq.symm⟩, ht₂⟩, ?_, ?_⟩
          · simpa using h2v1
          · simpa using h2v2
      · -- Case: τ is a class, γ is a set
        have hW : ∀ (ρ : Env.{u}) (x y : ZFSet.{u}) {sub : ℕ → Expr},
            (∀ k, sub k = match k with
              | 0 => .fst (.var 0)
              | k + 1 => .var (k + 1)) →
            evalElem (Env.cons (valPair x y) ρ) (psubst sub (saTransform τ).toSA) =
              evalElem (Env.cons x ρ) (saTransform τ).toSA := by
          intro ρ x y sub hsub
          rw [evalElem_psubst_of_isTuple (by intro k; rw [hsub]; rcases k with _ | _ <;> trivial)]
          congr 1; funext k; rw [hsub]; match k with
          | 0 => simp
          | k + 1 => simp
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
        have hSig : (saTransform (.sigma τ γ)).sig =
            .sigma (.sub (saTransform τ).sig (saTransform τ).ax)
              (psubst (fun
                | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                  (saTransform τ).fromSA
                | k + 1 => .var (k + 2)) γ) := by simp [hτ, hγ]; rfl
        have hp1 : evalElem (Env.cons (valPair a₁ a₂) θ.env₁) (saTransform (.sigma τ γ)).toSA =
            valPair (fstVal (evalElem (Env.cons a₁ θ.env₁) (saTransform τ).toSA))
              (valPair (sndVal (evalElem (Env.cons a₁ θ.env₁) (saTransform τ).toSA)) a₂) := by
          rw [hTo]
          simp only [evalElem_pair, evalElem_fst, evalElem_snd, evalElem_var, Env.cons_zero]
          rw [hW θ.env₁ a₁ a₂ (by rintro (_ | _) <;> rfl)]
          simp
        have hp2 : evalElem (Env.cons (valPair b₁ b₂) θ.env₂) (saTransform (.sigma τ γ)).toSA =
            valPair (fstVal (evalElem (Env.cons b₁ θ.env₂) (saTransform τ).toSA))
              (valPair (sndVal (evalElem (Env.cons b₁ θ.env₂) (saTransform τ).toSA)) b₂) := by
          rw [hTo]
          simp only [evalElem_pair, evalElem_fst, evalElem_snd, evalElem_var, Env.cons_zero]
          rw [hW θ.env₂ b₁ b₂ (by rintro (_ | _) <;> rfl)]
          simp
        set p₁τ := evalElem (Env.cons a₁ θ.env₁) (saTransform τ).toSA
        set p₂τ := evalElem (Env.cons b₁ θ.env₂) (saTransform τ).toSA
        set A₁ := fstVal p₁τ; set x₁ := sndVal p₁τ
        set A₂ := fstVal p₂τ; set x₂ := sndVal p₂τ
        have hEqτ1 := (eval_sa_equiv τ θ.env₁ hτ).1 a₁ ha₁
        have hEqτ2 := (eval_sa_equiv τ θ.env₂ hτ).1 b₁ hb₁
        have hp1τ_pair : p₁τ = valPair A₁ x₁ := by
          have hm := hEqτ1.1; simp only [eval_sigma, bttMem_semSigma] at hm
          obtain ⟨α, x, heq, _, _⟩ := hm; simp [A₁, x₁, p₁τ, heq]
        have hp2τ_pair : p₂τ = valPair A₂ x₂ := by
          have hm := hEqτ2.1; simp only [eval_sigma, bttMem_semSigma] at hm
          obtain ⟨α, x, heq, _, _⟩ := hm; simp [A₂, x₂, p₂τ, heq]
        have hA1 : bttMem A₁ (eval θ.env₁ (setPow (saTransform τ).sorts)) := by
          have hm := hEqτ1.1; simp only [eval_sigma, bttMem_semSigma] at hm
          obtain ⟨α, _, heq, hα, _⟩ := hm
          have : A₁ = α := by simp [A₁, p₁τ, heq]
          rwa [this]
        have hA2 : bttMem A₂ (eval θ.env₂ (setPow (saTransform τ).sorts)) := by
          have hm := hEqτ2.1; simp only [eval_sigma, bttMem_semSigma] at hm
          obtain ⟨α, _, heq, hα, _⟩ := hm
          have : A₂ = α := by simp [A₂, p₂τ, heq]
          rwa [this]
        have hN1 : ∀ (f : ZFSet.{u}) {sub : ℕ → Expr},
            (∀ k, sub k = match k with
              | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0)))
              | k + 1 => .var (k + 1)) →
            isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (saTransform τ).sorts A₁ A₂ f)
                (.fixed (valPair x₁ a₂) (valPair x₂ b₂))) θ)
              (psubst sub (saTransform τ).fromSA) =
            isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (saTransform τ).sorts A₁ A₂ f)
                (.fixed x₁ x₂)) θ) (saTransform τ).fromSA := by
          intro f sub hsub
          refine isoProj_psubst_of_isTuple (fun k ↦ ?_) (isTupleExpr_saTransform τ).2
          rw [hsub]; match k with
          | 0 => simp
          | k + 1 => simp
        have htr_snd : ∀ (f : ZFSet.{u}) (htr1 : evalTransport (IsoEnv.cons
              (IsoTree.ofSetPow (saTransform τ).sorts A₁ A₂ f) θ) (saTransform τ).sig x₁ = x₂),
            let t₁ := isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (saTransform τ).sorts A₁ A₂ f)
              (.fixed x₁ x₂)) θ) (saTransform τ).fromSA
            t₁.val₁ = a₁ → t₁.val₂ = b₁ →
            evalTransport (IsoEnv.cons (IsoTree.ofSetPow (saTransform τ).sorts A₁ A₂ f) θ)
              (saTransform (.sigma τ γ)).sig (valPair x₁ a₂) =
            valPair x₂ (evalTransport (IsoEnv.cons t₁ θ) γ a₂) := by
          intro f htr1 t₁ hv1 hv2
          rw [hSig]
          rw [evalTransport_sigma _ rfl, fstVal_valPair, sndVal_valPair, evalTransport_sub, htr1]
          congr 1
          obtain ⟨hA1v, hA2v⟩ := isoTree_ofSetPow_vals θ.env₁ (saTransform τ).sorts (f := f)
            hA1 (by rwa [eval_setPow_eq _ θ.env₂])
          have hsub_tr : ∀ {sub : ℕ → Expr} {sub0 : ℕ → Expr},
              (∀ k, sub k = match k with
                | 0 => psubst sub0 (saTransform τ).fromSA
                | k + 1 => .var (k + 2)) →
              (∀ k, sub0 k = match k with | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) →
              evalTransport (IsoEnv.cons (.fixed x₁ x₂)
                  (IsoEnv.cons (IsoTree.ofSetPow (saTransform τ).sorts A₁ A₂ f) θ))
                (psubst sub γ) a₂ =
              evalTransport (IsoEnv.cons t₁ θ) γ a₂ := by
            intro sub sub0 hsub hsub0
            have hxτ_tup : IsTupleExpr (psubst sub0 (saTransform τ).fromSA) :=
              isTupleExpr_psubst (fun k ↦ by
                  rw [hsub0]; rcases k with _ | _ <;> simp [isTupleExpr_pair_iff])
                (isTupleExpr_saTransform τ).2
            have hxτ_ev : ∀ (ρ : Env.{u}) (A x : ZFSet.{u}),
                evalElem (Env.cons x (Env.cons A ρ)) (psubst sub0 (saTransform τ).fromSA) =
                evalElem (Env.cons (valPair A x) ρ) (saTransform τ).fromSA := by
              intro ρ A x
              rw [evalElem_psubst_of_isTuple (fun k ↦ by
                rw [hsub0]; rcases k with _ | _ <;> simp [isTupleExpr_pair_iff])]
              congr 1; funext k; rw [hsub0]; cases k with
              | zero => simp
              | succ k => simp
            refine evalTransport_psubst_of_isTuple_eq γ a₂
              (fun k ↦ by rw [hsub]; rcases k with _ | _ <;> simp [hxτ_tup]) ?_ ?_ ?_
            · funext k; rw [hsub]; cases k with
              | zero =>
                simp only [IsoEnv.env₁_cons, Env.cons_zero, hv1, isoTree_val₁_fixed, hA1v, hxτ_ev]
                rw [← hp1τ_pair]; exact hEqτ1.2.symm
              | succ k => simp [IsoEnv.env₁_cons]
            · funext k; rw [hsub]; cases k with
              | zero =>
                simp only [IsoEnv.env₂_cons, Env.cons_zero, hv2, isoTree_val₂_fixed, hA2v, hxτ_ev]
                rw [← hp2τ_pair]; exact hEqτ2.2.symm
              | succ k => simp [IsoEnv.env₂_cons]
            · intro k; rw [hsub]; cases k with
              | zero =>
                exact isoProj_psubst_of_isTuple
                  (fun j ↦ by rw [hsub0]; rcases j with _ | _ <;> simp)
                  (isTupleExpr_saTransform τ).2
              | succ k => simp
          exact hsub_tr (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
        dsimp only
        rw [hp1, hp2, fstVal_valPair, sndVal_valPair, fstVal_valPair, sndVal_valPair]
        constructor
        · intro t ht hv1 hv2
          rw [typeIso_sigma_of_isClassShape (by simp [hτ])] at ht
          obtain ⟨t₁, t₂, rfl, ht₁, ht₂⟩ := ht
          rw [typeIso_of_not_isClassShape hγ] at ht₂
          obtain ⟨v₁, v₂, rfl, _, _, htr2⟩ := ht₂
          simp only [isoTree_val₁_pair, isoTree_val₁_fixed, isoTree_val₂_pair,
            isoTree_val₂_fixed, valPair_inj] at hv1 hv2
          obtain ⟨h1v1, h2v1⟩ := hv1; obtain ⟨h1v2, h2v2⟩ := hv2
          subst h2v1; subst h2v2
          obtain ⟨f, hf, htr1, hfrom1⟩ :=
            (isoTree_sa_correspondence τ hτ θ a₁ b₁ ha₁ hb₁).1 t₁ ht₁ h1v1 h1v2
          have hsorts : (saTransform (.sigma τ γ)).sorts = (saTransform τ).sorts := by
            simp [hτ, hγ]
          refine ⟨f, by rwa [hsorts], ?_, ?_⟩
          · rw [hsorts, htr_snd f htr1 (hfrom1.symm ▸ h1v1) (hfrom1.symm ▸ h1v2), hfrom1, ← htr2]
          · rw [hsorts, hFrom, isoProj_pair, hN1 f (by rintro (_ | _) <;> rfl), hfrom1]
            simp
        · intro f hf htr
          have hsorts : (saTransform (.sigma τ γ)).sorts = (saTransform τ).sorts := by
            simp [hτ, hγ]
          rw [hsorts] at hf htr
          have htr1 : evalTransport (IsoEnv.cons (IsoTree.ofSetPow (saTransform τ).sorts A₁ A₂ f) θ)
              (saTransform τ).sig x₁ = x₂ := by
            rw [hSig] at htr
            rw [evalTransport_sigma _ rfl, fstVal_valPair, evalTransport_sub, valPair_inj] at htr
            exact htr.1
          obtain ⟨ht₁, h1v1, h1v2⟩ :=
            (isoTree_sa_correspondence τ hτ θ a₁ b₁ ha₁ hb₁).2 f hf htr1
          rw [htr_snd f htr1 h1v1 h1v2, valPair_inj] at htr
          have hfrom_eq : isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (saTransform τ).sorts
              A₁ A₂ f) (.fixed (valPair x₁ a₂) (valPair x₂ b₂))) θ)
              (saTransform (.sigma τ γ)).fromSA =
            .pair (isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (saTransform τ).sorts A₁ A₂ f)
              (.fixed x₁ x₂)) θ) (saTransform τ).fromSA) (.fixed a₂ b₂) := by
            rw [hFrom, isoProj_pair, hN1 f (by rintro (_ | _) <;> rfl)]
            simp
          rw [hsorts, hfrom_eq]
          have h1v1' : (isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (saTransform τ).sorts A₁ A₂ f)
              (.fixed x₁ x₂)) θ) (saTransform τ).fromSA).val₁ = a₁ := h1v1
          have h1v2' : (isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (saTransform τ).sorts A₁ A₂ f)
              (.fixed x₁ x₂)) θ) (saTransform τ).fromSA).val₂ = b₁ := h1v2
          refine ⟨(typeIso_sigma_of_isClassShape (by simp [hτ])).mpr
            ⟨_, .fixed a₂ b₂, rfl, ht₁, (typeIso_of_not_isClassShape hγ).mpr
              ⟨a₂, b₂, rfl, by rw [IsoEnv.env₁_cons, h1v1']; exact ha₂,
                by rw [IsoEnv.env₂_cons, h1v2']; exact hb₂, htr.2.symm⟩⟩, ?_, ?_⟩
          · simpa using h1v1'
          · simpa using h1v2'
      · -- Case: both τ and γ are classes
        set n := (saTransform τ).sorts
        set m := (saTransform γ).sorts
        have hW1 : ∀ (ρ : Env.{u}) (x y : ZFSet.{u}) {sub : ℕ → Expr},
            (∀ k, sub k = match k with | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) →
            evalElem (Env.cons (valPair x y) ρ) (psubst sub (saTransform τ).toSA) =
              evalElem (Env.cons x ρ) (saTransform τ).toSA := by
          intro ρ x y sub hsub
          rw [evalElem_psubst_of_isTuple (by intro k; rw [hsub]; rcases k with _ | _ <;> trivial)]
          congr 1; funext k; rw [hsub]; match k with
          | 0 => simp
          | k + 1 => simp
        have hW2 : ∀ (ρ : Env.{u}) (x y : ZFSet.{u}) {sub : ℕ → Expr},
            (∀ k, sub k = match k with
              | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1)) →
            evalElem (Env.cons (valPair x y) ρ) (psubst sub (saTransform γ).toSA) =
              evalElem (Env.cons y (Env.cons x ρ)) (saTransform γ).toSA := by
          intro ρ x y sub hsub
          rw [evalElem_psubst_of_isTuple
            (by intro k; rw [hsub]; rcases k with _ | _ | _ <;> trivial)]
          congr 1; funext k; rw [hsub]; match k with
          | 0 => simp
          | 1 => simp
          | k + 2 => simp
        have hSig : (saTransform (.sigma τ γ)).sig =
            .sigma
              (.sub (psubst (fun | 0 => splitSortsLeft n (.var 0) | k + 1 => .var (k + 1))
                  (saTransform τ).sig)
                (psubst (fun
                  | 0 => .var 0
                  | 1 => splitSortsLeft n (.var 1)
                  | k + 2 => .var (k + 2)) (saTransform τ).ax))
              (psubst (fun
                | 0 => splitSortsRight n (.var 1)
                | 1 => psubst (fun
                    | 0 => .pair (splitSortsLeft n (.var 1)) (.var 0)
                    | k + 1 => .var (k + 2)) (saTransform τ).fromSA
                | k + 2 => .var (k + 2)) (saTransform γ).sig) := by
          simpa [hτ, hγ, n] using ⟨⟨rfl, rfl⟩, rfl⟩
        have hTo : (saTransform (.sigma τ γ)).toSA =
            .pair
              (concatSorts n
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
          simpa [hτ, hγ, n] using ⟨rfl, ⟨rfl, rfl⟩⟩
        have hFrom : (saTransform (.sigma τ γ)).fromSA =
            .pair
              (psubst (fun
                | 0 => .pair (splitSortsLeft n (.fst (.var 0))) (.fst (.snd (.var 0)))
                | k + 1 => .var (k + 1)) (saTransform τ).fromSA)
              (psubst (fun
                | 0 => .pair (splitSortsRight n (.fst (.var 0))) (.snd (.snd (.var 0)))
                | 1 => psubst (fun
                    | 0 => .pair (splitSortsLeft n (.fst (.var 0))) (.fst (.snd (.var 0)))
                    | k + 1 => .var (k + 1)) (saTransform τ).fromSA
                | k + 2 => .var (k + 1)) (saTransform γ).fromSA) := by
          simpa [hτ, hγ, n] using ⟨rfl, rfl⟩
        set p₁τ := evalElem (Env.cons a₁ θ.env₁) (saTransform τ).toSA
        set p₂τ := evalElem (Env.cons b₁ θ.env₂) (saTransform τ).toSA
        set A₁τ := fstVal p₁τ; set x₁τ := sndVal p₁τ
        set A₂τ := fstVal p₂τ; set x₂τ := sndVal p₂τ
        set p₁γ := evalElem (Env.cons a₂ (Env.cons a₁ θ.env₁)) (saTransform γ).toSA
        set p₂γ := evalElem (Env.cons b₂ (Env.cons b₁ θ.env₂)) (saTransform γ).toSA
        set A₁γ := fstVal p₁γ; set x₁γ := sndVal p₁γ
        set A₂γ := fstVal p₂γ; set x₂γ := sndVal p₂γ
        have hp1 : evalElem (Env.cons (valPair a₁ a₂) θ.env₁) (saTransform (.sigma τ γ)).toSA =
            valPair (concatSortsVal n A₁τ A₁γ) (valPair x₁τ x₁γ) := by
          rw [hTo]
          simp only [evalElem_pair, evalElem_concatSorts, evalElem_fst, evalElem_snd]
          rw [hW1 θ.env₁ a₁ a₂ (by rintro (_ | _) <;> rfl),
            hW2 θ.env₁ a₁ a₂ (by rintro (_ | _ | _) <;> rfl)]
        have hp2 : evalElem (Env.cons (valPair b₁ b₂) θ.env₂) (saTransform (.sigma τ γ)).toSA =
            valPair (concatSortsVal n A₂τ A₂γ) (valPair x₂τ x₂γ) := by
          rw [hTo]
          simp only [evalElem_pair, evalElem_concatSorts, evalElem_fst, evalElem_snd]
          rw [hW1 θ.env₂ b₁ b₂ (by rintro (_ | _) <;> rfl),
            hW2 θ.env₂ b₁ b₂ (by rintro (_ | _ | _) <;> rfl)]
        have hEqτ1 := (eval_sa_equiv τ θ.env₁ hτ).1 a₁ ha₁
        have hEqτ2 := (eval_sa_equiv τ θ.env₂ hτ).1 b₁ hb₁
        have hEqγ1 := (eval_sa_equiv γ (Env.cons a₁ θ.env₁) hγ).1 a₂ ha₂
        have hEqγ2 := (eval_sa_equiv γ (Env.cons b₁ θ.env₂) hγ).1 b₂ hb₂
        have hp1τ_pair : p₁τ = valPair A₁τ x₁τ := by
          have hm := hEqτ1.1; simp only [eval_sigma, bttMem_semSigma] at hm
          obtain ⟨α, x, heq, _, _⟩ := hm; simp [A₁τ, x₁τ, p₁τ, heq]
        have hp2τ_pair : p₂τ = valPair A₂τ x₂τ := by
          have hm := hEqτ2.1; simp only [eval_sigma, bttMem_semSigma] at hm
          obtain ⟨α, x, heq, _, _⟩ := hm; simp [A₂τ, x₂τ, p₂τ, heq]
        have hA1τ : bttMem A₁τ (eval θ.env₁ (setPow n)) := by
          have hm := hEqτ1.1; simp only [eval_sigma, bttMem_semSigma] at hm
          obtain ⟨α, _, heq, hα, _⟩ := hm; have : A₁τ = α := by simp [A₁τ, p₁τ, heq]
          rwa [this]
        have hA2τ : bttMem A₂τ (eval θ.env₂ (setPow n)) := by
          have hm := hEqτ2.1; simp only [eval_sigma, bttMem_semSigma] at hm
          obtain ⟨α, _, heq, hα, _⟩ := hm; have : A₂τ = α := by simp [A₂τ, p₂τ, heq]
          rwa [this]
        have hA1γ : bttMem A₁γ (eval θ.env₁ (setPow m)) := by
          have hm := hEqγ1.1; simp only [eval_sigma, bttMem_semSigma] at hm
          obtain ⟨α, _, heq, hα, _⟩ := hm; have : A₁γ = α := by simp [A₁γ, p₁γ, heq]
          rw [this]; rwa [eval_setPow_eq _ (Env.cons a₁ θ.env₁)]
        have hA2γ : bttMem A₂γ (eval θ.env₂ (setPow m)) := by
          have hm := hEqγ2.1; simp only [eval_sigma, bttMem_semSigma] at hm
          obtain ⟨α, _, heq, hα, _⟩ := hm; have : A₂γ = α := by simp [A₂γ, p₂γ, heq]
          rw [this]; rwa [eval_setPow_eq _ (Env.cons b₁ θ.env₂)]
        obtain ⟨hCat1, hSpL1, hSpR1⟩ := concatSortsVal_mem_and_split θ.env₁ n m hA1τ hA1γ
        obtain ⟨hCat2, hSpL2, hSpR2⟩ := concatSortsVal_mem_and_split θ.env₂ n m hA2τ hA2γ
        have hN12 : ∀ (f : ZFSet.{u}),
            let fτ := splitSortsLeftVal n f
            let fγ := splitSortsRightVal n f
            let t₁ := isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow n A₁τ A₂τ fτ)
              (.fixed x₁τ x₂τ)) θ) (saTransform τ).fromSA
            let t₂ := isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow m A₁γ A₂γ fγ)
              (.fixed x₁γ x₂γ)) (IsoEnv.cons t₁ θ)) (saTransform γ).fromSA
            isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (n + m + 1)
                (concatSortsVal n A₁τ A₁γ) (concatSortsVal n A₂τ A₂γ) f)
                (.fixed (valPair x₁τ x₁γ) (valPair x₂τ x₂γ))) θ)
              (saTransform (.sigma τ γ)).fromSA = .pair t₁ t₂ := by
          intro f
          let θ₀ := IsoEnv.cons (.pair (IsoTree.ofSetPow (n + m + 1)
            (concatSortsVal n A₁τ A₁γ) (concatSortsVal n A₂τ A₂γ) f)
            (.fixed (valPair x₁τ x₁γ) (valPair x₂τ x₂γ))) θ
          have hL : isoProj θ₀ (splitSortsLeft n (.fst (.var 0))) =
              IsoTree.ofSetPow n A₁τ A₂τ (splitSortsLeftVal n f) := by
            have := isoProj_splitSortsLeft_ofSetPow θ₀ n m (.fst (.var 0))
              (concatSortsVal n A₁τ A₁γ) (concatSortsVal n A₂τ A₂γ) f
              (by simp [θ₀])
            rwa [hSpL1, hSpL2] at this
          have hR : isoProj θ₀ (splitSortsRight n (.fst (.var 0))) =
              IsoTree.ofSetPow m A₁γ A₂γ (splitSortsRightVal n f) := by
            have := isoProj_splitSortsRight_ofSetPow θ₀ n m (.fst (.var 0))
              (concatSortsVal n A₁τ A₁γ) (concatSortsVal n A₂τ A₂γ) f
              (by simp [θ₀])
            rwa [hSpR1, hSpR2] at this
          have h1 : ∀ {sub : ℕ → Expr},
              (∀ k, sub k = match k with
                | 0 => .pair (splitSortsLeft n (.fst (.var 0))) (.fst (.snd (.var 0)))
                | k + 1 => .var (k + 1)) →
              isoProj θ₀ (psubst sub (saTransform τ).fromSA) =
                isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow n A₁τ A₂τ (splitSortsLeftVal n f))
                  (.fixed x₁τ x₂τ)) θ) (saTransform τ).fromSA := by
            intro sub hsub
            refine isoProj_psubst_of_isTuple (fun k ↦ ?_) (isTupleExpr_saTransform τ).2
            rw [hsub]; match k with
            | 0 => rw [isoProj_pair, hL]; simp [θ₀]
            | k + 1 => simp [θ₀]
          have h2 : ∀ {sub : ℕ → Expr} {N₁ : Expr},
              (∀ k, sub k = match k with
                | 0 => .pair (splitSortsRight n (.fst (.var 0))) (.snd (.snd (.var 0)))
                | 1 => N₁
                | k + 2 => .var (k + 1)) →
              isoProj θ₀ N₁ = isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow n A₁τ A₂τ
                (splitSortsLeftVal n f)) (.fixed x₁τ x₂τ)) θ) (saTransform τ).fromSA →
              isoProj θ₀ (psubst sub (saTransform γ).fromSA) =
                isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow m A₁γ A₂γ (splitSortsRightVal n f))
                  (.fixed x₁γ x₂γ)) (IsoEnv.cons (isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow n
                    A₁τ A₂τ (splitSortsLeftVal n f)) (.fixed x₁τ x₂τ)) θ)
                    (saTransform τ).fromSA) θ)) (saTransform γ).fromSA := by
            intro sub N₁ hsub hN₁eq
            refine isoProj_psubst_of_isTuple (fun k ↦ ?_) (isTupleExpr_saTransform γ).2
            rw [hsub]; match k with
            | 0 => rw [isoProj_pair, hR]; simp [θ₀]
            | 1 => exact hN₁eq
            | k + 2 => simp [θ₀]
          rw [hFrom, isoProj_pair]
          exact congrArg₂ IsoTree.pair (h1 (by rintro (_ | _) <;> rfl))
            (h2 (by rintro (_ | _ | _) <;> rfl) (h1 (by rintro (_ | _) <;> rfl)))
        have htr_fst : ∀ (f : ZFSet.{u}) {sub : ℕ → Expr},
            (∀ k, sub k = match k with
              | 0 => splitSortsLeft n (.var 0) | k + 1 => .var (k + 1)) →
            evalTransport (IsoEnv.cons (IsoTree.ofSetPow (n + m + 1)
                (concatSortsVal n A₁τ A₁γ) (concatSortsVal n A₂τ A₂γ) f) θ)
              (psubst sub (saTransform τ).sig) x₁τ =
            evalTransport (IsoEnv.cons (IsoTree.ofSetPow n A₁τ A₂τ (splitSortsLeftVal n f)) θ)
              (saTransform τ).sig x₁τ := by
          intro f sub hsub
          obtain ⟨hC1v, hC2v⟩ := isoTree_ofSetPow_vals θ.env₁ (n + m + 1) (f := f) hCat1
            (by rwa [eval_setPow_eq _ θ.env₂])
          obtain ⟨hT1v, hT2v⟩ := isoTree_ofSetPow_vals θ.env₁ n (f := splitSortsLeftVal n f) hA1τ
            (by rwa [eval_setPow_eq _ θ.env₂])
          refine evalTransport_psubst_of_isTuple_eq (saTransform τ).sig x₁τ
            (fun k ↦ by
              rw [hsub]; cases k with
              | zero => exact isTupleExpr_splitSortsLeft _ trivial
              | succ _ => trivial) ?_ ?_ ?_
          · funext k; rw [hsub]; cases k with
            | zero =>
              dsimp only; rw [evalElem_splitSortsLeft]
              simp only [IsoEnv.env₁_cons, Env.cons_zero, evalElem_eq_toElem, eval_var,
                SemVal.toElem_elem, hC1v, hT1v, hSpL1]
            | succ k => simp [IsoEnv.env₁_cons]
          · funext k; rw [hsub]; cases k with
            | zero =>
              dsimp only; rw [evalElem_splitSortsLeft]
              simp only [IsoEnv.env₂_cons, Env.cons_zero, evalElem_eq_toElem, eval_var,
                SemVal.toElem_elem, hC2v, hT2v, hSpL2]
            | succ k => simp [IsoEnv.env₂_cons]
          · intro k; rw [hsub]; cases k with
            | zero =>
              have := isoProj_splitSortsLeft_ofSetPow (IsoEnv.cons (IsoTree.ofSetPow (n + m + 1)
                (concatSortsVal n A₁τ A₁γ) (concatSortsVal n A₂τ A₂γ) f) θ) n m (.var 0)
                (concatSortsVal n A₁τ A₁γ) (concatSortsVal n A₂τ A₂γ) f rfl
              rwa [hSpL1, hSpL2] at this
            | succ k => simp
        have htr_snd : ∀ (f : ZFSet.{u}) {sub sub0 : ℕ → Expr},
            (∀ k, sub k = match k with
              | 0 => splitSortsRight n (.var 1)
              | 1 => psubst sub0 (saTransform τ).fromSA
              | k + 2 => .var (k + 2)) →
            (∀ k, sub0 k = match k with
              | 0 => .pair (splitSortsLeft n (.var 1)) (.var 0) | k + 1 => .var (k + 2)) →
            let fτ := splitSortsLeftVal n f
            let fγ := splitSortsRightVal n f
            let t₁ := isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow n A₁τ A₂τ fτ)
              (.fixed x₁τ x₂τ)) θ) (saTransform τ).fromSA
            t₁.val₁ = a₁ → t₁.val₂ = b₁ →
            evalTransport (IsoEnv.cons (.fixed x₁τ x₂τ)
                (IsoEnv.cons (IsoTree.ofSetPow (n + m + 1)
                  (concatSortsVal n A₁τ A₁γ) (concatSortsVal n A₂τ A₂γ) f) θ))
              (psubst sub (saTransform γ).sig) x₁γ =
            evalTransport (IsoEnv.cons (IsoTree.ofSetPow m A₁γ A₂γ fγ) (IsoEnv.cons t₁ θ))
              (saTransform γ).sig x₁γ := by
          intro f sub sub0 hsub hsub0 fτ fγ t₁ hv1 hv2
          let θ₁ := IsoEnv.cons (.fixed x₁τ x₂τ) (IsoEnv.cons (IsoTree.ofSetPow (n + m + 1)
            (concatSortsVal n A₁τ A₁γ) (concatSortsVal n A₂τ A₂γ) f) θ)
          obtain ⟨hC1v, hC2v⟩ := isoTree_ofSetPow_vals θ.env₁ (n + m + 1) (f := f) hCat1
            (by rwa [eval_setPow_eq _ θ.env₂])
          obtain ⟨hG1v, hG2v⟩ := isoTree_ofSetPow_vals θ.env₁ m (f := fγ) hA1γ
            (by rwa [eval_setPow_eq _ θ.env₂])
          have hL1 : isoProj θ₁ (splitSortsLeft n (.var 1)) = IsoTree.ofSetPow n A₁τ A₂τ fτ := by
            have := isoProj_splitSortsLeft_ofSetPow θ₁ n m (.var 1)
              (concatSortsVal n A₁τ A₁γ) (concatSortsVal n A₂τ A₂γ) f rfl
            rwa [hSpL1, hSpL2] at this
          have hR1 : isoProj θ₁ (splitSortsRight n (.var 1)) = IsoTree.ofSetPow m A₁γ A₂γ fγ := by
            have := isoProj_splitSortsRight_ofSetPow θ₁ n m (.var 1)
              (concatSortsVal n A₁τ A₁γ) (concatSortsVal n A₂τ A₂γ) f rfl
            rwa [hSpR1, hSpR2] at this
          have hxw_tup : IsTupleExpr (psubst sub0 (saTransform τ).fromSA) :=
            isTupleExpr_psubst (fun k ↦ by
              rw [hsub0]; cases k with
              | zero => exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
              | succ _ => trivial) (isTupleExpr_saTransform τ).2
          have hxw_ev : ∀ (ρ : Env.{u}) (C x : ZFSet.{u}),
              evalElem (Env.cons x (Env.cons C ρ)) (psubst sub0 (saTransform τ).fromSA) =
              evalElem (Env.cons (valPair (splitSortsLeftVal n C) x) ρ)
                (saTransform τ).fromSA := by
            intro ρ C x
            rw [evalElem_psubst_of_isTuple (fun k ↦ by
              rw [hsub0]; cases k with
              | zero => exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
              | succ _ => trivial)]
            congr 1; funext k; rw [hsub0]; cases k with
            | zero =>
              dsimp only; rw [evalElem_pair_eq', evalElem_splitSortsLeft]
              simp only [evalElem_eq_toElem, eval_var, SemVal.toElem_elem, Env.cons_zero,
                Env.cons_succ]
            | succ k => simp
          refine evalTransport_psubst_of_isTuple_eq (saTransform γ).sig x₁γ
            (fun k ↦ by
              rw [hsub]; match k with
              | 0 => exact isTupleExpr_splitSortsRight _ trivial
              | 1 => exact hxw_tup
              | k + 2 => trivial) ?_ ?_ ?_
          · funext k; rw [hsub]; match k with
            | 0 =>
              dsimp only; rw [evalElem_splitSortsRight]
              simp only [IsoEnv.env₁_cons, Env.cons_zero, Env.cons_succ, evalElem_eq_toElem,
                eval_var, SemVal.toElem_elem, hC1v, hG1v, hSpR1]
            | 1 =>
              dsimp only
              simp only [IsoEnv.env₁_cons, Env.cons_succ, Env.cons_zero, hv1, isoTree_val₁_fixed,
                hC1v, hxw_ev, hSpL1]
              rw [← hp1τ_pair]; exact hEqτ1.2.symm
            | k + 2 => simp [IsoEnv.env₁_cons]
          · funext k; rw [hsub]; match k with
            | 0 =>
              dsimp only; rw [evalElem_splitSortsRight]
              simp only [IsoEnv.env₂_cons, Env.cons_zero, Env.cons_succ, evalElem_eq_toElem,
                eval_var, SemVal.toElem_elem, hC2v, hG2v, hSpR2]
            | 1 =>
              dsimp only
              simp only [IsoEnv.env₂_cons, Env.cons_succ, Env.cons_zero, hv2, isoTree_val₂_fixed,
                hC2v, hxw_ev, hSpL2]
              rw [← hp2τ_pair]; exact hEqτ2.2.symm
            | k + 2 => simp [IsoEnv.env₂_cons]
          · intro k; rw [hsub]; match k with
            | 0 => exact hR1
            | 1 =>
              refine isoProj_psubst_of_isTuple (fun j ↦ ?_) (isTupleExpr_saTransform τ).2
              rw [hsub0]; cases j with
              | zero => rw [isoProj_pair, hL1]; simp
              | succ j => simp
            | k + 2 => simp
        dsimp only
        rw [hp1, hp2, fstVal_valPair, sndVal_valPair, fstVal_valPair, sndVal_valPair]
        constructor
        · intro t ht hv1 hv2
          rw [typeIso_sigma_of_isClassShape (by simp [hτ])] at ht
          obtain ⟨t₁, t₂, rfl, ht₁, ht₂⟩ := ht
          simp only [isoTree_val₁_pair, isoTree_val₂_pair, valPair_inj] at hv1 hv2
          obtain ⟨h1v1, h2v1⟩ := hv1; obtain ⟨h1v2, h2v2⟩ := hv2
          obtain ⟨fτ, hfτ, htr1, hfrom1⟩ :=
            (isoTree_sa_correspondence τ hτ θ a₁ b₁ ha₁ hb₁).1 t₁ ht₁ h1v1 h1v2
          have hγc := (isoTree_sa_correspondence γ hγ (IsoEnv.cons t₁ θ) a₂ b₂
            (by simpa [h1v1] using ha₂) (by simpa [h1v2] using hb₂)).1 t₂ ht₂ h2v1 h2v2
          obtain ⟨fγ, hfγ, htr2, hfrom2⟩ := hγc
          simp only [IsoEnv.env₁_cons, IsoEnv.env₂_cons, h1v1, h1v2] at hfγ htr2 hfrom2
          obtain ⟨hf, hfL, hfR⟩ := concatSortsVal_mem_idSetPowSem n m hfτ hfγ
          have hsorts : (saTransform (.sigma τ γ)).sorts = n + m + 1 := by
            simp [hτ, hγ, n, m]
          refine ⟨concatSortsVal n fτ fγ, by rwa [hsorts], ?_, ?_⟩
          · rw [hsorts, hSig, evalTransport_sigma _ rfl, fstVal_valPair, sndVal_valPair,
              evalTransport_sub, htr_fst _ (by rintro (_ | _) <;> rfl), hfL, htr1,
              htr_snd (concatSortsVal n fτ fγ)
                (by rintro (_ | _ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
                (by rw [hfL, hfrom1]; exact h1v1) (by rw [hfL, hfrom1]; exact h1v2),
              hfL, hfR, hfrom1, htr2]
          · rw [hsorts, hN12 (concatSortsVal n fτ fγ), hfL, hfR]
            have hf1' : isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow n A₁τ A₂τ fτ)
                (.fixed x₁τ x₂τ)) θ) (saTransform τ).fromSA = t₁ := hfrom1
            rw [hf1']; exact congrArg (IsoTree.pair t₁) hfrom2
        · intro f hf htr
          have hsorts : (saTransform (.sigma τ γ)).sorts = n + m + 1 := by
            simp [hτ, hγ, n, m]
          rw [hsorts] at hf htr
          obtain ⟨hfL, hfR, _⟩ := splitSortsVal_mem_idSetPowSem n m hf
          rw [hSpL1, hSpL2] at hfL; rw [hSpR1, hSpR2] at hfR
          rw [hSig, evalTransport_sigma _ rfl, fstVal_valPair, sndVal_valPair, evalTransport_sub,
            htr_fst _ (by rintro (_ | _) <;> rfl), valPair_inj] at htr
          obtain ⟨ht₁, h1v1, h1v2⟩ :=
            (isoTree_sa_correspondence τ hτ θ a₁ b₁ ha₁ hb₁).2 _ hfL htr.1
          let t₁ := isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow n A₁τ A₂τ
            (splitSortsLeftVal n f)) (.fixed x₁τ x₂τ)) θ) (saTransform τ).fromSA
          have h1v1' : t₁.val₁ = a₁ := h1v1
          have h1v2' : t₁.val₂ = b₁ := h1v2
          have htr2 := htr.2
          rw [htr.1, htr_snd f (by rintro (_ | _ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
            h1v1' h1v2'] at htr2
          have hγb := (isoTree_sa_correspondence γ hγ (IsoEnv.cons t₁ θ) a₂ b₂
            (by rw [IsoEnv.env₁_cons, h1v1']; exact ha₂)
            (by rw [IsoEnv.env₂_cons, h1v2']; exact hb₂)).2 _
            (by simpa [h1v1', h1v2'] using hfR) (by simpa [h1v1', h1v2'] using htr2)
          simp only [IsoEnv.env₁_cons, IsoEnv.env₂_cons, h1v1', h1v2'] at hγb
          obtain ⟨ht₂, h2v1, h2v2⟩ := hγb
          rw [hsorts, hN12 f]
          refine ⟨(typeIso_sigma_of_isClassShape (by simp [hτ])).mpr ⟨t₁, _, rfl, ht₁, ht₂⟩, ?_, ?_⟩
          · simpa using ⟨h1v1', h2v1⟩
          · simpa using ⟨h1v2', h2v2⟩
  | .var _, h, _, _, _, _, _ | .boolType, h, _, _, _, _, _ | .boolLit _, h, _, _, _, _, _
  | .pair _ _, h, _, _, _, _, _ | .fst _, h, _, _, _, _, _ | .snd _, h, _, _, _, _, _
  | .pi _ _, h, _, _, _, _, _ | .lam _ _, h, _, _, _, _, _ | .app _ _, h, _, _, _, _, _
  | .eq _ _, h, _, _, _, _, _ | .isoEq _ _ _, h, _, _, _, _, _ | .forallE _ _, h, _, _, _, _, _
  | .existsE _ _, h, _, _, _, _, _ | .notE _, h, _, _, _, _, _ | .orE _ _, h, _, _, _, _, _
  | .andE _ _, h, _, _, _, _, _ | .impE _ _, h, _, _, _, _, _ | .iffE _ _, h, _, _, _, _, _
  | .theE _ _, h, _, _, _, _, _ => Bool.noConfusion h

/-- Exact semantic characterization of `.isoEq σ n m`: under any environment `ρ` where `n, m ∈ σ`,
`eval ρ (.isoEq σ n m) = valBool true` iff there exists an `IsoTree` `t` with
`TypeIso (IsoEnv.ofEnv ρ) σ t`, `t.val₁ = evalElem ρ n`, and `t.val₂ = evalElem ρ m`. -/
theorem eval_isoEq_eq_true_iff_exists_typeIso {σ n m : Expr} {ρ : Env.{u}}
    (hc : isClassShape σ = true)
    (hn : bttMem (evalElem ρ n) (eval ρ σ))
    (hm : bttMem (evalElem ρ m) (eval ρ σ)) :
    eval ρ (.isoEq σ n m) = .elem (valBool true) ↔
      ∃ t : IsoTree.{u}, TypeIso (IsoEnv.ofEnv ρ) σ t ∧
        t.val₁ = evalElem ρ n ∧ t.val₂ = evalElem ρ m := by
  rw [eval_isoEq, SemVal.elem.injEq, valProp_eq_true]
  obtain ⟨hFwd, hBwd⟩ := isoTree_sa_correspondence σ hc (IsoEnv.ofEnv ρ)
    (evalElem ρ n) (evalElem ρ m) hn hm
  constructor
  · rintro ⟨f, hf, htr⟩
    obtain ⟨ht, hv1, hv2⟩ := hBwd f hf htr
    exact ⟨_, ht, hv1, hv2⟩
  · rintro ⟨t, ht, hv1, hv2⟩
    obtain ⟨f, hf, htr, _⟩ := hFwd t ht hv1 hv2
    exact ⟨f, hf, htr⟩

end SACorrespondence

end

end Papers.arxiv_2104_08958
