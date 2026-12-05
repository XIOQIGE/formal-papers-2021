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

public import Papers.arxiv_2104_08958.MultiSubst

/-!
# Well-Formed Signature-Axiom Transform Semantics

Defines the guarded signature-axiom normal-form transformation `saTransformWF` (refining the
subclass step at `main.tex:647` by folding the inner axiom into the signature set expression so
that the axiom formula stays unconditionally well-formed under non-short-circuiting conjunction),
establishes typing for sort-tuple operations (`setPow`, `splitSortsLeft`, `splitSortsRight`,
`concatSorts`), and proves full semantic equivalence between `saTransformWF` and `saTransform`.
-/

namespace Papers.arxiv_2104_08958

public section

universe u

section Lemma1SignatureAxiom

/-- Reassembling `ρ 0` and `ρ.tail` recovers `ρ`. -/
@[simp] theorem Env.cons_self_tail (ρ : Env.{u}) : Env.cons (ρ 0) ρ.tail = ρ :=
  funext fun k ↦ by cases k <;> rfl

/-- Any well-formed type with `isClassShape = true` is a class. -/
theorem isClass_of_isType_shape {Γ : Ctx} {σ : Expr}
    (h : IsType.{u} Γ σ) (hc : isClassShape σ = true) : IsClass.{u} Γ σ := by
  rcases h with hs | hcl
  · exact ⟨hs.1, hs.2.1, hc⟩
  · exact hcl

/-- Any well-formed type with `isClassShape = false` is a set (`HasType Γ σ .setType`). -/
theorem hasType_setType_of_isType_shape {Γ : Ctx} {σ : Expr}
    (h : IsType.{u} Γ σ) (hnc : isClassShape σ = false) : HasType.{u} Γ σ .setType := by
  rcases h with hs | hcl
  · exact hs
  · rw [hcl.2.2] at hnc; exact Bool.noConfusion hnc

/-- `isClassShape (setPow n) = true`. -/
@[simp] theorem isClassShape_setPow : ∀ n : ℕ, isClassShape (setPow n) = true
  | 0 => rfl
  | _ + 1 => rfl

/-- `shift d c (setPow n) = setPow n`. -/
@[simp] theorem shift_setPow (d c : ℕ) : ∀ n : ℕ, shift d c (setPow n) = setPow n
  | 0 => rfl
  | n + 1 => by
      simp only [setPow, prodE, shift, shift_setPow 1 0 n, shift_setPow d (c + 1) n]

/-- `psubst θ (setPow n) = setPow n`. -/
@[simp] theorem psubst_setPow (θ : ℕ → Expr) : ∀ n : ℕ, psubst θ (setPow n) = setPow n
  | 0 => rfl
  | n + 1 => by
      simp only [setPow, prodE, psubst, shift_setPow 1 0 n, psubst_setPow (liftSub θ) n]

/-- Well-formedness of `setPow n = Set^(n+1)` as a class in any well-formed context. -/
theorem isClass_setPow {Γ : Ctx} (hΓ : WfCtx.{u} Γ) : ∀ n : ℕ, IsClass.{u} Γ (setPow n)
  | 0 => isClass_setType hΓ
  | n + 1 => by
      simp only [setPow, prodE, shift_setPow]
      exact isClass_sigma (Or.inr (isClass_setType hΓ))
        (Or.inr (isClass_setPow (wfCtx_cons_decl (Or.inr (isClass_setType hΓ))) n)) rfl

/-- `psubst` commutes with `splitSortsLeft`. -/
theorem psubst_splitSortsLeft (θ : ℕ → Expr) : ∀ (n : ℕ) (e : Expr),
    psubst θ (splitSortsLeft n e) = splitSortsLeft n (psubst θ e)
  | 0, _ => rfl
  | n + 1, e => by simp [splitSortsLeft, psubst, psubst_splitSortsLeft θ n (.snd e)]

/-- `psubst` commutes with `splitSortsRight`. -/
theorem psubst_splitSortsRight (θ : ℕ → Expr) : ∀ (n : ℕ) (e : Expr),
    psubst θ (splitSortsRight n e) = splitSortsRight n (psubst θ e)
  | 0, _ => rfl
  | n + 1, e => psubst_splitSortsRight θ n (.snd e)

/-- `shift` commutes with `splitSortsLeft`. -/
theorem shift_splitSortsLeft (d c : ℕ) : ∀ (n : ℕ) (e : Expr),
    shift d c (splitSortsLeft n e) = splitSortsLeft n (shift d c e)
  | 0, _ => rfl
  | n + 1, e => by simp [splitSortsLeft, shift, shift_splitSortsLeft d c n (.snd e)]

/-- `shift` commutes with `splitSortsRight`. -/
theorem shift_splitSortsRight (d c : ℕ) : ∀ (n : ℕ) (e : Expr),
    shift d c (splitSortsRight n e) = splitSortsRight n (shift d c e)
  | 0, _ => rfl
  | n + 1, e => shift_splitSortsRight d c n (.snd e)

/-- `setPow (n + 1)` simplifies to `.sigma .setType (setPow n)`. -/
theorem setPow_succ (n : ℕ) : setPow (n + 1) = .sigma .setType (setPow n) := by
  simp [shift_setPow]

/-- Typing of `splitSortsLeft n e` on `setPow (n + m + 1)`. -/
theorem hasType_splitSortsLeft {Γ : Ctx} : ∀ (n m : ℕ) {e : Expr},
    HasType.{u} Γ e (setPow (n + m + 1)) → HasType.{u} Γ (splitSortsLeft n e) (setPow n)
  | 0, m, e, he => by
    have hS := isClass_setType he.1
    have hR := isClass_setPow (wfCtx_cons_decl (Or.inr hS)) m
    rw [Nat.zero_add, setPow_succ] at he
    exact hasType_fst (Or.inr hS) (Or.inr hR) he
  | n + 1, m, e, he => by
    have hS := isClass_setType he.1
    have hR := isClass_setPow (wfCtx_cons_decl (Or.inr hS)) (n + m + 1)
    have he' : HasType.{u} Γ e (.sigma .setType (setPow (n + m + 1))) := by
      simpa only [Nat.succ_add, setPow_succ] using he
    have hf : HasType.{u} Γ (.fst e) .setType := hasType_fst (Or.inr hS) (Or.inr hR) he'
    have hs : HasType.{u} Γ (.snd e) (setPow (n + m + 1)) := by
      simpa only [subst0_eq_psubst, psubst_setPow] using hasType_snd (Or.inr hS) (Or.inr hR) he'
    have ih := hasType_splitSortsLeft n m hs
    have hPn := isClass_setPow (wfCtx_cons_decl (Or.inr hS)) n
    change HasType.{u} Γ (.pair (.fst e) (splitSortsLeft n (.snd e))) (setPow (n + 1))
    rw [setPow_succ]
    exact hasType_pair (Or.inr hS) (Or.inr hPn) hf
      (by simpa only [subst0_eq_psubst, psubst_setPow] using ih)

/-- Typing of `splitSortsRight n e` on `setPow (n + m + 1)`. -/
theorem hasType_splitSortsRight {Γ : Ctx} : ∀ (n m : ℕ) {e : Expr},
    HasType.{u} Γ e (setPow (n + m + 1)) → HasType.{u} Γ (splitSortsRight n e) (setPow m)
  | 0, m, e, he => by
    have hS := isClass_setType he.1
    have hR := isClass_setPow (wfCtx_cons_decl (Or.inr hS)) m
    have hs := hasType_snd (Or.inr hS) (Or.inr hR)
      (by simpa only [Nat.zero_add, setPow_succ] using he)
    change HasType.{u} Γ (.snd e) (setPow m)
    simpa only [subst0_eq_psubst, psubst_setPow] using hs
  | n + 1, m, e, he => by
    have hS := isClass_setType he.1
    have hR := isClass_setPow (wfCtx_cons_decl (Or.inr hS)) (n + m + 1)
    have he' : HasType.{u} Γ e (.sigma .setType (setPow (n + m + 1))) := by
      simpa only [Nat.succ_add, setPow_succ] using he
    have hs : HasType.{u} Γ (.snd e) (setPow (n + m + 1)) := by
      simpa only [subst0_eq_psubst, psubst_setPow] using hasType_snd (Or.inr hS) (Or.inr hR) he'
    exact hasType_splitSortsRight n m hs

/-- Typing of `concatSorts n a b` into `setPow (n + m + 1)`. -/
theorem hasType_concatSorts {Γ : Ctx} : ∀ (n m : ℕ) {a b : Expr},
    HasType.{u} Γ a (setPow n) → HasType.{u} Γ b (setPow m) →
    HasType.{u} Γ (concatSorts n a b) (setPow (n + m + 1))
  | 0, m, a, b, ha, hb => by
    have hS := isClass_setType ha.1
    have hPm := isClass_setPow (wfCtx_cons_decl (Or.inr hS)) m
    change HasType.{u} Γ (.pair a b) (setPow (0 + m + 1))
    rw [Nat.zero_add, setPow_succ]
    exact hasType_pair (Or.inr hS) (Or.inr hPm) ha
      (by simpa only [subst0_eq_psubst, psubst_setPow] using hb)
  | n + 1, m, a, b, ha, hb => by
    have hS := isClass_setType ha.1
    have hPn := isClass_setPow (wfCtx_cons_decl (Or.inr hS)) n
    have ha' : HasType.{u} Γ a (.sigma .setType (setPow n)) := by
      simpa only [setPow_succ] using ha
    have hf : HasType.{u} Γ (.fst a) .setType := hasType_fst (Or.inr hS) (Or.inr hPn) ha'
    have hs : HasType.{u} Γ (.snd a) (setPow n) := by
      simpa only [subst0_eq_psubst, psubst_setPow] using hasType_snd (Or.inr hS) (Or.inr hPn) ha'
    have ih := hasType_concatSorts n m hs hb
    have hPnm := isClass_setPow (wfCtx_cons_decl (Or.inr hS)) (n + m + 1)
    change HasType.{u} Γ (.pair (.fst a) (concatSorts n (.snd a) b)) (setPow (n + 1 + m + 1))
    rw [Nat.succ_add, setPow_succ]
    exact hasType_pair (Or.inr hS) (Or.inr hPnm) hf
      (by simpa only [subst0_eq_psubst, psubst_setPow] using ih)

/-- Well-formed signature-axiom transformation (`main.tex:634-685`), refining the subclass case
(`main.tex:647`) by guarding the signature with the inner axiom (`S_{x : s[α]} Ψ[α, x]`) so that
`Φ[SA_τ⁻¹[pair(α, x)]]` is well-formed under BTT's non-short-circuiting conjunction rule even when
`Φ` contains definite descriptions (`The`) relying on `Ψ`. -/
@[expose, simp] def saTransformWF : Expr → SATransform
  | .setType =>
    { sorts := 0
      sig := .boolType
      ax := .var 0
      toSA := .pair (.var 0) (.boolLit true)
      fromSA := .fst (.var 0) }
  | .sub τ φ =>
    let T := saTransformWF τ
    let xτ := psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) T.fromSA
    let φ' := psubst (fun | 0 => xτ | k + 1 => .var (k + 2)) φ
    { sorts := T.sorts
      sig := .sub T.sig T.ax
      ax := φ'
      toSA := T.toSA
      fromSA := T.fromSA }
  | .sigma τ γ =>
    match isClassShape τ, isClassShape γ with
    | true, false =>
      let T := saTransformWF τ
      let xτ := psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) T.fromSA
      let γ' := psubst (fun | 0 => xτ | k + 1 => .var (k + 2)) γ
      let ax' := psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2)) T.ax
      let W := psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA
      let N₁ := psubst (fun
        | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0)))
        | k + 1 => .var (k + 1)) T.fromSA
      { sorts := T.sorts
        sig := .sigma (.sub T.sig T.ax) γ'
        ax := ax'
        toSA := .pair (.fst W) (.pair (.snd W) (.snd (.var 0)))
        fromSA := .pair N₁ (.snd (.snd (.var 0))) }
    | false, true =>
      let G := saTransformWF γ
      let sig' := .sigma (shift 1 0 τ) (swap01 G.sig)
      let ax' := psubst (fun
        | 0 => .snd (.var 0)
        | 1 => .var 1
        | 2 => .fst (.var 0)
        | k + 3 => .var (k + 2)) G.ax
      let W := psubst (fun
        | 0 => .snd (.var 0)
        | 1 => .fst (.var 0)
        | k + 2 => .var (k + 1)) G.toSA
      let M := psubst (fun
        | 0 => .pair (.fst (.var 0)) (.snd (.snd (.var 0)))
        | 1 => .fst (.snd (.var 0))
        | k + 2 => .var (k + 1)) G.fromSA
      { sorts := G.sorts
        sig := sig'
        ax := ax'
        toSA := .pair (.fst W) (.pair (.fst (.var 0)) (.snd W))
        fromSA := .pair (.fst (.snd (.var 0))) M }
    | true, true =>
      let T := saTransformWF τ
      let G := saTransformWF γ
      let n := T.sorts
      let α₀ := splitSortsLeft n (.var 0)
      let α₁ := splitSortsLeft n (.var 1)
      let β₁ := splitSortsRight n (.var 1)
      let s₁' := psubst (fun | 0 => α₀ | k + 1 => .var (k + 1)) T.sig
      let Φ₁' := psubst (fun | 0 => .var 0 | 1 => α₁ | k + 2 => .var (k + 2)) T.ax
      let xw := psubst (fun | 0 => .pair α₁ (.var 0) | k + 1 => .var (k + 2)) T.fromSA
      let s₂' := psubst (fun | 0 => β₁ | 1 => xw | k + 2 => .var (k + 2)) G.sig
      let xz := psubst (fun | 0 => .pair α₁ (.fst (.var 0)) | k + 1 => .var (k + 2)) T.fromSA
      let Φ₁z := psubst (fun | 0 => .fst (.var 0) | 1 => α₁ | k + 2 => .var (k + 2)) T.ax
      let Ψ₂z := psubst (fun
        | 0 => .snd (.var 0)
        | 1 => β₁
        | 2 => xz
        | k + 3 => .var (k + 2)) G.ax
      let W₁ := psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA
      let W₂ := psubst (fun
        | 0 => .snd (.var 0)
        | 1 => .fst (.var 0)
        | k + 2 => .var (k + 1)) G.toSA
      let αS := splitSortsLeft n (.fst (.var 0))
      let βS := splitSortsRight n (.fst (.var 0))
      let N₁ := psubst (fun
        | 0 => .pair αS (.fst (.snd (.var 0)))
        | k + 1 => .var (k + 1)) T.fromSA
      let N₂ := psubst (fun
        | 0 => .pair βS (.snd (.snd (.var 0)))
        | 1 => N₁
        | k + 2 => .var (k + 1)) G.fromSA
      { sorts := n + G.sorts + 1
        sig := .sigma (.sub s₁' Φ₁') s₂'
        ax := .andE Φ₁z Ψ₂z
        toSA := .pair (concatSorts n (.fst W₁) (.fst W₂)) (.pair (.snd W₁) (.snd W₂))
        fromSA := .pair N₁ N₂ }
    | false, false =>
      { sorts := 0
        sig := .boolType
        ax := .boolLit true
        toSA := .pair (.var 0) (.boolLit true)
        fromSA := .fst (.var 0) }
  | _ =>
    { sorts := 0
      sig := .boolType
      ax := .boolLit true
      toSA := .pair (.var 0) (.boolLit true)
      fromSA := .fst (.var 0) }

/-- Shifting a signature-axiom class `T.saClass` preserves `setPow T.sorts`. -/
theorem shift_saClass (d c : ℕ) (T : SATransform) :
    shift d c T.saClass = .sigma (setPow T.sorts) (shift d (c + 1) (.sub T.sig T.ax)) := by
  change shift d c (.sigma (setPow T.sorts) (.sub T.sig T.ax)) = _
  rw [shift_sigma, shift_setPow]

/-- Semantic evaluation of a signature-axiom class `T.saClass`. -/
theorem eval_saClass (ρ : Env.{u}) (T : SATransform) :
    eval ρ T.saClass =
      semSigma (eval ρ (setPow T.sorts)) (fun a ↦ eval (Env.cons a ρ) (.sub T.sig T.ax)) :=
  eval_sigma ρ (setPow T.sorts) (.sub T.sig T.ax)

/-- Case equation for `saTransform` on a set-class `Σ` type (`isClassShape τ = false`,
`isClassShape γ = true`). -/
theorem saTransform_sigma_false_true {τ γ : Expr}
    (hτ : isClassShape τ = false) (hγ : isClassShape γ = true) :
    saTransform (.sigma τ γ) =
      { sorts := (saTransform γ).sorts
        sig := .sigma (shift 1 0 τ) (swap01 (saTransform γ).sig)
        ax := psubst (fun
          | 0 => .snd (.var 0) | 1 => .var 1 | 2 => .fst (.var 0)
          | k + 3 => .var (k + 2)) (saTransform γ).ax
        toSA := .pair
          (.fst (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
            (saTransform γ).toSA))
          (.pair (.fst (.var 0))
            (.snd (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
              (saTransform γ).toSA)))
        fromSA := .pair (.fst (.snd (.var 0)))
          (psubst (fun
            | 0 => .pair (.fst (.var 0)) (.snd (.snd (.var 0)))
            | 1 => .fst (.snd (.var 0)) | k + 2 => .var (k + 1)) (saTransform γ).fromSA) } := by
  conv_lhs => simp [hτ, hγ]
  rfl

/-- Case equation for `saTransform` on a class-set `Σ` type (`isClassShape τ = true`,
`isClassShape γ = false`). -/
theorem saTransform_sigma_true_false {τ γ : Expr}
    (hτ : isClassShape τ = true) (hγ : isClassShape γ = false) :
    saTransform (.sigma τ γ) =
      { sorts := (saTransform τ).sorts
        sig := .sigma (.sub (saTransform τ).sig (saTransform τ).ax)
          (psubst (fun
            | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                (saTransform τ).fromSA
            | k + 1 => .var (k + 2)) γ)
        ax := psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2))
          (saTransform τ).ax
        toSA := .pair
          (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) (saTransform τ).toSA))
          (.pair
            (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) (saTransform τ).toSA))
            (.snd (.var 0)))
        fromSA := .pair
          (psubst (fun
            | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0))) | k + 1 => .var (k + 1))
            (saTransform τ).fromSA)
          (.snd (.snd (.var 0))) } := by
  conv_lhs => simp [hτ, hγ]
  rfl

/-- Case equation for `saTransform` on a class-class `Σ` type (`isClassShape τ = true`,
`isClassShape γ = true`). -/
theorem saTransform_sigma_true_true {τ γ : Expr}
    (hτ : isClassShape τ = true) (hγ : isClassShape γ = true) :
    saTransform (.sigma τ γ) =
      { sorts := (saTransform τ).sorts + (saTransform γ).sorts + 1
        sig := .sigma
          (.sub
            (psubst (fun
              | 0 => splitSortsLeft (saTransform τ).sorts (.var 0)
              | k + 1 => .var (k + 1)) (saTransform τ).sig)
            (psubst (fun
              | 0 => .var 0 | 1 => splitSortsLeft (saTransform τ).sorts (.var 1)
              | k + 2 => .var (k + 2)) (saTransform τ).ax))
          (psubst (fun
            | 0 => splitSortsRight (saTransform τ).sorts (.var 1)
            | 1 => psubst (fun
                | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.var 1)) (.var 0)
                | k + 1 => .var (k + 2)) (saTransform τ).fromSA
            | k + 2 => .var (k + 2)) (saTransform γ).sig)
        ax := .andE
          (psubst (fun
            | 0 => .fst (.var 0) | 1 => splitSortsLeft (saTransform τ).sorts (.var 1)
            | k + 2 => .var (k + 2)) (saTransform τ).ax)
          (psubst (fun
            | 0 => .snd (.var 0) | 1 => splitSortsRight (saTransform τ).sorts (.var 1)
            | 2 => psubst (fun
                | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.var 1)) (.fst (.var 0))
                | k + 1 => .var (k + 2)) (saTransform τ).fromSA
            | k + 3 => .var (k + 2)) (saTransform γ).ax)
        toSA := .pair
          (concatSorts (saTransform τ).sorts
            (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) (saTransform τ).toSA))
            (.fst (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
              (saTransform γ).toSA)))
          (.pair
            (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) (saTransform τ).toSA))
            (.snd (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
              (saTransform γ).toSA)))
        fromSA := .pair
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
            | k + 2 => .var (k + 1)) (saTransform γ).fromSA) } := by
  conv_lhs => simp [hτ, hγ]
  rfl

/-- Case equation for `saTransformWF` on a subclass `.sub τ φ`. -/
theorem saTransformWF_sub (τ φ : Expr) :
    saTransformWF (.sub τ φ) =
      { sorts := (saTransformWF τ).sorts
        sig := .sub (saTransformWF τ).sig (saTransformWF τ).ax
        ax := psubst (fun
          | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
              (saTransformWF τ).fromSA
          | k + 1 => .var (k + 2)) φ
        toSA := (saTransformWF τ).toSA
        fromSA := (saTransformWF τ).fromSA } := rfl

/-- Case equation for `saTransformWF` on a set-class `Σ` type (`isClassShape τ = false`,
`isClassShape γ = true`). -/
theorem saTransformWF_sigma_false_true {τ γ : Expr}
    (hτ : isClassShape τ = false) (hγ : isClassShape γ = true) :
    saTransformWF (.sigma τ γ) =
      { sorts := (saTransformWF γ).sorts
        sig := .sigma (shift 1 0 τ) (swap01 (saTransformWF γ).sig)
        ax := psubst (fun
          | 0 => .snd (.var 0) | 1 => .var 1 | 2 => .fst (.var 0)
          | k + 3 => .var (k + 2)) (saTransformWF γ).ax
        toSA := .pair
          (.fst (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
            (saTransformWF γ).toSA))
          (.pair (.fst (.var 0))
            (.snd (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
              (saTransformWF γ).toSA)))
        fromSA := .pair (.fst (.snd (.var 0)))
          (psubst (fun
            | 0 => .pair (.fst (.var 0)) (.snd (.snd (.var 0)))
            | 1 => .fst (.snd (.var 0)) | k + 2 => .var (k + 1)) (saTransformWF γ).fromSA) } := by
  simp [saTransformWF, hτ, hγ]

/-- Case equation for `saTransformWF` on a class-set `Σ` type (`isClassShape τ = true`,
`isClassShape γ = false`). -/
theorem saTransformWF_sigma_true_false {τ γ : Expr}
    (hτ : isClassShape τ = true) (hγ : isClassShape γ = false) :
    saTransformWF (.sigma τ γ) =
      { sorts := (saTransformWF τ).sorts
        sig := .sigma (.sub (saTransformWF τ).sig (saTransformWF τ).ax)
          (psubst (fun
            | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                (saTransformWF τ).fromSA
            | k + 1 => .var (k + 2)) γ)
        ax := psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2))
          (saTransformWF τ).ax
        toSA := .pair
          (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
            (saTransformWF τ).toSA))
          (.pair
            (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
              (saTransformWF τ).toSA))
            (.snd (.var 0)))
        fromSA := .pair
          (psubst (fun
            | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0))) | k + 1 => .var (k + 1))
            (saTransformWF τ).fromSA)
          (.snd (.snd (.var 0))) } := by
  simp [saTransformWF, hτ, hγ]

/-- Case equation for `saTransformWF` on a class-class `Σ` type (`isClassShape τ = true`,
`isClassShape γ = true`). -/
theorem saTransformWF_sigma_true_true {τ γ : Expr}
    (hτ : isClassShape τ = true) (hγ : isClassShape γ = true) :
    saTransformWF (.sigma τ γ) =
      { sorts := (saTransformWF τ).sorts + (saTransformWF γ).sorts + 1
        sig := .sigma
          (.sub
            (psubst (fun
              | 0 => splitSortsLeft (saTransformWF τ).sorts (.var 0)
              | k + 1 => .var (k + 1)) (saTransformWF τ).sig)
            (psubst (fun
              | 0 => .var 0 | 1 => splitSortsLeft (saTransformWF τ).sorts (.var 1)
              | k + 2 => .var (k + 2)) (saTransformWF τ).ax))
          (psubst (fun
            | 0 => splitSortsRight (saTransformWF τ).sorts (.var 1)
            | 1 => psubst (fun
                | 0 => .pair (splitSortsLeft (saTransformWF τ).sorts (.var 1)) (.var 0)
                | k + 1 => .var (k + 2)) (saTransformWF τ).fromSA
            | k + 2 => .var (k + 2)) (saTransformWF γ).sig)
        ax := .andE
          (psubst (fun
            | 0 => .fst (.var 0) | 1 => splitSortsLeft (saTransformWF τ).sorts (.var 1)
            | k + 2 => .var (k + 2)) (saTransformWF τ).ax)
          (psubst (fun
            | 0 => .snd (.var 0) | 1 => splitSortsRight (saTransformWF τ).sorts (.var 1)
            | 2 => psubst (fun
                | 0 => .pair (splitSortsLeft (saTransformWF τ).sorts (.var 1)) (.fst (.var 0))
                | k + 1 => .var (k + 2)) (saTransformWF τ).fromSA
            | k + 3 => .var (k + 2)) (saTransformWF γ).ax)
        toSA := .pair
          (concatSorts (saTransformWF τ).sorts
            (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
              (saTransformWF τ).toSA))
            (.fst (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
              (saTransformWF γ).toSA)))
          (.pair
            (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
              (saTransformWF τ).toSA))
            (.snd (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
              (saTransformWF γ).toSA)))
        fromSA := .pair
          (psubst (fun
            | 0 => .pair (splitSortsLeft (saTransformWF τ).sorts (.fst (.var 0)))
                (.fst (.snd (.var 0)))
            | k + 1 => .var (k + 1)) (saTransformWF τ).fromSA)
          (psubst (fun
            | 0 => .pair (splitSortsRight (saTransformWF τ).sorts (.fst (.var 0)))
                (.snd (.snd (.var 0)))
            | 1 => psubst (fun
                | 0 => .pair (splitSortsLeft (saTransformWF τ).sorts (.fst (.var 0)))
                    (.fst (.snd (.var 0)))
                | k + 1 => .var (k + 1)) (saTransformWF τ).fromSA
            | k + 2 => .var (k + 1)) (saTransformWF γ).fromSA) } := by
  simp [saTransformWF, hτ, hγ]

/-- `saTransformWF` has the exact same `sorts`, `toSA`, and `fromSA` as `saTransform`. -/
theorem saTransformWF_eq_core (σ : Expr) :
    (saTransformWF σ).sorts = (saTransform σ).sorts ∧
    (saTransformWF σ).toSA = (saTransform σ).toSA ∧
    (saTransformWF σ).fromSA = (saTransform σ).fromSA := by
  induction σ with
  | setType => simp [saTransformWF]
  | sub τ φ ih => exact ih
  | sigma τ γ ihτ ihγ =>
    obtain ⟨hsτ, htτ, hfτ⟩ := ihτ
    obtain ⟨hsγ, htγ, hfγ⟩ := ihγ
    cases hτ : isClassShape τ <;> cases hγ : isClassShape γ
    · simp [saTransformWF, hτ, hγ]
    · refine ⟨by simp [saTransformWF, hτ, hγ, hsγ],
        by rw [saTransformWF_sigma_false_true hτ hγ, saTransform_sigma_false_true hτ hγ, htγ],
        by rw [saTransformWF_sigma_false_true hτ hγ, saTransform_sigma_false_true hτ hγ, hfγ]⟩
    · refine ⟨by simp [saTransformWF, hτ, hγ, hsτ],
        by rw [saTransformWF_sigma_true_false hτ hγ, saTransform_sigma_true_false hτ hγ, htτ],
        by rw [saTransformWF_sigma_true_false hτ hγ, saTransform_sigma_true_false hτ hγ, hfτ]⟩
    · refine ⟨by simp [saTransformWF, hτ, hγ, hsτ, hsγ],
        by rw [saTransformWF_sigma_true_true hτ hγ, saTransform_sigma_true_true hτ hγ,
          hsτ, htτ, htγ],
        by rw [saTransformWF_sigma_true_true hτ hγ, saTransform_sigma_true_true hτ hγ,
          hsτ, hfτ, hfγ]⟩
  | _ => simp [saTransformWF]

/-- Every `(saTransformWF σ).fromSA` is non-class-shaped. -/
theorem isClassShape_saTransformWF_fromSA (σ : Expr) :
    isClassShape (saTransformWF σ).fromSA = false := by
  induction σ with
  | setType => rfl
  | sub τ _ ih => exact ih
  | sigma τ γ _ _ =>
    simp only [saTransformWF]
    cases isClassShape τ <;> cases isClassShape γ <;> rfl
  | var _ | boolType | boolLit _ | pair _ _ | fst _ | snd _ | pi _ _ | lam _ _ | app _ _
  | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _ | notE _ | orE _ _ | andE _ _ | impE _ _
  | iffE _ _ | theE _ _ => rfl

/-- Every `(saTransformWF σ).sig` is non-class-shaped. -/
theorem isClassShape_saTransformWF_sig (σ : Expr) :
    isClassShape (saTransformWF σ).sig = false := by
  induction σ with
  | setType => rfl
  | sub τ _ ih => exact ih
  | sigma τ γ ihτ ihγ =>
    simp only [saTransformWF]
    cases hτ : isClassShape τ <;> cases hγ : isClassShape γ
    · rfl
    · have hsw : isClassShape (swap01 (saTransformWF γ).sig) = false := by
        change isClassShape (psubst (fun | 0 => .var 1 | 1 => .var 0 | k + 2 => .var (k + 2))
          (saTransformWF γ).sig) = false
        rw [isClassShape_psubst (by rintro (_ | _ | _) <;> rfl), ihγ]
      simp [isClassShape_shift, hτ, hsw]
    · have hx : isClassShape (psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
          (saTransformWF τ).fromSA) = false := by
        rw [isClassShape_psubst (by rintro (_ | _) <;> rfl), isClassShape_saTransformWF_fromSA]
      have hγ' : isClassShape (psubst (fun
          | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
              (saTransformWF τ).fromSA
          | k + 1 => .var (k + 2)) γ) = false := by
        rw [isClassShape_psubst (fun k ↦ by cases k with | zero => exact hx | succ _ => rfl), hγ]
      simp [ihτ, hγ']
    · have hα₀ : isClassShape (splitSortsLeft (saTransformWF τ).sorts (.var 0)) = false := by
        cases (saTransformWF τ).sorts <;> rfl
      have hβ₁ : isClassShape (splitSortsRight (saTransformWF τ).sorts (.var 1)) = false := by
        have aux : ∀ n e, isClassShape e = false → isClassShape (splitSortsRight n e) = false := by
          intro n; induction n with
          | zero => intro e _; rfl
          | succ n ih => intro e _; exact ih (.snd e) rfl
        exact aux _ _ rfl
      have hxw : isClassShape (psubst (fun
          | 0 => .pair (splitSortsLeft (saTransformWF τ).sorts (.var 1)) (.var 0)
          | k + 1 => .var (k + 2)) (saTransformWF τ).fromSA) = false := by
        rw [isClassShape_psubst (by rintro (_ | _) <;> rfl), isClassShape_saTransformWF_fromSA]
      have hs₁ : isClassShape (psubst (fun
          | 0 => splitSortsLeft (saTransformWF τ).sorts (.var 0)
          | k + 1 => .var (k + 1)) (saTransformWF τ).sig) = false := by
        rw [isClassShape_psubst (fun k ↦ by cases k with | zero => exact hα₀ | succ _ => rfl), ihτ]
      have hs₂ : isClassShape (psubst (fun
          | 0 => splitSortsRight (saTransformWF τ).sorts (.var 1)
          | 1 => psubst (fun
              | 0 => .pair (splitSortsLeft (saTransformWF τ).sorts (.var 1)) (.var 0)
              | k + 1 => .var (k + 2)) (saTransformWF τ).fromSA
          | k + 2 => .var (k + 2)) (saTransformWF γ).sig) = false := by
        rw [isClassShape_psubst (fun k ↦ by
          match k with | 0 => exact hβ₁ | 1 => exact hxw | _ + 2 => rfl), ihγ]
      simp [hs₁, hs₂]
  | var _ | boolType | boolLit _ | pair _ _ | fst _ | snd _ | pi _ _ | lam _ _ | app _ _
  | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _ | notE _ | orE _ _ | andE _ _ | impE _ _
  | iffE _ _ | theE _ _ => rfl

/-- Pure projection-and-pairing expressions (no Boolean literals), for which `isoProj` matches
`evalElem` on both sides of any `IsoEnv`. -/
private def IsPureTuple : Expr → Prop
  | .var _ => True
  | .pair a b => IsPureTuple a ∧ IsPureTuple b
  | .fst a | .snd a => IsPureTuple a
  | _ => False

private lemma IsPureTuple.toTuple : ∀ {e : Expr}, IsPureTuple e → IsTupleExpr e
  | .var _, _ => trivial
  | .pair a b, ⟨h1, h2⟩ => ⟨IsPureTuple.toTuple (e := a) h1, IsPureTuple.toTuple (e := b) h2⟩
  | .fst a, h => IsPureTuple.toTuple (e := a) h
  | .snd a, h => IsPureTuple.toTuple (e := a) h
  | .setType, h | .boolType, h | .boolLit _, h | .sigma _ _, h | .pi _ _, h | .lam _ _, h
  | .app _ _, h | .sub _ _, h | .eq _ _, h | .isoEq _ _ _, h | .forallE _ _, h | .existsE _ _, h
  | .notE _, h | .orE _ _, h | .andE _ _, h | .impE _ _, h | .iffE _ _, h | .theE _ _, h =>
      False.elim h

private lemma isPureTuple_psubst {θ : ℕ → Expr} (hθ : ∀ k, IsPureTuple (θ k)) :
    ∀ {e : Expr}, IsPureTuple e → IsPureTuple (psubst θ e)
  | .var k, _ => hθ k
  | .pair a b, ⟨h1, h2⟩ =>
      ⟨isPureTuple_psubst hθ (e := a) h1, isPureTuple_psubst hθ (e := b) h2⟩
  | .fst a, h => isPureTuple_psubst hθ (e := a) h
  | .snd a, h => isPureTuple_psubst hθ (e := a) h
  | .setType, h | .boolType, h | .boolLit _, h | .sigma _ _, h | .pi _ _, h | .lam _ _, h
  | .app _ _, h | .sub _ _, h | .eq _ _, h | .isoEq _ _ _, h | .forallE _ _, h | .existsE _ _, h
  | .notE _, h | .orE _ _, h | .andE _ _, h | .impE _ _, h | .iffE _ _, h | .theE _ _, h =>
      False.elim h

private lemma isPureTuple_splitSortsLeft : ∀ (n : ℕ) {e : Expr},
    IsPureTuple e → IsPureTuple (splitSortsLeft n e)
  | 0, _, h => h
  | n + 1, _, h => ⟨h, isPureTuple_splitSortsLeft n h⟩

private lemma isPureTuple_splitSortsRight : ∀ (n : ℕ) {e : Expr},
    IsPureTuple e → IsPureTuple (splitSortsRight n e)
  | 0, _, h => h
  | n + 1, _, h => isPureTuple_splitSortsRight n h

private lemma isPureTuple_saTransform_fromSA : ∀ σ : Expr, IsPureTuple (saTransform σ).fromSA
  | .setType => trivial
  | .sub τ _ => isPureTuple_saTransform_fromSA τ
  | .sigma τ γ => by
    simp only [saTransform]
    cases isClassShape τ <;> cases isClassShape γ
    · trivial
    · exact ⟨trivial, isPureTuple_psubst (fun k ↦ by match k with | 0 | 1 | _ + 2 => trivial)
        (isPureTuple_saTransform_fromSA γ)⟩
    · exact ⟨isPureTuple_psubst (fun k ↦ by cases k <;> trivial)
        (isPureTuple_saTransform_fromSA τ), trivial⟩
    · have hN1 : IsPureTuple (psubst (fun
          | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.fst (.var 0))) (.fst (.snd (.var 0)))
          | k + 1 => .var (k + 1)) (saTransform τ).fromSA) :=
        isPureTuple_psubst (fun k ↦ by
          cases k with
          | zero => exact ⟨isPureTuple_splitSortsLeft _ trivial, trivial⟩
          | succ _ => trivial) (isPureTuple_saTransform_fromSA τ)
      refine ⟨hN1, isPureTuple_psubst (fun k ↦ by
        match k with
        | 0 => exact ⟨isPureTuple_splitSortsRight _ trivial, trivial⟩
        | 1 => exact hN1
        | _ + 2 => trivial) (isPureTuple_saTransform_fromSA γ)⟩
  | .var _ | .boolType | .boolLit _ | .pair _ _ | .fst _ | .snd _ | .pi _ _ | .lam _ _ | .app _ _
  | .eq _ _ | .isoEq _ _ _ | .forallE _ _ | .existsE _ _ | .notE _ | .orE _ _ | .andE _ _
  | .impE _ _ | .iffE _ _ | .theE _ _ => trivial

private lemma isoTree_fst_val₁ (t : IsoTree.{u}) : t.fst.val₁ = fstVal t.val₁ := by
  cases t <;> simp [fstVal_valPair]

private lemma isoTree_fst_val₂ (t : IsoTree.{u}) : t.fst.val₂ = fstVal t.val₂ := by
  cases t <;> simp [fstVal_valPair]

private lemma isoTree_snd_val₁ (t : IsoTree.{u}) : t.snd.val₁ = sndVal t.val₁ := by
  cases t <;> simp [sndVal_valPair]

private lemma isoTree_snd_val₂ (t : IsoTree.{u}) : t.snd.val₂ = sndVal t.val₂ := by
  cases t <;> simp [sndVal_valPair]

private lemma isoProj_val₁_of_pure (θ : IsoEnv.{u}) : ∀ {e : Expr},
    IsPureTuple e → (isoProj θ e).val₁ = evalElem θ.env₁ e
  | .var _, _ => by simp [isoProj, evalElem, eval_var, IsoEnv.env₁]
  | .pair a b, ⟨h1, h2⟩ => by
      simp [isoProj, evalElem, eval_pair, SemVal.toElem_elem,
        isoProj_val₁_of_pure θ (e := a) h1, isoProj_val₁_of_pure θ (e := b) h2]
  | .fst a, h => by
      simp only [isoProj, isoTree_fst_val₁, evalElem, eval_fst, SemVal.toElem_elem]
      exact congrArg fstVal (isoProj_val₁_of_pure θ (e := a) h)
  | .snd a, h => by
      simp only [isoProj, isoTree_snd_val₁, evalElem, eval_snd, SemVal.toElem_elem]
      exact congrArg sndVal (isoProj_val₁_of_pure θ (e := a) h)

private lemma isoProj_val₂_of_pure (θ : IsoEnv.{u}) : ∀ {e : Expr},
    IsPureTuple e → (isoProj θ e).val₂ = evalElem θ.env₂ e
  | .var _, _ => by simp [isoProj, evalElem, eval_var, IsoEnv.env₂]
  | .pair a b, ⟨h1, h2⟩ => by
      simp [isoProj, evalElem, eval_pair, SemVal.toElem_elem,
        isoProj_val₂_of_pure θ (e := a) h1, isoProj_val₂_of_pure θ (e := b) h2]
  | .fst a, h => by
      simp only [isoProj, isoTree_fst_val₂, evalElem, eval_fst, SemVal.toElem_elem]
      exact congrArg fstVal (isoProj_val₂_of_pure θ (e := a) h)
  | .snd a, h => by
      simp only [isoProj, isoTree_snd_val₂, evalElem, eval_snd, SemVal.toElem_elem]
      exact congrArg sndVal (isoProj_val₂_of_pure θ (e := a) h)

private lemma evalTransport_psubst_of_pure {σ : ℕ → Expr} (θ : IsoEnv.{u}) (s : Expr)
    (y : ZFSet.{u}) (hσ : ∀ k, IsPureTuple (σ k)) :
    evalTransport θ (psubst σ s) y = evalTransport (fun k ↦ isoProj θ (σ k)) s y :=
  evalTransport_psubst_of_isTuple_eq s y (fun k ↦ (hσ k).toTuple)
    (funext fun k ↦ isoProj_val₁_of_pure θ (hσ k))
    (funext fun k ↦ isoProj_val₂_of_pure θ (hσ k))
    (fun _ ↦ rfl)

/-- `saTransformWF` and `saTransform` have identical `bttMem` on `.sub T.sig T.ax` and identical
`evalTransport` on `T.sig`. -/
theorem saTransformWF_sem_equiv (σ : Expr) :
    (∀ (ρ : Env.{u}) (v : ZFSet.{u}),
      bttMem v (eval ρ (.sub (saTransformWF σ).sig (saTransformWF σ).ax)) ↔
      bttMem v (eval ρ (.sub (saTransform σ).sig (saTransform σ).ax))) ∧
    (∀ (θ : IsoEnv.{u}) (v : ZFSet.{u}),
      evalTransport θ (saTransformWF σ).sig v = evalTransport θ (saTransform σ).sig v) := by
  induction σ with
  | setType => exact ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
  | sub τ φ ih =>
    obtain ⟨ihMem, ihTr⟩ := ih
    have hfr := (saTransformWF_eq_core τ).2.2
    constructor
    · intro ρ v
      have hm := ihMem ρ v
      simp only [eval_sub, bttMem_semSub] at hm
      have hl : (saTransformWF (.sub τ φ)).sig = .sub (saTransformWF τ).sig (saTransformWF τ).ax ∧
          (saTransformWF (.sub τ φ)).ax =
            psubst (fun
              | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                  (saTransformWF τ).fromSA
              | k + 1 => .var (k + 2)) φ := ⟨rfl, rfl⟩
      have hr : (saTransform (.sub τ φ)).sig = (saTransform τ).sig ∧
          (saTransform (.sub τ φ)).ax =
            .andE (saTransform τ).ax (psubst (fun
              | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                  (saTransform τ).fromSA
              | k + 1 => .var (k + 2)) φ) := ⟨rfl, rfl⟩
      rw [hl.1, hl.2, hr.1, hr.2, hfr]
      simp only [eval_sub, bttMem_semSub, eval_andE, SemVal.elem.injEq, valProp_eq_true]
      tauto
    · intro θ v
      have hl : (saTransformWF (.sub τ φ)).sig = .sub (saTransformWF τ).sig (saTransformWF τ).ax :=
        rfl
      have hr : (saTransform (.sub τ φ)).sig = (saTransform τ).sig := rfl
      rw [hl, hr, evalTransport_sub]
      exact ihTr θ v
  | sigma τ γ ihτ ihγ =>
    obtain ⟨ihτM, ihτT⟩ := ihτ
    obtain ⟨ihγM, ihγT⟩ := ihγ
    have hsτ := (saTransformWF_eq_core τ).1
    have hfrτ := (saTransformWF_eq_core τ).2.2
    cases hτ : isClassShape τ <;> cases hγ : isClassShape γ
    · exact ⟨fun _ _ ↦ by simp [saTransformWF, hτ, hγ],
        fun _ _ ↦ by simp [saTransformWF, hτ, hγ]⟩
    · constructor
      · intro ρ v
        have hSig1 : (saTransformWF (.sigma τ γ)).sig =
            .sigma (shift 1 0 τ)
              (psubst (fun | 0 => .var 1 | 1 => .var 0 | k + 2 => .var (k + 2))
                (saTransformWF γ).sig) := by simp only [saTransformWF, hτ, hγ]; rfl
        have hAx1 : (saTransformWF (.sigma τ γ)).ax =
            psubst (fun
              | 0 => .snd (.var 0)
              | 1 => .var 1
              | 2 => .fst (.var 0)
              | k + 3 => .var (k + 2)) (saTransformWF γ).ax := by
          simp only [saTransformWF, hτ, hγ]
        have hSig2 : (saTransform (.sigma τ γ)).sig =
            .sigma (shift 1 0 τ)
              (psubst (fun | 0 => .var 1 | 1 => .var 0 | k + 2 => .var (k + 2))
                (saTransform γ).sig) := by
          rw [saTransform_sigma_false_true hτ hγ]; rfl
        have hAx2 : (saTransform (.sigma τ γ)).ax =
            psubst (fun
              | 0 => .snd (.var 0)
              | 1 => .var 1
              | 2 => .fst (.var 0)
              | k + 3 => .var (k + 2)) (saTransform γ).ax := by
          rw [saTransform_sigma_false_true hτ hγ]
        rw [hSig1, hAx1, hSig2, hAx2]
        simp only [eval_sub, eval_sigma, bttMem_semSub, bttMem_semSigma]
        have hswEnv : ∀ a : ZFSet.{u},
            (fun k ↦ evalElem (Env.cons a ρ) (match k with
              | 0 => .var 1 | 1 => .var 0 | k + 2 => .var (k + 2))) =
            Env.cons (ρ 0) (Env.cons a ρ.tail) := fun a ↦ by
          funext k; match k with
          | 0 | 1 => simp
          | k + 2 => simp [Env.tail_at]
        have haxEnv : ∀ a b : ZFSet.{u},
            (fun k ↦ evalElem (Env.cons (valPair a b) ρ) (match k with
              | 0 => .snd (.var 0) | 1 => .var 1 | 2 => .fst (.var 0)
              | k + 3 => .var (k + 2))) =
            Env.cons b (Env.cons (ρ 0) (Env.cons a ρ.tail)) := fun a b ↦ by
          funext k; match k with
          | 0 => simp
          | 1 => simp
          | 2 => simp
          | k + 3 => simp [Env.tail_at]
        constructor
        · rintro ⟨⟨a, b, rfl, ha, hb⟩, hax⟩
          have hsub : bttMem b (eval (Env.cons (ρ 0) (Env.cons a ρ.tail))
              (.sub (saTransformWF γ).sig (saTransformWF γ).ax)) := by
            rw [eval_sub, bttMem_semSub]
            rw [eval_psubst_of_isTuple (by rintro (_ | _ | _) <;> trivial)] at hb
            rw [eval_psubst_of_isTuple (by rintro (_ | _ | _ | _) <;> trivial)] at hax
            exact ⟨by convert hb using 2; exact (hswEnv a).symm,
              by convert hax using 2; exact (haxEnv a b).symm⟩
          have hsub' := (ihγM _ b).mp hsub
          rw [eval_sub, bttMem_semSub] at hsub'
          refine ⟨⟨a, b, rfl, ha, ?_⟩, ?_⟩
          · rw [eval_psubst_of_isTuple (by rintro (_ | _ | _) <;> trivial)]
            convert hsub'.1 using 2; exact hswEnv a
          · rw [eval_psubst_of_isTuple (by rintro (_ | _ | _ | _) <;> trivial)]
            convert hsub'.2 using 2; exact haxEnv a b
        · rintro ⟨⟨a, b, rfl, ha, hb⟩, hax⟩
          have hsub : bttMem b (eval (Env.cons (ρ 0) (Env.cons a ρ.tail))
              (.sub (saTransform γ).sig (saTransform γ).ax)) := by
            rw [eval_sub, bttMem_semSub]
            rw [eval_psubst_of_isTuple (by rintro (_ | _ | _) <;> trivial)] at hb
            rw [eval_psubst_of_isTuple (by rintro (_ | _ | _ | _) <;> trivial)] at hax
            exact ⟨by convert hb using 2; exact (hswEnv a).symm,
              by convert hax using 2; exact (haxEnv a b).symm⟩
          have hsub' := (ihγM _ b).mpr hsub
          rw [eval_sub, bttMem_semSub] at hsub'
          refine ⟨⟨a, b, rfl, ha, ?_⟩, ?_⟩
          · rw [eval_psubst_of_isTuple (by rintro (_ | _ | _) <;> trivial)]
            convert hsub'.1 using 2; exact hswEnv a
          · rw [eval_psubst_of_isTuple (by rintro (_ | _ | _ | _) <;> trivial)]
            convert hsub'.2 using 2; exact haxEnv a b
      · intro θ v
        have hSig1 : (saTransformWF (.sigma τ γ)).sig =
            .sigma (shift 1 0 τ)
              (psubst (fun | 0 => .var 1 | 1 => .var 0 | k + 2 => .var (k + 2))
                (saTransformWF γ).sig) := by simp only [saTransformWF, hτ, hγ]; rfl
        have hSig2 : (saTransform (.sigma τ γ)).sig =
            .sigma (shift 1 0 τ)
              (psubst (fun | 0 => .var 1 | 1 => .var 0 | k + 2 => .var (k + 2))
                (saTransform γ).sig) := by
          rw [saTransform_sigma_false_true hτ hγ]; rfl
        rw [hSig1, hSig2]
        rw [evalTransport_sigma θ (v := shift 1 0 τ) rfl v,
          evalTransport_sigma θ (v := shift 1 0 τ) rfl v]
        congr 1
        have hp : ∀ k, IsPureTuple (match k with
            | 0 => .var 1
            | 1 => .var 0
            | k + 2 => .var (k + 2)) := fun k ↦ by match k with | 0 | 1 | _ + 2 => trivial
        exact (evalTransport_psubst_of_pure _ _ _ hp).trans
          ((ihγT _ _).trans (evalTransport_psubst_of_pure _ _ _ hp).symm)
    · constructor
      · intro ρ v
        have hSig1 : (saTransformWF (.sigma τ γ)).sig =
            .sigma (.sub (saTransformWF τ).sig (saTransformWF τ).ax)
              (psubst (fun
                | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                    (saTransformWF τ).fromSA
                | k + 1 => .var (k + 2)) γ) := by simp [saTransformWF, hτ, hγ]
        have hAx1 : (saTransformWF (.sigma τ γ)).ax =
            psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2))
              (saTransformWF τ).ax := by simp [saTransformWF, hτ, hγ]
        have hSig2 : (saTransform (.sigma τ γ)).sig =
            .sigma (.sub (saTransform τ).sig (saTransform τ).ax)
              (psubst (fun
                | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                    (saTransform τ).fromSA
                | k + 1 => .var (k + 2)) γ) := by
          rw [saTransform_sigma_true_false hτ hγ]
        have hAx2 : (saTransform (.sigma τ γ)).ax =
            psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2))
              (saTransform τ).ax := by
          rw [saTransform_sigma_true_false hτ hγ]
        rw [hSig1, hAx1, hSig2, hAx2, hfrτ]
        simp only [eval_sub, eval_sigma, bttMem_semSub, bttMem_semSigma]
        have hax_eq : ∀ a b,
            eval (Env.cons (valPair a b) ρ)
              (psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2))
                (saTransformWF τ).ax) = eval (Env.cons a ρ) (saTransformWF τ).ax := fun a b ↦ by
          rw [eval_psubst_of_isTuple (by rintro (_ | _ | _) <;> trivial)]
          congr 1; funext k; match k with | 0 | 1 | _ + 2 => simp
        have hax_eq2 : ∀ a b,
            eval (Env.cons (valPair a b) ρ)
              (psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2))
                (saTransform τ).ax) = eval (Env.cons a ρ) (saTransform τ).ax := fun a b ↦ by
          rw [eval_psubst_of_isTuple (by rintro (_ | _ | _) <;> trivial)]
          congr 1; funext k; match k with | 0 | 1 | _ + 2 => simp
        constructor
        · rintro ⟨⟨a, b, rfl, ha, hb⟩, _⟩
          have ha' := (ihτM ρ a).mp (by rw [eval_sub, bttMem_semSub]; exact ha)
          rw [eval_sub, bttMem_semSub] at ha'
          exact ⟨⟨a, b, rfl, ha', hb⟩, (hax_eq2 a b).trans ha'.2⟩
        · rintro ⟨⟨a, b, rfl, ha, hb⟩, _⟩
          have ha' := (ihτM ρ a).mpr (by rw [eval_sub, bttMem_semSub]; exact ha)
          rw [eval_sub, bttMem_semSub] at ha'
          exact ⟨⟨a, b, rfl, ha', hb⟩, (hax_eq a b).trans ha'.2⟩
      · intro θ v
        have hSig1 : (saTransformWF (.sigma τ γ)).sig =
            .sigma (.sub (saTransformWF τ).sig (saTransformWF τ).ax)
              (psubst (fun
                | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                    (saTransformWF τ).fromSA
                | k + 1 => .var (k + 2)) γ) := by simp [saTransformWF, hτ, hγ]
        have hSig2 : (saTransform (.sigma τ γ)).sig =
            .sigma (.sub (saTransform τ).sig (saTransform τ).ax)
              (psubst (fun
                | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
                    (saTransform τ).fromSA
                | k + 1 => .var (k + 2)) γ) := by
          rw [saTransform_sigma_true_false hτ hγ]
        rw [hSig1, hSig2, hfrτ]
        rw [evalTransport_sigma θ (v := .sub (saTransformWF τ).sig (saTransformWF τ).ax) rfl v,
          evalTransport_sigma θ (v := .sub (saTransform τ).sig (saTransform τ).ax) rfl v,
          evalTransport_sub, evalTransport_sub, ihτT]
    · constructor
      · intro ρ v
        let n := (saTransform τ).sorts
        let subL : ℕ → Expr := fun | 0 => splitSortsLeft n (.var 0) | k + 1 => .var (k + 1)
        let subL1 : ℕ → Expr := fun
          | 0 => .var 0 | 1 => splitSortsLeft n (.var 1) | k + 2 => .var (k + 2)
        let subP1 : ℕ → Expr := fun
          | 0 => .pair (splitSortsLeft n (.var 1)) (.var 0) | k + 1 => .var (k + 2)
        let subP2 : ℕ → Expr := fun
          | 0 => .pair (splitSortsLeft n (.var 1)) (.fst (.var 0)) | k + 1 => .var (k + 2)
        let xw := psubst subP1 (saTransform τ).fromSA
        let xz := psubst subP2 (saTransform τ).fromSA
        let subR : ℕ → Expr := fun
          | 0 => splitSortsRight n (.var 1) | 1 => xw | k + 2 => .var (k + 2)
        let subR2 : ℕ → Expr := fun
          | 0 => .snd (.var 0) | 1 => splitSortsRight n (.var 1) | 2 => xz
          | k + 3 => .var (k + 2)
        let subZ : ℕ → Expr := fun
          | 0 => .fst (.var 0) | 1 => splitSortsLeft n (.var 1) | k + 2 => .var (k + 2)
        have hSig1 : (saTransformWF (.sigma τ γ)).sig =
            .sigma (.sub (psubst subL (saTransformWF τ).sig) (psubst subL1 (saTransformWF τ).ax))
              (psubst subR (saTransformWF γ).sig) := by
          simp [saTransformWF, hτ, hγ, hsτ, hfrτ, n, subL, subL1, subP1, xw, subR]
        have hAx1 : (saTransformWF (.sigma τ γ)).ax =
            .andE (psubst subZ (saTransformWF τ).ax) (psubst subR2 (saTransformWF γ).ax) := by
          simp [saTransformWF, hτ, hγ, hsτ, hfrτ, n, subP2, xz, subR2, subZ]
        have hSig2 : (saTransform (.sigma τ γ)).sig =
            .sigma (.sub (psubst subL (saTransform τ).sig) (psubst subL1 (saTransform τ).ax))
              (psubst subR (saTransform γ).sig) := by
          rw [saTransform_sigma_true_true hτ hγ]
        have hAx2 : (saTransform (.sigma τ γ)).ax =
            .andE (psubst subZ (saTransform τ).ax) (psubst subR2 (saTransform γ).ax) := by
          rw [saTransform_sigma_true_true hτ hγ]
        rw [hSig1, hAx1, hSig2, hAx2]
        simp only [eval_sub, eval_sigma, bttMem_semSub, bttMem_semSigma, eval_andE,
          SemVal.elem.injEq, valProp_eq_true]
        have hT1 : ∀ k, IsTupleExpr (subL k) := fun k ↦ by
          cases k with | zero => exact isTupleExpr_splitSortsLeft _ trivial | succ _ => trivial
        have hT2 : ∀ k, IsTupleExpr (subL1 k) := fun k ↦ by
          match k with
          | 0 => trivial
          | 1 => exact isTupleExpr_splitSortsLeft _ trivial
          | _ + 2 => trivial
        have hPair1 : ∀ k, IsTupleExpr (subP1 k) := fun k ↦ by
          cases k with
          | zero => exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
          | succ _ => trivial
        have hPair2 : ∀ k, IsTupleExpr (subP2 k) := fun k ↦ by
          cases k with
          | zero => exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
          | succ _ => trivial
        have hft := isTupleExpr_saTransform τ
        have hxwT : IsTupleExpr xw := isTupleExpr_psubst hPair1 hft.2
        have hxzT : IsTupleExpr xz := isTupleExpr_psubst hPair2 hft.2
        have hG1 : ∀ k, IsTupleExpr (subR k) := fun k ↦ by
          match k with
          | 0 => exact isTupleExpr_splitSortsRight _ trivial
          | 1 => exact hxwT
          | _ + 2 => trivial
        have hG2 : ∀ k, IsTupleExpr (subR2 k) := fun k ↦ by
          match k with
          | 0 => trivial
          | 1 => exact isTupleExpr_splitSortsRight _ trivial
          | 2 => exact hxzT
          | _ + 3 => trivial
        have hZ1 : ∀ k, IsTupleExpr (subZ k) := fun k ↦ by
          match k with
          | 0 => trivial
          | 1 => exact isTupleExpr_splitSortsLeft _ trivial
          | _ + 2 => trivial
        have hsub1 : ∀ (T : SATransform) a,
            (bttMem a (eval ρ (psubst subL T.sig)) ∧
              eval (Env.cons a ρ) (psubst subL1 T.ax) = .elem (valBool true)) ↔
            bttMem a (eval (Env.cons (splitSortsLeftVal n (ρ 0)) ρ.tail) (.sub T.sig T.ax)) := by
          intro T a
          rw [eval_sub, bttMem_semSub, eval_psubst_of_isTuple hT1, eval_psubst_of_isTuple hT2]
          have he1 : (fun k ↦ evalElem ρ (subL k)) =
              Env.cons (splitSortsLeftVal n (ρ 0)) ρ.tail := by
            funext k; cases k with
            | zero => simp only [subL]; rw [evalElem_splitSortsLeft]; simp
            | succ k => simp [subL, Env.tail_at]
          have he2 : (fun k ↦ evalElem (Env.cons a ρ) (subL1 k)) =
              Env.cons a (Env.cons (splitSortsLeftVal n (ρ 0)) ρ.tail) := by
            funext k; match k with
            | 0 => simp [subL1]
            | 1 => simp only [subL1]; rw [evalElem_splitSortsLeft]; simp
            | k + 2 => simp [subL1, Env.tail_at]
          rw [he1, he2]
        have hsub2 : ∀ (G : SATransform) a b,
            (bttMem b (eval (Env.cons a ρ) (psubst subR G.sig)) ∧
              eval (Env.cons (valPair a b) ρ) (psubst subR2 G.ax) = .elem (valBool true)) ↔
            bttMem b (eval (Env.cons (splitSortsRightVal n (ρ 0))
              (Env.cons (evalElem (Env.cons (valPair (splitSortsLeftVal n (ρ 0)) a) ρ.tail)
                (saTransform τ).fromSA) ρ.tail)) (.sub G.sig G.ax)) := by
          intro G a b
          rw [eval_sub, bttMem_semSub, eval_psubst_of_isTuple hG1, eval_psubst_of_isTuple hG2]
          have hxw_val : evalElem (Env.cons a ρ) xw =
              evalElem (Env.cons (valPair (splitSortsLeftVal n (ρ 0)) a) ρ.tail)
                (saTransform τ).fromSA := by
            simp only [xw, evalElem_eq_toElem]; rw [eval_psubst_of_isTuple hPair1]
            congr 2; funext k; cases k with
            | zero =>
              simp only [subP1, evalElem_eq_toElem, eval_pair, SemVal.toElem_elem, Env.cons_zero]
              change valPair (evalElem _ (splitSortsLeft n (.var 1))) _ = _
              rw [evalElem_splitSortsLeft]; simp
            | succ k => simp [subP1, Env.tail_at]
          have hxz_val : evalElem (Env.cons (valPair a b) ρ) xz =
              evalElem (Env.cons (valPair (splitSortsLeftVal n (ρ 0)) a) ρ.tail)
                (saTransform τ).fromSA := by
            simp only [xz, evalElem_eq_toElem]; rw [eval_psubst_of_isTuple hPair2]
            congr 2; funext k; cases k with
            | zero =>
              simp only [subP2, evalElem_eq_toElem, eval_pair, SemVal.toElem_elem, Env.cons_zero]
              change valPair (evalElem _ (splitSortsLeft n (.var 1))) _ = _
              rw [evalElem_splitSortsLeft]; simp
            | succ k => simp [subP2, Env.tail_at]
          have he1 : (fun k ↦ evalElem (Env.cons a ρ) (subR k)) =
              Env.cons (splitSortsRightVal n (ρ 0))
                (Env.cons (evalElem (Env.cons (valPair (splitSortsLeftVal n (ρ 0)) a) ρ.tail)
                  (saTransform τ).fromSA) ρ.tail) := by
            funext k; match k with
            | 0 => simp only [subR]; rw [evalElem_splitSortsRight]; simp
            | 1 => exact hxw_val
            | k + 2 => simp [subR, Env.tail_at]
          have he2 : (fun k ↦ evalElem (Env.cons (valPair a b) ρ) (subR2 k)) =
              Env.cons b (Env.cons (splitSortsRightVal n (ρ 0))
                (Env.cons (evalElem (Env.cons (valPair (splitSortsLeftVal n (ρ 0)) a) ρ.tail)
                  (saTransform τ).fromSA) ρ.tail)) := by
            funext k; match k with
            | 0 => simp [subR2]
            | 1 => simp only [subR2]; rw [evalElem_splitSortsRight]; simp
            | 2 => exact hxz_val
            | k + 3 => simp [subR2, Env.tail_at]
          rw [he1, he2]
        have hΦz : ∀ (T : SATransform) a b,
            eval (Env.cons (valPair a b) ρ) (psubst subZ T.ax) =
            eval (Env.cons a ρ) (psubst subL1 T.ax) := by
          intro T a b
          rw [eval_psubst_of_isTuple hZ1, eval_psubst_of_isTuple hT2]
          congr 1; funext k; match k with
          | 0 => simp [subZ, subL1]
          | 1 =>
            simp only [subZ, subL1]
            rw [evalElem_splitSortsLeft, evalElem_splitSortsLeft]; simp
          | k + 2 => simp [subZ, subL1]
        constructor
        · rintro ⟨⟨a, b, rfl, ha, hb⟩, _, hax2⟩
          have ha' := (hsub1 (saTransform τ) a).mpr
            ((ihτM _ a).mp ((hsub1 (saTransformWF τ) a).mp ha))
          have hb' := (hsub2 (saTransform γ) a b).mpr
            ((ihγM _ b).mp ((hsub2 (saTransformWF γ) a b).mp ⟨hb, hax2⟩))
          exact ⟨⟨a, b, rfl, ha', hb'.1⟩, (hΦz (saTransform τ) a b).trans ha'.2, hb'.2⟩
        · rintro ⟨⟨a, b, rfl, ha, hb⟩, _, hax2⟩
          have ha' := (hsub1 (saTransformWF τ) a).mpr
            ((ihτM _ a).mpr ((hsub1 (saTransform τ) a).mp ha))
          have hb' := (hsub2 (saTransformWF γ) a b).mpr
            ((ihγM _ b).mpr ((hsub2 (saTransform γ) a b).mp ⟨hb, hax2⟩))
          exact ⟨⟨a, b, rfl, ha', hb'.1⟩, (hΦz (saTransformWF τ) a b).trans ha'.2, hb'.2⟩
      · intro θ v
        let n := (saTransform τ).sorts
        let subL : ℕ → Expr := fun | 0 => splitSortsLeft n (.var 0) | k + 1 => .var (k + 1)
        let subL1 : ℕ → Expr := fun
          | 0 => .var 0 | 1 => splitSortsLeft n (.var 1) | k + 2 => .var (k + 2)
        let subP1 : ℕ → Expr := fun
          | 0 => .pair (splitSortsLeft n (.var 1)) (.var 0) | k + 1 => .var (k + 2)
        let xw := psubst subP1 (saTransform τ).fromSA
        let subR : ℕ → Expr := fun
          | 0 => splitSortsRight n (.var 1) | 1 => xw | k + 2 => .var (k + 2)
        have hSig1 : (saTransformWF (.sigma τ γ)).sig =
            .sigma (.sub (psubst subL (saTransformWF τ).sig) (psubst subL1 (saTransformWF τ).ax))
              (psubst subR (saTransformWF γ).sig) := by
          simp [saTransformWF, hτ, hγ, hsτ, hfrτ, n, subL, subL1, subP1, xw, subR]
        have hSig2 : (saTransform (.sigma τ γ)).sig =
            .sigma (.sub (psubst subL (saTransform τ).sig) (psubst subL1 (saTransform τ).ax))
              (psubst subR (saTransform γ).sig) := by
          rw [saTransform_sigma_true_true hτ hγ]
        rw [hSig1, hSig2]
        have hPair1 : ∀ k, IsPureTuple (subP1 k) := fun k ↦ by
          cases k with
          | zero => exact ⟨isPureTuple_splitSortsLeft _ trivial, trivial⟩
          | succ _ => trivial
        have hxwP : IsPureTuple xw :=
          isPureTuple_psubst hPair1 (isPureTuple_saTransform_fromSA τ)
        have hL : ∀ k, IsPureTuple (subL k) := fun k ↦ by
          cases k with | zero => exact isPureTuple_splitSortsLeft _ trivial | succ _ => trivial
        have hR : ∀ k, IsPureTuple (subR k) := fun k ↦ by
          match k with
          | 0 => exact isPureTuple_splitSortsRight _ trivial
          | 1 => exact hxwP
          | _ + 2 => trivial
        rw [evalTransport_sigma θ (v := .sub (psubst subL (saTransformWF τ).sig) _) rfl v,
          evalTransport_sigma θ (v := .sub (psubst subL (saTransform τ).sig) _) rfl v,
          evalTransport_sub, evalTransport_sub]
        have ht1 : evalTransport θ (psubst subL (saTransformWF τ).sig) (fstVal v) =
            evalTransport θ (psubst subL (saTransform τ).sig) (fstVal v) := by
          rw [evalTransport_psubst_of_pure θ _ _ hL, evalTransport_psubst_of_pure θ _ _ hL]
          exact ihτT _ _
        have ht2 : ∀ (t : IsoTree.{u}),
            evalTransport (IsoEnv.cons t θ)
              (psubst subR (saTransformWF γ).sig) (sndVal v) =
            evalTransport (IsoEnv.cons t θ)
              (psubst subR (saTransform γ).sig) (sndVal v) := fun t ↦ by
          rw [evalTransport_psubst_of_pure _ _ _ hR, evalTransport_psubst_of_pure _ _ _ hR]
          exact ihγT _ _
        exact congrArg₂ valPair ht1 (ht1 ▸ ht2 _)
  | _ => exact ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩

/-- `saTransformWF σ` and `saTransform σ` have identical `saClass` extensions. -/
theorem eval_saTransformWF_saClass_eq (σ : Expr) (ρ : Env.{u}) :
    eval ρ (saTransformWF σ).saClass = eval ρ (saTransform σ).saClass := by
  have hs := (saTransformWF_eq_core σ).1
  simp only [eval_sigma, hs]
  have hmem : ∀ v, bttMem v (semSigma (eval ρ (setPow (saTransform σ).sorts))
      (fun a ↦ eval (Env.cons a ρ) (.sub (saTransformWF σ).sig (saTransformWF σ).ax))) ↔
      bttMem v (semSigma (eval ρ (setPow (saTransform σ).sorts))
      (fun a ↦ eval (Env.cons a ρ) (.sub (saTransform σ).sig (saTransform σ).ax))) := by
    intro v; simp only [bttMem_semSigma]
    exact exists_congr fun a ↦ exists_congr fun b ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ (saTransformWF_sem_equiv σ).1 _ b
  cases h1 : semSigma (eval ρ (setPow (saTransform σ).sorts))
      (fun a ↦ eval (Env.cons a ρ) (.sub (saTransformWF σ).sig (saTransformWF σ).ax)) with
  | elem _ =>
    have hc : isClassShape (saTransformWF σ).saClass = true := by
      simp [isClassShape_setPow]
    have his := eval_isCls_eq_isClassShape (saTransformWF σ).saClass ρ
    rw [hc, eval_sigma, hs, h1] at his; simp at his
  | cls P =>
    cases h2 : semSigma (eval ρ (setPow (saTransform σ).sorts))
        (fun a ↦ eval (Env.cons a ρ) (.sub (saTransform σ).sig (saTransform σ).ax)) with
    | elem _ =>
      have hc : isClassShape (saTransform σ).saClass = true := by
        simp [isClassShape_setPow]
      have his := eval_isCls_eq_isClassShape (saTransform σ).saClass ρ
      rw [hc, eval_sigma, h2] at his; simp at his
    | cls Q =>
      congr 1; ext v
      have hv := hmem v; rw [h1, h2] at hv; simpa only [bttMem_cls] using hv

end Lemma1SignatureAxiom

end

end Papers.arxiv_2104_08958
