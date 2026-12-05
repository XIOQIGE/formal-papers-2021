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

public import Papers.arxiv_2104_08958.TypeIsoCoherence

/-!
# Stage-Indexed Context, Class, and Set Parametricity Machinery

This module establishes the stage-`k` structural helpers, arbitrary-cutoff context shifting
(`CtxLiftMap`), sort-path extraction (`walkClassType_of_freshEnv_valSet`), and the context,
class, projection-set (`paramAt_proj_setGood`), and `GoodType` steps of the mutual stage
induction `ParamAt k` used by `Parametricity.lean`.

## Main definitions

- `SemSetFrom`: stage-indexed semantic set predicate.
- `ParamAt`: stage-`k` mutual induction invariant for parametricity and substitution.

## Main results

- `paramAt_ctx_step`, `paramAt_classParam_step`: context and class `CtxParam` closure at `k + 1`.
- `paramAt_proj_setGood`: projection-path `GoodSet` and `SetShape` classification at `k + 1`.
- `paramAt_goodType_step`, `paramAt_ctxIso_restrict`: `GoodType` and `IsoEnv.restrict` closure.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1, 3.7, and 4.1.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section StageHelpers

/-- Stage-indexed semantic set predicate: `Γ` and `s` are well-formed at stage `W`, and `s`
evaluates to a set under every satisfying environment. -/
@[expose] def SemSetFrom (W : WfGoal → Prop) (Γ : Ctx) (s : Expr) : Prop :=
  W (.ctx Γ) ∧ W (.expr Γ s) ∧
    ∀ ρ : Env.{u}, Sat Γ ρ → bttMem (evalElem ρ s) (eval ρ .setType)

theorem wfAt_ctx_of_expr_pred : ∀ {k : ℕ} {Γ : Ctx} {e : Expr},
    WfAt.{u} (k + 1) (.expr Γ e) → WfAt.{u} k (.ctx Γ)
  | _, _, .var _, h => h.1
  | _, _, .setType, h | _, _, .boolType, h | _, _, .boolLit _, h => h
  | _, _, .sigma _ _, h => by rcases h.1 with h1 | h1 <;> exact h1.1
  | _, _, .pair _ _, h => by obtain ⟨_, _, h1, _, _, _⟩ := h; rcases h1 with h1 | h1 <;> exact h1.1
  | _, _, .fst _, h | _, _, .snd _, h => by
      obtain ⟨_, _, h1, _, _⟩ := h; rcases h1 with h1 | h1 <;> exact h1.1
  | _, _, .pi _ _, h => h.1.1
  | _, _, .lam _ _, h => by obtain ⟨_, h1, _, _⟩ := h; exact h1.1
  | _, _, .app _ _, h => by obtain ⟨_, _, h1, _, _, _⟩ := h; exact h1.1
  | _, _, .sub _ _, h | _, _, .forallE _ _, h | _, _, .existsE _ _, h => by
      rcases h.1 with h1 | h1 <;> exact h1.1
  | _, _, .eq _ _, h => by obtain ⟨_, h1, _, _⟩ := h; exact h1.1
  | _, _, .isoEq _ _ _, h => h.1.1
  | _, _, .notE _, h => h.1
  | _, _, .orE _ _, h | _, _, .andE _ _, h | _, _, .impE _ _, h | _, _, .iffE _ _, h => h.1.1
  | _, _, .theE _ _, h => h.1.1

theorem wfAt_ctx_of_expr {k : ℕ} {Γ : Ctx} {e : Expr}
    (h : WfAt.{u} k (.expr Γ e)) : WfAt.{u} k (.ctx Γ) := by
  cases k with
  | zero => exact False.elim h
  | succ k => exact wfAt_mono (Nat.le_succ k) _ (wfAt_ctx_of_expr_pred h)

private lemma wfAt_projHead_ctor {k : ℕ} {Γ : Ctx} :
    ∀ n (s : Expr), exprSize s ≤ n → WfAt.{u} k (.expr Γ s) →
    ((∃ a b, projHead s = .pair a b) ∨ (∃ v w, projHead s = .sigma v w) ∨
      (∃ v w, projHead s = .pi v w)) →
    WfAt.{u} k (.expr Γ (projHead s)) := by
  intro n; induction n with
  | zero => intro s hs; have := exprSize_pos s; omega
  | succ n ih =>
    intro s hs hwf hform
    cases s with
    | sub t φ =>
      cases k with
      | zero => exact False.elim hwf
      | succ k =>
        have ht : WfAt.{u} k (.expr Γ t) := by rcases hwf.1 with h1 | h1 <;> exact h1.2.1
        rw [projHead_sub] at hform ⊢
        exact ih t (by simp at hs; omega) (wfAt_mono (Nat.le_succ k) _ ht) hform
    | fst e =>
      cases k with
      | zero => exact False.elim hwf
      | succ k =>
        obtain ⟨_, _, _, _, he⟩ := hwf
        rw [projHead_fst] at hform ⊢
        generalize hpe : projHead e = pe at hform ⊢
        cases pe with
        | pair a b =>
          dsimp only at hform ⊢
          have hpair := ih e (by simp at hs; omega)
            (wfAt_mono (Nat.le_succ k) _ he.2.1) (Or.inl ⟨a, b, hpe⟩)
          rw [hpe] at hpair
          obtain ⟨_, _, _, _, ha, _⟩ := hpair
          have hsz := exprSize_projHead_le e
          rw [hpe] at hsz; simp at hs hsz
          exact ih a (by omega) (wfAt_mono (Nat.le_succ k) _ ha.2.1) hform
        | _ =>
          dsimp only at hform
          rcases hform with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | snd e =>
      cases k with
      | zero => exact False.elim hwf
      | succ k =>
        obtain ⟨_, _, _, _, he⟩ := hwf
        rw [projHead_snd] at hform ⊢
        generalize hpe : projHead e = pe at hform ⊢
        cases pe with
        | pair a b =>
          dsimp only at hform ⊢
          have hpair := ih e (by simp at hs; omega)
            (wfAt_mono (Nat.le_succ k) _ he.2.1) (Or.inl ⟨a, b, hpe⟩)
          rw [hpe] at hpair
          obtain ⟨_, _, _, _, _, hb⟩ := hpair
          have hsz := exprSize_projHead_le e
          rw [hpe] at hsz; simp at hs hsz
          exact ih b (by omega) (wfAt_mono (Nat.le_succ k) _ hb.2.1) hform
        | _ =>
          dsimp only at hform
          rcases hform with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | pair a b => simpa [projHead_pair] using hwf
    | sigma v w => simpa [projHead_sigma] using hwf
    | pi v w => simpa [projHead_pi] using hwf
    | _ =>
      rcases hform with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem wfAt_projHead_subterms {k : ℕ} {Γ : Ctx} {s v w : Expr}
    (hwf : WfAt.{u} k (.expr Γ s)) (hph : projHead s = .sigma v w ∨ projHead s = .pi v w) :
    WfAt.{u} k (.expr Γ v) ∧ WfAt.{u} k (.expr (.decl v :: Γ) w) := by
  have hct := wfAt_projHead_ctor (exprSize s) s le_rfl hwf (by
    rcases hph with h | h
    · exact Or.inr (Or.inl ⟨v, w, h⟩)
    · exact Or.inr (Or.inr ⟨v, w, h⟩))
  cases k with
  | zero => exact False.elim hct
  | succ k =>
    rcases hph with hph | hph
    · rw [hph] at hct
      have hv : WfAt.{u} k (.expr Γ v) := by rcases hct.1 with h1 | h1 <;> exact h1.2.1
      have hw : WfAt.{u} k (.expr (.decl v :: Γ) w) := by rcases hct.2 with h2 | h2 <;> exact h2.2.1
      exact ⟨wfAt_mono (Nat.le_succ k) _ hv, wfAt_mono (Nat.le_succ k) _ hw⟩
    · rw [hph] at hct
      exact ⟨wfAt_mono (Nat.le_succ k) _ hct.1.2.1, wfAt_mono (Nat.le_succ k) _ hct.2.2.1⟩

theorem isClassShape_false_of_bttMem_setType {ρ : Env.{u}} {s : Expr}
    (h : bttMem (evalElem ρ s) (eval ρ .setType)) : isClassShape s = false := by
  by_contra hc
  have hc' : isClassShape s = true := by cases h' : isClassShape s <;> simp_all
  have his := eval_isCls_eq_isClassShape s ρ
  rw [hc'] at his
  cases hev : eval ρ s with
  | elem _ => rw [hev] at his; simp at his
  | cls _ =>
    have hem : evalElem ρ s = ∅ := by simp [evalElem_eq_toElem, hev]
    rw [hem] at h
    exact not_bttMem_class_empty (σ := .setType) rfl ρ h

theorem isTypeFrom_boolType {k : ℕ} {Γ : Ctx}
    (h : WfAt.{u} k (.expr Γ .boolType)) : IsTypeFrom.{u} (WfAt.{u} k) Γ .boolType := by
  cases k with
  | zero => exact False.elim h
  | succ k =>
    exact Or.inl ⟨wfAt_mono (Nat.le_succ k) _ h, h, h, fun ρ _ ↦ by
      simpa [evalElem_eq_toElem, eval_boolType, eval_setType] using semBool_mem_semSett.{u}⟩

private lemma shift_succ_eq (d c : ℕ) : ∀ e : Expr,
    shift (d + 1) c e = shift 1 c (shift d c e)
  | .var i => by
    by_cases h : c ≤ i
    · have h' : c ≤ i + d := by omega
      simp [h, h']; omega
    · simp [h]
  | .setType | .boolType | .boolLit _ => rfl
  | .sigma a b | .pi a b | .lam a b | .sub a b | .forallE a b | .existsE a b | .theE a b => by
    simp [shift_succ_eq d c a, shift_succ_eq d (c + 1) b]
  | .pair a b | .app a b | .eq a b | .orE a b | .andE a b | .impE a b | .iffE a b => by
    simp [shift_succ_eq d c a, shift_succ_eq d c b]
  | .fst e | .snd e | .notE e => by simp [shift_succ_eq d c e]
  | .isoEq a b c' => by
    simp [shift_succ_eq d c a, shift_succ_eq d c b, shift_succ_eq d c c']

theorem eval_shift_add_eq : ∀ (d : ℕ) (ρ' ρ₀ : Env.{u}) (e : Expr),
    (∀ j, ρ' (d + j) = ρ₀ j) → eval ρ' (shift d 0 e) = eval ρ₀ e
  | 0, ρ', ρ₀, e, h => by
    have heq : ρ' = ρ₀ := funext fun j ↦ by simpa using h j
    rw [heq, shift_zero]
  | d + 1, ρ', ρ₀, e, h => by
    have hcons : Env.cons (ρ' 0) ρ'.tail = ρ' := funext fun j ↦ by cases j <;> rfl
    rw [shift_succ_eq, ← hcons, eval_shift_one]
    exact eval_shift_add_eq d ρ'.tail ρ₀ e fun j ↦ by
      have := h j
      have hidx : d + 1 + j = (d + j) + 1 := by omega
      rw [hidx] at this; exact this

theorem bttMem_followPath_of_walkClassType :
    ∀ (p : List Bool) (σ τ₀ : Expr) (ρ : Env.{u}) (v : ZFSet.{u}),
    walkClassType p σ = some τ₀ → stripSub τ₀ = .setType →
    bttMem v (eval ρ σ) → bttMem (followPath p v) (eval ρ .setType)
  | [], σ, τ₀, ρ, v, hw, hst, hv => by
    simp only [walkClassType, Option.some.injEq] at hw; subst hw
    have hb : ∀ (σ' : Expr), bttMem v (eval ρ σ') → bttMem v (eval ρ (stripSub σ')) := by
      intro σ'; induction σ' with
      | sub τ' _ ih => intro h'; rw [eval_sub, bttMem_semSub] at h'; exact ih h'.1
      | _ => exact id
    rw [followPath_nil]; have h' := hb σ hv; rwa [hst] at h'
  | d :: p, σ, τ₀, ρ, v, hw, hst, hv => by
    induction σ generalizing ρ v with
    | sub τ' _ ih =>
      have hw' : walkClassType (d :: p) τ' = some τ₀ := by
        by_cases hc : isClassShape τ' = true
        · simpa [hc] using hw
        · simp [hc] at hw
      rw [eval_sub, bttMem_semSub] at hv
      exact ih ρ v hw' hv.1
    | sigma τ' γ' _ _ =>
      rw [eval_sigma, bttMem_semSigma] at hv
      obtain ⟨a, b, rfl, ha, hb⟩ := hv
      cases d with
      | false =>
        have hw' : walkClassType p τ' = some τ₀ := by
          by_cases hc : (isClassShape τ' || isClassShape γ') = true
          · simpa [hc] using hw
          · simp [hc] at hw
        simpa only [followPath_cons_false, fstVal_valPair] using
          bttMem_followPath_of_walkClassType p τ' τ₀ ρ a hw' hst ha
      | true =>
        have hw' : walkClassType p γ' = some τ₀ := by
          by_cases hc : (isClassShape τ' || isClassShape γ') = true
          · simpa [hc] using hw
          · simp [hc] at hw
        have hres := bttMem_followPath_of_walkClassType p γ' τ₀ (Env.cons a ρ) b hw' hst hb
        simpa only [followPath_cons_true, sndVal_valPair, eval_setType] using hres
    | _ => cases hw

private lemma fstVal_valSet (S : ZFSet.{u}) : fstVal (valSet S) = ∅ :=
  fstVal_of_not_valPair fun a b h ↦ (valPair_ne_valSet a b S) h.symm

private lemma sndVal_valSet (S : ZFSet.{u}) : sndVal (valSet S) = ∅ :=
  sndVal_of_not_valPair fun a b h ↦ (valPair_ne_valSet a b S) h.symm

private lemma not_bttMem_setType_of_noValSet {ρ : Env.{u}} {v : ZFSet.{u}}
    (hv : NoValSet v) : ¬ bttMem v (eval ρ .setType) :=
  not_bttMem_class_of_noValSet (σ := .setType) rfl ρ hv

theorem walkClassType_not_isClassShape : ∀ {p : List Bool} {s τ : Expr},
    isClassShape s = false → walkClassType p s = some τ → stripSub τ = .setType → False
  | [], s, τ, hnc, hw, hst => by
    simp only [walkClassType, Option.some.injEq] at hw; subst hw
    have hcls : ∀ e : Expr, stripSub e = .setType → isClassShape e = true := by
      intro e; induction e with
      | setType => intro _; rfl
      | sub τ' _ ih => intro h; exact ih h
      | _ => intro h; cases h
    rw [hcls s hst] at hnc; cases hnc
  | d :: p, s, τ, hnc, hw, _ => by
    cases s with
    | sub τ' φ =>
      rw [isClassShape_sub] at hnc
      simp [hnc] at hw
    | sigma τ' γ' =>
      rw [isClassShape_sigma] at hnc
      cases d <;> simp [hnc] at hw
    | _ => cases hw

end StageHelpers

section ContextLiftAndLookup

private def dropAtEnv (c : ℕ) (ρ : Env.{u}) : Env.{u} :=
  fun k ↦ if k < c then ρ k else ρ (k + 1)

private def dropAtIso (c : ℕ) (θ : IsoEnv.{u}) : IsoEnv.{u} :=
  fun k ↦ if k < c then θ k else θ (k + 1)

private lemma insertAt_dropAtEnv (c : ℕ) (ρ : Env.{u}) :
    Env.insertAt c (ρ c) (dropAtEnv c ρ) = ρ := by
  funext k; simp only [Env.insertAt_at, dropAtEnv]
  by_cases h1 : k < c
  · simp [h1]
  · by_cases h2 : k = c
    · subst h2; simp
    · have hk : ¬ k - 1 < c := by omega
      have hadd : k - 1 + 1 = k := by omega
      simp [h1, h2, hk, hadd]

private lemma eval_shift_dropAt (c : ℕ) (ρ : Env.{u}) (e : Expr) :
    eval ρ (shift 1 c e) = eval (dropAtEnv c ρ) e := by
  conv_lhs => rw [← insertAt_dropAtEnv c ρ]
  exact eval_insertAt_shift c (ρ c) (dropAtEnv c ρ) e

private lemma evalTransport_shift_dropAt (c : ℕ) (θ : IsoEnv.{u}) (s : Expr) (y : ZFSet.{u}) :
    evalTransport θ (shift 1 c s) y = evalTransport (dropAtIso c θ) s y := by
  have heq : (fun i ↦ if i < c then dropAtIso c θ i else if i = c then θ c
      else dropAtIso c θ (i - 1)) = θ := by
    funext i; simp only [dropAtIso]
    by_cases h1 : i < c
    · simp [h1]
    · by_cases h2 : i = c
      · subst h2; simp
      · have hi : ¬ i - 1 < c := by omega
        have hadd : i - 1 + 1 = i := by omega
        simp [h1, h2, hi, hadd]
  conv_lhs => rw [← heq]
  exact evalTransport_insertAt_shift c (θ c) (dropAtIso c θ) s y

private lemma dropAtIso_env (c : ℕ) (θ : IsoEnv.{u}) :
    (dropAtIso c θ).env₁ = dropAtEnv c θ.env₁ ∧ (dropAtIso c θ).env₂ = dropAtEnv c θ.env₂ := by
  constructor <;> funext k <;> simp only [IsoEnv.env₁_at, IsoEnv.env₂_at, dropAtIso, dropAtEnv] <;>
    split_ifs <;> rfl

private lemma dropAtIso_cons (c : ℕ) (t : IsoTree.{u}) (θ : IsoEnv.{u}) :
    dropAtIso (c + 1) (IsoEnv.cons t θ) = IsoEnv.cons t (dropAtIso c θ) := by
  funext k; cases k with
  | zero => simp [dropAtIso]
  | succ k => simp [dropAtIso]

private lemma dropAtEnv_cons (c : ℕ) (v : ZFSet.{u}) (ρ : Env.{u}) :
    dropAtEnv (c + 1) (Env.cons v ρ) = Env.cons v (dropAtEnv c ρ) := by
  funext k; cases k with
  | zero => simp [dropAtEnv]
  | succ k => simp [dropAtEnv]

private lemma typeIso_shift_dropAt : ∀ (τ : Expr) (c : ℕ) (θ : IsoEnv.{u}) (t : IsoTree.{u}),
    TypeIso θ (shift 1 c τ) t ↔ TypeIso (dropAtIso c θ) τ t
  | .setType, _, _, _ => by
    change TypeIso _ .setType _ ↔ _
    rw [typeIso_setType, typeIso_setType]
  | .sub τ₁ φ, c, θ, t => by
    by_cases hc : isClassShape τ₁ = true
    · have hc' : isClassShape (shift 1 c τ₁) = true := by rwa [isClassShape_shift]
      rw [shift_sub, typeIso_sub_of_isClassShape hc', typeIso_sub_of_isClassShape hc,
        typeIso_shift_dropAt τ₁ c θ t, (dropAtIso_env c θ).1, (dropAtIso_env c θ).2,
        eval_shift_dropAt (c + 1), eval_shift_dropAt (c + 1),
        dropAtEnv_cons, dropAtEnv_cons]
    · have hnc : isClassShape (.sub τ₁ φ) = false := by
        simp [Bool.eq_false_iff.mpr hc]
      have hnc' : isClassShape (shift 1 c (.sub τ₁ φ)) = false := by rwa [isClassShape_shift]
      rw [typeIso_of_not_isClassShape hnc', typeIso_of_not_isClassShape hnc,
        eval_shift_dropAt, eval_shift_dropAt, (dropAtIso_env c θ).1, (dropAtIso_env c θ).2]
      exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [evalTransport_shift_dropAt]
  | .sigma τ₁ γ, c, θ, t => by
    by_cases hc : (isClassShape τ₁ || isClassShape γ) = true
    · have hc' : (isClassShape (shift 1 c τ₁) || isClassShape (shift 1 (c + 1) γ)) = true := by
        rwa [isClassShape_shift, isClassShape_shift]
      rw [shift_sigma, typeIso_sigma_of_isClassShape hc', typeIso_sigma_of_isClassShape hc]
      refine exists_congr fun t₁ ↦ exists_congr fun t₂ ↦ and_congr_right fun _ ↦
        and_congr (typeIso_shift_dropAt τ₁ c θ t₁) ?_
      rw [typeIso_shift_dropAt γ (c + 1) (IsoEnv.cons t₁ θ) t₂, dropAtIso_cons]
    · have hnc : isClassShape (.sigma τ₁ γ) = false := by
        simpa using Bool.eq_false_iff.mpr hc
      have hnc' : isClassShape (shift 1 c (.sigma τ₁ γ)) = false := by rwa [isClassShape_shift]
      rw [typeIso_of_not_isClassShape hnc', typeIso_of_not_isClassShape hnc,
        eval_shift_dropAt, eval_shift_dropAt, (dropAtIso_env c θ).1, (dropAtIso_env c θ).2]
      exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [evalTransport_shift_dropAt]
  | .var k, c, θ, t => by
    have hnc' : isClassShape (shift 1 c (.var k)) = false := by rw [isClassShape_shift]; rfl
    rw [typeIso_of_not_isClassShape hnc', typeIso_of_not_isClassShape rfl,
      eval_shift_dropAt, eval_shift_dropAt, (dropAtIso_env c θ).1, (dropAtIso_env c θ).2]
    exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [evalTransport_shift_dropAt]
  | .boolType, c, θ, t | .boolLit _, c, θ, t | .pair _ _, c, θ, t
  | .fst _, c, θ, t | .snd _, c, θ, t | .pi _ _, c, θ, t | .lam _ _, c, θ, t
  | .app _ _, c, θ, t | .eq _ _, c, θ, t | .isoEq _ _ _, c, θ, t | .forallE _ _, c, θ, t
  | .existsE _ _, c, θ, t | .notE _, c, θ, t | .orE _ _, c, θ, t | .andE _ _, c, θ, t
  | .impE _ _, c, θ, t | .iffE _ _, c, θ, t | .theE _ _, c, θ, t => by
    rw [typeIso_of_not_isClassShape (by rw [isClassShape_shift]; rfl),
      typeIso_of_not_isClassShape rfl,
      eval_shift_dropAt, eval_shift_dropAt, (dropAtIso_env c θ).1, (dropAtIso_env c θ).2]
    exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [evalTransport_shift_dropAt]

/-- Structural relation witnessing that `Γ₂` is obtained from `Γ₁` by inserting one variable
declaration at de Bruijn depth `c`. -/
private structure CtxLiftMap (c : ℕ) (Γ₁ Γ₂ : Ctx) : Prop where
  sat : ∀ ρ : Env.{u}, Sat Γ₂ ρ → Sat Γ₁ (dropAtEnv c ρ)
  iso : ∀ θ : IsoEnv.{u}, CtxIso Γ₂ θ → CtxIso Γ₁ (dropAtIso c θ)
  sort : ∀ i p, IsSortPath Γ₁ i p → IsSortPath Γ₂ (if i < c then i else i + 1) p

private lemma ctxLiftMap_decl_zero (Γ : Ctx) (σ : Expr) : CtxLiftMap.{u} 0 Γ (.decl σ :: Γ) where
  sat _ h := h.1
  iso _ h := h.1
  sort i p hp := by simp only [Nat.not_lt_zero, ↓reduceIte]; exact isSortPath_decl_succ hp

private lemma ctxLiftMap_cons_decl {c : ℕ} {Γ₁ Γ₂ : Ctx} (τ : Expr)
    (hL : CtxLiftMap.{u} c Γ₁ Γ₂) :
    CtxLiftMap.{u} (c + 1) (.decl τ :: Γ₁) (.decl (shift 1 c τ) :: Γ₂) where
  sat ρ h := by
    refine ⟨?_, ?_⟩
    · have ht : (dropAtEnv (c + 1) ρ).tail = dropAtEnv c ρ.tail := by
        funext k; simp only [Env.tail_at, dropAtEnv]; split_ifs <;> first | rfl | omega
      rw [ht]; exact hL.sat ρ.tail h.1
    · have ht : (dropAtEnv (c + 1) ρ).tail = dropAtEnv c ρ.tail := by
        funext k; simp only [Env.tail_at, dropAtEnv]; split_ifs <;> first | rfl | omega
      rw [ht, ← eval_shift_dropAt c ρ.tail τ]
      simpa [dropAtEnv] using h.2
  iso θ h := by
    have ht : (fun k ↦ dropAtIso (c + 1) θ (k + 1)) = dropAtIso c (fun k ↦ θ (k + 1)) := by
      funext k; simp only [dropAtIso]; split_ifs <;> first | rfl | omega
    refine ⟨ht ▸ hL.iso _ h.1, ?_⟩
    rw [ht, ← typeIso_shift_dropAt]
    simpa [dropAtIso] using h.2
  sort i p hp := by
    cases i with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte]
      obtain ⟨σ, τ', hl, hw, hst⟩ := hp
      simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
      have hcomm : shift 1 0 (shift 1 c τ) = shift 1 (c + 1) (shift 1 0 τ) :=
        (shift_one_comm c τ).symm
      refine ⟨shift 1 0 (shift 1 c τ), shift 1 (c + 1 + p.count true) τ', rfl, ?_, ?_⟩
      · rw [hcomm, walkClassType_shift, hw]; rfl
      · rw [stripSub_shift, hst]; rfl
    | succ i =>
      have hp' := hL.sort i p (isSortPath_of_decl_succ hp)
      have hp'' := isSortPath_decl_succ (σ := shift 1 c τ) hp'
      by_cases hlt : i < c
      · have hlt' : i + 1 < c + 1 := by omega
        simpa [hlt, hlt'] using hp''
      · have hlt' : ¬ i + 1 < c + 1 := by omega
        simpa [hlt, hlt'] using hp''

private lemma goodSet_shift_at {c : ℕ} {Γ₁ Γ₂ : Ctx} {s : Expr}
    (hL : CtxLiftMap.{u} c Γ₁ Γ₂) (hs : GoodSet.{u} Γ₁ s) :
    GoodSet.{u} Γ₂ (shift 1 c s) := by
  have hd_symm : ∀ θ : IsoEnv.{u}, (dropAtIso c θ).symm = dropAtIso c θ.symm := fun θ ↦ by
    funext k; simp only [IsoEnv.symm_at, dropAtIso]; split_ifs <;> rfl
  have hd_trans : ∀ θ₁ θ₂ : IsoEnv.{u},
      (dropAtIso c θ₁).trans (dropAtIso c θ₂) = dropAtIso c (θ₁.trans θ₂) := fun θ₁ θ₂ ↦ by
    funext k; simp only [IsoEnv.trans_at, dropAtIso]; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ; simp only [evalElem_eq_toElem, eval_shift_dropAt]; exact hs.isSet _ (hL.sat ρ hρ)
  · intro θ hθ y hy
    rw [eval_shift_dropAt, ← (dropAtIso_env c θ).1] at hy
    rw [eval_shift_dropAt, ← (dropAtIso_env c θ).2, evalTransport_shift_dropAt]
    exact hs.mapMem _ (hL.iso θ hθ) y hy
  · intro θ hθ hθs y hy
    rw [eval_shift_dropAt, ← (dropAtIso_env c θ).1] at hy
    rw [evalTransport_shift_dropAt, evalTransport_shift_dropAt, ← hd_symm]
    exact hs.symmLeft _ (hL.iso θ hθ) (hd_symm θ ▸ hL.iso θ.symm hθs) y hy
  · intro θ hθ hθs y' hy'
    rw [eval_shift_dropAt, ← (dropAtIso_env c θ).2] at hy'
    rw [evalTransport_shift_dropAt, evalTransport_shift_dropAt, ← hd_symm]
    exact hs.symmRight _ (hL.iso θ hθ) (hd_symm θ ▸ hL.iso θ.symm hθs) y' hy'
  · intro θ₁ θ₂ hθ₁ hθ₂ hθt hmid hsh y hy
    rw [eval_shift_dropAt, ← (dropAtIso_env c θ₁).1] at hy
    rw [evalTransport_shift_dropAt, evalTransport_shift_dropAt, evalTransport_shift_dropAt,
      ← hd_trans]
    exact hs.transEq _ _ (hL.iso θ₁ hθ₁) (hL.iso θ₂ hθ₂) (hd_trans θ₁ θ₂ ▸ hL.iso _ hθt)
      (by rw [(dropAtIso_env c θ₁).2, (dropAtIso_env c θ₂).1, hmid])
      (fun k ↦ by simp only [dropAtIso]; split_ifs <;> exact hsh _) y hy
  · intro θ hθ hid y hy
    rw [eval_shift_dropAt, ← (dropAtIso_env c θ).1] at hy
    rw [evalTransport_shift_dropAt]
    exact hs.idEq _ (hL.iso θ hθ) (fun k ↦ by simp only [dropAtIso]; split_ifs <;> exact hid _) y hy
  · intro ρ hρ y hy
    rw [eval_shift_dropAt] at hy; rw [evalTransport_shift_dropAt]
    have hof : dropAtIso c (IsoEnv.ofEnv ρ) = IsoEnv.ofEnv (dropAtEnv c ρ) := by
      funext k; simp only [dropAtIso, dropAtEnv, IsoEnv.ofEnv_at]; split_ifs <;> rfl
    rw [hof]; exact hs.ofEnvEq _ (hL.sat ρ hρ) y hy
  · intro B ρ hfr y hy
    rw [eval_shift_dropAt] at hy
    have hfr' : FreshEnv Γ₁ B (dropAtEnv c ρ) := ⟨hL.sat ρ hfr.1, fun i p hp z hz ↦ by
      have he : evalElem ρ (applyProjPath p (.var (if i < c then i else i + 1))) =
          evalElem (dropAtEnv c ρ) (applyProjPath p (.var i)) := by
        rw [evalElem_applyProjPath, evalElem_applyProjPath]
        simp only [evalElem_eq_toElem, eval_var, SemVal.toElem_elem, dropAtEnv]; split_ifs <;> rfl
      exact hfr.2 _ p (hL.sort i p hp) z (he.symm ▸ hz)⟩
    exact hs.freshNoValSet B _ hfr' y hy

private lemma setShape_shift_at {Γ₁ : Ctx} {s : Expr} (sh : SetShape.{u} Γ₁ s) :
    ∀ {c : ℕ} {Γ₂ : Ctx}, CtxLiftMap.{u} c Γ₁ Γ₂ → SetShape.{u} Γ₂ (shift 1 c s) := by
  induction sh with
  | boolType h => intro c _ _; exact .boolType (by rw [projHead_shift_one, h]; rfl)
  | sortPath h hp =>
    intro c _ hL
    exact .sortPath (by
      rw [projHead_shift_one, h, shift_applyProjPath]; simp
      congr 2; split_ifs <;> omega) (hL.sort _ _ hp)
  | @sigma Γ₁ s v w h hnv hnw gv gw _ _ hlv hlw ihv ihw =>
    intro c Γ₂ hL
    exact .sigma (by rw [projHead_shift_one, h]; rfl)
      (by rwa [isClassShape_shift]) (by rwa [isClassShape_shift])
      (goodSet_shift_at hL gv) (goodSet_shift_at (ctxLiftMap_cons_decl v hL) gw)
      (ihv hL) (ihw (ctxLiftMap_cons_decl v hL))
      (by rwa [exprSize_shift, exprSize_shift]) (by rwa [exprSize_shift, exprSize_shift])
  | @pi Γ₁ s v w h hnv gv gw _ _ hlv hlw ihv ihw =>
    intro c Γ₂ hL
    exact .pi (by rw [projHead_shift_one, h]; rfl)
      (by rwa [isClassShape_shift])
      (goodSet_shift_at hL gv) (goodSet_shift_at (ctxLiftMap_cons_decl v hL) gw)
      (ihv hL) (ihw (ctxLiftMap_cons_decl v hL))
      (by rwa [exprSize_shift, exprSize_shift]) (by rwa [exprSize_shift, exprSize_shift])
  | emptyCtx h => intro c _ hL; exact .emptyCtx fun ρ hρ ↦ h _ (hL.sat ρ hρ)

private lemma goodType_shift_at : ∀ {τ : Expr} {c : ℕ} {Γ₁ Γ₂ : Ctx},
    CtxLiftMap.{u} c Γ₁ Γ₂ → CtxParam.{u} Γ₂ → GoodType.{u} Γ₁ τ →
    GoodType.{u} Γ₂ (shift 1 c τ)
  | .setType, _, _, _, _, _, _ => trivial
  | .sub τ₁ φ, c, Γ₁, Γ₂, hL, hP, hg => by
    by_cases hc : isClassShape τ₁ = true
    · have hc' : isClassShape (shift 1 c τ₁) = true := by rwa [isClassShape_shift]
      rw [goodType_sub_iff, ite_eq_left hc] at hg
      rw [shift_sub, goodType_sub_iff, ite_eq_left hc']
      refine ⟨goodType_shift_at hL hP hg.1, fun θ hθ ↦ ?_⟩
      rw [eval_shift_dropAt (c + 1), eval_shift_dropAt (c + 1),
        ← (dropAtIso_env (c + 1) θ).1, ← (dropAtIso_env (c + 1) θ).2]
      exact hg.2 _ ((ctxLiftMap_cons_decl τ₁ hL).iso θ hθ)
    · have hnc : isClassShape (.sub τ₁ φ) = false := by
        simp [Bool.eq_false_iff.mpr hc]
      have hnc' : isClassShape (shift 1 c (.sub τ₁ φ)) = false := by rwa [isClassShape_shift]
      rw [goodType_of_not_isClassShape hnc] at hg
      rw [goodType_of_not_isClassShape hnc']
      exact ⟨goodSet_shift_at hL hg.1, setShape_shift_at hg.2 hL⟩
  | .sigma τ₁ γ, c, Γ₁, Γ₂, hL, hP, hg => by
    by_cases hc : (isClassShape τ₁ || isClassShape γ) = true
    · have hc' : (isClassShape (shift 1 c τ₁) || isClassShape (shift 1 (c + 1) γ)) = true := by
        rwa [isClassShape_shift, isClassShape_shift]
      rw [goodType_sigma_iff, ite_eq_left hc] at hg
      rw [shift_sigma, goodType_sigma_iff, ite_eq_left hc']
      have hg1 := goodType_shift_at hL hP hg.1
      have hP1 := goodType_ctxParam hP hg1
      exact ⟨hg1, hP1, goodType_shift_at (ctxLiftMap_cons_decl τ₁ hL) hP1 hg.2.2⟩
    · have hnc : isClassShape (.sigma τ₁ γ) = false := by
        simpa using Bool.eq_false_iff.mpr hc
      have hnc' : isClassShape (shift 1 c (.sigma τ₁ γ)) = false := by rwa [isClassShape_shift]
      rw [goodType_of_not_isClassShape hnc] at hg
      rw [goodType_of_not_isClassShape hnc']
      exact ⟨goodSet_shift_at hL hg.1, setShape_shift_at hg.2 hL⟩
  | .var _, c, _, _, hL, _, hg | .boolType, c, _, _, hL, _, hg | .boolLit _, c, _, _, hL, _, hg
  | .pair _ _, c, _, _, hL, _, hg | .fst _, c, _, _, hL, _, hg | .snd _, c, _, _, hL, _, hg
  | .pi _ _, c, _, _, hL, _, hg | .lam _ _, c, _, _, hL, _, hg | .app _ _, c, _, _, hL, _, hg
  | .eq _ _, c, _, _, hL, _, hg | .isoEq _ _ _, c, _, _, hL, _, hg
  | .forallE _ _, c, _, _, hL, _, hg | .existsE _ _, c, _, _, hL, _, hg
  | .notE _, c, _, _, hL, _, hg | .orE _ _, c, _, _, hL, _, hg | .andE _ _, c, _, _, hL, _, hg
  | .impE _ _, c, _, _, hL, _, hg | .iffE _ _, c, _, _, hL, _, hg
  | .theE _ _, c, _, _, hL, _, hg => by
    rw [goodType_of_not_isClassShape rfl] at hg
    rw [goodType_of_not_isClassShape (by rw [isClassShape_shift]; rfl)]
    exact ⟨goodSet_shift_at hL hg.1, setShape_shift_at hg.2 hL⟩

private lemma goodType_of_ctx_imp : ∀ {τ : Expr} {Γ₁ Γ₂ : Ctx},
    (∀ ρ : Env.{u}, Sat Γ₂ ρ → Sat Γ₁ ρ) →
    (∀ θ : IsoEnv.{u}, CtxIso Γ₂ θ → CtxIso Γ₁ θ) →
    (∀ i p, IsSortPath Γ₁ i p → IsSortPath Γ₂ i p) →
    CtxParam.{u} Γ₂ → GoodType.{u} Γ₁ τ → GoodType.{u} Γ₂ τ
  | .setType, _, _, _, _, _, _, _ => trivial
  | .sub τ₁ φ, Γ₁, Γ₂, hSat, hIso, hSort, hP, hg => by
    by_cases hc : isClassShape τ₁ = true
    · simp only [GoodType, hc, ↓reduceIte] at hg ⊢
      exact ⟨goodType_of_ctx_imp hSat hIso hSort hP hg.1,
        fun θ hθ ↦ hg.2 θ ⟨hIso _ hθ.1, hθ.2⟩⟩
    · have hnc : isClassShape (.sub τ₁ φ) = false := by
        simp [Bool.eq_false_iff.mpr hc]
      rw [goodType_of_not_isClassShape hnc] at hg ⊢
      exact ⟨goodSet_of_ctx_imp hSat hIso hSort hg.1,
        setShape_of_ctx_imp hg.2 hSat hIso hSort⟩
  | .sigma τ₁ γ, Γ₁, Γ₂, hSat, hIso, hSort, hP, hg => by
    by_cases hc : (isClassShape τ₁ || isClassShape γ) = true
    · rw [goodType_sigma_iff, ite_eq_left hc] at hg ⊢
      have hg1 := goodType_of_ctx_imp hSat hIso hSort hP hg.1
      have hP1 := goodType_ctxParam hP hg1
      refine ⟨hg1, hP1, goodType_of_ctx_imp (Γ₁ := .decl τ₁ :: Γ₁) (Γ₂ := .decl τ₁ :: Γ₂)
        (fun ρ h ↦ ⟨hSat _ h.1, h.2⟩) (fun θ h ↦ ⟨hIso _ h.1, h.2⟩) ?_ hP1 hg.2.2⟩
      intro i p hp; cases i with
      | zero => exact hp
      | succ i => exact isSortPath_decl_succ (hSort i p (isSortPath_of_decl_succ hp))
    · have hnc : isClassShape (.sigma τ₁ γ) = false := by
        simpa using Bool.eq_false_iff.mpr hc
      rw [goodType_of_not_isClassShape hnc] at hg ⊢
      exact ⟨goodSet_of_ctx_imp hSat hIso hSort hg.1,
        setShape_of_ctx_imp hg.2 hSat hIso hSort⟩
  | .var _, _, _, hSat, hIso, hSort, _, hg | .boolType, _, _, hSat, hIso, hSort, _, hg
  | .boolLit _, _, _, hSat, hIso, hSort, _, hg | .pair _ _, _, _, hSat, hIso, hSort, _, hg
  | .fst _, _, _, hSat, hIso, hSort, _, hg | .snd _, _, _, hSat, hIso, hSort, _, hg
  | .pi _ _, _, _, hSat, hIso, hSort, _, hg | .lam _ _, _, _, hSat, hIso, hSort, _, hg
  | .app _ _, _, _, hSat, hIso, hSort, _, hg | .eq _ _, _, _, hSat, hIso, hSort, _, hg
  | .isoEq _ _ _, _, _, hSat, hIso, hSort, _, hg | .forallE _ _, _, _, hSat, hIso, hSort, _, hg
  | .existsE _ _, _, _, hSat, hIso, hSort, _, hg | .notE _, _, _, hSat, hIso, hSort, _, hg
  | .orE _ _, _, _, hSat, hIso, hSort, _, hg | .andE _ _, _, _, hSat, hIso, hSort, _, hg
  | .impE _ _, _, _, hSat, hIso, hSort, _, hg | .iffE _ _, _, _, hSat, hIso, hSort, _, hg
  | .theE _ _, _, _, hSat, hIso, hSort, _, hg => by
    rw [goodType_of_not_isClassShape rfl] at hg ⊢
    exact ⟨goodSet_of_ctx_imp hSat hIso hSort hg.1,
      setShape_of_ctx_imp hg.2 hSat hIso hSort⟩

private lemma freshEnv_tail_decl {Γ : Ctx} {σ : Expr} {B : ZFSet.{u}} {ρ : Env.{u}}
    (hfr : FreshEnv (.decl σ :: Γ) B ρ) : FreshEnv Γ B ρ.tail :=
  ⟨hfr.1.1, fun i p hp y hy ↦ by
    have he : evalElem ρ (applyProjPath p (.var (i + 1))) =
        evalElem ρ.tail (applyProjPath p (.var i)) := by
      rw [evalElem_applyProjPath, evalElem_applyProjPath]; simp [Env.tail_at]
    exact hfr.2 (i + 1) p (isSortPath_decl_succ hp) y (he.symm ▸ hy)⟩

private lemma freshEnv_decl_sub {Γ : Ctx} {τ φ : Expr} {B : ZFSet.{u}} {ρ : Env.{u}}
    (hc : isClassShape τ = true) (hfr : FreshEnv (.decl (.sub τ φ) :: Γ) B ρ) :
    FreshEnv (.decl τ :: Γ) B ρ := by
  have h0 := hfr.1.2; rw [eval_sub, bttMem_semSub] at h0
  refine ⟨⟨hfr.1.1, h0.1⟩, fun i p hp y hy ↦ hfr.2 i p ?_ y hy⟩
  cases i with
  | zero =>
    obtain ⟨σ, τ', hl, hw, hst⟩ := hp
    simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
    cases p with
    | nil =>
      have h : shift 1 0 τ = τ' := by simpa using hw
      subst h
      exact ⟨shift 1 0 (.sub τ φ), shift 1 0 (.sub τ φ), rfl, rfl, hst⟩
    | cons d p =>
      exact ⟨shift 1 0 (.sub τ φ), τ', rfl, by simpa [isClassShape_shift, hc] using hw, hst⟩
  | succ i => exact isSortPath_decl_succ (isSortPath_of_decl_succ hp)

private lemma walkClassType_of_freshEnv_valSet :
    ∀ {σ : Expr} {Γ : Ctx} {ρ : Env.{u}} {q : List Bool} {A : ZFSet.{u}},
    GoodType.{u} Γ σ → FreshEnv (.decl σ :: Γ) ∅ ρ →
    followPath q (ρ 0) = valSet A →
    ∃ τ₀, walkClassType q σ = some τ₀ ∧ stripSub τ₀ = .setType := by
  intro σ
  induction σ with
  | setType =>
    intro Γ ρ q A _ hfr hval
    cases q with
    | nil => exact ⟨.setType, rfl, rfl⟩
    | cons d q =>
      have h0 := hfr.1.2; rw [eval_setType, bttMem_semSett] at h0
      obtain ⟨B, hB⟩ := h0
      rw [hB] at hval
      cases d with
      | false =>
        simp only [followPath_cons_false, fstVal_valSet] at hval
        exact False.elim (noValSet_apply noValSet_empty q A hval)
      | true =>
        simp only [followPath_cons_true, sndVal_valSet] at hval
        exact False.elim (noValSet_apply noValSet_empty q A hval)
  | sub τ φ ihτ _ =>
    intro Γ ρ q A hg hfr hval
    by_cases hc : isClassShape τ = true
    · rw [goodType_sub_iff, ite_eq_left hc] at hg
      obtain ⟨τ₀, hw, hst⟩ := ihτ hg.1 (freshEnv_decl_sub hc hfr) hval
      cases q with
      | nil =>
        have h : τ = τ₀ := by simpa using hw
        subst h
        exact ⟨.sub τ φ, rfl, hst⟩
      | cons d q => exact ⟨τ₀, by simp [hc, hw], hst⟩
    · have hnc : isClassShape (.sub τ φ) = false := by
        simp [Bool.eq_false_iff.mpr hc]
      rw [goodType_of_not_isClassShape hnc] at hg
      have hnv := (hg.1.freshNoValSet ∅ ρ.tail (freshEnv_tail_decl hfr) (ρ 0) hfr.1.2).1
      exact False.elim (noValSet_apply hnv q A hval)
  | sigma τ γ ihτ ihγ =>
    intro Γ ρ q A hg hfr hval
    by_cases hc : (isClassShape τ || isClassShape γ) = true
    · rw [goodType_sigma_iff, ite_eq_left hc] at hg
      have h0 := hfr.1.2; rw [eval_sigma, bttMem_semSigma] at h0
      obtain ⟨a, b, hab, ha, hb⟩ := h0
      cases q with
      | nil =>
        rw [hab, followPath_nil] at hval; exact False.elim (valPair_ne_valSet a b A hval)
      | cons d q =>
        cases d with
        | false =>
          rw [hab] at hval; simp only [followPath_cons_false, fstVal_valPair] at hval
          have hfr1 : FreshEnv (.decl τ :: Γ) ∅ (Env.cons a ρ.tail) := by
            refine ⟨⟨hfr.1.1, ha⟩, fun i p hp y hy ↦ ?_⟩
            cases i with
            | zero =>
              obtain ⟨_, τ', hl, hw, hst⟩ := hp
              simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
              have hp0 : IsSortPath (.decl (.sigma τ γ) :: Γ) 0 (false :: p) := by
                refine ⟨shift 1 0 (.sigma τ γ), τ', rfl, ?_, hst⟩
                simpa [isClassShape_shift, hc] using hw
              have he : evalElem ρ (applyProjPath (false :: p) (.var 0)) =
                  evalElem (Env.cons a ρ.tail) (applyProjPath p (.var 0)) := by
                rw [evalElem_applyProjPath, evalElem_applyProjPath]
                simp [hab]
              exact hfr.2 0 (false :: p) hp0 y (he.symm ▸ hy)
            | succ i =>
              have he : evalElem ρ (applyProjPath p (.var (i + 1))) =
                  evalElem (Env.cons a ρ.tail) (applyProjPath p (.var (i + 1))) := by
                rw [evalElem_applyProjPath, evalElem_applyProjPath]
                simp [Env.tail_at]
              exact hfr.2 (i + 1) p (isSortPath_decl_succ (isSortPath_of_decl_succ hp)) y
                (he.symm ▸ hy)
          obtain ⟨τ₀, hw, hst⟩ := ihτ hg.1 hfr1 hval
          exact ⟨τ₀, by simp [hc, hw], hst⟩
        | true =>
          rw [hab] at hval; simp only [followPath_cons_true, sndVal_valPair] at hval
          have hfr2 : FreshEnv (.decl γ :: .decl τ :: Γ) ∅ (Env.cons b (Env.cons a ρ.tail)) := by
            refine ⟨⟨⟨hfr.1.1, ha⟩, hb⟩, fun i p hp y hy ↦ ?_⟩
            match i with
            | 0 =>
              obtain ⟨_, τ', hl, hw, hst⟩ := hp
              simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
              rw [walkClassType_shift] at hw
              cases hw₀ : walkClassType p γ with
              | none => rw [hw₀] at hw; cases hw
              | some τ₁ =>
                rw [hw₀, Option.map_some, Option.some.injEq] at hw; subst hw
                rw [stripSub_shift] at hst
                have hst₁ : stripSub τ₁ = .setType := by
                  cases h' : stripSub τ₁ with
                  | setType => rfl
                  | _ => rw [h'] at hst; cases hst
                have hp0 : IsSortPath (.decl (.sigma τ γ) :: Γ) 0 (true :: p) := by
                  refine ⟨shift 1 0 (.sigma τ γ), shift 1 (1 + p.count true) τ₁, rfl, ?_, ?_⟩
                  · simp [isClassShape_shift, hc, walkClassType_shift, hw₀]
                  · rw [stripSub_shift, hst₁]; rfl
                have he : evalElem ρ (applyProjPath (true :: p) (.var 0)) =
                    evalElem (Env.cons b (Env.cons a ρ.tail)) (applyProjPath p (.var 0)) := by
                  rw [evalElem_applyProjPath, evalElem_applyProjPath]
                  simp [hab]
                exact hfr.2 0 (true :: p) hp0 y (he.symm ▸ hy)
            | 1 =>
              have hp1 := isSortPath_of_decl_succ hp
              obtain ⟨_, τ', hl, hw, hst⟩ := hp1
              simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
              have hp0 : IsSortPath (.decl (.sigma τ γ) :: Γ) 0 (false :: p) := by
                refine ⟨shift 1 0 (.sigma τ γ), τ', rfl, ?_, hst⟩
                simpa [isClassShape_shift, hc] using hw
              have he : evalElem ρ (applyProjPath (false :: p) (.var 0)) =
                  evalElem (Env.cons b (Env.cons a ρ.tail)) (applyProjPath p (.var 1)) := by
                rw [evalElem_applyProjPath, evalElem_applyProjPath]
                simp [hab]
              exact hfr.2 0 (false :: p) hp0 y (he.symm ▸ hy)
            | i + 2 =>
              have hp' := isSortPath_of_decl_succ (isSortPath_of_decl_succ hp)
              have he : evalElem ρ (applyProjPath p (.var (i + 1))) =
                  evalElem (Env.cons b (Env.cons a ρ.tail)) (applyProjPath p (.var (i + 2))) := by
                rw [evalElem_applyProjPath, evalElem_applyProjPath]
                simp [Env.tail_at]
              exact hfr.2 (i + 1) p (isSortPath_decl_succ hp') y (he.symm ▸ hy)
          obtain ⟨τ₀, hw, hst⟩ := ihγ hg.2.2 hfr2 hval
          exact ⟨τ₀, by simp [hc, hw], hst⟩
    · have hnc : isClassShape (.sigma τ γ) = false := by
        simpa using Bool.eq_false_iff.mpr hc
      rw [goodType_of_not_isClassShape hnc] at hg
      have hnv := (hg.1.freshNoValSet ∅ ρ.tail (freshEnv_tail_decl hfr) (ρ 0) hfr.1.2).1
      exact False.elim (noValSet_apply hnv q A hval)
  | _ =>
    intro Γ ρ q A hg hfr hval
    rw [goodType_of_not_isClassShape rfl] at hg
    have hnv := (hg.1.freshNoValSet ∅ ρ.tail (freshEnv_tail_decl hfr) (ρ 0) hfr.1.2).1
    exact False.elim (noValSet_apply hnv q A hval)

end ContextLiftAndLookup

section StageInduction

/-- Stage-`k` induction invariant for the Fundamental Theorem of Parametricity and general
well-formed substitution. -/
structure ParamAt (k : ℕ) : Prop where
  ctx : ∀ {Γ}, WfAt.{u} k (.ctx Γ) → CtxParam.{u} Γ
  classParam : ∀ {Γ σ}, IsClassFrom (WfAt.{u} k) Γ σ → CtxParam.{u} (.decl σ :: Γ)
  setGood : ∀ {Γ s}, SemSetFrom.{u} (WfAt.{u} k) Γ s →
    GoodSet.{u} Γ s ∧ SetShape.{u} Γ s
  elemParam : ∀ {Γ e σ}, IsTypeFrom.{u} (WfAt.{u} k) Γ σ → HasTypeFrom.{u} (WfAt.{u} k) Γ e σ →
    ∀ θ : IsoEnv.{u}, CtxIso Γ θ → TypeIso θ σ (isoOfTerm θ e σ)
  substEval : ∀ {Γ₀ Γ_ext : Ctx} {σ u e : Expr} {d : ℕ} {ρ₀ ρ' : Env.{u}},
    WfAt.{u} k (.expr Γ_ext e) →
    Sat Γ₀ ρ₀ → Sat Γ_ext (Env.insertAt d (evalElem ρ₀ u) ρ') →
    (∀ j, ρ' (d + j) = ρ₀ j) →
    isClassShape u = false →
    (∀ p τ₀, walkClassType p σ = some τ₀ → stripSub τ₀ = .setType →
      GoodSet.{u} Γ₀ (applyProjPath p u)) →
    (∀ p, IsSortPath Γ_ext d p →
      ∃ τ₀, walkClassType p σ = some τ₀ ∧ stripSub τ₀ = .setType) →
    eval ρ' (psubst (substAt d u) e) = eval (Env.insertAt d (evalElem ρ₀ u) ρ') e

theorem paramAt_bool_eq {k : ℕ} (ih : ParamAt.{u} k)
    {Γ₀ : Ctx} {φ₀ : Expr} (hφ : HasTypeFrom.{u} (WfAt.{u} k) Γ₀ φ₀ .boolType)
    {θ : IsoEnv.{u}} (hθ : CtxIso Γ₀ θ) : eval θ.env₁ φ₀ = eval θ.env₂ φ₀ := by
  have ht := ih.elemParam (isTypeFrom_boolType hφ.2.2.1) hφ θ hθ
  rw [isoOfTerm_of_not_isClassShape rfl, typeIso_of_not_isClassShape rfl] at ht
  obtain ⟨v₁, v₂, hfx, _, _, htr⟩ := ht
  simp only [IsoTree.fixed.injEq] at hfx
  rw [evalTransport_boolType θ rfl] at htr
  have hnc : isClassShape φ₀ = false := by
    by_contra hc
    have hc' : isClassShape φ₀ = true := by cases h' : isClassShape φ₀ <;> simp_all
    have his := eval_isCls_eq_isClassShape φ₀ θ.env₁
    rw [hc'] at his
    cases hev : eval θ.env₁ φ₀ with
    | elem _ => rw [hev] at his; simp at his
    | cls _ =>
      have hm := hφ.2.2.2 θ.env₁ (ctxIso_sat hθ).1
      simp only [evalElem_eq_toElem, hev, SemVal.toElem_cls, eval_boolType, bttMem_semBool] at hm
      obtain ⟨b, hb⟩ := hm; exact valBool_ne_empty b hb.symm
  rw [eval_eq_elem_of_not_isClassShape hnc, eval_eq_elem_of_not_isClassShape hnc]
  exact congrArg SemVal.elem (by rw [hfx.1, hfx.2, htr])

theorem paramAt_goodType {k : ℕ} (ih : ParamAt.{u} k) :
    ∀ {Γ : Ctx} {σ : Expr}, IsTypeFrom.{u} (WfAt.{u} k) Γ σ → GoodType.{u} Γ σ := by
  intro Γ σ hσ
  by_cases hc : isClassShape σ = true
  · cases σ with
    | setType => trivial
    | sub τ φ =>
      rw [isClassShape_sub] at hc
      rw [goodType_sub_iff, ite_eq_left hc]
      have hwf : WfAt.{u} k (.expr Γ (.sub τ φ)) := by rcases hσ with h | h <;> exact h.2.1
      cases k with
      | zero => exact False.elim hwf
      | succ k' =>
        have hτ : IsTypeFrom.{u} (WfAt.{u} (k' + 1)) Γ τ :=
          isTypeFrom_mono (wfAt_mono (Nat.le_succ k')) hwf.1
        have hφ : HasTypeFrom.{u} (WfAt.{u} (k' + 1)) (.decl τ :: Γ) φ .boolType :=
          hasTypeFrom_mono (wfAt_mono (Nat.le_succ k')) hwf.2
        exact ⟨paramAt_goodType ih hτ, fun θ hθ ↦ paramAt_bool_eq ih hφ hθ⟩
    | sigma τ γ =>
      rw [isClassShape_sigma] at hc
      rw [goodType_sigma_iff, ite_eq_left hc]
      have hwf : WfAt.{u} k (.expr Γ (.sigma τ γ)) := by rcases hσ with h | h <;> exact h.2.1
      cases k with
      | zero => exact False.elim hwf
      | succ k' =>
        have hτ : IsTypeFrom.{u} (WfAt.{u} (k' + 1)) Γ τ :=
          isTypeFrom_mono (wfAt_mono (Nat.le_succ k')) hwf.1
        have hγ : IsTypeFrom.{u} (WfAt.{u} (k' + 1)) (.decl τ :: Γ) γ :=
          isTypeFrom_mono (wfAt_mono (Nat.le_succ k')) hwf.2
        have hctx : WfAt.{u} (k' + 1) (.ctx (.decl τ :: Γ)) := hwf.1
        exact ⟨paramAt_goodType ih hτ, ih.ctx hctx, paramAt_goodType ih hγ⟩
    | _ => cases hc
  · have hnc : isClassShape σ = false := Bool.eq_false_iff.mpr hc
    rw [goodType_of_not_isClassShape hnc]
    rcases hσ with hset | hcls
    · exact ih.setGood ⟨hset.1, hset.2.1, hset.2.2.2⟩
    · exact absurd hcls.2.2 hc

theorem paramAt_ctx_step {k : ℕ} (ih : ParamAt.{u} k) :
    ∀ {Γ : Ctx}, WfAt.{u} (k + 1) (.ctx Γ) → CtxParam.{u} Γ
  | [], _ => ctxParam_nil
  | .decl σ :: Γ, h => by
    rcases h with hset | hcls
    · by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
      · obtain ⟨ρ, hρ⟩ := hSat
        have hnc := isClassShape_false_of_bttMem_setType (hset.2.2.2 ρ hρ)
        exact ctxParam_decl_set (ih.ctx hset.1) (ih.setGood ⟨hset.1, hset.2.1, hset.2.2.2⟩).1 hnc
      · exact ctxParam_of_not_sat fun ⟨ρ, hρ⟩ ↦ hSat ⟨ρ.tail, hρ.1⟩
    · exact ih.classParam hcls
  | .assume φ :: Γ, h =>
    ctxParam_assume (ih.ctx h.1) (fun θ hθ ↦ paramAt_bool_eq ih h hθ)

theorem paramAt_classParam_step {k : ℕ} (ih : ParamAt.{u} k) :
    ∀ {Γ : Ctx} {σ : Expr}, IsClassFrom (WfAt.{u} (k + 1)) Γ σ → CtxParam.{u} (.decl σ :: Γ) := by
  intro Γ σ ⟨hΓ, hwf, hc⟩
  cases σ with
  | setType => exact ctxParam_decl_setType (paramAt_ctx_step ih hΓ)
  | sub τ φ =>
    rw [isClassShape_sub] at hc
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · obtain ⟨ρ, hρ⟩ := hSat
      have hτc : IsClassFrom (WfAt.{u} k) Γ τ := by
        rcases hwf.1 with hset | hcls
        · exact absurd hc (by rw [isClassShape_false_of_bttMem_setType (hset.2.2.2 ρ hρ)]; decide)
        · exact hcls
      exact ctxParam_decl_sub (ih.classParam hτc) hc (fun θ hθ ↦ paramAt_bool_eq ih hwf.2 hθ)
    · exact ctxParam_of_not_sat fun ⟨ρ, hρ⟩ ↦ hSat ⟨ρ.tail, hρ.1⟩
  | sigma τ γ =>
    rw [isClassShape_sigma] at hc
    exact ctxParam_decl_sigma (paramAt_ctx_step ih hwf.2) hc
  | _ => cases hc

private lemma paramAt_lookupVar_isSortPath {k : ℕ} (ih : ParamAt.{u} k) :
    ∀ {Γ : Ctx} {i : ℕ} {q : List Bool} {ρ : Env.{u}} {A : ZFSet.{u}},
    WfAt.{u} (k + 1) (.ctx Γ) → (lookupVar Γ i).isSome = true →
    FreshEnv Γ ∅ ρ → followPath q (ρ i) = valSet A → IsSortPath Γ i q := by
  intro Γ; induction Γ with
  | nil => intro _ _ _ _ _ hl; simp at hl
  | cons entry Γ ihΓ =>
    intro i q ρ A hΓ hl hfr hval
    cases entry with
    | assume φ =>
      have hΓ' : WfAt.{u} (k + 1) (.ctx Γ) := wfAt_mono (Nat.le_succ k) _ hΓ.1
      have hfr' : FreshEnv Γ ∅ ρ := ⟨hfr.1.1, fun j p hp ↦ hfr.2 j p (isSortPath_assume hp)⟩
      exact isSortPath_assume (ihΓ hΓ' hl hfr' hval)
    | decl σ =>
      cases i with
      | zero =>
        obtain ⟨τ₀, hw, hst⟩ :=
          walkClassType_of_freshEnv_valSet (paramAt_goodType ih hΓ) hfr hval
        refine ⟨shift 1 0 σ, shift 1 (0 + q.count true) τ₀, rfl, ?_, ?_⟩
        · rw [walkClassType_shift, hw]; rfl
        · rw [stripSub_shift, hst]; rfl
      | succ i =>
        have hΓ' : WfAt.{u} (k + 1) (.ctx Γ) := by
          rcases hΓ with h1 | h1 <;> exact wfAt_mono (Nat.le_succ k) _ h1.1
        have hl' : (lookupVar Γ i).isSome = true := by simpa using hl
        exact isSortPath_decl_succ (ihΓ hΓ' hl' (freshEnv_tail_decl hfr) hval)

theorem paramAt_goodType_of_lookupVar {k : ℕ} (ih : ParamAt.{u} k) :
    ∀ {Γ : Ctx} {i : ℕ} {τ : Expr},
    WfAt.{u} (k + 1) (.ctx Γ) → lookupVar Γ i = some τ → GoodType.{u} Γ τ := by
  intro Γ; induction Γ with
  | nil => intro _ _ _ hl; simp at hl
  | cons entry Γ ihΓ =>
    intro i τ hΓ hl
    cases entry with
    | assume φ =>
      have hΓ' : WfAt.{u} (k + 1) (.ctx Γ) := wfAt_mono (Nat.le_succ k) _ hΓ.1
      exact goodType_of_ctx_imp (fun _ h ↦ h.1) (fun _ h ↦ h.1)
        (fun _ _ h ↦ isSortPath_assume h) (paramAt_ctx_step ih hΓ) (ihΓ hΓ' hl)
    | decl σ =>
      cases i with
      | zero =>
        simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
        exact goodType_shift_at (ctxLiftMap_decl_zero Γ σ) (paramAt_ctx_step ih hΓ)
          (paramAt_goodType ih hΓ)
      | succ i =>
        simp only [lookupVar_cons_decl_succ, Option.map_eq_some_iff] at hl
        obtain ⟨τ₀, hl₀, rfl⟩ := hl
        have hΓ' : WfAt.{u} (k + 1) (.ctx Γ) := by
          rcases hΓ with h1 | h1 <;> exact wfAt_mono (Nat.le_succ k) _ h1.1
        exact goodType_shift_at (ctxLiftMap_decl_zero Γ σ) (paramAt_ctx_step ih hΓ)
          (ihΓ hΓ' hl₀)

theorem paramAt_proj_setGood {k : ℕ} (ih : ParamAt.{u} k) :
    ∀ (p : Expr) (q : List Bool) {Γ : Ctx},
    WfAt.{u} (k + 1) (.ctx Γ) → WfAt.{u} (k + 1) (.expr Γ p) →
    (∀ ρ : Env.{u}, Sat Γ ρ → bttMem (followPath q (evalElem ρ p)) (eval ρ .setType)) →
    GoodSet.{u} Γ (applyProjPath q p) ∧ SetShape.{u} Γ (applyProjPath q p) := by
  intro p
  induction p with
  | var i =>
    intro q Γ hΓ hp hmem
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · obtain ⟨ρ₀, hρ₀⟩ := hSat
      obtain ⟨θf, _, _, hfr⟩ := ctxParam_exists_fresh (paramAt_ctx_step ih hΓ) hρ₀ ∅
      have hm := hmem θf.env₂ hfr.1
      rw [eval_setType, bttMem_semSett] at hm
      obtain ⟨A, hA⟩ := hm
      have hsp := paramAt_lookupVar_isSortPath ih hΓ hp.2 hfr
        (by simpa using hA)
      exact ⟨goodSet_sortPath hsp, .sortPath (projHead_applyProjPath_var q i) hsp⟩
    · exact ⟨goodSet_of_not_sat hSat, .emptyCtx fun ρ hρ ↦ hSat ⟨ρ, hρ⟩⟩
  | setType =>
    intro q Γ hΓ _ hmem
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · obtain ⟨ρ₀, hρ₀⟩ := hSat
      have hm := hmem ρ₀ hρ₀
      have he : evalElem ρ₀ .setType = ∅ := by
        have hcls := semSett_isCls.{u}
        cases h' : semSett.{u} with
        | elem _ => rw [h'] at hcls; simp at hcls
        | cls _ => simp [evalElem_eq_toElem, eval_setType, h']
      rw [he] at hm
      exact False.elim (not_bttMem_setType_of_noValSet (noValSet_followPath q noValSet_empty) hm)
    · exact ⟨goodSet_of_not_sat hSat, .emptyCtx fun ρ hρ ↦ hSat ⟨ρ, hρ⟩⟩
  | boolType =>
    intro q Γ hΓ _ hmem
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · cases q with
      | nil => exact ⟨goodSet_boolType Γ, .boolType rfl⟩
      | cons d q =>
        obtain ⟨ρ₀, hρ₀⟩ := hSat
        have hm := hmem ρ₀ hρ₀
        obtain ⟨S, hS⟩ := (bttMem_semSett _).mp semBool_mem_semSett.{u}
        have he : evalElem ρ₀ .boolType = valSet S := by
          simp [evalElem_eq_toElem, eval_boolType, hS]
        rw [he] at hm
        cases d with
        | false =>
          simp only [followPath_cons_false, fstVal_valSet] at hm
          exact False.elim
            (not_bttMem_setType_of_noValSet (noValSet_followPath q noValSet_empty) hm)
        | true =>
          simp only [followPath_cons_true, sndVal_valSet] at hm
          exact False.elim
            (not_bttMem_setType_of_noValSet (noValSet_followPath q noValSet_empty) hm)
    · exact ⟨goodSet_of_not_sat hSat, .emptyCtx fun ρ hρ ↦ hSat ⟨ρ, hρ⟩⟩
  | boolLit b =>
    intro q Γ _ _ hmem
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · obtain ⟨ρ₀, hρ₀⟩ := hSat
      have hm := hmem ρ₀ hρ₀
      have he : evalElem ρ₀ (.boolLit b) = valBool b := by simp
      rw [he] at hm
      exact False.elim
        (not_bttMem_setType_of_noValSet (noValSet_followPath q (noValSet_valBool b)) hm)
    · exact ⟨goodSet_of_not_sat hSat, .emptyCtx fun ρ hρ ↦ hSat ⟨ρ, hρ⟩⟩
  | sigma v w _ _ =>
    intro q Γ hΓ hp hmem
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · obtain ⟨ρ₀, hρ₀⟩ := hSat
      by_cases hc : (isClassShape v || isClassShape w) = true
      · have hm := hmem ρ₀ hρ₀
        have his := eval_isCls_eq_isClassShape (.sigma v w) ρ₀
        rw [isClassShape_sigma, hc] at his
        cases hev : eval ρ₀ (.sigma v w) with
        | elem _ => rw [hev] at his; simp at his
        | cls _ =>
          have he : evalElem ρ₀ (.sigma v w) = ∅ := by simp [evalElem_eq_toElem, hev]
          rw [he] at hm
          exact False.elim
            (not_bttMem_setType_of_noValSet (noValSet_followPath q noValSet_empty) hm)
      · have hnv : isClassShape v = false := by
          cases hv : isClassShape v <;> simp_all
        have hnw : isClassShape w = false := by
          cases hw : isClassShape w <;> simp_all
        have hvSet : HasTypeFrom.{u} (WfAt.{u} k) Γ v .setType :=
          hp.1.elim id fun h ↦ absurd h.2.2 (by rw [hnv]; decide)
        have hwSet : HasTypeFrom.{u} (WfAt.{u} k) (.decl v :: Γ) w .setType :=
          hp.2.elim id fun h ↦ absurd h.2.2 (by rw [hnw]; decide)
        obtain ⟨gv, sv⟩ := ih.setGood ⟨hvSet.1, hvSet.2.1, hvSet.2.2.2⟩
        obtain ⟨gw, sw⟩ := ih.setGood ⟨hwSet.1, hwSet.2.1, hwSet.2.2.2⟩
        have hgs := goodSet_sigma gv gw hnv hnw
        cases q with
        | nil =>
          exact ⟨hgs, .sigma rfl hnv hnw gv gw sv sw
            (show exprSize v < exprSize (.sigma v w) by simp)
            (show exprSize w < exprSize (.sigma v w) by simp)⟩
        | cons d q =>
          have hm := hmem ρ₀ hρ₀
          have hset := hgs.isSet ρ₀ hρ₀; rw [bttMem_semSett] at hset
          obtain ⟨S, hS⟩ := hset
          rw [hS] at hm
          cases d with
          | false =>
            simp only [followPath_cons_false, fstVal_valSet] at hm
            exact False.elim
              (not_bttMem_setType_of_noValSet (noValSet_followPath q noValSet_empty) hm)
          | true =>
            simp only [followPath_cons_true, sndVal_valSet] at hm
            exact False.elim
              (not_bttMem_setType_of_noValSet (noValSet_followPath q noValSet_empty) hm)
    · exact ⟨goodSet_of_not_sat hSat, .emptyCtx fun ρ hρ ↦ hSat ⟨ρ, hρ⟩⟩
  | pair u w ihu ihw =>
    intro q Γ hΓ hp hmem
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · obtain ⟨σ₀, τ₀, _, _, hu, hw⟩ := hp
      cases q with
      | nil =>
        obtain ⟨ρ₀, hρ₀⟩ := hSat
        have hm := hmem ρ₀ hρ₀
        rw [eval_setType, bttMem_semSett] at hm
        obtain ⟨A, hA⟩ := hm
        simp only [followPath_nil, evalElem_eq_toElem, eval_pair, SemVal.toElem_elem] at hA
        exact False.elim (valPair_ne_valSet _ _ A hA)
      | cons d q =>
        cases d with
        | false =>
          have hmem' : ∀ ρ : Env.{u}, Sat Γ ρ →
              bttMem (followPath q (evalElem ρ u)) (eval ρ .setType) := fun ρ hρ ↦ by
            simpa using hmem ρ hρ
          obtain ⟨gu, su⟩ := ihu q hΓ (wfAt_mono (Nat.le_succ k) _ hu.2.1) hmem'
          have hph : projHead (applyProjPath (false :: q) (.pair u w)) =
              projHead (applyProjPath q u) :=
            projHead_applyProjPath_eq q (by rw [projHead_fst, projHead_pair])
          have hev : ∀ ρ : Env.{u}, Sat Γ ρ →
              eval ρ (applyProjPath (false :: q) (.pair u w)) = eval ρ (applyProjPath q u) := by
            intro ρ hρ
            have hnc1 : isClassShape (applyProjPath (false :: q) (.pair u w)) = false :=
              isClassShape_false_of_bttMem_setType
                (by rw [evalElem_applyProjPath]; exact hmem ρ hρ)
            have hnc2 : isClassShape (applyProjPath q u) = false :=
              isClassShape_false_of_bttMem_setType
                (by rw [evalElem_applyProjPath]; exact hmem' ρ hρ)
            rw [eval_eq_elem_of_not_isClassShape hnc1, eval_eq_elem_of_not_isClassShape hnc2,
              evalElem_applyProjPath, evalElem_applyProjPath]
            simp
          have hle : exprSize (applyProjPath q u) ≤
              exprSize (applyProjPath (false :: q) (.pair u w)) := by
            simp [exprSize_applyProjPath]; omega
          exact ⟨goodSet_of_projHead_eval_eq hph hev gu, setShape_of_projHead_eq hph hle su⟩
        | true =>
          have hmem' : ∀ ρ : Env.{u}, Sat Γ ρ →
              bttMem (followPath q (evalElem ρ w)) (eval ρ .setType) := fun ρ hρ ↦ by
            simpa using hmem ρ hρ
          obtain ⟨gw, sw⟩ := ihw q hΓ (wfAt_mono (Nat.le_succ k) _ hw.2.1) hmem'
          have hph : projHead (applyProjPath (true :: q) (.pair u w)) =
              projHead (applyProjPath q w) :=
            projHead_applyProjPath_eq q (by rw [projHead_snd, projHead_pair])
          have hev : ∀ ρ : Env.{u}, Sat Γ ρ →
              eval ρ (applyProjPath (true :: q) (.pair u w)) = eval ρ (applyProjPath q w) := by
            intro ρ hρ
            have hnc1 : isClassShape (applyProjPath (true :: q) (.pair u w)) = false :=
              isClassShape_false_of_bttMem_setType
                (by rw [evalElem_applyProjPath]; exact hmem ρ hρ)
            have hnc2 : isClassShape (applyProjPath q w) = false :=
              isClassShape_false_of_bttMem_setType
                (by rw [evalElem_applyProjPath]; exact hmem' ρ hρ)
            rw [eval_eq_elem_of_not_isClassShape hnc1, eval_eq_elem_of_not_isClassShape hnc2,
              evalElem_applyProjPath, evalElem_applyProjPath]
            simp
          have hle : exprSize (applyProjPath q w) ≤
              exprSize (applyProjPath (true :: q) (.pair u w)) := by
            simp [exprSize_applyProjPath]; omega
          exact ⟨goodSet_of_projHead_eval_eq hph hev gw, setShape_of_projHead_eq hph hle sw⟩
    · exact ⟨goodSet_of_not_sat hSat, .emptyCtx fun ρ hρ ↦ hSat ⟨ρ, hρ⟩⟩
  | fst e ihe =>
    intro q Γ hΓ hp hmem
    obtain ⟨_, _, _, _, he⟩ := hp
    exact ihe (false :: q) hΓ (wfAt_mono (Nat.le_succ k) _ he.2.1) fun ρ hρ ↦ by
      simpa using hmem ρ hρ
  | snd e ihe =>
    intro q Γ hΓ hp hmem
    obtain ⟨_, _, _, _, he⟩ := hp
    exact ihe (true :: q) hΓ (wfAt_mono (Nat.le_succ k) _ he.2.1) fun ρ hρ ↦ by
      simpa using hmem ρ hρ
  | pi v w _ _ =>
    intro q Γ hΓ hp hmem
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · obtain ⟨ρ₀, hρ₀⟩ := hSat
      have hnv := isClassShape_false_of_bttMem_setType (hp.1.2.2.2 ρ₀ hρ₀)
      obtain ⟨gv, sv⟩ := ih.setGood ⟨hp.1.1, hp.1.2.1, hp.1.2.2.2⟩
      obtain ⟨gw, sw⟩ := ih.setGood ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2⟩
      have hgs := goodSet_pi gv gw hnv (paramAt_ctx_step ih hΓ).symm
      cases q with
      | nil =>
        exact ⟨hgs, .pi rfl hnv gv gw sv sw
          (show exprSize v < exprSize (.pi v w) by simp)
          (show exprSize w < exprSize (.pi v w) by simp)⟩
      | cons d q =>
        have hm := hmem ρ₀ hρ₀
        have hset := hgs.isSet ρ₀ hρ₀; rw [bttMem_semSett] at hset
        obtain ⟨S, hS⟩ := hset
        rw [hS] at hm
        cases d with
        | false =>
          simp only [followPath_cons_false, fstVal_valSet] at hm
          exact False.elim
            (not_bttMem_setType_of_noValSet (noValSet_followPath q noValSet_empty) hm)
        | true =>
          simp only [followPath_cons_true, sndVal_valSet] at hm
          exact False.elim
            (not_bttMem_setType_of_noValSet (noValSet_followPath q noValSet_empty) hm)
    · exact ⟨goodSet_of_not_sat hSat, .emptyCtx fun ρ hρ ↦ hSat ⟨ρ, hρ⟩⟩
  | lam s body _ _ =>
    intro q Γ _ _ hmem
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · obtain ⟨ρ₀, hρ₀⟩ := hSat
      have hm := hmem ρ₀ hρ₀
      simp only [evalElem_eq_toElem, eval_lam, SemVal.toElem_elem] at hm
      have hmf : mkFunVal (unSetVal (evalElem ρ₀ s)) (fun a ↦ evalElem (Env.cons a ρ₀) body) ∈
          semPiSet (unSetVal (evalElem ρ₀ s)) (fun a ↦ {evalElem (Env.cons a ρ₀) body}) :=
        mkFunVal_mem_semPiSet.mpr fun _ _ ↦ ZFSet.mem_singleton.mpr rfl
      obtain ⟨g, hg, _⟩ := mem_semPiSet.mp hmf
      simp only [evalElem_eq_toElem] at hg; rw [hg] at hm
      exact False.elim
        (not_bttMem_setType_of_noValSet (noValSet_followPath q (noValSet_valFun g)) hm)
    · exact ⟨goodSet_of_not_sat hSat, .emptyCtx fun ρ hρ ↦ hSat ⟨ρ, hρ⟩⟩
  | app f a _ _ =>
    intro q Γ hΓ hp hmem
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · obtain ⟨ρ₀, hρ₀⟩ := hSat
      obtain ⟨s, u, hs, hu, hf, ha⟩ := hp
      obtain ⟨θf, _, _, hfr⟩ := ctxParam_exists_fresh (paramAt_ctx_step ih hΓ) hρ₀ ∅
      have hns := isClassShape_false_of_bttMem_setType (hs.2.2.2 θf.env₂ hfr.1)
      obtain ⟨gs, _⟩ := ih.setGood ⟨hs.1, hs.2.1, hs.2.2.2⟩
      obtain ⟨gu, _⟩ := ih.setGood ⟨hu.1, hu.2.1, hu.2.2.2⟩
      have haf := ha.2.2.2 θf.env₂ hfr.1
      have hff := hf.2.2.2 θf.env₂ hfr.1
      rw [eval_pi, bttMem_valSet] at hff
      have hau := (bttMem_iff_mem_unSetVal (gs.isSet _ hfr.1) _).mp haf
      have happ_u := appVal_mem_of_mem_semPiSet hff hau
      have happ_m : bttMem (evalElem θf.env₂ (.app f a))
          (eval (Env.cons (evalElem θf.env₂ a) θf.env₂) u) := by
        simpa using
          (bttMem_iff_mem_unSetVal (gu.isSet _ (sat_cons_decl.mpr ⟨hfr.1, haf⟩)) _).mpr happ_u
      have hfr' : FreshEnv (.decl s :: Γ) ∅ (Env.cons (evalElem θf.env₂ a) θf.env₂) := by
        refine ⟨sat_cons_decl.mpr ⟨hfr.1, haf⟩, fun i p hsp ↦ ?_⟩
        cases i with
        | zero => exact False.elim (not_isSortPath_decl_zero_of_not_isClassShape hns hsp)
        | succ i =>
          have he : evalElem (Env.cons (evalElem θf.env₂ a) θf.env₂)
              (applyProjPath p (.var (i + 1))) = evalElem θf.env₂ (applyProjPath p (.var i)) := by
            rw [evalElem_applyProjPath, evalElem_applyProjPath]; simp
          rw [he]; exact hfr.2 i p (isSortPath_of_decl_succ hsp)
      have hnv := (gu.freshNoValSet ∅ _ hfr' _ happ_m).1
      exact False.elim (not_bttMem_setType_of_noValSet (noValSet_followPath q hnv) (hmem _ hfr.1))
    · exact ⟨goodSet_of_not_sat hSat, .emptyCtx fun ρ hρ ↦ hSat ⟨ρ, hρ⟩⟩
  | sub τ φ _ _ =>
    intro q Γ hΓ hp hmem
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · obtain ⟨ρ₀, hρ₀⟩ := hSat
      by_cases hc : isClassShape τ = true
      · have hm := hmem ρ₀ hρ₀
        have his := eval_isCls_eq_isClassShape (.sub τ φ) ρ₀
        rw [isClassShape_sub, hc] at his
        cases hev : eval ρ₀ (.sub τ φ) with
        | elem _ => rw [hev] at his; simp at his
        | cls _ =>
          have he : evalElem ρ₀ (.sub τ φ) = ∅ := by simp [evalElem_eq_toElem, hev]
          rw [he] at hm
          exact False.elim
            (not_bttMem_setType_of_noValSet (noValSet_followPath q noValSet_empty) hm)
      · have hnc : isClassShape τ = false := Bool.eq_false_iff.mpr hc
        have hτSet : HasTypeFrom.{u} (WfAt.{u} k) Γ τ .setType :=
          hp.1.elim id fun h ↦ absurd h.2.2 hc
        obtain ⟨gτ, sτ⟩ := ih.setGood ⟨hτSet.1, hτSet.2.1, hτSet.2.2.2⟩
        have hgs := goodSet_sub gτ hnc (fun θ hθ ↦ paramAt_bool_eq ih hp.2 hθ)
        cases q with
        | nil =>
          exact ⟨hgs, setShape_of_projHead_eq (t := τ) (projHead_sub τ φ)
            (show exprSize τ ≤ exprSize (.sub τ φ) by simp; omega) sτ⟩
        | cons d q =>
          have hm := hmem ρ₀ hρ₀
          have hset := hgs.isSet ρ₀ hρ₀; rw [bttMem_semSett] at hset
          obtain ⟨S, hS⟩ := hset
          rw [hS] at hm
          cases d with
          | false =>
            simp only [followPath_cons_false, fstVal_valSet] at hm
            exact False.elim
              (not_bttMem_setType_of_noValSet (noValSet_followPath q noValSet_empty) hm)
          | true =>
            simp only [followPath_cons_true, sndVal_valSet] at hm
            exact False.elim
              (not_bttMem_setType_of_noValSet (noValSet_followPath q noValSet_empty) hm)
    · exact ⟨goodSet_of_not_sat hSat, .emptyCtx fun ρ hρ ↦ hSat ⟨ρ, hρ⟩⟩
  | eq _ _ _ _ | isoEq _ _ _ _ _ _ | forallE _ _ _ _ | existsE _ _ _ _
  | notE _ _ | orE _ _ _ _ | andE _ _ _ _ | impE _ _ _ _ | iffE _ _ _ _ =>
    intro q Γ _ _ hmem
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · obtain ⟨ρ₀, hρ₀⟩ := hSat
      have hm := hmem ρ₀ hρ₀
      simp only [evalElem_eq_toElem, eval_eq, eval_isoEq, eval_forallE, eval_existsE, eval_notE,
        eval_orE, eval_andE, eval_impE, eval_iffE, SemVal.toElem_elem] at hm
      obtain ⟨b, hb⟩ := (mem_semBoolSet _).mp (valProp_mem_semBoolSet _)
      rw [hb] at hm
      exact False.elim
        (not_bttMem_setType_of_noValSet (noValSet_followPath q (noValSet_valBool b)) hm)
    · exact ⟨goodSet_of_not_sat hSat, .emptyCtx fun ρ hρ ↦ hSat ⟨ρ, hρ⟩⟩
  | theE s φ _ _ =>
    intro q Γ hΓ hp hmem
    by_cases hSat : ∃ ρ : Env.{u}, Sat Γ ρ
    · obtain ⟨ρ₀, hρ₀⟩ := hSat
      obtain ⟨hs, _, huniq⟩ := hp
      obtain ⟨θf, _, _, hfr⟩ := ctxParam_exists_fresh (paramAt_ctx_step ih hΓ) hρ₀ ∅
      obtain ⟨gs, _⟩ := ih.setGood ⟨hs.1, hs.2.1, hs.2.2.2⟩
      obtain ⟨a, ⟨ha, hφa⟩, _⟩ := huniq θf.env₂ hfr.1
      have hspec := theVal_spec (P := fun x ↦ bttMem x (eval θf.env₂ s) ∧
        eval (Env.cons x θf.env₂) φ = .elem (valBool true)) ⟨a, ha, hφa⟩
      have hthe : bttMem (evalElem θf.env₂ (.theE s φ)) (eval θf.env₂ s) := by
        simpa [evalElem_eq_toElem, eval_theE] using hspec.1
      have hnv := (gs.freshNoValSet ∅ _ hfr _ hthe).1
      exact False.elim (not_bttMem_setType_of_noValSet (noValSet_followPath q hnv) (hmem _ hfr.1))
    · exact ⟨goodSet_of_not_sat hSat, .emptyCtx fun ρ hρ ↦ hSat ⟨ρ, hρ⟩⟩

theorem paramAt_goodType_step {k : ℕ} (ih : ParamAt.{u} k) :
    ∀ {Γ : Ctx} {σ : Expr}, IsTypeFrom.{u} (WfAt.{u} (k + 1)) Γ σ → GoodType.{u} Γ σ := by
  intro Γ σ hσ
  by_cases hc : isClassShape σ = true
  · cases σ with
    | setType => trivial
    | sub τ φ =>
      rw [isClassShape_sub] at hc; rw [goodType_sub_iff, ite_eq_left hc]
      have hwf : WfAt.{u} (k + 1) (.expr Γ (.sub τ φ)) := by rcases hσ with h | h <;> exact h.2.1
      exact ⟨paramAt_goodType ih hwf.1, fun θ hθ ↦ paramAt_bool_eq ih hwf.2 hθ⟩
    | sigma τ γ =>
      rw [isClassShape_sigma] at hc; rw [goodType_sigma_iff, ite_eq_left hc]
      have hwf : WfAt.{u} (k + 1) (.expr Γ (.sigma τ γ)) := by rcases hσ with h | h <;> exact h.2.1
      exact ⟨paramAt_goodType ih hwf.1, paramAt_ctx_step ih hwf.1, paramAt_goodType ih hwf.2⟩
    | _ => cases hc
  · have hnc : isClassShape σ = false := Bool.eq_false_iff.mpr hc
    rw [goodType_of_not_isClassShape hnc]
    rcases hσ with hset | hcls
    · exact paramAt_proj_setGood ih σ [] hset.1 hset.2.1
        fun ρ hρ ↦ by rw [followPath_nil]; exact hset.2.2.2 ρ hρ
    · exact absurd hcls.2.2 hc

theorem paramAt_ctxIso_restrict {k : ℕ} (ih : ParamAt.{u} k) :
    ∀ {Γ : Ctx} {θ : IsoEnv.{u}} {n : ℕ},
    WfAt.{u} (k + 1) (.ctx Γ) → numVars Γ ≤ n → CtxIso Γ θ → CtxIso Γ (θ.restrict n) := by
  intro Γ; induction Γ with
  | nil => intro _ _ _ _ _; trivial
  | cons entry Γ ihΓ =>
    intro θ n hΓ hn hθ
    cases entry with
    | assume φ =>
      have hΓ' : WfAt.{u} (k + 1) (.ctx Γ) := wfAt_mono (Nat.le_succ k) _ hΓ.1
      exact ⟨ihΓ hΓ' hn hθ.1, by rw [isoEnv_env₁_restrict]; exact hθ.2.1,
        by rw [isoEnv_env₂_restrict]; exact hθ.2.2⟩
    | decl σ =>
      have hΓ' : WfAt.{u} (k + 1) (.ctx Γ) := by
        rcases hΓ with h1 | h1 <;> exact wfAt_mono (Nat.le_succ k) _ h1.1
      cases n with
      | zero => simp at hn
      | succ n =>
        have htail : (fun j ↦ θ.restrict (n + 1) (j + 1)) =
            IsoEnv.restrict n (fun j ↦ θ (j + 1)) := by
          funext j; simp [IsoEnv.restrict_at]
        have h0 : θ.restrict (n + 1) 0 = θ 0 := by simp [IsoEnv.restrict_at]
        refine ⟨htail ▸ ihΓ hΓ' (Nat.le_of_succ_le_succ hn) hθ.1, ?_⟩
        rw [htail, h0]
        exact (typeIso_restrict (paramAt_ctx_step ih hΓ') (paramAt_goodType ih hΓ)
          hθ.1 (Nat.le_of_succ_le_succ hn)).mpr hθ.2


end StageInduction

end

end Papers.arxiv_2104_08958
