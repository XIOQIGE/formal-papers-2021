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

public import Papers.arxiv_2104_08958.SASemantics

/-!
# Parametricity Foundations: Class-Set Disjointness, `TypeIso`, `CtxIso`, and Transport Algebra

This module builds the relational parametricity and Bourbaki transport infrastructure underlying
the metatheory of Bourbaki Type Theory (`arXiv:2104.08958`, Sections 3.1–3.7 and 4.1–4.2).

## Main definitions

- `followPath`, `NoValSet`, `IsFreshVal`: pair-projection paths and tagged-set avoidance.
- `stripSub`, `applyProjPath`, `walkClassType`, `IsSortPath`, `followIsoTree`: syntactic and
  semantic navigation to sort leaves inside nested `Σ`/subclass expressions.
- `TypeIso`, `CtxIso`, `SameShape`, `IsIdTree`, `FreshEnv`: relational isomorphism witnesses and
  freshness predicates for BTT types and typing contexts.

## Main results

- `exists_class_path`, `not_bttMem_class_of_noValSet`: semantic disjointness of classes from
  freshly interpreted sets.
- `evalTransport_shift_one`, `typeIso_shift_one`, `typeIso_of_lookupVar`: shifting invariance and
  context lookup soundness for relational isomorphism witnesses.
- `ctxIso_sort_of_isSortPath`: valid sort-bijection extraction along any sort path.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1, 3.4, 3.7, and 4.1.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section ClassSetDisjointness

/-- Follows a list of `fst` (`false`) / `snd` (`true`) projections on a semantic value. -/
noncomputable def followPath : List Bool → ZFSet.{u} → ZFSet.{u}
  | [], v => v
  | false :: p, v => followPath p (fstVal v)
  | true :: p, v => followPath p (sndVal v)

/-- Following the empty projection path is the identity. -/
@[simp] theorem followPath_nil (v : ZFSet.{u}) : followPath [] v = v := by rfl

/-- Following a `false` (`fst`) projection step applies `fstVal`. -/
@[simp] theorem followPath_cons_false (p : List Bool) (v : ZFSet.{u}) :
    followPath (false :: p) v = followPath p (fstVal v) := by rfl

/-- Following a `true` (`snd`) projection step applies `sndVal`. -/
@[simp] theorem followPath_cons_true (p : List Bool) (v : ZFSet.{u}) :
    followPath (true :: p) v = followPath p (sndVal v) := by rfl

/-- Following any projection path from `∅` stays at `∅`. -/
@[simp] theorem followPath_empty : ∀ p : List Bool, followPath p (∅ : ZFSet.{u}) = ∅
  | [] => rfl
  | false :: p => by
      have hf : fstVal (∅ : ZFSet.{u}) = ∅ :=
        fstVal_of_not_valPair (fun a b h ↦ valPair_ne_empty a b h.symm)
      simp only [followPath, hf, followPath_empty p]
  | true :: p => by
      have hs : sndVal (∅ : ZFSet.{u}) = ∅ :=
        sndVal_of_not_valPair (fun a b h ↦ valPair_ne_empty a b h.symm)
      simp only [followPath, hs, followPath_empty p]

/-- `NoValSet y` states that no finite `fst`/`snd` path from `y` reaches a tagged set `valSet S`. -/
def NoValSet (y : ZFSet.{u}) : Prop :=
  ∀ (p : List Bool) (S : ZFSet.{u}), followPath p y ≠ valSet S

/-- Eliminator for `NoValSet`: no `fst`/`snd` path from `y` reaches `valSet S`. -/
theorem noValSet_apply {y : ZFSet.{u}} (hy : NoValSet y) (p : List Bool) (S : ZFSet.{u}) :
    followPath p y ≠ valSet S := hy p S

/-- `NoValSet` is preserved under following any `fst`/`snd` projection path. -/
theorem noValSet_followPath : ∀ (q : List Bool) {y : ZFSet.{u}},
    NoValSet y → NoValSet (followPath q y)
  | [], _, hy => hy
  | false :: q, _, hy => noValSet_followPath q fun p S ↦ hy (false :: p) S
  | true :: q, _, hy => noValSet_followPath q fun p S ↦ hy (true :: p) S

/-- Freshness predicate for elements produced by `exists_fresh_bij`: disjoint from `B` and from
all four BTT value tags (`valBool`, `valPair`, `valFun`, `valSet`). -/
@[expose] def IsFreshVal (B y : ZFSet.{u}) : Prop :=
  y ∉ B ∧ (∀ b, y ≠ valBool b) ∧ (∀ a b, y ≠ valPair a b) ∧
    (∀ g, y ≠ valFun g) ∧ (∀ s, y ≠ valSet s)

/-- `∅` satisfies `NoValSet`. -/
theorem noValSet_empty : NoValSet (∅ : ZFSet.{u}) := by
  intro p S; rw [followPath_empty]; exact (valSet_ne_empty S).symm

/-- Every tagged Boolean satisfies `NoValSet`. -/
theorem noValSet_valBool (b : Bool) : NoValSet (valBool.{u} b) := by
  intro p S
  cases p with
  | nil => exact valBool_ne_valSet b S
  | cons d p =>
    cases d with
    | false =>
      have hf : fstVal (valBool.{u} b) = ∅ :=
        fstVal_of_not_valPair (fun x y h ↦ valBool_ne_valPair b x y h)
      simp only [followPath, hf, followPath_empty]; exact (valSet_ne_empty S).symm
    | true =>
      have hs : sndVal (valBool.{u} b) = ∅ :=
        sndVal_of_not_valPair (fun x y h ↦ valBool_ne_valPair b x y h)
      simp only [followPath, hs, followPath_empty]; exact (valSet_ne_empty S).symm

/-- Every tagged function satisfies `NoValSet`. -/
theorem noValSet_valFun (g : ZFSet.{u}) : NoValSet (valFun.{u} g) := by
  intro p S
  cases p with
  | nil => exact valFun_ne_valSet g S
  | cons d p =>
    cases d with
    | false =>
      have hf : fstVal (valFun.{u} g) = ∅ :=
        fstVal_of_not_valPair (fun x y h ↦ (valPair_ne_valFun x y g) h.symm)
      simp only [followPath, hf, followPath_empty]; exact (valSet_ne_empty S).symm
    | true =>
      have hs : sndVal (valFun.{u} g) = ∅ :=
        sndVal_of_not_valPair (fun x y h ↦ (valPair_ne_valFun x y g) h.symm)
      simp only [followPath, hs, followPath_empty]; exact (valSet_ne_empty S).symm

/-- `NoValSet` is closed under tagged pairing. -/
theorem noValSet_valPair {a b : ZFSet.{u}} (ha : NoValSet a) (hb : NoValSet b) :
    NoValSet (valPair a b) := by
  intro p S
  cases p with
  | nil => exact valPair_ne_valSet a b S
  | cons d p =>
    cases d with
    | false => simp only [followPath, fstVal_valPair]; exact ha p S
    | true => simp only [followPath, sndVal_valPair]; exact hb p S

/-- Every fresh value satisfies `NoValSet`. -/
theorem noValSet_of_isFreshVal {B y : ZFSet.{u}} (hy : IsFreshVal B y) : NoValSet y := by
  intro p S
  cases p with
  | nil => exact hy.2.2.2.2 S
  | cons d p =>
    cases d with
    | false =>
      simp only [followPath, fstVal_of_not_valPair hy.2.2.1, followPath_empty]
      exact (valSet_ne_empty S).symm
    | true =>
      simp only [followPath, sndVal_of_not_valPair hy.2.2.1, followPath_empty]
      exact (valSet_ne_empty S).symm

/-- Every class-shaped expression `σ` determines a fixed `fst`/`snd` path reaching a `valSet _`
component on every member of `eval ρ σ`. -/
theorem exists_class_path : ∀ {σ : Expr}, isClassShape σ = true →
    ∃ p : List Bool, ∀ (ρ : Env.{u}) (v : ZFSet.{u}),
      bttMem v (eval ρ σ) → ∃ S, followPath p v = valSet S
  | .setType, _ => ⟨[], fun ρ v hv ↦ by
      rw [eval_setType, bttMem_semSett] at hv; exact hv⟩
  | .sub τ φ, h => by
      simp only [isClassShape] at h
      obtain ⟨p, hp⟩ := exists_class_path h
      exact ⟨p, fun ρ v hv ↦ by
        rw [eval_sub, bttMem_semSub] at hv; exact hp ρ v hv.1⟩
  | .sigma τ γ, h => by
      simp only [isClassShape_sigma, Bool.or_eq_true] at h
      rcases h with hτ | hγ
      · obtain ⟨p, hp⟩ := exists_class_path hτ
        exact ⟨false :: p, fun ρ v hv ↦ by
          rw [eval_sigma, bttMem_semSigma] at hv
          obtain ⟨a, b, rfl, ha, _⟩ := hv
          simpa [followPath] using hp ρ a ha⟩
      · obtain ⟨p, hp⟩ := exists_class_path hγ
        exact ⟨true :: p, fun ρ v hv ↦ by
          rw [eval_sigma, bttMem_semSigma] at hv
          obtain ⟨a, b, rfl, _, hb⟩ := hv
          simpa [followPath] using hp (Env.cons a ρ) b hb⟩
  | .var _, h | .boolType, h | .boolLit _, h | .pair _ _, h | .fst _, h | .snd _, h
  | .pi _ _, h | .lam _ _, h | .app _ _, h | .eq _ _, h | .isoEq _ _ _, h | .forallE _ _, h
  | .existsE _ _, h | .notE _, h | .orE _ _, h | .andE _ _, h | .impE _ _, h | .iffE _ _, h
  | .theE _ _, h => Bool.noConfusion h

/-- No value satisfying `NoValSet` can belong to any class-shaped expression. -/
theorem not_bttMem_class_of_noValSet {σ : Expr} (h : isClassShape σ = true)
    (ρ : Env.{u}) {v : ZFSet.{u}} (hv : NoValSet v) : ¬ bttMem v (eval ρ σ) := by
  obtain ⟨p, hp⟩ := exists_class_path.{u} h
  intro hmem
  obtain ⟨S, hS⟩ := hp ρ v hmem
  exact hv p S hS

/-- `∅` never belongs to any class-shaped expression. -/
theorem not_bttMem_class_empty {σ : Expr} (h : isClassShape σ = true) (ρ : Env.{u}) :
    ¬ bttMem ∅ (eval ρ σ) :=
  not_bttMem_class_of_noValSet h ρ noValSet_empty

end ClassSetDisjointness

section SortPaths

/-- Strips outermost subclass/subset wrappers `.sub τ φ`. -/
@[expose, simp] def stripSub : Expr → Expr
  | .sub τ _ => stripSub τ
  | e => e

/-- Shifting commutes with `stripSub`. -/
@[simp] theorem stripSub_shift (d c : ℕ) : ∀ e : Expr,
    stripSub (shift d c e) = shift d c (stripSub e)
  | .sub τ _ => stripSub_shift d c τ
  | .var _ | .setType | .boolType | .boolLit _ | .sigma _ _ | .pair _ _ | .fst _ | .snd _
  | .pi _ _ | .lam _ _ | .app _ _ | .eq _ _ | .isoEq _ _ _ | .forallE _ _ | .existsE _ _
  | .notE _ | .orE _ _ | .andE _ _ | .impE _ _ | .iffE _ _ | .theE _ _ => rfl

/-- Applies a sequence of `.fst` (`false`) / `.snd` (`true`) projections to an expression `e`,
with the head of the list applied innermost (matching `followPath`). -/
@[expose, simp] def applyProjPath : List Bool → Expr → Expr
  | [], e => e
  | false :: p, e => applyProjPath p (.fst e)
  | true :: p, e => applyProjPath p (.snd e)

/-- `applyProjPath` commutes with `shift`. -/
@[simp] theorem shift_applyProjPath (d c : ℕ) : ∀ (p : List Bool) (e : Expr),
    shift d c (applyProjPath p e) = applyProjPath p (shift d c e)
  | [], _ => rfl
  | false :: p, e => shift_applyProjPath d c p (.fst e)
  | true :: p, e => shift_applyProjPath d c p (.snd e)

/-- `applyProjPath` commutes with `psubst`. -/
@[simp] theorem psubst_applyProjPath (f : ℕ → Expr) : ∀ (p : List Bool) (e : Expr),
    psubst f (applyProjPath p e) = applyProjPath p (psubst f e)
  | [], _ => rfl
  | false :: p, e => psubst_applyProjPath f p (.fst e)
  | true :: p, e => psubst_applyProjPath f p (.snd e)

/-- `evalElem` of `applyProjPath` equals `followPath` of `evalElem`. -/
@[simp] theorem evalElem_applyProjPath (ρ : Env.{u}) : ∀ (p : List Bool) (e : Expr),
    evalElem ρ (applyProjPath p e) = followPath p (evalElem ρ e)
  | [], _ => rfl
  | false :: p, e => by
      simpa [applyProjPath, followPath, evalElem, eval_fst] using
        evalElem_applyProjPath ρ p (.fst e)
  | true :: p, e => by
      simpa [applyProjPath, followPath, evalElem, eval_snd] using
        evalElem_applyProjPath ρ p (.snd e)

/-- Follows a list of `fst` (`false`) / `snd` (`true`) projections on an `IsoTree`. -/
@[expose, simp] noncomputable def followIsoTree : List Bool → IsoTree.{u} → IsoTree.{u}
  | [], t => t
  | false :: p, t => followIsoTree p t.fst
  | true :: p, t => followIsoTree p t.snd

/-- `isoProj` of `applyProjPath` equals `followIsoTree` of `isoProj`. -/
@[simp] theorem isoProj_applyProjPath (θ : IsoEnv.{u}) : ∀ (p : List Bool) (e : Expr),
    isoProj θ (applyProjPath p e) = followIsoTree p (isoProj θ e)
  | [], _ => rfl
  | false :: p, e => isoProj_applyProjPath θ p (.fst e)
  | true :: p, e => isoProj_applyProjPath θ p (.snd e)

/-- `applyProjPath p (.var i)` is never a `.pair`, `.boolType`, `.setType`, `.sigma`, or `.pi`. -/
theorem applyProjPath_var_ne_forms : ∀ (p : List Bool) (i : ℕ),
    applyProjPath p (.var i) ≠ .boolType ∧
    applyProjPath p (.var i) ≠ .setType ∧
    (∀ a b, applyProjPath p (.var i) ≠ .pair a b) ∧
    (∀ a b, applyProjPath p (.var i) ≠ .sigma a b) ∧
    (∀ a b, applyProjPath p (.var i) ≠ .pi a b) := by
  have aux : ∀ (p : List Bool) (e : Expr),
      (e ≠ .boolType ∧ e ≠ .setType ∧ (∀ a b, e ≠ .pair a b) ∧
        (∀ a b, e ≠ .sigma a b) ∧ (∀ a b, e ≠ .pi a b)) →
      applyProjPath p e ≠ .boolType ∧ applyProjPath p e ≠ .setType ∧
        (∀ a b, applyProjPath p e ≠ .pair a b) ∧
        (∀ a b, applyProjPath p e ≠ .sigma a b) ∧
        (∀ a b, applyProjPath p e ≠ .pi a b) := by
    intro p; induction p with
    | nil => intro e he; exact he
    | cons d p ih =>
      intro e _
      cases d with
      | false =>
        exact ih (.fst e) ⟨Expr.noConfusion, Expr.noConfusion, fun _ _ ↦ Expr.noConfusion,
          fun _ _ ↦ Expr.noConfusion, fun _ _ ↦ Expr.noConfusion⟩
      | true =>
        exact ih (.snd e) ⟨Expr.noConfusion, Expr.noConfusion, fun _ _ ↦ Expr.noConfusion,
          fun _ _ ↦ Expr.noConfusion, fun _ _ ↦ Expr.noConfusion⟩
  intro p i
  exact aux p (.var i) ⟨Expr.noConfusion, Expr.noConfusion, fun _ _ ↦ Expr.noConfusion,
    fun _ _ ↦ Expr.noConfusion, fun _ _ ↦ Expr.noConfusion⟩

/-- `projHead` leaves any projection chain on a variable unchanged. -/
theorem projHead_applyProjPath_var (p : List Bool) (i : ℕ) :
    projHead (applyProjPath p (.var i)) = applyProjPath p (.var i) := by
  have aux : ∀ (p : List Bool) (e : Expr),
      (∀ n, projHeadFuel n e = e) →
      (∀ a b, e ≠ .pair a b) →
      ∀ n, projHeadFuel n (applyProjPath p e) = applyProjPath p e := by
    intro p; induction p with
    | nil => intro e he _ n; exact he n
    | cons d p ih =>
      intro e he hnp
      cases d with
      | false =>
        apply ih (.fst e)
        · intro n; cases n with
          | zero => rfl
          | succ n =>
            rw [projHeadFuel_succ_fst, he n]
            cases e with
            | pair a b => exact absurd rfl (hnp a b)
            | _ => rfl
        · intro a b h; cases h
      | true =>
        apply ih (.snd e)
        · intro n; cases n with
          | zero => rfl
          | succ n =>
            rw [projHeadFuel_succ_snd, he n]
            cases e with
            | pair a b => exact absurd rfl (hnp a b)
            | _ => rfl
        · intro a b h; cases h
  exact aux p (.var i) (fun n ↦ by cases n <;> rfl) (fun _ _ h ↦ by cases h) _

/-- `applyProjPath p (.var i)` is injective in `(i, p)`. -/
theorem applyProjPath_var_inj : ∀ {p₁ p₂ : List Bool} {i₁ i₂ : ℕ},
    applyProjPath p₁ (.var i₁) = applyProjPath p₂ (.var i₂) → i₁ = i₂ ∧ p₁ = p₂ := by
  have app_cons_eq : ∀ (p : List Bool) (e : Expr) (d : Bool),
      applyProjPath (p ++ [d]) e =
        if d then .snd (applyProjPath p e) else .fst (applyProjPath p e) := by
    intro p; induction p with
    | nil => intro e d; cases d <;> rfl
    | cons b p ih => intro e d; cases b <;> exact ih _ d
  have var_ne_step : ∀ (p : List Bool) (d : Bool) (i j : ℕ),
      .var i ≠ applyProjPath (d :: p) (.var j) := by
    intro p d i j
    have h := app_cons_eq (d :: p).dropLast (.var j) ((d :: p).getLast (List.cons_ne_nil d p))
    have hsplit : (d :: p).dropLast ++ [(d :: p).getLast (List.cons_ne_nil d p)] = d :: p :=
      List.dropLast_append_getLast (List.cons_ne_nil d p)
    rw [hsplit] at h
    rw [h]
    cases (d :: p).getLast (List.cons_ne_nil d p) <;> intro h0 <;> cases h0
  intro p₁
  induction p₁ using List.reverseRecOn with
  | nil =>
    intro p₂ i₁ i₂ h
    cases p₂ with
    | nil => simp only [applyProjPath, Expr.var.injEq] at h; exact ⟨h, rfl⟩
    | cons d p₂ => exact absurd h (var_ne_step p₂ d i₁ i₂)
  | append_singleton p₁ d₁ ih =>
    intro p₂ i₁ i₂ h
    cases p₂ using List.reverseRecOn with
    | nil =>
      have hne : p₁ ++ [d₁] ≠ [] := by simp
      obtain ⟨d, q, hq⟩ := List.exists_cons_of_ne_nil hne
      rw [hq] at h
      exact absurd h.symm (var_ne_step q d i₂ i₁)
    | append_singleton p₂ d₂ =>
      rw [app_cons_eq, app_cons_eq] at h
      cases d₁ <;> cases d₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · injection h with h'
        obtain ⟨hi, hp⟩ := ih h'; exact ⟨hi, by rw [hp]⟩
      · cases h
      · cases h
      · injection h with h'
        obtain ⟨hi, hp⟩ := ih h'; exact ⟨hi, by rw [hp]⟩

/-- Walks a projection path down a class expression, stripping `.sub` wrappers at each step. -/
@[expose, simp] def walkClassType : List Bool → Expr → Option Expr
  | [], σ => some σ
  | d :: ds, .sub τ _ => if isClassShape τ then walkClassType (d :: ds) τ else none
  | false :: ds, .sigma τ γ =>
      if isClassShape τ || isClassShape γ then walkClassType ds τ else none
  | true :: ds, .sigma τ γ =>
      if isClassShape τ || isClassShape γ then walkClassType ds γ else none
  | _ :: _, _ => none

/-- Shifting commutes with `walkClassType`. -/
theorem walkClassType_shift : ∀ (p : List Bool) (d c : ℕ) (σ : Expr),
    walkClassType p (shift d c σ) = (walkClassType p σ).map (shift d (c + p.count true)) := by
  intro p; induction p with
  | nil => intro d c σ; simp [walkClassType]
  | cons b p ih =>
    intro d c σ
    induction σ generalizing c with
    | sub τ φ ihτ _ =>
      simp only [shift_sub, walkClassType, isClassShape_shift]
      split_ifs with h
      · exact ihτ c
      · rfl
    | sigma τ γ _ _ =>
      cases b with
      | false =>
        simp only [shift_sigma, walkClassType, isClassShape_shift]
        split_ifs with h
        · have hc : (false :: p).count true = p.count true := by simp
          rw [hc]; exact ih d c τ
        · rfl
      | true =>
        simp only [shift_sigma, walkClassType, isClassShape_shift]
        split_ifs with h
        · have hc : (true :: p).count true = p.count true + 1 := by simp
          rw [hc, show c + (p.count true + 1) = (c + 1) + p.count true by omega]
          exact ih d (c + 1) γ
        · rfl
    | _ => cases b <;> rfl

/-- `IsSortPath Γ i p` holds when variable `i` in `Γ` has a type whose projection along `p`
reaches `Set` (modulo `.sub` wrappers). -/
@[expose] def IsSortPath (Γ : Ctx) (i : ℕ) (p : List Bool) : Prop :=
  ∃ σ τ, lookupVar Γ i = some σ ∧ walkClassType p σ = some τ ∧ stripSub τ = .setType

/-- Shifting a sort path under `.decl σ :: Γ`. -/
theorem isSortPath_decl_succ {Γ : Ctx} {σ : Expr} {i : ℕ} {p : List Bool}
    (h : IsSortPath Γ i p) : IsSortPath (.decl σ :: Γ) (i + 1) p := by
  obtain ⟨σ₀, τ, hl, hw, hs⟩ := h
  refine ⟨shift 1 0 σ₀, shift 1 (0 + p.count true) τ, ?_, ?_, ?_⟩
  · simp [hl]
  · rw [walkClassType_shift, hw]; rfl
  · rw [stripSub_shift, hs]; rfl

/-- A sort path in `Γ` stays a sort path in `.assume φ :: Γ`. -/
theorem isSortPath_assume {Γ : Ctx} {φ : Expr} {i : ℕ} {p : List Bool}
    (h : IsSortPath Γ i p) : IsSortPath (.assume φ :: Γ) i p := h

/-- Extracting a sort path at index `0` of `.decl σ :: Γ`. -/
theorem isSortPath_decl_zero {Γ : Ctx} {σ τ : Expr} {p : List Bool}
    (hw : walkClassType p σ = some τ) (hs : stripSub τ = .setType) :
    IsSortPath (.decl σ :: Γ) 0 p := by
  refine ⟨shift 1 0 σ, shift 1 (0 + p.count true) τ, by simp, ?_, ?_⟩
  · rw [walkClassType_shift, hw]; rfl
  · rw [stripSub_shift, hs]; rfl

end SortPaths

section TypeAndContextIso

/-- Relational isomorphism witness `TypeIso θ σ t` relating `t.val₁ ∈ eval θ.env₁ σ` and
`t.val₂ ∈ eval θ.env₂ σ` via sort bijections in `t` and Bourbaki transport on set components. -/
def TypeIso (θ : IsoEnv.{u}) : Expr → IsoTree.{u} → Prop
  | .setType, t =>
      ∃ A₁ A₂ f, t = .sort A₁ A₂ f ∧ f ∈ semBijSet A₁ A₂
  | .sub τ φ, t =>
      if isClassShape τ then
        TypeIso θ τ t ∧
          eval (Env.cons t.val₁ θ.env₁) φ = .elem (valBool true) ∧
          eval (Env.cons t.val₂ θ.env₂) φ = .elem (valBool true)
      else
        ∃ v₁ v₂, t = .fixed v₁ v₂ ∧
          bttMem v₁ (eval θ.env₁ (.sub τ φ)) ∧
          bttMem v₂ (eval θ.env₂ (.sub τ φ)) ∧
          v₂ = evalTransport θ (.sub τ φ) v₁
  | .sigma τ γ, t =>
      if isClassShape τ || isClassShape γ then
        ∃ t₁ t₂, t = .pair t₁ t₂ ∧ TypeIso θ τ t₁ ∧ TypeIso (IsoEnv.cons t₁ θ) γ t₂
      else
        ∃ v₁ v₂, t = .fixed v₁ v₂ ∧
          bttMem v₁ (eval θ.env₁ (.sigma τ γ)) ∧
          bttMem v₂ (eval θ.env₂ (.sigma τ γ)) ∧
          v₂ = evalTransport θ (.sigma τ γ) v₁
  | s, t =>
      ∃ v₁ v₂, t = .fixed v₁ v₂ ∧
        bttMem v₁ (eval θ.env₁ s) ∧
        bttMem v₂ (eval θ.env₂ s) ∧
        v₂ = evalTransport θ s v₁

/-- `TypeIso` on `.setType` requires a sort bijection node. -/
theorem typeIso_setType {θ : IsoEnv.{u}} {t : IsoTree.{u}} :
    TypeIso θ .setType t ↔ ∃ A₁ A₂ f, t = .sort A₁ A₂ f ∧ f ∈ semBijSet A₁ A₂ := by rfl

/-- `TypeIso` on a class-shaped comprehension `.sub τ φ`. -/
theorem typeIso_sub_of_isClassShape {θ : IsoEnv.{u}} {τ φ : Expr} (hτ : isClassShape τ = true)
    {t : IsoTree.{u}} :
    TypeIso θ (.sub τ φ) t ↔
      TypeIso θ τ t ∧
        eval (Env.cons t.val₁ θ.env₁) φ = .elem (valBool true) ∧
        eval (Env.cons t.val₂ θ.env₂) φ = .elem (valBool true) := by
  simp [TypeIso, hτ]

/-- `TypeIso` on a class-shaped dependent sum `.sigma τ γ`. -/
theorem typeIso_sigma_of_isClassShape {θ : IsoEnv.{u}} {τ γ : Expr}
    (hc : (isClassShape τ || isClassShape γ) = true) {t : IsoTree.{u}} :
    TypeIso θ (.sigma τ γ) t ↔
      ∃ t₁ t₂, t = .pair t₁ t₂ ∧ TypeIso θ τ t₁ ∧ TypeIso (IsoEnv.cons t₁ θ) γ t₂ := by
  simp [TypeIso, hc]

/-- `val₁` of `followIsoTree p t` equals `followPath p t.val₁`. -/
theorem isoTree_val₁_followIsoTree : ∀ (p : List Bool) (t : IsoTree.{u}),
    (followIsoTree p t).val₁ = followPath p t.val₁
  | [], _ => rfl
  | false :: p, t => by
      have hf : t.fst.val₁ = fstVal t.val₁ := by
        cases t with
        | fixed v₁ _ => rfl
        | sort A₁ _ _ => simp
        | pair a b => simp
      simp only [followIsoTree, followPath_cons_false, isoTree_val₁_followIsoTree p, hf]
  | true :: p, t => by
      have hs : t.snd.val₁ = sndVal t.val₁ := by
        cases t with
        | fixed v₁ _ => rfl
        | sort A₁ _ _ => simp
        | pair a b => simp
      simp only [followIsoTree, followPath_cons_true, isoTree_val₁_followIsoTree p, hs]

/-- `val₂` of `followIsoTree p t` equals `followPath p t.val₂`. -/
theorem isoTree_val₂_followIsoTree : ∀ (p : List Bool) (t : IsoTree.{u}),
    (followIsoTree p t).val₂ = followPath p t.val₂
  | [], _ => rfl
  | false :: p, t => by
      have hf : t.fst.val₂ = fstVal t.val₂ := by
        cases t with
        | fixed _ v₂ => rfl
        | sort _ A₂ _ => simp
        | pair a b => simp
      simp only [followIsoTree, followPath_cons_false, isoTree_val₂_followIsoTree p, hf]
  | true :: p, t => by
      have hs : t.snd.val₂ = sndVal t.val₂ := by
        cases t with
        | fixed _ v₂ => rfl
        | sort _ A₂ _ => simp
        | pair a b => simp
      simp only [followIsoTree, followPath_cons_true, isoTree_val₂_followIsoTree p, hs]

/-- For any non-class expression `s`, `TypeIso θ s t` holds iff `t = .fixed v₁ v₂` with
`v₂ = evalTransport θ s v₁` and membership in both interpretations. -/
theorem typeIso_of_not_isClassShape {θ : IsoEnv.{u}} {s : Expr} (hs : isClassShape s = false)
    {t : IsoTree.{u}} :
    TypeIso θ s t ↔
      ∃ v₁ v₂, t = .fixed v₁ v₂ ∧ bttMem v₁ (eval θ.env₁ s) ∧
        bttMem v₂ (eval θ.env₂ s) ∧ v₂ = evalTransport θ s v₁ := by
  cases s with
  | setType => simp at hs
  | sub τ φ => simp at hs; simp [TypeIso, hs]
  | sigma τ γ => simp at hs; simp [TypeIso, hs]
  | _ => rfl

/-- Any `TypeIso θ σ t` witnesses membership of `t.val₁` and `t.val₂` in `eval θ.env₁ σ` and
`eval θ.env₂ σ`. -/
theorem typeIso_val_mem : ∀ {θ : IsoEnv.{u}} {σ : Expr} {t : IsoTree.{u}},
    TypeIso θ σ t → bttMem t.val₁ (eval θ.env₁ σ) ∧ bttMem t.val₂ (eval θ.env₂ σ)
  | θ, .setType, t, ht => by
      obtain ⟨A₁, A₂, f, rfl, _⟩ := ht
      simp [eval_setType]
  | θ, .sub τ φ, t, ht => by
      simp only [TypeIso] at ht
      split_ifs at ht with hτ
      · obtain ⟨hm1, hm2⟩ := typeIso_val_mem ht.1
        rw [eval_sub, bttMem_semSub, eval_sub, bttMem_semSub]
        exact ⟨⟨hm1, ht.2.1⟩, ⟨hm2, ht.2.2⟩⟩
      · obtain ⟨v₁, v₂, rfl, h1, h2, _⟩ := ht
        exact ⟨h1, h2⟩
  | θ, .sigma τ γ, t, ht => by
      simp only [TypeIso] at ht
      split_ifs at ht with hσ
      · obtain ⟨t₁, t₂, rfl, ht₁, ht₂⟩ := ht
        obtain ⟨h1a, h2a⟩ := typeIso_val_mem ht₁
        obtain ⟨h1b, h2b⟩ := typeIso_val_mem ht₂
        simp only [IsoEnv.env₁_cons, IsoEnv.env₂_cons] at h1b h2b
        rw [eval_sigma, bttMem_semSigma, eval_sigma, bttMem_semSigma]
        exact ⟨⟨t₁.val₁, t₂.val₁, rfl, h1a, h1b⟩, ⟨t₁.val₂, t₂.val₂, rfl, h2a, h2b⟩⟩
      · obtain ⟨v₁, v₂, rfl, h1, h2, _⟩ := ht
        exact ⟨h1, h2⟩
  | _, .var _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .boolType, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .boolLit _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .pair _ _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .fst _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .snd _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .pi _ _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .lam _ _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .app _ _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .eq _ _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .isoEq _ _ _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .forallE _ _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .existsE _ _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .notE _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .orE _ _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .andE _ _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .impE _ _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .iffE _ _, _, ⟨_, _, rfl, h1, h2, _⟩
  | _, .theE _ _, _, ⟨_, _, rfl, h1, h2, _⟩ => ⟨h1, h2⟩

/-- If `stripSub τ = .setType` and `TypeIso θ τ t`, then `t = .sort A₁ A₂ f` with
`f ∈ semBijSet A₁ A₂`. -/
theorem typeIso_sort_of_stripSub : ∀ {θ : IsoEnv.{u}} {τ : Expr} {t : IsoTree.{u}},
    TypeIso θ τ t → stripSub τ = .setType →
      ∃ A₁ A₂ f, t = .sort A₁ A₂ f ∧ f ∈ semBijSet A₁ A₂
  | _, .setType, _, ht, _ => ht
  | θ, .sub τ φ, t, ht, hs => by
      simp only [stripSub] at hs
      have hcls : isClassShape τ = true := by
        clear ht; induction τ with
        | setType => rfl
        | sub τ' _ ih => exact ih hs
        | _ => cases hs
      simp only [TypeIso, hcls, ↓reduceIte] at ht
      exact typeIso_sort_of_stripSub ht.1 hs
  | _, .var _, _, _, hs | _, .boolType, _, _, hs | _, .boolLit _, _, _, hs
  | _, .sigma _ _, _, _, hs | _, .pair _ _, _, _, hs | _, .fst _, _, _, hs | _, .snd _, _, _, hs
  | _, .pi _ _, _, _, hs | _, .lam _ _, _, _, hs | _, .app _ _, _, _, hs | _, .eq _ _, _, _, hs
  | _, .isoEq _ _ _, _, _, hs | _, .forallE _ _, _, _, hs | _, .existsE _ _, _, _, hs
  | _, .notE _, _, _, hs | _, .orE _ _, _, _, hs | _, .andE _ _, _, _, hs
  | _, .impE _ _, _, _, hs | _, .iffE _ _, _, _, hs | _, .theE _ _, _, _, hs => by
      cases hs

/-- Walking a sort path `p` down `TypeIso θ σ t` lands on a valid `.sort A₁ A₂ f` leaf whose
endpoint sets equal `followPath p t.val₁` and `followPath p t.val₂`. -/
theorem typeIso_sort_of_walkClassType : ∀ {p : List Bool} {θ : IsoEnv.{u}} {σ τ : Expr}
    {t : IsoTree.{u}},
    TypeIso θ σ t → walkClassType p σ = some τ → stripSub τ = .setType →
      ∃ A₁ A₂ f, followIsoTree p t = .sort A₁ A₂ f ∧ f ∈ semBijSet A₁ A₂ ∧
        followPath p t.val₁ = valSet A₁ ∧ followPath p t.val₂ = valSet A₂ := by
  intro p; induction p with
  | nil =>
    intro θ σ τ t ht hw hs
    simp only [walkClassType, Option.some.injEq] at hw; subst hw
    obtain ⟨A₁, A₂, f, rfl, hf⟩ := typeIso_sort_of_stripSub ht hs
    exact ⟨A₁, A₂, f, rfl, hf, rfl, rfl⟩
  | cons d p ih =>
    intro θ σ τ t ht hw hs
    induction σ with
    | sub σ' φ ihσ =>
      simp only [walkClassType] at hw
      split_ifs at hw with hcls
      · simp only [TypeIso, hcls, ↓reduceIte] at ht
        exact ihσ ht.1 hw
    | sigma σ₁ σ₂ _ _ =>
      cases d with
      | false =>
        simp only [walkClassType] at hw
        split_ifs at hw with hcls
        · simp only [TypeIso, hcls, ↓reduceIte] at ht
          obtain ⟨t₁, t₂, rfl, ht₁, _⟩ := ht
          simpa [followIsoTree, followPath] using
            ih ht₁ hw hs
      | true =>
        simp only [walkClassType] at hw
        split_ifs at hw with hcls
        · simp only [TypeIso, hcls, ↓reduceIte] at ht
          obtain ⟨t₁, t₂, rfl, _, ht₂⟩ := ht
          simpa [followIsoTree, followPath] using
            ih ht₂ hw hs
    | _ => cases d <;> cases hw

/-- Relational isomorphism environment satisfying a typing context `Γ`. -/
@[expose] def CtxIso : Ctx → IsoEnv.{u} → Prop
  | [], _ => True
  | .decl σ :: Γ, θ =>
      CtxIso Γ (fun k ↦ θ (k + 1)) ∧ TypeIso (fun k ↦ θ (k + 1)) σ (θ 0)
  | .assume φ :: Γ, θ =>
      CtxIso Γ θ ∧
        eval θ.env₁ φ = .elem (valBool true) ∧
        eval θ.env₂ φ = .elem (valBool true)

/-- `CtxIso Γ θ` implies both endpoint environments satisfy `Γ`. -/
theorem ctxIso_sat : ∀ {Γ : Ctx} {θ : IsoEnv.{u}}, CtxIso Γ θ → Sat Γ θ.env₁ ∧ Sat Γ θ.env₂
  | [], _, _ => ⟨trivial, trivial⟩
  | .decl σ :: Γ, θ, ⟨hΓ, ht⟩ => by
      obtain ⟨h1, h2⟩ := ctxIso_sat hΓ
      obtain ⟨hm1, hm2⟩ := typeIso_val_mem ht
      have hc1 : Env.cons (θ 0).val₁ (IsoEnv.env₁ fun k ↦ θ (k + 1)) = θ.env₁ := by
        funext k; cases k <;> simp [IsoEnv.env₁_at]
      have hc2 : Env.cons (θ 0).val₂ (IsoEnv.env₂ fun k ↦ θ (k + 1)) = θ.env₂ := by
        funext k; cases k <;> simp [IsoEnv.env₂_at]
      have ht1 : θ.env₁.tail = IsoEnv.env₁ fun k ↦ θ (k + 1) := by rw [← hc1, Env.tail_cons]
      have ht2 : θ.env₂.tail = IsoEnv.env₂ fun k ↦ θ (k + 1) := by rw [← hc2, Env.tail_cons]
      exact ⟨⟨ht1.symm ▸ h1, ht1.symm ▸ hm1⟩, ⟨ht2.symm ▸ h2, ht2.symm ▸ hm2⟩⟩
  | .assume φ :: Γ, θ, ⟨hΓ, h1, h2⟩ => by
      obtain ⟨s1, s2⟩ := ctxIso_sat hΓ
      exact ⟨⟨s1, h1⟩, ⟨s2, h2⟩⟩

/-- `IsoEnv.cons` satisfies `.decl σ :: Γ`. -/
theorem ctxIso_cons {Γ : Ctx} {σ : Expr} {θ : IsoEnv.{u}} {t : IsoTree.{u}}
    (hΓ : CtxIso Γ θ) (ht : TypeIso θ σ t) : CtxIso (.decl σ :: Γ) (IsoEnv.cons t θ) :=
  ⟨hΓ, ht⟩

/-- Shifting invariance for `TypeIso` under `IsoEnv.cons t₀ θ`. -/
theorem typeIso_shift_one : ∀ (σ : Expr) (t₀ t : IsoTree.{u}) (θ : IsoEnv.{u}),
    TypeIso (IsoEnv.cons t₀ θ) (shift 1 0 σ) t ↔ TypeIso θ σ t := by
  have hnc_aux : ∀ (s : Expr) (c : ℕ) (t₀ t : IsoTree.{u}) (θ : IsoEnv.{u}),
      isClassShape s = false →
      (TypeIso (fun i ↦ if i < c then θ i else if i = c then t₀ else θ (i - 1))
        (shift 1 c s) t ↔ TypeIso θ s t) := by
    intro s c t₀ t θ hnc
    let θ'' : IsoEnv.{u} := fun i ↦ if i < c then θ i else if i = c then t₀ else θ (i - 1)
    have he1 : θ''.env₁ = Env.insertAt c t₀.val₁ θ.env₁ := by
      funext j; simp only [IsoEnv.env₁_at, Env.insertAt_at, θ'']; split_ifs <;> rfl
    have he2 : θ''.env₂ = Env.insertAt c t₀.val₂ θ.env₂ := by
      funext j; simp only [IsoEnv.env₂_at, Env.insertAt_at, θ'']; split_ifs <;> rfl
    have hs1 : eval θ''.env₁ (shift 1 c s) = eval θ.env₁ s := by
      rw [he1]; exact eval_insertAt_shift c t₀.val₁ θ.env₁ s
    have hs2 : eval θ''.env₂ (shift 1 c s) = eval θ.env₂ s := by
      rw [he2]; exact eval_insertAt_shift c t₀.val₂ θ.env₂ s
    have htr' : ∀ y, evalTransport θ'' (shift 1 c s) y = evalTransport θ s y :=
      fun y ↦ evalTransport_insertAt_shift c t₀ θ s y
    rw [typeIso_of_not_isClassShape (by rw [isClassShape_shift, hnc]),
      typeIso_of_not_isClassShape hnc]
    dsimp only [θ''] at hs1 hs2 htr'
    simp only [hs1, hs2, htr']
  have aux : ∀ (σ : Expr) (c : ℕ) (t₀ t : IsoTree.{u}) (θ : IsoEnv.{u}),
      TypeIso (fun i ↦ if i < c then θ i else if i = c then t₀ else θ (i - 1))
        (shift 1 c σ) t ↔ TypeIso θ σ t := by
    intro σ
    induction σ with
    | setType => intros; rfl
    | sub τ φ ihτ _ =>
      intro c t₀ t θ
      by_cases hcls : isClassShape τ = true
      · let θ'' : IsoEnv.{u} := fun i ↦ if i < c then θ i else if i = c then t₀ else θ (i - 1)
        have he1 : θ''.env₁ = Env.insertAt c t₀.val₁ θ.env₁ := by
          funext i; simp only [IsoEnv.env₁_at, Env.insertAt_at, θ'']; split_ifs <;> rfl
        have he2 : θ''.env₂ = Env.insertAt c t₀.val₂ θ.env₂ := by
          funext i; simp only [IsoEnv.env₂_at, Env.insertAt_at, θ'']; split_ifs <;> rfl
        simp only [shift_sub, TypeIso, isClassShape_shift, hcls, ↓reduceIte]
        rw [ihτ c t₀ t θ]
        have h1 : eval (Env.cons t.val₁ θ''.env₁) (shift 1 (c + 1) φ) =
            eval (Env.cons t.val₁ θ.env₁) φ := by
          rw [he1, Env.cons_insertAt]; exact eval_insertAt_shift (c + 1) t₀.val₁ _ φ
        have h2 : eval (Env.cons t.val₂ θ''.env₂) (shift 1 (c + 1) φ) =
            eval (Env.cons t.val₂ θ.env₂) φ := by
          rw [he2, Env.cons_insertAt]; exact eval_insertAt_shift (c + 1) t₀.val₂ _ φ
        dsimp only [θ''] at h1 h2
        rw [h1, h2]
      · exact hnc_aux (.sub τ φ) c t₀ t θ (by simp [Bool.eq_false_iff.mpr hcls])
    | sigma τ γ ihτ ihγ =>
      intro c t₀ t θ
      by_cases hcls : (isClassShape τ || isClassShape γ) = true
      · let θ'' : IsoEnv.{u} := fun i ↦ if i < c then θ i else if i = c then t₀ else θ (i - 1)
        simp only [shift_sigma, TypeIso, isClassShape_shift, hcls, ↓reduceIte]
        refine exists_congr fun t₁ ↦ exists_congr fun t₂ ↦ and_congr_right fun _ ↦
          and_congr (ihτ c t₀ t₁ θ) ?_
        have hcons : IsoEnv.cons t₁ θ'' =
            (fun i ↦ if i < c + 1 then IsoEnv.cons t₁ θ i
              else if i = c + 1 then t₀ else IsoEnv.cons t₁ θ (i - 1)) := by
          funext i; cases i with
          | zero => simp
          | succ i =>
            by_cases h1 : i < c
            · simp [θ'', h1]
            · by_cases h2 : i = c
              · subst h2; simp [θ'']
              · cases i with
                | zero => omega
                | succ j => simp [θ'', h1, h2]
        dsimp only [θ''] at hcons
        rw [hcons]; exact ihγ (c + 1) t₀ t₂ (IsoEnv.cons t₁ θ)
      · exact hnc_aux (.sigma τ γ) c t₀ t θ (by simp [Bool.eq_false_iff.mpr hcls])
    | _ => intro c t₀ t θ; exact hnc_aux _ c t₀ t θ rfl
  intro σ t₀ t θ
  have h0 : IsoEnv.cons t₀ θ = fun i ↦ if i < 0 then θ i else if i = 0 then t₀ else θ (i - 1) := by
    funext i; cases i <;> simp
  rw [h0]; exact aux σ 0 t₀ t θ

/-- Lookup in `CtxIso`: if `lookupVar Γ k = some ty`, then `TypeIso θ ty (θ k)`. -/
theorem typeIso_of_lookupVar : ∀ {Γ : Ctx} {θ : IsoEnv.{u}} {k : ℕ} {ty : Expr},
    CtxIso Γ θ → lookupVar Γ k = some ty → TypeIso θ ty (θ k)
  | [], _, _, _, _, hl => by simp [lookupVar] at hl
  | .decl σ :: Γ, θ, 0, ty, ⟨_, ht⟩, hl => by
      simp only [lookupVar, Option.some.injEq] at hl; subst hl
      have hcons : IsoEnv.cons (θ 0) (fun j ↦ θ (j + 1)) = θ := by
        funext j; cases j <;> rfl
      rw [← hcons, typeIso_shift_one]; exact ht
  | .decl σ :: Γ, θ, k + 1, ty, ⟨hΓ, _⟩, hl => by
      simp only [lookupVar_cons_decl_succ, Option.map_eq_some_iff] at hl
      obtain ⟨ty₀, hty₀, rfl⟩ := hl
      have hcons : IsoEnv.cons (θ 0) (fun j ↦ θ (j + 1)) = θ := by
        funext j; cases j <;> rfl
      rw [← hcons, typeIso_shift_one]
      exact typeIso_of_lookupVar hΓ hty₀
  | .assume _ :: Γ, θ, k, ty, ⟨hΓ, _, _⟩, hl =>
      typeIso_of_lookupVar hΓ hl

/-- If `IsSortPath Γ i p` and `CtxIso Γ θ`, then `isoProj θ (applyProjPath p (.var i))` is a valid
`.sort A₁ A₂ f` leaf whose endpoint sets match `evalElem` on both sides. -/
theorem ctxIso_sort_of_isSortPath {Γ : Ctx} {θ : IsoEnv.{u}} {i : ℕ} {p : List Bool}
    (hθ : CtxIso Γ θ) (hp : IsSortPath Γ i p) :
    ∃ A₁ A₂ f, isoProj θ (applyProjPath p (.var i)) = .sort A₁ A₂ f ∧
      f ∈ semBijSet A₁ A₂ ∧
      evalElem θ.env₁ (applyProjPath p (.var i)) = valSet A₁ ∧
      evalElem θ.env₂ (applyProjPath p (.var i)) = valSet A₂ := by
  obtain ⟨σ, τ, hl, hw, hs⟩ := hp
  have ht := typeIso_of_lookupVar hθ hl
  obtain ⟨A₁, A₂, f, htree, hf, hv1, hv2⟩ := typeIso_sort_of_walkClassType ht hw hs
  refine ⟨A₁, A₂, f, ?_, hf, ?_, ?_⟩
  · simpa [isoProj_applyProjPath] using htree
  · rw [evalElem_applyProjPath]; simpa [evalElem_eq_toElem, eval_var, IsoEnv.env₁_at] using hv1
  · rw [evalElem_applyProjPath]; simpa [evalElem_eq_toElem, eval_var, IsoEnv.env₂_at] using hv2

/-- Structural shape matching for composing two `IsoTree`s. -/
inductive SameShape : IsoTree.{u} → IsoTree.{u} → Prop where
  /-- Fixed/non-sort nodes match regardless of values. -/
  | fixed (v₁ v₂ w₁ w₂ : ZFSet.{u}) : SameShape (.fixed v₁ v₂) (.fixed w₁ w₂)
  /-- Sort nodes match when the intermediate set agrees. -/
  | sort (A₁ A₂ A₃ f g : ZFSet.{u}) : SameShape (.sort A₁ A₂ f) (.sort A₂ A₃ g)
  /-- Pair nodes match componentwise. -/
  | pair {a₁ a₂ b₁ b₂ : IsoTree.{u}} :
      SameShape a₁ a₂ → SameShape b₁ b₂ → SameShape (.pair a₁ b₁) (.pair a₂ b₂)

/-- Predicate asserting that every `.sort` leaf in `t` is an identity bijection `idBij A` and
every `.fixed` leaf has equal endpoints. -/
inductive IsIdTree : IsoTree.{u} → Prop where
  /-- Fixed leaf with equal endpoints. -/
  | fixed (v : ZFSet.{u}) : IsIdTree (.fixed v v)
  /-- Sort leaf carrying the identity bijection `idBij A`. -/
  | sort (A : ZFSet.{u}) : IsIdTree (.sort A A (idBij A))
  /-- Pair of identity trees. -/
  | pair {a b : IsoTree.{u}} : IsIdTree a → IsIdTree b → IsIdTree (.pair a b)

/-- Every `TypeIso θ σ t` matches shapes across composable `θ₁, θ₂` whenever `t₁.val₂ = t₂.val₁`. -/
theorem typeIso_sameShape : ∀ {θ₁ θ₂ : IsoEnv.{u}} {σ : Expr} {t₁ t₂ : IsoTree.{u}},
    TypeIso θ₁ σ t₁ → TypeIso θ₂ σ t₂ → t₁.val₂ = t₂.val₁ → SameShape t₁ t₂
  | _, _, .setType, _, _, ⟨A₁, A₂, f, rfl, _⟩, ⟨B₁, B₂, g, rfl, _⟩, hv => by
      simp only [IsoTree.val₁, IsoTree.val₂, valSet_inj] at hv; subst hv
      exact .sort A₁ A₂ B₂ f g
  | θ₁, θ₂, .sub τ φ, t₁, t₂, ht₁, ht₂, hv => by
      simp only [TypeIso] at ht₁ ht₂
      split_ifs at ht₁ ht₂ with hcls
      · exact typeIso_sameShape ht₁.1 ht₂.1 hv
      · obtain ⟨_, _, rfl, _⟩ := ht₁; obtain ⟨_, _, rfl, _⟩ := ht₂; exact .fixed _ _ _ _
  | θ₁, θ₂, .sigma τ γ, t₁, t₂, ht₁, ht₂, hv => by
      simp only [TypeIso] at ht₁ ht₂
      split_ifs at ht₁ ht₂ with hcls
      · obtain ⟨a₁, b₁, rfl, ha₁, hb₁⟩ := ht₁
        obtain ⟨a₂, b₂, rfl, ha₂, hb₂⟩ := ht₂
        simp only [isoTree_val₁_pair, isoTree_val₂_pair, valPair_inj] at hv
        exact .pair (typeIso_sameShape ha₁ ha₂ hv.1) (typeIso_sameShape hb₁ hb₂ hv.2)
      · obtain ⟨_, _, rfl, _⟩ := ht₁; obtain ⟨_, _, rfl, _⟩ := ht₂; exact .fixed _ _ _ _
  | _, _, .var _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .boolType, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .boolLit _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .pair _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .fst _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .snd _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .pi _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .lam _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .app _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .eq _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .isoEq _ _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .forallE _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .existsE _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .notE _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .orE _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .andE _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .impE _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .iffE _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _
  | _, _, .theE _ _, _, _, ⟨_, _, rfl, _⟩, ⟨_, _, rfl, _⟩, _ => .fixed _ _ _ _

/-- `IsoTree.symm` swaps `val₁` and `val₂`. -/
@[simp] theorem isoTree_val₁_symm : ∀ t : IsoTree.{u}, t.symm.val₁ = t.val₂
  | .fixed _ _ => rfl
  | .sort _ _ _ => rfl
  | .pair a b => by simp [IsoTree.symm, IsoTree.val₂,
      isoTree_val₁_symm a, isoTree_val₁_symm b]

/-- `IsoTree.symm` swaps `val₂` and `val₁`. -/
@[simp] theorem isoTree_val₂_symm : ∀ t : IsoTree.{u}, t.symm.val₂ = t.val₁
  | .fixed _ _ => rfl
  | .sort _ _ _ => rfl
  | .pair a b => by simp [IsoTree.symm, IsoTree.val₁,
      isoTree_val₂_symm a, isoTree_val₂_symm b]

/-- `IsoEnv.symm` swaps `env₁` and `env₂`. -/
@[simp] theorem isoEnv_env₁_symm (θ : IsoEnv.{u}) : θ.symm.env₁ = θ.env₂ := by
  funext k; exact isoTree_val₁_symm (θ k)

/-- `IsoEnv.symm` swaps `env₂` and `env₁`. -/
@[simp] theorem isoEnv_env₂_symm (θ : IsoEnv.{u}) : θ.symm.env₂ = θ.env₁ := by
  funext k; exact isoTree_val₂_symm (θ k)

/-- `IsoTree.trans` preserves `val₁` and `val₂` on matching shapes. -/
theorem isoTree_val_trans : ∀ {t₁ t₂ : IsoTree.{u}}, SameShape t₁ t₂ →
    (t₁.trans t₂).val₁ = t₁.val₁ ∧ (t₁.trans t₂).val₂ = t₂.val₂
  | _, _, .fixed _ _ _ _ => ⟨rfl, rfl⟩
  | _, _, .sort _ _ _ _ _ => ⟨rfl, rfl⟩
  | _, _, .pair ha hb => by
      obtain ⟨ha1, ha2⟩ := isoTree_val_trans ha
      obtain ⟨hb1, hb2⟩ := isoTree_val_trans hb
      simp [ha1, ha2, hb1, hb2]

/-- `IsoEnv.trans` preserves `env₁` and `env₂` when all entries match shape. -/
theorem isoEnv_env_trans {θ₁ θ₂ : IsoEnv.{u}} (hs : ∀ k, SameShape (θ₁ k) (θ₂ k)) :
    (θ₁.trans θ₂).env₁ = θ₁.env₁ ∧ (θ₁.trans θ₂).env₂ = θ₂.env₂ :=
  ⟨funext fun k ↦ (isoTree_val_trans (hs k)).1, funext fun k ↦ (isoTree_val_trans (hs k)).2⟩

/-- `IsoTree.fst` commutes with `symm`. -/
theorem isoTree_fst_symm : ∀ t : IsoTree.{u}, t.symm.fst = t.fst.symm
  | .fixed _ _ => rfl
  | .sort _ _ _ => rfl
  | .pair _ _ => rfl

/-- `IsoTree.snd` commutes with `symm`. -/
theorem isoTree_snd_symm : ∀ t : IsoTree.{u}, t.symm.snd = t.snd.symm
  | .fixed _ _ => rfl
  | .sort _ _ _ => rfl
  | .pair _ _ => rfl

/-- `isoProj` commutes with `IsoEnv.symm` on projection paths. -/
theorem isoProj_symm_applyProjPath (θ : IsoEnv.{u}) : ∀ (p : List Bool) (e : Expr),
    isoProj θ.symm (applyProjPath p e) = followIsoTree p (isoProj θ.symm e) :=
  isoProj_applyProjPath θ.symm

/-- `followIsoTree` commutes with `IsoTree.symm`. -/
theorem followIsoTree_symm : ∀ (p : List Bool) (t : IsoTree.{u}),
    followIsoTree p t.symm = (followIsoTree p t).symm
  | [], _ => rfl
  | false :: p, t => by simp only [followIsoTree, isoTree_fst_symm, followIsoTree_symm p]
  | true :: p, t => by simp only [followIsoTree, isoTree_snd_symm, followIsoTree_symm p]

/-- `followIsoTree` commutes with `IsoTree.trans` on matching shapes. -/
theorem followIsoTree_trans : ∀ (p : List Bool) {t₁ t₂ : IsoTree.{u}},
    SameShape t₁ t₂ →
    followIsoTree p (t₁.trans t₂) = (followIsoTree p t₁).trans (followIsoTree p t₂)
  | [], _, _, _ => rfl
  | false :: p, _, _, .fixed _ _ _ _ => by
      simp only [followIsoTree, IsoTree.trans, IsoTree.fst]
      exact followIsoTree_trans p (.fixed _ _ _ _)
  | true :: p, _, _, .fixed _ _ _ _ => by
      simp only [followIsoTree, IsoTree.trans, IsoTree.snd]
      exact followIsoTree_trans p (.fixed _ _ _ _)
  | false :: p, _, _, .sort _ _ _ _ _ => by
      simp only [followIsoTree, IsoTree.trans, IsoTree.fst, IsoTree.val₁, IsoTree.val₂]
      exact followIsoTree_trans p (.fixed _ _ _ _)
  | true :: p, _, _, .sort _ _ _ _ _ => by
      simp only [followIsoTree, IsoTree.trans, IsoTree.snd, IsoTree.val₁, IsoTree.val₂]
      exact followIsoTree_trans p (.fixed _ _ _ _)
  | false :: p, _, _, .pair ha _ => by
      simp only [followIsoTree, IsoTree.trans, IsoTree.fst]; exact followIsoTree_trans p ha
  | true :: p, _, _, .pair _ hb => by
      simp only [followIsoTree, IsoTree.trans, IsoTree.snd]; exact followIsoTree_trans p hb

/-- `IsIdTree` implies `t.val₁ = t.val₂`. -/
theorem isIdTree_val_eq : ∀ {t : IsoTree.{u}}, IsIdTree t → t.val₁ = t.val₂
  | _, .fixed _ => rfl
  | _, .sort _ => rfl
  | _, .pair ha hb => by simp [IsoTree.val₁, IsoTree.val₂, isIdTree_val_eq ha, isIdTree_val_eq hb]

/-- `IsIdTree` is preserved by `followIsoTree`. -/
theorem isIdTree_followIsoTree : ∀ (p : List Bool) {t : IsoTree.{u}},
    IsIdTree t → IsIdTree (followIsoTree p t)
  | [], _, ht => ht
  | false :: p, _, .fixed v => isIdTree_followIsoTree p (.fixed (fstVal v))
  | true :: p, _, .fixed v => isIdTree_followIsoTree p (.fixed (sndVal v))
  | false :: p, _, .sort A => isIdTree_followIsoTree p (.fixed (fstVal (valSet A)))
  | true :: p, _, .sort A => isIdTree_followIsoTree p (.fixed (sndVal (valSet A)))
  | false :: p, _, .pair ha _ => isIdTree_followIsoTree p ha
  | true :: p, _, .pair _ hb => isIdTree_followIsoTree p hb

/-- Freshness of an environment `ρ` with respect to context `Γ` and forbidden set `B`:
every sort slot in `Γ` contains only fresh values disjoint from `B` and from all value tags. -/
@[expose] def FreshEnv (Γ : Ctx) (B : ZFSet.{u}) (ρ : Env.{u}) : Prop :=
  Sat Γ ρ ∧ ∀ i p, IsSortPath Γ i p →
    ∀ y ∈ unSetVal (evalElem ρ (applyProjPath p (.var i))), IsFreshVal B y

/-- Freshness is preserved when extending `Γ` with a non-class declaration. -/
theorem freshEnv_decl_set {Γ : Ctx} {s : Expr} {B a : ZFSet.{u}} {ρ : Env.{u}}
    (hs : isClassShape s = false) (hρ : FreshEnv Γ B ρ) (ha : bttMem a (eval ρ s)) :
    FreshEnv (.decl s :: Γ) B (Env.cons a ρ) := by
  refine ⟨⟨by rw [Env.tail_cons]; exact hρ.1,
    by rw [Env.cons_zero, Env.tail_cons]; exact ha⟩, ?_⟩
  intro i p hp y hy
  cases i with
  | zero =>
    obtain ⟨σ, τ, hl, hw, hst⟩ := hp
    simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
    have hcls : isClassShape (shift 1 0 s) = true := by
      clear hy; cases p with
      | nil =>
        simp only [walkClassType, Option.some.injEq] at hw; subst hw
        generalize shift 1 0 s = e at hst
        induction e with
        | setType => rfl
        | sub τ' _ ih => exact ih hst
        | _ => cases hst
      | cons d p =>
        cases hss : shift 1 0 s with
        | sub τ' _ =>
          rw [hss] at hw; simp only [walkClassType] at hw
          split_ifs at hw with hc; exact hc
        | sigma τ' γ' =>
          rw [hss] at hw
          cases d <;> (simp only [walkClassType] at hw; split_ifs at hw with hc; exact hc)
        | _ => rw [hss] at hw; cases d <;> cases hw
    rw [isClassShape_shift, hs] at hcls; cases hcls
  | succ i =>
    obtain ⟨σ, τ, hl, hw, hst⟩ := hp
    simp only [lookupVar_cons_decl_succ, Option.map_eq_some_iff] at hl
    obtain ⟨σ₀, hl₀, rfl⟩ := hl
    rw [walkClassType_shift] at hw
    cases hw₀ : walkClassType p σ₀ with
    | none => rw [hw₀] at hw; cases hw
    | some τ₀ =>
      rw [hw₀, Option.map_some, Option.some.injEq] at hw; subst hw
      rw [stripSub_shift] at hst
      have hst₀ : stripSub τ₀ = .setType := by
        cases h : stripSub τ₀ with
        | setType => rfl
        | _ => rw [h] at hst; cases hst
      have hp₀ : IsSortPath Γ i p := ⟨σ₀, τ₀, hl₀, hw₀, hst₀⟩
      have hev : evalElem (Env.cons a ρ) (applyProjPath p (.var (i + 1))) =
          evalElem ρ (applyProjPath p (.var i)) := by
        rw [evalElem_applyProjPath, evalElem_applyProjPath]
        simp [evalElem_eq_toElem, eval_var]
      rw [hev] at hy
      exact hρ.2 i p hp₀ y hy

end TypeAndContextIso

end

end Papers.arxiv_2104_08958
