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

public import Papers.arxiv_2104_08958.FixedTailSubst

/-!
# Lifted Contexts, Lifted Transport Coherence, and Class-Level `TypeIso` Coherence

This module introduces `LiftedCtx` — an abstract context-lifting map sending every `CtxIso Γ θ`
from `ρ₀` to a `CtxIso Γ' (L.lift θ)` by prepending `c` non-class `.fixed` slots and `d`
`isoOfTerm` slots — and proves:

- `evalTransport_coherence_lifted`: two-sided transport coherence between any two `LiftedCtx`
  targets `(Γ₁, s₁)` and `(Γ₂, s₂)` over a common base context `Γ`, by lexicographic induction on
  `(d₁ + d₂, exprSize s₁ + exprSize s₂)`.
- `typeIso_coherence`: full class-and-set `TypeIso` coherence transferring
  `TypeIso (L₁.lift θ) σ₁ (isoOfTerm θ e σ₁)` to `TypeIso (L₂.lift θ) σ₂ (isoOfTerm θ e σ₂)`
  (and showing `isoOfTerm θ e σ₁ = isoOfTerm θ e σ₂`), unifying all dependent elimination,
  pairing, application, and subtyping cases of the Fundamental Theorem of Parametricity.

## Main definitions

- `LiftedCtx`: context-lifting map with `c` non-class prefix slots and `d` `isoOfTerm` middle slots.

## Main results

- `LiftedCtx.id`, `LiftedCtx.consSet`, `LiftedCtx.consTerm`: constructors for `LiftedCtx`.
- `evalTransport_coherence_lifted`: lifted transport coherence across arbitrary `LiftedCtx` pairs.
- `typeIso_coherence`: class-level and set-level `TypeIso` coherence.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1, 3.7, and 4.1.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section LiftedCoherence

/-- A context-lifting map from base context `Γ` (at starting environment `ρ₀`) to an extended
context `Γ'` with `c` prepended non-class slots, `d` middle `isoOfTerm` slots, and the original
`Γ`-slots shifted by `c + d`. -/
structure LiftedCtx (Γ Γ' : Ctx) (ρ₀ : Env.{u}) (c d : ℕ) where
  /-- Lifts every `CtxIso Γ θ` from `ρ₀` to a `CtxIso Γ' (lift θ)`. -/
  lift : IsoEnv.{u} → IsoEnv.{u}
  /-- `lift` preserves `CtxIso` on `θ` with `θ.env₁ = ρ₀`. -/
  ctxIso : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → θ.env₁ = ρ₀ → CtxIso Γ' (lift θ)
  /-- `lift` sends identity-tree `CtxIso Γ θ` environments to identity-tree environments. -/
  isIdLift : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → θ.env₁ = ρ₀ → (∀ k, IsIdTree (θ k)) →
    ∀ k, IsIdTree (lift θ k)
  /-- Left environment of `lift θ` is independent of `θ` (given `θ.env₁ = ρ₀`). -/
  env₁ : Env.{u}
  /-- `lift θ` has left environment `env₁`. -/
  env₁_eq : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → θ.env₁ = ρ₀ → (lift θ).env₁ = env₁
  /-- Prefix indices `< c` are non-class and carry no sort paths. -/
  noSortLt : ∀ i p, i < c → ¬ IsSortPath Γ' i p
  /-- Middle indices `c ≤ i < c + d` resolve every sort path to a `GoodSet`/`SetShape` set in
  `Γ`. -/
  midSort : ∀ i p, c ≤ i → i < c + d → IsSortPath Γ' i p →
    ∃ s_u : Expr, GoodSet.{u} Γ s_u ∧ SetShape.{u} Γ s_u ∧
      ∀ θ : IsoEnv.{u}, CtxIso Γ θ → θ.env₁ = ρ₀ →
        evalElem env₁ (applyProjPath p (.var i)) = evalElem ρ₀ s_u ∧
        evalElem (lift θ).env₂ (applyProjPath p (.var i)) = evalElem θ.env₂ s_u ∧
        ∀ y, bttMem y (eval ρ₀ s_u) →
          evalTransport (lift θ) (applyProjPath p (.var i)) y = evalTransport θ s_u y
  /-- Tail indices `i ≥ c + d` come directly from `Γ` shifted by `c + d`. -/
  tailSort : ∀ i p, c + d ≤ i → IsSortPath Γ' i p →
    IsSortPath Γ (i - (c + d)) p ∧ ∀ θ : IsoEnv.{u}, lift θ i = θ (i - (c + d))

/-- Identity `LiftedCtx` (`c = 0, d = 0`). -/
def LiftedCtx.id (Γ : Ctx) (ρ₀ : Env.{u}) : LiftedCtx.{u} Γ Γ ρ₀ 0 0 where
  lift θ := θ
  ctxIso _ hθ _ := hθ
  isIdLift _ _ _ hid := hid
  env₁ := ρ₀
  env₁_eq _ _ he1 := he1
  noSortLt _ _ hlt := absurd hlt (Nat.not_lt_zero _)
  midSort _ _ _ hlt := absurd hlt (Nat.not_lt_zero _)
  tailSort i p _ hp := ⟨by simpa using hp, fun _ ↦ by simp⟩

/-- `LiftedCtx.id` lifts every isomorphism environment identically. -/
@[simp] theorem liftedCtx_id_lift (Γ : Ctx) (ρ₀ : Env.{u}) (θ : IsoEnv.{u}) :
    (LiftedCtx.id Γ ρ₀).lift θ = θ := by rfl

/-- Left environment of `LiftedCtx.id`. -/
@[simp] theorem liftedCtx_id_env₁ (Γ : Ctx) (ρ₀ : Env.{u}) :
    (LiftedCtx.id Γ ρ₀).env₁ = ρ₀ := by rfl

/-- Extending a `LiftedCtx` by a non-class `GoodSet` declaration `.decl v :: Γ'` (`c → c + 1`). -/
noncomputable def LiftedCtx.consSet {Γ Γ' : Ctx} {ρ₀ : Env.{u}} {c d : ℕ}
    (L : LiftedCtx.{u} Γ Γ' ρ₀ c d) {v : Expr} {a₀ : ZFSet.{u}}
    (gv : GoodSet.{u} Γ' v) (hnv : isClassShape v = false) (ha₀ : bttMem a₀ (eval L.env₁ v)) :
    LiftedCtx.{u} Γ (.decl v :: Γ') ρ₀ (c + 1) d where
  lift θ := IsoEnv.cons (.fixed a₀ (evalTransport (L.lift θ) v a₀)) (L.lift θ)
  ctxIso θ hθ he1 := by
    have hL := L.ctxIso θ hθ he1
    have ha₁ : bttMem a₀ (eval (L.lift θ).env₁ v) := (L.env₁_eq θ hθ he1).symm ▸ ha₀
    exact ctxIso_cons hL ((typeIso_of_not_isClassShape hnv).mpr
      ⟨a₀, evalTransport (L.lift θ) v a₀, rfl, ha₁, gv.mapMem _ hL a₀ ha₁, rfl⟩)
  isIdLift θ hθ he1 hid k := by
    cases k with
    | zero =>
      have hL := L.ctxIso θ hθ he1
      have ha₁ : bttMem a₀ (eval (L.lift θ).env₁ v) := (L.env₁_eq θ hθ he1).symm ▸ ha₀
      have htr := gv.idEq _ hL (L.isIdLift θ hθ he1 hid) a₀ ha₁
      change IsIdTree (.fixed a₀ (evalTransport (L.lift θ) v a₀))
      rw [htr]; exact .fixed a₀
    | succ k => exact L.isIdLift θ hθ he1 hid k
  env₁ := Env.cons a₀ L.env₁
  env₁_eq θ hθ he1 := by simp [L.env₁_eq θ hθ he1]
  noSortLt i p hlt hp := by
    cases i with
    | zero => exact not_isSortPath_decl_zero_of_not_isClassShape hnv hp
    | succ i => exact L.noSortLt i p (by omega) (isSortPath_of_decl_succ hp)
  midSort i p hge hlt hp := by
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨s_u, gs, sh, hEq⟩ := L.midSort i p (by omega) (by omega) (isSortPath_of_decl_succ hp)
      refine ⟨s_u, gs, sh, fun θ hθ he1 ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hEq θ hθ he1
      refine ⟨?_, ?_, ?_⟩
      · rw [evalElem_applyProjPath]; rw [evalElem_applyProjPath] at h1
        simpa using h1
      · rw [evalElem_applyProjPath]; rw [evalElem_applyProjPath] at h2
        simpa [IsoEnv.env₂_cons] using h2
      · intro y hy
        have hsh : applyProjPath p (.var (i + 1)) = shift 1 0 (applyProjPath p (.var i)) := by
          rw [shift_applyProjPath]; rfl
        rw [hsh, evalTransport_shift_one]
        exact h3 y hy
  tailSort i p hge hp := by
    cases i with
    | zero => omega
    | succ i =>
      have hsub : i + 1 - (c + 1 + d) = i - (c + d) := by omega
      obtain ⟨hp', hlf⟩ := L.tailSort i p (by omega) (isSortPath_of_decl_succ hp)
      exact ⟨hsub ▸ hp', fun θ ↦ by rw [hsub]; exact hlf θ⟩

/-- Extending a `c = 0` `LiftedCtx` by a class/set term `u : τ` in `Γ` (`d → d + 1`). -/
noncomputable def LiftedCtx.consTerm {Γ Γ' : Ctx} {ρ₀ : Env.{u}} {d : ℕ}
    (L : LiftedCtx.{u} Γ Γ' ρ₀ 0 d) {τ u : Expr}
    (hu_ti : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → θ.env₁ = ρ₀ → TypeIso (L.lift θ) τ (isoOfTerm θ u τ))
    (hu_val₁ : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → θ.env₁ = ρ₀ →
      (isoOfTerm θ u τ).val₁ = evalElem ρ₀ u)
    (hu_val₂ : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → θ.env₁ = ρ₀ →
      (isoOfTerm θ u τ).val₂ = evalElem θ.env₂ u)
    (hu_id : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → θ.env₁ = ρ₀ → (∀ k, IsIdTree (θ k)) →
      IsIdTree (isoOfTerm θ u τ))
    (hSorts : ∀ p τ₀, walkClassType p τ = some τ₀ → stripSub τ₀ = .setType →
      GoodSet.{u} Γ (applyProjPath p u) ∧ SetShape.{u} Γ (applyProjPath p u)) :
    LiftedCtx.{u} Γ (.decl τ :: Γ') ρ₀ 0 (d + 1) where
  lift θ := IsoEnv.cons (isoOfTerm θ u τ) (L.lift θ)
  ctxIso θ hθ he1 := ctxIso_cons (L.ctxIso θ hθ he1) (hu_ti θ hθ he1)
  isIdLift θ hθ he1 hid k := by
    cases k with
    | zero => exact hu_id θ hθ he1 hid
    | succ k => exact L.isIdLift θ hθ he1 hid k
  env₁ := Env.cons (evalElem ρ₀ u) L.env₁
  env₁_eq θ hθ he1 := by
    simp [IsoEnv.env₁_cons, hu_val₁ θ hθ he1, L.env₁_eq θ hθ he1]
  noSortLt _ _ hlt := absurd hlt (Nat.not_lt_zero _)
  midSort i p _ hlt hp := by
    cases i with
    | zero =>
      obtain ⟨σ', τ', hl, hw, hst⟩ := hp
      simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
      rw [walkClassType_shift] at hw
      cases hw₀ : walkClassType p τ with
      | none => rw [hw₀] at hw; cases hw
      | some τ₀ =>
        rw [hw₀, Option.map_some, Option.some.injEq] at hw; subst hw
        rw [stripSub_shift] at hst
        have hst₀ : stripSub τ₀ = .setType := by
          cases h : stripSub τ₀ with
          | setType => rfl
          | _ => rw [h] at hst; cases hst
        obtain ⟨gs, sh⟩ := hSorts p τ₀ hw₀ hst₀
        refine ⟨applyProjPath p u, gs, sh, fun θ hθ he1 ↦ ?_⟩
        refine ⟨by rw [evalElem_applyProjPath, evalElem_applyProjPath]; simp,
          by
            rw [evalElem_applyProjPath, evalElem_applyProjPath]
            simp [IsoEnv.env₂_cons, hu_val₂ θ hθ he1],
          fun y hy ↦ ?_⟩
        have hne := applyProjPath_var_ne_forms p 0
        have hnot : applyProjPath p (.var 0) ≠ .boolType ∧ applyProjPath p (.var 0) ≠ .setType ∧
            (∀ v w, applyProjPath p (.var 0) ≠ .sigma v w) ∧
            (∀ v w, applyProjPath p (.var 0) ≠ .pi v w) :=
          ⟨hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2⟩
        have htree : isoProj (IsoEnv.cons (isoOfTerm θ u τ) (L.lift θ))
            (applyProjPath p (.var 0)) =
            .sort (unSetVal (evalElem θ.env₁ (applyProjPath p u)))
              (unSetVal (evalElem θ.env₂ (applyProjPath p u)))
              (mkFunVal (unSetVal (evalElem θ.env₁ (applyProjPath p u)))
                (evalTransport θ (applyProjPath p u))) := by
          rw [isoProj_applyProjPath, isoProj_var, IsoEnv.cons_zero,
            followIsoTree_isoOfTerm p θ u τ τ₀ hw₀, isoOfTerm_eq_sort_of_stripSub hst₀]
        rw [evalTransport_sort _ (projHead_applyProjPath_var p 0) hnot htree]
        have hyu : y ∈ unSetVal (evalElem θ.env₁ (applyProjPath p u)) :=
          (bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ).1) y).mp (he1.symm ▸ hy)
        exact appVal_mkFunVal hyu
    | succ i =>
      obtain ⟨s_u, gs, sh, hEq⟩ := L.midSort i p (Nat.zero_le _) (by omega)
        (isSortPath_of_decl_succ hp)
      refine ⟨s_u, gs, sh, fun θ hθ he1 ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hEq θ hθ he1
      refine ⟨?_, ?_, ?_⟩
      · rw [evalElem_applyProjPath]; rw [evalElem_applyProjPath] at h1
        simpa using h1
      · rw [evalElem_applyProjPath]; rw [evalElem_applyProjPath] at h2
        simpa [IsoEnv.env₂_cons] using h2
      · intro y hy
        have hsh : applyProjPath p (.var (i + 1)) = shift 1 0 (applyProjPath p (.var i)) := by
          rw [shift_applyProjPath]; rfl
        rw [hsh, evalTransport_shift_one]
        exact h3 y hy
  tailSort i p hge hp := by
    cases i with
    | zero => omega
    | succ i =>
      have hsub : i + 1 - (0 + (d + 1)) = i - (0 + d) := by omega
      obtain ⟨hp', hlf⟩ := L.tailSort i p (by omega) (isSortPath_of_decl_succ hp)
      exact ⟨hsub ▸ hp', fun θ ↦ by rw [hsub]; exact hlf θ⟩

/-- `LiftedCtx.consTerm` lifts by prepending `isoOfTerm θ u τ`. -/
@[simp] theorem liftedCtx_consTerm_lift {Γ Γ' : Ctx} {ρ₀ : Env.{u}} {d : ℕ}
    (L : LiftedCtx.{u} Γ Γ' ρ₀ 0 d) {τ u : Expr}
    (hu_ti hu_val₁ hu_val₂ hu_id hSorts) (θ : IsoEnv.{u}) :
    (L.consTerm (τ := τ) (u := u) hu_ti hu_val₁ hu_val₂ hu_id hSorts).lift θ =
      IsoEnv.cons (isoOfTerm θ u τ) (L.lift θ) := by rfl

/-- Left environment of `LiftedCtx.consTerm`. -/
@[simp] theorem liftedCtx_consTerm_env₁ {Γ Γ' : Ctx} {ρ₀ : Env.{u}} {d : ℕ}
    (L : LiftedCtx.{u} Γ Γ' ρ₀ 0 d) {τ u : Expr}
    (hu_ti hu_val₁ hu_val₂ hu_id hSorts) :
    (L.consTerm (τ := τ) (u := u) hu_ti hu_val₁ hu_val₂ hu_id hSorts).env₁ =
      Env.cons (evalElem ρ₀ u) L.env₁ := by rfl

/-- Auxiliary helper: `Sat Γ' L.env₁` follows from `CtxParam Γ` and `Sat Γ ρ₀`. -/
private lemma liftedCtx_sat_env₁ {Γ Γ' : Ctx} {ρ₀ : Env.{u}} {c d : ℕ}
    (hΓ : CtxParam.{u} Γ) (hρ₀ : Sat Γ ρ₀) (L : LiftedCtx.{u} Γ Γ' ρ₀ c d) :
    Sat Γ' L.env₁ := by
  obtain ⟨θid, hθid, he1, _, _⟩ := hΓ.idIso ρ₀ hρ₀
  exact L.env₁_eq θid hθid he1 ▸ (ctxIso_sat (L.ctxIso θid hθid he1)).1

/-- At an identity `CtxIso Γ θid` from `ρ₀`, `(L.lift θid).env₂ = L.env₁`. -/
private lemma liftedCtx_env₂_of_id {Γ Γ' : Ctx} {ρ₀ : Env.{u}} {c d : ℕ}
    (L : LiftedCtx.{u} Γ Γ' ρ₀ c d) {θid : IsoEnv.{u}} (hθid : CtxIso Γ θid)
    (he1 : θid.env₁ = ρ₀) (hid : ∀ k, IsIdTree (θid k)) :
    (L.lift θid).env₂ = L.env₁ := by
  rw [← L.env₁_eq θid hθid he1]
  funext k; exact (isIdTree_val_eq (L.isIdLift θid hθid he1 hid k)).symm

/-- **Lifted Two-Context Transport Coherence Theorem**: for any two `LiftedCtx` targets
`(Γ₁, s₁)` and `(Γ₂, s₂)` over a common base context `Γ`, if `evalTransport (L₁.lift θ') s₁ v₀`
stays inside `eval (L₂.lift θ').env₂ s₂` for every `CtxIso Γ θ'` from `ρ₀`, then
`evalTransport (L₁.lift θ) s₁ v₀ = evalTransport (L₂.lift θ) s₂ v₀`. -/
theorem evalTransport_coherence_lifted {Γ : Ctx} {ρ₀ : Env.{u}}
    (hΓ : CtxParam.{u} Γ) (hρ₀ : Sat Γ ρ₀) :
    ∀ (D : ℕ) (N : ℕ) {Γ₁ Γ₂ : Ctx} {c₁ d₁ c₂ d₂ : ℕ}
      (L₁ : LiftedCtx.{u} Γ Γ₁ ρ₀ c₁ d₁) (L₂ : LiftedCtx.{u} Γ Γ₂ ρ₀ c₂ d₂)
      {s₁ s₂ : Expr} {v₀ : ZFSet.{u}},
    d₁ + d₂ ≤ D → exprSize s₁ + exprSize s₂ ≤ N →
    CtxParam.{u} Γ₁ →
    GoodSet.{u} Γ₁ s₁ → GoodSet.{u} Γ₂ s₂ →
    SetShape.{u} Γ₁ s₁ → SetShape.{u} Γ₂ s₂ →
    bttMem v₀ (eval L₁.env₁ s₁) →
    (∀ θ' : IsoEnv.{u}, CtxIso Γ θ' → θ'.env₁ = ρ₀ →
      bttMem (evalTransport (L₁.lift θ') s₁ v₀) (eval (L₂.lift θ').env₂ s₂)) →
    ∀ θ : IsoEnv.{u}, CtxIso Γ θ → θ.env₁ = ρ₀ →
      evalTransport (L₁.lift θ) s₁ v₀ = evalTransport (L₂.lift θ) s₂ v₀ := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ihD =>
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ihN =>
      intro Γ₁ Γ₂ c₁ d₁ c₂ d₂ L₁ L₂ s₁ s₂ v₀ hD hN hΓ₁ gs₁ gs₂ sh₁ sh₂ hv₀ H θ hθ he1
      have hρ₁ : Sat Γ₁ L₁.env₁ := liftedCtx_sat_env₁ hΓ hρ₀ L₁
      have hρ₂ : Sat Γ₂ L₂.env₁ := liftedCtx_sat_env₁ hΓ hρ₀ L₂
      have mem_head₁ : ∀ {ρ : Env.{u}} {s : Expr} {y : ZFSet.{u}},
          GoodSet.{u} Γ₁ s → Sat Γ₁ ρ → bttMem y (eval ρ s) →
          y ∈ unSetVal (evalElem ρ (projHead s)) := fun {ρ s y} gs hρ hy ↦
        mem_unSetVal_projHead ρ s ((bttMem_iff_mem_unSetVal (gs.isSet ρ hρ) y).mp hy)
      have mem_head₂ : ∀ {ρ : Env.{u}} {s : Expr} {y : ZFSet.{u}},
          GoodSet.{u} Γ₂ s → Sat Γ₂ ρ → bttMem y (eval ρ s) →
          y ∈ unSetVal (evalElem ρ (projHead s)) := fun {ρ s y} gs hρ hy ↦
        mem_unSetVal_projHead ρ s ((bttMem_iff_mem_unSetVal (gs.isSet ρ hρ) y).mp hy)
      have hv₀₂ : bttMem v₀ (eval L₂.env₁ s₂) := by
        obtain ⟨θid, hθid, he1id, _, hid⟩ := hΓ.idIso ρ₀ hρ₀
        have hm := H θid hθid he1id
        have htr := gs₁.idEq _ (L₁.ctxIso θid hθid he1id) (L₁.isIdLift θid hθid he1id hid) v₀
          (L₁.env₁_eq θid hθid he1id ▸ hv₀)
        rwa [htr, liftedCtx_env₂_of_id L₂ hθid he1id hid] at hm
      -- Step 1: reduce middle sort slots (`c ≤ i < c + d`) to `LiftedCtx.id` on `Γ`.
      by_cases hmid₁ : ∃ i₁ p₁, projHead s₁ = applyProjPath p₁ (.var i₁) ∧
          IsSortPath Γ₁ i₁ p₁ ∧ c₁ ≤ i₁ ∧ i₁ < c₁ + d₁
      · obtain ⟨i₁, p₁, h1, hp1, hge1, hlt1⟩ := hmid₁
        obtain ⟨s_u, gsu, shu, hEq⟩ := L₁.midSort i₁ p₁ hge1 hlt1 hp1
        have hv0u : bttMem v₀ (eval ρ₀ s_u) := by
          obtain ⟨θid, hθid, he1id, _, _⟩ := hΓ.idIso ρ₀ hρ₀
          have hmh := h1 ▸ mem_head₁ gs₁ hρ₁ hv₀
          rw [(hEq θid hθid he1id).1] at hmh
          exact (bttMem_iff_mem_unSetVal (gsu.isSet ρ₀ hρ₀) v₀).mpr hmh
        have htr₁ : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' → θ'.env₁ = ρ₀ →
            evalTransport (L₁.lift θ') s₁ v₀ = evalTransport θ' s_u v₀ := fun θ' hθ' he1' ↦ by
          rw [evalTransport_eq_of_projHead_eq _ (h1.trans (projHead_applyProjPath_var p₁ i₁).symm)]
          exact (hEq θ' hθ' he1').2.2 v₀ hv0u
        rw [htr₁ θ hθ he1]
        exact ihD d₂ (by omega) (exprSize s_u + exprSize s₂) (LiftedCtx.id Γ ρ₀) L₂
          (by omega) le_rfl hΓ gsu gs₂ shu sh₂ hv0u
          (fun θ' hθ' he1' ↦ htr₁ θ' hθ' he1' ▸ H θ' hθ' he1') θ hθ he1
      by_cases hmid₂ : ∃ i₂ p₂, projHead s₂ = applyProjPath p₂ (.var i₂) ∧
          IsSortPath Γ₂ i₂ p₂ ∧ c₂ ≤ i₂ ∧ i₂ < c₂ + d₂
      · obtain ⟨i₂, p₂, h2, hp2, hge2, hlt2⟩ := hmid₂
        obtain ⟨s_u, gsu, shu, hEq⟩ := L₂.midSort i₂ p₂ hge2 hlt2 hp2
        have hv0u : bttMem v₀ (eval ρ₀ s_u) := by
          obtain ⟨θid, hθid, he1id, _, _⟩ := hΓ.idIso ρ₀ hρ₀
          have hmh := h2 ▸ mem_head₂ gs₂ hρ₂ hv₀₂
          rw [(hEq θid hθid he1id).1] at hmh
          exact (bttMem_iff_mem_unSetVal (gsu.isSet ρ₀ hρ₀) v₀).mpr hmh
        have htr₂ : evalTransport (L₂.lift θ) s₂ v₀ = evalTransport θ s_u v₀ := by
          rw [evalTransport_eq_of_projHead_eq _ (h2.trans (projHead_applyProjPath_var p₂ i₂).symm)]
          exact (hEq θ hθ he1).2.2 v₀ hv0u
        rw [htr₂]
        exact ihD d₁ (by omega) (exprSize s₁ + exprSize s_u) L₁ (LiftedCtx.id Γ ρ₀)
          (by omega) le_rfl hΓ₁ gs₁ gsu sh₁ shu hv₀ (fun θ' hθ' he1' ↦ by
            have hmh := h2 ▸ mem_head₂ gs₂ (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2 (H θ' hθ' he1')
            rw [(hEq θ' hθ' he1').2.1] at hmh
            exact (bttMem_iff_mem_unSetVal (gsu.isSet _ (ctxIso_sat hθ').2) _).mpr hmh)
          θ hθ he1
      -- Helper extracting tail sort info for `s₁` / `s₂` when neither is a middle sort.
      have tail₁ : ∀ {i₁ p₁}, projHead s₁ = applyProjPath p₁ (.var i₁) → IsSortPath Γ₁ i₁ p₁ →
          IsSortPath Γ (i₁ - (c₁ + d₁)) p₁ ∧ ∀ θ', L₁.lift θ' i₁ = θ' (i₁ - (c₁ + d₁)) := by
        intro i₁ p₁ h1 hp1
        have hge : c₁ + d₁ ≤ i₁ := by
          by_contra hlt
          by_cases hc : i₁ < c₁
          · exact L₁.noSortLt i₁ p₁ hc hp1
          · exact hmid₁ ⟨i₁, p₁, h1, hp1, by omega, by omega⟩
        exact L₁.tailSort i₁ p₁ hge hp1
      have tail₂ : ∀ {i₂ p₂}, projHead s₂ = applyProjPath p₂ (.var i₂) → IsSortPath Γ₂ i₂ p₂ →
          IsSortPath Γ (i₂ - (c₂ + d₂)) p₂ ∧ ∀ θ', L₂.lift θ' i₂ = θ' (i₂ - (c₂ + d₂)) := by
        intro i₂ p₂ h2 hp2
        have hge : c₂ + d₂ ≤ i₂ := by
          by_contra hlt
          by_cases hc : i₂ < c₂
          · exact L₂.noSortLt i₂ p₂ hc hp2
          · exact hmid₂ ⟨i₂, p₂, h2, hp2, by omega, by omega⟩
        exact L₂.tailSort i₂ p₂ hge hp2
      -- Step 2: 4×4 case split on `SetShape Γ₁ s₁` × `SetShape Γ₂ s₂`.
      cases sh₁ with
      | boolType h1 =>
        have hv1 : v₀ ∈ unSetVal (evalElem L₁.env₁ .boolType) := h1 ▸ mem_head₁ gs₁ hρ₁ hv₀
        rw [← bttMem_iff_mem_unSetVal ((goodSet_boolType Γ₁).isSet L₁.env₁ hρ₁),
          eval_boolType, bttMem_semBool] at hv1
        obtain ⟨b, rfl⟩ := hv1
        rw [evalTransport_boolType _ h1]
        cases sh₂ with
        | boolType h2 => rw [evalTransport_boolType _ h2]
        | @sortPath _ _ i₂ p₂ h2 hp2 =>
          obtain ⟨hp2', hlf2⟩ := tail₂ h2 hp2
          obtain ⟨θ', hθ', he1', hslots⟩ :=
            ctxParam_exists_single_fresh hΓ hρ₀ (i₂ - (c₂ + d₂)) p₂ ∅
          have hmem := H θ' hθ' he1'
          rw [evalTransport_boolType _ h1] at hmem
          have hmh : valBool b ∈ unSetVal (evalElem (L₂.lift θ').env₂
              (applyProjPath p₂ (.var i₂))) :=
            h2 ▸ mem_head₂ gs₂ (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2 hmem
          have heq₂ : evalElem (L₂.lift θ').env₂ (applyProjPath p₂ (.var i₂)) =
              evalElem θ'.env₂ (applyProjPath p₂ (.var (i₂ - (c₂ + d₂)))) := by
            rw [evalElem_applyProjPath, evalElem_applyProjPath]
            simp [IsoEnv.env₂_at, hlf2 θ']
          rw [heq₂] at hmh
          have hfr := hslots (i₂ - (c₂ + d₂)) p₂ hp2'
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
          exact absurd rfl ((hfr _ hmh).2.1 b)
        | sigma h2 hnv₂ hnw₂ gv₂ gw₂ _ _ _ _ =>
          have hmh : valBool b ∈ unSetVal (evalElem L₂.env₁ (.sigma _ _)) :=
            h2 ▸ mem_head₂ gs₂ hρ₂ hv₀₂
          have hgs := goodSet_sigma gv₂ gw₂ hnv₂ hnw₂
          have hbm := (bttMem_iff_mem_unSetVal (hgs.isSet _ hρ₂) _).mpr hmh
          rw [eval_sigma, bttMem_semSigma] at hbm
          obtain ⟨x, y, heq, _, _⟩ := hbm
          exact absurd heq (valBool_ne_valPair b x y)
        | pi h2 _ _ _ _ _ _ _ =>
          have hmh : valBool b ∈ unSetVal (evalElem L₂.env₁ (.pi _ _)) :=
            h2 ▸ mem_head₂ gs₂ hρ₂ hv₀₂
          simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at hmh
          obtain ⟨g, hg, _⟩ := mem_semPiSet.mp hmh
          exact absurd hg (valBool_ne_valFun b g)
        | emptyCtx h => exact False.elim (h L₂.env₁ hρ₂)
      | @sortPath _ _ i₁ p₁ h1 hp1 =>
        obtain ⟨hp1', hlf1⟩ := tail₁ h1 hp1
        have hne₁ := applyProjPath_var_ne_forms p₁ i₁
        have hnot₁ : applyProjPath p₁ (.var i₁) ≠ .boolType ∧
            applyProjPath p₁ (.var i₁) ≠ .setType ∧
            (∀ v w, applyProjPath p₁ (.var i₁) ≠ .sigma v w) ∧
            (∀ v w, applyProjPath p₁ (.var i₁) ≠ .pi v w) :=
          ⟨hne₁.1, hne₁.2.1, hne₁.2.2.2.1, hne₁.2.2.2.2⟩
        have htr_mem : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' → θ'.env₁ = ρ₀ →
            evalTransport (L₁.lift θ') s₁ v₀ ∈
              unSetVal (evalElem θ'.env₂ (applyProjPath p₁ (.var (i₁ - (c₁ + d₁))))) := by
          intro θ' hθ' he1'
          have h1m := h1 ▸ mem_head₁ gs₁ (ctxIso_sat (L₁.ctxIso θ' hθ' he1')).2
            (gs₁.mapMem _ (L₁.ctxIso θ' hθ' he1') v₀ (L₁.env₁_eq θ' hθ' he1' ▸ hv₀))
          have heq₁ : evalElem (L₁.lift θ').env₂ (applyProjPath p₁ (.var i₁)) =
              evalElem θ'.env₂ (applyProjPath p₁ (.var (i₁ - (c₁ + d₁)))) := by
            rw [evalElem_applyProjPath, evalElem_applyProjPath]
            simp [IsoEnv.env₂_at, hlf1 θ']
          rwa [← heq₁]
        cases sh₂ with
        | boolType h2 =>
          obtain ⟨θ', hθ', he1', hslots⟩ :=
            ctxParam_exists_single_fresh hΓ hρ₀ (i₁ - (c₁ + d₁)) p₁ ∅
          have hfr := hslots (i₁ - (c₁ + d₁)) p₁ hp1'
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
          have hmh : evalTransport (L₁.lift θ') s₁ v₀ ∈
              unSetVal (evalElem (L₂.lift θ').env₂ .boolType) :=
            h2 ▸ mem_head₂ gs₂ (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2 (H θ' hθ' he1')
          rw [← bttMem_iff_mem_unSetVal ((goodSet_boolType Γ₂).isSet _
              (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2), eval_boolType, bttMem_semBool] at hmh
          obtain ⟨b, hb⟩ := hmh
          exact absurd hb ((hfr _ (htr_mem θ' hθ' he1')).2.1 b)
        | @sortPath _ _ i₂ p₂ h2 hp2 =>
          obtain ⟨hp2', hlf2⟩ := tail₂ h2 hp2
          by_cases hsame : i₁ - (c₁ + d₁) = i₂ - (c₂ + d₂) ∧ p₁ = p₂
          · obtain ⟨hi, hp⟩ := hsame; subst hp
            have hne₂ := applyProjPath_var_ne_forms p₁ i₂
            have hnot₂ : applyProjPath p₁ (.var i₂) ≠ .boolType ∧
                applyProjPath p₁ (.var i₂) ≠ .setType ∧
                (∀ v w, applyProjPath p₁ (.var i₂) ≠ .sigma v w) ∧
                (∀ v w, applyProjPath p₁ (.var i₂) ≠ .pi v w) :=
              ⟨hne₂.1, hne₂.2.1, hne₂.2.2.2.1, hne₂.2.2.2.2⟩
            obtain ⟨A₁, A₂, f, htree₁, _, _, _⟩ :=
              ctxIso_sort_of_isSortPath (L₁.ctxIso θ hθ he1) hp1
            have htree₂ : isoProj (L₂.lift θ) (applyProjPath p₁ (.var i₂)) = .sort A₁ A₂ f := by
              rw [isoProj_applyProjPath, isoProj_var, hlf2 θ, ← hi, ← hlf1 θ]
              simpa [isoProj_applyProjPath] using htree₁
            rw [evalTransport_sort _ h1 hnot₁ htree₁, evalTransport_sort _ h2 hnot₂ htree₂]
          · obtain ⟨θ', hθ', he1', hslots⟩ := ctxParam_exists_single_fresh hΓ hρ₀
              (i₁ - (c₁ + d₁)) p₁
              (unSetVal (evalElem ρ₀ (applyProjPath p₂ (.var (i₂ - (c₂ + d₂))))))
            have hfr1 := hslots (i₁ - (c₁ + d₁)) p₁ hp1'
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr1
            have hfr2 := hslots (i₂ - (c₂ + d₂)) p₂ hp2'
            have hne : ¬ (i₂ - (c₂ + d₂) = i₁ - (c₁ + d₁) ∧ p₂ = p₁) :=
              fun ⟨h1', h2'⟩ ↦ hsame ⟨h1'.symm, h2'.symm⟩
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hfr2
            have hmh : evalTransport (L₁.lift θ') s₁ v₀ ∈
                unSetVal (evalElem (L₂.lift θ').env₂ (applyProjPath p₂ (.var i₂))) :=
              h2 ▸ mem_head₂ gs₂ (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2 (H θ' hθ' he1')
            have heq₂ : evalElem (L₂.lift θ').env₂ (applyProjPath p₂ (.var i₂)) =
                evalElem θ'.env₂ (applyProjPath p₂ (.var (i₂ - (c₂ + d₂)))) := by
              rw [evalElem_applyProjPath, evalElem_applyProjPath]
              simp [IsoEnv.env₂_at, hlf2 θ']
            rw [heq₂, hfr2] at hmh
            exact absurd hmh (hfr1 _ (htr_mem θ' hθ' he1')).1
        | sigma h2 hnv₂ hnw₂ gv₂ gw₂ _ _ _ _ =>
          obtain ⟨θ', hθ', he1', hslots⟩ :=
            ctxParam_exists_single_fresh hΓ hρ₀ (i₁ - (c₁ + d₁)) p₁ ∅
          have hfr := hslots (i₁ - (c₁ + d₁)) p₁ hp1'
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
          have hmh : evalTransport (L₁.lift θ') s₁ v₀ ∈
              unSetVal (evalElem (L₂.lift θ').env₂ (.sigma _ _)) :=
            h2 ▸ mem_head₂ gs₂ (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2 (H θ' hθ' he1')
          have hgs := goodSet_sigma gv₂ gw₂ hnv₂ hnw₂
          have hbm := (bttMem_iff_mem_unSetVal (hgs.isSet _
            (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2) _).mpr hmh
          rw [eval_sigma, bttMem_semSigma] at hbm
          obtain ⟨a, b, hab, _, _⟩ := hbm
          exact absurd hab ((hfr _ (htr_mem θ' hθ' he1')).2.2.1 a b)
        | pi h2 _ _ _ _ _ _ _ =>
          obtain ⟨θ', hθ', he1', hslots⟩ :=
            ctxParam_exists_single_fresh hΓ hρ₀ (i₁ - (c₁ + d₁)) p₁ ∅
          have hfr := hslots (i₁ - (c₁ + d₁)) p₁ hp1'
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
          have hmh : evalTransport (L₁.lift θ') s₁ v₀ ∈
              unSetVal (evalElem (L₂.lift θ').env₂ (.pi _ _)) :=
            h2 ▸ mem_head₂ gs₂ (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2 (H θ' hθ' he1')
          simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at hmh
          obtain ⟨g, hg, _⟩ := mem_semPiSet.mp hmh
          exact absurd hg ((hfr _ (htr_mem θ' hθ' he1')).2.2.2.1 g)
        | emptyCtx h => exact False.elim (h L₂.env₁ hρ₂)
      | @sigma _ _ v₁ w₁ h1 hnv₁ hnw₁ gv₁ gw₁ sv₁ sw₁ hlv₁ hlw₁ =>
        have hgs₁ := goodSet_sigma gv₁ gw₁ hnv₁ hnw₁
        have hv1m : bttMem v₀ (eval L₁.env₁ (.sigma v₁ w₁)) :=
          (bttMem_iff_mem_unSetVal (hgs₁.isSet L₁.env₁ hρ₁) v₀).mpr (h1 ▸ mem_head₁ gs₁ hρ₁ hv₀)
        rw [eval_sigma, bttMem_semSigma] at hv1m
        obtain ⟨a₀, b₀, rfl, ha₀, hb₀⟩ := hv1m
        cases sh₂ with
        | boolType h2 =>
          have hmh := h2 ▸ mem_head₂ gs₂ hρ₂ hv₀₂
          rw [← bttMem_iff_mem_unSetVal ((goodSet_boolType Γ₂).isSet L₂.env₁ hρ₂),
            eval_boolType, bttMem_semBool] at hmh
          obtain ⟨b, hb⟩ := hmh
          exact absurd hb.symm (valBool_ne_valPair b a₀ b₀)
        | @sortPath _ _ i₂ p₂ h2 hp2 =>
          obtain ⟨hp2', hlf2⟩ := tail₂ h2 hp2
          obtain ⟨θ', hθ', he1', hslots⟩ :=
            ctxParam_exists_single_fresh hΓ hρ₀ (i₂ - (c₂ + d₂)) p₂ ∅
          have hmem := H θ' hθ' he1'
          rw [evalTransport_sigma _ h1, fstVal_valPair, sndVal_valPair] at hmem
          have hmh := h2 ▸ mem_head₂ gs₂ (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2 hmem
          have heq₂ : evalElem (L₂.lift θ').env₂ (applyProjPath p₂ (.var i₂)) =
              evalElem θ'.env₂ (applyProjPath p₂ (.var (i₂ - (c₂ + d₂)))) := by
            rw [evalElem_applyProjPath, evalElem_applyProjPath]
            simp [IsoEnv.env₂_at, hlf2 θ']
          rw [heq₂] at hmh
          have hfr := hslots (i₂ - (c₂ + d₂)) p₂ hp2'
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
          exact absurd rfl ((hfr _ hmh).2.2.1 _ _)
        | @sigma _ _ v₂ w₂ h2 hnv₂ hnw₂ gv₂ gw₂ sv₂ sw₂ hlv₂ hlw₂ =>
          have hgs₂ := goodSet_sigma gv₂ gw₂ hnv₂ hnw₂
          have hpair : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' → θ'.env₁ = ρ₀ →
              bttMem (evalTransport (L₁.lift θ') v₁ a₀) (eval (L₂.lift θ').env₂ v₂) ∧
              bttMem (evalTransport (IsoEnv.cons (.fixed a₀ (evalTransport (L₁.lift θ') v₁ a₀))
                (L₁.lift θ')) w₁ b₀)
                (eval (Env.cons (evalTransport (L₁.lift θ') v₁ a₀) (L₂.lift θ').env₂) w₂) := by
            intro θ' hθ' he1'
            have hmem := H θ' hθ' he1'
            rw [evalTransport_sigma _ h1, fstVal_valPair, sndVal_valPair] at hmem
            have hbm := (bttMem_iff_mem_unSetVal
              (hgs₂.isSet _ (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2) _).mpr
              (h2 ▸ mem_head₂ gs₂ (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2 hmem)
            rw [eval_sigma, bttMem_semSigma] at hbm
            obtain ⟨x, y, hxy, hx, hy⟩ := hbm
            obtain ⟨rfl, rfl⟩ := valPair_inj.mp hxy
            exact ⟨hx, hy⟩
          have hv_eq : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' → θ'.env₁ = ρ₀ →
              evalTransport (L₁.lift θ') v₁ a₀ = evalTransport (L₂.lift θ') v₂ a₀ :=
            fun θ' hθ' he1' ↦ ihN (exprSize v₁ + exprSize v₂) (by omega) L₁ L₂ hD le_rfl hΓ₁
              gv₁ gv₂ sv₁ sv₂ ha₀ (fun θ'' hθ'' he1'' ↦ (hpair θ'' hθ'' he1'').1) θ' hθ' he1'
          have ha₀₂ : bttMem a₀ (eval L₂.env₁ v₂) := by
            have hbm := (bttMem_iff_mem_unSetVal (hgs₂.isSet L₂.env₁ hρ₂) _).mpr
              (h2 ▸ mem_head₂ gs₂ hρ₂ hv₀₂)
            rw [eval_sigma, bttMem_semSigma] at hbm
            obtain ⟨x, y, hxy, hx, _⟩ := hbm
            obtain ⟨rfl, _⟩ := valPair_inj.mp hxy; exact hx
          let L₁' := L₁.consSet gv₁ hnv₁ ha₀
          let L₂' := L₂.consSet gv₂ hnv₂ ha₀₂
          have hw_eq := ihN (exprSize w₁ + exprSize w₂) (by omega) L₁' L₂' hD le_rfl
            (ctxParam_decl_set hΓ₁ gv₁ hnv₁) gw₁ gw₂ sw₁ sw₂ hb₀ (fun θ' hθ' he1' ↦ by
              have hp := (hpair θ' hθ' he1').2
              simpa [L₁', L₂', LiftedCtx.consSet, IsoEnv.env₂_cons, hv_eq θ' hθ' he1'] using hp)
            θ hθ he1
          rw [evalTransport_sigma _ h1, evalTransport_sigma _ h2, fstVal_valPair, sndVal_valPair,
            hv_eq θ hθ he1]
          congr 1
          simpa [L₁', L₂', LiftedCtx.consSet, hv_eq θ hθ he1] using hw_eq
        | pi h2 _ _ _ _ _ _ _ =>
          have hmh := h2 ▸ mem_head₂ gs₂ hρ₂ hv₀₂
          simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at hmh
          obtain ⟨g, hg, _⟩ := mem_semPiSet.mp hmh
          exact absurd hg (valPair_ne_valFun a₀ b₀ g)
        | emptyCtx h => exact False.elim (h L₂.env₁ hρ₂)
      | @pi _ _ v₁ w₁ h1 hnv₁ gv₁ gw₁ sv₁ sw₁ hlv₁ hlw₁ =>
        have hgs₁ := goodSet_pi gv₁ gw₁ hnv₁ hΓ₁.symm
        have hv1m : bttMem v₀ (eval L₁.env₁ (.pi v₁ w₁)) :=
          (bttMem_iff_mem_unSetVal (hgs₁.isSet L₁.env₁ hρ₁) v₀).mpr (h1 ▸ mem_head₁ gs₁ hρ₁ hv₀)
        rw [eval_pi, bttMem_valSet] at hv1m
        obtain ⟨g₀, hg₀, _⟩ := mem_semPiSet.mp hv1m
        cases sh₂ with
        | boolType h2 =>
          have hmh := h2 ▸ mem_head₂ gs₂ hρ₂ hv₀₂
          rw [← bttMem_iff_mem_unSetVal ((goodSet_boolType Γ₂).isSet L₂.env₁ hρ₂),
            eval_boolType, bttMem_semBool] at hmh
          obtain ⟨b, hb⟩ := hmh
          exact absurd (hb.symm.trans hg₀) (valBool_ne_valFun b g₀)
        | @sortPath _ _ i₂ p₂ h2 hp2 =>
          obtain ⟨hp2', hlf2⟩ := tail₂ h2 hp2
          obtain ⟨θ', hθ', he1', hslots⟩ :=
            ctxParam_exists_single_fresh hΓ hρ₀ (i₂ - (c₂ + d₂)) p₂ ∅
          have h1m : evalTransport (L₁.lift θ') s₁ v₀ ∈
              unSetVal (evalElem (L₁.lift θ').env₂ (.pi v₁ w₁)) :=
            h1 ▸ mem_head₁ gs₁ (ctxIso_sat (L₁.ctxIso θ' hθ' he1')).2
              (gs₁.mapMem _ (L₁.ctxIso θ' hθ' he1') v₀ (L₁.env₁_eq θ' hθ' he1' ▸ hv₀))
          simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at h1m
          obtain ⟨g, hg, _⟩ := mem_semPiSet.mp h1m
          have hmh := h2 ▸ mem_head₂ gs₂ (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2 (H θ' hθ' he1')
          have heq₂ : evalElem (L₂.lift θ').env₂ (applyProjPath p₂ (.var i₂)) =
              evalElem θ'.env₂ (applyProjPath p₂ (.var (i₂ - (c₂ + d₂)))) := by
            rw [evalElem_applyProjPath, evalElem_applyProjPath]
            simp [IsoEnv.env₂_at, hlf2 θ']
          rw [heq₂] at hmh
          have hfr := hslots (i₂ - (c₂ + d₂)) p₂ hp2'
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
          exact absurd hg ((hfr _ hmh).2.2.2.1 g)
        | sigma h2 hnv₂ hnw₂ gv₂ gw₂ _ _ _ _ =>
          have hmh := h2 ▸ mem_head₂ gs₂ hρ₂ hv₀₂
          have hgs₂ := goodSet_sigma gv₂ gw₂ hnv₂ hnw₂
          have hbm := (bttMem_iff_mem_unSetVal (hgs₂.isSet L₂.env₁ hρ₂) _).mpr hmh
          rw [eval_sigma, bttMem_semSigma] at hbm
          obtain ⟨a, b, hab, _, _⟩ := hbm
          exact absurd (hab.symm.trans hg₀) (valPair_ne_valFun a b g₀)
        | emptyCtx h => exact False.elim (h L₂.env₁ hρ₂)
        | @pi _ _ v₂ w₂ h2 hnv₂ gv₂ gw₂ sv₂ sw₂ hlv₂ hlw₂ =>
          have hdom_all : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' → θ'.env₁ = ρ₀ →
              unSetVal (evalElem (L₁.lift θ').env₂ v₁) =
                unSetVal (evalElem (L₂.lift θ').env₂ v₂) ∧
              evalTransport (L₁.lift θ') s₁ v₀ ∈
                semPiSet (unSetVal (evalElem (L₂.lift θ').env₂ v₂))
                  (fun a' ↦ unSetVal (evalElem (Env.cons a' (L₂.lift θ').env₂) w₂)) := by
            intro θ' hθ' he1'
            have h1m : evalTransport (L₁.lift θ') s₁ v₀ ∈
                unSetVal (evalElem (L₁.lift θ').env₂ (.pi v₁ w₁)) :=
              h1 ▸ mem_head₁ gs₁ (ctxIso_sat (L₁.ctxIso θ' hθ' he1')).2
                (gs₁.mapMem _ (L₁.ctxIso θ' hθ' he1') v₀ (L₁.env₁_eq θ' hθ' he1' ▸ hv₀))
            have h2m : evalTransport (L₁.lift θ') s₁ v₀ ∈
                unSetVal (evalElem (L₂.lift θ').env₂ (.pi v₂ w₂)) :=
              h2 ▸ mem_head₂ gs₂ (ctxIso_sat (L₂.ctxIso θ' hθ' he1')).2 (H θ' hθ' he1')
            simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at h1m h2m
            exact ⟨dom_eq_of_mem_semPiSet_inter h1m h2m, h2m⟩
          have hdom0 : unSetVal (evalElem L₁.env₁ v₁) = unSetVal (evalElem L₂.env₁ v₂) := by
            obtain ⟨θid, hθid, he1id, _, hid⟩ := hΓ.idIso ρ₀ hρ₀
            have hd := (hdom_all θid hθid he1id).1
            rwa [liftedCtx_env₂_of_id L₁ hθid he1id hid,
              liftedCtx_env₂_of_id L₂ hθid he1id hid] at hd
          have hdom_eq : ∀ {a₀ : ZFSet.{u}}, a₀ ∈ unSetVal (evalElem L₁.env₁ v₁) →
              ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' → θ'.env₁ = ρ₀ →
              evalTransport (L₁.lift θ') v₁ a₀ = evalTransport (L₂.lift θ') v₂ a₀ := by
            intro a₀ ha₀ θ' hθ' he1'
            have ha₀m := (bttMem_iff_mem_unSetVal (gv₁.isSet L₁.env₁ hρ₁) a₀).mpr ha₀
            refine ihN (exprSize v₁ + exprSize v₂) (by omega) L₁ L₂ hD le_rfl hΓ₁
              gv₁ gv₂ sv₁ sv₂ ha₀m (fun θ'' hθ'' he1'' ↦ ?_) θ' hθ' he1'
            have hm1 := gv₁.mapMem _ (L₁.ctxIso θ'' hθ'' he1'') a₀
              (L₁.env₁_eq θ'' hθ'' he1'' ▸ ha₀m)
            have h1u := (bttMem_iff_mem_unSetVal
              (gv₁.isSet _ (ctxIso_sat (L₁.ctxIso θ'' hθ'' he1'')).2) _).mp hm1
            rw [(hdom_all θ'' hθ'' he1'').1] at h1u
            exact (bttMem_iff_mem_unSetVal
              (gv₂.isSet _ (ctxIso_sat (L₂.ctxIso θ'' hθ'' he1'')).2) _).mpr h1u
          rw [evalTransport_pi _ h1, evalTransport_pi _ h2, L₁.env₁_eq θ hθ he1,
            L₂.env₁_eq θ hθ he1, (hdom_all θ hθ he1).1]
          apply mkFunVal_congr; intro z' hz'
          have hz'₁ : z' ∈ unSetVal (evalElem (L₁.lift θ).env₂ v₁) := (hdom_all θ hθ he1).1 ▸ hz'
          have hL1θ := L₁.ctxIso θ hθ he1
          have hL1θs := hΓ₁.symm _ hL1θ
          have hz'm₁ := (bttMem_iff_mem_unSetVal (gv₁.isSet _ (ctxIso_sat hL1θ).2) z').mpr hz'₁
          have ha₀m : bttMem (evalTransport (L₁.lift θ).symm v₁ z') (eval L₁.env₁ v₁) := by
            have := gv₁.mapMem _ hL1θs z' (by simpa using hz'm₁)
            simpa [L₁.env₁_eq θ hθ he1] using this
          have ha₀ := (bttMem_iff_mem_unSetVal (gv₁.isSet L₁.env₁ hρ₁) _).mp ha₀m
          set a₀ := evalTransport (L₁.lift θ).symm v₁ z'
          have htr_z' : evalTransport (L₁.lift θ) v₁ a₀ = z' := gv₁.symmRight _ hL1θ hL1θs z' hz'm₁
          have hinv₁ : invOnSet (unSetVal (evalElem L₁.env₁ v₁))
              (evalTransport (L₁.lift θ) v₁) z' = a₀ := by
            rw [← htr_z']
            refine invOnSet_apply ha₀ fun x hx y hy hxy ↦ ?_
            have hxm := (bttMem_iff_mem_unSetVal (gv₁.isSet L₁.env₁ hρ₁) x).mpr hx
            have hym := (bttMem_iff_mem_unSetVal (gv₁.isSet L₁.env₁ hρ₁) y).mpr hy
            rw [← gv₁.symmLeft _ hL1θ hL1θs x (L₁.env₁_eq θ hθ he1 ▸ hxm),
              ← gv₁.symmLeft _ hL1θ hL1θs y (L₁.env₁_eq θ hθ he1 ▸ hym), hxy]
          have hinv₂ : invOnSet (unSetVal (evalElem L₂.env₁ v₂))
              (evalTransport (L₂.lift θ) v₂) z' = a₀ := by
            rw [← hdom0, ← htr_z', hdom_eq ha₀ θ hθ he1]
            refine invOnSet_apply ha₀ fun x hx y hy hxy ↦ ?_
            rw [← hdom_eq hx θ hθ he1, ← hdom_eq hy θ hθ he1] at hxy
            have hxm := (bttMem_iff_mem_unSetVal (gv₁.isSet L₁.env₁ hρ₁) x).mpr hx
            have hym := (bttMem_iff_mem_unSetVal (gv₁.isSet L₁.env₁ hρ₁) y).mpr hy
            rw [← gv₁.symmLeft _ hL1θ hL1θs x (L₁.env₁_eq θ hθ he1 ▸ hxm),
              ← gv₁.symmLeft _ hL1θ hL1θs y (L₁.env₁_eq θ hθ he1 ▸ hym), hxy]
          dsimp only; rw [hinv₁, hinv₂]
          have ha₀₂ : bttMem a₀ (eval L₂.env₁ v₂) :=
            (bttMem_iff_mem_unSetVal (gv₂.isSet L₂.env₁ hρ₂) a₀).mpr (hdom0 ▸ ha₀)
          let L₁' := L₁.consSet gv₁ hnv₁ ha₀m
          let L₂' := L₂.consSet gv₂ hnv₂ ha₀₂
          have hb₀m : bttMem (appVal v₀ a₀) (eval L₁'.env₁ w₁) :=
            (bttMem_iff_mem_unSetVal (gw₁.isSet _ (sat_cons_decl.mpr ⟨hρ₁, ha₀m⟩)) _).mpr
              (appVal_mem_of_mem_semPiSet hv1m ha₀)
          have hres := ihN (exprSize w₁ + exprSize w₂) (by omega) L₁' L₂' hD le_rfl
            (ctxParam_decl_set hΓ₁ gv₁ hnv₁) gw₁ gw₂ sw₁ sw₂ hb₀m (fun θ' hθ' he1' ↦ by
              have hL1' := L₁.ctxIso θ' hθ' he1'
              have hL1's := hΓ₁.symm _ hL1'
              have hza₁ : evalTransport (L₁.lift θ') v₁ a₀ ∈
                  unSetVal (evalElem (L₁.lift θ').env₂ v₁) :=
                (bttMem_iff_mem_unSetVal (gv₁.isSet _ (ctxIso_sat hL1').2) _).mp
                  (gv₁.mapMem _ hL1' a₀ (L₁.env₁_eq θ' hθ' he1' ▸ ha₀m))
              have hza₂ : evalTransport (L₁.lift θ') v₁ a₀ ∈
                  unSetVal (evalElem (L₂.lift θ').env₂ v₂) := (hdom_all θ' hθ' he1').1 ▸ hza₁
              have happ := appVal_mem_of_mem_semPiSet (hdom_all θ' hθ' he1').2 hza₂
              rw [evalTransport_pi _ h1, appVal_mkFunVal hza₁] at happ
              have hinv' : invOnSet (unSetVal (evalElem (L₁.lift θ').env₁ v₁))
                  (evalTransport (L₁.lift θ') v₁) (evalTransport (L₁.lift θ') v₁ a₀) = a₀ := by
                refine invOnSet_apply (L₁.env₁_eq θ' hθ' he1' ▸ ha₀) fun x hx y hy hxy ↦ ?_
                have hxm := (bttMem_iff_mem_unSetVal (gv₁.isSet _ (ctxIso_sat hL1').1) x).mpr hx
                have hym := (bttMem_iff_mem_unSetVal (gv₁.isSet _ (ctxIso_sat hL1').1) y).mpr hy
                rw [← gv₁.symmLeft _ hL1' hL1's x hxm, ← gv₁.symmLeft _ hL1' hL1's y hym, hxy]
              dsimp only at happ; rw [hinv'] at happ
              have hsat₂ := (ctxIso_sat (L₂'.ctxIso θ' hθ' he1')).2
              have hEq₂ : (L₂'.lift θ').env₂ =
                  Env.cons (evalTransport (L₁.lift θ') v₁ a₀) (L₂.lift θ').env₂ := by
                simp [L₂', LiftedCtx.consSet, IsoEnv.env₂_cons, hdom_eq ha₀ θ' hθ' he1']
              rw [hEq₂] at hsat₂ ⊢
              exact (bttMem_iff_mem_unSetVal (gw₂.isSet _ hsat₂) _).mpr
                (by simpa [L₁', LiftedCtx.consSet] using happ))
            θ hθ he1
          simpa [L₁', L₂', LiftedCtx.consSet, ← hdom_eq ha₀ θ hθ he1, htr_z'] using hres
      | emptyCtx h => exact False.elim (h L₁.env₁ hρ₁)

end LiftedCoherence

section TypeIsoCoherenceSection

/-- Stripping outer class `.sub` wrappers preserves `GoodType`, `isoOfTerm`, and `TypeIso`. -/
private lemma stripSub_goodType_and_typeIso : ∀ {Γ : Ctx} {σ : Expr},
    isClassShape σ = true → GoodType.{u} Γ σ →
    GoodType.{u} Γ (stripSub σ) ∧ isClassShape (stripSub σ) = true ∧
      (∀ (θ : IsoEnv.{u}) (e : Expr), isoOfTerm θ e σ = isoOfTerm θ e (stripSub σ)) ∧
      (∀ (θ : IsoEnv.{u}) (t : IsoTree.{u}), TypeIso θ σ t → TypeIso θ (stripSub σ) t)
  | _, .setType, _, _ => ⟨trivial, rfl, fun _ _ ↦ rfl, fun _ _ h ↦ h⟩
  | _, .sigma _ _, hc, hg => ⟨hg, hc, fun _ _ ↦ rfl, fun _ _ h ↦ h⟩
  | _, .sub τ φ, hc, hg => by
      simp only [isClassShape] at hc
      simp only [GoodType, hc, ↓reduceIte] at hg
      obtain ⟨h1, h2, h3, h4⟩ := stripSub_goodType_and_typeIso hc hg.1
      exact ⟨h1, h2, fun θ e ↦ by simpa [hc] using h3 θ e,
        fun θ t ht ↦ h4 θ t ((typeIso_sub_of_isClassShape hc).mp ht).1⟩
  | _, .var _, h, _ | _, .boolType, h, _ | _, .boolLit _, h, _ | _, .pair _ _, h, _
  | _, .fst _, h, _ | _, .snd _, h, _ | _, .pi _ _, h, _ | _, .lam _ _, h, _ | _, .app _ _, h, _
  | _, .eq _ _, h, _ | _, .isoEq _ _ _, h, _ | _, .forallE _ _, h, _ | _, .existsE _ _, h, _
  | _, .notE _, h, _ | _, .orE _ _, h, _ | _, .andE _ _, h, _ | _, .impE _ _, h, _
  | _, .iffE _ _, h, _ | _, .theE _ _, h, _ => Bool.noConfusion h

/-- A `LiftedCtx` preserves `NoValSet` on every `SetShape`/`GoodSet` set under a base `FreshEnv`. -/
private lemma noValSet_of_lifted_setShape {Γ : Ctx} {ρ₀ : Env.{u}}
    (hΓ : CtxParam.{u} Γ) (hfr : FreshEnv Γ ∅ ρ₀) :
    ∀ {Γ' : Ctx} {c d : ℕ} (L : LiftedCtx.{u} Γ Γ' ρ₀ c d) {s : Expr} {y : ZFSet.{u}},
    SetShape.{u} Γ' s → GoodSet.{u} Γ' s → bttMem y (eval L.env₁ s) → NoValSet y := by
  intro Γ' c d L s y sh
  induction sh generalizing c d y with
  | boolType h =>
    intro gs hy
    have hρ' := liftedCtx_sat_env₁ hΓ hfr.1 L
    have hmh := h ▸ mem_unSetVal_projHead L.env₁ _
      ((bttMem_iff_mem_unSetVal (gs.isSet _ hρ') y).mp hy)
    rw [← bttMem_iff_mem_unSetVal ((goodSet_boolType _).isSet _ hρ'), eval_boolType,
      bttMem_semBool] at hmh
    obtain ⟨b, rfl⟩ := hmh
    exact noValSet_valBool b
  | @sortPath Γ' s i p h hp =>
    intro gs hy
    have hρ' := liftedCtx_sat_env₁ hΓ hfr.1 L
    have hmh := h ▸ mem_unSetVal_projHead L.env₁ _
      ((bttMem_iff_mem_unSetVal (gs.isSet _ hρ') y).mp hy)
    by_cases hlt : i < c
    · exact False.elim (L.noSortLt i p hlt hp)
    · by_cases hmid : i < c + d
      · obtain ⟨s_u, gsu, _, hEq⟩ := L.midSort i p (by omega) hmid hp
        obtain ⟨θid, hθid, he1, _, _⟩ := hΓ.idIso ρ₀ hfr.1
        rw [(hEq θid hθid he1).1] at hmh
        exact (gsu.freshNoValSet ∅ ρ₀ hfr y
          ((bttMem_iff_mem_unSetVal (gsu.isSet ρ₀ hfr.1) y).mpr hmh)).1
      · obtain ⟨hp', hlf⟩ := L.tailSort i p (by omega) hp
        obtain ⟨θid, hθid, he1, _, _⟩ := hΓ.idIso ρ₀ hfr.1
        have heq : evalElem L.env₁ (applyProjPath p (.var i)) =
            evalElem ρ₀ (applyProjPath p (.var (i - (c + d)))) := by
          rw [← L.env₁_eq θid hθid he1, evalElem_applyProjPath, evalElem_applyProjPath]
          simp only [evalElem_eq_toElem, eval_var, SemVal.toElem_elem, IsoEnv.env₁_at, hlf θid]
          exact congrArg (followPath p) (congrFun he1 _)
        rw [heq] at hmh
        exact noValSet_of_isFreshVal (hfr.2 (i - (c + d)) p hp' y hmh)
  | @sigma Γ' s v w h hnv hnw gv gw _ _ _ _ ihv ihw =>
    intro gs hy
    have hρ' := liftedCtx_sat_env₁ hΓ hfr.1 L
    have hgs := goodSet_sigma gv gw hnv hnw
    have hbm := (bttMem_iff_mem_unSetVal (hgs.isSet _ hρ') y).mpr
      (h ▸ mem_unSetVal_projHead L.env₁ _ ((bttMem_iff_mem_unSetVal (gs.isSet _ hρ') y).mp hy))
    rw [eval_sigma, bttMem_semSigma] at hbm
    obtain ⟨a, b, rfl, ha, hb⟩ := hbm
    exact noValSet_valPair (ihv L gv ha) (ihw (L.consSet gv hnv ha) gw hb)
  | pi h _ _ _ _ _ _ _ _ _ =>
    intro gs hy
    have hρ' := liftedCtx_sat_env₁ hΓ hfr.1 L
    have hmh := h ▸ mem_unSetVal_projHead L.env₁ _
      ((bttMem_iff_mem_unSetVal (gs.isSet _ hρ') y).mp hy)
    simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at hmh
    obtain ⟨g, rfl, _⟩ := mem_semPiSet.mp hmh
    exact noValSet_valFun g
  | emptyCtx h => intro _ _; exact False.elim (h L.env₁ (liftedCtx_sat_env₁ hΓ hfr.1 L))

/-- Helper: `stripSub` never returns a `.sub` expression. -/
private lemma stripSub_ne_sub : ∀ (e τ φ : Expr), stripSub e ≠ .sub τ φ
  | .sub τ _, τ', φ' => stripSub_ne_sub τ τ' φ'
  | .var _, _, _ | .setType, _, _ | .boolType, _, _ | .boolLit _, _, _ | .sigma _ _, _, _
  | .pair _ _, _, _ | .fst _, _, _ | .snd _, _, _ | .pi _ _, _, _ | .lam _ _, _, _
  | .app _ _, _, _ | .eq _ _, _, _ | .isoEq _ _ _, _, _ | .forallE _ _, _, _ | .existsE _ _, _, _
  | .notE _, _, _ | .orE _ _, _, _ | .andE _ _, _, _ | .impE _ _, _, _ | .iffE _ _, _, _
  | .theE _ _, _, _ => Expr.noConfusion

/-- Helper: unpack `GoodType` for a class `.sub`. -/
private lemma goodType_sub_class {Γ : Ctx} {τ φ : Expr} (hc : isClassShape τ = true) :
    GoodType.{u} Γ (.sub τ φ) ↔
      GoodType.{u} Γ τ ∧
        (∀ θ : IsoEnv.{u}, CtxIso (.decl τ :: Γ) θ → eval θ.env₁ φ = eval θ.env₂ φ) := by
  simp [goodType_sub_iff, hc]

/-- Helper: unpack `GoodType` for a class `.sigma`. -/
private lemma goodType_sigma_class {Γ : Ctx} {τ γ : Expr}
    (hc : (isClassShape τ || isClassShape γ) = true) :
    GoodType.{u} Γ (.sigma τ γ) ↔
      GoodType.{u} Γ τ ∧ CtxParam.{u} (.decl τ :: Γ) ∧ GoodType.{u} (.decl τ :: Γ) γ := by
  simp [goodType_sigma_iff, hc]

/-- Helper: obtain a fresh satisfying environment from `CtxParam Γ` and `∃ ρ, Sat Γ ρ`. -/
private lemma exists_fresh_env {Γ : Ctx} (hΓ : CtxParam.{u} Γ) (hSat : ∃ ρ : Env.{u}, Sat Γ ρ)
    (B : ZFSet.{u}) : ∃ ρf : Env.{u}, FreshEnv Γ B ρf := by
  obtain ⟨ρ₀, hρ₀⟩ := hSat
  obtain ⟨θf, _, _, hfr⟩ := ctxParam_exists_fresh hΓ hρ₀ B
  exact ⟨θf.env₂, hfr⟩

/-- Helper: stripping outer class `.sub` wrappers preserves semantic membership. -/
private lemma bttMem_stripSub : ∀ {σ : Expr} {ρ : Env.{u}} {v : ZFSet.{u}},
    bttMem v (eval ρ σ) → bttMem v (eval ρ (stripSub σ))
  | .sub τ _, ρ, v, h => by
      rw [eval_sub, bttMem_semSub] at h
      exact bttMem_stripSub (σ := τ) h.1
  | .var _, _, _, h | .setType, _, _, h | .boolType, _, _, h | .boolLit _, _, _, h
  | .sigma _ _, _, _, h | .pair _ _, _, _, h | .fst _, _, _, h | .snd _, _, _, h
  | .pi _ _, _, _, h | .lam _ _, _, _, h | .app _ _, _, _, h | .eq _ _, _, _, h
  | .isoEq _ _ _, _, _, h | .forallE _ _, _, _, h | .existsE _ _, _, _, h
  | .notE _, _, _, h | .orE _ _, _, _, h | .andE _ _, _, _, h | .impE _ _, _, _, h
  | .iffE _ _, _, _, h | .theE _ _, _, _, h => h

/-- Non-class case of `typeIso_coherence`, factored so all 19 non-class constructors share one
proof. -/
private lemma typeIso_coherence_set {Γ : Ctx} (hΓ : CtxParam.{u} Γ)
    (hSat : ∃ ρ : Env.{u}, Sat Γ ρ)
    {Γ₁ Γ₂ : Ctx} {d₁ d₂ : ℕ}
    (L₁ : ∀ ρ₀, Sat Γ ρ₀ → LiftedCtx.{u} Γ Γ₁ ρ₀ 0 d₁)
    (L₂ : ∀ ρ₀, Sat Γ ρ₀ → LiftedCtx.{u} Γ Γ₂ ρ₀ 0 d₂)
    {σ₁ σ₂ e : Expr} (hnc₂ : isClassShape σ₂ = false)
    (hΓ₁ : CtxParam.{u} Γ₁) (hg₁ : GoodType.{u} Γ₁ σ₁) (hg₂ : GoodType.{u} Γ₂ σ₂)
    (h1 : ∀ ρ₀ (hρ₀ : Sat Γ ρ₀) (θ : IsoEnv.{u}), CtxIso Γ θ → θ.env₁ = ρ₀ →
      TypeIso ((L₁ ρ₀ hρ₀).lift θ) σ₁ (isoOfTerm θ e σ₁) ∧
      bttMem (evalElem θ.env₁ e) (eval ((L₁ ρ₀ hρ₀).lift θ).env₁ σ₁) ∧
      bttMem (evalElem θ.env₂ e) (eval ((L₁ ρ₀ hρ₀).lift θ).env₂ σ₁))
    (h2 : ∀ ρ₀ (hρ₀ : Sat Γ ρ₀) (θ : IsoEnv.{u}), CtxIso Γ θ → θ.env₁ = ρ₀ →
      bttMem (evalElem θ.env₁ e) (eval ((L₂ ρ₀ hρ₀).lift θ).env₁ σ₂) ∧
      bttMem (evalElem θ.env₂ e) (eval ((L₂ ρ₀ hρ₀).lift θ).env₂ σ₂))
    {ρ₀ : Env.{u}} (hρ₀ : Sat Γ ρ₀) {θ : IsoEnv.{u}} (hθ : CtxIso Γ θ) (he1 : θ.env₁ = ρ₀) :
    isoOfTerm θ e σ₁ = isoOfTerm θ e σ₂ ∧
      TypeIso ((L₂ ρ₀ hρ₀).lift θ) σ₂ (isoOfTerm θ e σ₂) := by
  rw [goodType_of_not_isClassShape hnc₂] at hg₂
  have hnc₁ : isClassShape σ₁ = false := by
    by_contra hc1
    have hc1' : isClassShape σ₁ = true := by cases h : isClassShape σ₁ <;> simp_all
    obtain ⟨ρf, hfr⟩ := exists_fresh_env hΓ hSat ∅
    obtain ⟨θid, hθid, he1f, _, _⟩ := hΓ.idIso ρf hfr.1
    have hm2 := (h2 ρf hfr.1 θid hθid he1f).1
    rw [(L₂ ρf hfr.1).env₁_eq θid hθid he1f] at hm2
    have hnv := noValSet_of_lifted_setShape hΓ hfr (L₂ ρf hfr.1) hg₂.2 hg₂.1 hm2
    exact not_bttMem_class_of_noValSet hc1' _ hnv (h1 ρf hfr.1 θid hθid he1f).2.1
  rw [goodType_of_not_isClassShape hnc₁] at hg₁
  rw [isoOfTerm_of_not_isClassShape hnc₁, isoOfTerm_of_not_isClassShape hnc₂]
  have htr1 : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' → θ'.env₁ = ρ₀ →
      evalElem θ'.env₂ e = evalTransport ((L₁ ρ₀ hρ₀).lift θ') σ₁ (evalElem ρ₀ e) := by
    intro θ' hθ' he1'
    have ht := (h1 ρ₀ hρ₀ θ' hθ' he1').1
    rw [isoOfTerm_of_not_isClassShape hnc₁, typeIso_of_not_isClassShape hnc₁] at ht
    obtain ⟨v₁, v₂, hfx, _, _, htr⟩ := ht
    simp only [IsoTree.fixed.injEq] at hfx
    rw [← hfx.2, ← hfx.1, he1'] at htr; exact htr
  have hv₀₁ : bttMem (evalElem ρ₀ e) (eval (L₁ ρ₀ hρ₀).env₁ σ₁) := by
    obtain ⟨θid, hθid, he1id, _, _⟩ := hΓ.idIso ρ₀ hρ₀
    have hm := (h1 ρ₀ hρ₀ θid hθid he1id).2.1
    rwa [he1id, (L₁ ρ₀ hρ₀).env₁_eq θid hθid he1id] at hm
  have hcoh := evalTransport_coherence_lifted hΓ hρ₀ (d₁ + d₂)
    (exprSize σ₁ + exprSize σ₂) (L₁ ρ₀ hρ₀) (L₂ ρ₀ hρ₀) le_rfl le_rfl
    hΓ₁ hg₁.1 hg₂.1 hg₁.2 hg₂.2 hv₀₁ (fun θ' hθ' he1' ↦ by
      rw [← htr1 θ' hθ' he1']; exact (h2 ρ₀ hρ₀ θ' hθ' he1').2) θ hθ he1
  exact ⟨rfl, (typeIso_of_not_isClassShape hnc₂).mpr
    ⟨evalElem θ.env₁ e, evalElem θ.env₂ e, rfl, (h2 ρ₀ hρ₀ θ hθ he1).1,
      (h2 ρ₀ hρ₀ θ hθ he1).2, by rw [he1, ← hcoh]; exact htr1 θ hθ he1⟩⟩

/-- Helper: any path `q` reaching a `.sort` leaf in `isoOfTerm θ u τ` is a sort path of `τ`. -/
private lemma walkClassType_of_isoOfTerm_sort : ∀ (q : List Bool) (θ : IsoEnv.{u}) (τ u : Expr)
    {A₁ A₂ f : ZFSet.{u}},
    followIsoTree q (isoOfTerm θ u τ) = .sort A₁ A₂ f →
    ∃ τ', walkClassType q τ = some τ' ∧ stripSub τ' = .setType := by
  have hfx : ∀ (q : List Bool) (a b : ZFSet.{u}),
      followIsoTree q (.fixed a b) = .fixed (followPath q a) (followPath q b) := by
    intro q; induction q with
    | nil => intro _ _; simp
    | cons d q ih =>
      intro a b; cases d with
      | false => simpa using ih (fstVal a) (fstVal b)
      | true => simpa using ih (sndVal a) (sndVal b)
  intro q; induction q with
  | nil =>
    intro θ τ u A₁ A₂ f h
    induction τ with
    | setType => exact ⟨.setType, rfl, rfl⟩
    | sub τ' _ ih =>
      by_cases hc : isClassShape τ' = true
      · have h' : followIsoTree [] (isoOfTerm θ u τ') = .sort A₁ A₂ f := by simpa [hc] using h
        obtain ⟨τ'', hw'', hst''⟩ := ih h'
        have hEq : τ' = τ'' := by simpa using hw''
        subst hEq
        exact ⟨.sub τ' _, rfl, hst''⟩
      · have hnc : isClassShape τ' = false := Bool.eq_false_iff.mpr hc
        simp [hnc] at h
    | sigma τ' γ' _ _ =>
      by_cases hc : (isClassShape τ' || isClassShape γ') = true
      · simp [hc] at h
      · have hnc : (isClassShape τ' || isClassShape γ') = false := Bool.eq_false_iff.mpr hc
        simp [hnc] at h
    | _ => simp at h
  | cons d q ih =>
    intro θ τ u A₁ A₂ f h
    induction τ with
    | sub τ' _ ih' =>
      by_cases hc : isClassShape τ' = true
      · have h' : followIsoTree (d :: q) (isoOfTerm θ u τ') = .sort A₁ A₂ f := by
          simpa [hc] using h
        obtain ⟨τ'', hw'', hst''⟩ := ih' h'
        exact ⟨τ'', by simp [hc, hw''], hst''⟩
      · have hnc : isClassShape τ' = false := Bool.eq_false_iff.mpr hc
        cases d <;> simp [hnc, hfx] at h
    | sigma τ' γ' _ _ =>
      by_cases hc : (isClassShape τ' || isClassShape γ') = true
      · cases d with
        | false =>
          have h' : followIsoTree q (isoOfTerm θ (.fst u) τ') = .sort A₁ A₂ f := by
            simpa [hc] using h
          obtain ⟨τ'', hw'', hst''⟩ := ih θ τ' (.fst u) h'
          exact ⟨τ'', by simp [hc, hw''], hst''⟩
        | true =>
          have h' : followIsoTree q (isoOfTerm θ (.snd u) γ') = .sort A₁ A₂ f := by
            simpa [hc] using h
          obtain ⟨τ'', hw'', hst''⟩ := ih θ γ' (.snd u) h'
          exact ⟨τ'', by simp [hc, hw''], hst''⟩
      · have hnc : (isClassShape τ' || isClassShape γ') = false := Bool.eq_false_iff.mpr hc
        cases d <;> simp [hnc, hfx] at h
    | setType => cases d <;> simp [hfx] at h
    | _ => cases d <;> simp [hfx] at h

/-- **Class-and-Set `TypeIso` Coherence Theorem**: given a base context `Γ`, two lifted targets
`(Γ₁, σ₁)` and `(Γ₂, σ₂)` (at `c = 0`), and an expression `e` in `Γ` satisfying `TypeIso` at `σ₁`
and semantic membership at `σ₂` across all `CtxIso Γ θ`, `isoOfTerm θ e σ₁` coincides with
`isoOfTerm θ e σ₂` and satisfies `TypeIso (L₂.lift θ) σ₂ (isoOfTerm θ e σ₂)`. -/
theorem typeIso_coherence {Γ : Ctx} (hΓ : CtxParam.{u} Γ) (hSat : ∃ ρ : Env.{u}, Sat Γ ρ) :
    ∀ (σ₂ : Expr) {Γ₁ Γ₂ : Ctx} {d₁ d₂ : ℕ}
      (L₁ : ∀ ρ₀, Sat Γ ρ₀ → LiftedCtx.{u} Γ Γ₁ ρ₀ 0 d₁)
      (L₂ : ∀ ρ₀, Sat Γ ρ₀ → LiftedCtx.{u} Γ Γ₂ ρ₀ 0 d₂)
      {σ₁ e : Expr},
    CtxParam.{u} Γ₁ →
    GoodType.{u} Γ₁ σ₁ → GoodType.{u} Γ₂ σ₂ →
    (∀ ρ₀ (hρ₀ : Sat Γ ρ₀) (θ : IsoEnv.{u}), CtxIso Γ θ → θ.env₁ = ρ₀ →
      TypeIso ((L₁ ρ₀ hρ₀).lift θ) σ₁ (isoOfTerm θ e σ₁) ∧
      bttMem (evalElem θ.env₁ e) (eval ((L₁ ρ₀ hρ₀).lift θ).env₁ σ₁) ∧
      bttMem (evalElem θ.env₂ e) (eval ((L₁ ρ₀ hρ₀).lift θ).env₂ σ₁)) →
    (∀ ρ₀ (hρ₀ : Sat Γ ρ₀) (θ : IsoEnv.{u}), CtxIso Γ θ → θ.env₁ = ρ₀ →
      bttMem (evalElem θ.env₁ e) (eval ((L₂ ρ₀ hρ₀).lift θ).env₁ σ₂) ∧
      bttMem (evalElem θ.env₂ e) (eval ((L₂ ρ₀ hρ₀).lift θ).env₂ σ₂)) →
    (∀ p τ₀, walkClassType p σ₂ = some τ₀ → stripSub τ₀ = .setType →
      GoodSet.{u} Γ (applyProjPath p e) ∧ SetShape.{u} Γ (applyProjPath p e)) →
    ∀ ρ₀ (hρ₀ : Sat Γ ρ₀) (θ : IsoEnv.{u}), CtxIso Γ θ → θ.env₁ = ρ₀ →
      isoOfTerm θ e σ₁ = isoOfTerm θ e σ₂ ∧
      TypeIso ((L₂ ρ₀ hρ₀).lift θ) σ₂ (isoOfTerm θ e σ₂)
  | .setType, _, _, _, _, L₁, L₂, σ₁, e, _, hg₁, _, h1, h2, hSorts, ρ₀, hρ₀, θ, hθ, he1 => by
    obtain ⟨gs, _⟩ := hSorts [] .setType rfl rfl
    have hcls₁ : isClassShape σ₁ = true := by
      by_contra hnc
      have hnc' : isClassShape σ₁ = false := Bool.eq_false_iff.mpr hnc
      rw [goodType_of_not_isClassShape hnc'] at hg₁
      obtain ⟨ρf, hfr⟩ := exists_fresh_env hΓ hSat ∅
      obtain ⟨θid, hθid, he1f, _, _⟩ := hΓ.idIso ρf hfr.1
      have hm1 := (h1 ρf hfr.1 θid hθid he1f).2.1
      rw [(L₁ ρf hfr.1).env₁_eq θid hθid he1f] at hm1
      have hnv := noValSet_of_lifted_setShape hΓ hfr (L₁ ρf hfr.1) hg₁.2 hg₁.1 hm1
      exact not_bttMem_class_of_noValSet (σ := .setType) rfl _ hnv
        (h2 ρf hfr.1 θid hθid he1f).1
    obtain ⟨_, hcls₁', _, _⟩ := stripSub_goodType_and_typeIso hcls₁ hg₁
    have hstrip₁ : stripSub σ₁ = .setType := by
      obtain ⟨ρf, hfr⟩ := exists_fresh_env hΓ hSat ∅
      obtain ⟨θid, hθid, he1f, _, _⟩ := hΓ.idIso ρf hfr.1
      have hm1 := bttMem_stripSub (h1 ρf hfr.1 θid hθid he1f).2.1
      have hset := (h2 ρf hfr.1 θid hθid he1f).1
      rw [eval_setType, bttMem_semSett] at hset
      obtain ⟨A, hA⟩ := hset
      cases hs : stripSub σ₁ with
      | setType => rfl
      | sigma τ₁ γ₁ =>
        rw [hs, eval_sigma, bttMem_semSigma] at hm1
        obtain ⟨a, b, hab, _, _⟩ := hm1
        exact absurd (hA.symm.trans hab) (valPair_ne_valSet a b A).symm
      | sub τ₁ φ₁ => exact absurd hs (stripSub_ne_sub σ₁ τ₁ φ₁)
      | _ => rw [hs] at hcls₁'; cases hcls₁'
    rw [isoOfTerm_eq_sort_of_stripSub hstrip₁]
    exact ⟨rfl, typeIso_setType.mpr ⟨_, _, _, rfl, goodSet_mkFunVal_mem_semBijSet hΓ gs hθ⟩⟩
  | .sub τ₂ φ₂, _, _, _, _, L₁, L₂, σ₁, e, hΓ₁, hg₁, hg₂, h1, h2, hSorts, ρ₀, hρ₀, θ, hθ, he1 => by
    by_cases hc₂ : isClassShape τ₂ = true
    · rw [goodType_sub_class hc₂] at hg₂
      have h2' : ∀ ρ₀' (hρ₀' : Sat Γ ρ₀') (θ' : IsoEnv.{u}), CtxIso Γ θ' → θ'.env₁ = ρ₀' →
          bttMem (evalElem θ'.env₁ e) (eval ((L₂ ρ₀' hρ₀').lift θ').env₁ τ₂) ∧
          bttMem (evalElem θ'.env₂ e) (eval ((L₂ ρ₀' hρ₀').lift θ').env₂ τ₂) := by
        intro ρ₀' hρ₀' θ' hθ' he1'
        obtain ⟨hm1, hm2⟩ := h2 ρ₀' hρ₀' θ' hθ' he1'
        rw [eval_sub, bttMem_semSub] at hm1 hm2; exact ⟨hm1.1, hm2.1⟩
      have hSorts' : ∀ p τ₀, walkClassType p τ₂ = some τ₀ → stripSub τ₀ = .setType →
          GoodSet.{u} Γ (applyProjPath p e) ∧ SetShape.{u} Γ (applyProjPath p e) := by
        intro p τ₀ hw hst
        cases p with
        | nil =>
          have h : τ₂ = τ₀ := by simpa using hw
          subst h
          exact hSorts [] (.sub τ₂ φ₂) rfl hst
        | cons d p => exact hSorts (d :: p) τ₀ (by simp [hc₂, hw]) hst
      obtain ⟨hiso, hti⟩ :=
        typeIso_coherence hΓ hSat τ₂ L₁ L₂ hΓ₁ hg₁ hg₂.1 h1 h2' hSorts' ρ₀ hρ₀ θ hθ he1
      obtain ⟨hm1, hm2⟩ := h2 ρ₀ hρ₀ θ hθ he1
      rw [eval_sub, bttMem_semSub] at hm1 hm2
      have hv := isoOfTerm_vals_gen (θ := θ) (e := e) (σ := τ₂) hm1.1 hm2.1
      have hiso2 : isoOfTerm θ e (.sub τ₂ φ₂) = isoOfTerm θ e τ₂ := by simp [hc₂]
      rw [hiso2]
      exact ⟨hiso, (typeIso_sub_of_isClassShape hc₂).mpr
        ⟨hti, hv.1.symm ▸ hm1.2, hv.2.symm ▸ hm2.2⟩⟩
    · exact typeIso_coherence_set hΓ hSat L₁ L₂
        (by simp [Bool.eq_false_iff.mpr hc₂]) hΓ₁ hg₁ hg₂ h1 h2 hρ₀ hθ he1
  | .sigma τ₂ γ₂, _, _, _, _, L₁, L₂, σ₁, e, hΓ₁, hg₁, hg₂, h1, h2, hSorts,
      ρ₀, hρ₀, θ, hθ, he1 => by
    by_cases hc₂ : (isClassShape τ₂ || isClassShape γ₂) = true
    · rw [goodType_sigma_class hc₂] at hg₂
      have hcls₁ : isClassShape σ₁ = true := by
        by_contra hnc
        have hnc' : isClassShape σ₁ = false := Bool.eq_false_iff.mpr hnc
        rw [goodType_of_not_isClassShape hnc'] at hg₁
        obtain ⟨ρf, hfr⟩ := exists_fresh_env hΓ hSat ∅
        obtain ⟨θid, hθid, he1f, _, _⟩ := hΓ.idIso ρf hfr.1
        have hm1 := (h1 ρf hfr.1 θid hθid he1f).2.1
        rw [(L₁ ρf hfr.1).env₁_eq θid hθid he1f] at hm1
        have hnv := noValSet_of_lifted_setShape hΓ hfr (L₁ ρf hfr.1) hg₁.2 hg₁.1 hm1
        exact not_bttMem_class_of_noValSet (σ := .sigma τ₂ γ₂) hc₂ _ hnv
          (h2 ρf hfr.1 θid hθid he1f).1
      obtain ⟨hg₁', hcls₁', hiso₁, hti₁⟩ := stripSub_goodType_and_typeIso hcls₁ hg₁
      have hstrip_sig : ∃ τ₁ γ₁, stripSub σ₁ = .sigma τ₁ γ₁ ∧
          (isClassShape τ₁ || isClassShape γ₁) = true := by
        obtain ⟨ρf, hfr⟩ := exists_fresh_env hΓ hSat ∅
        obtain ⟨θid, hθid, he1f, _, _⟩ := hΓ.idIso ρf hfr.1
        have hm1 := bttMem_stripSub (h1 ρf hfr.1 θid hθid he1f).2.1
        have hm2 := (h2 ρf hfr.1 θid hθid he1f).1
        rw [eval_sigma, bttMem_semSigma] at hm2
        obtain ⟨a, b, hab, _, _⟩ := hm2
        cases hs : stripSub σ₁ with
        | sigma τ₁ γ₁ => rw [hs] at hcls₁'; exact ⟨τ₁, γ₁, rfl, hcls₁'⟩
        | setType =>
          rw [hs, eval_setType, bttMem_semSett] at hm1
          obtain ⟨A, hA⟩ := hm1
          exact absurd (hab.symm.trans hA) (valPair_ne_valSet a b A)
        | sub τ₁ φ₁ => exact absurd hs (stripSub_ne_sub σ₁ τ₁ φ₁)
        | _ => rw [hs] at hcls₁'; cases hcls₁'
      obtain ⟨τ₁, γ₁, hst₁, hc₁⟩ := hstrip_sig
      rw [hst₁, goodType_sigma_class hc₁] at hg₁'
      have h1_pair : ∀ ρ₀' (hρ₀' : Sat Γ ρ₀') (θ' : IsoEnv.{u}), CtxIso Γ θ' → θ'.env₁ = ρ₀' →
          TypeIso ((L₁ ρ₀' hρ₀').lift θ') τ₁ (isoOfTerm θ' (.fst e) τ₁) ∧
          TypeIso (IsoEnv.cons (isoOfTerm θ' (.fst e) τ₁) ((L₁ ρ₀' hρ₀').lift θ'))
            γ₁ (isoOfTerm θ' (.snd e) γ₁) ∧
          bttMem (evalElem θ'.env₁ (.fst e)) (eval ((L₁ ρ₀' hρ₀').lift θ').env₁ τ₁) ∧
          bttMem (evalElem θ'.env₂ (.fst e)) (eval ((L₁ ρ₀' hρ₀').lift θ').env₂ τ₁) ∧
          bttMem (evalElem θ'.env₁ (.snd e))
            (eval (Env.cons (evalElem θ'.env₁ (.fst e)) ((L₁ ρ₀' hρ₀').lift θ').env₁) γ₁) ∧
          bttMem (evalElem θ'.env₂ (.snd e))
            (eval (Env.cons (evalElem θ'.env₂ (.fst e)) ((L₁ ρ₀' hρ₀').lift θ').env₂) γ₁) := by
        intro ρ₀' hρ₀' θ' hθ' he1'
        obtain ⟨ht, hm1, hm2⟩ := h1 ρ₀' hρ₀' θ' hθ' he1'
        have ht' := hti₁ _ _ ht
        rw [hiso₁ θ' e, hst₁] at ht'
        have hiso1 : isoOfTerm θ' e (.sigma τ₁ γ₁) =
            .pair (isoOfTerm θ' (.fst e) τ₁) (isoOfTerm θ' (.snd e) γ₁) := by simp [hc₁]
        rw [hiso1] at ht'
        rw [typeIso_sigma_of_isClassShape hc₁] at ht'
        obtain ⟨t₁, t₂, heqp, ht₁, ht₂⟩ := ht'
        simp only [IsoTree.pair.injEq] at heqp
        rw [← heqp.1] at ht₁ ht₂
        rw [← heqp.2] at ht₂
        have hm1' := bttMem_stripSub hm1
        have hm2' := bttMem_stripSub hm2
        rw [hst₁, eval_sigma, bttMem_semSigma] at hm1' hm2'
        obtain ⟨a₁, a₂, ha, ha₁, ha₂⟩ := hm1'
        obtain ⟨b₁, b₂, hb, hb₁, hb₂⟩ := hm2'
        have hf1 : evalElem θ'.env₁ (.fst e) = a₁ := by
          simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
          exact (congrArg fstVal ha).trans (fstVal_valPair a₁ a₂)
        have hs1 : evalElem θ'.env₁ (.snd e) = a₂ := by
          simp only [evalElem_eq_toElem, eval_snd, SemVal.toElem_elem]
          exact (congrArg sndVal ha).trans (sndVal_valPair a₁ a₂)
        have hf2 : evalElem θ'.env₂ (.fst e) = b₁ := by
          simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
          exact (congrArg fstVal hb).trans (fstVal_valPair b₁ b₂)
        have hs2 : evalElem θ'.env₂ (.snd e) = b₂ := by
          simp only [evalElem_eq_toElem, eval_snd, SemVal.toElem_elem]
          exact (congrArg sndVal hb).trans (sndVal_valPair b₁ b₂)
        exact ⟨ht₁, ht₂, hf1.symm ▸ ha₁, hf2.symm ▸ hb₁,
          hs1.symm ▸ hf1.symm ▸ ha₂, hs2.symm ▸ hf2.symm ▸ hb₂⟩
      have h2_pair : ∀ ρ₀' (hρ₀' : Sat Γ ρ₀') (θ' : IsoEnv.{u}), CtxIso Γ θ' → θ'.env₁ = ρ₀' →
          bttMem (evalElem θ'.env₁ (.fst e)) (eval ((L₂ ρ₀' hρ₀').lift θ').env₁ τ₂) ∧
          bttMem (evalElem θ'.env₂ (.fst e)) (eval ((L₂ ρ₀' hρ₀').lift θ').env₂ τ₂) ∧
          bttMem (evalElem θ'.env₁ (.snd e))
            (eval (Env.cons (evalElem θ'.env₁ (.fst e)) ((L₂ ρ₀' hρ₀').lift θ').env₁) γ₂) ∧
          bttMem (evalElem θ'.env₂ (.snd e))
            (eval (Env.cons (evalElem θ'.env₂ (.fst e)) ((L₂ ρ₀' hρ₀').lift θ').env₂) γ₂) := by
        intro ρ₀' hρ₀' θ' hθ' he1'
        obtain ⟨hm1, hm2⟩ := h2 ρ₀' hρ₀' θ' hθ' he1'
        rw [eval_sigma, bttMem_semSigma] at hm1 hm2
        obtain ⟨a₁, a₂, ha, ha₁, ha₂⟩ := hm1
        obtain ⟨b₁, b₂, hb, hb₁, hb₂⟩ := hm2
        have hf1 : evalElem θ'.env₁ (.fst e) = a₁ := by
          simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
          exact (congrArg fstVal ha).trans (fstVal_valPair a₁ a₂)
        have hs1 : evalElem θ'.env₁ (.snd e) = a₂ := by
          simp only [evalElem_eq_toElem, eval_snd, SemVal.toElem_elem]
          exact (congrArg sndVal ha).trans (sndVal_valPair a₁ a₂)
        have hf2 : evalElem θ'.env₂ (.fst e) = b₁ := by
          simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
          exact (congrArg fstVal hb).trans (fstVal_valPair b₁ b₂)
        have hs2 : evalElem θ'.env₂ (.snd e) = b₂ := by
          simp only [evalElem_eq_toElem, eval_snd, SemVal.toElem_elem]
          exact (congrArg sndVal hb).trans (sndVal_valPair b₁ b₂)
        exact ⟨hf1.symm ▸ ha₁, hf2.symm ▸ hb₁, hs1.symm ▸ hf1.symm ▸ ha₂, hs2.symm ▸ hf2.symm ▸ hb₂⟩
      have hSorts_τ : ∀ p τ₀, walkClassType p τ₂ = some τ₀ → stripSub τ₀ = .setType →
          GoodSet.{u} Γ (applyProjPath p (.fst e)) ∧ SetShape.{u} Γ (applyProjPath p (.fst e)) :=
        fun p τ₀ hw hst ↦ hSorts (false :: p) τ₀ (by simp [hc₂, hw]) hst
      have hSorts_γ : ∀ p τ₀, walkClassType p γ₂ = some τ₀ → stripSub τ₀ = .setType →
          GoodSet.{u} Γ (applyProjPath p (.snd e)) ∧ SetShape.{u} Γ (applyProjPath p (.snd e)) :=
        fun p τ₀ hw hst ↦ hSorts (true :: p) τ₀ (by simp [hc₂, hw]) hst
      have hτ_res := typeIso_coherence hΓ hSat τ₂ L₁ L₂ hΓ₁ hg₁'.1 hg₂.1
        (fun ρ₀' hρ₀' θ' hθ' he1' ↦
          let h := h1_pair ρ₀' hρ₀' θ' hθ' he1'; ⟨h.1, h.2.2.1, h.2.2.2.1⟩)
        (fun ρ₀' hρ₀' θ' hθ' he1' ↦ let h := h2_pair ρ₀' hρ₀' θ' hθ' he1'; ⟨h.1, h.2.1⟩)
        hSorts_τ
      have hτ_id : ∀ ρ₀' (hρ₀' : Sat Γ ρ₀') (θ' : IsoEnv.{u}), CtxIso Γ θ' → θ'.env₁ = ρ₀' →
          (∀ k, IsIdTree (θ' k)) → IsIdTree (isoOfTerm θ' (.fst e) τ₂) := by
        intro ρ₀' hρ₀' θ' hθ' he1' hid
        have heq : θ'.env₁ = θ'.env₂ := funext fun k ↦ isIdTree_val_eq (hid k)
        have haux : ∀ (τ : Expr) (u : Expr),
            (∀ p τ₀, walkClassType p τ = some τ₀ → stripSub τ₀ = .setType →
              GoodSet.{u} Γ (applyProjPath p u)) →
            IsIdTree (isoOfTerm θ' u τ) := by
          intro τ
          induction τ with
          | setType =>
            intro u hgs
            have gs : GoodSet.{u} Γ u := hgs [] .setType rfl rfl
            have hS1 := gs.isSet θ'.env₁ (ctxIso_sat hθ').1
            have hmk : mkFunVal (unSetVal (evalElem θ'.env₁ u)) (evalTransport θ' u) =
                idBij (unSetVal (evalElem θ'.env₁ u)) := by
              refine ext_semPiSet
                (mkFunVal_mem_semPiSet.mpr fun y hy ↦ by
                  rw [gs.idEq θ' hθ' hid y ((bttMem_iff_mem_unSetVal hS1 y).mpr hy)]; exact hy)
                (mem_semBijSet.mp (idBij_mem_semBijSet _)).1 fun y hy ↦ ?_
              rw [appVal_mkFunVal hy, appVal_idBij hy]
              exact gs.idEq θ' hθ' hid y ((bttMem_iff_mem_unSetVal hS1 y).mpr hy)
            have hiso : isoOfTerm θ' u .setType = .sort (unSetVal (evalElem θ'.env₁ u))
                (unSetVal (evalElem θ'.env₁ u)) (idBij (unSetVal (evalElem θ'.env₁ u))) := by
              simp [← heq, hmk]
            rw [hiso]; exact .sort _
          | sub τ₀ φ₀ ih =>
            intro u hgs
            by_cases hc : isClassShape τ₀ = true
            · have hiso : isoOfTerm θ' u (.sub τ₀ φ₀) = isoOfTerm θ' u τ₀ := by simp [hc]
              rw [hiso]
              exact ih u fun p τ' hw hst ↦ by
                cases p with
                | nil =>
                  have h : τ₀ = τ' := by simpa using hw
                  subst h; exact hgs [] (.sub τ₀ φ₀) rfl hst
                | cons d p => exact hgs (d :: p) τ' (by simp [hc, hw]) hst
            · have hnc : isClassShape (.sub τ₀ φ₀) = false := by
                simp [Bool.eq_false_iff.mpr hc]
              rw [isoOfTerm_of_not_isClassShape hnc, ← heq]; exact .fixed _
          | sigma τ₀ γ₀ ih1 ih2 =>
            intro u hgs
            by_cases hc : (isClassShape τ₀ || isClassShape γ₀) = true
            · have hiso : isoOfTerm θ' u (.sigma τ₀ γ₀) =
                  .pair (isoOfTerm θ' (.fst u) τ₀) (isoOfTerm θ' (.snd u) γ₀) := by simp [hc]
              rw [hiso]
              exact .pair
                (ih1 (.fst u) fun p τ' hw hst ↦
                  hgs (false :: p) τ' (by simp [hc, hw]) hst)
                (ih2 (.snd u) fun p τ' hw hst ↦
                  hgs (true :: p) τ' (by simp [hc, hw]) hst)
            · have hnc : isClassShape (.sigma τ₀ γ₀) = false := by
                simpa using Bool.eq_false_iff.mpr hc
              rw [isoOfTerm_of_not_isClassShape hnc, ← heq]; exact .fixed _
          | _ =>
            intro u _; rw [isoOfTerm_of_not_isClassShape rfl, ← heq]; exact .fixed _
        exact haux τ₂ (.fst e) fun p τ₀ hw hst ↦ (hSorts_τ p τ₀ hw hst).1
      have hSorts_τ₁ : ∀ p τ₀, walkClassType p τ₁ = some τ₀ → stripSub τ₀ = .setType →
          GoodSet.{u} Γ (applyProjPath p (.fst e)) ∧ SetShape.{u} Γ (applyProjPath p (.fst e)) := by
        intro p τ₀ hw hst
        obtain ⟨ρf, hfr⟩ := exists_fresh_env hΓ hSat ∅
        obtain ⟨θid, hθid, he1f, _, _⟩ := hΓ.idIso ρf hfr.1
        have heq_t := (hτ_res ρf hfr.1 θid hθid he1f).1
        have hfl := followIsoTree_isoOfTerm p θid (.fst e) τ₁ τ₀ hw
        rw [isoOfTerm_eq_sort_of_stripSub hst, heq_t] at hfl
        obtain ⟨τ₂', hw₂, hst₂⟩ := walkClassType_of_isoOfTerm_sort p θid τ₂ (.fst e) hfl
        exact hSorts_τ p τ₂' hw₂ hst₂
      let L₁' := fun ρ₀' hρ₀' ↦ (L₁ ρ₀' hρ₀').consTerm (τ := τ₁) (u := .fst e)
        (fun θ' hθ' he1' ↦ (h1_pair ρ₀' hρ₀' θ' hθ' he1').1)
        (fun θ' hθ' he1' ↦ by
          have hp := h1_pair ρ₀' hρ₀' θ' hθ' he1'
          rw [← he1']; exact (isoOfTerm_vals_gen hp.2.2.1 hp.2.2.2.1).1)
        (fun θ' hθ' he1' ↦ by
          have hp := h1_pair ρ₀' hρ₀' θ' hθ' he1'
          exact (isoOfTerm_vals_gen hp.2.2.1 hp.2.2.2.1).2)
        (fun θ' hθ' he1' hid ↦ by
          rw [(hτ_res ρ₀' hρ₀' θ' hθ' he1').1]; exact hτ_id ρ₀' hρ₀' θ' hθ' he1' hid)
        hSorts_τ₁
      let L₂' := fun ρ₀' hρ₀' ↦ (L₂ ρ₀' hρ₀').consTerm (τ := τ₂) (u := .fst e)
        (fun θ' hθ' he1' ↦ (hτ_res ρ₀' hρ₀' θ' hθ' he1').2)
        (fun θ' hθ' he1' ↦ by
          have hp := h2_pair ρ₀' hρ₀' θ' hθ' he1'
          rw [← he1']; exact (isoOfTerm_vals_gen hp.1 hp.2.1).1)
        (fun θ' hθ' he1' ↦ by
          have hp := h2_pair ρ₀' hρ₀' θ' hθ' he1'
          exact (isoOfTerm_vals_gen hp.1 hp.2.1).2)
        (fun θ' hθ' he1' hid ↦ hτ_id ρ₀' hρ₀' θ' hθ' he1' hid)
        hSorts_τ
      have hγ_res := typeIso_coherence hΓ hSat γ₂ L₁' L₂' hg₁'.2.1 hg₁'.2.2 hg₂.2.2
        (fun ρ₀' hρ₀' θ' hθ' he1' ↦ by
          have hp := h1_pair ρ₀' hρ₀' θ' hθ' he1'
          have hv := isoOfTerm_vals_gen hp.2.2.1 hp.2.2.2.1
          exact ⟨hp.2.1,
            by simpa [L₁', LiftedCtx.consTerm, IsoEnv.env₁_cons, hv.1] using hp.2.2.2.2.1,
            by simpa [L₁', LiftedCtx.consTerm, IsoEnv.env₂_cons, hv.2] using hp.2.2.2.2.2⟩)
        (fun ρ₀' hρ₀' θ' hθ' he1' ↦ by
          have hp := h2_pair ρ₀' hρ₀' θ' hθ' he1'
          have hv := isoOfTerm_vals_gen hp.1 hp.2.1
          exact ⟨by simpa [L₂', LiftedCtx.consTerm, IsoEnv.env₁_cons, hv.1] using hp.2.2.1,
            by simpa [L₂', LiftedCtx.consTerm, IsoEnv.env₂_cons, hv.2] using hp.2.2.2⟩)
        hSorts_γ ρ₀ hρ₀ θ hθ he1
      obtain ⟨hτ_iso, hτ_ti⟩ := hτ_res ρ₀ hρ₀ θ hθ he1
      obtain ⟨hγ_iso, hγ_ti⟩ := hγ_res
      rw [hiso₁ θ e, hst₁]
      have hiso1 : isoOfTerm θ e (.sigma τ₁ γ₁) =
          .pair (isoOfTerm θ (.fst e) τ₁) (isoOfTerm θ (.snd e) γ₁) := by simp [hc₁]
      have hiso2 : isoOfTerm θ e (.sigma τ₂ γ₂) =
          .pair (isoOfTerm θ (.fst e) τ₂) (isoOfTerm θ (.snd e) γ₂) := by simp [hc₂]
      rw [hiso1, hiso2]
      exact ⟨congrArg₂ IsoTree.pair hτ_iso hγ_iso,
        (typeIso_sigma_of_isClassShape hc₂).mpr ⟨_, _, rfl, hτ_ti, hγ_ti⟩⟩
    · exact typeIso_coherence_set hΓ hSat L₁ L₂
        (by simpa using Bool.eq_false_iff.mpr hc₂) hΓ₁ hg₁ hg₂ h1 h2 hρ₀ hθ he1
  | .var _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .boolType, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .boolLit _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .pair _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .fst _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .snd _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .pi _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .lam _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .app _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .eq _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .isoEq _ _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .forallE _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .existsE _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .notE _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .orE _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .andE _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .impE _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .iffE _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1
  | .theE _ _, _, _, _, _, L₁, L₂, _, _, hΓ₁, hg₁, hg₂, h1, h2, _, _, hρ₀, _, hθ, he1 =>
    typeIso_coherence_set hΓ hSat L₁ L₂ rfl hΓ₁ hg₁ hg₂ h1 h2 hρ₀ hθ he1

end TypeIsoCoherenceSection

end

end Papers.arxiv_2104_08958
