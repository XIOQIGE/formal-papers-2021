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

public import Papers.arxiv_2104_08958.GoodSet

/-!
# Context Lifting, Set Shapes, Transport Coherence, and Class-Term Isomorphisms

This module proves the context-parametricity lifting lemmas (simultaneous freshness, single-slot
freshness, single-slot value swapping), the 4-case transport coherence theorem
(`evalTransport_coherence`), and defines `isoOfTerm`, which extracts structured sort-bijection
trees from arbitrary class-typed terms.

## Main definitions

- `SetShape`: structural 4-way classification of set expressions (`Bool`, sort projection, `Σ`,
  or `Π`).
- `CtxParam`: symmetry, transitivity, sort-slot lifting, and identity isomorphism witness bundle
  for a typing context `Γ`.
- `isoOfTerm`: extracts an `IsoTree` from a class-typed term `e : σ` under `θ`.

## Main results

- `ctxParam_nil`, `ctxParam_decl_set`, `ctxParam_assume`: context-parametricity closure rules.
- `ctxParam_exists_fresh`, `ctxParam_exists_single_fresh`, `ctxParam_exists_single_swap`:
  freshness and arbitrary sort-element value swapping via `CtxParam.lift`.
- `evalTransport_coherence`: if two set expressions `s₁, s₂` share an element `v₀` across all
  context isomorphisms from `ρ₀`, their Bourbaki transports on `v₀` coincide identically.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1, 3.7, and 4.1.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section SetShapeAndCtxParam

/-- Structural 4-way classification of set expressions in context `Γ` (underlying Lemma 2,
`main.tex:833-843`). -/
inductive SetShape : Ctx → Expr → Prop where
  /-- Head is `Bool`. -/
  | boolType {Γ : Ctx} {s : Expr} : projHead s = .boolType → SetShape Γ s
  /-- Head is a sort projection `π_{i₁}(...π_{iₙ}(x_i)...)`. -/
  | sortPath {Γ : Ctx} {s : Expr} {i : ℕ} {p : List Bool} :
      projHead s = applyProjPath p (.var i) → IsSortPath Γ i p → SetShape Γ s
  /-- Head is a set-level dependent pair `Σ_{x:v} w` with smaller components. -/
  | sigma {Γ : Ctx} {s v w : Expr} :
      projHead s = .sigma v w →
      isClassShape v = false → isClassShape w = false →
      GoodSet.{u} Γ v → GoodSet.{u} (.decl v :: Γ) w →
      SetShape Γ v → SetShape (.decl v :: Γ) w →
      exprSize v < exprSize s → exprSize w < exprSize s →
      SetShape Γ s
  /-- Head is a set-level dependent function space `Π_{x:v} w` with smaller components. -/
  | pi {Γ : Ctx} {s v w : Expr} :
      projHead s = .pi v w →
      isClassShape v = false →
      GoodSet.{u} Γ v → GoodSet.{u} (.decl v :: Γ) w →
      SetShape Γ v → SetShape (.decl v :: Γ) w →
      exprSize v < exprSize s → exprSize w < exprSize s →
      SetShape Γ s
  /-- Vacuous shape for an inconsistent context (`∀ ρ, ¬ Sat Γ ρ`). -/
  | emptyCtx {Γ : Ctx} {s : Expr} : (∀ ρ : Env.{u}, ¬ Sat Γ ρ) → SetShape Γ s

/-- A non-class declaration at index `0` admits no sort path. -/
theorem not_isSortPath_decl_zero_of_not_isClassShape {Γ : Ctx} {v : Expr} {p : List Bool}
    (hnv : isClassShape v = false) (hp : IsSortPath (.decl v :: Γ) 0 p) : False := by
  obtain ⟨σ, τ, hl, hw, hst⟩ := hp
  simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
  have hcls : isClassShape (shift 1 0 v) = true := by
    cases p with
    | nil =>
      have h : shift 1 0 v = τ := by simpa using hw
      subst h
      generalize shift 1 0 v = e at hst
      induction e with
      | setType => rfl
      | sub τ' _ ih => exact ih hst
      | _ => cases hst
    | cons d p =>
      cases hss : shift 1 0 v with
      | sub τ' _ =>
        rw [hss] at hw
        have hw' : isClassShape τ' = true ∧ walkClassType (d :: p) τ' = some τ := by simpa using hw
        exact hw'.1
      | sigma τ' γ' =>
        rw [hss] at hw
        cases d with
        | false =>
          have hw' : (isClassShape τ' = true ∨ isClassShape γ' = true) ∧
              walkClassType p τ' = some τ := by simpa using hw
          simpa using hw'.1
        | true =>
          have hw' : (isClassShape τ' = true ∨ isClassShape γ' = true) ∧
              walkClassType p γ' = some τ := by simpa using hw
          simpa using hw'.1
      | _ => rw [hss] at hw; cases d <;> cases hw
  rw [isClassShape_shift, hnv] at hcls; cases hcls

/-- Unwraps a sort path at successor index `i + 1` in `.decl v :: Γ` back to `Γ`. -/
theorem isSortPath_of_decl_succ {Γ : Ctx} {v : Expr} {i : ℕ} {p : List Bool}
    (hp : IsSortPath (.decl v :: Γ) (i + 1) p) : IsSortPath Γ i p := by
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
    exact ⟨σ₀, τ₀, hl₀, hw₀, hst₀⟩

/-- Transfers `SetShape` when `projHead s = projHead t` and `exprSize t ≤ exprSize s`. -/
theorem setShape_of_projHead_eq {Γ : Ctx} {s t : Expr}
    (hph : projHead s = projHead t) (hle : exprSize t ≤ exprSize s)
    (ht : SetShape.{u} Γ t) : SetShape.{u} Γ s := by
  cases ht with
  | boolType h => exact .boolType (hph.trans h)
  | sortPath h hp => exact .sortPath (hph.trans h) hp
  | sigma h hnv hnw gv gw sv sw hlv hlw =>
    exact .sigma (hph.trans h) hnv hnw gv gw sv sw (lt_of_lt_of_le hlv hle) (lt_of_lt_of_le hlw hle)
  | pi h hnv gv gw sv sw hlv hlw =>
    exact .pi (hph.trans h) hnv gv gw sv sw (lt_of_lt_of_le hlv hle) (lt_of_lt_of_le hlw hle)
  | emptyCtx h => exact .emptyCtx h

/-- General context-refinement transfer for `GoodSet`. -/
theorem goodSet_of_ctx_imp {Γ₁ Γ₂ : Ctx} {s : Expr}
    (hSat : ∀ ρ : Env.{u}, Sat Γ₂ ρ → Sat Γ₁ ρ)
    (hIso : ∀ θ : IsoEnv.{u}, CtxIso Γ₂ θ → CtxIso Γ₁ θ)
    (hSort : ∀ i p, IsSortPath Γ₁ i p → IsSortPath Γ₂ i p)
    (hs : GoodSet.{u} Γ₁ s) : GoodSet.{u} Γ₂ s where
  isSet ρ hρ := hs.isSet ρ (hSat ρ hρ)
  mapMem θ hθ := hs.mapMem θ (hIso θ hθ)
  symmLeft θ hθ hθs := hs.symmLeft θ (hIso θ hθ) (hIso θ.symm hθs)
  symmRight θ hθ hθs := hs.symmRight θ (hIso θ hθ) (hIso θ.symm hθs)
  transEq θ₁ θ₂ h1 h2 ht := hs.transEq θ₁ θ₂ (hIso θ₁ h1) (hIso θ₂ h2) (hIso _ ht)
  idEq θ hθ := hs.idEq θ (hIso θ hθ)
  ofEnvEq ρ hρ := hs.ofEnvEq ρ (hSat ρ hρ)
  freshNoValSet B ρ hfr :=
    hs.freshNoValSet B ρ ⟨hSat ρ hfr.1, fun i p hp ↦ hfr.2 i p (hSort i p hp)⟩

/-- General context-refinement transfer for `SetShape`. -/
theorem setShape_of_ctx_imp {Γ₁ : Ctx} {s : Expr} (hs : SetShape.{u} Γ₁ s) :
    ∀ {Γ₂ : Ctx},
      (∀ ρ : Env.{u}, Sat Γ₂ ρ → Sat Γ₁ ρ) →
      (∀ θ : IsoEnv.{u}, CtxIso Γ₂ θ → CtxIso Γ₁ θ) →
      (∀ i p, IsSortPath Γ₁ i p → IsSortPath Γ₂ i p) →
      SetShape.{u} Γ₂ s := by
  induction hs with
  | boolType h => intro _ _ _ _; exact .boolType h
  | sortPath h hp => intro _ _ _ hSort; exact .sortPath h (hSort _ _ hp)
  | @sigma Γ₁ s v w h hnv hnw gv gw _ _ hlv hlw ihv ihw =>
    intro Γ₂ hSat hIso hSort
    have hSat' : ∀ ρ : Env.{u}, Sat (.decl v :: Γ₂) ρ → Sat (.decl v :: Γ₁) ρ :=
      fun ρ hρ ↦ ⟨hSat ρ.tail hρ.1, hρ.2⟩
    have hIso' : ∀ θ : IsoEnv.{u}, CtxIso (.decl v :: Γ₂) θ → CtxIso (.decl v :: Γ₁) θ :=
      fun θ hθ ↦ ⟨hIso _ hθ.1, hθ.2⟩
    have hSort' : ∀ i p, IsSortPath (.decl v :: Γ₁) i p → IsSortPath (.decl v :: Γ₂) i p := by
      intro i p hp
      cases i with
      | zero => exact hp
      | succ i => exact isSortPath_decl_succ (hSort i p (isSortPath_of_decl_succ hp))
    exact .sigma h hnv hnw (goodSet_of_ctx_imp hSat hIso hSort gv)
      (goodSet_of_ctx_imp hSat' hIso' hSort' gw)
      (ihv hSat hIso hSort) (ihw hSat' hIso' hSort') hlv hlw
  | @pi Γ₁ s v w h hnv gv gw _ _ hlv hlw ihv ihw =>
    intro Γ₂ hSat hIso hSort
    have hSat' : ∀ ρ : Env.{u}, Sat (.decl v :: Γ₂) ρ → Sat (.decl v :: Γ₁) ρ :=
      fun ρ hρ ↦ ⟨hSat ρ.tail hρ.1, hρ.2⟩
    have hIso' : ∀ θ : IsoEnv.{u}, CtxIso (.decl v :: Γ₂) θ → CtxIso (.decl v :: Γ₁) θ :=
      fun θ hθ ↦ ⟨hIso _ hθ.1, hθ.2⟩
    have hSort' : ∀ i p, IsSortPath (.decl v :: Γ₁) i p → IsSortPath (.decl v :: Γ₂) i p := by
      intro i p hp
      cases i with
      | zero => exact hp
      | succ i => exact isSortPath_decl_succ (hSort i p (isSortPath_of_decl_succ hp))
    exact .pi h hnv (goodSet_of_ctx_imp hSat hIso hSort gv)
      (goodSet_of_ctx_imp hSat' hIso' hSort' gw)
      (ihv hSat hIso hSort) (ihw hSat' hIso' hSort') hlv hlw
  | emptyCtx h => intro _ hSat _ _; exact .emptyCtx fun ρ hρ ↦ h ρ (hSat ρ hρ)

/-- Weakening `SetShape` across `.assume φ :: Γ`. -/
theorem setShape_weaken_assume {Γ : Ctx} {φ s : Expr} (hs : SetShape.{u} Γ s) :
    SetShape.{u} (.assume φ :: Γ) s :=
  setShape_of_ctx_imp hs (fun _ h ↦ h.1) (fun _ h ↦ h.1) (fun _ _ h ↦ isSortPath_assume h)

/-- Context-parametricity bundle: `CtxIso` symmetry, transitivity, arbitrary sort-slot bijection
lifting, and identity isomorphism existence. -/
structure CtxParam (Γ : Ctx) : Prop where
  /-- `CtxIso` is closed under inversion `θ.symm`. -/
  symm : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → CtxIso Γ θ.symm
  /-- `CtxIso` is closed under composition `θ₁.trans θ₂` on matching shapes. -/
  trans : ∀ θ₁ θ₂ : IsoEnv.{u}, CtxIso Γ θ₁ → CtxIso Γ θ₂ →
    θ₁.env₂ = θ₂.env₁ → (∀ k, SameShape (θ₁ k) (θ₂ k)) → CtxIso Γ (θ₁.trans θ₂)
  /-- Any family of bijections `F i p` on sort slots lifts to a `CtxIso Γ θ` from `ρ`. -/
  lift : ∀ (ρ : Env.{u}) (F : ℕ → List Bool → ZFSet.{u} → ZFSet.{u} × ZFSet.{u}),
    Sat Γ ρ → (∀ i p A, (F i p A).2 ∈ semBijSet A (F i p A).1) →
    ∃ θ : IsoEnv.{u}, CtxIso Γ θ ∧ θ.env₁ = ρ ∧
      ∀ i p, IsSortPath Γ i p →
        ∃ A, evalElem ρ (applyProjPath p (.var i)) = valSet A ∧
          isoProj θ (applyProjPath p (.var i)) = .sort A (F i p A).1 (F i p A).2
  /-- Every satisfying environment `ρ` has an identity `CtxIso Γ θ` with `IsIdTree (θ k)`. -/
  idIso : ∀ ρ : Env.{u}, Sat Γ ρ →
    ∃ θ : IsoEnv.{u}, CtxIso Γ θ ∧ θ.env₁ = ρ ∧ θ.env₂ = ρ ∧ ∀ k, IsIdTree (θ k)

/-- Empty context `[]` satisfies `CtxParam`. -/
theorem ctxParam_nil : CtxParam.{u} [] where
  symm _ _ := trivial
  trans _ _ _ _ _ _ := trivial
  lift ρ _ _ _ := ⟨IsoEnv.ofEnv ρ, trivial, rfl, fun i p hp ↦ by
    obtain ⟨_, _, hl, _, _⟩ := hp; simp at hl⟩
  idIso ρ _ := ⟨IsoEnv.ofEnv ρ, trivial, rfl, rfl, fun k ↦ .fixed (ρ k)⟩

/-- Extending `CtxParam Γ` with a non-class `GoodSet` declaration `.decl v :: Γ`. -/
theorem ctxParam_decl_set {Γ : Ctx} {v : Expr} (hΓ : CtxParam.{u} Γ)
    (hv : GoodSet.{u} Γ v) (hnv : isClassShape v = false) :
    CtxParam.{u} (.decl v :: Γ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ ⟨h1, h2⟩
    have h1s : CtxIso Γ (fun k ↦ θ.symm (k + 1)) := hΓ.symm (fun k ↦ θ (k + 1)) h1
    refine ⟨h1s, ?_⟩
    rw [typeIso_of_not_isClassShape hnv] at h2 ⊢
    obtain ⟨a₁, a₂, h0, ha₁, ha₂, htr⟩ := h2
    refine ⟨a₂, a₁, ?_, ?_, ?_, ?_⟩
    · change (θ 0).symm = _; rw [h0]; rfl
    · change bttMem a₂ (eval (IsoEnv.symm (fun k ↦ θ (k + 1))).env₁ v)
      rw [isoEnv_env₁_symm]; exact ha₂
    · change bttMem a₁ (eval (IsoEnv.symm (fun k ↦ θ (k + 1))).env₂ v)
      rw [isoEnv_env₂_symm]; exact ha₁
    · rw [htr]; exact (hv.symmLeft _ h1 h1s a₁ ha₁).symm
  · intro θ₁ θ₂ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ hmid hsh
    let θ₁t : IsoEnv.{u} := fun k ↦ θ₁ (k + 1)
    let θ₂t : IsoEnv.{u} := fun k ↦ θ₂ (k + 1)
    have hmidT : θ₁t.env₂ = θ₂t.env₁ :=
      funext fun k ↦ congrFun hmid (k + 1)
    have hta : CtxIso Γ (fun k ↦ (θ₁.trans θ₂) (k + 1)) :=
      hΓ.trans θ₁t θ₂t h1a h2a hmidT (fun k ↦ hsh (k + 1))
    refine ⟨hta, ?_⟩
    rw [typeIso_of_not_isClassShape hnv] at h1b h2b ⊢
    obtain ⟨a₁, a₂, h01, ha₁, _, htr1⟩ := h1b
    obtain ⟨b₁, b₂, h02, hb₁, hb₂, htr2⟩ := h2b
    have hab : a₂ = b₁ := by
      have h0 := congrFun hmid 0
      simpa [IsoEnv.env₁_at, IsoEnv.env₂_at, h01, h02] using h0
    subst hab
    refine ⟨a₁, b₂, ?_, ?_, ?_, ?_⟩
    · change (θ₁ 0).trans (θ₂ 0) = _; rw [h01, h02]; rfl
    · change bttMem a₁ (eval (θ₁t.trans θ₂t).env₁ v)
      rw [(isoEnv_env_trans (fun k ↦ hsh (k + 1))).1]; exact ha₁
    · change bttMem b₂ (eval (θ₁t.trans θ₂t).env₂ v)
      rw [(isoEnv_env_trans (fun k ↦ hsh (k + 1))).2]; exact hb₂
    · rw [htr2, htr1]
      exact (hv.transEq θ₁t θ₂t h1a h2a hta hmidT (fun k ↦ hsh (k + 1)) a₁ ha₁).symm
  · intro ρ F ⟨hρt, hρ0⟩ hF
    obtain ⟨θt, hθt, he1, hslots⟩ := hΓ.lift ρ.tail (fun i ↦ F (i + 1)) hρt (fun i ↦ hF (i + 1))
    have ha : bttMem (ρ 0) (eval θt.env₁ v) := he1.symm ▸ hρ0
    let t₀ : IsoTree.{u} := .fixed (ρ 0) (evalTransport θt v (ρ 0))
    refine ⟨IsoEnv.cons t₀ θt, ?_, ?_, ?_⟩
    · exact ctxIso_cons hθt ((typeIso_of_not_isClassShape hnv).mpr
        ⟨ρ 0, evalTransport θt v (ρ 0), rfl, ha, hv.mapMem _ hθt (ρ 0) ha, rfl⟩)
    · funext k; cases k with
      | zero => rfl
      | succ k => exact congrFun he1 k
    · intro i p hp
      cases i with
      | zero => exact False.elim (not_isSortPath_decl_zero_of_not_isClassShape hnv hp)
      | succ i =>
        obtain ⟨A, hA, htr⟩ := hslots i p (isSortPath_of_decl_succ hp)
        refine ⟨A, ?_, ?_⟩
        · rw [evalElem_applyProjPath]; rw [evalElem_applyProjPath] at hA
          simpa [Env.tail_at] using hA
        · rw [isoProj_applyProjPath]; rw [isoProj_applyProjPath] at htr
          simpa using htr
  · intro ρ ⟨hρt, hρ0⟩
    obtain ⟨θt, hθt, he1, he2, hid⟩ := hΓ.idIso ρ.tail hρt
    have ha : bttMem (ρ 0) (eval θt.env₁ v) := he1.symm ▸ hρ0
    have htr : evalTransport θt v (ρ 0) = ρ 0 := hv.idEq θt hθt hid (ρ 0) ha
    refine ⟨IsoEnv.cons (.fixed (ρ 0) (ρ 0)) θt, ?_, ?_, ?_, ?_⟩
    · refine ctxIso_cons hθt ((typeIso_of_not_isClassShape hnv).mpr
        ⟨ρ 0, ρ 0, rfl, ha, ?_, htr.symm⟩)
      rw [he2]; exact hρ0
    · funext k; cases k with
      | zero => rfl
      | succ k => exact congrFun he1 k
    · funext k; cases k with
      | zero => rfl
      | succ k => exact congrFun he2 k
    · intro k; cases k with
      | zero => exact .fixed (ρ 0)
      | succ k => exact hid k

/-- Extending `CtxParam Γ` with a parametric Boolean assumption `.assume φ :: Γ`. -/
theorem ctxParam_assume {Γ : Ctx} {φ : Expr} (hΓ : CtxParam.{u} Γ)
    (hφ : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → eval θ.env₁ φ = eval θ.env₂ φ) :
    CtxParam.{u} (.assume φ :: Γ) :=
  ⟨fun θ ⟨h1, h2, h3⟩ ↦ ⟨hΓ.symm θ h1, by rw [isoEnv_env₁_symm]; exact h3,
      by rw [isoEnv_env₂_symm]; exact h2⟩,
   fun θ₁ θ₂ ⟨h1a, h1b, _⟩ ⟨h2a, _, h2c⟩ hmid hsh ↦
      ⟨hΓ.trans θ₁ θ₂ h1a h2a hmid hsh,
        by rw [(isoEnv_env_trans hsh).1]; exact h1b,
        by rw [(isoEnv_env_trans hsh).2]; exact h2c⟩,
   fun ρ F ⟨hρ, hφρ⟩ hF ↦ by
      obtain ⟨θ, hθ, he1, hslots⟩ := hΓ.lift ρ F hρ hF
      refine ⟨θ, ⟨hθ, he1.symm ▸ hφρ, ?_⟩, he1, hslots⟩
      rw [← hφ θ hθ, he1]; exact hφρ,
   fun ρ ⟨hρ, hφρ⟩ ↦ by
      obtain ⟨θ, hθ, he1, he2, hid⟩ := hΓ.idIso ρ hρ
      exact ⟨θ, ⟨hθ, he1.symm ▸ hφρ, he2.symm ▸ hφρ⟩, he1, he2, hid⟩⟩

/-- Simultaneous freshness lifting: every sort slot in `θ.env₂` contains only fresh values
disjoint from `B` and from all four BTT value tags. -/
theorem ctxParam_exists_fresh {Γ : Ctx} (hΓ : CtxParam.{u} Γ) {ρ : Env.{u}} (hρ : Sat Γ ρ)
    (B : ZFSet.{u}) :
    ∃ θ : IsoEnv.{u}, CtxIso Γ θ ∧ θ.env₁ = ρ ∧ FreshEnv Γ B θ.env₂ := by
  classical
  let F : ℕ → List Bool → ZFSet.{u} → ZFSet.{u} × ZFSet.{u} := fun _ _ A ↦
    let h := exists_fresh_bij A B
    (h.choose, h.choose_spec.choose)
  have hF : ∀ i p A, (F i p A).2 ∈ semBijSet A (F i p A).1 := fun _ _ A ↦
    (exists_fresh_bij A B).choose_spec.choose_spec.1
  obtain ⟨θ, hθ, he1, hslots⟩ := hΓ.lift ρ F hρ hF
  refine ⟨θ, hθ, he1, (ctxIso_sat hθ).2, ?_⟩
  intro i p hp y hy
  obtain ⟨A, _, htree⟩ := hslots i p hp
  obtain ⟨A₁, A₂, f, htree', _, _, hv2⟩ := ctxIso_sort_of_isSortPath hθ hp
  rw [htree] at htree'; cases htree'
  rw [hv2, unSetVal_valSet] at hy
  exact (exists_fresh_bij A B).choose_spec.choose_spec.2 y hy

/-- Single-slot freshness lifting: maps sort slot `(i₀, p₀)` to a fresh set disjoint from `B` and
all tags, while leaving every other sort slot `(i, p) ≠ (i₀, p₀)` unchanged (`idBij`). -/
theorem ctxParam_exists_single_fresh {Γ : Ctx} (hΓ : CtxParam.{u} Γ) {ρ : Env.{u}} (hρ : Sat Γ ρ)
    (i₀ : ℕ) (p₀ : List Bool) (B : ZFSet.{u}) :
    ∃ θ : IsoEnv.{u}, CtxIso Γ θ ∧ θ.env₁ = ρ ∧
      (∀ i p, IsSortPath Γ i p →
        if i = i₀ ∧ p = p₀ then
          ∀ y ∈ unSetVal (evalElem θ.env₂ (applyProjPath p (.var i))), IsFreshVal B y
        else
          evalElem θ.env₂ (applyProjPath p (.var i)) =
            evalElem ρ (applyProjPath p (.var i))) := by
  classical
  let F : ℕ → List Bool → ZFSet.{u} → ZFSet.{u} × ZFSet.{u} := fun i p A ↦
    if i = i₀ ∧ p = p₀ then
      let h := exists_fresh_bij A B
      (h.choose, h.choose_spec.choose)
    else
      (A, idBij A)
  have hF : ∀ i p A, (F i p A).2 ∈ semBijSet A (F i p A).1 := by
    intro i p A; dsimp only [F]; split_ifs
    · exact (exists_fresh_bij A B).choose_spec.choose_spec.1
    · exact idBij_mem_semBijSet A
  obtain ⟨θ, hθ, he1, hslots⟩ := hΓ.lift ρ F hρ hF
  refine ⟨θ, hθ, he1, ?_⟩
  intro i p hp
  obtain ⟨A, hA, htree⟩ := hslots i p hp
  obtain ⟨A₁, A₂, f, htree', _, _, hv2⟩ := ctxIso_sort_of_isSortPath hθ hp
  rw [htree] at htree'; cases htree'
  split_ifs with hmatch
  · intro y hy
    rw [hv2, unSetVal_valSet] at hy
    dsimp only [F] at hy; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmatch hn)] at hy
    exact (exists_fresh_bij A B).choose_spec.choose_spec.2 y hy
  · rw [hv2, hA]; dsimp only [F]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmatch)]

/-- Single-slot value swapping: given a sort slot `(i₀, p₀)` with `a ∈ A₀` and ANY target value
`v : ZFSet.{u}`, constructs `θ` with `CtxIso Γ θ`, `θ.env₁ = ρ`, and
`evalTransport θ (applyProjPath p₀ (.var i₀)) a = v`. -/
theorem ctxParam_exists_single_swap {Γ : Ctx} (hΓ : CtxParam.{u} Γ) {ρ : Env.{u}} (hρ : Sat Γ ρ)
    {i₀ : ℕ} {p₀ : List Bool} (hp₀ : IsSortPath Γ i₀ p₀)
    {a : ZFSet.{u}} (ha : a ∈ unSetVal (evalElem ρ (applyProjPath p₀ (.var i₀))))
    (v : ZFSet.{u}) :
    ∃ θ : IsoEnv.{u}, CtxIso Γ θ ∧ θ.env₁ = ρ ∧
      evalTransport θ (applyProjPath p₀ (.var i₀)) a = v := by
  classical
  let F : ℕ → List Bool → ZFSet.{u} → ZFSet.{u} × ZFSet.{u} := fun i p A ↦
    if h : i = i₀ ∧ p = p₀ ∧ a ∈ A then
      let hex := exists_swap_bij h.2.2 v
      (hex.choose, hex.choose_spec.choose)
    else
      (A, idBij A)
  have hF : ∀ i p A, (F i p A).2 ∈ semBijSet A (F i p A).1 := by
    intro i p A; dsimp only [F]; split_ifs with h
    · exact (exists_swap_bij h.2.2 v).choose_spec.choose_spec.1
    · exact idBij_mem_semBijSet A
  obtain ⟨θ, hθ, he1, hslots⟩ := hΓ.lift ρ F hρ hF
  refine ⟨θ, hθ, he1, ?_⟩
  obtain ⟨A, hA, htree⟩ := hslots i₀ p₀ hp₀
  have haA : a ∈ A := by rw [hA, unSetVal_valSet] at ha; exact ha
  have hcond : i₀ = i₀ ∧ p₀ = p₀ ∧ a ∈ A := ⟨rfl, rfl, haA⟩
  have hne := applyProjPath_var_ne_forms p₀ i₀
  have hnot : applyProjPath p₀ (.var i₀) ≠ .boolType ∧ applyProjPath p₀ (.var i₀) ≠ .setType ∧
      (∀ u w, applyProjPath p₀ (.var i₀) ≠ .sigma u w) ∧
      (∀ u w, applyProjPath p₀ (.var i₀) ≠ .pi u w) :=
    ⟨hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2⟩
  rw [evalTransport_sort θ (projHead_applyProjPath_var p₀ i₀) hnot htree]
  dsimp only [F]
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  exact (exists_swap_bij haA v).choose_spec.choose_spec.2

end SetShapeAndCtxParam

section TransportCoherence

/-- **Two-Context Transport Coherence Theorem**: if `s₁` is a good set with `SetShape` in `Γ₁`,
`s₂` is a good set with `SetShape` in `Γ₂`, every `CtxIso Γ₁ θ'` from `ρ₀` also satisfies
`CtxIso Γ₂ θ'`, sort paths of `Γ₂` are sort paths of `Γ₁`, `v₀ ∈ eval ρ₀ s₁`, and
`evalTransport θ' s₁ v₀ ∈ eval θ'.env₂ s₂` for all such `θ'`, then `evalTransport θ s₁ v₀ =
evalTransport θ s₂ v₀`. -/
theorem evalTransport_coherence : ∀ (n : ℕ) {Γ₁ Γ₂ : Ctx} {ρ₀ : Env.{u}} {s₁ s₂ : Expr}
    {v₀ : ZFSet.{u}},
    exprSize s₁ + exprSize s₂ ≤ n →
    CtxParam.{u} Γ₁ → Sat Γ₁ ρ₀ →
    (∀ θ' : IsoEnv.{u}, CtxIso Γ₁ θ' → θ'.env₁ = ρ₀ → CtxIso Γ₂ θ') →
    (∀ i p, IsSortPath Γ₂ i p → IsSortPath Γ₁ i p) →
    GoodSet.{u} Γ₁ s₁ → GoodSet.{u} Γ₂ s₂ →
    SetShape.{u} Γ₁ s₁ → SetShape.{u} Γ₂ s₂ →
    bttMem v₀ (eval ρ₀ s₁) →
    (∀ θ' : IsoEnv.{u}, CtxIso Γ₁ θ' → θ'.env₁ = ρ₀ →
      bttMem (evalTransport θ' s₁ v₀) (eval θ'.env₂ s₂)) →
    ∀ θ : IsoEnv.{u}, CtxIso Γ₁ θ → θ.env₁ = ρ₀ →
      evalTransport θ s₁ v₀ = evalTransport θ s₂ v₀ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ₁ Γ₂ ρ₀ s₁ s₂ v₀ hsz hΓ₁ hρ₀ hCtx hSort gs₁ gs₂ sh₁ sh₂ hv₀ H θ hθ he1
    have mem_head₁ : ∀ {ρ : Env.{u}} {s : Expr} {y : ZFSet.{u}},
        GoodSet.{u} Γ₁ s → Sat Γ₁ ρ → bttMem y (eval ρ s) →
        y ∈ unSetVal (evalElem ρ (projHead s)) := fun {ρ s y} gs hρ hy ↦
      mem_unSetVal_projHead ρ s ((bttMem_iff_mem_unSetVal (gs.isSet ρ hρ) y).mp hy)
    have mem_head₂ : ∀ {ρ : Env.{u}} {s : Expr} {y : ZFSet.{u}},
        GoodSet.{u} Γ₂ s → Sat Γ₂ ρ → bttMem y (eval ρ s) →
        y ∈ unSetVal (evalElem ρ (projHead s)) := fun {ρ s y} gs hρ hy ↦
      mem_unSetVal_projHead ρ s ((bttMem_iff_mem_unSetVal (gs.isSet ρ hρ) y).mp hy)
    have hρ₀₂ : Sat Γ₂ ρ₀ := by
      obtain ⟨θid, hθid, he1id, _, _⟩ := hΓ₁.idIso ρ₀ hρ₀
      exact he1id ▸ (ctxIso_sat (hCtx θid hθid he1id)).1
    cases sh₁ with
    | boolType h1 =>
      have hv1 : v₀ ∈ unSetVal (evalElem ρ₀ .boolType) := h1 ▸ mem_head₁ gs₁ hρ₀ hv₀
      have hvb : ∃ b : Bool, v₀ = valBool b := by
        rw [← bttMem_iff_mem_unSetVal ((goodSet_boolType Γ₁).isSet ρ₀ hρ₀),
          eval_boolType, bttMem_semBool] at hv1
        exact hv1
      obtain ⟨b, rfl⟩ := hvb
      rw [evalTransport_boolType θ h1]
      cases sh₂ with
      | boolType h2 => rw [evalTransport_boolType θ h2]
      | @sortPath _ _ i₂ p₂ h2 hp2 =>
        obtain ⟨θ', hθ', he1', hslots⟩ := ctxParam_exists_single_fresh hΓ₁ hρ₀ i₂ p₂ ∅
        have hmem := H θ' hθ' he1'
        rw [evalTransport_boolType θ' h1] at hmem
        have hmh : valBool b ∈ unSetVal (evalElem θ'.env₂ (applyProjPath p₂ (.var i₂))) :=
          h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
        have hfr := hslots i₂ p₂ (hSort i₂ p₂ hp2)
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
        exact absurd rfl ((hfr _ hmh).2.1 b)
      | sigma h2 hnv₂ hnw₂ gv₂ gw₂ _ _ _ _ =>
        obtain ⟨θ', hθ', he1', _, _⟩ := hΓ₁.idIso ρ₀ hρ₀
        have hmem := H θ' hθ' he1'
        rw [evalTransport_boolType θ' h1] at hmem
        have hmh : valBool b ∈ unSetVal (evalElem θ'.env₂ (.sigma _ _)) :=
          h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
        have hgs := goodSet_sigma gv₂ gw₂ hnv₂ hnw₂
        have hbm : bttMem (valBool b) (eval θ'.env₂ (.sigma _ _)) :=
          (bttMem_iff_mem_unSetVal (hgs.isSet _ (ctxIso_sat (hCtx θ' hθ' he1')).2) _).mpr hmh
        rw [eval_sigma, bttMem_semSigma] at hbm
        obtain ⟨x, y, heq, _, _⟩ := hbm
        exact absurd heq (valBool_ne_valPair b x y)
      | pi h2 _ _ _ _ _ _ _ =>
        obtain ⟨θ', hθ', he1', _, _⟩ := hΓ₁.idIso ρ₀ hρ₀
        have hmem := H θ' hθ' he1'
        rw [evalTransport_boolType θ' h1] at hmem
        have hmh : valBool b ∈ unSetVal (evalElem θ'.env₂ (.pi _ _)) :=
          h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
        simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at hmh
        obtain ⟨g, hg, _⟩ := mem_semPiSet.mp hmh
        exact absurd hg (valBool_ne_valFun b g)
      | emptyCtx h => exact False.elim (h ρ₀ hρ₀₂)
    | @sortPath _ _ i₁ p₁ h1 hp1 =>
      cases sh₂ with
      | boolType h2 =>
        obtain ⟨θ', hθ', he1', hslots⟩ := ctxParam_exists_single_fresh hΓ₁ hρ₀ i₁ p₁ ∅
        have hmem := H θ' hθ' he1'
        have hmh : evalTransport θ' s₁ v₀ ∈ unSetVal (evalElem θ'.env₂ .boolType) :=
          h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
        rw [← bttMem_iff_mem_unSetVal ((goodSet_boolType Γ₂).isSet _
            (ctxIso_sat (hCtx θ' hθ' he1')).2),
          eval_boolType, bttMem_semBool] at hmh
        obtain ⟨b, hb⟩ := hmh
        have h1m : evalTransport θ' s₁ v₀ ∈
            unSetVal (evalElem θ'.env₂ (applyProjPath p₁ (.var i₁))) :=
          h1 ▸ mem_head₁ gs₁ (ctxIso_sat hθ').2 (gs₁.mapMem θ' hθ' v₀ (he1'.symm ▸ hv₀))
        have hfr := hslots i₁ p₁ hp1
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
        exact absurd hb ((hfr _ h1m).2.1 b)
      | @sortPath _ _ i₂ p₂ h2 hp2 =>
        by_cases heq : i₁ = i₂ ∧ p₁ = p₂
        · obtain ⟨rfl, rfl⟩ := heq
          exact evalTransport_eq_of_projHead_eq θ (h1.trans h2.symm) v₀
        · let B := unSetVal (evalElem ρ₀ (applyProjPath p₂ (.var i₂)))
          obtain ⟨θ', hθ', he1', hslots⟩ := ctxParam_exists_single_fresh hΓ₁ hρ₀ i₁ p₁ B
          have hmem := H θ' hθ' he1'
          have h2m : evalTransport θ' s₁ v₀ ∈
              unSetVal (evalElem θ'.env₂ (applyProjPath p₂ (.var i₂))) :=
            h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
          have hstay := hslots i₂ p₂ (hSort i₂ p₂ hp2)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1.symm, h.2.symm⟩ heq)] at hstay
          rw [hstay] at h2m
          have h1m : evalTransport θ' s₁ v₀ ∈
              unSetVal (evalElem θ'.env₂ (applyProjPath p₁ (.var i₁))) :=
            h1 ▸ mem_head₁ gs₁ (ctxIso_sat hθ').2 (gs₁.mapMem θ' hθ' v₀ (he1'.symm ▸ hv₀))
          have hfr := hslots i₁ p₁ hp1
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
          exact absurd h2m (hfr _ h1m).1
      | sigma h2 hnv₂ hnw₂ gv₂ gw₂ _ _ _ _ =>
        obtain ⟨θ', hθ', he1', hslots⟩ := ctxParam_exists_single_fresh hΓ₁ hρ₀ i₁ p₁ ∅
        have hmem := H θ' hθ' he1'
        have hmh : evalTransport θ' s₁ v₀ ∈ unSetVal (evalElem θ'.env₂ (.sigma _ _)) :=
          h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
        have hgs := goodSet_sigma gv₂ gw₂ hnv₂ hnw₂
        have hbm :=
          (bttMem_iff_mem_unSetVal (hgs.isSet _ (ctxIso_sat (hCtx θ' hθ' he1')).2) _).mpr hmh
        rw [eval_sigma, bttMem_semSigma] at hbm
        obtain ⟨a, b, hab, _, _⟩ := hbm
        have h1m : evalTransport θ' s₁ v₀ ∈
            unSetVal (evalElem θ'.env₂ (applyProjPath p₁ (.var i₁))) :=
          h1 ▸ mem_head₁ gs₁ (ctxIso_sat hθ').2 (gs₁.mapMem θ' hθ' v₀ (he1'.symm ▸ hv₀))
        have hfr := hslots i₁ p₁ hp1
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
        exact absurd hab ((hfr _ h1m).2.2.1 a b)
      | pi h2 _ _ _ _ _ _ _ =>
        obtain ⟨θ', hθ', he1', hslots⟩ := ctxParam_exists_single_fresh hΓ₁ hρ₀ i₁ p₁ ∅
        have hmem := H θ' hθ' he1'
        have hmh : evalTransport θ' s₁ v₀ ∈ unSetVal (evalElem θ'.env₂ (.pi _ _)) :=
          h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
        simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at hmh
        obtain ⟨g, hg, _⟩ := mem_semPiSet.mp hmh
        have h1m : evalTransport θ' s₁ v₀ ∈
            unSetVal (evalElem θ'.env₂ (applyProjPath p₁ (.var i₁))) :=
          h1 ▸ mem_head₁ gs₁ (ctxIso_sat hθ').2 (gs₁.mapMem θ' hθ' v₀ (he1'.symm ▸ hv₀))
        have hfr := hslots i₁ p₁ hp1
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
        exact absurd hg ((hfr _ h1m).2.2.2.1 g)
      | emptyCtx h => exact False.elim (h ρ₀ hρ₀₂)
    | @sigma _ _ v₁ w₁ h1 hnv₁ hnw₁ gv₁ gw₁ sv₁ sw₁ hlv₁ hlw₁ =>
      have hgs₁ := goodSet_sigma gv₁ gw₁ hnv₁ hnw₁
      have hv1m : bttMem v₀ (eval ρ₀ (.sigma v₁ w₁)) :=
        (bttMem_iff_mem_unSetVal (hgs₁.isSet ρ₀ hρ₀) v₀).mpr (h1 ▸ mem_head₁ gs₁ hρ₀ hv₀)
      rw [eval_sigma, bttMem_semSigma] at hv1m
      obtain ⟨a₀, b₀, rfl, ha₀, hb₀⟩ := hv1m
      cases sh₂ with
      | boolType h2 =>
        obtain ⟨θ', hθ', he1', _, _⟩ := hΓ₁.idIso ρ₀ hρ₀
        have hmem := H θ' hθ' he1'
        rw [evalTransport_sigma θ' h1] at hmem
        have hmh : valPair _ _ ∈ unSetVal (evalElem θ'.env₂ .boolType) :=
          h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
        rw [← bttMem_iff_mem_unSetVal ((goodSet_boolType Γ₂).isSet _
            (ctxIso_sat (hCtx θ' hθ' he1')).2),
          eval_boolType, bttMem_semBool] at hmh
        obtain ⟨b, hb⟩ := hmh
        exact absurd hb.symm (valBool_ne_valPair b _ _)
      | @sortPath _ _ i₂ p₂ h2 hp2 =>
        obtain ⟨θ', hθ', he1', hslots⟩ := ctxParam_exists_single_fresh hΓ₁ hρ₀ i₂ p₂ ∅
        have hmem := H θ' hθ' he1'
        rw [evalTransport_sigma θ' h1] at hmem
        have hmh : valPair _ _ ∈ unSetVal (evalElem θ'.env₂ (applyProjPath p₂ (.var i₂))) :=
          h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
        have hfr := hslots i₂ p₂ (hSort i₂ p₂ hp2)
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
        exact absurd rfl ((hfr _ hmh).2.2.1 _ _)
      | pi h2 _ _ _ _ _ _ _ =>
        obtain ⟨θ', hθ', he1', _, _⟩ := hΓ₁.idIso ρ₀ hρ₀
        have hmem := H θ' hθ' he1'
        rw [evalTransport_sigma θ' h1] at hmem
        have hmh : valPair _ _ ∈ unSetVal (evalElem θ'.env₂ (.pi _ _)) :=
          h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
        simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at hmh
        obtain ⟨g, hg, _⟩ := mem_semPiSet.mp hmh
        exact absurd hg (valPair_ne_valFun _ _ g)
      | emptyCtx h => exact False.elim (h ρ₀ hρ₀₂)
      | @sigma _ _ v₂ w₂ h2 hnv₂ hnw₂ gv₂ gw₂ sv₂ sw₂ hlv₂ hlw₂ =>
        have hgs₂ := goodSet_sigma gv₂ gw₂ hnv₂ hnw₂
        have hpair : ∀ θ' : IsoEnv.{u}, CtxIso Γ₁ θ' → θ'.env₁ = ρ₀ →
            bttMem (evalTransport θ' v₁ a₀) (eval θ'.env₂ v₂) ∧
            bttMem (evalTransport (IsoEnv.cons (.fixed a₀ (evalTransport θ' v₁ a₀)) θ') w₁ b₀)
              (eval (Env.cons (evalTransport θ' v₁ a₀) θ'.env₂) w₂) := by
          intro θ' hθ' he1'
          have hmem := H θ' hθ' he1'
          rw [evalTransport_sigma θ' h1, fstVal_valPair, sndVal_valPair] at hmem
          have hmh : valPair (evalTransport θ' v₁ a₀)
              (evalTransport (IsoEnv.cons (.fixed a₀ (evalTransport θ' v₁ a₀)) θ') w₁ b₀) ∈
              unSetVal (evalElem θ'.env₂ (.sigma v₂ w₂)) :=
            h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
          have hbm := (bttMem_iff_mem_unSetVal
            (hgs₂.isSet _ (ctxIso_sat (hCtx θ' hθ' he1')).2) _).mpr hmh
          rw [eval_sigma, bttMem_semSigma] at hbm
          obtain ⟨a', b', heq, ha', hb'⟩ := hbm
          obtain ⟨rfl, rfl⟩ := valPair_inj.mp heq
          exact ⟨ha', hb'⟩
        have hfstEq : ∀ θ' : IsoEnv.{u}, CtxIso Γ₁ θ' → θ'.env₁ = ρ₀ →
            evalTransport θ' v₁ a₀ = evalTransport θ' v₂ a₀ :=
          fun θ' hθ' he1' ↦ ih (exprSize v₁ + exprSize v₂) (by omega) le_rfl
            hΓ₁ hρ₀ hCtx hSort gv₁ gv₂ sv₁ sv₂ ha₀
            (fun θ'' hθ'' he1'' ↦ (hpair θ'' hθ'' he1'').1) θ' hθ' he1'
        have hΓ₁' : CtxParam.{u} (.decl v₁ :: Γ₁) := ctxParam_decl_set hΓ₁ gv₁ hnv₁
        have hρ₀' : Sat (.decl v₁ :: Γ₁) (Env.cons a₀ ρ₀) := sat_cons_decl.mpr ⟨hρ₀, ha₀⟩
        have hCtx' : ∀ θ_ext : IsoEnv.{u},
            CtxIso (.decl v₁ :: Γ₁) θ_ext → θ_ext.env₁ = Env.cons a₀ ρ₀ →
            CtxIso (.decl v₂ :: Γ₂) θ_ext := by
          intro θ_ext ⟨h1e, h2e⟩ he1e
          let θ' : IsoEnv.{u} := fun k ↦ θ_ext (k + 1)
          have he1' : θ'.env₁ = ρ₀ := funext fun k ↦ congrFun he1e (k + 1)
          obtain ⟨x₁, x₂, h0, _, _, htr⟩ := (typeIso_of_not_isClassShape hnv₁).mp h2e
          have hx1 : x₁ = a₀ := by
            have := congrFun he1e 0
            simpa [IsoEnv.env₁_at, h0] using this
          rw [hx1] at h0 htr
          refine ⟨hCtx θ' h1e he1',
            (typeIso_of_not_isClassShape hnv₂).mpr ⟨a₀, x₂, h0, ?_, ?_, ?_⟩⟩
          · obtain ⟨θid, hθid, he1id, he2id, hid⟩ := hΓ₁.idIso ρ₀ hρ₀
            have ha₂ := (hpair θid hθid he1id).1
            rw [gv₁.idEq θid hθid hid a₀ (he1id.symm ▸ ha₀), he2id] at ha₂
            rwa [he1']
          · rw [htr]; exact (hpair θ' h1e he1').1
          · rw [htr]; exact hfstEq θ' h1e he1'
        have hSort' : ∀ i p, IsSortPath (.decl v₂ :: Γ₂) i p →
            IsSortPath (.decl v₁ :: Γ₁) i p := by
          intro i p hp
          cases i with
          | zero => exact False.elim (not_isSortPath_decl_zero_of_not_isClassShape hnv₂ hp)
          | succ i => exact isSortPath_decl_succ (hSort i p (isSortPath_of_decl_succ hp))
        have hsub : ∀ θ_ext : IsoEnv.{u}, CtxIso (.decl v₁ :: Γ₁) θ_ext →
            θ_ext.env₁ = Env.cons a₀ ρ₀ →
            bttMem (evalTransport θ_ext w₁ b₀) (eval θ_ext.env₂ w₂) := by
          intro θ_ext ⟨h1e, h2e⟩ he1e
          let θ' : IsoEnv.{u} := fun k ↦ θ_ext (k + 1)
          have he1' : θ'.env₁ = ρ₀ := funext fun k ↦ congrFun he1e (k + 1)
          obtain ⟨x₁, x₂, h0, _, _, htr⟩ := (typeIso_of_not_isClassShape hnv₁).mp h2e
          have hx1 : x₁ = a₀ := by
            have := congrFun he1e 0
            simpa [IsoEnv.env₁_at, h0] using this
          rw [hx1] at h0 htr
          have hθext : θ_ext = IsoEnv.cons (.fixed a₀ (evalTransport θ' v₁ a₀)) θ' := by
            funext k; cases k with
            | zero => rw [h0, htr]; rfl
            | succ k => rfl
          have hb' := (hpair θ' h1e he1').2
          rw [hθext]; simpa using hb'
        have hθext : CtxIso (.decl v₁ :: Γ₁)
            (IsoEnv.cons (.fixed a₀ (evalTransport θ v₁ a₀)) θ) :=
          ctxIso_cons hθ ((typeIso_of_not_isClassShape hnv₁).mpr
            ⟨a₀, evalTransport θ v₁ a₀, rfl, he1.symm ▸ ha₀,
              gv₁.mapMem θ hθ a₀ (he1.symm ▸ ha₀), rfl⟩)
        have he1ext : (IsoEnv.cons (.fixed a₀ (evalTransport θ v₁ a₀)) θ).env₁ =
            Env.cons a₀ ρ₀ := by simp [he1]
        have hsndEq := ih (exprSize w₁ + exprSize w₂) (by omega) le_rfl
          hΓ₁' hρ₀' hCtx' hSort' gw₁ gw₂ sw₁ sw₂ hb₀ hsub _ hθext he1ext
        rw [evalTransport_sigma θ h1, evalTransport_sigma θ h2, fstVal_valPair, sndVal_valPair]
        rw [← hfstEq θ hθ he1, hsndEq]
    | @pi _ _ v₁ w₁ h1 hnv₁ gv₁ gw₁ sv₁ sw₁ hlv₁ hlw₁ =>
      have hgs₁ := goodSet_pi gv₁ gw₁ hnv₁ hΓ₁.symm
      have hv1m : bttMem v₀ (eval ρ₀ (.pi v₁ w₁)) :=
        (bttMem_iff_mem_unSetVal (hgs₁.isSet ρ₀ hρ₀) v₀).mpr (h1 ▸ mem_head₁ gs₁ hρ₀ hv₀)
      rw [eval_pi, bttMem_valSet] at hv1m
      have htr_valFun : ∀ θ' : IsoEnv.{u}, CtxIso Γ₁ θ' → θ'.env₁ = ρ₀ →
          ∃ g, evalTransport θ' s₁ v₀ = valFun g := by
        intro θ' hθ' he1'
        have h1m : evalTransport θ' s₁ v₀ ∈ unSetVal (evalElem θ'.env₂ (.pi v₁ w₁)) :=
          h1 ▸ mem_head₁ gs₁ (ctxIso_sat hθ').2 (gs₁.mapMem θ' hθ' v₀ (he1'.symm ▸ hv₀))
        simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at h1m
        obtain ⟨g, hg, _⟩ := mem_semPiSet.mp h1m
        exact ⟨g, hg⟩
      cases sh₂ with
      | boolType h2 =>
        obtain ⟨θ', hθ', he1', _, _⟩ := hΓ₁.idIso ρ₀ hρ₀
        obtain ⟨g, hg⟩ := htr_valFun θ' hθ' he1'
        have hmem := H θ' hθ' he1'
        have hmh : evalTransport θ' s₁ v₀ ∈ unSetVal (evalElem θ'.env₂ .boolType) :=
          h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
        rw [← bttMem_iff_mem_unSetVal ((goodSet_boolType Γ₂).isSet _
            (ctxIso_sat (hCtx θ' hθ' he1')).2),
          eval_boolType, bttMem_semBool] at hmh
        obtain ⟨b, hb⟩ := hmh
        exact absurd (hb.symm.trans hg) (valBool_ne_valFun b g)
      | @sortPath _ _ i₂ p₂ h2 hp2 =>
        obtain ⟨θ', hθ', he1', hslots⟩ := ctxParam_exists_single_fresh hΓ₁ hρ₀ i₂ p₂ ∅
        obtain ⟨g, hg⟩ := htr_valFun θ' hθ' he1'
        have hmem := H θ' hθ' he1'
        have hmh : evalTransport θ' s₁ v₀ ∈
            unSetVal (evalElem θ'.env₂ (applyProjPath p₂ (.var i₂))) :=
          h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
        have hfr := hslots i₂ p₂ (hSort i₂ p₂ hp2)
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)] at hfr
        exact absurd hg ((hfr _ hmh).2.2.2.1 g)
      | sigma h2 hnv₂ hnw₂ gv₂ gw₂ _ _ _ _ =>
        obtain ⟨θ', hθ', he1', _, _⟩ := hΓ₁.idIso ρ₀ hρ₀
        obtain ⟨g, hg⟩ := htr_valFun θ' hθ' he1'
        have hmem := H θ' hθ' he1'
        have hmh : evalTransport θ' s₁ v₀ ∈ unSetVal (evalElem θ'.env₂ (.sigma _ _)) :=
          h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 hmem
        have hgs₂ := goodSet_sigma gv₂ gw₂ hnv₂ hnw₂
        have hbm :=
          (bttMem_iff_mem_unSetVal (hgs₂.isSet _ (ctxIso_sat (hCtx θ' hθ' he1')).2) _).mpr hmh
        rw [eval_sigma, bttMem_semSigma] at hbm
        obtain ⟨a, b, hab, _, _⟩ := hbm
        exact absurd (hab.symm.trans hg) (valPair_ne_valFun a b g)
      | emptyCtx h => exact False.elim (h ρ₀ hρ₀₂)
      | @pi _ _ v₂ w₂ h2 hnv₂ gv₂ gw₂ sv₂ sw₂ hlv₂ hlw₂ =>
        have hdom_all : ∀ θ' : IsoEnv.{u}, CtxIso Γ₁ θ' → θ'.env₁ = ρ₀ →
            unSetVal (evalElem θ'.env₂ v₁) = unSetVal (evalElem θ'.env₂ v₂) ∧
            evalTransport θ' s₁ v₀ ∈ semPiSet (unSetVal (evalElem θ'.env₂ v₂))
              (fun a' ↦ unSetVal (evalElem (Env.cons a' θ'.env₂) w₂)) := by
          intro θ' hθ' he1'
          have h1m : evalTransport θ' s₁ v₀ ∈
              unSetVal (evalElem θ'.env₂ (.pi v₁ w₁)) :=
            h1 ▸ mem_head₁ gs₁ (ctxIso_sat hθ').2 (gs₁.mapMem θ' hθ' v₀ (he1'.symm ▸ hv₀))
          have h2m : evalTransport θ' s₁ v₀ ∈
              unSetVal (evalElem θ'.env₂ (.pi v₂ w₂)) :=
            h2 ▸ mem_head₂ gs₂ (ctxIso_sat (hCtx θ' hθ' he1')).2 (H θ' hθ' he1')
          simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at h1m h2m
          exact ⟨dom_eq_of_mem_semPiSet_inter h1m h2m, h2m⟩
        have hdom0 : unSetVal (evalElem ρ₀ v₁) = unSetVal (evalElem ρ₀ v₂) := by
          obtain ⟨θid, hθid, he1id, he2id, _⟩ := hΓ₁.idIso ρ₀ hρ₀
          simpa [he2id] using (hdom_all θid hθid he1id).1
        have hdom_eq : ∀ {a₀ : ZFSet.{u}}, a₀ ∈ unSetVal (evalElem ρ₀ v₁) →
            ∀ θ' : IsoEnv.{u}, CtxIso Γ₁ θ' → θ'.env₁ = ρ₀ →
            evalTransport θ' v₁ a₀ = evalTransport θ' v₂ a₀ := by
          intro a₀ ha₀ θ' hθ' he1'
          have ha₀m : bttMem a₀ (eval ρ₀ v₁) :=
            (bttMem_iff_mem_unSetVal (gv₁.isSet ρ₀ hρ₀) a₀).mpr ha₀
          refine ih (exprSize v₁ + exprSize v₂) (by omega) le_rfl
            hΓ₁ hρ₀ hCtx hSort gv₁ gv₂ sv₁ sv₂ ha₀m ?_ θ' hθ' he1'
          intro θ'' hθ'' he1''
          have hm1 := gv₁.mapMem θ'' hθ'' a₀ (he1''.symm ▸ ha₀m)
          have h1u := (bttMem_iff_mem_unSetVal (gv₁.isSet _ (ctxIso_sat hθ'').2) _).mp hm1
          rw [(hdom_all θ'' hθ'' he1'').1] at h1u
          exact (bttMem_iff_mem_unSetVal
            (gv₂.isSet _ (ctxIso_sat (hCtx θ'' hθ'' he1'')).2) _).mpr h1u
        rw [evalTransport_pi θ h1, evalTransport_pi θ h2, he1, (hdom_all θ hθ he1).1]
        apply mkFunVal_congr
        intro z' hz'
        have hz'₁ : z' ∈ unSetVal (evalElem θ.env₂ v₁) := (hdom_all θ hθ he1).1 ▸ hz'
        have hz'm₁ : bttMem z' (eval θ.env₂ v₁) :=
          (bttMem_iff_mem_unSetVal (gv₁.isSet _ (ctxIso_sat hθ).2) z').mpr hz'₁
        have hθs : CtxIso Γ₁ θ.symm := hΓ₁.symm θ hθ
        have ha₀m : bttMem (evalTransport θ.symm v₁ z') (eval ρ₀ v₁) := by
          have := gv₁.mapMem _ hθs z' (by simpa using hz'm₁); simpa [he1] using this
        have ha₀ : evalTransport θ.symm v₁ z' ∈ unSetVal (evalElem ρ₀ v₁) :=
          (bttMem_iff_mem_unSetVal (gv₁.isSet ρ₀ hρ₀) _).mp ha₀m
        set a₀ := evalTransport θ.symm v₁ z'
        have htr_z' : evalTransport θ v₁ a₀ = z' := gv₁.symmRight θ hθ hθs z' hz'm₁
        have hinv₁ : invOnSet (unSetVal (evalElem ρ₀ v₁)) (evalTransport θ v₁) z' = a₀ := by
          rw [← htr_z']
          refine invOnSet_apply ha₀ fun x hx y hy hxy ↦ ?_
          have hxm := (bttMem_iff_mem_unSetVal (gv₁.isSet ρ₀ hρ₀) x).mpr hx
          have hym := (bttMem_iff_mem_unSetVal (gv₁.isSet ρ₀ hρ₀) y).mpr hy
          rw [← gv₁.symmLeft θ hθ hθs x (he1.symm ▸ hxm),
            ← gv₁.symmLeft θ hθ hθs y (he1.symm ▸ hym), hxy]
        have hinv₂ : invOnSet (unSetVal (evalElem ρ₀ v₂)) (evalTransport θ v₂) z' = a₀ := by
          rw [← hdom0, ← htr_z', hdom_eq ha₀ θ hθ he1]
          refine invOnSet_apply ha₀ fun x hx y hy hxy ↦ ?_
          rw [← hdom_eq hx θ hθ he1, ← hdom_eq hy θ hθ he1] at hxy
          have hxm := (bttMem_iff_mem_unSetVal (gv₁.isSet ρ₀ hρ₀) x).mpr hx
          have hym := (bttMem_iff_mem_unSetVal (gv₁.isSet ρ₀ hρ₀) y).mpr hy
          rw [← gv₁.symmLeft θ hθ hθs x (he1.symm ▸ hxm),
            ← gv₁.symmLeft θ hθ hθs y (he1.symm ▸ hym), hxy]
        dsimp only
        rw [hinv₁, hinv₂]
        have hb₀ : appVal v₀ a₀ ∈ unSetVal (evalElem (Env.cons a₀ ρ₀) w₁) :=
          appVal_mem_of_mem_semPiSet hv1m ha₀
        have hb₀m : bttMem (appVal v₀ a₀) (eval (Env.cons a₀ ρ₀) w₁) :=
          (bttMem_iff_mem_unSetVal (gw₁.isSet _ (sat_cons_decl.mpr ⟨hρ₀, ha₀m⟩)) _).mpr hb₀
        have hΓ₁' : CtxParam.{u} (.decl v₁ :: Γ₁) := ctxParam_decl_set hΓ₁ gv₁ hnv₁
        have hρ₀' : Sat (.decl v₁ :: Γ₁) (Env.cons a₀ ρ₀) := sat_cons_decl.mpr ⟨hρ₀, ha₀m⟩
        have hCtx' : ∀ θ_ext : IsoEnv.{u},
            CtxIso (.decl v₁ :: Γ₁) θ_ext → θ_ext.env₁ = Env.cons a₀ ρ₀ →
            CtxIso (.decl v₂ :: Γ₂) θ_ext := by
          intro θ_ext ⟨h1e, h2e⟩ he1e
          let θ' : IsoEnv.{u} := fun k ↦ θ_ext (k + 1)
          have he1' : θ'.env₁ = ρ₀ := funext fun k ↦ congrFun he1e (k + 1)
          rw [typeIso_of_not_isClassShape hnv₁] at h2e
          obtain ⟨x₁, x₂, h0, _, _, htr⟩ := h2e
          have hx1 : x₁ = a₀ := by
            have := congrFun he1e 0
            simpa [IsoEnv.env₁_at, h0] using this
          subst hx1
          refine ⟨hCtx θ' h1e he1',
            (typeIso_of_not_isClassShape hnv₂).mpr ⟨a₀, x₂, h0, ?_, ?_, ?_⟩⟩
          · rw [he1']
            exact (bttMem_iff_mem_unSetVal (gv₂.isSet ρ₀ hρ₀₂) a₀).mpr (hdom0 ▸ ha₀)
          · rw [htr]
            have hm1 := gv₁.mapMem θ' h1e a₀ (he1'.symm ▸ ha₀m)
            have h1u := (bttMem_iff_mem_unSetVal (gv₁.isSet _ (ctxIso_sat h1e).2) _).mp hm1
            rw [(hdom_all θ' h1e he1').1] at h1u
            exact (bttMem_iff_mem_unSetVal
              (gv₂.isSet _ (ctxIso_sat (hCtx θ' h1e he1')).2) _).mpr h1u
          · rw [htr]; exact hdom_eq ha₀ θ' h1e he1'
        have hSort' : ∀ i p, IsSortPath (.decl v₂ :: Γ₂) i p →
            IsSortPath (.decl v₁ :: Γ₁) i p := by
          intro i p hp
          cases i with
          | zero => exact False.elim (not_isSortPath_decl_zero_of_not_isClassShape hnv₂ hp)
          | succ i => exact isSortPath_decl_succ (hSort i p (isSortPath_of_decl_succ hp))
        have hsub : ∀ θ_ext : IsoEnv.{u}, CtxIso (.decl v₁ :: Γ₁) θ_ext →
            θ_ext.env₁ = Env.cons a₀ ρ₀ →
            bttMem (evalTransport θ_ext w₁ (appVal v₀ a₀)) (eval θ_ext.env₂ w₂) := by
          intro θ_ext ⟨h1e, h2e⟩ he1e
          let θ' : IsoEnv.{u} := fun k ↦ θ_ext (k + 1)
          have he1' : θ'.env₁ = ρ₀ := funext fun k ↦ congrFun he1e (k + 1)
          obtain ⟨x₁, x₂, h0, _, _, htr⟩ := (typeIso_of_not_isClassShape hnv₁).mp h2e
          obtain rfl : x₁ = a₀ := by
            have := congrFun he1e 0
            simpa [IsoEnv.env₁_at, h0] using this
          have hθext : θ_ext = IsoEnv.cons (.fixed a₀ (evalTransport θ' v₁ a₀)) θ' := by
            funext k; cases k with
            | zero => rw [h0, htr]; rfl
            | succ k => rfl
          have hθ's := hΓ₁.symm θ' h1e
          have hza₁ : evalTransport θ' v₁ a₀ ∈ unSetVal (evalElem θ'.env₂ v₁) :=
            (bttMem_iff_mem_unSetVal (gv₁.isSet _ (ctxIso_sat h1e).2) _).mp
              (gv₁.mapMem θ' h1e a₀ (he1'.symm ▸ ha₀m))
          have hza₂ : evalTransport θ' v₁ a₀ ∈ unSetVal (evalElem θ'.env₂ v₂) :=
            (hdom_all θ' h1e he1').1 ▸ hza₁
          have happ := appVal_mem_of_mem_semPiSet (hdom_all θ' h1e he1').2 hza₂
          rw [evalTransport_pi θ' h1, appVal_mkFunVal hza₁] at happ
          have hinv' : invOnSet (unSetVal (evalElem θ'.env₁ v₁)) (evalTransport θ' v₁)
              (evalTransport θ' v₁ a₀) = a₀ := by
            refine invOnSet_apply (he1'.symm ▸ ha₀) fun x hx y hy hxy ↦ ?_
            have hxm := (bttMem_iff_mem_unSetVal (gv₁.isSet _ (ctxIso_sat h1e).1) x).mpr hx
            have hym := (bttMem_iff_mem_unSetVal (gv₁.isSet _ (ctxIso_sat h1e).1) y).mpr hy
            rw [← gv₁.symmLeft θ' h1e hθ's x hxm, ← gv₁.symmLeft θ' h1e hθ's y hym, hxy]
          dsimp only at happ
          rw [hinv'] at happ
          have hsat₂ := (ctxIso_sat (hCtx' θ_ext ⟨h1e, h2e⟩ he1e)).2
          rw [hθext] at hsat₂ ⊢
          exact (bttMem_iff_mem_unSetVal (gw₂.isSet _ hsat₂) _).mpr (by simpa using happ)
        have hθext : CtxIso (.decl v₁ :: Γ₁) (IsoEnv.cons (.fixed a₀ z') θ) := by
          have hc := ctxIso_cons hθ ((typeIso_of_not_isClassShape hnv₁).mpr
            ⟨a₀, evalTransport θ v₁ a₀, rfl, he1.symm ▸ ha₀m,
              gv₁.mapMem θ hθ a₀ (he1.symm ▸ ha₀m), rfl⟩)
          rwa [htr_z'] at hc
        have he1ext : (IsoEnv.cons (.fixed a₀ z') θ).env₁ = Env.cons a₀ ρ₀ := by simp [he1]
        exact ih (exprSize w₁ + exprSize w₂) (by omega) le_rfl
          hΓ₁' hρ₀' hCtx' hSort' gw₁ gw₂ sw₁ sw₂ hb₀m hsub _ hθext he1ext
    | emptyCtx h => exact False.elim (h ρ₀ hρ₀)

/-- Single-context corollary of `evalTransport_coherence`. -/
theorem evalTransport_coherence_same {Γ : Ctx} {ρ₀ : Env.{u}} {s₁ s₂ : Expr} {v₀ : ZFSet.{u}}
    (hΓ : CtxParam.{u} Γ) (hρ₀ : Sat Γ ρ₀)
    (gs₁ : GoodSet.{u} Γ s₁) (gs₂ : GoodSet.{u} Γ s₂)
    (sh₁ : SetShape.{u} Γ s₁) (sh₂ : SetShape.{u} Γ s₂)
    (hv₀ : bttMem v₀ (eval ρ₀ s₁))
    (H : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' → θ'.env₁ = ρ₀ →
      bttMem (evalTransport θ' s₁ v₀) (eval θ'.env₂ s₂))
    (θ : IsoEnv.{u}) (hθ : CtxIso Γ θ) (he1 : θ.env₁ = ρ₀) :
    evalTransport θ s₁ v₀ = evalTransport θ s₂ v₀ :=
  evalTransport_coherence (exprSize s₁ + exprSize s₂) le_rfl hΓ hρ₀
    (fun _ h _ ↦ h) (fun _ _ h ↦ h) gs₁ gs₂ sh₁ sh₂ hv₀ H θ hθ he1

end TransportCoherence

section IsoOfTermAndSubst

/-- Extracts the structured sort-bijection tree induced by a class-typed term `e : σ` under `θ`. -/
@[expose, simp] noncomputable def isoOfTerm (θ : IsoEnv.{u}) (e : Expr) : Expr → IsoTree.{u}
  | .setType =>
      .sort (unSetVal (evalElem θ.env₁ e)) (unSetVal (evalElem θ.env₂ e))
        (mkFunVal (unSetVal (evalElem θ.env₁ e)) (evalTransport θ e))
  | .sub τ _ =>
      if isClassShape τ then isoOfTerm θ e τ
      else .fixed (evalElem θ.env₁ e) (evalElem θ.env₂ e)
  | .sigma τ γ =>
      if isClassShape τ || isClassShape γ then
        .pair (isoOfTerm θ (.fst e) τ) (isoOfTerm θ (.snd e) γ)
      else .fixed (evalElem θ.env₁ e) (evalElem θ.env₂ e)
  | _ => .fixed (evalElem θ.env₁ e) (evalElem θ.env₂ e)

/-- On non-class types, `isoOfTerm` collapses to `.fixed`. -/
theorem isoOfTerm_of_not_isClassShape {θ : IsoEnv.{u}} {e σ : Expr}
    (hnc : isClassShape σ = false) :
    isoOfTerm θ e σ = .fixed (evalElem θ.env₁ e) (evalElem θ.env₂ e) := by
  cases σ <;> simp_all [isoOfTerm]

/-- `isoOfTerm` on `.setType`. -/
theorem isoOfTerm_setType (θ : IsoEnv.{u}) (e : Expr) :
    isoOfTerm θ e .setType =
      .sort (unSetVal (evalElem θ.env₁ e)) (unSetVal (evalElem θ.env₂ e))
        (mkFunVal (unSetVal (evalElem θ.env₁ e)) (evalTransport θ e)) := rfl

/-- `isoOfTerm` on a class-shaped `Σ` type splits into a pair of recursive trees. -/
theorem isoOfTerm_sigma_of_isClassShape {θ : IsoEnv.{u}} {e τ γ : Expr}
    (hc : (isClassShape τ || isClassShape γ) = true) :
    isoOfTerm θ e (.sigma τ γ) = .pair (isoOfTerm θ (.fst e) τ) (isoOfTerm θ (.snd e) γ) := by
  simp [isoOfTerm, hc]

/-- Following a class-type projection path `p` on `isoOfTerm θ e σ` tracks `applyProjPath p e`. -/
theorem followIsoTree_isoOfTerm : ∀ (p : List Bool) (θ : IsoEnv.{u}) (e σ τ : Expr),
    walkClassType p σ = some τ →
    followIsoTree p (isoOfTerm θ e σ) = isoOfTerm θ (applyProjPath p e) τ
  | [], θ, e, σ, τ, hw => by
      simp only [walkClassType, Option.some.injEq] at hw; subst hw; rfl
  | d :: p, θ, e, σ, τ, hw => by
      induction σ with
      | sub τ₁ _ ih =>
        simp only [walkClassType] at hw
        split_ifs at hw with hc
        simp only [isoOfTerm, hc, ↓reduceIte]
        exact ih hw
      | sigma τ₁ γ₁ _ _ =>
        cases d with
        | false =>
          simp only [walkClassType] at hw
          split_ifs at hw with hc
          simp only [isoOfTerm, hc, ↓reduceIte, followIsoTree, IsoTree.fst, applyProjPath]
          exact followIsoTree_isoOfTerm p θ (.fst e) τ₁ τ hw
        | true =>
          simp only [walkClassType] at hw
          split_ifs at hw with hc
          simp only [isoOfTerm, hc, ↓reduceIte, followIsoTree, IsoTree.snd, applyProjPath]
          exact followIsoTree_isoOfTerm p θ (.snd e) γ₁ τ hw
      | _ => cases d <;> cases hw

/-- When `stripSub τ = .setType`, `isoOfTerm θ e τ` is the sort node for `e`. -/
theorem isoOfTerm_eq_sort_of_stripSub {θ : IsoEnv.{u}} {e : Expr} :
    ∀ {τ : Expr}, stripSub τ = .setType →
    isoOfTerm θ e τ =
      .sort (unSetVal (evalElem θ.env₁ e)) (unSetVal (evalElem θ.env₂ e))
        (mkFunVal (unSetVal (evalElem θ.env₁ e)) (evalTransport θ e))
  | .setType, _ => rfl
  | .sub τ' _, h => by
      have hc : isClassShape τ' = true := by
        induction τ' with
        | setType => rfl
        | sub τ'' _ ih => exact ih h
        | _ => cases h
      simp only [isoOfTerm, hc, ↓reduceIte]
      exact isoOfTerm_eq_sort_of_stripSub h
  | .var _, h | .boolType, h | .boolLit _, h | .sigma _ _, h | .pair _ _, h | .fst _, h
  | .snd _, h | .pi _ _, h | .lam _ _, h | .app _ _, h | .eq _ _, h | .isoEq _ _ _, h
  | .forallE _ _, h | .existsE _ _, h | .notE _, h | .orE _ _, h | .andE _ _, h
  | .impE _ _, h | .iffE _ _, h | .theE _ _, h => by cases h

/-- Generalized value-projection recovery for `isoOfTerm` across arbitrary type environments. -/
theorem isoOfTerm_vals_gen {θ : IsoEnv.{u}} :
    ∀ {σ e : Expr} {ρ₁ ρ₂ : Env.{u}},
    bttMem (evalElem θ.env₁ e) (eval ρ₁ σ) →
    bttMem (evalElem θ.env₂ e) (eval ρ₂ σ) →
    (isoOfTerm θ e σ).val₁ = evalElem θ.env₁ e ∧
    (isoOfTerm θ e σ).val₂ = evalElem θ.env₂ e
  | .setType, e, _, _, h1, h2 => by
      rw [eval_setType, bttMem_semSett] at h1 h2
      obtain ⟨A₁, hA₁⟩ := h1; obtain ⟨A₂, hA₂⟩ := h2
      simp [isoOfTerm, hA₁, hA₂]
  | .sub τ φ, e, _, _, h1, h2 => by
      rw [eval_sub, bttMem_semSub] at h1 h2
      simp only [isoOfTerm]
      split_ifs
      · exact isoOfTerm_vals_gen h1.1 h2.1
      · exact ⟨rfl, rfl⟩
  | .sigma τ γ, e, ρ₁, ρ₂, h1, h2 => by
      rw [eval_sigma, bttMem_semSigma] at h1 h2
      obtain ⟨a₁, b₁, he₁, ha₁, hb₁⟩ := h1
      obtain ⟨a₂, b₂, he₂, ha₂, hb₂⟩ := h2
      simp only [isoOfTerm]
      split_ifs
      · have hf1 : evalElem θ.env₁ (.fst e) = a₁ := by
          simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
          exact (congrArg fstVal he₁).trans (fstVal_valPair a₁ b₁)
        have hf2 : evalElem θ.env₂ (.fst e) = a₂ := by
          simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
          exact (congrArg fstVal he₂).trans (fstVal_valPair a₂ b₂)
        have hs1 : evalElem θ.env₁ (.snd e) = b₁ := by
          simp only [evalElem_eq_toElem, eval_snd, SemVal.toElem_elem]
          exact (congrArg sndVal he₁).trans (sndVal_valPair a₁ b₁)
        have hs2 : evalElem θ.env₂ (.snd e) = b₂ := by
          simp only [evalElem_eq_toElem, eval_snd, SemVal.toElem_elem]
          exact (congrArg sndVal he₂).trans (sndVal_valPair a₂ b₂)
        obtain ⟨l1, l2⟩ := isoOfTerm_vals_gen (σ := τ) (e := .fst e)
          (hf1.symm ▸ ha₁) (hf2.symm ▸ ha₂)
        obtain ⟨r1, r2⟩ := isoOfTerm_vals_gen (σ := γ) (e := .snd e)
          (ρ₁ := Env.cons a₁ ρ₁) (ρ₂ := Env.cons a₂ ρ₂)
          (hs1.symm ▸ hb₁) (hs2.symm ▸ hb₂)
        simp [l1, l2, r1, r2, hf1, hf2, hs1, hs2, he₁, he₂]
      · exact ⟨rfl, rfl⟩
  | .var _, _, _, _, _, _ | .boolType, _, _, _, _, _ | .boolLit _, _, _, _, _, _
  | .pair _ _, _, _, _, _, _ | .fst _, _, _, _, _, _ | .snd _, _, _, _, _, _
  | .pi _ _, _, _, _, _, _ | .lam _ _, _, _, _, _, _ | .app _ _, _, _, _, _, _
  | .eq _ _, _, _, _, _, _ | .isoEq _ _ _, _, _, _, _, _ | .forallE _ _, _, _, _, _, _
  | .existsE _ _, _, _, _, _, _ | .notE _, _, _, _, _, _ | .orE _ _, _, _, _, _, _
  | .andE _ _, _, _, _, _, _ | .impE _ _, _, _, _, _, _ | .iffE _ _, _, _, _, _, _
  | .theE _ _, _, _, _, _, _ => ⟨rfl, rfl⟩

/-- Left and right projections of `isoOfTerm θ e σ` recover `evalElem θ.env₁ e` and
`evalElem θ.env₂ e`. -/
theorem isoOfTerm_vals {θ : IsoEnv.{u}} {σ e : Expr}
    (h1 : bttMem (evalElem θ.env₁ e) (eval θ.env₁ σ))
    (h2 : bttMem (evalElem θ.env₂ e) (eval θ.env₂ σ)) :
    (isoOfTerm θ e σ).val₁ = evalElem θ.env₁ e ∧
    (isoOfTerm θ e σ).val₂ = evalElem θ.env₂ e :=
  isoOfTerm_vals_gen h1 h2

/-- Inserts an `IsoTree` at de Bruijn cutoff `c`, shifting indices `≥ c` up by `1`. -/
@[expose] def isoEnvInsertAt (c : ℕ) (t : IsoTree.{u}) (θ : IsoEnv.{u}) : IsoEnv.{u} :=
  fun i ↦ if i < c then θ i else if i = c then t else θ (i - 1)

/-- Substitution replacing index `d` by `shift d 0 u` and decrementing indices `> d`. -/
@[expose] def substAt (d : ℕ) (u : Expr) : ℕ → Expr :=
  fun k ↦ if k < d then .var k else if k = d then shift d 0 u else .var (k - 1)

/-- Pointwise evaluation of `isoEnvInsertAt`. -/
theorem isoEnvInsertAt_at (c : ℕ) (t : IsoTree.{u}) (θ : IsoEnv.{u}) (i : ℕ) :
    isoEnvInsertAt c t θ i = if i < c then θ i else if i = c then t else θ (i - 1) := rfl

/-- Pointwise evaluation of `substAt`. -/
theorem substAt_at (d : ℕ) (u : Expr) (k : ℕ) :
    substAt d u k = if k < d then .var k else if k = d then shift d 0 u else .var (k - 1) := rfl

/-- `isoEnvInsertAt 0` is `IsoEnv.cons`. -/
theorem isoEnvInsertAt_zero (t : IsoTree.{u}) (θ : IsoEnv.{u}) :
    isoEnvInsertAt 0 t θ = IsoEnv.cons t θ := by
  funext i; cases i <;> simp [isoEnvInsertAt]

/-- Commutation of `IsoEnv.cons` and `isoEnvInsertAt`. -/
theorem cons_isoEnvInsertAt (a t : IsoTree.{u}) (c : ℕ) (θ : IsoEnv.{u}) :
    IsoEnv.cons a (isoEnvInsertAt c t θ) = isoEnvInsertAt (c + 1) t (IsoEnv.cons a θ) := by
  funext i
  cases i with
  | zero => simp [isoEnvInsertAt]
  | succ i =>
    by_cases h1 : i < c
    · simp [isoEnvInsertAt, h1]
    · by_cases h2 : i = c
      · subst h2; simp [isoEnvInsertAt]
      · cases i with
        | zero => omega
        | succ j => simp [isoEnvInsertAt, h1, h2]

/-- Left environment of `isoEnvInsertAt`. -/
theorem isoEnvInsertAt_env₁ (c : ℕ) (t : IsoTree.{u}) (θ : IsoEnv.{u}) :
    (isoEnvInsertAt c t θ).env₁ = Env.insertAt c t.val₁ θ.env₁ := by
  funext i; simp only [IsoEnv.env₁_at, isoEnvInsertAt, Env.insertAt_at]; split_ifs <;> rfl

/-- Right environment of `isoEnvInsertAt`. -/
theorem isoEnvInsertAt_env₂ (c : ℕ) (t : IsoTree.{u}) (θ : IsoEnv.{u}) :
    (isoEnvInsertAt c t θ).env₂ = Env.insertAt c t.val₂ θ.env₂ := by
  funext i; simp only [IsoEnv.env₂_at, isoEnvInsertAt, Env.insertAt_at]; split_ifs <;> rfl

/-- Shifting by `1` after shifting by `d` at the same cutoff adds the shift amounts. -/
theorem shift_one_shift (d c : ℕ) : ∀ e : Expr, shift 1 c (shift d c e) = shift (d + 1) c e
  | .var i => by
      by_cases h : c ≤ i
      · have h' : c ≤ i + d := by omega
        simp [h, h', Nat.add_assoc]
      · simp [h]
  | .setType | .boolType | .boolLit _ => rfl
  | .sigma a b | .pi a b | .lam a b | .sub a b | .forallE a b | .existsE a b | .theE a b => by
      simp [shift_one_shift d c a, shift_one_shift d (c + 1) b]
  | .pair a b | .app a b | .eq a b | .orE a b | .andE a b | .impE a b | .iffE a b => by
      simp [shift_one_shift d c a, shift_one_shift d c b]
  | .fst e | .snd e | .notE e => by simp [shift_one_shift d c e]
  | .isoEq a b g => by
      simp [shift_one_shift d c a, shift_one_shift d c b, shift_one_shift d c g]

/-- Lifting `substAt d u` yields `substAt (d + 1) u`. -/
theorem liftSub_substAt (d : ℕ) (u : Expr) : liftSub (substAt d u) = substAt (d + 1) u := by
  funext k
  cases k with
  | zero => simp [substAt]
  | succ k =>
    simp only [liftSub_succ, substAt]
    by_cases h1 : k < d
    · simp [h1]
    · by_cases h2 : k = d
      · subst h2; simp [shift_one_shift]
      · cases k with
        | zero => omega
        | succ j => simp [h1, h2]

/-- `psubst (substAt 0 u) e = subst0 u e`. -/
theorem psubst_substAt_zero (u e : Expr) : psubst (substAt 0 u) e = subst0 u e := by
  rw [subst0_eq_psubst]
  congr 1; funext k; cases k <;> simp [substAt]

/-- `projHead` of a parallel substitution factors through `projHead`. -/
theorem projHead_psubst (σ : ℕ → Expr) (e : Expr) :
    projHead (psubst σ e) = projHead (psubst σ (projHead e)) := by
  have aux : ∀ n e, exprSize e ≤ n → projHead (psubst σ e) = projHead (psubst σ (projHead e)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro e hsz
      cases e with
      | sub t φ =>
        simp only [projHead_sub, psubst_sub]
        simp at hsz
        exact ih (exprSize t) (by omega) t le_rfl
      | fst a =>
        simp at hsz
        have iha := ih (exprSize a) (by omega) a le_rfl
        simp only [psubst_fst]
        rw [projHead_fst (psubst σ a), projHead_fst a]
        cases hpa : projHead a with
        | pair x y =>
          have hszp := exprSize_projHead_le a
          rw [hpa] at hszp iha
          simp only [psubst_pair, projHead_pair] at iha
          rw [iha]
          dsimp only
          simp at hszp
          exact ih (exprSize x) (by omega) x le_rfl
        | _ =>
          rw [hpa] at iha
          dsimp only
          rw [psubst_fst, projHead_fst, iha]
      | snd a =>
        simp at hsz
        have iha := ih (exprSize a) (by omega) a le_rfl
        simp only [psubst_snd]
        rw [projHead_snd (psubst σ a), projHead_snd a]
        cases hpa : projHead a with
        | pair x y =>
          have hszp := exprSize_projHead_le a
          rw [hpa] at hszp iha
          simp only [psubst_pair, projHead_pair] at iha
          rw [iha]
          dsimp only
          simp at hszp
          exact ih (exprSize y) (by omega) y le_rfl
        | _ =>
          rw [hpa] at iha
          dsimp only
          rw [psubst_snd, projHead_snd, iha]
      | var _ | setType | boolType | boolLit _ | sigma _ _ | pair _ _ | pi _ _ | lam _ _
      | app _ _ | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _ | notE _ | orE _ _
      | andE _ _ | impE _ _ | iffE _ _ | theE _ _ => rfl
  exact aux (exprSize e) e le_rfl

/-- Multi-step shifting invariance of `evalTransport`. -/
theorem evalTransport_shift_add : ∀ (d : ℕ) {θ' θ : IsoEnv.{u}} (s : Expr) (y : ZFSet.{u}),
    (∀ k, θ' (d + k) = θ k) → evalTransport θ' (shift d 0 s) y = evalTransport θ s y
  | 0, θ', θ, s, y, h => by
      have heq : θ' = θ := funext fun k ↦ by simpa using h k
      rw [heq, shift_zero]
  | d + 1, θ', θ, s, y, h => by
      have hcons : θ' = IsoEnv.cons (θ' 0) (fun k ↦ θ' (k + 1)) := by
        funext k; cases k <;> rfl
      rw [← shift_one_shift d 0 s, hcons, evalTransport_shift_one]
      exact evalTransport_shift_add d s y fun k ↦ by
        have := h k; rwa [Nat.succ_add] at this

/-- Substitution commutation for `evalTransport` under `substAt d u` on a `SetShape` set. -/
theorem evalTransport_substAt {θ : IsoEnv.{u}} {u σ : Expr}
    {P : Ctx → Expr → Prop}
    (hPclosed : ∀ Γ' s' v w, P Γ' s' → (projHead s' = .sigma v w ∨ projHead s' = .pi v w) →
      P Γ' v ∧ P (.decl v :: Γ') w)
    (ht₁ : (isoOfTerm θ u σ).val₁ = evalElem θ.env₁ u)
    (ht₂ : (isoOfTerm θ u σ).val₂ = evalElem θ.env₂ u) :
    ∀ {Γ_ext : Ctx} {s : Expr},
    SetShape.{u} Γ_ext s → GoodSet.{u} Γ_ext s → CtxParam.{u} Γ_ext → P Γ_ext s →
    ∀ {d : ℕ} {θ' : IsoEnv.{u}} {y : ZFSet.{u}},
    (∀ k, θ' (d + k) = θ k) →
    CtxIso Γ_ext (isoEnvInsertAt d (isoOfTerm θ u σ) θ') →
    (∀ p, IsSortPath Γ_ext d p → ∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType) →
    (∀ (Γ' : Ctx) (k : ℕ) (sub : Expr) (ρ' : Env.{u}),
      P Γ' sub → Sat Γ' (Env.insertAt k (evalElem θ.env₁ u) ρ') →
      (∀ p, IsSortPath Γ' k p → ∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType) →
      (∀ j, ρ' (k + j) = θ.env₁ j) →
      eval ρ' (psubst (substAt k u) sub) = eval (Env.insertAt k (evalElem θ.env₁ u) ρ') sub) →
    (∀ (Γ' : Ctx) (k : ℕ) (sub : Expr) (ρ' : Env.{u}),
      P Γ' sub → Sat Γ' (Env.insertAt k (evalElem θ.env₂ u) ρ') →
      (∀ p, IsSortPath Γ' k p → ∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType) →
      (∀ j, ρ' (k + j) = θ.env₂ j) →
      eval ρ' (psubst (substAt k u) sub) = eval (Env.insertAt k (evalElem θ.env₂ u) ρ') sub) →
    bttMem y (eval (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₁ s) →
    evalTransport θ' (psubst (substAt d u) s) y =
      evalTransport (isoEnvInsertAt d (isoOfTerm θ u σ) θ') s y := by
  intro Γ_ext s sh
  induction sh with
  | @boolType Γ_ext s hph =>
    intro _ _ _ d θ' y _ _ _ _ _ _
    have hph' : projHead (psubst (substAt d u) s) = .boolType := by
      rw [projHead_psubst, hph]; rfl
    rw [evalTransport_boolType θ' hph', evalTransport_boolType _ hph]
  | @sortPath Γ_ext s i p hph hp =>
    intro gs _ _ d θ' y hTail hIsoD hSortD _ _ hy
    have hne := applyProjPath_var_ne_forms p i
    have hnot : applyProjPath p (.var i) ≠ .boolType ∧ applyProjPath p (.var i) ≠ .setType ∧
        (∀ v w, applyProjPath p (.var i) ≠ .sigma v w) ∧
        (∀ v w, applyProjPath p (.var i) ≠ .pi v w) :=
      ⟨hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2⟩
    by_cases hlt : i < d
    · have hph' : projHead (psubst (substAt d u) s) = applyProjPath p (.var i) := by
        rw [projHead_psubst, hph, psubst_applyProjPath]
        simp [substAt, hlt, ↓reduceIte, projHead_applyProjPath_var]
      obtain ⟨A₁, A₂, f, htree, _, _, _⟩ := ctxIso_sort_of_isSortPath hIsoD hp
      have htree' : isoProj θ' (applyProjPath p (.var i)) = .sort A₁ A₂ f := by
        rw [isoProj_applyProjPath, isoProj_var] at htree ⊢
        simpa [isoEnvInsertAt, hlt] using htree
      rw [evalTransport_sort θ' hph' hnot htree', evalTransport_sort _ hph hnot htree]
    · by_cases heq : i = d
      · subst heq
        obtain ⟨τ, hwalk, hstrip⟩ := hSortD p hp
        have hph' : projHead (psubst (substAt i u) s) =
            projHead (shift i 0 (applyProjPath p u)) := by
          rw [projHead_psubst, hph, psubst_applyProjPath, shift_applyProjPath]
          simp [substAt]
        rw [evalTransport_eq_of_projHead_eq θ' hph' y, evalTransport_shift_add i _ y hTail]
        have htree : isoProj (isoEnvInsertAt i (isoOfTerm θ u σ) θ') (applyProjPath p (.var i)) =
            .sort (unSetVal (evalElem θ.env₁ (applyProjPath p u)))
              (unSetVal (evalElem θ.env₂ (applyProjPath p u)))
              (mkFunVal (unSetVal (evalElem θ.env₁ (applyProjPath p u)))
                (evalTransport θ (applyProjPath p u))) := by
          rw [isoProj_applyProjPath, isoProj_var]
          simp only [isoEnvInsertAt, lt_irrefl, ↓reduceIte]
          rw [followIsoTree_isoOfTerm p θ u σ τ hwalk, isoOfTerm_eq_sort_of_stripSub hstrip]
        rw [evalTransport_sort _ hph hnot htree]
        have hyu : y ∈ unSetVal (evalElem (isoEnvInsertAt i (isoOfTerm θ u σ) θ').env₁
            (applyProjPath p (.var i))) :=
          hph ▸ mem_unSetVal_projHead _ s
            ((bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hIsoD).1) y).mp hy)
        have heval_eq : evalElem (isoEnvInsertAt i (isoOfTerm θ u σ) θ').env₁
            (applyProjPath p (.var i)) = evalElem θ.env₁ (applyProjPath p u) := by
          rw [evalElem_applyProjPath, evalElem_applyProjPath]
          simp only [evalElem_var, IsoEnv.env₁_at, isoEnvInsertAt, lt_irrefl, ↓reduceIte, ht₁]
        rw [heval_eq] at hyu
        exact (appVal_mkFunVal hyu).symm
      · have hne' := applyProjPath_var_ne_forms p (i - 1)
        have hnot' : applyProjPath p (.var (i - 1)) ≠ .boolType ∧
            applyProjPath p (.var (i - 1)) ≠ .setType ∧
            (∀ v w, applyProjPath p (.var (i - 1)) ≠ .sigma v w) ∧
            (∀ v w, applyProjPath p (.var (i - 1)) ≠ .pi v w) :=
          ⟨hne'.1, hne'.2.1, hne'.2.2.2.1, hne'.2.2.2.2⟩
        have hph' : projHead (psubst (substAt d u) s) = applyProjPath p (.var (i - 1)) := by
          rw [projHead_psubst, hph, psubst_applyProjPath]
          simp [substAt, hlt, heq, ↓reduceIte, projHead_applyProjPath_var]
        obtain ⟨A₁, A₂, f, htree, _, _, _⟩ := ctxIso_sort_of_isSortPath hIsoD hp
        have htree' : isoProj θ' (applyProjPath p (.var (i - 1))) = .sort A₁ A₂ f := by
          rw [isoProj_applyProjPath, isoProj_var] at htree ⊢
          simpa [isoEnvInsertAt, hlt, heq] using htree
        rw [evalTransport_sort θ' hph' hnot' htree', evalTransport_sort _ hph hnot htree]
  | @sigma Γ_ext s v w hph hnv hnw gv gw sv sw hlv hlw ihv ihw =>
    intro gs hParam hPs d θ' y hTail hIsoD hSortD hEval₁ hEval₂ hy
    obtain ⟨hPv, hPw⟩ := hPclosed Γ_ext s v w hPs (Or.inl hph)
    have hph' : projHead (psubst (substAt d u) s) =
        .sigma (psubst (substAt d u) v) (psubst (substAt (d + 1) u) w) := by
      rw [projHead_psubst, hph]; simp [liftSub_substAt]
    have hgs := goodSet_sigma gv gw hnv hnw
    have hym : bttMem y (eval (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₁ (.sigma v w)) :=
      (bttMem_iff_mem_unSetVal (hgs.isSet _ (ctxIso_sat hIsoD).1) y).mpr
        (hph ▸ mem_unSetVal_projHead _ s
          ((bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hIsoD).1) y).mp hy))
    rw [eval_sigma, bttMem_semSigma] at hym
    obtain ⟨a, b, rfl, ha, hb⟩ := hym
    have hfst : evalTransport θ' (psubst (substAt d u) v) a =
        evalTransport (isoEnvInsertAt d (isoOfTerm θ u σ) θ') v a :=
      ihv gv hParam hPv hTail hIsoD hSortD hEval₁ hEval₂ ha
    set a' := evalTransport (isoEnvInsertAt d (isoOfTerm θ u σ) θ') v a
    have hIsoD' : CtxIso (.decl v :: Γ_ext)
        (isoEnvInsertAt (d + 1) (isoOfTerm θ u σ) (IsoEnv.cons (.fixed a a') θ')) := by
      rw [← cons_isoEnvInsertAt]
      exact ctxIso_cons hIsoD ((typeIso_of_not_isClassShape hnv).mpr
        ⟨a, a', rfl, ha, gv.mapMem _ hIsoD a ha, rfl⟩)
    have hTail' : ∀ k, IsoEnv.cons (.fixed a a') θ' (d + 1 + k) = θ k := fun k ↦ by
      have : d + 1 + k = (d + k) + 1 := by omega
      rw [this, IsoEnv.cons_succ]; exact hTail k
    have hSortD' : ∀ p, IsSortPath (.decl v :: Γ_ext) (d + 1) p →
        ∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType :=
      fun p hp ↦ hSortD p (isSortPath_of_decl_succ hp)
    have hb' : bttMem b (eval (isoEnvInsertAt (d + 1) (isoOfTerm θ u σ)
        (IsoEnv.cons (.fixed a a') θ')).env₁ w) := by
      rw [← cons_isoEnvInsertAt]; simpa using hb
    have hsnd : evalTransport (IsoEnv.cons (.fixed a a') θ') (psubst (substAt (d + 1) u) w) b =
        evalTransport (isoEnvInsertAt (d + 1) (isoOfTerm θ u σ)
          (IsoEnv.cons (.fixed a a') θ')) w b :=
      ihw gw (ctxParam_decl_set hParam gv hnv) hPw hTail' hIsoD' hSortD' hEval₁ hEval₂ hb'
    rw [evalTransport_sigma θ' hph', evalTransport_sigma _ hph,
      fstVal_valPair, sndVal_valPair, hfst]
    rw [← cons_isoEnvInsertAt] at hsnd
    exact congrArg (valPair a') hsnd
  | @pi Γ_ext s v w hph hnv gv gw sv sw hlv hlw ihv ihw =>
    intro gs hParam hPs d θ' y hTail hIsoD hSortD hEval₁ hEval₂ hy
    obtain ⟨hPv, hPw⟩ := hPclosed Γ_ext s v w hPs (Or.inr hph)
    have hph' : projHead (psubst (substAt d u) s) =
        .pi (psubst (substAt d u) v) (psubst (substAt (d + 1) u) w) := by
      rw [projHead_psubst, hph]; simp [liftSub_substAt]
    have hgs := goodSet_pi gv gw hnv hParam.symm
    have hym : bttMem y (eval (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₁ (.pi v w)) :=
      (bttMem_iff_mem_unSetVal (hgs.isSet _ (ctxIso_sat hIsoD).1) y).mpr
        (hph ▸ mem_unSetVal_projHead _ s
          ((bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hIsoD).1) y).mp hy))
    rw [eval_pi, bttMem_valSet] at hym
    have hSat₁ : Sat Γ_ext (Env.insertAt d (evalElem θ.env₁ u) θ'.env₁) := by
      have h := (ctxIso_sat hIsoD).1; rwa [isoEnvInsertAt_env₁, ht₁] at h
    have hSat₂ : Sat Γ_ext (Env.insertAt d (evalElem θ.env₂ u) θ'.env₂) := by
      have h := (ctxIso_sat hIsoD).2; rwa [isoEnvInsertAt_env₂, ht₂] at h
    have hv1 : evalElem θ'.env₁ (psubst (substAt d u) v) =
        evalElem (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₁ v := by
      rw [evalElem_eq_toElem, evalElem_eq_toElem]
      rw [hEval₁ Γ_ext d v θ'.env₁ hPv hSat₁ hSortD (fun j ↦ by simp [IsoEnv.env₁_at, hTail j]),
        isoEnvInsertAt_env₁, ht₁]
    have hv2 : evalElem θ'.env₂ (psubst (substAt d u) v) =
        evalElem (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₂ v := by
      rw [evalElem_eq_toElem, evalElem_eq_toElem]
      rw [hEval₂ Γ_ext d v θ'.env₂ hPv hSat₂ hSortD (fun j ↦ by simp [IsoEnv.env₂_at, hTail j]),
        isoEnvInsertAt_env₂, ht₂]
    have hdom_eq : ∀ a ∈ unSetVal (evalElem (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₁ v),
        evalTransport θ' (psubst (substAt d u) v) a =
          evalTransport (isoEnvInsertAt d (isoOfTerm θ u σ) θ') v a := by
      intro a ha
      have ham : bttMem a (eval (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₁ v) :=
        (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).1) a).mpr ha
      exact ihv gv hParam hPv hTail hIsoD hSortD hEval₁ hEval₂ ham
    rw [evalTransport_pi θ' hph', evalTransport_pi _ hph, hv1, hv2]
    apply mkFunVal_congr
    intro z' hz'
    have hIsoDS := hParam.symm _ hIsoD
    have hz'm : bttMem z' (eval (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₂ v) :=
      (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).2) z').mpr hz'
    have ham : bttMem (evalTransport (isoEnvInsertAt d (isoOfTerm θ u σ) θ').symm v z')
        (eval (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₁ v) := by
      have := gv.mapMem _ hIsoDS z' (by simpa using hz'm); simpa using this
    have ha : evalTransport (isoEnvInsertAt d (isoOfTerm θ u σ) θ').symm v z' ∈
        unSetVal (evalElem (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₁ v) :=
      (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).1) _).mp ham
    set a := evalTransport (isoEnvInsertAt d (isoOfTerm θ u σ) θ').symm v z'
    have htr_z' : evalTransport (isoEnvInsertAt d (isoOfTerm θ u σ) θ') v a = z' :=
      gv.symmRight _ hIsoD hIsoDS z' hz'm
    have hinv₁ : invOnSet (unSetVal (evalElem (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₁ v))
        (evalTransport θ' (psubst (substAt d u) v)) z' = a := by
      rw [← htr_z', ← hdom_eq a ha]
      refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
      rw [hdom_eq x hx, hdom_eq y hy] at hxy
      have hxm := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).1) x).mpr hx
      have hym := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).1) y).mpr hy
      rw [← gv.symmLeft _ hIsoD hIsoDS x hxm, ← gv.symmLeft _ hIsoD hIsoDS y hym, hxy]
    have hinv₂ : invOnSet (unSetVal (evalElem (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₁ v))
        (evalTransport (isoEnvInsertAt d (isoOfTerm θ u σ) θ') v) z' = a := by
      rw [← htr_z']
      refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
      have hxm := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).1) x).mpr hx
      have hym := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).1) y).mpr hy
      rw [← gv.symmLeft _ hIsoD hIsoDS x hxm, ← gv.symmLeft _ hIsoD hIsoDS y hym, hxy]
    dsimp only
    rw [hinv₁, hinv₂]
    have hIsoD' : CtxIso (.decl v :: Γ_ext)
        (isoEnvInsertAt (d + 1) (isoOfTerm θ u σ) (IsoEnv.cons (.fixed a z') θ')) := by
      rw [← cons_isoEnvInsertAt]
      have hc := ctxIso_cons hIsoD ((typeIso_of_not_isClassShape hnv).mpr
        ⟨a, evalTransport (isoEnvInsertAt d (isoOfTerm θ u σ) θ') v a, rfl, ham,
          gv.mapMem _ hIsoD a ham, rfl⟩)
      rwa [htr_z'] at hc
    have hTail' : ∀ k, IsoEnv.cons (.fixed a z') θ' (d + 1 + k) = θ k := fun k ↦ by
      have : d + 1 + k = (d + k) + 1 := by omega
      rw [this, IsoEnv.cons_succ]; exact hTail k
    have hSortD' : ∀ p, IsSortPath (.decl v :: Γ_ext) (d + 1) p →
        ∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType :=
      fun p hp ↦ hSortD p (isSortPath_of_decl_succ hp)
    have hfa : appVal y a ∈
        unSetVal (evalElem (Env.cons a (isoEnvInsertAt d (isoOfTerm θ u σ) θ').env₁) w) :=
      appVal_mem_of_mem_semPiSet hym ha
    have hfam : bttMem (appVal y a)
        (eval (isoEnvInsertAt (d + 1) (isoOfTerm θ u σ)
          (IsoEnv.cons (.fixed a z') θ')).env₁ w) := by
      rw [← cons_isoEnvInsertAt]
      simpa using (bttMem_iff_mem_unSetVal
        (gw.isSet _ (sat_cons_decl.mpr ⟨(ctxIso_sat hIsoD).1, ham⟩)) _).mpr hfa
    have hres := ihw gw (ctxParam_decl_set hParam gv hnv) hPw hTail' hIsoD' hSortD'
      hEval₁ hEval₂ hfam
    rwa [← cons_isoEnvInsertAt] at hres
  | emptyCtx h => intro _ _ _ _ _ _ _ hIsoD _ _ _ _; exact False.elim (h _ (ctxIso_sat hIsoD).1)

/-- Top-level `subst0` commutation for `evalTransport` on a `SetShape` set in `.decl σ :: Γ`. -/
theorem evalTransport_subst0 {Γ : Ctx} {σ u s : Expr} {θ : IsoEnv.{u}} {y : ZFSet.{u}}
    {P : Ctx → Expr → Prop}
    (hPclosed : ∀ Γ' s' v w, P Γ' s' → (projHead s' = .sigma v w ∨ projHead s' = .pi v w) →
      P Γ' v ∧ P (.decl v :: Γ') w)
    (ht₁ : (isoOfTerm θ u σ).val₁ = evalElem θ.env₁ u)
    (ht₂ : (isoOfTerm θ u σ).val₂ = evalElem θ.env₂ u)
    (sh : SetShape.{u} (.decl σ :: Γ) s) (gs : GoodSet.{u} (.decl σ :: Γ) s)
    (hParam : CtxParam.{u} (.decl σ :: Γ)) (hPs : P (.decl σ :: Γ) s)
    (hIso : CtxIso (.decl σ :: Γ) (IsoEnv.cons (isoOfTerm θ u σ) θ))
    (hEval₁ : ∀ (Γ' : Ctx) (k : ℕ) (sub : Expr) (ρ' : Env.{u}),
      P Γ' sub → Sat Γ' (Env.insertAt k (evalElem θ.env₁ u) ρ') →
      (∀ p, IsSortPath Γ' k p → ∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType) →
      (∀ j, ρ' (k + j) = θ.env₁ j) →
      eval ρ' (psubst (substAt k u) sub) = eval (Env.insertAt k (evalElem θ.env₁ u) ρ') sub)
    (hEval₂ : ∀ (Γ' : Ctx) (k : ℕ) (sub : Expr) (ρ' : Env.{u}),
      P Γ' sub → Sat Γ' (Env.insertAt k (evalElem θ.env₂ u) ρ') →
      (∀ p, IsSortPath Γ' k p → ∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType) →
      (∀ j, ρ' (k + j) = θ.env₂ j) →
      eval ρ' (psubst (substAt k u) sub) = eval (Env.insertAt k (evalElem θ.env₂ u) ρ') sub)
    (hy : bttMem y (eval (IsoEnv.cons (isoOfTerm θ u σ) θ).env₁ s)) :
    evalTransport θ (subst0 u s) y = evalTransport (IsoEnv.cons (isoOfTerm θ u σ) θ) s y := by
  rw [← psubst_substAt_zero, ← isoEnvInsertAt_zero]
  refine evalTransport_substAt hPclosed ht₁ ht₂ sh gs hParam hPs (fun k ↦ by simp)
    (by rwa [isoEnvInsertAt_zero]) ?_ hEval₁ hEval₂ (by rwa [isoEnvInsertAt_zero])
  intro p hp
  obtain ⟨σ', τ', hl, hw, hst⟩ := hp
  simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
  rw [walkClassType_shift] at hw
  cases hw₀ : walkClassType p σ with
  | none => rw [hw₀] at hw; cases hw
  | some τ₀ =>
    rw [hw₀, Option.map_some, Option.some.injEq] at hw; subst hw
    rw [stripSub_shift] at hst
    have hst₀ : stripSub τ₀ = .setType := by
      cases h : stripSub τ₀ with
      | setType => rfl
      | _ => rw [h] at hst; cases hst
    exact ⟨τ₀, rfl, hst₀⟩

end IsoOfTermAndSubst

end

end Papers.arxiv_2104_08958
