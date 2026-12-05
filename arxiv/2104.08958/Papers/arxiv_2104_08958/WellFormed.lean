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

public import Papers.arxiv_2104_08958.Semantics

/-!
# Minimum Well-Formedness and Semantic Judgments for BTT

Least-fixed-point semantic well-formedness (`WfAt`, `WfStep`, `Wf`), context/expression typing
judgments (`WfCtx`, `WfExpr`, `HasType`, `IsClass`, `IsType`, `Valid`), and the `Point` judgment
(`IsPoint`) for Bourbaki Type Theory (`arXiv:2104.08958`, Sections 3.1, 3.2, and 3.7).

## Main definitions

- `WfGoal`, `HasTypeFrom`, `IsClassFrom`, `IsTypeFrom`, `WfStep`, `WfAt`, `Wf`
- `WfCtx`, `WfExpr`, `HasType`, `IsClass`, `IsType`, `Valid`, `IsPoint`

## Main results

- `wf_least_fixed_point`: minimality principle for induction on well-formedness.
- `wf_iff_wfStep`: fixed-point characterization `Wf g ↔ WfStep Wf g`.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1, 3.2, and 3.7.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section MinimumWellFormedness

/-- Well-formedness judgment targets: either a context or an expression in a context. -/
inductive WfGoal : Type where
  /-- Well-formed context `Γ`. -/
  | ctx (Γ : Ctx) : WfGoal
  /-- Well-formed expression `e` under context `Γ`. -/
  | expr (Γ : Ctx) (e : Expr) : WfGoal
  deriving DecidableEq, Repr

/-- Stage-`k` semantic typing predicate (`Γ ⊨_k e : σ`) used inside the least fixed point
(`main.tex:459-461, 523-531`). -/
@[expose] def HasTypeFrom (W : WfGoal → Prop) (Γ : Ctx) (e σ : Expr) : Prop :=
  W (.ctx Γ) ∧ W (.expr Γ e) ∧ W (.expr Γ σ) ∧
    ∀ ρ : Env.{u}, Sat Γ ρ → bttMem (evalElem ρ e) (eval ρ σ)

/-- Stage-`k` class-expression predicate (`Γ ⊨_k σ : Class`). -/
@[expose] def IsClassFrom (W : WfGoal → Prop) (Γ : Ctx) (σ : Expr) : Prop :=
  W (.ctx Γ) ∧ W (.expr Γ σ) ∧ isClassShape σ = true

/-- Stage-`k` type predicate (`Γ ⊨_k σ : U_i`, i.e., either a set or a class). -/
@[expose] def IsTypeFrom (W : WfGoal → Prop) (Γ : Ctx) (σ : Expr) : Prop :=
  HasTypeFrom.{u} W Γ σ .setType ∨ IsClassFrom W Γ σ

/-- One-step closure operator for BTT's minimum well-formedness rules
(`main.tex:394-468, 523-531`). -/
@[expose] def WfStep (W : WfGoal → Prop) : WfGoal → Prop
  | .ctx [] => True
  | .ctx (.decl σ :: Γ) => IsTypeFrom.{u} W Γ σ
  | .ctx (.assume φ :: Γ) => HasTypeFrom.{u} W Γ φ .boolType
  | .expr Γ (.var i) => W (.ctx Γ) ∧ (lookupVar Γ i).isSome = true
  | .expr Γ .setType => W (.ctx Γ)
  | .expr Γ .boolType => W (.ctx Γ)
  | .expr Γ (.boolLit _) => W (.ctx Γ)
  | .expr Γ (.sigma σ τ) => IsTypeFrom.{u} W Γ σ ∧ IsTypeFrom.{u} W (.decl σ :: Γ) τ
  | .expr Γ (.pair u w) =>
      ∃ σ τ, IsTypeFrom.{u} W Γ σ ∧ IsTypeFrom.{u} W (.decl σ :: Γ) τ ∧
        HasTypeFrom.{u} W Γ u σ ∧ HasTypeFrom.{u} W Γ w (subst0 u τ)
  | .expr Γ (.fst e) =>
      ∃ σ τ, IsTypeFrom.{u} W Γ σ ∧ IsTypeFrom.{u} W (.decl σ :: Γ) τ ∧
        HasTypeFrom.{u} W Γ e (.sigma σ τ)
  | .expr Γ (.snd e) =>
      ∃ σ τ, IsTypeFrom.{u} W Γ σ ∧ IsTypeFrom.{u} W (.decl σ :: Γ) τ ∧
        HasTypeFrom.{u} W Γ e (.sigma σ τ)
  | .expr Γ (.pi s u) =>
      HasTypeFrom.{u} W Γ s .setType ∧ HasTypeFrom.{u} W (.decl s :: Γ) u .setType
  | .expr Γ (.lam s e) =>
      ∃ u, HasTypeFrom.{u} W Γ s .setType ∧ HasTypeFrom.{u} W (.decl s :: Γ) u .setType ∧
        HasTypeFrom.{u} W (.decl s :: Γ) e u
  | .expr Γ (.app f e) =>
      ∃ s u, HasTypeFrom.{u} W Γ s .setType ∧ HasTypeFrom.{u} W (.decl s :: Γ) u .setType ∧
        HasTypeFrom.{u} W Γ f (.pi s u) ∧ HasTypeFrom.{u} W Γ e s
  | .expr Γ (.sub σ φ) =>
      IsTypeFrom.{u} W Γ σ ∧ HasTypeFrom.{u} W (.decl σ :: Γ) φ .boolType
  | .expr Γ (.eq u w) =>
      ∃ s, HasTypeFrom.{u} W Γ s .setType ∧ HasTypeFrom.{u} W Γ u s ∧ HasTypeFrom.{u} W Γ w s
  | .expr Γ (.isoEq σ n m) =>
      IsClassFrom W Γ σ ∧ HasTypeFrom.{u} W Γ n σ ∧ HasTypeFrom.{u} W Γ m σ
  | .expr Γ (.forallE σ φ) =>
      IsTypeFrom.{u} W Γ σ ∧ HasTypeFrom.{u} W (.decl σ :: Γ) φ .boolType
  | .expr Γ (.existsE σ φ) =>
      IsTypeFrom.{u} W Γ σ ∧ HasTypeFrom.{u} W (.decl σ :: Γ) φ .boolType
  | .expr Γ (.notE φ) => HasTypeFrom.{u} W Γ φ .boolType
  | .expr Γ (.orE φ ψ) => HasTypeFrom.{u} W Γ φ .boolType ∧ HasTypeFrom.{u} W Γ ψ .boolType
  | .expr Γ (.andE φ ψ) => HasTypeFrom.{u} W Γ φ .boolType ∧ HasTypeFrom.{u} W Γ ψ .boolType
  | .expr Γ (.impE φ ψ) => HasTypeFrom.{u} W Γ φ .boolType ∧ HasTypeFrom.{u} W Γ ψ .boolType
  | .expr Γ (.iffE φ ψ) => HasTypeFrom.{u} W Γ φ .boolType ∧ HasTypeFrom.{u} W Γ ψ .boolType
  | .expr Γ (.theE s φ) =>
      HasTypeFrom.{u} W Γ s .setType ∧ HasTypeFrom.{u} W (.decl s :: Γ) φ .boolType ∧
        ∀ ρ : Env.{u}, Sat Γ ρ →
          ∃! a, bttMem a (eval ρ s) ∧ eval (Env.cons a ρ) φ = .elem (valBool true)

/-- Monotonicity of `HasTypeFrom`. -/
theorem hasTypeFrom_mono {W₁ W₂ : WfGoal → Prop} (h : ∀ g, W₁ g → W₂ g) {Γ e σ} :
    HasTypeFrom.{u} W₁ Γ e σ → HasTypeFrom.{u} W₂ Γ e σ :=
  fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h _ h1, h _ h2, h _ h3, h4⟩

/-- Monotonicity of `IsClassFrom`. -/
theorem isClassFrom_mono {W₁ W₂ : WfGoal → Prop} (h : ∀ g, W₁ g → W₂ g) {Γ σ} :
    IsClassFrom W₁ Γ σ → IsClassFrom W₂ Γ σ :=
  fun ⟨h1, h2, h3⟩ ↦ ⟨h _ h1, h _ h2, h3⟩

/-- Monotonicity of `IsTypeFrom`. -/
theorem isTypeFrom_mono {W₁ W₂ : WfGoal → Prop} (h : ∀ g, W₁ g → W₂ g) {Γ σ} :
    IsTypeFrom.{u} W₁ Γ σ → IsTypeFrom.{u} W₂ Γ σ :=
  Or.imp (hasTypeFrom_mono h) (isClassFrom_mono h)

/-- Monotonicity of `WfStep`. -/
theorem wfStep_mono {W₁ W₂ : WfGoal → Prop} (h : ∀ g, W₁ g → W₂ g) :
    ∀ g, WfStep.{u} W₁ g → WfStep.{u} W₂ g
  | .ctx [], _ => trivial
  | .ctx (.decl _ :: _), h1 => isTypeFrom_mono h h1
  | .ctx (.assume _ :: _), h1 => hasTypeFrom_mono h h1
  | .expr _ (.var _), ⟨h1, h2⟩ => ⟨h _ h1, h2⟩
  | .expr _ .setType, h1 => h _ h1
  | .expr _ .boolType, h1 => h _ h1
  | .expr _ (.boolLit _), h1 => h _ h1
  | .expr _ (.sigma _ _), ⟨h1, h2⟩ => ⟨isTypeFrom_mono h h1, isTypeFrom_mono h h2⟩
  | .expr _ (.pair _ _), ⟨σ, τ, h1, h2, h3, h4⟩ =>
      ⟨σ, τ, isTypeFrom_mono h h1, isTypeFrom_mono h h2,
        hasTypeFrom_mono h h3, hasTypeFrom_mono h h4⟩
  | .expr _ (.fst _), ⟨σ, τ, h1, h2, h3⟩ =>
      ⟨σ, τ, isTypeFrom_mono h h1, isTypeFrom_mono h h2, hasTypeFrom_mono h h3⟩
  | .expr _ (.snd _), ⟨σ, τ, h1, h2, h3⟩ =>
      ⟨σ, τ, isTypeFrom_mono h h1, isTypeFrom_mono h h2, hasTypeFrom_mono h h3⟩
  | .expr _ (.pi _ _), ⟨h1, h2⟩ => ⟨hasTypeFrom_mono h h1, hasTypeFrom_mono h h2⟩
  | .expr _ (.lam _ _), ⟨u, h1, h2, h3⟩ =>
      ⟨u, hasTypeFrom_mono h h1, hasTypeFrom_mono h h2, hasTypeFrom_mono h h3⟩
  | .expr _ (.app _ _), ⟨s, u, h1, h2, h3, h4⟩ =>
      ⟨s, u, hasTypeFrom_mono h h1, hasTypeFrom_mono h h2,
        hasTypeFrom_mono h h3, hasTypeFrom_mono h h4⟩
  | .expr _ (.sub _ _), ⟨h1, h2⟩ => ⟨isTypeFrom_mono h h1, hasTypeFrom_mono h h2⟩
  | .expr _ (.eq _ _), ⟨s, h1, h2, h3⟩ =>
      ⟨s, hasTypeFrom_mono h h1, hasTypeFrom_mono h h2, hasTypeFrom_mono h h3⟩
  | .expr _ (.isoEq _ _ _), ⟨h1, h2, h3⟩ =>
      ⟨isClassFrom_mono h h1, hasTypeFrom_mono h h2, hasTypeFrom_mono h h3⟩
  | .expr _ (.forallE _ _), ⟨h1, h2⟩ => ⟨isTypeFrom_mono h h1, hasTypeFrom_mono h h2⟩
  | .expr _ (.existsE _ _), ⟨h1, h2⟩ => ⟨isTypeFrom_mono h h1, hasTypeFrom_mono h h2⟩
  | .expr _ (.notE _), h1 => hasTypeFrom_mono h h1
  | .expr _ (.orE _ _), ⟨h1, h2⟩ => ⟨hasTypeFrom_mono h h1, hasTypeFrom_mono h h2⟩
  | .expr _ (.andE _ _), ⟨h1, h2⟩ => ⟨hasTypeFrom_mono h h1, hasTypeFrom_mono h h2⟩
  | .expr _ (.impE _ _), ⟨h1, h2⟩ => ⟨hasTypeFrom_mono h h1, hasTypeFrom_mono h h2⟩
  | .expr _ (.iffE _ _), ⟨h1, h2⟩ => ⟨hasTypeFrom_mono h h1, hasTypeFrom_mono h h2⟩
  | .expr _ (.theE _ _), ⟨h1, h2, h3⟩ => ⟨hasTypeFrom_mono h h1, hasTypeFrom_mono h h2, h3⟩

/-- Stage-`k` well-formedness predicate (`WfAt 0 := False`, `WfAt (k+1) := WfStep (WfAt k)`). -/
@[expose] def WfAt : ℕ → WfGoal → Prop
  | 0, _ => False
  | k + 1, g => WfStep.{u} (WfAt k) g

/-- `WfAt` at stage `0`. -/
theorem wfAt_zero (g : WfGoal) : WfAt.{u} 0 g ↔ False := Iff.rfl

/-- `WfAt` at successor stage `k + 1`. -/
theorem wfAt_succ (k : ℕ) (g : WfGoal) : WfAt.{u} (k + 1) g ↔ WfStep.{u} (WfAt.{u} k) g := Iff.rfl

/-- `WfAt` is monotone in stage `k`. -/
theorem wfAt_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : ∀ g, WfAt.{u} k₁ g → WfAt.{u} k₂ g := by
  induction k₁ generalizing k₂ with
  | zero => intro _ h; exact False.elim h
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      intro g hg
      exact wfStep_mono (ih (Nat.le_of_succ_le_succ hk)) g hg

/-- Least-fixed-point well-formedness (`main.tex:523-531`). -/
@[expose] def Wf (g : WfGoal) : Prop :=
  ∃ k : ℕ, WfAt.{u} k g

/-- Well-formed context judgment. -/
@[expose] def WfCtx (Γ : Ctx) : Prop :=
  Wf.{u} (.ctx Γ)

/-- Well-formed expression judgment under context `Γ`. -/
@[expose] def WfExpr (Γ : Ctx) (e : Expr) : Prop :=
  Wf.{u} (.expr Γ e)

/-- Semantic typing judgment `Γ ⊨ e : σ` (`main.tex:459-461`). -/
@[expose] def HasType (Γ : Ctx) (e σ : Expr) : Prop :=
  HasTypeFrom.{u} Wf.{u} Γ e σ

/-- Class-expression judgment `Γ ⊨ σ : Class` (`main.tex:395, 400, 426`). -/
@[expose] def IsClass (Γ : Ctx) (σ : Expr) : Prop :=
  IsClassFrom Wf.{u} Γ σ

/-- Type judgment `Γ ⊨ σ : U_i` (either a set or a class). -/
@[expose] def IsType (Γ : Ctx) (σ : Expr) : Prop :=
  IsTypeFrom.{u} Wf.{u} Γ σ

/-- Semantic validity `Γ ⊨ φ` (`main.tex:466-467`). -/
@[expose] def Valid (Γ : Ctx) (φ : Expr) : Prop :=
  HasType.{u} Γ φ .boolType ∧ ∀ ρ : Env.{u}, Sat Γ ρ → eval ρ φ = .elem (valBool true)

/-- Minimality (least fixed point): any predicate `P` closed under `WfStep` contains `Wf`
(`main.tex:528-531`). -/
theorem wf_least_fixed_point {P : WfGoal → Prop} (hP : ∀ g, WfStep.{u} P g → P g) :
    ∀ g, Wf.{u} g → P g := by
  have aux : ∀ k g, WfAt.{u} k g → P g := by
    intro k; induction k with
    | zero => intro _ h; exact False.elim h
    | succ k ih => intro g hg; exact hP g (wfStep_mono ih g hg)
  rintro g ⟨k, hk⟩; exact aux k g hk

/-- Fixed-point equation `Wf g ↔ WfStep Wf g`. -/
theorem wf_iff_wfStep (g : WfGoal) : Wf.{u} g ↔ WfStep.{u} Wf.{u} g := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact False.elim hk
    | succ k => exact wfStep_mono (fun _ h ↦ ⟨k, h⟩) g hk
  · intro hg
    have packHT : ∀ {Γ' e' σ'}, HasTypeFrom.{u} Wf.{u} Γ' e' σ' →
        ∃ k, HasTypeFrom.{u} (WfAt.{u} k) Γ' e' σ' := by
      rintro Γ' e' σ' ⟨⟨k1, h1⟩, ⟨k2, h2⟩, ⟨k3, h3⟩, h4⟩
      refine ⟨max k1 (max k2 k3), wfAt_mono (le_max_left _ _) _ h1,
        wfAt_mono (le_trans (le_max_left _ _) (le_max_right _ _)) _ h2,
        wfAt_mono (le_trans (le_max_right _ _) (le_max_right _ _)) _ h3, h4⟩
    have packIC : ∀ {Γ' σ'}, IsClassFrom Wf.{u} Γ' σ' →
        ∃ k, IsClassFrom (WfAt.{u} k) Γ' σ' := by
      rintro Γ' σ' ⟨⟨k1, h1⟩, ⟨k2, h2⟩, h3⟩
      exact ⟨max k1 k2, wfAt_mono (le_max_left _ _) _ h1, wfAt_mono (le_max_right _ _) _ h2, h3⟩
    have packIT : ∀ {Γ' σ'}, IsTypeFrom.{u} Wf.{u} Γ' σ' →
        ∃ k, IsTypeFrom.{u} (WfAt.{u} k) Γ' σ' := by
      rintro Γ' σ' (h | h)
      · obtain ⟨k, hk⟩ := packHT h; exact ⟨k, Or.inl hk⟩
      · obtain ⟨k, hk⟩ := packIC h; exact ⟨k, Or.inr hk⟩
    cases g with
    | ctx Γ =>
      cases Γ with
      | nil => exact ⟨1, trivial⟩
      | cons entry Γ =>
        cases entry with
        | decl σ => obtain ⟨k, hk⟩ := packIT hg; exact ⟨k + 1, hk⟩
        | assume φ => obtain ⟨k, hk⟩ := packHT hg; exact ⟨k + 1, hk⟩
    | expr Γ e =>
      cases e with
      | var _ => rcases hg with ⟨⟨k, hk⟩, hi⟩; exact ⟨k + 1, hk, hi⟩
      | setType | boolType | boolLit _ => rcases hg with ⟨k, hk⟩; exact ⟨k + 1, hk⟩
      | sigma _ _ =>
        obtain ⟨k1, h1⟩ := packIT hg.1; obtain ⟨k2, h2⟩ := packIT hg.2
        exact ⟨max k1 k2 + 1, isTypeFrom_mono (wfAt_mono (le_max_left _ _)) h1,
          isTypeFrom_mono (wfAt_mono (le_max_right _ _)) h2⟩
      | pair _ _ =>
        rcases hg with ⟨σ, τ, h1, h2, h3, h4⟩
        obtain ⟨k1, hk1⟩ := packIT h1; obtain ⟨k2, hk2⟩ := packIT h2
        obtain ⟨k3, hk3⟩ := packHT h3; obtain ⟨k4, hk4⟩ := packHT h4
        let k := max (max k1 k2) (max k3 k4)
        exact ⟨k + 1, σ, τ,
          isTypeFrom_mono (wfAt_mono (le_trans (le_max_left _ _) (le_max_left _ _))) hk1,
          isTypeFrom_mono (wfAt_mono (le_trans (le_max_right _ _) (le_max_left _ _))) hk2,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_left _ _) (le_max_right _ _))) hk3,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_right _ _) (le_max_right _ _))) hk4⟩
      | fst _ | snd _ =>
        rcases hg with ⟨σ, τ, h1, h2, h3⟩
        obtain ⟨k1, hk1⟩ := packIT h1; obtain ⟨k2, hk2⟩ := packIT h2
        obtain ⟨k3, hk3⟩ := packHT h3
        let k := max k1 (max k2 k3)
        exact ⟨k + 1, σ, τ,
          isTypeFrom_mono (wfAt_mono (le_max_left _ _)) hk1,
          isTypeFrom_mono (wfAt_mono (le_trans (le_max_left _ _) (le_max_right _ _))) hk2,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_right _ _) (le_max_right _ _))) hk3⟩
      | pi _ _ =>
        obtain ⟨k1, h1⟩ := packHT hg.1; obtain ⟨k2, h2⟩ := packHT hg.2
        exact ⟨max k1 k2 + 1, hasTypeFrom_mono (wfAt_mono (le_max_left _ _)) h1,
          hasTypeFrom_mono (wfAt_mono (le_max_right _ _)) h2⟩
      | lam _ _ =>
        rcases hg with ⟨u, h1, h2, h3⟩
        obtain ⟨k1, hk1⟩ := packHT h1; obtain ⟨k2, hk2⟩ := packHT h2
        obtain ⟨k3, hk3⟩ := packHT h3
        let k := max k1 (max k2 k3)
        exact ⟨k + 1, u,
          hasTypeFrom_mono (wfAt_mono (le_max_left _ _)) hk1,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_left _ _) (le_max_right _ _))) hk2,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_right _ _) (le_max_right _ _))) hk3⟩
      | app _ _ =>
        rcases hg with ⟨s, u, h1, h2, h3, h4⟩
        obtain ⟨k1, hk1⟩ := packHT h1; obtain ⟨k2, hk2⟩ := packHT h2
        obtain ⟨k3, hk3⟩ := packHT h3; obtain ⟨k4, hk4⟩ := packHT h4
        let k := max (max k1 k2) (max k3 k4)
        exact ⟨k + 1, s, u,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_left _ _) (le_max_left _ _))) hk1,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_right _ _) (le_max_left _ _))) hk2,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_left _ _) (le_max_right _ _))) hk3,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_right _ _) (le_max_right _ _))) hk4⟩
      | sub _ _ | forallE _ _ | existsE _ _ =>
        obtain ⟨k1, h1⟩ := packIT hg.1; obtain ⟨k2, h2⟩ := packHT hg.2
        exact ⟨max k1 k2 + 1, isTypeFrom_mono (wfAt_mono (le_max_left _ _)) h1,
          hasTypeFrom_mono (wfAt_mono (le_max_right _ _)) h2⟩
      | eq _ _ =>
        rcases hg with ⟨s, h1, h2, h3⟩
        obtain ⟨k1, hk1⟩ := packHT h1; obtain ⟨k2, hk2⟩ := packHT h2
        obtain ⟨k3, hk3⟩ := packHT h3
        let k := max k1 (max k2 k3)
        exact ⟨k + 1, s,
          hasTypeFrom_mono (wfAt_mono (le_max_left _ _)) hk1,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_left _ _) (le_max_right _ _))) hk2,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_right _ _) (le_max_right _ _))) hk3⟩
      | isoEq _ _ _ =>
        obtain ⟨k1, hk1⟩ := packIC hg.1; obtain ⟨k2, hk2⟩ := packHT hg.2.1
        obtain ⟨k3, hk3⟩ := packHT hg.2.2
        let k := max k1 (max k2 k3)
        exact ⟨k + 1,
          isClassFrom_mono (wfAt_mono (le_max_left _ _)) hk1,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_left _ _) (le_max_right _ _))) hk2,
          hasTypeFrom_mono (wfAt_mono (le_trans (le_max_right _ _) (le_max_right _ _))) hk3⟩
      | notE _ => obtain ⟨k1, h1⟩ := packHT hg; exact ⟨k1 + 1, h1⟩
      | orE _ _ | andE _ _ | impE _ _ | iffE _ _ =>
        obtain ⟨k1, h1⟩ := packHT hg.1; obtain ⟨k2, h2⟩ := packHT hg.2
        exact ⟨max k1 k2 + 1, hasTypeFrom_mono (wfAt_mono (le_max_left _ _)) h1,
          hasTypeFrom_mono (wfAt_mono (le_max_right _ _)) h2⟩
      | theE _ _ =>
        obtain ⟨k1, h1⟩ := packHT hg.1; obtain ⟨k2, h2⟩ := packHT hg.2.1
        exact ⟨max k1 k2 + 1, hasTypeFrom_mono (wfAt_mono (le_max_left _ _)) h1,
          hasTypeFrom_mono (wfAt_mono (le_max_right _ _)) h2, hg.2.2⟩

/-- Point judgment `Γ ⊨ e : Point`: either `Γ` is inconsistent or `e` can assume every value in
`V = ZFSet.{u}` under variable interpretations satisfying `Γ` (`main.tex:740-742`). -/
@[expose] def IsPoint (Γ : Ctx) (e : Expr) : Prop :=
  WfCtx.{u} Γ ∧ WfExpr.{u} Γ e ∧
    ∀ v : ZFSet.{u}, (∃ ρ : Env.{u}, Sat Γ ρ) → ∃ ρ : Env.{u}, Sat Γ ρ ∧ evalElem ρ e = v

end MinimumWellFormedness

end

end Papers.arxiv_2104_08958
