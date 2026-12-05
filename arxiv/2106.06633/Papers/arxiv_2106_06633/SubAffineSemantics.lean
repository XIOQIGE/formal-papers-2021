module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Romero, Alejandro Díaz-Caro, "A Note
   on Confluence in Typed Probabilistic Lambda Calculi", arXiv:2106.06633,
   https://arxiv.org/abs/2106.06633, DOI: https://doi.org/10.4204/EPTCS.357.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06633.StrongNormalization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Multi-Affine Denotational Semantics for Sub-Affine $\lambda_\circ$

Constructs a sound multi-affine denotational semantics for the sub-affine type system of
Section 4 of Romero and Díaz-Caro (`arXiv:2106.06633`): base type `𝔹` is interpreted as an
affine space over `ℝ` (tracking probability mass on `1`), and arrow types `A → B` as affine
maps preserving barycentric combinations `mix p x y`. Because the sub-affine rule `if_s` shares
the branch context `Δ` only across mutually exclusive branches of a conditional whose guard uses
a disjoint context `Γ`, every sub-affine term denotes a multi-affine function.

We prove derivation-level substitution and one-step reduction soundness, establish adequacy at
type `𝔹`, and obtain the derivation-independent canonical normal-form distribution `semBool`
invariant under arbitrary `DistSteps Step` reductions.

## Main definitions

* `AffSpace`, `AffMap`, `semSpace`: affine-space interpretation of simple types.
* `SubAffineDeriv`: proof-relevant sub-affine typing derivations with nominal variable swapping.
* `denote`: denotational semantics of `SubAffineDeriv`.
* `semBool`: canonical boolean normal-form distribution for closed sub-affine terms of type `𝔹`.

## Main results

* `semBool_normal`, `semBool_steps`: `semBool u` is a normal-form distribution reachable from
  `PMF.pure u`.
* `semBool_distSteps`: `D'.bind semBool = D.bind semBool` whenever `DistSteps Step D D'` on
  closed sub-affine terms of type `𝔹`.
-/

public section

namespace Papers.arxiv_2106_06633

universe u

/-! ### Affine-Space Model of Simple Types -/

/-- An affine (barycentric) space with mixing operation `mix p x y` satisfying the barycentric
identities needed for sub-affine soundness. -/
structure AffSpace : Type 1 where
  /-- Underlying carrier type. -/
  Carrier : Type
  /-- Affine combination `p · x + (1 - p) · y`. -/
  mix : ℝ → Carrier → Carrier → Carrier
  /-- Weight `0` selects the second argument. -/
  mix_zero : ∀ x y, mix 0 x y = y
  /-- Weight `1` selects the first argument. -/
  mix_one : ∀ x y, mix 1 x y = x
  /-- Idempotence: mixing `x` with itself yields `x`. -/
  mix_self : ∀ p x, mix p x x = x
  /-- Entropic law: nested mixes commute. -/
  mix_comm_mix : ∀ p q a b c d,
    mix p (mix q a b) (mix q c d) = mix q (mix p a c) (mix p b d)
  /-- Linearity in the mixing parameter. -/
  mix_param_mix : ∀ p q₁ q₂ x y,
    mix (p * q₁ + (1 - p) * q₂) x y = mix p (mix q₁ x y) (mix q₂ x y)

/-- Affine map between two `AffSpace`s. -/
@[ext] structure AffMap (S T : AffSpace) : Type where
  /-- Underlying function. -/
  toFun : S.Carrier → T.Carrier
  /-- Preservation of affine combinations. -/
  map_mix : ∀ p x y, toFun (S.mix p x y) = T.mix p (toFun x) (toFun y)

/-- Real affine space interpreting `𝔹` (tracking the probability of reducing to `1`). -/
@[expose, reducible] def AffSpace.real : AffSpace where
  Carrier := ℝ
  mix p x y := p * x + (1 - p) * y
  mix_zero x y := by ring
  mix_one x y := by ring
  mix_self p x := by ring
  mix_comm_mix p q a b c d := by ring
  mix_param_mix p q₁ q₂ x y := by ring

/-- Function space of affine maps with pointwise mixing. -/
@[expose, reducible] def AffSpace.arrow (S T : AffSpace) : AffSpace where
  Carrier := AffMap S T
  mix p f g :=
    { toFun := fun a ↦ T.mix p (f.toFun a) (g.toFun a)
      map_mix := fun q x y ↦ by
        rw [f.map_mix, g.map_mix, T.mix_comm_mix] }
  mix_zero f g := by ext a; exact T.mix_zero _ _
  mix_one f g := by ext a; exact T.mix_one _ _
  mix_self p f := by ext a; exact T.mix_self p _
  mix_comm_mix p q a b c d := by ext x; exact T.mix_comm_mix p q _ _ _ _
  mix_param_mix p q₁ q₂ x y := by ext a; exact T.mix_param_mix p q₁ q₂ _ _

/-- Affine-space interpretation of a simple type `A : Ty`. -/
@[expose, reducible] def semSpace : Ty → AffSpace
  | .base () => AffSpace.real
  | .arrow A B => AffSpace.arrow (semSpace A) (semSpace B)

/-- Semantic carrier type `⟦A⟧` for `A : Ty`. -/
abbrev Sem (A : Ty) : Type := (semSpace A).Carrier

/-- Semantic environment assigning values of every type to variables. -/
abbrev Env (Var : Type u) : Type u := Var → (A : Ty) → Sem A

/-- Default environment sending every variable to a canonical base value. -/
private def defaultSem : (A : Ty) → Sem A
  | .base () => (0 : ℝ)
  | .arrow _ B =>
    { toFun := fun _ ↦ defaultSem B
      map_mix := fun p _ _ ↦ ((semSpace B).mix_self p (defaultSem B)).symm }

private def defaultEnv {Var : Type u} : Env Var := fun _ A ↦ defaultSem A

/-- Pointwise update of a semantic environment at `(x, A)`. -/
private noncomputable def envUpdate {Var : Type u} [DecidableEq Var] (ρ : Env Var) (x : Var)
    (A : Ty) (v : Sem A) : Env Var :=
  fun y B ↦
    if _ : y = x then
      @dite _ (B = A) (Classical.dec _) (fun hB ↦ hB ▸ v) (fun _ ↦ ρ y B)
    else ρ y B

private theorem envUpdate_self {Var : Type u} [DecidableEq Var] (ρ : Env Var) (x : Var)
    (A : Ty) (v : Sem A) : envUpdate ρ x A v x A = v := by
  simp [envUpdate]

private theorem envUpdate_ne_var {Var : Type u} [DecidableEq Var] (ρ : Env Var) {x y : Var}
    (h : y ≠ x) (A B : Ty) (v : Sem A) : envUpdate ρ x A v y B = ρ y B := by
  simp [envUpdate, h]

private theorem envUpdate_ne_ty {Var : Type u} [DecidableEq Var] (ρ : Env Var) (x : Var)
    {A B : Ty} (h : B ≠ A) (v : Sem A) : envUpdate ρ x A v x B = ρ x B := by
  simp [envUpdate, h]

private theorem envUpdate_comm {Var : Type u} [DecidableEq Var] (ρ : Env Var) {x y : Var}
    (hxy : x ≠ y) (A B : Ty) (u : Sem A) (v : Sem B) :
    envUpdate (envUpdate ρ x A u) y B v = envUpdate (envUpdate ρ y B v) x A u := by
  funext z C
  by_cases hzx : z = x
  · subst hzx
    have hne : z ≠ y := hxy
    simp [envUpdate, hne]
  · by_cases hzy : z = y
    · subst hzy
      simp [envUpdate, hzx]
    · simp [envUpdate, hzx, hzy]

/-! ### Nominal Variable Swapping and Proof-Relevant Sub-Affine Derivations -/

/-- Proof-relevant sub-affine typing derivations with single-fresh `abs` rule, enabling a
direct structural definition of the multi-affine denotational semantics `denote`. -/
inductive SubAffineDeriv (Var : Type u) [DecidableEq Var] : Ctx Var → Term Var → Ty → Type u
  /-- Variable rule `ax`. -/
  | var {Γ : Ctx Var} {x : Var} {A : Ty} (hok : Γ.NodupKeys) (hmem : ⟨x, A⟩ ∈ Γ) :
      SubAffineDeriv Var Γ (Term.fvar x) A
  /-- Abstraction rule `→_i` with a single fresh variable `x`. -/
  | abs {Γ : Ctx Var} {t : Term Var} {A B : Ty} (x : Var)
      (hxt : x ∉ t.fv) (hxΓ : x ∉ Γ.keys)
      (body : SubAffineDeriv Var (⟨x, A⟩ :: Γ) (Term.open' t (Term.fvar x)) B) :
      SubAffineDeriv Var Γ (Term.abs t) (.arrow A B)
  /-- Application rule `→_e`. -/
  | app {Γ Δ Θ : Ctx Var} {fn arg : Term Var} {A B : Ty}
      (hsplit : CtxSplit Γ Δ Θ)
      (hfn : SubAffineDeriv Var Γ fn (.arrow A B))
      (harg : SubAffineDeriv Var Δ arg A) :
      SubAffineDeriv Var Θ (Term.app fn arg) B
  /-- Boolean constant `1`. -/
  | one {Γ : Ctx Var} (hok : Γ.NodupKeys) : SubAffineDeriv Var Γ Term.one Ty.bool
  /-- Boolean constant `0`. -/
  | zero {Γ : Ctx Var} (hok : Γ.NodupKeys) : SubAffineDeriv Var Γ Term.zero Ty.bool
  /-- Coin constant `○`. -/
  | coin {Γ : Ctx Var} (hok : Γ.NodupKeys) : SubAffineDeriv Var Γ Term.coin Ty.bool
  /-- Sub-affine conditional rule `if_s`. -/
  | ite {Γ Δ Θ : Ctx Var} {c u v : Term Var} {A : Ty}
      (hsplit : CtxSplit Γ Δ Θ)
      (hc : SubAffineDeriv Var Γ c Ty.bool)
      (hu : SubAffineDeriv Var Δ u A)
      (hv : SubAffineDeriv Var Δ v A) :
      SubAffineDeriv Var Θ (Term.ite c u v) A

section SubAffineDerivSection

variable {Var : Type u} [DecidableEq Var]

/-- Swap two free variables `a` and `b` throughout a term. -/
private def swapTerm (a b : Var) : Term Var → Term Var
  | .bvar i => .bvar i
  | .fvar z => .fvar (Equiv.swap a b z)
  | .abs t => .abs (swapTerm a b t)
  | .app fn arg => .app (swapTerm a b fn) (swapTerm a b arg)
  | .one => .one
  | .zero => .zero
  | .ite c u v => .ite (swapTerm a b c) (swapTerm a b u) (swapTerm a b v)
  | .coin => .coin

/-- Swap two variables throughout a typing context. -/
private def swapCtx (a b : Var) (Γ : Ctx Var) : Ctx Var :=
  Γ.map fun p ↦ ⟨Equiv.swap a b p.1, p.2⟩

private theorem swapTerm_openRec (a b : Var) (k : ℕ) (u t : Term Var) :
    swapTerm a b (Term.openRec k u t) = Term.openRec k (swapTerm a b u) (swapTerm a b t) := by
  induction t generalizing k with
  | bvar i => by_cases h : k = i <;> simp [swapTerm, h]
  | fvar _ | one | zero | coin => rfl
  | abs t ih => exact congrArg Term.abs (ih (k + 1))
  | app fn arg ih1 ih2 => exact congrArg₂ Term.app (ih1 k) (ih2 k)
  | ite c u' v' ih1 ih2 ih3 => simp [swapTerm, ih1 k, ih2 k, ih3 k]

private theorem swapTerm_open' (a b x : Var) (t : Term Var) :
    swapTerm a b (Term.open' t (Term.fvar x)) =
      Term.open' (swapTerm a b t) (Term.fvar (Equiv.swap a b x)) :=
  swapTerm_openRec a b 0 (Term.fvar x) t

private theorem swapTerm_fv (a b : Var) (t : Term Var) (z : Var) :
    z ∈ (swapTerm a b t).fv ↔ Equiv.swap a b z ∈ t.fv := by
  induction t with
  | bvar _ | one | zero | coin => simp [swapTerm]
  | fvar y =>
    simp only [swapTerm, Term.fv_fvar, Finset.mem_singleton]
    exact ⟨fun h ↦ by rw [h, Equiv.swap_apply_self], fun h ↦ by rw [← h, Equiv.swap_apply_self]⟩
  | abs t ih => exact ih
  | app fn arg ih1 ih2 => simp [swapTerm, ih1, ih2]
  | ite c u v ih1 ih2 ih3 => simp [swapTerm, ih1, ih2, ih3]

private theorem swapTerm_fresh (a b : Var) {t : Term Var} (ha : a ∉ t.fv) (hb : b ∉ t.fv) :
    swapTerm a b t = t := by
  induction t with
  | bvar _ | one | zero | coin => rfl
  | fvar z =>
    simp only [Term.fv_fvar, Finset.mem_singleton] at ha hb
    simp [swapTerm, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)]
  | abs t ih => exact congrArg Term.abs (ih ha hb)
  | app fn arg ih1 ih2 =>
    simp only [Term.fv_app, Finset.mem_union, not_or] at ha hb
    exact congrArg₂ Term.app (ih1 ha.1 hb.1) (ih2 ha.2 hb.2)
  | ite c u v ih1 ih2 ih3 =>
    simp only [Term.fv_ite, Finset.mem_union, not_or] at ha hb
    simp [swapTerm, ih1 ha.1.1 hb.1.1, ih2 ha.1.2 hb.1.2, ih3 ha.2 hb.2]

private theorem swapCtx_cons (a b : Var) (p : (_ : Var) × Ty) (Γ : Ctx Var) :
    swapCtx a b (p :: Γ) = ⟨Equiv.swap a b p.1, p.2⟩ :: swapCtx a b Γ := rfl

private theorem swapCtx_keys (a b : Var) (Γ : Ctx Var) :
    (swapCtx a b Γ).keys = Γ.keys.map (Equiv.swap a b) := by
  simp [swapCtx, List.keys, Function.comp_def]

private theorem mem_swapCtx_keys (a b : Var) (Γ : Ctx Var) (z : Var) :
    z ∈ (swapCtx a b Γ).keys ↔ Equiv.swap a b z ∈ Γ.keys := by
  rw [swapCtx_keys, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hz
    exact ⟨Equiv.swap a b z, hz, by simp⟩

private theorem swapCtx_nodupKeys (a b : Var) {Γ : Ctx Var} (h : Γ.NodupKeys) :
    (swapCtx a b Γ).NodupKeys := by
  rw [List.NodupKeys, swapCtx_keys]
  exact h.map (Equiv.swap a b).injective

private theorem swapCtx_split (a b : Var) {Γ Δ Θ : Ctx Var} (h : CtxSplit Γ Δ Θ) :
    CtxSplit (swapCtx a b Γ) (swapCtx a b Δ) (swapCtx a b Θ) := by
  refine ⟨swapCtx_nodupKeys a b h.1, ?_⟩
  simpa [swapCtx, List.map_append] using
    h.2.map (fun p : (_ : Var) × Ty ↦ (⟨Equiv.swap a b p.1, p.2⟩ : (_ : Var) × Ty))

private theorem swapCtx_fresh (a b : Var) {Γ : Ctx Var}
    (ha : a ∉ Γ.keys) (hb : b ∉ Γ.keys) : swapCtx a b Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.keys_cons, List.mem_cons, not_or] at ha hb
    simp only [swapCtx, List.map_cons, List.cons.injEq]
    refine ⟨?_, ih ha.2 hb.2⟩
    have hne1 : p.1 ≠ a := Ne.symm ha.1
    have hne2 : p.1 ≠ b := Ne.symm hb.1
    exact Sigma.ext (Equiv.swap_apply_of_ne_of_ne hne1 hne2) (by simp)

/-- Structural depth of a `SubAffineDeriv`, preserved by nominal swapping. -/
private def SubAffineDeriv.depth : {Γ : Ctx Var} → {t : Term Var} → {A : Ty} →
    SubAffineDeriv Var Γ t A → ℕ
  | _, _, _, .var _ _ => 1
  | _, _, _, .abs _ _ _ d => d.depth + 1
  | _, _, _, .app _ d1 d2 => max d1.depth d2.depth + 1
  | _, _, _, .one _ => 1
  | _, _, _, .zero _ => 1
  | _, _, _, .coin _ => 1
  | _, _, _, .ite _ dc du dv => max dc.depth (max du.depth dv.depth) + 1

/-- Nominal variable swapping on `SubAffineDeriv`. -/
private def SubAffineDeriv.swap (a b : Var) : {Γ : Ctx Var} → {t : Term Var} → {A : Ty} →
    SubAffineDeriv Var Γ t A → SubAffineDeriv Var (swapCtx a b Γ) (swapTerm a b t) A
  | _, _, _, .var hok hmem =>
    .var (swapCtx_nodupKeys a b hok)
      (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  | Γ, _, _, .abs (t := t) x hxt hxΓ body =>
    .abs (Equiv.swap a b x)
      (by rw [swapTerm_fv]; simpa using hxt)
      (by rw [mem_swapCtx_keys]; simpa using hxΓ)
      (swapTerm_open' a b x t ▸ body.swap a b)
  | _, _, _, .app hsplit hfn harg =>
    .app (swapCtx_split a b hsplit) (hfn.swap a b) (harg.swap a b)
  | _, _, _, .one hok => .one (swapCtx_nodupKeys a b hok)
  | _, _, _, .zero hok => .zero (swapCtx_nodupKeys a b hok)
  | _, _, _, .coin hok => .coin (swapCtx_nodupKeys a b hok)
  | _, _, _, .ite hsplit hc hu hv =>
    .ite (swapCtx_split a b hsplit) (hc.swap a b) (hu.swap a b) (hv.swap a b)

private theorem SubAffineDeriv.depth_cast {Γ : Ctx Var} {t₁ t₂ : Term Var} {A : Ty}
    (h : t₁ = t₂) (d : SubAffineDeriv Var Γ t₁ A) :
    (h ▸ d).depth = d.depth := by
  subst h; rfl

private theorem SubAffineDeriv.depth_cast₂ {Γ₁ Γ₂ : Ctx Var} {t₁ t₂ : Term Var} {A : Ty}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (d : SubAffineDeriv Var Γ₁ t₁ A) :
    (hΓ ▸ ht ▸ d).depth = d.depth := by
  subst hΓ; subst ht; rfl

private theorem SubAffineDeriv.depth_swap (a b : Var) :
    ∀ {Γ : Ctx Var} {t : Term Var} {A : Ty} (d : SubAffineDeriv Var Γ t A),
      (d.swap a b).depth = d.depth
  | _, _, _, .var _ _ => rfl
  | _, _, _, .abs _ _ _ body => by
    simp only [SubAffineDeriv.swap, SubAffineDeriv.depth]
    exact congrArg (· + 1)
      ((SubAffineDeriv.depth_cast _ (body.swap a b)).trans (body.depth_swap a b))
  | _, _, _, .app _ d1 d2 => by simp [SubAffineDeriv.swap, SubAffineDeriv.depth, depth_swap]
  | _, _, _, .one _ => rfl
  | _, _, _, .zero _ => rfl
  | _, _, _, .coin _ => rfl
  | _, _, _, .ite _ dc du dv => by simp [SubAffineDeriv.swap, SubAffineDeriv.depth, depth_swap]

private theorem SubAffineDeriv.nodupKeys :
    ∀ {Γ : Ctx Var} {t : Term Var} {A : Ty}, SubAffineDeriv Var Γ t A → Γ.NodupKeys
  | _, _, _, .var hok _ => hok
  | _, _, _, .abs _ _ _ body => (List.nodupKeys_cons.mp body.nodupKeys).2
  | _, _, _, .app hsplit _ _ => hsplit.1
  | _, _, _, .one hok => hok
  | _, _, _, .zero hok => hok
  | _, _, _, .coin hok => hok
  | _, _, _, .ite hsplit _ _ _ => hsplit.1

private theorem SubAffineDeriv.fv_subset :
    ∀ {Γ : Ctx Var} {t : Term Var} {A : Ty}, SubAffineDeriv Var Γ t A →
      t.fv ⊆ Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ
  | _, _, _, .var _ hmem => fun z hz ↦ by
    simp only [Term.fv_fvar, Finset.mem_singleton] at hz
    subst hz
    simp only [mem_ctxDom_iff, List.mem_keys]
    exact ⟨_, hmem⟩
  | _, _, _, .abs x hxt _ body => fun z hz ↦ by
    have hz1 := body.fv_subset (Term.fv_subset_fv_open' _ _ hz)
    simp only [mem_ctxDom_iff, List.keys_cons, List.mem_cons] at hz1 ⊢
    rcases hz1 with rfl | hz1
    · exact absurd hz hxt
    · exact hz1
  | _, _, _, .app (Γ := Γ₁) (Δ := Δ₁) hsplit hfn harg => fun z hz ↦ by
    simp only [Term.fv_app, Finset.mem_union] at hz
    simp only [mem_ctxDom_iff]
    have hkeys : z ∈ (Γ₁ ++ Δ₁).keys := by
      rw [List.keys_append, List.mem_append]
      rcases hz with hz | hz
      · left
        have := hfn.fv_subset hz
        simpa [mem_ctxDom_iff] using this
      · right
        have := harg.fv_subset hz
        simpa [mem_ctxDom_iff] using this
    exact (hsplit.2.map Sigma.fst).symm.subset hkeys
  | _, _, _, .one _ | _, _, _, .zero _ | _, _, _, .coin _ => by simp
  | _, _, _, .ite (Γ := Γ₁) (Δ := Δ₁) hsplit hc hu hv => fun z hz ↦ by
    simp only [Term.fv_ite, Finset.mem_union] at hz
    simp only [mem_ctxDom_iff]
    have hkeys : z ∈ (Γ₁ ++ Δ₁).keys := by
      rw [List.keys_append, List.mem_append]
      rcases hz with (hz | hz) | hz
      · left
        have := hc.fv_subset hz
        simpa [mem_ctxDom_iff] using this
      · right
        have := hu.fv_subset hz
        simpa [mem_ctxDom_iff] using this
      · right
        have := hv.fv_subset hz
        simpa [mem_ctxDom_iff] using this
    exact (hsplit.2.map Sigma.fst).symm.subset hkeys

private theorem SubAffineDeriv.lc [Cslib.HasFresh Var] :
    ∀ {Γ : Ctx Var} {t : Term Var} {A : Ty}, SubAffineDeriv Var Γ t A → Term.LC t
  | _, _, _, .var _ _ => Term.LC.fvar _
  | _, _, _, .abs _ hxt _ body => Term.LC.abs_of_fresh hxt body.lc
  | _, _, _, .app _ hfn harg => Term.LC.app hfn.lc harg.lc
  | _, _, _, .one _ => Term.LC.one
  | _, _, _, .zero _ => Term.LC.zero
  | _, _, _, .coin _ => Term.LC.coin
  | _, _, _, .ite _ hc hu hv => Term.LC.ite hc.lc hu.lc hv.lc

/-- Convert `HasSubAffineType` into a nonempty proof-relevant `SubAffineDeriv`. -/
theorem hasSubAffineType_nonempty_deriv [Cslib.HasFresh Var] {Γ : Ctx Var} {t : Term Var}
    {A : Ty} (h : HasSubAffineType Γ t A) : Nonempty (SubAffineDeriv Var Γ t A) := by
  induction h with
  | var hok hmem => exact ⟨.var hok hmem⟩
  | @abs L Γ t A B _ ih =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists
      (L ∪ t.fv ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ)
    simp only [Finset.mem_union, mem_ctxDom_iff, not_or] at hx
    obtain ⟨d⟩ := ih x hx.1.1
    exact ⟨.abs x hx.1.2 hx.2 d⟩
  | app hsplit _ _ ih1 ih2 =>
    obtain ⟨d1⟩ := ih1; obtain ⟨d2⟩ := ih2
    exact ⟨.app hsplit d1 d2⟩
  | one hok => exact ⟨.one hok⟩
  | zero hok => exact ⟨.zero hok⟩
  | coin hok => exact ⟨.coin hok⟩
  | ite hsplit _ _ _ ih1 ih2 ih3 =>
    obtain ⟨dc⟩ := ih1; obtain ⟨du⟩ := ih2; obtain ⟨dv⟩ := ih3
    exact ⟨.ite hsplit dc du dv⟩

/-! ### Denotational Semantics `denote` and Multi-Affinity -/

/-- Denotation of a sub-affine typing derivation in environment `ρ`.
Defined together with its multi-affinity property so that λ-abstraction constructs an `AffMap`. -/
private noncomputable def denoteAndAff : {Γ : Ctx Var} → {t : Term Var} → {A : Ty} →
    SubAffineDeriv Var Γ t A →
    { f : Env Var → Sem A //
      (∀ ρ₁ ρ₂, (∀ x C, ⟨x, C⟩ ∈ Γ → ρ₁ x C = ρ₂ x C) → f ρ₁ = f ρ₂) ∧
      (∀ ρ x C p (v₁ v₂ : Sem C),
        f (envUpdate ρ x C ((semSpace C).mix p v₁ v₂)) =
        (semSpace A).mix p (f (envUpdate ρ x C v₁)) (f (envUpdate ρ x C v₂))) }
  | _, _, _, .var (x := y) (A := B) _ hmem =>
    ⟨fun ρ ↦ ρ y B,
     fun _ _ heq ↦ heq y B hmem,
     fun ρ x C p v₁ v₂ ↦ by
      by_cases h1 : y = x
      · subst h1
        by_cases h2 : B = C
        · subst h2; simp [envUpdate_self]
        · simp [envUpdate_ne_ty _ _ h2, (semSpace _).mix_self]
      · simp [envUpdate_ne_var _ h1, (semSpace _).mix_self]⟩
  | Γ, _, _, .abs (A := A₁) (B := B₁) z _ hzΓ body =>
    let ⟨fb, hcongr, haff⟩ := denoteAndAff body
    ⟨fun ρ ↦
      { toFun := fun v ↦ fb (envUpdate ρ z A₁ v)
        map_mix := fun p v₁ v₂ ↦ haff ρ z A₁ p v₁ v₂ },
     fun ρ₁ ρ₂ heq ↦ by
      apply AffMap.ext; funext v
      refine hcongr _ _ fun y D hy ↦ ?_
      rcases List.mem_cons.mp hy with hEq | htl
      · cases hEq; simp [envUpdate_self]
      · have hyz : y ≠ z := by
          rintro rfl
          exact hzΓ (List.mem_keys.mpr ⟨D, htl⟩)
        simp [envUpdate_ne_var _ hyz, heq y D htl],
     fun ρ x C p v₁ v₂ ↦ by
      apply AffMap.ext; funext w
      by_cases hxz : x = z
      · subst hxz
        have h1 : fb (envUpdate (envUpdate ρ x C ((semSpace C).mix p v₁ v₂)) x A₁ w) =
            fb (envUpdate ρ x A₁ w) := by
          refine hcongr _ _ fun y D hy ↦ ?_
          rcases List.mem_cons.mp hy with hEq | htl
          · cases hEq; simp [envUpdate_self]
          · have hyx : y ≠ x := by
              rintro rfl; exact hzΓ (List.mem_keys.mpr ⟨D, htl⟩)
            simp [envUpdate_ne_var _ hyx]
        have h2 : fb (envUpdate (envUpdate ρ x C v₁) x A₁ w) = fb (envUpdate ρ x A₁ w) := by
          refine hcongr _ _ fun y D hy ↦ ?_
          rcases List.mem_cons.mp hy with hEq | htl
          · cases hEq; simp [envUpdate_self]
          · have hyx : y ≠ x := by
              rintro rfl; exact hzΓ (List.mem_keys.mpr ⟨D, htl⟩)
            simp [envUpdate_ne_var _ hyx]
        have h3 : fb (envUpdate (envUpdate ρ x C v₂) x A₁ w) = fb (envUpdate ρ x A₁ w) := by
          refine hcongr _ _ fun y D hy ↦ ?_
          rcases List.mem_cons.mp hy with hEq | htl
          · cases hEq; simp [envUpdate_self]
          · have hyx : y ≠ x := by
              rintro rfl; exact hzΓ (List.mem_keys.mpr ⟨D, htl⟩)
            simp [envUpdate_ne_var _ hyx]
        simp only [h1, h2, h3]
        exact ((semSpace B₁).mix_self p _).symm
      · dsimp only
        rw [envUpdate_comm ρ hxz, envUpdate_comm ρ hxz, envUpdate_comm ρ hxz]
        exact haff (envUpdate ρ z A₁ w) x C p v₁ v₂⟩
  | _, _, _, .app (Γ := Γ₁) (Δ := Δ₁) hsplit hfn harg =>
    let ⟨f1, hc1, ha1⟩ := denoteAndAff hfn
    let ⟨f2, hc2, ha2⟩ := denoteAndAff harg
    ⟨fun ρ ↦ (f1 ρ).toFun (f2 ρ),
     fun ρ₁ ρ₂ heq ↦ by
      have e1 : f1 ρ₁ = f1 ρ₂ := hc1 ρ₁ ρ₂ fun x C hx ↦
        heq x C (hsplit.2.symm.subset (List.mem_append_left _ hx))
      have e2 : f2 ρ₁ = f2 ρ₂ := hc2 ρ₁ ρ₂ fun x C hx ↦
        heq x C (hsplit.2.symm.subset (List.mem_append_right _ hx))
      dsimp only
      rw [e1, e2],
     fun ρ x C p v₁ v₂ ↦ by
      dsimp only
      by_cases hx1 : x ∈ Γ₁.keys
      · have hx2 : x ∉ Δ₁.keys := by
          intro h2
          exact Finset.disjoint_left.mp hsplit.disjoint
            (by simpa [mem_ctxDom_iff] using hx1)
            (by simpa [mem_ctxDom_iff] using h2)
        have h2 : ∀ v, f2 (envUpdate ρ x C v) = f2 ρ := fun v ↦
          hc2 _ _ fun y D hy ↦ envUpdate_ne_var ρ
            (fun h ↦ hx2 (by subst h; exact List.mem_keys.mpr ⟨D, hy⟩)) C D v
        rw [h2 _, h2 v₁, h2 v₂, ha1 ρ x C p v₁ v₂]
      · have h1 : ∀ v, f1 (envUpdate ρ x C v) = f1 ρ := fun v ↦
          hc1 _ _ fun y D hy ↦ envUpdate_ne_var ρ
            (fun h ↦ hx1 (by subst h; exact List.mem_keys.mpr ⟨D, hy⟩)) C D v
        rw [h1 _, h1 v₁, h1 v₂, ha2 ρ x C p v₁ v₂, (f1 ρ).map_mix]⟩
  | _, _, _, .one _ =>
    ⟨fun _ ↦ (1 : ℝ), fun _ _ _ ↦ rfl, fun _ _ _ p _ _ ↦ ((semSpace Ty.bool).mix_self p 1).symm⟩
  | _, _, _, .zero _ =>
    ⟨fun _ ↦ (0 : ℝ), fun _ _ _ ↦ rfl, fun _ _ _ p _ _ ↦ ((semSpace Ty.bool).mix_self p 0).symm⟩
  | _, _, _, .coin _ =>
    ⟨fun _ ↦ (1 / 2 : ℝ), fun _ _ _ ↦ rfl,
     fun _ _ _ p _ _ ↦ ((semSpace Ty.bool).mix_self p (1 / 2)).symm⟩
  | _, _, _, .ite (Γ := Γ₁) (Δ := Δ₁) hsplit hc hu hv =>
    let ⟨fc, hcc, hac⟩ := denoteAndAff hc
    let ⟨fu, hcu, hau⟩ := denoteAndAff hu
    let ⟨fv, hcv, hav⟩ := denoteAndAff hv
    ⟨fun ρ ↦ (semSpace _).mix (fc ρ) (fu ρ) (fv ρ),
     fun ρ₁ ρ₂ heq ↦ by
      have ec : fc ρ₁ = fc ρ₂ := hcc ρ₁ ρ₂ fun x C hx ↦
        heq x C (hsplit.2.symm.subset (List.mem_append_left _ hx))
      have eu : fu ρ₁ = fu ρ₂ := hcu ρ₁ ρ₂ fun x C hx ↦
        heq x C (hsplit.2.symm.subset (List.mem_append_right _ hx))
      have ev : fv ρ₁ = fv ρ₂ := hcv ρ₁ ρ₂ fun x C hx ↦
        heq x C (hsplit.2.symm.subset (List.mem_append_right _ hx))
      dsimp only
      rw [ec, eu, ev],
     fun ρ x C p v₁ v₂ ↦ by
      dsimp only
      by_cases hx1 : x ∈ Γ₁.keys
      · have hx2 : x ∉ Δ₁.keys := by
          intro h2
          exact Finset.disjoint_left.mp hsplit.disjoint
            (by simpa [mem_ctxDom_iff] using hx1)
            (by simpa [mem_ctxDom_iff] using h2)
        have hu' : ∀ v, fu (envUpdate ρ x C v) = fu ρ := fun v ↦
          hcu _ _ fun y D hy ↦ envUpdate_ne_var ρ
            (fun h ↦ hx2 (by subst h; exact List.mem_keys.mpr ⟨D, hy⟩)) C D v
        have hv' : ∀ v, fv (envUpdate ρ x C v) = fv ρ := fun v ↦
          hcv _ _ fun y D hy ↦ envUpdate_ne_var ρ
            (fun h ↦ hx2 (by subst h; exact List.mem_keys.mpr ⟨D, hy⟩)) C D v
        rw [hu' _, hu' v₁, hu' v₂, hv' _, hv' v₁, hv' v₂, hac ρ x C p v₁ v₂]
        exact (semSpace _).mix_param_mix p _ _ _ _
      · have hc' : ∀ v, fc (envUpdate ρ x C v) = fc ρ := fun v ↦
          hcc _ _ fun y D hy ↦ envUpdate_ne_var ρ
            (fun h ↦ hx1 (by subst h; exact List.mem_keys.mpr ⟨D, hy⟩)) C D v
        rw [hc' _, hc' v₁, hc' v₂, hau ρ x C p v₁ v₂, hav ρ x C p v₁ v₂]
        exact (semSpace _).mix_comm_mix (fc ρ) p _ _ _ _⟩

/-- Denotation of a sub-affine derivation in a semantic environment `ρ`. -/
noncomputable def denote {Γ : Ctx Var} {t : Term Var} {A : Ty}
    (d : SubAffineDeriv Var Γ t A) (ρ : Env Var) : Sem A :=
  (denoteAndAff d).1 ρ

private theorem denote_cast {Γ : Ctx Var} {t₁ t₂ : Term Var} {A : Ty}
    (h : t₁ = t₂) (d : SubAffineDeriv Var Γ t₁ A) (ρ : Env Var) :
    denote (h ▸ d) ρ = denote d ρ := by
  subst h; rfl

private theorem denote_cast₂ {Γ₁ Γ₂ : Ctx Var} {t₁ t₂ : Term Var} {A : Ty}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (d : SubAffineDeriv Var Γ₁ t₁ A) (ρ : Env Var) :
    denote (hΓ ▸ ht ▸ d) ρ = denote d ρ := by
  subst hΓ; subst ht; rfl

private theorem denote_congr {Γ : Ctx Var} {t : Term Var} {A : Ty}
    (d : SubAffineDeriv Var Γ t A) {ρ₁ ρ₂ : Env Var}
    (h : ∀ x C, ⟨x, C⟩ ∈ Γ → ρ₁ x C = ρ₂ x C) : denote d ρ₁ = denote d ρ₂ :=
  (denoteAndAff d).2.1 ρ₁ ρ₂ h

private theorem denote_swap (a b : Var) :
    ∀ {Γ : Ctx Var} {t : Term Var} {A : Ty} (d : SubAffineDeriv Var Γ t A) (ρ : Env Var),
      denote (d.swap a b) ρ = denote d (fun z C ↦ ρ (Equiv.swap a b z) C)
  | _, _, _, .var _ _, _ => rfl
  | Γ, _, _, .abs (t := t) (A := A₁) z hzt hzΓ body, ρ => by
    apply AffMap.ext; funext v
    change denote (swapTerm_open' a b z t ▸ body.swap a b)
        (envUpdate ρ (Equiv.swap a b z) A₁ v) =
      denote body (envUpdate (fun w C ↦ ρ (Equiv.swap a b w) C) z A₁ v)
    rw [denote_cast, denote_swap a b body]
    refine denote_congr body fun y C hy ↦ ?_
    by_cases hyz : y = z
    · subst hyz
      by_cases hC : C = A₁
      · subst hC; simp [envUpdate_self]
      · simp [envUpdate_ne_ty _ _ hC]
    · have hne : Equiv.swap a b y ≠ Equiv.swap a b z :=
        fun h ↦ hyz ((Equiv.swap a b).injective h)
      simp [envUpdate_ne_var _ hne, envUpdate_ne_var _ hyz]
  | _, _, _, .app _ hfn harg, ρ => by
    change (denote (hfn.swap a b) ρ).toFun (denote (harg.swap a b) ρ) =
      (denote hfn _).toFun (denote harg _)
    rw [denote_swap a b hfn ρ, denote_swap a b harg ρ]
  | _, _, _, .one _, _ => rfl
  | _, _, _, .zero _, _ => rfl
  | _, _, _, .coin _, _ => rfl
  | _, _, _, .ite _ hc hu hv, ρ => by
    change (semSpace _).mix (denote (hc.swap a b) ρ) (denote (hu.swap a b) ρ)
      (denote (hv.swap a b) ρ) = (semSpace _).mix (denote hc _) (denote hu _) (denote hv _)
    rw [denote_swap a b hc ρ, denote_swap a b hu ρ, denote_swap a b hv ρ]

/-! ### Permutation, Weakening, Substitution, and Subject-Reduction Soundness -/

private theorem exists_perm_sound :
    ∀ {Γ Δ : Ctx Var} {t : Term Var} {A : Ty} (d : SubAffineDeriv Var Γ t A),
      Γ.Perm Δ → ∃ d' : SubAffineDeriv Var Δ t A, ∀ ρ, denote d' ρ = denote d ρ
  | _, _, _, _, .var hok hmem, hp =>
    ⟨.var ((List.perm_nodupKeys hp).mp hok) (hp.subset hmem), fun _ ↦ rfl⟩
  | Γ, Δ, _, _, .abs z hzt hzΓ body, hp => by
    have hzΔ : z ∉ Δ.keys := fun h ↦ hzΓ ((hp.map Sigma.fst).symm.subset h)
    obtain ⟨body', hbody'⟩ := exists_perm_sound body (hp.cons _)
    exact ⟨.abs z hzt hzΔ body', fun ρ ↦ AffMap.ext (funext fun v ↦ hbody' _)⟩
  | _, _, _, _, .app hsplit hfn harg, hp =>
    ⟨.app (hsplit.perm_out hp) hfn harg, fun _ ↦ rfl⟩
  | _, _, _, _, .one hok, hp => ⟨.one ((List.perm_nodupKeys hp).mp hok), fun _ ↦ rfl⟩
  | _, _, _, _, .zero hok, hp => ⟨.zero ((List.perm_nodupKeys hp).mp hok), fun _ ↦ rfl⟩
  | _, _, _, _, .coin hok, hp => ⟨.coin ((List.perm_nodupKeys hp).mp hok), fun _ ↦ rfl⟩
  | _, _, _, _, .ite hsplit hc hu hv, hp =>
    ⟨.ite (hsplit.perm_out hp) hc hu hv, fun _ ↦ rfl⟩

private theorem exists_abs_rename_sound {Γ : Ctx Var} {bodyTerm : Term Var} {B₁ B₂ : Ty}
    {z w : Var} (hzt : z ∉ bodyTerm.fv) (hzΓ : z ∉ Γ.keys)
    (hwt : w ∉ bodyTerm.fv) (hwΓ : w ∉ Γ.keys)
    (body : SubAffineDeriv Var (⟨z, B₁⟩ :: Γ) (Term.open' bodyTerm (Term.fvar z)) B₂) :
    ∃ bodyW : SubAffineDeriv Var (⟨w, B₁⟩ :: Γ) (Term.open' bodyTerm (Term.fvar w)) B₂,
      bodyW.depth = body.depth ∧
      ∀ ρ v, denote bodyW (envUpdate ρ w B₁ v) = denote body (envUpdate ρ z B₁ v) := by
  have hswap_ctx : swapCtx z w (⟨z, B₁⟩ :: Γ) = ⟨w, B₁⟩ :: Γ := by
    rw [swapCtx_cons, swapCtx_fresh z w hzΓ hwΓ]; simp
  have hswap_term : swapTerm z w (Term.open' bodyTerm (Term.fvar z)) =
      Term.open' bodyTerm (Term.fvar w) := by
    rw [swapTerm_open', swapTerm_fresh z w hzt hwt]
    simp
  let bodyW : SubAffineDeriv Var (⟨w, B₁⟩ :: Γ) (Term.open' bodyTerm (Term.fvar w)) B₂ :=
    hswap_ctx ▸ hswap_term ▸ body.swap z w
  refine ⟨bodyW, ?_, ?_⟩
  · rw [show bodyW.depth = (body.swap z w).depth from SubAffineDeriv.depth_cast₂ hswap_ctx
      hswap_term (body.swap z w), body.depth_swap z w]
  · intro ρ v
    rw [show denote bodyW (envUpdate ρ w B₁ v) = denote (body.swap z w) (envUpdate ρ w B₁ v) from
      denote_cast₂ hswap_ctx hswap_term (body.swap z w) _, denote_swap z w body]
    refine denote_congr body fun y C hy ↦ ?_
    rcases List.mem_cons.mp hy with hEq | htl
    · cases hEq; simp [envUpdate_self]
    · have hyz : y ≠ z := fun h ↦ hzΓ (h ▸ List.mem_keys.mpr ⟨C, htl⟩)
      have hyw : y ≠ w := fun h ↦ hwΓ (h ▸ List.mem_keys.mpr ⟨C, htl⟩)
      simp [Equiv.swap_apply_of_ne_of_ne hyz hyw, envUpdate_ne_var _ hyw, envUpdate_ne_var _ hyz]

private theorem exists_weaken_sound [Cslib.HasFresh Var] :
    ∀ (n : ℕ) {Γ Δ : Ctx Var} {t : Term Var} {A : Ty} (d : SubAffineDeriv Var Γ t A),
      d.depth ≤ n → (Γ ++ Δ).NodupKeys →
      ∃ d' : SubAffineDeriv Var (Γ ++ Δ) t A, ∀ ρ, denote d' ρ = denote d ρ
  | 0, _, _, _, _, d, hle, _ => by
    cases d <;> simp [SubAffineDeriv.depth] at hle
  | n + 1, Γ, Δ, t, A, d, hle, hok => by
    cases d with
    | var _ hmem => exact ⟨.var hok (List.mem_append_left Δ hmem), fun _ ↦ rfl⟩
    | @abs _ bodyTerm B₁ B₂ z hzt hzΓ body =>
      simp only [SubAffineDeriv.depth, Nat.add_le_add_iff_right] at hle
      obtain ⟨w, hw⟩ := Cslib.HasFresh.fresh_exists
        (bodyTerm.fv ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom (Γ ++ Δ) ∪ {z})
      simp only [Finset.mem_union, Finset.mem_singleton,
        mem_ctxDom_iff, not_or] at hw
      have hwΓ : w ∉ Γ.keys :=
        fun h ↦ hw.1.2 (by rw [List.keys_append, List.mem_append]; exact Or.inl h)
      obtain ⟨bodyW, hdepW, hdenW⟩ := exists_abs_rename_sound hzt hzΓ hw.1.1 hwΓ body
      have hokW : ((⟨w, B₁⟩ :: Γ) ++ Δ).NodupKeys := List.nodupKeys_cons.mpr ⟨hw.1.2, hok⟩
      obtain ⟨body', hbody'⟩ := exists_weaken_sound n bodyW (hdepW.le.trans hle) hokW
      refine ⟨.abs w hw.1.1 hw.1.2 body', fun ρ ↦ ?_⟩
      apply AffMap.ext; funext v
      change denote body' (envUpdate ρ w B₁ v) = denote body (envUpdate ρ z B₁ v)
      rw [hbody', hdenW]
    | app hsplit hfn harg =>
      simp only [SubAffineDeriv.depth, Nat.add_le_add_iff_right, max_le_iff] at hle
      have hsp' := hsplit.weaken_left hok
      obtain ⟨hfn', hhfn'⟩ := exists_weaken_sound n hfn hle.1 hsp'.nodup_left
      exact ⟨.app hsp' hfn' harg, fun ρ ↦ by
        change (denote hfn' ρ).toFun (denote harg ρ) = (denote hfn ρ).toFun (denote harg ρ)
        rw [hhfn']⟩
    | one _ => exact ⟨.one hok, fun _ ↦ rfl⟩
    | zero _ => exact ⟨.zero hok, fun _ ↦ rfl⟩
    | coin _ => exact ⟨.coin hok, fun _ ↦ rfl⟩
    | ite hsplit hc hu hv =>
      simp only [SubAffineDeriv.depth, Nat.add_le_add_iff_right, max_le_iff] at hle
      have hsp' := hsplit.weaken_left hok
      obtain ⟨hc', hhc'⟩ := exists_weaken_sound n hc hle.1 hsp'.nodup_left
      exact ⟨.ite hsp' hc' hu hv, fun ρ ↦ by
        change (semSpace _).mix (denote hc' ρ) (denote hu ρ) (denote hv ρ) =
          (semSpace _).mix (denote hc ρ) (denote hu ρ) (denote hv ρ)
        rw [hhc']⟩

/-- Substitution soundness on proof-relevant sub-affine derivations:
substituting `d_r : Δ ⊢ r : A` for `x` in `d : Θ ⊢ t : B` (with `Θ ~ (x:A)::Γ`, `Γ, Δ = Θ'`)
yields a derivation `d' : Θ' ⊢ t[r/x] : B` with `denote d' ρ = denote d (ρ[x ↦ denote d_r ρ])`. -/
private theorem exists_subst_sound [Cslib.HasFresh Var] :
    ∀ (n : ℕ) {Γ Δ Θ Θ' : Ctx Var} {x : Var} {t r : Term Var} {A B : Ty}
      (d : SubAffineDeriv Var Θ t B),
      d.depth ≤ n →
      Θ.Perm (⟨x, A⟩ :: Γ) →
      CtxSplit Γ Δ Θ' →
      (dr : SubAffineDeriv Var Δ r A) →
      ∃ d' : SubAffineDeriv Var Θ' (Term.subst t x r) B,
        ∀ ρ, denote d' ρ = denote d (envUpdate ρ x A (denote dr ρ))
  | 0, _, _, _, _, _, _, _, _, _, d, hle, _, _, _ => by
    cases d <;> simp [SubAffineDeriv.depth] at hle
  | n + 1, Γ, Δ, Θ, Θ', x, t, r, A, B, d, hle, hp, hsplit, dr => by
    cases d with
    | @var _ y _ hok hmem =>
      have hcons : (⟨x, A⟩ :: Γ).NodupKeys := (List.perm_nodupKeys hp).mp hok
      have hmem' : ⟨y, B⟩ ∈ ⟨x, A⟩ :: Γ := hp.subset hmem
      rcases List.mem_cons.mp hmem' with hEq | htl
      · cases hEq
        have hok' : (Δ ++ Γ).NodupKeys :=
          (List.perm_nodupKeys (hsplit.2.trans List.perm_append_comm)).mp hsplit.1
        obtain ⟨dw, hdw⟩ := exists_weaken_sound dr.depth dr le_rfl hok'
        obtain ⟨dp, hdp⟩ := exists_perm_sound dw (List.perm_append_comm.trans hsplit.2.symm)
        have hsub : r = Term.subst (Term.fvar x) x r := by simp
        refine ⟨hsub ▸ dp, fun ρ ↦ ?_⟩
        rw [denote_cast, hdp, hdw]
        change denote dr ρ = envUpdate ρ x A (denote dr ρ) x A
        rw [envUpdate_self]
      · have hne : x ≠ y := by
          rintro rfl
          exact (List.nodupKeys_cons.mp hcons).1 (List.mem_keys.mpr ⟨B, htl⟩)
        have hsub : Term.fvar y = Term.subst (Term.fvar y) x r := by simp [hne]
        refine ⟨hsub ▸ SubAffineDeriv.var hsplit.1
          (hsplit.2.symm.subset (List.mem_append_left Δ htl)), fun ρ ↦ ?_⟩
        rw [denote_cast]
        exact (envUpdate_ne_var ρ (Ne.symm hne) A B _).symm
    | @abs _ bodyTerm B₁ B₂ z hzt hzΘ body =>
      simp only [SubAffineDeriv.depth, Nat.add_le_add_iff_right] at hle
      obtain ⟨w, hw⟩ := Cslib.HasFresh.fresh_exists
        (bodyTerm.fv ∪ r.fv ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom Θ ∪
          Cslib.LambdaCalculus.LocallyNameless.Context.dom Θ' ∪ {x, z})
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        mem_ctxDom_iff, not_or] at hw
      have hwx : w ≠ x := hw.2.1
      have hwΘ : w ∉ Θ.keys := hw.1.1.2
      have hwΘ' : w ∉ Θ'.keys := hw.1.2
      have hwt : w ∉ bodyTerm.fv := hw.1.1.1.1
      have hwr : w ∉ r.fv := hw.1.1.1.2
      obtain ⟨bodyW, hdepW, hdenW⟩ := exists_abs_rename_sound hzt hzΘ hwt hwΘ body
      have hpermW : (⟨w, B₁⟩ :: Θ).Perm (⟨x, A⟩ :: ⟨w, B₁⟩ :: Γ) :=
        (hp.cons _).trans (List.Perm.swap _ _ Γ)
      have hsplitW : CtxSplit (⟨w, B₁⟩ :: Γ) Δ (⟨w, B₁⟩ :: Θ') :=
        ⟨List.nodupKeys_cons.mpr ⟨hwΘ', hsplit.1⟩, hsplit.2.cons _⟩
      obtain ⟨body', hbody'⟩ := exists_subst_sound n bodyW (hdepW.le.trans hle) hpermW hsplitW dr
      have hsub_open : Term.subst (Term.open' bodyTerm (Term.fvar w)) x r =
          Term.open' (Term.subst bodyTerm x r) (Term.fvar w) :=
        Term.subst_open_var bodyTerm r (Ne.symm hwx) dr.lc
      have hw_sub : w ∉ (Term.subst bodyTerm x r).fv := by
        intro hmem
        have := Term.fv_subst_subset bodyTerm x r hmem
        simp only [Finset.mem_union, Finset.mem_erase] at this
        rcases this with ⟨_, h1⟩ | h2
        · exact hwt h1
        · exact hwr h2
      refine ⟨.abs w hw_sub hwΘ' (hsub_open ▸ body'), fun ρ ↦ ?_⟩
      apply AffMap.ext; funext v
      change denote (hsub_open ▸ body') (envUpdate ρ w B₁ v) =
        denote body (envUpdate (envUpdate ρ x A (denote dr ρ)) z B₁ v)
      have hdr_eq : denote dr (envUpdate ρ w B₁ v) = denote dr ρ := by
        refine denote_congr dr fun y C hy ↦ ?_
        have hyw : y ≠ w := by
          intro h
          subst h
          have hyΔ : y ∈ Δ.keys := List.mem_keys.mpr ⟨C, hy⟩
          exact hwΘ' ((hsplit.2.map Sigma.fst).symm.subset
            (by rw [List.map_append, List.mem_append]; exact Or.inr hyΔ))
        exact envUpdate_ne_var ρ hyw B₁ C v
      rw [denote_cast, hbody', hdr_eq, envUpdate_comm ρ hwx, hdenW]
    | @app S₁ S₂ _ fn arg C₁ _ hsp hfn harg =>
      simp only [SubAffineDeriv.depth, Nat.add_le_add_iff_right, max_le_iff] at hle
      rcases hsp.extract_mem hp with
        ⟨S₁', hS₁', hx2, hsp'⟩ | ⟨S₂', hS₂', hx1, hsp'⟩
      · have hxarg : x ∉ arg.fv := fun hxmem ↦ hx2
          (by simpa [mem_ctxDom_iff] using harg.fv_subset hxmem)
        have hperm : Θ'.Perm ((S₁' ++ Δ) ++ S₂) :=
          hsplit.2.trans ((hsp'.2.append_right Δ).trans (by
            rw [List.append_assoc, List.append_assoc]
            exact List.Perm.append_left S₁' List.perm_append_comm))
        have hok1d : (S₁' ++ Δ).NodupKeys :=
          (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm).mp hsplit.1)).1
        obtain ⟨hfn', hhfn'⟩ := exists_subst_sound n hfn hle.1 hS₁' ⟨hok1d, List.Perm.refl _⟩ dr
        have hsub : Term.app (Term.subst fn x r) arg = Term.subst (Term.app fn arg) x r := by
          rw [Term.subst_app, Term.subst_fresh arg hxarg]
        refine ⟨hsub ▸ SubAffineDeriv.app ⟨hsplit.1, hperm⟩ hfn' harg, fun ρ ↦ ?_⟩
        have harg_eq : denote harg (envUpdate ρ x A (denote dr ρ)) = denote harg ρ :=
          denote_congr harg fun y C hy ↦
            envUpdate_ne_var ρ (fun h ↦ hx2 (by subst h; exact List.mem_keys.mpr ⟨C, hy⟩)) A C _
        rw [denote_cast]
        change (denote hfn' ρ).toFun (denote harg ρ) =
          (denote hfn _).toFun (denote harg _)
        rw [hhfn', harg_eq]
      · have hxfn : x ∉ fn.fv := fun hxmem ↦ hx1
          (by simpa [mem_ctxDom_iff] using hfn.fv_subset hxmem)
        have hperm : Θ'.Perm (S₁ ++ (S₂' ++ Δ)) :=
          hsplit.2.trans ((hsp'.2.append_right Δ).trans (by rw [List.append_assoc]))
        have hok2d : (S₂' ++ Δ).NodupKeys :=
          (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm).mp hsplit.1)).2.1
        obtain ⟨harg', hharg'⟩ := exists_subst_sound n harg hle.2 hS₂' ⟨hok2d, List.Perm.refl _⟩ dr
        have hsub : Term.app fn (Term.subst arg x r) = Term.subst (Term.app fn arg) x r := by
          rw [Term.subst_app, Term.subst_fresh fn hxfn]
        refine ⟨hsub ▸ SubAffineDeriv.app ⟨hsplit.1, hperm⟩ hfn harg', fun ρ ↦ ?_⟩
        have hfn_eq : denote hfn (envUpdate ρ x A (denote dr ρ)) = denote hfn ρ :=
          denote_congr hfn fun y C hy ↦
            envUpdate_ne_var ρ (fun h ↦ hx1 (by subst h; exact List.mem_keys.mpr ⟨C, hy⟩)) A C _
        rw [denote_cast]
        change (denote hfn ρ).toFun (denote harg' ρ) =
          (denote hfn _).toFun (denote harg _)
        rw [hharg', hfn_eq]
    | one _ => exact ⟨.one hsplit.1, fun _ ↦ rfl⟩
    | zero _ => exact ⟨.zero hsplit.1, fun _ ↦ rfl⟩
    | coin _ => exact ⟨.coin hsplit.1, fun _ ↦ rfl⟩
    | @ite S₁ S₂ _ c u v _ hsp hc hu hv =>
      simp only [SubAffineDeriv.depth, Nat.add_le_add_iff_right, max_le_iff] at hle
      rcases hsp.extract_mem hp with
        ⟨S₁', hS₁', hx2, hsp'⟩ | ⟨S₂', hS₂', hx1, hsp'⟩
      · have hxu : x ∉ u.fv := fun hxmem ↦
          hx2 (by simpa [mem_ctxDom_iff] using hu.fv_subset hxmem)
        have hxv : x ∉ v.fv := fun hxmem ↦
          hx2 (by simpa [mem_ctxDom_iff] using hv.fv_subset hxmem)
        have hperm : Θ'.Perm ((S₁' ++ Δ) ++ S₂) :=
          hsplit.2.trans ((hsp'.2.append_right Δ).trans (by
            rw [List.append_assoc, List.append_assoc]
            exact List.Perm.append_left S₁' List.perm_append_comm))
        have hok1d : (S₁' ++ Δ).NodupKeys :=
          (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm).mp hsplit.1)).1
        obtain ⟨hc', hhc'⟩ := exists_subst_sound n hc hle.1 hS₁' ⟨hok1d, List.Perm.refl _⟩ dr
        have hsub : Term.ite (Term.subst c x r) u v = Term.subst (Term.ite c u v) x r := by
          rw [Term.subst_ite, Term.subst_fresh u hxu, Term.subst_fresh v hxv]
        refine ⟨hsub ▸ SubAffineDeriv.ite ⟨hsplit.1, hperm⟩ hc' hu hv, fun ρ ↦ ?_⟩
        have hu_eq : denote hu (envUpdate ρ x A (denote dr ρ)) = denote hu ρ :=
          denote_congr hu fun y C hy ↦
            envUpdate_ne_var ρ (fun h ↦ hx2 (by subst h; exact List.mem_keys.mpr ⟨C, hy⟩)) A C _
        have hv_eq : denote hv (envUpdate ρ x A (denote dr ρ)) = denote hv ρ :=
          denote_congr hv fun y C hy ↦
            envUpdate_ne_var ρ (fun h ↦ hx2 (by subst h; exact List.mem_keys.mpr ⟨C, hy⟩)) A C _
        rw [denote_cast]
        change (semSpace _).mix (denote hc' ρ) (denote hu ρ) (denote hv ρ) =
          (semSpace _).mix (denote hc _) (denote hu _) (denote hv _)
        rw [hhc', hu_eq, hv_eq]
      · have hxc : x ∉ c.fv := fun hxmem ↦
          hx1 (by simpa [mem_ctxDom_iff] using hc.fv_subset hxmem)
        have hperm : Θ'.Perm (S₁ ++ (S₂' ++ Δ)) :=
          hsplit.2.trans ((hsp'.2.append_right Δ).trans (by rw [List.append_assoc]))
        have hok2d : (S₂' ++ Δ).NodupKeys :=
          (nodupKeys_append_iff.mp ((List.perm_nodupKeys hperm).mp hsplit.1)).2.1
        obtain ⟨hu', hhu'⟩ := exists_subst_sound n hu hle.2.1 hS₂' ⟨hok2d, List.Perm.refl _⟩ dr
        obtain ⟨hv', hhv'⟩ := exists_subst_sound n hv hle.2.2 hS₂' ⟨hok2d, List.Perm.refl _⟩ dr
        have hsub : Term.ite c (Term.subst u x r) (Term.subst v x r) =
            Term.subst (Term.ite c u v) x r := by
          rw [Term.subst_ite, Term.subst_fresh c hxc]
        refine ⟨hsub ▸ SubAffineDeriv.ite ⟨hsplit.1, hperm⟩ hc hu' hv', fun ρ ↦ ?_⟩
        have hc_eq : denote hc (envUpdate ρ x A (denote dr ρ)) = denote hc ρ :=
          denote_congr hc fun y C hy ↦
            envUpdate_ne_var ρ (fun h ↦ hx1 (by subst h; exact List.mem_keys.mpr ⟨C, hy⟩)) A C _
        rw [denote_cast]
        change (semSpace _).mix (denote hc ρ) (denote hu' ρ) (denote hv' ρ) =
          (semSpace _).mix (denote hc _) (denote hu _) (denote hv _)
        rw [hhu', hhv', hc_eq]

private theorem AffSpace.mix_half_comm (S : AffSpace) (a b : S.Carrier) :
    S.mix (1 / 2) a b = S.mix (1 / 2) b a := by
  have h1 : (1 / 2 : ℝ) * 0 + (1 - 1 / 2) * 1 = 1 / 2 := by norm_num
  calc
    S.mix (1 / 2) a b = S.mix ((1 / 2) * 0 + (1 - 1 / 2) * 1) a b := by rw [h1]
    _ = S.mix (1 / 2) (S.mix 0 a b) (S.mix 1 a b) := S.mix_param_mix _ _ _ _ _
    _ = S.mix (1 / 2) b a := by rw [S.mix_zero, S.mix_one]

private theorem sound_of_pure {Γ : Ctx Var} {t t' : Term Var} {A : Ty}
    {d : SubAffineDeriv Var Γ t A} (d' : SubAffineDeriv Var Γ t' A)
    (hden : ∀ ρ, denote d' ρ = denote d ρ) :
    (∀ u, PMF.pure t' = PMF.pure u →
      ∃ du : SubAffineDeriv Var Γ u A, ∀ ρ, denote du ρ = denote d ρ) ∧
    (∀ u₁ u₀, PMF.pure t' = halfPMF u₁ u₀ →
      ∃ (d₁ : SubAffineDeriv Var Γ u₁ A) (d₀ : SubAffineDeriv Var Γ u₀ A),
        ∀ ρ, (semSpace A).mix (1 / 2) (denote d₁ ρ) (denote d₀ ρ) = denote d ρ) := by
  refine ⟨fun u hu ↦ ?_, fun u₁ u₀ hu ↦ ?_⟩
  · have hsupp := congrArg PMF.support hu
    rw [PMF.support_pure, PMF.support_pure] at hsupp
    have heq : u = t' := (Set.mem_singleton_iff.mp (hsupp ▸ Set.mem_singleton _)).symm
    subst heq
    exact ⟨d', hden⟩
  · have hsupp := congrArg PMF.support hu
    rw [PMF.support_pure, support_halfPMF] at hsupp
    have h1 : u₁ = t' := Set.mem_singleton_iff.mp (hsupp.symm ▸ Set.mem_insert _ _)
    have h0 : u₀ = t' :=
      Set.mem_singleton_iff.mp (hsupp.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
    subst h1; subst h0
    exact ⟨d', d', fun ρ ↦ by rw [(semSpace A).mix_self, hden]⟩

private theorem sound_of_half {Γ : Ctx Var} {t t₁ t₀ : Term Var} {A : Ty}
    {d : SubAffineDeriv Var Γ t A} (hne : t₁ ≠ t₀)
    (d₁ : SubAffineDeriv Var Γ t₁ A) (d₀ : SubAffineDeriv Var Γ t₀ A)
    (hden : ∀ ρ, (semSpace A).mix (1 / 2) (denote d₁ ρ) (denote d₀ ρ) = denote d ρ) :
    (∀ u, halfPMF t₁ t₀ = PMF.pure u →
      ∃ du : SubAffineDeriv Var Γ u A, ∀ ρ, denote du ρ = denote d ρ) ∧
    (∀ u₁ u₀, halfPMF t₁ t₀ = halfPMF u₁ u₀ →
      ∃ (du₁ : SubAffineDeriv Var Γ u₁ A) (du₀ : SubAffineDeriv Var Γ u₀ A),
        ∀ ρ, (semSpace A).mix (1 / 2) (denote du₁ ρ) (denote du₀ ρ) = denote d ρ) := by
  refine ⟨fun u hu ↦ (halfPMF_ne_pure hne hu).elim, fun u₁ u₀ hu ↦ ?_⟩
  rcases halfPMF_eq_halfPMF_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨d₁, d₀, hden⟩
  · exact ⟨d₀, d₁, fun ρ ↦ by rw [(semSpace A).mix_half_comm, hden]⟩

/-- One-step subject reduction and denotational soundness for `SubAffineDeriv`:
every `Step t μ` (either Dirac `PMF.pure t'` or coin `halfPMF t₁ t₀`) produces matching
sub-affine derivations preserving `denote` in expectation. -/
private theorem subject_reduction_sound [Cslib.HasFresh Var] :
    ∀ (n : ℕ) {Γ : Ctx Var} {t : Term Var} {A : Ty} {μ : PMF (Term Var)}
      (d : SubAffineDeriv Var Γ t A), d.depth ≤ n → Step t μ →
      (∀ t', μ = PMF.pure t' →
        ∃ d' : SubAffineDeriv Var Γ t' A, ∀ ρ, denote d' ρ = denote d ρ) ∧
      (∀ t₁ t₀, μ = halfPMF t₁ t₀ →
        ∃ (d₁ : SubAffineDeriv Var Γ t₁ A) (d₀ : SubAffineDeriv Var Γ t₀ A),
          ∀ ρ, (semSpace A).mix (1 / 2) (denote d₁ ρ) (denote d₀ ρ) = denote d ρ)
  | 0, _, _, _, _, d, hle, _ => by
    cases d <;> simp [SubAffineDeriv.depth] at hle
  | n + 1, Γ, t, A, μ, d, hle, hstep => by
    cases d with
    | var _ _ | one _ | zero _ => cases hstep
    | coin hok =>
      cases hstep with
      | coin =>
        exact sound_of_half (by simp) (.one hok) (.zero hok) fun _ ↦ by
          change (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 0 = 1 / 2; norm_num
    | @abs _ bodyTerm B₁ B₂ z hzt hzΓ body =>
      simp only [SubAffineDeriv.depth, Nat.add_le_add_iff_right] at hle
      cases hstep with
      | @abs_det L _ t' hbody =>
        obtain ⟨w, hw⟩ := Cslib.HasFresh.fresh_exists
          (L ∪ bodyTerm.fv ∪ t'.fv ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ ∪ {z})
        simp only [Finset.mem_union, Finset.mem_singleton,
          mem_ctxDom_iff, not_or] at hw
        obtain ⟨bodyW, hdepW, hdenW⟩ := exists_abs_rename_sound hzt hzΓ hw.1.1.1.2 hw.1.2 body
        obtain ⟨d', hd'⟩ :=
          (subject_reduction_sound n bodyW (hdepW.le.trans hle) (hbody w hw.1.1.1.1)).1 _ rfl
        refine sound_of_pure (.abs w hw.1.1.2 hw.1.2 d') fun ρ ↦ ?_
        apply AffMap.ext; funext v; change denote d' _ = denote body _; rw [hd', hdenW]
      | @abs_coin L _ t₁ t₀ hbody =>
        obtain ⟨w, hw⟩ := Cslib.HasFresh.fresh_exists
          (L ∪ bodyTerm.fv ∪ t₁.fv ∪ t₀.fv ∪
            Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ ∪ {z})
        simp only [Finset.mem_union, Finset.mem_singleton,
          mem_ctxDom_iff, not_or] at hw
        obtain ⟨bodyW, hdepW, hdenW⟩ := exists_abs_rename_sound hzt hzΓ hw.1.1.1.1.2 hw.1.2 body
        by_cases heq10 : t₁ = t₀
        · subst heq10
          rw [halfPMF_self]
          have hpure : halfPMF (Term.open' t₁ (Term.fvar w)) (Term.open' t₁ (Term.fvar w)) =
              PMF.pure (Term.open' t₁ (Term.fvar w)) := halfPMF_self _
          obtain ⟨d', hd'⟩ :=
            (subject_reduction_sound n bodyW (hdepW.le.trans hle) (hbody w hw.1.1.1.1.1)).1 _ hpure
          refine sound_of_pure (.abs w hw.1.1.1.2 hw.1.2 d') fun ρ ↦ ?_
          apply AffMap.ext; funext v; change denote d' _ = denote body _; rw [hd', hdenW]
        · obtain ⟨d₁, d₀, hd10⟩ :=
            (subject_reduction_sound n bodyW (hdepW.le.trans hle) (hbody w hw.1.1.1.1.1)).2 _ _ rfl
          refine sound_of_half (fun h ↦ heq10 (Term.abs.inj h))
            (.abs w hw.1.1.1.2 hw.1.2 d₁) (.abs w hw.1.1.2 hw.1.2 d₀) fun ρ ↦ ?_
          apply AffMap.ext; funext v
          change (semSpace B₂).mix (1 / 2) (denote d₁ _) (denote d₀ _) = denote body _
          rw [hd10, hdenW]
    | @app S₁ S₂ _ fn arg B₁ _ hsplit hfn harg =>
      simp only [SubAffineDeriv.depth, Nat.add_le_add_iff_right, max_le_iff] at hle
      cases hstep with
      | @beta bodyTerm _ _ _ =>
        cases hfn with
        | abs z hzt hzS₁ body =>
          obtain ⟨w, hw⟩ := Cslib.HasFresh.fresh_exists
            (bodyTerm.fv ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom S₁ ∪ {z})
          simp only [Finset.mem_union, Finset.mem_singleton,
            mem_ctxDom_iff, not_or] at hw
          obtain ⟨bodyW, _, hdenW⟩ := exists_abs_rename_sound hzt hzS₁ hw.1.1 hw.1.2 body
          obtain ⟨d', hd'⟩ :=
            exists_subst_sound bodyW.depth bodyW le_rfl (List.Perm.refl _) hsplit harg
          have hsub_eq : Term.subst (Term.open' bodyTerm (Term.fvar w)) w arg =
              Term.open' bodyTerm arg := (Term.subst_intro bodyTerm arg hw.1.1 harg.lc).symm
          let dRes : SubAffineDeriv Var Γ (Term.open' bodyTerm arg) A := hsub_eq ▸ d'
          refine sound_of_pure dRes fun ρ ↦ ?_
          rw [show denote dRes ρ = denote d' ρ from denote_cast hsub_eq d' ρ, hd', hdenW]; rfl
      | @app_left _ _ μ' hfn_step _ =>
        have hih := subject_reduction_sound n hfn hle.1 hfn_step
        rcases hfn_step.eq_pure_or_halfPMF with ⟨fn', rfl⟩ | ⟨fn₁, fn₀, hne, rfl⟩
        · obtain ⟨d', hd'⟩ := hih.1 fn' rfl
          simp only [pmfMap_pure]
          exact sound_of_pure (.app hsplit d' harg) fun ρ ↦ by
            change (denote d' ρ).toFun (denote harg ρ) = (denote hfn ρ).toFun (denote harg ρ)
            rw [hd']
        · obtain ⟨d₁, d₀, hd10⟩ := hih.2 fn₁ fn₀ rfl
          simp only [map_halfPMF]
          exact sound_of_half (fun h ↦ hne (Term.app.inj h).1)
            (.app hsplit d₁ harg) (.app hsplit d₀ harg) fun ρ ↦
            congrArg (fun f : Sem (.arrow B₁ A) ↦ f.toFun (denote harg ρ)) (hd10 ρ)
      | @app_right _ _ μ' _ harg_step =>
        have hih := subject_reduction_sound n harg hle.2 harg_step
        rcases harg_step.eq_pure_or_halfPMF with ⟨arg', rfl⟩ | ⟨arg₁, arg₀, hne, rfl⟩
        · obtain ⟨d', hd'⟩ := hih.1 arg' rfl
          simp only [pmfMap_pure]
          exact sound_of_pure (.app hsplit hfn d') fun ρ ↦ by
            change (denote hfn ρ).toFun (denote d' ρ) = (denote hfn ρ).toFun (denote harg ρ)
            rw [hd']
        · obtain ⟨d₁, d₀, hd10⟩ := hih.2 arg₁ arg₀ rfl
          simp only [map_halfPMF]
          exact sound_of_half (fun h ↦ hne (Term.app.inj h).2)
            (.app hsplit hfn d₁) (.app hsplit hfn d₀) fun ρ ↦ by
            change (semSpace A).mix (1 / 2) ((denote hfn ρ).toFun (denote d₁ ρ))
              ((denote hfn ρ).toFun (denote d₀ ρ)) = (denote hfn ρ).toFun (denote harg ρ)
            rw [← (denote hfn ρ).map_mix, hd10]
    | @ite S₁ S₂ _ c u v _ hsplit hc hu hv =>
      simp only [SubAffineDeriv.depth, Nat.add_le_add_iff_right, max_le_iff] at hle
      cases hstep with
      | ite_one _ _ =>
        cases hc with
        | one _ =>
          have hperm : Γ.Perm (S₂ ++ S₁) := hsplit.2.trans List.perm_append_comm
          have hok : (S₂ ++ S₁).NodupKeys := (List.perm_nodupKeys hperm).mp hsplit.1
          obtain ⟨dw, hdw⟩ := exists_weaken_sound hu.depth hu le_rfl hok
          obtain ⟨dp, hdp⟩ := exists_perm_sound dw hperm.symm
          exact sound_of_pure dp fun ρ ↦ by
            rw [hdp, hdw]
            change denote hu ρ = (semSpace A).mix 1 (denote hu ρ) (denote hv ρ)
            exact ((semSpace A).mix_one _ _).symm
      | ite_zero _ _ =>
        cases hc with
        | zero _ =>
          have hperm : Γ.Perm (S₂ ++ S₁) := hsplit.2.trans List.perm_append_comm
          have hok : (S₂ ++ S₁).NodupKeys := (List.perm_nodupKeys hperm).mp hsplit.1
          obtain ⟨dw, hdw⟩ := exists_weaken_sound hv.depth hv le_rfl hok
          obtain ⟨dp, hdp⟩ := exists_perm_sound dw hperm.symm
          exact sound_of_pure dp fun ρ ↦ by
            rw [hdp, hdw]
            change denote hv ρ = (semSpace A).mix 0 (denote hu ρ) (denote hv ρ)
            exact ((semSpace A).mix_zero _ _).symm
      | @ite_cond _ _ _ μ' hc_step _ _ =>
        have hih := subject_reduction_sound n hc hle.1 hc_step
        rcases hc_step.eq_pure_or_halfPMF with ⟨c', rfl⟩ | ⟨c₁, c₀, hne, rfl⟩
        · obtain ⟨d', hd'⟩ := hih.1 c' rfl
          simp only [pmfMap_pure]
          exact sound_of_pure (.ite hsplit d' hu hv) fun ρ ↦ by
            change (semSpace A).mix (denote d' ρ) (denote hu ρ) (denote hv ρ) =
              (semSpace A).mix (denote hc ρ) (denote hu ρ) (denote hv ρ)
            rw [hd']
        · obtain ⟨d₁, d₀, hd10⟩ := hih.2 c₁ c₀ rfl
          simp only [map_halfPMF]
          exact sound_of_half (fun h ↦ hne (Term.ite.inj h).1)
            (.ite hsplit d₁ hu hv) (.ite hsplit d₀ hu hv) fun ρ ↦ by
            change (semSpace A).mix (1 / 2)
              ((semSpace A).mix (denote d₁ ρ) (denote hu ρ) (denote hv ρ))
              ((semSpace A).mix (denote d₀ ρ) (denote hu ρ) (denote hv ρ)) =
              (semSpace A).mix (denote hc ρ) (denote hu ρ) (denote hv ρ)
            rw [← (semSpace A).mix_param_mix]
            exact congrArg (fun p ↦ (semSpace A).mix p _ _) (hd10 ρ)
      | @ite_then _ _ _ μ' _ hu_step _ =>
        have hih := subject_reduction_sound n hu hle.2.1 hu_step
        rcases hu_step.eq_pure_or_halfPMF with ⟨u', rfl⟩ | ⟨u₁, u₀, hne, rfl⟩
        · obtain ⟨d', hd'⟩ := hih.1 u' rfl
          simp only [pmfMap_pure]
          exact sound_of_pure (.ite hsplit hc d' hv) fun ρ ↦ by
            change (semSpace A).mix (denote hc ρ) (denote d' ρ) (denote hv ρ) =
              (semSpace A).mix (denote hc ρ) (denote hu ρ) (denote hv ρ)
            rw [hd']
        · obtain ⟨d₁, d₀, hd10⟩ := hih.2 u₁ u₀ rfl
          simp only [map_halfPMF]
          exact sound_of_half (fun h ↦ hne (Term.ite.inj h).2.1)
            (.ite hsplit hc d₁ hv) (.ite hsplit hc d₀ hv) fun ρ ↦ by
            change (semSpace A).mix (1 / 2)
              ((semSpace A).mix (denote hc ρ) (denote d₁ ρ) (denote hv ρ))
              ((semSpace A).mix (denote hc ρ) (denote d₀ ρ) (denote hv ρ)) =
              (semSpace A).mix (denote hc ρ) (denote hu ρ) (denote hv ρ)
            rw [(semSpace A).mix_comm_mix, (semSpace A).mix_self, hd10]
      | @ite_else _ _ _ μ' _ _ hv_step =>
        have hih := subject_reduction_sound n hv hle.2.2 hv_step
        rcases hv_step.eq_pure_or_halfPMF with ⟨v', rfl⟩ | ⟨v₁, v₀, hne, rfl⟩
        · obtain ⟨d', hd'⟩ := hih.1 v' rfl
          simp only [pmfMap_pure]
          exact sound_of_pure (.ite hsplit hc hu d') fun ρ ↦ by
            change (semSpace A).mix (denote hc ρ) (denote hu ρ) (denote d' ρ) =
              (semSpace A).mix (denote hc ρ) (denote hu ρ) (denote hv ρ)
            rw [hd']
        · obtain ⟨d₁, d₀, hd10⟩ := hih.2 v₁ v₀ rfl
          simp only [map_halfPMF]
          exact sound_of_half (fun h ↦ hne (Term.ite.inj h).2.2)
            (.ite hsplit hc hu d₁) (.ite hsplit hc hu d₀) fun ρ ↦ by
            change (semSpace A).mix (1 / 2)
              ((semSpace A).mix (denote hc ρ) (denote hu ρ) (denote d₁ ρ))
              ((semSpace A).mix (denote hc ρ) (denote hu ρ) (denote d₀ ρ)) =
              (semSpace A).mix (denote hc ρ) (denote hu ρ) (denote hv ρ)
            rw [(semSpace A).mix_comm_mix, (semSpace A).mix_self, hd10]

/-- Convert `SubAffineDeriv` to `HasSubAffineType` (and hence `HasType`). -/
private theorem SubAffineDeriv.toHasSubAffineType [Cslib.HasFresh Var] :
    ∀ (n : ℕ) {Γ : Ctx Var} {t : Term Var} {A : Ty} (d : SubAffineDeriv Var Γ t A),
      d.depth ≤ n → HasSubAffineType Γ t A
  | 0, _, _, _, d, hle => by cases d <;> simp [SubAffineDeriv.depth] at hle
  | n + 1, Γ, t, A, d, hle => by
    cases d with
    | var hok hmem => exact HasSubAffineType.var hok hmem
    | @abs _ bodyTerm B₁ B₂ z hzt hzΓ body =>
      simp only [SubAffineDeriv.depth, Nat.add_le_add_iff_right] at hle
      refine HasSubAffineType.abs
        (bodyTerm.fv ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ ∪ {z}) fun w hw ↦ ?_
      simp only [Finset.mem_union, Finset.mem_singleton,
        mem_ctxDom_iff, not_or] at hw
      obtain ⟨bodyW, hdepW, _⟩ := exists_abs_rename_sound hzt hzΓ hw.1.1 hw.1.2 body
      exact SubAffineDeriv.toHasSubAffineType n bodyW (hdepW.le.trans hle)
    | app hsplit hfn harg =>
      simp only [SubAffineDeriv.depth, Nat.add_le_add_iff_right, max_le_iff] at hle
      exact HasSubAffineType.app hsplit
        (SubAffineDeriv.toHasSubAffineType n hfn hle.1)
        (SubAffineDeriv.toHasSubAffineType n harg hle.2)
    | one hok => exact HasSubAffineType.one hok
    | zero hok => exact HasSubAffineType.zero hok
    | coin hok => exact HasSubAffineType.coin hok
    | ite hsplit hc hu hv =>
      simp only [SubAffineDeriv.depth, Nat.add_le_add_iff_right, max_le_iff] at hle
      exact HasSubAffineType.ite hsplit
        (SubAffineDeriv.toHasSubAffineType n hc hle.1)
        (SubAffineDeriv.toHasSubAffineType n hu hle.2.1)
        (SubAffineDeriv.toHasSubAffineType n hv hle.2.2)

end SubAffineDerivSection

/-! ### Derivation-Independent Base-Type Normal-Form Semantics `semBool` -/

section BaseTypeSemantics

variable {Var : Type u} [Cslib.HasFresh Var]

/-- Deterministic normalizing distribution for any strongly normalizing term `u`, chosen via
well-founded recursion on `SN BaseRed u`. -/
private noncomputable def detNorm (u : Term Var)
    (hsn : Relation.SN (BaseRed (Var := Var)) u) : PMF (Term Var) :=
  hsn.recOn fun a _ ih ↦
    @dite _ (∃ μ, Step a μ) (Classical.dec _)
      (fun h ↦
        let μ := Classical.choose h
        have hstep : Step a μ := Classical.choose_spec h
        μ.bind fun b ↦
          @dite _ (b ∈ μ.support) (Classical.dec _)
            (fun hb ↦ ih b ⟨μ, hstep, hb⟩)
            (fun _ ↦ PMF.pure b))
      (fun _ ↦ PMF.pure a)

omit [Cslib.HasFresh Var] in
private theorem detNorm_eq_pure_of_normal {u : Term Var}
    (hsn : Relation.SN (BaseRed (Var := Var)) u)
    (hn : Relation.Normal (BaseRed (Var := Var)) u) :
    detNorm u hsn = PMF.pure u := by
  classical
  cases hsn with
  | intro _ h =>
    have hno : ¬ ∃ μ, Step u μ := by
      rintro ⟨μ, hs⟩
      exact (normal_baseRel_iff _ _).mp hn μ hs
    simp [detNorm, hno]

private theorem detNorm_spec [DecidableEq Var] (u : Term Var)
    (hsn : Relation.SN (BaseRed (Var := Var)) u) :
    IsNormalDist (Step (Var := Var)) (detNorm u hsn) ∧
    DistSteps (Step (Var := Var)) (PMF.pure u) (detNorm u hsn) ∧
    (∀ d : SubAffineDeriv Var [] u Ty.bool,
      denote d defaultEnv = ((detNorm u hsn) Term.one).toReal) := by
  classical
  induction hsn with
  | intro a hacc ih =>
    by_cases h : ∃ μ, Step a μ
    · let μ := Classical.choose h
      have hstep : Step a μ := Classical.choose_spec h
      have hdef : detNorm a (Acc.intro a hacc) =
          μ.bind (fun b ↦ if hb : b ∈ μ.support then detNorm b (hacc b ⟨μ, hstep, hb⟩)
            else PMF.pure b) := by
        simp [detNorm, h, μ]
      rw [hdef]
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rw [PMF.mem_support_bind_iff] at hc
        obtain ⟨b, hb, hcb⟩ := hc
        simp only [hb, ↓reduceDIte] at hcb
        exact (ih b ⟨μ, hstep, hb⟩).1 c hcb
      · refine (DistSteps.single hstep).trans ?_
        conv_lhs => rw [← PMF.bind_pure μ]
        refine DistSteps.bind_right hstep.support_finite fun b hb ↦ ?_
        simp only [hb, ↓reduceDIte]
        exact (ih b ⟨μ, hstep, hb⟩).2.1
      · intro d
        have hsr := subject_reduction_sound d.depth d le_rfl hstep
        rcases hstep.eq_pure_or_halfPMF with ⟨b, hμ⟩ | ⟨b₁, b₀, _, hμ⟩
        · obtain ⟨db, hdb⟩ := hsr.1 b hμ
          have hb : b ∈ μ.support := by rw [hμ]; simp
          have hbind_eq : μ.bind (fun x ↦
              if hx : x ∈ μ.support then detNorm x (hacc x ⟨μ, hstep, hx⟩)
              else PMF.pure x) = detNorm b (hacc b ⟨μ, hstep, hb⟩) := by
            simp [hμ]
          rw [hbind_eq, ← hdb, (ih b ⟨μ, hstep, hb⟩).2.2 db]
        · obtain ⟨d₁, d₀, hd10⟩ := hsr.2 b₁ b₀ hμ
          have hb₁ : b₁ ∈ μ.support := by rw [hμ]; simp
          have hb₀ : b₀ ∈ μ.support := by rw [hμ]; simp
          have hbind_apply : (μ.bind (fun x ↦
              if hx : x ∈ μ.support then detNorm x (hacc x ⟨μ, hstep, hx⟩)
              else PMF.pure x)) Term.one =
              (1 / 2 : ENNReal) * detNorm b₁ (hacc b₁ ⟨μ, hstep, hb₁⟩) Term.one +
              (1 / 2 : ENNReal) * detNorm b₀ (hacc b₀ ⟨μ, hstep, hb₀⟩) Term.one := by
            have h1 : (μ.bind (fun x ↦
                if hx : x ∈ μ.support then detNorm x (hacc x ⟨μ, hstep, hx⟩)
                else PMF.pure x)) Term.one =
                ((halfPMF b₁ b₀).bind (fun x ↦
                  if hx : x ∈ μ.support then detNorm x (hacc x ⟨μ, hstep, hx⟩)
                  else PMF.pure x)) Term.one := by
              congr 1
              exact congrArg (fun ν : PMF (Term Var) ↦ ν.bind _) hμ
            rw [h1, bind_halfPMF_apply]
            simp only [hb₁, hb₀, ↓reduceDIte]
          rw [hbind_apply, ENNReal.toReal_add
            (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _))
            (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _)),
            ENNReal.toReal_mul, ENNReal.toReal_mul]
          have hhalf : ((1 / 2 : ENNReal)).toReal = (1 / 2 : ℝ) := by norm_num
          rw [hhalf, ← (ih b₁ ⟨μ, hstep, hb₁⟩).2.2 d₁, ← (ih b₀ ⟨μ, hstep, hb₀⟩).2.2 d₀]
          have hmix := (hd10 defaultEnv).symm
          change denote d defaultEnv = (1 / 2 : ℝ) * denote d₁ defaultEnv +
            (1 - 1 / 2) * denote d₀ defaultEnv at hmix
          linarith
    · have hdef : detNorm a (Acc.intro a hacc) = PMF.pure a := by simp [detNorm, h]
      have hnorm : Relation.Normal (BaseRed (Var := Var)) a := by
        rw [normal_baseRel_iff]
        intro μ hs; exact h ⟨μ, hs⟩
      rw [hdef]
      refine ⟨fun x hx ↦ by rw [PMF.mem_support_pure_iff] at hx; subst hx; exact hnorm, .refl, ?_⟩
      intro d
      have hsimple : HasType [] a Ty.bool :=
        (SubAffineDeriv.toHasSubAffineType d.depth d le_rfl).toSimple
      rcases canonical_bool hsimple hnorm with rfl | rfl
      · cases d
        change (1 : ℝ) = (PMF.pure Term.one Term.one).toReal
        simp
      · cases d
        have hne : (Term.one : Term Var) ≠ Term.zero := by simp
        change (0 : ℝ) = (PMF.pure Term.zero Term.one).toReal
        simp [PMF.pure_apply, hne]

/-- Canonical normal-form distribution for closed sub-affine terms of type `𝔹`. -/
noncomputable def semBool (u : Term Var) : PMF (Term Var) :=
  @dite _ (HasSubAffineType [] u Ty.bool) (Classical.dec _)
    (fun h ↦ detNorm u h.sn)
    (fun _ ↦ PMF.pure u)

/-- `semBool u` is a normal-form distribution for any closed sub-affine `u : 𝔹`. -/
theorem semBool_normal {u : Term Var} (hu : HasSubAffineType [] u Ty.bool) :
    IsNormalDist (Step (Var := Var)) (semBool u) := by
  classical
  simp only [semBool, hu, ↓reduceDIte]
  exact (detNorm_spec u hu.sn).1

/-- `PMF.pure u` reduces to `semBool u`. -/
theorem semBool_steps {u : Term Var} (hu : HasSubAffineType [] u Ty.bool) :
    DistSteps (Step (Var := Var)) (PMF.pure u) (semBool u) := by
  classical
  simp only [semBool, hu, ↓reduceDIte]
  exact (detNorm_spec u hu.sn).2.1

/-- Support of `semBool u` lies inside `{1, 0}`. -/
theorem semBool_support_subset {u : Term Var} (hu : HasSubAffineType [] u Ty.bool) :
    (semBool u).support ⊆ ({Term.one, Term.zero} : Set (Term Var)) := by
  intro b hb
  have hnorm := semBool_normal hu b hb
  have htyped : HasSubAffineType [] b Ty.bool :=
    DistSteps.preserves_pred
      (P := fun x ↦ HasSubAffineType [] x Ty.bool)
      (fun _ _ hx ⟨_, hs, hm⟩ ↦ hx.subject_reduction hs hm)
      (fun x hx ↦ by rw [PMF.mem_support_pure_iff] at hx; subst hx; exact hu)
      (semBool_steps hu) b hb
  exact canonical_bool htyped.toSimple hnorm

omit [Cslib.HasFresh Var] in
/-- Two `PMF`s supported on `{1, 0}` with equal real mass at `1` are identical. -/
private theorem pmf_eq_of_support_bool {P Q : PMF (Term Var)}
    (hP : P.support ⊆ ({Term.one, Term.zero} : Set (Term Var)))
    (hQ : Q.support ⊆ ({Term.one, Term.zero} : Set (Term Var)))
    (h1 : (P Term.one).toReal = (Q Term.one).toReal) : P = Q := by
  classical
  have hP1 : P Term.one = Q Term.one :=
    (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top P _) (PMF.apply_ne_top Q _)).mp h1
  have hsum : ∀ (R : PMF (Term Var)),
      R.support ⊆ ({Term.one, Term.zero} : Set (Term Var)) →
      R Term.one + R Term.zero = 1 := by
    intro R hR
    have hts : (∑' x, R x) = ∑ x ∈ ({Term.one, Term.zero} : Finset (Term Var)), R x := by
      refine tsum_eq_sum fun x hx ↦ ?_
      rw [PMF.apply_eq_zero_iff]
      intro hmem
      have := hR hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rcases this with rfl | rfl
      · exact hx.1 rfl
      · exact hx.2 rfl
    rw [PMF.tsum_coe] at hts
    have hne : (Term.one : Term Var) ≠ Term.zero := by simp
    rw [Finset.sum_pair hne] at hts
    exact hts.symm
  have hPsum := hsum P hP
  have hQsum := hsum Q hQ
  have hP0 : P Term.zero = Q Term.zero := by
    have hEq : P Term.one + P Term.zero = P Term.one + Q Term.zero := by
      rw [hPsum, ← hQsum, hP1]
    exact (ENNReal.add_right_inj (PMF.apply_ne_top P Term.one)).mp hEq
  ext x
  by_cases hx1 : x = Term.one
  · subst hx1; exact hP1
  · by_cases hx0 : x = Term.zero
    · subst hx0; exact hP0
    · have hpz : P x = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro hm
        rcases hP hm with rfl | rfl
        · exact hx1 rfl
        · exact hx0 rfl
      have hqz : Q x = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro hm
        rcases hQ hm with rfl | rfl
        · exact hx1 rfl
        · exact hx0 rfl
      rw [hpz, hqz]

/-- One-step invariance of `semBool` under `Step`: `μ.bind semBool = semBool u`. -/
theorem semBool_step {u : Term Var} {μ : PMF (Term Var)}
    (hu : HasSubAffineType [] u Ty.bool) (hstep : Step u μ) :
    μ.bind semBool = semBool u := by
  classical
  obtain ⟨d⟩ := hasSubAffineType_nonempty_deriv hu
  have hden_u : denote d defaultEnv = ((semBool u) Term.one).toReal := by
    simp only [semBool, hu, ↓reduceDIte]
    exact (detNorm_spec u hu.sn).2.2 d
  have hsr := subject_reduction_sound d.depth d le_rfl hstep
  have hsupp_bind : (μ.bind semBool).support ⊆ ({Term.one, Term.zero} : Set (Term Var)) := by
    intro b hb
    rw [PMF.mem_support_bind_iff] at hb
    obtain ⟨v, hv, hbv⟩ := hb
    exact semBool_support_subset (hu.subject_reduction hstep hv) hbv
  refine pmf_eq_of_support_bool hsupp_bind (semBool_support_subset hu) ?_
  rcases hstep.eq_pure_or_halfPMF with ⟨v, rfl⟩ | ⟨v₁, v₀, _, rfl⟩
  · obtain ⟨dv, hdv⟩ := hsr.1 v rfl
    have hv : HasSubAffineType [] v Ty.bool := hu.subject_reduction hstep (by simp)
    have hden_v : denote dv defaultEnv = ((semBool v) Term.one).toReal := by
      simp only [semBool, hv, ↓reduceDIte]
      exact (detNorm_spec v hv.sn).2.2 dv
    rw [PMF.pure_bind, ← hden_v, hdv, hden_u]
  · obtain ⟨d₁, d₀, hd10⟩ := hsr.2 v₁ v₀ rfl
    have hv₁ : HasSubAffineType [] v₁ Ty.bool := hu.subject_reduction hstep (by simp)
    have hv₀ : HasSubAffineType [] v₀ Ty.bool := hu.subject_reduction hstep (by simp)
    have hden₁ : denote d₁ defaultEnv = ((semBool v₁) Term.one).toReal := by
      simp only [semBool, hv₁, ↓reduceDIte]; exact (detNorm_spec v₁ hv₁.sn).2.2 d₁
    have hden₀ : denote d₀ defaultEnv = ((semBool v₀) Term.one).toReal := by
      simp only [semBool, hv₀, ↓reduceDIte]; exact (detNorm_spec v₀ hv₀.sn).2.2 d₀
    rw [bind_halfPMF_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hhalf : ((1 / 2 : ENNReal)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hhalf, ← hden₁, ← hden₀, ← hden_u]
    have hmix := hd10 defaultEnv
    change (1 / 2 : ℝ) * denote d₁ defaultEnv + (1 - 1 / 2) * denote d₀ defaultEnv =
      denote d defaultEnv at hmix
    linarith

/-- Invariance of `semBool` under `ConvexStep`. -/
theorem semBool_convexStep {u : Term Var} {ν : PMF (Term Var)}
    (hu : HasSubAffineType [] u Ty.bool) (h : ConvexStep (Step (Var := Var)) u ν) :
    ν.bind semBool = semBool u := by
  obtain ⟨n, w, μ, hμ, rfl⟩ := h
  rw [PMF.bind_bind]
  calc
    w.bind (fun i ↦ (μ i).bind semBool) = w.bind (fun _ ↦ semBool u) := by
      refine pmfBind_congr fun i hi ↦ ?_
      rcases hμ i hi with hEq | hstep
      · rw [hEq, PMF.pure_bind]
      · exact semBool_step hu hstep
    _ = semBool u := by simp

/-- Invariance of `semBool` under `DistStep`. -/
theorem semBool_distStep {D D' : PMF (Term Var)}
    (hD : ∀ u ∈ D.support, HasSubAffineType [] u Ty.bool)
    (h : DistStep (Step (Var := Var)) D D') :
    D'.bind semBool = D.bind semBool := by
  obtain ⟨κ, hκ, rfl⟩ := h
  rw [PMF.bind_bind]
  exact pmfBind_congr fun u hu ↦ semBool_convexStep (hD u hu) (hκ u hu)

/-- Invariance of `semBool` under arbitrary `DistSteps` reductions on closed sub-affine terms of
type `𝔹`. -/
theorem semBool_distSteps {D D' : PMF (Term Var)}
    (hD : ∀ u ∈ D.support, HasSubAffineType [] u Ty.bool)
    (h : DistSteps (Step (Var := Var)) D D') :
    D'.bind semBool = D.bind semBool := by
  induction h with
  | refl => rfl
  | @tail B C hAB hBC ih =>
    have hB : ∀ u ∈ B.support, HasSubAffineType [] u Ty.bool :=
      DistSteps.preserves_pred (fun _ _ hu ⟨_, hs, hm⟩ ↦ hu.subject_reduction hs hm) hD hAB
    rw [semBool_distStep hB hBC, ih]

/-- On normal distributions of closed sub-affine terms of type `𝔹`, `bind semBool` is the
identity. -/
theorem semBool_eq_self_of_normal {D : PMF (Term Var)}
    (hD : ∀ u ∈ D.support, HasSubAffineType [] u Ty.bool)
    (hnorm : IsNormalDist (Step (Var := Var)) D) :
    D.bind semBool = D := by
  calc
    D.bind semBool = D.bind PMF.pure := by
      refine pmfBind_congr fun u hu ↦ ?_
      simp only [semBool, hD u hu, ↓reduceDIte]
      exact detNorm_eq_pure_of_normal (hD u hu).sn (hnorm u hu)
    _ = D := by simp

end BaseTypeSemantics

end Papers.arxiv_2106_06633
