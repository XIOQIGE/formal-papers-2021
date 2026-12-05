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

public import Papers.arxiv_2106_06633.SubAffineSemantics

import Mathlib.Tactic.NormNum

/-! # Computational Confluence of Sub-Affine $\lambda_\circ$ (Section 4)

Formalizes Section 4 (`sec:subaffine`) of Romero and Díaz-Caro (`arXiv:2106.06633`):

1. **Syntactic non-confluence example** (L263–293): the sub-affine typed term
   `(λx. λy. if y then x else not x) ○` reduces to two distinct normal-form distributions
   `[(1/2, λy. if y then 0 else 1), (1/2, λy. if y then 1 else 0)]` and
   `[(1/4, λy. if y then b₁ else b₂)]`, yet applying either distribution to `0` or `1` yields
   the fair coin distribution `[(1/2, 1), (1/2, 0)]`.
2. **Elimination contexts** `C^A` (`C := ◊ | C v`, L294–298) and **computational equivalence**
   `D₁ ≡ D₂` (**Definition 4.1**, L301–309).
3. **Theorem 4.4** (`thm:confmodulo`, L323–326): if `⊢ t : A` in the sub-affine calculus and
   `t` reduces to `D₁` and to `D₂`, then `D₁ ≡ D₂` (proved together with the stronger statement
   that *every* pair of normalizing reductions under any `C^A` yields identical `PMF`s).

## Main definitions

* `ElimCtx`, `ElimCtx.plug`, `ElimCtx.WellFormed`, `IsElimCtx`: elimination contexts `C^A`.
* `CompEquiv`: computational equivalence `D₁ ≡ D₂` at type `A` (Definition 4.1).
* `notTerm`, `subAffineExampleTerm`, `subAffineLeftDist`, `subAffineRightDist`: Section 4
  running example.

## Main results

* `subAffineExampleTerm_hasSubAffineType`: `(λx. λy. if y then x else not x) ○` is sub-affine
  typable with type `𝔹 → 𝔹`.
* `not_probConfluent_subAffine`: sub-affine $\lambda_\circ$ is not syntactically confluent.
* `subAffine_computational_confluence`: **Theorem 4.4** (`thm:confmodulo`).
* `subAffine_compEquiv_forall_paths`: stronger all-paths computational confluence.
* `subAffine_theorem_nonvacuity`: joint non-vacuity witness on `subAffineExampleTerm`.
-/

public section

namespace Papers.arxiv_2106_06633

universe u

section EliminationContexts

variable {Var : Type u}

/-- Elimination contexts `C := ◊ | C v` (Section 4, L295–298). -/
inductive ElimCtx (Var : Type u) : Type u
  /-- Placeholder `◊`. -/
  | hole : ElimCtx Var
  /-- Context application `C v`. -/
  | app (ctx : ElimCtx Var) (arg : Term Var) : ElimCtx Var

namespace ElimCtx

/-- Plugging a term `t` into an elimination context: `C⟨t⟩ = C[t/◊]`. -/
@[expose] def plug : ElimCtx Var → Term Var → Term Var
  | hole, t => t
  | app C v, t => Term.app (plug C t) v

/-- Well-formedness of an elimination context: every argument `v` is a closed normal term. -/
@[expose] def WellFormed [DecidableEq Var] : ElimCtx Var → Prop
  | hole => True
  | app C v => WellFormed C ∧ Term.Closed v ∧ Relation.Normal (BaseRed (Var := Var)) v

/-- Plugging preserves one-step `Step` reduction when `C` is well-formed. -/
theorem step_plug [DecidableEq Var] {C : ElimCtx Var} (hC : WellFormed C)
    {t : Term Var} {μ : PMF (Term Var)} (h : Step t μ) :
    Step (C.plug t) (pmfMap C.plug μ) := by
  induction C generalizing t μ with
  | hole => simpa [plug] using h
  | app C v ih =>
    rcases hC with ⟨hCw, ⟨hlcv, _⟩, _⟩
    have hstep := Step.app_left (ih hCw h) hlcv
    simpa [plug, pmfMap_comp, Function.comp_def] using hstep

/-- Plugging preserves multi-step `DistSteps` reduction on finitely-supported distributions. -/
theorem distSteps_plug [DecidableEq Var] [Cslib.HasFresh Var] {C : ElimCtx Var}
    (hC : WellFormed C) {D D' : PMF (Term Var)} (hD : D.support.Finite)
    (h : DistSteps (Step (Var := Var)) D D') :
    DistSteps (Step (Var := Var)) (pmfMap C.plug D) (pmfMap C.plug D') :=
  DistSteps.map (P := fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (fun _ _ hs ↦ hs.support_finite) C.plug (fun _ _ _ hs ↦ step_plug hC hs) hD
    (fun _ _ ↦ trivial) h

end ElimCtx

/-- An elimination context of type `A`, written `C^A` (Section 4, L298): `C` is well-formed
(arguments are closed normal terms) and for all `⊢_s t : A`, `⊢_s C⟨t⟩ : 𝔹`. -/
@[expose] def IsElimCtx [DecidableEq Var] (A : Ty) (C : ElimCtx Var) : Prop :=
  C.WellFormed ∧ ∀ t : Term Var, HasSubAffineType [] t A → HasSubAffineType [] (C.plug t) Ty.bool

/-- **Definition 4.1** (L301–309): Computational equivalence `D₁ ≡ D₂` at type `A`.
For two distributions `D₁` and `D₂` of closed sub-affine terms of type `A`, `D₁ ≡ D₂` holds iff
for every elimination context `C^A`, there exist normalizing reduction targets `N₁ t` from
`C⟨t⟩` (for `t ∈ D₁.support`) and `N₂ r` from `C⟨r⟩` (for `r ∈ D₂.support`) whose induced
distributions `D₁.bind N₁` and `D₂.bind N₂` coincide (`PMF` equality `~`). -/
@[expose] def CompEquiv [DecidableEq Var] (A : Ty) (D₁ D₂ : PMF (Term Var)) : Prop :=
  (∀ t ∈ D₁.support, HasSubAffineType [] t A) ∧
  (∀ r ∈ D₂.support, HasSubAffineType [] r A) ∧
  ∀ C : ElimCtx Var, IsElimCtx A C →
    ∃ (N₁ N₂ : Term Var → PMF (Term Var)),
      (∀ t ∈ D₁.support,
        DistSteps (Step (Var := Var)) (PMF.pure (C.plug t)) (N₁ t) ∧
        IsNormalDist (Step (Var := Var)) (N₁ t)) ∧
      (∀ r ∈ D₂.support,
        DistSteps (Step (Var := Var)) (PMF.pure (C.plug r)) (N₂ r) ∧
        IsNormalDist (Step (Var := Var)) (N₂ r)) ∧
      D₁.bind N₁ = D₂.bind N₂

/-! ### Theorem 4.4 (`thm:confmodulo`): Computational Confluence of Sub-Affine $\lambda_\circ$ -/

section Theorem44

variable [DecidableEq Var] [Cslib.HasFresh Var]

/-- **Stronger all-paths computational confluence** for sub-affine $\lambda_\circ$:
if `⊢_s t : A` and `t` reduces to `D₁` and `D₂`, then for every elimination context `C^A` and
**any** choice of normalizing reductions `C⟨tᵢ⟩ ⇝* N₁ tᵢ` and `C⟨rⱼ⟩ ⇝* N₂ rⱼ`, the resulting
distributions `D₁.bind N₁` and `D₂.bind N₂` are both equal to `semBool (C⟨t⟩)`. -/
theorem subAffine_compEquiv_forall_paths {t : Term Var} {A : Ty} {D₁ D₂ : PMF (Term Var)}
    (ht : HasSubAffineType [] t A)
    (h1 : DistSteps (Step (Var := Var)) (PMF.pure t) D₁)
    (h2 : DistSteps (Step (Var := Var)) (PMF.pure t) D₂)
    {C : ElimCtx Var} (hC : IsElimCtx A C)
    {N₁ N₂ : Term Var → PMF (Term Var)}
    (hN₁ : ∀ u ∈ D₁.support,
      DistSteps (Step (Var := Var)) (PMF.pure (C.plug u)) (N₁ u) ∧
      IsNormalDist (Step (Var := Var)) (N₁ u))
    (hN₂ : ∀ r ∈ D₂.support,
      DistSteps (Step (Var := Var)) (PMF.pure (C.plug r)) (N₂ r) ∧
      IsNormalDist (Step (Var := Var)) (N₂ r)) :
    D₁.bind N₁ = D₂.bind N₂ := by
  have hD₁_typed : ∀ u ∈ D₁.support, HasSubAffineType [] u A :=
    DistSteps.preserves_pred (fun _ _ hu ⟨_, hs, hm⟩ ↦ hu.subject_reduction hs hm)
      (fun u hu ↦ by rw [PMF.mem_support_pure_iff] at hu; subst hu; exact ht) h1
  have hD₂_typed : ∀ r ∈ D₂.support, HasSubAffineType [] r A :=
    DistSteps.preserves_pred (fun _ _ hr ⟨_, hs, hm⟩ ↦ hr.subject_reduction hs hm)
      (fun r hr ↦ by rw [PMF.mem_support_pure_iff] at hr; subst hr; exact ht) h2
  have hN₁_eq : ∀ u ∈ D₁.support, N₁ u = semBool (C.plug u) := by
    intro u hu
    have hCu : HasSubAffineType [] (C.plug u) Ty.bool := hC.2 u (hD₁_typed u hu)
    have hCu_supp : ∀ x ∈ (PMF.pure (C.plug u)).support, HasSubAffineType [] x Ty.bool := by
      intro x hx; rw [PMF.mem_support_pure_iff] at hx; subst hx; exact hCu
    have hN₁_typed : ∀ x ∈ (N₁ u).support, HasSubAffineType [] x Ty.bool :=
      DistSteps.preserves_pred (fun _ _ hx ⟨_, hs, hm⟩ ↦ hx.subject_reduction hs hm)
        hCu_supp (hN₁ u hu).1
    calc
      N₁ u = (N₁ u).bind semBool := (semBool_eq_self_of_normal hN₁_typed (hN₁ u hu).2).symm
      _ = (PMF.pure (C.plug u)).bind semBool := semBool_distSteps hCu_supp (hN₁ u hu).1
      _ = semBool (C.plug u) := PMF.pure_bind _ _
  have hN₂_eq : ∀ r ∈ D₂.support, N₂ r = semBool (C.plug r) := by
    intro r hr
    have hCr : HasSubAffineType [] (C.plug r) Ty.bool := hC.2 r (hD₂_typed r hr)
    have hCr_supp : ∀ x ∈ (PMF.pure (C.plug r)).support, HasSubAffineType [] x Ty.bool := by
      intro x hx; rw [PMF.mem_support_pure_iff] at hx; subst hx; exact hCr
    have hN₂_typed : ∀ x ∈ (N₂ r).support, HasSubAffineType [] x Ty.bool :=
      DistSteps.preserves_pred (fun _ _ hx ⟨_, hs, hm⟩ ↦ hx.subject_reduction hs hm)
        hCr_supp (hN₂ r hr).1
    calc
      N₂ r = (N₂ r).bind semBool := (semBool_eq_self_of_normal hN₂_typed (hN₂ r hr).2).symm
      _ = (PMF.pure (C.plug r)).bind semBool := semBool_distSteps hCr_supp (hN₂ r hr).1
      _ = semBool (C.plug r) := PMF.pure_bind _ _
  have hCt_supp : ∀ x ∈ (PMF.pure (C.plug t)).support, HasSubAffineType [] x Ty.bool := by
    intro x hx; rw [PMF.mem_support_pure_iff] at hx; subst hx; exact hC.2 t ht
  have hplug1 : DistSteps (Step (Var := Var)) (PMF.pure (C.plug t)) (pmfMap C.plug D₁) := by
    simpa [pmfMap_pure] using
      ElimCtx.distSteps_plug hC.1 (by rw [PMF.support_pure]; exact Set.finite_singleton t) h1
  have hplug2 : DistSteps (Step (Var := Var)) (PMF.pure (C.plug t)) (pmfMap C.plug D₂) := by
    simpa [pmfMap_pure] using
      ElimCtx.distSteps_plug hC.1 (by rw [PMF.support_pure]; exact Set.finite_singleton t) h2
  calc
    D₁.bind N₁ = D₁.bind (fun u ↦ semBool (C.plug u)) := pmfBind_congr hN₁_eq
    _ = (pmfMap C.plug D₁).bind semBool := (bind_pmfMap D₁ C.plug semBool).symm
    _ = (PMF.pure (C.plug t)).bind semBool := semBool_distSteps hCt_supp hplug1
    _ = (pmfMap C.plug D₂).bind semBool := (semBool_distSteps hCt_supp hplug2).symm
    _ = D₂.bind (fun r ↦ semBool (C.plug r)) := bind_pmfMap D₂ C.plug semBool
    _ = D₂.bind N₂ := (pmfBind_congr hN₂_eq).symm

/-- **Theorem 4.4 (Computational confluence)** (`thm:confmodulo`, L323–326):
let `⊢ t : A` in the sub-affine calculus. If `t` reduces to the distribution `D₁` and to the
distribution `D₂`, then `D₁ ≡ D₂`. -/
theorem subAffine_computational_confluence {t : Term Var} {A : Ty} {D₁ D₂ : PMF (Term Var)}
    (ht : HasSubAffineType [] t A)
    (h1 : DistSteps (Step (Var := Var)) (PMF.pure t) D₁)
    (h2 : DistSteps (Step (Var := Var)) (PMF.pure t) D₂) :
    CompEquiv A D₁ D₂ := by
  have hD₁_typed : ∀ u ∈ D₁.support, HasSubAffineType [] u A :=
    DistSteps.preserves_pred (fun _ _ hu ⟨_, hs, hm⟩ ↦ hu.subject_reduction hs hm)
      (fun u hu ↦ by rw [PMF.mem_support_pure_iff] at hu; subst hu; exact ht) h1
  have hD₂_typed : ∀ r ∈ D₂.support, HasSubAffineType [] r A :=
    DistSteps.preserves_pred (fun _ _ hr ⟨_, hs, hm⟩ ↦ hr.subject_reduction hs hm)
      (fun r hr ↦ by rw [PMF.mem_support_pure_iff] at hr; subst hr; exact ht) h2
  refine ⟨hD₁_typed, hD₂_typed, fun C hC ↦ ?_⟩
  refine ⟨fun u ↦ semBool (C.plug u), fun r ↦ semBool (C.plug r), ?_, ?_, ?_⟩
  · intro u hu
    have hCu := hC.2 u (hD₁_typed u hu)
    exact ⟨semBool_steps hCu, semBool_normal hCu⟩
  · intro r hr
    have hCr := hC.2 r (hD₂_typed r hr)
    exact ⟨semBool_steps hCr, semBool_normal hCr⟩
  · exact subAffine_compEquiv_forall_paths ht h1 h2 hC
      (fun u hu ↦ ⟨semBool_steps (hC.2 u (hD₁_typed u hu)),
        semBool_normal (hC.2 u (hD₁_typed u hu))⟩)
      (fun r hr ↦ ⟨semBool_steps (hC.2 r (hD₂_typed r hr)),
        semBool_normal (hC.2 r (hD₂_typed r hr))⟩)

omit [Cslib.HasFresh Var] in
/-- `CompEquiv A` is symmetric. -/
theorem CompEquiv.symm {A : Ty} {D₁ D₂ : PMF (Term Var)} (h : CompEquiv A D₁ D₂) :
    CompEquiv A D₂ D₁ := by
  rcases h with ⟨h1, h2, hC⟩
  refine ⟨h2, h1, fun C hCA ↦ ?_⟩
  obtain ⟨N₁, N₂, hN₁, hN₂, heq⟩ := hC C hCA
  exact ⟨N₂, N₁, hN₂, hN₁, heq.symm⟩

/-- `CompEquiv A` is transitive on well-typed distributions. -/
theorem CompEquiv.trans {A : Ty} {D₁ D₂ D₃ : PMF (Term Var)}
    (h12 : CompEquiv A D₁ D₂) (h23 : CompEquiv A D₂ D₃) :
    CompEquiv A D₁ D₃ := by
  rcases h12 with ⟨hD1, hD2, hC12⟩
  rcases h23 with ⟨_, hD3, hC23⟩
  refine ⟨hD1, hD3, fun C hCA ↦ ?_⟩
  obtain ⟨N₁, N₂, hN₁, hN₂, heq12⟩ := hC12 C hCA
  obtain ⟨N₂', N₃, hN₂', hN₃, heq23⟩ := hC23 C hCA
  have hmid : D₂.bind N₂ = D₂.bind N₂' := by
    refine pmfBind_congr fun u hu ↦ ?_
    have hCu := hCA.2 u (hD2 u hu)
    have hCu_supp : ∀ x ∈ (PMF.pure (C.plug u)).support, HasSubAffineType [] x Ty.bool := by
      intro x hx; rw [PMF.mem_support_pure_iff] at hx; subst hx; exact hCu
    have hN2_eq : N₂ u = semBool (C.plug u) := by
      have ht2 := DistSteps.preserves_pred
        (fun _ _ hx ⟨_, hs, hm⟩ ↦ hx.subject_reduction hs hm) hCu_supp (hN₂ u hu).1
      calc N₂ u = (N₂ u).bind semBool := (semBool_eq_self_of_normal ht2 (hN₂ u hu).2).symm
        _ = (PMF.pure (C.plug u)).bind semBool := semBool_distSteps hCu_supp (hN₂ u hu).1
        _ = semBool (C.plug u) := PMF.pure_bind _ _
    have hN2'_eq : N₂' u = semBool (C.plug u) := by
      have ht2' := DistSteps.preserves_pred
        (fun _ _ hx ⟨_, hs, hm⟩ ↦ hx.subject_reduction hs hm) hCu_supp (hN₂' u hu).1
      calc N₂' u = (N₂' u).bind semBool := (semBool_eq_self_of_normal ht2' (hN₂' u hu).2).symm
        _ = (PMF.pure (C.plug u)).bind semBool := semBool_distSteps hCu_supp (hN₂' u hu).1
        _ = semBool (C.plug u) := PMF.pure_bind _ _
    rw [hN2_eq, hN2'_eq]
  exact ⟨N₁, N₃, hN₁, hN₃, heq12.trans (hmid.trans heq23)⟩

end Theorem44

/-! ### Section 4 Example: Syntactically Divergent yet Computationally Equivalent (L263–293) -/

section SubAffineExample

/-- Boolean negation `not = λx. if x then 0 else 1` (Section 4, L263). -/
@[expose] def notTerm : Term ℕ :=
  Term.abs (Term.ite (Term.bvar 0) Term.zero Term.one)

/-- `λy. if y then a else b`. -/
@[expose] def branchBody (a b : Term ℕ) : Term ℕ :=
  Term.abs (Term.ite (Term.bvar 0) a b)

/-- Section 4 running example term `(λx. λy. if y then x else not x) ○` (L267). -/
@[expose] def subAffineExampleTerm : Term ℕ :=
  Term.app
    (Term.abs (Term.abs (Term.ite (Term.bvar 0) (Term.bvar 1) (Term.app notTerm (Term.bvar 1)))))
    Term.coin

/-- Left normal-form distribution (L276–279):
`[(1/2, λy. if y then 0 else 1), (1/2, λy. if y then 1 else 0)]`. -/
@[expose] noncomputable def subAffineLeftDist : PMF (Term ℕ) :=
  halfPMF (branchBody Term.one Term.zero) (branchBody Term.zero Term.one)

/-- Right normal-form distribution (L281–287):
`[(1/4, λy. if y then 0 else 0), (1/4, λy. if y then 0 else 1),
  (1/4, λy. if y then 1 else 0), (1/4, λy. if y then 1 else 1)]`. -/
@[expose] noncomputable def subAffineRightDist : PMF (Term ℕ) :=
  (halfPMF Term.one Term.zero).bind fun a ↦
    pmfMap (fun b ↦ branchBody a b) (halfPMF Term.one Term.zero)

private theorem notTerm_hasSubAffineType :
    HasSubAffineType [] notTerm (.arrow Ty.bool Ty.bool) := by
  refine HasSubAffineType.abs ∅ fun x _ ↦ ?_
  have hok : ([⟨x, Ty.bool⟩] : Ctx ℕ).NodupKeys := by simp
  have hsp : CtxSplit [⟨x, Ty.bool⟩] [] [⟨x, Ty.bool⟩] := CtxSplit.nil_right hok
  simp only [Term.open'_ite, Term.open'_bvar, Term.open'_zero,
    Term.open'_one, ↓reduceIte]
  exact HasSubAffineType.ite hsp (HasSubAffineType.var hok (by simp))
    (HasSubAffineType.zero List.nodupKeys_nil) (HasSubAffineType.one List.nodupKeys_nil)

/-- The Section 4 example term `(λx. λy. if y then x else not x) ○` is sub-affine typable
with type `𝔹 → 𝔹`. -/
theorem subAffineExampleTerm_hasSubAffineType :
    HasSubAffineType [] subAffineExampleTerm (.arrow Ty.bool Ty.bool) := by
  refine HasSubAffineType.app (CtxSplit.nil_right List.nodupKeys_nil) ?_
    (HasSubAffineType.coin List.nodupKeys_nil)
  refine HasSubAffineType.abs ∅ fun x _ ↦ ?_
  simp only [Term.open'_abs, Term.openRec_ite, Term.openRec_app, Term.openRec_bvar,
    show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  have hnot_open : Term.openRec 1 (Term.fvar x) notTerm = notTerm :=
    Term.openRec_lc notTerm_hasSubAffineType.lc 1 (Term.fvar x)
  rw [hnot_open]
  refine HasSubAffineType.abs {x} fun y hy ↦ ?_
  have hyx : y ≠ x := by simpa using hy
  have hnot_open0 : Term.open' notTerm (Term.fvar y) = notTerm :=
    Term.open'_lc notTerm_hasSubAffineType.lc (Term.fvar y)
  simp only [Term.open'_ite, Term.open'_bvar, Term.open'_fvar, Term.open'_app,
    ↓reduceIte, hnot_open0]
  have hok : ([⟨y, Ty.bool⟩, ⟨x, Ty.bool⟩] : Ctx ℕ).NodupKeys := by simp [hyx]
  have hsp : CtxSplit [⟨y, Ty.bool⟩] [⟨x, Ty.bool⟩] [⟨y, Ty.bool⟩, ⟨x, Ty.bool⟩] :=
    ⟨hok, List.Perm.refl _⟩
  have hokx : ([⟨x, Ty.bool⟩] : Ctx ℕ).NodupKeys := by simp
  have hoky : ([⟨y, Ty.bool⟩] : Ctx ℕ).NodupKeys := by simp
  have hsp_not : CtxSplit [] [⟨x, Ty.bool⟩] [⟨x, Ty.bool⟩] := ⟨hokx, List.Perm.refl _⟩
  exact HasSubAffineType.ite hsp
    (HasSubAffineType.var hoky (by simp))
    (HasSubAffineType.var hokx (by simp))
    (HasSubAffineType.app hsp_not notTerm_hasSubAffineType (HasSubAffineType.var hokx (by simp)))

private theorem lc_notTerm : Term.LC notTerm := notTerm_hasSubAffineType.lc

private theorem lc_subAffineAbs :
    Term.LC (Term.abs (Term.abs
      (Term.ite (Term.bvar 0) (Term.bvar 1) (Term.app notTerm (Term.bvar 1))))) := by
  have h := subAffineExampleTerm_hasSubAffineType.lc
  cases h with
  | app hfn _ => exact hfn

private theorem normal_branchBody_bool {a b : Term ℕ}
    (ha : a = Term.one ∨ a = Term.zero) (hb : b = Term.one ∨ b = Term.zero) :
    Relation.Normal (BaseRed (Var := ℕ)) (branchBody a b) := by
  have hna : Relation.Normal (BaseRed (Var := ℕ)) a := by
    rcases ha with rfl | rfl
    · exact normal_one
    · exact normal_zero
  have hnb : Relation.Normal (BaseRed (Var := ℕ)) b := by
    rcases hb with rfl | rfl
    · exact normal_one
    · exact normal_zero
  have hfv : 0 ∉ (Term.ite (Term.bvar 0) a b).fv := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  refine normal_abs_of_fresh hfv ?_
  rw [normal_baseRel_iff] at hna hnb ⊢
  have hoa : Term.open' a (Term.fvar 0) = a := by rcases ha with rfl | rfl <;> rfl
  have hob : Term.open' b (Term.fvar 0) = b := by rcases hb with rfl | rfl <;> rfl
  intro μ hs
  simp only [Term.open'_ite, Term.open'_bvar, ↓reduceIte, hoa, hob] at hs
  cases hs with
  | ite_cond h1 _ _ => cases h1
  | ite_then _ h2 _ => exact hna _ h2
  | ite_else _ _ h3 => exact hnb _ h3

private theorem step_not_one :
    Step (Term.app notTerm Term.one) (PMF.pure (Term.ite Term.one Term.zero Term.one)) := by
  simpa [notTerm] using Step.beta lc_notTerm Term.LC.one

private theorem step_not_zero :
    Step (Term.app notTerm Term.zero) (PMF.pure (Term.ite Term.zero Term.zero Term.one)) := by
  simpa [notTerm] using Step.beta lc_notTerm Term.LC.zero

/-- Left branch of the Section 4 example (L268–279). -/
theorem subAffine_example_left :
    DistSteps (Step (Var := ℕ)) (PMF.pure subAffineExampleTerm) subAffineLeftDist := by
  let fn := Term.abs (Term.abs
    (Term.ite (Term.bvar 0) (Term.bvar 1) (Term.app notTerm (Term.bvar 1))))
  have h1 : DistSteps (Step (Var := ℕ)) (PMF.pure subAffineExampleTerm)
      (pmfMap (fun r ↦ Term.app fn r) (halfPMF Term.one Term.zero)) := by
    rw [halfPMF_one_zero_eq_coinPMF]
    exact DistSteps.single (Step.app_right lc_subAffineAbs Step.coin)
  refine h1.trans ?_
  have hbind := DistSteps.pmfMap_to_pmfMap
    (halfPMF_support_finite (Term.one : Term ℕ) Term.zero)
    (Step := Step (Var := ℕ))
    (f := fun r ↦ Term.app fn r)
    (g := fun r ↦ if r = Term.one then branchBody Term.one Term.zero
      else branchBody Term.zero Term.one)
    (fun r hr ↦ by
      rw [support_halfPMF] at hr
      rcases hr with rfl | rfl
      · have hnot_o := Term.openRec_lc lc_notTerm 1 Term.one
        have hb : Step (Term.app fn Term.one)
            (PMF.pure (branchBody Term.one (Term.app notTerm Term.one))) := by
          simpa [fn, branchBody, hnot_o] using
            Step.beta lc_subAffineAbs Term.LC.one
        have hs1 : Step (branchBody Term.one (Term.app notTerm Term.one))
            (PMF.pure (branchBody Term.one (Term.ite Term.one Term.zero Term.one))) := by
          refine Step.abs_det ∅ fun y _ ↦ ?_
          have hno := Term.open'_lc lc_notTerm (Term.fvar y)
          simp only [Term.open'_ite, Term.open'_bvar,
            Term.open'_one, Term.open'_zero, Term.open'_app, ↓reduceIte, hno]
          have hst := Step.ite_else (Term.LC.fvar y) Term.LC.one step_not_one
          simpa [pmfMap_pure] using hst
        have hs2 : Step (branchBody Term.one (Term.ite Term.one Term.zero Term.one))
            (PMF.pure (branchBody Term.one Term.zero)) := by
          refine Step.abs_det ∅ fun y _ ↦ ?_
          simp only [Term.open'_ite, Term.open'_bvar,
            Term.open'_one, Term.open'_zero, ↓reduceIte]
          have hst := Step.ite_else (Term.LC.fvar y) Term.LC.one
            (Step.ite_one Term.LC.zero Term.LC.one)
          simpa [pmfMap_pure] using hst
        simp only [↓reduceIte]
        exact ((DistSteps.single hb).trans (DistSteps.single hs1)).trans (DistSteps.single hs2)
      · have hnot_o := Term.openRec_lc lc_notTerm 1 Term.zero
        have hb : Step (Term.app fn Term.zero)
            (PMF.pure (branchBody Term.zero (Term.app notTerm Term.zero))) := by
          simpa [fn, branchBody, hnot_o] using
            Step.beta lc_subAffineAbs Term.LC.zero
        have hs1 : Step (branchBody Term.zero (Term.app notTerm Term.zero))
            (PMF.pure (branchBody Term.zero (Term.ite Term.zero Term.zero Term.one))) := by
          refine Step.abs_det ∅ fun y _ ↦ ?_
          have hno := Term.open'_lc lc_notTerm (Term.fvar y)
          simp only [Term.open'_ite, Term.open'_bvar,
            Term.open'_one, Term.open'_zero, Term.open'_app, ↓reduceIte, hno]
          have hst := Step.ite_else (Term.LC.fvar y) Term.LC.zero step_not_zero
          simpa [pmfMap_pure] using hst
        have hs2 : Step (branchBody Term.zero (Term.ite Term.zero Term.zero Term.one))
            (PMF.pure (branchBody Term.zero Term.one)) := by
          refine Step.abs_det ∅ fun y _ ↦ ?_
          simp only [Term.open'_ite, Term.open'_bvar,
            Term.open'_one, Term.open'_zero, ↓reduceIte]
          have hst := Step.ite_else (Term.LC.fvar y) Term.LC.zero
            (Step.ite_zero Term.LC.zero Term.LC.one)
          simpa [pmfMap_pure] using hst
        have hne : (Term.zero : Term ℕ) ≠ Term.one := by simp
        simp only [hne, ↓reduceIte]
        exact ((DistSteps.single hb).trans (DistSteps.single hs1)).trans (DistSteps.single hs2))
  have hEq : pmfMap (fun (r : Term ℕ) ↦ if r = Term.one then branchBody Term.one Term.zero
      else branchBody Term.zero Term.one) (halfPMF Term.one Term.zero) = subAffineLeftDist := by
    rw [map_halfPMF]
    have hne : (Term.zero : Term ℕ) ≠ Term.one := by simp
    simp [hne, subAffineLeftDist]
  rwa [hEq] at hbind

/-- Right branch of the Section 4 example (L274, L281–287). -/
theorem subAffine_example_right :
    DistSteps (Step (Var := ℕ)) (PMF.pure subAffineExampleTerm) subAffineRightDist := by
  have hnot_oc := Term.openRec_lc lc_notTerm 1 Term.coin
  have hbeta : Step subAffineExampleTerm
      (PMF.pure (branchBody Term.coin (Term.app notTerm Term.coin))) := by
    simpa [subAffineExampleTerm, branchBody, hnot_oc] using
      Step.beta lc_subAffineAbs Term.LC.coin
  have hcoin1 : Step (branchBody Term.coin (Term.app notTerm Term.coin))
      (halfPMF (branchBody Term.one (Term.app notTerm Term.coin))
        (branchBody Term.zero (Term.app notTerm Term.coin))) := by
    refine Step.abs_coin ∅ fun y _ ↦ ?_
    have hno := Term.open'_lc lc_notTerm (Term.fvar y)
    simp only [Term.open'_ite, Term.open'_bvar, Term.open'_coin,
      Term.open'_one, Term.open'_zero, Term.open'_app, ↓reduceIte, hno]
    have hst := Step.ite_then (Term.LC.fvar y) Step.coin (Term.LC.app lc_notTerm Term.LC.coin)
    simpa [pmfMap_coinPMF] using hst
  have h12 : DistSteps (Step (Var := ℕ)) (PMF.pure subAffineExampleTerm)
      (pmfMap (fun a ↦ branchBody a (Term.app notTerm Term.coin))
        (halfPMF Term.one Term.zero)) := by
    simpa [map_halfPMF] using (DistSteps.single hbeta).trans (DistSteps.single hcoin1)
  refine h12.trans ?_
  refine DistSteps.pmfMap_to_bind (halfPMF_support_finite Term.one Term.zero) fun a ha ↦ ?_
  rw [support_halfPMF] at ha
  have hlca : Term.LC a := by
    rcases ha with rfl | rfl
    · exact Term.LC.one
    · exact Term.LC.zero
  have hcoin2 : Step (branchBody a (Term.app notTerm Term.coin))
      (halfPMF (branchBody a (Term.app notTerm Term.one))
        (branchBody a (Term.app notTerm Term.zero))) := by
    refine Step.abs_coin ∅ fun y _ ↦ ?_
    have hno := Term.open'_lc lc_notTerm (Term.fvar y)
    have hoa := Term.open'_lc hlca (Term.fvar y)
    simp only [Term.open'_ite, Term.open'_bvar, Term.open'_coin,
      Term.open'_one, Term.open'_zero, Term.open'_app, ↓reduceIte, hno, hoa]
    have hst := Step.ite_else (Term.LC.fvar y) hlca (Step.app_right lc_notTerm Step.coin)
    simpa [pmfMap_coinPMF] using hst
  have hstep2 : DistSteps (Step (Var := ℕ))
      (PMF.pure (branchBody a (Term.app notTerm Term.coin)))
      (pmfMap (fun b ↦ branchBody a (Term.app notTerm b)) (halfPMF Term.one Term.zero)) := by
    simpa [map_halfPMF] using DistSteps.single hcoin2
  refine hstep2.trans ?_
  have hstep3 := DistSteps.pmfMap_to_pmfMap
    (halfPMF_support_finite (Term.one : Term ℕ) Term.zero)
    (Step := Step (Var := ℕ))
    (f := fun b ↦ branchBody a (Term.app notTerm b))
    (g := fun b ↦ if b = Term.one then branchBody a Term.zero
      else branchBody a Term.one)
    (fun b hb ↦ by
      rw [support_halfPMF] at hb
      rcases hb with rfl | rfl
      · have hs1 : Step (branchBody a (Term.app notTerm Term.one))
            (PMF.pure (branchBody a (Term.ite Term.one Term.zero Term.one))) := by
          refine Step.abs_det ∅ fun y _ ↦ ?_
          have hno := Term.open'_lc lc_notTerm (Term.fvar y)
          have hoa := Term.open'_lc hlca (Term.fvar y)
          simp only [Term.open'_ite, Term.open'_bvar,
            Term.open'_one, Term.open'_zero, Term.open'_app, ↓reduceIte, hno, hoa]
          simpa [pmfMap_pure] using Step.ite_else (Term.LC.fvar y) hlca step_not_one
        have hs2 : Step (branchBody a (Term.ite Term.one Term.zero Term.one))
            (PMF.pure (branchBody a Term.zero)) := by
          refine Step.abs_det ∅ fun y _ ↦ ?_
          have hoa := Term.open'_lc hlca (Term.fvar y)
          simp only [Term.open'_ite, Term.open'_bvar,
            Term.open'_one, Term.open'_zero, ↓reduceIte, hoa]
          simpa [pmfMap_pure] using Step.ite_else (Term.LC.fvar y) hlca
            (Step.ite_one Term.LC.zero Term.LC.one)
        simp only [↓reduceIte]
        exact (DistSteps.single hs1).trans (DistSteps.single hs2)
      · have hs1 : Step (branchBody a (Term.app notTerm Term.zero))
            (PMF.pure (branchBody a (Term.ite Term.zero Term.zero Term.one))) := by
          refine Step.abs_det ∅ fun y _ ↦ ?_
          have hno := Term.open'_lc lc_notTerm (Term.fvar y)
          have hoa := Term.open'_lc hlca (Term.fvar y)
          simp only [Term.open'_ite, Term.open'_bvar,
            Term.open'_one, Term.open'_zero, Term.open'_app, ↓reduceIte, hno, hoa]
          simpa [pmfMap_pure] using Step.ite_else (Term.LC.fvar y) hlca step_not_zero
        have hs2 : Step (branchBody a (Term.ite Term.zero Term.zero Term.one))
            (PMF.pure (branchBody a Term.one)) := by
          refine Step.abs_det ∅ fun y _ ↦ ?_
          have hoa := Term.open'_lc hlca (Term.fvar y)
          simp only [Term.open'_ite, Term.open'_bvar,
            Term.open'_one, Term.open'_zero, ↓reduceIte, hoa]
          simpa [pmfMap_pure] using Step.ite_else (Term.LC.fvar y) hlca
            (Step.ite_zero Term.LC.zero Term.LC.one)
        have hne : (Term.zero : Term ℕ) ≠ Term.one := by simp
        simp only [hne, ↓reduceIte]
        exact (DistSteps.single hs1).trans (DistSteps.single hs2))
  have hswap : pmfMap (fun (b : Term ℕ) ↦ if b = Term.one then branchBody a Term.zero
      else branchBody a Term.one) (halfPMF Term.one Term.zero) =
      pmfMap (fun b ↦ branchBody a b) (halfPMF Term.one Term.zero) := by
    rw [map_halfPMF, map_halfPMF]
    have hne : (Term.zero : Term ℕ) ≠ Term.one := by simp
    simp only [↓reduceIte, hne]
    exact halfPMF_comm _ _
  rwa [hswap] at hstep3

/-- Both normal-form distributions of the Section 4 example are normal. -/
theorem subAffineLeftDist_normal : IsNormalDist (Step (Var := ℕ)) subAffineLeftDist := by
  intro t ht
  rw [subAffineLeftDist, support_halfPMF] at ht
  rcases ht with rfl | rfl
  · exact normal_branchBody_bool (Or.inl rfl) (Or.inr rfl)
  · exact normal_branchBody_bool (Or.inr rfl) (Or.inl rfl)

/-- The right distribution of the Section 4 example is normal. -/
theorem subAffineRightDist_normal : IsNormalDist (Step (Var := ℕ)) subAffineRightDist := by
  intro t ht
  rw [subAffineRightDist, PMF.mem_support_bind_iff] at ht
  obtain ⟨a, ha, ht⟩ := ht
  rw [mem_support_pmfMap_iff] at ht
  obtain ⟨b, hb, rfl⟩ := ht
  rw [support_halfPMF] at ha hb
  exact normal_branchBody_bool ha hb

/-- The two normal-form distributions of the Section 4 example are syntactically distinct
(mass on `λy. if y then 0 else 0` is `0 ≠ 1/4`). -/
theorem subAffineLeftDist_ne_subAffineRightDist :
    subAffineLeftDist ≠ subAffineRightDist := by
  intro h
  have hval := congrArg (fun D : PMF (Term ℕ) ↦ D (branchBody Term.zero Term.zero)) h
  have hl : subAffineLeftDist (branchBody Term.zero Term.zero) = 0 := by
    rw [subAffineLeftDist, halfPMF_apply]
    have h1 : branchBody Term.zero Term.zero ≠ branchBody Term.one Term.zero := by
      simp [branchBody]
    have h2 : branchBody Term.zero Term.zero ≠ branchBody Term.zero Term.one := by
      simp [branchBody]
    simp [h1, h2]
  have hr : subAffineRightDist (branchBody Term.zero Term.zero) ≠ 0 := by
    rw [← PMF.mem_support_iff, subAffineRightDist, PMF.mem_support_bind_iff]
    refine ⟨Term.zero, by simp, ?_⟩
    rw [mem_support_pmfMap_iff]
    exact ⟨Term.zero, by simp, rfl⟩
  exact hr (hval.symm.trans hl)

/-- **Syntactic non-confluence of sub-affine $\lambda_\circ$** (Section 4, L262–292):
there exists a closed sub-affine typed term reducing to two distinct normal-form distributions
that have no common reduct. -/
theorem not_probConfluent_subAffine :
    ∃ (t : Term ℕ) (A : Ty) (D₁ D₂ : PMF (Term ℕ)),
      HasSubAffineType [] t A ∧
      DistSteps (Step (Var := ℕ)) (PMF.pure t) D₁ ∧
      DistSteps (Step (Var := ℕ)) (PMF.pure t) D₂ ∧
      ¬ ∃ ν, DistSteps (Step (Var := ℕ)) D₁ ν ∧ DistSteps (Step (Var := ℕ)) D₂ ν := by
  refine ⟨subAffineExampleTerm, .arrow Ty.bool Ty.bool, subAffineLeftDist, subAffineRightDist,
    subAffineExampleTerm_hasSubAffineType, subAffine_example_left, subAffine_example_right, ?_⟩
  rintro ⟨ν, h1, h2⟩
  have e1 : ν = subAffineLeftDist := DistSteps.eq_of_normal subAffineLeftDist_normal h1
  have e2 : ν = subAffineRightDist := DistSteps.eq_of_normal subAffineRightDist_normal h2
  exact subAffineLeftDist_ne_subAffineRightDist (e1.symm.trans e2)

/-- Applying both Section 4 normal-form distributions to `0` or to `1` yields the fair coin
distribution `[(1/2, 1), (1/2, 0)]` (Section 4, L292). -/
theorem subAffine_example_eval_bool :
    DistSteps (Step (Var := ℕ)) (pmfMap (fun t ↦ Term.app t Term.one) subAffineLeftDist) coinPMF ∧
    DistSteps (Step (Var := ℕ)) (pmfMap (fun t ↦ Term.app t Term.one) subAffineRightDist) coinPMF ∧
    DistSteps (Step (Var := ℕ)) (pmfMap (fun t ↦ Term.app t Term.zero) subAffineLeftDist) coinPMF ∧
    DistSteps (Step (Var := ℕ))
      (pmfMap (fun t ↦ Term.app t Term.zero) subAffineRightDist) coinPMF := by
  have hlc_branch : ∀ {a b : Term ℕ}, Term.LC a → Term.LC b → Term.LC (branchBody a b) := by
    intro a b ha hb
    refine Term.LC.abs ∅ fun y _ ↦ ?_
    have hoa := Term.open'_lc ha (Term.fvar y)
    have hob := Term.open'_lc hb (Term.fvar y)
    simpa [branchBody, hoa, hob] using Term.LC.ite (Term.LC.fvar y) ha hb
  have happ1 : ∀ {a b : Term ℕ}, Term.LC a → Term.LC b →
      DistSteps (Step (Var := ℕ)) (PMF.pure (Term.app (branchBody a b) Term.one)) (PMF.pure a) := by
    intro a b ha hb
    have h1 : Step (Term.app (branchBody a b) Term.one) (PMF.pure (Term.ite Term.one a b)) := by
      have hoa := Term.open'_lc ha Term.one
      have hob := Term.open'_lc hb Term.one
      simpa [branchBody, hoa, hob] using Step.beta (hlc_branch ha hb) Term.LC.one
    exact (DistSteps.single h1).trans (DistSteps.single (Step.ite_one ha hb))
  have happ0 : ∀ {a b : Term ℕ}, Term.LC a → Term.LC b →
      DistSteps (Step (Var := ℕ))
        (PMF.pure (Term.app (branchBody a b) Term.zero)) (PMF.pure b) := by
    intro a b ha hb
    have h1 : Step (Term.app (branchBody a b) Term.zero) (PMF.pure (Term.ite Term.zero a b)) := by
      have hoa := Term.open'_lc ha Term.zero
      have hob := Term.open'_lc hb Term.zero
      simpa [branchBody, hoa, hob] using Step.beta (hlc_branch ha hb) Term.LC.zero
    exact (DistSteps.single h1).trans (DistSteps.single (Step.ite_zero ha hb))
  have hL1 : DistSteps (Step (Var := ℕ))
      (pmfMap (fun t ↦ Term.app t Term.one) subAffineLeftDist) coinPMF := by
    rw [subAffineLeftDist, map_halfPMF, ← PMF.bind_pure (halfPMF _ _)]
    have h := DistSteps.bind_right
      (halfPMF_support_finite (Term.app (branchBody Term.one Term.zero) Term.one)
        (Term.app (branchBody Term.zero Term.one) Term.one))
      (Step := Step (Var := ℕ))
      (f := PMF.pure)
      (g := fun u ↦ if u = Term.app (branchBody Term.one Term.zero) Term.one
        then PMF.pure Term.one else PMF.pure Term.zero)
      (fun u hu ↦ by
        rw [support_halfPMF] at hu
        rcases hu with rfl | rfl
        · simp only [↓reduceIte]; exact happ1 Term.LC.one Term.LC.zero
        · have hne : Term.app (branchBody Term.zero Term.one) Term.one ≠
              Term.app (branchBody Term.one Term.zero) Term.one := by simp [branchBody]
          simp only [hne, ↓reduceIte]; exact happ1 Term.LC.zero Term.LC.one)
    have heq : (halfPMF (Term.app (branchBody Term.one Term.zero) Term.one)
        (Term.app (branchBody Term.zero Term.one) Term.one)).bind
        (fun u ↦ if u = Term.app (branchBody Term.one Term.zero) Term.one
          then PMF.pure Term.one else PMF.pure Term.zero) = coinPMF (Var := ℕ) := by
      ext x
      have hne : Term.app (branchBody Term.zero Term.one) Term.one ≠
          Term.app (branchBody Term.one Term.zero) Term.one := by simp [branchBody]
      rw [bind_halfPMF_apply, coinPMF_apply]
      simp [hne, PMF.pure_apply]
    rwa [heq] at h
  have hL0 : DistSteps (Step (Var := ℕ))
      (pmfMap (fun t ↦ Term.app t Term.zero) subAffineLeftDist) coinPMF := by
    rw [subAffineLeftDist, map_halfPMF, ← PMF.bind_pure (halfPMF _ _)]
    have h := DistSteps.bind_right
      (halfPMF_support_finite (Term.app (branchBody Term.one Term.zero) Term.zero)
        (Term.app (branchBody Term.zero Term.one) Term.zero))
      (Step := Step (Var := ℕ))
      (f := PMF.pure)
      (g := fun u ↦ if u = Term.app (branchBody Term.one Term.zero) Term.zero
        then PMF.pure Term.zero else PMF.pure Term.one)
      (fun u hu ↦ by
        rw [support_halfPMF] at hu
        rcases hu with rfl | rfl
        · simp only [↓reduceIte]; exact happ0 Term.LC.one Term.LC.zero
        · have hne : Term.app (branchBody Term.zero Term.one) Term.zero ≠
              Term.app (branchBody Term.one Term.zero) Term.zero := by simp [branchBody]
          simp only [hne, ↓reduceIte]; exact happ0 Term.LC.zero Term.LC.one)
    have heq : (halfPMF (Term.app (branchBody Term.one Term.zero) Term.zero)
        (Term.app (branchBody Term.zero Term.one) Term.zero)).bind
        (fun u ↦ if u = Term.app (branchBody Term.one Term.zero) Term.zero
          then PMF.pure Term.zero else PMF.pure Term.one) = coinPMF (Var := ℕ) := by
      ext x
      have hne : Term.app (branchBody Term.zero Term.one) Term.zero ≠
          Term.app (branchBody Term.one Term.zero) Term.zero := by simp [branchBody]
      rw [bind_halfPMF_apply, coinPMF_apply]
      simp [hne, PMF.pure_apply, add_comm]
    rwa [heq] at h
  have hR1 : DistSteps (Step (Var := ℕ))
      (pmfMap (fun t ↦ Term.app t Term.one) subAffineRightDist) coinPMF := by
    rw [subAffineRightDist, pmfMap_bind]
    have h := DistSteps.bind_right (halfPMF_support_finite (Term.one : Term ℕ) Term.zero)
      (Step := Step (Var := ℕ))
      (f := fun a ↦ pmfMap (fun t ↦ Term.app t Term.one)
        (pmfMap (fun b ↦ branchBody a b) (halfPMF Term.one Term.zero)))
      (g := fun a ↦ PMF.pure a)
      (fun a ha ↦ by
        rw [support_halfPMF] at ha
        have hlca : Term.LC a := by
          rcases ha with rfl | rfl
          · exact Term.LC.one
          · exact Term.LC.zero
        rw [pmfMap_comp]
        have hinner := DistSteps.pmfMap_to_bind
          (halfPMF_support_finite (Term.one : Term ℕ) Term.zero)
          (Step := Step (Var := ℕ))
          (f := (fun t ↦ Term.app t Term.one) ∘ fun b ↦ branchBody a b)
          (g := fun _ ↦ PMF.pure a)
          (fun b hb ↦ by
            rw [support_halfPMF] at hb
            have hlcb : Term.LC b := by
              rcases hb with rfl | rfl
              · exact Term.LC.one
              · exact Term.LC.zero
            exact happ1 hlca hlcb)
        simpa using hinner)
    rw [← halfPMF_one_zero_eq_coinPMF]
    simpa using h
  have hR0 : DistSteps (Step (Var := ℕ))
      (pmfMap (fun t ↦ Term.app t Term.zero) subAffineRightDist) coinPMF := by
    rw [subAffineRightDist, pmfMap_bind]
    have h := DistSteps.bind_right (halfPMF_support_finite (Term.one : Term ℕ) Term.zero)
      (Step := Step (Var := ℕ))
      (f := fun a ↦ pmfMap (fun t ↦ Term.app t Term.zero)
        (pmfMap (fun b ↦ branchBody a b) (halfPMF Term.one Term.zero)))
      (g := fun _ ↦ coinPMF)
      (fun a ha ↦ by
        rw [support_halfPMF] at ha
        have hlca : Term.LC a := by
          rcases ha with rfl | rfl
          · exact Term.LC.one
          · exact Term.LC.zero
        rw [pmfMap_comp]
        have hinner := DistSteps.pmfMap_to_bind
          (halfPMF_support_finite (Term.one : Term ℕ) Term.zero)
          (Step := Step (Var := ℕ))
          (f := (fun t ↦ Term.app t Term.zero) ∘ fun b ↦ branchBody a b)
          (g := PMF.pure)
          (fun b hb ↦ by
            rw [support_halfPMF] at hb
            have hlcb : Term.LC b := by
              rcases hb with rfl | rfl
              · exact Term.LC.one
              · exact Term.LC.zero
            exact happ0 hlca hlcb)
        rw [← halfPMF_one_zero_eq_coinPMF]
        simpa using hinner)
    simpa using h
  exact ⟨hL1, hR1, hL0, hR0⟩

/-- **Joint non-vacuity witness for Theorem 4.4**: the non-degenerate sub-affine term
`subAffineExampleTerm` reduces to two syntactically distinct normal-form distributions that
are computationally equivalent (`CompEquiv (.arrow 𝔹 𝔹) subAffineLeftDist subAffineRightDist`),
and applying either to `0` or `1` yields `coinPMF`. -/
theorem subAffine_theorem_nonvacuity :
    HasSubAffineType [] subAffineExampleTerm (.arrow Ty.bool Ty.bool) ∧
    subAffineLeftDist ≠ subAffineRightDist ∧
    CompEquiv (.arrow Ty.bool Ty.bool) subAffineLeftDist subAffineRightDist :=
  ⟨subAffineExampleTerm_hasSubAffineType, subAffineLeftDist_ne_subAffineRightDist,
    subAffine_computational_confluence subAffineExampleTerm_hasSubAffineType
      subAffine_example_left subAffine_example_right⟩

end SubAffineExample

end EliminationContexts

end Papers.arxiv_2106_06633
