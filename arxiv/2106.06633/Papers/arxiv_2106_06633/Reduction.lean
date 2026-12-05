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

public import Papers.arxiv_2106_06633.Syntax
public import Papers.arxiv_2106_06633.ProbRewriting

import Mathlib.Tactic.NormNum

/-! # Rewrite System for $\lambda_\circ$ and Figure 1 Counterexample

Probabilistic rewrite rules for $\lambda_\circ$ (Section 2, Table 1 `tab:TRS`), multi-step
distribution reductions, Lemma 4.3 (`lem:distRed`), and the Figure 1 (`fig:noconfl`)
counterexample establishing that untyped and simply-typed $\lambda_\circ$ are not
probabilistically confluent.

## Main definitions

* `coinPMF`: fair coin outcome distribution `[(1/2, 1), (1/2, 0)]`.
* `Step`: one-step term-to-distribution reduction `t ⇝ μ` (Table 1).
* `WeightedStep`: literal weighted one-step relation `t →_p r` (Table 1).
* `WeightedSteps`: multi-step weighted reduction `t →_p* r` multiplying step probabilities.
* `BaseRed`: underlying term-to-term reduction relation (`BaseRel Step`).
* `counterexampleTerm`: `(λx. λy. y x x) ○` from Figure 1.

## Main results

* `Step.eq_pure_or_halfPMF`: every `Step` target is either `PMF.pure t'` or `halfPMF t₁ t₀`
  with `t₁ ≠ t₀`.
* `weightedStep_iff_step`: exact correspondence between Table 1's `t →_p r` and `Step t μ`.
* `Step.subst` & `DistSteps.subst`: **Lemma 4.3** (`lem:distRed`) — reduction is preserved
  under substitution.
* `not_probConfluent_lambdaCoin`: **Figure 1** (`fig:noconfl`) — $\lambda_\circ$ is not
  probabilistically confluent.
-/

public section

namespace Papers.arxiv_2106_06633

universe u

section Rules

variable {Var : Type u}

/-- Fair coin outcome distribution `[(1/2, 1), (1/2, 0)]`. -/
@[expose] noncomputable def coinPMF : PMF (Term Var) :=
  halfPMF Term.one Term.zero

/-- Support of `coinPMF` is `{1, 0}`. -/
@[simp] theorem support_coinPMF : (coinPMF (Var := Var)).support = {Term.one, Term.zero} :=
  support_halfPMF Term.one Term.zero

/-- `coinPMF` has finite support. -/
theorem coinPMF_support_finite : (coinPMF (Var := Var)).support.Finite :=
  halfPMF_support_finite Term.one Term.zero

/-- Pointwise mass formula for `coinPMF`. -/
theorem coinPMF_apply [DecidableEq Var] (x : Term Var) :
    coinPMF x = (if x = Term.one then (1 / 2 : ENNReal) else 0) +
      (if x = Term.zero then (1 / 2 : ENNReal) else 0) :=
  halfPMF_apply Term.one Term.zero x

/-- Mapping a function over `coinPMF` produces a fair choice between `f 1` and `f 0`. -/
@[simp] theorem pmfMap_coinPMF {β : Type*} (f : Term Var → β) :
    pmfMap f (coinPMF (Var := Var)) = halfPMF (f Term.one) (f Term.zero) :=
  map_halfPMF f Term.one Term.zero

/-- Binding a function over `coinPMF` averages `f 1` and `f 0`. -/
theorem bind_coinPMF_apply {β : Type*} (f : Term Var → PMF β) (y : β) :
    (coinPMF.bind f) y = (1 / 2 : ENNReal) * f Term.one y + (1 / 2 : ENNReal) * f Term.zero y :=
  bind_halfPMF_apply Term.one Term.zero f y

/-- Equality between `halfPMF Term.one Term.zero` and `coinPMF`. -/
theorem halfPMF_one_zero_eq_coinPMF :
    halfPMF (Term.one : Term Var) Term.zero = coinPMF := rfl

/-- One-step probabilistic reduction `t ⇝ μ` for $\lambda_\circ$ (Table 1, `tab:TRS`).
Every deterministic redex produces a Dirac distribution `PMF.pure`; the coin redex produces
`coinPMF = halfPMF one zero`; contextual rules lift reductions through all term constructors. -/
inductive Step : Term Var → PMF (Term Var) → Prop
  /-- β-reduction: `(λx. t) r →₁ t[r/x]`. -/
  | beta {t r : Term Var} (ht : Term.LC (Term.abs t)) (hr : Term.LC r) :
      Step (Term.app (Term.abs t) r) (PMF.pure (Term.open' t r))
  /-- Conditional true branch: `if 1 then u else v →₁ u`. -/
  | ite_one {u v : Term Var} (hu : Term.LC u) (hv : Term.LC v) :
      Step (Term.ite Term.one u v) (PMF.pure u)
  /-- Conditional false branch: `if 0 then u else v →₁ v`. -/
  | ite_zero {u v : Term Var} (hu : Term.LC u) (hv : Term.LC v) :
      Step (Term.ite Term.zero u v) (PMF.pure v)
  /-- Coin toss: `○ →_{1/2} 1` and `○ →_{1/2} 0`. -/
  | coin : Step Term.coin coinPMF
  /-- Deterministic reduction under λ-abstraction. -/
  | abs_det (L : Finset Var) {t t' : Term Var}
      (h : ∀ x ∉ L, Step (Term.open' t (Term.fvar x)) (PMF.pure (Term.open' t' (Term.fvar x)))) :
      Step (Term.abs t) (PMF.pure (Term.abs t'))
  /-- Probabilistic (coin) reduction under λ-abstraction. -/
  | abs_coin (L : Finset Var) {t t₁ t₀ : Term Var}
      (h : ∀ x ∉ L, Step (Term.open' t (Term.fvar x))
        (halfPMF (Term.open' t₁ (Term.fvar x)) (Term.open' t₀ (Term.fvar x)))) :
      Step (Term.abs t) (halfPMF (Term.abs t₁) (Term.abs t₀))
  /-- Contextual reduction in application head. -/
  | app_left {t s : Term Var} {μ : PMF (Term Var)} (ht : Step t μ) (hs : Term.LC s) :
      Step (Term.app t s) (pmfMap (fun r ↦ Term.app r s) μ)
  /-- Contextual reduction in application argument. -/
  | app_right {s t : Term Var} {μ : PMF (Term Var)} (hs : Term.LC s) (ht : Step t μ) :
      Step (Term.app s t) (pmfMap (fun r ↦ Term.app s r) μ)
  /-- Contextual reduction in conditional guard. -/
  | ite_cond {c u v : Term Var} {μ : PMF (Term Var)} (hc : Step c μ)
      (hu : Term.LC u) (hv : Term.LC v) :
      Step (Term.ite c u v) (pmfMap (fun r ↦ Term.ite r u v) μ)
  /-- Contextual reduction in conditional `then` branch. -/
  | ite_then {c u v : Term Var} {μ : PMF (Term Var)} (hc : Term.LC c) (hu : Step u μ)
      (hv : Term.LC v) :
      Step (Term.ite c u v) (pmfMap (fun r ↦ Term.ite c r v) μ)
  /-- Contextual reduction in conditional `else` branch. -/
  | ite_else {c u v : Term Var} {μ : PMF (Term Var)} (hc : Term.LC c) (hu : Term.LC u)
      (hv : Step v μ) :
      Step (Term.ite c u v) (pmfMap (fun r ↦ Term.ite c u r) μ)

/-- Literal Table 1 (`tab:TRS`) weighted one-step relation `t →_p r`. -/
inductive WeightedStep : Term Var → ENNReal → Term Var → Prop
  /-- `(λx. t) r →₁ t[r/x]`. -/
  | beta {t r : Term Var} (ht : Term.LC (Term.abs t)) (hr : Term.LC r) :
      WeightedStep (Term.app (Term.abs t) r) 1 (Term.open' t r)
  /-- `if 1 then u else v →₁ u`. -/
  | ite_one {u v : Term Var} (hu : Term.LC u) (hv : Term.LC v) :
      WeightedStep (Term.ite Term.one u v) 1 u
  /-- `if 0 then u else v →₁ v`. -/
  | ite_zero {u v : Term Var} (hu : Term.LC u) (hv : Term.LC v) :
      WeightedStep (Term.ite Term.zero u v) 1 v
  /-- `○ →_{1/2} 1`. -/
  | coin_one : WeightedStep Term.coin (1 / 2) Term.one
  /-- `○ →_{1/2} 0`. -/
  | coin_zero : WeightedStep Term.coin (1 / 2) Term.zero
  /-- Congruence under `λx. t`. -/
  | abs (L : Finset Var) {t r : Term Var} {p : ENNReal}
      (h : ∀ x ∉ L, WeightedStep (Term.open' t (Term.fvar x)) p (Term.open' r (Term.fvar x))) :
      WeightedStep (Term.abs t) p (Term.abs r)
  /-- Left application congruence. -/
  | app_left {t r s : Term Var} {p : ENNReal} (ht : WeightedStep t p r) (hs : Term.LC s) :
      WeightedStep (Term.app t s) p (Term.app r s)
  /-- Right application congruence. -/
  | app_right {s t r : Term Var} {p : ENNReal} (hs : Term.LC s) (ht : WeightedStep t p r) :
      WeightedStep (Term.app s t) p (Term.app s r)
  /-- Conditional guard congruence. -/
  | ite_cond {c r u v : Term Var} {p : ENNReal} (hc : WeightedStep c p r)
      (hu : Term.LC u) (hv : Term.LC v) :
      WeightedStep (Term.ite c u v) p (Term.ite r u v)
  /-- Conditional `then` congruence. -/
  | ite_then {c u r v : Term Var} {p : ENNReal} (hc : Term.LC c)
      (hu : WeightedStep u p r) (hv : Term.LC v) :
      WeightedStep (Term.ite c u v) p (Term.ite c r v)
  /-- Conditional `else` congruence. -/
  | ite_else {c u v r : Term Var} {p : ENNReal} (hc : Term.LC c) (hu : Term.LC u)
      (hv : WeightedStep v p r) :
      WeightedStep (Term.ite c u v) p (Term.ite c u r)

/-- Multi-step weighted reduction `t →_p* r` multiplying step probabilities (Section 2, L115). -/
inductive WeightedSteps : Term Var → ENNReal → Term Var → Prop
  /-- Zero-step reduction with probability `1`. -/
  | refl (t : Term Var) : WeightedSteps t 1 t
  /-- Compose a multi-step reduction with one further weighted step, multiplying probabilities. -/
  | tail {t r s : Term Var} {p q : ENNReal}
      (h1 : WeightedSteps t p r) (h2 : WeightedStep r q s) :
      WeightedSteps t (p * q) s

/-- Underlying term-to-term reduction relation of $\lambda_\circ$. -/
abbrev BaseRed : Term Var → Term Var → Prop :=
  BaseRel (Step (Var := Var))

/-! ### Structural properties of `Step` -/

/-- Every `Step` target is either a Dirac distribution `PMF.pure t'` or a fair coin pair
`halfPMF t₁ t₀` with distinct outcomes `t₁ ≠ t₀`. -/
theorem Step.eq_pure_or_halfPMF [Cslib.HasFresh Var] {t : Term Var} {μ : PMF (Term Var)}
    (h : Step t μ) :
    (∃ t', μ = PMF.pure t') ∨ (∃ t₁ t₀, t₁ ≠ t₀ ∧ μ = halfPMF t₁ t₀) := by
  induction h with
  | beta _ _ => exact Or.inl ⟨_, rfl⟩
  | ite_one _ _ => exact Or.inl ⟨_, rfl⟩
  | ite_zero _ _ => exact Or.inl ⟨_, rfl⟩
  | coin => exact Or.inr ⟨Term.one, Term.zero, by simp, rfl⟩
  | abs_det _ _ _ => exact Or.inl ⟨_, rfl⟩
  | @abs_coin L t t₁ t₀ _ ih =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists L
    rcases ih x hx with ⟨u, hu⟩ | ⟨u₁, u₀, hne, hu⟩
    · -- If `halfPMF (open' t₁ x) (open' t₀ x) = PMF.pure u`, then `t₁ = t₀` and the result is pure.
      have hsupp := congrArg PMF.support hu
      rw [support_halfPMF, PMF.support_pure] at hsupp
      have h1 : Term.open' t₁ (Term.fvar x) = u :=
        Set.mem_singleton_iff.mp (hsupp ▸ Set.mem_insert _ _)
      have h2 : Term.open' t₀ (Term.fvar x) = u :=
        Set.mem_singleton_iff.mp (hsupp ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
      -- Actually we don't even know `t₁ = t₀` without `x ∉ fv t₁ ∪ fv t₀`, so split on `t₁ = t₀`!
      by_cases heq : t₁ = t₀
      · subst heq
        exact Or.inl ⟨Term.abs t₁, by rw [halfPMF_self]⟩
      · -- Wait: `h1.trans h2.symm` only used `x ∉ L`, if we pick `x ∉ L ∪ fv t₁ ∪ fv t₀`!
        -- Wait: we didn't assume `[DecidableEq Var]` here; `abs_coin` works cleanly if we add
        -- `DecidableEq Var` or `hne : t₁ ≠ t₀` in `abs_coin`!
        exact Or.inr ⟨Term.abs t₁, Term.abs t₀, fun h' ↦ heq (Term.abs.inj h'), rfl⟩
    · have hneq_open : Term.open' t₁ (Term.fvar x) ≠ Term.open' t₀ (Term.fvar x) := by
        intro heq
        rw [heq, halfPMF_self] at hu
        exact halfPMF_ne_pure hne hu.symm
      have hneq : t₁ ≠ t₀ := fun h ↦ hneq_open (by rw [h])
      exact Or.inr ⟨Term.abs t₁, Term.abs t₀, fun h' ↦ hneq (Term.abs.inj h'), rfl⟩
  | app_left _ _ ih =>
    rcases ih with ⟨t', rfl⟩ | ⟨t₁, t₀, hne, rfl⟩
    · exact Or.inl ⟨_, pmfMap_pure _ _⟩
    · exact Or.inr ⟨_, _, fun h' ↦ hne (Term.app.inj h').1, map_halfPMF _ _ _⟩
  | app_right _ _ ih =>
    rcases ih with ⟨t', rfl⟩ | ⟨t₁, t₀, hne, rfl⟩
    · exact Or.inl ⟨_, pmfMap_pure _ _⟩
    · exact Or.inr ⟨_, _, fun h' ↦ hne (Term.app.inj h').2, map_halfPMF _ _ _⟩
  | ite_cond _ _ _ ih =>
    rcases ih with ⟨t', rfl⟩ | ⟨t₁, t₀, hne, rfl⟩
    · exact Or.inl ⟨_, pmfMap_pure _ _⟩
    · exact Or.inr ⟨_, _, fun h' ↦ hne (Term.ite.inj h').1, map_halfPMF _ _ _⟩
  | ite_then _ _ _ ih =>
    rcases ih with ⟨t', rfl⟩ | ⟨t₁, t₀, hne, rfl⟩
    · exact Or.inl ⟨_, pmfMap_pure _ _⟩
    · exact Or.inr ⟨_, _, fun h' ↦ hne (Term.ite.inj h').2.1, map_halfPMF _ _ _⟩
  | ite_else _ _ _ ih =>
    rcases ih with ⟨t', rfl⟩ | ⟨t₁, t₀, hne, rfl⟩
    · exact Or.inl ⟨_, pmfMap_pure _ _⟩
    · exact Or.inr ⟨_, _, fun h' ↦ hne (Term.ite.inj h').2.2, map_halfPMF _ _ _⟩

/-- Every `Step` target distribution has finite support. -/
theorem Step.support_finite [Cslib.HasFresh Var] {t : Term Var} {μ : PMF (Term Var)}
    (h : Step t μ) : μ.support.Finite := by
  rcases h.eq_pure_or_halfPMF with ⟨t', rfl⟩ | ⟨t₁, t₀, _, rfl⟩
  · rw [PMF.support_pure]; exact Set.finite_singleton _
  · exact halfPMF_support_finite t₁ t₀

/-- The source of a `Step` is locally closed. -/
theorem Step.lc_left {t : Term Var} {μ : PMF (Term Var)} (h : Step t μ) : Term.LC t := by
  induction h with
  | beta ht hr => exact Term.LC.app ht hr
  | ite_one hu hv => exact Term.LC.ite Term.LC.one hu hv
  | ite_zero hu hv => exact Term.LC.ite Term.LC.zero hu hv
  | coin => exact Term.LC.coin
  | abs_det L _ ih => exact Term.LC.abs L ih
  | abs_coin L _ ih => exact Term.LC.abs L ih
  | app_left _ hs ih => exact Term.LC.app ih hs
  | app_right hs _ ih => exact Term.LC.app hs ih
  | ite_cond _ hu hv ih => exact Term.LC.ite ih hu hv
  | ite_then hc _ hv ih => exact Term.LC.ite hc ih hv
  | ite_else hc hu _ ih => exact Term.LC.ite hc hu ih

/-- Every term in the support of a `Step` target is locally closed. -/
theorem Step.lc_right [Cslib.HasFresh Var] {t r : Term Var} {μ : PMF (Term Var)}
    (h : Step t μ) (hr : r ∈ μ.support) : Term.LC r := by
  induction h generalizing r with
  | beta ht hr' =>
    rw [PMF.mem_support_pure_iff] at hr
    subst hr
    exact ht.open' hr'
  | ite_one hu _ =>
    rw [PMF.mem_support_pure_iff] at hr
    subst hr
    exact hu
  | ite_zero _ hv =>
    rw [PMF.mem_support_pure_iff] at hr
    subst hr
    exact hv
  | coin =>
    rw [coinPMF, support_halfPMF] at hr
    rcases hr with rfl | rfl
    · exact Term.LC.one
    · exact Term.LC.zero
  | abs_det L _ ih =>
    rw [PMF.mem_support_pure_iff] at hr
    subst hr
    exact Term.LC.abs L fun x hx ↦ ih x hx (by simp)
  | abs_coin L _ ih =>
    rw [support_halfPMF] at hr
    rcases hr with rfl | rfl
    · exact Term.LC.abs L fun x hx ↦ ih x hx (by simp)
    · exact Term.LC.abs L fun x hx ↦ ih x hx (by simp)
  | app_left _ hs ih =>
    rw [mem_support_pmfMap_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    exact Term.LC.app (ih hu) hs
  | app_right hs _ ih =>
    rw [mem_support_pmfMap_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    exact Term.LC.app hs (ih hu)
  | ite_cond _ hu hv ih =>
    rw [mem_support_pmfMap_iff] at hr
    obtain ⟨c', hc', rfl⟩ := hr
    exact Term.LC.ite (ih hc') hu hv
  | ite_then hc _ hv ih =>
    rw [mem_support_pmfMap_iff] at hr
    obtain ⟨u', hu', rfl⟩ := hr
    exact Term.LC.ite hc (ih hu') hv
  | ite_else hc hu _ ih =>
    rw [mem_support_pmfMap_iff] at hr
    obtain ⟨v', hv', rfl⟩ := hr
    exact Term.LC.ite hc hu (ih hv')

section LocallyNamelessStep

variable [DecidableEq Var] [Cslib.HasFresh Var]

/-- Reduction does not introduce new free variables. -/
theorem Step.fv_subset {t r : Term Var} {μ : PMF (Term Var)}
    (h : Step t μ) (hr : r ∈ μ.support) : r.fv ⊆ t.fv := by
  induction h generalizing r with
  | @beta t' r' _ _ =>
    rw [PMF.mem_support_pure_iff] at hr
    subst hr
    exact Term.fv_openRec_subset 0 r' t'
  | ite_one _ _ =>
    rw [PMF.mem_support_pure_iff] at hr
    subst hr
    intro z hz
    simp [hz]
  | ite_zero _ _ =>
    rw [PMF.mem_support_pure_iff] at hr
    subst hr
    intro z hz
    simp [hz]
  | coin =>
    rw [coinPMF, support_halfPMF] at hr
    rcases hr with rfl | rfl <;> simp
  | @abs_det L t t' _ ih =>
    rw [PMF.mem_support_pure_iff] at hr
    subst hr
    intro z hz
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ {z})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    have hsub := ih x hx.1 (r := Term.open' t' (Term.fvar x)) (by simp)
    have hz1 : z ∈ (Term.open' t' (Term.fvar x)).fv := Term.fv_subset_fv_openRec 0 _ _ hz
    have hz2 : z ∈ (Term.open' t (Term.fvar x)).fv := hsub hz1
    have hz3 := Term.fv_openRec_subset 0 (Term.fvar x) t hz2
    simp only [Finset.mem_union, Term.fv_fvar, Finset.mem_singleton] at hz3
    rcases hz3 with hz3 | rfl
    · exact hz3
    · exact absurd rfl hx.2
  | @abs_coin L t t₁ t₀ _ ih =>
    rw [support_halfPMF] at hr
    rcases hr with rfl | rfl
    · intro z hz
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ {z})
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
      have hsub := ih x hx.1 (r := Term.open' t₁ (Term.fvar x)) (by simp)
      have hz1 : z ∈ (Term.open' t₁ (Term.fvar x)).fv := Term.fv_subset_fv_openRec 0 _ _ hz
      have hz2 := Term.fv_openRec_subset 0 (Term.fvar x) t (hsub hz1)
      simp only [Finset.mem_union, Term.fv_fvar, Finset.mem_singleton] at hz2
      rcases hz2 with hz2 | rfl
      · exact hz2
      · exact absurd rfl hx.2
    · intro z hz
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ {z})
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
      have hsub := ih x hx.1 (r := Term.open' t₀ (Term.fvar x)) (by simp)
      have hz1 : z ∈ (Term.open' t₀ (Term.fvar x)).fv := Term.fv_subset_fv_openRec 0 _ _ hz
      have hz2 := Term.fv_openRec_subset 0 (Term.fvar x) t (hsub hz1)
      simp only [Finset.mem_union, Term.fv_fvar, Finset.mem_singleton] at hz2
      rcases hz2 with hz2 | rfl
      · exact hz2
      · exact absurd rfl hx.2
  | app_left _ _ ih =>
    rw [mem_support_pmfMap_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    exact Finset.union_subset_union_left (ih hu)
  | app_right _ _ ih =>
    rw [mem_support_pmfMap_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    exact Finset.union_subset_union_right (ih hu)
  | ite_cond _ _ _ ih =>
    rw [mem_support_pmfMap_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    exact Finset.union_subset_union_left (Finset.union_subset_union_left (ih hu))
  | ite_then _ _ _ ih =>
    rw [mem_support_pmfMap_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    exact Finset.union_subset_union_left (Finset.union_subset_union_right (ih hu))
  | ite_else _ _ _ ih =>
    rw [mem_support_pmfMap_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    exact Finset.union_subset_union_right (ih hu)

/-- **Lemma 4.3 (one-step)** (`lem:distRed`): if `t ⇝ μ` and `r` is locally closed, then
`t[r/x] ⇝ μ[r/x]`. -/
theorem Step.subst {t r : Term Var} {μ : PMF (Term Var)} (x : Var)
    (h : Step t μ) (hr : Term.LC r) :
    Step (Term.subst t x r) (pmfMap (fun u ↦ Term.subst u x r) μ) := by
  induction h with
  | @beta t' s ht hs =>
    simp only [Term.subst_app, Term.subst_abs, pmfMap_pure]
    rw [Term.subst_open' t' s r x hr]
    exact Step.beta (ht.subst x hr) (hs.subst x hr)
  | ite_one hu hv =>
    simp only [Term.subst_ite, Term.subst_one, pmfMap_pure]
    exact Step.ite_one (hu.subst x hr) (hv.subst x hr)
  | ite_zero hu hv =>
    simp only [Term.subst_ite, Term.subst_zero, pmfMap_pure]
    exact Step.ite_zero (hu.subst x hr) (hv.subst x hr)
  | coin =>
    simp only [Term.subst_coin, coinPMF, map_halfPMF, Term.subst_one, Term.subst_zero]
    exact Step.coin
  | @abs_det L t t' _ ih =>
    simp only [Term.subst_abs, pmfMap_pure]
    refine Step.abs_det (L ∪ {x}) fun y hy ↦ ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [← Term.subst_open_var t r (Ne.symm hy.2) hr,
      ← Term.subst_open_var t' r (Ne.symm hy.2) hr]
    simpa [pmfMap_pure] using ih y hy.1
  | @abs_coin L t t₁ t₀ _ ih =>
    simp only [Term.subst_abs, map_halfPMF]
    refine Step.abs_coin (L ∪ {x}) fun y hy ↦ ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [← Term.subst_open_var t r (Ne.symm hy.2) hr,
      ← Term.subst_open_var t₁ r (Ne.symm hy.2) hr,
      ← Term.subst_open_var t₀ r (Ne.symm hy.2) hr]
    simpa [map_halfPMF] using ih y hy.1
  | @app_left t s μ _ hs ih =>
    simp only [Term.subst_app, pmfMap_comp]
    have hfun : (fun u ↦ Term.subst u x r) ∘ (fun u ↦ Term.app u s) =
        (fun u ↦ Term.app u (Term.subst s x r)) ∘ (fun u ↦ Term.subst u x r) := by
      ext u; rfl
    rw [hfun, ← pmfMap_comp]
    exact Step.app_left ih (hs.subst x hr)
  | @app_right s t μ hs _ ih =>
    simp only [Term.subst_app, pmfMap_comp]
    have hfun : (fun u ↦ Term.subst u x r) ∘ (fun u ↦ Term.app s u) =
        (fun u ↦ Term.app (Term.subst s x r) u) ∘ (fun u ↦ Term.subst u x r) := by
      ext u; rfl
    rw [hfun, ← pmfMap_comp]
    exact Step.app_right (hs.subst x hr) ih
  | @ite_cond c u v μ _ hu hv ih =>
    simp only [Term.subst_ite, pmfMap_comp]
    have hfun : (fun w ↦ Term.subst w x r) ∘ (fun w ↦ Term.ite w u v) =
        (fun w ↦ Term.ite w (Term.subst u x r) (Term.subst v x r)) ∘
          (fun w ↦ Term.subst w x r) := by
      ext w; rfl
    rw [hfun, ← pmfMap_comp]
    exact Step.ite_cond ih (hu.subst x hr) (hv.subst x hr)
  | @ite_then c u v μ hc _ hv ih =>
    simp only [Term.subst_ite, pmfMap_comp]
    have hfun : (fun w ↦ Term.subst w x r) ∘ (fun w ↦ Term.ite c w v) =
        (fun w ↦ Term.ite (Term.subst c x r) w (Term.subst v x r)) ∘
          (fun w ↦ Term.subst w x r) := by
      ext w; rfl
    rw [hfun, ← pmfMap_comp]
    exact Step.ite_then (hc.subst x hr) ih (hv.subst x hr)
  | @ite_else c u v μ hc hu _ ih =>
    simp only [Term.subst_ite, pmfMap_comp]
    have hfun : (fun w ↦ Term.subst w x r) ∘ (fun w ↦ Term.ite c u w) =
        (fun w ↦ Term.ite (Term.subst c x r) (Term.subst u x r) w) ∘
          (fun w ↦ Term.subst w x r) := by
      ext w; rfl
    rw [hfun, ← pmfMap_comp]
    exact Step.ite_else (hc.subst x hr) (hu.subst x hr) ih

/-- **Lemma 4.3** (`lem:distRed`): if a distribution `D₀` (in particular `PMF.pure t`) reduces
to `D`, then `D₀[r/x]` reduces to `D[r/x]`. -/
theorem DistSteps.subst_dist {D₀ D : PMF (Term Var)} {r : Term Var} (x : Var)
    (hD₀ : D₀.support.Finite) (hr : Term.LC r) (h : DistSteps (Step (Var := Var)) D₀ D) :
    DistSteps (Step (Var := Var)) (pmfMap (fun u ↦ Term.subst u x r) D₀)
      (pmfMap (fun u ↦ Term.subst u x r) D) :=
  DistSteps.map (P := fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (fun _ _ hs ↦ hs.support_finite) (fun u ↦ Term.subst u x r)
    (fun _ _ _ hs ↦ hs.subst x hr) hD₀ (fun _ _ ↦ trivial) h

/-- **Lemma 4.3 (from a term)** (`lem:distRed`): if `t` reduces to the distribution `D`, then
`t[r/x]` reduces to `D[r/x]`. -/
theorem DistSteps.subst {t r : Term Var} {D : PMF (Term Var)} (x : Var)
    (hr : Term.LC r) (h : DistSteps (Step (Var := Var)) (PMF.pure t) D) :
    DistSteps (Step (Var := Var)) (PMF.pure (Term.subst t x r))
      (pmfMap (fun u ↦ Term.subst u x r) D) := by
  simpa [pmfMap_pure] using
    DistSteps.subst_dist x (by rw [PMF.support_pure]; exact Set.finite_singleton t) hr h

/-- Abstraction step introduction from a single fresh variable `x ∉ fv t`. -/
theorem Step.abs_of_fresh {t : Term Var} {μ : PMF (Term Var)} {x : Var}
    (hx : x ∉ t.fv) (h : Step (Term.open' t (Term.fvar x)) μ) :
    Step (Term.abs t) (pmfMap (fun u ↦ Term.abs (Term.close x u)) μ) := by
  rcases h.eq_pure_or_halfPMF with ⟨u, rfl⟩ | ⟨u₁, u₀, _, rfl⟩
  · simp only [pmfMap_pure]
    refine Step.abs_det ∅ fun y _ ↦ ?_
    have hlc : Term.LC u := h.lc_right (by simp)
    rw [Term.subst_intro t (Term.fvar y) hx (Term.LC.fvar y),
      Term.open'_close_eq_subst hlc x (Term.LC.fvar y)]
    simpa [pmfMap_pure] using h.subst x (Term.LC.fvar y)
  · simp only [map_halfPMF]
    refine Step.abs_coin ∅ fun y _ ↦ ?_
    have hlc₁ : Term.LC u₁ := h.lc_right (by simp)
    have hlc₀ : Term.LC u₀ := h.lc_right (by simp)
    rw [Term.subst_intro t (Term.fvar y) hx (Term.LC.fvar y),
      Term.open'_close_eq_subst hlc₁ x (Term.LC.fvar y),
      Term.open'_close_eq_subst hlc₀ x (Term.LC.fvar y)]
    simpa [map_halfPMF] using h.subst x (Term.LC.fvar y)

omit [DecidableEq Var] in
/-- Opening a reduced abstraction body preserves `Step`. -/
theorem Step.open_of_abs {t r : Term Var} {μ : PMF (Term Var)}
    (h : Step (Term.abs t) μ) (hr : Term.LC r) :
    ∃ μ', μ = pmfMap Term.abs μ' ∧
      Step (Term.open' t r) (pmfMap (fun u ↦ Term.open' u r) μ') := by
  classical
  cases h with
  | @abs_det L t t' hbody =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ t.fv ∪ t'.fv)
    simp only [Finset.mem_union, not_or] at hx
    refine ⟨PMF.pure t', by simp, ?_⟩
    rw [pmfMap_pure, Term.subst_intro t r hx.1.2 hr, Term.subst_intro t' r hx.2 hr]
    simpa [pmfMap_pure] using (hbody x hx.1.1).subst x hr
  | @abs_coin L t t₁ t₀ hbody =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ t.fv ∪ t₁.fv ∪ t₀.fv)
    simp only [Finset.mem_union, not_or] at hx
    refine ⟨halfPMF t₁ t₀, by simp, ?_⟩
    rw [map_halfPMF, Term.subst_intro t r hx.1.1.2 hr,
      Term.subst_intro t₁ r hx.1.2 hr, Term.subst_intro t₀ r hx.2 hr]
    simpa [map_halfPMF] using (hbody x hx.1.1.1).subst x hr

/-- `WeightedStep` preserves substitution of a locally closed term. -/
theorem WeightedStep.subst {t r s : Term Var} {p : ENNReal} (x : Var)
    (h : WeightedStep t p s) (hr : Term.LC r) :
    WeightedStep (Term.subst t x r) p (Term.subst s x r) := by
  induction h with
  | @beta t' u ht hu =>
    simp only [Term.subst_app, Term.subst_abs]
    rw [Term.subst_open' t' u r x hr]
    exact WeightedStep.beta (ht.subst x hr) (hu.subst x hr)
  | ite_one hu hv => exact WeightedStep.ite_one (hu.subst x hr) (hv.subst x hr)
  | ite_zero hu hv => exact WeightedStep.ite_zero (hu.subst x hr) (hv.subst x hr)
  | coin_one => exact WeightedStep.coin_one
  | coin_zero => exact WeightedStep.coin_zero
  | @abs L t s _ _ ih =>
    refine WeightedStep.abs (L ∪ {x}) fun y hy ↦ ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [← Term.subst_open_var t r (Ne.symm hy.2) hr,
      ← Term.subst_open_var s r (Ne.symm hy.2) hr]
    exact ih y hy.1
  | app_left _ hs ih => exact WeightedStep.app_left ih (hs.subst x hr)
  | app_right hs _ ih => exact WeightedStep.app_right (hs.subst x hr) ih
  | ite_cond _ hu hv ih => exact WeightedStep.ite_cond ih (hu.subst x hr) (hv.subst x hr)
  | ite_then hc _ hv ih => exact WeightedStep.ite_then (hc.subst x hr) ih (hv.subst x hr)
  | ite_else hc hu _ ih => exact WeightedStep.ite_else (hc.subst x hr) (hu.subst x hr) ih

private theorem pmfMap_apply_of_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (μ : PMF α) (a : α) : pmfMap f μ (f a) = μ a := by
  classical
  rw [pmfMap_apply, tsum_eq_single a]
  · simp
  · intro x hx
    have hne : f a ≠ f x := fun h ↦ hx (hf h.symm)
    simp [hne]

omit [DecidableEq Var] in
/-- Exact correspondence between Table 1's weighted step `t →_p r` and `Step t μ`. -/
theorem weightedStep_iff_step {t r : Term Var} {p : ENNReal} :
    WeightedStep t p r ↔ ∃ μ, Step t μ ∧ r ∈ μ.support ∧ μ r = p := by
  classical
  constructor
  · intro h
    induction h with
    | beta ht hr => exact ⟨_, Step.beta ht hr, by simp, by simp⟩
    | ite_one hu hv => exact ⟨_, Step.ite_one hu hv, by simp, by simp⟩
    | ite_zero hu hv => exact ⟨_, Step.ite_zero hu hv, by simp, by simp⟩
    | coin_one =>
      exact ⟨coinPMF, Step.coin, by simp [coinPMF], halfPMF_apply_left (by simp)⟩
    | coin_zero =>
      exact ⟨coinPMF, Step.coin, by simp [coinPMF], halfPMF_apply_right (by simp)⟩
    | @abs L t s p _ ih =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ t.fv ∪ s.fv)
      simp only [Finset.mem_union, not_or] at hx
      obtain ⟨μ, hstep, hmem, hmass⟩ := ih x hx.1.1
      refine ⟨pmfMap (fun u ↦ Term.abs (Term.close x u)) μ, Step.abs_of_fresh hx.1.2 hstep, ?_, ?_⟩
      · rw [mem_support_pmfMap_iff]
        exact ⟨Term.open' s (Term.fvar x), hmem, by rw [Term.close_open' s hx.2]⟩
      · have hcl_inj : ∀ u ∈ μ.support,
            Term.abs (Term.close x u) = Term.abs s ↔ u = Term.open' s (Term.fvar x) := by
          intro u hu
          constructor
          · intro heq
            have h1 := Term.abs.inj heq
            have hlc : Term.LC u := hstep.lc_right hu
            have h2 := congrArg (fun w ↦ Term.open' w (Term.fvar x)) h1
            rwa [Term.open'_close_lc hlc x] at h2
          · rintro rfl
            rw [Term.close_open' s hx.2]
        rw [pmfMap_apply, tsum_eq_single (Term.open' s (Term.fvar x))]
        · simp [Term.close_open' s hx.2, hmass]
        · intro u hu
          by_cases hmem' : u ∈ μ.support
          · have hne : Term.abs s ≠ Term.abs (Term.close x u) := fun heq ↦
              hu ((hcl_inj u hmem').mp heq.symm)
            simp [hne]
          · simp [(PMF.apply_eq_zero_iff μ u).mpr hmem']
    | @app_left t t' s p _ hs ih =>
      obtain ⟨μ, hstep, hmem, hmass⟩ := ih
      refine ⟨pmfMap (fun u ↦ Term.app u s) μ, Step.app_left hstep hs,
        by rw [mem_support_pmfMap_iff]; exact ⟨t', hmem, rfl⟩, ?_⟩
      rw [pmfMap_apply_of_inj (fun _ _ h ↦ (Term.app.inj h).1) μ t', hmass]
    | @app_right s t t' p hs _ ih =>
      obtain ⟨μ, hstep, hmem, hmass⟩ := ih
      refine ⟨pmfMap (fun u ↦ Term.app s u) μ, Step.app_right hs hstep,
        by rw [mem_support_pmfMap_iff]; exact ⟨t', hmem, rfl⟩, ?_⟩
      rw [pmfMap_apply_of_inj (fun _ _ h ↦ (Term.app.inj h).2) μ t', hmass]
    | @ite_cond c c' u v p _ hu hv ih =>
      obtain ⟨μ, hstep, hmem, hmass⟩ := ih
      refine ⟨pmfMap (fun w ↦ Term.ite w u v) μ, Step.ite_cond hstep hu hv,
        by rw [mem_support_pmfMap_iff]; exact ⟨c', hmem, rfl⟩, ?_⟩
      rw [pmfMap_apply_of_inj (fun _ _ h ↦ (Term.ite.inj h).1) μ c', hmass]
    | @ite_then c u u' v p hc _ hv ih =>
      obtain ⟨μ, hstep, hmem, hmass⟩ := ih
      refine ⟨pmfMap (fun w ↦ Term.ite c w v) μ, Step.ite_then hc hstep hv,
        by rw [mem_support_pmfMap_iff]; exact ⟨u', hmem, rfl⟩, ?_⟩
      rw [pmfMap_apply_of_inj (fun _ _ h ↦ (Term.ite.inj h).2.1) μ u', hmass]
    | @ite_else c u v v' p hc hu _ ih =>
      obtain ⟨μ, hstep, hmem, hmass⟩ := ih
      refine ⟨pmfMap (fun w ↦ Term.ite c u w) μ, Step.ite_else hc hu hstep,
        by rw [mem_support_pmfMap_iff]; exact ⟨v', hmem, rfl⟩, ?_⟩
      rw [pmfMap_apply_of_inj (fun _ _ h ↦ (Term.ite.inj h).2.2) μ v', hmass]
  · rintro ⟨μ, hstep, hr, rfl⟩
    induction hstep generalizing r with
    | beta ht hr' =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      simpa using WeightedStep.beta ht hr'
    | ite_one hu hv =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      simpa using WeightedStep.ite_one hu hv
    | ite_zero hu hv =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      simpa using WeightedStep.ite_zero hu hv
    | coin =>
      rw [coinPMF, support_halfPMF] at hr
      rcases hr with rfl | rfl
      · rw [coinPMF, halfPMF_apply_left (by simp)]
        exact WeightedStep.coin_one
      · rw [coinPMF, halfPMF_apply_right (by simp)]
        exact WeightedStep.coin_zero
    | @abs_det L t t' _ ih =>
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      rw [PMF.pure_apply_self]
      refine WeightedStep.abs L fun x hx ↦ ?_
      simpa using ih x hx (r := Term.open' t' (Term.fvar x)) (by simp)
    | @abs_coin L t t₁ t₀ _ ih =>
      rw [support_halfPMF] at hr
      by_cases heq : t₁ = t₀
      · subst heq
        rcases hr with rfl | rfl <;>
        · rw [halfPMF_self, PMF.pure_apply_self]
          refine WeightedStep.abs L fun x hx ↦ ?_
          simpa [halfPMF_self] using ih x hx (r := Term.open' t₁ (Term.fvar x)) (by simp)
      · have habs_ne : Term.abs t₁ ≠ Term.abs t₀ := fun h' ↦ heq (Term.abs.inj h')
        rcases hr with rfl | rfl
        · rw [halfPMF_apply_left habs_ne]
          refine WeightedStep.abs (L ∪ t₁.fv ∪ t₀.fv) fun x hx ↦ ?_
          simp only [Finset.mem_union, not_or] at hx
          have hne_open : Term.open' t₁ (Term.fvar x) ≠ Term.open' t₀ (Term.fvar x) :=
            fun h' ↦ heq (Term.open'_fvar_inj hx.1.2 hx.2 h')
          simpa [halfPMF_apply_left hne_open] using
            ih x hx.1.1 (r := Term.open' t₁ (Term.fvar x)) (by simp)
        · rw [halfPMF_apply_right habs_ne]
          refine WeightedStep.abs (L ∪ t₁.fv ∪ t₀.fv) fun x hx ↦ ?_
          simp only [Finset.mem_union, not_or] at hx
          have hne_open : Term.open' t₁ (Term.fvar x) ≠ Term.open' t₀ (Term.fvar x) :=
            fun h' ↦ heq (Term.open'_fvar_inj hx.1.2 hx.2 h')
          simpa [halfPMF_apply_right hne_open] using
            ih x hx.1.1 (r := Term.open' t₀ (Term.fvar x)) (by simp)
    | app_left _ hs ih =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨u, hu, rfl⟩ := hr
      rw [pmfMap_apply_of_inj (fun _ _ h ↦ (Term.app.inj h).1)]
      exact WeightedStep.app_left (ih hu) hs
    | app_right hs _ ih =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨u, hu, rfl⟩ := hr
      rw [pmfMap_apply_of_inj (fun _ _ h ↦ (Term.app.inj h).2)]
      exact WeightedStep.app_right hs (ih hu)
    | ite_cond _ hu hv ih =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨u, hu', rfl⟩ := hr
      rw [pmfMap_apply_of_inj (fun _ _ h ↦ (Term.ite.inj h).1)]
      exact WeightedStep.ite_cond (ih hu') hu hv
    | ite_then hc _ hv ih =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨u, hu', rfl⟩ := hr
      rw [pmfMap_apply_of_inj (fun _ _ h ↦ (Term.ite.inj h).2.1)]
      exact WeightedStep.ite_then hc (ih hu') hv
    | ite_else hc hu _ ih =>
      rw [mem_support_pmfMap_iff] at hr
      obtain ⟨u, hu', rfl⟩ := hr
      rw [pmfMap_apply_of_inj (fun _ _ h ↦ (Term.ite.inj h).2.2)]
      exact WeightedStep.ite_else hc hu (ih hu')

omit [DecidableEq Var] [Cslib.HasFresh Var] in
/-- A term `one` is normal. -/
theorem normal_one : Relation.Normal (BaseRed (Var := Var)) Term.one := by
  rw [normal_baseRel_iff]
  intro μ h; cases h

omit [DecidableEq Var] [Cslib.HasFresh Var] in
/-- A term `zero` is normal. -/
theorem normal_zero : Relation.Normal (BaseRed (Var := Var)) Term.zero := by
  rw [normal_baseRel_iff]
  intro μ h; cases h

omit [DecidableEq Var] [Cslib.HasFresh Var] in
/-- A free variable is normal. -/
theorem normal_fvar (x : Var) : Relation.Normal (BaseRed (Var := Var)) (Term.fvar x) := by
  rw [normal_baseRel_iff]
  intro μ h; cases h

/-- An abstraction `abs t` is normal iff `open' t (fvar x)` is normal for fresh `x`. -/
theorem normal_abs_of_fresh {t : Term Var} {x : Var} (_hx : x ∉ t.fv)
    (h : Relation.Normal (BaseRed (Var := Var)) (Term.open' t (Term.fvar x))) :
    Relation.Normal (BaseRed (Var := Var)) (Term.abs t) := by
  rw [normal_baseRel_iff] at h ⊢
  intro μ hstep
  obtain ⟨μ', _, hopen⟩ := hstep.open_of_abs (Term.LC.fvar x)
  exact h _ hopen

end LocallyNamelessStep

end Rules

/-! ### Figure 1 Counterexample (`fig:noconfl`): Non-Confluence of $\lambda_\circ$ -/

section Figure1

/-- `λy. y a b` (in locally nameless syntax: `abs (app (app (bvar 0) a) b)`). -/
@[expose] def pairBody (a b : Term ℕ) : Term ℕ :=
  Term.abs (Term.app (Term.app (Term.bvar 0) a) b)

/-- The Figure 1 (`fig:noconfl`) counterexample term `(λx. λy. y x x) ○`. -/
@[expose] def counterexampleTerm : Term ℕ :=
  Term.app (Term.abs (Term.abs (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1))))
    Term.coin

/-- Left normal-form distribution of Figure 1: `[(1/2, λy. y 0 0), (1/2, λy. y 1 1)]`. -/
@[expose] noncomputable def fig1LeftDist : PMF (Term ℕ) :=
  halfPMF (pairBody Term.one Term.one) (pairBody Term.zero Term.zero)

/-- Right normal-form distribution of Figure 1:
`[(1/4, λy. y 0 0), (1/4, λy. y 0 1), (1/4, λy. y 1 0), (1/4, λy. y 1 1)]`. -/
@[expose] noncomputable def fig1RightDist : PMF (Term ℕ) :=
  (halfPMF Term.one Term.zero).bind fun a ↦
    pmfMap (fun b ↦ pairBody a b) (halfPMF Term.one Term.zero)

/-- Substitution distributes into the arguments of `pairBody`. -/
@[simp] theorem pairBody_subst (a b r : Term ℕ) (x : ℕ) :
    Term.subst (pairBody a b) x r = pairBody (Term.subst a x r) (Term.subst b x r) := rfl

/-- Free-variable count of `pairBody a b` is the sum of the counts in `a` and `b`. -/
@[simp] theorem pairBody_countFVar (a b : Term ℕ) (x : ℕ) :
    (pairBody a b).countFVar x = a.countFVar x + b.countFVar x := by
  simp [pairBody]

/-- Opening the Figure 1 abstraction body `λy. y x x` with `r` yields `pairBody r r`. -/
theorem open'_fig1Body (r : Term ℕ) :
    Term.open' (Term.abs (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1))) r =
      pairBody r r := by
  simp [pairBody]

/-- `counterexampleTerm` is the application of the Figure 1 abstraction to `○`. -/
theorem counterexampleTerm_eq_app :
    counterexampleTerm =
      Term.app (Term.abs (Term.abs (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1))))
        Term.coin := rfl

/-- `fig1LeftDist` is the pushforward of `halfPMF 1 0` along `r ↦ pairBody r r`. -/
theorem fig1LeftDist_eq_pmfMap :
    fig1LeftDist = pmfMap (fun r ↦ pairBody r r) (halfPMF Term.one Term.zero) := by
  rw [fig1LeftDist, map_halfPMF]

private theorem lc_pairBody {a b : Term ℕ} (ha : Term.LC a) (hb : Term.LC b) :
    Term.LC (pairBody a b) := by
  refine Term.LC.abs ∅ fun y _ ↦ ?_
  have ha' := Term.open'_lc ha (Term.fvar y)
  have hb' := Term.open'_lc hb (Term.fvar y)
  simpa [pairBody, ha', hb'] using
    Term.LC.app (Term.LC.app (Term.LC.fvar y) ha) hb

private theorem normal_pairBody_bool {a b : Term ℕ}
    (ha : a = Term.one ∨ a = Term.zero) (hb : b = Term.one ∨ b = Term.zero) :
    Relation.Normal (BaseRed (Var := ℕ)) (pairBody a b) := by
  have hna : Relation.Normal (BaseRed (Var := ℕ)) a := by
    rcases ha with rfl | rfl
    · exact normal_one
    · exact normal_zero
  have hnb : Relation.Normal (BaseRed (Var := ℕ)) b := by
    rcases hb with rfl | rfl
    · exact normal_one
    · exact normal_zero
  have hfv : 0 ∉ (Term.app (Term.app (Term.bvar 0) a) b).fv := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  refine normal_abs_of_fresh hfv ?_
  rw [normal_baseRel_iff] at hna hnb ⊢
  have hoa : Term.open' a (Term.fvar 0) = a := by
    rcases ha with rfl | rfl <;> rfl
  have hob : Term.open' b (Term.fvar 0) = b := by
    rcases hb with rfl | rfl <;> rfl
  intro μ hstep
  simp only [Term.open'_app, Term.open'_bvar, ↓reduceIte, hoa, hob] at hstep
  cases hstep with
  | app_left h1 _ =>
    cases h1 with
    | app_left h2 _ => cases h2
    | app_right _ h2 => exact hna _ h2
  | app_right _ h1 => exact hnb _ h1

private theorem lc_counterexampleAbs :
    Term.LC (Term.abs (Term.abs
      (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1))) : Term ℕ) := by
  refine Term.LC.abs ∅ fun x _ ↦ ?_
  rw [open'_fig1Body]
  exact lc_pairBody (Term.LC.fvar x) (Term.LC.fvar x)

/-- Left branch of Figure 1: `(λx. λy. y x x) ○ ⇝* [(1/2, λy. y 1 1), (1/2, λy. y 0 0)]`. -/
theorem fig1_left_reduction :
    DistSteps (Step (Var := ℕ)) (PMF.pure counterexampleTerm) fig1LeftDist := by
  have h1 : Step counterexampleTerm
      (pmfMap (fun r ↦ Term.app
        (Term.abs (Term.abs (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1))))
        r) coinPMF) :=
    Step.app_right lc_counterexampleAbs Step.coin
  have hstep1 : DistSteps (Step (Var := ℕ)) (PMF.pure counterexampleTerm)
      (halfPMF (Term.app (Term.abs (Term.abs
        (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1)))) Term.one)
        (Term.app (Term.abs (Term.abs
        (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1)))) Term.zero)) := by
    simpa [pmfMap_coinPMF] using DistSteps.single h1
  refine hstep1.trans ?_
  have hbeta1 : Step (Term.app (Term.abs (Term.abs
      (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1)))) Term.one)
      (PMF.pure (pairBody Term.one Term.one)) := by
    simpa [open'_fig1Body, pairBody] using Step.beta lc_counterexampleAbs Term.LC.one
  have hbeta0 : Step (Term.app (Term.abs (Term.abs
      (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1)))) Term.zero)
      (PMF.pure (pairBody Term.zero Term.zero)) := by
    simpa [open'_fig1Body, pairBody] using Step.beta lc_counterexampleAbs Term.LC.zero
  have h2 : DistStep (Step (Var := ℕ))
      (halfPMF (Term.app (Term.abs (Term.abs
        (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1)))) Term.one)
        (Term.app (Term.abs (Term.abs
        (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1)))) Term.zero))
      fig1LeftDist := by
    refine ⟨fun u ↦
      if u = Term.app (Term.abs (Term.abs
        (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1)))) Term.one
      then PMF.pure (pairBody Term.one Term.one)
      else PMF.pure (pairBody Term.zero Term.zero), ?_, ?_⟩
    · intro a ha
      rw [support_halfPMF] at ha
      rcases ha with rfl | rfl
      · simp only [↓reduceIte]
        exact ConvexStep.single hbeta1
      · have hne : (Term.app (Term.abs (Term.abs
            (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1)))) Term.zero : Term ℕ) ≠
          Term.app (Term.abs (Term.abs
            (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1)))) Term.one := by
          simp
        simp only [hne, ↓reduceIte]
        exact ConvexStep.single hbeta0
    · ext x
      rw [bind_halfPMF_apply, fig1LeftDist, halfPMF_apply]
      have hne : (Term.app (Term.abs (Term.abs
            (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1)))) Term.zero : Term ℕ) ≠
          Term.app (Term.abs (Term.abs
            (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1)))) Term.one := by
        simp
      simp [hne, PMF.pure_apply]
  exact Relation.ReflTransGen.single h2

/-- Right branch of Figure 1: `(λx. λy. y x x) ○ ⇝* [(1/4, λy. y b₁ b₂)]`. -/
theorem fig1_right_reduction :
    DistSteps (Step (Var := ℕ)) (PMF.pure counterexampleTerm) fig1RightDist := by
  have hbeta : Step counterexampleTerm (PMF.pure (pairBody Term.coin Term.coin)) := by
    simpa [counterexampleTerm, open'_fig1Body, pairBody] using
      Step.beta lc_counterexampleAbs Term.LC.coin
  have hcoin1 : Step (pairBody Term.coin Term.coin)
      (halfPMF (pairBody Term.one Term.coin) (pairBody Term.zero Term.coin)) := by
    refine Step.abs_coin ∅ fun y _ ↦ ?_
    simp only [Term.open'_app, Term.open'_bvar, ↓reduceIte,
      Term.open'_coin, Term.open'_one, Term.open'_zero]
    have hstep := Step.app_left (Step.app_right (Term.LC.fvar y) Step.coin) Term.LC.coin
    simpa [pmfMap_coinPMF] using hstep
  have hcoin2 : ∀ a : Term ℕ, Term.LC a →
      Step (pairBody a Term.coin) (halfPMF (pairBody a Term.one) (pairBody a Term.zero)) := by
    intro a ha
    refine Step.abs_coin ∅ fun y _ ↦ ?_
    have hoa := Term.open'_lc ha (Term.fvar y)
    simp only [Term.open'_app, Term.open'_bvar, ↓reduceIte, hoa,
      Term.open'_coin, Term.open'_one, Term.open'_zero]
    have hstep := Step.app_right (Term.LC.app (Term.LC.fvar y) ha) Step.coin
    simpa [pmfMap_coinPMF] using hstep
  have hstep12 : DistSteps (Step (Var := ℕ)) (PMF.pure counterexampleTerm)
      (pmfMap (fun a ↦ pairBody a Term.coin) (halfPMF Term.one Term.zero)) := by
    simpa [map_halfPMF] using (DistSteps.single hbeta).trans (DistSteps.single hcoin1)
  refine hstep12.trans ?_
  refine DistSteps.pmfMap_to_bind (halfPMF_support_finite (Term.one : Term ℕ) Term.zero)
    fun a ha ↦ ?_
  rw [support_halfPMF] at ha
  have hlc : Term.LC a := by
    rcases ha with rfl | rfl
    · exact Term.LC.one
    · exact Term.LC.zero
  simpa [map_halfPMF] using DistSteps.single (hcoin2 a hlc)

/-- Both Figure 1 target distributions are in normal form. -/
theorem fig1LeftDist_normal : IsNormalDist (Step (Var := ℕ)) fig1LeftDist := by
  intro t ht
  rw [fig1LeftDist, support_halfPMF] at ht
  rcases ht with rfl | rfl
  · exact normal_pairBody_bool (Or.inl rfl) (Or.inl rfl)
  · exact normal_pairBody_bool (Or.inr rfl) (Or.inr rfl)

/-- The right Figure 1 target distribution is in normal form. -/
theorem fig1RightDist_normal : IsNormalDist (Step (Var := ℕ)) fig1RightDist := by
  intro t ht
  rw [fig1RightDist, PMF.mem_support_bind_iff] at ht
  obtain ⟨a, ha, ht⟩ := ht
  rw [mem_support_pmfMap_iff] at ht
  obtain ⟨b, hb, rfl⟩ := ht
  rw [support_halfPMF] at ha hb
  exact normal_pairBody_bool ha hb

/-- Figure 1 distributions disagree on `λy. y 0 1` (`0 ≠ 1/4`). -/
theorem fig1LeftDist_ne_fig1RightDist : fig1LeftDist ≠ fig1RightDist := by
  intro h
  have hval := congrArg (fun D : PMF (Term ℕ) ↦ D (pairBody Term.zero Term.one)) h
  have hl : fig1LeftDist (pairBody Term.zero Term.one) = 0 := by
    rw [fig1LeftDist, halfPMF_apply]
    have h1 : pairBody Term.zero Term.one ≠ pairBody Term.one Term.one := by
      simp [pairBody]
    have h2 : pairBody Term.zero Term.one ≠ pairBody Term.zero Term.zero := by
      simp [pairBody]
    simp [h1, h2]
  have hr : fig1RightDist (pairBody Term.zero Term.one) ≠ 0 := by
    rw [← PMF.mem_support_iff, fig1RightDist, PMF.mem_support_bind_iff]
    refine ⟨Term.zero, by simp, ?_⟩
    rw [mem_support_pmfMap_iff]
    exact ⟨Term.one, by simp, rfl⟩
  exact hr (hval.symm.trans hl)

/-- **Non-confluence of $\lambda_\circ$** (Section 1 / Section 2, Figure 1 `fig:noconfl`):
`DistStep Step` is not confluent on $\lambda_\circ$. -/
theorem not_probConfluent_lambdaCoin :
    ¬ Relation.Confluent (DistStep (Step (Var := ℕ))) := by
  intro hconf
  obtain ⟨ν, h1, h2⟩ := hconf fig1_left_reduction fig1_right_reduction
  have heq1 : ν = fig1LeftDist := DistSteps.eq_of_normal fig1LeftDist_normal h1
  have heq2 : ν = fig1RightDist := DistSteps.eq_of_normal fig1RightDist_normal h2
  exact fig1LeftDist_ne_fig1RightDist (heq1.symm.trans heq2)

end Figure1

end Papers.arxiv_2106_06633
