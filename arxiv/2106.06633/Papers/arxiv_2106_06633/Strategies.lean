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

/-! # Deterministic Reduction Strategies for $\lambda_\circ$ (Section 3.1)

Formalizes Section 3.1 (`sec:strategy`) of Romero and Díaz-Caro (`arXiv:2106.06633`): defining
a deterministic reduction strategy eliminates all critical pairs and yields probabilistic
confluence. We define normalizing call-by-name (`StepCBN`) and call-by-value (`StepCBV`)
strategies, prove both are deterministic (`Relator.RightUnique`) subrelations of `Step`,
establish their probabilistic confluence on simply typed $\lambda_\circ$ terms, and prove that
on the Figure 1 counterexample term `(λx. λy. y x x) ○`, call-by-name takes the right path
while call-by-value takes the left path.

## Main definitions

* `StepCBN`: normalizing call-by-name (leftmost-outermost) strategy for $\lambda_\circ$.
* `StepCBV`: normalizing call-by-value strategy for $\lambda_\circ$.

## Main results

* `StepCBN.rightUnique`, `StepCBV.rightUnique`: both strategies are deterministic.
* `cbn_probConfluent`, `cbv_probConfluent`: probabilistic confluence of `StepCBN` and `StepCBV`
  on simply typed $\lambda_\circ$ terms.
* `cbn_fig1_right`, `cbv_fig1_left`: on Figure 1's term, `StepCBN` reaches `fig1RightDist` and
  `StepCBV` reaches `fig1LeftDist`.
-/

public section

namespace Papers.arxiv_2106_06633

universe u

section Strategies

variable {Var : Type u}

/-- Normalizing call-by-name (leftmost-outermost) one-step strategy for $\lambda_\circ$
(Section 3.1). Head β- and conditional redexes fire immediately before reducing arguments or
branches. -/
inductive StepCBN : Term Var → PMF (Term Var) → Prop
  /-- Call-by-name β-reduction (without reducing argument `r` first). -/
  | beta {t r : Term Var} (ht : Term.LC (Term.abs t)) (hr : Term.LC r) :
      StepCBN (Term.app (Term.abs t) r) (PMF.pure (Term.open' t r))
  /-- Conditional true branch. -/
  | ite_one {u v : Term Var} (hu : Term.LC u) (hv : Term.LC v) :
      StepCBN (Term.ite Term.one u v) (PMF.pure u)
  /-- Conditional false branch. -/
  | ite_zero {u v : Term Var} (hu : Term.LC u) (hv : Term.LC v) :
      StepCBN (Term.ite Term.zero u v) (PMF.pure v)
  /-- Coin toss. -/
  | coin : StepCBN Term.coin coinPMF
  /-- Deterministic reduction under λ-abstraction. -/
  | abs_det (L : Finset Var) {t t' : Term Var}
      (h : ∀ x ∉ L,
        StepCBN (Term.open' t (Term.fvar x)) (PMF.pure (Term.open' t' (Term.fvar x)))) :
      StepCBN (Term.abs t) (PMF.pure (Term.abs t'))
  /-- Probabilistic coin reduction under λ-abstraction. -/
  | abs_coin (L : Finset Var) {t t₁ t₀ : Term Var}
      (h : ∀ x ∉ L, StepCBN (Term.open' t (Term.fvar x))
        (halfPMF (Term.open' t₁ (Term.fvar x)) (Term.open' t₀ (Term.fvar x)))) :
      StepCBN (Term.abs t) (halfPMF (Term.abs t₁) (Term.abs t₀))
  /-- Application head reduction (when head is not a λ-abstraction). -/
  | app_left {t s : Term Var} {μ : PMF (Term Var)}
      (hnot : ∀ b, t ≠ Term.abs b) (ht : StepCBN t μ) (hs : Term.LC s) :
      StepCBN (Term.app t s) (pmfMap (fun r ↦ Term.app r s) μ)
  /-- Application argument reduction (only once non-abstraction head is normal). -/
  | app_right {s t : Term Var} {μ : PMF (Term Var)}
      (hnot : ∀ b, s ≠ Term.abs b) (hnorm : Relation.Normal (BaseRed (Var := Var)) s)
      (hs : Term.LC s) (ht : StepCBN t μ) :
      StepCBN (Term.app s t) (pmfMap (fun r ↦ Term.app s r) μ)
  /-- Conditional guard reduction (when guard is neither `1` nor `0`). -/
  | ite_cond {c u v : Term Var} {μ : PMF (Term Var)}
      (hne1 : c ≠ Term.one) (hne0 : c ≠ Term.zero)
      (hc : StepCBN c μ) (hu : Term.LC u) (hv : Term.LC v) :
      StepCBN (Term.ite c u v) (pmfMap (fun r ↦ Term.ite r u v) μ)
  /-- Conditional `then`-branch reduction (once non-boolean guard is normal). -/
  | ite_then {c u v : Term Var} {μ : PMF (Term Var)}
      (hne1 : c ≠ Term.one) (hne0 : c ≠ Term.zero)
      (hnc : Relation.Normal (BaseRed (Var := Var)) c) (hc : Term.LC c)
      (hu : StepCBN u μ) (hv : Term.LC v) :
      StepCBN (Term.ite c u v) (pmfMap (fun r ↦ Term.ite c r v) μ)
  /-- Conditional `else`-branch reduction (once guard and `then`-branch are normal). -/
  | ite_else {c u v : Term Var} {μ : PMF (Term Var)}
      (hne1 : c ≠ Term.one) (hne0 : c ≠ Term.zero)
      (hnc : Relation.Normal (BaseRed (Var := Var)) c)
      (hnu : Relation.Normal (BaseRed (Var := Var)) u)
      (hc : Term.LC c) (hu : Term.LC u) (hv : StepCBN v μ) :
      StepCBN (Term.ite c u v) (pmfMap (fun r ↦ Term.ite c u r) μ)

/-- Normalizing call-by-value one-step strategy for $\lambda_\circ$ (Section 3.1).
In an application `(λx. t) r`, the argument `r` is reduced to normal form before β-reduction. -/
inductive StepCBV : Term Var → PMF (Term Var) → Prop
  /-- Call-by-value β-reduction (only once argument `r` is normal). -/
  | beta {t r : Term Var} (ht : Term.LC (Term.abs t))
      (hnorm : Relation.Normal (BaseRed (Var := Var)) r) (hr : Term.LC r) :
      StepCBV (Term.app (Term.abs t) r) (PMF.pure (Term.open' t r))
  /-- Argument reduction of a β-redex before β-contraction. -/
  | app_right_abs {t r : Term Var} {μ : PMF (Term Var)}
      (ht : Term.LC (Term.abs t)) (hr : StepCBV r μ) :
      StepCBV (Term.app (Term.abs t) r) (pmfMap (fun r' ↦ Term.app (Term.abs t) r') μ)
  /-- Conditional true branch. -/
  | ite_one {u v : Term Var} (hu : Term.LC u) (hv : Term.LC v) :
      StepCBV (Term.ite Term.one u v) (PMF.pure u)
  /-- Conditional false branch. -/
  | ite_zero {u v : Term Var} (hu : Term.LC u) (hv : Term.LC v) :
      StepCBV (Term.ite Term.zero u v) (PMF.pure v)
  /-- Coin toss. -/
  | coin : StepCBV Term.coin coinPMF
  /-- Deterministic reduction under λ-abstraction. -/
  | abs_det (L : Finset Var) {t t' : Term Var}
      (h : ∀ x ∉ L,
        StepCBV (Term.open' t (Term.fvar x)) (PMF.pure (Term.open' t' (Term.fvar x)))) :
      StepCBV (Term.abs t) (PMF.pure (Term.abs t'))
  /-- Probabilistic coin reduction under λ-abstraction. -/
  | abs_coin (L : Finset Var) {t t₁ t₀ : Term Var}
      (h : ∀ x ∉ L, StepCBV (Term.open' t (Term.fvar x))
        (halfPMF (Term.open' t₁ (Term.fvar x)) (Term.open' t₀ (Term.fvar x)))) :
      StepCBV (Term.abs t) (halfPMF (Term.abs t₁) (Term.abs t₀))
  /-- Application head reduction (when head is not a λ-abstraction). -/
  | app_left {t s : Term Var} {μ : PMF (Term Var)}
      (hnot : ∀ b, t ≠ Term.abs b) (ht : StepCBV t μ) (hs : Term.LC s) :
      StepCBV (Term.app t s) (pmfMap (fun r ↦ Term.app r s) μ)
  /-- Application argument reduction (when non-abstraction head is normal). -/
  | app_right {s t : Term Var} {μ : PMF (Term Var)}
      (hnot : ∀ b, s ≠ Term.abs b) (hnorm : Relation.Normal (BaseRed (Var := Var)) s)
      (hs : Term.LC s) (ht : StepCBV t μ) :
      StepCBV (Term.app s t) (pmfMap (fun r ↦ Term.app s r) μ)
  /-- Conditional guard reduction (when guard is neither `1` nor `0`). -/
  | ite_cond {c u v : Term Var} {μ : PMF (Term Var)}
      (hne1 : c ≠ Term.one) (hne0 : c ≠ Term.zero)
      (hc : StepCBV c μ) (hu : Term.LC u) (hv : Term.LC v) :
      StepCBV (Term.ite c u v) (pmfMap (fun r ↦ Term.ite r u v) μ)
  /-- Conditional `then`-branch reduction (once non-boolean guard is normal). -/
  | ite_then {c u v : Term Var} {μ : PMF (Term Var)}
      (hne1 : c ≠ Term.one) (hne0 : c ≠ Term.zero)
      (hnc : Relation.Normal (BaseRed (Var := Var)) c) (hc : Term.LC c)
      (hu : StepCBV u μ) (hv : Term.LC v) :
      StepCBV (Term.ite c u v) (pmfMap (fun r ↦ Term.ite c r v) μ)
  /-- Conditional `else`-branch reduction (once guard and `then`-branch are normal). -/
  | ite_else {c u v : Term Var} {μ : PMF (Term Var)}
      (hne1 : c ≠ Term.one) (hne0 : c ≠ Term.zero)
      (hnc : Relation.Normal (BaseRed (Var := Var)) c)
      (hnu : Relation.Normal (BaseRed (Var := Var)) u)
      (hc : Term.LC c) (hu : Term.LC u) (hv : StepCBV v μ) :
      StepCBV (Term.ite c u v) (pmfMap (fun r ↦ Term.ite c u r) μ)

/-- `StepCBN` is a subrelation of `Step`. -/
theorem StepCBN.toStep {t : Term Var} {μ : PMF (Term Var)} (h : StepCBN t μ) : Step t μ := by
  induction h with
  | beta ht hr => exact Step.beta ht hr
  | ite_one hu hv => exact Step.ite_one hu hv
  | ite_zero hu hv => exact Step.ite_zero hu hv
  | coin => exact Step.coin
  | abs_det L _ ih => exact Step.abs_det L ih
  | abs_coin L _ ih => exact Step.abs_coin L ih
  | app_left _ _ hs ih => exact Step.app_left ih hs
  | app_right _ _ hs _ ih => exact Step.app_right hs ih
  | ite_cond _ _ _ hu hv ih => exact Step.ite_cond ih hu hv
  | ite_then _ _ _ hc _ hv ih => exact Step.ite_then hc ih hv
  | ite_else _ _ _ _ hc hu _ ih => exact Step.ite_else hc hu ih

/-- `StepCBV` is a subrelation of `Step`. -/
theorem StepCBV.toStep {t : Term Var} {μ : PMF (Term Var)} (h : StepCBV t μ) : Step t μ := by
  induction h with
  | beta ht _ hr => exact Step.beta ht hr
  | app_right_abs ht _ ih => exact Step.app_right ht ih
  | ite_one hu hv => exact Step.ite_one hu hv
  | ite_zero hu hv => exact Step.ite_zero hu hv
  | coin => exact Step.coin
  | abs_det L _ ih => exact Step.abs_det L ih
  | abs_coin L _ ih => exact Step.abs_coin L ih
  | app_left _ _ hs ih => exact Step.app_left ih hs
  | app_right _ _ hs _ ih => exact Step.app_right hs ih
  | ite_cond _ _ _ hu hv ih => exact Step.ite_cond ih hu hv
  | ite_then _ _ _ hc _ hv ih => exact Step.ite_then hc ih hv
  | ite_else _ _ _ _ hc hu _ ih => exact Step.ite_else hc hu ih

section Determinism

private theorem abs_pmf_eq_of_open_eq [DecidableEq Var] {t₁ t₂ : Term Var} {x : Var}
    (h1 : x ∉ t₁.fv) (h2 : x ∉ t₂.fv)
    (heq : PMF.pure (Term.open' t₁ (Term.fvar x)) = PMF.pure (Term.open' t₂ (Term.fvar x))) :
    PMF.pure (Term.abs t₁) = PMF.pure (Term.abs t₂) := by
  have hmem : Term.open' t₁ (Term.fvar x) = Term.open' t₂ (Term.fvar x) := by
    have hsupp := congrArg PMF.support heq
    rw [PMF.support_pure, PMF.support_pure] at hsupp
    exact Set.mem_singleton_iff.mp (hsupp ▸ Set.mem_singleton _)
  rw [Term.open'_fvar_inj h1 h2 hmem]

private theorem abs_pure_half_eq [DecidableEq Var] {t' t₁ t₀ : Term Var} {x : Var}
    (h' : x ∉ t'.fv) (h1 : x ∉ t₁.fv) (h0 : x ∉ t₀.fv)
    (heq : PMF.pure (Term.open' t' (Term.fvar x)) =
      halfPMF (Term.open' t₁ (Term.fvar x)) (Term.open' t₀ (Term.fvar x))) :
    PMF.pure (Term.abs t') = halfPMF (Term.abs t₁) (Term.abs t₀) := by
  have hsupp := congrArg PMF.support heq
  rw [PMF.support_pure, support_halfPMF] at hsupp
  have ht1 : Term.open' t₁ (Term.fvar x) = Term.open' t' (Term.fvar x) :=
    Set.mem_singleton_iff.mp (hsupp.symm ▸ Set.mem_insert _ _)
  have ht0 : Term.open' t₀ (Term.fvar x) = Term.open' t' (Term.fvar x) :=
    Set.mem_singleton_iff.mp (hsupp.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [Term.open'_fvar_inj h1 h' ht1, Term.open'_fvar_inj h0 h' ht0, halfPMF_self]

private theorem abs_half_half_eq [DecidableEq Var] {a₁ a₀ b₁ b₀ : Term Var} {x : Var}
    (ha1 : x ∉ a₁.fv) (ha0 : x ∉ a₀.fv) (hb1 : x ∉ b₁.fv) (hb0 : x ∉ b₀.fv)
    (heq : halfPMF (Term.open' a₁ (Term.fvar x)) (Term.open' a₀ (Term.fvar x)) =
      halfPMF (Term.open' b₁ (Term.fvar x)) (Term.open' b₀ (Term.fvar x))) :
    halfPMF (Term.abs a₁) (Term.abs a₀) = halfPMF (Term.abs b₁) (Term.abs b₀) := by
  rcases halfPMF_eq_halfPMF_iff.mp heq with ⟨h1, h0⟩ | ⟨h1, h0⟩
  · rw [Term.open'_fvar_inj ha1 hb1 h1, Term.open'_fvar_inj ha0 hb0 h0]
  · rw [Term.open'_fvar_inj ha1 hb0 h1, Term.open'_fvar_inj ha0 hb1 h0, halfPMF_comm]

variable [Cslib.HasFresh Var]

/-- Call-by-name `StepCBN` is deterministic (`Relator.RightUnique`). -/
theorem StepCBN.rightUnique : Relator.RightUnique (StepCBN (Var := Var)) := by
  classical
  intro t μ₁ μ₂ h1 h2
  induction h1 generalizing μ₂ with
  | beta _ _ =>
    cases h2 with
    | beta _ _ => rfl
    | app_left hnot _ _ => exact (hnot _ rfl).elim
    | app_right hnot _ _ _ => exact (hnot _ rfl).elim
  | ite_one _ _ =>
    cases h2 with
    | ite_one _ _ => rfl
    | ite_cond hne1 _ _ _ _ => exact (hne1 rfl).elim
    | ite_then hne1 _ _ _ _ _ => exact (hne1 rfl).elim
    | ite_else hne1 _ _ _ _ _ _ => exact (hne1 rfl).elim
  | ite_zero _ _ =>
    cases h2 with
    | ite_zero _ _ => rfl
    | ite_cond _ hne0 _ _ _ => exact (hne0 rfl).elim
    | ite_then _ hne0 _ _ _ _ => exact (hne0 rfl).elim
    | ite_else _ hne0 _ _ _ _ _ => exact (hne0 rfl).elim
  | coin =>
    cases h2 with
    | coin => rfl
  | @abs_det L₁ t t' _ ih =>
    cases h2 with
    | @abs_det L₂ _ t'' h2' =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L₁ ∪ L₂ ∪ t'.fv ∪ t''.fv)
      simp only [Finset.mem_union, not_or] at hx
      exact abs_pmf_eq_of_open_eq hx.1.2 hx.2 (ih x hx.1.1.1 (h2' x hx.1.1.2))
    | @abs_coin L₂ _ t₁ t₀ h2' =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L₁ ∪ L₂ ∪ t'.fv ∪ t₁.fv ∪ t₀.fv)
      simp only [Finset.mem_union, not_or] at hx
      exact abs_pure_half_eq hx.1.1.2 hx.1.2 hx.2 (ih x hx.1.1.1.1 (h2' x hx.1.1.1.2))
  | @abs_coin L₁ t t₁ t₀ _ ih =>
    cases h2 with
    | @abs_det L₂ _ t' h2' =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L₁ ∪ L₂ ∪ t'.fv ∪ t₁.fv ∪ t₀.fv)
      simp only [Finset.mem_union, not_or] at hx
      exact (abs_pure_half_eq hx.1.1.2 hx.1.2 hx.2 (ih x hx.1.1.1.1 (h2' x hx.1.1.1.2)).symm).symm
    | @abs_coin L₂ _ s₁ s₀ h2' =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L₁ ∪ L₂ ∪ t₁.fv ∪ t₀.fv ∪ s₁.fv ∪ s₀.fv)
      simp only [Finset.mem_union, not_or] at hx
      exact abs_half_half_eq hx.1.1.1.2 hx.1.1.2 hx.1.2 hx.2
        (ih x hx.1.1.1.1.1 (h2' x hx.1.1.1.1.2))
  | app_left hnot ht _ ih =>
    cases h2 with
    | beta _ _ => exact (hnot _ rfl).elim
    | app_left _ ht' _ => rw [ih ht']
    | app_right _ hnorm _ _ =>
      exact ((normal_baseRel_iff _ _).mp hnorm _ ht.toStep).elim
  | app_right hnot hnorm _ _ ih =>
    cases h2 with
    | beta _ _ => exact (hnot _ rfl).elim
    | app_left _ ht' _ =>
      exact ((normal_baseRel_iff _ _).mp hnorm _ ht'.toStep).elim
    | app_right _ _ _ ht' => rw [ih ht']
  | ite_cond hne1 hne0 hc _ _ ih =>
    cases h2 with
    | ite_one _ _ => exact (hne1 rfl).elim
    | ite_zero _ _ => exact (hne0 rfl).elim
    | ite_cond _ _ hc' _ _ => rw [ih hc']
    | ite_then _ _ hnc _ _ _ =>
      exact ((normal_baseRel_iff _ _).mp hnc _ hc.toStep).elim
    | ite_else _ _ hnc _ _ _ _ =>
      exact ((normal_baseRel_iff _ _).mp hnc _ hc.toStep).elim
  | ite_then hne1 hne0 hnc _ hu _ ih =>
    cases h2 with
    | ite_one _ _ => exact (hne1 rfl).elim
    | ite_zero _ _ => exact (hne0 rfl).elim
    | ite_cond _ _ hc' _ _ =>
      exact ((normal_baseRel_iff _ _).mp hnc _ hc'.toStep).elim
    | ite_then _ _ _ _ hu' _ => rw [ih hu']
    | ite_else _ _ _ hnu _ _ _ =>
      exact ((normal_baseRel_iff _ _).mp hnu _ hu.toStep).elim
  | ite_else hne1 hne0 hnc hnu _ _ _ ih =>
    cases h2 with
    | ite_one _ _ => exact (hne1 rfl).elim
    | ite_zero _ _ => exact (hne0 rfl).elim
    | ite_cond _ _ hc' _ _ =>
      exact ((normal_baseRel_iff _ _).mp hnc _ hc'.toStep).elim
    | ite_then _ _ _ _ hu' _ =>
      exact ((normal_baseRel_iff _ _).mp hnu _ hu'.toStep).elim
    | ite_else _ _ _ _ _ _ hv' => rw [ih hv']

/-- Call-by-value `StepCBV` is deterministic (`Relator.RightUnique`). -/
theorem StepCBV.rightUnique : Relator.RightUnique (StepCBV (Var := Var)) := by
  classical
  intro t μ₁ μ₂ h1 h2
  induction h1 generalizing μ₂ with
  | beta _ hnorm _ =>
    cases h2 with
    | beta _ _ _ => rfl
    | app_right_abs _ hr' =>
      exact ((normal_baseRel_iff _ _).mp hnorm _ hr'.toStep).elim
    | app_left hnot _ _ => exact (hnot _ rfl).elim
    | app_right hnot _ _ _ => exact (hnot _ rfl).elim
  | app_right_abs _ hr ih =>
    cases h2 with
    | beta _ hnorm _ =>
      exact ((normal_baseRel_iff _ _).mp hnorm _ hr.toStep).elim
    | app_right_abs _ hr' => rw [ih hr']
    | app_left hnot _ _ => exact (hnot _ rfl).elim
    | app_right hnot _ _ _ => exact (hnot _ rfl).elim
  | ite_one _ _ =>
    cases h2 with
    | ite_one _ _ => rfl
    | ite_cond hne1 _ _ _ _ => exact (hne1 rfl).elim
    | ite_then hne1 _ _ _ _ _ => exact (hne1 rfl).elim
    | ite_else hne1 _ _ _ _ _ _ => exact (hne1 rfl).elim
  | ite_zero _ _ =>
    cases h2 with
    | ite_zero _ _ => rfl
    | ite_cond _ hne0 _ _ _ => exact (hne0 rfl).elim
    | ite_then _ hne0 _ _ _ _ => exact (hne0 rfl).elim
    | ite_else _ hne0 _ _ _ _ _ => exact (hne0 rfl).elim
  | coin =>
    cases h2 with
    | coin => rfl
  | @abs_det L₁ t t' _ ih =>
    cases h2 with
    | @abs_det L₂ _ t'' h2' =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L₁ ∪ L₂ ∪ t'.fv ∪ t''.fv)
      simp only [Finset.mem_union, not_or] at hx
      exact abs_pmf_eq_of_open_eq hx.1.2 hx.2 (ih x hx.1.1.1 (h2' x hx.1.1.2))
    | @abs_coin L₂ _ t₁ t₀ h2' =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L₁ ∪ L₂ ∪ t'.fv ∪ t₁.fv ∪ t₀.fv)
      simp only [Finset.mem_union, not_or] at hx
      exact abs_pure_half_eq hx.1.1.2 hx.1.2 hx.2 (ih x hx.1.1.1.1 (h2' x hx.1.1.1.2))
  | @abs_coin L₁ t t₁ t₀ _ ih =>
    cases h2 with
    | @abs_det L₂ _ t' h2' =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L₁ ∪ L₂ ∪ t'.fv ∪ t₁.fv ∪ t₀.fv)
      simp only [Finset.mem_union, not_or] at hx
      exact (abs_pure_half_eq hx.1.1.2 hx.1.2 hx.2 (ih x hx.1.1.1.1 (h2' x hx.1.1.1.2)).symm).symm
    | @abs_coin L₂ _ s₁ s₀ h2' =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L₁ ∪ L₂ ∪ t₁.fv ∪ t₀.fv ∪ s₁.fv ∪ s₀.fv)
      simp only [Finset.mem_union, not_or] at hx
      exact abs_half_half_eq hx.1.1.1.2 hx.1.1.2 hx.1.2 hx.2
        (ih x hx.1.1.1.1.1 (h2' x hx.1.1.1.1.2))
  | app_left hnot ht _ ih =>
    cases h2 with
    | beta _ _ _ => exact (hnot _ rfl).elim
    | app_right_abs _ _ => exact (hnot _ rfl).elim
    | app_left _ ht' _ => rw [ih ht']
    | app_right _ hnorm _ _ =>
      exact ((normal_baseRel_iff _ _).mp hnorm _ ht.toStep).elim
  | app_right hnot hnorm _ _ ih =>
    cases h2 with
    | beta _ _ _ => exact (hnot _ rfl).elim
    | app_right_abs _ _ => exact (hnot _ rfl).elim
    | app_left _ ht' _ =>
      exact ((normal_baseRel_iff _ _).mp hnorm _ ht'.toStep).elim
    | app_right _ _ _ ht' => rw [ih ht']
  | ite_cond hne1 hne0 hc _ _ ih =>
    cases h2 with
    | ite_one _ _ => exact (hne1 rfl).elim
    | ite_zero _ _ => exact (hne0 rfl).elim
    | ite_cond _ _ hc' _ _ => rw [ih hc']
    | ite_then _ _ hnc _ _ _ =>
      exact ((normal_baseRel_iff _ _).mp hnc _ hc.toStep).elim
    | ite_else _ _ hnc _ _ _ _ =>
      exact ((normal_baseRel_iff _ _).mp hnc _ hc.toStep).elim
  | ite_then hne1 hne0 hnc _ hu _ ih =>
    cases h2 with
    | ite_one _ _ => exact (hne1 rfl).elim
    | ite_zero _ _ => exact (hne0 rfl).elim
    | ite_cond _ _ hc' _ _ =>
      exact ((normal_baseRel_iff _ _).mp hnc _ hc'.toStep).elim
    | ite_then _ _ _ _ hu' _ => rw [ih hu']
    | ite_else _ _ _ hnu _ _ _ =>
      exact ((normal_baseRel_iff _ _).mp hnu _ hu.toStep).elim
  | ite_else hne1 hne0 hnc hnu _ _ _ ih =>
    cases h2 with
    | ite_one _ _ => exact (hne1 rfl).elim
    | ite_zero _ _ => exact (hne0 rfl).elim
    | ite_cond _ _ hc' _ _ =>
      exact ((normal_baseRel_iff _ _).mp hnc _ hc'.toStep).elim
    | ite_then _ _ _ _ hu' _ =>
      exact ((normal_baseRel_iff _ _).mp hnu _ hu'.toStep).elim
    | ite_else _ _ _ _ _ _ hv' => rw [ih hv']

/-- **Probabilistic confluence of Call-by-Name** (Section 3.1): on finitely-supported
distributions of simply typed $\lambda_\circ$ terms, `StepCBN` is probabilistically confluent
with unique normal-form distributions. -/
theorem cbn_probConfluent {D D₁ D₂ : PMF (Term Var)} (hDfin : D.support.Finite)
    (hDtyped : ∀ t ∈ D.support, ∃ Γ A, HasType Γ t A)
    (h1 : DistSteps (StepCBN (Var := Var)) D D₁)
    (h2 : DistSteps (StepCBN (Var := Var)) D D₂) :
    ∃ ν : PMF (Term Var), IsNormalDist (StepCBN (Var := Var)) ν ∧
      DistSteps (StepCBN (Var := Var)) D₁ ν ∧ DistSteps (StepCBN (Var := Var)) D₂ ν := by
  refine deterministic_strategy_confluent
    (P := fun t ↦ ∃ Γ A, HasType Γ t A)
    (fun a b ⟨Γ, A, ht⟩ ⟨μ, hs, hb⟩ ↦ ⟨Γ, A, ht.subject_reduction hs.toStep hb⟩)
    (fun _ _ hs ↦ hs.toStep.support_finite)
    (fun a ⟨Γ, A, ht⟩ ↦ ht.sn.of_le fun _ _ ⟨μ, hs, hb⟩ ↦ ⟨μ, hs.toStep, hb⟩)
    StepCBN.rightUnique hDfin hDtyped h1 h2

/-- **Probabilistic confluence of Call-by-Value** (Section 3.1): on finitely-supported
distributions of simply typed $\lambda_\circ$ terms, `StepCBV` is probabilistically confluent
with unique normal-form distributions. -/
theorem cbv_probConfluent {D D₁ D₂ : PMF (Term Var)} (hDfin : D.support.Finite)
    (hDtyped : ∀ t ∈ D.support, ∃ Γ A, HasType Γ t A)
    (h1 : DistSteps (StepCBV (Var := Var)) D D₁)
    (h2 : DistSteps (StepCBV (Var := Var)) D D₂) :
    ∃ ν : PMF (Term Var), IsNormalDist (StepCBV (Var := Var)) ν ∧
      DistSteps (StepCBV (Var := Var)) D₁ ν ∧ DistSteps (StepCBV (Var := Var)) D₂ ν := by
  refine deterministic_strategy_confluent
    (P := fun t ↦ ∃ Γ A, HasType Γ t A)
    (fun a b ⟨Γ, A, ht⟩ ⟨μ, hs, hb⟩ ↦ ⟨Γ, A, ht.subject_reduction hs.toStep hb⟩)
    (fun _ _ hs ↦ hs.toStep.support_finite)
    (fun a ⟨Γ, A, ht⟩ ↦ ht.sn.of_le fun _ _ ⟨μ, hs, hb⟩ ↦ ⟨μ, hs.toStep, hb⟩)
    StepCBV.rightUnique hDfin hDtyped h1 h2

end Determinism

/-! ### Figure 1 Paths under Call-by-Name and Call-by-Value (Section 3.1, L192) -/

section Figure1Strategies

private theorem lc_fig1Abs :
    Term.LC (Term.abs (Term.abs
      (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1))) : Term ℕ) := by
  refine Term.LC.abs ∅ fun x _ ↦ ?_
  simp only [Term.open'_abs, Term.openRec_app, Term.openRec_bvar,
    show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  refine Term.LC.abs ∅ fun y _ ↦ ?_
  simp only [Term.open'_app, Term.open'_bvar, Term.open'_fvar, ↓reduceIte]
  exact Term.LC.app (Term.LC.app (Term.LC.fvar y) (Term.LC.fvar x)) (Term.LC.fvar x)

private theorem normal_app_fvar_bool (y : ℕ) {a : Term ℕ}
    (ha : a = Term.one ∨ a = Term.zero) :
    Relation.Normal (BaseRed (Var := ℕ)) (Term.app (Term.fvar y) a) := by
  rw [normal_baseRel_iff]
  intro μ hs
  cases hs with
  | app_left h1 _ => cases h1
  | app_right _ h2 =>
    rcases ha with rfl | rfl <;> cases h2

/-- Under call-by-name (`StepCBN`), Figure 1's term takes the right path to `fig1RightDist`. -/
theorem cbn_fig1_right :
    DistSteps (StepCBN (Var := ℕ)) (PMF.pure counterexampleTerm) fig1RightDist := by
  have hbeta : StepCBN counterexampleTerm (PMF.pure (pairBody Term.coin Term.coin)) := by
    rw [counterexampleTerm_eq_app, ← open'_fig1Body Term.coin]
    exact StepCBN.beta lc_fig1Abs Term.LC.coin
  have hcoin1 : StepCBN (pairBody Term.coin Term.coin)
      (halfPMF (pairBody Term.one Term.coin) (pairBody Term.zero Term.coin)) := by
    refine StepCBN.abs_coin ∅ fun y _ ↦ ?_
    simp only [Term.open'_app, Term.open'_bvar, ↓reduceIte,
      Term.open'_coin, Term.open'_one, Term.open'_zero]
    have hstep := StepCBN.app_left (fun _ h ↦ by cases h)
      (StepCBN.app_right (fun _ h ↦ by cases h) (normal_fvar y) (Term.LC.fvar y) StepCBN.coin)
      Term.LC.coin
    simpa [pmfMap_coinPMF] using hstep
  have hcoin2 : ∀ a : Term ℕ, (a = Term.one ∨ a = Term.zero) →
      StepCBN (pairBody a Term.coin) (halfPMF (pairBody a Term.one) (pairBody a Term.zero)) := by
    intro a ha
    have hlc : Term.LC a := by
      rcases ha with rfl | rfl
      · exact Term.LC.one
      · exact Term.LC.zero
    refine StepCBN.abs_coin ∅ fun y _ ↦ ?_
    have hoa := Term.open'_lc hlc (Term.fvar y)
    simp only [Term.open'_app, Term.open'_bvar, ↓reduceIte, hoa,
      Term.open'_coin, Term.open'_one, Term.open'_zero]
    have hstep := StepCBN.app_right (fun _ h ↦ by cases h) (normal_app_fvar_bool y ha)
      (Term.LC.app (Term.LC.fvar y) hlc) StepCBN.coin
    simpa [pmfMap_coinPMF] using hstep
  have h12 : DistSteps (StepCBN (Var := ℕ)) (PMF.pure counterexampleTerm)
      (pmfMap (fun a ↦ pairBody a Term.coin) (halfPMF Term.one Term.zero)) := by
    simpa [map_halfPMF] using (DistSteps.single hbeta).trans (DistSteps.single hcoin1)
  refine h12.trans ?_
  refine DistSteps.pmfMap_to_bind (halfPMF_support_finite Term.one Term.zero) fun a ha ↦ ?_
  rw [support_halfPMF] at ha
  simpa [map_halfPMF] using DistSteps.single (hcoin2 a ha)

/-- Under call-by-value (`StepCBV`), Figure 1's term takes the left path to `fig1LeftDist`. -/
theorem cbv_fig1_left :
    DistSteps (StepCBV (Var := ℕ)) (PMF.pure counterexampleTerm) fig1LeftDist := by
  let fn := Term.abs (Term.abs
    (Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 1)) : Term ℕ)
  have h1 : StepCBV counterexampleTerm (pmfMap (fun r ↦ Term.app fn r) coinPMF) :=
    StepCBV.app_right_abs lc_fig1Abs StepCBV.coin
  have hstep1 : DistSteps (StepCBV (Var := ℕ)) (PMF.pure counterexampleTerm)
      (pmfMap (fun r ↦ Term.app fn r) (halfPMF Term.one Term.zero)) := by
    rw [halfPMF_one_zero_eq_coinPMF]
    exact DistSteps.single h1
  refine hstep1.trans ?_
  rw [fig1LeftDist_eq_pmfMap]
  refine DistSteps.pmfMap_to_pmfMap (halfPMF_support_finite (Term.one : Term ℕ) Term.zero)
    fun r hr ↦ ?_
  rw [support_halfPMF] at hr
  rcases hr with rfl | rfl
  · rw [← open'_fig1Body Term.one]
    exact DistSteps.single (StepCBV.beta lc_fig1Abs normal_one Term.LC.one)
  · rw [← open'_fig1Body Term.zero]
    exact DistSteps.single (StepCBV.beta lc_fig1Abs normal_zero Term.LC.zero)

end Figure1Strategies

end Strategies

end Papers.arxiv_2106_06633
