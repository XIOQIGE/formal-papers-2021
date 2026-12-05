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

import Mathlib.Tactic.NormNum

/-! # Affine $\lambda_\circ$: Lemma 3.1 and Probabilistic Confluence (Section 3.3)

Formalizes Section 3.3 (`sec:affine`) of Romero and Díaz-Caro (`arXiv:2106.06633`): the affine
type system (Table 3, `tab:AffineTS`) prevents variable duplication, rejects the Figure 1
counterexample term, satisfies the sharp form of Lemma 3.1, and renders $\lambda_\circ$
probabilistically confluent.

## Main results

* `HasAffineType.countFVar_le_one`: every free variable occurs at most once in an affine-typed
  term.
* `counterexampleTerm_not_affine_typable`: Figure 1's term `(λx. λy. y x x) ○` is untypable in
  the affine type system.
* `affine_subst_step_counterexample`: public counterexample showing the literal statement of
  Lemma 3.1 (`r →_p s ⟹ t[r/x] →_p t[s/x]`) fails when `x ∉ FV(t)` (permitted by affine
  weakening).
* `affine_subst_step_of_mem_fv`, `affine_subst_step_or_eq`: sharp repair and full affine
  dichotomy for Lemma 3.1.
* `nonAffine_subst_coin_example`: the Section 3.3 remark (L244) showing why Lemma 3.1 fails in
  unrestricted $\lambda_\circ$.
* `affine_local_confluence`, `affine_probConfluent`: local and global probabilistic confluence
  of affine $\lambda_\circ$ via Probabilistic Newman's Lemma.
-/

public section

namespace Papers.arxiv_2106_06633

universe u

section AffineProperties

variable {Var : Type u} [DecidableEq Var] [Cslib.HasFresh Var]

/-- Every free variable occurs at most once in an affine-typed term. -/
theorem HasAffineType.countFVar_le_one {Γ : Ctx Var} {t : Term Var} {A : Ty}
    (ht : HasAffineType Γ t A) (x : Var) : t.countFVar x ≤ 1 := by
  induction ht with
  | var _ _ =>
    simp only [Term.countFVar_fvar]
    split_ifs <;> omega
  | @abs L Γ t A B _ ih =>
    obtain ⟨y, hy⟩ := Cslib.HasFresh.fresh_exists (L ∪ {x})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    have h := ih y hy.1
    rw [Term.countFVar_open'_fvar (Ne.symm hy.2)] at h
    exact h
  | @app Γ₁ Γ₂ Θ fn arg A B hsplit hfn harg ih1 ih2 =>
    simp only [Term.countFVar_app]
    have hdisj := hsplit.disjoint
    by_cases h1 : x ∈ fn.fv
    · have h1dom : x ∈ Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ₁ := hfn.fv_subset h1
      have h2not : x ∉ arg.fv := fun h2 ↦
        Finset.disjoint_left.mp hdisj h1dom (harg.fv_subset h2)
      rw [(Term.notMem_fv_iff_countFVar_eq_zero x arg).mp h2not]
      omega
    · rw [(Term.notMem_fv_iff_countFVar_eq_zero x fn).mp h1]
      omega
  | one _ | zero _ | coin _ => simp
  | @ite Γ₁ Δ₁ Δ₂ Δ₁₂ Θ c u v A hs1 hs2 hc hu hv ih1 ih2 ih3 =>
    simp only [Term.countFVar_ite]
    have hdisj1 := hs1.disjoint
    have hdisj2 := hs2.disjoint
    have hmem12 : ∀ z, z ∈ Cslib.LambdaCalculus.LocallyNameless.Context.dom Δ₁ ∨
        z ∈ Cslib.LambdaCalculus.LocallyNameless.Context.dom Δ₂ →
        z ∈ Cslib.LambdaCalculus.LocallyNameless.Context.dom Δ₁₂ := by
      intro z hz
      simp only [mem_ctxDom_iff] at hz ⊢
      have hkeys : z ∈ (Δ₁ ++ Δ₂).keys := by
        rw [List.keys_append, List.mem_append]; exact hz
      exact (hs2.2.map Sigma.fst).symm.subset hkeys
    by_cases hxc : x ∈ c.fv
    · have hx1 : x ∈ Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ₁ := hc.fv_subset hxc
      have hxu : x ∉ u.fv := fun h ↦
        Finset.disjoint_left.mp hdisj1 hx1 (hmem12 x (Or.inl (hu.fv_subset h)))
      have hxv : x ∉ v.fv := fun h ↦
        Finset.disjoint_left.mp hdisj1 hx1 (hmem12 x (Or.inr (hv.fv_subset h)))
      rw [(Term.notMem_fv_iff_countFVar_eq_zero x u).mp hxu,
        (Term.notMem_fv_iff_countFVar_eq_zero x v).mp hxv]
      omega
    · rw [(Term.notMem_fv_iff_countFVar_eq_zero x c).mp hxc]
      by_cases hxu : x ∈ u.fv
      · have hxv : x ∉ v.fv := fun h ↦
          Finset.disjoint_left.mp hdisj2 (hu.fv_subset hxu) (hv.fv_subset h)
        rw [(Term.notMem_fv_iff_countFVar_eq_zero x v).mp hxv]
        omega
      · rw [(Term.notMem_fv_iff_countFVar_eq_zero x u).mp hxu]
        omega

omit [DecidableEq Var] [Cslib.HasFresh Var] in
/-- The Figure 1 counterexample term `(λx. λy. y x x) ○` has no type in the affine type system
(Section 3.3, L240). -/
theorem counterexampleTerm_not_affine_typable (A : Ty) :
    ¬ HasAffineType [] counterexampleTerm A := by
  intro ht
  cases ht with
  | app hsplit hfn _ =>
    obtain ⟨rfl, rfl⟩ := hsplit.eq_nil
    cases hfn with
    | abs L hbody =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists L
      have hcnt := (hbody x hx).countFVar_le_one x
      rw [open'_fig1Body] at hcnt
      simp at hcnt

/-! ### Lemma 3.1: Substitution of a Reducing Term into an Affine Term -/

/-- If `t` is locally closed and `x` occurs free in `t` exactly once, then `r ⇝ μ` lifts in
one step to `t[r/x] ⇝ pmfMap (fun s ↦ t[s/x]) μ`. -/
theorem Step.subst_right_of_countFVar_one {t r : Term Var} {x : Var} {μ : PMF (Term Var)}
    (ht : Term.LC t) (hcnt : t.countFVar x = 1) (hr : Step r μ) :
    Step (Term.subst t x r) (pmfMap (fun s ↦ Term.subst t x s) μ) := by
  induction ht with
  | fvar y =>
    simp only [Term.countFVar_fvar] at hcnt
    by_cases hxy : x = y
    · subst hxy
      simpa using hr
    · simp [hxy] at hcnt
  | @abs L t _ ih =>
    simp only [Term.countFVar_abs] at hcnt
    rcases hr.eq_pure_or_halfPMF with ⟨s, rfl⟩ | ⟨s₁, s₀, _, rfl⟩
    · simp only [Term.subst_abs, pmfMap_pure]
      refine Step.abs_det (L ∪ {x}) fun y hy ↦ ?_
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
      rw [← Term.subst_open_var t r (Ne.symm hy.2) hr.lc_left,
        ← Term.subst_open_var t s (Ne.symm hy.2) (hr.lc_right (by simp))]
      have hcnt' : (Term.open' t (Term.fvar y)).countFVar x = 1 := by
        rw [Term.countFVar_open'_fvar (Ne.symm hy.2)]
        exact hcnt
      simpa [pmfMap_pure] using ih y hy.1 hcnt'
    · simp only [Term.subst_abs, map_halfPMF]
      refine Step.abs_coin (L ∪ {x}) fun y hy ↦ ?_
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
      rw [← Term.subst_open_var t r (Ne.symm hy.2) hr.lc_left,
        ← Term.subst_open_var t s₁ (Ne.symm hy.2) (hr.lc_right (by simp)),
        ← Term.subst_open_var t s₀ (Ne.symm hy.2) (hr.lc_right (by simp))]
      have hcnt' : (Term.open' t (Term.fvar y)).countFVar x = 1 := by
        rw [Term.countFVar_open'_fvar (Ne.symm hy.2)]
        exact hcnt
      simpa [map_halfPMF] using ih y hy.1 hcnt'
  | @app fn arg hfn harg ih1 ih2 =>
    simp only [Term.countFVar_app] at hcnt
    by_cases h1 : fn.countFVar x = 1
    · have h2 : arg.countFVar x = 0 := by omega
      have harg_fresh : x ∉ arg.fv := (Term.notMem_fv_iff_countFVar_eq_zero x arg).mpr h2
      have hfun : (fun s ↦ Term.subst (Term.app fn arg) x s) =
          (fun u ↦ Term.app u arg) ∘ (fun s ↦ Term.subst fn x s) := by
        ext s
        simp [Term.subst_fresh arg harg_fresh]
      rw [Term.subst_app, Term.subst_fresh arg harg_fresh, hfun, ← pmfMap_comp]
      exact Step.app_left (ih1 h1) harg
    · have h1z : fn.countFVar x = 0 := by omega
      have h2 : arg.countFVar x = 1 := by omega
      have hfn_fresh : x ∉ fn.fv := (Term.notMem_fv_iff_countFVar_eq_zero x fn).mpr h1z
      have hfun : (fun s ↦ Term.subst (Term.app fn arg) x s) =
          (fun u ↦ Term.app fn u) ∘ (fun s ↦ Term.subst arg x s) := by
        ext s
        simp [Term.subst_fresh fn hfn_fresh]
      rw [Term.subst_app, Term.subst_fresh fn hfn_fresh, hfun, ← pmfMap_comp]
      exact Step.app_right hfn (ih2 h2)
  | one | zero | coin => simp at hcnt
  | @ite c u v hc hu hv ih1 ih2 ih3 =>
    simp only [Term.countFVar_ite] at hcnt
    by_cases h1 : c.countFVar x = 1
    · have h2 : u.countFVar x = 0 := by omega
      have h3 : v.countFVar x = 0 := by omega
      have hu_f : x ∉ u.fv := (Term.notMem_fv_iff_countFVar_eq_zero x u).mpr h2
      have hv_f : x ∉ v.fv := (Term.notMem_fv_iff_countFVar_eq_zero x v).mpr h3
      have hfun : (fun s ↦ Term.subst (Term.ite c u v) x s) =
          (fun w ↦ Term.ite w u v) ∘ (fun s ↦ Term.subst c x s) := by
        ext s; simp [Term.subst_fresh u hu_f, Term.subst_fresh v hv_f]
      rw [Term.subst_ite, Term.subst_fresh u hu_f, Term.subst_fresh v hv_f, hfun, ← pmfMap_comp]
      exact Step.ite_cond (ih1 h1) hu hv
    · by_cases h2 : u.countFVar x = 1
      · have h1z : c.countFVar x = 0 := by omega
        have h3 : v.countFVar x = 0 := by omega
        have hc_f : x ∉ c.fv := (Term.notMem_fv_iff_countFVar_eq_zero x c).mpr h1z
        have hv_f : x ∉ v.fv := (Term.notMem_fv_iff_countFVar_eq_zero x v).mpr h3
        have hfun : (fun s ↦ Term.subst (Term.ite c u v) x s) =
            (fun w ↦ Term.ite c w v) ∘ (fun s ↦ Term.subst u x s) := by
          ext s; simp [Term.subst_fresh c hc_f, Term.subst_fresh v hv_f]
        rw [Term.subst_ite, Term.subst_fresh c hc_f, Term.subst_fresh v hv_f, hfun, ← pmfMap_comp]
        exact Step.ite_then hc (ih2 h2) hv
      · have h1z : c.countFVar x = 0 := by omega
        have h2z : u.countFVar x = 0 := by omega
        have h3 : v.countFVar x = 1 := by omega
        have hc_f : x ∉ c.fv := (Term.notMem_fv_iff_countFVar_eq_zero x c).mpr h1z
        have hu_f : x ∉ u.fv := (Term.notMem_fv_iff_countFVar_eq_zero x u).mpr h2z
        have hfun : (fun s ↦ Term.subst (Term.ite c u v) x s) =
            (fun w ↦ Term.ite c u w) ∘ (fun s ↦ Term.subst v x s) := by
          ext s; simp [Term.subst_fresh c hc_f, Term.subst_fresh u hu_f]
        rw [Term.subst_ite, Term.subst_fresh c hc_f, Term.subst_fresh u hu_f, hfun, ← pmfMap_comp]
        exact Step.ite_else hc hu (ih3 h3)

omit [Cslib.HasFresh Var] in
/-- Helper: substituting `s₁` vs `s₂` for `x` when `x` occurs once in `t` is injective. -/
private theorem subst_inj_of_countFVar_one {t s₁ s₂ : Term Var} {x : Var}
    (hcnt : t.countFVar x = 1) (heq : Term.subst t x s₁ = Term.subst t x s₂) : s₁ = s₂ := by
  induction t with
  | bvar _ | one | zero | coin => simp at hcnt
  | fvar y =>
    simp only [Term.countFVar_fvar] at hcnt
    by_cases hxy : x = y
    · subst hxy; simpa using heq
    · simp [hxy] at hcnt
  | abs t ih =>
    exact ih hcnt (Term.abs.inj heq)
  | app fn arg ih1 ih2 =>
    simp only [Term.countFVar_app] at hcnt
    have hpair := Term.app.inj heq
    by_cases h1 : fn.countFVar x = 1
    · exact ih1 h1 hpair.1
    · exact ih2 (by omega) hpair.2
  | ite c u v ih1 ih2 ih3 =>
    simp only [Term.countFVar_ite] at hcnt
    have htr := Term.ite.inj heq
    by_cases h1 : c.countFVar x = 1
    · exact ih1 h1 htr.1
    · by_cases h2 : u.countFVar x = 1
      · exact ih2 h2 htr.2.1
      · exact ih3 (by omega) htr.2.2

/-- **Lemma 3.1 (sharp repair, weighted step)**: if `Γ ⊢_aff t : B` and `x ∈ FV(t)` (so `x`
occurs free exactly once in `t`), and `r →_p s`, then `t[r/x] →_p t[s/x]`. -/
theorem affine_subst_step_of_mem_fv {Γ : Ctx Var} {t r s : Term Var} {A : Ty} {x : Var}
    {p : ENNReal} (ht : HasAffineType Γ t A) (hx : x ∈ t.fv) (hr : WeightedStep r p s) :
    WeightedStep (Term.subst t x r) p (Term.subst t x s) := by
  have hle := ht.countFVar_le_one x
  have hpos := (Term.mem_fv_iff_countFVar_pos x t).mp hx
  have hcnt : t.countFVar x = 1 := by omega
  obtain ⟨μ, hstep, hmem, hmass⟩ := weightedStep_iff_step.mp hr
  rw [weightedStep_iff_step]
  refine ⟨pmfMap (fun u ↦ Term.subst t x u) μ, Step.subst_right_of_countFVar_one ht.lc hcnt hstep,
    by rw [mem_support_pmfMap_iff]; exact ⟨s, hmem, rfl⟩, ?_⟩
  rw [pmfMap_apply, tsum_eq_single s]
  · simp [hmass]
  · intro u hu
    have hne : Term.subst t x s ≠ Term.subst t x u :=
      fun heq ↦ hu (subst_inj_of_countFVar_one hcnt heq).symm
    simp [hne]

/-- **Lemma 3.1 (unconditional affine dichotomy)**: if `Γ ⊢_aff t : B` and `r →_p s`, then
either `x ∉ FV(t)` (so `t[r/x] = t[s/x]`) or `t[r/x] →_p t[s/x]`. -/
theorem affine_subst_step_or_eq {Γ : Ctx Var} {t r s : Term Var} {A : Ty} {x : Var}
    {p : ENNReal} (ht : HasAffineType Γ t A) (hr : WeightedStep r p s) :
    (x ∉ t.fv ∧ Term.subst t x r = Term.subst t x s) ∨
    WeightedStep (Term.subst t x r) p (Term.subst t x s) := by
  by_cases hx : x ∈ t.fv
  · exact Or.inr (affine_subst_step_of_mem_fv ht hx hr)
  · exact Or.inl ⟨hx, by rw [Term.subst_fresh t hx, Term.subst_fresh t hx]⟩

omit [DecidableEq Var] [Cslib.HasFresh Var] in
/-- Counterexample showing that the literal statement of Lemma 3.1 (`r →_p s ⟹ t[r/x] →_p t[s/x]`)
fails in the affine type system when `x ∉ FV(t)` (allowed by affine weakening): for
`[⟨0, 𝔹⟩] ⊢_aff 0 : 𝔹` and `○ →_{1/2} 1`, we have `0[○/0] = 0` which is normal and does not
reduce to `0[1/0] = 0`. -/
theorem affine_subst_step_counterexample :
    ∃ (Γ : Ctx ℕ) (t r s : Term ℕ) (x : ℕ) (p : ENNReal),
      HasAffineType Γ t Ty.bool ∧ WeightedStep r p s ∧
      ¬ WeightedStep (Term.subst t x r) p (Term.subst t x s) := by
  refine ⟨[⟨0, Ty.bool⟩], Term.zero, Term.coin, Term.one, 0, 1 / 2,
    HasAffineType.zero (by simp), WeightedStep.coin_one, ?_⟩
  intro h
  cases h

omit [DecidableEq Var] [Cslib.HasFresh Var] in
/-- Section 3.3 remark (L244): in unrestricted $\lambda_\circ$, `○ →_{1/2} 1`, yet
`(λy. y x x)[○/x] = λy. y ○ ○` reduces to `λy. y 1 1` with probability `1/4` in two steps
(and does not reduce to `λy. y 1 1` in one step with probability `1/2`). -/
theorem nonAffine_subst_coin_example :
    WeightedStep (Term.coin : Term ℕ) (1 / 2) Term.one ∧
    WeightedSteps (Term.subst (pairBody (Term.fvar 0) (Term.fvar 0)) 0 Term.coin)
      (1 / 4) (pairBody Term.one Term.one) ∧
    ¬ WeightedStep (Term.subst (pairBody (Term.fvar 0) (Term.fvar 0)) 0 Term.coin)
      (1 / 2) (pairBody Term.one Term.one) := by
  have hsub : Term.subst (pairBody (Term.fvar 0) (Term.fvar 0)) 0 Term.coin =
      pairBody Term.coin Term.coin := by
    simp
  refine ⟨WeightedStep.coin_one, ?_, ?_⟩
  · rw [hsub]
    have hs1 : WeightedStep (pairBody Term.coin Term.coin) (1 / 2)
        (pairBody Term.one Term.coin) := by
      refine WeightedStep.abs ∅ fun y _ ↦ ?_
      simp only [Term.open'_app, Term.open'_bvar, ↓reduceIte,
        Term.open'_coin, Term.open'_one]
      exact WeightedStep.app_left (WeightedStep.app_right (Term.LC.fvar y) WeightedStep.coin_one)
        Term.LC.coin
    have hs2 : WeightedStep (pairBody Term.one Term.coin) (1 / 2)
        (pairBody Term.one Term.one) := by
      refine WeightedStep.abs ∅ fun y _ ↦ ?_
      simp only [Term.open'_app, Term.open'_bvar, ↓reduceIte,
        Term.open'_coin, Term.open'_one]
      exact WeightedStep.app_right (Term.LC.app (Term.LC.fvar y) Term.LC.one) WeightedStep.coin_one
    have hcomb := (WeightedSteps.refl _).tail hs1 |>.tail hs2
    have hprob : (1 : ENNReal) * (1 / 2) * (1 / 2) = 1 / 4 := by
      rw [one_mul, one_div, one_div,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rwa [hprob] at hcomb
  · rw [hsub]
    intro h
    cases h with
    | abs L hbody =>
      obtain ⟨y, hy⟩ := Cslib.HasFresh.fresh_exists L
      have h' := hbody y hy
      simp only [Term.open'_app, Term.open'_bvar, ↓reduceIte,
        Term.open'_coin, Term.open'_one] at h'
      cases h'

/-! ### Local and Global Probabilistic Confluence of Affine $\lambda_\circ$ -/

private theorem Step.abs_close (x : Var) {t : Term Var} {μ : PMF (Term Var)} (h : Step t μ) :
    Step (Term.abs (Term.close x t)) (pmfMap (fun u ↦ Term.abs (Term.close x u)) μ) := by
  have hfv : x ∉ (Term.close x t).fv := by
    rw [Term.fv_close]
    exact Finset.notMem_erase x t.fv
  have hopen : Term.open' (Term.close x t) (Term.fvar x) = t := Term.open'_close_lc h.lc_left x
  refine Step.abs_of_fresh hfv ?_
  rwa [hopen]

omit [DecidableEq Var] in
private theorem distSteps_map_step (φ : Term Var → Term Var)
    (hφ : ∀ t μ, Step t μ → Step (φ t) (pmfMap φ μ))
    {D D' : PMF (Term Var)} (hD : D.support.Finite) (h : DistSteps (Step (Var := Var)) D D') :
    DistSteps (Step (Var := Var)) (pmfMap φ D) (pmfMap φ D') :=
  DistSteps.map (P := fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (fun _ _ hs ↦ hs.support_finite) φ (fun _ _ _ hs ↦ hφ _ _ hs) hD (fun _ _ ↦ trivial) h

omit [DecidableEq Var] in
/-- Local confluence of `Step` on affine-typed terms: every pair of single steps from an
affine-typed term joins in `DistSteps Step`. -/
theorem affine_local_confluence {Γ : Ctx Var} {t : Term Var} {A : Ty}
    {μ₁ μ₂ : PMF (Term Var)} (ht : HasAffineType Γ t A) (h1 : Step t μ₁) (h2 : Step t μ₂) :
    ∃ ν : PMF (Term Var),
      DistSteps (Step (Var := Var)) μ₁ ν ∧ DistSteps (Step (Var := Var)) μ₂ ν := by
  classical
  induction ht generalizing μ₁ μ₂ with
  | var _ _ | one _ | zero _ => cases h1
  | coin _ =>
    cases h1; cases h2; exact ⟨coinPMF, .refl, .refl⟩
  | @abs L Γ t A B _ ih =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ t.fv)
    simp only [Finset.mem_union, not_or] at hx
    obtain ⟨μ₁', rfl, h1open⟩ := h1.open_of_abs (Term.LC.fvar x)
    obtain ⟨μ₂', rfl, h2open⟩ := h2.open_of_abs (Term.LC.fvar x)
    obtain ⟨ν_x, hν1, hν2⟩ := ih x hx.1 h1open h2open
    have hmap_back : ∀ (μ' : PMF (Term Var)),
        (∀ u ∈ μ'.support, u.fv ⊆ t.fv) →
        pmfMap (fun w ↦ Term.abs (Term.close x w))
            (pmfMap (fun u ↦ Term.open' u (Term.fvar x)) μ') =
          pmfMap Term.abs μ' := by
      intro μ' hfv_sub
      rw [pmfMap_comp]
      ext z
      rw [pmfMap_apply, pmfMap_apply]
      refine tsum_congr fun u ↦ ?_
      by_cases hu : u ∈ μ'.support
      · have hxu : x ∉ u.fv := fun hmem ↦ hx.2 (hfv_sub u hu hmem)
        simp [Function.comp_apply, Term.close_open' u hxu]
      · simp [(PMF.apply_eq_zero_iff μ' u).mpr hu]
    have hfv1 : ∀ u ∈ μ₁'.support, u.fv ⊆ t.fv := by
      intro u hu
      have hmem : Term.abs u ∈ (pmfMap Term.abs μ₁').support := by
        rw [mem_support_pmfMap_iff]; exact ⟨u, hu, rfl⟩
      simpa using h1.fv_subset hmem
    have hfv2 : ∀ u ∈ μ₂'.support, u.fv ⊆ t.fv := by
      intro u hu
      have hmem : Term.abs u ∈ (pmfMap Term.abs μ₂').support := by
        rw [mem_support_pmfMap_iff]; exact ⟨u, hu, rfl⟩
      simpa using h2.fv_subset hmem
    refine ⟨pmfMap (fun w ↦ Term.abs (Term.close x w)) ν_x, ?_, ?_⟩
    · rw [← hmap_back μ₁' hfv1]
      exact distSteps_map_step _ (fun _ _ hs ↦ hs.abs_close x) h1open.support_finite hν1
    · rw [← hmap_back μ₂' hfv2]
      exact distSteps_map_step _ (fun _ _ hs ↦ hs.abs_close x) h2open.support_finite hν2
  | @app Γ₁ Γ₂ Θ fn arg A B hsplit hfn harg ih1 ih2 =>
    cases h1 with
    | @beta body _ hlc_abs hlc_arg =>
      cases h2 with
      | beta _ _ => exact ⟨_, .refl, .refl⟩
      | @app_left _ _ μ₂' hfn_step _ =>
        obtain ⟨μ', rfl, hopen⟩ := hfn_step.open_of_abs hlc_arg
        refine ⟨pmfMap (fun u ↦ Term.open' u arg) μ', DistSteps.single hopen, ?_⟩
        rw [pmfMap_comp]
        refine DistSteps.pmfMap_to_pmfMap ?_ fun u hu ↦ ?_
        · have hfin := hfn_step.support_finite
          rw [support_pmfMap] at hfin
          exact hfin.of_finite_image (fun a _ b _ hab ↦ Term.abs.inj hab)
        · have hlc_u : Term.LC (Term.abs u) := hfn_step.lc_right
            (by rw [mem_support_pmfMap_iff]; exact ⟨u, hu, rfl⟩)
          exact DistSteps.single (Step.beta hlc_u hlc_arg)
      | @app_right _ _ μ₂' _ harg_step =>
        refine ⟨pmfMap (fun r' ↦ Term.open' body r') μ₂', ?_, ?_⟩
        · cases hfn with
          | abs L hbody =>
            obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ body.fv)
            simp only [Finset.mem_union, not_or] at hx
            have htx := hbody x hx.1
            by_cases hmem : x ∈ (Term.open' body (Term.fvar x)).fv
            · have hle := htx.countFVar_le_one x
              have hpos := (Term.mem_fv_iff_countFVar_pos x _).mp hmem
              have hcnt : (Term.open' body (Term.fvar x)).countFVar x = 1 := by omega
              have hst := Step.subst_right_of_countFVar_one htx.lc hcnt harg_step
              rw [← Term.subst_intro body arg hx.2 hlc_arg] at hst
              have hmap : pmfMap (fun s ↦ Term.subst (Term.open' body (Term.fvar x)) x s) μ₂' =
                  pmfMap (fun s ↦ Term.open' body s) μ₂' :=
                pmfMap_congr fun s hs ↦
                  (Term.subst_intro body s hx.2 (harg_step.lc_right hs)).symm
              rw [hmap] at hst
              exact DistSteps.single hst
            · have heq : pmfMap (fun s ↦ Term.open' body s) μ₂' =
                  PMF.pure (Term.open' body arg) :=
                pmfMap_const_of_support fun s hs ↦ by
                  rw [Term.subst_intro body s hx.2 (harg_step.lc_right hs),
                    Term.subst_intro body arg hx.2 hlc_arg,
                    Term.subst_fresh _ hmem, Term.subst_fresh _ hmem]
              rw [heq]
        · refine DistSteps.pmfMap_to_pmfMap harg_step.support_finite fun r' hr' ↦ ?_
          exact DistSteps.single (Step.beta hlc_abs (harg_step.lc_right hr'))
    | @app_left _ _ μ₁' hfn_step hlc_arg =>
      cases h2 with
      | @beta body _ hlc_abs _ =>
        obtain ⟨μ', rfl, hopen⟩ := hfn_step.open_of_abs hlc_arg
        refine ⟨pmfMap (fun u ↦ Term.open' u arg) μ', ?_, DistSteps.single hopen⟩
        rw [pmfMap_comp]
        refine DistSteps.pmfMap_to_pmfMap ?_ fun u hu ↦ ?_
        · have hfin := hfn_step.support_finite
          rw [support_pmfMap] at hfin
          exact hfin.of_finite_image (fun a _ b _ hab ↦ Term.abs.inj hab)
        · have hlc_u : Term.LC (Term.abs u) := hfn_step.lc_right
            (by rw [mem_support_pmfMap_iff]; exact ⟨u, hu, rfl⟩)
          exact DistSteps.single (Step.beta hlc_u hlc_arg)
      | @app_left _ _ μ₂' hfn_step2 _ =>
        obtain ⟨ν, hν1, hν2⟩ := ih1 hfn_step hfn_step2
        refine ⟨pmfMap (fun u ↦ Term.app u arg) ν,
          distSteps_map_step _ (fun _ _ hs ↦ Step.app_left hs hlc_arg) hfn_step.support_finite hν1,
          distSteps_map_step _ (fun _ _ hs ↦ Step.app_left hs hlc_arg) hfn_step2.support_finite hν2⟩
      | @app_right _ _ μ₂' hlc_fn harg_step =>
        refine ⟨μ₁'.bind (fun u ↦ pmfMap (fun v ↦ Term.app u v) μ₂'), ?_, ?_⟩
        · refine DistSteps.pmfMap_to_bind hfn_step.support_finite fun u hu ↦ ?_
          exact DistSteps.single (Step.app_right (hfn_step.lc_right hu) harg_step)
        · rw [pmfBind_pmfMap_comm μ₁' μ₂']
          refine DistSteps.pmfMap_to_bind harg_step.support_finite fun v hv ↦ ?_
          exact DistSteps.single (Step.app_left hfn_step (harg_step.lc_right hv))
    | @app_right _ _ μ₁' hlc_fn harg_step =>
      cases h2 with
      | @beta body _ hlc_abs hlc_arg =>
        refine ⟨pmfMap (fun r' ↦ Term.open' body r') μ₁', ?_, ?_⟩
        · refine DistSteps.pmfMap_to_pmfMap harg_step.support_finite fun r' hr' ↦ ?_
          exact DistSteps.single (Step.beta hlc_abs (harg_step.lc_right hr'))
        · cases hfn with
          | abs L hbody =>
            obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ body.fv)
            simp only [Finset.mem_union, not_or] at hx
            have htx := hbody x hx.1
            by_cases hmem : x ∈ (Term.open' body (Term.fvar x)).fv
            · have hle := htx.countFVar_le_one x
              have hpos := (Term.mem_fv_iff_countFVar_pos x _).mp hmem
              have hcnt : (Term.open' body (Term.fvar x)).countFVar x = 1 := by omega
              have hst := Step.subst_right_of_countFVar_one htx.lc hcnt harg_step
              rw [← Term.subst_intro body arg hx.2 hlc_arg] at hst
              have hmap : pmfMap (fun s ↦ Term.subst (Term.open' body (Term.fvar x)) x s) μ₁' =
                  pmfMap (fun s ↦ Term.open' body s) μ₁' :=
                pmfMap_congr fun s hs ↦
                  (Term.subst_intro body s hx.2 (harg_step.lc_right hs)).symm
              rw [hmap] at hst
              exact DistSteps.single hst
            · have heq : pmfMap (fun s ↦ Term.open' body s) μ₁' =
                  PMF.pure (Term.open' body arg) :=
                pmfMap_const_of_support fun s hs ↦ by
                  rw [Term.subst_intro body s hx.2 (harg_step.lc_right hs),
                    Term.subst_intro body arg hx.2 hlc_arg,
                    Term.subst_fresh _ hmem, Term.subst_fresh _ hmem]
              rw [heq]
      | @app_left _ _ μ₂' hfn_step hlc_arg =>
        refine ⟨μ₂'.bind (fun u ↦ pmfMap (fun v ↦ Term.app u v) μ₁'), ?_, ?_⟩
        · rw [pmfBind_pmfMap_comm μ₂' μ₁']
          refine DistSteps.pmfMap_to_bind harg_step.support_finite fun v hv ↦ ?_
          exact DistSteps.single (Step.app_left hfn_step (harg_step.lc_right hv))
        · refine DistSteps.pmfMap_to_bind hfn_step.support_finite fun u hu ↦ ?_
          exact DistSteps.single (Step.app_right (hfn_step.lc_right hu) harg_step)
      | @app_right _ _ μ₂' _ harg_step2 =>
        obtain ⟨ν, hν1, hν2⟩ := ih2 harg_step harg_step2
        refine ⟨pmfMap (fun v ↦ Term.app fn v) ν,
          distSteps_map_step _ (fun _ _ hs ↦ Step.app_right hlc_fn hs)
            harg_step.support_finite hν1,
          distSteps_map_step _ (fun _ _ hs ↦ Step.app_right hlc_fn hs)
            harg_step2.support_finite hν2⟩
  | @ite Γ₁ Δ₁ Δ₂ Δ₁₂ Θ c u v A hs1 hs2 hc hu hv ihc ihu ihv =>
    cases h1 with
    | ite_one hlu hlv =>
      cases h2 with
      | ite_one _ _ => exact ⟨_, .refl, .refl⟩
      | ite_cond hc' _ _ => cases hc'
      | @ite_then _ _ _ μ₂' _ hu' _ =>
        refine ⟨μ₂', DistSteps.single hu', ?_⟩
        conv_rhs => rw [← PMF.bind_pure μ₂']
        refine DistSteps.pmfMap_to_bind hu'.support_finite fun u' hu'm ↦ ?_
        exact DistSteps.single (Step.ite_one (hu'.lc_right hu'm) hlv)
      | @ite_else _ _ _ μ₂' _ _ hv' =>
        refine ⟨PMF.pure u, .refl, ?_⟩
        have hconst : PMF.pure u = μ₂'.bind (fun _ ↦ PMF.pure u) := by simp
        rw [hconst]
        refine DistSteps.pmfMap_to_bind hv'.support_finite fun v' hv'm ↦ ?_
        exact DistSteps.single (Step.ite_one hlu (hv'.lc_right hv'm))
    | ite_zero hlu hlv =>
      cases h2 with
      | ite_zero _ _ => exact ⟨_, .refl, .refl⟩
      | ite_cond hc' _ _ => cases hc'
      | @ite_then _ _ _ μ₂' _ hu' _ =>
        refine ⟨PMF.pure v, .refl, ?_⟩
        have hconst : PMF.pure v = μ₂'.bind (fun _ ↦ PMF.pure v) := by simp
        rw [hconst]
        refine DistSteps.pmfMap_to_bind hu'.support_finite fun u' hu'm ↦ ?_
        exact DistSteps.single (Step.ite_zero (hu'.lc_right hu'm) hlv)
      | @ite_else _ _ _ μ₂' _ _ hv' =>
        refine ⟨μ₂', DistSteps.single hv', ?_⟩
        conv_rhs => rw [← PMF.bind_pure μ₂']
        refine DistSteps.pmfMap_to_bind hv'.support_finite fun v' hv'm ↦ ?_
        exact DistSteps.single (Step.ite_zero hlu (hv'.lc_right hv'm))
    | @ite_cond _ _ _ μ₁' hc1 hlu hlv =>
      cases h2 with
      | ite_one _ _ => cases hc1
      | ite_zero _ _ => cases hc1
      | @ite_cond _ _ _ μ₂' hc2 _ _ =>
        obtain ⟨ν, hν1, hν2⟩ := ihc hc1 hc2
        refine ⟨pmfMap (fun w ↦ Term.ite w u v) ν,
          distSteps_map_step _ (fun _ _ hs ↦ Step.ite_cond hs hlu hlv) hc1.support_finite hν1,
          distSteps_map_step _ (fun _ _ hs ↦ Step.ite_cond hs hlu hlv) hc2.support_finite hν2⟩
      | @ite_then _ _ _ μ₂' _ hu2 _ =>
        refine ⟨μ₁'.bind (fun c' ↦ pmfMap (fun u' ↦ Term.ite c' u' v) μ₂'), ?_, ?_⟩
        · refine DistSteps.pmfMap_to_bind hc1.support_finite fun c' hc' ↦ ?_
          exact DistSteps.single (Step.ite_then (hc1.lc_right hc') hu2 hlv)
        · rw [pmfBind_pmfMap_comm μ₁' μ₂']
          refine DistSteps.pmfMap_to_bind hu2.support_finite fun u' hu' ↦ ?_
          exact DistSteps.single (Step.ite_cond hc1 (hu2.lc_right hu') hlv)
      | @ite_else _ _ _ μ₂' _ _ hv2 =>
        refine ⟨μ₁'.bind (fun c' ↦ pmfMap (fun v' ↦ Term.ite c' u v') μ₂'), ?_, ?_⟩
        · refine DistSteps.pmfMap_to_bind hc1.support_finite fun c' hc' ↦ ?_
          exact DistSteps.single (Step.ite_else (hc1.lc_right hc') hlu hv2)
        · rw [pmfBind_pmfMap_comm μ₁' μ₂']
          refine DistSteps.pmfMap_to_bind hv2.support_finite fun v' hv' ↦ ?_
          exact DistSteps.single (Step.ite_cond hc1 hlu (hv2.lc_right hv'))
    | @ite_then _ _ _ μ₁' hlc hu1 hlv =>
      cases h2 with
      | ite_one _ _ =>
        refine ⟨μ₁', ?_, DistSteps.single hu1⟩
        conv_rhs => rw [← PMF.bind_pure μ₁']
        refine DistSteps.pmfMap_to_bind hu1.support_finite fun u' hu'm ↦ ?_
        exact DistSteps.single (Step.ite_one (hu1.lc_right hu'm) hlv)
      | ite_zero _ _ =>
        refine ⟨PMF.pure v, ?_, .refl⟩
        have hconst : PMF.pure v = μ₁'.bind (fun _ ↦ PMF.pure v) := by simp
        rw [hconst]
        refine DistSteps.pmfMap_to_bind hu1.support_finite fun u' hu'm ↦ ?_
        exact DistSteps.single (Step.ite_zero (hu1.lc_right hu'm) hlv)
      | @ite_cond _ _ _ μ₂' hc2 _ _ =>
        refine ⟨μ₂'.bind (fun c' ↦ pmfMap (fun u' ↦ Term.ite c' u' v) μ₁'), ?_, ?_⟩
        · rw [pmfBind_pmfMap_comm μ₂' μ₁']
          refine DistSteps.pmfMap_to_bind hu1.support_finite fun u' hu' ↦ ?_
          exact DistSteps.single (Step.ite_cond hc2 (hu1.lc_right hu') hlv)
        · refine DistSteps.pmfMap_to_bind hc2.support_finite fun c' hc' ↦ ?_
          exact DistSteps.single (Step.ite_then (hc2.lc_right hc') hu1 hlv)
      | @ite_then _ _ _ μ₂' _ hu2 _ =>
        obtain ⟨ν, hν1, hν2⟩ := ihu hu1 hu2
        refine ⟨pmfMap (fun w ↦ Term.ite c w v) ν,
          distSteps_map_step _ (fun _ _ hs ↦ Step.ite_then hlc hs hlv) hu1.support_finite hν1,
          distSteps_map_step _ (fun _ _ hs ↦ Step.ite_then hlc hs hlv) hu2.support_finite hν2⟩
      | @ite_else _ _ _ μ₂' _ _ hv2 =>
        refine ⟨μ₁'.bind (fun u' ↦ pmfMap (fun v' ↦ Term.ite c u' v') μ₂'), ?_, ?_⟩
        · refine DistSteps.pmfMap_to_bind hu1.support_finite fun u' hu' ↦ ?_
          exact DistSteps.single (Step.ite_else hlc (hu1.lc_right hu') hv2)
        · rw [pmfBind_pmfMap_comm μ₁' μ₂']
          refine DistSteps.pmfMap_to_bind hv2.support_finite fun v' hv' ↦ ?_
          exact DistSteps.single (Step.ite_then hlc hu1 (hv2.lc_right hv'))
    | @ite_else _ _ _ μ₁' hlc hlu hv1 =>
      cases h2 with
      | ite_one _ _ =>
        refine ⟨PMF.pure u, ?_, .refl⟩
        have hconst : PMF.pure u = μ₁'.bind (fun _ ↦ PMF.pure u) := by simp
        rw [hconst]
        refine DistSteps.pmfMap_to_bind hv1.support_finite fun v' hv'm ↦ ?_
        exact DistSteps.single (Step.ite_one hlu (hv1.lc_right hv'm))
      | ite_zero _ _ =>
        refine ⟨μ₁', ?_, DistSteps.single hv1⟩
        conv_rhs => rw [← PMF.bind_pure μ₁']
        refine DistSteps.pmfMap_to_bind hv1.support_finite fun v' hv'm ↦ ?_
        exact DistSteps.single (Step.ite_zero hlu (hv1.lc_right hv'm))
      | @ite_cond _ _ _ μ₂' hc2 _ _ =>
        refine ⟨μ₂'.bind (fun c' ↦ pmfMap (fun v' ↦ Term.ite c' u v') μ₁'), ?_, ?_⟩
        · rw [pmfBind_pmfMap_comm μ₂' μ₁']
          refine DistSteps.pmfMap_to_bind hv1.support_finite fun v' hv' ↦ ?_
          exact DistSteps.single (Step.ite_cond hc2 hlu (hv1.lc_right hv'))
        · refine DistSteps.pmfMap_to_bind hc2.support_finite fun c' hc' ↦ ?_
          exact DistSteps.single (Step.ite_else (hc2.lc_right hc') hlu hv1)
      | @ite_then _ _ _ μ₂' _ hu2 _ =>
        refine ⟨μ₂'.bind (fun u' ↦ pmfMap (fun v' ↦ Term.ite c u' v') μ₁'), ?_, ?_⟩
        · rw [pmfBind_pmfMap_comm μ₂' μ₁']
          refine DistSteps.pmfMap_to_bind hv1.support_finite fun v' hv' ↦ ?_
          exact DistSteps.single (Step.ite_then hlc hu2 (hv1.lc_right hv'))
        · refine DistSteps.pmfMap_to_bind hu2.support_finite fun u' hu' ↦ ?_
          exact DistSteps.single (Step.ite_else hlc (hu2.lc_right hu') hv1)
      | @ite_else _ _ _ μ₂' _ _ hv2 =>
        obtain ⟨ν, hν1, hν2⟩ := ihv hv1 hv2
        refine ⟨pmfMap (fun w ↦ Term.ite c u w) ν,
          distSteps_map_step _ (fun _ _ hs ↦ Step.ite_else hlc hlu hs) hv1.support_finite hν1,
          distSteps_map_step _ (fun _ _ hs ↦ Step.ite_else hlc hlu hs) hv2.support_finite hν2⟩

omit [DecidableEq Var] in
/-- **Global probabilistic confluence of affine $\lambda_\circ$** (Section 3.3, `sec:affine`):
every finitely-supported distribution of affine-typed terms is probabilistically confluent with
a unique normal-form distribution. -/
theorem affine_probConfluent {D D₁ D₂ : PMF (Term Var)} (hDfin : D.support.Finite)
    (hDtyped : ∀ t ∈ D.support, ∃ Γ A, HasAffineType Γ t A)
    (h1 : DistSteps (Step (Var := Var)) D D₁) (h2 : DistSteps (Step (Var := Var)) D D₂) :
    ∃ ν : PMF (Term Var), IsNormalDist (Step (Var := Var)) ν ∧
      DistSteps (Step (Var := Var)) D₁ ν ∧ DistSteps (Step (Var := Var)) D₂ ν := by
  refine probabilistic_newman
    (P := fun t ↦ ∃ Γ A, HasAffineType Γ t A)
    (fun a b ⟨Γ, A, ht⟩ ⟨μ, hs, hb⟩ ↦ ⟨Γ, A, ht.subject_reduction hs hb⟩)
    (fun _ _ hs ↦ hs.support_finite)
    (fun a ⟨Γ, A, ht⟩ ↦ ht.sn)
    (fun a μ₁ μ₂ ⟨Γ, A, ht⟩ hs1 hs2 ↦ affine_local_confluence ht hs1 hs2)
    hDfin hDtyped h1 h2

end AffineProperties

end Papers.arxiv_2106_06633
