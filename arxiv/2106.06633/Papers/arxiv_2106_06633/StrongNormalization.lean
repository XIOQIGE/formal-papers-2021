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

public import Papers.arxiv_2106_06633.Typing

/-! # Strong Normalization of $\lambda_\circ$

Strong normalization of simply typed $\lambda_\circ$ (Section 2, L179 of `arXiv:2106.06633`)
proved via Girard–Tait reducibility candidates, with immediate corollaries for affine and
sub-affine typed terms.

## Main results

* `HasType.sn`: every simply typed $\lambda_\circ$ term is strongly normalizing under `BaseRed`.
* `HasAffineType.sn`: every affine-typed term is strongly normalizing under `BaseRed`.
* `HasSubAffineType.sn`: every sub-affine-typed term is strongly normalizing under `BaseRed`.
-/

public section

namespace Papers.arxiv_2106_06633

universe u

section StrongNormalization

variable {Var : Type u}

/-- Neutral terms (variables, applications, conditionals): terms that cannot create a new
outermost redex when placed in application or conditional head position. -/
private def Neutral (t : Term Var) : Prop :=
  (∃ x, t = Term.fvar x) ∨ (∃ u v, t = Term.app u v) ∨ (∃ c u v, t = Term.ite c u v)

/-- Tait reducibility predicate indexed by simple types. -/
private def Red : Ty → Term Var → Prop
  | .base (), t => Term.LC t ∧ Relation.SN (BaseRed (Var := Var)) t
  | .arrow A B, t => Term.LC t ∧ ∀ u, Red A u → Red B (Term.app t u)

private theorem Red.lc {A : Ty} {t : Term Var} (h : Red A t) : Term.LC t := by
  cases A with
  | base u => cases u; exact h.1
  | arrow _ _ => exact h.1

private theorem BaseRed.lc_right [Cslib.HasFresh Var] {t t' : Term Var} (h : BaseRed t t') :
    Term.LC t' := by
  obtain ⟨μ, hstep, hmem⟩ := h
  exact hstep.lc_right hmem

private theorem BaseRed.app_left {t t' s : Term Var} (h : BaseRed t t') (hs : Term.LC s) :
    BaseRed (Term.app t s) (Term.app t' s) := by
  obtain ⟨μ, hstep, hmem⟩ := h
  exact ⟨pmfMap (fun u ↦ Term.app u s) μ, Step.app_left hstep hs,
    by rw [mem_support_pmfMap_iff]; exact ⟨t', hmem, rfl⟩⟩

private theorem BaseRed.app_right {s t t' : Term Var} (hs : Term.LC s) (h : BaseRed t t') :
    BaseRed (Term.app s t) (Term.app s t') := by
  obtain ⟨μ, hstep, hmem⟩ := h
  exact ⟨pmfMap (fun u ↦ Term.app s u) μ, Step.app_right hs hstep,
    by rw [mem_support_pmfMap_iff]; exact ⟨t', hmem, rfl⟩⟩

private theorem sn_of_sn_app_left {t s : Term Var} (hs : Term.LC s)
    (h : Relation.SN (BaseRed (Var := Var)) (Term.app t s)) :
    Relation.SN (BaseRed (Var := Var)) t := by
  generalize heq : Term.app t s = w at h
  induction h generalizing t with
  | intro w _ ih =>
    subst heq
    refine Relation.SN.intro fun t' ht' ↦ ?_
    exact ih (Term.app t' s) (ht'.app_left hs) rfl

/-- Girard–Tait conditions CR1, CR2, CR3 proved simultaneously by induction on `A`. -/
private theorem cr_all [Cslib.HasFresh Var] : ∀ A : Ty,
    (∀ t : Term Var, Red A t → Relation.SN (BaseRed (Var := Var)) t) ∧
    (∀ t t' : Term Var, Red A t → BaseRed t t' → Red A t') ∧
    (∀ t : Term Var, Term.LC t → Neutral t → (∀ t', BaseRed t t' → Red A t') → Red A t)
  | .base () => by
    refine ⟨fun _ h ↦ h.2, fun _ _ h hred ↦ ⟨hred.lc_right, h.2.of_rel hred⟩, ?_⟩
    intro t hlc _ hstep
    exact ⟨hlc, Relation.SN.intro fun t' ht' ↦ (hstep t' ht').2⟩
  | .arrow A B => by
    obtain ⟨cr1A, cr2A, cr3A⟩ := cr_all A
    obtain ⟨cr1B, cr2B, cr3B⟩ := cr_all B
    have hcr2 : ∀ t t' : Term Var, Red (.arrow A B) t → BaseRed t t' → Red (.arrow A B) t' := by
      intro t t' ht hred
      refine ⟨hred.lc_right, fun u hu ↦ ?_⟩
      exact cr2B (Term.app t u) (Term.app t' u) (ht.2 u hu) (hred.app_left hu.lc)
    have hcr3 : ∀ t : Term Var, Term.LC t → Neutral t →
        (∀ t', BaseRed t t' → Red (.arrow A B) t') → Red (.arrow A B) t := by
      intro t hlc hneut hstep
      refine ⟨hlc, fun u hu ↦ ?_⟩
      have hsn_u : Relation.SN (BaseRed (Var := Var)) u := cr1A u hu
      induction hsn_u with
      | intro u _ ihu =>
        refine cr3B (Term.app t u) (Term.LC.app hlc hu.lc) (Or.inr (Or.inl ⟨t, u, rfl⟩)) ?_
        rintro w ⟨μ, hs, hw⟩
        cases hs with
        | beta _ _ =>
          rcases hneut with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
        | app_left ht' _ =>
          rw [mem_support_pmfMap_iff] at hw
          obtain ⟨t', ht'mem, rfl⟩ := hw
          exact (hstep t' ⟨_, ht', ht'mem⟩).2 u hu
        | app_right _ hu' =>
          rw [mem_support_pmfMap_iff] at hw
          obtain ⟨u', hu'mem, rfl⟩ := hw
          have hbu : BaseRed u u' := ⟨_, hu', hu'mem⟩
          exact ihu u' hbu (cr2A u u' hu hbu)
    have hcr1 : ∀ t : Term Var, Red (.arrow A B) t → Relation.SN (BaseRed (Var := Var)) t := by
      intro t ht
      obtain ⟨x, _⟩ := Cslib.HasFresh.fresh_exists (∅ : Finset Var)
      have hx : Red A (Term.fvar x) :=
        cr3A (Term.fvar x) (Term.LC.fvar x) (Or.inl ⟨x, rfl⟩) fun _ ⟨_, hs, _⟩ ↦ by cases hs
      exact sn_of_sn_app_left (Term.LC.fvar x) (cr1B _ (ht.2 _ hx))
    exact ⟨hcr1, hcr2, hcr3⟩

private theorem cr1 [Cslib.HasFresh Var] {A : Ty} {t : Term Var} (h : Red A t) :
    Relation.SN (BaseRed (Var := Var)) t := (cr_all A).1 t h

private theorem cr2 [Cslib.HasFresh Var] {A : Ty} {t t' : Term Var} (h : Red A t)
    (hred : BaseRed t t') : Red A t' := (cr_all A).2.1 t t' h hred

private theorem cr3 [Cslib.HasFresh Var] {A : Ty} {t : Term Var} (hlc : Term.LC t)
    (hneut : Neutral t) (hstep : ∀ t', BaseRed t t' → Red A t') : Red A t :=
  (cr_all A).2.2 t hlc hneut hstep

private theorem red_fvar [Cslib.HasFresh Var] (A : Ty) (x : Var) : Red A (Term.fvar x) :=
  cr3 (Term.LC.fvar x) (Or.inl ⟨x, rfl⟩) fun _ ⟨_, hs, _⟩ ↦ by cases hs

private theorem red_one : Red Ty.bool (Term.one : Term Var) :=
  ⟨Term.LC.one, Relation.SN.of_normal normal_one⟩

private theorem red_zero : Red Ty.bool (Term.zero : Term Var) :=
  ⟨Term.LC.zero, Relation.SN.of_normal normal_zero⟩

private theorem red_coin : Red Ty.bool (Term.coin : Term Var) := by
  refine ⟨Term.LC.coin, Relation.SN.intro fun w ⟨μ, hs, hw⟩ ↦ ?_⟩
  cases hs with
  | coin =>
    rw [support_coinPMF] at hw
    rcases hw with rfl | rfl
    · exact Relation.SN.of_normal normal_one
    · exact Relation.SN.of_normal normal_zero

private theorem red_ite [Cslib.HasFresh Var] {A : Ty} {c u v : Term Var}
    (hc : Red Ty.bool c) (hu : Red A u) (hv : Red A v) :
    Red A (Term.ite c u v) := by
  have hsnc := cr1 hc
  induction hsnc generalizing u v with
  | intro c _ ihc =>
    have hsnu := cr1 hu
    induction hsnu generalizing v with
    | intro u _ ihu =>
      have hsnv := cr1 hv
      induction hsnv with
      | intro v _ ihv =>
        refine cr3 (Term.LC.ite hc.lc hu.lc hv.lc) (Or.inr (Or.inr ⟨c, u, v, rfl⟩)) ?_
        rintro w ⟨μ, hs, hw⟩
        cases hs with
        | ite_one _ _ =>
          rw [PMF.mem_support_pure_iff] at hw; subst hw; exact hu
        | ite_zero _ _ =>
          rw [PMF.mem_support_pure_iff] at hw; subst hw; exact hv
        | ite_cond hc' _ _ =>
          rw [mem_support_pmfMap_iff] at hw
          obtain ⟨c', hc'm, rfl⟩ := hw
          have hbc : BaseRed c c' := ⟨_, hc', hc'm⟩
          exact ihc c' hbc (cr2 hc hbc) hu hv
        | ite_then _ hu' _ =>
          rw [mem_support_pmfMap_iff] at hw
          obtain ⟨u', hu'm, rfl⟩ := hw
          have hbu : BaseRed u u' := ⟨_, hu', hu'm⟩
          exact ihu u' hbu (cr2 hu hbu) hv
        | ite_else _ _ hv' =>
          rw [mem_support_pmfMap_iff] at hw
          obtain ⟨v', hv'm, rfl⟩ := hw
          have hbv : BaseRed v v' := ⟨_, hv', hv'm⟩
          exact ihv v' hbv (cr2 hv hbv)

private theorem sn_abs_of_sn_open [Cslib.HasFresh Var] {t : Term Var} {x : Var}
    (h : Relation.SN (BaseRed (Var := Var)) (Term.open' t (Term.fvar x))) :
    Relation.SN (BaseRed (Var := Var)) (Term.abs t) := by
  generalize heq : Term.open' t (Term.fvar x) = w at h
  induction h generalizing t with
  | intro w _ ih =>
    subst heq
    refine Relation.SN.intro fun r ⟨μ, hstep, hr⟩ ↦ ?_
    obtain ⟨μ', hμ, hopen⟩ := hstep.open_of_abs (Term.LC.fvar x)
    rw [hμ, mem_support_pmfMap_iff] at hr
    obtain ⟨t', ht', rfl⟩ := hr
    have hmem : Term.open' t' (Term.fvar x) ∈
        (pmfMap (fun u ↦ Term.open' u (Term.fvar x)) μ').support := by
      rw [mem_support_pmfMap_iff]
      exact ⟨t', ht', rfl⟩
    exact ih (Term.open' t' (Term.fvar x)) ⟨_, hopen, hmem⟩ rfl

private theorem red_abs [Cslib.HasFresh Var] {A B : Ty} {t : Term Var} (hlc : Term.LC (Term.abs t))
    (hbody : ∀ u, Red A u → Red B (Term.open' t u)) :
    Red (.arrow A B) (Term.abs t) := by
  refine ⟨hlc, ?_⟩
  obtain ⟨x, _⟩ := Cslib.HasFresh.fresh_exists (∅ : Finset Var)
  have hsn_abs : Relation.SN (BaseRed (Var := Var)) (Term.abs t) :=
    sn_abs_of_sn_open (x := x) (cr1 (hbody (Term.fvar x) (red_fvar A x)))
  generalize heq : Term.abs t = a at hsn_abs
  induction hsn_abs generalizing t with
  | intro a _ iha =>
    subst heq
    intro u hu
    have hsn_u := cr1 hu
    induction hsn_u with
    | intro u _ ihu =>
      refine cr3 (Term.LC.app hlc hu.lc) (Or.inr (Or.inl ⟨Term.abs t, u, rfl⟩)) ?_
      rintro w ⟨μ, hs, hw⟩
      cases hs with
      | beta _ _ =>
        rw [PMF.mem_support_pure_iff] at hw; subst hw
        exact hbody u hu
      | app_left hst _ =>
        rw [mem_support_pmfMap_iff] at hw
        obtain ⟨a', ha', rfl⟩ := hw
        have hba : BaseRed (Term.abs t) a' := ⟨_, hst, ha'⟩
        obtain ⟨μ', hμ, _⟩ := hst.open_of_abs (Term.LC.fvar x)
        rw [hμ, mem_support_pmfMap_iff] at ha'
        obtain ⟨t', ht', rfl⟩ := ha'
        have hbody' : ∀ v, Red A v → Red B (Term.open' t' v) := by
          intro v hv
          obtain ⟨μ'', hμ'', hopen⟩ := hst.open_of_abs hv.lc
          have hmem'' : t' ∈ μ''.support := by
            have hmem_abs : Term.abs t' ∈ (pmfMap Term.abs μ'').support := by
              rw [← hμ'', hμ, mem_support_pmfMap_iff]
              exact ⟨t', ht', rfl⟩
            rw [mem_support_pmfMap_iff] at hmem_abs
            obtain ⟨t'', ht'', heq'⟩ := hmem_abs
            cases Term.abs.inj heq'
            exact ht''
          have hmem_open : Term.open' t' v ∈ (pmfMap (fun q ↦ Term.open' q v) μ'').support := by
            rw [mem_support_pmfMap_iff]
            exact ⟨t', hmem'', rfl⟩
          exact cr2 (hbody v hv) ⟨_, hopen, hmem_open⟩
        exact iha (Term.abs t') hba hba.lc_right hbody' rfl u hu
      | app_right _ hsu =>
        rw [mem_support_pmfMap_iff] at hw
        obtain ⟨u', hu', rfl⟩ := hw
        have hbu : BaseRed u u' := ⟨_, hsu, hu'⟩
        exact ihu u' hbu (cr2 hu hbu)

private def psubst (σ : Var → Term Var) : Term Var → Term Var
  | .bvar i => .bvar i
  | .fvar x => σ x
  | .abs t => .abs (psubst σ t)
  | .app fn arg => .app (psubst σ fn) (psubst σ arg)
  | .one => .one
  | .zero => .zero
  | .ite c u v => .ite (psubst σ c) (psubst σ u) (psubst σ v)
  | .coin => .coin

private theorem psubst_fvar (t : Term Var) : psubst Term.fvar t = t := by
  induction t with
  | bvar _ | fvar _ | one | zero | coin => rfl
  | abs t ih => exact congrArg Term.abs ih
  | app fn arg ih1 ih2 => exact congrArg₂ Term.app ih1 ih2
  | ite c u v ih1 ih2 ih3 => simp [psubst, ih1, ih2, ih3]

private theorem psubst_congr [DecidableEq Var] {σ₁ σ₂ : Var → Term Var} {t : Term Var}
    (h : ∀ x ∈ t.fv, σ₁ x = σ₂ x) : psubst σ₁ t = psubst σ₂ t := by
  induction t with
  | bvar _ | one | zero | coin => rfl
  | fvar x => exact h x (by simp)
  | abs t ih => exact congrArg Term.abs (ih h)
  | app fn arg ih1 ih2 =>
    exact congrArg₂ Term.app
      (ih1 fun x hx ↦ h x (Finset.mem_union_left _ hx))
      (ih2 fun x hx ↦ h x (Finset.mem_union_right _ hx))
  | ite c u v ih1 ih2 ih3 =>
    have h1 := ih1 fun x hx ↦ h x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have h2 := ih2 fun x hx ↦ h x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have h3 := ih3 fun x hx ↦ h x (Finset.mem_union_right _ hx)
    simp [psubst, h1, h2, h3]

private theorem psubst_openRec [Cslib.HasFresh Var] {σ : Var → Term Var} (hσ : ∀ x, Term.LC (σ x))
    (k : ℕ) (u t : Term Var) :
    psubst σ (Term.openRec k u t) = Term.openRec k (psubst σ u) (psubst σ t) := by
  induction t generalizing k with
  | bvar i =>
    by_cases h : k = i <;> simp [psubst, h]
  | fvar x =>
    simp only [Term.openRec_fvar, psubst]
    exact (Term.openRec_lc (hσ x) k _).symm
  | abs t ih => exact congrArg Term.abs (ih (k + 1))
  | app fn arg ih1 ih2 => exact congrArg₂ Term.app (ih1 k) (ih2 k)
  | one | zero | coin => rfl
  | ite c u' v' ih1 ih2 ih3 => simp [psubst, ih1 k, ih2 k, ih3 k]

private theorem psubst_open' [Cslib.HasFresh Var] {σ : Var → Term Var} (hσ : ∀ x, Term.LC (σ x))
    (u t : Term Var) :
    psubst σ (Term.open' t u) = Term.open' (psubst σ t) (psubst σ u) :=
  psubst_openRec hσ 0 u t

private theorem psubst_lc [Cslib.HasFresh Var] {t : Term Var} (ht : Term.LC t)
    {σ : Var → Term Var} (hσ : ∀ x, Term.LC (σ x)) : Term.LC (psubst σ t) := by
  classical
  induction ht generalizing σ with
  | fvar x => exact hσ x
  | @abs L t _ ih =>
    refine Term.LC.abs (L ∪ t.fv) fun y hy ↦ ?_
    simp only [Finset.mem_union, not_or] at hy
    let σ' := Function.update σ y (Term.fvar y)
    have hσ' : ∀ z, Term.LC (σ' z) := by
      intro z
      by_cases h : z = y
      · subst h; simpa [σ'] using Term.LC.fvar z
      · simpa [σ', Function.update_of_ne h] using hσ z
    have hres := ih y hy.1 hσ'
    have heq : psubst σ' (Term.open' t (Term.fvar y)) =
        Term.open' (psubst σ t) (Term.fvar y) := by
      rw [psubst_open' hσ' (Term.fvar y) t]
      have hcongr : psubst σ' t = psubst σ t := psubst_congr fun z hz ↦ by
        have hzy : z ≠ y := fun h ↦ hy.2 (h ▸ hz)
        simp [σ', Function.update_of_ne hzy]
      simp [psubst, σ', hcongr]
    rwa [heq] at hres
  | app _ _ ih1 ih2 => exact Term.LC.app (ih1 hσ) (ih2 hσ)
  | one => exact Term.LC.one
  | zero => exact Term.LC.zero
  | ite _ _ _ ih1 ih2 ih3 => exact Term.LC.ite (ih1 hσ) (ih2 hσ) (ih3 hσ)
  | coin => exact Term.LC.coin

private theorem fundamental_red [Cslib.HasFresh Var] {Γ : Ctx Var} {t : Term Var} {A : Ty}
    (ht : HasType Γ t A) {σ : Var → Term Var}
    (hσ_lc : ∀ x, Term.LC (σ x))
    (hσ : ∀ x B, ⟨x, B⟩ ∈ Γ → Red B (σ x)) :
    Red A (psubst σ t) := by
  classical
  induction ht generalizing σ with
  | var _ hmem => exact hσ _ _ hmem
  | @abs L Γ t A B hbody ih =>
    have hlc_abs : Term.LC (Term.abs (psubst σ t)) := by
      have ht_lc : Term.LC (Term.abs t) := (HasType.abs L hbody).lc
      exact psubst_lc ht_lc hσ_lc
    refine red_abs hlc_abs fun u hu ↦ ?_
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists
      (L ∪ t.fv ∪ Cslib.LambdaCalculus.LocallyNameless.Context.dom Γ)
    simp only [Finset.mem_union, mem_ctxDom_iff, not_or] at hx
    let σ' := Function.update σ x u
    have hσ'_lc : ∀ z, Term.LC (σ' z) := by
      intro z
      by_cases hzx : z = x
      · subst hzx; simpa [σ'] using hu.lc
      · simpa [σ', Function.update_of_ne hzx] using hσ_lc z
    have hσ' : ∀ y C, ⟨y, C⟩ ∈ ⟨x, A⟩ :: Γ → Red C (σ' y) := by
      intro y C hy
      rcases List.mem_cons.mp hy with hEq | htl
      · cases hEq; simpa [σ'] using hu
      · have hyx : y ≠ x := by
          rintro rfl
          exact hx.2 (List.mem_keys.mpr ⟨C, htl⟩)
        simpa [σ', Function.update_of_ne hyx] using hσ y C htl
    have hres := ih x hx.1.1 hσ'_lc hσ'
    have heq : psubst σ' (Term.open' t (Term.fvar x)) = Term.open' (psubst σ t) u := by
      rw [psubst_open' hσ'_lc (Term.fvar x) t]
      have hcongr : psubst σ' t = psubst σ t := psubst_congr fun z hz ↦ by
        have hzx : z ≠ x := fun h ↦ hx.1.2 (h ▸ hz)
        simp [σ', Function.update_of_ne hzx]
      simp [psubst, σ', hcongr]
    rwa [heq] at hres
  | app _ _ ih1 ih2 => exact (ih1 hσ_lc hσ).2 _ (ih2 hσ_lc hσ)
  | one _ => exact red_one
  | zero _ => exact red_zero
  | coin _ => exact red_coin
  | ite _ _ _ ih1 ih2 ih3 => exact red_ite (ih1 hσ_lc hσ) (ih2 hσ_lc hσ) (ih3 hσ_lc hσ)

/-- **Strong Normalization of $\lambda_\circ$** (Section 2, L179): every simply typed term is
strongly normalizing under `BaseRed`. -/
theorem HasType.sn [Cslib.HasFresh Var] {Γ : Ctx Var} {t : Term Var} {A : Ty} (ht : HasType Γ t A) :
    Relation.SN (BaseRed (Var := Var)) t := by
  have hred := fundamental_red ht Term.LC.fvar fun x B _ ↦ red_fvar B x
  rw [psubst_fvar] at hred
  exact cr1 hred

/-- Strong normalization for affine-typed $\lambda_\circ$ terms. -/
theorem HasAffineType.sn [Cslib.HasFresh Var] {Γ : Ctx Var} {t : Term Var} {A : Ty}
    (ht : HasAffineType Γ t A) :
    Relation.SN (BaseRed (Var := Var)) t :=
  ht.toSubAffine.toSimple.sn

/-- Strong normalization for sub-affine-typed $\lambda_\circ$ terms. -/
theorem HasSubAffineType.sn [Cslib.HasFresh Var] {Γ : Ctx Var} {t : Term Var} {A : Ty}
    (ht : HasSubAffineType Γ t A) :
    Relation.SN (BaseRed (Var := Var)) t :=
  ht.toSimple.sn

end StrongNormalization

end Papers.arxiv_2106_06633
