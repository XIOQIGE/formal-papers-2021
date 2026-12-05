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

public import Papers.arxiv_2104_08958.WeakeningSubst

/-!
# Lemma 2 (Set Case Analysis), Generalized `U_i` Cases, Points, and Sequents

This module derives the major structural consequences of the Fundamental Theorem of Parametricity
and well-formed substitution (`Papers.arxiv_2104_08958.WeakeningSubst`):

1. **Lemma 2 — Set Case Analysis (`lem:cases`, `main.tex:833-843`)** (`lemma2_set_case_analysis`)
   and its **generalization to `U_i` (`main.tex:1018-1022`)** (`type_case_analysis`).
2. **Magmas and Groups in BTT (`main.tex:504, 509, 751, 761-762`)**: `magmaClass`, `groupAxioms`,
   `groupClass`, and a non-degenerate 2-element group witness `z2GroupVal` (`ℤ/2ℤ`).
3. **Section 3.7 Points (`main.tex:740-751`)**: `isPoint_sort_var`, `isPoint_group_elem`, and
   unconditional preservation of `IsPoint` under arbitrary well-formed context extensions
   (`isPoint_weaken_append`).
4. **Sections 3.1 & 3.6 positive and negative sequents (`main.tex:493-510, 712-725`)**, including
   genuine refutations (`¬ HasType ...`) of ill-typed cross-sort and class-level equalities.

## Main definitions

- `magmaClass`, `groupAxioms`, `groupClass`: BTT class expressions for magmas and groups.
- `z2GroupVal`: concrete non-trivial 2-element group (`ℤ/2ℤ`) witnessing group inhabitation.

## Main results

- `hasType_applyProjPath_of_isSortPath`: sort projections are well-formed sets.
- `lemma2_set_case_analysis`: Lemma 2 (`lem:cases`, `main.tex:833-843`).
- `type_case_analysis`: generalized `U_i` case analysis (`main.tex:1018-1022`).
- `isPoint_of_setShape_sortPath`, `isPoint_sort_var`, `isPoint_group_elem`,
  `isPoint_weaken_append`: Section 3.7 `Point` properties and extension invariance.
- `sequent_eq_same_sort`, `not_sequent_eq_diff_sorts`, `sequent_eq_endo`, `sequent_eq_fun`,
  `not_sequent_eq_sets`, `not_sequent_eq_class`, `not_sequent_eq_groups`,
  `sequent_isoEq_sets`, `sequent_isoEq_groups`, `sequent_pair_sigma`, `sequent_pair_prod`,
  `sequent_snd_prod_eq`, `not_sequent_snd_sigma_eq`, `sequent_bag_app_eq`:
  all positive and negative sequents from Sections 3.1 and 3.6 (`main.tex:493-510, 712-725`).

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1, 3.6, 3.7, 4.1, and 4.3.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section Lemma2AndTypeCases

private lemma bttMem_setType_of_stripSub {ρ : Env.{u}} {v : ZFSet.{u}} :
    ∀ {τ : Expr}, stripSub τ = .setType → bttMem v (eval ρ τ) → bttMem v (eval ρ .setType)
  | .setType, _, h => h
  | .sub τ' _, hs, h => by
      rw [eval_sub, bttMem_semSub] at h
      exact bttMem_setType_of_stripSub (τ := τ') hs h.1
  | .var _, hs, _ | .boolType, hs, _ | .boolLit _, hs, _ | .sigma _ _, hs, _
  | .pair _ _, hs, _ | .fst _, hs, _ | .snd _, hs, _ | .pi _ _, hs, _
  | .lam _ _, hs, _ | .app _ _, hs, _ | .eq _ _, hs, _ | .isoEq _ _ _, hs, _
  | .forallE _ _, hs, _ | .existsE _ _, hs, _ | .notE _, hs, _ | .orE _ _, hs, _
  | .andE _ _, hs, _ | .impE _ _, hs, _ | .iffE _ _, hs, _ | .theE _ _, hs, _ => by cases hs

private lemma stripSub_psubst_setType (sub : ℕ → Expr) {τ : Expr}
    (hs : stripSub τ = .setType) : stripSub (psubst sub τ) = .setType := by
  induction τ with
  | setType => rfl
  | sub τ' _ ihτ _ => exact ihτ hs
  | _ => cases hs

private lemma walkClassType_psubst_setType :
    ∀ (p : List Bool) (sub : ℕ → Expr) (σ : Expr),
    (∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType) →
    ∃ τ', walkClassType p (psubst sub σ) = some τ' ∧ stripSub τ' = .setType
  | [], sub, σ, ⟨τ, hw, hs⟩ => by
      simp only [walkClassType, Option.some.injEq] at hw; subst hw
      exact ⟨psubst sub σ, by simp [walkClassType], stripSub_psubst_setType sub hs⟩
  | d :: ds, sub, σ, ⟨τ, hw, hs⟩ => by
      induction σ with
      | sub σ' φ ihσ _ =>
        simp only [walkClassType] at hw
        split_ifs at hw with hcls
        simp only [psubst, walkClassType, isClassShape_psubst_of_true sub hcls, ↓reduceIte]
        exact ihσ hw
      | sigma σ₁ σ₂ _ _ =>
        cases d with
        | false =>
          by_cases hcls : (isClassShape σ₁ || isClassShape σ₂) = true
          · have hw' : walkClassType ds σ₁ = some τ := by simpa [hcls] using hw
            have hcls' : (isClassShape (psubst sub σ₁) ||
                isClassShape (psubst (liftSub sub) σ₂)) = true :=
              isClassShape_psubst_of_true sub (σ := .sigma σ₁ σ₂) hcls
            simpa [hcls'] using walkClassType_psubst_setType ds sub σ₁ ⟨τ, hw', hs⟩
          · simp [hcls] at hw
        | true =>
          by_cases hcls : (isClassShape σ₁ || isClassShape σ₂) = true
          · have hw' : walkClassType ds σ₂ = some τ := by simpa [hcls] using hw
            have hcls' : (isClassShape (psubst sub σ₁) ||
                isClassShape (psubst (liftSub sub) σ₂)) = true :=
              isClassShape_psubst_of_true sub (σ := .sigma σ₁ σ₂) hcls
            simpa [hcls'] using walkClassType_psubst_setType ds (liftSub sub) σ₂ ⟨τ, hw', hs⟩
          · simp [hcls] at hw
      | _ => cases d <;> cases hw

/-- Any sort projection `applyProjPath p (.var i)` along `IsSortPath Γ i p` is a well-formed set
expression `Γ ⊨ applyProjPath p (.var i) : Set`. -/
theorem hasType_applyProjPath_of_isSortPath {Γ : Ctx} {i : ℕ} {p : List Bool}
    (hΓ : WfCtx.{u} Γ) (hp : IsSortPath Γ i p) :
    HasType.{u} Γ (applyProjPath p (.var i)) .setType := by
  have aux : ∀ (q : List Bool) (e σ : Expr),
      IsType.{u} Γ σ → HasType.{u} Γ e σ →
      (∃ τ, walkClassType q σ = some τ ∧ stripSub τ = .setType) →
      HasType.{u} Γ (applyProjPath q e) .setType := by
    intro q; induction q with
    | nil =>
      intro e σ _ he ⟨τ, hw, hs⟩
      have h : σ = τ := by simpa using hw
      subst h
      exact ⟨hΓ, he.2.1, wfExpr_setType hΓ, fun ρ hρ ↦
        bttMem_setType_of_stripSub hs (he.2.2.2 ρ hρ)⟩
    | cons d q ih =>
      intro e σ hσ he ⟨τ, hw, hs⟩
      induction σ with
      | sub σ' φ ihσ _ =>
        by_cases hcls : isClassShape σ' = true
        · have hw' : walkClassType (d :: q) σ' = some τ := by simpa [hcls] using hw
          have hsub := (wf_iff_wfStep (.expr Γ (.sub σ' φ))).mp
            (by rcases hσ with h | h <;> exact h.2.1)
          have hσ'w : WfExpr.{u} Γ σ' := by rcases hsub.1 with h | h <;> exact h.2.1
          exact ihσ hsub.1 (hasType_sub_elim hσ'w he) hw'
        · simp [hcls] at hw
      | sigma σ₁ σ₂ _ _ =>
        have hsig := (wf_iff_wfStep (.expr Γ (.sigma σ₁ σ₂))).mp
          (by rcases hσ with h | h <;> exact h.2.1)
        cases d with
        | false =>
          by_cases hcls : (isClassShape σ₁ || isClassShape σ₂) = true
          · have hw' : walkClassType q σ₁ = some τ := by simpa [hcls] using hw
            exact ih (.fst e) σ₁ hsig.1 (hasType_fst hsig.1 hsig.2 he) ⟨τ, hw', hs⟩
          · simp [hcls] at hw
        | true =>
          by_cases hcls : (isClassShape σ₁ || isClassShape σ₂) = true
          · have hw' : walkClassType q σ₂ = some τ := by simpa [hcls] using hw
            have hfst := hasType_fst hsig.1 hsig.2 he
            exact ih (.snd e) (subst0 (.fst e) σ₂) (isType_subst0 hsig.1 hfst hsig.2)
              (hasType_snd hsig.1 hsig.2 he) (walkClassType_psubst_setType q _ σ₂ ⟨τ, hw', hs⟩)
          · simp [hcls] at hw
      | _ => cases d <;> cases hw
  obtain ⟨σ, τ, hl, hw, hs⟩ := hp
  exact aux p (.var i) σ (isType_of_lookupVar hΓ hl) (hasType_var_of_lookupVar hΓ hl) ⟨τ, hw, hs⟩

/-- A sort-path set `s` (`projHead s = applyProjPath p (.var i)`) makes `x : s` a `Point`
(`main.tex:740-751, 838`). -/
theorem isPoint_of_setShape_sortPath {Γ : Ctx} {s : Expr} {i : ℕ} {p : List Bool}
    (hs : HasType.{u} Γ s .setType)
    (hph : projHead s = applyProjPath p (.var i)) (hp : IsSortPath Γ i p) :
    IsPoint.{u} (.decl s :: Γ) (.var 0) := by
  have hctx := wfCtx_cons_decl (Or.inl hs)
  refine ⟨hctx, wfExpr_var hctx rfl, fun v ⟨ρ₀, hρ₀⟩ ↦ ?_⟩
  have hP := wfCtx_ctxParam hs.1
  have gs := hasType_setType_goodSet hs
  have hρ : Sat Γ ρ₀.tail := hρ₀.1
  have ha : bttMem (ρ₀ 0) (eval ρ₀.tail s) := hρ₀.2
  have hau : ρ₀ 0 ∈ unSetVal (evalElem ρ₀.tail (applyProjPath p (.var i))) :=
    hph ▸ mem_unSetVal_projHead ρ₀.tail s
      ((bttMem_iff_mem_unSetVal (gs.isSet ρ₀.tail hρ) (ρ₀ 0)).mp ha)
  obtain ⟨θ, hθ, he1, hswap⟩ := ctxParam_exists_single_swap hP hρ hp hau v
  have htr : evalTransport θ s (ρ₀ 0) = v := by
    rw [evalTransport_eq_of_projHead_eq θ (hph.trans (projHead_applyProjPath_var p i).symm)]
    exact hswap
  have hmem₂ : bttMem v (eval θ.env₂ s) := htr ▸ gs.mapMem θ hθ (ρ₀ 0) (he1.symm ▸ ha)
  exact ⟨Env.cons v θ.env₂, sat_cons_decl.mpr ⟨(ctxIso_sat hθ).2, hmem₂⟩,
    by simp⟩

/-- **Lemma 2 (Set Case Analysis, `lem:cases`, `main.tex:833-843`)**:
If `Γ ⊨ s : Set`, then in `Γ; x:s` (where `x = .var 0`), one of four exhaustive cases holds:
1. `Γ; x:s ⊨ x : Bool`,
2. `Γ; x:s ⊨ x : Point` and `Γ; x:s ⊨ x : π_{i₁}(⋯π_{iₙ}(m)⋯)` for a sort projection of a
   variable `m` declared in `Γ` (allowing `n = 0`),
3. `Γ; x:s ⊨ x : Σ_{y:u} w` for well-formed sets `u, w` with `exprSize (Σ_{y:u} w) ≤ exprSize s`,
4. `Γ; x:s ⊨ x : Π_{y:u} w` for well-formed sets `u, w` with `exprSize (Π_{y:u} w) ≤ exprSize s`.
-/
theorem lemma2_set_case_analysis {Γ : Ctx} {s : Expr} (hs : HasType.{u} Γ s .setType) :
    HasType.{u} (.decl s :: Γ) (.var 0) .boolType ∨
    (IsPoint.{u} (.decl s :: Γ) (.var 0) ∧
      ∃ (i : ℕ) (p : List Bool), IsSortPath Γ i p ∧
        HasType.{u} (.decl s :: Γ) (.var 0) (shift 1 0 (applyProjPath p (.var i)))) ∨
    (∃ u w : Expr, HasType.{u} Γ u .setType ∧ HasType.{u} (.decl u :: Γ) w .setType ∧
      HasType.{u} (.decl s :: Γ) (.var 0) (shift 1 0 (.sigma u w)) ∧
      exprSize (.sigma u w) ≤ exprSize s) ∨
    (∃ u w : Expr, HasType.{u} Γ u .setType ∧ HasType.{u} (.decl u :: Γ) w .setType ∧
      HasType.{u} (.decl s :: Γ) (.var 0) (shift 1 0 (.pi u w)) ∧
      exprSize (.pi u w) ≤ exprSize s) := by
  have hctx := wfCtx_cons_decl (Or.inl hs)
  have hvar := wfExpr_var (i := 0) hctx rfl
  have gs := hasType_setType_goodSet hs
  have sh := hasType_setType_setShape hs
  have mem_head : ∀ {ρ : Env.{u}}, Sat (.decl s :: Γ) ρ →
      ρ 0 ∈ unSetVal (evalElem ρ.tail (projHead s)) := fun {ρ} hρ ↦
    mem_unSetVal_projHead ρ.tail s ((bttMem_iff_mem_unSetVal (gs.isSet ρ.tail hρ.1) (ρ 0)).mp hρ.2)
  cases sh with
  | boolType hph =>
    left
    refine ⟨hctx, hvar, wfExpr_boolType hctx, fun ρ hρ ↦ ?_⟩
    have hm := hph ▸ mem_head hρ
    have hmem := (bttMem_iff_mem_unSetVal ((goodSet_boolType Γ).isSet ρ.tail hρ.1) (ρ 0)).mpr hm
    simpa [evalElem_eq_toElem, eval_var, eval_boolType] using hmem
  | @sortPath _ _ i p hph hp =>
    right; left
    refine ⟨isPoint_of_setShape_sortPath hs hph hp, i, p, hp, ?_⟩
    have hsp := hasType_applyProjPath_of_isSortPath hs.1 hp
    refine ⟨hctx, hvar, wfExpr_weaken_decl hctx hsp.2.1, fun ρ hρ ↦ ?_⟩
    have hm := hph ▸ mem_head hρ
    have hSet : bttMem (evalElem ρ.tail (applyProjPath p (.var i))) semSett := by
      simpa [eval_setType] using hsp.2.2.2 ρ.tail hρ.1
    have hmem := (bttMem_iff_mem_unSetVal hSet (ρ 0)).mpr hm
    rw [eval_shift_one_eq_dropAt]
    have ht : Env.dropAt 0 ρ = ρ.tail := by funext j; simp [Env.dropAt_at, Env.tail_at]
    rw [ht]; simpa using hmem
  | @sigma _ _ v w hph hnv hnw gv gw _ _ _ _ =>
    right; right; left
    obtain ⟨k, hk⟩ := hs.2.1
    have hsub := wfAt_projHead_subterms hk (Or.inl hph)
    have hv : HasType.{u} Γ v .setType :=
      ⟨hs.1, ⟨k, hsub.1⟩, wfExpr_setType hs.1, fun ρ hρ ↦ by rw [eval_setType]; exact gv.isSet ρ hρ⟩
    have hctxv := wfCtx_cons_decl (Or.inl hv)
    have hw : HasType.{u} (.decl v :: Γ) w .setType :=
      ⟨hctxv, ⟨k, hsub.2⟩, wfExpr_setType hctxv,
        fun ρ hρ ↦ by rw [eval_setType]; exact gw.isSet ρ hρ⟩
    have hsig := hasType_sigma_set hv hw hnv hnw
    refine ⟨v, w, hv, hw, ⟨hctx, hvar, wfExpr_weaken_decl hctx hsig.2.1, fun ρ hρ ↦ ?_⟩, ?_⟩
    · have hm := hph ▸ mem_head hρ
      have hSet : bttMem (evalElem ρ.tail (.sigma v w)) semSett := by
        simpa [eval_setType] using hsig.2.2.2 ρ.tail hρ.1
      have hmem := (bttMem_iff_mem_unSetVal hSet (ρ 0)).mpr hm
      rw [eval_shift_one_eq_dropAt]
      have ht : Env.dropAt 0 ρ = ρ.tail := by funext j; simp [Env.dropAt_at, Env.tail_at]
      rw [ht]; simpa using hmem
    · rw [← hph]; exact exprSize_projHead_le s
  | @pi _ _ v w hph _ gv gw _ _ _ _ =>
    right; right; right
    obtain ⟨k, hk⟩ := hs.2.1
    have hsub := wfAt_projHead_subterms hk (Or.inr hph)
    have hv : HasType.{u} Γ v .setType :=
      ⟨hs.1, ⟨k, hsub.1⟩, wfExpr_setType hs.1, fun ρ hρ ↦ by rw [eval_setType]; exact gv.isSet ρ hρ⟩
    have hctxv := wfCtx_cons_decl (Or.inl hv)
    have hw : HasType.{u} (.decl v :: Γ) w .setType :=
      ⟨hctxv, ⟨k, hsub.2⟩, wfExpr_setType hctxv,
        fun ρ hρ ↦ by rw [eval_setType]; exact gw.isSet ρ hρ⟩
    have hpi := hasType_pi hv hw
    refine ⟨v, w, hv, hw, ⟨hctx, hvar, wfExpr_weaken_decl hctx hpi.2.1, fun ρ hρ ↦ ?_⟩, ?_⟩
    · have hm := hph ▸ mem_head hρ
      have hSet : bttMem (evalElem ρ.tail (.pi v w)) semSett := by
        simpa [eval_setType] using hpi.2.2.2 ρ.tail hρ.1
      have hmem := (bttMem_iff_mem_unSetVal hSet (ρ 0)).mpr hm
      rw [eval_shift_one_eq_dropAt]
      have ht : Env.dropAt 0 ρ = ρ.tail := by funext j; simp [Env.dropAt_at, Env.tail_at]
      rw [ht]; simpa using hmem
    · rw [← hph]; exact exprSize_projHead_le s
  | emptyCtx hEmpty =>
    left
    exact ⟨hctx, hvar, wfExpr_boolType hctx, fun ρ hρ ↦ False.elim (hEmpty ρ.tail hρ.1)⟩

private lemma class_stripSub_cases {Γ : Ctx} :
    ∀ {σ : Expr}, IsClass.{u} Γ σ →
    (stripSub σ = .setType ∧ HasType.{u} (.decl σ :: Γ) (.var 0) .setType) ∨
    (∃ τ γ : Expr, stripSub σ = .sigma τ γ ∧
      IsType.{u} Γ τ ∧ IsType.{u} (.decl τ :: Γ) γ ∧
      (isClassShape τ || isClassShape γ) = true ∧
      HasType.{u} (.decl σ :: Γ) (.var 0) (shift 1 0 (.sigma τ γ)) ∧
      exprSize (.sigma τ γ) ≤ exprSize σ)
  | .setType, h => by
      left; exact ⟨rfl, by simpa [shift] using hasType_var_zero (Or.inr h)⟩
  | .sigma τ γ, h => by
      right
      have hstep := (wf_iff_wfStep (.expr Γ (.sigma τ γ))).mp h.2.1
      exact ⟨τ, γ, rfl, hstep.1, hstep.2, h.2.2, hasType_var_zero (Or.inr h), le_rfl⟩
  | .sub σ' φ, h => by
      have hstep := (wf_iff_wfStep (.expr Γ (.sub σ' φ))).mp h.2.1
      have hσ' : IsClass.{u} Γ σ' :=
        ⟨h.1, by rcases hstep.1 with h1 | h1 <;> exact h1.2.1, h.2.2⟩
      have hctx := wfCtx_cons_decl (Or.inr h)
      have hvar := wfExpr_var (i := 0) hctx rfl
      rcases class_stripSub_cases hσ' with ⟨hs, ht⟩ | ⟨τ, γ, hs, hτ, hγ, hc, ht, hsz⟩
      · left
        refine ⟨hs, ⟨hctx, hvar, wfExpr_setType hctx, fun ρ hρ ↦ ?_⟩⟩
        have hm := hρ.2; rw [eval_sub, bttMem_semSub] at hm
        exact ht.2.2.2 ρ ⟨hρ.1, hm.1⟩
      · right
        refine ⟨τ, γ, hs, hτ, hγ, hc,
          ⟨hctx, hvar, wfExpr_weaken_decl hctx (wfExpr_sigma hτ hγ), fun ρ hρ ↦ ?_⟩, ?_⟩
        · have hm := hρ.2; rw [eval_sub, bttMem_semSub] at hm
          exact ht.2.2.2 ρ ⟨hρ.1, hm.1⟩
        · exact le_trans hsz (by simp; omega)
  | .var _, h | .boolType, h | .boolLit _, h | .pair _ _, h | .fst _, h | .snd _, h
  | .pi _ _, h | .lam _ _, h | .app _ _, h | .eq _ _, h | .isoEq _ _ _, h
  | .forallE _ _, h | .existsE _ _, h | .notE _, h | .orE _ _, h | .andE _ _, h
  | .impE _ _, h | .iffE _ _, h | .theE _ _, h => by cases h.2.2

/-- **Generalized `U_i` Case Analysis (`main.tex:1018-1022`)**:
Every well-formed type `Γ ⊨ σ : U_i` (set or class) falls into one of six cases in `Γ; x:σ`:
the four set cases of Lemma 2 (`Bool`, sort projection + `Point`, set-level `Σ`, set-level `Π`),
or the two class cases (`Set`, or class-level `Σ_{y:τ} γ` no larger than `σ`). -/
theorem type_case_analysis {Γ : Ctx} {σ : Expr} (hσ : IsType.{u} Γ σ) :
    HasType.{u} (.decl σ :: Γ) (.var 0) .boolType ∨
    (IsPoint.{u} (.decl σ :: Γ) (.var 0) ∧
      ∃ (i : ℕ) (p : List Bool), IsSortPath Γ i p ∧
        HasType.{u} (.decl σ :: Γ) (.var 0) (shift 1 0 (applyProjPath p (.var i)))) ∨
    (∃ u w : Expr, HasType.{u} Γ u .setType ∧ HasType.{u} (.decl u :: Γ) w .setType ∧
      HasType.{u} (.decl σ :: Γ) (.var 0) (shift 1 0 (.sigma u w)) ∧
      exprSize (.sigma u w) ≤ exprSize σ) ∨
    (∃ u w : Expr, HasType.{u} Γ u .setType ∧ HasType.{u} (.decl u :: Γ) w .setType ∧
      HasType.{u} (.decl σ :: Γ) (.var 0) (shift 1 0 (.pi u w)) ∧
      exprSize (.pi u w) ≤ exprSize σ) ∨
    HasType.{u} (.decl σ :: Γ) (.var 0) .setType ∨
    (∃ τ γ : Expr, IsType.{u} Γ τ ∧ IsType.{u} (.decl τ :: Γ) γ ∧
      (isClassShape τ || isClassShape γ) = true ∧
      HasType.{u} (.decl σ :: Γ) (.var 0) (shift 1 0 (.sigma τ γ)) ∧
      exprSize (.sigma τ γ) ≤ exprSize σ) := by
  rcases hσ with hs | hc
  · rcases lemma2_set_case_analysis hs with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases class_stripSub_cases hc with ⟨_, ht⟩ | ⟨τ, γ, _, hτ, hγ, hcl, ht, hsz⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨τ, γ, hτ, hγ, hcl, ht, hsz⟩))))

end Lemma2AndTypeCases

section GroupAndMagma

/-- The signature-axiom class of magmas `Magma := Σ_{α:Set} ((α × α) → α)` (`main.tex:761`). -/
@[expose] def magmaClass : Expr :=
  .sigma .setType (.pi (.sigma (.var 0) (.var 1)) (.var 1))

/-- Group axioms in context `G : Magma` (associativity, identity element, two-sided inverses;
`main.tex:762`). -/
@[expose] def groupAxioms : Expr :=
  let α : ℕ → Expr := fun k ↦ .fst (.var k)
  let mul : ℕ → Expr → Expr → Expr := fun k a b ↦ .app (.snd (.var k)) (.pair a b)
  let assoc : Expr :=
    .forallE (α 0) (.forallE (α 1) (.forallE (α 2)
      (.eq (mul 3 (mul 3 (.var 2) (.var 1)) (.var 0))
           (mul 3 (.var 2) (mul 3 (.var 1) (.var 0))))))
  let idAndInv : Expr :=
    .existsE (α 0)
      (.andE
        (.forallE (α 1)
          (.andE (.eq (mul 2 (.var 1) (.var 0)) (.var 0))
                 (.eq (mul 2 (.var 0) (.var 1)) (.var 0))))
        (.forallE (α 1)
          (.existsE (α 2)
            (.andE (.eq (mul 3 (.var 1) (.var 0)) (.var 2))
                   (.eq (mul 3 (.var 0) (.var 1)) (.var 2))))))
  .andE assoc idAndInv

/-- The class of groups `Group := S_{G:Magma} GroupAxioms(G)` (`main.tex:504, 509, 751, 762`). -/
@[expose] def groupClass : Expr :=
  .sub magmaClass groupAxioms

/-- Defining structure of `magmaClass`. -/
theorem magmaClass_eq :
    magmaClass = .sigma .setType (.pi (.sigma (.var 0) (.var 1)) (.var 1)) := rfl

/-- Defining structure of `groupClass`. -/
theorem groupClass_eq : groupClass = .sub magmaClass groupAxioms := rfl

/-- Defining structure of `groupAxioms`. -/
theorem groupAxioms_eq :
    groupAxioms =
      let α : ℕ → Expr := fun k ↦ .fst (.var k)
      let mul : ℕ → Expr → Expr → Expr := fun k a b ↦ .app (.snd (.var k)) (.pair a b)
      let assoc : Expr :=
        .forallE (α 0) (.forallE (α 1) (.forallE (α 2)
          (.eq (mul 3 (mul 3 (.var 2) (.var 1)) (.var 0))
               (mul 3 (.var 2) (mul 3 (.var 1) (.var 0))))))
      let idAndInv : Expr :=
        .existsE (α 0)
          (.andE
            (.forallE (α 1)
              (.andE (.eq (mul 2 (.var 1) (.var 0)) (.var 0))
                     (.eq (mul 2 (.var 0) (.var 1)) (.var 0))))
            (.forallE (α 1)
              (.existsE (α 2)
                (.andE (.eq (mul 3 (.var 1) (.var 0)) (.var 2))
                       (.eq (mul 3 (.var 0) (.var 1)) (.var 2))))))
      .andE assoc idAndInv := rfl

/-- `magmaClass` is closed under `shift`. -/
@[simp] theorem shift_magmaClass_closed (d c : ℕ) : shift d c magmaClass = magmaClass := by
  simp [magmaClass]

/-- `groupAxioms` is closed under `shift` at cutoff `≥ 1`. -/
@[simp] theorem shift_groupAxioms_closed (d c : ℕ) :
    shift d (c + 1) groupAxioms = groupAxioms := by
  simp [groupAxioms]

/-- `groupClass` is closed under `shift`. -/
@[simp] theorem shift_groupClass_closed (d c : ℕ) : shift d c groupClass = groupClass := by
  simp [groupClass, magmaClass, groupAxioms]

/-- `magmaClass` is closed under `psubst`. -/
@[simp] theorem psubst_magmaClass_closed (f : ℕ → Expr) : psubst f magmaClass = magmaClass := by
  simp [magmaClass]

/-- `groupClass` is closed under `psubst`. -/
@[simp] theorem psubst_groupClass_closed (f : ℕ → Expr) : psubst f groupClass = groupClass := by
  simp [groupClass, magmaClass, groupAxioms]

/-- `magmaClass` is a well-formed class in every well-formed context `Γ`. -/
theorem isClass_magma {Γ : Ctx} (hΓ : WfCtx.{u} Γ) : IsClass.{u} Γ magmaClass := by
  have hS := isClass_setType hΓ
  have hα0 : HasType.{u} (.decl .setType :: Γ) (.var 0) .setType := by
    simpa using hasType_var_zero (Or.inr hS)
  have hctx2 := wfCtx_cons_decl (Or.inl hα0)
  have hα1 : HasType.{u} (.decl (.var 0) :: .decl .setType :: Γ) (.var 1) .setType := by
    simpa using hasType_weaken_decl hctx2 hα0
  have hprod : HasType.{u} (.decl .setType :: Γ) (.sigma (.var 0) (.var 1)) .setType :=
    hasType_sigma_set hα0 hα1 rfl rfl
  have hctx3 := wfCtx_cons_decl (Or.inl hprod)
  have hα1' : HasType.{u} (.decl (.sigma (.var 0) (.var 1)) :: .decl .setType :: Γ)
      (.var 1) .setType := by
    simpa using hasType_weaken_decl hctx3 hα0
  exact isClass_sigma (Or.inr hS) (Or.inl (hasType_pi hprod hα1')) rfl

private lemma hasType_fst_magma_var {Γ : Ctx} {k : ℕ} (hΓ : WfCtx.{u} Γ)
    (hl : lookupVar Γ k = some magmaClass) :
    HasType.{u} Γ (.fst (.var k)) .setType ∧
    HasType.{u} Γ (.snd (.var k)) (.pi (.sigma (.fst (.var k)) (shift 1 0 (.fst (.var k))))
      (shift 1 0 (.fst (.var k)))) := by
  have hG : HasType.{u} Γ (.var k) magmaClass := hasType_var_of_lookupVar hΓ hl
  have hM := isClass_magma hΓ
  have hstep := (wf_iff_wfStep (.expr Γ magmaClass)).mp hM.2.1
  have hfst : HasType.{u} Γ (.fst (.var k)) .setType := hasType_fst hstep.1 hstep.2 hG
  have hsnd : HasType.{u} Γ (.snd (.var k))
      (subst0 (.fst (.var k)) (.pi (.sigma (.var 0) (.var 1)) (.var 1))) :=
    hasType_snd hstep.1 hstep.2 hG
  have hsub : subst0 (.fst (.var k)) (.pi (.sigma (.var 0) (.var 1)) (.var 1)) =
      .pi (.sigma (.fst (.var k)) (shift 1 0 (.fst (.var k)))) (shift 1 0 (.fst (.var k))) := by
    simp [subst0_eq_psubst]
  rw [hsub] at hsnd
  exact ⟨hfst, hsnd⟩

private lemma hasType_magma_mul {Γ : Ctx} {k : ℕ} {a b : Expr} (hΓ : WfCtx.{u} Γ)
    (hl : lookupVar Γ k = some magmaClass)
    (ha : HasType.{u} Γ a (.fst (.var k))) (hb : HasType.{u} Γ b (.fst (.var k))) :
    HasType.{u} Γ (.app (.snd (.var k)) (.pair a b)) (.fst (.var k)) := by
  obtain ⟨hα, hmul⟩ := hasType_fst_magma_var hΓ hl
  have hctx1 := wfCtx_cons_decl (Or.inl hα)
  have hαs := hasType_weaken_decl hctx1 hα
  have hprod := hasType_sigma_set hα hαs rfl rfl
  have hctx2 := wfCtx_cons_decl (Or.inl hprod)
  have hαs2 := hasType_weaken_decl hctx2 hα
  have hpair : HasType.{u} Γ (.pair a b) (.sigma (.fst (.var k)) (shift 1 0 (.fst (.var k)))) :=
    hasType_pair (Or.inl hα) (Or.inl hαs) ha (by simpa [subst0_shift_one] using hb)
  have happ := hasType_app hprod hαs2 hmul hpair
  simpa [subst0_shift_one] using happ

/-- `groupClass` is a well-formed class in every well-formed context `Γ`. -/
theorem isClass_group {Γ : Ctx} (hΓ : WfCtx.{u} Γ) : IsClass.{u} Γ groupClass := by
  have hM := isClass_magma hΓ
  have hG0 := wfCtx_cons_decl (Or.inr hM)
  have hl0 : lookupVar (.decl magmaClass :: Γ) 0 = some magmaClass := by
    simp [magmaClass]
  have hα0 := (hasType_fst_magma_var hG0 hl0).1
  have hG1 := wfCtx_cons_decl (Or.inl hα0)
  have hl1 : lookupVar (.decl (.fst (.var 0)) :: .decl magmaClass :: Γ) 1 = some magmaClass := by
    simp [magmaClass]
  have hα1 := (hasType_fst_magma_var hG1 hl1).1
  have hG2 := wfCtx_cons_decl (Or.inl hα1)
  have hl2 : lookupVar (.decl (.fst (.var 1)) :: .decl (.fst (.var 0)) :: .decl magmaClass :: Γ) 2 =
      some magmaClass := by
    simp [magmaClass]
  have hα2 := (hasType_fst_magma_var hG2 hl2).1
  have hG3 := wfCtx_cons_decl (Or.inl hα2)
  have hl3 : lookupVar (.decl (.fst (.var 2)) :: .decl (.fst (.var 1)) ::
      .decl (.fst (.var 0)) :: .decl magmaClass :: Γ) 3 = some magmaClass := by
    simp [magmaClass]
  have hα3 := (hasType_fst_magma_var hG3 hl3).1
  have hx3 : HasType.{u} _ (.var 2) (.fst (.var 3)) :=
    hasType_var_of_lookupVar hG3 (by simp)
  have hy3 : HasType.{u} _ (.var 1) (.fst (.var 3)) :=
    hasType_var_of_lookupVar hG3 (by simp)
  have hz3 : HasType.{u} _ (.var 0) (.fst (.var 3)) :=
    hasType_var_of_lookupVar hG3 (by simp)
  have hassoc : HasType.{u} (.decl magmaClass :: Γ)
      (.forallE (.fst (.var 0)) (.forallE (.fst (.var 1)) (.forallE (.fst (.var 2))
        (.eq (.app (.snd (.var 3))
               (.pair (.app (.snd (.var 3)) (.pair (.var 2) (.var 1))) (.var 0)))
             (.app (.snd (.var 3))
               (.pair (.var 2) (.app (.snd (.var 3)) (.pair (.var 1) (.var 0)))))))))
      .boolType :=
    hasType_forallE (Or.inl hα0) (hasType_forallE (Or.inl hα1) (hasType_forallE (Or.inl hα2)
      (hasType_eq hα3
        (hasType_magma_mul hG3 hl3 (hasType_magma_mul hG3 hl3 hx3 hy3) hz3)
        (hasType_magma_mul hG3 hl3 hx3 (hasType_magma_mul hG3 hl3 hy3 hz3)))))
  have he2 : HasType.{u} _ (.var 1) (.fst (.var 2)) :=
    hasType_var_of_lookupVar hG2 (by simp)
  have hx2 : HasType.{u} _ (.var 0) (.fst (.var 2)) :=
    hasType_var_of_lookupVar hG2 (by simp)
  have hid : HasType.{u} (.decl (.fst (.var 0)) :: .decl magmaClass :: Γ)
      (.forallE (.fst (.var 1))
        (.andE (.eq (.app (.snd (.var 2)) (.pair (.var 1) (.var 0))) (.var 0))
               (.eq (.app (.snd (.var 2)) (.pair (.var 0) (.var 1))) (.var 0)))) .boolType :=
    hasType_forallE (Or.inl hα1)
      (hasType_andE
        (hasType_eq hα2 (hasType_magma_mul hG2 hl2 he2 hx2) hx2)
        (hasType_eq hα2 (hasType_magma_mul hG2 hl2 hx2 he2) hx2))
  have hinv : HasType.{u} (.decl (.fst (.var 0)) :: .decl magmaClass :: Γ)
      (.forallE (.fst (.var 1)) (.existsE (.fst (.var 2))
        (.andE (.eq (.app (.snd (.var 3)) (.pair (.var 1) (.var 0))) (.var 2))
               (.eq (.app (.snd (.var 3)) (.pair (.var 0) (.var 1))) (.var 2))))) .boolType :=
    hasType_forallE (Or.inl hα1) (hasType_existsE (Or.inl hα2)
      (hasType_andE
        (hasType_eq hα3 (hasType_magma_mul hG3 hl3 hy3 hz3) hx3)
        (hasType_eq hα3 (hasType_magma_mul hG3 hl3 hz3 hy3) hx3)))
  exact isClass_sub hM (hasType_andE hassoc (hasType_existsE (Or.inl hα0) (hasType_andE hid hinv)))

/-- Concrete non-degenerate 2-element group `ℤ/2ℤ` encoded on `semBoolSet` in `ZFSet.{u}`
witnessing that `groupClass` is inhabited by a non-trivial group (size 2). -/
noncomputable def z2GroupVal : ZFSet.{u} := by
  classical
  exact valPair (valSet semBoolSet.{u})
    (mkFunVal (semSigmaSet semBoolSet.{u} (fun _ ↦ semBoolSet.{u}))
      fun p ↦ valBool (xor (decide (fstVal p = valBool true))
                           (decide (sndVal p = valBool true))))

/-- `z2GroupVal` belongs to `eval ρ groupClass` for every environment `ρ`. -/
theorem z2GroupVal_mem_groupClass (ρ : Env.{u}) :
    bttMem z2GroupVal.{u} (eval ρ groupClass) := by
  have hmul_app : ∀ b₁ b₂ : Bool,
      appVal (sndVal z2GroupVal.{u}) (valPair (valBool b₁) (valBool b₂)) = valBool (xor b₁ b₂) := by
    intro b₁ b₂
    have hp : valPair (valBool b₁) (valBool b₂) ∈
        semSigmaSet semBoolSet.{u} (fun _ ↦ semBoolSet.{u}) :=
      mem_semSigmaSet.mpr ⟨valBool b₁, valBool_mem_semBoolSet b₁,
        valBool b₂, valBool_mem_semBoolSet b₂, rfl⟩
    unfold z2GroupVal
    rw [sndVal_valPair, appVal_mkFunVal hp, fstVal_valPair, sndVal_valPair]
    cases b₁ <;> cases b₂ <;> simp [valBool_inj]
  have hmag : bttMem z2GroupVal.{u} (eval ρ magmaClass) := by
    rw [magmaClass, eval_sigma, bttMem_semSigma]
    refine ⟨valSet semBoolSet.{u}, sndVal z2GroupVal.{u}, by simp [z2GroupVal],
      by rw [eval_setType, bttMem_semSett]; exact ⟨semBoolSet.{u}, rfl⟩, ?_⟩
    rw [eval_pi, bttMem_valSet]
    have hs1 : unSetVal (evalElem (Env.cons (valSet semBoolSet.{u}) ρ) (.sigma (.var 0) (.var 1))) =
        semSigmaSet semBoolSet.{u} (fun _ ↦ semBoolSet.{u}) := by
      have hset := semSigma_valSet (s := semBoolSet.{u}) (t := fun _ ↦ semBoolSet.{u})
      simp only [evalElem_eq_toElem, eval_sigma, eval_var, Env.cons_zero, Env.cons_succ]
      rw [hset]; simp
    rw [hs1]
    simp only [z2GroupVal, sndVal_valPair]
    refine mkFunVal_mem_semPiSet.mpr fun p _ ↦ ?_
    simp only [evalElem_eq_toElem, eval_var, Env.cons_succ, Env.cons_zero, SemVal.toElem_elem,
      unSetVal_valSet]
    exact valBool_mem_semBoolSet _
  rw [groupClass, eval_sub, bttMem_semSub]
  refine ⟨hmag, ?_⟩
  have hfstZ : fstVal z2GroupVal.{u} = valSet semBoolSet.{u} := by
    unfold z2GroupVal; exact fstVal_valPair _ _
  dsimp only [groupAxioms]
  simp only [evalElem_eq_toElem, eval_andE, SemVal.elem.injEq, valProp_eq_true, eval_forallE,
    eval_existsE, eval_eq, eval_app, eval_pair, eval_fst, eval_snd, eval_var, Env.cons_zero,
      Env.cons_succ, SemVal.toElem_elem, hfstZ, bttMem_valSet]
  constructor
  · intro x hx y hy z hz
    obtain ⟨bx, rfl⟩ := (mem_semBoolSet x).mp hx
    obtain ⟨by_, rfl⟩ := (mem_semBoolSet y).mp hy
    obtain ⟨bz, rfl⟩ := (mem_semBoolSet z).mp hz
    rw [hmul_app bx by_, hmul_app (xor bx by_) bz, hmul_app by_ bz, hmul_app bx (xor by_ bz)]
    cases bx <;> cases by_ <;> cases bz <;> rfl
  · refine ⟨valBool false, valBool_mem_semBoolSet false, ?_, ?_⟩
    · intro x hx
      obtain ⟨bx, rfl⟩ := (mem_semBoolSet x).mp hx
      rw [hmul_app false bx, hmul_app bx false]; cases bx <;> simp
    · intro x hx
      obtain ⟨bx, rfl⟩ := (mem_semBoolSet x).mp hx
      exact ⟨valBool bx, valBool_mem_semBoolSet bx, by rw [hmul_app bx bx]; cases bx <;> simp⟩

end GroupAndMagma

section PointsAndExtensions

/-- `α:Set; x:α ⊨ x:Point` (`main.tex:744`). -/
theorem isPoint_sort_var :
    IsPoint.{u} [.decl (.var 0), .decl .setType] (.var 0) := by
  have hS := isClass_setType wfCtx_nil.{u}
  have hα : HasType.{u} [.decl .setType] (.var 0) .setType := by
    simpa using hasType_var_zero (Or.inr hS)
  exact isPoint_of_setShape_sortPath hα rfl
    (isSortPath_decl_zero (σ := .setType) (τ := .setType) (p := []) rfl rfl)

/-- `G:Group; x:π₁(G) ⊨ x:Point` (`main.tex:751`). -/
theorem isPoint_group_elem :
    IsPoint.{u} [.decl (.fst (.var 0)), .decl groupClass] (.var 0) := by
  have hG := isClass_group wfCtx_nil.{u}
  have hctx := wfCtx_cons_decl (Or.inr hG)
  have hp : IsSortPath [.decl groupClass] 0 [false] :=
    isSortPath_decl_zero (σ := groupClass) (p := [false]) (τ := .setType) rfl rfl
  have hfst : HasType.{u} [.decl groupClass] (.fst (.var 0)) .setType :=
    hasType_applyProjPath_of_isSortPath hctx hp
  exact isPoint_of_setShape_sortPath hfst rfl hp

/-- No value in a class-shaped expression is `valBool b`. -/
private lemma not_valBool_mem_class :
    ∀ {σ : Expr} {ρ : Env.{u}} {b : Bool},
    isClassShape σ = true → ¬ bttMem (valBool b) (eval ρ σ)
  | .setType, ρ, b, _, hm => by
      rw [eval_setType, bttMem_semSett] at hm
      obtain ⟨S, hS⟩ := hm; exact valBool_ne_valSet b S hS
  | .sub τ _, ρ, b, hc, hm => by
      rw [eval_sub, bttMem_semSub] at hm
      exact not_valBool_mem_class (σ := τ) hc hm.1
  | .sigma τ γ, ρ, b, _, hm => by
      rw [eval_sigma, bttMem_semSigma] at hm
      obtain ⟨x, y, heq, _, _⟩ := hm; exact valBool_ne_valPair b x y heq
  | .var _, _, _, hc, _ | .boolType, _, _, hc, _ | .boolLit _, _, _, hc, _
  | .pair _ _, _, _, hc, _ | .fst _, _, _, hc, _ | .snd _, _, _, hc, _
  | .pi _ _, _, _, hc, _ | .lam _ _, _, _, hc, _ | .app _ _, _, _, hc, _
  | .eq _ _, _, _, hc, _ | .isoEq _ _ _, _, _, hc, _ | .forallE _ _, _, _, hc, _
  | .existsE _ _, _, _, hc, _ | .notE _, _, _, hc, _ | .orE _ _, _, _, hc, _
  | .andE _ _, _, _, hc, _ | .impE _ _, _, _, hc, _ | .iffE _ _, _, _, hc, _
  | .theE _ _, _, _, hc, _ => by cases hc

/-- Every point in a consistent context has a well-formed set type whose `SetShape` is a sort
path. -/
private lemma exists_sortPath_set_of_isPoint {Γ : Ctx} {e : Expr}
    (hp : IsPoint.{u} Γ e) (hSat : ∃ ρ : Env.{u}, Sat Γ ρ) :
    ∃ s i p, HasType.{u} Γ s .setType ∧ HasType.{u} Γ e s ∧
      projHead s = applyProjPath p (.var i) ∧ IsSortPath Γ i p := by
  have hType : ∃ σ, IsType.{u} Γ σ ∧ HasType.{u} Γ e σ := by
    have hstep := (wf_iff_wfStep (.expr Γ e)).mp hp.2.1
    cases e with
    | var i =>
      obtain ⟨σ, hl⟩ := Option.isSome_iff_exists.mp hstep.2
      exact ⟨σ, isType_of_lookupVar hp.1 hl, hasType_var_of_lookupVar hp.1 hl⟩
    | fst r =>
      obtain ⟨σ, τ, hσ, hτ, hr⟩ := hstep
      exact ⟨σ, hσ, hasType_fst hσ hτ hr⟩
    | snd r =>
      obtain ⟨σ, τ, hσ, hτ, hr⟩ := hstep
      exact ⟨subst0 (.fst r) τ, isType_subst0 hσ (hasType_fst hσ hτ hr) hτ, hasType_snd hσ hτ hr⟩
    | app f a =>
      obtain ⟨s, u, hs, hu, hf, ha⟩ := hstep
      exact ⟨subst0 a u, Or.inl (hasType_subst0 (Or.inl hs) ha hu), hasType_app hs hu hf ha⟩
    | theE s φ =>
      obtain ⟨hs, hφ, huniq⟩ := hstep
      exact ⟨s, Or.inl hs, hasType_theE hs hφ huniq⟩
    | setType =>
      obtain ⟨ρ, _, hval⟩ := hp.2.2 (valBool true) hSat
      have hcls := semSett_isCls.{u}
      cases hs : semSett.{u} with
      | elem _ => rw [hs] at hcls; simp at hcls
      | cls _ =>
        simp only [evalElem_eq_toElem, eval_setType, hs, SemVal.toElem_cls] at hval
        exact False.elim (valBool_ne_empty true hval.symm)
    | boolType =>
      obtain ⟨ρ, _, hval⟩ := hp.2.2 (valBool true) hSat
      have hms := (bttMem_semSett _).mp semBool_mem_semSett.{u}
      obtain ⟨S, hS⟩ := hms
      rw [evalElem_eq_toElem, eval_boolType, hS] at hval
      exact False.elim (valBool_ne_valSet true S hval.symm)
    | boolLit b =>
      obtain ⟨ρ, _, hval⟩ := hp.2.2 (valSet ∅) hSat
      simp only [evalElem_eq_toElem, eval_boolLit, SemVal.toElem_elem] at hval
      exact False.elim (valBool_ne_valSet b ∅ hval)
    | sigma τ γ =>
      obtain ⟨ρ, hρ, hval⟩ := hp.2.2 (valBool true) hSat
      by_cases hc : (isClassShape τ || isClassShape γ) = true
      · have his := eval_isCls_eq_isClassShape (.sigma τ γ) ρ
        rw [isClassShape_sigma, hc] at his
        cases hv : eval ρ (.sigma τ γ) with
        | elem _ => rw [hv] at his; simp at his
        | cls _ =>
          simp only [evalElem_eq_toElem, hv, SemVal.toElem_cls] at hval
          exact False.elim (valBool_ne_empty true hval.symm)
      · have hnc1 : isClassShape τ = false := by cases h1 : isClassShape τ <;> simp_all
        have hnc2 : isClassShape γ = false := by cases h2 : isClassShape γ <;> simp_all
        have hs1 : HasType.{u} Γ τ .setType :=
          hstep.1.elim id fun h ↦ absurd h.2.2 (by rw [hnc1]; decide)
        have hs2 : HasType.{u} (.decl τ :: Γ) γ .setType :=
          hstep.2.elim id fun h ↦ absurd h.2.2 (by rw [hnc2]; decide)
        have hmem := (hasType_sigma_set hs1 hs2 hnc1 hnc2).2.2.2 ρ hρ
        rw [hval, eval_setType, bttMem_semSett] at hmem
        obtain ⟨S, hS⟩ := hmem; exact False.elim (valBool_ne_valSet true S hS)
    | pair a b =>
      obtain ⟨ρ, _, hval⟩ := hp.2.2 (valBool true) hSat
      simp only [evalElem_eq_toElem, eval_pair, SemVal.toElem_elem] at hval
      exact False.elim (valBool_ne_valPair true _ _ hval.symm)
    | pi v w =>
      obtain ⟨ρ, _, hval⟩ := hp.2.2 (valBool true) hSat
      simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem] at hval
      exact False.elim (valBool_ne_valSet true _ hval.symm)
    | lam s body =>
      obtain ⟨ρ, _, hval⟩ := hp.2.2 (valBool true) hSat
      simp only [evalElem_eq_toElem, eval_lam, SemVal.toElem_elem] at hval
      have hmem : mkFunVal (unSetVal (eval ρ s).toElem)
            (fun a ↦ (eval (Env.cons a ρ) body).toElem) ∈
          semPiSet (unSetVal (eval ρ s).toElem)
            (fun a ↦ {(eval (Env.cons a ρ) body).toElem}) :=
        mkFunVal_mem_semPiSet.mpr fun a _ ↦ ZFSet.mem_singleton.mpr rfl
      obtain ⟨g, hg, _⟩ := mem_semPiSet.mp hmem
      exact False.elim (valBool_ne_valFun true g (hval.symm.trans hg))
    | sub τ φ =>
      obtain ⟨ρ, hρ, hval⟩ := hp.2.2 (valBool true) hSat
      by_cases hc : isClassShape τ = true
      · have his := eval_isCls_eq_isClassShape (.sub τ φ) ρ
        rw [isClassShape_sub, hc] at his
        cases hv : eval ρ (.sub τ φ) with
        | elem _ => rw [hv] at his; simp at his
        | cls _ =>
          simp only [evalElem_eq_toElem, hv, SemVal.toElem_cls] at hval
          exact False.elim (valBool_ne_empty true hval.symm)
      · have hnc : isClassShape τ = false := Bool.eq_false_iff.mpr hc
        have hτ : HasType.{u} Γ τ .setType := hstep.1.elim id fun h ↦ absurd h.2.2 hc
        have hmem := (hasType_sub_set hτ hstep.2 hnc).2.2.2 ρ hρ
        rw [hval, eval_setType, bttMem_semSett] at hmem
        obtain ⟨S, hS⟩ := hmem; exact False.elim (valBool_ne_valSet true S hS)
    | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _ | notE _ | orE _ _
    | andE _ _ | impE _ _ | iffE _ _ =>
      obtain ⟨ρ, _, hval⟩ := hp.2.2 (valSet ∅) hSat
      simp only [evalElem_eq_toElem, eval_eq, eval_isoEq, eval_forallE, eval_existsE, eval_notE,
        eval_orE, eval_andE, eval_impE, eval_iffE, SemVal.toElem_elem] at hval
      have hmb : valSet ∅ ∈ semBoolSet.{u} := hval ▸ valProp_mem_semBoolSet _
      obtain ⟨b, hb⟩ := (mem_semBoolSet _).mp hmb
      exact False.elim (valBool_ne_valSet b ∅ hb.symm)
  obtain ⟨σ, hσ, heσ⟩ := hType
  rcases hσ with hs | hcls
  · have gs := hasType_setType_goodSet hs
    have sh := hasType_setType_setShape hs
    cases sh with
    | @sortPath _ _ i p hph hsp => exact ⟨σ, i, p, hs, heσ, hph, hsp⟩
    | boolType hph =>
      obtain ⟨ρ, hρ, hval⟩ := hp.2.2 (valSet ∅) hSat
      have hm := hph ▸ mem_unSetVal_projHead ρ σ
        ((bttMem_iff_mem_unSetVal (gs.isSet ρ hρ) _).mp (heσ.2.2.2 ρ hρ))
      rw [hval] at hm
      have hmb := (bttMem_iff_mem_unSetVal ((goodSet_boolType Γ).isSet ρ hρ) _).mpr hm
      rw [eval_boolType, bttMem_semBool] at hmb
      obtain ⟨b, hb⟩ := hmb; exact False.elim (valBool_ne_valSet b ∅ hb.symm)
    | sigma hph hnv hnw gv gw _ _ _ _ =>
      obtain ⟨ρ, hρ, hval⟩ := hp.2.2 (valBool true) hSat
      have hm := hph ▸ mem_unSetVal_projHead ρ σ
        ((bttMem_iff_mem_unSetVal (gs.isSet ρ hρ) _).mp (heσ.2.2.2 ρ hρ))
      rw [hval] at hm
      have hmb := (bttMem_iff_mem_unSetVal
        ((goodSet_sigma gv gw hnv hnw).isSet ρ hρ) _).mpr hm
      rw [eval_sigma, bttMem_semSigma] at hmb
      obtain ⟨x, y, hxy, _, _⟩ := hmb; exact False.elim (valBool_ne_valPair true x y hxy)
    | pi hph _ _ _ _ _ _ _ =>
      obtain ⟨ρ, hρ, hval⟩ := hp.2.2 (valBool true) hSat
      have hm := hph ▸ mem_unSetVal_projHead ρ σ
        ((bttMem_iff_mem_unSetVal (gs.isSet ρ hρ) _).mp (heσ.2.2.2 ρ hρ))
      rw [hval] at hm
      simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at hm
      obtain ⟨g, hg, _⟩ := mem_semPiSet.mp hm
      exact False.elim (valBool_ne_valFun true g hg)
    | emptyCtx hEmpty =>
      obtain ⟨ρ, hρ⟩ := hSat; exact False.elim (hEmpty ρ hρ)
  · obtain ⟨ρ, hρ, hval⟩ := hp.2.2 (valBool true) hSat
    have hm := heσ.2.2.2 ρ hρ
    rw [hval] at hm
    exact False.elim (not_valBool_mem_class hcls.2.2 hm)

private lemma projHead_shift_zero : ∀ (d : ℕ) (e : Expr),
    projHead (shift d 0 e) = shift d 0 (projHead e)
  | 0, e => by simp [shift_zero]
  | d + 1, e => by
      rw [show d + 1 = 1 + d by omega, ← shift_add_zero, projHead_shift_one,
        projHead_shift_zero d e, shift_add_zero]

/-- **Point Preservation under Well-Formed Context Extensions (`main.tex:745-748`)**:
If `Γ ⊨ e : Point` and `Δ ++ Γ` is any well-formed context extension, then `Γ; Δ ⊨ e : Point`. -/
theorem isPoint_weaken_append {Δ Γ : Ctx} {e : Expr}
    (hp : IsPoint.{u} Γ e) (hctx : WfCtx.{u} (Δ ++ Γ)) :
    IsPoint.{u} (Δ ++ Γ) (shift (numVars Δ) 0 e) := by
  refine ⟨hctx, wfExpr_weaken_append hctx hp.2.1, fun v ⟨ρ₀, hρ₀⟩ ↦ ?_⟩
  have hSatΓ : ∃ ρ : Env.{u}, Sat Γ ρ := ⟨fun j ↦ ρ₀ (numVars Δ + j), sat_append_right hρ₀⟩
  obtain ⟨s, i, p, hs, hes, hph, hsp⟩ := exists_sortPath_set_of_isPoint hp hSatΓ
  have hs' : HasType.{u} (Δ ++ Γ) (shift (numVars Δ) 0 s) .setType := by
    simpa using hasType_weaken_append hctx hs
  have hes' : HasType.{u} (Δ ++ Γ) (shift (numVars Δ) 0 e) (shift (numVars Δ) 0 s) :=
    hasType_weaken_append hctx hes
  have hsp' : IsSortPath (Δ ++ Γ) (numVars Δ + i) p := isSortPath_weaken_append hsp
  have hph' : projHead (shift (numVars Δ) 0 s) = applyProjPath p (.var (numVars Δ + i)) := by
    rw [projHead_shift_zero, hph, shift_applyProjPath]; simp [Nat.add_comm]
  have hP := wfCtx_ctxParam hctx
  have gs' := hasType_setType_goodSet hs'
  have ha : bttMem (evalElem ρ₀ (shift (numVars Δ) 0 e)) (eval ρ₀ (shift (numVars Δ) 0 s)) :=
    hes'.2.2.2 ρ₀ hρ₀
  have hau : evalElem ρ₀ (shift (numVars Δ) 0 e) ∈
      unSetVal (evalElem ρ₀ (applyProjPath p (.var (numVars Δ + i)))) :=
    hph' ▸ mem_unSetVal_projHead ρ₀ (shift (numVars Δ) 0 s)
      ((bttMem_iff_mem_unSetVal (gs'.isSet ρ₀ hρ₀) _).mp ha)
  obtain ⟨θ, hθ, he1, hswap⟩ := ctxParam_exists_single_swap hP hρ₀ hsp' hau v
  have htr : evalElem θ.env₂ (shift (numVars Δ) 0 e) = v := by
    rw [parametricity_set_elem hs' hes' hθ, he1,
      evalTransport_eq_of_projHead_eq θ (hph'.trans (projHead_applyProjPath_var p _).symm)]
    exact hswap
  exact ⟨θ.env₂, (ctxIso_sat hθ).2, htr⟩

end PointsAndExtensions

section SequentExamples

/-- `α:Set; x:α; y:α ⊨ (x = y) : Bool` (`main.tex:493`). -/
theorem sequent_eq_same_sort :
    HasType.{u} [.decl (.var 1), .decl (.var 0), .decl .setType]
      (.eq (.var 1) (.var 0)) .boolType := by
  have hα0 : HasType.{u} [.decl .setType] (.var 0) .setType := by
    simpa using hasType_var_zero (Or.inr (isClass_setType wfCtx_nil.{u}))
  have h1 := wfCtx_cons_decl (Or.inl hα0)
  have hα1 : HasType.{u} [.decl (.var 0), .decl .setType] (.var 1) .setType := by
    simpa using hasType_weaken_decl h1 hα0
  have h2 := wfCtx_cons_decl (Or.inl hα1)
  have hα2 : HasType.{u} [.decl (.var 1), .decl (.var 0), .decl .setType] (.var 2) .setType := by
    simpa using hasType_weaken_decl h2 hα1
  exact hasType_eq hα2 (hasType_var_of_lookupVar h2 (by simp))
    (hasType_var_of_lookupVar h2 (by simp))

/-- `α₁:Set; α₂:Set; x:α₁; y:α₂ ⊭ (x = y) : Bool` (`main.tex:495`). -/
theorem not_sequent_eq_diff_sorts :
    ¬ HasType.{u} [.decl (.var 1), .decl (.var 1), .decl .setType, .decl .setType]
      (.eq (.var 1) (.var 0)) .boolType := by
  intro heq
  obtain ⟨s, hs, hx, hy⟩ := (wf_iff_wfStep _).mp heq.2.1
  have gs := hasType_setType_goodSet hs
  have sh := hasType_setType_setShape hs
  let ρ_same : Env.{u} := Env.cons (valBool true) (Env.cons (valBool true)
    (Env.cons (valSet {valBool true}) (Env.cons (valSet {valBool true}) (fun _ ↦ ∅))))
  have hnil : ∀ ρ : Env.{u}, Sat [] ρ := fun _ ↦ trivial
  have hsat_same : Sat [.decl (.var 1), .decl (.var 1), .decl .setType, .decl .setType] ρ_same := by
    simp [hnil, sat_cons_decl, ρ_same, eval_var, eval_setType, bttMem_semSett, bttMem_valSet]
  let ρ_diff : Env.{u} := Env.cons (valSet ∅) (Env.cons (valBool true)
    (Env.cons (valSet {valSet ∅}) (Env.cons (valSet {valBool true}) (fun _ ↦ ∅))))
  have hsat_diff : Sat [.decl (.var 1), .decl (.var 1), .decl .setType, .decl .setType] ρ_diff := by
    simp [hnil, sat_cons_decl, ρ_diff, eval_var, eval_setType, bttMem_semSett, bttMem_valSet]
  cases sh with
  | boolType hph =>
    have hm := hph ▸ mem_unSetVal_projHead ρ_diff s
      ((bttMem_iff_mem_unSetVal (gs.isSet ρ_diff hsat_diff) _).mp (hy.2.2.2 ρ_diff hsat_diff))
    have hmb := (bttMem_iff_mem_unSetVal ((goodSet_boolType _).isSet ρ_diff hsat_diff) _).mpr hm
    rw [eval_boolType, bttMem_semBool] at hmb
    obtain ⟨b, hb⟩ := hmb
    simp only [evalElem_eq_toElem, eval_var, ρ_diff, Env.cons_zero, SemVal.toElem_elem] at hb
    exact valBool_ne_valSet b ∅ hb.symm
  | @sortPath _ _ i p hph hp =>
    obtain ⟨σ, τ, hl, hw, hst⟩ := hp
    have hi : (i = 2 ∧ p = []) ∨ (i = 3 ∧ p = []) := by
      rcases i with _ | _ | _ | _ | i
      · have hσ : .var 2 = σ := by simpa using hl
        subst hσ
        cases p with
        | nil =>
          have hτ : .var 2 = τ := by simpa using hw
          subst hτ; cases hst
        | cons d p => cases d <;> cases hw
      · have hσ : .var 3 = σ := by simpa using hl
        subst hσ
        cases p with
        | nil =>
          have hτ : .var 3 = τ := by simpa using hw
          subst hτ; cases hst
        | cons d p => cases d <;> cases hw
      · have hσ : .setType = σ := by simpa using hl
        subst hσ
        cases p with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons d p => cases d <;> cases hw
      · have hσ : .setType = σ := by simpa using hl
        subst hσ
        cases p with
        | nil => exact Or.inr ⟨rfl, rfl⟩
        | cons d p => cases d <;> cases hw
      · simp at hl
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hm := hph ▸ mem_unSetVal_projHead ρ_diff s
        ((bttMem_iff_mem_unSetVal (gs.isSet ρ_diff hsat_diff) _).mp (hx.2.2.2 ρ_diff hsat_diff))
      simp [ρ_diff, Env.cons_zero, Env.cons_succ, unSetVal_valSet, ZFSet.mem_singleton] at hm
    · have hm := hph ▸ mem_unSetVal_projHead ρ_diff s
        ((bttMem_iff_mem_unSetVal (gs.isSet ρ_diff hsat_diff) _).mp (hy.2.2.2 ρ_diff hsat_diff))
      have hm' : valSet ∅ = valBool true := by
        simpa [ρ_diff, Env.cons_zero, Env.cons_succ, unSetVal_valSet, ZFSet.mem_singleton] using hm
      exact valBool_ne_valSet true ∅ hm'.symm
  | sigma hph hnv hnw gv gw _ _ _ _ =>
    have hm := hph ▸ mem_unSetVal_projHead ρ_same s
      ((bttMem_iff_mem_unSetVal (gs.isSet ρ_same hsat_same) _).mp (hx.2.2.2 ρ_same hsat_same))
    have hmb := (bttMem_iff_mem_unSetVal
      ((goodSet_sigma gv gw hnv hnw).isSet ρ_same hsat_same) _).mpr hm
    rw [eval_sigma, bttMem_semSigma] at hmb
    obtain ⟨a, b, hab, _, _⟩ := hmb
    simp only [evalElem_eq_toElem, eval_var, ρ_same, Env.cons_zero, Env.cons_succ,
      SemVal.toElem_elem] at hab
    exact valBool_ne_valPair true a b hab
  | pi hph _ _ _ _ _ _ _ =>
    have hm := hph ▸ mem_unSetVal_projHead ρ_same s
      ((bttMem_iff_mem_unSetVal (gs.isSet ρ_same hsat_same) _).mp (hx.2.2.2 ρ_same hsat_same))
    simp only [evalElem_eq_toElem, eval_pi, eval_var, ρ_same, Env.cons_zero, Env.cons_succ,
      SemVal.toElem_elem, unSetVal_valSet] at hm
    obtain ⟨g, hg, _⟩ := mem_semPiSet.mp hm
    exact valBool_ne_valFun true g hg
  | emptyCtx hEmpty => exact hEmpty ρ_same hsat_same

/-- `α:Set; f:(α→α); g:(α→α) ⊨ (f = g) : Bool` (`main.tex:497`). -/
theorem sequent_eq_endo :
    let arr := Expr.pi (.var 0) (.var 1)
    HasType.{u} [.decl (shift 1 0 arr), .decl arr, .decl .setType]
      (.eq (.var 1) (.var 0)) .boolType := by
  intro arr
  have hS := isClass_setType wfCtx_nil.{u}
  have hα0 : HasType.{u} [.decl .setType] (.var 0) .setType := by
    simpa using hasType_var_zero (Or.inr hS)
  have hα1 : HasType.{u} [.decl (.var 0), .decl .setType] (.var 1) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hα0)) hα0
  have harr0 : HasType.{u} [.decl .setType] arr .setType := hasType_pi hα0 hα1
  have hctx1 := wfCtx_cons_decl (Or.inl harr0)
  have harr1 := hasType_weaken_decl hctx1 harr0
  have hctx2 := wfCtx_cons_decl (Or.inl harr1)
  have harr2 : HasType.{u} [.decl (shift 1 0 arr), .decl arr, .decl .setType]
      (shift 1 0 (shift 1 0 arr)) .setType := by
    simpa using hasType_weaken_decl hctx2 harr1
  exact hasType_eq harr2 (hasType_var_of_lookupVar hctx2 (by simp))
    (hasType_var_of_lookupVar hctx2 (by simp))

/-- `α₁:Set; α₂:Set; f:(α₁→α₂); g:(α₁→α₂) ⊨ (f = g) : Bool` (`main.tex:499`). -/
theorem sequent_eq_fun :
    let arr := Expr.pi (.var 1) (.var 1)
    HasType.{u} [.decl (shift 1 0 arr), .decl arr, .decl .setType, .decl .setType]
      (.eq (.var 1) (.var 0)) .boolType := by
  intro arr
  have hS0 := isClass_setType wfCtx_nil.{u}
  have hctx0 := wfCtx_cons_decl (Or.inr hS0)
  have hctx1 := wfCtx_cons_decl (Or.inr (isClass_setType hctx0))
  have hα1 : HasType.{u} [.decl .setType, .decl .setType] (.var 1) .setType :=
    hasType_var_of_lookupVar hctx1 (by simp)
  have hα2 : HasType.{u} [.decl .setType, .decl .setType] (.var 0) .setType :=
    hasType_var_of_lookupVar hctx1 (by simp)
  have hα2' : HasType.{u} [.decl (.var 1), .decl .setType, .decl .setType] (.var 1) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hα1)) hα2
  have harr0 : HasType.{u} [.decl .setType, .decl .setType] arr .setType := hasType_pi hα1 hα2'
  have hctx2 := wfCtx_cons_decl (Or.inl harr0)
  have harr1 := hasType_weaken_decl hctx2 harr0
  have hctx3 := wfCtx_cons_decl (Or.inl harr1)
  have harr2 : HasType.{u} [.decl (shift 1 0 arr), .decl arr, .decl .setType, .decl .setType]
      (shift 1 0 (shift 1 0 arr)) .setType := by
    simpa using hasType_weaken_decl hctx3 harr1
  exact hasType_eq harr2 (hasType_var_of_lookupVar hctx3 (by simp))
    (hasType_var_of_lookupVar hctx3 (by simp))

/-- Every member of a `SetShape` + `GoodSet` expression in a `FreshEnv` contains no `valSet`
anywhere in its pair tree (`main.tex:849-853`). -/
theorem noValSet_of_setShape_freshEnv {Γ : Ctx} {s : Expr}
    (sh : SetShape.{u} Γ s) (gs : GoodSet.{u} Γ s)
    {ρ : Env.{u}} {B : ZFSet.{u}} (hfr : FreshEnv Γ B ρ)
    {y : ZFSet.{u}} (hy : bttMem y (eval ρ s)) : NoValSet y := by
  induction sh generalizing ρ y with
  | boolType hph =>
    have hmb := (bttMem_iff_mem_unSetVal ((goodSet_boolType _).isSet ρ hfr.1) y).mpr
      (hph ▸ mem_unSetVal_projHead ρ _ ((bttMem_iff_mem_unSetVal (gs.isSet ρ hfr.1) y).mp hy))
    rw [eval_boolType, bttMem_semBool] at hmb
    obtain ⟨b, rfl⟩ := hmb; exact noValSet_valBool b
  | sortPath hph hp =>
    have hm := hph ▸ mem_unSetVal_projHead ρ _
      ((bttMem_iff_mem_unSetVal (gs.isSet ρ hfr.1) y).mp hy)
    exact noValSet_of_isFreshVal (hfr.2 _ _ hp y hm)
  | @sigma Γ s v w hph hnv hnw gv gw _ _ _ _ ihv ihw =>
    have hmb := (bttMem_iff_mem_unSetVal ((goodSet_sigma gv gw hnv hnw).isSet ρ hfr.1) y).mpr
      (hph ▸ mem_unSetVal_projHead ρ s ((bttMem_iff_mem_unSetVal (gs.isSet ρ hfr.1) y).mp hy))
    rw [eval_sigma, bttMem_semSigma] at hmb
    obtain ⟨a, b, rfl, ha, hb⟩ := hmb
    have hfr' : FreshEnv (.decl v :: Γ) B (Env.cons a ρ) := by
      refine ⟨sat_cons_decl.mpr ⟨hfr.1, ha⟩, fun i p hp ↦ ?_⟩
      cases i with
      | zero => exact False.elim (not_isSortPath_decl_zero_of_not_isClassShape hnv hp)
      | succ i =>
        have hsp := isSortPath_of_decl_succ hp
        have h2 := hfr.2 i p hsp
        rw [evalElem_applyProjPath] at h2 ⊢
        simpa [Env.cons_succ] using h2
    exact noValSet_valPair (ihv gv hfr ha) (ihw gw hfr' hb)
  | pi hph _ _ _ _ _ _ _ =>
    have hm := hph ▸ mem_unSetVal_projHead ρ _
      ((bttMem_iff_mem_unSetVal (gs.isSet ρ hfr.1) y).mp hy)
    simp only [evalElem_eq_toElem, eval_pi, SemVal.toElem_elem, unSetVal_valSet] at hm
    obtain ⟨g, rfl, _⟩ := mem_semPiSet.mp hm
    exact noValSet_valFun g
  | emptyCtx hE => exact False.elim (hE ρ hfr.1)

/-- No well-formed set expression `s` can contain an element of a class expression in a consistent
context: in particular, `x₁:σ; x₂:σ ⊭ (x₁ = x₂) : Bool` for any inhabited class `σ`. -/
theorem not_sequent_eq_class {σ : Expr} (hσ : IsClass.{u} [] σ)
    (hInh : ∃ v : ZFSet.{u}, bttMem v (eval (fun _ ↦ ∅) σ)) :
    ¬ HasType.{u} [.decl (shift 1 0 σ), .decl σ] (.eq (.var 1) (.var 0)) .boolType := by
  intro heq
  obtain ⟨s, hs, hx, _⟩ := (wf_iff_wfStep _).mp heq.2.1
  obtain ⟨v, hv⟩ := hInh
  let Γ : Ctx := [.decl (shift 1 0 σ), .decl σ]
  let ρ₀ : Env.{u} := Env.cons v (Env.cons v (fun _ ↦ ∅))
  have hsat : Sat Γ ρ₀ := by
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · simpa [sat_cons_decl, sat_cons_assume, ρ₀] using hv
    · rw [eval_shift_one_eq_dropAt]
      have hd : Env.dropAt 0 ρ₀.tail = (fun _ ↦ ∅) := by
        funext i; simp [Env.dropAt_at, ρ₀]
      rw [hd]; simpa [ρ₀] using hv
  have hP := wfCtx_ctxParam hs.1
  have gs := hasType_setType_goodSet hs
  have sh := hasType_setType_setShape hs
  obtain ⟨θ, _, _, hfr⟩ := ctxParam_exists_fresh hP hsat ∅
  have hnv : NoValSet (evalElem θ.env₂ (.var 1)) :=
    noValSet_of_setShape_freshEnv sh gs hfr (hx.2.2.2 θ.env₂ hfr.1)
  have hmem_cls : bttMem (evalElem θ.env₂ (.var 1)) (eval θ.env₂.tail.tail σ) := by
    simpa [Env.tail_at] using hfr.1.1.2
  exact not_bttMem_class_of_noValSet hσ.2.2 θ.env₂.tail.tail hnv hmem_cls

/-- `α₁:Set; α₂:Set ⊭ (α₁ = α₂) : Bool` (`main.tex:503`). -/
theorem not_sequent_eq_sets :
    ¬ HasType.{u} [.decl .setType, .decl .setType] (.eq (.var 1) (.var 0)) .boolType :=
  not_sequent_eq_class (isClass_setType wfCtx_nil.{u})
    ⟨valSet ∅, by rw [eval_setType, bttMem_semSett]; exact ⟨∅, rfl⟩⟩

/-- `G₁:Group; G₂:Group ⊭ (G₁ = G₂) : Bool` (`main.tex:504`). -/
theorem not_sequent_eq_groups :
    ¬ HasType.{u} [.decl (shift 1 0 groupClass), .decl groupClass]
      (.eq (.var 1) (.var 0)) .boolType :=
  not_sequent_eq_class (isClass_group wfCtx_nil.{u})
    ⟨z2GroupVal.{u}, z2GroupVal_mem_groupClass _⟩

/-- `α₁:Set; α₂:Set ⊨ (α₁ =_Set α₂) : Bool` (`main.tex:508`). -/
theorem sequent_isoEq_sets :
    HasType.{u} [.decl .setType, .decl .setType] (.isoEq .setType (.var 1) (.var 0)) .boolType := by
  have h0 := wfCtx_cons_decl (Or.inr (isClass_setType wfCtx_nil.{u}))
  have h1 := wfCtx_cons_decl (Or.inr (isClass_setType h0))
  exact hasType_isoEq (isClass_setType h1)
    (hasType_var_of_lookupVar h1 (by simp))
    (hasType_var_of_lookupVar h1 (by simp))

/-- `G₁:Group; G₂:Group ⊨ (G₁ =_Group G₂) : Bool` (`main.tex:509`). -/
theorem sequent_isoEq_groups :
    HasType.{u} [.decl (shift 1 0 groupClass), .decl groupClass]
      (.isoEq (shift 2 0 groupClass) (.var 1) (.var 0)) .boolType := by
  have hG0 := isClass_group wfCtx_nil.{u}
  have h0 := wfCtx_cons_decl (Or.inr hG0)
  have hG1 := isClass_weaken_decl h0 hG0
  have h1 := wfCtx_cons_decl (Or.inr hG1)
  have hG2 : IsClass.{u} [.decl (shift 1 0 groupClass), .decl groupClass]
      (shift 2 0 groupClass) := by
    simpa [shift_add_zero] using isClass_weaken_decl h1 hG1
  exact hasType_isoEq hG2
    (hasType_var_of_lookupVar h1 (by simp))
    (hasType_var_of_lookupVar h1 (by simp))

/-- `α:Set; x:α ⊨ ⟨α, x⟩ : (Σ_{β:Set} β)` (`main.tex:712`). -/
theorem sequent_pair_sigma :
    HasType.{u} [.decl (.var 0), .decl .setType]
      (.pair (.var 1) (.var 0)) (.sigma .setType (.var 0)) := by
  have hS0 := isClass_setType wfCtx_nil.{u}
  have hα0 : HasType.{u} [.decl .setType] (.var 0) .setType := by
    simpa using hasType_var_zero (Or.inr hS0)
  have hctx := wfCtx_cons_decl (Or.inl hα0)
  have hS := isClass_setType hctx
  have hβ : HasType.{u} (.decl .setType :: [.decl (.var 0), .decl .setType]) (.var 0) .setType := by
    simpa using hasType_var_zero (Or.inr hS)
  exact hasType_pair (Or.inr hS) (Or.inl hβ)
    (hasType_var_of_lookupVar hctx (by simp))
    (by simpa [subst0_eq_psubst] using hasType_var_of_lookupVar hctx (by simp))

/-- `α:Set; x:α ⊨ ⟨α, x⟩ : (Set × α)` (`main.tex:713`). -/
theorem sequent_pair_prod :
    HasType.{u} [.decl (.var 0), .decl .setType]
      (.pair (.var 1) (.var 0)) (.sigma .setType (.var 2)) := by
  have hS0 := isClass_setType wfCtx_nil.{u}
  have hα0 : HasType.{u} [.decl .setType] (.var 0) .setType := by
    simpa using hasType_var_zero (Or.inr hS0)
  have hctx := wfCtx_cons_decl (Or.inl hα0)
  have hS := isClass_setType hctx
  have hα1 : HasType.{u} [.decl (.var 0), .decl .setType] (.var 1) .setType := by
    simpa using hasType_weaken_decl hctx hα0
  have hα2 : HasType.{u} (.decl .setType :: [.decl (.var 0), .decl .setType])
      (.var 2) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inr hS)) hα1
  exact hasType_pair (Or.inr hS) (Or.inl hα2)
    (hasType_var_of_lookupVar hctx (by simp))
    (by simpa [subst0_eq_psubst] using hasType_var_of_lookupVar hctx (by simp))

/-- `α:Set; x:α; n:(Set × α); y:α ⊨ (π₂(n) = y) : Bool` (`main.tex:717`). -/
theorem sequent_snd_prod_eq :
    HasType.{u} [.decl (.var 2), .decl (.sigma .setType (.var 2)), .decl (.var 0), .decl .setType]
      (.eq (.snd (.var 1)) (.var 0)) .boolType := by
  have hS0 := isClass_setType wfCtx_nil.{u}
  have hα0 : HasType.{u} [.decl .setType] (.var 0) .setType := by
    simpa using hasType_var_zero (Or.inr hS0)
  let Γ₁ : Ctx := [.decl (.var 0), .decl .setType]
  have hctx1 : WfCtx.{u} Γ₁ := wfCtx_cons_decl (Or.inl hα0)
  have hα1 : HasType.{u} Γ₁ (.var 1) .setType := by
    simpa using hasType_weaken_decl hctx1 hα0
  have hS1 := isClass_setType hctx1
  have hα1s : HasType.{u} (.decl .setType :: Γ₁) (.var 2) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inr hS1)) hα1
  have hprod : IsClass.{u} Γ₁ (.sigma .setType (.var 2)) :=
    isClass_sigma (Or.inr hS1) (Or.inl hα1s) rfl
  let Γ₂ : Ctx := .decl (.sigma .setType (.var 2)) :: Γ₁
  have hctx2 : WfCtx.{u} Γ₂ := wfCtx_cons_decl (Or.inr hprod)
  have hα2 : HasType.{u} Γ₂ (.var 2) .setType := by
    simpa using hasType_weaken_decl hctx2 hα1
  let Γ₃ : Ctx := .decl (.var 2) :: Γ₂
  have hctx3 : WfCtx.{u} Γ₃ := wfCtx_cons_decl (Or.inl hα2)
  have hα3 : HasType.{u} Γ₃ (.var 3) .setType := by
    simpa using hasType_weaken_decl hctx3 hα2
  have hS3 := isClass_setType hctx3
  have hα3s : HasType.{u} (.decl .setType :: Γ₃) (.var 4) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inr hS3)) hα3
  have hn : HasType.{u} Γ₃ (.var 1) (.sigma .setType (.var 4)) :=
    hasType_var_of_lookupVar hctx3 (by simp [Γ₃, Γ₂])
  have hsnd : HasType.{u} Γ₃ (.snd (.var 1)) (.var 3) := by
    simpa [subst0_eq_psubst] using hasType_snd (Or.inr hS3) (Or.inl hα3s) hn
  exact hasType_eq hα3 hsnd (hasType_var_of_lookupVar hctx3 (by simp))

/-- `α:Set; x:α; n:(Σ_{β:Set} β); y:α ⊭ (π₂(n) = y) : Bool` (`main.tex:718`). -/
theorem not_sequent_snd_sigma_eq :
    ¬ HasType.{u} [.decl (.var 2), .decl (.sigma .setType (.var 0)), .decl (.var 0), .decl .setType]
      (.eq (.snd (.var 1)) (.var 0)) .boolType := by
  intro heq
  obtain ⟨s, hs, h1, h2⟩ := (wf_iff_wfStep _).mp heq.2.1
  have gs := hasType_setType_goodSet hs
  have sh := hasType_setType_setShape hs
  let Γ : Ctx := [.decl (.var 2), .decl (.sigma .setType (.var 0)), .decl (.var 0), .decl .setType]
  let ρ_same : Env.{u} := Env.cons (valBool true)
    (Env.cons (valPair (valSet {valBool true}) (valBool true))
      (Env.cons (valBool true) (Env.cons (valSet {valBool true}) (fun _ ↦ ∅))))
  have hnil : ∀ ρ : Env.{u}, Sat [] ρ := fun _ ↦ trivial
  have hsat_same : Sat Γ ρ_same := by
    simp [hnil, sat_cons_decl, Γ, ρ_same, eval_var, eval_setType, eval_sigma,
      bttMem_semSett, bttMem_semSigma, bttMem_valSet]
  let ρ_diff : Env.{u} := Env.cons (valSet ∅)
    (Env.cons (valPair (valSet {valBool true}) (valBool true))
      (Env.cons (valSet ∅) (Env.cons (valSet {valSet ∅}) (fun _ ↦ ∅))))
  have hsat_diff : Sat Γ ρ_diff := by
    simp [hnil, sat_cons_decl, Γ, ρ_diff, eval_var, eval_setType, eval_sigma,
      bttMem_semSett, bttMem_semSigma, bttMem_valSet]
  cases sh with
  | boolType hph =>
    have hm := hph ▸ mem_unSetVal_projHead ρ_diff s
      ((bttMem_iff_mem_unSetVal (gs.isSet ρ_diff hsat_diff) _).mp (h2.2.2.2 ρ_diff hsat_diff))
    have hmb := (bttMem_iff_mem_unSetVal ((goodSet_boolType _).isSet ρ_diff hsat_diff) _).mpr hm
    rw [eval_boolType, bttMem_semBool] at hmb
    obtain ⟨b, hb⟩ := hmb
    simp only [evalElem_eq_toElem, eval_var, ρ_diff, Env.cons_zero, SemVal.toElem_elem] at hb
    exact valBool_ne_valSet b ∅ hb.symm
  | @sortPath _ _ i p hph hp =>
    obtain ⟨σ, τ, hl, hw, hst⟩ := hp
    have hip : (i = 1 ∧ p = [false]) ∨ (i = 3 ∧ p = []) := by
      rcases i with _ | _ | _ | _ | i
      · have hσ : .var 3 = σ := by simpa using hl
        subst hσ
        cases p with
        | nil =>
          have hτ : .var 3 = τ := by simpa using hw
          subst hτ; cases hst
        | cons d p => cases d <;> cases hw
      · have hσ : .sigma .setType (.var 0) = σ := by simpa using hl
        subst hσ
        cases p with
        | nil =>
          have hτ : .sigma .setType (.var 0) = τ := by simpa using hw
          subst hτ; cases hst
        | cons d p =>
          cases d with
          | false =>
            cases p with
            | nil => exact Or.inl ⟨rfl, rfl⟩
            | cons d' p' => cases d' <;> cases hw
          | true =>
            cases p with
            | nil =>
              have hτ : .var 0 = τ := by simpa using hw
              subst hτ; cases hst
            | cons d' p' => cases d' <;> cases hw
      · have hσ : .var 3 = σ := by simpa using hl
        subst hσ
        cases p with
        | nil =>
          have hτ : .var 3 = τ := by simpa using hw
          subst hτ; cases hst
        | cons d p => cases d <;> cases hw
      · have hσ : .setType = σ := by simpa using hl
        subst hσ
        cases p with
        | nil => exact Or.inr ⟨rfl, rfl⟩
        | cons d p => cases d <;> cases hw
      · simp at hl
    rcases hip with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hm := hph ▸ mem_unSetVal_projHead ρ_diff s
        ((bttMem_iff_mem_unSetVal (gs.isSet ρ_diff hsat_diff) _).mp (h2.2.2.2 ρ_diff hsat_diff))
      have hm' : valSet ∅ = valBool true := by
        simpa [ρ_diff, Env.cons_zero, Env.cons_succ, fstVal_valPair, unSetVal_valSet,
          ZFSet.mem_singleton] using hm
      exact valBool_ne_valSet true ∅ hm'.symm
    · have hm := hph ▸ mem_unSetVal_projHead ρ_diff s
        ((bttMem_iff_mem_unSetVal (gs.isSet ρ_diff hsat_diff) _).mp (h1.2.2.2 ρ_diff hsat_diff))
      simp [ρ_diff, Env.cons_zero, Env.cons_succ, sndVal_valPair, unSetVal_valSet,
        ZFSet.mem_singleton] at hm
  | sigma hph hnv hnw gv gw _ _ _ _ =>
    have hm := hph ▸ mem_unSetVal_projHead ρ_same s
      ((bttMem_iff_mem_unSetVal (gs.isSet ρ_same hsat_same) _).mp (h2.2.2.2 ρ_same hsat_same))
    have hmb := (bttMem_iff_mem_unSetVal
      ((goodSet_sigma gv gw hnv hnw).isSet ρ_same hsat_same) _).mpr hm
    rw [eval_sigma, bttMem_semSigma] at hmb
    obtain ⟨a, b, hab, _, _⟩ := hmb
    simp only [evalElem_eq_toElem, eval_var, ρ_same, Env.cons_zero, SemVal.toElem_elem] at hab
    exact valBool_ne_valPair true a b hab
  | pi hph _ _ _ _ _ _ _ =>
    have hm := hph ▸ mem_unSetVal_projHead ρ_same s
      ((bttMem_iff_mem_unSetVal (gs.isSet ρ_same hsat_same) _).mp (h2.2.2.2 ρ_same hsat_same))
    simp only [evalElem_eq_toElem, eval_pi, eval_var, ρ_same, Env.cons_zero, SemVal.toElem_elem,
      unSetVal_valSet] at hm
    obtain ⟨g, hg, _⟩ := mem_semPiSet.mp hm
    exact valBool_ne_valFun true g hg
  | emptyCtx hEmpty => exact hEmpty ρ_same hsat_same

/-- `α:Set; x:α; f:(Σ_{β:Set} β → α); i:π₁(f) ⊨ (π₂(f)(i) = x) : Bool` (`main.tex:724-725`). -/
theorem sequent_bag_app_eq :
    let bagClass := Expr.sigma .setType (.pi (.var 0) (.var 3))
    HasType.{u} [.decl (.fst (.var 0)), .decl bagClass, .decl (.var 0), .decl .setType]
      (.eq (.app (.snd (.var 1)) (.var 0)) (.var 2)) .boolType := by
  intro bagClass
  have hS0 := isClass_setType wfCtx_nil.{u}
  have hα0 : HasType.{u} [.decl .setType] (.var 0) .setType := by
    simpa using hasType_var_zero (Or.inr hS0)
  let Γ₁ : Ctx := [.decl (.var 0), .decl .setType]
  have hctx1 : WfCtx.{u} Γ₁ := wfCtx_cons_decl (Or.inl hα0)
  have hα1 : HasType.{u} Γ₁ (.var 1) .setType := by
    simpa using hasType_weaken_decl hctx1 hα0
  have hS1 := isClass_setType hctx1
  let Γ₁S : Ctx := .decl .setType :: Γ₁
  have hctx1S : WfCtx.{u} Γ₁S := wfCtx_cons_decl (Or.inr hS1)
  have hβ : HasType.{u} Γ₁S (.var 0) .setType := by
    simpa using hasType_var_zero (Or.inr hS1)
  have hα2 : HasType.{u} Γ₁S (.var 2) .setType := by
    simpa using hasType_weaken_decl hctx1S hα1
  have hα3 : HasType.{u} (.decl (.var 0) :: Γ₁S) (.var 3) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hβ)) hα2
  have hbag : IsClass.{u} Γ₁ bagClass :=
    isClass_sigma (Or.inr hS1) (Or.inl (hasType_pi hβ hα3)) rfl
  let Γ₂ : Ctx := .decl bagClass :: Γ₁
  have hctx2 : WfCtx.{u} Γ₂ := wfCtx_cons_decl (Or.inr hbag)
  have hf2 : HasType.{u} Γ₂ (.var 0) (shift 1 0 bagClass) := hasType_var_zero (Or.inr hbag)
  have hbag2 := isClass_weaken_decl hctx2 hbag
  have hstep2 := (wf_iff_wfStep (.expr Γ₂ (shift 1 0 bagClass))).mp hbag2.2.1
  have hfst2 : HasType.{u} Γ₂ (.fst (.var 0)) .setType := hasType_fst hstep2.1 hstep2.2 hf2
  let Γ₃ : Ctx := .decl (.fst (.var 0)) :: Γ₂
  have hctx3 : WfCtx.{u} Γ₃ := wfCtx_cons_decl (Or.inl hfst2)
  have hbag3 := isClass_weaken_decl hctx3 hbag2
  have hstep3 := (wf_iff_wfStep (.expr Γ₃ (shift 1 0 (shift 1 0 bagClass)))).mp hbag3.2.1
  have hf3 : HasType.{u} Γ₃ (.var 1) (shift 1 0 (shift 1 0 bagClass)) :=
    hasType_var_of_lookupVar hctx3 (by simp [Γ₃, Γ₂])
  have hfst3 : HasType.{u} Γ₃ (.fst (.var 1)) .setType := hasType_fst hstep3.1 hstep3.2 hf3
  have hsnd3 : HasType.{u} Γ₃ (.snd (.var 1)) (.pi (.fst (.var 1)) (.var 4)) := by
    simpa [bagClass, subst0_eq_psubst] using hasType_snd hstep3.1 hstep3.2 hf3
  have hα3' : HasType.{u} Γ₃ (.var 3) .setType :=
    hasType_var_of_lookupVar hctx3 (by simp [Γ₃, Γ₂, Γ₁])
  have hα4' : HasType.{u} (.decl (.fst (.var 1)) :: Γ₃) (.var 4) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hfst3)) hα3'
  have hi3 : HasType.{u} Γ₃ (.var 0) (.fst (.var 1)) :=
    hasType_var_of_lookupVar hctx3 (by simp [Γ₃])
  have happ3 : HasType.{u} Γ₃ (.app (.snd (.var 1)) (.var 0)) (.var 3) := by
    simpa [subst0_eq_psubst] using hasType_app hfst3 hα4' hsnd3 hi3
  exact hasType_eq hα3' happ3
    (hasType_var_of_lookupVar hctx3 (by simp))

end SequentExamples

end

end Papers.arxiv_2104_08958
