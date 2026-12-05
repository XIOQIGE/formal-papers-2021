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

public import Papers.arxiv_2104_08958.TypeIsoBase

/-!
# Fixed-Tail Substitution Invariance for `evalTransport` and `TypeIso`

This module proves that substituting a non-class term `u : σ` at depth `d` commutes with
`evalTransport` and `TypeIso` when the tail `≥ d` consists of `.fixed (ρ₀ j) (ρ₀ j)` slots and
the inserted fixed environment differs from some `CtxIso Γ_ext θ_id` only by replacing `IsIdTree`
entries with `.fixed`. This directly closes the `.isoEq` case of the well-formed substitution
theorem in `Parametricity.lean`.

## Main results

- `evalTransport_of_fixed_tail_substAt`: `evalTransport` commutation under `substAt d u` with a
  fixed tail.
- `typeIso_of_fixed_tail_substAt`: `TypeIso` equivalence under `substAt d u` with a fixed tail.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1 and 4.1.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section FixedTailSubst

private lemma rep_envs {θ_fx θ_id : IsoEnv.{u}}
    (hrep : ∀ k, θ_fx k = θ_id k ∨
      (IsIdTree (θ_id k) ∧ θ_fx k = .fixed (θ_id k).val₁ (θ_id k).val₁)) :
    θ_fx.env₁ = θ_id.env₁ ∧ θ_fx.env₂ = θ_id.env₂ := by
  constructor <;> funext k <;> rcases hrep k with h | ⟨hid, h⟩
  · simp [IsoEnv.env₁_at, h]
  · simp [IsoEnv.env₁_at, h]
  · simp [IsoEnv.env₂_at, h]
  · simp [IsoEnv.env₂_at, h, isIdTree_val_eq hid]

private lemma rep_cons {θ_L θ_id : IsoEnv.{u}} {v : ZFSet.{u}} {t₁ : IsoTree.{u}} {d : ℕ}
    (hrep : ∀ k, isoEnvInsertAt d (.fixed v v) θ_L k = θ_id k ∨
      (IsIdTree (θ_id k) ∧
        isoEnvInsertAt d (.fixed v v) θ_L k = .fixed (θ_id k).val₁ (θ_id k).val₁)) :
    ∀ k, isoEnvInsertAt (d + 1) (.fixed v v) (IsoEnv.cons t₁ θ_L) k = IsoEnv.cons t₁ θ_id k ∨
      (IsIdTree (IsoEnv.cons t₁ θ_id k) ∧
        isoEnvInsertAt (d + 1) (.fixed v v) (IsoEnv.cons t₁ θ_L) k =
          .fixed (IsoEnv.cons t₁ θ_id k).val₁ (IsoEnv.cons t₁ θ_id k).val₁) := by
  intro k
  rw [← cons_isoEnvInsertAt]
  cases k with
  | zero => exact Or.inl rfl
  | succ k => exact hrep k

private lemma followIsoTree_fixed : ∀ (q : List Bool) (a b : ZFSet.{u}),
    followIsoTree q (.fixed a b) = .fixed (followPath q a) (followPath q b)
  | [], _, _ => by simp [followIsoTree]
  | false :: q, a, b => by
      simpa [followIsoTree, IsoTree.fst] using followIsoTree_fixed q (fstVal a) (fstVal b)
  | true :: q, a, b => by
      simpa [followIsoTree, IsoTree.snd] using followIsoTree_fixed q (sndVal a) (sndVal b)

/-- Substitution invariance of `evalTransport` when the tail `≥ d` consists of `.fixed (ρ₀ j)`
slots, matching the fixed-environment evaluation in `.isoEq`. -/
theorem evalTransport_of_fixed_tail_substAt {Γ₀ : Ctx} {ρ₀ : Env.{u}} {σ u : Expr}
    {P : Ctx → Expr → Prop}
    (hPclosed : ∀ Γ' s' v w, P Γ' s' → (projHead s' = .sigma v w ∨ projHead s' = .pi v w) →
      P Γ' v ∧ P (.decl v :: Γ') w)
    (hρ₀ : Sat Γ₀ ρ₀)
    (hSortU : ∀ p τ, walkClassType p σ = some τ → stripSub τ = .setType →
      GoodSet.{u} Γ₀ (applyProjPath p u)) :
    ∀ {Γ_ext : Ctx} {s : Expr},
    SetShape.{u} Γ_ext s → GoodSet.{u} Γ_ext s → CtxParam.{u} Γ_ext → P Γ_ext s →
    ∀ {d : ℕ} {θ_L θ_id : IsoEnv.{u}} {y : ZFSet.{u}},
    (∀ j, θ_L (d + j) = .fixed (ρ₀ j) (ρ₀ j)) →
    CtxIso Γ_ext θ_id →
    (∀ k, isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L k = θ_id k ∨
      (IsIdTree (θ_id k) ∧
        isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L k =
          .fixed (θ_id k).val₁ (θ_id k).val₁)) →
    (∀ p, IsSortPath Γ_ext d p → ∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType) →
    (∀ (Γ' : Ctx) (k : ℕ) (sub : Expr) (ρ' : Env.{u}),
      P Γ' sub → Sat Γ' (Env.insertAt k (evalElem ρ₀ u) ρ') →
      (∀ p, IsSortPath Γ' k p → ∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType) →
      (∀ j, ρ' (k + j) = ρ₀ j) →
      eval ρ' (psubst (substAt k u) sub) = eval (Env.insertAt k (evalElem ρ₀ u) ρ') sub) →
    bttMem y (eval (isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L).env₁ s) →
    evalTransport θ_L (psubst (substAt d u) s) y =
      evalTransport (isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L) s y := by
  intro Γ_ext s sh
  induction sh with
  | @boolType Γ_ext s hph =>
    intro _ _ _ d θ_L θ_id y _ _ _ _ _ _
    have hph' : projHead (psubst (substAt d u) s) = .boolType := by
      rw [projHead_psubst, hph]; rfl
    rw [evalTransport_boolType θ_L hph', evalTransport_boolType _ hph]
  | @sortPath Γ_ext s i p hph hp =>
    intro gs _ _ d θ_L θ_id y hTail hIsoD hrep hSortD _ hy
    have hne := applyProjPath_var_ne_forms p i
    have hnot : applyProjPath p (.var i) ≠ .boolType ∧ applyProjPath p (.var i) ≠ .setType ∧
        (∀ v w, applyProjPath p (.var i) ≠ .sigma v w) ∧
        (∀ v w, applyProjPath p (.var i) ≠ .pi v w) :=
      ⟨hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2⟩
    by_cases hlt : i < d
    · have hph' : projHead (psubst (substAt d u) s) = applyProjPath p (.var i) := by
        rw [projHead_psubst, hph, psubst_applyProjPath]
        simp [substAt_at, hlt, ↓reduceIte, projHead_applyProjPath_var]
      rw [evalTransport_applyIsoProj θ_L hph' hnot, evalTransport_applyIsoProj _ hph hnot]
      have hip : isoProj (isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L)
          (applyProjPath p (.var i)) = isoProj θ_L (applyProjPath p (.var i)) := by
        simp [isoProj_applyProjPath, isoEnvInsertAt_at, hlt]
      cases htr : isoProj θ_L (applyProjPath p (.var i)) with
      | sort A₁ A₂ f => rw [applyIsoProj_sort htr, applyIsoProj_sort (hip.trans htr)]
      | fixed _ _ =>
        rw [applyIsoProj_of_not_sort (fun _ _ _ h ↦ by rw [htr] at h; cases h),
          applyIsoProj_of_not_sort (fun _ _ _ h ↦ by rw [hip, htr] at h; cases h)]
      | pair _ _ =>
        rw [applyIsoProj_of_not_sort (fun _ _ _ h ↦ by rw [htr] at h; cases h),
          applyIsoProj_of_not_sort (fun _ _ _ h ↦ by rw [hip, htr] at h; cases h)]
    · by_cases heq : i = d
      · subst heq
        obtain ⟨τ, hwalk, hstrip⟩ := hSortD p hp
        have gsu := hSortU p τ hwalk hstrip
        have hph' : projHead (psubst (substAt i u) s) =
            projHead (shift i 0 (applyProjPath p u)) := by
          rw [projHead_psubst, hph, psubst_applyProjPath, shift_applyProjPath]
          simp [substAt_at, ↓reduceIte]
        rw [evalTransport_eq_of_projHead_eq θ_L hph' y,
          evalTransport_shift_add i (θ := IsoEnv.ofEnv ρ₀) _ y
            (fun j ↦ by rw [hTail j]; rfl)]
        have hnotS : ∀ A₁ A₂ f, isoProj
            (isoEnvInsertAt i (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L)
            (applyProjPath p (.var i)) ≠ .sort A₁ A₂ f := by
          intro A₁ A₂ f h
          rw [isoProj_applyProjPath, isoProj_var] at h
          simp only [isoEnvInsertAt_at, lt_irrefl, ↓reduceIte, followIsoTree_fixed] at h; cases h
        rw [evalTransport_applyIsoProj _ hph hnot, applyIsoProj_of_not_sort hnotS]
        have henv1 := (rep_envs hrep).1
        have hyu : y ∈ unSetVal (evalElem (isoEnvInsertAt i (.fixed (evalElem ρ₀ u)
            (evalElem ρ₀ u)) θ_L).env₁ (applyProjPath p (.var i))) :=
          hph ▸ mem_unSetVal_projHead _ s
            ((bttMem_iff_mem_unSetVal (gs.isSet _ (henv1 ▸ (ctxIso_sat hIsoD).1)) y).mp hy)
        have hev : evalElem (isoEnvInsertAt i (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L).env₁
            (applyProjPath p (.var i)) = evalElem ρ₀ (applyProjPath p u) := by
          rw [evalElem_applyProjPath, evalElem_applyProjPath]
          simp [IsoEnv.env₁_at, isoEnvInsertAt_at]
        rw [hev] at hyu
        exact gsu.ofEnvEq ρ₀ hρ₀ y ((bttMem_iff_mem_unSetVal (gsu.isSet ρ₀ hρ₀) y).mpr hyu)
      · have hne' := applyProjPath_var_ne_forms p (i - 1)
        have hnot' : applyProjPath p (.var (i - 1)) ≠ .boolType ∧
            applyProjPath p (.var (i - 1)) ≠ .setType ∧
            (∀ v w, applyProjPath p (.var (i - 1)) ≠ .sigma v w) ∧
            (∀ v w, applyProjPath p (.var (i - 1)) ≠ .pi v w) :=
          ⟨hne'.1, hne'.2.1, hne'.2.2.2.1, hne'.2.2.2.2⟩
        have hph' : projHead (psubst (substAt d u) s) = applyProjPath p (.var (i - 1)) := by
          rw [projHead_psubst, hph, psubst_applyProjPath]
          simp [substAt_at, hlt, heq, ↓reduceIte, projHead_applyProjPath_var]
        have hadd : d + (i - 1 - d) = i - 1 := by omega
        have hS1 : ∀ A₁ A₂ f, isoProj θ_L (applyProjPath p (.var (i - 1))) ≠ .sort A₁ A₂ f := by
          intro A₁ A₂ f h
          rw [isoProj_applyProjPath, isoProj_var, ← hadd, hTail, followIsoTree_fixed] at h; cases h
        have hS2 : ∀ A₁ A₂ f, isoProj
            (isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L)
            (applyProjPath p (.var i)) ≠ .sort A₁ A₂ f := by
          intro A₁ A₂ f h
          rw [isoProj_applyProjPath, isoProj_var] at h
          simp only [isoEnvInsertAt_at, hlt, heq, ↓reduceIte] at h
          rw [← hadd, hTail, followIsoTree_fixed] at h; cases h
        rw [evalTransport_applyIsoProj θ_L hph' hnot', applyIsoProj_of_not_sort hS1,
          evalTransport_applyIsoProj _ hph hnot, applyIsoProj_of_not_sort hS2]
  | @sigma Γ_ext s v w hph hnv hnw gv gw sv sw _ _ ihv ihw =>
    intro gs hParam hPs d θ_L θ_id y hTail hIsoD hrep hSortD hEval hy
    obtain ⟨hPv, hPw⟩ := hPclosed Γ_ext s v w hPs (Or.inl hph)
    let θ_fx := isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L
    have henv1 := (rep_envs hrep).1
    have hph' : projHead (psubst (substAt d u) s) =
        .sigma (psubst (substAt d u) v) (psubst (substAt (d + 1) u) w) := by
      rw [projHead_psubst, hph]; simp [liftSub_substAt]
    have hgs := goodSet_sigma gv gw hnv hnw
    have hym : bttMem y (eval θ_fx.env₁ (.sigma v w)) :=
      (bttMem_iff_mem_unSetVal (hgs.isSet _ (henv1 ▸ (ctxIso_sat hIsoD).1)) y).mpr
        (hph ▸ mem_unSetVal_projHead _ s
          ((bttMem_iff_mem_unSetVal (gs.isSet _ (henv1 ▸ (ctxIso_sat hIsoD).1)) y).mp hy))
    rw [eval_sigma, bttMem_semSigma] at hym
    obtain ⟨a, b, rfl, ha, hb⟩ := hym
    have hfst : evalTransport θ_L (psubst (substAt d u) v) a = evalTransport θ_fx v a :=
      ihv gv hParam hPv hTail hIsoD hrep hSortD hEval ha
    have htr_eq : evalTransport θ_fx v a = evalTransport θ_id v a :=
      evalTransport_eq_of_replace_idTrees sv gv hParam hIsoD hrep (henv1 ▸ ha)
    set a' := evalTransport θ_fx v a
    have hIsoD' : CtxIso (.decl v :: Γ_ext) (IsoEnv.cons (.fixed a a') θ_id) :=
      ctxIso_cons hIsoD ((typeIso_of_not_isClassShape hnv).mpr
        ⟨a, a', rfl, henv1 ▸ ha, htr_eq ▸ gv.mapMem _ hIsoD a (henv1 ▸ ha), htr_eq⟩)
    have hTail' : ∀ j, IsoEnv.cons (.fixed a a') θ_L (d + 1 + j) = .fixed (ρ₀ j) (ρ₀ j) :=
      fun j ↦ by
        have : d + 1 + j = (d + j) + 1 := by omega
        rw [this, IsoEnv.cons_succ]; exact hTail j
    have hSortD' : ∀ p, IsSortPath (.decl v :: Γ_ext) (d + 1) p →
        ∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType :=
      fun p hp ↦ hSortD p (isSortPath_of_decl_succ hp)
    have hsnd : evalTransport (IsoEnv.cons (.fixed a a') θ_L) (psubst (substAt (d + 1) u) w) b =
        evalTransport (isoEnvInsertAt (d + 1) (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u))
          (IsoEnv.cons (.fixed a a') θ_L)) w b :=
      ihw gw (ctxParam_decl_set hParam gv hnv) hPw hTail' hIsoD' (rep_cons hrep) hSortD' hEval
        (by rw [← cons_isoEnvInsertAt]; simpa using hb)
    rw [evalTransport_sigma θ_L hph', evalTransport_sigma θ_fx hph,
      fstVal_valPair, sndVal_valPair, hfst]
    rw [← cons_isoEnvInsertAt] at hsnd
    exact congrArg (valPair a') hsnd
  | @pi Γ_ext s v w hph hnv gv gw sv sw _ _ ihv ihw =>
    intro gs hParam hPs d θ_L θ_id y hTail hIsoD hrep hSortD hEval hy
    obtain ⟨hPv, hPw⟩ := hPclosed Γ_ext s v w hPs (Or.inr hph)
    let θ_fx := isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L
    obtain ⟨henv1, henv2⟩ := rep_envs hrep
    have hph' : projHead (psubst (substAt d u) s) =
        .pi (psubst (substAt d u) v) (psubst (substAt (d + 1) u) w) := by
      rw [projHead_psubst, hph]; simp [liftSub_substAt]
    have hgs := goodSet_pi gv gw hnv hParam.symm
    have hym : bttMem y (eval θ_fx.env₁ (.pi v w)) :=
      (bttMem_iff_mem_unSetVal (hgs.isSet _ (henv1 ▸ (ctxIso_sat hIsoD).1)) y).mpr
        (hph ▸ mem_unSetVal_projHead _ s
          ((bttMem_iff_mem_unSetVal (gs.isSet _ (henv1 ▸ (ctxIso_sat hIsoD).1)) y).mp hy))
    rw [eval_pi, bttMem_valSet] at hym
    have hSat₁ : Sat Γ_ext (Env.insertAt d (evalElem ρ₀ u) θ_L.env₁) := by
      have h := henv1 ▸ (ctxIso_sat hIsoD).1
      simpa [θ_fx, isoEnvInsertAt_env₁] using h
    have hSat₂ : Sat Γ_ext (Env.insertAt d (evalElem ρ₀ u) θ_L.env₂) := by
      have h := henv2 ▸ (ctxIso_sat hIsoD).2
      simpa [θ_fx, isoEnvInsertAt_env₂] using h
    have hv1 : evalElem θ_L.env₁ (psubst (substAt d u) v) = evalElem θ_fx.env₁ v := by
      rw [evalElem_eq_toElem]
      rw [hEval Γ_ext d v θ_L.env₁ hPv hSat₁ hSortD
        (fun j ↦ by simp [IsoEnv.env₁_at, hTail j])]
      simp [θ_fx, isoEnvInsertAt_env₁, evalElem_eq_toElem]
    have hv2 : evalElem θ_L.env₂ (psubst (substAt d u) v) = evalElem θ_fx.env₂ v := by
      rw [evalElem_eq_toElem]
      rw [hEval Γ_ext d v θ_L.env₂ hPv hSat₂ hSortD
        (fun j ↦ by simp [IsoEnv.env₂_at, hTail j])]
      simp [θ_fx, isoEnvInsertAt_env₂, evalElem_eq_toElem]
    have hdom_eq : ∀ a ∈ unSetVal (evalElem θ_fx.env₁ v),
        evalTransport θ_L (psubst (substAt d u) v) a = evalTransport θ_fx v a ∧
        evalTransport θ_fx v a = evalTransport θ_id v a := by
      intro a ha
      have ham : bttMem a (eval θ_fx.env₁ v) :=
        (bttMem_iff_mem_unSetVal (gv.isSet _ (henv1 ▸ (ctxIso_sat hIsoD).1)) a).mpr ha
      exact ⟨ihv gv hParam hPv hTail hIsoD hrep hSortD hEval ham,
        evalTransport_eq_of_replace_idTrees sv gv hParam hIsoD hrep (henv1 ▸ ham)⟩
    rw [evalTransport_pi θ_L hph', evalTransport_pi θ_fx hph, hv1, hv2]
    apply mkFunVal_congr; intro z' hz'
    have hIsoDS := hParam.symm _ hIsoD
    have hz'm : bttMem z' (eval θ_id.env₂ v) :=
      (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).2) z').mpr (henv2 ▸ hz')
    have ham : bttMem (evalTransport θ_id.symm v z') (eval θ_id.env₁ v) := by
      have := gv.mapMem _ hIsoDS z' (by simpa using hz'm); simpa using this
    have ha : evalTransport θ_id.symm v z' ∈ unSetVal (evalElem θ_fx.env₁ v) :=
      henv1 ▸ (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).1) _).mp ham
    set a := evalTransport θ_id.symm v z'
    have htr_z' : evalTransport θ_id v a = z' := gv.symmRight _ hIsoD hIsoDS z' hz'm
    have hinv₁ : invOnSet (unSetVal (evalElem θ_fx.env₁ v))
        (evalTransport θ_L (psubst (substAt d u) v)) z' = a := by
      rw [← htr_z', ← (hdom_eq a ha).2, ← (hdom_eq a ha).1]
      refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
      rw [(hdom_eq x hx).1, (hdom_eq x hx).2, (hdom_eq y hy).1, (hdom_eq y hy).2] at hxy
      have hxm := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).1) x).mpr (henv1 ▸ hx)
      have hym := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).1) y).mpr (henv1 ▸ hy)
      rw [← gv.symmLeft _ hIsoD hIsoDS x hxm, ← gv.symmLeft _ hIsoD hIsoDS y hym, hxy]
    have hinv₂ : invOnSet (unSetVal (evalElem θ_fx.env₁ v)) (evalTransport θ_fx v) z' = a := by
      rw [← htr_z', ← (hdom_eq a ha).2]
      refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
      rw [(hdom_eq x hx).2, (hdom_eq y hy).2] at hxy
      have hxm := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).1) x).mpr (henv1 ▸ hx)
      have hym := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hIsoD).1) y).mpr (henv1 ▸ hy)
      rw [← gv.symmLeft _ hIsoD hIsoDS x hxm, ← gv.symmLeft _ hIsoD hIsoDS y hym, hxy]
    dsimp only; rw [hinv₁, hinv₂]
    have hIsoD' : CtxIso (.decl v :: Γ_ext) (IsoEnv.cons (.fixed a z') θ_id) :=
      ctxIso_cons hIsoD ((typeIso_of_not_isClassShape hnv).mpr ⟨a, z', rfl, ham, hz'm, htr_z'.symm⟩)
    have hTail' : ∀ j, IsoEnv.cons (.fixed a z') θ_L (d + 1 + j) = .fixed (ρ₀ j) (ρ₀ j) :=
      fun j ↦ by
        have : d + 1 + j = (d + j) + 1 := by omega
        rw [this, IsoEnv.cons_succ]; exact hTail j
    have hSortD' : ∀ p, IsSortPath (.decl v :: Γ_ext) (d + 1) p →
        ∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType :=
      fun p hp ↦ hSortD p (isSortPath_of_decl_succ hp)
    have hfa := appVal_mem_of_mem_semPiSet hym ha
    have hfam : bttMem (appVal y a)
        (eval (isoEnvInsertAt (d + 1) (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u))
          (IsoEnv.cons (.fixed a z') θ_L)).env₁ w) := by
      rw [← cons_isoEnvInsertAt]
      simpa using (bttMem_iff_mem_unSetVal
        (gw.isSet _ (sat_cons_decl.mpr ⟨henv1 ▸ (ctxIso_sat hIsoD).1, henv1 ▸ ham⟩)) _).mpr hfa
    have hres := ihw gw (ctxParam_decl_set hParam gv hnv) hPw hTail' hIsoD' (rep_cons hrep)
      hSortD' hEval hfam
    rwa [← cons_isoEnvInsertAt] at hres
  | emptyCtx h => intro _ _ _ _ _ _ _ _ hIsoD _ _ _ _; exact False.elim (h _ (ctxIso_sat hIsoD).1)

/-- Lifting `evalTransport_of_fixed_tail_substAt` to `TypeIso` (for `.isoEq` substitution). -/
theorem typeIso_of_fixed_tail_substAt {Γ₀ : Ctx} {ρ₀ : Env.{u}} {σ u : Expr}
    {P : Ctx → Expr → Prop}
    (hPclosed : ∀ Γ' s' v w, P Γ' s' → (projHead s' = .sigma v w ∨ projHead s' = .pi v w) →
      P Γ' v ∧ P (.decl v :: Γ') w)
    (hPsub : ∀ Γ' τ φ, P Γ' (.sub τ φ) → P Γ' τ ∧ P (.decl τ :: Γ') φ)
    (hPsigma : ∀ Γ' τ γ, P Γ' (.sigma τ γ) → P Γ' τ ∧ P (.decl τ :: Γ') γ)
    (hnc_u : isClassShape u = false) (hρ₀ : Sat Γ₀ ρ₀)
    (hSortU : ∀ p τ, walkClassType p σ = some τ → stripSub τ = .setType →
      GoodSet.{u} Γ₀ (applyProjPath p u))
    (hEval : ∀ (Γ' : Ctx) (k : ℕ) (sub : Expr) (ρ' : Env.{u}),
      P Γ' sub → Sat Γ' (Env.insertAt k (evalElem ρ₀ u) ρ') →
      (∀ p, IsSortPath Γ' k p → ∃ τ, walkClassType p σ = some τ ∧ stripSub τ = .setType) →
      (∀ j, ρ' (k + j) = ρ₀ j) →
      eval ρ' (psubst (substAt k u) sub) = eval (Env.insertAt k (evalElem ρ₀ u) ρ') sub) :
    ∀ {Γ_ext : Ctx} {τ : Expr} {d : ℕ} {θ_L θ_id : IsoEnv.{u}} {t : IsoTree.{u}},
    GoodType.{u} Γ_ext τ → CtxParam.{u} Γ_ext → P Γ_ext τ →
    (∀ j, θ_L (d + j) = .fixed (ρ₀ j) (ρ₀ j)) →
    CtxIso Γ_ext θ_id →
    (∀ k, isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L k = θ_id k ∨
      (IsIdTree (θ_id k) ∧
        isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L k =
          .fixed (θ_id k).val₁ (θ_id k).val₁)) →
    (∀ p, IsSortPath Γ_ext d p → ∃ τ₀, walkClassType p σ = some τ₀ ∧ stripSub τ₀ = .setType) →
    (TypeIso θ_L (psubst (substAt d u) τ) t ↔
      TypeIso (isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) θ_L) τ t) := by
  intro Γ_ext τ
  induction τ generalizing Γ_ext with
  | setType =>
    intro d θ_L θ_id t _ _ _ _ _ _ _
    change TypeIso θ_L .setType t ↔ _
    rw [typeIso_setType, typeIso_setType]
  | sub τ₁ φ ihτ _ =>
    intro d θ_L θ_id t hg hParam hP hTail hIsoD hrep hSortD
    have hnc_s := isClassShape_substAt (d := d) hnc_u
    obtain ⟨he1, he2⟩ := rep_envs hrep
    have hSat₁ : Sat Γ_ext (Env.insertAt d (evalElem ρ₀ u) θ_L.env₁) := by
      have h := he1 ▸ (ctxIso_sat hIsoD).1; simpa [isoEnvInsertAt_env₁] using h
    have hSat₂ : Sat Γ_ext (Env.insertAt d (evalElem ρ₀ u) θ_L.env₂) := by
      have h := he2 ▸ (ctxIso_sat hIsoD).2; simpa [isoEnvInsertAt_env₂] using h
    by_cases hc : isClassShape τ₁ = true
    · simp only [goodType_sub_iff, hc, ↓reduceIte] at hg
      obtain ⟨hPτ, hPφ⟩ := hPsub Γ_ext τ₁ φ hP
      have hc' : isClassShape (psubst (substAt d u) τ₁) = true := by
        rw [isClassShape_psubst hnc_s]; exact hc
      rw [psubst_sub, liftSub_substAt]
      rw [typeIso_sub_of_isClassShape hc', typeIso_sub_of_isClassShape hc]
      have h1 := ihτ hg.1 hParam hPτ hTail hIsoD hrep hSortD (t := t)
      have hSortD' : ∀ p, IsSortPath (.decl τ₁ :: Γ_ext) (d + 1) p →
          ∃ τ₀, walkClassType p σ = some τ₀ ∧ stripSub τ₀ = .setType :=
        fun p hp ↦ hSortD p (isSortPath_of_decl_succ hp)
      refine ⟨fun ⟨ht, hp1, hp2⟩ ↦ ?_, fun ⟨ht, hp1, hp2⟩ ↦ ?_⟩
      · have ht' := h1.mp ht
        have hv := typeIso_val_mem ht'
        rw [isoEnvInsertAt_env₁, isoTree_val₁_fixed] at hv
        rw [isoEnvInsertAt_env₂, isoTree_val₂_fixed] at hv
        have hev1 := hEval (.decl τ₁ :: Γ_ext) (d + 1) φ (Env.cons t.val₁ θ_L.env₁) hPφ
          (by rw [← Env.cons_insertAt]; exact sat_cons_decl.mpr ⟨hSat₁, hv.1⟩) hSortD'
          (fun j ↦ by
            have : d + 1 + j = (d + j) + 1 := by omega
            rw [this]; simp [IsoEnv.env₁_at, hTail j])
        have hev2 := hEval (.decl τ₁ :: Γ_ext) (d + 1) φ (Env.cons t.val₂ θ_L.env₂) hPφ
          (by rw [← Env.cons_insertAt]; exact sat_cons_decl.mpr ⟨hSat₂, hv.2⟩) hSortD'
          (fun j ↦ by
            have : d + 1 + j = (d + j) + 1 := by omega
            rw [this]; simp [IsoEnv.env₂_at, hTail j])
        rw [← Env.cons_insertAt] at hev1 hev2
        exact ⟨ht', by rw [isoEnvInsertAt_env₁, isoTree_val₁_fixed]; exact hev1.symm.trans hp1,
          by rw [isoEnvInsertAt_env₂, isoTree_val₂_fixed]; exact hev2.symm.trans hp2⟩
      · have hv := typeIso_val_mem ht
        rw [isoEnvInsertAt_env₁, isoTree_val₁_fixed] at hv
        rw [isoEnvInsertAt_env₂, isoTree_val₂_fixed] at hv
        have hev1 := hEval (.decl τ₁ :: Γ_ext) (d + 1) φ (Env.cons t.val₁ θ_L.env₁) hPφ
          (by rw [← Env.cons_insertAt]; exact sat_cons_decl.mpr ⟨hSat₁, hv.1⟩) hSortD'
          (fun j ↦ by
            have : d + 1 + j = (d + j) + 1 := by omega
            rw [this]; simp [IsoEnv.env₁_at, hTail j])
        have hev2 := hEval (.decl τ₁ :: Γ_ext) (d + 1) φ (Env.cons t.val₂ θ_L.env₂) hPφ
          (by rw [← Env.cons_insertAt]; exact sat_cons_decl.mpr ⟨hSat₂, hv.2⟩) hSortD'
          (fun j ↦ by
            have : d + 1 + j = (d + j) + 1 := by omega
            rw [this]; simp [IsoEnv.env₂_at, hTail j])
        rw [← Env.cons_insertAt] at hev1 hev2
        exact ⟨h1.mpr ht,
          hev1.trans (by simpa [isoEnvInsertAt_env₁, isoTree_val₁_fixed] using hp1),
          hev2.trans (by simpa [isoEnvInsertAt_env₂, isoTree_val₂_fixed] using hp2)⟩
    · have hnc : isClassShape (.sub τ₁ φ) = false := by
        simp [Bool.eq_false_iff.mpr hc]
      have hnc' : isClassShape (psubst (substAt d u) (.sub τ₁ φ)) = false := by
        rw [isClassShape_psubst hnc_s]; exact hnc
      rw [goodType_of_not_isClassShape hnc] at hg
      rw [typeIso_of_not_isClassShape hnc', typeIso_of_not_isClassShape hnc]
      have hev1 := hEval Γ_ext d (.sub τ₁ φ) θ_L.env₁ hP hSat₁ hSortD
        (fun j ↦ by simp [IsoEnv.env₁_at, hTail j])
      have hev2 := hEval Γ_ext d (.sub τ₁ φ) θ_L.env₂ hP hSat₂ hSortD
        (fun j ↦ by simp [IsoEnv.env₂_at, hTail j])
      rw [hev1, hev2, isoEnvInsertAt_env₁, isoEnvInsertAt_env₂,
        isoTree_val₁_fixed, isoTree_val₂_fixed]
      exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
        and_congr_right fun ha ↦ and_congr_right fun _ ↦ by
          rw [evalTransport_of_fixed_tail_substAt hPclosed hρ₀ hSortU
            hg.2 hg.1 hParam hP hTail hIsoD hrep hSortD hEval
            (by simpa [isoEnvInsertAt_env₁] using ha)]
  | sigma τ₁ γ ihτ ihγ =>
    intro d θ_L θ_id t hg hParam hP hTail hIsoD hrep hSortD
    have hnc_s := isClassShape_substAt (d := d) hnc_u
    obtain ⟨he1, he2⟩ := rep_envs hrep
    have hSat₁ : Sat Γ_ext (Env.insertAt d (evalElem ρ₀ u) θ_L.env₁) := by
      have h := he1 ▸ (ctxIso_sat hIsoD).1; simpa [isoEnvInsertAt_env₁] using h
    have hSat₂ : Sat Γ_ext (Env.insertAt d (evalElem ρ₀ u) θ_L.env₂) := by
      have h := he2 ▸ (ctxIso_sat hIsoD).2; simpa [isoEnvInsertAt_env₂] using h
    by_cases hc : (isClassShape τ₁ || isClassShape γ) = true
    · simp only [goodType_sigma_iff, hc, ↓reduceIte] at hg
      obtain ⟨hPτ, hPγ⟩ := hPsigma Γ_ext τ₁ γ hP
      have hc' : (isClassShape (psubst (substAt d u) τ₁) ||
          isClassShape (psubst (substAt (d + 1) u) γ)) = true := by
        rw [isClassShape_psubst hnc_s, isClassShape_psubst (isClassShape_substAt hnc_u)]; exact hc
      rw [psubst_sigma, liftSub_substAt]
      rw [typeIso_sigma_of_isClassShape hc', typeIso_sigma_of_isClassShape hc]
      refine exists_congr fun t₁ ↦ exists_congr fun t₂ ↦ and_congr_right fun _ ↦ ?_
      have h1 := ihτ hg.1 hParam hPτ hTail hIsoD hrep hSortD (t := t₁)
      have hSortD' : ∀ p, IsSortPath (.decl τ₁ :: Γ_ext) (d + 1) p →
          ∃ τ₀, walkClassType p σ = some τ₀ ∧ stripSub τ₀ = .setType :=
        fun p hp ↦ hSortD p (isSortPath_of_decl_succ hp)
      have hTail' : ∀ j, IsoEnv.cons t₁ θ_L (d + 1 + j) = .fixed (ρ₀ j) (ρ₀ j) := fun j ↦ by
        have : d + 1 + j = (d + j) + 1 := by omega
        rw [this, IsoEnv.cons_succ]; exact hTail j
      refine ⟨fun ⟨ht1, ht2⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ?_⟩
      · have ht1' := h1.mp ht1
        have ht1_id := (typeIso_eq_of_replace_idTrees hParam hg.1 hIsoD hrep).mp ht1'
        have hIsoD' := ctxIso_cons hIsoD ht1_id
        have h2 := ihγ hg.2.2 hg.2.1 hPγ hTail' hIsoD' (rep_cons hrep) hSortD' (t := t₂)
        rw [← cons_isoEnvInsertAt] at h2
        exact ⟨ht1', h2.mp ht2⟩
      · have ht1_id := (typeIso_eq_of_replace_idTrees hParam hg.1 hIsoD hrep).mp ht1
        have hIsoD' := ctxIso_cons hIsoD ht1_id
        have h2 := ihγ hg.2.2 hg.2.1 hPγ hTail' hIsoD' (rep_cons hrep) hSortD' (t := t₂)
        rw [← cons_isoEnvInsertAt] at h2
        exact ⟨h1.mpr ht1, h2.mpr ht2⟩
    · have hnc : isClassShape (.sigma τ₁ γ) = false := by
        simpa using Bool.eq_false_iff.mpr hc
      have hnc' : isClassShape (psubst (substAt d u) (.sigma τ₁ γ)) = false := by
        rw [isClassShape_psubst hnc_s]; exact hnc
      rw [goodType_of_not_isClassShape hnc] at hg
      rw [typeIso_of_not_isClassShape hnc', typeIso_of_not_isClassShape hnc]
      have hev1 := hEval Γ_ext d (.sigma τ₁ γ) θ_L.env₁ hP hSat₁ hSortD
        (fun j ↦ by simp [IsoEnv.env₁_at, hTail j])
      have hev2 := hEval Γ_ext d (.sigma τ₁ γ) θ_L.env₂ hP hSat₂ hSortD
        (fun j ↦ by simp [IsoEnv.env₂_at, hTail j])
      rw [hev1, hev2, isoEnvInsertAt_env₁, isoEnvInsertAt_env₂,
        isoTree_val₁_fixed, isoTree_val₂_fixed]
      exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
        and_congr_right fun ha ↦ and_congr_right fun _ ↦ by
          rw [evalTransport_of_fixed_tail_substAt hPclosed hρ₀ hSortU
            hg.2 hg.1 hParam hP hTail hIsoD hrep hSortD hEval
            (by simpa [isoEnvInsertAt_env₁] using ha)]
  | _ =>
    intro d θ_L θ_id t hg hParam hP hTail hIsoD hrep hSortD
    have hnc_s := isClassShape_substAt (d := d) hnc_u
    obtain ⟨he1, he2⟩ := rep_envs hrep
    have hSat₁ : Sat Γ_ext (Env.insertAt d (evalElem ρ₀ u) θ_L.env₁) := by
      have h := he1 ▸ (ctxIso_sat hIsoD).1; simpa [isoEnvInsertAt_env₁] using h
    have hSat₂ : Sat Γ_ext (Env.insertAt d (evalElem ρ₀ u) θ_L.env₂) := by
      have h := he2 ▸ (ctxIso_sat hIsoD).2; simpa [isoEnvInsertAt_env₂] using h
    rw [typeIso_of_not_isClassShape (by rw [isClassShape_psubst hnc_s]; rfl),
      typeIso_of_not_isClassShape rfl]
    have hev1 := hEval Γ_ext d _ θ_L.env₁ hP hSat₁ hSortD
      (fun j ↦ by simp [IsoEnv.env₁_at, hTail j])
    have hev2 := hEval Γ_ext d _ θ_L.env₂ hP hSat₂ hSortD
      (fun j ↦ by simp [IsoEnv.env₂_at, hTail j])
    rw [hev1, hev2, isoEnvInsertAt_env₁, isoEnvInsertAt_env₂,
      isoTree_val₁_fixed, isoTree_val₂_fixed]
    exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
      and_congr_right fun ha ↦ and_congr_right fun _ ↦ by
        rw [evalTransport_of_fixed_tail_substAt hPclosed hρ₀ hSortU
          hg.2 hg.1 hParam hP hTail hIsoD hrep hSortD hEval
          (by simpa [isoEnvInsertAt_env₁] using ha)]

end FixedTailSubst

end

end Papers.arxiv_2104_08958
