module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostia Chardonnet, Louis Lemonnier, Benoît
   Valiron, "Categorical Semantics of Reversible Pattern-Matching", arXiv:2109.05837,
   https://arxiv.org/abs/2109.05837, DOI: https://doi.org/10.4204/EPTCS.351.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05837.Semantics
public import Papers.arxiv_2109_05837.PatternMatching

import Mathlib.Tactic.CategoryTheory.Coherence

/-!
# Soundness and Adequacy (`arXiv:2109.05837`, Sections 4.2–4.3)

This module proves that closed values inherit weak, linear, and strong non-decomposability from
`𝟙 1` (`lem:denct`), establishes the pattern-matching substitution lemma (`lem:pmsound`), derives
one-step and multi-step soundness (`cor:directsound`), and proves closed-value injectivity and full
adequacy (`th:adeq`).

## Main definitions

- `denoteValuation`: categorical denotation `1 ⟶ ⟦Δ⟧` of a well-typed valuation.

## Main results

- `denoteClosedVal_wnd`, `denoteClosedVal_lnd`, `denoteClosedVal_snd`: non-decomposability of
  closed values (`lem:denct`).
- `denoteClosedVal_patternMatching_finJoin`: pattern-matching selection over arbitrary finite
  nonempty compatible joins when `𝟙 1` is linearly non-decomposable (Section 4.2).
- `denoteVal_subst`, `pattern_matching_substitution`: substitution and pattern-matching
  semantics (`lem:pmsound`).
- `denoteIso_apply_closedVal_eq_clause`: clause selection (`eq:denproppattern`).
- `denoteTerm_app`: application equation `⟦ω t⟧ = ⟦ω⟧ ∘ ⟦t⟧` independent of intermediate types.
- `soundness`, `soundness_multi`: one-step and multi-step soundness (`cor:directsound`).
- `values_adequacy`, `adequacy`, `adequacy_of_reduces_to_val`: closed-value injectivity, Kleene
  partial adequacy, and convergent literal adequacy (`th:adeq`).
-/

public section

namespace Papers.arxiv_2109_05837

open CategoryTheory
open MonoidalCategory
open BraidedCategory

universe u v w uC vC

section UnitCoherence

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]

private theorem unit_swap_coherence [SymmetricCategory C] :
    (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ ((β_ (𝟙_ C) (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
    (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) := by
  have hlr : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom := by monoidal
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [braiding_tensorUnit_left, hlr, Iso.hom_inv_id]
  rw [hβ, id_tensorHom_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

private theorem unit_left_coherence :
    (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv =
    (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (𝟙_ C)) := by
  simp only [id_tensorHom, tensorHom_id]
  monoidal

end UnitCoherence

section Adequacy

variable {S : EnumSig.{u, v}} {Var : Type w}
variable {C : Type uC} [Category.{vC} C]
variable [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]
variable [MonoidalCategory C] [SymmetricCategory C] [DisjointnessTensor C]
variable [JoinInverseRigCategory C]

/-! ### Section 4.2: Non-decomposability of Closed Values (`lem:denct`) -/

/-- Theorem `lem:denct` (weak case, `main.tex:1621-1626`): if `𝟙 1` is weakly
non-decomposable, then the denotation of every closed well-typed value is weakly
non-decomposable. -/
theorem denoteClosedVal_wnd (I : EnumInterpretation S C) {v : Val S Var} {a : ValType S}
    (hv : ValTyping [] v a) (hw : IsWeaklyNonDecomposable (𝟙 (𝟙_ C))) :
    IsWeaklyNonDecomposable (denoteVal I hv) :=
  total_preserves_wnd (denoteVal_total I hv) hw

/-- Theorem `lem:denct` (linear case, `main.tex:1621-1626`): if `𝟙 1` is linearly
non-decomposable, then the denotation of every closed well-typed value is linearly
non-decomposable. -/
theorem denoteClosedVal_lnd (I : EnumInterpretation S C) {v : Val S Var} {a : ValType S}
    (hv : ValTyping [] v a) (hl : IsLinearlyNonDecomposable (𝟙 (𝟙_ C))) :
    IsLinearlyNonDecomposable (denoteVal I hv) :=
  total_preserves_lnd (h := denoteVal I hv) hl

/-- Theorem `lem:denct` (strong case, `main.tex:1621-1626`): if `𝟙 1` is strongly
non-decomposable, then the denotation of every closed well-typed value is strongly
non-decomposable. -/
theorem denoteClosedVal_snd (I : EnumInterpretation S C) {v : Val S Var} {a : ValType S}
    (hv : ValTyping [] v a) (hs : IsStronglyNonDecomposable (𝟙 (𝟙_ C))) :
    IsStronglyNonDecomposable (denoteVal I hv) :=
  total_preserves_snd (h := denoteVal I hv) hs

/-- Pattern-matching selection over arbitrary finite nonempty compatible joins
(`main.tex:1656-1661`): if `𝟙 1` is linearly non-decomposable, composing a closed value's
denotation with any finite nonempty compatible join selects one of the summands. -/
theorem denoteClosedVal_patternMatching_finJoin (I : EnumInterpretation S C)
    {v : Val S Var} {a : ValType S} {B : C}
    (hv : ValTyping [] v a) (hl : IsLinearlyNonDecomposable (𝟙 (𝟙_ C)))
    (fs : List (denoteType I a ⟶ B)) (hne : fs ≠ [])
    (hfs : SetInvCompat { f | f ∈ fs }) :
    ∃ f ∈ fs, denoteVal I hv ≫ sJoin { f | f ∈ fs } hfs = denoteVal I hv ≫ f :=
  patternMatching_finJoin fs hne hfs (denoteVal I hv) (denoteClosedVal_lnd I hv hl)

/-! ### Section 4.3: Substitution (`lem:pmsound`), Soundness (`cor:directsound`), and Adequacy -/

private noncomputable def denoteValuationAux (I : EnumInterpretation S C)
    (σ : Valuation S Var) :
    ∀ (Δ : Ctx S Var), (∀ x a, (x, a) ∈ Δ → ∃ w, σ x = some w ∧ ValTyping [] w a) →
      (𝟙_ C ⟶ denoteCtx I Δ)
  | [], _ => 𝟙 (𝟙_ C)
  | (x, a) :: Δ, h =>
    have hw := h x a List.mem_cons_self
    (λ_ (𝟙_ C)).inv ≫
      (denoteVal I hw.choose_spec.2 ⊗ₘ
        denoteValuationAux I σ Δ (fun y b hy ↦ h y b (List.mem_cons_of_mem _ hy)))

/-- Categorical denotation `⟦σ⟧ : 1 ⟶ ⟦Δ⟧` of a well-typed valuation `ValuationTyping σ Δ`. -/
noncomputable def denoteValuation (I : EnumInterpretation S C) {σ : Valuation S Var}
    {Δ : Ctx S Var} (hσ : ValuationTyping σ Δ) : 𝟙_ C ⟶ denoteCtx I Δ :=
  denoteValuationAux I σ Δ (valuationTyping_iff.mp hσ).1

private theorem denoteValuationAux_congr (I : EnumInterpretation S C)
    {σ₁ σ₂ : Valuation S Var} {Δ : Ctx S Var}
    (h₁ : ∀ x a, (x, a) ∈ Δ → ∃ w, σ₁ x = some w ∧ ValTyping [] w a)
    (h₂ : ∀ x a, (x, a) ∈ Δ → ∃ w, σ₂ x = some w ∧ ValTyping [] w a)
    (heq : ∀ p ∈ Δ, σ₁ p.1 = σ₂ p.1) :
    denoteValuationAux I σ₁ Δ h₁ = denoteValuationAux I σ₂ Δ h₂ := by
  induction Δ with
  | nil => rfl
  | cons p Δ ih =>
    rcases p with ⟨x, a⟩
    simp only [denoteValuationAux]
    have hx : σ₁ x = σ₂ x := heq (x, a) List.mem_cons_self
    have hch : (h₁ x a List.mem_cons_self).choose = (h₂ x a List.mem_cons_self).choose :=
      Option.some.inj ((h₁ x a List.mem_cons_self).choose_spec.1.symm.trans
        (hx.trans (h₂ x a List.mem_cons_self).choose_spec.1))
    rw [denoteVal_eq_of_eq I hch _ _, ih _ _ (fun q hq ↦ heq q (List.mem_cons_of_mem _ hq))]

private theorem denoteValuationAux_split (I : EnumInterpretation S C)
    {σ : Valuation S Var} {Δ Δ₁ Δ₂ : Ctx S Var} (hsp : CtxSplit Δ Δ₁ Δ₂)
    (h : ∀ x a, (x, a) ∈ Δ → ∃ w, σ x = some w ∧ ValTyping [] w a) :
    denoteValuationAux I σ Δ h ≫ (ctxSplitIso I hsp).hom =
      (λ_ (𝟙_ C)).inv ≫
        (denoteValuationAux I σ Δ₁ (fun x a hx ↦ h x a ((hsp.mem_iff (x, a)).mpr (.inl hx))) ⊗ₘ
         denoteValuationAux I σ Δ₂ (fun x a hx ↦ h x a ((hsp.mem_iff (x, a)).mpr (.inr hx)))) := by
  induction hsp with
  | nil =>
    rw [ctxSplitIso_nil]
    simp [denoteValuationAux]
  | left p hnot hsp' ih =>
    rcases p with ⟨x, a⟩
    rw [ctxSplitIso_left I (x, a) hnot hsp']
    simp only [denoteValuationAux, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
      Category.assoc]
    rw [← Category.assoc (denoteVal I _ ⊗ₘ _), tensorHom_comp_tensorHom, Category.comp_id, ih]
    set f := denoteVal I (h x a List.mem_cons_self).choose_spec.2
    set u₁ := denoteValuationAux I σ _ _
    set u₂ := denoteValuationAux I σ _ _
    have hnat : (f ⊗ₘ (λ_ (𝟙_ C)).inv ≫ (u₁ ⊗ₘ u₂)) ≫ (α_ _ _ _).inv =
        (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
        ((f ⊗ₘ u₁) ⊗ₘ u₂) := by
      have h1 : f ⊗ₘ (λ_ (𝟙_ C)).inv ≫ (u₁ ⊗ₘ u₂) =
          (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (f ⊗ₘ (u₁ ⊗ₘ u₂)) := by
        rw [tensorHom_comp_tensorHom, Category.id_comp]
      rw [h1, Category.assoc, associator_inv_naturality]
    rw [hnat]
    have hcoh := congrArg (· ≫ ((f ⊗ₘ u₁) ⊗ₘ u₂)) (unit_left_coherence (C := C))
    simpa only [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp] using hcoh
  | right p hnot hsp' ih =>
    rcases p with ⟨x, a⟩
    rw [ctxSplitIso_right I (x, a) hnot hsp']
    simp only [denoteValuationAux, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
      Category.assoc]
    rw [← Category.assoc (denoteVal I _ ⊗ₘ _), tensorHom_comp_tensorHom, Category.comp_id, ih]
    set f := denoteVal I (h x a List.mem_cons_self).choose_spec.2
    set u₁ := denoteValuationAux I σ _ _
    set u₂ := denoteValuationAux I σ _ _
    have h1 : f ⊗ₘ (λ_ (𝟙_ C)).inv ≫ (u₁ ⊗ₘ u₂) =
        (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (f ⊗ₘ (u₁ ⊗ₘ u₂)) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    have hsplit : ((β_ (denoteCtx I []) (𝟙_ C)).hom ≫ (u₁ ⊗ₘ f) ⊗ₘ u₂) =
        ((β_ (𝟙_ C) (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((u₁ ⊗ₘ f) ⊗ₘ u₂) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    rw [h1, Category.assoc, associator_inv_naturality_assoc,
      ← Category.assoc ((f ⊗ₘ u₁) ⊗ₘ u₂), tensorHom_comp_tensorHom,
      braiding_naturality f u₁, Category.comp_id, hsplit,
      Category.assoc, associator_naturality]
    have hcoh := congrArg (· ≫ (u₁ ⊗ₘ (f ⊗ₘ u₂))) (unit_swap_coherence (C := C))
    simpa only [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp] using hcoh

/-- Auxiliary substitution lemma (used to prove `lem:pmsound`, `main.tex:1695-1701`):
substituting a well-typed valuation `σ` into a value `v` corresponds to precomposing `⟦v⟧` with
`⟦σ⟧`. -/
theorem denoteVal_subst (I : EnumInterpretation S C) {Δ : Ctx S Var} {v : Val S Var}
    {a : ValType S} {σ : Valuation S Var}
    (hv : ValTyping Δ v a) (hσ : ValuationTyping σ Δ) :
    denoteVal I (hv.subst hσ) = denoteValuation I hσ ≫ denoteVal I hv := by
  induction hv generalizing σ with
  | const α c =>
    rw [denoteVal_const]
    change denoteVal I (ValTyping.const α c) = 𝟙 (𝟙_ C) ≫ I.const α c
    rw [denoteVal_const, Category.id_comp]
  | var x a =>
    rw [denoteVal_var]
    unfold denoteValuation
    simp only [denoteValuationAux, Category.assoc]
    have hσ' := valuationTyping_iff.mp hσ
    have hw := hσ'.1 x a List.mem_cons_self
    have hsub : (Val.var x).subst σ = hw.choose := by
      calc (Val.var x).subst σ = (σ x).getD (Val.var x) := Val.subst_var σ x
        _ = (some hw.choose).getD (Val.var x) :=
          congrArg (fun o ↦ o.getD (Val.var x)) hw.choose_spec.1
        _ = hw.choose := rfl
    rw [denoteVal_eq_of_eq I hsub _ hw.choose_spec.2]
    have hnat : (denoteVal I hw.choose_spec.2 ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (denoteType I a)).hom =
        (ρ_ (𝟙_ C)).hom ≫ denoteVal I hw.choose_spec.2 := by
      rw [tensorHom_id]
      exact rightUnitor_naturality (denoteVal I hw.choose_spec.2)
    have hlr : (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by monoidal
    rw [hnat, ← Category.assoc, hlr, Category.id_comp]
  | inl hv' ih =>
    rw [denoteVal_eq_of_eq I (Val.subst_inl σ _) ((ValTyping.inl hv').subst hσ)
        (ValTyping.inl (hv'.subst hσ)),
      denoteVal_inl I (hv'.subst hσ), ih hσ, denoteVal_inl I hv', Category.assoc]
  | inr hv' ih =>
    rw [denoteVal_eq_of_eq I (Val.subst_inr σ _) ((ValTyping.inr hv').subst hσ)
        (ValTyping.inr (hv'.subst hσ)),
      denoteVal_inr I (hv'.subst hσ), ih hσ, denoteVal_inr I hv', Category.assoc]
  | @pair Δ Δ₁ Δ₂ v₁ v₂ a b h₁ h₂ hsp ih₁ ih₂ =>
    classical
    have hσ' := valuationTyping_iff.mp hσ
    let σ₁ : Valuation S Var := fun x ↦ if x ∈ Δ₁.map Prod.fst then σ x else none
    let σ₂ : Valuation S Var := fun x ↦ if x ∈ Δ₂.map Prod.fst then σ x else none
    have hσ₁ : ValuationTyping σ₁ Δ₁ := valuationTyping_iff.mpr <| by
      refine ⟨?_, ?_⟩
      · intro x c hmem
        have hxf : x ∈ Δ₁.map Prod.fst := List.mem_map.mpr ⟨(x, c), hmem, rfl⟩
        rcases hσ'.1 x c ((hsp.mem_iff (x, c)).mpr (.inl hmem)) with ⟨w, hw, htw⟩
        exact ⟨w, by simp only [σ₁, hxf, ↓reduceIte, hw], htw⟩
      · intro x hnot
        have hxf : x ∉ Δ₁.map Prod.fst := fun hm ↦ by
          rcases List.mem_map.mp hm with ⟨⟨y, c⟩, hmem, rfl⟩
          exact hnot c hmem
        simp only [σ₁, hxf, ↓reduceIte]
    have hσ₂ : ValuationTyping σ₂ Δ₂ := valuationTyping_iff.mpr <| by
      refine ⟨?_, ?_⟩
      · intro x c hmem
        have hxf : x ∈ Δ₂.map Prod.fst := List.mem_map.mpr ⟨(x, c), hmem, rfl⟩
        rcases hσ'.1 x c ((hsp.mem_iff (x, c)).mpr (.inr hmem)) with ⟨w, hw, htw⟩
        exact ⟨w, by simp only [σ₂, hxf, ↓reduceIte, hw], htw⟩
      · intro x hnot
        have hxf : x ∉ Δ₂.map Prod.fst := fun hm ↦ by
          rcases List.mem_map.mp hm with ⟨⟨y, c⟩, hmem, rfl⟩
          exact hnot c hmem
        simp only [σ₂, hxf, ↓reduceIte]
    have heq₁ : v₁.subst σ = v₁.subst σ₁ := Val.subst_congr fun x hx ↦ by
      have hxf : x ∈ Δ₁.map Prod.fst := h₁.map_fst_perm_freeVars.mem_iff.mpr hx
      simp only [σ₁, hxf, ↓reduceIte]
    have heq₂ : v₂.subst σ = v₂.subst σ₂ := Val.subst_congr fun x hx ↦ by
      have hxf : x ∈ Δ₂.map Prod.fst := h₂.map_fst_perm_freeVars.mem_iff.mpr hx
      simp only [σ₂, hxf, ↓reduceIte]
    have hpair_eq : (Val.pair v₁ v₂).subst σ = Val.pair (v₁.subst σ₁) (v₂.subst σ₂) := by
      rw [Val.subst_pair, heq₁, heq₂]
    rw [denoteVal_eq_of_eq I hpair_eq _ (ValTyping.pair (h₁.subst hσ₁) (h₂.subst hσ₂) .nil),
      denoteVal_pair_closed I (h₁.subst hσ₁) (h₂.subst hσ₂), ih₁ hσ₁, ih₂ hσ₂,
      denoteVal_pair I h₁ h₂ hsp, ← Category.assoc]
    unfold denoteValuation
    rw [denoteValuationAux_split I hsp hσ'.1, Category.assoc, tensorHom_comp_tensorHom]
    congr 1
    congr 1
    · rw [denoteValuationAux_congr I (σ₁ := σ₁) (σ₂ := σ) (valuationTyping_iff.mp hσ₁).1 _
        fun p hp ↦ by
          have hxf : p.1 ∈ Δ₁.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
          simp only [σ₁, hxf, ↓reduceIte]]
    · rw [denoteValuationAux_congr I (σ₁ := σ₂) (σ₂ := σ) (valuationTyping_iff.mp hσ₂).1 _
        fun p hp ↦ by
          have hxf : p.1 ∈ Δ₂.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
          simp only [σ₂, hxf, ↓reduceIte]]

/-- Pattern-matching substitution lemma (`lem:pmsound`, `main.tex:1695-1701`): if
`Δ ⊢_v vᵢ : a`, `Δ ⊢_v vᵢ' : b`, `⊢_v w : a`, and `σ[vᵢ] = w`, then
`⟦σ(vᵢ')⟧ = ⟦vᵢ'⟧ ∘ ⟦vᵢ⟧° ∘ ⟦w⟧`. -/
theorem pattern_matching_substitution (I : EnumInterpretation S C)
    {Δ : Ctx S Var} {vᵢ vᵢ' w : Val S Var} {a b : ValType S} {σ : Valuation S Var}
    (hvᵢ : ValTyping Δ vᵢ a) (hvᵢ' : ValTyping Δ vᵢ' b)
    (hw : ValTyping [] w a) (hm : ValMatch σ vᵢ w) :
    denoteVal I (hvᵢ'.subst (hm.valuationTyping hvᵢ hw)) =
      denoteVal I hw ≫ denoteClause I hvᵢ hvᵢ' := by
  have hσ := hm.valuationTyping hvᵢ hw
  have hw_eq : denoteVal I hw = denoteVal I (hvᵢ.subst hσ) :=
    denoteVal_eq_of_eq I hm.subst_eq.symm hw (hvᵢ.subst hσ)
  rw [denoteClause_eq, denoteVal_subst I hvᵢ' hσ, hw_eq, denoteVal_subst I hvᵢ hσ, Category.assoc,
    ← Category.assoc (denoteVal I hvᵢ), comp_pinv, (denoteVal_total I hvᵢ).eq, Category.id_comp]

/-- Applying a well-typed iso's denotation to a closed value `w` matching clause `(vᵢ, vᵢ')`
selects that clause's denotation (`eq:denproppattern`, `main.tex:1660-1661`). -/
theorem denoteIso_apply_closedVal_eq_clause (I : EnumInterpretation S C)
    {ω : Iso S Var} {Δ : Ctx S Var} {vᵢ vᵢ' w : Val S Var} {a b : ValType S}
    {σ : Valuation S Var}
    (hω : IsoTyping ω a b) (hmem : (vᵢ, vᵢ') ∈ ω.clauses)
    (hvᵢ : ValTyping Δ vᵢ a) (hvᵢ' : ValTyping Δ vᵢ' b)
    (hw : ValTyping [] w a) (hm : ValMatch σ vᵢ w) :
    denoteVal I hw ≫ denoteIso I hω = denoteVal I hw ≫ denoteClause I hvᵢ hvᵢ' := by
  have hω' := isoTyping_iff.mp hω
  rw [denoteIso_eq_sJoin, comp_sJoin]
  refine sJoin_eq_of_mem_of_subset_zero _ ?_ ?_
  · refine ⟨denoteClause I hvᵢ hvᵢ', ?_, rfl⟩
    exact (mem_isoClauseSet_iff I hω _).mpr ⟨(vᵢ, vᵢ'), hmem, Δ, hvᵢ, hvᵢ', rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    rcases (mem_isoClauseSet_iff I hω f).mp hf with ⟨c, hc, Δc, hvc, hvc', rfl⟩
    rcases List.getElem_of_mem hmem with ⟨i, hi, heqi⟩
    rcases List.getElem_of_mem hc with ⟨j, hj, heqj⟩
    by_cases hij : i = j
    · subst hij
      have hceq : (vᵢ, vᵢ') = c := heqi.symm.trans heqj
      subst hceq
      left
      rw [denoteClause_eq_any_ctx I hvc hvc' hvᵢ hvᵢ']
    · right
      have horth_pat : ValOrth c.1 vᵢ := by
        have h1 := (hω'.2 j i hj hi (Ne.symm hij)).1
        rw [heqi, heqj] at h1
        exact h1
      have horth_w : ValOrth c.1 w := horth_pat.of_match_right hm
      have hdisj : DisjointHom (pinv (denoteVal I hw)) (pinv (denoteVal I hvc)) :=
        denoteVal_ortho I hw hvc horth_w.symm
      dsimp only
      rw [denoteClause_eq, ← Category.assoc, comp_pinv_eq_zero_of_codomain_disjoint hdisj,
        zeroHom_comp]

private theorem reduces_app_congr {ω : Iso S Var} {s s' : Term S Var} (h : Reduces s s') :
    Reduces (.app ω s) (.app ω s') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.app hstep)

private theorem denoteTerm_redex (I : EnumInterpretation S C)
    {ω : Iso S Var} {v vᵢ vᵢ' : Val S Var} {a b : ValType S} {σ : Valuation S Var}
    (hω : IsoTyping ω a b) (hv : ValTyping [] v a)
    (hmem : (vᵢ, vᵢ') ∈ ω.clauses) (hm : ValMatch σ vᵢ v)
    (hres : ValTyping [] (vᵢ'.subst σ) b) :
    denoteVal I hv ≫ denoteIso I hω = denoteVal I hres := by
  rcases (isoTyping_iff.mp hω).1 (vᵢ, vᵢ') hmem with ⟨Δ, hvᵢ, hvᵢ'⟩
  rw [denoteIso_apply_closedVal_eq_clause I hω hmem hvᵢ hvᵢ' hv hm,
    ← pattern_matching_substitution I hvᵢ hvᵢ' hv hm]

private theorem denoteIso_apply_unmatched_eq_zero (I : EnumInterpretation S C)
    {ω : Iso S Var} {w : Val S Var} {a b : ValType S}
    (hω : IsoTyping ω a b) (hw : ValTyping [] w a)
    (hnomatch : ∀ c ∈ ω.clauses, ∀ σ, ¬ ValMatch σ c.1 w) :
    denoteVal I hw ≫ denoteIso I hω = zeroHom (𝟙_ C) (denoteType I b) := by
  rw [denoteIso_eq_sJoin, comp_sJoin]
  refine sJoin_eq_zero_of_forall_eq_zero _ ?_
  rintro _ ⟨f, hf, rfl⟩
  rcases (mem_isoClauseSet_iff I hω f).mp hf with ⟨c, hc, Δ, hvc, hvc', rfl⟩
  rcases valMatch_or_valOrth hvc hw with ⟨σ, hm⟩ | horth
  · exact False.elim (hnomatch c hc σ hm)
  · have hdisj : DisjointHom (pinv (denoteVal I hw)) (pinv (denoteVal I hvc)) :=
      denoteVal_ortho I hw hvc horth.symm
    dsimp only
    rw [denoteClause_eq, ← Category.assoc, comp_pinv_eq_zero_of_codomain_disjoint hdisj,
      zeroHom_comp]

private theorem denoteTerm_eval_normal (I : EnumInterpretation S C) :
    ∀ {t : Term S Var} {a : ValType S} (ht : TermTyping t a),
      (∀ v (hv : ValTyping [] v a), Reduces t (.val v) → denoteTerm I ht = denoteVal I hv) ∧
      ((∀ v, ¬ Reduces t (.val v)) → denoteTerm I ht = zeroHom (𝟙_ C) (denoteType I a))
  | .val w, a, ht => by
    have hw : ValTyping [] w a := termTyping_val_inv ht
    constructor
    · intro v hv hred
      have hvw : Term.val v = Term.val w := reduces_val_eq hred
      injection hvw with hvw'
      subst hvw'
      exact denoteTerm_val I hw
    · intro hno
      exact False.elim (hno w .refl)
  | .app ω s, b, ht => by
    have hex := termTyping_app_inv ht
    set a := hex.choose
    have hs : TermTyping s a := hex.choose_spec.1
    have hω : IsoTyping ω a b := hex.choose_spec.2
    have ih := denoteTerm_eval_normal I hs
    have hdef : denoteTerm I ht = denoteTerm I hs ≫ denoteIso I hω := denoteTerm_app_choose I ht
    rcases termination s with ⟨s₀, hs₀_norm, hs₀_red⟩
    have hnorm_s₀ : Relation.Normal Step s₀ := (Relation.normal_iff Step s₀).mpr hs₀_norm
    cases s₀ with
    | val w =>
      have hw : ValTyping [] w a := termTyping_val_inv (subject_reduction_multi hs hs₀_red)
      have hds : denoteTerm I hs = denoteVal I hw := ih.1 w hw hs₀_red
      have hred_app : Reduces (.app ω s) (.app ω (.val w)) := reduces_app_congr hs₀_red
      by_cases hmatch : ∃ c ∈ ω.clauses, ∃ σ, ValMatch σ c.1 w
      · rcases hmatch with ⟨⟨vᵢ, vᵢ'⟩, hmem, σ, hm⟩
        have hstep : Step (.app ω (.val w)) (.val (vᵢ'.subst σ)) := .redex hmem hm
        have hred_val : Reduces (.app ω s) (.val (vᵢ'.subst σ)) := hred_app.tail hstep
        constructor
        · intro v hv hred
          have hveq : Term.val v = Term.val (vᵢ'.subst σ) :=
            reduces_normal_unique ht hred (normal_val v) hred_val (normal_val _)
          injection hveq with hveq'
          subst hveq'
          rw [hdef, hds]
          exact denoteTerm_redex I hω hw hmem hm hv
        · intro hno
          exact False.elim (hno (vᵢ'.subst σ) hred_val)
      · push Not at hmatch
        have hstuck_norm : Relation.Normal Step (.app ω (.val w)) := by
          rw [Relation.normal_iff]
          intro t' hstep
          cases hstep with
          | app hbad => exact not_step_val w _ hbad
          | redex hmem hm => exact hmatch _ hmem _ hm
        constructor
        · intro v _ hred
          have hbad : Term.val v = Term.app ω (.val w) :=
            reduces_normal_unique ht hred (normal_val v) hred_app hstuck_norm
          cases hbad
        · intro _
          rw [hdef, hds]
          exact denoteIso_apply_unmatched_eq_zero I hω hw hmatch
    | app ω' s' =>
      have hno_s : ∀ v, ¬ Reduces s (.val v) := by
        intro v hv
        have hbad : Term.val v = Term.app ω' s' :=
          reduces_normal_unique hs hv (normal_val v) hs₀_red hnorm_s₀
        cases hbad
      have hds : denoteTerm I hs = zeroHom (𝟙_ C) (denoteType I a) := ih.2 hno_s
      have hstuck_norm : Relation.Normal Step (.app ω (.app ω' s')) := by
        rw [Relation.normal_iff]
        intro t' hstep
        cases hstep with
        | app hstep' => exact hs₀_norm _ hstep'
      have hred_app : Reduces (.app ω s) (.app ω (.app ω' s')) := reduces_app_congr hs₀_red
      constructor
      · intro v _ hred
        have hbad : Term.val v = Term.app ω (.app ω' s') :=
          reduces_normal_unique ht hred (normal_val v) hred_app hstuck_norm
        cases hbad
      · intro _
        rw [hdef, hds, zeroHom_comp]

/-- Application equation for `denoteTerm` (`def:deniso`, `main.tex:1262-1266`): for any
well-typed term `t : a` and well-typed iso `ω : a ↔ b`, `⟦ω t⟧ = ⟦ω⟧ ∘ ⟦t⟧` regardless of
the intermediate type derivation. -/
theorem denoteTerm_app (I : EnumInterpretation S C) {ω : Iso S Var} {t : Term S Var}
    {a b : ValType S} (ht : TermTyping t a) (hω : IsoTyping ω a b) :
    denoteTerm I (TermTyping.app ht hω) = denoteTerm I ht ≫ denoteIso I hω := by
  have heval_app := denoteTerm_eval_normal I (TermTyping.app ht hω)
  have heval_t := denoteTerm_eval_normal I ht
  rcases termination t with ⟨t₀, ht₀_norm, ht₀_red⟩
  have hnorm_t₀ : Relation.Normal Step t₀ := (Relation.normal_iff Step t₀).mpr ht₀_norm
  cases t₀ with
  | val w =>
    have hw : ValTyping [] w a := termTyping_val_inv (subject_reduction_multi ht ht₀_red)
    rw [heval_t.1 w hw ht₀_red]
    have hred_app : Reduces (.app ω t) (.app ω (.val w)) := reduces_app_congr ht₀_red
    by_cases hmatch : ∃ c ∈ ω.clauses, ∃ σ, ValMatch σ c.1 w
    · rcases hmatch with ⟨⟨vᵢ, vᵢ'⟩, hmem, σ, hm⟩
      have hred_val : Reduces (.app ω t) (.val (vᵢ'.subst σ)) :=
        hred_app.tail (.redex hmem hm)
      have hres : ValTyping [] (vᵢ'.subst σ) b :=
        termTyping_val_inv (subject_reduction_multi (TermTyping.app ht hω) hred_val)
      rw [heval_app.1 _ hres hred_val, denoteTerm_redex I hω hw hmem hm hres]
    · push Not at hmatch
      have hstuck_norm : Relation.Normal Step (.app ω (.val w)) := by
        rw [Relation.normal_iff]
        intro u hstep
        cases hstep with
        | app hbad => exact not_step_val w _ hbad
        | redex hmem hm => exact hmatch _ hmem _ hm
      have hno : ∀ v, ¬ Reduces (.app ω t) (.val v) := by
        intro v hv
        have hbad : Term.val v = Term.app ω (.val w) :=
          reduces_normal_unique (TermTyping.app ht hω) hv (normal_val v) hred_app hstuck_norm
        cases hbad
      rw [heval_app.2 hno, denoteIso_apply_unmatched_eq_zero I hω hw hmatch]
  | app ω' s' =>
    have hno_t : ∀ v, ¬ Reduces t (.val v) := by
      intro v hv
      have hbad : Term.val v = Term.app ω' s' :=
        reduces_normal_unique ht hv (normal_val v) ht₀_red hnorm_t₀
      cases hbad
    have hred_app : Reduces (.app ω t) (.app ω (.app ω' s')) := reduces_app_congr ht₀_red
    have hstuck_norm : Relation.Normal Step (.app ω (.app ω' s')) := by
      rw [Relation.normal_iff]
      intro u hstep
      cases hstep with
      | app hstep' => exact ht₀_norm _ hstep'
    have hno_app : ∀ v, ¬ Reduces (.app ω t) (.val v) := by
      intro v hv
      have hbad : Term.val v = Term.app ω (.app ω' s') :=
        reduces_normal_unique (TermTyping.app ht hω) hv (normal_val v) hred_app hstuck_norm
      cases hbad
    rw [heval_app.2 hno_app, heval_t.2 hno_t, zeroHom_comp]

/-- Soundness (`cor:directsound`, `main.tex:1787-1789`): if `t → t'` for closed well-typed
terms, then `⟦t⟧ = ⟦t'⟧`. -/
theorem soundness (I : EnumInterpretation S C) {t t' : Term S Var} {a : ValType S}
    (ht : TermTyping t a) (ht' : TermTyping t' a) (hstep : Step t t') :
    denoteTerm I ht = denoteTerm I ht' := by
  have he₁ := denoteTerm_eval_normal I ht
  have he₂ := denoteTerm_eval_normal I ht'
  rcases termination t' with ⟨t₀, ht₀_norm, ht₀_red⟩
  have hnorm_t₀ : Relation.Normal Step t₀ := (Relation.normal_iff Step t₀).mpr ht₀_norm
  have ht_red : Reduces t t₀ := Relation.ReflTransGen.head hstep ht₀_red
  cases t₀ with
  | val v =>
    have hv : ValTyping [] v a := termTyping_val_inv (subject_reduction_multi ht' ht₀_red)
    rw [he₁.1 v hv ht_red, he₂.1 v hv ht₀_red]
  | app ω' s' =>
    have hno₁ : ∀ v, ¬ Reduces t (.val v) := by
      intro v hv
      have hbad : Term.val v = Term.app ω' s' :=
        reduces_normal_unique ht hv (normal_val v) ht_red hnorm_t₀
      cases hbad
    have hno₂ : ∀ v, ¬ Reduces t' (.val v) := by
      intro v hv
      have hbad : Term.val v = Term.app ω' s' :=
        reduces_normal_unique ht' hv (normal_val v) ht₀_red hnorm_t₀
      cases hbad
    rw [he₁.2 hno₁, he₂.2 hno₂]

/-- Multi-step soundness: if `t →* t'` for closed well-typed terms, then `⟦t⟧ = ⟦t'⟧`. -/
theorem soundness_multi (I : EnumInterpretation S C) {t t' : Term S Var} {a : ValType S}
    (ht : TermTyping t a) (ht' : TermTyping t' a) (hred : Reduces t t') :
    denoteTerm I ht = denoteTerm I ht' := by
  induction hred with
  | refl => rfl
  | tail hred₁ hstep ih =>
    have hmid := subject_reduction_multi ht hred₁
    exact (ih hmid).trans (soundness I hmid ht' hstep)

/-- If a closed well-typed term does not reduce to any value (gets stuck), its denotation is
`zeroHom`. -/
theorem denoteTerm_eq_zero_of_no_val (I : EnumInterpretation S C) {t : Term S Var}
    {a : ValType S} (ht : TermTyping t a) (hno : ∀ v, ¬ Reduces t (.val v)) :
    denoteTerm I ht = zeroHom (𝟙_ C) (denoteType I a) :=
  (denoteTerm_eval_normal I ht).2 hno

/-- In any non-degenerate join inverse rig category (`𝟙 1 ≠ 0`), every closed well-typed
value has a nonzero denotation. -/
theorem denoteVal_ne_zero (I : EnumInterpretation S C) {v : Val S Var} {a : ValType S}
    (hv : ValTyping [] v a) (hne : 𝟙 (𝟙_ C) ≠ zeroHom (𝟙_ C) (𝟙_ C)) :
    denoteVal I hv ≠ zeroHom (𝟙_ C) (denoteType I a) := by
  intro hz
  apply hne
  calc 𝟙 (𝟙_ C)
      = res (denoteVal I hv) := (denoteVal_total I hv).eq.symm
    _ = res (zeroHom (𝟙_ C) (denoteType I a)) := by rw [hz]
    _ = zeroHom (𝟙_ C) (𝟙_ C) := res_zeroHom _ _

/-- Closed-value injectivity (used to prove `th:adeq`, `main.tex:1803-1807`): in any
non-degenerate join inverse rig category (`𝟙 1 ≠ 0`), closed well-typed values with equal
denotations are syntactically equal. -/
theorem values_adequacy (I : EnumInterpretation S C) {v₁ v₂ : Val S Var} {a : ValType S}
    (h₁ : ValTyping [] v₁ a) (h₂ : ValTyping [] v₂ a)
    (hne : 𝟙 (𝟙_ C) ≠ zeroHom (𝟙_ C) (𝟙_ C))
    (heq : denoteVal I h₁ = denoteVal I h₂) : v₁ = v₂ := by
  rcases closed_val_eq_or_orth h₁ h₂ with rfl | horth
  · rfl
  · exfalso
    apply hne
    have hdisj := denoteVal_ortho I h₁ h₂ horth
    rw [← heq] at hdisj
    have h0 : denoteVal I h₁ ≫ pinv (denoteVal I h₁) = zeroHom (𝟙_ C) (𝟙_ C) :=
      comp_pinv_eq_zero_of_codomain_disjoint hdisj
    rw [comp_pinv, (denoteVal_total I h₁).eq] at h0
    exact h0

/-- Adequacy (`th:adeq`, `main.tex:1803-1807`, Kleene partial equivalence form): in any
non-degenerate join inverse rig category (`𝟙 1 ≠ 0`), two closed well-typed terms of the same
type have equal denotations iff they are operationally equivalent (`OpEquiv t₁ t₂`). -/
theorem adequacy (I : EnumInterpretation S C) {t₁ t₂ : Term S Var} {a : ValType S}
    (h₁ : TermTyping t₁ a) (h₂ : TermTyping t₂ a)
    (hne : 𝟙 (𝟙_ C) ≠ zeroHom (𝟙_ C) (𝟙_ C)) :
    OpEquiv t₁ t₂ ↔ denoteTerm I h₁ = denoteTerm I h₂ := by
  rw [opEquiv_iff]
  have he₁ := denoteTerm_eval_normal I h₁
  have he₂ := denoteTerm_eval_normal I h₂
  rcases termination t₁ with ⟨n₁, hn₁, hr₁⟩
  rcases termination t₂ with ⟨n₂, hn₂, hr₂⟩
  have hnorm₁ : Relation.Normal Step n₁ := (Relation.normal_iff Step n₁).mpr hn₁
  have hnorm₂ : Relation.Normal Step n₂ := (Relation.normal_iff Step n₂).mpr hn₂
  constructor
  · intro hop
    cases n₁ with
    | val v₁ =>
      have hv₁ : ValTyping [] v₁ a := termTyping_val_inv (subject_reduction_multi h₁ hr₁)
      have hr₂' : Reduces t₂ (.val v₁) := (hop v₁).mp hr₁
      rw [he₁.1 v₁ hv₁ hr₁, he₂.1 v₁ hv₁ hr₂']
    | app ω₁ s₁ =>
      have hno₁ : ∀ v, ¬ Reduces t₁ (.val v) := by
        intro v hv
        have hbad : Term.val v = Term.app ω₁ s₁ :=
          reduces_normal_unique h₁ hv (normal_val v) hr₁ hnorm₁
        cases hbad
      have hno₂ : ∀ v, ¬ Reduces t₂ (.val v) := fun v hv ↦ hno₁ v ((hop v).mpr hv)
      rw [he₁.2 hno₁, he₂.2 hno₂]
  · intro hden
    cases n₁ with
    | val v₁ =>
      have hv₁ : ValTyping [] v₁ a := termTyping_val_inv (subject_reduction_multi h₁ hr₁)
      cases n₂ with
      | val v₂ =>
        have hv₂ : ValTyping [] v₂ a := termTyping_val_inv (subject_reduction_multi h₂ hr₂)
        rw [he₁.1 v₁ hv₁ hr₁, he₂.1 v₂ hv₂ hr₂] at hden
        have hveq : v₁ = v₂ := values_adequacy I hv₁ hv₂ hne hden
        subst hveq
        intro v
        constructor
        · intro hr
          have heq : Term.val v = Term.val v₁ :=
            reduces_normal_unique h₁ hr (normal_val v) hr₁ (normal_val v₁)
          injection heq with heq'
          subst heq'
          exact hr₂
        · intro hr
          have heq : Term.val v = Term.val v₁ :=
            reduces_normal_unique h₂ hr (normal_val v) hr₂ (normal_val v₁)
          injection heq with heq'
          subst heq'
          exact hr₁
      | app ω₂ s₂ =>
        have hno₂ : ∀ v, ¬ Reduces t₂ (.val v) := by
          intro v hv
          have hbad : Term.val v = Term.app ω₂ s₂ :=
            reduces_normal_unique h₂ hv (normal_val v) hr₂ hnorm₂
          cases hbad
        rw [he₁.1 v₁ hv₁ hr₁, he₂.2 hno₂] at hden
        exact False.elim (denoteVal_ne_zero I hv₁ hne hden)
    | app ω₁ s₁ =>
      have hno₁ : ∀ v, ¬ Reduces t₁ (.val v) := by
        intro v hv
        have hbad : Term.val v = Term.app ω₁ s₁ :=
          reduces_normal_unique h₁ hv (normal_val v) hr₁ hnorm₁
        cases hbad
      cases n₂ with
      | val v₂ =>
        have hv₂ : ValTyping [] v₂ a := termTyping_val_inv (subject_reduction_multi h₂ hr₂)
        rw [he₁.2 hno₁, he₂.1 v₂ hv₂ hr₂] at hden
        exact False.elim (denoteVal_ne_zero I hv₂ hne hden.symm)
      | app ω₂ s₂ =>
        have hno₂ : ∀ v, ¬ Reduces t₂ (.val v) := by
          intro v hv
          have hbad : Term.val v = Term.app ω₂ s₂ :=
            reduces_normal_unique h₂ hv (normal_val v) hr₂ hnorm₂
          cases hbad
        intro v
        exact ⟨fun h ↦ False.elim (hno₁ v h), fun h ↦ False.elim (hno₂ v h)⟩

/-- Convergent literal adequacy (`th:adeq`, `def:opeq`, `main.tex:1798-1807`): whenever at
least one of `t₁, t₂` reduces to a value and `𝟙 1 ≠ 0`, literal `OpEquivLiteral t₁ t₂`
holds iff `⟦t₁⟧ = ⟦t₂⟧`. -/
theorem adequacy_of_reduces_to_val (I : EnumInterpretation S C) {t₁ t₂ : Term S Var}
    {a : ValType S} (h₁ : TermTyping t₁ a) (h₂ : TermTyping t₂ a)
    (hne : 𝟙 (𝟙_ C) ≠ zeroHom (𝟙_ C) (𝟙_ C))
    (hconv : (∃ v, Reduces t₁ (.val v)) ∨ (∃ v, Reduces t₂ (.val v))) :
    OpEquivLiteral t₁ t₂ ↔ denoteTerm I h₁ = denoteTerm I h₂ := by
  rw [← adequacy I h₁ h₂ hne, opEquivLiteral_iff, opEquiv_iff]
  constructor
  · rintro ⟨v, hr₁, hr₂⟩ w
    constructor
    · intro h
      have heq : Term.val w = Term.val v :=
        reduces_normal_unique h₁ h (normal_val w) hr₁ (normal_val v)
      injection heq with heq'
      subst heq'
      exact hr₂
    · intro h
      have heq : Term.val w = Term.val v :=
        reduces_normal_unique h₂ h (normal_val w) hr₂ (normal_val v)
      injection heq with heq'
      subst heq'
      exact hr₁
  · intro hop
    rcases hconv with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact ⟨v, hv, (hop v).mp hv⟩
    · exact ⟨v, (hop v).mpr hv, hv⟩

end Adequacy

end Papers.arxiv_2109_05837

end
