module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bisping, Luisa Montanari, "A Game
   Characterization for Contrasimilarity", arXiv:2108.10492, https://arxiv.org/abs/2108.10492,
   DOI: https://doi.org/10.4204/EPTCS.339.5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Papers.arxiv_2108_10492.Transitions

/-!
# Weak Simulation, Contrasimulation, and Relationship to Bisimilarity

This module formalizes Section 2 of Bisping & Montanari,
*A Game Characterization for Contrasimilarity* (`arXiv:2108.10492`), reusing
`Cslib.LTS.IsSimulation`, `Cslib.LTS.Similarity`, `Cslib.LTS.IsHomBisimulation`,
`Cslib.LTS.HomBisimilarity`, `Cslib.LTS.IsHomWeakBisimulation`, and
`Cslib.LTS.HomWeakBisimilarity`.

## Main definitions

- `IsWeakSimulation`, `WeakSimPreorder`, `WeakSimilar`: Definition 3.
- `IsContrasimulation`, `ContrasimPreorder`, `Contrasimilar`: Definition 4.

## Main results

- `isWeakSimulation_iff_word`: word-step characterization of weak simulation (Section 2.2,
  `Weak_Relations.weak_sim_word`).
- `IsContrasimulation.interleavedComp`, `ContrasimPreorder.trans`, `ContrasimPreorder.refl`,
  `ContrasimPreorder.of_τSTr`, `ContrasimPreorder.isContrasimulation`,
  `ContrasimPreorder.isGreatest`: preorder properties of `⪯_C` (Section 2.2).
- `IsContrasimulation.isWeakSimulation_of_symm` and
  `IsContrasimulation.homWeakBisimilarity_of_symm`: symmetric contrasimulations are weak
  simulations and imply weak bisimilarity (Section 2.3, `symm_contrasim_is_weak_bisim`).
- `IsContrasimulation.coupled`: coupling property of contrasimulations (Section 2.3,
  `contrasim_coupled`).
- `IsContrasimulation.symm_of_no_tau`, `IsContrasimulation.isHomBisimulation_of_no_tau`,
  `contrasimPreorder_eq_homWeakBisimilarity_of_no_tau`, and
  `contrasimPreorder_eq_homBisimilarity_of_no_tau`: collapse of contrasimilarity to strong and
  weak bisimilarity on `τ`-free systems (Section 2.3).
-/

public section

namespace Papers.arxiv_2108_10492

open Cslib Cslib.LTS

universe u v

section WeakSimulation

variable {State : Type u} {Label : Type v} [HasTau Label]

/-- A relation `R` is a weak simulation on `lts` if every strong transition `p →α p'` from
`(p, q) ∈ R` can be matched by a weak transition `q =α̂=> q'` with `(p', q') ∈ R`
(Definition 3). Directly recalls `Cslib.LTS.IsSimulation`. -/
abbrev IsWeakSimulation (lts : LTS State Label) (R : State → State → Prop) : Prop :=
  IsSimulation lts lts.saturate R

/-- The weak simulation preorder `p ⪯_WS q` (Definition 3).
Directly recalls `Cslib.LTS.Similarity`. -/
abbrev WeakSimPreorder (lts : LTS State Label) : State → State → Prop :=
  Similarity lts lts.saturate

/-- Weak similarity `p ~_WS q`, i.e., mutual weak simulation `p ⪯_WS q ∧ q ⪯_WS p`
(Definition 3). -/
def WeakSimilar (lts : LTS State Label) (p q : State) : Prop :=
  WeakSimPreorder lts p q ∧ WeakSimPreorder lts q p

/-- Characterization of `WeakSimilar`. -/
theorem weakSimilar_iff {lts : LTS State Label} {p q : State} :
    WeakSimilar lts p q ↔ WeakSimPreorder lts p q ∧ WeakSimPreorder lts q p :=
  Iff.rfl

/-- Left projection of `WeakSimilar`. -/
theorem WeakSimilar.left {lts : LTS State Label} {p q : State} (h : WeakSimilar lts p q) :
    WeakSimPreorder lts p q := h.1

/-- Right projection of `WeakSimilar`. -/
theorem WeakSimilar.right {lts : LTS State Label} {p q : State} (h : WeakSimilar lts p q) :
    WeakSimPreorder lts q p := h.2

/-- Weak bisimilarity (`Cslib.LTS.HomWeakBisimilarity`) is equivalent to being related by a
symmetric weak simulation (Definition 3). -/
theorem homWeakBisimilarity_iff_exists_symm_weakSim {lts : LTS State Label} {p q : State} :
    HomWeakBisimilarity lts p q ↔
      ∃ R, R p q ∧ Std.Symm R ∧ IsWeakSimulation lts R := by
  constructor
  · intro h
    refine ⟨HomWeakBisimilarity lts, h, ⟨fun _ _ hxy ↦ WeakBisimilarity.symm hxy⟩, ?_⟩
    have hwb : IsHomWeakBisimulation lts (HomWeakBisimilarity lts) :=
      Bisimilarity.isBisimulation lts.saturate lts.saturate
    exact (isWeakBisimulation_iff_isSWBisimulation.mp hwb).isSimulation
  · rintro ⟨R, hpq, hsymm, hsim⟩
    refine ⟨R, hpq, isWeakBisimulation_iff_isSWBisimulation.mpr ?_⟩
    rw [IsSWBisimulation.iff_isSimulation]
    refine ⟨hsim, ?_⟩
    intro s₁ s₂ hrel μ s₁' htr
    obtain ⟨s₂', hstr, hr'⟩ := hsim (hsymm.symm _ _ hrel) μ s₁' htr
    exact ⟨s₂', hstr, hsymm.symm _ _ hr'⟩

/-- Weak bisimilarity implies weak similarity (Definition 3). -/
theorem homWeakBisimilarity_imp_weakSimilar {lts : LTS State Label} {p q : State}
    (h : HomWeakBisimilarity lts p q) : WeakSimilar lts p q := by
  obtain ⟨R, hpq, hsymm, hsim⟩ := homWeakBisimilarity_iff_exists_symm_weakSim.mp h
  exact ⟨⟨R, hpq, hsim⟩, ⟨R, hsymm.symm _ _ hpq, hsim⟩⟩

/-- Word-step characterization of weak simulations (Section 2.2, `Weak_Relations.weak_sim_word`):
`R` is a weak simulation if and only if for all `(p, q) ∈ R`, `w ∈ Act*`, and `p =w=> p'`,
there exists `q'` with `q =w=> q'` and `(p', q') ∈ R`. -/
theorem isWeakSimulation_iff_word {lts : LTS State Label} {R : State → State → Prop} :
    IsWeakSimulation lts R ↔
      ∀ ⦃p q⦄, R p q → ∀ (w : List (VisibleAction Label)) (p' : State),
        WeakWordStep lts p w p' → ∃ q', WeakWordStep lts q w q' ∧ R p' q' := by
  constructor
  · intro hR p q hpq w
    induction w generalizing p q with
    | nil =>
      intro p' hp'
      obtain ⟨q', hq', hr'⟩ :=
        IsSimulation.follow_internal hR hpq (weakWordStep_nil_iff.mp hp')
      exact ⟨q', weakWordStep_nil_iff.mpr hq', hr'⟩
    | cons a w ih =>
      intro p' hp'
      obtain ⟨p₁, hstr, hrest⟩ := weakWordStep_cons_iff.mp hp'
      have hsat := IsSimulation.isSimulation_saturate_left hR
      obtain ⟨q₁, hq₁, hr₁⟩ := hsat hpq a.1 p₁ hstr
      obtain ⟨q', hq', hr'⟩ := ih hr₁ p' hrest
      exact ⟨q', weakWordStep_cons_iff.mpr ⟨q₁, hq₁, hq'⟩, hr'⟩
  · intro hword p q hpq α p' htr
    by_cases hα : α = HasTau.τ
    · subst hα
      have hw : WeakWordStep lts p [] p' :=
        weakWordStep_nil_iff.mpr (Relation.ReflTransGen.single htr)
      obtain ⟨q', hq', hr'⟩ := hword hpq [] p' hw
      exact ⟨q', (lts.sTr_τSTr_iff).mpr (weakWordStep_nil_iff.mp hq'), hr'⟩
    · have hw : WeakWordStep lts p [⟨α, hα⟩] p' :=
        weakWordStep_singleton_iff.mpr (STr.single htr)
      obtain ⟨q', hq', hr'⟩ := hword hpq [⟨α, hα⟩] p' hw
      exact ⟨q', weakWordStep_singleton_iff.mp hq', hr'⟩

end WeakSimulation

section Contrasimulation

variable {State : Type u} {Label : Type v} [HasTau Label]

/-- A relation `R` is a contrasimulation if for every `(p, q) ∈ R`, visible word `w ∈ Act*`,
and weak word step `p =w=> p'`, there exists `q'` with `q =w=> q'` and `(q', p') ∈ R`
(Definition 4). -/
def IsContrasimulation (lts : LTS State Label) (R : State → State → Prop) : Prop :=
  ∀ ⦃p q⦄, R p q → ∀ (w : List (VisibleAction Label)) (p' : State),
    WeakWordStep lts p w p' → ∃ q', WeakWordStep lts q w q' ∧ R q' p'

/-- The contrasimulation preorder `p ⪯_C q`: there exists a contrasimulation relating `p` and `q`
(Definition 4). -/
def ContrasimPreorder (lts : LTS State Label) (p q : State) : Prop :=
  ∃ R : State → State → Prop, R p q ∧ IsContrasimulation lts R

/-- Contrasimilarity `p ~_C q`: mutual contrasimulation preorder `p ⪯_C q ∧ q ⪯_C p`
(Definition 4). -/
def Contrasimilar (lts : LTS State Label) (p q : State) : Prop :=
  ContrasimPreorder lts p q ∧ ContrasimPreorder lts q p

/-- Eliminator for `IsContrasimulation`. -/
theorem IsContrasimulation.step {lts : LTS State Label} {R : State → State → Prop}
    (hR : IsContrasimulation lts R) {p q : State} (hpq : R p q)
    (w : List (VisibleAction Label)) (p' : State) (hp' : WeakWordStep lts p w p') :
    ∃ q', WeakWordStep lts q w q' ∧ R q' p' :=
  hR hpq w p' hp'

/-- Constructor for `IsContrasimulation`. -/
theorem isContrasimulation_iff {lts : LTS State Label} {R : State → State → Prop} :
    IsContrasimulation lts R ↔
      ∀ ⦃p q⦄, R p q → ∀ (w : List (VisibleAction Label)) (p' : State),
        WeakWordStep lts p w p' → ∃ q', WeakWordStep lts q w q' ∧ R q' p' :=
  Iff.rfl

/-- Constructor for `ContrasimPreorder`. -/
theorem ContrasimPreorder.mk {lts : LTS State Label} {p q : State}
    (R : State → State → Prop) (hpq : R p q) (hR : IsContrasimulation lts R) :
    ContrasimPreorder lts p q :=
  ⟨R, hpq, hR⟩

/-- Characterization of `ContrasimPreorder`. -/
theorem contrasimPreorder_iff {lts : LTS State Label} {p q : State} :
    ContrasimPreorder lts p q ↔ ∃ R : State → State → Prop, R p q ∧ IsContrasimulation lts R :=
  Iff.rfl

/-- Characterization of `Contrasimilar`. -/
theorem contrasimilar_iff {lts : LTS State Label} {p q : State} :
    Contrasimilar lts p q ↔ ContrasimPreorder lts p q ∧ ContrasimPreorder lts q p :=
  Iff.rfl

/-- Constructor for `Contrasimilar`. -/
theorem Contrasimilar.mk {lts : LTS State Label} {p q : State}
    (h₁ : ContrasimPreorder lts p q) (h₂ : ContrasimPreorder lts q p) :
    Contrasimilar lts p q :=
  ⟨h₁, h₂⟩

/-- Left projection of `Contrasimilar`. -/
theorem Contrasimilar.left {lts : LTS State Label} {p q : State} (h : Contrasimilar lts p q) :
    ContrasimPreorder lts p q := h.1

/-- Right projection of `Contrasimilar`. -/
theorem Contrasimilar.right {lts : LTS State Label} {p q : State} (h : Contrasimilar lts p q) :
    ContrasimPreorder lts q p := h.2

/-- Interleaved concatenation `(R₁ ∘ R₂) ∪ (R₂ ∘ R₁)` of two contrasimulations is a
contrasimulation (Section 2.2, `Contrasimulation.contrasim_trans_constructive`). -/
theorem IsContrasimulation.interleavedComp {lts : LTS State Label}
    {R₁ R₂ : State → State → Prop}
    (h₁ : IsContrasimulation lts R₁) (h₂ : IsContrasimulation lts R₂) :
    IsContrasimulation lts (fun p r ↦ Relation.Comp R₁ R₂ p r ∨ Relation.Comp R₂ R₁ p r) := by
  rintro p r (⟨q, hpq, hqr⟩ | ⟨q, hpq, hqr⟩) w p' hp'
  · obtain ⟨q', hq', hq'p'⟩ := h₁ hpq w p' hp'
    obtain ⟨r', hr', hr'q'⟩ := h₂ hqr w q' hq'
    exact ⟨r', hr', Or.inr ⟨q', hr'q', hq'p'⟩⟩
  · obtain ⟨q', hq', hq'p'⟩ := h₂ hpq w p' hp'
    obtain ⟨r', hr', hr'q'⟩ := h₁ hqr w q' hq'
    exact ⟨r', hr', Or.inl ⟨q', hr'q', hq'p'⟩⟩

/-- Transitivity of the contrasimulation preorder `⪯_C` (Section 2.2, `contrasim_trans`). -/
theorem ContrasimPreorder.trans {lts : LTS State Label} {p q r : State}
    (h₁ : ContrasimPreorder lts p q) (h₂ : ContrasimPreorder lts q r) :
    ContrasimPreorder lts p r := by
  obtain ⟨R₁, hpq, hR₁⟩ := h₁
  obtain ⟨R₂, hqr, hR₂⟩ := h₂
  exact ⟨_, Or.inl ⟨q, hpq, hqr⟩, hR₁.interleavedComp hR₂⟩

/-- If `p ⇒ p'`, then `p' ⪯_C p` (Section 2.2, `contrasim_tau_step`). -/
theorem ContrasimPreorder.of_τSTr {lts : LTS State Label} {p p' : State}
    (h : lts.τSTr p p') : ContrasimPreorder lts p' p := by
  refine ⟨fun x y ↦ x = y ∨ (x = p' ∧ y = p), Or.inr ⟨rfl, rfl⟩, ?_⟩
  rintro x y (rfl | ⟨rfl, rfl⟩) w x' hx'
  · exact ⟨x', hx', Or.inl rfl⟩
  · exact ⟨x', hx'.of_τSTr_left h, Or.inl rfl⟩

/-- Reflexivity of the contrasimulation preorder `⪯_C` (Section 2.2, `contrasim_refl`). -/
theorem ContrasimPreorder.refl {lts : LTS State Label} (p : State) :
    ContrasimPreorder lts p p :=
  ContrasimPreorder.of_τSTr .refl

/-- The contrasimulation preorder `⪯_C` is itself a contrasimulation
(Section 2.2, `contrasim_preorder_is_contrasim`). -/
theorem ContrasimPreorder.isContrasimulation (lts : LTS State Label) :
    IsContrasimulation lts (ContrasimPreorder lts) := by
  rintro p q ⟨R, hpq, hR⟩ w p' hp'
  obtain ⟨q', hq', hr'⟩ := hR hpq w p' hp'
  exact ⟨q', hq', ⟨R, hr', hR⟩⟩

/-- The contrasimulation preorder `⪯_C` is the greatest contrasimulation
(Section 2.2, `contrasim_preorder_is_greatest`). -/
theorem ContrasimPreorder.isGreatest {lts : LTS State Label} {R : State → State → Prop}
    (hR : IsContrasimulation lts R) : ∀ ⦃p q⦄, R p q → ContrasimPreorder lts p q :=
  fun _ _ hpq ↦ ⟨R, hpq, hR⟩

/-- Contrasimilarity `~_C` is an equivalence relation. -/
theorem Contrasimilar.equivalence (lts : LTS State Label) :
    Equivalence (Contrasimilar lts) where
  refl p := ⟨ContrasimPreorder.refl p, ContrasimPreorder.refl p⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-! ### Relationship Between Contrasimilarity and Bisimilarity (Section 2.3) -/

/-- Bisimulation characterization (Section 2.3, `symm_contrasim_is_weak_bisim`):
every symmetric contrasimulation is a weak simulation. -/
theorem IsContrasimulation.isWeakSimulation_of_symm {lts : LTS State Label}
    {R : State → State → Prop} (hR : IsContrasimulation lts R) (hsymm : Std.Symm R) :
    IsWeakSimulation lts R := by
  rw [isWeakSimulation_iff_word]
  intro p q hpq w p' hp'
  obtain ⟨q', hq', hr'⟩ := hR hpq w p' hp'
  exact ⟨q', hq', hsymm.symm _ _ hr'⟩

/-- Every pair in a symmetric contrasimulation is weakly bisimilar
(Section 2.3, `symm_contrasim_is_weak_bisim`). -/
theorem IsContrasimulation.homWeakBisimilarity_of_symm {lts : LTS State Label}
    {R : State → State → Prop} (hR : IsContrasimulation lts R) (hsymm : Std.Symm R)
    {p q : State} (hpq : R p q) : HomWeakBisimilarity lts p q :=
  homWeakBisimilarity_iff_exists_symm_weakSim.mpr
    ⟨R, hpq, hsymm, hR.isWeakSimulation_of_symm hsymm⟩

/-- Weak bisimilarity implies the contrasimulation preorder (and hence contrasimilarity). -/
theorem homWeakBisimilarity_imp_contrasimPreorder {lts : LTS State Label} {p q : State}
    (h : HomWeakBisimilarity lts p q) : ContrasimPreorder lts p q := by
  obtain ⟨R, hpq, hsymm, hsim⟩ := homWeakBisimilarity_iff_exists_symm_weakSim.mp h
  refine ⟨R, hpq, ?_⟩
  intro x y hxy w x' hx'
  obtain ⟨y', hy', hr'⟩ := isWeakSimulation_iff_word.mp hsim hxy w x' hx'
  exact ⟨y', hy', hsymm.symm _ _ hr'⟩

/-- Coupling property (Section 2.3, `contrasim_coupled`): if `R` is a contrasimulation and
`(p, q) ∈ R`, then there exists `q'` with `q ⇒ q'` and `(q', p) ∈ R`. -/
theorem IsContrasimulation.coupled {lts : LTS State Label} {R : State → State → Prop}
    (hR : IsContrasimulation lts R) {p q : State} (hpq : R p q) :
    ∃ q', lts.τSTr q q' ∧ R q' p := by
  obtain ⟨q', hq', hr'⟩ := hR hpq [] p (WeakWordStep.refl lts p)
  exact ⟨q', weakWordStep_nil_iff.mp hq', hr'⟩

/-- In a `τ`-free LTS, internal reachability collapses to equality. -/
private theorem τSTr_eq_of_no_tau {lts : LTS State Label}
    (hnoτ : ∀ x y, ¬lts.Tr x HasTau.τ y) {p q : State} (h : lts.τSTr p q) : p = q := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact heq
  | inr hstep =>
    obtain ⟨_, htr, _⟩ := hstep
    exact absurd htr (hnoτ _ _)

/-- Contra/Bi-simulation part 1 (Section 2.3):
if `lts` has no `τ`-steps, every contrasimulation is symmetric. -/
theorem IsContrasimulation.symm_of_no_tau {lts : LTS State Label}
    (hnoτ : ∀ x y, ¬lts.Tr x HasTau.τ y) {R : State → State → Prop}
    (hR : IsContrasimulation lts R) : Std.Symm R := by
  refine ⟨fun p q hpq ↦ ?_⟩
  obtain ⟨q', hq', hr'⟩ := hR.coupled hpq
  rwa [τSTr_eq_of_no_tau hnoτ hq']

/-- Contra/Bi-simulation part 2 (Section 2.3):
if `lts` has no `τ`-steps, every contrasimulation is a strong bisimulation. -/
theorem IsContrasimulation.isHomBisimulation_of_no_tau {lts : LTS State Label}
    (hnoτ : ∀ x y, ¬lts.Tr x HasTau.τ y) {R : State → State → Prop}
    (hR : IsContrasimulation lts R) : IsHomBisimulation lts R := by
  have hsymm : Std.Symm R := hR.symm_of_no_tau hnoτ
  have hws : IsWeakSimulation lts R := hR.isWeakSimulation_of_symm hsymm
  have hstep : ∀ ⦃x y⦄, R x y → ∀ α x', lts.Tr x α x' → ∃ y', lts.Tr y α y' ∧ R x' y' := by
    intro x y hxy α x' htr
    obtain ⟨y', hstr, hr'⟩ := hws hxy α x' htr
    cases hstr with
    | refl => exact absurd htr (hnoτ _ _)
    | tr hτ₁ htr' hτ₂ =>
      rw [← τSTr_eq_of_no_tau hnoτ hτ₁, τSTr_eq_of_no_tau hnoτ hτ₂] at htr'
      exact ⟨y', htr', hr'⟩
  intro x y hxy α
  refine ⟨fun x' hx' ↦ hstep hxy α x' hx', fun y' hy' ↦ ?_⟩
  obtain ⟨x', hx', hr'⟩ := hstep (hsymm.symm _ _ hxy) α y' hy'
  exact ⟨x', hx', hsymm.symm _ _ hr'⟩

/-- On a `τ`-free LTS, the contrasimulation preorder coincides with strong bisimilarity
(Section 2.3, consequence of `\label{lem:contrasim-weakest-bisim}`). -/
theorem contrasimPreorder_eq_homBisimilarity_of_no_tau {lts : LTS State Label}
    (hnoτ : ∀ x y, ¬lts.Tr x HasTau.τ y) :
    ContrasimPreorder lts = HomBisimilarity lts := by
  ext p q
  constructor
  · rintro ⟨R, hpq, hR⟩
    exact ⟨R, hpq, hR.isHomBisimulation_of_no_tau hnoτ⟩
  · rintro ⟨R, hpq, hR⟩
    have hwb : HomWeakBisimilarity lts p q := by
      refine ⟨R, hpq, isWeakBisimulation_iff_isSWBisimulation.mpr ?_⟩
      intro x y hxy μ
      refine ⟨fun x' hx' ↦ ?_, fun y' hy' ↦ ?_⟩
      · obtain ⟨y', hy', hr'⟩ := (hR hxy μ).1 x' hx'
        exact ⟨y', STr.single hy', hr'⟩
      · obtain ⟨x', hx', hr'⟩ := (hR hxy μ).2 y' hy'
        exact ⟨x', STr.single hx', hr'⟩
    exact homWeakBisimilarity_imp_contrasimPreorder hwb

/-- On a `τ`-free LTS, the contrasimulation preorder coincides with weak bisimilarity
(Section 2.3, consequence of `\label{lem:contrasim-weakest-bisim}`). -/
theorem contrasimPreorder_eq_homWeakBisimilarity_of_no_tau {lts : LTS State Label}
    (hnoτ : ∀ x y, ¬lts.Tr x HasTau.τ y) :
    ContrasimPreorder lts = HomWeakBisimilarity lts := by
  ext p q
  constructor
  · rintro ⟨R, hpq, hR⟩
    exact hR.homWeakBisimilarity_of_symm (hR.symm_of_no_tau hnoτ) hpq
  · exact homWeakBisimilarity_imp_contrasimPreorder

end Contrasimulation

end Papers.arxiv_2108_10492
