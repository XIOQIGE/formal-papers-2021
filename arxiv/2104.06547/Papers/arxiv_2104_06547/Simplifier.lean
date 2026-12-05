module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.Case3

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Unit-Propagation Confluence and Post-Simplification Engine

This module proves Church–Rosser diamond confluence for `UnitStep`, downward heredity of
`IsMonotoneErase`, and defines the deterministic computable simplifiers `unitCloseFin` and
`postSimplifyFin` on finite vertex sets `Fin n`, proving full correctness, normal-form invariants,
and the `BranchColorSpec` post-simplification drop bridge (`postSimplifyFin_branchColorSpec_drop`).

## Main declarations

- **Unit-propagation confluence and monotonicity**: `unitStep_diamond`, `unitStep_confluent`,
  `IsUnitNormal`, `unitReducesTo_subScaledMeasure_le`, `unitFails_contradict_normal`,
  `unitReducesTo_join_normal`, `isMonotoneErase_notMem_normal`.
- **Computable `Fin n` simplifiers**: `unitCloseFin`, `postSimplifyFin`,
  `unitCloseFin_spec`, `unitCloseFin_of_empty`, `unitCloseFin_of_normal`,
  `postSimplifyFin_spec`, `postSimplifyFin_eq_self_of_card_le`.
- **Post-simplification drop bridge**: `postSimplifyFin_branchColorSpec_drop`.

## Source correspondence

Corresponds to the polynomial-time preprocessing and safe structural reduction rules (`R1`–`R4`)
of `main.tex` (`arXiv:2104.06547v1`), Section 2
(`main.tex:208--498`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

/-! ### 1. Diamond Confluence of `UnitStep` and Downward Heredity -/

section ConfluenceAndHeredity

variable {V : Type*}

private lemma sdiff_singleton_comm {α : Type*} [DecidableEq α] (s : Finset α) (a b : α) :
    (s \ {b}) \ {a} = (s \ {a}) \ {b} := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]; tauto

private lemma colorUpdate_comm (G : SimpleGraph V) (u₁ u₂ : V) (c₁ c₂ : Fin 3)
    (L : V → Finset (Fin 3)) :
    colorUpdate G u₁ c₁ (colorUpdate G u₂ c₂ L) =
      colorUpdate G u₂ c₂ (colorUpdate G u₁ c₁ L) := by
  classical
  funext x
  by_cases h₁ : G.Adj u₁ x <;> by_cases h₂ : G.Adj u₂ x
  · rw [colorUpdate_of_adj h₁, colorUpdate_of_adj h₂, colorUpdate_of_adj h₂,
      colorUpdate_of_adj h₁, sdiff_singleton_comm]
  · rw [colorUpdate_of_adj h₁, colorUpdate_of_not_adj h₂, colorUpdate_of_not_adj h₂,
      colorUpdate_of_adj h₁]
  · rw [colorUpdate_of_not_adj h₁, colorUpdate_of_adj h₂, colorUpdate_of_adj h₂,
      colorUpdate_of_not_adj h₁]
  · rw [colorUpdate_of_not_adj h₁, colorUpdate_of_not_adj h₂, colorUpdate_of_not_adj h₂,
      colorUpdate_of_not_adj h₁]

private lemma reflGen_diamond {α : Type*} {R : α → α → Prop}
    (hdiam : ∀ a b c, R a b → R a c → ∃ d, Relation.ReflGen R b d ∧ Relation.ReflGen R c d) :
    ∀ {a b c : α}, Relation.ReflGen R a b → Relation.ReflGen R a c →
      ∃ d, Relation.ReflGen R b d ∧ Relation.ReflGen R c d := by
  intro a b c hab hac
  cases hab with
  | refl => exact ⟨c, hac, Relation.ReflGen.refl⟩
  | single hab =>
    cases hac with
    | refl => exact ⟨b, Relation.ReflGen.refl, Relation.ReflGen.single hab⟩
    | single hac => exact hdiam a b c hab hac

private lemma reflGen_strip_confluent {α : Type*} {R : α → α → Prop}
    (hdiam : ∀ a b c, R a b → R a c → ∃ d, Relation.ReflGen R b d ∧ Relation.ReflGen R c d) :
    ∀ {a b c : α}, Relation.ReflGen R a b → Relation.ReflTransGen R a c →
      ∃ d, Relation.ReflTransGen R b d ∧ Relation.ReflGen R c d := by
  intro a b c hab hac
  induction hac using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl => exact ⟨b, Relation.ReflTransGen.refl, hab⟩
  | @head x y hxy _ ih =>
    rcases reflGen_diamond hdiam hab (Relation.ReflGen.single hxy) with ⟨z, hbz, hyz⟩
    rcases ih hyz with ⟨d, hzd, hcd⟩
    cases hbz with
    | refl => exact ⟨d, hzd, hcd⟩
    | single hbz' => exact ⟨d, Relation.ReflTransGen.head hbz' hzd, hcd⟩

private lemma diamond_confluent {α : Type*} {R : α → α → Prop}
    (hdiam : ∀ a b c, R a b → R a c → ∃ d, Relation.ReflGen R b d ∧ Relation.ReflGen R c d) :
    ∀ {a b c : α}, Relation.ReflTransGen R a b → Relation.ReflTransGen R a c →
      ∃ d, Relation.ReflTransGen R b d ∧ Relation.ReflTransGen R c d := by
  intro a b c hab hac
  induction hab using Relation.ReflTransGen.head_induction_on generalizing c with
  | refl => exact ⟨c, hac, Relation.ReflTransGen.refl⟩
  | @head x y hxy _ ih =>
    rcases reflGen_strip_confluent hdiam (Relation.ReflGen.single hxy) hac with ⟨z, hyz, hcz⟩
    rcases ih hyz with ⟨d, hbd, hzd⟩
    cases hcz with
    | refl => exact ⟨d, hbd, hzd⟩
    | single hcz' => exact ⟨d, hbd, Relation.ReflTransGen.head hcz' hzd⟩

/-- One-step `0/1`-diamond property for `UnitStep`. -/
theorem unitStep_diamond {G : SimpleGraph V} :
    ∀ a b c, UnitStep G a b → UnitStep G a c →
      ∃ d, Relation.ReflGen (UnitStep G) b d ∧ Relation.ReflGen (UnitStep G) c d := by
  classical
  intro a b c hab hac
  cases hab with
  | @empty S L z₁ hz₁ hLz₁ =>
    cases hac with
    | empty _ _ => exact ⟨none, Relation.ReflGen.refl, Relation.ReflGen.refl⟩
    | @unit _ _ u₂ c₂ hu₂ hLu₂ =>
      have hne : z₁ ≠ u₂ := fun h ↦ by
        have hc : c₂ ∈ L z₁ := by rw [h, hLu₂]; exact Finset.mem_singleton_self c₂
        rw [hLz₁] at hc; exact Finset.notMem_empty c₂ hc
      have hLz₁' : colorUpdate G u₂ c₂ L z₁ = ∅ :=
        Finset.subset_empty.mp (hLz₁ ▸ colorUpdate_subset G u₂ c₂ L z₁)
      exact ⟨none, Relation.ReflGen.refl,
        Relation.ReflGen.single (UnitStep.empty (Finset.mem_erase.mpr ⟨hne, hz₁⟩) hLz₁')⟩
  | @unit S L u₁ c₁ hu₁ hLu₁ =>
    cases hac with
    | @empty _ _ z₂ hz₂ hLz₂ =>
      have hne : z₂ ≠ u₁ := fun h ↦ by
        have hc : c₁ ∈ L z₂ := by rw [h, hLu₁]; exact Finset.mem_singleton_self c₁
        rw [hLz₂] at hc; exact Finset.notMem_empty c₁ hc
      have hLz₂' : colorUpdate G u₁ c₁ L z₂ = ∅ :=
        Finset.subset_empty.mp (hLz₂ ▸ colorUpdate_subset G u₁ c₁ L z₂)
      exact ⟨none,
        Relation.ReflGen.single (UnitStep.empty (Finset.mem_erase.mpr ⟨hne, hz₂⟩) hLz₂'),
        Relation.ReflGen.refl⟩
    | @unit _ _ u₂ c₂ hu₂ hLu₂ =>
      by_cases hu : u₁ = u₂
      · subst hu
        have hc : c₁ = c₂ := Finset.singleton_injective (hLu₁.symm.trans hLu₂)
        subst hc
        exact ⟨some (S.erase u₁, colorUpdate G u₁ c₁ L),
          Relation.ReflGen.refl, Relation.ReflGen.refl⟩
      · by_cases hconfl : G.Adj u₁ u₂ ∧ c₁ = c₂
        · rcases hconfl with ⟨hadj, rfl⟩
          have hem₁ : colorUpdate G u₁ c₁ L u₂ = ∅ := by
            rw [colorUpdate_of_adj hadj, hLu₂, Finset.sdiff_self]
          have hem₂ : colorUpdate G u₂ c₁ L u₁ = ∅ := by
            rw [colorUpdate_of_adj hadj.symm, hLu₁, Finset.sdiff_self]
          exact ⟨none,
            Relation.ReflGen.single
              (UnitStep.empty (G := G) (Finset.mem_erase.mpr ⟨Ne.symm hu, hu₂⟩) hem₁),
            Relation.ReflGen.single
              (UnitStep.empty (G := G) (Finset.mem_erase.mpr ⟨hu, hu₁⟩) hem₂)⟩
        · have hLu₂' : colorUpdate G u₁ c₁ L u₂ = {c₂} := by
            by_cases hadj : G.Adj u₁ u₂
            · have hc : c₁ ≠ c₂ := fun h ↦ hconfl ⟨hadj, h⟩
              rw [colorUpdate_of_adj hadj, hLu₂, Finset.sdiff_singleton_eq_erase,
                Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hc)]
            · rw [colorUpdate_of_not_adj hadj, hLu₂]
          have hLu₁' : colorUpdate G u₂ c₂ L u₁ = {c₁} := by
            by_cases hadj : G.Adj u₂ u₁
            · have hc : c₂ ≠ c₁ := fun h ↦ hconfl ⟨hadj.symm, h.symm⟩
              rw [colorUpdate_of_adj hadj, hLu₁, Finset.sdiff_singleton_eq_erase,
                Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hc)]
            · rw [colorUpdate_of_not_adj hadj, hLu₁]
          have hs₁ := UnitStep.unit (G := G) (Finset.mem_erase.mpr ⟨Ne.symm hu, hu₂⟩) hLu₂'
          have hs₂ := UnitStep.unit (G := G) (Finset.mem_erase.mpr ⟨hu, hu₁⟩) hLu₁'
          have heq : (S.erase u₂).erase u₁ = (S.erase u₁).erase u₂ := Finset.erase_right_comm
          have hcom := colorUpdate_comm G u₂ u₁ c₂ c₁ L
          refine ⟨some ((S.erase u₁).erase u₂, colorUpdate G u₂ c₂ (colorUpdate G u₁ c₁ L)),
            Relation.ReflGen.single hs₁, Relation.ReflGen.single ?_⟩
          rw [← heq, hcom]
          exact hs₂

/-- Full Church–Rosser confluence for `UnitStep`. -/
theorem unitStep_confluent {G : SimpleGraph V}
    {a b c : Option (Finset V × (V → Finset (Fin 3)))}
    (hab : Relation.ReflTransGen (UnitStep G) a b)
    (hac : Relation.ReflTransGen (UnitStep G) a c) :
    ∃ d, Relation.ReflTransGen (UnitStep G) b d ∧ Relation.ReflTransGen (UnitStep G) c d :=
  diamond_confluent (unitStep_diamond (G := G)) hab hac

/-- Normal form predicate for `UnitStep`: either `none` or all vertices in `S` have list size at
least `2`. -/
def IsUnitNormal (_ : SimpleGraph V) :
    Option (Finset V × (V → Finset (Fin 3))) → Prop
  | none => True
  | some (S, L) => ∀ x ∈ S, 2 ≤ (L x).card

@[simp] lemma isUnitNormal_none (G : SimpleGraph V) : IsUnitNormal G none := trivial

@[simp] lemma isUnitNormal_some (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3)) :
    IsUnitNormal G (some (S, L)) ↔ ∀ x ∈ S, 2 ≤ (L x).card := Iff.rfl

/-- Normal forms are terminal for `Relation.ReflTransGen (UnitStep G)`. -/
theorem eq_of_isUnitNormal_of_reflTransGen {G : SimpleGraph V}
    {a b : Option (Finset V × (V → Finset (Fin 3)))}
    (ha : IsUnitNormal G a) (hab : Relation.ReflTransGen (UnitStep G) a b) : b = a := by
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head x y hxy _ _ =>
    cases hxy with
    | empty hz hLz => have := ha _ hz; rw [hLz] at this; simp at this
    | unit hu hLu => have := ha _ hu; rw [hLu] at this; simp at this

private lemma eq_none_of_reflTransGen_none {G : SimpleGraph V}
    {b : Option (Finset V × (V → Finset (Fin 3)))}
    (h : Relation.ReflTransGen (UnitStep G) none b) : b = none :=
  eq_of_isUnitNormal_of_reflTransGen (isUnitNormal_none G) h

/-- Every `UnitReducesTo` derivation shrinks `S`, shrinks `L`, reduces `subScaledMeasure`, and
preserves both `HasSubgraphListColoring` and `HasSubgraphRelaxedCondition`. -/
theorem unitReducesTo_subScaledMeasure_le {G : SimpleGraph V} {S S' : Finset V}
    {L L' : V → Finset (Fin 3)} (h : UnitReducesTo G S L S' L') :
    S' ⊆ S ∧ (∀ x, L' x ⊆ L x) ∧ subScaledMeasure S' L' ≤ subScaledMeasure S L ∧
      (HasSubgraphListColoring G S L ↔ HasSubgraphListColoring G S' L') ∧
      (HasSubgraphRelaxedCondition G S L → HasSubgraphRelaxedCondition G S' L') := by
  classical
  have hgen : ∀ {a b : Option (Finset V × (V → Finset (Fin 3)))},
      Relation.ReflTransGen (UnitStep G) a b →
      ∀ S₀ L₀ S₁ L₁, a = some (S₀, L₀) → b = some (S₁, L₁) →
        S₁ ⊆ S₀ ∧ (∀ x, L₁ x ⊆ L₀ x) ∧
        (HasSubgraphListColoring G S₀ L₀ ↔ HasSubgraphListColoring G S₁ L₁) ∧
        (HasSubgraphRelaxedCondition G S₀ L₀ → HasSubgraphRelaxedCondition G S₁ L₁) := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro S₀ L₀ S₁ L₁ h₀ h₁
      rw [h₀, Option.some.injEq] at h₁
      rcases Prod.ext_iff.mp h₁ with ⟨rfl, rfl⟩
      exact ⟨Finset.Subset.rfl, fun _ ↦ Finset.Subset.rfl, Iff.rfl, id⟩
    | @head x y hxy hyz ih =>
      intro S₀ L₀ S₁ L₁ h₀ h₁
      cases hxy with
      | empty _ _ =>
        have hnone := eq_none_of_reflTransGen_none hyz
        rw [hnone] at h₁; cases h₁
      | @unit S_x L_x u c hu hLu =>
        rcases Option.some.inj h₀ with ⟨rfl, rfl⟩
        obtain ⟨hsub, hLsub, hcol, hrel⟩ := ih _ _ S₁ L₁ rfl h₁
        have hR := colorUpdate_erase_unit (G := G) hu hLu
        exact ⟨hsub.trans (Finset.erase_subset _ _),
          fun z ↦ (hLsub z).trans (colorUpdate_subset _ _ _ _ z),
          hR.1.trans hcol, fun hInv ↦ hrel (hR.2.1 hInv)⟩
  rw [unitReducesTo_def] at h
  obtain ⟨hS, hL, hcol, hrel⟩ := hgen h S L S' L' rfl rfl
  exact ⟨hS, hL, subScaledMeasure_mono hS (fun x _ ↦ hL x), hcol, hrel⟩

/-- If `UnitReducesTo G A LA B LB` and `A.card ≤ B.card`, then zero `UnitStep`s occurred, so
`B = A` and `LB = LA`. -/
theorem unitReducesTo_eq_of_card_le {G : SimpleGraph V} {A B : Finset V}
    {LA LB : V → Finset (Fin 3)} (h : UnitReducesTo G A LA B LB) (hcard : A.card ≤ B.card) :
    B = A ∧ LB = LA := by
  classical
  rw [unitReducesTo_def] at h
  have hgen : ∀ {a b : Option (Finset V × (V → Finset (Fin 3)))},
      Relation.ReflTransGen (UnitStep G) a b →
      ∀ S₀ L₀ S₁ L₁, a = some (S₀, L₀) → b = some (S₁, L₁) → S₀.card ≤ S₁.card →
        S₁ = S₀ ∧ L₁ = L₀ := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro S₀ L₀ S₁ L₁ ha hb _
      rw [ha, Option.some.injEq] at hb
      exact Prod.ext_iff.mp hb.symm
    | @head x y hxy hyz _ =>
      intro S₀ L₀ S₁ L₁ ha hb hc
      cases hxy with
      | empty _ _ =>
        have hnone := eq_none_of_reflTransGen_none hyz
        rw [hnone] at hb; cases hb
      | @unit Sx Lx u c hu hLu =>
        rcases Option.some.inj ha with ⟨rfl, rfl⟩
        have hyz' : UnitReducesTo G (by classical exact S₀.erase u)
            (colorUpdate G u c L₀) S₁ L₁ := by
          rw [unitReducesTo_def]; exact hb ▸ hyz
        have hsub := (unitReducesTo_subScaledMeasure_le hyz').1
        have hlt : S₁.card < S₀.card :=
          lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hu)
        omega
  exact hgen h A LA B LB rfl rfl hcard

/-- A `UnitStep` normal form `some (S₂, L₂)` reachable via `UnitReducesTo` contradicts
`UnitFails G S₀ L₀`. -/
theorem unitFails_contradict_normal {G : SimpleGraph V} {S₀ S₂ : Finset V}
    {L₀ L₂ : V → Finset (Fin 3)} (h₂ : UnitReducesTo G S₀ L₀ S₂ L₂)
    (hnorm : ∀ x ∈ S₂, 2 ≤ (L₂ x).card) (hfail : UnitFails G S₀ L₀) : False := by
  rw [unitReducesTo_def] at h₂
  rw [unitFails_def] at hfail
  obtain ⟨d, hd₂, hdf⟩ := unitStep_confluent h₂ hfail
  have h1 := eq_of_isUnitNormal_of_reflTransGen (isUnitNormal_some G S₂ L₂ |>.mpr hnorm) hd₂
  have h2 := eq_of_isUnitNormal_of_reflTransGen (isUnitNormal_none G) hdf
  cases h1.symm.trans h2

/-- Any `UnitReducesTo G S₀ L₀ S₁ L₁` joins any reachable `UnitStep` normal form `some (S₂, L₂)`,
so `UnitReducesTo G S₁ L₁ S₂ L₂` and `subScaledMeasure S₂ L₂ ≤ subScaledMeasure S₁ L₁`. -/
theorem unitReducesTo_join_normal {G : SimpleGraph V} {S₀ S₁ S₂ : Finset V}
    {L₀ L₁ L₂ : V → Finset (Fin 3)} (h₂ : UnitReducesTo G S₀ L₀ S₂ L₂)
    (hnorm : ∀ x ∈ S₂, 2 ≤ (L₂ x).card) (h₁ : UnitReducesTo G S₀ L₀ S₁ L₁) :
    UnitReducesTo G S₁ L₁ S₂ L₂ ∧ subScaledMeasure S₂ L₂ ≤ subScaledMeasure S₁ L₁ := by
  rw [unitReducesTo_def] at h₂ h₁
  obtain ⟨d, hd₂, hd₁⟩ := unitStep_confluent h₂ h₁
  obtain rfl := eq_of_isUnitNormal_of_reflTransGen (isUnitNormal_some G S₂ L₂ |>.mpr hnorm) hd₂
  have hd₁' : UnitReducesTo G S₁ L₁ S₂ L₂ := by rw [unitReducesTo_def]; exact hd₁
  exact ⟨hd₁', (unitReducesTo_subScaledMeasure_le hd₁').2.2.1⟩

/-- Downward heredity of `IsMonotoneErase`: if `u` carries an `IsMonotoneErase` witness at
`(S₀, L₀)`, then any normal subproblem `(S', L')` with `S' ⊆ S₀` and `∀ x, L' x ⊆ L₀ x` has
erased `u` (`u ∉ S'`). -/
theorem isMonotoneErase_notMem_normal {G : SimpleGraph V} {S₀ S' : Finset V}
    {L₀ L' : V → Finset (Fin 3)} {u : V} (hmono : IsMonotoneErase G S₀ L₀ u)
    (hS : S' ⊆ S₀) (hL : ∀ x, L' x ⊆ L₀ x) (hnorm : ∀ x ∈ S', 2 ≤ (L' x).card)
    (hnopost : ∀ x ∈ S', ¬ SafePostRule G S' L' x) : u ∉ S' := by
  intro huS'
  rcases (isMonotoneErase_def G S₀ L₀ u).mp hmono with ⟨_, h1 | hR2 | ⟨h2, hpure⟩⟩
  · have := (Finset.card_le_card (hL u)).trans h1
    have := hnorm u huS'; omega
  · rcases (isLowDegLeTwoRule_def G S₀ L₀ u).mp hR2 with ⟨_, hdeg, hN2⟩
    have hdeg' : (subNeighbors G S' u).card ≤ 1 :=
      (Finset.card_le_card (subNeighbors_mono hS u)).trans hdeg
    have hN2' : ∀ w ∈ subNeighbors G S' u, (L' w).card ≤ 2 := fun w hw ↦
      (Finset.card_le_card (hL w)).trans (hN2 w (subNeighbors_mono hS u hw))
    exact hnopost u huS' ((safePostRule_def _ _ _ _).mpr
      (Or.inr (Or.inl ((isLowDegLeTwoRule_def _ _ _ _).mpr ⟨hnorm u huS', hdeg', hN2'⟩))))
  · have hcard : (L' u).card = 2 :=
      le_antisymm ((Finset.card_le_card (hL u)).trans_eq h2) (hnorm u huS')
    have hLeq : L' u = L₀ u := Finset.eq_of_subset_of_card_le (hL u) (by omega)
    rcases (isPureColorVertex_def G S₀ L₀ u).mp hpure with ⟨c, hcL₀, hcN⟩
    exact hnopost u huS' ((safePostRule_def _ _ _ _).mpr (Or.inl
      ((isPureColorVertex_def _ _ _ _).mpr ⟨c, hLeq ▸ hcL₀, fun w hw hcw ↦
        hcN w (subNeighbors_mono hS u hw) (hL w hcw)⟩)))

end ConfluenceAndHeredity

/-! ### 2. Computable `Fin n` `unitCloseFin` and `postSimplifyFin` -/

section FinSimplifier

/-- Helper proving that `SafePostRule G S L u` preserves `HasSubgraphListColoring` and
`HasSubgraphRelaxedCondition` when deleting `u` from `S`. -/
theorem safePostRule_erase_invariant {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {u : V} (hsafe : SafePostRule G S L u) :
    (HasSubgraphListColoring G S L ↔
      HasSubgraphListColoring G (by classical exact S.erase u) L) ∧
    (HasSubgraphRelaxedCondition G S L →
      HasSubgraphRelaxedCondition G (by classical exact S.erase u) L) := by
  classical
  rcases (safePostRule_def G S L u).mp hsafe with hpure | hR2 | hR3 | hR4
  · rcases (isPureColorVertex_def G S L u).mp hpure with ⟨c, hcL, hcN⟩
    have hN2 : ∀ w ∈ subNeighbors G S u, (L w).card ≤ 2 := fun w hw ↦ by
      have hsub : L w ⊆ (Finset.univ : Finset (Fin 3)).erase c :=
        fun d hd ↦ Finset.mem_erase.mpr ⟨fun hdc ↦ hcN w hw (hdc ▸ hd), Finset.mem_univ d⟩
      exact (Finset.card_le_card hsub).trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin])
    refine ⟨?_, fun hInv ↦ hInv.erase_of_forall_subNeighbors_le_two hN2⟩
    refine ⟨fun h ↦ h.mono_finset (Finset.erase_subset u S), fun h ↦ ?_⟩
    rcases (hasSubgraphListColoring_iff_exists_fn).mp h with ⟨f, hfL, hfAdj⟩
    refine hasSubgraphListColoring_iff_exists_fn.mpr ⟨Function.update f u c, fun x hx ↦ ?_,
      fun x hx y hy hxy ↦ ?_⟩
    · by_cases hxu : x = u
      · subst hxu; simp [hcL]
      · simp [Function.update_of_ne hxu, hfL x (Finset.mem_erase.mpr ⟨hxu, hx⟩)]
    · by_cases hxu : x = u
      · subst hxu
        have hyu : y ≠ x := hxy.ne'
        rw [Function.update_self, Function.update_of_ne hyu]
        exact fun hfc ↦ hcN y (mem_subNeighbors.mpr ⟨hy, hxy⟩)
          (hfc ▸ hfL y (Finset.mem_erase.mpr ⟨hyu, hy⟩))
      · by_cases hyu : y = u
        · subst hyu
          rw [Function.update_of_ne hxu, Function.update_self]
          exact fun hfc ↦ hcN x (mem_subNeighbors.mpr ⟨hx, hxy.symm⟩)
            (hfc.symm ▸ hfL x (Finset.mem_erase.mpr ⟨hxu, hx⟩))
        · rw [Function.update_of_ne hxu, Function.update_of_ne hyu]
          exact hfAdj x (Finset.mem_erase.mpr ⟨hxu, hx⟩) y (Finset.mem_erase.mpr ⟨hyu, hy⟩) hxy
  · rcases (isLowDegLeTwoRule_def G S L u).mp hR2 with ⟨hLu, hdeg, hN2⟩
    exact erase_of_subNeighbors_le_one_and_le_two hLu hdeg hN2
  · rcases (isDegOneHighSlackRule_def G S L u).mp hR3 with ⟨hLu, p, hNu, hslack⟩
    exact erase_of_subNeighbors_eq_singleton_high_slack hLu hNu hslack
  · rcases (isFalseTwinRule_def G S L u).mp hR4 with ⟨u₁, hu₁, hne, hLu, hNu, hN2⟩
    exact erase_of_false_twin hu₁ hne hLu hNu hN2

private lemma erase_classical_eq {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    @Finset.erase V (fun a b ↦ Classical.propDecidable (a = b)) S v = S.erase v := by
  congr 1; exact Subsingleton.elim _ _

/-- Deterministic unit-propagation closure on `Fin n`: repeatedly detects an empty list (returning
`none`) or propagates the least-index unit-list vertex `u ∈ S` along `List.finRange n`. -/
noncomputable def unitCloseFin {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) : Option (Finset (Fin n) × (Fin n → Finset (Fin 3))) :=
  let emptyPred : Fin n → Bool := fun z ↦ decide (z ∈ S ∧ L z = ∅)
  let unitPred : Fin n → Bool := fun u ↦ decide (u ∈ S ∧ (L u).card = 1)
  match (List.finRange n).find? emptyPred with
  | some _ => none
  | none =>
    match h : (List.finRange n).find? unitPred with
    | none => some (S, L)
    | some u =>
      have hu : u ∈ S ∧ (L u).card = 1 :=
        decide_eq_true_eq.mp (List.find?_some (p := unitPred) h)
      let c := Classical.choose (Finset.card_eq_one.mp hu.2)
      unitCloseFin G (S.erase u) (colorUpdate G u c L)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hu.1

/-- When some `z ∈ S` has `L z = ∅`, `unitCloseFin` returns `none`. -/
theorem unitCloseFin_of_empty {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {L : Fin n → Finset (Fin 3)} (h : ∃ z ∈ S, L z = ∅) :
    unitCloseFin G S L = none := by
  let emptyPred : Fin n → Bool := fun z ↦ decide (z ∈ S ∧ L z = ∅)
  have hne : ((List.finRange n).find? emptyPred).isSome := by
    rcases h with ⟨z, hz, hLz⟩
    exact List.find?_isSome.mpr ⟨z, List.mem_finRange z, decide_eq_true_eq.mpr ⟨hz, hLz⟩⟩
  conv_lhs => unfold unitCloseFin
  dsimp only
  cases hopt : (List.finRange n).find? emptyPred
  · rw [hopt] at hne; cases hne
  · rfl

/-- When all vertices in `S` have list size at least `2`, `unitCloseFin` returns `some (S, L)`. -/
theorem unitCloseFin_of_normal {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {L : Fin n → Finset (Fin 3)} (hnorm : ∀ x ∈ S, 2 ≤ (L x).card) :
    unitCloseFin G S L = some (S, L) := by
  let emptyPred : Fin n → Bool := fun z ↦ decide (z ∈ S ∧ L z = ∅)
  let unitPred : Fin n → Bool := fun u ↦ decide (u ∈ S ∧ (L u).card = 1)
  have h0 : (List.finRange n).find? emptyPred = none := by
    rw [List.find?_eq_none]
    intro z _ hz
    simp only [emptyPred, decide_eq_true_eq] at hz
    have := hnorm z hz.1
    rw [hz.2] at this; simp at this
  have h1 : (List.finRange n).find? unitPred = none := by
    rw [List.find?_eq_none]
    intro u _ hu
    simp only [unitPred, decide_eq_true_eq] at hu
    have := hnorm u hu.1; omega
  conv_lhs => unfold unitCloseFin
  dsimp only
  split
  · next z heq =>
    change (List.finRange n).find? emptyPred = some z at heq
    rw [h0] at heq; cases heq
  · split
    · rfl
    · next u heq =>
      change (List.finRange n).find? unitPred = some u at heq
      rw [h1] at heq; cases heq

/-- Correctness, subset/sublist monotonicity, normal-form output, and `UnitStep` witness for
`unitCloseFin`. -/
theorem unitCloseFin_spec {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) :
    match unitCloseFin G S L with
    | none => UnitFails G S L ∧ ¬ HasSubgraphListColoring G S L
    | some (S', L') =>
      UnitReducesTo G S L S' L' ∧ S' ⊆ S ∧ (∀ x, L' x ⊆ L x) ∧
      subScaledMeasure S' L' ≤ subScaledMeasure S L ∧
      (∀ x ∈ S', 2 ≤ (L' x).card) ∧
      (HasSubgraphListColoring G S L ↔ HasSubgraphListColoring G S' L') ∧
      (HasSubgraphRelaxedCondition G S L → HasSubgraphRelaxedCondition G S' L') := by
  let emptyPred : Fin n → Bool := fun z ↦ decide (z ∈ S ∧ L z = ∅)
  let unitPred : Fin n → Bool := fun u ↦ decide (u ∈ S ∧ (L u).card = 1)
  cases h0 : (List.finRange n).find? emptyPred with
  | some z =>
    have hz : z ∈ S ∧ L z = ∅ := decide_eq_true_eq.mp (List.find?_some (p := emptyPred) h0)
    have hnone : unitCloseFin G S L = none := by
      conv_lhs => unfold unitCloseFin
      dsimp only
      split
      · rfl
      · next h => change (List.finRange n).find? emptyPred = none at h; rw [h0] at h; cases h
    rw [hnone]
    exact ⟨unitFails_of_empty hz.1 hz.2, not_hasSubgraphListColoring_of_empty_mem hz.1 hz.2⟩
  | none =>
    cases h1 : (List.finRange n).find? unitPred with
    | none =>
      have hsome : unitCloseFin G S L = some (S, L) := by
        conv_lhs => unfold unitCloseFin
        dsimp only
        split
        · next heq =>
          change (List.finRange n).find? emptyPred = some _ at heq
          rw [h0] at heq; cases heq
        · split
          · rfl
          · next u' heq =>
            change (List.finRange n).find? unitPred = some u' at heq
            rw [h1] at heq; cases heq
      rw [hsome]
      have hnorm : ∀ x ∈ S, 2 ≤ (L x).card := fun x hx ↦ by
        by_contra hlt
        have hle : (L x).card ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hcard0 | hcard1
        · have := List.find?_eq_none.mp h0 x (List.mem_finRange x)
          simp [emptyPred, hx, Finset.card_eq_zero.mp hcard0] at this
        · have := List.find?_eq_none.mp h1 x (List.mem_finRange x)
          simp [unitPred, hx, hcard1] at this
      exact ⟨UnitReducesTo.refl G S L, Finset.Subset.rfl, fun _ ↦ Finset.Subset.rfl, le_rfl,
        hnorm, Iff.rfl, id⟩
    | some u =>
      have hu : u ∈ S ∧ (L u).card = 1 :=
        decide_eq_true_eq.mp (List.find?_some (p := unitPred) h1)
      let c := Classical.choose (Finset.card_eq_one.mp hu.2)
      have hLu : L u = {c} := Classical.choose_spec (Finset.card_eq_one.mp hu.2)
      have hstep : unitCloseFin G S L = unitCloseFin G (S.erase u) (colorUpdate G u c L) := by
        conv_lhs => unfold unitCloseFin
        dsimp only
        split
        · next heq =>
          change (List.finRange n).find? emptyPred = some _ at heq
          rw [h0] at heq; cases heq
        · split
          · next heq =>
            change (List.finRange n).find? unitPred = none at heq
            rw [h1] at heq; cases heq
          · next u' heq =>
            change (List.finRange n).find? unitPred = some u' at heq
            rw [h1] at heq; cases heq
            rfl
      have hR := colorUpdate_erase_unit (G := G) hu.1 hLu
      rw [erase_classical_eq] at hR
      have ih := unitCloseFin_spec G (S.erase u) (colorUpdate G u c L)
      rw [hstep]
      cases hres : unitCloseFin G (S.erase u) (colorUpdate G u c L) with
      | none =>
        rw [hres] at ih
        have hfail : UnitFails G S L := by
          have hf' := UnitFails.unit_head hu.1 hLu
            (by rw [erase_classical_eq]; exact ih.1)
          exact hf'
        exact ⟨hfail, fun hcol ↦ ih.2 (hR.1.mp hcol)⟩
      | some p =>
        rw [hres] at ih
        rcases ih with ⟨hred, hsub, hLsub, hmeas, hnorm, hcol, hrel⟩
        have hred' := UnitReducesTo.unit_head hu.1 hLu (by rw [erase_classical_eq]; exact hred)
        exact ⟨hred', hsub.trans (Finset.erase_subset u S),
          fun x ↦ (hLsub x).trans (colorUpdate_subset _ _ _ _ x),
          hmeas.trans (subScaledMeasure_mono (Finset.erase_subset u S)
            (fun x _ ↦ colorUpdate_subset _ _ _ _ x)),
          hnorm, hR.1.trans hcol, fun hInv ↦ hrel (hR.2.1 hInv)⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hu.1

private noncomputable def decidePostRule {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) (u : Fin n) : Bool :=
  @decide (u ∈ S ∧ SafePostRule G S L u) (Classical.propDecidable _)

private lemma decidePostRule_eq_true {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)} {u : Fin n} :
    decidePostRule G S L u = true ↔ u ∈ S ∧ SafePostRule G S L u := by
  classical simp [decidePostRule]

/-- Post-simplification engine on `Fin n`: alternates `unitCloseFin` and deterministic
least-index `SafePostRule` vertex deletion until reaching either `none` (uncolorable) or a
normal form `(S', L')` with all lists of size `≥ 2` and no `SafePostRule` applicable. -/
noncomputable def postSimplifyFin {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) : Option (Finset (Fin n) × (Fin n → Finset (Fin 3))) :=
  match huc : unitCloseFin G S L with
  | none => none
  | some (S₁, L₁) =>
    match hp : (List.finRange n).find? (decidePostRule G S₁ L₁) with
    | none => some (S₁, L₁)
    | some u =>
      have hu : u ∈ S₁ := (decidePostRule_eq_true.mp (List.find?_some hp)).1
      have hspec := unitCloseFin_spec G S L
      have hsub : S₁ ⊆ S := by rw [huc] at hspec; exact hspec.2.1
      postSimplifyFin G (S₁.erase u) L₁
termination_by S.card
decreasing_by exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem hu) (Finset.card_le_card hsub)

/-- Full correctness, monotonicity, normal-form guarantees, and `unitCloseFin` factorization for
`postSimplifyFin`. -/
theorem postSimplifyFin_spec {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) :
    match postSimplifyFin G S L with
    | none => ¬ HasSubgraphListColoring G S L
    | some (S', L') =>
      S' ⊆ S ∧ (∀ x, L' x ⊆ L x) ∧ subScaledMeasure S' L' ≤ subScaledMeasure S L ∧
      (∀ x ∈ S', 2 ≤ (L' x).card) ∧ (∀ x ∈ S', ¬ SafePostRule G S' L' x) ∧
      (HasSubgraphListColoring G S L ↔ HasSubgraphListColoring G S' L') ∧
      (HasSubgraphRelaxedCondition G S L → HasSubgraphRelaxedCondition G S' L') ∧
      (∃ S₂ L₂, unitCloseFin G S L = some (S₂, L₂) ∧ S' ⊆ S₂ ∧ (∀ x, L' x ⊆ L₂ x) ∧
        subScaledMeasure S' L' ≤ subScaledMeasure S₂ L₂) := by
  have hucSpec := unitCloseFin_spec G S L
  cases huc : unitCloseFin G S L with
  | none =>
    rw [huc] at hucSpec
    have hnone : postSimplifyFin G S L = none := by
      conv_lhs => unfold postSimplifyFin
      split
      · rfl
      · next h => rw [huc] at h; cases h
    rw [hnone]
    exact hucSpec.2
  | some p =>
    rcases p with ⟨S₁, L₁⟩
    rw [huc] at hucSpec
    rcases hucSpec with ⟨_, hsub₁, hLsub₁, hmeas₁, hnorm₁, hcol₁, hrel₁⟩
    cases hp : (List.finRange n).find? (decidePostRule G S₁ L₁) with
    | none =>
      have hsome : postSimplifyFin G S L = some (S₁, L₁) := by
        conv_lhs => unfold postSimplifyFin
        split
        · next h => rw [huc] at h; cases h
        · next S₁' L₁' h =>
          rw [huc] at h; cases h
          dsimp only
          split
          · rfl
          · next u' hu' =>
            change (List.finRange n).find? (decidePostRule G S₁ L₁) = some u' at hu'
            rw [hp] at hu'; cases hu'
      rw [hsome]
      have hnopost : ∀ x ∈ S₁, ¬ SafePostRule G S₁ L₁ x := fun x hx hsafe ↦ by
        have hfalse := List.find?_eq_none.mp hp x (List.mem_finRange x)
        rw [decidePostRule_eq_true.mpr ⟨hx, hsafe⟩] at hfalse
        exact hfalse rfl
      exact ⟨hsub₁, hLsub₁, hmeas₁, hnorm₁, hnopost, hcol₁, hrel₁,
        S₁, L₁, rfl, Finset.Subset.rfl, fun _ ↦ Finset.Subset.rfl, le_rfl⟩
    | some u =>
      have hu : u ∈ S₁ ∧ SafePostRule G S₁ L₁ u :=
        decidePostRule_eq_true.mp (List.find?_some (p := decidePostRule G S₁ L₁) hp)
      have hstep : postSimplifyFin G S L = postSimplifyFin G (S₁.erase u) L₁ := by
        conv_lhs => unfold postSimplifyFin
        split
        · next h => rw [huc] at h; cases h
        · next S₁' L₁' h =>
          rw [huc] at h; cases h
          dsimp only
          split
          · next hn =>
            change (List.finRange n).find? (decidePostRule G S₁ L₁) = none at hn
            rw [hp] at hn; cases hn
          · next u' hu' =>
            change (List.finRange n).find? (decidePostRule G S₁ L₁) = some u' at hu'
            rw [hp] at hu'; cases hu'
            rfl
      have ih := postSimplifyFin_spec G (S₁.erase u) L₁
      have hsafe := safePostRule_erase_invariant hu.2
      rw [erase_classical_eq] at hsafe
      rw [hstep]
      cases hres : postSimplifyFin G (S₁.erase u) L₁ with
      | none =>
        rw [hres] at ih
        exact fun hcol ↦ ih (hsafe.1.mp (hcol₁.mp hcol))
      | some q =>
        rcases q with ⟨S', L'⟩
        rw [hres] at ih
        rcases ih with ⟨hsub', hLsub', hmeas', hnorm', hnopost', hcol', hrel', _, _, _, _, _, _⟩
        have hS'S₁ : S' ⊆ S₁ := hsub'.trans (Finset.erase_subset u S₁)
        have hmeas'₁ : subScaledMeasure S' L' ≤ subScaledMeasure S₁ L₁ :=
          hmeas'.trans (subScaledMeasure_mono (Finset.erase_subset u S₁)
            (fun _ _ ↦ Finset.Subset.rfl))
        exact ⟨hS'S₁.trans hsub₁, fun x ↦ (hLsub' x).trans (hLsub₁ x), hmeas'₁.trans hmeas₁,
          hnorm', hnopost', hcol₁.trans (hsafe.1.trans hcol'),
          fun hInv ↦ hrel' (hsafe.2 (hrel₁ hInv)),
          S₁, L₁, rfl, hS'S₁, hLsub', hmeas'₁⟩
termination_by S.card
decreasing_by
  exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem hu.1) (Finset.card_le_card hsub₁)

/-- When `postSimplifyFin G S₀ L₀ = some (S', L')` and `S₀.card ≤ S'.card`, zero reduction steps
occurred, so `S' = S₀`, `L' = L₀`, all lists on `S₀` have size at least `2`, and no
`SafePostRule` holds on `S₀`. -/
theorem postSimplifyFin_eq_self_of_card_le {n : ℕ} {G : SimpleGraph (Fin n)}
    {S₀ S' : Finset (Fin n)} {L₀ L' : Fin n → Finset (Fin 3)}
    (hp : postSimplifyFin G S₀ L₀ = some (S', L')) (hcard : S₀.card ≤ S'.card) :
    S' = S₀ ∧ L' = L₀ ∧ (∀ x ∈ S₀, 2 ≤ (L₀ x).card) ∧
      (∀ x ∈ S₀, ¬ SafePostRule G S₀ L₀ x) := by
  have hspec := postSimplifyFin_spec G S₀ L₀
  rw [hp] at hspec
  rcases hspec with ⟨hsub, _, _, hnorm', hnopost', _, _, S₂, L₂, huc, hsub₂, _, _⟩
  have hS'eq : S' = S₀ := Finset.eq_of_subset_of_card_le hsub hcard
  have hucSpec := unitCloseFin_spec G S₀ L₀
  rw [huc] at hucSpec
  rcases hucSpec with ⟨hred, hsub₁, _, _, _, _, _⟩
  have hS₂eq : S₂ = S₀ := Finset.Subset.antisymm hsub₁ (hS'eq ▸ hsub₂)
  obtain ⟨_, hL₂eq⟩ := unitReducesTo_eq_of_card_le hred (by rw [hS₂eq])
  have hS'S₂ : S' = S₂ := hS'eq.trans hS₂eq.symm
  have hL'eq : L' = L₀ := by
    have hp' := hp
    conv_lhs at hp' => unfold postSimplifyFin
    split at hp'
    · cases hp'
    · next S₁' L₁' huc' =>
      rw [huc] at huc'; cases huc'
      dsimp only at hp'
      split at hp'
      · cases hp'; exact hL₂eq
      · next u hu =>
        have huMem : u ∈ S₂ :=
          (decidePostRule_eq_true.mp (List.find?_some (p := decidePostRule G S₂ L₂) hu)).1
        have hsp' := postSimplifyFin_spec G (S₂.erase u) L₂
        rw [hp'] at hsp'
        exact False.elim (Finset.notMem_erase u S₂ (hsp'.1 (hS'S₂ ▸ huMem)))
  subst hS'eq hL'eq
  exact ⟨rfl, rfl, hnorm', hnopost'⟩

/-- One-step recursion equation for `unitCloseFin` when `emptyPred` finds nothing and
`unitPred` selects `u`. -/
theorem unitCloseFin_step {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) {u : Fin n}
    (h0 : (List.finRange n).find? (fun z ↦ decide (z ∈ S ∧ L z = ∅)) = none)
    (h1 : (List.finRange n).find? (fun v ↦ decide (v ∈ S ∧ (L v).card = 1)) = some u) :
    let hu : u ∈ S ∧ (L u).card = 1 := decide_eq_true_eq.mp
      (List.find?_some (p := fun v ↦ decide (v ∈ S ∧ (L v).card = 1)) h1)
    let c := Classical.choose (Finset.card_eq_one.mp hu.2)
    unitCloseFin G S L = unitCloseFin G (S.erase u) (colorUpdate G u c L) := by
  dsimp only; conv_lhs => unfold unitCloseFin
  dsimp only; split
  · next heq =>
    change (List.finRange n).find? (fun z ↦ decide (z ∈ S ∧ L z = ∅)) = some _ at heq
    rw [h0] at heq; cases heq
  · split
    · next heq =>
      change (List.finRange n).find? (fun v ↦ decide (v ∈ S ∧ (L v).card = 1)) = none at heq
      rw [h1] at heq; cases heq
    · next u' heq =>
      change (List.finRange n).find? (fun v ↦ decide (v ∈ S ∧ (L v).card = 1)) = some u' at heq
      rw [h1] at heq; cases heq; rfl

/-- Reduction of `postSimplifyFin` to `none` when `unitCloseFin` fails. -/
theorem postSimplifyFin_eq_none_of_unitCloseFin_none {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) (huc : unitCloseFin G S L = none) :
    postSimplifyFin G S L = none := by
  conv_lhs => unfold postSimplifyFin
  split
  · rfl
  · next h => rw [huc] at h; cases h

/-- Base case of `postSimplifyFin` when `unitCloseFin` succeeds and no `SafePostRule` applies. -/
theorem postSimplifyFin_eq_some_of_find_none {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) {S₁ : Finset (Fin n)}
    {L₁ : Fin n → Finset (Fin 3)} (huc : unitCloseFin G S L = some (S₁, L₁))
    (hp : (List.finRange n).find?
      (fun u ↦ @decide (u ∈ S₁ ∧ SafePostRule G S₁ L₁ u) (Classical.propDecidable _)) = none) :
    postSimplifyFin G S L = some (S₁, L₁) := by
  conv_lhs => unfold postSimplifyFin
  split
  · next h => rw [huc] at h; cases h
  · next S₁' L₁' h =>
    rw [huc] at h; cases h; dsimp only; split
    · rfl
    · next u' hu' =>
      change (List.finRange n).find? (decidePostRule G S₁ L₁) = some u' at hu'
      change (List.finRange n).find? (decidePostRule G S₁ L₁) = none at hp
      rw [hp] at hu'; cases hu'

/-- One-step recursion equation for `postSimplifyFin` when `unitCloseFin` succeeds and
`SafePostRule` selects `u`. -/
theorem postSimplifyFin_step {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) {S₁ : Finset (Fin n)} {L₁ : Fin n → Finset (Fin 3)} {u : Fin n}
    (huc : unitCloseFin G S L = some (S₁, L₁))
    (hp : (List.finRange n).find?
      (fun w ↦ @decide (w ∈ S₁ ∧ SafePostRule G S₁ L₁ w) (Classical.propDecidable _)) = some u) :
    postSimplifyFin G S L = postSimplifyFin G (S₁.erase u) L₁ := by
  conv_lhs => unfold postSimplifyFin
  split
  · next h => rw [huc] at h; cases h
  · next S₁' L₁' h =>
    rw [huc] at h; cases h; dsimp only; split
    · next hn =>
      change (List.finRange n).find? (decidePostRule G S₁ L₁) = none at hn
      change (List.finRange n).find? (decidePostRule G S₁ L₁) = some u at hp
      rw [hp] at hn; cases hn
    · next u' hu' =>
      change (List.finRange n).find? (decidePostRule G S₁ L₁) = some u' at hu'
      change (List.finRange n).find? (decidePostRule G S₁ L₁) = some u at hp
      rw [hp] at hu'; cases hu'; rfl

end FinSimplifier

/-! ### 3. Drop Bridge Between `BranchColorSpec` and `postSimplifyFin` -/

section DropBridge

/-- Whenever `postSimplifyFin` survives on a Case 3 branch `(S.erase v, colorUpdate G v d L)`,
its output subproblem `(S', L')` achieves the full `BranchColorSpec` weight drop bound
`branchingRoot ^ subScaledMeasure S' L' ≤ branchingRoot ^ subScaledMeasure S L * w`
(with `0 ≤ w`). -/
theorem postSimplifyFin_branchColorSpec_drop {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)} {v : Fin n} {d : Fin 3} {w : ℝ}
    {S' : Finset (Fin n)} {L' : Fin n → Finset (Fin 3)}
    (hv : v ∈ S) (hLv : (L v).card = 3)
    (h4 : (subListSizeNeighbors G S L 3 v).card = 4)
    (hL2 : ∀ x ∈ S, 2 ≤ (L x).card)
    (hspec : BranchColorSpec G S L v d w)
    (hp : postSimplifyFin G (by classical exact S.erase v) (colorUpdate G v d L) =
      some (S', L')) :
    0 ≤ w ∧
      branchingRoot ^ subScaledMeasure S' L' ≤ branchingRoot ^ subScaledMeasure S L * w := by
  classical
  have hsp := postSimplifyFin_spec G (by classical exact S.erase v) (colorUpdate G v d L)
  rw [hp] at hsp
  rcases hsp with ⟨hS'S₀, hL'L₀, _, hnorm', hnopost', _, _, S₂, L₂, huc, hS'S₂, _, hmeas₂⟩
  have hucSpec := unitCloseFin_spec G (by classical exact S.erase v) (colorUpdate G v d L)
  rw [huc] at hucSpec
  rcases hucSpec with ⟨hred₂, _, _, _, hnorm₂, _, _⟩
  rcases (branchColorSpec_def G S L v d w).mp hspec with
    ⟨rfl, hfail⟩ | ⟨k, rfl, S₁, L₁, hred₁, hdrop₁⟩ | ⟨rfl, u, huS₀, hRule⟩ |
    ⟨rfl, u₁, u₂, hu₁₂, _, _, _, _, hm₁, hm₂⟩
  · rw [erase_classical_eq] at hfail
    exact False.elim (unitFails_contradict_normal hred₂ hnorm₂ hfail)
  · rw [erase_classical_eq] at hred₁
    obtain ⟨_, hmeas₁⟩ := unitReducesTo_join_normal hred₂ hnorm₂ hred₁
    have hdrop : subScaledMeasure S' L' + k ≤ subScaledMeasure S L := by omega
    exact ⟨pow_nonneg (inv_nonneg.mpr branchingRoot_nonneg) k,
      branchingRoot_pow_le_mul_inv_pow hdrop⟩
  · have hw0 : 0 ≤ branchingRoot⁻¹ ^ 7 := pow_nonneg (inv_nonneg.mpr branchingRoot_nonneg) 7
    by_cases hsub_strict : ∃ x ∈ S.erase v, x ∉ S'
    · rcases hsub_strict with ⟨x, hxS₀, hxNot⟩
      have hxS : x ∈ S := Finset.mem_of_mem_erase hxS₀
      have hxv : x ≠ v := (Finset.mem_erase.mp hxS₀).1
      have hdrop := case3_drop_erased_one hv hLv h4 (by rw [erase_classical_eq]; exact hS'S₀)
        (fun z _ ↦ hL'L₀ z) hxS hxv hxNot (hL2 x hxS)
      exact ⟨hw0, branchingRoot_pow_le_mul_inv_pow hdrop⟩
    · push Not at hsub_strict
      have hcard : (S.erase v).card ≤ S'.card := Finset.card_le_card hsub_strict
      obtain ⟨rfl, _, hL₀2, hL₀nopost⟩ := postSimplifyFin_eq_self_of_card_le hp hcard
      rw [erase_classical_eq] at huS₀ hRule
      rcases hRule with h1 | hsafe
      · have := hL₀2 u huS₀; omega
      · exact False.elim (hL₀nopost u huS₀ hsafe)
  · have hw0 : 0 ≤ branchingRoot⁻¹ ^ 8 := pow_nonneg (inv_nonneg.mpr branchingRoot_nonneg) 8
    rw [erase_classical_eq] at hm₁ hm₂
    have hu₁Not : u₁ ∉ S' := isMonotoneErase_notMem_normal hm₁ hS'S₀ hL'L₀ hnorm' hnopost'
    have hu₂Not : u₂ ∉ S' := isMonotoneErase_notMem_normal hm₂ hS'S₀ hL'L₀ hnorm' hnopost'
    have hu₁S₀ : u₁ ∈ S.erase v := ((isMonotoneErase_def G (S.erase v) _ u₁).mp hm₁).1
    have hu₂S₀ : u₂ ∈ S.erase v := ((isMonotoneErase_def G (S.erase v) _ u₂).mp hm₂).1
    have hdrop := case3_drop_erased_pair hv hLv h4 (by rw [erase_classical_eq]; exact hS'S₀)
      (fun z _ ↦ hL'L₀ z) (Finset.mem_of_mem_erase hu₁S₀) (Finset.mem_of_mem_erase hu₂S₀)
      (Finset.mem_erase.mp hu₁S₀).1 (Finset.mem_erase.mp hu₂S₀).1 hu₁₂
      hu₁Not hu₂Not (hL2 u₁ (Finset.mem_of_mem_erase hu₁S₀))
      (hL2 u₂ (Finset.mem_of_mem_erase hu₂S₀))
    exact ⟨hw0, branchingRoot_pow_le_mul_inv_pow hdrop⟩

end DropBridge

end Papers.arxiv_2104_06547
