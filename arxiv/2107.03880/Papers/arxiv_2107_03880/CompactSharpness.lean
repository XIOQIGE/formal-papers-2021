module
/- Source paper attribution (adapted work):
   Authors: Chase Ford, Stefan Milius, and Lutz Schröder.
   Title: "Monads on Categories of Relational Structures", arXiv:2107.03880 (v1),
   https://arxiv.org/abs/2107.03880.
   Copyright © Matthew C. Ford and Stefan Milius and Lutz Schröder (2021),
   retained under CC BY 4.0.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 disclaimer of warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adapted work does not imply endorsement by the authors or licensor. -/

public import Papers.arxiv_2107_03880.CompactModels

import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Data.Fintype.Order
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.HasCardinalLT
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.FinCases

/-!
# Sharpness Counterexamples for `κ`-Compactness (Remark 3.17)

Formalization of Remark 3.17 (`rem:compact`) of `arXiv:2107.03880v1`, establishing the sharpness of
both conditions in the definition of `κ`-compactness (`IsCardinalCompact`) in `HornModel H`, along
with counterexamples refuting the two false parenthetical claims in the preprint.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `metricAlphaSignature`, `metricAlphaHornTheory`, `metricTransAlphaHornTheory`,
  `x0MetricAlpha`, `x0TransAlpha`: `ℵ₁`-ary Horn theories of `1`-bounded metric spaces equipped with
  an additional binary relation `α` (without and with transitivity of `α`), and the two-point
  discrete model `X = {0, 2}` with single `α`-edge `α(0, 2)`.
- `HornXCover`, `IsCardinalXCompact`, `exists_metricTransAlpha_xCover_not_mem_alpha02`,
  `isCardinalXCompact_metricTransAlpha_x0`, `not_isWeaklyPresentable_metricTransAlpha_x0`: Remark
  3.17(1), proving `X` is `X`-`ℵ₀`-compact (`IsCardinalXCompact`) yet fails to be weakly
  `ℵ₀`-presentable, and refuting the parenthetical claim that every `X`-cover contains `α(0, 2)`.
- `IsStronglyCardinalCompact`, `isStronglyCardinalCompact_iff_exists_hom_eq`,
  `isCardinalCompact_metricAlpha_x0`, `isWeaklyPresentable_metricAlpha_x0`,
  `not_isStronglyCardinalCompact_metricAlpha_x0`, `not_isInternallyPresentable_metricAlpha_x0`:
  Remark 3.17(2), proving `X` is `ℵ₀`-compact and weakly `ℵ₀`-presentable without transitivity of
  `α`, fails strong `ℵ₀`-compactness, and refutes the parenthetical claim that `X` is even
  internally `ℵ₀`-presentable.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Subsection 3.1 (`rem:compact`, lines 1168–1208):
- `HornXCover`, `IsCardinalXCompact` ↔ `rem:compact` item 1 (`X`-cover relaxation).
- `isCardinalXCompact_metricTransAlpha_x0`, `not_isWeaklyPresentable_metricTransAlpha_x0` ↔
  `rem:compact` item 1.
- `IsStronglyCardinalCompact`, `isStronglyCardinalCompact_iff_exists_hom_eq` ↔ `rem:compact` item 2
  (strong `κ`-compactness).
- `isCardinalCompact_metricAlpha_x0`, `isWeaklyPresentable_metricAlpha_x0`,
  `not_isStronglyCardinalCompact_metricAlpha_x0` ↔ `rem:compact` item 2.

## Formalization Notes

Two parenthetical claims in Remark 3.17 (`rem:compact`) of `arXiv:2107.03880v1` are false as
stated and are refuted under standard Lean axioms:
1. Line 1184–1185 claims "(every $X$-cover must contain the edge $\alpha(0,2)$)". This fails when
   the $X$-cover merges `0` and `2`, e.g., `E = {α(0, 0)} ∪ {0 =_{1/(n+1)} 2 | n : ℕ}`
   (`exists_metricTransAlpha_xCover_not_mem_alpha02`).
2. Line 1204 claims "(even internally finitely presentable)" for `X` without transitivity of `α`.
   This fails because `[X, -]` fails to preserve the `ω`-chain colimit of the 6-point model
   `{a, a', b, b', c, d}` (`not_isInternallyPresentable_metricAlpha_x0`).
-/

public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits

universe u v

/-! ### 1. `1`-Bounded Metric Spaces with a Binary Relation `α` -/

section MetricAlphaTheory

private local instance instFactIsRegularAlephOneSharpness :
    Fact (Cardinal.aleph.{u} 1).IsRegular :=
  ⟨Cardinal.isRegular_aleph_one⟩

private lemma exists_unitIntervalRat_btwn' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {η : ℝ}
    (hη : 0 < η) : ∃ δ : UnitIntervalRat, r < (δ.1 : ℝ) ∧ (δ.1 : ℝ) < r + η := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right r hη) hr1)
  have hq1 : q ≤ 1 := by
    have hle : (q : ℝ) ≤ (1 : ℝ) := hq_lt.le.trans (min_le_right _ _)
    exact_mod_cast hle
  exact ⟨⟨q, Rat.cast_nonneg.1 (hr0.trans hq_gt.le), hq1⟩, hq_gt,
    hq_lt.trans_le (min_le_left _ _)⟩

/-- Relational signature of `1`-bounded metric equality predicates `=_ε` (`some ε`) together with
an extra binary relation symbol `α` (`none`). -/
abbrev metricAlphaSignature : RelSignature.{u} :=
  binRelSignature (ULift.{u} (Option UnitIntervalRat))

/-- Binary metric edge `x =_ε y` over `metricAlphaSignature`. -/
abbrev metricAlphaEdge {S : Type v} (ε : UnitIntervalRat) (x y : S) :
    RelEdge metricAlphaSignature.{u} S :=
  binRelEdge (ULift.up (some ε)) x y

/-- Binary edge `α(x, y)` over `metricAlphaSignature`. -/
abbrev alphaRelEdge {S : Type v} (x y : S) : RelEdge metricAlphaSignature.{u} S :=
  binRelEdge (ULift.up (none : Option UnitIntervalRat)) x y

/-- Binary-variable equality edge set `{x =_0 y}` for `metricAlphaSignature`. -/
@[expose] def metricAlphaEqEdges : Set (RelEdge metricAlphaSignature.{u} Bool) :=
  {metricAlphaEdge UnitIntervalRat.zero false true}

/-- `metricAlphaEqEdges` is finite. -/
instance instFiniteMetricAlphaEqEdges : Finite metricAlphaEqEdges.{u} :=
  Set.finite_singleton _

lemma card_metricAlphaArchPremises_lt (ε : UnitIntervalRat)
    (v₀ v₁ : (Cardinal.aleph.{u} 1).ord.ToType) :
    Cardinal.mk (Set.range fun δ : {δ : UnitIntervalRat // ε.1 < δ.1} ↦
      metricAlphaEdge.{u} δ.1 v₀ v₁) < Cardinal.aleph.{u} 1 := by
  have _ : Countable {δ : UnitIntervalRat // ε.1 < δ.1} :=
    Function.Injective.countable (f := fun δ ↦ (δ.1.1.num, δ.1.1.den)) fun _ _ h ↦
      Subtype.ext (Subtype.ext (Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
  have _ : Countable (Set.range fun δ : {δ : UnitIntervalRat // ε.1 < δ.1} ↦
      metricAlphaEdge.{u} δ.1 v₀ v₁) := (Set.countable_range _).to_subtype
  exact Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one

/-- Axiom scheme of `metricAlphaHornTheory`: the metric axioms `(Refl)`, `(Equal)`, `(Sym)`,
`(Triang)`, `(Up)`, `(Arch)` on `some ε`, plus explicit congruence under `=_0` for all symbols. -/
inductive MetricAlphaAxiom : HornFormula metricAlphaSignature.{u} (Cardinal.aleph.{u} 1) → Prop
  /-- `(Refl)`: `⇒ x =_0 x`. -/
  | refl : MetricAlphaAxiom ⟨∅, card_lt_of_finite_set _ _,
      .rel (metricAlphaEdge UnitIntervalRat.zero (hornVar _ 0) (hornVar _ 0))⟩
  /-- `(Equal)`: `x =_0 y ⇒ x = y`. -/
  | eq : MetricAlphaAxiom
      ⟨{metricAlphaEdge UnitIntervalRat.zero (hornVar _ 0) (hornVar _ 1)},
        card_lt_of_finite_set _ _, .eq (hornVar _ 0) (hornVar _ 1)⟩
  /-- `(Sym)`: `x =_ε y ⇒ y =_ε x`. -/
  | symm (ε : UnitIntervalRat) : MetricAlphaAxiom
      ⟨{metricAlphaEdge ε (hornVar _ 0) (hornVar _ 1)}, card_lt_of_finite_set _ _,
        .rel (metricAlphaEdge ε (hornVar _ 1) (hornVar _ 0))⟩
  /-- `(Triang)`: `{x =_ε y, y =_δ z} ⇒ x =_{ε + δ} z` for `ε + δ ≤ 1`. -/
  | triang (ε δ : UnitIntervalRat) (hsum : ε.1 + δ.1 ≤ 1) : MetricAlphaAxiom
      ⟨{metricAlphaEdge ε (hornVar _ 0) (hornVar _ 1),
        metricAlphaEdge δ (hornVar _ 1) (hornVar _ 2)}, card_lt_of_finite_set _ _,
        .rel (metricAlphaEdge ⟨ε.1 + δ.1, add_nonneg ε.2.1 δ.2.1, hsum⟩
          (hornVar _ 0) (hornVar _ 2))⟩
  /-- `(Up)`: `x =_ε y ⇒ x =_δ y` for `ε ≤ δ`. -/
  | up (ε δ : UnitIntervalRat) (hle : ε.1 ≤ δ.1) : MetricAlphaAxiom
      ⟨{metricAlphaEdge ε (hornVar _ 0) (hornVar _ 1)}, card_lt_of_finite_set _ _,
        .rel (metricAlphaEdge δ (hornVar _ 0) (hornVar _ 1))⟩
  /-- `(Arch)`: `{x =_δ y | δ > ε} ⇒ x =_ε y`. -/
  | arch (ε : UnitIntervalRat) : MetricAlphaAxiom
      ⟨Set.range fun δ : {δ : UnitIntervalRat // ε.1 < δ.1} ↦
          metricAlphaEdge δ.1 (hornVar _ 0) (hornVar _ 1),
        card_metricAlphaArchPremises_lt ε (hornVar _ 0) (hornVar _ 1),
        .rel (metricAlphaEdge ε (hornVar _ 0) (hornVar _ 1))⟩
  /-- Explicit congruence of every symbol under `metricAlphaEqEdges`. -/
  | congr (s : metricAlphaSignature.{u}.Symbol) :
      MetricAlphaAxiom (congrHornFormula (Cardinal.aleph.{u} 1) metricAlphaEqEdges.{u} s)

/-- `ℵ₁`-ary Horn theory of `1`-bounded metric spaces equipped with an arbitrary binary relation
`α`. -/
@[expose] def metricAlphaHornTheory :
    HornTheory metricAlphaSignature.{u} (Cardinal.aleph.{u} 1) :=
  ⟨{φ | MetricAlphaAxiom φ}⟩

/-- Axiom scheme of `metricTransAlphaHornTheory`: `MetricAlphaAxiom` plus transitivity of `α`. -/
inductive MetricTransAlphaAxiom :
    HornFormula metricAlphaSignature.{u} (Cardinal.aleph.{u} 1) → Prop
  /-- Any base metric/congruence axiom. -/
  | base {φ : HornFormula metricAlphaSignature.{u} (Cardinal.aleph.{u} 1)}
      (hφ : MetricAlphaAxiom φ) : MetricTransAlphaAxiom φ
  /-- Transitivity of `α`: `{α(x, y), α(y, z)} ⇒ α(x, z)`. -/
  | transAlpha : MetricTransAlphaAxiom
      ⟨{alphaRelEdge (hornVar _ 0) (hornVar _ 1), alphaRelEdge (hornVar _ 1) (hornVar _ 2)},
        card_lt_of_finite_set _ _, .rel (alphaRelEdge (hornVar _ 0) (hornVar _ 2))⟩

/-- `ℵ₁`-ary Horn theory of `1`-bounded metric spaces equipped with a transitive binary relation
`α`. -/
@[expose] def metricTransAlphaHornTheory :
    HornTheory metricAlphaSignature.{u} (Cardinal.aleph.{u} 1) :=
  ⟨{φ | MetricTransAlphaAxiom φ}⟩

/-- `metricAlphaHornTheory` expresses equality via `{x =_0 y}`. -/
instance instExpressesEqualityMetricAlphaHornTheory :
    metricAlphaHornTheory.{u}.ExpressesEquality where
  eqEdges := metricAlphaEqEdges.{u}
  eqEdges_nonempty := ⟨metricAlphaEdge UnitIntervalRat.zero false true, rfl⟩
  card_eqEdges_lt := card_lt_of_finite_set metricAlphaEqEdges.{u} (Cardinal.aleph.{u} 1)
  refl_axiom := by
    rintro ψ rfl
    have h : (metricAlphaEdge.{u} UnitIntervalRat.zero false true).map
        (fun _ ↦ hornVar (Cardinal.aleph.{u} 1) 0) =
        metricAlphaEdge UnitIntervalRat.zero (hornVar _ 0) (hornVar _ 0) := by simp
    exact ⟨hornVar _ 0, card_lt_of_finite_set _ _, h ▸ MetricAlphaAxiom.refl⟩
  entails_eq x y := by
    let κ := evalHornVar (Cardinal.aleph.{u} 1) x fun n ↦ if n = 1 then y else x
    simpa [κ] using HornEntails.step (H := metricAlphaHornTheory.{u})
      (E := metricAlphaEqEdges.{u}.image (fun ψ ↦ ψ.map (substPair x y))) MetricAlphaAxiom.eq κ
      (by rintro _ rfl; exact HornEntails.base ⟨_, rfl, by simp [κ]⟩)
  congr_axiom s := ⟨congrVarLeft _ 2, congrVarRight _ 2,
    card_congrPremises_lt _ metricAlphaEqEdges.{u} s, injective_sumElim_congrVar _ 2, .congr s⟩

/-- `metricTransAlphaHornTheory` expresses equality via `{x =_0 y}`. -/
instance instExpressesEqualityMetricTransAlphaHornTheory :
    metricTransAlphaHornTheory.{u}.ExpressesEquality where
  eqEdges := metricAlphaEqEdges.{u}
  eqEdges_nonempty := ⟨metricAlphaEdge UnitIntervalRat.zero false true, rfl⟩
  card_eqEdges_lt := card_lt_of_finite_set metricAlphaEqEdges.{u} (Cardinal.aleph.{u} 1)
  refl_axiom := by
    rintro ψ rfl
    have h : (metricAlphaEdge.{u} UnitIntervalRat.zero false true).map
        (fun _ ↦ hornVar (Cardinal.aleph.{u} 1) 0) =
        metricAlphaEdge UnitIntervalRat.zero (hornVar _ 0) (hornVar _ 0) := by simp
    exact ⟨hornVar _ 0, card_lt_of_finite_set _ _, .base (h ▸ MetricAlphaAxiom.refl)⟩
  entails_eq x y := by
    let κ := evalHornVar (Cardinal.aleph.{u} 1) x fun n ↦ if n = 1 then y else x
    simpa [κ] using HornEntails.step (H := metricTransAlphaHornTheory.{u})
      (E := metricAlphaEqEdges.{u}.image (fun ψ ↦ ψ.map (substPair x y)))
      (.base MetricAlphaAxiom.eq) κ (by rintro _ rfl; exact HornEntails.base ⟨_, rfl, by simp [κ]⟩)
  congr_axiom s := ⟨congrVarLeft _ 2, congrVarRight _ 2,
    card_congrPremises_lt _ metricAlphaEqEdges.{u} s, injective_sumElim_congrVar _ 2,
    .base (.congr s)⟩

/-- Syntactic entailment `{x =_{1/(n+1)} y | n : ℕ} ⊢ x = y` under `metricAlphaHornTheory`. -/
theorem metricAlphaHornTheory_entails_eq_of_inv_nat {Z : Type v} (x y : Z) :
    HornEntails metricAlphaHornTheory.{u}
      (Set.range fun n : ℕ ↦ metricAlphaEdge.{u} (UnitIntervalRat.invSucc n) x y) (.eq x y) := by
  let E := Set.range fun n : ℕ ↦ metricAlphaEdge.{u} (UnitIntervalRat.invSucc n) x y
  let κ : (Cardinal.aleph.{u} 1).ord.ToType → Z :=
    evalHornVar (Cardinal.aleph.{u} 1) x fun n ↦ if n = 1 then y else x
  have hpos (δ : UnitIntervalRat) (hδ : 0 < δ.1) :
      HornEntails metricAlphaHornTheory.{u} E (.rel (metricAlphaEdge δ x y)) := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    simpa [κ] using HornEntails.step (H := metricAlphaHornTheory.{u}) (E := E)
      (MetricAlphaAxiom.up (UnitIntervalRat.invSucc n) δ hn.le) κ
      (by rintro _ rfl; simpa [κ] using HornEntails.base (E := E) ⟨n, rfl⟩)
  have hzero : HornEntails metricAlphaHornTheory.{u} E
      (.rel (metricAlphaEdge UnitIntervalRat.zero x y)) := by
    simpa [κ] using HornEntails.step (H := metricAlphaHornTheory.{u}) (E := E)
      (MetricAlphaAxiom.arch UnitIntervalRat.zero) κ
      (by rintro _ ⟨δ, rfl⟩; simpa [κ] using hpos δ.1 δ.2)
  simpa [κ] using HornEntails.step (H := metricAlphaHornTheory.{u}) (E := E)
    MetricAlphaAxiom.eq κ (by rintro _ rfl; simpa [κ] using hzero)

private lemma hornEntails_metricAlpha_to_transAlpha {Z : Type v}
    {E : Set (RelEdge metricAlphaSignature.{u} Z)} {c : HornConcl metricAlphaSignature.{u} Z}
    (hc : HornEntails metricAlphaHornTheory.{u} E c) :
    HornEntails metricTransAlphaHornTheory.{u} E c := by
  induction hc with
  | base he => exact .base he
  | refl z => exact .refl z
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr _ _ ihf ihfg => exact .congr ihf ihfg
  | step hφ κ _ ih => exact .step (MetricTransAlphaAxiom.base hφ) κ ih

/-- Syntactic entailment `{x =_{1/(n+1)} y | n : ℕ} ⊢ x = y` under
`metricTransAlphaHornTheory`. -/
theorem metricTransAlphaHornTheory_entails_eq_of_inv_nat {Z : Type v} (x y : Z) :
    HornEntails metricTransAlphaHornTheory.{u}
      (Set.range fun n : ℕ ↦ metricAlphaEdge.{u} (UnitIntervalRat.invSucc n) x y) (.eq x y) :=
  hornEntails_metricAlpha_to_transAlpha (metricAlphaHornTheory_entails_eq_of_inv_nat x y)

/-- Edge set on `X : OneBoundedMet` encoding distances `≤ ε` for `some ε` and `R` for `α`. -/
@[expose] def metricAlphaRelEdges (X : OneBoundedMet.{u}) (R : X → X → Prop) :
    Set (RelEdge metricAlphaSignature.{u} X) :=
  binRelEdges fun s x y ↦ match s.down with
    | some ε => dist x y ≤ (ε.1 : ℝ)
    | none => R x y

@[simp, grind =] lemma mem_metricAlphaRelEdges_metric (X : OneBoundedMet.{u}) (R : X → X → Prop)
    (ε : UnitIntervalRat) (x y : X) :
    metricAlphaEdge ε x y ∈ metricAlphaRelEdges X R ↔ dist x y ≤ (ε.1 : ℝ) := by
  simp [metricAlphaRelEdges]

@[simp, grind =] lemma mem_metricAlphaRelEdges_alpha (X : OneBoundedMet.{u}) (R : X → X → Prop)
    (x y : X) :
    alphaRelEdge x y ∈ metricAlphaRelEdges X R ↔ R x y := by
  simp [metricAlphaRelEdges]

private lemma metricAlphaRelEdges_isModel_metricAxiom (X : OneBoundedMet.{u}) (R : X → X → Prop)
    {φ : HornFormula metricAlphaSignature.{u} (Cardinal.aleph.{u} 1)} (hφ : MetricAlphaAxiom φ) :
    RelStr.SatisfiesFormula ⟨X, metricAlphaRelEdges X R⟩ φ := by
  rcases hφ with _ | _ | ⟨ε⟩ | ⟨ε, δ, hsum⟩ | ⟨ε, δ, hle⟩ | ⟨ε⟩ | ⟨s⟩
  · rw [RelStr.satisfiesFormula_def]; intro κ _
    exact (RelStr.models_iff ⟨X, metricAlphaRelEdges X R⟩ _).2 (by simp)
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    exact dist_le_zero.1 (by simpa [RelStr.models_iff] using hp _ (Set.mem_singleton _))
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    have hd : dist (κ (hornVar _ 0)) (κ (hornVar _ 1)) ≤ (ε.1 : ℝ) := by
      simpa [RelStr.models_iff] using hp _ (Set.mem_singleton _)
    exact (RelStr.models_iff ⟨X, metricAlphaRelEdges X R⟩ _).2 (by simpa [dist_comm] using hd)
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    have hd₁ : dist (κ (hornVar _ 0)) (κ (hornVar _ 1)) ≤ (ε.1 : ℝ) := by
      simpa [RelStr.models_iff] using hp _ (Or.inl rfl)
    have hd₂ : dist (κ (hornVar _ 1)) (κ (hornVar _ 2)) ≤ (δ.1 : ℝ) := by
      simpa [RelStr.models_iff] using hp _ (Or.inr rfl)
    exact (RelStr.models_iff ⟨X, metricAlphaRelEdges X R⟩ _).2
      (by simpa [Rat.cast_add] using (dist_triangle _ _ _).trans (add_le_add hd₁ hd₂))
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    have hd : dist (κ (hornVar _ 0)) (κ (hornVar _ 1)) ≤ (ε.1 : ℝ) := by
      simpa [RelStr.models_iff] using hp _ (Set.mem_singleton _)
    exact (RelStr.models_iff ⟨X, metricAlphaRelEdges X R⟩ _).2
      (by simpa using hd.trans (Rat.cast_le.2 hle))
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    refine (RelStr.models_iff ⟨X, metricAlphaRelEdges X R⟩ _).2 ?_
    rw [binRelEdge_map, mem_metricAlphaRelEdges_metric]
    by_cases hε1 : ε.1 = 1
    · simpa [hε1] using X.dist_le_one (κ (hornVar _ 0)) (κ (hornVar _ 1))
    · have hε_lt : (ε.1 : ℝ) < 1 := by exact_mod_cast lt_of_le_of_ne ε.2.2 hε1
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      obtain ⟨δ, hδ_gt, hδ_lt⟩ := exists_unitIntervalRat_btwn' (Rat.cast_nonneg.2 ε.2.1) hε_lt hη
      have hd : dist (κ (hornVar _ 0)) (κ (hornVar _ 1)) ≤ (δ.1 : ℝ) := by
        simpa [RelStr.models_iff] using hp _ ⟨⟨δ, Rat.cast_lt.1 hδ_gt⟩, rfl⟩
      exact hd.trans_lt hδ_lt
  · refine satisfiesFormula_congrHornFormula (X := ⟨X, metricAlphaRelEdges X R⟩)
      (fun a b h ↦ ?_) s
    exact dist_le_zero.1 (by simpa using h (metricAlphaEdge UnitIntervalRat.zero false true) rfl)

/-- For any `X : OneBoundedMet` and binary relation `R` on `X`, `⟨X, metricAlphaRelEdges X R⟩` is
a model of `metricAlphaHornTheory`. -/
theorem isModel_metricAlpha (X : OneBoundedMet.{u}) (R : X → X → Prop) :
    metricAlphaHornTheory.{u}.IsModel ⟨X, metricAlphaRelEdges X R⟩ := by
  rw [HornTheory.isModel_def]
  exact fun _ hφ ↦ metricAlphaRelEdges_isModel_metricAxiom X R hφ

/-- If `R` is transitive, then `⟨X, metricAlphaRelEdges X R⟩` is a model of
`metricTransAlphaHornTheory`. -/
theorem isModel_metricTransAlpha (X : OneBoundedMet.{u}) (R : X → X → Prop)
    (htrans : ∀ x y z : X, R x y → R y z → R x z) :
    metricTransAlphaHornTheory.{u}.IsModel ⟨X, metricAlphaRelEdges X R⟩ := by
  rw [HornTheory.isModel_def]; rintro _ (⟨hφ⟩ | _)
  · exact metricAlphaRelEdges_isModel_metricAxiom X R hφ
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    have h₁ : R (κ (hornVar _ 0)) (κ (hornVar _ 1)) := by
      simpa [RelStr.models_iff] using hp _ (Or.inl rfl)
    have h₂ : R (κ (hornVar _ 1)) (κ (hornVar _ 2)) := by
      simpa [RelStr.models_iff] using hp _ (Or.inr rfl)
    exact (RelStr.models_iff ⟨X, metricAlphaRelEdges X R⟩ _).2 (by simpa using htrans _ _ _ h₁ h₂)

/-- Forgetful reduction from `HornModel metricAlphaHornTheory` to `HornModel metricHornTheory`,
discarding `α`-edges. -/
@[expose] def toMetricHornModel (M : HornModel metricAlphaHornTheory.{u}) :
    HornModel metricHornTheory.{u} where
  obj := ⟨M.obj.carrier, {e : RelEdge metricRelSignature.{u} M |
    (⟨ULift.up (some e.rel.down), e.args⟩ : RelEdge metricAlphaSignature.{u} M) ∈ M.obj.edges}⟩
  property := by
    let liftE (e : RelEdge metricRelSignature.{u} (Cardinal.aleph.{u} 1).ord.ToType) :
        RelEdge metricAlphaSignature.{u} (Cardinal.aleph.{u} 1).ord.ToType :=
      ⟨ULift.up (some e.rel.down), e.args⟩
    let liftC : HornConcl metricRelSignature.{u} (Cardinal.aleph.{u} 1).ord.ToType →
        HornConcl metricAlphaSignature.{u} (Cardinal.aleph.{u} 1).ord.ToType
      | .rel e => .rel (liftE e)
      | .eq x y => .eq x y
    have liftE_metricEdge {ε : UnitIntervalRat} {x y : (Cardinal.aleph.{u} 1).ord.ToType} :
        liftE (metricEdge ε x y) = metricAlphaEdge ε x y := rfl
    have hsat {φ : HornFormula metricRelSignature.{u} (Cardinal.aleph.{u} 1)}
        (hφ : MetricAlphaAxiom ⟨liftE '' φ.premises,
          Cardinal.mk_image_le.trans_lt φ.card_premises_lt, liftC φ.concl⟩) :
        RelStr.SatisfiesFormula ⟨M.obj.carrier, {e : RelEdge metricRelSignature.{u} M |
          (⟨ULift.up (some e.rel.down), e.args⟩ : RelEdge metricAlphaSignature.{u} M) ∈
            M.obj.edges}⟩ φ := by
      rw [RelStr.satisfiesFormula_def]; intro κ hp
      have hm := M.2 _ hφ κ fun e ⟨e₀, he₀, he⟩ ↦ by
        subst he; exact hp e₀ he₀
      rcases φ with ⟨_, _, c | ⟨u, v⟩⟩ <;> exact hm
    rw [HornTheory.isModel_def]
    rintro _ (_ | _ | ⟨ε⟩ | ⟨ε, δ, hsum⟩ | ⟨ε, δ, hle⟩ | ⟨ε⟩ | ⟨s⟩)
    · exact hsat (by simpa [liftE, liftC, liftE_metricEdge] using MetricAlphaAxiom.refl)
    · exact hsat (by simpa [liftE, liftC, liftE_metricEdge] using MetricAlphaAxiom.eq)
    · exact hsat (by simpa [liftE, liftC, liftE_metricEdge] using MetricAlphaAxiom.symm ε)
    · exact hsat (by
        simpa [liftE, liftC, liftE_metricEdge, Set.image_pair] using
          MetricAlphaAxiom.triang ε δ hsum)
    · exact hsat (by simpa [liftE, liftC, liftE_metricEdge] using MetricAlphaAxiom.up ε δ hle)
    · exact hsat (by
        simpa [liftE, liftC, liftE_metricEdge, ← Set.range_comp, Function.comp_def] using
          MetricAlphaAxiom.arch ε)
    · refine satisfiesFormula_congrHornFormula (fun a b h ↦ ?_) s
      refine (HornTheory.models_eqEdges_iff_eq metricAlphaHornTheory.{u} M a b).1 ?_
      rintro _ rfl
      have h0 := h (metricEdge UnitIntervalRat.zero false true) rfl
      rw [RelStr.models_iff, binRelEdge_map]; rw [binRelEdge_map] at h0; exact h0

/-- Forgetful reduction from `HornModel metricTransAlphaHornTheory` to
`HornModel metricAlphaHornTheory`. -/
@[expose] def toMetricAlphaHornModel (M : HornModel metricTransAlphaHornTheory.{u}) :
    HornModel metricAlphaHornTheory.{u} :=
  ⟨M.obj, fun _ hφ ↦ M.2 _ (.base hφ)⟩

private lemma metricAlpha_models_refl (M : HornModel metricAlphaHornTheory.{u})
    (ε : UnitIntervalRat) (x : M) :
    metricAlphaEdge ε x x ∈ M.obj.edges :=
  (mem_edges_metricEdge_iff_dist_le (toMetricHornModel M) ε x x).2
    ((dist_self _).le.trans (Rat.cast_nonneg.2 ε.2.1))

private lemma metricAlpha_models_one (M : HornModel metricAlphaHornTheory.{u}) (x y : M) :
    metricAlphaEdge UnitIntervalRat.one x y ∈ M.obj.edges :=
  models_metric_one (toMetricHornModel M) x y

private lemma metricAlpha_eq_of_inv_nat (M : HornModel metricAlphaHornTheory.{u}) (x y : M)
    (h : ∀ n : ℕ, metricAlphaEdge (UnitIntervalRat.invSucc n) x y ∈ M.obj.edges) : x = y := by
  apply hornModelDist_eq_zero (toMetricHornModel M)
  refine le_antisymm (le_of_forall_pos_lt_add fun η hη ↦ ?_) (hornModelDist_nonneg _ _ _)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  have hle := (models_metricEdge_iff_dist_le (toMetricHornModel M)
    (UnitIntervalRat.invSucc n) x y).1 (h n)
  exact (hle.trans_lt (by simpa using hn)).trans_eq (zero_add η).symm

/-- Discrete `1`-bounded metric space on `S` (`dist x y = if x = y then 0 else 1`). -/
@[expose] def discreteOneBoundedMet (S : Type u) [DecidableEq S] : OneBoundedMet.{u} where
  carrier := S
  instMetricSpace :=
    { dist := fun x y ↦ if x = y then 0 else 1
      dist_self := fun _ ↦ by simp
      dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]
      dist_triangle := fun x y z ↦ by
        by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;>
          simp_all
      edist := fun x y ↦ ENNReal.ofReal (if x = y then 0 else 1)
      edist_dist := fun _ _ ↦ rfl
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        by_contra hne; simp [hne] at h }
  dist_le_one _ _ := by
    change (if _ = _ then (0 : ℝ) else 1) ≤ 1
    split_ifs <;> norm_num

private lemma dist_discreteOneBoundedMet {S : Type u} [DecidableEq S] (x y : S) :
    @dist (discreteOneBoundedMet S).carrier (discreteOneBoundedMet S).instMetricSpace.toDist x y =
      if x = y then 0 else 1 := rfl

private noncomputable def clusterMet {S : Type u} {I : Type*} [DecidableEq S] [DecidableEq I]
    (cluster : S → I) (n : ℕ) : OneBoundedMet.{u} where
  carrier := S
  instMetricSpace :=
    { dist := fun x y ↦ if x = y then 0 else
        if cluster x = cluster y then 1 / (n + 1 : ℝ) else 1
      dist_self := fun _ ↦ by simp
      dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]
      dist_triangle := fun x y z ↦ by
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        have hle1 : (1 / (n + 1 : ℝ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        by_cases hxz : x = z
        · subst hxz; simp only [↓reduceIte]; split_ifs <;> linarith
        · by_cases hxy : x = y
          · subst hxy; simp [hxz]
          · by_cases hyz : y = z
            · subst hyz; simp [hxz]
            · simp only [hxz, hxy, hyz, ↓reduceIte]
              split_ifs
              all_goals try linarith
              exact absurd (‹cluster x = cluster y›.trans ‹cluster y = cluster z›)
                ‹¬ cluster x = cluster z›
      edist := fun x y ↦ ENNReal.ofReal (if x = y then 0 else
        if cluster x = cluster y then 1 / (n + 1 : ℝ) else 1)
      edist_dist := fun _ _ ↦ rfl
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        by_contra hne; simp only [hne, ↓reduceIte, one_div] at h; split_ifs at h
        · exact inv_ne_zero (by positivity) h
        · norm_num at h }
  dist_le_one _ _ := by
    change (if _ = _ then (0 : ℝ) else if _ = _ then 1 / (n + 1 : ℝ) else 1) ≤ 1
    split_ifs <;> first | exact zero_le_one | exact le_rfl |
      exact div_le_one_of_le₀ (by linarith) (by positivity)

private lemma dist_clusterMet {S : Type u} {I : Type*} [DecidableEq S] [DecidableEq I]
    (cluster : S → I) (n : ℕ) (x y : S) :
    @dist (clusterMet cluster n).carrier (clusterMet cluster n).instMetricSpace.toDist x y =
      if x = y then 0 else if cluster x = cluster y then 1 / (n + 1 : ℝ) else 1 := rfl

private lemma mem_discreteAlpha_alpha {S : Type u} [DecidableEq S] (R : S → S → Prop) (x y : S) :
    alphaRelEdge x y ∈ metricAlphaRelEdges (discreteOneBoundedMet S) R ↔ R x y :=
  mem_metricAlphaRelEdges_alpha (discreteOneBoundedMet S) R x y

private lemma mem_discreteAlpha_metric {S : Type u} [DecidableEq S] (R : S → S → Prop)
    (ε : UnitIntervalRat) (x y : S) :
    metricAlphaEdge ε x y ∈ metricAlphaRelEdges (discreteOneBoundedMet S) R ↔
      (if x = y then (0 : ℝ) else 1) ≤ (ε.1 : ℝ) :=
  mem_metricAlphaRelEdges_metric (discreteOneBoundedMet S) R ε x y

private lemma mem_clusterAlpha_alpha {S : Type u} {I : Type*} [DecidableEq S] [DecidableEq I]
    (cluster : S → I) (n : ℕ) (R : S → S → Prop) (x y : S) :
    alphaRelEdge x y ∈ metricAlphaRelEdges (clusterMet cluster n) R ↔ R x y :=
  mem_metricAlphaRelEdges_alpha (clusterMet cluster n) R x y

private lemma mem_clusterAlpha_metric {S : Type u} {I : Type*} [DecidableEq S] [DecidableEq I]
    (cluster : S → I) (n : ℕ) (R : S → S → Prop) (ε : UnitIntervalRat) (x y : S) :
    metricAlphaEdge ε x y ∈ metricAlphaRelEdges (clusterMet cluster n) R ↔
      (if x = y then (0 : ℝ) else if cluster x = cluster y then 1 / (n + 1 : ℝ) else 1) ≤
        (ε.1 : ℝ) :=
  mem_metricAlphaRelEdges_metric (clusterMet cluster n) R ε x y

/-- Underlying `RelStr` of the two-point discrete space `X = {0, 2}` (`ULift Bool`) with single
`α`-edge `α(false, true)`. -/
@[expose] def x0RelStr : RelStr metricAlphaSignature.{u} :=
  ⟨ULift.{u} Bool, metricAlphaRelEdges (discreteOneBoundedMet (ULift.{u} Bool))
    (fun x y ↦ x = ⟨false⟩ ∧ y = ⟨true⟩)⟩

/-- Two-point object `X = {0, 2}` with discrete metric and `α(0, 2)` in
`HornModel metricAlphaHornTheory`. -/
@[expose] def x0MetricAlpha : HornModel metricAlphaHornTheory.{u} :=
  ⟨x0RelStr, isModel_metricAlpha (discreteOneBoundedMet (ULift.{u} Bool))
    (fun x y ↦ x = ⟨false⟩ ∧ y = ⟨true⟩)⟩

/-- Two-point object `X = {0, 2}` with discrete metric and `α(0, 2)` in
`HornModel metricTransAlphaHornTheory`. -/
@[expose] def x0TransAlpha : HornModel metricTransAlphaHornTheory.{u} :=
  ⟨x0RelStr, isModel_metricTransAlpha (discreteOneBoundedMet (ULift.{u} Bool))
    (fun x y ↦ x = ⟨false⟩ ∧ y = ⟨true⟩)
    (fun _ _ _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ by cases h1.symm.trans h2)⟩

private lemma mem_x0RelStr_edges {e : RelEdge metricAlphaSignature.{u} (ULift.{u} Bool)}
    (he : e ∈ x0RelStr.edges) :
    e = alphaRelEdge (⟨false⟩ : ULift.{u} Bool) ⟨true⟩ ∨
      (∃ (a : ULift.{u} Bool) (ε : UnitIntervalRat), e = metricAlphaEdge ε a a) ∨
      (∃ a b : ULift.{u} Bool, a ≠ b ∧ e = metricAlphaEdge UnitIntervalRat.one a b) := by
  obtain ⟨⟨s⟩, a, b, rfl⟩ := exists_binRelEdge e
  cases s with
  | none =>
    rcases (mem_discreteAlpha_alpha (fun x y : ULift.{u} Bool ↦ x = ⟨false⟩ ∧ y = ⟨true⟩)
      a b).1 he with ⟨rfl, rfl⟩
    exact Or.inl rfl
  | some ε =>
    have he' := (mem_discreteAlpha_metric (fun x y : ULift.{u} Bool ↦ x = ⟨false⟩ ∧ y = ⟨true⟩)
      ε a b).1 he
    by_cases hab : a = b
    · subst hab; exact Or.inr (Or.inl ⟨a, ε, rfl⟩)
    · simp only [hab, ↓reduceIte] at he'
      have hε1 : ε = UnitIntervalRat.one := Subtype.ext (le_antisymm ε.2.2 (by exact_mod_cast he'))
      subst hε1; exact Or.inr (Or.inr ⟨a, b, hab, rfl⟩)

private lemma discrete_metricAlpha_entails_all {Z : Type v}
    (E : Set (RelEdge metricAlphaSignature.{u} Z)) (g : ULift.{u} Bool → Z)
    (halpha : HornEntails metricAlphaHornTheory.{u} E
      (.rel (alphaRelEdge (g ⟨false⟩) (g ⟨true⟩)))) :
    ∀ ⦃e : RelEdge metricAlphaSignature.{u} x0RelStr⦄, e ∈ x0RelStr.edges →
      HornEntails metricAlphaHornTheory.{u} E (.rel (e.map g)) := by
  change ∀ ⦃e : RelEdge metricAlphaSignature.{u} (ULift.{u} Bool)⦄,
    e ∈ x0RelStr.edges → HornEntails metricAlphaHornTheory.{u} E (.rel (e.map g))
  intro e he
  rcases mem_x0RelStr_edges he with rfl | ⟨a, ε, rfl⟩ | ⟨a, b, _, rfl⟩
  · simpa [binRelEdge_map] using halpha
  · rw [binRelEdge_map]
    have h0 : HornEntails metricAlphaHornTheory.{u} E
        (.rel (metricAlphaEdge UnitIntervalRat.zero (g a) (g a))) := by
      simpa using HornEntails.step (H := metricAlphaHornTheory.{u}) (E := E)
        MetricAlphaAxiom.refl (fun _ ↦ g a) (by rintro _ ⟨⟩)
    simpa using HornEntails.step (H := metricAlphaHornTheory.{u}) (E := E)
      (MetricAlphaAxiom.up UnitIntervalRat.zero ε ε.2.1)
      (evalHornVar _ (g a) fun _ ↦ g a) (by rintro _ rfl; simpa using h0)
  · rw [binRelEdge_map]
    simpa using HornEntails.step (H := metricAlphaHornTheory.{u}) (E := E)
      (MetricAlphaAxiom.arch UnitIntervalRat.one)
      (evalHornVar _ (g a) fun | 0 => g a | _ => g b)
      (by rintro _ ⟨δ, rfl⟩; exact absurd δ.2 (not_lt.2 δ.1.2.2))

private def x0RelStr_hom_to_model {M : HornModel metricAlphaHornTheory.{u}}
    (g : ULift.{u} Bool → M) (halpha : alphaRelEdge (g ⟨false⟩) (g ⟨true⟩) ∈ M.obj.edges) :
    x0RelStr ⟶ M.obj :=
  ⟨g, by
    change ∀ e : RelEdge metricAlphaSignature.{u} (ULift.{u} Bool),
      e ∈ x0RelStr.edges → e.map g ∈ M.obj.edges
    intro e he
    rcases mem_x0RelStr_edges he with rfl | ⟨a, ε, rfl⟩ | ⟨a, b, _, rfl⟩
    · simpa [binRelEdge_map] using halpha
    · rw [binRelEdge_map]; exact metricAlpha_models_refl M ε (g a)
    · rw [binRelEdge_map]; exact metricAlpha_models_one M (g a) (g b)⟩

private lemma x0RelStr_hom_alpha {M : RelStr metricAlphaSignature.{u}} (f : x0RelStr ⟶ M) :
    alphaRelEdge (f ⟨false⟩) (f ⟨true⟩) ∈ M.edges :=
  let he : alphaRelEdge (⟨false⟩ : x0RelStr) ⟨true⟩ ∈ x0RelStr.edges :=
    (mem_metricAlphaRelEdges_alpha (discreteOneBoundedMet (ULift.{u} Bool))
      (fun x y ↦ x = ⟨false⟩ ∧ y = ⟨true⟩) ⟨false⟩ ⟨true⟩).2 ⟨rfl, rfl⟩
  (congrArg (· ∈ M.edges)
    (binRelEdge_map (⇑f) (ULift.up none) (⟨false⟩ : x0RelStr) ⟨true⟩)).mp (f.map_edges he)

private lemma x0MetricAlpha_hom_alpha {M : RelStr metricAlphaSignature.{u}}
    (f : x0MetricAlpha.obj ⟶ M) : alphaRelEdge (f ⟨false⟩) (f ⟨true⟩) ∈ M.edges :=
  x0RelStr_hom_alpha f

private lemma x0TransAlpha_hom_alpha {M : RelStr metricAlphaSignature.{u}}
    (f : x0TransAlpha.obj ⟶ M) : alphaRelEdge (f ⟨false⟩) (f ⟨true⟩) ∈ M.edges :=
  x0RelStr_hom_alpha f

end MetricAlphaTheory

/-! ### 2. Remark 3.17(1): `X`-Covers vs Weak `ℵ₀`-Presentability -/

section Remark317Part1
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}}

/-- An `X`-cover of a Horn model `X : HornModel H`: an edge set `edges` on the carrier of `X`
itself syntactically entailing every edge in `X.obj.edges`. -/
structure HornXCover (H : HornTheory sig lam) (X : HornModel H) : Type u where
  /-- Set of `sig`-edges on `X`. -/
  edges : Set (RelEdge sig X)
  /-- Every edge of `X` is syntactically entailed by `edges`. -/
  entails_edges : ∀ ⦃e : RelEdge sig X⦄, e ∈ X.obj.edges → HornEntails H edges (.rel e)

namespace HornXCover
variable {H : HornTheory sig lam} {X : HornModel H}

/-- Underlying relational structure `⟨X, C.edges⟩` of an `X`-cover `C`. -/
@[expose] def struct (C : HornXCover H X) : RelStr sig := ⟨X, C.edges⟩

@[simp, grind =] lemma struct_edges (C : HornXCover H X) : C.struct.edges = C.edges := rfl

/-- Coercion of an `X`-cover `C` to a general cover `(X, C.edges)` with inclusion `id`. -/
@[expose] def toHornCover (C : HornXCover H X) : HornCover H X where
  Y := X
  inj := _root_.id
  injective := Function.injective_id
  edges := C.edges
  entails_edges _ he := by rw [RelEdge.map_id]; exact C.entails_edges he

/-- Canonical `X`-cover morphism `r_{(X, E)} : X ⟶ Refl(X, E)` in `HornModel H`. -/
def coverHom (C : HornXCover H X) : X ⟶ (hornReflector H).obj C.struct :=
  ObjectProperty.homMk
    ⟨hornReflection H C.struct, fun e he ↦
      (mem_hornReflectStr_edges_map_mk_iff H C.struct e).2 (C.entails_edges he)⟩

@[simp, grind =] lemma coverHom_hom_apply (C : HornXCover H X) (x : X) :
    C.coverHom.hom x = Quotient.mk (hornSetoid H C.struct) x := by rfl

/-- Inclusion `⟨X, E'⟩ ⟶ C.struct` in `RelStr sig` carried by `id` for `E' ⊆ C.edges`. -/
def subIncl (C : HornXCover H X) {E' : Set (RelEdge sig X)} (hE' : E' ⊆ C.edges) :
    (⟨X, E'⟩ : RelStr sig) ⟶ C.struct :=
  ⟨_root_.id, fun _ he ↦ hE' he⟩

@[simp, grind =] lemma subIncl_apply (C : HornXCover H X) {E' : Set (RelEdge sig X)}
    (hE' : E' ⊆ C.edges) (x : X) : C.subIncl hE' x = x := by rfl

/-- Tautological self-`X`-cover `(X, X.edges)` of a Horn model `X`. -/
@[expose] def id (H : HornTheory sig lam) (X : HornModel H) : HornXCover H X where
  edges := X.obj.edges
  entails_edges _ he := .base he

@[simp, grind =] lemma id_edges (H : HornTheory sig lam) (X : HornModel H) :
    (HornXCover.id H X).edges = X.obj.edges := rfl

end HornXCover

/-- Relaxed `κ`-compactness over `X`-covers: every `X`-cover `C` admits a `< κ`-sized subset
`E' ⊆ C.edges` and a morphism `f : X ⟶ Refl(X, E')` factoring `C.coverHom`. -/
def IsCardinalXCompact (H : HornTheory sig lam) (κ : Cardinal.{u}) (X : HornModel H) : Prop :=
  ∀ C : HornXCover H X, ∃ (E' : Set (RelEdge sig X)) (hE' : E' ⊆ C.edges),
    Cardinal.mk E' < κ ∧ ∃ f : X ⟶ (hornReflector H).obj ⟨X, E'⟩,
      f ≫ (hornReflector H).map (C.subIncl hE') = C.coverHom

lemma isCardinalXCompact_def (H : HornTheory sig lam) (κ : Cardinal.{u}) (X : HornModel H) :
    IsCardinalXCompact H κ X ↔
      ∀ C : HornXCover H X, ∃ (E' : Set (RelEdge sig X)) (hE' : E' ⊆ C.edges),
        Cardinal.mk E' < κ ∧ ∃ f : X ⟶ (hornReflector H).obj ⟨X, E'⟩,
          f ≫ (hornReflector H).map (C.subIncl hE') = C.coverHom := by rfl

@[simp, grind =] theorem isCardinalXCompact_iff (H : HornTheory sig lam) (κ : Cardinal.{u})
    (X : HornModel H) :
    IsCardinalXCompact H κ X ↔
      ∀ C : HornXCover H X, ∃ (E' : Set (RelEdge sig X)) (hE' : E' ⊆ C.edges),
        Cardinal.mk E' < κ ∧ ∃ f : X ⟶ (hornReflector H).obj ⟨X, E'⟩,
          f ≫ (hornReflector H).map (C.subIncl hE') = C.coverHom := by rfl

/-- Every `κ`-compact Horn model satisfies the relaxed `X`-cover compactness condition. -/
theorem IsCardinalCompact.isCardinalXCompact {H : HornTheory sig lam} {κ : Cardinal.{u}}
    {X : HornModel H} (hX : IsCardinalCompact H κ X) : IsCardinalXCompact H κ X := fun C ↦ by
  rw [isCardinalCompact_iff] at hX
  obtain ⟨E', hE', hcard, f, hf⟩ := hX C.toHornCover
  refine ⟨E', hE', hcard, f, ?_⟩
  have hsub : C.toHornCover.subIncl hE' = C.subIncl hE' :=
    RelStr.hom_ext fun y ↦ (HornCover.subIncl_apply _ _ y).trans (C.subIncl_apply hE' y).symm
  have hcov : C.toHornCover.coverHom = C.coverHom := by
    ext1; ext x
    exact (HornCover.coverHom_hom_apply _ x).trans (C.coverHom_hom_apply x).symm
  rwa [hsub, hcov] at hf

/-- **Disproof of false parenthetical in Remark 3.17(1) (`monad-presentations.tex:1184–1185`)**:
not every `X`-cover of `x0TransAlpha` contains `α(0, 2)`; for instance
`{α(0, 0)} ∪ {0 =_{1/(n+1)} 2 | n : ℕ}` entails `0 = 2` and hence `α(0, 2)` via congruence. -/
theorem exists_metricTransAlpha_xCover_not_mem_alpha02 :
    ∃ C : HornXCover metricTransAlphaHornTheory.{u} x0TransAlpha,
      alphaRelEdge (⟨false⟩ : ULift.{u} Bool) ⟨true⟩ ∉ C.edges := by
  let E : Set (RelEdge metricAlphaSignature.{u} x0TransAlpha) :=
    {alphaRelEdge (⟨false⟩ : ULift.{u} Bool) ⟨false⟩} ∪
      Set.range fun n : ℕ ↦
        metricAlphaEdge (UnitIntervalRat.invSucc n) (⟨false⟩ : ULift.{u} Bool) ⟨true⟩
  have heq : HornEntails metricAlphaHornTheory.{u} E
      (.eq (⟨false⟩ : ULift.{u} Bool) ⟨true⟩) :=
    (metricAlphaHornTheory_entails_eq_of_inv_nat (⟨false⟩ : ULift.{u} Bool) ⟨true⟩).mono
      Set.subset_union_right
  have halpha : HornEntails metricAlphaHornTheory.{u} E
      (.rel (alphaRelEdge (⟨false⟩ : ULift.{u} Bool) ⟨true⟩)) := by
    have h00 : HornEntails metricAlphaHornTheory.{u} E
        (.rel (alphaRelEdge (⟨false⟩ : ULift.{u} Bool) ⟨false⟩)) :=
      .base (Or.inl rfl)
    refine .congr h00 fun i ↦ ?_
    fin_cases i
    · exact .refl _
    · exact heq
  refine ⟨⟨E, fun e he ↦ hornEntails_metricAlpha_to_transAlpha
    (discrete_metricAlpha_entails_all E _root_.id halpha ((RelEdge.map_id e).symm ▸ he))⟩, ?_⟩
  rintro (h00 | ⟨n, hn⟩)
  · have h := (binRelEdge_inj.1 h00).2.2; cases h
  · have h := (binRelEdge_inj.1 hn).1; cases h

private lemma transGen_bool_aux {α : Type u} {r : α → α → Prop} {u v a b : α}
    (h2 : ∀ z : α, z = u ∨ z = v) (h : Relation.TransGen r a b) : a ≠ b → r a b := by
  induction h with
  | single hxy => intro _; exact hxy
  | @tail c d _ hcd ih =>
    intro had
    rcases h2 a with rfl | rfl <;> rcases h2 d with rfl | rfl <;> rcases h2 c with rfl | rfl <;>
      first | exact hcd | exact ih had | exact absurd rfl had

/-- **Remark 3.17(1) (`rem:compact`, positive half)**: `x0TransAlpha` satisfies relaxed
`ℵ₀`-compactness over `X`-covers. -/
theorem isCardinalXCompact_metricTransAlpha_x0 :
    IsCardinalXCompact metricTransAlphaHornTheory.{u} Cardinal.aleph0.{u} x0TransAlpha := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  rw [isCardinalXCompact_iff]; intro C
  have he0 : alphaRelEdge (⟨false⟩ : x0TransAlpha) ⟨true⟩ ∈ x0TransAlpha.obj.edges :=
    (mem_metricAlphaRelEdges_alpha (discreteOneBoundedMet (ULift.{u} Bool))
      (fun x y ↦ x = ⟨false⟩ ∧ y = ⟨true⟩) ⟨false⟩ ⟨true⟩).2 ⟨rfl, rfl⟩
  have hEnt : HornEntails metricTransAlphaHornTheory.{u} C.edges
      (.rel (alphaRelEdge (⟨false⟩ : x0TransAlpha) ⟨true⟩)) :=
    C.entails_edges he0
  by_cases heq : HornEntails metricTransAlphaHornTheory.{u} C.edges
      (.eq (⟨false⟩ : x0TransAlpha) ⟨true⟩)
  · have hex : ∃ u v : x0TransAlpha, alphaRelEdge u v ∈ C.edges := by
      by_contra hno
      let M₁ : HornModel metricTransAlphaHornTheory.{u} :=
        ⟨⟨ULift.{u} PUnit.{1},
          metricAlphaRelEdges (discreteOneBoundedMet (ULift.{u} PUnit.{1})) (fun _ _ ↦ False)⟩,
          isModel_metricTransAlpha (discreteOneBoundedMet (ULift.{u} PUnit.{1})) (fun _ _ ↦ False)
            fun _ _ _ h _ ↦ h⟩
      let f₁ : x0TransAlpha → M₁.obj := fun _ ↦ ⟨()⟩
      have hv : ∀ e ∈ C.edges, M₁.obj.Models (e.map f₁) := by
        intro e he
        obtain ⟨⟨s⟩, a, b, rfl⟩ := exists_binRelEdge e
        cases s with
        | none => exact absurd ⟨a, b, he⟩ hno
        | some ε =>
          dsimp only [M₁]; rw [RelStr.models_iff, binRelEdge_map]
          exact (mem_discreteAlpha_metric (fun _ _ : ULift.{u} PUnit.{1} ↦ False) ε _ _).2
            (by simp [f₁, Rat.cast_nonneg.2 ε.2.1])
      have hfalse := hEnt.sound M₁.2 f₁ hv
      rw [HornConcl.map_rel, RelStr.satisfiesConcl_rel, RelStr.models_iff] at hfalse
      exact (mem_discreteAlpha_alpha (fun _ _ : ULift.{u} PUnit.{1} ↦ False) ⟨()⟩ ⟨()⟩).1
        ((congrArg (· ∈ M₁.obj.edges)
          (binRelEdge_map f₁ (ULift.up none) (⟨false⟩ : x0TransAlpha) ⟨true⟩)).mp hfalse)
    obtain ⟨u, v, huv⟩ := hex
    let E' : Set (RelEdge metricAlphaSignature.{u} x0TransAlpha) := {alphaRelEdge u v}
    have hE' : E' ⊆ C.edges := Set.singleton_subset_iff.2 huv
    let q' := hornReflection metricTransAlphaHornTheory.{u} (⟨x0TransAlpha, E'⟩ :
      RelStr metricAlphaSignature.{u})
    let fRel := x0RelStr_hom_to_model (M := toMetricAlphaHornModel
      ((hornReflector metricTransAlphaHornTheory.{u}).obj ⟨x0TransAlpha, E'⟩))
      (fun b ↦ q' (if b.down then v else u)) (by
        have hm := q'.map_edges (Set.mem_singleton (alphaRelEdge u v))
        rwa [binRelEdge_map] at hm)
    refine ⟨E', hE', Set.Finite.lt_aleph0 (Set.finite_singleton _), ObjectProperty.homMk fRel, ?_⟩
    ext1; ext x
    have hq_all (z : x0TransAlpha) :
        Quotient.mk (hornSetoid metricTransAlphaHornTheory.{u} C.struct) z =
          Quotient.mk (hornSetoid metricTransAlphaHornTheory.{u} C.struct) ⟨false⟩ := by
      rcases z with ⟨_ | _⟩
      · rfl
      · exact (Quotient.sound heq).symm
    change ((hornReflector metricTransAlphaHornTheory.{u}).map (C.subIncl hE')).hom
      (q' (if x.down then v else u)) = C.coverHom.hom x
    rw [hornReflection_apply, hornReflector_map_mk_apply, HornXCover.subIncl_apply,
      HornXCover.coverHom_hom_apply]
    rcases x with ⟨_ | _⟩ <;> exact (hq_all _).trans (hq_all _).symm
  · have hq_inj : Function.Injective (hornReflection metricTransAlphaHornTheory.{u} C.struct) :=
      fun ⟨a⟩ ⟨b⟩ hab ↦ by
        have hab' : HornEntails metricTransAlphaHornTheory.{u} C.edges
            (.eq (⟨a⟩ : x0TransAlpha) ⟨b⟩) := Quotient.exact hab
        cases a <;> cases b <;>
          first | rfl | exact absurd hab' heq | exact absurd (.symm hab') heq
    let Q := (hornReflector metricTransAlphaHornTheory.{u}).obj C.struct
    let QM := toMetricHornModel (toMetricAlphaHornModel Q)
    let q := hornReflection metricTransAlphaHornTheory.{u} C.struct
    let pullMet : OneBoundedMet.{u} :=
      { carrier := x0TransAlpha.obj.carrier
        instMetricSpace :=
          { dist := fun a b ↦ hornModelDist QM (q a) (q b)
            dist_self := fun a ↦ hornModelDist_self QM (q a)
            dist_comm := fun a b ↦ hornModelDist_comm QM (q a) (q b)
            dist_triangle := fun a b c ↦ hornModelDist_triangle QM (q a) (q b) (q c)
            edist := fun a b ↦ ENNReal.ofReal (hornModelDist QM (q a) (q b))
            edist_dist := fun _ _ ↦ rfl
            eq_of_dist_eq_zero := fun h ↦ hq_inj (hornModelDist_eq_zero QM h) }
        dist_le_one := fun a b ↦ hornModelDist_le_one QM (q a) (q b) }
    let R_tc : x0TransAlpha.obj.carrier → x0TransAlpha.obj.carrier → Prop :=
      Relation.TransGen fun a b ↦ alphaRelEdge a b ∈ C.edges
    let M_tc : HornModel metricTransAlphaHornTheory.{u} :=
      ⟨⟨x0TransAlpha.obj.carrier, metricAlphaRelEdges pullMet R_tc⟩,
        isModel_metricTransAlpha pullMet R_tc fun _ _ _ h1 h2 ↦ Relation.TransGen.trans h1 h2⟩
    have hv : ∀ e ∈ C.edges, M_tc.obj.Models (e.map _root_.id) := by
      intro (e : RelEdge metricAlphaSignature.{u} M_tc.obj.carrier) he
      rw [RelEdge.map_id, RelStr.models_iff]
      obtain ⟨⟨s⟩, a, b, rfl⟩ := exists_binRelEdge e
      cases s with
      | none => exact (mem_metricAlphaRelEdges_alpha _ _ _ _).2 (.single he)
      | some ε =>
        refine (mem_metricAlphaRelEdges_metric _ _ _ _ _).2 ?_
        have hq_edge : metricAlphaEdge ε (q a) (q b) ∈ Q.obj.edges :=
          (congrArg (· ∈ Q.obj.edges)
            (binRelEdge_map (⇑q) (ULift.up (some ε)) (a : C.struct) b)).mp (q.map_edges he)
        exact (models_metricEdge_iff_dist_le QM ε (q a) (q b)).1 hq_edge
    have hsat := hEnt.sound M_tc.2 _root_.id hv
    rw [HornConcl.map_rel, RelEdge.map_id, RelStr.satisfiesConcl_rel, RelStr.models_iff] at hsat
    have hsat' : R_tc ⟨false⟩ ⟨true⟩ :=
      (mem_metricAlphaRelEdges_alpha pullMet R_tc ⟨false⟩ ⟨true⟩).1 hsat
    have hmem : alphaRelEdge (⟨false⟩ : x0TransAlpha) ⟨true⟩ ∈ C.edges :=
      transGen_bool_aux (u := (⟨false⟩ : x0TransAlpha.obj.carrier)) (v := ⟨true⟩)
        (fun c ↦ by rcases c with ⟨_ | _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl])
        hsat' (by intro h; cases h)
    let E' : Set (RelEdge metricAlphaSignature.{u} x0TransAlpha) :=
      {alphaRelEdge (⟨false⟩ : x0TransAlpha) ⟨true⟩}
    have hE' : E' ⊆ C.edges := Set.singleton_subset_iff.2 hmem
    have hcard : Cardinal.mk E' < Cardinal.aleph0.{u} :=
      Set.Finite.lt_aleph0 (Set.finite_singleton _)
    let q' := hornReflection metricTransAlphaHornTheory.{u} (⟨x0TransAlpha, E'⟩ :
      RelStr metricAlphaSignature.{u})
    let fRel := x0RelStr_hom_to_model (M := toMetricAlphaHornModel
      ((hornReflector metricTransAlphaHornTheory.{u}).obj ⟨x0TransAlpha, E'⟩)) q'
      ((congrArg
        (· ∈ (hornReflectObj metricTransAlphaHornTheory.{u} ⟨x0TransAlpha, E'⟩).obj.edges)
        (binRelEdge_map (⇑q') (ULift.up none) (⟨false⟩ : x0TransAlpha) ⟨true⟩)).mp
        (q'.map_edges (Set.mem_singleton (alphaRelEdge (⟨false⟩ : x0TransAlpha) ⟨true⟩))))
    refine ⟨E', hE', hcard, ObjectProperty.homMk fRel, ?_⟩
    ext1; ext x
    change ((hornReflector metricTransAlphaHornTheory.{u}).map (C.subIncl hE')).hom (q' x) =
      C.coverHom.hom x
    rw [hornReflection_apply, hornReflector_map_mk_apply, HornXCover.subIncl_apply,
      HornXCover.coverHom_hom_apply]

private def cluster4 (x : ULift.{u} (Fin 4)) : Fin 3 :=
  match x.down with | 0 => 0 | 1 | 2 => 1 | 3 => 2

private def pi3Of4 (x : ULift.{u} (Fin 4)) : ULift.{u} (Fin 3) := ⟨cluster4 x⟩

/-- **Remark 3.17(1) (`rem:compact`, negative half)**: `x0TransAlpha` fails to be weakly
`ℵ₀`-presentable in `HornModel metricTransAlphaHornTheory`, witnessed by the `ω`-chain of
4-point models `{0, 1, 1', 2}` with `d_n(1, 1') = 1/(n+1)` and `α = {(0, 1), (1', 2)}`. -/
theorem not_isWeaklyPresentable_metricTransAlpha_x0 :
    ¬ IsWeaklyPresentable metricTransAlphaHornTheory.{u} Cardinal.aleph0.{u} x0TransAlpha := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  intro hW
  have _ : IsCardinalFiltered (ULift.{u} ℕ) Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff (ULift.{u} ℕ)).2 inferInstance
  let R₄ : ULift.{u} (Fin 4) → ULift.{u} (Fin 4) → Prop :=
    fun x y ↦ (x = ⟨0⟩ ∧ y = ⟨1⟩) ∨ (x = ⟨2⟩ ∧ y = ⟨3⟩)
  have hR₄ : ∀ x y z, R₄ x y → R₄ y z → R₄ x z := fun x y z h1 h2 ↦ by
    rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  let D : ULift.{u} ℕ ⥤ HornModel metricTransAlphaHornTheory.{u} :=
    { obj n := ⟨⟨ULift.{u} (Fin 4), metricAlphaRelEdges (clusterMet cluster4 n.down) R₄⟩,
        isModel_metricTransAlpha (clusterMet cluster4 n.down) R₄ hR₄⟩
      map {m n} h := ObjectProperty.homMk (binRelHomMk _root_.id fun s x y hxy ↦ by
        rcases s with ⟨none | ε⟩
        · exact hxy
        · have hle : (1 : ℝ) / (n.down + 1 : ℝ) ≤ 1 / (m.down + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.succ_le_succ h.down.down)
          change @dist (clusterMet cluster4 m.down).carrier
            (clusterMet cluster4 m.down).instMetricSpace.toDist x y ≤ (ε.1 : ℝ) at hxy
          change @dist (clusterMet cluster4 n.down).carrier
            (clusterMet cluster4 n.down).instMetricSpace.toDist x y ≤ (ε.1 : ℝ)
          rw [dist_clusterMet] at hxy ⊢
          split_ifs at hxy ⊢
          · exact hxy
          · exact hle.trans hxy
          · exact hxy)
      map_id _ := by ext1; ext _; rfl
      map_comp _ _ := by ext1; ext _; rfl }
  let c := colimit.cocone D
  let hc := colimit.isColimit D
  have hmerge : (c.ι.app ⟨0⟩).hom ⟨1⟩ = (c.ι.app ⟨0⟩).hom ⟨2⟩ := by
    apply metricAlpha_eq_of_inv_nat (toMetricAlphaHornModel c.pt)
    intro n
    have hdn : metricAlphaEdge (UnitIntervalRat.invSucc n)
        (⟨1⟩ : ULift.{u} (Fin 4)) ⟨2⟩ ∈ (D.obj ⟨n⟩).obj.edges := by
      dsimp only [D]
      refine (mem_clusterAlpha_metric cluster4 n R₄ _ _ _).2 ?_
      have hne : (⟨1⟩ : ULift.{u} (Fin 4)) ≠ ⟨2⟩ := by intro h; cases h
      have hcl : cluster4 (⟨1⟩ : ULift.{u} (Fin 4)) = cluster4 ⟨2⟩ := rfl
      simp only [hne, ↓reduceIte]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcl h]
      simp [UnitIntervalRat.val_invSucc]
    have hmap : metricAlphaEdge (UnitIntervalRat.invSucc n)
        ((c.ι.app ⟨n⟩).hom ⟨1⟩) ((c.ι.app ⟨n⟩).hom ⟨2⟩) ∈ c.pt.obj.edges := by
      have hm := (c.ι.app ⟨n⟩).hom.map_edges hdn
      rw [binRelEdge_map] at hm
      exact hm
    have hw (z : ULift.{u} (Fin 4)) : (c.ι.app ⟨n⟩).hom z = (c.ι.app ⟨0⟩).hom z :=
      DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (c.w (homOfLE (Nat.zero_le n)))) z
    rwa [hw ⟨1⟩, hw ⟨2⟩] at hmap
  have h01 : alphaRelEdge ((c.ι.app ⟨0⟩).hom ⟨0⟩) ((c.ι.app ⟨0⟩).hom ⟨1⟩) ∈ c.pt.obj.edges := by
    have he : alphaRelEdge (⟨0⟩ : ULift.{u} (Fin 4)) ⟨1⟩ ∈ (D.obj ⟨0⟩).obj.edges :=
      (mem_metricAlphaRelEdges_alpha _ _ _ _).2 (Or.inl ⟨rfl, rfl⟩)
    simpa [binRelEdge_map] using (c.ι.app ⟨0⟩).hom.map_edges he
  have h23 : alphaRelEdge ((c.ι.app ⟨0⟩).hom ⟨2⟩) ((c.ι.app ⟨0⟩).hom ⟨3⟩) ∈ c.pt.obj.edges := by
    have he : alphaRelEdge (⟨2⟩ : ULift.{u} (Fin 4)) ⟨3⟩ ∈ (D.obj ⟨0⟩).obj.edges :=
      (mem_metricAlphaRelEdges_alpha _ _ _ _).2 (Or.inr ⟨rfl, rfl⟩)
    simpa [binRelEdge_map] using (c.ι.app ⟨0⟩).hom.map_edges he
  have h03 : alphaRelEdge ((c.ι.app ⟨0⟩).hom ⟨0⟩) ((c.ι.app ⟨0⟩).hom ⟨3⟩) ∈ c.pt.obj.edges := by
    rw [hmerge] at h01
    let κ := evalHornVar (Cardinal.aleph.{u} 1) ((c.ι.app ⟨0⟩).hom ⟨0⟩) fun
      | 0 => (c.ι.app ⟨0⟩).hom ⟨0⟩
      | 1 => (c.ι.app ⟨0⟩).hom ⟨2⟩
      | _ => (c.ι.app ⟨0⟩).hom ⟨3⟩
    simpa [RelStr.models_iff, κ] using c.pt.satisfiesConcl_of_mem MetricTransAlphaAxiom.transAlpha
      κ (by rintro _ (rfl | rfl) <;> simpa [κ] using ‹_›)
  let ι : x0TransAlpha ⟶ c.pt := ObjectProperty.homMk
    (x0RelStr_hom_to_model (M := toMetricAlphaHornModel c.pt)
      (fun b ↦ (c.ι.app ⟨0⟩).hom (if b.down then ⟨3⟩ else ⟨0⟩)) h03)
  obtain ⟨k, g, hg⟩ := hW.exists_hom_of_isColimit metricTransAlphaHornTheory.{u} hc ι
  let R₃ : ULift.{u} (Fin 3) → ULift.{u} (Fin 3) → Prop := fun x y ↦ x.down < y.down
  let M₃ : HornModel metricTransAlphaHornTheory.{u} :=
    ⟨⟨ULift.{u} (Fin 3), metricAlphaRelEdges (discreteOneBoundedMet (ULift.{u} (Fin 3))) R₃⟩,
      isModel_metricTransAlpha (discreteOneBoundedMet (ULift.{u} (Fin 3))) R₃
        fun _ _ _ h1 h2 ↦ Nat.lt_trans h1 h2⟩
  let s₃ : Cocone D :=
    { pt := M₃
      ι :=
        { app n := ObjectProperty.homMk (binRelHomMk pi3Of4 fun s x y hxy ↦ by
            rcases s with ⟨none | ε⟩
            · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
            · change @dist (clusterMet cluster4 n.down).carrier
                (clusterMet cluster4 n.down).instMetricSpace.toDist x y ≤ (ε.1 : ℝ) at hxy
              change @dist (discreteOneBoundedMet (ULift.{u} (Fin 3))).carrier
                (discreteOneBoundedMet (ULift.{u} (Fin 3))).instMetricSpace.toDist
                (pi3Of4 x) (pi3Of4 y) ≤ (ε.1 : ℝ)
              rw [dist_clusterMet] at hxy
              rw [dist_discreteOneBoundedMet]
              by_cases hp : pi3Of4 x = pi3Of4 y
              · simp only [hp, ↓reduceIte]; exact Rat.cast_nonneg.2 ε.2.1
              · have hcl : cluster4 x ≠ cluster4 y := by
                  intro hcl; apply hp
                  rcases x with ⟨x⟩; rcases y with ⟨y⟩
                  fin_cases x <;> fin_cases y <;> simp_all [cluster4, pi3Of4]
                have hne : x ≠ y := fun h ↦ hp (congrArg pi3Of4 h)
                simp only [hne, hcl, ↓reduceIte] at hxy
                simpa [hp] using hxy)
          naturality _ _ _ := by ext1; ext _; rfl } }
  have hfac (b : ULift.{u} Bool) :
      pi3Of4 (g.hom b) = pi3Of4 (if b.down then ⟨3⟩ else ⟨0⟩) := by
    have hlhs : ((g ≫ c.ι.app k ≫ hc.desc s₃).hom b) = pi3Of4 (g.hom b) :=
      DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (hc.fac s₃ k)) (g.hom b)
    have hrhs : ((ι ≫ hc.desc s₃).hom b) = pi3Of4 (if b.down then ⟨3⟩ else ⟨0⟩) := by
      have hw : (c.ι.app ⟨0⟩).hom (if b.down then ⟨3⟩ else ⟨0⟩) =
          (c.ι.app k).hom ((D.map (homOfLE (Nat.zero_le k.down))).hom
            (if b.down then ⟨3⟩ else ⟨0⟩)) :=
        (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
          (c.w (homOfLE (Nat.zero_le k.down)))) _).symm
      change (hc.desc s₃).hom ((c.ι.app ⟨0⟩).hom (if b.down then ⟨3⟩ else ⟨0⟩)) = _
      rw [hw]
      exact DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (hc.fac s₃ k)) _
    have hcomp := DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
      (congrArg (· ≫ hc.desc s₃) hg)) b
    rw [Category.assoc] at hcomp
    exact hlhs.symm.trans (hcomp.trans hrhs)
  have hf0 : g.hom ⟨false⟩ = ⟨0⟩ := by
    have h := hfac ⟨false⟩; rcases hg0 : g.hom ⟨false⟩ with ⟨x⟩; rw [hg0] at h
    fin_cases x <;> first | rfl | cases h
  have hf1 : g.hom ⟨true⟩ = ⟨3⟩ := by
    have h := hfac ⟨true⟩; rcases hg1 : g.hom ⟨true⟩ with ⟨x⟩; rw [hg1] at h
    fin_cases x <;> first | rfl | cases h
  have he := x0TransAlpha_hom_alpha g.hom
  dsimp only [D] at he
  have hge := (mem_clusterAlpha_alpha cluster4 k.down R₄ (g.hom ⟨false⟩) (g.hom ⟨true⟩)).1 he
  rw [hf0, hf1] at hge
  rcases hge with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

end Remark317Part1

/-! ### 3. Remark 3.17(2): Strong `κ`-Compactness vs Weak and Internal `ℵ₀`-Presentability -/

section Remark317Part2
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}}

/-- Strong `κ`-compactness of `X : HornModel H`: every cover `C` of `X` has a `< κ`-sized
subcover `E' ⊆ C.edges` entailing all pushed-forward edges of `X`. -/
def IsStronglyCardinalCompact (H : HornTheory sig lam) (κ : Cardinal.{u})
    (X : HornModel H) : Prop :=
  ∀ C : HornCover H X, ∃ E' ⊆ C.edges,
    Cardinal.mk E' < κ ∧
      ∀ ⦃e : RelEdge sig X⦄, e ∈ X.obj.edges → HornEntails H E' (.rel (e.map C.inj))

lemma isStronglyCardinalCompact_def (H : HornTheory sig lam) (κ : Cardinal.{u})
    (X : HornModel H) :
    IsStronglyCardinalCompact H κ X ↔
      ∀ C : HornCover H X, ∃ E' ⊆ C.edges,
        Cardinal.mk E' < κ ∧
          ∀ ⦃e : RelEdge sig X⦄, e ∈ X.obj.edges → HornEntails H E' (.rel (e.map C.inj)) :=
  Iff.rfl

@[simp, grind =] theorem isStronglyCardinalCompact_iff (H : HornTheory sig lam) (κ : Cardinal.{u})
    (X : HornModel H) :
    IsStronglyCardinalCompact H κ X ↔
      ∀ C : HornCover H X, ∃ E' ⊆ C.edges,
        Cardinal.mk E' < κ ∧
          ∀ ⦃e : RelEdge sig X⦄, e ∈ X.obj.edges → HornEntails H E' (.rel (e.map C.inj)) :=
  Iff.rfl

/-- Equivalence between `IsStronglyCardinalCompact` and the restricted factorization property
requiring `f = r_{(Y, E')} ∘ i` in diagram `diag:compact`. -/
theorem isStronglyCardinalCompact_iff_exists_hom_eq (H : HornTheory sig lam) (κ : Cardinal.{u})
    (X : HornModel H) :
    IsStronglyCardinalCompact H κ X ↔
      ∀ C : HornCover H X, ∃ (E' : Set (RelEdge sig C.Y)) (hE' : E' ⊆ C.edges),
        Cardinal.mk E' < κ ∧ ∃ f : X ⟶ (hornReflector H).obj ⟨C.Y, E'⟩,
          (f.hom : X → (hornReflector H).obj ⟨C.Y, E'⟩) =
            hornReflection H ⟨C.Y, E'⟩ ∘ C.inj ∧
          f ≫ (hornReflector H).map (C.subIncl hE') = C.coverHom := by
  refine ⟨fun hS C ↦ ?_, fun hF C ↦ ?_⟩
  · obtain ⟨E', hE', hcard, hent⟩ := hS C
    let f : X ⟶ (hornReflector H).obj ⟨C.Y, E'⟩ := ObjectProperty.homMk
      ⟨hornReflection H ⟨C.Y, E'⟩ ∘ C.inj,
        (maps_edges_hornReflection_comp_iff H X.obj C.Y E' C.inj).2 hent⟩
    refine ⟨E', hE', hcard, f, rfl, ?_⟩
    ext1; ext x
    change ((hornReflector H).map (C.subIncl hE')).hom (hornReflection H ⟨C.Y, E'⟩ (C.inj x)) =
      C.coverHom.hom x
    rw [hornReflection_apply, hornReflector_map_mk_apply, HornCover.subIncl_apply,
      HornCover.coverHom_hom_apply]
  · obtain ⟨E', hE', hcard, f, hf_eq, _⟩ := hF C
    refine ⟨E', hE', hcard, (maps_edges_hornReflection_comp_iff H X.obj C.Y E' C.inj).1 ?_⟩
    intro e he
    rw [← hf_eq]
    exact f.hom.map_edges he

/-- Every strongly `κ`-compact Horn model is `κ`-compact. -/
theorem IsStronglyCardinalCompact.isCardinalCompact {H : HornTheory sig lam} {κ : Cardinal.{u}}
    {X : HornModel H} (hX : IsStronglyCardinalCompact H κ X) : IsCardinalCompact H κ X := by
  rw [isStronglyCardinalCompact_iff_exists_hom_eq] at hX
  rw [isCardinalCompact_iff]
  intro C; obtain ⟨E', hE', hcard, f, _, hfac⟩ := hX C
  exact ⟨E', hE', hcard, f, hfac⟩

private lemma hornEntails_metricAlpha_alpha_aux {Z : Type v}
    {E : Set (RelEdge metricAlphaSignature.{u} Z)} {c : HornConcl metricAlphaSignature.{u} Z}
    (hc : HornEntails metricAlphaHornTheory.{u} E c) :
    match c with
    | .rel ⟨⟨none⟩, args⟩ =>
        ∃ u v : Z, alphaRelEdge u v ∈ E ∧
          HornEntails metricAlphaHornTheory.{u} E (.eq u (args 0)) ∧
          HornEntails metricAlphaHornTheory.{u} E (.eq v (args 1))
    | _ => True := by
  induction hc with
  | base he =>
    rename_i e; obtain ⟨⟨s⟩, x, y, rfl⟩ := exists_binRelEdge e
    cases s with
    | some _ => trivial
    | none => exact ⟨x, y, he, .refl x, .refl y⟩
  | refl _ => trivial
  | symm _ _ => trivial
  | trans _ _ _ _ => trivial
  | @congr s f g _ hfg ihf _ =>
    rcases s with ⟨none | ε⟩
    · obtain ⟨u, v, huv, hu, hv⟩ := ihf
      exact ⟨u, v, huv, .trans hu (hfg 0), .trans hv (hfg 1)⟩
    · trivial
  | @step φ hφ κ hprem ih =>
    cases hφ with
    | congr s =>
      rcases s with ⟨none | ε⟩
      · let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
        have hbase_mem : (⟨ULift.up none, congrVarLeft (Cardinal.aleph.{u} 1) 2⟩ :
            RelEdge metricAlphaSignature.{u} (Cardinal.aleph.{u} 1).ord.ToType) ∈
            (congrHornFormula (Cardinal.aleph.{u} 1) metricAlphaEqEdges.{u}
              (ULift.up none)).premises :=
          Or.inr rfl
        obtain ⟨u, v, huv, hu, hv⟩ := ih _ hbase_mem
        have hEq (i : Fin 2) : HornEntails metricAlphaHornTheory.{u} E
            (.eq (κ (congrVarLeft (Cardinal.aleph.{u} 1) 2 i))
              (κ (congrVarRight (Cardinal.aleph.{u} 1) 2 i))) := by
          have him : (metricAlphaEdge.{u} UnitIntervalRat.zero false true).map
              (substPair (congrVarLeft (Cardinal.aleph.{u} 1) 2 i)
                (congrVarRight (Cardinal.aleph.{u} 1) 2 i)) ∈
              (congrHornFormula (Cardinal.aleph.{u} 1) metricAlphaEqEdges.{u}
                (ULift.up none)).premises :=
            Or.inl (Set.mem_iUnion.2 ⟨i, metricAlphaEdge UnitIntervalRat.zero false true, rfl, rfl⟩)
          have hprem_i := hprem _ him
          rw [RelEdge.map_comp, binRelEdge_map, comp_substPair, substPair_false,
            substPair_true] at hprem_i
          let κ' := evalHornVar (Cardinal.aleph.{u} 1)
            (κ (congrVarLeft (Cardinal.aleph.{u} 1) 2 i)) fun n ↦
              if n = 1 then κ (congrVarRight (Cardinal.aleph.{u} 1) 2 i)
              else κ (congrVarLeft (Cardinal.aleph.{u} 1) 2 i)
          simpa [κ'] using HornEntails.step (H := metricAlphaHornTheory.{u}) (E := E)
            MetricAlphaAxiom.eq κ' (by rintro _ rfl; simpa [κ'] using hprem_i)
        exact ⟨u, v, huv, .trans hu (hEq 0), .trans hv (hEq 1)⟩
      · trivial
    | _ => trivial

private lemma exists_alpha_eq_of_hornEntails_metricAlpha {Z : Type v}
    {E : Set (RelEdge metricAlphaSignature.{u} Z)} {a b : Z}
    (hc : HornEntails metricAlphaHornTheory.{u} E (.rel (alphaRelEdge a b))) :
    ∃ u v : Z, alphaRelEdge u v ∈ E ∧
      HornEntails metricAlphaHornTheory.{u} E (.eq u a) ∧
      HornEntails metricAlphaHornTheory.{u} E (.eq v b) :=
  hornEntails_metricAlpha_alpha_aux hc

/-- **Remark 3.17(2) (`rem:compact`, positive half)**: without transitivity of `α`,
`x0MetricAlpha` is `ℵ₀`-compact in `HornModel metricAlphaHornTheory`. -/
theorem isCardinalCompact_metricAlpha_x0 :
    IsCardinalCompact metricAlphaHornTheory.{u} Cardinal.aleph0.{u} x0MetricAlpha := by
  rw [isCardinalCompact_iff]; intro C
  have hEnt : HornEntails metricAlphaHornTheory.{u} C.edges
      (.rel (alphaRelEdge (C.inj ⟨false⟩) (C.inj ⟨true⟩))) :=
    let he0 : alphaRelEdge (⟨false⟩ : x0MetricAlpha) ⟨true⟩ ∈ x0MetricAlpha.obj.edges :=
      (mem_metricAlphaRelEdges_alpha (discreteOneBoundedMet (ULift.{u} Bool))
        (fun x y ↦ x = ⟨false⟩ ∧ y = ⟨true⟩) ⟨false⟩ ⟨true⟩).2 ⟨rfl, rfl⟩
    (congrArg (fun e ↦ HornEntails metricAlphaHornTheory.{u} C.edges (.rel e))
      (binRelEdge_map C.inj (ULift.up none) (⟨false⟩ : x0MetricAlpha) ⟨true⟩)).mp
      (C.entails_edges he0)
  obtain ⟨u, v, huv, hu, hv⟩ := exists_alpha_eq_of_hornEntails_metricAlpha hEnt
  let E' : Set (RelEdge metricAlphaSignature.{u} C.Y) := {alphaRelEdge u v}
  have hE' : E' ⊆ C.edges := Set.singleton_subset_iff.2 huv
  let q' := hornReflection metricAlphaHornTheory.{u} (⟨C.Y, E'⟩ :
    RelStr metricAlphaSignature.{u})
  let fRel := x0RelStr_hom_to_model (M := (hornReflector metricAlphaHornTheory.{u}).obj ⟨C.Y, E'⟩)
    (fun b ↦ q' (if b.down then v else u)) (by
      have hm := q'.map_edges (Set.mem_singleton (alphaRelEdge u v))
      rw [binRelEdge_map] at hm
      exact hm)
  refine ⟨E', hE', Set.Finite.lt_aleph0 (Set.finite_singleton _), ObjectProperty.homMk fRel, ?_⟩
  ext1; ext x
  change ((hornReflector metricAlphaHornTheory.{u}).map (C.subIncl hE')).hom
    (q' (if x.down then v else u)) = C.coverHom.hom x
  rw [hornReflection_apply, hornReflector_map_mk_apply, HornCover.subIncl_apply,
    HornCover.coverHom_hom_apply]
  rcases x with ⟨_ | _⟩
  · exact Quotient.sound hu
  · exact Quotient.sound hv

/-- **Remark 3.17(2) (`rem:compact`, positive half)**: `x0MetricAlpha` is weakly
`ℵ₀`-presentable in `HornModel metricAlphaHornTheory`. -/
theorem isWeaklyPresentable_metricAlpha_x0 :
    IsWeaklyPresentable metricAlphaHornTheory.{u} Cardinal.aleph0.{u} x0MetricAlpha := by
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : Finite x0MetricAlpha.obj.carrier := show Finite (ULift.{u} Bool) from inferInstance
  exact (isWeaklyPresentable_iff_isCardinalCompact_and_card_lt metricAlphaHornTheory.{u}
    Cardinal.aleph0.{u} x0MetricAlpha).2
    ⟨isCardinalCompact_metricAlpha_x0, Cardinal.mk_lt_aleph0⟩

/-- **Remark 3.17(2) (`rem:compact`, negative half)**: `x0MetricAlpha` is NOT strongly
`ℵ₀`-compact, witnessed by the cover `E = {α(0', 2)} ∪ {0 =_{1/(n+1)} 0' | n : ℕ}` over
`Y = {0, 0', 2}`. -/
theorem not_isStronglyCardinalCompact_metricAlpha_x0 :
    ¬ IsStronglyCardinalCompact metricAlphaHornTheory.{u} Cardinal.aleph0.{u} x0MetricAlpha := by
  intro hS
  let inj : x0MetricAlpha → ULift.{u} (Fin 3) := fun b ↦ if b.down then ⟨2⟩ else ⟨0⟩
  have hinj : Function.Injective inj := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ h <;> first | rfl | cases h
  let E : Set (RelEdge metricAlphaSignature.{u} (ULift.{u} (Fin 3))) :=
    {alphaRelEdge (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩} ∪
      Set.range fun n : ℕ ↦ metricAlphaEdge (UnitIntervalRat.invSucc n) ⟨0⟩ ⟨1⟩
  have heq : HornEntails metricAlphaHornTheory.{u} E
      (.eq (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩) :=
    (metricAlphaHornTheory_entails_eq_of_inv_nat (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩).mono
      Set.subset_union_right
  have halpha : HornEntails metricAlphaHornTheory.{u} E
      (.rel (alphaRelEdge (inj ⟨false⟩) (inj ⟨true⟩))) := by
    change HornEntails metricAlphaHornTheory.{u} E
      (.rel (alphaRelEdge (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩))
    refine .congr (.base (Or.inl rfl)) fun i ↦ ?_
    fin_cases i
    · exact .symm heq
    · exact .refl _
  let C : HornCover metricAlphaHornTheory.{u} x0MetricAlpha :=
    ⟨ULift.{u} (Fin 3), inj, hinj, E, discrete_metricAlpha_entails_all E inj halpha⟩
  obtain ⟨E', hE', hcard, hent⟩ := hS C
  have hE'_fin : E'.Finite := Cardinal.lt_aleph0_iff_finite.1 hcard
  let S_n : Set ℕ := {n : ℕ | metricAlphaEdge (UnitIntervalRat.invSucc n)
    (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ ∈ E'}
  have hS_inj : Function.Injective fun n : ℕ ↦
      metricAlphaEdge.{u} (UnitIntervalRat.invSucc n) (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ := by
    intro m n h
    have hq : (UnitIntervalRat.invSucc m).1 = (UnitIntervalRat.invSucc n).1 := by
      have hr := Option.some.inj (ULift.up.inj (binRelEdge_inj.1 h).1)
      exact congrArg Subtype.val hr
    simp only [UnitIntervalRat.val_invSucc, one_div, inv_inj] at hq
    exact Nat.cast_injective (R := ℚ) (add_right_cancel hq)
  have hS_fin : S_n.Finite := hE'_fin.preimage hS_inj.injOn
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ∈ S_n, n ≤ N := by
    rcases hS_fin.bddAbove with ⟨N, hN⟩; exact ⟨N, fun n hn ↦ hN hn⟩
  let cl3 : ULift.{u} (Fin 3) → Fin 2 := fun x ↦ match x.down with | 0 | 1 => 0 | 2 => 1
  let R3 : ULift.{u} (Fin 3) → ULift.{u} (Fin 3) → Prop := fun x y ↦ x = ⟨1⟩ ∧ y = ⟨2⟩
  let M_ref : HornModel metricAlphaHornTheory.{u} :=
    ⟨⟨ULift.{u} (Fin 3), metricAlphaRelEdges (clusterMet cl3 (N + 1)) R3⟩,
      isModel_metricAlpha (clusterMet cl3 (N + 1)) R3⟩
  have hv : ∀ e ∈ E', M_ref.obj.Models (e.map _root_.id) := by
    intro e he
    rw [RelEdge.map_id, RelStr.models_iff]
    rcases hE' he with rfl | ⟨n, rfl⟩
    · exact (mem_metricAlphaRelEdges_alpha _ _ _ _).2 ⟨rfl, rfl⟩
    · refine (mem_metricAlphaRelEdges_metric _ _ _ _ _).2 ?_
      rw [dist_clusterMet]
      have hne : (⟨0⟩ : ULift.{u} (Fin 3)) ≠ ⟨1⟩ := by intro h; cases h
      have hcl : cl3 (⟨0⟩ : ULift.{u} (Fin 3)) = cl3 ⟨1⟩ := rfl
      simp only [hne, hcl, ↓reduceIte, UnitIntervalRat.val_invSucc, Rat.cast_div, Rat.cast_one,
        Rat.cast_add, Rat.cast_natCast]
      have hn : n ≤ N := hN n he
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : n + 1 ≤ N + 1 + 1))
  have he0 : alphaRelEdge (⟨false⟩ : x0MetricAlpha) ⟨true⟩ ∈ x0MetricAlpha.obj.edges :=
    (mem_metricAlphaRelEdges_alpha (discreteOneBoundedMet (ULift.{u} Bool))
      (fun x y ↦ x = ⟨false⟩ ∧ y = ⟨true⟩) ⟨false⟩ ⟨true⟩).2 ⟨rfl, rfl⟩
  have hfalse : alphaRelEdge (C.inj ⟨false⟩) (C.inj ⟨true⟩) ∈ M_ref.obj.edges :=
    (congrArg (· ∈ M_ref.obj.edges)
      (binRelEdge_map C.inj (ULift.up none) (⟨false⟩ : x0MetricAlpha) ⟨true⟩)).mp <| by
      have h := (hent he0).sound M_ref.2 _root_.id hv
      rwa [HornConcl.map_rel, RelEdge.map_id, RelStr.satisfiesConcl_rel, RelStr.models_iff] at h
  dsimp only [M_ref] at hfalse
  cases ((mem_clusterAlpha_alpha cl3 (N + 1) R3 _ _).1 hfalse).1

private def cluster6 (x : ULift.{u} (Fin 6)) : Fin 4 :=
  match x.down with
  | 0 | 1 => 0
  | 2 | 3 => 1
  | 4 => 2
  | 5 => 3

private def rel6 (x y : ULift.{u} (Fin 6)) : Prop :=
  (x = ⟨0⟩ ∧ y = ⟨2⟩) ∨ (x = ⟨4⟩ ∧ y = ⟨5⟩) ∨ (x = ⟨1⟩ ∧ y = ⟨4⟩) ∨ (x = ⟨3⟩ ∧ y = ⟨5⟩)

private lemma x0_hom_cluster_sep {n m : ℕ}
    {g₁ : x0MetricAlpha.obj ⟶
      (⟨ULift.{u} (Fin 6), metricAlphaRelEdges (clusterMet cluster6 n) rel6⟩ :
        RelStr metricAlphaSignature.{u})}
    {g₂ : x0MetricAlpha.obj ⟶
      (⟨ULift.{u} (Fin 6), metricAlphaRelEdges (clusterMet cluster6 m) rel6⟩ :
        RelStr metricAlphaSignature.{u})}
    (hne : g₁.toFun ≠ g₂.toFun) :
    ∃ x : ULift.{u} Bool, cluster6 (g₁ x) ≠ cluster6 (g₂ x) := by
  have h1 := (mem_clusterAlpha_alpha cluster6 n rel6 (g₁ ⟨false⟩) (g₁ ⟨true⟩)).1
    (x0MetricAlpha_hom_alpha g₁)
  have h2 := (mem_clusterAlpha_alpha cluster6 m rel6 (g₂ ⟨false⟩) (g₂ ⟨true⟩)).1
    (x0MetricAlpha_hom_alpha g₂)
  have hpair : g₁ ⟨false⟩ ≠ g₂ ⟨false⟩ ∨ g₁ ⟨true⟩ ≠ g₂ ⟨true⟩ := by
    by_contra h
    push Not at h
    apply hne; refine funext ?_
    change ∀ x : ULift.{u} Bool, g₁ x = g₂ x
    rintro ⟨_ | _⟩
    · exact h.1
    · exact h.2
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
    first
    | exact ⟨⟨false⟩, by rw [h1a, h2a]; decide⟩
    | exact ⟨⟨true⟩, by rw [h1b, h2b]; decide⟩
    | (exfalso; rw [h1a, h2a, h1b, h2b] at hpair;
        exact hpair.elim (fun h ↦ h rfl) (fun h ↦ h rfl))

/-- **Disproof of false parenthetical in Remark 3.17(2) (`monad-presentations.tex:1204`)**:
without transitivity of `α`, `x0MetricAlpha` is NOT internally `ℵ₀`-presentable, because
`[x0MetricAlpha, -]` fails to reflect edges (`IsCoWeaklyPresentable`) on the `ω`-chain of
6-point models `{a, a', b, b', c, d}` with `d_n(a, a') = d_n(b, b') = 1/(n+1)` and
`α = {(a, b), (c, d), (a', c), (b', d)}`. -/
theorem not_isInternallyPresentable_metricAlpha_x0 :
    ¬ IsInternallyPresentable metricAlphaHornTheory.{u} Cardinal.aleph0.{u} x0MetricAlpha := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  intro hInt
  have hcw : IsCoWeaklyPresentable metricAlphaHornTheory.{u} Cardinal.aleph0.{u} x0MetricAlpha :=
    ((isInternallyPresentable_iff_weakly_and_coWeakly metricAlphaHornTheory.{u}
      Cardinal.aleph0.{u} x0MetricAlpha).1 hInt).2
  rw [isCoWeaklyPresentable_def] at hcw
  have _ : IsCardinalFiltered (ULift.{u} ℕ) Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff (ULift.{u} ℕ)).2 inferInstance
  let D : ULift.{u} ℕ ⥤ HornModel metricAlphaHornTheory.{u} :=
    { obj n := ⟨⟨ULift.{u} (Fin 6), metricAlphaRelEdges (clusterMet cluster6 n.down) rel6⟩,
        isModel_metricAlpha (clusterMet cluster6 n.down) rel6⟩
      map {m n} h := ObjectProperty.homMk (binRelHomMk _root_.id fun s x y hxy ↦ by
        rcases s with ⟨none | ε⟩
        · exact hxy
        · have hle : (1 : ℝ) / (n.down + 1 : ℝ) ≤ 1 / (m.down + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.succ_le_succ h.down.down)
          change @dist (clusterMet cluster6 m.down).carrier
            (clusterMet cluster6 m.down).instMetricSpace.toDist x y ≤ (ε.1 : ℝ) at hxy
          change @dist (clusterMet cluster6 n.down).carrier
            (clusterMet cluster6 n.down).instMetricSpace.toDist x y ≤ (ε.1 : ℝ)
          rw [dist_clusterMet] at hxy ⊢
          split_ifs at hxy ⊢
          · exact hxy
          · exact hle.trans hxy
          · exact hxy)
      map_id _ := by ext1; ext _; rfl
      map_comp _ _ := by ext1; ext _; rfl }
  let c := colimit.cocone D
  let hc := colimit.isColimit D
  let cI := colimit.cocone (D ⋙ hornInternalHom metricAlphaHornTheory.{u} x0MetricAlpha)
  let hcI := colimit.isColimit (D ⋙ hornInternalHom metricAlphaHornTheory.{u} x0MetricAlpha)
  let cmp := ihomColimitComparison metricAlphaHornTheory.{u} x0MetricAlpha c hcI
  let toZero {n : ULift.{u} ℕ} (g : x0MetricAlpha.obj ⟶ (D.obj n).obj) :
      x0MetricAlpha.obj ⟶ (D.obj ⟨0⟩).obj :=
    x0RelStr_hom_to_model (M := D.obj ⟨0⟩) g.toFun
      ((mem_clusterAlpha_alpha cluster6 0 rel6 (g ⟨false⟩) (g ⟨true⟩)).2
        ((mem_clusterAlpha_alpha cluster6 n.down rel6 (g ⟨false⟩) (g ⟨true⟩)).1
          (x0MetricAlpha_hom_alpha g)))
  let sI : Cocone (D ⋙ hornInternalHom metricAlphaHornTheory.{u} x0MetricAlpha) :=
    { pt := (hornInternalHom metricAlphaHornTheory.{u} x0MetricAlpha).obj (D.obj ⟨0⟩)
      ι :=
        { app n := ObjectProperty.homMk
            ⟨toZero, fun (e : RelEdge metricAlphaSignature.{u}
                (x0MetricAlpha.obj ⟶ (D.obj n).obj)) he ↦ by
              obtain ⟨⟨s⟩, g₁, g₂, rfl⟩ := exists_binRelEdge e
              let fZero : (x0MetricAlpha.obj ⟶ (D.obj n).obj) →
                  relInternalHom x0MetricAlpha.obj (D.obj ⟨0⟩).obj := toZero
              let g₁₀ : relInternalHom x0MetricAlpha.obj (D.obj ⟨0⟩).obj := toZero g₁
              let g₂₀ : relInternalHom x0MetricAlpha.obj (D.obj ⟨0⟩).obj := toZero g₂
              refine (congrArg (· ∈ (relInternalHom x0MetricAlpha.obj (D.obj ⟨0⟩).obj).edges)
                (binRelEdge_map fZero ⟨s⟩ g₁ g₂)).mpr ?_
              refine (mem_relInternalHom_edges_iff x0MetricAlpha.obj (D.obj ⟨0⟩).obj
                (binRelEdge ⟨s⟩ g₁₀ g₂₀)).2 fun x ↦ ?_
              refine (congrArg (· ∈ (D.obj ⟨0⟩).obj.edges)
                (binRelEdge_map
                  (fun g : relInternalHom x0MetricAlpha.obj (D.obj ⟨0⟩).obj ↦ g x)
                  ⟨s⟩ g₁₀ g₂₀)).mpr ?_
              let g₁n : relInternalHom x0MetricAlpha.obj (D.obj n).obj := g₁
              let g₂n : relInternalHom x0MetricAlpha.obj (D.obj n).obj := g₂
              have hx : binRelEdge ⟨s⟩ (g₁ x) (g₂ x) ∈ (D.obj n).obj.edges :=
                (congrArg (· ∈ (D.obj n).obj.edges)
                  (binRelEdge_map (fun g : relInternalHom x0MetricAlpha.obj (D.obj n).obj ↦ g x)
                    ⟨s⟩ g₁n g₂n)).mp
                  ((mem_relInternalHom_edges_iff x0MetricAlpha.obj (D.obj n).obj
                    (binRelEdge ⟨s⟩ g₁n g₂n)).1 he x)
              change binRelEdge ⟨s⟩ (g₁ x) (g₂ x) ∈ (D.obj ⟨0⟩).obj.edges
              cases s with
              | none =>
                dsimp only [D] at hx ⊢
                exact (mem_clusterAlpha_alpha cluster6 0 rel6 _ _).2
                  ((mem_clusterAlpha_alpha cluster6 n.down rel6 _ _).1 hx)
              | some ε =>
                dsimp only [D]
                refine (mem_clusterAlpha_metric cluster6 0 rel6 ε _ _).2 ?_
                by_cases hfun : g₁.toFun = g₂.toFun
                · have hgx : g₁ x = g₂ x := congrFun hfun x
                  simp [hgx, Rat.cast_nonneg.2 ε.2.1]
                · obtain ⟨x₀, hx₀⟩ := x0_hom_cluster_sep (n := n.down) (m := n.down) hfun
                  have hx₀_edge : metricAlphaEdge ε (g₁ x₀) (g₂ x₀) ∈ (D.obj n).obj.edges :=
                    (congrArg (· ∈ (D.obj n).obj.edges)
                      (binRelEdge_map
                        (fun g : relInternalHom x0MetricAlpha.obj (D.obj n).obj ↦ g x₀)
                        ⟨some ε⟩ g₁n g₂n)).mp
                      ((mem_relInternalHom_edges_iff x0MetricAlpha.obj (D.obj n).obj
                        (binRelEdge ⟨some ε⟩ g₁n g₂n)).1 he x₀)
                  dsimp only [D] at hx₀_edge
                  have hx₀' := (mem_clusterAlpha_metric cluster6 n.down rel6 ε _ _).1 hx₀_edge
                  have hne : g₁ x₀ ≠ g₂ x₀ := fun h ↦ hx₀ (congrArg cluster6 h)
                  simp only [hne, hx₀, ↓reduceIte] at hx₀'
                  split_ifs
                  · exact Rat.cast_nonneg.2 ε.2.1
                  · simpa using hx₀'
                  · exact hx₀'⟩
          naturality _ _ _ := by ext1; ext g; exact RelStr.hom_ext fun _ ↦ rfl } }
  let g₁ : x0MetricAlpha.obj ⟶ (D.obj ⟨0⟩).obj :=
    x0RelStr_hom_to_model (M := D.obj ⟨0⟩) (fun b ↦ if b.down then ⟨2⟩ else ⟨0⟩)
      ((mem_metricAlphaRelEdges_alpha _ _ _ _).2 (Or.inl ⟨rfl, rfl⟩))
  let g₂ : x0MetricAlpha.obj ⟶ (D.obj ⟨0⟩).obj :=
    x0RelStr_hom_to_model (M := D.obj ⟨0⟩) (fun b ↦ if b.down then ⟨5⟩ else ⟨4⟩)
      ((mem_metricAlphaRelEdges_alpha _ _ _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  let g₁' : relInternalHom x0MetricAlpha.obj (D.obj ⟨0⟩).obj := g₁
  let g₂' : relInternalHom x0MetricAlpha.obj (D.obj ⟨0⟩).obj := g₂
  have hnot_sI : alphaRelEdge g₁' g₂' ∉ sI.pt.obj.edges := by
    intro h
    dsimp only [sI] at h
    have hfalse : alphaRelEdge (g₁ ⟨false⟩) (g₂ ⟨false⟩) ∈ (D.obj ⟨0⟩).obj.edges :=
      (congrArg (· ∈ (D.obj ⟨0⟩).obj.edges)
        (binRelEdge_map (fun g : relInternalHom x0MetricAlpha.obj (D.obj ⟨0⟩).obj ↦ g ⟨false⟩)
          (ULift.up none) g₁' g₂')).mp
        ((mem_relInternalHom_edges_iff x0MetricAlpha.obj (D.obj ⟨0⟩).obj
          (alphaRelEdge g₁' g₂')).1 h ⟨false⟩)
    dsimp only [D] at hfalse
    rcases (mem_clusterAlpha_alpha cluster6 0 rel6 _ _).1 hfalse with
      ⟨_, hf⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ <;> cases hf
  let ι₀g₁ : cI.pt.obj.carrier := (cI.ι.app ⟨0⟩).hom g₁'
  let ι₀g₂ : cI.pt.obj.carrier := (cI.ι.app ⟨0⟩).hom g₂'
  have hnot_cI : alphaRelEdge ι₀g₁ ι₀g₂ ∉ cI.pt.obj.edges := by
    intro hmem
    have hmap : alphaRelEdge ((hcI.desc sI).hom ι₀g₁) ((hcI.desc sI).hom ι₀g₂) ∈
        sI.pt.obj.edges :=
      (congrArg (· ∈ sI.pt.obj.edges)
        (binRelEdge_map (⇑(hcI.desc sI).hom) (ULift.up none) ι₀g₁ ι₀g₂)).mp
        ((hcI.desc sI).hom.map_edges hmem)
    have h1 : (hcI.desc sI).hom ι₀g₁ = g₁' :=
      DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (hcI.fac sI ⟨0⟩)) g₁'
    have h2 : (hcI.desc sI).hom ι₀g₂ = g₂' :=
      DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (hcI.fac sI ⟨0⟩)) g₂'
    rw [h1, h2] at hmap
    exact hnot_sI hmap
  have hmerge (i j : ULift.{u} (Fin 6)) (hcl : cluster6 i = cluster6 j) :
      (c.ι.app ⟨0⟩).hom i = (c.ι.app ⟨0⟩).hom j := by
    by_cases hij : i = j
    · subst hij; rfl
    · apply metricAlpha_eq_of_inv_nat c.pt
      intro n
      have hdn : metricAlphaEdge (UnitIntervalRat.invSucc n) i j ∈ (D.obj ⟨n⟩).obj.edges := by
        dsimp only [D]; refine (mem_clusterAlpha_metric cluster6 n rel6 _ _ _).2 ?_
        simp only [hij, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcl h]
        simp [UnitIntervalRat.val_invSucc]
      have hmap : metricAlphaEdge (UnitIntervalRat.invSucc n)
          ((c.ι.app ⟨n⟩).hom i) ((c.ι.app ⟨n⟩).hom j) ∈ c.pt.obj.edges :=
        (congrArg (· ∈ c.pt.obj.edges)
          (binRelEdge_map (⇑(c.ι.app ⟨n⟩).hom) (ULift.up (some (UnitIntervalRat.invSucc n)))
            (i : (D.obj ⟨n⟩).obj) j)).mp ((c.ι.app ⟨n⟩).hom.map_edges hdn)
      have hw (z : ULift.{u} (Fin 6)) : (c.ι.app ⟨n⟩).hom z = (c.ι.app ⟨0⟩).hom z :=
        DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (c.w (homOfLE (Nat.zero_le n)))) z
      rwa [hw i, hw j] at hmap
  have hmerge01 := hmerge ⟨0⟩ ⟨1⟩ rfl
  have hmerge23 := hmerge ⟨2⟩ ⟨3⟩ rfl
  let f₁ : relInternalHom x0MetricAlpha.obj c.pt.obj := cmp.hom ι₀g₁
  let f₂ : relInternalHom x0MetricAlpha.obj c.pt.obj := cmp.hom ι₀g₂
  have hcmp_edge : alphaRelEdge f₁ f₂ ∈
      ((hornInternalHom metricAlphaHornTheory.{u} x0MetricAlpha).obj c.pt).obj.edges := by
    refine (mem_relInternalHom_edges_iff x0MetricAlpha.obj c.pt.obj
      (alphaRelEdge f₁ f₂)).2 fun x ↦ ?_
    let evalPt : relInternalHom x0MetricAlpha.obj c.pt.obj → c.pt.obj := fun h ↦ h x
    have happ (g : relInternalHom x0MetricAlpha.obj (D.obj ⟨0⟩).obj) :
        evalPt (cmp.hom ((cI.ι.app ⟨0⟩).hom g)) = (c.ι.app ⟨0⟩).hom (g x) := by
      let lhs : x0MetricAlpha.obj ⟶ c.pt.obj := cmp.hom ((cI.ι.app ⟨0⟩).hom g)
      have heq : lhs = (g : x0MetricAlpha.obj ⟶ (D.obj ⟨0⟩).obj) ≫ (c.ι.app ⟨0⟩).hom :=
        (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
          (ihomColimitComparison_comp_ι metricAlphaHornTheory.{u} x0MetricAlpha c hcI ⟨0⟩))
          g).trans (hornInternalHom_map_hom_apply (c.ι.app ⟨0⟩) g)
      exact DFunLike.congr_fun heq x
    refine (congrArg (· ∈ c.pt.obj.edges)
      (binRelEdge_map evalPt (ULift.up none) f₁ f₂)).mpr ?_
    dsimp only [f₁, f₂, ι₀g₁, ι₀g₂]
    rw [happ g₁', happ g₂']
    rcases x with ⟨_ | _⟩
    · change alphaRelEdge ((c.ι.app ⟨0⟩).hom ⟨0⟩) ((c.ι.app ⟨0⟩).hom ⟨4⟩) ∈ c.pt.obj.edges
      rw [hmerge01]
      have he : alphaRelEdge (⟨1⟩ : ULift.{u} (Fin 6)) ⟨4⟩ ∈ (D.obj ⟨0⟩).obj.edges :=
        (mem_clusterAlpha_alpha cluster6 0 rel6 _ _).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      exact (congrArg (· ∈ c.pt.obj.edges)
        (binRelEdge_map (⇑(c.ι.app ⟨0⟩).hom) (ULift.up none)
          (⟨1⟩ : (D.obj ⟨0⟩).obj) ⟨4⟩)).mp ((c.ι.app ⟨0⟩).hom.map_edges he)
    · change alphaRelEdge ((c.ι.app ⟨0⟩).hom ⟨2⟩) ((c.ι.app ⟨0⟩).hom ⟨5⟩) ∈ c.pt.obj.edges
      rw [hmerge23]
      have he : alphaRelEdge (⟨3⟩ : ULift.{u} (Fin 6)) ⟨5⟩ ∈ (D.obj ⟨0⟩).obj.edges :=
        (mem_clusterAlpha_alpha cluster6 0 rel6 _ _).2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      exact (congrArg (· ∈ c.pt.obj.edges)
        (binRelEdge_map (⇑(c.ι.app ⟨0⟩).hom) (ULift.up none)
          (⟨3⟩ : (D.obj ⟨0⟩).obj) ⟨5⟩)).mp ((c.ι.app ⟨0⟩).hom.map_edges he)
  have hcmp_edge' : (alphaRelEdge ι₀g₁ ι₀g₂).map cmp.hom ∈
      ((hornInternalHom metricAlphaHornTheory.{u} x0MetricAlpha).obj c.pt).obj.edges :=
    (congrArg
      (· ∈ ((hornInternalHom metricAlphaHornTheory.{u} x0MetricAlpha).obj c.pt).obj.edges)
      (binRelEdge_map (⇑cmp.hom) (ULift.up none) ι₀g₁ ι₀g₂)).mpr hcmp_edge
  exact hnot_cI ((hcw D hc hcI).2 _ hcmp_edge')

end Remark317Part2

end Papers.arxiv_2107_03880
end
