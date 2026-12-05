module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Petrişan, Ralph Sarkis,
   "Semialgebras and Weak Distributive Laws", arXiv:2106.13489,
   https://arxiv.org/abs/2106.13489, DOI: https://doi.org/10.4204/EPTCS.351.14. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.SemialgebraPresentation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2106_13489.SemifreeMonad

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Presentation of Semialgebras for the Finite Distribution Monad

This module formalizes Section 5.3 (`exmps.tex:51-73`) and Appendix A.2 (`appendix.tex:274-362`)
of Petrişan and Sarkis (`arXiv:2106.13489`), establishing both the convex-algebra presentation of
the finite probability distribution monad `distTypeMonad` on `Convexity.StdSimplex ℝ X` over
`Type u` and the equational presentation of its Eilenberg–Moore semialgebras over
`FirstOrder.Language.Variety.ModelCat` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_13489.distTypeMonad`,
  `Papers.arxiv_2106_13489.weights_distTypeMonad_μ_apply`,
  `Papers.arxiv_2106_13489.OpenUnitInterval`,
  `Papers.arxiv_2106_13489.unitCompl`,
  `Papers.arxiv_2106_13489.unitMul`,
  `Papers.arxiv_2106_13489.unitSkewRight`,
  `Papers.arxiv_2106_13489.distDuple`: finite probability distribution monad `𝒟` on `Type u`
  and barycentric weight operations on `(0, 1)`.
- `Papers.arxiv_2106_13489.DistSemiFunc`,
  `Papers.arxiv_2106_13489.distSemiLanguage`,
  `Papers.arxiv_2106_13489.distSemiEquations`,
  `Papers.arxiv_2106_13489.distSemiVariety`,
  `Papers.arxiv_2106_13489.distSemiVariety_models_iff`: signature `Σ^s_𝒟 = {a : 1, +_p : 2}`
  and equational variety `E^s_𝒟` of convex semialgebras.
- `Papers.arxiv_2106_13489.distSemiEval`,
  `Papers.arxiv_2106_13489.distSemiRawFold`,
  `Papers.arxiv_2106_13489.distSemiRawFold_absorption`: multi-ary barycentric evaluation and
  `n ≥ 2` absorption identity.
- `Papers.arxiv_2106_13489.distSemiModelToSemialgebra`,
  `Papers.arxiv_2106_13489.distSemialgebraToSemiModel`,
  `Papers.arxiv_2106_13489.distSemiModelIsoSemialgebra`,
  `Papers.arxiv_2106_13489.distSemiModelEquivSemialgebra`,
  `Papers.arxiv_2106_13489.distSemiVariety_presentsSemialgebra`,
  `Papers.arxiv_2106_13489.distSemiModelIsoSemifreeAlgebra`: strict isomorphism and equivalence
  `Variety.ModelCat distSemiVariety ≅ distTypeMonad.Semialgebra` over `Type u`, concrete
  semialgebra presentation, and isomorphism to `(semifree distTypeMonad).Algebra`.
- `Papers.arxiv_2106_13489.DistAlgFunc`,
  `Papers.arxiv_2106_13489.distAlgLanguage`,
  `Papers.arxiv_2106_13489.distAlgVariety`,
  `Papers.arxiv_2106_13489.distAlgVariety_presentsMonad`: convex-algebra variety presenting
  `distTypeMonad`.
- `Papers.arxiv_2106_13489.planeProjDistSemialgebra`,
  `Papers.arxiv_2106_13489.not_mem_essImage_ofAlgebra_planeProjDistSemialgebra`: separating
  witness on `ℝ × ℝ` showing `EM_s(𝒟)` strictly extends `EM(𝒟)`.

## Source correspondence

Corresponds to `exmps.tex` and `appendix.tex:274-362`
(`arXiv:2106.13489`):
- `exmps.tex:52-56`: `distTypeMonad`, `weights_distTypeMonad_μ_apply`, `distAlgLanguage`,
  `distAlgVariety`, `distAlgVariety_presentsMonad`.
- ``, `exmps.tex:58-73`, `appendix.tex:274-362`: `distSemiLanguage`,
  `distSemiVariety`, `distSemiEval`, `distSemiRawFold_absorption`, `distSemiModelToSemialgebra`,
  `distSemialgebraToSemiModel`, `distSemiModelIsoSemialgebra`, `distSemiModelEquivSemialgebra`,
  `distSemiVariety_presentsSemialgebra`, `distSemiModelIsoSemifreeAlgebra`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2106_13489
open CategoryTheory CategoryTheory.Monad Convexity FirstOrder FirstOrder.Language
universe u

section DistributionMonad

/-- Finite probability distribution monad `𝒟` on `Type u` (`exmps.tex:52-55`). -/
@[expose] noncomputable def distTypeMonad : Monad (Type u) where
  toFunctor :=
    { obj X := StdSimplex ℝ X, map f := ↾(StdSimplex.map f)
      map_id _ := TypeCat.homEquiv.injective (funext StdSimplex.map_id)
      map_comp f g := TypeCat.homEquiv.injective (funext fun d ↦ (StdSimplex.map_map d f g).symm) }
  η := { app _ := ↾StdSimplex.single
         naturality _ _ f :=
           TypeCat.homEquiv.injective (funext fun x ↦ (StdSimplex.map_single x f).symm) }
  μ := { app _ := ↾ConvexSpace.sConvexComb
         naturality _ _ f :=
           TypeCat.homEquiv.injective (funext fun Φ ↦ (StdSimplex.map_sConvexComb Φ f).symm) }
  assoc _ := TypeCat.homEquiv.injective (funext fun Ψ ↦ (Convexity.sConvexComb_sConvexComb Ψ).symm)
  left_unit _ := TypeCat.homEquiv.injective
    (funext fun d ↦ sConvexComb_single (R := ℝ) (inst₃ := inferInstance) d)
  right_unit _ := TypeCat.homEquiv.injective <| funext fun d ↦ by
    change ConvexSpace.sConvexComb (d.map StdSimplex.single) = d
    rw [Convexity.sConvexComb_map, StdSimplex.iConvexComb_single]

@[simp, grind =] lemma distTypeMonad_obj (X : Type u) :
    distTypeMonad.{u}.obj X = StdSimplex ℝ X := by rfl
@[simp, grind =] lemma distTypeMonad_map_apply {X Y : Type u} (f : X ⟶ Y) (d : StdSimplex ℝ X) :
    (dsimp% distTypeMonad.{u}.map f d) = d.map f := by rfl
@[simp, grind =] lemma distTypeMonad_η_app_apply (X : Type u) (x : X) :
    (dsimp% distTypeMonad.{u}.η.app X x) = StdSimplex.single x := by rfl
@[simp, grind =] lemma distTypeMonad_μ_app_apply (X : Type u) (Φ : StdSimplex ℝ (StdSimplex ℝ X)) :
    (dsimp% distTypeMonad.{u}.μ.app X Φ) = Φ.sConvexComb := by rfl

/-- Pointwise mass formula `(μ_X Φ)(x) = ∑_{φ ∈ supp(Φ)} Φ(φ) · φ(x)` (`exmps.tex:55`). -/
theorem weights_distTypeMonad_μ_apply {X : Type u} (Φ : StdSimplex ℝ (StdSimplex ℝ X)) (x : X) :
    ((dsimp% distTypeMonad.{u}.μ.app X Φ) : StdSimplex ℝ X).weights x =
      ∑ φ ∈ Φ.weights.support, Φ.weights φ * φ.weights x := by
  change Φ.sConvexComb.weights x = _; rw [StdSimplex.weights_sConvexComb, Finsupp.sum_apply]; rfl

/-- Open unit interval `(0, 1) ⊆ ℝ` indexing binary barycentric operations `+_p`. -/
abbrev OpenUnitInterval : Type := Set.Ioo (0 : ℝ) 1
/-- Complement weight `1 - p ∈ (0, 1)` for `p ∈ (0, 1)`. -/
noncomputable def unitCompl (p : OpenUnitInterval) : OpenUnitInterval :=
  ⟨1 - p.1, sub_pos.mpr p.2.2, sub_lt_self 1 p.2.1⟩
@[simp, grind =] lemma coe_unitCompl (p : OpenUnitInterval) : (unitCompl p : ℝ) = 1 - p.1 := by rfl
/-- Product weight `p * q ∈ (0, 1)` for `p, q ∈ (0, 1)`. -/
noncomputable def unitMul (p q : OpenUnitInterval) : OpenUnitInterval :=
  ⟨p.1 * q.1, mul_pos p.2.1 q.2.1, by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2]⟩
@[simp, grind =] lemma coe_unitMul (p q : OpenUnitInterval) :
    (unitMul p q : ℝ) = p.1 * q.1 := by rfl
/-- Skew-associative right weight `p * (1 - q) / (1 - p * q) ∈ (0, 1)` (`exmps.tex:56, 65`). -/
noncomputable def unitSkewRight (p q : OpenUnitInterval) : OpenUnitInterval :=
  ⟨(p.1 * (1 - q.1)) / (1 - p.1 * q.1),
    div_pos (mul_pos p.2.1 (sub_pos.mpr q.2.2))
      (sub_pos.mpr (by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2])),
    (div_lt_one (sub_pos.mpr (by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2]))).mpr
      (by linarith [p.2.2])⟩
@[simp, grind =] lemma coe_unitSkewRight (p q : OpenUnitInterval) :
    (unitSkewRight p q : ℝ) = (p.1 * (1 - q.1)) / (1 - p.1 * q.1) := by rfl
/-- Binary distribution `p x + (1 - p) y` in `StdSimplex ℝ X` for `p ∈ (0, 1)`. -/
noncomputable def distDuple {X : Type u} (p : OpenUnitInterval) (x y : X) : StdSimplex ℝ X :=
  StdSimplex.duple x y p.2.1.le (unitCompl p).2.1.le (add_sub_cancel p.1 1)
@[simp, grind =] lemma weights_distDuple {X : Type u} (p : OpenUnitInterval) (x y : X) :
    (distDuple p x y).weights = Finsupp.single x p.1 + Finsupp.single y (1 - p.1) := by rfl
@[simp, grind =] lemma map_distDuple {X Y : Type u} (p : OpenUnitInterval) (x y : X) (f : X → Y) :
    (distDuple p x y).map f = distDuple p (f x) (f y) := StdSimplex.map_duple _ _ _ x y f

private lemma weights_distDuple_eq_smul {X : Type u} (p : OpenUnitInterval) (x y : X) :
    (distDuple p x y).weights =
      p.1 • (StdSimplex.single x).weights + (1 - p.1) • (StdSimplex.single y).weights := by
  ext z; simp [weights_distDuple, StdSimplex.weights_single]
private lemma weights_sConvexComb_distDuple {X : Type u} (p : OpenUnitInterval)
    (d₁ d₂ : StdSimplex ℝ X) :
    (distDuple p d₁ d₂).sConvexComb.weights = p.1 • d₁.weights + (1 - p.1) • d₂.weights := by
  rw [StdSimplex.weights_sConvexComb, weights_distDuple,
    Finsupp.sum_add_index' (fun d ↦ zero_smul ℝ d.weights) (fun d r₁ r₂ ↦ add_smul r₁ r₂ d.weights),
    Finsupp.sum_single_index (zero_smul ℝ d₁.weights),
    Finsupp.sum_single_index (zero_smul ℝ d₂.weights)]

end DistributionMonad

section PositiveConeEngine

private structure BarySystem (B : Type u) where
  op : OpenUnitInterval → B → B → B
  idem : ∀ p x, op p x x = x
  comm : ∀ p x y, op p x y = op (unitCompl p) y x
  assoc : ∀ p q x y z, op p (op q x y) z = op (unitMul p q) x (op (unitSkewRight p q) y z)
private inductive Cone {B : Type u} (S : BarySystem B) : Type u
  | zero : Cone S | pos (r : {r : ℝ // 0 < r}) (b : B) : Cone S
private noncomputable def coneRatio (r₁ r₂ : {r : ℝ // 0 < r}) : OpenUnitInterval :=
  ⟨r₁.1 / (r₁.1 + r₂.1), div_pos r₁.2 (add_pos r₁.2 r₂.2),
    (div_lt_one (add_pos r₁.2 r₂.2)).mpr (lt_add_of_pos_right r₁.1 r₂.2)⟩
private noncomputable def coneAdd {B : Type u} (S : BarySystem B) : Cone S → Cone S → Cone S
  | .zero, v => v | u, .zero => u
  | .pos r₁ b₁, .pos r₂ b₂ => .pos ⟨r₁.1 + r₂.1, add_pos r₁.2 r₂.2⟩ (S.op (coneRatio r₁ r₂) b₁ b₂)
private lemma coneAdd_comm {B : Type u} (S : BarySystem B) (u v : Cone S) :
    coneAdd S u v = coneAdd S v u := by
  rcases u with _ | ⟨r₁, b₁⟩; · cases v <;> rfl
  rcases v with _ | ⟨r₂, b₂⟩; · rfl
  have h12 := (add_pos r₁.2 r₂.2).ne'; have h21 := (add_pos r₂.2 r₁.2).ne'
  dsimp [coneAdd]; rw [S.comm, show unitCompl (coneRatio r₁ r₂) = coneRatio r₂ r₁ from
    Subtype.ext (by simp only [coe_unitCompl, coneRatio]; field_simp; ring)]
  exact congrArg (Cone.pos · _) (Subtype.ext (add_comm r₁.1 r₂.1))
private lemma coneAdd_assoc {B : Type u} (S : BarySystem B) (u v w : Cone S) :
    coneAdd S (coneAdd S u v) w = coneAdd S u (coneAdd S v w) := by
  rcases u with _ | ⟨r₁, b₁⟩; · rfl
  rcases v with _ | ⟨r₂, b₂⟩; · rfl
  rcases w with _ | ⟨r₃, b₃⟩; · rfl
  have h12 := (add_pos r₁.2 r₂.2).ne'; have h23 := (add_pos r₂.2 r₃.2).ne'
  have h123 := (add_pos (add_pos r₁.2 r₂.2) r₃.2).ne'
  have h123' := (add_pos r₁.2 (add_pos r₂.2 r₃.2)).ne'
  have hmul : unitMul (coneRatio ⟨r₁.1 + r₂.1, add_pos r₁.2 r₂.2⟩ r₃) (coneRatio r₁ r₂) =
      coneRatio r₁ ⟨r₂.1 + r₃.1, add_pos r₂.2 r₃.2⟩ :=
    Subtype.ext (by simp only [coe_unitMul, coneRatio]; field_simp; ring)
  have hskew : unitSkewRight (coneRatio ⟨r₁.1 + r₂.1, add_pos r₁.2 r₂.2⟩ r₃) (coneRatio r₁ r₂) =
      coneRatio r₂ r₃ := Subtype.ext <| by
    simp only [coe_unitSkewRight, coneRatio]
    have hd₁ : 1 - r₁.1 / (r₁.1 + r₂.1) = r₂.1 / (r₁.1 + r₂.1) := by field_simp; ring
    have hd₂ : 1 - (r₁.1 + r₂.1) / (r₁.1 + r₂.1 + r₃.1) * (r₁.1 / (r₁.1 + r₂.1)) =
        (r₂.1 + r₃.1) / (r₁.1 + r₂.1 + r₃.1) := by field_simp; ring
    rw [hd₁, hd₂]; field_simp
  dsimp [coneAdd]; rw [S.assoc, hmul, hskew]
  exact congrArg (Cone.pos · _) (Subtype.ext (add_assoc r₁.1 r₂.1 r₃.1))
private noncomputable instance instAddCommMonoidCone {B : Type u} (S : BarySystem B) :
    AddCommMonoid (Cone S) where
  add := coneAdd S; add_assoc := coneAdd_assoc S; zero := .zero
  zero_add u := by cases u <;> rfl
  add_zero u := by cases u <;> rfl
  nsmul := @nsmulRec (Cone S) ⟨.zero⟩ ⟨coneAdd S⟩; add_comm := coneAdd_comm S
private def coneWeightHom {B : Type u} (S : BarySystem B) : Cone S →+ ℝ where
  toFun | .zero => 0 | .pos r _ => r.1
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) <;>
      [exact (zero_add 0).symm; exact (zero_add _).symm; exact (add_zero _).symm; rfl]
private noncomputable def conePoint {B : Type u} (S : BarySystem B) (r : ℝ) (b : B) : Cone S :=
  if hr : 0 < r then .pos ⟨r, hr⟩ b else .zero
private lemma conePoint_zero {B : Type u} (S : BarySystem B) (b : B) : conePoint S 0 b = 0 := by
  change (if hr : (0 : ℝ) < 0 then Cone.pos ⟨0, hr⟩ b else .zero) = .zero; simp
private lemma conePoint_add {B : Type u} (S : BarySystem B) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (b : B) : conePoint S (r₁ + r₂) b = conePoint S r₁ b + conePoint S r₂ b := by
  by_cases h₁ : 0 < r₁
  · by_cases h₂ : 0 < r₂
    · change conePoint S (r₁ + r₂) b = coneAdd S (conePoint S r₁ b) (conePoint S r₂ b)
      simp [conePoint, h₁, h₂, add_pos h₁ h₂, coneAdd, S.idem]
    · obtain rfl : r₂ = 0 := le_antisymm (not_lt.mp h₂) hr₂; rw [add_zero, conePoint_zero, add_zero]
  · obtain rfl : r₁ = 0 := le_antisymm (not_lt.mp h₁) hr₁; rw [zero_add, conePoint_zero, zero_add]
private noncomputable def coneScaleAux {B : Type u} (S : BarySystem B) (c : ℝ) : Cone S → Cone S :=
  fun u ↦ if hc : 0 < c then
    match u with | .zero => .zero | .pos r b => .pos ⟨c * r.1, mul_pos hc r.2⟩ b else .zero
private noncomputable def coneScaleHom {B : Type u} (S : BarySystem B) (c : ℝ) :
    Cone S →+ Cone S where
  toFun := coneScaleAux S c
  map_zero' := by simp [coneScaleAux]; rfl
  map_add' u v := by
    change coneScaleAux S c (coneAdd S u v) = coneAdd S (coneScaleAux S c u) (coneScaleAux S c v)
    by_cases hc : 0 < c
    · rcases u with _ | ⟨r₁, b₁⟩; · cases v <;> simp [coneScaleAux, hc, coneAdd]
      rcases v with _ | ⟨r₂, b₂⟩; · simp [coneScaleAux, hc, coneAdd]
      simp only [coneScaleAux, hc, dite_true, coneAdd]
      have hr : coneRatio ⟨c * r₁.1, mul_pos hc r₁.2⟩ ⟨c * r₂.1, mul_pos hc r₂.2⟩ =
          coneRatio r₁ r₂ :=
        Subtype.ext (by dsimp [coneRatio]; rw [← mul_add, mul_div_mul_left _ _ hc.ne'])
      rw [hr]; exact congrArg (Cone.pos · _) (Subtype.ext (mul_add c r₁.1 r₂.1))
    · simp [coneScaleAux, hc, coneAdd]
private noncomputable def evalFinsupp {B X : Type u} (S : BarySystem B) (w : X →₀ ℝ)
    (g : X → B) : Cone S := w.sum fun x r ↦ conePoint S r (g x)
private lemma evalFinsupp_add {B X : Type u} (S : BarySystem B) {w₁ w₂ : X →₀ ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (g : X → B) :
    evalFinsupp S (w₁ + w₂) g = evalFinsupp S w₁ g + evalFinsupp S w₂ g := by
  classical
  rw [evalFinsupp, Finsupp.sum_of_support_subset (w₁ + w₂) Finsupp.support_add _
      (fun x _ ↦ conePoint_zero S (g x)),
    evalFinsupp, Finsupp.sum_of_support_subset w₁ Finset.subset_union_left _
      (fun x _ ↦ conePoint_zero S (g x)),
    evalFinsupp, Finsupp.sum_of_support_subset w₂ Finset.subset_union_right _
      (fun x _ ↦ conePoint_zero S (g x)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ conePoint_add S (hw₁ x) (hw₂ x) (g x)
private lemma evalFinsupp_finsetSum {B X : Type u} {ι : Type*} (S : BarySystem B) (s : Finset ι)
    (f : ι → X →₀ ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (g : X → B) :
    evalFinsupp S (∑ i ∈ s, f i) g = ∑ i ∈ s, evalFinsupp S (f i) g := by
  induction s using Finset.cons_induction with
  | empty => simp [evalFinsupp]
  | cons a t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, evalFinsupp_add S (hf a (Finset.mem_cons_self a t))
      (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) g,
      ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))]
private lemma coneWeight_evalFinsupp {B X : Type u} (S : BarySystem B) (d : StdSimplex ℝ X)
    (g : X → B) : coneWeightHom S (evalFinsupp S d.weights g) = 1 := by
  rw [evalFinsupp, Finsupp.sum, map_sum]
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans d.total
  dsimp [conePoint, coneWeightHom]; split_ifs with hpos
  · rfl
  · linarith [d.weights_nonneg x]
private def coneGetPos {B : Type u} {S : BarySystem B} : (c : Cone S) → coneWeightHom S c = 1 → B
  | .zero, h => False.elim (zero_ne_one h) | .pos _ b, _ => b
private lemma cone_eq_pos_of_weight {B : Type u} {S : BarySystem B} (u : Cone S)
    (hu : coneWeightHom S u = 1) : u = .pos ⟨1, zero_lt_one⟩ (coneGetPos u hu) := by
  rcases u with _ | ⟨r, b⟩
  · exact False.elim (zero_ne_one hu)
  · exact congrArg (Cone.pos · b) (Subtype.ext hu)
private noncomputable def evalSimplex {B X : Type u} (S : BarySystem B) (d : StdSimplex ℝ X)
    (g : X → B) : B := coneGetPos (evalFinsupp S d.weights g) (coneWeight_evalFinsupp S d g)
private lemma evalFinsupp_eq_pos {B X : Type u} (S : BarySystem B) (d : StdSimplex ℝ X)
    (g : X → B) : evalFinsupp S d.weights g = .pos ⟨1, zero_lt_one⟩ (evalSimplex S d g) :=
  cone_eq_pos_of_weight (evalFinsupp S d.weights g) (coneWeight_evalFinsupp S d g)
private lemma evalSimplex_eq_iff {B X : Type u} (S : BarySystem B) (d : StdSimplex ℝ X)
    (g : X → B) (b : B) :
    evalSimplex S d g = b ↔ evalFinsupp S d.weights g = .pos ⟨1, zero_lt_one⟩ b := by
  rw [evalFinsupp_eq_pos]; exact ⟨fun h ↦ h ▸ rfl, fun h ↦ (Cone.pos.inj h).2⟩
private lemma evalSimplex_single {B X : Type u} (S : BarySystem B) (x : X) (g : X → B) :
    evalSimplex S (.single x) g = g x := by
  rw [evalSimplex_eq_iff, StdSimplex.weights_single, evalFinsupp,
    Finsupp.sum_single_index (conePoint_zero S (g x))]; simp [conePoint]
private lemma evalSimplex_duple {B X : Type u} (S : BarySystem B) (p : OpenUnitInterval)
    (x y : X) (g : X → B) : evalSimplex S (distDuple p x y) g = S.op p (g x) (g y) := by
  have hp1 : 0 < 1 - p.1 := sub_pos.mpr p.2.2
  rw [evalSimplex_eq_iff, weights_distDuple,
    evalFinsupp_add S (Finsupp.single_nonneg.mpr p.2.1.le) (Finsupp.single_nonneg.mpr hp1.le) g,
    evalFinsupp, Finsupp.sum_single_index (conePoint_zero S (g x)),
    evalFinsupp, Finsupp.sum_single_index (conePoint_zero S (g y))]
  change coneAdd S (conePoint S p.1 (g x)) (conePoint S (1 - p.1) (g y)) = _
  simp only [conePoint, p.2.1, hp1, dite_true, coneAdd]
  have hsum : p.1 + (1 - p.1) = 1 := add_sub_cancel p.1 1
  rw [show coneRatio ⟨p.1, p.2.1⟩ ⟨1 - p.1, hp1⟩ = p from
    Subtype.ext (by dsimp [coneRatio]; rw [hsum, div_one])]
  exact congrArg (Cone.pos · _) (Subtype.ext hsum)
private lemma evalSimplex_map {B X Y : Type u} (S : BarySystem B) (d : StdSimplex ℝ X)
    (f : X → Y) (g : Y → B) : evalSimplex S (d.map f) g = evalSimplex S d (g ∘ f) := by
  rw [evalSimplex_eq_iff, ← evalFinsupp_eq_pos, StdSimplex.weights_map, Finsupp.mapDomain,
    Finsupp.sum, evalFinsupp_finsetSum S _ _
      (fun x _ ↦ Finsupp.single_nonneg.mpr (d.weights_nonneg x)) g]
  exact Finset.sum_congr rfl fun x _ ↦ Finsupp.sum_single_index (conePoint_zero S (g (f x)))
private lemma evalSimplex_sConvexComb {B X : Type u} (S : BarySystem B)
    (Φ : StdSimplex ℝ (StdSimplex ℝ X)) (g : X → B) :
    evalSimplex S Φ (fun d ↦ evalSimplex S d g) = evalSimplex S Φ.sConvexComb g := by
  rw [evalSimplex_eq_iff, ← evalFinsupp_eq_pos, StdSimplex.weights_sConvexComb, Finsupp.sum,
    evalFinsupp_finsetSum S _ _ (fun d _ ↦ smul_nonneg (Φ.weights_nonneg d) d.nonneg) g]
  refine (Finset.sum_congr rfl fun d _ ↦ ?_).symm
  have hsmul : evalFinsupp S (Φ.weights d • d.weights) g =
      coneScaleHom S (Φ.weights d) (evalFinsupp S d.weights g) := by
    rw [evalFinsupp, Finsupp.sum_of_support_subset _ Finsupp.support_smul _
      (fun x _ ↦ conePoint_zero S (g x)), evalFinsupp, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hc : 0 < Φ.weights d
    · by_cases hr : 0 < d.weights x
      · simp [coneScaleHom, coneScaleAux, conePoint, hc, hr, mul_pos hc hr]
      · have h0 := le_antisymm (not_lt.mp hr) (d.weights_nonneg x)
        simp [coneScaleHom, coneScaleAux, conePoint, hc, h0]
    · have h0 := le_antisymm (not_lt.mp hc) (Φ.weights_nonneg d)
      simp [coneScaleHom, coneScaleAux, conePoint, h0]
  rw [hsmul, evalFinsupp_eq_pos]
  dsimp [coneScaleHom, coneScaleAux, conePoint]; split_ifs <;> simp [mul_one]
private lemma map_evalSimplex {B₁ B₂ X : Type u} (S₁ : BarySystem B₁) (S₂ : BarySystem B₂)
    (h : B₁ → B₂) (hh : ∀ p x y, h (S₁.op p x y) = S₂.op p (h x) (h y))
    (d : StdSimplex ℝ X) (g : X → B₁) : h (evalSimplex S₁ d g) = evalSimplex S₂ d (h ∘ g) := by
  let cmap : Cone S₁ →+ Cone S₂ :=
    { toFun := fun | .zero => .zero | .pos r b => .pos r (h b), map_zero' := rfl
      map_add' := by rintro (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) <;>
        [rfl; rfl; rfl; exact congrArg (Cone.pos _) (hh _ _ _)] }
  symm; rw [evalSimplex_eq_iff]
  have heq := congrArg cmap (evalFinsupp_eq_pos S₁ d g)
  rw [evalFinsupp, Finsupp.sum, map_sum] at heq
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans heq
  dsimp [cmap, conePoint]; split_ifs <;> rfl

private def semiAct (X : distTypeMonad.{u}.Semialgebra) : StdSimplex ℝ X.A → X.A := X.a
private def algAct (X : distTypeMonad.{u}.Algebra) : StdSimplex ℝ X.A → X.A := X.a
private lemma semiAct_idem (X : distTypeMonad.{u}.Semialgebra) (x : X.A) :
    semiAct X (.single (semiAct X (.single x))) = semiAct X (.single x) :=
  congrArg (fun φ : X.A ⟶ X.A ↦ φ x) X.idempotent
private lemma semiAct_aηa (X : distTypeMonad.{u}.Semialgebra) (d : StdSimplex ℝ X.A) :
    semiAct X (.single (semiAct X d)) = semiAct X d :=
  congrArg (fun φ : distTypeMonad.obj X.A ⟶ X.A ↦ φ d) X.a_comp_η_comp_a
private lemma semiAct_assoc (X : distTypeMonad.{u}.Semialgebra)
    (Φ : StdSimplex ℝ (StdSimplex ℝ X.A)) :
    semiAct X Φ.sConvexComb = semiAct X (Φ.map (semiAct X)) :=
  congrArg (fun φ : distTypeMonad.obj (distTypeMonad.obj X.A) ⟶ X.A ↦ φ Φ) X.assoc
private lemma semiAct_duple_idem (X : distTypeMonad.{u}.Semialgebra) (p : OpenUnitInterval)
    (x y : X.A) : semiAct X (distDuple p (semiAct X (.single x)) (semiAct X (.single y))) =
      semiAct X (distDuple p x y) := by
  let Φ := distDuple p (StdSimplex.single (R := ℝ) x) (.single y)
  have hjoin : Φ.sConvexComb = distDuple p x y := StdSimplex.weights_inj.mp <| by
    rw [weights_sConvexComb_distDuple, weights_distDuple_eq_smul]
  rw [← map_distDuple p (StdSimplex.single (R := ℝ) x) (.single y) (semiAct X),
    ← semiAct_assoc X Φ, hjoin]

private noncomputable def semialgebraBarySystem (X : distTypeMonad.{u}.Semialgebra) :
    BarySystem {x : X.A // semiAct X (.single x) = x} where
  op p x y := ⟨semiAct X (distDuple p x.1 y.1), semiAct_aηa X _⟩
  idem p x := Subtype.ext <| by
    have hdup : distDuple p x.1 x.1 = StdSimplex.single x.1 :=
      StdSimplex.weights_inj.mp <| Finsupp.ext fun z ↦ by by_cases h : x.1 = z <;> simp [h]
    change semiAct X (distDuple p x.1 x.1) = x.1; rw [hdup, x.2]
  comm p x y := Subtype.ext <| congrArg (semiAct X) <|
    StdSimplex.weights_inj.mp <| Finsupp.ext fun z ↦ by simp [add_comm]
  assoc p q x y z := Subtype.ext <| by
    change semiAct X _ = semiAct X _
    let ΦL := distDuple p (distDuple q x.1 y.1) (.single z.1)
    let ΦR := distDuple (unitMul p q) (.single x.1) (distDuple (unitSkewRight p q) y.1 z.1)
    have hL : semiAct X (ΦL.map (semiAct X)) =
        semiAct X (distDuple p (semiAct X (distDuple q x.1 y.1)) z.1) := by
      dsimp only [ΦL]; rw [map_distDuple, z.2]
    have hR : semiAct X (ΦR.map (semiAct X)) =
        semiAct X (distDuple (unitMul p q) x.1
          (semiAct X (distDuple (unitSkewRight p q) y.1 z.1))) := by
      dsimp only [ΦR]; rw [map_distDuple, x.2]
    rw [← hL, ← semiAct_assoc X ΦL, ← hR, ← semiAct_assoc X ΦR]
    refine congrArg (semiAct X) (StdSimplex.weights_inj.mp (Finsupp.ext fun w ↦ ?_))
    have hden : 1 - p.1 * q.1 ≠ 0 := (sub_pos.mpr (by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2])).ne'
    have hd : 1 - p.1 * (1 - q.1) / (1 - p.1 * q.1) = (1 - p.1) / (1 - p.1 * q.1) := by
      field_simp; ring
    simp only [ΦL, ΦR, weights_sConvexComb_distDuple, weights_distDuple_eq_smul,
      coe_unitMul, coe_unitSkewRight, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hd]; field_simp; ring

private lemma filter_sum_pos {X : Type u} (w : StdSimplex ℝ X) (P : X → Prop) [DecidablePred P]
    (hP : ∃ x, P x ∧ w.weights x ≠ 0) : 0 < (w.weights.filter P).sum fun _ k ↦ k := by
  rcases hP with ⟨x, hPx, hx0⟩
  have hx : x ∈ (w.weights.filter P).support := by
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply]; simp [hPx, hx0]
  have hf : 0 ≤ w.weights.filter P := fun z ↦ by
    simp [Finsupp.filter_apply]; split_ifs <;> simp [w.weights_nonneg z]
  exact lt_of_lt_of_le (lt_of_le_of_ne (hf x) (Ne.symm (Finsupp.mem_support_iff.mp hx)))
    (Finset.single_le_sum (fun z _ ↦ hf z) hx)

private lemma semialgebra_apply_eq_evalSimplex (X : distTypeMonad.{u}.Semialgebra)
    (d : StdSimplex ℝ X.A) :
    semiAct X d = (evalSimplex (semialgebraBarySystem X) d
      (fun x ↦ ⟨semiAct X (.single x), semiAct_idem X x⟩)).1 := by
  classical
  let B := semialgebraBarySystem X
  let g : X.A → {x : X.A // semiAct X (.single x) = x} :=
    fun x ↦ ⟨semiAct X (.single x), semiAct_idem X x⟩
  have hmain : ∀ n : ℕ, ∀ w : StdSimplex ℝ X.A, w.weights.support.card = n →
      semiAct X w = (evalSimplex B w g).1 := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro w hcard; rcases w.support_weights_nonempty with ⟨x₀, hx₀⟩
    by_cases hle : n ≤ 1
    · have hc1 : w.weights.support.card = 1 :=
        hcard.trans (le_antisymm hle (hcard ▸ Finset.card_pos.mpr ⟨x₀, hx₀⟩))
      rcases Finset.card_eq_one.mp hc1 with ⟨x, hx⟩
      rw [StdSimplex.support_weights_eq_singleton.mp hx, evalSimplex_single]
    · rcases Finset.exists_mem_ne (by omega : 1 < w.weights.support.card) x₀ with ⟨y₀, hy₀, hyx⟩
      let s : Set X.A := {x₀}
      have hs : ∃ x ∈ s, w.weights x ≠ 0 := ⟨x₀, rfl, Finsupp.mem_support_iff.mp hx₀⟩
      have hs' : ∃ y ∈ sᶜ, w.weights y ≠ 0 := ⟨y₀, hyx, Finsupp.mem_support_iff.mp hy₀⟩
      let pval : ℝ := (w.weights.filter (· ∈ s)).sum fun _ k ↦ k
      let qval : ℝ := (w.weights.filter (· ∉ s)).sum fun _ k ↦ k
      have hpq : pval + qval = 1 := by
        change ((w.weights.filter (· ∈ s)).sum fun _ k ↦ k) +
          ((w.weights.filter (· ∉ s)).sum fun _ k ↦ k) = 1
        rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.filter_add_filter_not]; exact w.total
      have hq_pos := filter_sum_pos w (· ∉ s) hs'
      let p : OpenUnitInterval := ⟨pval, filter_sum_pos w (· ∈ s) hs, by linarith⟩
      let w' := w.restrict sᶜ hs'
      have hlt : w'.weights.support.card < n := by
        rw [← hcard]; dsimp only [w']; rw [StdSimplex.support_weights_restrict]
        exact Finset.card_lt_card ⟨Finset.filter_subset _ _,
          fun hsub ↦ (Finset.mem_filter.mp (hsub hx₀)).2 rfl⟩
      let Φ := distDuple p (.single x₀) w'
      have hΦ : Φ.sConvexComb = w := by
        rw [← StdSimplex.convexCombPair_restrict_restrict_compl w s hs hs',
          StdSimplex.restrict_singleton w x₀ hs]
        refine StdSimplex.weights_inj.mp (Finsupp.ext fun z ↦ ?_)
        have hq : 1 - pval = qval := by linarith
        simp [Φ, distDuple, convexCombPair, p, hq, pval, qval, w']
      rw [← hΦ, semiAct_assoc X Φ]; dsimp only [Φ]
      rw [map_distDuple, ih _ hlt w' rfl,
        ← evalSimplex_sConvexComb B (distDuple p (.single x₀) w') g,
        evalSimplex_duple B p (.single x₀) w' (fun d ↦ evalSimplex B d g), evalSimplex_single]; rfl
  exact hmain d.weights.support.card d rfl

end PositiveConeEngine

section DistributionSemialgebraPresentation

/-- Operation symbols `Σ^s_𝒟 = {a : 1, +_p : 2 | p ∈ (0, 1)}` of convex semialgebras. -/
inductive DistSemiFunc : ℕ → Type
  | aOp : DistSemiFunc 1 | bary (p : OpenUnitInterval) : DistSemiFunc 2
/-- First-order algebraic language `Σ^s_𝒟` of distribution semialgebras. -/
@[expose] def distSemiLanguage : Language.{0, 0} where
  Functions := DistSemiFunc; Relations _ := Empty
/-- `distSemiLanguage` has empty relations and is therefore algebraic. -/
instance instIsAlgebraicDistSemiLanguage : distSemiLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)
/-- Unary operation `a : M → M` on a `distSemiLanguage`-structure `M`. -/
@[expose] def distSemiAOp (M : Type u) [distSemiLanguage.Structure M] (x : M) : M :=
  Structure.funMap (L := distSemiLanguage) .aOp ![x]
lemma distSemiAOp_def (M : Type u) [distSemiLanguage.Structure M] (x : M) :
    distSemiAOp M x = Structure.funMap (L := distSemiLanguage) .aOp ![x] := rfl
/-- Binary barycentric operation `x +_p y` on a `distSemiLanguage`-structure `M`. -/
@[expose] def distSemiBary (M : Type u) [distSemiLanguage.Structure M]
    (p : OpenUnitInterval) (x y : M) : M :=
  Structure.funMap (L := distSemiLanguage) (.bary p) ![x, y]
lemma distSemiBary_def (M : Type u) [distSemiLanguage.Structure M] (p : OpenUnitInterval)
    (x y : M) : distSemiBary M p x y =
      Structure.funMap (L := distSemiLanguage) (.bary p) ![x, y] := rfl
/-- Syntactic unary term `a(t)` in `distSemiLanguage`. -/
@[expose] def distSemiATerm {α : Type*} (t : distSemiLanguage.Term α) :
    distSemiLanguage.Term α :=
  .func .aOp ![t]
/-- Syntactic binary barycentric term `t₁ +_p t₂` in `distSemiLanguage`. -/
@[expose] def distSemiBaryTerm {α : Type*} (p : OpenUnitInterval)
    (t₁ t₂ : distSemiLanguage.Term α) : distSemiLanguage.Term α := .func (.bary p) ![t₁, t₂]

@[simp, grind =] lemma realize_distSemiATerm {M : Type u} [distSemiLanguage.Structure M]
    {α : Type*} (v : α → M) (t : distSemiLanguage.Term α) :
    (distSemiATerm t).realize v = distSemiAOp M (t.realize v) := by
  dsimp [distSemiATerm, distSemiAOp, Term.realize]; congr 1; funext i; fin_cases i; rfl
@[simp, grind =] lemma realize_distSemiBaryTerm {M : Type u} [distSemiLanguage.Structure M]
    {α : Type*} (v : α → M) (p : OpenUnitInterval) (t₁ t₂ : distSemiLanguage.Term α) :
    (distSemiBaryTerm p t₁ t₂).realize v = distSemiBary M p (t₁.realize v) (t₂.realize v) := by
  dsimp [distSemiBaryTerm, distSemiBary, Term.realize]; congr 1; funext i; fin_cases i <;> rfl

/-- The six equational axiom schemas `E^s_𝒟` of convex semialgebras. -/
def distSemiEquations : Set distSemiLanguage.FinEquation :=
  {⟨1, (distSemiATerm (distSemiATerm (.var 0)), distSemiATerm (.var 0))⟩} ∪
    {e | ∃ p, e = ⟨2, (distSemiATerm (distSemiBaryTerm p (.var 0) (.var 1)),
      distSemiBaryTerm p (.var 0) (.var 1))⟩} ∪
    {e | ∃ p, e = ⟨2, (distSemiBaryTerm p (distSemiATerm (.var 0)) (distSemiATerm (.var 1)),
      distSemiBaryTerm p (.var 0) (.var 1))⟩} ∪
    {e | ∃ p, e = ⟨1, (distSemiBaryTerm p (.var 0) (.var 0), distSemiATerm (.var 0))⟩} ∪
    {e | ∃ p, e = ⟨2, (distSemiBaryTerm p (.var 0) (.var 1),
      distSemiBaryTerm (unitCompl p) (.var 1) (.var 0))⟩} ∪
    {e | ∃ p q, e = ⟨3, (distSemiBaryTerm p (distSemiBaryTerm q (.var 0) (.var 1)) (.var 2),
      distSemiBaryTerm (unitMul p q) (.var 0)
        (distSemiBaryTerm (unitSkewRight p q) (.var 1) (.var 2)))⟩}

/-- Equational variety `(Σ^s_𝒟, E^s_𝒟)` of distribution semialgebras. -/
def distSemiVariety : distSemiLanguage.Variety := ⟨distSemiEquations⟩

/-- Semantic characterization of models of `distSemiVariety`. -/
theorem distSemiVariety_models_iff (M : Type u) [distSemiLanguage.Structure M] :
    distSemiVariety.Models M ↔
      (∀ x : M, distSemiAOp M (distSemiAOp M x) = distSemiAOp M x) ∧
      (∀ p (x y : M), distSemiAOp M (distSemiBary M p x y) = distSemiBary M p x y) ∧
      (∀ p (x y : M), distSemiBary M p (distSemiAOp M x) (distSemiAOp M y) = distSemiBary M p x y) ∧
      (∀ p (x : M), distSemiBary M p x x = distSemiAOp M x) ∧
      (∀ p (x y : M), distSemiBary M p x y = distSemiBary M (unitCompl p) y x) ∧
      (∀ p q (x y z : M), distSemiBary M p (distSemiBary M q x y) z =
        distSemiBary M (unitMul p q) x (distSemiBary M (unitSkewRight p q) y z)) := by
  simp only [Variety.models_iff, distSemiVariety, distSemiEquations]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun p x y ↦ ?_, fun p x y ↦ ?_, fun p x ↦ ?_, fun p x y ↦ ?_,
    fun p q x y z ↦ ?_⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ e he ↦ ?_⟩
  · simpa using satisfiesEquation_iff.mp (h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))) ![x]
  · simpa using satisfiesEquation_iff.mp
      (h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))))) ![x, y]
  · simpa using satisfiesEquation_iff.mp (h _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩))))) ![x, y]
  · simpa using satisfiesEquation_iff.mp (h _ (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))) ![x]
  · simpa using satisfiesEquation_iff.mp (h _ (Or.inl (Or.inr ⟨p, rfl⟩))) ![x, y]
  · simpa using satisfiesEquation_iff.mp (h _ (Or.inr ⟨p, q, rfl⟩)) ![x, y, z]
  · rw [satisfiesEquation_iff]
    rcases he with (((((rfl | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, q, rfl⟩)
    · intro v; simpa using h1 (v 0)
    · intro v; simpa using h2 p (v 0) (v 1)
    · intro v; simpa using h3 p (v 0) (v 1)
    · intro v; simpa using h4 p (v 0)
    · intro v; simpa using h5 p (v 0) (v 1)
    · intro v; simpa using h6 p q (v 0) (v 1) (v 2)

private def distSemiFixedBarySystem {M : Type u} [distSemiLanguage.Structure M]
    (hM : distSemiVariety.Models M) : BarySystem {x : M // distSemiAOp M x = x} where
  op p x y := ⟨distSemiBary M p x.1 y.1, ((distSemiVariety_models_iff M).mp hM).2.1 p x.1 y.1⟩
  idem p x := Subtype.ext <| (((distSemiVariety_models_iff M).mp hM).2.2.2.1 p x.1).trans x.2
  comm p x y := Subtype.ext <| ((distSemiVariety_models_iff M).mp hM).2.2.2.2.1 p x.1 y.1
  assoc p q x y z := Subtype.ext <| ((distSemiVariety_models_iff M).mp hM).2.2.2.2.2 p q x.1 y.1 z.1

/-- Choice-free multi-ary evaluation `⨄_{i=1}^n p_i a(x_i)` in a `distSemiVariety`-model `M`. -/
noncomputable def distSemiEval {M : Type u} [distSemiLanguage.Structure M]
    (hM : distSemiVariety.Models M) (d : StdSimplex ℝ M) : M :=
  (evalSimplex (distSemiFixedBarySystem hM) d
    (fun x ↦ ⟨distSemiAOp M x, ((distSemiVariety_models_iff M).mp hM).1 x⟩)).1

@[simp, grind =] theorem distSemiEval_single {M : Type u} [distSemiLanguage.Structure M]
    (hM : distSemiVariety.Models M) (x : M) : distSemiEval hM (.single x) = distSemiAOp M x := by
  dsimp [distSemiEval]; rw [evalSimplex_single]
@[simp, grind =] theorem distSemiEval_duple {M : Type u} [distSemiLanguage.Structure M]
    (hM : distSemiVariety.Models M) (p : OpenUnitInterval) (x y : M) :
    distSemiEval hM (distDuple p x y) = distSemiBary M p x y := by
  dsimp [distSemiEval]; rw [evalSimplex_duple]
  exact ((distSemiVariety_models_iff M).mp hM).2.2.1 p x y
@[simp, grind =] theorem distSemiAOp_distSemiEval {M : Type u} [distSemiLanguage.Structure M]
    (hM : distSemiVariety.Models M) (d : StdSimplex ℝ M) :
    distSemiAOp M (distSemiEval hM d) = distSemiEval hM d :=
  (evalSimplex (distSemiFixedBarySystem hM) d _).2
@[simp, grind =] theorem distSemiEval_map_aOp {M : Type u} [distSemiLanguage.Structure M]
    (hM : distSemiVariety.Models M) (d : StdSimplex ℝ M) :
    distSemiEval hM (d.map (distSemiAOp M)) = distSemiEval hM d := by
  dsimp [distSemiEval]; rw [evalSimplex_map]
  exact congrArg Subtype.val (congrArg (evalSimplex _ d)
    (funext fun x ↦ Subtype.ext (((distSemiVariety_models_iff M).mp hM).1 x)))

/-- Raw left-associated barycentric fold `⨄_{i=1}^{n+1} w_i x_i` on positive weights. -/
noncomputable def distSemiRawFold (M : Type u) [distSemiLanguage.Structure M] :
    (n : ℕ) → (Fin (n + 1) → {r : ℝ // 0 < r}) → (Fin (n + 1) → M) → M
  | 0, _, x => x 0
  | n + 1, w, x =>
      distSemiBary M
        (coneRatio ⟨∑ i : Fin (n + 1), (w i.castSucc).1,
          Finset.sum_pos (fun i _ ↦ (w i.castSucc).2) Finset.univ_nonempty⟩ (w (Fin.last (n + 1))))
        (distSemiRawFold M n (fun i ↦ w i.castSucc) (fun i ↦ x i.castSucc)) (x (Fin.last (n + 1)))
private lemma distSemiRawFold_succ (M : Type u) [distSemiLanguage.Structure M] (n : ℕ)
    (w : Fin (n + 2) → {r : ℝ // 0 < r}) (x : Fin (n + 2) → M) :
    distSemiRawFold M (n + 1) w x =
      distSemiBary M
        (coneRatio ⟨∑ i : Fin (n + 1), (w i.castSucc).1,
          Finset.sum_pos (fun i _ ↦ (w i.castSucc).2) Finset.univ_nonempty⟩ (w (Fin.last (n + 1))))
        (distSemiRawFold M n (fun i ↦ w i.castSucc) (fun i ↦ x i.castSucc))
        (x (Fin.last (n + 1))) := by rfl

/-- Multi-ary absorption identity for `m + 2 ≥ 2` inputs:
`a(⨄_{i=1}^{m+2} w_i x_i) = ⨄_{i=1}^{m+2} w_i x_i = ⨄_{i=1}^{m+2} w_i (a x_i)`. -/
theorem distSemiRawFold_absorption {M : Type u} [distSemiLanguage.Structure M]
    (hM : distSemiVariety.Models M) (m : ℕ) (w : Fin (m + 2) → {r : ℝ // 0 < r})
    (x : Fin (m + 2) → M) :
    distSemiAOp M (distSemiRawFold M (m + 1) w x) = distSemiRawFold M (m + 1) w x ∧
      distSemiRawFold M (m + 1) w (fun i ↦ distSemiAOp M (x i)) =
        distSemiRawFold M (m + 1) w x := by
  rcases (distSemiVariety_models_iff M).mp hM with ⟨_, h2, h3, _, _, _⟩
  induction m with
  | zero => dsimp [distSemiRawFold]; exact ⟨h2 _ _ _, h3 _ _ _⟩
  | succ k ih =>
    rcases ih (fun i ↦ w i.castSucc) (fun i ↦ x i.castSucc) with ⟨ihA, ihMap⟩
    refine ⟨by rw [distSemiRawFold_succ]; exact h2 _ _ _, ?_⟩
    rw [distSemiRawFold_succ M (k + 1), distSemiRawFold_succ M (k + 1), ihMap]
    exact (congrArg (fun u ↦ distSemiBary M _ u _) ihA.symm).trans (h3 _ _ _)

/-- Build a `distSemiLanguage.Structure` on `M` from `a : M → M` and `b : (0, 1) → M → M → M`. -/
@[expose, instance_reducible] def distSemiStructureOfOps {M : Type u} (a : M → M)
    (b : OpenUnitInterval → M → M → M) : distSemiLanguage.Structure M where
  funMap {n} op v := match op with | .aOp => a (v 0) | .bary p => b p (v 0) (v 1)
  RelMap {_} r _ := Empty.elim r
/-- Reconstructing a `distSemiLanguage.Structure` from `distSemiAOp` and `distSemiBary` yields the
original structure. -/
lemma distSemiStructure_eq {M : Type u} (str : distSemiLanguage.Structure M) :
    distSemiStructureOfOps (@distSemiAOp M str) (@distSemiBary M str) = str := by
  cases str with | mk f r =>
  dsimp [distSemiStructureOfOps, distSemiAOp, distSemiBary]; congr
  · funext n op v; cases op with
    | aOp => exact congrArg (f .aOp) (funext fun i ↦ by fin_cases i; rfl)
    | bary p => exact congrArg (f (.bary p)) (funext fun i ↦ by fin_cases i <;> rfl)
  · funext n rel; exact Empty.elim rel
private lemma models_distSemialgebra (X : distTypeMonad.{u}.Semialgebra) :
    @Variety.Models distSemiLanguage distSemiVariety X.A
      (distSemiStructureOfOps (fun x ↦ semiAct X (.single x))
        (fun p x y ↦ semiAct X (distDuple p x y))) := by
  let str := distSemiStructureOfOps (fun x ↦ semiAct X (.single x))
    (fun p x y ↦ semiAct X (distDuple p x y))
  let B := semialgebraBarySystem X; let h3 := semiAct_duple_idem X
  rw [@distSemiVariety_models_iff X.A str]
  refine ⟨semiAct_idem X, fun p x y ↦ semiAct_aηa X _, h3,
    fun p x ↦ (h3 p x x).symm.trans (congrArg Subtype.val (B.idem p ⟨_, semiAct_idem X x⟩)),
    fun p x y ↦ (h3 p x y).symm.trans <|
      (congrArg Subtype.val (B.comm p ⟨_, semiAct_idem X x⟩ ⟨_, semiAct_idem X y⟩)).trans
        (h3 _ y x), fun p q x y z ↦ ?_⟩
  change semiAct X (distDuple p (semiAct X (distDuple q x y)) z) =
    semiAct X (distDuple (unitMul p q) x (semiAct X (distDuple (unitSkewRight p q) y z)))
  rw [← h3 p _ z, semiAct_aηa X, ← h3 (unitMul p q) x _, semiAct_aηa X]
  have hb := congrArg Subtype.val (B.assoc p q ⟨_, semiAct_idem X x⟩
    ⟨_, semiAct_idem X y⟩ ⟨_, semiAct_idem X z⟩)
  dsimp [B, semialgebraBarySystem] at hb; rwa [h3 q x y, h3 (unitSkewRight p q) y z] at hb

/-- Canonical functor `Variety.ModelCat distSemiVariety ⥤ distTypeMonad.Semialgebra` sending a
convex semialgebra model `A` to `(A, distSemiEval)`. -/
noncomputable def distSemiModelToSemialgebra :
    Variety.ModelCat.{0, 0, u} distSemiVariety ⥤ distTypeMonad.{u}.Semialgebra where
  obj A :=
    { A := A, a := ↾(distSemiEval A.models_variety)
      assoc := TypeCat.homEquiv.injective <| funext fun (Φ : StdSimplex ℝ (StdSimplex ℝ A)) ↦ by
        let gA : A → {x : A // distSemiAOp A x = x} :=
          fun x ↦ ⟨distSemiAOp A x, ((distSemiVariety_models_iff A).mp A.models_variety).1 x⟩
        change (evalSimplex (distSemiFixedBarySystem A.models_variety) Φ.sConvexComb gA).1 =
          (evalSimplex (distSemiFixedBarySystem A.models_variety)
            (Φ.map (distSemiEval A.models_variety)) gA).1
        have hcomp : (gA ∘ distSemiEval A.models_variety) =
            fun d ↦ evalSimplex (distSemiFixedBarySystem A.models_variety) d gA :=
          funext fun d ↦ Subtype.ext (evalSimplex (distSemiFixedBarySystem A.models_variety) d gA).2
        rw [evalSimplex_map, hcomp, evalSimplex_sConvexComb] }
  map {A B} f :=
    { f := ↾f.hom
      h := TypeCat.homEquiv.injective <| funext fun (d : StdSimplex ℝ A) ↦ by
        let gA : A → {x : A // distSemiAOp A x = x} :=
          fun x ↦ ⟨distSemiAOp A x, ((distSemiVariety_models_iff A).mp A.models_variety).1 x⟩
        let gB : B → {y : B // distSemiAOp B y = y} :=
          fun y ↦ ⟨distSemiAOp B y, ((distSemiVariety_models_iff B).mp B.models_variety).1 y⟩
        change (evalSimplex (distSemiFixedBarySystem B.models_variety) (d.map f.hom) gB).1 =
          f.hom (evalSimplex (distSemiFixedBarySystem A.models_variety) d gA).1
        rw [evalSimplex_map]
        have hmapA : ∀ x : A, f.hom (distSemiAOp A x) = distSemiAOp B (f.hom x) := fun x ↦ by
          have h0 := f.hom.map_fun .aOp ![x]
          rwa [show (⇑f.hom ∘ ![x]) = ![f.hom x] from funext fun i ↦ by fin_cases i; rfl] at h0
        let fFix : {x : A // distSemiAOp A x = x} → {y : B // distSemiAOp B y = y} :=
          fun x ↦ ⟨f.hom x.1, by rw [← hmapA x.1, x.2]⟩
        have hfFix : ∀ p x y, fFix ((distSemiFixedBarySystem A.models_variety).op p x y) =
            (distSemiFixedBarySystem B.models_variety).op p (fFix x) (fFix y) := fun p x y ↦ by
          apply Subtype.ext; have h0 := f.hom.map_fun (.bary p) ![x.1, y.1]
          rwa [show (⇑f.hom ∘ ![x.1, y.1]) = ![f.hom x.1, f.hom y.1] from
            funext fun i ↦ by fin_cases i <;> rfl] at h0
        have heval := map_evalSimplex (distSemiFixedBarySystem A.models_variety)
          (distSemiFixedBarySystem B.models_variety) fFix hfFix d gA
        rw [show (fFix ∘ gA) = (gB ∘ f.hom) from funext fun x ↦ Subtype.ext (hmapA x)] at heval
        exact (congrArg Subtype.val heval).symm }

/-- Canonical inverse functor `distTypeMonad.Semialgebra ⥤ Variety.ModelCat distSemiVariety`
extracting `a x := X.a (StdSimplex.single x)` and `x +_p y := X.a (distDuple p x y)`. -/
noncomputable def distSemialgebraToSemiModel :
    distTypeMonad.{u}.Semialgebra ⥤ Variety.ModelCat.{0, 0, u} distSemiVariety where
  obj X := @Variety.ModelCat.of distSemiLanguage distSemiVariety X.A
    (distSemiStructureOfOps (fun x ↦ semiAct X (.single x))
      (fun p x y ↦ semiAct X (distDuple p x y))) (models_distSemialgebra X)
  map {X Y} g :=
    { hom := @Language.Hom.mk distSemiLanguage X.A Y.A
        (distSemiStructureOfOps (fun x ↦ semiAct X (.single x))
          (fun p x y ↦ semiAct X (distDuple p x y)))
        (distSemiStructureOfOps (fun x ↦ semiAct Y (.single x))
          (fun p x y ↦ semiAct Y (distDuple p x y))) g.f
        (by
          let gf : X.A → Y.A := g.f
          have hg : ∀ d : StdSimplex ℝ X.A, semiAct Y (d.map gf) = gf (semiAct X d) :=
            fun d ↦ congrArg (fun φ : distTypeMonad.obj X.A ⟶ Y.A ↦ φ d) g.h
          intro n op v; cases op with
          | aOp => exact (StdSimplex.map_single (R := ℝ) (v 0) gf ▸ hg (.single (v 0))).symm
          | bary p => exact (map_distDuple p (v 0) (v 1) gf ▸ hg (distDuple p (v 0) (v 1))).symm)
        (fun {_} r _ ↦ Empty.elim r) }

private lemma modelCat_of_eq {L : Language.{0, 0}} {V : L.Variety}
    (A : Variety.ModelCat.{0, 0, u} V) {M : Type u} {str : L.Structure M}
    (hm : @Variety.Models L V M str) (hM : M = A.carrier) (hstr : hM ▸ str = A.str) :
    @Variety.ModelCat.of L V M str hm = A := by
  cases A with | mk carrier models =>
  rename_i str₀; dsimp only at hM hstr; subst hM; dsimp only at hstr; subst hstr
  rw [Variety.ModelCat.of_def, Quasivariety.ModelCat.of_def]

/-- Strict inverse identity `distSemiModelToSemialgebra ⋙ distSemialgebraToSemiModel = 𝟭 _`. -/
theorem distSemiModelToSemialgebra_comp_inv :
    distSemiModelToSemialgebra.{u} ⋙ distSemialgebraToSemiModel.{u} =
      𝟭 (Variety.ModelCat.{0, 0, u} distSemiVariety) := by
  have hobj : ∀ A : Variety.ModelCat.{0, 0, u} distSemiVariety,
      distSemialgebraToSemiModel.obj (distSemiModelToSemialgebra.obj A) = A := fun A ↦ by
    refine modelCat_of_eq A (models_distSemialgebra (distSemiModelToSemialgebra.obj A)) rfl ?_
    change distSemiStructureOfOps (fun x ↦ distSemiEval A.models_variety (.single x))
      (fun p x y ↦ distSemiEval A.models_variety (distDuple p x y)) = A.str
    rw [show (fun x ↦ distSemiEval A.models_variety (.single x)) = distSemiAOp A from
      funext (distSemiEval_single A.models_variety),
      show (fun p x y ↦ distSemiEval A.models_variety (distDuple p x y)) = distSemiBary A from
        funext fun p ↦ funext fun x ↦ funext fun y ↦ distSemiEval_duple A.models_variety p x y]
    exact distSemiStructure_eq A.str
  refine CategoryTheory.Functor.ext hobj fun A B f ↦ ?_; ext x
  have eqToHom_hom : ∀ {P Q : Variety.ModelCat.{0, 0, u} distSemiVariety} (h : P = Q) (z : P),
      (eqToHom h).hom z = cast (congrArg Quasivariety.ModelCat.carrier h) z := by
    intro P Q h z; subst h; rfl
  change f.hom x = (eqToHom (hobj B).symm).hom (f.hom ((eqToHom (hobj A)).hom x))
  rw [eqToHom_hom, eqToHom_hom]; rfl

/-- Strict inverse identity `distSemialgebraToSemiModel ⋙ distSemiModelToSemialgebra = 𝟭 _`. -/
theorem distSemialgebraToSemiModel_comp_to :
    distSemialgebraToSemiModel.{u} ⋙ distSemiModelToSemialgebra.{u} =
      𝟭 distTypeMonad.{u}.Semialgebra := by
  have hobj : ∀ X : distTypeMonad.{u}.Semialgebra,
      distSemiModelToSemialgebra.obj (distSemialgebraToSemiModel.obj X) = X := fun X ↦ by
    have ha : (distSemiModelToSemialgebra.obj (distSemialgebraToSemiModel.obj X)).a = X.a :=
      TypeCat.homEquiv.injective <| funext fun (d : StdSimplex ℝ X.A) ↦
        (semialgebra_apply_eq_evalSimplex X d).symm
    cases X with | mk A a asc =>
    dsimp only [distSemiModelToSemialgebra, distSemialgebraToSemiModel] at ha ⊢; congr 1
  refine CategoryTheory.Functor.ext hobj fun X Y g ↦ Semialgebra.hom_ext <|
    TypeCat.homEquiv.injective <| funext fun x ↦ ?_
  have eqToHom_f : ∀ {P Q : distTypeMonad.{u}.Semialgebra} (h : P = Q) (z : P.A),
      (eqToHom h).f z = cast (congrArg Semialgebra.A h) z := by intro P Q h z; subst h; rfl
  change g.f x = (eqToHom (hobj Y).symm).f (g.f ((eqToHom (hobj X)).f x))
  rw [eqToHom_f, eqToHom_f]; rfl

/-- Strict isomorphism of categories
`Cat.of (Variety.ModelCat distSemiVariety) ≅ Cat.of distTypeMonad.Semialgebra`. -/
noncomputable def distSemiModelIsoSemialgebra :
    Cat.of (Variety.ModelCat.{0, 0, u} distSemiVariety) ≅ Cat.of distTypeMonad.{u}.Semialgebra where
  hom := distSemiModelToSemialgebra.{u}.toCatHom; inv := distSemialgebraToSemiModel.{u}.toCatHom
  hom_inv_id := congrArg Functor.toCatHom distSemiModelToSemialgebra_comp_inv
  inv_hom_id := congrArg Functor.toCatHom distSemialgebraToSemiModel_comp_to

/-- Equivalence of categories `Variety.ModelCat distSemiVariety ≌ distTypeMonad.Semialgebra`. -/
noncomputable def distSemiModelEquivSemialgebra :
    Variety.ModelCat.{0, 0, u} distSemiVariety ≌ distTypeMonad.{u}.Semialgebra where
  functor := distSemiModelToSemialgebra.{u}; inverse := distSemialgebraToSemiModel.{u}
  unitIso := eqToIso distSemiModelToSemialgebra_comp_inv.symm
  counitIso := eqToIso distSemialgebraToSemiModel_comp_to
  functor_unitIso_comp _ := by
    simp only [Functor.id_obj, Functor.comp_obj, eqToIso.hom, eqToHom_app, eqToHom_map,
      eqToHom_trans, eqToHom_refl]

@[simp, grind =] theorem distSemiModelToSemialgebra_comp_forget :
    distSemiModelToSemialgebra.{u} ⋙ Semialgebra.forget distTypeMonad.{u} =
      distSemiVariety.modelCatForget := by rfl
@[simp, grind =] theorem distSemialgebraToSemiModel_comp_forget :
    distSemialgebraToSemiModel.{u} ⋙ distSemiVariety.modelCatForget =
      Semialgebra.forget distTypeMonad.{u} := by rfl

/-- `distSemiVariety` concretely presents `distTypeMonad.Semialgebra` over `Type u`. -/
theorem distSemiVariety_presentsSemialgebra :
    Variety.PresentsSemialgebra.{0, 0, u} distSemiVariety distTypeMonad.{u} :=
  ⟨distSemiModelToSemialgebra.{u}, distSemialgebraToSemiModel.{u},
    distSemiModelToSemialgebra_comp_inv, distSemialgebraToSemiModel_comp_to,
    distSemiModelToSemialgebra_comp_forget⟩

/-- Strict isomorphism of categories between `(Σ^s_𝒟, E^s_𝒟)`-algebras and Eilenberg–Moore
algebras for the semifree monad `semifree distTypeMonad`. -/
noncomputable def distSemiModelIsoSemifreeAlgebra :
    Cat.of (Variety.ModelCat.{0, 0, u} distSemiVariety) ≅
      Cat.of (semifree distTypeMonad.{u}).Algebra :=
  distSemiModelIsoSemialgebra.{u} ≪≫ semialgebraIsoSemifreeAlgebra distTypeMonad.{u}
/-- Equivalence of categories between `(Σ^s_𝒟, E^s_𝒟)`-algebras and Eilenberg–Moore algebras for
`semifree distTypeMonad`. -/
noncomputable def distSemiModelEquivSemifreeAlgebra :
    Variety.ModelCat.{0, 0, u} distSemiVariety ≌ (semifree distTypeMonad.{u}).Algebra :=
  distSemiModelEquivSemialgebra.{u}.trans (semialgebraEquivSemifreeAlgebra distTypeMonad.{u})

end DistributionSemialgebraPresentation

section ConvexAlgebraPresentation

/-- Operation symbols `{+_p : 2 | p ∈ (0, 1)}` of convex algebras. -/
inductive DistAlgFunc : ℕ → Type | bary (p : OpenUnitInterval) : DistAlgFunc 2
/-- First-order algebraic language of convex algebras over `(0, 1)`. -/
@[expose] def distAlgLanguage : Language.{0, 0} where Functions := DistAlgFunc; Relations _ := Empty
/-- `distAlgLanguage` has empty relations and is therefore algebraic. -/
instance instIsAlgebraicDistAlgLanguage : distAlgLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)
/-- Binary barycentric operation `x +_p y` on a `distAlgLanguage`-structure `M`. -/
@[expose] def distAlgBary (M : Type u) [distAlgLanguage.Structure M]
    (p : OpenUnitInterval) (x y : M) : M :=
  Structure.funMap (L := distAlgLanguage) (.bary p) ![x, y]
lemma distAlgBary_def (M : Type u) [distAlgLanguage.Structure M] (p : OpenUnitInterval)
    (x y : M) : distAlgBary M p x y =
      Structure.funMap (L := distAlgLanguage) (.bary p) ![x, y] := rfl
/-- Syntactic binary barycentric term `t₁ +_p t₂` in `distAlgLanguage`. -/
@[expose] def distAlgBaryTerm {α : Type*} (p : OpenUnitInterval)
    (t₁ t₂ : distAlgLanguage.Term α) : distAlgLanguage.Term α := .func (.bary p) ![t₁, t₂]
lemma distAlgBaryTerm_def {α : Type*} (p : OpenUnitInterval)
    (t₁ t₂ : distAlgLanguage.Term α) : distAlgBaryTerm p t₁ t₂ = .func (.bary p) ![t₁, t₂] := rfl
@[simp, grind =] lemma realize_distAlgBaryTerm {M : Type u} [distAlgLanguage.Structure M]
    {α : Type*} (v : α → M) (p : OpenUnitInterval) (t₁ t₂ : distAlgLanguage.Term α) :
    (distAlgBaryTerm p t₁ t₂).realize v = distAlgBary M p (t₁.realize v) (t₂.realize v) := by
  dsimp [distAlgBaryTerm, distAlgBary, Term.realize]; congr 1; funext i; fin_cases i <;> rfl

/-- Defining equations of convex algebras: idempotence, skew-commutativity, and
skew-associativity. -/
@[expose] def distAlgEquations : Set distAlgLanguage.FinEquation :=
  {e | ∃ p, e = ⟨1, (distAlgBaryTerm p (.var 0) (.var 0), .var 0)⟩} ∪
    {e | ∃ p, e = ⟨2, (distAlgBaryTerm p (.var 0) (.var 1),
      distAlgBaryTerm (unitCompl p) (.var 1) (.var 0))⟩} ∪
    {e | ∃ p q, e = ⟨3, (distAlgBaryTerm p (distAlgBaryTerm q (.var 0) (.var 1)) (.var 2),
      distAlgBaryTerm (unitMul p q) (.var 0)
        (distAlgBaryTerm (unitSkewRight p q) (.var 1) (.var 2)))⟩}
lemma distAlgEquations_def : distAlgEquations =
    {e | ∃ p, e = ⟨1, (distAlgBaryTerm p (.var 0) (.var 0), .var 0)⟩} ∪
      {e | ∃ p, e = ⟨2, (distAlgBaryTerm p (.var 0) (.var 1),
        distAlgBaryTerm (unitCompl p) (.var 1) (.var 0))⟩} ∪
      {e | ∃ p q, e = ⟨3, (distAlgBaryTerm p (distAlgBaryTerm q (.var 0) (.var 1)) (.var 2),
        distAlgBaryTerm (unitMul p q) (.var 0)
          (distAlgBaryTerm (unitSkewRight p q) (.var 1) (.var 2)))⟩} := rfl

/-- Equational variety of convex algebras presenting `distTypeMonad`. -/
@[expose] def distAlgVariety : distAlgLanguage.Variety := ⟨distAlgEquations⟩
lemma distAlgVariety_def : distAlgVariety = ⟨distAlgEquations⟩ := rfl

/-- Semantic characterization of models of `distAlgVariety`. -/
theorem distAlgVariety_models_iff (M : Type u) [distAlgLanguage.Structure M] :
    distAlgVariety.Models M ↔
      (∀ p (x : M), distAlgBary M p x x = x) ∧
      (∀ p (x y : M), distAlgBary M p x y = distAlgBary M (unitCompl p) y x) ∧
      (∀ p q (x y z : M), distAlgBary M p (distAlgBary M q x y) z =
        distAlgBary M (unitMul p q) x (distAlgBary M (unitSkewRight p q) y z)) := by
  simp only [Variety.models_iff, distAlgVariety, distAlgEquations]
  refine ⟨fun h ↦ ⟨fun p x ↦ ?_, fun p x y ↦ ?_, fun p q x y z ↦ ?_⟩, fun ⟨h1, h2, h3⟩ e he ↦ ?_⟩
  · simpa using satisfiesEquation_iff.mp (h _ (Or.inl (Or.inl ⟨p, rfl⟩))) ![x]
  · simpa using satisfiesEquation_iff.mp (h _ (Or.inl (Or.inr ⟨p, rfl⟩))) ![x, y]
  · simpa using satisfiesEquation_iff.mp (h _ (Or.inr ⟨p, q, rfl⟩)) ![x, y, z]
  · rw [satisfiesEquation_iff]
    rcases he with (⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, q, rfl⟩ <;> intro v
    · simpa using h1 p (v 0)
    · simpa using h2 p (v 0) (v 1)
    · simpa using h3 p q (v 0) (v 1) (v 2)

private def distAlgBarySystem {M : Type u} [distAlgLanguage.Structure M]
    (hM : distAlgVariety.Models M) : BarySystem M :=
  ⟨distAlgBary M, ((distAlgVariety_models_iff M).mp hM).1,
    ((distAlgVariety_models_iff M).mp hM).2.1, ((distAlgVariety_models_iff M).mp hM).2.2⟩
@[instance_reducible] private def distAlgStructureOfOp {M : Type u}
    (b : OpenUnitInterval → M → M → M) : distAlgLanguage.Structure M where
  funMap {n} op v := match op with | .bary p => b p (v 0) (v 1)
  RelMap {_} r _ := Empty.elim r
private lemma distAlgStructure_eq {M : Type u} (str : distAlgLanguage.Structure M) :
    distAlgStructureOfOp (@distAlgBary M str) = str := by
  cases str with | mk f r =>
  dsimp [distAlgStructureOfOp, distAlgBary]; congr
  · funext n op v; cases op with
    | bary p => exact congrArg (f (.bary p)) (funext fun i ↦ by fin_cases i <;> rfl)
  · funext n rel; exact Empty.elim rel
private lemma models_distAlgebra (X : distTypeMonad.{u}.Algebra) :
    @Variety.Models distAlgLanguage distAlgVariety X.A
      (distAlgStructureOfOp (fun p x y ↦ algAct X (distDuple p x y))) := by
  let M := distSemialgebraToSemiModel.obj ((Semialgebra.ofAlgebra distTypeMonad.{u}).obj X)
  rcases (distSemiVariety_models_iff M).mp M.models_variety with ⟨_, _, _, h4, h5, h6⟩
  let str := distAlgStructureOfOp (fun p x y ↦ algAct X (distDuple p x y))
  rw [@distAlgVariety_models_iff X.A str]
  exact ⟨fun p x ↦ (h4 p x).trans (congrArg (fun φ : X.A ⟶ X.A ↦ φ x) X.unit), h5, h6⟩
private noncomputable def distAlgModelToAlgebra :
    Variety.ModelCat.{0, 0, u} distAlgVariety ⥤ distTypeMonad.{u}.Algebra where
  obj A :=
    { A := A, a := ↾(fun d ↦ evalSimplex (distAlgBarySystem A.models_variety) d _root_.id)
      unit := TypeCat.homEquiv.injective <| funext fun x ↦
        evalSimplex_single (distAlgBarySystem A.models_variety) x _root_.id
      assoc := TypeCat.homEquiv.injective <| funext fun (Φ : StdSimplex ℝ (StdSimplex ℝ A)) ↦ by
        change evalSimplex (distAlgBarySystem A.models_variety) Φ.sConvexComb _root_.id =
          evalSimplex (distAlgBarySystem A.models_variety)
            (Φ.map fun d ↦ evalSimplex (distAlgBarySystem A.models_variety) d _root_.id) _root_.id
        rw [evalSimplex_map, Function.id_comp, evalSimplex_sConvexComb] }
  map {A B} f :=
    { f := ↾f.hom
      h := TypeCat.homEquiv.injective <| funext fun (d : StdSimplex ℝ A) ↦ by
        change evalSimplex (distAlgBarySystem B.models_variety) (d.map f.hom) _root_.id =
          f.hom (evalSimplex (distAlgBarySystem A.models_variety) d _root_.id)
        rw [evalSimplex_map, Function.id_comp]
        refine (map_evalSimplex (distAlgBarySystem A.models_variety)
          (distAlgBarySystem B.models_variety) f.hom (fun p x y ↦ ?_) d _root_.id).symm
        have h0 := f.hom.map_fun (.bary p) ![x, y]
        rwa [show (⇑f.hom ∘ ![x, y]) = ![f.hom x, f.hom y] from
          funext fun i ↦ by fin_cases i <;> rfl] at h0 }
private noncomputable def distAlgebraToAlgModel :
    distTypeMonad.{u}.Algebra ⥤ Variety.ModelCat.{0, 0, u} distAlgVariety where
  obj X := @Variety.ModelCat.of distAlgLanguage distAlgVariety X.A
    (distAlgStructureOfOp (fun p x y ↦ algAct X (distDuple p x y))) (models_distAlgebra X)
  map {X Y} g :=
    { hom := @Language.Hom.mk distAlgLanguage X.A Y.A
        (distAlgStructureOfOp (fun p x y ↦ algAct X (distDuple p x y)))
        (distAlgStructureOfOp (fun p x y ↦ algAct Y (distDuple p x y))) g.f
        (by
          let gf : X.A → Y.A := g.f
          have hg : ∀ d : StdSimplex ℝ X.A, algAct Y (d.map gf) = gf (algAct X d) :=
            fun d ↦ congrArg (fun φ : distTypeMonad.obj X.A ⟶ Y.A ↦ φ d) g.h
          intro n op v; cases op with
          | bary p => exact (map_distDuple p (v 0) (v 1) gf ▸ hg (distDuple p (v 0) (v 1))).symm)
        (fun {_} r _ ↦ Empty.elim r) }

/-- Concrete monad presentation of `distTypeMonad` by `distAlgVariety`. -/
theorem distAlgVariety_presentsMonad :
    Variety.PresentsMonad.{0, 0, u} distAlgVariety distTypeMonad.{u} := by
  refine ⟨distAlgModelToAlgebra.{u}, distAlgebraToAlgModel.{u}, ?_, ?_, by rfl⟩
  · have hobj : ∀ A : Variety.ModelCat.{0, 0, u} distAlgVariety,
        distAlgebraToAlgModel.obj (distAlgModelToAlgebra.obj A) = A := fun A ↦ by
      refine modelCat_of_eq A (models_distAlgebra (distAlgModelToAlgebra.obj A)) rfl ?_
      have hb : (fun p x y ↦ evalSimplex (distAlgBarySystem A.models_variety) (distDuple p x y)
          _root_.id) = distAlgBary A := funext fun p ↦ funext fun x ↦ funext fun y ↦
        evalSimplex_duple (distAlgBarySystem A.models_variety) p x y _root_.id
      change distAlgStructureOfOp (fun p x y ↦ evalSimplex (distAlgBarySystem A.models_variety)
        (distDuple p x y) _root_.id) = A.str
      rw [hb]; exact distAlgStructure_eq A.str
    refine CategoryTheory.Functor.ext hobj fun A B f ↦ ?_; ext x
    have eqToHom_hom : ∀ {P Q : Variety.ModelCat.{0, 0, u} distAlgVariety} (h : P = Q) (z : P),
        (eqToHom h).hom z = cast (congrArg Quasivariety.ModelCat.carrier h) z := by
      intro P Q h z; subst h; rfl
    change f.hom x = (eqToHom (hobj B).symm).hom (f.hom ((eqToHom (hobj A)).hom x))
    rw [eqToHom_hom, eqToHom_hom]; rfl
  · have hobj : ∀ X : distTypeMonad.{u}.Algebra,
        distAlgModelToAlgebra.obj (distAlgebraToAlgModel.obj X) = X := fun X ↦ by
      let S := (Semialgebra.ofAlgebra distTypeMonad.{u}).obj X
      have hunit : ∀ x : X.A, semiAct S (.single x) = x :=
        fun x ↦ congrArg (fun φ : X.A ⟶ X.A ↦ φ x) X.unit
      have ha : (distAlgModelToAlgebra.obj (distAlgebraToAlgModel.obj X)).a = X.a :=
        TypeCat.homEquiv.injective <| funext fun (d : StdSimplex ℝ X.A) ↦ by
          let M₀ := distAlgebraToAlgModel.obj X
          change evalSimplex (distAlgBarySystem M₀.models_variety) d _root_.id = semiAct S d
          rw [semialgebra_apply_eq_evalSimplex S d]
          exact ((map_evalSimplex (semialgebraBarySystem S) (distAlgBarySystem M₀.models_variety)
            Subtype.val (fun _ _ _ ↦ rfl) d
            (fun x ↦ ⟨semiAct S (.single x), semiAct_idem S x⟩)).trans
            (congrArg (evalSimplex (distAlgBarySystem M₀.models_variety) d) (funext hunit))).symm
      cases X with | mk A a u asc =>
      dsimp only [distAlgModelToAlgebra, distAlgebraToAlgModel] at ha ⊢; congr 1
    refine CategoryTheory.Functor.ext hobj fun X Y g ↦ Monad.Algebra.Hom.ext <|
      TypeCat.homEquiv.injective <| funext fun x ↦ ?_
    have eqToHom_f : ∀ {P Q : distTypeMonad.{u}.Algebra} (h : P = Q) (z : P.A),
        (eqToHom h).f z = cast (congrArg Monad.Algebra.A h) z := by intro P Q h z; subst h; rfl
    change g.f x = (eqToHom (hobj Y).symm).f (g.f ((eqToHom (hobj X)).f x))
    rw [eqToHom_f, eqToHom_f]; rfl

end ConvexAlgebraPresentation

section SeparatingWitness

/-- Non-degenerate `distTypeMonad`-semialgebra on `ℝ × ℝ` projecting onto the first axis via true
affine barycenters `d ↦ (∑_z d(z) · z.1, 0)`. -/
@[expose] noncomputable def planeProjDistSemialgebra : distTypeMonad.{0}.Semialgebra where
  A := ℝ × ℝ
  a := ↾(fun d : StdSimplex ℝ (ℝ × ℝ) ↦ (d.weights.sum (fun z r ↦ r * z.1), (0 : ℝ)))
  assoc := TypeCat.homEquiv.injective <|
    funext fun (Φ : StdSimplex ℝ (StdSimplex ℝ (ℝ × ℝ))) ↦ Prod.ext
      (by
        change Φ.sConvexComb.weights.sum (fun z r ↦ r * z.1) =
          (Φ.map (fun d : StdSimplex ℝ (ℝ × ℝ) ↦
            (d.weights.sum (fun z r ↦ r * z.1), (0 : ℝ)))).weights.sum (fun z r ↦ r * z.1)
        rw [StdSimplex.weights_sConvexComb, StdSimplex.weights_map,
          Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
          Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
        refine Finset.sum_congr rfl fun d _ ↦ ?_; dsimp
        rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ mul_assoc _ _ _) rfl

/-- Binary barycenter action `(x₁, y₁) +_p (x₂, y₂) = (p x₁ + (1 - p) x₂, 0)` on
`planeProjDistSemialgebra`. -/
theorem planeProjDistSemialgebra_duple (p : OpenUnitInterval) (x₁ y₁ x₂ y₂ : ℝ) :
    planeProjDistSemialgebra.a (distDuple p (x₁, y₁) (x₂, y₂)) =
      (p.1 * x₁ + (1 - p.1) * x₂, 0) := by
  change ((distDuple p (x₁, y₁) (x₂, y₂)).weights.sum (fun z r ↦ r * z.1), (0 : ℝ)) = _
  rw [weights_distDuple, Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]

/-- The image of `planeProjDistSemialgebra.a` is infinite (`ℝ × {0}`). -/
theorem infinite_range_planeProjDistSemialgebra :
    (Set.range planeProjDistSemialgebra.a).Infinite := by
  refine Set.Infinite.mono (s := Set.range fun x : ℝ ↦ (x, (0 : ℝ))) ?_
    (Set.infinite_range_of_injective fun _ _ h ↦ (Prod.mk.inj h).1)
  rintro _ ⟨x, rfl⟩; refine ⟨.single (x, 0), ?_⟩
  change ((StdSimplex.single (R := ℝ) (x, (0 : ℝ))).weights.sum (fun z r ↦ r * z.1), (0 : ℝ)) = _
  simp

/-- `planeProjDistSemialgebra` does not lie in the essential image of
`Semialgebra.ofAlgebra distTypeMonad`, witnessing that `EM_s(𝒟)` strictly extends `EM(𝒟)`. -/
theorem not_mem_essImage_ofAlgebra_planeProjDistSemialgebra :
    ¬ (Semialgebra.ofAlgebra distTypeMonad.{0}).essImage planeProjDistSemialgebra := by
  rintro ⟨X, ⟨e⟩⟩
  let finv : ℝ × ℝ → X.A := e.inv.f; let fhom : X.A → ℝ × ℝ := e.hom.f
  have hfg : ∀ z : ℝ × ℝ, fhom (finv z) = z := fun z ↦
    congrArg (fun φ : planeProjDistSemialgebra ⟶ planeProjDistSemialgebra ↦ φ.f z) e.inv_hom_id
  have hu : ∀ w : X.A, algAct X (.single w) = w :=
    fun w ↦ congrArg (fun φ : X.A ⟶ X.A ↦ φ w) X.unit
  have he : ∀ d : StdSimplex ℝ (ℝ × ℝ),
      algAct X (d.map finv) = finv (semiAct planeProjDistSemialgebra d) :=
    fun d ↦ congrArg (fun φ : distTypeMonad.obj (ℝ × ℝ) ⟶ X.A ↦ φ d) e.inv.h
  have h01 : semiAct planeProjDistSemialgebra (.single (0, 1)) = (0, 0) := by
    change ((StdSimplex.single (R := ℝ) ((0 : ℝ), (1 : ℝ))).weights.sum (fun z r ↦ r * z.1),
      (0 : ℝ)) = (0, 0); simp
  have hid : semiAct planeProjDistSemialgebra (.single (0, 1)) = (0, 1) :=
    (hfg _).symm.trans <| (congrArg fhom (he (.single (0, 1))).symm).trans <|
      (congrArg (fun d ↦ fhom (algAct X d)) (StdSimplex.map_single (0, 1) finv)).trans <|
        (congrArg fhom (hu (finv (0, 1)))).trans (hfg (0, 1))
  exact zero_ne_one (Prod.mk.inj (h01.symm.trans hid)).2

end SeparatingWitness
end Papers.arxiv_2106_13489
