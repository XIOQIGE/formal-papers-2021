module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "The chromatic number of a
   two families of generalized Kneser graphs related to finite generalized quadrangles and
   finite projective 3-spaces", arXiv:2102.06688, https://arxiv.org/abs/2102.06688. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06688.PGDefs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Hyperbolic Quadric `Q⁺(5, F)` and the Characteristic-Free Klein Correspondence

This module defines the hyperbolic quadric `Q⁺(5, F)` over an arbitrary field `F` (of any
characteristic, including characteristic `2`) via the Plücker quadratic form
`x₀ x₅ - x₁ x₄ + x₂ x₃` on `Fin 6 → F`, its points, collinearity relation, planes (3-dimensional
totally singular subspaces), Greek and Latin plane families, chambers `(P, π, τ)`, opposition
graph `qPlusFiveOppGraph`, and plane chamber sets `qPlusFivePlaneStar`.

It then constructs the characteristic-free Klein correspondence between `PG(3, F)` and `Q⁺(5, F)`:
the Plücker bivector map `pluckerVec`, the bijections `kleinLineMap`, `kleinPointToLatin`, and
`kleinPlaneToGreek`, the classification of planes on `Q⁺(5, F)` with intersection-dimension
parity, and the chamber opposition graph isomorphism `kleinChamberGraphIso :
pgOppGraph F (Fin 4 → F) ≃g qPlusFiveOppGraph F` transporting point and plane stars to plane
chamber sets.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_06688

section HyperbolicQuadric

/-- The standard hyperbolic quadratic form `x 0 * x 5 - x 1 * x 4 + x 2 * x 3` on `Fin 6 → F`,
defining `Q⁺(5, F)` in every characteristic. -/
def qPlusFiveForm (F : Type*) [Field F] : QuadraticForm F (Fin 6 → F) :=
  LinearMap.BilinMap.toQuadraticMap
    (((LinearMap.mul F F).compl₁₂ (LinearMap.proj (0 : Fin 6)) (LinearMap.proj 5) -
      (LinearMap.mul F F).compl₁₂ (LinearMap.proj (1 : Fin 6)) (LinearMap.proj 4)) +
     (LinearMap.mul F F).compl₁₂ (LinearMap.proj (2 : Fin 6)) (LinearMap.proj 3))

/-- Definitional unfolding of `qPlusFiveForm`. -/
theorem qPlusFiveForm_def (F : Type*) [Field F] :
    qPlusFiveForm F =
      LinearMap.BilinMap.toQuadraticMap
        (((LinearMap.mul F F).compl₁₂ (LinearMap.proj (0 : Fin 6)) (LinearMap.proj 5) -
          (LinearMap.mul F F).compl₁₂ (LinearMap.proj (1 : Fin 6)) (LinearMap.proj 4)) +
         (LinearMap.mul F F).compl₁₂ (LinearMap.proj (2 : Fin 6)) (LinearMap.proj 3)) := by rfl

/-- Evaluation formula for `qPlusFiveForm`. -/
@[simp] theorem qPlusFiveForm_apply {F : Type*} [Field F] (x : Fin 6 → F) :
    qPlusFiveForm F x = x 0 * x 5 - x 1 * x 4 + x 2 * x 3 := by simp [qPlusFiveForm]

/-- The polar bilinear form associated to `qPlusFiveForm F`. -/
def qPlusFivePolar (F : Type*) [Field F] (x y : Fin 6 → F) : F :=
  QuadraticMap.polar (qPlusFiveForm F) x y

/-- Definitional unfolding of `qPlusFivePolar`. -/
theorem qPlusFivePolar_def (F : Type*) [Field F] :
    qPlusFivePolar F = QuadraticMap.polar (qPlusFiveForm F) := by rfl

section
variable {F : Type*} [Field F]

/-- Explicit coordinate formula for `qPlusFivePolar`. -/
@[simp] theorem qPlusFivePolar_apply (x y : Fin 6 → F) :
    qPlusFivePolar F x y =
      x 0 * y 5 + x 5 * y 0 - x 1 * y 4 - x 4 * y 1 + x 2 * y 3 + x 3 * y 2 := by
  simp only [qPlusFivePolar, QuadraticMap.polar, qPlusFiveForm_apply, Pi.add_apply]; ring

/-- Symmetry of `qPlusFivePolar`. -/
theorem qPlusFivePolar_comm (x y : Fin 6 → F) :
    qPlusFivePolar F x y = qPlusFivePolar F y x := by simp only [qPlusFivePolar_apply]; ring

/-- Addition law for `qPlusFiveForm`. -/
theorem qPlusFiveForm_add (x y : Fin 6 → F) :
    qPlusFiveForm F (x + y) = qPlusFiveForm F x + qPlusFiveForm F y + qPlusFivePolar F x y := by
  simp only [qPlusFiveForm_apply, qPlusFivePolar_apply, Pi.add_apply]; ring

/-- Left additivity of `qPlusFivePolar`. -/
theorem qPlusFivePolar_add_left (x x' y : Fin 6 → F) :
    qPlusFivePolar F (x + x') y = qPlusFivePolar F x y + qPlusFivePolar F x' y := by
  simp only [qPlusFivePolar_apply, Pi.add_apply]; ring

/-- Right additivity of `qPlusFivePolar`. -/
theorem qPlusFivePolar_add_right (x y y' : Fin 6 → F) :
    qPlusFivePolar F x (y + y') = qPlusFivePolar F x y + qPlusFivePolar F x y' := by
  simp only [qPlusFivePolar_apply, Pi.add_apply]; ring

/-- Left scalar linearity of `qPlusFivePolar`. -/
theorem qPlusFivePolar_smul_left (a : F) (x y : Fin 6 → F) :
    qPlusFivePolar F (a • x) y = a * qPlusFivePolar F x y := by
  simp only [qPlusFivePolar_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Right scalar linearity of `qPlusFivePolar`. -/
theorem qPlusFivePolar_smul_right (a : F) (x y : Fin 6 → F) :
    qPlusFivePolar F x (a • y) = a * qPlusFivePolar F x y := by
  simp only [qPlusFivePolar_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Non-degeneracy of `qPlusFivePolar` in every characteristic (including characteristic `2`). -/
theorem qPlusFivePolar_nondegenerate (x : Fin 6 → F)
    (hx : ∀ y : Fin 6 → F, qPlusFivePolar F x y = 0) : x = 0 := by
  ext i
  fin_cases i
  · simpa [qPlusFivePolar_apply] using hx (Pi.single 5 1)
  · exact neg_eq_zero.mp (by simpa [qPlusFivePolar_apply] using hx (Pi.single 4 1))
  · simpa [qPlusFivePolar_apply] using hx (Pi.single 3 1)
  · simpa [qPlusFivePolar_apply] using hx (Pi.single 2 1)
  · exact neg_eq_zero.mp (by simpa [qPlusFivePolar_apply] using hx (Pi.single 1 1))
  · simpa [qPlusFivePolar_apply] using hx (Pi.single 0 1)

/-- A subspace `U ≤ (Fin 6 → F)` is totally singular for `Q⁺(5, F)` if `qPlusFiveForm F` vanishes
on every vector of `U`. -/
def IsTotallySingularQPlusFive (U : Submodule F (Fin 6 → F)) : Prop :=
  ∀ x ∈ U, qPlusFiveForm F x = 0

/-- Definitional unfolding of `IsTotallySingularQPlusFive`. -/
theorem isTotallySingularQPlusFive_def (U : Submodule F (Fin 6 → F)) :
    IsTotallySingularQPlusFive U = ∀ x ∈ U, qPlusFiveForm F x = 0 := by rfl

/-- Membership characterization of `IsTotallySingularQPlusFive`. -/
@[simp] theorem isTotallySingularQPlusFive_iff (U : Submodule F (Fin 6 → F)) :
    IsTotallySingularQPlusFive U ↔ ∀ x ∈ U, qPlusFiveForm F x = 0 := by rfl

/-- Antitonicity of total singularity under subspace inclusion. -/
theorem IsTotallySingularQPlusFive.mono {U V : Submodule F (Fin 6 → F)}
    (hV : IsTotallySingularQPlusFive V) (hUV : U ≤ V) : IsTotallySingularQPlusFive U :=
  fun x hx ↦ hV x (hUV hx)

/-- Any two vectors in a totally singular subspace are polar-orthogonal. -/
theorem IsTotallySingularQPlusFive.polar_eq_zero {U : Submodule F (Fin 6 → F)}
    (hU : IsTotallySingularQPlusFive U) {x y : Fin 6 → F} (hx : x ∈ U) (hy : y ∈ U) :
    qPlusFivePolar F x y = 0 := by
  have hxy := hU (x + y) (U.add_mem hx hy)
  rw [qPlusFiveForm_add, hU x hx, hU y hy, zero_add, zero_add] at hxy; exact hxy

/-- The supremum of two subspaces is totally singular iff each is totally singular and they are
mutually polar-orthogonal. -/
theorem isTotallySingularQPlusFive_sup_iff {U V : Submodule F (Fin 6 → F)} :
    IsTotallySingularQPlusFive (U ⊔ V) ↔
      IsTotallySingularQPlusFive U ∧ IsTotallySingularQPlusFive V ∧
        ∀ x ∈ U, ∀ y ∈ V, qPlusFivePolar F x y = 0 :=
  ⟨fun h ↦ ⟨h.mono le_sup_left, h.mono le_sup_right, fun _ hx _ hy ↦
      h.polar_eq_zero (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)⟩,
   fun ⟨hU, hV, hpol⟩ _ hz ↦ by
      rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
      rw [qPlusFiveForm_add, hU x hx, hV y hy, hpol x hx y hy, add_zero, add_zero]⟩

/-- A span of mutually polar-orthogonal singular vectors is totally singular. -/
theorem isTotallySingularQPlusFive_span {S : Set (Fin 6 → F)}
    (hsing : ∀ x ∈ S, qPlusFiveForm F x = 0)
    (hpol : ∀ x ∈ S, ∀ y ∈ S, qPlusFivePolar F x y = 0) :
    IsTotallySingularQPlusFive (Submodule.span F S) := by
  have hpol_span : ∀ x ∈ Submodule.span F S, ∀ y ∈ Submodule.span F S,
      qPlusFivePolar F x y = 0 := fun x hx ↦
    Submodule.span_induction (fun s hs y hy ↦ Submodule.span_induction (fun t ht ↦ hpol s hs t ht)
        (by simp [qPlusFivePolar_apply])
        (fun _ _ _ _ ha hb ↦ by rw [qPlusFivePolar_add_right, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [qPlusFivePolar_smul_right, ha, mul_zero]) hy)
      (fun _ _ ↦ by simp [qPlusFivePolar_apply])
      (fun _ _ _ _ ha hb y hy ↦ by rw [qPlusFivePolar_add_left, ha y hy, hb y hy, add_zero])
      (fun _ _ _ ha y hy ↦ by rw [qPlusFivePolar_smul_left, ha y hy, mul_zero]) hx
  intro x hx
  exact Submodule.span_induction (fun s hs ↦ hsing s hs) (by simp [qPlusFiveForm_apply])
    (fun a b ha hb hQa hQb ↦ by
      rw [qPlusFiveForm_add, hQa, hQb, hpol_span a ha b hb, add_zero, add_zero])
    (fun _ _ _ hQa ↦ by rw [QuadraticMap.map_smul, hQa, smul_zero]) hx
end

/-- A point of `Q⁺(5, F)`: a 1-dimensional totally singular subspace of `Fin 6 → F`. -/
abbrev QPlusFivePoint (F : Type*) [Field F] :=
  {P : Submodule F (Fin 6 → F) // Module.finrank F P = 1 ∧ IsTotallySingularQPlusFive P}

section
variable {F : Type*} [Field F]

/-- Two points of `Q⁺(5, F)` are collinear on `Q⁺(5, F)` when their join is totally singular. -/
def QPlusFiveCollinear (P₁ P₂ : QPlusFivePoint F) : Prop :=
  IsTotallySingularQPlusFive (P₁.1 ⊔ P₂.1)

/-- Definitional unfolding of `QPlusFiveCollinear`. -/
theorem qPlusFiveCollinear_def (P₁ P₂ : QPlusFivePoint F) :
    QPlusFiveCollinear P₁ P₂ = IsTotallySingularQPlusFive (P₁.1 ⊔ P₂.1) := by rfl

/-- Characterization of collinearity on `Q⁺(5, F)` by polar orthogonality. -/
theorem qPlusFiveCollinear_iff_polar (P₁ P₂ : QPlusFivePoint F) :
    QPlusFiveCollinear P₁ P₂ ↔ ∀ x ∈ P₁.1, ∀ y ∈ P₂.1, qPlusFivePolar F x y = 0 := by
  rw [QPlusFiveCollinear, isTotallySingularQPlusFive_sup_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨P₁.2.2, P₂.2.2, h⟩⟩

/-- Symmetry of collinearity on `Q⁺(5, F)`. -/
theorem qPlusFiveCollinear_symm {P₁ P₂ : QPlusFivePoint F} :
    QPlusFiveCollinear P₁ P₂ ↔ QPlusFiveCollinear P₂ P₁ := by
  rw [QPlusFiveCollinear, QPlusFiveCollinear, sup_comm]

/-- Reflexivity of collinearity on `Q⁺(5, F)`. -/
theorem qPlusFiveCollinear_refl (P : QPlusFivePoint F) : QPlusFiveCollinear P P := by
  rw [QPlusFiveCollinear, sup_idem]; exact P.2.2
end

/-- A plane (maximal totally singular generator) of `Q⁺(5, F)`. -/
abbrev QPlusFivePlane (F : Type*) [Field F] :=
  {W : Submodule F (Fin 6 → F) // Module.finrank F W = 3 ∧ IsTotallySingularQPlusFive W}

/-- The canonical base Greek plane `span {e₀, e₁, e₃}` of `Q⁺(5, F)`. -/
def baseGreekPlane (F : Type*) [Field F] : Submodule F (Fin 6 → F) :=
  Submodule.span F ({Pi.single (0 : Fin 6) (1 : F), Pi.single 1 1, Pi.single 3 1} : Set (Fin 6 → F))

/-- Definitional unfolding of `baseGreekPlane`. -/
theorem baseGreekPlane_def (F : Type*) [Field F] :
    baseGreekPlane F =
      Submodule.span F ({Pi.single (0 : Fin 6) (1 : F), Pi.single 1 1, Pi.single 3 1} :
        Set (Fin 6 → F)) := by rfl

/-- The canonical base Latin plane `span {e₀, e₁, e₂}` of `Q⁺(5, F)`. -/
def baseLatinPlane (F : Type*) [Field F] : Submodule F (Fin 6 → F) :=
  Submodule.span F ({Pi.single (0 : Fin 6) (1 : F), Pi.single 1 1, Pi.single 2 1} : Set (Fin 6 → F))

/-- Definitional unfolding of `baseLatinPlane`. -/
theorem baseLatinPlane_def (F : Type*) [Field F] :
    baseLatinPlane F =
      Submodule.span F ({Pi.single (0 : Fin 6) (1 : F), Pi.single 1 1, Pi.single 2 1} :
        Set (Fin 6 → F)) := by rfl

section
variable {F : Type*} [Field F]

/-- A plane of `Q⁺(5, F)` is Greek if it intersects `baseGreekPlane F` in odd dimension. -/
def IsGreekPlane (W : QPlusFivePlane F) : Prop :=
  Module.finrank F ↥(W.1 ⊓ baseGreekPlane F) % 2 = 1

/-- Definitional unfolding of `IsGreekPlane`. -/
theorem isGreekPlane_def (W : QPlusFivePlane F) :
    IsGreekPlane W = (Module.finrank F ↥(W.1 ⊓ baseGreekPlane F) % 2 = 1) := by rfl

/-- Characterization of `IsGreekPlane`. -/
@[simp] theorem isGreekPlane_iff (W : QPlusFivePlane F) :
    IsGreekPlane W ↔ Module.finrank F ↥(W.1 ⊓ baseGreekPlane F) % 2 = 1 := by rfl

/-- A plane of `Q⁺(5, F)` is Latin if it intersects `baseLatinPlane F` in odd dimension. -/
def IsLatinPlane (W : QPlusFivePlane F) : Prop :=
  Module.finrank F ↥(W.1 ⊓ baseLatinPlane F) % 2 = 1

/-- Definitional unfolding of `IsLatinPlane`. -/
theorem isLatinPlane_def (W : QPlusFivePlane F) :
    IsLatinPlane W = (Module.finrank F ↥(W.1 ⊓ baseLatinPlane F) % 2 = 1) := by rfl

/-- Characterization of `IsLatinPlane`. -/
@[simp] theorem isLatinPlane_iff (W : QPlusFivePlane F) :
    IsLatinPlane W ↔ Module.finrank F ↥(W.1 ⊓ baseLatinPlane F) % 2 = 1 := by rfl
end

/-- A chamber of `Q⁺(5, F)`: a triple `(point, greek, latin)` with `point ≤ greek` and
`point ≤ latin`. -/
@[ext]
structure QPlusFiveChamber (F : Type*) [Field F] where
  /-- The point of the chamber on `Q⁺(5, F)`. -/
  point : QPlusFivePoint F
  /-- The Greek plane of the chamber. -/
  greek : QPlusFivePlane F
  /-- The Latin plane of the chamber. -/
  latin : QPlusFivePlane F
  /-- Witness that `greek` belongs to the Greek family. -/
  isGreek : IsGreekPlane greek
  /-- Witness that `latin` belongs to the Latin family. -/
  isLatin : IsLatinPlane latin
  /-- Incidence `point ≤ greek`. -/
  point_le_greek : point.1 ≤ greek.1
  /-- Incidence `point ≤ latin`. -/
  point_le_latin : point.1 ≤ latin.1

/-- The opposition graph on chambers of `Q⁺(5, F)`: two chambers `(P₁, π₁, τ₁)` and `(P₂, π₂, τ₂)`
are opposite iff `P₁` and `P₂` are non-collinear and `π₁ ∩ τ₂ = π₂ ∩ τ₁ = ⊥`. -/
def qPlusFiveOppGraph (F : Type*) [Field F] : SimpleGraph (QPlusFiveChamber F) where
  Adj c₁ c₂ :=
    ¬ QPlusFiveCollinear c₁.point c₂.point ∧
      Disjoint c₁.greek.1 c₂.latin.1 ∧ Disjoint c₂.greek.1 c₁.latin.1
  symm := ⟨fun _ _ h ↦ ⟨fun hcol ↦ h.1 (qPlusFiveCollinear_symm.mp hcol), h.2.2, h.2.1⟩⟩
  loopless := ⟨fun c h ↦ h.1 (qPlusFiveCollinear_refl c.point)⟩

/-- Definitional unfolding of the adjacency relation of `qPlusFiveOppGraph`. -/
theorem qPlusFiveOppGraph_def (F : Type*) [Field F] :
    (qPlusFiveOppGraph F).Adj = fun c₁ c₂ ↦
      ¬ QPlusFiveCollinear c₁.point c₂.point ∧
        Disjoint c₁.greek.1 c₂.latin.1 ∧ Disjoint c₂.greek.1 c₁.latin.1 := by rfl

variable {F : Type*} [Field F]

/-- Adjacency characterization for `qPlusFiveOppGraph`. -/
@[simp] theorem qPlusFiveOppGraph_adj (c₁ c₂ : QPlusFiveChamber F) :
    (qPlusFiveOppGraph F).Adj c₁ c₂ ↔
      ¬ QPlusFiveCollinear c₁.point c₂.point ∧
        Disjoint c₁.greek.1 c₂.latin.1 ∧ Disjoint c₂.greek.1 c₁.latin.1 := by rfl

/-- The set of all chambers of `Q⁺(5, F)` whose point lies in a given plane `W`. -/
def qPlusFivePlaneStar (W : QPlusFivePlane F) : Set (QPlusFiveChamber F) :=
  {c | c.point.1 ≤ W.1}

/-- Definitional unfolding of `qPlusFivePlaneStar`. -/
theorem qPlusFivePlaneStar_def (W : QPlusFivePlane F) :
    qPlusFivePlaneStar W = {c : QPlusFiveChamber F | c.point.1 ≤ W.1} := by rfl

/-- Membership characterization for `qPlusFivePlaneStar`. -/
@[simp] theorem mem_qPlusFivePlaneStar (W : QPlusFivePlane F) (c : QPlusFiveChamber F) :
    c ∈ qPlusFivePlaneStar W ↔ c.point.1 ≤ W.1 := by rfl

/-- Every plane chamber set `qPlusFivePlaneStar W` is an independent set in
`qPlusFiveOppGraph F`. -/
theorem isIndepSet_qPlusFivePlaneStar (W : QPlusFivePlane F) :
    (qPlusFiveOppGraph F).IsIndepSet (qPlusFivePlaneStar W) :=
  fun _ hc₁ _ hc₂ _ hadj ↦ hadj.1 (W.2.2.mono (sup_le hc₁ hc₂))

end HyperbolicQuadric

section PluckerAndLines

variable {F : Type*} [Field F]

/-- The Plücker bivector of `u, v : Fin 4 → F`, ordered `(p₀₁, p₀₂, p₀₃, p₁₂, p₁₃, p₂₃)`. -/
def pluckerVec (u v : Fin 4 → F) : Fin 6 → F :=
  ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0,
    u 1 * v 2 - u 2 * v 1, u 1 * v 3 - u 3 * v 1, u 2 * v 3 - u 3 * v 2]

/-- Definitional unfolding of `pluckerVec`. -/
theorem pluckerVec_def (u v : Fin 4 → F) :
    pluckerVec u v =
      ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0,
        u 1 * v 2 - u 2 * v 1, u 1 * v 3 - u 3 * v 1, u 2 * v 3 - u 3 * v 2] := by rfl

/-- Coordinate `0` of `pluckerVec`. -/
@[simp] theorem pluckerVec_zero (u v : Fin 4 → F) :
    pluckerVec u v 0 = u 0 * v 1 - u 1 * v 0 := by rfl
/-- Coordinate `1` of `pluckerVec`. -/
@[simp] theorem pluckerVec_one (u v : Fin 4 → F) :
    pluckerVec u v 1 = u 0 * v 2 - u 2 * v 0 := by rfl
/-- Coordinate `2` of `pluckerVec`. -/
@[simp] theorem pluckerVec_two (u v : Fin 4 → F) :
    pluckerVec u v 2 = u 0 * v 3 - u 3 * v 0 := by rfl
/-- Coordinate `3` of `pluckerVec`. -/
@[simp] theorem pluckerVec_three (u v : Fin 4 → F) :
    pluckerVec u v 3 = u 1 * v 2 - u 2 * v 1 := by rfl
/-- Coordinate `4` of `pluckerVec`. -/
@[simp] theorem pluckerVec_four (u v : Fin 4 → F) :
    pluckerVec u v 4 = u 1 * v 3 - u 3 * v 1 := by rfl
/-- Coordinate `5` of `pluckerVec`. -/
@[simp] theorem pluckerVec_five (u v : Fin 4 → F) :
    pluckerVec u v 5 = u 2 * v 3 - u 3 * v 2 := by rfl

/-- Antisymmetry of `pluckerVec`. -/
theorem pluckerVec_antisymm (u v : Fin 4 → F) : pluckerVec v u = -pluckerVec u v := by
  ext i; fin_cases i <;> simp [pluckerVec] <;> ring

/-- Alternating property of `pluckerVec`. -/
@[simp] theorem pluckerVec_self (u : Fin 4 → F) : pluckerVec u u = 0 := by
  ext i; fin_cases i <;> simp [pluckerVec] <;> ring

/-- Left additivity of `pluckerVec`. -/
theorem pluckerVec_add_left (u₁ u₂ v : Fin 4 → F) :
    pluckerVec (u₁ + u₂) v = pluckerVec u₁ v + pluckerVec u₂ v := by
  ext i; fin_cases i <;> simp [pluckerVec] <;> ring

/-- Right additivity of `pluckerVec`. -/
theorem pluckerVec_add_right (u v₁ v₂ : Fin 4 → F) :
    pluckerVec u (v₁ + v₂) = pluckerVec u v₁ + pluckerVec u v₂ := by
  ext i; fin_cases i <;> simp [pluckerVec] <;> ring

/-- Left scalar linearity of `pluckerVec`. -/
theorem pluckerVec_smul_left (a : F) (u v : Fin 4 → F) :
    pluckerVec (a • u) v = a • pluckerVec u v := by
  ext i; fin_cases i <;> simp [pluckerVec] <;> ring

/-- Right scalar linearity of `pluckerVec`. -/
theorem pluckerVec_smul_right (a : F) (u v : Fin 4 → F) :
    pluckerVec u (a • v) = a • pluckerVec u v := by
  ext i; fin_cases i <;> simp [pluckerVec] <;> ring

/-- Change-of-basis transformation law for `pluckerVec`. -/
theorem pluckerVec_linear_comb (a b c d : F) (u v : Fin 4 → F) :
    pluckerVec (a • u + b • v) (c • u + d • v) = (a * d - b * c) • pluckerVec u v := by
  ext i; fin_cases i <;> simp [pluckerVec] <;> ring

/-- The Plücker quadratic identity: every Plücker bivector lies on `Q⁺(5, F)`. -/
theorem qPlusFiveForm_pluckerVec (u v : Fin 4 → F) :
    qPlusFiveForm F (pluckerVec u v) = 0 := by
  simp only [qPlusFiveForm_apply, pluckerVec_zero, pluckerVec_one, pluckerVec_two,
    pluckerVec_three, pluckerVec_four, pluckerVec_five]; ring

/-- The polar bilinear form on two Plücker bivectors equals the `4 × 4` determinant. -/
theorem qPlusFivePolar_pluckerVec (u₁ v₁ u₂ v₂ : Fin 4 → F) :
    qPlusFivePolar F (pluckerVec u₁ v₁) (pluckerVec u₂ v₂) =
      Matrix.det (Matrix.of ![u₁, v₁, u₂, v₂]) := by
  rw [Matrix.det_fin_four]
  simp only [qPlusFivePolar_apply, pluckerVec_zero, pluckerVec_one, pluckerVec_two,
    pluckerVec_three, pluckerVec_four, pluckerVec_five, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons]; ring

private theorem linearIndependent_rows_iff_det_ne_zero (f : Fin 4 → Fin 4 → F) :
    LinearIndependent F f ↔ (Matrix.of f).det ≠ 0 := by
  refine ⟨fun hli hdet ↦ ?_, Matrix.linearIndependent_rows_of_det_ne_zero⟩
  obtain ⟨v, hv0, hvm⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hsum : ∑ i : Fin 4, v i • f i = 0 := by
    ext j; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, smul_eq_mul] using congr_fun hvm j
  exact hv0 (funext (Fintype.linearIndependent_iff.mp hli v hsum))

private theorem det_fin4_zero_of_row_eq {u₀ u₁ u₂ u₃ : Fin 4 → F} {i j : Fin 4}
    (hij : i ≠ j) (h : (![u₀, u₁, u₂, u₃] : Fin 4 → Fin 4 → F) i = ![u₀, u₁, u₂, u₃] j) :
    Matrix.det (Matrix.of ![u₀, u₁, u₂, u₃]) = 0 :=
  Matrix.det_zero_of_row_eq (M := Matrix.of ![u₀, u₁, u₂, u₃]) hij (by ext k; exact congr_fun h k)

/-- `pluckerVec u v` is nonzero iff `u` and `v` are linearly independent. -/
theorem pluckerVec_ne_zero_iff (u v : Fin 4 → F) :
    pluckerVec u v ≠ 0 ↔ LinearIndependent F ![u, v] := by
  constructor
  · intro hne; rw [Fintype.linearIndependent_iff]; intro g hsum i; rw [Fin.sum_univ_two] at hsum
    have ha : g 0 = 0 := by
      have h1 : pluckerVec (g 0 • u + g 1 • v) v = 0 := by
        rw [show g 0 • u + g 1 • v = 0 from hsum]; ext k; fin_cases k <;> simp [pluckerVec]
      rw [pluckerVec_add_left, pluckerVec_smul_left, pluckerVec_smul_left, pluckerVec_self,
        smul_zero, add_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_right hne
    have hb : g 1 = 0 := by
      have h1 : pluckerVec u (g 0 • u + g 1 • v) = 0 := by
        rw [show g 0 • u + g 1 • v = 0 from hsum]; ext k; fin_cases k <;> simp [pluckerVec]
      rw [pluckerVec_add_right, pluckerVec_smul_right, pluckerVec_smul_right, pluckerVec_self,
        smul_zero, zero_add] at h1
      exact (smul_eq_zero.mp h1).resolve_right hne
    fin_cases i <;> [exact ha; exact hb]
  · intro hli hzero
    have hu0 : u ≠ 0 := fun h ↦ hli.ne_zero 0 (by simpa using h)
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, u i ≠ 0 := by
      by_contra hall; push Not at hall; exact hu0 (funext hall)
    have hz0 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa using congr_fun hzero 0
    have hz1 : u 0 * v 2 - u 2 * v 0 = 0 := by simpa using congr_fun hzero 1
    have hz2 : u 0 * v 3 - u 3 * v 0 = 0 := by simpa using congr_fun hzero 2
    have hz3 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa using congr_fun hzero 3
    have hz4 : u 1 * v 3 - u 3 * v 1 = 0 := by simpa using congr_fun hzero 4
    have hz5 : u 2 * v 3 - u 3 * v 2 = 0 := by simpa using congr_fun hzero 5
    have hminor : ∀ j : Fin 4, u i * v j - u j * v i = 0 := fun j ↦ by
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => ring
      | 0, 1 => exact hz0 | 0, 2 => exact hz1 | 0, 3 => exact hz2
      | 1, 2 => exact hz3 | 1, 3 => exact hz4 | 2, 3 => exact hz5
      | 1, 0 => linear_combination -hz0 | 2, 0 => linear_combination -hz1
      | 3, 0 => linear_combination -hz2 | 2, 1 => linear_combination -hz3
      | 3, 1 => linear_combination -hz4 | 3, 2 => linear_combination -hz5
    set c := (u i)⁻¹ * v i
    have hv : v = c • u := by
      ext j; simp only [c, Pi.smul_apply, smul_eq_mul]
      calc v j = (u i)⁻¹ * (u i * v j) := by rw [inv_mul_cancel_left₀ hi]
        _ = (u i)⁻¹ * (u j * v i) := by rw [sub_eq_zero.mp (hminor j)]
        _ = (u i)⁻¹ * v i * u j := by ring
    have hsum : ∑ k : Fin 2, ![c, (-1 : F)] k • ![u, v] k = 0 := by
      rw [Fin.sum_univ_two]; ext j
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hv]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h1 := Fintype.linearIndependent_iff.mp hli ![c, -1] hsum 1
    simp at h1

private theorem exists_basis_pair_of_finrank_two {l : Submodule F (Fin 4 → F)}
    (hl : Module.finrank F l = 2) :
    ∃ u v : Fin 4 → F, u ∈ l ∧ v ∈ l ∧ LinearIndependent F ![u, v] ∧
      l = Submodule.span F {u, v} := by
  let b := Module.finBasisOfFinrankEq F l hl
  have hfun : (⇑l.subtype ∘ ⇑b) = ![((b 0 : l) : Fin 4 → F), (b 1 : Fin 4 → F)] := by
    ext i; fin_cases i <;> rfl
  refine ⟨(b 0 : Fin 4 → F), (b 1 : Fin 4 → F), (b 0).2, (b 1).2,
    hfun ▸ b.linearIndependent.map' l.subtype (Submodule.ker_subtype l), ?_⟩
  have hmap : Submodule.map l.subtype (Submodule.span F (Set.range b)) = l := by
    rw [b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact hmap.symm.trans (by
    rw [Submodule.map_span, ← Set.range_comp, hfun]; congr 1; ext x; simp; tauto)

private theorem exists_basis_triple_of_finrank_three {π : Submodule F (Fin 4 → F)}
    (hπ : Module.finrank F π = 3) :
    ∃ u v w : Fin 4 → F, u ∈ π ∧ v ∈ π ∧ w ∈ π ∧ LinearIndependent F ![u, v, w] ∧
      π = Submodule.span F {u, v, w} := by
  let b := Module.finBasisOfFinrankEq F π hπ
  have hfun : (⇑π.subtype ∘ ⇑b) =
      ![((b 0 : π) : Fin 4 → F), (b 1 : Fin 4 → F), (b 2 : Fin 4 → F)] := by
    ext i; fin_cases i <;> rfl
  refine ⟨(b 0 : Fin 4 → F), (b 1 : Fin 4 → F), (b 2 : Fin 4 → F),
    (b 0).2, (b 1).2, (b 2).2,
    hfun ▸ b.linearIndependent.map' π.subtype (Submodule.ker_subtype π), ?_⟩
  have hmap : Submodule.map π.subtype (Submodule.span F (Set.range b)) = π := by
    rw [b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact hmap.symm.trans (by
    rw [Submodule.map_span, ← Set.range_comp, hfun]; congr 1; ext x; simp; tauto)

private theorem finrank_span_pair {α : Type*} [AddCommGroup α] [Module F α]
    {u v : α} (hli : LinearIndependent F ![u, v]) :
    Module.finrank F (Submodule.span F ({u, v} : Set α)) = 2 := by
  have hr : Set.range ![u, v] = {u, v} := by ext x; simp; tauto
  rw [← hr, finrank_span_eq_card hli]; simp

private theorem finrank_span_triple {α : Type*} [AddCommGroup α] [Module F α]
    {u v w : α} (hli : LinearIndependent F ![u, v, w]) :
    Module.finrank F (Submodule.span F ({u, v, w} : Set α)) = 3 := by
  have hr : Set.range ![u, v, w] = {u, v, w} := by ext x; simp; tauto
  rw [← hr, finrank_span_eq_card hli]; simp

private theorem finrank_sup_span_singleton_of_not_mem {U : Submodule F (Fin 4 → F)}
    {x : Fin 4 → F} (hx : x ∉ U) :
    Module.finrank F ↥(U ⊔ F ∙ x) = Module.finrank F U + 1 := by
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ Submodule.zero_mem U)
  have hdisj : Disjoint U (F ∙ x) :=
    Submodule.disjoint_of_finrank_eq_one_of_not_le (finrank_span_singleton hx0)
      (fun hle ↦ hx (hle (Submodule.mem_span_singleton_self x)))
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U (F ∙ x)
  rw [finrank_span_singleton hx0, hdisj.eq_bot, finrank_bot, add_zero] at hgrass; exact hgrass

private theorem exists_det_ne_zero_of_finrank_three {u v w : Fin 4 → F}
    (hdim : Module.finrank F (Submodule.span F ({u, v, w} : Set (Fin 4 → F))) = 3) :
    ∃ z : Fin 4 → F, Matrix.det (Matrix.of ![u, v, w, z]) ≠ 0 := by
  have hlt : Submodule.span F ({u, v, w} : Set (Fin 4 → F)) < ⊤ :=
    lt_of_le_of_ne le_top fun h ↦ by rw [h, finrank_top, Module.finrank_fin_fun] at hdim; omega
  obtain ⟨z, _, hz⟩ := IsConcreteLE.exists_of_lt hlt
  have htop : Submodule.span F ({u, v, w} : Set (Fin 4 → F)) ⊔ F ∙ z = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_sup_span_singleton_of_not_mem hz, hdim, Module.finrank_fin_fun])
  have hle : (⊤ : Submodule F (Fin 4 → F)) ≤ Submodule.span F (Set.range ![u, v, w, z]) := by
    rw [← htop]
    refine sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)
    · rintro x (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
    · rintro x rfl; exact ⟨3, rfl⟩
  exact ⟨z, (linearIndependent_rows_iff_det_ne_zero ![u, v, w, z]).mp
    (linearIndependent_of_top_le_span_of_card_eq_finrank hle (by simp))⟩

private theorem exists_det_ne_zero_of_not_mem_span_pair {u v w : Fin 4 → F}
    (hli : LinearIndependent F ![u, v]) (hw : w ∉ Submodule.span F {u, v}) :
    ∃ y : Fin 4 → F, Matrix.det (Matrix.of ![u, v, w, y]) ≠ 0 := by
  have heq : Submodule.span F ({u, v, w} : Set (Fin 4 → F)) =
      Submodule.span F ({u, v} : Set (Fin 4 → F)) ⊔ F ∙ w := by
    rw [← Submodule.span_union]; congr 1; ext x; simp; tauto
  exact exists_det_ne_zero_of_finrank_three
    (by rw [heq, finrank_sup_span_singleton_of_not_mem hw, finrank_span_pair hli])

private theorem det_eq_zero_of_mem_span_pair {u v w : Fin 4 → F}
    (hw : w ∈ Submodule.span F {u, v}) (y : Fin 4 → F) :
    Matrix.det (Matrix.of ![u, v, w, y]) = 0 := by
  rw [← qPlusFivePolar_pluckerVec]
  refine Submodule.span_induction (fun s hs ↦ ?_) ?_
    (fun a b _ _ ha hb ↦ by rw [pluckerVec_add_left, qPlusFivePolar_add_right, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [pluckerVec_smul_left, qPlusFivePolar_smul_right, ha, mul_zero]) hw
  · rcases hs with rfl | rfl <;> rw [qPlusFivePolar_pluckerVec]
    · exact det_fin4_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
    · exact det_fin4_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl
  · rw [qPlusFivePolar_pluckerVec]; exact Matrix.det_eq_zero_of_row_eq_zero (i := 2) (fun _ ↦ rfl)

/-- The subspace of `Fin 6 → F` spanned by all Plücker bivectors `pluckerVec u v` with `u, v ∈ U`.
For a line `l` (`dim = 2`) this is the Klein point of `l`; for a plane `π` (`dim = 3`) this is the
Greek plane associated to `π`. -/
def kleinSpan (U : Submodule F (Fin 4 → F)) : Submodule F (Fin 6 → F) :=
  Submodule.span F {w | ∃ u ∈ U, ∃ v ∈ U, w = pluckerVec u v}

/-- Definitional unfolding of `kleinSpan`. -/
theorem kleinSpan_def (U : Submodule F (Fin 4 → F)) :
    kleinSpan U = Submodule.span F {w | ∃ u ∈ U, ∃ v ∈ U, w = pluckerVec u v} := by rfl

/-- Monotonicity of `kleinSpan`. -/
theorem kleinSpan_mono {U V : Submodule F (Fin 4 → F)} (hUV : U ≤ V) :
    kleinSpan U ≤ kleinSpan V :=
  Submodule.span_mono fun _ ⟨u, hu, v, hv, hw⟩ ↦ ⟨u, hUV hu, v, hUV hv, hw⟩

private theorem kleinSpan_span_le {S : Set (Fin 4 → F)} {T : Submodule F (Fin 6 → F)}
    (h : ∀ x ∈ S, ∀ y ∈ S, pluckerVec x y ∈ T) : kleinSpan (Submodule.span F S) ≤ T := by
  rw [kleinSpan, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  refine Submodule.span_induction (fun s hs ↦ ?_) ?_
    (fun _ _ _ _ ha hb ↦ by rw [pluckerVec_add_left]; exact T.add_mem ha hb)
    (fun r _ _ ha ↦ by rw [pluckerVec_smul_left]; exact T.smul_mem r ha) hx
  · refine Submodule.span_induction (fun t ht ↦ h s hs t ht) ?_
      (fun _ _ _ _ ha hb ↦ by rw [pluckerVec_add_right]; exact T.add_mem ha hb)
      (fun r _ _ ha ↦ by rw [pluckerVec_smul_right]; exact T.smul_mem r ha) hy
    rw [show pluckerVec s 0 = 0 by ext i; fin_cases i <;> simp [pluckerVec]]; exact T.zero_mem
  · rw [show pluckerVec 0 y = 0 by ext i; fin_cases i <;> simp [pluckerVec]]; exact T.zero_mem

/-- For a 2-dimensional subspace `l = span {u, v}`, `kleinSpan l = F ∙ pluckerVec u v`. -/
theorem kleinSpan_eq_span_singleton {u v : Fin 4 → F} :
    kleinSpan (Submodule.span F {u, v}) = F ∙ pluckerVec u v := by
  let T := F ∙ pluckerVec u v
  change kleinSpan _ = T
  refine le_antisymm (kleinSpan_span_le fun s hs t ht ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.subset_span ⟨u, Submodule.subset_span (by simp),
        v, Submodule.subset_span (by simp), rfl⟩))
  have huv : pluckerVec u v ∈ T := Submodule.mem_span_singleton_self _
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · rw [pluckerVec_self]; exact T.zero_mem
  · exact huv
  · rw [pluckerVec_antisymm]; exact T.neg_mem huv
  · rw [pluckerVec_self]; exact T.zero_mem

/-- Every 2-dimensional subspace `l` maps under `kleinSpan` to a 1-dimensional totally singular
subspace on `Q⁺(5, F)`. -/
theorem kleinSpan_line_props {l : Submodule F (Fin 4 → F)} (hl : Module.finrank F l = 2) :
    Module.finrank F (kleinSpan l) = 1 ∧ IsTotallySingularQPlusFive (kleinSpan l) := by
  obtain ⟨u, v, _, _, hli, rfl⟩ := exists_basis_pair_of_finrank_two hl
  rw [kleinSpan_eq_span_singleton]
  refine ⟨finrank_span_singleton ((pluckerVec_ne_zero_iff u v).mpr hli), fun x hx ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  rw [QuadraticMap.map_smul, qPlusFiveForm_pluckerVec, smul_zero]

private theorem pluckerVec_vec_eq_smul {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c : F} {x : Fin 6 → F}
    (h0 : a₀ * b₁ - a₁ * b₀ = c * x 0) (h1 : a₀ * b₂ - a₂ * b₀ = c * x 1)
    (h2 : a₀ * b₃ - a₃ * b₀ = c * x 2) (h3 : a₁ * b₂ - a₂ * b₁ = c * x 3)
    (h4 : a₁ * b₃ - a₃ * b₁ = c * x 4) (h5 : a₂ * b₃ - a₃ * b₂ = c * x 5) :
    pluckerVec ![a₀, a₁, a₂, a₃] ![b₀, b₁, b₂, b₃] = c • x := by
  ext i
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  | 3 => exact h3 | 4 => exact h4 | 5 => exact h5

/-- Surjectivity of `pluckerVec` up to nonzero scaling onto nonzero singular vectors of
`Q⁺(5, F)`. -/
theorem exists_pluckerVec_smul_of_singular {x : Fin 6 → F} (hx0 : x ≠ 0)
    (hQ : qPlusFiveForm F x = 0) :
    ∃ (u v : Fin 4 → F) (c : F), c ≠ 0 ∧ pluckerVec u v = c • x := by
  have hQ' : x 0 * x 5 - x 1 * x 4 + x 2 * x 3 = 0 := by simpa [qPlusFiveForm_apply] using hQ
  obtain ⟨k, hk⟩ : ∃ k : Fin 6, x k ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 (funext hall)
  match k with
  | 0 => exact ⟨![x 0, 0, -x 3, -x 4], ![0, x 0, x 1, x 2], x 0, hk, pluckerVec_vec_eq_smul
      (by ring) (by ring) (by ring) (by ring) (by ring) (by linear_combination -hQ')⟩
  | 1 => exact ⟨![x 1, x 3, 0, -x 5], ![0, x 0, x 1, x 2], x 1, hk, pluckerVec_vec_eq_smul
      (by ring) (by ring) (by ring) (by ring) (by linear_combination hQ') (by ring)⟩
  | 2 => exact ⟨![x 2, x 4, x 5, 0], ![0, x 0, x 1, x 2], x 2, hk, pluckerVec_vec_eq_smul
      (by ring) (by ring) (by ring) (by linear_combination -hQ') (by ring) (by ring)⟩
  | 3 => exact ⟨![x 1, x 3, 0, -x 5], ![-x 0, 0, x 3, x 4], x 3, hk, pluckerVec_vec_eq_smul
      (by ring) (by ring) (by linear_combination -hQ') (by ring) (by ring) (by ring)⟩
  | 4 => exact ⟨![x 2, x 4, x 5, 0], ![-x 0, 0, x 3, x 4], x 4, hk, pluckerVec_vec_eq_smul
      (by ring) (by linear_combination hQ') (by ring) (by ring) (by ring) (by ring)⟩
  | 5 => exact ⟨![x 2, x 4, x 5, 0], ![-x 1, -x 3, 0, x 5], x 5, hk, pluckerVec_vec_eq_smul
      (by linear_combination -hQ') (by ring) (by ring) (by ring) (by ring) (by ring)⟩

/-- The Klein correspondence bijection between lines of `PG(3, F)` and points of `Q⁺(5, F)`. -/
noncomputable def kleinLineMap :
    {l : Submodule F (Fin 4 → F) // Module.finrank F l = 2} ≃ QPlusFivePoint F :=
  Equiv.ofBijective
    (fun l ↦ ⟨kleinSpan l.1, kleinSpan_line_props l.2⟩)
    ⟨by
      intro l₁ l₂ heq
      have hsub : kleinSpan l₁.1 = kleinSpan l₂.1 := congr_arg Subtype.val heq
      obtain ⟨u₁, v₁, _, _, hli₁, hl₁⟩ := exists_basis_pair_of_finrank_two l₁.2
      obtain ⟨u₂, v₂, _, _, hli₂, hl₂⟩ := exists_basis_pair_of_finrank_two l₂.2
      rw [hl₁, hl₂, kleinSpan_eq_span_singleton, kleinSpan_eq_span_singleton] at hsub
      rcases Submodule.mem_span_singleton.mp
        (hsub ▸ Submodule.mem_span_singleton_self (pluckerVec u₁ v₁)) with ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun h0 ↦
        (pluckerVec_ne_zero_iff u₁ v₁).mpr hli₁ (by rw [h0, zero_smul] at hc; exact hc.symm)
      have hle : l₁.1 ≤ l₂.1 := by
        rw [hl₁, hl₂]; intro w hw; by_contra hnot
        obtain ⟨y, hy⟩ := exists_det_ne_zero_of_not_mem_span_pair hli₂ hnot
        have hzero : Matrix.det (Matrix.of ![u₁, v₁, w, y]) = 0 := det_eq_zero_of_mem_span_pair hw y
        rw [← qPlusFivePolar_pluckerVec, ← hc, qPlusFivePolar_smul_left,
          qPlusFivePolar_pluckerVec] at hzero
        exact (mul_eq_zero.mp hzero).elim hc0 hy
      exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (by rw [l₁.2, l₂.2])),
    by
      intro P
      have hPne : P.1 ≠ ⊥ := fun hb ↦ by have := P.2.1; rw [hb, finrank_bot] at this; omega
      obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPne
      have hP_eq : P.1 = F ∙ x :=
        (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem x P.1).mpr hxP)
          (by rw [finrank_span_singleton hx0, P.2.1])).symm
      obtain ⟨u, v, c, hc0, huv⟩ := exists_pluckerVec_smul_of_singular hx0 (P.2.2 x hxP)
      have hli : LinearIndependent F ![u, v] :=
        (pluckerVec_ne_zero_iff u v).mp (by rw [huv]; exact smul_ne_zero hc0 hx0)
      refine ⟨⟨Submodule.span F {u, v}, finrank_span_pair hli⟩, Subtype.ext ?_⟩
      change kleinSpan (Submodule.span F {u, v}) = P.1
      rw [kleinSpan_eq_span_singleton, huv, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0),
        hP_eq]⟩

/-- Value of `kleinLineMap` as a submodule of `Fin 6 → F`. -/
@[simp] theorem kleinLineMap_val (l : {l : Submodule F (Fin 4 → F) // Module.finrank F l = 2}) :
    (kleinLineMap l).1 = kleinSpan l.1 := by rfl

/-- Two lines in `PG(3, F)` meet iff their Klein images are collinear on `Q⁺(5, F)`. -/
theorem not_disjoint_iff_qPlusFiveCollinear
    (l₁ l₂ : {l : Submodule F (Fin 4 → F) // Module.finrank F l = 2}) :
    ¬ Disjoint l₁.1 l₂.1 ↔ QPlusFiveCollinear (kleinLineMap l₁) (kleinLineMap l₂) := by
  obtain ⟨u₁, v₁, _, _, _, hl₁⟩ := exists_basis_pair_of_finrank_two l₁.2
  obtain ⟨u₂, v₂, _, _, _, hl₂⟩ := exists_basis_pair_of_finrank_two l₂.2
  rw [qPlusFiveCollinear_iff_polar]
  have hcol_iff : (∀ x ∈ (kleinLineMap l₁).1, ∀ y ∈ (kleinLineMap l₂).1,
      qPlusFivePolar F x y = 0) ↔ Matrix.det (Matrix.of ![u₁, v₁, u₂, v₂]) = 0 := by
    simp only [kleinLineMap_val, hl₁, hl₂, kleinSpan_eq_span_singleton]
    refine ⟨fun h ↦ ?_, fun hdet x hx y hy ↦ ?_⟩
    · rw [← qPlusFivePolar_pluckerVec]
      exact h _ (Submodule.mem_span_singleton_self _) _ (Submodule.mem_span_singleton_self _)
    · rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
      rw [qPlusFivePolar_smul_left, qPlusFivePolar_smul_right, qPlusFivePolar_pluckerVec, hdet,
        mul_zero, mul_zero]
  rw [hcol_iff]
  have hspan_sup : l₁.1 ⊔ l₂.1 = Submodule.span F (Set.range ![u₁, v₁, u₂, v₂]) := by
    rw [hl₁, hl₂, ← Submodule.span_union]; congr 1; ext x; simp; tauto
  have hdisj_iff : Disjoint l₁.1 l₂.1 ↔ LinearIndependent F ![u₁, v₁, u₂, v₂] := by
    constructor
    · intro hdisj
      have hsup_dim : Module.finrank F ↥(l₁.1 ⊔ l₂.1) = 4 := by
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq l₁.1 l₂.1
        rw [l₁.2, l₂.2, hdisj.eq_bot, finrank_bot] at hgrass; omega
      have htop : Submodule.span F (Set.range ![u₁, v₁, u₂, v₂]) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [← hspan_sup, hsup_dim, Module.finrank_fin_fun])
      exact linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge (by simp)
    · intro hli
      have hsup_dim : Module.finrank F ↥(l₁.1 ⊔ l₂.1) = 4 := by
        rw [hspan_sup, finrank_span_eq_card hli]; simp
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq l₁.1 l₂.1
      rw [l₁.2, l₂.2, hsup_dim] at hgrass
      exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))
  rw [hdisj_iff, linearIndependent_rows_iff_det_ne_zero ![u₁, v₁, u₂, v₂], not_not]

end PluckerAndLines

section PlanesAndClassification

variable {F : Type*} [Field F]

/-- The Latin plane subspace of `Fin 6 → F` associated to a subspace `P` of `Fin 4 → F`. -/
def kleinPointSubmodule (P : Submodule F (Fin 4 → F)) : Submodule F (Fin 6 → F) :=
  Submodule.span F {w | ∃ u ∈ P, ∃ v : Fin 4 → F, w = pluckerVec u v}

/-- Definitional unfolding of `kleinPointSubmodule`. -/
theorem kleinPointSubmodule_def (P : Submodule F (Fin 4 → F)) :
    kleinPointSubmodule P =
      Submodule.span F {w | ∃ u ∈ P, ∃ v : Fin 4 → F, w = pluckerVec u v} := by rfl

private def pluckerLeftLinear (u : Fin 4 → F) : (Fin 4 → F) →ₗ[F] (Fin 6 → F) where
  toFun := pluckerVec u
  map_add' := pluckerVec_add_right u
  map_smul' := fun a v ↦ by simp [pluckerVec_smul_right]

private theorem kleinPointSubmodule_eq_range {u : Fin 4 → F} :
    kleinPointSubmodule (F ∙ u) = LinearMap.range (pluckerLeftLinear u) := by
  apply le_antisymm
  · rw [kleinPointSubmodule, Submodule.span_le]
    rintro w ⟨x, hx, v, rfl⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    refine ⟨a • v, ?_⟩
    change pluckerVec u (a • v) = pluckerVec (a • u) v
    rw [pluckerVec_smul_right, pluckerVec_smul_left]
  · rintro w ⟨v, rfl⟩; exact Submodule.subset_span ⟨u, Submodule.mem_span_singleton_self u, v, rfl⟩

private theorem ker_pluckerLeftLinear {u : Fin 4 → F} (hu : u ≠ 0) :
    LinearMap.ker (pluckerLeftLinear u) = F ∙ u := by
  ext v
  simp only [LinearMap.mem_ker, pluckerLeftLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ?_,
    fun ⟨a, ha⟩ ↦ by rw [← ha, pluckerVec_smul_right, pluckerVec_self, smul_zero]⟩
  have hnot : ¬ LinearIndependent F ![u, v] := fun hli ↦ (pluckerVec_ne_zero_iff u v).mpr hli hv
  rw [Fintype.linearIndependent_iff] at hnot; push Not at hnot
  obtain ⟨g, hsum, i, hgi⟩ := hnot
  rw [Fin.sum_univ_two] at hsum
  have hb : g 1 ≠ 0 := fun hb0 ↦ by
    have ha0 : g 0 = 0 :=
      (smul_eq_zero.mp (by simpa [hb0] using hsum : g 0 • u = 0)).resolve_right hu
    fin_cases i <;> [exact hgi ha0; exact hgi hb0]
  refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
  have h1 : g 1 • v = -(g 0 • u) := eq_neg_of_add_eq_zero_right (by simpa using hsum)
  calc (-(g 1)⁻¹ * g 0) • u = (g 1)⁻¹ • (-(g 0 • u)) := by ext k; simp; ring
    _ = (g 1)⁻¹ • (g 1 • v) := by rw [← h1]
    _ = v := inv_smul_smul₀ hb v

private lemma exists_span_singleton_of_finrank_one {P : Submodule F (Fin 4 → F)}
    (hP : Module.finrank F P = 1) : ∃ u : Fin 4 → F, u ∈ P ∧ u ≠ 0 ∧ P = F ∙ u := by
  have hPne : P ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hP; omega
  obtain ⟨u, huP, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPne
  exact ⟨u, huP, hu0, (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem u P).mpr huP)
    (by rw [finrank_span_singleton hu0, hP])).symm⟩

/-- For every point `P` (`finrank P = 1`) of `PG(3, F)`, `kleinPointSubmodule P` is a 3-dimensional
totally singular subspace of `Q⁺(5, F)`. -/
theorem kleinPointSubmodule_props {P : Submodule F (Fin 4 → F)} (hP : Module.finrank F P = 1) :
    Module.finrank F (kleinPointSubmodule P) = 3 ∧
      IsTotallySingularQPlusFive (kleinPointSubmodule P) := by
  obtain ⟨u, _, hu0, hP_eq⟩ := exists_span_singleton_of_finrank_one hP
  rw [hP_eq]
  constructor
  · rw [kleinPointSubmodule_eq_range]
    have hrn := LinearMap.finrank_range_add_finrank_ker (pluckerLeftLinear u)
    rw [ker_pluckerLeftLinear hu0, finrank_span_singleton hu0, Module.finrank_fin_fun] at hrn; omega
  · rw [kleinPointSubmodule]
    refine isTotallySingularQPlusFive_span
      (fun _ ⟨x, _, v, hw⟩ ↦ hw ▸ qPlusFiveForm_pluckerVec x v) ?_
    rintro _ ⟨x₁, hx₁, v₁, rfl⟩ _ ⟨x₂, hx₂, v₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hx₁ with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hx₂ with ⟨b, rfl⟩
    rw [pluckerVec_smul_left, pluckerVec_smul_left, qPlusFivePolar_smul_left,
      qPlusFivePolar_smul_right, qPlusFivePolar_pluckerVec,
      det_fin4_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl, mul_zero, mul_zero]

/-- For a plane `π = span {u, v, w}` of `PG(3, F)`, `kleinSpan π` is spanned by
`{pluckerVec u v, pluckerVec u w, pluckerVec v w}`. -/
theorem kleinSpan_plane_eq_span {u v w : Fin 4 → F} :
    kleinSpan (Submodule.span F {u, v, w}) =
      Submodule.span F {pluckerVec u v, pluckerVec u w, pluckerVec v w} := by
  let T := Submodule.span F ({pluckerVec u v, pluckerVec u w, pluckerVec v w} : Set (Fin 6 → F))
  change kleinSpan _ = T
  refine le_antisymm (kleinSpan_span_le fun s hs t ht ↦ ?_) (Submodule.span_le.mpr ?_)
  · have huv : pluckerVec u v ∈ T := Submodule.subset_span (by simp)
    have huw : pluckerVec u w ∈ T := Submodule.subset_span (by simp)
    have hvw : pluckerVec v w ∈ T := Submodule.subset_span (by simp)
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · rw [pluckerVec_self]; exact T.zero_mem
    · exact huv
    · exact huw
    · rw [pluckerVec_antisymm]; exact T.neg_mem huv
    · rw [pluckerVec_self]; exact T.zero_mem
    · exact hvw
    · rw [pluckerVec_antisymm]; exact T.neg_mem huw
    · rw [pluckerVec_antisymm]; exact T.neg_mem hvw
    · rw [pluckerVec_self]; exact T.zero_mem
  · rintro z (rfl | rfl | rfl)
    · exact Submodule.subset_span
        ⟨u, Submodule.subset_span (by simp), v, Submodule.subset_span (by simp), rfl⟩
    · exact Submodule.subset_span
        ⟨u, Submodule.subset_span (by simp), w, Submodule.subset_span (by simp), rfl⟩
    · exact Submodule.subset_span
        ⟨v, Submodule.subset_span (by simp), w, Submodule.subset_span (by simp), rfl⟩

/-- For every plane `π` (`finrank π = 3`) of `PG(3, F)`, `kleinSpan π` is a 3-dimensional totally
singular subspace of `Q⁺(5, F)`. -/
theorem kleinSpan_plane_props {π : Submodule F (Fin 4 → F)} (hπ : Module.finrank F π = 3) :
    Module.finrank F (kleinSpan π) = 3 ∧ IsTotallySingularQPlusFive (kleinSpan π) := by
  obtain ⟨u, v, w, _, _, _, _, rfl⟩ := exists_basis_triple_of_finrank_three hπ
  rw [kleinSpan_plane_eq_span]
  obtain ⟨z, hdet⟩ := exists_det_ne_zero_of_finrank_three hπ
  have hli_pl : LinearIndependent F ![pluckerVec u v, pluckerVec u w, pluckerVec v w] := by
    rw [Fintype.linearIndependent_iff]; intro g hsum i; rw [Fin.sum_univ_three] at hsum
    have hpol : ∀ t : Fin 6 → F,
        g 0 * qPlusFivePolar F (pluckerVec u v) t +
          g 1 * qPlusFivePolar F (pluckerVec u w) t +
          g 2 * qPlusFivePolar F (pluckerVec v w) t = 0 := fun t ↦ by
      have h0 : qPlusFivePolar F (g 0 • pluckerVec u v + g 1 • pluckerVec u w +
          g 2 • pluckerVec v w) t = 0 := by
        rw [show g 0 • pluckerVec u v + g 1 • pluckerVec u w + g 2 • pluckerVec v w = 0 from hsum]
        simp [qPlusFivePolar_apply]
      rwa [qPlusFivePolar_add_left, qPlusFivePolar_add_left, qPlusFivePolar_smul_left,
        qPlusFivePolar_smul_left, qPlusFivePolar_smul_left] at h0
    have ha : g 0 = 0 := by
      have h1 := hpol (pluckerVec w z); simp only [qPlusFivePolar_pluckerVec] at h1
      rw [det_fin4_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl,
        det_fin4_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl,
        mul_zero, mul_zero, add_zero, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hdet
    have hb : g 1 = 0 := by
      have h1 := hpol (pluckerVec v z); simp only [qPlusFivePolar_pluckerVec] at h1
      have h4 : Matrix.det (Matrix.of ![u, w, v, z]) = -Matrix.det (Matrix.of ![u, v, w, z]) := by
        rw [Matrix.det_fin_four, Matrix.det_fin_four]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; ring
      rw [det_fin4_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl,
        det_fin4_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl,
        h4, mul_zero, zero_add, mul_zero, add_zero, mul_neg, neg_eq_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hdet
    have hc : g 2 = 0 := by
      have h1 := hpol (pluckerVec u z); simp only [qPlusFivePolar_pluckerVec] at h1
      have h4 : Matrix.det (Matrix.of ![v, w, u, z]) = Matrix.det (Matrix.of ![u, v, w, z]) := by
        rw [Matrix.det_fin_four, Matrix.det_fin_four]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; ring
      rw [det_fin4_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl,
        det_fin4_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl,
        h4, mul_zero, mul_zero, zero_add, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right hdet
    fin_cases i <;> [exact ha; exact hb; exact hc]
  refine ⟨finrank_span_triple hli_pl, isTotallySingularQPlusFive_span ?_ ?_⟩
  · rintro x (rfl | rfl | rfl) <;> exact qPlusFiveForm_pluckerVec _ _
  · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> rw [qPlusFivePolar_pluckerVec] <;>
      first
      | exact det_fin4_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
      | exact det_fin4_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl
      | exact det_fin4_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
      | exact det_fin4_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl

/-- Incidence equivalence between point-line containment in `PG(3, F)` and point-Latin-plane
containment in `Q⁺(5, F)`. -/
theorem point_le_line_iff_kleinSpan_le_kleinPointSubmodule
    {P l : Submodule F (Fin 4 → F)} (hP : Module.finrank F P = 1) (hl : Module.finrank F l = 2) :
    P ≤ l ↔ kleinSpan l ≤ kleinPointSubmodule P := by
  obtain ⟨u, huP, _, hP_eq⟩ := exists_span_singleton_of_finrank_one hP
  obtain ⟨v₁, v₂, _, _, hli, hl_eq⟩ := exists_basis_pair_of_finrank_two hl
  constructor
  · intro hPl
    obtain ⟨w, hwl, hwP⟩ := IsConcreteLE.exists_of_lt
      (lt_of_le_of_ne hPl fun h ↦ by rw [h, hl] at hP; omega)
    have hspan_le : Submodule.span F {u, w} ≤ l := by
      rw [Submodule.span_le]; rintro x (rfl | rfl) <;> [exact hPl huP; exact hwl]
    have hspan_eq : Submodule.span F ({u, w} : Set (Fin 4 → F)) = P ⊔ F ∙ w := by
      rw [hP_eq, ← Submodule.span_union, Set.singleton_union]
    have hl_uw : Submodule.span F {u, w} = l := Submodule.eq_of_le_of_finrank_eq hspan_le
      (by rw [hspan_eq, finrank_sup_span_singleton_of_not_mem hwP, hP, hl])
    rw [← hl_uw, kleinSpan_eq_span_singleton, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨u, huP, w, rfl⟩
  · intro hle
    rw [hP_eq, Submodule.span_singleton_le_iff_mem, hl_eq]
    by_contra hu_not
    obtain ⟨y, hy⟩ := exists_det_ne_zero_of_not_mem_span_pair hli hu_not
    have hmem : pluckerVec v₁ v₂ ∈ kleinPointSubmodule P :=
      hle (by rw [hl_eq, kleinSpan_eq_span_singleton]; exact Submodule.mem_span_singleton_self _)
    rw [hP_eq, kleinPointSubmodule_eq_range] at hmem
    obtain ⟨w, hw⟩ := hmem
    change pluckerVec u w = pluckerVec v₁ v₂ at hw
    have hzero : Matrix.det (Matrix.of ![v₁, v₂, u, y]) = 0 := by
      rw [← qPlusFivePolar_pluckerVec, ← hw, qPlusFivePolar_pluckerVec]
      exact det_fin4_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
    exact hy hzero

/-- Incidence equivalence between line-plane containment in `PG(3, F)` and point-Greek-plane
containment in `Q⁺(5, F)`. -/
theorem line_le_plane_iff_kleinSpan_le_kleinSpan
    {l π : Submodule F (Fin 4 → F)} (hl : Module.finrank F l = 2) (hπ : Module.finrank F π = 3) :
    l ≤ π ↔ kleinSpan l ≤ kleinSpan π := by
  refine ⟨kleinSpan_mono, fun hle ↦ ?_⟩
  by_contra hnot
  have hinf_lt : l ⊓ π < l :=
    lt_of_le_of_ne (inf_le_left : l ⊓ π ≤ l) fun heq ↦ hnot (heq ▸ inf_le_right)
  have hinf_dim : Module.finrank F ↥(l ⊓ π) ≤ 1 := by
    have := Submodule.finrank_lt_finrank_of_lt hinf_lt; omega
  let U : Submodule F π := (l ⊓ π).comap π.subtype
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  have hU_dim : Module.finrank F U = Module.finrank F ↥(l ⊓ π) := by
    rw [← Submodule.finrank_map_subtype_eq π U,
      Submodule.map_comap_eq_self (by simp [inf_le_right])]
  have hsum := Submodule.finrank_add_eq_of_isCompl hW
  rw [hπ, hU_dim] at hsum
  obtain ⟨W', hW'le, hW'dim⟩ := Submodule.exists_le_and_finrank_eq W (h := 2) (by omega)
  let l' : Submodule F (Fin 4 → F) := W'.map π.subtype
  have hl'dim : Module.finrank F l' = 2 := by rw [Submodule.finrank_map_subtype_eq, hW'dim]
  have hdisj : Disjoint l l' := by
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxl, ⟨y, hyW', rfl⟩⟩
    have hyinf : y ∈ U ⊓ W := ⟨⟨hxl, y.2⟩, hW'le hyW'⟩
    rw [hW.inf_eq_bot] at hyinf; simp [(Submodule.mem_bot F).mp hyinf]
  have hcol : QPlusFiveCollinear (kleinLineMap ⟨l, hl⟩) (kleinLineMap ⟨l', hl'dim⟩) :=
    (kleinSpan_plane_props hπ).2.mono (sup_le hle (kleinSpan_mono (Submodule.map_subtype_le π W')))
  exact (not_disjoint_iff_qPlusFiveCollinear ⟨l, hl⟩ ⟨l', hl'dim⟩).mpr hcol hdisj

private theorem exists_line_of_mem_totallySingular {U : Submodule F (Fin 6 → F)}
    (hU : IsTotallySingularQPlusFive U) {x : Fin 6 → F} (hxU : x ∈ U) (hx0 : x ≠ 0) :
    ∃ l : {l : Submodule F (Fin 4 → F) // Module.finrank F l = 2}, (kleinLineMap l).1 = F ∙ x := by
  let P : QPlusFivePoint F :=
    ⟨F ∙ x, finrank_span_singleton hx0,
      hU.mono ((Submodule.span_singleton_le_iff_mem x U).mpr hxU)⟩
  exact ⟨kleinLineMap.symm P, congr_arg Subtype.val (kleinLineMap.apply_symm_apply P)⟩

private theorem le_of_forall_kleinLine_le {U V : Submodule F (Fin 6 → F)}
    (hU : IsTotallySingularQPlusFive U)
    (h : ∀ l : {l : Submodule F (Fin 4 → F) // Module.finrank F l = 2},
      (kleinLineMap l).1 ≤ U → (kleinLineMap l).1 ≤ V) : U ≤ V := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact V.zero_mem
  · obtain ⟨l, hl⟩ := exists_line_of_mem_totallySingular hU hx hx0
    have hle := h l (by rw [hl, Submodule.span_singleton_le_iff_mem]; exact hx)
    rw [hl] at hle; exact hle (Submodule.mem_span_singleton_self x)

/-- Two distinct Latin planes meet in dimension `1`. -/
theorem finrank_inf_kleinPointSubmodule_of_ne {P₁ P₂ : Submodule F (Fin 4 → F)}
    (hP₁ : Module.finrank F P₁ = 1) (hP₂ : Module.finrank F P₂ = 1) (hne : P₁ ≠ P₂) :
    Module.finrank F ↥(kleinPointSubmodule P₁ ⊓ kleinPointSubmodule P₂) = 1 := by
  have hdisj : Disjoint P₁ P₂ :=
    Submodule.disjoint_of_finrank_eq_one_of_not_le hP₂ fun hle ↦
      hne (Submodule.eq_of_le_of_finrank_eq hle (by rw [hP₁, hP₂])).symm
  have hsup_dim : Module.finrank F ↥(P₁ ⊔ P₂) = 2 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
    rw [hP₁, hP₂, hdisj.eq_bot, finrank_bot] at hgrass; omega
  have hinf_eq : kleinPointSubmodule P₁ ⊓ kleinPointSubmodule P₂ = kleinSpan (P₁ ⊔ P₂) :=
    le_antisymm
      (le_of_forall_kleinLine_le ((kleinPointSubmodule_props hP₁).2.mono inf_le_left) fun l hl ↦ by
        have hle₁ := (point_le_line_iff_kleinSpan_le_kleinPointSubmodule hP₁ l.2).mpr
          (hl.trans inf_le_left)
        have hle₂ := (point_le_line_iff_kleinSpan_le_kleinPointSubmodule hP₂ l.2).mpr
          (hl.trans inf_le_right)
        have hl_eq : P₁ ⊔ P₂ = l.1 :=
          Submodule.eq_of_le_of_finrank_eq (sup_le hle₁ hle₂) (by rw [hsup_dim, l.2])
        rw [hl_eq]; exact le_rfl)
      (le_inf ((point_le_line_iff_kleinSpan_le_kleinPointSubmodule hP₁ hsup_dim).mp le_sup_left)
        ((point_le_line_iff_kleinSpan_le_kleinPointSubmodule hP₂ hsup_dim).mp le_sup_right))
  rw [hinf_eq]; exact (kleinSpan_line_props hsup_dim).1

/-- Two distinct Greek planes meet in dimension `1`. -/
theorem finrank_inf_kleinSpan_plane_of_ne {π₁ π₂ : Submodule F (Fin 4 → F)}
    (hπ₁ : Module.finrank F π₁ = 3) (hπ₂ : Module.finrank F π₂ = 3) (hne : π₁ ≠ π₂) :
    Module.finrank F ↥(kleinSpan π₁ ⊓ kleinSpan π₂) = 1 := by
  have hsup_lt : π₁ < π₁ ⊔ π₂ := lt_of_le_of_ne (le_sup_left : π₁ ≤ π₁ ⊔ π₂) fun h ↦
    hne (Submodule.eq_of_le_of_finrank_eq (h ▸ le_sup_right) (by rw [hπ₁, hπ₂])).symm
  have hsup_dim : Module.finrank F ↥(π₁ ⊔ π₂) = 4 := by
    have hle : Module.finrank F ↥(π₁ ⊔ π₂) ≤ 4 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (π₁ ⊔ π₂)
    have hgt := Submodule.finrank_lt_finrank_of_lt hsup_lt; omega
  have hinf_dim : Module.finrank F ↥(π₁ ⊓ π₂) = 2 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq π₁ π₂
    rw [hπ₁, hπ₂, hsup_dim] at hgrass; omega
  have hinf_eq : kleinSpan π₁ ⊓ kleinSpan π₂ = kleinSpan (π₁ ⊓ π₂) :=
    le_antisymm
      (le_of_forall_kleinLine_le ((kleinSpan_plane_props hπ₁).2.mono inf_le_left) fun l hl ↦ by
        have hle₁ := (line_le_plane_iff_kleinSpan_le_kleinSpan l.2 hπ₁).mpr (hl.trans inf_le_left)
        have hle₂ := (line_le_plane_iff_kleinSpan_le_kleinSpan l.2 hπ₂).mpr (hl.trans inf_le_right)
        have hl_eq : l.1 = π₁ ⊓ π₂ :=
          Submodule.eq_of_le_of_finrank_eq (le_inf hle₁ hle₂) (by rw [l.2, hinf_dim])
        rw [← hl_eq]; exact le_rfl)
      (le_inf (kleinSpan_mono inf_le_left) (kleinSpan_mono inf_le_right))
  rw [hinf_eq]; exact (kleinSpan_line_props hinf_dim).1

/-- Point-plane incidence in `PG(3, F)` corresponds to non-disjointness of the associated Greek
and Latin planes in `Q⁺(5, F)`. -/
theorem point_le_plane_iff_not_disjoint
    {P π : Submodule F (Fin 4 → F)} (hP : Module.finrank F P = 1) (hπ : Module.finrank F π = 3) :
    P ≤ π ↔ ¬ Disjoint (kleinSpan π) (kleinPointSubmodule P) := by
  constructor
  · intro hPπ hdisj
    obtain ⟨w, hwπ, hwP⟩ := IsConcreteLE.exists_of_lt
      (lt_of_le_of_ne hPπ fun h ↦ by rw [h, hπ] at hP; omega)
    let l : Submodule F (Fin 4 → F) := P ⊔ F ∙ w
    have hl_dim : Module.finrank F l = 2 := by rw [finrank_sup_span_singleton_of_not_mem hwP, hP]
    have hle : kleinSpan l ≤ kleinSpan π ⊓ kleinPointSubmodule P :=
      le_inf (kleinSpan_mono (sup_le hPπ ((Submodule.span_singleton_le_iff_mem w π).mpr hwπ)))
        ((point_le_line_iff_kleinSpan_le_kleinPointSubmodule hP hl_dim).mp le_sup_left)
    rw [hdisj.eq_bot, le_bot_iff] at hle
    have hdim := (kleinSpan_line_props hl_dim).1; rw [hle, finrank_bot] at hdim; omega
  · intro hnd
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hb ↦ hnd (disjoint_iff.mpr hb))
    obtain ⟨l, hl⟩ := exists_line_of_mem_totallySingular
      ((kleinSpan_plane_props hπ).2.mono inf_le_left) hx hx0
    have hlπ := (line_le_plane_iff_kleinSpan_le_kleinSpan l.2 hπ).mpr
      (by rw [← kleinLineMap_val, hl, Submodule.span_singleton_le_iff_mem]; exact hx.1)
    have hPl := (point_le_line_iff_kleinSpan_le_kleinPointSubmodule hP l.2).mpr
      (by rw [← kleinLineMap_val, hl, Submodule.span_singleton_le_iff_mem]; exact hx.2)
    exact hPl.trans hlπ

/-- When `P ≤ π`, the corresponding Greek and Latin planes meet in dimension `2`. -/
theorem finrank_inf_kleinSpan_kleinPointSubmodule_of_le
    {P π : Submodule F (Fin 4 → F)} (hP : Module.finrank F P = 1) (hπ : Module.finrank F π = 3)
    (hPπ : P ≤ π) :
    Module.finrank F ↥(kleinSpan π ⊓ kleinPointSubmodule P) = 2 := by
  obtain ⟨u, huP, hu0, hP_eq⟩ := exists_span_singleton_of_finrank_one hP
  let U : Submodule F π := P.comap π.subtype
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  have hU_dim : Module.finrank F U = 1 := by
    rw [← Submodule.finrank_map_subtype_eq π U,
      Submodule.map_comap_eq_self (by simpa using hPπ), hP]
  have hWmap_dim : Module.finrank F (W.map π.subtype) = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hW
    rw [Submodule.finrank_map_subtype_eq]; rw [hπ, hU_dim] at hsum; omega
  obtain ⟨v, w, hvW, hwW, hli_vw, _⟩ := exists_basis_pair_of_finrank_two hWmap_dim
  have hdisj_PW : Disjoint P (W.map π.subtype) := by
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxP, ⟨y, hyW, rfl⟩⟩
    have hyinf : y ∈ U ⊓ W := ⟨hxP, hyW⟩
    rw [hW.inf_eq_bot] at hyinf; simp [(Submodule.mem_bot F).mp hyinf]
  have hli_pl : LinearIndependent F ![pluckerVec u v, pluckerVec u w] := by
    rw [Fintype.linearIndependent_iff]; intro g hsum i; rw [Fin.sum_univ_two] at hsum
    have hker : g 0 • v + g 1 • w ∈ LinearMap.ker (pluckerLeftLinear u) := by
      change pluckerVec u (g 0 • v + g 1 • w) = 0
      rw [pluckerVec_add_right, pluckerVec_smul_right, pluckerVec_smul_right]; exact hsum
    rw [ker_pluckerLeftLinear hu0, ← hP_eq] at hker
    have hzero : g 0 • v + g 1 • w = 0 := by
      have hinf : g 0 • v + g 1 • w ∈ P ⊓ W.map π.subtype :=
        ⟨hker, Submodule.add_mem _ (Submodule.smul_mem _ _ hvW) (Submodule.smul_mem _ _ hwW)⟩
      rw [hdisj_PW.eq_bot] at hinf; exact (Submodule.mem_bot F).mp hinf
    exact Fintype.linearIndependent_iff.mp hli_vw g (by rw [Fin.sum_univ_two]; exact hzero) i
  have hge : 2 ≤ Module.finrank F ↥(kleinSpan π ⊓ kleinPointSubmodule P) := by
    rw [← finrank_span_pair hli_pl]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro z (rfl | rfl)
    · exact ⟨Submodule.subset_span ⟨u, hPπ huP, v, Submodule.map_subtype_le π W hvW, rfl⟩,
        Submodule.subset_span ⟨u, huP, v, rfl⟩⟩
    · exact ⟨Submodule.subset_span ⟨u, hPπ huP, w, Submodule.map_subtype_le π W hwW, rfl⟩,
        Submodule.subset_span ⟨u, huP, w, rfl⟩⟩
  have hlt : kleinSpan π ⊓ kleinPointSubmodule P < kleinSpan π := by
    apply lt_of_le_of_ne inf_le_left; intro heq
    have hnotP : ¬ P ≤ W.map π.subtype := fun hle ↦ by
      have hbot : P ≤ ⊥ := hdisj_PW.eq_bot ▸ le_inf le_rfl hle
      rw [le_bot_iff] at hbot; rw [hbot, finrank_bot] at hP; omega
    exact hnotP ((point_le_line_iff_kleinSpan_le_kleinPointSubmodule hP hWmap_dim).mpr
      ((kleinSpan_mono (Submodule.map_subtype_le π W)).trans (heq ▸ inf_le_right)))
  have hdim_lt : Module.finrank F ↥(kleinSpan π ⊓ kleinPointSubmodule P) < 3 := by
    rw [← (kleinSpan_plane_props hπ).1]; exact Submodule.finrank_lt_finrank_of_lt hlt
  omega

/-- When `¬ P ≤ π`, the corresponding Greek and Latin planes meet in dimension `0`. -/
theorem finrank_inf_kleinSpan_kleinPointSubmodule_of_not_le
    {P π : Submodule F (Fin 4 → F)} (hP : Module.finrank F P = 1) (hπ : Module.finrank F π = 3)
    (hPπ : ¬ P ≤ π) :
    Module.finrank F ↥(kleinSpan π ⊓ kleinPointSubmodule P) = 0 := by
  have hdisj : Disjoint (kleinSpan π) (kleinPointSubmodule P) :=
    not_not.mp fun hnd ↦ hPπ ((point_le_plane_iff_not_disjoint hP hπ).mpr hnd)
  rw [hdisj.eq_bot, finrank_bot]

/-- The base point `span {e₀}` in `PG(3, F)` maps to `baseLatinPlane F`. -/
theorem kleinPointSubmodule_basePoint :
    kleinPointSubmodule (F ∙ Pi.single (0 : Fin 4) (1 : F)) = baseLatinPlane F := by
  rw [kleinPointSubmodule_eq_range, baseLatinPlane]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hv : pluckerVec (Pi.single (0 : Fin 4) (1 : F)) v =
        v 1 • Pi.single (0 : Fin 6) (1 : F) +
          v 2 • Pi.single (1 : Fin 6) (1 : F) + v 3 • Pi.single (2 : Fin 6) (1 : F) := by
      ext i; fin_cases i <;> simp [pluckerVec]
    change pluckerVec (Pi.single (0 : Fin 4) (1 : F)) v ∈ _
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl)
    · exact ⟨Pi.single (1 : Fin 4) (1 : F), by
        ext i; fin_cases i <;> simp [pluckerLeftLinear, pluckerVec]⟩
    · exact ⟨Pi.single (2 : Fin 4) (1 : F), by
        ext i; fin_cases i <;> simp [pluckerLeftLinear, pluckerVec]⟩
    · exact ⟨Pi.single (3 : Fin 4) (1 : F), by
        ext i; fin_cases i <;> simp [pluckerLeftLinear, pluckerVec]⟩

/-- The base plane `span {e₀, e₁, e₂}` in `PG(3, F)` maps to `baseGreekPlane F`. -/
theorem kleinSpan_basePlane :
    kleinSpan (Submodule.span F ({Pi.single (0 : Fin 4) (1 : F), Pi.single 1 1,
      Pi.single 2 1} : Set (Fin 4 → F))) = baseGreekPlane F := by
  rw [kleinSpan_plane_eq_span, baseGreekPlane]
  have h01 : pluckerVec (Pi.single (0 : Fin 4) (1 : F)) (Pi.single (1 : Fin 4) (1 : F)) =
      Pi.single (0 : Fin 6) (1 : F) := by ext i; fin_cases i <;> simp [pluckerVec]
  have h02 : pluckerVec (Pi.single (0 : Fin 4) (1 : F)) (Pi.single (2 : Fin 4) (1 : F)) =
      Pi.single (1 : Fin 6) (1 : F) := by ext i; fin_cases i <;> simp [pluckerVec]
  have h12 : pluckerVec (Pi.single (1 : Fin 4) (1 : F)) (Pi.single (2 : Fin 4) (1 : F)) =
      Pi.single (3 : Fin 6) (1 : F) := by ext i; fin_cases i <;> simp [pluckerVec]
  rw [h01, h02, h12]

private theorem finrank_basePoint :
    Module.finrank F (F ∙ (Pi.single (0 : Fin 4) (1 : F) : Fin 4 → F)) = 1 :=
  finrank_span_singleton fun h ↦ one_ne_zero (α := F) (by simpa using congr_fun h 0)

private theorem finrank_basePlane :
    Module.finrank F (Submodule.span F ({(Pi.single (0 : Fin 4) (1 : F) : Fin 4 → F),
      Pi.single 1 1, Pi.single 2 1} : Set (Fin 4 → F))) = 3 := by
  refine finrank_span_triple (Fintype.linearIndependent_iff.mpr fun g hsum i ↦ ?_)
  rw [Fin.sum_univ_three] at hsum
  fin_cases i
  · simpa using congr_fun hsum 0
  · simpa using congr_fun hsum 1
  · simpa using congr_fun hsum 2

private theorem finrank_inf_latin_mod_two {P₁ P₂ : Submodule F (Fin 4 → F)}
    (hP₁ : Module.finrank F P₁ = 1) (hP₂ : Module.finrank F P₂ = 1) :
    Module.finrank F ↥(kleinPointSubmodule P₁ ⊓ kleinPointSubmodule P₂) % 2 = 1 := by
  by_cases h : P₁ = P₂
  · subst h; rw [inf_idem, (kleinPointSubmodule_props hP₁).1]
  · rw [finrank_inf_kleinPointSubmodule_of_ne hP₁ hP₂ h]

private theorem finrank_inf_greek_mod_two {π₁ π₂ : Submodule F (Fin 4 → F)}
    (hπ₁ : Module.finrank F π₁ = 3) (hπ₂ : Module.finrank F π₂ = 3) :
    Module.finrank F ↥(kleinSpan π₁ ⊓ kleinSpan π₂) % 2 = 1 := by
  by_cases h : π₁ = π₂
  · subst h; rw [inf_idem, (kleinSpan_plane_props hπ₁).1]
  · rw [finrank_inf_kleinSpan_plane_of_ne hπ₁ hπ₂ h]

private theorem finrank_inf_greek_latin_mod_two {P π : Submodule F (Fin 4 → F)}
    (hP : Module.finrank F P = 1) (hπ : Module.finrank F π = 3) :
    Module.finrank F ↥(kleinSpan π ⊓ kleinPointSubmodule P) % 2 = 0 := by
  by_cases h : P ≤ π
  · rw [finrank_inf_kleinSpan_kleinPointSubmodule_of_le hP hπ h]
  · rw [finrank_inf_kleinSpan_kleinPointSubmodule_of_not_le hP hπ h]

/-- Every `kleinPointSubmodule P` (for `finrank P = 1`) is a Latin plane and not a Greek plane. -/
theorem kleinPointSubmodule_isLatin_and_not_isGreek {P : Submodule F (Fin 4 → F)}
    (hP : Module.finrank F P = 1) :
    IsLatinPlane ⟨kleinPointSubmodule P, kleinPointSubmodule_props hP⟩ ∧
      ¬ IsGreekPlane ⟨kleinPointSubmodule P, kleinPointSubmodule_props hP⟩ := by
  refine ⟨?_, ?_⟩
  · rw [isLatinPlane_iff, ← kleinPointSubmodule_basePoint]
    exact finrank_inf_latin_mod_two hP finrank_basePoint
  · rw [isGreekPlane_iff, ← kleinSpan_basePlane]; dsimp only; rw [inf_comm]
    rw [finrank_inf_greek_latin_mod_two hP finrank_basePlane]; decide

/-- Every `kleinSpan π` (for `finrank π = 3`) is a Greek plane and not a Latin plane. -/
theorem kleinSpan_plane_isGreek_and_not_isLatin {π : Submodule F (Fin 4 → F)}
    (hπ : Module.finrank F π = 3) :
    IsGreekPlane ⟨kleinSpan π, kleinSpan_plane_props hπ⟩ ∧
      ¬ IsLatinPlane ⟨kleinSpan π, kleinSpan_plane_props hπ⟩ := by
  refine ⟨?_, ?_⟩
  · rw [isGreekPlane_iff, ← kleinSpan_basePlane]
    exact finrank_inf_greek_mod_two hπ finrank_basePlane
  · rw [isLatinPlane_iff, ← kleinPointSubmodule_basePoint]; dsimp only
    rw [finrank_inf_greek_latin_mod_two finrank_basePoint hπ]; decide

/-- Classification of planes on `Q⁺(5, F)`: every 3-dimensional totally singular subspace `W` is
either `kleinPointSubmodule P` for a point `P` of `PG(3, F)` or `kleinSpan π` for a plane `π` of
`PG(3, F)`. -/
theorem exists_point_or_plane_of_qPlusFivePlane (W : QPlusFivePlane F) :
    (∃ P : Submodule F (Fin 4 → F), Module.finrank F P = 1 ∧ W.1 = kleinPointSubmodule P) ∨
      (∃ π : Submodule F (Fin 4 → F), Module.finrank F π = 3 ∧ W.1 = kleinSpan π) := by
  let S : Set (Submodule F (Fin 4 → F)) :=
    {l | ∃ hl : Module.finrank F l = 2, (kleinLineMap ⟨l, hl⟩).1 ≤ W.1}
  have hS : ∀ l ∈ S, Module.finrank F l = 2 := fun _ ⟨hl, _⟩ ↦ hl
  have hmeet : ∀ l₁ ∈ S, ∀ l₂ ∈ S, ¬ Disjoint l₁ l₂ := by
    rintro l₁ ⟨hl₁, hle₁⟩ l₂ ⟨hl₂, hle₂⟩
    rw [not_disjoint_iff_qPlusFiveCollinear ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩, QPlusFiveCollinear]
    exact W.2.2.mono (sup_le hle₁ hle₂)
  rcases exists_point_or_plane_of_pairwise_not_disjoint
      (Module.finrank_fin_fun (R := F) (n := 4)) hS hmeet with
    ⟨P, hP, hall⟩ | ⟨π, hπ, hall⟩
  · exact Or.inl ⟨P, hP, Submodule.eq_of_le_of_finrank_eq
      (le_of_forall_kleinLine_le W.2.2 fun l hl ↦
        (point_le_line_iff_kleinSpan_le_kleinPointSubmodule hP l.2).mp (hall l.1 ⟨l.2, hl⟩))
      (by rw [W.2.1, (kleinPointSubmodule_props hP).1])⟩
  · exact Or.inr ⟨π, hπ, Submodule.eq_of_le_of_finrank_eq
      (le_of_forall_kleinLine_le W.2.2 fun l hl ↦ kleinSpan_mono (hall l.1 ⟨l.2, hl⟩))
      (by rw [W.2.1, (kleinSpan_plane_props hπ).1])⟩

/-- Every plane of `Q⁺(5, F)` is Greek if and only if it is not Latin. -/
theorem isGreekPlane_iff_not_isLatinPlane (W : QPlusFivePlane F) :
    IsGreekPlane W ↔ ¬ IsLatinPlane W := by
  rcases exists_point_or_plane_of_qPlusFivePlane W with ⟨P, hP, heq⟩ | ⟨π, hπ, heq⟩
  · have hW : W = ⟨kleinPointSubmodule P, kleinPointSubmodule_props hP⟩ := Subtype.ext heq
    rw [hW]; have h := kleinPointSubmodule_isLatin_and_not_isGreek hP; tauto
  · have hW : W = ⟨kleinSpan π, kleinSpan_plane_props hπ⟩ := Subtype.ext heq
    rw [hW]; have h := kleinSpan_plane_isGreek_and_not_isLatin hπ; tauto

/-- Two planes of `Q⁺(5, F)` belong to the same family iff their intersection has odd dimension
(`1` or `3`), and to opposite families iff their intersection has even dimension (`0` or `2`). -/
theorem finrank_inf_planes_mod_two (W₁ W₂ : QPlusFivePlane F) :
    (Module.finrank F ↥(W₁.1 ⊓ W₂.1) % 2 = 1 ↔ (IsGreekPlane W₁ ↔ IsGreekPlane W₂)) ∧
      (Module.finrank F ↥(W₁.1 ⊓ W₂.1) % 2 = 0 ↔ (IsGreekPlane W₁ ↔ IsLatinPlane W₂)) := by
  have hpar : Module.finrank F ↥(W₁.1 ⊓ W₂.1) % 2 = 1 ↔ (IsGreekPlane W₁ ↔ IsGreekPlane W₂) := by
    rcases exists_point_or_plane_of_qPlusFivePlane W₁ with ⟨P₁, hP₁, h1⟩ | ⟨π₁, hπ₁, h1⟩ <;>
      rcases exists_point_or_plane_of_qPlusFivePlane W₂ with ⟨P₂, hP₂, h2⟩ | ⟨π₂, hπ₂, h2⟩
    · rw [show W₁ = ⟨kleinPointSubmodule P₁, kleinPointSubmodule_props hP₁⟩ from Subtype.ext h1,
        show W₂ = ⟨kleinPointSubmodule P₂, kleinPointSubmodule_props hP₂⟩ from Subtype.ext h2]
      have ha := (kleinPointSubmodule_isLatin_and_not_isGreek hP₁).2
      have hb := (kleinPointSubmodule_isLatin_and_not_isGreek hP₂).2
      dsimp only; rw [finrank_inf_latin_mod_two hP₁ hP₂]; tauto
    · rw [show W₁ = ⟨kleinPointSubmodule P₁, kleinPointSubmodule_props hP₁⟩ from Subtype.ext h1,
        show W₂ = ⟨kleinSpan π₂, kleinSpan_plane_props hπ₂⟩ from Subtype.ext h2]
      have ha := (kleinPointSubmodule_isLatin_and_not_isGreek hP₁).2
      have hb := (kleinSpan_plane_isGreek_and_not_isLatin hπ₂).1
      dsimp only; rw [inf_comm, finrank_inf_greek_latin_mod_two hP₁ hπ₂]
      simp only [ha, hb]; decide
    · rw [show W₁ = ⟨kleinSpan π₁, kleinSpan_plane_props hπ₁⟩ from Subtype.ext h1,
        show W₂ = ⟨kleinPointSubmodule P₂, kleinPointSubmodule_props hP₂⟩ from Subtype.ext h2]
      have ha := (kleinSpan_plane_isGreek_and_not_isLatin hπ₁).1
      have hb := (kleinPointSubmodule_isLatin_and_not_isGreek hP₂).2
      dsimp only; rw [finrank_inf_greek_latin_mod_two hP₂ hπ₁]; simp only [ha, hb]; decide
    · rw [show W₁ = ⟨kleinSpan π₁, kleinSpan_plane_props hπ₁⟩ from Subtype.ext h1,
        show W₂ = ⟨kleinSpan π₂, kleinSpan_plane_props hπ₂⟩ from Subtype.ext h2]
      have ha := (kleinSpan_plane_isGreek_and_not_isLatin hπ₁).1
      have hb := (kleinSpan_plane_isGreek_and_not_isLatin hπ₂).1
      dsimp only; rw [finrank_inf_greek_mod_two hπ₁ hπ₂]; tauto
  refine ⟨hpar, ?_⟩
  have hmod : Module.finrank F ↥(W₁.1 ⊓ W₂.1) % 2 = 0 ↔
      ¬ (Module.finrank F ↥(W₁.1 ⊓ W₂.1) % 2 = 1) := by omega
  rw [hmod, hpar, isGreekPlane_iff_not_isLatinPlane W₂]; tauto

/-- The Klein bijection from points of `PG(3, F)` to Latin planes of `Q⁺(5, F)`. -/
noncomputable def kleinPointToLatin :
    {P : Submodule F (Fin 4 → F) // Module.finrank F P = 1} ≃
      {W : QPlusFivePlane F // IsLatinPlane W} :=
  Equiv.ofBijective
    (fun P ↦ ⟨⟨kleinPointSubmodule P.1, kleinPointSubmodule_props P.2⟩,
      (kleinPointSubmodule_isLatin_and_not_isGreek P.2).1⟩)
    ⟨fun P₁ P₂ heq ↦ by
      have hsub : kleinPointSubmodule P₁.1 = kleinPointSubmodule P₂.1 :=
        congr_arg (fun x ↦ x.1.1) heq
      by_contra hne
      have hdim := finrank_inf_kleinPointSubmodule_of_ne P₁.2 P₂.2 (fun h ↦ hne (Subtype.ext h))
      rw [hsub, inf_idem, (kleinPointSubmodule_props P₂.2).1] at hdim; omega,
    fun ⟨W, hLat⟩ ↦ by
      rcases exists_point_or_plane_of_qPlusFivePlane W with ⟨P, hP, heq⟩ | ⟨π, hπ, heq⟩
      · exact ⟨⟨P, hP⟩, Subtype.ext (Subtype.ext heq.symm)⟩
      · have hW : W = ⟨kleinSpan π, kleinSpan_plane_props hπ⟩ := Subtype.ext heq
        rw [hW] at hLat; exact False.elim ((kleinSpan_plane_isGreek_and_not_isLatin hπ).2 hLat)⟩

/-- Value of `kleinPointToLatin` as a submodule of `Fin 6 → F`. -/
@[simp] theorem kleinPointToLatin_val
    (P : {P : Submodule F (Fin 4 → F) // Module.finrank F P = 1}) :
    (kleinPointToLatin P).1.1 = kleinPointSubmodule P.1 := by rfl

/-- The Klein bijection from planes of `PG(3, F)` to Greek planes of `Q⁺(5, F)`. -/
noncomputable def kleinPlaneToGreek :
    {π : Submodule F (Fin 4 → F) // Module.finrank F π = 3} ≃
      {W : QPlusFivePlane F // IsGreekPlane W} :=
  Equiv.ofBijective
    (fun π ↦ ⟨⟨kleinSpan π.1, kleinSpan_plane_props π.2⟩,
      (kleinSpan_plane_isGreek_and_not_isLatin π.2).1⟩)
    ⟨fun π₁ π₂ heq ↦ by
      have hsub : kleinSpan π₁.1 = kleinSpan π₂.1 := congr_arg (fun x ↦ x.1.1) heq
      by_contra hne
      have hdim := finrank_inf_kleinSpan_plane_of_ne π₁.2 π₂.2 (fun h ↦ hne (Subtype.ext h))
      rw [hsub, inf_idem, (kleinSpan_plane_props π₂.2).1] at hdim; omega,
    fun ⟨W, hGr⟩ ↦ by
      rcases exists_point_or_plane_of_qPlusFivePlane W with ⟨P, hP, heq⟩ | ⟨π, hπ, heq⟩
      · have hW : W = ⟨kleinPointSubmodule P, kleinPointSubmodule_props hP⟩ := Subtype.ext heq
        rw [hW] at hGr; exact False.elim ((kleinPointSubmodule_isLatin_and_not_isGreek hP).2 hGr)
      · exact ⟨⟨π, hπ⟩, Subtype.ext (Subtype.ext heq.symm)⟩⟩

/-- Value of `kleinPlaneToGreek` as a submodule of `Fin 6 → F`. -/
@[simp] theorem kleinPlaneToGreek_val
    (π : {π : Submodule F (Fin 4 → F) // Module.finrank F π = 3}) :
    (kleinPlaneToGreek π).1.1 = kleinSpan π.1 := by rfl

/-- Point-line incidence transported by `kleinLineMap` and `kleinPointToLatin`. -/
theorem point_le_line_iff_kleinLine_le_kleinPoint
    (P : {P : Submodule F (Fin 4 → F) // Module.finrank F P = 1})
    (l : {l : Submodule F (Fin 4 → F) // Module.finrank F l = 2}) :
    P.1 ≤ l.1 ↔ (kleinLineMap l).1 ≤ (kleinPointToLatin P).1.1 :=
  point_le_line_iff_kleinSpan_le_kleinPointSubmodule P.2 l.2

/-- Line-plane incidence transported by `kleinLineMap` and `kleinPlaneToGreek`. -/
theorem line_le_plane_iff_kleinLine_le_kleinPlane
    (l : {l : Submodule F (Fin 4 → F) // Module.finrank F l = 2})
    (π : {π : Submodule F (Fin 4 → F) // Module.finrank F π = 3}) :
    l.1 ≤ π.1 ↔ (kleinLineMap l).1 ≤ (kleinPlaneToGreek π).1.1 :=
  line_le_plane_iff_kleinSpan_le_kleinSpan l.2 π.2

/-- Point-plane incidence transported by `kleinPlaneToGreek` and `kleinPointToLatin`. -/
theorem point_le_plane_iff_not_disjoint_klein
    (P : {P : Submodule F (Fin 4 → F) // Module.finrank F P = 1})
    (π : {π : Submodule F (Fin 4 → F) // Module.finrank F π = 3}) :
    P.1 ≤ π.1 ↔ ¬ Disjoint (kleinPlaneToGreek π).1.1 (kleinPointToLatin P).1.1 :=
  point_le_plane_iff_not_disjoint P.2 π.2

end PlanesAndClassification

section ChamberIsomorphism

variable (F : Type*) [Field F]

/-- The Klein correspondence isomorphism between the chamber opposition graphs of `PG(3, F)` and
`Q⁺(5, F)`. -/
noncomputable def kleinChamberGraphIso :
    pgOppGraph F (Fin 4 → F) ≃g qPlusFiveOppGraph F where
  toFun c :=
    { point := kleinLineMap ⟨c.line, c.finrank_line⟩
      greek := (kleinPlaneToGreek ⟨c.plane, c.finrank_plane⟩).1
      latin := (kleinPointToLatin ⟨c.point, c.finrank_point⟩).1
      isGreek := (kleinPlaneToGreek ⟨c.plane, c.finrank_plane⟩).2
      isLatin := (kleinPointToLatin ⟨c.point, c.finrank_point⟩).2
      point_le_greek := (line_le_plane_iff_kleinLine_le_kleinPlane ⟨c.line, c.finrank_line⟩
        ⟨c.plane, c.finrank_plane⟩).mp c.line_le_plane
      point_le_latin := (point_le_line_iff_kleinLine_le_kleinPoint ⟨c.point, c.finrank_point⟩
        ⟨c.line, c.finrank_line⟩).mp c.point_le_line }
  invFun d :=
    { point := (kleinPointToLatin.symm ⟨d.latin, d.isLatin⟩).1
      line := (kleinLineMap.symm d.point).1
      plane := (kleinPlaneToGreek.symm ⟨d.greek, d.isGreek⟩).1
      finrank_point := (kleinPointToLatin.symm ⟨d.latin, d.isLatin⟩).2
      finrank_line := (kleinLineMap.symm d.point).2
      finrank_plane := (kleinPlaneToGreek.symm ⟨d.greek, d.isGreek⟩).2
      point_le_line := by
        rw [point_le_line_iff_kleinLine_le_kleinPoint, kleinLineMap.apply_symm_apply,
          kleinPointToLatin.apply_symm_apply]; exact d.point_le_latin
      line_le_plane := by
        rw [line_le_plane_iff_kleinLine_le_kleinPlane, kleinLineMap.apply_symm_apply,
          kleinPlaneToGreek.apply_symm_apply]; exact d.point_le_greek }
  left_inv c := by apply PGChamber.ext <;> simp
  right_inv d := QPlusFiveChamber.ext (kleinLineMap.apply_symm_apply d.point)
    (congr_arg Subtype.val (kleinPlaneToGreek.apply_symm_apply ⟨d.greek, d.isGreek⟩))
    (congr_arg Subtype.val (kleinPointToLatin.apply_symm_apply ⟨d.latin, d.isLatin⟩))
  map_rel_iff' := fun {c₁ c₂} ↦ by
    simp only [qPlusFiveOppGraph_adj, pgOppGraph_adj]
    have hline := not_disjoint_iff_qPlusFiveCollinear ⟨c₁.line, c₁.finrank_line⟩
      ⟨c₂.line, c₂.finrank_line⟩
    have h12 := point_le_plane_iff_not_disjoint_klein ⟨c₂.point, c₂.finrank_point⟩
      ⟨c₁.plane, c₁.finrank_plane⟩
    have h21 := point_le_plane_iff_not_disjoint_klein ⟨c₁.point, c₁.finrank_point⟩
      ⟨c₂.plane, c₂.finrank_plane⟩
    change (¬ QPlusFiveCollinear _ _ ∧ Disjoint _ _ ∧ Disjoint _ _) ↔ _
    tauto

/-- Point field of `kleinChamberGraphIso`. -/
@[simp] theorem kleinChamberGraphIso_point (c : PGChamber F (Fin 4 → F)) :
    (kleinChamberGraphIso F c).point = kleinLineMap ⟨c.line, c.finrank_line⟩ := by rfl

/-- Greek plane field of `kleinChamberGraphIso`. -/
@[simp] theorem kleinChamberGraphIso_greek (c : PGChamber F (Fin 4 → F)) :
    (kleinChamberGraphIso F c).greek = (kleinPlaneToGreek ⟨c.plane, c.finrank_plane⟩).1 := by rfl

/-- Latin plane field of `kleinChamberGraphIso`. -/
@[simp] theorem kleinChamberGraphIso_latin (c : PGChamber F (Fin 4 → F)) :
    (kleinChamberGraphIso F c).latin = (kleinPointToLatin ⟨c.point, c.finrank_point⟩).1 := by rfl

/-- Under `kleinChamberGraphIso`, a point star `pgPointStar P` maps to the plane chamber set of
the Latin plane `kleinPointToLatin P`. -/
theorem image_pgPointStar_kleinChamberGraphIso
    (P : {P : Submodule F (Fin 4 → F) // Module.finrank F P = 1}) :
    kleinChamberGraphIso F '' pgPointStar P.1 = qPlusFivePlaneStar (kleinPointToLatin P).1 := by
  ext d; constructor
  · rintro ⟨c, hc, rfl⟩
    rw [mem_pgPointStar] at hc; rw [mem_qPlusFivePlaneStar, kleinChamberGraphIso_point]
    exact (point_le_line_iff_kleinLine_le_kleinPoint P ⟨c.line, c.finrank_line⟩).mp hc
  · intro hd
    refine ⟨(kleinChamberGraphIso F).symm d, ?_, (kleinChamberGraphIso F).apply_symm_apply d⟩
    have hpt := congr_arg QPlusFiveChamber.point ((kleinChamberGraphIso F).apply_symm_apply d)
    rw [kleinChamberGraphIso_point] at hpt
    rw [mem_pgPointStar, point_le_line_iff_kleinLine_le_kleinPoint P
      ⟨((kleinChamberGraphIso F).symm d).line, ((kleinChamberGraphIso F).symm d).finrank_line⟩,
      hpt]
    exact hd

/-- Under `kleinChamberGraphIso`, a plane star `pgPlaneStar π` maps to the plane chamber set of
the Greek plane `kleinPlaneToGreek π`. -/
theorem image_pgPlaneStar_kleinChamberGraphIso
    (π : {π : Submodule F (Fin 4 → F) // Module.finrank F π = 3}) :
    kleinChamberGraphIso F '' pgPlaneStar π.1 = qPlusFivePlaneStar (kleinPlaneToGreek π).1 := by
  ext d; constructor
  · rintro ⟨c, hc, rfl⟩
    rw [mem_pgPlaneStar] at hc; rw [mem_qPlusFivePlaneStar, kleinChamberGraphIso_point]
    exact (line_le_plane_iff_kleinLine_le_kleinPlane ⟨c.line, c.finrank_line⟩ π).mp hc
  · intro hd
    refine ⟨(kleinChamberGraphIso F).symm d, ?_, (kleinChamberGraphIso F).apply_symm_apply d⟩
    have hpt := congr_arg QPlusFiveChamber.point ((kleinChamberGraphIso F).apply_symm_apply d)
    rw [kleinChamberGraphIso_point] at hpt
    rw [mem_pgPlaneStar, line_le_plane_iff_kleinLine_le_kleinPlane
      ⟨((kleinChamberGraphIso F).symm d).line, ((kleinChamberGraphIso F).symm d).finrank_line⟩ π,
      hpt]
    exact hd

/-- Every plane chamber set `qPlusFivePlaneStar W` on `Q⁺(5, F)` is the image under
`kleinChamberGraphIso` of either a point star or a plane star in `PG(3, F)`. -/
theorem exists_pgStar_image_eq_qPlusFivePlaneStar (W : QPlusFivePlane F) :
    (∃ P : Submodule F (Fin 4 → F), Module.finrank F P = 1 ∧
        kleinChamberGraphIso F '' pgPointStar P = qPlusFivePlaneStar W) ∨
      (∃ π : Submodule F (Fin 4 → F), Module.finrank F π = 3 ∧
        kleinChamberGraphIso F '' pgPlaneStar π = qPlusFivePlaneStar W) := by
  rcases exists_point_or_plane_of_qPlusFivePlane W with ⟨P, hP, heq⟩ | ⟨π, hπ, heq⟩
  · refine Or.inl ⟨P, hP, ?_⟩
    have hW : (kleinPointToLatin ⟨P, hP⟩).1 = W := Subtype.ext heq.symm
    rw [← hW]; exact image_pgPointStar_kleinChamberGraphIso F ⟨P, hP⟩
  · refine Or.inr ⟨π, hπ, ?_⟩
    have hW : (kleinPlaneToGreek ⟨π, hπ⟩).1 = W := Subtype.ext heq.symm
    rw [← hW]; exact image_pgPlaneStar_kleinChamberGraphIso F ⟨π, hπ⟩

end ChamberIsomorphism

end Papers.arxiv_2102_06688
