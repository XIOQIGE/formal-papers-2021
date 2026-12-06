module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Geometry and Algebraic Label Characterizations for Scaled Point Set Patterns

This module defines the Euclidean point-set configurations studied in Bernstine and Mizrahi
(`arXiv:2112.14980v1`): axis-parallel squares, axis-parallel full-dimensional hypercubes, general
positively scaled (homothetic) copies of a finite full-dimensional pattern `Q`, and their
rational/integer coordinate embeddings into `EuclideanSpace ℝ (Fin d)`.

## Main definitions

* `embedInt`, `embedRat`, `embedIntSet`, `embedRatSet`: embeddings of integer and rational point
  sets into `EuclideanSpace ℝ (Fin d)`.
* `unitHypercubeVertices`, `unitHypercubeRat`: the `2 ^ d` vertices `{0, 1} ^ d`.
* `IsFullDimensional`, `IsScaledCopy`, `IsAxisParallelHypercube`, `IsAxisParallelSquare`:
  geometric predicates on finite subsets of `EuclideanSpace ℝ (Fin d)`.
* `scaledCopiesIn`, `hypercubesIn`, `squaresIn`: all matching subsets of a finite point set `P`.
* `PatternFrame`: precomputed integer affine frame `(q₀, qVert, mat, scaleDenom)` for a fixed
  full-dimensional rational pattern `Q`, together with its 2-term linear-functional query data.

## Main results

* `IsScaledCopy.unique_scale_translate`: every scaled copy of a pattern with at least two points
  uniquely determines its positive scale factor and translation vector.
* `IsScaledCopy.scale_rat_of_rat`: every scaled copy of a rational pattern inside a rational point
  set has a rational scale factor and rational translation.
* `square_right_query_iff`, `square_left_query_iff`: the `45°` rotation / `√2`-stretch
  `(x, y) ↦ (x + y, y - x)` characterization of axis-parallel square completion queries
  (`main.tex:164, 195, 210–212`).
* `hypercube_query_iff`: the `(x_i ± x_d)` label characterization of `d`-dimensional axis-parallel
  hypercube queries (`main.tex:258–277`).
* `exists_patternFrame`, `patternFrame_nestedFlat_step_iff`, `patternFrame_extra_query_iff`:
  existence of an integer affine frame for any full-dimensional rational pattern `Q` and exact
  equivalence of the nested-flat and 2-term linear-functional queries used in the Word-RAM
  enumeration algorithm.
* `amplified_scaled_copies_step8_drops_triangle`: explicit 16-point counterexample showing that
  deleting all points on short columns in Step 8 of `Amplified-Scaled-Copies-Listing`
  (`main.tex:319`) removes a vertex of a valid right-triangle copy.
-/

public section

namespace Papers.arxiv_2112_14980

/-! ### Embeddings of Integer and Rational Points into Euclidean Space -/

/-- Embed an integer lattice point `Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def embedInt {d : ℕ} (p : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (p i : ℝ))

/-- Embed a rational point `Fin d → ℚ` into `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def embedRat {d : ℕ} (p : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (p i : ℝ))

/-- Embed a finite set of integer points into `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def embedIntSet {d : ℕ} (P : Finset (Fin d → ℤ)) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  P.image embedInt

/-- Embed a finite set of rational points into `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def embedRatSet {d : ℕ} (Q : Finset (Fin d → ℚ)) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  Q.image embedRat

/-- Construct a planar point in `EuclideanSpace ℝ (Fin 2)` from its coordinates. -/
@[expose] def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp] theorem embedInt_apply {d : ℕ} (p : Fin d → ℤ) (i : Fin d) :
    embedInt p i = (p i : ℝ) := rfl

@[simp] theorem embedRat_apply {d : ℕ} (p : Fin d → ℚ) (i : Fin d) :
    embedRat p i = (p i : ℝ) := rfl

@[simp] theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := rfl

@[simp] theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := rfl

theorem embedInt_injective (d : ℕ) : Function.Injective (@embedInt d) := by
  intro p q hpq
  funext i
  have h := congrFun (congrArg WithLp.ofLp hpq) i
  exact Int.cast_injective h

theorem embedRat_injective (d : ℕ) : Function.Injective (@embedRat d) := by
  intro p q hpq
  funext i
  have h := congrFun (congrArg WithLp.ofLp hpq) i
  exact Rat.cast_injective h

theorem card_embedIntSet {d : ℕ} (P : Finset (Fin d → ℤ)) :
    (embedIntSet P).card = P.card :=
  Finset.card_image_of_injective P (embedInt_injective d)

theorem card_embedRatSet {d : ℕ} (Q : Finset (Fin d → ℚ)) :
    (embedRatSet Q).card = Q.card :=
  Finset.card_image_of_injective Q (embedRat_injective d)

theorem mem_embedIntSet_iff {d : ℕ} {P : Finset (Fin d → ℤ)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ embedIntSet P ↔ ∃ p ∈ P, embedInt p = x :=
  Finset.mem_image

theorem mem_embedRatSet_iff {d : ℕ} {Q : Finset (Fin d → ℚ)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ embedRatSet Q ↔ ∃ q ∈ Q, embedRat q = x :=
  Finset.mem_image

theorem embedInt_mem_embedIntSet {d : ℕ} {P : Finset (Fin d → ℤ)} {p : Fin d → ℤ} (hp : p ∈ P) :
    embedInt p ∈ embedIntSet P :=
  Finset.mem_image_of_mem embedInt hp

theorem embedRat_mem_embedRatSet {d : ℕ} {Q : Finset (Fin d → ℚ)} {q : Fin d → ℚ} (hq : q ∈ Q) :
    embedRat q ∈ embedRatSet Q :=
  Finset.mem_image_of_mem embedRat hq

theorem embedIntSet_subset_embedIntSet {d : ℕ} {P₁ P₂ : Finset (Fin d → ℤ)} (h : P₁ ⊆ P₂) :
    embedIntSet P₁ ⊆ embedIntSet P₂ :=
  Finset.image_subset_image h

theorem embedIntSet_image_eq {d : ℕ} {α : Type*} (P : Finset (Fin d → ℤ))
    (f : EuclideanSpace ℝ (Fin d) → α) [DecidableEq α] :
    (embedIntSet P).image f = P.image (f ∘ embedInt) := by
  rw [embedIntSet, Finset.image_image]

theorem embedRatSet_image_eq {d : ℕ} {α : Type*} (Q : Finset (Fin d → ℚ))
    (f : EuclideanSpace ℝ (Fin d) → α) [DecidableEq α] :
    (embedRatSet Q).image f = Q.image (f ∘ embedRat) := by
  rw [embedRatSet, Finset.image_image]

/-! ### Unit Hypercube, Scaled Copies, and Full Dimensionality -/

/-- The `2 ^ d` vertices of the unit hypercube `{0, 1} ^ d` in `Fin d → ℚ`. -/
@[expose] def unitHypercubeRat (d : ℕ) : Finset (Fin d → ℚ) :=
  Finset.univ.image (fun (b : Fin d → Bool) (i : Fin d) ↦ if b i then (1 : ℚ) else 0)

/-- The `2 ^ d` vertices of the unit hypercube `{0, 1} ^ d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def unitHypercubeVertices (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  embedRatSet (unitHypercubeRat d)

theorem unitHypercubeRat_injective (d : ℕ) :
    Function.Injective (fun (b : Fin d → Bool) (i : Fin d) ↦ if b i then (1 : ℚ) else 0) := by
  intro b₁ b₂ h
  funext i
  have hi := congrFun h i
  cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp_all

theorem card_unitHypercubeRat (d : ℕ) : (unitHypercubeRat d).card = 2 ^ d := by
  rw [unitHypercubeRat, Finset.card_image_of_injective _ (unitHypercubeRat_injective d)]
  simp

theorem card_unitHypercubeVertices (d : ℕ) : (unitHypercubeVertices d).card = 2 ^ d := by
  rw [unitHypercubeVertices, card_embedRatSet, card_unitHypercubeRat]

theorem mem_unitHypercubeRat_iff {d : ℕ} {q : Fin d → ℚ} :
    q ∈ unitHypercubeRat d ↔ ∃ b : Fin d → Bool, (fun i ↦ if b i then (1 : ℚ) else 0) = q := by
  simp [unitHypercubeRat]

theorem mem_unitHypercubeVertices_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitHypercubeVertices d ↔
      ∃ b : Fin d → Bool, embedRat (fun i ↦ if b i then (1 : ℚ) else 0) = x := by
  simp [unitHypercubeVertices, embedRatSet, unitHypercubeRat]

/-- A finite point set `Q` in `EuclideanSpace ℝ (Fin d)` has full dimension if its affine span
is the entire space `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def IsFullDimensional {d : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  affineSpan ℝ (Q : Set (EuclideanSpace ℝ (Fin d))) = ⊤

/-- A finite point set `S` is a positively scaled (homothetic) copy of `Q` if `S = c • Q + t`
for some real scalar `c > 0` and translation vector `t`. -/
@[expose] def IsScaledCopy {d : ℕ} (Q S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (c : ℝ) (t : EuclideanSpace ℝ (Fin d)),
    0 < c ∧ S = Q.image (fun q ↦ c • q + t)

/-- A finite point set `S` in `EuclideanSpace ℝ (Fin d)` is an axis-parallel full-dimensional
hypercube if it is a positively scaled copy of `{0, 1} ^ d`. -/
@[expose] def IsAxisParallelHypercube {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsScaledCopy (unitHypercubeVertices d) S

/-- A finite planar point set `S` is an axis-parallel square if it is a `2`-dimensional
axis-parallel hypercube. -/
abbrev IsAxisParallelSquare (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsAxisParallelHypercube S

/-- All positively scaled copies of `Q` contained in a finite point set `P`. -/
noncomputable def scaledCopiesIn {d : ℕ}
    (Q P : Finset (EuclideanSpace ℝ (Fin d))) : Finset (Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact P.powerset.filter (IsScaledCopy Q)

/-- All axis-parallel full-dimensional hypercubes determined by points of `P`. -/
noncomputable def hypercubesIn {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) : Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
  scaledCopiesIn (unitHypercubeVertices d) P

/-- All axis-parallel squares determined by points of a planar point set `P`. -/
noncomputable abbrev squaresIn (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
  hypercubesIn P

theorem mem_scaledCopiesIn_iff {d : ℕ} {Q P S : Finset (EuclideanSpace ℝ (Fin d))} :
    S ∈ scaledCopiesIn Q P ↔ S ⊆ P ∧ IsScaledCopy Q S := by
  classical
  simp [scaledCopiesIn]

theorem mem_hypercubesIn_iff {d : ℕ} {P S : Finset (EuclideanSpace ℝ (Fin d))} :
    S ∈ hypercubesIn P ↔ S ⊆ P ∧ IsAxisParallelHypercube S :=
  mem_scaledCopiesIn_iff

theorem mem_squaresIn_iff {P S : Finset (EuclideanSpace ℝ (Fin 2))} :
    S ∈ squaresIn P ↔ S ⊆ P ∧ IsAxisParallelSquare S :=
  mem_hypercubesIn_iff

theorem isFullDimensional_iff {d : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin d))} :
    IsFullDimensional Q ↔ affineSpan ℝ (Q : Set (EuclideanSpace ℝ (Fin d))) = ⊤ :=
  Iff.rfl

theorem isAxisParallelSquare_iff {S : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsAxisParallelSquare S ↔
      ∃ x y δ : ℝ, 0 < δ ∧
        S = {pt2 x y, pt2 (x + δ) y, pt2 x (y + δ), pt2 (x + δ) (y + δ)} := by
  classical
  constructor
  · rintro ⟨δ, t, hδ, rfl⟩
    refine ⟨t 0, t 1, δ, hδ, ?_⟩
    ext p
    simp only [unitHypercubeVertices, embedRatSet, unitHypercubeRat, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩
      have h0 := b 0
      have h1 := b 1
      cases h0' : b 0 <;> cases h1' : b 1
      · left; ext i; fin_cases i <;> simp [embedRat, pt2, h0', h1']
      · right; right; left; ext i; fin_cases i <;> simp [embedRat, pt2, h0', h1', add_comm]
      · right; left; ext i; fin_cases i <;> simp [embedRat, pt2, h0', h1', add_comm]
      · right; right; right; ext i; fin_cases i <;> simp [embedRat, pt2, h0', h1', add_comm]
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨embedRat (fun _ ↦ 0), ⟨_, ⟨fun _ ↦ false, rfl⟩, rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp [embedRat, pt2]
      · refine ⟨embedRat (fun i ↦ if i = 0 then 1 else 0),
          ⟨_, ⟨fun i ↦ decide (i = 0), by funext i; fin_cases i <;> simp⟩, rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp [embedRat, pt2, add_comm]
      · refine ⟨embedRat (fun i ↦ if i = 1 then 1 else 0),
          ⟨_, ⟨fun i ↦ decide (i = 1), by funext i; fin_cases i <;> simp⟩, rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp [embedRat, pt2, add_comm]
      · refine ⟨embedRat (fun _ ↦ 1), ⟨_, ⟨fun _ ↦ true, rfl⟩, rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp [embedRat, pt2, add_comm]
  · rintro ⟨x, y, δ, hδ, rfl⟩
    refine ⟨δ, pt2 x y, hδ, ?_⟩
    ext p
    simp only [unitHypercubeVertices, embedRatSet, unitHypercubeRat, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨embedRat (fun _ ↦ 0), ⟨_, ⟨fun _ ↦ false, rfl⟩, rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp [embedRat, pt2]
      · refine ⟨embedRat (fun i ↦ if i = 0 then 1 else 0),
          ⟨_, ⟨fun i ↦ decide (i = 0), by funext i; fin_cases i <;> simp⟩, rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp [embedRat, pt2, add_comm]
      · refine ⟨embedRat (fun i ↦ if i = 1 then 1 else 0),
          ⟨_, ⟨fun i ↦ decide (i = 1), by funext i; fin_cases i <;> simp⟩, rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp [embedRat, pt2, add_comm]
      · refine ⟨embedRat (fun _ ↦ 1), ⟨_, ⟨fun _ ↦ true, rfl⟩, rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp [embedRat, pt2, add_comm]
    · rintro ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩
      cases h0' : b 0 <;> cases h1' : b 1
      · left; ext i; fin_cases i <;> simp [embedRat, pt2, h0', h1']
      · right; right; left; ext i; fin_cases i <;> simp [embedRat, pt2, h0', h1', add_comm]
      · right; left; ext i; fin_cases i <;> simp [embedRat, pt2, h0', h1', add_comm]
      · right; right; right; ext i; fin_cases i <;> simp [embedRat, pt2, h0', h1', add_comm]

theorem isFullDimensional_unitHypercubeVertices (d : ℕ) :
    IsFullDimensional (unitHypercubeVertices d) := by
  classical
  rw [IsFullDimensional, eq_top_iff]
  intro x _
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (unitHypercubeVertices d : Set _) := by
    rw [Finset.mem_coe, unitHypercubeVertices, embedRatSet, Finset.mem_image]
    refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · rw [unitHypercubeRat, Finset.mem_image]
      exact ⟨fun _ ↦ false, Finset.mem_univ _, by funext i; simp⟩
    · ext i; simp [embedRat]
  have he : ∀ j : Fin d,
      WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ)) ∈
        (unitHypercubeVertices d : Set _) := by
    intro j
    rw [Finset.mem_coe, unitHypercubeVertices, embedRatSet, Finset.mem_image]
    refine ⟨fun i ↦ if i = j then 1 else 0, ?_, ?_⟩
    · rw [unitHypercubeRat, Finset.mem_image]
      exact ⟨fun i ↦ decide (i = j), Finset.mem_univ _,
        by funext i; by_cases h : i = j <;> simp [h]⟩
    · ext i; by_cases h : i = j <;> simp [embedRat, h]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈
      affineSpan ℝ (unitHypercubeVertices d : Set _) :=
    subset_affineSpan ℝ _ h0
  have hv_mem : ∀ j : Fin d,
      WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ)) ∈
        (affineSpan ℝ (unitHypercubeVertices d : Set (EuclideanSpace ℝ (Fin d)))).direction := by
    intro j
    have hj := subset_affineSpan ℝ (unitHypercubeVertices d : Set (EuclideanSpace ℝ (Fin d))) (he j)
    simpa only [vsub_eq_sub, sub_zero] using AffineSubspace.vsub_mem_direction hj h0_mem
  have hx_dir : x ∈
      (affineSpan ℝ (unitHypercubeVertices d : Set (EuclideanSpace ℝ (Fin d)))).direction := by
    have hx_eq : x = ∑ j : Fin d, x j • WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ)) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (x j) (hv_mem j)
  simpa only [vadd_eq_add, add_zero] using AffineSubspace.vadd_mem_of_mem_direction hx_dir h0_mem

/-! ### Uniqueness and Rationality of Homothety Parameters -/

private theorem homothety_injective {d : ℕ} {c : ℝ} (hc : 0 < c)
    (t : EuclideanSpace ℝ (Fin d)) :
    Function.Injective (fun q : EuclideanSpace ℝ (Fin d) ↦ c • q + t) := by
  intro q₁ q₂ h
  have h1 : c • q₁ = c • q₂ := add_right_cancel h
  exact smul_right_injective (EuclideanSpace ℝ (Fin d)) hc.ne' h1

private theorem sup'_homothety_coord {d : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hne : Q.Nonempty) {c : ℝ} (hc : 0 < c) (t : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (Q.image (fun q ↦ c • q + t)).sup' (hne.image _) (fun p ↦ p i) =
      c * Q.sup' hne (fun q ↦ q i) + t i := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hle : q i ≤ Q.sup' hne (fun q ↦ q i) := Finset.le_sup' (f := fun q ↦ q i) hq
    change c * q i + t i ≤ c * Q.sup' hne (fun q ↦ q i) + t i
    nlinarith
  · obtain ⟨q, hq, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun q ↦ q i)
    rw [hmax]
    have hmem : c • q + t ∈ Q.image (fun q ↦ c • q + t) := Finset.mem_image_of_mem _ hq
    exact Finset.le_sup' (f := fun p ↦ p i) hmem

private theorem inf'_homothety_coord {d : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hne : Q.Nonempty) {c : ℝ} (hc : 0 < c) (t : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (Q.image (fun q ↦ c • q + t)).inf' (hne.image _) (fun p ↦ p i) =
      c * Q.inf' hne (fun q ↦ q i) + t i := by
  apply le_antisymm
  · obtain ⟨q, hq, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun q ↦ q i)
    rw [hmin]
    have hmem : c • q + t ∈ Q.image (fun q ↦ c • q + t) := Finset.mem_image_of_mem _ hq
    exact Finset.inf'_le (f := fun p ↦ p i) hmem
  · rw [Finset.le_inf'_iff]
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hle : Q.inf' hne (fun q ↦ q i) ≤ q i := Finset.inf'_le (f := fun q ↦ q i) hq
    change c * Q.inf' hne (fun q ↦ q i) + t i ≤ c * q i + t i
    nlinarith

/-- Any two positive homotheties mapping a pattern `Q` with at least two points to the same
image set must have identical scale factor and translation vector. -/
theorem IsScaledCopy.unique_scale_translate {d : ℕ}
    {Q : Finset (EuclideanSpace ℝ (Fin d))} (hQ : 2 ≤ Q.card)
    {c₁ c₂ : ℝ} {t₁ t₂ : EuclideanSpace ℝ (Fin d)} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (heq : Q.image (fun q ↦ c₁ • q + t₁) = Q.image (fun q ↦ c₂ • q + t₂)) :
    c₁ = c₂ ∧ t₁ = t₂ := by
  have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q₁, hq₁, q₂, hq₂, hqne⟩ := Finset.one_lt_card.mp (by omega : 1 < Q.card)
  have hex : ∃ i : Fin d, q₁ i ≠ q₂ i := by
    by_contra hall
    push Not at hall
    exact hqne (by ext i; exact hall i)
  obtain ⟨i, hi⟩ := hex
  have hlt : Q.inf' hne (fun q ↦ q i) < Q.sup' hne (fun q ↦ q i) := by
    have hle₁ := Finset.inf'_le (f := fun q ↦ q i) hq₁
    have hle₂ := Finset.inf'_le (f := fun q ↦ q i) hq₂
    have hge₁ := Finset.le_sup' (f := fun q ↦ q i) hq₁
    have hge₂ := Finset.le_sup' (f := fun q ↦ q i) hq₂
    rcases lt_or_gt_of_ne hi with h | h <;> linarith
  have hsup_i : c₁ * Q.sup' hne (fun q ↦ q i) + t₁ i = c₂ * Q.sup' hne (fun q ↦ q i) + t₂ i := by
    rw [← sup'_homothety_coord Q hne hc₁ t₁ i, ← sup'_homothety_coord Q hne hc₂ t₂ i]
    congr 1
  have hinf_i : c₁ * Q.inf' hne (fun q ↦ q i) + t₁ i = c₂ * Q.inf' hne (fun q ↦ q i) + t₂ i := by
    rw [← inf'_homothety_coord Q hne hc₁ t₁ i, ← inf'_homothety_coord Q hne hc₂ t₂ i]
    congr 1
  have hc : c₁ = c₂ := by nlinarith
  refine ⟨hc, ?_⟩
  ext j
  have hsup_j : c₁ * Q.sup' hne (fun q ↦ q j) + t₁ j = c₂ * Q.sup' hne (fun q ↦ q j) + t₂ j := by
    rw [← sup'_homothety_coord Q hne hc₁ t₁ j, ← sup'_homothety_coord Q hne hc₂ t₂ j]
    congr 1
  subst hc
  linarith

/-- Every positively scaled copy of a rational pattern `Q` (with at least two points) inside a
rational point set has rational scale factor and rational translation vector. -/
theorem IsScaledCopy.scale_rat_of_rat {d : ℕ}
    {Q₀ : Finset (Fin d → ℚ)} (hQ₀ : 2 ≤ Q₀.card)
    {P₀ : Finset (Fin d → ℤ)} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hSP : S ⊆ embedIntSet P₀)
    {c : ℝ} {t : EuclideanSpace ℝ (Fin d)} (hc : 0 < c)
    (hS : S = (embedRatSet Q₀).image (fun q ↦ c • q + t)) :
    ∃ (cq : ℚ) (tq : Fin d → ℚ), 0 < cq ∧ c = (cq : ℝ) ∧ t = embedRat tq := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hqne⟩ := Finset.one_lt_card.mp (by omega : 1 < Q₀.card)
  have hex : ∃ i : Fin d, q₁ i ≠ q₂ i := by
    by_contra hall
    push Not at hall
    exact hqne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hm₁ : c • embedRat q₁ + t ∈ embedIntSet P₀ :=
    hSP (hS ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq₁))
  have hm₂ : c • embedRat q₂ + t ∈ embedIntSet P₀ :=
    hSP (hS ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq₂))
  rcases Finset.mem_image.mp hm₁ with ⟨p₁, _, hp₁⟩
  rcases Finset.mem_image.mp hm₂ with ⟨p₂, _, hp₂⟩
  have heq₁ : ∀ j, c * (q₁ j : ℝ) + t j = (p₁ j : ℝ) := fun j ↦ by
    simpa [embedInt, embedRat] using (congrFun (congrArg WithLp.ofLp hp₁) j).symm
  have heq₂ : ∀ j, c * (q₂ j : ℝ) + t j = (p₂ j : ℝ) := fun j ↦ by
    simpa [embedInt, embedRat] using (congrFun (congrArg WithLp.ofLp hp₂) j).symm
  let cq : ℚ := ((p₁ i : ℚ) - (p₂ i : ℚ)) / (q₁ i - q₂ i)
  have hdiff_ne : (q₁ i - q₂ i : ℝ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hi
  have hc_eq : c = (cq : ℝ) := by
    have hsub : c * ((q₁ i : ℝ) - (q₂ i : ℝ)) = (p₁ i : ℝ) - (p₂ i : ℝ) := by
      linarith [heq₁ i, heq₂ i]
    have hdiv : c = ((p₁ i : ℝ) - (p₂ i : ℝ)) / ((q₁ i : ℝ) - (q₂ i : ℝ)) :=
      eq_div_of_mul_eq hdiff_ne hsub
    rw [hdiv]
    simp [cq]
  have hcq_pos : 0 < cq := by
    exact_mod_cast hc_eq ▸ hc
  let tq : Fin d → ℚ := fun j ↦ (p₁ j : ℚ) - cq * q₁ j
  refine ⟨cq, tq, hcq_pos, hc_eq, ?_⟩
  ext j
  simp only [embedRat_apply, tq, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast]
  have h1 := heq₁ j
  rw [hc_eq] at h1
  linarith

/-- Positive homothety (`IsScaledCopy`) is symmetric. -/
theorem IsScaledCopy.symm {d : ℕ} {Q S : Finset (EuclideanSpace ℝ (Fin d))}
    (h : IsScaledCopy Q S) : IsScaledCopy S Q := by
  obtain ⟨c, t, hc, rfl⟩ := h
  refine ⟨c⁻¹, -(c⁻¹ • t), inv_pos.mpr hc, ?_⟩
  ext q
  simp only [Finset.mem_image]
  constructor
  · intro hq
    refine ⟨c • q + t, ⟨q, hq, rfl⟩, ?_⟩
    rw [smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, add_neg_cancel_right]
  · rintro ⟨_, ⟨q', hq', rfl⟩, rfl⟩
    rwa [smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, add_neg_cancel_right]

/-- Positive homothety (`IsScaledCopy`) is transitive. -/
theorem IsScaledCopy.trans {d : ℕ} {Q₁ Q₂ Q₃ : Finset (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsScaledCopy Q₁ Q₂) (h₂ : IsScaledCopy Q₂ Q₃) : IsScaledCopy Q₁ Q₃ := by
  obtain ⟨c₁, t₁, hc₁, rfl⟩ := h₁
  obtain ⟨c₂, t₂, hc₂, rfl⟩ := h₂
  refine ⟨c₂ * c₁, c₂ • t₁ + t₂, mul_pos hc₂ hc₁, ?_⟩
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨q, hq, ?_⟩
    rw [smul_add, smul_smul, add_assoc]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨c₁ • q + t₁, ⟨q, hq, rfl⟩, ?_⟩
    rw [smul_add, smul_smul, add_assoc]

/-- Positively scaled copies have equal cardinality. -/
theorem IsScaledCopy.card_eq {d : ℕ} {Q S : Finset (EuclideanSpace ℝ (Fin d))}
    (h : IsScaledCopy Q S) : S.card = Q.card := by
  obtain ⟨c, t, hc, rfl⟩ := h
  exact Finset.card_image_of_injective Q (homothety_injective hc t)

/-- Positive homothety preserves full dimensionality. -/
theorem IsScaledCopy.isFullDimensional {d : ℕ} {Q S : Finset (EuclideanSpace ℝ (Fin d))}
    (hQS : IsScaledCopy Q S) (hQ : IsFullDimensional Q) : IsFullDimensional S := by
  obtain ⟨c, t, hc, rfl⟩ := hQS
  rw [isFullDimensional_iff, eq_top_iff] at hQ ⊢
  intro x _
  let f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun q ↦ c • q + t
      linear := c • LinearMap.id
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_add]
        abel }
  have hmem : c⁻¹ • x + -(c⁻¹ • t) ∈ affineSpan ℝ (Q : Set (EuclideanSpace ℝ (Fin d))) :=
    hQ (Set.mem_univ _)
  have hmap : f (c⁻¹ • x + -(c⁻¹ • t)) ∈
      (affineSpan ℝ (Q : Set (EuclideanSpace ℝ (Fin d)))).map f :=
    AffineSubspace.mem_map.mpr ⟨_, hmem, rfl⟩
  rw [AffineSubspace.map_span] at hmap
  have himg : f '' (Q : Set (EuclideanSpace ℝ (Fin d))) =
      ((Q.image (fun q ↦ c • q + t) : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Finset.coe_image]
    rfl
  rw [himg] at hmap
  have hfx : f (c⁻¹ • x + -(c⁻¹ • t)) = x := by
    simp [f, smul_add, smul_smul, hc.ne']
  rwa [hfx] at hmap

/-- Homothetic patterns determine the exact same scaled copies in any point set `P`. -/
theorem scaledCopiesIn_eq_of_isScaledCopy {d : ℕ}
    {Q₁ Q₂ P : Finset (EuclideanSpace ℝ (Fin d))}
    (h : IsScaledCopy Q₁ Q₂) :
    scaledCopiesIn Q₂ P = scaledCopiesIn Q₁ P := by
  ext S
  simp only [mem_scaledCopiesIn_iff]
  exact ⟨fun ⟨hs, h2⟩ ↦ ⟨hs, h.trans h2⟩, fun ⟨hs, h1⟩ ↦ ⟨hs, h.symm.trans h1⟩⟩

/-- A pattern `Q ⊂ ℝ ^ d` not homothetic to any rational pattern has no scaled copies in any
integer point set `P ⊂ ℤ ^ d`. -/
theorem scaledCopiesIn_eq_empty_of_not_rat {d : ℕ}
    {Q : Finset (EuclideanSpace ℝ (Fin d))}
    (hnot : ¬ ∃ Q₀ : Finset (Fin d → ℚ), IsScaledCopy (embedRatSet Q₀) Q)
    (P : Finset (Fin d → ℤ)) :
    scaledCopiesIn Q (embedIntSet P) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [mem_scaledCopiesIn_iff] at hS
  rcases hS with ⟨hsub, hQS⟩
  let S₀ : Finset (Fin d → ℚ) :=
    (P.filter (fun p ↦ embedInt p ∈ S)).image (fun p i ↦ (p i : ℚ))
  have hS_eq : embedRatSet S₀ = S := by
    ext x
    simp only [embedRatSet, S₀, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨p, ⟨_, hpS⟩, rfl⟩, rfl⟩
      convert hpS using 1
      ext i; simp [embedRat, embedInt]
    · intro hx
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp (hsub hx)
      refine ⟨fun i ↦ (p i : ℚ), ⟨p, ⟨hpP, hx⟩, rfl⟩, ?_⟩
      ext i; simp [embedRat, embedInt]
  exact hnot ⟨S₀, hS_eq ▸ hQS.symm⟩

/-! ### Algebraic Label Characterizations (Sections 2 and 3) -/

/-- Exact `(y, x + y)` and `(y, y - x)` characterization of the two vertices complementing a
vertical edge `(p₁, p₂)` to an axis-parallel square on the right (`main.tex:195, 210–212`). -/
theorem square_right_query_iff (x y₁ y₂ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin 2)) :
    let δ := y₂ - y₁
    (q₁ = pt2 (x + δ) y₁ ∧ q₂ = pt2 (x + δ) y₂) ↔
      (q₁ 1 = y₁ ∧ q₁ 0 + q₁ 1 = x + y₂) ∧
      (q₂ 1 = y₂ ∧ q₂ 1 - q₂ 0 = y₁ - x) := by
  intro δ
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;> simp [pt2, δ] <;> ring
  · rintro ⟨⟨h1y, h1s⟩, ⟨h2y, h2d⟩⟩
    constructor <;> ext i <;> fin_cases i <;> simp [pt2, δ] <;> linarith

/-- Exact `(y, y - x)` and `(y, x + y)` characterization of the two vertices complementing a
vertical edge `(p₁, p₂)` to an axis-parallel square on the left (`main.tex:195, 210–212`). -/
theorem square_left_query_iff (x y₁ y₂ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin 2)) :
    let δ := y₂ - y₁
    (q₁ = pt2 (x - δ) y₁ ∧ q₂ = pt2 (x - δ) y₂) ↔
      (q₁ 1 = y₁ ∧ q₁ 1 - q₁ 0 = y₂ - x) ∧
      (q₂ 1 = y₂ ∧ q₂ 0 + q₂ 1 = x + y₁) := by
  intro δ
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;> simp [pt2, δ] <;> ring
  · rintro ⟨⟨h1y, h1d⟩, ⟨h2y, h2s⟩⟩
    constructor <;> ext i <;> fin_cases i <;> simp [pt2, δ] <;> linarith

/-- Exact `(x_i ± x_k)` label characterization of any vertex of a `d`-dimensional axis-parallel
hypercube determined by an axis-`k` edge `(t, r)` and sign vector `s : Fin d → ℤ`,
matching `main.tex:258–277`. -/
theorem hypercube_query_iff {d : ℕ} (k : Fin d) (t r v : EuclideanSpace ℝ (Fin d))
    (halign : ∀ i ≠ k, t i = r i) (s : Fin d → ℤ) (b : Bool) :
    let δ := r k - t k
    (∀ i : Fin d, v i = if i = k then (if b then r k else t k) else t i + (s i : ℝ) * δ) ↔
      v k = (if b then r k else t k) ∧
      ∀ i ≠ k,
        if b then v i - (s i : ℝ) * v k = t i - (s i : ℝ) * t k
        else v i + (s i : ℝ) * v k = r i + (s i : ℝ) * r k := by
  intro δ
  constructor
  · intro hv
    refine ⟨by simpa using hv k, fun i hi ↦ ?_⟩
    have hvi := hv i
    have hvk := hv k
    have htr := halign i hi
    simp only [hi, ↓reduceIte] at hvi
    simp only [↓reduceIte] at hvk
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hvk ⊢ <;> rw [hvi, hvk, htr] <;>
      simp only [δ] <;> ring
  · rintro ⟨hvk, hrest⟩ i
    by_cases hi : i = k
    · subst hi; simp [hvk]
    · have hri := hrest i hi
      have htr := halign i hi
      simp only [hi, ↓reduceIte]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hvk hri <;>
        rw [hvk] at hri <;> simp only [δ] <;> linarith

/-! ### Integer Affine Frame and Nested-Flat Linear Functionals for General Patterns -/

/-- Precomputed integer affine frame for a fixed full-dimensional rational pattern `Q` in `ℝ ^ d`.
After clearing denominators of `Q` by `denomQ > 0` to obtain integer points `pointsZ`, we pick
`d + 1` affinely independent vertices `q₀` and `qVert 0, …, qVert (d - 1)` in `pointsZ` and let
`mat` be the signed adjugate of `[qVert 0 - q₀ | … | qVert (d - 1) - q₀]` with determinant sign
chosen so `scaleDenom = |det| > 0` and `mat *ᵥ (qVert j - q₀) = scaleDenom • e_j`. -/
structure PatternFrame (d : ℕ) (Q : Finset (Fin d → ℚ)) where
  /-- Common positive integer denominator clearing all coordinates of `Q`. -/
  denomQ : ℕ
  /-- Positivity of `denomQ`. -/
  denomQ_pos : 0 < denomQ
  /-- Denominator-cleared integer pattern points `denomQ • Q ⊆ ℤ ^ d`. -/
  pointsZ : Finset (Fin d → ℤ)
  /-- Exact correspondence `pointsZ = denomQ • Q`. -/
  pointsZ_spec :
    embedIntSet pointsZ = (embedRatSet Q).image (fun q ↦ (denomQ : ℝ) • q)
  /-- Origin vertex `q₀ ∈ pointsZ` of the chosen `d`-simplex. -/
  q₀ : Fin d → ℤ
  /-- Membership of `q₀` in `pointsZ`. -/
  q₀_mem : q₀ ∈ pointsZ
  /-- Remaining `d` vertices `qVert j ∈ pointsZ` of the chosen `d`-simplex. -/
  qVert : Fin d → (Fin d → ℤ)
  /-- Membership of each `qVert j` in `pointsZ`. -/
  qVert_mem : ∀ j : Fin d, qVert j ∈ pointsZ
  /-- Signed adjugate integer matrix `A ∈ M_d(ℤ)` sending `qVert j - q₀` to `scaleDenom • e_j`. -/
  mat : Matrix (Fin d) (Fin d) ℤ
  /-- Positive integer determinant magnitude `Δ = |det([qVert j - q₀])| > 0`. -/
  scaleDenom : ℕ
  /-- Positivity of `scaleDenom`. -/
  scaleDenom_pos : 0 < scaleDenom
  /-- Core matrix identity: `mat *ᵥ (qVert j - q₀) = scaleDenom • Pi.single j 1`. -/
  mat_mulVec_basis :
    ∀ j : Fin d,
      mat.mulVec (fun i ↦ qVert j i - q₀ i) = fun i ↦ if i = j then (scaleDenom : ℤ) else 0
  /-- `mat` is invertible over `ℚ` (in fact `mat.det ≠ 0`). -/
  mat_det_ne_zero : mat.det ≠ 0

/-- Linear coordinate transform `p ↦ mat *ᵥ p` applied to an integer point. -/
@[expose] def PatternFrame.transform {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (F : PatternFrame d Q) (p : Fin d → ℤ) : Fin d → ℤ :=
  F.mat.mulVec p

/-- Transformed pattern offset `q̃ = mat *ᵥ (q - q₀) ∈ ℤ ^ d`. -/
@[expose] def PatternFrame.offsetZ {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (F : PatternFrame d Q) (q : Fin d → ℤ) : Fin d → ℤ :=
  F.mat.mulVec (fun i ↦ q i - F.q₀ i)

/-- Prefix coordinate sum `σ_k(y) = ∑_{i < k} y_i` (for `k ≤ d`). -/
@[expose] def prefixSum {d : ℕ} (k : ℕ) (y : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, if i.val < k then y i else 0

theorem PatternFrame.transform_apply {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (F : PatternFrame d Q) (p : Fin d → ℤ) (j : Fin d) :
    F.transform p j = F.mat.mulVec p j := rfl

theorem PatternFrame.offsetZ_apply {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (F : PatternFrame d Q) (q : Fin d → ℤ) (j : Fin d) :
    F.offsetZ q j = F.mat.mulVec (fun i ↦ q i - F.q₀ i) j := rfl

theorem prefixSum_eq_sum {d : ℕ} (k : ℕ) (y : Fin d → ℤ) :
    prefixSum k y = ∑ i : Fin d, if i.val < k then y i else 0 := rfl

theorem PatternFrame.transform_injective {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (F : PatternFrame d Q) : Function.Injective F.transform := by
  intro p₁ p₂ h
  have hq : (F.mat.map (Int.castRingHom ℚ)).mulVec (fun i ↦ (p₁ i : ℚ)) =
      (F.mat.map (Int.castRingHom ℚ)).mulVec (fun i ↦ (p₂ i : ℚ)) := by
    funext i
    have hi := congrFun h i
    have hcast : (((F.mat.mulVec p₁) i : ℤ) : ℚ) = (((F.mat.mulVec p₂) i : ℤ) : ℚ) :=
      congrArg Int.cast hi
    simpa [Matrix.mulVec, dotProduct] using hcast
  have hdet : (F.mat.map (Int.castRingHom ℚ)).det ≠ 0 := by
    have hmap : (F.mat.map (Int.castRingHom ℚ)).det = (Int.castRingHom ℚ) F.mat.det := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) F.mat).symm
    rw [hmap]
    exact Int.cast_ne_zero.mpr F.mat_det_ne_zero
  have hunit : IsUnit (F.mat.map (Int.castRingHom ℚ)) :=
    Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj := Matrix.mulVec_injective_of_isUnit hunit hq
  funext i
  exact Int.cast_injective (congrFun hinj i)

theorem prefixSum_succ {d : ℕ} {k : ℕ} (hk : k < d) (y : Fin d → ℤ) :
    prefixSum (k + 1) y = prefixSum k y + y ⟨k, hk⟩ := by
  unfold prefixSum
  have hsplit : ∀ i : Fin d,
      (if i.val < k + 1 then y i else 0) =
        (if i.val < k then y i else 0) + (if i = ⟨k, hk⟩ then y i else 0) := by
    intro i
    by_cases h1 : i.val < k
    · have hne : i ≠ ⟨k, hk⟩ := fun heq ↦ by
        have := congrArg Fin.val heq
        dsimp only at this; omega
      have h2 : i.val < k + 1 := by omega
      simp [h1, h2, hne]
    · by_cases h2 : i.val = k
      · have heq : i = ⟨k, hk⟩ := Fin.ext h2
        simp [heq]
      · have hne : i ≠ ⟨k, hk⟩ := fun heq ↦ by
          have := congrArg Fin.val heq
          dsimp only at this; omega
        have h3 : ¬ i.val < k + 1 := by omega
        simp [h1, h3, hne]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

theorem prefixSum_zero {d : ℕ} (y : Fin d → ℤ) : prefixSum 0 y = 0 := by
  simp [prefixSum]

theorem prefixSum_one {d : ℕ} (hd : 0 < d) (y : Fin d → ℤ) :
    prefixSum 1 y = y ⟨0, hd⟩ := by
  rw [prefixSum_succ hd, prefixSum_zero, zero_add]

/-- Every full-dimensional finite rational pattern `Q` in `ℝ ^ d` admits a `PatternFrame`. -/
theorem exists_patternFrame {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (hQ : IsFullDimensional (embedRatSet Q)) : Nonempty (PatternFrame d Q) := by
  classical
  -- Step 1: Clear all denominators of `Q`.
  let D : ℕ := ∏ q ∈ Q, ∏ i : Fin d, (q i).den
  have hD_pos : 0 < D := by
    apply Finset.prod_pos
    intro q _
    apply Finset.prod_pos
    intro i _
    exact (q i).pos
  have hdvd : ∀ q ∈ Q, ∀ i : Fin d, (q i).den ∣ D := by
    intro q hq i
    exact dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin d ↦ (q j).den) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem (fun r ↦ ∏ j : Fin d, (r j).den) hq)
  let scalePt : (Fin d → ℚ) → (Fin d → ℤ) := fun q i ↦
    (q i).num * ((D / (q i).den : ℕ) : ℤ)
  have hscale_cast : ∀ q ∈ Q, ∀ i : Fin d, (scalePt q i : ℝ) = (D : ℝ) * (q i : ℝ) := by
    intro q hq i
    have hmul : ((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd q hq i)
    have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).pos.ne'
    have hq_rat : (scalePt q i : ℚ) = (D : ℚ) * q i := by
      have hnum : q i = ((q i).num : ℚ) / ((q i).den : ℚ) := (Rat.num_div_den (q i)).symm
      rw [hnum]
      simp only [scalePt, Int.cast_mul, Int.cast_natCast]
      field_simp [hden_ne]
      rw [mul_assoc, hmul, mul_comm]
    exact_mod_cast hq_rat
  let pointsZ : Finset (Fin d → ℤ) := Q.image scalePt
  have hpointsZ_spec : embedIntSet pointsZ = (embedRatSet Q).image (fun q ↦ (D : ℝ) • q) := by
    ext x
    simp only [embedIntSet, pointsZ, embedRatSet, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨embedRat q, ⟨q, hq, rfl⟩, ?_⟩
      ext i
      simpa [embedInt, embedRat] using (hscale_cast q hq i).symm
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨scalePt q, ⟨q, hq, rfl⟩, ?_⟩
      ext i
      simpa [embedInt, embedRat] using hscale_cast q hq i
  -- Step 2: `pointsZ` also has full affine span in `ℝ ^ d`.
  have hneQ : Q.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have htop := hQ
    rw [hempty, IsFullDimensional] at htop
    simp [embedRatSet] at htop
  obtain ⟨q₀_rat, hq₀_rat⟩ := hneQ
  let q₀ : Fin d → ℤ := scalePt q₀_rat
  have hq₀_mem : q₀ ∈ pointsZ := Finset.mem_image_of_mem scalePt hq₀_rat
  -- The difference vectors `{q - q₀ | q ∈ pointsZ}` span `Fin d → ℝ` (and hence `Fin d → ℚ`).
  let diffSetR : Set (Fin d → ℝ) :=
    (fun q : Fin d → ℤ ↦ fun i : Fin d ↦ ((q i - q₀ i : ℤ) : ℝ)) '' (pointsZ : Set _)
  have hspanR : Submodule.span ℝ diffSetR = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hdir_top :
        (affineSpan ℝ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin d)))).direction = ⊤ := by
      rw [hQ]; simp
    have hv_dir : WithLp.toLp 2 ((D : ℝ)⁻¹ • v) ∈
        (affineSpan ℝ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin d)))).direction := by
      rw [hdir_top]; trivial
    rw [direction_affineSpan] at hv_dir
    -- Every element of `vectorSpan ℝ (embedRatSet Q)` is a linear combination of `x - q₀_rat`.
    have hv_span : WithLp.toLp 2 v ∈
        Submodule.span ℝ ((fun q : Fin d → ℤ ↦ embedInt q - embedInt q₀) '' (pointsZ : Set _)) := by
      have hscale_dir : WithLp.toLp 2 v ∈
          vectorSpan ℝ (embedIntSet pointsZ : Set (EuclideanSpace ℝ (Fin d))) := by
        have hsub : WithLp.toLp 2 v = (D : ℝ) • WithLp.toLp 2 ((D : ℝ)⁻¹ • v) := by
          ext i; simp [hD_ne]
        rw [hsub]
        have hmem_map : (D : ℝ) • WithLp.toLp 2 ((D : ℝ)⁻¹ • v) ∈
            (vectorSpan ℝ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin d)))).map
              (LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin d)) (D : ℝ)) :=
          Submodule.mem_map_of_mem hv_dir
        have hmap_eq : (vectorSpan ℝ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin d)))).map
            (LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin d)) (D : ℝ)) =
            vectorSpan ℝ (embedIntSet pointsZ : Set (EuclideanSpace ℝ (Fin d))) := by
          have hco : (embedIntSet pointsZ : Set (EuclideanSpace ℝ (Fin d))) =
              (fun q : EuclideanSpace ℝ (Fin d) ↦ (D : ℝ) • q) ''
                (embedRatSet Q : Set (EuclideanSpace ℝ (Fin d))) := by
            rw [hpointsZ_spec, Finset.coe_image]
          rw [hco]
          have hlin := AffineMap.map_vectorSpan
            (s := (embedRatSet Q : Set (EuclideanSpace ℝ (Fin d))))
            (LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin d)) (D : ℝ)).toAffineMap
          have hfn : (⇑((LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin d)) (D : ℝ)).toAffineMap)) =
              (fun q : EuclideanSpace ℝ (Fin d) ↦ (D : ℝ) • q) := by
            funext q; rfl
          rw [hfn] at hlin
          exact hlin
        rw [← hmap_eq]
        exact hmem_map
      rw [vectorSpan_def] at hscale_dir
      refine Submodule.span_le.mpr ?_ hscale_dir
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨pa, hpa, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨pb, hpb, rfl⟩
      have h1 : embedInt pa - embedInt q₀ ∈
          Submodule.span ℝ ((fun q : Fin d → ℤ ↦ embedInt q - embedInt q₀) '' (pointsZ : Set _)) :=
        Submodule.subset_span ⟨pa, Finset.mem_coe.mpr hpa, rfl⟩
      have h2 : embedInt pb - embedInt q₀ ∈
          Submodule.span ℝ ((fun q : Fin d → ℤ ↦ embedInt q - embedInt q₀) '' (pointsZ : Set _)) :=
        Submodule.subset_span ⟨pb, Finset.mem_coe.mpr hpb, rfl⟩
      have heq : embedInt pa -ᵥ embedInt pb =
          (embedInt pa - embedInt q₀) - (embedInt pb - embedInt q₀) := by
        simp [vsub_eq_sub]
      change embedInt pa -ᵥ embedInt pb ∈ _
      rw [heq]
      exact Submodule.sub_mem _ h1 h2
    -- Map `hv_span` through `WithLp.linearEquiv 2 ℝ (Fin d → ℝ)`.
    let eLp := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
    have hmap := Submodule.mem_map_of_mem (f := eLp.toLinearMap) hv_span
    rw [Submodule.map_span] at hmap
    have hset : eLp.toLinearMap ''
        ((fun q : Fin d → ℤ ↦ embedInt q - embedInt q₀) '' (pointsZ : Set _)) = diffSetR := by
      ext w
      simp only [Set.mem_image, diffSetR]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨q, hq, by funext i; simp [eLp, embedInt]⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨embedInt q - embedInt q₀, ⟨q, hq, rfl⟩, by funext i; simp [eLp, embedInt]⟩
    rw [hset] at hmap
    exact hmap
  -- Step 3: Extract a basis of `Fin d → ℝ` consisting of `d` elements of `diffSetR`.
  have hcard_fin : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent ℝ diffSetR
  rw [hspanR] at hs_span
  let b := Module.Basis.mk hs_indep (le_of_eq (by rw [Subtype.range_coe, hs_span]))
  have hs_fin : s.Finite := by
    have hfin := Module.Finite.finite_basis b
    exact Set.finite_coe_iff.mp hfin
  have hs_card : Nat.card s = d := by
    have h1 : Module.finrank ℝ (Fin d → ℝ) = Nat.card s := Module.finrank_eq_nat_card_basis b
    rw [hcard_fin] at h1
    exact h1.symm
  have hequiv : Fin d ≃ s := by
    have : Finite s := Set.finite_coe_iff.mpr hs_fin
    exact (Finite.equivFinOfCardEq hs_card).symm
  let choosePt : s → Fin d → ℤ := fun x ↦ (hs_sub x.2).choose
  have hchoose_mem : ∀ x : s, choosePt x ∈ pointsZ := fun x ↦
    Finset.mem_coe.mp (hs_sub x.2).choose_spec.1
  have hchoose_eq : ∀ x : s,
      (fun i : Fin d ↦ ((choosePt x i - q₀ i : ℤ) : ℝ)) = x.1 := fun x ↦
    (hs_sub x.2).choose_spec.2
  let qVert : Fin d → (Fin d → ℤ) := fun j ↦ choosePt (hequiv j)
  let M : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j ↦ qVert j i - q₀ i
  have hMR_det : (M.map (Int.castRingHom ℝ)).det ≠ 0 := by
    have hli :
        LinearIndependent ℝ (fun j : Fin d ↦ fun i : Fin d ↦ ((qVert j i - q₀ i : ℤ) : ℝ)) := by
      have hcomp := hs_indep.comp hequiv hequiv.injective
      convert hcomp using 1
      funext j
      exact hchoose_eq (hequiv j)
    have hli_col :
        LinearIndependent ℝ (fun j : Fin d ↦ (M.map (Int.castRingHom ℝ)).transpose j) := by
      have heq_f : (fun j : Fin d ↦ (M.map (Int.castRingHom ℝ)).transpose j) =
          (fun j : Fin d ↦ fun i : Fin d ↦ ((qVert j i - q₀ i : ℤ) : ℝ)) := by
        funext j i
        simp [M]
      rw [heq_f]
      exact hli
    have hunitT : IsUnit (M.map (Int.castRingHom ℝ)).transpose :=
      Matrix.linearIndependent_row_iff_isUnit.mp hli_col
    have hdetT : (M.map (Int.castRingHom ℝ)).transpose.det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _ |>.mp hunitT).ne_zero
    rwa [Matrix.det_transpose] at hdetT
  have hM_det : M.det ≠ 0 := by
    intro h0
    apply hMR_det
    have hmap : (M.map (Int.castRingHom ℝ)).det = (Int.castRingHom ℝ) M.det := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) M).symm
    rw [hmap, h0, map_zero]
  let A : Matrix (Fin d) (Fin d) ℤ := if 0 < M.det then M.adjugate else -M.adjugate
  let Δ : ℕ := M.det.natAbs
  have hΔ_pos : 0 < Δ := Int.natAbs_pos.mpr hM_det
  have hAM : A * M = (Δ : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    by_cases hpos : 0 < M.det
    · simp only [A, hpos, ↓reduceIte, Matrix.adjugate_mul, Δ]
      have hcast : (M.det.natAbs : ℤ) = M.det := Int.natAbs_of_nonneg hpos.le
      rw [hcast]
    · simp only [A, hpos, ↓reduceIte, neg_mul, Matrix.adjugate_mul, Δ]
      have hneg : M.det ≤ 0 := not_lt.mp hpos
      have hcast : (M.det.natAbs : ℤ) = -M.det := Int.ofNat_natAbs_of_nonpos hneg
      rw [hcast, neg_smul]
  have hmat_basis : ∀ j : Fin d,
      A.mulVec (fun i ↦ qVert j i - q₀ i) = fun i ↦ if i = j then (Δ : ℤ) else 0 := by
    intro j
    have hcol : (fun i ↦ qVert j i - q₀ i) = M.mulVec (Pi.single j 1) := by
      funext i
      simp [M, Matrix.mulVec_single]
    rw [hcol, Matrix.mulVec_mulVec, hAM, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    simp [Pi.single_apply]
  have hA_det : A.det ≠ 0 := by
    intro h0
    have hprod := congrArg Matrix.det hAM
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hprod
    have hpow : ((Δ : ℤ) ^ Fintype.card (Fin d)) ≠ 0 :=
      pow_ne_zero _ (Int.natCast_ne_zero.mpr hΔ_pos.ne')
    exact hpow hprod.symm
  exact ⟨{
    denomQ := D
    denomQ_pos := hD_pos
    pointsZ := pointsZ
    pointsZ_spec := hpointsZ_spec
    q₀ := q₀
    q₀_mem := hq₀_mem
    qVert := qVert
    qVert_mem := fun j ↦ hchoose_mem (hequiv j)
    mat := A
    scaleDenom := Δ
    scaleDenom_pos := hΔ_pos
    mat_mulVec_basis := hmat_basis
    mat_det_ne_zero := hA_det
  }⟩

/-- Exact characterization of Stage `k` (`1 ≤ k ≤ d`) simplex reconstruction from an anchor `u`
and a representative `wH` of a `k`-flat `H ⊆ G` (where `u, wH` share all prefix sums
`σ_j` for `k < j ≤ d` and `σ_k(u) < σ_k(wH)`).

* When `k = d`: `p₀ = u`, `p₁` is uniquely characterized by `(y_2, …, y_d, σ_d(y))`, and
  each `p_i` (`i ≥ 2`) is uniquely characterized by `((y_j)_{j ≠ i}, σ_d(y))`.
* When `1 ≤ k < d`: `u = p_{k+1}`, `p₁` is uniquely characterized by
  `(y_2, …, y_k, σ_k(y), y_{k+1}, …, y_d)`, `p₀` by `(u_1, (p₁)_2, …, (p₁)_d)`, and
  each `p_i` (`i ≥ 2`) by `((y_j)_{j ≠ i}, σ_d(y))`. -/
theorem nestedFlat_p1_query_iff {d k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k)
    (u wH p₁ : Fin d → ℤ) :
    let δ := prefixSum k wH - prefixSum k u
    let x0 : Fin d → ℤ := fun j ↦ if j.val < k then u j else wH j
    (∀ j : Fin d, p₁ j = if j.val = 0 then x0 j + δ else x0 j) ↔
      (prefixSum k p₁ = prefixSum k wH ∧
        ∀ j : Fin d, j.val ≠ 0 → p₁ j = if j.val < k then u j else wH j) := by
  intro δ x0
  have hk0 : 0 < k := by omega
  have hsum_split : ∀ y : Fin d → ℤ,
      prefixSum k y = y ⟨0, by omega⟩ +
        ∑ j : Fin d, if 0 < j.val ∧ j.val < k then y j else 0 := by
    intro y
    unfold prefixSum
    have hpart : ∀ j : Fin d,
        (if j.val < k then y j else 0) =
          (if j = ⟨0, by omega⟩ then y j else 0) +
          (if 0 < j.val ∧ j.val < k then y j else 0) := by
      intro j
      by_cases h0 : j = ⟨0, by omega⟩
      · subst h0; simp [hk0]
      · have hpos : 0 < j.val := by
          cases j with | mk v hv =>
          have hne : v ≠ 0 := fun h ↦ h0 (Fin.ext h)
          change 0 < v
          omega
        by_cases hlt : j.val < k <;> simp [h0, hpos, hlt]
    simp_rw [hpart]
    rw [Finset.sum_add_distrib]
    simp
  constructor
  · intro hp1
    have hrest : ∀ j : Fin d, j.val ≠ 0 → p₁ j = if j.val < k then u j else wH j := by
      intro j hj
      simpa [hj, x0] using hp1 j
    refine ⟨?_, hrest⟩
    rw [hsum_split p₁]
    have h0 : p₁ ⟨0, by omega⟩ = u ⟨0, by omega⟩ + δ := by
      have := hp1 ⟨0, by omega⟩
      simpa [x0, hk0] using this
    have htail : (∑ j : Fin d, if 0 < j.val ∧ j.val < k then p₁ j else 0) =
        ∑ j : Fin d, if 0 < j.val ∧ j.val < k then u j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : 0 < j.val ∧ j.val < k
      · have hj0 : j.val ≠ 0 := by omega
        simp [h, hrest j hj0]
      · simp [h]
    rw [h0, htail]
    have hu := hsum_split u
    linarith
  · rintro ⟨hpk, hrest⟩ j
    by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj]
      have hp1s := hsum_split p₁
      have hus := hsum_split u
      have htail : (∑ i : Fin d, if 0 < i.val ∧ i.val < k then p₁ i else 0) =
          ∑ i : Fin d, if 0 < i.val ∧ i.val < k then u i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : 0 < i.val ∧ i.val < k
        · have hi0 : i.val ≠ 0 := by omega
          simp [h, hrest i hi0]
        · simp [h]
      simp only [↓reduceIte, x0, hk0]
      linarith
    · simp only [hj0, ↓reduceIte, x0]
      exact hrest j hj0

/-- When `1 ≤ k < d` and `u, wH` share all prefix sums `σ_j` for `k + 1 ≤ j ≤ d`, the vector `u`
is automatically `x0 + δ • e_k` where `x0 j = if j < k then u j else wH j` and
`δ = σ_k(wH) - σ_k(u)`. -/
theorem nestedFlat_u_eq_shift {d k : ℕ} (hkd : k < d)
    (u wH : Fin d → ℤ)
    (hflat : ∀ j : ℕ, k + 1 ≤ j → j ≤ d → prefixSum j u = prefixSum j wH) :
    let δ := prefixSum k wH - prefixSum k u
    let x0 : Fin d → ℤ := fun j ↦ if j.val < k then u j else wH j
    ∀ j : Fin d, u j = if j.val = k then x0 j + δ else x0 j := by
  intro δ x0 j
  by_cases hlt : j.val < k
  · have hne : j.val ≠ k := by omega
    simp [hlt, hne, x0]
  · by_cases heq : j.val = k
    · have hj : j = ⟨k, hkd⟩ := Fin.ext heq
      subst hj
      have h1 := hflat (k + 1) (le_refl _) (by omega)
      rw [prefixSum_succ hkd u, prefixSum_succ hkd wH] at h1
      simp only [lt_irrefl, ↓reduceIte, x0, δ]
      linarith
    · have hgt : k + 1 ≤ j.val := by omega
      have h1 := hflat j.val hgt (by omega)
      have h2 := hflat (j.val + 1) (by omega) (by omega)
      rw [prefixSum_succ j.isLt u, prefixSum_succ j.isLt wH] at h2
      have hjeq : (⟨j.val, j.isLt⟩ : Fin d) = j := rfl
      rw [hjeq] at h2
      simp only [hlt, heq, ↓reduceIte, x0]
      linarith

/-- Exact characterization of the `i`-th simplex vertex `p_i = p₀ + δ • e_i` from `p₀` and `p₁`
via the `d` linear functionals `((y_j)_{j ≠ i}, σ_d(y))`. -/
theorem simplex_vertex_query_iff {d : ℕ} (i : Fin d) (p₀ p₁ y : Fin d → ℤ) (δ : ℤ)
    (hp1 : prefixSum d p₁ = prefixSum d p₀ + δ) :
    (∀ j : Fin d, y j = if j = i then p₀ j + δ else p₀ j) ↔
      (prefixSum d y = prefixSum d p₁ ∧ ∀ j : Fin d, j ≠ i → y j = p₀ j) := by
  have hsplit : ∀ z : Fin d → ℤ,
      prefixSum d z = z i + ∑ j : Fin d, if j ≠ i then z j else 0 := by
    intro z
    unfold prefixSum
    have hall : ∀ j : Fin d, (if j.val < d then z j else 0) = z j := fun j ↦ by simp [j.isLt]
    simp_rw [hall]
    have hpart : ∀ j : Fin d, z j = (if j = i then z j else 0) + (if j ≠ i then z j else 0) := by
      intro j; by_cases h : j = i <;> simp [h]
    conv_lhs => arg 2; ext j; rw [hpart j]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  constructor
  · intro hy
    refine ⟨?_, fun j hj ↦ by simpa [hj] using hy j⟩
    rw [hsplit y, hp1, hsplit p₀]
    have hyi : y i = p₀ i + δ := by simpa using hy i
    have htail : (∑ j : Fin d, if j ≠ i then y j else 0) =
        ∑ j : Fin d, if j ≠ i then p₀ j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ≠ i <;> simp [hj, hy j]
    linarith
  · rintro ⟨hs, hrest⟩ j
    by_cases hj : j = i
    · subst hj
      have hys := hsplit y
      have hp0s := hsplit p₀
      have htail : (∑ l : Fin d, if l ≠ j then y l else 0) =
          ∑ l : Fin d, if l ≠ j then p₀ l else 0 := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases hl : l ≠ j <;> simp [hl, hrest l]
      simp only [↓reduceIte]
      linarith
    · simp only [hj, ↓reduceIte]
      exact hrest j hj

/-- Exact 2-term linear-functional characterization of an arbitrary pattern point `q` with
transformed offset `c = offsetZ q ∈ ℤ ^ d` from anchor pair `(p₀, p_a)` (`p_a = p₀ + δ • e_a`),
whenever coordinate `r ≠ a` satisfies `c r ≠ 0`.

Every non-origin pattern point `q` in dimension `d ≥ 2` has either some `r ≠ 0` with `c r ≠ 0`
(use anchor `a = 0`, i.e. `p₁`) or `c 0 ≠ 0` (use anchor `a = 1`, i.e. `p₂`, with `r = 0`). -/
theorem extra_point_query_iff {d : ℕ} (a r : Fin d) (har : a ≠ r)
    (Δ : ℕ) (hΔ : 0 < Δ) (c : Fin d → ℤ) (hcr : c r ≠ 0)
    (p₀ pₐ y : Fin d → ℤ) (δ : ℤ)
    (hpa : ∀ j : Fin d, pₐ j = if j = a then p₀ j + δ else p₀ j) :
    (∀ j : Fin d, (Δ : ℤ) * (y j - p₀ j) = δ * c j) ↔
      (c r * y a - (c a - (Δ : ℤ)) * y r = c r * pₐ a - (c a - (Δ : ℤ)) * pₐ r ∧
        ∀ j : Fin d, j ≠ r → c r * y j - c j * y r = c r * p₀ j - c j * p₀ r) := by
  have hΔz : (Δ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hΔ.ne'
  have hpa_a : pₐ a = p₀ a + δ := by simpa using hpa a
  have hpa_r : pₐ r = p₀ r := by simpa [har.symm] using hpa r
  constructor
  · intro hy
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have ha := hy a
      have hr := hy r
      have hmul : (Δ : ℤ) * (c r * y a - (c a - (Δ : ℤ)) * y r) =
          (Δ : ℤ) * (c r * pₐ a - (c a - (Δ : ℤ)) * pₐ r) := by
        rw [hpa_a, hpa_r]
        linear_combination c r * ha - (c a - (Δ : ℤ)) * hr
      exact mul_left_cancel₀ hΔz hmul
    · have hj' := hy j
      have hr := hy r
      have hmul : (Δ : ℤ) * (c r * y j - c j * y r) =
          (Δ : ℤ) * (c r * p₀ j - c j * p₀ r) := by
        linear_combination c r * hj' - c j * hr
      exact mul_left_cancel₀ hΔz hmul
  · rintro ⟨hpsi, hphi⟩ j
    have hphi_a := hphi a har
    have hr : (Δ : ℤ) * (y r - p₀ r) = δ * c r := by
      rw [hpa_a, hpa_r] at hpsi
      linarith
    by_cases hjr : j = r
    · subst hjr; exact hr
    · have hphi_j := hphi j hjr
      have hmul : c r * ((Δ : ℤ) * (y j - p₀ j)) = c r * (δ * c j) := by
        linear_combination (Δ : ℤ) * hphi_j + c j * hr
      exact mul_left_cancel₀ hcr hmul

/-! ### Formalization Note Counterexample: Step 8 Deletion on a Right Triangle (`main.tex:319`) -/

/-- Counterexample point set `P` of size `16` showing that deleting all points on short vertical
columns (`size ≤ √16 = 4`) in Step 8 of `Amplified-Scaled-Copies-Listing` (`main.tex:319`)
removes the vertex `(2, 1)` of a valid scaled copy of the right triangle
`Q = {(1, 1), (1, 2), (2, 1)}`, while no short vertical column contains any pair of points. -/
theorem amplified_scaled_copies_step8_drops_triangle :
    let Q : Finset (Fin 2 → ℤ) := {![1, 1], ![1, 2], ![2, 1]}
    let P : Finset (Fin 2 → ℤ) :=
      (Finset.range 5).image (fun k : ℕ ↦ ![(1 : ℤ), (k : ℤ) + 1]) ∪
      {![2, 1]} ∪
      (Finset.range 10).image (fun k : ℕ ↦ ![(100 : ℤ), (k : ℤ) + 1])
    let shortCols := P.filter (fun p ↦ (P.filter (fun q ↦ q 0 = p 0)).card ≤ Nat.sqrt P.card)
    let remaining := P \ shortCols
    P.card = 16 ∧
    IsFullDimensional (embedIntSet Q) ∧
    embedIntSet Q ∈ scaledCopiesIn (embedIntSet Q) (embedIntSet P) ∧
    (∀ p ∈ shortCols, (P.filter (fun q ↦ q 0 = p 0)).card ≤ 1) ∧
    ¬ (Q ⊆ remaining) := by
  intro Q P shortCols remaining
  let C1 : Finset (Fin 2 → ℤ) := (Finset.range 5).image (fun k : ℕ ↦ ![(1 : ℤ), (k : ℤ) + 1])
  let C2 : Finset (Fin 2 → ℤ) := {![2, 1]}
  let C100 : Finset (Fin 2 → ℤ) := (Finset.range 10).image (fun k : ℕ ↦ ![(100 : ℤ), (k : ℤ) + 1])
  have hP_def : P = C1 ∪ C2 ∪ C100 := rfl
  have hC1_card : C1.card = 5 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h; have := congrFun h 1; simp at this; omega
  have hC100_card : C100.card = 10 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h; have := congrFun h 1; simp at this; omega
  have hdisj12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨k, _, rfl⟩
    rw [Finset.mem_singleton] at hp2
    have := congrFun hp2 0
    simp at this
  have hdisj12_100 : Disjoint (C1 ∪ C2) C100 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp100
    rcases Finset.mem_image.mp hp100 with ⟨k, _, rfl⟩
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨j, _, hj⟩
      have := congrFun hj 0; simp at this
    · rw [Finset.mem_singleton] at hp2
      have := congrFun hp2 0; simp at this
  have hPcard : P.card = 16 := by
    rw [hP_def, Finset.card_union_of_disjoint hdisj12_100, Finset.card_union_of_disjoint hdisj12,
      hC1_card, hC100_card]
    simp [C2]
  have hcol1 : P.filter (fun q ↦ q 0 = 1) = C1 := by
    ext q; simp only [Finset.mem_filter, hP_def, Finset.mem_union, C1, C2, C100,
      Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨(⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩, hq0⟩
      · exact ⟨k, hk, rfl⟩
      · simp at hq0
      · simp at hq0
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Or.inl (Or.inl ⟨k, hk, rfl⟩), rfl⟩
  have hcol2 : P.filter (fun q ↦ q 0 = 2) = C2 := by
    ext q; simp only [Finset.mem_filter, hP_def, Finset.mem_union, C1, C2, C100,
      Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨(⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩, hq0⟩
      · simp at hq0
      · rfl
      · simp at hq0
    · rintro rfl
      exact ⟨Or.inl (Or.inr rfl), rfl⟩
  have hcol100 : P.filter (fun q ↦ q 0 = 100) = C100 := by
    ext q; simp only [Finset.mem_filter, hP_def, Finset.mem_union, C1, C2, C100,
      Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨(⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩, hq0⟩
      · simp at hq0
      · simp at hq0
      · exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Or.inr ⟨k, hk, rfl⟩, rfl⟩
  have hfull : IsFullDimensional (embedIntSet Q) := by
    rw [IsFullDimensional, eq_top_iff]
    intro x _
    have h11 : embedInt ![1, 1] ∈ (embedIntSet Q : Set (EuclideanSpace ℝ (Fin 2))) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [Q]))
    have h12 : embedInt ![1, 2] ∈ (embedIntSet Q : Set (EuclideanSpace ℝ (Fin 2))) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [Q]))
    have h21 : embedInt ![2, 1] ∈ (embedIntSet Q : Set (EuclideanSpace ℝ (Fin 2))) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [Q]))
    have hm11 := subset_affineSpan ℝ _ h11
    have hd1 : embedInt ![2, 1] -ᵥ embedInt ![1, 1] ∈
        (affineSpan ℝ (embedIntSet Q : Set (EuclideanSpace ℝ (Fin 2)))).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ h21) hm11
    have hd2 : embedInt ![1, 2] -ᵥ embedInt ![1, 1] ∈
        (affineSpan ℝ (embedIntSet Q : Set (EuclideanSpace ℝ (Fin 2)))).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ h12) hm11
    have hdiff : x -ᵥ embedInt ![1, 1] =
        (x 0 - 1) • (embedInt ![2, 1] -ᵥ embedInt ![1, 1]) +
        (x 1 - 1) • (embedInt ![1, 2] -ᵥ embedInt ![1, 1]) := by
      ext i; fin_cases i <;> simp [embedInt, vsub_eq_sub] <;> ring
    have hmem_dir : x -ᵥ embedInt ![1, 1] ∈
        (affineSpan ℝ (embedIntSet Q : Set (EuclideanSpace ℝ (Fin 2)))).direction := by
      rw [hdiff]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hd1) (Submodule.smul_mem _ _ hd2)
    simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem_dir hm11
  have hQP : Q ⊆ P := by
    intro p hp
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_union_left C100 (Finset.mem_union_left C2
        (Finset.mem_image.mpr ⟨0, by simp, by ext i; fin_cases i <;> simp⟩))
    · exact Finset.mem_union_left C100 (Finset.mem_union_left C2
        (Finset.mem_image.mpr ⟨1, by simp, by ext i; fin_cases i <;> simp⟩))
    · exact Finset.mem_union_left C100 (Finset.mem_union_right C1 (Finset.mem_singleton_self _))
  have hcopy : embedIntSet Q ∈ scaledCopiesIn (embedIntSet Q) (embedIntSet P) := by
    rw [mem_scaledCopiesIn_iff]
    refine ⟨Finset.image_subset_image hQP, 1, 0, zero_lt_one, ?_⟩
    ext p
    simp
  have hsqrt16 : Nat.sqrt P.card = 4 := by
    rw [hPcard]
    exact Nat.sqrt_eq 4
  have hshort : ∀ p ∈ shortCols, (P.filter (fun q ↦ q 0 = p 0)).card ≤ 1 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hle⟩
    rw [hsqrt16] at hle
    rcases Finset.mem_union.mp hpP with hp12 | hp100
    · rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · rcases Finset.mem_image.mp hp1 with ⟨k, _, rfl⟩
        have h0 : (![(1 : ℤ), (k : ℤ) + 1]) 0 = 1 := rfl
        rw [h0, hcol1, hC1_card] at hle; omega
      · rw [Finset.mem_singleton] at hp2; subst hp2
        have h0 : (![(2 : ℤ), 1]) 0 = 2 := rfl
        rw [h0, hcol2]; simp [C2]
    · rcases Finset.mem_image.mp hp100 with ⟨k, _, rfl⟩
      have h0 : (![(100 : ℤ), (k : ℤ) + 1]) 0 = 100 := rfl
      rw [h0, hcol100, hC100_card] at hle; omega
  have hnot_sub : ¬ (Q ⊆ remaining) := by
    intro hsub
    have h21_rem : ![(2 : ℤ), 1] ∈ remaining := hsub (by simp [Q])
    have h21_short : ![(2 : ℤ), 1] ∈ shortCols := by
      refine Finset.mem_filter.mpr ⟨hQP (by simp [Q]), ?_⟩
      have h0 : (![(2 : ℤ), 1]) 0 = 2 := rfl
      rw [h0, hcol2, hsqrt16]; simp [C2]
    exact (Finset.mem_sdiff.mp h21_rem).2 h21_short
  exact ⟨hPcard, hfull, hcopy, hshort, hnot_sub⟩

end Papers.arxiv_2112_14980
