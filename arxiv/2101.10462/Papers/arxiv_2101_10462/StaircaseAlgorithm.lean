module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Dongre, Benjamin Drabkin, Josiah
   Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu, Tingting Tang, "Computing
   real powers of monomial ideals", arXiv:2101.10462, https://arxiv.org/abs/2101.10462. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10462.HyperrectAlgorithm

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Staircase Algorithm and 2-Dimensional Slice Decomposition

This module formalizes Section 4.3 of Dongre–Drabkin–Lim–Partida–Roy–Ruff–Seceleanu–Tang
(`arXiv:2101.10462`), defining the staircase traversal (Algorithm 4), the exterior and interior
paths `staircaseExtPath` and `staircaseIntPath`, and proving Proposition 4.9 for `d = 1`,
`d = 2`, and `d ≥ 3`.

## Main declarations

- `secondLastCoord`, `intToReal`, `nonnegIntToExp`, `stepDown`, `stepRight`: integer coordinate
  and traversal helpers for `2 ≤ d`.
- `staircaseStartPoints`, `staircaseLoopRun`, `staircaseLoopGens`, `staircaseLoopPath`,
  `staircaseGeneratorExponents`, `staircaseGenerators`: Algorithm 4 (`\label{alg:staircasealg}`).
- `staircasePath`, `staircaseIntPath`, `staircaseExtPath`, `staircasePath_eq_ext_union_int`,
  `disjoint_staircaseExtPath_staircaseIntPath`: the algorithm path decomposition.
- `staircaseGeneratorExponents_eq_minimalMonomialFinset_one`,
  `staircaseGeneratorExponents_eq_minimalMonomialFinset_two`,
  `ideal_span_staircaseGenerators_eq_realPower`: Proposition 4.9 (`\label{thm:staircasealg}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.10462`):
- Section 4.3: Algorithm 4 (`\label{alg:staircasealg}`), path definitions
  `\mathcal{P}(I, r)`, `\mathcal{P}_{ext}(I, r)`, `\mathcal{P}_{int}(I, r)`, and
  Proposition 4.9 (`\label{thm:staircasealg}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_10462

open MvPolynomial
open scoped Pointwise BigOperators

/-! ### 1. Integer coordinate helpers and exponent bridges -/

section CoordAndIntHelpers

variable {d : ℕ}

/-- The second-to-last coordinate index `d - 2 : Fin d` when `2 ≤ d`. -/
def secondLastCoord {d : ℕ} (hd : 2 ≤ d) : Fin d :=
  ⟨d - 2, by omega⟩

lemma secondLastCoord_def {d : ℕ} (hd : 2 ≤ d) :
    secondLastCoord hd = ⟨d - 2, by omega⟩ := by
  rfl

@[simp]
lemma secondLastCoord_val {d : ℕ} (hd : 2 ≤ d) : (secondLastCoord hd : ℕ) = d - 2 := by
  rfl

lemma secondLastCoord_ne_lastCoord {d : ℕ} (hd : 2 ≤ d) :
    secondLastCoord hd ≠ lastCoord (by omega : 0 < d) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [secondLastCoord_val, lastCoord_val] at hv
  omega

lemma lastCoord_ne_secondLastCoord {d : ℕ} (hd : 2 ≤ d) :
    lastCoord (by omega : 0 < d) ≠ secondLastCoord hd :=
  (secondLastCoord_ne_lastCoord hd).symm

/-- Canonical additive embedding `(Fin d → ℤ) →+ (Fin d → ℝ)`. -/
def intToReal {d : ℕ} : (Fin d → ℤ) →+ (Fin d → ℝ) where
  toFun a i := (a i : ℝ)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp

lemma intToReal_def {d : ℕ} :
    (intToReal : (Fin d → ℤ) →+ (Fin d → ℝ)) =
      { toFun := fun a i ↦ (a i : ℝ)
        map_zero' := by ext i; simp
        map_add' := fun a b ↦ by ext i; simp } := by
  rfl

@[simp]
lemma intToReal_apply (a : Fin d → ℤ) (i : Fin d) : intToReal a i = (a i : ℝ) := by
  rfl

lemma intToReal_injective : Function.Injective (intToReal (d := d)) := by
  intro a b h
  ext i
  exact Int.cast_injective (congr_fun h i)

@[simp]
lemma intToReal_inj {a b : Fin d → ℤ} : intToReal a = intToReal b ↔ a = b :=
  intToReal_injective.eq_iff

lemma intToReal_expToReal (α : Fin d →₀ ℕ) :
    intToReal (fun i ↦ (α i : ℤ)) = expToReal α := by
  ext i
  simp

/-- Conversion from `Fin d → ℤ` to `Fin d →₀ ℕ`, clamping negative entries to `0`. -/
noncomputable def nonnegIntToExp {d : ℕ} (a : Fin d → ℤ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ Int.toNat (a i))

lemma nonnegIntToExp_def {d : ℕ} (a : Fin d → ℤ) :
    nonnegIntToExp a = Finsupp.equivFunOnFinite.symm (fun i ↦ Int.toNat (a i)) := by
  rfl

@[simp]
lemma nonnegIntToExp_apply (a : Fin d → ℤ) (i : Fin d) :
    nonnegIntToExp a i = Int.toNat (a i) := by
  rfl

lemma expToReal_nonnegIntToExp {a : Fin d → ℤ} (ha : ∀ i, 0 ≤ a i) :
    expToReal (nonnegIntToExp a) = intToReal a := by
  ext i
  simp only [expToReal_apply, nonnegIntToExp_apply, intToReal_apply]
  exact_mod_cast Int.toNat_of_nonneg (ha i)

@[simp]
lemma nonnegIntToExp_natCast (α : Fin d →₀ ℕ) :
    nonnegIntToExp (fun i ↦ (α i : ℤ)) = α := by
  ext i
  simp

lemma nonnegIntToExp_le_iff {a : Fin d → ℤ} {α : Fin d →₀ ℕ} :
    nonnegIntToExp a ≤ α ↔ ∀ i, a i ≤ (α i : ℤ) := by
  simp only [Finsupp.le_def, nonnegIntToExp_apply]
  refine forall_congr' fun i ↦ ?_
  rw [Int.toNat_le]

/-- Move down along the last coordinate: `a ↦ a - (0, ..., 0, 1)` in `Fin d → ℤ`. -/
noncomputable def stepDown {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℤ) : Fin d → ℤ :=
  Function.update a (lastCoord (by omega : 0 < d)) (a (lastCoord (by omega : 0 < d)) - 1)

lemma stepDown_def {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℤ) :
    stepDown hd a =
      Function.update a (lastCoord (by omega : 0 < d)) (a (lastCoord (by omega : 0 < d)) - 1) := by
  rfl

@[simp]
lemma stepDown_apply {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℤ) (i : Fin d) :
    stepDown hd a i =
      if i = lastCoord (by omega : 0 < d) then a i - 1 else a i := by
  classical
  by_cases hi : i = lastCoord (by omega : 0 < d)
  · subst hi; simp [stepDown_def]
  · simp [stepDown_def, hi]

/-- Move right along the second-to-last coordinate: `a ↦ a + (0, ..., 1, 0)` in `Fin d → ℤ`. -/
noncomputable def stepRight {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℤ) : Fin d → ℤ :=
  Function.update a (secondLastCoord hd) (a (secondLastCoord hd) + 1)

lemma stepRight_def {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℤ) :
    stepRight hd a = Function.update a (secondLastCoord hd) (a (secondLastCoord hd) + 1) := by
  rfl

@[simp]
lemma stepRight_apply {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℤ) (i : Fin d) :
    stepRight hd a i = if i = secondLastCoord hd then a i + 1 else a i := by
  classical
  by_cases hi : i = secondLastCoord hd
  · subst hi; simp [stepRight_def]
  · simp [stepRight_def, hi]

end CoordAndIntHelpers

/-! ### 2. Algorithm 4 and path definitions -/

section StaircaseAlgorithmDefs

variable {d : ℕ} {K : Type*} [CommRing K]

/-- Starting points `{a ∈ S(I, r) | a_{d-2} = min(V, d-2) ∧ a_{d-1} = max(V, d-1)}`
for Algorithm 4 (`2 ≤ d`). -/
noncomputable def staircaseStartPoints (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 2 ≤ d) : Finset (Fin d →₀ ℕ) :=
  (hyperrectLatticePoints I r).filter fun a ↦
    a (secondLastCoord hd) = minScaledVertexCoord I r (secondLastCoord hd) ∧
      a (lastCoord (by omega : 0 < d)) = maxScaledVertexCoord I r (lastCoord (by omega : 0 < d))

lemma staircaseStartPoints_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) :
    staircaseStartPoints I r hd =
      (hyperrectLatticePoints I r).filter fun a ↦
        a (secondLastCoord hd) = minScaledVertexCoord I r (secondLastCoord hd) ∧
          a (lastCoord (by omega : 0 < d)) =
            maxScaledVertexCoord I r (lastCoord (by omega : 0 < d)) := by
  rfl

@[simp]
lemma mem_staircaseStartPoints_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {hd : 2 ≤ d} {a : Fin d →₀ ℕ} :
    a ∈ staircaseStartPoints I r hd ↔
      a ∈ hyperrectLatticePoints I r ∧
        a (secondLastCoord hd) = minScaledVertexCoord I r (secondLastCoord hd) ∧
        a (lastCoord (by omega : 0 < d)) =
          maxScaledVertexCoord I r (lastCoord (by omega : 0 < d)) := by
  simp [staircaseStartPoints_def]

private lemma hyperrect_int_bounds {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {a : Fin d → ℤ} (ha : intToReal a ∈ hyperrect I r) (i : Fin d) :
    (minScaledVertexCoord I r i : ℤ) ≤ a i ∧ a i ≤ (maxScaledVertexCoord I r i : ℤ) := by
  obtain ⟨_, hbounds⟩ := mem_hyperrect_iff.mp ha
  obtain ⟨hlo, hhi⟩ := hbounds i
  simp only [intToReal_apply] at hlo hhi
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma hyperrect_int_nonneg {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {a : Fin d → ℤ} (ha : intToReal a ∈ hyperrect I r) (i : Fin d) : 0 ≤ a i :=
  le_trans (Int.natCast_nonneg _) (hyperrect_int_bounds ha i).1

/-- Joint execution of the inner `while`-loop of Algorithm 4 (`\label{alg:staircasealg}`),
returning `(generators, path)` on a single 2-dimensional slice. -/
noncomputable def staircaseLoopRun (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d)
    (a b : Fin d → ℤ) : Finset (Fin d →₀ ℕ) × Finset (Fin d → ℤ) :=
  @ite _ (intToReal a ∈ hyperrect I r) (Classical.propDecidable _)
    (@ite _ (intToReal a ∈ r • newtonPolyhedron I) (Classical.propDecidable _)
      (let res := staircaseLoopRun I r hd (stepDown hd a) a
      (res.1, insert a res.2))
      (let res := staircaseLoopRun I r hd (stepRight hd a) a
      (@ite _ (intToReal b ∈ r • newtonPolyhedron I) (Classical.propDecidable _)
        (insert (nonnegIntToExp b) res.1) res.1,
        insert a res.2)))
    (@ite _ (intToReal b ∈ r • newtonPolyhedron I) (Classical.propDecidable _)
      {nonnegIntToExp b} ∅, ∅)
termination_by
  Int.toNat ((maxScaledVertexCoord I r (secondLastCoord hd) : ℤ) + 1 - a (secondLastCoord hd)) +
  Int.toNat (a (lastCoord (by omega : 0 < d)) + 1 -
    (minScaledVertexCoord I r (lastCoord (by omega : 0 < d)) : ℤ))
decreasing_by
  · have hb := hyperrect_int_bounds ‹intToReal a ∈ hyperrect I r› (lastCoord (by omega : 0 < d))
    have hne := secondLastCoord_ne_lastCoord hd
    simp only [stepDown_apply, hne, ↓reduceIte]
    omega
  · have hb := hyperrect_int_bounds ‹intToReal a ∈ hyperrect I r› (secondLastCoord hd)
    have hne := lastCoord_ne_secondLastCoord hd
    simp only [stepRight_apply, hne, ↓reduceIte]
    omega

/-- One-step unfolding equation for `staircaseLoopRun`. -/
theorem staircaseLoopRun_eq (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d)
    (a b : Fin d → ℤ) :
    staircaseLoopRun I r hd a b =
      @ite _ (intToReal a ∈ hyperrect I r) (Classical.propDecidable _)
        (@ite _ (intToReal a ∈ r • newtonPolyhedron I) (Classical.propDecidable _)
          (let res := staircaseLoopRun I r hd (stepDown hd a) a
          (res.1, insert a res.2))
          (let res := staircaseLoopRun I r hd (stepRight hd a) a
          (@ite _ (intToReal b ∈ r • newtonPolyhedron I) (Classical.propDecidable _)
            (insert (nonnegIntToExp b) res.1) res.1,
            insert a res.2)))
        (@ite _ (intToReal b ∈ r • newtonPolyhedron I) (Classical.propDecidable _)
          {nonnegIntToExp b} ∅, ∅) := by
  conv_lhs => rw [staircaseLoopRun]

/-- Step equation for `staircaseLoopRun` when `a ∈ hyperrect I r` and `a ∈ r • NP(I)`. -/
lemma staircaseLoopRun_step_int {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {hd : 2 ≤ d}
    {a b : Fin d → ℤ} (ha_hyp : intToReal a ∈ hyperrect I r)
    (ha_np : intToReal a ∈ r • newtonPolyhedron I) :
    staircaseLoopRun I r hd a b =
      (let res := staircaseLoopRun I r hd (stepDown hd a) a
      (res.1, insert a res.2)) := by
  rw [staircaseLoopRun_eq]
  simp only [ha_hyp, ha_np, ↓reduceIte]

/-- Step equation for `staircaseLoopRun` when `a ∈ hyperrect I r \ (r • NP(I))` and
`b ∈ r • NP(I)`. -/
lemma staircaseLoopRun_step_ext_of_mem {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {hd : 2 ≤ d}
    {a b : Fin d → ℤ} (ha_hyp : intToReal a ∈ hyperrect I r)
    (ha_np : intToReal a ∉ r • newtonPolyhedron I)
    (hb_np : intToReal b ∈ r • newtonPolyhedron I) :
    staircaseLoopRun I r hd a b =
      (let res := staircaseLoopRun I r hd (stepRight hd a) a
      (insert (nonnegIntToExp b) res.1, insert a res.2)) := by
  rw [staircaseLoopRun_eq]
  simp only [ha_hyp, ha_np, hb_np, ↓reduceIte]

/-- Step equation for `staircaseLoopRun` when `a ∈ hyperrect I r \ (r • NP(I))` and
`b ∉ r • NP(I)`. -/
lemma staircaseLoopRun_step_ext_of_notMem {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {hd : 2 ≤ d}
    {a b : Fin d → ℤ} (ha_hyp : intToReal a ∈ hyperrect I r)
    (ha_np : intToReal a ∉ r • newtonPolyhedron I)
    (hb_np : intToReal b ∉ r • newtonPolyhedron I) :
    staircaseLoopRun I r hd a b =
      (let res := staircaseLoopRun I r hd (stepRight hd a) a
      (res.1, insert a res.2)) := by
  rw [staircaseLoopRun_eq]
  simp only [ha_hyp, ha_np, hb_np, ↓reduceIte]

/-- Termination equation for `staircaseLoopRun` when `a ∉ hyperrect I r` and `b ∈ r • NP(I)`. -/
lemma staircaseLoopRun_step_out_of_mem {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {hd : 2 ≤ d}
    {a b : Fin d → ℤ} (ha_hyp : intToReal a ∉ hyperrect I r)
    (hb_np : intToReal b ∈ r • newtonPolyhedron I) :
    staircaseLoopRun I r hd a b = ({nonnegIntToExp b}, ∅) := by
  rw [staircaseLoopRun_eq]
  simp only [ha_hyp, hb_np, ↓reduceIte]

/-- Termination equation for `staircaseLoopRun` when `a ∉ hyperrect I r` and `b ∉ r • NP(I)`. -/
lemma staircaseLoopRun_step_out_of_notMem {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {hd : 2 ≤ d}
    {a b : Fin d → ℤ} (ha_hyp : intToReal a ∉ hyperrect I r)
    (hb_np : intToReal b ∉ r • newtonPolyhedron I) :
    staircaseLoopRun I r hd a b = (∅, ∅) := by
  rw [staircaseLoopRun_eq]
  simp only [ha_hyp, hb_np, ↓reduceIte]

/-- Generator exponents emitted by the inner `while`-loop of Algorithm 4. -/
noncomputable def staircaseLoopGens (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d)
    (a b : Fin d → ℤ) : Finset (Fin d →₀ ℕ) :=
  (staircaseLoopRun I r hd a b).1

lemma staircaseLoopGens_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d)
    (a b : Fin d → ℤ) :
    staircaseLoopGens I r hd a b = (staircaseLoopRun I r hd a b).1 := by
  rfl

/-- Lattice points visited by the variable `a` inside the `while`-loop of Algorithm 4. -/
noncomputable def staircaseLoopPath (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d)
    (a b : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (staircaseLoopRun I r hd a b).2

lemma staircaseLoopPath_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d)
    (a b : Fin d → ℤ) :
    staircaseLoopPath I r hd a b = (staircaseLoopRun I r hd a b).2 := by
  rfl

/-- Exponent vectors returned by Algorithm 4 (`\label{alg:staircasealg}`) for `0 < d`. -/
noncomputable def staircaseGeneratorExponents (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 0 < d) : Finset (Fin d →₀ ℕ) :=
  if hd2 : 2 ≤ d then
    (staircaseStartPoints I r hd2).biUnion
      (fun a₀ ↦ staircaseLoopGens I r hd2 (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ)))
  else if (scaledVertices I r).Nonempty then
    {Finsupp.single ⟨0, hd⟩ (minScaledVertexCoord I r ⟨0, hd⟩)}
  else ∅

lemma staircaseGeneratorExponents_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 0 < d) :
    staircaseGeneratorExponents I r hd =
      if hd2 : 2 ≤ d then
        (staircaseStartPoints I r hd2).biUnion
          (fun a₀ ↦ staircaseLoopGens I r hd2 (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ)))
      else if (scaledVertices I r).Nonempty then
        {Finsupp.single ⟨0, hd⟩ (minScaledVertexCoord I r ⟨0, hd⟩)}
      else ∅ := by
  rfl

lemma staircaseGeneratorExponents_eq_one (I : Ideal (MvPolynomial (Fin 1) K)) (r : ℝ) :
    staircaseGeneratorExponents I r (by omega : 0 < 1) =
      if (scaledVertices I r).Nonempty then
        {Finsupp.single (0 : Fin 1) (minScaledVertexCoord I r 0)}
      else ∅ := by
  rw [staircaseGeneratorExponents_def]
  simp

lemma staircaseGeneratorExponents_eq_of_two_le (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd2 : 2 ≤ d) :
    staircaseGeneratorExponents I r (by omega : 0 < d) =
      (staircaseStartPoints I r hd2).biUnion
        (fun a₀ ↦ staircaseLoopGens I r hd2 (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ))) := by
  rw [staircaseGeneratorExponents_def]
  simp [hd2]

/-- Monomial generators returned by Algorithm 4 (`\label{alg:staircasealg}`). -/
noncomputable def staircaseGenerators (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 0 < d) : Finset (MvPolynomial (Fin d) K) :=
  @Finset.image _ _ (Classical.decEq _) (fun α ↦ monomial α (1 : K))
    (staircaseGeneratorExponents I r hd)

lemma staircaseGenerators_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 0 < d) :
    staircaseGenerators I r hd =
      @Finset.image _ _ (Classical.decEq _) (fun α ↦ monomial α (1 : K))
        (staircaseGeneratorExponents I r hd) := by
  rfl

@[simp]
lemma mem_staircaseGenerators_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {hd : 0 < d}
    {f : MvPolynomial (Fin d) K} :
    f ∈ staircaseGenerators I r hd ↔
      ∃ α ∈ staircaseGeneratorExponents I r hd, monomial α (1 : K) = f := by
  classical
  simp [staircaseGenerators_def]

/-- The algorithm path `\mathcal{P}(I, r)` (for `2 ≤ d`): all lattice points visited by the
variable `a` across all starting points. -/
noncomputable def staircasePath (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) :
    Finset (Fin d → ℤ) :=
  (staircaseStartPoints I r hd).biUnion
    (fun a₀ ↦ staircaseLoopPath I r hd (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ)))

lemma staircasePath_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) :
    staircasePath I r hd =
      (staircaseStartPoints I r hd).biUnion
        (fun a₀ ↦ staircaseLoopPath I r hd (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ))) := by
  rfl

@[simp]
lemma mem_staircasePath_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {hd : 2 ≤ d}
    {a : Fin d → ℤ} :
    a ∈ staircasePath I r hd ↔
      ∃ a₀ ∈ staircaseStartPoints I r hd,
        a ∈ staircaseLoopPath I r hd (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ)) := by
  simp [staircasePath_def]

/-- The interior path `\mathcal{P}_{int}(I, r) = \mathcal{P}(I, r) ∩ r • NP(I)`. -/
noncomputable def staircaseIntPath (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) :
    Finset (Fin d → ℤ) :=
  @Finset.filter _ (fun a ↦ intToReal a ∈ r • newtonPolyhedron I)
    (fun _ ↦ Classical.propDecidable _) (staircasePath I r hd)

lemma staircaseIntPath_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) :
    staircaseIntPath I r hd =
      @Finset.filter _ (fun a ↦ intToReal a ∈ r • newtonPolyhedron I)
        (fun _ ↦ Classical.propDecidable _) (staircasePath I r hd) := by
  rfl

@[simp]
lemma mem_staircaseIntPath_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {hd : 2 ≤ d}
    {a : Fin d → ℤ} :
    a ∈ staircaseIntPath I r hd ↔
      a ∈ staircasePath I r hd ∧ intToReal a ∈ r • newtonPolyhedron I := by
  classical
  simp [staircaseIntPath_def]

/-- The exterior path `\mathcal{P}_{ext}(I, r) = \mathcal{P}(I, r) \ r • NP(I)`. -/
noncomputable def staircaseExtPath (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) :
    Finset (Fin d → ℤ) :=
  @Finset.filter _ (fun a ↦ intToReal a ∉ r • newtonPolyhedron I)
    (fun _ ↦ Classical.propDecidable _) (staircasePath I r hd)

lemma staircaseExtPath_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) :
    staircaseExtPath I r hd =
      @Finset.filter _ (fun a ↦ intToReal a ∉ r • newtonPolyhedron I)
        (fun _ ↦ Classical.propDecidable _) (staircasePath I r hd) := by
  rfl

@[simp]
lemma mem_staircaseExtPath_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {hd : 2 ≤ d}
    {a : Fin d → ℤ} :
    a ∈ staircaseExtPath I r hd ↔
      a ∈ staircasePath I r hd ∧ intToReal a ∉ r • newtonPolyhedron I := by
  classical
  simp [staircaseExtPath_def]

/-- `\mathcal{P}(I, r) = \mathcal{P}_{ext}(I, r) ∪ \mathcal{P}_{int}(I, r)`. -/
theorem staircasePath_eq_ext_union_int (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 2 ≤ d) :
    staircasePath I r hd = staircaseExtPath I r hd ∪ staircaseIntPath I r hd := by
  ext a
  simp only [Finset.mem_union, mem_staircaseExtPath_iff, mem_staircaseIntPath_iff]
  tauto

/-- `\mathcal{P}_{ext}(I, r)` and `\mathcal{P}_{int}(I, r)` are disjoint. -/
theorem disjoint_staircaseExtPath_staircaseIntPath (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 2 ≤ d) :
    Disjoint (staircaseExtPath I r hd) (staircaseIntPath I r hd) := by
  rw [Finset.disjoint_left]
  intro a hExt hInt
  exact (mem_staircaseExtPath_iff.mp hExt).2 (mem_staircaseIntPath_iff.mp hInt).2

end StaircaseAlgorithmDefs

/-! ### 3. Loop invariants and correctness of Algorithm 4 (Proposition 4.9) -/

section StaircaseCorrectness

variable {d : ℕ} {K : Type*} [CommRing K]

private noncomputable def staircaseMeasure (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d)
    (a : Fin d → ℤ) : ℕ :=
  Int.toNat ((maxScaledVertexCoord I r (secondLastCoord hd) : ℤ) + 1 - a (secondLastCoord hd)) +
  Int.toNat (a (lastCoord (by omega : 0 < d)) + 1 -
    (minScaledVertexCoord I r (lastCoord (by omega : 0 < d)) : ℤ))

private lemma staircaseMeasure_stepDown {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {hd : 2 ≤ d} {a : Fin d → ℤ} (ha : intToReal a ∈ hyperrect I r) :
    staircaseMeasure I r hd (stepDown hd a) < staircaseMeasure I r hd a := by
  have hb := hyperrect_int_bounds ha (lastCoord (by omega : 0 < d))
  have hne := secondLastCoord_ne_lastCoord hd
  simp only [staircaseMeasure, stepDown_apply, hne, ↓reduceIte]
  omega

private lemma staircaseMeasure_stepRight {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {hd : 2 ≤ d} {a : Fin d → ℤ} (ha : intToReal a ∈ hyperrect I r) :
    staircaseMeasure I r hd (stepRight hd a) < staircaseMeasure I r hd a := by
  have hb := hyperrect_int_bounds ha (secondLastCoord hd)
  have hne := lastCoord_ne_secondLastCoord hd
  simp only [staircaseMeasure, stepRight_apply, hne, ↓reduceIte]
  omega

private lemma staircaseLoopGens_subset_hyperrectGeneratorExponents_aux
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) (a b : Fin d → ℤ)
    (hb : intToReal b ∈ hyperrect I r) :
    staircaseLoopGens I r hd a b ⊆ hyperrectGeneratorExponents I r := by
  classical
  rw [staircaseLoopGens_def, staircaseLoopRun]
  split_ifs with ha_hyp ha_np hb_np hb_np2
  · exact staircaseLoopGens_subset_hyperrectGeneratorExponents_aux I r hd (stepDown hd a) a ha_hyp
  · intro β hβ
    rcases Finset.mem_insert.mp hβ with rfl | hrec
    · rw [mem_hyperrectGeneratorExponents_iff,
        expToReal_nonnegIntToExp (hyperrect_int_nonneg hb)]
      exact ⟨hb_np, hb⟩
    · exact staircaseLoopGens_subset_hyperrectGeneratorExponents_aux I r hd (stepRight hd a) a
        ha_hyp hrec
  · exact staircaseLoopGens_subset_hyperrectGeneratorExponents_aux I r hd (stepRight hd a) a ha_hyp
  · intro β hβ
    rw [Finset.mem_singleton] at hβ
    subst hβ
    rw [mem_hyperrectGeneratorExponents_iff, expToReal_nonnegIntToExp (hyperrect_int_nonneg hb)]
    exact ⟨hb_np2, hb⟩
  · exact Finset.empty_subset _
termination_by staircaseMeasure I r hd a
decreasing_by
  · exact staircaseMeasure_stepDown ha_hyp
  · exact staircaseMeasure_stepRight ha_hyp
  · exact staircaseMeasure_stepRight ha_hyp

private lemma staircaseLoopPath_mem_hyperrect
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) (a b x : Fin d → ℤ)
    (hx : x ∈ staircaseLoopPath I r hd a b) :
    intToReal x ∈ hyperrect I r := by
  classical
  rw [staircaseLoopPath_def, staircaseLoopRun] at hx
  by_cases ha_hyp : intToReal a ∈ hyperrect I r
  · simp only [ha_hyp, ↓reduceIte] at hx
    by_cases ha_np : intToReal a ∈ r • newtonPolyhedron I
    · simp only [ha_np, ↓reduceIte] at hx
      rcases Finset.mem_insert.mp hx with rfl | hrec
      · exact ha_hyp
      · exact staircaseLoopPath_mem_hyperrect I r hd (stepDown hd a) a x hrec
    · simp only [ha_np, ↓reduceIte] at hx
      rcases Finset.mem_insert.mp hx with rfl | hrec
      · exact ha_hyp
      · exact staircaseLoopPath_mem_hyperrect I r hd (stepRight hd a) a x hrec
  · simp only [ha_hyp, ↓reduceIte] at hx
    simp at hx
termination_by staircaseMeasure I r hd a
decreasing_by
  · exact staircaseMeasure_stepDown ha_hyp
  · exact staircaseMeasure_stepRight ha_hyp

/-- Every lattice point in `staircasePath I r hd` lies inside `hyperrect I r`. -/
theorem mem_hyperrect_of_mem_staircasePath {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {hd : 2 ≤ d} {x : Fin d → ℤ} (hx : x ∈ staircasePath I r hd) :
    intToReal x ∈ hyperrect I r := by
  obtain ⟨a₀, _, hx_loop⟩ := mem_staircasePath_iff.mp hx
  exact staircaseLoopPath_mem_hyperrect I r hd _ _ x hx_loop

private lemma staircaseLoopGens_complete_slice_aux
    {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 < r) (hd : 2 ≤ d)
    (a₀ : Fin d →₀ ℕ) (ha₀ : a₀ ∈ staircaseStartPoints I r hd)
    {α : Fin d →₀ ℕ} (hα : α ∈ hyperrectGeneratorExponents I r)
    (hslice : ∀ i, i ≠ secondLastCoord hd → i ≠ lastCoord (by omega : 0 < d) → α i = a₀ i)
    (a b : Fin d → ℤ)
    (hfix_a : ∀ i, i ≠ secondLastCoord hd → i ≠ lastCoord (by omega : 0 < d) → a i = (a₀ i : ℤ))
    (hfix_b : ∀ i, i ≠ secondLastCoord hd → i ≠ lastCoord (by omega : 0 < d) → b i = (a₀ i : ℤ))
    (ha_lo : (minScaledVertexCoord I r (secondLastCoord hd) : ℤ) ≤ a (secondLastCoord hd))
    (ha_hi : a (lastCoord (by omega : 0 < d)) ≤
      (maxScaledVertexCoord I r (lastCoord (by omega : 0 < d)) : ℤ))
    (hinv : (a (secondLastCoord hd) ≤ (α (secondLastCoord hd) : ℤ) ∧
        (α (lastCoord (by omega : 0 < d)) : ℤ) ≤ a (lastCoord (by omega : 0 < d))) ∨
      (intToReal b ∈ r • newtonPolyhedron I ∧
        b (secondLastCoord hd) ≤ (α (secondLastCoord hd) : ℤ) ∧
        b (lastCoord (by omega : 0 < d)) ≤ (α (lastCoord (by omega : 0 < d)) : ℤ) ∧
        a = stepDown hd b)) :
    ∃ β ∈ staircaseLoopGens I r hd a b, β ≤ α := by
  classical
  obtain ⟨ha₀_lat, _, _⟩ := mem_staircaseStartPoints_iff.mp ha₀
  obtain ⟨hα_np, hα_hyp⟩ := mem_hyperrectGeneratorExponents_iff.mp hα
  have hα_lat := mem_hyperrectLatticePoints_iff.mpr hα_hyp
  obtain ⟨hne, ha₀_bnds⟩ := mem_hyperrectLatticePoints_iff_bounds.mp ha₀_lat
  obtain ⟨_, hα_bnds⟩ := mem_hyperrectLatticePoints_iff_bounds.mp hα_lat
  let j₁ := secondLastCoord hd
  let j₂ := lastCoord (by omega : 0 < d)
  have hne12 : j₁ ≠ j₂ := secondLastCoord_ne_lastCoord hd
  have hne21 : j₂ ≠ j₁ := hne12.symm
  have hnot_np_lt (h_not : intToReal a ∉ r • newtonPolyhedron I)
      (h1 : a j₁ ≤ (α j₁ : ℤ)) (h2 : (α j₂ : ℤ) ≤ a j₂) : a j₁ < (α j₁ : ℤ) := by
    rcases eq_or_lt_of_le h1 with h_eq | h_lt
    · exfalso
      have hle_exp : expToReal α ≤ intToReal a := by
        intro i
        simp only [expToReal_apply, intToReal_apply]
        by_cases hi1 : i = j₁
        · subst hi1; exact_mod_cast h_eq.symm.le
        · by_cases hi2 : i = j₂
          · subst hi2; exact_mod_cast h2
          · have := hslice i hi1 hi2
            have := hfix_a i hi1 hi2
            exact_mod_cast (by omega : (α i : ℤ) ≤ a i)
      exact h_not (smul_newtonPolyhedron_upward_closed hr hα_np hle_exp)
    · exact h_lt
  have hmem_hyp_of (h1 : a j₁ ≤ (α j₁ : ℤ)) (h2 : (α j₂ : ℤ) ≤ a j₂) :
      intToReal a ∈ hyperrect I r := by
    refine mem_hyperrect_iff.mpr ⟨hne, fun i ↦ ?_⟩
    simp only [intToReal_apply]
    by_cases hi1 : i = j₁
    · subst hi1
      exact ⟨by exact_mod_cast ha_lo,
        by exact_mod_cast le_trans h1 (Int.ofNat_le.mpr (hα_bnds j₁).2)⟩
    · by_cases hi2 : i = j₂
      · subst hi2
        exact ⟨by exact_mod_cast le_trans (Int.ofNat_le.mpr (hα_bnds j₂).1) h2,
          by exact_mod_cast ha_hi⟩
      · rw [hfix_a i hi1 hi2]
        exact ⟨Nat.cast_le.mpr (ha₀_bnds i).1, Nat.cast_le.mpr (ha₀_bnds i).2⟩
  have hstep_right_call (ha_hyp : intToReal a ∈ hyperrect I r)
      (ha_np : intToReal a ∉ r • newtonPolyhedron I)
      (h1 : a j₁ ≤ (α j₁ : ℤ)) (h2 : (α j₂ : ℤ) ≤ a j₂) :
      ∃ β ∈ staircaseLoopGens I r hd (stepRight hd a) a, β ≤ α := by
    have hlt1 := hnot_np_lt ha_np h1 h2
    have ha_fix' : ∀ i, i ≠ j₁ → i ≠ j₂ → stepRight hd a i = (a₀ i : ℤ) := fun i hi1 hi2 ↦ by
      simp only [j₁, stepRight_apply, hi1, ↓reduceIte]
      exact hfix_a i hi1 hi2
    have ha_lo' : (minScaledVertexCoord I r j₁ : ℤ) ≤ stepRight hd a j₁ := by
      simp only [j₁, stepRight_apply, ↓reduceIte]
      dsimp only [j₁] at hlt1 ⊢
      omega
    have ha_hi' : stepRight hd a j₂ ≤ (maxScaledVertexCoord I r j₂ : ℤ) := by
      simp only [j₁, j₂, stepRight_apply, hne21, ↓reduceIte]; exact ha_hi
    have hinv' : (stepRight hd a j₁ ≤ (α j₁ : ℤ) ∧ (α j₂ : ℤ) ≤ stepRight hd a j₂) ∨
        (intToReal a ∈ r • newtonPolyhedron I ∧
          a j₁ ≤ (α j₁ : ℤ) ∧ a j₂ ≤ (α j₂ : ℤ) ∧ stepRight hd a = stepDown hd a) := by
      refine Or.inl ⟨?_, ?_⟩
      · simp only [j₁, stepRight_apply, ↓reduceIte]
        dsimp only [j₁] at hlt1 ⊢
        omega
      · simp only [j₁, j₂, stepRight_apply, hne21, ↓reduceIte]; exact h2
    exact staircaseLoopGens_complete_slice_aux hr hd a₀ ha₀ hα hslice
      (stepRight hd a) a ha_fix' hfix_a ha_lo' ha_hi' hinv'
  have hb_le_α (hb1 : b j₁ ≤ (α j₁ : ℤ)) (hb2 : b j₂ ≤ (α j₂ : ℤ)) : nonnegIntToExp b ≤ α := by
    rw [nonnegIntToExp_le_iff]
    intro i
    by_cases hi1 : i = j₁
    · subst hi1; exact hb1
    · by_cases hi2 : i = j₂
      · subst hi2; exact hb2
      · rw [hfix_b i hi1 hi2, hslice i hi1 hi2]
  rw [staircaseLoopGens_def, staircaseLoopRun]
  split_ifs with ha_hyp ha_np hb_np hb_np2
  · have ha_fix' : ∀ i, i ≠ j₁ → i ≠ j₂ → stepDown hd a i = (a₀ i : ℤ) := fun i hi1 hi2 ↦ by
      simp only [j₂, stepDown_apply, hi2, ↓reduceIte]
      exact hfix_a i hi1 hi2
    have ha_lo' : (minScaledVertexCoord I r j₁ : ℤ) ≤ stepDown hd a j₁ := by
      simp only [j₁, j₂, stepDown_apply, hne12, ↓reduceIte]; exact ha_lo
    have ha_hi' : stepDown hd a j₂ ≤ (maxScaledVertexCoord I r j₂ : ℤ) := by
      simp only [j₂, stepDown_apply, ↓reduceIte]
      omega
    have hinv' : (stepDown hd a j₁ ≤ (α j₁ : ℤ) ∧ (α j₂ : ℤ) ≤ stepDown hd a j₂) ∨
        (intToReal a ∈ r • newtonPolyhedron I ∧
          a j₁ ≤ (α j₁ : ℤ) ∧ a j₂ ≤ (α j₂ : ℤ) ∧ stepDown hd a = stepDown hd a) := by
      rcases hinv with ⟨h1, h2⟩ | ⟨_, hb1, hb2, rfl⟩
      · rcases eq_or_lt_of_le h2 with h_eq | h_lt
        · exact Or.inr ⟨ha_np, h1, h_eq.symm.le, rfl⟩
        · refine Or.inl ⟨?_, ?_⟩
          · simp only [j₁, j₂, stepDown_apply, hne12, ↓reduceIte]; exact h1
          · simp only [j₂, stepDown_apply, ↓reduceIte]
            omega
      · refine Or.inr ⟨ha_np, ?_, ?_, rfl⟩
        · simp only [j₁, j₂, stepDown_apply, hne12, ↓reduceIte] at hb1 ⊢; exact hb1
        · simp only [j₂, stepDown_apply, ↓reduceIte]
          omega
    exact staircaseLoopGens_complete_slice_aux hr hd a₀ ha₀ hα hslice (stepDown hd a) a
      ha_fix' hfix_a ha_lo' ha_hi' hinv'
  · rcases hinv with ⟨h1, h2⟩ | ⟨_, hb1, hb2, _⟩
    · obtain ⟨β, hβ_mem, hβ_le⟩ := hstep_right_call ha_hyp ha_np h1 h2
      exact ⟨β, Finset.mem_insert_of_mem hβ_mem, hβ_le⟩
    · exact ⟨nonnegIntToExp b, Finset.mem_insert_self _ _, hb_le_α hb1 hb2⟩
  · rcases hinv with ⟨h1, h2⟩ | ⟨hb_np', _, _, _⟩
    · exact hstep_right_call ha_hyp ha_np h1 h2
    · exact absurd hb_np' hb_np
  · rcases hinv with ⟨h1, h2⟩ | ⟨_, hb1, hb2, _⟩
    · exact absurd (hmem_hyp_of h1 h2) ha_hyp
    · exact ⟨nonnegIntToExp b, Finset.mem_singleton_self _, hb_le_α hb1 hb2⟩
  · rcases hinv with ⟨h1, h2⟩ | ⟨hb_np', _, _, _⟩
    · exact absurd (hmem_hyp_of h1 h2) ha_hyp
    · exact absurd hb_np' hb_np2
termination_by staircaseMeasure I r hd a
decreasing_by
  · exact staircaseMeasure_stepRight ha_hyp
  · exact staircaseMeasure_stepDown ha_hyp

private lemma staircaseLoopGens_coord_bounds
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) (a b : Fin d → ℤ)
    (hb_hyp : intToReal b ∈ hyperrect I r)
    (hstate : a = b ∨
      (intToReal b ∈ r • newtonPolyhedron I ∧ a = stepDown hd b) ∨
      (intToReal b ∉ r • newtonPolyhedron I ∧ a = stepRight hd b))
    {β : Fin d →₀ ℕ} (hβ : β ∈ staircaseLoopGens I r hd a b) :
    a (secondLastCoord hd) ≤ (β (secondLastCoord hd) : ℤ) ∧
      (β (lastCoord (by omega : 0 < d)) : ℤ) ≤ b (lastCoord (by omega : 0 < d)) := by
  classical
  let j₁ := secondLastCoord hd
  let j₂ := lastCoord (by omega : 0 < d)
  have hne12 : j₁ ≠ j₂ := secondLastCoord_ne_lastCoord hd
  have hne21 : j₂ ≠ j₁ := hne12.symm
  rw [staircaseLoopGens_def, staircaseLoopRun] at hβ
  split_ifs at hβ with ha_hyp ha_np hb_np hb_np2
  · have hrec := staircaseLoopGens_coord_bounds I r hd (stepDown hd a) a ha_hyp
      (Or.inr (Or.inl ⟨ha_np, rfl⟩)) hβ
    have ha_le_b : a j₂ ≤ b j₂ := by
      rcases hstate with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact le_rfl
      · simp [j₂, stepDown_apply]
      · simp [j₂, j₁, stepRight_apply, hne21]
    simp only [j₁, j₂, stepDown_apply, hne12, ↓reduceIte] at hrec
    exact ⟨hrec.1, le_trans hrec.2 ha_le_b⟩
  · have hb_le_a : a j₁ = b j₁ := by
      rcases hstate with rfl | ⟨_, rfl⟩ | ⟨hb_np', _⟩
      · rfl
      · simp [j₁, j₂, stepDown_apply, hne12]
      · exact absurd hb_np hb_np'
    have ha_lt_b : a j₂ ≤ b j₂ := by
      rcases hstate with rfl | ⟨_, rfl⟩ | ⟨hb_np', _⟩
      · exact le_rfl
      · simp [j₂, stepDown_apply]
      · exact absurd hb_np hb_np'
    rcases Finset.mem_insert.mp hβ with rfl | hrec
    · have hb1 := hyperrect_int_nonneg hb_hyp j₁
      have hb2 := hyperrect_int_nonneg hb_hyp j₂
      simp only [nonnegIntToExp_apply]
      rw [Int.ofNat_toNat, Int.ofNat_toNat, max_eq_left hb1, max_eq_left hb2, hb_le_a]
      exact ⟨le_rfl, le_rfl⟩
    · have hrec' := staircaseLoopGens_coord_bounds I r hd (stepRight hd a) a ha_hyp
        (Or.inr (Or.inr ⟨ha_np, rfl⟩)) hrec
      simp only [stepRight_apply, ↓reduceIte] at hrec'
      exact ⟨by omega, le_trans hrec'.2 ha_lt_b⟩
  · have hrec := staircaseLoopGens_coord_bounds I r hd (stepRight hd a) a ha_hyp
      (Or.inr (Or.inr ⟨ha_np, rfl⟩)) hβ
    have ha_le_b : a j₂ ≤ b j₂ := by
      rcases hstate with rfl | ⟨hb_np', _⟩ | ⟨_, rfl⟩
      · exact le_rfl
      · exact absurd hb_np' hb_np
      · simp [j₂, j₁, stepRight_apply, hne21]
    simp only [stepRight_apply, ↓reduceIte] at hrec
    exact ⟨by omega, le_trans hrec.2 ha_le_b⟩
  · rw [Finset.mem_singleton] at hβ
    subst hβ
    have ha_le_b : a j₁ = b j₁ := by
      rcases hstate with rfl | ⟨_, rfl⟩ | ⟨hb_np', _⟩
      · rfl
      · simp [j₁, j₂, stepDown_apply, hne12]
      · exact absurd hb_np2 hb_np'
    have hb1 := hyperrect_int_nonneg hb_hyp j₁
    have hb2 := hyperrect_int_nonneg hb_hyp j₂
    simp only [nonnegIntToExp_apply]
    rw [Int.ofNat_toNat, Int.ofNat_toNat, max_eq_left hb1, max_eq_left hb2, ha_le_b]
    exact ⟨le_rfl, le_rfl⟩
  · simp at hβ
termination_by staircaseMeasure I r hd a
decreasing_by
  · exact staircaseMeasure_stepDown ha_hyp
  · exact staircaseMeasure_stepRight ha_hyp
  · exact staircaseMeasure_stepRight ha_hyp

private lemma staircaseLoopGens_pairwise_ordered
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) (a b : Fin d → ℤ)
    (hb_hyp : intToReal b ∈ hyperrect I r)
    (hstate : a = b ∨
      (intToReal b ∈ r • newtonPolyhedron I ∧ a = stepDown hd b) ∨
      (intToReal b ∉ r • newtonPolyhedron I ∧ a = stepRight hd b))
    {β₁ β₂ : Fin d →₀ ℕ} (hβ₁ : β₁ ∈ staircaseLoopGens I r hd a b)
    (hβ₂ : β₂ ∈ staircaseLoopGens I r hd a b) (hne : β₁ ≠ β₂) :
    (β₁ (secondLastCoord hd) < β₂ (secondLastCoord hd) ∧
        β₂ (lastCoord (by omega : 0 < d)) < β₁ (lastCoord (by omega : 0 < d))) ∨
      (β₂ (secondLastCoord hd) < β₁ (secondLastCoord hd) ∧
        β₁ (lastCoord (by omega : 0 < d)) < β₂ (lastCoord (by omega : 0 < d))) := by
  classical
  let j₁ := secondLastCoord hd
  let j₂ := lastCoord (by omega : 0 < d)
  have hne12 : j₁ ≠ j₂ := secondLastCoord_ne_lastCoord hd
  rw [staircaseLoopGens_def, staircaseLoopRun] at hβ₁ hβ₂
  split_ifs at hβ₁ hβ₂ with ha_hyp ha_np hb_np hb_np2
  · exact staircaseLoopGens_pairwise_ordered I r hd (stepDown hd a) a ha_hyp
      (Or.inr (Or.inl ⟨ha_np, rfl⟩)) hβ₁ hβ₂ hne
  · have ha_eq_stepDown : a = stepDown hd b := by
      rcases hstate with rfl | ⟨_, rfl⟩ | ⟨hb_np', _⟩
      · exact absurd hb_np ha_np
      · rfl
      · exact absurd hb_np hb_np'
    have hb1 := hyperrect_int_nonneg hb_hyp j₁
    have hb2 := hyperrect_int_nonneg hb_hyp j₂
    have hb_pair (γ : Fin d →₀ ℕ) (hγ : γ ∈ staircaseLoopGens I r hd (stepRight hd a) a) :
        nonnegIntToExp b j₁ < γ j₁ ∧ γ j₂ < nonnegIntToExp b j₂ := by
      have hbnds := staircaseLoopGens_coord_bounds I r hd (stepRight hd a) a ha_hyp
        (Or.inr (Or.inr ⟨ha_np, rfl⟩)) hγ
      rw [ha_eq_stepDown] at hbnds
      simp only [stepRight_apply, stepDown_apply, ↓reduceIte] at hbnds
      simp only [nonnegIntToExp_apply]
      dsimp only [j₁, j₂] at hb1 hb2 ⊢
      omega
    rcases Finset.mem_insert.mp hβ₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hβ₂ with rfl | h2
    · exact (hne rfl).elim
    · exact Or.inl (hb_pair β₂ h2)
    · exact Or.inr (hb_pair β₁ h1)
    · exact staircaseLoopGens_pairwise_ordered I r hd (stepRight hd a) a ha_hyp
        (Or.inr (Or.inr ⟨ha_np, rfl⟩)) h1 h2 hne
  · exact staircaseLoopGens_pairwise_ordered I r hd (stepRight hd a) a ha_hyp
      (Or.inr (Or.inr ⟨ha_np, rfl⟩)) hβ₁ hβ₂ hne
  · rw [Finset.mem_singleton] at hβ₁ hβ₂
    exact (hne (hβ₁.trans hβ₂.symm)).elim
  · simp at hβ₁
termination_by staircaseMeasure I r hd a
decreasing_by
  · exact staircaseMeasure_stepDown ha_hyp
  · exact staircaseMeasure_stepRight ha_hyp
  · exact staircaseMeasure_stepRight ha_hyp

/-- On any single slice `a₀ ∈ staircaseStartPoints I r hd`, the exponents emitted by Algorithm 4
form an antichain with respect to coordinatewise order `≤`. -/
theorem isAntichain_staircaseLoopGens {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    (hd : 2 ≤ d) {a₀ : Fin d →₀ ℕ} (ha₀ : a₀ ∈ staircaseStartPoints I r hd) :
    IsAntichain (· ≤ ·)
      (staircaseLoopGens I r hd (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ)) :
        Set (Fin d →₀ ℕ)) := by
  intro β₁ hβ₁ β₂ hβ₂ hne hle
  have hb_hyp : intToReal (fun i ↦ (a₀ i : ℤ)) ∈ hyperrect I r := by
    rw [intToReal_expToReal]
    exact mem_hyperrectLatticePoints_iff.mp (mem_staircaseStartPoints_iff.mp ha₀).1
  rcases staircaseLoopGens_pairwise_ordered I r hd _ _ hb_hyp (Or.inl rfl) hβ₁ hβ₂ hne with
    ⟨_, h2⟩ | ⟨h1, _⟩
  · exact absurd (hle (lastCoord (by omega : 0 < d))) (not_le_of_gt h2)
  · exact absurd (hle (secondLastCoord hd)) (not_le_of_gt h1)

/-- Every exponent emitted by `staircaseLoopGens` starting from `a₀ ∈ staircaseStartPoints`
lies in `hyperrectGeneratorExponents I r`. -/
lemma staircaseLoopGens_subset_hyperrectGeneratorExponents {I : Ideal (MvPolynomial (Fin d) K)}
    {r : ℝ} (hd : 2 ≤ d) {a₀ : Fin d →₀ ℕ} (ha₀ : a₀ ∈ staircaseStartPoints I r hd) :
    staircaseLoopGens I r hd (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ)) ⊆
      hyperrectGeneratorExponents I r := by
  have hb_hyp : intToReal (fun i ↦ (a₀ i : ℤ)) ∈ hyperrect I r := by
    rw [intToReal_expToReal]
    exact mem_hyperrectLatticePoints_iff.mp (mem_staircaseStartPoints_iff.mp ha₀).1
  exact staircaseLoopGens_subset_hyperrectGeneratorExponents_aux I r hd _ _ hb_hyp

private lemma staircaseLoopGens_eq_other_coord_aux (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 2 ≤ d) (a b : Fin d → ℤ) (i : Fin d)
    (hi1 : i ≠ secondLastCoord hd) (hi2 : i ≠ lastCoord (by omega : 0 < d))
    (hab : a i = b i) (hb0 : 0 ≤ b i) {β : Fin d →₀ ℕ}
    (hβ : β ∈ staircaseLoopGens I r hd a b) :
    β i = Int.toNat (b i) := by
  classical
  rw [staircaseLoopGens_def, staircaseLoopRun] at hβ
  split_ifs at hβ with ha_hyp ha_np hb_np hb_np2
  · have hdown : stepDown hd a i = a i := by simp [stepDown_apply, hi2]
    exact (staircaseLoopGens_eq_other_coord_aux I r hd (stepDown hd a) a i hi1 hi2 hdown
      (hab ▸ hb0) hβ).trans (by rw [hab])
  · rcases Finset.mem_insert.mp hβ with rfl | hrec
    · simp
    · have hright : stepRight hd a i = a i := by simp [stepRight_apply, hi1]
      exact (staircaseLoopGens_eq_other_coord_aux I r hd (stepRight hd a) a i hi1 hi2 hright
        (hab ▸ hb0) hrec).trans (by rw [hab])
  · have hright : stepRight hd a i = a i := by simp [stepRight_apply, hi1]
    exact (staircaseLoopGens_eq_other_coord_aux I r hd (stepRight hd a) a i hi1 hi2 hright
      (hab ▸ hb0) hβ).trans (by rw [hab])
  · rw [Finset.mem_singleton] at hβ
    subst hβ
    simp
  · simp at hβ
termination_by staircaseMeasure I r hd a
decreasing_by
  · exact staircaseMeasure_stepDown ha_hyp
  · exact staircaseMeasure_stepRight ha_hyp
  · exact staircaseMeasure_stepRight ha_hyp

/-- Every generator exponent emitted by `staircaseLoopGens` on slice `a₀` agrees with `a₀` on
every coordinate other than the last two. -/
lemma staircaseLoopGens_eq_other_coord {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hd : 2 ≤ d)
    (a₀ : Fin d →₀ ℕ) {β : Fin d →₀ ℕ}
    (hβ : β ∈ staircaseLoopGens I r hd (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ)))
    {i : Fin d} (hi1 : i ≠ secondLastCoord hd) (hi2 : i ≠ lastCoord (by omega : 0 < d)) :
    β i = a₀ i := by
  simpa using staircaseLoopGens_eq_other_coord_aux I r hd _ _ i hi1 hi2 rfl
    (Int.natCast_nonneg _) hβ

/-- Slice completeness: for `0 < r` and `a₀ ∈ staircaseStartPoints I r hd`, every
`α ∈ hyperrectGeneratorExponents I r` sharing prefix coordinates with `a₀` is dominated by some
exponent emitted by `staircaseLoopGens` on slice `a₀`. -/
lemma exists_staircaseLoopGens_le_of_slice {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    (hr : 0 < r) (hd : 2 ≤ d) {a₀ : Fin d →₀ ℕ} (ha₀ : a₀ ∈ staircaseStartPoints I r hd)
    {α : Fin d →₀ ℕ} (hα : α ∈ hyperrectGeneratorExponents I r)
    (hslice : ∀ i, i ≠ secondLastCoord hd → i ≠ lastCoord (by omega : 0 < d) → α i = a₀ i) :
    ∃ β ∈ staircaseLoopGens I r hd (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ)), β ≤ α := by
  obtain ⟨ha₀_lat, ha₀_j1, ha₀_j2⟩ := mem_staircaseStartPoints_iff.mp ha₀
  obtain ⟨_, hα_bnds⟩ := mem_hyperrectLatticePoints_iff_bounds.mp
    (mem_hyperrectLatticePoints_iff.mpr (mem_hyperrectGeneratorExponents_iff.mp hα).2)
  have hinv : ((a₀ (secondLastCoord hd) : ℤ) ≤ (α (secondLastCoord hd) : ℤ) ∧
      (α (lastCoord (by omega : 0 < d)) : ℤ) ≤ (a₀ (lastCoord (by omega : 0 < d)) : ℤ)) ∨
      (intToReal (fun i ↦ (a₀ i : ℤ)) ∈ r • newtonPolyhedron I ∧
        (a₀ (secondLastCoord hd) : ℤ) ≤ (α (secondLastCoord hd) : ℤ) ∧
        (a₀ (lastCoord (by omega : 0 < d)) : ℤ) ≤ (α (lastCoord (by omega : 0 < d)) : ℤ) ∧
        (fun i ↦ (a₀ i : ℤ)) = stepDown hd (fun i ↦ (a₀ i : ℤ))) :=
    Or.inl ⟨by rw [ha₀_j1]; exact Int.ofNat_le.mpr (hα_bnds (secondLastCoord hd)).1,
      by rw [ha₀_j2]; exact Int.ofNat_le.mpr (hα_bnds (lastCoord (by omega : 0 < d))).2⟩
  exact staircaseLoopGens_complete_slice_aux hr hd a₀ ha₀ hα hslice _ _
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (by rw [ha₀_j1]) (by rw [ha₀_j2]) hinv

/-- Every generator exponent produced by Algorithm 4 lies in `hyperrectGeneratorExponents I r`. -/
theorem staircaseGeneratorExponents_subset_hyperrectGeneratorExponents
    {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 ≤ r) (hd : 0 < d) :
    staircaseGeneratorExponents I r hd ⊆ hyperrectGeneratorExponents I r := by
  intro α hα
  rw [staircaseGeneratorExponents_def] at hα
  split_ifs at hα with hd2 hne
  · rw [Finset.mem_biUnion] at hα
    obtain ⟨a₀, ha₀, hα_loop⟩ := hα
    have hb_hyp : intToReal (fun i ↦ (a₀ i : ℤ)) ∈ hyperrect I r := by
      rw [intToReal_expToReal]
      exact mem_hyperrectLatticePoints_iff.mp (mem_staircaseStartPoints_iff.mp ha₀).1
    exact staircaseLoopGens_subset_hyperrectGeneratorExponents_aux I r hd2 _ _ hb_hyp hα_loop
  · rw [Finset.mem_singleton] at hα
    subst hα
    have hmin_le : minScaledVertexCoord I r ⟨0, hd⟩ ≤ maxScaledVertexCoord I r ⟨0, hd⟩ :=
      minScaledVertexCoord_le_maxScaledVertexCoord hne ⟨0, hd⟩
    have hd_eq : d = 1 := by omega
    have hlat : Finsupp.single ⟨0, hd⟩ (minScaledVertexCoord I r ⟨0, hd⟩) ∈
        hyperrectLatticePoints I r := by
      rw [mem_hyperrectLatticePoints_iff_bounds]
      refine ⟨hne, fun i ↦ ?_⟩
      have hi : i = ⟨0, hd⟩ := Fin.ext (by omega)
      subst hi
      simpa using hmin_le
    rw [mem_hyperrectGeneratorExponents_iff]
    refine ⟨?_, mem_hyperrectLatticePoints_iff.mp hlat⟩
    obtain ⟨v, hv, hvi⟩ := exists_mem_scaledVertices_eq_minScaledVertexCoord hne ⟨0, hd⟩
    obtain ⟨β, hβ, hnat⟩ := mem_scaledVertices_iff.mp hv
    have hv_eq : Finsupp.single ⟨0, hd⟩ (minScaledVertexCoord I r ⟨0, hd⟩) = v := by
      ext i
      have hi : i = ⟨0, hd⟩ := Fin.ext (by omega)
      subst hi
      simp [hvi]
    rw [hv_eq, ← hnat]
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp only [zero_smul, natCeilVec_zero, map_zero]
      exact ⟨expToReal β, newtonPolytope_subset_newtonPolyhedron I
        (expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp hβ)), zero_smul ℝ _⟩
    · refine smul_newtonPolyhedron_upward_closed hr_pos ?_ (le_expToReal_natCeilVec _)
      exact ⟨expToReal β, expToReal_mem_newtonPolyhedron
        (minimalMonomialExponents_subset_monomialUpperSet I (mem_minimalMonomialFinset_iff.mp hβ)),
        rfl⟩
  · simp at hα

/-- Every monomial returned by Algorithm 4 belongs to `hyperrectGenerators I r`. -/
theorem staircaseGenerators_subset_hyperrectGenerators
    {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 ≤ r) (hd : 0 < d) :
    staircaseGenerators I r hd ⊆ hyperrectGenerators I r := by
  intro f hf
  obtain ⟨α, hα, rfl⟩ := mem_staircaseGenerators_iff.mp hf
  exact mem_hyperrectGenerators_iff.mpr
    ⟨α, staircaseGeneratorExponents_subset_hyperrectGeneratorExponents hr hd hα, rfl⟩

/-- When `scaledVertices I 0` is nonempty, `hyperrectLatticePoints I 0` is `{0}`. -/
lemma hyperrectLatticePoints_zero_eq_singleton {I : Ideal (MvPolynomial (Fin d) K)}
    (hne : (scaledVertices I 0).Nonempty) :
    hyperrectLatticePoints I 0 = {0} := by
  ext α
  rw [mem_hyperrectLatticePoints_iff_bounds]
  have hscaled : ∀ v ∈ scaledVertices I 0, v = 0 := by
    intro v hv
    obtain ⟨β, _, rfl⟩ := mem_scaledVertices_iff.mp hv
    simp
  have hmin0 : ∀ i, minScaledVertexCoord I 0 i = 0 := fun i ↦ by
    obtain ⟨v, hv, hvi⟩ := exists_mem_scaledVertices_eq_minScaledVertexCoord hne i
    rw [← hvi, hscaled v hv, Finsupp.zero_apply]
  have hmax0 : ∀ i, maxScaledVertexCoord I 0 i = 0 := fun i ↦ by
    apply le_antisymm _ (Nat.zero_le _)
    rw [maxScaledVertexCoord_def]
    exact Finset.sup_le fun v hv ↦ by rw [hscaled v hv, Finsupp.zero_apply]
  simp only [hne, true_and, hmin0, hmax0, Nat.le_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ by ext i; exact (h i).2, fun h i ↦ by subst h; simp⟩

/-- At `r = 0`, when `scaledVertices I 0` is nonempty, `staircaseLoopGens` starting from `0`
contains `0`. -/
lemma staircaseLoopGens_zero_eq_singleton {I : Ideal (MvPolynomial (Fin d) K)}
    (hd2 : 2 ≤ d) (hne : (scaledVertices I 0).Nonempty) :
    (0 : Fin d →₀ ℕ) ∈ staircaseLoopGens I 0 hd2 (fun _ ↦ 0) (fun _ ↦ 0) := by
  classical
  have hlat0 : (0 : Fin d →₀ ℕ) ∈ hyperrectLatticePoints I 0 := by
    rw [hyperrectLatticePoints_zero_eq_singleton hne]; simp
  have h0_hyp : intToReal (fun _ : Fin d ↦ (0 : ℤ)) ∈ hyperrect I 0 := by
    simpa using mem_hyperrectLatticePoints_iff.mp hlat0
  have h0_np : intToReal (fun _ : Fin d ↦ (0 : ℤ)) ∈ (0 : ℝ) • newtonPolyhedron I := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨β, hβ, _⟩ := mem_scaledVertices_iff.mp hv
    exact ⟨expToReal β, expToReal_mem_newtonPolyhedron
      (minimalMonomialExponents_subset_monomialUpperSet I (mem_minimalMonomialFinset_iff.mp hβ)),
      by ext i; simp⟩
  have hdown_not : intToReal (stepDown hd2 (fun _ : Fin d ↦ (0 : ℤ))) ∉ hyperrect I 0 := by
    intro hmem
    have h0_le := (hyperrect_int_bounds hmem (lastCoord (by omega : 0 < d))).1
    simp only [stepDown_apply, ↓reduceIte] at h0_le
    omega
  rw [staircaseLoopGens_def, staircaseLoopRun]
  simp only [h0_hyp, h0_np, ↓reduceIte]
  rw [staircaseLoopRun]
  simp only [hdown_not, h0_np, ↓reduceIte]
  rw [Finset.mem_singleton]
  ext i
  simp

private lemma exists_staircaseGeneratorExponents_le {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : IsMonomialIdeal I) {r : ℝ} (hr : 0 ≤ r) (hd : 0 < d) {α : Fin d →₀ ℕ}
    (hα : α ∈ hyperrectGeneratorExponents I r) :
    ∃ β ∈ staircaseGeneratorExponents I r hd, β ≤ α := by
  have hα_hyp := (mem_hyperrectGeneratorExponents_iff.mp hα).2
  have hα_lat := mem_hyperrectLatticePoints_iff.mpr hα_hyp
  obtain ⟨hne, hα_bnds⟩ := mem_hyperrectLatticePoints_iff_bounds.mp hα_lat
  by_cases hd2 : 2 ≤ d
  · rw [staircaseGeneratorExponents_eq_of_two_le I r hd2]
    rcases hr.eq_or_lt with rfl | hr_pos
    · have hα0 : α = 0 := by simpa [hyperrectLatticePoints_zero_eq_singleton hne] using hα_lat
      subst hα0
      have h0_start : (0 : Fin d →₀ ℕ) ∈ staircaseStartPoints I 0 hd2 := by
        rw [mem_staircaseStartPoints_iff]
        have h0_lat : (0 : Fin d →₀ ℕ) ∈ hyperrectLatticePoints I 0 := by
          rw [hyperrectLatticePoints_zero_eq_singleton hne]; simp
        have hbnds := (mem_hyperrectLatticePoints_iff_bounds.mp h0_lat).2
        have hm1 : minScaledVertexCoord I 0 (secondLastCoord hd2) = 0 :=
          Nat.eq_zero_of_le_zero ((hbnds (secondLastCoord hd2)).1)
        have hm2 : maxScaledVertexCoord I 0 (lastCoord (by omega : 0 < d)) = 0 := by
          apply le_antisymm _ (Nat.zero_le _)
          rw [maxScaledVertexCoord_def]
          exact Finset.sup_le fun v hv ↦ by
            obtain ⟨β, _, rfl⟩ := mem_scaledVertices_iff.mp hv
            simp
        exact ⟨h0_lat, by simp [hm1], by simp [hm2]⟩
      refine ⟨0, Finset.mem_biUnion.mpr ⟨0, h0_start, ?_⟩, le_rfl⟩
      simpa using staircaseLoopGens_zero_eq_singleton hd2 hne
    · let j₁ := secondLastCoord hd2
      let j₂ := lastCoord (by omega : 0 < d)
      let a₀ : Fin d →₀ ℕ := updateCoord (updateCoord α j₁ (minScaledVertexCoord I r j₁))
        j₂ (maxScaledVertexCoord I r j₂)
      have hne12 : j₁ ≠ j₂ := secondLastCoord_ne_lastCoord hd2
      have ha₀_start : a₀ ∈ staircaseStartPoints I r hd2 := by
        rw [mem_staircaseStartPoints_iff]
        refine ⟨mem_hyperrectLatticePoints_iff_bounds.mpr ⟨hne, fun i ↦ ?_⟩, ?_, ?_⟩
        · by_cases hi2 : i = j₂
          · subst hi2
            simp [a₀, minScaledVertexCoord_le_maxScaledVertexCoord hne j₂]
          · by_cases hi1 : i = j₁
            · subst hi1
              simp [a₀, hi2, minScaledVertexCoord_le_maxScaledVertexCoord hne j₁]
            · simpa [a₀, hi1, hi2] using hα_bnds i
        · simp [a₀, j₁, hne12]
        · simp [a₀, j₂]
      have hslice : ∀ i, i ≠ j₁ → i ≠ j₂ → α i = a₀ i := fun i hi1 hi2 ↦ by
        simp [a₀, hi1, hi2]
      have hinv : ((a₀ j₁ : ℤ) ≤ (α j₁ : ℤ) ∧ (α j₂ : ℤ) ≤ (a₀ j₂ : ℤ)) ∨
          (intToReal (fun i ↦ (a₀ i : ℤ)) ∈ r • newtonPolyhedron I ∧
            (a₀ j₁ : ℤ) ≤ (α j₁ : ℤ) ∧ (a₀ j₂ : ℤ) ≤ (α j₂ : ℤ) ∧
            (fun i ↦ (a₀ i : ℤ)) = stepDown hd2 (fun i ↦ (a₀ i : ℤ))) := by
        refine Or.inl ⟨?_, ?_⟩
        · simp only [a₀, updateCoord_apply, hne12, ↓reduceIte]
          exact Int.ofNat_le.mpr (hα_bnds j₁).1
        · simp only [a₀, updateCoord_apply, ↓reduceIte]
          exact Int.ofNat_le.mpr (hα_bnds j₂).2
      obtain ⟨β, hβ_loop, hβ_le⟩ := staircaseLoopGens_complete_slice_aux hr_pos hd2 a₀ ha₀_start
        hα hslice (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ))
        (fun i hi1 hi2 ↦ rfl) (fun i hi1 hi2 ↦ rfl)
        (by simp [a₀, j₁, hne12]) (by simp [a₀, j₂]) hinv
      exact ⟨β, Finset.mem_biUnion.mpr ⟨a₀, ha₀_start, hβ_loop⟩, hβ_le⟩
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    rw [staircaseGeneratorExponents_eq_one]
    simp only [hne, ↓reduceIte, Finset.mem_singleton]
    refine ⟨Finsupp.single (0 : Fin 1) (minScaledVertexCoord I r 0), rfl, fun i ↦ ?_⟩
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    simpa using (hα_bnds 0).1

/-- Proposition 4.9 (`\label{thm:staircasealg}`), generating property for all `0 < d`:
for a monomial ideal `I` and `0 ≤ r`, Algorithm 4 returns a generating set for `realPower I r`. -/
theorem ideal_span_staircaseGenerators_eq_realPower (hd : 0 < d)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) {r : ℝ} (hr : 0 ≤ r) :
    Ideal.span (staircaseGenerators I r hd : Set (MvPolynomial (Fin d) K)) = realPower I r := by
  refine le_antisymm ?_ ?_
  · rw [← ideal_span_hyperrectGenerators_eq_realPower hI hr]
    exact Ideal.span_mono
      (Finset.coe_subset.mpr (staircaseGenerators_subset_hyperrectGenerators hr hd))
  · rw [← ideal_span_hyperrectGenerators_eq_realPower hI hr, Ideal.span_le]
    rintro _ hmem
    obtain ⟨α, hα, rfl⟩ := mem_hyperrectGenerators_iff.mp (Finset.mem_coe.mp hmem)
    obtain ⟨β, hβ_mem, hβα⟩ := exists_staircaseGeneratorExponents_le hI hr hd hα
    exact monomial_one_mem_of_le hβα
      (Ideal.subset_span (mem_staircaseGenerators_iff.mpr ⟨β, hβ_mem, rfl⟩))

private lemma minimalMonomialFinset_of_subsingleton [Subsingleton K]
    (I : Ideal (MvPolynomial (Fin d) K)) :
    minimalMonomialFinset I = {0} := by
  ext α
  rw [mem_minimalMonomialFinset_iff, mem_minimalMonomialExponents_iff]
  constructor
  · intro hα
    have h0mem : (0 : Fin d →₀ ℕ) ∈ monomialUpperSet I :=
      mem_monomialUpperSet_iff.mpr ((Subsingleton.elim (monomial 0 (1 : K)) 0).symm ▸ I.zero_mem)
    exact Finset.mem_singleton.mpr (hα.eq_of_le h0mem bot_le).symm
  · intro hα
    rw [Finset.mem_singleton] at hα
    subst hα
    refine ⟨mem_monomialUpperSet_iff.mpr ((Subsingleton.elim (monomial 0 (1 : K)) 0).symm ▸
      I.zero_mem), fun β _ _ ↦ bot_le⟩

private lemma scaledVertices_of_subsingleton [Subsingleton K]
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    scaledVertices I r = {0} := by
  rw [scaledVertices_def, minimalMonomialFinset_of_subsingleton]
  simp

private lemma hyperrectLatticePoints_of_subsingleton [Subsingleton K]
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    hyperrectLatticePoints I r = {0} := by
  have hsv : scaledVertices I r = {0} := scaledVertices_of_subsingleton I r
  have hne : (scaledVertices I r).Nonempty := by rw [hsv]; exact ⟨0, by simp⟩
  have hmin : ∀ i, minScaledVertexCoord I r i = 0 := fun i ↦ by
    obtain ⟨v, hv, hvi⟩ := exists_mem_scaledVertices_eq_minScaledVertexCoord hne i
    rw [hsv, Finset.mem_singleton] at hv
    rw [← hvi, hv, Finsupp.zero_apply]
  have hmax : ∀ i, maxScaledVertexCoord I r i = 0 := fun i ↦ by
    rw [maxScaledVertexCoord_def, hsv, Finset.sup_singleton, Finsupp.zero_apply]
  ext α
  rw [mem_hyperrectLatticePoints_iff_bounds]
  simp only [hne, true_and, hmin, hmax, Nat.le_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ by ext i; exact (h i).2, fun h i ↦ by subst h; simp⟩

/-- Proposition 4.9 (`\label{thm:staircasealg}`), `d = 1`: Algorithm 4 returns the minimal
monomial generating set `minimalMonomialFinset (realPower I r)`. -/
theorem staircaseGeneratorExponents_eq_minimalMonomialFinset_one
    {I : Ideal (MvPolynomial (Fin 1) K)} (hI : IsMonomialIdeal I) {r : ℝ} (hr : 0 ≤ r) :
    staircaseGeneratorExponents I r (by omega : 0 < 1) =
      minimalMonomialFinset (realPower I r) := by
  classical
  by_cases hK : Nontrivial K
  · have hanti : IsAntichain (· ≤ ·)
        (staircaseGeneratorExponents I r (by omega : 0 < 1) : Set (Fin 1 →₀ ℕ)) := by
      rw [staircaseGeneratorExponents_eq_one]
      split_ifs
      · simp only [Finset.coe_singleton]
        exact Set.pairwise_singleton _ _
      · simp only [Finset.coe_empty]
        exact Set.pairwise_empty _
    have hspan : realPower I r = Ideal.span ((fun α : Fin 1 →₀ ℕ ↦ monomial α (1 : K)) ''
        (staircaseGeneratorExponents I r (by omega : 0 < 1) : Set (Fin 1 →₀ ℕ))) := by
      rw [← ideal_span_staircaseGenerators_eq_realPower (by omega : 0 < 1) hI hr,
        staircaseGenerators_def, @Finset.coe_image _ _ (Classical.decEq _)]
    rw [← Finset.coe_inj, coe_minimalMonomialFinset]
    exact ((isMonomialIdeal_realPower I r).eq_minimalMonomialExponents_iff).mpr ⟨hanti, hspan⟩
  · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
    rw [minimalMonomialFinset_of_subsingleton, staircaseGeneratorExponents_eq_one]
    have hsv : scaledVertices I r = {0} := scaledVertices_of_subsingleton I r
    have hne : (scaledVertices I r).Nonempty := by rw [hsv]; exact ⟨0, by simp⟩
    have hmin0 : minScaledVertexCoord I r 0 = 0 := by
      obtain ⟨v, hv, hvi⟩ := exists_mem_scaledVertices_eq_minScaledVertexCoord hne 0
      rw [hsv, Finset.mem_singleton] at hv
      rw [← hvi, hv, Finsupp.zero_apply]
    simp [hne, hmin0]

/-- Proposition 4.9 (`\label{thm:staircasealg}`), `d = 2`: Algorithm 4 returns the minimal
monomial generating set `minimalMonomialFinset (realPower I r)`. -/
theorem staircaseGeneratorExponents_eq_minimalMonomialFinset_two
    {I : Ideal (MvPolynomial (Fin 2) K)} (hI : IsMonomialIdeal I) {r : ℝ} (hr : 0 ≤ r) :
    staircaseGeneratorExponents I r (by omega : 0 < 2) =
      minimalMonomialFinset (realPower I r) := by
  classical
  by_cases hK : Nontrivial K
  · have hanti : IsAntichain (· ≤ ·)
        (staircaseGeneratorExponents I r (by omega : 0 < 2) : Set (Fin 2 →₀ ℕ)) := by
      rw [staircaseGeneratorExponents_eq_of_two_le I r (le_refl 2)]
      by_cases hne : (staircaseStartPoints I r (le_refl 2)).Nonempty
      · obtain ⟨a₀, ha₀⟩ := hne
        have huniq : staircaseStartPoints I r (le_refl 2) = {a₀} := by
          ext b
          rw [Finset.mem_singleton]
          refine ⟨fun hb ↦ ?_, fun hb ↦ hb ▸ ha₀⟩
          obtain ⟨_, hb1, hb2⟩ := mem_staircaseStartPoints_iff.mp hb
          obtain ⟨_, ha1, ha2⟩ := mem_staircaseStartPoints_iff.mp ha₀
          have h0 : (0 : Fin 2) = secondLastCoord (le_refl 2) := Fin.ext rfl
          have h1 : (1 : Fin 2) = lastCoord (by omega : 0 < 2) := Fin.ext (by simp)
          ext i
          fin_cases i
          · change b 0 = a₀ 0; rw [h0]; exact hb1.trans ha1.symm
          · change b 1 = a₀ 1; rw [h1]; exact hb2.trans ha2.symm
        rw [huniq, Finset.singleton_biUnion]
        exact isAntichain_staircaseLoopGens (le_refl 2) ha₀
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.biUnion_empty, Finset.coe_empty]
        exact Set.pairwise_empty _
    have hspan : realPower I r = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : K)) ''
        (staircaseGeneratorExponents I r (by omega : 0 < 2) : Set (Fin 2 →₀ ℕ))) := by
      rw [← ideal_span_staircaseGenerators_eq_realPower (by omega : 0 < 2) hI hr,
        staircaseGenerators_def, @Finset.coe_image _ _ (Classical.decEq _)]
    rw [← Finset.coe_inj, coe_minimalMonomialFinset]
    exact ((isMonomialIdeal_realPower I r).eq_minimalMonomialExponents_iff).mpr ⟨hanti, hspan⟩
  · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
    rw [minimalMonomialFinset_of_subsingleton,
      staircaseGeneratorExponents_eq_of_two_le I r (le_refl 2)]
    have hsv_eq : scaledVertices I r = {0} := scaledVertices_of_subsingleton I r
    have hlat_eq : hyperrectLatticePoints I r = {0} := hyperrectLatticePoints_of_subsingleton I r
    have hne : (scaledVertices I r).Nonempty := by rw [hsv_eq]; exact ⟨0, by simp⟩
    have hmin : ∀ i, minScaledVertexCoord I r i = 0 := fun i ↦ by
      obtain ⟨v, hv, hvi⟩ := exists_mem_scaledVertices_eq_minScaledVertexCoord hne i
      rw [hsv_eq, Finset.mem_singleton] at hv
      rw [← hvi, hv, Finsupp.zero_apply]
    have hmax : ∀ i, maxScaledVertexCoord I r i = 0 := fun i ↦ by
      rw [maxScaledVertexCoord_def, hsv_eq, Finset.sup_singleton, Finsupp.zero_apply]
    have hstart_eq : staircaseStartPoints I r (le_refl 2) = {0} := by
      ext α
      rw [mem_staircaseStartPoints_iff, hlat_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl; simp [hmin, hmax]
    have h0_np : intToReal (fun _ : Fin 2 ↦ (0 : ℤ)) ∈ r • newtonPolyhedron I := by
      have h0_mem : (0 : Fin 2 → ℝ) ∈ newtonPolyhedron I := by
        rw [newtonPolyhedron_def]
        exact subset_convexHull ℝ _ ⟨0, mem_monomialUpperSet_iff.mpr
          ((Subsingleton.elim (monomial 0 (1 : K)) 0).symm ▸ I.zero_mem), map_zero _⟩
      exact ⟨0, h0_mem, by ext i; simp⟩
    have h0_hyp : intToReal (fun _ : Fin 2 ↦ (0 : ℤ)) ∈ hyperrect I r := by
      simpa using mem_hyperrectLatticePoints_iff.mp (by rw [hlat_eq]; simp : (0 : Fin 2 →₀ ℕ) ∈ _)
    have hdown_not :
        intToReal (stepDown (le_refl 2) (fun _ : Fin 2 ↦ (0 : ℤ))) ∉ hyperrect I r := by
      intro hmem
      have h0_le := (hyperrect_int_bounds hmem (lastCoord (by omega : 0 < 2))).1
      simp only [stepDown_apply, ↓reduceIte] at h0_le
      omega
    rw [hstart_eq, Finset.singleton_biUnion]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero]
    rw [staircaseLoopGens_def, staircaseLoopRun]
    simp only [h0_hyp, h0_np, ↓reduceIte]
    rw [staircaseLoopRun]
    simp only [hdown_not, h0_np, ↓reduceIte]
    ext α
    simp [Finset.mem_singleton, Finsupp.ext_iff]

end StaircaseCorrectness

end Papers.arxiv_2101_10462
