module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "The automorphisms group and
   the classification of gradings of finite dimensional associative algebras", arXiv:2105.12669
   (v1), https://arxiv.org/abs/2105.12669, DOI: https://doi.org/10.1007/s00025-021-01509-z.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Bialgebra.GroupGrading
public import Papers.arxiv_2105_12669.AutomorphismsAndGradings
public import Papers.arxiv_2105_12669.BasisPresentation

import Mathlib.Data.Matrix.Basis
import TauCeti.Algebra.DualNumber.Basic

/-!
# Example 2: Upper-Triangular $2 \times 2$ Matrices and Presentation Audit

Formalizes Example `\exlabel{a(A)2}` for the upper-triangular $2 \times 2$ matrix algebra
$A = \begin{pmatrix} k & k \\ 0 & k \end{pmatrix} \subseteq M_2(k)$ over an arbitrary field $k$:

1. Instantiates $A$ canonically as
   `Matrix.blockTriangularSubalgebra k k (_root_.id : Fin 2 → Fin 2)` with ordered basis
   `{e₁ = I₂, e₂ = e₁₂, e₃ = e₂₂}` and verifies the structure constants
   `\tau_{1,j}^j = \tau_{j,1}^j = \tau_{2,3}^2 = \tau_{3,3}^3 = 1` (in 1-based indexing).
2. Constructs the complete 15-relation generators-and-relations presentation
   `UpperTriangularCoendRep k` of $a(A)$ and proves the $k$-algebra isomorphism
   `UpperTriangularCoendRep k ≃ₐ[k] CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k)`.
3. Commits compiling counterexamples over arbitrary fields $k$ for each of the three statement
   discrepancies in the compiled Example `\exlabel{a(A)2}` (`main.tex` lines 790–819):
   - `e21_notMem_upperTriangular2`: the stated basis vector `e₂₁` does not belong to the
     upper-triangular algebra `UpperTriangular2 k`;
   - `paper_rel223_fails_in_coendAlg`: the relation
     `x₁₂ x₂₃ + x₂₃ x₁₃ + x₂₂ x₃₃ = x₂₂` (where `x₂₃ x₁₃` appears in place of `x₂₂ x₁₃`)
     does not hold in `CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k)`;
   - `paper_omitted_333_independent` and `paper_omitted_332_independent`: the two omitted
     relations `x₁₃ x₃₂ + x₃₃ (x₁₂ + x₃₂) = 0` (`(3,3,2)`) and
     `x₁₃ x₃₃ + x₃₃ (x₁₃ + x₃₃) = x₃₃` (`(3,3,3)`) are independent of the 13 relations listed
     in `main.tex` (even after correcting `x₂₃ x₁₃` to `x₂₂ x₁₃`).
4. Provides concrete intended-domain automorphism and non-trivial `ℤ/2ℤ`-grading witnesses on
   `UpperTriangular2 ℚ` instantiating `\thlabel{automorf}`, `\prlabel{graduari}`, and
   `\thlabel{nouaclas}`.

## Main declarations

- `Papers.arxiv_2105_12669.CoendAlg.UpperTriangular2`: canonical upper-triangular $2 \times 2$
  subalgebra `Matrix.blockTriangularSubalgebra k k (_root_.id : Fin 2 → Fin 2)`.
- `Papers.arxiv_2105_12669.CoendAlg.upperTriangularBasis`: ordered basis `{I₂, e₁₂, e₂₂}` of
  `UpperTriangular2 k`.
- `Papers.arxiv_2105_12669.CoendAlg.UpperTriangularCoendRel`,
  `Papers.arxiv_2105_12669.CoendAlg.UpperTriangularCoendRep`,
  `Papers.arxiv_2105_12669.CoendAlg.UpperTriangularCoendRep.equivCoendAlg`: repaired 15-relation
  presentation of $a(T_2(k))$ and isomorphism onto
  `CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k)`.
- `Papers.arxiv_2105_12669.CoendAlg.e21_notMem_upperTriangular2`,
  `Papers.arxiv_2105_12669.CoendAlg.paper_rel223_fails_in_coendAlg`,
  `Papers.arxiv_2105_12669.CoendAlg.PaperUpperTriangularRel`,
  `Papers.arxiv_2105_12669.CoendAlg.PaperUpperTriangularFixedRel`,
  `Papers.arxiv_2105_12669.CoendAlg.paper_omitted_333_independent`,
  `Papers.arxiv_2105_12669.CoendAlg.paper_omitted_332_independent`: compiling
  presentation-discrepancy counterexamples over any field `k`.
- `Papers.arxiv_2105_12669.CoendAlg.upperTriangularShear_witness`,
  `Papers.arxiv_2105_12669.CoendAlg.upperTriangularParityGrading_witness`: concrete
  noncommutative automorphism and grading witnesses over `ℚ`.

## Source correspondence

- `main.tex`: Section 2, Example ``.

## Formalization notes

See `Papers/arxiv_2105_12669/README.md` (`## Formalization Notes`) for the three verified
discrepancies in `main.tex` lines 790–819 (`e₂₁` vs. `e₁₂`, `x₂₃ x₁₃` vs. `x₂₂ x₁₃`, and the
omitted `(3,3,2)` and `(3,3,3)` relations).
-/

@[expose] public section

namespace Papers.arxiv_2105_12669

open Algebra
open Algebra.CoendAlg
open scoped DirectSum TensorProduct

namespace CoendAlg

universe u

section UpperTriangularCarrier

/-- The upper-triangular `2 × 2` matrix `k`-subalgebra `T₂(k) ⊆ M₂(k)`. -/
abbrev UpperTriangular2 (k : Type u) [CommRing k] :
    Subalgebra k (Matrix (Fin 2) (Fin 2) k) :=
  Matrix.blockTriangularSubalgebra k k (_root_.id : Fin 2 → Fin 2)

/-- The strictly upper-triangular matrix unit `e₁₂` in `UpperTriangular2 k`. -/
def utE12 (k : Type u) [CommRing k] : UpperTriangular2 k :=
  ⟨Matrix.single 0 1 1, Matrix.blockTriangular_single (Fin.zero_le 1) 1⟩

/-- The lower-right diagonal matrix unit `e₂₂` in `UpperTriangular2 k`. -/
def utE22 (k : Type u) [CommRing k] : UpperTriangular2 k :=
  ⟨Matrix.single 1 1 1, Matrix.blockTriangular_single le_rfl 1⟩

/-- `k`-linear equivalence `UpperTriangular2 k ≃ₗ[k] (Fin 3 → k)` in coordinates of
`{I₂, e₁₂, e₂₂}`. -/
def upperTriangularEquivFun (k : Type u) [CommRing k] :
    UpperTriangular2 k ≃ₗ[k] (Fin 3 → k) where
  toFun M i := if i = 0 then M.1 0 0 else if i = 1 then M.1 0 1 else M.1 1 1 - M.1 0 0
  invFun v :=
    ⟨Matrix.of (fun r c : Fin 2 ↦
      if r = 0 then (if c = 0 then v 0 else v 1) else (if c = 0 then 0 else v 0 + v 2)),
      fun r c hrc ↦ by
        fin_cases r <;> fin_cases c <;>
          first | rfl | exact absurd hrc (by decide : ¬ (_root_.id _ < _root_.id _))⟩
  left_inv M := by
    apply Subtype.ext
    ext r c
    have h10 : M.1 1 0 = 0 := M.2 (by decide : _root_.id (0 : Fin 2) < _root_.id 1)
    fin_cases r <;> fin_cases c <;> simp [h10]
  right_inv v := by
    ext i
    fin_cases i <;> simp
  map_add' M N := by
    ext i
    fin_cases i <;> simp [sub_add_sub_comm]
  map_smul' c M := by
    ext i
    fin_cases i <;> simp [smul_eq_mul, mul_sub]

/-- Ordered basis `{e₀ = I₂, e₁ = e₁₂, e₂ = e₂₂}` of `UpperTriangular2 k`. -/
noncomputable def upperTriangularBasis (k : Type u) [Field k] :
    Module.Basis (Fin 3) k (UpperTriangular2 k) :=
  Module.Basis.ofEquivFun (upperTriangularEquivFun k)

@[simp]
theorem upperTriangularBasis_zero (k : Type u) [Field k] :
    upperTriangularBasis k 0 = 1 := by
  apply Subtype.ext
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [upperTriangularBasis, upperTriangularEquivFun]

@[simp]
theorem upperTriangularBasis_one (k : Type u) [Field k] :
    upperTriangularBasis k 1 = utE12 k := by
  apply Subtype.ext
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [upperTriangularBasis, upperTriangularEquivFun, utE12, Matrix.single]

@[simp]
theorem upperTriangularBasis_two (k : Type u) [Field k] :
    upperTriangularBasis k 2 = utE22 k := by
  apply Subtype.ext
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [upperTriangularBasis, upperTriangularEquivFun, utE22, Matrix.single]

@[simp]
theorem utE12_mul_utE12 (k : Type u) [CommRing k] : utE12 k * utE12 k = 0 := by
  apply Subtype.ext
  change Matrix.single (0 : Fin 2) 1 (1 : k) * Matrix.single 0 1 1 = 0
  exact Matrix.single_mul_single_of_ne (1 : k) (0 : Fin 2) 1 0 (by decide : (1 : Fin 2) ≠ 0) 1

@[simp]
theorem utE12_mul_utE22 (k : Type u) [CommRing k] : utE12 k * utE22 k = utE12 k := by
  apply Subtype.ext
  change Matrix.single (0 : Fin 2) 1 (1 : k) * Matrix.single 1 1 1 = Matrix.single 0 1 1
  simp [Matrix.single_mul_single_same]

@[simp]
theorem utE22_mul_utE12 (k : Type u) [CommRing k] : utE22 k * utE12 k = 0 := by
  apply Subtype.ext
  change Matrix.single (1 : Fin 2) 1 (1 : k) * Matrix.single 0 1 1 = 0
  exact Matrix.single_mul_single_of_ne (1 : k) (1 : Fin 2) 1 0 (by decide : (1 : Fin 2) ≠ 0) 1

@[simp]
theorem utE22_mul_utE22 (k : Type u) [CommRing k] : utE22 k * utE22 k = utE22 k := by
  apply Subtype.ext
  change Matrix.single (1 : Fin 2) 1 (1 : k) * Matrix.single 1 1 1 = Matrix.single 1 1 1
  simp [Matrix.single_mul_single_same]

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) : P x := by
  fin_cases x
  · exact h0
  · exact h1
  · exact h2

@[simp]
private theorem upperTriangularBasis_repr_one (k : Type u) [Field k] (a : Fin 3) :
    (upperTriangularBasis k).repr 1 a = if a = 0 then 1 else 0 := by
  rw [← upperTriangularBasis_zero k, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

@[simp]
private theorem upperTriangularBasis_repr_utE12 (k : Type u) [Field k] (a : Fin 3) :
    (upperTriangularBasis k).repr (utE12 k) a = if a = 1 then 1 else 0 := by
  rw [← upperTriangularBasis_one k, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

@[simp]
private theorem upperTriangularBasis_repr_utE22 (k : Type u) [Field k] (a : Fin 3) :
    (upperTriangularBasis k).repr (utE22 k) a = if a = 2 then 1 else 0 := by
  rw [← upperTriangularBasis_two k, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Structure constants of `upperTriangularBasis k` matching
`τ_{1,j}^j = τ_{j,1}^j = τ_{2,3}^2 = τ_{3,3}^3 = 1` (in 0-indexed `Fin 3`). -/
theorem upperTriangularBasis_repr_mul (k : Type u) [Field k] (s t a : Fin 3) :
    (upperTriangularBasis k).repr (upperTriangularBasis k s * upperTriangularBasis k t) a =
      if s = 0 then (if t = a then 1 else 0)
      else if t = 0 then (if s = a then 1 else 0)
      else if s = 1 ∧ t = 2 then (if a = 1 then 1 else 0)
      else if s = 2 ∧ t = 2 then (if a = 2 then 1 else 0)
      else 0 := by
  induction s using fin3_cases <;> induction t using fin3_cases <;>
    induction a using fin3_cases <;> simp

end UpperTriangularCarrier

section RepairedPresentation

/-- Repaired 15-relation presentation of `a(T₂(k))` relative to `{I₂, e₁₂, e₂₂}` (`Fin 3`
indexing: `0 ↔ 1`, `1 ↔ 2`, `2 ↔ 3`). Includes the repaired `(2,2,3)` relation
`x₁₂ x₂₃ + x₂₂ x₁₃ + x₂₂ x₃₃ = x₂₂` and both `(3,3,2)` and `(3,3,3)`. -/
inductive UpperTriangularCoendRel (k : Type u) [Field k] :
    FreeAlgebra k (Fin 3 × Fin 3) → FreeAlgebra k (Fin 3 × Fin 3) → Prop
  | one_00 : UpperTriangularCoendRel k (FreeAlgebra.ι k (0, 0)) 1
  | one_10 : UpperTriangularCoendRel k (FreeAlgebra.ι k (1, 0)) 0
  | one_20 : UpperTriangularCoendRel k (FreeAlgebra.ι k (2, 0)) 0
  | mul_011 : UpperTriangularCoendRel k (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (0, 1)) 0
  | mul_111 :
      UpperTriangularCoendRel k
        (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (1, 1) +
          FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (0, 1) +
          FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (2, 1))
        0
  | mul_211 :
      UpperTriangularCoendRel k
        (FreeAlgebra.ι k (2, 1) * FreeAlgebra.ι k (2, 1) +
          FreeAlgebra.ι k (2, 1) * FreeAlgebra.ι k (0, 1) +
          FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (2, 1))
        0
  | mul_012 :
      UpperTriangularCoendRel k
        (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (0, 2))
        (FreeAlgebra.ι k (0, 1))
  | mul_112 :
      UpperTriangularCoendRel k
        (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (1, 2) +
          FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (0, 2) +
          FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (2, 2))
        (FreeAlgebra.ι k (1, 1))
  | mul_212 :
      UpperTriangularCoendRel k
        (FreeAlgebra.ι k (2, 1) * FreeAlgebra.ι k (2, 2) +
          FreeAlgebra.ι k (2, 1) * FreeAlgebra.ι k (0, 2) +
          FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (2, 2))
        (FreeAlgebra.ι k (2, 1))
  | mul_021 : UpperTriangularCoendRel k (FreeAlgebra.ι k (0, 2) * FreeAlgebra.ι k (0, 1)) 0
  | mul_121 :
      UpperTriangularCoendRel k
        (FreeAlgebra.ι k (0, 2) * FreeAlgebra.ι k (1, 1) +
          FreeAlgebra.ι k (1, 2) * (FreeAlgebra.ι k (0, 1) + FreeAlgebra.ι k (2, 1)))
        0
  | mul_221 :
      UpperTriangularCoendRel k
        (FreeAlgebra.ι k (0, 2) * FreeAlgebra.ι k (2, 1) +
          FreeAlgebra.ι k (2, 2) * (FreeAlgebra.ι k (0, 1) + FreeAlgebra.ι k (2, 1)))
        0
  | mul_022 :
      UpperTriangularCoendRel k
        (FreeAlgebra.ι k (0, 2) * FreeAlgebra.ι k (0, 2))
        (FreeAlgebra.ι k (0, 2))
  | mul_122 :
      UpperTriangularCoendRel k
        (FreeAlgebra.ι k (0, 2) * FreeAlgebra.ι k (1, 2) +
          FreeAlgebra.ι k (1, 2) * (FreeAlgebra.ι k (0, 2) + FreeAlgebra.ι k (2, 2)))
        (FreeAlgebra.ι k (1, 2))
  | mul_222 :
      UpperTriangularCoendRel k
        (FreeAlgebra.ι k (0, 2) * FreeAlgebra.ι k (2, 2) +
          FreeAlgebra.ι k (2, 2) * (FreeAlgebra.ι k (0, 2) + FreeAlgebra.ι k (2, 2)))
        (FreeAlgebra.ι k (2, 2))

/-- Repaired 15-relation `k`-algebra presentation of `a(T₂(k))`. -/
abbrev UpperTriangularCoendRep (k : Type u) [Field k] : Type u :=
  RingQuot (UpperTriangularCoendRel k)

namespace UpperTriangularCoendRep

variable (k : Type u) [Field k]

/-- Generator `x_{s, i}` in `UpperTriangularCoendRep k`. -/
def gen (s i : Fin 3) : UpperTriangularCoendRep k :=
  RingQuot.mkAlgHom k (UpperTriangularCoendRel k) (FreeAlgebra.ι k (s, i))

private theorem selfBasis_mul_rel (a i j : Fin 3) :
    ∑ u : Fin 3,
        (upperTriangularBasis k).repr (upperTriangularBasis k i * upperTriangularBasis k j) u •
          CoendBasisAlg.gen (upperTriangularBasis k) (upperTriangularBasis k) 0 0 a u =
      ∑ s : Fin 3, ∑ t : Fin 3,
        (upperTriangularBasis k).repr (upperTriangularBasis k s * upperTriangularBasis k t) a •
          (CoendBasisAlg.gen (upperTriangularBasis k) (upperTriangularBasis k) 0 0 s i *
            CoendBasisAlg.gen (upperTriangularBasis k) (upperTriangularBasis k) 0 0 t j) := by
  have hrel := CoendBasisAlg.gen_mul_rel
    (upperTriangularBasis k) (upperTriangularBasis k) (0 : Fin 3) (0 : Fin 3) a i j
  rw [← hrel]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro u _ hu
  simp only [Finsupp.mem_support_iff, not_not] at hu
  simp [hu]

/-- Forward `k`-algebra homomorphism from `UpperTriangularCoendRep k` to
`SelfBasisAlg k (upperTriangularBasis k) 0`. -/
noncomputable def toSelfBasisAlg :
    UpperTriangularCoendRep k →ₐ[k] SelfBasisAlg k (upperTriangularBasis k) (0 : Fin 3) :=
  let b := upperTriangularBasis k
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k
        (fun p : Fin 3 × Fin 3 ↦ CoendBasisAlg.gen b b (0 : Fin 3) (0 : Fin 3) p.1 p.2),
      by
        intro x y hxy
        cases hxy with
        | one_00 => simp
        | one_10 => simp
        | one_20 => simp
        | mul_011 =>
          have hm := selfBasis_mul_rel k 0 1 1
          simp only [Fin.sum_univ_three, upperTriangularBasis_repr_mul] at hm
          simpa [b] using hm.symm
        | mul_111 =>
          have hm := selfBasis_mul_rel k 1 1 1
          simp only [Fin.sum_univ_three, upperTriangularBasis_repr_mul] at hm
          simpa [b, add_assoc] using hm.symm
        | mul_211 =>
          have hm := selfBasis_mul_rel k 2 1 1
          simp only [Fin.sum_univ_three, upperTriangularBasis_repr_mul] at hm
          have hm' :
              CoendBasisAlg.gen b b 0 0 0 1 * CoendBasisAlg.gen b b 0 0 2 1 +
                CoendBasisAlg.gen b b 0 0 2 1 * CoendBasisAlg.gen b b 0 0 0 1 +
                CoendBasisAlg.gen b b 0 0 2 1 * CoendBasisAlg.gen b b 0 0 2 1 = 0 := by
            simpa [b, add_assoc] using hm.symm
          simp only [map_add, map_mul, FreeAlgebra.lift_ι_apply, map_zero]
          rw [← hm']
          abel
        | mul_012 =>
          have hm := selfBasis_mul_rel k 0 1 2
          simp only [Fin.sum_univ_three, upperTriangularBasis_repr_mul] at hm
          simpa [b] using hm.symm
        | mul_112 =>
          have hm := selfBasis_mul_rel k 1 1 2
          simp only [Fin.sum_univ_three, upperTriangularBasis_repr_mul] at hm
          simpa [b, add_assoc] using hm.symm
        | mul_212 =>
          have hm := selfBasis_mul_rel k 2 1 2
          simp only [Fin.sum_univ_three, upperTriangularBasis_repr_mul] at hm
          have hm' :
              CoendBasisAlg.gen b b 0 0 2 1 =
                CoendBasisAlg.gen b b 0 0 0 1 * CoendBasisAlg.gen b b 0 0 2 2 +
                  (CoendBasisAlg.gen b b 0 0 2 1 * CoendBasisAlg.gen b b 0 0 0 2 +
                    CoendBasisAlg.gen b b 0 0 2 1 * CoendBasisAlg.gen b b 0 0 2 2) := by
            simpa [b] using hm
          simp only [map_add, map_mul, FreeAlgebra.lift_ι_apply]
          conv_rhs => rw [hm']
          abel
        | mul_021 =>
          have hm := selfBasis_mul_rel k 0 2 1
          simp only [Fin.sum_univ_three, upperTriangularBasis_repr_mul] at hm
          simpa [b] using hm.symm
        | mul_121 =>
          have hm := selfBasis_mul_rel k 1 2 1
          simp only [Fin.sum_univ_three, upperTriangularBasis_repr_mul] at hm
          simpa [b, mul_add, add_assoc] using hm.symm
        | mul_221 =>
          have hm := selfBasis_mul_rel k 2 2 1
          simp only [Fin.sum_univ_three, upperTriangularBasis_repr_mul] at hm
          simpa [b, mul_add, add_assoc] using hm.symm
        | mul_022 =>
          have hm := selfBasis_mul_rel k 0 2 2
          simp only [Fin.sum_univ_three, upperTriangularBasis_repr_mul] at hm
          simpa [b] using hm.symm
        | mul_122 =>
          have hm := selfBasis_mul_rel k 1 2 2
          simp only [Fin.sum_univ_three, upperTriangularBasis_repr_mul] at hm
          simpa [b, mul_add, add_assoc] using hm.symm
        | mul_222 =>
          have hm := selfBasis_mul_rel k 2 2 2
          simp only [Fin.sum_univ_three, upperTriangularBasis_repr_mul] at hm
          simpa [b, mul_add, add_assoc] using hm.symm⟩

private theorem lift_mul_rel_lhs (a i j : Fin 3) :
    (FreeAlgebra.lift k (fun p : Fin 3 × Fin 3 ↦ gen k p.1 p.2))
        (∑ u ∈ ((upperTriangularBasis k).repr
            (upperTriangularBasis k i * upperTriangularBasis k j)).support,
          (upperTriangularBasis k).repr (upperTriangularBasis k i * upperTriangularBasis k j) u •
            FreeAlgebra.ι k (a, u)) =
      ∑ u : Fin 3,
        (upperTriangularBasis k).repr (upperTriangularBasis k i * upperTriangularBasis k j) u •
          gen k a u := by
  rw [map_sum]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans (Finset.sum_congr rfl fun u _ ↦ ?_)
  · intro u _ hu
    simp only [Finsupp.mem_support_iff, not_not] at hu
    simp [hu]
  · simp

private theorem lift_mul_rel_rhs (a i j : Fin 3) :
    (FreeAlgebra.lift k (fun p : Fin 3 × Fin 3 ↦ gen k p.1 p.2))
        (∑ s : Fin 3, ∑ t : Fin 3,
          (upperTriangularBasis k).repr (upperTriangularBasis k s * upperTriangularBasis k t) a •
            (FreeAlgebra.ι k (s, i) * FreeAlgebra.ι k (t, j))) =
      ∑ s : Fin 3, ∑ t : Fin 3,
        (upperTriangularBasis k).repr (upperTriangularBasis k s * upperTriangularBasis k t) a •
          (gen k s i * gen k t j) := by
  simp [gen]

private theorem gen_mul_00 (i j : Fin 3) (hone0 : gen k 0 0 = 1) :
    ∑ u : Fin 3,
        (upperTriangularBasis k).repr (upperTriangularBasis k i * upperTriangularBasis k j) u •
          gen k 0 u =
      gen k 0 i * gen k 0 j := by
  induction i using fin3_cases <;> induction j using fin3_cases
  · simp [hone0]
  · simp [hone0]
  · simp [hone0]
  · simp [hone0]
  · have hr := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_011 (k := k))
    simp only [Fin.sum_univ_three, upperTriangularBasis_one, utE12_mul_utE12, map_zero,
      Finsupp.zero_apply, zero_smul, add_zero]
    simpa [gen, map_mul, map_zero] using hr.symm
  · have hr := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_012 (k := k))
    simp only [Fin.sum_univ_three, upperTriangularBasis_one, upperTriangularBasis_two,
      utE12_mul_utE22, upperTriangularBasis_repr_utE12, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_smul, one_smul, zero_add, add_zero]
    simpa [gen, map_mul] using hr.symm
  · simp [hone0]
  · have hr := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_021 (k := k))
    simp only [Fin.sum_univ_three, upperTriangularBasis_one, upperTriangularBasis_two,
      utE22_mul_utE12, map_zero, Finsupp.zero_apply, zero_smul, add_zero]
    simpa [gen, map_mul, map_zero] using hr.symm
  · have hr := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_022 (k := k))
    simp only [Fin.sum_univ_three, upperTriangularBasis_two, utE22_mul_utE22,
      upperTriangularBasis_repr_utE22, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_smul,
      one_smul, zero_add]
    simpa [gen, map_mul] using hr.symm

private theorem gen_mul_01 (i j : Fin 3)
    (hone0 : gen k 0 0 = 1) (hone1 : gen k 1 0 = 0) (hone2 : gen k 2 0 = 0) :
    ∑ u : Fin 3,
        (upperTriangularBasis k).repr (upperTriangularBasis k i * upperTriangularBasis k j) u •
          gen k 1 u =
      gen k 0 i * gen k 1 j + gen k 1 i * (gen k 0 j + gen k 2 j) := by
  induction i using fin3_cases <;> induction j using fin3_cases
  · simp [hone0, hone1, hone2]
  · simp [hone0, hone1]
  · simp [hone0, hone1]
  · simp [hone0, hone1, hone2]
  · have hr := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_111 (k := k))
    simp only [Fin.sum_univ_three, upperTriangularBasis_one, utE12_mul_utE12, map_zero,
      Finsupp.zero_apply, zero_smul, add_zero]
    simpa [gen, map_add, map_mul, map_zero, mul_add, add_assoc] using hr.symm
  · have hr := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_112 (k := k))
    simp only [Fin.sum_univ_three, upperTriangularBasis_one, upperTriangularBasis_two,
      utE12_mul_utE22, upperTriangularBasis_repr_utE12, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_smul, one_smul, zero_add, add_zero]
    simpa [gen, map_add, map_mul, mul_add, add_assoc] using hr.symm
  · simp [hone0, hone1, hone2]
  · have hr := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_121 (k := k))
    simp only [Fin.sum_univ_three, upperTriangularBasis_one, upperTriangularBasis_two,
      utE22_mul_utE12, map_zero, Finsupp.zero_apply, zero_smul, add_zero]
    simpa [gen, map_add, map_mul, map_zero] using hr.symm
  · have hr := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_122 (k := k))
    simp only [Fin.sum_univ_three, upperTriangularBasis_two, utE22_mul_utE22,
      upperTriangularBasis_repr_utE22, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_smul,
      one_smul, zero_add]
    simpa [gen, map_add, map_mul] using hr.symm

private theorem gen_mul_02 (i j : Fin 3) (hone0 : gen k 0 0 = 1) (hone2 : gen k 2 0 = 0) :
    ∑ u : Fin 3,
        (upperTriangularBasis k).repr (upperTriangularBasis k i * upperTriangularBasis k j) u •
          gen k 2 u =
      gen k 0 i * gen k 2 j + gen k 2 i * (gen k 0 j + gen k 2 j) := by
  induction i using fin3_cases <;> induction j using fin3_cases
  · simp [hone0, hone2]
  · simp [hone0, hone2]
  · simp [hone0, hone2]
  · simp [hone0, hone2]
  · have hr := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_211 (k := k))
    simp only [Fin.sum_univ_three, upperTriangularBasis_one, utE12_mul_utE12, map_zero,
      Finsupp.zero_apply, zero_smul, add_zero]
    simp only [map_add, map_mul, map_zero] at hr
    have hsum : gen k 2 1 * gen k 2 1 + gen k 2 1 * gen k 0 1 + gen k 0 1 * gen k 2 1 = 0 := hr
    rw [mul_add]
    conv_lhs => rw [← hsum]
    abel
  · have hr := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_212 (k := k))
    simp only [Fin.sum_univ_three, upperTriangularBasis_one, upperTriangularBasis_two,
      utE12_mul_utE22, upperTriangularBasis_repr_utE12, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_smul, one_smul, zero_add, add_zero]
    simp only [map_add, map_mul] at hr
    have hsum : gen k 2 1 * gen k 2 2 + gen k 2 1 * gen k 0 2 + gen k 0 1 * gen k 2 2 =
        gen k 2 1 := hr
    rw [mul_add]
    conv_lhs => rw [← hsum]
    abel
  · simp [hone0, hone2]
  · have hr := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_221 (k := k))
    simp only [Fin.sum_univ_three, upperTriangularBasis_one, upperTriangularBasis_two,
      utE22_mul_utE12, map_zero, Finsupp.zero_apply, zero_smul, add_zero]
    simpa [gen, map_add, map_mul, map_zero] using hr.symm
  · have hr := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_222 (k := k))
    simp only [Fin.sum_univ_three, upperTriangularBasis_two, utE22_mul_utE22,
      upperTriangularBasis_repr_utE22, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_smul,
      one_smul, zero_add]
    simpa [gen, map_add, map_mul] using hr.symm

/-- Backward `k`-algebra homomorphism from `SelfBasisAlg k (upperTriangularBasis k) 0` to
`UpperTriangularCoendRep k`. -/
noncomputable def ofSelfBasisAlg :
    SelfBasisAlg k (upperTriangularBasis k) (0 : Fin 3) →ₐ[k] UpperTriangularCoendRep k :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (fun p : Fin 3 × Fin 3 ↦ gen k p.1 p.2), by
      intro x y hxy
      have hone0 : gen k 0 0 = 1 := by
        simpa only [gen, map_one] using
          RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.one_00 (k := k))
      have hone1 : gen k 1 0 = 0 := by
        simpa only [gen, map_zero] using
          RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.one_10 (k := k))
      have hone2 : gen k 2 0 = 0 := by
        simpa only [gen, map_zero] using
          RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.one_20 (k := k))
      cases hxy with
      | one a =>
        induction a using fin3_cases
        · simpa using hone0
        · simpa using hone1
        · simpa using hone2
      | mul a i j =>
        rw [lift_mul_rel_lhs, lift_mul_rel_rhs]
        induction a using fin3_cases
        · simpa [Fin.sum_univ_three] using gen_mul_00 k i j hone0
        · simpa [Fin.sum_univ_three, mul_add] using gen_mul_01 k i j hone0 hone1 hone2
        · simpa [Fin.sum_univ_three, mul_add] using gen_mul_02 k i j hone0 hone2⟩

/-- Canonical `k`-algebra isomorphism between the repaired 15-relation presentation
`UpperTriangularCoendRep k` and `SelfBasisAlg k (upperTriangularBasis k) 0`. -/
noncomputable def equivSelfBasisAlg :
    UpperTriangularCoendRep k ≃ₐ[k] SelfBasisAlg k (upperTriangularBasis k) (0 : Fin 3) :=
  let b := upperTriangularBasis k
  let fwd := toSelfBasisAlg k
  let bwd := ofSelfBasisAlg k
  AlgEquiv.ofAlgHom fwd bwd
    (CoendBasisAlg.hom_ext b b (0 : Fin 3) (0 : Fin 3) fun s i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change fwd (bwd (CoendBasisAlg.gen b b (0 : Fin 3) (0 : Fin 3) s i)) = _
      have hb : bwd (CoendBasisAlg.gen b b (0 : Fin 3) (0 : Fin 3) s i) = gen k s i := by
        change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (s, i))) = _
        rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      have hf : fwd (gen k s i) = CoendBasisAlg.gen b b (0 : Fin 3) (0 : Fin 3) s i := by
        change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (s, i))) = _
        rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      rw [hb, hf])
    (by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      ext p
      change bwd (fwd (gen k p.1 p.2)) = gen k p.1 p.2
      have hf : fwd (gen k p.1 p.2) = CoendBasisAlg.gen b b (0 : Fin 3) (0 : Fin 3) p.1 p.2 := by
        change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (p.1, p.2))) = _
        rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      have hb : bwd (CoendBasisAlg.gen b b (0 : Fin 3) (0 : Fin 3) p.1 p.2) = gen k p.1 p.2 := by
        change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (p.1, p.2))) = _
        rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      rw [hf, hb])

/-- Repaired 15-relation presentation isomorphism for upper-triangular `2 × 2` matrices:
`UpperTriangularCoendRep k ≃ₐ[k] CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k)`. -/
noncomputable def equivCoendAlg :
    UpperTriangularCoendRep k ≃ₐ[k] CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k) :=
  (equivSelfBasisAlg k).trans
    (SelfBasisAlg.equivCoendAlg (upperTriangularBasis k) (0 : Fin 3)
      (upperTriangularBasis_zero k))

@[simp]
theorem equivCoendAlg_gen (s i : Fin 3) :
    equivCoendAlg k (gen k s i) =
      basisGen k (upperTriangularBasis k) (upperTriangularBasis k) s i := by
  change SelfBasisAlg.equivCoendAlg (upperTriangularBasis k) (0 : Fin 3)
      (upperTriangularBasis_zero k)
      (equivSelfBasisAlg k (gen k s i)) = _
  have hf : equivSelfBasisAlg k (gen k s i) =
      CoendBasisAlg.gen (upperTriangularBasis k) (upperTriangularBasis k)
        (0 : Fin 3) (0 : Fin 3) s i := by
    change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (s, i))) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rw [hf, SelfBasisAlg.equivCoendAlg_apply_gen]

end UpperTriangularCoendRep

end RepairedPresentation

section PresentationCounterexamples

variable (k : Type u) [Field k]

/-- Presentation discrepancy 1 counterexample (`main.tex` line 796): `e₂₁` does not belong to the
upper-triangular matrix subalgebra `UpperTriangular2 k`. -/
theorem e21_notMem_upperTriangular2 :
    Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : k) ∉ UpperTriangular2 k := by
  rw [Matrix.mem_blockTriangularSubalgebra]
  intro h
  have h10 := h (by decide : _root_.id (0 : Fin 2) < _root_.id (1 : Fin 2))
  simp [Matrix.single] at h10

/-- Explicit algebra endomorphism of `UpperTriangular2 k` mapping
`[[a, b], [0, d]] ↦ [[d, d - a], [0, a]]` (`e₀ ↦ e₀`, `e₁ ↦ 0`, `e₂ ↦ e₀ + e₁ - e₂`), witnessing
failure of the paper's `(2,2,3)` relation in `CoendAlg`. -/
def flipIdemEndo : UpperTriangular2 k →ₐ[k] UpperTriangular2 k where
  toFun M :=
    ⟨Matrix.of (fun r c : Fin 2 ↦
      if r = 0 then (if c = 0 then M.1 1 1 else M.1 1 1 - M.1 0 0)
      else (if c = 0 then 0 else M.1 0 0)),
      fun r c hrc ↦ by
        fin_cases r <;> fin_cases c <;>
          first | rfl | exact absurd hrc (by decide : ¬ (_root_.id _ < _root_.id _))⟩
  map_one' := by
    apply Subtype.ext
    ext r c
    fin_cases r <;> fin_cases c <;> simp
  map_mul' M N := by
    apply Subtype.ext
    have hM10 : M.1 1 0 = 0 := M.2 (by decide : (0 : Fin 2) < 1)
    have hN10 : N.1 1 0 = 0 := N.2 (by decide : (0 : Fin 2) < 1)
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hM10, hN10]; ring
  map_zero' := by
    apply Subtype.ext
    ext r c
    fin_cases r <;> fin_cases c <;> simp
  map_add' M N := by
    apply Subtype.ext
    ext r c
    fin_cases r <;> fin_cases c <;> simp [sub_add_sub_comm]
  commutes' c := by
    apply Subtype.ext
    ext r c'
    fin_cases r <;> fin_cases c' <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]

/-- Presentation discrepancy 2 counterexample (`main.tex` lines 803–804): over every field `k`, the
relation `x₁₂ x₂₃ + x₂₃ x₁₃ + x₂₂ x₃₃ = x₂₂` written in `main.tex` (with `x₂₃ x₁₃` in place of
`x₂₂ x₁₃`) fails in `CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k)`. -/
theorem paper_rel223_fails_in_coendAlg :
    let b := upperTriangularBasis k
    let x : Fin 3 → Fin 3 → CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k) :=
      fun s i ↦ basisGen k b b s i
    x 0 1 * x 1 2 + x 1 2 * x 0 2 + x 1 1 * x 2 2 ≠ x 1 1 := by
  intro b x h
  let θ := (homFieldEquiv k (UpperTriangular2 k) (UpperTriangular2 k)).symm (flipIdemEndo k)
  have hθ := congrArg θ h
  have hval : ∀ s i, θ (x s i) =
      (b.repr (flipIdemEndo k (b i))) s := fun s i ↦ by
    simp only [θ, x, basisGen_def, homFieldEquiv_symm_gen, Module.Basis.coord_apply]
  simp only [map_add, map_mul, hval] at hθ
  have hb1 : flipIdemEndo k (b 1) = 0 := by
    apply Subtype.ext
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [b, upperTriangularBasis_one, flipIdemEndo, utE12, Matrix.single]
  have hb2 : flipIdemEndo k (b 2) = b 0 + b 1 - b 2 := by
    apply Subtype.ext
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [b, upperTriangularBasis_zero, upperTriangularBasis_one, upperTriangularBasis_two,
        flipIdemEndo, utE12, utE22, Matrix.single]
  rw [hb1, hb2] at hθ
  simp only [map_zero, map_sub, map_add, Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply,
    Finsupp.add_apply, Module.Basis.repr_self, Finsupp.single_apply] at hθ
  norm_num at hθ

/-- Exact 13-relation presentation stated in `main.tex` lines 800–808 (both omitting `(3,3,2)` and
`(3,3,3)`, and with `x₂₃ x₁₃` in `(2,2,3)`). -/
inductive PaperUpperTriangularRel :
    FreeAlgebra k (Fin 3 × Fin 3) → FreeAlgebra k (Fin 3 × Fin 3) → Prop
  | of_rel {x y} (h : UpperTriangularCoendRel k x y)
      (hne1 : ¬ (x = FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (1, 2) +
            FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (0, 2) +
            FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (2, 2) ∧ y = FreeAlgebra.ι k (1, 1)))
      (hne2 : ¬ (x = FreeAlgebra.ι k (0, 2) * FreeAlgebra.ι k (2, 1) +
            FreeAlgebra.ι k (2, 2) * (FreeAlgebra.ι k (0, 1) + FreeAlgebra.ι k (2, 1)) ∧ y = 0))
      (hne3 : ¬ (x = FreeAlgebra.ι k (0, 2) * FreeAlgebra.ι k (2, 2) +
            FreeAlgebra.ι k (2, 2) * (FreeAlgebra.ι k (0, 2) + FreeAlgebra.ι k (2, 2)) ∧
            y = FreeAlgebra.ι k (2, 2))) :
      PaperUpperTriangularRel x y
  | mul_112_paper :
      PaperUpperTriangularRel
        (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (1, 2) +
          FreeAlgebra.ι k (1, 2) * FreeAlgebra.ι k (0, 2) +
          FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (2, 2))
        (FreeAlgebra.ι k (1, 1))

/-- Corrected-223 13-relation presentation (fixing `x₂₃ x₁₃` to `x₂₂ x₁₃`, while still omitting
`(3,3,2)` and `(3,3,3)`). -/
inductive PaperUpperTriangularFixedRel :
    FreeAlgebra k (Fin 3 × Fin 3) → FreeAlgebra k (Fin 3 × Fin 3) → Prop
  | of_rel {x y} (h : UpperTriangularCoendRel k x y)
      (hne2 : ¬ (x = FreeAlgebra.ι k (0, 2) * FreeAlgebra.ι k (2, 1) +
            FreeAlgebra.ι k (2, 2) * (FreeAlgebra.ι k (0, 1) + FreeAlgebra.ι k (2, 1)) ∧ y = 0))
      (hne3 : ¬ (x = FreeAlgebra.ι k (0, 2) * FreeAlgebra.ι k (2, 2) +
            FreeAlgebra.ι k (2, 2) * (FreeAlgebra.ι k (0, 2) + FreeAlgebra.ι k (2, 2)) ∧
            y = FreeAlgebra.ι k (2, 2))) :
      PaperUpperTriangularFixedRel x y

private noncomputable def paperWitnessLift (val21 val22 : DualNumber k)
    (h21_sq : val21 * val21 = 0) (h21_22 : val21 * val22 = val21) :
    RingQuot (PaperUpperTriangularRel k) →ₐ[k] DualNumber k :=
  let eval : Fin 3 × Fin 3 → DualNumber k := fun p ↦
    if p = (0, 0) then 1
    else if p = (2, 1) then val21
    else if p = (2, 2) then val22
    else 0
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k eval, by
      intro x y hxy
      cases hxy with
      | mul_112_paper => simp [eval]
      | of_rel h hne1 hne2 hne3 =>
        cases h with
        | one_00 => simp [eval]
        | one_10 => simp [eval]
        | one_20 => simp [eval]
        | mul_011 => simp [eval]
        | mul_111 => simp [eval]
        | mul_211 => simp [eval, h21_sq]
        | mul_012 => simp [eval]
        | mul_112 => exact absurd ⟨rfl, rfl⟩ hne1
        | mul_212 => simp [eval, h21_22]
        | mul_021 => simp [eval]
        | mul_121 => simp [eval]
        | mul_221 => exact absurd ⟨rfl, rfl⟩ hne2
        | mul_022 => simp [eval]
        | mul_122 => simp [eval]
        | mul_222 => exact absurd ⟨rfl, rfl⟩ hne3⟩

private noncomputable def paperFixedWitnessLift (val21 val22 : DualNumber k)
    (h21_sq : val21 * val21 = 0) (h21_22 : val21 * val22 = val21) :
    RingQuot (PaperUpperTriangularFixedRel k) →ₐ[k] DualNumber k :=
  let eval : Fin 3 × Fin 3 → DualNumber k := fun p ↦
    if p = (0, 0) then 1
    else if p = (2, 1) then val21
    else if p = (2, 2) then val22
    else 0
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k eval, by
      intro x y hxy
      cases hxy with
      | of_rel h hne2 hne3 =>
        cases h with
        | one_00 => simp [eval]
        | one_10 => simp [eval]
        | one_20 => simp [eval]
        | mul_011 => simp [eval]
        | mul_111 => simp [eval]
        | mul_211 => simp [eval, h21_sq]
        | mul_012 => simp [eval]
        | mul_112 => simp [eval]
        | mul_212 => simp [eval, h21_22]
        | mul_021 => simp [eval]
        | mul_121 => simp [eval]
        | mul_221 => exact absurd ⟨rfl, rfl⟩ hne2
        | mul_022 => simp [eval]
        | mul_122 => simp [eval]
        | mul_222 => exact absurd ⟨rfl, rfl⟩ hne3⟩

private theorem paperWitnessLift_gen (val21 val22 : DualNumber k)
    (h21_sq : val21 * val21 = 0) (h21_22 : val21 * val22 = val21) (s i : Fin 3) :
    paperWitnessLift k val21 val22 h21_sq h21_22
        (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (s, i))) =
      if (s, i) = (0, 0) then (1 : DualNumber k)
      else if (s, i) = (2, 1) then val21
      else if (s, i) = (2, 2) then val22
      else 0 := by
  change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (s, i))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

private theorem paperFixedWitnessLift_gen (val21 val22 : DualNumber k)
    (h21_sq : val21 * val21 = 0) (h21_22 : val21 * val22 = val21) (s i : Fin 3) :
    paperFixedWitnessLift k val21 val22 h21_sq h21_22
        (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (s, i))) =
      if (s, i) = (0, 0) then (1 : DualNumber k)
      else if (s, i) = (2, 1) then val21
      else if (s, i) = (2, 2) then val22
      else 0 := by
  change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (s, i))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Presentation discrepancy 3a (`main.tex` lines 800–809 & 816–818): over every field `k`, the
`(3,3,3)` relation `x₁₃ x₃₃ + x₃₃ (x₁₃ + x₃₃) = x₃₃` holds in
`CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k)` but fails in both the paper's 13-relation
quotient and its typo-corrected 13-relation quotient. -/
theorem paper_omitted_333_independent :
    (let b := upperTriangularBasis k
     let x : Fin 3 → Fin 3 → CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k) :=
       fun s i ↦ basisGen k b b s i
     x 0 2 * x 2 2 + x 2 2 * (x 0 2 + x 2 2) = x 2 2) ∧
    (let x : Fin 3 → Fin 3 → RingQuot (PaperUpperTriangularRel k) :=
       fun s i ↦ RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (s, i))
     x 0 2 * x 2 2 + x 2 2 * (x 0 2 + x 2 2) ≠ x 2 2) ∧
    (let x : Fin 3 → Fin 3 → RingQuot (PaperUpperTriangularFixedRel k) :=
       fun s i ↦ RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (s, i))
     x 0 2 * x 2 2 + x 2 2 * (x 0 2 + x 2 2) ≠ x 2 2) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let e := UpperTriangularCoendRep.equivCoendAlg k
    have hrel := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_222 (k := k))
    simp only [map_add, map_mul] at hrel
    have he := congrArg e hrel
    change e (UpperTriangularCoendRep.gen k 0 2 * UpperTriangularCoendRep.gen k 2 2 +
        UpperTriangularCoendRep.gen k 2 2 *
          (UpperTriangularCoendRep.gen k 0 2 + UpperTriangularCoendRep.gen k 2 2)) =
      e (UpperTriangularCoendRep.gen k 2 2) at he
    simpa only [e, map_add, map_mul, UpperTriangularCoendRep.equivCoendAlg_gen] using he
  · dsimp only
    intro h
    let φ := paperWitnessLift k 0 DualNumber.eps (by simp) (by simp)
    have hφ := congrArg φ h
    simp only [φ, map_add, map_mul, paperWitnessLift_gen] at hφ
    norm_num [DualNumber.eps_mul_eps] at hφ
    exact DualNumber.eps_ne_zero hφ.symm
  · dsimp only
    intro h
    let φ := paperFixedWitnessLift k 0 DualNumber.eps (by simp) (by simp)
    have hφ := congrArg φ h
    simp only [φ, map_add, map_mul, paperFixedWitnessLift_gen] at hφ
    norm_num [DualNumber.eps_mul_eps] at hφ
    exact DualNumber.eps_ne_zero hφ.symm

/-- Presentation discrepancy 3b (`main.tex` lines 800–809 & 816–818): over every field `k`, the
`(3,3,2)` relation `x₁₃ x₃₂ + x₃₃ (x₁₂ + x₃₂) = 0` holds in
`CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k)` but fails in both the paper's 13-relation
quotient and its typo-corrected 13-relation quotient. -/
theorem paper_omitted_332_independent :
    (let b := upperTriangularBasis k
     let x : Fin 3 → Fin 3 → CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k) :=
       fun s i ↦ basisGen k b b s i
     x 0 2 * x 2 1 + x 2 2 * (x 0 1 + x 2 1) = 0) ∧
    (let x : Fin 3 → Fin 3 → RingQuot (PaperUpperTriangularRel k) :=
       fun s i ↦ RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (s, i))
     x 0 2 * x 2 1 + x 2 2 * (x 0 1 + x 2 1) ≠ 0) ∧
    (let x : Fin 3 → Fin 3 → RingQuot (PaperUpperTriangularFixedRel k) :=
       fun s i ↦ RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (s, i))
     x 0 2 * x 2 1 + x 2 2 * (x 0 1 + x 2 1) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let e := UpperTriangularCoendRep.equivCoendAlg k
    have hrel := RingQuot.mkAlgHom_rel k (UpperTriangularCoendRel.mul_221 (k := k))
    simp only [map_add, map_mul, map_zero] at hrel
    have he := congrArg e hrel
    change e (UpperTriangularCoendRep.gen k 0 2 * UpperTriangularCoendRep.gen k 2 1 +
        UpperTriangularCoendRep.gen k 2 2 *
          (UpperTriangularCoendRep.gen k 0 1 + UpperTriangularCoendRep.gen k 2 1)) =
      e 0 at he
    simpa only [e, map_add, map_mul, map_zero, UpperTriangularCoendRep.equivCoendAlg_gen] using he
  · dsimp only
    intro h
    let φ := paperWitnessLift k DualNumber.eps 1 (by simp) (by simp)
    have hφ := congrArg φ h
    simp only [φ, map_add, map_mul, map_zero, paperWitnessLift_gen] at hφ
    norm_num at hφ
    exact DualNumber.eps_ne_zero hφ
  · dsimp only
    intro h
    let φ := paperFixedWitnessLift k DualNumber.eps 1 (by simp) (by simp)
    have hφ := congrArg φ h
    simp only [φ, map_add, map_mul, map_zero, paperFixedWitnessLift_gen] at hφ
    norm_num at hφ
    exact DualNumber.eps_ne_zero hφ

end PresentationCounterexamples

section RationalWitnesses

/-- Inner shear automorphism of `UpperTriangular2 ℚ` induced by conjugation by `I₂ + e₁₂`, mapping
`e₂₂ ↦ e₁₂ + e₂₂`. -/
def upperTriangularShearAut : UpperTriangular2 ℚ ≃ₐ[ℚ] UpperTriangular2 ℚ where
  toFun M :=
    ⟨Matrix.of (fun r c : Fin 2 ↦
      if r = 0 then (if c = 0 then M.1 0 0 else M.1 0 1 + M.1 1 1 - M.1 0 0)
      else (if c = 0 then 0 else M.1 1 1)),
      fun r c hrc ↦ by
        fin_cases r <;> fin_cases c <;>
          first | rfl | exact absurd hrc (by decide : ¬ (_root_.id _ < _root_.id _))⟩
  invFun M :=
    ⟨Matrix.of (fun r c : Fin 2 ↦
      if r = 0 then (if c = 0 then M.1 0 0 else M.1 0 1 - M.1 1 1 + M.1 0 0)
      else (if c = 0 then 0 else M.1 1 1)),
      fun r c hrc ↦ by
        fin_cases r <;> fin_cases c <;>
          first | rfl | exact absurd hrc (by decide : ¬ (_root_.id _ < _root_.id _))⟩
  left_inv M := by
    apply Subtype.ext
    have h10 : M.1 1 0 = 0 := M.2 (by decide : (0 : Fin 2) < 1)
    ext r c
    fin_cases r <;> fin_cases c <;> simp [h10]
    ring
  right_inv M := by
    apply Subtype.ext
    have h10 : M.1 1 0 = 0 := M.2 (by decide : (0 : Fin 2) < 1)
    ext r c
    fin_cases r <;> fin_cases c <;> simp [h10]
    ring
  map_mul' M N := by
    apply Subtype.ext
    have hM10 : M.1 1 0 = 0 := M.2 (by decide : (0 : Fin 2) < 1)
    have hN10 : N.1 1 0 = 0 := N.2 (by decide : (0 : Fin 2) < 1)
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hM10, hN10]; ring
  map_add' M N := by
    apply Subtype.ext
    ext r c
    fin_cases r <;> fin_cases c <;> simp
    ring
  commutes' c := by
    apply Subtype.ext
    ext r c'
    fin_cases r <;> fin_cases c' <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]

/-- Concrete noncommutative automorphism witness on `UpperTriangular2 ℚ`: the shear automorphism
`upperTriangularShearAut` is nontrivial and corresponds under `finiteDualGroupLikeUnitsEquivAut`
to a nontrivial invertible group-like element of `a(T₂(ℚ))°`. -/
theorem upperTriangularShear_witness :
    let g := (finiteDualGroupLikeUnitsEquivAut ℚ (UpperTriangular2 ℚ)).symm upperTriangularShearAut
    g ≠ 1 ∧ g.val.val (basisGen ℚ (upperTriangularBasis ℚ) (upperTriangularBasis ℚ) 1 2) = 1 := by
  intro g
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hw := congrArg (finiteDualGroupLikeUnitsEquivAut ℚ (UpperTriangular2 ℚ)) h
    rw [(finiteDualGroupLikeUnitsEquivAut ℚ (UpperTriangular2 ℚ)).apply_symm_apply, map_one] at hw
    have he := congrArg (fun f : UpperTriangular2 ℚ ≃ₐ[ℚ] UpperTriangular2 ℚ ↦
      (f (utE22 ℚ)).1 0 1) hw
    simp [upperTriangularShearAut, utE22, Matrix.single] at he
  · simp only [g, basisGen_def, finiteDualGroupLikeUnitsEquivAut_symm_gen,
      Module.Basis.coord_apply]
    have h2 : upperTriangularShearAut (upperTriangularBasis ℚ 2) =
        upperTriangularBasis ℚ 1 + upperTriangularBasis ℚ 2 := by
      apply Subtype.ext
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [upperTriangularShearAut, upperTriangularBasis_one, upperTriangularBasis_two,
          utE12, utE22, Matrix.single]
    rw [h2, map_add, Finsupp.add_apply, Module.Basis.repr_self, Module.Basis.repr_self]
    simp

/-- Nontrivial `ℤ/2ℤ`-grading on `UpperTriangular2 ℚ` placing diagonal matrices in degree `1` and
strictly upper-triangular matrices in degree `Multiplicative.ofAdd 1`. -/
noncomputable def upperTriangularParityGrading :
    Algebra.GroupGrading ℚ (Multiplicative (ZMod 2)) (UpperTriangular2 ℚ) :=
  Algebra.GroupGrading.ofGroup
    (fun g : Multiplicative (ZMod 2) ↦
      if g = 1 then Submodule.span ℚ {1, utE22 ℚ} else ℚ ∙ utE12 ℚ)
    (by
      let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
      have hσ : σ ≠ 1 := by decide
      have hne : ∀ g : Multiplicative (ZMod 2), g ≠ 1 → g = σ := by
        intro g hg
        fin_cases g
        · exact absurd rfl hg
        · rfl
      let c : Multiplicative (ZMod 2) → Submodule ℚ (UpperTriangular2 ℚ) :=
        fun g ↦ if g = 1 then Submodule.span ℚ {1, utE22 ℚ} else ℚ ∙ utE12 ℚ
      have hInt : DirectSum.IsInternal c := by
        refine ⟨fun x y hxy ↦ DFinsupp.ext fun g ↦ Subtype.ext ?_, fun M ↦ ?_⟩
        · have hexp : ∀ z : ⨁ h : Multiplicative (ZMod 2), c h,
              DirectSum.coeAddMonoidHom c z =
                (z 1 : UpperTriangular2 ℚ) + (z σ : UpperTriangular2 ℚ) := by
            intro z
            induction z using DirectSum.induction_on with
            | zero => simp
            | of h w =>
              rw [DirectSum.coeAddMonoidHom_of]
              by_cases hh : h = 1
              · subst hh
                have h0 : ((DirectSum.of (fun h ↦ c h) 1 w) σ : UpperTriangular2 ℚ) = 0 := by
                  rw [DirectSum.of_apply]; simp [hσ.symm]
                rw [DirectSum.of_eq_same, h0, add_zero]
              · obtain rfl := hne h hh
                have h0 : ((DirectSum.of (fun h ↦ c h) σ w) 1 : UpperTriangular2 ℚ) = 0 := by
                  rw [DirectSum.of_apply]; simp [hσ]
                rw [DirectSum.of_eq_same, h0, zero_add]
            | add _ _ hx hy =>
              rw [map_add, DirectSum.add_apply, DirectSum.add_apply, Submodule.coe_add,
                Submodule.coe_add, hx, hy]
              abel
          have hsum := (hexp x).symm.trans (hxy.trans (hexp y))
          have hx1 : ((x 1 : UpperTriangular2 ℚ).1) 0 1 = 0 := by
            have hmem := (x 1).2
            simp only [c, ↓reduceIte, Submodule.mem_span_pair] at hmem
            obtain ⟨a, b, hab⟩ := hmem
            have h01 := congrArg (fun M : UpperTriangular2 ℚ ↦ M.1 0 1) hab
            simp [utE22, Matrix.single] at h01
            exact h01.symm
          have hy1 : ((y 1 : UpperTriangular2 ℚ).1) 0 1 = 0 := by
            have hmem := (y 1).2
            simp only [c, ↓reduceIte, Submodule.mem_span_pair] at hmem
            obtain ⟨a, b, hab⟩ := hmem
            have h01 := congrArg (fun M : UpperTriangular2 ℚ ↦ M.1 0 1) hab
            simp [utE22, Matrix.single] at h01
            exact h01.symm
          have hxσ : ((x σ : UpperTriangular2 ℚ).1) 0 0 = 0 ∧
              ((x σ : UpperTriangular2 ℚ).1) 1 1 = 0 := by
            have := (x σ).2
            simp only [c, hσ, ↓reduceIte, Submodule.mem_span_singleton] at this
            obtain ⟨a, ha⟩ := this
            have h00 := congrArg (fun M : UpperTriangular2 ℚ ↦ M.1 0 0) ha
            have h11 := congrArg (fun M : UpperTriangular2 ℚ ↦ M.1 1 1) ha
            simp [utE12, Matrix.single] at h00 h11
            exact ⟨h00.symm, h11.symm⟩
          have hyσ : ((y σ : UpperTriangular2 ℚ).1) 0 0 = 0 ∧
              ((y σ : UpperTriangular2 ℚ).1) 1 1 = 0 := by
            have := (y σ).2
            simp only [c, hσ, ↓reduceIte, Submodule.mem_span_singleton] at this
            obtain ⟨a, ha⟩ := this
            have h00 := congrArg (fun M : UpperTriangular2 ℚ ↦ M.1 0 0) ha
            have h11 := congrArg (fun M : UpperTriangular2 ℚ ↦ M.1 1 1) ha
            simp [utE12, Matrix.single] at h00 h11
            exact ⟨h00.symm, h11.symm⟩
          by_cases hg : g = 1
          · subst hg
            apply Subtype.ext
            ext r c'
            have h10x : ((x 1 : UpperTriangular2 ℚ).1) 1 0 = 0 :=
              (x 1).1.2 (by decide : (0 : Fin 2) < 1)
            have h10y : ((y 1 : UpperTriangular2 ℚ).1) 1 0 = 0 :=
              (y 1).1.2 (by decide : (0 : Fin 2) < 1)
            have hrc := congrArg (fun M : UpperTriangular2 ℚ ↦ M.1 r c') hsum
            fin_cases r <;> fin_cases c'
            · simpa [hxσ.1, hyσ.1] using hrc
            · simp [hx1, hy1]
            · simp [h10x, h10y]
            · simpa [hxσ.2, hyσ.2] using hrc
          · obtain rfl := hne g hg
            apply Subtype.ext
            ext r c'
            have h10x : ((x σ : UpperTriangular2 ℚ).1) 1 0 = 0 :=
              (x σ).1.2 (by decide : (0 : Fin 2) < 1)
            have h10y : ((y σ : UpperTriangular2 ℚ).1) 1 0 = 0 :=
              (y σ).1.2 (by decide : (0 : Fin 2) < 1)
            have hrc := congrArg (fun M : UpperTriangular2 ℚ ↦ M.1 r c') hsum
            fin_cases r <;> fin_cases c'
            · simp [hxσ.1, hyσ.1]
            · simpa [hx1, hy1] using hrc
            · simp [h10x, h10y]
            · simp [hxσ.2, hyσ.2]
        · have hdiag : (M.1 0 0 • (1 : UpperTriangular2 ℚ) +
              (M.1 1 1 - M.1 0 0) • utE22 ℚ) ∈ c 1 := by
            simp only [c, ↓reduceIte]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
          have hoff : (M.1 0 1 • utE12 ℚ) ∈ c σ := by
            simp only [c, hσ, ↓reduceIte]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          refine ⟨DirectSum.of (fun h ↦ c h) 1 ⟨_, hdiag⟩ +
              DirectSum.of (fun h ↦ c h) σ ⟨_, hoff⟩, ?_⟩
          rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
          apply Subtype.ext
          have h10 : M.1 1 0 = 0 := M.2 (by decide : (0 : Fin 2) < 1)
          ext r c'
          fin_cases r <;> fin_cases c' <;> simp [utE12, utE22, Matrix.single, h10]
      convert hInt)
    (by
      intro g h a b ha hb
      by_cases hg : g = 1 <;> by_cases hh : h = 1
      · subst hg; subst hh
        simp only [↓reduceIte, mul_one, Submodule.mem_span_pair] at ha hb ⊢
        obtain ⟨a₁, a₂, rfl⟩ := ha
        obtain ⟨b₁, b₂, rfl⟩ := hb
        refine ⟨a₁ * b₁, a₁ * b₂ + a₂ * b₁ + a₂ * b₂, ?_⟩
        simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one,
          one_mul, utE22_mul_utE22]
        module
      · subst hg
        simp only [↓reduceIte, hh, one_mul, Submodule.mem_span_pair,
          Submodule.mem_span_singleton] at ha hb ⊢
        obtain ⟨a₁, a₂, rfl⟩ := ha
        obtain ⟨b₁, rfl⟩ := hb
        refine ⟨a₁ * b₁, ?_⟩
        simp only [add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul,
          utE22_mul_utE12, smul_zero, add_zero]
        module
      · subst hh
        simp only [↓reduceIte, hg, mul_one, Submodule.mem_span_singleton,
          Submodule.mem_span_pair] at ha hb ⊢
        obtain ⟨a₁, rfl⟩ := ha
        obtain ⟨b₁, b₂, rfl⟩ := hb
        refine ⟨a₁ * (b₁ + b₂), ?_⟩
        simp only [mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one,
          utE12_mul_utE22]
        module
      · have hgh : g * h = 1 := by
          fin_cases g <;> fin_cases h <;> first | exact absurd rfl hg | exact absurd rfl hh | rfl
        simp only [hg, hh, hgh, ↓reduceIte, Submodule.mem_span_singleton] at ha hb ⊢
        obtain ⟨a₁, rfl⟩ := ha
        obtain ⟨b₁, rfl⟩ := hb
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, utE12_mul_utE12, smul_zero, smul_zero]
        exact Submodule.zero_mem _)

@[simp]
theorem upperTriangularParityGrading_apply (g : Multiplicative (ZMod 2)) :
    upperTriangularParityGrading g =
      if g = 1 then Submodule.span ℚ {1, utE22 ℚ} else ℚ ∙ utE12 ℚ := rfl

/-- Non-conjugacy witness over `ℚ`: `upperTriangularParityGrading` defines a bialgebra
homomorphism `CoendAlg ℚ (UpperTriangular2 ℚ) (UpperTriangular2 ℚ) →ₐc[ℚ] ℚ[ℤ/2ℤ]` that is not
conjugate to the trivial bialgebra homomorphism. -/
theorem upperTriangularParityGrading_witness :
    let G := Multiplicative (ZMod 2)
    let θ : CoendAlg ℚ (UpperTriangular2 ℚ) (UpperTriangular2 ℚ) →ₐc[ℚ] MonoidAlgebra ℚ G :=
      (bialgHomEquivGroupGrading ℚ G (UpperTriangular2 ℚ)).symm upperTriangularParityGrading
    ¬ AreConjugate ℚ G (UpperTriangular2 ℚ) θ
        (trivialMonoidAlgebraBialgHom ℚ G (UpperTriangular2 ℚ)) := by
  intro G θ hconj
  rw [← isomorphic_grading_iff_areConjugate] at hconj
  have h1 : bialgHomEquivGroupGrading ℚ G (UpperTriangular2 ℚ) θ =
      upperTriangularParityGrading :=
    (bialgHomEquivGroupGrading ℚ G (UpperTriangular2 ℚ)).apply_symm_apply _
  rw [h1, bialgHomEquivGroupGrading_trivial] at hconj
  rcases hconj with ⟨w, hw⟩
  let σ : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hσ : σ ≠ 1 := by decide
  have hmem : utE12 ℚ ∈ upperTriangularParityGrading σ := by
    rw [upperTriangularParityGrading_apply]
    simp only [hσ, ↓reduceIte]
    exact Submodule.subset_span rfl
  have hw0 := hw σ (utE12 ℚ) hmem
  rw [Algebra.GroupGrading.trivial_apply_ne ℚ G (UpperTriangular2 ℚ) hσ, Submodule.mem_bot] at hw0
  have he : utE12 ℚ = 0 := w.injective (hw0.trans (map_zero w).symm)
  have h01 := congrArg (fun M : UpperTriangular2 ℚ ↦ M.1 0 1) he
  simp [utE12, Matrix.single] at h01

end RationalWitnesses

end CoendAlg

end Papers.arxiv_2105_12669
