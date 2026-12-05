module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Polynomial in Non-Commutative
   Algebra", arXiv:2112.00613 (v1), https://arxiv.org/abs/2112.00613. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Real.Basic
public import TauCeti.Algebra.CayleyDickson.Quaternion

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Division of Polynomials in Non-Associative Octonion Algebra

Formalization of Section 11 (*Division of Polynomials in Non-associative Algebra*) of Aleks Kleyn,
*Polynomial in Non-Commutative Algebra* (`arXiv:2112.00613v1`), carried out on the canonical real
Cayley–Dickson octonion algebra `TauCeti.DivisionOctonionReal`.

## Main declarations

- `leftAssocMap`, `rightAssocMap`: parenthesized linear maps `((a ⊗) b) ∘ x = (a * x) * b` and
  `(a (⊗ b)) ∘ x = a * (x * b)` over any non-associative `R`-algebra `A`.
- `octI`, `octJ`, `octK`, `octL`, `octIL`, `octJL`, `octKL`: canonical imaginary basis units of
  `TauCeti.DivisionOctonionReal`.
- `octonion_leftAssocMap_ne_rightAssocMap`: proof that `(i ⊗) l` and `i (⊗ l)` define distinct
  `ℝ`-linear maps on `TauCeti.DivisionOctonionReal` (`(i * j) * l ≠ i * (j * l)`).
- `octPolyR`, `octPolyR_expand`, `octPolyR_div_sub_k`: step-by-step division of
  `r(x) = ((x - j)(x - k))(x - jl)` by `p(x) = x - k` in `TauCeti.DivisionOctonionReal`.
- `octPolyR1_div_sub_j`, `octBilinearFactor`, `octQuot_eq_bilinear`, `octPolyR_eq_bilinear`:
  extraction of the second factor `x - j` from the quotient tensor and the exact parenthesized
  bilinear representation of `r(x)` in `(x - j, x - k)`.

## Source correspondence

- `Text.Monomial.English.tex` (`\section{Division of Polynomials in Non-associative Algebra}`,
  Remark on bracketed monomials, Example `r=(x-j)(x-k)(x-jl)`, Example
  `r=(x-j)(x-k)(x-jl) x-j`, equations `r=(x-j)(x-k)(x-jl) q=` and
  `r=(x-j)(x-k)(x-jl) bilinear`), `arXiv:2112.00613v1`. All identities hold identically in
  `TauCeti.DivisionOctonionReal` without invoking associativity.
-/

public section

namespace Papers.arxiv_2112_00613

open TauCeti

/-! ### Parenthesized Linear Maps on Non-Associative Algebras -/

section ParenthesizedMaps

variable (R : Type*) {A : Type*} [CommRing R] [NonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The parenthesized linear map `((a ⊗) b) ∘ x = (a * x) * b` on a non-associative `R`-algebra. -/
def leftAssocMap (a b : A) : A →ₗ[R] A where
  toFun x := (a * x) * b
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' r x := by simp [mul_smul_comm, smul_mul_assoc]

@[simp]
theorem leftAssocMap_apply (a b x : A) :
    leftAssocMap R a b x = (a * x) * b := by rfl

/-- The parenthesized linear map `(a (⊗ b)) ∘ x = a * (x * b)` on a non-associative `R`-algebra. -/
def rightAssocMap (a b : A) : A →ₗ[R] A where
  toFun x := a * (x * b)
  map_add' x y := by rw [add_mul, mul_add]
  map_smul' r x := by simp [smul_mul_assoc, mul_smul_comm]

@[simp]
theorem rightAssocMap_apply (a b x : A) :
    rightAssocMap R a b x = a * (x * b) := by rfl

end ParenthesizedMaps

/-! ### Canonical Basis Units of the Real Octonions -/

section OctonionUnits

/-- The imaginary unit `i` embedded in `TauCeti.DivisionOctonionReal`. -/
def octI : DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩

/-- The imaginary unit `j` embedded in `TauCeti.DivisionOctonionReal`. -/
def octJ : DivisionOctonionReal := ⟨⟨0, 0, 1, 0⟩, 0⟩

/-- The imaginary unit `k` embedded in `TauCeti.DivisionOctonionReal`. -/
def octK : DivisionOctonionReal := ⟨⟨0, 0, 0, 1⟩, 0⟩

/-- The Cayley–Dickson doubling unit `l = (0, 1)` in `TauCeti.DivisionOctonionReal`. -/
def octL : DivisionOctonionReal := ⟨0, 1⟩

/-- The basis unit `il = (0, i)` in `TauCeti.DivisionOctonionReal`. -/
def octIL : DivisionOctonionReal := ⟨0, ⟨0, 1, 0, 0⟩⟩

/-- The basis unit `jl = (0, j)` in `TauCeti.DivisionOctonionReal`. -/
def octJL : DivisionOctonionReal := ⟨0, ⟨0, 0, 1, 0⟩⟩

/-- The basis unit `kl = (0, k)` in `TauCeti.DivisionOctonionReal`. -/
def octKL : DivisionOctonionReal := ⟨0, ⟨0, 0, 0, 1⟩⟩

private theorem oct_ext {x y : DivisionOctonionReal}
    (h1 : x.fst.re = y.fst.re) (h2 : x.fst.imI = y.fst.imI)
    (h3 : x.fst.imJ = y.fst.imJ) (h4 : x.fst.imK = y.fst.imK)
    (h5 : x.snd.re = y.snd.re) (h6 : x.snd.imI = y.snd.imI)
    (h7 : x.snd.imJ = y.snd.imJ) (h8 : x.snd.imK = y.snd.imK) : x = y := by
  cases x; cases y
  congr 1 <;> ext <;> assumption

theorem octI_mul_octJ : octI * octJ = octK := by
  apply oct_ext <;> simp [octI, octJ, octK, CayleyDickson.mul_fst, CayleyDickson.mul_snd]

theorem octJ_mul_octK : octJ * octK = octI := by
  apply oct_ext <;> simp [octI, octJ, octK, CayleyDickson.mul_fst, CayleyDickson.mul_snd]

theorem octI_mul_octK : octI * octK = -octJ := by
  apply oct_ext <;> simp [octI, octJ, octK, CayleyDickson.mul_fst, CayleyDickson.mul_snd]

theorem octJ_mul_octJ : octJ * octJ = -1 := by
  apply oct_ext <;> simp [octJ, CayleyDickson.mul_fst, CayleyDickson.mul_snd]

theorem octJ_mul_octL : octJ * octL = octJL := by
  apply oct_ext <;> simp [octJ, octL, octJL, CayleyDickson.mul_fst, CayleyDickson.mul_snd]

theorem octK_mul_octL : octK * octL = octKL := by
  apply oct_ext <;> simp [octK, octL, octKL, CayleyDickson.mul_fst, CayleyDickson.mul_snd]

theorem octI_mul_octJL : octI * octJL = -octKL := by
  apply oct_ext <;> simp [octI, octJL, octKL, CayleyDickson.mul_fst, CayleyDickson.mul_snd]

/-- Section 11 remark: `(i * j) * l ≠ i * (j * l)` in `DivisionOctonionReal`, so the parenthesized
maps `(i ⊗) l` and `i (⊗ l)` are unequal `ℝ`-linear maps. -/
theorem octonion_leftAssocMap_ne_rightAssocMap :
    leftAssocMap ℝ octI octL ≠ rightAssocMap ℝ octI octL := by
  intro h
  have hev := congrArg (fun f ↦ f octJ) h
  simp only [leftAssocMap_apply, rightAssocMap_apply, octI_mul_octJ, octK_mul_octL,
    octJ_mul_octL, octI_mul_octJL] at hev
  have hk := congrArg (fun z : DivisionOctonionReal ↦ z.snd.imK) hev
  simp [octKL] at hk
  linarith

end OctonionUnits

/-! ### Example `r=(x-j)(x-k)(x-jl)`: Division by `x - k` in Octonions -/

section OctonionExample1

/-- The degree-3 octonion polynomial `r(x) = ((x - j)(x - k))(x - jl)`. -/
def octPolyR (x : DivisionOctonionReal) : DivisionOctonionReal :=
  ((x - octJ) * (x - octK)) * (x - octJL)

/-- The intermediate degree-2 octonion polynomial `r₁(x) = x² - jx - xk + i = (x - j)(x - k)`. -/
def octPolyR1 (x : DivisionOctonionReal) : DivisionOctonionReal :=
  x * x - octJ * x - x * octK + octI

theorem octPolyR1_eq_mul (x : DivisionOctonionReal) :
    octPolyR1 x = (x - octJ) * (x - octK) := by
  simp only [octPolyR1, sub_mul, mul_sub, octJ_mul_octK]
  abel

/-- Explicit expansion of `r(x) = ((x - j)(x - k))(x - jl)` in `DivisionOctonionReal`, using
`-(i * jl) = kl`. -/
theorem octPolyR_expand (x : DivisionOctonionReal) :
    octPolyR x =
      (x * x) * x - (x * x) * octJL - (octJ * x) * x - (x * octK) * x +
        (octJ * x) * octJL + (x * octK) * octJL + octI * x + octKL := by
  rw [octPolyR, ← octPolyR1_eq_mul, octPolyR1]
  simp only [add_mul, sub_mul, mul_sub, octI_mul_octJL]
  abel

/-- Degree-2 quotient map `q₂(x) = (x²)(⊗ 1)` in Example `r=(x-j)(x-k)(x-jl)`. -/
def octQ2 (x : DivisionOctonionReal) : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal :=
  rightAssocMap ℝ (x * x) 1

/-- First remainder `s₂(x) = r(x) - q₂(x) ∘ (x - k)`. -/
def octS2 (x : DivisionOctonionReal) : DivisionOctonionReal :=
  octPolyR x - octQ2 x (x - octK)

theorem octS2_eq (x : DivisionOctonionReal) :
    octS2 x =
      (x * x) * octK - (x * x) * octJL - (octJ * x) * x - (x * octK) * x +
        (octJ * x) * octJL + (x * octK) * octJL + octI * x + octKL := by
  rw [octS2, octPolyR_expand, octQ2, rightAssocMap_apply, mul_one, mul_sub]
  abel

/-- Degree-1 quotient map `q₁(x) = (x ⊗) k - (x ⊗) jl - (jx)(⊗ 1) - (xk)(⊗ 1)`. -/
def octQ1 (x : DivisionOctonionReal) : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal :=
  leftAssocMap ℝ x octK - leftAssocMap ℝ x octJL -
    rightAssocMap ℝ (octJ * x) 1 - rightAssocMap ℝ (x * octK) 1

/-- Second remainder `s₁(x) = s₂(x) - q₁(x) ∘ (x - k)`. -/
def octS1 (x : DivisionOctonionReal) : DivisionOctonionReal :=
  octS2 x - octQ1 x (x - octK)

theorem octS1_eq (x : DivisionOctonionReal) :
    octS1 x = (octJ * x) * (octJL - octK) + octI * x + octKL := by
  rw [octS1, octS2_eq, octQ1]
  simp only [LinearMap.sub_apply, leftAssocMap_apply, rightAssocMap_apply, mul_one,
    mul_sub, sub_mul]
  abel

/-- Degree-0 quotient map `q₀ = (j ⊗)(jl - k) + i(⊗ 1)`. -/
def octQ0 : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal :=
  leftAssocMap ℝ octJ (octJL - octK) + rightAssocMap ℝ octI 1

/-- Final remainder `s₀ = s₁(x) - q₀ ∘ (x - k)`. -/
def octS0 (x : DivisionOctonionReal) : DivisionOctonionReal :=
  octS1 x - octQ0 (x - octK)

theorem octS0_eq_zero (x : DivisionOctonionReal) : octS0 x = 0 := by
  rw [octS0, octS1_eq, octQ0]
  simp only [LinearMap.add_apply, leftAssocMap_apply, rightAssocMap_apply, mul_one,
    mul_sub, sub_mul, octJ_mul_octK, octI_mul_octJL, octI_mul_octK]
  abel

/-- Combined quotient linear map `q(x) = q₀ + q₁(x) + q₂(x)` of `r(x)` divided by `x - k`. -/
def octQuot (x : DivisionOctonionReal) : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal :=
  octQ0 + octQ1 x + octQ2 x

/-- Exact division identity `r(x) = (q₀ + q₁(x) + q₂(x)) ∘ (x - k)` in `DivisionOctonionReal`. -/
theorem octPolyR_div_sub_k (x : DivisionOctonionReal) :
    octPolyR x = octQuot x (x - octK) := by
  have h0 : octS0 x = 0 := octS0_eq_zero x
  rw [octS0, octS1, octS2] at h0
  rw [octQuot, LinearMap.add_apply, LinearMap.add_apply]
  have h1 : octPolyR x - (octQ0 (x - octK) + octQ1 x (x - octK) + octQ2 x (x - octK)) = 0 := by
    rw [← h0]; abel
  exact sub_eq_zero.mp h1

end OctonionExample1

/-! ### Example `r=(x-j)(x-k)(x-jl) x-j` and Bilinear Factorization in Octonions -/

section OctonionExample2

/-- Rewriting the quotient tensor as
`q(x) = ((x - j) ⊗)(k - jl) + (x² - jx - xk + i)(⊗ 1)`. -/
theorem octQuot_eq (x : DivisionOctonionReal) :
    octQuot x =
      leftAssocMap ℝ (x - octJ) (octK - octJL) + rightAssocMap ℝ (octPolyR1 x) 1 := by
  apply LinearMap.ext
  intro y
  simp only [octQuot, octQ0, octQ1, octQ2, octPolyR1, LinearMap.add_apply, LinearMap.sub_apply,
    leftAssocMap_apply, rightAssocMap_apply, mul_one, mul_sub, sub_mul, add_mul]
  abel

/-- First remainder in dividing `r₁(x) = x² - jx - xk + i` by `x - j` in `DivisionOctonionReal`. -/
theorem octPolyR1_div_step1 (x : DivisionOctonionReal) :
    octPolyR1 x - rightAssocMap ℝ x 1 (x - octJ) =
      -(octJ * x) - x * octK + x * octJ + octI := by
  rw [octPolyR1, rightAssocMap_apply, mul_one, mul_sub]
  abel

/-- Zero final remainder in dividing `r₁(x)` by `x - j` in `DivisionOctonionReal`. -/
theorem octPolyR1_div_step0 (x : DivisionOctonionReal) :
    (-(octJ * x) - x * octK + x * octJ + octI) -
      (-rightAssocMap ℝ octJ 1 - leftAssocMap ℝ 1 octK + leftAssocMap ℝ 1 octJ) (x - octJ) = 0 := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    leftAssocMap_apply, rightAssocMap_apply, one_mul, mul_one, mul_sub, sub_mul,
    octJ_mul_octK, octJ_mul_octJ]
  abel

/-- Exact factorization of `r₁(x) = x² - jx - xk + i` by `x - j` in `DivisionOctonionReal`
(Equation `r1=x2-jx-xk+i 8`). -/
theorem octPolyR1_div_sub_j (x : DivisionOctonionReal) :
    octPolyR1 x =
      (leftAssocMap ℝ 1 (octJ - octK) + rightAssocMap ℝ (x - octJ) 1) (x - octJ) := by
  simp only [octPolyR1, LinearMap.add_apply, leftAssocMap_apply, rightAssocMap_apply,
    one_mul, mul_one, mul_sub, sub_mul, octJ_mul_octK, octJ_mul_octJ]
  abel

/-- The parenthesized bilinear map of Equation `r=(x-j)(x-k)(x-jl) bilinear`:
`B(x)(y, z) = (y * z) * (k - jl) + (y * (j - k)) * z + ((x - j) * y) * z`. -/
def octBilinearFactor (x : DivisionOctonionReal) :
    DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal where
  toFun y :=
    { toFun := fun z ↦ (y * z) * (octK - octJL) + (y * (octJ - octK)) * z + ((x - octJ) * y) * z
      map_add' := fun z₁ z₂ ↦ by
        simp only [mul_add, add_mul]
        abel
      map_smul' := fun r z ↦ by
        simp [mul_smul_comm, smul_mul_assoc, smul_add] }
  map_add' y₁ y₂ := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul, mul_add]
    abel
  map_smul' r y := by
    apply LinearMap.ext
    intro z
    simp [smul_mul_assoc, mul_smul_comm, smul_add]

@[simp]
theorem octBilinearFactor_apply (x y z : DivisionOctonionReal) :
    octBilinearFactor x y z =
      (y * z) * (octK - octJL) + (y * (octJ - octK)) * z + ((x - octJ) * y) * z := by rfl

/-- Equation `r=(x-j)(x-k)(x-jl) q=`: the quotient map `octQuot x` equals the bilinear map
partially applied to `x - j`. -/
theorem octQuot_eq_bilinear (x z : DivisionOctonionReal) :
    octQuot x z = octBilinearFactor x (x - octJ) z := by
  rw [octQuot_eq, LinearMap.add_apply, leftAssocMap_apply, rightAssocMap_apply, mul_one,
    octPolyR1_div_sub_j, LinearMap.add_apply, leftAssocMap_apply, rightAssocMap_apply,
    one_mul, mul_one, add_mul, octBilinearFactor_apply, add_assoc]

/-- Equation `r=(x-j)(x-k)(x-jl) bilinear`: exact parenthesized bilinear representation
`r(x) = B(x)(x - j, x - k)` holding for all `x ∈ DivisionOctonionReal`. -/
theorem octPolyR_eq_bilinear (x : DivisionOctonionReal) :
    octPolyR x = octBilinearFactor x (x - octJ) (x - octK) := by
  rw [octPolyR_div_sub_k, octQuot_eq_bilinear]

end OctonionExample2

end Papers.arxiv_2112_00613
