module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
"Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory",
arXiv:2108.08159 (staged source HieuVuHoa_Ver10.tex), https://arxiv.org/abs/2108.08159.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2108_08159.S545Model
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Quotient

/-!
# Real and Complex Affine-Line Lie Algebra Models

This module constructs canonical real bases, dimension formulas, solvability instances/theorems,
universal basis-recognition isomorphisms for the real and complex affine-line Lie algebras
$\mathrm{aff}(\mathbb{R})$ (`TauCeti.LieAlgebra.AffineLine ℝ`) and
$\mathrm{aff}(\mathbb{C})$ (`RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)`), and the
explicit quotient isomorphism from `S545 ℝ ⧸ derivedSeries ℝ (S545 ℝ) 2` onto
$\mathrm{aff}(\mathbb{C})$, proved under standard Lean axioms:

1. **Real affine line $\mathrm{aff}(\mathbb{R})$**: coordinate equivalence
   `affRealToFunLinearEquiv`, canonical basis `affRealBasis`, dimension `2` (`finrank_affReal`),
   solvability of `TauCeti.LieAlgebra.AffineLine R` (`derivedSeries_two_affineLine_eq_bot`,
   `isSolvable_affineLine`), and universal basis recognition `affRealLieEquivOfBasis`.
2. **Complex affine line $\mathrm{aff}(\mathbb{C})$**: canonical real generators
   `affComplexX1`, `affComplexX2`, `affComplexY1`, `affComplexY2`, basis `affComplexBasis`,
   real dimension `4` (`finrank_affComplex`), solvability (`derivedSeries_two_affComplex_eq_bot`,
   `isSolvable_affComplex`), and universal basis recognition `affComplexLieEquivOfBasis`.
3. **Quotient bridge from $\mathfrak{s}_{5,45}$ to $\mathrm{aff}(\mathbb{C})$**: surjective Lie
   homomorphism `s545ToAffComplex` with kernel `derivedSeries ℝ (S545 ℝ) 2` (`ker_s545ToAffComplex`)
   inducing `s545QuotientDerivedTwoLieEquiv`.

## Main declarations

- `Papers.arxiv_2108_08159.affRealToFunLinearEquiv`,
  `Papers.arxiv_2108_08159.affRealBasis`,
  `Papers.arxiv_2108_08159.finrank_affReal`,
  `Papers.arxiv_2108_08159.derivedSeries_two_affineLine_eq_bot`,
  `Papers.arxiv_2108_08159.isSolvable_affineLine`,
  `Papers.arxiv_2108_08159.affRealLieEquivOfBasis`.
- `Papers.arxiv_2108_08159.affComplexX1`, `Papers.arxiv_2108_08159.affComplexX2`,
  `Papers.arxiv_2108_08159.affComplexY1`, `Papers.arxiv_2108_08159.affComplexY2`,
  `Papers.arxiv_2108_08159.affComplexBasis`,
  `Papers.arxiv_2108_08159.finrank_affComplex`,
  `Papers.arxiv_2108_08159.derivedSeries_two_affComplex_eq_bot`,
  `Papers.arxiv_2108_08159.isSolvable_affComplex`,
  `Papers.arxiv_2108_08159.affComplexLieEquivOfBasis`.
- `Papers.arxiv_2108_08159.s545ToAffComplex`,
  `Papers.arxiv_2108_08159.ker_s545ToAffComplex`,
  `Papers.arxiv_2108_08159.s545QuotientDerivedTwoLieEquiv`.

## Source correspondence

In `HieuVuHoa_Ver10.tex` (`arXiv:2108.08159`):
- Theorem 3.6 Case 3 (line 605):
  `Papers.arxiv_2108_08159.s545ToAffComplex`,
  `Papers.arxiv_2108_08159.ker_s545ToAffComplex`,
  `Papers.arxiv_2108_08159.s545QuotientDerivedTwoLieEquiv`.
- Remark 3.7(2) (lines 614–623):
  `Papers.arxiv_2108_08159.affRealBasis`,
  `Papers.arxiv_2108_08159.affRealLieEquivOfBasis`,
  `Papers.arxiv_2108_08159.affComplexBasis`,
  `Papers.arxiv_2108_08159.affComplexLieEquivOfBasis`.
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open LieAlgebra

/-! ### Real affine-line Lie algebra (`aff(ℝ)`) -/

section RealAffineLine

/-- Coordinate `ℝ`-linear equivalence `TauCeti.LieAlgebra.AffineLine ℝ ≃ₗ[ℝ] (Fin 2 → ℝ)`. -/
def affRealToFunLinearEquiv : TauCeti.LieAlgebra.AffineLine ℝ ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun u := ![u.1, u.2]
  invFun v := (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem affRealToFunLinearEquiv_def (u : TauCeti.LieAlgebra.AffineLine ℝ) :
    affRealToFunLinearEquiv u = ![u.1, u.2] := rfl
@[simp, grind =] theorem affRealToFunLinearEquiv_apply (u : TauCeti.LieAlgebra.AffineLine ℝ) :
    affRealToFunLinearEquiv u = ![u.1, u.2] := rfl
@[simp, grind =] theorem affRealToFunLinearEquiv_symm_apply (v : Fin 2 → ℝ) :
    affRealToFunLinearEquiv.symm v = (v 0, v 1) := rfl

/-- Canonical `ℝ`-basis `!(dilation ℝ, translation ℝ)` of `TauCeti.LieAlgebra.AffineLine ℝ`
($\mathrm{aff}(\mathbb{R})$). -/
noncomputable def affRealBasis : Module.Basis (Fin 2) ℝ (TauCeti.LieAlgebra.AffineLine ℝ) :=
  Module.Basis.ofEquivFun affRealToFunLinearEquiv

theorem affRealBasis_def : affRealBasis = Module.Basis.ofEquivFun affRealToFunLinearEquiv := rfl
@[simp] theorem affRealBasis_equivFun : affRealBasis.equivFun = affRealToFunLinearEquiv :=
  Module.Basis.equivFun_ofEquivFun _
@[simp] theorem affRealBasis_zero :
    affRealBasis 0 = TauCeti.LieAlgebra.AffineLine.dilation ℝ := by
  rw [affRealBasis, Module.Basis.coe_ofEquivFun]; ext <;> simp
@[simp] theorem affRealBasis_one :
    affRealBasis 1 = TauCeti.LieAlgebra.AffineLine.translation ℝ := by
  rw [affRealBasis, Module.Basis.coe_ofEquivFun]; ext <;> simp

/-- The real affine-line Lie algebra `TauCeti.LieAlgebra.AffineLine ℝ` has dimension `2`. -/
theorem finrank_affReal : Module.finrank ℝ (TauCeti.LieAlgebra.AffineLine ℝ) = 2 := by
  rw [affRealToFunLinearEquiv.finrank_eq, Module.finrank_fin_fun]

private lemma fst_eq_zero_of_mem_derivedSeries_one_affineLine {R : Type*} [CommRing R]
    {u : TauCeti.LieAlgebra.AffineLine R}
    (hu : u ∈ derivedSeries R (TauCeti.LieAlgebra.AffineLine R) 1) : u.1 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
    derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
  refine Submodule.span_induction (p := fun w _ ↦ w.1 = 0) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, -, b, -, rfl⟩; rfl
  · rfl
  · rintro a b _ _ ha hb; simp [ha, hb]
  · rintro r a _ ha; simp [ha]

/-- The second derived ideal of `TauCeti.LieAlgebra.AffineLine R` vanishes over any commutative
ring `R`. -/
theorem derivedSeries_two_affineLine_eq_bot (R : Type*) [CommRing R] :
    derivedSeries R (TauCeti.LieAlgebra.AffineLine R) 2 = ⊥ := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_eq_bot_iff]
  intro u hu v hv
  ext <;> simp [fst_eq_zero_of_mem_derivedSeries_one_affineLine hu,
    fst_eq_zero_of_mem_derivedSeries_one_affineLine hv]

/-- `TauCeti.LieAlgebra.AffineLine R` is solvable over any commutative ring `R`. -/
scoped instance instIsSolvableAffineLine {R : Type*} [CommRing R] :
    LieAlgebra.IsSolvable (TauCeti.LieAlgebra.AffineLine R) :=
  LieAlgebra.IsSolvable.mk (R := R) (derivedSeries_two_affineLine_eq_bot R)

/-- `TauCeti.LieAlgebra.AffineLine R` is solvable over any commutative ring `R`. -/
theorem isSolvable_affineLine (R : Type*) [CommRing R] :
    LieAlgebra.IsSolvable (TauCeti.LieAlgebra.AffineLine R) :=
  instIsSolvableAffineLine

/-- **Universal basis recognition for $\mathrm{aff}(\mathbb{R})$**: any `ℝ`-Lie algebra `L`
admitting a `Fin 2`-basis `(b 0, b 1)` with `⁅b 0, b 1⁆ = b 1` is isomorphic to
`TauCeti.LieAlgebra.AffineLine ℝ`. -/
noncomputable def affRealLieEquivOfBasis {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 2) ℝ L) (h01 : ⁅b 0, b 1⁆ = b 1) :
    TauCeti.LieAlgebra.AffineLine ℝ ≃ₗ⁅ℝ⁆ L :=
  { affRealBasis.equiv b (Equiv.refl _) with
    map_lie' {u v} :=
      have he1 :
          affRealBasis.equiv b (Equiv.refl _) (TauCeti.LieAlgebra.AffineLine.translation ℝ) =
            b 1 := by
        rw [← affRealBasis_one, Module.Basis.equiv_apply, Equiv.refl_apply]
      basis_equiv_map_lie_of_lt affRealBasis b (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd hij (by decide)
          | simp [he1, h01]) u v }

theorem affRealLieEquivOfBasis_def {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 2) ℝ L) (h01 : ⁅b 0, b 1⁆ = b 1)
    (u : TauCeti.LieAlgebra.AffineLine ℝ) :
    affRealLieEquivOfBasis b h01 u = affRealBasis.equiv b (Equiv.refl _) u := rfl

@[simp] theorem affRealLieEquivOfBasis_dilation {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 2) ℝ L) (h01 : ⁅b 0, b 1⁆ = b 1) :
    affRealLieEquivOfBasis b h01 (TauCeti.LieAlgebra.AffineLine.dilation ℝ) = b 0 := by
  rw [affRealLieEquivOfBasis_def, ← affRealBasis_zero, Module.Basis.equiv_apply, Equiv.refl_apply]

@[simp] theorem affRealLieEquivOfBasis_translation {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 2) ℝ L) (h01 : ⁅b 0, b 1⁆ = b 1) :
    affRealLieEquivOfBasis b h01 (TauCeti.LieAlgebra.AffineLine.translation ℝ) = b 1 := by
  rw [affRealLieEquivOfBasis_def, ← affRealBasis_one, Module.Basis.equiv_apply, Equiv.refl_apply]

@[simp] theorem affRealLieEquivOfBasis_symm_apply_basis {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 2) ℝ L) (h01 : ⁅b 0, b 1⁆ = b 1) (i : Fin 2) :
    (affRealLieEquivOfBasis b h01).symm (b i) = affRealBasis i := by
  apply EquivLike.injective (affRealLieEquivOfBasis b h01)
  rw [LieEquiv.apply_symm_apply, affRealLieEquivOfBasis_def, Module.Basis.equiv_apply,
    Equiv.refl_apply]

end RealAffineLine

/-! ### Complex affine-line Lie algebra (`aff(ℂ)`) -/

section ComplexAffineLine

/-- First canonical real basis vector `(1, 0)` of
`RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)` ($\mathrm{aff}(\mathbb{C})$). -/
def affComplexX1 : RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) :=
  (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm (1, 0)
/-- Second canonical real basis vector `(Complex.I, 0)` of
`RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)` ($\mathrm{aff}(\mathbb{C})$). -/
def affComplexX2 : RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) :=
  (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm (Complex.I, 0)
/-- Third canonical real basis vector `(0, 1)` of
`RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)` ($\mathrm{aff}(\mathbb{C})$). -/
def affComplexY1 : RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) :=
  (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm (0, 1)
/-- Fourth canonical real basis vector `(0, Complex.I)` of
`RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)` ($\mathrm{aff}(\mathbb{C})$). -/
def affComplexY2 : RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) :=
  (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm (0, Complex.I)

theorem affComplexX1_def :
    affComplexX1 =
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm (1, 0) := rfl
theorem affComplexX2_def :
    affComplexX2 =
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm (Complex.I, 0) := rfl
theorem affComplexY1_def :
    affComplexY1 =
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm (0, 1) := rfl
theorem affComplexY2_def :
    affComplexY2 =
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm (0, Complex.I) := rfl

@[simp, grind =] theorem addEquiv_affComplexX1 :
    RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) affComplexX1 = (1, 0) := rfl
@[simp, grind =] theorem addEquiv_affComplexX2 :
    RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) affComplexX2 =
      (Complex.I, 0) := rfl
@[simp, grind =] theorem addEquiv_affComplexY1 :
    RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) affComplexY1 = (0, 1) := rfl
@[simp, grind =] theorem addEquiv_affComplexY2 :
    RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) affComplexY2 =
      (0, Complex.I) := rfl

private lemma addEquiv_affComplex_lie
    (u v : RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) :
    RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) ⁅u, v⁆ =
      ⁅RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u,
       RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) v⁆ := rfl

/-- In $\mathrm{aff}(\mathbb{C})$, the generators `X1 = (1, 0)` and `X2 = (i, 0)` commute. -/
@[simp] theorem lie_affComplexX1_affComplexX2 : ⁅affComplexX1, affComplexX2⁆ = 0 :=
  (RestrictScalars.addEquiv ℝ ℂ _).injective (by rw [addEquiv_affComplex_lie]; ext <;> simp)

@[simp] theorem lie_affComplexX2_affComplexX1 : ⁅affComplexX2, affComplexX1⁆ = 0 :=
  (RestrictScalars.addEquiv ℝ ℂ _).injective (by rw [addEquiv_affComplex_lie]; ext <;> simp)

/-- In $\mathrm{aff}(\mathbb{C})$, the translation generators `Y1 = (0, 1)` and `Y2 = (0, i)`
commute. -/
@[simp] theorem lie_affComplexY1_affComplexY2 : ⁅affComplexY1, affComplexY2⁆ = 0 :=
  (RestrictScalars.addEquiv ℝ ℂ _).injective (by rw [addEquiv_affComplex_lie]; ext <;> simp)

@[simp] theorem lie_affComplexY2_affComplexY1 : ⁅affComplexY2, affComplexY1⁆ = 0 :=
  (RestrictScalars.addEquiv ℝ ℂ _).injective (by rw [addEquiv_affComplex_lie]; ext <;> simp)

/-- In $\mathrm{aff}(\mathbb{C})$, `⁅X1, Y1⁆ = Y1`. -/
@[simp] theorem lie_affComplexX1_affComplexY1 : ⁅affComplexX1, affComplexY1⁆ = affComplexY1 :=
  (RestrictScalars.addEquiv ℝ ℂ _).injective (by rw [addEquiv_affComplex_lie]; ext <;> simp)

@[simp] theorem lie_affComplexY1_affComplexX1 : ⁅affComplexY1, affComplexX1⁆ = -affComplexY1 :=
  (RestrictScalars.addEquiv ℝ ℂ _).injective (by rw [addEquiv_affComplex_lie]; ext <;> simp)

/-- In $\mathrm{aff}(\mathbb{C})$, `⁅X1, Y2⁆ = Y2`. -/
@[simp] theorem lie_affComplexX1_affComplexY2 : ⁅affComplexX1, affComplexY2⁆ = affComplexY2 :=
  (RestrictScalars.addEquiv ℝ ℂ _).injective (by rw [addEquiv_affComplex_lie]; ext <;> simp)

@[simp] theorem lie_affComplexY2_affComplexX1 : ⁅affComplexY2, affComplexX1⁆ = -affComplexY2 :=
  (RestrictScalars.addEquiv ℝ ℂ _).injective (by rw [addEquiv_affComplex_lie]; ext <;> simp)

/-- In $\mathrm{aff}(\mathbb{C})$, `⁅X2, Y1⁆ = Y2`. -/
@[simp] theorem lie_affComplexX2_affComplexY1 : ⁅affComplexX2, affComplexY1⁆ = affComplexY2 :=
  (RestrictScalars.addEquiv ℝ ℂ _).injective (by rw [addEquiv_affComplex_lie]; ext <;> simp)

@[simp] theorem lie_affComplexY1_affComplexX2 : ⁅affComplexY1, affComplexX2⁆ = -affComplexY2 :=
  (RestrictScalars.addEquiv ℝ ℂ _).injective (by rw [addEquiv_affComplex_lie]; ext <;> simp)

/-- In $\mathrm{aff}(\mathbb{C})$, `⁅X2, Y2⁆ = -Y1`. -/
@[simp] theorem lie_affComplexX2_affComplexY2 : ⁅affComplexX2, affComplexY2⁆ = -affComplexY1 :=
  (RestrictScalars.addEquiv ℝ ℂ _).injective (by rw [addEquiv_affComplex_lie]; ext <;> simp)

@[simp] theorem lie_affComplexY2_affComplexX2 : ⁅affComplexY2, affComplexX2⁆ = affComplexY1 :=
  (RestrictScalars.addEquiv ℝ ℂ _).injective (by rw [addEquiv_affComplex_lie]; ext <;> simp)

/-- Real coordinate equivalence
`RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
noncomputable def affComplexToFunLinearEquiv :
    RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun u :=
    ![(RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).1.re,
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).1.im,
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).2.re,
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).2.im]
  invFun v :=
    (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm
      (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)
  left_inv u := (RestrictScalars.addEquiv ℝ ℂ _).injective (by ext <;> apply Complex.ext <;> simp)
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r u := by ext i; fin_cases i <;> simp [RestrictScalars.addEquiv_map_smul]

theorem affComplexToFunLinearEquiv_def
    (u : RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) :
    affComplexToFunLinearEquiv u =
      ![(RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).1.re,
        (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).1.im,
        (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).2.re,
        (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).2.im] := rfl
@[simp, grind =] theorem affComplexToFunLinearEquiv_apply
    (u : RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) :
    affComplexToFunLinearEquiv u =
      ![(RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).1.re,
        (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).1.im,
        (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).2.re,
        (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).2.im] := rfl
@[simp, grind =] theorem affComplexToFunLinearEquiv_symm_apply (v : Fin 4 → ℝ) :
    affComplexToFunLinearEquiv.symm v =
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm
        (⟨v 0, v 1⟩, ⟨v 2, v 3⟩) := rfl

/-- Canonical `ℝ`-basis `(affComplexX1, affComplexX2, affComplexY1, affComplexY2)` of
`RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)` ($\mathrm{aff}(\mathbb{C})$). -/
noncomputable def affComplexBasis :
    Module.Basis (Fin 4) ℝ (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) :=
  Module.Basis.ofEquivFun affComplexToFunLinearEquiv

theorem affComplexBasis_def :
    affComplexBasis = Module.Basis.ofEquivFun affComplexToFunLinearEquiv := rfl
@[simp] theorem affComplexBasis_equivFun :
    affComplexBasis.equivFun = affComplexToFunLinearEquiv :=
  Module.Basis.equivFun_ofEquivFun _
@[simp] theorem affComplexBasis_zero : affComplexBasis 0 = affComplexX1 := by
  rw [affComplexBasis, Module.Basis.coe_ofEquivFun]
  exact (RestrictScalars.addEquiv ℝ ℂ _).injective (by ext <;> apply Complex.ext <;> simp)
@[simp] theorem affComplexBasis_one : affComplexBasis 1 = affComplexX2 := by
  rw [affComplexBasis, Module.Basis.coe_ofEquivFun]
  exact (RestrictScalars.addEquiv ℝ ℂ _).injective (by ext <;> apply Complex.ext <;> simp)
@[simp] theorem affComplexBasis_two : affComplexBasis 2 = affComplexY1 := by
  rw [affComplexBasis, Module.Basis.coe_ofEquivFun]
  exact (RestrictScalars.addEquiv ℝ ℂ _).injective (by ext <;> apply Complex.ext <;> simp)
@[simp] theorem affComplexBasis_three : affComplexBasis 3 = affComplexY2 := by
  rw [affComplexBasis, Module.Basis.coe_ofEquivFun]
  exact (RestrictScalars.addEquiv ℝ ℂ _).injective (by ext <;> apply Complex.ext <;> simp)

/-- `RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)` has real dimension `4`. -/
theorem finrank_affComplex :
    Module.finrank ℝ (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) = 4 := by
  rw [affComplexToFunLinearEquiv.finrank_eq, Module.finrank_fin_fun]

private lemma fst_eq_zero_of_mem_derivedSeries_one_affComplex
    {u : RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)}
    (hu : u ∈ derivedSeries ℝ (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) 1) :
    (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).1 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
    derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
  refine Submodule.span_induction
    (p := fun w _ ↦
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) w).1 = 0) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, -, b, -, rfl⟩; rfl
  · simp
  · rintro a b _ _ ha hb; simp [ha, hb]
  · rintro r a _ ha; simp [RestrictScalars.addEquiv_map_smul, ha]

/-- The second derived ideal of `RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)`
vanishes. -/
theorem derivedSeries_two_affComplex_eq_bot :
    derivedSeries ℝ (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) 2 = ⊥ := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_eq_bot_iff]
  intro u hu v hv
  apply (RestrictScalars.addEquiv ℝ ℂ _).injective
  rw [addEquiv_affComplex_lie]
  ext <;> simp [fst_eq_zero_of_mem_derivedSeries_one_affComplex hu,
    fst_eq_zero_of_mem_derivedSeries_one_affComplex hv]

/-- `RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)` is solvable over `ℝ`. -/
scoped instance instIsSolvableAffComplex :
    LieAlgebra.IsSolvable (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) :=
  LieAlgebra.IsSolvable.mk (R := ℝ) derivedSeries_two_affComplex_eq_bot

/-- `RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)` is solvable over `ℝ`. -/
theorem isSolvable_affComplex :
    LieAlgebra.IsSolvable (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) :=
  instIsSolvableAffComplex

/-- **Universal basis recognition for $\mathrm{aff}(\mathbb{C})$**: any `ℝ`-Lie algebra `L`
admitting a `Fin 4`-basis `(b 0, b 1, b 2, b 3)` satisfying the 6 bracket relations of
`(X_1, X_2, Y_1, Y_2)` is isomorphic to
`RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)`. -/
noncomputable def affComplexLieEquivOfBasis {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 4) ℝ L)
    (h01 : ⁅b 0, b 1⁆ = 0) (h02 : ⁅b 0, b 2⁆ = b 2) (h03 : ⁅b 0, b 3⁆ = b 3)
    (h12 : ⁅b 1, b 2⁆ = b 3) (h13 : ⁅b 1, b 3⁆ = -b 2) (h23 : ⁅b 2, b 3⁆ = 0) :
    RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) ≃ₗ⁅ℝ⁆ L where
  toFun u :=
    (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).1.re • b 0 +
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).1.im • b 1 +
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).2.re • b 2 +
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).2.im • b 3
  invFun x :=
    (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm
      (⟨b.repr x 0, b.repr x 1⟩, ⟨b.repr x 2, b.repr x 3⟩)
  left_inv u :=
    (RestrictScalars.addEquiv ℝ ℂ _).injective (by ext <;> apply Complex.ext <;> simp)
  right_inv x := (Fin.sum_univ_four fun i ↦ b.repr x i • b i).symm.trans (b.sum_repr x)
  map_add' u v := by simp [add_smul]; abel
  map_smul' r u := by simp [RestrictScalars.addEquiv_map_smul, smul_add, mul_smul]
  map_lie' {u v} := by
    have h10 : ⁅b 1, b 0⁆ = 0 := by rw [← lie_skew, h01, neg_zero]
    have h20 : ⁅b 2, b 0⁆ = -b 2 := by rw [← lie_skew, h02]
    have h30 : ⁅b 3, b 0⁆ = -b 3 := by rw [← lie_skew, h03]
    have h21 : ⁅b 2, b 1⁆ = -b 3 := by rw [← lie_skew, h12]
    have h31 : ⁅b 3, b 1⁆ = b 2 := by rw [← lie_skew, h13, neg_neg]
    have h32 : ⁅b 3, b 2⁆ = 0 := by rw [← lie_skew, h23, neg_zero]
    have hlie : RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) ⁅u, v⁆ =
        ⁅RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u,
         RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) v⁆ := rfl
    rw [hlie]
    simp only [TauCeti.LieAlgebra.AffineLine.fst_lie, TauCeti.LieAlgebra.AffineLine.snd_lie,
      Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, zero_smul, zero_add, add_lie, lie_add, smul_lie, lie_smul, lie_self,
      h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31, h32, smul_zero, smul_neg, add_zero]
    module

theorem affComplexLieEquivOfBasis_apply {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 4) ℝ L) (h01 h02 h03 h12 h13 h23)
    (u : RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) :
    affComplexLieEquivOfBasis b h01 h02 h03 h12 h13 h23 u =
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).1.re • b 0 +
        (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).1.im • b 1 +
        (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).2.re • b 2 +
        (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).2.im • b 3 := rfl

theorem affComplexLieEquivOfBasis_symm_apply {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 4) ℝ L) (h01 h02 h03 h12 h13 h23) (x : L) :
    (affComplexLieEquivOfBasis b h01 h02 h03 h12 h13 h23).symm x =
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm
        (⟨b.repr x 0, b.repr x 1⟩, ⟨b.repr x 2, b.repr x 3⟩) := rfl

@[simp] theorem affComplexLieEquivOfBasis_affComplexX1 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 4) ℝ L) (h01 h02 h03 h12 h13 h23) :
    affComplexLieEquivOfBasis b h01 h02 h03 h12 h13 h23 affComplexX1 = b 0 := by
  simp [affComplexLieEquivOfBasis_apply]

@[simp] theorem affComplexLieEquivOfBasis_affComplexX2 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 4) ℝ L) (h01 h02 h03 h12 h13 h23) :
    affComplexLieEquivOfBasis b h01 h02 h03 h12 h13 h23 affComplexX2 = b 1 := by
  simp [affComplexLieEquivOfBasis_apply]

@[simp] theorem affComplexLieEquivOfBasis_affComplexY1 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 4) ℝ L) (h01 h02 h03 h12 h13 h23) :
    affComplexLieEquivOfBasis b h01 h02 h03 h12 h13 h23 affComplexY1 = b 2 := by
  simp [affComplexLieEquivOfBasis_apply]

@[simp] theorem affComplexLieEquivOfBasis_affComplexY2 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 4) ℝ L) (h01 h02 h03 h12 h13 h23) :
    affComplexLieEquivOfBasis b h01 h02 h03 h12 h13 h23 affComplexY2 = b 3 := by
  simp [affComplexLieEquivOfBasis_apply]

@[simp] theorem affComplexLieEquivOfBasis_symm_apply_basis {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 4) ℝ L) (h01 h02 h03 h12 h13 h23) (i : Fin 4) :
    (affComplexLieEquivOfBasis b h01 h02 h03 h12 h13 h23).symm (b i) = affComplexBasis i := by
  rw [affComplexLieEquivOfBasis_symm_apply]
  fin_cases i <;>
    exact (RestrictScalars.addEquiv ℝ ℂ _).injective (by ext <;> apply Complex.ext <;> simp)

end ComplexAffineLine

/-! ### Quotient bridge from `S545 ℝ` to `aff(ℂ)` -/

section S545Quotient

/-- Canonical surjective Lie algebra projection from `S545 ℝ` onto
`RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)` forgetting the `z`-coordinate. -/
noncomputable def s545ToAffComplex :
    S545 ℝ →ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) where
  toFun u :=
    (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm
      (⟨u.x1, u.x2⟩, ⟨u.y1, u.y2⟩)
  map_add' u v :=
    (RestrictScalars.addEquiv ℝ ℂ _).injective (by ext <;> apply Complex.ext <;> simp)
  map_smul' r u :=
    (RestrictScalars.addEquiv ℝ ℂ _).injective
      (by ext <;> apply Complex.ext <;> simp [RestrictScalars.addEquiv_map_smul])
  map_lie' {u v} :=
    (RestrictScalars.addEquiv ℝ ℂ _).injective <| by
      change ((⟨(0 : ℝ), (0 : ℝ)⟩,
        ⟨(u.x1 * v.y1 - v.x1 * u.y1) - (u.x2 * v.y2 - v.x2 * u.y2),
         (u.x1 * v.y2 - v.x1 * u.y2) + (u.x2 * v.y1 - v.x2 * u.y1)⟩) :
          TauCeti.LieAlgebra.AffineLine ℂ) =
        ⁅((⟨u.x1, u.x2⟩, ⟨u.y1, u.y2⟩) : TauCeti.LieAlgebra.AffineLine ℂ),
         ((⟨v.x1, v.x2⟩, ⟨v.y1, v.y2⟩) : TauCeti.LieAlgebra.AffineLine ℂ)⁆
      ext <;> apply Complex.ext <;> simp <;> ring

theorem s545ToAffComplex_def (u : S545 ℝ) :
    s545ToAffComplex u =
      (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)).symm
        (⟨u.x1, u.x2⟩, ⟨u.y1, u.y2⟩) := rfl

@[simp, grind =] theorem addEquiv_s545ToAffComplex (u : S545 ℝ) :
    RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) (s545ToAffComplex u) =
      (⟨u.x1, u.x2⟩, ⟨u.y1, u.y2⟩) := rfl

/-- The kernel of `s545ToAffComplex` is the second derived ideal of `S545 ℝ`. -/
@[simp] theorem ker_s545ToAffComplex :
    s545ToAffComplex.ker = derivedSeries ℝ (S545 ℝ) 2 := by
  ext u
  rw [LieHom.mem_ker, S545.mem_derivedSeries_two_iff]
  constructor
  · intro h
    have h' := congrArg (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) h
    simp only [addEquiv_s545ToAffComplex, map_zero, Prod.mk_eq_zero, Complex.ext_iff,
      Complex.zero_re, Complex.zero_im] at h'
    exact ⟨h'.1.1, h'.1.2, h'.2.1, h'.2.2⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    exact (RestrictScalars.addEquiv ℝ ℂ _).injective
      (by ext <;> apply Complex.ext <;> simp [hx1, hx2, hy1, hy2])

/-- **Explicit quotient isomorphism** identifying `S545 ℝ ⧸ derivedSeries ℝ (S545 ℝ) 2` with
`RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)` ($\mathrm{aff}(\mathbb{C})$). -/
noncomputable def s545QuotientDerivedTwoLieEquiv :
    (S545 ℝ ⧸ derivedSeries ℝ (S545 ℝ) 2) ≃ₗ⁅ℝ⁆
      RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) :=
  LieEquiv.ofBijective
    ((derivedSeries ℝ (S545 ℝ) 2).liftQ s545ToAffComplex ker_s545ToAffComplex.symm.le)
    ⟨(LieIdeal.liftQ_injective_iff (derivedSeries ℝ (S545 ℝ) 2) _ _).2 ker_s545ToAffComplex.le,
     (LieIdeal.liftQ_surjective_iff (derivedSeries ℝ (S545 ℝ) 2) _ _).2 fun w ↦
       ⟨⟨(RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) w).1.re,
         (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) w).1.im,
         (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) w).2.re,
         (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) w).2.im, 0⟩,
        (RestrictScalars.addEquiv ℝ ℂ _).injective (by ext <;> apply Complex.ext <;> simp)⟩⟩

@[simp] theorem s545QuotientDerivedTwoLieEquiv_apply_mk (u : S545 ℝ) :
    s545QuotientDerivedTwoLieEquiv (LieSubmodule.Quotient.mk u) = s545ToAffComplex u :=
  (derivedSeries ℝ (S545 ℝ) 2).liftQ_apply s545ToAffComplex _ u

@[simp] theorem s545QuotientDerivedTwoLieEquiv_symm_apply
    (w : RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) :
    s545QuotientDerivedTwoLieEquiv.symm w =
      LieSubmodule.Quotient.mk
        ⟨(RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) w).1.re,
         (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) w).1.im,
         (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) w).2.re,
         (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) w).2.im, 0⟩ := by
  apply EquivLike.injective s545QuotientDerivedTwoLieEquiv
  rw [LieEquiv.apply_symm_apply, s545QuotientDerivedTwoLieEquiv_apply_mk]
  exact (RestrictScalars.addEquiv ℝ ℂ _).injective (by ext <;> apply Complex.ext <;> simp)

end S545Quotient

end Papers.arxiv_2108_08159
