/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2112_07933.Decomposition

import TauCeti.Algebra.Lie.Sl2.ClebschGordan
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# The Resolution Product and Commutative Monoid of Characteristic Polynomials

This module formalizes Section 5 of `arXiv:2112.07933`: the quadratic
extension ring $\mathbb{C}[\sqrt{z_1^2 + z_2 z_3}, z_0, z_1, z_2, z_3]$, the carrier set
$\mathbf{CP}_{\mathfrak{sl}(2, \mathbb{C})}$ of characteristic polynomials of finite-dimensional
$\mathfrak{sl}(2, \mathbb{C})$-modules, the resolution product  together with its
eigenbasis factorization in the quadratic extension, the tensor-product formula
`resProd (charPoly ℂ V) (charPoly ℂ W) = charPoly ℂ (V ⊗[ℂ] W)`, the
resulting `CommMonoid` structure on `charPolySet`, and the Clebsch–Gordan product formula
.

## Main declarations

- **Quadratic extension ring $\mathbb{C}[\sqrt{z_1^2 + z_2 z_3}, z_0, z_1, z_2, z_3]$**:
  - `LieAlgebra.Sl2Charpoly.quadDisc`, `LieAlgebra.Sl2Charpoly.quadDisc_def`: the discriminant
    $z_1^2 + z_2 z_3$.
  - `LieAlgebra.Sl2Charpoly.SqrtQuadExt`, `LieAlgebra.Sl2Charpoly.toSqrtQuadExt`,
    `LieAlgebra.Sl2Charpoly.toSqrtQuadExt_def`, `LieAlgebra.Sl2Charpoly.toSqrtQuadExt_injective`,
    `LieAlgebra.Sl2Charpoly.sqrtQuad`, `LieAlgebra.Sl2Charpoly.sqrtQuad_def`,
    `LieAlgebra.Sl2Charpoly.sqrtQuad_sq`, `LieAlgebra.Sl2Charpoly.evalSqrtQuadExt`: the adjoined
    square root extension `MvPolynomial (Fin 4) ℂ[√(z₁² + z₂ z₃)]` and evaluation homomorphisms.
- **Characteristic polynomial carrier $\mathbf{CP}_{\mathfrak{sl}(2, \mathbb{C})}$**:
  - `LieAlgebra.Sl2Charpoly.charPolySet`, `LieAlgebra.Sl2Charpoly.mem_charPolySet_iff`,
    `LieAlgebra.Sl2Charpoly.mem_charPolySet_iff_exists_seq`,
    `LieAlgebra.Sl2Charpoly.charPoly_mem_charPolySet`,
    `LieAlgebra.Sl2Charpoly.charPolyRep_mem_charPolySet`,
    `LieAlgebra.Sl2Charpoly.sl2IrredPoly_mem_charPolySet`,
    `LieAlgebra.Sl2Charpoly.one_mem_charPolySet`,
    `LieAlgebra.Sl2Charpoly.mul_mem_charPolySet`,
    `LieAlgebra.Sl2Charpoly.finset_prod_mem_charPolySet`.
- **Resolution product**:
  - `LieAlgebra.Sl2Charpoly.polyWeightSupport`, `LieAlgebra.Sl2Charpoly.polyWeightSupport_def`,
    `LieAlgebra.Sl2Charpoly.mem_polyWeightSupport_of_pos`.
  - `LieAlgebra.Sl2Charpoly.tensorWeightMult`, `LieAlgebra.Sl2Charpoly.tensorWeightMult_def`,
    `LieAlgebra.Sl2Charpoly.resProd`, `LieAlgebra.Sl2Charpoly.resProd_def`,
    `LieAlgebra.Sl2Charpoly.resProdSqrt`, `LieAlgebra.Sl2Charpoly.resProdSqrt_def`.
  - `LieAlgebra.Sl2Charpoly.toSqrtQuadExt_charPolyRep_eq_prod_eigenbasis`,
    `LieAlgebra.Sl2Charpoly.resProdSqrt_charPolyRep_eq_prod_eigenbasis`,
    `LieAlgebra.Sl2Charpoly.toSqrtQuadExt_resProd_charPolyRep_eq_prod_eigenbasis`: eigenbasis
    factorizations in `SqrtQuadExt`.
- **Tensor products and commutative monoid structure**:
  - `LieAlgebra.Sl2Charpoly.tensorRep`, `LieAlgebra.Sl2Charpoly.tensorRep_def`,
    `LieAlgebra.Sl2Charpoly.tensorRep_apply_tmul`, `LieAlgebra.Sl2Charpoly.tensorRep_toEnd`.
  - `LieAlgebra.Sl2Charpoly.cartanMult_tensorProduct`,
    `LieAlgebra.Sl2Charpoly.cartanMultRep_tensor`,
    `LieAlgebra.Sl2Charpoly.resProd_charPoly`, `LieAlgebra.Sl2Charpoly.resProd_charPolyRep`,
    `LieAlgebra.Sl2Charpoly.resProd_mem_charPolySet`.
  - `LieAlgebra.Sl2Charpoly.instCommMonoidCharPolySet`,
    `LieAlgebra.Sl2Charpoly.coe_one_charPolySet`, `LieAlgebra.Sl2Charpoly.coe_mul_charPolySet`.
- **Clebsch–Gordan product corollary and benchmark**:
  - `LieAlgebra.Sl2Charpoly.resProd_sl2IrredPoly`,
    `LieAlgebra.Sl2Charpoly.resProd_sl2IrredPoly_of_le`,
    `LieAlgebra.Sl2Charpoly.sl2IrredPoly_mul_of_le`.
  - `LieAlgebra.Sl2Charpoly.resProd_benchmark`: non-vacuity verification on
    $\mathrm{Sl2Std}_2 \otimes \mathrm{Sl2Std}_1$.

## Source correspondence

`main.tex`, Section 5 (lines 594–659):
- `\mathbf{CP}_{\mathfrak{sl}(2, \mathbb{C})}` (lines 595–596): `charPolySet`,
  `mem_charPolySet_iff_exists_seq`.
- Definition  (lines 597–611): `SqrtQuadExt`, `resProd`, `resProdSqrt`,
  `toSqrtQuadExt_charPolyRep_eq_prod_eigenbasis`, `resProdSqrt_charPolyRep_eq_prod_eigenbasis`.
- Proposition  (lines 612–635): `cartanMult_tensorProduct`, `resProd_charPoly`,
  `resProd_charPolyRep`, `resProd_mem_charPolySet`.
- Commutative monoid structure (lines 636–648): `CommMonoid charPolySet`.
- Corollary  (lines 649–655): `resProd_sl2IrredPoly`,
  `resProd_sl2IrredPoly_of_le`, `sl2IrredPoly_mul_of_le`.

## Formalization Notes

None in Section 5 (lines 594–659).
-/

public section

namespace LieAlgebra.Sl2Charpoly

open LieAlgebra LieModule Module
open scoped TensorProduct

universe v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Quadratic Extension Ring $\mathbb{C}[\sqrt{z_1^2 + z_2 z_3}, z_0, z_1, z_2, z_3]$ -/

section QuadraticExtension

/-- The quadratic discriminant $z_1^2 + z_2 z_3$ in $\mathbb{C}[z_0, z_1, z_2, z_3]$. -/
noncomputable def quadDisc : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3

/-- Definitional unfolding of `quadDisc`. -/
theorem quadDisc_def :
    quadDisc = MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3 :=
  (rfl)

/-- The quadratic extension ring $\mathbb{C}[\sqrt{z_1^2 + z_2 z_3}, z_0, z_1, z_2, z_3]$,
constructed by adjoining a root of $T^2 - (z_1^2 + z_2 z_3)$ to `MvPolynomial (Fin 4) ℂ`. -/
@[expose] noncomputable def SqrtQuadExt : Type :=
  AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C quadDisc)

noncomputable instance : CommRing SqrtQuadExt :=
  inferInstanceAs <| CommRing (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C quadDisc))

noncomputable instance : Algebra ℂ SqrtQuadExt :=
  inferInstanceAs <| Algebra ℂ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C quadDisc))

noncomputable instance : Algebra (MvPolynomial (Fin 4) ℂ) SqrtQuadExt :=
  inferInstanceAs <| Algebra _ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C quadDisc))

noncomputable instance : IsScalarTower ℂ (MvPolynomial (Fin 4) ℂ) SqrtQuadExt :=
  inferInstanceAs <| IsScalarTower _ _ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C quadDisc))

/-- Canonical ring embedding `MvPolynomial (Fin 4) ℂ →+* SqrtQuadExt`. -/
noncomputable def toSqrtQuadExt : MvPolynomial (Fin 4) ℂ →+* SqrtQuadExt :=
  AdjoinRoot.of _

/-- Definitional unfolding of `toSqrtQuadExt`. -/
theorem toSqrtQuadExt_def :
    toSqrtQuadExt = AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C quadDisc) :=
  (rfl)

/-- The canonical embedding `toSqrtQuadExt` from `MvPolynomial (Fin 4) ℂ` into `SqrtQuadExt` is
injective. -/
theorem toSqrtQuadExt_injective : Function.Injective toSqrtQuadExt := by
  rw [toSqrtQuadExt_def]
  refine AdjoinRoot.of.injective_of_monic_of_degree_pos
    (Polynomial.monic_X_pow_sub_C quadDisc (by decide : 2 ≠ 0)) ?_
  rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2) quadDisc]
  exact Nat.cast_pos.mpr (by decide)

private lemma algebraMap_complex_eq_toSqrtQuadExt (c : ℂ) :
    algebraMap ℂ SqrtQuadExt c = toSqrtQuadExt (MvPolynomial.C c) :=
  rfl

/-- The adjoined square root $\sqrt{z_1^2 + z_2 z_3}$ in `SqrtQuadExt`. -/
noncomputable def sqrtQuad : SqrtQuadExt :=
  AdjoinRoot.root _

/-- Definitional unfolding of `sqrtQuad`. -/
theorem sqrtQuad_def :
    sqrtQuad = AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C quadDisc) :=
  (rfl)

/-- The defining quadratic relation `sqrtQuad ^ 2 = toSqrtQuadExt quadDisc`. -/
@[simp]
theorem sqrtQuad_sq : sqrtQuad ^ 2 = toSqrtQuadExt quadDisc := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C quadDisc)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  exact sub_eq_zero.mp h

/-- Evaluation homomorphism `SqrtQuadExt →+* ℂ` specializing the polynomial variables to `z` and
`sqrtQuad` to `s`, given `s ^ 2 = z 1 ^ 2 + z 2 * z 3`. -/
noncomputable def evalSqrtQuadExt {s : ℂ} {z : Fin 4 → ℂ}
    (hs : s ^ 2 = z 1 ^ 2 + z 2 * z 3) : SqrtQuadExt →+* ℂ :=
  AdjoinRoot.lift (MvPolynomial.eval z) s <| by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, quadDisc_def, map_add,
      map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X]
    exact sub_eq_zero.mpr hs

/-- Evaluation of `toSqrtQuadExt f` under `evalSqrtQuadExt` agrees with `MvPolynomial.eval z f`. -/
@[simp]
theorem evalSqrtQuadExt_toSqrtQuadExt {s : ℂ} {z : Fin 4 → ℂ}
    (hs : s ^ 2 = z 1 ^ 2 + z 2 * z 3) (f : MvPolynomial (Fin 4) ℂ) :
    evalSqrtQuadExt hs (toSqrtQuadExt f) = MvPolynomial.eval z f :=
  AdjoinRoot.lift_of _

/-- Evaluation of `sqrtQuad` under `evalSqrtQuadExt` yields `s`. -/
@[simp]
theorem evalSqrtQuadExt_sqrtQuad {s : ℂ} {z : Fin 4 → ℂ}
    (hs : s ^ 2 = z 1 ^ 2 + z 2 * z 3) :
    evalSqrtQuadExt hs sqrtQuad = s :=
  AdjoinRoot.lift_root _

end QuadraticExtension

/-! ### Carrier Set $\mathbf{CP}_{\mathfrak{sl}(2, \mathbb{C})}$ -/

section CharPolySet

/-- The set $\mathbf{CP}_{\mathfrak{sl}(2, \mathbb{C})}$ of four-variable characteristic
polynomials of finite-dimensional $\mathfrak{sl}(2, \mathbb{C})$-modules. -/
def charPolySet : Set (MvPolynomial (Fin 4) ℂ) :=
  {f | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (_ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V)
    (_ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V),
    charPoly ℂ V = f}

/-- Membership characterization of `charPolySet`. -/
theorem mem_charPolySet_iff (f : MvPolynomial (Fin 4) ℂ) :
    f ∈ charPolySet ↔
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (_ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V)
        (_ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V),
        charPoly ℂ V = f :=
  Iff.rfl

/-- Sequence characterization of `charPolySet` via non-increasing even/odd-stride sequences. -/
theorem mem_charPolySet_iff_exists_seq (f : MvPolynomial (Fin 4) ℂ) :
    f ∈ charPolySet ↔
      ∃ (N : ℕ) (d : ℕ → ℕ), (∀ n : ℕ, d (n + 2) ≤ d n) ∧
        f = MvPolynomial.X 0 ^ d 0 * ∏ n ∈ Finset.Icc 1 N,
          (MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((n : ℂ) ^ 2) * quadDisc) ^ d n := by
  rw [mem_charPolySet_iff]
  simpa only [quadDisc_def] using mem_range_charPoly_iff f

/-- The characteristic polynomial of any finite-dimensional $\mathfrak{sl}(2, \mathbb{C})$-module
in any universe lies in `charPolySet`. -/
theorem charPoly_mem_charPolySet {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] :
    charPoly ℂ V ∈ charPolySet := by
  rw [mem_charPolySet_iff_exists_seq]
  obtain ⟨N, hN⟩ := exists_nat_lt_forall_cartanMult_eq_zero (K := ℂ) (V := V)
  refine ⟨N, fun n ↦ cartanMult ℂ V (n : ℤ), fun n ↦ cartanMult_add_two_le V n, ?_⟩
  simpa only [quadDisc_def, Int.ofNat_zero] using
    charPoly_eq_prod_Icc (V := V) fun n hn ↦ hN n (by exact_mod_cast hn)

/-- The characteristic polynomial of any explicit finite-dimensional representation in any universe
lies in `charPolySet`. -/
theorem charPolyRep_mem_charPolySet {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) :
    charPolyRep φ ∈ charPolySet := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  rw [← charPoly_compLieHom φ]
  exact charPoly_mem_charPolySet

/-- Every irreducible characteristic polynomial `sl2IrredPoly m` lies in `charPolySet`. -/
theorem sl2IrredPoly_mem_charPolySet (m : ℕ) : sl2IrredPoly m ∈ charPolySet := by
  rw [← charPoly_sl2Std]
  exact charPoly_mem_charPolySet

/-- `charPolySet` is closed under ordinary polynomial multiplication, corresponding to direct sums
of representations. -/
theorem mul_mem_charPolySet {f g : MvPolynomial (Fin 4) ℂ}
    (hf : f ∈ charPolySet) (hg : g ∈ charPolySet) : f * g ∈ charPolySet := by
  obtain ⟨V, _, _, _, _, _, rfl⟩ := hf
  obtain ⟨W, _, _, _, _, _, rfl⟩ := hg
  refine ⟨V × W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact charPoly_prod

/-- The multiplicative unit `1` lies in `charPolySet` (realized by the zero module). -/
theorem one_mem_charPolySet : (1 : MvPolynomial (Fin 4) ℂ) ∈ charPolySet := by
  rw [mem_charPolySet_iff_exists_seq]
  refine ⟨0, fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩
  simp

/-- Finite products of elements of `charPolySet` remain in `charPolySet`. -/
theorem finset_prod_mem_charPolySet {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (Fin 4) ℂ) (hF : ∀ i ∈ s, F i ∈ charPolySet) :
    (∏ i ∈ s, F i) ∈ charPolySet := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using one_mem_charPolySet
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_charPolySet (hF a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

end CharPolySet

/-! ### Resolution Product -/

section ResolutionProduct

/-- Finite set of integer weights at which the specialization `f(X, 1, 0, 0)` has a root. -/
noncomputable def polyWeightSupport (f : MvPolynomial (Fin 4) ℂ) : Finset ℤ :=
  let _ := Classical.decEq ℂ
  (MvPolynomial.aeval ![Polynomial.X, 1, 0, 0] f).roots.toFinset.preimage (Int.cast : ℤ → ℂ)
    (Int.cast_injective (α := ℂ)).injOn

/-- Definitional unfolding of `polyWeightSupport`. -/
theorem polyWeightSupport_def (f : MvPolynomial (Fin 4) ℂ) :
    polyWeightSupport f =
      let _ := Classical.decEq ℂ
      (MvPolynomial.aeval ![Polynomial.X, 1, 0, 0] f).roots.toFinset.preimage (Int.cast : ℤ → ℂ)
        (Int.cast_injective (α := ℂ)).injOn :=
  (rfl)

/-- Any integer `i` with `0 < polyCartanMult f i` belongs to `polyWeightSupport f`. -/
theorem mem_polyWeightSupport_of_pos {f : MvPolynomial (Fin 4) ℂ} {i : ℤ}
    (hi : 0 < polyCartanMult f i) : i ∈ polyWeightSupport f := by
  classical
  rw [polyWeightSupport_def, Finset.mem_preimage, Multiset.mem_toFinset]
  rw [polyCartanMult_def] at hi
  exact Multiset.count_pos.mp (by rwa [Polynomial.count_roots])

private lemma mem_polyWeightSupport_iff {f : MvPolynomial (Fin 4) ℂ} {i : ℤ} :
    i ∈ polyWeightSupport f ↔ 0 < polyCartanMult f i := by
  refine ⟨fun hi ↦ ?_, mem_polyWeightSupport_of_pos⟩
  classical
  rw [polyWeightSupport_def, Finset.mem_preimage, Multiset.mem_toFinset] at hi
  rw [polyCartanMult_def, ← Polynomial.count_roots]
  exact Multiset.count_pos.mpr hi

/-- Tensor-product Cartan multiplicity convolution
$\sum_{i} d_{i, f} \cdot d_{k - i, g}$ computed deterministically from polynomials `f` and `g`. -/
noncomputable def tensorWeightMult (f g : MvPolynomial (Fin 4) ℂ) (k : ℤ) : ℕ :=
  ∑ i ∈ polyWeightSupport f, polyCartanMult f i * polyCartanMult g (k - i)

/-- Definitional unfolding of `tensorWeightMult`. -/
theorem tensorWeightMult_def (f g : MvPolynomial (Fin 4) ℂ) (k : ℤ) :
    tensorWeightMult f g k =
      ∑ i ∈ polyWeightSupport f, polyCartanMult f i * polyCartanMult g (k - i) :=
  (rfl)

/-- **The resolution product** of two four-variable characteristic polynomials:
$f * g = z_0^{c_0} \prod_{k=1}^{B} (z_0^2 - k^2 (z_1^2 + z_2 z_3))^{c_k}$ where
$c_k = \text{tensorWeightMult } f\ g\ k$. -/
noncomputable def resProd (f g : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 ^ tensorWeightMult f g 0 *
    ∏ k ∈ Finset.Icc 1 ((polyWeightSupport f).sup Int.natAbs +
      (polyWeightSupport g).sup Int.natAbs),
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((k : ℂ) ^ 2) * quadDisc) ^
        tensorWeightMult f g k

/-- Definitional unfolding of `resProd`. -/
theorem resProd_def (f g : MvPolynomial (Fin 4) ℂ) :
    resProd f g =
      MvPolynomial.X 0 ^ tensorWeightMult f g 0 *
        ∏ k ∈ Finset.Icc 1 ((polyWeightSupport f).sup Int.natAbs +
          (polyWeightSupport g).sup Int.natAbs),
          (MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((k : ℂ) ^ 2) * quadDisc) ^
            tensorWeightMult f g k :=
  (rfl)

/-- The image of `resProd f g` inside the quadratic extension ring `SqrtQuadExt`. -/
noncomputable def resProdSqrt (f g : MvPolynomial (Fin 4) ℂ) : SqrtQuadExt :=
  toSqrtQuadExt (resProd f g)

/-- Definitional unfolding of `resProdSqrt`. -/
theorem resProdSqrt_def (f g : MvPolynomial (Fin 4) ℂ) :
    resProdSqrt f g = toSqrtQuadExt (resProd f g) :=
  (rfl)

private lemma exists_int_weights_of_eigenbasis {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {n : ℕ} (b : Basis (Fin n) ℂ V) (α : Fin n → ℂ)
    (hV : ∀ i, φ (TauCeti.slFinTwoBasis ℂ 2) (b i) = α i • b i) :
    ∃ a : Fin n → ℤ, (∀ i, α i = (a i : ℂ)) ∧
      ∀ i, φ (TauCeti.slFinTwoBasis ℂ 2) (b i) = (a i : ℂ) • b i := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  have hint : ∀ i : Fin n, ∃ z : ℤ, α i = (z : ℂ) := fun i ↦ by
    refine TauCeti.exists_int_of_hasEigenvalue_slFinTwo (K := ℂ) (M := V)
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, b.ne_zero i⟩)
    exact Module.End.mem_eigenspace_iff.mpr (hV i)
  choose a ha using hint
  exact ⟨a, ha, fun i ↦ by rw [← ha i]; exact hV i⟩

private lemma cartanMultRep_eq_card_eigenbasis {V : Type v} [AddCommGroup V] [Module ℂ V]
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {n : ℕ} (b : Basis (Fin n) ℂ V) (a : Fin n → ℤ)
    (ha : ∀ i, φ (TauCeti.slFinTwoBasis ℂ 2) (b i) = (a i : ℂ) • b i) (z : ℤ) :
    cartanMultRep φ z = (Finset.univ.filter fun i : Fin n ↦ a i = z).card := by
  classical
  rw [cartanMultRep_def, b.finrank_eigenspace_eq_card (fun i ↦ ha i) (z : ℂ),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext i; simp [Int.cast_inj]

private lemma mem_polyWeightSupport_charPolyRep_of_eigenbasis {V : Type v} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {n : ℕ} (b : Basis (Fin n) ℂ V) (a : Fin n → ℤ)
    (ha : ∀ i, φ (TauCeti.slFinTwoBasis ℂ 2) (b i) = (a i : ℂ) • b i) (i : Fin n) :
    a i ∈ polyWeightSupport (charPolyRep φ) := by
  classical
  rw [mem_polyWeightSupport_iff, polyCartanMult_charPolyRep,
    cartanMultRep_eq_card_eigenbasis φ b a ha, Finset.card_pos]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma prod_Icc_neg_nat_eq {R : Type*} [CommMonoid R] (N : ℕ) (F : ℤ → R) :
    ∏ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F z =
      F 0 * ∏ k ∈ Finset.Icc 1 N, (F (k : ℤ) * F (-(k : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ)
          (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : ((N + 1 : ℕ) : ℤ) ∉
        insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : (-((N + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert h1, Finset.prod_insert h2, ih,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1)]
    ac_rfl

private lemma toSqrtQuadExt_prod_Icc_eq (f : MvPolynomial (Fin 4) ℂ) (N : ℕ) (d : ℤ → ℕ)
    (hsym : ∀ z : ℤ, d (-z) = d z)
    (hf : f = MvPolynomial.X 0 ^ d 0 * ∏ k ∈ Finset.Icc 1 N,
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((k : ℂ) ^ 2) * quadDisc) ^ d k) :
    toSqrtQuadExt f =
      ∏ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (toSqrtQuadExt (MvPolynomial.X 0) +
          algebraMap ℂ SqrtQuadExt (z : ℂ) * sqrtQuad) ^ d z := by
  rw [hf, map_mul, map_pow, map_prod]
  have hzero : toSqrtQuadExt (MvPolynomial.X 0) =
      toSqrtQuadExt (MvPolynomial.X 0) +
        algebraMap ℂ SqrtQuadExt ((0 : ℤ) : ℂ) * sqrtQuad := by
    simp
  have hfac : ∀ k ∈ Finset.Icc 1 N,
      toSqrtQuadExt ((MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((k : ℂ) ^ 2) * quadDisc) ^ d k) =
        (toSqrtQuadExt (MvPolynomial.X 0) +
            algebraMap ℂ SqrtQuadExt ((k : ℤ) : ℂ) * sqrtQuad) ^ d k *
          (toSqrtQuadExt (MvPolynomial.X 0) +
            algebraMap ℂ SqrtQuadExt ((-(k : ℤ) : ℤ) : ℂ) * sqrtQuad) ^ d (-(k : ℤ)) := by
    intro k _
    rw [map_pow, map_sub, map_pow, map_mul, hsym (k : ℤ), ← mul_pow]
    congr 1
    rw [← sqrtQuad_sq, ← algebraMap_complex_eq_toSqrtQuadExt]
    simp only [Int.cast_natCast, Int.cast_neg, map_neg, map_pow]
    ring
  rw [Finset.prod_congr rfl hfac, prod_Icc_neg_nat_eq]
  congr 1
  rw [← hzero]

private lemma tensorWeightMult_neg {f g : MvPolynomial (Fin 4) ℂ}
    (hf : ∀ z : ℤ, polyCartanMult f (-z) = polyCartanMult f z)
    (hg : ∀ z : ℤ, polyCartanMult g (-z) = polyCartanMult g z) (k : ℤ) :
    tensorWeightMult f g (-k) = tensorWeightMult f g k := by
  rw [tensorWeightMult_def, tensorWeightMult_def]
  refine Finset.sum_bij (fun i _ ↦ -i) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ ?_
  · intro i hi; rw [mem_polyWeightSupport_iff] at hi ⊢; rwa [hf i]
  · intro j hj; refine ⟨-j, ?_, neg_neg j⟩; rw [mem_polyWeightSupport_iff] at hj ⊢; rwa [hf j]
  · intro i _; rw [hf i, show k - -i = -(-k - i) by ring, hg (-k - i)]

private lemma tensorWeightMult_eq_zero_of_lt (f g : MvPolynomial (Fin 4) ℂ) {k : ℕ}
    (hk : (polyWeightSupport f).sup Int.natAbs + (polyWeightSupport g).sup Int.natAbs < k) :
    tensorWeightMult f g (k : ℤ) = 0 := by
  rw [tensorWeightMult_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  by_cases hgz : polyCartanMult g ((k : ℤ) - i) = 0
  · rw [hgz, mul_zero]
  · exfalso
    have hgi : (k : ℤ) - i ∈ polyWeightSupport g :=
      mem_polyWeightSupport_of_pos (Nat.pos_of_ne_zero hgz)
    have hle1 : i.natAbs ≤ (polyWeightSupport f).sup Int.natAbs := Finset.le_sup hi
    have hle2 : ((k : ℤ) - i).natAbs ≤ (polyWeightSupport g).sup Int.natAbs := Finset.le_sup hgi
    have htri : ((k : ℤ)).natAbs ≤ i.natAbs + ((k : ℤ) - i).natAbs := by
      simpa only [add_sub_cancel] using Int.natAbs_add_le i ((k : ℤ) - i)
    have hkn : ((k : ℤ)).natAbs = k := Int.natAbs_natCast k
    omega

private lemma tensorWeightMult_charPolyRep_eq_card {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {n : ℕ} (bV : Basis (Fin n) ℂ V) (a : Fin n → ℤ)
    (ha : ∀ i, φ (TauCeti.slFinTwoBasis ℂ 2) (bV i) = (a i : ℂ) • bV i)
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ψ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    {m : ℕ} (bW : Basis (Fin m) ℂ W) (b : Fin m → ℤ)
    (hb : ∀ j, ψ (TauCeti.slFinTwoBasis ℂ 2) (bW j) = (b j : ℂ) • bW j) (k : ℤ) :
    tensorWeightMult (charPolyRep φ) (charPolyRep ψ) k =
      (Finset.univ.filter fun p : Fin n × Fin m ↦ a p.1 + b p.2 = k).card := by
  classical
  have hsup : polyWeightSupport (charPolyRep φ) = Finset.image a Finset.univ := by
    ext z
    rw [mem_polyWeightSupport_iff, polyCartanMult_charPolyRep,
      cartanMultRep_eq_card_eigenbasis φ bV a ha, Finset.card_pos, Finset.mem_image]
    simp [Finset.Nonempty, eq_comm]
  rw [tensorWeightMult_def, hsup]
  have hterm : ∀ z ∈ Finset.image a Finset.univ,
      polyCartanMult (charPolyRep φ) z * polyCartanMult (charPolyRep ψ) (k - z) =
        ((Finset.univ.filter fun p : Fin n × Fin m ↦ a p.1 + b p.2 = k).filter
          fun p : Fin n × Fin m ↦ a p.1 = z).card := fun z _ ↦ by
    rw [polyCartanMult_charPolyRep, polyCartanMult_charPolyRep,
      cartanMultRep_eq_card_eigenbasis φ bV a ha,
      cartanMultRep_eq_card_eigenbasis ψ bW b hb, ← Finset.card_product]
    congr 1; ext ⟨i, j⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hi, hj⟩ ↦ ⟨by omega, hi⟩, fun ⟨hk, hi⟩ ↦ ⟨hi, by omega⟩⟩
  rw [Finset.sum_congr rfl hterm]
  exact (Finset.card_eq_sum_card_fiberwise fun p _ ↦
    Finset.mem_image_of_mem a (Finset.mem_univ p.1)).symm

/-- Eigenbasis factorization of `charPolyRep φ` inside the quadratic extension `SqrtQuadExt`:
$f_\varphi = \prod_{i} (z_0 + \alpha_i \sqrt{z_1^2 + z_2 z_3})$. -/
theorem toSqrtQuadExt_charPolyRep_eq_prod_eigenbasis
    {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {n : ℕ} (bV : Basis (Fin n) ℂ V) (α : Fin n → ℂ)
    (hV : ∀ i : Fin n, φ (TauCeti.slFinTwoBasis ℂ 2) (bV i) = α i • bV i) :
    toSqrtQuadExt (charPolyRep φ) =
      ∏ i : Fin n,
        (toSqrtQuadExt (MvPolynomial.X 0) + algebraMap ℂ SqrtQuadExt (α i) * sqrtQuad) := by
  obtain ⟨a, ha, ha'⟩ := exists_int_weights_of_eigenbasis φ bV α hV
  set N : ℕ := Finset.univ.sup fun i : Fin n ↦ (a i).natAbs
  have hN : ∀ k : ℕ, N < k → cartanMultRep φ k = 0 := fun k hk ↦ by
    rw [cartanMultRep_eq_card_eigenbasis φ bV a ha', Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro i _ hki
    have hle := Finset.le_sup (f := fun i : Fin n ↦ (a i).natAbs) (Finset.mem_univ i)
    omega
  rw [toSqrtQuadExt_prod_Icc_eq (charPolyRep φ) N (cartanMultRep φ) (cartanMultRep_neg φ)
    (by simpa only [quadDisc_def] using charPolyRep_eq_prod_Icc φ hN)]
  have hfib : ∀ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (toSqrtQuadExt (MvPolynomial.X 0) +
          algebraMap ℂ SqrtQuadExt (z : ℂ) * sqrtQuad) ^ cartanMultRep φ z =
        ∏ i ∈ Finset.univ with a i = z,
          (toSqrtQuadExt (MvPolynomial.X 0) +
            algebraMap ℂ SqrtQuadExt (z : ℂ) * sqrtQuad) := fun z _ ↦ by
    rw [cartanMultRep_eq_card_eigenbasis φ bV a ha', Finset.prod_const]
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), a i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    fun i _ ↦ Finset.mem_Icc.mpr <| by
      have hle := Finset.le_sup (f := fun i : Fin n ↦ (a i).natAbs) (Finset.mem_univ i)
      omega
  rw [Finset.prod_congr rfl hfib,
    Finset.prod_fiberwise_of_maps_to' hmaps
      (fun z ↦ toSqrtQuadExt (MvPolynomial.X 0) + algebraMap ℂ SqrtQuadExt (z : ℂ) * sqrtQuad)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [ha i]

/-- Eigenbasis factorization of `resProdSqrt (charPolyRep φ) (charPolyRep ψ)` inside
`SqrtQuadExt`:
$f_\varphi * f_\psi = \prod_{i, j} (z_0 + (\alpha_i + \beta_j) \sqrt{z_1^2 + z_2 z_3})$. -/
theorem resProdSqrt_charPolyRep_eq_prod_eigenbasis
    {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {n : ℕ} (bV : Basis (Fin n) ℂ V) (α : Fin n → ℂ)
    (hV : ∀ i : Fin n, φ (TauCeti.slFinTwoBasis ℂ 2) (bV i) = α i • bV i)
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ψ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    {m : ℕ} (bW : Basis (Fin m) ℂ W) (β : Fin m → ℂ)
    (hW : ∀ j : Fin m, ψ (TauCeti.slFinTwoBasis ℂ 2) (bW j) = β j • bW j) :
    resProdSqrt (charPolyRep φ) (charPolyRep ψ) =
      ∏ i : Fin n, ∏ j : Fin m,
        (toSqrtQuadExt (MvPolynomial.X 0) +
          algebraMap ℂ SqrtQuadExt (α i + β j) * sqrtQuad) := by
  obtain ⟨a, ha, ha'⟩ := exists_int_weights_of_eigenbasis φ bV α hV
  obtain ⟨b, hb, hb'⟩ := exists_int_weights_of_eigenbasis ψ bW β hW
  set N : ℕ :=
    (polyWeightSupport (charPolyRep φ)).sup Int.natAbs +
      (polyWeightSupport (charPolyRep ψ)).sup Int.natAbs
  have hsym : ∀ z : ℤ,
      tensorWeightMult (charPolyRep φ) (charPolyRep ψ) (-z) =
        tensorWeightMult (charPolyRep φ) (charPolyRep ψ) z :=
    tensorWeightMult_neg
      (fun z ↦ by simp only [polyCartanMult_charPolyRep, cartanMultRep_neg])
      (fun z ↦ by simp only [polyCartanMult_charPolyRep, cartanMultRep_neg])
  rw [resProdSqrt_def, toSqrtQuadExt_prod_Icc_eq (resProd (charPolyRep φ) (charPolyRep ψ)) N
    (tensorWeightMult (charPolyRep φ) (charPolyRep ψ)) hsym (resProd_def _ _)]
  have hfib : ∀ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (toSqrtQuadExt (MvPolynomial.X 0) +
          algebraMap ℂ SqrtQuadExt (z : ℂ) * sqrtQuad) ^
          tensorWeightMult (charPolyRep φ) (charPolyRep ψ) z =
        ∏ p ∈ (Finset.univ : Finset (Fin n × Fin m)) with a p.1 + b p.2 = z,
          (toSqrtQuadExt (MvPolynomial.X 0) +
            algebraMap ℂ SqrtQuadExt (z : ℂ) * sqrtQuad) := fun z _ ↦ by
    rw [tensorWeightMult_charPolyRep_eq_card φ bV a ha' ψ bW b hb' z, Finset.prod_const]
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin m)),
      a p.1 + b p.2 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun p _ ↦ Finset.mem_Icc.mpr <| by
    have hle1 := Finset.le_sup (f := Int.natAbs)
      (mem_polyWeightSupport_charPolyRep_of_eigenbasis φ bV a ha' p.1)
    have hle2 := Finset.le_sup (f := Int.natAbs)
      (mem_polyWeightSupport_charPolyRep_of_eigenbasis ψ bW b hb' p.2)
    have htri := Int.natAbs_add_le (a p.1) (b p.2)
    omega
  rw [Finset.prod_congr rfl hfib,
    Finset.prod_fiberwise_of_maps_to' hmaps
      (fun z ↦ toSqrtQuadExt (MvPolynomial.X 0) + algebraMap ℂ SqrtQuadExt (z : ℂ) * sqrtQuad),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Int.cast_add, ← ha i, ← hb j]

/-- Eigenbasis factorization of `toSqrtQuadExt (resProd (charPolyRep φ) (charPolyRep ψ))`. -/
theorem toSqrtQuadExt_resProd_charPolyRep_eq_prod_eigenbasis
    {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {n : ℕ} (bV : Basis (Fin n) ℂ V) (α : Fin n → ℂ)
    (hV : ∀ i : Fin n, φ (TauCeti.slFinTwoBasis ℂ 2) (bV i) = α i • bV i)
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ψ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    {m : ℕ} (bW : Basis (Fin m) ℂ W) (β : Fin m → ℂ)
    (hW : ∀ j : Fin m, ψ (TauCeti.slFinTwoBasis ℂ 2) (bW j) = β j • bW j) :
    toSqrtQuadExt (resProd (charPolyRep φ) (charPolyRep ψ)) =
      ∏ i : Fin n, ∏ j : Fin m,
        (toSqrtQuadExt (MvPolynomial.X 0) +
          algebraMap ℂ SqrtQuadExt (α i + β j) * sqrtQuad) := by
  rw [← resProdSqrt_def]
  exact resProdSqrt_charPolyRep_eq_prod_eigenbasis φ bV α hV ψ bW β hW

end ResolutionProduct

/-! ### Tensor Product Proposition -/

section TensorProduct

/-- Tensor product of two Lie algebra representations `φ` and `ψ`, acting via
`x ↦ φ(x) ⊗ id + id ⊗ ψ(x)` on `V ⊗[K] W`. -/
noncomputable def tensorRep {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
    {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]
    (φ : L →ₗ⁅K⁆ Module.End K V) (ψ : L →ₗ⁅K⁆ Module.End K W) :
    L →ₗ⁅K⁆ Module.End K (V ⊗[K] W) :=
  let _ : LieRingModule L V := LieRingModule.compLieHom V φ
  let _ : LieModule K L V := LieModule.compLieHom V φ
  let _ : LieRingModule L W := LieRingModule.compLieHom W ψ
  let _ : LieModule K L W := LieModule.compLieHom W ψ
  LieModule.toEnd K L (V ⊗[K] W)

/-- Definitional formula for `tensorRep`: `tensorRep φ ψ x = (φ x).rTensor W + (ψ x).lTensor V`. -/
theorem tensorRep_def {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
    {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]
    (φ : L →ₗ⁅K⁆ Module.End K V) (ψ : L →ₗ⁅K⁆ Module.End K W) (x : L) :
    tensorRep φ ψ x = (φ x).rTensor W + (ψ x).lTensor V := by
  refine TensorProduct.ext' fun v w ↦ ?_
  rfl

/-- Action of `tensorRep φ ψ` on pure tensors. -/
@[simp]
theorem tensorRep_apply_tmul {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
    {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]
    (φ : L →ₗ⁅K⁆ Module.End K V) (ψ : L →ₗ⁅K⁆ Module.End K W) (x : L) (v : V) (w : W) :
    tensorRep φ ψ x (v ⊗ₜ[K] w) = φ x v ⊗ₜ[K] w + v ⊗ₜ[K] ψ x w := by
  rw [tensorRep_def, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

/-- The tensor product of the `LieModule.toEnd` representations of `V` and `W` coincides with
`LieModule.toEnd` on `V ⊗[K] W`. -/
theorem tensorRep_toEnd {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
    {V : Type v} [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    {W : Type w} [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W] :
    tensorRep (LieModule.toEnd K L V) (LieModule.toEnd K L W) =
      LieModule.toEnd K L (V ⊗[K] W) := by
  refine LieHom.ext fun x ↦ TensorProduct.ext' fun v w ↦ ?_
  simp only [tensorRep_apply_tmul, LieModule.toEnd_apply_apply,
    TensorProduct.LieModule.lie_tmul_right]

private lemma exists_int_eigenbasis (V : Type v) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] :
    ∃ (n : ℕ) (b : Basis (Fin n) ℂ V) (a : Fin n → ℤ),
      ∀ i : Fin n,
        LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V (TauCeti.slFinTwoBasis ℂ 2) (b i) =
          (a i : ℂ) • b i := by
  classical
  let E : ℤ → Submodule ℂ V := fun z ↦
    (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V
      (TauCeti.slFinTwoBasis ℂ 2)).eigenspace (z : ℂ)
  have hint : DirectSum.IsInternal E :=
    TauCeti.isInternal_eigenspace_toEnd_intCast_slFinTwo (K := ℂ) (M := V)
  let B := hint.collectedBasis fun z : ℤ ↦ Module.Free.chooseBasis ℂ (E z)
  have hfin : Finite (Σ z : ℤ, Module.Free.ChooseBasisIndex ℂ (E z)) := B.linearIndependent.finite
  have _ : Fintype (Σ z : ℤ, Module.Free.ChooseBasisIndex ℂ (E z)) := Fintype.ofFinite _
  let e := Fintype.equivFin (Σ z : ℤ, Module.Free.ChooseBasisIndex ℂ (E z))
  refine ⟨Fintype.card (Σ z : ℤ, Module.Free.ChooseBasisIndex ℂ (E z)), B.reindex e,
    fun i ↦ (e.symm i).1, fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.End.mem_eigenspace_iff.mp (hint.collectedBasis_mem _ (e.symm i))

/-- The Cartan weight multiplicity of `V ⊗[ℂ] W` at weight `k` equals
`tensorWeightMult (charPoly ℂ V) (charPoly ℂ W) k`. -/
theorem cartanMult_tensorProduct {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W] (k : ℤ) :
    cartanMult ℂ (V ⊗[ℂ] W) k = tensorWeightMult (charPoly ℂ V) (charPoly ℂ W) k := by
  classical
  obtain ⟨n, bV, a, ha⟩ := exists_int_eigenbasis V
  obtain ⟨m, bW, b, hb⟩ := exists_int_eigenbasis W
  let bVW : Basis (Fin n × Fin m) ℂ (V ⊗[ℂ] W) := bV.tensorProduct bW
  have hVW : ∀ p : Fin n × Fin m,
      LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (V ⊗[ℂ] W)
          (TauCeti.slFinTwoBasis ℂ 2) (bVW p) =
        ((a p.1 + b p.2 : ℤ) : ℂ) • bVW p := by
    rintro ⟨i, j⟩
    have hi : ⁅TauCeti.slFinTwoBasis ℂ 2, bV i⁆ = (a i : ℂ) • bV i := ha i
    have hj : ⁅TauCeti.slFinTwoBasis ℂ 2, bW j⁆ = (b j : ℂ) • bW j := hb j
    simp only [bVW, Module.Basis.tensorProduct_apply, LieModule.toEnd_apply_apply,
      TensorProduct.LieModule.lie_tmul_right, hi, hj, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    rw [← TensorProduct.add_tmul, ← add_smul, Int.cast_add]
  have hdim :
      cartanMult ℂ (V ⊗[ℂ] W) k =
        (Finset.univ.filter fun p : Fin n × Fin m ↦ a p.1 + b p.2 = k).card := by
    rw [cartanMult_def, cartanMultRep_def,
      bVW.finrank_eigenspace_eq_card hVW (k : ℂ), Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_inj]
  rw [hdim, charPoly_def, charPoly_def]
  exact (tensorWeightMult_charPolyRep_eq_card _ bV a ha _ bW b hb k).symm

private lemma tensorRep_eq_toEnd_compLieHom {V : Type v} [AddCommGroup V] [Module ℂ V]
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    (ψ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) :
    let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
    let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
    let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W := LieRingModule.compLieHom W ψ
    let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W := LieModule.compLieHom W ψ
    tensorRep φ ψ = LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (V ⊗[ℂ] W) := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W := LieRingModule.compLieHom W ψ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W := LieModule.compLieHom W ψ
  refine LieHom.ext fun x ↦ TensorProduct.ext' fun v w ↦ ?_
  simp [LieRingModule.compLieHom_apply]

/-- The Cartan weight multiplicity of `tensorRep φ ψ` at weight `k` equals
`tensorWeightMult (charPolyRep φ) (charPolyRep ψ) k`. -/
theorem cartanMultRep_tensor {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ψ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) (k : ℤ) :
    cartanMultRep (tensorRep φ ψ) k = tensorWeightMult (charPolyRep φ) (charPolyRep ψ) k := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W := LieRingModule.compLieHom W ψ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W := LieModule.compLieHom W ψ
  rw [← charPoly_compLieHom φ, ← charPoly_compLieHom ψ,
    ← cartanMult_tensorProduct (V := V) (W := W), cartanMult_def,
    tensorRep_eq_toEnd_compLieHom φ ψ]

/-- **Tensor product proposition**: for any finite-dimensional
$\mathfrak{sl}(2, \mathbb{C})$-modules `V` and `W`,
`resProd (charPoly ℂ V) (charPoly ℂ W) = charPoly ℂ (V ⊗[ℂ] W)`. -/
theorem resProd_charPoly {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W] :
    resProd (charPoly ℂ V) (charPoly ℂ W) = charPoly ℂ (V ⊗[ℂ] W) := by
  set N : ℕ :=
    (polyWeightSupport (charPoly ℂ V)).sup Int.natAbs +
      (polyWeightSupport (charPoly ℂ W)).sup Int.natAbs
  have hN : ∀ k : ℕ, N < k → cartanMult ℂ (V ⊗[ℂ] W) k = 0 := fun k hk ↦ by
    rw [cartanMult_tensorProduct]
    exact tensorWeightMult_eq_zero_of_lt (charPoly ℂ V) (charPoly ℂ W) hk
  rw [charPoly_eq_prod_Icc hN, resProd_def]
  simp_rw [cartanMult_tensorProduct, quadDisc_def]
  rfl

/-- **Tensor product proposition** for explicit representations:
`resProd (charPolyRep φ) (charPolyRep ψ) = charPolyRep (tensorRep φ ψ)`. -/
theorem resProd_charPolyRep {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ψ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) :
    resProd (charPolyRep φ) (charPolyRep ψ) = charPolyRep (tensorRep φ ψ) := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W := LieRingModule.compLieHom W ψ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W := LieModule.compLieHom W ψ
  rw [← charPoly_compLieHom φ, ← charPoly_compLieHom ψ, resProd_charPoly, charPoly_def,
    tensorRep_eq_toEnd_compLieHom φ ψ]

/-- `charPolySet` is closed under the resolution product `resProd`. -/
theorem resProd_mem_charPolySet {f g : MvPolynomial (Fin 4) ℂ}
    (hf : f ∈ charPolySet) (hg : g ∈ charPolySet) :
    resProd f g ∈ charPolySet := by
  obtain ⟨V, _, _, _, _, _, rfl⟩ := hf
  obtain ⟨W, _, _, _, _, _, rfl⟩ := hg
  rw [resProd_charPoly]
  exact charPoly_mem_charPolySet

end TensorProduct

/-! ### Commutative Monoid Structure on $\mathbf{CP}_{\mathfrak{sl}(2, \mathbb{C})}$ -/

section CommMonoid

private noncomputable def tensorCommLieEquiv (V W : Type*)
    [AddCommGroup V] [Module ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W] :
    V ⊗[ℂ] W ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ W ⊗[ℂ] V :=
  { TensorProduct.comm ℂ V W with
    map_lie' := fun {x t} ↦ by
      change TensorProduct.comm ℂ V W ⁅x, t⁆ = ⁅x, TensorProduct.comm ℂ V W t⁆
      induction t using TensorProduct.inductionOn with
      | tmul v w =>
        simp only [TensorProduct.LieModule.lie_tmul_right, map_add,
          TensorProduct.comm_tmul, add_comm]
      | add t₁ t₂ h₁ h₂ =>
        simp only [lie_add, map_add, h₁, h₂] }

private noncomputable def tensorAssocLieEquiv (U V W : Type*)
    [AddCommGroup U] [Module ℂ U] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) U]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) U]
    [AddCommGroup V] [Module ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W] :
    (U ⊗[ℂ] V) ⊗[ℂ] W ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ U ⊗[ℂ] (V ⊗[ℂ] W) :=
  { TensorProduct.assoc ℂ U V W with
    map_lie' := fun {x t} ↦ by
      change TensorProduct.assoc ℂ U V W ⁅x, t⁆ = ⁅x, TensorProduct.assoc ℂ U V W t⁆
      induction t using TensorProduct.inductionOn with
      | tmul uv w =>
        induction uv using TensorProduct.inductionOn with
        | tmul u v =>
          simp only [TensorProduct.LieModule.lie_tmul_right, TensorProduct.add_tmul,
            TensorProduct.tmul_add, map_add, TensorProduct.assoc_tmul, add_assoc]
        | add uv₁ uv₂ h₁ h₂ =>
          simp only [TensorProduct.add_tmul, lie_add, map_add] at h₁ h₂ ⊢
          rw [h₁, h₂]
      | add t₁ t₂ h₁ h₂ =>
        simp only [lie_add, map_add, h₁, h₂] }

private lemma sl2StdZero_lie_eq_zero (x : SpecialLinear.sl (Fin 2) ℂ) (w : TauCeti.Sl2Std ℂ 0) :
    ⁅x, w⁆ = 0 := by
  have htoEnd :
      (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 0)).toLinearMap = 0 := by
    refine (TauCeti.slFinTwoBasis ℂ).ext fun i ↦ ?_
    fin_cases i <;> ext v <;>
      rw [LinearMap.zero_apply, LinearMap.zero_apply, LieHom.coe_toLinearMap,
        LieModule.toEnd_apply_apply]
    · change ⁅TauCeti.slFinTwoBasis ℂ 0, v⁆ = 0
      rw [TauCeti.Sl2Std.lie_slFinTwoBasis_zero, TauCeti.Sl2Std.raise_zero, LinearMap.zero_apply]
    · change ⁅TauCeti.slFinTwoBasis ℂ 1, v⁆ = 0
      rw [TauCeti.Sl2Std.lie_slFinTwoBasis_one, TauCeti.Sl2Std.lower_zero, LinearMap.zero_apply]
    · change ⁅TauCeti.slFinTwoBasis ℂ 2, v⁆ = 0
      rw [TauCeti.Sl2Std.lie_slFinTwoBasis_two]
      funext j; fin_cases j; simp [TauCeti.Sl2Std.diag_apply]
  have hx := LinearMap.congr_fun htoEnd x
  rw [LieHom.coe_toLinearMap, LinearMap.zero_apply] at hx
  rw [← LieModule.toEnd_apply_apply (R := ℂ), hx, LinearMap.zero_apply]

private noncomputable def tensorRightUnitLieEquiv (V : Type*)
    [AddCommGroup V] [Module ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] :
    V ⊗[ℂ] TauCeti.Sl2Std ℂ 0 ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ V :=
  let e0 : TauCeti.Sl2Std ℂ 0 ≃ₗ[ℂ] ℂ :=
    (TauCeti.Sl2Std.basis ℂ 0).equivFun.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
  let e : V ⊗[ℂ] TauCeti.Sl2Std ℂ 0 ≃ₗ[ℂ] V :=
    (LinearEquiv.lTensor V e0).trans (TensorProduct.rid ℂ V)
  { e with
    map_lie' := fun {x t} ↦ by
      change e ⁅x, t⁆ = ⁅x, e t⁆
      induction t using TensorProduct.inductionOn with
      | tmul v w =>
        rw [TensorProduct.LieModule.lie_tmul_right, sl2StdZero_lie_eq_zero, TensorProduct.tmul_zero,
          add_zero]
        change (LinearEquiv.lTensor V e0 ≪≫ₗ TensorProduct.rid ℂ V) (⁅x, v⁆ ⊗ₜ[ℂ] w) =
          ⁅x, (LinearEquiv.lTensor V e0 ≪≫ₗ TensorProduct.rid ℂ V) (v ⊗ₜ[ℂ] w)⁆
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
          LinearEquiv.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, lie_smul]
      | add t₁ t₂ h₁ h₂ => simp only [lie_add, map_add, h₁, h₂] }

/-- **Commutative monoid structure** on $\mathbf{CP}_{\mathfrak{sl}(2, \mathbb{C})}$ with
multiplication given by the resolution product `resProd` and identity element $z_0$. -/
noncomputable instance instCommMonoidCharPolySet : CommMonoid charPolySet where
  one := ⟨MvPolynomial.X 0, by rw [← charPoly_sl2Std_zero (K := ℂ)]; exact charPoly_mem_charPolySet⟩
  mul a b := ⟨resProd a.1 b.1, resProd_mem_charPolySet a.2 b.2⟩
  mul_assoc a b c := by
    apply Subtype.ext
    obtain ⟨U, _, _, _, _, _, hU⟩ := a.2
    obtain ⟨V, _, _, _, _, _, hV⟩ := b.2
    obtain ⟨W, _, _, _, _, _, hW⟩ := c.2
    change resProd (resProd a.1 b.1) c.1 = resProd a.1 (resProd b.1 c.1)
    rw [← hU, ← hV, ← hW, resProd_charPoly, resProd_charPoly, resProd_charPoly, resProd_charPoly]
    exact charPoly_congr (tensorAssocLieEquiv U V W)
  one_mul a := by
    apply Subtype.ext
    obtain ⟨V, _, _, _, _, _, hV⟩ := a.2
    change resProd (MvPolynomial.X 0) a.1 = a.1
    rw [← hV, ← charPoly_sl2Std_zero (K := ℂ), resProd_charPoly]
    exact charPoly_congr ((tensorCommLieEquiv (TauCeti.Sl2Std ℂ 0) V).trans
      (tensorRightUnitLieEquiv V))
  mul_one a := by
    apply Subtype.ext
    obtain ⟨V, _, _, _, _, _, hV⟩ := a.2
    change resProd a.1 (MvPolynomial.X 0) = a.1
    rw [← hV, ← charPoly_sl2Std_zero (K := ℂ), resProd_charPoly]
    exact charPoly_congr (tensorRightUnitLieEquiv V)
  mul_comm a b := by
    apply Subtype.ext
    obtain ⟨V, _, _, _, _, _, hV⟩ := a.2
    obtain ⟨W, _, _, _, _, _, hW⟩ := b.2
    change resProd a.1 b.1 = resProd b.1 a.1
    rw [← hV, ← hW, resProd_charPoly, resProd_charPoly]
    exact charPoly_congr (tensorCommLieEquiv V W)

/-- Coercion of the identity element of `charPolySet` to `MvPolynomial (Fin 4) ℂ`. -/
@[simp]
theorem coe_one_charPolySet :
    ((1 : charPolySet) : MvPolynomial (Fin 4) ℂ) = MvPolynomial.X 0 :=
  (rfl)

/-- Coercion of multiplication in `charPolySet` to `resProd`. -/
@[simp]
theorem coe_mul_charPolySet (a b : charPolySet) :
    ((a * b : charPolySet) : MvPolynomial (Fin 4) ℂ) = resProd a.1 b.1 :=
  (rfl)

end CommMonoid

/-! ### Clebsch–Gordan Product Corollary -/

section ClebschGordan

/-- **Clebsch–Gordan product formula**: for all `m n : ℕ`,
`resProd (sl2IrredPoly m) (sl2IrredPoly n)` equals
`∏ k ∈ Finset.Icc 0 (min m n), sl2IrredPoly (m + n - 2 * k)`. -/
theorem resProd_sl2IrredPoly (m n : ℕ) :
    resProd (sl2IrredPoly m) (sl2IrredPoly n) =
      ∏ k ∈ Finset.Icc 0 (min m n), sl2IrredPoly (m + n - 2 * k) := by
  rw [← charPoly_sl2Std m, ← charPoly_sl2Std n, resProd_charPoly,
    charPoly_eq_prod_of_isInternal
      (TauCeti.Sl2Std.isInternal_cgSummand (K := ℂ) (m := m) (n := n))]
  have hsummand : ∀ k : Fin (min m n + 1),
      charPoly ℂ (TauCeti.Sl2Std.cgSummand ℂ m n k) = sl2IrredPoly (m + n - 2 * (k : ℕ)) := by
    intro k
    obtain ⟨e⟩ := TauCeti.Sl2Std.nonempty_lieModuleEquiv_cgSummand (K := ℂ) (m := m) (n := n) k
    rw [charPoly_congr e, charPoly_sl2Std]
  simp_rw [hsummand, Fin.prod_univ_eq_prod_range (fun k ↦ sl2IrredPoly (m + n - 2 * k)),
    Nat.range_succ_eq_Icc_zero]

/-- **Clebsch–Gordan product formula** for `n ≤ m`:
`resProd (sl2IrredPoly m) (sl2IrredPoly n) = ∏ k ∈ Finset.Icc 0 n, sl2IrredPoly (m - n + 2 * k)`. -/
theorem resProd_sl2IrredPoly_of_le {m n : ℕ} (hnm : n ≤ m) :
    resProd (sl2IrredPoly m) (sl2IrredPoly n) =
      ∏ k ∈ Finset.Icc 0 n, sl2IrredPoly (m - n + 2 * k) := by
  rw [resProd_sl2IrredPoly, min_eq_right hnm]
  refine Finset.prod_bij (fun k _ ↦ n - k)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; omega)

/-- Monoid product form of the Clebsch–Gordan formula in `charPolySet` for `n ≤ m`. -/
theorem sl2IrredPoly_mul_of_le {m n : ℕ} (hnm : n ≤ m) :
    (⟨sl2IrredPoly m, sl2IrredPoly_mem_charPolySet m⟩ : charPolySet) *
        ⟨sl2IrredPoly n, sl2IrredPoly_mem_charPolySet n⟩ =
      ⟨∏ k ∈ Finset.Icc 0 n, sl2IrredPoly (m - n + 2 * k),
        finset_prod_mem_charPolySet _ _ fun _ _ ↦ sl2IrredPoly_mem_charPolySet _⟩ :=
  Subtype.ext (resProd_sl2IrredPoly_of_le hnm)

end ClebschGordan

/-! ### Intended-Domain Non-Vacuity Benchmark -/

section Benchmark

/-- **Intended-domain non-vacuity benchmark** for the resolution product and
`CommMonoid charPolySet` on $\mathrm{Sl2Std}_2 \otimes \mathrm{Sl2Std}_1 \cong
\mathrm{Sl2Std}_3 \oplus \mathrm{Sl2Std}_1$: verifies the Clebsch–Gordan resolution product
`sl2IrredPoly 3 * sl2IrredPoly 1`, exact agreement with
`charPoly ℂ (TauCeti.Sl2Std ℂ 2 ⊗[ℂ] TauCeti.Sl2Std ℂ 1)`, non-triviality `≠ 1` in
`charPolySet`, and numerical evaluation at `(3, 0, 1, 1)`. -/
theorem resProd_benchmark :
    resProd (sl2IrredPoly 2) (sl2IrredPoly 1) = sl2IrredPoly 3 * sl2IrredPoly 1 ∧
      resProd (charPoly ℂ (TauCeti.Sl2Std ℂ 2)) (charPoly ℂ (TauCeti.Sl2Std ℂ 1)) =
        charPoly ℂ (TauCeti.Sl2Std ℂ 2 ⊗[ℂ] TauCeti.Sl2Std ℂ 1) ∧
      (⟨sl2IrredPoly 2, sl2IrredPoly_mem_charPolySet 2⟩ : charPolySet) *
        ⟨sl2IrredPoly 1, sl2IrredPoly_mem_charPolySet 1⟩ ≠ 1 ∧
      MvPolynomial.eval ![(3 : ℂ), 0, 1, 1] (resProd (sl2IrredPoly 2) (sl2IrredPoly 1)) = 0 := by
  have hcg : resProd (sl2IrredPoly 2) (sl2IrredPoly 1) = sl2IrredPoly 3 * sl2IrredPoly 1 := by
    rw [resProd_sl2IrredPoly_of_le (by omega : 1 ≤ 2),
      Finset.prod_Icc_succ_top (by omega : 0 ≤ 1), Finset.Icc_self, Finset.prod_singleton]
    ring
  have hev :
      MvPolynomial.eval ![(3 : ℂ), 0, 1, 1] (resProd (sl2IrredPoly 2) (sl2IrredPoly 1)) = 0 := by
    rw [hcg, map_mul, sl2IrredPoly_of_not_dvd_two (by decide : ¬ 2 ∣ 3)]
    simp only [Nat.reduceSub, Nat.reduceDiv, Finset.prod_Icc_succ_top (by omega : 0 ≤ 1),
      Finset.Icc_self, Finset.prod_singleton]
    norm_num
  have hne :
      (⟨sl2IrredPoly 2, sl2IrredPoly_mem_charPolySet 2⟩ : charPolySet) *
        ⟨sl2IrredPoly 1, sl2IrredPoly_mem_charPolySet 1⟩ ≠ 1 := by
    intro h
    have hev1 := congrArg (MvPolynomial.eval ![(3 : ℂ), 0, 1, 1]) (congrArg Subtype.val h)
    rw [coe_mul_charPolySet, coe_one_charPolySet, hev] at hev1
    norm_num at hev1
  exact ⟨hcg, resProd_charPoly, hne, hev⟩

end Benchmark

end LieAlgebra.Sl2Charpoly
