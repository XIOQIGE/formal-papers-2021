/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Papers.arxiv_2112_07933.HuZhang

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.Sl2.Decomposition
import TauCeti.Algebra.Lie.Submodule.DirectSum

/-!
# Characteristic Polynomial Decomposition of $\mathfrak{sl}(2, \mathbb{C})$-Modules

This module formalizes the representation-to-polynomial decomposition
(`\eqref{fv}` and `\eqref{fN}`), deterministic multiplicity recovery `polyCartanMult` from the
characteristic polynomial, the multiplicity monotonicity inequality $d_{n+2} \le d_n$, the
polynomial-to-representation classification , and the characterization of the
image of the characteristic polynomial map for finite-dimensional representations of
$\mathfrak{sl}(2, \mathbb{C})$.

## Main declarations

- **Irreducible factor form and  (`\eqref{fv}`, `\eqref{fN}`)**:
  - `LieAlgebra.Sl2Charpoly.sl2IrredPoly_eq_prod_Icc`,
    `LieAlgebra.Sl2Charpoly.sl2IrredPoly_eq_finprod`: factorizations of `sl2IrredPoly m` indexed
    by the Cartan weights of `TauCeti.Sl2Std ℂ m`.
  - `LieAlgebra.Sl2Charpoly.charPoly_directSum`,
    `LieAlgebra.Sl2Charpoly.cartanMult_directSum`: multiplicativity of `charPoly` and additivity
    of `cartanMult` over finite external direct sums.
  - `LieAlgebra.Sl2Charpoly.charPoly_eq_finprod`,
    `LieAlgebra.Sl2Charpoly.charPolyRep_eq_finprod`: formula `\eqref{fv}` expressing `charPoly` and
    `charPolyRep` as products over Cartan weights.
  - `LieAlgebra.Sl2Charpoly.charPoly_eq_prod_Icc`,
    `LieAlgebra.Sl2Charpoly.charPolyRep_eq_prod_Icc`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_eq_finprod`,
    `LieAlgebra.Sl2Charpoly.eval_charPolyRep_eq_finprod`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_eq_prod`,
    `LieAlgebra.Sl2Charpoly.eval_charPolyRep_eq_prod`: bounded product forms `\eqref{fN}` and
    evaluation formulas.
- **Multiplicity recovery, monotonicity, and **:
  - `LieAlgebra.Sl2Charpoly.polyCartanMult`, `LieAlgebra.Sl2Charpoly.polyCartanMult_def`,
    `LieAlgebra.Sl2Charpoly.polyCartanMult_charPoly`,
    `LieAlgebra.Sl2Charpoly.polyCartanMult_charPolyRep`,
    `LieAlgebra.Sl2Charpoly.cartanMult_eq_of_charPoly_eq`,
    `LieAlgebra.Sl2Charpoly.cartanMultRep_eq_of_charPolyRep_eq`: deterministic recovery of Cartan
    weight multiplicities via univariate root multiplicities along `(X, 1, 0, 0)`.
  - `LieAlgebra.Sl2Charpoly.cartanMult_sl2Std_eq_ite_add_two`,
    `LieAlgebra.Sl2Charpoly.cartanMult_add_two_le`,
    `LieAlgebra.Sl2Charpoly.cartanMultRep_add_two_le`,
    `LieAlgebra.Sl2Charpoly.finrank_eq_of_charPoly_eq`,
    `LieAlgebra.Sl2Charpoly.finrank_eq_of_charPolyRep_eq`: irreducible multiplicity identity,
    Cartan multiplicity monotonicity $d_{n+2} \le d_n$, and dimension invariance.
  - `LieAlgebra.Sl2Charpoly.nonempty_lieModuleEquiv_iff_charPoly_eq`,
    `LieAlgebra.Sl2Charpoly.exists_intertwining_iff_charPolyRep_eq`: isomorphism classification
    .
- **Image characterization and non-vacuity benchmark**:
  - `LieAlgebra.Sl2Charpoly.mem_range_charPoly_iff`,
    `LieAlgebra.Sl2Charpoly.mem_range_charPolyRep_iff`: characterization of polynomials realized
    by finite-dimensional $\mathfrak{sl}(2, \mathbb{C})$-modules and representations.
  - `LieAlgebra.Sl2Charpoly.charPoly_decomposition_benchmark`: concrete verification on the
    $6$-dimensional reducible module `(Sl2Std ℂ 2 × Sl2Std ℂ 1) × Sl2Std ℂ 0`.

## Source correspondence

`main.tex`, Section 4 (lines 543–593):
-  / `\eqref{fv}` (lines 549–569): `charPoly_eq_finprod`,
  `charPolyRep_eq_finprod`, `eval_charPoly_eq_finprod`, `eval_charPolyRep_eq_finprod`.
- `\eqref{fN}` (lines 576–580): `charPoly_eq_prod_Icc`, `charPolyRep_eq_prod_Icc`,
  `eval_charPoly_eq_prod`, `eval_charPolyRep_eq_prod`.
-  (lines 571–588): `polyCartanMult`, `polyCartanMult_charPoly`,
  `cartanMult_eq_of_charPoly_eq`, `cartanMult_add_two_le`, `finrank_eq_of_charPoly_eq`,
  `nonempty_lieModuleEquiv_iff_charPoly_eq`, `exists_intertwining_iff_charPolyRep_eq`.
- Characterization corollary (lines 590–592): `mem_range_charPoly_iff`,
  `mem_range_charPolyRep_iff`.

## Formalization Notes

- Section 4, `\eqref{fN}` (lines 578–580): the source prints `(z_1 + z_2 z_3)` instead of
  `(z_1^2 + z_2 z_3)` inside the product factors (compare `\eqref{fv}` on line 553 and line 591),
  and states `with d_N \ge 1`, which omits the zero-dimensional representation (`N = 0, d_0 = 0`).
  Our bounded product formulas `charPoly_eq_prod_Icc` and `mem_range_charPoly_iff` use the
  corrected quadratic factor `X 1 ^ 2 + X 2 * X 3` and cover the zero module as well.
-/

public section

namespace LieAlgebra.Sl2Charpoly

open LieAlgebra LieModule Module
open scoped DirectSum

universe v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Irreducible Polynomial in Product Form -/

section IrreducibleFactorization

private noncomputable def sl2WeightQuad (n : ℕ) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 ^ 2 -
    MvPolynomial.C ((n : ℂ) ^ 2) * (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)

private lemma cartanMult_sl2Std_nat (m n : ℕ) :
    cartanMult ℂ (TauCeti.Sl2Std ℂ m) (n : ℤ) =
      if n ≤ m ∧ 2 ∣ ((m : ℤ) - (n : ℤ)) then 1 else 0 := by
  rw [cartanMult_sl2Std]
  exact if_congr ⟨fun ⟨_, hle, hd⟩ ↦ ⟨Int.ofNat_le.mp hle, hd⟩,
    fun ⟨hle, hd⟩ ↦ ⟨by omega, Int.ofNat_le.mpr hle, hd⟩⟩ rfl rfl

/-- Expressing `sl2IrredPoly m` as a bounded product over `Finset.Icc 1 N` weighted by the
Cartan multiplicities of `TauCeti.Sl2Std ℂ m`, for any `N ≥ m`. -/
theorem sl2IrredPoly_eq_prod_Icc {m N : ℕ} (hmN : m ≤ N) :
    sl2IrredPoly m =
      MvPolynomial.X 0 ^ cartanMult ℂ (TauCeti.Sl2Std ℂ m) 0 *
        ∏ n ∈ Finset.Icc 1 N,
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C ((n : ℂ) ^ 2) *
              (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
            cartanMult ℂ (TauCeti.Sl2Std ℂ m) (n : ℤ) := by
  have hprod :
      (∏ n ∈ Finset.Icc 1 N, sl2WeightQuad n ^ cartanMult ℂ (TauCeti.Sl2Std ℂ m) (n : ℤ)) =
        ∏ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n ≤ m ∧ 2 ∣ ((m : ℤ) - (n : ℤ))),
          sl2WeightQuad n := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [cartanMult_sl2Std_nat]
    split_ifs <;> simp
  change sl2IrredPoly m =
    MvPolynomial.X 0 ^ cartanMult ℂ (TauCeti.Sl2Std ℂ m) 0 *
      ∏ n ∈ Finset.Icc 1 N, sl2WeightQuad n ^ cartanMult ℂ (TauCeti.Sl2Std ℂ m) (n : ℤ)
  rw [hprod]
  by_cases hm : 2 ∣ m
  · have hm' : (2 : ℤ) ∣ (m : ℤ) - 0 := by
      obtain ⟨k, rfl⟩ := hm
      exact ⟨k, by push_cast; ring⟩
    have h0 : cartanMult ℂ (TauCeti.Sl2Std ℂ m) 0 = 1 := by
      rw [cartanMult_sl2Std, ite_eq_left ⟨by omega, by omega, hm'⟩]
    rw [sl2IrredPoly_of_dvd_two hm, h0, pow_one]
    congr 1
    refine Finset.prod_bij (fun l _ ↦ 2 * l) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
    · intro l hl
      rw [Finset.mem_Icc] at hl
      rw [Finset.mem_filter, Finset.mem_Icc]
      obtain ⟨k, rfl⟩ := hm
      exact ⟨⟨by omega, by omega⟩, by omega, ⟨(k : ℤ) - (l : ℤ), by push_cast; ring⟩⟩
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨_, _, ⟨k, hk⟩⟩
      obtain ⟨r, rfl⟩ := hm
      exact ⟨n / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l _
      change _ = MvPolynomial.X 0 ^ 2 - MvPolynomial.C (((2 * l : ℕ) : ℂ) ^ 2) *
        (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)
      have hcast : ((2 * l : ℕ) : ℂ) ^ 2 = 4 * (l : ℂ) ^ 2 := by push_cast; ring
      rw [hcast]
  · have hnd : ¬ (2 : ℤ) ∣ (m : ℤ) - 0 := fun hdiv ↦ hm (Int.ofNat_dvd.mp (by simpa using hdiv))
    have h0 : cartanMult ℂ (TauCeti.Sl2Std ℂ m) 0 = 0 := by
      rw [cartanMult_sl2Std, ite_eq_right fun h ↦ hnd h.2.2]
    rw [sl2IrredPoly_of_not_dvd_two hm, h0, pow_zero, one_mul]
    refine Finset.prod_bij (fun l _ ↦ 2 * l + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
    · intro l hl
      rw [Finset.mem_Icc] at hl
      have hmpos : 1 ≤ m := Nat.pos_of_ne_zero fun hmz ↦ hm (hmz ▸ dvd_zero 2)
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hmod : m % 2 = 1 := Nat.mod_two_ne_zero.mp (fun h0 ↦ hm (Nat.dvd_of_mod_eq_zero h0))
      exact ⟨⟨by omega, by omega⟩, by omega, ⟨((m / 2 : ℕ) : ℤ) - (l : ℤ), by omega⟩⟩
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨_, _, ⟨k, hk⟩⟩
      have hmod : m % 2 = 1 := Nat.mod_two_ne_zero.mp (fun h0 ↦ hm (Nat.dvd_of_mod_eq_zero h0))
      exact ⟨(n - 1) / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l _
      change _ = MvPolynomial.X 0 ^ 2 - MvPolynomial.C (((2 * l + 1 : ℕ) : ℂ) ^ 2) *
        (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)
      have hcast : ((2 * l + 1 : ℕ) : ℂ) ^ 2 = (2 * (l : ℂ) + 1) ^ 2 := by push_cast; ring
      rw [hcast]

private lemma finprod_pnat_eq_prod_Icc {M : Type*} [CommMonoid M]
    (f : ℕ → M) {N : ℕ} (hN : ∀ n : ℕ, N < n → f n = 1) :
    ∏ᶠ n : ℕ+, f (n : ℕ) = ∏ n ∈ Finset.Icc 1 N, f n := by
  let e : ℕ ↪ ℕ+ := ⟨Nat.succPNat, Nat.succPNat_injective⟩
  have hsub : Function.mulSupport (fun n : ℕ+ ↦ f (n : ℕ)) ⊆ (Finset.range N).map e := by
    intro n hn
    rw [Function.mem_mulSupport] at hn
    have hle : (n : ℕ) ≤ N := by
      by_contra! hgt
      exact hn (hN (n : ℕ) hgt)
    rw [Finset.mem_coe, Finset.mem_map]
    exact ⟨n.natPred, Finset.mem_range.mpr (by have := n.pos; dsimp [PNat.natPred]; omega),
      n.succPNat_natPred⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_map]
  refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_Icc.mpr ⟨by omega, hk⟩
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Expressing `sl2IrredPoly m` as the infinite-support Cartan product over `ℕ+`. -/
theorem sl2IrredPoly_eq_finprod (m : ℕ) :
    sl2IrredPoly m =
      MvPolynomial.X 0 ^ cartanMult ℂ (TauCeti.Sl2Std ℂ m) 0 *
        ∏ᶠ n : ℕ+,
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C (((n : ℕ) : ℂ) ^ 2) *
              (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
            cartanMult ℂ (TauCeti.Sl2Std ℂ m) (n : ℕ) := by
  rw [sl2IrredPoly_eq_prod_Icc (N := m) le_rfl]
  congr 1
  symm
  refine finprod_pnat_eq_prod_Icc
    (fun n ↦ (MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((n : ℂ) ^ 2) *
      (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
      cartanMult ℂ (TauCeti.Sl2Std ℂ m) (n : ℤ)) (N := m) fun n hn ↦ ?_
  have hz : cartanMult ℂ (TauCeti.Sl2Std ℂ m) (n : ℤ) = 0 := by
    rw [cartanMult_sl2Std_nat]
    exact ite_eq_right fun h ↦ by omega
  rw [hz, pow_zero]

end IrreducibleFactorization

/-! ### Direct Sum Multiplicativity and  (`\eqref{fv}`, `\eqref{fN}`) -/

section DirectSumDecomposition

private lemma isInternal_lieModuleOf_range {ι : Type*} [Finite ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, LieRingModule (SpecialLinear.sl (Fin 2) ℂ) (M i)] :
    let _ := Classical.decEq ι
    DirectSum.IsInternal (fun i ↦
      ((DirectSum.lieModuleOf ℂ ι (SpecialLinear.sl (Fin 2) ℂ) M i).range).toSubmodule) := by
  classical
  have := Fintype.ofFinite ι
  let N : ι → LieSubmodule ℂ (SpecialLinear.sl (Fin 2) ℂ) (⨁ j, M j) :=
    fun i ↦ (DirectSum.lieModuleOf ℂ ι (SpecialLinear.sl (Fin 2) ℂ) M i).range
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro i
    have hker : (⨆ j, ⨆ (_ : j ≠ i), (N j).toSubmodule) ≤
        LinearMap.ker (DirectSum.component ℂ ι M i) := by
      refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
      rintro w ⟨m', hm'⟩
      have hw : w = DirectSum.of M j m' := by
        simpa only [DirectSum.lieModuleOf_apply] using hm'.symm
      rw [LinearMap.mem_ker, ← DirectSum.apply_eq_component, hw,
        DirectSum.of_eq_of_ne (β := M) j i m' hj.symm]
    rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hv1, hv2⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨zero_mem _, zero_mem _⟩⟩
    obtain ⟨m, hm⟩ := hv1
    have hvm : v = DirectSum.of M i m := by
      simpa only [DirectSum.lieModuleOf_apply] using hm.symm
    have hvi : v i = 0 := by
      simpa only [LinearMap.mem_ker, ← DirectSum.apply_eq_component] using hker hv2
    rw [hvm, DirectSum.of_eq_same] at hvi
    rw [hvm, hvi, map_zero]
  · rw [eq_top_iff]
    intro x _
    rw [← DirectSum.sum_univ_of x]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.mem_iSup_of_mem i ⟨x i, DirectSum.lieModuleOf_apply _ _ _ _ _ _⟩

private noncomputable def lieModuleEquiv_range_lieModuleOf {ι : Type*} [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, LieRingModule (SpecialLinear.sl (Fin 2) ℂ) (M i)] (i : ι) :
    M i ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆
      (DirectSum.lieModuleOf ℂ ι (SpecialLinear.sl (Fin 2) ℂ) M i).range :=
  TauCeti.LieModuleEquiv.ofBijective
    ((DirectSum.lieModuleOf ℂ ι (SpecialLinear.sl (Fin 2) ℂ) M i).codRestrict _
      fun m ↦ ⟨m, rfl⟩)
    ⟨fun a b hab ↦ DirectSum.of_injective i (by
        have hab' : ((DirectSum.lieModuleOf ℂ ι (SpecialLinear.sl (Fin 2) ℂ) M i) a) =
            ((DirectSum.lieModuleOf ℂ ι (SpecialLinear.sl (Fin 2) ℂ) M i) b) :=
          congrArg Subtype.val hab
        simpa only [DirectSum.lieModuleOf_apply] using hab'),
      fun ⟨y, m, hm⟩ ↦ ⟨m, Subtype.ext hm⟩⟩

/-- **Multiplicativity of `charPoly` over finite external direct sums.** -/
theorem charPoly_directSum {ι : Type*} [Finite ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, FiniteDimensional ℂ (M i)]
    [∀ i, LieRingModule (SpecialLinear.sl (Fin 2) ℂ) (M i)]
    [∀ i, LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) (M i)] :
    charPoly ℂ (⨁ i, M i) = ∏ᶠ i, charPoly ℂ (M i) := by
  classical
  have := Fintype.ofFinite ι
  rw [finprod_eq_prod_of_fintype, charPoly_eq_prod_of_isInternal (isInternal_lieModuleOf_range M)]
  exact Finset.prod_congr rfl fun i _ ↦
    charPoly_congr (lieModuleEquiv_range_lieModuleOf M i).symm

/-- **Additivity of Cartan weight multiplicities over finite external direct sums.** -/
theorem cartanMult_directSum {ι : Type*} [Finite ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, FiniteDimensional ℂ (M i)]
    [∀ i, LieRingModule (SpecialLinear.sl (Fin 2) ℂ) (M i)]
    [∀ i, LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) (M i)] (z : ℤ) :
    cartanMult ℂ (⨁ i, M i) z = ∑ᶠ i, cartanMult ℂ (M i) z := by
  classical
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, cartanMult_eq_sum_of_isInternal (isInternal_lieModuleOf_range M)]
  exact Finset.sum_congr rfl fun i _ ↦
    cartanMult_congr (lieModuleEquiv_range_lieModuleOf M i).symm z

private lemma hasFiniteMulSupport_factor_pow {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] :
    Function.HasFiniteMulSupport (fun n : ℕ+ ↦
      ((MvPolynomial.X (0 : Fin 4) ^ 2 - MvPolynomial.C (((n : ℕ) : ℂ) ^ 2) *
        (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) :
        MvPolynomial (Fin 4) ℂ) ^ cartanMult ℂ V (n : ℕ)) := by
  obtain ⟨N, hN⟩ := exists_nat_lt_forall_cartanMult_eq_zero (K := ℂ) (V := V)
  let e : ℕ ↪ ℕ+ := ⟨Nat.succPNat, Nat.succPNat_injective⟩
  refine ((Finset.range N).map e).finite_toSet.subset fun n hn ↦ ?_
  rw [Function.mem_mulSupport] at hn
  have hle : (n : ℕ) ≤ N := by
    by_contra! hgt
    have hz : cartanMult ℂ V (n : ℕ) = 0 := hN (n : ℕ) (by exact_mod_cast hgt)
    exact hn (by simp [hz])
  rw [Finset.mem_coe, Finset.mem_map]
  exact ⟨n.natPred, Finset.mem_range.mpr (by have := n.pos; dsimp [PNat.natPred]; omega),
    n.succPNat_natPred⟩

/-- **Representation-to-polynomial formula  / `\eqref{fv}`**:
for every finite-dimensional $\mathfrak{sl}(2, \mathbb{C})$-module `V`,
$$f_V(z_0, z_1, z_2, z_3) = z_0^{d_{0, V}} \prod_{n \ge 1}
  (z_0^2 - n^2 (z_1^2 + z_2 z_3))^{d_{n, V}}.$$ -/
theorem charPoly_eq_finprod {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] :
    charPoly ℂ V =
      MvPolynomial.X 0 ^ cartanMult ℂ V 0 *
        ∏ᶠ n : ℕ+,
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C (((n : ℕ) : ℂ) ^ 2) *
              (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
            cartanMult ℂ V (n : ℕ) := by
  obtain ⟨k, N, n, hint, hn⟩ := TauCeti.Sl2Std.exists_isInternal_lieModuleEquiv ℂ V
  have hchar : ∀ i : Fin k, charPoly ℂ (N i) =
      MvPolynomial.X 0 ^ cartanMult ℂ (N i) 0 *
        ∏ᶠ m : ℕ+,
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C (((m : ℕ) : ℂ) ^ 2) *
              (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
            cartanMult ℂ (N i) (m : ℕ) := by
    intro i
    obtain ⟨ei⟩ := hn i
    rw [charPoly_congr ei, charPoly_sl2Std, sl2IrredPoly_eq_finprod]
    simp_rw [cartanMult_congr ei]
  rw [charPoly_eq_prod_of_isInternal hint]
  simp_rw [hchar, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  · rw [← cartanMult_eq_sum_of_isInternal hint]
  · have hcomm := prod_finprod_comm Finset.univ
      (fun i (m : ℕ+) ↦ (MvPolynomial.X (0 : Fin 4) ^ 2 - MvPolynomial.C (((m : ℕ) : ℂ) ^ 2) *
        (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
        cartanMult ℂ (N i) (m : ℕ))
      (fun i _ ↦ hasFiniteMulSupport_factor_pow (V := N i))
    refine hcomm.trans (finprod_congr fun m ↦ ?_)
    simp_rw [Finset.prod_pow_eq_pow_sum, ← cartanMult_eq_sum_of_isInternal hint]

/-- **Representation-to-polynomial formula  / `\eqref{fv}`** for an explicit
representation $\varphi : \mathfrak{sl}(2, \mathbb{C}) \to \mathfrak{gl}(V)$. -/
theorem charPolyRep_eq_finprod {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) :
    charPolyRep φ =
      MvPolynomial.X 0 ^ cartanMultRep φ 0 *
        ∏ᶠ n : ℕ+,
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C (((n : ℕ) : ℂ) ^ 2) *
              (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
            cartanMultRep φ (n : ℕ) := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  rw [← charPoly_compLieHom φ, charPoly_eq_finprod]
  simp only [cartanMult_compLieHom]

/-- **Bounded product formula `\eqref{fN}`** for `charPoly`: if all positive integer Cartan
multiplicities above `N` vanish, the infinite product truncates to `Finset.Icc 1 N`. -/
theorem charPoly_eq_prod_Icc {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {N : ℕ} (hN : ∀ n : ℕ, N < n → cartanMult ℂ V n = 0) :
    charPoly ℂ V =
      MvPolynomial.X 0 ^ cartanMult ℂ V 0 *
        ∏ n ∈ Finset.Icc 1 N,
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C ((n : ℂ) ^ 2) *
              (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
            cartanMult ℂ V n := by
  rw [charPoly_eq_finprod]
  congr 1
  refine finprod_pnat_eq_prod_Icc
    (fun n ↦ (MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((n : ℂ) ^ 2) *
      (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
      cartanMult ℂ V n) fun n hn ↦ ?_
  rw [hN n hn, pow_zero]

/-- **Bounded product formula `\eqref{fN}`** for an explicit representation `φ`. -/
theorem charPolyRep_eq_prod_Icc {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {N : ℕ} (hN : ∀ n : ℕ, N < n → cartanMultRep φ n = 0) :
    charPolyRep φ =
      MvPolynomial.X 0 ^ cartanMultRep φ 0 *
        ∏ n ∈ Finset.Icc 1 N,
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C ((n : ℂ) ^ 2) *
              (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
            cartanMultRep φ n := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  have hN' : ∀ n : ℕ, N < n → cartanMult ℂ V n = 0 := by
    simpa only [cartanMult_compLieHom] using hN
  rw [← charPoly_compLieHom φ, charPoly_eq_prod_Icc hN']
  simp only [cartanMult_compLieHom]

/-- Evaluation formula for `\eqref{fv}` at `z : Fin 4 → ℂ`. -/
theorem eval_charPoly_eq_finprod {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] (z : Fin 4 → ℂ) :
    MvPolynomial.eval z (charPoly ℂ V) =
      z 0 ^ cartanMult ℂ V 0 *
        ∏ᶠ n : ℕ+,
          (z 0 ^ 2 - ((n : ℕ) : ℂ) ^ 2 * (z 1 ^ 2 + z 2 * z 3)) ^ cartanMult ℂ V (n : ℕ) := by
  rw [charPoly_eq_finprod, map_mul, map_pow, MvPolynomial.eval_X,
    map_finprod (M := MvPolynomial (Fin 4) ℂ) (N := ℂ) (MvPolynomial.eval z)
      (hasFiniteMulSupport_factor_pow (V := V))]
  simp only [map_pow, map_sub, map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]

/-- Evaluation formula for `\eqref{fv}` of an explicit representation `φ` at `z : Fin 4 → ℂ`. -/
theorem eval_charPolyRep_eq_finprod {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (z : Fin 4 → ℂ) :
    MvPolynomial.eval z (charPolyRep φ) =
      z 0 ^ cartanMultRep φ 0 *
        ∏ᶠ n : ℕ+,
          (z 0 ^ 2 - ((n : ℕ) : ℂ) ^ 2 * (z 1 ^ 2 + z 2 * z 3)) ^ cartanMultRep φ (n : ℕ) := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  rw [← charPoly_compLieHom φ, eval_charPoly_eq_finprod]
  simp only [cartanMult_compLieHom]

/-- Bounded evaluation formula for `\eqref{fN}` at `z : Fin 4 → ℂ`. -/
theorem eval_charPoly_eq_prod {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {N : ℕ} (hN : ∀ n : ℕ, N < n → cartanMult ℂ V n = 0) (z : Fin 4 → ℂ) :
    MvPolynomial.eval z (charPoly ℂ V) =
      z 0 ^ cartanMult ℂ V 0 *
        ∏ n ∈ Finset.Icc 1 N,
          (z 0 ^ 2 - (n : ℂ) ^ 2 * (z 1 ^ 2 + z 2 * z 3)) ^ cartanMult ℂ V n := by
  rw [charPoly_eq_prod_Icc hN, map_mul, map_pow, MvPolynomial.eval_X, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  simp only [map_pow, map_sub, map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]

/-- Bounded evaluation formula for `\eqref{fN}` of an explicit representation `φ` at
`z : Fin 4 → ℂ`. -/
theorem eval_charPolyRep_eq_prod {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {N : ℕ} (hN : ∀ n : ℕ, N < n → cartanMultRep φ n = 0) (z : Fin 4 → ℂ) :
    MvPolynomial.eval z (charPolyRep φ) =
      z 0 ^ cartanMultRep φ 0 *
        ∏ n ∈ Finset.Icc 1 N,
          (z 0 ^ 2 - (n : ℂ) ^ 2 * (z 1 ^ 2 + z 2 * z 3)) ^ cartanMultRep φ n := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  have hN' : ∀ n : ℕ, N < n → cartanMult ℂ V n = 0 := by
    simpa only [cartanMult_compLieHom] using hN
  rw [← charPoly_compLieHom φ, eval_charPoly_eq_prod hN']
  simp only [cartanMult_compLieHom]

end DirectSumDecomposition

/-! ### Deterministic Multiplicity Recovery, Monotonicity &  -/

section MultiplicityRecovery

/-- Deterministic Cartan multiplicity recovery from a polynomial `f : MvPolynomial (Fin 4) ℂ`:
the root multiplicity of `k` in the univariate specialization `f(X, 1, 0, 0)`. -/
noncomputable def polyCartanMult (f : MvPolynomial (Fin 4) ℂ) (k : ℤ) : ℕ :=
  (MvPolynomial.aeval ![Polynomial.X, 1, 0, 0] f).rootMultiplicity (k : ℂ)

/-- Definitional unfolding of `polyCartanMult`. -/
theorem polyCartanMult_def (f : MvPolynomial (Fin 4) ℂ) (k : ℤ) :
    polyCartanMult f k =
      (MvPolynomial.aeval ![Polynomial.X, 1, 0, 0] f).rootMultiplicity (k : ℂ) := by
  rw [polyCartanMult]

private lemma rootMultiplicity_X_sub_C_pow_eq (a b : ℂ) (m : ℕ) :
    ((Polynomial.X - Polynomial.C a) ^ m).rootMultiplicity b = if b = a then m else 0 := by
  split_ifs with h
  · subst h
    exact Polynomial.rootMultiplicity_X_sub_C_pow b m
  · by_cases hm : m = 0
    · subst hm; simp
    · refine Polynomial.rootMultiplicity_eq_zero ?_
      rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero m (sub_ne_zero.mpr h)

private lemma rootMultiplicity_X_sub_C_pair (n m : ℕ) (k : ℤ) :
    ((Polynomial.X - Polynomial.C (n : ℂ)) ^ m *
        (Polynomial.X - Polynomial.C (-(n : ℂ))) ^ m).rootMultiplicity (k : ℂ) =
      (if k = (n : ℤ) then m else 0) + (if k = -(n : ℤ) then m else 0) := by
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero
      ((Polynomial.monic_X_sub_C _).pow _).ne_zero
      ((Polynomial.monic_X_sub_C _).pow _).ne_zero),
    rootMultiplicity_X_sub_C_pow_eq, rootMultiplicity_X_sub_C_pow_eq]
  have h1 : ((k : ℂ) = (n : ℂ)) ↔ (k = (n : ℤ)) := by norm_cast
  have h2 : ((k : ℂ) = -(n : ℂ)) ↔ (k = -(n : ℤ)) := by
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.cast_inj]
  simp only [h1, h2]

private lemma polyCartanMult_prod_Icc (N : ℕ) (d : ℕ → ℕ) (k : ℤ) :
    polyCartanMult
      (MvPolynomial.X 0 ^ d 0 * ∏ n ∈ Finset.Icc 1 N,
        (MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((n : ℂ) ^ 2) *
          (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^ d n) k =
      if k.natAbs ≤ N then d k.natAbs else 0 := by
  rw [polyCartanMult_def, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_prod]
  have hfac : ∀ n : ℕ,
      MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℂ), 0, 0]
        ((MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((n : ℂ) ^ 2) *
          (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^ d n) =
        (Polynomial.X - Polynomial.C (n : ℂ)) ^ d n *
          (Polynomial.X - Polynomial.C (-(n : ℂ))) ^ d n := by
    intro n
    simp only [map_pow, map_sub, map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_zero, add_zero,
      mul_one, Polynomial.algebraMap_eq]
    rw [← mul_pow]
    congr 1
    rw [Polynomial.C_neg]
    ring
  rw [Finset.prod_congr rfl fun n _ ↦ hfac n]
  have hmon0 : (Polynomial.X ^ d 0 : Polynomial ℂ).Monic := Polynomial.monic_X.pow _
  have hmonP : (∏ n ∈ Finset.Icc 1 N, ((Polynomial.X - Polynomial.C (n : ℂ)) ^ d n *
      (Polynomial.X - Polynomial.C (-(n : ℂ))) ^ d n)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun n _ ↦
      ((Polynomial.monic_X_sub_C _).pow _).mul ((Polynomial.monic_X_sub_C _).pow _)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hmon0.ne_zero hmonP.ne_zero)]
  have hX : (Polynomial.X ^ d 0 : Polynomial ℂ).rootMultiplicity (k : ℂ) =
      if k = 0 then d 0 else 0 := by
    have h0 : (Polynomial.X : Polynomial ℂ) = Polynomial.X - Polynomial.C 0 := by simp
    rw [h0, rootMultiplicity_X_sub_C_pow_eq]
    simp
  have hsum :
      (∏ n ∈ Finset.Icc 1 N,
        ((Polynomial.X - Polynomial.C (n : ℂ)) ^ d n *
          (Polynomial.X - Polynomial.C (-(n : ℂ))) ^ d n)).rootMultiplicity (k : ℂ) =
        ∑ n ∈ Finset.Icc 1 N,
          ((if k = (n : ℤ) then d n else 0) + (if k = -(n : ℤ) then d n else 0)) := by
    induction Finset.Icc 1 N using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hma := ((Polynomial.monic_X_sub_C (a : ℂ)).pow (d a)).mul
        ((Polynomial.monic_X_sub_C (-(a : ℂ))).pow (d a))
      have hms := Polynomial.monic_prod_of_monic _ _ fun n (_ : n ∈ s) ↦
        ((Polynomial.monic_X_sub_C (n : ℂ)).pow (d n)).mul
          ((Polynomial.monic_X_sub_C (-(n : ℂ))).pow (d n))
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hma.ne_zero hms.ne_zero), ih,
        rootMultiplicity_X_sub_C_pair]
  rw [hX, hsum]
  rcases eq_or_ne k 0 with rfl | hk
  · have hzero : (∑ n ∈ Finset.Icc 1 N,
        ((if (0 : ℤ) = (n : ℤ) then d n else 0) +
          (if (0 : ℤ) = -(n : ℤ) then d n else 0))) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    rw [ite_eq_left rfl, hzero, add_zero, Int.natAbs_zero, ite_eq_left (Nat.zero_le N)]
  · have hpos : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
    rw [ite_eq_right hk, zero_add]
    by_cases hle : k.natAbs ≤ N
    · rw [ite_eq_left hle]
      rw [Finset.sum_eq_single k.natAbs]
      · rcases Int.natAbs_eq k with hkpos | hkneg
        · rw [ite_eq_left hkpos, ite_eq_right (by omega), add_zero]
        · rw [ite_eq_right (by omega), ite_eq_left hkneg, zero_add]
      · intro n _ hne
        rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hnot
    · rw [ite_eq_right hle]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- `polyCartanMult` recovers the exact Cartan weight multiplicity `cartanMult ℂ V k` from
`charPoly ℂ V`. -/
theorem polyCartanMult_charPoly {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] (k : ℤ) :
    polyCartanMult (charPoly ℂ V) k = cartanMult ℂ V k := by
  obtain ⟨N, hN⟩ := exists_nat_lt_forall_cartanMult_eq_zero (K := ℂ) (V := V)
  have hN' : ∀ n : ℕ, N < n → cartanMult ℂ V n = 0 := fun n hn ↦ hN n (by exact_mod_cast hn)
  have hpc := polyCartanMult_prod_Icc N (fun n : ℕ ↦ cartanMult ℂ V (n : ℤ)) k
  rw [charPoly_eq_prod_Icc hN',
    show cartanMult ℂ V 0 = cartanMult ℂ V ((0 : ℕ) : ℤ) by rfl, hpc]
  have hsym : cartanMult ℂ V (k.natAbs : ℤ) = cartanMult ℂ V k := by
    rcases Int.natAbs_eq k with hk | hk
    · rw [← hk]
    · conv_rhs => rw [hk, cartanMult_neg]
  split_ifs with hle
  · exact hsym
  · rw [← hsym]
    exact (hN' k.natAbs (lt_of_not_ge hle)).symm

/-- `polyCartanMult` recovers the exact Cartan weight multiplicity `cartanMultRep φ k` from
`charPolyRep φ`. -/
theorem polyCartanMult_charPolyRep {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (k : ℤ) :
    polyCartanMult (charPolyRep φ) k = cartanMultRep φ k := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  rw [← charPoly_compLieHom φ, polyCartanMult_charPoly, cartanMult_compLieHom]

/-- Modules with equal characteristic polynomials have equal Cartan weight multiplicities. -/
theorem cartanMult_eq_of_charPoly_eq {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W]
    (h : charPoly ℂ V = charPoly ℂ W) (k : ℤ) :
    cartanMult ℂ V k = cartanMult ℂ W k := by
  rw [← polyCartanMult_charPoly (V := V), h, polyCartanMult_charPoly]

/-- Explicit representations with equal characteristic polynomials have equal Cartan weight
multiplicities. -/
theorem cartanMultRep_eq_of_charPolyRep_eq {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ψ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (h : charPolyRep φ = charPolyRep ψ) (k : ℤ) :
    cartanMultRep φ k = cartanMultRep ψ k := by
  rw [← polyCartanMult_charPolyRep φ, h, polyCartanMult_charPolyRep]

/-- **Irreducible multiplicity identity**: on `Sl2Std ℂ m`, the `n`-weight multiplicity exceeds the
`(n + 2)`-weight multiplicity by `1` if `m = n` and by `0` otherwise. -/
theorem cartanMult_sl2Std_eq_ite_add_two (m n : ℕ) :
    cartanMult ℂ (TauCeti.Sl2Std ℂ m) (n : ℤ) =
      (if m = n then 1 else 0) + cartanMult ℂ (TauCeti.Sl2Std ℂ m) ((n + 2 : ℕ) : ℤ) := by
  rw [cartanMult_sl2Std_nat, cartanMult_sl2Std_nat]
  by_cases hmn : m = n
  · subst hmn
    have h1 : m ≤ m ∧ (2 : ℤ) ∣ (m : ℤ) - (m : ℤ) := ⟨le_rfl, by simp⟩
    have h2 : ¬ (m + 2 ≤ m ∧ (2 : ℤ) ∣ (m : ℤ) - ((m + 2 : ℕ) : ℤ)) := fun h ↦ by omega
    rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right hmn, zero_add]
    by_cases hle2 : n + 2 ≤ m
    · have hiff : ((2 : ℤ) ∣ (m : ℤ) - (n : ℤ)) ↔
          ((2 : ℤ) ∣ (m : ℤ) - ((n + 2 : ℕ) : ℤ)) :=
        ⟨fun ⟨q, hq⟩ ↦ ⟨q - 1, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨q + 1, by omega⟩⟩
      simp [show n ≤ m by omega, hle2, hiff]
    · have h1 : ¬ (n ≤ m ∧ (2 : ℤ) ∣ (m : ℤ) - (n : ℤ)) := by
        rintro ⟨hle, ⟨k, hk⟩⟩
        omega
      rw [ite_eq_right h1, ite_eq_right (fun h ↦ hle2 h.1)]

/-- **Cartan multiplicity monotonicity**: for any finite-dimensional
$\mathfrak{sl}(2, \mathbb{C})$-module `V` and $n \in \mathbb{N}$, $d_{n+2, V} \le d_{n, V}$. -/
theorem cartanMult_add_two_le (V : Type v) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] (n : ℕ) :
    cartanMult ℂ V ((n + 2 : ℕ) : ℤ) ≤ cartanMult ℂ V (n : ℕ) := by
  obtain ⟨k, N, m, hint, hm⟩ := TauCeti.Sl2Std.exists_isInternal_lieModuleEquiv ℂ V
  rw [cartanMult_eq_sum_of_isInternal hint, cartanMult_eq_sum_of_isInternal hint]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨ei⟩ := hm i
  rw [cartanMult_congr ei, cartanMult_congr ei]
  nth_rw 2 [cartanMult_sl2Std_eq_ite_add_two]
  exact Nat.le_add_left _ _

/-- **Cartan multiplicity monotonicity** for an explicit representation `φ`:
$d_{n+2, \varphi} \le d_{n, \varphi}$ for all $n \in \mathbb{N}$. -/
theorem cartanMultRep_add_two_le {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (n : ℕ) :
    cartanMultRep φ ((n + 2 : ℕ) : ℤ) ≤ cartanMultRep φ (n : ℕ) := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  rw [← cartanMult_compLieHom φ, ← cartanMult_compLieHom φ]
  exact cartanMult_add_two_le V n

/-- Modules with equal characteristic polynomials have equal dimensions. -/
theorem finrank_eq_of_charPoly_eq {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W]
    (h : charPoly ℂ V = charPoly ℂ W) :
    Module.finrank ℂ V = Module.finrank ℂ W := by
  have heq : (Polynomial.X : Polynomial ℂ) ^ Module.finrank ℂ V =
      (Polynomial.X : Polynomial ℂ) ^ Module.finrank ℂ W := by
    rw [← aeval_charPoly_zero_right (K := ℂ) (V := V) (A := Polynomial ℂ) Polynomial.X,
      ← aeval_charPoly_zero_right (K := ℂ) (V := W) (A := Polynomial ℂ) Polynomial.X, h]
  have hdeg := congrArg Polynomial.degree heq
  simp only [Polynomial.degree_X_pow] at hdeg
  exact_mod_cast hdeg

/-- Representations with equal characteristic polynomials have equal underlying dimensions. -/
theorem finrank_eq_of_charPolyRep_eq {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ψ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (h : charPolyRep φ = charPolyRep ψ) :
    Module.finrank ℂ V = Module.finrank ℂ W := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W := LieRingModule.compLieHom W ψ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W := LieModule.compLieHom W ψ
  rw [← charPoly_compLieHom φ, ← charPoly_compLieHom ψ] at h
  exact finrank_eq_of_charPoly_eq h

private lemma nonempty_lieModuleEquiv_directSum_of_le
    {U : Type v} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) U]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) U]
    {B : ℕ} (hB : Module.finrank ℂ U ≤ B)
    {mult : Fin (B + 1) → ℕ}
    (hmult : ∀ m : Fin (B + 1),
      mult m = cartanMult ℂ U ((m : ℕ) : ℤ) - cartanMult ℂ U (((m : ℕ) + 2 : ℕ) : ℤ)) :
    Nonempty (U ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆
      ⨁ q : Σ m : Fin (B + 1), Fin (mult m), TauCeti.Sl2Std ℂ (q.1 : ℕ)) := by
  classical
  obtain ⟨k, N, n, hint, hn⟩ := TauCeti.Sl2Std.exists_isInternal_lieModuleEquiv ℂ U
  have hrank : Module.finrank ℂ U = ∑ i : Fin k, (n i + 1) :=
    TauCeti.Sl2Std.finrank_eq_sum hint hn
  have hlt : ∀ i : Fin k, n i < B + 1 := fun i ↦ by
    have hle := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ Nat.zero_le (n j + 1))
      (Finset.mem_univ i)
    omega
  let c : Fin k → Fin (B + 1) := fun i ↦ ⟨n i, hlt i⟩
  have hcard : ∀ m : Fin (B + 1), Nat.card {i : Fin k // c i = m} = mult m := by
    intro m
    have hsum : cartanMult ℂ U ((m : ℕ) : ℤ) =
        (∑ i : Fin k, if n i = (m : ℕ) then 1 else 0) +
          cartanMult ℂ U (((m : ℕ) + 2 : ℕ) : ℤ) := by
      rw [cartanMult_eq_sum_of_isInternal hint, cartanMult_eq_sum_of_isInternal hint,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨ei⟩ := hn i
      rw [cartanMult_congr ei, cartanMult_congr ei, cartanMult_sl2Std_eq_ite_add_two]
    have hcard_eq : Nat.card {i : Fin k // c i = m} =
        ∑ i : Fin k, if n i = (m : ℕ) then 1 else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [c, Fin.ext_iff]
    rw [hcard_eq, hmult m, hsum, Nat.add_sub_cancel]
  exact DirectSum.nonempty_lieModuleEquiv_sigma_of_isInternal
    (S := fun m : Fin (B + 1) ↦ TauCeti.Sl2Std ℂ (m : ℕ)) N hint c hn hcard

/-- **Polynomial-to-representation theorem **: two finite-dimensional
$\mathfrak{sl}(2, \mathbb{C})$-modules are isomorphic as Lie modules if and only if they have the
same four-variable characteristic polynomial. -/
theorem nonempty_lieModuleEquiv_iff_charPoly_eq
    {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W] :
    Nonempty (V ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ W) ↔ charPoly ℂ V = charPoly ℂ W := by
  refine ⟨fun ⟨e⟩ ↦ charPoly_congr e, fun hcp ↦ ?_⟩
  let B := Module.finrank ℂ V
  let mult : Fin (B + 1) → ℕ :=
    fun m ↦ cartanMult ℂ V ((m : ℕ) : ℤ) - cartanMult ℂ V (((m : ℕ) + 2 : ℕ) : ℤ)
  obtain ⟨eV⟩ := nonempty_lieModuleEquiv_directSum_of_le (U := V) (B := B) le_rfl
    (mult := mult) (fun _ ↦ rfl)
  obtain ⟨eW⟩ := nonempty_lieModuleEquiv_directSum_of_le (U := W) (B := B)
    (finrank_eq_of_charPoly_eq hcp).symm.le (mult := mult) (fun m ↦ by
      simp only [mult, cartanMult_eq_of_charPoly_eq hcp])
  exact ⟨eV.trans eW.symm⟩

/-- **Polynomial-to-representation theorem ** for explicit representations:
two finite-dimensional representations $\varphi$ and $\psi$ intertwine if and only if
`charPolyRep φ = charPolyRep ψ`. -/
theorem exists_intertwining_iff_charPolyRep_eq
    {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ψ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) :
    (∃ e : V ≃ₗ[ℂ] W, ∀ x v, e (φ x v) = ψ x (e v)) ↔ charPolyRep φ = charPolyRep ψ := by
  refine ⟨fun ⟨e, he⟩ ↦ charPolyRep_congr e he, fun hcp ↦ ?_⟩
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) W := LieRingModule.compLieHom W ψ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) W := LieModule.compLieHom W ψ
  rw [← charPoly_compLieHom φ, ← charPoly_compLieHom ψ] at hcp
  obtain ⟨e⟩ := nonempty_lieModuleEquiv_iff_charPoly_eq.mpr hcp
  exact ⟨e.toLinearEquiv, fun x v ↦ e.map_lie x v⟩

end MultiplicityRecovery

/-! ### Characterization of Realizable Characteristic Polynomials & Non-Vacuity Benchmark -/

section Realizability

/-- **Characterization of realizable characteristic polynomials** (Section 4 corollary):
a polynomial $f \in \mathbb{C}[z_0, z_1, z_2, z_3]$ is the characteristic polynomial of a
finite-dimensional $\mathfrak{sl}(2, \mathbb{C})$-module if and only if
$f = z_0^{d_0} \prod_{n=1}^{N} (z_0^2 - n^2 (z_1^2 + z_2 z_3))^{d_n}$ for some $N \in \mathbb{N}$
and non-increasing even/odd-stride sequence $d_{n+2} \le d_n$. -/
theorem mem_range_charPoly_iff (f : MvPolynomial (Fin 4) ℂ) :
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (_ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V)
      (_ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V),
      charPoly ℂ V = f) ↔
      ∃ (N : ℕ) (d : ℕ → ℕ), (∀ n : ℕ, d (n + 2) ≤ d n) ∧
        f = MvPolynomial.X 0 ^ d 0 * ∏ n ∈ Finset.Icc 1 N,
          (MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((n : ℂ) ^ 2) *
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^ d n := by
  constructor
  · rintro ⟨V, _, _, _, _, _, rfl⟩
    obtain ⟨N, hN⟩ := exists_nat_lt_forall_cartanMult_eq_zero (K := ℂ) (V := V)
    refine ⟨N, fun n ↦ cartanMult ℂ V n, fun n ↦ cartanMult_add_two_le V n,
      charPoly_eq_prod_Icc fun n hn ↦ hN n (by exact_mod_cast hn)⟩
  · rintro ⟨N, d, hd, rfl⟩
    let d' : ℕ → ℕ := fun n ↦ if n ≤ N then d n else 0
    have hd'_le : ∀ n : ℕ, d' (n + 2) ≤ d' n := fun n ↦ by
      by_cases h2 : n + 2 ≤ N
      · have hn : n ≤ N := by omega
        simp only [d', ite_eq_left h2, ite_eq_left hn]
        exact hd n
      · simp only [d', ite_eq_right h2, Nat.zero_le]
    have hd'_zero : ∀ n : ℕ, N < n → d' n = 0 := fun n hn ↦ by
      simp [d', Nat.not_le.mpr hn]
    let mult : Fin (N + 1) → ℕ := fun m ↦ d' (m : ℕ) - d' ((m : ℕ) + 2)
    let V : Type := ⨁ q : Σ m : Fin (N + 1), Fin (mult m), TauCeti.Sl2Std ℂ (q.1 : ℕ)
    have hsum_V : ∀ z : ℤ, cartanMult ℂ V z =
        ∑ m : Fin (N + 1), mult m * cartanMult ℂ (TauCeti.Sl2Std ℂ (m : ℕ)) z := fun z ↦ by
      dsimp only [V]
      rw [cartanMult_directSum, finsum_eq_sum_of_fintype,
        Fintype.sum_sigma' (ι := Fin (N + 1)) (α := fun m ↦ Fin (mult m))
          (fun m _ ↦ cartanMult ℂ (TauCeti.Sl2Std ℂ (m : ℕ)) z)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hV_step : ∀ n : ℕ, n ≤ N →
        cartanMult ℂ V (n : ℤ) =
          (d' n - d' (n + 2)) + cartanMult ℂ V ((n + 2 : ℕ) : ℤ) := by
      intro n hn
      rw [hsum_V (n : ℤ), hsum_V ((n + 2 : ℕ) : ℤ)]
      have hid : ∀ m : Fin (N + 1),
          mult m * cartanMult ℂ (TauCeti.Sl2Std ℂ (m : ℕ)) (n : ℤ) =
            (if (m : ℕ) = n then mult m else 0) +
              mult m * cartanMult ℂ (TauCeti.Sl2Std ℂ (m : ℕ)) ((n + 2 : ℕ) : ℤ) := fun m ↦ by
        rw [cartanMult_sl2Std_eq_ite_add_two (m : ℕ) n, mul_add]
        congr 1
        split_ifs <;> simp
      simp_rw [hid, Finset.sum_add_distrib]
      congr 1
      let m₀ : Fin (N + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
      rw [Finset.sum_eq_single m₀]
      · simp [m₀, mult]
      · intro m _ hm
        simp [show (m : ℕ) ≠ n from fun h ↦ hm (Fin.ext h)]
      · intro hnot
        exact absurd (Finset.mem_univ m₀) hnot
    have hV_gt : ∀ n : ℕ, N < n → cartanMult ℂ V (n : ℤ) = 0 := by
      intro n hn
      dsimp only [V]
      rw [cartanMult_directSum, finsum_eq_sum_of_fintype]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [cartanMult_sl2Std_nat]
      have hlt : (q.1 : ℕ) < n := lt_of_le_of_lt (Nat.le_of_lt_succ q.1.isLt) hn
      exact ite_eq_right fun h ↦ by omega
    have hV_eq : ∀ k n : ℕ, N + 1 - n ≤ k → cartanMult ℂ V (n : ℤ) = d' n := by
      intro k
      induction k with
      | zero =>
        intro n hk
        rw [hV_gt n (by omega), hd'_zero n (by omega)]
      | succ k ih =>
        intro n hk
        by_cases hgt : N < n
        · rw [hV_gt n hgt, hd'_zero n hgt]
        · rw [hV_step n (Nat.le_of_not_lt hgt), ih (n + 2) (by omega),
            Nat.sub_add_cancel (hd'_le n)]
    have hV_all : ∀ n : ℕ, cartanMult ℂ V (n : ℤ) = d' n :=
      fun n ↦ hV_eq (N + 1) n (Nat.sub_le _ _)
    refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [charPoly_eq_prod_Icc (N := N) (fun n hn ↦ by rw [hV_all n, hd'_zero n hn])]
    have h0 : cartanMult ℂ V 0 = d 0 := by
      simpa [d'] using hV_all 0
    rw [h0]
    congr 1
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [hV_all n]
    simp [d', hn.2]

/-- **Characterization of realizable characteristic polynomials** for explicit representations
$\varphi : \mathfrak{sl}(2, \mathbb{C}) \to \mathfrak{gl}(V)$. -/
theorem mem_range_charPolyRep_iff (f : MvPolynomial (Fin 4) ℂ) :
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V), charPolyRep φ = f) ↔
      ∃ (N : ℕ) (d : ℕ → ℕ), (∀ n : ℕ, d (n + 2) ≤ d n) ∧
        f = MvPolynomial.X 0 ^ d 0 * ∏ n ∈ Finset.Icc 1 N,
          (MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((n : ℂ) ^ 2) *
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^ d n := by
  rw [← mem_range_charPoly_iff]
  constructor
  · rintro ⟨V, _, _, _, φ, hφ⟩
    let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
    let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
    refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [charPoly_compLieHom φ, hφ]
  · rintro ⟨V, _, _, _, _, _, hV⟩
    rw [charPoly_def] at hV
    exact ⟨V, inferInstance, inferInstance, inferInstance,
      LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V, hV⟩

/-- **Intended-domain non-vacuity benchmark** on the $6$-dimensional reducible module
$M = (\mathrm{Sl2Std}_2 \times \mathrm{Sl2Std}_1) \times \mathrm{Sl2Std}_0$: verifies its
dimension $6$, characteristic polynomial $z_0^2 (z_0^2 - (z_1^2 + z_2 z_3))
(z_0^2 - 4(z_1^2 + z_2 z_3))$, Cartan multiplicities $(d_0, d_1, d_2, d_3) = (2, 1, 1, 0)$,
deterministic recovery via `polyCartanMult`, numerical evaluation at $(3, 0, 1, 1)$, and
non-isomorphism to the $6$-dimensional irreducible `TauCeti.Sl2Std ℂ 5`. -/
theorem charPoly_decomposition_benchmark :
    let M := (TauCeti.Sl2Std ℂ 2 × TauCeti.Sl2Std ℂ 1) × TauCeti.Sl2Std ℂ 0
    Module.finrank ℂ M = 6 ∧
      charPoly ℂ M =
        MvPolynomial.X 0 ^ 2 *
          (MvPolynomial.X 0 ^ 2 -
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) *
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C 4 *
              (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ∧
      (cartanMult ℂ M 0 = 2 ∧ cartanMult ℂ M 1 = 1 ∧
        cartanMult ℂ M 2 = 1 ∧ cartanMult ℂ M 3 = 0) ∧
      (polyCartanMult (charPoly ℂ M) 0 = 2 ∧
        polyCartanMult (charPoly ℂ M) 1 = 1 ∧
        polyCartanMult (charPoly ℂ M) (-1) = 1 ∧
        polyCartanMult (charPoly ℂ M) 2 = 1) ∧
      MvPolynomial.eval ![(3 : ℂ), 0, 1, 1] (charPoly ℂ M) = 360 ∧
      ¬ Nonempty (M ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ TauCeti.Sl2Std ℂ 5) := by
  intro M
  have hdim : Module.finrank ℂ M = 6 := by
    simp only [M, Module.finrank_prod, TauCeti.Sl2Std.finrank_eq]
  have hcp : charPoly ℂ M =
      MvPolynomial.X 0 ^ 2 *
        (MvPolynomial.X 0 ^ 2 -
          (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) *
        (MvPolynomial.X 0 ^ 2 -
          MvPolynomial.C 4 *
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) := by
    simp only [M, charPoly_prod, charPoly_sl2Std_zero, charPoly_sl2Std_one,
      charPoly_sl2Std_of_dvd_two (by decide : 2 ∣ 2)]
    simp only [Nat.reduceDiv, Finset.Icc_self, Finset.prod_singleton, Nat.cast_one,
      one_pow, mul_one]
    ring
  have hcm0 : cartanMult ℂ M 0 = 2 := by
    simp only [M, cartanMult_prod, cartanMult_sl2Std]; norm_num
  have hcm1 : cartanMult ℂ M 1 = 1 := by
    simp only [M, cartanMult_prod, cartanMult_sl2Std]; norm_num
  have hcm2 : cartanMult ℂ M 2 = 1 := by
    simp only [M, cartanMult_prod, cartanMult_sl2Std]; norm_num
  have hcm3 : cartanMult ℂ M 3 = 0 := by
    simp only [M, cartanMult_prod, cartanMult_sl2Std]; norm_num
  have hev : MvPolynomial.eval ![(3 : ℂ), 0, 1, 1] (charPoly ℂ M) = 360 := by
    rw [hcp]; norm_num
  have hne : ¬ Nonempty (M ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ TauCeti.Sl2Std ℂ 5) := by
    intro h
    have hcm := cartanMult_eq_of_charPoly_eq (nonempty_lieModuleEquiv_iff_charPoly_eq.mp h) 0
    have h5 : cartanMult ℂ (TauCeti.Sl2Std ℂ 5) 0 = 0 := by
      rw [cartanMult_sl2Std]; norm_num
    omega
  exact ⟨hdim, hcp, ⟨hcm0, hcm1, hcm2, hcm3⟩,
    ⟨by rw [polyCartanMult_charPoly, hcm0],
     by rw [polyCartanMult_charPoly, hcm1],
     by rw [polyCartanMult_charPoly, cartanMult_neg, hcm1],
     by rw [polyCartanMult_charPoly, hcm2]⟩,
    hev, hne⟩

end Realizability

end LieAlgebra.Sl2Charpoly
