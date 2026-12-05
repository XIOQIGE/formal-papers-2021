module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, "$p$-adic dynamical systems
   of the function $a x^{-2}$", arXiv:2101.05750 (v1), https://arxiv.org/abs/2101.05750.
   Original paper copyright (c) 2021 U. A. Rozikov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Padics.Complex

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Preliminaries for $p$-Adic Dynamical Systems of $a x^{-2}$

This module formalizes the $p$-adic norm preliminaries, core rational map $f(x) = a / x^2$,
roots of unity, canonical cube roots, fixed points, explicit $n$-fold iteration formula,
pairwise fixed-point distances, and invariant sphere subsets from Sections 1 and 2 of
U. A. Rozikov, *"$p$-adic dynamical systems of the function $a x^{-2}$"*, arXiv:2101.05750v1,
under standard Lean axioms.

## Main declarations

* `PadicComplex.norm_p_eq_inv`, `PadicComplex.norm_two`, `PadicComplex.norm_three`,
  `PadicComplex.norm_add_eq_max_of_ne`: basic norm identities and ultrametric equality on `ℂ_[p]`.
* `Padic.norm_two_add_le_half_of_norm_eq`, `Rat.padicNorm_two_add_le_half_of_eq`,
  `PadicComplex.exists_norm_eq_and_norm_add_eq_one_two`: the $2$-adic equal-norm halving bound on
  `ℚ_[2]` and `ℚ`, together with a cube-root-of-unity witness in `ℂ_[2]` showing why the halving
  bound does not extend to `ℂ_[2]`.
* `PadicComplex.invSqMap`, `PadicComplex.scaleRadius`: the map $f(x) = a / x^2$ on `ℂ_[p]` and its
  invariant sphere radius $\alpha = |a|_p^{1/3}$.
* `PadicComplex.nthRootUnity`, `PadicComplex.theta3`, `PadicComplex.cubeRoot`,
  `PadicComplex.fixedPt`: enumeration of $n$-th and cube roots of unity in `ℂ_[p]`, a canonical
  cube root coherent with `ℚ_[p]`, and the three nonzero fixed points $x_k = \theta_{k, 3} a^{1/3}$,
  together with derivatives at nonzero points and fixed points.
* `PadicComplex.iterate_invSqMap`, `PadicComplex.norm_iterate_invSqMap`,
  `PadicComplex.norm_sub_of_pow_three_eq`, `PadicComplex.norm_fixedPt_sub_fixedPt`: explicit
  formulas for $f^n(x)$, $|f^n(x)|_p$, and $|x_i - x_j|_p$.
* `PadicComplex.sphereShell`, `PadicComplex.sphereBall`, `PadicComplex.equidistantLocus`: the
  subsets $\mathcal{S}_{\rho, t}$, $\mathcal{V}_{\rho, t}$, and $\mathcal{U}_\alpha$ of the
  invariant sphere $S_\alpha(0)$.

## Source correspondence

* Section 1 ($p$-adic norm properties 1–3.2): `PadicComplex.norm_p_eq_inv`,
  `PadicComplex.norm_two`, `PadicComplex.norm_three`, `PadicComplex.norm_add_eq_max_of_ne`,
  `Padic.norm_two_add_le_half_of_norm_eq`, `Rat.padicNorm_two_add_le_half_of_eq`,
  `PadicComplex.exists_norm_eq_and_norm_add_eq_one_two`.
* Equation ``: `PadicComplex.invSqMap`.
* Equation `` and fixed-point derivatives: `PadicComplex.scaleRadius`,
  `PadicComplex.nthRootUnity`, `PadicComplex.theta3`, `PadicComplex.cubeRoot`,
  `PadicComplex.fixedPt`, `PadicComplex.hasDerivAt_invSqMap`, `PadicComplex.deriv_invSqMap`,
  `PadicComplex.deriv_invSqMap_fixedPt`, `PadicComplex.norm_deriv_invSqMap_fixedPt`.
* `` (explicit $n$-fold iterate): `PadicComplex.three_dvd_one_sub_neg_two_pow`,
  `PadicComplex.iterate_invSqMap`, `PadicComplex.iterate_invSqMap_eq_of_pow_three`,
  `PadicComplex.iterate_invSqMap_ne_zero`.
* Equation `` (norm of $n$-fold iterate): `PadicComplex.norm_iterate_invSqMap`,
  `PadicComplex.norm_iterate_invSqMap_div`.
* Equation `` (pairwise distance between fixed points):
  `PadicComplex.norm_sub_of_pow_three_eq`, `PadicComplex.norm_fixedPt_sub_fixedPt`.
* Section 2.2 sphere subsets ($\mathcal{S}_{\rho, t}$, $\mathcal{V}_{\rho, t}$,
  $\mathcal{U}_\alpha$): `PadicComplex.sphereShell`, `PadicComplex.sphereBall`,
  `PadicComplex.equidistantLocus`, `PadicComplex.iUnion_sphereShell_eq_sphereBall`,
  `PadicComplex.ball_subset_sphere_of_le`, `PadicComplex.sphereBall_eq_ball_of_le`,
  `PadicComplex.sphereShell_eq_sphere_of_lt`,
  `PadicComplex.mem_equidistantLocus_iff_forall_pow_three`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_05750

/-! ### Section 1: $p$-adic norm preliminaries -/

namespace PadicComplex

section NormPreliminaries

/-- The $p$-adic norm of the prime `p` in `ℂ_[p]` is `p⁻¹`. -/
theorem norm_p_eq_inv (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have hcast : ((p : ℚ_[p]) : ℂ_[p]) = (p : ℂ_[p]) := by norm_cast
  rw [← hcast, _root_.PadicComplex.norm_extends', Padic.norm_p]

/-- The $p$-adic norm of `2` in `ℂ_[p]` equals `2⁻¹` when `p = 2` and `1` otherwise. -/
theorem norm_two (p : ℕ) [Fact p.Prime] : ‖(2 : ℂ_[p])‖ = if p = 2 then 2⁻¹ else 1 := by
  split_ifs with hp
  · subst hp
    simpa using norm_p_eq_inv 2
  · have hcast : (((2 : ℕ) : ℚ_[p]) : ℂ_[p]) = (2 : ℂ_[p]) :=
      map_ofNat (algebraMap ℚ_[p] ℂ_[p]) 2
    rw [← hcast, _root_.PadicComplex.norm_extends', Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes Fact.out Nat.prime_two).mpr hp

/-- The $p$-adic norm of `3` in `ℂ_[p]` equals `3⁻¹` when `p = 3` and `1` otherwise. -/
theorem norm_three (p : ℕ) [Fact p.Prime] : ‖(3 : ℂ_[p])‖ = if p = 3 then 3⁻¹ else 1 := by
  split_ifs with hp
  · subst hp
    simpa using norm_p_eq_inv 3
  · have hcast : (((3 : ℕ) : ℚ_[p]) : ℂ_[p]) = (3 : ℂ_[p]) :=
      map_ofNat (algebraMap ℚ_[p] ℂ_[p]) 3
    rw [← hcast, _root_.PadicComplex.norm_extends', Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes Fact.out Nat.prime_three).mpr hp

/-- Strong ultrametric equality on `ℂ_[p]`: elements of distinct norms satisfy
`‖x + y‖ = max ‖x‖ ‖y‖`. -/
theorem norm_add_eq_max_of_ne {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]} (h : ‖x‖ ≠ ‖y‖) :
    ‖x + y‖ = max ‖x‖ ‖y‖ :=
  IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h

/-- In `ℂ_[2]`, a primitive cube root of unity `ω` satisfies `ω ^ 2 + ω + 1 = 0`,
`‖(1 : ℂ_[2])‖ = ‖ω‖`, `‖ω‖ = 1`, and `‖1 + ω‖ = 1`, showing that the $2$-adic equal-norm
halving inequality `‖x + y‖ ≤ (1 / 2) * ‖x‖` on `ℚ` and `ℚ_[2]` does not hold in `ℂ_[2]`. -/
theorem exists_norm_eq_and_norm_add_eq_one_two :
    ∃ ω : ℂ_[2], ω ^ 2 + ω + 1 = 0 ∧ ‖(1 : ℂ_[2])‖ = ‖ω‖ ∧ ‖ω‖ = 1 ∧ ‖1 + ω‖ = 1 := by
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[2] 3
  have hsum : ω ^ 2 + ω + 1 = 0 := by
    have hgeom := hω.geom_sum_eq_zero (by decide : 1 < 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hgeom
    linear_combination hgeom
  have hnorm : ‖ω‖ = 1 := by
    refine (pow_left_inj₀ (norm_nonneg ω) zero_le_one (by decide : 3 ≠ 0)).mp ?_
    rw [← norm_pow, hω.pow_eq_one, norm_one, one_pow]
  have hadd : ‖1 + ω‖ = 1 := by
    have heq : 1 + ω = -ω ^ 2 := by linear_combination hsum
    rw [heq, norm_neg, norm_pow, hnorm, one_pow]
  exact ⟨ω, hsum, by rw [norm_one, hnorm], hnorm, hadd⟩

end NormPreliminaries

end PadicComplex

namespace Padic

/-- On `ℚ_[2]`, any two elements of equal $2$-adic norm satisfy `‖x + y‖ ≤ (1 / 2) * ‖x‖`. -/
theorem norm_two_add_le_half_of_norm_eq {x y : ℚ_[2]} (h : ‖x‖ = ‖y‖) :
    ‖x + y‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · have hy : y = 0 := norm_eq_zero.mp (by simpa using h.symm)
    simp [hy]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : ℚ_[2] := y / x
    have hu : ‖u‖ = 1 := by rw [norm_div, ← h, div_self hnorm_pos.ne']
    let z : ℤ_[2] := ⟨u, hu.le⟩
    have hrepr_ne : z.zmodRepr ≠ 0 :=
      (PadicInt.norm_natCast_zmodRepr_eq_one_iff_ne z).mp
        (PadicInt.norm_natCast_zmodRepr_eq_one_iff.mpr hu)
    have hrepr_lt : z.zmodRepr < 2 := z.zmodRepr_lt_p
    have hrepr : z.zmodRepr = 1 := by omega
    have hsub : ‖u - 1‖ < 1 := by
      have hlt := z.norm_sub_zmodRepr_lt_one
      rwa [hrepr, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, Nat.cast_one] at hlt
    have hadd_lt : ‖1 + u‖ < (2 : ℝ) ^ (0 : ℤ) := by
      rw [show 1 + u = (u - 1) + 2 by ring, zpow_zero]
      refine (Padic.nonarchimedean _ _).trans_lt (max_lt hsub ?_)
      simpa using Padic.norm_p_lt_one (p := 2)
    have hadd_le : ‖1 + u‖ ≤ 1 / 2 := by
      have hle := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (1 + u) 0).mp hadd_lt
      norm_num at hle
      exact hle
    have hxy : x + y = x * (1 + u) := by dsimp only [u]; field_simp
    rw [hxy, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hadd_le hnorm_pos.le

end Padic

namespace Rat

/-- On `ℚ`, any two rationals of equal $2$-adic norm satisfy
`padicNorm 2 (x + y) ≤ (1 / 2) * padicNorm 2 x`. -/
theorem padicNorm_two_add_le_half_of_eq {x y : ℚ} (h : padicNorm 2 x = padicNorm 2 y) :
    padicNorm 2 (x + y) ≤ (1 / 2 : ℚ) * padicNorm 2 x := by
  have hpadic : ‖(x : ℚ_[2])‖ = ‖(y : ℚ_[2])‖ := by simp [h]
  have hle := Padic.norm_two_add_le_half_of_norm_eq hpadic
  rw [← Rat.cast_add, Padic.eq_padicNorm, Padic.eq_padicNorm] at hle
  have hcast : ((padicNorm 2 (x + y) : ℚ) : ℝ) ≤ (((1 / 2 : ℚ) * padicNorm 2 x : ℚ) : ℝ) := by
    push_cast
    exact hle
  exact Rat.cast_le.mp hcast

end Rat

/-! ### Section 2: Core map, scale radius, roots of unity, cube roots, and fixed points -/

namespace PadicComplex

section InvSqMap

variable {p : ℕ} [Fact p.Prime]

/-- The rational map $f(x) = a / x^2$ on `ℂ_[p]`. -/
noncomputable def invSqMap (a x : ℂ_[p]) : ℂ_[p] := a / x ^ 2

/-- Function-level unfolding of `invSqMap a`. -/
theorem invSqMap_def (a : ℂ_[p]) : invSqMap a = fun x ↦ a / x ^ 2 := rfl

@[simp, grind =]
theorem invSqMap_apply (a x : ℂ_[p]) : invSqMap a x = a / x ^ 2 := rfl

/-- For nonzero `a` and `x`, `invSqMap a x` is nonzero. -/
theorem invSqMap_ne_zero {a x : ℂ_[p]} (ha : a ≠ 0) (hx : x ≠ 0) : invSqMap a x ≠ 0 :=
  div_ne_zero ha (pow_ne_zero 2 hx)

end InvSqMap

section ScaleRadius

variable {p : ℕ} [Fact p.Prime]

/-- The invariant sphere radius $\alpha = |a|_p^{1/3}$ associated with parameter `a : ℂ_[p]`. -/
noncomputable def scaleRadius (a : ℂ_[p]) : ℝ := ‖a‖ ^ ((1 : ℝ) / 3)

/-- Unfolding equation for `scaleRadius`. -/
theorem scaleRadius_def (a : ℂ_[p]) : scaleRadius a = ‖a‖ ^ ((1 : ℝ) / 3) := rfl

/-- The scale radius `scaleRadius a` is always nonnegative. -/
theorem scaleRadius_nonneg (a : ℂ_[p]) : 0 ≤ scaleRadius a :=
  Real.rpow_nonneg (norm_nonneg a) _

/-- For nonzero `a : ℂ_[p]`, `scaleRadius a` is strictly positive. -/
theorem scaleRadius_pos {a : ℂ_[p]} (ha : a ≠ 0) : 0 < scaleRadius a :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _

@[simp]
theorem scaleRadius_zero : scaleRadius (0 : ℂ_[p]) = 0 := by
  rw [scaleRadius_def, norm_zero, Real.zero_rpow (by positivity)]

/-- Cubing `scaleRadius a` recovers `‖a‖`. -/
theorem scaleRadius_pow_three (a : ℂ_[p]) : (scaleRadius a) ^ 3 = ‖a‖ := by
  rw [scaleRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg a)]
  norm_num

/-- An element `x : ℂ_[p]` has norm `scaleRadius a` if and only if `‖x‖ ^ 3 = ‖a‖`. -/
theorem norm_eq_scaleRadius_iff {a x : ℂ_[p]} : ‖x‖ = scaleRadius a ↔ ‖x‖ ^ 3 = ‖a‖ := by
  rw [← scaleRadius_pow_three a,
    pow_left_inj₀ (norm_nonneg x) (scaleRadius_nonneg a) (by decide : 3 ≠ 0)]

end ScaleRadius

section RootsOfUnity

/-- Enumeration of the `n`-th roots of unity in `ℂ_[p]` indexed by `Fin n`, with index `0` mapped
to `1`. -/
noncomputable def nthRootUnity (p n : ℕ) [Fact p.Prime] [NeZero n] : Fin n → ℂ_[p] := by
  classical
  exact
    if h : ∃ f : Fin n → ℂ_[p],
        f 0 = 1 ∧ Function.Injective f ∧ Set.range f = {z : ℂ_[p] | z ^ n = 1}
    then h.choose
    else fun _ ↦ 1

section NthRootUnityAPI

variable {p n : ℕ} [Fact p.Prime] [NeZero n]

private lemma exists_nthRootUnity_spec :
    ∃ f : Fin n → ℂ_[p],
      f 0 = 1 ∧ Function.Injective f ∧ Set.range f = {z : ℂ_[p] | z ^ n = 1} := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] n
  refine ⟨fun j ↦ ζ ^ (j : ℕ), pow_zero ζ, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext
      (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt)) hij)
  · ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, fun hz ↦ let ⟨i, hi, hzi⟩ := hζ.eq_pow_of_pow_eq_one hz; ⟨⟨i, hi⟩, hzi⟩⟩
    rintro ⟨j, rfl⟩
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

private lemma nthRootUnity_spec :
    nthRootUnity p n 0 = 1 ∧ Function.Injective (nthRootUnity p n) ∧
      Set.range (nthRootUnity p n) = {z : ℂ_[p] | z ^ n = 1} := by
  classical
  have h := exists_nthRootUnity_spec (p := p) (n := n)
  have heq : nthRootUnity p n = h.choose := dite_eq_left h
  rw [heq]
  exact h.choose_spec

@[simp, grind =]
theorem nthRootUnity_zero : nthRootUnity p n 0 = 1 := nthRootUnity_spec.1

/-- The enumeration `nthRootUnity p n : Fin n → ℂ_[p]` is injective. -/
theorem nthRootUnity_injective : Function.Injective (nthRootUnity p n) := nthRootUnity_spec.2.1

/-- The range of `nthRootUnity p n` is the full set of solutions to `z ^ n = 1` in `ℂ_[p]`. -/
theorem range_nthRootUnity : Set.range (nthRootUnity p n) = {z : ℂ_[p] | z ^ n = 1} :=
  nthRootUnity_spec.2.2

@[simp, grind =]
theorem nthRootUnity_pow (j : Fin n) : (nthRootUnity p n j) ^ n = 1 := by
  have hmem : nthRootUnity p n j ∈ Set.range (nthRootUnity p n) := ⟨j, rfl⟩
  rwa [range_nthRootUnity] at hmem

/-- Every `n`-th root of unity in `ℂ_[p]` is nonzero. -/
theorem nthRootUnity_ne_zero (j : Fin n) : nthRootUnity p n j ≠ 0 := by
  intro h0
  have hpow := nthRootUnity_pow (p := p) j
  rw [h0, zero_pow (NeZero.ne n)] at hpow
  exact zero_ne_one hpow

@[simp, grind =]
theorem norm_nthRootUnity (j : Fin n) : ‖nthRootUnity p n j‖ = 1 := by
  refine (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne n)).mp ?_
  rw [← norm_pow, nthRootUnity_pow, norm_one, one_pow]

end NthRootUnityAPI

/-- Enumeration of the three cube roots of unity in `ℂ_[p]`, with `theta3 p 0 = 1`. -/
noncomputable def theta3 (p : ℕ) [Fact p.Prime] : Fin 3 → ℂ_[p] := nthRootUnity p 3

section Theta3API

variable {p : ℕ} [Fact p.Prime]

/-- Unfolding equation for `theta3`. -/
theorem theta3_def : theta3 p = nthRootUnity p 3 := rfl

@[simp]
theorem theta3_zero : theta3 p 0 = 1 := nthRootUnity_zero

@[simp]
theorem theta3_pow_three (k : Fin 3) : (theta3 p k) ^ 3 = 1 := nthRootUnity_pow k

/-- Every cube root of unity `theta3 p k` is nonzero. -/
theorem theta3_ne_zero (k : Fin 3) : theta3 p k ≠ 0 := nthRootUnity_ne_zero k

@[simp, grind =]
theorem norm_theta3 (k : Fin 3) : ‖theta3 p k‖ = 1 := norm_nthRootUnity k

/-- The three cube roots of unity `theta3 p : Fin 3 → ℂ_[p]` are pairwise distinct. -/
theorem theta3_injective : Function.Injective (theta3 p) := nthRootUnity_injective

/-- The range of `theta3 p` is the set of cube roots of unity `{z : ℂ_[p] | z ^ 3 = 1}`. -/
theorem range_theta3 : Set.range (theta3 p) = {z : ℂ_[p] | z ^ 3 = 1} := range_nthRootUnity

/-- Any two distinct cube roots of unity `u = theta3 p i` and `v = theta3 p j` satisfy
`u ^ 2 + u * v + v ^ 2 = 0`. -/
theorem theta3_sq_add_mul_add_sq_eq_zero {i j : Fin 3} (hij : i ≠ j) :
    (theta3 p i) ^ 2 + theta3 p i * theta3 p j + (theta3 p j) ^ 2 = 0 := by
  have hne : theta3 p i - theta3 p j ≠ 0 := sub_ne_zero.mpr (theta3_injective.ne hij)
  have hmul :
      (theta3 p i - theta3 p j) *
        ((theta3 p i) ^ 2 + theta3 p i * theta3 p j + (theta3 p j) ^ 2) = 0 := by
    rw [show (theta3 p i - theta3 p j) *
        ((theta3 p i) ^ 2 + theta3 p i * theta3 p j + (theta3 p j) ^ 2) =
      (theta3 p i) ^ 3 - (theta3 p j) ^ 3 by ring, theta3_pow_three, theta3_pow_three, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- The sum of the three cube roots of unity in `ℂ_[p]` vanishes. -/
theorem sum_theta3_eq_zero : ∑ k : Fin 3, theta3 p k = 0 := by
  have hquad := theta3_sq_add_mul_add_sq_eq_zero (p := p) (by decide : (1 : Fin 3) ≠ 0)
  rw [theta3_zero, mul_one, one_pow] at hquad
  have hpow : ((theta3 p 1) ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, theta3_pow_three, one_pow]
  have hmem : (theta3 p 1) ^ 2 ∈ Set.range (theta3 p) := by rwa [range_theta3]
  obtain ⟨k, hk⟩ := hmem
  have hk0 : k ≠ 0 := fun h0 ↦ (by decide : (1 : Fin 3) ≠ 0) <| theta3_injective (p := p) <| by
    rw [h0, theta3_zero] at hk
    rw [theta3_zero, ← theta3_pow_three (p := p) 1]
    linear_combination theta3 p 1 * hk
  have hk1 : k ≠ 1 := fun h1 ↦ (by decide : (1 : Fin 3) ≠ 0) <| theta3_injective (p := p) <| by
    rw [h1] at hk
    rw [theta3_zero]
    exact mul_right_cancel₀ (theta3_ne_zero 1) (by linear_combination -hk)
  have hk2 : k = 2 := by omega
  subst hk2
  rw [Fin.sum_univ_three, theta3_zero, hk]
  linear_combination hquad

end Theta3API

end RootsOfUnity

section CubeRootAndFixedPts

variable {p : ℕ} [Fact p.Prime]

private lemma padic_coe_eq_algebraMap (x : ℚ_[p]) : (x : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] x := rfl

/-- Canonical cube root of `a : ℂ_[p]`, chosen coherently with `ℚ_[p]` so that `cubeRoot 0 = 0` and
`cubeRoot a` lies in the image of `ℚ_[p]` whenever `a` admits a cube root in `ℚ_[p]`. -/
noncomputable def cubeRoot (a : ℂ_[p]) : ℂ_[p] := by
  classical
  exact if a = 0 then 0
    else if hq : ∃ c₀ : ℚ_[p], (c₀ : ℂ_[p]) ^ 3 = a then (hq.choose : ℂ_[p])
    else (IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 3)).choose

@[simp]
theorem cubeRoot_zero : cubeRoot (0 : ℂ_[p]) = 0 := by simp [cubeRoot]

@[simp, grind =]
theorem cubeRoot_pow_three (a : ℂ_[p]) : (cubeRoot a) ^ 3 = a := by
  classical
  dsimp only [cubeRoot]
  split_ifs with ha hq
  · subst ha
    exact zero_pow (by decide : 3 ≠ 0)
  · exact hq.choose_spec
  · exact (IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 3)).choose_spec

/-- For nonzero `a : ℂ_[p]`, `cubeRoot a` is nonzero. -/
theorem cubeRoot_ne_zero {a : ℂ_[p]} (ha : a ≠ 0) : cubeRoot a ≠ 0 :=
  fun h0 ↦ ha (by rw [← cubeRoot_pow_three a, h0, zero_pow (by decide : 3 ≠ 0)])

@[simp, grind =]
theorem norm_cubeRoot (a : ℂ_[p]) : ‖cubeRoot a‖ = scaleRadius a :=
  norm_eq_scaleRadius_iff.mpr (by rw [← norm_pow, cubeRoot_pow_three])

/-- Coherence of `cubeRoot` with `ℚ_[p]`: if `a₀ : ℚ_[p]` has a cube root in `ℚ_[p]`, then
`cubeRoot (a₀ : ℂ_[p])` is the image of a cube root `c₀ : ℚ_[p]` of `a₀`. -/
theorem cubeRoot_mem_range_padic_of_exists {a₀ : ℚ_[p]} (hc : ∃ c₀ : ℚ_[p], c₀ ^ 3 = a₀) :
    ∃ c₀ : ℚ_[p], cubeRoot (a₀ : ℂ_[p]) = (c₀ : ℂ_[p]) ∧ c₀ ^ 3 = a₀ := by
  classical
  obtain rfl | ha₀ := eq_or_ne a₀ 0
  · refine ⟨0, ?_, zero_pow (by decide : 3 ≠ 0)⟩
    rw [padic_coe_eq_algebraMap, map_zero, cubeRoot_zero]
  · have ha_ne : ((a₀ : ℚ_[p]) : ℂ_[p]) ≠ 0 := by
      rw [padic_coe_eq_algebraMap]
      exact (map_ne_zero (algebraMap ℚ_[p] ℂ_[p])).mpr ha₀
    have hq : ∃ c₀ : ℚ_[p], (c₀ : ℂ_[p]) ^ 3 = (a₀ : ℂ_[p]) := by
      obtain ⟨c₁, hc₁⟩ := hc
      refine ⟨c₁, ?_⟩
      rw [padic_coe_eq_algebraMap, padic_coe_eq_algebraMap, ← map_pow, hc₁]
    refine ⟨hq.choose, ?_, ?_⟩
    · simp [cubeRoot, ha_ne, hq]
    · apply (algebraMap ℚ_[p] ℂ_[p]).injective
      rw [map_pow, ← padic_coe_eq_algebraMap, ← padic_coe_eq_algebraMap]
      exact hq.choose_spec

/-- The three fixed-point candidates $x_k = \theta_{k, 3} a^{1/3}$ (`k : Fin 3`) of `invSqMap a`. -/
noncomputable def fixedPt (a : ℂ_[p]) (k : Fin 3) : ℂ_[p] := theta3 p k * cubeRoot a

/-- Unfolding equation for `fixedPt`. -/
theorem fixedPt_def (a : ℂ_[p]) (k : Fin 3) : fixedPt a k = theta3 p k * cubeRoot a := rfl

@[simp]
theorem fixedPt_zero_idx (a : ℂ_[p]) : fixedPt a 0 = cubeRoot a := by
  rw [fixedPt_def, theta3_zero, one_mul]

@[simp, grind =]
theorem fixedPt_pow_three (a : ℂ_[p]) (k : Fin 3) : (fixedPt a k) ^ 3 = a := by
  rw [fixedPt_def, mul_pow, theta3_pow_three, one_mul, cubeRoot_pow_three]

/-- For nonzero `a : ℂ_[p]`, each `fixedPt a k` is nonzero. -/
theorem fixedPt_ne_zero {a : ℂ_[p]} (ha : a ≠ 0) (k : Fin 3) : fixedPt a k ≠ 0 :=
  mul_ne_zero (theta3_ne_zero k) (cubeRoot_ne_zero ha)

/-- A nonzero point `x : ℂ_[p]` is a fixed point of `invSqMap a` if and only if `x ^ 3 = a`. -/
theorem isFixedPt_invSqMap_iff {a x : ℂ_[p]} (hx : x ≠ 0) :
    Function.IsFixedPt (invSqMap a) x ↔ x ^ 3 = a := by
  rw [Function.IsFixedPt, invSqMap_apply, div_eq_iff (pow_ne_zero 2 hx)]
  constructor <;> intro h <;> linear_combination h.symm

/-- For nonzero `a : ℂ_[p]`, each `fixedPt a k` is a fixed point of `invSqMap a`. -/
theorem isFixedPt_fixedPt {a : ℂ_[p]} (ha : a ≠ 0) (k : Fin 3) :
    Function.IsFixedPt (invSqMap a) (fixedPt a k) :=
  (isFixedPt_invSqMap_iff (fixedPt_ne_zero ha k)).mpr (fixedPt_pow_three a k)

/-- Evaluating `invSqMap a` at `fixedPt a k` (`a ≠ 0`) returns `fixedPt a k`. -/
@[grind =]
theorem invSqMap_fixedPt {a : ℂ_[p]} (ha : a ≠ 0) (k : Fin 3) :
    invSqMap a (fixedPt a k) = fixedPt a k :=
  isFixedPt_fixedPt ha k

@[simp, grind =]
theorem div_fixedPt_sq {a : ℂ_[p]} (ha : a ≠ 0) (k : Fin 3) :
    a / (fixedPt a k) ^ 2 = fixedPt a k :=
  isFixedPt_fixedPt ha k

/-- For nonzero `a : ℂ_[p]`, the three fixed points `fixedPt a : Fin 3 → ℂ_[p]` are distinct. -/
theorem fixedPt_injective {a : ℂ_[p]} (ha : a ≠ 0) : Function.Injective (fixedPt a) := by
  intro i j hij
  rw [fixedPt_def, fixedPt_def] at hij
  exact theta3_injective (mul_right_cancel₀ (cubeRoot_ne_zero ha) hij)

/-- For nonzero `a : ℂ_[p]`, the range of `fixedPt a` is the set of all cube roots of `a`. -/
theorem range_fixedPt {a : ℂ_[p]} (ha : a ≠ 0) :
    Set.range (fixedPt a) = {x : ℂ_[p] | x ^ 3 = a} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ fixedPt_pow_three a k, fun hx ↦ ?_⟩
  have hdiv : (x / cubeRoot a) ^ 3 = 1 := by rw [div_pow, hx, cubeRoot_pow_three, div_self ha]
  have hmem : x / cubeRoot a ∈ Set.range (theta3 p) := by rwa [range_theta3]
  obtain ⟨k, hk⟩ := hmem
  exact ⟨k, by rw [fixedPt_def, hk, div_mul_cancel₀ _ (cubeRoot_ne_zero ha)]⟩

/-- For nonzero `a : ℂ_[p]`, the nonzero fixed points of `invSqMap a` are precisely the range of
`fixedPt a`. -/
theorem setOf_isFixedPt_invSqMap {a : ℂ_[p]} (ha : a ≠ 0) :
    {x : ℂ_[p] | x ≠ 0 ∧ Function.IsFixedPt (invSqMap a) x} = Set.range (fixedPt a) := by
  rw [range_fixedPt ha]
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx0, hfix⟩ ↦ (isFixedPt_invSqMap_iff hx0).mp hfix, fun hx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h0 ↦ ha (by rw [← hx, h0, zero_pow (by decide : 3 ≠ 0)])
  exact ⟨hx0, (isFixedPt_invSqMap_iff hx0).mpr hx⟩

/-- For nonzero `a : ℂ_[p]`, `invSqMap a` has exactly `3` nonzero fixed points in `ℂ_[p]`. -/
theorem card_fixedPts_invSqMap {a : ℂ_[p]} (ha : a ≠ 0) :
    Nat.card {x : ℂ_[p] // x ≠ 0 ∧ Function.IsFixedPt (invSqMap a) x} = 3 := by
  change Nat.card ({x : ℂ_[p] | x ≠ 0 ∧ Function.IsFixedPt (invSqMap a) x} : Set ℂ_[p]) = 3
  rw [setOf_isFixedPt_invSqMap ha]
  exact (Nat.card_congr (Equiv.ofInjective (fixedPt a) (fixedPt_injective ha)).symm).trans
    (Nat.card_fin 3)

@[simp, grind =]
theorem norm_fixedPt (a : ℂ_[p]) (k : Fin 3) : ‖fixedPt a k‖ = scaleRadius a := by
  rw [fixedPt_def, norm_mul, norm_theta3, one_mul, norm_cubeRoot]

/-- Every fixed point `fixedPt a k` lies on the sphere `Metric.sphere 0 (scaleRadius a)`. -/
theorem fixedPt_mem_sphere (a : ℂ_[p]) (k : Fin 3) :
    fixedPt a k ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) := by simp

end CubeRootAndFixedPts

section Derivative

variable {p : ℕ} [Fact p.Prime]

/-- At any nonzero `x : ℂ_[p]`, `invSqMap a` has derivative `-2 * a / x ^ 3`. -/
theorem hasDerivAt_invSqMap {a x : ℂ_[p]} (hx : x ≠ 0) :
    HasDerivAt (invSqMap a) (-2 * a / x ^ 3) x := by
  have hraw : HasDerivAt (invSqMap a)
      ((0 * x ^ 2 - a * ((2 : ℕ) * x ^ (2 - 1) * 1)) / (x ^ 2) ^ 2) x :=
    (hasDerivAt_const x a).div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx)
  refine hraw.congr_deriv ?_
  push_cast
  field_simp [hx]
  ring

/-- Formula for `deriv (invSqMap a) x` at `x ≠ 0`. -/
theorem deriv_invSqMap {a x : ℂ_[p]} (hx : x ≠ 0) : deriv (invSqMap a) x = -2 * a / x ^ 3 :=
  (hasDerivAt_invSqMap hx).deriv

/-- Multiplicative form `f'(x) = (-2 / x) * f(x)` of the derivative at `x ≠ 0`. -/
theorem deriv_invSqMap_eq_mul {a x : ℂ_[p]} (hx : x ≠ 0) :
    deriv (invSqMap a) x = (-2 / x) * invSqMap a x := by
  rw [deriv_invSqMap hx, invSqMap_apply]
  field_simp [hx]

/-- At any solution of `x ^ 3 = a` with `a ≠ 0`, the derivative of `invSqMap a` is `-2`. -/
theorem deriv_invSqMap_of_pow_three_eq {a x : ℂ_[p]} (ha : a ≠ 0) (hx : x ^ 3 = a) :
    deriv (invSqMap a) x = -2 := by
  have hx0 : x ≠ 0 := fun h0 ↦ ha (by rw [← hx, h0, zero_pow (by decide : 3 ≠ 0)])
  rw [deriv_invSqMap hx0, hx, mul_div_cancel_right₀ _ ha]

@[simp]
theorem deriv_invSqMap_fixedPt {a : ℂ_[p]} (ha : a ≠ 0) (k : Fin 3) :
    deriv (invSqMap a) (fixedPt a k) = -2 :=
  deriv_invSqMap_of_pow_three_eq ha (fixedPt_pow_three a k)

/-- The $p$-adic norm of `deriv (invSqMap a) (fixedPt a k)` is `2⁻¹` for `p = 2` and `1` for odd
primes `p`, showing that fixed points are attracting for `p = 2` and indifferent for `p ≥ 3`. -/
theorem norm_deriv_invSqMap_fixedPt {a : ℂ_[p]} (ha : a ≠ 0) (k : Fin 3) :
    ‖deriv (invSqMap a) (fixedPt a k)‖ = if p = 2 then 2⁻¹ else 1 := by
  rw [deriv_invSqMap_fixedPt ha k, norm_neg, norm_two]

end Derivative

/-! ### Explicit iteration formula, norm of iterates, fixed-point distances, and sphere subsets -/

section IterationAndDistances

/-- For every `n : ℕ`, `1 - (-2 : ℤ) ^ n` is divisible by `3`. -/
theorem three_dvd_one_sub_neg_two_pow (n : ℕ) : (3 : ℤ) ∣ 1 - (-2 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨1 - 2 * k, ?_⟩
    rw [pow_succ]
    linear_combination -2 * hk

private lemma ediv_three_one_sub_neg_two_pow_succ (n : ℕ) :
    (1 - (-2 : ℤ) ^ (n + 1)) / 3 = (1 - (-2 : ℤ) ^ n) / 3 + (-2 : ℤ) ^ n := by
  obtain ⟨k, hk⟩ := three_dvd_one_sub_neg_two_pow n
  have hsucc : 1 - (-2 : ℤ) ^ (n + 1) = 3 * (k + (-2 : ℤ) ^ n) := by
    rw [pow_succ]
    linear_combination hk
  rw [hk, hsucc, Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0),
    Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]

variable {p : ℕ} [Fact p.Prime]

/-- Explicit closed-form formula for the $n$-fold iterate of `invSqMap a` on `ℂ_[p] \ {0}`:
`(invSqMap a)^[n] x = a ^ ((1 - (-2) ^ n) / 3) * x ^ ((-2) ^ n)`. -/
theorem iterate_invSqMap {a x : ℂ_[p]} (ha : a ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    (invSqMap a)^[n] x = a ^ ((1 - (-2 : ℤ) ^ n) / 3) * x ^ ((-2 : ℤ) ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (invSqMap_ne_zero ha hx), invSqMap_apply, div_zpow,
      div_eq_mul_inv, ← mul_assoc, ← zpow_add₀ ha, ediv_three_one_sub_neg_two_pow_succ]
    congr 1
    rw [← zpow_natCast x 2, ← zpow_mul, ← zpow_neg, pow_succ]
    congr 1
    ring

/-- Cube-root form of the $n$-fold iterate: whenever `c ^ 3 = a` with `a ≠ 0` and `x ≠ 0`,
`(invSqMap a)^[n] x = c ^ (1 - (-2) ^ n) * x ^ ((-2) ^ n)`. -/
theorem iterate_invSqMap_eq_of_pow_three {a c x : ℂ_[p]} (ha : a ≠ 0) (hc : c ^ 3 = a)
    (hx : x ≠ 0) (n : ℕ) :
    (invSqMap a)^[n] x = c ^ (1 - (-2 : ℤ) ^ n) * x ^ ((-2 : ℤ) ^ n) := by
  rw [iterate_invSqMap ha hx n, ← hc, ← zpow_natCast c 3, ← zpow_mul]
  congr 2
  exact Int.mul_ediv_cancel' (three_dvd_one_sub_neg_two_pow n)

/-- Every iterate `(invSqMap a)^[n] x` of a nonzero point `x` for `a ≠ 0` remains nonzero. -/
theorem iterate_invSqMap_ne_zero {a x : ℂ_[p]} (ha : a ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    (invSqMap a)^[n] x ≠ 0 := by
  rw [iterate_invSqMap ha hx n]
  exact mul_ne_zero (zpow_ne_zero _ ha) (zpow_ne_zero _ hx)

/-- Norm of the $n$-fold iterate on the sphere `Metric.sphere 0 r` (`r > 0`):
`‖(invSqMap a)^[n] x‖ = (scaleRadius a) ^ (1 - (-2) ^ n) * r ^ ((-2) ^ n)`. -/
theorem norm_iterate_invSqMap {a x : ℂ_[p]} {r : ℝ} (ha : a ≠ 0) (hr : 0 < r)
    (hx : x ∈ Metric.sphere (0 : ℂ_[p]) r) (n : ℕ) :
    ‖(invSqMap a)^[n] x‖ = (scaleRadius a) ^ (1 - (-2 : ℤ) ^ n) * r ^ ((-2 : ℤ) ^ n) := by
  have hnorm : ‖x‖ = r := by simpa using hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ hr.ne')
  rw [iterate_invSqMap_eq_of_pow_three ha (cubeRoot_pow_three a) hx0 n,
    norm_mul, norm_zpow, norm_zpow, norm_cubeRoot, hnorm]

/-- Ratio form of the norm of the $n$-fold iterate for `a ≠ 0` and `x ≠ 0`:
`‖(invSqMap a)^[n] x‖ = scaleRadius a * (‖x‖ / scaleRadius a) ^ ((-2) ^ n)`. -/
theorem norm_iterate_invSqMap_div {a x : ℂ_[p]} (ha : a ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    ‖(invSqMap a)^[n] x‖ = scaleRadius a * (‖x‖ / scaleRadius a) ^ ((-2 : ℤ) ^ n) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hα : (scaleRadius a) ≠ 0 := (scaleRadius_pos ha).ne'
  rw [norm_iterate_invSqMap ha hr (by simp) n, zpow_sub₀ hα, zpow_one, div_zpow,
    div_eq_mul_inv, mul_assoc, mul_comm ((scaleRadius a ^ ((-2 : ℤ) ^ n))⁻¹), ← div_eq_mul_inv]

/-- Any two distinct cube roots `x ≠ y` of `a` in `ℂ_[p]` have distance `scaleRadius a / √3` when
`p = 3` and `scaleRadius a` when `p ≠ 3`. -/
theorem norm_sub_of_pow_three_eq {a x y : ℂ_[p]} (hx : x ^ 3 = a) (hy : y ^ 3 = a)
    (hxy : x ≠ y) :
    ‖x - y‖ = if p = 3 then scaleRadius a / Real.sqrt 3 else scaleRadius a := by
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hquad : x ^ 2 + x * y + y ^ 2 = 0 := by
    have hmul : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by
      calc
        (x - y) * (x ^ 2 + x * y + y ^ 2) = x ^ 3 - y ^ 3 := by ring
        _ = a - a := by rw [hx, hy]
        _ = 0 := sub_self a
    exact (mul_eq_zero.mp hmul).resolve_left hsub_ne
  have hsq : (x - y) ^ 2 = -3 * x * y := by
    linear_combination hquad
  have hnorm_x : ‖x‖ = scaleRadius a :=
    norm_eq_scaleRadius_iff.mpr (by rw [← norm_pow, hx])
  have hnorm_y : ‖y‖ = scaleRadius a :=
    norm_eq_scaleRadius_iff.mpr (by rw [← norm_pow, hy])
  have hnorm_sq : ‖x - y‖ ^ 2 = ‖(3 : ℂ_[p])‖ * (scaleRadius a) ^ 2 := by
    calc
      ‖x - y‖ ^ 2 = ‖(x - y) ^ 2‖ := (norm_pow _ 2).symm
      _ = ‖-3 * x * y‖ := by rw [hsq]
      _ = ‖(3 : ℂ_[p])‖ * ‖x‖ * ‖y‖ := by rw [norm_mul, norm_mul, norm_neg]
      _ = ‖(3 : ℂ_[p])‖ * (scaleRadius a) ^ 2 := by rw [hnorm_x, hnorm_y]; ring
  rw [norm_three p] at hnorm_sq
  split_ifs with hp3
  · simp only [hp3, ↓reduceIte] at hnorm_sq
    have hrhs_nonneg : 0 ≤ scaleRadius a / Real.sqrt 3 :=
      div_nonneg (scaleRadius_nonneg a) (Real.sqrt_nonneg 3)
    refine (sq_eq_sq₀ (norm_nonneg _) hrhs_nonneg).mp ?_
    rw [hnorm_sq, div_pow, Real.sq_sqrt (by positivity)]
    ring
  · simp only [hp3, ↓reduceIte, one_mul] at hnorm_sq
    exact (sq_eq_sq₀ (norm_nonneg _) (scaleRadius_nonneg a)).mp hnorm_sq

/-- Pairwise distance between distinct fixed points `fixedPt a i` and `fixedPt a j` (`a ≠ 0`). -/
theorem norm_fixedPt_sub_fixedPt {a : ℂ_[p]} (ha : a ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    ‖fixedPt a i - fixedPt a j‖ =
      if p = 3 then scaleRadius a / Real.sqrt 3 else scaleRadius a :=
  norm_sub_of_pow_three_eq (fixedPt_pow_three a i) (fixedPt_pow_three a j)
    ((fixedPt_injective ha).ne hij)

end IterationAndDistances

section SphereSubsets

variable {p : ℕ} [Fact p.Prime]

/-- The sphere shell $\mathcal{S}_{\rho, t} = S_\alpha(0) \cap S_\rho(t)$ inside the invariant
sphere of radius `scaleRadius a`. -/
noncomputable def sphereShell (a : ℂ_[p]) (ρ : ℝ) (t : ℂ_[p]) : Set ℂ_[p] :=
  Metric.sphere (0 : ℂ_[p]) (scaleRadius a) ∩ Metric.sphere t ρ

/-- Unfolding equation for `sphereShell`. -/
theorem sphereShell_def (a : ℂ_[p]) (ρ : ℝ) (t : ℂ_[p]) :
    sphereShell a ρ t = Metric.sphere (0 : ℂ_[p]) (scaleRadius a) ∩ Metric.sphere t ρ := rfl

@[simp, grind =]
theorem mem_sphereShell_iff {a : ℂ_[p]} {ρ : ℝ} {t x : ℂ_[p]} :
    x ∈ sphereShell a ρ t ↔ ‖x‖ = scaleRadius a ∧ ‖x - t‖ = ρ := by
  simp [sphereShell]

/-- The relative open ball $\mathcal{V}_{\rho, t} = S_\alpha(0) \cap U_\rho(t)$ inside the
invariant sphere of radius `scaleRadius a`. -/
noncomputable def sphereBall (a : ℂ_[p]) (ρ : ℝ) (t : ℂ_[p]) : Set ℂ_[p] :=
  Metric.sphere (0 : ℂ_[p]) (scaleRadius a) ∩ Metric.ball t ρ

/-- Unfolding equation for `sphereBall`. -/
theorem sphereBall_def (a : ℂ_[p]) (ρ : ℝ) (t : ℂ_[p]) :
    sphereBall a ρ t = Metric.sphere (0 : ℂ_[p]) (scaleRadius a) ∩ Metric.ball t ρ := rfl

@[simp, grind =]
theorem mem_sphereBall_iff {a : ℂ_[p]} {ρ : ℝ} {t x : ℂ_[p]} :
    x ∈ sphereBall a ρ t ↔ ‖x‖ = scaleRadius a ∧ ‖x - t‖ < ρ := by
  simp [sphereBall, dist_eq_norm]

/-- The equidistant locus
$\mathcal{U}_\alpha = \{x \in S_\alpha(0) : |x - x_k|_p = \alpha \text{ for all } k\}$ inside the
invariant sphere of radius `scaleRadius a`. -/
noncomputable def equidistantLocus (a : ℂ_[p]) : Set ℂ_[p] :=
  {x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) | ∀ k : Fin 3, ‖x - fixedPt a k‖ = scaleRadius a}

/-- Unfolding equation for `equidistantLocus`. -/
theorem equidistantLocus_def (a : ℂ_[p]) :
    equidistantLocus a =
      {x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) |
        ∀ k : Fin 3, ‖x - fixedPt a k‖ = scaleRadius a} := rfl

@[simp, grind =]
theorem mem_equidistantLocus_iff {a x : ℂ_[p]} :
    x ∈ equidistantLocus a ↔
      ‖x‖ = scaleRadius a ∧ ∀ k : Fin 3, ‖x - fixedPt a k‖ = scaleRadius a := by
  simp [equidistantLocus]

/-- Decomposition $\bigcup_{0 \le r < \rho} \mathcal{S}_{r, t} = \mathcal{V}_{\rho, t}$ of
`sphereBall` into concentric `sphereShell`s. -/
theorem iUnion_sphereShell_eq_sphereBall (a : ℂ_[p]) (ρ : ℝ) (t : ℂ_[p]) :
    (⋃ r ∈ Set.Ico (0 : ℝ) ρ, sphereShell a r t) = sphereBall a ρ t := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ico, mem_sphereShell_iff, mem_sphereBall_iff]
  exact ⟨fun ⟨r, ⟨_, hrρ⟩, hx, hxt⟩ ↦ ⟨hx, hxt ▸ hrρ⟩,
    fun ⟨hx, hxt⟩ ↦ ⟨‖x - t‖, ⟨norm_nonneg _, hxt⟩, hx, rfl⟩⟩

/-- Ultrametric inclusion: every open ball of radius `r ≤ scaleRadius a` centered at a point `t`
with `‖t‖ = scaleRadius a` is contained in `Metric.sphere 0 (scaleRadius a)`. -/
theorem ball_subset_sphere_of_le {a t : ℂ_[p]} {r : ℝ} (ht : ‖t‖ = scaleRadius a)
    (hr : r ≤ scaleRadius a) :
    Metric.ball t r ⊆ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hlt : ‖x - t‖ < ‖t‖ := hx.trans_le (hr.trans_eq ht.symm)
  have hnorm : ‖x‖ = scaleRadius a := by
    calc
      ‖x‖ = ‖(x - t) + t‖ := by rw [sub_add_cancel]
      _ = max ‖x - t‖ ‖t‖ := norm_add_eq_max_of_ne hlt.ne
      _ = ‖t‖ := max_eq_right hlt.le
      _ = scaleRadius a := ht
  simpa using hnorm

/-- When `‖t‖ = scaleRadius a` and `r ≤ scaleRadius a`, the relative ball `sphereBall a r t`
coincides with the ambient open ball `Metric.ball t r`. -/
theorem sphereBall_eq_ball_of_le {a t : ℂ_[p]} {r : ℝ} (ht : ‖t‖ = scaleRadius a)
    (hr : r ≤ scaleRadius a) :
    sphereBall a r t = Metric.ball t r :=
  (Set.inter_eq_right.mpr (ball_subset_sphere_of_le ht hr))

/-- When `‖t‖ = scaleRadius a` and `ρ < scaleRadius a`, the relative shell `sphereShell a ρ t`
coincides with the ambient sphere `Metric.sphere t ρ`. -/
theorem sphereShell_eq_sphere_of_lt {a t : ℂ_[p]} {ρ : ℝ} (ht : ‖t‖ = scaleRadius a)
    (hρ : ρ < scaleRadius a) :
    sphereShell a ρ t = Metric.sphere t ρ := by
  refine Set.inter_eq_right.mpr fun x hx ↦ ball_subset_sphere_of_le ht le_rfl ?_
  rw [Metric.mem_ball]
  exact (Metric.mem_sphere.mp hx).trans_lt hρ

/-- Intrinsic characterization of `equidistantLocus a` (`a ≠ 0`) independent of the enumeration of
fixed points: `x ∈ equidistantLocus a` iff `x ∈ Metric.sphere 0 (scaleRadius a)` and
`‖x - z‖ = scaleRadius a` for every cube root `z` of `a`. -/
theorem mem_equidistantLocus_iff_forall_pow_three {a x : ℂ_[p]} (ha : a ≠ 0) :
    x ∈ equidistantLocus a ↔
      x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) ∧
        ∀ z : ℂ_[p], z ^ 3 = a → ‖x - z‖ = scaleRadius a := by
  rw [equidistantLocus_def, Set.mem_sep_iff]
  refine and_congr_right' ⟨fun hk z hz ↦ ?_, fun hz k ↦ hz (fixedPt a k) (fixedPt_pow_three a k)⟩
  have hmem : z ∈ Set.range (fixedPt a) := by rwa [range_fixedPt ha]
  obtain ⟨k, rfl⟩ := hmem
  exact hk k

end SphereSubsets

end PadicComplex

end Papers.arxiv_2101_05750
