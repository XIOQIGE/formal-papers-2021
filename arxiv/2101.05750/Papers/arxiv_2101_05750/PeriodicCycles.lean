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

public import Papers.arxiv_2101_05750.AnalyticSiegel
public import Papers.arxiv_2101_05750.Preliminaries

import PaperLib.NumberTheory.Padics.UnitTorsionDelta
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Periodic Points and $m$-Cycle Dynamics of $a x^{-2}$ on $\mathbb{C}_p$

This module formalizes the periodic-point classification on $\mathcal{U}_\alpha$, root-of-unity
counts in $\mathbb{Q}_p$, periodic multipliers, iterated derivatives of $f^m$, and $m$-cycle basins
and Siegel disks from Section 2.2 of U. A. Rozikov, *"$p$-adic dynamical systems of the function
$a x^{-2}$"*, arXiv:2101.05750v1, under standard Lean axioms.

## Main declarations

* `PadicComplex.IsEquidistantPeriodicPt`, `PadicComplex.isPeriodicPt_invSqMap_two_iff`,
  `PadicComplex.not_isEquidistantPeriodicPt_two`: equidistant periodic points and $m = 2$ emptiness.
* `PadicComplex.periodRootOrder`, `PadicComplex.admissibleRootIndices`, `PadicComplex.periodicSol`,
  `PadicComplex.isEquidistantPeriodicPt_iff_exists_periodicSol`,
  `PadicComplex.setOf_isEquidistantPeriodicPt_eq_image`,
  `PadicComplex.periodicSol_injective`: root-of-unity parametrization of periodic solutions.
* `PadicComplex.mem_equidistantLocus_of_isPeriodicPt_two`,
  `PadicComplex.admissibleRootIndices_two_nonempty`, `PadicComplex.card_rootsOfUnity_padic_eq_gcd`,
  `PadicComplex.card_equidistantPeriodicPts_padic_31_four`: $2$-adic equidistance, $\gcd(k, p - 1)$
  roots in $\mathbb{Q}_p$, and the $p = 31, m = 4$ example.
* `PadicComplex.deriv_iterate_invSqMap_of_isPeriodicPt`,
  `PadicComplex.isAttractiveFixedPt_iterate_of_isEquidistantPeriodicPt_two`,
  `PadicComplex.isIndifferentFixedPt_iterate_of_isEquidistantPeriodicPt_of_three_le`: multipliers.
* `PadicComplex.norm_iteratedDeriv_div_factorial_iterate_invSqMap`,
  `PadicComplex.errata_thm_four_odd_binomial_counterexample`,
  `PadicComplex.isAttractor_iterate_invSqMap_two`,
  `PadicComplex.ball_subset_basin_iterate_invSqMap_two`,
  `PadicComplex.isSiegelDiskRadiusOn_iterate_invSqMap_of_three_le`,
  `PadicComplex.maxSiegelDisk_iterate_invSqMap_eq_ball_of_three_le`,
  `PadicComplex.exists_nonFixed_periodicCycle_attractor_two`,
  `PadicComplex.exists_nonFixed_periodicCycle_siegelDisk_31`,
  `PadicComplex.periodicCycle_dynamics_main`: $m$-cycle theorems and witnesses.

## Source correspondence

* `` and $m = 2$: `PadicComplex.IsEquidistantPeriodicPt`,
  `PadicComplex.norm_eq_scaleRadius_of_isPeriodicPt`,
  `PadicComplex.isEquidistantPeriodicPt_iff_mem_equidistantLocus`,
  `PadicComplex.isPeriodicPt_invSqMap_two_iff`, `PadicComplex.not_isEquidistantPeriodicPt_two`,
  `PadicComplex.setOf_isEquidistantPeriodicPt_two_eq_empty`.
* ``: `PadicComplex.periodRootOrder`, `PadicComplex.periodRootUnity`,
  `PadicComplex.admissibleRootIndices`, `PadicComplex.periodicSol`,
  `PadicComplex.isEquidistantPeriodicPt_iff_exists_periodicSol`,
  `PadicComplex.setOf_isEquidistantPeriodicPt_eq_image`,
  `PadicComplex.periodicSol_injective`,
  `PadicComplex.isEquidistantPeriodicPt_iff_exists_root_of_unity`.
* $M_m \ne \emptyset$ and $\mathbb{Q}_p$ roots:
  `PadicComplex.mem_equidistantLocus_of_isPeriodicPt_two`,
  `PadicComplex.isEquidistantPeriodicPt_two_iff`, `PadicComplex.admissibleRootIndices_two_nonempty`,
  `PadicComplex.card_rootsOfUnity_padic_eq_gcd`, `PadicComplex.norm_sub_eq_one_of_pow_eq_one_padic`,
  `PadicComplex.card_cube_roots_padic_31`, `PadicComplex.card_fifteenth_roots_padic_31`,
  `PadicComplex.card_non_cube_fifteenth_roots_padic_31`,
  `PadicComplex.card_equidistantPeriodicPts_padic_31_four`,
  `PadicComplex.admissibleRootIndices_31_four_nonempty`.
* ``: `PadicComplex.hasDerivAt_iterate_invSqMap`,
  `PadicComplex.deriv_iterate_invSqMap_of_isPeriodicPt`,
  `PadicComplex.norm_deriv_iterate_invSqMap_of_isPeriodicPt`,
  `PadicComplex.isAttractiveFixedPt_iterate_of_isPeriodicPt_two`,
  `PadicComplex.isAttractiveFixedPt_iterate_of_isEquidistantPeriodicPt_two`,
  `PadicComplex.isIndifferentFixedPt_iterate_of_isPeriodicPt_of_three_le`,
  `PadicComplex.isIndifferentFixedPt_iterate_of_isEquidistantPeriodicPt_of_three_le`.
* $m$-cycles: `PadicComplex.isBallAnalyticOn_iterate_invSqMap`,
  `PadicComplex.iteratedDeriv_iterate_invSqMap`, `PadicComplex.isAttractor_iterate_invSqMap_two`,
  `PadicComplex.norm_iteratedDeriv_div_factorial_iterate_invSqMap`,
  `PadicComplex.isAttractorOn_iterate_invSqMap_two`,
  `PadicComplex.ball_subset_basinOn_iterate_invSqMap_two`,
  `PadicComplex.ball_subset_basin_iterate_invSqMap_two`,
  `PadicComplex.isSiegelDiskRadiusOn_iterate_invSqMap_of_three_le`,
  `PadicComplex.isSiegelDiskRadius_iterate_invSqMap_of_three_le`,
  `PadicComplex.maxSiegelDiskOn_iterate_invSqMap_eq_ball_of_three_le`,
  `PadicComplex.maxSiegelDisk_iterate_invSqMap_eq_ball_of_three_le`,
  `PadicComplex.exists_nonFixed_periodicCycle_attractor_two`,
  `PadicComplex.exists_nonFixed_periodicCycle_siegelDisk_31`,
  `PadicComplex.periodicCycle_dynamics_main`.

## Formalization notes

* Odd-$m$ proof-formula note: the displayed Taylor binomial factor writes
  $\left|\binom{2^m + n}{2^m}\right|_p$ in place of $\left|\binom{2^m + n - 1}{n}\right|_p$
  (`PadicComplex.norm_iteratedDeriv_div_factorial_iterate_invSqMap`); at $p = 2, a = 1, m = 3,
  n = 1$, $|\binom{9}{8}|_2 = 1$ whereas the derivative norm is $|\binom{8}{1}|_2 = 1 / 8 < 1$
  (`PadicComplex.errata_thm_four_odd_binomial_counterexample`). The theorem holds unchanged.
-/
@[expose] public section
open scoped ENNReal Topology

namespace Papers.arxiv_2101_05750

namespace PadicComplex

/-! ### 1. Equidistant periodic-point system and absence of $2$-periodic solutions -/

section EquidistantSystem
variable {p : ℕ} [Fact p.Prime]

/-- A nonzero point `x : ℂ_[p]` is an equidistant `m`-periodic point of `invSqMap a` if
`(invSqMap a)^[m] x = x` and `‖x - fixedPt a k‖ = scaleRadius a` for all `k : Fin 3`. -/
def IsEquidistantPeriodicPt (a : ℂ_[p]) (m : ℕ) (x : ℂ_[p]) : Prop :=
  x ≠ 0 ∧ Function.IsPeriodicPt (invSqMap a) m x ∧ ∀ k : Fin 3, ‖x - fixedPt a k‖ = scaleRadius a

theorem isEquidistantPeriodicPt_def (a : ℂ_[p]) (m : ℕ) (x : ℂ_[p]) :
    IsEquidistantPeriodicPt a m x = (x ≠ 0 ∧ Function.IsPeriodicPt (invSqMap a) m x ∧
      ∀ k : Fin 3, ‖x - fixedPt a k‖ = scaleRadius a) := rfl
@[simp, grind =] theorem isEquidistantPeriodicPt_iff {a : ℂ_[p]} {m : ℕ} {x : ℂ_[p]} :
    IsEquidistantPeriodicPt a m x ↔ x ≠ 0 ∧ Function.IsPeriodicPt (invSqMap a) m x ∧
      ∀ k : Fin 3, ‖x - fixedPt a k‖ = scaleRadius a := Iff.rfl

private lemma neg_two_pow_sub_one_ne_zero {m : ℕ} (hm : 1 ≤ m) : (-2 : ℤ) ^ m - 1 ≠ 0 := fun h ↦ by
  have habs : |(-2 : ℤ) ^ m| = 1 := by rw [sub_eq_zero.mp h]; norm_num
  rw [abs_pow, show |(-2 : ℤ)| = 2 by norm_num] at habs
  linarith [pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hm]
private lemma real_eq_one_of_zpow_eq_one {u : ℝ} (hu : 0 < u) {k : ℤ} (hk : k ≠ 0)
    (hpow : u ^ k = 1) : u = 1 := by
  have hnat : u ^ k.natAbs = 1 := (Int.natAbs_eq k).elim
    (fun h ↦ by rwa [h, zpow_natCast] at hpow)
    (fun h ↦ by rwa [h, zpow_neg, zpow_natCast, inv_eq_one] at hpow)
  exact (pow_left_inj₀ hu.le zero_le_one (Int.natAbs_pos.mpr hk).ne').mp (by rw [hnat, one_pow])

/-- Every nonzero `m`-periodic `x` (`1 ≤ m`, `a ≠ 0`) lies on `‖x‖ = scaleRadius a`. -/
theorem norm_eq_scaleRadius_of_isPeriodicPt {a x : ℂ_[p]} (ha : a ≠ 0) (hx : x ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m x) : ‖x‖ = scaleRadius a := by
  have hα : 0 < scaleRadius a := scaleRadius_pos ha
  have hiter := norm_iterate_invSqMap_div ha hx m; rw [hper.eq] at hiter
  set u : ℝ := ‖x‖ / scaleRadius a; have hu_pos : 0 < u := div_pos (norm_pos_iff.mpr hx) hα
  have hu_eq : u ^ ((-2 : ℤ) ^ m) = u := mul_left_cancel₀ hα.ne' <| by
    rw [← hiter]; exact (mul_div_cancel₀ ‖x‖ hα.ne').symm
  have hzpow : u ^ ((-2 : ℤ) ^ m - 1) = 1 := by
    rw [zpow_sub₀ hu_pos.ne', zpow_one, hu_eq, div_self hu_pos.ne']
  exact (div_eq_one_iff_eq hα.ne').mp
    (real_eq_one_of_zpow_eq_one hu_pos (neg_two_pow_sub_one_ne_zero hm) hzpow)

/-- For `a ≠ 0` and `1 ≤ m`, `IsEquidistantPeriodicPt a m x` iff
`x ∈ equidistantLocus a ∧ Function.IsPeriodicPt (invSqMap a) m x`. -/
theorem isEquidistantPeriodicPt_iff_mem_equidistantLocus {a x : ℂ_[p]} (ha : a ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) : IsEquidistantPeriodicPt a m x ↔
      x ∈ equidistantLocus a ∧ Function.IsPeriodicPt (invSqMap a) m x := by
  rw [isEquidistantPeriodicPt_iff, mem_equidistantLocus_iff]
  exact ⟨fun ⟨hx0, hper, hdist⟩ ↦ ⟨⟨norm_eq_scaleRadius_of_isPeriodicPt ha hx0 hm hper, hdist⟩,
    hper⟩, fun ⟨⟨hnorm, hdist⟩, hper⟩ ↦
      ⟨norm_ne_zero_iff.mp (hnorm ▸ (scaleRadius_pos ha).ne'), hper, hdist⟩⟩

/-- No equidistant `m`-periodic point of `invSqMap a` (`a ≠ 0`) is a fixed point of `invSqMap a`. -/
theorem IsEquidistantPeriodicPt.not_isFixedPt {a x : ℂ_[p]} (ha : a ≠ 0) {m : ℕ}
    (h : IsEquidistantPeriodicPt a m x) : ¬ Function.IsFixedPt (invSqMap a) x := fun hfix ↦ by
  have hmem : x ∈ {z : ℂ_[p] | z ≠ 0 ∧ Function.IsFixedPt (invSqMap a) z} := ⟨h.1, hfix⟩
  rw [setOf_isFixedPt_invSqMap ha] at hmem; obtain ⟨k, rfl⟩ := hmem
  have hd := h.2.2 k; rw [sub_self, norm_zero] at hd; exact (scaleRadius_pos ha).ne hd

/-- For `a ≠ 0` and `x ≠ 0`, `x` is `2`-periodic under `invSqMap a` iff `x` is a fixed point. -/
theorem isPeriodicPt_invSqMap_two_iff {a x : ℂ_[p]} (ha : a ≠ 0) (hx : x ≠ 0) :
    Function.IsPeriodicPt (invSqMap a) 2 x ↔ Function.IsFixedPt (invSqMap a) x := by
  refine ⟨fun hper ↦ ?_, fun hfix ↦ hfix.isPeriodicPt 2⟩
  have hiter : (invSqMap a)^[2] x = x := hper.eq; rw [iterate_invSqMap ha hx 2] at hiter
  norm_num at hiter; have hx4 : x ^ 4 = a * x := by
    rw [show x ^ 4 = a * (a⁻¹ * x ^ 4) by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul], hiter]
  exact (isFixedPt_invSqMap_iff hx).mpr (mul_right_cancel₀ hx (by linear_combination hx4))

/-- For `a ≠ 0`, `invSqMap a` has no equidistant `2`-periodic points in `ℂ_[p]`. -/
theorem not_isEquidistantPeriodicPt_two {a x : ℂ_[p]} (ha : a ≠ 0) :
    ¬ IsEquidistantPeriodicPt a 2 x :=
  fun h ↦ h.not_isFixedPt ha ((isPeriodicPt_invSqMap_two_iff ha h.1).mp h.2.1)

/-- For `a ≠ 0`, the solution set of `IsEquidistantPeriodicPt a 2` in `ℂ_[p]` is empty. -/
theorem setOf_isEquidistantPeriodicPt_two_eq_empty {a : ℂ_[p]} (ha : a ≠ 0) :
    {x : ℂ_[p] | IsEquidistantPeriodicPt a 2 x} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ↦ not_isEquidistantPeriodicPt_two ha
end EquidistantSystem

/-! ### 2. Admissible root-of-unity indices $M_m$ and explicit periodic solutions -/

section PeriodicSolutions
/-- The root-of-unity order $|(-2)^m - 1|$: `2 ^ m - 1` for even `m` and `2 ^ m + 1` for odd `m`. -/
def periodRootOrder (m : ℕ) : ℕ := if Even m then 2 ^ m - 1 else 2 ^ m + 1
theorem periodRootOrder_def (m : ℕ) :
    periodRootOrder m = if Even m then 2 ^ m - 1 else 2 ^ m + 1 := rfl

/-- For `1 ≤ m`, `periodRootOrder m` is strictly positive. -/
theorem periodRootOrder_pos {m : ℕ} (hm : 1 ≤ m) : 0 < periodRootOrder m := by
  rw [periodRootOrder_def]; split_ifs
  · have h2 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm; omega
  · positivity

private lemma neg_two_pow_sub_one_eq_periodRootOrder (m : ℕ) :
    (-2 : ℤ) ^ m - 1 = if Even m then (periodRootOrder m : ℤ) else -(periodRootOrder m : ℤ) := by
  rw [periodRootOrder_def]; split_ifs with hm
  · rw [hm.neg_pow 2, Nat.cast_sub (Nat.one_le_pow m 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
  · rw [(Nat.not_even_iff_odd.mp hm).neg_pow 2, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]; ring

/-- Enumeration of the `(periodRootOrder m)`-th roots of unity in `ℂ_[p]` for `1 ≤ m`. -/
noncomputable def periodRootUnity (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Fin (periodRootOrder m) → ℂ_[p] :=
  @nthRootUnity p (periodRootOrder m) _ ⟨(periodRootOrder_pos hm).ne'⟩
theorem periodRootUnity_def (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    periodRootUnity p m hm = @nthRootUnity p (periodRootOrder m) _ ⟨(periodRootOrder_pos hm).ne'⟩ :=
  rfl
@[simp, grind =] theorem periodRootUnity_pow {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (j : Fin (periodRootOrder m)) : (periodRootUnity p m hm j) ^ periodRootOrder m = 1 :=
  @nthRootUnity_pow p (periodRootOrder m) _ ⟨(periodRootOrder_pos hm).ne'⟩ j
@[simp, grind =] theorem norm_periodRootUnity {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (j : Fin (periodRootOrder m)) : ‖periodRootUnity p m hm j‖ = 1 :=
  @norm_nthRootUnity p (periodRootOrder m) _ ⟨(periodRootOrder_pos hm).ne'⟩ j
private lemma periodRootUnity_ne_zero {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (j : Fin (periodRootOrder m)) : periodRootUnity p m hm j ≠ 0 :=
  @nthRootUnity_ne_zero p (periodRootOrder m) _ ⟨(periodRootOrder_pos hm).ne'⟩ j
private lemma periodRootUnity_injective {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    Function.Injective (periodRootUnity p m hm) :=
  @nthRootUnity_injective p (periodRootOrder m) _ ⟨(periodRootOrder_pos hm).ne'⟩
private lemma range_periodRootUnity {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    Set.range (periodRootUnity p m hm) = {z : ℂ_[p] | z ^ periodRootOrder m = 1} :=
  @range_nthRootUnity p (periodRootOrder m) _ ⟨(periodRootOrder_pos hm).ne'⟩

/-- The set $M_m$ of root-of-unity indices `j : Fin (periodRootOrder m)` at unit $p$-adic distance
from all three cube roots of unity `theta3 p k`. -/
def admissibleRootIndices (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) : Set (Fin (periodRootOrder m)) :=
  {j | ∀ k : Fin 3, ‖theta3 p k - periodRootUnity p m hm j‖ = 1}
theorem admissibleRootIndices_def (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    admissibleRootIndices p m hm = {j | ∀ k : Fin 3, ‖theta3 p k - periodRootUnity p m hm j‖ = 1} :=
  rfl
@[simp, grind =] theorem mem_admissibleRootIndices_iff {p m : ℕ} [Fact p.Prime] {hm : 1 ≤ m}
    {j : Fin (periodRootOrder m)} : j ∈ admissibleRootIndices p m hm ↔
      ∀ k : Fin 3, ‖theta3 p k - periodRootUnity p m hm j‖ = 1 := Iff.rfl

/-- The candidate `m`-periodic point $\hat{x}_j$: `cubeRoot a * periodRootUnity p m hm j` for even
`m`, and `cubeRoot a * (periodRootUnity p m hm j)⁻¹` for odd `m`. -/
noncomputable def periodicSol {p : ℕ} [Fact p.Prime] (a : ℂ_[p]) (m : ℕ) (hm : 1 ≤ m)
    (j : Fin (periodRootOrder m)) : ℂ_[p] :=
  cubeRoot a * if Even m then periodRootUnity p m hm j else (periodRootUnity p m hm j)⁻¹
theorem periodicSol_def {p : ℕ} [Fact p.Prime] (a : ℂ_[p]) (m : ℕ) (hm : 1 ≤ m) :
    periodicSol a m hm = fun j ↦
      cubeRoot a * if Even m then periodRootUnity p m hm j else (periodRootUnity p m hm j)⁻¹ := rfl
@[simp, grind =] theorem periodicSol_apply {p : ℕ} [Fact p.Prime] (a : ℂ_[p]) (m : ℕ) (hm : 1 ≤ m)
    (j : Fin (periodRootOrder m)) : periodicSol a m hm j =
      cubeRoot a * if Even m then periodRootUnity p m hm j else (periodRootUnity p m hm j)⁻¹ := rfl

section PeriodicSolTheorems
variable {p : ℕ} [Fact p.Prime]

private lemma isPeriodicPt_cubeRoot_mul_iff {a t : ℂ_[p]} (ha : a ≠ 0) (ht : t ≠ 0) (m : ℕ) :
    Function.IsPeriodicPt (invSqMap a) m (cubeRoot a * t) ↔ t ^ periodRootOrder m = 1 := by
  have hc : cubeRoot a ≠ 0 := cubeRoot_ne_zero ha
  rw [Function.IsPeriodicPt, Function.IsFixedPt,
    iterate_invSqMap_eq_of_pow_three ha (cubeRoot_pow_three a) (mul_ne_zero hc ht) m, mul_zpow,
    ← mul_assoc, ← zpow_add₀ hc, sub_add_cancel, zpow_one, mul_right_inj' hc,
    ← div_eq_one_iff_eq ht, div_eq_mul_inv, ← zpow_sub_one₀ ht,
    neg_two_pow_sub_one_eq_periodRootOrder m]
  split_ifs
  · rw [zpow_natCast]
  · rw [zpow_neg, zpow_natCast, inv_eq_one]

/-- For `a ≠ 0` and `1 ≤ m`, `periodicSol a m hm` is injective. -/
theorem periodicSol_injective {a : ℂ_[p]} (ha : a ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (periodicSol a m hm) := fun _ _ hij ↦ by
  have heq := mul_left_cancel₀ (cubeRoot_ne_zero ha) hij; split_ifs at heq
  · exact periodRootUnity_injective hm heq
  · exact periodRootUnity_injective hm (inv_injective heq)

private lemma forall_norm_theta3_sub_inv_imp {θ : ℂ_[p]} (hθ : ‖θ‖ = 1)
    (h : ∀ k : Fin 3, ‖theta3 p k - θ‖ = 1) (k : Fin 3) : ‖theta3 p k - θ⁻¹‖ = 1 := by
  have hθ0 : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; exact one_ne_zero)
  have hmem : (theta3 p k)⁻¹ ∈ Set.range (theta3 p) := by rw [range_theta3]; simp [inv_pow]
  obtain ⟨l, hl⟩ := hmem
  have halg : theta3 p k - θ⁻¹ = theta3 p k * θ⁻¹ * (θ - (theta3 p k)⁻¹) := by
    rw [mul_sub, mul_assoc, inv_mul_cancel₀ hθ0, mul_one, mul_comm (theta3 p k) θ⁻¹, mul_assoc,
      mul_inv_cancel₀ (theta3_ne_zero k), mul_one]
  rw [halg, norm_mul, norm_mul, norm_theta3, norm_inv, hθ, inv_one, one_mul, one_mul, norm_sub_rev,
    ← hl]; exact h l
private lemma forall_norm_theta3_sub_inv_eq_one_iff {θ : ℂ_[p]} (hθ : ‖θ‖ = 1) :
    (∀ k : Fin 3, ‖theta3 p k - θ⁻¹‖ = 1) ↔ ∀ k : Fin 3, ‖theta3 p k - θ‖ = 1 :=
  ⟨fun h k ↦ inv_inv θ ▸ forall_norm_theta3_sub_inv_imp (by rw [norm_inv, hθ, inv_one]) h k,
    forall_norm_theta3_sub_inv_imp hθ⟩

/-- Index-free root-of-unity characterization of `IsEquidistantPeriodicPt a m x` (`a ≠ 0`, `1 ≤ m`).
-/
theorem isEquidistantPeriodicPt_iff_exists_root_of_unity {a x : ℂ_[p]} (ha : a ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) : IsEquidistantPeriodicPt a m x ↔ ∃ θ : ℂ_[p], θ ^ periodRootOrder m = 1 ∧
      (∀ k : Fin 3, ‖theta3 p k - θ‖ = 1) ∧ x = cubeRoot a * θ := by
  have hc : cubeRoot a ≠ 0 := cubeRoot_ne_zero ha; have hα : 0 < scaleRadius a := scaleRadius_pos ha
  refine ⟨fun ⟨hx0, hper, hdist⟩ ↦ ⟨x / cubeRoot a,
    (isPeriodicPt_cubeRoot_mul_iff ha (div_ne_zero hx0 hc) m).mp
      ((mul_div_cancel₀ x hc).symm ▸ hper), fun k ↦ ?_, (mul_div_cancel₀ x hc).symm⟩, ?_⟩
  · have hk := hdist k
    rw [show x = cubeRoot a * (x / cubeRoot a) from (mul_div_cancel₀ x hc).symm, fixedPt_def,
      mul_comm (theta3 p k), ← mul_sub, norm_mul, norm_cubeRoot, norm_sub_rev] at hk
    exact mul_left_cancel₀ hα.ne' (hk.trans (mul_one _).symm)
  · rintro ⟨θ, hθ_pow, hθ_dist, rfl⟩
    have hθ0 : θ ≠ 0 := fun h0 ↦
      zero_ne_one (by rw [← hθ_pow, h0, zero_pow (periodRootOrder_pos hm).ne'])
    refine ⟨mul_ne_zero hc hθ0, (isPeriodicPt_cubeRoot_mul_iff ha hθ0 m).mpr hθ_pow, fun k ↦ ?_⟩
    rw [fixedPt_def, mul_comm (theta3 p k), ← mul_sub, norm_mul, norm_cubeRoot, norm_sub_rev,
      hθ_dist k, mul_one]

/-- Characterization of equidistant `m`-periodic points (`a ≠ 0`, `1 ≤ m`) as `periodicSol a m hm j`
with `j ∈ admissibleRootIndices p m hm`. -/
theorem isEquidistantPeriodicPt_iff_exists_periodicSol {a x : ℂ_[p]} (ha : a ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) : IsEquidistantPeriodicPt a m x ↔
      ∃ j ∈ admissibleRootIndices p m hm, x = periodicSol a m hm j := by
  rw [isEquidistantPeriodicPt_iff_exists_root_of_unity ha hm]; constructor
  · rintro ⟨θ, hθ_pow, hθ_dist, rfl⟩; by_cases heven : Even m
    · have hmem : θ ∈ Set.range (periodRootUnity p m hm) := by rwa [range_periodRootUnity]
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, mem_admissibleRootIndices_iff.mpr fun k ↦ hj ▸ hθ_dist k,
        by simp [periodicSol_apply, heven, hj]⟩
    · have hmem : θ⁻¹ ∈ Set.range (periodRootUnity p m hm) := by
        rw [range_periodRootUnity]; simp [inv_pow, hθ_pow]
      obtain ⟨j, hj⟩ := hmem; have hj_inv : (periodRootUnity p m hm j)⁻¹ = θ := by rw [hj, inv_inv]
      refine ⟨j, ?_, by simp [periodicSol_apply, heven, hj_inv]⟩
      rw [mem_admissibleRootIndices_iff,
        ← forall_norm_theta3_sub_inv_eq_one_iff (norm_periodRootUnity hm j)]
      intro k; rw [hj_inv]; exact hθ_dist k
  · rintro ⟨j, hj, rfl⟩; rw [periodicSol_apply]; split_ifs
    · exact ⟨periodRootUnity p m hm j, periodRootUnity_pow hm j,
        mem_admissibleRootIndices_iff.mp hj, rfl⟩
    · exact ⟨(periodRootUnity p m hm j)⁻¹, by rw [inv_pow, periodRootUnity_pow hm j, inv_one],
        (forall_norm_theta3_sub_inv_eq_one_iff (norm_periodRootUnity hm j)).mpr
          (mem_admissibleRootIndices_iff.mp hj), rfl⟩
end PeriodicSolTheorems

/-- Image characterization of the set of equidistant `m`-periodic points (`a ≠ 0`, `1 ≤ m`). -/
theorem setOf_isEquidistantPeriodicPt_eq_image {p : ℕ} [Fact p.Prime] {a : ℂ_[p]}
    (ha : a ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    {x : ℂ_[p] | IsEquidistantPeriodicPt a m x} =
      periodicSol a m hm '' admissibleRootIndices p m hm := by
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_image, isEquidistantPeriodicPt_iff_exists_periodicSol ha hm]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

end PeriodicSolutions

/-! ### 3. Automatic $2$-adic equidistance, $\mathbb{Q}_p$ roots of unity, and $p = 31, m = 4$ -/

section TwoAdicAndPadicRoots

private lemma invSqMap_two_contraction_step {a y : ℂ_[2]} (ha : a ≠ 0) (k : Fin 3)
    (hy_norm : ‖y‖ = scaleRadius a) (hy_lt : ‖y - fixedPt a k‖ < scaleRadius a) :
    ‖invSqMap a y‖ = scaleRadius a ∧ ‖invSqMap a y - fixedPt a k‖ ≤ ‖y - fixedPt a k‖ ∧
      (y ≠ fixedPt a k → ‖invSqMap a y - fixedPt a k‖ < ‖y - fixedPt a k‖) := by
  have hα : 0 < scaleRadius a := scaleRadius_pos ha; have hα_ne : scaleRadius a ≠ 0 := hα.ne'
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (hy_norm ▸ hα_ne)
  have hnorm_inv : ‖invSqMap a y‖ = scaleRadius a := by
    rw [invSqMap_apply, norm_div, ← scaleRadius_pow_three a, norm_pow, hy_norm]; field_simp
  have hdiff : invSqMap a y - fixedPt a k =
      -fixedPt a k * (y - fixedPt a k) * ((y - fixedPt a k) + 2 * fixedPt a k) / y ^ 2 := by
    rw [invSqMap_apply]; nth_rw 1 [← fixedPt_pow_three a k]; field_simp [hy0]; ring
  have hnorm_diff : ‖invSqMap a y - fixedPt a k‖ =
      ‖y - fixedPt a k‖ * (‖(y - fixedPt a k) + 2 * fixedPt a k‖ / scaleRadius a) := by
    rw [hdiff, norm_div, norm_mul, norm_mul, norm_neg, norm_fixedPt, norm_pow, hy_norm]; field_simp
  have hquot_lt : ‖(y - fixedPt a k) + 2 * fixedPt a k‖ / scaleRadius a < 1 :=
    (div_lt_one hα).mpr <| (IsUltrametricDist.norm_add_le_max _ _).trans_lt <| max_lt hy_lt <| by
      rw [norm_mul, norm_two 2, norm_fixedPt]; norm_num; linarith
  exact ⟨hnorm_inv, hnorm_diff ▸ mul_le_of_le_one_right (norm_nonneg _) hquot_lt.le,
    fun hne ↦ hnorm_diff ▸ mul_lt_of_lt_one_right (norm_sub_pos_iff.mpr hne) hquot_lt⟩

/-- On `ℂ_[2]`, every nonzero, non-fixed `m`-periodic point (`1 ≤ m`) of `invSqMap a` (`a ≠ 0`)
belongs to `equidistantLocus a`. -/
theorem mem_equidistantLocus_of_isPeriodicPt_two {a x : ℂ_[2]} (ha : a ≠ 0) (hx0 : x ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m x)
    (hnfix : ¬ Function.IsFixedPt (invSqMap a) x) : x ∈ equidistantLocus a := by
  have hx_norm : ‖x‖ = scaleRadius a := norm_eq_scaleRadius_of_isPeriodicPt ha hx0 hm hper
  rw [mem_equidistantLocus_iff]; refine ⟨hx_norm, fun k ↦ ?_⟩
  have hle : ‖x - fixedPt a k‖ ≤ scaleRadius a := by
    have hmax := IsUltrametricDist.norm_add_le_max x (-fixedPt a k)
    rwa [← sub_eq_add_neg, norm_neg, hx_norm, norm_fixedPt, max_self] at hmax
  refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
  have hstep1 := invSqMap_two_contraction_step ha k hx_norm hlt
  have hlt1 := hstep1.2.2 fun heq ↦ hnfix (heq ▸ isFixedPt_fixedPt ha k)
  have hiter : ∀ j : ℕ, ‖(invSqMap a)^[j + 1] x‖ = scaleRadius a ∧
      ‖(invSqMap a)^[j + 1] x - fixedPt a k‖ ≤ ‖invSqMap a x - fixedPt a k‖ := fun j ↦
    Nat.rec ⟨hstep1.1, le_rfl⟩ (fun j ih ↦ by
      rw [Function.iterate_succ_apply']
      have hnext := invSqMap_two_contraction_step ha k ih.1 (ih.2.trans_lt (hlt1.trans hlt))
      exact ⟨hnext.1, hnext.2.1.trans ih.2⟩) j
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hcontr := (hiter j).2.trans_lt hlt1; rw [hper.eq] at hcontr; exact hcontr.false

/-- On `ℂ_[2]` (`a ≠ 0`, `1 ≤ m`), `IsEquidistantPeriodicPt a m x` iff `x` is a nonzero, non-fixed
`m`-periodic point of `invSqMap a`. -/
theorem isEquidistantPeriodicPt_two_iff {a x : ℂ_[2]} (ha : a ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    IsEquidistantPeriodicPt a m x ↔
      x ≠ 0 ∧ Function.IsPeriodicPt (invSqMap a) m x ∧ ¬ Function.IsFixedPt (invSqMap a) x :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.not_isFixedPt ha⟩, fun ⟨hx0, hper, hnfix⟩ ↦
    (isEquidistantPeriodicPt_iff_mem_equidistantLocus ha hm).mpr
      ⟨mem_equidistantLocus_of_isPeriodicPt_two ha hx0 hm hper hnfix, hper⟩⟩

/-- For `p = 2` and every `m ≥ 3`, `admissibleRootIndices 2 m` is nonempty. -/
theorem admissibleRootIndices_two_nonempty {m : ℕ} (hm : 3 ≤ m) :
    (admissibleRootIndices 2 m (by omega)).Nonempty := by
  have hm1 : 1 ≤ m := by omega
  have hex : ∃ j : Fin (periodRootOrder m), (periodRootUnity 2 m hm1 j) ^ 3 ≠ 1 := by
    by_contra hall; push Not at hall
    have hmem : ∀ j, ∃ k : Fin 3, theta3 2 k = periodRootUnity 2 m hm1 j := fun j ↦ by
      have hr : periodRootUnity 2 m hm1 j ∈ Set.range (theta3 2) := by
        rw [range_theta3]; exact hall j
      exact hr
    choose g hg using hmem
    have hle := Fintype.card_le_of_injective g fun i j hij ↦
      periodRootUnity_injective hm1 (by rw [← hg i, ← hg j, hij])
    simp only [Fintype.card_fin] at hle; rw [periodRootOrder_def] at hle
    have h8 : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm; split_ifs at hle <;> omega
  obtain ⟨j, hj⟩ := hex; have ha1 : (1 : ℂ_[2]) ≠ 0 := one_ne_zero
  set θ := periodRootUnity 2 m hm1 j; have hθ0 : θ ≠ 0 := periodRootUnity_ne_zero hm1 j
  have hx0 : cubeRoot (1 : ℂ_[2]) * θ ≠ 0 := mul_ne_zero (cubeRoot_ne_zero ha1) hθ0
  have hnfix : ¬ Function.IsFixedPt (invSqMap (1 : ℂ_[2])) (cubeRoot (1 : ℂ_[2]) * θ) := by
    rw [isFixedPt_invSqMap_iff hx0, mul_pow, cubeRoot_pow_three, one_mul]; exact hj
  have heq : IsEquidistantPeriodicPt (1 : ℂ_[2]) m (cubeRoot (1 : ℂ_[2]) * θ) :=
    (isEquidistantPeriodicPt_two_iff ha1 hm1).mpr
      ⟨hx0, (isPeriodicPt_cubeRoot_mul_iff ha1 hθ0 m).mpr (periodRootUnity_pow hm1 j), hnfix⟩
  obtain ⟨θ', _, hdist, hmul⟩ := (isEquidistantPeriodicPt_iff_exists_root_of_unity ha1 hm1).mp heq
  rw [← mul_left_cancel₀ (cubeRoot_ne_zero ha1) hmul] at hdist
  exact ⟨j, mem_admissibleRootIndices_iff.mpr hdist⟩
private noncomputable def padicRootToTorsion {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    {x : ℚ_[p]} (hx : x ^ k = 1) : CommGroup.torsion ℤ_[p]ˣ := by
  have hx_norm : ‖x‖ = 1 := (pow_left_inj₀ (norm_nonneg x) zero_le_one (by omega : k ≠ 0)).mp
    (by rw [← norm_pow, hx, norm_one, one_pow])
  let z : ℤ_[p] := ⟨x, hx_norm.le⟩; have hzk : z ^ k = 1 := Subtype.ext hx
  exact ⟨Units.mkOfMulEqOne z (z ^ (k - 1)) (by rw [← pow_succ', Nat.sub_add_cancel hk, hzk]),
    isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, Units.ext hzk⟩⟩
private lemma padicRootToTorsion_pow {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    {x : ℚ_[p]} (hx : x ^ k = 1) : (padicRootToTorsion hk hx) ^ k = 1 :=
  Subtype.ext (Units.ext (Subtype.ext hx))

/-- For any odd prime `p ≠ 2` and `1 ≤ k`, the equation `x ^ k = 1` has `Nat.gcd k (p - 1)`
solutions in `ℚ_[p]`. -/
theorem card_rootsOfUnity_padic_eq_gcd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card {x : ℚ_[p] // x ^ k = 1} = Nat.gcd k (p - 1) := by
  let e := PadicInt.torsionUnitsMulEquivZModUnits (p := p) hp
  have heq : Nat.card {x : ℚ_[p] // x ^ k = 1} =
      Nat.card (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).ker := Nat.card_congr
    { toFun := fun x ↦ ⟨e (padicRootToTorsion hk x.2), by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, padicRootToTorsion_pow hk x.2,
          map_one]⟩
      invFun := fun v ↦ ⟨(((e.symm v.1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]), by
        have hv : (e.symm v.1) ^ k = 1 := by rw [← map_pow, show v.1 ^ k = 1 from v.2, map_one]
        have hval : (((e.symm v.1 : ℤ_[p]ˣ) : ℤ_[p]) ^ k : ℤ_[p]) = 1 :=
          congrArg (fun w : CommGroup.torsion ℤ_[p]ˣ ↦ ((w : ℤ_[p]ˣ) : ℤ_[p])) hv
        simpa only [PadicInt.coe_pow, PadicInt.coe_one] using
          congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hval⟩
      left_inv := fun x ↦ Subtype.ext (congrArg
        (fun w : CommGroup.torsion ℤ_[p]ˣ ↦ (((w : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]))
        (e.symm_apply_apply (padicRootToTorsion hk x.2)))
      right_inv := fun v ↦ Subtype.ext <| e.symm.injective <| by
        rw [MulEquiv.symm_apply_apply]; exact Subtype.ext (Units.ext (Subtype.ext rfl)) }
  rw [heq, IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units p,
    Nat.gcd_comm]

/-- For any odd prime `p ≠ 2`, distinct roots of unity `x ≠ y` in `ℚ_[p]` (`x ^ k = 1`, `y ^ l = 1`,
`1 ≤ k`, `1 ≤ l`) lie at unit $p$-adic distance `‖x - y‖ = 1`. -/
theorem norm_sub_eq_one_of_pow_eq_one_padic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) {x y : ℚ_[p]} (hx : x ^ k = 1) (hy : y ^ l = 1) (hxy : x ≠ y) :
    ‖x - y‖ = 1 := by
  let tx := padicRootToTorsion hk hx; let ty := padicRootToTorsion hl hy
  have htx_ne : tx ≠ ty := fun heq ↦ hxy
    (congrArg (fun t : CommGroup.torsion ℤ_[p]ˣ ↦ (((t : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) heq)
  let e := PadicInt.torsionUnitsMulEquivZModUnits (p := p) hp
  have hzmod_ne : ((e tx : (ZMod p)ˣ) : ZMod p) ≠ ((e ty : (ZMod p)ˣ) : ZMod p) :=
    fun h ↦ e.injective.ne htx_ne (Units.ext h)
  rw [PadicInt.coe_torsionUnitsMulEquivZModUnits_apply,
    PadicInt.coe_torsionUnitsMulEquivZModUnits_apply] at hzmod_ne
  set diff : ℤ_[p] := ((tx : ℤ_[p]ˣ) : ℤ_[p]) - ((ty : ℤ_[p]ˣ) : ℤ_[p])
  have htoz : PadicInt.toZMod diff ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr hzmod_ne
  have hnot_lt : ¬ ‖diff‖ < 1 := fun hlt ↦
    htoz ((PadicInt.toZMod_eq_zero_iff_dvd diff).mpr ((PadicInt.norm_lt_one_iff_dvd diff).mp hlt))
  exact PadicInt.norm_def.symm.trans (le_antisymm (PadicInt.norm_le_one diff) (not_lt.mp hnot_lt))

/-- Scoped primality instance for `p = 31`, enabling `ℚ_[31]` and `ℂ_[31]`. -/
scoped instance instFactPrimeThirtyOne : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- In `ℚ_[31]`, the cube-root-of-unity equation `t ^ 3 = 1` has `3` solutions. -/
theorem card_cube_roots_padic_31 : Nat.card {t : ℚ_[31] // t ^ 3 = 1} = 3 := by
  rw [card_rootsOfUnity_padic_eq_gcd (by decide) (by decide)]; decide

/-- In `ℚ_[31]`, the equation `t ^ (2 ^ 4 - 1) = 1` has `15` solutions. -/
theorem card_fifteenth_roots_padic_31 : Nat.card {t : ℚ_[31] // t ^ (2 ^ 4 - 1) = 1} = 15 := by
  rw [card_rootsOfUnity_padic_eq_gcd (by decide) (by decide)]; decide

/-- In `ℚ_[31]`, exactly `12` of the `15` solutions to `t ^ 15 = 1` satisfy `t ^ 3 ≠ 1`. -/
theorem card_non_cube_fifteenth_roots_padic_31 :
    Nat.card {t : ℚ_[31] // t ^ 15 = 1 ∧ t ^ 3 ≠ 1} = 12 := by
  classical
  have h15 : Nat.card {t : ℚ_[31] // t ^ 15 = 1} = 15 := card_fifteenth_roots_padic_31
  have _ : Finite {t : ℚ_[31] // t ^ 15 = 1} := Nat.finite_of_card_ne_zero (by rw [h15]; decide)
  have hsum := Nat.card_congr (Equiv.sumCompl (fun s : {t : ℚ_[31] // t ^ 15 = 1} ↦ s.1 ^ 3 = 1))
  rw [Nat.card_sum, h15] at hsum
  have hleft : Nat.card {s : {t : ℚ_[31] // t ^ 15 = 1} // s.1 ^ 3 = 1} =
      Nat.card {t : ℚ_[31] // t ^ 3 = 1} := Nat.card_congr
    { toFun := fun s ↦ ⟨s.1.1, s.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      invFun := fun t ↦ ⟨⟨t.1, by rw [show (15 : ℕ) = 3 * 5 by decide, pow_mul, t.2, one_pow]⟩,
        t.2⟩ }
  have hright : Nat.card {s : {t : ℚ_[31] // t ^ 15 = 1} // ¬ s.1 ^ 3 = 1} =
      Nat.card {t : ℚ_[31] // t ^ 15 = 1 ∧ t ^ 3 ≠ 1} := Nat.card_congr
    { toFun := fun s ↦ ⟨s.1.1, s.1.2, s.2⟩, invFun := fun t ↦ ⟨⟨t.1, t.2.1⟩, t.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hleft, card_cube_roots_padic_31, hright] at hsum; omega
private lemma exists_padic_31_cube_root_of_theta3 (k : Fin 3) :
    ∃ s : ℚ_[31], s ^ 3 = 1 ∧ ((s : ℚ_[31]) : ℂ_[31]) = theta3 31 k := by
  have _ : Finite {s : ℚ_[31] // s ^ 3 = 1} :=
    Nat.finite_of_card_ne_zero (by rw [card_cube_roots_padic_31]; decide)
  let e_c : Fin 3 ≃ {z : ℂ_[31] // z ^ 3 = 1} := Equiv.ofBijective
    (fun i ↦ ⟨theta3 31 i, theta3_pow_three i⟩)
    ⟨fun _ _ h ↦ theta3_injective (congrArg Subtype.val h), fun z ↦ by
      have hmem : z.1 ∈ Set.range (theta3 31) := by rw [range_theta3]; exact z.2
      obtain ⟨i, hi⟩ := hmem; exact ⟨i, Subtype.ext hi⟩⟩
  let f : {s : ℚ_[31] // s ^ 3 = 1} → Fin 3 := fun s ↦ e_c.symm ⟨(s.1 : ℂ_[31]), by
    change (algebraMap ℚ_[31] ℂ_[31] s.1) ^ 3 = 1; rw [← map_pow, s.2, map_one]⟩
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have hval := congrArg (fun x ↦ (e_c x).1) hab; simp only [f, Equiv.apply_symm_apply] at hval
    exact Subtype.ext ((algebraMap ℚ_[31] ℂ_[31]).injective hval)
  let _ : Fintype {s : ℚ_[31] // s ^ 3 = 1} := Fintype.ofFinite _
  have hcard : Fintype.card {s : ℚ_[31] // s ^ 3 = 1} = Fintype.card (Fin 3) := by
    rw [← Nat.card_eq_fintype_card, card_cube_roots_padic_31, Fintype.card_fin]
  obtain ⟨s, hs⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩).2 k
  have hval := congrArg (fun x ↦ (e_c x).1) hs
  simp only [f, Equiv.apply_symm_apply, e_c] at hval; exact ⟨s.1, s.2, hval⟩

/-- For `p = 31`, `m = 4`, and nonzero `a₀ : ℚ_[31]` with a cube root in `ℚ_[31]`, there are `12`
equidistant `4`-periodic points of `invSqMap (a₀ : ℂ_[31])` in `ℚ_[31]`. -/
theorem card_equidistantPeriodicPts_padic_31_four {a₀ : ℚ_[31]} (ha₀ : a₀ ≠ 0)
    (hc : ∃ c₀ : ℚ_[31], c₀ ^ 3 = a₀) :
    Nat.card {x : ℚ_[31] // IsEquidistantPeriodicPt (a₀ : ℂ_[31]) 4 (x : ℂ_[31])} = 12 := by
  obtain ⟨c₀, hc_root, hc_pow⟩ := cubeRoot_mem_range_padic_of_exists hc
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ ha₀ (by rw [← hc_pow, h0, zero_pow (by decide : 3 ≠ 0)])
  have ha_ne : (a₀ : ℂ_[31]) ≠ 0 := (map_ne_zero (algebraMap ℚ_[31] ℂ_[31])).mpr ha₀
  have hiff : ∀ t : ℚ_[31], IsEquidistantPeriodicPt (a₀ : ℂ_[31]) 4 (((c₀ * t : ℚ_[31]) : ℂ_[31])) ↔
      t ^ 15 = 1 ∧ t ^ 3 ≠ 1 := fun t ↦ by
    rw [isEquidistantPeriodicPt_iff_exists_root_of_unity ha_ne (by decide),
      show periodRootOrder 4 = 15 by decide]
    have hcast_mul : (((c₀ * t : ℚ_[31]) : ℂ_[31])) = cubeRoot (a₀ : ℂ_[31]) * (t : ℂ_[31]) := by
      rw [hc_root]; exact map_mul (algebraMap ℚ_[31] ℂ_[31]) c₀ t
    refine ⟨?_, fun ⟨ht15, ht3⟩ ↦ ⟨(t : ℂ_[31]), ?_, fun k ↦ ?_, hcast_mul⟩⟩
    · rintro ⟨θ, hθ15, hθ_dist, hmul⟩; rw [hcast_mul] at hmul
      have htθ : (t : ℂ_[31]) = θ := mul_left_cancel₀ (cubeRoot_ne_zero ha_ne) hmul; subst htθ
      refine ⟨(algebraMap ℚ_[31] ℂ_[31]).injective (by rw [map_pow, map_one]; exact hθ15),
        fun ht3 ↦ ?_⟩
      have hmem : (t : ℂ_[31]) ∈ Set.range (theta3 31) := by
        rw [range_theta3]; change (algebraMap ℚ_[31] ℂ_[31] t) ^ 3 = 1; rw [← map_pow, ht3, map_one]
      obtain ⟨k, hk⟩ := hmem
      have hd := hθ_dist k; rw [hk, sub_self, norm_zero] at hd; exact zero_ne_one hd
    · change (algebraMap ℚ_[31] ℂ_[31] t) ^ 15 = 1; rw [← map_pow, ht15, map_one]
    · obtain ⟨s, hs3, hsk⟩ := exists_padic_31_cube_root_of_theta3 k
      rw [← hsk, show (s : ℂ_[31]) - (t : ℂ_[31]) = ((s - t : ℚ_[31]) : ℂ_[31]) from
        (map_sub (algebraMap ℚ_[31] ℂ_[31]) s t).symm, _root_.PadicComplex.norm_extends']
      exact norm_sub_eq_one_of_pow_eq_one_padic (by decide) (by decide) (by decide)
        hs3 ht15 (fun h ↦ ht3 (h ▸ hs3))
  refine (Nat.card_congr
    { toFun := fun x ↦ ⟨x.1 / c₀, (hiff _).mp (by rw [mul_div_cancel₀ _ hc₀_ne]; exact x.2)⟩
      invFun := fun t ↦ ⟨c₀ * t.1, (hiff t.1).mpr t.2⟩
      left_inv := fun x ↦ Subtype.ext (mul_div_cancel₀ x.1 hc₀_ne)
      right_inv := fun t ↦ Subtype.ext (mul_div_cancel_left₀ t.1 hc₀_ne) }).trans
    card_non_cube_fifteenth_roots_padic_31

/-- For `p = 31` and `m = 4`, `admissibleRootIndices 31 4` is nonempty. -/
theorem admissibleRootIndices_31_four_nonempty :
    (admissibleRootIndices 31 4 (by decide)).Nonempty := by
  have hcard := card_equidistantPeriodicPts_padic_31_four (a₀ := 1) one_ne_zero ⟨1, one_pow 3⟩
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp (by rw [hcard]; decide)).1
  have ha1 : ((1 : ℚ_[31]) : ℂ_[31]) ≠ 0 := by simp
  obtain ⟨j, hj, _⟩ := (isEquidistantPeriodicPt_iff_exists_periodicSol ha1 (by decide)).mp hx
  exact ⟨j, hj⟩
end TwoAdicAndPadicRoots

/-! ### 4. Derivative of $f^m$ and multiplier classification of periodic points -/

section PeriodicMultiplier
variable {p : ℕ} [Fact p.Prime]

/-- Explicit derivative of `(invSqMap a)^[m]` at any nonzero point `x : ℂ_[p]` (`a ≠ 0`). -/
theorem hasDerivAt_iterate_invSqMap {a x : ℂ_[p]} (ha : a ≠ 0) (hx : x ≠ 0) (m : ℕ) :
    HasDerivAt ((invSqMap a)^[m])
      (((-2 : ℤ) ^ m : ℂ_[p]) * a ^ ((1 - (-2 : ℤ) ^ m) / 3) * x ^ ((-2 : ℤ) ^ m - 1)) x := by
  have hev : (fun z : ℂ_[p] ↦ a ^ ((1 - (-2 : ℤ) ^ m) / 3) * z ^ ((-2 : ℤ) ^ m)) =ᶠ[nhds x]
      (invSqMap a)^[m] := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hx)] with z hz
    exact (iterate_invSqMap ha (Set.mem_compl_singleton_iff.mp hz) m).symm
  have hd := (hasDerivAt_zpow ((-2 : ℤ) ^ m) x (Or.inl hx)).const_mul (a ^ ((1 - (-2 : ℤ) ^ m) / 3))
  exact (hd.congr_of_eventuallyEq hev.symm).congr_deriv (by push_cast; ring)

/-- At any nonzero `m`-periodic point `x₀` (`a ≠ 0`), `deriv ((invSqMap a)^[m]) x₀ = (-2) ^ m`. -/
theorem deriv_iterate_invSqMap_of_isPeriodicPt {a x₀ : ℂ_[p]} (ha : a ≠ 0) (hx : x₀ ≠ 0)
    {m : ℕ} (hper : Function.IsPeriodicPt (invSqMap a) m x₀) :
    deriv ((invSqMap a)^[m]) x₀ = (-2 : ℂ_[p]) ^ m := by
  rw [(hasDerivAt_iterate_invSqMap ha hx m).deriv, zpow_sub_one₀ hx, mul_assoc, ← mul_assoc
    (a ^ _), ← iterate_invSqMap ha hx m, hper.eq, mul_inv_cancel₀ hx, mul_one]; push_cast; rfl

/-- At a nonzero `m`-periodic point `x₀` (`a ≠ 0`), `‖deriv ((invSqMap a)^[m]) x₀‖` is `2⁻¹ ^ m` for
`p = 2` and `1` otherwise. -/
theorem norm_deriv_iterate_invSqMap_of_isPeriodicPt {a x₀ : ℂ_[p]} (ha : a ≠ 0) (hx : x₀ ≠ 0)
    {m : ℕ} (hper : Function.IsPeriodicPt (invSqMap a) m x₀) :
    ‖deriv ((invSqMap a)^[m]) x₀‖ = if p = 2 then (2 : ℝ)⁻¹ ^ m else 1 := by
  rw [deriv_iterate_invSqMap_of_isPeriodicPt ha hx hper, norm_pow, norm_neg, norm_two p]
  split_ifs
  · rfl
  · exact one_pow m

/-- On `ℂ_[2]`, every nonzero `m`-periodic `x₀` (`1 ≤ m`, `a ≠ 0`) is attractive for
`(invSqMap a)^[m]`. -/
theorem isAttractiveFixedPt_iterate_of_isPeriodicPt_two {a x₀ : ℂ_[2]} (ha : a ≠ 0) (hx : x₀ ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m x₀) :
    Dynamics.IsAttractiveFixedPt ((invSqMap a)^[m]) x₀ := by
  rw [Dynamics.isAttractiveFixedPt_iff, norm_deriv_iterate_invSqMap_of_isPeriodicPt ha hx hper]
  simp only [↓reduceIte]
  exact ⟨hper, by positivity,
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hm).trans_lt (by norm_num)⟩

/-- On `ℂ_[2]`, every equidistant `m`-periodic `x₀` (`1 ≤ m`, `a ≠ 0`) is attractive for
`(invSqMap a)^[m]`. -/
theorem isAttractiveFixedPt_iterate_of_isEquidistantPeriodicPt_two {a x₀ : ℂ_[2]} (ha : a ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (hx : IsEquidistantPeriodicPt a m x₀) :
    Dynamics.IsAttractiveFixedPt ((invSqMap a)^[m]) x₀ :=
  isAttractiveFixedPt_iterate_of_isPeriodicPt_two ha hx.1 hm hx.2.1

/-- For `3 ≤ p`, every nonzero `m`-periodic `x₀` (`a ≠ 0`) is indifferent for `(invSqMap a)^[m]`. -/
theorem isIndifferentFixedPt_iterate_of_isPeriodicPt_of_three_le (hp : 3 ≤ p) {a x₀ : ℂ_[p]}
    (ha : a ≠ 0) (hx : x₀ ≠ 0) {m : ℕ} (hper : Function.IsPeriodicPt (invSqMap a) m x₀) :
    Dynamics.IsIndifferentFixedPt ((invSqMap a)^[m]) x₀ := by
  have hp2 : p ≠ 2 := by omega
  rw [Dynamics.isIndifferentFixedPt_iff, norm_deriv_iterate_invSqMap_of_isPeriodicPt ha hx hper]
  exact ⟨hper, by simp [hp2]⟩

/-- For `3 ≤ p`, every equidistant `m`-periodic `x₀` (`a ≠ 0`) is indifferent for
`(invSqMap a)^[m]`. -/
theorem isIndifferentFixedPt_iterate_of_isEquidistantPeriodicPt_of_three_le (hp : 3 ≤ p)
    {a x₀ : ℂ_[p]} (ha : a ≠ 0) {m : ℕ} (hx : IsEquidistantPeriodicPt a m x₀) :
    Dynamics.IsIndifferentFixedPt ((invSqMap a)^[m]) x₀ :=
  isIndifferentFixedPt_iterate_of_isPeriodicPt_of_three_le hp ha hx.1 hx.2.1
end PeriodicMultiplier

/-! ### 5. Iterated derivatives of $f^m$, proof-formula note, $m$-cycle theorems, and witnesses -/

section IteratedDerivativesAndCycles
private lemma prod_sub_eq_factorial_mul_choose (K n : ℕ) :
    (∏ s ∈ Finset.range n, ((K : ℤ) - s)) = (n.factorial : ℤ) * (K.choose n : ℤ) := by
  induction n generalizing K with
  | zero => simp
  | succ n ih =>
    rcases K with _ | k
    · rw [Finset.prod_range_succ', Nat.choose_zero_succ]; simp
    · have hterm : (∏ s ∈ Finset.range n, (((k + 1 : ℕ) : ℤ) - ↑(s + 1))) =
          ∏ s ∈ Finset.range n, ((k : ℤ) - s) := Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
      rw [Finset.prod_range_succ', hterm, ih k, Nat.cast_zero, sub_zero, Nat.factorial_succ]
      have hch := congrArg (Nat.cast (R := ℤ)) (Nat.add_one_mul_choose_eq k n)
      push_cast at hch ⊢; linear_combination (n.factorial : ℤ) * hch
private lemma prod_neg_sub_eq_neg_one_pow_mul_factorial_mul_choose {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    (∏ s ∈ Finset.range n, (-(K : ℤ) - s)) =
      (-1 : ℤ) ^ n * (n.factorial : ℤ) * ((K + n - 1).choose n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, show K + (n + 1) - 1 = K + n by omega]
    have hch : (K + n) * (K + n - 1).choose n = (K + n).choose (n + 1) * (n + 1) := by
      simpa [show (K + n - 1) + 1 = K + n by omega] using Nat.add_one_mul_choose_eq (K + n - 1) n
    have hch_z := congrArg (Nat.cast (R := ℤ)) hch
    rw [pow_succ, Nat.factorial_succ]; push_cast at hch_z ⊢
    linear_combination (-1 : ℤ) ^ n * (-1 : ℤ) * (n.factorial : ℤ) * hch_z

section GeneralPrime
variable {p : ℕ} [Fact p.Prime]

private lemma norm_natCast_le_one (N : ℕ) : ‖(N : ℂ_[p])‖ ≤ 1 :=
  Nat.rec (by simp) (fun _ ih ↦ by
    rw [Nat.cast_succ]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))) N

/-- For `a ≠ 0` and every `m : ℕ`, `(invSqMap a)^[m]` is ball-analytic on `{0}ᶜ`. -/
theorem isBallAnalyticOn_iterate_invSqMap {a : ℂ_[p]} (ha : a ≠ 0) (m : ℕ) :
    Dynamics.IsBallAnalyticOn ℂ_[p] ({0}ᶜ) ((invSqMap a)^[m]) :=
  (Dynamics.isBallAnalyticOn_compl_zero_const_mul_zpow
    (a ^ ((1 - (-2 : ℤ) ^ m) / 3)) ((-2 : ℤ) ^ m)).congr fun _ hx ↦
    (iterate_invSqMap ha (Set.mem_compl_singleton_iff.mp hx) m).symm

/-- Explicit `n`-th derivative of `(invSqMap a)^[m]` at `x ≠ 0` (`a ≠ 0`). -/
theorem iteratedDeriv_iterate_invSqMap {a x : ℂ_[p]} (ha : a ≠ 0) (hx : x ≠ 0) (m n : ℕ) :
    iteratedDeriv n ((invSqMap a)^[m]) x = a ^ ((1 - (-2 : ℤ) ^ m) / 3) *
      (∏ s ∈ Finset.range n, (((-2 : ℤ) ^ m - s : ℤ) : ℂ_[p])) * x ^ ((-2 : ℤ) ^ m - n) := by
  have heq : Set.EqOn ((invSqMap a)^[m])
      (fun z : ℂ_[p] ↦ a ^ ((1 - (-2 : ℤ) ^ m) / 3) * z ^ ((-2 : ℤ) ^ m)) ({0}ᶜ) :=
    fun _ hz ↦ iterate_invSqMap ha (Set.mem_compl_singleton_iff.mp hz) m
  rw [heq.iteratedDeriv_of_isOpen isOpen_compl_singleton n (Set.mem_compl_singleton_iff.mpr hx),
    iteratedDeriv_const_mul_field _ (fun z : ℂ_[p] ↦ z ^ ((-2 : ℤ) ^ m)),
    iteratedDeriv_eq_iterate, iter_deriv_zpow, ← mul_assoc]
  congr 2; refine Finset.prod_congr rfl fun _ _ ↦ ?_; push_cast; rfl

/-- Norm of `iteratedDeriv n ((invSqMap a)^[m]) x₀ / n!` at a nonzero `m`-periodic point `x₀`
(`a ≠ 0`, `1 ≤ m`). -/
theorem norm_iteratedDeriv_div_factorial_iterate_invSqMap {a x₀ : ℂ_[p]} (ha : a ≠ 0)
    (hx : x₀ ≠ 0) {m : ℕ} (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m x₀) (n : ℕ) :
    ‖iteratedDeriv n ((invSqMap a)^[m]) x₀ / (n.factorial : ℂ_[p])‖ =
      (scaleRadius a) ^ (1 - (n : ℤ)) * if Even m then ‖(Nat.choose (2 ^ m) n : ℂ_[p])‖
        else ‖(Nat.choose (2 ^ m + n - 1) n : ℂ_[p])‖ := by
  have hx_norm : ‖x₀‖ = scaleRadius a := norm_eq_scaleRadius_of_isPeriodicPt ha hx hm hper
  have hfac_ne : (n.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hiter : a ^ ((1 - (-2 : ℤ) ^ m) / 3) * x₀ ^ ((-2 : ℤ) ^ m) = x₀ := by
    rw [← iterate_invSqMap ha hx m, hper.eq]
  rw [iteratedDeriv_iterate_invSqMap ha hx m n, zpow_sub₀ hx]
  have hx_part : a ^ ((1 - (-2 : ℤ) ^ m) / 3) *
      (∏ s ∈ Finset.range n, (((-2 : ℤ) ^ m - s : ℤ) : ℂ_[p])) *
      (x₀ ^ ((-2 : ℤ) ^ m) / x₀ ^ (n : ℤ)) / (n.factorial : ℂ_[p]) = x₀ ^ (1 - (n : ℤ)) *
        ((∏ s ∈ Finset.range n, (((-2 : ℤ) ^ m - s : ℤ) : ℂ_[p])) / (n.factorial : ℂ_[p])) := by
    rw [zpow_sub₀ hx, zpow_one]
    linear_combination ((∏ s ∈ Finset.range n, (((-2 : ℤ) ^ m - s : ℤ) : ℂ_[p])) /
      (x₀ ^ (n : ℤ) * (n.factorial : ℂ_[p]))) * hiter
  rw [hx_part, norm_mul, norm_zpow, hx_norm]; congr 1
  rw [← Int.cast_prod (fun s : ℕ ↦ (-2 : ℤ) ^ m - (s : ℤ)) (Finset.range n)]
  split_ifs with heven
  · rw [show (-2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) by rw [heven.neg_pow 2, Nat.cast_pow, Nat.cast_ofNat],
      prod_sub_eq_factorial_mul_choose (2 ^ m) n]; push_cast; rw [mul_div_cancel_left₀ _ hfac_ne]
  · have hodd : Odd m := Nat.not_even_iff_odd.mp heven
    rw [show (-2 : ℤ) ^ m = -((2 ^ m : ℕ) : ℤ) by rw [hodd.neg_pow 2, Nat.cast_pow, Nat.cast_ofNat],
      prod_neg_sub_eq_neg_one_pow_mul_factorial_mul_choose (Nat.one_le_pow m 2 (by decide)) n]
    push_cast; rw [mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hfac_ne, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]

private lemma isPeriodicPt_iterate_of_isPeriodicPt {a x₀ : ℂ_[p]} {m : ℕ}
    (hper : Function.IsPeriodicPt (invSqMap a) m x₀) (k : ℕ) :
    Function.IsPeriodicPt (invSqMap a) m ((invSqMap a)^[k] x₀) := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, add_comm,
    Function.iterate_add_apply, hper.eq]
private lemma ball_scaleRadius_subset_compl_zero {a y : ℂ_[p]} (ha : a ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (hy0 : y ≠ 0) (hper : Function.IsPeriodicPt (invSqMap a) m y) :
    Metric.ball y (scaleRadius a) ⊆ ({0}ᶜ : Set ℂ_[p]) := fun _ hz ↦ by
  have hsphere := ball_subset_sphere_of_le (norm_eq_scaleRadius_of_isPeriodicPt ha hy0 hm hper)
    le_rfl hz
  rw [Metric.mem_sphere, dist_zero_right] at hsphere
  exact Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (hsphere ▸ (scaleRadius_pos ha).ne'))

private lemma scaled_taylor_term_le_div {a y : ℂ_[p]} (ha : a ≠ 0) (hy0 : y ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m y) {r : ℝ}
    (hr0 : 0 < r) (hrα : r < scaleRadius a) (j : ℕ) :
    ‖iteratedDeriv (j + 2) ((invSqMap a)^[m]) y / ((j + 2).factorial : ℂ_[p])‖ * r ^ (j + 1) ≤
      r / scaleRadius a := by
  have hα : 0 < scaleRadius a := scaleRadius_pos ha
  rw [norm_iteratedDeriv_div_factorial_iterate_invSqMap ha hy0 hm hper (j + 2),
    show (1 : ℤ) - ((j + 2 : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
    zpow_natCast]
  have hbin_le : (if Even m then ‖(Nat.choose (2 ^ m) (j + 2) : ℂ_[p])‖
      else ‖(Nat.choose (2 ^ m + (j + 2) - 1) (j + 2) : ℂ_[p])‖) ≤ 1 := by
    split_ifs <;> exact norm_natCast_le_one _
  calc
    (scaleRadius a ^ (j + 1))⁻¹ * (if Even m then ‖(Nat.choose (2 ^ m) (j + 2) : ℂ_[p])‖
        else ‖(Nat.choose (2 ^ m + (j + 2) - 1) (j + 2) : ℂ_[p])‖) * r ^ (j + 1)
      ≤ (scaleRadius a ^ (j + 1))⁻¹ * 1 * r ^ (j + 1) := by gcongr
    _ = (r / scaleRadius a) ^ (j + 1) := by rw [div_pow]; ring
    _ ≤ (r / scaleRadius a) ^ 1 :=
        pow_le_pow_of_le_one (div_nonneg hr0.le hα.le) ((div_le_one hα).mpr hrα.le) (by omega)
    _ = r / scaleRadius a := pow_one _

/-- For `3 ≤ p`, `a ≠ 0`, `1 ≤ m`, and nonzero `m`-periodic `x₀`, every `(invSqMap a)^[k] x₀` is
the center of a Siegel disk of radius `scaleRadius a` inside `{0}ᶜ` for `(invSqMap a)^[m]`. -/
theorem isSiegelDiskRadiusOn_iterate_invSqMap_of_three_le (hp : 3 ≤ p) {a x₀ : ℂ_[p]} (ha : a ≠ 0)
    (hx : x₀ ≠ 0) {m : ℕ} (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m x₀) (k : ℕ) :
    Dynamics.IsSiegelDiskRadiusOn ((invSqMap a)^[m]) ({0}ᶜ)
      ((invSqMap a)^[k] x₀) (scaleRadius a) := by
  have hy0 : (invSqMap a)^[k] x₀ ≠ 0 := iterate_invSqMap_ne_zero ha hx k
  have hper_y := isPeriodicPt_iterate_of_isPeriodicPt hper k
  have hα : 0 < scaleRadius a := scaleRadius_pos ha
  have hball_y := ball_scaleRadius_subset_compl_zero ha hm hy0 hper_y
  have hind := isIndifferentFixedPt_iterate_of_isPeriodicPt_of_three_le hp ha hy0 hper_y
  refine Dynamics.isSiegelDiskRadiusOn_of_Ioo (fun r hr ↦ ?_) hα hball_y
  refine Dynamics.padicComplex_isSiegelDiskRadiusOn_of_taylorBoundFrom_lt
    (isBallAnalyticOn_iterate_invSqMap ha m) hind hr.1
    ((Metric.ball_subset_ball hr.2.le).trans hball_y) ?_
  rw [hind.norm_deriv_eq_one, ENNReal.ofReal_one]
  exact lt_of_le_of_lt (b := ENNReal.ofReal (r / scaleRadius a))
    (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal
      (scaled_taylor_term_le_div ha hy0 hm hper_y hr.1 hr.2 j))
    (ENNReal.ofReal_lt_one.mpr ((div_lt_one hα).mpr hr.2))

/-- Global Siegel disk radius corollary of `isSiegelDiskRadiusOn_iterate_invSqMap_of_three_le`. -/
theorem isSiegelDiskRadius_iterate_invSqMap_of_three_le (hp : 3 ≤ p) {a x₀ : ℂ_[p]} (ha : a ≠ 0)
    (hx : x₀ ≠ 0) {m : ℕ} (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m x₀) (k : ℕ) :
    Dynamics.IsSiegelDiskRadius ((invSqMap a)^[m]) ((invSqMap a)^[k] x₀) (scaleRadius a) :=
  (isSiegelDiskRadiusOn_iterate_invSqMap_of_three_le hp ha hx hm hper k).isSiegelDiskRadius

/-- For `3 ≤ p`, `a ≠ 0`, `1 ≤ m`, and nonzero `m`-periodic `x₀`, the maximum Siegel disk of
`(invSqMap a)^[m]` inside `{0}ᶜ` at `(invSqMap a)^[k] x₀` is the ball of radius `scaleRadius a`. -/
theorem maxSiegelDiskOn_iterate_invSqMap_eq_ball_of_three_le (hp : 3 ≤ p) {a x₀ : ℂ_[p]}
    (ha : a ≠ 0) (hx : x₀ ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (hper : Function.IsPeriodicPt (invSqMap a) m x₀) (k : ℕ) :
    Dynamics.maxSiegelDiskOn ((invSqMap a)^[m]) ({0}ᶜ) ((invSqMap a)^[k] x₀) =
      Metric.ball ((invSqMap a)^[k] x₀) (scaleRadius a) := by
  have hy_norm : ‖(invSqMap a)^[k] x₀‖ = scaleRadius a := norm_eq_scaleRadius_of_isPeriodicPt ha
    (iterate_invSqMap_ne_zero ha hx k) hm (isPeriodicPt_iterate_of_isPeriodicPt hper k)
  refine Dynamics.maxSiegelDiskOn_eq_ball
    (isSiegelDiskRadiusOn_iterate_invSqMap_of_three_le hp ha hx hm hper k) fun r hr hrad ↦ ?_
  exact Set.mem_compl_singleton_iff.mp
    (hrad.ball_subset (by rw [Metric.mem_ball, dist_zero_left, hy_norm]; exact hr)) rfl

/-- For `3 ≤ p`, `a ≠ 0`, `1 ≤ m`, and nonzero `m`-periodic `x₀`, the global maximum Siegel disk of
`(invSqMap a)^[m]` at `(invSqMap a)^[k] x₀` is the open ball of radius `scaleRadius a`. -/
theorem maxSiegelDisk_iterate_invSqMap_eq_ball_of_three_le (hp : 3 ≤ p) {a x₀ : ℂ_[p]} (ha : a ≠ 0)
    (hx : x₀ ≠ 0) {m : ℕ} (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m x₀) (k : ℕ) :
    Dynamics.maxSiegelDisk ((invSqMap a)^[m]) ((invSqMap a)^[k] x₀) =
      Metric.ball ((invSqMap a)^[k] x₀) (scaleRadius a) := by
  set y : ℂ_[p] := (invSqMap a)^[k] x₀; have hper_y := isPeriodicPt_iterate_of_isPeriodicPt hper k
  have hy_norm : ‖y‖ = scaleRadius a :=
    norm_eq_scaleRadius_of_isPeriodicPt ha (iterate_invSqMap_ne_zero ha hx k) hm hper_y
  have hp2 : p ≠ 2 := by omega
  refine Dynamics.maxSiegelDisk_eq_ball
    (isSiegelDiskRadius_iterate_invSqMap_of_three_le hp ha hx hm hper k) fun r hr hrad ↦ ?_
  have hneg_mem : -y ∈ Metric.sphere y (scaleRadius a) := by
    rw [Metric.mem_sphere, dist_eq_norm, show -y - y = -2 * y by ring, norm_mul, norm_neg,
      norm_two p]; simp [hp2, hy_norm]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hiter_neg : (invSqMap a)^[j + 1] (-y) = y := by
    rw [Function.iterate_succ_apply, show invSqMap a (-y) = invSqMap a y by
      rw [invSqMap_apply, invSqMap_apply, neg_sq], ← Function.iterate_succ_apply, hper_y.eq]
  have hmem := hrad.iterate_mem_sphere hr hneg_mem (le_refl 1)
  rw [Function.iterate_one, hiter_neg, Metric.mem_sphere, dist_self] at hmem
  exact (scaleRadius_pos ha).ne hmem
end GeneralPrime

/-- Compiling witness for the odd-`m` Taylor binomial discrepancy at `p = 2, a = 1, m = 3, n = 1`:
there exists an equidistant prime-period-`3` point `x₀ : ℂ_[2]` of `invSqMap 1`, and for every
nonzero `3`-periodic `x₀`, `‖iteratedDeriv 1 ((invSqMap 1)^[3]) x₀ / 1!‖ = 1 / 8`, whereas the
printed factor `‖(Nat.choose (2 ^ 3 + 1) (2 ^ 3) : ℂ_[2])‖` equals `1`. -/
theorem errata_thm_four_odd_binomial_counterexample :
    (∃ x₀ : ℂ_[2], IsEquidistantPeriodicPt (1 : ℂ_[2]) 3 x₀ ∧
      Function.minimalPeriod (invSqMap (1 : ℂ_[2])) x₀ = 3) ∧
    (∀ x₀ : ℂ_[2], x₀ ≠ 0 → Function.IsPeriodicPt (invSqMap (1 : ℂ_[2])) 3 x₀ →
      ‖iteratedDeriv 1 ((invSqMap (1 : ℂ_[2]))^[3]) x₀ / (Nat.factorial 1 : ℂ_[2])‖ = 1 / 8) ∧
    ‖(Nat.choose (2 ^ 3 + 1) (2 ^ 3) : ℂ_[2])‖ = 1 := by
  refine ⟨?_, fun x₀ hx hper ↦ ?_, ?_⟩
  · obtain ⟨j, hj⟩ := admissibleRootIndices_two_nonempty (by decide : 3 ≤ 3)
    have ha1 : (1 : ℂ_[2]) ≠ 0 := one_ne_zero
    have heq : IsEquidistantPeriodicPt (1 : ℂ_[2]) 3 (periodicSol (1 : ℂ_[2]) 3 (by decide) j) :=
      (isEquidistantPeriodicPt_iff_exists_periodicSol ha1 (by decide)).mpr ⟨j, hj, rfl⟩
    refine ⟨_, heq, ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp heq.2.1.minimalPeriod_dvd).elim
      (fun h1 ↦ absurd (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1) (heq.not_isFixedPt ha1))
      id⟩
  · rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one,
      norm_deriv_iterate_invSqMap_of_isPeriodicPt one_ne_zero hx hper]; norm_num
  · rw [show Nat.choose (2 ^ 3 + 1) (2 ^ 3) = 9 by decide]
    have hcast : (((9 : ℕ) : ℚ_[2]) : ℂ_[2]) = ((9 : ℕ) : ℂ_[2]) :=
      map_natCast (algebraMap ℚ_[2] ℂ_[2]) 9
    rw [← hcast, _root_.PadicComplex.norm_extends', Padic.norm_natCast_eq_one_iff]; decide

/-- On `ℂ_[2]`, for `a ≠ 0`, `1 ≤ m`, and nonzero `m`-periodic `x₀`, the ball of radius
`scaleRadius a` at `(invSqMap a)^[k] x₀` lies in `Dynamics.basinOn ((invSqMap a)^[m]) ({0}ᶜ)`. -/
theorem ball_subset_basinOn_iterate_invSqMap_two {a x₀ : ℂ_[2]} (ha : a ≠ 0) (hx : x₀ ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m x₀) (k : ℕ) :
    Metric.ball ((invSqMap a)^[k] x₀) (scaleRadius a) ⊆
      Dynamics.basinOn ((invSqMap a)^[m]) ({0}ᶜ) ((invSqMap a)^[k] x₀) := by
  set y : ℂ_[2] := (invSqMap a)^[k] x₀; have hy0 : y ≠ 0 := iterate_invSqMap_ne_zero ha hx k
  have hper_y := isPeriodicPt_iterate_of_isPeriodicPt hper k
  have hα : 0 < scaleRadius a := scaleRadius_pos ha
  have hball_y := ball_scaleRadius_subset_compl_zero ha hm hy0 hper_y
  have hattr := isAttractiveFixedPt_iterate_of_isPeriodicPt_two ha hy0 hm hper_y
  intro z hz; set r : ℝ := (dist z y + scaleRadius a) / 2
  have hz_lt : dist z y < scaleRadius a := Metric.mem_ball.mp hz
  have hr0 : 0 < r := by dsimp only [r]; linarith [dist_nonneg (x := z) (y := y)]
  have hrα : r < scaleRadius a := by dsimp only [r]; linarith
  refine Dynamics.padicComplex_ball_subset_basinOn_of_taylorBoundFrom_lt_one
    (isBallAnalyticOn_iterate_invSqMap ha m) hattr hr0
    ((Metric.ball_subset_ball hrα.le).trans hball_y) ?_
    (Metric.mem_ball.mpr (by dsimp only [r]; linarith))
  refine lt_of_le_of_lt (b := ENNReal.ofReal (max (1 / 2 : ℝ) (r / scaleRadius a)))
    (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal ?_)
    (ENNReal.ofReal_lt_one.mpr (max_lt (by norm_num) ((div_lt_one hα).mpr hrα)))
  rcases j with _ | j
  · simp only [zero_add, Nat.sub_self, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one,
      pow_zero, mul_one]
    rw [norm_deriv_iterate_invSqMap_of_isPeriodicPt ha hy0 hper_y]; simp only [↓reduceIte]
    exact le_max_of_le_left ((pow_le_pow_of_le_one (by positivity) (by norm_num) hm).trans_eq
      (by norm_num))
  · exact le_max_of_le_right (scaled_taylor_term_le_div ha hy0 hm hper_y hr0 hrα j)

/-- Global-basin corollary of `ball_subset_basinOn_iterate_invSqMap_two`. -/
theorem ball_subset_basin_iterate_invSqMap_two {a x₀ : ℂ_[2]} (ha : a ≠ 0) (hx : x₀ ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m x₀) (k : ℕ) :
    Metric.ball ((invSqMap a)^[k] x₀) (scaleRadius a) ⊆
      Dynamics.basin ((invSqMap a)^[m]) ((invSqMap a)^[k] x₀) :=
  (ball_subset_basinOn_iterate_invSqMap_two ha hx hm hper k).trans Dynamics.basinOn_subset_basin

/-- On `ℂ_[2]`, for `a ≠ 0`, `1 ≤ m`, and nonzero `m`-periodic `x₀`, `(invSqMap a)^[k] x₀` is an
attractor of `(invSqMap a)^[m]` relative to `{0}ᶜ`. -/
theorem isAttractorOn_iterate_invSqMap_two {a x₀ : ℂ_[2]} (ha : a ≠ 0) (hx : x₀ ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m x₀) (k : ℕ) :
    Dynamics.IsAttractorOn ((invSqMap a)^[m]) ({0}ᶜ) ((invSqMap a)^[k] x₀) := by
  have hsub := ball_subset_basinOn_iterate_invSqMap_two ha hx hm hper k
  exact ⟨Set.mem_compl_singleton_iff.mpr (iterate_invSqMap_ne_zero ha hx k),
    isPeriodicPt_iterate_of_isPeriodicPt hper k,
    Metric.ball ((invSqMap a)^[k] x₀) (scaleRadius a),
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (scaleRadius_pos ha)), fun _ hz ↦ (hsub hz).2⟩

/-- On `ℂ_[2]`, for `a ≠ 0`, `1 ≤ m`, and nonzero `m`-periodic `x₀`, `(invSqMap a)^[k] x₀` is a
global attractor of `(invSqMap a)^[m]`. -/
theorem isAttractor_iterate_invSqMap_two {a x₀ : ℂ_[2]} (ha : a ≠ 0) (hx : x₀ ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m x₀) (k : ℕ) :
    Dynamics.IsAttractor ((invSqMap a)^[m]) ((invSqMap a)^[k] x₀) :=
  ((Dynamics.isAttractorOn_of_isOpen isOpen_compl_singleton).mp
    (isAttractorOn_iterate_invSqMap_two ha hx hm hper k)).2
private lemma scaleRadius_one (p : ℕ) [Fact p.Prime] : scaleRadius (1 : ℂ_[p]) = 1 := by
  rw [scaleRadius_def, norm_one, Real.one_rpow]

/-- Concrete witness (`p = 2, m = 3, a = 1`): non-fixed equidistant prime-period-`3` cycle of
`invSqMap 1` whose elements are attractors with unit open balls in their basins. -/
theorem exists_nonFixed_periodicCycle_attractor_two :
    ∃ x₀ : ℂ_[2], IsEquidistantPeriodicPt (1 : ℂ_[2]) 3 x₀ ∧
      ¬ Function.IsFixedPt (invSqMap (1 : ℂ_[2])) x₀ ∧
      Function.minimalPeriod (invSqMap (1 : ℂ_[2])) x₀ = 3 ∧
      ∀ k : ℕ, Dynamics.IsAttractor ((invSqMap (1 : ℂ_[2]))^[3]) ((invSqMap (1 : ℂ_[2]))^[k] x₀) ∧
        Metric.ball ((invSqMap (1 : ℂ_[2]))^[k] x₀) 1 ⊆
          Dynamics.basin ((invSqMap (1 : ℂ_[2]))^[3]) ((invSqMap (1 : ℂ_[2]))^[k] x₀) := by
  obtain ⟨⟨x₀, heq, hmin⟩, _, _⟩ := errata_thm_four_odd_binomial_counterexample
  have ha1 : (1 : ℂ_[2]) ≠ 0 := one_ne_zero
  refine ⟨x₀, heq, heq.not_isFixedPt ha1, hmin, fun k ↦
    ⟨isAttractor_iterate_invSqMap_two ha1 heq.1 (by decide) heq.2.1 k, ?_⟩⟩
  simpa [scaleRadius_one 2] using
    ball_subset_basin_iterate_invSqMap_two ha1 heq.1 (by decide) heq.2.1 k

/-- Concrete witness (`p = 31, m = 4, a = 1`): non-fixed equidistant prime-period-`4` cycle of
`invSqMap 1` whose elements have unit-ball maximum Siegel disks. -/
theorem exists_nonFixed_periodicCycle_siegelDisk_31 :
    ∃ x₀ : ℂ_[31], IsEquidistantPeriodicPt (1 : ℂ_[31]) 4 x₀ ∧
      ¬ Function.IsFixedPt (invSqMap (1 : ℂ_[31])) x₀ ∧
      Function.minimalPeriod (invSqMap (1 : ℂ_[31])) x₀ = 4 ∧
      ∀ k : ℕ, Dynamics.IsSiegelDiskRadiusOn ((invSqMap (1 : ℂ_[31]))^[4]) ({0}ᶜ)
          ((invSqMap (1 : ℂ_[31]))^[k] x₀) 1 ∧
        Dynamics.maxSiegelDisk ((invSqMap (1 : ℂ_[31]))^[4]) ((invSqMap (1 : ℂ_[31]))^[k] x₀) =
          Metric.ball ((invSqMap (1 : ℂ_[31]))^[k] x₀) 1 := by
  obtain ⟨j, hj⟩ := admissibleRootIndices_31_four_nonempty
  have ha1 : (1 : ℂ_[31]) ≠ 0 := one_ne_zero
  set x₀ : ℂ_[31] := periodicSol (1 : ℂ_[31]) 4 (by decide) j
  have heq : IsEquidistantPeriodicPt (1 : ℂ_[31]) 4 x₀ :=
    (isEquidistantPeriodicPt_iff_exists_periodicSol ha1 (by decide)).mpr ⟨j, hj, rfl⟩
  have hnfix : ¬ Function.IsFixedPt (invSqMap (1 : ℂ_[31])) x₀ := heq.not_isFixedPt ha1
  have hmin : Function.minimalPeriod (invSqMap (1 : ℂ_[31])) x₀ = 4 := by
    set d := Function.minimalPeriod (invSqMap (1 : ℂ_[31])) x₀
    have hd_pos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts ⟨4, by decide, heq.2.1⟩
    have hd_dvd : d ∣ 4 := heq.2.1.minimalPeriod_dvd
    have hd_le : d ≤ 4 := Nat.le_of_dvd (by decide) hd_dvd
    have hd_ne1 : d ≠ 1 := fun h1 ↦ hnfix (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    have hd_ne2 : d ≠ 2 := fun h2 ↦ hnfix ((isPeriodicPt_invSqMap_two_iff ha1 heq.1).mp
      (h2 ▸ Function.isPeriodicPt_minimalPeriod (invSqMap (1 : ℂ_[31])) x₀))
    have hd_ne3 : d ≠ 3 := fun h3 ↦ by rw [h3] at hd_dvd; norm_num at hd_dvd
    omega
  refine ⟨x₀, heq, hnfix, hmin, fun k ↦ ⟨?_, ?_⟩⟩
  · simpa [scaleRadius_one 31] using
      isSiegelDiskRadiusOn_iterate_invSqMap_of_three_le (by decide) ha1 heq.1 (by decide) heq.2.1 k
  · simpa [scaleRadius_one 31] using
      maxSiegelDisk_iterate_invSqMap_eq_ball_of_three_le (by decide) ha1 heq.1 (by decide) heq.2.1 k

/-- Complete $m$-cycle attractor and Siegel disk classification for nonzero `m`-periodic points
(`2 ≤ m`, `a ≠ 0`). -/
theorem periodicCycle_dynamics_main {p : ℕ} [Fact p.Prime] {a x₀ : ℂ_[p]} (ha : a ≠ 0)
    (hx : x₀ ≠ 0) {m : ℕ} (hm : 2 ≤ m)
    (hper : Function.IsPeriodicPt (invSqMap a) m x₀) :
    (p = 2 → ∀ k : ℕ,
      Dynamics.IsAttractor ((invSqMap a)^[m]) ((invSqMap a)^[k] x₀) ∧
        Metric.ball ((invSqMap a)^[k] x₀) (scaleRadius a) ⊆
          Dynamics.basin ((invSqMap a)^[m]) ((invSqMap a)^[k] x₀)) ∧
    (3 ≤ p → ∀ k : ℕ,
      Dynamics.IsSiegelDiskRadius ((invSqMap a)^[m]) ((invSqMap a)^[k] x₀)
          (scaleRadius a) ∧
        Dynamics.maxSiegelDisk ((invSqMap a)^[m]) ((invSqMap a)^[k] x₀) =
          Metric.ball ((invSqMap a)^[k] x₀) (scaleRadius a)) := by
  have hm1 : 1 ≤ m := by omega
  refine ⟨fun hp2 k ↦ ?_, fun hp3 k ↦ ?_⟩
  · subst hp2
    exact ⟨isAttractor_iterate_invSqMap_two ha hx hm1 hper k,
      ball_subset_basin_iterate_invSqMap_two ha hx hm1 hper k⟩
  · exact ⟨isSiegelDiskRadius_iterate_invSqMap_of_three_le hp3 ha hx hm1 hper k,
      maxSiegelDisk_iterate_invSqMap_eq_ball_of_three_le hp3 ha hx hm1 hper k⟩
end IteratedDerivativesAndCycles
end PadicComplex

end Papers.arxiv_2101_05750
