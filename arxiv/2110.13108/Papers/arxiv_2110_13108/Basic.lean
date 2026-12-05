module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn,
"Absolute compatibility and poincaré sphere", arXiv:2110.13108 (v1),
https://arxiv.org/abs/2110.13108. Original paper copyright (c) 2021 Anil Kumar Karn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Foundational $C^*$-Algebraic Orthogonality, Jordan Products, and Absolute Compatibility

This module develops the foundational $C^*$-algebraic theory of algebraic orthogonality, Jordan
products, and absolute compatibility in $[0, 1]_A$, including the order-theoretic characterization
of $a b = 0$, commutation with $*$-projections, and absolute compatibility of convex combinations
of projections.

## Main declarations

- `IsOrthogonalPair`, `isOrthogonalPair_of_isSelfAdjoint_iff`, `jordanProd`,
  `IsAbsolutelyCompatible`.
- `mul_eq_zero_iff_add_le_one_and_isAbsolutelyCompatible`,
  `IsAbsolutelyCompatible.commute_abs`,
  `IsAbsolutelyCompatible.jordanProd_eq`,
  `IsAbsolutelyCompatible.jordanProd_eq_posPart`,
  `IsAbsolutelyCompatible.add_mul_one_sub_eq`,
  `isAbsolutelyCompatible_of_isStarProjection_left_iff`,
  `isAbsolutelyCompatible_of_isStarProjection_right_iff`,
  `isAbsolutelyCompatible_convex_combination_isStarProjection`.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`, Section 1, lines 66–88, 95):
  * Line 66: `IsOrthogonalPair`, `isOrthogonalPair_of_isSelfAdjoint_iff`.
  * Line 68: `IsAbsolutelyCompatible`,
    `mul_eq_zero_iff_add_le_one_and_isAbsolutelyCompatible`.
  * Line 69: `isAbsolutelyCompatible_of_isStarProjection_left_iff`,
    `isAbsolutelyCompatible_of_isStarProjection_left_iff_of_norm_le_one`.
  * Line 87: `isAbsolutelyCompatible_convex_combination_isStarProjection`.
  * Line 95: `jordanProd`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder NNReal

namespace Papers.arxiv_2110_13108

open CStarAlgebra

section OrthogonalAndJordan

/-- Two elements $a, b$ are **algebraically orthogonal** if $a^* b = 0$ and $a b^* = 0$. -/
def IsOrthogonalPair {A : Type*} [Mul A] [Zero A] [Star A] (a b : A) : Prop :=
  star a * b = 0 ∧ a * star b = 0

/-- Definitional unfolding of `IsOrthogonalPair`. -/
theorem isOrthogonalPair_def {A : Type*} [Mul A] [Zero A] [Star A] (a b : A) :
    IsOrthogonalPair a b = (star a * b = 0 ∧ a * star b = 0) := by rfl

/-- Characterization of `IsOrthogonalPair`. -/
@[simp, grind =] theorem isOrthogonalPair_iff {A : Type*} [Mul A] [Zero A] [Star A] {a b : A} :
    IsOrthogonalPair a b ↔ star a * b = 0 ∧ a * star b = 0 := by rfl

/-- Symmetry of algebraic orthogonality in a $*$-multiplicative type with zero. -/
theorem IsOrthogonalPair.symm {A : Type*} [NonUnitalNonAssocSemiring A] [StarRing A] {a b : A}
    (h : IsOrthogonalPair a b) : IsOrthogonalPair b a :=
  ⟨by simpa only [star_mul, star_star, star_zero] using congrArg star h.1,
    by simpa only [star_mul, star_star, star_zero] using congrArg star h.2⟩

/-- Self-adjoint elements $a, b$ are algebraically orthogonal iff $a b = 0$. -/
theorem isOrthogonalPair_of_isSelfAdjoint_iff {A : Type*} [MulZeroClass A] [StarMul A] {a b : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) : IsOrthogonalPair a b ↔ a * b = 0 := by
  rw [isOrthogonalPair_iff, ha.star_eq, hb.star_eq, and_self]

/-- The **Jordan product** $a \circ b = \frac{1}{2}(a b + b a)$ on an $\mathbb{R}$-module ring. -/
noncomputable def jordanProd {A : Type*} [Ring A] [Module ℝ A] (a b : A) : A :=
  (1 / 2 : ℝ) • (a * b + b * a)

/-- Definitional unfolding of `jordanProd`. -/
theorem jordanProd_def {A : Type*} [Ring A] [Module ℝ A] (a b : A) :
    jordanProd a b = (1 / 2 : ℝ) • (a * b + b * a) := by rfl

/-- Twice the Jordan product equals the anticommutator $a b + b a$. -/
theorem two_smul_jordanProd {A : Type*} [Ring A] [Module ℝ A] (a b : A) :
    jordanProd a b + jordanProd a b = a * b + b * a := by
  rw [jordanProd_def, ← two_smul ℝ, smul_smul]; norm_num

/-- Commutativity of the Jordan product: $a \circ b = b \circ a$. -/
theorem jordanProd_comm {A : Type*} [Ring A] [Module ℝ A] (a b : A) :
    jordanProd a b = jordanProd b a := by rw [jordanProd_def, jordanProd_def, add_comm]

/-- Self-adjointness of the Jordan product of two self-adjoint elements. -/
theorem isSelfAdjoint_jordanProd {A : Type*} [Ring A] [StarRing A] [Module ℝ A]
    [StarModule ℝ A] {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    IsSelfAdjoint (jordanProd a b) := by
  rw [jordanProd_def, IsSelfAdjoint, star_smul, star_trivial, star_add, star_mul,
    star_mul, ha.star_eq, hb.star_eq, add_comm]

/-- Subalgebras over $\mathbb{R}$ are closed under the Jordan product. -/
theorem jordanProd_mem {A S : Type*} [Ring A] [Module ℝ A] [IsScalarTower ℝ A A]
    [SetLike S A] [SubringClass S A] {s : S} {a b : A} (ha : a ∈ s) (hb : b ∈ s)
    (h_half : ((1 / 2 : ℝ) • (1 : A)) ∈ s) :
    jordanProd a b ∈ s := by
  have h : jordanProd a b = ((1 / 2 : ℝ) • (1 : A)) * (a * b + b * a) := by
    rw [smul_mul_assoc, one_mul, jordanProd_def]
  rw [h]
  exact mul_mem h_half (add_mem (mul_mem ha hb) (mul_mem hb ha))

/-- The Jordan product of an element with itself equals its square: $a \circ a = a^2$. -/
@[simp, grind =] theorem jordanProd_self {A : Type*} [Ring A] [Module ℝ A] (a : A) :
    jordanProd a a = a ^ 2 := by
  rw [jordanProd_def, ← two_smul ℝ (a * a), smul_smul]; norm_num [sq]

/-- When $a$ and $b$ commute, $a \circ b = a b$. -/
theorem jordanProd_eq_mul_of_commute {A : Type*} [Ring A] [Module ℝ A] {a b : A}
    (h : Commute a b) : jordanProd a b = a * b := by
  rw [jordanProd_def, ← h.eq, ← two_smul ℝ (a * b), smul_smul]; norm_num

/-- Left annihilation of `0` under the Jordan product. -/
@[simp] theorem jordanProd_zero_left {A : Type*} [Ring A] [Module ℝ A] (b : A) :
    jordanProd 0 b = 0 := by simp [jordanProd_def]

/-- Right annihilation of `0` under the Jordan product. -/
@[simp] theorem jordanProd_zero_right {A : Type*} [Ring A] [Module ℝ A] (a : A) :
    jordanProd a 0 = 0 := by simp [jordanProd_def]

end OrthogonalAndJordan

section AbsoluteCompatibility

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma smul_two_injective {x y : A} (h : (2 : ℕ) • x = (2 : ℕ) • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul ℝ 2 x, ← Nat.cast_smul_eq_nsmul ℝ 2 y, Nat.cast_ofNat] at h
  simpa [smul_smul] using congrArg ((1 / 2 : ℝ) • ·) h

private lemma sq_le_self_of_nonneg_of_le_one {x : A} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ^ 2 ≤ x := by
  simpa [sq] using mul_self_le_of_nonneg_of_norm_le_one hx0
    ((norm_le_one_iff_of_nonneg x hx0).mpr hx1)

private lemma le_one_of_sq_le_self {x : A} (hx0 : 0 ≤ x) (hsq : x ^ 2 ≤ x) : x ≤ 1 := by
  have hsa : IsSelfAdjoint x := hx0.isSelfAdjoint
  rw [CFC.le_one_iff (R := ℝ) x hsa]
  have hcfc : cfc (fun t : ℝ ↦ t ^ 2) x ≤ cfc (fun t : ℝ ↦ t) x := by
    simpa only [cfc_pow_id (R := ℝ) x 2 hsa, cfc_id' ℝ x hsa] using hsq
  rw [cfc_le_iff (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ t) x] at hcfc
  intro t ht
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hx0 ht
  have htsq : t ^ 2 ≤ t := hcfc t ht
  nlinarith

/-- Two elements $a, b \in A$ are **absolutely compatible** if $0 \le a \le 1$, $0 \le b \le 1$,
and $|a - b| + |1 - a - b| = 1$. -/
def IsAbsolutelyCompatible (a b : A) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ CFC.abs (a - b) + CFC.abs (1 - a - b) = 1

/-- Definitional unfolding of `IsAbsolutelyCompatible`. -/
theorem isAbsolutelyCompatible_def (a b : A) :
    IsAbsolutelyCompatible a b =
      (0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ CFC.abs (a - b) + CFC.abs (1 - a - b) = 1) := by rfl

/-- Characterization of `IsAbsolutelyCompatible`. -/
@[grind =] theorem isAbsolutelyCompatible_iff {a b : A} :
    IsAbsolutelyCompatible a b ↔
      0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ CFC.abs (a - b) + CFC.abs (1 - a - b) = 1 := by rfl

/-- Lower bound $0 \le a$ for the first component of an absolutely compatible pair. -/
theorem IsAbsolutelyCompatible.nonneg_left {a b : A} (h : IsAbsolutelyCompatible a b) : 0 ≤ a :=
  h.1

/-- Upper bound $a \le 1$ for the first component of an absolutely compatible pair. -/
theorem IsAbsolutelyCompatible.le_one_left {a b : A} (h : IsAbsolutelyCompatible a b) : a ≤ 1 :=
  h.2.1

/-- Lower bound $0 \le b$ for the second component of an absolutely compatible pair. -/
theorem IsAbsolutelyCompatible.nonneg_right {a b : A} (h : IsAbsolutelyCompatible a b) : 0 ≤ b :=
  h.2.2.1

/-- Upper bound $b \le 1$ for the second component of an absolutely compatible pair. -/
theorem IsAbsolutelyCompatible.le_one_right {a b : A} (h : IsAbsolutelyCompatible a b) : b ≤ 1 :=
  h.2.2.2.1

/-- Modulus identity $|a - b| + |1 - a - b| = 1$ for an absolutely compatible pair. -/
theorem IsAbsolutelyCompatible.abs_add_abs_eq_one {a b : A} (h : IsAbsolutelyCompatible a b) :
    CFC.abs (a - b) + CFC.abs (1 - a - b) = 1 := h.2.2.2.2

/-- Symmetry of absolute compatibility. -/
theorem IsAbsolutelyCompatible.symm {a b : A} (h : IsAbsolutelyCompatible a b) :
    IsAbsolutelyCompatible b a := by
  refine ⟨h.nonneg_right, h.le_one_right, h.nonneg_left, h.le_one_left, ?_⟩
  rw [show b - a = -(a - b) by abel, CFC.abs_neg, show 1 - b - a = 1 - a - b by abel,
    h.abs_add_abs_eq_one]

/-- Complement symmetry: $a, b$ absolutely compatible implies $1 - a, 1 - b$ absolutely
compatible. -/
theorem IsAbsolutelyCompatible.one_sub {a b : A} (h : IsAbsolutelyCompatible a b) :
    IsAbsolutelyCompatible (1 - a) (1 - b) := by
  refine ⟨sub_nonneg.mpr h.le_one_left, sub_le_self 1 h.nonneg_left,
    sub_nonneg.mpr h.le_one_right, sub_le_self 1 h.nonneg_right, ?_⟩
  rw [show (1 - a) - (1 - b) = -(a - b) by abel,
    show 1 - (1 - a) - (1 - b) = -(1 - a - b) by abel,
    CFC.abs_neg, CFC.abs_neg, h.abs_add_abs_eq_one]

private lemma map_cfcAbs {B F : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [FunLike F A B] [AlgHomClass F ℂ A B] [StarHomClass F A B] (φ : F) (x : A) :
    φ (CFC.abs x) = CFC.abs (φ x) := by
  let ψ : A →⋆ₐ[ℂ] B := StarAlgHom.ofClass φ
  have hcont : Continuous ψ := map_continuous ψ
  let φR : A →⋆ₐ[ℝ] B := ψ.restrictScalars ℝ
  have hcontR : Continuous φR := hcont
  have hmap : φR (CFC.sqrt (star x * x)) = CFC.sqrt (φR (star x * x)) := by
    rw [CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg x),
      CFC.sqrt_eq_real_sqrt _ (by rw [map_mul, map_star]; exact star_mul_self_nonneg (φR x)),
      cfcₙ_eq_cfc, cfcₙ_eq_cfc,
      StarAlgHomClass.map_cfc φR Real.sqrt (star x * x)
        Real.continuous_sqrt.continuousOn hcontR (.star_mul_self x)
        ((IsSelfAdjoint.star_mul_self x).map φR)]
  simpa only [CFC.abs, φR, ψ, StarAlgHom.restrictScalars_apply, StarAlgHom.coe_ofClass,
    map_mul, map_star] using hmap

/-- Unital $*$-algebra homomorphisms between $C^*$-algebras preserve absolute compatibility. -/
theorem IsAbsolutelyCompatible.map {B F : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [FunLike F A B] [AlgHomClass F ℂ A B] [StarHomClass F A B]
    {a b : A} (h : IsAbsolutelyCompatible a b) (φ : F) : IsAbsolutelyCompatible (φ a) (φ b) := by
  have hmono : Monotone (StarAlgHom.ofClass φ : A →⋆ₐ[ℂ] B) :=
    OrderHomClass.mono (StarAlgHom.ofClass φ : A →⋆ₐ[ℂ] B)
  refine ⟨by simpa using hmono h.nonneg_left, by simpa using hmono h.le_one_left,
    by simpa using hmono h.nonneg_right, by simpa using hmono h.le_one_right, ?_⟩
  simpa only [map_add, map_sub, map_one, map_cfcAbs] using congrArg φ h.abs_add_abs_eq_one

/-- Unital $*$-algebra equivalences preserve and reflect absolute compatibility. -/
@[simp] theorem isAbsolutelyCompatible_map_starAlgEquiv_iff {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (e : A ≃⋆ₐ[ℂ] B) {a b : A} :
    IsAbsolutelyCompatible (e a) (e b) ↔ IsAbsolutelyCompatible a b :=
  ⟨fun h ↦ by simpa using h.map e.symm, fun h ↦ h.map e⟩

/-- Conjugation by a linear isometric equivalence preserves and reflects absolute compatibility. -/
theorem isAbsolutelyCompatible_conjStarAlgEquiv_iff
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : H ≃ₗᵢ[ℂ] K) {a b : H →L[ℂ] H} :
    IsAbsolutelyCompatible (e.conjStarAlgEquiv a) (e.conjStarAlgEquiv b) ↔
      IsAbsolutelyCompatible a b := isAbsolutelyCompatible_map_starAlgEquiv_iff e.conjStarAlgEquiv

/-- Order-theoretic characterization of orthogonality in $[0, 1]_A$: for $0 \le a, b \le 1$,
$a b = 0$ holds if and only if $a + b \le 1$ and $|a - b| + |1 - a - b| = 1$. -/
theorem mul_eq_zero_iff_add_le_one_and_isAbsolutelyCompatible {a b : A}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b = 0 ↔ a + b ≤ 1 ∧ CFC.abs (a - b) + CFC.abs (1 - a - b) = 1 := by
  have ha_sa : IsSelfAdjoint a := ha0.isSelfAdjoint
  have hb_sa : IsSelfAdjoint b := hb0.isSelfAdjoint
  refine ⟨fun hab0 ↦ ?_, fun ⟨hab1, habs⟩ ↦ ?_⟩
  · have hba0 : b * a = 0 := by
      simpa only [star_mul, ha_sa.star_eq, hb_sa.star_eq, star_zero] using congrArg star hab0
    have hsq0 : (a + b) * (a + b) = star (a - b) * (a - b) := by
      rw [star_sub, ha_sa.star_eq, hb_sa.star_eq]; noncomm_ring [hab0, hba0]
    have habs_diff : CFC.abs (a - b) = a + b := by
      rw [CFC.abs]
      exact CFC.sqrt_unique hsq0 (add_nonneg ha0 hb0)
    have hle1 : a + b ≤ 1 := le_one_of_sq_le_self (add_nonneg ha0 hb0) <| by
      rw [show (a + b) ^ 2 = a ^ 2 + b ^ 2 by noncomm_ring [hab0, hba0]]
      exact add_le_add (sq_le_self_of_nonneg_of_le_one ha0 ha1)
        (sq_le_self_of_nonneg_of_le_one hb0 hb1)
    have h1ab : 0 ≤ 1 - a - b := by rw [sub_sub]; exact sub_nonneg.mpr hle1
    refine ⟨hle1, ?_⟩
    rw [habs_diff, CFC.abs_of_nonneg _ h1ab]; abel
  · have h1ab : 0 ≤ 1 - a - b := by rw [sub_sub]; exact sub_nonneg.mpr hab1
    rw [CFC.abs_of_nonneg _ h1ab] at habs
    have habs_diff : CFC.abs (a - b) = a + b := by
      calc CFC.abs (a - b) = (CFC.abs (a - b) + (1 - a - b)) - (1 - a - b) := by abel
        _ = a + b := by rw [habs]; abel
    have hsq : (a - b) * (a - b) = (a + b) * (a + b) := by
      simpa only [star_sub, ha_sa.star_eq, hb_sa.star_eq] using
        (CFC.abs_mul_abs (a - b)).symm.trans (by rw [habs_diff])
    have hanti : a * b + b * a = 0 := smul_two_injective <| by
      rw [smul_zero, two_nsmul]
      exact (by noncomm_ring : _ = (a + b) * (a + b) - (a - b) * (a - b)).trans
        (sub_eq_zero.mpr hsq.symm)
    have hab_neg : a * b = -(b * a) := eq_neg_of_add_eq_zero_left hanti
    have hcomm_sq : Commute (a * a) b := by
      change (a * a) * b = b * (a * a)
      calc (a * a) * b = a * (a * b) := mul_assoc a a b
        _ = a * (-(b * a)) := by rw [hab_neg]
        _ = (-(a * b)) * a := by noncomm_ring
        _ = (b * a) * a := by rw [hab_neg, neg_neg]
        _ = b * (a * a) := mul_assoc b a a
    have hcomm_sqrt : Commute (CFC.sqrt (a * a)) b := by
      change Commute (cfcₙ (⇑NNReal.sqrt) (a * a)) b
      rw [cfcₙ_eq_cfc]
      exact hcomm_sq.cfc_nnreal NNReal.sqrt
    have hcomm_a : Commute a b := by rwa [CFC.sqrt_mul_self a ha0] at hcomm_sqrt
    rw [← hcomm_a.eq] at hanti
    exact smul_two_injective (by rw [smul_zero, two_nsmul]; exact hanti)

/-- Bundled corollary: for $0 \le a, b \le 1$, $a b = 0 \iff a + b \le 1 \wedge
\mathrm{IsAbsolutelyCompatible}\,a\,b$. -/
theorem mul_eq_zero_iff_add_le_one_and_isAbsolutelyCompatible' {a b : A}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b = 0 ↔ a + b ≤ 1 ∧ IsAbsolutelyCompatible a b := by
  rw [mul_eq_zero_iff_add_le_one_and_isAbsolutelyCompatible ha0 ha1 hb0 hb1,
    isAbsolutelyCompatible_iff]; tauto

private lemma abs_diff_eq_one_sub_abs_sum_sub_one {a b : A} (h : IsAbsolutelyCompatible a b) :
    CFC.abs (a - b) = 1 - CFC.abs (a + b - 1) := by
  have hsum := h.abs_add_abs_eq_one
  rw [show 1 - a - b = -(a + b - 1) by abel, CFC.abs_neg] at hsum; exact eq_sub_of_add_eq hsum

/-- If $a$ and $b$ are absolutely compatible, then $|a - b|$ and $|a + b - 1|$ commute. -/
theorem IsAbsolutelyCompatible.commute_abs {a b : A} (h : IsAbsolutelyCompatible a b) :
    Commute (CFC.abs (a - b)) (CFC.abs (a + b - 1)) := by
  rw [abs_diff_eq_one_sub_abs_sum_sub_one h]; exact (Commute.one_left _).sub_left (Commute.refl _)

/-- If $a$ and $b$ are absolutely compatible, then
$2(a \circ b) = a b + b a = |a + b - 1| + (a + b - 1)$. -/
theorem IsAbsolutelyCompatible.jordanProd_eq {a b : A} (h : IsAbsolutelyCompatible a b) :
    (2 : ℕ) • jordanProd a b = CFC.abs (a + b - 1) + (a + b - 1) := by
  have ha_sa : IsSelfAdjoint a := h.nonneg_left.isSelfAdjoint
  have hb_sa : IsSelfAdjoint b := h.nonneg_right.isSelfAdjoint
  have hd_sq : (a - b) * (a - b) = (1 - CFC.abs (a + b - 1)) * (1 - CFC.abs (a + b - 1)) := by
    rw [← abs_diff_eq_one_sub_abs_sum_sub_one h, CFC.abs_mul_abs, star_sub,
      ha_sa.star_eq, hb_sa.star_eq]
  have hs_sq : CFC.abs (a + b - 1) * CFC.abs (a + b - 1) = (a + b - 1) * (a + b - 1) := by
    rw [CFC.abs_mul_abs, ((ha_sa.add hb_sa).sub (.one A)).star_eq]
  rw [show (2 : ℕ) • jordanProd a b = a * b + b * a by
    rw [jordanProd_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num]
  apply smul_two_injective; rw [two_nsmul, two_nsmul]
  calc (a * b + b * a) + (a * b + b * a)
      = 1 + (a + b - 1) * (a + b - 1) - (a - b) * (a - b) + (2 : ℕ) • (a + b - 1) := by
        rw [two_nsmul]; noncomm_ring
    _ = (CFC.abs (a + b - 1) + (a + b - 1)) + (CFC.abs (a + b - 1) + (a + b - 1)) := by
        rw [← hs_sq, hd_sq, two_nsmul]; noncomm_ring

/-- Positive-part form $a \circ b = (a + b - 1)^+$ for an absolutely compatible pair. -/
theorem IsAbsolutelyCompatible.jordanProd_eq_posPart {a b : A} (h : IsAbsolutelyCompatible a b) :
    jordanProd a b = (a + b - 1)⁺ :=
  smul_two_injective <| by
    rw [h.jordanProd_eq, CFC.abs_add_self (a + b - 1)
      ((h.nonneg_left.isSelfAdjoint.add h.nonneg_right.isSelfAdjoint).sub (.one A))]

/-- Defect identity $a(1 - a) + b(1 - b) = |a + b - 1| \cdot |a - b|$ for an absolutely compatible
pair. -/
theorem IsAbsolutelyCompatible.add_mul_one_sub_eq {a b : A} (h : IsAbsolutelyCompatible a b) :
    a * (1 - a) + b * (1 - b) = CFC.abs (a + b - 1) * CFC.abs (a - b) := by
  have ha_sa : IsSelfAdjoint a := h.nonneg_left.isSelfAdjoint
  have hb_sa : IsSelfAdjoint b := h.nonneg_right.isSelfAdjoint
  have habs_d := abs_diff_eq_one_sub_abs_sum_sub_one h
  have hd_sq : (a - b) * (a - b) = CFC.abs (a - b) * CFC.abs (a - b) := by
    rw [CFC.abs_mul_abs, star_sub, ha_sa.star_eq, hb_sa.star_eq]
  have hs_sq : (a + b - 1) * (a + b - 1) = CFC.abs (a + b - 1) * CFC.abs (a + b - 1) := by
    rw [CFC.abs_mul_abs, ((ha_sa.add hb_sa).sub (.one A)).star_eq]
  apply smul_two_injective; rw [two_nsmul, two_nsmul]
  calc (a * (1 - a) + b * (1 - b)) + (a * (1 - a) + b * (1 - b))
      = 1 - (a + b - 1) * (a + b - 1) - (a - b) * (a - b) := by noncomm_ring
    _ = CFC.abs (a + b - 1) * (1 - CFC.abs (a + b - 1)) +
          CFC.abs (a + b - 1) * (1 - CFC.abs (a + b - 1)) := by
        rw [hs_sq, hd_sq, habs_d]; noncomm_ring
    _ = CFC.abs (a + b - 1) * CFC.abs (a - b) + CFC.abs (a + b - 1) * CFC.abs (a - b) := by
        rw [← habs_d]

/-- A $*$-projection $p \in A$ is absolutely compatible with $a \in [0, 1]_A$ iff $a p = p a$. -/
theorem isAbsolutelyCompatible_of_isStarProjection_left_iff {p a : A}
    (hp : IsStarProjection p) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsAbsolutelyCompatible p a ↔ Commute a p := by
  have ha_sa : IsSelfAdjoint a := ha0.isSelfAdjoint
  have hp_idem : p * p = p := hp.isIdempotentElem.eq
  have hp_sa : IsSelfAdjoint p := hp.isSelfAdjoint
  have hp1p : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp_idem, sub_self]
  have h1pp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp_idem, sub_self]
  refine ⟨fun h ↦ ?_, fun hcomm ↦ ?_⟩
  · set d := p - a; set s := 1 - p - a
    have hs_eq : CFC.abs s = 1 - CFC.abs d := eq_sub_of_add_eq' h.abs_add_abs_eq_one
    have hd_sq : CFC.abs d * CFC.abs d = d * d := by
      rw [CFC.abs_mul_abs, star_sub, hp_sa.star_eq, ha_sa.star_eq]
    have hs_sq : CFC.abs s * CFC.abs s = s * s := by
      rw [CFC.abs_mul_abs, ((IsSelfAdjoint.one A |>.sub hp_sa).sub ha_sa).star_eq]
    have habs_eq : CFC.abs d = a + p - a * p - p * a := by
      have h1 : d * d - s * s = (2 : ℕ) • CFC.abs d - 1 := by
        rw [← hd_sq, ← hs_sq, hs_eq, two_nsmul]; noncomm_ring
      have h2 : d * d - s * s = (2 : ℕ) • (a + p - a * p - p * a) - 1 := by
        dsimp only [d, s]; rw [two_nsmul]; noncomm_ring
      have h2' : (2 : ℕ) • (a + p - a * p - p * a) - 1 = d * d - s * s := by rw [h2]
      exact smul_two_injective (sub_left_injective (h1.symm.trans h2'.symm))
    set x := (1 - p) * a * (1 - p); set y := p * (1 - a) * p
    have hxy : CFC.abs d = x + y := by
      rw [habs_eq]; dsimp only [x, y]
      have hxp : (1 - p) * a * (1 - p) = a - p * a - a * p + p * a * p := by noncomm_ring
      have hyp : p * (1 - a) * p = p * p - p * a * p := by noncomm_ring
      rw [hxp, hyp, hp_idem]; abel
    have hpx : p * x = 0 := by
      dsimp only [x]; rw [← mul_assoc, ← mul_assoc, hp1p, zero_mul, zero_mul]
    have hxp : x * p = 0 := by
      dsimp only [x]; rw [mul_assoc, h1pp, mul_zero]
    have hpy : p * y = y := by
      dsimp only [y]; rw [← mul_assoc, ← mul_assoc, hp_idem]
    have hyp : y * p = y := by
      dsimp only [y]; rw [mul_assoc, hp_idem]
    have hp_abs_sq : p * (CFC.abs d * CFC.abs d) * p = y * y := by
      calc p * (CFC.abs d * CFC.abs d) * p
          = (p * CFC.abs d) * (CFC.abs d * p) := by simp only [mul_assoc]
        _ = (p * (x + y)) * ((x + y) * p) := by rw [hxy]
        _ = y * y := by rw [mul_add, hpx, zero_add, hpy, add_mul, hxp, zero_add, hyp]
    have hterm0 : p * a * (1 - p) * a * p = 0 := by
      have hp_d_sq : p * (d * d) * p = y * y + p * a * (1 - p) * a * p := by
        dsimp only [d, y]
        have h1 : p * ((p - a) * (p - a)) * p =
            p * p * p * p - p * p * a * p - p * a * p * p + p * a * a * p := by noncomm_ring
        have h2 : (p * (1 - a) * p) * (p * (1 - a) * p) + p * a * (1 - p) * a * p =
            p * p * p * p - p * p * a * p - p * a * p * p + p * a * a * p := by
          have hp2 : p * (1 - a) * p * (p * (1 - a) * p) =
              p * (1 - a) * (p * p) * (1 - a) * p := by simp only [mul_assoc]
          rw [hp2, hp_idem]; noncomm_ring; simp only [hp_idem]
          rw [← mul_assoc p p (a * p), hp_idem]; abel
        rw [h1, h2]
      exact add_left_cancel ((hp_abs_sq.symm.trans (by rw [hd_sq, hp_d_sq])).symm.trans
        (add_zero (y * y)).symm)
    have hz0 : (1 - p) * a * p = 0 := star_mul_self_eq_zero.mp <| by
      calc star ((1 - p) * a * p) * ((1 - p) * a * p)
          = p * a * ((1 - p) * (1 - p)) * a * p := by
            simp only [star_mul, star_sub, star_one, hp_sa.star_eq, ha_sa.star_eq, mul_assoc]
        _ = 0 := by rw [hp.one_sub.isIdempotentElem.eq, hterm0]
    have hap : a * p = p * a * p := sub_eq_zero.mp <| by
      simpa only [sub_mul, one_mul] using hz0
    have hpa : p * a = p * a * p := by
      simpa only [star_mul, hp_sa.star_eq, ha_sa.star_eq, mul_assoc] using congrArg star hap
    exact hap.trans hpa.symm
  · refine ⟨hp.nonneg, hp.le_one, ha0, ha1, ?_⟩
    have hcomm_1p : Commute a (1 - p) := (Commute.one_right a).sub_right hcomm
    have hcomm_1a : Commute (1 - a) p := (Commute.one_left p).sub_left hcomm
    have hcomm_1a_1p : Commute (1 - a) (1 - p) := (Commute.one_right (1 - a)).sub_right hcomm_1a
    set u := a * (1 - p) + (1 - a) * p; set v := (1 - a) * (1 - p) + a * p
    have hu0 : 0 ≤ u := add_nonneg (hcomm_1p.mul_nonneg ha0 (sub_nonneg.mpr hp.le_one))
      (hcomm_1a.mul_nonneg (sub_nonneg.mpr ha1) hp.nonneg)
    have hv0 : 0 ≤ v := add_nonneg
      (hcomm_1a_1p.mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hp.le_one))
      (hcomm.mul_nonneg ha0 hp.nonneg)
    have hap : p * a = a * p := hcomm.symm.eq
    have ha_p_a : a * p * a = a * a * p := by rw [mul_assoc, hap, ← mul_assoc]
    have habs_u : CFC.abs (p - a) = u := by
      rw [CFC.abs]
      refine CFC.sqrt_unique ?_ hu0
      rw [star_sub, hp_sa.star_eq, ha_sa.star_eq]; dsimp only [u]
      have h1 : (a * (1 - p) + (1 - a) * p) * (a * (1 - p) + (1 - a) * p) =
          a * a - 2 • (a * (p * a)) + p * a - 2 • (a * (a * p)) +
            4 • (a * (p * (a * p))) - 2 • (p * (a * p)) + a * p - 2 • (a * (p * p)) + p * p := by
        noncomm_ring
      have h2 : (p - a) * (p - a) = p * p - p * a - a * p + a * a := by noncomm_ring
      rw [h1, h2]
      simp only [← mul_assoc]
      rw [hp_idem, hap, ha_p_a]
      simp only [mul_assoc, hp_idem]
      module
    have habs_v : CFC.abs (1 - p - a) = v := by
      rw [CFC.abs]
      refine CFC.sqrt_unique ?_ hv0
      rw [((IsSelfAdjoint.one A |>.sub hp_sa).sub ha_sa).star_eq]; dsimp only [v]
      have h1 : ((1 - a) * (1 - p) + a * p) * ((1 - a) * (1 - p) + a * p) =
          1 - 2 • a - 2 • p + 5 • (a * p) + a * a + p * a - 2 • (a * (p * a)) +
            p * p - 2 • (a * (p * p)) - 2 • (a * (a * p)) - 2 • (p * (a * p)) +
            4 • (a * (p * (a * p))) := by noncomm_ring
      have h2 : (1 - p - a) * (1 - p - a) =
          1 - 2 • a - 2 • p + p * p + p * a + a * p + a * a := by noncomm_ring
      rw [h1, h2]
      simp only [← mul_assoc]
      rw [hp_idem, hap, ha_p_a]
      simp only [mul_assoc, hp_idem]
      module
    rw [habs_u, habs_v]; dsimp only [u, v]; noncomm_ring

/-- Right-projection version: for $0 \le a \le 1$ and a $*$-projection $p$, $a$ is absolutely
compatible with $p$ iff $a p = p a$. -/
theorem isAbsolutelyCompatible_of_isStarProjection_right_iff {a p : A}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp : IsStarProjection p) :
    IsAbsolutelyCompatible a p ↔ Commute a p :=
  ⟨fun h ↦ (isAbsolutelyCompatible_of_isStarProjection_left_iff hp ha0 ha1).mp h.symm,
    fun h ↦ ((isAbsolutelyCompatible_of_isStarProjection_left_iff hp ha0 ha1).mpr h).symm⟩

/-- Norm-bounded formulation: a $*$-projection $p$ is absolutely compatible with a positive element
$a$ satisfying $\|a\| \le 1$ iff $a p = p a$. -/
theorem isAbsolutelyCompatible_of_isStarProjection_left_iff_of_norm_le_one {p a : A}
    (hp : IsStarProjection p) (ha0 : 0 ≤ a) (ha1 : ‖a‖ ≤ 1) :
    IsAbsolutelyCompatible p a ↔ Commute a p :=
  isAbsolutelyCompatible_of_isStarProjection_left_iff hp ha0
    ((norm_le_one_iff_of_nonneg a ha0).mp ha1)

/-- Norm-bounded right-projection formulation. -/
theorem isAbsolutelyCompatible_of_isStarProjection_right_iff_of_norm_le_one {a p : A}
    (ha0 : 0 ≤ a) (ha1 : ‖a‖ ≤ 1) (hp : IsStarProjection p) :
    IsAbsolutelyCompatible a p ↔ Commute a p :=
  isAbsolutelyCompatible_of_isStarProjection_right_iff ha0
    ((norm_le_one_iff_of_nonneg a ha0).mp ha1) hp

private lemma abs_two_smul_sub_one_of_isStarProjection {p : A} (hp : IsStarProjection p) :
    CFC.abs ((2 : ℝ) • p - 1) = 1 := by
  have hsa : IsSelfAdjoint ((2 : ℝ) • p - 1) :=
    (IsSelfAdjoint.smul (by simp : IsSelfAdjoint (2 : ℝ)) hp.isSelfAdjoint).sub (.one A)
  rw [CFC.abs]
  refine CFC.sqrt_unique ?_ zero_le_one
  rw [hsa.star_eq, one_mul, two_smul ℝ p]
  have h1 : (p + p - 1) * (p + p - 1) = 1 - 4 • p + 4 • (p * p) := by noncomm_ring
  rw [h1, hp.isIdempotentElem.eq]; module

/-- For $*$-projections $p, q \in A$ and $t \in [0, 1]$, $(1 - t) p + t q$ and
$(1 - t) p + t (1 - q)$ are absolutely compatible. -/
theorem isAbsolutelyCompatible_convex_combination_isStarProjection {p q : A} {t : ℝ}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsAbsolutelyCompatible ((1 - t) • p + t • q) ((1 - t) • p + t • (1 - q)) := by
  have ht10 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hle1 {r : A} (hr : IsStarProjection r) : (1 - t) • p + t • r ≤ 1 := by
    calc (1 - t) • p + t • r ≤ (1 - t) • (1 : A) + t • (1 : A) := add_le_add
          (smul_le_smul_of_nonneg_left hp.le_one ht10) (smul_le_smul_of_nonneg_left hr.le_one ht0)
      _ = 1 := by rw [← add_smul]; simp
  refine ⟨add_nonneg (smul_nonneg ht10 hp.nonneg) (smul_nonneg ht0 hq.nonneg), hle1 hq,
    add_nonneg (smul_nonneg ht10 hp.nonneg) (smul_nonneg ht0 hq.one_sub.nonneg), hle1 hq.one_sub,
    ?_⟩
  have hdiff : ((1 - t) • p + t • q) - ((1 - t) • p + t • (1 - q)) = t • ((2 : ℝ) • q - 1) := by
    rw [two_smul]; module
  have hsum : 1 - ((1 - t) • p + t • q) - ((1 - t) • p + t • (1 - q)) =
      -((1 - t) • ((2 : ℝ) • p - 1)) := by rw [two_smul]; module
  lift t to ℝ≥0 using ht0 with tn
  lift (1 - (tn : ℝ)) to ℝ≥0 using ht10 with sn hsn
  rw [hdiff, hsum, CFC.abs_neg]
  change CFC.abs ((tn : ℝ) • ((2 : ℝ) • q - 1)) + CFC.abs ((sn : ℝ) • ((2 : ℝ) • p - 1)) = 1
  rw [← NNReal.smul_def, ← NNReal.smul_def, CFC.abs_smul_nonneg, CFC.abs_smul_nonneg,
    abs_two_smul_sub_one_of_isStarProjection hq, abs_two_smul_sub_one_of_isStarProjection hp,
    NNReal.smul_def, NNReal.smul_def, ← add_smul, hsn, add_sub_cancel, one_smul]

end AbsoluteCompatibility

end Papers.arxiv_2110_13108
