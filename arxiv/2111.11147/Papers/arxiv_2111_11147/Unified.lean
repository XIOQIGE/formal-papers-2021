module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "Loxodromes on
   Twisted Surfaces in Lorentz-Minkowski 3-Space", arXiv:2111.11147,
   https://arxiv.org/abs/2111.11147. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11147.TypeOne
public import Papers.arxiv_2111_11147.TypeTwo
public import Papers.arxiv_2111_11147.TypeThree

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Unified `b = 0` Loxodrome Equation and Joint Non-Vacuity (`arXiv:2111.11147`, Theorem 5)

Formalizes Theorem 5 (`(31)`) unifying the `b = 0` loxodrome differential equations across
Type-I, Type-II, and Type-III twisted surfaces in Lorentz-Minkowski 3-space $E_1^3$, proves the
causal-signature exclusion lemmas for inadmissible `(p, q, r)` combinations when `b = 0`, and
establishes joint non-vacuity across every admissible `(t, p, q, r)` signature.

## Main declarations

- `TwistedSurfaceType`, `twistedSurface`, `twistedC`, `IsAdmissibleBZeroCausal`: unified
  surface-family dispatch and admissible `b = 0` causal signatures.
- `typeI_b_zero_not_timelike_meridian`, `typeII_b_zero_not_timelike_meridian`,
  `typeIII_b_zero_not_spacelike_surface_or_meridian`, `isAdmissibleBZeroCausal_of_isLoxodromeAt`:
  exclusion of inadmissible causal signatures when `b = 0`.
- `unified_twisted_loxodrome_b_zero`: Theorem 5 (`(31)`) unifying `(15)`–`(17)`, `(22)`–`(24)`,
  and `(29)`–`(30)`.
- `exists_twisted_loxodrome_all_admissible_types`: joint non-vacuity of all hypotheses of
  Theorem 5 across every admissible `(t, p, q, r)`.

## Source correspondence

- `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex`:
  - Excluded `b = 0` signatures (lines 488–497, 610–619, 732–741).
  - Theorem 5 / `(31)` (lines 754–779): `unified_twisted_loxodrome_b_zero`.

## Formalization Notes

None in this module (Theorem 5 builds on the repaired `b = 0` specializations in `TypeOne`,
`TypeTwo`, and `TypeThree`).
-/

public section

noncomputable section

open Matrix PseudoEuclidean

namespace Papers.arxiv_2111_11147

/-! ### 1. Unified Twisted Surface Dispatch, Excluded Signatures, and Theorem 5 -/

section UnifiedBZero

/-- Classification of twisted surfaces in Lorentz-Minkowski 3-space into the three
rotational-axis families. -/
inductive TwistedSurfaceType : Type
  | typeI
  | typeII
  | typeIII
  deriving DecidableEq

/-- Unified parametrization dispatching a twisted surface family tag to the corresponding
Type-I, Type-II, or Type-III twisted surface parametrization. -/
def twistedSurface (t : TwistedSurfaceType) (f g : ℝ → ℝ) (a b : ℝ) :
    (Fin 2 → ℝ) → (Fin 3 → ℝ) :=
  match t with
  | .typeI => typeISurface f g a b
  | .typeII => typeIISurface f g a b
  | .typeIII => typeIIISurface f g a b

lemma twistedSurface_def :
    twistedSurface = fun t f g a b ↦
      match t with
      | .typeI => typeISurface f g a b
      | .typeII => typeIISurface f g a b
      | .typeIII => typeIIISurface f g a b := by
  funext t f g a b
  cases t <;> rw [twistedSurface]

@[simp]
lemma twistedSurface_apply_typeI (f g : ℝ → ℝ) (a b : ℝ) :
    twistedSurface .typeI f g a b = typeISurface f g a b := by
  rw [twistedSurface]

@[simp]
lemma twistedSurface_apply_typeII (f g : ℝ → ℝ) (a b : ℝ) :
    twistedSurface .typeII f g a b = typeIISurface f g a b := by
  rw [twistedSurface]

@[simp]
lemma twistedSurface_apply_typeIII (f g : ℝ → ℝ) (a b : ℝ) :
    twistedSurface .typeIII f g a b = typeIIISurface f g a b := by
  rw [twistedSurface]

/-- Profile shift factor appearing in the unified `b = 0` loxodrome differential equation:
`a + f(y)` for Type-I and Type-III surfaces, and `a + g(y)` for Type-II surfaces. -/
def twistedC (t : TwistedSurfaceType) (f g : ℝ → ℝ) (a y : ℝ) : ℝ :=
  match t with
  | .typeI => a + f y
  | .typeII => a + g y
  | .typeIII => a + f y

lemma twistedC_def :
    twistedC = fun t f g a y ↦
      match t with
      | .typeI => a + f y
      | .typeII => a + g y
      | .typeIII => a + f y := by
  funext t f g a y
  cases t <;> rw [twistedC]

@[simp]
lemma twistedC_apply_typeI (f g : ℝ → ℝ) (a y : ℝ) :
    twistedC .typeI f g a y = a + f y := by
  rw [twistedC]

@[simp]
lemma twistedC_apply_typeII (f g : ℝ → ℝ) (a y : ℝ) :
    twistedC .typeII f g a y = a + g y := by
  rw [twistedC]

@[simp]
lemma twistedC_apply_typeIII (f g : ℝ → ℝ) (a y : ℝ) :
    twistedC .typeIII f g a y = a + f y := by
  rw [twistedC]

/-- Admissible causal signature `(p, q, r) ∈ {1, -1}³` for a non-twisted (`b = 0`) twisted
surface of type `t`: Type-I and Type-II have spacelike meridians (`r = 1`) and `p = 1 → q = 1`,
while Type-III has timelike surface and meridian (`p = -1` and `r = -1`). -/
def IsAdmissibleBZeroCausal (t : TwistedSurfaceType) (p q r : ℝ) : Prop :=
  (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧
    match t with
    | .typeI => r = 1 ∧ (p = 1 → q = 1)
    | .typeII => r = 1 ∧ (p = 1 → q = 1)
    | .typeIII => p = -1 ∧ r = -1

lemma isAdmissibleBZeroCausal_def :
    IsAdmissibleBZeroCausal = fun t p q r ↦
      (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧
        match t with
        | .typeI => r = 1 ∧ (p = 1 → q = 1)
        | .typeII => r = 1 ∧ (p = 1 → q = 1)
        | .typeIII => p = -1 ∧ r = -1 := by
  funext t p q r
  cases t <;> rw [IsAdmissibleBZeroCausal]

@[simp]
lemma isAdmissibleBZeroCausal_iff (t : TwistedSurfaceType) (p q r : ℝ) :
    IsAdmissibleBZeroCausal t p q r ↔
      (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧
        match t with
        | .typeI => r = 1 ∧ (p = 1 → q = 1)
        | .typeII => r = 1 ∧ (p = 1 → q = 1)
        | .typeIII => p = -1 ∧ r = -1 := by
  cases t <;> rw [IsAdmissibleBZeroCausal]

/-- A `b = 0` Type-I twisted surface cannot carry a loxodrome with a timelike meridian
(`r = -1`) wherever `a + f(y(x)) ≠ 0`. -/
theorem typeI_b_zero_not_timelike_meridian {f g y : ℝ → ℝ} {a x p q θ : ℝ}
    (ha : a + f (y x) ≠ 0) :
    ¬ IsLoxodromeAt (typeISurface f g a 0) y x p q (-1) θ := by
  intro hlox
  rw [isLoxodromeAt_iff] at hlox
  have htim : IsTimelikeMeridianAt (typeISurface f g a 0) x (y x) := by
    rw [isTimelikeMeridianAt_iff, g11_eq_inner]
    linarith [hlox.2.1]
  exact (typeI_meridian_spacelike_b_zero ha).2 htim

/-- A `b = 0` Type-II twisted surface cannot carry a loxodrome with a timelike meridian
(`r = -1`) wherever `a + g(y(x)) ≠ 0`. -/
theorem typeII_b_zero_not_timelike_meridian {f g y : ℝ → ℝ} {a x p q θ : ℝ}
    (ha : a + g (y x) ≠ 0) :
    ¬ IsLoxodromeAt (typeIISurface f g a 0) y x p q (-1) θ := by
  intro hlox
  rw [isLoxodromeAt_iff] at hlox
  have htim : IsTimelikeMeridianAt (typeIISurface f g a 0) x (y x) := by
    rw [isTimelikeMeridianAt_iff, g11_eq_inner]
    linarith [hlox.2.1]
  exact (typeII_meridian_spacelike_b_zero ha).2 htim

/-- A `b = 0` Type-III twisted surface cannot carry a loxodrome with a spacelike surface
(`p = 1`) or a spacelike meridian (`r = 1`) wherever `f` and `g` are differentiable and
`a + f(y(x)) ≠ 0`. -/
theorem typeIII_b_zero_not_spacelike_surface_or_meridian {f g y : ℝ → ℝ}
    {a x f' g' p q r θ : ℝ}
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x))
    (ha : a + f (y x) ≠ 0) (hpr : p = 1 ∨ r = 1) :
    ¬ IsLoxodromeAt (typeIIISurface f g a 0) y x p q r θ := by
  intro hlox
  rw [isLoxodromeAt_iff] at hlox
  rcases hpr with rfl | rfl
  · have hdet : surfaceDet (typeIIISurface f g a 0) x (y x) ≤ 0 := by
      rw [typeIII_surfaceDet_b_zero hf hg]
      have h1 : 0 ≤ (a + f (y x)) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ f' ^ 2 + g' ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith
    have hpos : 0 < surfaceDet (typeIIISurface f g a 0) x (y x) := by
      simpa using hlox.1
    exact not_lt.mpr hdet hpos
  · have hsp : IsSpacelikeMeridianAt (typeIIISurface f g a 0) x (y x) := by
      rw [isSpacelikeMeridianAt_iff, g11_eq_inner]
      simpa using hlox.2.1
    exact (typeIII_meridian_timelike_b_zero ha).2 hsp

/-- Any causal signature `(p, q, r) ∈ {1, -1}³` realized by a loxodrome on a `b = 0` twisted
surface with nonvanishing profile shift `twistedC ≠ 0` and differentiable profile curves must
be admissible. -/
theorem isAdmissibleBZeroCausal_of_isLoxodromeAt {t : TwistedSurfaceType}
    {f g y : ℝ → ℝ} {a x f' g' p q r θ : ℝ}
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (hr : r = 1 ∨ r = -1)
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x))
    (hC : twistedC t f g a (y x) ≠ 0)
    (hlox : IsLoxodromeAt (twistedSurface t f g a 0) y x p q r θ) :
    IsAdmissibleBZeroCausal t p q r := by
  rw [isAdmissibleBZeroCausal_iff]
  refine ⟨hp, hq, hr, ?_⟩
  cases t
  · rw [twistedSurface_apply_typeI] at hlox
    rw [twistedC_apply_typeI] at hC
    refine ⟨?_, fun hp1 ↦ ?_⟩
    · rcases hr with rfl | rfl
      · rfl
      · exact False.elim (typeI_b_zero_not_timelike_meridian hC hlox)
    · subst hp1
      rw [isLoxodromeAt_iff] at hlox
      exact (hlox.2.2.2.1 rfl).1
  · rw [twistedSurface_apply_typeII] at hlox
    rw [twistedC_apply_typeII] at hC
    refine ⟨?_, fun hp1 ↦ ?_⟩
    · rcases hr with rfl | rfl
      · rfl
      · exact False.elim (typeII_b_zero_not_timelike_meridian hC hlox)
    · subst hp1
      rw [isLoxodromeAt_iff] at hlox
      exact (hlox.2.2.2.1 rfl).1
  · rw [twistedSurface_apply_typeIII] at hlox
    rw [twistedC_apply_typeIII] at hC
    constructor
    · rcases hp with rfl | rfl
      · exact False.elim
          (typeIII_b_zero_not_spacelike_surface_or_meridian hf hg hC (Or.inl rfl) hlox)
      · rfl
    · rcases hr with rfl | rfl
      · exact False.elim
          (typeIII_b_zero_not_spacelike_surface_or_meridian hf hg hC (Or.inr rfl) hlox)
      · rfl

private lemma abs_sign_mul_sq_eq {z : ℝ} (hz : z ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Real.sqrt (z ^ 2) = s * z ∧ s ≠ 0 := by
  by_cases hpos : 0 < z
  · refine ⟨1, Or.inl rfl, ?_, one_ne_zero⟩
    rw [Real.sqrt_sq hpos.le, one_mul]
  · have hneg : z < 0 := lt_of_le_of_ne (not_lt.mp hpos) hz
    refine ⟨-1, Or.inr rfl, ?_, by norm_num⟩
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hneg]
    ring

private lemma mul_sign_or {s₀ s₂ : ℝ}
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    s₀ * s₂ = 1 ∨ s₀ * s₂ = -1 := by
  rcases hs₀ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num

/-- Unified `b = 0` loxodrome differential equation across Type-I, Type-II, and Type-III
twisted surfaces under admissible causal signatures. -/
theorem unified_twisted_loxodrome_b_zero {t : TwistedSurfaceType}
    {f g y : ℝ → ℝ} {a x y' f' g' p q r θ : ℝ}
    (hadm : IsAdmissibleBZeroCausal t p q r)
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x)) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt (twistedSurface t f g a 0) y x p q r θ)
    (hC : twistedC t f g a (y x) ≠ 0)
    (hA : q * r - p * loxodromeA p q r θ ^ 2 ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Real.sqrt (p * (r * f' ^ 2 - g' ^ 2)) / twistedC t f g a (y x) * y' =
        s * (loxodromeA p q r θ / Real.sqrt (q * r - p * loxodromeA p q r θ ^ 2)) := by
  rw [isAdmissibleBZeroCausal_iff] at hadm
  rcases hadm with ⟨hp, hq, hr, hmatch⟩
  cases t
  · rw [twistedSurface_apply_typeI] at hlox
    rw [twistedC_apply_typeI] at hC ⊢
    rcases hmatch with ⟨rfl, hpq⟩
    rcases hp with rfl | rfl
    · obtain rfl := hpq rfl
      have hA_eq : loxodromeA 1 1 1 θ = Real.sin θ := loxodromeA_one 1 1 θ
      have hrad : (1 : ℝ) * 1 - 1 * loxodromeA 1 1 1 θ ^ 2 = Real.cos θ ^ 2 := by
        rw [hA_eq]; linarith [Real.sin_sq_add_cos_sq θ]
      have hcos : Real.cos θ ≠ 0 := by
        intro h0
        rw [hrad, h0, sq, mul_zero] at hA
        exact hA rfl
      obtain ⟨s₀, hs₀, heq⟩ := typeI_loxodrome_b_zero_eq15 hf hg hy hlox hcos hC
      obtain ⟨s₂, hs₂, hsq, hs₂_ne⟩ := abs_sign_mul_sq_eq hcos
      refine ⟨s₀ * s₂, mul_sign_or hs₀ hs₂, ?_⟩
      rw [one_mul, one_mul, heq, hrad, hA_eq, hsq, Real.tan_eq_sin_div_cos]
      field_simp [hcos, hs₂_ne]
    · rcases hq with rfl | rfl
      · have hA_eq : loxodromeA (-1) 1 1 θ = Real.sinh θ :=
          loxodromeA_neg_one_pos (by norm_num) θ
        have hrad : (1 : ℝ) * 1 - (-1) * loxodromeA (-1) 1 1 θ ^ 2 = Real.cosh θ ^ 2 := by
          rw [hA_eq]; linear_combination -Real.cosh_sq_sub_sinh_sq θ
        obtain ⟨s₀, hs₀, heq⟩ := typeI_loxodrome_b_zero_eq16 hf hg hy hlox hC
        refine ⟨s₀, hs₀, ?_⟩
        rw [show (-1 : ℝ) * (1 * f' ^ 2 - g' ^ 2) = -f' ^ 2 + g' ^ 2 by ring, heq, hrad, hA_eq,
          Real.sqrt_sq (Real.cosh_pos θ).le, Real.tanh_eq_sinh_div_cosh]
      · have hqr : (-1 : ℝ) * 1 = -1 := by norm_num
        have hA_eq : loxodromeA (-1) (-1) 1 θ = Real.cosh θ := loxodromeA_neg_one_neg hqr θ
        have hrad : (-1 : ℝ) * 1 - (-1) * loxodromeA (-1) (-1) 1 θ ^ 2 = Real.sinh θ ^ 2 := by
          rw [hA_eq]; linear_combination Real.cosh_sq_sub_sinh_sq θ
        have hsinh : Real.sinh θ ≠ 0 := by
          intro h0
          rw [hrad, h0, sq, mul_zero] at hA
          exact hA rfl
        obtain ⟨s₀, hs₀, heq⟩ := typeI_loxodrome_b_zero_eq17 hf hg hy hlox hsinh hC
        obtain ⟨s₂, hs₂, hsq, hs₂_ne⟩ := abs_sign_mul_sq_eq hsinh
        refine ⟨s₀ * s₂, mul_sign_or hs₀ hs₂, ?_⟩
        rw [show (-1 : ℝ) * (1 * f' ^ 2 - g' ^ 2) = -f' ^ 2 + g' ^ 2 by ring, heq, hrad, hA_eq,
          hsq]
        field_simp [hsinh, hs₂_ne]
  · rw [twistedSurface_apply_typeII] at hlox
    rw [twistedC_apply_typeII] at hC ⊢
    rcases hmatch with ⟨rfl, hpq⟩
    rcases hp with rfl | rfl
    · obtain rfl := hpq rfl
      have hA_eq : loxodromeA 1 1 1 θ = Real.sin θ := loxodromeA_one 1 1 θ
      have hrad : (1 : ℝ) * 1 - 1 * loxodromeA 1 1 1 θ ^ 2 = Real.cos θ ^ 2 := by
        rw [hA_eq]; linarith [Real.sin_sq_add_cos_sq θ]
      have hcos : Real.cos θ ≠ 0 := by
        intro h0
        rw [hrad, h0, sq, mul_zero] at hA
        exact hA rfl
      obtain ⟨s₀, hs₀, heq⟩ := typeII_loxodrome_b_zero_eq22 hf hg hy hlox hcos hC
      obtain ⟨s₂, hs₂, hsq, hs₂_ne⟩ := abs_sign_mul_sq_eq hcos
      refine ⟨s₀ * s₂, mul_sign_or hs₀ hs₂, ?_⟩
      rw [one_mul, one_mul, heq, hrad, hA_eq, hsq, Real.tan_eq_sin_div_cos]
      field_simp [hcos, hs₂_ne]
    · rcases hq with rfl | rfl
      · have hA_eq : loxodromeA (-1) 1 1 θ = Real.sinh θ :=
          loxodromeA_neg_one_pos (by norm_num) θ
        have hrad : (1 : ℝ) * 1 - (-1) * loxodromeA (-1) 1 1 θ ^ 2 = Real.cosh θ ^ 2 := by
          rw [hA_eq]; linear_combination -Real.cosh_sq_sub_sinh_sq θ
        obtain ⟨s₀, hs₀, heq⟩ := typeII_loxodrome_b_zero_eq23 hf hg hy hlox hC
        refine ⟨s₀, hs₀, ?_⟩
        rw [show (-1 : ℝ) * (1 * f' ^ 2 - g' ^ 2) = -f' ^ 2 + g' ^ 2 by ring, heq, hrad, hA_eq,
          Real.sqrt_sq (Real.cosh_pos θ).le, Real.tanh_eq_sinh_div_cosh]
      · have hqr : (-1 : ℝ) * 1 = -1 := by norm_num
        have hA_eq : loxodromeA (-1) (-1) 1 θ = Real.cosh θ := loxodromeA_neg_one_neg hqr θ
        have hrad : (-1 : ℝ) * 1 - (-1) * loxodromeA (-1) (-1) 1 θ ^ 2 = Real.sinh θ ^ 2 := by
          rw [hA_eq]; linear_combination Real.cosh_sq_sub_sinh_sq θ
        have hsinh : Real.sinh θ ≠ 0 := by
          intro h0
          rw [hrad, h0, sq, mul_zero] at hA
          exact hA rfl
        obtain ⟨s₀, hs₀, heq⟩ := typeII_loxodrome_b_zero_eq24 hf hg hy hlox hsinh hC
        obtain ⟨s₂, hs₂, hsq, hs₂_ne⟩ := abs_sign_mul_sq_eq hsinh
        refine ⟨s₀ * s₂, mul_sign_or hs₀ hs₂, ?_⟩
        rw [show (-1 : ℝ) * (1 * f' ^ 2 - g' ^ 2) = -f' ^ 2 + g' ^ 2 by ring, heq, hrad, hA_eq,
          hsq]
        field_simp [hsinh, hs₂_ne]
  · rw [twistedSurface_apply_typeIII] at hlox
    rw [twistedC_apply_typeIII] at hC ⊢
    rcases hmatch with ⟨rfl, rfl⟩
    rcases hq with rfl | rfl
    · have hqr : (1 : ℝ) * (-1) = -1 := by norm_num
      have hA_eq : loxodromeA (-1) 1 (-1) θ = Real.cosh θ := loxodromeA_neg_one_neg hqr θ
      have hrad : (1 : ℝ) * (-1) - (-1) * loxodromeA (-1) 1 (-1) θ ^ 2 = Real.sinh θ ^ 2 := by
        rw [hA_eq]; linear_combination Real.cosh_sq_sub_sinh_sq θ
      have hsinh : Real.sinh θ ≠ 0 := by
        intro h0
        rw [hrad, h0, sq, mul_zero] at hA
        exact hA rfl
      obtain ⟨s₀, hs₀, heq⟩ := typeIII_loxodrome_b_zero_eq29 hf hg hy hlox hsinh hC
      obtain ⟨s₂, hs₂, hsq, hs₂_ne⟩ := abs_sign_mul_sq_eq hsinh
      refine ⟨s₀ * s₂, mul_sign_or hs₀ hs₂, ?_⟩
      rw [show (-1 : ℝ) * ((-1 : ℝ) * f' ^ 2 - g' ^ 2) = f' ^ 2 + g' ^ 2 by ring, heq, hrad,
        hA_eq, hsq]
      field_simp [hsinh, hs₂_ne]
    · have hqr : (-1 : ℝ) * (-1) = 1 := by norm_num
      have hA_eq : loxodromeA (-1) (-1) (-1) θ = Real.sinh θ := loxodromeA_neg_one_pos hqr θ
      have hrad : (-1 : ℝ) * (-1) - (-1) * loxodromeA (-1) (-1) (-1) θ ^ 2 =
          Real.cosh θ ^ 2 := by
        rw [hA_eq]; linear_combination -Real.cosh_sq_sub_sinh_sq θ
      obtain ⟨s₀, hs₀, heq⟩ := typeIII_loxodrome_b_zero_eq30 hf hg hy hlox hC
      refine ⟨s₀, hs₀, ?_⟩
      rw [show (-1 : ℝ) * ((-1 : ℝ) * f' ^ 2 - g' ^ 2) = f' ^ 2 + g' ^ 2 by ring, heq, hrad,
        hA_eq, Real.sqrt_sq (Real.cosh_pos θ).le, Real.tanh_eq_sinh_div_cosh]

end UnifiedBZero

/-! ### 2. Joint Non-Vacuity Across All Admissible `(t, p, q, r)` Signatures -/

section JointNonVacuity

private lemma hasDerivAt_linear (c₀ c₁ t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c₀ + c₁ * u) c₁ t := by
  convert (hasDerivAt_const t c₀).add ((hasDerivAt_id' t).const_mul c₁) using 1
  ring

private lemma differentiable_linear (c₀ c₁ : ℝ) :
    Differentiable ℝ (fun u : ℝ ↦ c₀ + c₁ * u) :=
  fun u ↦ (hasDerivAt_linear c₀ c₁ u).differentiableAt

private lemma cos_arccos_three_fifths :
    Real.cos (Real.arccos (3 / 5)) = 3 / 5 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private lemma sin_arccos_three_fifths :
    Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
  rw [Real.sin_arccos]
  rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma cosh_log_two :
    Real.cosh (Real.log 2) = 5 / 4 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log two_pos]
  norm_num

private lemma sinh_log_two :
    Real.sinh (Real.log 2) = 3 / 4 := by
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log two_pos]
  norm_num

/-- Joint non-vacuity of the unified `b = 0` loxodrome theorem: for every twisted surface family
`t` and every admissible causal signature `(p, q, r)`, there exist concrete smooth (linear)
functions `f, g, y` and parameters `a, x, θ` satisfying all hypotheses simultaneously. -/
theorem exists_twisted_loxodrome_all_admissible_types
    {t : TwistedSurfaceType} {p q r : ℝ} (hadm : IsAdmissibleBZeroCausal t p q r) :
    ∃ f g y : ℝ → ℝ, ∃ a x y' f' g' θ : ℝ,
      Differentiable ℝ f ∧ Differentiable ℝ g ∧ Differentiable ℝ y ∧
      HasDerivAt f f' (y x) ∧ HasDerivAt g g' (y x) ∧ HasDerivAt y y' x ∧
      twistedC t f g a (y x) ≠ 0 ∧
      q * r - p * loxodromeA p q r θ ^ 2 ≠ 0 ∧
      IsLoxodromeAt (twistedSurface t f g a 0) y x p q r θ := by
  rw [isAdmissibleBZeroCausal_iff] at hadm
  rcases hadm with ⟨hp, hq, hr, hmatch⟩
  cases t
  · rcases hmatch with ⟨rfl, hpq⟩
    rcases hp with rfl | rfl
    · obtain rfl := hpq rfl
      refine ⟨fun u ↦ 0 + 1 * u, fun _ ↦ 0, fun t ↦ 0 + (4 / 3) * t,
        1, 0, 4 / 3, 1, 0, Real.arccos (3 / 5), differentiable_linear 0 1,
        differentiable_const 0, differentiable_linear 0 (4 / 3),
        hasDerivAt_linear 0 1 _, hasDerivAt_const _ 0, hasDerivAt_linear 0 (4 / 3) 0, ?_, ?_, ?_⟩
      · simp
      · rw [loxodromeA_one, sin_arccos_three_fifths]; norm_num
      · rw [twistedSurface_apply_typeI]
        have hf := hasDerivAt_linear 0 1 (0 + (4 / 3) * (0 : ℝ))
        have hg := hasDerivAt_const (0 + (4 / 3) * (0 : ℝ)) (0 : ℝ)
        have hy := hasDerivAt_linear 0 (4 / 3) 0
        have hΩ :=
          typeISurface_differentiableAt (a := 1) (b := 0) (x := 0) hf.differentiableAt
            hg.differentiableAt
        refine isLoxodromeAt_of_g12_zero (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hΩ hy
          (typeI_g12_b_zero _ _ 1 0 _) ?_ ?_ ?_ ?_ ?_ ?_
        · rw [typeI_surfaceDet_b_zero hf hg]; simp
        · rw [typeI_g11_b_zero]; simp
        · intro _; refine ⟨rfl, rfl, ?_⟩; rw [cos_arccos_three_fifths]; norm_num
        · intro _ hcontra; norm_num at hcontra
        · rw [loxodromeA_one, sin_arccos_three_fifths]; norm_num
        · rw [typeI_g11_b_zero, typeI_g22 (a := 1) (b := 0) (x := 0) hf hg,
            loxodromeA_one, sin_arccos_three_fifths]
          norm_num
    · rcases hq with rfl | rfl
      · refine ⟨fun _ ↦ 0, fun u ↦ 0 + 1 * u, fun t ↦ 0 + (3 / 5) * t,
          1, 0, 3 / 5, 0, 1, Real.log 2, differentiable_const 0,
          differentiable_linear 0 1, differentiable_linear 0 (3 / 5),
          hasDerivAt_const _ 0, hasDerivAt_linear 0 1 _, hasDerivAt_linear 0 (3 / 5) 0, ?_, ?_, ?_⟩
        · simp
        · rw [loxodromeA_neg_one_pos (by norm_num), sinh_log_two]; norm_num
        · rw [twistedSurface_apply_typeI]
          have hf := hasDerivAt_const (0 + (3 / 5) * (0 : ℝ)) (0 : ℝ)
          have hg := hasDerivAt_linear 0 1 (0 + (3 / 5) * (0 : ℝ))
          have hy := hasDerivAt_linear 0 (3 / 5) 0
          have hΩ :=
            typeISurface_differentiableAt (a := 1) (b := 0) (x := 0) hf.differentiableAt
              hg.differentiableAt
          refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) hΩ hy
            (typeI_g12_b_zero _ _ 1 0 _) ?_ ?_ ?_ ?_ ?_ ?_
          · rw [typeI_surfaceDet_b_zero hf hg]; simp
          · rw [typeI_g11_b_zero]; simp
          · intro hcontra; exact absurd hcontra (by norm_num)
          · intro _ hcontra; norm_num at hcontra
          · rw [loxodromeA_neg_one_pos (by norm_num), sinh_log_two]; norm_num
          · rw [typeI_g11_b_zero, typeI_g22 (a := 1) (b := 0) (x := 0) hf hg,
              loxodromeA_neg_one_pos (by norm_num), sinh_log_two]
            norm_num
      · refine ⟨fun _ ↦ 0, fun u ↦ 0 + 1 * u, fun t ↦ 0 + (5 / 3) * t,
          1, 0, 5 / 3, 0, 1, Real.log 2, differentiable_const 0,
          differentiable_linear 0 1, differentiable_linear 0 (5 / 3),
          hasDerivAt_const _ 0, hasDerivAt_linear 0 1 _, hasDerivAt_linear 0 (5 / 3) 0, ?_, ?_, ?_⟩
        · simp
        · have hqr : (-1 : ℝ) * 1 = -1 := by norm_num
          rw [loxodromeA_neg_one_neg hqr, cosh_log_two]; norm_num
        · rw [twistedSurface_apply_typeI]
          have hf := hasDerivAt_const (0 + (5 / 3) * (0 : ℝ)) (0 : ℝ)
          have hg := hasDerivAt_linear 0 1 (0 + (5 / 3) * (0 : ℝ))
          have hy := hasDerivAt_linear 0 (5 / 3) 0
          have hΩ :=
            typeISurface_differentiableAt (a := 1) (b := 0) (x := 0) hf.differentiableAt
              hg.differentiableAt
          have hqr : (-1 : ℝ) * 1 = -1 := by norm_num
          refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hΩ hy
            (typeI_g12_b_zero _ _ 1 0 _) ?_ ?_ ?_ ?_ ?_ ?_
          · rw [typeI_surfaceDet_b_zero hf hg]; simp
          · rw [typeI_g11_b_zero]; simp
          · intro hcontra; exact absurd hcontra (by norm_num)
          · intro _ _; rw [sinh_log_two]; norm_num
          · rw [loxodromeA_neg_one_neg hqr, cosh_log_two]; norm_num
          · rw [typeI_g11_b_zero, typeI_g22 (a := 1) (b := 0) (x := 0) hf hg,
              loxodromeA_neg_one_neg hqr, cosh_log_two]
            norm_num
  · rcases hmatch with ⟨rfl, hpq⟩
    rcases hp with rfl | rfl
    · obtain rfl := hpq rfl
      refine ⟨fun u ↦ 0 + 1 * u, fun _ ↦ 0, fun t ↦ 0 + (4 / 3) * t,
        1, 0, 4 / 3, 1, 0, Real.arccos (3 / 5), differentiable_linear 0 1,
        differentiable_const 0, differentiable_linear 0 (4 / 3),
        hasDerivAt_linear 0 1 _, hasDerivAt_const _ 0, hasDerivAt_linear 0 (4 / 3) 0, ?_, ?_, ?_⟩
      · simp
      · rw [loxodromeA_one, sin_arccos_three_fifths]; norm_num
      · rw [twistedSurface_apply_typeII]
        have hf := hasDerivAt_linear 0 1 (0 + (4 / 3) * (0 : ℝ))
        have hg := hasDerivAt_const (0 + (4 / 3) * (0 : ℝ)) (0 : ℝ)
        have hy := hasDerivAt_linear 0 (4 / 3) 0
        have hΩ :=
          typeIISurface_differentiableAt (a := 1) (b := 0) (x := 0) hf.differentiableAt
            hg.differentiableAt
        refine isLoxodromeAt_of_g12_zero (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hΩ hy
          (typeII_g12_b_zero _ _ 1 0 _) ?_ ?_ ?_ ?_ ?_ ?_
        · rw [typeII_surfaceDet_b_zero hf hg]; simp
        · rw [typeII_g11_b_zero]; simp
        · intro _; refine ⟨rfl, rfl, ?_⟩; rw [cos_arccos_three_fifths]; norm_num
        · intro _ hcontra; norm_num at hcontra
        · rw [loxodromeA_one, sin_arccos_three_fifths]; norm_num
        · rw [typeII_g11_b_zero, typeII_g22 (a := 1) (b := 0) (x := 0) hf hg,
            loxodromeA_one, sin_arccos_three_fifths]
          norm_num
    · rcases hq with rfl | rfl
      · refine ⟨fun _ ↦ 0, fun u ↦ 0 + 1 * u, fun t ↦ 0 + (3 / 5) * t,
          1, 0, 3 / 5, 0, 1, Real.log 2, differentiable_const 0,
          differentiable_linear 0 1, differentiable_linear 0 (3 / 5),
          hasDerivAt_const _ 0, hasDerivAt_linear 0 1 _, hasDerivAt_linear 0 (3 / 5) 0, ?_, ?_, ?_⟩
        · simp
        · rw [loxodromeA_neg_one_pos (by norm_num), sinh_log_two]; norm_num
        · rw [twistedSurface_apply_typeII]
          have hf := hasDerivAt_const (0 + (3 / 5) * (0 : ℝ)) (0 : ℝ)
          have hg := hasDerivAt_linear 0 1 (0 + (3 / 5) * (0 : ℝ))
          have hy := hasDerivAt_linear 0 (3 / 5) 0
          have hΩ :=
            typeIISurface_differentiableAt (a := 1) (b := 0) (x := 0) hf.differentiableAt
              hg.differentiableAt
          refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) hΩ hy
            (typeII_g12_b_zero _ _ 1 0 _) ?_ ?_ ?_ ?_ ?_ ?_
          · rw [typeII_surfaceDet_b_zero hf hg]; simp
          · rw [typeII_g11_b_zero]; simp
          · intro hcontra; exact absurd hcontra (by norm_num)
          · intro _ hcontra; norm_num at hcontra
          · rw [loxodromeA_neg_one_pos (by norm_num), sinh_log_two]; norm_num
          · rw [typeII_g11_b_zero, typeII_g22 (a := 1) (b := 0) (x := 0) hf hg,
              loxodromeA_neg_one_pos (by norm_num), sinh_log_two]
            norm_num
      · refine ⟨fun _ ↦ 0, fun u ↦ 0 + 1 * u, fun t ↦ 0 + (5 / 3) * t,
          1, 0, 5 / 3, 0, 1, Real.log 2, differentiable_const 0,
          differentiable_linear 0 1, differentiable_linear 0 (5 / 3),
          hasDerivAt_const _ 0, hasDerivAt_linear 0 1 _, hasDerivAt_linear 0 (5 / 3) 0, ?_, ?_, ?_⟩
        · simp
        · have hqr : (-1 : ℝ) * 1 = -1 := by norm_num
          rw [loxodromeA_neg_one_neg hqr, cosh_log_two]; norm_num
        · rw [twistedSurface_apply_typeII]
          have hf := hasDerivAt_const (0 + (5 / 3) * (0 : ℝ)) (0 : ℝ)
          have hg := hasDerivAt_linear 0 1 (0 + (5 / 3) * (0 : ℝ))
          have hy := hasDerivAt_linear 0 (5 / 3) 0
          have hΩ :=
            typeIISurface_differentiableAt (a := 1) (b := 0) (x := 0) hf.differentiableAt
              hg.differentiableAt
          have hqr : (-1 : ℝ) * 1 = -1 := by norm_num
          refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hΩ hy
            (typeII_g12_b_zero _ _ 1 0 _) ?_ ?_ ?_ ?_ ?_ ?_
          · rw [typeII_surfaceDet_b_zero hf hg]; simp
          · rw [typeII_g11_b_zero]; simp
          · intro hcontra; exact absurd hcontra (by norm_num)
          · intro _ _; rw [sinh_log_two]; norm_num
          · rw [loxodromeA_neg_one_neg hqr, cosh_log_two]; norm_num
          · rw [typeII_g11_b_zero, typeII_g22 (a := 1) (b := 0) (x := 0) hf hg,
              loxodromeA_neg_one_neg hqr, cosh_log_two]
            norm_num
  · rcases hmatch with ⟨rfl, rfl⟩
    rcases hq with rfl | rfl
    · refine ⟨fun u ↦ 0 + 1 * u, fun _ ↦ 0, fun t ↦ 0 + (5 / 3) * t,
        1, 0, 5 / 3, 1, 0, Real.log 2, differentiable_linear 0 1,
        differentiable_const 0, differentiable_linear 0 (5 / 3),
        hasDerivAt_linear 0 1 _, hasDerivAt_const _ 0, hasDerivAt_linear 0 (5 / 3) 0, ?_, ?_, ?_⟩
      · simp
      · have hqr : (1 : ℝ) * (-1) = -1 := by norm_num
        rw [loxodromeA_neg_one_neg hqr, cosh_log_two]; norm_num
      · rw [twistedSurface_apply_typeIII]
        have hf := hasDerivAt_linear 0 1 (0 + (5 / 3) * (0 : ℝ))
        have hg := hasDerivAt_const (0 + (5 / 3) * (0 : ℝ)) (0 : ℝ)
        have hy := hasDerivAt_linear 0 (5 / 3) 0
        have hΩ :=
          typeIIISurface_differentiableAt (a := 1) (b := 0) (x := 0) hf.differentiableAt
            hg.differentiableAt
        have hqr : (1 : ℝ) * (-1) = -1 := by norm_num
        refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) hΩ hy
          (typeIII_g12_b_zero _ _ 1 0 _) ?_ ?_ ?_ ?_ ?_ ?_
        · rw [typeIII_surfaceDet_b_zero hf hg]; simp
        · rw [typeIII_g11_b_zero]; simp
        · intro hcontra; exact absurd hcontra (by norm_num)
        · intro _ _; rw [sinh_log_two]; norm_num
        · rw [loxodromeA_neg_one_neg hqr, cosh_log_two]; norm_num
        · rw [typeIII_g11_b_zero, typeIII_g22 (a := 1) (b := 0) (x := 0) hf hg,
            loxodromeA_neg_one_neg hqr, cosh_log_two]
          norm_num
    · refine ⟨fun u ↦ 0 + 1 * u, fun _ ↦ 0, fun t ↦ 0 + (3 / 5) * t,
        1, 0, 3 / 5, 1, 0, Real.log 2, differentiable_linear 0 1,
        differentiable_const 0, differentiable_linear 0 (3 / 5),
        hasDerivAt_linear 0 1 _, hasDerivAt_const _ 0, hasDerivAt_linear 0 (3 / 5) 0, ?_, ?_, ?_⟩
      · simp
      · have hqr : (-1 : ℝ) * (-1) = 1 := by norm_num
        rw [loxodromeA_neg_one_pos hqr, sinh_log_two]; norm_num
      · rw [twistedSurface_apply_typeIII]
        have hf := hasDerivAt_linear 0 1 (0 + (3 / 5) * (0 : ℝ))
        have hg := hasDerivAt_const (0 + (3 / 5) * (0 : ℝ)) (0 : ℝ)
        have hy := hasDerivAt_linear 0 (3 / 5) 0
        have hΩ :=
          typeIIISurface_differentiableAt (a := 1) (b := 0) (x := 0) hf.differentiableAt
            hg.differentiableAt
        have hqr : (-1 : ℝ) * (-1) = 1 := by norm_num
        refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) hΩ hy
          (typeIII_g12_b_zero _ _ 1 0 _) ?_ ?_ ?_ ?_ ?_ ?_
        · rw [typeIII_surfaceDet_b_zero hf hg]; simp
        · rw [typeIII_g11_b_zero]; simp
        · intro hcontra; exact absurd hcontra (by norm_num)
        · intro _ hcontra; norm_num at hcontra
        · rw [loxodromeA_neg_one_pos hqr, sinh_log_two]; norm_num
        · rw [typeIII_g11_b_zero, typeIII_g22 (a := 1) (b := 0) (x := 0) hf hg,
            loxodromeA_neg_one_pos hqr, sinh_log_two]
          norm_num

end JointNonVacuity

end Papers.arxiv_2111_11147
