module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szabolcs Tengely, Maciej Ulas, "Diophantine
   problems related to cyclic cubic and quartic fields", arXiv:2106.14558,
   https://arxiv.org/abs/2106.14558v1, DOI: https://doi.org/10.1016/j.jnt.2022.01.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.EllipticCurve.Hessian
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Diophantine Curves Related to Cyclic Cubic and Quartic Fields

Formalization of Section 4 of Szabolcs Tengely and Maciej Ulas, *Diophantine problems related to
cyclic cubic and quartic fields* (`arXiv:2106.14558`), under standard Lean axioms:

1. **Hessian curves $H_d : x^3 + y^3 + d x y + 1 = 0$**: integral-point predicate
   `IsHessianPoint`, affine/homogeneous equivalence with `HesseCurve.mk (-(d : ℚ) / 3)`,
   ellipticity for `d ≠ -3`, trivial and square-parameter families, Runge-type factorization
   identity, counterexample to the literal universal-divisor formulation, repaired existential
   divisor theorem (`hessianPoint_exists_divisor`) and real `Real.sqrt` formula
   (`hessianPoint_real_formula`), and verification of all 11 rows of Table 1.
2. **Genus-3 Balady--Washington curves $X_T$ and quadratic-quartic curves $Q_{a,b}$**:
   integral-point predicates `IsBaladyWashPoint` and `IsQabPoint`, simultaneous congruences
   `IsQuarticCongInt`, degree-2 map `phiMap_mem_qab`, Corollary 4.3 and Balady--Washington quartic
   polynomials, Table 2 non-integral parameter verification, counterexamples and repaired
   existential divisor theorems (`baladyWashPoint_exists_divisor`, `qabPoint_exists_divisor`), and
   verification of all 8 rows (80 points) of Table 3.

## Main declarations

- `IsHessianPoint`, `isHessianPoint_iff_hesseCurve_affineEquation`, `isElliptic_hesseCurve_of_ne`,
  `isHessianPoint_sq_six_solutions`
- `hessian_identity`, `hessian_universal_d1_counterexample`, `hessianPoint_exists_divisor`,
  `hessianPoint_real_formula`, `table1Entries`, `table1_all_valid`
- `IsBaladyWashPoint`, `baladyWash_identity`, `baladyWash_universal_d1_counterexample`,
  `baladyWashPoint_exists_divisor`
- `corC4Entries`, `cor_C4_cases`, `baladyWashL`, `baladyWashQuartic`, `baladyWashQuartic_cases`
- `IsQuarticCongInt`, `IsBaladyWashPoint.to_isQuarticCongInt`, `table2Entries`, `table2_all_valid`
- `IsQabPoint`, `phiMap_mem_qab`, `qab_identity`, `qab_universal_d1_counterexample`,
  `qabPoint_exists_divisor`, `table3Entries`, `table3_all_valid`

## Source correspondence

- Section 4.1 (`H_d`, Theorem 4.1, Table 1): `IsHessianPoint`, `isHessianPoint_sq_six_solutions`,
  `hessian_identity`, `hessianPoint_exists_divisor`, `hessianPoint_real_formula`, `table1Entries`,
  `table1_all_valid`.
- Section 4.2 (`X_T`, Theorem 4.2, Corollary 4.3, Balady--Washington polynomials, equation (17),
  Table 2, `Q_{a,b}`, Theorem 4.7, Table 3): `IsBaladyWashPoint`, `baladyWash_identity`,
  `baladyWashPoint_exists_divisor`, `cor_C4_cases`, `baladyWashQuartic_cases`, `IsQuarticCongInt`,
  `table2_all_valid`, `IsQabPoint`, `phiMap_mem_qab`, `qab_identity`, `qabPoint_exists_divisor`,
  `table3_all_valid`.

## Formalization notes

- In the three divisor theorems of Section 4 (Theorem 4.1 for $H_d$, Theorem 4.2 for $X_T$, and
  Theorem 4.7 for $Q_{a,b}$), the divisor $d_1$ is quantified universally over all divisors of the
  discriminant integer rather than existentially; counterexamples satisfying all theorem hypotheses
  are formalized in `hessian_universal_d1_counterexample`,
  `baladyWash_universal_d1_counterexample`, and `qab_universal_d1_counterexample`, and the repaired
  existential statements in `hessianPoint_exists_divisor`, `baladyWashPoint_exists_divisor`, and
  `qabPoint_exists_divisor`.
-/

public section

namespace Papers.arxiv_2106_14558

/-! ### 1. Section 4.1: The Hessian Curve $H_d : x^3 + y^3 + d x y + 1 = 0$ -/

/-- Integral point predicate on the affine Hessian curve $H_d : x^3 + y^3 + d x y + 1 = 0$. -/
def IsHessianPoint (d x y : ℤ) : Prop :=
  x ^ 3 + y ^ 3 + d * x * y + 1 = 0

/-- Definitional unfolding of `IsHessianPoint`. -/
@[simp, grind =] theorem isHessianPoint_iff (d x y : ℤ) :
    IsHessianPoint d x y ↔ x ^ 3 + y ^ 3 + d * x * y + 1 = 0 := by
  rfl

/-- `IsHessianPoint` is symmetric in `x` and `y`. -/
theorem isHessianPoint_symm {d x y : ℤ} : IsHessianPoint d x y ↔ IsHessianPoint d y x := by
  simp only [isHessianPoint_iff]
  constructor <;> intro h <;> linear_combination h

/-- `IsHessianPoint` is decidable for concrete integer parameters and coordinates. -/
instance instDecidableIsHessianPoint (d x y : ℤ) : Decidable (IsHessianPoint d x y) :=
  inferInstanceAs (Decidable (x ^ 3 + y ^ 3 + d * x * y + 1 = 0))

/-- Equivalence between `IsHessianPoint d x y` and the rational affine equation of
`HesseCurve.mk (-(d : ℚ) / 3)`. -/
theorem isHessianPoint_iff_hesseCurve_affineEquation (d x y : ℤ) :
    IsHessianPoint d x y ↔ (HesseCurve.mk (-(d : ℚ) / 3)).AffineEquation (x : ℚ) (y : ℚ) := by
  rw [isHessianPoint_iff, HesseCurve.affineEquation_iff]
  have hrat :
      ((x : ℚ) ^ 3 + (y : ℚ) ^ 3 + 1 = 3 * (-(d : ℚ) / 3) * (x : ℚ) * (y : ℚ)) ↔
        ((x ^ 3 + y ^ 3 + d * x * y + 1 : ℤ) : ℚ) = 0 := by
    push_cast
    constructor <;> intro h <;> linear_combination h
  rw [hrat, Int.cast_eq_zero]

/-- Embedding of an integral point `(x, y)` on $H_d$ into the homogeneous Hesse cubic equation at
`W = 1`. -/
theorem isHessianPoint_to_hesseCurve_homogEquation {d x y : ℤ} (h : IsHessianPoint d x y) :
    (HesseCurve.mk (-(d : ℚ) / 3)).HomogEquation (x : ℚ) (y : ℚ) 1 :=
  (HesseCurve.affineEquation_iff_homogEquation_one _ _ _).mp
    ((isHessianPoint_iff_hesseCurve_affineEquation d x y).mp h)

/-- For every integer `d ≠ -3`, the rational Hesse curve `HesseCurve.mk (-(d : ℚ) / 3)` is
elliptic. -/
theorem isElliptic_hesseCurve_of_ne {d : ℤ} (hd : d ≠ -3) :
    (HesseCurve.mk (-(d : ℚ) / 3)).IsElliptic := by
  rw [HesseCurve.isElliptic_iff]
  refine ⟨isUnit_iff_ne_zero.mpr (by norm_num), isUnit_iff_ne_zero.mpr ?_⟩
  have hdq : (d : ℚ) + 3 ≠ 0 := by
    intro h
    apply hd
    have : ((d + 3 : ℤ) : ℚ) = 0 := by push_cast; exact h
    have hdz : d + 3 = 0 := Int.cast_eq_zero.mp this
    omega
  have hquad : (d : ℚ) ^ 2 - 3 * (d : ℚ) + 9 ≠ 0 := by
    have hsq : 0 ≤ (2 * (d : ℚ) - 3) ^ 2 := sq_nonneg _
    intro h0
    linarith
  have hcub : ((-(d : ℚ) / 3) ^ 3 - 1) =
      -((d : ℚ) + 3) * ((d : ℚ) ^ 2 - 3 * (d : ℚ) + 9) / 27 := by
    ring
  rw [hcub]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hdq) hquad) (by norm_num)

/-- Trivial integral point `(-1, 0)` on $H_d$ for every `d : ℤ`. -/
theorem isHessianPoint_neg_one_zero (d : ℤ) : IsHessianPoint d (-1) 0 := by
  rw [isHessianPoint_iff]
  ring

/-- Trivial integral point `(0, -1)` on $H_d$ for every `d : ℤ`. -/
theorem isHessianPoint_zero_neg_one (d : ℤ) : IsHessianPoint d 0 (-1) := by
  rw [isHessianPoint_iff]
  ring

/-- Square-parameter family point `(s, -1)` on $H_{s^2}$. -/
theorem isHessianPoint_sq_left (s : ℤ) : IsHessianPoint (s ^ 2) s (-1) := by
  rw [isHessianPoint_iff]
  ring

/-- Square-parameter family point `(-s, -1)` on $H_{s^2}$. -/
theorem isHessianPoint_sq_neg_left (s : ℤ) : IsHessianPoint (s ^ 2) (-s) (-1) := by
  rw [isHessianPoint_iff]
  ring

/-- Square-parameter family point `(-1, s)` on $H_{s^2}$. -/
theorem isHessianPoint_sq_right (s : ℤ) : IsHessianPoint (s ^ 2) (-1) s := by
  rw [isHessianPoint_iff]
  ring

/-- Square-parameter family point `(-1, -s)` on $H_{s^2}$. -/
theorem isHessianPoint_sq_neg_right (s : ℤ) : IsHessianPoint (s ^ 2) (-1) (-s) := by
  rw [isHessianPoint_iff]
  ring

/-- For `s ∉ {0, 1, -1}`, the square parameter `d = s ^ 2` admits at least six pairwise distinct
integral points on $H_{s^2}$, namely the trivial points and `(\pm s, -1)`, `(-1, \pm s)`. -/
theorem isHessianPoint_sq_six_solutions {s : ℤ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hn1 : s ≠ -1) :
    let pts : List (ℤ × ℤ) := [(-1, 0), (0, -1), (s, -1), (-s, -1), (-1, s), (-1, -s)]
    pts.Nodup ∧ pts.length = 6 ∧ ∀ pt ∈ pts, IsHessianPoint (s ^ 2) pt.1 pt.2 := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq,
      List.nodup_nil, and_true]
    repeat' (first | constructor | (rintro ⟨h1, h2⟩; omega) | (intro h; omega))
  · intro pt hpt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    rcases hpt with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isHessianPoint_neg_one_zero (s ^ 2)
    · exact isHessianPoint_zero_neg_one (s ^ 2)
    · exact isHessianPoint_sq_left s
    · exact isHessianPoint_sq_neg_left s
    · exact isHessianPoint_sq_right s
    · exact isHessianPoint_sq_neg_right s

/-- Algebraic factorization identity underlying the divisor method on $H_d$. -/
theorem hessian_identity (d x y : ℤ) :
    27 * (x ^ 3 + y ^ 3 + d * x * y + 1) -
        (d ^ 2 + 3 * d * x + 9 * x ^ 2 + 3 * d * y - 9 * x * y + 9 * y ^ 2) *
          (3 * x + 3 * y - d) =
      d ^ 3 + 27 := by
  ring

/-- Counterexample refuting the literal universal-$d_1$ phrasing for $H_d$: at `d = 0 ≠ -3`, the
trivial point `(0, -1)` and divisor `d₁ = 1 ∣ 0^3 + 27` violate the linear formula for `y` and
yield a negative discriminant. -/
theorem hessian_universal_d1_counterexample :
    (0 : ℤ) ≠ -3 ∧ IsHessianPoint 0 0 (-1) ∧ (1 : ℤ) ∣ (0 : ℤ) ^ 3 + 27 ∧
      (-1 : ℚ) ≠ (0 + 1 - 3 * 0 : ℚ) / 3 ∧
      (-27 * (0 : ℤ) ^ 2 * 1 ^ 2 - 18 * 0 * 1 ^ 3 - 3 * 1 ^ 4 -
        12 * ((0 : ℤ) ^ 3 + 27) * 1 : ℤ) < 0 := by
  refine ⟨by norm_num, isHessianPoint_zero_neg_one 0, ⟨27, by norm_num⟩, by norm_num, by norm_num⟩

private theorem int_cube_add_27_ne_zero {d : ℤ} (hd : d ≠ -3) : d ^ 3 + 27 ≠ 0 := by
  have hquad : d ^ 2 - 3 * d + 9 ≠ 0 := by
    have hsq : 0 ≤ (2 * d - 3) ^ 2 := sq_nonneg _
    intro h0
    linarith
  have hfac : d ^ 3 + 27 = (d + 3) * (d ^ 2 - 3 * d + 9) := by ring
  rw [hfac]
  exact mul_ne_zero (fun h ↦ hd (by omega)) hquad

/-- Repaired divisor theorem for integral points on $H_d$: if `d ≠ -3` and `(x, y)` lies on
$H_d$, then there exists a nonzero divisor `d₁` of `d ^ 3 + 27` satisfying `3 * x + 3 * y - d = d₁`,
the linear relation for `y`, and the quadratic discriminant equation for `x`. -/
theorem hessianPoint_exists_divisor {d x y : ℤ} (hd : d ≠ -3) (h : IsHessianPoint d x y) :
    ∃ d₁ : ℤ, d₁ ≠ 0 ∧ d₁ ∣ d ^ 3 + 27 ∧ 3 * x + 3 * y - d = d₁ ∧
      (y : ℚ) = (d + d₁ - 3 * x : ℚ) / 3 ∧
      (18 * d₁ * x - 3 * d * d₁ - 3 * d₁ ^ 2) ^ 2 =
        -27 * d ^ 2 * d₁ ^ 2 - 18 * d * d₁ ^ 3 - 3 * d₁ ^ 4 - 12 * (d ^ 3 + 27) * d₁ := by
  set d₁ : ℤ := 3 * x + 3 * y - d
  set Q : ℤ := d ^ 2 + 3 * d * x + 9 * x ^ 2 + 3 * d * y - 9 * x * y + 9 * y ^ 2
  have hcurve : x ^ 3 + y ^ 3 + d * x * y + 1 = 0 := (isHessianPoint_iff d x y).mp h
  have hid : -Q * d₁ = d ^ 3 + 27 := by
    have := hessian_identity d x y
    rw [hcurve, mul_zero, zero_sub] at this
    dsimp [Q, d₁]
    linear_combination this
  have hne : d ^ 3 + 27 ≠ 0 := int_cube_add_27_ne_zero hd
  have hd₁_ne : d₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hid
    exact hne hid.symm
  have hd₁_dvd : d₁ ∣ d ^ 3 + 27 := ⟨-Q, by linarith⟩
  have hy_rat : (y : ℚ) = (d + d₁ - 3 * x : ℚ) / 3 := by
    have hsum : d + d₁ - 3 * x = 3 * y := by
      dsimp [d₁]
      ring
    have hcast : ((d + d₁ - 3 * x : ℤ) : ℚ) = 3 * (y : ℚ) := by
      rw [hsum]
      push_cast
      ring
    push_cast at hcast
    rw [hcast]
    ring
  have hquad :
      (18 * d₁ * x - 3 * d * d₁ - 3 * d₁ ^ 2) ^ 2 =
        -27 * d ^ 2 * d₁ ^ 2 - 18 * d * d₁ ^ 3 - 3 * d₁ ^ 4 - 12 * (d ^ 3 + 27) * d₁ := by
    have halg :
        (18 * d₁ * x - 3 * d * d₁ - 3 * d₁ ^ 2) ^ 2 =
          12 * d₁ ^ 2 * Q - (27 * d ^ 2 + 18 * d * d₁ + 3 * d₁ ^ 2) * d₁ ^ 2 := by
      dsimp [d₁, Q]
      ring
    rw [halg]
    linear_combination -12 * d₁ * hid
  exact ⟨d₁, hd₁_ne, hd₁_dvd, rfl, hy_rat, hquad⟩

/-- Real square-root solution formula for integral points on $H_d$ with `d ≠ -3`. -/
theorem hessianPoint_real_formula {d x y : ℤ} (hd : d ≠ -3) (h : IsHessianPoint d x y) :
    ∃ (d₁ : ℤ) (s : ℝ), d₁ ≠ 0 ∧ d₁ ∣ d ^ 3 + 27 ∧ 3 * x + 3 * y - d = d₁ ∧
      s ∈ ({1, -1} : Set ℝ) ∧
      (x : ℝ) =
        (3 * (d : ℝ) * d₁ + 3 * (d₁ : ℝ) ^ 2 +
          s * Real.sqrt (-27 * (d : ℝ) ^ 2 * (d₁ : ℝ) ^ 2 - 18 * (d : ℝ) * (d₁ : ℝ) ^ 3 -
            3 * (d₁ : ℝ) ^ 4 - 12 * ((d : ℝ) ^ 3 + 27) * (d₁ : ℝ))) / (18 * (d₁ : ℝ)) ∧
      (y : ℝ) = ((d : ℝ) + d₁ - 3 * x) / 3 := by
  obtain ⟨d₁, hd₁_ne, hd₁_dvd, hd₁_eq, -, hquad⟩ := hessianPoint_exists_divisor hd h
  let A : ℝ := 18 * (d₁ : ℝ) * x - 3 * (d : ℝ) * d₁ - 3 * (d₁ : ℝ) ^ 2
  let D : ℝ := -27 * (d : ℝ) ^ 2 * (d₁ : ℝ) ^ 2 - 18 * (d : ℝ) * (d₁ : ℝ) ^ 3 -
    3 * (d₁ : ℝ) ^ 4 - 12 * ((d : ℝ) ^ 3 + 27) * (d₁ : ℝ)
  have hA2 : A ^ 2 = D := by
    have hq : ((18 * d₁ * x - 3 * d * d₁ - 3 * d₁ ^ 2 : ℤ) ^ 2 : ℝ) =
        ((-27 * d ^ 2 * d₁ ^ 2 - 18 * d * d₁ ^ 3 - 3 * d₁ ^ 4 -
          12 * (d ^ 3 + 27) * d₁ : ℤ) : ℝ) := by
      exact_mod_cast hquad
    push_cast at hq
    exact hq
  have hsqrt : Real.sqrt D = |A| := by rw [← hA2, Real.sqrt_sq_eq_abs]
  have hd₁r : (18 * (d₁ : ℝ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hd₁_ne)
  have hyr : (y : ℝ) = ((d : ℝ) + d₁ - 3 * x) / 3 := by
    have hsum : (d : ℝ) + d₁ - 3 * x = 3 * y := by
      have : ((d + d₁ - 3 * x : ℤ) : ℝ) = ((3 * y : ℤ) : ℝ) := by
        congr 1
        omega
      push_cast at this
      exact this
    rw [hsum]
    ring
  rcases le_or_gt 0 A with hnonneg | hneg
  · refine ⟨d₁, 1, hd₁_ne, hd₁_dvd, hd₁_eq, by simp, ?_, hyr⟩
    rw [hsqrt, abs_of_nonneg hnonneg, one_mul, eq_div_iff hd₁r]
    dsimp [A]
    ring
  · refine ⟨d₁, -1, hd₁_ne, hd₁_dvd, hd₁_eq, by simp, ?_, hyr⟩
    rw [hsqrt, abs_of_neg hneg, eq_div_iff hd₁r]
    dsimp [A]
    ring

/-- The 11 Hessian parameters `d ∈ [-2 * 10^6, 2 * 10^6]` with at least 10 integral solutions
listed in Table 1, together with their listed solution pairs. -/
def table1Entries : List (ℤ × List (ℤ × ℤ)) :=
  [ (-1056, [(1063, -1406), (-1406, 1063), (38, -201), (-201, 38), (7, -86), (-86, 7),
      (4, -65), (-65, 4), (0, -1), (-1, 0)]),
    (25, [(27, -19), (-19, 27), (5, -1), (-1, 5), (0, -1), (-1, 0), (-1, -5), (-5, -1),
      (-2, -7), (-7, -2), (-9, -13), (-13, -9)]),
    (49, [(19, -7), (-7, 19), (7, -1), (-1, 7), (0, -1), (-1, 0), (-1, -7), (-7, -1),
      (-7, -18), (-18, -7)]),
    (225, [(161, -93), (-93, 161), (26, -3), (-3, 26), (15, -1), (-1, 15), (0, -1), (-1, 0),
      (-1, -15), (-15, -1), (-63, -109), (-109, -63)]),
    (1369, [(1159, -733), (-733, 1159), (37, -1), (-1, 37), (0, -1), (-1, 0), (-1, -37),
      (-37, -1), (-373, -657), (-657, -373), (-437, -691), (-691, -437)]),
    (1609, [(1267, -772), (-772, 1267), (468, -133), (-133, 468), (0, -1), (-1, 0), (-11, -133),
      (-133, -11), (-133, -457), (-457, -133), (-331, -693), (-693, -331), (-365, -721),
      (-721, -365)]),
    (9801, [(7791, -4771), (-4771, 7791), (99, -1), (-1, 99), (0, -1), (-1, 0), (-1, -99),
      (-99, -1), (-2989, -4881), (-4881, -2989)]),
    (43089, [(172333, -158006), (-158006, 172333), (6697, -1037), (-1037, 6697), (6135, -871),
      (-871, 6135), (0, -1), (-1, 0), (-16226, -22583), (-22583, -16226)]),
    (66049, [(53793, -33361), (-33361, 53793), (257, -1), (-1, 257), (0, -1), (-1, 0),
      (-1, -257), (-257, -1), (-20511, -33073), (-33073, -20511)]),
    (212521, [(27729, -3610), (-3610, 27729), (461, -1), (-1, 461), (0, -1), (-1, 0), (-1, -461),
      (-461, -1), (-59, -3541), (-3541, -59)]),
    (455625, [(367667, -226929), (-226929, 367667), (675, -1), (-1, 675), (0, -1), (-1, 0),
      (-1, -675), (-675, -1), (-140529, -227683), (-227683, -140529)]) ]

/-- Definitional unfolding of `table1Entries`. -/
theorem table1Entries_def :
    table1Entries =
      [ (-1056, [(1063, -1406), (-1406, 1063), (38, -201), (-201, 38), (7, -86), (-86, 7),
          (4, -65), (-65, 4), (0, -1), (-1, 0)]),
        (25, [(27, -19), (-19, 27), (5, -1), (-1, 5), (0, -1), (-1, 0), (-1, -5), (-5, -1),
          (-2, -7), (-7, -2), (-9, -13), (-13, -9)]),
        (49, [(19, -7), (-7, 19), (7, -1), (-1, 7), (0, -1), (-1, 0), (-1, -7), (-7, -1),
          (-7, -18), (-18, -7)]),
        (225, [(161, -93), (-93, 161), (26, -3), (-3, 26), (15, -1), (-1, 15), (0, -1), (-1, 0),
          (-1, -15), (-15, -1), (-63, -109), (-109, -63)]),
        (1369, [(1159, -733), (-733, 1159), (37, -1), (-1, 37), (0, -1), (-1, 0), (-1, -37),
          (-37, -1), (-373, -657), (-657, -373), (-437, -691), (-691, -437)]),
        (1609, [(1267, -772), (-772, 1267), (468, -133), (-133, 468), (0, -1), (-1, 0),
          (-11, -133), (-133, -11), (-133, -457), (-457, -133), (-331, -693), (-693, -331),
          (-365, -721), (-721, -365)]),
        (9801, [(7791, -4771), (-4771, 7791), (99, -1), (-1, 99), (0, -1), (-1, 0), (-1, -99),
          (-99, -1), (-2989, -4881), (-4881, -2989)]),
        (43089, [(172333, -158006), (-158006, 172333), (6697, -1037), (-1037, 6697), (6135, -871),
          (-871, 6135), (0, -1), (-1, 0), (-16226, -22583), (-22583, -16226)]),
        (66049, [(53793, -33361), (-33361, 53793), (257, -1), (-1, 257), (0, -1), (-1, 0),
          (-1, -257), (-257, -1), (-20511, -33073), (-33073, -20511)]),
        (212521, [(27729, -3610), (-3610, 27729), (461, -1), (-1, 461), (0, -1), (-1, 0),
          (-1, -461), (-461, -1), (-59, -3541), (-3541, -59)]),
        (455625, [(367667, -226929), (-226929, 367667), (675, -1), (-1, 675), (0, -1), (-1, 0),
          (-1, -675), (-675, -1), (-140529, -227683), (-227683, -140529)]) ] := by
  rfl

/-- Every listed point in all 11 rows of `table1Entries` satisfies `IsHessianPoint`. -/
theorem table1_all_valid :
    ∀ row ∈ table1Entries, ∀ pt ∈ row.2, IsHessianPoint row.1 pt.1 pt.2 := by
  decide

/-- Each of the 11 rows of `table1Entries` lists at least 10 pairwise distinct integral points,
with distinct parameter values `d ∈ [-2 * 10^6, 2 * 10^6] \ {-3}`. -/
theorem table1_distinct_and_at_least_ten :
    table1Entries.length = 11 ∧ (table1Entries.map Prod.fst).Nodup ∧
      ∀ row ∈ table1Entries,
        -2 * 10 ^ 6 ≤ row.1 ∧ row.1 ≤ 2 * 10 ^ 6 ∧ row.1 ≠ -3 ∧
          row.2.Nodup ∧ 10 ≤ row.2.length := by
  decide

/-! ### 2. Section 4.2: Genus-3 Curve $X_T$, Congruences, and $Q_{a,b}$ -/

/-- Integral point predicate on the genus-3 Balady--Washington curve
$X_T : (x + y)^4 - 4 x^2 y^2 + T x y (x + y) + 4 = 0$. -/
def IsBaladyWashPoint (T x y : ℤ) : Prop :=
  (x + y) ^ 4 - 4 * x ^ 2 * y ^ 2 + T * x * y * (x + y) + 4 = 0

/-- Definitional unfolding of `IsBaladyWashPoint`. -/
@[simp, grind =] theorem isBaladyWashPoint_iff (T x y : ℤ) :
    IsBaladyWashPoint T x y ↔ (x + y) ^ 4 - 4 * x ^ 2 * y ^ 2 + T * x * y * (x + y) + 4 = 0 := by
  rfl

/-- `IsBaladyWashPoint` is decidable for concrete integer arguments. -/
instance instDecidableIsBaladyWashPoint (T x y : ℤ) : Decidable (IsBaladyWashPoint T x y) :=
  inferInstanceAs (Decidable ((x + y) ^ 4 - 4 * x ^ 2 * y ^ 2 + T * x * y * (x + y) + 4 = 0))

/-- Symmetry of `IsBaladyWashPoint` under swapping `x` and `y`. -/
theorem isBaladyWashPoint_symm {T x y : ℤ} :
    IsBaladyWashPoint T x y ↔ IsBaladyWashPoint T y x := by
  simp only [isBaladyWashPoint_iff]
  constructor <;> intro h <;> linear_combination h

/-- Anti-symmetry of `IsBaladyWashPoint` under `(x, y) ↦ (-y, -x)` and `T ↦ -T`. -/
theorem isBaladyWashPoint_neg_swap {T x y : ℤ} :
    IsBaladyWashPoint T x y ↔ IsBaladyWashPoint (-T) (-y) (-x) := by
  simp only [isBaladyWashPoint_iff]
  constructor <;> intro h <;> linear_combination h

/-- Trivial integral point `(1, -1)` on $X_T$ for every `T : ℤ`. -/
theorem isBaladyWashPoint_one_neg_one (T : ℤ) : IsBaladyWashPoint T 1 (-1) := by
  rw [isBaladyWashPoint_iff]
  ring

/-- Trivial integral point `(-1, 1)` on $X_T$ for every `T : ℤ`. -/
theorem isBaladyWashPoint_neg_one_one (T : ℤ) : IsBaladyWashPoint T (-1) 1 := by
  rw [isBaladyWashPoint_iff]
  ring

/-- Algebraic factorization identity for $X_{2k}$. -/
theorem baladyWash_identity (k x y : ℤ) :
    (8 * x ^ 2 + 32 * x * y + 8 * y ^ 2 - 4 * k * x - 4 * k * y + k ^ 2) *
        (8 * x ^ 2 + 8 * y ^ 2 + 4 * k * x + 4 * k * y + k ^ 2) - (k ^ 4 - 256) =
      64 * ((x + y) ^ 4 - 4 * x ^ 2 * y ^ 2 + 2 * k * x * y * (x + y) + 4) := by
  ring

/-- Counterexample refuting the literal universal-$d_1$ phrasing for $X_T$: at `T = 2` (even,
`T ≠ ±8`), `(x, y) = (1, -1)` lies on $X_2$ and `d₁ = 1` divides `-255`, yet the sum formula
fails. -/
theorem baladyWash_universal_d1_counterexample :
    Even (2 : ℤ) ∧ (2 : ℤ) ≠ 8 ∧ (2 : ℤ) ≠ -8 ∧ IsBaladyWashPoint 2 1 (-1) ∧
      (1 : ℤ) ∣ (((2 : ℤ) ^ 2 + 64) * (2 - 8) * (2 + 8) / 16) ∧
      ((4 * (1 : ℤ) + 4 * (-1) : ℚ) ^ 2) ≠ (1 : ℚ) + (-255 : ℚ) / 1 - (2 : ℚ) ^ 2 / 2 := by
  refine ⟨⟨1, by norm_num⟩, by norm_num, by norm_num, isBaladyWashPoint_one_neg_one 2,
    ⟨-255, by norm_num⟩, by norm_num⟩

/-- Repaired divisor theorem for integral points on $X_T$ with `Even T` and `T ≠ ±8`. -/
theorem baladyWashPoint_exists_divisor {T x y : ℤ} (hT : Even T) (hT8 : T ≠ 8) (hTn8 : T ≠ -8)
    (h : IsBaladyWashPoint T x y) :
    16 ∣ (T ^ 2 + 64) * (T - 8) * (T + 8) ∧
      ∃ d₁ : ℤ, d₁ ≠ 0 ∧ d₁ ∣ (T ^ 2 + 64) * (T - 8) * (T + 8) / 16 ∧
        ((4 * x + 4 * y : ℚ) ^ 2) =
          (d₁ : ℚ) + (((T ^ 2 + 64) * (T - 8) * (T + 8) / 16 : ℤ) : ℚ) / d₁ -
            (T : ℚ) ^ 2 / 2 := by
  rcases hT with ⟨k, rfl⟩
  have hfac16 :
      ((k + k) ^ 2 + 64) * (k + k - 8) * (k + k + 8) = 16 * (k ^ 4 - 256) := by
    ring
  have hdvd16 : 16 ∣ ((k + k) ^ 2 + 64) * (k + k - 8) * (k + k + 8) := ⟨k ^ 4 - 256, hfac16⟩
  have hquot :
      ((k + k) ^ 2 + 64) * (k + k - 8) * (k + k + 8) / 16 = k ^ 4 - 256 := by
    rw [hfac16]
    exact Int.mul_ediv_cancel_left (k ^ 4 - 256) (by norm_num)
  refine ⟨hdvd16, ?_⟩
  rw [hquot]
  have hk4 : k - 4 ≠ 0 := fun h0 ↦ hT8 (by omega)
  have hkn4 : k + 4 ≠ 0 := fun h0 ↦ hTn8 (by omega)
  have hk2_pos : k ^ 2 + 16 ≠ 0 := by nlinarith [sq_nonneg k]
  have hN_ne : k ^ 4 - 256 ≠ 0 := by
    have hfacN : k ^ 4 - 256 = (k ^ 2 + 16) * (k - 4) * (k + 4) := by ring
    rw [hfacN]
    exact mul_ne_zero (mul_ne_zero hk2_pos hk4) hkn4
  set d₁ : ℤ := 8 * x ^ 2 + 32 * x * y + 8 * y ^ 2 - 4 * k * x - 4 * k * y + k ^ 2
  set d₂ : ℤ := 8 * x ^ 2 + 8 * y ^ 2 + 4 * k * x + 4 * k * y + k ^ 2
  have hcurve : (x + y) ^ 4 - 4 * x ^ 2 * y ^ 2 + 2 * k * x * y * (x + y) + 4 = 0 := by
    have h0 := (isBaladyWashPoint_iff (k + k) x y).mp h
    linear_combination h0
  have hprod : d₁ * d₂ = k ^ 4 - 256 := by
    have hid := baladyWash_identity k x y
    rw [hcurve, mul_zero] at hid
    linear_combination hid
  have hd₁_ne : d₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact hN_ne hprod.symm
  have hd₁_dvd : d₁ ∣ k ^ 4 - 256 := ⟨d₂, hprod.symm⟩
  have hsum : d₁ + d₂ = (4 * x + 4 * y) ^ 2 + 2 * k ^ 2 := by
    dsimp [d₁, d₂]
    ring
  have hd₁q : (d₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd₁_ne
  have hd₂q : (d₂ : ℚ) = ((k ^ 4 - 256 : ℤ) : ℚ) / (d₁ : ℚ) := by
    rw [eq_div_iff hd₁q, ← hprod]
    push_cast
    ring
  have hsumq :
      ((4 * x + 4 * y : ℤ) : ℚ) ^ 2 = (d₁ : ℚ) + (d₂ : ℚ) - 2 * (k : ℚ) ^ 2 := by
    have : ((d₁ + d₂ : ℤ) : ℚ) = (((4 * x + 4 * y) ^ 2 + 2 * k ^ 2 : ℤ) : ℚ) := by rw [hsum]
    push_cast at this
    push_cast
    linear_combination -this
  refine ⟨d₁, hd₁_ne, hd₁_dvd, ?_⟩
  have hlhs : ((4 * x + 4 * y : ℚ) ^ 2) = ((4 * x + 4 * y : ℤ) : ℚ) ^ 2 := by
    push_cast; rfl
  have hTsq : ((k + k : ℤ) : ℚ) ^ 2 / 2 = 2 * (k : ℚ) ^ 2 := by
    push_cast; ring
  rw [hlhs, hsumq, hd₂q, hTsq]

/-- The three parameters `T ∈ [40, 154, 77236]` and their four integral points on $X_T$. -/
def corC4Entries : List (ℤ × List (ℤ × ℤ)) :=
  [ (40, [(1, -1), (-1, 1), (-1, -5), (-5, -1)]),
    (154, [(1, -1), (-1, 1), (-5, 37), (37, -5)]),
    (77236, [(1, -1), (-1, 1), (-5, 629), (629, -5)]) ]

/-- Definitional unfolding of `corC4Entries`. -/
theorem corC4Entries_def :
    corC4Entries =
      [ (40, [(1, -1), (-1, 1), (-1, -5), (-5, -1)]),
        (154, [(1, -1), (-1, 1), (-5, 37), (37, -5)]),
        (77236, [(1, -1), (-1, 1), (-5, 629), (629, -5)]) ] := by
  rfl

/-- Each of `T ∈ [40, 154, 77236]` satisfies `Even T`, `T ≠ 8`, `2 ≤ T ≤ 15 * 10^6`, and has
4 pairwise distinct integral solutions on $X_T$ (hence at least 3). -/
theorem cor_C4_cases :
    ∀ row ∈ corC4Entries,
      Even row.1 ∧ row.1 ≠ 8 ∧ 2 ≤ row.1 ∧ row.1 ≤ 15 * 10 ^ 6 ∧
        row.2.Nodup ∧ 3 ≤ row.2.length ∧ row.2.length = 4 ∧
        ∀ pt ∈ row.2, IsBaladyWashPoint row.1 pt.1 pt.2 := by
  intro row hrow
  simp only [corC4Entries, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl
  · refine ⟨⟨20, by norm_num⟩, by norm_num, by norm_num, by norm_num, by decide, by decide,
      by decide, by decide⟩
  · refine ⟨⟨77, by norm_num⟩, by norm_num, by norm_num, by norm_num, by decide, by decide,
      by decide, by decide⟩
  · refine ⟨⟨38618, by norm_num⟩, by norm_num, by norm_num, by norm_num, by decide, by decide,
      by decide, by decide⟩

/-- The Balady--Washington parameter $L(s, p) = -(s^4 - 4 p^2 + 4) / (4 s p)$. -/
def baladyWashL (s p : ℚ) : ℚ :=
  -(s ^ 4 - 4 * p ^ 2 + 4) / (4 * s * p)

/-- Definitional unfolding of `baladyWashL`. -/
theorem baladyWashL_def (s p : ℚ) : baladyWashL s p = -(s ^ 4 - 4 * p ^ 2 + 4) / (4 * s * p) := by
  rfl

/-- The Balady--Washington defining quartic polynomial
$X^4 + (2 s^3 + L s^2 - 4 p s + 2 L p) X^3 - (3 s^2 + 3 L s - 6 p) X^2 + 2 L X + 1$. -/
noncomputable def baladyWashQuartic (s p L : ℚ) : Polynomial ℚ :=
  Polynomial.X ^ 4 +
    Polynomial.C (2 * s ^ 3 + L * s ^ 2 - 4 * p * s + 2 * L * p) * Polynomial.X ^ 3 -
    Polynomial.C (3 * s ^ 2 + 3 * L * s - 6 * p) * Polynomial.X ^ 2 +
    Polynomial.C (2 * L) * Polynomial.X + 1

/-- Definitional unfolding of `baladyWashQuartic`. -/
theorem baladyWashQuartic_def (s p L : ℚ) :
    baladyWashQuartic s p L =
      Polynomial.X ^ 4 +
        Polynomial.C (2 * s ^ 3 + L * s ^ 2 - 4 * p * s + 2 * L * p) * Polynomial.X ^ 3 -
        Polynomial.C (3 * s ^ 2 + 3 * L * s - 6 * p) * Polynomial.X ^ 2 +
        Polynomial.C (2 * L) * Polynomial.X + 1 := by
  rfl

/-- Verification of `baladyWashL` and the three Balady--Washington quartic polynomials generated
from the non-trivial points `(-1, -5)`, `(-5, 37)`, and `(-5, 629)`. -/
theorem baladyWashQuartic_cases :
    let p1 := ((-1 : ℚ) + (-5), (-1 : ℚ) * (-5), (10 : ℚ))
    let p2 := ((-5 : ℚ) + 37, (-5 : ℚ) * 37, (77 / 2 : ℚ))
    let p3 := ((-5 : ℚ) + 629, (-5 : ℚ) * 629, (19309 : ℚ))
    (baladyWashL p1.1 p1.2.1 = p1.2.2 ∧
      baladyWashQuartic p1.1 p1.2.1 p1.2.2 =
        Polynomial.X ^ 4 + Polynomial.C 148 * Polynomial.X ^ 3 +
          Polynomial.C 102 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + 1) ∧
    (baladyWashL p2.1 p2.2.1 = p2.2.2 ∧
      baladyWashQuartic p2.1 p2.2.1 p2.2.2 =
        Polynomial.X ^ 4 + Polynomial.C 114395 * Polynomial.X ^ 3 -
          Polynomial.C 7878 * Polynomial.X ^ 2 + Polynomial.C 77 * Polynomial.X + 1) ∧
    (baladyWashL p3.1 p3.2.1 = p3.2.2 ∧
      baladyWashQuartic p3.1 p3.2.1 p3.2.2 =
        Polynomial.X ^ 4 + Polynomial.C 7890798742 * Polynomial.X ^ 3 -
          Polynomial.C 37333446 * Polynomial.X ^ 2 + Polynomial.C 38618 * Polynomial.X + 1) := by
  refine ⟨⟨by norm_num [baladyWashL], ?_⟩, ⟨by norm_num [baladyWashL], ?_⟩,
    ⟨by norm_num [baladyWashL], ?_⟩⟩
  · simp only [baladyWashQuartic_def]
    rw [show (2 * (-1 + -5 : ℚ) ^ 3 + 10 * (-1 + -5) ^ 2 - 4 * (-1 * -5) * (-1 + -5) +
        2 * 10 * (-1 * -5) : ℚ) = 148 by norm_num]
    rw [show (3 * (-1 + -5 : ℚ) ^ 2 + 3 * 10 * (-1 + -5) - 6 * (-1 * -5) : ℚ) = -102 by norm_num]
    rw [show (2 * (10 : ℚ) : ℚ) = 20 by norm_num]
    rw [map_neg]
    ring
  · simp only [baladyWashQuartic_def]
    rw [show (2 * (-5 + 37 : ℚ) ^ 3 + (77 / 2) * (-5 + 37) ^ 2 - 4 * (-5 * 37) * (-5 + 37) +
        2 * (77 / 2) * (-5 * 37) : ℚ) = 114395 by norm_num]
    rw [show (3 * (-5 + 37 : ℚ) ^ 2 + 3 * (77 / 2) * (-5 + 37) - 6 * (-5 * 37) : ℚ) =
        7878 by norm_num]
    rw [show (2 * (77 / 2 : ℚ) : ℚ) = 77 by norm_num]
  · simp only [baladyWashQuartic_def]
    rw [show (2 * (-5 + 629 : ℚ) ^ 3 + 19309 * (-5 + 629) ^ 2 - 4 * (-5 * 629) * (-5 + 629) +
        2 * 19309 * (-5 * 629) : ℚ) = 7890798742 by norm_num]
    rw [show (3 * (-5 + 629 : ℚ) ^ 2 + 3 * 19309 * (-5 + 629) - 6 * (-5 * 629) : ℚ) =
        37333446 by norm_num]
    rw [show (2 * (19309 : ℚ) : ℚ) = 38618 by norm_num]

/-- Simultaneous integer divisibility system associated with the Balady--Washington curve:
$y \mid x^4 + 4$, $x \mid y^4 + 4$, and $x + y \mid 4 - 4 x^2 y^2$. -/
def IsQuarticCongInt (x y : ℤ) : Prop :=
  y ∣ x ^ 4 + 4 ∧ x ∣ y ^ 4 + 4 ∧ (x + y) ∣ 4 - 4 * x ^ 2 * y ^ 2

/-- Definitional unfolding of `IsQuarticCongInt`. -/
@[simp, grind =] theorem isQuarticCongInt_iff (x y : ℤ) :
    IsQuarticCongInt x y ↔ y ∣ x ^ 4 + 4 ∧ x ∣ y ^ 4 + 4 ∧ (x + y) ∣ 4 - 4 * x ^ 2 * y ^ 2 := by
  rfl

/-- `IsQuarticCongInt` is decidable for concrete integer arguments. -/
instance instDecidableIsQuarticCongInt (x y : ℤ) : Decidable (IsQuarticCongInt x y) :=
  inferInstanceAs (Decidable (y ∣ x ^ 4 + 4 ∧ x ∣ y ^ 4 + 4 ∧ (x + y) ∣ 4 - 4 * x ^ 2 * y ^ 2))

/-- Every integral point `(x, y)` on $X_T$ solves the simultaneous divisibility system
`IsQuarticCongInt x y`. -/
theorem IsBaladyWashPoint.to_isQuarticCongInt {T x y : ℤ} (h : IsBaladyWashPoint T x y) :
    IsQuarticCongInt x y := by
  rw [isBaladyWashPoint_iff] at h
  refine ⟨⟨-(4 * x ^ 3 + 6 * x ^ 2 * y + 4 * x * y ^ 2 + y ^ 3 - 4 * x ^ 2 * y +
        T * x * (x + y)), by linear_combination h⟩,
      ⟨-(x ^ 3 + 4 * x ^ 2 * y + 6 * x * y ^ 2 + 4 * y ^ 3 - 4 * x * y ^ 2 +
        T * y * (x + y)), by linear_combination h⟩,
      ⟨-((x + y) ^ 3 + T * x * y), by linear_combination h⟩⟩

/-- The 10 pairs `(x, y)` and non-integer values `T(x, y)` from Table 2 solving `IsQuarticCongInt`
but yielding non-integral `T`. -/
def table2Entries : List (ℤ × ℤ × ℚ) :=
  [ (-20, 26, 1385 / 4),
    (-20, 34, 761 / 4),
    (-4, 10, 85 / 4),
    (-2, 4, 59 / 4),
    (2, 2, 49 / 4),
    (2, 4, 87 / 4),
    (2, 10, 319 / 4),
    (4, 26, 983 / 4),
    (10, 122, 7393 / 4),
    (148, 4322, 556227 / 4) ]

/-- Definitional unfolding of `table2Entries`. -/
theorem table2Entries_def :
    table2Entries =
      [ (-20, 26, 1385 / 4),
        (-20, 34, 761 / 4),
        (-4, 10, 85 / 4),
        (-2, 4, 59 / 4),
        (2, 2, 49 / 4),
        (2, 4, 87 / 4),
        (2, 10, 319 / 4),
        (4, 26, 983 / 4),
        (10, 122, 7393 / 4),
        (148, 4322, 556227 / 4) ] := by
  rfl

private theorem rat_den_ne_one_of_eq_div_four {T : ℚ} (n : ℤ) (hT : 4 * T = n) (hn : n % 4 ≠ 0) :
    T.den ≠ 1 := by
  intro hden
  have hint := Rat.intCast_num_of_den_eq_one hden
  have h4 : (4 : ℤ) * T.num = n := by
    have hq : (4 : ℚ) * (T.num : ℚ) = (n : ℚ) := by
      rw [hint]
      exact hT
    exact_mod_cast hq
  apply hn
  rw [← h4, Int.mul_emod_right]

private theorem not_exists_baladyWash_of_rat {x y : ℤ} {T : ℚ} (hden : T.den ≠ 1)
    (hxy : x * y * (x + y) ≠ 0)
    (heq : (x + y : ℚ) ^ 4 - 4 * (x : ℚ) ^ 2 * (y : ℚ) ^ 2 + 4 = T * x * y * (x + y)) :
    ¬ ∃ T₀ : ℤ, IsBaladyWashPoint T₀ x y := by
  rintro ⟨T₀, hpt⟩
  rw [isBaladyWashPoint_iff] at hpt
  have hq : ((x : ℚ) + y) ^ 4 - 4 * (x : ℚ) ^ 2 * (y : ℚ) ^ 2 + 4 =
      (-(T₀ : ℚ)) * (x : ℚ) * (y : ℚ) * ((x : ℚ) + (y : ℚ)) := by
    have : (((x + y) ^ 4 - 4 * x ^ 2 * y ^ 2 + 4 : ℤ) : ℚ) =
        (((-T₀) * x * y * (x + y) : ℤ) : ℚ) := by
      congr 1
      linear_combination hpt
    push_cast at this
    exact this
  have hprod : (x : ℚ) * (y : ℚ) * ((x : ℚ) + (y : ℚ)) ≠ 0 := by
    have : ((x * y * (x + y) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hxy
    push_cast at this
    exact this
  have heq' : T * ((x : ℚ) * (y : ℚ) * ((x : ℚ) + (y : ℚ))) =
      (-(T₀ : ℚ)) * ((x : ℚ) * (y : ℚ) * ((x : ℚ) + (y : ℚ))) := by
    linear_combination -heq + hq
  have hT : T = ((-T₀ : ℤ) : ℚ) := by
    push_cast
    exact mul_right_cancel₀ hprod heq'
  apply hden
  rw [hT, Rat.den_intCast]

private theorem table2_row_valid {x y : ℤ} {T : ℚ} (n : ℤ) (hT : 4 * T = n) (hn : n % 4 ≠ 0)
    (hcong : IsQuarticCongInt x y) (hxy : x * y * (x + y) ≠ 0)
    (heq : (x + y : ℚ) ^ 4 - 4 * (x : ℚ) ^ 2 * (y : ℚ) ^ 2 + 4 = T * x * y * (x + y)) :
    IsQuarticCongInt x y ∧
      ((x + y : ℚ) ^ 4 - 4 * (x : ℚ) ^ 2 * (y : ℚ) ^ 2 + 4 = T * x * y * (x + y)) ∧
      T.den ≠ 1 ∧ ¬ ∃ T₀ : ℤ, IsBaladyWashPoint T₀ x y := by
  have hden := rat_den_ne_one_of_eq_div_four n hT hn
  exact ⟨hcong, heq, hden, not_exists_baladyWash_of_rat hden hxy heq⟩

/-- Every row of `table2Entries` satisfies `IsQuarticCongInt`, yields the listed rational value
`T(x, y)` with denominator not equal to `1`, and admits no integer `T₀` with
`IsBaladyWashPoint T₀ x y`. -/
theorem table2_all_valid :
    table2Entries.length = 10 ∧ table2Entries.Nodup ∧
      ∀ row ∈ table2Entries,
        IsQuarticCongInt row.1 row.2.1 ∧
          ((row.1 + row.2.1 : ℚ) ^ 4 - 4 * (row.1 : ℚ) ^ 2 * (row.2.1 : ℚ) ^ 2 + 4 =
            row.2.2 * row.1 * row.2.1 * (row.1 + row.2.1)) ∧
          row.2.2.den ≠ 1 ∧ ¬ ∃ T₀ : ℤ, IsBaladyWashPoint T₀ row.1 row.2.1 := by
  refine ⟨by decide, by decide, fun row hrow ↦ ?_⟩
  simp only [table2Entries, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact table2_row_valid 1385 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact table2_row_valid 761 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact table2_row_valid 85 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact table2_row_valid 59 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact table2_row_valid 49 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact table2_row_valid 87 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact table2_row_valid 319 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact table2_row_valid 983 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact table2_row_valid 7393 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact table2_row_valid 556227 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)

/-- Integral point predicate on $Q_{a,b} : x^4 - 4 y^2 + a x y + b = 0$. -/
def IsQabPoint (a b x y : ℤ) : Prop :=
  x ^ 4 - 4 * y ^ 2 + a * x * y + b = 0

/-- Definitional unfolding of `IsQabPoint`. -/
@[simp, grind =] theorem isQabPoint_iff (a b x y : ℤ) :
    IsQabPoint a b x y ↔ x ^ 4 - 4 * y ^ 2 + a * x * y + b = 0 := by
  rfl

/-- `IsQabPoint` is decidable for concrete integer arguments. -/
instance instDecidableIsQabPoint (a b x y : ℤ) : Decidable (IsQabPoint a b x y) :=
  inferInstanceAs (Decidable (x ^ 4 - 4 * y ^ 2 + a * x * y + b = 0))

/-- Symmetry of $Q_{a,b}$ under negation `(x, y) ↦ (-x, -y)`. -/
theorem isQabPoint_neg {a b x y : ℤ} : IsQabPoint a b x y ↔ IsQabPoint a b (-x) (-y) := by
  simp only [isQabPoint_iff]
  constructor <;> intro h <;> linear_combination h

/-- Trivial integral point `(0, 1)` on $Q_{a,4}$ for every `a : ℤ`. -/
theorem isQabPoint_zero_one (a : ℤ) : IsQabPoint a 4 0 1 := by
  rw [isQabPoint_iff]
  ring

/-- Trivial integral point `(0, -1)` on $Q_{a,4}$ for every `a : ℤ`. -/
theorem isQabPoint_zero_neg_one (a : ℤ) : IsQabPoint a 4 0 (-1) := by
  rw [isQabPoint_iff]
  ring

/-- The degree-2 map $\varphi(x, y) = (x + y, x y)$ sends integral points of $X_T$ to integral
points of $Q_{T, 4}$. -/
theorem phiMap_mem_qab {T x y : ℤ} (h : IsBaladyWashPoint T x y) :
    IsQabPoint T 4 (x + y) (x * y) := by
  rw [isBaladyWashPoint_iff] at h
  rw [isQabPoint_iff]
  linear_combination h

/-- Algebraic factorization identity underlying the divisor method on $Q_{a,b}$. -/
theorem qab_identity (a b x y : ℤ) :
    (32 * x ^ 2 - 8 * a * x + 64 * y + a ^ 2) * (32 * x ^ 2 + 8 * a * x - 64 * y + a ^ 2) -
        (a ^ 4 - 1024 * b) =
      1024 * (x ^ 4 - 4 * y ^ 2 + a * x * y + b) := by
  ring

/-- Counterexample refuting the literal universal-$d_1$ phrasing for $Q_{a,b}$: at `(a, b) = (4, 4)`
with `4^4 ≠ 1024 * 4` and `g = 16`, the point `(0, 1)` and divisor `d₁ = 1 ∣ -15` violate the
quadratic identity for `64 * x^2`. -/
theorem qab_universal_d1_counterexample :
    (4 : ℤ) ^ 4 ≠ 1024 * 4 ∧
      (Int.gcd 32 (Int.gcd (8 * 4) ((4 : ℤ) ^ 2)) : ℤ) = 16 ∧
      IsQabPoint 4 4 0 1 ∧
      (1 : ℤ) ∣ ((4 : ℤ) ^ 4 - 1024 * 4) / (16 : ℤ) ^ 2 ∧
      64 * (0 : ℚ) ^ 2 ≠
        (1 : ℚ) * 16 + (((4 : ℤ) ^ 4 - 1024 * 4) / (16 : ℤ) ^ 2 : ℤ) * 16 / 1 -
          2 * (4 : ℚ) ^ 2 := by
  refine ⟨by norm_num, by decide, isQabPoint_zero_one 4, ⟨-15, by norm_num⟩, by norm_num⟩

/-- Repaired divisor theorem for integral points on $Q_{a,b}$ when `a ^ 4 ≠ 1024 * b`. -/
theorem qabPoint_exists_divisor {a b x y : ℤ} (hab : a ^ 4 ≠ 1024 * b)
    (h : IsQabPoint a b x y) :
    let g : ℤ := (Int.gcd 32 (Int.gcd (8 * a) (a ^ 2)) : ℤ)
    g ≠ 0 ∧ g ^ 2 ∣ a ^ 4 - 1024 * b ∧
      ∃ d₁ : ℤ, d₁ ≠ 0 ∧ d₁ ∣ (a ^ 4 - 1024 * b) / g ^ 2 ∧
        64 * (x : ℚ) ^ 2 =
          (d₁ : ℚ) * g + (((a ^ 4 - 1024 * b) / g ^ 2 : ℤ) : ℚ) * g / d₁ -
            2 * (a : ℚ) ^ 2 := by
  dsimp only
  set g : ℤ := (Int.gcd 32 (Int.gcd (8 * a) (a ^ 2)) : ℤ)
  have hg_pos : 0 < g :=
    Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ (by norm_num : (32 : ℤ) ≠ 0))
  have hg_ne : g ≠ 0 := ne_of_gt hg_pos
  have hg32 : g ∣ 32 := Int.gcd_dvd_left _ _
  have hgr : g ∣ (Int.gcd (8 * a) (a ^ 2) : ℤ) := Int.gcd_dvd_right _ _
  have hg8a : g ∣ 8 * a := dvd_trans hgr (Int.gcd_dvd_left _ _)
  have hga2 : g ∣ a ^ 2 := dvd_trans hgr (Int.gcd_dvd_right _ _)
  set F₁ : ℤ := 32 * x ^ 2 - 8 * a * x + 64 * y + a ^ 2
  set F₂ : ℤ := 32 * x ^ 2 + 8 * a * x - 64 * y + a ^ 2
  have hg32x2 : g ∣ 32 * x ^ 2 := dvd_mul_of_dvd_left hg32 _
  have hg64y : g ∣ 64 * y := by
    rw [show (64 * y : ℤ) = 32 * (2 * y) by ring]
    exact dvd_mul_of_dvd_left hg32 _
  have hg8ax : g ∣ 8 * a * x := dvd_mul_of_dvd_left hg8a _
  have hgF₁ : g ∣ F₁ :=
    Int.dvd_add (Int.dvd_add (Int.dvd_sub hg32x2 hg8ax) hg64y) hga2
  have hgF₂ : g ∣ F₂ :=
    Int.dvd_add (Int.dvd_sub (Int.dvd_add hg32x2 hg8ax) hg64y) hga2
  obtain ⟨d₁, hd₁⟩ := hgF₁
  obtain ⟨d₂, hd₂⟩ := hgF₂
  have hcurve : x ^ 4 - 4 * y ^ 2 + a * x * y + b = 0 := (isQabPoint_iff a b x y).mp h
  have hprodF : F₁ * F₂ = a ^ 4 - 1024 * b := by
    have hid := qab_identity a b x y
    rw [hcurve, mul_zero] at hid
    linear_combination hid
  have hprod : g ^ 2 * (d₁ * d₂) = a ^ 4 - 1024 * b := by
    rw [← hprodF, hd₁, hd₂]
    ring
  have hg2_dvd : g ^ 2 ∣ a ^ 4 - 1024 * b := ⟨d₁ * d₂, hprod.symm⟩
  have hquot : (a ^ 4 - 1024 * b) / g ^ 2 = d₁ * d₂ := by
    rw [← hprod]
    exact Int.mul_ediv_cancel_left (d₁ * d₂) (pow_ne_zero 2 hg_ne)
  have hd₁_ne : d₁ ≠ 0 := by
    intro h0
    apply hab
    rw [h0, zero_mul, mul_zero] at hprod
    linear_combination -hprod
  have hd₁_dvd : d₁ ∣ (a ^ 4 - 1024 * b) / g ^ 2 := ⟨d₂, hquot⟩
  have hsum : g * d₁ + g * d₂ = 64 * x ^ 2 + 2 * a ^ 2 := by
    rw [← hd₁, ← hd₂]
    dsimp [F₁, F₂]
    ring
  have hd₁q : (d₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd₁_ne
  have hsumq : 64 * (x : ℚ) ^ 2 = (d₁ : ℚ) * g + (d₂ : ℚ) * g - 2 * (a : ℚ) ^ 2 := by
    have : ((g * d₁ + g * d₂ : ℤ) : ℚ) = ((64 * x ^ 2 + 2 * a ^ 2 : ℤ) : ℚ) := by rw [hsum]
    push_cast at this
    linear_combination -this
  have hd₂q : (d₂ : ℚ) * (g : ℚ) = (((a ^ 4 - 1024 * b) / g ^ 2 : ℤ) : ℚ) * g / d₁ := by
    rw [hquot, eq_div_iff hd₁q]
    push_cast
    ring
  refine ⟨hg_ne, hg2_dvd, d₁, hd₁_ne, hd₁_dvd, ?_⟩
  rw [hsumq, hd₂q]

/-- The 8 parameters `a ∈ [0, 5 * 10^6]` for which $Q_{4a, 4}$ has 10 integral solutions in
Table 3, together with their listed integral points. -/
def table3Entries : List (ℤ × List (ℤ × ℤ)) :=
  [ (250, [(0, 1), (156, 42485), (-10, 1), (-156, 3485), (10, -1), (-10, -2501), (0, -1),
      (10, 2501), (156, -3485), (-156, -42485)]),
    (691, [(0, 1), (112, 77897), (-112, 505), (-24, -16589), (24, 16589), (112, -505),
      (-112, -77897), (-24, 5), (0, -1), (24, -5)]),
    (6750, [(-30, -202501), (0, 1), (-2142, 355265), (30, -1), (2142, 14813765), (-30, 1),
      (-2142, -14813765), (30, 202501), (2142, -355265), (0, -1)]),
    (13718, [(0, 1), (-38, 1), (38, -1), (7964, -8538133), (38, 521285), (7964, 117788285),
      (-38, -521285), (0, -1), (-7964, -117788285), (-7964, 8538133)]),
    (19924, [(0, 1), (-4216, -84929585), (-904, 9265), (-4216, 930001), (-904, -18020561),
      (904, 18020561), (4216, -930001), (904, -9265), (4216, 84929585), (0, -1)]),
    (50510, [(0, 1), (-4556, -230590685), (4556, -467125), (-258, 85), (-4556, 467125),
      (258, 13031665), (4556, 230590685), (-258, -13031665), (258, -85), (0, -1)]),
    (236788, [(0, 1), (23212, 5509495865), (-23212, -5509495865), (-23212, 13172809),
      (659512, -152988152785), (-659512, 152988152785), (23212, -13172809),
      (659512, 309152680241), (0, -1), (-659512, -309152680241)]),
    (715822, [(-413444, -318861253093), (413444, -22908942125), (142, -1), (-142, -101646725),
      (-413444, 22908942125), (0, -1), (0, 1), (413444, 318861253093), (-142, 1),
      (142, 101646725)]) ]

/-- Definitional unfolding of `table3Entries`. -/
theorem table3Entries_def :
    table3Entries =
      [ (250, [(0, 1), (156, 42485), (-10, 1), (-156, 3485), (10, -1), (-10, -2501), (0, -1),
          (10, 2501), (156, -3485), (-156, -42485)]),
        (691, [(0, 1), (112, 77897), (-112, 505), (-24, -16589), (24, 16589), (112, -505),
          (-112, -77897), (-24, 5), (0, -1), (24, -5)]),
        (6750, [(-30, -202501), (0, 1), (-2142, 355265), (30, -1), (2142, 14813765), (-30, 1),
          (-2142, -14813765), (30, 202501), (2142, -355265), (0, -1)]),
        (13718, [(0, 1), (-38, 1), (38, -1), (7964, -8538133), (38, 521285), (7964, 117788285),
          (-38, -521285), (0, -1), (-7964, -117788285), (-7964, 8538133)]),
        (19924, [(0, 1), (-4216, -84929585), (-904, 9265), (-4216, 930001), (-904, -18020561),
          (904, 18020561), (4216, -930001), (904, -9265), (4216, 84929585), (0, -1)]),
        (50510, [(0, 1), (-4556, -230590685), (4556, -467125), (-258, 85), (-4556, 467125),
          (258, 13031665), (4556, 230590685), (-258, -13031665), (258, -85), (0, -1)]),
        (236788, [(0, 1), (23212, 5509495865), (-23212, -5509495865), (-23212, 13172809),
          (659512, -152988152785), (-659512, 152988152785), (23212, -13172809),
          (659512, 309152680241), (0, -1), (-659512, -309152680241)]),
        (715822, [(-413444, -318861253093), (413444, -22908942125), (142, -1), (-142, -101646725),
          (-413444, 22908942125), (0, -1), (0, 1), (413444, 318861253093), (-142, 1),
          (142, 101646725)]) ] := by
  rfl

/-- Every listed point in all 8 rows (80 points) of `table3Entries` lies on $Q_{4a, 4}$. -/
theorem table3_all_valid :
    ∀ row ∈ table3Entries, ∀ pt ∈ row.2, IsQabPoint (4 * row.1) 4 pt.1 pt.2 := by
  decide

/-- Each of the 8 rows of `table3Entries` has 10 pairwise distinct integral points, with distinct
parameters `a ∈ [0, 5 * 10^6]`. -/
theorem table3_distinct_and_ten :
    table3Entries.length = 8 ∧ (table3Entries.map Prod.fst).Nodup ∧
      ∀ row ∈ table3Entries, 0 ≤ row.1 ∧ row.1 ≤ 5 * 10 ^ 6 ∧ row.2.Nodup ∧ row.2.length = 10 := by
  decide

end Papers.arxiv_2106_14558

end
