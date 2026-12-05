module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinming Wen, Xiao Wen Chang, "On the
   Success Probability of Three Detectors for the Box-Constrained Integer Linear Model",
   arXiv:2108.00492 (v1), https://arxiv.org/abs/2108.00492. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Pi.Interval
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Box-Constrained Integer Linear Model: Rounding, Babai, and BILS Detectors

This module formalizes Section I (`\label{s:introduction}`) and Section II-A (`\label{ss:BRBB}`)
of Jinming Wen and Xiao-Wen Chang, *"On the Success Probability of Three Detectors for the
Box-Constrained Integer Linear Model"* (`arXiv:2108.00492v1`).

## Main declarations

* `Papers.arxiv_2108_00492.roundNearestInt`, `Papers.arxiv_2108_00492.boxClampInt`,
  `Papers.arxiv_2108_00492.boxRoundingInterval`: nearest-integer rounding `⌈t - 1 / 2⌉`, integer
  clamping to `[l, u]`, and coordinate rounding intervals `\mathcal{I}_i(\hat{x})` (`\eqref{e:I}`).
* `Papers.arxiv_2108_00492.bilsBox`, `Papers.arxiv_2108_00492.bilsFinbox`,
  `Papers.arxiv_2108_00492.intVecToReal`: the integer box `\mathcal{B}` (`\eqref{e:box}`) as a
  `Set` and `Finset`, and the real cast.
* `Papers.arxiv_2108_00492.bilsObjective`, `Papers.arxiv_2108_00492.qrBilsObjective`,
  `Papers.arxiv_2108_00492.bilsRealLS`: least-squares objectives (`\eqref{e:BILS}`,
  `\eqref{e:BILSR}`) and unconstrained real least-squares estimate `d = R⁻¹ \tilde{y}`
  (`\eqref{e:d}`).
* `Papers.arxiv_2108_00492.boxRoundingDetector`, `Papers.arxiv_2108_00492.ordRoundingDetector`,
  `Papers.arxiv_2108_00492.babaiCoord`, `Papers.arxiv_2108_00492.boxBabaiDetector`,
  `Papers.arxiv_2108_00492.ordBabaiDetector`, `Papers.arxiv_2108_00492.IsBILSSolution`,
  `Papers.arxiv_2108_00492.IsOILSSolution`: the rounding (`\eqref{e:Rounding}`), Babai
  (`\eqref{e:Babai}`), and BILS/OILS (`\eqref{e:BILSR}`, `\eqref{e:OILS}`) detectors.

## Source correspondence

* Section I (`\label{s:introduction}`), `\eqref{e:model}`, `\eqref{e:box}`, `\eqref{e:BILS}`,
  `\eqref{e:OILS}`.
* Section II-A–B (`\label{ss:BRBB}`), `\eqref{e:qr}`, `\eqref{e:modelqr}`, `\eqref{e:BILSR}`,
  `\eqref{e:d}`, `\eqref{e:Rounding}`, `\eqref{e:Babai}`, `\eqref{e:I}`, `\eqref{e:BRcond}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real Matrix
open scoped Topology ENNReal NNReal
namespace Papers.arxiv_2108_00492

/-! ### 1. Nearest-integer rounding and box clamping -/

/-- Nearest-integer rounding on `ℝ`, breaking half-integer ties toward the smaller integer:
`\lfloor t \rceil = \lceil t - 1 / 2 \rceil`. -/
def roundNearestInt (t : ℝ) : ℤ := ⌈t - 1 / 2⌉
theorem roundNearestInt_def (t : ℝ) : roundNearestInt t = ⌈t - 1 / 2⌉ := rfl
@[simp, grind =] theorem roundNearestInt_le_iff {t : ℝ} {k : ℤ} :
    roundNearestInt t ≤ k ↔ t ≤ (k : ℝ) + 1 / 2 := by
  rw [roundNearestInt_def, Int.ceil_le, sub_le_iff_le_add]
@[simp, grind =] theorem lt_roundNearestInt_iff {t : ℝ} {k : ℤ} :
    k < roundNearestInt t ↔ (k : ℝ) + 1 / 2 < t := by
  rw [roundNearestInt_def, Int.lt_ceil, lt_sub_iff_add_lt]
@[simp, grind =] theorem roundNearestInt_lt_iff {t : ℝ} {k : ℤ} :
    roundNearestInt t < k ↔ t ≤ (k : ℝ) - 1 / 2 := by
  rw [roundNearestInt_def, Int.ceil_lt_iff]; constructor <;> intro h <;> linarith
@[simp, grind =] theorem le_roundNearestInt_iff {t : ℝ} {k : ℤ} :
    k ≤ roundNearestInt t ↔ (k : ℝ) - 1 / 2 < t := by
  rw [← not_lt, roundNearestInt_lt_iff, not_le]
@[simp] theorem roundNearestInt_eq_iff {t : ℝ} {k : ℤ} :
    roundNearestInt t = k ↔ (k : ℝ) - 1 / 2 < t ∧ t ≤ (k : ℝ) + 1 / 2 := by
  rw [le_antisymm_iff, roundNearestInt_le_iff, le_roundNearestInt_iff, and_comm]
@[simp] theorem roundNearestInt_intCast (k : ℤ) : roundNearestInt (k : ℝ) = k := by
  rw [roundNearestInt_eq_iff]; constructor <;> linarith
@[simp] theorem roundNearestInt_add_intCast (t : ℝ) (k : ℤ) :
    roundNearestInt (t + (k : ℝ)) = roundNearestInt t + k := by
  rw [roundNearestInt_def, roundNearestInt_def,
    show t + (k : ℝ) - 1 / 2 = t - 1 / 2 + (k : ℝ) by ring, Int.ceil_add_intCast]
@[simp] theorem roundNearestInt_intCast_add (k : ℤ) (t : ℝ) :
    roundNearestInt ((k : ℝ) + t) = k + roundNearestInt t := by
  rw [add_comm (k : ℝ) t, roundNearestInt_add_intCast, add_comm]
/-- Nearest-integer rounding `roundNearestInt` is measurable. -/
@[fun_prop] theorem measurable_roundNearestInt : Measurable roundNearestInt := by
  refine measurable_to_countable' fun k => ?_
  have hpre : roundNearestInt ⁻¹' {k} = Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
    ext t; simp [Set.mem_Ioc]
  rw [hpre]; exact measurableSet_Ioc
/-- Clamping of an integer `z` to the closed integer interval `[l, u]`. -/
def boxClampInt (l u z : ℤ) : ℤ := if z < l then l else if z ≤ u then z else u
theorem boxClampInt_def (l u z : ℤ) :
    boxClampInt l u z = if z < l then l else if z ≤ u then z else u := rfl
/-- When `z < l`, `boxClampInt l u z` clamps to the lower bound `l`. -/
theorem boxClampInt_of_lt {l u z : ℤ} (h : z < l) : boxClampInt l u z = l := ite_eq_left h
/-- When `z ∈ [l, u]`, `boxClampInt l u z` leaves `z` unchanged. -/
theorem boxClampInt_of_mem_Icc {l u z : ℤ} (h : z ∈ Set.Icc l u) : boxClampInt l u z = z := by
  rw [boxClampInt_def, ite_eq_right (not_lt.mpr h.1), ite_eq_left h.2]
/-- When `l ≤ u < z`, `boxClampInt l u z` clamps to the upper bound `u`. -/
theorem boxClampInt_of_gt {l u z : ℤ} (hlu : l ≤ u) (h : u < z) : boxClampInt l u z = u := by
  rw [boxClampInt_def, ite_eq_right (not_lt.mpr (hlu.trans h.le)), ite_eq_right (not_le.mpr h)]
/-- For `l ≤ u`, `boxClampInt l u z` always lies in `[l, u]`. -/
theorem boxClampInt_mem_Icc {l u : ℤ} (hlu : l ≤ u) (z : ℤ) : boxClampInt l u z ∈ Set.Icc l u := by
  rw [boxClampInt_def]; split_ifs with h₁ h₂
  · exact ⟨le_rfl, hlu⟩
  · exact ⟨not_lt.mp h₁, h₂⟩
  · exact ⟨hlu, le_rfl⟩
/-- The coordinate rounding interval `\mathcal{I}_i(\hat{x})` from `\eqref{e:I}`:
`(-\infty, 1/2]` at `\hat{x}_i = \ell_i`, `(-1/2, \infty)` at `\hat{x}_i = u_i`, and
`(-1/2, 1/2]` in the strict interior `\ell_i < \hat{x}_i < u_i`. -/
def boxRoundingInterval {n : ℕ} (ℓ u xhat : Fin n → ℤ) (i : Fin n) : Set ℝ :=
  if xhat i = ℓ i then Set.Iic (1 / 2)
  else if xhat i = u i then Set.Ioi (-1 / 2)
  else Set.Ioc (-1 / 2) (1 / 2)
theorem boxRoundingInterval_def {n : ℕ} (ℓ u xhat : Fin n → ℤ) (i : Fin n) :
    boxRoundingInterval ℓ u xhat i =
      if xhat i = ℓ i then Set.Iic (1 / 2)
      else if xhat i = u i then Set.Ioi (-1 / 2)
      else Set.Ioc (-1 / 2) (1 / 2) := rfl
/-- At the lower boundary `\hat{x}_i = \ell_i`, `\mathcal{I}_i(\hat{x}) = (-\infty, 1/2]`. -/
theorem boxRoundingInterval_of_eq_left {n : ℕ} {ℓ u xhat : Fin n → ℤ} {i : Fin n}
    (h : xhat i = ℓ i) : boxRoundingInterval ℓ u xhat i = Set.Iic (1 / 2) := ite_eq_left h
/-- At `\hat{x}_i = u_i` (with `\ell_i < u_i`), `\mathcal{I}_i(\hat{x}) = (-1/2, \infty)`. -/
theorem boxRoundingInterval_of_eq_right {n : ℕ} {ℓ u xhat : Fin n → ℤ} {i : Fin n}
    (hlu : ℓ i < u i) (h : xhat i = u i) : boxRoundingInterval ℓ u xhat i = Set.Ioi (-1 / 2) := by
  rw [boxRoundingInterval_def, ite_eq_right (by omega), ite_eq_left h]
/-- In the strict interior `\ell_i < \hat{x}_i < u_i`, `\mathcal{I}_i(\hat{x}) = (-1/2, 1/2]`. -/
theorem boxRoundingInterval_of_lt_of_lt {n : ℕ} {ℓ u xhat : Fin n → ℤ} {i : Fin n}
    (hl : ℓ i < xhat i) (hu : xhat i < u i) :
    boxRoundingInterval ℓ u xhat i = Set.Ioc (-1 / 2) (1 / 2) := by
  rw [boxRoundingInterval_def, ite_eq_right hl.ne', ite_eq_right hu.ne]
/-- Every coordinate interval `boxRoundingInterval ℓ u xhat i` is measurable. -/
theorem measurableSet_boxRoundingInterval {n : ℕ} (ℓ u xhat : Fin n → ℤ) (i : Fin n) :
    MeasurableSet (boxRoundingInterval ℓ u xhat i) := by
  rw [boxRoundingInterval_def]; split_ifs
  · exact measurableSet_Iic
  · exact measurableSet_Ioi
  · exact measurableSet_Ioc
/-- The interior interval `(-1/2, 1/2]` is contained in `boxRoundingInterval ℓ u xhat i`. -/
theorem Ioc_subset_boxRoundingInterval {n : ℕ} (ℓ u xhat : Fin n → ℤ) (i : Fin n) :
    Set.Ioc (-1 / 2) (1 / 2) ⊆ boxRoundingInterval ℓ u xhat i := by
  rw [boxRoundingInterval_def]; split_ifs
  · exact Ioc_subset_Iic_self
  · exact Ioc_subset_Ioi_self
  · exact Subset.rfl
/-- Clamped nearest-integer rounding of `d` equals `\hat{x}_i \in [\ell_i, u_i]` (with
`\ell_i < u_i`) iff `d - \hat{x}_i \in \mathrm{boxRoundingInterval}\ \ell\ u\ \hat{x}\ i`. -/
theorem boxClampInt_roundNearestInt_eq_iff {n : ℕ} {ℓ u xhat : Fin n → ℤ} {i : Fin n}
    (hlu : ℓ i < u i) (hx : xhat i ∈ Set.Icc (ℓ i) (u i)) (d : ℝ) :
    boxClampInt (ℓ i) (u i) (roundNearestInt d) = xhat i ↔
      d - (xhat i : ℝ) ∈ boxRoundingInterval ℓ u xhat i := by
  rcases hx with ⟨hlx, hxu⟩
  by_cases hleft : xhat i = ℓ i
  · rw [boxRoundingInterval_of_eq_left hleft, hleft, mem_Iic,
      show d - (ℓ i : ℝ) ≤ 1 / 2 ↔ d ≤ (ℓ i : ℝ) + 1 / 2 by constructor <;> intro h <;> linarith,
      ← roundNearestInt_le_iff, boxClampInt_def]
    split_ifs with h₁ h₂ <;> omega
  · by_cases hright : xhat i = u i
    · rw [boxRoundingInterval_of_eq_right hlu hright, hright, mem_Ioi,
        show (-1 / 2 : ℝ) < d - (u i : ℝ) ↔ (u i : ℝ) - 1 / 2 < d by
          constructor <;> intro h <;> linarith,
        ← le_roundNearestInt_iff, boxClampInt_def]
      split_ifs with h₁ h₂ <;> omega
    · have hlx' : ℓ i < xhat i := lt_of_le_of_ne hlx (Ne.symm hleft)
      have hxu' : xhat i < u i := lt_of_le_of_ne hxu hright
      rw [boxRoundingInterval_of_lt_of_lt hlx' hxu', mem_Ioc,
        show (-1 / 2 : ℝ) < d - (xhat i : ℝ) ∧ d - (xhat i : ℝ) ≤ 1 / 2 ↔
          (xhat i : ℝ) - 1 / 2 < d ∧ d ≤ (xhat i : ℝ) + 1 / 2 by
          constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩,
        ← roundNearestInt_eq_iff, boxClampInt_def]
      split_ifs with h₁ h₂ <;> omega

/-! ### 2. Constraint box `\mathcal{B}` and integer-vector embedding -/

/-- The integer constraint box `\mathcal{B} = \{x \in \mathbb{Z}^n : \ell \le x \le u\}`
from `\eqref{e:box}` as a set. -/
def bilsBox {n : ℕ} (ℓ u : Fin n → ℤ) : Set (Fin n → ℤ) := Set.Icc ℓ u
theorem bilsBox_def {n : ℕ} (ℓ u : Fin n → ℤ) : bilsBox ℓ u = Set.Icc ℓ u := rfl
/-- The integer constraint box `\mathcal{B}` (`\eqref{e:box}`) as a `Finset`. -/
def bilsFinbox {n : ℕ} (ℓ u : Fin n → ℤ) : Finset (Fin n → ℤ) := Finset.Icc ℓ u
theorem bilsFinbox_def {n : ℕ} (ℓ u : Fin n → ℤ) : bilsFinbox ℓ u = Finset.Icc ℓ u := rfl
@[simp, grind =] theorem mem_bilsBox_iff {n : ℕ} {ℓ u x : Fin n → ℤ} :
    x ∈ bilsBox ℓ u ↔ ∀ i, ℓ i ≤ x i ∧ x i ≤ u i := by
  rw [bilsBox_def, Set.mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
@[simp, grind =] theorem mem_bilsFinbox_iff {n : ℕ} {ℓ u x : Fin n → ℤ} :
    x ∈ bilsFinbox ℓ u ↔ ∀ i, ℓ i ≤ x i ∧ x i ≤ u i := by
  rw [bilsFinbox_def, Finset.mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
@[simp] theorem coe_bilsFinbox {n : ℕ} (ℓ u : Fin n → ℤ) :
    (bilsFinbox ℓ u : Set (Fin n → ℤ)) = bilsBox ℓ u := Finset.coe_Icc ℓ u
/-- The constraint box `bilsBox ℓ u` is finite. -/
theorem bilsBox_finite {n : ℕ} (ℓ u : Fin n → ℤ) : (bilsBox ℓ u).Finite := by
  rw [← coe_bilsFinbox]; exact Finset.finite_toSet _
/-- When `\ell_i \le u_i` for all `i`, the constraint box `bilsBox ℓ u` is nonempty. -/
theorem bilsBox_nonempty {n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i ≤ u i) :
    (bilsBox ℓ u).Nonempty := ⟨ℓ, mem_bilsBox_iff.mpr fun i => ⟨le_rfl, hlu i⟩⟩
/-- When `\ell_i \le u_i` for all `i`, the finite constraint box `bilsFinbox ℓ u` is nonempty. -/
theorem bilsFinbox_nonempty {n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i ≤ u i) :
    (bilsFinbox ℓ u).Nonempty := ⟨ℓ, mem_bilsFinbox_iff.mpr fun i => ⟨le_rfl, hlu i⟩⟩
/-- The cardinality of `bilsFinbox ℓ u` (cast to `ℝ`) is `\prod_{i=1}^n (u_i - \ell_i + 1)`. -/
theorem card_bilsFinbox_eq_prod {n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i ≤ u i) :
    ((bilsFinbox ℓ u).card : ℝ) = ∏ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ) := by
  rw [bilsFinbox_def, Pi.card_Icc, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := hlu i; rw [Int.card_Icc]
  have htoNat : ((u i + 1 - ℓ i).toNat : ℤ) = u i - ℓ i + 1 := by omega
  exact_mod_cast htoNat
/-- Coordinatewise cast of an integer vector `Fin n → ℤ` to a real vector `Fin n → ℝ`. -/
def intVecToReal {n : ℕ} (x : Fin n → ℤ) : Fin n → ℝ := fun i => (x i : ℝ)
theorem intVecToReal_def {n : ℕ} (x : Fin n → ℤ) : intVecToReal x = fun i => (x i : ℝ) := rfl
@[simp, grind =] theorem intVecToReal_apply {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    intVecToReal x i = (x i : ℝ) := rfl
@[simp] theorem intVecToReal_add {n : ℕ} (x y : Fin n → ℤ) :
    intVecToReal (x + y) = intVecToReal x + intVecToReal y := by ext i; simp
@[simp] theorem intVecToReal_sub {n : ℕ} (x y : Fin n → ℤ) :
    intVecToReal (x - y) = intVecToReal x - intVecToReal y := by ext i; simp
@[simp] theorem intVecToReal_zero {n : ℕ} : intVecToReal (0 : Fin n → ℤ) = 0 := by ext i; simp
/-- The integer-to-real vector cast `intVecToReal` is injective. -/
theorem intVecToReal_injective {n : ℕ} : Function.Injective (intVecToReal (n := n)) :=
  fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)

/-! ### 3. Linear model, QR reduction, and least-squares objectives -/

/-- The squared Euclidean least-squares objective `‖y - A x‖₂²`
of `\eqref{e:BILS}` and `\eqref{e:OILS}`. -/
def bilsObjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (x : Fin n → ℤ) : ℝ := ‖WithLp.toLp 2 (y - A *ᵥ intVecToReal x)‖ ^ 2
theorem bilsObjective_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (x : Fin n → ℤ) : bilsObjective A y x = ‖WithLp.toLp 2 (y - A *ᵥ intVecToReal x)‖ ^ 2 := rfl
/-- The QR-reduced least-squares objective `‖\tilde{y} - R x‖₂²` from `\eqref{e:BILSR}`. -/
def qrBilsObjective {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (ytilde : Fin n → ℝ)
    (x : Fin n → ℤ) : ℝ := ‖WithLp.toLp 2 (ytilde - R *ᵥ intVecToReal x)‖ ^ 2
theorem qrBilsObjective_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (ytilde : Fin n → ℝ)
    (x : Fin n → ℤ) :
    qrBilsObjective R ytilde x = ‖WithLp.toLp 2 (ytilde - R *ᵥ intVecToReal x)‖ ^ 2 := rfl
private theorem norm_toLp_two_sq_eq_dotProduct {k : ℕ} (u : Fin k → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [PiLp.norm_sq_eq_of_L2, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq]
/-- Left-multiplying `y = A \hat{x} + v` (`\eqref{e:model}`) by `Qᵀ` under `A = Q R`
(`\eqref{e:qr}`) with `Qᵀ Q = I` gives `\tilde{y} = R \hat{x} + \tilde{v}` (`\eqref{e:modelqr}`). -/
theorem qr_transformed_model {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q * R) (hQ : Q.transpose * Q = 1)
    {y v : Fin m → ℝ} {xhat : Fin n → ℤ} (hy : y = A *ᵥ intVecToReal xhat + v) :
    Q.transpose *ᵥ y = R *ᵥ intVecToReal xhat + Q.transpose *ᵥ v := by
  rw [hy, hA, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
/-- Under `A = Q R` with `Qᵀ Q = I`, `‖y - A x‖₂² = ‖Qᵀ y - R x‖₂² + (‖y‖₂² - ‖Qᵀ y‖₂²)`. -/
theorem bilsObjective_eq_qrBilsObjective_add {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q * R) (hQ : Q.transpose * Q = 1)
    (y : Fin m → ℝ) (x : Fin n → ℤ) :
    bilsObjective A y x =
      qrBilsObjective R (Q.transpose *ᵥ y) x +
        (‖WithLp.toLp 2 y‖ ^ 2 - ‖WithLp.toLp 2 (Q.transpose *ᵥ y)‖ ^ 2) := by
  rw [bilsObjective_def, qrBilsObjective_def, hA, ← mulVec_mulVec]
  set w : Fin n → ℝ := R *ᵥ intVecToReal x
  repeat rw [norm_toLp_two_sq_eq_dotProduct]
  have hQw : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w := by
    rw [dotProduct_mulVec, vecMul_mulVec, hQ, vecMul_one]
  have hQy : y ⬝ᵥ (Q *ᵥ w) = (Q.transpose *ᵥ y) ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hyQ : (Q *ᵥ w) ⬝ᵥ y = w ⬝ᵥ (Q.transpose *ᵥ y) := by
    rw [dotProduct_comm, hQy, dotProduct_comm]
  simp only [sub_dotProduct, dotProduct_sub, hQw, hQy, hyQ]; ring
/-- Equivalence of objective comparisons between `\eqref{e:BILS}` and `\eqref{e:BILSR}`. -/
theorem bilsObjective_le_iff_qrBilsObjective_le {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q * R) (hQ : Q.transpose * Q = 1)
    (y : Fin m → ℝ) (x₁ x₂ : Fin n → ℤ) :
    bilsObjective A y x₁ ≤ bilsObjective A y x₂ ↔
      qrBilsObjective R (Q.transpose *ᵥ y) x₁ ≤ qrBilsObjective R (Q.transpose *ᵥ y) x₂ := by
  rw [bilsObjective_eq_qrBilsObjective_add hA hQ y x₁,
    bilsObjective_eq_qrBilsObjective_add hA hQ y x₂, add_le_add_iff_right]
/-- Equivalence of BILS minimizers over `bilsBox ℓ u` between `\eqref{e:BILS}` and
`\eqref{e:BILSR}`. -/
theorem isMinOn_bilsObjective_iff_qrBilsObjective {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q * R) (hQ : Q.transpose * Q = 1)
    (ℓ u : Fin n → ℤ) (y : Fin m → ℝ) (xstar : Fin n → ℤ) :
    (∀ x ∈ bilsBox ℓ u, bilsObjective A y xstar ≤ bilsObjective A y x) ↔
      (∀ x ∈ bilsBox ℓ u,
        qrBilsObjective R (Q.transpose *ᵥ y) xstar ≤ qrBilsObjective R (Q.transpose *ᵥ y) x) :=
  forall₂_congr fun x _ => bilsObjective_le_iff_qrBilsObjective_le hA hQ y xstar x

/-! ### 4. The three detector families -/

/-- The unconstrained real least-squares estimate `d = R⁻¹ \tilde{y}` from `\eqref{e:d}`. -/
def bilsRealLS {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (ytilde : Fin n → ℝ) : Fin n → ℝ :=
  R⁻¹ *ᵥ ytilde
theorem bilsRealLS_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (ytilde : Fin n → ℝ) :
    bilsRealLS R ytilde = R⁻¹ *ᵥ ytilde := rfl
@[simp, grind =] theorem bilsRealLS_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (ytilde : Fin n → ℝ) (i : Fin n) : bilsRealLS R ytilde i = (R⁻¹ *ᵥ ytilde) i := rfl
/-- The box-constrained rounding detector `x^{\mathrm{BR}}` from `\eqref{e:Rounding}`. -/
def boxRoundingDetector {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (ytilde : Fin n → ℝ) : Fin n → ℤ :=
  fun i => boxClampInt (ℓ i) (u i) (roundNearestInt (bilsRealLS R ytilde i))
theorem boxRoundingDetector_def {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (ytilde : Fin n → ℝ) :
    boxRoundingDetector ℓ u R ytilde =
      fun i => boxClampInt (ℓ i) (u i) (roundNearestInt (bilsRealLS R ytilde i)) := rfl
@[simp, grind =] theorem boxRoundingDetector_apply {n : ℕ} (ℓ u : Fin n → ℤ)
    (R : Matrix (Fin n) (Fin n) ℝ) (ytilde : Fin n → ℝ) (i : Fin n) :
    boxRoundingDetector ℓ u R ytilde i =
      boxClampInt (ℓ i) (u i) (roundNearestInt (bilsRealLS R ytilde i)) := rfl
/-- The ordinary rounding detector `x^{\mathrm{OR}}` without box clamping. -/
def ordRoundingDetector {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (ytilde : Fin n → ℝ) : Fin n → ℤ := fun i => roundNearestInt (bilsRealLS R ytilde i)
theorem ordRoundingDetector_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (ytilde : Fin n → ℝ) :
    ordRoundingDetector R ytilde = fun i => roundNearestInt (bilsRealLS R ytilde i) := rfl
@[simp, grind =] theorem ordRoundingDetector_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (ytilde : Fin n → ℝ) (i : Fin n) :
    ordRoundingDetector R ytilde i = roundNearestInt (bilsRealLS R ytilde i) := rfl
/-- The `i`-th intermediate Babai scalar `c_i = (\tilde{y}_i - \sum_{j > i} r_{ij} x_j) / r_{ii}`
from `\eqref{e:Babai}`. -/
def babaiCoord {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (ytilde : Fin n → ℝ)
    (x : Fin n → ℤ) (i : Fin n) : ℝ :=
  (ytilde i - ∑ j ∈ Finset.Ioi i, R i j * (x j : ℝ)) / R i i
theorem babaiCoord_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (ytilde : Fin n → ℝ)
    (x : Fin n → ℤ) (i : Fin n) :
    babaiCoord R ytilde x i = (ytilde i - ∑ j ∈ Finset.Ioi i, R i j * (x j : ℝ)) / R i i := rfl
/-- The box-constrained Babai detector `x^{\mathrm{BB}}` from `\eqref{e:Babai}`. -/
def boxBabaiDetector {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (ytilde : Fin n → ℝ) (i : Fin n) : ℤ :=
  boxClampInt (ℓ i) (u i) (roundNearestInt
    ((ytilde i - ∑ j ∈ (Finset.Ioi i).attach,
      R i j.1 * (boxBabaiDetector ℓ u R ytilde j.1 : ℝ)) / R i i))
termination_by n - i.val
decreasing_by have hj : i < j.1 := Finset.mem_Ioi.mp j.2; omega
@[simp] theorem boxBabaiDetector_apply {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (ytilde : Fin n → ℝ) (i : Fin n) :
    boxBabaiDetector ℓ u R ytilde i =
      boxClampInt (ℓ i) (u i)
        (roundNearestInt (babaiCoord R ytilde (boxBabaiDetector ℓ u R ytilde) i)) := by
  rw [boxBabaiDetector, babaiCoord]
  exact congrArg
    (fun s => boxClampInt (ℓ i) (u i) (roundNearestInt ((ytilde i - s) / R i i)))
    (Finset.sum_attach (Finset.Ioi i) fun j => R i j * (boxBabaiDetector ℓ u R ytilde j : ℝ))
/-- The ordinary Babai nearest-plane detector `x^{\mathrm{OB}}` without box clamping. -/
def ordBabaiDetector {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (ytilde : Fin n → ℝ) (i : Fin n) : ℤ :=
  roundNearestInt
    ((ytilde i - ∑ j ∈ (Finset.Ioi i).attach,
      R i j.1 * (ordBabaiDetector R ytilde j.1 : ℝ)) / R i i)
termination_by n - i.val
decreasing_by have hj : i < j.1 := Finset.mem_Ioi.mp j.2; omega
@[simp] theorem ordBabaiDetector_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (ytilde : Fin n → ℝ) (i : Fin n) :
    ordBabaiDetector R ytilde i =
      roundNearestInt (babaiCoord R ytilde (ordBabaiDetector R ytilde) i) := by
  rw [ordBabaiDetector, babaiCoord]
  exact congrArg
    (fun s => roundNearestInt ((ytilde i - s) / R i i))
    (Finset.sum_attach (Finset.Ioi i) fun j => R i j * (ordBabaiDetector R ytilde j : ℝ))
private theorem measurable_bilsRealLS_coord {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Measurable fun ytilde : Fin n → ℝ => bilsRealLS R ytilde i := by
  simp only [bilsRealLS_apply, mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
/-- The box-constrained rounding detector `boxRoundingDetector ℓ u R` is measurable. -/
@[fun_prop] theorem measurable_boxRoundingDetector {n : ℕ} (ℓ u : Fin n → ℤ)
    (R : Matrix (Fin n) (Fin n) ℝ) : Measurable (boxRoundingDetector ℓ u R) :=
  measurable_pi_iff.mpr fun i =>
    (Measurable.of_discrete (f := boxClampInt (ℓ i) (u i))).comp
      (measurable_roundNearestInt.comp (measurable_bilsRealLS_coord R i))
/-- The ordinary rounding detector `ordRoundingDetector R` is measurable. -/
@[fun_prop] theorem measurable_ordRoundingDetector {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (ordRoundingDetector R) :=
  measurable_pi_iff.mpr fun i => measurable_roundNearestInt.comp (measurable_bilsRealLS_coord R i)
private theorem measurable_boxBabaiDetector_coord {n : ℕ} (ℓ u : Fin n → ℤ)
    (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Measurable fun ytilde : Fin n → ℝ => boxBabaiDetector ℓ u R ytilde i := by
  have hsum : Measurable fun ytilde : Fin n → ℝ =>
      ∑ j ∈ (Finset.Ioi i).attach, R i j.1 * (boxBabaiDetector ℓ u R ytilde j.1 : ℝ) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul
      ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
        (measurable_boxBabaiDetector_coord ℓ u R j.1))
  have h : (fun ytilde : Fin n → ℝ => boxBabaiDetector ℓ u R ytilde i) = fun ytilde =>
      boxClampInt (ℓ i) (u i) (roundNearestInt ((ytilde i - ∑ j ∈ (Finset.Ioi i).attach,
        R i j.1 * (boxBabaiDetector ℓ u R ytilde j.1 : ℝ)) / R i i)) := by
    ext ytilde; rw [boxBabaiDetector]
  rw [h]
  exact (Measurable.of_discrete (f := boxClampInt (ℓ i) (u i))).comp
    (measurable_roundNearestInt.comp (((measurable_pi_apply i).sub hsum).div_const (R i i)))
termination_by n - i.val
decreasing_by have hj : i < j.1 := Finset.mem_Ioi.mp j.2; omega
/-- The box-constrained Babai detector `boxBabaiDetector ℓ u R` is measurable. -/
@[fun_prop] theorem measurable_boxBabaiDetector {n : ℕ} (ℓ u : Fin n → ℤ)
    (R : Matrix (Fin n) (Fin n) ℝ) : Measurable (boxBabaiDetector ℓ u R) :=
  measurable_pi_iff.mpr (measurable_boxBabaiDetector_coord ℓ u R)
private theorem measurable_ordBabaiDetector_coord {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Measurable fun ytilde : Fin n → ℝ => ordBabaiDetector R ytilde i := by
  have hsum : Measurable fun ytilde : Fin n → ℝ =>
      ∑ j ∈ (Finset.Ioi i).attach, R i j.1 * (ordBabaiDetector R ytilde j.1 : ℝ) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul
      ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
        (measurable_ordBabaiDetector_coord R j.1))
  have h : (fun ytilde : Fin n → ℝ => ordBabaiDetector R ytilde i) = fun ytilde =>
      roundNearestInt ((ytilde i - ∑ j ∈ (Finset.Ioi i).attach,
        R i j.1 * (ordBabaiDetector R ytilde j.1 : ℝ)) / R i i) := by
    ext ytilde; rw [ordBabaiDetector]
  rw [h]
  exact measurable_roundNearestInt.comp (((measurable_pi_apply i).sub hsum).div_const (R i i))
termination_by n - i.val
decreasing_by have hj : i < j.1 := Finset.mem_Ioi.mp j.2; omega
/-- The ordinary Babai detector `ordBabaiDetector R` is measurable. -/
@[fun_prop] theorem measurable_ordBabaiDetector {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (ordBabaiDetector R) :=
  measurable_pi_iff.mpr (measurable_ordBabaiDetector_coord R)
private theorem bilsRealLS_model_eq {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R.det) (xhat : Fin n → ℤ) (v : Fin n → ℝ) :
    bilsRealLS R (R *ᵥ intVecToReal xhat + v) = intVecToReal xhat + R⁻¹ *ᵥ v := by
  rw [bilsRealLS_def, mulVec_add, mulVec_mulVec, Matrix.nonsing_inv_mul R hR, one_mulVec]
/-- Exact success condition `\eqref{e:BRcond}` for the box-constrained rounding detector. -/
theorem boxRoundingDetector_eq_iff {n : ℕ} {ℓ u xhat : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det) (hlu : ∀ i, ℓ i < u i)
    (hxhat : xhat ∈ bilsBox ℓ u) (v : Fin n → ℝ) :
    boxRoundingDetector ℓ u R (R *ᵥ intVecToReal xhat + v) = xhat ↔
      ∀ i, (R⁻¹ *ᵥ v) i ∈ boxRoundingInterval ℓ u xhat i := by
  rw [funext_iff]; refine forall_congr' fun i => ?_
  rw [boxRoundingDetector_apply,
    boxClampInt_roundNearestInt_eq_iff (hlu i) ((mem_bilsBox_iff.mp hxhat) i),
    bilsRealLS_model_eq hR xhat v, Pi.add_apply, intVecToReal_apply, add_sub_cancel_left]
/-- Exact success condition for the ordinary rounding detector. -/
theorem ordRoundingDetector_eq_iff {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R.det) (xhat : Fin n → ℤ) (v : Fin n → ℝ) :
    ordRoundingDetector R (R *ᵥ intVecToReal xhat + v) = xhat ↔
      ∀ i, (R⁻¹ *ᵥ v) i ∈ Set.Ioc (-1 / 2) (1 / 2) := by
  rw [funext_iff]; refine forall_congr' fun i => ?_
  rw [ordRoundingDetector_apply, bilsRealLS_model_eq hR xhat v, Pi.add_apply, intVecToReal_apply,
    roundNearestInt_intCast_add, add_eq_left, roundNearestInt_eq_iff, Int.cast_zero, zero_sub,
    zero_add, ← neg_div, ← mem_Ioc]
private theorem upperTriangular_mulVec_apply {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) (xhat : Fin n → ℤ) (i : Fin n) :
    (R *ᵥ intVecToReal xhat) i =
      R i i * (xhat i : ℝ) + ∑ j ∈ Finset.Ioi i, R i j * (xhat j : ℝ) := by
  rw [mulVec, dotProduct]
  have hsplit : (Finset.univ : Finset (Fin n)) = Finset.Iio i ∪ ({i} ∪ Finset.Ioi i) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton,
      Finset.mem_Ioi, true_iff]
    exact lt_trichotomy j i
  have hdisj₁ : Disjoint (Finset.Iio i) ({i} ∪ Finset.Ioi i) := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioi] at ha hb
    rcases hb with rfl | hb
    · exact ha.ne rfl
    · exact (ha.trans hb).ne rfl
  have hdisj₂ : Disjoint ({i} : Finset (Fin n)) (Finset.Ioi i) := by simp
  rw [hsplit, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂, Finset.sum_singleton]
  have hzero : ∑ j ∈ Finset.Iio i, R i j * intVecToReal xhat j = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hR (Finset.mem_Iio.mp hj), zero_mul]
  rw [hzero, zero_add]; rfl
private theorem babaiCoord_model_eq_of_eq_on_Ioi {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (xhat x : Fin n → ℤ)
    (v : Fin n → ℝ) (i : Fin n) (hx : ∀ j ∈ Finset.Ioi i, x j = xhat j) :
    babaiCoord R (R *ᵥ intVecToReal xhat + v) x i = (xhat i : ℝ) + v i / R i i := by
  rw [babaiCoord_def, Pi.add_apply, upperTriangular_mulVec_apply hR xhat i]
  have hsum : ∑ j ∈ Finset.Ioi i, R i j * (x j : ℝ) =
      ∑ j ∈ Finset.Ioi i, R i j * (xhat j : ℝ) :=
    Finset.sum_congr rfl fun j hj => by rw [hx j hj]
  rw [hsum]; have hne : R i i ≠ 0 := (hR_pos i).ne'; field_simp; ring
private theorem boxBabaiDetector_coord_eq_of_forall {n : ℕ} {ℓ u xhat : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i)
    (hlu : ∀ i, ℓ i < u i) (hxhat : xhat ∈ bilsBox ℓ u) {v : Fin n → ℝ}
    (hv : ∀ k, v k / R k k ∈ boxRoundingInterval ℓ u xhat k) (i : Fin n) :
    boxBabaiDetector ℓ u R (R *ᵥ intVecToReal xhat + v) i = xhat i := by
  rw [boxBabaiDetector_apply]
  have hIoi : ∀ j ∈ Finset.Ioi i,
      boxBabaiDetector ℓ u R (R *ᵥ intVecToReal xhat + v) j = xhat j :=
    fun j _ => boxBabaiDetector_coord_eq_of_forall hR hR_pos hlu hxhat hv j
  rw [babaiCoord_model_eq_of_eq_on_Ioi hR hR_pos xhat _ v i hIoi,
    boxClampInt_roundNearestInt_eq_iff (hlu i) ((mem_bilsBox_iff.mp hxhat) i),
    add_sub_cancel_left]
  exact hv i
termination_by n - i.val
decreasing_by have hij : i < j := Finset.mem_Ioi.mp ‹j ∈ Finset.Ioi i›; omega
/-- Exact success condition for the box-constrained Babai detector `x^{\mathrm{BB}}`. -/
theorem boxBabaiDetector_eq_iff {n : ℕ} {ℓ u xhat : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i)
    (hlu : ∀ i, ℓ i < u i) (hxhat : xhat ∈ bilsBox ℓ u) (v : Fin n → ℝ) :
    boxBabaiDetector ℓ u R (R *ᵥ intVecToReal xhat + v) = xhat ↔
      ∀ i, v i / R i i ∈ boxRoundingInterval ℓ u xhat i := by
  refine ⟨fun h i => ?_, fun hv => funext fun i =>
    boxBabaiDetector_coord_eq_of_forall hR hR_pos hlu hxhat hv i⟩
  have hi : boxBabaiDetector ℓ u R (R *ᵥ intVecToReal xhat + v) i = xhat i := congrFun h i
  rw [boxBabaiDetector_apply, h,
    babaiCoord_model_eq_of_eq_on_Ioi hR hR_pos xhat xhat v i (fun _ _ => rfl),
    boxClampInt_roundNearestInt_eq_iff (hlu i) ((mem_bilsBox_iff.mp hxhat) i),
    add_sub_cancel_left] at hi
  exact hi
private theorem ordBabaiDetector_coord_eq_of_forall {n : ℕ} {xhat : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i)
    {v : Fin n → ℝ} (hv : ∀ k, v k / R k k ∈ Set.Ioc (-1 / 2) (1 / 2)) (i : Fin n) :
    ordBabaiDetector R (R *ᵥ intVecToReal xhat + v) i = xhat i := by
  rw [ordBabaiDetector_apply]
  have hIoi : ∀ j ∈ Finset.Ioi i,
      ordBabaiDetector R (R *ᵥ intVecToReal xhat + v) j = xhat j :=
    fun j _ => ordBabaiDetector_coord_eq_of_forall hR hR_pos hv j
  rw [babaiCoord_model_eq_of_eq_on_Ioi hR hR_pos xhat _ v i hIoi,
    roundNearestInt_intCast_add, add_eq_left, roundNearestInt_eq_iff, Int.cast_zero,
    zero_sub, zero_add, ← neg_div, ← mem_Ioc]
  exact hv i
termination_by n - i.val
decreasing_by have hij : i < j := Finset.mem_Ioi.mp ‹j ∈ Finset.Ioi i›; omega
/-- Exact success condition for the ordinary Babai detector `x^{\mathrm{OB}}`. -/
theorem ordBabaiDetector_eq_iff {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i)
    (xhat : Fin n → ℤ) (v : Fin n → ℝ) :
    ordBabaiDetector R (R *ᵥ intVecToReal xhat + v) = xhat ↔
      ∀ i, v i / R i i ∈ Set.Ioc (-1 / 2) (1 / 2) := by
  refine ⟨fun h i => ?_, fun hv => funext fun i =>
    ordBabaiDetector_coord_eq_of_forall hR hR_pos hv i⟩
  have hi : ordBabaiDetector R (R *ᵥ intVecToReal xhat + v) i = xhat i := congrFun h i
  rw [ordBabaiDetector_apply, h,
    babaiCoord_model_eq_of_eq_on_Ioi hR hR_pos xhat xhat v i (fun _ _ => rfl),
    roundNearestInt_intCast_add, add_eq_left, roundNearestInt_eq_iff, Int.cast_zero,
    zero_sub, zero_add, ← neg_div, ← mem_Ioc] at hi
  exact hi
/-- Measurable solution selector for the QR-reduced BILS problem `\eqref{e:BILSR}`. -/
def IsBILSSolution {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (xBL : (Fin n → ℝ) → (Fin n → ℤ)) : Prop :=
  Measurable xBL ∧ ∀ ytilde : Fin n → ℝ, xBL ytilde ∈ bilsBox ℓ u ∧
    ∀ x ∈ bilsBox ℓ u, qrBilsObjective R ytilde (xBL ytilde) ≤ qrBilsObjective R ytilde x
theorem isBILSSolution_def {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (xBL : (Fin n → ℝ) → (Fin n → ℤ)) :
    IsBILSSolution ℓ u R xBL ↔ Measurable xBL ∧ ∀ ytilde : Fin n → ℝ,
      xBL ytilde ∈ bilsBox ℓ u ∧
        ∀ x ∈ bilsBox ℓ u, qrBilsObjective R ytilde (xBL ytilde) ≤ qrBilsObjective R ytilde x :=
  Iff.rfl
/-- Measurable solution selector for the QR-reduced OILS problem `\eqref{e:OILS}`. -/
def IsOILSSolution {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (xOL : (Fin n → ℝ) → (Fin n → ℤ)) : Prop :=
  Measurable xOL ∧ ∀ ytilde : Fin n → ℝ, ∀ x : Fin n → ℤ,
    qrBilsObjective R ytilde (xOL ytilde) ≤ qrBilsObjective R ytilde x
theorem isOILSSolution_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (xOL : (Fin n → ℝ) → (Fin n → ℤ)) :
    IsOILSSolution R xOL ↔ Measurable xOL ∧ ∀ ytilde : Fin n → ℝ, ∀ x : Fin n → ℤ,
      qrBilsObjective R ytilde (xOL ytilde) ≤ qrBilsObjective R ytilde x := Iff.rfl

end Papers.arxiv_2108_00492
