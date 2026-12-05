module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. W. Hone, "Casting light on shadow
   Somos sequences", arXiv:2111.10905, https://arxiv.org/abs/2111.10905, DOI:
   https://doi.org/10.1017/s0017089522000167. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.DualNumber

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dual Somos-4 and Shadow Sequences

Foundational definitions and elementary algebraic identities for the dual-number Somos-4
recurrence, its even/odd separation, the QRT ratio map and conserved invariants, the third-order
linear difference reduction, the discrete Toda map, and the Hankel moment recursion.

## Main declarations

- `Papers.arxiv_2111_10905.isUnit_dualNumber_iff`,
  `Papers.arxiv_2111_10905.dualNumber_inv_eq`:
  unit characterization and reciprocal formula in dual numbers.
- `Papers.arxiv_2111_10905.IsSomos4`, `Papers.arxiv_2111_10905.IsOddSomos4`,
  `Papers.arxiv_2111_10905.IsHomogShadow`,
  `Papers.arxiv_2111_10905.isSomos4_dualNumber_iff`:
  Somos-4 recurrence over commutative rings, dual-number separation into even and odd parts,
  scaling symmetry, and time-reversal symmetry.
- `Papers.arxiv_2111_10905.ratioSeq`, `Papers.arxiv_2111_10905.IsQRT`,
  `Papers.arxiv_2111_10905.qrtInvariant`, `Papers.arxiv_2111_10905.somos4Invariant`:
  QRT ratio recurrence and rational first integral $J$.
- `Papers.arxiv_2111_10905.linCoeffC0`, `Papers.arxiv_2111_10905.linCoeffC1`,
  `Papers.arxiv_2111_10905.linCoeffC2`, `Papers.arxiv_2111_10905.linCoeffC3`,
  `Papers.arxiv_2111_10905.linInhomD`, `Papers.arxiv_2111_10905.j1Invariant`,
  `Papers.arxiv_2111_10905.diffOpL`, `Papers.arxiv_2111_10905.diffOpF`,
  `Papers.arxiv_2111_10905.IsLin3`, `Papers.arxiv_2111_10905.isOddSomos4_iff_isLin3`:
  second rational integral $J^{(1)}$ and third-order linear difference operator $L_n(y_n) = F_n$.
- `Papers.arxiv_2111_10905.IsDiscreteToda`, `Papers.arxiv_2111_10905.discreteTodaH`,
  `Papers.arxiv_2111_10905.momentSeq`, `Papers.arxiv_2111_10905.hankelU`,
  `Papers.arxiv_2111_10905.hankelF`, `Papers.arxiv_2111_10905.hankelJ`,
  `Papers.arxiv_2111_10905.hankelAlpha`, `Papers.arxiv_2111_10905.hankelBeta`:
  discrete Toda map and Hankel moment recursion parameters.

## Source correspondence

Formalizes definitions and algebraic identities of `main.tex`
(`arXiv:2111.10905`): dual units `eq (recip)`, Somos-4 `eq (s4)`, dual Somos-4 `eq (ds4)`,
even/odd separation `eq (s4even)`–`eq (s4odd)`, homogeneous shadow `eq (shad)`, QRT ratio `eq (dn)`
and recurrence `eq (qrt)`, conserved quantity `eq (J)` / `eq (Jx)`, discrete Toda `eq (dtoda)`,
second integral `eq (j1form)` (Lemma 3.6), third-order equation `eq (lin3)`–`eq (inhg)`,
and moment recursion `eq (srec)` with parameters `eq (hank)`.
-/

public section

namespace Papers.arxiv_2111_10905

/-! ### Dual Number Units and Reciprocal Formula -/

section DualUnits

variable {R : Type*} [Field R]

private lemma dualNumber_mul_inv_helper (x y : R) (hx : x ≠ 0) :
    (TrivSqZeroExt.inl x + TrivSqZeroExt.inr y : DualNumber R) *
      (TrivSqZeroExt.inl x⁻¹ * (1 - TrivSqZeroExt.inl (x⁻¹ * y) * DualNumber.eps)) = 1 := by
  ext
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one,
      DualNumber.fst_eps, mul_zero, sub_zero, mul_one]
    exact mul_inv_cancel₀ hx
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_one, DualNumber.fst_eps, mul_zero, sub_zero, mul_one,
      TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inl,
      DualNumber.snd_eps, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr]
    field_simp [hx]
    ring

/-- A dual number `X = x + y ε` over a field is a unit if and only if its even part `X.fst` is
nonzero. -/
@[simp, grind =] theorem isUnit_dualNumber_iff (X : DualNumber R) :
    IsUnit X ↔ X.fst ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have hmul : (u.val * u.inv).fst = 1 := by simp
    simp only [TrivSqZeroExt.fst_mul, h0, zero_mul] at hmul
    exact one_ne_zero hmul.symm
  · intro hx
    let invVal : DualNumber R :=
      TrivSqZeroExt.inl X.fst⁻¹ * (1 - TrivSqZeroExt.inl (X.fst⁻¹ * X.snd) * DualNumber.eps)
    have hmul : X * invVal = 1 := by
      have hX : X = TrivSqZeroExt.inl X.fst + TrivSqZeroExt.inr X.snd :=
        X.inl_fst_add_inr_snd_eq.symm
      conv_lhs => rw [hX]
      exact dualNumber_mul_inv_helper X.fst X.snd hx
    have hmul' : invVal * X = 1 := by rw [mul_comm]; exact hmul
    exact ⟨⟨X, invVal, hmul, hmul'⟩, rfl⟩

/-- Explicit inverse of a unit in `DualNumber R`: `(x + y ε)⁻¹ = x⁻¹ (1 - x⁻¹ y ε)`. -/
theorem dualNumber_inv_eq (u : (DualNumber R)ˣ) :
    ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R) =
      TrivSqZeroExt.inl u.1.fst⁻¹ *
        (1 - TrivSqZeroExt.inl (u.1.fst⁻¹ * u.1.snd) * DualNumber.eps) := by
  have hx : u.1.fst ≠ 0 := (isUnit_dualNumber_iff u.1).mp u.isUnit
  let invVal : DualNumber R :=
    TrivSqZeroExt.inl u.1.fst⁻¹ *
      (1 - TrivSqZeroExt.inl (u.1.fst⁻¹ * u.1.snd) * DualNumber.eps)
  have hmul : u.1 * invVal = 1 := by
    have hu : u.1 = TrivSqZeroExt.inl u.1.fst + TrivSqZeroExt.inr u.1.snd :=
      u.1.inl_fst_add_inr_snd_eq.symm
    conv_lhs => rw [hu]
    exact dualNumber_mul_inv_helper u.1.fst u.1.snd hx
  calc ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R)
      = ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R) * (u.1 * invVal) := by rw [hmul, mul_one]
    _ = ((u⁻¹ * u : (DualNumber R)ˣ) : DualNumber R) * invVal := by rw [Units.val_mul, mul_assoc]
    _ = invVal := by simp

/-- Even part of the inverse of a unit in `DualNumber R`. -/
@[simp, grind =] theorem dualNumber_inv_fst (u : (DualNumber R)ˣ) :
    ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst = u.1.fst⁻¹ := by
  rw [dualNumber_inv_eq]
  simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_one, DualNumber.fst_eps, mul_zero, sub_zero, mul_one]

/-- Odd part of the inverse of a unit in `DualNumber R`. -/
@[simp, grind =] theorem dualNumber_inv_snd (u : (DualNumber R)ˣ) :
    ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).snd = -(u.1.fst⁻¹ * u.1.snd * u.1.fst⁻¹) := by
  rw [dualNumber_inv_eq]
  simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, mul_zero, sub_zero,
    mul_one, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inl,
    DualNumber.snd_eps, add_zero]
  ring

end DualUnits

/-! ### Somos-4 and Dual Somos-4 Recurrences -/

section Somos4Defs

variable {R : Type*} [CommRing R]

/-- The Somos-4 recurrence `x_{n+4} x_n = α x_{n+3} x_{n+1} + β x_{n+2}^2` over a commutative
ring `R`. -/
def IsSomos4 (α β : R) (x : ℤ → R) : Prop :=
  ∀ n : ℤ, x (n + 4) * x n = α * x (n + 3) * x (n + 1) + β * x (n + 2) ^ 2

/-- Definitional unfolding of `IsSomos4`. -/
theorem isSomos4_def (α β : R) (x : ℤ → R) :
    IsSomos4 α β x ↔
      ∀ n : ℤ, x (n + 4) * x n = α * x (n + 3) * x (n + 1) + β * x (n + 2) ^ 2 :=
  Iff.rfl

/-- Odd component of the dual Somos-4 recurrence: the inhomogeneous linear fourth-order difference
equation for `y` with base sequence `x`. -/
def IsOddSomos4 (α₀ α₁ β₀ β₁ : R) (x y : ℤ → R) : Prop :=
  ∀ n : ℤ,
    x n * y (n + 4) - α₀ * x (n + 1) * y (n + 3) - 2 * β₀ * x (n + 2) * y (n + 2) -
        α₀ * x (n + 3) * y (n + 1) + x (n + 4) * y n =
      α₁ * x (n + 1) * x (n + 3) + β₁ * x (n + 2) ^ 2

/-- Definitional unfolding of `IsOddSomos4`. -/
theorem isOddSomos4_def (α₀ α₁ β₀ β₁ : R) (x y : ℤ → R) :
    IsOddSomos4 α₀ α₁ β₀ β₁ x y ↔
      ∀ n : ℤ,
        x n * y (n + 4) - α₀ * x (n + 1) * y (n + 3) - 2 * β₀ * x (n + 2) * y (n + 2) -
            α₀ * x (n + 3) * y (n + 1) + x (n + 4) * y n =
          α₁ * x (n + 1) * x (n + 3) + β₁ * x (n + 2) ^ 2 :=
  Iff.rfl

/-- Homogeneous shadow Somos-4 equation (case `α₁ = β₁ = 0`). -/
def IsHomogShadow (α₀ β₀ : R) (x y : ℤ → R) : Prop :=
  IsOddSomos4 α₀ 0 β₀ 0 x y

/-- Characterization of `IsHomogShadow`. -/
@[simp, grind =] theorem isHomogShadow_iff (α₀ β₀ : R) (x y : ℤ → R) :
    IsHomogShadow α₀ β₀ x y ↔
      ∀ n : ℤ,
        x n * y (n + 4) - α₀ * x (n + 1) * y (n + 3) - 2 * β₀ * x (n + 2) * y (n + 2) -
            α₀ * x (n + 3) * y (n + 1) + x (n + 4) * y n = 0 := by
  simp only [IsHomogShadow, isOddSomos4_def, zero_mul, add_zero]

/-- Separation of the Somos-4 recurrence over `DualNumber R` into even and odd equations. -/
@[simp, grind =] theorem isSomos4_dualNumber_iff (α β : DualNumber R) (X : ℤ → DualNumber R) :
    IsSomos4 α β X ↔
      IsSomos4 α.fst β.fst (fun n ↦ (X n).fst) ∧
        IsOddSomos4 α.fst α.snd β.fst β.snd (fun n ↦ (X n).fst) (fun n ↦ (X n).snd) := by
  simp only [isSomos4_def, isOddSomos4_def]
  constructor
  · intro h
    constructor
    · intro n
      have hn := congrArg TrivSqZeroExt.fst (h n)
      simpa only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, pow_two] using hn
    · intro n
      have hn := congrArg TrivSqZeroExt.snd (h n)
      simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_mul,
        pow_two] at hn
      linear_combination hn
  · rintro ⟨heven, hodd⟩ n
    ext
    · have he := heven n
      simpa only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, pow_two] using he
    · have ho := hodd n
      simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_mul,
        pow_two]
      linear_combination ho

/-- Two-parameter scaling symmetry `x_n ↦ A * B ^ n * x_n` preserves `IsSomos4`. -/
theorem IsSomos4.scale {α β : R} {x : ℤ → R} (hx : IsSomos4 α β x) (A : R) (B : Rˣ) :
    IsSomos4 α β (fun n ↦ A * (B ^ n : Rˣ) * x n) := by
  intro n
  have hB1 : (B ^ (n + 4) : Rˣ).val * (B ^ n : Rˣ).val =
      (B ^ (n + 3) : Rˣ).val * (B ^ (n + 1) : Rˣ).val := by
    rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2
    ring
  have hB2 : (B ^ (n + 4) : Rˣ).val * (B ^ n : Rˣ).val =
      (B ^ (n + 2) : Rˣ).val ^ 2 := by
    rw [← Units.val_mul, sq, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2
    ring
  calc (A * (B ^ (n + 4) : Rˣ).val * x (n + 4)) * (A * (B ^ n : Rˣ).val * x n)
      = A ^ 2 * ((B ^ (n + 4) : Rˣ).val * (B ^ n : Rˣ).val) * (x (n + 4) * x n) := by ring
    _ = A ^ 2 * ((B ^ (n + 4) : Rˣ).val * (B ^ n : Rˣ).val) *
          (α * x (n + 3) * x (n + 1) + β * x (n + 2) ^ 2) := by rw [hx n]
    _ = α * (A * (B ^ (n + 3) : Rˣ).val * x (n + 3)) *
          (A * (B ^ (n + 1) : Rˣ).val * x (n + 1)) +
        β * (A * (B ^ (n + 2) : Rˣ).val * x (n + 2)) ^ 2 := by
        rw [mul_add]
        congr 1
        · rw [hB1]; ring
        · rw [hB2]; ring

/-- Time-reversal symmetry `n ↦ k - n` preserves `IsSomos4`. -/
theorem IsSomos4.rev {α β : R} {x : ℤ → R} (hx : IsSomos4 α β x) (k : ℤ) :
    IsSomos4 α β (fun n ↦ x (k - n)) := by
  intro n
  have h := hx (k - n - 4)
  have h0 : k - n - 4 + 4 = k - n := by omega
  have h1 : k - n - 4 + 3 = k - (n + 1) := by omega
  have h2 : k - n - 4 + 2 = k - (n + 2) := by omega
  have h3 : k - n - 4 + 1 = k - (n + 3) := by omega
  have h4 : k - (n + 4) = k - n - 4 := by omega
  rw [h0, h1, h2, h3] at h
  dsimp only
  rw [h4, mul_comm (x (k - n - 4)), h]
  ring

end Somos4Defs

/-! ### QRT Ratio Map and First Integrals -/

section QRTDefs

variable {K : Type*} [Field K]

/-- Ratio sequence `d_n = x_{n+1} x_{n-1} / x_n^2` associated with a sequence `x`. -/
def ratioSeq (x : ℤ → K) (n : ℤ) : K :=
  x (n + 1) * x (n - 1) / x n ^ 2

/-- Definitional unfolding of `ratioSeq`. -/
theorem ratioSeq_def (x : ℤ → K) (n : ℤ) :
    ratioSeq x n = x (n + 1) * x (n - 1) / x n ^ 2 := (rfl)

/-- Symmetric QRT second-order recurrence `d_{n+1} d_{n-1} = (α d_n + β) / d_n^2`. -/
def IsQRT (α β : K) (d : ℤ → K) : Prop :=
  ∀ n : ℤ, d (n + 1) * d (n - 1) = (α * d n + β) / d n ^ 2

/-- Definitional unfolding of `IsQRT`. -/
theorem isQRT_def (α β : K) (d : ℤ → K) :
    IsQRT α β d ↔ ∀ n : ℤ, d (n + 1) * d (n - 1) = (α * d n + β) / d n ^ 2 := Iff.rfl

/-- Rational conserved quantity `J` of the symmetric QRT map as a function of two consecutive
iterates `d₀, d₁`. -/
def qrtInvariant (α β d₀ d₁ : K) : K :=
  d₁ * d₀ + α * (1 / d₁ + 1 / d₀) + β / (d₁ * d₀)

/-- Definitional unfolding of `qrtInvariant`. -/
theorem qrtInvariant_def (α β d₀ d₁ : K) :
    qrtInvariant α β d₀ d₁ = d₁ * d₀ + α * (1 / d₁ + 1 / d₀) + β / (d₁ * d₀) := (rfl)

/-- Rational conserved quantity `J` of the Somos-4 recurrence evaluated at index `n`. -/
def somos4Invariant (α β : K) (x : ℤ → K) (n : ℤ) : K :=
  (x n ^ 2 * x (n + 3) ^ 2 + α * (x (n + 1) ^ 3 * x (n + 3) + x n * x (n + 2) ^ 3) +
      β * x (n + 1) ^ 2 * x (n + 2) ^ 2) /
    (x n * x (n + 1) * x (n + 2) * x (n + 3))

/-- Definitional unfolding of `somos4Invariant`. -/
theorem somos4Invariant_def (α β : K) (x : ℤ → K) (n : ℤ) :
    somos4Invariant α β x n =
      (x n ^ 2 * x (n + 3) ^ 2 + α * (x (n + 1) ^ 3 * x (n + 3) + x n * x (n + 2) ^ 3) +
          β * x (n + 1) ^ 2 * x (n + 2) ^ 2) /
        (x n * x (n + 1) * x (n + 2) * x (n + 3)) := (rfl)

/-- If `x` satisfies Somos-4 and has nonvanishing terms, then `d = ratioSeq x` satisfies the QRT
recurrence `IsQRT α β d`. -/
theorem isQRT_ratioSeq {α β : K} {x : ℤ → K} (hx : IsSomos4 α β x) (hne : ∀ k : ℤ, x k ≠ 0) :
    IsQRT α β (ratioSeq x) := by
  intro n
  have h2 := hx (n - 2)
  simp only [show n - 2 + 4 = n + 2 by omega, show n - 2 + 3 = n + 1 by omega,
    show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega] at h2
  have hn0 : x n ≠ 0 := hne n
  have hn1 : x (n + 1) ≠ 0 := hne (n + 1)
  have hnm1 : x (n - 1) ≠ 0 := hne (n - 1)
  have hr : ratioSeq x n = x (n + 1) * x (n - 1) / x n ^ 2 := ratioSeq_def x n
  have hrp : ratioSeq x (n + 1) = x (n + 2) * x n / x (n + 1) ^ 2 := by
    rw [ratioSeq_def]
    simp only [show n + 1 + 1 = n + 2 by omega, add_sub_cancel_right]
  have hrm : ratioSeq x (n - 1) = x n * x (n - 2) / x (n - 1) ^ 2 := by
    rw [ratioSeq_def]
    simp only [sub_add_cancel, show n - 1 - 1 = n - 2 by omega]
  rw [hr, hrp, hrm]
  have hrd : x (n + 1) * x (n - 1) ≠ 0 := mul_ne_zero hn1 hnm1
  field_simp [hn0, hn1, hnm1, hrd]
  rw [h2]
  ring

/-- Identification of the Somos-4 invariant `J` with `qrtInvariant` at `(d_{n+1}, d_{n+2})` when
the sequence terms `x_k` are nonzero. -/
theorem somos4Invariant_eq_qrtInvariant (α β : K) {x : ℤ → K} (hne : ∀ k : ℤ, x k ≠ 0) (n : ℤ) :
    somos4Invariant α β x n = qrtInvariant α β (ratioSeq x (n + 1)) (ratioSeq x (n + 2)) := by
  have hx0 : x n ≠ 0 := hne n
  have hx1 : x (n + 1) ≠ 0 := hne (n + 1)
  have hx2 : x (n + 2) ≠ 0 := hne (n + 2)
  have hx3 : x (n + 3) ≠ 0 := hne (n + 3)
  simp only [somos4Invariant_def, qrtInvariant_def, ratioSeq_def,
    show n + 1 + 1 = n + 2 by omega, add_sub_cancel_right,
    show n + 2 + 1 = n + 3 by omega, show n + 2 - 1 = n + 1 by omega]
  set X0 := x n
  set X1 := x (n + 1)
  set X2 := x (n + 2)
  set X3 := x (n + 3)
  field_simp [hx0, hx1, hx2, hx3]
  ring

/-- Exact factorization of the forward difference `J_{n+1} - J_n` of `somos4Invariant`. -/
theorem somos4Invariant_succ_sub (α β : K) {x : ℤ → K} (n : ℤ)
    (h0 : x n ≠ 0) (h1 : x (n + 1) ≠ 0) (h2 : x (n + 2) ≠ 0)
    (h3 : x (n + 3) ≠ 0) (h4 : x (n + 4) ≠ 0) :
    somos4Invariant α β x (n + 1) - somos4Invariant α β x n =
      (x (n + 4) * x n - α * x (n + 3) * x (n + 1) - β * x (n + 2) ^ 2) *
        (x (n + 1) ^ 2 * x (n + 4) - x n * x (n + 3) ^ 2) /
          (x n * x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4)) := by
  simp only [somos4Invariant_def, show n + 1 + 3 = n + 4 by omega,
    show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega]
  set X0 := x n
  set X1 := x (n + 1)
  set X2 := x (n + 2)
  set X3 := x (n + 3)
  set X4 := x (n + 4)
  field_simp [h0, h1, h2, h3, h4]
  ring

/-- Conservation of `somos4Invariant` along any nonvanishing Somos-4 orbit. -/
theorem somos4Invariant_succ {α β : K} {x : ℤ → K} (hx : IsSomos4 α β x)
    (hne : ∀ k : ℤ, x k ≠ 0) (n : ℤ) :
    somos4Invariant α β x (n + 1) = somos4Invariant α β x n := by
  have hsub := somos4Invariant_succ_sub α β n (hne n) (hne (n + 1)) (hne (n + 2))
    (hne (n + 3)) (hne (n + 4))
  have hs : x (n + 4) * x n - α * x (n + 3) * x (n + 1) - β * x (n + 2) ^ 2 = 0 :=
    sub_eq_zero.mpr (by rw [hx n]; ring)
  rw [hs, zero_mul, zero_div] at hsub
  exact sub_eq_zero.mp hsub

end QRTDefs

/-! ### Third-Order Linear Difference Reduction and `J^(1)` -/

section Lin3Defs

variable {R : Type*} [CommRing R]

/-- Coefficient `C_n^(0)` in the third-order linear difference operator `L_n`. -/
def linCoeffC0 (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) : R :=
  α₀ * x (n + 1) ^ 3 * x (n + 3) + β₀ * x (n + 1) ^ 2 * x (n + 2) ^ 2 - x n ^ 2 * x (n + 3) ^ 2

/-- Coefficient `C_n^(1)` in the third-order linear difference operator `L_n`. -/
def linCoeffC1 (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) : R :=
  α₀ * x n * x (n + 2) ^ 3 - 2 * α₀ * x (n + 1) ^ 3 * x (n + 3) -
    β₀ * x (n + 1) ^ 2 * x (n + 2) ^ 2 + x n ^ 2 * x (n + 3) ^ 2

/-- Coefficient `C_n^(2)` in the third-order linear difference operator `L_n`. -/
def linCoeffC2 (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) : R :=
  -2 * α₀ * x n * x (n + 2) ^ 3 + α₀ * x (n + 1) ^ 3 * x (n + 3) -
    β₀ * x (n + 1) ^ 2 * x (n + 2) ^ 2 + x n ^ 2 * x (n + 3) ^ 2

/-- Coefficient `C_n^(3)` in the third-order linear difference operator `L_n`. -/
def linCoeffC3 (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) : R :=
  α₀ * x n * x (n + 2) ^ 3 + β₀ * x (n + 1) ^ 2 * x (n + 2) ^ 2 - x n ^ 2 * x (n + 3) ^ 2

/-- Source polynomial `D_n` in `J^(1)` and the inhomogeneity `F_n`. -/
def linInhomD (α₁ β₁ : R) (x : ℤ → R) (n : ℤ) : R :=
  α₁ * x n * x (n + 2) ^ 3 + α₁ * x (n + 1) ^ 3 * x (n + 3) + β₁ * x (n + 1) ^ 2 * x (n + 2) ^ 2

/-- Definitional unfolding of `linCoeffC0`. -/
theorem linCoeffC0_def (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    linCoeffC0 α₀ β₀ x n =
      α₀ * x (n + 1) ^ 3 * x (n + 3) + β₀ * x (n + 1) ^ 2 * x (n + 2) ^ 2 -
        x n ^ 2 * x (n + 3) ^ 2 := (rfl)

/-- Definitional unfolding of `linCoeffC1`. -/
theorem linCoeffC1_def (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    linCoeffC1 α₀ β₀ x n =
      α₀ * x n * x (n + 2) ^ 3 - 2 * α₀ * x (n + 1) ^ 3 * x (n + 3) -
        β₀ * x (n + 1) ^ 2 * x (n + 2) ^ 2 + x n ^ 2 * x (n + 3) ^ 2 := (rfl)

/-- Definitional unfolding of `linCoeffC2`. -/
theorem linCoeffC2_def (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    linCoeffC2 α₀ β₀ x n =
      -2 * α₀ * x n * x (n + 2) ^ 3 + α₀ * x (n + 1) ^ 3 * x (n + 3) -
        β₀ * x (n + 1) ^ 2 * x (n + 2) ^ 2 + x n ^ 2 * x (n + 3) ^ 2 := (rfl)

/-- Definitional unfolding of `linCoeffC3`. -/
theorem linCoeffC3_def (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    linCoeffC3 α₀ β₀ x n =
      α₀ * x n * x (n + 2) ^ 3 + β₀ * x (n + 1) ^ 2 * x (n + 2) ^ 2 -
        x n ^ 2 * x (n + 3) ^ 2 := (rfl)

/-- Definitional unfolding of `linInhomD`. -/
theorem linInhomD_def (α₁ β₁ : R) (x : ℤ → R) (n : ℤ) :
    linInhomD α₁ β₁ x n =
      α₁ * x n * x (n + 2) ^ 3 + α₁ * x (n + 1) ^ 3 * x (n + 3) +
        β₁ * x (n + 1) ^ 2 * x (n + 2) ^ 2 := (rfl)

end Lin3Defs

section Lin3Field

variable {K : Type*} [Field K]

/-- Third-order linear difference operator `L_n(y_n) = ∑_{j=0}^3 C_n^(j) x_{n+j}^{-1} y_{n+j}`. -/
def diffOpL (α₀ β₀ : K) (x y : ℤ → K) (n : ℤ) : K :=
  linCoeffC0 α₀ β₀ x n * (x n)⁻¹ * y n +
    linCoeffC1 α₀ β₀ x n * (x (n + 1))⁻¹ * y (n + 1) +
    linCoeffC2 α₀ β₀ x n * (x (n + 2))⁻¹ * y (n + 2) +
    linCoeffC3 α₀ β₀ x n * (x (n + 3))⁻¹ * y (n + 3)

/-- Inhomogeneity `F_n = D_n - J^(1) x_n x_{n+1} x_{n+2} x_{n+3}`. -/
def diffOpF (α₁ β₁ J₁ : K) (x : ℤ → K) (n : ℤ) : K :=
  linInhomD α₁ β₁ x n - J₁ * x n * x (n + 1) * x (n + 2) * x (n + 3)

/-- Second rational first integral `J^(1)` of the even/odd Somos-4 system. -/
def j1Invariant (α₀ α₁ β₀ β₁ : K) (x y : ℤ → K) (n : ℤ) : K :=
  (linInhomD α₁ β₁ x n - diffOpL α₀ β₀ x y n) / (x n * x (n + 1) * x (n + 2) * x (n + 3))

/-- Third-order linear difference equation `L_n(y_n) = F_n`. -/
def IsLin3 (α₀ α₁ β₀ β₁ J₁ : K) (x y : ℤ → K) : Prop :=
  ∀ n : ℤ, diffOpL α₀ β₀ x y n = diffOpF α₁ β₁ J₁ x n

/-- Definitional unfolding of `diffOpL`. -/
theorem diffOpL_def (α₀ β₀ : K) (x y : ℤ → K) (n : ℤ) :
    diffOpL α₀ β₀ x y n =
      linCoeffC0 α₀ β₀ x n * (x n)⁻¹ * y n +
        linCoeffC1 α₀ β₀ x n * (x (n + 1))⁻¹ * y (n + 1) +
        linCoeffC2 α₀ β₀ x n * (x (n + 2))⁻¹ * y (n + 2) +
        linCoeffC3 α₀ β₀ x n * (x (n + 3))⁻¹ * y (n + 3) := (rfl)

/-- Definitional unfolding of `diffOpF`. -/
theorem diffOpF_def (α₁ β₁ J₁ : K) (x : ℤ → K) (n : ℤ) :
    diffOpF α₁ β₁ J₁ x n =
      linInhomD α₁ β₁ x n - J₁ * x n * x (n + 1) * x (n + 2) * x (n + 3) := (rfl)

/-- Definitional unfolding of `j1Invariant`. -/
theorem j1Invariant_def (α₀ α₁ β₀ β₁ : K) (x y : ℤ → K) (n : ℤ) :
    j1Invariant α₀ α₁ β₀ β₁ x y n =
      (linInhomD α₁ β₁ x n - diffOpL α₀ β₀ x y n) /
        (x n * x (n + 1) * x (n + 2) * x (n + 3)) := (rfl)

/-- Characterization of `IsLin3`. -/
@[simp, grind =] theorem isLin3_iff (α₀ α₁ β₀ β₁ J₁ : K) (x y : ℤ → K) :
    IsLin3 α₀ α₁ β₀ β₁ J₁ x y ↔ ∀ n : ℤ, diffOpL α₀ β₀ x y n = diffOpF α₁ β₁ J₁ x n :=
  Iff.rfl

/-- `L_n(y_n) = F_n` at index `n` is equivalent to `j1Invariant ... n = J₁` when `x_n .. x_{n+3}`
are nonzero. -/
theorem diffOpL_eq_diffOpF_iff_j1Invariant (α₀ α₁ β₀ β₁ J₁ : K) {x y : ℤ → K} (n : ℤ)
    (h0 : x n ≠ 0) (h1 : x (n + 1) ≠ 0) (h2 : x (n + 2) ≠ 0) (h3 : x (n + 3) ≠ 0) :
    diffOpL α₀ β₀ x y n = diffOpF α₁ β₁ J₁ x n ↔
      j1Invariant α₀ α₁ β₀ β₁ x y n = J₁ := by
  have hprod : x n * x (n + 1) * x (n + 2) * x (n + 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3
  rw [diffOpF_def, j1Invariant_def, div_eq_iff hprod]
  constructor <;> intro h <;> linear_combination -h

private lemma j1_cleared_identity {R : Type*} [CommRing R]
    (a₀ a₁ b₀ b₁ x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : R) :
    let Jnum := fun X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : R ↦
      (a₁ * X₀ * X₂ ^ 3 + a₁ * X₁ ^ 3 * X₃ + b₁ * X₁ ^ 2 * X₂ ^ 2) * (X₀ * X₁ * X₂ * X₃) -
        ((a₀ * X₁ ^ 3 * X₃ + b₀ * X₁ ^ 2 * X₂ ^ 2 - X₀ ^ 2 * X₃ ^ 2) * (X₁ * X₂ * X₃) * Y₀ +
         (a₀ * X₀ * X₂ ^ 3 - 2 * a₀ * X₁ ^ 3 * X₃ - b₀ * X₁ ^ 2 * X₂ ^ 2 + X₀ ^ 2 * X₃ ^ 2) *
           (X₀ * X₂ * X₃) * Y₁ +
         (-2 * a₀ * X₀ * X₂ ^ 3 + a₀ * X₁ ^ 3 * X₃ - b₀ * X₁ ^ 2 * X₂ ^ 2 + X₀ ^ 2 * X₃ ^ 2) *
           (X₀ * X₁ * X₃) * Y₂ +
         (a₀ * X₀ * X₂ ^ 3 + b₀ * X₁ ^ 2 * X₂ ^ 2 - X₀ ^ 2 * X₃ ^ 2) * (X₀ * X₁ * X₂) * Y₃)
    let oddRes :=
      x₀ * y₄ - a₀ * x₁ * y₃ - 2 * b₀ * x₂ * y₂ - a₀ * x₃ * y₁ + x₄ * y₀ -
        (a₁ * x₁ * x₃ + b₁ * x₂ ^ 2)
    x₀ ^ 2 * Jnum x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ - x₄ ^ 2 * Jnum x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ -
        (x₀ * x₁ * x₂ * x₃ * x₄) * (x₁ ^ 2 * x₄ - x₀ * x₃ ^ 2) * oddRes =
      (-x₁ ^ 3 * x₂ * x₃ * x₄ ^ 2 * y₀ + x₀ * x₁ ^ 2 * x₂ * x₃ * x₄ ^ 2 * y₁ -
        x₀ * x₁ ^ 3 * x₃ * x₄ ^ 2 * y₂ - x₀ * x₁ ^ 3 * x₂ * x₄ ^ 2 * y₃ +
        x₀ ^ 2 * x₂ * x₃ ^ 3 * x₄ * y₁ + x₀ ^ 2 * x₁ * x₃ ^ 3 * x₄ * y₂ -
        x₀ ^ 2 * x₁ * x₂ * x₃ ^ 2 * x₄ * y₃ + x₀ ^ 2 * x₁ * x₂ * x₃ ^ 3 * y₄) *
        (x₄ * x₀ - a₀ * x₃ * x₁ - b₀ * x₂ ^ 2) := by
  dsimp only
  ring

/-- Exact algebraic relation between `j1Invariant (n + 1) - j1Invariant n` and the odd Somos-4
residual when `x` solves the even Somos-4 recurrence. -/
theorem j1Invariant_succ_sub (α₀ α₁ β₀ β₁ : K) {x y : ℤ → K} (hx : IsSomos4 α₀ β₀ x)
    (n : ℤ) (h0 : x n ≠ 0) (h1 : x (n + 1) ≠ 0) (h2 : x (n + 2) ≠ 0)
    (h3 : x (n + 3) ≠ 0) (h4 : x (n + 4) ≠ 0) :
    j1Invariant α₀ α₁ β₀ β₁ x y (n + 1) - j1Invariant α₀ α₁ β₀ β₁ x y n =
      (x (n + 1) ^ 2 * x (n + 4) - x n * x (n + 3) ^ 2) *
        (x n * y (n + 4) - α₀ * x (n + 1) * y (n + 3) - 2 * β₀ * x (n + 2) * y (n + 2) -
          α₀ * x (n + 3) * y (n + 1) + x (n + 4) * y n -
          (α₁ * x (n + 1) * x (n + 3) + β₁ * x (n + 2) ^ 2)) /
        (x n * x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4)) := by
  set X0 := x n
  set X1 := x (n + 1)
  set X2 := x (n + 2)
  set X3 := x (n + 3)
  set X4 := x (n + 4)
  set Y0 := y n
  set Y1 := y (n + 1)
  set Y2 := y (n + 2)
  set Y3 := y (n + 3)
  set Y4 := y (n + 4)
  set P := X0 * X1 * X2 * X3 * X4
  have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4
  apply mul_left_cancel₀ (pow_ne_zero 2 hP)
  have hev : X4 * X0 - α₀ * X3 * X1 - β₀ * X2 ^ 2 = 0 :=
    sub_eq_zero.mpr (by rw [hx n]; ring)
  have hid := j1_cleared_identity α₀ α₁ β₀ β₁ X0 X1 X2 X3 X4 Y0 Y1 Y2 Y3 Y4
  rw [hev, mul_zero] at hid
  simp only [j1Invariant_def, diffOpL_def, linCoeffC0_def, linCoeffC1_def, linCoeffC2_def,
    linCoeffC3_def, linInhomD_def, show n + 1 + 3 = n + 4 by omega,
    show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega]
  change P ^ 2 *
      ((α₁ * X1 * X3 ^ 3 + α₁ * X2 ^ 3 * X4 + β₁ * X2 ^ 2 * X3 ^ 2 -
        ((α₀ * X2 ^ 3 * X4 + β₀ * X2 ^ 2 * X3 ^ 2 - X1 ^ 2 * X4 ^ 2) * X1⁻¹ * Y1 +
         (α₀ * X1 * X3 ^ 3 - 2 * α₀ * X2 ^ 3 * X4 - β₀ * X2 ^ 2 * X3 ^ 2 +
           X1 ^ 2 * X4 ^ 2) * X2⁻¹ * Y2 +
         (-2 * α₀ * X1 * X3 ^ 3 + α₀ * X2 ^ 3 * X4 - β₀ * X2 ^ 2 * X3 ^ 2 +
           X1 ^ 2 * X4 ^ 2) * X3⁻¹ * Y3 +
         (α₀ * X1 * X3 ^ 3 + β₀ * X2 ^ 2 * X3 ^ 2 - X1 ^ 2 * X4 ^ 2) * X4⁻¹ * Y4)) /
          (X1 * X2 * X3 * X4) -
       (α₁ * X0 * X2 ^ 3 + α₁ * X1 ^ 3 * X3 + β₁ * X1 ^ 2 * X2 ^ 2 -
        ((α₀ * X1 ^ 3 * X3 + β₀ * X1 ^ 2 * X2 ^ 2 - X0 ^ 2 * X3 ^ 2) * X0⁻¹ * Y0 +
         (α₀ * X0 * X2 ^ 3 - 2 * α₀ * X1 ^ 3 * X3 - β₀ * X1 ^ 2 * X2 ^ 2 +
           X0 ^ 2 * X3 ^ 2) * X1⁻¹ * Y1 +
         (-2 * α₀ * X0 * X2 ^ 3 + α₀ * X1 ^ 3 * X3 - β₀ * X1 ^ 2 * X2 ^ 2 +
           X0 ^ 2 * X3 ^ 2) * X2⁻¹ * Y2 +
         (α₀ * X0 * X2 ^ 3 + β₀ * X1 ^ 2 * X2 ^ 2 - X0 ^ 2 * X3 ^ 2) * X3⁻¹ * Y3)) /
          (X0 * X1 * X2 * X3)) =
    P ^ 2 * ((X1 ^ 2 * X4 - X0 * X3 ^ 2) *
      (X0 * Y4 - α₀ * X1 * Y3 - 2 * β₀ * X2 * Y2 - α₀ * X3 * Y1 + X4 * Y0 -
        (α₁ * X1 * X3 + β₁ * X2 ^ 2)) / P)
  apply sub_eq_zero.mp
  dsimp only [P]
  field_simp [h0, h1, h2, h3, h4]
  dsimp only at hid
  linear_combination hid

/-- Conservation of `j1Invariant` along a nonvanishing solution of the even/odd Somos-4 system. -/
theorem j1Invariant_succ {α₀ α₁ β₀ β₁ : K} {x y : ℤ → K} (hx : IsSomos4 α₀ β₀ x)
    (hy : IsOddSomos4 α₀ α₁ β₀ β₁ x y) (hne : ∀ k : ℤ, x k ≠ 0) (n : ℤ) :
    j1Invariant α₀ α₁ β₀ β₁ x y (n + 1) = j1Invariant α₀ α₁ β₀ β₁ x y n := by
  have hsub := j1Invariant_succ_sub α₀ α₁ β₀ β₁ (y := y) hx n
    (hne n) (hne (n + 1)) (hne (n + 2)) (hne (n + 3)) (hne (n + 4))
  have hres :
      x n * y (n + 4) - α₀ * x (n + 1) * y (n + 3) - 2 * β₀ * x (n + 2) * y (n + 2) -
          α₀ * x (n + 3) * y (n + 1) + x (n + 4) * y n -
        (α₁ * x (n + 1) * x (n + 3) + β₁ * x (n + 2) ^ 2) = 0 :=
    sub_eq_zero.mpr (hy n)
  rw [hres, mul_zero, zero_div] at hsub
  exact sub_eq_zero.mp hsub

/-- Any solution of the even/odd Somos-4 system with nonvanishing `x` solves the third-order
linear difference equation `IsLin3` with parameter `J₁ = j1Invariant ... x y 0`. -/
theorem IsOddSomos4.to_isLin3 {α₀ α₁ β₀ β₁ : K} {x y : ℤ → K} (hx : IsSomos4 α₀ β₀ x)
    (hy : IsOddSomos4 α₀ α₁ β₀ β₁ x y) (hne : ∀ k : ℤ, x k ≠ 0) :
    IsLin3 α₀ α₁ β₀ β₁ (j1Invariant α₀ α₁ β₀ β₁ x y 0) x y := by
  have hconst : ∀ n : ℤ, j1Invariant α₀ α₁ β₀ β₁ x y n = j1Invariant α₀ α₁ β₀ β₁ x y 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k hk => rw [j1Invariant_succ hx hy hne k, hk]
    | pred k hk =>
        have hstep := j1Invariant_succ hx hy hne (-(k : ℤ) - 1)
        simp only [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hstep
        rw [← hstep, hk]
  intro n
  exact (diffOpL_eq_diffOpF_iff_j1Invariant α₀ α₁ β₀ β₁ (j1Invariant α₀ α₁ β₀ β₁ x y 0) n
    (hne n) (hne (n + 1)) (hne (n + 2)) (hne (n + 3))).mpr (hconst n)

/-- Conversely, a solution of the third-order linear difference equation `IsLin3` satisfies the
odd Somos-4 equation `IsOddSomos4` whenever the nondegeneracy factor
`x_{n+1}^2 x_{n+4} - x_n x_{n+3}^2` is nonzero for all `n`. -/
theorem isOddSomos4_of_isLin3 {α₀ α₁ β₀ β₁ J₁ : K} {x y : ℤ → K} (hx : IsSomos4 α₀ β₀ x)
    (hne : ∀ k : ℤ, x k ≠ 0)
    (hnd : ∀ n : ℤ, x (n + 1) ^ 2 * x (n + 4) - x n * x (n + 3) ^ 2 ≠ 0)
    (hlin : IsLin3 α₀ α₁ β₀ β₁ J₁ x y) :
    IsOddSomos4 α₀ α₁ β₀ β₁ x y := by
  intro n
  have hJ0 : j1Invariant α₀ α₁ β₀ β₁ x y n = J₁ :=
    (diffOpL_eq_diffOpF_iff_j1Invariant α₀ α₁ β₀ β₁ J₁ n
      (hne _) (hne _) (hne _) (hne _)).mp (hlin n)
  have hJ1 : j1Invariant α₀ α₁ β₀ β₁ x y (n + 1) = J₁ :=
    (diffOpL_eq_diffOpF_iff_j1Invariant α₀ α₁ β₀ β₁ J₁ (n + 1)
      (hne _) (hne _) (hne _) (hne _)).mp (hlin (n + 1))
  have hsub := j1Invariant_succ_sub α₀ α₁ β₀ β₁ (y := y) hx n
    (hne n) (hne (n + 1)) (hne (n + 2)) (hne (n + 3)) (hne (n + 4))
  rw [hJ0, hJ1, sub_self] at hsub
  have hden : x n * x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne n) (hne (n + 1))) (hne (n + 2)))
      (hne (n + 3))) (hne (n + 4))
  have hnum := congrArg (· * (x n * x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4))) hsub.symm
  rw [zero_mul, div_mul_cancel₀ _ hden] at hnum
  rcases mul_eq_zero.mp hnum with hbad | hres
  · exact absurd hbad (hnd n)
  · exact sub_eq_zero.mp hres

/-- Equivalence between `IsOddSomos4` and existence of `J₁` such that `IsLin3` holds, under
nonvanishing `x_n` and `x_{n+1}^2 x_{n+4} - x_n x_{n+3}^2 ≠ 0`. -/
theorem isOddSomos4_iff_isLin3 {α₀ α₁ β₀ β₁ : K} {x y : ℤ → K} (hx : IsSomos4 α₀ β₀ x)
    (hne : ∀ k : ℤ, x k ≠ 0)
    (hnd : ∀ n : ℤ, x (n + 1) ^ 2 * x (n + 4) - x n * x (n + 3) ^ 2 ≠ 0) :
    IsOddSomos4 α₀ α₁ β₀ β₁ x y ↔ ∃ J₁ : K, IsLin3 α₀ α₁ β₀ β₁ J₁ x y :=
  ⟨fun hy ↦ ⟨j1Invariant α₀ α₁ β₀ β₁ x y 0, hy.to_isLin3 hx hne⟩,
   fun ⟨_, hlin⟩ ↦ isOddSomos4_of_isLin3 hx hne hnd hlin⟩

end Lin3Field

/-! ### Discrete Toda Map and Hankel Moment Recursion -/

section TodaHankelDefs

/-- Discrete Toda symplectic map `(v_{n-1}, d_n) ↦ (v_n, d_{n+1})`. -/
def IsDiscreteToda {K : Type*} [Field K] (u f : K) (v d : ℤ → K) : Prop :=
  ∀ n : ℤ, v n = -v (n - 1) + u / d n ∧ d (n + 1) = -d n - v n ^ 2 - f

/-- Definitional unfolding of `IsDiscreteToda`. -/
@[simp, grind =] theorem isDiscreteToda_iff {K : Type*} [Field K] (u f : K) (v d : ℤ → K) :
    IsDiscreteToda u f v d ↔
      ∀ n : ℤ, v n = -v (n - 1) + u / d n ∧ d (n + 1) = -d n - v n ^ 2 - f := Iff.rfl

/-- Conserved Hamiltonian `H = d_n (v_{n-1}^2 + d_n + f) - u v_{n-1}` of the discrete Toda map. -/
def discreteTodaH {R : Type*} [CommRing R] (u f vprev dcurr : R) : R :=
  dcurr * (vprev ^ 2 + dcurr + f) - u * vprev

/-- Definitional unfolding of `discreteTodaH`. -/
theorem discreteTodaH_def {R : Type*} [CommRing R] (u f vprev dcurr : R) :
    discreteTodaH u f vprev dcurr = dcurr * (vprev ^ 2 + dcurr + f) - u * vprev := (rfl)

/-- Moment sequence `(s_j)_{j ≥ 0}` defined by the quadratic recursion `eq (srec)`. -/
def momentSeq {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R) : ℕ → R
  | 0 => s₀
  | 1 => s₁
  | j + 2 =>
      αHat * momentSeq αHat βHat γHat s₀ s₁ j +
        βHat * ∑ i : Fin (j + 1),
          momentSeq αHat βHat γHat s₀ s₁ i.val * momentSeq αHat βHat γHat s₀ s₁ (j - i.val) +
        γHat * ∑ i : Fin j,
          momentSeq αHat βHat γHat s₀ s₁ i.val * momentSeq αHat βHat γHat s₀ s₁ (j - 1 - i.val)

/-- Zeroth moment `s₀`. -/
@[simp, grind =] theorem momentSeq_zero {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R) :
    momentSeq αHat βHat γHat s₀ s₁ 0 = s₀ := by
  rw [momentSeq]

/-- First moment `s₁`. -/
@[simp, grind =] theorem momentSeq_one {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R) :
    momentSeq αHat βHat γHat s₀ s₁ 1 = s₁ := by
  rw [momentSeq]

/-- Recurrence relation for `momentSeq` at index `j + 2`. -/
theorem momentSeq_succ_succ {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R) (j : ℕ) :
    momentSeq αHat βHat γHat s₀ s₁ (j + 2) =
      αHat * momentSeq αHat βHat γHat s₀ s₁ j +
        βHat * ∑ i : Fin (j + 1),
          momentSeq αHat βHat γHat s₀ s₁ i.val * momentSeq αHat βHat γHat s₀ s₁ (j - i.val) +
        γHat * ∑ i : Fin j,
          momentSeq αHat βHat γHat s₀ s₁ i.val *
            momentSeq αHat βHat γHat s₀ s₁ (j - 1 - i.val) := by
  rw [momentSeq]

/-- Parameter `U = -s₀ γ̂ - s₁ β̂` in the Hankel Somos-4 theorem. -/
def hankelU {R : Type*} [CommRing R] (βHat γHat s₀ s₁ : R) : R :=
  -(s₀ * γHat) - s₁ * βHat

/-- Definitional unfolding of `hankelU`. -/
theorem hankelU_def {R : Type*} [CommRing R] (βHat γHat s₀ s₁ : R) :
    hankelU βHat γHat s₀ s₁ = -(s₀ * γHat) - s₁ * βHat := (rfl)

/-- Parameter `F = -α̂ - 2 s₀ β̂` in the Hankel Somos-4 theorem. -/
def hankelF {R : Type*} [CommRing R] (αHat βHat s₀ : R) : R :=
  -αHat - 2 * s₀ * βHat

/-- Definitional unfolding of `hankelF`. -/
theorem hankelF_def {R : Type*} [CommRing R] (αHat βHat s₀ : R) :
    hankelF αHat βHat s₀ = -αHat - 2 * s₀ * βHat := (rfl)

/-- Conserved quantity `J = 2 (s₀ α̂ β̂ + s₀^2 β̂^2 + s₁ γ̂)` in the Hankel Somos-4 theorem. -/
def hankelJ {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R) : R :=
  2 * (s₀ * αHat * βHat + s₀ ^ 2 * βHat ^ 2 + s₁ * γHat)

/-- Definitional unfolding of `hankelJ`. -/
theorem hankelJ_def {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R) :
    hankelJ αHat βHat γHat s₀ s₁ =
      2 * (s₀ * αHat * βHat + s₀ ^ 2 * βHat ^ 2 + s₁ * γHat) := (rfl)

/-- Parameter `α = U^2` in the Hankel Somos-4 theorem. -/
def hankelAlpha {R : Type*} [CommRing R] (βHat γHat s₀ s₁ : R) : R :=
  hankelU βHat γHat s₀ s₁ ^ 2

/-- Definitional unfolding of `hankelAlpha`. -/
theorem hankelAlpha_def {R : Type*} [CommRing R] (βHat γHat s₀ s₁ : R) :
    hankelAlpha βHat γHat s₀ s₁ = hankelU βHat γHat s₀ s₁ ^ 2 := (rfl)

/-- Parameter `β = α F + (s₀ α̂ β̂ + s₀^2 β̂^2 + s₁ γ̂)^2` (= `α F + J^2 / 4`) in the Hankel
Somos-4 theorem, written without division by 4 so it holds over every commutative ring. -/
def hankelBeta {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R) : R :=
  hankelAlpha βHat γHat s₀ s₁ * hankelF αHat βHat s₀ +
    (s₀ * αHat * βHat + s₀ ^ 2 * βHat ^ 2 + s₁ * γHat) ^ 2

/-- Definitional unfolding of `hankelBeta`. -/
theorem hankelBeta_def {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R) :
    hankelBeta αHat βHat γHat s₀ s₁ =
      hankelAlpha βHat γHat s₀ s₁ * hankelF αHat βHat s₀ +
        (s₀ * αHat * βHat + s₀ ^ 2 * βHat ^ 2 + s₁ * γHat) ^ 2 := (rfl)

/-- Equivalence of `hankelBeta` with `α F + J^2 / 4` when `2 ≠ 0` in a field. -/
theorem hankelBeta_eq_div_four {K : Type*} [Field K] [NeZero (2 : K)]
    (αHat βHat γHat s₀ s₁ : K) :
    hankelBeta αHat βHat γHat s₀ s₁ =
      hankelAlpha βHat γHat s₀ s₁ * hankelF αHat βHat s₀ +
        hankelJ αHat βHat γHat s₀ s₁ ^ 2 / 4 := by
  rw [hankelBeta, hankelJ]
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  field_simp [h2, h4]
  ring

end TodaHankelDefs

end Papers.arxiv_2111_10905
