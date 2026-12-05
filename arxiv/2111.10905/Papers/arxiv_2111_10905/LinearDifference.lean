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

public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2111_10905.AnalyticFormulae
public import Papers.arxiv_2111_10905.Defs

import PaperLib.Analysis.SpecialFunctions.WeierstrassHalfPeriod
import PaperLib.Analysis.SpecialFunctions.WeierstrassSigmaDependence
import PaperLib.Analysis.SpecialFunctions.WeierstrassZetaAddition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

/-!
# Third-Order Linear Difference Equation, Third Shadow, and Casoratian

Formalizes the operator factorization (`main.tex:701-710`), first three shadow solutions
`y^(i) = x_n`, `y^(ii) = n x_n`, and `y^(iii) = x_n ζ(z₀ + n z)` (`Lemma \label{lin}`,
`Remark` at `517-518`), and the `3 × 3` Casoratian determinant of `(y^(i), y^(ii), y^(iii))`
from Section 3 of `main.tex` (`arXiv:2111.10905`).

## Main declarations

- `diffOpL_eq_factorized`, `diffOpL_self`, `isHomogShadow_self`, `diffOpL_id_mul`,
  `isHomogShadow_id_mul`
- `shadowIII`, `shadowIII_def`, `shadowIII_apply`, `isHomogShadow_shadowIII`,
  `diffOpL_shadowIII`, `j1Invariant_shadowIII`
- `casoratianMatrix`, `casoratianMatrix_def`, `casoratianMatrix_apply`, `casoratianDet`,
  `casoratianDet_def`, `casoratianDet_shadowThree_eq`

## Source correspondence

`Lemma \label{lin}` (`main.tex:498-515`), `Remark` (`517-518`), factorization of `L_n` (`701-710`),
and the Casoratian matrix in `eq (vop)` (`744-763`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_10905

noncomputable section

open Complex
open scoped PeriodPair

/-! ### Operator Factorization and First Two Shadow Solutions -/

section OperatorFactorization

variable {K : Type*} [Field K]

/-- **Factorization of the third-order linear difference operator `L_n`** (`main.tex:701-710`):
setting `y_k = x_k * Y_k` expresses `L_n(y_n)` as `x_n x_{n+1} x_{n+2} x_{n+3}` times
`((β₀ / (d_{n+1} d_{n+2}) - d_{n+1} d_{n+2}) (S + 1) + (α₀ / d_{n+2}) S + α₀ / d_{n+1}) (S - 1)^2`
acting on `Y_n`. -/
theorem diffOpL_eq_factorized (α₀ β₀ : K) {x y Y : ℤ → K} (hx : ∀ k : ℤ, x k ≠ 0)
    (hy : ∀ k : ℤ, y k = x k * Y k) (n : ℤ) :
    diffOpL α₀ β₀ x y n =
      x n * x (n + 1) * x (n + 2) * x (n + 3) *
        ((β₀ / (ratioSeq x (n + 1) * ratioSeq x (n + 2)) -
            ratioSeq x (n + 1) * ratioSeq x (n + 2)) *
            ((Y (n + 3) - 2 * Y (n + 2) + Y (n + 1)) +
              (Y (n + 2) - 2 * Y (n + 1) + Y n)) +
          α₀ / ratioSeq x (n + 2) * (Y (n + 3) - 2 * Y (n + 2) + Y (n + 1)) +
          α₀ / ratioSeq x (n + 1) * (Y (n + 2) - 2 * Y (n + 1) + Y n)) := by
  have hx0 := hx n
  have hx1 := hx (n + 1)
  have hx2 := hx (n + 2)
  have hx3 := hx (n + 3)
  rw [diffOpL_def, linCoeffC0_def, linCoeffC1_def, linCoeffC2_def, linCoeffC3_def,
    hy n, hy (n + 1), hy (n + 2), hy (n + 3)]
  simp only [ratioSeq_def, show n + 1 + 1 = n + 2 by omega, add_sub_cancel_right,
    show n + 2 + 1 = n + 3 by omega, show n + 2 - 1 = n + 1 by omega]
  field_simp [hx0, hx1, hx2, hx3]
  ring

/-- First shadow solution `y^(i) = x` lies in the kernel of `diffOpL`. -/
theorem diffOpL_self (α₀ β₀ : K) {x : ℤ → K} (hx : ∀ k : ℤ, x k ≠ 0) (n : ℤ) :
    diffOpL α₀ β₀ x x n = 0 := by
  rw [diffOpL_eq_factorized α₀ β₀ hx (Y := fun _ ↦ 1) (fun _ ↦ (mul_one _).symm) n]
  ring

/-- First shadow solution `y^(i) = x` solves the homogeneous shadow equation (`Remark`,
`main.tex:517-518`). -/
theorem isHomogShadow_self {R : Type*} [CommRing R] {α₀ β₀ : R} {x : ℤ → R}
    (hx : IsSomos4 α₀ β₀ x) : IsHomogShadow α₀ β₀ x x := by
  rw [isHomogShadow_iff]
  rw [isSomos4_def] at hx
  intro n
  have hn := hx n
  linear_combination 2 * hn

/-- Second shadow solution `y^(ii)_n = n x_n` lies in the kernel of `diffOpL`. -/
theorem diffOpL_id_mul (α₀ β₀ : K) {x : ℤ → K} (hx : ∀ k : ℤ, x k ≠ 0) (n : ℤ) :
    diffOpL α₀ β₀ x (fun k ↦ (k : K) * x k) n = 0 := by
  rw [diffOpL_eq_factorized α₀ β₀ hx (Y := fun k ↦ (k : K)) (fun k ↦ by ring) n]
  push_cast
  ring

/-- Second shadow solution `y^(ii)_n = n x_n` solves the homogeneous shadow equation. -/
theorem isHomogShadow_id_mul {R : Type*} [CommRing R] {α₀ β₀ : R} {x : ℤ → R}
    (hx : IsSomos4 α₀ β₀ x) : IsHomogShadow α₀ β₀ x (fun k ↦ (k : R) * x k) := by
  rw [isHomogShadow_iff]
  rw [isSomos4_def] at hx
  intro n
  have hn := hx n
  push_cast
  linear_combination (2 * (n : R) + 4) * hn

end OperatorFactorization

/-! ### Third Analytic Shadow Solution `y^(iii)` -/

section ThirdShadow

/-- Third analytic shadow solution `y_n^(iii) = x_n ζ_L(z₀ + n z)`. -/
def shadowIII (L : PeriodPair) (A B z₀ z : ℂ) (n : ℤ) : ℂ :=
  sigmaSeq L A B z₀ z n * L.weierstrassZeta (z₀ + (n : ℂ) * z)

/-- Function-level unfolding of `shadowIII`. -/
theorem shadowIII_def (L : PeriodPair) (A B z₀ z : ℂ) :
    shadowIII L A B z₀ z = fun n : ℤ ↦
      sigmaSeq L A B z₀ z n * L.weierstrassZeta (z₀ + (n : ℂ) * z) := (rfl)

/-- Pointwise evaluation of `shadowIII`. -/
@[simp, grind =] theorem shadowIII_apply (L : PeriodPair) (A B z₀ z : ℂ) (n : ℤ) :
    shadowIII L A B z₀ z n =
      sigmaSeq L A B z₀ z n * L.weierstrassZeta (z₀ + (n : ℂ) * z) := (rfl)

private lemma notMem_of_two_mul_notMem (L : PeriodPair) {z : ℂ} (h2z : 2 * z ∉ L.lattice) :
    z ∉ L.lattice :=
  fun hz ↦ h2z (by simpa [two_mul] using L.lattice.add_mem hz hz)

private lemma sigmaSeq_ne_zero (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (hz : z ∉ L.lattice) (hne : ∀ k : ℤ, z₀ + (k : ℂ) * z ∉ L.lattice)
    (k : ℤ) : sigmaSeq L A B z₀ z k ≠ 0 := by
  simp only [sigmaSeq_apply]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hA (zpow_ne_zero _ hB))
    (mt (L.weierstrassSigma_eq_zero_iff _).mp (hne k)))
    (pow_ne_zero _ (mt (L.weierstrassSigma_eq_zero_iff z).mp hz))

private lemma dualNumber_inl_pow_inv {a : ℂ} (ha : a ≠ 0) (k : ℕ) :
    ((TrivSqZeroExt.inl a : DualNumber ℂ) ^ k)⁻¹ = TrivSqZeroExt.inl (a ^ k)⁻¹ := by
  have hpow : (TrivSqZeroExt.inl a : DualNumber ℂ) ^ k = TrivSqZeroExt.inl (a ^ k) := by
    induction k with
    | zero => ext <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext <;> simp [pow_succ]
  rw [hpow]
  let u : (DualNumber ℂ)ˣ :=
    ((isUnit_dualNumber_iff (TrivSqZeroExt.inl (a ^ k) : DualNumber ℂ)).mpr
      (by simp [ha])).unit
  have hu : (u : DualNumber ℂ) = TrivSqZeroExt.inl (a ^ k) := rfl
  have hinv : ((u⁻¹ : (DualNumber ℂ)ˣ) : DualNumber ℂ) = (u : DualNumber ℂ)⁻¹ := by
    have hmul : ((u⁻¹ : (DualNumber ℂ)ˣ) : DualNumber ℂ) * (u : DualNumber ℂ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [← one_mul (u : DualNumber ℂ)⁻¹, ← hmul, mul_assoc,
      TrivSqZeroExt.mul_inv_cancel (by simp [hu, ha]), mul_one]
  rw [← hu, ← hinv]
  ext
  · simp [dualNumber_inv_fst, hu]
  · simp [dualNumber_inv_snd, hu]

private lemma dualWeierstrassSigma_zero_snd (L : PeriodPair) (w : ℂ) :
    dualWeierstrassSigma (TrivSqZeroExt.inl L.g₂) (TrivSqZeroExt.inl L.g₃)
      (TrivSqZeroExt.inl w) = TrivSqZeroExt.inl (L.weierstrassSigma w) := by
  ext
  · rw [dualWeierstrassSigma_fst]
    simp [Complex.weierstrassSigmaInv_eq_periodPair]
  · rw [dualWeierstrassSigma_snd _ _ _ (by simp [L.g₂_cube_sub_27_mul_g₃_sq_ne_zero])]
    simp

/-- The third shadow solution `shadowIII` satisfies the homogeneous shadow Somos-4 equation
`IsHomogShadow` (derived from `dual_sigma_formula_isDualSomos4` and
`dual_sigma_formula_even_odd`). -/
theorem isHomogShadow_shadowIII (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice) (hne : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    IsHomogShadow α₀ β₀ (sigmaSeq L A B z₀ z) (shadowIII L A B z₀ z) := by
  intro α₀ β₀
  have hz := notMem_of_two_mul_notMem L h2z
  have hΔ : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := L.g₂_cube_sub_27_mul_g₃_sq_ne_zero
  have hσz : L.weierstrassSigma z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have hσZ : Complex.weierstrassSigmaInv L.g₂ L.g₃ z ≠ 0 := by
    rw [Complex.weierstrassSigmaInv_eq_periodPair]; exact hσz
  let Ad : (DualNumber ℂ)ˣ :=
    ((isUnit_dualNumber_iff (TrivSqZeroExt.inl A : DualNumber ℂ)).mpr (by simp [hA])).unit
  let Bd : (DualNumber ℂ)ˣ :=
    ((isUnit_dualNumber_iff (TrivSqZeroExt.inl B : DualNumber ℂ)).mpr (by simp [hB])).unit
  let G₂ : DualNumber ℂ := TrivSqZeroExt.inl L.g₂
  let G₃ : DualNumber ℂ := TrivSqZeroExt.inl L.g₃
  let Z₀ : DualNumber ℂ := TrivSqZeroExt.inl z₀ + TrivSqZeroExt.inr 1
  let Z : DualNumber ℂ := TrivSqZeroExt.inl z
  have hds := dual_sigma_formula_isDualSomos4 Ad Bd G₂ G₃ Z₀ Z hΔ hσZ
  dsimp only at hds
  have h2Z : 2 * Z = TrivSqZeroExt.inl (2 * z) := by ext <;> simp [Z, two_mul]
  have h3Z : 3 * Z = TrivSqZeroExt.inl (3 * z) := by
    rw [show (3 : DualNumber ℂ) * Z = Z + Z + Z by ring]
    ext <;> simp [Z]; ring
  have hα_eq : dualWeierstrassSigma G₂ G₃ (2 * Z) ^ 2 *
      (dualWeierstrassSigma G₂ G₃ Z ^ 8)⁻¹ = TrivSqZeroExt.inl α₀ := by
    rw [h2Z, dualWeierstrassSigma_zero_snd, dualWeierstrassSigma_zero_snd,
      dualNumber_inl_pow_inv hσz 8]
    ext <;> simp [α₀, div_eq_mul_inv, sq]
  have hβ_eq : -(dualWeierstrassSigma G₂ G₃ (3 * Z) *
      (dualWeierstrassSigma G₂ G₃ Z ^ 9)⁻¹) = TrivSqZeroExt.inl β₀ := by
    rw [h3Z, dualWeierstrassSigma_zero_snd, dualWeierstrassSigma_zero_snd,
      dualNumber_inl_pow_inv hσz 9]
    ext <;> simp [β₀, div_eq_mul_inv]
  rw [hα_eq, hβ_eq, isSomos4_dualNumber_iff] at hds
  have heo (n : ℤ) : (dualSigmaSeq Ad Bd G₂ G₃ Z₀ Z n).fst = sigmaSeq L A B z₀ z n ∧
      (dualSigmaSeq Ad Bd G₂ G₃ Z₀ Z n).snd = shadowIII L A B z₀ z n := by
    have hlat : (PeriodPair.ofInvariants L.g₂ L.g₃ hΔ).lattice = L.lattice :=
      PeriodPair.ofInvariants_lattice_eq hΔ rfl rfl
    have hev := dual_sigma_formula_even_odd Ad Bd G₂ G₃ Z₀ Z n hΔ
      (by simpa [G₂, G₃, Z, hlat] using hz) (by simpa [G₂, G₃, Z₀, Z, hlat] using hne n)
    have hσ_eq : (PeriodPair.ofInvariants L.g₂ L.g₃ hΔ).weierstrassSigma = L.weierstrassSigma :=
      PeriodPair.weierstrassSigma_eq_of_lattice_eq hlat
    have hζ_eq : (PeriodPair.ofInvariants L.g₂ L.g₃ hΔ).weierstrassZeta = L.weierstrassZeta :=
      PeriodPair.weierstrassZeta_eq_of_lattice_eq hlat
    have hA1 : Ad.1.fst = A := rfl
    have hA2 : Ad.1.snd = 0 := rfl
    have hB1 : Bd.1.fst = B := rfl
    have hB2 : Bd.1.snd = 0 := rfl
    have hG2s : G₂.snd = 0 := rfl
    have hG3s : G₃.snd = 0 := rfl
    have hZ01 : Z₀.fst = z₀ := by simp [Z₀]
    have hZ02 : Z₀.snd = 1 := by simp [Z₀]
    have hZ1 : Z.fst = z := rfl
    have hZ2 : Z.snd = 0 := rfl
    refine ⟨?_, ?_⟩
    · have h1 := hev.1
      change (dualSigmaSeq Ad Bd G₂ G₃ Z₀ Z n).fst =
        sigmaSeq (PeriodPair.ofInvariants L.g₂ L.g₃ hΔ) Ad.1.fst Bd.1.fst Z₀.fst Z.fst n at h1
      rw [sigmaSeq_apply, hσ_eq, hA1, hB1, hZ01, hZ1, ← sigmaSeq_apply] at h1
      exact h1
    · have h2 := hev.2
      dsimp only at h2
      change (dualSigmaSeq Ad Bd G₂ G₃ Z₀ Z n).snd =
        sigmaSeq (PeriodPair.ofInvariants L.g₂ L.g₃ hΔ) Ad.1.fst Bd.1.fst Z₀.fst Z.fst n *
          (Ad.1.snd / Ad.1.fst + (Bd.1.snd / Bd.1.fst) * (n : ℂ) +
            Z₀.snd * (PeriodPair.ofInvariants L.g₂ L.g₃ hΔ).weierstrassZeta
              (Z₀.fst + (n : ℂ) * Z.fst) +
            (Z.snd * _ + G₂.snd * _ + G₃.snd * _)) at h2
      rw [sigmaSeq_apply, hσ_eq, hζ_eq, hA1, hA2, hB1, hB2, hG2s, hG3s, hZ01, hZ02, hZ1, hZ2,
        ← sigmaSeq_apply] at h2
      simp only [zero_div, zero_mul, zero_add, add_zero, one_mul] at h2
      exact h2.trans (shadowIII_apply L A B z₀ z n).symm
  have hodd := hds.2
  rw [show (fun n ↦ (dualSigmaSeq Ad Bd G₂ G₃ Z₀ Z n).fst) = sigmaSeq L A B z₀ z from
      funext fun n ↦ (heo n).1,
    show (fun n ↦ (dualSigmaSeq Ad Bd G₂ G₃ Z₀ Z n).snd) = shadowIII L A B z₀ z from
      funext fun n ↦ (heo n).2] at hodd
  simpa only [isOddSomos4_def, isHomogShadow_iff, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    zero_mul, add_zero, zero_add] using hodd

private lemma ratioSeq_sigmaSeq_at (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (hz : z ∉ L.lattice) {n : ℤ} (hzn : z₀ + (n : ℂ) * z ∉ L.lattice) :
    ratioSeq (sigmaSeq L A B z₀ z) n = ℘[L] z - ℘[L] (z₀ + (n : ℂ) * z) := by
  rw [ratioSeq_def, sigmaSeq_apply, sigmaSeq_apply, sigmaSeq_apply,
    show z₀ + ((n + 1 : ℤ) : ℂ) * z = (z₀ + (n : ℂ) * z) + z by push_cast; ring,
    show z₀ + ((n - 1 : ℤ) : ℂ) * z = (z₀ + (n : ℂ) * z) - z by push_cast; ring,
    show ℘[L] z - ℘[L] (z₀ + (n : ℂ) * z) = -(℘[L] (z₀ + (n : ℂ) * z) - ℘[L] z) by ring,
    L.weierstrassP_sub_eq_weierstrassSigma hzn hz]
  set σ := L.weierstrassSigma
  have hσz : σ z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have hσn : σ (z₀ + (n : ℂ) * z) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hzn
  simp only [show ∀ k : ℤ, σ z ^ (k.natAbs ^ 2) = σ z ^ (k ^ 2) from
    fun k ↦ by rw [← zpow_natCast, Nat.cast_pow, Int.natAbs_sq]]
  have hBmul : B ^ (n + 1) * B ^ (n - 1) = (B ^ n) ^ 2 := by
    rw [sq, ← zpow_add₀ hB, ← zpow_add₀ hB]; congr 1; ring
  have hsmul : σ z ^ ((n + 1) ^ 2) * σ z ^ ((n - 1) ^ 2) = (σ z ^ (n ^ 2)) ^ 2 * σ z ^ 2 := by
    rw [sq (σ z ^ (n ^ 2)), ← zpow_natCast (σ z) 2, ← zpow_add₀ hσz, ← zpow_add₀ hσz,
      ← zpow_add₀ hσz]; congr 1; ring
  set sp := σ (z₀ + (n : ℂ) * z + z); set sm := σ (z₀ + (n : ℂ) * z - z)
  set sn := σ (z₀ + (n : ℂ) * z)
  rw [show (A * B ^ (n + 1) * sp / σ z ^ ((n + 1) ^ 2)) *
        (A * B ^ (n - 1) * sm / σ z ^ ((n - 1) ^ 2)) / (A * B ^ n * sn / σ z ^ (n ^ 2)) ^ 2 =
      (A ^ 2 * (B ^ (n + 1) * B ^ (n - 1)) * (sp * sm) * (σ z ^ (n ^ 2)) ^ 2) /
      ((A ^ 2 * (B ^ n) ^ 2 * sn ^ 2) * (σ z ^ ((n + 1) ^ 2) * σ z ^ ((n - 1) ^ 2))) by
      simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_pow, mul_pow]; ring, hBmul, hsmul]
  field_simp [hA, zpow_ne_zero _ hB, hσz, hσn, zpow_ne_zero _ hσz]

private lemma weierstrassZeta_add_eq_qrt_rel (L : PeriodPair) {z w : ℂ} (hz : z ∉ L.lattice)
    (hw : w ∉ L.lattice) (h℘ : ℘[L] w ≠ ℘[L] z) :
    let d₁ := ℘[L] z - ℘[L] w
    let d₂ := ℘[L] z - ℘[L] (w + z)
    let v := L.weierstrassZeta (w + z) - L.weierstrassZeta w - L.weierstrassZeta z
    2 * ℘'[L] z * v + 2 * d₁ * d₂ = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  intro d₁ d₂ v
  have hd₁ : d₁ ≠ 0 := fun h0 ↦ h℘ (sub_eq_zero.mp h0).symm
  have hv : v = -(℘'[L] w - ℘'[L] z) / (2 * d₁) := by
    have h := L.weierstrassZeta_add hw hz h℘
    rw [show ℘[L] w - ℘[L] z = -d₁ by dsimp only [d₁]; ring] at h
    dsimp only [v]; rw [h]; field_simp [hd₁]
  have hadd : 4 * (℘[L] z - d₁ + (℘[L] z - d₂) + ℘[L] z) * d₁ ^ 2 =
      (℘'[L] w - ℘'[L] z) ^ 2 := by
    have h := L.weierstrassP_add hw hz h℘
    rw [show ℘[L] w - ℘[L] z = -d₁ by dsimp only [d₁]; ring,
      show ℘[L] w = ℘[L] z - d₁ by dsimp only [d₁]; ring,
      show ℘[L] (w + z) = ℘[L] z - d₂ by dsimp only [d₂]; ring] at h
    field_simp [hd₁] at h
    linear_combination h
  have hpw := L.derivWeierstrassP_sq w hw
  have hpz := L.derivWeierstrassP_sq z hz
  rw [show ℘[L] w = ℘[L] z - d₁ by dsimp only [d₁]; ring] at hpw
  rw [hv]
  field_simp [hd₁]
  linear_combination -hadd - hpw + hpz

/-- The third shadow solution `shadowIII` lies in the kernel of `diffOpL`. -/
theorem diffOpL_shadowIII (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice) (hne : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice)
    (n : ℤ) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    diffOpL α₀ β₀ (sigmaSeq L A B z₀ z) (shadowIII L A B z₀ z) n = 0 := by
  intro α₀ β₀
  have hz := notMem_of_two_mul_notMem L h2z
  have hx := sigmaSeq_ne_zero L hA hB z₀ z hz hne
  let x := sigmaSeq L A B z₀ z
  let Y : ℤ → ℂ := fun k ↦ L.weierstrassZeta (z₀ + (k : ℂ) * z)
  rw [diffOpL_eq_factorized α₀ β₀ hx (Y := Y) (fun k ↦ shadowIII_apply L A B z₀ z k) n]
  set d₁ := ratioSeq x (n + 1); set d₂ := ratioSeq x (n + 2)
  have hd₁_ne : d₁ ≠ 0 := by
    dsimp only [d₁]; rw [ratioSeq_def]
    exact div_ne_zero (mul_ne_zero (hx _) (hx _)) (pow_ne_zero 2 (hx _))
  have hd₂_ne : d₂ ≠ 0 := by
    dsimp only [d₂]; rw [ratioSeq_def]
    exact div_ne_zero (mul_ne_zero (hx _) (hx _)) (pow_ne_zero 2 (hx _))
  set w := z₀ + ((n + 1 : ℤ) : ℂ) * z
  set w' := z₀ + ((n + 2 : ℤ) : ℂ) * z
  have hw : w ∉ L.lattice := hne (n + 1)
  have hw' : w' ∉ L.lattice := hne (n + 2)
  have hw'eq : w' = w + z := by dsimp only [w, w']; push_cast; ring
  have hd₁_eq : d₁ = ℘[L] z - ℘[L] w := ratioSeq_sigmaSeq_at L hA hB z₀ z hz hw
  have hd₂_eq : d₂ = ℘[L] z - ℘[L] w' := ratioSeq_sigmaSeq_at L hA hB z₀ z hz hw'
  have h℘w : ℘[L] w ≠ ℘[L] z := fun h ↦ hd₁_ne (by rw [hd₁_eq, h, sub_self])
  have h℘w' : ℘[L] w' ≠ ℘[L] z := fun h ↦ hd₂_ne (by rw [hd₂_eq, h, sub_self])
  set v := L.weierstrassZeta w' - L.weierstrassZeta w - L.weierstrassZeta z
  have hY0 : Y n = L.weierstrassZeta (w - z) := by
    dsimp only [Y, w]; congr 1; push_cast; ring
  have hY1 : Y (n + 1) = L.weierstrassZeta w := rfl
  have hY2 : Y (n + 2) = L.weierstrassZeta (w + z) := by rw [← hw'eq]
  have hY3 : Y (n + 3) = L.weierstrassZeta (w' + z) := by
    dsimp only [Y, w']; congr 1; push_cast; ring
  have hY1' : Y (n + 1) = L.weierstrassZeta (w' - z) := by rw [hw'eq, add_sub_cancel_right]
  have hY2' : Y (n + 2) = L.weierstrassZeta w' := rfl
  have hv_add : v = -(℘'[L] w - ℘'[L] z) / (2 * d₁) := by
    have h := L.weierstrassZeta_add hw hz h℘w
    rw [← hw'eq, show ℘[L] w - ℘[L] z = -d₁ by rw [hd₁_eq]; ring] at h
    dsimp only [v]; rw [h]; field_simp [hd₁_ne]
  have hΔ2_0 : Y (n + 2) - 2 * Y (n + 1) + Y n = 2 * v - ℘'[L] z / d₁ := by
    rw [hY2, hY1, hY0, L.weierstrassZeta_add_sub_two_mul hw hz h℘w,
      show ℘[L] w - ℘[L] z = -d₁ by rw [hd₁_eq]; ring, hv_add]
    field_simp [hd₁_ne]; ring
  have hΔ2_1 : Y (n + 3) - 2 * Y (n + 2) + Y (n + 1) = ℘'[L] z / d₂ - 2 * v := by
    have hsub := L.weierstrassZeta_add_sub_sub_two_mul hw' hz h℘w'
    rw [show ℘[L] z - ℘[L] w' = d₂ by exact hd₂_eq.symm] at hsub
    rw [hY3, hY2', hY1']
    dsimp only [v]
    rw [show w' - z = w by rw [hw'eq, add_sub_cancel_right]] at hsub ⊢
    linear_combination hsub
  have hJ_val : 2 * ℘'[L] z * v + 2 * d₁ * d₂ = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
    have h := weierstrassZeta_add_eq_qrt_rel L hz hw h℘w
    dsimp only at h
    simpa [d₁, d₂, v, hd₁_eq, hd₂_eq, hw'eq] using h
  have hJ_qrt : qrtInvariant α₀ β₀ d₁ d₂ = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
    have hs := somos4Invariant_sigmaSeq L A B hA hB z₀ z h2z hne n
    have hsq := somos4Invariant_eq_qrtInvariant α₀ β₀ hx n
    have ⟨_, _, hJ⟩ := somos4_ab_eq_weierstrassP L z h2z
    exact hsq.symm.trans (hs.trans hJ)
  have ⟨hα_eq, _, _⟩ := somos4_ab_eq_weierstrassP L z h2z
  have hJ_rel : 2 * ℘'[L] z * v + 2 * d₁ * d₂ = qrtInvariant α₀ β₀ d₁ d₂ :=
    hJ_val.trans hJ_qrt.symm
  rw [qrtInvariant_def] at hJ_rel
  rw [hΔ2_0, hΔ2_1]
  have hinner :
      (β₀ / (d₁ * d₂) - d₁ * d₂) * ((℘'[L] z / d₂ - 2 * v) + (2 * v - ℘'[L] z / d₁)) +
        α₀ / d₂ * (℘'[L] z / d₂ - 2 * v) + α₀ / d₁ * (2 * v - ℘'[L] z / d₁) = 0 := by
    field_simp [hd₁_ne, hd₂_ne]
    field_simp [hd₁_ne, hd₂_ne] at hJ_rel
    have hα' : α₀ = ℘'[L] z ^ 2 := hα_eq
    rw [hα'] at hJ_rel ⊢
    linear_combination -℘'[L] z * (d₁ - d₂) * hJ_rel
  rw [hinner, mul_zero]

/-- The second rational invariant `J^(1)` vanishes on `shadowIII` (`α₁ = β₁ = 0`). -/
theorem j1Invariant_shadowIII (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice) (hne : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice)
    (n : ℤ) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    j1Invariant α₀ 0 β₀ 0 (sigmaSeq L A B z₀ z) (shadowIII L A B z₀ z) n = 0 := by
  intro α₀ β₀
  rw [j1Invariant_def, linInhomD_def, diffOpL_shadowIII L hA hB z₀ z h2z hne n]
  simp

end ThirdShadow

/-! ### Casoratian Matrix and Determinant of First Three Shadow Solutions -/

section Casoratian

/-- `3 × 3` Casoratian matrix at step `n` with entries `(yBasis j (n + 1 + i))_{i, j : Fin 3}`
(`eq (vop)`). -/
def casoratianMatrix {K : Type*} (yBasis : Fin 3 → ℤ → K) (n : ℤ) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦ yBasis j (n + 1 + (i.val : ℤ))

/-- Function-level unfolding of `casoratianMatrix`. -/
theorem casoratianMatrix_def {K : Type*} (yBasis : Fin 3 → ℤ → K) (n : ℤ) :
    casoratianMatrix yBasis n =
      Matrix.of fun i j : Fin 3 ↦ yBasis j (n + 1 + (i.val : ℤ)) :=
  (rfl)

/-- Entrywise evaluation of `casoratianMatrix`. -/
@[simp, grind =] theorem casoratianMatrix_apply {K : Type*} (yBasis : Fin 3 → ℤ → K) (n : ℤ)
    (i j : Fin 3) : casoratianMatrix yBasis n i j = yBasis j (n + 1 + (i.val : ℤ)) := (rfl)

/-- `3 × 3` Casoratian determinant `W_n` of a basis `yBasis : Fin 3 → ℤ → K` at step `n`. -/
def casoratianDet {K : Type*} [CommRing K] (yBasis : Fin 3 → ℤ → K) (n : ℤ) : K :=
  (casoratianMatrix yBasis n).det

/-- Definitional unfolding of `casoratianDet`. -/
theorem casoratianDet_def {K : Type*} [CommRing K] (yBasis : Fin 3 → ℤ → K) (n : ℤ) :
    casoratianDet yBasis n = (casoratianMatrix yBasis n).det := (rfl)

/-- Explicit formula for the `3 × 3` Casoratian determinant of `(y^(i), y^(ii), y^(iii))`. -/
theorem casoratianDet_shadowThree_eq (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice) (hne : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice)
    (n : ℤ) :
    let x := sigmaSeq L A B z₀ z
    let yBasis : Fin 3 → ℤ → ℂ := ![x, fun k ↦ (k : ℂ) * x k, shadowIII L A B z₀ z]
    let w := z₀ + ((n + 2 : ℤ) : ℂ) * z
    Matrix.det (Matrix.of fun i j : Fin 3 ↦ yBasis j (n + 1 + (i.val : ℤ))) =
      x (n + 1) * x (n + 2) * x (n + 3) * (℘'[L] w / (℘[L] w - ℘[L] z)) := by
  intro x yBasis w
  have hz := notMem_of_two_mul_notMem L h2z
  have hx := sigmaSeq_ne_zero L hA hB z₀ z hz hne
  have h℘ : ℘[L] w ≠ ℘[L] z := by
    intro h0
    have hd := ratioSeq_sigmaSeq_at L hA hB z₀ z hz (hne (n + 2))
    rw [h0, sub_self, ratioSeq_def] at hd
    exact div_ne_zero (mul_ne_zero (hx _) (hx _)) (pow_ne_zero 2 (hx _)) hd
  have hζ := L.weierstrassZeta_add_sub_two_mul (hne (n + 2)) hz h℘
  have hw1 : w + z = z₀ + ((n + 3 : ℤ) : ℂ) * z := by dsimp only [w]; push_cast; ring
  have hw2 : w - z = z₀ + ((n + 1 : ℤ) : ℂ) * z := by dsimp only [w]; push_cast; ring
  rw [hw1, hw2] at hζ
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  rw [show yBasis 0 = x from rfl, show yBasis 1 = (fun k : ℤ ↦ (k : ℂ) * x k) from rfl,
    show yBasis 2 = shadowIII L A B z₀ z from rfl]
  rw [show ((0 : Fin 3).val : ℤ) = 0 from rfl, show ((1 : Fin 3).val : ℤ) = 1 from rfl,
    show ((2 : Fin 3).val : ℤ) = 2 from rfl]
  simp only [shadowIII_apply, add_zero]
  rw [show (n + 1 + 1 : ℤ) = n + 2 by omega, show (n + 1 + 2 : ℤ) = n + 3 by omega, ← hζ]
  push_cast; ring

end Casoratian

end

end Papers.arxiv_2111_10905
