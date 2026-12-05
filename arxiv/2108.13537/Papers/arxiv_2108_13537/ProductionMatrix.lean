module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "On the partial sums of Riordan
   arrays", arXiv:2108.13537, https://arxiv.org/abs/2108.13537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13537.Defs
public import Papers.arxiv_2108_13537.RowPartialSum
public import PaperLib.Combinatorics.Riordan.Sequence

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Production Matrices and the Four-Fold Hessenberg Product (§5)

Formalizes Section 5 of `arXiv:2108.13537v1` (`main.tex:653-721`):
production matrices `P_M = M⁻¹ · \overline{M}` and `P_{M⁻¹} = M · \overline{M⁻¹}`, the Riordan
characterization via shifted columns (`main.tex:657`), the four-fold Hessenberg product
`M · (Σ · M · Σᵀ)⁻¹`, and the disproof and sharp repair of Proposition (`main.tex:709-712`). All
results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`main.tex:653-721`, `arXiv:2108.13537v1`)

- `main.tex:653-657`: `prodMatrix`, `prodMatrixInv`, `toMatrix_ltMul_prodMatrix`,
  `eq_prodMatrix_of_ltMul_eq_shiftRow`, `riordan_iff_exists_prodMatrix`,
  `mk_prodMatrix_col_succ`, `inv_f_mul_mk_prodMatrix_col_one`, `mk_prodMatrixInv_col_succ`,
  `shift_f_mul_mk_prodMatrixInv_col_zero`, `erratum_prodMatrixInv_col0_prose_disproof`.
- `main.tex:658-670`: `barryExArray_prodMatrixInv_col_one`, `_col_zero`, `_six_by_six_witness`.
- `main.tex:671-708`: `hessMul`, `sigmaInvTranspose_hessMul_inv`, `riordan_ltMul_rowPartialSumH`,
  `fourFoldProd_eq_sub`, `sigmaInv_sub_hessMul_prodMatrixInv_apply`,
  `fourFoldProd_submatrix_entries`.
- `main.tex:709-721` (Erratum #2): `prodArrayD`, `parityArray`,
  `erratum2_prodMatrix_prop_disproof`, `erratum2_not_forall_prodMatrix_prop`,
  `prodMatrix_repaired`.

## Formalization Notes (`main.tex:657, 706, 709-712`)

- `main.tex:657`: prose states `(1 - 1/g)/f` for column `0` of `P_{M⁻¹}` rather than
  `(1 - g)/f` (when `g₀ = 1`); refuted in `erratum_prodMatrixInv_col0_prose_disproof`.
- `main.tex:706`: the `(5, 5)` entry of the `6 × 6` truncation of `Σ⁻¹ - P_{M⁻¹}·Σ⁻¹` is
  `1 - r`, whereas the infinite Hessenberg product has `2 - r` (`fourFoldProd_submatrix_entries`).
- `main.tex:709-712`: Proposition omits the `-1` sign (`parityArray R = (1, -x)` on the right) in
  identifying `M · (Σ · M · Σᵀ)⁻¹` as `P_{Q⁻¹}` for `Q = (g/((1-x)(1-f)), f/((1-x)(1-f)))`;
  refuted in `erratum2_prodMatrix_prop_disproof` and sharply repaired in `prodMatrix_repaired`.
-/

public section

namespace Papers.arxiv_2108_13537

open Combinatorics PowerSeries
open scoped PowerSeries

/-! ### 1. Shared Power-Series Helpers and Production Matrices $P_M$ and $P_{M^{-1}}$ -/

section Helpers

private lemma eq_of_X_mul_eq {R : Type*} [Semiring R] {φ ψ : R⟦X⟧}
    (h : PowerSeries.X * φ = PowerSeries.X * ψ) : φ = ψ := by
  have hs := congrArg shift h; rwa [shift_X_mul, shift_X_mul] at hs

private lemma invOfUnit_eq {R : Type*} [CommRing R] {f g : R⟦X⟧} (u : Rˣ)
    (hc : PowerSeries.constantCoeff f = (u : R)) (hfg : f * g = 1) : invOfUnit f u = g :=
  (isUnit_iff_constantCoeff.mpr (by rw [hc]; exact Units.isUnit u)).mul_left_cancel
    (by rw [mul_invOfUnit _ u hc, hfg])

private lemma subst_neg {R : Type*} [CommRing R] {a f : R⟦X⟧} (ha : HasSubst a) :
    (-f).subst a = -(f.subst a) := by rw [← coe_substAlgHom ha, map_neg, coe_substAlgHom]

private lemma coeff_zero_mul_shift {R : Type*} [Semiring R] (f g : R⟦X⟧) :
    PowerSeries.coeff 0 (PowerSeries.shift f * g) =
      PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, coeff_shift]

end Helpers

section ProductionMatrices

variable {R : Type*} [CommRing R]

private lemma f_subst_inv_f (D : RiordanArray R) : D.f.subst (D⁻¹).f = PowerSeries.X := by
  rw [← RiordanArray.mul_f (D⁻¹) D, inv_mul_cancel, RiordanArray.one_f]

private lemma constantCoeff_inv_g_mul (D : RiordanArray R) :
    PowerSeries.constantCoeff (D⁻¹).g * PowerSeries.constantCoeff D.g = 1 := by
  have h := congrArg constantCoeff D.inv_g_mul_subst_inv; rw [map_mul, map_one] at h
  have hs : constantCoeff (D.g.subst (D⁻¹).f) = constantCoeff D.g := by
    simpa [constantCoeff_eq] using
      constantCoeff_subst_of_constantCoeff_zero (D⁻¹).constantCoeff_f D.g
  rwa [hs] at h

private lemma constantCoeff_inv_g_eq_unit_inv (D : RiordanArray R) :
    PowerSeries.constantCoeff (D⁻¹).g = ((D.isUnit_constantCoeff_g.unit⁻¹ : Rˣ) : R) :=
  D.isUnit_constantCoeff_g.mul_right_cancel
    (by rw [constantCoeff_inv_g_mul]; exact (Units.inv_mul D.isUnit_constantCoeff_g.unit).symm)

/-- The production matrix `P_D = D⁻¹ · \overline{D}` of a proper Riordan array `D`. -/
noncomputable def prodMatrix (D : RiordanArray R) : Matrix ℕ ℕ R :=
  (D⁻¹).toMatrix.ltMul (Combinatorics.shiftRowMatrix D.toMatrix)

/-- Unfolding formula for `prodMatrix`. -/
theorem prodMatrix_def (D : RiordanArray R) :
    prodMatrix D = (D⁻¹).toMatrix.ltMul (Combinatorics.shiftRowMatrix D.toMatrix) := by rfl

/-- Entry evaluation for `prodMatrix`. -/
@[simp, grind =] theorem prodMatrix_apply (D : RiordanArray R) (i k : ℕ) :
    prodMatrix D i k = ∑ j ∈ Finset.range (i + 1), (D⁻¹).entry i j * D.entry (j + 1) k := by
  simp [prodMatrix_def, Matrix.ltMul_apply]

/-- The production matrix `P_{D⁻¹} = D · \overline{D⁻¹}` of the inverse Riordan array `D⁻¹`. -/
noncomputable def prodMatrixInv (D : RiordanArray R) : Matrix ℕ ℕ R :=
  D.toMatrix.ltMul (Combinatorics.shiftRowMatrix (D⁻¹).toMatrix)

/-- Unfolding formula for `prodMatrixInv`. -/
theorem prodMatrixInv_def (D : RiordanArray R) :
    prodMatrixInv D = D.toMatrix.ltMul (Combinatorics.shiftRowMatrix (D⁻¹).toMatrix) := by rfl

/-- Entry evaluation for `prodMatrixInv`. -/
@[simp, grind =] theorem prodMatrixInv_apply (D : RiordanArray R) (i k : ℕ) :
    prodMatrixInv D i k = ∑ j ∈ Finset.range (i + 1), D.entry i j * (D⁻¹).entry (j + 1) k := by
  simp [prodMatrixInv_def, Matrix.ltMul_apply]

/-- `prodMatrixInv D` equals `prodMatrix (D⁻¹)`. -/
theorem prodMatrixInv_eq_prodMatrix_inv (D : RiordanArray R) :
    prodMatrixInv D = prodMatrix (D⁻¹) := by rw [prodMatrixInv_def, prodMatrix_def, inv_inv]

/-- `prodMatrix D` satisfies the defining production equation `D · P_D = \overline{D}`. -/
theorem toMatrix_ltMul_prodMatrix (D : RiordanArray R) :
    D.toMatrix.ltMul (prodMatrix D) = Combinatorics.shiftRowMatrix D.toMatrix := by
  rw [prodMatrix_def, ← (D⁻¹).isLowerTriangular_toMatrix.ltMul_assoc,
    D.toMatrix_mul_inv, Matrix.IsLowerTriangular.one_ltMul]

/-- Any solution `P` to `D · P = \overline{D}` equals `prodMatrix D`. -/
theorem eq_prodMatrix_of_ltMul_eq_shiftRow (D : RiordanArray R) {P : Matrix ℕ ℕ R}
    (hP : D.toMatrix.ltMul P = Combinatorics.shiftRowMatrix D.toMatrix) : P = prodMatrix D := by
  rw [prodMatrix_def, ← hP, ← D.isLowerTriangular_toMatrix.ltMul_assoc,
    D.toMatrix_inv_mul, Matrix.IsLowerTriangular.one_ltMul]

/-- `prodMatrix D` vanishes strictly above the first superdiagonal. -/
theorem prodMatrix_eq_zero_of_lt (D : RiordanArray R) {i k : ℕ} (hik : i + 1 < k) :
    prodMatrix D i k = 0 := by
  rw [prodMatrix_apply]; exact Finset.sum_eq_zero fun j hj ↦ by
    rw [D.entry_eq_zero_of_lt (lt_of_le_of_lt
      (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hik), mul_zero]

/-- `prodMatrixInv D` vanishes strictly above the first superdiagonal. -/
theorem prodMatrixInv_eq_zero_of_lt (D : RiordanArray R) {i k : ℕ} (hik : i + 1 < k) :
    prodMatrixInv D i k = 0 := by
  rw [prodMatrixInv_eq_prodMatrix_inv]; exact prodMatrix_eq_zero_of_lt (D⁻¹) hik

/-- Every leading principal submatrix of `prodMatrix D` is lower Hessenberg. -/
theorem isLowerHessenberg_leadPrincipal_prodMatrix (D : RiordanArray R) (n : ℕ) :
    ((prodMatrix D).leadPrincipal n).IsLowerHessenberg :=
  Matrix.isLowerHessenberg_iff.mpr fun _ _ hik ↦ prodMatrix_eq_zero_of_lt D hik

/-- Every leading principal submatrix of `prodMatrixInv D` is lower Hessenberg. -/
theorem isLowerHessenberg_leadPrincipal_prodMatrixInv (D : RiordanArray R) (n : ℕ) :
    ((prodMatrixInv D).leadPrincipal n).IsLowerHessenberg :=
  Matrix.isLowerHessenberg_iff.mpr fun _ _ hik ↦ prodMatrixInv_eq_zero_of_lt D hik

/-- Column `k + 1` of `prodMatrix D` has generating function `X ^ k * D.aSeries`. -/
theorem mk_prodMatrix_col_succ (D : RiordanArray R) (k : ℕ) :
    PowerSeries.mk (fun i ↦ prodMatrix D i (k + 1)) = PowerSeries.X ^ k * D.aSeries := by
  let u : ℕ → R := fun j ↦ D.entry (j + 1) (k + 1)
  have hu : mk u = D.g * D.f ^ k * shift D.f := by
    apply eq_of_X_mul_eq
    have hx : X * mk u = D.g * D.f ^ (k + 1) := by
      ext n; cases n with
      | zero => simp [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, D.constantCoeff_f]
      | succ n => simp [u, RiordanArray.entry_def]
    rw [hx, pow_succ]
    conv_lhs => rhs; rhs; rw [← X_mul_shift_of_constantCoeff_zero D.constantCoeff_f]
    ring
  have hcol : (fun i ↦ prodMatrix D i (k + 1)) = (D⁻¹).toMatrix.ltMulVec u := by
    ext i; simp only [prodMatrix_apply, Matrix.ltMulVec_apply, RiordanArray.toMatrix_apply]; rfl
  have hftra := (D⁻¹).mk_ltMulVec_toMatrix (mk u); simp only [coeff_mk] at hftra
  rw [hcol, hftra, hu, subst_mul (D⁻¹).hasSubst_f, subst_mul (D⁻¹).hasSubst_f,
    subst_pow (D⁻¹).hasSubst_f, f_subst_inv_f, ← RiordanArray.aSeries_def,
    mul_assoc _ _ D.aSeries, ← mul_assoc (D⁻¹).g (D.g.subst (D⁻¹).f), D.inv_g_mul_subst_inv,
    one_mul]

/-- Column `1` of `prodMatrix D` satisfies `(D⁻¹).f * col₁ = X`. -/
theorem inv_f_mul_mk_prodMatrix_col_one (D : RiordanArray R) :
    (D⁻¹).f * PowerSeries.mk (fun i ↦ prodMatrix D i 1) = PowerSeries.X := by
  rw [mk_prodMatrix_col_succ D 0, pow_zero, one_mul, D.inv_f_mul_aSeries_eq_X]

/-- Entrywise formula for column `k + 1` of `prodMatrix D`: shifted `A`-sequence. -/
theorem prodMatrix_apply_succ (D : RiordanArray R) (i k : ℕ) :
    prodMatrix D i (k + 1) = if k ≤ i then D.aSeq (i - k) else 0 := by
  have h := congrArg (coeff i) (mk_prodMatrix_col_succ D k)
  rwa [coeff_mk, coeff_X_pow_mul', RiordanArray.coeff_aSeries] at h

/-- Production-matrix characterization of Riordan arrays (`main.tex:657`): a lower-triangular
matrix `M` with unit `(0, 0)`-entry is a Riordan array iff it admits a production matrix `P`
(`M · P = \overline{M}`) whose columns starting at index `1` are shifted versions of a sequence
`a` with `IsUnit (a 0)`. -/
theorem riordan_iff_exists_prodMatrix {M : Matrix ℕ ℕ R} (hM : M.IsLowerTriangular)
    (hM₀ : IsUnit (M 0 0)) :
    (∃ D : RiordanArray R, M = D.toMatrix) ↔
      ∃ (P : Matrix ℕ ℕ R) (a : ℕ → R),
        M.ltMul P = Combinatorics.shiftRowMatrix M ∧
          IsUnit (a 0) ∧ ∀ i k : ℕ, P i (k + 1) = if k ≤ i then a (i - k) else 0 := by
  constructor
  · rintro ⟨D, rfl⟩
    refine ⟨prodMatrix D, D.aSeq, toMatrix_ltMul_prodMatrix D, ?_, prodMatrix_apply_succ D⟩
    rw [D.aSeq_zero]; exact D.isUnit_coeff_one_f
  · rintro ⟨P, a, hP, ha₀, hcol⟩
    have hrec : ∀ n k : ℕ,
        M (n + 1) (k + 1) = ∑ j ∈ Finset.range (n - k + 1), a j * M n (k + j) := by
      intro n k
      have hnk := congrArg (fun N : Matrix ℕ ℕ R ↦ N n (k + 1)) hP
      rw [Matrix.ltMul_apply, Combinatorics.shiftRowMatrix_apply] at hnk
      rw [← hnk]
      by_cases hk : k ≤ n
      · have hsplit :
            ∑ i ∈ Finset.range (n + 1), M n i * P i (k + 1) =
              ∑ i ∈ Finset.Ico k (n + 1), M n i * a (i - k) := by
          have hsub : Finset.Ico k (n + 1) ⊆ Finset.range (n + 1) := fun x hx ↦
            Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
          rw [← Finset.sum_subset hsub (fun i hi hnot ↦ by
            rw [Finset.mem_range] at hi; rw [Finset.mem_Ico, not_and] at hnot
            rw [hcol i k, ite_eq_right (by omega), mul_zero])]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [hcol i k, ite_eq_left (Finset.mem_Ico.mp hi).1]
        rw [hsplit, Finset.sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [add_tsub_cancel_left, mul_comm]
      · have hz1 : ∑ i ∈ Finset.range (n + 1), M n i * P i (k + 1) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hin := Finset.mem_range.mp hi
            rw [hcol i k, ite_eq_right_iff.mpr (by omega), mul_zero]
        have hnk0 : n - k = 0 := by omega
        rw [hz1, hnk0, zero_add, Finset.sum_range_one, add_zero,
          hM (OrderDual.toDual_lt_toDual.mpr (by omega)), mul_zero]
    obtain ⟨D, hD, -⟩ := RiordanArray.existsUnique_riordanArray_of_aSeq_recurrence hM hM₀ ha₀ hrec
    exact ⟨D, hD.1.symm⟩

/-- Relation for column `0` of `prodMatrix D` without assuming normalization. -/
theorem shift_inv_f_mul_mk_prodMatrix_col_zero (D : RiordanArray R) :
    PowerSeries.shift (D⁻¹).f * PowerSeries.mk (fun i ↦ prodMatrix D i 0) =
      PowerSeries.shift (1 - PowerSeries.constantCoeff D.g • (D⁻¹).g) := by
  let u : ℕ → R := fun j ↦ D.entry (j + 1) 0
  have hu : mk u = shift D.g := by ext j; simp [u, RiordanArray.entry_def]
  have hcol : (fun i ↦ prodMatrix D i 0) = (D⁻¹).toMatrix.ltMulVec u := by
    ext i; simp only [prodMatrix_apply, Matrix.ltMulVec_apply, RiordanArray.toMatrix_apply]; rfl
  have hftra := (D⁻¹).mk_ltMulVec_toMatrix (mk u); simp only [coeff_mk] at hftra
  apply eq_of_X_mul_eq
  rw [← mul_assoc, X_mul_shift_of_constantCoeff_zero (D⁻¹).constantCoeff_f, hcol, hftra, hu]
  have hXg : (X * shift D.g : R⟦X⟧) = D.g - C (constantCoeff D.g) :=
    eq_sub_of_add_eq (X_mul_shift_add_C D.g)
  have hshift : (D⁻¹).f * (shift D.g).subst (D⁻¹).f =
      D.g.subst (D⁻¹).f - C (constantCoeff D.g) := by
    conv_lhs => lhs; rw [← subst_X (R := R) (D⁻¹).hasSubst_f]
    rw [← subst_mul (D⁻¹).hasSubst_f, hXg, subst_sub (D⁻¹).hasSubst_f, subst_C,
      ← PowerSeries.C_apply]
  have hc0 : constantCoeff (1 - constantCoeff D.g • (D⁻¹).g) = 0 := by
    rw [map_sub, map_one, constantCoeff_smul, smul_eq_mul, mul_comm, constantCoeff_inv_g_mul,
      sub_self]
  rw [X_mul_shift_of_constantCoeff_zero hc0, mul_left_comm, hshift, mul_sub,
    D.inv_g_mul_subst_inv, smul_eq_C_mul, mul_comm (D⁻¹).g]

/-- When `D` is normalized, column `0` of `prodMatrix D` is `D.zSeq`. -/
theorem prodMatrix_apply_zero_of_isNormalized {D : RiordanArray R} (hD : D.IsNormalized)
    (i : ℕ) : prodMatrix D i 0 = D.zSeq hD i := by
  have hp := shift_inv_f_mul_mk_prodMatrix_col_zero D
  rw [D.isNormalized_iff.mp hD, one_smul, mul_comm] at hp
  simpa using congrArg (coeff i)
    ((D⁻¹).isUnit_shift_f.mul_right_cancel (hp.trans (D.zSeries_mul_shift_inv_f hD).symm))

/-- Identity `shift D.f * (D⁻¹).aSeries = 1` (representing `x / f(x)`). -/
theorem shift_f_mul_inv_aSeries (D : RiordanArray R) :
    PowerSeries.shift D.f * (D⁻¹).aSeries = 1 := by
  apply eq_of_X_mul_eq; rw [← mul_assoc, X_mul_shift_of_constantCoeff_zero D.constantCoeff_f,
    mul_one]; simpa using (D⁻¹).inv_f_mul_aSeries_eq_X

/-- Explicit `invOfUnit` form of `(D⁻¹).aSeries` (`= (shift D.f)⁻¹`). -/
theorem inv_aSeries_eq_invOfUnit (D : RiordanArray R) :
    (D⁻¹).aSeries = PowerSeries.invOfUnit (PowerSeries.shift D.f)
      (PowerSeries.isUnit_iff_constantCoeff.mp D.isUnit_shift_f).unit :=
  (invOfUnit_eq _ (IsUnit.unit_spec _).symm (shift_f_mul_inv_aSeries D)).symm

/-- Column `k + 1` of `prodMatrixInv D` has generating function `X ^ k * (D⁻¹).aSeries`. -/
theorem mk_prodMatrixInv_col_succ (D : RiordanArray R) (k : ℕ) :
    PowerSeries.mk (fun i ↦ prodMatrixInv D i (k + 1)) = PowerSeries.X ^ k * (D⁻¹).aSeries := by
  rw [prodMatrixInv_eq_prodMatrix_inv]; exact mk_prodMatrix_col_succ (D⁻¹) k

/-- Cleared-denominator form for column `k + 1` of `prodMatrixInv D`. -/
theorem shift_f_mul_mk_prodMatrixInv_col_succ (D : RiordanArray R) (k : ℕ) :
    PowerSeries.shift D.f * PowerSeries.mk (fun i ↦ prodMatrixInv D i (k + 1)) =
      PowerSeries.X ^ k := by
  rw [mk_prodMatrixInv_col_succ, mul_left_comm, shift_f_mul_inv_aSeries, mul_one]

/-- Entrywise formula for column `k + 1` of `prodMatrixInv D`. -/
theorem prodMatrixInv_apply_succ (D : RiordanArray R) (i k : ℕ) :
    prodMatrixInv D i (k + 1) = if k ≤ i then (D⁻¹).aSeq (i - k) else 0 := by
  rw [prodMatrixInv_eq_prodMatrix_inv]; exact prodMatrix_apply_succ (D⁻¹) i k

/-- General column-`0` generating function relation for `prodMatrixInv D`. -/
theorem shift_f_mul_mk_prodMatrixInv_col_zero (D : RiordanArray R) :
    PowerSeries.shift D.f * PowerSeries.mk (fun i ↦ prodMatrixInv D i 0) =
      PowerSeries.shift (1 - ((D.isUnit_constantCoeff_g.unit⁻¹ : Rˣ) : R) • D.g) := by
  have h := shift_inv_f_mul_mk_prodMatrix_col_zero (D⁻¹)
  simp only [inv_inv, ← prodMatrixInv_eq_prodMatrix_inv] at h
  rwa [constantCoeff_inv_g_eq_unit_inv] at h

/-- Field version of the column-`0` relation for `prodMatrixInv D`. -/
theorem shift_f_mul_mk_prodMatrixInv_col_zero_field {K : Type*} [Field K] (D : RiordanArray K) :
    PowerSeries.shift D.f * PowerSeries.mk (fun i ↦ prodMatrixInv D i 0) =
      PowerSeries.shift (1 - (PowerSeries.constantCoeff D.g)⁻¹ • D.g) := by
  have hne : constantCoeff D.g ≠ 0 := D.isUnit_constantCoeff_g.ne_zero
  have hinv : ((D.isUnit_constantCoeff_g.unit⁻¹ : Kˣ) : K) = (constantCoeff D.g)⁻¹ :=
    mul_right_cancel₀ hne
      ((Units.inv_mul D.isUnit_constantCoeff_g.unit).trans (inv_mul_cancel₀ hne).symm)
  simpa [hinv] using shift_f_mul_mk_prodMatrixInv_col_zero D

/-- Normalized column-`0` generating function relation for `prodMatrixInv D`: `(1 - g) / f`. -/
theorem shift_f_mul_mk_prodMatrixInv_col_zero_of_isNormalized {D : RiordanArray R}
    (hD : D.IsNormalized) :
    PowerSeries.shift D.f * PowerSeries.mk (fun i ↦ prodMatrixInv D i 0) =
      PowerSeries.shift (1 - D.g) := by
  have hu : ((D.isUnit_constantCoeff_g.unit⁻¹ : Rˣ) : R) = 1 := by
    rw [← constantCoeff_inv_g_eq_unit_inv]; exact (D⁻¹).isNormalized_iff.mp hD.inv
  simpa [hu] using shift_f_mul_mk_prodMatrixInv_col_zero D

/-- When `D` is normalized, column `0` of `prodMatrixInv D` is `(D⁻¹).zSeq`. -/
theorem prodMatrixInv_apply_zero_of_isNormalized {D : RiordanArray R} (hD : D.IsNormalized)
    (i : ℕ) : prodMatrixInv D i 0 = (D⁻¹).zSeq hD.inv i := by
  rw [prodMatrixInv_eq_prodMatrix_inv]; exact prodMatrix_apply_zero_of_isNormalized hD.inv i

end ProductionMatrices

section ProductionExamples

/-- Disproof of the prose formula `(1 - 1 / g(x)) / f(x)` for column `0` of `P_{D⁻¹}` on
`D = RiordanArray.pascal ℤ`. -/
theorem erratum_prodMatrixInv_col0_prose_disproof :
    let D := RiordanArray.pascal ℤ
    D.IsNormalized ∧ PowerSeries.coeff 1 D.f = 1 ∧ prodMatrixInv D 0 0 = -1 ∧
      PowerSeries.shift D.f * PowerSeries.mk (fun i ↦ prodMatrixInv D i 0) ≠
        PowerSeries.shift (1 - (↑(D.isUnit_g.unit⁻¹) : ℤ⟦X⟧)) := by
  intro D; have hf1 : coeff 1 D.f = 1 := by simp [D]
  have h00 : prodMatrixInv D 0 0 = -1 := by
    rw [prodMatrixInv_apply, Finset.sum_range_one, RiordanArray.pascal_entry,
      RiordanArray.inv_pascal_entry]; norm_num
  have hinv : (↑(D.isUnit_g.unit⁻¹) : ℤ⟦X⟧) = 1 - X := D.isUnit_g.mul_left_cancel
    (by rw [IsUnit.mul_val_inv, RiordanArray.pascal_g, invOneSubX_mul_one_sub_X])
  refine ⟨RiordanArray.isNormalized_pascal ℤ, hf1, h00, fun heq ↦ ?_⟩
  have h0 := congrArg (coeff 0) heq
  rw [coeff_zero_mul_shift, coeff_mk, hf1, h00, one_mul, hinv, sub_sub_cancel, coeff_shift,
    coeff_X] at h0; omega

private lemma barryEx_shift_f :
    (1 - 3 * PowerSeries.X : ℤ⟦X⟧) * PowerSeries.shift (barryExArray ℤ).f =
      1 - PowerSeries.X := by
  rw [barryExArray_f, shift_X_mul, mul_left_comm, mul_invOfUnit (1 - 3 * X) 1 (by simp), mul_one]

/-- Column `1` of `prodMatrixInv (barryExArray ℤ)` has generating function `(1 - 3x)/(1 - x)`. -/
theorem barryExArray_prodMatrixInv_col_one :
    PowerSeries.mk (fun i ↦ prodMatrixInv (barryExArray ℤ) i 1) =
      (1 - 3 * PowerSeries.X) * invOneSubX ℤ := by
  have h1 := shift_f_mul_mk_prodMatrixInv_col_succ (barryExArray ℤ) 0; rw [pow_zero] at h1
  have h2 := congrArg (fun φ ↦ invOneSubX ℤ * ((1 - 3 * X) * φ)) h1
  rwa [← mul_assoc (1 - 3 * X), barryEx_shift_f, ← mul_assoc, invOneSubX_mul_one_sub_X,
    one_mul, mul_one, mul_comm] at h2

/-- Closed-form column-`0` generating function of `prodMatrixInv (barryExArray ℤ)`:
`i ↦ 3 * 2 ^ i - 6`. -/
theorem barryExArray_prodMatrixInv_col_zero :
    PowerSeries.mk (fun i ↦ prodMatrixInv (barryExArray ℤ) i 0) =
      PowerSeries.mk (fun i ↦ 3 * (2 : ℤ) ^ i - 6) := by
  have hnorm : (barryExArray ℤ).IsNormalized := by
    rw [RiordanArray.isNormalized_iff, barryExArray_g, map_mul, constantCoeff_invOfUnit]; simp
  have hg2 : (1 - 2 * X : ℤ⟦X⟧) * (1 - (barryExArray ℤ).g) = -3 * X := by
    rw [barryExArray_g, mul_sub, mul_one, mul_left_comm, mul_invOfUnit (1 - 2 * X) 1 (by simp),
      mul_one]; ring
  have hc0 : constantCoeff (1 - (barryExArray ℤ).g) = 0 := by
    rw [map_sub, map_one, (RiordanArray.isNormalized_iff).mp hnorm, sub_self]
  have hprod : (1 - X) * (1 - 2 * X) * mk (fun i ↦ prodMatrixInv (barryExArray ℤ) i 0) =
      -3 * (1 - 3 * X) := by
    apply eq_of_X_mul_eq
    have h0 := congrArg (fun φ ↦ (1 - 3 * X) * (1 - 2 * X) * X * φ)
      (shift_f_mul_mk_prodMatrixInv_col_zero_of_isNormalized hnorm)
    rw [show (1 - 3 * X) * (1 - 2 * X) * X *
          (shift (barryExArray ℤ).f * mk fun i ↦ prodMatrixInv (barryExArray ℤ) i 0) =
        ((1 - 3 * X) * shift (barryExArray ℤ).f) *
          ((1 - 2 * X) * X * mk fun i ↦ prodMatrixInv (barryExArray ℤ) i 0) by ring,
      barryEx_shift_f,
      show (1 - 3 * X) * (1 - 2 * X) * X * shift (1 - (barryExArray ℤ).g) =
        (1 - 3 * X) * ((1 - 2 * X) * (X * shift (1 - (barryExArray ℤ).g))) by ring,
      X_mul_shift_of_constantCoeff_zero hc0, hg2] at h0; linear_combination h0
  have h2 : (1 - 2 * X : ℤ⟦X⟧) * (invOneSubX ℤ).rescale 2 = 1 := by
    have h := congrArg (rescale (2 : ℤ)) (one_sub_X_mul_invOneSubX ℤ)
    rwa [map_mul, map_sub, map_one, rescale_X, show C (2 : ℤ) = 2 by rw [map_ofNat]] at h
  have hmk : mk (fun i ↦ 3 * (2 : ℤ) ^ i - 6) =
      3 * (invOneSubX ℤ).rescale 2 - 6 * invOneSubX ℤ := by
    ext n; rw [coeff_mk, map_sub, ← map_ofNat C 3, ← map_ofNat C 6, coeff_C_mul, coeff_C_mul,
      coeff_rescale, coeff_invOneSubX, mul_one]; rfl
  have hclosed : (1 - X) * (1 - 2 * X) * mk (fun i ↦ 3 * (2 : ℤ) ^ i - 6) =
      -3 * (1 - 3 * X) := by
    rw [hmk, show (1 - X) * (1 - 2 * X) * (3 * (invOneSubX ℤ).rescale 2 - 6 * invOneSubX ℤ) =
        3 * ((1 - X) * ((1 - 2 * X) * (invOneSubX ℤ).rescale 2)) -
        6 * ((1 - 2 * X) * ((1 - X) * invOneSubX ℤ)) by ring, h2, one_sub_X_mul_invOneSubX]; ring
  exact (isUnit_iff_constantCoeff.mpr (by simp)).mul_left_cancel (hprod.trans hclosed.symm)

/-- Concrete `6 × 6` witness for `prodMatrixInv (barryExArray ℤ)`. -/
theorem barryExArray_prodMatrixInv_six_by_six_witness :
    (prodMatrixInv (barryExArray ℤ)).leadPrincipal 5 =
      !![-3, 1, 0, 0, 0, 0; 0, -2, 1, 0, 0, 0; 6, -2, -2, 1, 0, 0;
         18, -2, -2, -2, 1, 0; 42, -2, -2, -2, -2, 1; 90, -2, -2, -2, -2, -2] := by
  have hc0 : ∀ i : ℕ, prodMatrixInv (barryExArray ℤ) i 0 = 3 * (2 : ℤ) ^ i - 6 := fun i ↦ by
    simpa using congrArg (coeff i) barryExArray_prodMatrixInv_col_zero
  have ha : ∀ i : ℕ, ((barryExArray ℤ)⁻¹).aSeq i = if i = 0 then 1 else -2 := fun i ↦ by
    have h := congrArg (coeff i) barryExArray_prodMatrixInv_col_one
    rw [mk_prodMatrixInv_col_succ, pow_zero, one_mul, RiordanArray.coeff_aSeries] at h
    rw [h, sub_mul, one_mul, map_sub, coeff_invOneSubX, show (3 : ℤ⟦X⟧) = C 3 by simp,
      mul_assoc, coeff_C_mul]; cases i <;> simp [coeff_zero_X_mul, coeff_succ_X_mul]
  ext i j; rw [Matrix.leadPrincipal_apply]; fin_cases j
  · fin_cases i <;> rw [hc0] <;> norm_num
  all_goals (simp only [prodMatrixInv_apply_succ, ha]; fin_cases i <;> decide)

end ProductionExamples

/-! ### 2. Four-Fold Product, Hessenberg Products, and Erratum #2 -/

section FourFoldAndErratumTwo

/-- Infinite matrix multiplication `(A, B) ↦ A · B` for lower Hessenberg `A` (`A i j = 0` for
`i + 1 < j`). -/
def hessMul {R : Type*} [NonUnitalNonAssocSemiring R] (A B : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i k ↦ ∑ j ∈ Finset.range (i + 2), A i j * B j k

/-- Unfolding formula for `hessMul`. -/
theorem hessMul_def {R : Type*} [NonUnitalNonAssocSemiring R] (A B : Matrix ℕ ℕ R) :
    hessMul A B = Matrix.of fun i k ↦ ∑ j ∈ Finset.range (i + 2), A i j * B j k := by rfl

/-- Entry evaluation for `hessMul`. -/
@[simp, grind =] theorem hessMul_apply {R : Type*} [NonUnitalNonAssocSemiring R]
    (A B : Matrix ℕ ℕ R) (i k : ℕ) :
    hessMul A B i k = ∑ j ∈ Finset.range (i + 2), A i j * B j k := by rfl

/-- When `A` is lower triangular, `hessMul A B` agrees with `A.ltMul B`. -/
theorem hessMul_eq_ltMul_of_isLowerTriangular {R : Type*} [NonUnitalNonAssocSemiring R]
    {A B : Matrix ℕ ℕ R} (hA : A.IsLowerTriangular) : hessMul A B = A.ltMul B := by
  ext i k; rw [hessMul_apply, Finset.sum_range_succ, Matrix.ltMul_apply,
    hA (OrderDual.toDual_lt_toDual.mpr (Nat.lt_succ_self i)), zero_mul, add_zero]

/-- Associativity `A.ltMul (hessMul B C) = hessMul (A.ltMul B) C` when `B` is lower Hessenberg. -/
theorem ltMul_hessMul_assoc {R : Type*} [Semiring R] {A B C : Matrix ℕ ℕ R}
    (hB : ∀ i j, i + 1 < j → B i j = 0) : A.ltMul (hessMul B C) = hessMul (A.ltMul B) C := by
  ext i k; simp only [Matrix.ltMul_apply, hessMul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hsub : ∀ j ∈ Finset.range (i + 1),
      ∑ l ∈ Finset.range (j + 2), A i j * (B j l * C l k) =
        ∑ l ∈ Finset.range (i + 2), A i j * (B j l * C l k) := fun j hj ↦
    Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hj; omega)) fun l _ hl ↦
      by simp only [Finset.mem_range, not_lt] at hl; rw [hB j l (by omega), zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]

/-- Left multiplication of `B` by `sigmaInvTranspose R` equals `B - shiftRowMatrix B`. -/
theorem sigmaInvTranspose_hessMul_eq_sub_shiftRow {R : Type*} [CommRing R] (B : Matrix ℕ ℕ R) :
    hessMul (sigmaInvTranspose R) B = B - Combinatorics.shiftRowMatrix B := by
  ext i k; rw [hessMul_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero
      fun j hj ↦ by have := Finset.mem_range.mp hj; simp [show j ≠ i by omega,
        show j ≠ i + 1 by omega], zero_add, sigmaInvTranspose_apply, sigmaInvTranspose_apply]
  simp only [ite_true, one_mul, show i + 1 ≠ i by omega, ite_false, neg_mul, Matrix.sub_apply,
    Combinatorics.shiftRowMatrix_apply]; ring

/-- Identity `(Σ^T)⁻¹ · D⁻¹ = D⁻¹ - \overline{D⁻¹} = rowPartialSumH D`. -/
theorem sigmaInvTranspose_hessMul_inv {R : Type*} [CommRing R] (D : RiordanArray R) :
    hessMul (sigmaInvTranspose R) (D⁻¹).toMatrix = rowPartialSumH D := by
  ext i k; exact (rowPartialSumH_eq_sigmaInvTranspose_mul_inv D i k).symm

/-- Identity `D · (D⁻¹ - \overline{D⁻¹}) = I - P_{D⁻¹}`. -/
theorem riordan_ltMul_rowPartialSumH {R : Type*} [CommRing R] (D : RiordanArray R) :
    D.toMatrix.ltMul (rowPartialSumH D) = 1 - prodMatrixInv D := by
  ext i k; rw [Matrix.ltMul_apply, Matrix.sub_apply, prodMatrixInv_apply]
  have h1 : ∑ j ∈ Finset.range (i + 1), D.toMatrix i j * (D⁻¹).entry j k =
      (1 : Matrix ℕ ℕ R) i k := by rw [← D.toMatrix_mul_inv, Matrix.ltMul_apply]; rfl
  rw [← h1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [rowPartialSumH_eq_sub, RiordanArray.toMatrix_apply,
    mul_sub]

/-- Four-fold Hessenberg product `D · (H · Σ⁻¹) = (D · H) · Σ⁻¹ = Σ⁻¹ - P_{D⁻¹} · Σ⁻¹`. -/
theorem fourFoldProd_eq_sub {R : Type*} [CommRing R] (D : RiordanArray R) :
    D.toMatrix.ltMul (hessMul (rowPartialSumH D) (sigmaInvArray R).toMatrix) =
        (sigmaInvArray R).toMatrix - hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix ∧
      hessMul (D.toMatrix.ltMul (rowPartialSumH D)) (sigmaInvArray R).toMatrix =
        (sigmaInvArray R).toMatrix - hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix := by
  have hassoc := ltMul_hessMul_assoc (A := D.toMatrix) (C := (sigmaInvArray R).toMatrix)
    fun i j hij ↦ rowPartialSumH_eq_zero_of_lt D hij
  have h2 : hessMul (D.toMatrix.ltMul (rowPartialSumH D)) (sigmaInvArray R).toMatrix =
      (sigmaInvArray R).toMatrix - hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix := by
    rw [riordan_ltMul_rowPartialSumH]; ext i k
    simp only [Matrix.sub_apply, hessMul_apply, sub_mul, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_range.mpr (by omega)))
  exact ⟨hassoc.trans h2, h2⟩

private lemma hessMul_prodMatrixInv_sigmaInv_apply {R : Type*} [CommRing R]
    (D : RiordanArray R) (i k : ℕ) :
    hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix i k =
      prodMatrixInv D i k - prodMatrixInv D i (k + 1) := by
  rw [hessMul_apply]
  have hcongr : ∑ j ∈ Finset.range (i + 2), prodMatrixInv D i j * (sigmaInvArray R).toMatrix j k =
      (∑ j ∈ Finset.range (i + 2), if j = k then prodMatrixInv D i j else 0) -
        ∑ j ∈ Finset.range (i + 2), if j = k + 1 then prodMatrixInv D i j else 0 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RiordanArray.toMatrix_apply, sigmaInvArray_entry]; split_ifs <;> try omega
    all_goals ring
  rw [hcongr, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp only [Finset.mem_range]
  by_cases h2 : k + 1 < i + 2
  · simp only [show k < i + 2 by omega, h2, ↓reduceIte]
  · by_cases h1 : k < i + 2
    · simp only [h1, h2, ↓reduceIte, prodMatrixInv_eq_zero_of_lt D (show i + 1 < k + 1 by omega),
        sub_zero]
    · simp only [h1, h2, ↓reduceIte, prodMatrixInv_eq_zero_of_lt D (show i + 1 < k by omega),
        prodMatrixInv_eq_zero_of_lt D (show i + 1 < k + 1 by omega), sub_zero]

/-- Entrywise formula for `Σ⁻¹ - P_{D⁻¹} · Σ⁻¹`. -/
theorem sigmaInv_sub_hessMul_prodMatrixInv_apply {R : Type*} [CommRing R]
    (D : RiordanArray R) (i k : ℕ) :
    ((sigmaInvArray R).toMatrix - hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix) i k =
      (sigmaInvArray R).entry i k - prodMatrixInv D i k + prodMatrixInv D i (k + 1) := by
  rw [Matrix.sub_apply, RiordanArray.toMatrix_apply, hessMul_prodMatrixInv_sigmaInv_apply]; ring

private lemma inv_aSeq_zero_of_coeff_one_f {R : Type*} [CommRing R] (D : RiordanArray R)
    (hf1 : coeff 1 D.f = 1) : (D⁻¹).aSeq 0 = 1 := by
  simpa [coeff_zero_mul_shift, hf1, RiordanArray.coeff_aSeries] using
    congrArg (coeff 0) (shift_f_mul_inv_aSeries D)

/-- Explicit `6 × 6` entries of `Σ⁻¹ - P_{M⁻¹} · Σ⁻¹`, exhibiting `(5, 5) = 2 - r` in the infinite
Hessenberg product versus `1 - r` in the `6 × 6` truncated product. -/
theorem fourFoldProd_submatrix_entries {R : Type*} [CommRing R] (D : RiordanArray R)
    (hf1 : PowerSeries.coeff 1 D.f = 1) (h00 : prodMatrixInv D 0 0 = 1) :
    let α := prodMatrixInv D 1 0; let β := prodMatrixInv D 2 0
    let γ := prodMatrixInv D 3 0; let δ := prodMatrixInv D 4 0
    let ε := prodMatrixInv D 5 0; let r := (D⁻¹).aSeq 1
    let s := (D⁻¹).aSeq 2; let t := (D⁻¹).aSeq 3
    let u := (D⁻¹).aSeq 4; let v := (D⁻¹).aSeq 5
    (prodMatrixInv D).leadPrincipal 5 = !![1, 1, 0, 0, 0, 0; α, r, 1, 0, 0, 0;
        β, s, r, 1, 0, 0; γ, t, s, r, 1, 0; δ, u, t, s, r, 1; ε, v, u, t, s, r] ∧
      ((sigmaInvArray R).toMatrix -
          hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix).leadPrincipal 5 =
        !![1, -1, 0, 0, 0, 0; -α + r - 1, 2 - r, -1, 0, 0, 0; s - β, r - s - 1, 2 - r, -1, 0, 0;
           t - γ, s - t, r - s - 1, 2 - r, -1, 0; u - δ, t - u, s - t, r - s - 1, 2 - r, -1;
           v - ε, u - v, t - u, s - t, r - s - 1, 2 - r] ∧
      ((sigmaInvArray R).leadPrincipal 5 -
          (prodMatrixInv D).leadPrincipal 5 * (sigmaInvArray R).leadPrincipal 5) 5 5 = 1 - r := by
  have ha0 := inv_aSeq_zero_of_coeff_one_f D hf1
  have hP : (prodMatrixInv D).leadPrincipal 5 = !![1, 1, 0, 0, 0, 0;
      prodMatrixInv D 1 0, (D⁻¹).aSeq 1, 1, 0, 0, 0;
      prodMatrixInv D 2 0, (D⁻¹).aSeq 2, (D⁻¹).aSeq 1, 1, 0, 0;
      prodMatrixInv D 3 0, (D⁻¹).aSeq 3, (D⁻¹).aSeq 2, (D⁻¹).aSeq 1, 1, 0;
      prodMatrixInv D 4 0, (D⁻¹).aSeq 4, (D⁻¹).aSeq 3, (D⁻¹).aSeq 2, (D⁻¹).aSeq 1, 1;
      prodMatrixInv D 5 0, (D⁻¹).aSeq 5, (D⁻¹).aSeq 4, (D⁻¹).aSeq 3, (D⁻¹).aSeq 2,
        (D⁻¹).aSeq 1] := by
    ext i j; rw [Matrix.leadPrincipal_apply]; fin_cases j
    · fin_cases i
      · exact h00
      all_goals rfl
    all_goals (simp only [prodMatrixInv_apply_succ]; fin_cases i <;> simp [ha0])
  refine ⟨hP, ?_, ?_⟩
  · ext i j; rw [Matrix.leadPrincipal_apply, sigmaInv_sub_hessMul_prodMatrixInv_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [sigmaInvArray_entry, prodMatrixInv_apply_succ, h00, ha0] <;> simp <;> ring
  · rw [Matrix.sub_apply, RiordanArray.leadPrincipal_apply, sigmaInvArray_entry, Matrix.mul_apply,
      hP]; simp [Fin.sum_univ_succ, sigmaInvArray_entry, RiordanArray.leadPrincipal_apply]

/-- The candidate Riordan array `((1 - x)⁻¹ · g / (1 - f), (1 - x)⁻¹ · f / (1 - f))`. -/
noncomputable def prodArrayD {R : Type*} [CommRing R] (D : RiordanArray R) : RiordanArray R where
  g := invOneSubX R * D.g * invOfUnit (1 - D.f) 1
  f := invOneSubX R * D.f * invOfUnit (1 - D.f) 1
  isUnit_constantCoeff_g := by
    rw [map_mul, map_mul, constantCoeff_invOneSubX, one_mul, constantCoeff_invOfUnit]
    simpa using D.isUnit_constantCoeff_g
  constantCoeff_f := by simp [D.constantCoeff_f]
  isUnit_coeff_one_f := by
    have hf : (invOneSubX R * D.f * invOfUnit (1 - D.f) 1 : R⟦X⟧) =
        X * (invOneSubX R * shift D.f * invOfUnit (1 - D.f) 1) := by
      conv_lhs => lhs; rhs; rw [← X_mul_shift_of_constantCoeff_zero D.constantCoeff_f]
      ring
    rw [hf, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      constantCoeff_invOneSubX, one_mul, constantCoeff_invOfUnit, inv_one, Units.val_one, mul_one,
      ← coeff_zero_eq_constantCoeff_apply, coeff_shift]; exact D.isUnit_coeff_one_f

/-- Unfolding formula for `prodArrayD`. -/
theorem prodArrayD_def {R : Type*} [CommRing R] (D : RiordanArray R) :
    (prodArrayD D).g = invOneSubX R * D.g * PowerSeries.invOfUnit (1 - D.f) 1 ∧
      (prodArrayD D).f = invOneSubX R * D.f * PowerSeries.invOfUnit (1 - D.f) 1 := by
  exact ⟨rfl, rfl⟩

/-- First generating series of `prodArrayD D`. -/
@[simp] theorem prodArrayD_g {R : Type*} [CommRing R] (D : RiordanArray R) :
    (prodArrayD D).g = invOneSubX R * D.g * PowerSeries.invOfUnit (1 - D.f) 1 := by rfl

/-- Second generating series of `prodArrayD D`. -/
@[simp] theorem prodArrayD_f {R : Type*} [CommRing R] (D : RiordanArray R) :
    (prodArrayD D).f = invOneSubX R * D.f * PowerSeries.invOfUnit (1 - D.f) 1 := by rfl

/-- The parity Riordan array `(1, -X)` over `R`. -/
noncomputable def parityArray (R : Type*) [CommRing R] : RiordanArray R :=
  ⟨1, -X, by simp, by simp, by simp⟩

/-- Unfolding formula for `parityArray`. -/
theorem parityArray_def (R : Type*) [CommRing R] :
    parityArray R = ⟨1, -PowerSeries.X, by simp, by simp, by simp⟩ := by rfl

/-- First generating series of `parityArray R`. -/
@[simp] theorem parityArray_g (R : Type*) [CommRing R] : (parityArray R).g = 1 := by rfl

/-- Second generating series of `parityArray R`. -/
@[simp] theorem parityArray_f (R : Type*) [CommRing R] :
    (parityArray R).f = -PowerSeries.X := by rfl

/-- `parityArray R` is an involution: `parityArray R * parityArray R = 1`. -/
@[simp] theorem parityArray_mul_parityArray (R : Type*) [CommRing R] :
    parityArray R * parityArray R = 1 := by
  have hs : HasSubst (-X : R⟦X⟧) := .of_constantCoeff_zero' (by simp)
  ext : 1
  · rw [RiordanArray.mul_g, parityArray_g, parityArray_f, ← coe_substAlgHom hs, map_one,
      mul_one, RiordanArray.one_g]
  · rw [RiordanArray.mul_f, parityArray_f, subst_neg hs, subst_X hs, neg_neg, RiordanArray.one_f]

/-- Group inverse of `parityArray R` is itself. -/
@[simp] theorem inv_parityArray (R : Type*) [CommRing R] :
    (parityArray R)⁻¹ = parityArray R := by
  rw [_root_.inv_eq_iff_mul_eq_one, parityArray_mul_parityArray]

/-- Right-multiplying `Q` by `parityArray R` negates `prodMatrixInv Q`. -/
theorem prodMatrixInv_mul_parityArray {R : Type*} [CommRing R] (Q : RiordanArray R) :
    prodMatrixInv (Q * parityArray R) = -prodMatrixInv Q := by
  have hg : (Q * parityArray R).g = Q.g := by
    rw [RiordanArray.mul_g, parityArray_g, ← coe_substAlgHom Q.hasSubst_f, map_one, mul_one]
  have hf : (Q * parityArray R).f = -Q.f := by
    rw [RiordanArray.mul_f, parityArray_f, subst_neg Q.hasSubst_f, subst_X Q.hasSubst_f]
  have hcol0 : mk (fun i ↦ prodMatrixInv (Q * parityArray R) i 0) =
      -mk (fun i ↦ prodMatrixInv Q i 0) := by
    have h1 := shift_f_mul_mk_prodMatrixInv_col_zero (Q * parityArray R)
    have hu : ((Q * parityArray R).isUnit_constantCoeff_g.unit⁻¹ : Rˣ) =
        Q.isUnit_constantCoeff_g.unit⁻¹ := by ext; simp [hg]
    rw [hf, shift_neg, hu, hg, ← shift_f_mul_mk_prodMatrixInv_col_zero Q] at h1
    exact neg_eq_iff_eq_neg.mp (Q.isUnit_shift_f.mul_left_cancel (by linear_combination h1))
  have hcol_succ : ∀ k : ℕ, mk (fun i ↦ prodMatrixInv (Q * parityArray R) i (k + 1)) =
      -mk (fun i ↦ prodMatrixInv Q i (k + 1)) := fun k ↦ by
    have h1 := shift_f_mul_mk_prodMatrixInv_col_succ (Q * parityArray R) k
    rw [hf, shift_neg, ← shift_f_mul_mk_prodMatrixInv_col_succ Q k] at h1
    exact neg_eq_iff_eq_neg.mp (Q.isUnit_shift_f.mul_left_cancel (by linear_combination h1))
  ext i k; cases k with
  | zero => simpa using congrArg (coeff i) hcol0
  | succ k => simpa using congrArg (coeff i) (hcol_succ k)

/-- Disproof of the unnegated production-matrix claim (`main.tex:709-712`) for `M · (Σ · M · Σᵀ)⁻¹`
on `D = RiordanArray.pascal ℤ`. -/
theorem erratum2_prodMatrix_prop_disproof :
    let D := RiordanArray.pascal ℤ
    D.IsNormalized ∧ PowerSeries.coeff 1 D.f = 1 ∧
      (D.toMatrix.ltMul (hessMul (rowPartialSumH D) (sigmaInvArray ℤ).toMatrix)) 0 1 = -1 ∧
      prodMatrix ((prodArrayD D)⁻¹) 0 1 = 1 ∧
      D.toMatrix.ltMul (hessMul (rowPartialSumH D) (sigmaInvArray ℤ).toMatrix) ≠
        prodMatrix ((prodArrayD D)⁻¹) ∧
      (D.leadPrincipal 5 *
          (rowPartialSumFinInv D 5 * (sigmaInvArray ℤ).leadPrincipal 5)) 0 1 = -1 ∧
      (prodMatrixInv (prodArrayD D)).leadPrincipal 5 0 1 = 1 := by
  intro D; have hf1 : coeff 1 D.f = 1 := by simp [D]
  have h_inf_lhs :
      (D.toMatrix.ltMul (hessMul (rowPartialSumH D) (sigmaInvArray ℤ).toMatrix)) 0 1 = -1 := by
    rw [(fourFoldProd_eq_sub D).1, sigmaInv_sub_hessMul_prodMatrixInv_apply,
      sigmaInvArray_entry, prodMatrixInv_apply_succ, prodMatrixInv_eq_zero_of_lt D (by omega)]
    simp [inv_aSeq_zero_of_coeff_one_f D hf1]
  have hpf1 : coeff 1 (prodArrayD D).f = 1 := by
    have hshift : (prodArrayD D).f = X * (invOneSubX ℤ * shift D.f * invOfUnit (1 - D.f) 1) := by
      rw [prodArrayD_f]; conv_lhs => lhs; rhs; rw [← X_mul_shift_of_constantCoeff_zero
        D.constantCoeff_f]
      ring
    rw [hshift, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      constantCoeff_invOneSubX, one_mul, constantCoeff_invOfUnit, inv_one, Units.val_one, mul_one,
      ← coeff_zero_eq_constantCoeff_apply, coeff_shift, hf1]
  have h_inf_rhs : prodMatrixInv (prodArrayD D) 0 1 = 1 := by
    rw [prodMatrixInv_apply_succ]; simp [inv_aSeq_zero_of_coeff_one_f (prodArrayD D) hpf1]
  have h_inf_rhs' : prodMatrix ((prodArrayD D)⁻¹) 0 1 = 1 := by
    rwa [← prodMatrixInv_eq_prodMatrix_inv]
  have h_fin_lhs :
      (D.leadPrincipal 5 *
          (rowPartialSumFinInv D 5 * (sigmaInvArray ℤ).leadPrincipal 5)) 0 1 = -1 := by
    dsimp [D]; simp only [Matrix.mul_apply, Fin.sum_univ_succ, RiordanArray.leadPrincipal_apply,
      RiordanArray.pascal_entry, rowPartialSumFinInv_apply, rowPartialSumH_eq_sub,
      RiordanArray.inv_pascal_entry, sigmaInvArray_entry]; decide
  refine ⟨RiordanArray.isNormalized_pascal ℤ, hf1, h_inf_lhs, h_inf_rhs', fun h ↦ ?_, h_fin_lhs,
    ?_⟩
  · have h01 := congrArg (fun M : Matrix ℕ ℕ ℤ ↦ M 0 1) h; omega
  · simp only [Matrix.leadPrincipal_apply]; exact h_inf_rhs

/-- Quantified Erratum #2 refutation: Proposition `main.tex:709-712` fails even under all
standing hypotheses `D.IsNormalized` and `coeff 1 D.f = 1` over `ℤ`. -/
theorem erratum2_not_forall_prodMatrix_prop :
    ¬ ∀ D : RiordanArray ℤ, D.IsNormalized → PowerSeries.coeff 1 D.f = 1 →
      D.toMatrix.ltMul (hessMul (rowPartialSumH D) (sigmaInvArray ℤ).toMatrix) =
        prodMatrix ((prodArrayD D)⁻¹) := by
  intro h
  have hD := erratum2_prodMatrix_prop_disproof
  exact hD.2.2.2.2.1 (h (RiordanArray.pascal ℤ) hD.1 hD.2.1)

/-- Sharp repair: `Σ⁻¹ - P_{D⁻¹} · Σ⁻¹ = -P_{(prodArrayD D)⁻¹} =
P_{((prodArrayD D) · (1, -x))⁻¹}`. -/
theorem prodMatrix_repaired {R : Type*} [CommRing R] (D : RiordanArray R) :
    (sigmaInvArray R).toMatrix - hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix =
        -prodMatrix ((prodArrayD D)⁻¹) ∧
      (sigmaInvArray R).toMatrix - hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix =
        prodMatrix ((prodArrayD D * parityArray R)⁻¹) ∧
      D.toMatrix.ltMul (hessMul (rowPartialSumH D) (sigmaInvArray R).toMatrix) =
        prodMatrix ((prodArrayD D * parityArray R)⁻¹) := by
  have h1mf : (1 - D.f) * invOfUnit (1 - D.f) 1 = 1 :=
    mul_invOfUnit (1 - D.f) 1 (by simp [D.constantCoeff_f])
  have hcancel_Q (x : R⟦X⟧) :
      (1 - X) * (1 - D.f) * (invOneSubX R * x * invOfUnit (1 - D.f) 1) = x := by
    rw [show (1 - X) * (1 - D.f) * (invOneSubX R * x * invOfUnit (1 - D.f) 1) =
        ((1 - X) * invOneSubX R) * ((1 - D.f) * invOfUnit (1 - D.f) 1) * x by ring,
      one_sub_X_mul_invOneSubX, h1mf, one_mul, one_mul]
  have hQg := hcancel_Q D.g; rw [← prodArrayD_g] at hQg
  have hQf := hcancel_Q D.f; rw [← prodArrayD_f] at hQf
  have hQ_shift : shift (prodArrayD D).f = invOneSubX R * shift D.f * invOfUnit (1 - D.f) 1 := by
    apply eq_of_X_mul_eq
    have hX : X * (invOneSubX R * shift D.f * invOfUnit (1 - D.f) 1) =
        invOneSubX R * (X * shift D.f) * invOfUnit (1 - D.f) 1 := by ring
    rw [X_mul_shift_of_constantCoeff_zero (prodArrayD D).constantCoeff_f, prodArrayD_f, hX,
      X_mul_shift_of_constantCoeff_zero D.constantCoeff_f]
  have hcol_succ : ∀ k : ℕ, mk (fun i ↦ ((sigmaInvArray R).toMatrix -
        hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix) i (k + 1)) =
      -mk (fun i ↦ prodMatrixInv (prodArrayD D) i (k + 1)) := fun k ↦ by
    have hLHS : mk (fun i ↦ ((sigmaInvArray R).toMatrix -
          hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix) i (k + 1)) =
        -X ^ k * ((1 - X) * ((D⁻¹).aSeries - X)) := by
      ext i; have ha1 := congrArg (coeff i) (mk_prodMatrixInv_col_succ D k)
      have ha2 := congrArg (coeff i) (mk_prodMatrixInv_col_succ D (k + 1))
      rw [coeff_mk] at ha1 ha2
      rw [coeff_mk, sigmaInv_sub_hessMul_prodMatrixInv_apply, RiordanArray.entry_def,
        sigmaInvArray_g, sigmaInvArray_f, ha1, ha2, ← map_sub, ← map_add]
      congr 1; simp only [pow_succ]; ring
    have h_aQ : ((prodArrayD D)⁻¹).aSeries = (1 - X) * ((D⁻¹).aSeries - X) := by
      apply (prodArrayD D).isUnit_shift_f.mul_left_cancel
      rw [shift_f_mul_inv_aSeries, hQ_shift, show invOneSubX R * shift D.f * invOfUnit (1 - D.f) 1 *
          ((1 - X) * ((D⁻¹).aSeries - X)) = (invOneSubX R * (1 - X)) *
          (shift D.f * (D⁻¹).aSeries - X * shift D.f) * invOfUnit (1 - D.f) 1 by ring,
        invOneSubX_mul_one_sub_X, one_mul, shift_f_mul_inv_aSeries,
        X_mul_shift_of_constantCoeff_zero D.constantCoeff_f, h1mf]
    rw [hLHS, mk_prodMatrixInv_col_succ, h_aQ]; ring
  have hcol0 : mk (fun i ↦ ((sigmaInvArray R).toMatrix -
        hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix) i 0) =
      -mk (fun i ↦ prodMatrixInv (prodArrayD D) i 0) := by
    let c0 := mk (fun i ↦ prodMatrixInv D i 0)
    let cQ := mk (fun i ↦ prodMatrixInv (prodArrayD D) i 0)
    have hcQ : constantCoeff (prodArrayD D).g = constantCoeff D.g := by
      rw [prodArrayD_g, map_mul, map_mul, constantCoeff_invOneSubX, one_mul,
        constantCoeff_invOfUnit, inv_one, Units.val_one, mul_one]
    have hcu : (((prodArrayD D).isUnit_constantCoeff_g.unit⁻¹ : Rˣ) : R) =
        ((D.isUnit_constantCoeff_g.unit⁻¹ : Rˣ) : R) :=
      congrArg (fun u : Rˣ ↦ ((u⁻¹ : Rˣ) : R)) (Units.ext hcQ)
    have hB0 : mk (fun i ↦ ((sigmaInvArray R).toMatrix -
        hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix) i 0) =
        (1 - X) - c0 + (D⁻¹).aSeries := by
      ext i; have ha1 := congrArg (coeff i) (mk_prodMatrixInv_col_succ D 0)
      rw [coeff_mk, pow_zero, one_mul] at ha1
      rw [coeff_mk, sigmaInv_sub_hessMul_prodMatrixInv_apply, RiordanArray.entry_def,
        sigmaInvArray_g, pow_zero, mul_one, ha1]
      dsimp [c0]; simp only [map_add, map_sub, coeff_mk, RiordanArray.coeff_aSeries]
    have hmul_Q := shift_f_mul_mk_prodMatrixInv_col_zero (prodArrayD D)
    change shift (prodArrayD D).f * cQ = _ at hmul_Q; rw [hcu] at hmul_Q
    have hmul_D := shift_f_mul_mk_prodMatrixInv_col_zero D; change shift D.f * c0 = _ at hmul_D
    have hc0D : constantCoeff (1 - ((D.isUnit_constantCoeff_g.unit⁻¹ : Rˣ) : R) • D.g) = 0 := by
      rw [map_sub, map_one, constantCoeff_smul, smul_eq_mul, ← constantCoeff_inv_g_eq_unit_inv,
        constantCoeff_inv_g_mul, sub_self]
    have hc0Q : constantCoeff
        (1 - ((D.isUnit_constantCoeff_g.unit⁻¹ : Rˣ) : R) • (prodArrayD D).g) = 0 := by
      rw [map_sub, map_one, constantCoeff_smul, smul_eq_mul, hcQ, ← constantCoeff_inv_g_eq_unit_inv,
        constantCoeff_inv_g_mul, sub_self]
    have h1 : (1 - X) * (1 - D.f) * (X * (shift (prodArrayD D).f * cQ)) = X * (shift D.f * cQ) := by
      rw [← mul_assoc X, X_mul_shift_of_constantCoeff_zero (prodArrayD D).constantCoeff_f,
        show (1 - X) * (1 - D.f) * ((prodArrayD D).f * cQ) =
          ((1 - X) * (1 - D.f) * (prodArrayD D).f) * cQ by ring, hQf]
      conv_lhs => lhs; rw [← X_mul_shift_of_constantCoeff_zero D.constantCoeff_f]
      ring
    have h2 : (1 - X) * (1 - D.f) * (X * (shift (prodArrayD D).f * cQ)) =
        (1 - X) * (1 - D.f) - ((D.isUnit_constantCoeff_g.unit⁻¹ : Rˣ) : R) • D.g := by
      rw [hmul_Q, X_mul_shift_of_constantCoeff_zero hc0Q, mul_sub, mul_one, smul_eq_C_mul,
        smul_eq_C_mul, mul_left_comm ((1 - X) * (1 - D.f)), hQg]
    have h3 : X * (shift D.f * (c0 - (D⁻¹).aSeries - (1 - X))) =
        (1 - X) * (1 - D.f) - ((D.isUnit_constantCoeff_g.unit⁻¹ : Rˣ) : R) • D.g := by
      rw [show X * (shift D.f * (c0 - (D⁻¹).aSeries - (1 - X))) = X * (shift D.f * c0) -
          X * (shift D.f * (D⁻¹).aSeries) - (1 - X) * (X * shift D.f) by ring, hmul_D,
        X_mul_shift_of_constantCoeff_zero hc0D, shift_f_mul_inv_aSeries,
        X_mul_shift_of_constantCoeff_zero D.constantCoeff_f]; ring
    have hcancel := D.isUnit_shift_f.mul_left_cancel
      (eq_of_X_mul_eq (h1.symm.trans (h2.trans h3.symm)))
    change _ = -cQ; rw [hB0, hcancel]; ring
  have hmain : (sigmaInvArray R).toMatrix - hessMul (prodMatrixInv D) (sigmaInvArray R).toMatrix =
      -prodMatrixInv (prodArrayD D) := by
    ext i k; cases k with
    | zero => simpa using congrArg (coeff i) hcol0
    | succ k => simpa using congrArg (coeff i) (hcol_succ k)
  have hparity : -prodMatrixInv (prodArrayD D) =
      prodMatrix ((prodArrayD D * parityArray R)⁻¹) :=
    (prodMatrixInv_mul_parityArray (prodArrayD D)).symm.trans (prodMatrixInv_eq_prodMatrix_inv _)
  refine ⟨hmain.trans (congrArg Neg.neg (prodMatrixInv_eq_prodMatrix_inv (prodArrayD D))), ?_, ?_⟩
  · exact hmain.trans hparity
  · rw [(fourFoldProd_eq_sub D).1]
    exact hmain.trans hparity

end FourFoldAndErratumTwo

end Papers.arxiv_2108_13537
