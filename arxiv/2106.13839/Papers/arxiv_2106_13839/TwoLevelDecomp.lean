module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Miguel Arrazola, Olivia Di Matteo,
   Nicolás Quesada, Soran Jahangiri, Alain Delgado, Nathan Killoran, "Universal quantum circuits
   for quantum chemistry", arXiv:2106.13839, https://arxiv.org/abs/2106.13839, DOI:
   https://doi.org/10.22331/q-2022-06-20-742. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-level unitary operators and constructive `U(d)` decomposition

This module defines two-level unitary transformations acting as an arbitrary `2 × 2` unitary on
a coordinate plane `span{|x⟩, |y⟩}` while fixing all other basis states, and proves the
constructive Reck / Nielsen–Chuang decomposition of any `V ∈ U(ι)` (`2 ≤ |ι|`) into a finite
product of two-level unitaries (used in Section 3.1 of Arrazola et al., `arXiv:2106.13839`).

## Main definitions

* `Papers.arxiv_2106_13839.twoLevelUnitary`: embeds `U ∈ U(Bool)` into `U(ι)` on the
  two-dimensional subspace spanned by `|x⟩` and `|y⟩` (`x ≠ y`).
* `Papers.arxiv_2106_13839.IsTwoLevelUnitary`: predicate characterizing two-level unitaries.
* `Papers.arxiv_2106_13839.diagUnitary2`: diagonal `2 × 2` unitary `diag(z, w)` for unit-modulus
  complex numbers `z, w`.
* `Papers.arxiv_2106_13839.elimUnitary2`: explicit `2 × 2` unitary mapping `(a, b) ↦ (r, 0)`.

## Main results

* `Papers.arxiv_2106_13839.twoLevelUnitary_eval_ket_left`,
  `Papers.arxiv_2106_13839.twoLevelUnitary_eval_ket_right`,
  `Papers.arxiv_2106_13839.twoLevelUnitary_eval_ket_other`: basis-state action of a two-level
  unitary.
* `Papers.arxiv_2106_13839.twoLevelUnitary_mul`,
  `Papers.arxiv_2106_13839.twoLevelUnitary_inv`: group-homomorphism properties.
* `Papers.arxiv_2106_13839.exists_prod_twoLevelUnitary`: every unitary matrix on a finite index
  type `ι` of cardinality `≥ 2` is a finite product of two-level unitaries.
-/

public section

namespace Papers.arxiv_2106_13839

open Matrix Finset Cslib.Quantum

/-! ### Two-level unitaries -/

/-- The **two-level unitary** acting as `U ∈ U(Bool)` on the subspace `span{|x⟩, |y⟩}` (with
`false` indexing `|x⟩` and `true` indexing `|y⟩`) and as the identity on all other basis states. -/
noncomputable def twoLevelUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι) (hxy : x ≠ y) (U : unitaryGroup Bool ℂ) : unitaryGroup ι ℂ :=
  ⟨Matrix.of fun a b ↦
      if a = x then
        if b = x then (U : Matrix Bool Bool ℂ) false false
        else if b = y then (U : Matrix Bool Bool ℂ) false true
        else 0
      else if a = y then
        if b = x then (U : Matrix Bool Bool ℂ) true false
        else if b = y then (U : Matrix Bool Bool ℂ) true true
        else 0
      else if a = b then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU := Matrix.mem_unitaryGroup_iff.mp U.2
    have hU_entry (p q : Bool) :
        (U : Matrix Bool Bool ℂ) p false * star ((U : Matrix Bool Bool ℂ) q false) +
          (U : Matrix Bool Bool ℂ) p true * star ((U : Matrix Bool Bool ℂ) q true) =
          if p = q then 1 else 0 := by
      have h := congrFun (congrFun hU p) q
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool] at h
      simpa [Matrix.star_apply, add_comm] using h
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    by_cases hax : a = x
    · subst a
      have hsum : ∑ z : ι,
          (if z = x then (U : Matrix Bool Bool ℂ) false false
            else if z = y then (U : Matrix Bool Bool ℂ) false true else 0) *
          star (if b = x then
              if z = x then (U : Matrix Bool Bool ℂ) false false
              else if z = y then (U : Matrix Bool Bool ℂ) false true else 0
            else if b = y then
              if z = x then (U : Matrix Bool Bool ℂ) true false
              else if z = y then (U : Matrix Bool Bool ℂ) true true else 0
            else if b = z then 1 else 0) =
          (U : Matrix Bool Bool ℂ) false false *
            star (if b = x then (U : Matrix Bool Bool ℂ) false false
              else if b = y then (U : Matrix Bool Bool ℂ) true false
              else if b = x then 1 else 0) +
          (U : Matrix Bool Bool ℂ) false true *
            star (if b = x then (U : Matrix Bool Bool ℂ) false true
              else if b = y then (U : Matrix Bool Bool ℂ) true true
              else if b = y then 1 else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset ι))]
        · rw [Finset.sum_pair hxy]
          simp [hxy.symm]
        · intro z _ hz
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          simp [hz.1, hz.2]
      simp only [↓reduceIte]
      rw [hsum]
      by_cases hbx : b = x
      · subst b
        simpa [hxy] using hU_entry false false
      · by_cases hby : b = y
        · subst b
          simpa [hxy, hxy.symm] using hU_entry false true
        · simp [hbx, hby, Ne.symm hbx]
    · by_cases hay : a = y
      · subst a
        have hsum : ∑ z : ι,
            (if z = x then (U : Matrix Bool Bool ℂ) true false
              else if z = y then (U : Matrix Bool Bool ℂ) true true else 0) *
            star (if b = x then
                if z = x then (U : Matrix Bool Bool ℂ) false false
                else if z = y then (U : Matrix Bool Bool ℂ) false true else 0
              else if b = y then
                if z = x then (U : Matrix Bool Bool ℂ) true false
                else if z = y then (U : Matrix Bool Bool ℂ) true true else 0
              else if b = z then 1 else 0) =
            (U : Matrix Bool Bool ℂ) true false *
              star (if b = x then (U : Matrix Bool Bool ℂ) false false
                else if b = y then (U : Matrix Bool Bool ℂ) true false
                else if b = x then 1 else 0) +
            (U : Matrix Bool Bool ℂ) true true *
              star (if b = x then (U : Matrix Bool Bool ℂ) false true
                else if b = y then (U : Matrix Bool Bool ℂ) true true
                else if b = y then 1 else 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset ι))]
          · rw [Finset.sum_pair hxy]
            simp [hxy.symm]
          · intro z _ hz
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            simp [hz.1, hz.2]
        simp only [hxy.symm, ↓reduceIte]
        rw [hsum]
        by_cases hbx : b = x
        · subst b
          simpa [hxy, hxy.symm] using hU_entry true false
        · by_cases hby : b = y
          · subst b
            simpa [hxy, hxy.symm] using hU_entry true true
          · simp [hbx, hby, Ne.symm hby]
      · simp only [hax, hay, ↓reduceIte]
        rw [Finset.sum_eq_single a]
        · by_cases hbx : b = x
          · subst b; simp [hax, hay]
          · by_cases hby : b = y
            · subst b; simp [hax, hay]
            · by_cases hab : a = b
              · subst hab; simp [hbx, hby]
              · simp [hbx, hby, hab, Ne.symm hab]
        · intro z _ hza
          simp [Ne.symm hza]
        · intro h; exact absurd (Finset.mem_univ a) h⟩

/-- Matrix entries of `twoLevelUnitary x y hxy U`. -/
theorem twoLevelUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι) (hxy : x ≠ y) (U : unitaryGroup Bool ℂ) (a b : ι) :
    (twoLevelUnitary x y hxy U : Matrix ι ι ℂ) a b =
      if a = x then
        if b = x then (U : Matrix Bool Bool ℂ) false false
        else if b = y then (U : Matrix Bool Bool ℂ) false true
        else 0
      else if a = y then
        if b = x then (U : Matrix Bool Bool ℂ) true false
        else if b = y then (U : Matrix Bool Bool ℂ) true true
        else 0
      else if a = b then 1 else 0 := by
  rfl

/-- `twoLevelUnitary x y hxy 1 = 1`. -/
@[simp] theorem twoLevelUnitary_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι) (hxy : x ≠ y) :
    twoLevelUnitary x y hxy 1 = 1 := by
  apply Subtype.ext
  ext a b
  change (twoLevelUnitary x y hxy 1).1 a b = (1 : Matrix ι ι ℂ) a b
  rw [twoLevelUnitary_apply, Matrix.one_apply]
  by_cases hax : a = x
  · subst a
    by_cases hbx : b = x
    · subst b; simp
    · by_cases hby : b = y
      · subst b; simp [hxy, hxy.symm]
      · simp [hbx, hby, Ne.symm hbx]
  · by_cases hay : a = y
    · subst a
      by_cases hbx : b = x
      · subst b; simp [hxy.symm]
      · by_cases hby : b = y
        · subst b; simp [hxy.symm]
        · simp [hbx, hby, Ne.symm hby]
    · simp [hax, hay]

/-- `twoLevelUnitary x y hxy` is a group homomorphism from `U(Bool)` to `U(ι)`. -/
theorem twoLevelUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι) (hxy : x ≠ y) (U V : unitaryGroup Bool ℂ) :
    twoLevelUnitary x y hxy U * twoLevelUnitary x y hxy V =
      twoLevelUnitary x y hxy (U * V) := by
  apply Subtype.ext
  ext a b
  rw [Submonoid.coe_mul, Matrix.mul_apply, twoLevelUnitary_apply]
  by_cases hax : a = x
  · subst a
    have hsum : ∑ z : ι,
        (twoLevelUnitary x y hxy U : Matrix ι ι ℂ) x z *
          (twoLevelUnitary x y hxy V : Matrix ι ι ℂ) z b =
        (twoLevelUnitary x y hxy U : Matrix ι ι ℂ) x x *
            (twoLevelUnitary x y hxy V : Matrix ι ι ℂ) x b +
          (twoLevelUnitary x y hxy U : Matrix ι ι ℂ) x y *
            (twoLevelUnitary x y hxy V : Matrix ι ι ℂ) y b := by
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset ι))]
      · exact Finset.sum_pair hxy
      · intro z _ hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp [twoLevelUnitary_apply, hz.1, hz.2]
    rw [hsum]
    by_cases hbx : b = x
    · subst b
      simp [twoLevelUnitary_apply, hxy.symm, Submonoid.coe_mul, Matrix.mul_apply, add_comm]
    · by_cases hby : b = y
      · subst b
        simp [twoLevelUnitary_apply, hxy.symm, Submonoid.coe_mul, Matrix.mul_apply, add_comm]
      · simp [twoLevelUnitary_apply, hxy.symm, hbx, hby]
  · by_cases hay : a = y
    · subst a
      have hsum : ∑ z : ι,
          (twoLevelUnitary x y hxy U : Matrix ι ι ℂ) y z *
            (twoLevelUnitary x y hxy V : Matrix ι ι ℂ) z b =
          (twoLevelUnitary x y hxy U : Matrix ι ι ℂ) y x *
              (twoLevelUnitary x y hxy V : Matrix ι ι ℂ) x b +
            (twoLevelUnitary x y hxy U : Matrix ι ι ℂ) y y *
              (twoLevelUnitary x y hxy V : Matrix ι ι ℂ) y b := by
        rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset ι))]
        · exact Finset.sum_pair hxy
        · intro z _ hz
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          simp [twoLevelUnitary_apply, hz.1, hz.2, hxy.symm]
      rw [hsum]
      by_cases hbx : b = x
      · subst b
        simp [twoLevelUnitary_apply, hxy.symm, Submonoid.coe_mul, Matrix.mul_apply, add_comm]
      · by_cases hby : b = y
        · subst b
          simp [twoLevelUnitary_apply, hxy.symm, Submonoid.coe_mul, Matrix.mul_apply, add_comm]
        · simp [twoLevelUnitary_apply, hxy.symm, hbx, hby]
    · rw [Finset.sum_eq_single a]
      · simp [twoLevelUnitary_apply, hax, hay]
      · intro z _ hza
        simp [twoLevelUnitary_apply, hax, hay, Ne.symm hza]
      · intro h; exact absurd (Finset.mem_univ a) h

/-- The inverse of a two-level unitary is the two-level unitary of the inverse `2 × 2` matrix. -/
theorem twoLevelUnitary_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι) (hxy : x ≠ y) (U : unitaryGroup Bool ℂ) :
    (twoLevelUnitary x y hxy U)⁻¹ = twoLevelUnitary x y hxy U⁻¹ := by
  symm
  rw [eq_inv_iff_mul_eq_one, twoLevelUnitary_mul, inv_mul_cancel, twoLevelUnitary_one]

/-- Action of `twoLevelUnitary x y hxy U` on `|x⟩`. -/
theorem twoLevelUnitary_eval_ket_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι) (hxy : x ≠ y) (U : unitaryGroup Bool ℂ) :
    unitaryEquiv (twoLevelUnitary x y hxy U) (ket x) =
      (U : Matrix Bool Bool ℂ) false false • ket x +
        (U : Matrix Bool Bool ℂ) true false • ket y := by
  ext z
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, twoLevelUnitary_apply]
  by_cases hzx : z = x
  · subst hzx; simp [hxy]
  · by_cases hzy : z = y
    · subst hzy; simp [hxy.symm]
    · simp [hzx, hzy]

/-- Action of `twoLevelUnitary x y hxy U` on `|y⟩`. -/
theorem twoLevelUnitary_eval_ket_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι) (hxy : x ≠ y) (U : unitaryGroup Bool ℂ) :
    unitaryEquiv (twoLevelUnitary x y hxy U) (ket y) =
      (U : Matrix Bool Bool ℂ) false true • ket x +
        (U : Matrix Bool Bool ℂ) true true • ket y := by
  ext z
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, twoLevelUnitary_apply]
  by_cases hzx : z = x
  · subst z; simp [hxy, hxy.symm]
  · by_cases hzy : z = y
    · subst z; simp [hxy.symm]
    · simp [hzx, hzy]

/-- `twoLevelUnitary x y hxy U` fixes every basis state `|z⟩` with `z ≠ x` and `z ≠ y`. -/
theorem twoLevelUnitary_eval_ket_other {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι) (hxy : x ≠ y) (U : unitaryGroup Bool ℂ) {z : ι} (hzx : z ≠ x) (hzy : z ≠ y) :
    unitaryEquiv (twoLevelUnitary x y hxy U) (ket z) = ket z := by
  ext w
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, twoLevelUnitary_apply]
  by_cases hwx : w = x
  · subst w; simp [hzx, hzy, hzx.symm]
  · by_cases hwy : w = y
    · subst w; simp [hzx, hzy, hzy.symm]
    · simp [hwx, hwy]

/-- A unitary matrix `T ∈ U(ι)` is a **two-level unitary** if it acts non-trivially on at most
two coordinate basis states. -/
def IsTwoLevelUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (T : unitaryGroup ι ℂ) : Prop :=
  ∃ (x y : ι) (hxy : x ≠ y) (U : unitaryGroup Bool ℂ), T = twoLevelUnitary x y hxy U

/-- Characterization of `IsTwoLevelUnitary`. -/
theorem isTwoLevelUnitary_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (T : unitaryGroup ι ℂ) :
    IsTwoLevelUnitary T ↔
      ∃ (x y : ι) (hxy : x ≠ y) (U : unitaryGroup Bool ℂ), T = twoLevelUnitary x y hxy U := by
  rfl

/-- The inverse of a two-level unitary is a two-level unitary. -/
theorem IsTwoLevelUnitary.inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : unitaryGroup ι ℂ} (hT : IsTwoLevelUnitary T) : IsTwoLevelUnitary T⁻¹ := by
  obtain ⟨x, y, hxy, U, rfl⟩ := hT
  exact ⟨x, y, hxy, U⁻¹, twoLevelUnitary_inv x y hxy U⟩

/-- Reindexing a two-level unitary along a bijection `e : ι ≃ κ` preserves being two-level. -/
theorem twoLevelUnitary_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (x y : κ) (hxy : x ≠ y) (U : unitaryGroup Bool ℂ) :
    (⟨(twoLevelUnitary x y hxy U : Matrix κ κ ℂ).submatrix e e,
        submatrix_equiv_mem_unitary.mpr (twoLevelUnitary x y hxy U).2⟩ : unitaryGroup ι ℂ) =
      twoLevelUnitary (e.symm x) (e.symm y) (fun h ↦ hxy (e.symm.injective h)) U := by
  apply Subtype.ext
  ext a b
  simp only [Matrix.submatrix_apply, twoLevelUnitary_apply]
  have hx : e a = x ↔ a = e.symm x := e.eq_symm_apply.symm
  have hy : e a = y ↔ a = e.symm y := e.eq_symm_apply.symm
  have hbx : e b = x ↔ b = e.symm x := e.eq_symm_apply.symm
  have hby : e b = y ↔ b = e.symm y := e.eq_symm_apply.symm
  have hab : e a = e b ↔ a = b := e.injective.eq_iff
  simp only [hx, hy, hbx, hby, hab]

/-! ### Elementary `2 × 2` unitaries for column elimination -/

/-- A diagonal `2 × 2` unitary matrix `diag(z, w)` for unit-modulus complex scalars `z, w`. -/
noncomputable def diagUnitary2 (z w : ℂ) (hz : z * star z = 1) (hw : w * star w = 1) :
    unitaryGroup Bool ℂ :=
  ⟨Matrix.diagonal (fun b : Bool ↦ if b then w else z), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply]
    · simpa [Complex.star_def] using hz
    · simpa [Complex.star_def] using hw⟩

/-- Entries of `diagUnitary2 z w hz hw`. -/
theorem diagUnitary2_apply (z w : ℂ) (hz : z * star z = 1) (hw : w * star w = 1) (a b : Bool) :
    (diagUnitary2 z w hz hw : Matrix Bool Bool ℂ) a b =
      if a = b then (if a then w else z) else 0 := by
  simp [diagUnitary2, Matrix.diagonal_apply]

/-- Explicit `2 × 2` unitary matrix `elimUnitary2 a b` mapping the column vector `(a, b)ᵀ` to
`(√(‖a‖² + ‖b‖²), 0)ᵀ`. -/
noncomputable def elimUnitary2 (a b : ℂ) : unitaryGroup Bool ℂ :=
  let r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  if hr : r = 0 then 1
  else
    let u : ℂ := star a / (r : ℂ)
    let v : ℂ := star b / (r : ℂ)
    ⟨Matrix.of fun p q ↦
      match p, q with
      | false, false => u
      | false, true => v
      | true, false => -star v
      | true, true => star u, by
      have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      have hsq : (r : ℂ) * (r : ℂ) = (starRingEnd ℂ) a * a + (starRingEnd ℂ) b * b := by
        have hnn : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by positivity
        have hreal : r * r = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.mul_self_sqrt hnn
        have hcast : ((r * r : ℝ) : ℂ) = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) :=
          congrArg ((↑) : ℝ → ℂ) hreal
        rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow,
          ← Complex.mul_conj', ← Complex.mul_conj'] at hcast
        simpa [mul_comm] using hcast
      have hnorm : u * star u + v * star v = 1 := by
        simp only [u, v, map_div₀, Complex.star_def, Complex.conj_ofReal,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
        calc (starRingEnd ℂ) a / (r : ℂ) * (a / (r : ℂ)) +
              (starRingEnd ℂ) b / (r : ℂ) * (b / (r : ℂ))
            = ((starRingEnd ℂ) a * a + (starRingEnd ℂ) b * b) / ((r : ℂ) * (r : ℂ)) := by
                field_simp [hr_ne]
          _ = 1 := by rw [← hsq, div_self (mul_ne_zero hr_ne hr_ne)]
      rw [Matrix.mem_unitaryGroup_iff]
      ext p q
      cases p <;> cases q <;>
        simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.of_apply,
          Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, star_neg,
          star_star]
      · simpa [add_comm] using hnorm
      · ring
      · ring
      · have hnorm' : star u * u + star v * v = 1 := by
          simpa [mul_comm] using hnorm
        linear_combination hnorm'⟩

/-- The second coordinate of `elimUnitary2 a b *ᵥ (a, b)` vanishes for all `a, b : ℂ`. -/
theorem elimUnitary2_zero_second (a b : ℂ) :
    (elimUnitary2 a b : Matrix Bool Bool ℂ) true false * a +
      (elimUnitary2 a b : Matrix Bool Bool ℂ) true true * b = 0 := by
  unfold elimUnitary2
  dsimp only
  split_ifs with hr
  · have hsum : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0 := by
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 by positivity)
      rw [hr, zero_pow two_ne_zero] at hsq
      exact hsq.symm
    have hb : b = 0 := by
      have : ‖b‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    simp [hb]
  · simp only [Matrix.of_apply, map_div₀, Complex.star_def, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring

/-! ### Constructive decomposition of `U(ι)` into two-level unitaries -/

/-- Zeroing entries `1, ..., m` of column `0` of a unitary matrix on `Fin (d + 2)` by left
multiplication with a list of two-level unitaries. -/
private theorem elim_first_col_prefix {d : ℕ} (W : unitaryGroup (Fin (d + 2)) ℂ) :
    ∀ (m : ℕ), m ≤ d + 1 →
      ∃ L : List (unitaryGroup (Fin (d + 2)) ℂ),
        (∀ T ∈ L, IsTwoLevelUnitary T) ∧
        ∀ j : Fin (d + 2), 0 < j.val → j.val ≤ m →
          ((L.prod * W : unitaryGroup (Fin (d + 2)) ℂ) :
            Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) j (0 : Fin (d + 2)) = 0 := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨[], by simp, fun j hj hle ↦ by omega⟩
  | succ m ih =>
    intro hm
    obtain ⟨L, hL, hzero⟩ := ih (Nat.le_of_succ_le hm)
    let j0 : Fin (d + 2) := ⟨m + 1, by omega⟩
    have hj0_ne : (0 : Fin (d + 2)) ≠ j0 := by
      intro h
      have := congrArg Fin.val h
      simp [j0] at this
    let M : unitaryGroup (Fin (d + 2)) ℂ := L.prod * W
    let a : ℂ := M.1 0 0
    let b : ℂ := M.1 j0 0
    let T : unitaryGroup (Fin (d + 2)) ℂ :=
      twoLevelUnitary (0 : Fin (d + 2)) j0 hj0_ne (elimUnitary2 a b)
    refine ⟨T :: L, ?_, ?_⟩
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hmem
      · exact ⟨0, j0, hj0_ne, elimUnitary2 a b, rfl⟩
      · exact hL X hmem
    · intro j hj_pos hj_le
      have hmul : ((T :: L).prod * W : unitaryGroup (Fin (d + 2)) ℂ) = T * M := by
        simp [List.prod_cons, M, mul_assoc]
      rw [hmul, Submonoid.coe_mul, Matrix.mul_apply]
      by_cases hjj0 : j = j0
      · subst hjj0
        have hsum : ∑ k : Fin (d + 2),
            T.1 j0 k * M.1 k 0 =
            T.1 j0 0 * M.1 0 0 + T.1 j0 j0 * M.1 j0 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({0, j0} : Finset (Fin (d + 2))))]
          · exact Finset.sum_pair hj0_ne
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [T, twoLevelUnitary_apply, hj0_ne.symm, hk.1, hk.2]
        rw [hsum]
        simp only [T, twoLevelUnitary_apply, hj0_ne.symm, ↓reduceIte, a, b]
        exact elimUnitary2_zero_second _ _
      · have hj_ne0 : j ≠ 0 := fun h ↦ by simp [h] at hj_pos
        have hj_lt : j.val ≤ m := by
          have : j.val ≠ m + 1 := fun h ↦ hjj0 (Fin.ext h)
          omega
        rw [Finset.sum_eq_single j]
        · simp [T, twoLevelUnitary_apply, hj_ne0, hjj0, M, hzero j hj_pos hj_lt]
        · intro k _ hkj
          simp [T, twoLevelUnitary_apply, hj_ne0, hjj0, Ne.symm hkj]
        · intro h; exact absurd (Finset.mem_univ j) h

/-- Constructive decomposition of any unitary on `Fin (d + 2)` into a finite product of two-level
unitaries. -/
private theorem exists_prod_twoLevelUnitary_fin :
    ∀ (d : ℕ) (V : unitaryGroup (Fin (d + 2)) ℂ),
      ∃ L : List (unitaryGroup (Fin (d + 2)) ℂ),
        (∀ T ∈ L, IsTwoLevelUnitary T) ∧ L.prod = V := by
  intro d
  induction d with
  | zero =>
    intro V
    let e : Bool ≃ Fin 2 :=
      { toFun := fun b ↦ if b then 1 else 0
        invFun := fun i ↦ decide (i = 1)
        left_inv := fun b ↦ by cases b <;> decide
        right_inv := fun i ↦ by fin_cases i <;> decide }
    let U : unitaryGroup Bool ℂ :=
      ⟨(V : Matrix (Fin 2) (Fin 2) ℂ).submatrix e e, submatrix_equiv_mem_unitary.mpr V.2⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    refine ⟨[twoLevelUnitary 0 1 h01 U], ?_, ?_⟩
    · intro T hT
      rw [List.mem_singleton.mp hT]
      exact ⟨0, 1, h01, U, rfl⟩
    · rw [List.prod_singleton]
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoLevelUnitary_apply, U, e]
  | succ d ih =>
    intro V
    obtain ⟨L₀, hL₀, hcol⟩ := elim_first_col_prefix V (d + 2) le_rfl
    let M : unitaryGroup (Fin (d + 3)) ℂ := L₀.prod * V
    have hM_col : ∀ j : Fin (d + 3), j ≠ 0 → M.1 j 0 = 0 := by
      intro j hj
      exact hcol j (Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))) (Nat.le_of_lt_succ j.isLt)
    have hM00_unit : M.1 0 0 * star (M.1 0 0) = 1 := by
      have hU := Matrix.mem_unitaryGroup_iff'.mp M.2
      have h00 := congrFun (congrFun hU 0) 0
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
      rw [Finset.sum_eq_single (0 : Fin (d + 3))] at h00
      · simpa [Matrix.star_apply, mul_comm] using h00
      · intro j _ hj
        simp [hM_col j hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hM_row : ∀ k : Fin (d + 3), k ≠ 0 → M.1 0 k = 0 := by
      have hU := Matrix.mem_unitaryGroup_iff.mp M.2
      have h00 := congrFun (congrFun hU 0) 0
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
      have hnorm : ∑ k : Fin (d + 3), ‖M.1 0 k‖ ^ 2 = 1 := by
        have hcast : ((∑ k : Fin (d + 3), ‖M.1 0 k‖ ^ 2 : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_sum]
          convert h00 using 2 with k
          rw [Complex.ofReal_pow, Matrix.star_apply, ← Complex.mul_conj', Complex.star_def]
        exact Complex.ofReal_injective (by simpa using hcast)
      have h0norm : ‖M.1 0 0‖ ^ 2 = 1 := by
        have hcast : ((‖M.1 0 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_pow, ← Complex.mul_conj']
          simpa [Complex.star_def] using hM00_unit
        exact Complex.ofReal_injective (by simpa using hcast)
      have hrest : ∑ k ∈ (Finset.univ : Finset (Fin (d + 3))).erase 0,
          ‖M.1 0 k‖ ^ 2 = 0 := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 3)))
          (fun k ↦ ‖M.1 0 k‖ ^ 2) (Finset.mem_univ 0)
        linarith
      intro k hk
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrest k
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have h01 : (0 : Fin (d + 3)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    have hstar_unit : star (M.1 0 0) * star (star (M.1 0 0)) = 1 := by
      simpa [mul_comm] using hM00_unit
    let P : unitaryGroup (Fin (d + 3)) ℂ :=
      twoLevelUnitary 0 1 h01 (diagUnitary2 (star (M.1 0 0)) 1 hstar_unit (by simp))
    let M' : unitaryGroup (Fin (d + 3)) ℂ := P * M
    have hM'00 : M'.1 0 0 = 1 := by
      rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp only [P, twoLevelUnitary_apply, diagUnitary2_apply, ↓reduceIte, Bool.false_eq_true]
        simpa [mul_comm] using hM00_unit
      · intro k _ hk; simp [hM_col k hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hM'_col : ∀ j : Fin (d + 3), j ≠ 0 → M'.1 j 0 = 0 := by
      intro j hj
      rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [P, twoLevelUnitary_apply, diagUnitary2_apply, hj]
      · intro k _ hk; simp [hM_col k hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hM'_row : ∀ k : Fin (d + 3), k ≠ 0 → M'.1 0 k = 0 := by
      intro k hk
      rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [hM_row k hk]
      · intro j _ hj
        simp [P, twoLevelUnitary_apply, diagUnitary2_apply, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    let Msub : unitaryGroup (Fin (d + 2)) ℂ :=
      ⟨Matrix.of fun i j ↦ M'.1 i.succ j.succ, by
        rw [Matrix.mem_unitaryGroup_iff]
        have hU := Matrix.mem_unitaryGroup_iff.mp M'.2
        ext i j
        have hij := congrFun (congrFun hU i.succ) j.succ
        rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] at hij
        rw [hM'_col i.succ (Fin.succ_ne_zero i), zero_mul, zero_add] at hij
        simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using hij⟩
    obtain ⟨Lsub, hLsub, hLsub_prod⟩ := ih Msub
    let liftMat : unitaryGroup (Fin (d + 2)) ℂ →* unitaryGroup (Fin (d + 3)) ℂ :=
      { toFun := fun A ↦
          ⟨Matrix.of fun i j ↦
              Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
                (fun i' ↦ Fin.cases 0 (fun j' ↦ (A : Matrix _ _ ℂ) i' j') j) i, by
            rw [Matrix.mem_unitaryGroup_iff]
            have hA := Matrix.mem_unitaryGroup_iff.mp A.2
            ext i j
            rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simp [Matrix.star_apply]
            · simp [Matrix.star_apply, (Fin.succ_ne_zero _).symm]
            · simp [Matrix.star_apply]
            · have hij := congrFun (congrFun hA i') j'
              simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using hij⟩
        map_one' := by
          apply Subtype.ext; ext i j
          refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp
          · simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm]
          · simp
          · simp [Matrix.one_apply]
        map_mul' := fun A B ↦ by
          apply Subtype.ext; ext i j
          let f (X : unitaryGroup (Fin (d + 2)) ℂ) :
              Matrix (Fin (d + 3)) (Fin (d + 3)) ℂ :=
            Matrix.of fun i j ↦ Fin.cases (Fin.cases (1 : ℂ) (fun _ ↦ 0) j)
              (fun i' ↦ Fin.cases (0 : ℂ) (fun j' ↦ X.1 i' j') j) i
          change f (A * B) i j = (f A * f B) i j
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
            simp [f, Submonoid.coe_mul, Matrix.mul_apply] }
    have hlift_tl : ∀ T : unitaryGroup (Fin (d + 2)) ℂ,
        IsTwoLevelUnitary T → IsTwoLevelUnitary (liftMat T) := by
      rintro T ⟨x, y, hxy, U, rfl⟩
      refine ⟨x.succ, y.succ, fun h ↦ hxy (Fin.succ_injective _ h), U, ?_⟩
      apply Subtype.ext; ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [liftMat, twoLevelUnitary_apply, (Fin.succ_ne_zero _).symm]
      · simp [liftMat, twoLevelUnitary_apply, (Fin.succ_ne_zero _).symm]
      · simp [liftMat, twoLevelUnitary_apply, (Fin.succ_ne_zero _).symm]
      · simp [liftMat, twoLevelUnitary_apply]
    have hM'_eq : liftMat Msub = M' := by
      apply Subtype.ext; ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [liftMat, hM'00]
      · simp [liftMat, hM'_row j'.succ (Fin.succ_ne_zero j')]
      · simp [liftMat, hM'_col i'.succ (Fin.succ_ne_zero i')]
      · simp [liftMat, Msub]
    let Lfinal : List (unitaryGroup (Fin (d + 3)) ℂ) :=
      (L₀.reverse.map (·⁻¹)) ++ [P⁻¹] ++ Lsub.map liftMat
    refine ⟨Lfinal, ?_, ?_⟩
    · intro T hT
      simp only [Lfinal, List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hT
      rcases hT with (⟨S, hS, rfl⟩ | rfl) | ⟨S, hS, rfl⟩
      · exact (hL₀ S hS).inv
      · exact IsTwoLevelUnitary.inv ⟨0, 1, h01, _, rfl⟩
      · exact hlift_tl S (hLsub S hS)
    · have hinv : (L₀.reverse.map (·⁻¹)).prod * L₀.prod = 1 := by
        clear hL₀ hcol M hM_col hM00_unit hM_row hstar_unit P M' hM'00 hM'_col hM'_row Msub
          Lsub hLsub hLsub_prod liftMat hlift_tl hM'_eq Lfinal
        induction L₀ with
        | nil => simp
        | cons g gs ihg =>
          simp only [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
            List.prod_cons, List.prod_nil, mul_one]
          calc (gs.reverse.map (·⁻¹)).prod * g⁻¹ * (g * gs.prod)
              = (gs.reverse.map (·⁻¹)).prod * (g⁻¹ * g) * gs.prod := by group
            _ = (gs.reverse.map (·⁻¹)).prod * gs.prod := by simp
            _ = 1 := ihg
      have hsub : (Lsub.map liftMat).prod = M' := by
        rw [← map_list_prod liftMat, hLsub_prod, hM'_eq]
      simp only [Lfinal, List.prod_append, List.prod_singleton, hsub]
      calc (L₀.reverse.map (·⁻¹)).prod * P⁻¹ * M'
          = (L₀.reverse.map (·⁻¹)).prod * P⁻¹ * (P * (L₀.prod * V)) := rfl
        _ = ((L₀.reverse.map (·⁻¹)).prod * L₀.prod) * V := by group
        _ = V := by rw [hinv, one_mul]

/-- **Constructive two-level unitary decomposition** (Reck et al. 1994; Nielsen & Chuang 2000;
used in Section 3.1 of `arXiv:2106.13839`): for any finite index type `ι` with `2 ≤ Fintype.card ι`,
every unitary matrix `V ∈ U(ι)` equals a finite product of two-level unitaries. -/
theorem exists_prod_twoLevelUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (V : unitaryGroup ι ℂ) :
    ∃ L : List (unitaryGroup ι ℂ),
      (∀ T ∈ L, IsTwoLevelUnitary T) ∧ L.prod = V := by
  let d : ℕ := Fintype.card ι - 2
  have hd : Fintype.card ι = d + 2 := by omega
  let e : ι ≃ Fin (d + 2) := (Fintype.equivFin ι).trans (finCongr hd)
  let reindex : unitaryGroup (Fin (d + 2)) ℂ →* unitaryGroup ι ℂ :=
    { toFun := fun A ↦
        ⟨(A : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ).submatrix e e,
          submatrix_equiv_mem_unitary.mpr A.2⟩
      map_one' := Subtype.ext (by simp [Matrix.submatrix_one_equiv])
      map_mul' := fun A B ↦ Subtype.ext (by simp [Matrix.submatrix_mul_equiv]) }
  let V' : unitaryGroup (Fin (d + 2)) ℂ :=
    ⟨(V : Matrix ι ι ℂ).submatrix e.symm e.symm, submatrix_equiv_mem_unitary.mpr V.2⟩
  obtain ⟨L, hL, hLprod⟩ := exists_prod_twoLevelUnitary_fin d V'
  refine ⟨L.map reindex, ?_, ?_⟩
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
    obtain ⟨x, y, hxy, U, rfl⟩ := hL S hS
    refine ⟨e.symm x, e.symm y, fun h ↦ hxy (e.symm.injective h), U, ?_⟩
    exact twoLevelUnitary_submatrix e x y hxy U
  · rw [← map_list_prod reindex, hLprod]
    apply Subtype.ext
    ext i j
    simp [reindex, V']

end Papers.arxiv_2106_13839
