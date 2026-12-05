module
/-
Source paper attribution (adapted work):
Bo Yu, Ning Dong, and Qiong Tang, "Existence of The Solution to The Quadratic Bilinear Equation
Arising from A Class of Quadratic Dynamical Systems", arXiv:2107.03847 (v1, 2021),
https://arxiv.org/abs/2107.03847.
Copyright (c) 2021 Bo Yu, Ning Dong, and Qiong Tang. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
Disclaimer of Warranties and Limitation of Liability).
Modifications: This file is an AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.HadamardProduct
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Hadamard Product Definiteness, Loewner Monotonicity, and Order Limits

This module formalizes Lemma 1.4 (``) and the Loewner-order convergence infrastructure
needed in Section 3 of Bo Yu, Ning Dong, and Qiong Tang, *"Existence of The Solution to The
Quadratic Bilinear Equation Arising from A Class of Quadratic Dynamical Systems"*
(`arXiv:2107.03847v1`), strictly inside `Papers.arxiv_2107_03847`:

1. **Hadamard telescoping and congruence monotonicity**: `hadamard_sub_hadamard` and
   `mul_mul_transpose_mono`.
2. **Lemma 1.4 (``), counterexample, and Oppenheim repair**:
   `exists_posSemidef_forall_row_ne_zero_not_posDef_hadamard_fin_two` refuting the unguarded
   second sentence of Lemma 1.4(2), together with `posDef_hadamard_of_posDef_right` and
   `posDef_hadamard_of_posSemidef_right`.
3. **Closedness and monotone convergence in the Loewner partial order**:
   `isClosed_loewner_nonneg` and `tendsto_of_antitone_loewner`, proving via quadratic forms and
   polarization that every Loewner-antitone, lower-bounded sequence of real matrices converges to a
   limit matrix dominating the lower bound.

## Main declarations

- `Papers.arxiv_2107_03847.hadamard_sub_hadamard`,
  `Papers.arxiv_2107_03847.mul_mul_transpose_mono`.
- `Papers.arxiv_2107_03847.exists_posSemidef_forall_row_ne_zero_not_posDef_hadamard_fin_two`,
  `Papers.arxiv_2107_03847.posDef_hadamard_of_posDef_right`,
  `Papers.arxiv_2107_03847.posDef_hadamard_of_posSemidef_right`.
- `Papers.arxiv_2107_03847.isClosed_loewner_nonneg`,
  `Papers.arxiv_2107_03847.tendsto_of_antitone_loewner`.

## Source correspondence

- Section 1, Lemma 1.4 (``, lines 193–199): `Matrix.PosDef.hadamard`,
  `Matrix.PosSemidef.hadamard`, `Matrix.hadamard_nonneg`,
  `exists_posSemidef_forall_row_ne_zero_not_posDef_hadamard_fin_two`,
  `posDef_hadamard_of_posDef_right`, `posDef_hadamard_of_posSemidef_right`.
- Section 3, Theorem 3.1 (``, lines 352–373): `hadamard_sub_hadamard`,
  `mul_mul_transpose_mono`, `isClosed_loewner_nonneg`, `tendsto_of_antitone_loewner`.

## Formalization notes

- In Lemma 1.4(2) (``, lines 197–198 of `arXiv:2107.03847v1`), the second sentence
  states that for symmetric matrices $A \ge 0$ and $B \ge 0$, one has $A \circ B > 0$ whenever $A$
  has no zero row. Without strict positive definiteness of $B$, this is refuted on `Fin 2` by the
  rank-one all-ones matrices $A = B = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$
  (`exists_posSemidef_forall_row_ne_zero_not_posDef_hadamard_fin_two`). Strengthening $B \ge 0$ to
  $B > 0$ yields the classical Oppenheim–Schur strictness criterion formalized in
  `posDef_hadamard_of_posDef_right` (and symmetrically `posDef_hadamard_of_posSemidef_right`).
-/

public section

namespace Papers.arxiv_2107_03847

open Filter Matrix Topology
open scoped Matrix MatrixOrder

/-! ### 1. Hadamard Telescoping, Congruence Monotonicity, and Oppenheim Strictness -/

section HadamardAndOppenheim

/-- Bilinear telescoping identity for the Hadamard product over any ring `R`:
`A₁ ⊙ B₁ - A₂ ⊙ B₂ = (A₁ - A₂) ⊙ B₁ + A₂ ⊙ (B₁ - B₂)`. -/
theorem hadamard_sub_hadamard {R m n : Type*} [Ring R] (A₁ A₂ B₁ B₂ : Matrix m n R) :
    A₁ ⊙ B₁ - A₂ ⊙ B₂ = (A₁ - A₂) ⊙ B₁ + A₂ ⊙ (B₁ - B₂) := by
  ext i j
  change A₁ i j * B₁ i j - A₂ i j * B₂ i j =
    (A₁ i j - A₂ i j) * B₁ i j + A₂ i j * (B₁ i j - B₂ i j)
  rw [sub_mul, mul_sub, sub_add_sub_cancel]

/-- Congruence `X ↦ M * X * Mᵀ` is monotone with respect to the Loewner partial order on real
matrices. -/
theorem mul_mul_transpose_mono {n m : Type*} [Fintype n] {X Y : Matrix n n ℝ}
    (M : Matrix m n ℝ) (hXY : X ≤ Y) :
    M * X * Mᵀ ≤ M * Y * Mᵀ := by
  rw [Matrix.le_iff] at hXY ⊢
  have hsub : M * Y * Mᵀ - M * X * Mᵀ = M * (Y - X) * Mᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have hPsymm : (Y - X).IsSymm := isHermitian_iff_isSymm.mp hXY.isHermitian
  refine ⟨isHermitian_iff_isSymm.mpr ?_, fun x ↦ ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hPsymm.eq, Matrix.mul_assoc]
  · classical
    let M' : Matrix x.support n ℝ := Matrix.of fun i j ↦ M i.1 j
    have hM' : (M' * (Y - X) * M'ᴴ).PosSemidef := hXY.mul_mul_conjTranspose_same M'
    have hq := hM'.dotProduct_mulVec_nonneg (fun i : x.support ↦ x i.1)
    have hsubm : M' * (Y - X) * M'ᴴ = (M * (Y - X) * Mᵀ).submatrix Subtype.val Subtype.val := by
      ext i j
      simp [M', Matrix.mul_apply, conjTranspose_eq_transpose_of_trivial]
    rw [hsubm, star_trivial] at hq
    simpa [dotProduct, mulVec, Finsupp.sum, Finset.mul_sum, mul_assoc,
      ← Finset.sum_attach x.support] using hq

/-- Counterexample on `Fin 2` showing that two positive-semidefinite symmetric matrices `A, B ≥ 0`
can both have no zero rows while their Hadamard product `A ⊙ B` fails to be positive definite:
taking `A = B = [[1, 1], [1, 1]]` gives `A ⊙ B = A`, which is singular. -/
theorem exists_posSemidef_forall_row_ne_zero_not_posDef_hadamard_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosSemidef ∧ B.PosSemidef ∧ (∀ i, A i ≠ 0) ∧ (∀ i, B i ≠ 0) ∧ ¬ (A ⊙ B).PosDef := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  have hJ_eq : J = Matrix.of (1 : Fin 2 → Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hJ_psd : J.PosSemidef := hJ_eq ▸ posSemidef_of_one
  have hJ_row : ∀ i : Fin 2, J i ≠ 0 := by
    intro i h0
    have hval := congrFun h0 0
    fin_cases i <;> simp [J] at hval
  have hJ_not_pd : ¬ (J ⊙ J).PosDef := by
    intro hpd
    have hdet : (J ⊙ J).det = 0 := by
      rw [det_fin_two]
      simp [J]
    exact hpd.det_pos.ne' hdet
  exact ⟨J, J, hJ_psd, hJ_psd, hJ_row, hJ_row, hJ_not_pd⟩

/-- **Oppenheim–Schur strictness (left semidefinite factor)**: if `A` is positive semidefinite with
no zero row and `B` is positive definite, then `A ⊙ B` is positive definite. -/
theorem posDef_hadamard_of_posDef_right {n : Type*} [Finite n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (hrow : ∀ i : n, A i ≠ 0) :
    (A ⊙ B).PosDef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  have hdiag : ∀ i : n, 0 < A i i := fun i ↦ by
    have hne : A i i ≠ 0 := fun h0 ↦ hrow i <| funext fun j ↦
      hA.eq_zero_of_apply_self_eq_zero_left h0
    exact lt_of_le_of_ne hA.diag_nonneg (Ne.symm hne)
  have hdet_pos : 0 < (A ⊙ B).det := by
    calc
      0 < B.det * ∏ i : n, A i i :=
        mul_pos hB.det_pos (Finset.prod_pos fun i _ ↦ hdiag i)
      _ ≤ (B ⊙ A).det := hB.posSemidef.det_mul_prod_diag_le_det_hadamard hA
      _ = (A ⊙ B).det := by rw [hadamard_comm]
  exact (hA.hadamard hB.posSemidef).posDef_iff_det_ne_zero.mpr hdet_pos.ne'

/-- **Oppenheim–Schur strictness (right semidefinite factor)**: if `A` is positive definite and `B`
is positive semidefinite with no zero row, then `A ⊙ B` is positive definite. -/
theorem posDef_hadamard_of_posSemidef_right {n : Type*} [Finite n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosSemidef) (hrow : ∀ i : n, B i ≠ 0) :
    (A ⊙ B).PosDef := by
  rw [hadamard_comm]
  exact posDef_hadamard_of_posDef_right hB hA hrow

end HadamardAndOppenheim

/-! ### 2. Closedness and Monotone Convergence in the Loewner Partial Order -/

section LoewnerConvergence

variable {n : Type*} [Finite n]

/-- The positive semidefinite cone `{P : Matrix n n ℝ | 0 ≤ P}` is closed in `Matrix n n ℝ`. -/
theorem isClosed_loewner_nonneg : IsClosed {P : Matrix n n ℝ | 0 ≤ P} := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  have hsymm : IsClosed {P : Matrix n n ℝ | P.IsSymm} := by
    have heq : {P : Matrix n n ℝ | P.IsSymm} = {P : Matrix n n ℝ | Pᵀ = P} := rfl
    rw [heq]
    exact isClosed_eq (continuous_id.matrix_transpose) continuous_id
  have hquad : IsClosed {P : Matrix n n ℝ | ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (P *ᵥ x)} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun x ↦ ?_
    have hcont : Continuous fun P : Matrix n n ℝ ↦ x ⬝ᵥ (P *ᵥ x) := by
      simp only [dotProduct, mulVec]
      fun_prop
    exact isClosed_le continuous_const hcont
  have hset : {P : Matrix n n ℝ | 0 ≤ P} =
      {P : Matrix n n ℝ | P.IsSymm} ∩ {P : Matrix n n ℝ | ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (P *ᵥ x)} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Matrix.nonneg_iff_posSemidef,
      posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, star_trivial]
  rw [hset]
  exact hsymm.inter hquad

/-- If `X_k → XStar` and `Z ≤ X_k` for all `k` in the Loewner order, then `Z ≤ XStar`. -/
theorem loewner_le_of_tendsto {X : ℕ → Matrix n n ℝ} {Z XStar : Matrix n n ℝ}
    (htend : Tendsto X atTop (𝓝 XStar)) (hZ : ∀ k, Z ≤ X k) :
    Z ≤ XStar := by
  have hlim : Tendsto (fun k ↦ X k - Z) atTop (𝓝 (XStar - Z)) := htend.sub tendsto_const_nhds
  have hmem : ∀ k, X k - Z ∈ {P : Matrix n n ℝ | 0 ≤ P} := fun k ↦ sub_nonneg.mpr (hZ k)
  exact sub_nonneg.mp
    (isClosed_loewner_nonneg.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem))

/-- If `X_k → XStar` and `X_k ≤ U` eventually in the Loewner order, then `XStar ≤ U`. -/
theorem loewner_ge_of_tendsto {X : ℕ → Matrix n n ℝ} {U XStar : Matrix n n ℝ}
    (htend : Tendsto X atTop (𝓝 XStar)) (hU : ∀ᶠ k in atTop, X k ≤ U) :
    XStar ≤ U := by
  have hlim : Tendsto (fun k ↦ U - X k) atTop (𝓝 (U - XStar)) := tendsto_const_nhds.sub htend
  have hmem : ∀ᶠ k in atTop, U - X k ∈ {P : Matrix n n ℝ | 0 ≤ P} := by
    filter_upwards [hU] with k hk
    exact sub_nonneg.mpr hk
  exact sub_nonneg.mp (isClosed_loewner_nonneg.mem_of_tendsto hlim hmem)

omit [Finite n] in
private lemma quadForm_nonneg_of_loewner [Fintype n] {P : Matrix n n ℝ} (hP : 0 ≤ P) (x : n → ℝ) :
    0 ≤ x ⬝ᵥ (P *ᵥ x) := by
  have hpsd := Matrix.nonneg_iff_posSemidef.mp hP
  simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x

omit [Finite n] in
private lemma symm_entry_polarization [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hP : P.IsSymm) (i j : n) :
    2 * P i j =
      (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ (P *ᵥ (Pi.single i 1 + Pi.single j 1)) -
        Pi.single i (1 : ℝ) ⬝ᵥ (P *ᵥ Pi.single i 1) -
        Pi.single j (1 : ℝ) ⬝ᵥ (P *ᵥ Pi.single j 1) := by
  have h1 : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ (P *ᵥ (Pi.single i 1 + Pi.single j 1)) =
      Pi.single i (1 : ℝ) ⬝ᵥ (P *ᵥ Pi.single i 1) +
        Pi.single i (1 : ℝ) ⬝ᵥ (P *ᵥ Pi.single j 1) +
        Pi.single j (1 : ℝ) ⬝ᵥ (P *ᵥ Pi.single i 1) +
        Pi.single j (1 : ℝ) ⬝ᵥ (P *ᵥ Pi.single j 1) := by
    simp only [mulVec_add, add_dotProduct, dotProduct_add]
    ring
  have hsingle (a b : n) : Pi.single a (1 : ℝ) ⬝ᵥ (P *ᵥ Pi.single b 1) = P a b := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [h1, hsingle i j, hsingle j i, hP.apply j i]
  ring

/-- **Monotone convergence in the Loewner partial order**: every antitone (`X (k + 1) ≤ X k`)
sequence of real matrices bounded below by `Z` (`Z ≤ X k`) converges in `Matrix n n ℝ` to a limit
`XStar` satisfying `Z ≤ XStar` and `XStar ≤ X k` for all `k`. -/
theorem tendsto_of_antitone_loewner {X : ℕ → Matrix n n ℝ} {Z : Matrix n n ℝ}
    (hant : Antitone X) (hZ : ∀ k, Z ≤ X k) :
    ∃ XStar : Matrix n n ℝ,
      Tendsto X atTop (𝓝 XStar) ∧ Z ≤ XStar ∧ ∀ k, XStar ≤ X k := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  let Y : ℕ → Matrix n n ℝ := fun k ↦ X k - Z
  have hY_nonneg : ∀ k, 0 ≤ Y k := fun k ↦ sub_nonneg.mpr (hZ k)
  have hY_symm : ∀ k, (Y k).IsSymm := fun k ↦
    isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (hY_nonneg k)).isHermitian
  have hY_ant : Antitone Y := fun a b hab ↦ sub_le_sub_right (hant hab) Z
  have hquad_tendsto (v : n → ℝ) :
      ∃ l : ℝ, Tendsto (fun k ↦ v ⬝ᵥ (Y k *ᵥ v)) atTop (𝓝 l) := by
    refine ⟨⨅ k, v ⬝ᵥ (Y k *ᵥ v), tendsto_atTop_ciInf ?_ ?_⟩
    · intro a b hab
      have hdiff : 0 ≤ Y a - Y b := sub_nonneg.mpr (hY_ant hab)
      have hq := quadForm_nonneg_of_loewner hdiff v
      simp only [sub_mulVec, dotProduct_sub] at hq
      linarith
    · refine ⟨0, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact quadForm_nonneg_of_loewner (hY_nonneg k) v
  choose qLim hqLim using hquad_tendsto
  let YStar : Matrix n n ℝ := Matrix.of fun i j ↦
    (qLim (Pi.single i 1 + Pi.single j 1) - qLim (Pi.single i 1) - qLim (Pi.single j 1)) / 2
  have hY_tend : Tendsto Y atTop (𝓝 YStar) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hlim_comb :
        Tendsto (fun k ↦
          ((Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ (Y k *ᵥ (Pi.single i 1 + Pi.single j 1)) -
            Pi.single i (1 : ℝ) ⬝ᵥ (Y k *ᵥ Pi.single i 1) -
            Pi.single j (1 : ℝ) ⬝ᵥ (Y k *ᵥ Pi.single j 1)) / 2)
          atTop (𝓝 (YStar i j)) :=
      (((hqLim (Pi.single i 1 + Pi.single j 1)).sub (hqLim (Pi.single i 1))).sub
        (hqLim (Pi.single j 1))).div_const 2
    refine hlim_comb.congr fun k ↦ ?_
    have hpol := symm_entry_polarization (hY_symm k) i j
    linarith
  let XStar : Matrix n n ℝ := YStar + Z
  have htend : Tendsto X atTop (𝓝 XStar) := by
    have hadd : Tendsto (fun k ↦ Y k + Z) atTop (𝓝 (YStar + Z)) :=
      hY_tend.add tendsto_const_nhds
    simpa only [Y, sub_add_cancel, XStar] using hadd
  refine ⟨XStar, htend, loewner_le_of_tendsto htend hZ, fun k ↦ ?_⟩
  refine loewner_ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop k] with m hkm
  exact hant hkm

end LoewnerConvergence

end Papers.arxiv_2107_03847
