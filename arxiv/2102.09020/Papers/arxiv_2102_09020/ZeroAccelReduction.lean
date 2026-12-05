module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lyons, J. J. P. Veerman, "Linear Nearest
   Neighbor Flocks with All Distinct Agents", arXiv:2102.09020,
   https://arxiv.org/abs/2102.09020, DOI: https://doi.org/10.1140/epjb/s10051-021-00163-2.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09020.LatticeSystem

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Zero-Acceleration Reduction, Phase Decomposition, and Higher Derivatives at `φ = 0`

Formalization of Section 2 (lines 440–542) of R. Lyons and J. J. P. Veerman,
*Linear Nearest Neighbor Flocks with All Distinct Agents* (`arXiv:2102.09020v1`,
`Symm-Lapl-distinct-Gs-Body.tex`).

## Main declarations

- **Zero-acceleration pencil and phase dependence**:
  `Papers.arxiv_2102_09020.zeroAccelPencilPoly`,
  `Papers.arxiv_2102_09020.zeroAccelPencilPoly_def`,
  `Papers.arxiv_2102_09020.zeroAccelPencilPoly_apply`,
  `Papers.arxiv_2102_09020.reducedPencilPoly_apply_eq`,
  `Papers.arxiv_2102_09020.reducedPencilPoly_eq_zeroAccelPencilPoly_add_diagonal`,
  `Papers.arxiv_2102_09020.charPolyDependence`,
  `Papers.arxiv_2102_09020.charPolyDependence_def`,
  `Papers.arxiv_2102_09020.eval_charPolyDependence`,
  `Papers.arxiv_2102_09020.charPolyCoeffTaylor`,
  `Papers.arxiv_2102_09020.charPolyCoeffTaylor_def`.
- **Vanishing of constant and linear terms at `φ = 0`**:
  `Papers.arxiv_2102_09020.det_zeroAccelPencilPoly_zero`,
  `Papers.arxiv_2102_09020.coeff_zero_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.coeff_one_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.X_sq_dvd_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.coeff_two_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.coeff_three_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.coeff_two_charPolyPhi_zero_succ`,
  `Papers.arxiv_2102_09020.coeff_three_charPolyPhi_zero_succ`.
- **Phase decomposition and derivatives at `φ = 0`**:
  `Papers.arxiv_2102_09020.charPolyPhi_eq_zero_add`,
  `Papers.arxiv_2102_09020.eval_charPolyPhi_eq_zero_add`,
  `Papers.arxiv_2102_09020.iteratedDeriv_eval_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.iteratedDeriv_coeff_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.charPolyCoeffTaylor_eq`,
  `Papers.arxiv_2102_09020.not_iteratedDeriv_zero_eval_charPolyPhi_zero`.

## Source correspondence

Corresponds to `Symm-Lapl-distinct-Gs-Body.tex`
(`arXiv:2102.09020v1`, lines 440–542):
- `\label{rlproofs!poly_phi0_quad}` (lines 440–467):
  `Papers.arxiv_2102_09020.det_zeroAccelPencilPoly_zero`,
  `Papers.arxiv_2102_09020.coeff_zero_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.coeff_one_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.X_sq_dvd_charPolyPhi_zero`.
- `\label{rlproofs!rem_phizero_poly}` (lines 469–476):
  `Papers.arxiv_2102_09020.coeff_two_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.coeff_three_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.coeff_two_charPolyPhi_zero_succ`,
  `Papers.arxiv_2102_09020.coeff_three_charPolyPhi_zero_succ`.
- `\label{rlproofs!prop_phi_depends}` (lines 479–530):
  `Papers.arxiv_2102_09020.charPolyDependence`,
  `Papers.arxiv_2102_09020.charPolyPhi_eq_zero_add`,
  `Papers.arxiv_2102_09020.eval_charPolyPhi_eq_zero_add`.
- `\label{agentseq!cor_deriv_pphi}` (lines 533–542):
  `Papers.arxiv_2102_09020.iteratedDeriv_eval_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.iteratedDeriv_coeff_charPolyPhi_zero`,
  `Papers.arxiv_2102_09020.charPolyCoeffTaylor_eq`,
  `Papers.arxiv_2102_09020.not_iteratedDeriv_zero_eval_charPolyPhi_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Polynomial
namespace Papers.arxiv_2102_09020

/-! ### 1. Definitions and Basic APIs -/

section Defs

/-- The `p × p` zero-acceleration polynomial pencil obtained by subtracting `X^2` from the
diagonal of `reducedPencilPoly`. -/
noncomputable def zeroAccelPencilPoly {p : ℕ} (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (φ : ℝ) : Matrix (Fin p) (Fin p) ℂ[X] :=
  reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ - diagonal (fun _ ↦ Polynomial.X ^ 2)

/-- Definitional expansion of `Papers.arxiv_2102_09020.zeroAccelPencilPoly`. -/
theorem zeroAccelPencilPoly_def {p : ℕ} (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (φ : ℝ) :
    zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ =
      reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ - diagonal (fun _ ↦ Polynomial.X ^ 2) :=
  rfl

@[simp, grind =]
theorem zeroAccelPencilPoly_apply {p : ℕ} (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (φ : ℝ) (α β : Fin p) :
    zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ α β =
      reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ α β -
        if α = β then Polynomial.X ^ 2 else 0 := by
  rw [zeroAccelPencilPoly_def, Matrix.sub_apply, diagonal_apply]

/-- Splitting `reducedPencilPoly` as `zeroAccelPencilPoly` plus `X^2 * I`. -/
theorem reducedPencilPoly_eq_zeroAccelPencilPoly_add_diagonal {p : ℕ}
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (φ : ℝ) :
    reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ =
      zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ +
        diagonal (fun _ ↦ Polynomial.X ^ 2) := by rw [zeroAccelPencilPoly_def, sub_add_cancel]

/-- The `φ`-dependent polynomial remainder `r_φ(X)` such that
`charPolyPhi ... φ = charPolyPhi ... 0 + (-1)^p * r_φ`. -/
noncomputable def charPolyDependence {p : ℕ} (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (φ : ℝ) : ℂ[X] :=
  C (1 - Complex.exp (Complex.I * φ)) * (∏ α : Fin p, psiPos gx gv ρxPos ρvPos α) +
    C (1 - Complex.exp (-Complex.I * φ)) * (∏ α : Fin p, psiNeg gx gv ρxNeg ρvNeg α)

/-- Definitional expansion of `Papers.arxiv_2102_09020.charPolyDependence`. -/
theorem charPolyDependence_def {p : ℕ} (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (φ : ℝ) :
    charPolyDependence gx gv ρxPos ρxNeg ρvPos ρvNeg φ =
      C (1 - Complex.exp (Complex.I * φ)) * (∏ α : Fin p, psiPos gx gv ρxPos ρvPos α) +
        C (1 - Complex.exp (-Complex.I * φ)) * (∏ α : Fin p, psiNeg gx gv ρxNeg ρvNeg α) :=
  rfl

@[simp, grind =]
theorem eval_charPolyDependence {p : ℕ} (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (φ : ℝ) (ν : ℂ) :
    (charPolyDependence gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval ν =
      (1 - Complex.exp (Complex.I * φ)) * (∏ α : Fin p, (psiPos gx gv ρxPos ρvPos α).eval ν) +
        (1 - Complex.exp (-Complex.I * φ)) *
          (∏ α : Fin p, (psiNeg gx gv ρxNeg ρvNeg α).eval ν) := by
  simp only [charPolyDependence_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod]

/-- The `(m, k)`-th Taylor coefficient `a_{mk}` of `(φ, ν) ↦ (charPolyPhi ... φ).eval ν` at
`φ = 0`, defined as `(k!)⁻¹ * (d^k / dφ^k)|_{φ=0} coeff m (charPolyPhi ... φ)`. -/
noncomputable def charPolyCoeffTaylor {p : ℕ} (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (m k : ℕ) : ℂ :=
  ((k.factorial : ℂ)⁻¹) *
    iteratedDeriv k (fun φ : ℝ ↦ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).coeff m) 0

/-- Definitional expansion of `Papers.arxiv_2102_09020.charPolyCoeffTaylor`. -/
theorem charPolyCoeffTaylor_def {p : ℕ} (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (m k : ℕ) :
    charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg m k =
      ((k.factorial : ℂ)⁻¹) *
        iteratedDeriv k (fun φ : ℝ ↦ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).coeff m) 0 :=
  rfl

end Defs

/-! ### 2. Index and Pencil Entry Helpers -/

section Helpers

private lemma fin_val_add_one {n : ℕ} [NeZero n] (a : Fin n) :
    ((a + 1 : Fin n) : ℕ) = if (a : ℕ) + 1 < n then (a : ℕ) + 1 else 0 := by
  have hn := NeZero.pos n; have ha := a.isLt; rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rw [Fin.val_add, show ((1 : Fin n) : ℕ) = 1 from by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)]
    split_ifs with h <;> [exact Nat.mod_eq_of_lt h;
      rw [show (a : ℕ) + 1 = n by omega, Nat.mod_self]]

private lemma fin_add_one_val_of_lt {n : ℕ} [NeZero n] {a : Fin n} (h : (a : ℕ) + 1 < n) :
    ((a + 1 : Fin n) : ℕ) = (a : ℕ) + 1 := by rw [fin_val_add_one]; simp [h]

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) : a ≠ a + 1 :=
  fun h ↦ by have := congrArg Fin.val h; rw [fin_val_add_one] at this; split_ifs at this <;> omega

private lemma fin_last_add_one {n : ℕ} [NeZero n] :
    (⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ + 1 : Fin n) = 0 := by
  have := NeZero.pos n; rw [Fin.ext_iff, fin_val_add_one]; simp [show ¬(n - 1 + 1 < n) by omega]

private lemma fin_add_one_ne_add_two {p : ℕ} [NeZero p] (hp : 3 ≤ p) (α : Fin p) :
    α ≠ α + 1 + 1 := fun h ↦ by
  have h1 := congrArg Fin.val h; rw [fin_val_add_one] at h1; by_cases ha : (α : ℕ) + 1 < p
  · rw [fin_add_one_val_of_lt ha] at h1; split_ifs at h1 <;> omega
  · have : (α : ℕ) + 1 = p := by have := α.isLt; omega
    have h0 : ((α + 1 : Fin p) : ℕ) = 0 := by rw [fin_val_add_one]; simp [ha]
    rw [h0] at h1; split_ifs at h1 <;> omega

private lemma fin_last_ne_one {p : ℕ} [NeZero p] (hp : 3 ≤ p) :
    (⟨p - 1, by omega⟩ : Fin p) ≠ 1 := by
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < p)]; omega

private lemma twistedShift_apply_eq {n : ℕ} [NeZero n] {R : Type*} [Zero R] [One R]
    (ε : R) (i j : Fin n) :
    Matrix.twistedShift n ε i j = if i = j + 1 then (if (i : ℕ) = 0 then ε else 1) else 0 := by
  have hn := NeZero.pos n; have hi := i.isLt; have hj := j.isLt
  have heq : i = j + 1 ↔ ((i : ℕ) = (j : ℕ) + 1 ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = n)) := by
    rw [Fin.ext_iff, fin_val_add_one]; split_ifs <;> constructor <;> intro <;> omega
  rw [Matrix.twistedShift_apply]; by_cases hij : i = j + 1
  · simp only [eq_true hij, ↓reduceIte]; rcases heq.mp hij with h1 | ⟨h1, h2⟩
    · simp [h1]
    · simp [h1, h2, hn.ne'.symm]
  · have hnot := not_or.mp (mt heq.mpr hij); simp only [eq_false hij, ↓reduceIte, hnot.1]
    split_ifs with h <;> [exact absurd h.2 (fun h2 ↦ hnot.2 ⟨h.1, h2⟩); rfl]

/-- Entrywise formula for `reducedPencilPoly`. -/
theorem reducedPencilPoly_apply_eq {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (φ : ℝ) (α β : Fin p) :
    reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ α β =
      (if α = β then X ^ 2 + psiZero gx gv α else 0) +
        (if β = α + 1 then psiPos gx gv ρxPos ρvPos α *
          (if (β : ℕ) = 0 then C (Complex.exp (Complex.I * φ)) else 1) else 0) +
        (if α = β + 1 then psiNeg gx gv ρxNeg ρvNeg α *
          (if (α : ℕ) = 0 then C (Complex.exp (-Complex.I * φ)) else 1) else 0) := by
  rw [reducedPencilPoly_def]
  simp only [Matrix.add_apply, diagonal_apply, diagonal_mul, Matrix.transpose_apply,
    twistedShift_apply_eq]
  split_ifs <;> simp

private lemma zeroAccelPencilPoly_apply_eq {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (φ : ℝ) (α β : Fin p) :
    zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ α β =
      (if α = β then psiZero gx gv α else 0) +
        (if β = α + 1 then psiPos gx gv ρxPos ρvPos α *
          (if (β : ℕ) = 0 then C (Complex.exp (Complex.I * φ)) else 1) else 0) +
        (if α = β + 1 then psiNeg gx gv ρxNeg ρvNeg α *
          (if (α : ℕ) = 0 then C (Complex.exp (-Complex.I * φ)) else 1) else 0) := by
  rw [zeroAccelPencilPoly_apply, reducedPencilPoly_apply_eq]; split_ifs <;> ring

end Helpers

/-! ### 3. Proposition 2.3 and Remark: Quadratic Vanishing at `φ = 0` -/

section Prop23

/-- For `φ = 0`, under row-sum zero couplings, the zero-acceleration polynomial pencil annihilates
the constant vector `1` and therefore has zero determinant. -/
theorem det_zeroAccelPencilPoly_zero {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0) :
    (zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0).det = 0 := by
  let A := zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0
  let ones : Fin p → ℂ[X] := fun _ ↦ 1; have hmul : A *ᵥ ones = 0 := by
    funext α; simp only [mulVec, dotProduct, ones, mul_one, Pi.zero_apply, A,
      zeroAccelPencilPoly_apply_eq, Complex.ofReal_zero, mul_zero, Complex.exp_zero, map_one,
      ite_self, Finset.sum_add_distrib]
    have h1 : (∑ β : Fin p, if α = β then psiZero gx gv α else 0) = psiZero gx gv α := by simp
    have h2 : (∑ β : Fin p, if β = α + 1 then psiPos gx gv ρxPos ρvPos α else 0) =
        psiPos gx gv ρxPos ρvPos α := by simp
    have h3 : (∑ β : Fin p, if α = β + 1 then psiNeg gx gv ρxNeg ρvNeg α else 0) =
        psiNeg gx gv ρxNeg ρvNeg α := by
      simp only [show ∀ β : Fin p, (α = β + 1 ↔ β = α - 1) from
        fun β ↦ eq_comm.trans eq_sub_iff_add_eq.symm, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    rw [h1, h2, h3]
    linear_combination psiNeg_add_psiZero_add_psiPos gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv α
  have hadj := congrFun (congrArg (· *ᵥ ones) (Matrix.adjugate_mul A)) 0
  rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, mul_one] at hadj; exact hadj.symm

private lemma det_add_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (d : n → R) :
    (A + diagonal d).det = ∑ s : Finset n, (∏ i ∈ s, d i) *
        (A.submatrix (Subtype.val : ↥sᶜ → n) Subtype.val).det := by
  let D := (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R)
  rw [add_comm]; change D (fun i ↦ (diagonal d : Matrix n n R) i + A i) = _
  conv_lhs =>
    rw [show (fun i ↦ (diagonal d : Matrix n n R) i + A i) =
      (fun i ↦ (diagonal d : Matrix n n R) i) + (fun i ↦ A i) from rfl, D.map_add_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpiece : s.piecewise (fun i ↦ (diagonal d) i) (fun i ↦ A i) =
      fun i ↦ (if i ∈ s then d i else 1) •
        (sᶜ.piecewise (fun i ↦ A i) (fun i ↦ (1 : Matrix n n R) i)) i := by
    ext i j; simp only [Finset.piecewise, Finset.mem_compl, Pi.smul_apply, smul_eq_mul]
    by_cases his : i ∈ s <;> simp [his, diagonal_apply, Matrix.one_apply]
  rw [hpiece, D.map_smul_univ]
  change (∏ i : n, if i ∈ s then d i else 1) •
      Matrix.det (Matrix.of <| sᶜ.piecewise A.row (1 : Matrix n n R).row) = _
  rw [Matrix.det_piecewise_one_eq_submatrix_det A sᶜ, Finset.prod_ite_mem, Finset.univ_inter,
    smul_eq_mul]

private lemma X_sq_pow_card_dvd {p : ℕ} {s : Finset (Fin p)} (hm : 2 ≤ s.card) :
    Polynomial.X ^ 4 ∣ (∏ _i ∈ s, (Polynomial.X ^ 2 : ℂ[X])) := by
  rw [Finset.prod_const, ← pow_mul]; exact pow_dvd_pow Polynomial.X (by omega)

private lemma det_submatrix_compl_univ {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) :
    (A.submatrix (Subtype.val : ↥(∅ : Finset n)ᶜ → n) Subtype.val).det = A.det := by
  let e : ↥(∅ : Finset n)ᶜ ≃ n := ⟨Subtype.val, fun i ↦ ⟨i, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  exact Matrix.det_submatrix_equiv_self e A

private lemma det_submatrix_compl_singleton {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ[X])
    (k : Fin p) :
    (A.submatrix (Subtype.val : ↥({k} : Finset (Fin p))ᶜ → Fin p) Subtype.val).det =
      (A.submatrix (Subtype.val : {α : Fin p // α ≠ k} → Fin p) Subtype.val).det := by
  let e : ↥({k} : Finset (Fin p))ᶜ ≃ {α : Fin p // α ≠ k} := Equiv.subtypeEquivRight fun _ ↦ by simp
  have hsub : A.submatrix (Subtype.val : ↥({k} : Finset (Fin p))ᶜ → Fin p) Subtype.val =
      (A.submatrix (Subtype.val : {α : Fin p // α ≠ k} → Fin p) Subtype.val).submatrix e e := rfl
  rw [hsub, Matrix.det_submatrix_equiv_self e]

private lemma charPolyPhi_zero_eq_sum {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0) :
    charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0 =
      ∑ k : Fin p, Polynomial.X ^ 2 *
        ((zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0).submatrix
          (Subtype.val : {α : Fin p // α ≠ k} → Fin p) Subtype.val).det +
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin p) ↦ 2 ≤ s.card),
        (∏ _i ∈ s, (Polynomial.X ^ 2 : ℂ[X])) *
          ((zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0).submatrix
            (Subtype.val : ↥sᶜ → Fin p) Subtype.val).det := by
  classical
  let A := zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0
  rw [charPolyPhi_def, reducedPencilPoly_eq_zeroAccelPencilPoly_add_diagonal, det_add_diagonal]
  let f : Finset (Fin p) → ℂ[X] := fun s ↦
    (∏ _i ∈ s, (Polynomial.X ^ 2 : ℂ[X])) *
      (A.submatrix (Subtype.val : ↥sᶜ → Fin p) Subtype.val).det
  change ∑ s : Finset (Fin p), f s = _
  have hpart : (Finset.univ : Finset (Finset (Fin p))) =
      insert ∅ (Finset.univ.filter (fun s : Finset (Fin p) ↦ s.card = 1) ∪
        Finset.univ.filter (fun s : Finset (Fin p) ↦ 2 ≤ s.card)) := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
      Finset.mem_filter, true_and, true_iff]
    rcases Nat.lt_trichotomy s.card 1 with h0 | h1 | h2
    · exact Or.inl (Finset.card_eq_zero.mp (by omega))
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  conv_lhs =>
    rw [hpart, Finset.sum_insert (by simp),
      Finset.sum_union (Finset.disjoint_filter.2 fun _ _ ↦ by omega)]
  have h0 : f ∅ = 0 := by simp [f, det_submatrix_compl_univ, A,
    det_zeroAccelPencilPoly_zero gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv]
  have h1 : (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin p) ↦ s.card = 1), f s) =
      ∑ k : Fin p, Polynomial.X ^ 2 *
        (A.submatrix (Subtype.val : {α : Fin p // α ≠ k} → Fin p) Subtype.val).det := by
    rw [show Finset.univ.filter (fun s : Finset (Fin p) ↦ s.card = 1) =
        Finset.univ.image (fun k : Fin p ↦ ({k} : Finset (Fin p))) from by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.card_eq_one, eq_comm],
      Finset.sum_image (fun a _ b _ hab ↦ Finset.singleton_injective hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [f, det_submatrix_compl_singleton]
  rw [h0, zero_add, h1]

/-- At `φ = 0`, under row-sum zero couplings, `X^2` divides `charPolyPhi ... 0`. -/
theorem X_sq_dvd_charPolyPhi_zero {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0) :
    Polynomial.X ^ 2 ∣ charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0 := by
  rw [charPolyPhi_zero_eq_sum gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv]
  refine dvd_add (Finset.dvd_sum fun k _ ↦ dvd_mul_right _ _) (Finset.dvd_sum fun s hs ↦ ?_)
  have hm : 2 ≤ s.card := (Finset.mem_filter.mp hs).2
  have h4 : Polynomial.X ^ 4 ∣ ∏ _i ∈ s, (Polynomial.X ^ 2 : ℂ[X]) := X_sq_pow_card_dvd hm
  exact dvd_mul_of_dvd_left ((pow_dvd_pow Polynomial.X (by decide : 2 ≤ 4)).trans h4) _

/-- At `φ = 0`, under row-sum zero couplings, the constant term of `charPolyPhi ... 0` vanishes. -/
theorem coeff_zero_charPolyPhi_zero {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0).coeff 0 = 0 := by
  obtain ⟨q, hq⟩ := X_sq_dvd_charPolyPhi_zero gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv; simp [hq]

/-- At `φ = 0`, under row-sum zero couplings, the linear term of `charPolyPhi ... 0` vanishes. -/
theorem coeff_one_charPolyPhi_zero {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0).coeff 1 = 0 := by
  obtain ⟨q, hq⟩ := X_sq_dvd_charPolyPhi_zero gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv
  rw [hq, Polynomial.coeff_X_pow_mul']; simp

private lemma coeff_two_add_charPolyPhi_zero {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0)
    {j : ℕ} (hj : j ≤ 1) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0).coeff (j + 2) =
      ∑ k : Fin p, ((zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0).submatrix
        (Subtype.val : {α : Fin p // α ≠ k} → Fin p) Subtype.val).det.coeff j := by
  rw [charPolyPhi_zero_eq_sum gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have htail :
      (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin p) ↦ 2 ≤ s.card),
        ((∏ _i ∈ s, (Polynomial.X ^ 2 : ℂ[X])) *
          ((zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0).submatrix
            (Subtype.val : ↥sᶜ → Fin p) Subtype.val).det).coeff (j + 2)) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    obtain ⟨q, hq⟩ := dvd_mul_of_dvd_left (X_sq_pow_card_dvd (Finset.mem_filter.mp hs).2)
      ((zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0).submatrix
        (Subtype.val : ↥sᶜ → Fin p) Subtype.val).det
    rw [hq, Polynomial.coeff_X_pow_mul']; simp [show ¬(4 ≤ j + 2) by omega]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [Polynomial.coeff_X_pow_mul']

/-- The quadratic coefficient of `charPolyPhi ... 0` equals the sum of constant terms of the
`(p - 1) × (p - 1)` principal minors of `zeroAccelPencilPoly ... 0`. -/
theorem coeff_two_charPolyPhi_zero {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0).coeff 2 =
      ∑ k : Fin p, ((zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0).submatrix
        (Subtype.val : {α : Fin p // α ≠ k} → Fin p) Subtype.val).det.coeff 0 :=
  coeff_two_add_charPolyPhi_zero gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv (by omega)

/-- The cubic coefficient of `charPolyPhi ... 0` equals the sum of linear terms of the
`(p - 1) × (p - 1)` principal minors of `zeroAccelPencilPoly ... 0`. -/
theorem coeff_three_charPolyPhi_zero {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0).coeff 3 =
      ∑ k : Fin p, ((zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0).submatrix
        (Subtype.val : {α : Fin p // α ≠ k} → Fin p) Subtype.val).det.coeff 1 :=
  coeff_two_add_charPolyPhi_zero gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv (by omega)

private lemma det_submatrix_succAbove_eq {p : ℕ} (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ[X])
    (k : Fin (p + 1)) :
    (A.submatrix (Subtype.val : {α : Fin (p + 1) // α ≠ k} → Fin (p + 1)) Subtype.val).det =
      (A.submatrix k.succAbove k.succAbove).det := by
  let f : Fin p → {α : Fin (p + 1) // α ≠ k} := fun j ↦ ⟨k.succAbove j, k.succAbove_ne j⟩
  have hinj : Function.Injective f := fun _ _ hij ↦
    Fin.succAbove_right_injective (congrArg Subtype.val hij)
  have hcard : Fintype.card (Fin p) = Fintype.card {α : Fin (p + 1) // α ≠ k} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin,
      add_tsub_cancel_right]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)
  have hsub : A.submatrix k.succAbove k.succAbove =
      (A.submatrix (Subtype.val : {α : Fin (p + 1) // α ≠ k} → Fin (p + 1))
        Subtype.val).submatrix e e := rfl
  rw [hsub, Matrix.det_submatrix_equiv_self e]

/-- `Fin.succAbove` form of `coeff_two_charPolyPhi_zero` on `Fin (p + 1)`. -/
theorem coeff_two_charPolyPhi_zero_succ {p : ℕ}
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin (p + 1) → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0).coeff 2 =
      ∑ k : Fin (p + 1), ((zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0).submatrix
        k.succAbove k.succAbove).det.coeff 0 := by
  rw [coeff_two_charPolyPhi_zero gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [det_submatrix_succAbove_eq]

/-- `Fin.succAbove` form of `coeff_three_charPolyPhi_zero` on `Fin (p + 1)`. -/
theorem coeff_three_charPolyPhi_zero_succ {p : ℕ}
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin (p + 1) → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0).coeff 3 =
      ∑ k : Fin (p + 1), ((zeroAccelPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0).submatrix
        k.succAbove k.succAbove).det.coeff 1 := by
  rw [coeff_three_charPolyPhi_zero gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [det_submatrix_succAbove_eq]

end Prop23

/-! ### 4. Proposition 2.4: Phase Dependence of `P_φ` -/

section Prop24

private lemma perm_eq_finRotate_of_tridiag {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    {σ : Equiv.Perm (Fin p)}
    (htri : ∀ j : Fin p, σ j = j ∨ σ j = j + 1 ∨ σ j = j - 1)
    (h0 : σ 0 ≠ ⟨p - 1, by omega⟩)
    (hlast : σ ⟨p - 1, by omega⟩ = 0) :
    σ = finRotate p := by
  have hp0 : 0 < p := NeZero.pos p
  have hstep : ∀ k : ℕ, k < p →
      σ ⟨p - 1 - k, by omega⟩ = ⟨(p - k) % p, Nat.mod_lt _ hp0⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases eq_or_ne k 0 with rfl | hkpos
      · simpa using hlast
      · let t : Fin p := ⟨p - 1 - (k - 1), by omega⟩; obtain ⟨j, hj⟩ := σ.surjective t
        have ht_val := ih (k - 1) (by omega) (by omega)
        have hne_self : j ≠ t := by
          rintro rfl; rw [hj] at ht_val; have hvv := congrArg Fin.val ht_val; dsimp [t] at hvv
          by_cases hk1 : k = 1
          · subst hk1; simp at hvv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hvv; omega
        have hne_succ : j ≠ t + 1 := by
          rintro rfl; by_cases hk1 : k = 1
          · subst hk1; rw [show (t : Fin p) = ⟨p - 1, by omega⟩ from rfl, fin_last_add_one] at hj
            exact h0 hj
          · have h1 := ih (k - 2) (by omega) (by omega)
            have ht1 : t + 1 = ⟨p - 1 - (k - 2), by omega⟩ := by
              rw [Fin.ext_iff, fin_add_one_val_of_lt (by dsimp [t]; omega)]; dsimp [t]; omega
            rw [← ht1, hj] at h1; have hvv := congrArg Fin.val h1; dsimp [t] at hvv
            by_cases hk2 : k = 2
            · subst hk2; simp at hvv; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hvv; omega
        have hj_eq : j = t - 1 := by
          rcases htri j with hself | hplus | hminus
          · exact absurd (hself.symm.trans hj) hne_self
          · exact eq_sub_of_add_eq (hj.symm.trans hplus).symm
          · exact absurd (eq_add_of_sub_eq (hj.symm.trans hminus).symm) hne_succ
        have hj_val : j = ⟨p - 1 - k, by omega⟩ := by
          rw [hj_eq]; refine (eq_sub_of_add_eq ?_).symm
          rw [Fin.ext_iff, fin_add_one_val_of_lt (by dsimp; omega)]; dsimp [t]; omega
        rw [← hj_val, hj]; apply Fin.ext; dsimp [t]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  ext j
  have h1 := hstep (p - 1 - (j : ℕ)) (by omega)
  rw [show (⟨p - 1 - (p - 1 - (j : ℕ)), by omega⟩ : Fin p) = j from Fin.ext (by dsimp; omega)] at h1
  rw [h1, finRotate_apply, fin_val_add_one]; dsimp; split_ifs with hlt
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have : (j : ℕ) = p - 1 := by omega
    rw [this, show p - (p - 1 - (p - 1)) = p by omega, Nat.mod_self]

private lemma reducedPencilPoly_zero_of_ne {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (φ : ℝ) {α β : Fin p}
    (h0 : α ≠ β) (hf : β ≠ α + 1) (hb : α ≠ β + 1) :
    reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ α β = 0 := by
  rw [reducedPencilPoly_apply_eq]; simp [h0, hf, hb]

private lemma reducedPencilPoly_eq_at_zero_of_ne {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (φ : ℝ) {α β : Fin p}
    (h1 : ¬(α = ⟨p - 1, by omega⟩ ∧ β = 0))
    (h2 : ¬(α = 0 ∧ β = ⟨p - 1, by omega⟩)) :
    reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ α β =
      reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0 α β := by
  rw [reducedPencilPoly_apply_eq, reducedPencilPoly_apply_eq]
  have hnot1 : ¬(β = α + 1 ∧ (β : ℕ) = 0) := fun ⟨hba, hb0⟩ ↦ h1 ⟨by
    have hv := congrArg Fin.val ((Fin.ext hb0 : β = 0) ▸ hba).symm
    rw [fin_val_add_one] at hv
    split_ifs at hv <;> [exact absurd hv (by simp); exact Fin.ext (by dsimp; omega)], Fin.ext hb0⟩
  have hnot2 : ¬(α = β + 1 ∧ (α : ℕ) = 0) := fun ⟨hab, ha0⟩ ↦ h2 ⟨Fin.ext ha0, by
    have hv := congrArg Fin.val ((Fin.ext ha0 : α = 0) ▸ hab).symm
    rw [fin_val_add_one] at hv
    split_ifs at hv <;> [exact absurd hv (by simp); exact Fin.ext (by dsimp; omega)]⟩
  congr 1
  · congr 1
    by_cases hba : β = α + 1
    · simp [hba, show ((α + 1 : Fin p) : ℕ) ≠ 0 from fun h ↦ hnot1 ⟨hba, hba ▸ h⟩]
    · simp [hba]
  · by_cases hab : α = β + 1
    · simp [hab, show ((β + 1 : Fin p) : ℕ) ≠ 0 from fun h ↦ hnot2 ⟨hab, hab ▸ h⟩]
    · simp [hab]

private lemma reducedPencilPoly_topRight_of_three_le {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (φ : ℝ) :
    reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ 0 ⟨p - 1, by omega⟩ =
      psiNeg gx gv ρxNeg ρvNeg 0 * C (Complex.exp (-Complex.I * φ)) := by
  rw [reducedPencilPoly_apply_eq]; have h0l : (0 : Fin p) ≠ ⟨p - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hl1 : (⟨p - 1, by omega⟩ : Fin p) ≠ (0 : Fin p) + 1 := fun h ↦ by
    have := congrArg Fin.val h
    rw [fin_add_one_val_of_lt (by dsimp; omega)] at this; dsimp at this; omega
  rw [ite_eq_right_iff.2 fun h ↦ absurd h h0l, ite_eq_right_iff.2 fun h ↦ absurd h hl1,
    ite_eq_left_iff.2 fun h ↦ absurd fin_last_add_one.symm h]; simp

private lemma reducedPencilPoly_botLeft_of_three_le {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (φ : ℝ) :
    reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ ⟨p - 1, by omega⟩ 0 =
      psiPos gx gv ρxPos ρvPos ⟨p - 1, by omega⟩ * C (Complex.exp (Complex.I * φ)) := by
  rw [reducedPencilPoly_apply_eq]; have hl0 : (⟨p - 1, by omega⟩ : Fin p) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hl1 : (⟨p - 1, by omega⟩ : Fin p) ≠ (0 : Fin p) + 1 := fun h ↦ by
    have := congrArg Fin.val h
    rw [fin_add_one_val_of_lt (by dsimp; omega)] at this; dsimp at this; omega
  rw [ite_eq_right_iff.2 fun h ↦ absurd h hl0,
    ite_eq_left_iff.2 fun h ↦ absurd fin_last_add_one.symm h,
    ite_eq_right_iff.2 fun h ↦ absurd h hl1]; simp

private lemma prod_diff_eq_zero_of_not_tridiag {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (φ : ℝ) {σ : Equiv.Perm (Fin p)}
    (hnot : ¬∀ j : Fin p, σ j = j ∨ σ j = j + 1 ∨ σ j = j - 1) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ[X]) *
        (∏ j : Fin p, reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ (σ j) j -
          ∏ j : Fin p, reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0 (σ j) j) = 0 := by
  push Not at hnot; obtain ⟨j, hj0, hj1, hj2⟩ := hnot
  have hz (θ : ℝ) : reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg θ (σ j) j = 0 :=
    reducedPencilPoly_zero_of_ne gx gv ρxPos ρxNeg ρvPos ρvNeg θ hj0
      (fun h ↦ hj2 (eq_sub_of_add_eq h.symm)) hj1
  have hprod0 (θ : ℝ) :
      ∏ k : Fin p, reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg θ (σ k) k = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (hz θ)
  simp [hprod0 φ, hprod0 0]

/-- Phase decomposition: for every `[NeZero p]` and `φ : ℝ`,
`charPolyPhi ... φ = charPolyPhi ... 0 + (-1)^p * charPolyDependence ... φ`. -/
theorem charPolyPhi_eq_zero_add {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (φ : ℝ) :
    charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ =
      charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0 +
        (-1 : ℂ[X]) ^ p * charPolyDependence gx gv ρxPos ρxNeg ρvPos ρvNeg φ := by
  rcases Nat.lt_trichotomy p 2 with hp1 | rfl | hp3
  · have hp : p = 1 := by have := NeZero.pos p; omega
    subst hp
    rw [charPolyPhi_def, charPolyPhi_def, Matrix.det_fin_one, Matrix.det_fin_one,
      reducedPencilPoly_apply_eq, reducedPencilPoly_apply_eq, charPolyDependence_def,
      show (0 + 1 : Fin 1) = 0 from rfl]
    simp only [Fin.val_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, map_one,
      ↓reduceIte, mul_one, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      pow_one, map_sub]; ring
  · have hm (θ : ℝ) (i j : Fin 2) :
        reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg θ i j =
          match i, j with
          | 0, 0 => X ^ 2 + psiZero gx gv 0
          | 0, 1 => psiPos gx gv ρxPos ρvPos 0 +
              psiNeg gx gv ρxNeg ρvNeg 0 * C (Complex.exp (-Complex.I * θ))
          | 1, 0 => psiPos gx gv ρxPos ρvPos 1 * C (Complex.exp (Complex.I * θ)) +
              psiNeg gx gv ρxNeg ρvNeg 1
          | 1, 1 => X ^ 2 + psiZero gx gv 1 := by
      have h01 : ((1 : Fin 2) + 1 : Fin 2) = 0 := rfl
      have h11 : ((0 : Fin 2) + 1 : Fin 2) = 1 := rfl
      fin_cases i <;> fin_cases j <;> rw [reducedPencilPoly_apply_eq] <;>
        simp [h01, h11, add_comm]
    rw [charPolyPhi_def, charPolyPhi_def, Matrix.det_fin_two, Matrix.det_fin_two,
      hm φ 0 0, hm φ 0 1, hm φ 1 0, hm φ 1 1, hm 0 0 0, hm 0 0 1, hm 0 1 0, hm 0 1 1,
      charPolyDependence_def]
    simp only [Fin.isValue, Complex.ofReal_zero, mul_zero, Complex.exp_zero, map_one, mul_one,
      Fin.prod_univ_two, pow_two, map_sub]
    have hexp : C (Complex.exp (Complex.I * φ)) * C (Complex.exp (-Complex.I * φ)) = 1 := by
      rw [← map_mul, ← Complex.exp_add, show Complex.I * φ + -Complex.I * φ = 0 by ring,
        Complex.exp_zero, map_one]
    linear_combination -psiPos gx gv ρxPos ρvPos 1 * psiNeg gx gv ρxNeg ρvNeg 0 * hexp
  · classical
    let M := reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg
    let last : Fin p := ⟨p - 1, by omega⟩
    have h0last : (0 : Fin p) ≠ last := fun h ↦ by
      have := congrArg Fin.val h; dsimp [last] at this; omega
    have hsign_rot : ((Equiv.Perm.sign (finRotate p) : ℤ) : ℂ[X]) = -((-1 : ℂ[X]) ^ p) := by
      rw [sign_finRotate]
      have hpow : (-1 : ℂ[X]) ^ (p - 1) = -((-1 : ℂ[X]) ^ p) := by
        calc (-1 : ℂ[X]) ^ (p - 1) = -1 * -1 * (-1 : ℂ[X]) ^ (p - 1) := by ring
          _ = -((-1 : ℂ[X]) ^ ((p - 1) + 1)) := by rw [pow_succ]; ring
          _ = -((-1 : ℂ[X]) ^ p) := by rw [Nat.sub_add_cancel (by omega)]
      push_cast; exact hpow
    have hsign_symm : ((Equiv.Perm.sign (finRotate p).symm : ℤ) : ℂ[X]) =
        -((-1 : ℂ[X]) ^ p) := by
      rw [show (finRotate p).symm = (finRotate p)⁻¹ from rfl, Equiv.Perm.sign_inv, hsign_rot]
    let term : Equiv.Perm (Fin p) → ℂ[X] := fun σ ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ[X]) * (∏ j : Fin p, M φ (σ j) j - ∏ j : Fin p, M 0 (σ j) j)
    have hdiff : charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ -
        charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0 = ∑ σ : Equiv.Perm (Fin p), term σ := by
      rw [charPolyPhi_def, charPolyPhi_def, Matrix.det_apply, Matrix.det_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_; simp only [term, Units.smul_def, zsmul_eq_mul]; ring
    have hterm_other : ∀ σ : Equiv.Perm (Fin p), σ ≠ finRotate p → σ ≠ (finRotate p).symm →
        term σ = 0 := by
      intro σ hrot hsymm
      by_cases h0 : σ 0 = last <;> by_cases hlast : σ last = 0
      · have hprod (θ : ℝ) : ∏ j : Fin p, M θ (σ j) j = M θ last 0 * (M θ 0 last *
            ∏ j ∈ ((Finset.univ : Finset (Fin p)).erase 0).erase last, M θ (σ j) j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h0last.symm, Finset.mem_univ _⟩),
            h0, hlast]
        have hrest : (∏ j ∈ ((Finset.univ : Finset (Fin p)).erase 0).erase last, M φ (σ j) j) =
            ∏ j ∈ ((Finset.univ : Finset (Fin p)).erase 0).erase last, M 0 (σ j) j := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj1 := Finset.mem_erase.mp hj; have hj0 := Finset.mem_erase.mp hj1.2
          exact reducedPencilPoly_eq_at_zero_of_ne hp3 gx gv ρxPos ρxNeg ρvPos ρvNeg φ
            (fun ⟨_, h⟩ ↦ hj0.1 h) (fun ⟨_, h⟩ ↦ hj1.1 h)
        have hcorner : M φ last 0 * M φ 0 last = M 0 last 0 * M 0 0 last := by
          dsimp only [M]
          rw [reducedPencilPoly_botLeft_of_three_le hp3, reducedPencilPoly_topRight_of_three_le hp3,
            reducedPencilPoly_botLeft_of_three_le hp3, reducedPencilPoly_topRight_of_three_le hp3]
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, map_one, mul_one]
          have hexp : C (Complex.exp (Complex.I * φ)) * C (Complex.exp (-Complex.I * φ)) = 1 := by
            rw [← map_mul, ← Complex.exp_add, show Complex.I * φ + -Complex.I * φ = 0 by ring,
              Complex.exp_zero, map_one]
          linear_combination psiPos gx gv ρxPos ρvPos last * psiNeg gx gv ρxNeg ρvNeg 0 * hexp
        simp only [term, hprod φ, hprod 0, hrest, ← mul_assoc, hcorner, sub_self, mul_zero]
      · by_cases htri : ∀ j : Fin p, σ j = j ∨ σ j = j + 1 ∨ σ j = j - 1
        · exfalso
          have hinv : ∀ i : Fin p, σ.symm i = i ∨ σ.symm i = i + 1 ∨ σ.symm i = i - 1 := fun i ↦ by
            rcases htri (σ.symm i) with h | h | h
            · exact Or.inl (h.symm.trans (σ.apply_symm_apply i))
            · exact Or.inr (Or.inr (eq_sub_of_add_eq (h.symm.trans (σ.apply_symm_apply i))))
            · exact Or.inr (Or.inl (eq_add_of_sub_eq (h.symm.trans (σ.apply_symm_apply i))))
          have hsymm_last : σ.symm last = 0 := by rw [← h0, σ.symm_apply_apply]
          exact hsymm (by rw [← perm_eq_finRotate_of_tridiag hp3 hinv
            (fun heq ↦ hlast ((congrArg σ heq).symm.trans (σ.apply_symm_apply 0)))
            hsymm_last, Equiv.symm_symm])
        · exact prod_diff_eq_zero_of_not_tridiag gx gv ρxPos ρxNeg ρvPos ρvNeg φ htri
      · by_cases htri : ∀ j : Fin p, σ j = j ∨ σ j = j + 1 ∨ σ j = j - 1
        · exact absurd (perm_eq_finRotate_of_tridiag hp3 htri h0 hlast) hrot
        · exact prod_diff_eq_zero_of_not_tridiag gx gv ρxPos ρxNeg ρvPos ρvNeg φ htri
      · have heq : ∀ j : Fin p, M φ (σ j) j = M 0 (σ j) j := fun j ↦
          reducedPencilPoly_eq_at_zero_of_ne hp3 gx gv ρxPos ρxNeg ρvPos ρvNeg φ
            (fun ⟨hs, hj⟩ ↦ h0 (by rw [← hj, hs]))
            (fun ⟨hs, hj⟩ ↦ hlast (by change j = last at hj; rw [← hj, hs]))
        simp [term, Finset.prod_congr rfl fun j _ ↦ heq j]
    have hrot_ne : finRotate p ≠ (finRotate p).symm := fun h ↦ by
      have h0 := congrFun (congrArg DFunLike.coe h) 0
      rw [finRotate_apply, finRotate_symm_apply, zero_add,
        (eq_sub_of_add_eq fin_last_add_one).symm] at h0
      exact fin_last_ne_one hp3 h0.symm
    have hsum : (∑ σ : Equiv.Perm (Fin p), term σ) =
        term (finRotate p) + term (finRotate p).symm := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (finRotate p)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrot_ne.symm, Finset.mem_univ _⟩),
        Finset.sum_eq_zero fun σ hσ ↦ hterm_other σ
          (Finset.mem_erase.mp (Finset.mem_erase.mp hσ).2).1 (Finset.mem_erase.mp hσ).1,
        add_zero]
    have hprod_rot (θ : ℝ) : (∏ j : Fin p, M θ (finRotate p j) j) =
        C (Complex.exp (-Complex.I * θ)) * ∏ α : Fin p, psiNeg gx gv ρxNeg ρvNeg α := by
      have hentry : ∀ j : Fin p, M θ (finRotate p j) j =
          (if j = last then C (Complex.exp (-Complex.I * θ)) else 1) *
            psiNeg gx gv ρxNeg ρvNeg (finRotate p j) := fun j ↦ by
        rw [finRotate_apply]
        by_cases hj : j = last
        · subst hj; rw [fin_last_add_one, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
          simpa [M, mul_comm] using reducedPencilPoly_topRight_of_three_le hp3
            gx gv ρxPos ρxNeg ρvPos ρvNeg θ
        · rw [ite_eq_right_iff.2 fun h ↦ absurd h hj, one_mul]
          have hj1 : (j : ℕ) + 1 < p := by
            have := j.isLt; have : (j : ℕ) ≠ p - 1 := fun hval ↦ hj (Fin.ext hval); omega
          rw [show M θ (j + 1) j = reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg θ (j + 1) j
            from rfl, reducedPencilPoly_apply_eq]
          simp [(fin_add_one_ne_self (by omega) j).symm, fin_add_one_ne_add_two hp3 j,
            show ((j + 1 : Fin p) : ℕ) ≠ 0 by rw [fin_add_one_val_of_lt hj1]; omega]
      simp_rw [hentry, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simpa using congrArg (C (Complex.exp (-Complex.I * θ)) * ·)
        (Equiv.prod_comp (finRotate p) (fun α ↦ psiNeg gx gv ρxNeg ρvNeg α))
    have hprod_symm (θ : ℝ) : (∏ j : Fin p, M θ ((finRotate p).symm j) j) =
        C (Complex.exp (Complex.I * θ)) * ∏ α : Fin p, psiPos gx gv ρxPos ρvPos α := by
      have hentry : ∀ j : Fin p, M θ ((finRotate p).symm j) j =
          (if j = 0 then C (Complex.exp (Complex.I * θ)) else 1) *
            psiPos gx gv ρxPos ρvPos ((finRotate p).symm j) := fun j ↦ by
        rw [finRotate_symm_apply]
        by_cases hj : j = 0
        · subst hj; rw [(eq_sub_of_add_eq fin_last_add_one).symm,
            ite_eq_left_iff.2 fun h ↦ absurd rfl h]
          simpa [M, mul_comm] using reducedPencilPoly_botLeft_of_three_le hp3
            gx gv ρxPos ρxNeg ρvPos ρvNeg θ
        · rw [ite_eq_right_iff.2 fun h ↦ absurd h hj, one_mul]
          rw [show M θ (j - 1) j = reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg θ (j - 1) j
            from rfl, reducedPencilPoly_apply_eq]
          have hne1 : j - 1 ≠ j := fun h ↦
            fin_add_one_ne_self (by omega) (j - 1) (by simpa [sub_add_cancel] using h)
          have hne2 : j - 1 ≠ j + 1 := fun h ↦
            fin_add_one_ne_add_two hp3 (j - 1) (by simpa [sub_add_cancel] using h)
          simp [hne1, hne2, show (j : ℕ) ≠ 0 from fun hval ↦ hj (Fin.ext hval)]
      simp_rw [hentry, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simpa using congrArg (C (Complex.exp (Complex.I * θ)) * ·)
        (Equiv.prod_comp (finRotate p).symm (fun α ↦ psiPos gx gv ρxPos ρvPos α))
    have ht1 : term (finRotate p) = (-1 : ℂ[X]) ^ p *
        (C (1 - Complex.exp (-Complex.I * φ)) * ∏ α : Fin p, psiNeg gx gv ρxNeg ρvNeg α) := by
      simp only [term, hsign_rot, hprod_rot φ, hprod_rot 0, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, map_one, one_mul, map_sub]; ring
    have ht2 : term (finRotate p).symm = (-1 : ℂ[X]) ^ p *
        (C (1 - Complex.exp (Complex.I * φ)) * ∏ α : Fin p, psiPos gx gv ρxPos ρvPos α) := by
      simp only [term, hsign_symm, hprod_symm φ, hprod_symm 0, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, map_one, one_mul, map_sub]; ring
    apply eq_add_of_sub_eq'
    rw [hdiff, hsum, ht1, ht2, charPolyDependence_def]; ring

/-- Evaluation form of `charPolyPhi_eq_zero_add` at `ν : ℂ`. -/
theorem eval_charPolyPhi_eq_zero_add {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (φ : ℝ) (ν : ℂ) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval ν =
      (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0).eval ν +
        (-1 : ℂ) ^ p * (charPolyDependence gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval ν := by
  rw [charPolyPhi_eq_zero_add gx gv ρxPos ρxNeg ρvPos ρvNeg φ]; simp

end Prop24

/-! ### 5. Corollary 2.6: Higher Derivatives of `P_φ` at `φ = 0` -/

section Cor25

private lemma iteratedDeriv_cexp_const_mul_ofReal (c : ℂ) (k : ℕ) (φ : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ Complex.exp (c * x)) φ = c ^ k * Complex.exp (c * φ) := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    have hderiv : deriv (fun x : ℝ ↦ Complex.exp (c * x)) =
        fun x : ℝ ↦ c * Complex.exp (c * x) := by
      funext x; have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (hasDerivAt_id x |>.ofReal_comp).const_mul c
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (x : ℂ)) * c) x := (Complex.hasDerivAt_exp (c * x)).comp x h1
      rw [h2.deriv, mul_comm]
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih]; ring

private lemma contDiff_cexp_const_mul_ofReal (c : ℂ) (k : ℕ) :
    ContDiff ℝ k (fun φ : ℝ ↦ Complex.exp (c * φ)) :=
  (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).of_le le_top

private lemma iteratedDeriv_linear_cexp {k : ℕ} (hk : 1 ≤ k) (a₀ a₁ a₂ : ℂ) :
    iteratedDeriv k (fun φ : ℝ ↦
        a₀ + (1 - Complex.exp (Complex.I * φ)) * a₁ + (1 - Complex.exp (-Complex.I * φ)) * a₂)
      0 = -(Complex.I ^ k * a₁) - (-Complex.I) ^ k * a₂ := by
  have hc (c : ℂ) (v : ℂ) :
      ContDiffAt ℝ k (fun φ : ℝ ↦ (1 - Complex.exp (c * φ)) * v) 0 :=
    ((contDiff_const.sub (contDiff_cexp_const_mul_ofReal c k)).mul contDiff_const).contDiffAt
  have hf (c v : ℂ) :
      iteratedDeriv k (fun φ : ℝ ↦ (1 - Complex.exp (c * φ)) * v) 0 = -(c ^ k * v) := by
    rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_sub hk, iteratedDeriv_neg,
      iteratedDeriv_cexp_const_mul_ofReal, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, neg_mul]
  have hrew : (fun φ : ℝ ↦ a₀ + (1 - Complex.exp (Complex.I * φ)) * a₁ +
      (1 - Complex.exp (-Complex.I * φ)) * a₂) =
      fun φ : ℝ ↦ a₀ + ((1 - Complex.exp (Complex.I * φ)) * a₁ +
        (1 - Complex.exp (-Complex.I * φ)) * a₂) := by funext φ; ring
  rw [hrew, iteratedDeriv_const_add hk,
    iteratedDeriv_fun_add (hc Complex.I a₁) (hc (-Complex.I) a₂), hf, hf]; ring

/-- Evaluation form: for `1 ≤ k`, the `k`-th derivative of `φ ↦ (charPolyPhi ... φ).eval ν` at
`φ = 0` equals `(-1)^(p+1) i^k ∏ ψ_1(ν) + (-1)^(p+1) (-i)^k ∏ ψ_{-1}(ν)`. -/
theorem iteratedDeriv_eval_charPolyPhi_zero {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) {k : ℕ} (hk : 1 ≤ k) (ν : ℂ) :
    iteratedDeriv k (fun φ : ℝ ↦ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval ν) 0 =
      (-1 : ℂ) ^ (p + 1) * Complex.I ^ k * (∏ α : Fin p, (psiPos gx gv ρxPos ρvPos α).eval ν) +
        (-1 : ℂ) ^ (p + 1) * (-Complex.I) ^ k *
          (∏ α : Fin p, (psiNeg gx gv ρxNeg ρvNeg α).eval ν) := by
  let a₁ := ∏ α : Fin p, (psiPos gx gv ρxPos ρvPos α).eval ν
  let a₂ := ∏ α : Fin p, (psiNeg gx gv ρxNeg ρvNeg α).eval ν
  let p₀ := (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0).eval ν
  have hfun : (fun φ : ℝ ↦ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval ν) =
      fun φ : ℝ ↦ p₀ + (-1 : ℂ) ^ p * ((1 - Complex.exp (Complex.I * φ)) * a₁ +
        (1 - Complex.exp (-Complex.I * φ)) * a₂) := by
    funext φ; rw [eval_charPolyPhi_eq_zero_add, eval_charPolyDependence]
  rw [hfun, iteratedDeriv_const_add hk, iteratedDeriv_const_mul_field]
  have hlin := iteratedDeriv_linear_cexp hk 0 a₁ a₂; simp only [zero_add] at hlin
  rw [hlin, pow_succ]; ring

/-- Coefficient form: for `1 ≤ k`, the `k`-th derivative of `φ ↦ (charPolyPhi ... φ).coeff m` at
`φ = 0` matches the `m`-th coefficient of the differentiated coupling products. -/
theorem iteratedDeriv_coeff_charPolyPhi_zero {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun φ : ℝ ↦ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).coeff m) 0 =
      (-1 : ℂ) ^ (p + 1) * Complex.I ^ k * (∏ α : Fin p, psiPos gx gv ρxPos ρvPos α).coeff m +
        (-1 : ℂ) ^ (p + 1) * (-Complex.I) ^ k *
          (∏ α : Fin p, psiNeg gx gv ρxNeg ρvNeg α).coeff m := by
  let c₁ := (∏ α : Fin p, psiPos gx gv ρxPos ρvPos α).coeff m
  let c₂ := (∏ α : Fin p, psiNeg gx gv ρxNeg ρvNeg α).coeff m
  let c₀ := (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0).coeff m
  have hfun : (fun φ : ℝ ↦ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).coeff m) =
      fun φ : ℝ ↦ c₀ + (-1 : ℂ) ^ p * ((1 - Complex.exp (Complex.I * φ)) * c₁ +
        (1 - Complex.exp (-Complex.I * φ)) * c₂) := by
    funext φ; rw [charPolyPhi_eq_zero_add, Polynomial.coeff_add, charPolyDependence_def,
      show ((-1 : ℂ[X]) ^ p) = C ((-1 : ℂ) ^ p) by rw [← map_one C, ← map_neg, ← map_pow]]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add]; rfl
  rw [hfun, iteratedDeriv_const_add hk, iteratedDeriv_const_mul_field]
  have hlin := iteratedDeriv_linear_cexp hk 0 c₁ c₂; simp only [zero_add] at hlin
  rw [hlin, pow_succ]; ring

/-- Taylor coefficient formula `a_{mk}` for `1 ≤ k`. -/
theorem charPolyCoeffTaylor_eq {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg m k =
      ((k.factorial : ℂ)⁻¹) *
        ((-1 : ℂ) ^ (p + 1) * Complex.I ^ k * (∏ α : Fin p, psiPos gx gv ρxPos ρvPos α).coeff m +
          (-1 : ℂ) ^ (p + 1) * (-Complex.I) ^ k *
            (∏ α : Fin p, psiNeg gx gv ρxNeg ρvNeg α).coeff m) := by rw [charPolyCoeffTaylor_def,
    iteratedDeriv_coeff_charPolyPhi_zero gx gv ρxPos ρxNeg ρvPos ρvNeg m hk]

/-- Hypothesis-sharpness witness for `1 ≤ k` in `iteratedDeriv_eval_charPolyPhi_zero`: at `k = 0`
and `ν = 0` for `p = 1`, `gx = ![1]`, `gv = ![1]`, `ρxPos = ρxNeg = ρvPos = ρvNeg = ![-1/2]`,
the `0`-th derivative equals `0` whereas the derivative formula evaluates to `-1 ≠ 0`. -/
theorem not_iteratedDeriv_zero_eval_charPolyPhi_zero :
    let gx : Fin 1 → ℝ := ![1]; let gv : Fin 1 → ℝ := ![1]
    let ρxPos : Fin 1 → ℝ := ![(-1 / 2)]; let ρxNeg : Fin 1 → ℝ := ![(-1 / 2)]
    let ρvPos : Fin 1 → ℝ := ![(-1 / 2)]; let ρvNeg : Fin 1 → ℝ := ![(-1 / 2)]
    (∀ α, ρxNeg α + 1 + ρxPos α = 0) ∧ (∀ α, ρvNeg α + 1 + ρvPos α = 0) ∧
      iteratedDeriv 0 (fun φ : ℝ ↦ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval 0) 0 = 0 ∧
      (-1 : ℂ) ^ (1 + 1) * Complex.I ^ 0 *
          (∏ α : Fin 1, (psiPos gx gv ρxPos ρvPos α).eval 0) +
        (-1 : ℂ) ^ (1 + 1) * (-Complex.I) ^ 0 *
          (∏ α : Fin 1, (psiNeg gx gv ρxNeg ρvNeg α).eval 0) = -1 ∧
      iteratedDeriv 0 (fun φ : ℝ ↦ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval 0) 0 ≠
        (-1 : ℂ) ^ (1 + 1) * Complex.I ^ 0 *
            (∏ α : Fin 1, (psiPos gx gv ρxPos ρvPos α).eval 0) +
          (-1 : ℂ) ^ (1 + 1) * (-Complex.I) ^ 0 *
            (∏ α : Fin 1, (psiNeg gx gv ρxNeg ρvNeg α).eval 0) := by
  intro gx gv ρxPos ρxNeg ρvPos ρvNeg
  have hx : ∀ α : Fin 1, ρxNeg α + 1 + ρxPos α = 0 := fun α ↦ by
    fin_cases α; simp [ρxNeg, ρxPos]; norm_num
  have hv : ∀ α : Fin 1, ρvNeg α + 1 + ρvPos α = 0 := fun α ↦ by
    fin_cases α; simp [ρvNeg, ρvPos]; norm_num
  have hlhs : iteratedDeriv 0
      (fun φ : ℝ ↦ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval 0) 0 = 0 := by
    rw [iteratedDeriv_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      coeff_zero_charPolyPhi_zero gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv]
  have hrhs : (-1 : ℂ) ^ (1 + 1) * Complex.I ^ 0 *
      (∏ α : Fin 1, (psiPos gx gv ρxPos ρvPos α).eval 0) + (-1 : ℂ) ^ (1 + 1) *
      (-Complex.I) ^ 0 * (∏ α : Fin 1, (psiNeg gx gv ρxNeg ρvNeg α).eval 0) = -1 := by
    simp [gx, ρxPos, ρxNeg]
  refine ⟨hx, hv, hlhs, hrhs, ?_⟩; rw [hlhs, hrhs]; norm_num

end Cor25

end Papers.arxiv_2102_09020
