module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "Verification of the Jacobian Conjecture for d-linear maps in two variables",
arXiv:2111.10739 (v1), https://arxiv.org/abs/2111.10739. Original paper copyright (c) 2021 Mario
DeFranco, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2111_10739.FernIdeal
public import Papers.arxiv_2111_10739.FormalInverse

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Universal Ideal Membership and Verification of the Jacobian Conjecture for $d$-Linear Maps

This module proves the main verification theorems of Mario DeFranco,
*Verification of the Jacobian Conjecture for $d$-linear maps in two variables*
(`arXiv:2111.10739v1`), Section 3 (``), Theorem ``,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10739.fernIdeal_le_jacobianIdeal`: the height-`2` fern ideal is contained in
  the Jacobian ideal `jacobianIdeal d 2` (`1 ≤ d`).
- `Papers.arxiv_2111_10739.coeff_invHomog_mem_jacobianIdeal`,
  `Papers.arxiv_2111_10739.coeff_univFormalInverse_mem_jacobianIdeal`,
  `Papers.arxiv_2111_10739.coeff_txExp_univFormalInverse_mem_jacobianIdeal`,
  `Papers.arxiv_2111_10739.finite_coeff_univFormalInverse_notMem_jacobianIdeal`: all coefficients
  of `univFormalInverse d 2 i` of $t$-degree $> d$ (and hence all but finitely many coefficients)
  belong to `jacobianIdeal d 2` (`1 ≤ d`).
- `Papers.arxiv_2111_10739.deg_eq_of_coeff_txExp_univFormalInverse_ne_zero`: the leaf-degree
  identity $\sum_j \alpha(j) = 1 + (d - 1)(N / d)$ for nonzero coefficients of
  `univFormalInverse d n i`.
- `Papers.arxiv_2111_10739.isPolyInverse_dLinearPoly_fin_two`,
  `Papers.arxiv_2111_10739.eq_dLinearPolyTruncInv_of_subst_dLinearPoly_fin_two`,
  `Papers.arxiv_2111_10739.eq_dLinearPolyTruncInv_of_subst_fin_two`: for `2 ≤ d` and `t ≠ 0`,
  `dLinearPolyTruncInv d t A` is the explicit polynomial inverse and unique formal power series
  inverse of `dLinearPoly d t A`.
- `Papers.arxiv_2111_10739.hasPolyInverse_dLinearPoly_fin_two`,
  `Papers.arxiv_2111_10739.formalInverse_isPoly_dLinearPoly_fin_two`,
  `Papers.arxiv_2111_10739.hasPolyInverse_of_isDLinearPoly_fin_two`,
  `Papers.arxiv_2111_10739.exists_poly_inverse_dLinearMap_fin_two`: Theorem 2
  (``) for all `1 ≤ d` in both polynomial-map and formal-power-series forms.
- `Papers.arxiv_2111_10739.nonvacuity_dLinearPoly_fin_two`,
  `Papers.arxiv_2111_10739.nonvacuity_dLinearPoly_fin_two_deg_one`: concrete non-vacuous
  witnesses for all `2 ≤ d` and for `d = 1`.

## Source correspondence

- `arXiv:2111.10739v1`, Section 1 (``, `main.tex:73`) and Section 3
  (``, Theorem ``, `main.tex:377-390`):
  `fernIdeal_le_jacobianIdeal`, `coeff_univFormalInverse_mem_jacobianIdeal`,
  `finite_coeff_univFormalInverse_notMem_jacobianIdeal`,
  `deg_eq_of_coeff_txExp_univFormalInverse_ne_zero`, `isPolyInverse_dLinearPoly_fin_two`,
  `hasPolyInverse_dLinearPoly_fin_two`, `formalInverse_isPoly_dLinearPoly_fin_two`,
  `hasPolyInverse_of_isDLinearPoly_fin_two`, `exists_poly_inverse_dLinearMap_fin_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_10739

/-! ### 1. Universal Ideal Membership in $R[[t, x]]$ -/

section UniversalIdealMembership

/-- For `1 ≤ d` and `i : Fin 2`, the height-`2` fern ideal `fernIdeal d 2 i` is contained in the
Jacobian ideal `jacobianIdeal d 2`. -/
theorem fernIdeal_le_jacobianIdeal {d : ℕ} (hd : 1 ≤ d) (i : Fin 2) :
    fernIdeal d 2 i ≤ jacobianIdeal d 2 := by
  rw [fernIdeal_def, Ideal.span_le]
  rintro _ ⟨u₂, ν, rfl⟩
  exact fernWeight_mem_jacobianIdeal hd i u₂ ν

/-- Every coefficient of the `M`-th homogeneous tree component `invHomog d 2 M i` lies in
`jacobianIdeal d 2` whenever `1 ≤ d` and `2 ≤ M`. -/
theorem coeff_invHomog_mem_jacobianIdeal {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    (i : Fin 2) (α : Fin 2 →₀ ℕ) :
    (invHomog d 2 M i).coeff α ∈ jacobianIdeal d 2 :=
  fernIdeal_le_jacobianIdeal hd i (coeff_invHomog_mem_fernSpan hd hM i α)

/-- Every coefficient of `univFormalInverse d 2 i` with $t$-exponent strictly greater than `d`
belongs to `jacobianIdeal d 2` (`1 ≤ d`). -/
theorem coeff_univFormalInverse_mem_jacobianIdeal {d : ℕ} (hd : 1 ≤ d) (i : Fin 2)
    {m : Option (Fin 2) →₀ ℕ} (hm : d < m none) :
    (univFormalInverse d 2 i).coeff m ∈ jacobianIdeal d 2 := by
  rw [coeff_univFormalInverse]
  split_ifs with h
  · have hM : 2 ≤ m none / d := by
      rcases h.2 with ⟨k, hk⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k ≤ 1 := by omega
        have : d * k ≤ d * 1 := Nat.mul_le_mul_left d hk1
        omega
      rw [hk, Nat.mul_div_cancel_left k (by omega : 0 < d)]
      exact hk2
    exact coeff_invHomog_mem_jacobianIdeal hd hM i m.some
  · exact (jacobianIdeal d 2).zero_mem

/-- Coefficient form of `coeff_univFormalInverse_mem_jacobianIdeal` indexed by `txExp N α`. -/
theorem coeff_txExp_univFormalInverse_mem_jacobianIdeal {d N : ℕ} (hd : 1 ≤ d) (hN : d < N)
    (i : Fin 2) (α : Fin 2 → ℕ) :
    (univFormalInverse d 2 i).coeff (txExp N α) ∈ jacobianIdeal d 2 := by
  refine coeff_univFormalInverse_mem_jacobianIdeal hd i ?_
  rw [txExp_none]
  exact hN

/-- Leaf-degree relation (`main.tex:383`): if the `txExp N α`-coefficient of
`univFormalInverse d n i` is nonzero (`1 ≤ d`), then `d ∣ N` and
$\sum_{j} \alpha(j) = 1 + (d - 1)(N / d)$. -/
theorem deg_eq_of_coeff_txExp_univFormalInverse_ne_zero {d n N : ℕ} (hd : 1 ≤ d)
    (i : Fin n) {α : Fin n → ℕ}
    (h : (univFormalInverse d n i).coeff (txExp N α) ≠ 0) :
    d ∣ N ∧ ∑ j : Fin n, α j = 1 + (d - 1) * (N / d) := by
  rw [coeff_univFormalInverse, txExp_none] at h
  have hdvd : d ∣ N := by
    by_contra hndvd
    simp [hd, hndvd] at h
  refine ⟨hdvd, ?_⟩
  simp only [hd, hdvd, and_self, ↓reduceIte] at h
  have hmem : (txExp N α).some ∈ (invHomog d n (N / d) i).support :=
    MvPolynomial.mem_support_iff.mpr h
  have hdeg := deg_eq_of_mem_support_invHomog hd i hmem
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg
  simpa [Finsupp.some_apply, txExp_some, Nat.mul_comm] using hdeg

/-- **Almost All Coefficients Lie in $J_{d,2}$** (`arXiv:2111.10739v1`, Section 1 & Theorem 2):
for every `1 ≤ d` and `i : Fin 2`, all but finitely many coefficients of `univFormalInverse d 2 i`
belong to `jacobianIdeal d 2`. -/
theorem finite_coeff_univFormalInverse_notMem_jacobianIdeal {d : ℕ} (hd : 1 ≤ d) (i : Fin 2) :
    { m : Option (Fin 2) →₀ ℕ |
      (univFormalInverse d 2 i).coeff m ∉ jacobianIdeal d 2 }.Finite := by
  classical
  let S : Finset (Option (Fin 2) →₀ ℕ) :=
    (({0, d} : Finset ℕ) ×ˢ
        ((invHomog d 2 0 i).support ∪ (invHomog d 2 1 i).support)).image
      fun p ↦ txExp p.1 (fun j ↦ p.2 j)
  refine S.finite_toSet.subset fun m hm ↦ Finset.mem_coe.mpr ?_
  have hne : (univFormalInverse d 2 i).coeff m ≠ 0 :=
    fun h0 ↦ hm (h0.symm ▸ (jacobianIdeal d 2).zero_mem)
  have hle : m none ≤ d := by
    by_contra hgt
    exact hm (coeff_univFormalInverse_mem_jacobianIdeal hd i (Nat.lt_of_not_ge hgt))
  rw [coeff_univFormalInverse] at hne
  have hdvd : d ∣ m none := by
    by_contra hndvd
    simp [hd, hndvd] at hne
  simp only [hd, hdvd, and_self, ↓reduceIte] at hne
  have hmn : m none = 0 ∨ m none = d := by
    rcases hdvd with ⟨k, hk⟩
    have hk1 : k ≤ 1 := by
      by_contra hgt
      have : d * 2 ≤ d * k := Nat.mul_le_mul_left d (by omega)
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · left; simp [hk]
    · right; simp [hk]
  have hsupp : m.some ∈ (invHomog d 2 0 i).support ∪ (invHomog d 2 1 i).support := by
    rw [Finset.mem_union, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
    rcases hmn with h0 | hd_eq
    · left; simpa [h0] using hne
    · right; simpa [hd_eq, Nat.div_self (by omega : 0 < d)] using hne
  refine Finset.mem_image.mpr ⟨(m none, m.some), Finset.mem_product.mpr ⟨?_, hsupp⟩, ?_⟩
  · rcases hmn with h0 | hd_eq
    · simp [h0]
    · simp [hd_eq]
  · ext o
    cases o with
    | none => simp [txExp_none]
    | some j => simp [txExp_some, Finsupp.some_apply]

end UniversalIdealMembership

/-! ### 2. Verification of the Jacobian Conjecture for $d$-Linear Maps in Two Variables -/

section MainVerification

/-- **Explicit Polynomial Inverse for $d \ge 2$** (`arXiv:2111.10739v1`,
Theorem ``): for `2 ≤ d`, nonzero `t : ℂ`, and `A : Matrix (Fin 2) (Fin 2) ℂ`
such that $\det(D(f)(x)) = 1$ for all $x \in \mathbb{C}^2$, the truncated tree polynomial
`dLinearPolyTruncInv d t A` is a two-sided polynomial inverse of `dLinearPoly d t A`. -/
theorem isPolyInverse_dLinearPoly_fin_two {d : ℕ} (hd : 2 ≤ d) {t : ℂ} (ht : t ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : ∀ x : Fin 2 → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly d t A) x).det = 1) :
    MvPolynomial.IsPolyInverse (dLinearPoly d t A) (dLinearPolyTruncInv d t A) := by
  refine isPolyInverse_dLinearPoly_of_fernWeight_eq_zero (by omega : 1 ≤ d) t A fun i u₂ ν ↦ ?_
  exact evalMatrix_eq_zero_of_mem_jacobianIdeal hd ht hdet
    (fernWeight_mem_jacobianIdeal (by omega : 1 ≤ d) i u₂ ν)

/-- For `2 ≤ d` and `t ≠ 0` with unit Jacobian determinant on $\mathbb{C}^2$, every formal power
series right inverse of `dLinearPoly d t A` with zero constant term equals
`dLinearPolyTruncInv d t A`. -/
theorem eq_dLinearPolyTruncInv_of_subst_dLinearPoly_fin_two {d : ℕ} (hd : 2 ≤ d)
    {t : ℂ} (ht : t ≠ 0) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : ∀ x : Fin 2 → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly d t A) x).det = 1)
    {g : Fin 2 → MvPowerSeries (Fin 2) ℂ}
    (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0)
    (hsubst : ∀ i, MvPowerSeries.subst g
      (dLinearPoly d t A i : MvPowerSeries (Fin 2) ℂ) = MvPowerSeries.X i) :
    g = fun i ↦ (dLinearPolyTruncInv d t A i : MvPowerSeries (Fin 2) ℂ) := by
  refine eq_dLinearPolyTruncInv_of_subst_dLinearPoly_eq (by omega : 1 ≤ d) t A (fun i M hM ↦ ?_)
    hg0 hsubst
  exact invHomog_map_evalMatrix_eq_zero_of_fernWeight_eq_zero (by omega : 1 ≤ d) hM A i fun u₂ ν ↦
    evalMatrix_eq_zero_of_mem_jacobianIdeal hd ht hdet
      (fernWeight_mem_jacobianIdeal (by omega : 1 ≤ d) i u₂ ν)

/-- For `2 ≤ d` and `t ≠ 0` with unit Jacobian determinant on $\mathbb{C}^2$, every formal power
series left inverse of `dLinearPoly d t A` equals `dLinearPolyTruncInv d t A`. -/
theorem eq_dLinearPolyTruncInv_of_subst_fin_two {d : ℕ} (hd : 2 ≤ d)
    {t : ℂ} (ht : t ≠ 0) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : ∀ x : Fin 2 → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly d t A) x).det = 1)
    {g : Fin 2 → MvPowerSeries (Fin 2) ℂ}
    (hsubst : ∀ i, MvPowerSeries.subst
      (fun j ↦ (dLinearPoly d t A j : MvPowerSeries (Fin 2) ℂ)) (g i) = MvPowerSeries.X i) :
    g = fun i ↦ (dLinearPolyTruncInv d t A i : MvPowerSeries (Fin 2) ℂ) := by
  refine eq_dLinearPolyTruncInv_of_subst_eq (by omega : 1 ≤ d) t A (fun i M hM ↦ ?_) hsubst
  exact invHomog_map_evalMatrix_eq_zero_of_fernWeight_eq_zero (by omega : 1 ≤ d) hM A i fun u₂ ν ↦
    evalMatrix_eq_zero_of_mem_jacobianIdeal hd ht hdet
      (fernWeight_mem_jacobianIdeal (by omega : 1 ≤ d) i u₂ ν)

private lemma coe_aeval_mvPoly {σ τ R : Type*} [CommRing R] (g : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) : (MvPolynomial.aeval g p : MvPowerSeries τ R) =
      MvPolynomial.aeval (fun s ↦ (g s : MvPowerSeries τ R)) p := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp [MvPolynomial.algebraMap_eq, MvPowerSeries.c_eq_algebraMap]
  | add _ _ hp hq =>
    rw [map_add, map_add, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_add,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, hp, hq]
  | mul_X _ _ hp =>
    rw [map_mul, map_mul, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_mul,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, hp]

private lemma linearPoly_apply {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j).coeff 0 = 0 := by
  simp [MvPolynomial.coeff_C_mul]

private lemma compPoly_linear {K : Type*} [CommRing K] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) K) :
    MvPolynomial.compPoly (fun i ↦ ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j)
        (fun i ↦ ∑ j : Fin n, MvPolynomial.C (N i j) * MvPolynomial.X j) =
      fun i ↦ ∑ k : Fin n, MvPolynomial.C ((M * N) i k) * MvPolynomial.X k := by
  funext i
  rw [MvPolynomial.compPoly_apply, map_sum]
  simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
    Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma dLinearPoly_one_eq_linear {K : Type*} [CommRing K] {n : ℕ}
    (t : K) (A : Matrix (Fin n) (Fin n) K) :
    dLinearPoly 1 t A =
      fun i ↦ ∑ j : Fin n, MvPolynomial.C ((1 - t • A) i j) * MvPolynomial.X j := by
  funext i
  rw [dLinearPoly_apply, pow_one, Finset.mul_sum]
  have h1 : (MvPolynomial.X i : MvPolynomial (Fin n) K) =
      ∑ j : Fin n, MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) K) i j) * MvPolynomial.X j := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul]
  ring

private lemma isPolyInverse_dLinearPoly_one {t : ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : ∀ x : Fin 2 → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly 1 t A) x).det = 1) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1 - t • A
    let Q : Fin 2 → MvPolynomial (Fin 2) ℂ :=
      fun i ↦ ∑ j : Fin 2, MvPolynomial.C (M⁻¹ i j) * MvPolynomial.X j
    MvPolynomial.IsPolyInverse (dLinearPoly 1 t A) Q ∧ ∀ i, (Q i).coeff 0 = 0 := by
  intro M Q
  have hJ : (TauCeti.jacobiMatrixAt (dLinearPoly 1 t A) 0) = M := by
    ext i j
    rw [jacobiMatrixAt_dLinearPoly_apply le_rfl]
    simp only [M, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  have hMdet : M.det = 1 := by rw [← hJ]; exact hdet 0
  have hunit : IsUnit M.det := by rw [hMdet]; exact isUnit_one
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hM'M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hX : (fun i : Fin 2 ↦
      ∑ j : Fin 2, MvPolynomial.C ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j) * MvPolynomial.X j) =
      MvPolynomial.X := by
    funext i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro h; exact (h (Finset.mem_univ i)).elim
  refine ⟨?_, fun i ↦ linearPoly_apply M⁻¹ i⟩
  rw [MvPolynomial.isPolyInverse_def, dLinearPoly_one_eq_linear]
  refine ⟨?_, ?_⟩
  · change MvPolynomial.compPoly Q
      (fun i ↦ ∑ j : Fin 2, MvPolynomial.C (M i j) * MvPolynomial.X j) = MvPolynomial.X
    rw [compPoly_linear, hM'M, hX]
  · change MvPolynomial.compPoly
      (fun i ↦ ∑ j : Fin 2, MvPolynomial.C (M i j) * MvPolynomial.X j) Q = MvPolynomial.X
    rw [compPoly_linear, hMM, hX]

private lemma formalInverse_eq_of_isPolyInverse {K : Type*} [CommRing K] {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n) K} (hPQ : MvPolynomial.IsPolyInverse P Q)
    (hP0 : ∀ i, (P i).coeff 0 = 0) (hQ0 : ∀ i, (Q i).coeff 0 = 0) :
    (∀ g : Fin n → MvPowerSeries (Fin n) K,
        (∀ i, MvPowerSeries.constantCoeff (g i) = 0) →
        (∀ i, MvPowerSeries.subst g (P i : MvPowerSeries (Fin n) K) = MvPowerSeries.X i) →
        g = fun i ↦ (Q i : MvPowerSeries (Fin n) K)) ∧
      (∀ g : Fin n → MvPowerSeries (Fin n) K,
        (∀ i, MvPowerSeries.subst (fun j ↦ (P j : MvPowerSeries (Fin n) K)) (g i) =
          MvPowerSeries.X i) →
        g = fun i ↦ (Q i : MvPowerSeries (Fin n) K)) := by
  have hp : MvPowerSeries.HasSubst (fun j ↦ (P j : MvPowerSeries (Fin n) K)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, hP0 j]
  have hq : MvPowerSeries.HasSubst (fun j ↦ (Q j : MvPowerSeries (Fin n) K)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, hQ0 j]
  have hQP_sub (i : Fin n) : MvPowerSeries.subst (fun j ↦ (P j : MvPowerSeries (Fin n) K))
      (Q i : MvPowerSeries (Fin n) K) = MvPowerSeries.X i := by
    have h := congrFun ((MvPolynomial.isPolyInverse_def P Q).mp hPQ).1 i
    rw [MvPolynomial.compPoly_apply] at h
    rw [MvPowerSeries.subst_coe, ← coe_aeval_mvPoly, h, MvPolynomial.coe_X]
  have hPQ_sub (i : Fin n) : MvPowerSeries.subst (fun j ↦ (Q j : MvPowerSeries (Fin n) K))
      (P i : MvPowerSeries (Fin n) K) = MvPowerSeries.X i := by
    have h := congrFun ((MvPolynomial.isPolyInverse_def P Q).mp hPQ).2 i
    rw [MvPolynomial.compPoly_apply] at h
    rw [MvPowerSeries.subst_coe, ← coe_aeval_mvPoly, h, MvPolynomial.coe_X]
  refine ⟨fun g hg0 hsub ↦ ?_, fun g hsub ↦ ?_⟩
  · have hg := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
    funext i
    have h1 : g i = MvPowerSeries.subst g (MvPowerSeries.X i : MvPowerSeries (Fin n) K) :=
      (MvPowerSeries.subst_X hg i).symm
    rw [h1, ← hQP_sub i, MvPowerSeries.subst_comp_subst_apply hp hg]
    simp_rw [hsub]
    rw [MvPowerSeries.subst_self (R := K)]; rfl
  · funext i
    have h1 : g i = MvPowerSeries.subst (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)
        (g i) := by rw [MvPowerSeries.subst_self]; rfl
    rw [h1, show (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K) = fun j ↦
        MvPowerSeries.subst (fun k ↦ (Q k : MvPowerSeries (Fin n) K))
          (P j : MvPowerSeries (Fin n) K) from (funext hPQ_sub).symm,
      ← MvPowerSeries.subst_comp_subst_apply hp hq, hsub i, MvPowerSeries.subst_X hq]

private lemma coeff_zero_dLinearPoly {K : Type*} [CommRing K] {d : ℕ} (hd : 1 ≤ d)
    {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (dLinearPoly d t A i).coeff 0 = 0 := by
  rw [← MvPolynomial.constantCoeff_eq, dLinearPoly_apply]
  simp [zero_pow (by omega : d ≠ 0)]

/-- **Theorem 2 (``, Formal Inverse Form)** (`arXiv:2111.10739v1`, Section 3):
for any integer `1 ≤ d`, nonzero `t : ℂ`, and `A : Matrix (Fin 2) (Fin 2) ℂ` such that
$\det(D(f)(x)) = 1$ for all $x \in \mathbb{C}^2$, there exists a polynomial map `Q` with zero
constant term which is a two-sided polynomial inverse of `dLinearPoly d t A` and coincides with
its unique formal power series inverse (both right and left). -/
theorem formalInverse_isPoly_dLinearPoly_fin_two {d : ℕ} (hd : 1 ≤ d) {t : ℂ} (ht : t ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : ∀ x : Fin 2 → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly d t A) x).det = 1) :
    ∃ Q : Fin 2 → MvPolynomial (Fin 2) ℂ,
      MvPolynomial.IsPolyInverse (dLinearPoly d t A) Q ∧
      (∀ i, (Q i).coeff 0 = 0) ∧
      (∀ g : Fin 2 → MvPowerSeries (Fin 2) ℂ,
        (∀ i, MvPowerSeries.constantCoeff (g i) = 0) →
        (∀ i, MvPowerSeries.subst g (dLinearPoly d t A i : MvPowerSeries (Fin 2) ℂ) =
          MvPowerSeries.X i) →
        g = fun i ↦ (Q i : MvPowerSeries (Fin 2) ℂ)) ∧
      (∀ g : Fin 2 → MvPowerSeries (Fin 2) ℂ,
        (∀ i, MvPowerSeries.subst (fun j ↦ (dLinearPoly d t A j : MvPowerSeries (Fin 2) ℂ)) (g i) =
          MvPowerSeries.X i) →
        g = fun i ↦ (Q i : MvPowerSeries (Fin 2) ℂ)) := by
  rcases eq_or_lt_of_le hd with rfl | hgt
  · obtain ⟨hinv, hQ0⟩ := isPolyInverse_dLinearPoly_one hdet
    obtain ⟨hr, hl⟩ := formalInverse_eq_of_isPolyInverse hinv
      (coeff_zero_dLinearPoly le_rfl t A) hQ0
    exact ⟨_, hinv, hQ0, hr, hl⟩
  · have hd2 : 2 ≤ d := hgt
    have hinv := isPolyInverse_dLinearPoly_fin_two hd2 ht hdet
    have hQ0 := coeff_zero_dLinearPolyTruncInv hd t A
    obtain ⟨hr, hl⟩ := formalInverse_eq_of_isPolyInverse hinv
      (coeff_zero_dLinearPoly hd t A) hQ0
    exact ⟨dLinearPolyTruncInv d t A, hinv, hQ0, hr, hl⟩

/-- **Theorem 2 (``, Canonical `HasPolyInverse` Form)**
(`arXiv:2111.10739v1`, Section 3): for every `1 ≤ d`, nonzero `t : ℂ`, and
`A : Matrix (Fin 2) (Fin 2) ℂ`, if $\det(D(f)(x)) = 1$ for all $x \in \mathbb{C}^2$, then
`dLinearPoly d t A` has a polynomial inverse. -/
theorem hasPolyInverse_dLinearPoly_fin_two {d : ℕ} (hd : 1 ≤ d) {t : ℂ} (ht : t ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : ∀ x : Fin 2 → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly d t A) x).det = 1) :
    MvPolynomial.HasPolyInverse (dLinearPoly d t A) := by
  obtain ⟨Q, hQ, _, _, _⟩ := formalInverse_isPoly_dLinearPoly_fin_two hd ht hdet
  exact (MvPolynomial.hasPolyInverse_def _).mpr ⟨Q, hQ⟩

/-- **Theorem 2 (``, Predicate Form)** (`arXiv:2111.10739v1`, Section 3):
every $d$-linear polynomial map `f` in two variables (`1 ≤ d`) satisfying
$\det(D(f)(x)) = 1$ for all $x \in \mathbb{C}^2$ satisfies `MvPolynomial.HasPolyInverse f`. -/
theorem hasPolyInverse_of_isDLinearPoly_fin_two {d : ℕ} (hd : 1 ≤ d)
    {f : Fin 2 → MvPolynomial (Fin 2) ℂ} (hf : IsDLinearPoly d 2 f)
    (hdet : ∀ x : Fin 2 → ℂ, (TauCeti.jacobiMatrixAt f x).det = 1) :
    MvPolynomial.HasPolyInverse f := by
  rcases hf with ⟨t, A, ht, rfl⟩
  exact hasPolyInverse_dLinearPoly_fin_two hd ht hdet

/-- **Theorem 2 (``, Pointwise Inverse on $\mathbb{C}^2$)**
(`arXiv:2111.10739v1`, Section 3): for every `1 ≤ d`, nonzero `t : ℂ`, and
`A : Matrix (Fin 2) (Fin 2) ℂ` with unit Jacobian determinant on $\mathbb{C}^2$, there exists
a polynomial map `Q` whose evaluation on $\mathbb{C}^2$ is a two-sided pointwise inverse of
`dLinearMap d t A`. -/
theorem exists_poly_inverse_dLinearMap_fin_two {d : ℕ} (hd : 1 ≤ d) {t : ℂ} (ht : t ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : ∀ x : Fin 2 → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly d t A) x).det = 1) :
    ∃ Q : Fin 2 → MvPolynomial (Fin 2) ℂ,
      (∀ x : Fin 2 → ℂ, dLinearMap d t A (fun i ↦ MvPolynomial.eval x (Q i)) = x) ∧
      (∀ x : Fin 2 → ℂ, (fun i ↦ MvPolynomial.eval (dLinearMap d t A x) (Q i)) = x) := by
  obtain ⟨Q, hinv, _, _, _⟩ := formalInverse_isPoly_dLinearPoly_fin_two hd ht hdet
  obtain ⟨hQP, hPQ⟩ := (MvPolynomial.isPolyInverse_def _ _).mp hinv
  refine ⟨Q, fun x ↦ funext fun i ↦ ?_, fun x ↦ funext fun i ↦ ?_⟩
  · rw [dLinearMap_def]
    dsimp only
    rw [← MvPolynomial.eval_compPoly, hPQ, MvPolynomial.eval_X]
  · rw [dLinearMap_def, ← MvPolynomial.eval_compPoly, hQP, MvPolynomial.eval_X]

end MainVerification

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete strictly nonlinear $d$-linear witness for every `2 ≤ d`: with $t = 1$ and
$A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, the map
$(x_0, x_1) \mapsto (x_0 - x_1^d, x_1)$ is $d$-linear, nonlinear, has unit Jacobian determinant
everywhere on $\mathbb{C}^2$, and has polynomial inverse `dLinearPolyTruncInv d 1 A`. -/
theorem nonvacuity_dLinearPoly_fin_two {d : ℕ} (hd : 2 ≤ d) :
    ∃ (t : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ),
      t ≠ 0 ∧
      IsDLinearPoly d 2 (dLinearPoly d t A) ∧
      (∀ x : Fin 2 → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly d t A) x).det = 1) ∧
      (dLinearPoly d t A 0).coeff (Finsupp.single (1 : Fin 2) d) = -1 ∧
      MvPolynomial.IsPolyInverse (dLinearPoly d t A) (dLinearPolyTruncInv d t A) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  have hdet : ∀ x : Fin 2 → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly d 1 A) x).det = 1 := by
    intro x
    rw [Matrix.det_fin_two]
    simp only [jacobiMatrixAt_dLinearPoly_apply (by omega : 1 ≤ d), A, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  refine ⟨1, A, one_ne_zero, ⟨1, A, one_ne_zero, rfl⟩, hdet, ?_,
    isPolyInverse_dLinearPoly_fin_two hd one_ne_zero hdet⟩
  have hpoly0 : dLinearPoly d (1 : ℂ) A 0 = MvPolynomial.X 0 - MvPolynomial.X 1 ^ d := by
    rw [dLinearPoly_apply, Fin.sum_univ_two]
    simp [A]
  rw [hpoly0, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial]
  have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) d := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp at h0
  simp [hne]

/-- Concrete $d = 1$ non-vacuity witness with nontrivial linear part ($t = 1$, $A = 2 I$, so
$f(x) = -x$, $\det(D(f)(x)) = 1$, and $f$ has polynomial inverse). -/
theorem nonvacuity_dLinearPoly_fin_two_deg_one :
    ∃ (t : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ),
      t ≠ 0 ∧
      IsDLinearPoly 1 2 (dLinearPoly 1 t A) ∧
      (∀ x : Fin 2 → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly 1 t A) x).det = 1) ∧
      dLinearPoly 1 t A ≠ MvPolynomial.X ∧
      MvPolynomial.HasPolyInverse (dLinearPoly 1 t A) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 2]]
  have hdet : ∀ x : Fin 2 → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly 1 1 A) x).det = 1 := by
    intro x
    rw [Matrix.det_fin_two]
    simp only [jacobiMatrixAt_dLinearPoly_apply le_rfl, A, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  refine ⟨1, A, one_ne_zero, ⟨1, A, one_ne_zero, rfl⟩, hdet, ?_,
    hasPolyInverse_dLinearPoly_fin_two le_rfl one_ne_zero hdet⟩
  intro heq
  have h0 := congrArg (fun p : Fin 2 → MvPolynomial (Fin 2) ℂ ↦ MvPolynomial.eval ![1, 0] (p 0)) heq
  simp [A] at h0

end NonVacuity

end Papers.arxiv_2111_10739
