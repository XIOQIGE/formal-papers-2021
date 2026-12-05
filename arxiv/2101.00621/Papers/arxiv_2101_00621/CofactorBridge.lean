module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sikun Xu, Ruoyi Ma, Daniel K. Molzahn,
   Hassan Hijazi, Cédric Josz, "Verifying Global Optimality of Candidate Solutions to Polynomial
   Optimization Problems using a Determinant Relaxation Hierarchy", arXiv:2101.00621,
   https://arxiv.org/abs/2101.00621. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00621.KKTCertification

/-!
# Cofactor Trace Polynomials and Sparse Certificate Bridge

This module develops closed-form `1 × 1` and `2 × 2` cofactor trace polynomials (`momCofactorPoly`
and `locCofactorPoly`) and the sparse polynomial certificate bridge
`satisfiesLinearDetKKT_of_poly_eq` for Section II (`\eqref{eq:lp_feasibility}`) of Xu, Ma, Molzahn,
Hijazi, and Josz, *Verifying Global Optimality of Candidate Solutions to Polynomial Optimization
Problems using a Determinant Relaxation Hierarchy* (`arXiv:2101.00621v1`) under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2101.00621».momCofactorPoly`,
  `Papers.«arxiv-2101.00621».momCofactorPoly_singleton`,
  `Papers.«arxiv-2101.00621».momCofactorPoly_pair`,
  `Papers.«arxiv-2101.00621».momCofactorPoly_of_three_le_card`.
- `Papers.«arxiv-2101.00621».locCofactorPoly`,
  `Papers.«arxiv-2101.00621».locCofactorPoly_singleton`,
  `Papers.«arxiv-2101.00621».locCofactorPoly_pair`,
  `Papers.«arxiv-2101.00621».locCofactorPoly_of_three_le_card`,
  `Papers.«arxiv-2101.00621».locCofactorPoly_of_eval_eq_zero_of_two_le_card`.
- `Papers.«arxiv-2101.00621».satisfiesLinearDetKKT_iff_poly_eq`,
  `Papers.«arxiv-2101.00621».satisfiesLinearDetKKT_of_poly_eq`,
  `Papers.«arxiv-2101.00621».exists_bivariate_disk_linearDetKKT_witness`.

## Source correspondence

- Section II (`\eqref{eq:lp_feasibility}`): `momCofactorPoly`, `locCofactorPoly`,
  `satisfiesLinearDetKKT_iff_poly_eq`, `satisfiesLinearDetKKT_of_poly_eq`, and the intended-domain
  witness `exists_bivariate_disk_linearDetKKT_witness`.

## Formalization Notes

- None.
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace Papers.arxiv_2101_00621

section CofactorPolyBridge

variable {n m d : ℕ}

private lemma coeff_add_apply {σ : Type*} (p q : MvPolynomial σ ℝ) (s : σ →₀ ℕ) :
    (p + q).coeff s = p.coeff s + q.coeff s := (lcoeff ℝ s).map_add p q

private lemma coeff_sub_apply {σ : Type*} (p q : MvPolynomial σ ℝ) (s : σ →₀ ℕ) :
    (p - q).coeff s = p.coeff s - q.coeff s := (lcoeff ℝ s).map_sub p q

private lemma totalDegree_sub_le' {σ : Type*} {p q : MvPolynomial σ ℝ} {D : ℕ}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) : (p - q).totalDegree ≤ D := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
  exact (show (-q).totalDegree ≤ q.totalDegree by
    rw [show -q = (-1 : ℝ) • q by simp]; exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) q).trans hq

private lemma eq_sum_bounded_of_totalDegree_le' {D : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ D) :
    p = ∑ α : BoundedDegreeIndex (Fin n) D, C (p.coeff α.1) * monomial α.1 1 := by
  classical
  let emb : BoundedDegreeIndex (Fin n) D ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : p.support ⊆ Finset.univ.map emb := fun s hs ↦
    Finset.mem_map.mpr ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans hp⟩, Finset.mem_univ _, rfl⟩
  calc p = ∑ s ∈ Finset.univ.map emb, monomial s (p.coeff s) :=
        p.as_sum.trans <| Finset.sum_subset hsub fun s _ hs ↦ by
          rw [notMem_support_iff.mp hs, monomial_zero]
    _ = ∑ α : BoundedDegreeIndex (Fin n) D, C (p.coeff α.1) * monomial α.1 1 := by
        rw [Finset.sum_map]; dsimp only [emb, Function.Embedding.coeFn_mk]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [C_mul_monomial, mul_one]

private lemma eq_of_totalDegree_le_of_coeff_eq {D : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D)
    (hcoeff : ∀ α : BoundedDegreeIndex (Fin n) D, p.coeff α.1 = q.coeff α.1) : p = q := by
  rw [eq_sum_bounded_of_totalDegree_le' hp, eq_sum_bounded_of_totalDegree_le' hq]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [hcoeff α]

private lemma coeff_bounded_sum (w : BoundedDegreeIndex (Fin n) (2 * d) → ℝ)
    (γ : BoundedDegreeIndex (Fin n) (2 * d)) :
    (∑ δ : BoundedDegreeIndex (Fin n) (2 * d), C (w δ) * monomial δ.1 1).coeff γ.1 = w γ := by
  classical
  rw [coeff_sum]
  trans ∑ δ : BoundedDegreeIndex (Fin n) (2 * d), if δ = γ then w δ else 0
  · refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [C_mul_monomial, mul_one, coeff_monomial]
    by_cases h : δ = γ
    · subst h; simp
    · have hval : δ.1 ≠ γ.1 := fun heq ↦ h (Subtype.ext heq)
      simp [h, hval]
  · simp

private lemma totalDegree_bounded_sum_le (w : BoundedDegreeIndex (Fin n) (2 * d) → ℝ) :
    (∑ δ : BoundedDegreeIndex (Fin n) (2 * d), C (w δ) * monomial δ.1 1).totalDegree ≤ 2 * d :=
  (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun γ _ ↦
    (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le _ _).trans γ.2

/-- Cofactor trace polynomial `∑_{|γ| ≤ 2d} trace(co_I(M_d(\hat{y})) B_{I, γ}) X^γ`. -/
noncomputable def momCofactorPoly (d : ℕ) (xHat : Fin n → ℝ)
    (I : Finset (BoundedDegreeIndex (Fin n) d)) : MvPolynomial (Fin n) ℝ :=
  ∑ γ : BoundedDegreeIndex (Fin n) (2 * d),
    C ((principalComatrix (lasserreMomentMatrix (candidateMomentVec d xHat)) I *
        principalSubmatrix (momentBasisMatrix n d γ) I).trace) * monomial γ.1 1

theorem momCofactorPoly_def (d : ℕ) (xHat : Fin n → ℝ)
    (I : Finset (BoundedDegreeIndex (Fin n) d)) :
    momCofactorPoly d xHat I = ∑ γ : BoundedDegreeIndex (Fin n) (2 * d),
      C ((principalComatrix (lasserreMomentMatrix (candidateMomentVec d xHat)) I *
          principalSubmatrix (momentBasisMatrix n d γ) I).trace) * monomial γ.1 1 := rfl

@[simp, grind =]
theorem coeff_momCofactorPoly (xHat : Fin n → ℝ) (I : Finset (BoundedDegreeIndex (Fin n) d))
    (γ : BoundedDegreeIndex (Fin n) (2 * d)) :
    (momCofactorPoly d xHat I).coeff γ.1 =
      (principalComatrix (lasserreMomentMatrix (candidateMomentVec d xHat)) I *
        principalSubmatrix (momentBasisMatrix n d γ) I).trace :=
  coeff_bounded_sum _ γ

/-- Cofactor trace polynomial `∑_{|γ| ≤ 2d} trace(co_J(M_{d - k_i}(g_i \hat{y})) C_{i, J, γ}) X^γ`.
-/
noncomputable def locCofactorPoly (P : PolyOptProblem n m) (d : ℕ) (i : Fin m) (xHat : Fin n → ℝ)
    (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))) :
    MvPolynomial (Fin n) ℝ :=
  ∑ γ : BoundedDegreeIndex (Fin n) (2 * d),
    C ((principalComatrix (lasserreLocalizingMatrix P d i (candidateMomentVec d xHat)) J *
        principalSubmatrix (localizingBasisMatrix P d i γ) J).trace) * monomial γ.1 1

theorem locCofactorPoly_def (P : PolyOptProblem n m) (d : ℕ) (i : Fin m) (xHat : Fin n → ℝ)
    (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))) :
    locCofactorPoly P d i xHat J = ∑ γ : BoundedDegreeIndex (Fin n) (2 * d),
      C ((principalComatrix (lasserreLocalizingMatrix P d i (candidateMomentVec d xHat)) J *
          principalSubmatrix (localizingBasisMatrix P d i γ) J).trace) * monomial γ.1 1 := rfl

@[simp, grind =]
theorem coeff_locCofactorPoly (P : PolyOptProblem n m) (i : Fin m) (xHat : Fin n → ℝ)
    (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))))
    (γ : BoundedDegreeIndex (Fin n) (2 * d)) :
    (locCofactorPoly P d i xHat J).coeff γ.1 =
      (principalComatrix (lasserreLocalizingMatrix P d i (candidateMomentVec d xHat)) J *
        principalSubmatrix (localizingBasisMatrix P d i γ) J).trace :=
  coeff_bounded_sum _ γ

private lemma trace_principalComatrix_singleton {κ : Type*} [DecidableEq κ] (M B : Matrix κ κ ℝ)
    (α : κ) :
    (principalComatrix M {α} * principalSubmatrix B {α}).trace = B α α := by
  let a₀ : ({α} : Finset κ) := ⟨α, Finset.mem_singleton_self α⟩
  have huniv : (Finset.univ : Finset ({α} : Finset κ)) = {a₀} := by
    ext x; exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp x.2)),
      fun _ ↦ Finset.mem_univ x⟩
  have hcof : (principalComatrix M {α}) a₀ a₀ = 1 := by
    rw [principalComatrix_def, Matrix.cofactor_apply, Matrix.adjugate_apply,
      Matrix.det_eq_elem_of_subsingleton _ a₀]; simp
  rw [Matrix.trace, huniv, Finset.sum_singleton, Matrix.diag_apply, Matrix.mul_apply, huniv,
    Finset.sum_singleton, hcof, one_mul, principalSubmatrix_apply]

private lemma trace_principalComatrix_pair_of_isSymm {κ : Type*} [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.IsSymm) (B : Matrix κ κ ℝ) {α β : κ} (hne : α ≠ β) :
    (principalComatrix M {α, β} * principalSubmatrix B {α, β}).trace =
      M β β * B α α - M α β * (B α β + B β α) + M α α * B β β := by
  let e : Fin 2 ≃ ({α, β} : Finset κ) :=
    { toFun := fun i ↦ if i = 0 then ⟨α, by simp⟩ else ⟨β, by simp⟩
      invFun := fun x ↦ if x.1 = α then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
      right_inv := by
        rintro ⟨x, hx⟩; apply Subtype.ext; dsimp only
        rcases Finset.mem_insert.mp hx with h | h
        · simp [h]
        · have hxβ : x = β := Finset.mem_singleton.mp h; simp [hxβ, hne.symm] }
  have he0 : (e 0).1 = α := rfl
  have he1 : (e 1).1 = β := rfl
  rw [Matrix.trace, ← e.sum_comp]; simp_rw [Matrix.diag_apply, Matrix.mul_apply, ← e.sum_comp]
  let S : Matrix (Fin 2) (Fin 2) ℝ := (principalSubmatrix M {α, β}).submatrix e e
  have hcof : ∀ i j : Fin 2, principalComatrix M {α, β} (e i) (e j) = S.cofactor i j :=
    fun i j ↦ by
      rw [principalComatrix_def,
        ← Matrix.submatrix_apply (principalSubmatrix M {α, β}).cofactor e e i j,
        ← Matrix.cofactor_submatrix_equiv_self e]
  simp_rw [hcof]
  have hS : S = !![M α α, M α β; M β α, M β β] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, he0, he1]
  rw [hS, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Matrix.cofactor_apply, Matrix.adjugate_fin_two, Fin.isValue,
    principalSubmatrix_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, he0, he1, hM.apply α β]
  ring

private lemma binomial_monomial_totalDegree_le {D : ℕ} (a b : ℝ)
    (α β : BoundedDegreeIndex (Fin n) D) :
    (C a * monomial α.1 1 - C b * monomial β.1 1).totalDegree ≤ D :=
  totalDegree_sub_le'
    ((MvPolynomial.totalDegree_mul _ _).trans
      (by rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le _ _).trans α.2))
    ((MvPolynomial.totalDegree_mul _ _).trans
      (by rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le _ _).trans β.2))

private lemma sq_binomial_monomial (a b : ℝ) (α β : Fin n →₀ ℕ) :
    (C a * monomial α 1 - C b * monomial β 1) ^ 2 =
      C (a ^ 2) * monomial (α + α) 1 - C (2 * b * a) * monomial (α + β) 1 +
        C (b ^ 2) * monomial (β + β) 1 := by
  have hexp : (C a * monomial α (1 : ℝ) - C b * monomial β 1) ^ 2 =
      C a ^ 2 * (monomial α 1 * monomial α 1) - 2 * C b * C a * (monomial α 1 * monomial β 1) +
        C b ^ 2 * (monomial β 1 * monomial β 1) := by ring
  rw [hexp, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial, one_mul]
  simp only [map_mul, map_pow, map_ofNat]

@[simp]
theorem momCofactorPoly_of_three_le_card (xHat : Fin n → ℝ)
    {I : Finset (BoundedDegreeIndex (Fin n) d)} (hI : 3 ≤ I.card) :
    momCofactorPoly d xHat I = 0 := by
  simp [momCofactorPoly_def, principalComatrix_lasserreMomentMatrix_candidate_eq_zero xHat hI]

/-- Singleton `1 × 1` closed form: `momCofactorPoly d xHat {α} = (X^α)^2`. -/
@[simp]
theorem momCofactorPoly_singleton (xHat : Fin n → ℝ) (α : BoundedDegreeIndex (Fin n) d) :
    momCofactorPoly d xHat {α} = (monomial α.1 (1 : ℝ)) ^ 2 := by
  have hrhs_deg : ((monomial α.1 (1 : ℝ)) ^ 2).totalDegree ≤ 2 * d :=
    (MvPolynomial.totalDegree_pow _ 2).trans
      (Nat.mul_le_mul_left 2 ((totalDegree_monomial_le _ _).trans α.2))
  refine eq_of_totalDegree_le_of_coeff_eq (totalDegree_bounded_sum_le _) hrhs_deg fun γ ↦ ?_
  rw [coeff_momCofactorPoly, trace_principalComatrix_singleton, momentBasisMatrix_apply, sq,
    monomial_mul_monomial, one_mul, coeff_monomial]

/-- Pair `2 × 2` closed form: `momCofactorPoly d xHat {α, β} = (\hat{x}^β X^α - \hat{x}^α X^β)^2`.
-/
theorem momCofactorPoly_pair (xHat : Fin n → ℝ) {α β : BoundedDegreeIndex (Fin n) d}
    (hne : α ≠ β) :
    momCofactorPoly d xHat {α, β} =
      (C (monomialVec d xHat β) * monomial α.1 1 -
        C (monomialVec d xHat α) * monomial β.1 1) ^ 2 := by
  classical
  let v := monomialVec d xHat
  have hrhs_deg : ((C (v β) * monomial α.1 1 - C (v α) * monomial β.1 1) ^ 2).totalDegree ≤ 2 * d
      := (MvPolynomial.totalDegree_pow _ 2).trans
        (Nat.mul_le_mul_left 2 (binomial_monomial_totalDegree_le (v β) (v α) α β))
  refine eq_of_totalDegree_le_of_coeff_eq (totalDegree_bounded_sum_le _) hrhs_deg fun γ ↦ ?_
  rw [coeff_momCofactorPoly,
    trace_principalComatrix_pair_of_isSymm (lasserreMomentMatrix_isSymm _) _ hne]
  have hM : ∀ u w : BoundedDegreeIndex (Fin n) d,
      lasserreMomentMatrix (candidateMomentVec d xHat) u w = v u * v w := fun u w ↦ by
    rw [lasserreMomentMatrix_candidateMomentVec, Matrix.vecMulVec_apply]
  rw [hM, hM, hM, sq_binomial_monomial, C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one,
    coeff_add_apply, coeff_sub_apply]
  simp only [coeff_monomial, momentBasisMatrix_apply, add_comm β.1 α.1]
  split_ifs <;> ring

theorem locCofactorPoly_of_three_le_card (P : PolyOptProblem n m) {i : Fin m}
    (hk : polyHalfDegree (P.con i) ≤ d) (xHat : Fin n → ℝ)
    {J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))} (hJ : 3 ≤ J.card) :
    locCofactorPoly P d i xHat J = 0 := by
  simp [locCofactorPoly_def,
    principalComatrix_lasserreLocalizingMatrix_candidate_eq_zero P hk xHat hJ]

theorem locCofactorPoly_of_eval_eq_zero_of_two_le_card (P : PolyOptProblem n m) {i : Fin m}
    (hk : polyHalfDegree (P.con i) ≤ d) {xHat : Fin n → ℝ} (h0 : eval xHat (P.con i) = 0)
    {J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))} (hJ : 2 ≤ J.card) :
    locCofactorPoly P d i xHat J = 0 := by
  simp [locCofactorPoly_def,
    principalComatrix_lasserreLocalizingMatrix_candidate_eq_zero_of_eval_zero P hk h0 hJ]

/-- Singleton `1 × 1` closed form: when `k_i ≤ d`,
`locCofactorPoly P d i xHat {α} = g_i * (X^α)^2`. -/
theorem locCofactorPoly_singleton (P : PolyOptProblem n m) {i : Fin m}
    (hk : polyHalfDegree (P.con i) ≤ d) (xHat : Fin n → ℝ)
    (α : BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))) :
    locCofactorPoly P d i xHat {α} = P.con i * (monomial α.1 1) ^ 2 := by
  have hrhs_deg : (P.con i * (monomial α.1 (1 : ℝ)) ^ 2).totalDegree ≤ 2 * d := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_le_two_mul_polyHalfDegree (P.con i)
    have h2 : ((monomial α.1 (1 : ℝ)) ^ 2).totalDegree ≤ 2 * (d - polyHalfDegree (P.con i)) :=
      (MvPolynomial.totalDegree_pow _ 2).trans
        (Nat.mul_le_mul_left 2 ((totalDegree_monomial_le _ _).trans α.2))
    omega
  refine eq_of_totalDegree_le_of_coeff_eq (totalDegree_bounded_sum_le _) hrhs_deg fun γ ↦ ?_
  rw [coeff_locCofactorPoly, trace_principalComatrix_singleton, localizingBasisMatrix_apply, sq,
    monomial_mul_monomial, one_mul, coeff_mul_monomial', mul_one]

/-- Pair `2 × 2` closed form: when `k_i ≤ d` and `α ≠ β`,
`locCofactorPoly P d i xHat {α, β} = g_i(\hat{x}) g_i (\hat{x}^β X^α - \hat{x}^α X^β)^2`. -/
theorem locCofactorPoly_pair (P : PolyOptProblem n m) {i : Fin m}
    (hk : polyHalfDegree (P.con i) ≤ d) (xHat : Fin n → ℝ)
    {α β : BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))} (hne : α ≠ β) :
    locCofactorPoly P d i xHat {α, β} =
      C (eval xHat (P.con i)) * P.con i *
        (C (monomialVec (d - polyHalfDegree (P.con i)) xHat β) * monomial α.1 1 -
          C (monomialVec (d - polyHalfDegree (P.con i)) xHat α) * monomial β.1 1) ^ 2 := by
  let v := monomialVec (d - polyHalfDegree (P.con i)) xHat
  let q : MvPolynomial (Fin n) ℝ := C (v β) * monomial α.1 1 - C (v α) * monomial β.1 1
  have hrhs_deg : (C (eval xHat (P.con i)) * P.con i * q ^ 2).totalDegree ≤ 2 * d := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (C (eval xHat (P.con i)) * P.con i).totalDegree ≤ 2 * polyHalfDegree (P.con i) :=
      (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [totalDegree_C, zero_add]; exact totalDegree_le_two_mul_polyHalfDegree (P.con i))
    have h2 : (q ^ 2).totalDegree ≤ 2 * (d - polyHalfDegree (P.con i)) :=
      (MvPolynomial.totalDegree_pow q 2).trans
        (Nat.mul_le_mul_left 2 (binomial_monomial_totalDegree_le (v β) (v α) α β))
    omega
  refine eq_of_totalDegree_le_of_coeff_eq (totalDegree_bounded_sum_le _) hrhs_deg fun γ ↦ ?_
  rw [coeff_locCofactorPoly,
    trace_principalComatrix_pair_of_isSymm (lasserreLocalizingMatrix_isSymm P d i _) _ hne]
  have hL : ∀ u w : BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)),
      lasserreLocalizingMatrix P d i (candidateMomentVec d xHat) u w =
        eval xHat (P.con i) * (v u * v w) := fun u w ↦ by
    rw [lasserreLocalizingMatrix_candidateMomentVec P hk xHat, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
  rw [hL, hL, hL]
  have hq2 : C (eval xHat (P.con i)) * P.con i * q ^ 2 =
      (eval xHat (P.con i) * v β ^ 2) • (P.con i * monomial (α.1 + α.1) 1) -
        (2 * eval xHat (P.con i) * v α * v β) • (P.con i * monomial (α.1 + β.1) 1) +
        (eval xHat (P.con i) * v α ^ 2) • (P.con i * monomial (β.1 + β.1) 1) := by
    dsimp only [q]; rw [sq_binomial_monomial]; simp only [smul_eq_C_mul, map_mul]; ring
  rw [hq2, coeff_add_apply, coeff_sub_apply]
  simp only [coeff_smul, smul_eq_mul, coeff_mul_monomial', mul_one, localizingBasisMatrix_apply,
    add_comm β.1 α.1]
  ring

/-- **Polynomial Certificate Characterization of Linear KKT**: when `P.obj.totalDegree ≤ 2 * d`,
the stationarity equations of `SatisfiesLinearDetKKT P d xHat μ` hold iff `P.obj - C μ.lamEq`
equals the `μ`-weighted sum of `momCofactorPoly` and `locCofactorPoly`. -/
theorem satisfiesLinearDetKKT_iff_poly_eq {P : PolyOptProblem n m}
    (hdeg : P.obj.totalDegree ≤ 2 * d) (xHat : Fin n → ℝ) (μ : DetKKTMultipliers P d) :
    SatisfiesLinearDetKKT P d xHat μ ↔
      P.obj - C μ.lamEq =
        (∑ I ∈ Finset.univ.erase ∅, μ.lamMom I • momCofactorPoly d xHat I) +
          (∑ i : Fin m, ∑ J ∈ Finset.univ.erase ∅,
            μ.lamLoc i J • locCofactorPoly P d i xHat J) ∧
      μ.Nonneg ∧ μ.SingletonComplSlack xHat := by
  refine and_congr_left fun _ ↦ ?_
  have hlhs_deg : (P.obj - C μ.lamEq).totalDegree ≤ 2 * d := totalDegree_sub_le' hdeg (by simp)
  have hrhs_deg : ((∑ I ∈ Finset.univ.erase ∅, μ.lamMom I • momCofactorPoly d xHat I) +
      (∑ i : Fin m, ∑ J ∈ Finset.univ.erase ∅,
        μ.lamLoc i J • locCofactorPoly P d i xHat J)).totalDegree ≤ 2 * d := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun I _ ↦
        (MvPolynomial.totalDegree_smul_le _ _).trans (totalDegree_bounded_sum_le _)
    · exact (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun i _ ↦
        (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun J _ ↦
          (MvPolynomial.totalDegree_smul_le _ _).trans (totalDegree_bounded_sum_le _)
  have hite : ∀ α : BoundedDegreeIndex (Fin n) (2 * d),
      (if (0 : Fin n →₀ ℕ) = α.1 then μ.lamEq else 0) =
        if α = zeroMomentIdx n d then μ.lamEq else 0 := fun α ↦ by
    by_cases h : α = zeroMomentIdx n d
    · subst h; simp
    · have hval : (0 : Fin n →₀ ℕ) ≠ α.1 := fun heq ↦ h (Subtype.ext heq.symm)
      simp [h, hval]
  refine ⟨fun hstat ↦ eq_of_totalDegree_le_of_coeff_eq hlhs_deg hrhs_deg fun α ↦ ?_,
    fun hpoly α ↦ ?_⟩
  · have hα := hstat α; rw [detStationarityResidual_apply] at hα
    rw [coeff_sub_apply, coeff_C, hite α, coeff_add_apply]
    simp only [coeff_sum, coeff_smul, smul_eq_mul, coeff_momCofactorPoly, coeff_locCofactorPoly]
    linarith
  · have hα := congrArg (fun p : MvPolynomial (Fin n) ℝ ↦ p.coeff α.1) hpoly
    rw [coeff_sub_apply, coeff_C, hite α, coeff_add_apply] at hα
    simp only [coeff_sum, coeff_smul, smul_eq_mul, coeff_momCofactorPoly,
      coeff_locCofactorPoly] at hα
    rw [detStationarityResidual_apply]; linarith

/-- **Sparse Polynomial Certificate Constructor for `SatisfiesLinearDetKKT`**: given sparse support
sets `S₀` and `S_i` outside which `μ.lamMom` and `μ.lamLoc i` vanish, a polynomial identity on
`S₀` and `S_i` together with nonnegativity and singleton slackness yields
`SatisfiesLinearDetKKT P d xHat μ`. -/
theorem satisfiesLinearDetKKT_of_poly_eq {P : PolyOptProblem n m}
    (hdeg : P.obj.totalDegree ≤ 2 * d) (xHat : Fin n → ℝ) (μ : DetKKTMultipliers P d)
    (S₀ : Finset (Finset (BoundedDegreeIndex (Fin n) d))) (hS₀ : ∀ I ∈ S₀, I.Nonempty)
    (hMomSupp : ∀ I : Finset (BoundedDegreeIndex (Fin n) d), I.Nonempty → I ∉ S₀ → μ.lamMom I = 0)
    (S : ∀ i : Fin m, Finset (Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))))
    (hS : ∀ (i : Fin m) J, J ∈ S i → J.Nonempty)
    (hLocSupp : ∀ (i : Fin m)
      (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))),
      J.Nonempty → J ∉ S i → μ.lamLoc i J = 0)
    (hpoly : P.obj - C μ.lamEq = (∑ I ∈ S₀, μ.lamMom I • momCofactorPoly d xHat I) +
      (∑ i : Fin m, ∑ J ∈ S i, μ.lamLoc i J • locCofactorPoly P d i xHat J))
    (hmom_nn : ∀ I ∈ S₀, 0 ≤ μ.lamMom I) (hloc_nn : ∀ (i : Fin m) J, J ∈ S i → 0 ≤ μ.lamLoc i J)
    (hmom_cs : ∀ α : BoundedDegreeIndex (Fin n) d, {α} ∈ S₀ →
      candidateMomentVec d xHat ⟨α.1 + α.1, by rw [map_add]; have := α.2; omega⟩ * μ.lamMom {α} = 0)
    (hloc_cs : ∀ (i : Fin m) (α : BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))),
      {α} ∈ S i →
        lasserreLocalizingMatrix P d i (candidateMomentVec d xHat) α α * μ.lamLoc i {α} = 0) :
    SatisfiesLinearDetKKT P d xHat μ := by
  rw [satisfiesLinearDetKKT_iff_poly_eq hdeg xHat μ]
  refine ⟨?_, ⟨fun I hI ↦ ?_, fun i J hJ ↦ ?_⟩, ⟨fun α ↦ ?_, fun i α ↦ ?_⟩⟩
  · rw [hpoly]; congr 1
    · refine Finset.sum_subset (fun I hI ↦ Finset.mem_erase.mpr
          ⟨Finset.nonempty_iff_ne_empty.mp (hS₀ I hI), Finset.mem_univ I⟩) fun I hI hnot ↦ ?_
      rw [hMomSupp I (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1) hnot, zero_smul]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_subset (fun J hJ ↦ Finset.mem_erase.mpr
          ⟨Finset.nonempty_iff_ne_empty.mp (hS i J hJ), Finset.mem_univ J⟩) fun J hJ hnot ↦ ?_
      rw [hLocSupp i J (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1) hnot,
        zero_smul]
  · by_cases hmem : I ∈ S₀
    · exact hmom_nn I hmem
    · rw [hMomSupp I hI hmem]
  · by_cases hmem : J ∈ S i
    · exact hloc_nn i J hmem
    · rw [hLocSupp i J hJ hmem]
  · by_cases hmem : {α} ∈ S₀
    · exact hmom_cs α hmem
    · rw [hMomSupp {α} (Finset.singleton_nonempty α) hmem, mul_zero]
  · by_cases hmem : {α} ∈ S i
    · exact hloc_cs i α hmem
    · rw [hLocSupp i {α} (Finset.singleton_nonempty α) hmem, mul_zero]

end CofactorPolyBridge

/-! ### 6. Non-Vacuity Witness on a Constrained Bivariate POP -/

/-- **Intended-Domain Non-Vacuity Witness (`n = 2, m = 1, d = 1`)**: for `f(x_0, x_1) = -2 x_0 +
x_1^2` on the unit disk `1 - x_0^2 - x_1^2 ≥ 0`, the boundary candidate `xHat = (1, 0)` admits an
explicit order-`1` linear KKT certificate combining a `2 × 2` moment cofactor, a `1 × 1` moment
minor, and an active `1 × 1` localizing minor, certifying `P.IsGlobalMin ![1, 0]`. -/
theorem exists_bivariate_disk_linearDetKKT_witness :
    let P : PolyOptProblem 2 1 :=
      { obj := -C 2 * X 0 + X 1 ^ 2
        con := fun _ ↦ 1 - X 0 ^ 2 - X 1 ^ 2 }
    let xHat : Fin 2 → ℝ := ![1, 0]
    P.IsFeasible xHat ∧ P.minOrder ≤ 1 ∧ P.obj.totalDegree ≤ 2 * 1 ∧
      (∃ μ : DetKKTMultipliers P 1, SatisfiesLinearDetKKT P 1 xHat μ) ∧
      P.IsGlobalMin xHat := by
  intro P xHat
  have hx : P.IsFeasible xHat := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp [P, xHat]
  have hk0 : polyHalfDegree (P.con 0) ≤ 1 := by
    rw [polyHalfDegree_le_iff]; dsimp only [P]
    exact totalDegree_sub_le'
      (totalDegree_sub_le' (by simp) ((MvPolynomial.totalDegree_pow _ 2).trans (by simp)))
      ((MvPolynomial.totalDegree_pow _ 2).trans (by simp))
  have hd : P.minOrder ≤ 1 := P.minOrder_le_iff.mpr fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hk0
  have hdeg : P.obj.totalDegree ≤ 2 * 1 := by
    dsimp only [P]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [show -C (2 : ℝ) * X (0 : Fin 2) = (-2 : ℝ) • X 0 by simp [smul_eq_C_mul]]
      exact (MvPolynomial.totalDegree_smul_le _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
  let e₀ : BoundedDegreeIndex (Fin 2) 1 := ⟨0, by simp⟩
  let e₁ : BoundedDegreeIndex (Fin 2) 1 := ⟨Finsupp.single 0 1, by simp⟩
  let e₂ : BoundedDegreeIndex (Fin 2) 1 := ⟨Finsupp.single 1 1, by simp⟩
  let l₀ : BoundedDegreeIndex (Fin 2) (1 - polyHalfDegree (P.con 0)) := ⟨0, by simp⟩
  have hne01 : e₀ ≠ e₁ := fun h ↦ by
    simpa [e₀, e₁] using congrArg (fun z : BoundedDegreeIndex (Fin 2) 1 ↦ z.1 0) h
  let μ : DetKKTMultipliers P 1 :=
    { lamEq := -2
      lamMom := fun I ↦ if I = {e₀, e₁} then 1 else if I = {e₂} then 2 else 0
      lamLoc := fun _ J ↦ if J = {l₀} then 1 else 0 }
  have hKKT : SatisfiesLinearDetKKT P 1 xHat μ := by
    refine satisfiesLinearDetKKT_of_poly_eq hdeg xHat μ ({{e₀, e₁}, {e₂}})
      (fun I hI ↦ by
        rcases Finset.mem_insert.mp hI with rfl | hI'
        · exact Finset.insert_nonempty _ _
        · rw [Finset.mem_singleton.mp hI']; exact Finset.singleton_nonempty _)
      (fun I _ hnot ↦ by
        have h1 : I ≠ {e₀, e₁} := fun h ↦ hnot (by simp [h])
        have h2 : I ≠ {e₂} := fun h ↦ hnot (by simp [h])
        simp [μ, h1, h2])
      (fun _ ↦ {{l₀}})
      (fun _ J hJ ↦ by rw [Finset.mem_singleton.mp hJ]; exact Finset.singleton_nonempty _)
      (fun _ J _ hnot ↦ by
        have h1 : J ≠ {l₀} := fun h ↦ hnot (Finset.mem_singleton.mpr h)
        simp [μ, h1])
      ?_ ?_ ?_ ?_ ?_
    · have hdisj : ({e₀, e₁} : Finset _) ≠ {e₂} := fun h ↦ by
        have heq := Finset.mem_singleton.mp (h ▸ Finset.mem_insert_self e₀ {e₁})
        simpa [e₀, e₂] using congrArg (fun z : BoundedDegreeIndex (Fin 2) 1 ↦ z.1 1) heq
      rw [Finset.sum_pair hdisj, Fin.sum_univ_one, Finset.sum_singleton]
      have hm1 : μ.lamMom {e₀, e₁} = 1 := by simp [μ]
      have hm2 : μ.lamMom {e₂} = 2 := by simp [μ, hdisj.symm]
      have hl1 : μ.lamLoc 0 {l₀} = 1 := by simp [μ]
      rw [hm1, hm2, hl1, one_smul, one_smul, momCofactorPoly_pair xHat hne01,
        momCofactorPoly_singleton, locCofactorPoly_singleton P hk0 xHat l₀]
      have hv0 : monomialVec 1 xHat e₀ = 1 := by simp [monomialVec_apply, e₀]
      have hv1 : monomialVec 1 xHat e₁ = 1 := by
        simp [monomialVec_apply, Fin.prod_univ_two, e₁, xHat]
      have hm_e₀ : (monomial (0 : Fin 2 →₀ ℕ) (1 : ℝ)) = 1 := by simp
      have hm_e₁ : (monomial e₁.1 (1 : ℝ)) = X 0 := by simp [e₁, X]
      have hm_e₂ : (monomial e₂.1 (1 : ℝ)) = X 1 := by simp [e₂, X]
      change P.obj - C μ.lamEq =
        (C (monomialVec 1 xHat e₁) * monomial 0 1 - C (monomialVec 1 xHat e₀) * monomial e₁.1 1) ^
            2 + (2 : ℝ) • monomial e₂.1 1 ^ 2 + P.con 0 * monomial 0 1 ^ 2
      rw [hv0, hv1, hm_e₀, hm_e₁, hm_e₂]; dsimp only [P, μ]
      simp only [smul_eq_C_mul, map_neg, map_ofNat, map_one]; ring
    · intro I hI; rcases Finset.mem_insert.mp hI with rfl | hI'
      · simp [μ]
      · rw [Finset.mem_singleton.mp hI']
        by_cases h : ({e₂} : Finset _) = {e₀, e₁} <;> simp [μ, h]
    · intro i J hJ; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rw [Finset.mem_singleton.mp hJ]; simp [μ]
    · intro α _
      by_cases hα : α = e₂
      · subst hα
        have hy0 : candidateMomentVec 1 xHat
            ⟨e₂.1 + e₂.1, by rw [map_add]; have := e₂.2; omega⟩ = 0 := by
          simp [candidateMomentVec_apply, Fin.prod_univ_two, e₂, xHat]
        rw [hy0, zero_mul]
      · have hne1 : ({α} : Finset _) ≠ {e₀, e₁} := fun h ↦ by
          have hcard := congrArg Finset.card h
          rw [Finset.card_singleton, Finset.card_pair hne01] at hcard; omega
        have hne2 : ({α} : Finset _) ≠ {e₂} := fun h ↦ hα (Finset.singleton_injective h)
        simp [μ, hne1, hne2]
    · intro i α _; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rw [localizingDiag_candidateMomentVec_eq_eval_mul_sq P hk0 xHat α]
      have hev0 : eval xHat (P.con 0) = 0 := by simp [P, xHat]
      rw [hev0, zero_mul, zero_mul]
  exact ⟨hx, hd, hdeg, ⟨μ, hKKT⟩, isGlobalMin_of_satisfiesLinearDetKKT hx hd hdeg hKKT⟩

end Papers.arxiv_2101_00621
