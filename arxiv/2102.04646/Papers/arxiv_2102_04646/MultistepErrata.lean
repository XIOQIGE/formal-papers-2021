module

public import Papers.arxiv_2102_04646.Multistep

import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 3 Source Discrepancy Counterexamples

Constructive Lean counterexamples on canonical multistep and matrix carriers establishing why the
repaired hypotheses in `Papers.arxiv_2102_04646.Multistep` are necessary for Section 3 of
`arXiv:2102.04646` (`2021-02-08` source):

1. `erratum_multistepPrecond_missing_dt`: `` omits the step size $\Delta t$
   before $C_2(\alpha) \otimes A$.
2. `erratum_multistep_sign_display`: the intermediate head-tail right-hand-side display in Section 3
   has the opposite overall sign relative to
   $P_\alpha(z)\xi^{k+1} = (P_\alpha(z) - K(z))\xi^k$.
3. `erratum_thm_multi_P_vs_Pinv`: `` (``, ``)
   writes $(I_t \otimes P)$ rather than $(I_t \otimes P^{-1})$ for $A = P D_A P^{-1}$.
4. `erratum_thm_multi_missing_lead_cond`: `` omits
   $a_0 + \Delta t \lambda b_0 \ne 0$, allowing normalized, consistent, zero-stable schemes with
   $\sigma(A) \subset \mathbb{C}^+$ and invertible $P_\alpha$ whose error remains stationary
   ($\mathrm{err}^k = u_0$).
5. `erratum_thm_multi_dt_nonuniform`: pointwise Assumption 2 alone does not yield a contraction
   constant $c$ independent of $\Delta t$, illustrated by Leapfrog on the skew-Hermitian
   acoustic-wave operator as $\Delta t = \cos(\pi / (2 N)) \to 1^-$.

## Main declarations

- `Papers.arxiv_2102_04646.erratum_multistepPrecond_missing_dt`,
  `Papers.arxiv_2102_04646.erratum_multistep_sign_display`,
  `Papers.arxiv_2102_04646.erratum_thm_multi_P_vs_Pinv`,
  `Papers.arxiv_2102_04646.erratum_thm_multi_missing_lead_cond`,
  `Papers.arxiv_2102_04646.erratum_thm_multi_dt_nonuniform`.

## Source correspondence

- `manuscript.tex`, Section 1 (``) and Section 3
  (``, ``, ``, lines 537–661).

## Formalization Notes

- All five declarations in this module document and refute statements in Section 3 of the staged
  `2021-02-08` source.
-/

@[expose] public section

namespace Papers.arxiv_2102_04646

open scoped Matrix Kronecker
open Polynomial

section ErrataCounterexamples

private lemma precondIter_step_eq_of_solve {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K P_α : Matrix ι ι ℂ} (hPα : IsUnit P_α) {u_cur u_next : ι → ℂ}
    (hsolve : P_α *ᵥ u_next = (P_α - K) *ᵥ u_cur) :
    (1 - P_α⁻¹ * K) *ᵥ u_cur = u_next := by
  have hPα_det : IsUnit P_α.det := (Matrix.isUnit_iff_isUnit_det P_α).mp hPα
  have h := congr_arg (P_α⁻¹ *ᵥ ·) hsolve
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPα_det, Matrix.one_mulVec,
    Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hPα_det, Matrix.one_mulVec] at h
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  exact h.symm

private lemma local_multistepAllAtOnce_diagonal_mulVec {M r m : ℕ} (a b : Fin (r + 1) → ℝ)
    (Δt : ℝ) (eig : Fin m → ℂ) (v : Fin M × Fin m → ℂ) (n : Fin M) (j : Fin m) :
    (multistepAllAtOnce M r a b Δt (Matrix.diagonal eig) *ᵥ v) (n, j) =
      (multistepScalarK M r a b ((Δt : ℂ) * eig j) *ᵥ fun n' ↦ v (n', j)) n := by
  let Ma : Matrix (Fin M) (Fin M) ℂ :=
    (Matrix.lowerToeplitzPoly M r (coeffExtend a)).map Complex.ofReal
  let Mb : Matrix (Fin M) (Fin M) ℂ :=
    (Matrix.lowerToeplitzPoly M r (coeffExtend b)).map Complex.ofReal
  rw [multistepAllAtOnce_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  change ((Ma ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v) (n, j) +
      (Δt : ℂ) * ((Mb ⊗ₖ Matrix.diagonal eig) *ᵥ v) (n, j) =
    ((Ma + ((Δt : ℂ) * eig j) • Mb) *ᵥ fun n' ↦ v (n', j)) n
  have h1 : ((Ma ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v) (n, j) =
      ∑ n' : Fin M, Ma n n' * v (n', j) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have h2 : ((Mb ⊗ₖ Matrix.diagonal eig) *ᵥ v) (n, j) =
      ∑ n' : Fin M, Mb n n' * eig j * v (n', j) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [h1, h2, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun n' _ ↦ by ring

private lemma local_multistepPrecond_diagonal_mulVec {M r m : ℕ} (a b : Fin (r + 1) → ℝ)
    (α Δt : ℝ) (eig : Fin m → ℂ) (v : Fin M × Fin m → ℂ) (n : Fin M) (j : Fin m) :
    (multistepPrecond M r a b α Δt (Matrix.diagonal eig) *ᵥ v) (n, j) =
      (multistepScalarP M r a b (α : ℂ) ((Δt : ℂ) * eig j) *ᵥ fun n' ↦ v (n', j)) n := by
  let Ma : Matrix (Fin M) (Fin M) ℂ :=
    (Matrix.twistedCirculantPoly M r (coeffExtend a) α).map Complex.ofReal
  let Mb : Matrix (Fin M) (Fin M) ℂ :=
    (Matrix.twistedCirculantPoly M r (coeffExtend b) α).map Complex.ofReal
  rw [multistepPrecond_def, multistepScalarP_ofReal, Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change ((Ma ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v) (n, j) +
      (Δt : ℂ) * ((Mb ⊗ₖ Matrix.diagonal eig) *ᵥ v) (n, j) =
    ((Ma + ((Δt : ℂ) * eig j) • Mb) *ᵥ fun n' ↦ v (n', j)) n
  have h1 : ((Ma ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v) (n, j) =
      ∑ n' : Fin M, Ma n n' * v (n', j) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have h2 : ((Mb ⊗ₖ Matrix.diagonal eig) *ᵥ v) (n, j) =
      ∑ n' : Fin M, Mb n n' * eig j * v (n', j) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [h1, h2, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun n' _ ↦ by ring

/-- Literal `` formula (`C₁(α) ⊗ I_x + C₂(α) ⊗ A`, omitting `Δt`) differs
from `K` even at `α = 0` and fails the `O(α)` contraction bound for every `c ≥ 1` on `BDF1`
with `Δt = 2`, `A = 1`, `M = 2`, and `u₀ = (1, 0)`. -/
theorem erratum_multistepPrecond_missing_dt :
    let a : Fin 2 → ℝ := ![1, -1]
    let b : Fin 2 → ℝ := ![1, 0]
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let P_bad := fun α : ℝ ↦
      (Matrix.twistedCirculantPoly 2 1 (coeffExtend a) α).map Complex.ofReal ⊗ₖ
          (1 : Matrix (Fin 1) (Fin 1) ℂ) +
        (Matrix.twistedCirculantPoly 2 1 (coeffExtend b) α).map Complex.ofReal ⊗ₖ A
    let K := multistepAllAtOnce 2 1 a b 2 A
    let u₀ : Fin 2 × Fin 1 → ℂ := fun p ↦ if p.1 = 0 then 1 else 0
    (toLinearMultistep 1 a b).IsNormalized ∧ (toLinearMultistep 1 a b).IsMultistepAStable ∧
      P_bad 0 ≠ K ∧
      ∀ c ≥ (1 : ℝ), let α : ℝ := 1 / (4 * c)
        0 < α ∧ α < 1 / (2 * c) ∧ IsUnit (P_bad α) ∧
          ¬ (‖((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
              (precondIter K (P_bad α) 0 u₀ 1 - 0)‖ ≤
            (c * α / (1 - c * α)) *
              ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
                (u₀ - 0)‖) := by
  dsimp only
  set a : Fin 2 → ℝ := ![1, -1]
  set b : Fin 2 → ℝ := ![1, 0]
  set A : Matrix (Fin 1) (Fin 1) ℂ := 1
  let P_bad := fun α : ℝ ↦
    (Matrix.twistedCirculantPoly 2 1 (coeffExtend a) α).map Complex.ofReal ⊗ₖ
        (1 : Matrix (Fin 1) (Fin 1) ℂ) +
      (Matrix.twistedCirculantPoly 2 1 (coeffExtend b) α).map Complex.ofReal ⊗ₖ A
  set K := multistepAllAtOnce 2 1 a b 2 A
  set u₀ : Fin 2 × Fin 1 → ℂ := fun p ↦ if p.1 = 0 then 1 else 0
  have hbdf : toLinearMultistep 1 a b = LinearMultistep.bdf1 := by
    ext j <;> fin_cases j <;> rfl
  refine ⟨hbdf ▸ LinearMultistep.isNormalized_bdf1, hbdf ▸ LinearMultistep.isMultistepAStable_bdf1,
    ?_, fun c hc1 ↦ ?_⟩
  · intro h
    have h0 := congrFun (congrFun h (0, 0)) (0, 0)
    simp only [K, multistepAllAtOnce_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.kronecker_apply, Matrix.map_apply, Matrix.twistedCirculantPoly_zero,
      Matrix.lowerToeplitzPoly_apply, A, Matrix.one_apply, smul_eq_mul] at h0
    norm_num [a, b] at h0
  · set α : ℝ := 1 / (4 * c)
    have hcpos : 0 < c := by linarith
    have hα0 : 0 < α := by positivity
    have hα_le : α ≤ 1 / 4 := by
      dsimp only [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hα_lt : α < 1 / (2 * c) := by
      dsimp only [α]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have h4mα_pos : (0 : ℝ) < 4 - α := by linarith
    have h4mα_ne : (4 - (α : ℂ)) ≠ 0 := by
      rw [show (4 - (α : ℂ)) = ((4 - α : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr h4mα_pos.ne'
    let P_adj : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ := Matrix.of fun p q ↦
      if p.1 = 0 then (if q.1 = 0 then 2 else (α : ℂ)) else (if q.1 = 0 then 1 else 2)
    let P_inv : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ := (4 - (α : ℂ))⁻¹ • P_adj
    have hP_entry (i j : Fin 2) (x y : Fin 1) :
        P_bad α (i, x) (j, y) =
          if i = 0 then (if j = 0 then 2 else -(α : ℂ)) else (if j = 0 then -1 else 2) := by
      fin_cases x; fin_cases y
      fin_cases i <;> fin_cases j <;>
        simp [P_bad, A, Matrix.twistedCirculantPoly_apply_of_lt (by decide : 1 < 2),
          coeffExtend_of_lt, a, b] <;> norm_num
    have hmul1 : P_bad α * P_inv = 1 := by
      dsimp only [P_inv]
      rw [Matrix.mul_smul]
      ext ⟨i, x⟩ ⟨j, y⟩
      fin_cases x; fin_cases y
      fin_cases i <;> fin_cases j <;>
        simp [-mul_eq_zero, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hP_entry,
          P_adj] <;>
        field_simp [h4mα_ne] <;> ring
    have hmul2 : P_inv * P_bad α = 1 := by
      dsimp only [P_inv]
      rw [Matrix.smul_mul]
      ext ⟨i, x⟩ ⟨j, y⟩
      fin_cases x; fin_cases y
      fin_cases i <;> fin_cases j <;>
        simp [-mul_eq_zero, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hP_entry,
          P_adj] <;>
        field_simp [h4mα_ne] <;> ring
    have hPα_unit : IsUnit (P_bad α) := ⟨⟨P_bad α, P_inv, hmul1, hmul2⟩, rfl⟩
    let u₁ : Fin 2 × Fin 1 → ℂ := fun p ↦
      if p.1 = 0 then -(2 / (4 - (α : ℂ))) else -(1 / (4 - (α : ℂ)))
    have hsolve : P_bad α *ᵥ u₁ = (P_bad α - K) *ᵥ u₀ := by
      ext ⟨i, x⟩; fin_cases x
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      fin_cases i <;>
        simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply, hP_entry, u₁, u₀, K,
          multistepAllAtOnce_def, Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply,
          Matrix.map_apply, Matrix.lowerToeplitzPoly_apply, A, Matrix.one_apply, smul_eq_mul,
          ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false, a, b] <;>
        norm_num <;>
        field_simp [h4mα_ne] <;> ring
    have hu1 : precondIter K (P_bad α) 0 u₀ 1 = u₁ := by
      have hst := precondIter_sub_eq_one_sub_inv_mul K (P_bad α) (Matrix.mulVec_zero K) u₀ 0
      simp only [sub_zero, precondIter_zero] at hst
      rw [hst, precondIter_step_eq_of_solve hPα_unit hsolve]
    have hnorm1 : 1 / 2 ≤
        ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
          (precondIter K (P_bad α) 0 u₀ 1 - 0)‖ := by
      rw [Matrix.one_kronecker_one, Matrix.one_mulVec, sub_zero, hu1]
      have hcomp := norm_le_pi_norm u₁ (0, 0)
      have hu10 : ‖u₁ (0, 0)‖ = 2 / (4 - α) := by
        simp only [u₁, ↓reduceIte, norm_neg, norm_div, RCLike.norm_ofNat,
          show (4 - (α : ℂ)) = ((4 - α : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg h4mα_pos.le]
      have hge : (1 / 2 : ℝ) ≤ 2 / (4 - α) := by
        rw [div_le_div_iff₀ (by norm_num) h4mα_pos]; linarith
      exact hge.trans (hu10 ▸ hcomp)
    have hnorm0 :
        ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ (u₀ - 0)‖ = 1 := by
      rw [Matrix.one_kronecker_one, Matrix.one_mulVec, sub_zero]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ⟨i, x⟩ ↦ ?_) ?_
      · fin_cases i <;> simp [u₀]
      · simpa [u₀] using norm_le_pi_norm u₀ (0, 0)
    have hca_eq : c * α / (1 - c * α) = 1 / 3 := by
      have hca : c * α = 1 / 4 := by dsimp only [α]; field_simp [hcpos.ne']
      rw [hca]; norm_num
    refine ⟨hα0, hα_lt, hPα_unit, ?_⟩
    rw [hnorm0, hca_eq, mul_one]
    linarith

/-- Section 3 head-tail right-hand-side sign refutation: at `BDF1` (`M = 2`, `z = 0`, `α = 1/4`,
`ξ_cur = ![0, 1]`), `(C₁ + z C₂) ξ^{k+1}` has opposite sign from
`α [(a₁ + z b₁)(ξ^{k+1}_{N_t} - ξ^k_{N_t}); 0]`. -/
theorem erratum_multistep_sign_display :
    let a : Fin 2 → ℝ := ![1, -1]
    let b : Fin 2 → ℝ := ![1, 0]
    let P_α := multistepScalarP 2 1 a b (1 / 4) 0
    let K := multistepScalarK 2 1 a b 0
    let ξ_cur : Fin 2 → ℂ := ![0, 1]
    let ξ_next : Fin 2 → ℂ := ![-(1 / 3), -(1 / 3)]
    P_α *ᵥ ξ_next = (P_α - K) *ᵥ ξ_cur ∧
      (K *ᵥ ξ_next) 0 ≠ (1 / 4 : ℂ) * (((a 1 : ℂ) + 0 * (b 1 : ℂ)) * (ξ_next 1 - ξ_cur 1)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [multistepScalarP_def, multistepScalarK_def,
        Matrix.twistedCirculantPoly_apply_of_lt (by decide : 1 < 2),
        Matrix.lowerToeplitzPoly_apply, coeffExtend_of_lt, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] ;
      norm_num
  · simp [multistepScalarK_apply, Matrix.mulVec, dotProduct]
    norm_num

/-- **Refutation of unflipped `(I_t ⊗ P) err` norm bound in multistep convergence**:
for every `c ≥ 1`, on `BDF1` (`M = 2, m = 4, Δt = 1, α = 1 / (4(c + 1))`),
`A = P diag(0, 1, 2, 3) P⁻¹` satisfies all spectral and stability hypotheses, yet
`‖(I₂ ⊗ P) err¹‖_∞ = 6 α` and `‖(I₂ ⊗ P) err²‖_∞ > (c α / (1 - c α)) ‖(I₂ ⊗ P) err¹‖_∞`. -/
theorem erratum_thm_multi_P_vs_Pinv :
    ∀ c ≥ (1 : ℝ),
      let a : Fin 2 → ℝ := ![1, -1]
      let b : Fin 2 → ℝ := ![1, 0]
      let eig : Fin 4 → ℂ := ![0, 1, 2, 3]
      let K_sc : ℝ := 1000 * (c + 1)
      let P : Matrix (Fin 4) (Fin 4) ℂ :=
        Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then (K_sc : ℂ) else 0
      let A := P * Matrix.diagonal eig * P⁻¹
      let K := multistepAllAtOnce 2 1 a b 1 A
      let α : ℝ := 1 / (4 * (c + 1))
      let P_α := multistepPrecond 2 1 a b α 1 A
      let w : Fin 4 → ℂ := ![0, 1, -2, 1]
      let v₀ : Fin 2 × Fin 4 → ℂ := fun p ↦
        if p.1 = 1 then ((1 + (p.2 : ℂ)) ^ 2 - (α : ℂ)) * w p.2 else 0
      let u₀ := ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P) *ᵥ v₀
      let Q_bad := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P
      IsUnit P ∧ IsRightHalfPlaneSpectrum A ∧
        (toLinearMultistep 1 a b).IsNormalized ∧ (toLinearMultistep 1 a b).IsMultistepAStable ∧
        (∀ lam ∈ spectrum ℂ A, (a 0 : ℂ) + (1 : ℂ) * lam * (b 0 : ℂ) ≠ 0) ∧
        (∀ lam ∈ spectrum ℂ A, LinearMultistep.SatisfiesDahlquistRootCondition
          (multistepCharPoly 1 a b ((1 : ℂ) * lam))) ∧
        0 < α ∧ α < 1 / (2 * c) ∧ IsUnit P_α ∧
        ‖Q_bad *ᵥ (precondIter K P_α 0 u₀ 1 - 0)‖ = 6 * α ∧
        ¬ (‖Q_bad *ᵥ (precondIter K P_α 0 u₀ 2 - 0)‖ ≤
          (c * α / (1 - c * α)) * ‖Q_bad *ᵥ (precondIter K P_α 0 u₀ 1 - 0)‖) := by
  intro c hc1
  dsimp only
  set a : Fin 2 → ℝ := ![1, -1]
  set b : Fin 2 → ℝ := ![1, 0]
  set eig : Fin 4 → ℂ := ![0, 1, 2, 3]
  set K_sc : ℝ := 1000 * (c + 1)
  set P : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then (K_sc : ℂ) else 0
  let Pinv : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then -(K_sc : ℂ) else 0
  have hPPinv : P * Pinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_four]
  have hPinvP : Pinv * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_four]
  have hPunit : IsUnit P := ⟨⟨P, Pinv, hPPinv, hPinvP⟩, rfl⟩
  have hPinv_eq : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hPPinv
  set A := P * Matrix.diagonal eig * P⁻¹
  have hspec : IsRightHalfPlaneSpectrum A :=
    (isRightHalfPlaneSpectrum_iff_forall_re_nonneg hPunit rfl).mpr fun j ↦ by
      fin_cases j <;> simp [eig]
  have hbdf : toLinearMultistep 1 a b = LinearMultistep.bdf1 := by
    ext j <;> fin_cases j <;> rfl
  have hnorm_bdf : (toLinearMultistep 1 a b).IsNormalized :=
    hbdf ▸ LinearMultistep.isNormalized_bdf1
  have hAst_bdf : (toLinearMultistep 1 a b).IsMultistepAStable :=
    hbdf ▸ LinearMultistep.isMultistepAStable_bdf1
  have hlead : ∀ lam ∈ spectrum ℂ A, (a 0 : ℂ) + (1 : ℂ) * lam * (b 0 : ℂ) ≠ 0 := by
    intro lam hlam
    obtain ⟨j, rfl⟩ := (mem_spectrum_iff_of_diagonalized hPunit rfl).mp hlam
    fin_cases j <;> simp [eig, a, b] <;> norm_num
  have hcond : ∀ lam ∈ spectrum ℂ A,
      LinearMultistep.SatisfiesDahlquistRootCondition
        (multistepCharPoly 1 a b ((1 : ℂ) * lam)) := by
    intro lam hlam ζ hζ
    obtain ⟨j, rfl⟩ := (mem_spectrum_iff_of_diagonalized hPunit rfl).mp hlam
    have hj_pos : eig j = 0 ∨ 0 < (eig j).re := by fin_cases j <;> simp [eig]
    rcases hj_pos with he0 | hepos
    · have hpoly : multistepCharPoly 1 a b ((1 : ℂ) * eig j) = X - 1 := by
        rw [he0, mul_zero, multistepCharPoly_def, Fin.sum_univ_two]
        simp [a, b]; ring
      rw [hpoly] at hζ
      have hroot : ζ - 1 = 0 := by simpa [Polynomial.coe_aeval_eq_eval] using hζ
      obtain rfl := sub_eq_zero.mp hroot
      rw [one_mul] at hpoly
      exact ⟨by simp, fun _ ↦ by simp [hpoly]⟩
    · have hq : (-((1 : ℂ) * eig j)).re < 0 := by simp [hepos]
      have hlt := (hAst_bdf _ hq).2 ζ (by
        rw [← multistepCharPoly_eq_stabilityPoly]
        simpa [Polynomial.coe_aeval_eq_eval] using hζ)
      exact ⟨hlt.le, fun h1 ↦ absurd h1 hlt.ne⟩
  set α : ℝ := 1 / (4 * (c + 1))
  have hcpos : 0 < c := by linarith
  have hcp1 : 0 < c + 1 := by linarith
  have hα0 : 0 < α := by positivity
  have hα_lt : α < 1 / (2 * c) := by
    dsimp only [α]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hα_le : α ≤ 1 / 8 := by
    dsimp only [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hα1 : α < 1 := by linarith
  set K := multistepAllAtOnce 2 1 a b 1 A
  set P_α := multistepPrecond 2 1 a b α 1 A
  have hPα_unit : IsUnit P_α :=
    isUnit_multistepPrecond_of_rootCondition a b 1 hPunit rfl hlead hcond hα0.le hα1
  set w : Fin 4 → ℂ := ![0, 1, -2, 1]
  set v₀ : Fin 2 × Fin 4 → ℂ := fun p ↦
    if p.1 = 1 then ((1 + (p.2 : ℂ)) ^ 2 - (α : ℂ)) * w p.2 else 0
  set Q_bad := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P
  set u₀ := Q_bad *ᵥ v₀
  let v₁ : Fin 2 × Fin 4 → ℂ := fun p ↦
    -(α : ℂ) * w p.2 * (if p.1 = 0 then (1 + (p.2 : ℂ)) else 1)
  let v₂ : Fin 2 × Fin 4 → ℂ := fun p ↦
    ((α : ℂ) ^ 2 * w p.2 / ((1 + (p.2 : ℂ)) ^ 2 - (α : ℂ))) *
      (if p.1 = 0 then (1 + (p.2 : ℂ)) else 1)
  have hd1 : (4 - (α : ℂ)) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.re_ofNat, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hd2 : (9 - (α : ℂ)) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.re_ofNat, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hd3 : (16 - (α : ℂ)) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.re_ofNat, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hsc1 : ∀ j : Fin 4,
      multistepScalarP 2 1 a b (α : ℂ) (eig j) *ᵥ (fun t ↦ v₁ (t, j)) =
        (multistepScalarP 2 1 a b (α : ℂ) (eig j) - multistepScalarK 2 1 a b (eig j)) *ᵥ
          (fun t ↦ v₀ (t, j)) := fun j ↦ by
    ext t
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    fin_cases t <;> fin_cases j <;>
      simp [multistepScalarP_def, multistepScalarK_def,
        Matrix.twistedCirculantPoly_apply_of_lt (by decide : 1 < 2),
        Matrix.lowerToeplitzPoly_apply, coeffExtend_of_lt, Fin.sum_univ_two, v₀, v₁, w, eig,
        a, b] <;>
      ring
  have hsc2 : ∀ j : Fin 4,
      multistepScalarP 2 1 a b (α : ℂ) (eig j) *ᵥ (fun t ↦ v₂ (t, j)) =
        (multistepScalarP 2 1 a b (α : ℂ) (eig j) - multistepScalarK 2 1 a b (eig j)) *ᵥ
          (fun t ↦ v₁ (t, j)) := fun j ↦ by
    ext t
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    fin_cases t <;> fin_cases j <;>
      simp only [Fin.sum_univ_two, Matrix.sub_apply, multistepScalarP_def, multistepScalarK_def,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.twistedCirculantPoly_apply_of_lt (by decide : 1 < 2), Matrix.map_apply,
        Matrix.lowerToeplitzPoly_apply, Function.comp_apply, v₁, v₂, w, eig, a, b] <;>
      norm_num <;>
      (field_simp [hd1, hd2, hd3]; ring)
  let Qinv : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P⁻¹
  have hQ_Qinv : Q_bad * Qinv = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hPinv_eq, hPPinv, Matrix.one_kronecker_one]
  have hstep_lift : ∀ v_cur v_next : Fin 2 × Fin 4 → ℂ,
      (∀ j : Fin 4, multistepScalarP 2 1 a b (α : ℂ) (eig j) *ᵥ (fun t ↦ v_next (t, j)) =
        (multistepScalarP 2 1 a b (α : ℂ) (eig j) - multistepScalarK 2 1 a b (eig j)) *ᵥ
          (fun t ↦ v_cur (t, j))) →
      P_α *ᵥ (Q_bad *ᵥ v_next) = (P_α - K) *ᵥ (Q_bad *ᵥ v_cur) := by
    intro v_cur v_next hv
    have hdiag : multistepPrecond 2 1 a b α 1 (Matrix.diagonal eig) *ᵥ v_next =
        (multistepPrecond 2 1 a b α 1 (Matrix.diagonal eig) -
          multistepAllAtOnce 2 1 a b 1 (Matrix.diagonal eig)) *ᵥ v_cur := by
      ext ⟨t, j⟩
      have htj := congr_fun (hv j) t
      rw [Matrix.sub_mulVec, Pi.sub_apply] at htj
      rw [local_multistepPrecond_diagonal_mulVec, Matrix.sub_mulVec, Pi.sub_apply,
        local_multistepPrecond_diagonal_mulVec, local_multistepAllAtOnce_diagonal_mulVec]
      simpa only [Complex.ofReal_one, one_mul] using htj
    have hconj_P : P_α * Q_bad =
        Q_bad * multistepPrecond 2 1 a b α 1 (Matrix.diagonal eig) := by
      have h1 := conj_one_kronecker_multistepPrecond (M := 2) a b α 1 hPunit eig
      change Qinv * P_α * Q_bad = _ at h1
      rw [← h1]
      simp only [← Matrix.mul_assoc, hQ_Qinv, Matrix.one_mul]
    have hconj_K : K * Q_bad = Q_bad * multistepAllAtOnce 2 1 a b 1 (Matrix.diagonal eig) := by
      have h1 := conj_one_kronecker_multistepAllAtOnce (M := 2) a b 1 hPunit eig
      change Qinv * K * Q_bad = _ at h1
      rw [← h1]
      simp only [← Matrix.mul_assoc, hQ_Qinv, Matrix.one_mul]
    calc P_α *ᵥ (Q_bad *ᵥ v_next)
        = (P_α * Q_bad) *ᵥ v_next := Matrix.mulVec_mulVec _ _ _
      _ = (Q_bad * multistepPrecond 2 1 a b α 1 (Matrix.diagonal eig)) *ᵥ v_next := by
          rw [hconj_P]
      _ = Q_bad *ᵥ (multistepPrecond 2 1 a b α 1 (Matrix.diagonal eig) *ᵥ v_next) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = Q_bad *ᵥ ((multistepPrecond 2 1 a b α 1 (Matrix.diagonal eig) -
            multistepAllAtOnce 2 1 a b 1 (Matrix.diagonal eig)) *ᵥ v_cur) := by
          rw [hdiag]
      _ = Q_bad *ᵥ (multistepPrecond 2 1 a b α 1 (Matrix.diagonal eig) *ᵥ v_cur) -
            Q_bad *ᵥ (multistepAllAtOnce 2 1 a b 1 (Matrix.diagonal eig) *ᵥ v_cur) := by
          rw [Matrix.sub_mulVec, Matrix.mulVec_sub]
      _ = (Q_bad * multistepPrecond 2 1 a b α 1 (Matrix.diagonal eig)) *ᵥ v_cur -
            (Q_bad * multistepAllAtOnce 2 1 a b 1 (Matrix.diagonal eig)) *ᵥ v_cur := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (P_α * Q_bad) *ᵥ v_cur - (K * Q_bad) *ᵥ v_cur := by
          rw [hconj_P, hconj_K]
      _ = P_α *ᵥ (Q_bad *ᵥ v_cur) - K *ᵥ (Q_bad *ᵥ v_cur) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (P_α - K) *ᵥ (Q_bad *ᵥ v_cur) := (Matrix.sub_mulVec _ _ _).symm
  have hu1 : precondIter K P_α 0 u₀ 1 = Q_bad *ᵥ v₁ := by
    have hst := precondIter_sub_eq_one_sub_inv_mul K P_α (Matrix.mulVec_zero K) u₀ 0
    simp only [sub_zero, precondIter_zero] at hst
    exact hst.trans (precondIter_step_eq_of_solve hPα_unit (hstep_lift v₀ v₁ hsc1))
  have hu2 : precondIter K P_α 0 u₀ 2 = Q_bad *ᵥ v₂ := by
    have hst := precondIter_sub_eq_one_sub_inv_mul K P_α (Matrix.mulVec_zero K) u₀ 1
    simp only [sub_zero, hu1] at hst
    exact hst.trans (precondIter_step_eq_of_solve hPα_unit (hstep_lift v₁ v₂ hsc2))
  have hQ_sq (v : Fin 2 × Fin 4 → ℂ) (t : Fin 2) (i : Fin 4) :
      (Q_bad *ᵥ (Q_bad *ᵥ v)) (t, i) =
        if (i : ℕ) = 0 then v (t, 0) + 2 * (K_sc : ℂ) * (v (t, 1) + v (t, 2) + v (t, 3))
        else v (t, i) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hPP : P * P = Matrix.of fun a b ↦
        if a = b then 1 else if a = 0 then 2 * (K_sc : ℂ) else 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    rw [hPP, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t]
    · simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_true, one_mul, Matrix.of_apply,
        Fin.sum_univ_four]
      fin_cases i <;> simp
      ring
    · intro s _ hs
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hs.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hQbad1 : ∀ t i, (Q_bad *ᵥ (precondIter K P_α 0 u₀ 1 - 0)) (t, i) =
      match t.1, i.1 with
      | 0, 1 => -(2 * (α : ℂ)) | 0, 2 => 6 * (α : ℂ) | 0, 3 => -(4 * (α : ℂ))
      | 1, 1 => -(α : ℂ) | 1, 2 => 2 * (α : ℂ) | 1, 3 => -(α : ℂ) | _, _ => 0 := by
    intro t i
    rw [sub_zero, hu1, hQ_sq v₁ t i]
    fin_cases t <;> fin_cases i <;> simp [v₁, w, -mul_eq_zero]
    all_goals ring
  have hnorm1 : ‖Q_bad *ᵥ (precondIter K P_α 0 u₀ 1 - 0)‖ = 6 * α := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨t, i⟩ ↦ ?_) ?_
    · rw [hQbad1 t i]
      fin_cases t <;> fin_cases i <;>
        simp [norm_neg, Complex.norm_real, Real.norm_of_nonneg hα0.le] <;> linarith
    · have h02 := norm_le_pi_norm (Q_bad *ᵥ (precondIter K P_α 0 u₀ 1 - 0)) (0, 2)
      rw [hQbad1 0 2] at h02
      simpa [Complex.norm_real, Real.norm_of_nonneg hα0.le] using h02
  have hQbad2_10 : (Q_bad *ᵥ (precondIter K P_α 0 u₀ 2 - 0)) (1, 0) =
      ((2 * K_sc * α ^ 2 * (1 / (4 - α) - 2 / (9 - α) + 1 / (16 - α)) : ℝ) : ℂ) := by
    have hv2_0 : v₂ (1, 0) = 0 := by simp [v₂, w]
    have hv2_1 : v₂ (1, 1) = (α : ℂ) ^ 2 / (4 - (α : ℂ)) := by
      simp only [v₂, w, Fin.isValue, Fin.val_one, Nat.cast_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
      norm_num
    have hv2_2 : v₂ (1, 2) = -(2 * (α : ℂ) ^ 2 / (9 - (α : ℂ))) := by
      simp only [v₂, w, Fin.isValue, Fin.val_two, Nat.cast_ofNat, Matrix.cons_val,
        show (1 : Fin 2) ≠ 0 from by decide, ite_false, mul_one]
      norm_num; ring
    have hv2_3 : v₂ (1, 3) = (α : ℂ) ^ 2 / (16 - (α : ℂ)) := by
      simp only [v₂, w, Fin.isValue, show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat,
        Matrix.cons_val, show (1 : Fin 2) ≠ 0 from by decide, ite_false, mul_one]
      norm_num
    rw [sub_zero, hu2, hQ_sq v₂ 1 0, Fin.val_zero, ite_eq_left rfl, hv2_0, hv2_1, hv2_2, hv2_3]
    push_cast
    ring
  have hsum_gt : (1 / 12 : ℝ) < 1 / (4 - α) - 2 / (9 - α) + 1 / (16 - α) := by
    have hd1r : 0 < 4 - α := by linarith
    have hd2r : 0 < 9 - α := by linarith
    have hd3r : 0 < 16 - α := by linarith
    have hid : 1 / (4 - α) - 2 / (9 - α) + 1 / (16 - α) =
        (52 + 2 * α) / ((4 - α) * (9 - α) * (16 - α)) := by
      field_simp [hd1r.ne', hd2r.ne', hd3r.ne']; ring
    rw [hid, lt_div_iff₀ (by positivity)]
    have hprod_le : (4 - α) * (9 - α) * (16 - α) < 576 := by
      have h1 : (4 - α) * (9 - α) < 36 := by nlinarith
      nlinarith
    linarith
  have hnorm2_gt : K_sc * α ^ 2 / 6 < ‖Q_bad *ᵥ (precondIter K P_α 0 u₀ 2 - 0)‖ := by
    have hcomp := norm_le_pi_norm (Q_bad *ᵥ (precondIter K P_α 0 u₀ 2 - 0)) (1, 0)
    rw [hQbad2_10, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hcomp
    have hlt : K_sc * α ^ 2 / 6 <
        2 * K_sc * α ^ 2 * (1 / (4 - α) - 2 / (9 - α) + 1 / (16 - α)) := by
      have hk_pos : 0 < K_sc * α ^ 2 := by positivity
      linarith [mul_lt_mul_of_pos_left hsum_gt hk_pos]
    exact hlt.trans_le hcomp
  refine ⟨hPunit, hspec, hnorm_bdf, hAst_bdf, hlead, hcond, hα0, hα_lt, hPα_unit, hnorm1, ?_⟩
  rw [hnorm1]
  have hca_lt : c * α < 1 / 4 := by
    dsimp only [α]
    rw [show c * (1 / (4 * (c + 1))) = c / (4 * (c + 1)) by ring, div_lt_div_iff₀ (by positivity)
      (by norm_num)]
    linarith
  have hfac_lt : c * α / (1 - c * α) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hrhs_lt : (c * α / (1 - c * α)) * (6 * α) < 2 * α := by nlinarith
  have hlhs_gt : 2 * α ≤ K_sc * α ^ 2 / 6 := by
    have hk_eq : K_sc * α ^ 2 / 6 = (1000 / 24) * α := by
      dsimp only [K_sc, α]
      field_simp [hcp1.ne']
      ring
    linarith
  linarith

/-- Missing leading-coefficient condition `a₀ + Δt λ b₀ ≠ 0` in ``:
for the normalized, consistent, zero-stable 2-step scheme `a = ![1, -1, 0]`, `b = ![-1, 2, 0]`,
`A = 1`, `Δt = 1`, `M = 3`, and `u₀ = (0, 0, 1)`, `p(s; 1) = s` satisfies the Dahlquist root
condition and `P_α` is invertible for every `α ≠ 0`, yet `err^k = u₀` identically for all `k`. -/
theorem erratum_thm_multi_missing_lead_cond :
    let a : Fin 3 → ℝ := ![1, -1, 0]
    let b : Fin 3 → ℝ := ![-1, 2, 0]
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let K := multistepAllAtOnce 3 2 a b 1 A
    let u₀ : Fin 3 × Fin 1 → ℂ := fun p ↦ if p.1 = 2 then 1 else 0
    (toLinearMultistep 2 a b).IsNormalized ∧
      (toLinearMultistep 2 a b).IsConsistent ∧
      (toLinearMultistep 2 a b).IsZeroStable ∧
      IsRightHalfPlaneSpectrum A ∧
      (∀ lam ∈ spectrum ℂ A, LinearMultistep.SatisfiesDahlquistRootCondition
        (multistepCharPoly 2 a b ((1 : ℂ) * lam))) ∧
      ∀ {α : ℝ}, α ≠ 0 →
        let P_α := multistepPrecond 3 2 a b α 1 A
        IsUnit P_α ∧ ∀ k : ℕ, precondIter K P_α 0 u₀ k = u₀ := by
  dsimp only
  set a : Fin 3 → ℝ := ![1, -1, 0]
  set b : Fin 3 → ℝ := ![-1, 2, 0]
  set A : Matrix (Fin 1) (Fin 1) ℂ := 1
  set K := multistepAllAtOnce 3 2 a b 1 A
  set u₀ : Fin 3 × Fin 1 → ℂ := fun p ↦ if p.1 = 2 then 1 else 0
  have hrev0 : (Fin.rev 0 : Fin 3) = 2 := by decide
  have hrev1 : (Fin.rev 1 : Fin 3) = 1 := by decide
  have hrev2 : (Fin.rev 2 : Fin 3) = 0 := by decide
  have hnorm : (toLinearMultistep 2 a b).IsNormalized := by simp [a]
  have hcons : (toLinearMultistep 2 a b).IsConsistent := by
    rw [LinearMultistep.isConsistent_def, LinearMultistep.errorConstant_zero,
      LinearMultistep.errorConstant_succ, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [toLinearMultistep_alpha, toLinearMultistep_beta, hrev0, hrev1, hrev2, Fin.val_zero,
      Fin.val_one, Fin.val_two, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    norm_num [a, b]
  have hzs : (toLinearMultistep 2 a b).IsZeroStable := by
    rw [LinearMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition (by decide) hnorm]
    intro ζ hζ
    have hpoly : (toLinearMultistep 2 a b).rhoPoly = X ^ 2 - X := by
      rw [LinearMultistep.rhoPoly_def, Fin.sum_univ_three]
      simp only [toLinearMultistep_alpha, hrev0, hrev1, hrev2, Fin.val_zero, Fin.val_one,
        Fin.val_two, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero,
        pow_one, map_neg, map_one]
      simp; ring
    have h1 : ((X ^ 2 - X : ℝ[X]).eval₂ (algebraMap ℝ ℂ) ζ) = 0 := by
      simpa [hpoly, Polynomial.aeval_def] using hζ
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X] at h1
    have hroot : ζ * (ζ - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp hroot with rfl | h1'
    · exact ⟨by simp, fun h ↦ by simp at h⟩
    · rcases sub_eq_zero.mp h1' with rfl
      refine ⟨by simp, fun _ ↦ ?_⟩
      simp [hpoly]
  have hP1 : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℂ) := isUnit_one
  have hA1 : A = 1 * Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) * (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ :=
    by simp [A]
  have hspec : IsRightHalfPlaneSpectrum A :=
    (isRightHalfPlaneSpectrum_iff_forall_re_nonneg hP1 hA1).mpr fun _ ↦ by simp
  have hcond : ∀ lam ∈ spectrum ℂ A,
      LinearMultistep.SatisfiesDahlquistRootCondition
        (multistepCharPoly 2 a b ((1 : ℂ) * lam)) := by
    intro lam hlam ζ hζ
    obtain ⟨j, rfl⟩ := (mem_spectrum_iff_of_diagonalized hP1 hA1).mp hlam
    have hpoly : multistepCharPoly 2 a b ((1 : ℂ) * 1) = X := by
      rw [multistepCharPoly_def, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, a, b, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_one, Complex.ofReal_neg,
        Complex.ofReal_zero, Complex.ofReal_ofNat, mul_one, mul_zero, add_zero]
      rw [show (1 + 1 * (-1 : ℂ)) = 0 by norm_num, show (-1 + 1 * (2 : ℂ)) = 1 by norm_num]
      simp
    rw [hpoly, Polynomial.coe_aeval_eq_eval, Polynomial.eval_X] at hζ
    subst hζ
    exact ⟨by simp, fun h ↦ by simp at h⟩
  refine ⟨hnorm, hcons, hzs, hspec, hcond, fun {α} hα ↦ ?_⟩
  set P_α := multistepPrecond 3 2 a b α 1 A
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hPα_entry (i j : Fin 3) (x y : Fin 1) :
      P_α (i, x) (j, y) =
        if i.1 = 0 ∧ j.1 = 2 then (α : ℂ)
        else if i.1 = 1 ∧ j.1 = 0 then 1
        else if i.1 = 2 ∧ j.1 = 1 then 1 else 0 := by
    fin_cases x; fin_cases y
    fin_cases i <;> fin_cases j <;>
      simp [P_α, multistepPrecond_def, A,
        Matrix.twistedCirculantPoly_apply_of_lt (by decide : 2 < 3),
        coeffExtend_of_lt, a, b] <;> ring_nf
  let P_inv : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℂ := Matrix.of fun p q ↦
    if p.1.1 = 0 ∧ q.1.1 = 1 then 1
    else if p.1.1 = 1 ∧ q.1.1 = 2 then 1
    else if p.1.1 = 2 ∧ q.1.1 = 0 then (α : ℂ)⁻¹ else 0
  have hmul1 : P_α * P_inv = 1 := by
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases x; fin_cases y
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, hPα_entry, P_inv, hα_ne]
  have hmul2 : P_inv * P_α = 1 := by
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases x; fin_cases y
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, hPα_entry, P_inv, hα_ne]
  have hPα_unit : IsUnit P_α := ⟨⟨P_α, P_inv, hmul1, hmul2⟩, rfl⟩
  have hsolve : P_α *ᵥ u₀ = (P_α - K) *ᵥ u₀ := by
    ext ⟨i, x⟩; fin_cases x
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    fin_cases i <;>
      simp [hPα_entry, u₀, K, multistepAllAtOnce_def, A,
        Matrix.lowerToeplitzPoly_apply, coeffExtend_of_lt, a, b]
  refine ⟨hPα_unit, fun k ↦ ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hst := precondIter_sub_eq_one_sub_inv_mul K P_α (Matrix.mulVec_zero K) u₀ k
    simp only [sub_zero, ih] at hst
    exact hst.trans (precondIter_step_eq_of_solve hPα_unit hsolve)

private lemma leapfrog_charPoly_eq (z : ℂ) :
    multistepCharPoly 2 ![1, 0, -1] ![0, 2, 0] z = X ^ 2 + C (2 * z) * X - 1 := by
  rw [multistepCharPoly_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_one, Complex.ofReal_zero,
    Complex.ofReal_neg, Complex.ofReal_ofNat, mul_zero, add_zero, zero_add]
  simp only [C_1, one_mul, C_neg]
  rw [mul_comm z 2]
  ring

private lemma leapfrog_rootCondition (θ : ℝ) (hsin_pos : 0 < Real.sin θ) :
    let a : Fin 3 → ℝ := ![1, 0, -1]
    let b : Fin 3 → ℝ := ![0, 2, 0]
    (LinearMultistep.SatisfiesDahlquistRootCondition
      (multistepCharPoly 2 a b ((Real.cos θ : ℂ) * Complex.I))) ∧
    (LinearMultistep.SatisfiesDahlquistRootCondition
      (multistepCharPoly 2 a b ((Real.cos θ : ℂ) * (-Complex.I)))) := by
  intro a b
  have hsc : Complex.normSq ((Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)) = 1 := by
    simp [Complex.normSq_apply]; ring_nf; exact Real.sin_sq_add_cos_sq θ
  have hcs : Complex.normSq ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) = 1 := by
    simp [Complex.normSq_apply]; ring_nf; exact Real.sin_sq_add_cos_sq θ
  have hsin_sq_cos : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hsin_ne : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  refine ⟨fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hp : multistepCharPoly 2 a b ((Real.cos θ : ℂ) * Complex.I) =
        X ^ 2 + C (2 * ((Real.cos θ : ℂ) * Complex.I)) * X - 1 := leapfrog_charPoly_eq _
    have hfac : (X ^ 2 + C (2 * ((Real.cos θ : ℂ) * Complex.I)) * X - 1 : ℂ[X]).eval ζ =
        (ζ - ((Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ))) *
          (ζ - (-(Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ))) := by
      simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
      ring_nf; rw [Complex.I_sq]; linear_combination hsin_sq_cos
    rw [hp, Polynomial.coe_aeval_eq_eval, hfac] at hζ
    have hderiv : (X ^ 2 + C (2 * ((Real.cos θ : ℂ) * Complex.I)) * X - 1 : ℂ[X]).derivative.eval
        ζ = 2 * ζ + 2 * Complex.I * (Real.cos θ : ℂ) := by
      rw [derivative_sub, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_one,
        sub_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      norm_num; ring
    rcases mul_eq_zero.mp hζ with h1 | h2
    · obtain rfl : ζ = (Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ) := sub_eq_zero.mp h1
      have hn : ‖(Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)‖ = 1 := by
        have hsq : ‖(Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, hsc]
        nlinarith [norm_nonneg ((Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ))]
      refine ⟨hn.le, fun _ ↦ ?_⟩
      rw [hp, Polynomial.coe_aeval_eq_eval, hderiv,
        show 2 * ((Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)) +
          2 * Complex.I * (Real.cos θ : ℂ) = 2 * (Real.sin θ : ℂ) by ring]
      exact mul_ne_zero two_ne_zero hsin_ne
    · obtain rfl : ζ = -(Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ) := sub_eq_zero.mp h2
      have hn : ‖-(Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)‖ = 1 := by
        have hsq : ‖-(Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)‖ ^ 2 = 1 := by
          rw [show -(Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ) =
            -((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) by ring, norm_neg,
            ← Complex.normSq_eq_norm_sq, hcs]
        nlinarith [norm_nonneg (-(Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ))]
      refine ⟨hn.le, fun _ ↦ ?_⟩
      rw [hp, Polynomial.coe_aeval_eq_eval, hderiv,
        show 2 * (-(Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)) +
          2 * Complex.I * (Real.cos θ : ℂ) = -(2 * (Real.sin θ : ℂ)) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hsin_ne)
  · have hp : multistepCharPoly 2 a b ((Real.cos θ : ℂ) * (-Complex.I)) =
        X ^ 2 + C (2 * ((Real.cos θ : ℂ) * (-Complex.I))) * X - 1 := leapfrog_charPoly_eq _
    have hfac : (X ^ 2 + C (2 * ((Real.cos θ : ℂ) * (-Complex.I))) * X - 1 : ℂ[X]).eval ζ =
        (ζ - ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ))) *
          (ζ - (-(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ))) := by
      simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
      ring_nf; rw [Complex.I_sq]; linear_combination hsin_sq_cos
    rw [hp, Polynomial.coe_aeval_eq_eval, hfac] at hζ
    have hderiv : (X ^ 2 + C (2 * ((Real.cos θ : ℂ) * (-Complex.I))) * X - 1 :
        ℂ[X]).derivative.eval ζ = 2 * ζ - 2 * Complex.I * (Real.cos θ : ℂ) := by
      rw [derivative_sub, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_one,
        sub_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      norm_num; ring
    rcases mul_eq_zero.mp hζ with h1 | h2
    · obtain rfl : ζ = (Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ) := sub_eq_zero.mp h1
      have hn : ‖(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)‖ = 1 := by
        have hsq : ‖(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, hcs]
        nlinarith [norm_nonneg ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ))]
      refine ⟨hn.le, fun _ ↦ ?_⟩
      rw [hp, Polynomial.coe_aeval_eq_eval, hderiv,
        show 2 * ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) -
          2 * Complex.I * (Real.cos θ : ℂ) = 2 * (Real.sin θ : ℂ) by ring]
      exact mul_ne_zero two_ne_zero hsin_ne
    · obtain rfl : ζ = -(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ) := sub_eq_zero.mp h2
      have hn : ‖-(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)‖ = 1 := by
        have hsq : ‖-(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)‖ ^ 2 = 1 := by
          rw [show -(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ) =
            -((Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)) by ring, norm_neg,
            ← Complex.normSq_eq_norm_sq, hsc]
        nlinarith [norm_nonneg (-(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ))]
      refine ⟨hn.le, fun _ ↦ ?_⟩
      rw [hp, Polynomial.coe_aeval_eq_eval, hderiv,
        show 2 * (-(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) -
          2 * Complex.I * (Real.cos θ : ℂ) = -(2 * (Real.sin θ : ℂ)) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hsin_ne)

private lemma leapfrog_rec_closed (θ : ℝ) (hsin : Real.sin θ ≠ 0) (N : ℕ) (u : ℕ → ℂ)
    (hrec : ∀ m < N, u (m + 2) + (2 * Complex.I * (Real.cos θ : ℂ)) * u (m + 1) - u m = 0) :
    let w : ℕ → ℂ := fun n ↦
      (-Complex.I) ^ n * ((Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ : ℝ) : ℂ)
    ∀ n : ℕ, n + 1 < N → u (n + 2) = w (n + 1) * u 1 + w n * u 0 := by
  intro w
  have hw0 : w 0 = 1 := by
    simp only [w, pow_zero, Nat.reduceAdd, Nat.cast_one, one_mul]
    rw [div_self hsin, Complex.ofReal_one]
  have hw1 : w 1 = -(2 * Complex.I * (Real.cos θ : ℂ)) := by
    have hr : Real.sin (((1 + 1 : ℕ) : ℝ) * θ) / Real.sin θ = 2 * Real.cos θ := by
      rw [show (1 + 1 : ℕ) = 2 by rfl, Nat.cast_ofNat, Real.sin_two_mul]
      field_simp [hsin]
    dsimp only [w]
    rw [pow_one, hr]
    push_cast; ring
  have hw_rec : ∀ m : ℕ, w (m + 2) + (2 * Complex.I * (Real.cos θ : ℂ)) * w (m + 1) - w m = 0 := by
    intro m
    have htrig : Real.sin (((m + 3 : ℕ) : ℝ) * θ) + Real.sin (((m + 1 : ℕ) : ℝ) * θ) -
        2 * Real.sin (((m + 2 : ℕ) : ℝ) * θ) * Real.cos θ = 0 := by
      have ha : ((m + 3 : ℕ) : ℝ) * θ = ((m + 2 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have hb : ((m + 1 : ℕ) : ℝ) * θ = ((m + 2 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    have hr_eq : (Real.sin (((m + 3 : ℕ) : ℝ) * θ) / Real.sin θ +
        Real.sin (((m + 1 : ℕ) : ℝ) * θ) / Real.sin θ -
        2 * (Real.sin (((m + 2 : ℕ) : ℝ) * θ) / Real.sin θ) * Real.cos θ) = 0 := by
      field_simp [hsin]
      rw [mul_comm θ ↑(m + 1), mul_comm θ ↑(m + 2), htrig, mul_zero]
    have hC : ((Real.sin (((m + 3 : ℕ) : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) +
        ((Real.sin (((m + 1 : ℕ) : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) -
        2 * ((Real.sin (((m + 2 : ℕ) : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) * (Real.cos θ : ℂ) = 0 := by
      have := congrArg Complex.ofReal hr_eq
      simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_zero] using this
    have h12 : m + 1 + 1 = m + 2 := by omega
    have h21 : m + 2 + 1 = m + 3 := by omega
    have hI2 : (-Complex.I) ^ (m + 2) = -((-Complex.I) ^ m) := by
      rw [pow_add]; ring_nf; simp [Complex.I_sq]
    have hI1 : (-Complex.I) ^ (m + 1) = (-Complex.I) ^ m * (-Complex.I) := by rw [pow_succ]
    have hIsq : (2 * Complex.I * (-Complex.I)) = 2 := by
      rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    calc w (m + 2) + (2 * Complex.I * (Real.cos θ : ℂ)) * w (m + 1) - w m
        = -((-Complex.I) ^ m) * ((Real.sin (((m + 3 : ℕ) : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) +
            2 * Complex.I * (Real.cos θ : ℂ) * ((-Complex.I) ^ m * (-Complex.I) *
              ((Real.sin (((m + 2 : ℕ) : ℝ) * θ) / Real.sin θ : ℝ) : ℂ)) -
            (-Complex.I) ^ m * ((Real.sin (((m + 1 : ℕ) : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) := by
          dsimp only [w]
          rw [h12, h21, hI2, hI1, neg_mul]
      _ = -((-Complex.I) ^ m) *
            (((Real.sin (((m + 3 : ℕ) : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) +
              ((Real.sin (((m + 1 : ℕ) : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) -
              2 * ((Real.sin (((m + 2 : ℕ) : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) *
                (Real.cos θ : ℂ)) := by
          linear_combination (Real.cos θ : ℂ) *
            ((Real.sin (((m + 2 : ℕ) : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) * (-Complex.I) ^ m * hIsq
      _ = 0 := by rw [hC, mul_zero]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | _ | k
    · have h0 := hrec 0 (by omega)
      rw [hw0, hw1, one_mul]
      linear_combination h0
    · have h0 := hrec 0 (by omega)
      have h1 := hrec 1 (by omega)
      have hw2 := hw_rec 0
      have hu2 : u 2 = w 1 * u 1 + w 0 * u 0 := by
        rw [hw0, hw1, one_mul]; linear_combination h0
      calc u (0 + 1 + 2) = -(2 * Complex.I * (Real.cos θ : ℂ)) * u 2 + u 1 := by
            linear_combination h1
        _ = -(2 * Complex.I * (Real.cos θ : ℂ)) * (w 1 * u 1 + w 0 * u 0) + u 1 := by rw [hu2]
        _ = (-(2 * Complex.I * (Real.cos θ : ℂ)) * w 1 + w 0) * u 1 +
            (-(2 * Complex.I * (Real.cos θ : ℂ)) * w 0) * u 0 := by rw [hw0]; ring
        _ = w (0 + 1 + 1) * u 1 + w (0 + 1) * u 0 := by
            congr 2
            · linear_combination -hw2
            · rw [hw0, hw1]; ring
    · have ih1 := ih (k + 1) (by omega) (by omega)
      have ih0 := ih k (by omega) (by omega)
      have hk := hrec (k + 2) (by omega)
      have hwk1 := hw_rec (k + 1)
      have hwk0 := hw_rec k
      calc u (k + 1 + 1 + 2) = -(2 * Complex.I * (Real.cos θ : ℂ)) * u (k + 3) + u (k + 2) := by
            linear_combination hk
        _ = -(2 * Complex.I * (Real.cos θ : ℂ)) * (w (k + 2) * u 1 + w (k + 1) * u 0) +
            (w (k + 1) * u 1 + w k * u 0) := by rw [ih1, ih0]
        _ = (-(2 * Complex.I * (Real.cos θ : ℂ)) * w (k + 2) + w (k + 1)) * u 1 +
            (-(2 * Complex.I * (Real.cos θ : ℂ)) * w (k + 1) + w k) * u 0 := by ring
        _ = w (k + 1 + 1 + 1) * u 1 + w (k + 1 + 1) * u 0 := by
            congr 2
            · linear_combination -hwk1
            · linear_combination -hwk0

/-- Non-uniformity of the contraction constant `c` in `Δt` under Assumption 2 alone:
for the normalized, second-order consistent Leapfrog scheme (`r = 2`, `a = ![1, 0, -1]`,
`b = ![0, 2, 0]`) and skew-Hermitian acoustic-wave matrix `A = !![0, -1; 1, 0]`, every
`Δt ∈ (0, 1)` satisfies Assumption 2 and nonzero leading coefficient, yet for every `c ≥ 1`
there exist `M > 2`, `Δt ∈ (0, 1)`, `α ∈ (0, 1 / (2 c))`, and `u₀` violating
`‖(I_M ⊗ P⁻¹) err¹‖ ≤ (c α / (1 - c α)) ‖(I_M ⊗ P⁻¹) err⁰‖`. -/
theorem erratum_thm_multi_dt_nonuniform :
    let a : Fin 3 → ℝ := ![1, 0, -1]
    let b : Fin 3 → ℝ := ![0, 2, 0]
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i.1, j.1 with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -Complex.I | 1, 1 => Complex.I | _, _ => 0
    let eig : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    (toLinearMultistep 2 a b).IsNormalized ∧
      (toLinearMultistep 2 a b).IsConsistentOfOrder 2 ∧
      IsUnit P ∧ A = P * Matrix.diagonal eig * P⁻¹ ∧ IsRightHalfPlaneSpectrum A ∧
      ∀ c ≥ (1 : ℝ), ∃ (M : ℕ) (Δt α : ℝ) (u₀ : Fin M × Fin 2 → ℂ),
        2 < M ∧ 0 < Δt ∧ 0 < α ∧ α < 1 / (2 * c) ∧
          (∀ lam ∈ spectrum ℂ A, (a 0 : ℂ) + (Δt : ℂ) * lam * (b 0 : ℂ) ≠ 0) ∧
          (∀ lam ∈ spectrum ℂ A, LinearMultistep.SatisfiesDahlquistRootCondition
            (multistepCharPoly 2 a b ((Δt : ℂ) * lam))) ∧
          IsUnit (multistepPrecond M 2 a b α Δt A) ∧
          ¬ (‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P⁻¹) *ᵥ
              (precondIter (multistepAllAtOnce M 2 a b Δt A)
                (multistepPrecond M 2 a b α Δt A) 0 u₀ 1 - 0)‖ ≤
            (c * α / (1 - c * α)) *
              ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P⁻¹) *ᵥ (u₀ - 0)‖) := by
  dsimp only
  set a : Fin 3 → ℝ := ![1, 0, -1]
  set b : Fin 3 → ℝ := ![0, 2, 0]
  set A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ match i.1, j.1 with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
  set P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -Complex.I | 1, 1 => Complex.I | _, _ => 0
  set eig : Fin 2 → ℂ := ![Complex.I, -Complex.I]
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 0 => 1 | 0, 1 => Complex.I | 1, 0 => 1 | 1, 1 => -Complex.I | _, _ => 0
  have hPPinv : P * Pinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf
    simp [Complex.I_sq]
  have hPinvP : Pinv * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have hPunit : IsUnit P := ⟨⟨P, Pinv, hPPinv, hPinvP⟩, rfl⟩
  have hPinv_eq : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hPPinv
  have hA : A = P * Matrix.diagonal eig * P⁻¹ := by
    rw [hPinv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, P, Pinv, eig, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf
    simp [Complex.I_sq]
  have hspec : IsRightHalfPlaneSpectrum A :=
    (isRightHalfPlaneSpectrum_iff_forall_re_nonneg hPunit hA).mpr fun j ↦ by
      fin_cases j <;> simp [eig]
  have hnorm : (toLinearMultistep 2 a b).IsNormalized := by simp [a]
  have hcons : (toLinearMultistep 2 a b).IsConsistentOfOrder 2 := by
    intro q hq
    interval_cases q <;>
      simp [LinearMultistep.errorConstant_def, Fin.sum_univ_three, Nat.factorial, a, b]
    norm_num
  refine ⟨hnorm, hcons, hPunit, hA, hspec, fun c hc1 ↦ ?_⟩
  let N : ℕ := Nat.ceil (10 * c) + 3
  have hN3 : 3 ≤ N := Nat.le_add_left 3 _
  have hc_lt_N : 10 * c ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 3)
  let θ : ℝ := Real.pi / (2 * (N : ℝ))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp only [θ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h2N : (2 : ℝ) < 2 * N := by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN3]
    nlinarith [Real.pi_pos]
  let Δt : ℝ := Real.cos θ
  have hΔt_pos : 0 < Δt := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  let α : ℝ := 1 / (4 * c)
  have hcpos : 0 < c := by linarith
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 / (2 * c) := by
    dsimp only [α]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hα1 : α < 1 := by
    have : 1 / (2 * c) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hlead : ∀ lam ∈ spectrum ℂ A, (a 0 : ℂ) + (Δt : ℂ) * lam * (b 0 : ℂ) ≠ 0 :=
    fun lam _ ↦ by simp [a, b]
  have hcond : ∀ lam ∈ spectrum ℂ A,
      LinearMultistep.SatisfiesDahlquistRootCondition
        (multistepCharPoly 2 a b ((Δt : ℂ) * lam)) := by
    intro lam hlam
    obtain ⟨j, rfl⟩ := (mem_spectrum_iff_of_diagonalized hPunit hA).mp hlam
    have hrc := leapfrog_rootCondition θ hsin_pos
    fin_cases j
    · simpa [eig, Δt] using hrc.1
    · simpa [eig, Δt] using hrc.2
  set K := multistepAllAtOnce N 2 a b Δt A
  set P_α := multistepPrecond N 2 a b α Δt A
  have hPα_unit : IsUnit P_α :=
    isUnit_multistepPrecond_of_rootCondition a b Δt hPunit hA hlead hcond hα_pos.le hα1
  let e_last : Fin N × Fin 2 → ℂ := fun p ↦ if (p.1 : ℕ) = N - 1 ∧ p.2 = 0 then 1 else 0
  let Q1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ := (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ P
  let Q : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ := (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ P⁻¹
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPunit
  have hQ_Q1 : Q * Q1 = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.nonsing_inv_mul _ hPdet,
      Matrix.one_kronecker_one]
  have hQ1_Q : Q1 * Q = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hPdet,
      Matrix.one_kronecker_one]
  let u₀ : Fin N × Fin 2 → ℂ := Q1 *ᵥ e_last
  refine ⟨N, Δt, α, u₀, by omega, hΔt_pos, hα_pos, hα_lt, hlead, hcond, hPα_unit, ?_⟩
  have hQu0 : Q *ᵥ u₀ = e_last := by
    rw [Matrix.mulVec_mulVec, hQ_Q1, Matrix.one_mulVec]
  have hnorm0 : ‖Q *ᵥ (u₀ - 0)‖ = 1 := by
    rw [sub_zero, hQu0]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ⟨n, j⟩ ↦ ?_) ?_
    · dsimp only [e_last]; split_ifs <;> simp
    · simpa [e_last] using norm_le_pi_norm e_last (⟨N - 1, by omega⟩, 0)
  have hca_eq : c * α / (1 - c * α) = 1 / 3 := by
    have hca : c * α = 1 / 4 := by dsimp only [α]; field_simp [hcpos.ne']
    rw [hca]; norm_num
  rw [hnorm0, hca_eq, mul_one]
  intro hle
  change ‖Q *ᵥ (precondIter K P_α 0 u₀ 1 - 0)‖ ≤ 1 / 3 at hle
  set u₁ := precondIter K P_α 0 u₀ 1
  have hu1_eq : P_α *ᵥ u₁ = (P_α - K) *ᵥ u₀ := by
    have hPα_det : IsUnit P_α.det := (Matrix.isUnit_iff_isUnit_det P_α).mp hPα_unit
    have hsub := precondIter_sub_eq_one_sub_inv_mul K P_α (Matrix.mulVec_zero K) u₀ 0
    simp only [sub_zero, precondIter_zero] at hsub
    change u₁ = (1 - P_α⁻¹ * K) *ᵥ u₀ at hsub
    have hmul := congr_arg (P_α *ᵥ ·) hsub
    rwa [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hPα_det, Matrix.one_mul] at hmul
  have hLHS_dec : Q * P_α = multistepPrecond N 2 a b α Δt (Matrix.diagonal eig) * Q := by
    have h1 := conj_one_kronecker_multistepPrecond (M := N) a b α Δt hPunit eig
    rw [← hA] at h1
    change Q * P_α * Q1 = _ at h1
    rw [← h1]
    simp only [Matrix.mul_assoc, hQ1_Q, Matrix.mul_one]
  have hRHS_dec : Q * (P_α - K) =
      (multistepPrecond N 2 a b α Δt (Matrix.diagonal eig) -
        multistepAllAtOnce N 2 a b Δt (Matrix.diagonal eig)) * Q := by
    rw [Matrix.mul_sub, hLHS_dec, Matrix.sub_mul]
    congr 1
    have h1 := conj_one_kronecker_multistepAllAtOnce (M := N) a b Δt hPunit eig
    rw [← hA] at h1
    change Q * K * Q1 = _ at h1
    rw [← h1]
    simp only [Matrix.mul_assoc, hQ1_Q, Matrix.mul_one]
  have hq := congr_arg (Q *ᵥ ·) hu1_eq
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLHS_dec, hRHS_dec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQu0] at hq
  let ξ_next : Fin N → ℂ := fun n ↦ (Q *ᵥ u₁) (n, 0)
  let ξ_cur : Fin N → ℂ := fun n ↦ e_last (n, 0)
  have hscalar : multistepScalarP N 2 a b (α : ℂ) ((Δt : ℂ) * Complex.I) *ᵥ ξ_next =
      (multistepScalarP N 2 a b (α : ℂ) ((Δt : ℂ) * Complex.I) -
        multistepScalarK N 2 a b ((Δt : ℂ) * Complex.I)) *ᵥ ξ_cur := by
    ext n
    have hn := congr_fun hq (n, 0)
    rw [local_multistepPrecond_diagonal_mulVec, Matrix.sub_mulVec, Pi.sub_apply,
      local_multistepPrecond_diagonal_mulVec, local_multistepAllAtOnce_diagonal_mulVec,
      ← Pi.sub_apply, ← Matrix.sub_mulVec] at hn
    simpa [eig] using hn
  have hht := (multistep_headTail_iff (by omega : 2 < N) a b (α : ℂ) ((Δt : ℂ) * Complex.I)
    ξ_next ξ_cur).mp hscalar
  dsimp only at hht
  let tailInit : Fin 2 → ℂ := fun n ↦
    (α : ℂ) * (ξ_next ⟨N - 2 + (n : ℕ), by have := n.isLt; omega⟩ -
      ξ_cur ⟨N - 2 + (n : ℕ), by have := n.isLt; omega⟩)
  let ξ_seq : Fin (2 + N) → ℂ := Fin.append tailInit ξ_next
  let u : ℕ → ℂ := fun k ↦ if hk : k < 2 + N then ξ_seq ⟨k, hk⟩ else 0
  have hrec : ∀ m < N, u (m + 2) + (2 * Complex.I * (Real.cos θ : ℂ)) * u (m + 1) - u m = 0 := by
    intro m hm
    have hmn := hht ⟨m, hm⟩
    rw [Fin.sum_univ_three] at hmn
    have hm0 : m + 2 < 2 + N := by omega
    have hm1 : m + 1 < 2 + N := by omega
    have hm2 : m < 2 + N := by omega
    have h2 : ξ_seq ⟨2 + m - 0, by omega⟩ = u (m + 2) := by
      change ξ_seq ⟨2 + m - 0, by omega⟩ = if hk : m + 2 < 2 + N then ξ_seq ⟨m + 2, hk⟩ else 0
      rw [dite_eq_left hm0]
      congr 1; exact Fin.ext (by dsimp; omega)
    have h1 : ξ_seq ⟨2 + m - 1, by omega⟩ = u (m + 1) := by
      change ξ_seq ⟨2 + m - 1, by omega⟩ = if hk : m + 1 < 2 + N then ξ_seq ⟨m + 1, hk⟩ else 0
      rw [dite_eq_left hm1]
      congr 1; exact Fin.ext (by dsimp; omega)
    have h0 : ξ_seq ⟨2 + m - 2, by omega⟩ = u m := by
      change ξ_seq ⟨2 + m - 2, by omega⟩ = if hk : m < 2 + N then ξ_seq ⟨m, hk⟩ else 0
      rw [dite_eq_left hm2]
      congr 1; exact Fin.ext (by dsimp; omega)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, a, b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.ofReal_neg, Complex.ofReal_ofNat, mul_zero, add_zero, zero_add] at hmn
    change (1 * ξ_seq ⟨2 + m - 0, _⟩ + (Δt : ℂ) * Complex.I * 2 * ξ_seq ⟨2 + m - 1, _⟩ +
      -1 * ξ_seq ⟨2 + m - 2, _⟩ = 0) at hmn
    rw [h2, h1, h0] at hmn
    rw [← hmn]
    simp only [Δt]
    ring
  let w : ℕ → ℂ := fun n ↦
    (-Complex.I) ^ n * ((Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ : ℝ) : ℂ)
  have hu_closed := leapfrog_rec_closed θ hsin_pos.ne' N u hrec
  have hξ_next_le : ∀ j : Fin N, ‖ξ_next j‖ ≤ 1 / 3 := fun j ↦ by
    have hj := norm_le_pi_norm (Q *ᵥ (u₁ - 0)) (j, 0)
    rw [sub_zero] at hj
    exact hj.trans (by simpa [sub_zero] using hle)
  have hu0_eq : u 0 = (α : ℂ) * ξ_next ⟨N - 2, by omega⟩ := by
    simp only [u, dite_eq_left (by omega : 0 < 2 + N), ξ_seq]
    change Fin.append tailInit ξ_next (Fin.castAdd N 0) = _
    rw [Fin.append_left]
    simp [tailInit, ξ_cur, e_last, show N - 2 ≠ N - 1 by omega]
  have hu1_eq' : u 1 = (α : ℂ) * (ξ_next ⟨N - 1, by omega⟩ - 1) := by
    simp only [u, dite_eq_left (by omega : 1 < 2 + N), ξ_seq]
    change Fin.append tailInit ξ_next (Fin.castAdd N 1) = _
    rw [Fin.append_left]
    have hidx : (⟨N - 2 + (1 : Fin 2).val, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    dsimp only [tailInit]
    rw [hidx]
    simp [ξ_cur, e_last]
  have hu0_norm : ‖u 0‖ ≤ α / 3 := by
    rw [hu0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
    nlinarith [hξ_next_le ⟨N - 2, by omega⟩]
  have hu1_norm : 2 * α / 3 ≤ ‖u 1‖ := by
    rw [hu1_eq', norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
    have h1 : 2 / 3 ≤ ‖ξ_next ⟨N - 1, by omega⟩ - 1‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (ξ_next ⟨N - 1, by omega⟩)
      rw [norm_one, norm_sub_rev] at htri
      linarith [hξ_next_le ⟨N - 1, by omega⟩]
    nlinarith
  have huN_eq : ξ_next ⟨N - 2, by omega⟩ = u N := by
    simp only [u, dite_eq_left (by omega : N < 2 + N), ξ_seq]
    have hnat : (⟨N, by omega⟩ : Fin (2 + N)) = Fin.natAdd 2 ⟨N - 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    change _ = Fin.append tailInit ξ_next ⟨N, by omega⟩
    rw [hnat, Fin.append_right]
  have huN_closed := hu_closed (N - 2) (by omega)
  rw [show N - 2 + 2 = N by omega, show N - 2 + 1 = N - 1 by omega, ← huN_eq] at huN_closed
  have hwN1_norm : ‖w (N - 1)‖ = 1 / Real.sin θ := by
    dsimp only [w]
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, show N - 1 + 1 = N by omega,
      show (N : ℝ) * θ = Real.pi / 2 by dsimp only [θ]; field_simp [hNpos.ne'],
      Real.sin_pi_div_two, abs_of_pos (div_pos zero_lt_one hsin_pos)]
  have hwN2_norm : ‖w (N - 2)‖ ≤ 1 / Real.sin θ := by
    dsimp only [w]
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hsin_pos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hsin_pos.le
  have htri : ‖w (N - 1) * u 1‖ - ‖w (N - 2) * u 0‖ ≤ ‖ξ_next ⟨N - 2, by omega⟩‖ := by
    have h1 := norm_sub_norm_le (w (N - 1) * u 1) (-(w (N - 2) * u 0))
    rw [norm_neg, sub_neg_eq_add, ← huN_closed] at h1
    exact h1
  have hlhs_ge : α / (3 * Real.sin θ) ≤ ‖ξ_next ⟨N - 2, by omega⟩‖ := by
    rw [show ‖w (N - 1) * u 1‖ = ‖w (N - 1)‖ * ‖u 1‖ from norm_mul _ _, hwN1_norm,
      show ‖w (N - 2) * u 0‖ = ‖w (N - 2)‖ * ‖u 0‖ from norm_mul _ _] at htri
    have h2 : ‖w (N - 2)‖ * ‖u 0‖ ≤ (1 / Real.sin θ) * (α / 3) :=
      mul_le_mul hwN2_norm hu0_norm (norm_nonneg _) (by positivity)
    have h1 : (1 / Real.sin θ) * (2 * α / 3) ≤ (1 / Real.sin θ) * ‖u 1‖ :=
      mul_le_mul_of_nonneg_left hu1_norm (by positivity)
    linarith [show α / (3 * Real.sin θ) =
      (1 / Real.sin θ) * (2 * α / 3) - (1 / Real.sin θ) * (α / 3) by ring]
  have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
  have hfinal : (N : ℝ) / (6 * Real.pi * c) ≤ ‖ξ_next ⟨N - 2, by omega⟩‖ := by
    have h1 : (N : ℝ) / (6 * Real.pi * c) = α / (3 * θ) := by
      dsimp only [α, θ]
      field_simp [hcpos.ne', Real.pi_pos.ne', hNpos.ne']
      ring
    have h2 : α / (3 * θ) ≤ α / (3 * Real.sin θ) :=
      div_le_div_of_nonneg_left hα_pos.le (by positivity) (by linarith)
    linarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hgt_one_third : 1 / 3 < (N : ℝ) / (6 * Real.pi * c) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [hc_lt_N, hpi4]
  linarith [hξ_next_le ⟨N - 2, by omega⟩]

end ErrataCounterexamples

end Papers.arxiv_2102_04646
