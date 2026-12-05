module

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.ComplexRoot
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist
public import Papers.arxiv_2102_04646.AdvectionDiffusion

/-!
# Convergence of $\alpha$-Circulant Preconditioned Iteration for Linear Multistep Methods

Formalization of Section 3 (plus block-Fourier conditioning from Section 1) of
`arXiv:2102.04646` (`2021-02-08` source): convergence of block $\alpha$-circulant preconditioned
parallel-in-time iteration for $r$-step linear multistep discretizations of linear evolutionary
systems $y' + A y = g$.

## Main declarations

- `Papers.arxiv_2102_04646.blockFourierMatrixInv_kronecker_l2CondNumber`,
  `Papers.arxiv_2102_04646.tendsto_l2CondNumber_blockFourierMatrixInv_nhdsGT_zero`: exact
  Euclidean condition number $\alpha^{1/N_t - 1}$ of $(V^{-1} \otimes I_m)$ and blow-up as
  $\alpha \to 0^+$.
- `Papers.arxiv_2102_04646.toLinearMultistep`, `Papers.arxiv_2102_04646.multistepCharPoly`,
  `Papers.arxiv_2102_04646.multistepAscCoeffs`,
  `Papers.arxiv_2102_04646.multistepCharPoly_eq_stabilityPoly`,
  `Papers.arxiv_2102_04646.multistepScalarK`, `Papers.arxiv_2102_04646.multistepScalarP`,
  `Papers.arxiv_2102_04646.isUnit_multistepScalarP_of_rootCondition`,
  `Papers.arxiv_2102_04646.isUnit_multistepPrecond_of_rootCondition`,
  `Papers.arxiv_2102_04646.multistep_headTail_iff`,
  `Papers.arxiv_2102_04646.multistep_scalar_headTail_bound`,
  `Papers.arxiv_2102_04646.multistep_precondIter_err_bound`,
  `Papers.arxiv_2102_04646.multistep_precondIter_err_bound_of_isMultistepAStable`,
  `Papers.arxiv_2102_04646.multistep_isMultistepAStable_witness`: repaired global
  error contraction $\|(I_M \otimes P^{-1})\,\mathrm{err}^{k+1}\|_\infty \le
  \frac{c\alpha}{1 - c\alpha}\|(I_M \otimes P^{-1})\,\mathrm{err}^k\|_\infty$ with $c \ge 1$
  independent of $M$, $n$, $k$, and $\alpha$.

## Source correspondence

- `manuscript.tex`:
  - Section 1 (``): conditioning blow-up of $(V^{-1} \otimes I_m)$ as
    $\alpha \to 0^+$.
  - Section 3 (``, ``–``):
    `toLinearMultistep`, `multistepCharPoly`, `multistep_headTail_iff`,
    `multistep_precondIter_err_bound`, `multistep_precondIter_err_bound_of_isMultistepAStable`.

## Formalization Notes

- Repaired hypotheses `(a₀ : ℂ) + Δt * lam * (b₀ : ℂ) ≠ 0` and `(I_M ⊗ P⁻¹)` norm are used in
  `multistep_precondIter_err_bound`; explicit counterexamples to the Section 3 source
  discrepancies are formalized in `MultistepErrata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2102_04646

open scoped Matrix Kronecker Matrix.Norms.Operator Topology
open Polynomial

/-! ### Block Fourier conditioning as $\alpha \to 0^+$ -/

section Conditioning

open scoped Matrix.Norms.L2Operator

/-- Exact Euclidean operator-norm condition number `α ^ (1 / N_t - 1)` of
`blockFourierMatrixInv N_t α ⊗ₖ I_m` for `1 ≤ N_t`, `1 ≤ m`, and `0 < α ≤ 1`. -/
theorem blockFourierMatrixInv_kronecker_l2CondNumber {N_t m : ℕ} [NeZero N_t] [NeZero m]
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (blockFourierMatrixInv N_t α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)).l2CondNumber =
      α ^ (1 / (N_t : ℝ) - 1) := by
  simpa only [blockFourierMatrixInv_def] using
    Matrix.l2CondNumber_posDFTMatrix_mul_twistedScaleDiag_kronecker_one (N := N_t)
      (J := Fin m) hα hα1

/-- Conditioning blow-up as `α → 0⁺`: for `2 ≤ N_t` and `1 ≤ m`, the `l2` condition number of
`blockFourierMatrixInv N_t α ⊗ₖ I_m` diverges to `+∞`. -/
theorem tendsto_l2CondNumber_blockFourierMatrixInv_nhdsGT_zero {N_t m : ℕ} (hNt : 2 ≤ N_t)
    [NeZero m] :
    Filter.Tendsto
      (fun α : ℝ ↦ (blockFourierMatrixInv N_t α ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)).l2CondNumber)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have : NeZero N_t := ⟨by omega⟩
  refine (Matrix.tendsto_rpow_inv_sub_one_nhdsGT_zero hNt).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with α hα
  exact (blockFourierMatrixInv_kronecker_l2CondNumber hα.1 hα.2).symm

end Conditioning

/-! ### Section 3: Linear multistep methods and repaired convergence theorem -/

section MultistepConvergence

/-- Canonical `LinearMultistep r` corresponding to
`∑ j=0^r a_j y_{n+r-j} = Δt ∑ j=0^r b_j (-A y_{n+r-j} + g_{n+r-j})`, namely
`alpha k = a (Fin.rev k)` and `beta k = b (Fin.rev k)`. -/
def toLinearMultistep (r : ℕ) (a b : Fin (r + 1) → ℝ) : LinearMultistep r where
  alpha := fun k ↦ a (Fin.rev k)
  beta := fun k ↦ b (Fin.rev k)

/-- Definitional unfolding of `toLinearMultistep`. -/
lemma toLinearMultistep_def (r : ℕ) (a b : Fin (r + 1) → ℝ) :
    toLinearMultistep r a b = ⟨fun k ↦ a (Fin.rev k), fun k ↦ b (Fin.rev k)⟩ := rfl

/-- Step-state coefficients of `toLinearMultistep`. -/
@[simp, grind =] lemma toLinearMultistep_alpha (r : ℕ) (a b : Fin (r + 1) → ℝ)
    (k : Fin (r + 1)) : (toLinearMultistep r a b).alpha k = a (Fin.rev k) := rfl

/-- Step-derivative coefficients of `toLinearMultistep`. -/
@[simp, grind =] lemma toLinearMultistep_beta (r : ℕ) (a b : Fin (r + 1) → ℝ)
    (k : Fin (r + 1)) : (toLinearMultistep r a b).beta k = b (Fin.rev k) := rfl

/-- Normalization `a 0 = 1` agrees with `(toLinearMultistep r a b).IsNormalized`. -/
lemma isNormalized_toLinearMultistep (r : ℕ) (a b : Fin (r + 1) → ℝ) :
    (toLinearMultistep r a b).IsNormalized ↔ a 0 = 1 := by
  rw [LinearMultistep.isNormalized_iff, toLinearMultistep_alpha, Fin.rev_last]

/-- Multistep characteristic polynomial `p(s; z) = ∑ j=0^r (a_j + z b_j) s^{r-j}`. -/
noncomputable def multistepCharPoly (r : ℕ) (a b : Fin (r + 1) → ℝ) (z : ℂ) : ℂ[X] :=
  ∑ j : Fin (r + 1), C ((a j : ℂ) + z * (b j : ℂ)) * X ^ (r - (j : ℕ))

/-- Definitional unfolding of `multistepCharPoly`. -/
lemma multistepCharPoly_def (r : ℕ) (a b : Fin (r + 1) → ℝ) (z : ℂ) :
    multistepCharPoly r a b z =
      ∑ j : Fin (r + 1), C ((a j : ℂ) + z * (b j : ℂ)) * X ^ (r - (j : ℕ)) := rfl

/-- Evaluation of `multistepCharPoly`. -/
@[simp, grind =] lemma eval_multistepCharPoly (r : ℕ) (a b : Fin (r + 1) → ℝ) (z s : ℂ) :
    (multistepCharPoly r a b z).eval s =
      ∑ j : Fin (r + 1), ((a j : ℂ) + z * (b j : ℂ)) * s ^ (r - (j : ℕ)) := by
  simp [multistepCharPoly, eval_finsetSum]

/-- Ascending complex coefficients `c_k = a_{r-k} + z b_{r-k}` of `multistepCharPoly`. -/
def multistepAscCoeffs (r : ℕ) (a b : Fin (r + 1) → ℝ) (z : ℂ) : Fin (r + 1) → ℂ :=
  fun k ↦ (a (Fin.rev k) : ℂ) + z * (b (Fin.rev k) : ℂ)

/-- Definitional unfolding of `multistepAscCoeffs`. -/
lemma multistepAscCoeffs_def (r : ℕ) (a b : Fin (r + 1) → ℝ) (z : ℂ) :
    multistepAscCoeffs r a b z = fun k ↦ (a (Fin.rev k) : ℂ) + z * (b (Fin.rev k) : ℂ) := rfl

/-- Entrywise evaluation of `multistepAscCoeffs`. -/
@[simp, grind =] lemma multistepAscCoeffs_apply (r : ℕ) (a b : Fin (r + 1) → ℝ) (z : ℂ)
    (k : Fin (r + 1)) :
    multistepAscCoeffs r a b z k = (a (Fin.rev k) : ℂ) + z * (b (Fin.rev k) : ℂ) := rfl

/-- Ascending polynomial form of `multistepCharPoly r a b z`. -/
lemma multistepAscCoeffs_poly_eq (r : ℕ) (a b : Fin (r + 1) → ℝ) (z : ℂ) :
    (∑ j : Fin (r + 1), C (multistepAscCoeffs r a b z j) * X ^ (j : ℕ)) =
      multistepCharPoly r a b z := by
  rw [multistepCharPoly_def]
  refine Fintype.sum_equiv Fin.revPerm
    (fun k ↦ C (multistepAscCoeffs r a b z k) * X ^ (k : ℕ))
    (fun j ↦ C ((a j : ℂ) + z * (b j : ℂ)) * X ^ (r - (j : ℕ))) fun k ↦ ?_
  have hrev : (k : ℕ) = r - (Fin.rev k : ℕ) := by have := Fin.val_rev k; omega
  simp only [Fin.revPerm_apply, multistepAscCoeffs_apply, hrev]

/-- Equivalence between `multistepCharPoly r a b z` and
`(toLinearMultistep r a b).stabilityPoly (-z)`. -/
theorem multistepCharPoly_eq_stabilityPoly (r : ℕ) (a b : Fin (r + 1) → ℝ) (z : ℂ) :
    multistepCharPoly r a b z = (toLinearMultistep r a b).stabilityPoly (-z) := by
  rw [LinearMultistep.stabilityPoly_def, LinearMultistep.rhoPoly_def, LinearMultistep.sigmaPoly_def]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Finset.mul_sum, ← Finset.sum_sub_distrib, C_neg, neg_mul, sub_neg_eq_add]
  rw [multistepCharPoly_def]
  symm
  refine Fintype.sum_equiv Fin.revPerm
    (fun k ↦ C ((((toLinearMultistep r a b).alpha k : ℝ) : ℂ)) * X ^ (k : ℕ) +
      C z * (C (((toLinearMultistep r a b).beta k : ℝ) : ℂ) * X ^ (k : ℕ)))
    (fun j ↦ C ((a j : ℂ) + z * (b j : ℂ)) * X ^ (r - (j : ℕ))) fun k ↦ ?_
  have hrev : (k : ℕ) = r - (Fin.rev k : ℕ) := by have := Fin.val_rev k; omega
  simp only [Fin.revPerm_apply, toLinearMultistep_alpha, toLinearMultistep_beta, hrev, map_add,
    map_mul]
  ring

/-- Scalar multistep all-at-once matrix `K(z) = B₁ + z B₂`. -/
def multistepScalarK (M r : ℕ) (a b : Fin (r + 1) → ℝ) (z : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (Matrix.lowerToeplitzPoly M r (coeffExtend a)).map Complex.ofReal +
    z • (Matrix.lowerToeplitzPoly M r (coeffExtend b)).map Complex.ofReal

/-- Definitional unfolding of `multistepScalarK`. -/
lemma multistepScalarK_def (M r : ℕ) (a b : Fin (r + 1) → ℝ) (z : ℂ) :
    multistepScalarK M r a b z =
      (Matrix.lowerToeplitzPoly M r (coeffExtend a)).map Complex.ofReal +
        z • (Matrix.lowerToeplitzPoly M r (coeffExtend b)).map Complex.ofReal := rfl

/-- Entrywise evaluation of `multistepScalarK`. -/
@[simp, grind =] lemma multistepScalarK_apply (M r : ℕ) (a b : Fin (r + 1) → ℝ) (z : ℂ)
    (i j : Fin M) :
    multistepScalarK M r a b z i j =
      if (j : ℕ) ≤ i ∧ (i : ℕ) - j ≤ r then
        (coeffExtend a ((i : ℕ) - j) : ℂ) + z * (coeffExtend b ((i : ℕ) - j) : ℂ)
      else 0 := by
  simp only [multistepScalarK_def, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.lowerToeplitzPoly_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Scalar multistep `α`-circulant preconditioner `P_α(z) = C₁(α) + z C₂(α)`. -/
def multistepScalarP (M r : ℕ) (a b : Fin (r + 1) → ℝ) (α z : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.twistedCirculantPoly M r (Complex.ofReal ∘ coeffExtend a) α +
    z • Matrix.twistedCirculantPoly M r (Complex.ofReal ∘ coeffExtend b) α

/-- Definitional unfolding of `multistepScalarP`. -/
lemma multistepScalarP_def (M r : ℕ) (a b : Fin (r + 1) → ℝ) (α z : ℂ) :
    multistepScalarP M r a b α z =
      Matrix.twistedCirculantPoly M r (Complex.ofReal ∘ coeffExtend a) α +
        z • Matrix.twistedCirculantPoly M r (Complex.ofReal ∘ coeffExtend b) α := rfl

/-- At `α = 0`, `multistepScalarP M r a b 0 z = multistepScalarK M r a b z`. -/
@[simp, grind =] lemma multistepScalarP_zero (M r : ℕ) (a b : Fin (r + 1) → ℝ) (z : ℂ) :
    multistepScalarP M r a b 0 z = multistepScalarK M r a b z := by
  rw [multistepScalarP_def, Matrix.twistedCirculantPoly_zero, Matrix.twistedCirculantPoly_zero,
    multistepScalarK_def]
  have hmap (c : Fin (r + 1) → ℝ) :
      Matrix.lowerToeplitzPoly M r (Complex.ofReal ∘ coeffExtend c) =
        (Matrix.lowerToeplitzPoly M r (coeffExtend c)).map Complex.ofReal := by
    ext i j
    simp only [Matrix.lowerToeplitzPoly_apply, Matrix.map_apply, Function.comp_apply]
    split_ifs <;> rfl
  rw [hmap a, hmap b]

/-- For real `α : ℝ`, `multistepScalarP` agrees with `(twistedCirculantPoly ...).map ofReal`. -/
lemma multistepScalarP_ofReal (M r : ℕ) (a b : Fin (r + 1) → ℝ) (α : ℝ) (z : ℂ) :
    multistepScalarP M r a b (α : ℂ) z =
      (Matrix.twistedCirculantPoly M r (coeffExtend a) α).map Complex.ofReal +
        z • (Matrix.twistedCirculantPoly M r (coeffExtend b) α).map Complex.ofReal := by
  have hmap (f : ℕ → ℝ) :
      Matrix.twistedCirculantPoly M r (Complex.ofReal ∘ f) (α : ℂ) =
        (Matrix.twistedCirculantPoly M r f α).map Complex.ofReal :=
    (Matrix.map_twistedCirculantPoly Complex.ofRealHom M r f α).symm
  rw [multistepScalarP_def, hmap, hmap]

private lemma multistepAllAtOnce_diagonal_mulVec {M r m : ℕ} (a b : Fin (r + 1) → ℝ) (Δt : ℝ)
    (eig : Fin m → ℂ) (v : Fin M × Fin m → ℂ) (n : Fin M) (j : Fin m) :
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

private lemma multistepPrecond_diagonal_mulVec {M r m : ℕ} (a b : Fin (r + 1) → ℝ) (α Δt : ℝ)
    (eig : Fin m → ℂ) (v : Fin M × Fin m → ℂ) (n : Fin M) (j : Fin m) :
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

/-- Scalar multistep preconditioner invertibility: for `0 ≤ α < 1`, nonzero leading scalar
`(a 0 : ℂ) + z * (b 0 : ℂ) ≠ 0`, and `SatisfiesDahlquistRootCondition (multistepCharPoly r a b z)`,
`multistepScalarP M r a b (α : ℂ) z` is invertible for every `M : ℕ`. -/
theorem isUnit_multistepScalarP_of_rootCondition (M r : ℕ) (a b : Fin (r + 1) → ℝ) {z : ℂ}
    (hlead : (a 0 : ℂ) + z * (b 0 : ℂ) ≠ 0)
    (hcond : LinearMultistep.SatisfiesDahlquistRootCondition (multistepCharPoly r a b z))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsUnit (multistepScalarP M r a b (α : ℂ) z) := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · refine ⟨1, Subsingleton.elim _ _⟩
  have : NeZero M := ⟨hMpos.ne'⟩
  rcases hα0.eq_or_lt with rfl | hαpos
  · rw [Complex.ofReal_zero, multistepScalarP_zero]
    have htri : (multistepScalarK M r a b z).IsLowerTriangular := by
      intro i j hij
      rw [multistepScalarK_apply]
      have hnot : ¬ ((j : ℕ) ≤ i ∧ (i : ℕ) - j ≤ r) := by
        have hlt : (i : ℕ) < j := hij
        omega
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hnot]
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, htri.det_ne_zero_iff]
    intro i
    simp [multistepScalarK_apply, coeffExtend_of_lt, hlead]
  have hdiagA := Matrix.twistedCirculantPoly_diagonalization (N := M) r (coeffExtend a) hαpos
  have hdiagB := Matrix.twistedCirculantPoly_diagonalization (N := M) r (coeffExtend b) hαpos
  let V := blockFourierMatrix M α
  let Vinv := blockFourierMatrixInv M α
  have hVinv : V * Vinv = 1 := by
    dsimp only [V, Vinv]
    rw [blockFourierMatrix_def, blockFourierMatrixInv_def, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.posDFTMatrix M)ᴴ, Matrix.posDFTMatrix_conjTranspose_mul_self,
      Matrix.one_mul, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_twistedScaleDiag hαpos))]
  have hinvV : Vinv * V = 1 := by
    dsimp only [V, Vinv]
    rw [blockFourierMatrixInv_def, blockFourierMatrix_def, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.twistedScaleDiag M α),
      Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_twistedScaleDiag hαpos)),
      Matrix.one_mul, Matrix.posDFTMatrix_mul_conjTranspose_self]
  have hVunit : IsUnit V := ⟨⟨V, Vinv, hVinv, hinvV⟩, rfl⟩
  have hVinv_eq : V⁻¹ = Vinv := Matrix.inv_eq_right_inv hVinv
  let eigM : Fin M → ℂ := fun k ↦
    Matrix.twistedEigenvalues M r (coeffExtend a) α k +
      z * Matrix.twistedEigenvalues M r (coeffExtend b) α k
  have hP_diag : multistepScalarP M r a b (α : ℂ) z = V * Matrix.diagonal eigM * V⁻¹ := by
    have hA' : (Matrix.twistedCirculantPoly M r (coeffExtend a) α).map Complex.ofReal =
        V * Matrix.diagonal (Matrix.twistedEigenvalues M r (coeffExtend a) α) * Vinv := by
      rw [hdiagA]; dsimp only [V, Vinv, blockFourierMatrix_def, blockFourierMatrixInv_def]
      simp only [Matrix.mul_assoc]
    have hB' : (Matrix.twistedCirculantPoly M r (coeffExtend b) α).map Complex.ofReal =
        V * Matrix.diagonal (Matrix.twistedEigenvalues M r (coeffExtend b) α) * Vinv := by
      rw [hdiagB]; dsimp only [V, Vinv, blockFourierMatrix_def, blockFourierMatrixInv_def]
      simp only [Matrix.mul_assoc]
    rw [multistepScalarP_ofReal, hA', hB', hVinv_eq, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.diagonal_smul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
    rfl
  rw [hP_diag, isUnit_conj_iff hVunit, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro k _
  let w : ℂ := Complex.ofReal (α ^ (1 / (M : ℝ))) *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))
  have hw_norm : ‖w‖ = α ^ (1 / (M : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hαpos.le _),
      show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (M : ℂ) =
        Complex.ofReal (2 * Real.pi * (k : ℝ) / (M : ℝ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_pos : 0 < ‖w‖ := by rw [hw_norm]; exact Real.rpow_pos_of_pos hαpos _
  have hw_lt : ‖w‖ < 1 := by
    rw [hw_norm]
    exact Real.rpow_lt_one hαpos.le hα1 (by positivity)
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  have hpow_w : ∀ j : ℕ,
      Complex.ofReal (α ^ ((j : ℝ) / (M : ℝ))) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ)) =
        w ^ j := fun j ↦ by
    dsimp only [w]
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (α ^ (1 / (M : ℝ))),
      ← Real.rpow_mul hαpos.le, ← Complex.exp_nat_mul]
    congr 2
    · congr 1; ring
    · ring
  have heig_eq : eigM k = w ^ r * (multistepCharPoly r a b z).eval (w⁻¹) := by
    simp only [eigM, Matrix.twistedEigenvalues_def]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum1 :
        ∑ x ∈ Finset.range (r + 1),
            ((coeffExtend a x : ℂ) * Complex.ofReal (α ^ ((x : ℝ) / (M : ℝ))) *
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / (M : ℂ)) +
              z * ((coeffExtend b x : ℂ) * Complex.ofReal (α ^ ((x : ℝ) / (M : ℝ))) *
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / (M : ℂ)))) =
          ∑ x ∈ Finset.range (r + 1),
            ((coeffExtend a x : ℂ) + z * (coeffExtend b x : ℂ)) * w ^ x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_assoc (coeffExtend a x : ℂ), mul_assoc (coeffExtend b x : ℂ), hpow_w x]
      ring
    rw [hsum1, ← Fin.sum_univ_eq_sum_range, eval_multistepCharPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeffExtend_of_lt _ j.isLt, coeffExtend_of_lt _ j.isLt, inv_pow]
    have hpow_mul : w ^ r * (w ^ (r - (j : ℕ)))⁻¹ = w ^ (j : ℕ) := by
      have h1 : w ^ r = w ^ (j : ℕ) * w ^ (r - (j : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]
      rw [h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hw_ne), mul_one]
    calc ((a j : ℂ) + z * (b j : ℂ)) * w ^ (j : ℕ)
        = ((a j : ℂ) + z * (b j : ℂ)) * (w ^ r * (w ^ (r - (j : ℕ)))⁻¹) := by rw [hpow_mul]
      _ = w ^ r * (((a j : ℂ) + z * (b j : ℂ)) * (w ^ (r - (j : ℕ)))⁻¹) := by ring
  rw [heig_eq]
  refine mul_ne_zero (pow_ne_zero r hw_ne) ?_
  intro h0
  have hnorm_inv := (hcond (w⁻¹) (by simpa [Polynomial.coe_aeval_eq_eval] using h0)).1
  rw [norm_inv] at hnorm_inv
  have h1le : 1 ≤ ‖w‖ := (inv_le_one₀ hw_pos).mp hnorm_inv
  linarith

/-- Space-time preconditioner invertibility for diagonalizable `A = P D_A P⁻¹` under nonzero
leading term and Dahlquist root condition on `σ(Δt A)` for `0 ≤ α < 1`. -/
theorem isUnit_multistepPrecond_of_rootCondition {M r m : ℕ} (a b : Fin (r + 1) → ℝ) (Δt : ℝ)
    {A P : Matrix (Fin m) (Fin m) ℂ} {eig : Fin m → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal eig * P⁻¹)
    (hlead : ∀ lam ∈ spectrum ℂ A, ((a 0 : ℂ) + (Δt : ℂ) * lam * (b 0 : ℂ)) ≠ 0)
    (hcond : ∀ lam ∈ spectrum ℂ A,
      LinearMultistep.SatisfiesDahlquistRootCondition (multistepCharPoly r a b ((Δt : ℂ) * lam)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsUnit (multistepPrecond M r a b α Δt A) := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let Q1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ := 1 ⊗ₖ P
  let Q1inv : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ := 1 ⊗ₖ P⁻¹
  have hQ1_lr : Q1 * Q1inv = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hPdet,
      Matrix.one_kronecker_one]
  have hQ1_rl : Q1inv * Q1 = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.nonsing_inv_mul _ hPdet,
      Matrix.one_kronecker_one]
  have hQ1 : IsUnit Q1 := ⟨⟨Q1, Q1inv, hQ1_lr, hQ1_rl⟩, rfl⟩
  have hQ1inv_eq : Q1⁻¹ = Q1inv := Matrix.inv_eq_right_inv hQ1_lr
  let Kc1 : Matrix (Fin m × Fin M) (Fin M × Fin m) ℂ := Matrix.kroneckerComm ℂ (Fin m) (Fin M)
  let Kc2 : Matrix (Fin M × Fin m) (Fin m × Fin M) ℂ := Matrix.kroneckerComm ℂ (Fin M) (Fin m)
  have hK12 : Kc1 * Kc2 = 1 := Matrix.kroneckerComm_mul_self_swap
  have hK21 : Kc2 * Kc1 = 1 := Matrix.kroneckerComm_mul_self_swap
  have hdec := conj_one_kronecker_multistepPrecond (M := M) a b α Δt hP eig
  have hblock : Kc1 * multistepPrecond M r a b α Δt (Matrix.diagonal eig) * Kc2 =
      Matrix.blockDiagLeft (fun j : Fin m ↦
        multistepScalarP M r a b (α : ℂ) ((Δt : ℂ) * eig j)) := by
    rw [multistepPrecond_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.kroneckerComm_mul_kronecker_mul, Matrix.kroneckerComm_mul_kronecker_mul,
      Matrix.one_kronecker_eq_blockDiagLeft, Matrix.diagonal_kronecker_eq_blockDiagLeft,
      ← Matrix.blockDiagLeft_smul, ← Matrix.blockDiagLeft_add]
    congr 1; funext j
    rw [multistepScalarP_ofReal, smul_smul]
  have hBunit : IsUnit (Matrix.blockDiagLeft (fun j : Fin m ↦
      multistepScalarP M r a b (α : ℂ) ((Δt : ℂ) * eig j))) :=
    (Matrix.isUnit_blockDiagLeft_iff _).mpr fun j ↦ by
      have hspec_j : eig j ∈ spectrum ℂ A :=
        (mem_spectrum_iff_of_diagonalized hP hA).mpr ⟨j, rfl⟩
      exact isUnit_multistepScalarP_of_rootCondition M r a b (hlead _ hspec_j) (hcond _ hspec_j)
        hα0 hα1
  have hDiagUnit : IsUnit (multistepPrecond M r a b α Δt (Matrix.diagonal eig)) := by
    rcases hBunit with ⟨u, hu⟩
    let uMat : Matrix (Fin m × Fin M) (Fin m × Fin M) ℂ := (u : _)
    let uInv : Matrix (Fin m × Fin M) (Fin m × Fin M) ℂ := ((u⁻¹ : _) : _)
    let invD : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ := Kc2 * uInv * Kc1
    have hD_eq : multistepPrecond M r a b α Δt (Matrix.diagonal eig) = Kc2 * uMat * Kc1 := by
      rw [show uMat = (u : _) from rfl, hu, ← hblock]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Kc2 Kc1, hK21, Matrix.one_mul, Matrix.mul_one]
    refine ⟨⟨multistepPrecond M r a b α Δt (Matrix.diagonal eig), invD, ?_, ?_⟩, rfl⟩
    · rw [hD_eq]
      calc (Kc2 * uMat * Kc1) * (Kc2 * uInv * Kc1)
          = Kc2 * (uMat * (Kc1 * Kc2) * uInv) * Kc1 := by simp only [Matrix.mul_assoc]
        _ = Kc2 * (uMat * uInv) * Kc1 := by rw [hK12, Matrix.mul_one]
        _ = 1 := by rw [show uMat * uInv = 1 from u.mul_inv, Matrix.mul_one, hK21]
    · rw [hD_eq]
      calc (Kc2 * uInv * Kc1) * (Kc2 * uMat * Kc1)
          = Kc2 * (uInv * (Kc1 * Kc2) * uMat) * Kc1 := by simp only [Matrix.mul_assoc]
        _ = Kc2 * (uInv * uMat) * Kc1 := by rw [hK12, Matrix.mul_one]
        _ = 1 := by rw [show uInv * uMat = 1 from u.inv_mul, Matrix.mul_one, hK21]
  have hEq : multistepPrecond M r a b α Δt A =
      Q1 * multistepPrecond M r a b α Δt (Matrix.diagonal eig) * Q1⁻¹ := by
    rw [hA, hQ1inv_eq, ← hdec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q1 Q1inv, hQ1_lr, Matrix.one_mul, Matrix.mul_one]
  rw [hEq]
  exact (isUnit_conj_iff hQ1).mpr hDiagUnit

/-- **Multistep head-tail coupled difference characterization** (`r < M`):
`P_α(z) ξ^{k+1} = (P_α(z) - K(z)) ξ^k` holds iff `Fin.append tailInit ξ^{k+1}` solves the
homogeneous `r`-step difference equation with initial block
`tailInit n = α * (ξ^{k+1}_{M - r + n} - ξ^k_{M - r + n})`. -/
theorem multistep_headTail_iff {M r : ℕ} (hrM : r < M)
    (a b : Fin (r + 1) → ℝ) (α z : ℂ) (ξ_next ξ_cur : Fin M → ℂ) :
    multistepScalarP M r a b α z *ᵥ ξ_next =
        (multistepScalarP M r a b α z - multistepScalarK M r a b z) *ᵥ ξ_cur ↔
      let tailInit : Fin r → ℂ := fun n ↦
        α * (ξ_next ⟨M - r + (n : ℕ), by have := n.isLt; omega⟩ -
          ξ_cur ⟨M - r + (n : ℕ), by have := n.isLt; omega⟩)
      let ξ_seq : Fin (r + M) → ℂ := Fin.append tailInit ξ_next
      ∀ n : Fin M,
        ∑ j : Fin (r + 1), ((a j : ℂ) + z * (b j : ℂ)) *
          ξ_seq ⟨r + (n : ℕ) - (j : ℕ), by have := n.isLt; omega⟩ = 0 := by
  let tailInit : Fin r → ℂ := fun n ↦
    α * (ξ_next ⟨M - r + (n : ℕ), by have := n.isLt; omega⟩ -
      ξ_cur ⟨M - r + (n : ℕ), by have := n.isLt; omega⟩)
  let ξ_seq : Fin (r + M) → ℂ := Fin.append tailInit ξ_next
  change _ ↔ ∀ n : Fin M, ∑ j : Fin (r + 1), ((a j : ℂ) + z * (b j : ℂ)) *
    ξ_seq ⟨r + (n : ℕ) - (j : ℕ), by have := n.isLt; omega⟩ = 0
  have hDiff_entry (n m : Fin M) :
      (multistepScalarP M r a b α z - multistepScalarK M r a b z) n m =
        if (n : ℕ) < (m : ℕ) ∧ (n : ℕ) + M - (m : ℕ) ≤ r then
          ((coeffExtend a ((n : ℕ) + M - (m : ℕ)) : ℂ) +
            z * (coeffExtend b ((n : ℕ) + M - (m : ℕ)) : ℂ)) * α
        else 0 := by
    rw [Matrix.sub_apply, multistepScalarP_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.twistedCirculantPoly_apply_of_lt hrM, Matrix.twistedCirculantPoly_apply_of_lt hrM,
      multistepScalarK_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      Matrix.map_apply, Matrix.lowerToeplitzPoly_apply, Matrix.lowerToeplitzPoly_apply]
    simp only [Function.comp_apply]
    by_cases h1 : (m : ℕ) ≤ (n : ℕ) ∧ (n : ℕ) - (m : ℕ) ≤ r
    · have h1' : ¬ ((n : ℕ) < (m : ℕ) ∧ (n : ℕ) + M - (m : ℕ) ≤ r) := by omega
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1, ite_eq_left h1, ite_eq_right h1']
      ring
    · by_cases h2 : (n : ℕ) < (m : ℕ) ∧ (n : ℕ) + M - (m : ℕ) ≤ r
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, ite_eq_right h1,
          ite_eq_left h2, ite_eq_left h2, ite_eq_left h2]
        simp only [Complex.ofReal_zero, mul_zero]
        ring
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, ite_eq_right h1,
          ite_eq_right h2, ite_eq_right h2, ite_eq_right h2]
        simp
  have hEq_rewrite :
      (multistepScalarP M r a b α z *ᵥ ξ_next =
          (multistepScalarP M r a b α z - multistepScalarK M r a b z) *ᵥ ξ_cur) ↔
        ∀ n : Fin M,
          (multistepScalarK M r a b z *ᵥ ξ_next) n +
            ((multistepScalarP M r a b α z - multistepScalarK M r a b z) *ᵥ (ξ_next - ξ_cur)) n =
          0 := by
    rw [funext_iff]
    refine forall_congr' fun n ↦ ?_
    have hsplit :
        (multistepScalarK M r a b z *ᵥ ξ_next) n +
            ((multistepScalarP M r a b α z - multistepScalarK M r a b z) *ᵥ (ξ_next - ξ_cur)) n =
          (multistepScalarP M r a b α z *ᵥ ξ_next) n -
            ((multistepScalarP M r a b α z - multistepScalarK M r a b z) *ᵥ ξ_cur) n := by
      rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.sub_mulVec, Matrix.sub_mulVec, Pi.sub_apply,
        Pi.sub_apply]
      ring
    rw [hsplit, sub_eq_zero]
  let c : ℕ → ℂ := fun j ↦ (coeffExtend a j : ℂ) + z * (coeffExtend b j : ℂ)
  let nextAt : ℕ → ℂ := fun m ↦ if hm : m < M then ξ_next ⟨m, hm⟩ else 0
  let curAt : ℕ → ℂ := fun m ↦ if hm : m < M then ξ_cur ⟨m, hm⟩ else 0
  let seqAt : ℕ → ℂ := fun k ↦ if hk : k < r + M then ξ_seq ⟨k, hk⟩ else 0
  have hsum_fin (N : ℕ) (g : Fin N → ℂ) :
      ∑ m : Fin N, g m = ∑ m ∈ Finset.range N, if hm : m < N then g ⟨m, hm⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ if hm : m < N then g ⟨m, hm⟩ else 0)]
    symm
    exact Finset.sum_congr rfl fun m _ ↦ dite_eq_left m.isLt
  have hseq_next (m : ℕ) (hm : m < M) : seqAt (r + m) = nextAt m := by
    have hlt : r + m < r + M := by omega
    simp only [seqAt, dite_eq_left hlt, nextAt, dite_eq_left hm, ξ_seq]
    change Fin.append tailInit ξ_next (Fin.natAdd r ⟨m, hm⟩) = _
    exact Fin.append_right tailInit ξ_next ⟨m, hm⟩
  have hseq_tail (k : ℕ) (hk : k < r) :
      seqAt k = α * (nextAt (M - r + k) - curAt (M - r + k)) := by
    have hlt : k < r + M := by omega
    have hmr : M - r + k < M := by omega
    simp only [seqAt, dite_eq_left hlt, nextAt, curAt, dite_eq_left hmr, ξ_seq]
    change Fin.append tailInit ξ_next (Fin.castAdd M ⟨k, hk⟩) = _
    exact Fin.append_left tailInit ξ_next ⟨k, hk⟩
  have hTerm (n : Fin M) :
      (multistepScalarK M r a b z *ᵥ ξ_next) n +
          ((multistepScalarP M r a b α z - multistepScalarK M r a b z) *ᵥ (ξ_next - ξ_cur)) n =
        ∑ j : Fin (r + 1), ((a j : ℂ) + z * (b j : ℂ)) *
          ξ_seq ⟨r + (n : ℕ) - (j : ℕ), by have := n.isLt; omega⟩ := by
    have hK : (multistepScalarK M r a b z *ᵥ ξ_next) n =
        ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ j ≤ (n : ℕ)),
          c j * seqAt (r + (n : ℕ) - j) := by
      rw [Matrix.mulVec, dotProduct]
      have hK0 :
          ∑ m : Fin M, multistepScalarK M r a b z n m * ξ_next m =
            ∑ m ∈ (Finset.range M).filter (fun m ↦ m ≤ (n : ℕ) ∧ (n : ℕ) - m ≤ r),
              c ((n : ℕ) - m) * nextAt m := by
        rw [hsum_fin M, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [dite_eq_left hm, multistepScalarK_apply]
        by_cases hcond : m ≤ (n : ℕ) ∧ (n : ℕ) - m ≤ r
        · rw [ite_eq_left hcond, ite_eq_left hcond]
          dsimp only [nextAt]
          rw [dite_eq_left hm]
        · rw [ite_eq_right hcond, ite_eq_right hcond, zero_mul]
      rw [hK0]
      refine Finset.sum_bij (fun m _ ↦ (n : ℕ) - m) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.mem_filter] at hm₁ hm₂
        omega
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        refine ⟨(n : ℕ) - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := n.isLt; omega),
          by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        rw [show r + (n : ℕ) - ((n : ℕ) - m) = r + m by omega, hseq_next m hm.1]
    have hP : ((multistepScalarP M r a b α z - multistepScalarK M r a b z) *ᵥ (ξ_next - ξ_cur)) n =
        ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ (n : ℕ) < j),
          c j * seqAt (r + (n : ℕ) - j) := by
      rw [Matrix.mulVec, dotProduct]
      have hP0 :
          ∑ m : Fin M,
              (multistepScalarP M r a b α z - multistepScalarK M r a b z) n m *
                (ξ_next - ξ_cur) m =
            ∑ m ∈ (Finset.range M).filter (fun m ↦ (n : ℕ) < m ∧ (n : ℕ) + M - m ≤ r),
              c ((n : ℕ) + M - m) * (α * (nextAt m - curAt m)) := by
        rw [hsum_fin M, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [dite_eq_left hm, hDiff_entry, Pi.sub_apply]
        by_cases hcond : (n : ℕ) < m ∧ (n : ℕ) + M - m ≤ r
        · rw [ite_eq_left hcond, ite_eq_left hcond]
          simp only [nextAt, curAt, c, dite_eq_left hm]
          ring
        · rw [ite_eq_right hcond, ite_eq_right hcond, zero_mul]
      rw [hP0]
      refine Finset.sum_bij (fun m _ ↦ (n : ℕ) + M - m) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
        omega
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        refine ⟨(n : ℕ) + M - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        have hlt_r : r + (n : ℕ) - ((n : ℕ) + M - m) < r := by omega
        rw [hseq_tail _ hlt_r, show M - r + (r + (n : ℕ) - ((n : ℕ) + M - m)) = m by omega]
    rw [hK, hP]
    have hsplit_sum := Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1))
      (fun j ↦ j ≤ (n : ℕ)) (fun j ↦ c j * seqAt (r + (n : ℕ) - j))
    have hnot_le : (Finset.range (r + 1)).filter (fun j ↦ ¬ j ≤ (n : ℕ)) =
        (Finset.range (r + 1)).filter (fun j ↦ (n : ℕ) < j) := by
      ext j; simp
    rw [← hnot_le, hsplit_sum, hsum_fin (r + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hlt_sum : r + (n : ℕ) - j < r + M := by have := n.isLt; omega
    simp only [c, coeffExtend_of_lt _ hj, seqAt, dite_eq_left hlt_sum, dite_eq_left hj]
  rw [hEq_rewrite]
  exact forall_congr' fun n ↦ by rw [hTerm n]

/-- **Scalar multistep head-tail contraction bound**: given `1 ≤ r`, nonzero leading scalar
`(a 0 : ℂ) + z * (b 0 : ℂ) ≠ 0`, and `SatisfiesDahlquistRootCondition (multistepCharPoly r a b z)`,
there exists `c₀ ≥ 1` (depending only on `(r, a, b, z)`, independent of `M`, `α`, `ξ_cur`) such
that for every `M > r`, `0 ≤ α` with `c₀ * α < 1`, and `ξ_next, ξ_cur : Fin M → ℂ` solving
`P_α(z) ξ_next = (P_α(z) - K(z)) ξ_cur`, `‖ξ_next‖ ≤ (c₀ * α / (1 - c₀ * α)) * ‖ξ_cur‖`. -/
theorem multistep_scalar_headTail_bound {r : ℕ} (hr : 1 ≤ r) (a b : Fin (r + 1) → ℝ) {z : ℂ}
    (hlead : (a 0 : ℂ) + z * (b 0 : ℂ) ≠ 0)
    (hcond : LinearMultistep.SatisfiesDahlquistRootCondition (multistepCharPoly r a b z)) :
    ∃ c₀ ≥ (1 : ℝ), ∀ {M : ℕ}, r < M → ∀ {α : ℝ}, 0 ≤ α → c₀ * α < 1 →
      ∀ {ξ_next ξ_cur : Fin M → ℂ},
        multistepScalarP M r a b (α : ℂ) z *ᵥ ξ_next =
            (multistepScalarP M r a b (α : ℂ) z - multistepScalarK M r a b z) *ᵥ ξ_cur →
          ‖ξ_next‖ ≤ (c₀ * α / (1 - c₀ * α)) * ‖ξ_cur‖ := by
  let c : Fin (r + 1) → ℂ := multistepAscCoeffs r a b z
  have hlead' : c (Fin.last r) ≠ 0 := by
    simpa [c, multistepAscCoeffs_apply] using hlead
  have hcond' : LinearMultistep.SatisfiesDahlquistRootCondition
      (∑ j : Fin (r + 1), C (c j) * X ^ (j : ℕ)) := by
    rw [show (∑ j : Fin (r + 1), C (c j) * X ^ (j : ℕ)) =
      multistepCharPoly r a b z from multistepAscCoeffs_poly_eq r a b z]
    exact hcond
  obtain ⟨c₀, hc₀1, hc₀⟩ :=
    LinearMultistep.exists_complex_recurrence_bound_of_leading_ne_zero hr c hlead' hcond'
  refine ⟨c₀, hc₀1, fun {M} hrM {α} hα0 hca {ξ_next ξ_cur} heq ↦ ?_⟩
  have hht := (multistep_headTail_iff hrM a b (α : ℂ) z ξ_next ξ_cur).mp heq
  dsimp only at hht
  let tailInit : Fin r → ℂ := fun n ↦
    (α : ℂ) * (ξ_next ⟨M - r + (n : ℕ), by have := n.isLt; omega⟩ -
      ξ_cur ⟨M - r + (n : ℕ), by have := n.isLt; omega⟩)
  let ξ_seq : Fin (r + M) → ℂ := Fin.append tailInit ξ_next
  let u : ℕ → ℂ := fun k ↦ if hk : k < r + M then ξ_seq ⟨k, hk⟩ else 0
  have hrec : ∀ m < M, ∑ j : Fin (r + 1), c j * u (m + (j : ℕ)) = 0 := fun m hm ↦ by
    have hmn := hht ⟨m, hm⟩
    rw [← hmn]
    refine Fintype.sum_equiv Fin.revPerm
      (fun j ↦ c j * u (m + (j : ℕ)))
      (fun j ↦ ((a j : ℂ) + z * (b j : ℂ)) *
        ξ_seq ⟨r + m - (j : ℕ), by omega⟩) fun j ↦ ?_
    have hrev : r + m - (Fin.rev j : ℕ) = m + (j : ℕ) := by
      have := Fin.val_rev j; omega
    have hlt : m + (j : ℕ) < r + M := by have := j.isLt; omega
    simp only [Fin.revPerm_apply, c, multistepAscCoeffs_apply, u, dite_eq_left hlt]
    congr 2
    exact Fin.ext hrev.symm
  have hinit_le : ‖fun n : Fin r ↦ u (n : ℕ)‖ ≤ α * (‖ξ_next‖ + ‖ξ_cur‖) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hα0 (add_nonneg (norm_nonneg _)
      (norm_nonneg _)))).mpr fun n ↦ ?_
    have hn_lt : (n : ℕ) < r + M := by have := n.isLt; omega
    have hu_n : u (n : ℕ) = tailInit n := by
      simp only [u, dite_eq_left hn_lt, ξ_seq]
      change Fin.append tailInit ξ_next (Fin.castAdd M n) = _
      exact Fin.append_left tailInit ξ_next n
    rw [hu_n]
    dsimp only [tailInit]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (norm_le_pi_norm ξ_next _) (norm_le_pi_norm ξ_cur _))) hα0
  have hnext_le : ‖ξ_next‖ ≤ c₀ * (α * (‖ξ_next‖ + ‖ξ_cur‖)) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hα0
      (add_nonneg (norm_nonneg _) (norm_nonneg _))))).mpr fun n ↦ ?_
    have hrn_lt : r + (n : ℕ) < r + M := by have := n.isLt; omega
    have hu_rn : u (r + (n : ℕ)) = ξ_next n := by
      simp only [u, dite_eq_left hrn_lt, ξ_seq]
      change Fin.append tailInit ξ_next (Fin.natAdd r n) = _
      exact Fin.append_right tailInit ξ_next n
    rw [← hu_rn]
    exact (hc₀ M u hrec (r + (n : ℕ)) (by omega)).trans
      (mul_le_mul_of_nonneg_left hinit_le (by positivity))
  have h1mca : 0 < 1 - c₀ * α := sub_pos.mpr hca
  have hstep : (1 - c₀ * α) * ‖ξ_next‖ ≤ (c₀ * α) * ‖ξ_cur‖ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1mca]
  linarith

/-- **Repaired global convergence theorem for preconditioned linear multistep iteration**:
given `1 ≤ r`, diagonalizable `A = P D_A P⁻¹`, nonzero leading coefficient
`a 0 + Δt λ b 0 ≠ 0` and Dahlquist root condition on `multistepCharPoly r a b (Δt λ)` for all
`λ ∈ σ(A)`, there exists `c ≥ 1` (independent of `M`, `n`, `k`, and `α`) such that for every
`M > r` and `0 ≤ α < 1 / c`:
1. `P_α` is invertible;
2. `‖(I_M ⊗ P⁻¹) err^{k+1}‖_∞ ≤ (c α / (1 - c α)) * ‖(I_M ⊗ P⁻¹) err^k‖_∞` for all `k ≥ 0`;
3. `‖err^k‖_∞ ≤ ‖(I_M ⊗ P)‖ * (c α / (1 - c α)) ^ k * ‖(I_M ⊗ P⁻¹) err^0‖_∞`;
4. if `α < 1 / (2 * c)`, the preconditioned iteration converges linearly to `uExact`. -/
theorem multistep_precondIter_err_bound {r m : ℕ} (hr : 1 ≤ r) (a b : Fin (r + 1) → ℝ) (Δt : ℝ)
    {A P : Matrix (Fin m) (Fin m) ℂ} {eig : Fin m → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal eig * P⁻¹)
    (hlead : ∀ lam ∈ spectrum ℂ A, ((a 0 : ℂ) + (Δt : ℂ) * lam * (b 0 : ℂ)) ≠ 0)
    (hcond : ∀ lam ∈ spectrum ℂ A,
      LinearMultistep.SatisfiesDahlquistRootCondition (multistepCharPoly r a b ((Δt : ℂ) * lam))) :
    ∃ c ≥ (1 : ℝ), ∀ {M : ℕ}, r < M → ∀ {α : ℝ}, 0 ≤ α → α < 1 / c →
      ∀ {b_rhs uExact : Fin M × Fin m → ℂ} (u₀ : Fin M × Fin m → ℂ),
        multistepAllAtOnce M r a b Δt A *ᵥ uExact = b_rhs →
        IsUnit (multistepPrecond M r a b α Δt A) ∧
          (∀ k : ℕ, ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P⁻¹) *ᵥ
              (precondIter (multistepAllAtOnce M r a b Δt A) (multistepPrecond M r a b α Δt A)
                b_rhs u₀ (k + 1) - uExact)‖ ≤
            (c * α / (1 - c * α)) * ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P⁻¹) *ᵥ
              (precondIter (multistepAllAtOnce M r a b Δt A) (multistepPrecond M r a b α Δt A)
                b_rhs u₀ k - uExact)‖) ∧
          (∀ k : ℕ, ‖precondIter (multistepAllAtOnce M r a b Δt A)
              (multistepPrecond M r a b α Δt A) b_rhs u₀ k - uExact‖ ≤
            ‖(1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P‖ * (c * α / (1 - c * α)) ^ k *
              ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P⁻¹) *ᵥ (u₀ - uExact)‖) ∧
          (α < 1 / (2 * c) → Filter.Tendsto (fun k : ℕ ↦ ‖precondIter
              (multistepAllAtOnce M r a b Δt A) (multistepPrecond M r a b α Δt A)
              b_rhs u₀ k - uExact‖) Filter.atTop (nhds 0)) := by
  have hmode : ∀ j : Fin m, ∃ c₀ ≥ (1 : ℝ), ∀ {M : ℕ}, r < M → ∀ {α : ℝ}, 0 ≤ α → c₀ * α < 1 →
      ∀ {ξ_next ξ_cur : Fin M → ℂ},
        multistepScalarP M r a b (α : ℂ) ((Δt : ℂ) * eig j) *ᵥ ξ_next =
            (multistepScalarP M r a b (α : ℂ) ((Δt : ℂ) * eig j) -
              multistepScalarK M r a b ((Δt : ℂ) * eig j)) *ᵥ ξ_cur →
          ‖ξ_next‖ ≤ (c₀ * α / (1 - c₀ * α)) * ‖ξ_cur‖ := fun j ↦ by
    have hspec_j : eig j ∈ spectrum ℂ A := (mem_spectrum_iff_of_diagonalized hP hA).mpr ⟨j, rfl⟩
    exact multistep_scalar_headTail_bound hr a b (hlead _ hspec_j) (hcond _ hspec_j)
  choose cj hcj1 hcj using hmode
  let c : ℝ := max 1 (∑ j : Fin m, cj j)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcj_le : ∀ j : Fin m, cj j ≤ c := fun j ↦
    (Finset.single_le_sum (fun i _ ↦ (zero_le_one.trans (hcj1 i)))
      (Finset.mem_univ j)).trans (le_max_right _ _)
  refine ⟨c, hc1, fun {M} hrM {α} hα0 hαc {b_rhs uExact} u₀ hb ↦ ?_⟩
  have hcpos : 0 < c := zero_lt_one.trans_le hc1
  have hca : c * α < 1 := by
    rw [mul_comm]; exact (lt_div_iff₀ hcpos).mp hαc
  have hα1 : α < 1 := by nlinarith
  have hPα_unit : IsUnit (multistepPrecond M r a b α Δt A) :=
    isUnit_multistepPrecond_of_rootCondition a b Δt hP hA hlead hcond hα0 hα1
  let K := multistepAllAtOnce M r a b Δt A
  let P_α := multistepPrecond M r a b α Δt A
  let Q := (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P⁻¹
  let Qinv := (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hQ_lr : Q * Qinv = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.nonsing_inv_mul _ hPdet,
      Matrix.one_kronecker_one]
  have hQ_rl : Qinv * Q = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hPdet,
      Matrix.one_kronecker_one]
  have hQ_unit : IsUnit Q := ⟨⟨Q, Qinv, hQ_lr, hQ_rl⟩, rfl⟩
  have hQinv_eq : Q⁻¹ = Qinv := Matrix.inv_eq_right_inv hQ_lr
  have hPα_det : IsUnit P_α.det := (Matrix.isUnit_iff_isUnit_det P_α).mp hPα_unit
  let err : ℕ → Fin M × Fin m → ℂ := fun k ↦ precondIter K P_α b_rhs u₀ k - uExact
  have hζ_eq : ∀ k : ℕ,
      multistepPrecond M r a b α Δt (Matrix.diagonal eig) *ᵥ (Q *ᵥ err (k + 1)) =
        (multistepPrecond M r a b α Δt (Matrix.diagonal eig) -
          multistepAllAtOnce M r a b Δt (Matrix.diagonal eig)) *ᵥ (Q *ᵥ err k) := fun k ↦ by
    have herr_step : P_α *ᵥ err (k + 1) = (P_α - K) *ᵥ err k := by
      have hsub := precondIter_sub_eq_one_sub_inv_mul K P_α hb u₀ k
      change err (k + 1) = (1 - P_α⁻¹ * K) *ᵥ err k at hsub
      have hmul := congr_arg (P_α *ᵥ ·) hsub
      rwa [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hPα_det, Matrix.one_mul] at hmul
    have hq := congr_arg (Q *ᵥ ·) herr_step
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hq
    have hLHS_dec : Q * P_α = multistepPrecond M r a b α Δt (Matrix.diagonal eig) * Q := by
      have h1 := conj_one_kronecker_multistepPrecond (M := M) a b α Δt hP eig
      rw [← hA] at h1
      change Q * P_α * Qinv = _ at h1
      rw [← h1]
      simp only [Matrix.mul_assoc, hQ_rl, Matrix.mul_one]
    have hRHS_dec : Q * (P_α - K) =
        (multistepPrecond M r a b α Δt (Matrix.diagonal eig) -
          multistepAllAtOnce M r a b Δt (Matrix.diagonal eig)) * Q := by
      rw [Matrix.mul_sub, hLHS_dec, Matrix.sub_mul]
      congr 1
      have h1 := conj_one_kronecker_multistepAllAtOnce (M := M) a b Δt hP eig
      rw [← hA] at h1
      change Q * K * Qinv = _ at h1
      rw [← h1]
      simp only [Matrix.mul_assoc, hQ_rl, Matrix.mul_one]
    rwa [hLHS_dec, hRHS_dec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hq
  have hscalar_eq : ∀ (k : ℕ) (j : Fin m),
      multistepScalarP M r a b (α : ℂ) ((Δt : ℂ) * eig j) *ᵥ
          (fun n ↦ (Q *ᵥ err (k + 1)) (n, j)) =
        (multistepScalarP M r a b (α : ℂ) ((Δt : ℂ) * eig j) -
          multistepScalarK M r a b ((Δt : ℂ) * eig j)) *ᵥ
          (fun n ↦ (Q *ᵥ err k) (n, j)) := fun k j ↦ by
    ext n
    have hn := congr_fun (hζ_eq k) (n, j)
    rw [multistepPrecond_diagonal_mulVec, Matrix.sub_mulVec, Pi.sub_apply,
      multistepPrecond_diagonal_mulVec, multistepAllAtOnce_diagonal_mulVec,
      ← Pi.sub_apply, ← Matrix.sub_mulVec] at hn
    exact hn
  have hρ0 : 0 ≤ c * α / (1 - c * α) := div_nonneg (mul_nonneg hcpos.le hα0) (sub_pos.mpr hca).le
  have hnorm_step : ∀ k : ℕ, ‖Q *ᵥ err (k + 1)‖ ≤ (c * α / (1 - c * α)) * ‖Q *ᵥ err k‖ := by
    intro k
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hρ0 (norm_nonneg _))).mpr fun ⟨n, j⟩ ↦ ?_
    have hcaj : cj j * α < 1 := (mul_le_mul_of_nonneg_right (hcj_le j) hα0).trans_lt hca
    have hj_bound := hcj j hrM hα0 hcaj (hscalar_eq k j)
    have hmono_fac : cj j * α / (1 - cj j * α) ≤ c * α / (1 - c * α) := by
      have h1mcj : 0 < 1 - cj j * α := sub_pos.mpr hcaj
      have h1mc : 0 < 1 - c * α := sub_pos.mpr hca
      rw [div_le_div_iff₀ h1mcj h1mc]
      nlinarith [mul_le_mul_of_nonneg_right (hcj_le j) hα0]
    calc ‖(Q *ᵥ err (k + 1)) (n, j)‖
        ≤ ‖fun n' : Fin M ↦ (Q *ᵥ err (k + 1)) (n', j)‖ :=
          norm_le_pi_norm (fun n' : Fin M ↦ (Q *ᵥ err (k + 1)) (n', j)) n
      _ ≤ (cj j * α / (1 - cj j * α)) * ‖fun n' : Fin M ↦ (Q *ᵥ err k) (n', j)‖ := hj_bound
      _ ≤ (c * α / (1 - c * α)) * ‖Q *ᵥ err k‖ := mul_le_mul hmono_fac
          ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun n' ↦ norm_le_pi_norm (Q *ᵥ err k)
            (n', j))
          (norm_nonneg _) hρ0
  have hdecay := precondIter_err_norm_le_pow_of_contraction Q hQ_unit u₀ hρ0 hnorm_step
  refine ⟨hPα_unit, hnorm_step, ?_, fun hαhalf ↦ ?_⟩
  · intro k
    simpa [hQinv_eq, err] using hdecay.2.1 k
  · have hca2 : c * α < 1 / 2 := by
      have h2c : (0 : ℝ) < 2 * c := by positivity
      calc c * α < c * (1 / (2 * c)) := mul_lt_mul_of_pos_left hαhalf hcpos
        _ = 1 / 2 := by field_simp [hcpos.ne']
    have hρ1 : c * α / (1 - c * α) < 1 := (div_lt_one (sub_pos.mpr hca)).mpr (by linarith)
    exact hdecay.2.2 hρ1

/-- **Unconditional preconditioned multistep convergence for $A$-stable multistep schemes**:
if `toLinearMultistep r a b` is multistep $A$-stable, `0 < Δt`, and every eigenvalue `λ ∈ σ(A)` has
`0 < λ.re`, then the uniform contraction and linear convergence hold automatically. -/
theorem multistep_precondIter_err_bound_of_isMultistepAStable {r m : ℕ} (hr : 1 ≤ r)
    {a b : Fin (r + 1) → ℝ} (hAstable : (toLinearMultistep r a b).IsMultistepAStable) {Δt : ℝ}
    (hΔt : 0 < Δt) {A P : Matrix (Fin m) (Fin m) ℂ} {eig : Fin m → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal eig * P⁻¹) (hspec : ∀ lam ∈ spectrum ℂ A, 0 < lam.re) :
    ∃ c ≥ (1 : ℝ), ∀ {M : ℕ}, r < M → ∀ {α : ℝ}, 0 ≤ α → α < 1 / c →
      ∀ {b_rhs uExact : Fin M × Fin m → ℂ} (u₀ : Fin M × Fin m → ℂ),
        multistepAllAtOnce M r a b Δt A *ᵥ uExact = b_rhs →
        IsUnit (multistepPrecond M r a b α Δt A) ∧
          (∀ k : ℕ, ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P⁻¹) *ᵥ
              (precondIter (multistepAllAtOnce M r a b Δt A) (multistepPrecond M r a b α Δt A)
                b_rhs u₀ (k + 1) - uExact)‖ ≤
            (c * α / (1 - c * α)) * ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P⁻¹) *ᵥ
              (precondIter (multistepAllAtOnce M r a b Δt A) (multistepPrecond M r a b α Δt A)
                b_rhs u₀ k - uExact)‖) ∧
          (∀ k : ℕ, ‖precondIter (multistepAllAtOnce M r a b Δt A)
              (multistepPrecond M r a b α Δt A) b_rhs u₀ k - uExact‖ ≤
            ‖(1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P‖ * (c * α / (1 - c * α)) ^ k *
              ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ P⁻¹) *ᵥ (u₀ - uExact)‖) ∧
          (α < 1 / (2 * c) → Filter.Tendsto (fun k : ℕ ↦ ‖precondIter
              (multistepAllAtOnce M r a b Δt A) (multistepPrecond M r a b α Δt A)
              b_rhs u₀ k - uExact‖) Filter.atTop (nhds 0)) := by
  have hre : ∀ lam ∈ spectrum ℂ A, (-((Δt : ℂ) * lam)).re < 0 := fun lam hlam ↦ by
    have hlam_re := hspec lam hlam
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact neg_lt_zero.mpr (mul_pos hΔt hlam_re)
  have hlead : ∀ lam ∈ spectrum ℂ A, ((a 0 : ℂ) + (Δt : ℂ) * lam * (b 0 : ℂ)) ≠ 0 :=
    fun lam hlam ↦ by
      have h1 := (hAstable _ (hre lam hlam)).1
      simp only [toLinearMultistep_alpha, toLinearMultistep_beta, Fin.rev_last, neg_mul,
        sub_neg_eq_add] at h1
      exact h1
  have hcond : ∀ lam ∈ spectrum ℂ A,
      LinearMultistep.SatisfiesDahlquistRootCondition
        (multistepCharPoly r a b ((Δt : ℂ) * lam)) := fun lam hlam ζ hζ ↦ by
    have hev : ((toLinearMultistep r a b).stabilityPoly (-((Δt : ℂ) * lam))).eval ζ = 0 := by
      rw [← multistepCharPoly_eq_stabilityPoly]
      simpa [Polynomial.coe_aeval_eq_eval] using hζ
    have hlt := (hAstable _ (hre lam hlam)).2 ζ hev
    exact ⟨hlt.le, fun h1 ↦ absurd h1 hlt.ne⟩
  exact multistep_precondIter_err_bound hr a b Δt hP hA hlead hcond

/-- Non-degenerate intended-domain witness verifying all joint hypotheses of
`multistep_precondIter_err_bound_of_isMultistepAStable` on the $A$-stable 1-step BDF1 scheme and a
non-normal diagonalizable $2 \times 2$ matrix with strictly positive real spectrum. -/
theorem multistep_isMultistepAStable_witness :
    let a : Fin 2 → ℝ := ![1, -1]
    let b : Fin 2 → ℝ := ![1, 0]
    let eig : Fin 2 → ℂ := ![1, 2]
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let A := P * Matrix.diagonal eig * P⁻¹
    (toLinearMultistep 1 a b).IsMultistepAStable ∧ (0 : ℝ) < 1 ∧ IsUnit P ∧
      A = P * Matrix.diagonal eig * P⁻¹ ∧ ∀ lam ∈ spectrum ℂ A, 0 < lam.re := by
  dsimp only
  have hPdet : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    simp [Matrix.det_fin_two]
  have hP : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.isUnit_iff_isUnit_det, hPdet]
    exact isUnit_one
  refine ⟨?_, one_pos, hP, rfl, ?_⟩
  · intro q hq
    have hre_gt : (1 : ℝ) < (1 - q).re := by simp; linarith
    have h1q_ne : (1 : ℂ) - q ≠ 0 := by
      intro h0
      have : (1 - q).re = 0 := by simp [h0]
      linarith
    refine ⟨by simpa [toLinearMultistep_alpha, toLinearMultistep_beta] using h1q_ne, ?_⟩
    intro ζ hζ
    have hpoly : ((toLinearMultistep 1 ![1, -1] ![1, 0]).stabilityPoly q).eval ζ =
        (1 - q) * ζ - 1 := by
      rw [← neg_neg q, ← multistepCharPoly_eq_stabilityPoly, eval_multistepCharPoly,
        Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_zero, pow_one, Matrix.cons_val_zero,
        Complex.ofReal_one, Fin.val_one, Nat.sub_self, pow_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_neg, Complex.ofReal_zero, mul_zero, add_zero]
      ring
    rw [hpoly, sub_eq_zero] at hζ
    have hnorm : ‖(1 : ℂ) - q‖ * ‖ζ‖ = 1 := by
      simpa [norm_mul] using congrArg norm hζ
    have h1_lt_norm : (1 : ℝ) < ‖(1 : ℂ) - q‖ := lt_of_lt_of_le hre_gt (Complex.re_le_norm _)
    nlinarith [norm_nonneg ζ]
  · intro lam hlam
    obtain ⟨j, rfl⟩ := (mem_spectrum_iff_of_diagonalized hP rfl).mp hlam
    fin_cases j <;> simp

end MultistepConvergence

end Papers.arxiv_2102_04646
