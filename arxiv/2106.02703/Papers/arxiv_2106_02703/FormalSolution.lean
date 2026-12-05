module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen E. Allahverdyan, David Petrosyan,
   "Dissipative search of an unstructured database", arXiv:2106.02703,
   https://arxiv.org/abs/2106.02703, DOI: https://doi.org/10.1103/PhysRevA.105.032447. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2106_02703.SpectrumAndMasterEq

import CslibFrontier.Foundations.Analysis.ODE.LinearFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Solution of the Master Equation and Flat-Spectrum Case (`H₁ = 0`)

Formalizes Appendix B (biorthogonal left/right eigenresolution of the reversible Markov generator
`A = ∑_j α_j |R_j⟩⟨L_j|`, semigroup expansion `e^{t A} = ∑_j e^{α_j t} |R_j⟩⟨L_j|`, column
stochasticity of `e^{t A}`, uniqueness of the ODE trajectory, `L²(π⁻¹)` exponential contraction,
and convergence to the Gibbs equilibrium state) and the trivial flat-spectrum benchmark `H₁ = 0`
in Section 2 (exact ODE, closed-form solution, exact second eigenvalue, and `Θ(N)` scaling) of
A. E. Allahverdyan and D. Petrosyan, *Dissipative search of an unstructured database*,
arXiv:2106.02703.

## Main results

* `leftEigenvector_dotProduct_rightEigenvector`, `masterMatrix_mulVec_rightEigenvector`,
  `leftEigenvector_vecMul_masterMatrix`: biorthogonality `⟨L_i | R_j⟩ = δ_{ij}` and eigenvalue
  equations (App. B, Eqs. 624–625).
* `masterMatrix_eq_sum_outer`, `exp_smul_masterMatrix_eq_sum_outer`: spectral decomposition of `A`
  and `e^{t A}` (App. B, Eqs. 624 & 629).
* `exp_smul_masterMatrix_mem_colStochastic`, `masterMatrix_ode_solution`,
  `l2_chiSq_contraction`, `abs_sub_gibbsProb_le_exp_secondEigenvalue`,
  `tendsto_exp_smul_masterMatrix_mulVec`: semigroup stochasticity, ODE uniqueness, `L²(π⁻¹)`
  contraction at rate `|α₂|`, and exponential convergence `p(t) → p^{(eq)}`.
* `flat_ground_ode`, `flat_ground_solution`, `flat_secondEigenvalue_eq`,
  `flat_relaxationTime_linear_scaling`: exact solution and `Θ(N)` scaling for `H₁ = 0`.
-/

public section

namespace Papers.arxiv_2106_02703

open scoped BigOperators Matrix InnerProductSpace
open Matrix Filter Topology

section FormalSolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Right eigenvector `|R_j⟩ = D u_j` of the detailed-balance master matrix `A` (App. B). -/
noncomputable def rightEigenvector {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) (j : ι) : ι → ℝ :=
  symmScale ε β *ᵥ ⇑((symmetrizedMatrix_isHermitian hdb).eigenvectorBasis j)

/-- Left eigenvector `⟨L_j| = D⁻¹ u_j` of the detailed-balance master matrix `A` (App. B). -/
noncomputable def leftEigenvector {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) (j : ι) : ι → ℝ :=
  symmScaleInv ε β *ᵥ ⇑((symmetrizedMatrix_isHermitian hdb).eigenvectorBasis j)

/-- Biorthogonality `⟨L_i | R_j⟩ = δ_{ij}` of left and right eigenvectors (App. B, Eq. 624). -/
theorem leftEigenvector_dotProduct_rightEigenvector {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) (i j : ι) :
    leftEigenvector hdb i ⬝ᵥ rightEigenvector hdb j = if i = j then 1 else 0 := by
  have hÃ := symmetrizedMatrix_isHermitian hdb
  unfold leftEigenvector rightEigenvector
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, symmScale_transpose,
    Matrix.mulVec_mulVec, symmScale_mul_symmScaleInv, Matrix.one_mulVec]
  have hinner : (⇑(hÃ.eigenvectorBasis i)) ⬝ᵥ (⇑(hÃ.eigenvectorBasis j)) =
      ⟪hÃ.eigenvectorBasis i, hÃ.eigenvectorBasis j⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  rw [hinner]
  split_ifs with h
  · subst h; rw [real_inner_self_eq_norm_sq, hÃ.eigenvectorBasis.orthonormal.1 i, one_pow]
  · exact hÃ.eigenvectorBasis.orthonormal.2 h

/-- Right eigenvalue equation `A |R_j⟩ = α_j |R_j⟩` (App. B, Eq. 625). -/
theorem masterMatrix_mulVec_rightEigenvector {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) (j : ι) :
    masterMatrix v *ᵥ rightEigenvector hdb j =
      (symmetrizedMatrix_isHermitian hdb).eigenvalues j • rightEigenvector hdb j := by
  have hÃ := symmetrizedMatrix_isHermitian hdb
  unfold rightEigenvector
  have hA : masterMatrix v = symmScale ε β * symmetrizedMatrix v ε β * symmScaleInv ε β := by
    rw [symmetrizedMatrix_eq_conj, Matrix.mul_assoc, Matrix.mul_assoc,
      symmScale_mul_symmScaleInv, Matrix.mul_one, ← Matrix.mul_assoc,
      symmScale_mul_symmScaleInv, Matrix.one_mul]
  rw [hA, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    symmScaleInv_mul_symmScale, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    hÃ.mulVec_eigenvectorBasis j, Matrix.mulVec_smul]

/-- Left eigenvalue equation `⟨L_j| A = α_j ⟨L_j|` (App. B, Eq. 625). -/
theorem leftEigenvector_vecMul_masterMatrix {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) (j : ι) :
    leftEigenvector hdb j ᵥ* masterMatrix v =
      (symmetrizedMatrix_isHermitian hdb).eigenvalues j • leftEigenvector hdb j := by
  have hÃ := symmetrizedMatrix_isHermitian hdb
  unfold leftEigenvector
  have hA : masterMatrix v = symmScale ε β * symmetrizedMatrix v ε β * symmScaleInv ε β := by
    rw [symmetrizedMatrix_eq_conj, Matrix.mul_assoc, Matrix.mul_assoc,
      symmScale_mul_symmScaleInv, Matrix.mul_one, ← Matrix.mul_assoc,
      symmScale_mul_symmScaleInv, Matrix.one_mul]
  have hsymAt : (symmetrizedMatrix v ε β)ᵀ = symmetrizedMatrix v ε β :=
    (symmetrizedMatrix_isSymm hdb).eq
  rw [← Matrix.mulVec_transpose, hA, Matrix.transpose_mul, Matrix.transpose_mul,
    symmScale_transpose, symmScaleInv_transpose, hsymAt, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_assoc, symmScale_mul_symmScaleInv, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, hÃ.mulVec_eigenvectorBasis j, Matrix.mulVec_smul]

/-- Spectral eigenresolution `A = ∑ j, α_j |R_j⟩⟨L_j|` (App. B, Eq. 624). -/
theorem masterMatrix_eq_sum_outer {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) :
    masterMatrix v = ∑ j : ι,
      (symmetrizedMatrix_isHermitian hdb).eigenvalues j •
        Matrix.vecMulVec (rightEigenvector hdb j) (leftEigenvector hdb j) := by
  have hÃ := symmetrizedMatrix_isHermitian hdb
  have hA : masterMatrix v = symmScale ε β * symmetrizedMatrix v ε β * symmScaleInv ε β := by
    rw [symmetrizedMatrix_eq_conj, Matrix.mul_assoc, Matrix.mul_assoc,
      symmScale_mul_symmScaleInv, Matrix.mul_one, ← Matrix.mul_assoc,
      symmScale_mul_symmScaleInv, Matrix.one_mul]
  have hspec := hÃ.spectral_theorem
  ext k l
  conv_lhs => rw [hA, hspec]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    rightEigenvector, leftEigenvector, symmScale_apply, symmScaleInv_apply,
    symmScale_mulVec, symmScaleInv_mulVec, Matrix.star_apply, star_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_real_eq_id,
    Function.comp_apply, id_eq]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ite_mul, zero_mul, Finset.sum_ite_eq']
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Spectral decomposition of the matrix exponential `e^{t A} = ∑ j, e^{α_j t} |R_j⟩⟨L_j|`
(App. B, Eq. 629). -/
theorem exp_smul_masterMatrix_eq_sum_outer {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) (t : ℝ) :
    NormedSpace.exp (t • masterMatrix v) = ∑ j : ι,
      Real.exp ((symmetrizedMatrix_isHermitian hdb).eigenvalues j * t) •
        Matrix.vecMulVec (rightEigenvector hdb j) (leftEigenvector hdb j) := by
  have hÃ := symmetrizedMatrix_isHermitian hdb
  have hA : masterMatrix v = symmScale ε β * symmetrizedMatrix v ε β * symmScaleInv ε β := by
    rw [symmetrizedMatrix_eq_conj, Matrix.mul_assoc, Matrix.mul_assoc,
      symmScale_mul_symmScaleInv, Matrix.mul_one, ← Matrix.mul_assoc,
      symmScale_mul_symmScaleInv, Matrix.one_mul]
  have hDinv : (symmScale ε β)⁻¹ = symmScaleInv ε β :=
    Matrix.inv_eq_left_inv (symmScaleInv_mul_symmScale ε β)
  have htA : t • masterMatrix v =
      symmScale ε β * (t • symmetrizedMatrix v ε β) * (symmScale ε β)⁻¹ := by
    rw [hDinv, hA, Matrix.mul_smul, Matrix.smul_mul]
  have hU_unit : IsUnit (hÃ.eigenvectorUnitary : Matrix ι ι ℝ) :=
    ⟨⟨hÃ.eigenvectorUnitary.1, star hÃ.eigenvectorUnitary.1,
      Unitary.coe_mul_star_self hÃ.eigenvectorUnitary,
      Unitary.coe_star_mul_self hÃ.eigenvectorUnitary⟩, rfl⟩
  have hUinv : (hÃ.eigenvectorUnitary : Matrix ι ι ℝ)⁻¹ =
      star (hÃ.eigenvectorUnitary : Matrix ι ι ℝ) :=
    Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self hÃ.eigenvectorUnitary)
  have hspec : t • symmetrizedMatrix v ε β =
      (hÃ.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal (fun j ↦ t * hÃ.eigenvalues j) *
        (hÃ.eigenvectorUnitary : Matrix ι ι ℝ)⁻¹ := by
    rw [hUinv]
    conv_lhs => rw [hÃ.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j; simp [Matrix.diagonal_apply]
  ext k l
  conv_lhs => rw [htA, Matrix.exp_conj _ _ (isUnit_symmScale ε β), hspec,
    Matrix.exp_conj _ _ hU_unit, Matrix.exp_diagonal]
  rw [hDinv, hUinv]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, rightEigenvector, leftEigenvector,
    symmScale_apply, symmScaleInv_apply, symmScale_mulVec, symmScaleInv_mulVec,
    Matrix.star_apply, star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply,
    Pi.coe_exp, Real.exp_eq_exp_ℝ]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ite_mul, zero_mul, Finset.sum_ite_eq']
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (hÃ.eigenvalues j) t]
  ring

/-- The Markov evolution operator `e^{t A}` is column-stochastic for every `t ≥ 0`. -/
theorem exp_smul_masterMatrix_mem_colStochastic
    {v : ι → ι → ℝ} (hv : ∀ k l, k ≠ l → 0 ≤ v k l) {t : ℝ} (ht : 0 ≤ t) :
    NormedSpace.exp (t • masterMatrix v) ∈ Matrix.colStochastic ℝ ι := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨?_, ?_⟩
  · have hmet := masterMatrix_isMetzler hv
    have hnn := (Matrix.isMetzler_iff_forall_exp_nonneg (masterMatrix v)).mp hmet t ht
    intro k l
    exact hnn.apply k l
  · intro l
    let f : ℝ → ℝ := fun s ↦ ∑ k : ι, NormedSpace.exp (s • masterMatrix v) k l
    have hderiv : ∀ s : ℝ, HasDerivAt f 0 s := by
      intro s
      have hterm : ∀ k ∈ (Finset.univ : Finset ι),
          HasDerivAt (fun u ↦ NormedSpace.exp (u • masterMatrix v) k l)
            ((NormedSpace.exp (s • masterMatrix v) * masterMatrix v) k l) s := fun k _ ↦
        Matrix.hasDerivAt_exp_smul_const_apply (masterMatrix v) s k l
      have hsum := HasDerivAt.fun_sum hterm
      have hcomm : NormedSpace.exp (s • masterMatrix v) * masterMatrix v =
          masterMatrix v * NormedSpace.exp (s • masterMatrix v) :=
        ((Commute.refl (masterMatrix v)).smul_right s).exp_right.symm
      have hzero : ∑ k : ι, (NormedSpace.exp (s • masterMatrix v) * masterMatrix v) k l = 0 := by
        rw [hcomm]
        calc ∑ k : ι, (masterMatrix v * NormedSpace.exp (s • masterMatrix v)) k l
            = ∑ j : ι, (∑ k : ι, masterMatrix v k j) *
                NormedSpace.exp (s • masterMatrix v) j l := by
                simp only [Matrix.mul_apply, Finset.sum_mul]
                rw [Finset.sum_comm]
          _ = 0 := by simp [sum_col_masterMatrix]
      simpa [f, hzero] using hsum
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
    simpa [f, zero_smul, NormedSpace.exp_zero, Matrix.one_apply] using hconst

/-- Formal solution of the master equation (App. B): `p(t) = e^{t A} p(0)` solves `p' = A p`,
and any solution on `[0, ∞)` equals `e^{t A} p(0)`. -/
theorem masterMatrix_ode_solution (v : ι → ι → ℝ) (p₀ : ι → ℝ) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ NormedSpace.exp (s • masterMatrix v) *ᵥ p₀)
        (masterMatrix v *ᵥ (NormedSpace.exp (t • masterMatrix v) *ᵥ p₀)) t) ∧
      (∀ p : ℝ → ι → ℝ,
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt p (masterMatrix v *ᵥ p t) (Set.Ici 0) t) →
        ∀ t : ℝ, 0 ≤ t → p t = NormedSpace.exp (t • masterMatrix v) *ᵥ p 0) := by
  refine ⟨fun t ↦ ?_, fun p hp t ht ↦ Matrix.eq_exp_smul_mulVec_of_hasDerivWithinAt hp ht⟩
  have hcoord : ∀ k : ι, HasDerivAt (fun s ↦ (NormedSpace.exp (s • masterMatrix v) *ᵥ p₀) k)
      ((masterMatrix v *ᵥ (NormedSpace.exp (t • masterMatrix v) *ᵥ p₀)) k) t := by
    intro k
    have hterm : ∀ l ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun s ↦ NormedSpace.exp (s • masterMatrix v) k l * p₀ l)
          ((NormedSpace.exp (t • masterMatrix v) * masterMatrix v) k l * p₀ l) t := fun l _ ↦
      (Matrix.hasDerivAt_exp_smul_const_apply (masterMatrix v) t k l).mul_const (p₀ l)
    have hsum := HasDerivAt.fun_sum hterm
    have hcomm : NormedSpace.exp (t • masterMatrix v) * masterMatrix v =
        masterMatrix v * NormedSpace.exp (t • masterMatrix v) :=
      ((Commute.refl (masterMatrix v)).smul_right t).exp_right.symm
    have hval : ∑ l : ι, (NormedSpace.exp (t • masterMatrix v) * masterMatrix v) k l * p₀ l =
        (masterMatrix v *ᵥ (NormedSpace.exp (t • masterMatrix v) *ᵥ p₀)) k := by
      rw [hcomm]
      exact (congrFun (Matrix.mulVec_mulVec p₀ (masterMatrix v)
        (NormedSpace.exp (t • masterMatrix v))) k).symm
    simpa [Matrix.mulVec, dotProduct, hval] using hsum
  have hfd := hasFDerivAt_pi.mpr fun k ↦ (hcoord k).hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hfd using 1
  ext s
  simp

/-- `L²(π⁻¹)` (chi-squared) exponential contraction for the master equation semigroup (App. B):
for any initial distribution `p₀` with `∑ k, p₀ k = 1` and `t ≥ 0`,
`∑ k, (p_k(t) - π_k)² / π_k ≤ e^{2 α₂ t} ∑ k, (p_k(0) - π_k)² / π_k`. -/
theorem l2_chiSq_contraction
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 < v k l) (hdb : SatisfiesDetailedBalance v ε β)
    (hN : 2 ≤ Fintype.card ι) {p₀ : ι → ℝ} (hp₀ : ∑ k : ι, p₀ k = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k : ι, ((NormedSpace.exp (t • masterMatrix v) *ᵥ p₀) k - gibbsProb ε β k) ^ 2 /
        gibbsProb ε β k ≤
      Real.exp (2 * secondEigenvalue hdb hN * t) *
        ∑ k : ι, (p₀ k - gibbsProb ε β k) ^ 2 / gibbsProb ε β k := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hÃ := symmetrizedMatrix_isHermitian hdb
  have hZpos : 0 < gibbsPartition ε β := gibbsPartition_pos ε β
  let q₀ : ι → ℝ := fun k ↦ p₀ k - gibbsProb ε β k
  let x₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ q₀ k / Real.sqrt (gibbsProb ε β k)
  let xt : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun k ↦
      ((NormedSpace.exp (t • masterMatrix v) *ᵥ p₀) k - gibbsProb ε β k) /
        Real.sqrt (gibbsProb ε β k)
  have hexp_pi : NormedSpace.exp (t • masterMatrix v) *ᵥ gibbsProb ε β = gibbsProb ε β := by
    have hconst : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun _ : ℝ ↦ gibbsProb ε β)
          (masterMatrix v *ᵥ gibbsProb ε β) (Set.Ici 0) s := by
      intro s _
      rw [masterMatrix_mulVec_gibbsProb hdb]
      exact hasDerivWithinAt_const s (Set.Ici 0) (gibbsProb ε β)
    exact (Matrix.eq_exp_smul_mulVec_of_hasDerivWithinAt hconst ht).symm
  have hxt_eq : (⇑xt : ι → ℝ) = NormedSpace.exp (t • symmetrizedMatrix v ε β) *ᵥ ⇑x₀ := by
    have hDinv : (symmScale ε β)⁻¹ = symmScaleInv ε β :=
      Matrix.inv_eq_left_inv (symmScaleInv_mul_symmScale ε β)
    have htAt : t • symmetrizedMatrix v ε β =
        (symmScale ε β)⁻¹ * (t • masterMatrix v) * symmScale ε β := by
      rw [hDinv, symmetrizedMatrix_eq_conj, Matrix.mul_smul, Matrix.smul_mul]
    rw [htAt, Matrix.exp_conj' _ _ (isUnit_symmScale ε β), hDinv]
    have hsk_all : ∀ k : ι, Real.sqrt (gibbsProb ε β k) =
        (Real.sqrt (gibbsPartition ε β))⁻¹ * Real.exp (-(β / 2 * ε k)) := fun k ↦ by
      rw [gibbsProb_eq_inv_mul_exp, Real.sqrt_mul (inv_nonneg.mpr hZpos.le), Real.sqrt_inv,
        show -(β * ε k) = -(β / 2 * ε k) + -(β / 2 * ε k) by ring,
        Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    have hx0_scale : (⇑x₀ : ι → ℝ) =
        Real.sqrt (gibbsPartition ε β) • (symmScaleInv ε β *ᵥ q₀) := by
      ext k
      rw [Pi.smul_apply, smul_eq_mul, symmScaleInv_mulVec]
      change q₀ k / Real.sqrt (gibbsProb ε β k) = _
      rw [hsk_all k]
      have hne : Real.sqrt (gibbsPartition ε β) ≠ 0 := (Real.sqrt_pos.mpr hZpos).ne'
      field_simp [hne, (Real.exp_pos _).ne']
      rw [mul_assoc, ← Real.exp_add]
      have : -(β * ε k / 2) + β * ε k / 2 = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    rw [hx0_scale, Matrix.mulVec_smul]
    change (⇑xt : ι → ℝ) = Real.sqrt (gibbsPartition ε β) •
      ((symmScaleInv ε β * NormedSpace.exp (t • masterMatrix v) * symmScale ε β) *ᵥ
        (symmScaleInv ε β *ᵥ q₀))
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, symmScale_mul_symmScaleInv,
      Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hq_ev : NormedSpace.exp (t • masterMatrix v) *ᵥ q₀ =
        fun k ↦ (NormedSpace.exp (t • masterMatrix v) *ᵥ p₀) k - gibbsProb ε β k := by
      have hq : q₀ = p₀ - gibbsProb ε β := rfl
      rw [hq, Matrix.mulVec_sub, hexp_pi]; rfl
    rw [hq_ev]
    ext k
    rw [Pi.smul_apply, smul_eq_mul, symmScaleInv_mulVec]
    change ((NormedSpace.exp (t • masterMatrix v) *ᵥ p₀) k - gibbsProb ε β k) /
      Real.sqrt (gibbsProb ε β k) = _
    rw [hsk_all k]
    have hne : Real.sqrt (gibbsPartition ε β) ≠ 0 := (Real.sqrt_pos.mpr hZpos).ne'
    field_simp [hne, (Real.exp_pos _).ne']
    rw [mul_assoc, ← Real.exp_add]
    have : -(β * ε k / 2) + β * ε k / 2 = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have hnorm_x0 : ∑ k : ι, (p₀ k - gibbsProb ε β k) ^ 2 / gibbsProb ε β k =
      ∑ i : ι, ((hÃ.eigenvectorBasis).repr x₀ i) ^ 2 := by
    have h1 : ‖x₀‖ ^ 2 = ∑ k : ι, (p₀ k - gibbsProb ε β k) ^ 2 / gibbsProb ε β k := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (gibbsProb_nonneg ε β k)]
    have h2 : ‖(hÃ.eigenvectorBasis).repr x₀‖ ^ 2 = ‖x₀‖ ^ 2 := by
      rw [(hÃ.eigenvectorBasis).repr.norm_map x₀]
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa [Real.norm_eq_abs, sq_abs, h1] using h2.symm
  have hrepr_xt : ∀ i : ι, (hÃ.eigenvectorBasis).repr xt i =
      Real.exp (hÃ.eigenvalues i * t) * (hÃ.eigenvectorBasis).repr x₀ i := by
    intro i
    have hU_unit : IsUnit (hÃ.eigenvectorUnitary : Matrix ι ι ℝ) :=
      ⟨⟨hÃ.eigenvectorUnitary.1, star hÃ.eigenvectorUnitary.1,
        Unitary.coe_mul_star_self hÃ.eigenvectorUnitary,
        Unitary.coe_star_mul_self hÃ.eigenvectorUnitary⟩, rfl⟩
    have hUinv : (hÃ.eigenvectorUnitary : Matrix ι ι ℝ)⁻¹ =
        star (hÃ.eigenvectorUnitary : Matrix ι ι ℝ) :=
      Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self hÃ.eigenvectorUnitary)
    have hexp_ev : NormedSpace.exp (t • symmetrizedMatrix v ε β) *ᵥ ⇑(hÃ.eigenvectorBasis i) =
        Real.exp (hÃ.eigenvalues i * t) • ⇑(hÃ.eigenvectorBasis i) := by
      have hspec : t • symmetrizedMatrix v ε β =
          (hÃ.eigenvectorUnitary : Matrix ι ι ℝ) *
            Matrix.diagonal (fun j ↦ t * hÃ.eigenvalues j) *
            (hÃ.eigenvectorUnitary : Matrix ι ι ℝ)⁻¹ := by
        rw [hUinv]
        conv_lhs => rw [hÃ.spectral_theorem]
        simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext a b; simp [Matrix.diagonal_apply]
      rw [hspec, Matrix.exp_conj _ _ hU_unit, Matrix.exp_diagonal, hUinv,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hÃ.star_eigenvectorUnitary_mulVec i]
      have hdiag : Matrix.diagonal (NormedSpace.exp fun j ↦ t * hÃ.eigenvalues j) *ᵥ
            Pi.single i (1 : ℝ) =
          Real.exp (hÃ.eigenvalues i * t) • Pi.single i (1 : ℝ) := by
        ext k
        rw [Matrix.mulVec_diagonal]
        by_cases hk : k = i
        · subst hk; simp [Pi.coe_exp, Real.exp_eq_exp_ℝ, mul_comm]
        · simp [Pi.single_eq_of_ne hk]
      rw [hdiag, Matrix.mulVec_smul, hÃ.eigenvectorUnitary_mulVec i]
    have hsym_exp : (NormedSpace.exp (t • symmetrizedMatrix v ε β))ᵀ =
        NormedSpace.exp (t • symmetrizedMatrix v ε β) := by
      rw [← Matrix.exp_transpose, Matrix.transpose_smul, (symmetrizedMatrix_isSymm hdb).eq]
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [hxt_eq, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym_exp]
    rw [dotProduct_comm, hexp_ev, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hnorm_xt : ∑ k : ι, ((NormedSpace.exp (t • masterMatrix v) *ᵥ p₀) k - gibbsProb ε β k) ^ 2 /
        gibbsProb ε β k =
      ∑ i : ι, Real.exp (2 * hÃ.eigenvalues i * t) * ((hÃ.eigenvectorBasis).repr x₀ i) ^ 2 := by
    have h1 : ‖xt‖ ^ 2 = ∑ k : ι,
        ((NormedSpace.exp (t • masterMatrix v) *ᵥ p₀) k - gibbsProb ε β k) ^ 2 /
          gibbsProb ε β k := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (gibbsProb_nonneg ε β k)]
    have h2 : ‖(hÃ.eigenvectorBasis).repr xt‖ ^ 2 = ‖xt‖ ^ 2 := by
      rw [(hÃ.eigenvectorBasis).repr.norm_map xt]
    rw [EuclideanSpace.norm_sq_eq] at h2
    rw [← h1, ← h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, hrepr_xt i, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  rw [hnorm_xt, hnorm_x0, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi0 : hÃ.eigenvalues i = 0
  · have hker : symmetrizedMatrix v ε β *ᵥ (hÃ.eigenvectorBasis i) = 0 := by
      rw [hÃ.mulVec_eigenvectorBasis i, hi0, zero_smul]
    obtain ⟨c, hc⟩ := (symmetrizedMatrix_mulVec_eq_zero_iff hv hdb _).mp hker
    have hrepr0 : (hÃ.eigenvectorBasis).repr x₀ i = 0 := by
      rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, hc, dotProduct_smul, smul_eq_mul]
      have hdot : (⇑x₀ : ι → ℝ) ⬝ᵥ (fun k ↦ Real.sqrt (gibbsProb ε β k)) = 0 := by
        simp only [dotProduct, x₀, q₀]
        have hterm : ∀ k : ι, (p₀ k - gibbsProb ε β k) / Real.sqrt (gibbsProb ε β k) *
            Real.sqrt (gibbsProb ε β k) = p₀ k - gibbsProb ε β k := fun k ↦
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr (gibbsProb_pos ε β k)).ne'
        simp_rw [hterm, Finset.sum_sub_distrib, hp₀, sum_gibbsProb, sub_self]
      rw [hdot, mul_zero]
    rw [hrepr0]; simp
  · have hmem : hÃ.eigenvalues i ∈
        Multiset.map (RCLike.ofReal (K := ℝ) ∘ hÃ.eigenvalues₀) Finset.univ.val := by
      rw [← hÃ.roots_charpoly_eq_eigenvalues₀, hÃ.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
    have hj' : hÃ.eigenvalues₀ j = hÃ.eigenvalues i := hj
    have hjpos : 0 < j.val := by
      by_contra h0
      have hjz : j = ⟨0, Fintype.card_pos⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hjz, (symmetrizedMatrix_eigenvalues₀_zero (fun k l h ↦ (hv k l h).le) hdb).2] at hj'
      exact hi0 hj'.symm
    have hle : hÃ.eigenvalues i ≤ secondEigenvalue hdb hN := by
      rw [← hj', secondEigenvalue_eq]
      exact hÃ.eigenvalues₀_antitone (show (⟨1, by omega⟩ : Fin (Fintype.card ι)) ≤ j by
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hjpos))
    have hexp_le : Real.exp (2 * hÃ.eigenvalues i * t) ≤
        Real.exp (2 * secondEigenvalue hdb hN * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)

/-- Pointwise exponential relaxation bound for any state `k` and normalized initial state `p₀`:
`|p_k(t) - π_k| ≤ √(π_k) e^{α₂ t} √(χ²(p₀, π))`. -/
theorem abs_sub_gibbsProb_le_exp_secondEigenvalue
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 < v k l) (hdb : SatisfiesDetailedBalance v ε β)
    (hN : 2 ≤ Fintype.card ι) {p₀ : ι → ℝ} (hp₀ : ∑ k : ι, p₀ k = 1)
    {t : ℝ} (ht : 0 ≤ t) (k : ι) :
    |(NormedSpace.exp (t • masterMatrix v) *ᵥ p₀) k - gibbsProb ε β k| ≤
      Real.sqrt (gibbsProb ε β k) * Real.exp (secondEigenvalue hdb hN * t) *
        Real.sqrt (∑ j : ι, (p₀ j - gibbsProb ε β j) ^ 2 / gibbsProb ε β j) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hpi := gibbsProb_pos ε β k
  have hchi := l2_chiSq_contraction hv hdb hN hp₀ ht
  have hsingle : ((NormedSpace.exp (t • masterMatrix v) *ᵥ p₀) k - gibbsProb ε β k) ^ 2 /
      gibbsProb ε β k ≤
      ∑ j : ι, ((NormedSpace.exp (t • masterMatrix v) *ᵥ p₀) j - gibbsProb ε β j) ^ 2 /
        gibbsProb ε β j :=
    Finset.single_le_sum
      (f := fun j : ι ↦ ((NormedSpace.exp (t • masterMatrix v) *ᵥ p₀) j - gibbsProb ε β j) ^ 2 /
        gibbsProb ε β j)
      (fun j _ ↦ div_nonneg (sq_nonneg _) (gibbsProb_nonneg ε β j))
      (Finset.mem_univ k)
  have hsq_le : ((NormedSpace.exp (t • masterMatrix v) *ᵥ p₀) k - gibbsProb ε β k) ^ 2 ≤
      gibbsProb ε β k * Real.exp (2 * secondEigenvalue hdb hN * t) *
        ∑ j : ι, (p₀ j - gibbsProb ε β j) ^ 2 / gibbsProb ε β j := by
    have hle := le_trans hsingle hchi
    rw [div_le_iff₀ hpi] at hle
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt (((NormedSpace.exp (t • masterMatrix v) *ᵥ p₀) k - gibbsProb ε β k) ^ 2)
      ≤ Real.sqrt (gibbsProb ε β k * Real.exp (2 * secondEigenvalue hdb hN * t) *
          ∑ j : ι, (p₀ j - gibbsProb ε β j) ^ 2 / gibbsProb ε β j) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (gibbsProb ε β k) * Real.exp (secondEigenvalue hdb hN * t) *
          Real.sqrt (∑ j : ι, (p₀ j - gibbsProb ε β j) ^ 2 / gibbsProb ε β j) := by
        rw [Real.sqrt_mul (mul_nonneg hpi.le (Real.exp_pos _).le),
          Real.sqrt_mul hpi.le,
          show 2 * secondEigenvalue hdb hN * t =
            secondEigenvalue hdb hN * t + secondEigenvalue hdb hN * t by ring,
          Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]

/-- Every normalized initial distribution converges exponentially to the Gibbs equilibrium state
as `t → ∞`. -/
theorem tendsto_exp_smul_masterMatrix_mulVec
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 < v k l) (hdb : SatisfiesDetailedBalance v ε β)
    (hN : 2 ≤ Fintype.card ι) {p₀ : ι → ℝ} (hp₀ : ∑ k : ι, p₀ k = 1) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • masterMatrix v) *ᵥ p₀)
      atTop (𝓝 (gibbsProb ε β)) := by
  rw [tendsto_pi_nhds]
  intro k
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hα : secondEigenvalue hdb hN < 0 := secondEigenvalue_lt_zero hv hdb hN
  let C : ℝ := Real.sqrt (gibbsProb ε β k) *
    Real.sqrt (∑ j : ι, (p₀ j - gibbsProb ε β j) ^ 2 / gibbsProb ε β j)
  have hC_nn : 0 ≤ C := by positivity
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (secondEigenvalue hdb hN * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ secondEigenvalue hdb hN * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hα tendsto_id
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hmul).const_mul C
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨T, hT⟩ := hlim δ hδ
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  rw [Real.dist_eq]
  have hbd := abs_sub_gibbsProb_le_exp_secondEigenvalue hv hdb hN hp₀ ht0 k
  have hlt := hT t htT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (Real.exp_pos _).le)] at hlt
  have heq : Real.sqrt (gibbsProb ε β k) * Real.exp (secondEigenvalue hdb hN * t) *
      Real.sqrt (∑ j : ι, (p₀ j - gibbsProb ε β j) ^ 2 / gibbsProb ε β j) =
      C * Real.exp (secondEigenvalue hdb hN * t) := by
    dsimp only [C]; ring
  linarith

end FormalSolution

section FlatSpectrumCase

/-- Flat auxiliary spectrum `H₁ = 0` with ground state at index `0` of energy `ε < 0` and all
other `N - 1` states at energy `0` (Sec. 2, lines 227–237). -/
def flatEnergies (N : ℕ) (ε : ℝ) (k : Fin N) : ℝ :=
  if k.val = 0 then ε else 0

/-- For `H₁ = 0` (`ε < 0`, `N ≥ 2`), `rankCount` is `1` at the ground state and `N` at every
excited state. -/
theorem rankCount_flatEnergies {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : ε < 0) (k : Fin N) :
    rankCount (flatEnergies N ε) k = if k.val = 0 then 1 else N := by
  rw [rankCount_eq_card]
  unfold flatEnergies
  split_ifs with h0
  · have hfilt : (Finset.univ.filter fun j : Fin N ↦
        (if j.val = 0 then ε else 0) ≤ ε) = {⟨0, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hj : j.val = 0
      · simp [hj, Fin.ext_iff]
      · simp [hj, not_le.mpr hε, Fin.ext_iff]
    rw [hfilt, Finset.card_singleton]
  · have hfilt : (Finset.univ.filter fun j : Fin N ↦
        (if j.val = 0 then ε else 0) ≤ 0) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      split_ifs
      · exact hε.le
      · exact le_rfl
    rw [hfilt, Finset.card_fin]

/-- Explicit Glauber transition rates into and out of the ground state for `H₁ = 0` (`l ≠ 0`). -/
theorem glauberRate_flatEnergies_ground {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : ε < 0)
    (β v : ℝ) {l : Fin N} (hl : l.val ≠ 0) :
    glauberRate (flatEnergies N ε) β v ⟨0, by omega⟩ l =
        v / (N : ℝ) * (1 + Real.exp (β * ε))⁻¹ ∧
      glauberRate (flatEnergies N ε) β v l ⟨0, by omega⟩ =
        v / (N : ℝ) * (1 + Real.exp (-(β * ε)))⁻¹ := by
  have hne : (⟨0, by omega⟩ : Fin N) ≠ l := fun h ↦ hl (congrArg Fin.val h).symm
  have h1 : rankCount (flatEnergies N ε) ⟨0, by omega⟩ = 1 := by
    rw [rankCount_flatEnergies hN hε]; simp
  have h2 : rankCount (flatEnergies N ε) l = N := by
    rw [rankCount_flatEnergies hN hε]; simp [hl]
  have hmax1 : max (1 : ℝ) (N : ℝ) = (N : ℝ) :=
    max_eq_right (by exact_mod_cast (show 1 ≤ N by omega))
  have hmax2 : max (N : ℝ) (1 : ℝ) = (N : ℝ) :=
    max_eq_left (by exact_mod_cast (show 1 ≤ N by omega))
  constructor
  · rw [glauberRate_apply_ne _ _ _ hne, h1, h2]
    simp [Nat.cast_one, hmax1, flatEnergies, hl]
  · rw [glauberRate_apply_ne _ _ _ (Ne.symm hne), h1, h2]
    simp [Nat.cast_one, hmax2, flatEnergies, hl]

/-- Exact rate equation for the ground-state population `p₁` in the `H₁ = 0` case
(Sec. 2, lines 231–232). -/
theorem flat_ground_ode {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : ε < 0) (β v : ℝ)
    {p : Fin N → ℝ} (hsum : ∑ k : Fin N, p k = 1) :
    (glauberMatrix (flatEnergies N ε) β v *ᵥ p) ⟨0, by omega⟩ =
      v / ((N : ℝ) * (1 + Real.exp (β * ε))) -
        p ⟨0, by omega⟩ *
          (v / (N : ℝ) * ((1 + ((N : ℝ) - 1) * Real.exp (β * ε)) / (1 + Real.exp (β * ε)))) := by
  let z0 : Fin N := ⟨0, by omega⟩
  rw [glauberMatrix_eq_masterMatrix, masterMatrix_mulVec]
  have hsum_in : ∑ l : Fin N, glauberRate (flatEnergies N ε) β v z0 l * p l =
      v / (N : ℝ) * (1 + Real.exp (β * ε))⁻¹ * (1 - p z0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), glauberRate_self, zero_mul, zero_add]
    have hcongr : ∑ l ∈ Finset.univ.erase z0, glauberRate (flatEnergies N ε) β v z0 l * p l =
        ∑ l ∈ Finset.univ.erase z0, v / (N : ℝ) * (1 + Real.exp (β * ε))⁻¹ * p l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hne : l.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hl (Fin.ext h)
      rw [(glauberRate_flatEnergies_ground hN hε β v hne).1]
    rw [hcongr, ← Finset.mul_sum]
    have hrest : ∑ l ∈ Finset.univ.erase z0, p l = 1 - p z0 := by
      have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ z0)
      linarith
    rw [hrest]
  have hsum_out : ∑ l : Fin N, glauberRate (flatEnergies N ε) β v l z0 =
      ((N : ℝ) - 1) * (v / (N : ℝ) * (1 + Real.exp (-(β * ε)))⁻¹) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), glauberRate_self, zero_add]
    have hcongr : ∑ l ∈ Finset.univ.erase z0, glauberRate (flatEnergies N ε) β v l z0 =
        ∑ _l ∈ Finset.univ.erase z0, v / (N : ℝ) * (1 + Real.exp (-(β * ε)))⁻¹ := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hne : l.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hl (Fin.ext h)
      exact (glauberRate_flatEnergies_ground hN hε β v hne).2
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hsum_in, hsum_out]
  have hden1 : 0 < 1 + Real.exp (β * ε) := by positivity
  have hrel : (1 + Real.exp (-(β * ε)))⁻¹ = Real.exp (β * ε) * (1 + Real.exp (β * ε))⁻¹ := by
    rw [Real.exp_neg]
    field_simp [hden1.ne', (Real.exp_pos (β * ε)).ne']
    ring
  rw [hrel]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp [hNne, hden1.ne']
  ring

/-- Exact closed-form ground-state population evolution for `H₁ = 0` (Sec. 2, lines 231–235). -/
theorem flat_ground_solution {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : ε < 0) {β v : ℝ}
    (hv : 0 < v) {p₀ : Fin N → ℝ} (hp₀ : ∑ k : Fin N, p₀ k = 1) {t : ℝ} (ht : 0 ≤ t) :
    let peq := (1 + ((N : ℝ) - 1) * Real.exp (β * ε))⁻¹
    let rate := v / (N : ℝ) * ((1 + ((N : ℝ) - 1) * Real.exp (β * ε)) / (1 + Real.exp (β * ε)))
    (NormedSpace.exp (t • glauberMatrix (flatEnergies N ε) β v) *ᵥ p₀) ⟨0, by omega⟩ =
      peq + (p₀ ⟨0, by omega⟩ - peq) * Real.exp (-(rate * t)) := by
  intro peq rate
  let A := glauberMatrix (flatEnergies N ε) β v
  let z0 : Fin N := ⟨0, by omega⟩
  let g : ℝ → ℝ := fun s ↦ ((NormedSpace.exp (s • A) *ᵥ p₀) z0 - peq) * Real.exp (rate * s)
  have hsum_t : ∀ s : ℝ, 0 ≤ s → ∑ k : Fin N, (NormedSpace.exp (s • A) *ᵥ p₀) k = 1 := by
    intro s hs
    have hstoch := exp_smul_masterMatrix_mem_colStochastic
      (v := glauberRate (flatEnergies N ε) β v)
      (fun k l _ ↦ glauberRate_nonneg hv.le k l) hs
    rw [show A = masterMatrix (glauberRate (flatEnergies N ε) β v) from
      glauberMatrix_eq_masterMatrix _ _ _]
    rw [Matrix.sum_mulVec_of_mem_colStochastic hstoch, hp₀]
  have hderiv_g : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := by
    intro s hs
    have hode_p : HasDerivAt (fun u ↦ (NormedSpace.exp (u • A) *ᵥ p₀) z0)
        ((A *ᵥ (NormedSpace.exp (s • A) *ᵥ p₀)) z0) s := by
      have hterm : ∀ l ∈ (Finset.univ : Finset (Fin N)),
          HasDerivAt (fun u ↦ NormedSpace.exp (u • A) z0 l * p₀ l)
            ((NormedSpace.exp (s • A) * A) z0 l * p₀ l) s := fun l _ ↦
        (Matrix.hasDerivAt_exp_smul_const_apply A s z0 l).mul_const (p₀ l)
      have hsum := HasDerivAt.fun_sum hterm
      have hcomm : NormedSpace.exp (s • A) * A = A * NormedSpace.exp (s • A) :=
        ((Commute.refl A).smul_right s).exp_right.symm
      have hval : ∑ l : Fin N, (NormedSpace.exp (s • A) * A) z0 l * p₀ l =
          (A *ᵥ (NormedSpace.exp (s • A) *ᵥ p₀)) z0 := by
        rw [hcomm]
        exact (congrFun (Matrix.mulVec_mulVec p₀ A (NormedSpace.exp (s • A))) z0).symm
      simpa [Matrix.mulVec, dotProduct, hval] using hsum
    have h1 : HasDerivAt (fun u ↦ (NormedSpace.exp (u • A) *ᵥ p₀) z0 - peq)
        ((A *ᵥ (NormedSpace.exp (s • A) *ᵥ p₀)) z0) s := hode_p.sub_const peq
    have h2 : HasDerivAt (fun u ↦ Real.exp (rate * u)) (Real.exp (rate * s) * rate) s := by
      simpa using HasDerivAt.exp ((hasDerivAt_id s).const_mul rate)
    have hprod := (h1.fun_mul h2).hasDerivWithinAt (s := Set.Ici 0)
    have hval : (A *ᵥ (NormedSpace.exp (s • A) *ᵥ p₀)) z0 * Real.exp (rate * s) +
        ((NormedSpace.exp (s • A) *ᵥ p₀) z0 - peq) * (Real.exp (rate * s) * rate) = 0 := by
      have hode_val := flat_ground_ode hN hε β v (hsum_t s hs)
      change (A *ᵥ (NormedSpace.exp (s • A) *ᵥ p₀)) z0 = _ at hode_val
      rw [hode_val]
      have hden1 : 0 < 1 + Real.exp (β * ε) := by positivity
      have hden2 : 0 < 1 + ((N : ℝ) - 1) * Real.exp (β * ε) := by
        have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
          linarith
        have := mul_nonneg hN1 (Real.exp_pos (β * ε)).le
        linarith
      have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      set y : ℝ := (NormedSpace.exp (s • A) *ᵥ p₀) z0
      set e : ℝ := Real.exp (rate * s)
      set D : ℝ := 1 + ((N : ℝ) - 1) * Real.exp (β * ε)
      have hpeq_eq : peq = D⁻¹ := rfl
      have hrate_eq : rate = v / (N : ℝ) * (D / (1 + Real.exp (β * ε))) := rfl
      rw [hpeq_eq, hrate_eq]
      field_simp [hNne, hden1.ne', hden2.ne']
      ring
    rw [hval] at hprod
    exact hprod
  have hconst : g t = g 0 := by
    by_cases ht0 : t = 0
    · rw [ht0]
    · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt g 0 (Set.Icc 0 t) s := fun s hs ↦
        (hderiv_g s hs.1).mono Set.Icc_subset_Ici_self
      exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) t)
        (fun s hs ↦ (hdiff s hs).differentiableWithinAt)
        (fun s hs ↦ by
          have hd := (hdiff s hs).hasFDerivWithinAt
          rw [hd.fderivWithin (uniqueDiffOn_Icc hpos s hs)]
          ext; simp)
        (Set.right_mem_Icc.mpr ht) (Set.left_mem_Icc.mpr ht)
  have hg0 : g 0 = p₀ z0 - peq := by
    simp [g, zero_smul, NormedSpace.exp_zero]
  rw [hg0] at hconst
  dsimp only [g] at hconst
  have hexp_pos : 0 < Real.exp (rate * t) := Real.exp_pos _
  have hsub : (NormedSpace.exp (t • A) *ᵥ p₀) z0 - peq =
      (p₀ z0 - peq) * Real.exp (-(rate * t)) := by
    rw [Real.exp_neg]
    calc (NormedSpace.exp (t • A) *ᵥ p₀) z0 - peq
        = ((NormedSpace.exp (t • A) *ᵥ p₀) z0 - peq) * Real.exp (rate * t) *
            (Real.exp (rate * t))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hexp_pos.ne', mul_one]
      _ = (p₀ z0 - peq) * (Real.exp (rate * t))⁻¹ := by rw [hconst]
  linarith

/-- Exact second eigenvalue and relaxation time for the flat auxiliary spectrum `H₁ = 0`
(Sec. 2, lines 231–237): `-α₂ = (v / N) * (1 + (N - 1) e^{β ε}) / (1 + e^{β ε})`. -/
theorem flat_secondEigenvalue_eq {N : ℕ} (hN : 2 ≤ N) {ε β v : ℝ}
    (hε : ε < 0) (hβ : 0 < β) (hv : 0 < v) :
    let hdb := glauberRate_detailedBalance (flatEnergies N ε) β v
    (-secondEigenvalue hdb (by simpa using hN) =
        v / (N : ℝ) * ((1 + ((N : ℝ) - 1) * Real.exp (β * ε)) / (1 + Real.exp (β * ε)))) ∧
      relaxationTime hdb (by simpa using hN) =
        (N : ℝ) / v * ((1 + Real.exp (β * ε)) / (1 + ((N : ℝ) - 1) * Real.exp (β * ε))) := by
  intro hdb
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hcard : 2 ≤ Fintype.card (Fin N) := by simpa using hN
  set rate : ℝ := v / (N : ℝ) * ((1 + ((N : ℝ) - 1) * Real.exp (β * ε)) / (1 + Real.exp (β * ε)))
  have hvpos : ∀ k l : Fin N, k ≠ l → 0 < glauberRate (flatEnergies N ε) β v k l :=
    fun k l hkl ↦ glauberRate_pos hv hkl
  have hden1 : 0 < 1 + Real.exp (β * ε) := by positivity
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden2 : 0 < 1 + ((N : ℝ) - 1) * Real.exp (β * ε) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hrate_pos : 0 < rate := by positivity
  let z0 : Fin N := ⟨0, by omega⟩
  have hpeq : gibbsProb (flatEnergies N ε) β z0 =
      (1 + ((N : ℝ) - 1) * Real.exp (β * ε))⁻¹ := by
    have hflat : flatEnergies N ε = totalEnergies (fun _ ↦ 0) ε z0 := by
      ext k
      by_cases hk : k = z0
      · subst hk; simp [flatEnergies, totalEnergies_target, z0]
      · have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [flatEnergies, totalEnergies_ne (fun _ ↦ 0) ε hk, hk0]
    rw [hflat, gibbsProb_target_eq_inv_one_add]
    have hsum : (∑ k : Fin N, Real.exp (-(β * (0 : ℝ)))) = (N : ℝ) := by simp
    rw [hsum]; simp [mul_comm]
  have hupper : -secondEigenvalue hdb hcard ≤ rate := by
    let f : Fin N → ℝ := fun k ↦ if k = z0 then 0 else 1
    have hray := neg_secondEigenvalue_le_rayleigh hvpos hdb hcard f
    have hmean : gibbsMean (flatEnergies N ε) β f = 1 - gibbsProb (flatEnergies N ε) β z0 := by
      rw [gibbsMean_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have hcongr : ∑ k ∈ Finset.univ.erase z0, gibbsProb (flatEnergies N ε) β k * f k =
          ∑ k ∈ Finset.univ.erase z0, gibbsProb (flatEnergies N ε) β k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [f, Finset.ne_of_mem_erase hk]
      rw [hcongr]
      have htot := Finset.add_sum_erase Finset.univ (gibbsProb (flatEnergies N ε) β)
        (Finset.mem_univ z0)
      rw [sum_gibbsProb] at htot
      simp only [f, ↓reduceIte, mul_zero, zero_add]
      linarith
    have hvar : gibbsVar (flatEnergies N ε) β f =
        gibbsProb (flatEnergies N ε) β z0 * (1 - gibbsProb (flatEnergies N ε) β z0) := by
      rw [gibbsVar_eq_sum, hmean, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have hcongr : ∑ k ∈ Finset.univ.erase z0,
          gibbsProb (flatEnergies N ε) β k * (f k - (1 - gibbsProb (flatEnergies N ε) β z0)) ^ 2 =
          (gibbsProb (flatEnergies N ε) β z0) ^ 2 * (1 - gibbsProb (flatEnergies N ε) β z0) := by
        have hc : ∀ k ∈ Finset.univ.erase z0,
            gibbsProb (flatEnergies N ε) β k * (f k - (1 - gibbsProb (flatEnergies N ε) β z0)) ^ 2 =
            gibbsProb (flatEnergies N ε) β k * (gibbsProb (flatEnergies N ε) β z0) ^ 2 := by
          intro k hk
          simp only [f, Finset.ne_of_mem_erase hk, ↓reduceIte]
          ring
        rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
        have htot := Finset.add_sum_erase Finset.univ (gibbsProb (flatEnergies N ε) β)
          (Finset.mem_univ z0)
        rw [sum_gibbsProb] at htot
        rw [show ∑ k ∈ Finset.univ.erase z0, gibbsProb (flatEnergies N ε) β k =
          1 - gibbsProb (flatEnergies N ε) β z0 by linarith]
        ring
      rw [hcongr]
      simp only [f, ↓reduceIte]; ring
    have hdir : dirichletForm (glauberRate (flatEnergies N ε) β v) (flatEnergies N ε) β f =
        rate * gibbsVar (flatEnergies N ε) β f := by
      rw [dirichletForm_eq_half_sum]
      have hdb_pi : ∀ k l : Fin N,
          gibbsProb (flatEnergies N ε) β l * glauberRate (flatEnergies N ε) β v k l =
          gibbsProb (flatEnergies N ε) β k * glauberRate (flatEnergies N ε) β v l k := by
        intro k l
        rw [gibbsProb_eq_inv_mul_exp, gibbsProb_eq_inv_mul_exp]
        have h := (satisfiesDetailedBalance_iff.mp hdb) k l
        calc (gibbsPartition (flatEnergies N ε) β)⁻¹ * Real.exp (-(β * flatEnergies N ε l)) *
              glauberRate (flatEnergies N ε) β v k l
            = (gibbsPartition (flatEnergies N ε) β)⁻¹ *
                (glauberRate (flatEnergies N ε) β v k l *
                  Real.exp (-(β * flatEnergies N ε l))) := by ring
          _ = (gibbsPartition (flatEnergies N ε) β)⁻¹ *
                (glauberRate (flatEnergies N ε) β v l k *
                  Real.exp (-(β * flatEnergies N ε k))) := by rw [h]
          _ = _ := by ring
      have hsum : ∑ k : Fin N, ∑ l : Fin N,
          gibbsProb (flatEnergies N ε) β l * glauberRate (flatEnergies N ε) β v k l *
            (f k - f l) ^ 2 =
          2 * ∑ l ∈ Finset.univ.erase z0,
            gibbsProb (flatEnergies N ε) β l * glauberRate (flatEnergies N ε) β v z0 l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
        have h1 : ∑ l : Fin N,
            gibbsProb (flatEnergies N ε) β l * glauberRate (flatEnergies N ε) β v z0 l *
              (f z0 - f l) ^ 2 =
            ∑ l ∈ Finset.univ.erase z0,
              gibbsProb (flatEnergies N ε) β l * glauberRate (flatEnergies N ε) β v z0 l := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
          simp only [f, ↓reduceIte, sub_self, sq, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          simp [Finset.ne_of_mem_erase hl]
        have h2 : ∑ k ∈ Finset.univ.erase z0, ∑ l : Fin N,
            gibbsProb (flatEnergies N ε) β l * glauberRate (flatEnergies N ε) β v k l *
              (f k - f l) ^ 2 =
            ∑ k ∈ Finset.univ.erase z0,
              gibbsProb (flatEnergies N ε) β k * glauberRate (flatEnergies N ε) β v z0 k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
          have hrest : ∑ l ∈ Finset.univ.erase z0,
              gibbsProb (flatEnergies N ε) β l * glauberRate (flatEnergies N ε) β v k l *
                (f k - f l) ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            simp [f, Finset.ne_of_mem_erase hk, Finset.ne_of_mem_erase hl]
          rw [hrest, add_zero]
          simp only [f, Finset.ne_of_mem_erase hk, ↓reduceIte, sub_zero, one_pow, mul_one]
          exact hdb_pi k z0
        rw [h1, h2]; ring
      rw [hsum, hvar]
      have heval : ∑ l ∈ Finset.univ.erase z0,
          gibbsProb (flatEnergies N ε) β l * glauberRate (flatEnergies N ε) β v z0 l =
          v / (N : ℝ) * (1 + Real.exp (β * ε))⁻¹ * (1 - gibbsProb (flatEnergies N ε) β z0) := by
        have hcongr : ∑ l ∈ Finset.univ.erase z0,
            gibbsProb (flatEnergies N ε) β l * glauberRate (flatEnergies N ε) β v z0 l =
            ∑ l ∈ Finset.univ.erase z0,
              gibbsProb (flatEnergies N ε) β l * (v / (N : ℝ) * (1 + Real.exp (β * ε))⁻¹) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hne : l.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hl (Fin.ext h)
          rw [(glauberRate_flatEnergies_ground hN hε β v hne).1]
        rw [hcongr, ← Finset.sum_mul]
        have htot := Finset.add_sum_erase Finset.univ (gibbsProb (flatEnergies N ε) β)
          (Finset.mem_univ z0)
        rw [sum_gibbsProb] at htot
        have : ∑ l ∈ Finset.univ.erase z0, gibbsProb (flatEnergies N ε) β l =
            1 - gibbsProb (flatEnergies N ε) β z0 := by linarith
        rw [this]; ring
      rw [heval, hpeq]
      dsimp only [rate]
      field_simp [hNpos.ne', hden1.ne', hden2.ne']
    have hvar_pos : 0 < gibbsVar (flatEnergies N ε) β f := by
      rw [hvar]
      have hp_pos : 0 < gibbsProb (flatEnergies N ε) β z0 := gibbsProb_pos _ _ _
      have hp_lt : gibbsProb (flatEnergies N ε) β z0 < 1 := by
        rw [hpeq, inv_lt_one_iff₀]; right
        have := mul_pos hN1 (Real.exp_pos (β * ε)); linarith
      exact mul_pos hp_pos (by linarith)
    rw [hdir] at hray
    exact le_of_mul_le_mul_right hray hvar_pos
  have hlower : rate ≤ -secondEigenvalue hdb hcard := by
    have hpoinc : ∀ f : Fin N → ℝ,
        gibbsVar (flatEnergies N ε) β f ≤
          rate⁻¹ * dirichletForm (glauberRate (flatEnergies N ε) β v) (flatEnergies N ε) β f := by
      intro f
      have hpi_exc : ∀ l : Fin N, l ≠ z0 →
          gibbsProb (flatEnergies N ε) β l =
            gibbsProb (flatEnergies N ε) β z0 * Real.exp (β * ε) := by
        intro l hl
        have hlv : l.val ≠ 0 := fun h ↦ hl (Fin.ext h)
        rw [gibbsProb_eq_inv_mul_exp, gibbsProb_eq_inv_mul_exp]
        simp only [flatEnergies, hlv, ↓reduceIte, z0, mul_zero, neg_zero, Real.exp_zero]
        rw [mul_assoc, ← Real.exp_add]
        have : -(β * ε) + β * ε = 0 := by ring
        rw [this, Real.exp_zero]
      rw [← mul_le_mul_iff_right₀ hrate_pos, ← mul_assoc, mul_inv_cancel₀ hrate_pos.ne', one_mul,
        gibbsVar_eq_half_sum_pairs, dirichletForm_eq_half_sum]
      rw [← mul_assoc, mul_comm rate (1 / 2 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      by_cases hkl : k = l
      · subst hkl; simp
      · have hcoeff : rate * (gibbsProb (flatEnergies N ε) β k * gibbsProb (flatEnergies N ε) β l) ≤
            gibbsProb (flatEnergies N ε) β l * glauberRate (flatEnergies N ε) β v k l := by
          have hpil : 0 < gibbsProb (flatEnergies N ε) β l := gibbsProb_pos _ _ _
          have hgoal : rate * gibbsProb (flatEnergies N ε) β k ≤
              glauberRate (flatEnergies N ε) β v k l := by
            by_cases hk0 : k = z0
            · subst hk0
              have hlv : l.val ≠ 0 := fun h ↦ hkl (Fin.ext h).symm
              rw [(glauberRate_flatEnergies_ground hN hε β v hlv).1, hpeq]
              dsimp only [rate]
              have : v / (N : ℝ) * ((1 + ((N : ℝ) - 1) * Real.exp (β * ε)) /
                    (1 + Real.exp (β * ε))) *
                  (1 + ((N : ℝ) - 1) * Real.exp (β * ε))⁻¹ =
                  v / (N : ℝ) * (1 + Real.exp (β * ε))⁻¹ := by
                field_simp [hNpos.ne', hden1.ne', hden2.ne']
              rw [this]
            · by_cases hl0 : l = z0
              · subst hl0
                have hkv : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
                rw [(glauberRate_flatEnergies_ground hN hε β v hkv).2, hpi_exc k hk0, hpeq]
                have hrel : (1 + Real.exp (-(β * ε)))⁻¹ =
                    Real.exp (β * ε) * (1 + Real.exp (β * ε))⁻¹ := by
                  rw [Real.exp_neg]
                  field_simp [hden1.ne', (Real.exp_pos (β * ε)).ne']
                  ring
                rw [hrel]
                dsimp only [rate]
                have : v / (N : ℝ) * ((1 + ((N : ℝ) - 1) * Real.exp (β * ε)) /
                      (1 + Real.exp (β * ε))) *
                    ((1 + ((N : ℝ) - 1) * Real.exp (β * ε))⁻¹ * Real.exp (β * ε)) =
                    v / (N : ℝ) * (Real.exp (β * ε) * (1 + Real.exp (β * ε))⁻¹) := by
                  field_simp [hNpos.ne', hden1.ne', hden2.ne']
                rw [this]
              · have hkv : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
                have hlv : l.val ≠ 0 := fun h ↦ hl0 (Fin.ext h)
                have hvkl : glauberRate (flatEnergies N ε) β v k l = v / (N : ℝ) * (2 : ℝ)⁻¹ := by
                  rw [glauberRate_apply_ne _ _ _ hkl, rankCount_flatEnergies hN hε k,
                    rankCount_flatEnergies hN hε l]
                  simp only [hkv, hlv, ↓reduceIte, max_self, flatEnergies]
                  norm_num
                rw [hvkl, hpi_exc k hk0, hpeq]
                have heq : rate * ((1 + ((N : ℝ) - 1) * Real.exp (β * ε))⁻¹ * Real.exp (β * ε)) =
                    v / (N : ℝ) * (Real.exp (β * ε) / (1 + Real.exp (β * ε))) := by
                  dsimp only [rate]
                  field_simp [hNpos.ne', hden1.ne', hden2.ne']
                rw [heq]
                have hexp_lt : Real.exp (β * ε) < 1 := by
                  rw [Real.exp_lt_one_iff]; nlinarith
                have hfrac : Real.exp (β * ε) / (1 + Real.exp (β * ε)) ≤ (2 : ℝ)⁻¹ := by
                  rw [div_le_iff₀ hden1]; linarith
                exact mul_le_mul_of_nonneg_left hfrac (div_nonneg hv.le hNpos.le)
          calc rate * (gibbsProb (flatEnergies N ε) β k * gibbsProb (flatEnergies N ε) β l)
              = gibbsProb (flatEnergies N ε) β l * (rate * gibbsProb (flatEnergies N ε) β k) := by
                  ring
            _ ≤ gibbsProb (flatEnergies N ε) β l * glauberRate (flatEnergies N ε) β v k l :=
                  mul_le_mul_of_nonneg_left hgoal hpil.le
        calc rate * (gibbsProb (flatEnergies N ε) β k * gibbsProb (flatEnergies N ε) β l *
              (f k - f l) ^ 2)
            = (rate * (gibbsProb (flatEnergies N ε) β k * gibbsProb (flatEnergies N ε) β l)) *
                (f k - f l) ^ 2 := by ring
          _ ≤ (gibbsProb (flatEnergies N ε) β l * glauberRate (flatEnergies N ε) β v k l) *
                (f k - f l) ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    have hres :=
      (poincare_implies_relaxationTime_le hvpos hdb hcard (inv_pos.mpr hrate_pos) hpoinc).1
    simpa [inv_inv] using hres
  have heq : -secondEigenvalue hdb hcard = rate := le_antisymm hupper hlower
  refine ⟨heq, ?_⟩
  rw [relaxationTime_eq, heq]
  dsimp only [rate]
  field_simp [hNpos.ne', hv.ne', hden1.ne', hden2.ne']

/-- Under ground-state dominance `(N - 1) e^{β ε} ≤ C` in the `H₁ = 0` case, the relaxation time
scales linearly as `Θ(N)`: `N / (v (1 + C)) ≤ τ_rlx ≤ 2 N / v` (Sec. 2, line 237). -/
theorem flat_relaxationTime_linear_scaling {N : ℕ} (hN : 2 ≤ N) {ε β v C : ℝ}
    (hε : ε < 0) (hβ : 0 < β) (hv : 0 < v) (hC : 0 ≤ C)
    (hdom : ((N : ℝ) - 1) * Real.exp (β * ε) ≤ C) :
    let hdb := glauberRate_detailedBalance (flatEnergies N ε) β v
    (N : ℝ) / (v * (1 + C)) ≤ relaxationTime hdb (by simpa using hN) ∧
      relaxationTime hdb (by simpa using hN) ≤ 2 * (N : ℝ) / v := by
  intro hdb
  rw [(flat_secondEigenvalue_eq hN hε hβ hv).2]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hexp_pos : 0 < Real.exp (β * ε) := Real.exp_pos _
  have hexp_lt : Real.exp (β * ε) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  have hden : 1 < 1 + ((N : ℝ) - 1) * Real.exp (β * ε) := by nlinarith
  constructor
  · have h1 : (1 + C)⁻¹ ≤ (1 + Real.exp (β * ε)) / (1 + ((N : ℝ) - 1) * Real.exp (β * ε)) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    calc (N : ℝ) / (v * (1 + C)) = (N : ℝ) / v * (1 + C)⁻¹ := by
            rw [div_mul_eq_div_div, div_eq_mul_inv]
      _ ≤ (N : ℝ) / v * ((1 + Real.exp (β * ε)) / (1 + ((N : ℝ) - 1) * Real.exp (β * ε))) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hNpos.le hv.le)
  · have h2 : (1 + Real.exp (β * ε)) / (1 + ((N : ℝ) - 1) * Real.exp (β * ε)) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc (N : ℝ) / v * ((1 + Real.exp (β * ε)) / (1 + ((N : ℝ) - 1) * Real.exp (β * ε)))
        ≤ (N : ℝ) / v * 2 := mul_le_mul_of_nonneg_left h2 (div_nonneg hNpos.le hv.le)
      _ = 2 * (N : ℝ) / v := by ring

end FlatSpectrumCase

end Papers.arxiv_2106_02703
