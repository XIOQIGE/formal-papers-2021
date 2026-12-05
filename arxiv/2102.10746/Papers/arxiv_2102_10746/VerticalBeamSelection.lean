module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Lin, Tiejun Lv, Wei Ni, J. Andrew
   Zhang, Jie Zeng, Ren Ping Liu, "Joint Estimation of Multipath Angles and Delays for
   Millimeter-Wave Cylindrical Arrays with Hybrid Front-ends", arXiv:2102.10746 (v1),
   https://arxiv.org/abs/2102.10746, DOI: https://doi.org/10.1109/TWC.2021.3061159. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10746.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.BigOperators.Fin

/-!
# Step 1 Vertical Beam Selection, Algorithm 1, and Step 2 Vertical Dirichlet Kernel

Unitarity and orthogonality of the vertical DFT beamspace dictionary `vertDftMat`, Step 1 vertical
beamspace transform and power conservation (Parseval's identity), Algorithm 1 greedy beam
selection (`greedyStep`, `greedyBeamLoop`, `greedyBeamSelect`, `overallBeamSet`) with threshold
achievement and minimal-cardinality optimality, and the Step 2 Kronecker channel decomposition
and exact vertical Dirichlet kernel formulas from Section III of Lin et al., *Joint Estimation of
Multipath Angles and Delays for Millimeter-Wave Cylindrical Arrays with Hybrid Front-ends*,
`arXiv:2102.10746v1`, under standard Lean axioms.

## Main declarations

* `vertDftMat_conjTranspose_mul_self`, `vertDftMat_mul_conjTranspose_self`: orthogonality and
  scaled unitarity of the vertical DFT matrix `U_d`.
* `step1Output`, `step1Output_apply`, `step1BeamPower`, `step1TotalPower`,
  `step1TotalPower_eq_sum_vertGroupNormSq`: Step 1 output and Parseval power conservation.
* `greedyStep`, `greedyBeamLoop`, `greedyBeamSelect`, `overallBeamSet`,
  `greedyBeamSelect_threshold`, `greedyBeamSelect_minimal_card`, `greedyBeamSelect_nonempty`,
  `mem_overallBeamSet_of_mem_greedyBeamSelect`, `overallBeamSet_card_le`,
  `overallBeamSet_threshold`: Algorithm 1 greedy beam selection and optimality guarantees.
* `hybridBeamformerStep2_conjTranspose_mulVec_channelVector`,
  `vertTransformedSteering_eq_geomSum`, `vertTransformedSteering_eq_dirichlet`,
  `vertTransformedSteering_at_resonance`, `vertTransformedSteering_isReal`: Step 2 channel
  decomposition and exact vertical Dirichlet kernel.
-/

public section

namespace Papers.arxiv_2102_10746

open Matrix
open scoped Kronecker

/-! ### 1. Orthogonality and Unitarity of the Vertical DFT Dictionary -/

private theorem star_exp_neg_I_mul_real (x : ℝ) :
    star (Complex.exp (-Complex.I * (x : ℂ))) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg,
    Complex.conj_ofReal]

/-- Column orthogonality `U_dᴴ * U_d = N_V • I_{N_V}` of the vertical DFT dictionary
for `0 < N_V`. -/
theorem vertDftMat_conjTranspose_mul_self {N_V : ℕ} (hN_V : 0 < N_V) :
    (vertDftMat N_V)ᴴ * vertDftMat N_V = (N_V : ℂ) • (1 : Matrix (Fin N_V) (Fin N_V) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vertDftMat_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hterm : ∀ n_V : Fin N_V,
      star (Complex.exp (-Complex.I * ↑(2 * Real.pi / (N_V : ℝ) *
        ((n_V : ℝ) - ((N_V : ℝ) - 1) / 2) * (((i : ℕ) + 1 : ℕ) : ℝ) : ℝ))) *
      Complex.exp (-Complex.I * ↑(2 * Real.pi / (N_V : ℝ) *
        ((n_V : ℝ) - ((N_V : ℝ) - 1) / 2) * (((j : ℕ) + 1 : ℕ) : ℝ) : ℝ)) =
      Complex.exp (-Complex.I * ↑(2 * Real.pi / (N_V : ℝ) * (((N_V : ℝ) - 1) / 2) *
        ((i : ℝ) - (j : ℝ)) : ℝ)) *
      (Complex.exp (Complex.I * ↑(2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (N_V : ℝ) : ℝ))) ^
        (n_V : ℕ) := fun n_V ↦ by
    rw [star_exp_neg_I_mul_real, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    set z : ℂ :=
      Complex.exp (Complex.I * ↑(2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (N_V : ℝ) : ℝ))
    have hN_ne : (N_V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_V.ne'
    have hz_pow : z ^ N_V = 1 := by
      dsimp [z]; rw [← Complex.exp_nat_mul]
      have hexp : (N_V : ℂ) *
          (Complex.I * ↑(2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (N_V : ℝ) : ℝ)) =
          ↑((i : ℤ) - (j : ℤ)) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; field_simp [hN_ne]
      rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I ((i : ℤ) - (j : ℤ))
    have hz_ne : z ≠ 1 := by
      intro hz
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz
      have hk' : Complex.I * ↑(2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (N_V : ℝ)) =
          Complex.I * ↑((k : ℝ) * (2 * Real.pi)) := by rw [hk]; push_cast; ring
      have hk_im := congr_arg Complex.im hk'
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, one_mul, mul_zero, zero_add] at hk_im
      have hN_pos : (0 : ℝ) < (N_V : ℝ) := Nat.cast_pos.mpr hN_V
      have hmul : (i : ℝ) - (j : ℝ) = (k : ℝ) * (N_V : ℝ) := by
        have h1 : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) =
            (k : ℝ) * (2 * Real.pi) * (N_V : ℝ) := by
          calc
            2 * Real.pi * ((i : ℝ) - (j : ℝ))
              = (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (N_V : ℝ)) * (N_V : ℝ) :=
                (div_mul_cancel₀ _ hN_pos.ne').symm
            _ = (k : ℝ) * (2 * Real.pi) * (N_V : ℝ) := by rw [hk_im]
        nlinarith [Real.pi_pos]
      have hmulZ : (i : ℤ) - (j : ℤ) = k * (N_V : ℤ) := by exact_mod_cast hmul
      have hi : (i : ℤ) < N_V := Int.ofNat_lt.mpr i.isLt
      have hj : (j : ℤ) < N_V := Int.ofNat_lt.mpr j.isLt
      have hi0 : 0 ≤ (i : ℤ) := Int.natCast_nonneg i
      have hj0 : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have hk1 : k ≤ -1 := by omega
        have : k * (N_V : ℤ) ≤ -1 * (N_V : ℤ) :=
          mul_le_mul_of_nonneg_right hk1 (Int.natCast_nonneg N_V)
        omega
      · simp only [zero_mul] at hmulZ; exact hij (Fin.ext (by omega))
      · have hk1 : 1 ≤ k := by omega
        have : 1 * (N_V : ℤ) ≤ k * (N_V : ℤ) :=
          mul_le_mul_of_nonneg_right hk1 (Int.natCast_nonneg N_V)
        omega
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ z ^ k), geom_sum_eq hz_ne, hz_pow, sub_self,
      zero_div, mul_zero]

/-- Row orthogonality `U_d * U_dᴴ = N_V • I_{N_V}` of the vertical DFT dictionary
for `0 < N_V`. -/
theorem vertDftMat_mul_conjTranspose_self {N_V : ℕ} (hN_V : 0 < N_V) :
    vertDftMat N_V * (vertDftMat N_V)ᴴ = (N_V : ℂ) • (1 : Matrix (Fin N_V) (Fin N_V) ℂ) := by
  have hN_ne : (N_V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_V.ne'
  have hleft : ((N_V : ℂ)⁻¹ • (vertDftMat N_V)ᴴ) * vertDftMat N_V = 1 := by
    rw [Matrix.smul_mul, vertDftMat_conjTranspose_mul_self hN_V, smul_smul,
      inv_mul_cancel₀ hN_ne, one_smul]
  have hright := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N_V))).mp hleft
  rw [Matrix.mul_smul] at hright
  simpa [smul_smul, mul_inv_cancel₀ hN_ne] using congr_arg ((N_V : ℂ) • ·) hright

/-! ### 2. Step 1 Vertical Beamspace Transform and Power Conservation -/

/-- Step 1 vertical beamspace output `y_{s1} = W_{s1}ᴴ *ᵥ r`. -/
noncomputable def step1Output (N_V N_H : ℕ) (r : Fin N_V × Fin N_H → ℂ) :
    Fin N_V × Fin 1 → ℂ := (hybridBeamformerStep1 N_V N_H)ᴴ *ᵥ r

/-- Definitional expansion of `step1Output`. -/
theorem step1Output_def (N_V N_H : ℕ) (r : Fin N_V × Fin N_H → ℂ) :
    step1Output N_V N_H r = (hybridBeamformerStep1 N_V N_H)ᴴ *ᵥ r := by rfl

/-- Evaluation of the `i`-th Step 1 vertical beam output (eq. (394)). -/
theorem step1Output_apply (N_V N_H : ℕ) (r : Fin N_V × Fin N_H → ℂ) (i : Fin N_V) :
    step1Output N_V N_H r (i, 0) = (Real.sqrt N_V : ℂ)⁻¹ *
      ∑ n_V : Fin N_V, star (vertDftMat N_V n_V i) * ∑ n_H : Fin N_H, r (n_V, n_H) := by
  rw [step1Output_def, hybridBeamformerStep1_eq_smul_kronecker, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_kronecker, Matrix.smul_mulVec]
  have hstar : star ((Real.sqrt N_V : ℂ)⁻¹) = (Real.sqrt N_V : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  simp only [Pi.smul_apply, smul_eq_mul, hstar, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, onesCol_apply, star_one, mul_one,
    Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun n_V _ ↦ ?_; rw [Finset.mul_sum]

/-- Power `σ_i^2 = ‖[y_{s1}]_{i,1}‖^2` of the `i`-th Step 1 vertical beam. -/
noncomputable def step1BeamPower (N_V N_H : ℕ) (r : Fin N_V × Fin N_H → ℂ) (i : Fin N_V) : ℝ :=
  ‖step1Output N_V N_H r (i, 0)‖ ^ 2
/-- Definitional expansion of `step1BeamPower`. -/
theorem step1BeamPower_def (N_V N_H : ℕ) (r : Fin N_V × Fin N_H → ℂ) (i : Fin N_V) :
    step1BeamPower N_V N_H r i = ‖step1Output N_V N_H r (i, 0)‖ ^ 2 := by rfl
/-- Evaluation formula for `step1BeamPower`. -/
@[simp] theorem step1BeamPower_apply (N_V N_H : ℕ) (r : Fin N_V × Fin N_H → ℂ) (i : Fin N_V) :
    step1BeamPower N_V N_H r i = ‖step1Output N_V N_H r (i, 0)‖ ^ 2 := by rfl
/-- Nonnegativity of `step1BeamPower`. -/
theorem step1BeamPower_nonneg (N_V N_H : ℕ) (r : Fin N_V × Fin N_H → ℂ) (i : Fin N_V) :
    0 ≤ step1BeamPower N_V N_H r i := sq_nonneg _

/-- Total Step 1 beam power `∑ i, σ_i^2`. -/
noncomputable def step1TotalPower (N_V N_H : ℕ) (r : Fin N_V × Fin N_H → ℂ) : ℝ :=
  ∑ i : Fin N_V, step1BeamPower N_V N_H r i
/-- Definitional expansion of `step1TotalPower`. -/
theorem step1TotalPower_def (N_V N_H : ℕ) (r : Fin N_V × Fin N_H → ℂ) :
    step1TotalPower N_V N_H r = ∑ i : Fin N_V, step1BeamPower N_V N_H r i := by rfl
/-- Evaluation formula for `step1TotalPower`. -/
@[simp] theorem step1TotalPower_apply (N_V N_H : ℕ) (r : Fin N_V × Fin N_H → ℂ) :
    step1TotalPower N_V N_H r = ∑ i : Fin N_V, ‖step1Output N_V N_H r (i, 0)‖ ^ 2 := by rfl

/-- Parseval power conservation for Step 1 vertical beamforming (`0 < N_V`): the total beam
power equals the sum of squared horizontal group sums. -/
theorem step1TotalPower_eq_sum_vertGroupNormSq {N_V N_H : ℕ} (hN_V : 0 < N_V)
    (r : Fin N_V × Fin N_H → ℂ) :
    step1TotalPower N_V N_H r = ∑ n_V : Fin N_V, ‖∑ n_H : Fin N_H, r (n_V, n_H)‖ ^ 2 := by
  let s : Fin N_V → ℂ := fun n_V ↦ ∑ n_H : Fin N_H, r (n_V, n_H)
  have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  apply Complex.ofReal_inj.mp
  push_cast [step1TotalPower_apply, hnormSq]
  have hstarSqrt : (Real.sqrt N_V : ℂ)⁻¹ * star ((Real.sqrt N_V : ℂ)⁻¹) = (N_V : ℂ)⁻¹ := by
    have hsq : ((Real.sqrt N_V : ℝ) ^ 2 : ℂ) = (N_V : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N_V)
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
    congr 1; simpa [sq] using hsq
  have hout : ∀ i : Fin N_V,
      step1Output N_V N_H r (i, 0) * star (step1Output N_V N_H r (i, 0)) =
        (N_V : ℂ)⁻¹ * ∑ n_V : Fin N_V, ∑ n_V' : Fin N_V,
          (s n_V * star (s n_V')) *
            (vertDftMat N_V n_V' i * star (vertDftMat N_V n_V i)) := fun i ↦ by
    have hs_eq : step1Output N_V N_H r (i, 0) =
        (Real.sqrt N_V : ℂ)⁻¹ * ∑ n_V : Fin N_V, star (vertDftMat N_V n_V i) * s n_V :=
      step1Output_apply N_V N_H r i
    have hsum_prod : (∑ n_V : Fin N_V, star (vertDftMat N_V n_V i) * s n_V) *
        star (∑ n_V' : Fin N_V, star (vertDftMat N_V n_V' i) * s n_V') =
        ∑ n_V : Fin N_V, ∑ n_V' : Fin N_V,
          (s n_V * star (s n_V')) * (vertDftMat N_V n_V' i * star (vertDftMat N_V n_V i)) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n_V _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n_V' _ ↦ ?_; rw [star_mul, star_star]; ring
    rw [hs_eq, star_mul]
    calc
      ((Real.sqrt N_V : ℂ)⁻¹ * ∑ n_V : Fin N_V, star (vertDftMat N_V n_V i) * s n_V) *
          (star (∑ n_V' : Fin N_V, star (vertDftMat N_V n_V' i) * s n_V') *
            star ((Real.sqrt N_V : ℂ)⁻¹))
        = ((Real.sqrt N_V : ℂ)⁻¹ * star ((Real.sqrt N_V : ℂ)⁻¹)) *
            ((∑ n_V : Fin N_V, star (vertDftMat N_V n_V i) * s n_V) *
              star (∑ n_V' : Fin N_V, star (vertDftMat N_V n_V' i) * s n_V')) := by ring
      _ = (N_V : ℂ)⁻¹ * ∑ n_V : Fin N_V, ∑ n_V' : Fin N_V,
            (s n_V * star (s n_V')) * (vertDftMat N_V n_V' i * star (vertDftMat N_V n_V i)) := by
          rw [hstarSqrt, hsum_prod]
  simp_rw [hout, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hswap : ∀ n_V : Fin N_V,
      ∑ i : Fin N_V, ∑ n_V' : Fin N_V,
        (s n_V * star (s n_V')) * (vertDftMat N_V n_V' i * star (vertDftMat N_V n_V i)) =
      ∑ n_V' : Fin N_V, (s n_V * star (s n_V')) *
        ∑ i : Fin N_V, vertDftMat N_V n_V' i * star (vertDftMat N_V n_V i) := fun n_V ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n_V' _ ↦ ?_; rw [← Finset.mul_sum]
  simp_rw [hswap]
  have horth : ∀ n_V' n_V : Fin N_V,
      ∑ i : Fin N_V, vertDftMat N_V n_V' i * star (vertDftMat N_V n_V i) =
        if n_V' = n_V then (N_V : ℂ) else 0 := fun n_V' n_V ↦ by
    have h := congr_arg (fun M : Matrix (Fin N_V) (Fin N_V) ℂ ↦ M n_V' n_V)
      (vertDftMat_mul_conjTranspose_self hN_V)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  have hN_ne : (N_V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_V.ne'
  refine Finset.sum_congr rfl fun n_V _ ↦ ?_
  calc
    (N_V : ℂ)⁻¹ * (s n_V * star (s n_V) * (N_V : ℂ))
      = ((N_V : ℂ)⁻¹ * (N_V : ℂ)) * (s n_V * star (s n_V)) := by ring
    _ = s n_V * star (s n_V) := by rw [inv_mul_cancel₀ hN_ne, one_mul]

/-! ### 3. Algorithm 1: Greedy Vertical Beam Selection (`alg:algorithmNB`) -/

/-- One greedy step of Algorithm 1: inserts an unselected beam index maximizing `σ`
into `S` whenever `Finset.univ \ S` is nonempty. -/
noncomputable def greedyStep {N_V : ℕ} (σ : Fin N_V → ℝ) (S : Finset (Fin N_V)) :
    Finset (Fin N_V) :=
  if h : (Finset.univ \ S).Nonempty then
    insert ((Finset.univ \ S).exists_max_image σ h).choose S
  else S
/-- Definitional expansion of `greedyStep`. -/
theorem greedyStep_def {N_V : ℕ} (σ : Fin N_V → ℝ) (S : Finset (Fin N_V)) :
    greedyStep σ S =
      if h : (Finset.univ \ S).Nonempty then
        insert ((Finset.univ \ S).exists_max_image σ h).choose S
      else S := by rfl

private theorem subset_greedyStep {N_V : ℕ} (σ : Fin N_V → ℝ) (S : Finset (Fin N_V)) :
    S ⊆ greedyStep σ S := by
  rw [greedyStep_def]; split_ifs with h
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

private theorem card_greedyStep_of_nonempty {N_V : ℕ} (σ : Fin N_V → ℝ)
    {S : Finset (Fin N_V)} (h : (Finset.univ \ S).Nonempty) :
    (greedyStep σ S).card = S.card + 1 := by
  rw [greedyStep_def]; split_ifs
  have hmem := ((Finset.univ \ S).exists_max_image σ h).choose_spec.1
  exact Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hmem).2

private def TopSubset {N_V : ℕ} (σ : Fin N_V → ℝ) (S : Finset (Fin N_V)) : Prop :=
  ∀ x ∈ S, ∀ y ∉ S, σ y ≤ σ x

private theorem topSubset_empty {N_V : ℕ} (σ : Fin N_V → ℝ) :
    TopSubset σ (∅ : Finset (Fin N_V)) := fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)

private theorem topSubset_greedyStep {N_V : ℕ} (σ : Fin N_V → ℝ) {S : Finset (Fin N_V)}
    (hS : TopSubset σ S) : TopSubset σ (greedyStep σ S) := by
  rw [greedyStep_def]; split_ifs with h
  · set x₀ := ((Finset.univ \ S).exists_max_image σ h).choose
    have hx₀_max : ∀ y ∈ Finset.univ \ S, σ y ≤ σ x₀ :=
      ((Finset.univ \ S).exists_max_image σ h).choose_spec.2
    intro x hx y hy
    have hyS : y ∉ S := fun hys ↦ hy (Finset.mem_insert_of_mem hys)
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hx₀_max y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyS⟩)
    · exact hS x hxS y hyS
  · exact hS

/-- Bounded greedy beam-selection loop for Algorithm 1, terminating after at most `k`
steps or once the partial power sum reaches `η * ∑ i, σ i`. -/
noncomputable def greedyBeamLoop {N_V : ℕ} (σ : Fin N_V → ℝ) (η : ℝ) :
    ℕ → Finset (Fin N_V) → Finset (Fin N_V)
  | 0, S => S
  | k + 1, S =>
      if η * (∑ i : Fin N_V, σ i) ≤ ∑ i ∈ S, σ i then S
      else greedyBeamLoop σ η k (greedyStep σ S)
/-- Base case `k = 0` of `greedyBeamLoop`. -/
@[simp] theorem greedyBeamLoop_zero {N_V : ℕ} (σ : Fin N_V → ℝ) (η : ℝ)
    (S : Finset (Fin N_V)) : greedyBeamLoop σ η 0 S = S := by rfl
/-- Step equation for `greedyBeamLoop`. -/
theorem greedyBeamLoop_succ {N_V : ℕ} (σ : Fin N_V → ℝ) (η : ℝ) (k : ℕ)
    (S : Finset (Fin N_V)) :
    greedyBeamLoop σ η (k + 1) S =
      if η * (∑ i : Fin N_V, σ i) ≤ ∑ i ∈ S, σ i then S
      else greedyBeamLoop σ η k (greedyStep σ S) := by rfl

private theorem subset_greedyBeamLoop {N_V : ℕ} (σ : Fin N_V → ℝ) (η : ℝ) :
    ∀ (k : ℕ) (S : Finset (Fin N_V)), S ⊆ greedyBeamLoop σ η k S
  | 0, S => by simp
  | k + 1, S => by
      rw [greedyBeamLoop_succ]
      split_ifs
      · exact Finset.Subset.rfl
      · exact (subset_greedyStep σ S).trans (subset_greedyBeamLoop σ η k (greedyStep σ S))

private theorem greedyBeamLoop_threshold {N_V : ℕ} (σ : Fin N_V → ℝ) (η : ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hη : η ≤ 1) :
    ∀ (k : ℕ) (S : Finset (Fin N_V)), N_V ≤ k + S.card →
      η * (∑ i : Fin N_V, σ i) ≤ ∑ i ∈ greedyBeamLoop σ η k S, σ i
  | 0, S, hcard => by
      have hsub : S = Finset.univ := Finset.eq_univ_of_card S (by
        have hle : S.card ≤ Fintype.card (Fin N_V) := Finset.card_le_univ S
        have hcard' : Fintype.card (Fin N_V) ≤ 0 + S.card := by
          simpa [Fintype.card_fin] using hcard
        omega)
      subst hsub; rw [greedyBeamLoop_zero]
      have hsum_nonneg : 0 ≤ ∑ i : Fin N_V, σ i := Finset.sum_nonneg fun i _ ↦ hσ i
      nlinarith
  | k + 1, S, hcard => by
      rw [greedyBeamLoop_succ]
      split_ifs with hcond
      · exact hcond
      · have hsum_nonneg : 0 ≤ ∑ i : Fin N_V, σ i := Finset.sum_nonneg fun i _ ↦ hσ i
        have hlt_univ : ∑ i ∈ S, σ i < ∑ i : Fin N_V, σ i := by nlinarith
        have hsdiff : (Finset.univ \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hEmp
          have hEq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ by
            by_contra hi
            have : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
            rw [hEmp] at this; exact Finset.notMem_empty i this
          subst hEq; exact lt_irrefl _ hlt_univ
        refine greedyBeamLoop_threshold σ η hσ hη k (greedyStep σ S) ?_
        rw [card_greedyStep_of_nonempty σ hsdiff]; omega

private theorem greedyBeamLoop_predecessor {N_V : ℕ} (σ : Fin N_V → ℝ) (η : ℝ) :
    ∀ (k : ℕ) (S : Finset (Fin N_V)),
      TopSubset σ S → S.card < (greedyBeamLoop σ η k S).card →
      ∃ S₀ : Finset (Fin N_V),
        TopSubset σ S₀ ∧ S₀.card + 1 = (greedyBeamLoop σ η k S).card ∧
          ∑ i ∈ S₀, σ i < η * (∑ i : Fin N_V, σ i)
  | 0, S, _, hlt => by simp at hlt
  | k + 1, S, hS, hlt => by
      rw [greedyBeamLoop_succ] at hlt ⊢
      split_ifs at hlt ⊢ with hcond
      · exact (lt_irrefl _ hlt).elim
      · have hstep_top : TopSubset σ (greedyStep σ S) := topSubset_greedyStep σ hS
        have hcard_le : (greedyStep σ S).card ≤ (greedyBeamLoop σ η k (greedyStep σ S)).card :=
          Finset.card_le_card (subset_greedyBeamLoop σ η k (greedyStep σ S))
        rcases eq_or_lt_of_le hcard_le with heq | hstrict
        · have hsdiff : (Finset.univ \ S).Nonempty := by
            by_contra hEmp
            have hstep_eq : greedyStep σ S = S := by
              rw [greedyStep_def]; split_ifs; rfl
            rw [← heq, hstep_eq] at hlt; exact lt_irrefl _ hlt
          refine ⟨S, hS, ?_, lt_of_not_ge hcond⟩
          rw [← heq, card_greedyStep_of_nonempty σ hsdiff]
        · exact greedyBeamLoop_predecessor σ η k (greedyStep σ S) hstep_top hstrict

/-- Per-subcarrier beam selection set `U_m` produced by Algorithm 1. -/
noncomputable def greedyBeamSelect {N_V : ℕ} (σ : Fin N_V → ℝ) (η : ℝ) : Finset (Fin N_V) :=
  greedyBeamLoop σ η N_V ∅

/-- Definitional expansion of `greedyBeamSelect`. -/
theorem greedyBeamSelect_def {N_V : ℕ} (σ : Fin N_V → ℝ) (η : ℝ) :
    greedyBeamSelect σ η = greedyBeamLoop σ η N_V ∅ := by rfl

/-- Overall vertical beam index selection set `U = ⋃ m, U_m` of Algorithm 1 (eq. (488)). -/
noncomputable def overallBeamSet {M N_V : ℕ} (σ : Fin M → Fin N_V → ℝ) (η : ℝ) :
    Finset (Fin N_V) := Finset.univ.biUnion fun m ↦ greedyBeamSelect (σ m) η
/-- Definitional expansion of `overallBeamSet`. -/
theorem overallBeamSet_def {M N_V : ℕ} (σ : Fin M → Fin N_V → ℝ) (η : ℝ) :
    overallBeamSet σ η = Finset.univ.biUnion fun m ↦ greedyBeamSelect (σ m) η := by rfl
/-- Membership characterization for `overallBeamSet`. -/
@[simp] theorem mem_overallBeamSet {M N_V : ℕ} (σ : Fin M → Fin N_V → ℝ) (η : ℝ)
    (i : Fin N_V) :
    i ∈ overallBeamSet σ η ↔ ∃ m : Fin M, i ∈ greedyBeamSelect (σ m) η := by
  rw [overallBeamSet_def, Finset.mem_biUnion]; simp
/-- Membership in `overallBeamSet` from membership in a subcarrier selection set `U_m`. -/
theorem mem_overallBeamSet_of_mem_greedyBeamSelect {M N_V : ℕ} (σ : Fin M → Fin N_V → ℝ)
    (η : ℝ) (m : Fin M) {i : Fin N_V} (hi : i ∈ greedyBeamSelect (σ m) η) :
    i ∈ overallBeamSet σ η := (mem_overallBeamSet σ η i).mpr ⟨m, hi⟩

/-- Algorithm 1 achieves the beam-power threshold `η * ∑ i, σ i ≤ ∑ i ∈ U_m, σ i`
(eq. (423)) whenever all beam powers are nonnegative and `η ≤ 1`. -/
theorem greedyBeamSelect_threshold {N_V : ℕ} (σ : Fin N_V → ℝ) (η : ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hη : η ≤ 1) :
    η * (∑ i : Fin N_V, σ i) ≤ ∑ i ∈ greedyBeamSelect σ η, σ i :=
  greedyBeamLoop_threshold σ η hσ hη N_V ∅ (by simp)

/-- Algorithm 1 selects a nonempty set of beams whenever `0 < η * ∑ i, σ i`. -/
theorem greedyBeamSelect_nonempty {N_V : ℕ} (σ : Fin N_V → ℝ) (η : ℝ)
    (hpos : 0 < η * ∑ i : Fin N_V, σ i) : (greedyBeamSelect σ η).Nonempty := by
  rcases N_V with _ | n
  · simp at hpos
  · rw [greedyBeamSelect_def, greedyBeamLoop_succ, ite_eq_right_iff.mpr fun h ↦
        False.elim (not_lt_of_ge (by simpa using h) hpos)]
    have hsdiff : (Finset.univ \ (∅ : Finset (Fin (n + 1)))).Nonempty :=
      ⟨⟨0, Nat.succ_pos n⟩, by simp⟩
    have hstep : (greedyStep σ (∅ : Finset (Fin (n + 1)))).Nonempty := by
      rw [greedyStep_def]; split_ifs; exact Finset.insert_nonempty _ _
    exact hstep.mono (subset_greedyBeamLoop σ η n _)

/-- Minimal-cardinality optimality of Algorithm 1: any beam subset `T` reaching the
threshold `η * ∑ i, σ i` has cardinality at least `(greedyBeamSelect σ η).card`. -/
theorem greedyBeamSelect_minimal_card {N_V : ℕ} (σ : Fin N_V → ℝ) (η : ℝ)
    (hσ : ∀ i, 0 ≤ σ i) {T : Finset (Fin N_V)}
    (hT : η * ∑ i : Fin N_V, σ i ≤ ∑ i ∈ T, σ i) :
    (greedyBeamSelect σ η).card ≤ T.card := by
  by_contra hlt; push Not at hlt
  have hcard_pos : (∅ : Finset (Fin N_V)).card < (greedyBeamSelect σ η).card := by
    simpa using Nat.lt_of_le_of_lt (Nat.zero_le T.card) hlt
  obtain ⟨S₀, hS₀_top, hS₀_card, hS₀_lt⟩ :=
    greedyBeamLoop_predecessor σ η N_V ∅ (topSubset_empty σ) hcard_pos
  have hT_le_S₀ : T.card ≤ S₀.card := by rw [greedyBeamSelect_def] at hlt; omega
  have hdiff_card : (T \ S₀).card ≤ (S₀ \ T).card := by
    have h1 := Finset.card_inter_add_card_sdiff T S₀
    have h2 := Finset.card_inter_add_card_sdiff S₀ T
    rw [Finset.inter_comm S₀ T] at h2; omega
  have hdiff_sum : ∑ y ∈ T \ S₀, σ y ≤ ∑ x ∈ S₀ \ T, σ x := by
    by_cases hne : (T \ S₀).Nonempty
    · obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := Finset.exists_max_image (T \ S₀) σ hne
      have hy₀_not : y₀ ∉ S₀ := (Finset.mem_sdiff.mp hy₀_mem).2
      have h_le_y₀ : ∑ y ∈ T \ S₀, σ y ≤ ((T \ S₀).card : ℝ) * σ y₀ := by
        calc
          ∑ y ∈ T \ S₀, σ y ≤ ∑ _ ∈ T \ S₀, σ y₀ := Finset.sum_le_sum fun y hy ↦ hy₀_max y hy
          _ = ((T \ S₀).card : ℝ) * σ y₀ := by simp [nsmul_eq_mul]
      have hy₀_le_x : ((S₀ \ T).card : ℝ) * σ y₀ ≤ ∑ x ∈ S₀ \ T, σ x := by
        calc
          ((S₀ \ T).card : ℝ) * σ y₀ = ∑ _ ∈ S₀ \ T, σ y₀ := by simp [nsmul_eq_mul]
          _ ≤ ∑ x ∈ S₀ \ T, σ x :=
            Finset.sum_le_sum fun x hx ↦ hS₀_top x (Finset.mem_sdiff.mp hx).1 y₀ hy₀_not
      have hcard_mul : ((T \ S₀).card : ℝ) * σ y₀ ≤ ((S₀ \ T).card : ℝ) * σ y₀ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff_card) (hσ y₀)
      exact h_le_y₀.trans (hcard_mul.trans hy₀_le_x)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun x _ ↦ hσ x
  have hsum_T_le : ∑ i ∈ T, σ i ≤ ∑ i ∈ S₀, σ i := by
    rw [← Finset.sum_inter_add_sum_sdiff T S₀ σ, ← Finset.sum_inter_add_sum_sdiff S₀ T σ,
      Finset.inter_comm S₀ T]
    linarith
  linarith

/-- Cardinality bound `N_B ≤ ∑ m, N_{B,m}` on the overall beam set (eq. (493)). -/
theorem overallBeamSet_card_le {M N_V : ℕ} (σ : Fin M → Fin N_V → ℝ) (η : ℝ) :
    (overallBeamSet σ η).card ≤ ∑ m : Fin M, (greedyBeamSelect (σ m) η).card := by
  rw [overallBeamSet_def]; exact Finset.card_biUnion_le

/-- The overall beam set satisfies the beam-power threshold on every subcarrier `m`
whenever all beam powers are nonnegative and `η ≤ 1`. -/
theorem overallBeamSet_threshold {M N_V : ℕ} (σ : Fin M → Fin N_V → ℝ) (η : ℝ)
    (hσ : ∀ m i, 0 ≤ σ m i) (hη : η ≤ 1) (m : Fin M) :
    η * (∑ i : Fin N_V, σ m i) ≤ ∑ i ∈ overallBeamSet σ η, σ m i := by
  have hsub : greedyBeamSelect (σ m) η ⊆ overallBeamSet σ η := fun _ hi ↦
    mem_overallBeamSet_of_mem_greedyBeamSelect σ η m hi
  exact (greedyBeamSelect_threshold (σ m) η (hσ m) hη).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hσ m i)

/-! ### 4. Step 2 Channel Decomposition and Exact Vertical Dirichlet Kernel -/

/-- Step 2 hybrid beamformed channel vector decomposition (eq. (661)). -/
theorem hybridBeamformerStep2_conjTranspose_mulVec_channelVector (A : CylindricalArray)
    (G : OfdmGrid) {N_p : ℕ} (paths : Fin N_p → PropagationPath) (m : ℕ) {N_B : ℕ}
    (P : ℕ) (η : Fin N_B → Fin A.numVertLayers) :
    (hybridBeamformerStep2 A.numHorizAntennas P η)ᴴ *ᵥ channelVector A G paths m = fun pq ↦
      ∑ l : Fin N_p, (paths l).gain *
        Complex.exp (-Complex.I * ↑(2 * Real.pi * subcarrierFreq G m * (paths l).delay : ℝ)) *
        (vertTransformedSteering A.numVertLayers η (subcarrierFreq G m) A.vertSpacing
          G.lightSpeed (paths l).elevation pq.1 *
         horizTransformedSteering A.numHorizAntennas P (subcarrierFreq G m) A.radius
          G.lightSpeed (paths l).azimuth (paths l).elevation pq.2) := by
  have hchan : channelVector A G paths m =
      ∑ l : Fin N_p,
        ((paths l).gain *
          Complex.exp (-Complex.I * ↑(2 * Real.pi * subcarrierFreq G m * (paths l).delay : ℝ))) •
        ucyaSteering A.numVertLayers A.numHorizAntennas (subcarrierFreq G m)
          A.radius A.vertSpacing G.lightSpeed (paths l).azimuth (paths l).elevation := by
    ext p; rw [channelVector_eq_sum]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hchan, Matrix.mulVec_sum]; ext pq
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    hybridBeamformerStep2_conjTranspose_mulVec_ucyaSteering]

/-- Geometric-sum representation of `vertTransformedSteering` for `0 < N_V`. -/
theorem vertTransformedSteering_eq_geomSum {N_V N_B : ℕ} (hN_V : 0 < N_V)
    (η : Fin N_B → Fin N_V) (f h c θ : ℝ) (u : Fin N_B) :
    vertTransformedSteering N_V η f h c θ u =
      ∑ n_V : Fin N_V, Complex.exp (-Complex.I * ↑(vertLayerOffset N_V n_V *
        (2 * Real.pi * f * h * Real.cos θ / c -
          2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / (N_V : ℝ)) : ℝ)) := by
  have hsqrt : (Real.sqrt N_V : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_V)).ne'
  rw [vertTransformedSteering_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n_V _ ↦ ?_
  calc
    (Real.sqrt N_V : ℂ) * (Complex.exp (Complex.I * ↑(2 * Real.pi / (N_V : ℝ) *
        ((n_V : ℝ) - ((N_V : ℝ) - 1) / 2) * (((η u : ℕ) + 1 : ℕ) : ℝ) : ℝ)) *
      ((Real.sqrt N_V : ℂ)⁻¹ * Complex.exp (-Complex.I * ↑(2 * Real.pi * f * h *
        ((n_V : ℝ) - ((N_V : ℝ) - 1) / 2) * Real.cos θ / c : ℝ))))
      = ((Real.sqrt N_V : ℂ) * (Real.sqrt N_V : ℂ)⁻¹) *
          (Complex.exp (Complex.I * ↑(2 * Real.pi / (N_V : ℝ) *
            ((n_V : ℝ) - ((N_V : ℝ) - 1) / 2) * (((η u : ℕ) + 1 : ℕ) : ℝ) : ℝ)) *
          Complex.exp (-Complex.I * ↑(2 * Real.pi * f * h *
            ((n_V : ℝ) - ((N_V : ℝ) - 1) / 2) * Real.cos θ / c : ℝ))) := by ring
    _ = Complex.exp (-Complex.I * ↑(vertLayerOffset N_V n_V *
          (2 * Real.pi * f * h * Real.cos θ / c -
            2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / (N_V : ℝ)) : ℝ)) := by
        rw [mul_inv_cancel₀ hsqrt, one_mul, ← Complex.exp_add, vertLayerOffset_apply]
        congr 1; push_cast; ring

/-- Exact vertical Dirichlet kernel identity (eq. (674)) away from resonances
`sin(δ / 2) ≠ 0`. -/
theorem vertTransformedSteering_eq_dirichlet {N_V N_B : ℕ} (hN_V : 0 < N_V)
    (η : Fin N_B → Fin N_V) (f h c θ : ℝ) (u : Fin N_B)
    (hsin : Real.sin ((2 * Real.pi * f * h * Real.cos θ / c -
      2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / (N_V : ℝ)) / 2) ≠ 0) :
    vertTransformedSteering N_V η f h c θ u =
      ((Real.sin ((N_V : ℝ) * (2 * Real.pi * f * h * Real.cos θ / c -
          2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / (N_V : ℝ)) / 2) /
        Real.sin ((2 * Real.pi * f * h * Real.cos θ / c -
          2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / (N_V : ℝ)) / 2) : ℝ) : ℂ) := by
  set δ : ℝ := 2 * Real.pi * f * h * Real.cos θ / c -
    2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / (N_V : ℝ)
  set w : ℂ := Complex.exp (-Complex.I * (δ : ℂ))
  have hw_ne : w ≠ 1 := by
    intro hw
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hw
    have hk' : -Complex.I * (δ : ℂ) = Complex.I * ↑((k : ℝ) * (2 * Real.pi)) := by
      rw [hk]; push_cast; ring
    have hk_im := congr_arg Complex.im hk'
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, one_mul, mul_zero, zero_add] at hk_im
    have hδ : δ / 2 = ((-k : ℤ) : ℝ) * Real.pi := by push_cast; linarith
    rw [hδ, Real.sin_int_mul_pi] at hsin; exact hsin rfl
  have hgeom : vertTransformedSteering N_V η f h c θ u =
      Complex.exp (Complex.I * ↑(((N_V : ℝ) - 1) / 2 * δ)) *
        ∑ n_V ∈ Finset.range N_V, w ^ n_V := by
    have hgs := vertTransformedSteering_eq_geomSum hN_V η f h c θ u
    change vertTransformedSteering N_V η f h c θ u =
      ∑ n_V : Fin N_V, Complex.exp (-Complex.I * ↑(vertLayerOffset N_V n_V * δ)) at hgs
    rw [hgs, ← Fin.sum_univ_eq_sum_range (fun k ↦ w ^ k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n_V _ ↦ ?_
    dsimp [w]; rw [← Complex.exp_nat_mul, ← Complex.exp_add, vertLayerOffset_apply]
    congr 1; push_cast; ring
  have hsub_exp : ∀ x : ℝ,
      Complex.exp (-Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (x : ℂ)) =
        -2 * Complex.I * (Real.sin x : ℂ) := fun x ↦ by
    have h1 : Complex.exp (Complex.I * (x : ℂ)) =
        (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
      simpa [mul_comm] using Complex.exp_ofReal_mul_I x
    have h2 : Complex.exp (-Complex.I * (x : ℂ)) =
        (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
      have h2' := Complex.exp_ofReal_mul_I (-x)
      simp only [Complex.ofReal_neg, Real.cos_neg, Real.sin_neg] at h2'
      simpa [mul_comm, neg_mul, sub_eq_add_neg] using h2'
    rw [h1, h2]; ring
  have hw_sub : w - 1 = Complex.exp (-Complex.I * ↑(δ / 2)) *
      (-2 * Complex.I * (Real.sin (δ / 2) : ℂ)) := by
    rw [← hsub_exp (δ / 2), mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have hzero : (-Complex.I * ↑(δ / 2) + Complex.I * ↑(δ / 2) : ℂ) = 0 := by ring
    have hδ2 : (-Complex.I * ↑(δ / 2) + -Complex.I * ↑(δ / 2) : ℂ) = -Complex.I * (δ : ℂ) := by
      push_cast; ring
    rw [hzero, hδ2, Complex.exp_zero]
  have hLHS : vertTransformedSteering N_V η f h c θ u * (w - 1) =
      Complex.exp (-Complex.I * ↑(((N_V : ℝ) + 1) * (δ / 2))) -
        Complex.exp (Complex.I * ↑(((N_V : ℝ) - 1) * (δ / 2))) := by
    rw [hgeom, mul_assoc, geom_sum_mul w N_V]
    have hwN : w ^ N_V = Complex.exp (-Complex.I * ↑((N_V : ℝ) * δ)) := by
      dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hwN, mul_sub, ← Complex.exp_add, mul_one]; congr 2 <;> push_cast <;> ring
  have hRHS : ((Real.sin ((N_V : ℝ) * δ / 2) / Real.sin (δ / 2) : ℝ) : ℂ) * (w - 1) =
      Complex.exp (-Complex.I * ↑(((N_V : ℝ) + 1) * (δ / 2))) -
        Complex.exp (Complex.I * ↑(((N_V : ℝ) - 1) * (δ / 2))) := by
    have hsinC : (Real.sin (δ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    rw [hw_sub]
    calc
      ((Real.sin ((N_V : ℝ) * δ / 2) / Real.sin (δ / 2) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * ↑(δ / 2)) * (-2 * Complex.I * (Real.sin (δ / 2) : ℂ)))
        = Complex.exp (-Complex.I * ↑(δ / 2)) *
            (-2 * Complex.I * (Real.sin ((N_V : ℝ) * δ / 2) : ℂ)) := by
          rw [Complex.ofReal_div]; field_simp [hsinC]
      _ = Complex.exp (-Complex.I * ↑(δ / 2)) *
            (Complex.exp (-Complex.I * ↑((N_V : ℝ) * δ / 2)) -
              Complex.exp (Complex.I * ↑((N_V : ℝ) * δ / 2))) := by
          rw [← hsub_exp ((N_V : ℝ) * δ / 2)]
      _ = Complex.exp (-Complex.I * ↑(((N_V : ℝ) + 1) * (δ / 2))) -
            Complex.exp (Complex.I * ↑(((N_V : ℝ) - 1) * (δ / 2))) := by
          rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> push_cast <;> ring
  exact mul_right_cancel₀ (sub_ne_zero.mpr hw_ne) (hLHS.trans hRHS.symm)

/-- Resonance value of `vertTransformedSteering` when `δ = 2π k` for `k : ℤ`. -/
theorem vertTransformedSteering_at_resonance {N_V N_B : ℕ} (hN_V : 0 < N_V)
    (η : Fin N_B → Fin N_V) (f h c θ : ℝ) (u : Fin N_B) (k : ℤ)
    (hk : 2 * Real.pi * f * h * Real.cos θ / c -
      2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / (N_V : ℝ) = (k : ℝ) * (2 * Real.pi)) :
    vertTransformedSteering N_V η f h c θ u =
      ((((-1 : ℝ) ^ (k * ((N_V - 1 : ℕ) : ℤ)) * (N_V : ℝ)) : ℝ) : ℂ) := by
  rw [vertTransformedSteering_eq_geomSum hN_V, hk]
  have hpred : (N_V : ℝ) - 1 = ((N_V - 1 : ℕ) : ℝ) := (Nat.cast_pred hN_V).symm
  have hterm : ∀ n_V : Fin N_V,
      Complex.exp (-Complex.I * ↑(vertLayerOffset N_V n_V * ((k : ℝ) * (2 * Real.pi)) : ℝ)) =
        (((-1 : ℝ) ^ (k * ((N_V - 1 : ℕ) : ℤ)) : ℝ) : ℂ) := fun n_V ↦ by
    have hexp : (-Complex.I * ↑(vertLayerOffset N_V n_V * ((k : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) =
        ↑(-(n_V : ℤ) * k) * (2 * ↑Real.pi * Complex.I) +
          ↑(k * ((N_V - 1 : ℕ) : ℤ)) * (↑Real.pi * Complex.I) := by
      rw [vertLayerOffset_apply, hpred]; push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_int_mul,
      Complex.exp_pi_mul_I]
    push_cast; rfl
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- `vertTransformedSteering` is always real-valued for every array size `N_V`. -/
theorem vertTransformedSteering_isReal (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (f h c θ : ℝ) (u : Fin N_B) :
    (vertTransformedSteering N_V η f h c θ u).im = 0 := by
  rcases Nat.eq_zero_or_pos N_V with rfl | hN_V
  · simp
  · by_cases hsin : Real.sin ((2 * Real.pi * f * h * Real.cos θ / c -
        2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / (N_V : ℝ)) / 2) = 0
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have hk' : 2 * Real.pi * f * h * Real.cos θ / c -
          2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / (N_V : ℝ) = (k : ℝ) * (2 * Real.pi) := by
        linarith
      rw [vertTransformedSteering_at_resonance hN_V η f h c θ u k hk', Complex.ofReal_im]
    · rw [vertTransformedSteering_eq_dirichlet hN_V η f h c θ u hsin, Complex.ofReal_im]

end Papers.arxiv_2102_10746
