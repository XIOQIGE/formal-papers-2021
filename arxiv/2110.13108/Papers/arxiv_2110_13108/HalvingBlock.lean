module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn,
"Absolute compatibility and poincaré sphere", arXiv:2110.13108 (v1),
https://arxiv.org/abs/2110.13108. Original paper copyright (c) 2021 Anil Kumar Karn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2110_13108.Basic
public import Papers.arxiv_2110_13108.MatrixTwo
public import Papers.arxiv_2110_13108.StrictElements

/-!
# Matricial Construction and Halving-Projection Block Equivalences

This module formalizes the $2 \times 2$ block construction for commuting pairs (Theorem 1.1,
including strictness in $M_2(\mathcal{M})$) together with the partial-isometry identities and
spatial equivalences associated with a halving projection $p \in \mathcal{M}$ on the canonical
corner subspace `cornerSubspace p`.

## Main declarations

- `isAbsolutelyCompatible_mkMatrixTwo_sq`, `isStrict_and_isAbsolutelyCompatible_mkMatrixTwo_sq`:
  $2 \times 2$ block construction of a (strict) absolutely compatible pair in
  $[0, 1]_{M_2(\mathcal{M})}$ from a commuting pair $a, b \in \mathcal{M}^+$ with
  $a^2 + b^2 \le 1$.
- `mul_proj_of_star_mul_self_eq`, `one_sub_proj_mul_of_mul_star_self_eq`,
  `proj_mul_eq_zero_of_mul_star_self_eq`: partial-isometry identities for $u^* u = p$ and
  $u u^* = 1 - p$.
- `halvingRangeEquiv`, `halvingPiLpEquiv`, `conj_halvingPiLpEquiv`,
  `conj_halvingPiLpEquiv_symm`, `mapLinearIsometryEquiv_halvingPiLpEquiv_symm`:
  spatial equivalences `cornerSubspace p ≃ₗᵢ[ℂ] cornerSubspace (1 - p)` and
  `Hn (cornerSubspace p) 2 ≃ₗᵢ[ℂ] H`, together with block conjugation and
  `M.mapLinearIsometryEquiv U⁻¹ = (cornerVonNeumannAlgebra M hpM hp).matrixVNA 2`.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`):
  * Section 1, Theorem 1.1 (lines 90–92): `isAbsolutelyCompatible_mkMatrixTwo_sq`,
    `isStrict_and_isAbsolutelyCompatible_mkMatrixTwo_sq`.
  * Section 1, Theorem 1.2 (lines 94–101): `halvingRangeEquiv`, `halvingPiLpEquiv`,
    `conj_halvingPiLpEquiv`, `conj_halvingPiLpEquiv_symm`.
  * Section 2, Theorem 2.1 and Section 3 (lines 127–134, 188–200):
    `mapLinearIsometryEquiv_halvingPiLpEquiv_symm`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder NNReal Papers.arxiv_2110_13108

namespace Papers.arxiv_2110_13108

open VonNeumannAlgebra CStarAlgebra ContinuousLinearMap

section TheoremOne

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma apply_eq_zero_iff_inner_eq_zero {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] {T : H₀ →L[ℂ] H₀} (hpos : 0 ≤ T) {ξ : H₀} :
    T ξ = 0 ↔ ⟪T ξ, ξ⟫_ℂ = 0 := by
  refine ⟨fun h ↦ by rw [h, inner_zero_left], fun h ↦ ?_⟩
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt T) := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hsq_ξ : (CFC.sqrt T * CFC.sqrt T) ξ = T ξ :=
    congrArg (fun S : H₀ →L[ℂ] H₀ ↦ S ξ) (CFC.sqrt_mul_sqrt_self T hpos)
  have hnorm : ‖CFC.sqrt T ξ‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hsqrt_sa.star_eq]
    change RCLike.re ⟪(CFC.sqrt T * CFC.sqrt T) ξ, ξ⟫_ℂ = 0
    rw [hsq_ξ, h, map_zero]
  rw [← hsq_ξ]
  change CFC.sqrt T (CFC.sqrt T ξ) = 0
  rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm), map_zero]

private lemma mkMatrixTwo_sq_block_nonneg_and_le_one {a b : K →L[ℂ] K}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hcomm : Commute a b) (hsum_le : a ^ 2 + b ^ 2 ≤ 1) :
    0 ≤ mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2) ∧
      mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2) ≤ 1 := by
  have h1 : 0 ≤ mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2) := by
    have hsplit : mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2) =
        mkMatrixTwo (a ^ 2) (a * b) (a * b) (b ^ 2) +
          mkMatrixTwo (0 : K →L[ℂ] K) 0 0 (1 - a ^ 2 - b ^ 2) := by
      rw [← mkMatrixTwo_add]; congr 1 <;> abel
    have hdiag0 : 0 ≤ mkMatrixTwo (0 : K →L[ℂ] K) 0 0 (1 - a ^ 2 - b ^ 2) := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
      have hpos : 0 ≤ 1 - a ^ 2 - b ^ 2 := by rw [sub_sub]; exact sub_nonneg.mpr hsum_le
      refine ⟨by simp [IsSelfAdjoint, hpos.isSelfAdjoint.star_eq], fun w ↦ ?_⟩
      simp only [ContinuousLinearMap.reApplyInnerSelf, PiLp.inner_apply, Fin.sum_univ_two,
        Fin.isValue, mkMatrixTwo_apply_zero, mkMatrixTwo_apply_one, zero_apply, inner_zero_left,
        zero_add]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).re_inner_nonneg_left (w 1)
    rw [hsplit]
    exact add_nonneg (mkMatrixTwo_sq_nonneg ha0 hb0 hcomm) hdiag0
  have h2 : mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2) ≤ 1 := by
    rw [← sub_nonneg]
    have hsub : 1 - mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2) =
        mkMatrixTwo (1 - a ^ 2) (-(a * b)) (-(a * b)) (a ^ 2) := by
      rw [← mkMatrixTwo_one, ← mkMatrixTwo_sub]; simp
    rw [hsub]
    let J : Hn K 2 →L[ℂ] Hn K 2 := mkMatrixTwo 0 (-1) 1 0
    have hconj : J * mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2) * star J =
        mkMatrixTwo (1 - a ^ 2) (-(a * b)) (-(a * b)) (a ^ 2) := by simp [J]
    rw [← hconj, ContinuousLinearMap.nonneg_iff_isPositive]
    have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp h1).conj_adjoint J
    rwa [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def] at hp
  exact ⟨h1, h2⟩

/-- **Theorem 1.1.** If $a, b \in \mathcal{M}^+$ commute and satisfy
$a^2 + b^2 \le 1$, then $a_1 = \begin{bmatrix} a^2 & a b \\ a b & 1 - a^2 \end{bmatrix}$ and
$b_1 = \begin{bmatrix} b^2 & -a b \\ -a b & 1 - b^2 \end{bmatrix}$ belong to
$[0, 1]_{M_2(\mathcal{M})}$ and are absolutely compatible. -/
theorem isAbsolutelyCompatible_mkMatrixTwo_sq {M : VonNeumannAlgebra K}
    {a b : K →L[ℂ] K} (haM : a ∈ M) (hbM : b ∈ M) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hcomm : Commute a b) (hsum_le : a ^ 2 + b ^ 2 ≤ 1) :
    mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2) ∈ M.matrixVNA 2 ∧
    mkMatrixTwo (b ^ 2) (-(a * b)) (-(a * b)) (1 - b ^ 2) ∈ M.matrixVNA 2 ∧
    IsAbsolutelyCompatible
      (mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2))
      (mkMatrixTwo (b ^ 2) (-(a * b)) (-(a * b)) (1 - b ^ 2)) := by
  have ha_sa : IsSelfAdjoint a := ha0.isSelfAdjoint
  have hb_sa : IsSelfAdjoint b := hb0.isSelfAdjoint
  have ha_mem : mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2) ∈ M.matrixVNA 2 := by
    rw [mkMatrixTwo_mem_matrixVNA_iff, sq]
    exact ⟨mul_mem haM haM, mul_mem haM hbM, mul_mem haM hbM,
      sub_mem (one_mem M) (mul_mem haM haM)⟩
  have hb_mem : mkMatrixTwo (b ^ 2) (-(a * b)) (-(a * b)) (1 - b ^ 2) ∈ M.matrixVNA 2 := by
    rw [mkMatrixTwo_mem_matrixVNA_iff, sq]
    exact ⟨mul_mem hbM hbM, neg_mem (mul_mem haM hbM), neg_mem (mul_mem haM hbM),
      sub_mem (one_mem M) (mul_mem hbM hbM)⟩
  obtain ⟨ha1_0, ha1_1⟩ := mkMatrixTwo_sq_block_nonneg_and_le_one ha0 hb0 hcomm hsum_le
  have hsum_le' : b ^ 2 + a ^ 2 ≤ 1 := by rwa [add_comm]
  obtain ⟨hb1_0, hb1_1⟩ := mkMatrixTwo_sq_block_nonneg_and_le_one hb0 ha0 hcomm.symm hsum_le'
  rw [hcomm.symm.eq] at hb1_0 hb1_1
  let Uneg : Hn K 2 →L[ℂ] Hn K 2 := mkMatrixTwo 1 0 0 (-1)
  have hb1_conj : Uneg * mkMatrixTwo (b ^ 2) (a * b) (a * b) (1 - b ^ 2) * Uneg =
      mkMatrixTwo (b ^ 2) (-(a * b)) (-(a * b)) (1 - b ^ 2) := by simp [Uneg]
  have hUneg_star : star Uneg = Uneg := by simp [Uneg]
  have hb1_0' : 0 ≤ mkMatrixTwo (b ^ 2) (-(a * b)) (-(a * b)) (1 - b ^ 2) := by
    rw [← hb1_conj, ContinuousLinearMap.nonneg_iff_isPositive]
    have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp hb1_0).conj_adjoint Uneg
    rwa [← ContinuousLinearMap.star_eq_adjoint, hUneg_star, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def] at hp
  have hb1_1' : mkMatrixTwo (b ^ 2) (-(a * b)) (-(a * b)) (1 - b ^ 2) ≤ 1 := by
    rw [← sub_nonneg]
    have hUneg_sq : Uneg * Uneg = 1 := by simp [Uneg]
    have hsub : 1 - mkMatrixTwo (b ^ 2) (-(a * b)) (-(a * b)) (1 - b ^ 2) =
        Uneg * (1 - mkMatrixTwo (b ^ 2) (a * b) (a * b) (1 - b ^ 2)) * Uneg := by
      rw [mul_sub, sub_mul, mul_one, hUneg_sq, hb1_conj]
    rw [hsub, ContinuousLinearMap.nonneg_iff_isPositive]
    have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hb1_1)).conj_adjoint
      Uneg
    rwa [← ContinuousLinearMap.star_eq_adjoint, hUneg_star, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def] at hp
  refine ⟨ha_mem, hb_mem, ?_⟩
  rw [isAbsolutelyCompatible_iff]
  refine ⟨ha1_0, ha1_1, hb1_0', hb1_1', ?_⟩
  set A₁ := mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2)
  set B₁ := mkMatrixTwo (b ^ 2) (-(a * b)) (-(a * b)) (1 - b ^ 2)
  have hdiff_sa : IsSelfAdjoint (A₁ - B₁) := by
    simp [IsSelfAdjoint, A₁, B₁, ha_sa.star_eq, hb_sa.star_eq, hcomm.symm.eq]
  have hsum_sa : IsSelfAdjoint (1 - A₁ - B₁) := by
    simp [IsSelfAdjoint, A₁, B₁, ha_sa.star_eq, hb_sa.star_eq, hcomm.symm.eq]
  have habs_diff : CFC.abs (A₁ - B₁) = diagTwoHom (a ^ 2 + b ^ 2) := by
    rw [CFC.abs]
    refine CFC.sqrt_unique ?_
      (diagTwoHom_nonneg_iff.mpr (add_nonneg (CStarAlgebra.pow_nonneg a 2 ha0)
        (CStarAlgebra.pow_nonneg b 2 hb0)))
    rw [hdiff_sa.star_eq, ← diagTwoHom_mul, diagTwoHom_eq_mkMatrixTwo]
    dsimp only [A₁, B₁]
    rw [← mkMatrixTwo_sub, mkMatrixTwo_mul, mkMatrixTwo_inj]
    have hc_ab_ab : a * b * (a * b) = a ^ 2 * b ^ 2 := by
      calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
        _ = a * (a * b) * b := by rw [← hcomm.eq]
        _ = a ^ 2 * b ^ 2 := by simp only [sq, mul_assoc]
    have hc_diff_ab : (a * b) * (a ^ 2 - b ^ 2) = (a ^ 2 - b ^ 2) * (a * b) :=
      (((Commute.refl a).pow_left 2).mul_right (hcomm.pow_left 2) |>.sub_left
        ((hcomm.symm.pow_left 2).mul_right ((Commute.refl b).pow_left 2))).symm.eq
    have hc2 : b ^ 2 * a ^ 2 = a ^ 2 * b ^ 2 := ((hcomm.pow_left 2).pow_right 2).symm.eq
    refine ⟨?_, ?_, ?_, ?_⟩
    · symm; simp only [sub_neg_eq_add]
      calc (a ^ 2 - b ^ 2) * (a ^ 2 - b ^ 2) + (a * b + a * b) * (a * b + a * b)
          = a ^ 2 * a ^ 2 - a ^ 2 * b ^ 2 - b ^ 2 * a ^ 2 + b ^ 2 * b ^ 2 +
              (4 : ℕ) • (a * b * (a * b)) := by noncomm_ring
        _ = a ^ 2 * a ^ 2 + a ^ 2 * b ^ 2 + b ^ 2 * a ^ 2 + b ^ 2 * b ^ 2 := by
              rw [hc_ab_ab, hc2]; abel_nf
        _ = (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) := by noncomm_ring
    · have h2 : (a ^ 2 - b ^ 2) * (a * b + a * b) = (a * b + a * b) * (a ^ 2 - b ^ 2) := by
        rw [mul_add, add_mul, hc_diff_ab]
      rw [sub_neg_eq_add, show 1 - a ^ 2 - (1 - b ^ 2) = -(a ^ 2 - b ^ 2) by abel,
        mul_neg, h2, add_neg_cancel]
    · have h2 : (a ^ 2 - b ^ 2) * (a * b + a * b) = (a * b + a * b) * (a ^ 2 - b ^ 2) := by
        rw [mul_add, add_mul, hc_diff_ab]
      rw [sub_neg_eq_add, show 1 - a ^ 2 - (1 - b ^ 2) = -(a ^ 2 - b ^ 2) by abel,
        neg_mul, h2, add_neg_cancel]
    · symm; rw [sub_neg_eq_add, show 1 - a ^ 2 - (1 - b ^ 2) = b ^ 2 - a ^ 2 by abel]
      calc (a * b + a * b) * (a * b + a * b) + (b ^ 2 - a ^ 2) * (b ^ 2 - a ^ 2)
          = (4 : ℕ) • (a * b * (a * b)) + b ^ 2 * b ^ 2 - b ^ 2 * a ^ 2 - a ^ 2 * b ^ 2 +
              a ^ 2 * a ^ 2 := by noncomm_ring
        _ = a ^ 2 * a ^ 2 + a ^ 2 * b ^ 2 + b ^ 2 * a ^ 2 + b ^ 2 * b ^ 2 := by
              rw [hc_ab_ab, hc2]; abel_nf
        _ = (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) := by noncomm_ring
  have habs_sum : CFC.abs (1 - A₁ - B₁) = diagTwoHom (1 - (a ^ 2 + b ^ 2)) := by
    rw [CFC.abs]
    refine CFC.sqrt_unique ?_ (diagTwoHom_nonneg_iff.mpr (sub_nonneg.mpr hsum_le))
    rw [hsum_sa.star_eq, ← diagTwoHom_mul, diagTwoHom_eq_mkMatrixTwo]
    dsimp only [A₁, B₁]
    rw [← mkMatrixTwo_one, ← mkMatrixTwo_sub, ← mkMatrixTwo_sub, mkMatrixTwo_mul, mkMatrixTwo_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [zero_sub]
        noncomm_ring
  rw [habs_diff, habs_sum, ← diagTwoHom_add, add_sub_cancel, diagTwoHom_one]

private lemma isStrict_mkMatrixTwo_sq_signed {M : VonNeumannAlgebra K} {a b : K →L[ℂ] K}
    {s : ℝ} (hs : s * s = 1) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha_strict : IsStrict M a) (hbM : b ∈ M) (hcomm : Commute a b)
    (hsum_le : a ^ 2 + b ^ 2 ≤ 1) (hsum_strict : IsStrict M (a ^ 2 + b ^ 2)) :
    IsStrict (M.matrixVNA 2) (mkMatrixTwo (a ^ 2) (s • (a * b)) (s • (a * b)) (1 - a ^ 2)) := by
  set A₁ : Hn K 2 →L[ℂ] Hn K 2 := mkMatrixTwo (a ^ 2) (s • (a * b)) (s • (a * b)) (1 - a ^ 2)
  have haM : a ∈ M := ha_strict.mem
  have hA₁M : A₁ ∈ M.matrixVNA 2 := by
    rw [mkMatrixTwo_mem_matrixVNA_iff, sq, ← Complex.coe_smul]
    exact ⟨mul_mem haM haM, Subalgebra.smul_mem M.toSubalgebra (mul_mem haM hbM) (s : ℂ),
      Subalgebra.smul_mem M.toSubalgebra (mul_mem haM hbM) (s : ℂ),
      sub_mem (one_mem M) (mul_mem haM haM)⟩
  obtain ⟨hpos0, hle0⟩ := mkMatrixTwo_sq_block_nonneg_and_le_one ha0 hb0 hcomm hsum_le
  have hA₁_0 : 0 ≤ A₁ := by
    let U : Hn K 2 →L[ℂ] Hn K 2 := mkMatrixTwo 1 0 0 (s • 1)
    have hU_star : star U = U := by
      simp [U, star_smul, star_trivial]
    have hconj : U * mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2) * U = A₁ := by
      simp only [U, A₁, mkMatrixTwo_mul, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
        mul_smul_comm, smul_mul_assoc, smul_smul, hs, one_smul]
    rw [← hconj, ContinuousLinearMap.nonneg_iff_isPositive]
    have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos0).conj_adjoint U
    rwa [← ContinuousLinearMap.star_eq_adjoint, hU_star, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def] at hp
  have hA₁_1 : A₁ ≤ 1 := by
    let U : Hn K 2 →L[ℂ] Hn K 2 := mkMatrixTwo 1 0 0 (s • 1)
    have hU_star : star U = U := by simp [U, star_smul, star_trivial]
    have hU_sq : U * U = 1 := by
      simp [U, smul_smul, hs]
    have hconj : U * mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2) * U = A₁ := by
      simp only [U, A₁, mkMatrixTwo_mul, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
        mul_smul_comm, smul_mul_assoc, smul_smul, hs, one_smul]
    rw [← sub_nonneg, show (1 : Hn K 2 →L[ℂ] Hn K 2) - A₁ =
        U * (1 - mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2)) * U by
      rw [mul_sub, sub_mul, mul_one, hU_sq, hconj], ContinuousLinearMap.nonneg_iff_isPositive]
    have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hle0)).conj_adjoint U
    rwa [← ContinuousLinearMap.star_eq_adjoint, hU_star, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def] at hp
  have ha_sa : IsSelfAdjoint a := ha0.isSelfAdjoint
  have hb_sa : IsSelfAdjoint b := hb0.isSelfAdjoint
  have ha2_strict : IsStrict M (a ^ 2) :=
    (isStrict_sq_iff haM ha0 (ha_strict.le_one ha0)).mpr ha_strict
  obtain ⟨_, hker_a2, _⟩ :=
    (isStrict_iff_ker_eq_bot_of_nonneg ha2_strict.mem (CStarAlgebra.pow_nonneg a 2 ha0)).mp
      ha2_strict
  obtain ⟨_, _, hker_1_sum⟩ :=
    (isStrict_iff_ker_eq_bot_of_nonneg hsum_strict.mem
      (add_nonneg (CStarAlgebra.pow_nonneg a 2 ha0) (CStarAlgebra.pow_nonneg b 2 hb0))).mp
      hsum_strict
  have hrem_nn : 0 ≤ (1 : K →L[ℂ] K) - (a ^ 2 + b ^ 2) := sub_nonneg.mpr hsum_le
  have hdiag_nn (d : K →L[ℂ] K) (hd : 0 ≤ d) :
      0 ≤ mkMatrixTwo d 0 0 0 ∧ 0 ≤ mkMatrixTwo (0 : K →L[ℂ] K) 0 0 d := by
    have hd_sa : IsSelfAdjoint d := hd.isSelfAdjoint
    have hd_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp hd
    refine ⟨?_, ?_⟩ <;>
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    · refine ⟨by simp [IsSelfAdjoint, hd_sa.star_eq], fun w ↦ ?_⟩
      simp only [ContinuousLinearMap.reApplyInnerSelf, PiLp.inner_apply, Fin.sum_univ_two,
        Fin.isValue, mkMatrixTwo_apply_zero, mkMatrixTwo_apply_one, zero_apply, add_zero,
        inner_zero_left]
      exact hd_pos.re_inner_nonneg_left (w 0)
    · refine ⟨by simp [IsSelfAdjoint, hd_sa.star_eq], fun w ↦ ?_⟩
      simp only [ContinuousLinearMap.reApplyInnerSelf, PiLp.inner_apply, Fin.sum_univ_two,
        Fin.isValue, mkMatrixTwo_apply_zero, mkMatrixTwo_apply_one, zero_apply, zero_add,
        inner_zero_left]
      exact hd_pos.re_inner_nonneg_left (w 1)
  have hD_zero {S D : Hn K 2 →L[ℂ] Hn K 2} (hS : 0 ≤ S) (hD : 0 ≤ D) {w : Hn K 2}
      (hSD : (S + D) w = 0) : D w = 0 := by
    have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hS).inner_nonneg_left w
    have h2 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hD).inner_nonneg_left w
    have hD_inner : ⟪D w, w⟫_ℂ = 0 := le_antisymm (calc
      ⟪D w, w⟫_ℂ ≤ ⟪S w, w⟫_ℂ + ⟪D w, w⟫_ℂ := le_add_of_nonneg_left h1
      _ = ⟪(S + D) w, w⟫_ℂ := by rw [add_apply, inner_add_left]
      _ = 0 := by rw [hSD, inner_zero_left]) h2
    exact (apply_eq_zero_iff_inner_eq_zero hD).mpr hD_inner
  rw [isStrict_iff_ker_eq_bot_of_nonneg hA₁M hA₁_0]
  refine ⟨hA₁_1, (Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_,
    (Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_⟩
  · set S := mkMatrixTwo (a ^ 2) (s • (a * b)) (s • (a * b)) (b ^ 2)
    set D := mkMatrixTwo (0 : K →L[ℂ] K) 0 0 ((1 : K →L[ℂ] K) - (a ^ 2 + b ^ 2))
    have hS_eq : star (mkMatrixTwo a (s • b) 0 0) * mkMatrixTwo a (s • b) 0 0 = S := by
      simp [S, sq, ha_sa.star_eq, hb_sa.star_eq, star_smul, star_trivial, hcomm.symm.eq,
        smul_smul, hs]
    have hsplit : S + D = A₁ := by
      rw [← mkMatrixTwo_add]; congr 1 <;> [simp; simp; simp; abel]
    have hDw : D w = 0 :=
      hD_zero (hS_eq ▸ star_mul_self_nonneg _) (hdiag_nn _ hrem_nn).2 (hsplit ▸ hw)
    have hw1_0 : ((1 : K →L[ℂ] K) - (a ^ 2 + b ^ 2)) (w 1) = 0 := by
      simpa [D] using congrArg (fun v : Hn K 2 ↦ v 1) hDw
    have hw1 : w 1 = 0 := (Submodule.eq_bot_iff _).mp hker_1_sum (w 1) hw1_0
    have hw0_0 : (a ^ 2) (w 0) = 0 := by
      have h0 := congrArg (fun v : Hn K 2 ↦ v 0) hw
      simpa [A₁, hw1] using h0
    have hw0 : w 0 = 0 := (Submodule.eq_bot_iff _).mp hker_a2 (w 0) hw0_0
    ext i; fin_cases i <;> assumption
  · set S' := mkMatrixTwo (b ^ 2) (-(s • (a * b))) (-(s • (a * b))) (a ^ 2)
    set D' := mkMatrixTwo ((1 : K →L[ℂ] K) - (a ^ 2 + b ^ 2)) 0 0 0
    have hS'_eq : star (mkMatrixTwo b (-(s • a)) 0 0) * mkMatrixTwo b (-(s • a)) 0 0 = S' := by
      simp [S', sq, ha_sa.star_eq, hb_sa.star_eq, star_smul, star_trivial, hcomm.symm.eq,
        smul_smul, hs]
    have hsplit : S' + D' = 1 - A₁ := by
      rw [← mkMatrixTwo_one, ← mkMatrixTwo_sub, ← mkMatrixTwo_add]
      congr 1 <;> [abel; simp; simp; simp]
    have hDw : D' w = 0 :=
      hD_zero (hS'_eq ▸ star_mul_self_nonneg _) (hdiag_nn _ hrem_nn).1 (hsplit ▸ hw)
    have hw0_0 : ((1 : K →L[ℂ] K) - (a ^ 2 + b ^ 2)) (w 0) = 0 := by
      simpa [D'] using congrArg (fun v : Hn K 2 ↦ v 0) hDw
    have hw0 : w 0 = 0 := (Submodule.eq_bot_iff _).mp hker_1_sum (w 0) hw0_0
    have hw1_0 : (a ^ 2) (w 1) = 0 := by
      have h1 : (1 - A₁) w 1 = 0 := congrArg (fun v : Hn K 2 ↦ v 1) hw
      simpa [A₁, hw0] using h1
    have hw1 : w 1 = 0 := (Submodule.eq_bot_iff _).mp hker_a2 (w 1) hw1_0
    ext i; fin_cases i <;> assumption

/-- **Theorem 1.1 (strict form).** If $a, b \in [0, 1]_{\mathcal{M}}$ are strict and
commuting with $a^2 + b^2 \le 1$ strict in $\mathcal{M}$, then
$a_1 = \begin{bmatrix} a^2 & a b \\ a b & 1 - a^2 \end{bmatrix}$ and
$b_1 = \begin{bmatrix} b^2 & -a b \\ -a b & 1 - b^2 \end{bmatrix}$ are strict in
$M_2(\mathcal{M})$ and absolutely compatible. -/
theorem isStrict_and_isAbsolutelyCompatible_mkMatrixTwo_sq {M : VonNeumannAlgebra K}
    {a b : K →L[ℂ] K} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha_strict : IsStrict M a) (hb_strict : IsStrict M b) (hcomm : Commute a b)
    (hsum_le : a ^ 2 + b ^ 2 ≤ 1) (hsum_strict : IsStrict M (a ^ 2 + b ^ 2)) :
    mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2) ∈ M.matrixVNA 2 ∧
    mkMatrixTwo (b ^ 2) (-(a * b)) (-(a * b)) (1 - b ^ 2) ∈ M.matrixVNA 2 ∧
    IsStrict (M.matrixVNA 2) (mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2)) ∧
    IsStrict (M.matrixVNA 2) (mkMatrixTwo (b ^ 2) (-(a * b)) (-(a * b)) (1 - b ^ 2)) ∧
    IsAbsolutelyCompatible
      (mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2))
      (mkMatrixTwo (b ^ 2) (-(a * b)) (-(a * b)) (1 - b ^ 2)) := by
  obtain ⟨ha_mem, hb_mem, hab⟩ :=
    isAbsolutelyCompatible_mkMatrixTwo_sq ha_strict.mem hb_strict.mem ha0 hb0 hcomm hsum_le
  have ha₁_strict : IsStrict (M.matrixVNA 2)
      (mkMatrixTwo (a ^ 2) (a * b) (a * b) (1 - a ^ 2)) := by
    simpa only [one_smul] using
      isStrict_mkMatrixTwo_sq_signed (s := (1 : ℝ)) (by norm_num) ha0 hb0 ha_strict
        hb_strict.mem hcomm hsum_le hsum_strict
  have hb₁_strict : IsStrict (M.matrixVNA 2)
      (mkMatrixTwo (b ^ 2) (-(a * b)) (-(a * b)) (1 - b ^ 2)) := by
    simpa only [neg_one_smul, hcomm.symm.eq] using
      isStrict_mkMatrixTwo_sq_signed (s := (-1 : ℝ)) (by norm_num) hb0 ha0 hb_strict
        ha_strict.mem hcomm.symm (by rwa [add_comm]) (by rwa [add_comm])
  exact ⟨ha_mem, hb_mem, ha₁_strict, hb₁_strict, hab⟩

end TheoremOne

section HalvingEquivalences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `star u * u = p` for a `*`-projection `p`, then `u * p = u`. -/
theorem mul_proj_of_star_mul_self_eq {p u : H →L[ℂ] H} (hp : IsStarProjection p)
    (hu_init : star u * u = p) : u * p = u := by
  have h : star (u * (1 - p)) * (u * (1 - p)) = 0 := by
    simp only [star_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq, mul_assoc]
    rw [← mul_assoc (star u), hu_init, mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self,
      mul_zero]
  have hn := CStarRing.norm_star_mul_self (x := u * (1 - p))
  rw [h, norm_zero, ← sq] at hn
  exact (sub_eq_zero.mp
    (by simpa [mul_sub] using norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm))).symm

/-- If `u * star u = 1 - p` for a `*`-projection `p`, then `(1 - p) * u = u`. -/
theorem one_sub_proj_mul_of_mul_star_self_eq {p u : H →L[ℂ] H} (hp : IsStarProjection p)
    (hu_fin : u * star u = 1 - p) : (1 - p) * u = u := by
  have hq : IsStarProjection (1 - p) := hp.one_sub
  have hsu : star (star u * (1 - p)) = (1 - p) * u := by simp [star_mul, hq.isSelfAdjoint.star_eq]
  simpa [← hsu] using congrArg star
    (mul_proj_of_star_mul_self_eq hq (u := star u) (by simpa using hu_fin))

/-- If `u * star u = 1 - p` for a `*`-projection `p`, then `p * u = 0`. -/
theorem proj_mul_eq_zero_of_mul_star_self_eq {p u : H →L[ℂ] H} (hp : IsStarProjection p)
    (hu_fin : u * star u = 1 - p) : p * u = 0 := by
  have h := one_sub_proj_mul_of_mul_star_self_eq hp hu_fin
  rwa [sub_mul, one_mul, sub_eq_self] at h

/-- **Spatial equivalence of halved corners.** If `p` is a `*`-projection on `H` and
`u : H →L[ℂ] H` satisfies `star u * u = p` and `u * star u = 1 - p`, then `u` restricts to a
linear isometric equivalence `cornerSubspace p ≃ₗᵢ[ℂ] cornerSubspace (1 - p)`. -/
noncomputable def halvingRangeEquiv {p u : H →L[ℂ] H} (hp : IsStarProjection p)
    (hu_init : star u * u = p) (hu_fin : u * star u = 1 - p) :
    cornerSubspace p ≃ₗᵢ[ℂ] cornerSubspace (1 - p) where
  toFun x := ⟨u x.1, mem_cornerSubspace_iff.mpr <|
    DFunLike.congr_fun (one_sub_proj_mul_of_mul_star_self_eq hp hu_fin) x.1⟩
  invFun y := ⟨star u y.1, mem_cornerSubspace_iff.mpr <| by
    have hsu : p * star u = star u := by
      simpa [star_mul, hp.isSelfAdjoint.star_eq] using
        congrArg star (mul_proj_of_star_mul_self_eq hp hu_init)
    exact DFunLike.congr_fun hsu y.1⟩
  map_add' x y := Subtype.ext (map_add u x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul u c x.1)
  left_inv x := Subtype.ext <| by
    change (star u * u) x.1 = x.1
    rw [hu_init, mem_cornerSubspace_iff.mp x.2]
  right_inv y := Subtype.ext <| by
    change (u * star u) y.1 = y.1
    rw [hu_fin, mem_cornerSubspace_iff.mp y.2]
  norm_map' x := by
    change ‖u x.1‖ = ‖x.1‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    change RCLike.re ⟪(star u * u) x.1, x.1⟫_ℂ = _
    rw [hu_init, mem_cornerSubspace_iff.mp x.2]

/-- Ambient coercion of `halvingRangeEquiv`. -/
@[simp, grind =] theorem halvingRangeEquiv_apply_coe {p u : H →L[ℂ] H} (hp : IsStarProjection p)
    (hu_init : star u * u = p) (hu_fin : u * star u = 1 - p) (x : cornerSubspace p) :
    (halvingRangeEquiv hp hu_init hu_fin x : H) = u x.1 := by rfl

/-- Ambient coercion of `(halvingRangeEquiv _ _ _).symm`. -/
@[simp, grind =] theorem halvingRangeEquiv_symm_apply_coe {p u : H →L[ℂ] H}
    (hp : IsStarProjection p) (hu_init : star u * u = p) (hu_fin : u * star u = 1 - p)
    (y : cornerSubspace (1 - p)) :
    ((halvingRangeEquiv hp hu_init hu_fin).symm y : H) = star u y.1 := by rfl

/-- **Halving Hilbert-sum decomposition `Hn (cornerSubspace p) 2 ≃ₗᵢ[ℂ] H`.** Given a
`*`-projection `p` and a partial isometry `u` with `star u * u = p` and `u * star u = 1 - p`, the
map `(w₀, w₁) ↦ w₀ + u w₁` is a linear isometric equivalence from `Hn (cornerSubspace p) 2` onto
`H`. -/
noncomputable def halvingPiLpEquiv {p u : H →L[ℂ] H} (hp : IsStarProjection p)
    (hu_init : star u * u = p) (hu_fin : u * star u = 1 - p) :
    Hn (cornerSubspace p) 2 ≃ₗᵢ[ℂ] H where
  toFun w := (w 0 : H) + u (w 1 : H)
  invFun x := WithLp.toLp 2
    ![(cornerSubspace p).orthogonalProjectionOnto x,
      (cornerSubspace p).orthogonalProjectionOnto (star u x)]
  map_add' w v := by simp [map_add]; abel
  map_smul' c w := by simp [map_smul, smul_add]
  left_inv w := by
    have hpu0 : p * u = 0 := proj_mul_eq_zero_of_mul_star_self_eq hp hu_fin
    have hsup0 : star u * p = 0 := by
      simpa only [star_mul, hp.isSelfAdjoint.star_eq, star_zero] using congrArg star hpu0
    have hproj (z : H) : ((cornerSubspace p).orthogonalProjectionOnto z : H) = p z := by
      change (cornerSubspace p).starProjection z = p z
      rw [starProjection_cornerSubspace_eq hp]
    ext i; fin_cases i
    · have hpu_w : p (u (w 1 : H)) = 0 := DFunLike.congr_fun hpu0 (w 1 : H)
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [hproj, map_add, mem_cornerSubspace_iff.mp (w 0).2, hpu_w, add_zero]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hproj, map_add, map_add]
      have h0 : star u (w 0 : H) = 0 := by
        calc star u (w 0 : H) = star u (p (w 0 : H)) := by rw [mem_cornerSubspace_iff.mp (w 0).2]
          _ = (star u * p) (w 0 : H) := rfl
          _ = 0 := DFunLike.congr_fun hsup0 (w 0 : H)
      have h1 : star u (u (w 1 : H)) = (w 1 : H) := by
        change (star u * u) (w 1 : H) = (w 1 : H)
        rw [hu_init, mem_cornerSubspace_iff.mp (w 1).2]
      rw [h0, h1, map_zero, zero_add, mem_cornerSubspace_iff.mp (w 1).2]
  right_inv x := by
    have hproj (z : H) : ((cornerSubspace p).orthogonalProjectionOnto z : H) = p z := by
      change (cornerSubspace p).starProjection z = p z
      rw [starProjection_cornerSubspace_eq hp]
    have hsu : p * star u = star u := by
      simpa [star_mul, hp.isSelfAdjoint.star_eq] using
        congrArg star (mul_proj_of_star_mul_self_eq hp hu_init)
    have hsu_x : p (star u x) = star u x := DFunLike.congr_fun hsu x
    change ((cornerSubspace p).orthogonalProjectionOnto x : H) +
      u ((cornerSubspace p).orthogonalProjectionOnto (star u x) : H) = x
    rw [hproj, hproj, hsu_x]
    change p x + (u * star u) x = x
    rw [hu_fin, ← add_apply, add_sub_cancel, one_apply_eq_self]
  norm_map' w := by
    change ‖(w 0 : H) + u (w 1 : H)‖ = ‖w‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have horth : ⟪(w 0 : H), u (w 1 : H)⟫_ℂ = 0 := by
      have hpu_w : p (u (w 1 : H)) = 0 :=
        DFunLike.congr_fun (proj_mul_eq_zero_of_mul_star_self_eq hp hu_fin) (w 1 : H)
      rw [← mem_cornerSubspace_iff.mp (w 0).2, ← ContinuousLinearMap.adjoint_inner_right,
        hp.isSelfAdjoint.adjoint_eq, hpu_w, inner_zero_right]
    have hnorm_u : ‖u (w 1 : H)‖ ^ 2 = ‖w 1‖ ^ 2 := by
      have hR : ‖u (w 1 : H)‖ ^ 2 = ‖(w 1 : H)‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        change RCLike.re ⟪(star u * u) (w 1 : H), (w 1 : H)⟫_ℂ = _
        rw [hu_init, mem_cornerSubspace_iff.mp (w 1).2]
      exact hR
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (w 0 : H) (u (w 1 : H)) horth
    simp only [← sq] at hadd
    rw [hadd, show ‖(w 0 : H)‖ = ‖w 0‖ from rfl, hnorm_u, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

/-- Evaluation of `halvingPiLpEquiv` on a direct-sum vector. -/
@[simp, grind =] theorem halvingPiLpEquiv_apply {p u : H →L[ℂ] H} (hp : IsStarProjection p)
    (hu_init : star u * u = p) (hu_fin : u * star u = 1 - p) (w : Hn (cornerSubspace p) 2) :
    halvingPiLpEquiv hp hu_init hu_fin w = (w 0 : H) + u (w 1 : H) := by rfl

/-- Zeroth coordinate of `(halvingPiLpEquiv _ _ _).symm x`. -/
@[simp, grind =] theorem halvingPiLpEquiv_symm_apply_zero {p u : H →L[ℂ] H}
    (hp : IsStarProjection p) (hu_init : star u * u = p) (hu_fin : u * star u = 1 - p) (x : H) :
    (halvingPiLpEquiv hp hu_init hu_fin).symm x 0 =
      (cornerSubspace p).orthogonalProjectionOnto x := by rfl

/-- First coordinate of `(halvingPiLpEquiv _ _ _).symm x`. -/
@[simp, grind =] theorem halvingPiLpEquiv_symm_apply_one {p u : H →L[ℂ] H}
    (hp : IsStarProjection p) (hu_init : star u * u = p) (hu_fin : u * star u = 1 - p) (x : H) :
    (halvingPiLpEquiv hp hu_init hu_fin).symm x 1 =
      (cornerSubspace p).orthogonalProjectionOnto (star u x) := by rfl

/-- **Block conjugation formula (`Hn (cornerSubspace p) 2 → H`).** Conjugating
`mkMatrixTwo x₀₀ x₀₁ x₁₀ x₁₁` by `halvingPiLpEquiv` yields
`liftCornerOp p x₀₀ + liftCornerOp p x₀₁ * star u + u * liftCornerOp p x₁₀ +`
`u * liftCornerOp p x₁₁ * star u`. -/
theorem conj_halvingPiLpEquiv {p u : H →L[ℂ] H} (hp : IsStarProjection p)
    (hu_init : star u * u = p) (hu_fin : u * star u = 1 - p)
    (x₀₀ x₀₁ x₁₀ x₁₁ : cornerSubspace p →L[ℂ] cornerSubspace p) :
    (halvingPiLpEquiv hp hu_init hu_fin).conjStarAlgEquiv (mkMatrixTwo x₀₀ x₀₁ x₁₀ x₁₁) =
      liftCornerOp p x₀₀ + liftCornerOp p x₀₁ * star u +
        u * liftCornerOp p x₁₀ + u * liftCornerOp p x₁₁ * star u := by
  ext ξ
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, halvingPiLpEquiv_apply,
    mkMatrixTwo_apply_zero, mkMatrixTwo_apply_one, halvingPiLpEquiv_symm_apply_zero,
    halvingPiLpEquiv_symm_apply_one, liftCornerOp_apply, Submodule.coe_add, map_add, add_apply,
    mul_apply_eq_comp]
  abel

/-- **Symmetric block conjugation formula (`H → Hn (cornerSubspace p) 2`).** Conjugating an
operator `a : H →L[ℂ] H` by `(halvingPiLpEquiv hp hu_init hu_fin).symm` expresses it as the
$2 \times 2$ block operator of compressions to `cornerSubspace p`. -/
theorem conj_halvingPiLpEquiv_symm {p u : H →L[ℂ] H} (hp : IsStarProjection p)
    (hu_init : star u * u = p) (hu_fin : u * star u = 1 - p) (a : H →L[ℂ] H) :
    (halvingPiLpEquiv hp hu_init hu_fin).symm.conjStarAlgEquiv a =
      mkMatrixTwo (compressOp p a) (compressOp p (a * u))
        (compressOp p (star u * a)) (compressOp p (star u * a * u)) := by
  ext w i
  fin_cases i <;>
    simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
      map_add, mul_apply_eq_comp]

/-- Spatial conjugation of `M` by `(halvingPiLpEquiv hp hu_init hu_fin).symm` equals the
$2 \times 2$ matrix von Neumann algebra `(cornerVonNeumannAlgebra M hpM hp).matrixVNA 2`. -/
theorem mapLinearIsometryEquiv_halvingPiLpEquiv_symm {M : VonNeumannAlgebra H}
    {p u : H →L[ℂ] H} (hpM : p ∈ M) (hp : IsStarProjection p) (huM : u ∈ M)
    (hu_init : star u * u = p) (hu_fin : u * star u = 1 - p) :
    M.mapLinearIsometryEquiv (halvingPiLpEquiv hp hu_init hu_fin).symm =
      (cornerVonNeumannAlgebra M hpM hp).matrixVNA 2 := by
  ext T
  rw [mem_mapLinearIsometryEquiv_iff]
  have hsymm : (halvingPiLpEquiv hp hu_init hu_fin).symm.conjStarAlgEquiv.symm =
      (halvingPiLpEquiv hp hu_init hu_fin).conjStarAlgEquiv := by
    rw [LinearIsometryEquiv.symm_conjStarAlgEquiv, LinearIsometryEquiv.symm_symm]
  rw [hsymm]
  refine ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
  · have hconj := conj_halvingPiLpEquiv_symm hp hu_init hu_fin
      ((halvingPiLpEquiv hp hu_init hu_fin).conjStarAlgEquiv T)
    rw [← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply] at hconj
    rw [hconj, mkMatrixTwo_mem_matrixVNA_iff]
    exact ⟨compressOp_mem_cornerVonNeumannAlgebra hpM hp hT,
      compressOp_mem_cornerVonNeumannAlgebra hpM hp (mul_mem hT huM),
      compressOp_mem_cornerVonNeumannAlgebra hpM hp (mul_mem (star_mem huM) hT),
      compressOp_mem_cornerVonNeumannAlgebra hpM hp (mul_mem (mul_mem (star_mem huM) hT) huM)⟩
  · rw [mem_matrixVNA_iff] at hT
    rw [eq_mkMatrixTwo_piLpEntry T, conj_halvingPiLpEquiv]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact (mem_cornerVonNeumannAlgebra_iff).mp (hT 0 0)
    · exact mul_mem ((mem_cornerVonNeumannAlgebra_iff).mp (hT 0 1)) (star_mem huM)
    · exact mul_mem huM ((mem_cornerVonNeumannAlgebra_iff).mp (hT 1 0))
    · exact mul_mem (mul_mem huM ((mem_cornerVonNeumannAlgebra_iff).mp (hT 1 1)))
        (star_mem huM)

end HalvingEquivalences

end Papers.arxiv_2110_13108
