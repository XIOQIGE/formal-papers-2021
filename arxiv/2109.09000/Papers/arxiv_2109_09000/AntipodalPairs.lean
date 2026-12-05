module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Bárány, Jozsef Solymosi, "Smaller
   Gershgorin disks for multiple eigenvalues for complex matrices", arXiv:2109.09000,
   https://arxiv.org/abs/2109.09000. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds
import Papers.arxiv_2109_09000.ShiftedGershgorin

/-!
# Almost-Orthogonal Antipodal Point Pairs in Euclidean Space

This module formalizes Section 4 (`\label{sec:example}`) of Imre Bárány and József Solymosi,
*Smaller Gershgorin disks for multiple eigenvalues for complex matrices* (`arXiv:2109.09000`,
`Gersh2022Oct.tex`), applying the row-shifted Gershgorin rank bound
to bound the maximum number of perturbed cross-polytope vertex pairs in `EuclideanSpace ℝ (Fin d)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2109_09000`:

- **Standard cross-polytope (`ℓ₁`-ball) vertex pairs `± e_i`**:
  - `single_antipodal_pairs_zero_deviation`.
- **Upper bounds on perturbed antipodal point pairs**:
  - `card_antipodal_pairs_le_add_two` (exact antipodal squared distance `4` under
    `ε < 2 / (3 * d + 5)`).
  - `card_relaxed_antipodal_pairs_le_add_two` (relaxed antipodal squared distance
    `|‖p_i - q_i‖ ^ 2 - 4| ≤ ε` under `ε < 2 / (3 * d + 6)`).
- **Hadamard projection sharpness construction and Sylvester witnesses**:
  - `hadamardProjPos`, `hadamardProjPos_def`, `hadamardProjPos_apply`,
    `hadamardProjNeg`, `hadamardProjNeg_def`, `hadamardProjNeg_apply`.
  - `norm_hadamardProjPos_sq`, `norm_hadamardProjPos_sub_hadamardProjNeg_sq`,
    `dist_hadamardProjPos_hadamardProjNeg`, `abs_inner_hadamardProjPos_le`,
    `abs_norm_hadamardProjPos_sub_hadamardProjPos_sq_sub_two_le`,
    `abs_norm_hadamardProjPos_sub_hadamardProjNeg_sq_sub_two_le`,
    `abs_norm_hadamardProjNeg_sub_hadamardProjNeg_sq_sub_two_le`,
    `hadamardProj_antipodal_pairs_bounds`.
  - `exists_four_antipodal_pairs_fin_two`, `exists_isHadamard_ge`,
    `exists_add_two_antipodal_pairs_of_pos`.

## Source correspondence

- `Gersh2022Oct.tex` (`arXiv:2109.09000`), Section 4
  (`\label{sec:example}`):
  - Standard cross-polytope vertices `± e_i` with antipodal distance `2` and non-antipodal distance
    `√2` (lines 272–275): `single_antipodal_pairs_zero_deviation`.
  - Perturbed cross-polytope cardinality bound `\label{Octahedron}` (lines 278–291):
    `card_antipodal_pairs_le_add_two`.
  - Hadamard projection construction achieving `d + 2` antipodal pairs with non-antipodal squared
    distances in `[2 - 4 / d, 2 + 4 / d]` (lines 294–295), instantiated via
    `Matrix.sylvesterMatrix`: `hadamardProjPos`, `hadamardProjNeg`,
    `norm_hadamardProjPos_sub_hadamardProjNeg_sq`, `dist_hadamardProjPos_hadamardProjNeg`,
    `abs_norm_hadamardProjPos_sub_hadamardProjPos_sq_sub_two_le`,
    `abs_norm_hadamardProjPos_sub_hadamardProjNeg_sq_sub_two_le`,
    `abs_norm_hadamardProjNeg_sub_hadamardProjNeg_sq_sub_two_le`,
    `hadamardProj_antipodal_pairs_bounds`, `exists_four_antipodal_pairs_fin_two`,
    `exists_isHadamard_ge`, `exists_add_two_antipodal_pairs_of_pos`.
  - Relaxed antipodal distance bound under `|‖p_i - q_i‖ ^ 2 - 4| ≤ ε` and `ε < 2 / (3 * d + 6)`
    (line 297): `card_relaxed_antipodal_pairs_le_add_two`.
-/

public section

namespace Papers.arxiv_2109_09000

open Matrix

/-! ### Standard Cross-Polytope (`ℓ₁`-Ball) Vertices `± e_i` -/

section CrossPolytope

private lemma norm_single_sub_neg_single_sq (d : ℕ) (i : Fin d) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) -
        (-EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = 4 := by
  have hn : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i
  rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat, hn, mul_one]
  norm_num

private lemma dist_single_neg_single (d : ℕ) (i : Fin d) :
    dist (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))
      (-EuclideanSpace.single i (1 : ℝ)) = 2 := by
  have hn : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat, hn, mul_one]

private lemma norm_single_sub_single_sq {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) -
        EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
  have ho := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)
  rw [norm_sub_sq_real, ho.1 i, ho.1 j, ho.2 hij]
  norm_num

private lemma norm_single_sub_neg_single_sq_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) -
        (-EuclideanSpace.single j (1 : ℝ))‖ ^ 2 = 2 := by
  have ho := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)
  rw [norm_sub_sq_real, inner_neg_right, norm_neg, ho.1 i, ho.1 j, ho.2 hij]
  norm_num

private lemma norm_neg_single_sub_neg_single_sq {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ‖-(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) -
        (-EuclideanSpace.single j (1 : ℝ))‖ ^ 2 = 2 := by
  have heq : -(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) -
      (-EuclideanSpace.single j (1 : ℝ)) =
      -(EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) := by abel
  rw [heq, norm_neg, norm_single_sub_single_sq hij]

/-- The `d` standard cross-polytope vertex pairs `(e_i, -e_i)` in `EuclideanSpace ℝ (Fin d)` realize
`k = d` antipodal pairs at perturbation `ε = 0`: every antipodal pair has squared distance `4`
(distance `2`) and every non-antipodal pair has squared distance `2` (distance `√2`). -/
theorem single_antipodal_pairs_zero_deviation (d : ℕ) :
    let p : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let q : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ -EuclideanSpace.single i (1 : ℝ)
    (∀ i : Fin d, ‖p i - q i‖ ^ 2 = 4 ∧ dist (p i) (q i) = 2) ∧
      (∀ ⦃i j : Fin d⦄, i ≠ j →
        |‖p i - q j‖ ^ 2 - 2| ≤ 0 ∧ dist (p i) (q j) = Real.sqrt 2) ∧
      (∀ ⦃i j : Fin d⦄, i ≠ j →
        |‖p i - p j‖ ^ 2 - 2| ≤ 0 ∧ dist (p i) (p j) = Real.sqrt 2) ∧
      (∀ ⦃i j : Fin d⦄, i ≠ j →
        |‖q i - q j‖ ^ 2 - 2| ≤ 0 ∧ dist (q i) (q j) = Real.sqrt 2) := by
  refine ⟨fun i ↦ ⟨norm_single_sub_neg_single_sq d i, dist_single_neg_single d i⟩,
    fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsq := norm_single_sub_neg_single_sq_of_ne hij
    exact ⟨by rw [hsq]; simp, by rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq]⟩
  · have hsq := norm_single_sub_single_sq hij
    exact ⟨by rw [hsq]; simp, by rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq]⟩
  · have hsq := norm_neg_single_sub_neg_single_sq hij
    exact ⟨by rw [hsq]; simp, by rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq]⟩

end CrossPolytope

/-! ### Cardinality Bounds for Perturbed Antipodal Pairs via Shifted Gershgorin -/

section AntipodalBounds

private lemma card_pairs_le_add_two_of_diag_bound {d k : ℕ} {ε δ : ℝ}
    (p q : Fin k → EuclideanSpace ℝ (Fin d))
    (hantipodal : ∀ i : Fin k, 4 - δ ≤ ‖p i - q i‖ ^ 2)
    (hpq : ∀ ⦃i j : Fin k⦄, i ≠ j → |‖p i - q j‖ ^ 2 - 2| ≤ ε)
    (hpp : ∀ ⦃i j : Fin k⦄, i ≠ j → |‖p i - p j‖ ^ 2 - 2| ≤ ε)
    (hqq : ∀ ⦃i j : Fin k⦄, i ≠ j → |‖q i - q j‖ ^ 2 - 2| ≤ ε)
    (hbound : ((d : ℝ) + 1) * ((3 / 2 : ℝ) * ε) < 1 - (ε + δ / 2)) :
    k ≤ d + 2 := by
  by_contra hlt
  have hk : d + 3 ≤ k := by omega
  let emb : Fin (d + 3) → Fin k := Fin.castLE hk
  have hemb : Function.Injective emb := Fin.castLE_injective hk
  have h01 : emb ⟨0, by omega⟩ ≠ emb ⟨1, by omega⟩ :=
    hemb.ne (Fin.ne_of_val_ne (by simp))
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hqq h01)
  let p₀ : EuclideanSpace ℝ (Fin d) := p (emb 0)
  let p' : Fin (d + 2) → EuclideanSpace ℝ (Fin d) := fun i ↦ p (emb i.succ)
  let q' : Fin (d + 2) → EuclideanSpace ℝ (Fin d) := fun j ↦ q (emb j.succ)
  let P : Matrix (Fin (d + 2)) (Fin d) ℝ := Matrix.of fun i r ↦ (p' i - p₀) r
  let Q : Matrix (Fin (d + 2)) (Fin d) ℝ := Matrix.of fun j r ↦ (q' j - p₀) r
  let M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
    Matrix.of fun i j ↦ inner ℝ (p' i - p₀) (q' j - p₀)
  have hMPQ : M = P * Qᵀ := by
    ext i j
    simp only [M, P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  let Mℂ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ := M.map (algebraMap ℝ ℂ)
  have hMℂ_eq : Mℂ = P.map (algebraMap ℝ ℂ) * Qᵀ.map (algebraMap ℝ ℂ) := by
    ext i j
    simp [Mℂ, hMPQ, Matrix.mul_apply]
  have hrank_le : Mℂ.rank ≤ d := by
    rw [hMℂ_eq]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  have hpol : ∀ i j : Fin (d + 2),
      2 * M i j = ‖p' i - p₀‖ ^ 2 + ‖q' j - p₀‖ ^ 2 - ‖p' i - q' j‖ ^ 2 := by
    intro i j
    have hns := norm_sub_sq_real (p' i - p₀) (q' j - p₀)
    rw [sub_sub_sub_cancel_right] at hns
    simp only [M, Matrix.of_apply]
    linarith
  have hp_anch : ∀ i : Fin (d + 2), |‖p' i - p₀‖ ^ 2 - 2| ≤ ε := fun i ↦
    hpp (hemb.ne (Fin.succ_ne_zero i))
  have hq_anch : ∀ j : Fin (d + 2), |‖q' j - p₀‖ ^ 2 - 2| ≤ ε := by
    intro j
    rw [norm_sub_rev (q' j) p₀]
    exact hpq (hemb.ne (Fin.succ_ne_zero j).symm)
  have hoff : ∀ {i j : Fin (d + 2)}, i ≠ j → |M i j - 1| ≤ (3 / 2 : ℝ) * ε := by
    intro i j hij
    have hij' : emb i.succ ≠ emb j.succ :=
      hemb.ne ((Fin.succ_injective (d + 2)).ne hij)
    have h1 := abs_le.mp (hp_anch i)
    have h2 := abs_le.mp (hq_anch j)
    have h3 := abs_le.mp (hpq hij')
    have hp := hpol i j
    rw [abs_le]
    constructor <;> linarith
  have hdiag : ∀ i : Fin (d + 2), 1 - (ε + δ / 2) ≤ |M i i - 1| := by
    intro i
    have h1 := (abs_le.mp (hp_anch i)).2
    have h2 := (abs_le.mp (hq_anch i)).2
    have h3 := hantipodal (emb i.succ)
    have hp := hpol i i
    have hMii : 1 - (ε + δ / 2) ≤ 1 - M i i := by linarith
    exact hMii.trans ((le_abs_self (1 - M i i)).trans_eq (abs_sub_comm 1 (M i i)))
  have hnorm_entry : ∀ i j : Fin (d + 2), ‖Mℂ i j - 1‖ = |M i j - 1| := by
    intro i j
    have hsub : Mℂ i j - 1 = algebraMap ℝ ℂ (M i j - 1) := by
      simp [Mℂ]
    rw [hsub, norm_algebraMap', Real.norm_eq_abs]
  have hdom : ∀ i : Fin (d + 2),
      ∑ j ∈ Finset.univ.erase i, ‖Mℂ i j - 1‖ < ‖Mℂ i i - 1‖ := by
    intro i
    calc
      ∑ j ∈ Finset.univ.erase i, ‖Mℂ i j - 1‖
        ≤ ∑ _j ∈ Finset.univ.erase i, ((3 / 2 : ℝ) * ε) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            rw [hnorm_entry]
            exact hoff hij
      _ = ((d : ℝ) + 1) * ((3 / 2 : ℝ) * ε) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      _ < 1 - (ε + δ / 2) := by linarith [hε0, hbound]
      _ ≤ ‖Mℂ i i - 1‖ := by
            rw [hnorm_entry]
            exact hdiag i
  have hrank_ge : (d + 2) - 1 ≤ Mℂ.rank :=
    rank_ge_sub_one_of_shifted_diag_dom Mℂ ⟨fun _ ↦ 1, hdom⟩
  omega

/-- If `k` point pairs `(p_i, q_i)` in `EuclideanSpace ℝ (Fin d)` satisfy `‖p_i - q_i‖ ^ 2 = 4` for
every `i` and have all non-antipodal squared distances within `ε` of `2`, where
`ε < 2 / (3 * d + 5)`, then `k ≤ d + 2`. -/
theorem card_antipodal_pairs_le_add_two {d k : ℕ} {ε : ℝ}
    (p q : Fin k → EuclideanSpace ℝ (Fin d))
    (hantipodal : ∀ i : Fin k, ‖p i - q i‖ ^ 2 = 4)
    (hpq : ∀ ⦃i j : Fin k⦄, i ≠ j → |‖p i - q j‖ ^ 2 - 2| ≤ ε)
    (hpp : ∀ ⦃i j : Fin k⦄, i ≠ j → |‖p i - p j‖ ^ 2 - 2| ≤ ε)
    (hqq : ∀ ⦃i j : Fin k⦄, i ≠ j → |‖q i - q j‖ ^ 2 - 2| ≤ ε)
    (hε : ε < 2 / (3 * (d : ℝ) + 5)) :
    k ≤ d + 2 := by
  have hmul : ε * (3 * (d : ℝ) + 5) < 2 := (lt_div_iff₀ (by positivity)).mp hε
  refine card_pairs_le_add_two_of_diag_bound (δ := 0) p q
    (fun i ↦ by linarith [hantipodal i]) hpq hpp hqq ?_
  linarith

/-- If `k` point pairs `(p_i, q_i)` in `EuclideanSpace ℝ (Fin d)` satisfy the relaxed antipodal
condition `|‖p_i - q_i‖ ^ 2 - 4| ≤ ε` for every `i` and have all non-antipodal squared distances
within `ε` of `2`, where `ε < 2 / (3 * d + 6)`, then `k ≤ d + 2`. -/
theorem card_relaxed_antipodal_pairs_le_add_two {d k : ℕ} {ε : ℝ}
    (p q : Fin k → EuclideanSpace ℝ (Fin d))
    (hantipodal : ∀ i : Fin k, |‖p i - q i‖ ^ 2 - 4| ≤ ε)
    (hpq : ∀ ⦃i j : Fin k⦄, i ≠ j → |‖p i - q j‖ ^ 2 - 2| ≤ ε)
    (hpp : ∀ ⦃i j : Fin k⦄, i ≠ j → |‖p i - p j‖ ^ 2 - 2| ≤ ε)
    (hqq : ∀ ⦃i j : Fin k⦄, i ≠ j → |‖q i - q j‖ ^ 2 - 2| ≤ ε)
    (hε : ε < 2 / (3 * (d : ℝ) + 6)) :
    k ≤ d + 2 := by
  have hmul : ε * (3 * (d : ℝ) + 6) < 2 := (lt_div_iff₀ (by positivity)).mp hε
  refine card_pairs_le_add_two_of_diag_bound (δ := ε) p q
    (fun i ↦ by linarith [(abs_le.mp (hantipodal i)).1]) hpq hpp hqq ?_
  linarith

end AntipodalBounds

/-! ### Hadamard Projection Sharpness Construction and Sylvester Witnesses -/

section HadamardProjection

/-- Projection of the `i`-th row of `(1 / √d) • H` onto its first `d` coordinates in
`EuclideanSpace ℝ (Fin d)`, deleting the last two coordinates of a `(d + 2) × (d + 2)` matrix `H`.
-/
noncomputable def hadamardProjPos (d : ℕ) (H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)
    (i : Fin (d + 2)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun r : Fin d ↦ H i (Fin.castLE (by omega) r) / Real.sqrt d)

/-- Definitional expansion of `hadamardProjPos`. -/
theorem hadamardProjPos_def (d : ℕ) (H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)
    (i : Fin (d + 2)) :
    hadamardProjPos d H i =
      (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun r : Fin d ↦ H i (Fin.castLE (by omega) r) / Real.sqrt d) := by
  rfl

/-- Coordinate evaluation of `hadamardProjPos`. -/
@[simp, grind =] theorem hadamardProjPos_apply (d : ℕ) (H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)
    (i : Fin (d + 2)) (r : Fin d) :
    hadamardProjPos d H i r = H i (Fin.castLE (by omega) r) / Real.sqrt d := by
  rfl

/-- Negated projection `-hadamardProjPos d H i` forming the antipodal partner of
`hadamardProjPos d H i` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hadamardProjNeg (d : ℕ) (H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)
    (i : Fin (d + 2)) : EuclideanSpace ℝ (Fin d) :=
  -hadamardProjPos d H i

/-- Definitional expansion of `hadamardProjNeg`. -/
theorem hadamardProjNeg_def (d : ℕ) (H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)
    (i : Fin (d + 2)) :
    hadamardProjNeg d H i = -hadamardProjPos d H i := by
  rfl

/-- Coordinate evaluation of `hadamardProjNeg`. -/
@[simp, grind =] theorem hadamardProjNeg_apply (d : ℕ) (H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)
    (i : Fin (d + 2)) (r : Fin d) :
    hadamardProjNeg d H i r = -(H i (Fin.castLE (by omega) r) / Real.sqrt d) := by
  rfl

private lemma isHadamard_entry_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) (i j : n) :
    H i j ^ 2 = 1 := by
  have hm := (Unitary.mem_iff.mp (hH.apply_mem i j)).1
  rwa [star_trivial, ← sq] at hm

private lemma isHadamard_abs_entry_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) (i j : n) :
    |H i j| = 1 := by
  have hsq : |H i j| ^ 2 = 1 ^ 2 := by
    rw [sq_abs, one_pow, isHadamard_entry_sq_eq_one hH i j]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq

/-- For `1 ≤ d` and any real Hadamard matrix `H` of order `d + 2`, every projected row vector
`hadamardProjPos d H i` has unit Euclidean norm squared `‖hadamardProjPos d H i‖ ^ 2 = 1`. -/
theorem norm_hadamardProjPos_sq {d : ℕ} (hd : 1 ≤ d)
    {H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hH : H.IsHadamard) (i : Fin (d + 2)) :
    ‖hadamardProjPos d H i‖ ^ 2 = 1 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ r : Fin d, (hadamardProjPos d H i r) ^ 2 = 1 / (d : ℝ) := by
    intro r
    rw [hadamardProjPos_apply, div_pow, isHadamard_entry_sq_eq_one hH,
      Real.sq_sqrt (Nat.cast_nonneg d)]
  calc
    ∑ r : Fin d, (hadamardProjPos d H i r) ^ 2
      = ∑ _r : Fin d, (1 / (d : ℝ)) := Finset.sum_congr rfl fun r _ ↦ hterm r
    _ = (d : ℝ) * (1 / (d : ℝ)) := by simp
    _ = 1 := mul_one_div_cancel hd_pos.ne'

/-- For `1 ≤ d` and any real Hadamard matrix `H` of order `d + 2`, each antipodal pair
`(hadamardProjPos d H i, hadamardProjNeg d H i)` has squared Euclidean distance `4`. -/
theorem norm_hadamardProjPos_sub_hadamardProjNeg_sq {d : ℕ} (hd : 1 ≤ d)
    {H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hH : H.IsHadamard) (i : Fin (d + 2)) :
    ‖hadamardProjPos d H i - hadamardProjNeg d H i‖ ^ 2 = 4 := by
  rw [hadamardProjNeg_def, sub_neg_eq_add, ← two_smul ℝ, norm_smul, mul_pow, Real.norm_ofNat,
    norm_hadamardProjPos_sq hd hH i]
  norm_num

/-- For `1 ≤ d` and any real Hadamard matrix `H` of order `d + 2`, each antipodal pair
`(hadamardProjPos d H i, hadamardProjNeg d H i)` has Euclidean distance `2`. -/
theorem dist_hadamardProjPos_hadamardProjNeg {d : ℕ} (hd : 1 ≤ d)
    {H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hH : H.IsHadamard) (i : Fin (d + 2)) :
    dist (hadamardProjPos d H i) (hadamardProjNeg d H i) = 2 := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
    norm_hadamardProjPos_sub_hadamardProjNeg_sq hd hH i]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- For `1 ≤ d`, any real Hadamard matrix `H` of order `d + 2`, and distinct row indices `i ≠ j`,
the inner product of `hadamardProjPos d H i` and `hadamardProjPos d H j` has absolute value at most
`2 / d`. -/
theorem abs_inner_hadamardProjPos_le {d : ℕ} (hd : 1 ≤ d)
    {H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hH : H.IsHadamard)
    {i j : Fin (d + 2)} (hij : i ≠ j) :
    |inner ℝ (hadamardProjPos d H i) (hadamardProjPos d H j)| ≤ 2 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have horth : ∑ s : Fin (d + 2), H i s * H j s = 0 := by
    have hmul := congr_fun (congr_fun hH.mul_conjTranspose i) j
    simpa [Matrix.mul_apply, Matrix.one_apply_ne hij] using hmul
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at horth
  have hcast : ∀ r : Fin d, r.castSucc.castSucc = Fin.castLE (by omega) r := fun r ↦ by
    ext
    simp
  simp_rw [hcast] at horth
  let s₁ : Fin (d + 2) := (Fin.last d).castSucc
  let s₂ : Fin (d + 2) := Fin.last (d + 1)
  have hfirst : ∑ r : Fin d, H i (Fin.castLE (by omega) r) * H j (Fin.castLE (by omega) r) =
      -(H i s₁ * H j s₁ + H i s₂ * H j s₂) := by
    linarith
  have habs_sum : |∑ r : Fin d, H i (Fin.castLE (by omega) r) * H j (Fin.castLE (by omega) r)| ≤
      2 := by
    rw [hfirst, abs_neg]
    calc
      |H i s₁ * H j s₁ + H i s₂ * H j s₂|
        ≤ |H i s₁ * H j s₁| + |H i s₂ * H j s₂| := abs_add_le _ _
      _ = |H i s₁| * |H j s₁| + |H i s₂| * |H j s₂| := by rw [abs_mul, abs_mul]
      _ = 2 := by
        rw [isHadamard_abs_entry_eq_one hH i s₁, isHadamard_abs_entry_eq_one hH j s₁,
          isHadamard_abs_entry_eq_one hH i s₂, isHadamard_abs_entry_eq_one hH j s₂]
        norm_num
  have hinner : inner ℝ (hadamardProjPos d H i) (hadamardProjPos d H j) =
      (∑ r : Fin d, H i (Fin.castLE (by omega) r) * H j (Fin.castLE (by omega) r)) / (d : ℝ) := by
    rw [PiLp.inner_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, hadamardProjPos_apply, hadamardProjPos_apply,
      div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg d), mul_comm (H j _)]
  rw [hinner, abs_div, abs_of_pos hd_pos]
  exact div_le_div_of_nonneg_right habs_sum hd_pos.le

/-- For `1 ≤ d`, a real Hadamard matrix `H` of order `d + 2`, and `i ≠ j`, the squared distance
between `hadamardProjPos d H i` and `hadamardProjPos d H j` differs from `2` by at most `4 / d`. -/
theorem abs_norm_hadamardProjPos_sub_hadamardProjPos_sq_sub_two_le {d : ℕ} (hd : 1 ≤ d)
    {H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hH : H.IsHadamard)
    {i j : Fin (d + 2)} (hij : i ≠ j) :
    |‖hadamardProjPos d H i - hadamardProjPos d H j‖ ^ 2 - 2| ≤ 4 / (d : ℝ) := by
  have hin := abs_inner_hadamardProjPos_le hd hH hij
  rw [norm_sub_sq_real, norm_hadamardProjPos_sq hd hH i, norm_hadamardProjPos_sq hd hH j,
    show 1 - 2 * inner ℝ (hadamardProjPos d H i) (hadamardProjPos d H j) + 1 - 2 =
      -(2 * inner ℝ (hadamardProjPos d H i) (hadamardProjPos d H j)) by ring,
    abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |inner ℝ (hadamardProjPos d H i) (hadamardProjPos d H j)|
      ≤ 2 * (2 / (d : ℝ)) := by linarith
    _ = 4 / (d : ℝ) := by ring

/-- For `1 ≤ d`, a real Hadamard matrix `H` of order `d + 2`, and `i ≠ j`, the squared distance
between `hadamardProjPos d H i` and `hadamardProjNeg d H j` differs from `2` by at most `4 / d`. -/
theorem abs_norm_hadamardProjPos_sub_hadamardProjNeg_sq_sub_two_le {d : ℕ} (hd : 1 ≤ d)
    {H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hH : H.IsHadamard)
    {i j : Fin (d + 2)} (hij : i ≠ j) :
    |‖hadamardProjPos d H i - hadamardProjNeg d H j‖ ^ 2 - 2| ≤ 4 / (d : ℝ) := by
  have hin := abs_inner_hadamardProjPos_le hd hH hij
  rw [hadamardProjNeg_def, norm_sub_sq_real, inner_neg_right, norm_neg,
    norm_hadamardProjPos_sq hd hH i, norm_hadamardProjPos_sq hd hH j,
    show 1 - 2 * -inner ℝ (hadamardProjPos d H i) (hadamardProjPos d H j) + 1 - 2 =
      2 * inner ℝ (hadamardProjPos d H i) (hadamardProjPos d H j) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |inner ℝ (hadamardProjPos d H i) (hadamardProjPos d H j)|
      ≤ 2 * (2 / (d : ℝ)) := by linarith
    _ = 4 / (d : ℝ) := by ring

/-- For `1 ≤ d`, a real Hadamard matrix `H` of order `d + 2`, and `i ≠ j`, the squared distance
between `hadamardProjNeg d H i` and `hadamardProjNeg d H j` differs from `2` by at most `4 / d`. -/
theorem abs_norm_hadamardProjNeg_sub_hadamardProjNeg_sq_sub_two_le {d : ℕ} (hd : 1 ≤ d)
    {H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hH : H.IsHadamard)
    {i j : Fin (d + 2)} (hij : i ≠ j) :
    |‖hadamardProjNeg d H i - hadamardProjNeg d H j‖ ^ 2 - 2| ≤ 4 / (d : ℝ) := by
  have heq : hadamardProjNeg d H i - hadamardProjNeg d H j =
      -(hadamardProjPos d H i - hadamardProjPos d H j) := by
    rw [hadamardProjNeg_def, hadamardProjNeg_def]
    abel
  rw [heq, norm_neg]
  exact abs_norm_hadamardProjPos_sub_hadamardProjPos_sq_sub_two_le hd hH hij

/-- Complete package of antipodal and non-antipodal squared-distance bounds for the `d + 2`
Hadamard projection pairs `(hadamardProjPos d H i, hadamardProjNeg d H i)` in
`EuclideanSpace ℝ (Fin d)` when `1 ≤ d` and `H.IsHadamard`. -/
theorem hadamardProj_antipodal_pairs_bounds {d : ℕ} (hd : 1 ≤ d)
    {H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hH : H.IsHadamard) :
    let p := hadamardProjPos d H
    let q := hadamardProjNeg d H
    (∀ i : Fin (d + 2), ‖p i - q i‖ ^ 2 = 4 ∧ dist (p i) (q i) = 2) ∧
      (∀ ⦃i j : Fin (d + 2)⦄, i ≠ j → |‖p i - q j‖ ^ 2 - 2| ≤ 4 / (d : ℝ)) ∧
      (∀ ⦃i j : Fin (d + 2)⦄, i ≠ j → |‖p i - p j‖ ^ 2 - 2| ≤ 4 / (d : ℝ)) ∧
      (∀ ⦃i j : Fin (d + 2)⦄, i ≠ j → |‖q i - q j‖ ^ 2 - 2| ≤ 4 / (d : ℝ)) :=
  ⟨fun i ↦ ⟨norm_hadamardProjPos_sub_hadamardProjNeg_sq hd hH i,
      dist_hadamardProjPos_hadamardProjNeg hd hH i⟩,
    fun _ _ hij ↦ abs_norm_hadamardProjPos_sub_hadamardProjNeg_sq_sub_two_le hd hH hij,
    fun _ _ hij ↦ abs_norm_hadamardProjPos_sub_hadamardProjPos_sq_sub_two_le hd hH hij,
    fun _ _ hij ↦ abs_norm_hadamardProjNeg_sub_hadamardProjNeg_sq_sub_two_le hd hH hij⟩

/-- Unconditional concrete witness at `d = 2`: projecting `Matrix.sylvesterMatrix 2` produces
`4 = 2 + 2` antipodal point pairs in `EuclideanSpace ℝ (Fin 2)` with exact antipodal squared
distance `4` and all non-antipodal squared distances within `4 / 2 = 2` of `2`. -/
theorem exists_four_antipodal_pairs_fin_two :
    ∃ p q : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin 4, ‖p i - q i‖ ^ 2 = 4 ∧ dist (p i) (q i) = 2) ∧
      (∀ ⦃i j : Fin 4⦄, i ≠ j → |‖p i - q j‖ ^ 2 - 2| ≤ 2) ∧
      (∀ ⦃i j : Fin 4⦄, i ≠ j → |‖p i - p j‖ ^ 2 - 2| ≤ 2) ∧
      (∀ ⦃i j : Fin 4⦄, i ≠ j → |‖q i - q j‖ ^ 2 - 2| ≤ 2) := by
  let H4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.reindex (finCongr rfl) (finCongr rfl) (Matrix.sylvesterMatrix 2)
  have hH4 : H4.IsHadamard :=
    (Matrix.isHadamard_sylvesterMatrix 2).reindex (finCongr rfl) (finCongr rfl)
  have hb := hadamardProj_antipodal_pairs_bounds (d := 2) (by omega) hH4
  norm_num at hb
  exact ⟨hadamardProjPos 2 H4, hadamardProjNeg 2 H4, hb⟩

/-- Real Sylvester Hadamard matrices of order `d + 2` exist for arbitrarily large dimension `d`. -/
theorem exists_isHadamard_ge (N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧ ∃ H : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ, H.IsHadamard := by
  have hpow : N + 2 ≤ 2 ^ (N + 2) := (Nat.lt_two_pow_self (n := N + 2)).le
  refine ⟨2 ^ (N + 2) - 2, by omega, ?_⟩
  have heq : (2 ^ (N + 2) - 2) + 2 = 2 ^ (N + 2) := by omega
  exact ⟨Matrix.reindex (finCongr heq).symm (finCongr heq).symm (Matrix.sylvesterMatrix (N + 2)),
    (Matrix.isHadamard_sylvesterMatrix (N + 2)).reindex (finCongr heq).symm (finCongr heq).symm⟩

/-- For every `ε > 0`, there exist `d ≥ 1` with `4 / d ≤ ε` and `d + 2` antipodal point pairs in
`EuclideanSpace ℝ (Fin d)` having antipodal squared distance `4` and all non-antipodal squared
distances within `ε` of `2`. -/
theorem exists_add_two_antipodal_pairs_of_pos {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 1 ≤ d ∧ 4 / (d : ℝ) ≤ ε ∧
      ∃ p q : Fin (d + 2) → EuclideanSpace ℝ (Fin d),
        (∀ i : Fin (d + 2), ‖p i - q i‖ ^ 2 = 4 ∧ dist (p i) (q i) = 2) ∧
        (∀ ⦃i j : Fin (d + 2)⦄, i ≠ j → |‖p i - q j‖ ^ 2 - 2| ≤ ε) ∧
        (∀ ⦃i j : Fin (d + 2)⦄, i ≠ j → |‖p i - p j‖ ^ 2 - 2| ≤ ε) ∧
        (∀ ⦃i j : Fin (d + 2)⦄, i ≠ j → |‖q i - q j‖ ^ 2 - 2| ≤ ε) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  obtain ⟨d, hdN, H, hH⟩ := exists_isHadamard_ge (max 1 N)
  have hd1 : 1 ≤ d := le_trans (le_max_left 1 N) hdN
  have hd_gt : 4 / ε < (d : ℝ) := by
    have hNd : (N : ℝ) ≤ d := by exact_mod_cast (le_trans (le_max_right 1 N) hdN)
    linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have h4d : 4 / (d : ℝ) ≤ ε := by
    rw [div_le_iff₀ hd_pos]
    have hmul : 4 < (d : ℝ) * ε := (div_lt_iff₀ hε).mp hd_gt
    linarith
  obtain ⟨hant, hpq, hpp, hqq⟩ := hadamardProj_antipodal_pairs_bounds hd1 hH
  refine ⟨d, hd1, h4d, hadamardProjPos d H, hadamardProjNeg d H, hant,
    fun i j hij ↦ (hpq hij).trans h4d,
    fun i j hij ↦ (hpp hij).trans h4d,
    fun i j hij ↦ (hqq hij).trans h4d⟩

end HadamardProjection

end Papers.arxiv_2109_09000
