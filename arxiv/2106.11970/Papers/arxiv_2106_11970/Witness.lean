module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Kong, Wei Sun, Fanhua Shang, Yuanyuan
   Liu, Hongying Liu, "Learned Interpretable Residual Extragradient ISTA for Sparse Coding",
   arXiv:2106.11970 (v1), https://arxiv.org/abs/2106.11970. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11970.Convergence
public import Papers.arxiv_2106_11970.AlgorithmRelations

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Intended-Domain Non-Vacuity Witnesses for ELISTA (`Theorem 1`) and Photometric Stereo

Constructs the overcomplete dictionary family `overcompleteDict q` of size
$q^2 \times (q^2 + 1)$ consisting of the standard orthonormal basis together with the unit-norm
constant vector $\frac{1}{q}\mathbf{1}_{q^2}$, establishes symbolic column normalization,
mutual coherence bound $\mu(A) \le 1/q$, generalized mutual coherence bounds
$0 < \tilde{\mu}(A) \le 1/q$ for every $q \ge 1$, instantiates `Theorem 1`
(`elista_linear_convergence` and `exists_elistaThresholdSchedule`) on the $10^6 \times (10^6 + 1)$
dictionary `coherentOvercompleteDict` for both a $2$-sparse signal with constant false-positive
budgets and a $3$-sparse signal with non-constant monotone false-positive budgets, and provides
an overdetermined $4 \times 3$ photometric stereo normal-recovery witness for Section 4.2.

## Main declarations

* `Papers.arxiv_2106_11970.overcompleteDict`,
  `Papers.arxiv_2106_11970.overcompleteDict_def`,
  `Papers.arxiv_2106_11970.overcompleteDict_apply`:
  $q^2 \times (q^2 + 1)$ overcomplete dictionary `[I_{q^2}, (1/q) 1]`.
* `Papers.arxiv_2106_11970.overcompleteDict_col_norm`:
  unit Euclidean norm of every column for `1 ≤ q`.
* `Papers.arxiv_2106_11970.overcompleteDict_mutualCoherence_le`:
  symbolic bound `(overcompleteDict q).mutualCoherence ≤ 1 / (q : ℝ)`.
* `Papers.arxiv_2106_11970.overcompleteDict_generalizedMutualCoherence_le`,
  `Papers.arxiv_2106_11970.overcompleteDict_generalizedMutualCoherence_pos`:
  bounds `0 < (overcompleteDict q).generalizedMutualCoherence ≤ 1 / (q : ℝ)` for `1 ≤ q`.
* `Papers.arxiv_2106_11970.coherentOvercompleteDict`,
  `Papers.arxiv_2106_11970.coherentOvercompleteDict_def`:
  concrete `1000000 × 1000001` dictionary (`q = 1000`).
* `Papers.arxiv_2106_11970.elista_linear_convergence_intended_domain_witness`:
  non-degenerate joint-hypothesis witness instantiating `elista_linear_convergence` and
  `exists_elistaThresholdSchedule` on `coherentOvercompleteDict` at `s = 2`, `B = 1`,
  `α₁ = α₂ = 1 / 2`, for all `t ≥ 1`.
* `Papers.arxiv_2106_11970.elista_linear_convergence_sparsity_three_witness`:
  non-degenerate joint-hypothesis witness instantiating `elista_linear_convergence` and
  `exists_elistaThresholdSchedule` on `coherentOvercompleteDict` at `s = 3`, `B = 1`,
  `α₁ = α₂ = 1 / 2`, `η₀ = 3 / 4`, non-constant false-positive budgets `k₁ = k₂ = (1, 2, 2, …)`,
  all `t ≥ 1`, and a genuinely `3`-sparse nonzero signal.
* `Papers.arxiv_2106_11970.photometricStereo_normal_recover_witness`:
  non-degenerate witness instantiating `photometricStereoNullProj_mulVec_obs_eq` and
  `photometricStereo_normal_recover` (Section 4.2) on a full-column-rank `4 × 3` lighting
  matrix, nonzero albedo `ρ = 2`, unit surface normal, and nonzero sparse outlier.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2106_11970

/-! ### 1. Overcomplete dictionary family and coherence bounds -/

section OvercompleteDict

/-- Overcomplete dictionary of dimension `q^2 × (q^2 + 1)` whose first `q^2` columns form the
standard basis of `ℝ^{q^2}` and whose last column is the constant vector `1 / q`. -/
@[nolint defsWithUnderscore]
def overcompleteDict (q : ℕ) : Matrix (Fin (q * q)) (Fin (q * q + 1)) ℝ :=
  Matrix.of fun i j ↦
    if j.1 < q * q then (if i.1 = j.1 then 1 else 0) else 1 / (q : ℝ)

/-- Definitional unfolding of `overcompleteDict`. -/
lemma overcompleteDict_def (q : ℕ) :
    overcompleteDict q = Matrix.of fun i j ↦
      if j.1 < q * q then (if i.1 = j.1 then 1 else 0) else 1 / (q : ℝ) := by rfl

/-- Entrywise evaluation of `overcompleteDict`. -/
@[simp, grind =]
lemma overcompleteDict_apply (q : ℕ) (i : Fin (q * q)) (j : Fin (q * q + 1)) :
    overcompleteDict q i j =
      if j.1 < q * q then (if i.1 = j.1 then 1 else 0) else (q : ℝ)⁻¹ := by
  simp [overcompleteDict_def]

/-- Every column of `overcompleteDict q` (`1 ≤ q`) has unit Euclidean norm. -/
theorem overcompleteDict_col_norm {q : ℕ} (hq : 1 ≤ q) (j : Fin (q * q + 1)) :
    ‖(overcompleteDict q).colEuclidean j‖ = 1 := by
  have hsq : ‖(overcompleteDict q).colEuclidean j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply, overcompleteDict_apply]
    by_cases hj : j.1 < q * q
    · let i₀ : Fin (q * q) := ⟨j.1, hj⟩
      rw [Finset.sum_eq_single i₀]
      · simp [i₀, hj]
      · intro i _ hi
        have hine : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
        simp [hj, hine]
      · intro hi₀
        exact absurd (Finset.mem_univ i₀) hi₀
    · have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      simp only [hj, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      field_simp [hq_ne]
  nlinarith [norm_nonneg ((overcompleteDict q).colEuclidean j)]

/-- Symbolic mutual coherence upper bound `(overcompleteDict q).mutualCoherence ≤ 1 / (q : ℝ)`
for every `1 ≤ q`. -/
theorem overcompleteDict_mutualCoherence_le {q : ℕ} (hq : 1 ≤ q) :
    (overcompleteDict q).mutualCoherence ≤ 1 / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [Matrix.mutualCoherence_le_iff _ (by positivity)]
  intro i j hij
  rw [overcompleteDict_col_norm hq i, overcompleteDict_col_norm hq j, mul_one, div_one]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply, overcompleteDict_apply]
  by_cases hi : i.1 < q * q <;> by_cases hj : j.1 < q * q
  · have hzero :
        ∑ r : Fin (q * q),
          (if j.1 < q * q then if r.1 = j.1 then (1 : ℝ) else 0 else (q : ℝ)⁻¹) *
            (if i.1 < q * q then if r.1 = i.1 then (1 : ℝ) else 0 else (q : ℝ)⁻¹) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hri : r.1 = i.1
      · have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [hi, hj, hri, hij_val]
      · simp [hi, hj, hri]
    rw [hzero, abs_zero]
    positivity
  · let r₀ : Fin (q * q) := ⟨i.1, hi⟩
    have hsum :
        ∑ r : Fin (q * q),
          (if j.1 < q * q then if r.1 = j.1 then (1 : ℝ) else 0 else (q : ℝ)⁻¹) *
            (if i.1 < q * q then if r.1 = i.1 then (1 : ℝ) else 0 else (q : ℝ)⁻¹) =
          (q : ℝ)⁻¹ := by
      rw [Finset.sum_eq_single r₀]
      · simp [r₀, hi, hj]
      · intro r _ hr
        have hri : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
        simp [hi, hj, hri]
      · intro hr₀
        exact absurd (Finset.mem_univ r₀) hr₀
    rw [hsum, abs_of_nonneg (by positivity), one_div]
  · let r₀ : Fin (q * q) := ⟨j.1, hj⟩
    have hsum :
        ∑ r : Fin (q * q),
          (if j.1 < q * q then if r.1 = j.1 then (1 : ℝ) else 0 else (q : ℝ)⁻¹) *
            (if i.1 < q * q then if r.1 = i.1 then (1 : ℝ) else 0 else (q : ℝ)⁻¹) =
          (q : ℝ)⁻¹ := by
      rw [Finset.sum_eq_single r₀]
      · simp [r₀, hi, hj]
      · intro r _ hr
        have hrj : r.1 ≠ j.1 := fun h ↦ hr (Fin.ext h)
        simp [hi, hj, hrj]
      · intro hr₀
        exact absurd (Finset.mem_univ r₀) hr₀
    rw [hsum, abs_of_nonneg (by positivity), one_div]
  · exfalso
    exact hij (Fin.ext (by omega))

/-- Generalized mutual coherence upper bound `(overcompleteDict q).generalizedMutualCoherence ≤
1 / (q : ℝ)` for every `1 ≤ q`. -/
theorem overcompleteDict_generalizedMutualCoherence_le {q : ℕ} (hq : 1 ≤ q) :
    (overcompleteDict q).generalizedMutualCoherence ≤ 1 / (q : ℝ) :=
  (Matrix.generalizedMutualCoherence_le_mutualCoherence (overcompleteDict_col_norm hq)).trans
    (overcompleteDict_mutualCoherence_le hq)

/-- Strictly positive generalized mutual coherence
`0 < (overcompleteDict q).generalizedMutualCoherence` for every `1 ≤ q`: if it vanished, an
optimal unit-diagonal quasi-inverse `W` would satisfy `W * overcompleteDict q = 1`, giving an
injective linear map from `ℝ^{q^2 + 1}` into `ℝ^{q^2}`, contradicting `finrank`. -/
theorem overcompleteDict_generalizedMutualCoherence_pos {q : ℕ} (hq : 1 ≤ q) :
    0 < (overcompleteDict q).generalizedMutualCoherence := by
  refine lt_of_le_of_ne (Matrix.generalizedMutualCoherence_nonneg _) ?_
  intro hzero
  obtain ⟨W, hW⟩ := Matrix.nonempty_optimalCoherenceWeights (overcompleteDict_col_norm hq)
  rw [Matrix.mem_optimalCoherenceWeights_iff] at hW
  have hoff0 : (W * overcompleteDict q).offDiagMax = 0 := hW.2.trans hzero.symm
  have hWA : W * overcompleteDict q = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.one_apply] using hW.1 i
    · have habs : |(W * overcompleteDict q) i j| ≤ 0 := by
        have h1 := Matrix.abs_apply_le_offDiagMax (W * overcompleteDict q) hij
        linarith [hoff0]
      have h0 : (W * overcompleteDict q) i j = 0 := abs_nonpos_iff.mp habs
      simpa [Matrix.one_apply, hij] using h0
  have hinj : Function.Injective (overcompleteDict q).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    calc
      x = (1 : Matrix (Fin (q * q + 1)) (Fin (q * q + 1)) ℝ).mulVec x := by simp
      _ = (W * overcompleteDict q).mulVec x := by rw [hWA]
      _ = W.mulVec ((overcompleteDict q).mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = W.mulVec ((overcompleteDict q).mulVecLin x) := by rw [Matrix.coe_mulVecLin]
      _ = W.mulVec 0 := by rw [hx]
      _ = 0 := Matrix.mulVec_zero W
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hrank
  omega

/-- Concrete `1000000 × 1000001` overcomplete dictionary (`q = 1000`). -/
@[nolint defsWithUnderscore]
def coherentOvercompleteDict : Matrix (Fin (1000 * 1000)) (Fin (1000 * 1000 + 1)) ℝ :=
  overcompleteDict 1000

/-- Definitional unfolding of `coherentOvercompleteDict`. -/
lemma coherentOvercompleteDict_def : coherentOvercompleteDict = overcompleteDict 1000 := by rfl

end OvercompleteDict

/-! ### 2. Intended-domain non-vacuity witness for `Theorem 1` (`ELISTA_ICMLworkshop.tex:392`) -/

section Witness

/-- Intended-domain non-degenerate witness for `Theorem 1` (`elista_linear_convergence` and
`exists_elistaThresholdSchedule`) on the overcomplete dictionary `coherentOvercompleteDict`
(`1000000 × 1000001`), with genuinely `2`-sparse nonzero signal `xStar`, `s = 2`, `B = 1`,
`α₁ = α₂ = 1 / 2`, `η₀ = 3 / 4`, `k₁ = k₂ = 1`, and all depths `t ≥ 1`. -/
theorem elista_linear_convergence_intended_domain_witness :
    let xStar : Fin (1000 * 1000 + 1) → ℝ :=
      fun j ↦ if j.1 = 0 then 1 else if j.1 = 1 then -(1 / 2 : ℝ) else 0
    0 < coherentOvercompleteDict.generalizedMutualCoherence ∧
    xStar ∈ boundedSparseSet (1 : ℝ) 2 ∧
    l0Norm xStar = 2 ∧
    xStar ≠ 0 ∧
    ∃ (W : ℕ → Matrix (Fin (1000 * 1000 + 1)) (Fin (1000 * 1000)) ℝ) (θ₁ θ₂ : ℕ → ℝ),
      (∀ t : ℕ, W t ∈ coherentOvercompleteDict.optimalCoherenceWeights) ∧
      IsElistaThresholdSchedule coherentOvercompleteDict W
        (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) θ₁ θ₂
        (fun _ ↦ 1) (fun _ ↦ 1) 1 2 0 ∧
      ∃ (cSeq : ℕ → ℝ) (cMax : ℝ),
        cMax < 0 ∧
        cMax ≤ Real.log (7 / 8 : ℝ) ∧
        (∀ i : ℕ, cSeq i ≤ cMax) ∧
        ∀ (t : ℕ) (ht : 1 ≤ t),
          (∃ kt ktMid : ℕ, 0 < kt ∧ kt < 2 ∧ 0 < ktMid ∧ ktMid < 2 ∧
            ∀ z ∈ boundedSparseSet (1 : ℝ) 2,
              falsePositiveCard
                (elistaSeq coherentOvercompleteDict W
                  (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) θ₁ θ₂
                  (noiselessObservation coherentOvercompleteDict z) 0 t) z ≤ kt ∧
              falsePositiveCard
                (elistaMidSeq coherentOvercompleteDict W
                  (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) θ₁ θ₂
                  (noiselessObservation coherentOvercompleteDict z) 0 t) z ≤ ktMid) ∧
          let c := (Finset.range t).sup' ⟨0, Finset.mem_range.mpr ht⟩ cSeq
          c ≤ cMax ∧ c < 0 ∧
          ∀ z ∈ boundedSparseSet (1 : ℝ) 2,
            Real.sqrt (∑ j : Fin (1000 * 1000 + 1),
                (elistaSeq coherentOvercompleteDict W
                  (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) θ₁ θ₂
                  (noiselessObservation coherentOvercompleteDict z) 0 t j - z j) ^ 2) ≤
              (2 : ℝ) * 1 * Real.exp (∑ i ∈ Finset.range t, cSeq i) ∧
            (2 : ℝ) * 1 * Real.exp (∑ i ∈ Finset.range t, cSeq i) ≤
              (2 : ℝ) * 1 * Real.exp (c * (t : ℝ)) ∧
            (2 : ℝ) * 1 * Real.exp (c * (t : ℝ)) ≤
              (2 : ℝ) * 1 * Real.exp (cMax * (t : ℝ)) := by
  intro xStar
  classical
  have hq : 1 ≤ 1000 := by omega
  have hμ_pos : 0 < coherentOvercompleteDict.generalizedMutualCoherence := by
    rw [coherentOvercompleteDict_def]
    exact overcompleteDict_generalizedMutualCoherence_pos hq
  have hμ_le : coherentOvercompleteDict.generalizedMutualCoherence ≤ 1 / 1000 := by
    rw [coherentOvercompleteDict_def]
    simpa using overcompleteDict_generalizedMutualCoherence_le hq
  have hl0 : l0Norm xStar = 2 := by
    let j₀ : Fin (1000 * 1000 + 1) := ⟨0, by omega⟩
    let j₁ : Fin (1000 * 1000 + 1) := ⟨1, by omega⟩
    have hj_ne : j₀ ≠ j₁ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [j₀, j₁] at hv
    have hfilt :
        (Finset.univ.filter fun j : Fin (1000 * 1000 + 1) ↦ xStar j ≠ 0) = {j₀, j₁} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        by_cases h0 : j.1 = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases h1 : j.1 = 1
          · exact Or.inr (Fin.ext h1)
          · exfalso
            have hx0 : xStar j = 0 := by
              dsimp [xStar]
              split_ifs <;> first | contradiction | rfl
            exact hx hx0
      · rintro (rfl | rfl)
        · simp [xStar, j₀]
        · dsimp [xStar, j₁]
          norm_num
    rw [l0Norm_def]
    convert (congrArg Finset.card hfilt).trans (Finset.card_pair hj_ne)
  have hxStar_mem : xStar ∈ boundedSparseSet (1 : ℝ) 2 := by
    rw [mem_boundedSparseSet_iff]
    refine ⟨fun j ↦ ?_, hl0.le⟩
    dsimp only [xStar]
    split_ifs <;> norm_num
  have hxStar_ne : xStar ≠ 0 := by
    intro h0
    have h := congr_fun h0 ⟨0, by omega⟩
    norm_num [xStar] at h
  have hcol : ∀ j : Fin (1000 * 1000 + 1),
      ‖coherentOvercompleteDict.colEuclidean j‖ = 1 := by
    rw [coherentOvercompleteDict_def]
    exact overcompleteDict_col_norm hq
  obtain ⟨W₀, hW₀⟩ := Matrix.nonempty_optimalCoherenceWeights hcol
  let W : ℕ → Matrix (Fin (1000 * 1000 + 1)) (Fin (1000 * 1000)) ℝ := fun _ ↦ W₀
  let α : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let k : ℕ → ℕ := fun _ ↦ 1
  have hW : ∀ t : ℕ, W t ∈ coherentOvercompleteDict.optimalCoherenceWeights := fun _ ↦ hW₀
  have hk : ∀ t : ℕ, 0 < k t ∧ k t < 2 ∧ 0 < k t ∧ k t < 2 := by
    intro _
    dsimp [k]
    omega
  obtain ⟨θ₁, θ₂, hsched⟩ :=
    exists_elistaThresholdSchedule coherentOvercompleteDict W α α k k 1 2 0 hk
  have hk_mono : ∀ t : ℕ, k t ≤ k (t + 1) ∧ k t ≤ k (t + 1) := fun _ ↦ ⟨le_rfl, le_rfl⟩
  have hα_half_lt : (1 / 2 : ℝ) <
      2 / (1 + (2 * (2 : ℝ) - 1) * coherentOvercompleteDict.generalizedMutualCoherence) := by
    have hdenom_pos : 0 < 1 + (2 * (2 : ℝ) - 1) *
        coherentOvercompleteDict.generalizedMutualCoherence := by linarith
    rw [lt_div_iff₀ hdenom_pos]
    linarith
  have hα_range : ∀ t : ℕ,
      0 < α t ∧
        α t < 2 / (1 + (2 * ((2 : ℕ) : ℝ) - 1) *
          coherentOvercompleteDict.generalizedMutualCoherence) ∧
      0 < α t ∧
        α t < 2 / (1 + (2 * ((2 : ℕ) : ℝ) - 1) *
          coherentOvercompleteDict.generalizedMutualCoherence) := by
    intro _
    have hlt : (1 / 2 : ℝ) < 2 / (1 + (2 * ((2 : ℕ) : ℝ) - 1) *
        coherentOvercompleteDict.generalizedMutualCoherence) := by
      simpa only [Nat.cast_ofNat] using hα_half_lt
    exact ⟨by norm_num, hlt, by norm_num, hlt⟩
  have hcontr_diag : ∀ t : ℕ, |1 - α t * (1 - α t)| ≤ (3 / 4 : ℝ) := fun _ ↦ by
    dsimp [α]; norm_num
  have hsmall : ((2 : ℕ) : ℝ) * coherentOvercompleteDict.generalizedMutualCoherence ≤
      (1 - (3 / 4 : ℝ)) / 80 := by
    norm_num
    linarith
  obtain ⟨cSeq, cMax, hcMax0, hcMax_log, hcSeq, hconv⟩ :=
    elista_linear_convergence hW zero_le_one hsched hk_mono hα_range
      (by norm_num : (3 / 4 : ℝ) < 1) hcontr_diag hsmall
  have hcMax_log' : cMax ≤ Real.log (7 / 8 : ℝ) := by
    refine hcMax_log.trans_eq ?_
    norm_num
  refine ⟨hμ_pos, hxStar_mem, hl0, hxStar_ne, W, θ₁, θ₂, hW, hsched, cSeq, cMax, hcMax0,
    hcMax_log', hcSeq, ?_⟩
  simpa only [Nat.cast_ofNat] using hconv

/-- Intended-domain non-degenerate witness for `Theorem 1` (`elista_linear_convergence` and
`exists_elistaThresholdSchedule`) on `coherentOvercompleteDict` (`1000000 × 1000001`) at sparsity
`s = 3`, `B = 1`, `α₁ = α₂ = 1 / 2`, `η₀ = 3 / 4`, with non-constant monotone false-positive
budgets `k₁ t = k₂ t = if t = 0 then 1 else 2`, all depths `t ≥ 1`, and a genuinely `3`-sparse
nonzero signal `xStar`. -/
theorem elista_linear_convergence_sparsity_three_witness :
    let xStar : Fin (1000 * 1000 + 1) → ℝ :=
      fun j ↦ if j.1 = 0 then 1 else if j.1 = 1 then -(1 / 2 : ℝ)
        else if j.1 = 2 then (1 / 4 : ℝ) else 0
    let k₁ : ℕ → ℕ := fun t ↦ if t = 0 then 1 else 2
    let k₂ : ℕ → ℕ := fun t ↦ if t = 0 then 1 else 2
    0 < coherentOvercompleteDict.generalizedMutualCoherence ∧
    xStar ∈ boundedSparseSet (1 : ℝ) 3 ∧
    l0Norm xStar = 3 ∧
    xStar ≠ 0 ∧
    k₁ 0 ≠ k₁ 1 ∧
    (∀ t : ℕ, 0 < k₁ t ∧ k₁ t < 3 ∧ 0 < k₂ t ∧ k₂ t < 3) ∧
    (∀ t : ℕ, k₂ t ≤ k₁ (t + 1) ∧ k₂ t ≤ k₂ (t + 1)) ∧
    ∃ (W : ℕ → Matrix (Fin (1000 * 1000 + 1)) (Fin (1000 * 1000)) ℝ) (θ₁ θ₂ : ℕ → ℝ),
      (∀ t : ℕ, W t ∈ coherentOvercompleteDict.optimalCoherenceWeights) ∧
      IsElistaThresholdSchedule coherentOvercompleteDict W
        (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) θ₁ θ₂ k₁ k₂ 1 3 0 ∧
      ∃ (cSeq : ℕ → ℝ) (cMax : ℝ),
        cMax < 0 ∧
        cMax ≤ Real.log (7 / 8 : ℝ) ∧
        (∀ i : ℕ, cSeq i ≤ cMax) ∧
        ∀ (t : ℕ) (ht : 1 ≤ t),
          (∃ kt ktMid : ℕ, 0 < kt ∧ kt < 3 ∧ 0 < ktMid ∧ ktMid < 3 ∧
            ∀ z ∈ boundedSparseSet (1 : ℝ) 3,
              falsePositiveCard
                (elistaSeq coherentOvercompleteDict W
                  (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) θ₁ θ₂
                  (noiselessObservation coherentOvercompleteDict z) 0 t) z ≤ kt ∧
              falsePositiveCard
                (elistaMidSeq coherentOvercompleteDict W
                  (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) θ₁ θ₂
                  (noiselessObservation coherentOvercompleteDict z) 0 t) z ≤ ktMid) ∧
          let c := (Finset.range t).sup' ⟨0, Finset.mem_range.mpr ht⟩ cSeq
          c ≤ cMax ∧ c < 0 ∧
          ∀ z ∈ boundedSparseSet (1 : ℝ) 3,
            Real.sqrt (∑ j : Fin (1000 * 1000 + 1),
                (elistaSeq coherentOvercompleteDict W
                  (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) θ₁ θ₂
                  (noiselessObservation coherentOvercompleteDict z) 0 t j - z j) ^ 2) ≤
              (3 : ℝ) * 1 * Real.exp (∑ i ∈ Finset.range t, cSeq i) ∧
            (3 : ℝ) * 1 * Real.exp (∑ i ∈ Finset.range t, cSeq i) ≤
              (3 : ℝ) * 1 * Real.exp (c * (t : ℝ)) ∧
            (3 : ℝ) * 1 * Real.exp (c * (t : ℝ)) ≤
              (3 : ℝ) * 1 * Real.exp (cMax * (t : ℝ)) := by
  intro xStar k₁ k₂
  classical
  have hq : 1 ≤ 1000 := by omega
  have hμ_pos : 0 < coherentOvercompleteDict.generalizedMutualCoherence := by
    rw [coherentOvercompleteDict_def]
    exact overcompleteDict_generalizedMutualCoherence_pos hq
  have hμ_le : coherentOvercompleteDict.generalizedMutualCoherence ≤ 1 / 1000 := by
    rw [coherentOvercompleteDict_def]
    simpa using overcompleteDict_generalizedMutualCoherence_le hq
  have hl0 : l0Norm xStar = 3 := by
    let j₀ : Fin (1000 * 1000 + 1) := ⟨0, by omega⟩
    let j₁ : Fin (1000 * 1000 + 1) := ⟨1, by omega⟩
    let j₂ : Fin (1000 * 1000 + 1) := ⟨2, by omega⟩
    have hj01 : j₀ ≠ j₁ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [j₀, j₁] at hv
    have hj02 : j₀ ≠ j₂ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [j₀, j₂] at hv
    have hj12 : j₁ ≠ j₂ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [j₁, j₂] at hv
    have hfilt :
        (Finset.univ.filter fun j : Fin (1000 * 1000 + 1) ↦ xStar j ≠ 0) =
          {j₀, j₁, j₂} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        by_cases h0 : j.1 = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases h1 : j.1 = 1
          · exact Or.inr (Or.inl (Fin.ext h1))
          · by_cases h2 : j.1 = 2
            · exact Or.inr (Or.inr (Fin.ext h2))
            · exfalso
              have hx0 : xStar j = 0 := by
                dsimp [xStar]
                split_ifs <;> first | contradiction | rfl
              exact hx hx0
      · rintro (rfl | rfl | rfl)
        · simp [xStar, j₀]
        · dsimp [xStar, j₁]
          norm_num
        · dsimp [xStar, j₂]
          norm_num
    have hcard : ({j₀, j₁, j₂} : Finset (Fin (1000 * 1000 + 1))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hj01, hj02]), Finset.card_pair hj12]
    rw [l0Norm_def]
    convert (congrArg Finset.card hfilt).trans hcard
  have hxStar_mem : xStar ∈ boundedSparseSet (1 : ℝ) 3 := by
    rw [mem_boundedSparseSet_iff]
    refine ⟨fun j ↦ ?_, hl0.le⟩
    dsimp only [xStar]
    split_ifs <;> norm_num
  have hxStar_ne : xStar ≠ 0 := by
    intro h0
    have h := congr_fun h0 ⟨0, by omega⟩
    norm_num [xStar] at h
  have hk_nonconst : k₁ 0 ≠ k₁ 1 := by
    dsimp [k₁]
    omega
  have hk : ∀ t : ℕ, 0 < k₁ t ∧ k₁ t < 3 ∧ 0 < k₂ t ∧ k₂ t < 3 := by
    intro t
    dsimp [k₁, k₂]
    split_ifs <;> omega
  have hk_mono : ∀ t : ℕ, k₂ t ≤ k₁ (t + 1) ∧ k₂ t ≤ k₂ (t + 1) := by
    intro t
    dsimp [k₁, k₂]
    split_ifs <;> omega
  have hcol : ∀ j : Fin (1000 * 1000 + 1),
      ‖coherentOvercompleteDict.colEuclidean j‖ = 1 := by
    rw [coherentOvercompleteDict_def]
    exact overcompleteDict_col_norm hq
  obtain ⟨W₀, hW₀⟩ := Matrix.nonempty_optimalCoherenceWeights hcol
  let W : ℕ → Matrix (Fin (1000 * 1000 + 1)) (Fin (1000 * 1000)) ℝ := fun _ ↦ W₀
  let α : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hW : ∀ t : ℕ, W t ∈ coherentOvercompleteDict.optimalCoherenceWeights := fun _ ↦ hW₀
  obtain ⟨θ₁, θ₂, hsched⟩ :=
    exists_elistaThresholdSchedule coherentOvercompleteDict W α α k₁ k₂ 1 3 0 hk
  have hα_half_lt : (1 / 2 : ℝ) <
      2 / (1 + (2 * (3 : ℝ) - 1) * coherentOvercompleteDict.generalizedMutualCoherence) := by
    have hdenom_pos : 0 < 1 + (2 * (3 : ℝ) - 1) *
        coherentOvercompleteDict.generalizedMutualCoherence := by linarith
    rw [lt_div_iff₀ hdenom_pos]
    linarith
  have hα_range : ∀ t : ℕ,
      0 < α t ∧
        α t < 2 / (1 + (2 * ((3 : ℕ) : ℝ) - 1) *
          coherentOvercompleteDict.generalizedMutualCoherence) ∧
      0 < α t ∧
        α t < 2 / (1 + (2 * ((3 : ℕ) : ℝ) - 1) *
          coherentOvercompleteDict.generalizedMutualCoherence) := by
    intro _
    have hlt : (1 / 2 : ℝ) < 2 / (1 + (2 * ((3 : ℕ) : ℝ) - 1) *
        coherentOvercompleteDict.generalizedMutualCoherence) := by
      simpa only [Nat.cast_ofNat] using hα_half_lt
    exact ⟨by norm_num, hlt, by norm_num, hlt⟩
  have hcontr_diag : ∀ t : ℕ, |1 - α t * (1 - α t)| ≤ (3 / 4 : ℝ) := fun _ ↦ by
    dsimp [α]; norm_num
  have hsmall : ((3 : ℕ) : ℝ) * coherentOvercompleteDict.generalizedMutualCoherence ≤
      (1 - (3 / 4 : ℝ)) / 80 := by
    norm_num
    linarith
  obtain ⟨cSeq, cMax, hcMax0, hcMax_log, hcSeq, hconv⟩ :=
    elista_linear_convergence hW zero_le_one hsched hk_mono hα_range
      (by norm_num : (3 / 4 : ℝ) < 1) hcontr_diag hsmall
  have hcMax_log' : cMax ≤ Real.log (7 / 8 : ℝ) := by
    refine hcMax_log.trans_eq ?_
    norm_num
  refine ⟨hμ_pos, hxStar_mem, hl0, hxStar_ne, hk_nonconst, hk, hk_mono, W, θ₁, θ₂, hW, hsched,
    cSeq, cMax, hcMax0, hcMax_log', hcSeq, ?_⟩
  simpa only [Nat.cast_ofNat] using hconv

/-- Non-degenerate witness instantiating `photometricStereoNullProj_mulVec_obs_eq` and
`photometricStereo_normal_recover` (Section 4.2) on an overdetermined `4 × 3` full-column-rank
lighting matrix `L`, nonzero albedo `ρ = 2`, unit surface normal `w`, and nonzero sparse outlier
`e`. -/
theorem photometricStereo_normal_recover_witness :
    let L : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let w : Fin 3 → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
    let e : Fin 4 → ℝ := fun i ↦ if i.1 = 3 then 5 else 0
    let o : Fin 4 → ℝ := photometricStereoObservation (2 : ℝ) L w e
    (∑ j : Fin 3, w j ^ 2) = 1 ∧
    e ≠ 0 ∧
    Function.Injective L.mulVec ∧
    (photometricStereoNullProj L).mulVec o = (photometricStereoNullProj L).mulVec e ∧
    (2 : ℝ)⁻¹ • (L.pinv.mulVec (o - e)) = w := by
  intro L w e o
  have hw_unit : (∑ j : Fin 3, w j ^ 2) = 1 := by
    simp [w]
  have he_ne : e ≠ 0 := by
    intro h0
    have h3 := congr_fun h0 ⟨3, by omega⟩
    norm_num [e] at h3
  have hL : Function.Injective L.mulVec := by
    intro u v huv
    ext j
    have hrow := congr_fun huv ⟨j.1, by omega⟩
    have hLmul : ∀ x : Fin 3 → ℝ, L.mulVec x ⟨j.1, by omega⟩ = x j := by
      intro x
      simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        have hne : j.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
        simp [hne]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hLmul u, hLmul v] at hrow
    exact hrow
  have ho : o = (2 : ℝ) • (L.mulVec w) + e := photometricStereoObservation_def (2 : ℝ) L w e
  exact ⟨hw_unit, he_ne, hL, photometricStereoNullProj_mulVec_obs_eq ho,
    photometricStereo_normal_recover (by norm_num : (2 : ℝ) ≠ 0) hL ho⟩

end Witness

end Papers.arxiv_2106_11970
