module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Klaassen, "A Note on High-Dimensional Confidence Regions", arXiv:2105.09028 (2021-05-19,
manuscript version August 2020), https://arxiv.org/abs/2105.09028. Original paper copyright (c)
2021 Sven Klaassen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_09028.Simulation

/-!
# Asymptotic Sharpness and Simulation Parameters (`arXiv:2105.09028`)

Continues `Papers.arxiv_2105_09028.Simulation` for the simulation study of Sven Klaassen's
*A Note on High-Dimensional Confidence Regions* (`arXiv:2105.09028`, Section `Simulation`),
establishing:

1. **Asymptotic sharpness as `d → ∞`**: both `‖ar1CorrMatrix (d + 1) c‖` and
   `λ_max(ar1CorrMatrix (d + 1) c)` converge to `(1 + c) / (1 - c)` as `d → ∞`.
2. **Concrete simulation parameters**: exact spectral enclosure, asymptotic limits, and positive
   definiteness for `c₁ = 0` (eigenvalue `1`, limit `1`), `c₂ = 1 / 2` (`[1 / 3, 3]`, limit `3`),
   and `c₃ = 9 / 10` (`[1 / 19, 19]`, limit `19`).

## Main declarations

- `Papers.arxiv_2105_09028.tendsto_max_eigenvalue_ar1CorrMatrix`,
  `Papers.arxiv_2105_09028.tendsto_l2_opNorm_ar1CorrMatrix`.
- `Papers.arxiv_2105_09028.eigenvalues_ar1CorrMatrix_zero`,
  `Papers.arxiv_2105_09028.tendsto_max_eigenvalue_ar1CorrMatrix_zero`,
  `Papers.arxiv_2105_09028.tendsto_l2_opNorm_ar1CorrMatrix_zero`,
  `Papers.arxiv_2105_09028.posDef_ar1CorrMatrix_zero`.
- `Papers.arxiv_2105_09028.eigenvalues_ar1CorrMatrix_half`,
  `Papers.arxiv_2105_09028.tendsto_max_eigenvalue_ar1CorrMatrix_half`,
  `Papers.arxiv_2105_09028.tendsto_l2_opNorm_ar1CorrMatrix_half`,
  `Papers.arxiv_2105_09028.posDef_ar1CorrMatrix_half`.
- `Papers.arxiv_2105_09028.eigenvalues_ar1CorrMatrix_nine_tenths`,
  `Papers.arxiv_2105_09028.tendsto_max_eigenvalue_ar1CorrMatrix_nine_tenths`,
  `Papers.arxiv_2105_09028.tendsto_l2_opNorm_ar1CorrMatrix_nine_tenths`,
  `Papers.arxiv_2105_09028.posDef_ar1CorrMatrix_nine_tenths`.

## Source correspondence

- `HDCR/simulation.tex` (`\section{Simulation}`, lines 5–16):
  - Sharpness `\lambda_{\max}(\Sigma_l) \xrightarrow{d \to \infty} (1 + c_l)/(1 - c_l)`:
    `Papers.arxiv_2105_09028.tendsto_l2_opNorm_ar1CorrMatrix`,
    `Papers.arxiv_2105_09028.tendsto_max_eigenvalue_ar1CorrMatrix`.
  - Concrete parameters `c_1 = 0`, `c_2 = 0.5`, `c_3 = 0.9`:
    `Papers.arxiv_2105_09028.eigenvalues_ar1CorrMatrix_zero`,
    `Papers.arxiv_2105_09028.eigenvalues_ar1CorrMatrix_half`,
    `Papers.arxiv_2105_09028.eigenvalues_ar1CorrMatrix_nine_tenths` and their limit and
    positivity companions.

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_09028

open Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology

/-! ### Sharpness limit as `d → ∞` -/

private lemma sum_all_ar1CorrMatrix_ge (d : ℕ) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    ((d : ℝ) + 1) * ((1 + c) / (1 - c)) - 2 * c / (1 - c) ^ 2 ≤
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ar1CorrMatrix (d + 1) c i j := by
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc.2
  have h1c_ne : 1 - c ≠ 0 := h1c_pos.ne'
  have hrow_eq : ∀ i : Fin (d + 1),
      ∑ j : Fin (d + 1), ar1CorrMatrix (d + 1) c i j =
        (1 + c) / (1 - c) - (c / (1 - c)) * (c ^ i.1 + c ^ (d - i.1)) := by
    intro i
    rw [sum_ar1CorrMatrix_row]
    have hsub : d + 1 - 1 - i.1 = d - i.1 := by omega
    rw [hsub, geom_sum_succ_eq c hc.2.ne i.1, geom_sum_succ_eq c hc.2.ne (d - i.1)]
    field_simp
    ring
  simp_rw [hrow_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hpow1 : ∑ i : Fin (d + 1), c ^ i.1 ≤ 1 / (1 - c) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ c ^ k) (d + 1), geom_sum_eq hc.2.ne]
    have hle : 1 - c ^ (d + 1) ≤ 1 := sub_le_self 1 (pow_nonneg hc.1 _)
    have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc.2.ne
    have hrew : (c ^ (d + 1) - 1) / (c - 1) = (1 - c ^ (d + 1)) / (1 - c) := by
      field_simp
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hle h1c_pos.le
  have hpow2 : ∑ i : Fin (d + 1), c ^ (d - i.1) ≤ 1 / (1 - c) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ c ^ (d - k)) (d + 1)]
    have href :
        ∑ k ∈ Finset.range (d + 1), c ^ (d - k) = ∑ k ∈ Finset.range (d + 1), c ^ k := by
      simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun k ↦ c ^ k) (d + 1)
    rw [href, ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ c ^ k) (d + 1)]
    exact hpow1
  have hcoeff : 0 ≤ c / (1 - c) := div_nonneg hc.1 h1c_pos.le
  have hsum_le :
      (c / (1 - c)) * (∑ i : Fin (d + 1), c ^ i.1 + ∑ i : Fin (d + 1), c ^ (d - i.1)) ≤
        2 * c / (1 - c) ^ 2 := by
    calc
      (c / (1 - c)) * (∑ i : Fin (d + 1), c ^ i.1 + ∑ i : Fin (d + 1), c ^ (d - i.1))
          ≤ (c / (1 - c)) * (1 / (1 - c) + 1 / (1 - c)) :=
            mul_le_mul_of_nonneg_left (add_le_add hpow1 hpow2) hcoeff
      _ = 2 * c / (1 - c) ^ 2 := by
          field_simp
          ring
  linarith

private lemma dotProduct_mulVec_le_sup'_eigenvalues {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : A.IsHermitian)
    (v : Fin (d + 1) → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues * (v ⬝ᵥ v) := by
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := hA.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.prop
  have hspec : A = U * diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hA.spectral_theorem
  let w : Fin (d + 1) → ℝ := Uᵀ *ᵥ v
  have hww : w ⬝ᵥ w = v ⬝ᵥ v := by
    calc
      w ⬝ᵥ w = (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := rfl
      _ = ((Uᵀ *ᵥ v) ᵥ* Uᵀ) ⬝ᵥ v := by rw [dotProduct_mulVec]
      _ = (U *ᵥ (Uᵀ *ᵥ v)) ⬝ᵥ v := by rw [← mulVec_transpose, transpose_transpose]
      _ = ((U * Uᵀ) *ᵥ v) ⬝ᵥ v := by rw [mulVec_mulVec]
      _ = v ⬝ᵥ v := by rw [hU, one_mulVec]
  have hvAv : v ⬝ᵥ (A *ᵥ v) = ∑ k : Fin (d + 1), hA.eigenvalues k * w k ^ 2 := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    change w ⬝ᵥ (diagonal hA.eigenvalues *ᵥ w) = _
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hvAv, ← hww]
  calc
    ∑ k : Fin (d + 1), hA.eigenvalues k * w k ^ 2
        ≤ ∑ k : Fin (d + 1), Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues * w k ^ 2 :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' hA.eigenvalues (Finset.mem_univ k))
              (sq_nonneg _)
    _ = Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues * (w ⬝ᵥ w) := by
        rw [← Finset.mul_sum]
        simp only [dotProduct, sq]

private lemma sup'_eigenvalues_le_l2_opNorm {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : A.IsHermitian) :
    Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues ≤ ‖A‖ :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    (le_abs_self _).trans (abs_eigenvalue_le_l2_opNorm hA i)

private lemma ar1CorrMatrix_sandwich_for_limit {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) (d : ℕ) :
    (1 + c) / (1 - c) - (2 * c / (1 - c) ^ 2) / ((d : ℝ) + 1) ≤
      Finset.univ.sup' Finset.univ_nonempty (isHermitian_ar1CorrMatrix (d + 1) c).eigenvalues ∧
    Finset.univ.sup' Finset.univ_nonempty (isHermitian_ar1CorrMatrix (d + 1) c).eigenvalues ≤
      ‖ar1CorrMatrix (d + 1) c‖ ∧
    ‖ar1CorrMatrix (d + 1) c‖ ≤ (1 + c) / (1 - c) := by
  let v : Fin (d + 1) → ℝ := fun _ ↦ 1
  have hvv : v ⬝ᵥ v = (d : ℝ) + 1 := by
    simp [v, dotProduct]
  have hsum :
      v ⬝ᵥ (ar1CorrMatrix (d + 1) c *ᵥ v) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ar1CorrMatrix (d + 1) c i j := by
    simp [v, dotProduct, mulVec]
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hlow_mul :
      ((d : ℝ) + 1) * ((1 + c) / (1 - c)) - 2 * c / (1 - c) ^ 2 ≤
        Finset.univ.sup' Finset.univ_nonempty (isHermitian_ar1CorrMatrix (d + 1) c).eigenvalues *
          ((d : ℝ) + 1) := by
    calc
      ((d : ℝ) + 1) * ((1 + c) / (1 - c)) - 2 * c / (1 - c) ^ 2
          ≤ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ar1CorrMatrix (d + 1) c i j :=
            sum_all_ar1CorrMatrix_ge d hc
      _ = v ⬝ᵥ (ar1CorrMatrix (d + 1) c *ᵥ v) := hsum.symm
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
            (isHermitian_ar1CorrMatrix (d + 1) c).eigenvalues * (v ⬝ᵥ v) :=
            dotProduct_mulVec_le_sup'_eigenvalues (isHermitian_ar1CorrMatrix (d + 1) c) v
      _ = Finset.univ.sup' Finset.univ_nonempty
            (isHermitian_ar1CorrMatrix (d + 1) c).eigenvalues * ((d : ℝ) + 1) := by rw [hvv]
  have hlow :
      (1 + c) / (1 - c) - (2 * c / (1 - c) ^ 2) / ((d : ℝ) + 1) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (isHermitian_ar1CorrMatrix (d + 1) c).eigenvalues := by
    have hdiv := div_le_div_of_nonneg_right hlow_mul hd_pos.le
    have hne : (d : ℝ) + 1 ≠ 0 := hd_pos.ne'
    calc
      (1 + c) / (1 - c) - (2 * c / (1 - c) ^ 2) / ((d : ℝ) + 1)
          = (((d : ℝ) + 1) * ((1 + c) / (1 - c)) - 2 * c / (1 - c) ^ 2) / ((d : ℝ) + 1) := by
            field_simp
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
            (isHermitian_ar1CorrMatrix (d + 1) c).eigenvalues * ((d : ℝ) + 1) / ((d : ℝ) + 1) :=
            hdiv
      _ = Finset.univ.sup' Finset.univ_nonempty
            (isHermitian_ar1CorrMatrix (d + 1) c).eigenvalues := by
            field_simp
  exact ⟨hlow, sup'_eigenvalues_le_l2_opNorm (isHermitian_ar1CorrMatrix (d + 1) c),
    l2_opNorm_ar1CorrMatrix_le (d + 1) hc⟩

private lemma tendsto_ar1CorrMatrix_lower {c : ℝ} :
    Tendsto (fun d : ℕ ↦ (1 + c) / (1 - c) - (2 * c / (1 - c) ^ 2) / ((d : ℝ) + 1))
      atTop (𝓝 ((1 + c) / (1 - c))) := by
  have h0 : Tendsto (fun d : ℕ ↦ (2 * c / (1 - c) ^ 2) / ((d : ℝ) + 1)) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (2 * c / (1 - c) ^ 2)
    simpa [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).mpr h
  simpa only [sub_zero] using tendsto_const_nhds.sub h0

/-- Sharpness of the maximum eigenvalue bound: for `c ∈ [0, 1)`,
`λ_max(ar1CorrMatrix (d + 1) c) → (1 + c) / (1 - c)` as `d → ∞`. -/
theorem tendsto_max_eigenvalue_ar1CorrMatrix {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto
      (fun d : ℕ ↦
        Finset.univ.sup' Finset.univ_nonempty (isHermitian_ar1CorrMatrix (d + 1) c).eigenvalues)
      atTop (𝓝 ((1 + c) / (1 - c))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_ar1CorrMatrix_lower tendsto_const_nhds
    (fun d ↦ (ar1CorrMatrix_sandwich_for_limit hc d).1)
    (fun d ↦ (ar1CorrMatrix_sandwich_for_limit hc d).2.1.trans
      (ar1CorrMatrix_sandwich_for_limit hc d).2.2)

/-- Sharpness of the Euclidean operator norm bound: for `c ∈ [0, 1)`,
`‖ar1CorrMatrix (d + 1) c‖ → (1 + c) / (1 - c)` as `d → ∞`. -/
theorem tendsto_l2_opNorm_ar1CorrMatrix {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun d : ℕ ↦ ‖ar1CorrMatrix (d + 1) c‖) atTop (𝓝 ((1 + c) / (1 - c))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_ar1CorrMatrix_lower tendsto_const_nhds
    (fun d ↦ (ar1CorrMatrix_sandwich_for_limit hc d).1.trans
      (ar1CorrMatrix_sandwich_for_limit hc d).2.1)
    (fun d ↦ (ar1CorrMatrix_sandwich_for_limit hc d).2.2)

/-! ### Concrete instantiations for `c₁ = 0`, `c₂ = 1 / 2`, `c₃ = 9 / 10` -/

/-- At `c₁ = 0`, every eigenvalue of `ar1CorrMatrix d 0` equals `1`. -/
theorem eigenvalues_ar1CorrMatrix_zero (d : ℕ) (i : Fin d) :
    (isHermitian_ar1CorrMatrix d 0).eigenvalues i = 1 := by
  have hc : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hmem := eigenvalues_ar1CorrMatrix_mem_Icc d hc i
  rw [show ((1 - (0 : ℝ)) / (1 + 0)) = 1 by norm_num,
    show ((1 + (0 : ℝ)) / (1 - 0)) = 1 by norm_num] at hmem
  exact le_antisymm hmem.2 hmem.1

/-- At `c₁ = 0`, `λ_max(ar1CorrMatrix (d + 1) 0) → 1` as `d → ∞`. -/
theorem tendsto_max_eigenvalue_ar1CorrMatrix_zero :
    Tendsto
      (fun d : ℕ ↦
        Finset.univ.sup' Finset.univ_nonempty (isHermitian_ar1CorrMatrix (d + 1) 0).eigenvalues)
      atTop (𝓝 1) := by
  simpa using tendsto_max_eigenvalue_ar1CorrMatrix (c := 0) ⟨le_rfl, zero_lt_one⟩

/-- At `c₁ = 0`, `‖ar1CorrMatrix (d + 1) 0‖ → 1` as `d → ∞`. -/
theorem tendsto_l2_opNorm_ar1CorrMatrix_zero :
    Tendsto (fun d : ℕ ↦ ‖ar1CorrMatrix (d + 1) 0‖) atTop (𝓝 1) := by
  simp

/-- At `c₁ = 0`, `ar1CorrMatrix d 0` is positive definite. -/
theorem posDef_ar1CorrMatrix_zero (d : ℕ) : (ar1CorrMatrix d 0).PosDef :=
  posDef_ar1CorrMatrix d ⟨le_rfl, zero_lt_one⟩

/-- At `c₂ = 1 / 2`, every eigenvalue of `ar1CorrMatrix d (1 / 2)` lies in `[1 / 3, 3]`. -/
theorem eigenvalues_ar1CorrMatrix_half (d : ℕ) (i : Fin d) :
    (isHermitian_ar1CorrMatrix d (1 / 2)).eigenvalues i ∈ Set.Icc (1 / 3 : ℝ) 3 := by
  have hc : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  have hmem := eigenvalues_ar1CorrMatrix_mem_Icc d hc i
  norm_num at hmem
  exact hmem

/-- At `c₂ = 1 / 2`, `λ_max(ar1CorrMatrix (d + 1) (1 / 2)) → 3` as `d → ∞`. -/
theorem tendsto_max_eigenvalue_ar1CorrMatrix_half :
    Tendsto
      (fun d : ℕ ↦
        Finset.univ.sup' Finset.univ_nonempty
          (isHermitian_ar1CorrMatrix (d + 1) (1 / 2)).eigenvalues)
      atTop (𝓝 3) := by
  have hc : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  have h := tendsto_max_eigenvalue_ar1CorrMatrix hc
  norm_num at h
  exact h

/-- At `c₂ = 1 / 2`, `‖ar1CorrMatrix (d + 1) (1 / 2)‖ → 3` as `d → ∞`. -/
theorem tendsto_l2_opNorm_ar1CorrMatrix_half :
    Tendsto (fun d : ℕ ↦ ‖ar1CorrMatrix (d + 1) (1 / 2)‖) atTop (𝓝 3) := by
  have hc : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  have h := tendsto_l2_opNorm_ar1CorrMatrix hc
  norm_num at h
  exact h

/-- At `c₂ = 1 / 2`, `ar1CorrMatrix d (1 / 2)` is positive definite. -/
theorem posDef_ar1CorrMatrix_half (d : ℕ) : (ar1CorrMatrix d (1 / 2)).PosDef :=
  posDef_ar1CorrMatrix d (by constructor <;> norm_num)

/-- At `c₃ = 9 / 10`, every eigenvalue of `ar1CorrMatrix d (9 / 10)` lies in `[1 / 19, 19]`. -/
theorem eigenvalues_ar1CorrMatrix_nine_tenths (d : ℕ) (i : Fin d) :
    (isHermitian_ar1CorrMatrix d (9 / 10)).eigenvalues i ∈ Set.Icc (1 / 19 : ℝ) 19 := by
  have hc : (9 / 10 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  have hmem := eigenvalues_ar1CorrMatrix_mem_Icc d hc i
  norm_num at hmem
  exact hmem

/-- At `c₃ = 9 / 10`, `λ_max(ar1CorrMatrix (d + 1) (9 / 10)) → 19` as `d → ∞`. -/
theorem tendsto_max_eigenvalue_ar1CorrMatrix_nine_tenths :
    Tendsto
      (fun d : ℕ ↦
        Finset.univ.sup' Finset.univ_nonempty
          (isHermitian_ar1CorrMatrix (d + 1) (9 / 10)).eigenvalues)
      atTop (𝓝 19) := by
  have hc : (9 / 10 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  have h := tendsto_max_eigenvalue_ar1CorrMatrix hc
  norm_num at h
  exact h

/-- At `c₃ = 9 / 10`, `‖ar1CorrMatrix (d + 1) (9 / 10)‖ → 19` as `d → ∞`. -/
theorem tendsto_l2_opNorm_ar1CorrMatrix_nine_tenths :
    Tendsto (fun d : ℕ ↦ ‖ar1CorrMatrix (d + 1) (9 / 10)‖) atTop (𝓝 19) := by
  have hc : (9 / 10 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  have h := tendsto_l2_opNorm_ar1CorrMatrix hc
  norm_num at h
  exact h

/-- At `c₃ = 9 / 10`, `ar1CorrMatrix d (9 / 10)` is positive definite. -/
theorem posDef_ar1CorrMatrix_nine_tenths (d : ℕ) : (ar1CorrMatrix d (9 / 10)).PosDef :=
  posDef_ar1CorrMatrix d (by constructor <;> norm_num)

end Papers.arxiv_2105_09028
