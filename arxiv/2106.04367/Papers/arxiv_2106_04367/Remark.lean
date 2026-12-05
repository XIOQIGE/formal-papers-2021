module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiwei Xu, Yingzhou Lee, "New discovery of
   a conversion of generalized singular values", arXiv:2106.04367 (v1),
   https://arxiv.org/abs/2106.04367. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_04367.Properties

/-!
# One-Sided GSV Computation (Remark 3.1)

This module formalizes Remark 3.1 from Weiwei Xu and Yingzhou Lee, *New discovery of a conversion
of generalized singular values* (`arXiv:2106.04367v1`), showing that because
`\alpha_i^2 + \beta_i^2 = 1`, all generalized singular values `(\alpha_i, \beta_i)` can be
recovered solely from the singular values `\gamma` of `L₁` when `m ≤ p`, or solely from the
singular values `\theta` of `L₂` when `p ≤ m`.

## Main declarations

* `Papers.arxiv_2106_04367.gsvBeta_eq_sqrt_one_sub_gsvAlpha_sq`:
  `\beta_i = \sqrt{1 - \alpha_i^2}`.
* `Papers.arxiv_2106_04367.gsvAlpha_eq_sqrt_one_sub_gsvBeta_sq`:
  `\alpha_i = \sqrt{1 - \beta_i^2}`.
* `Papers.arxiv_2106_04367.gsv_from_L₁`: both `\alpha_i` and `\beta_i` are determined solely by
  the singular values `\gamma` of `L₁` (used in Remark 3.1 when `m ≤ p`).
* `Papers.arxiv_2106_04367.gsv_from_L₂`: both `\beta_i` and `\alpha_i` are determined solely by
  the singular values `\theta` of `L₂` (used in Remark 3.1 when `p ≤ m`).

## Source correspondence

Corresponds to Remark 3.1 (`template.tex:114-118`) of `template.tex`
(`arXiv:2106.04367v1`).
-/

public section

namespace Papers.arxiv_2106_04367

section Remark31

variable {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}

/-- **Remark 3.1 (`template.tex:116`)**: `\beta_i = \sqrt{1 - \alpha_i^2}`. -/
theorem gsvBeta_eq_sqrt_one_sub_gsvAlpha_sq {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    gsvBeta hAB i = Real.sqrt (1 - gsvAlpha hAB i ^ 2) := by
  have h1 : 1 - gsvAlpha hAB i ^ 2 = gsvBeta hAB i ^ 2 := by
    linarith [gsvAlpha_sq_add_gsvBeta_sq hAB i]
  rw [h1, Real.sqrt_sq (gsvBeta_nonneg hAB i)]

/-- **Remark 3.1 (`template.tex:116`)**: `\alpha_i = \sqrt{1 - \beta_i^2}`. -/
theorem gsvAlpha_eq_sqrt_one_sub_gsvBeta_sq {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    gsvAlpha hAB i = Real.sqrt (1 - gsvBeta hAB i ^ 2) := by
  have h1 : 1 - gsvBeta hAB i ^ 2 = gsvAlpha hAB i ^ 2 := by
    linarith [gsvAlpha_sq_add_gsvBeta_sq hAB i]
  rw [h1, Real.sqrt_sq (gsvAlpha_nonneg hAB i)]

/-- **Remark 3.1 (`template.tex:117`)**: both `\alpha_i` and `\beta_i` for every `i : Fin n` are
determined solely from the singular values `\gamma` of `L₁` (applied in Remark 3.1 when `m ≤ p`). -/
theorem gsv_from_L₁ {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) (i : Fin n) :
    (if hi : i.1 < m then
      gsvAlpha hAB i = D.gamma ⟨i.1, Nat.lt_min.2 ⟨hi, i.2⟩⟩ ∧
      gsvBeta hAB i = Real.sqrt (1 - D.gamma ⟨i.1, Nat.lt_min.2 ⟨hi, i.2⟩⟩ ^ 2)
    else
      gsvAlpha hAB i = 0 ∧ gsvBeta hAB i = 1) := by
  split_ifs with hi
  · have hα := gsvAlpha_eq_gamma_of_lt hAB D i hi
    refine ⟨hα, ?_⟩
    rw [gsvBeta_eq_sqrt_one_sub_gsvAlpha_sq hAB i, hα]
  · have hα := gsvAlpha_eq_zero_of_ge hAB D i (Nat.le_of_not_lt hi)
    refine ⟨hα, ?_⟩
    rw [gsvBeta_eq_sqrt_one_sub_gsvAlpha_sq hAB i, hα]
    norm_num

/-- **Remark 3.1 (`template.tex:117-118`)**: both `\beta_i` and `\alpha_i` for every `i : Fin n`
are determined solely from the singular values `\theta` of `L₂` (applied in Remark 3.1 when
`p ≤ m`). -/
theorem gsv_from_L₂ {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) (i : Fin n) :
    (if hi : i.1 < n - p then
      gsvBeta hAB i = 0 ∧ gsvAlpha hAB i = 1
    else
      ∃ hlt : i.1 - (n - p) < p,
        gsvBeta hAB i = D.theta ⟨i.1 - (n - p), Nat.lt_min.2 ⟨hlt, by omega⟩⟩ ∧
        gsvAlpha hAB i =
          Real.sqrt (1 - D.theta ⟨i.1 - (n - p), Nat.lt_min.2 ⟨hlt, by omega⟩⟩ ^ 2)) := by
  by_cases hpn : p ≤ n
  · split_ifs with hi
    · have hβ := gsvBeta_eq_zero_of_lt hAB D hpn i hi
      refine ⟨hβ, ?_⟩
      rw [gsvAlpha_eq_sqrt_one_sub_gsvBeta_sq hAB i, hβ]
      norm_num
    · have hlt : i.1 - (n - p) < p := by omega
      let j : Fin p := ⟨i.1 - (n - p), hlt⟩
      have hi_eq : (⟨n - p + j.1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j]; omega)
      have hβ := gsvBeta_eq_theta_of_add hAB D hpn j
      rw [hi_eq] at hβ
      have hj_eq : (⟨i.1 - (n - p), Nat.lt_min.2 ⟨hlt, by omega⟩⟩ : Fin (min p n)) =
          ⟨j.1, Nat.lt_min.2 ⟨j.2, by omega⟩⟩ := rfl
      refine ⟨hlt, ?_, ?_⟩
      · simpa [hj_eq] using hβ
      · rw [gsvAlpha_eq_sqrt_one_sub_gsvBeta_sq hAB i]
        simpa [hj_eq] using congrArg (fun x ↦ Real.sqrt (1 - x ^ 2)) hβ
  · have hnp : n ≤ p := by omega
    have hnot : ¬ i.1 < n - p := by omega
    simp only [hnot, ↓reduceDIte]
    have hlt : i.1 - (n - p) < p := by omega
    have hβ := gsvBeta_eq_theta_of_le hAB D hnp i
    have hsub0 : i.1 - (n - p) = i.1 := by omega
    have hj_eq : (⟨i.1 - (n - p), Nat.lt_min.2 ⟨hlt, by omega⟩⟩ : Fin (min p n)) =
        ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hnp, i.2⟩⟩ := Fin.ext hsub0
    refine ⟨hlt, ?_, ?_⟩
    · rwa [hj_eq]
    · rw [gsvAlpha_eq_sqrt_one_sub_gsvBeta_sq hAB i, hβ, hj_eq]

/-- **Remark 3.1 (`template.tex:116-118`)**: bundled one-sided computational reduction of all
generalized singular value pairs `(\alpha_i, \beta_i)` from `L₁` when `m ≤ p` and from `L₂`
when `p ≤ m`. -/
theorem remark31_one_sided_conversion {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (hAB : IsFullColumnRankPair A B) (D : StackedSVD A B) :
    (∀ i : Fin n, gsvAlpha hAB i ^ 2 + gsvBeta hAB i ^ 2 = 1) ∧
    (m ≤ p → ∀ i : Fin n,
      if hi : i.1 < m then
        gsvAlpha hAB i = D.gamma ⟨i.1, Nat.lt_min.2 ⟨hi, i.2⟩⟩ ∧
        gsvBeta hAB i = Real.sqrt (1 - D.gamma ⟨i.1, Nat.lt_min.2 ⟨hi, i.2⟩⟩ ^ 2)
      else
        gsvAlpha hAB i = 0 ∧ gsvBeta hAB i = 1) ∧
    (p ≤ m → ∀ i : Fin n,
      if hi : i.1 < n - p then
        gsvBeta hAB i = 0 ∧ gsvAlpha hAB i = 1
      else
        ∃ hlt : i.1 - (n - p) < p,
          gsvBeta hAB i = D.theta ⟨i.1 - (n - p), Nat.lt_min.2 ⟨hlt, by omega⟩⟩ ∧
          gsvAlpha hAB i =
            Real.sqrt (1 - D.theta ⟨i.1 - (n - p), Nat.lt_min.2 ⟨hlt, by omega⟩⟩ ^ 2)) :=
  ⟨gsvAlpha_sq_add_gsvBeta_sq hAB, fun _ i ↦ gsv_from_L₁ hAB D i, fun _ i ↦ gsv_from_L₂ hAB D i⟩

end Remark31

end Papers.arxiv_2106_04367
