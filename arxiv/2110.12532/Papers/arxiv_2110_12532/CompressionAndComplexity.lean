module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswathylakshmi P, Radha Krishna Ganti,
   "Fronthaul Compression for Uplink Massive MIMO using Matrix Decomposition", arXiv:2110.12532
   (v1), https://arxiv.org/abs/2110.12532, DOI: https://doi.org/10.1109/WCNC51071.2022.9771783.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2110_12532.DFTSystemModel

/-!
# Fronthaul Compression Ratios and Iteration Complexity

Formalizes the single-user and multi-user fronthaul compression ratios (Section III, Eqs. (3) and
(8)), the comparison against principal component analysis (PCA) fronthaul compression (Section IV.A,
Eqs. (11)–(13) and Tables I–II), and the expanded pseudoinverse step and per-iteration
multiplication counts of Algorithm 1 (Section IV.C, Eq. (14) and Steps 1–3) from Aswathylakshmi P
and Radha Krishna Ganti, *Fronthaul Compression for Uplink Massive MIMO using Matrix Decomposition*
(`arXiv:2110.12532v1`).

## Main declarations

- `Papers.arxiv_2110_12532.compressionRatioSU` & `compressionRatioMU`: SU-MIMO and MU-MIMO
  fronthaul compression ratios `CR_SU = N * N_r / (N + L * N_r)` and
  `CR_MU = N * N_r / (N_u * (N + L * N_r))`.
- `Papers.arxiv_2110_12532.compressionRatioSUPCA` & `compressionRatioMUPCA`: baseline PCA
  compression ratios `CR_{SU,PCA}` and `CR_{MU,PCA}`.
- `Papers.arxiv_2110_12532.compressionRatioSU_div_pca`, `compressionRatioMU_div_pca`,
  `compressionRatioSUPCA_lt_su`, `compressionRatioMUPCA_lt_mu`,
  `tendsto_compressionRatioSU_div_pca`, and `tendsto_compressionRatioMU_div_pca`: exact ratio
  identities, strict superiority for `1 < L`, and large-`N` convergence to `L`.
- `Papers.arxiv_2110_12532.mulVec_diagonal_mul_truncatedDFT_injective` & `suUpdateH_eq_gram_inv`:
  full column rank of `diag(d) * F_L` for non-vanishing diagonal symbols and the Gram-inverse
  closed form `(X̂_k F_L)† Y_f = (Aᴴ A)⁻¹ (Aᴴ Y_f)`.
- `Papers.arxiv_2110_12532.step1MulCount`, `step2GramMulCount`, `step2ProjMulCount`,
  `step3MulCount`, `iterCoreMulCount`, and `iterCoreMulCount_le_four_mul`: exact complex
  multiplication counts and `O(L N N_r)` dominance bounds.

## Source correspondence

- Section III.A, Eq. (3): `compressionRatioSU`.
- Section III.B, Eq. (8): `compressionRatioMU`.
- Section IV.A, Eqs. (11)–(13) & Tables I–II: `compressionRatioSUPCA`, `compressionRatioMUPCA`,
  `compressionRatioSU_div_pca`, `compressionRatioMU_div_pca`, `tendsto_compressionRatioSU_div_pca`,
  `tendsto_compressionRatioMU_div_pca`, `table1_N1024_values`, `table1_N4096_values`,
  `table2_N1024_values`, `table2_N4096_values`.
- Section IV.B, Fig. 2(b): `fig2b_N4096_Nr32_values`.
- Section IV.C, Eq. (14) & Steps 1–3: `suUpdateH_eq_gram_inv`, `step1MulCount`,
  `step2GramMulCount`, `step2ProjMulCount`, `step3MulCount`, `iterCoreMulCount`,
  `iterCoreMulCount_le_four_mul`.
-/

public section

namespace Papers.arxiv_2110_12532

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### Fronthaul Compression Ratios (Eqs. (3), (8), (11), (13)) -/

/-- Single-user matrix-decomposition fronthaul compression ratio
`CR_SU = (N * N_r) / (N + L * N_r)` (Eq. (3)). -/
@[expose] noncomputable def compressionRatioSU (N Nr L : ℕ) : ℝ :=
  (N * Nr : ℝ) / (N + L * Nr)

/-- Definitional unfolding of `compressionRatioSU`. -/
theorem compressionRatioSU_def (N Nr L : ℕ) :
    compressionRatioSU N Nr L = (N * Nr : ℝ) / (N + L * Nr) := rfl

/-- Multi-user matrix-decomposition fronthaul compression ratio
`CR_MU = (N * N_r) / (N_u * (N + L * N_r))` (Eq. (8)). -/
@[expose] noncomputable def compressionRatioMU (N Nr L Nu : ℕ) : ℝ :=
  (N * Nr : ℝ) / (Nu * (N + L * Nr))

/-- Definitional unfolding of `compressionRatioMU`. -/
theorem compressionRatioMU_def (N Nr L Nu : ℕ) :
    compressionRatioMU N Nr L Nu = (N * Nr : ℝ) / (Nu * (N + L * Nr)) := rfl

/-- Single-user PCA fronthaul compression ratio
`CR_{SU,PCA} = (N * N_r) / (L * (N + N_r))` (Eq. (11)). -/
@[expose] noncomputable def compressionRatioSUPCA (N Nr L : ℕ) : ℝ :=
  (N * Nr : ℝ) / (L * (N + Nr))

/-- Definitional unfolding of `compressionRatioSUPCA`. -/
theorem compressionRatioSUPCA_def (N Nr L : ℕ) :
    compressionRatioSUPCA N Nr L = (N * Nr : ℝ) / (L * (N + Nr)) := rfl

/-- Multi-user PCA fronthaul compression ratio
`CR_{MU,PCA} = (N * N_r) / (L * N_u * (N + N_r))` (Eq. (13)). -/
@[expose] noncomputable def compressionRatioMUPCA (N Nr L Nu : ℕ) : ℝ :=
  (N * Nr : ℝ) / (L * Nu * (N + Nr))

/-- Definitional unfolding of `compressionRatioMUPCA`. -/
theorem compressionRatioMUPCA_def (N Nr L Nu : ℕ) :
    compressionRatioMUPCA N Nr L Nu = (N * Nr : ℝ) / (L * Nu * (N + Nr)) := rfl

/-- Multi-user matrix-decomposition compression ratio scales inversely with `N_u`. -/
theorem compressionRatioMU_eq_div_users (N Nr L Nu : ℕ) :
    compressionRatioMU N Nr L Nu = compressionRatioSU N Nr L / Nu := by
  rw [compressionRatioMU_def, compressionRatioSU_def, div_div, mul_comm (Nu : ℝ)]

/-- Multi-user PCA compression ratio scales inversely with `N_u`. -/
theorem compressionRatioMUPCA_eq_div_users (N Nr L Nu : ℕ) :
    compressionRatioMUPCA N Nr L Nu = compressionRatioSUPCA N Nr L / Nu := by
  rw [compressionRatioMUPCA_def, compressionRatioSUPCA_def, div_div]
  congr 1
  ring

/-- Positivity of `compressionRatioSU` for positive system dimensions. -/
theorem compressionRatioSU_pos {N Nr L : ℕ} (hN : 0 < N) (hNr : 0 < Nr) :
    0 < compressionRatioSU N Nr L := by
  rw [compressionRatioSU_def]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNr' : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  positivity

/-- Positivity of `compressionRatioSUPCA` for positive system dimensions. -/
theorem compressionRatioSUPCA_pos {N Nr L : ℕ} (hN : 0 < N) (hNr : 0 < Nr) (hL : 0 < L) :
    0 < compressionRatioSUPCA N Nr L := by
  rw [compressionRatioSUPCA_def]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNr' : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  positivity

/-- Positivity of `compressionRatioMUPCA` for positive system dimensions. -/
theorem compressionRatioMUPCA_pos {N Nr L Nu : ℕ}
    (hN : 0 < N) (hNr : 0 < Nr) (hL : 0 < L) (hNu : 0 < Nu) :
    0 < compressionRatioMUPCA N Nr L Nu := by
  rw [compressionRatioMUPCA_eq_div_users]
  exact div_pos (compressionRatioSUPCA_pos hN hNr hL) (Nat.cast_pos.mpr hNu)

/-! ### Comparison Against PCA and Large-`N` Asymptotics (Eq. (12)) -/

/-- Exact ratio `CR_SU / CR_{SU,PCA} = (L * N + L * N_r) / (N + L * N_r)` (Eq. (12)). -/
theorem compressionRatioSU_div_pca {N Nr L : ℕ} (hN : 0 < N) (hNr : 0 < Nr) (hL : 0 < L) :
    compressionRatioSU N Nr L / compressionRatioSUPCA N Nr L =
      (L * N + L * Nr : ℝ) / (N + L * Nr) := by
  rw [compressionRatioSU_def, compressionRatioSUPCA_def]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hNr' : (Nr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNr)
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hden1 : (N : ℝ) + (L : ℝ) * (Nr : ℝ) ≠ 0 := by positivity
  have hden2 : (L : ℝ) * ((N : ℝ) + (Nr : ℝ)) ≠ 0 := by positivity
  field_simp [hN', hNr', hL', hden1, hden2]

/-- Exact ratio `CR_MU / CR_{MU,PCA} = (L * N + L * N_r) / (N + L * N_r)` for `N_u > 0`. -/
theorem compressionRatioMU_div_pca {N Nr L Nu : ℕ}
    (hN : 0 < N) (hNr : 0 < Nr) (hL : 0 < L) (hNu : 0 < Nu) :
    compressionRatioMU N Nr L Nu / compressionRatioMUPCA N Nr L Nu =
      (L * N + L * Nr : ℝ) / (N + L * Nr) := by
  rw [compressionRatioMU_eq_div_users, compressionRatioMUPCA_eq_div_users]
  have hNu' : (Nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNu)
  rw [div_div_div_cancel_right₀ hNu', compressionRatioSU_div_pca hN hNr hL]

/-- Strict superiority `CR_{SU,PCA} < CR_SU` whenever `1 < L` and `0 < N, N_r`. -/
theorem compressionRatioSUPCA_lt_su {N Nr L : ℕ} (hN : 0 < N) (hNr : 0 < Nr) (hL : 1 < L) :
    compressionRatioSUPCA N Nr L < compressionRatioSU N Nr L := by
  have hLpos : 0 < L := Nat.zero_lt_of_lt hL
  have hpca : 0 < compressionRatioSUPCA N Nr L := compressionRatioSUPCA_pos hN hNr hLpos
  rw [← one_lt_div hpca, compressionRatioSU_div_pca hN hNr hLpos]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNr' : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  have hL' : (1 : ℝ) < L := Nat.one_lt_cast.mpr hL
  have hden : (0 : ℝ) < (N : ℝ) + (L : ℝ) * (Nr : ℝ) := by positivity
  rw [one_lt_div hden]
  nlinarith

/-- Strict superiority `CR_{MU,PCA} < CR_MU` whenever `1 < L` and `0 < N, N_r, N_u`. -/
theorem compressionRatioMUPCA_lt_mu {N Nr L Nu : ℕ}
    (hN : 0 < N) (hNr : 0 < Nr) (hL : 1 < L) (hNu : 0 < Nu) :
    compressionRatioMUPCA N Nr L Nu < compressionRatioMU N Nr L Nu := by
  rw [compressionRatioMUPCA_eq_div_users, compressionRatioMU_eq_div_users]
  exact div_lt_div_of_pos_right (compressionRatioSUPCA_lt_su hN hNr hL) (Nat.cast_pos.mpr hNu)

/-- Large-`N` asymptotic gain `CR_SU(N) / CR_{SU,PCA}(N) → L` as `N → ∞` (Eq. (12)). -/
theorem tendsto_compressionRatioSU_div_pca {Nr L : ℕ} (hNr : 0 < Nr) (hL : 0 < L) :
    Filter.Tendsto (fun N : ℕ ↦ compressionRatioSU N Nr L / compressionRatioSUPCA N Nr L)
      Filter.atTop (nhds (L : ℝ)) := by
  have h0 : Filter.Tendsto (fun N : ℕ ↦ ((L : ℝ) * (Nr : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnum : Filter.Tendsto (fun N : ℕ ↦ (L : ℝ) + ((L : ℝ) * (Nr : ℝ)) / (N : ℝ))
      Filter.atTop (nhds (L : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hden : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) + ((L : ℝ) * (Nr : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hlim : Filter.Tendsto
      ((fun N : ℕ ↦ (L : ℝ) + ((L : ℝ) * (Nr : ℝ)) / (N : ℝ)) /
        (fun N : ℕ ↦ (1 : ℝ) + ((L : ℝ) * (Nr : ℝ)) / (N : ℝ)))
      Filter.atTop (nhds (L : ℝ)) := by
    simpa only [div_one] using hnum.div hden one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : 0 < N := Nat.succ_le_iff.mp hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
  have hden1 : (N : ℝ) + (L : ℝ) * (Nr : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    positivity
  have hden2 : (1 : ℝ) + ((L : ℝ) * (Nr : ℝ)) / (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    positivity
  rw [compressionRatioSU_div_pca hNpos hNr hL]
  dsimp only [Pi.div_apply]
  field_simp [hN', hden1, hden2]

/-- Large-`N` asymptotic gain `CR_MU(N) / CR_{MU,PCA}(N) → L` as `N → ∞`. -/
theorem tendsto_compressionRatioMU_div_pca {Nr L Nu : ℕ}
    (hNr : 0 < Nr) (hL : 0 < L) (hNu : 0 < Nu) :
    Filter.Tendsto (fun N : ℕ ↦ compressionRatioMU N Nr L Nu / compressionRatioMUPCA N Nr L Nu)
      Filter.atTop (nhds (L : ℝ)) := by
  refine (tendsto_compressionRatioSU_div_pca hNr hL).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : 0 < N := Nat.succ_le_iff.mp hN
  rw [compressionRatioSU_div_pca hNpos hNr hL, compressionRatioMU_div_pca hNpos hNr hL hNu]

/-! ### Numerical Verification for Tables I–II and Fig. 2(b) -/

/-- Exact compression ratios in Table I (`N_r = 64, L = 12, N_u = 1`) for `N = 1024`:
`CR_SU = 256 / 7 ≈ 36.6` and `CR_{SU,PCA} = 256 / 51 ≈ 5.0`. -/
theorem table1_N1024_values :
    compressionRatioSU 1024 64 12 = 256 / 7 ∧
      compressionRatioSUPCA 1024 64 12 = 256 / 51 ∧
      36.5 < compressionRatioSU 1024 64 12 ∧ compressionRatioSU 1024 64 12 < 36.6 ∧
      5.0 < compressionRatioSUPCA 1024 64 12 ∧ compressionRatioSUPCA 1024 64 12 < 5.1 := by
  simp only [compressionRatioSU_def, compressionRatioSUPCA_def]
  norm_num

/-- Exact compression ratios in Table I (`N_r = 64, L = 12, N_u = 1`) for `N = 4096`:
`CR_SU = 1024 / 19 ≈ 53.9` and `CR_{SU,PCA} = 1024 / 195 ≈ 5.25`. -/
theorem table1_N4096_values :
    compressionRatioSU 4096 64 12 = 1024 / 19 ∧
      compressionRatioSUPCA 4096 64 12 = 1024 / 195 ∧
      53.8 < compressionRatioSU 4096 64 12 ∧ compressionRatioSU 4096 64 12 < 53.9 ∧
      5.2 < compressionRatioSUPCA 4096 64 12 ∧ compressionRatioSUPCA 4096 64 12 < 5.3 := by
  simp only [compressionRatioSU_def, compressionRatioSUPCA_def]
  norm_num

/-- Exact compression ratios in Table II (`N_r = 64, L = 12, N_u = 4`) for `N = 1024`:
`CR_MU = 64 / 7 ≈ 9.14` and `CR_{MU,PCA} = 64 / 51 ≈ 1.25`. -/
theorem table2_N1024_values :
    compressionRatioMU 1024 64 12 4 = 64 / 7 ∧
      compressionRatioMUPCA 1024 64 12 4 = 64 / 51 ∧
      9.1 < compressionRatioMU 1024 64 12 4 ∧ compressionRatioMU 1024 64 12 4 < 9.2 ∧
      1.2 < compressionRatioMUPCA 1024 64 12 4 ∧ compressionRatioMUPCA 1024 64 12 4 < 1.3 := by
  simp only [compressionRatioMU_def, compressionRatioMUPCA_def]
  norm_num

/-- Exact compression ratios in Table II (`N_r = 64, L = 12, N_u = 4`) for `N = 4096`:
`CR_MU = 256 / 19 ≈ 13.5` and `CR_{MU,PCA} = 256 / 195 ≈ 1.31`. -/
theorem table2_N4096_values :
    compressionRatioMU 4096 64 12 4 = 256 / 19 ∧
      compressionRatioMUPCA 4096 64 12 4 = 256 / 195 ∧
      13.4 < compressionRatioMU 4096 64 12 4 ∧ compressionRatioMU 4096 64 12 4 < 13.5 ∧
      1.3 < compressionRatioMUPCA 4096 64 12 4 ∧ compressionRatioMUPCA 4096 64 12 4 < 1.4 := by
  simp only [compressionRatioMU_def, compressionRatioMUPCA_def]
  norm_num

/-- Exact compression ratios for the reduced-antenna configuration in Fig. 2(b)
(`N = 4096, N_r = 32, L = 12`): `CR_SU = 1024 / 35` (`2 * CR_SU = 2048 / 35 ≈ 58.5`) and
`CR_{SU,PCA} = 1024 / 387` (`2 * CR_{SU,PCA} = 2048 / 387 ≈ 5.3`). -/
theorem fig2b_N4096_Nr32_values :
    compressionRatioSU 4096 32 12 = 1024 / 35 ∧
      compressionRatioSUPCA 4096 32 12 = 1024 / 387 ∧
      58.5 < 2 * compressionRatioSU 4096 32 12 ∧ 2 * compressionRatioSU 4096 32 12 < 58.6 ∧
      5.2 < 2 * compressionRatioSUPCA 4096 32 12 ∧
      2 * compressionRatioSUPCA 4096 32 12 < 5.3 := by
  simp only [compressionRatioSU_def, compressionRatioSUPCA_def]
  norm_num

/-! ### Expanded Pseudoinverse Update and Iteration Complexity (Section IV.C, Eq. (14)) -/

/-- For `L ≤ N` and any non-vanishing diagonal symbol vector `d : Fin N → ℂ`, the left action
`(Matrix.diagonal d * truncatedDFT N L).mulVec` is injective. -/
theorem mulVec_diagonal_mul_truncatedDFT_injective {N L : ℕ} (hLN : L ≤ N)
    {d : Fin N → ℂ} (hd : ∀ m : Fin N, d m ≠ 0) :
    Function.Injective (Matrix.diagonal d * truncatedDFT N L).mulVec := by
  intro u v huv
  apply mulVec_truncatedDFT_injective hLN
  ext m
  have hm := congrFun huv m
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal] at hm
  exact mul_left_cancel₀ (hd m) hm

/-- **Expanded Channel Update Identity (Section IV.C, Eq. (14))**: for `L ≤ N` and non-vanishing
diagonal user symbols `d`, `A = diag(d) * F_L` has full column rank, so
`A.pinv * Y_f = (Aᴴ * A)⁻¹ * (Aᴴ * Y_f)`. -/
theorem suUpdateH_eq_gram_inv {N L Nr : ℕ} (hLN : L ≤ N)
    {d : Fin N → ℂ} (hd : ∀ m : Fin N, d m ≠ 0) (Yf : Matrix (Fin N) (Fin Nr) ℂ) :
    let A := Matrix.diagonal d * truncatedDFT N L
    A.pinv * Yf = (Aᴴ * A)⁻¹ * (Aᴴ * Yf) := by
  intro A
  rw [Matrix.pinv_eq_of_mulVec_injective (mulVec_diagonal_mul_truncatedDFT_injective hLN hd),
    Matrix.mul_assoc]

/-- Step 1 multiplication count for computing `F_Lᴴ X̂_kᴴ` (Section IV.C, item 1). -/
@[expose] def step1MulCount (L N : ℕ) : ℕ := L * N

/-- Definitional unfolding of `step1MulCount`. -/
theorem step1MulCount_def (L N : ℕ) : step1MulCount L N = L * N := rfl

/-- Step 2a multiplication count for forming the `L × L` Gram matrix
`U = F_Lᴴ X̂_kᴴ X̂_k F_L` (Section IV.C, item 2). -/
@[expose] def step2GramMulCount (L N : ℕ) : ℕ := L ^ 2 * N

/-- Definitional unfolding of `step2GramMulCount`. -/
theorem step2GramMulCount_def (L N : ℕ) : step2GramMulCount L N = L ^ 2 * N := rfl

/-- Step 2b multiplication count for forming `V = F_Lᴴ X̂_kᴴ Y_f` (Section IV.C, item 2). -/
@[expose] def step2ProjMulCount (L N Nr : ℕ) : ℕ := L * N * Nr

/-- Definitional unfolding of `step2ProjMulCount`. -/
theorem step2ProjMulCount_def (L N Nr : ℕ) : step2ProjMulCount L N Nr = L * N * Nr := rfl

/-- Step 3 multiplication count for multiplying `U⁻¹` (`L × L`) by `V` (`L × N_r`)
(Section IV.C, item 3). -/
@[expose] def step3MulCount (L Nr : ℕ) : ℕ := L ^ 2 * Nr

/-- Definitional unfolding of `step3MulCount`. -/
theorem step3MulCount_def (L Nr : ℕ) : step3MulCount L Nr = L ^ 2 * Nr := rfl

/-- Total matrix-multiplication count across Steps 1–3 of Eq. (14). -/
@[expose] def iterCoreMulCount (L N Nr : ℕ) : ℕ :=
  step1MulCount L N + step2GramMulCount L N + step2ProjMulCount L N Nr + step3MulCount L Nr

/-- Definitional unfolding of `iterCoreMulCount`. -/
theorem iterCoreMulCount_def (L N Nr : ℕ) :
    iterCoreMulCount L N Nr =
      step1MulCount L N + step2GramMulCount L N + step2ProjMulCount L N Nr + step3MulCount L Nr :=
  rfl

/-- For `L < N_r` and `0 < L, N`, the Gram-matrix multiplication count `L^2 N` is strictly dominated
by `L N N_r`. -/
theorem step2GramMulCount_lt_step2ProjMulCount {L N Nr : ℕ}
    (hL : 0 < L) (hN : 0 < N) (hLNr : L < Nr) :
    step2GramMulCount L N < step2ProjMulCount L N Nr := by
  rw [step2GramMulCount_def, step2ProjMulCount_def]
  have h1 : L ^ 2 * N = (L * N) * L := by ring
  have h2 : L * N * Nr = (L * N) * Nr := rfl
  rw [h1, h2]
  exact Nat.mul_lt_mul_of_pos_left hLNr (Nat.mul_pos hL hN)

/-- For `L < N` and `0 < L, N_r`, the Step 3 multiplication count `L^2 N_r` is strictly dominated
by `L N N_r`. -/
theorem step3MulCount_lt_step2ProjMulCount {L N Nr : ℕ}
    (hL : 0 < L) (hNr : 0 < Nr) (hLN : L < N) :
    step3MulCount L Nr < step2ProjMulCount L N Nr := by
  rw [step3MulCount_def, step2ProjMulCount_def]
  have h1 : L ^ 2 * Nr = (L * L) * Nr := by ring
  have h2 : L * N * Nr = (L * N) * Nr := rfl
  rw [h1, h2]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hLN hL) hNr

/-- For `1 ≤ L`, `L < N`, and `L < N_r`, the total multiplication count across Steps 1–3 of
Eq. (14) is bounded above by `4 * (L * N * N_r)`, establishing `O(L N N_r)` per-iteration
complexity. -/
theorem iterCoreMulCount_le_four_mul {L N Nr : ℕ}
    (hL : 1 ≤ L) (hLN : L < N) (hLNr : L < Nr) :
    iterCoreMulCount L N Nr ≤ 4 * (L * N * Nr) := by
  have hLpos : 0 < L := Nat.succ_le_iff.mp hL
  have hNpos : 0 < N := Nat.lt_trans hLpos hLN
  have hNrpos : 0 < Nr := Nat.lt_trans hLpos hLNr
  have hs1 : step1MulCount L N ≤ L * N * Nr := by
    rw [step1MulCount_def]
    exact Nat.le_mul_of_pos_right (L * N) hNrpos
  have hs2a : step2GramMulCount L N ≤ L * N * Nr :=
    Nat.le_of_lt (step2GramMulCount_lt_step2ProjMulCount hLpos hNpos hLNr)
  have hs3 : step3MulCount L Nr ≤ L * N * Nr :=
    Nat.le_of_lt (step3MulCount_lt_step2ProjMulCount hLpos hNrpos hLN)
  rw [iterCoreMulCount_def, step2ProjMulCount_def]
  omega

end Papers.arxiv_2110_12532
