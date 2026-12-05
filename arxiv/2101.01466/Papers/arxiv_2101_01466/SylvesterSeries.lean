module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SteinEquation.SmithCayley

import Mathlib.Analysis.Matrix.Normed

/-!
# Discrete-Time Rectangular Stein Series and Diagonalizable Closed Form

Lean 4 formalization of auxiliary rectangular Stein series
`Matrix.rectSteinSeries F G M = ∑' i, (F ^ i) * M * (G ^ i)` identities used in the watermarking
cross-covariance analysis (`PaperLib.NumericalAnalysis.LinearAlgebra.SteinEquation.SmithCayley`):
shifted-power series factorizations, scalar-contraction Neumann specialization `(1 - ρ • F)⁻¹ * M`
for `|ρ| ≤ 1`, and entrywise closed form via `sylvesterDiagCore` when `F` and `G` are
diagonalizable over `ℝ`, proved under standard Lean axioms.

## Main declarations

- **Rectangular Stein Series Identities**: `rectSteinSeries_add_middle`,
  `rectSteinSeries_transpose_left`, `tsum_pow_mul_pow_succ_mul`, `tsum_pow_mul_mul_pow_succ`,
  `hasSum_pow_mul_mul_pow_succ`, `comm_pow_transpose_of_mul_eq`,
  `isSymm_pow_mul_of_mul_eq_mul_transpose`.
- **Scalar Contraction Specialization (`|ρ| ≤ 1`)**: `isSchurStable_smul_of_abs_le_one`,
  `isUnit_one_sub_smul_of_isSchurStable`, `inv_one_sub_smul_of_isSchurStable`,
  `rectSteinSeries_smul_one_right`.
- **Diagonalizable Closed Form**: `sylvesterDiagCore`, `rectSteinSeries_diagonal`,
  `rectSteinSeries_eq_of_diagonalizable`.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{lemma:sigma_gammas}`, `\label{eqn:Exz1_original}`, `\label{apdx:sigma_sq_gamma_attack}`:
  `Matrix.IsSchurStable.steinSubMap_rectSteinSeries`,
  `Matrix.IsSchurStable.eq_rectSteinSeries_of_steinSubMap_eq`, `tsum_pow_mul_pow_succ_mul`,
  `tsum_pow_mul_mul_pow_succ`, `hasSum_pow_mul_mul_pow_succ`, `comm_pow_transpose_of_mul_eq`.
- `\label{cor:Exzm1}`, `\label{eqn:Exz1}`, `\label{eqn:svdscriptA}`, `\label{eqn:svdAa}`,
  `\label{eqn:Ta_mimo}`, `\label{eqn:T_mimo}`, `\label{apdx:kld_corr}`, `\label{eqn:Ta}`,
  `\label{eqn:Ta_jk}`, `\label{eqn:Exz_1_apn}`: `sylvesterDiagCore`, `rectSteinSeries_diagonal`,
  `rectSteinSeries_eq_of_diagonalizable`.
- `\label{le:kld_miso}`, `\label{apdx:kld_miso}`, `\label{eqn:Exz_miso_apn}`:
  `isSchurStable_smul_of_abs_le_one`, `isUnit_one_sub_smul_of_isSchurStable`,
  `inv_one_sub_smul_of_isSchurStable`, `rectSteinSeries_smul_one_right`.

## Formalization notes

None.
-/

public section

open Filter Function Matrix Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2101_01466

section DiagCore
variable {m n : Type*}

/-- Entrywise closed-form core `T_{i,j} / (1 - μF_i * μG_j)` for a diagonal discrete-time
rectangular Stein series `∑_{k = 0}^∞ (diagonal μF)^k * T * (diagonal μG)^k`. -/
noncomputable def sylvesterDiagCore (T : Matrix m n ℝ) (μF : m → ℝ) (μG : n → ℝ) :
    Matrix m n ℝ :=
  Matrix.of fun i j ↦ T i j / (1 - μF i * μG j)

/-- Definitional unfolding of `sylvesterDiagCore`. -/
theorem sylvesterDiagCore_def (T : Matrix m n ℝ) (μF : m → ℝ) (μG : n → ℝ) :
    sylvesterDiagCore T μF μG = Matrix.of fun i j ↦ T i j / (1 - μF i * μG j) := by rfl

@[simp, grind =]
theorem sylvesterDiagCore_apply (T : Matrix m n ℝ) (μF : m → ℝ) (μG : n → ℝ) (i : m) (j : n) :
    sylvesterDiagCore T μF μG i j = T i j / (1 - μF i * μG j) := by rfl

end DiagCore

section RectangularSteinSeries
open scoped Matrix.Norms.Frobenius
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

@[simp, grind =]
theorem rectSteinSeries_zero_middle (F : Matrix m m ℝ) (G : Matrix n n ℝ) :
    rectSteinSeries F G (0 : Matrix m n ℝ) = 0 := by
  rw [rectSteinSeries_def]
  simp

@[simp, grind =]
theorem rectSteinSeries_smul_middle (F : Matrix m m ℝ) (c : ℝ) (M : Matrix m n ℝ)
    (G : Matrix n n ℝ) :
    rectSteinSeries F G (c • M) = c • rectSteinSeries F G M := by
  simp_rw [rectSteinSeries_def, Matrix.mul_smul, Matrix.smul_mul]
  exact tsum_const_smul'' c

/-- When `F = Aᵀ` and `G = A`, `Matrix.rectSteinSeries Aᵀ A Q` agrees with
`Matrix.steinSeries A Q`. -/
@[simp, grind =]
theorem rectSteinSeries_transpose_left (A Q : Matrix m m ℝ) :
    rectSteinSeries Aᵀ A Q = steinSeries A Q := by
  rw [rectSteinSeries_def, steinSeries_def]

/-- Linearity of `Matrix.rectSteinSeries F G` in the middle argument when `F` and `G` are Schur
stable. -/
theorem rectSteinSeries_add_middle {F : Matrix m m ℝ} {G : Matrix n n ℝ}
    (hF : F.IsSchurStable) (hG : G.IsSchurStable) (M₁ M₂ : Matrix m n ℝ) :
    rectSteinSeries F G (M₁ + M₂) = rectSteinSeries F G M₁ + rectSteinSeries F G M₂ := by
  have hadd := (hF.hasSum_rectSteinSeries hG M₁).add (hF.hasSum_rectSteinSeries hG M₂)
  rw [rectSteinSeries_def]
  exact (hadd.congr_fun fun i ↦ by simp only [Matrix.mul_add, Matrix.add_mul]).tsum_eq

private lemma exists_frobenius_pow_bound_of_isSchurStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSchurStable) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖A ^ k‖ ≤ C * γ ^ k := by
  obtain ⟨M, hM, γ, hγ, hbound⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hA
  let C : ℝ := ((Fintype.card ι : ℝ) + 1) * M
  refine ⟨C, by positivity, γ, hγ, fun k ↦ ?_⟩
  have hentry : ∀ i j : ι, ‖(A ^ k) i j‖ ≤ M * γ ^ k := fun i j ↦ by
    let ej : ι → ℝ := Pi.single j 1
    have hej_norm : ‖WithLp.toLp 2 ej‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]; simp [ej, Pi.single_apply]
    have hcol : (A ^ k) *ᵥ ej = fun a ↦ (A ^ k) a j := by ext a; simp [ej]
    have hij_le : ‖(A ^ k) i j‖ ≤ ‖WithLp.toLp 2 ((A ^ k) *ᵥ ej)‖ := by
      simpa [hcol] using PiLp.norm_apply_le (WithLp.toLp 2 ((A ^ k) *ᵥ ej)) i
    exact hij_le.trans ((hbound k ej).trans_eq (by rw [hej_norm, mul_one]))
  have hγ_nonneg : 0 ≤ M * γ ^ k := by have := hγ.1; positivity
  have hsq : ‖A ^ k‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * (M * γ ^ k)) ^ 2 := by
    have hfn : ‖A ^ k‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖(A ^ k) i j‖ ^ 2 := by
      rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp
    rw [hfn]
    calc (∑ i : ι, ∑ j : ι, ‖(A ^ k) i j‖ ^ 2)
        ≤ ∑ _i : ι, ∑ _j : ι, (M * γ ^ k) ^ 2 := by gcongr with i _ j _; exact hentry i j
      _ = (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) * (M * γ ^ k) ^ 2 := by simp [mul_assoc]
      _ ≤ ((Fintype.card ι : ℝ) * (M * γ ^ k)) ^ 2 := by nlinarith [sq_nonneg (M * γ ^ k)]
  calc ‖A ^ k‖
      ≤ (Fintype.card ι : ℝ) * (M * γ ^ k) := le_of_sq_le_sq hsq (by positivity)
    _ ≤ ((Fintype.card ι : ℝ) + 1) * (M * γ ^ k) := by nlinarith
    _ = C * γ ^ k := by dsimp [C]; ring

/-- Factoring a right matrix multiplier out of a shifted-power rectangular Stein series:
when `F` and `G` are Schur stable,
`∑' i : ℕ, (F ^ i) * K * (G ^ (i + 1)) * E = rectSteinSeries F G K * G * E`. -/
theorem tsum_pow_mul_pow_succ_mul {p : Type*} [Finite p] {F : Matrix m m ℝ} {G : Matrix n n ℝ}
    (hF : F.IsSchurStable) (hG : G.IsSchurStable) (K : Matrix m n ℝ) (E : Matrix n p ℝ) :
    (∑' i : ℕ, (F ^ i) * K * (G ^ (i + 1)) * E) = rectSteinSeries F G K * G * E := by
  cases nonempty_fintype p
  have hpartial := (hF.hasSum_rectSteinSeries hG K).tendsto_sum_nat
  have hcont : Continuous (fun X : Matrix m n ℝ ↦ X * G * E) := by fun_prop
  have hlim := (hcont.tendsto (rectSteinSeries F G K)).comp hpartial
  have hsum_eq : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, (F ^ i) * K * (G ^ i)) * G * E =
        ∑ i ∈ Finset.range N, (F ^ i) * K * (G ^ (i + 1)) * E := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Matrix.add_mul, Matrix.add_mul, ih,
        pow_succ G N]
      simp only [Matrix.mul_assoc]
  obtain ⟨CF, hCF, γF, hγF, hF_pow⟩ := exists_frobenius_pow_bound_of_isSchurStable hF
  obtain ⟨CG, hCG, γG, hγG, hG_pow⟩ := exists_frobenius_pow_bound_of_isSchurStable hG
  have hγFG_lt : γF * γG < 1 := by nlinarith [hγF.1, hγF.2, hγG.1, hγG.2]
  have hsumm : Summable (fun i : ℕ ↦ ‖(F ^ i) * K * (G ^ (i + 1)) * E‖) := by
    refine ((summable_geometric_of_lt_one (mul_nonneg hγF.1.le hγG.1.le) hγFG_lt).mul_left
      (CF * ‖K‖ * CG * γG * ‖E‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    have hCFi : 0 ≤ (CF * γF ^ i) * ‖K‖ := by have := hγF.1; positivity
    calc ‖(F ^ i) * K * (G ^ (i + 1)) * E‖
        ≤ ‖(F ^ i) * K * (G ^ (i + 1))‖ * ‖E‖ := frobenius_norm_mul _ _
      _ ≤ ‖(F ^ i) * K‖ * ‖G ^ (i + 1)‖ * ‖E‖ := by gcongr; exact frobenius_norm_mul _ _
      _ ≤ ‖F ^ i‖ * ‖K‖ * ‖G ^ (i + 1)‖ * ‖E‖ := by gcongr; exact frobenius_norm_mul _ _
      _ ≤ (CF * γF ^ i) * ‖K‖ * (CG * γG ^ (i + 1)) * ‖E‖ := by
          gcongr; exacts [hF_pow i, hG_pow (i + 1)]
      _ = (CF * ‖K‖ * CG * γG * ‖E‖) * (γF * γG) ^ i := by rw [pow_succ]; ring
  exact ((hasSum_iff_tendsto_nat_of_summable_norm hsumm).mpr (hlim.congr hsum_eq)).tsum_eq

omit [DecidableEq n] in
/-- Absorbing the leading factor of a shifted right power into the middle Stein weight:
`∑' i : ℕ, (F ^ i) * K * E * (G ^ (i + 1)) = rectSteinSeries F G (K * E * G)`. -/
theorem tsum_pow_mul_mul_pow_succ {p : Type*} [Fintype p] [DecidableEq p]
    (F : Matrix m m ℝ) (K : Matrix m n ℝ) (E : Matrix n p ℝ) (G : Matrix p p ℝ) :
    (∑' i : ℕ, (F ^ i) * K * E * (G ^ (i + 1))) = rectSteinSeries F G (K * E * G) := by
  rw [rectSteinSeries_def]
  refine tsum_congr fun i ↦ ?_
  rw [pow_succ' G i]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
/-- `HasSum` counterpart of `tsum_pow_mul_mul_pow_succ` when `F` and `G` are Schur stable. -/
theorem hasSum_pow_mul_mul_pow_succ {p : Type*} [Fintype p] [DecidableEq p]
    {F : Matrix m m ℝ} {G : Matrix p p ℝ} (hF : F.IsSchurStable) (hG : G.IsSchurStable)
    (K : Matrix m n ℝ) (E : Matrix n p ℝ) :
    HasSum (fun i : ℕ ↦ (F ^ i) * K * E * (G ^ (i + 1))) (rectSteinSeries F G (K * E * G)) := by
  refine (hF.hasSum_rectSteinSeries hG (K * E * G)).congr_fun fun i ↦ ?_
  rw [pow_succ' G i]
  simp only [Matrix.mul_assoc]

/-- Intertwining powers with transpose: if `A * E = E * Aᵀ`, then `(A ^ k) * E = E * (Aᵀ ^ k)`
for every `k : ℕ`. -/
theorem comm_pow_transpose_of_mul_eq {A E : Matrix n n ℝ} (hcomm : A * E = E * Aᵀ) (k : ℕ) :
    (A ^ k) * E = E * (Aᵀ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (A ^ (k + 1)) * E
        = A * ((A ^ k) * E) := by rw [pow_succ' A k, Matrix.mul_assoc]
      _ = (A * E) * (Aᵀ ^ k) := by rw [ih, ← Matrix.mul_assoc]
      _ = E * (Aᵀ ^ (k + 1)) := by rw [hcomm, Matrix.mul_assoc, ← pow_succ' Aᵀ k]

/-- If `E` is symmetric and `A * E = E * Aᵀ`, then `(A ^ k) * E` is symmetric for every `k : ℕ`. -/
theorem isSymm_pow_mul_of_mul_eq_mul_transpose {A E : Matrix n n ℝ} (hE : E.IsSymm)
    (hcomm : A * E = E * Aᵀ) (k : ℕ) :
    ((A ^ k) * E).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, hE.eq, Matrix.transpose_pow]
  exact (comm_pow_transpose_of_mul_eq hcomm k).symm

/-! ### Scalar specialization (`|ρ| ≤ 1`) -/

/-- Scaling a Schur-stable matrix `F` by a real scalar `ρ` with `|ρ| ≤ 1` preserves Schur
stability. -/
theorem isSchurStable_smul_of_abs_le_one {F : Matrix m m ℝ} (hF : F.IsSchurStable) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) :
    (ρ • F).IsSchurStable := by
  obtain ⟨C, hC, γ, hγ, hpow⟩ := exists_frobenius_pow_bound_of_isSchurStable hF
  rw [isSchurStable_iff]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C))
  rw [smul_pow, norm_smul, Real.norm_eq_abs, abs_pow]
  calc |ρ| ^ k * ‖F ^ k‖
      ≤ 1 ^ k * (C * γ ^ k) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg ρ) hρ k) (hpow k)
          (norm_nonneg _) (by positivity)
    _ = C * γ ^ k := by simp

private lemma hasSum_pow_of_isSchurStable {A : Matrix m m ℝ} (hA : A.IsSchurStable) :
    HasSum (fun i : ℕ ↦ A ^ i) (∑' i : ℕ, A ^ i) := by
  obtain ⟨C, _, γ, hγ, hpow⟩ := exists_frobenius_pow_bound_of_isSchurStable hA
  exact (Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left C) hpow).hasSum

private lemma one_sub_mul_tsum_pow_of_isSchurStable {A : Matrix m m ℝ} (hA : A.IsSchurStable) :
    ((1 : Matrix m m ℝ) - A) * (∑' i : ℕ, A ^ i) = 1 ∧
      (∑' i : ℕ, A ^ i) * ((1 : Matrix m m ℝ) - A) = 1 := by
  have hpartial := (hasSum_pow_of_isSchurStable hA).tendsto_sum_nat
  have hrhs : Tendsto (fun N : ℕ ↦ (1 : Matrix m m ℝ) - A ^ N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (isSchurStable_iff.mp hA)
  have hteleL : ∀ N : ℕ,
      ((1 : Matrix m m ℝ) - A) * (∑ i ∈ Finset.range N, A ^ i) = 1 - A ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
      abel
  have hteleR : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, A ^ i) * ((1 : Matrix m m ℝ) - A) = 1 - A ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Matrix.add_mul, ih, Matrix.mul_sub, Matrix.mul_one, ← pow_succ]
      abel
  refine ⟨tendsto_nhds_unique (((by fun_prop : Continuous fun X ↦ (1 - A) * X).tendsto _).comp
    hpartial |>.congr hteleL) hrhs,
    tendsto_nhds_unique (((by fun_prop : Continuous fun X ↦ X * (1 - A)).tendsto _).comp
      hpartial |>.congr hteleR) hrhs⟩

/-- If `F` is Schur stable and `|ρ| ≤ 1`, then `1 - ρ • F` is invertible (`IsUnit`) in
`Matrix m m ℝ`. -/
theorem isUnit_one_sub_smul_of_isSchurStable {F : Matrix m m ℝ} (hF : F.IsSchurStable) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) :
    IsUnit ((1 : Matrix m m ℝ) - ρ • F) := by
  obtain ⟨hL, hR⟩ := one_sub_mul_tsum_pow_of_isSchurStable (isSchurStable_smul_of_abs_le_one hF hρ)
  exact ⟨⟨1 - ρ • F, ∑' i : ℕ, (ρ • F) ^ i, hL, hR⟩, rfl⟩

/-- **Neumann series inverse**: if `F` is Schur stable and `|ρ| ≤ 1`, then
`((1 : Matrix m m ℝ) - ρ • F)⁻¹ = ∑' i : ℕ, (ρ • F) ^ i`. -/
theorem inv_one_sub_smul_of_isSchurStable {F : Matrix m m ℝ} (hF : F.IsSchurStable) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) :
    ((1 : Matrix m m ℝ) - ρ • F)⁻¹ = ∑' i : ℕ, (ρ • F) ^ i :=
  inv_eq_right_inv (one_sub_mul_tsum_pow_of_isSchurStable
    (isSchurStable_smul_of_abs_le_one hF hρ)).1

/-- **Scalar right-factor rectangular Stein specialization**: if `F` is Schur stable and `|ρ| ≤ 1`,
then `rectSteinSeries F (ρ • 1) M = (1 - ρ • F)⁻¹ * M`. -/
theorem rectSteinSeries_smul_one_right {F : Matrix m m ℝ} (hF : F.IsSchurStable)
    (M : Matrix m n ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    rectSteinSeries F (ρ • (1 : Matrix n n ℝ)) M = ((1 : Matrix m m ℝ) - ρ • F)⁻¹ * M := by
  have hA := isSchurStable_smul_of_abs_le_one hF hρ
  have hcont : Continuous (fun X : Matrix m m ℝ ↦ X * M) := by fun_prop
  have hlim := (hcont.tendsto (∑' i : ℕ, (ρ • F) ^ i)).comp
    (hasSum_pow_of_isSchurStable hA).tendsto_sum_nat
  have hterm : ∀ i : ℕ,
      (F ^ i) * M * ((ρ • (1 : Matrix n n ℝ)) ^ i) = ((ρ • F) ^ i) * M := fun i ↦ by
    rw [smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one, smul_pow, Matrix.smul_mul]
  have hsum_eq : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, (ρ • F) ^ i) * M =
        ∑ i ∈ Finset.range N, ((ρ • F) ^ i) * M := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Matrix.add_mul, ih]
  obtain ⟨C, _, γ, hγ, hpow⟩ := exists_frobenius_pow_bound_of_isSchurStable hA
  have hsumm : Summable (fun i : ℕ ↦ ‖((ρ • F) ^ i) * M‖) :=
    ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left (C * ‖M‖)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun i ↦ (frobenius_norm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right (hpow i) (norm_nonneg M)).trans_eq (by ring))
  have htsum : (∑' i : ℕ, ((ρ • F) ^ i) * M) = (∑' i : ℕ, (ρ • F) ^ i) * M :=
    ((hasSum_iff_tendsto_nat_of_summable_norm hsumm).mpr (hlim.congr hsum_eq)).tsum_eq
  rw [rectSteinSeries_def, tsum_congr hterm, htsum, inv_one_sub_smul_of_isSchurStable hF hρ]

/-! ### Diagonalizable closed form -/

private lemma conj_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U D : Matrix ι ι ℝ} (hU : IsUnit U.det) (k : ℕ) :
    (U * D * U⁻¹) ^ k = U * (D ^ k) * U⁻¹ := by
  induction k with
  | zero => simp [mul_nonsing_inv U hU]
  | succ k ih =>
    calc (U * D * U⁻¹) ^ (k + 1)
        = (U * (D ^ k) * U⁻¹) * (U * D * U⁻¹) := by rw [pow_succ, ih]
      _ = U * (D ^ k) * (U⁻¹ * U) * D * U⁻¹ := by simp only [Matrix.mul_assoc]
      _ = U * (D ^ (k + 1)) * U⁻¹ := by
          rw [nonsing_inv_mul U hU, Matrix.mul_one]; simp only [pow_succ, Matrix.mul_assoc]

private lemma isSchurStable_diagonal_of_abs_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, |d i| < 1) :
    (Matrix.diagonal d).IsSchurStable := by
  rw [isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hpow : Tendsto (fun k : ℕ ↦ d i ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr (by rw [Real.norm_eq_abs]; exact hd i)
    simpa [diagonal_pow] using hpow
  · exact tendsto_const_nhds.congr fun k ↦ by simp [diagonal_pow, hij]

/-- Closed-form evaluation of `Matrix.rectSteinSeries` on diagonal matrices with diagonal entries
strictly inside `(-1, 1)`. -/
theorem rectSteinSeries_diagonal (T : Matrix m n ℝ) {μF : m → ℝ} {μG : n → ℝ}
    (hμF : ∀ i, |μF i| < 1) (hμG : ∀ j, |μG j| < 1) :
    rectSteinSeries (Matrix.diagonal μF) (Matrix.diagonal μG) T = sylvesterDiagCore T μF μG := by
  refine (Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ ?_).tsum_eq
  have habs : |μF i * μG j| < 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (μF i), abs_nonneg (μG j), hμF i, hμG j]
  have hgeom : HasSum (fun k : ℕ ↦ T i j * (μF i * μG j) ^ k) (T i j / (1 - μF i * μG j)) := by
    rw [div_eq_mul_inv]; exact (hasSum_geometric_of_abs_lt_one habs).mul_left (T i j)
  refine hgeom.congr_fun fun k ↦ ?_
  simp only [diagonal_pow, diagonal_mul, mul_diagonal, Pi.pow_apply]; ring

/-- **Diagonalizable discrete-time rectangular Stein closed form**: if
`F = UF * diagonal μF * UF⁻¹` and `G = UG * diagonal μG * UG⁻¹` with invertible `UF, UG` and
`|μF i| < 1`, `|μG j| < 1`, then `F` and `G` are Schur stable and
`rectSteinSeries F G M = UF * sylvesterDiagCore (UF⁻¹ * M * UG) μF μG * UG⁻¹`. -/
theorem rectSteinSeries_eq_of_diagonalizable {F UF : Matrix m m ℝ} {G UG : Matrix n n ℝ}
    {μF : m → ℝ} {μG : n → ℝ} (M : Matrix m n ℝ)
    (hUF : IsUnit UF.det) (hUG : IsUnit UG.det)
    (hF_diag : F = UF * Matrix.diagonal μF * UF⁻¹)
    (hG_diag : G = UG * Matrix.diagonal μG * UG⁻¹)
    (hμF : ∀ i, |μF i| < 1) (hμG : ∀ j, |μG j| < 1) :
    F.IsSchurStable ∧ G.IsSchurStable ∧
      rectSteinSeries F G M = UF * sylvesterDiagCore (UF⁻¹ * M * UG) μF μG * UG⁻¹ := by
  have hDF := isSchurStable_diagonal_of_abs_lt_one hμF
  have hDG := isSchurStable_diagonal_of_abs_lt_one hμG
  have hF : F.IsSchurStable := isSchurStable_iff.mpr <|
    (by simpa using ((tendsto_const_nhds.mul (isSchurStable_iff.mp hDF)).mul tendsto_const_nhds) :
      Tendsto (fun k : ℕ ↦ UF * (Matrix.diagonal μF ^ k) * UF⁻¹) atTop (𝓝 0)).congr
        fun k ↦ (hF_diag ▸ conj_pow_eq hUF k).symm
  have hG : G.IsSchurStable := isSchurStable_iff.mpr <|
    (by simpa using ((tendsto_const_nhds.mul (isSchurStable_iff.mp hDG)).mul tendsto_const_nhds) :
      Tendsto (fun k : ℕ ↦ UG * (Matrix.diagonal μG ^ k) * UG⁻¹) atTop (𝓝 0)).congr
        fun k ↦ (hG_diag ▸ conj_pow_eq hUG k).symm
  refine ⟨hF, hG, ?_⟩
  let T : Matrix m n ℝ := UF⁻¹ * M * UG
  have hT_sum := hDF.hasSum_rectSteinSeries hDG T
  rw [rectSteinSeries_diagonal T hμF hμG] at hT_sum
  have hcont : Continuous (fun X : Matrix m n ℝ ↦ UF * X * UG⁻¹) := by fun_prop
  have hlim := (hcont.tendsto (sylvesterDiagCore T μF μG)).comp hT_sum.tendsto_sum_nat
  have hcongr : ∀ N : ℕ,
      UF * (∑ k ∈ Finset.range N, (Matrix.diagonal μF ^ k) * T * (Matrix.diagonal μG ^ k)) * UG⁻¹ =
        ∑ k ∈ Finset.range N, (F ^ k) * M * (G ^ k) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Matrix.mul_add, Matrix.add_mul, ih,
        hF_diag, hG_diag, conj_pow_eq hUF N, conj_pow_eq hUG N]
      dsimp only [T]; simp only [Matrix.mul_assoc]
  exact tendsto_nhds_unique (hF.hasSum_rectSteinSeries hG M).tendsto_sum_nat (hlim.congr hcongr)

end RectangularSteinSeries

end Papers.arxiv_2101_01466

end
