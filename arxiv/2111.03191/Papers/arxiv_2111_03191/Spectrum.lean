module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Greif, Yunhui He, "A note on using the
   mass matrix as a preconditioner for the Poisson equation", arXiv:2111.03191 (v1),
   https://arxiv.org/abs/2111.03191. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03191.Operators

/-!
# Spectra of the Laplacians, Scaled Mass Matrices, and Preconditioned Operators

Formalization of Lemma 2.1 (`mass_CG.tex:144-149`), Lemma 2.2 (`mass_CG.tex:152-157`),
Lemma 2.3 (`\label{lemma:cond-Laplace}`, `mass_CG.tex:159-164`), and the eigenvalue formula
(`\label{eq:T_d-eigs}`, `mass_CG.tex:169-173`) of Theorem 2.1 of Greif and He
(`arXiv:2111.03191v1`).

## Main declarations

* `Papers.arxiv_2111_03191.modeCos`: discrete Fourier cosine coordinate `cos(π h (k + 1))`.
* `Papers.arxiv_2111_03191.laplacian1DEig`, `Papers.arxiv_2111_03191.laplacian2DEig`,
  `Papers.arxiv_2111_03191.laplacian3DEig`: exact eigenvalues of `A₁, A₂, A₃` (Lemma 2.1).
* `Papers.arxiv_2111_03191.scaledMass1DEig`, `Papers.arxiv_2111_03191.scaledMass2DEig`,
  `Papers.arxiv_2111_03191.scaledMass3DEig`: exact eigenvalues of `M₁, M₂, M₃` (Lemma 2.2).
* `Papers.arxiv_2111_03191.l2CondNumber_laplacian1D`,
  `Papers.arxiv_2111_03191.l2CondNumber_laplacian2D`,
  `Papers.arxiv_2111_03191.l2CondNumber_laplacian3D`,
  `Papers.arxiv_2111_03191.tendsto_l2CondNumber_laplacian1D`:
  exact condition number `κ(A_d) = (1 - cos(π h n)) / (1 - cos(π h))` and divergence
  `κ(A_d) → ∞` as `h → 0` (Lemma 2.3).
* `Papers.arxiv_2111_03191.precondLaplacian1DEig`,
  `Papers.arxiv_2111_03191.precondLaplacian2DEig`,
  `Papers.arxiv_2111_03191.precondLaplacian3DEig`:
  exact eigenvalues of `T_d = M_d A_d` (Theorem 2.1).

## Source correspondence

* `mass_CG.tex`, `\label{sec:convergence}`:
  * Lemma 2.1 (`mass_CG.tex:144-149`): `laplacian1DEig`, `laplacian2DEig`, `laplacian3DEig`,
    `laplacian1DRawEig_eq`, `laplacian2DRawEig_eq`, `laplacian3DRawEig_eq`.
  * Lemma 2.2 (`mass_CG.tex:152-157`): `scaledMass1DEig`, `scaledMass2DEig`, `scaledMass3DEig`,
    `scaledMass1DRawEig_eq`, `scaledMass2DRawEig_eq`, `scaledMass3DRawEig_eq`.
  * Lemma 2.3 (`\label{lemma:cond-Laplace}`, `mass_CG.tex:159-165`): `l2CondNumber_laplacian1D`,
    `l2CondNumber_laplacian2D`, `l2CondNumber_laplacian3D`, `tendsto_l2CondNumber_laplacian1D`.
  * Theorem 2.1 (`\label{eq:T_d-eigs}`, `mass_CG.tex:169-173`): `precondLaplacian1DEig`,
    `precondLaplacian2DEig`, `precondLaplacian3DEig`, `precondLaplacian1DRawEig_eq`,
    `precondLaplacian2DRawEig_eq`, `precondLaplacian3DRawEig_eq`.

## Formalization Notes

None.
-/

public section

open scoped Topology
open Filter

namespace Papers.arxiv_2111_03191

/-! ### Discrete Cosine Mode Coordinates -/

section ModeCosine

/-- Discrete Fourier cosine coordinate `cos(π h (k + 1))` for mode `k : Fin n`. -/
noncomputable def modeCos (n : ℕ) (k : Fin n) : ℝ :=
  Real.cos (Real.pi * meshStep n * ((k.1 : ℝ) + 1))

/-- Definitional unfolding of `modeCos`. -/
theorem modeCos_def (n : ℕ) (k : Fin n) :
    modeCos n k = Real.cos (Real.pi * meshStep n * ((k.1 : ℝ) + 1)) := by
  unfold modeCos; rfl

/-- Evaluation lemma for `modeCos`. -/
@[simp, grind =]
theorem modeCos_apply (n : ℕ) (k : Fin n) :
    modeCos n k = Real.cos (Real.pi * meshStep n * ((k.1 : ℝ) + 1)) := by
  unfold modeCos; rfl

/-- Equivalence `Real.pi * meshStep n * (k + 1) = Real.pi * (k + 1) / (n + 1)`. -/
theorem pi_mul_meshStep_mul_eq (n : ℕ) (x : ℝ) :
    Real.pi * meshStep n * x = Real.pi * x / ((n : ℝ) + 1) := by
  rw [meshStep_def]; ring

/-- Rewriting `modeCos n k` with denominator `n + 1`. -/
theorem modeCos_eq_div (n : ℕ) (k : Fin n) :
    modeCos n k = Real.cos (Real.pi * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1)) := by
  rw [modeCos_def, pi_mul_meshStep_mul_eq]

private lemma modeAngle_pos (n : ℕ) (k : Fin n) :
    0 < Real.pi * meshStep n * ((k.1 : ℝ) + 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hh : 0 < meshStep n := meshStep_pos n
  have hk : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
  positivity

private lemma modeAngle_lt_pi (n : ℕ) (k : Fin n) :
    Real.pi * meshStep n * ((k.1 : ℝ) + 1) < Real.pi := by
  rw [pi_mul_meshStep_mul_eq, div_lt_iff₀ (by positivity)]
  have hk : ((k.1 : ℝ) + 1) < (n : ℝ) + 1 := by
    have : k.1 + 1 < n + 1 := Nat.succ_lt_succ k.2
    exact_mod_cast this
  nlinarith [Real.pi_pos]

/-- Strict monotonicity (antitonicity) of `modeCos n` in the mode index `k : Fin n`. -/
theorem modeCos_strictAnti (n : ℕ) : StrictAnti (modeCos n) := by
  intro k₁ k₂ hlt
  rw [modeCos_def, modeCos_def]
  refine Real.strictAntiOn_cos ⟨(modeAngle_pos n k₁).le, (modeAngle_lt_pi n k₁).le⟩
    ⟨(modeAngle_pos n k₂).le, (modeAngle_lt_pi n k₂).le⟩ ?_
  have hk : ((k₁.1 : ℝ) + 1) < (k₂.1 : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hlt
  exact mul_lt_mul_of_pos_left hk (mul_pos Real.pi_pos (meshStep_pos n))

/-- Upper bound `modeCos n k < 1` for every interior mode `k : Fin n`. -/
theorem modeCos_lt_one (n : ℕ) (k : Fin n) : modeCos n k < 1 := by
  rw [modeCos_def]
  have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨(modeAngle_pos n k).le, (modeAngle_lt_pi n k).le⟩ (modeAngle_pos n k)
  simpa using h

/-- Lower bound `-1 < modeCos n k` for every interior mode `k : Fin n`. -/
theorem neg_one_lt_modeCos (n : ℕ) (k : Fin n) : -1 < modeCos n k := by
  rw [modeCos_def]
  have h := Real.strictAntiOn_cos ⟨(modeAngle_pos n k).le, (modeAngle_lt_pi n k).le⟩
    ⟨Real.pi_pos.le, le_rfl⟩ (modeAngle_lt_pi n k)
  simpa using h

/-- Upper bound `modeCos n k ≤ cos(π h)` (achieved at `k = 0`). -/
theorem modeCos_le_first {n : ℕ} (k : Fin n) :
    modeCos n k ≤ Real.cos (Real.pi * meshStep n) := by
  have h0 : modeCos n ⟨0, Nat.zero_lt_of_lt k.2⟩ = Real.cos (Real.pi * meshStep n) := by
    rw [modeCos_def]; simp
  rw [← h0]
  exact (modeCos_strictAnti n).antitone (Nat.zero_le k.1)

/-- Lower bound `cos(π h n) ≤ modeCos n k` (achieved at `k = ⟨n - 1, _⟩`). -/
theorem last_le_modeCos {n : ℕ} (k : Fin n) :
    Real.cos (Real.pi * meshStep n * (n : ℝ)) ≤ modeCos n k := by
  have hn : 1 ≤ n := by have := k.2; omega
  have hlast : modeCos n ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      Real.cos (Real.pi * meshStep n * (n : ℝ)) := by
    rw [modeCos_def]
    have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
      have : (n - 1) + 1 = n := Nat.sub_add_cancel hn
      exact_mod_cast this
    rw [hcast]
  rw [← hlast]
  exact (modeCos_strictAnti n).antitone (Nat.le_sub_one_of_lt k.2)

/-- Reflection identity `cos(π h n) = -cos(π h)` for `h = 1 / (n + 1)`. -/
theorem cos_pi_mul_meshStep_mul_nat (n : ℕ) :
    Real.cos (Real.pi * meshStep n * (n : ℝ)) = -Real.cos (Real.pi * meshStep n) := by
  have hang : Real.pi * meshStep n * (n : ℝ) = Real.pi - Real.pi * meshStep n := by
    rw [meshStep_def]; field_simp; ring
  rw [hang, Real.cos_pi_sub]

/-- Strict positivity `0 < 1 - cos(π h)` for every `n : ℕ`. -/
theorem one_sub_cos_pi_mul_meshStep_pos (n : ℕ) :
    0 < 1 - Real.cos (Real.pi * meshStep n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [meshStep_def]; norm_num
  · have hpos : 0 < Real.pi * meshStep n := mul_pos Real.pi_pos (meshStep_pos n)
    have hlt : Real.pi * meshStep n < Real.pi := by
      calc Real.pi * meshStep n = Real.pi / ((n : ℝ) + 1) := by rw [meshStep_def]; ring
        _ < Real.pi / 1 := div_lt_div_of_pos_left Real.pi_pos zero_lt_one
            (by exact_mod_cast Nat.succ_lt_succ hn)
        _ = Real.pi := div_one _
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt.le⟩ hpos
    rw [Real.cos_zero] at h
    linarith

/-- Strict positivity `0 < 1 - cos(π h n)` for `1 ≤ n`. -/
theorem one_sub_cos_pi_mul_meshStep_mul_nat_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 - Real.cos (Real.pi * meshStep n * (n : ℝ)) := by
  rw [cos_pi_mul_meshStep_mul_nat]
  have h0 : -1 < modeCos n ⟨0, hn⟩ := neg_one_lt_modeCos n ⟨0, hn⟩
  rw [modeCos_def] at h0
  simp only [Nat.cast_zero, zero_add, mul_one] at h0
  linarith

end ModeCosine

/-! ### Lemma 2.1: Eigenvalues of `A_d` (`d = 1, 2, 3`) -/

section LaplacianEigenvalues

/-- Closed-form 1D Laplacian eigenvalue `(2 / h²) (1 - cos(π h k))` (`mass_CG.tex:147`, `d = 1`). -/
noncomputable def laplacian1DEig (n : ℕ) (k : Fin n) : ℝ :=
  (2 / meshStep n ^ 2) * (1 - modeCos n k)

/-- Definitional unfolding of `laplacian1DEig`. -/
theorem laplacian1DEig_def (n : ℕ) (k : Fin n) :
    laplacian1DEig n k = (2 / meshStep n ^ 2) * (1 - modeCos n k) := by
  unfold laplacian1DEig; rfl

/-- Evaluation lemma for `laplacian1DEig`. -/
@[simp, grind =]
theorem laplacian1DEig_apply (n : ℕ) (k : Fin n) :
    laplacian1DEig n k = (2 / meshStep n ^ 2) * (1 - modeCos n k) := by
  unfold laplacian1DEig; rfl

/-- Closed-form 2D Laplacian eigenvalue `(2 / h²) ∑_{j=1}^2 (1 - cos(π h k_j))`
(`mass_CG.tex:147`, `d = 2`). -/
noncomputable def laplacian2DEig (n : ℕ) (k : Fin n × Fin n) : ℝ :=
  (2 / meshStep n ^ 2) * ((1 - modeCos n k.1) + (1 - modeCos n k.2))

/-- Definitional unfolding of `laplacian2DEig`. -/
theorem laplacian2DEig_def (n : ℕ) (k : Fin n × Fin n) :
    laplacian2DEig n k = (2 / meshStep n ^ 2) * ((1 - modeCos n k.1) + (1 - modeCos n k.2)) := by
  unfold laplacian2DEig; rfl

/-- Evaluation lemma for `laplacian2DEig`. -/
@[simp, grind =]
theorem laplacian2DEig_apply (n : ℕ) (k : Fin n × Fin n) :
    laplacian2DEig n k = (2 / meshStep n ^ 2) * ((1 - modeCos n k.1) + (1 - modeCos n k.2)) := by
  unfold laplacian2DEig; rfl

/-- Closed-form 3D Laplacian eigenvalue `(2 / h²) ∑_{j=1}^3 (1 - cos(π h k_j))`
(`mass_CG.tex:147`, `d = 3`). -/
noncomputable def laplacian3DEig (n : ℕ) (k : (Fin n × Fin n) × Fin n) : ℝ :=
  (2 / meshStep n ^ 2) * ((1 - modeCos n k.1.1) + (1 - modeCos n k.1.2) + (1 - modeCos n k.2))

/-- Definitional unfolding of `laplacian3DEig`. -/
theorem laplacian3DEig_def (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    laplacian3DEig n k =
      (2 / meshStep n ^ 2) *
        ((1 - modeCos n k.1.1) + (1 - modeCos n k.1.2) + (1 - modeCos n k.2)) := by
  unfold laplacian3DEig; rfl

/-- Evaluation lemma for `laplacian3DEig`. -/
@[simp, grind =]
theorem laplacian3DEig_apply (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    laplacian3DEig n k =
      (2 / meshStep n ^ 2) *
        ((1 - modeCos n k.1.1) + (1 - modeCos n k.1.2) + (1 - modeCos n k.2)) := by
  unfold laplacian3DEig; rfl

/-- **Lemma 2.1 (`d = 1`, `mass_CG.tex:144-149`)**: the DST-I eigenvalue of `laplacian1D n` equals
`(2 / h²) (1 - cos(π h (k + 1)))`. -/
theorem laplacian1DRawEig_eq (n : ℕ) (k : Fin n) :
    laplacian1DRawEig n k = laplacian1DEig n k := by
  rw [laplacian1DRawEig_def, Matrix.poissonTridiagEigenvalue_apply, ← modeCos_eq_div,
    laplacian1DEig_apply]
  ring

/-- **Lemma 2.1 (`d = 2`, `mass_CG.tex:144-149`)**: the DST-I eigenvalue of `laplacian2D n` equals
`(2 / h²) ∑_{j=1}^2 (1 - cos(π h (k_j + 1)))`. -/
theorem laplacian2DRawEig_eq (n : ℕ) (k : Fin n × Fin n) :
    laplacian2DRawEig n k = laplacian2DEig n k := by
  rw [laplacian2DRawEig_def, Matrix.laplacian2DEigenvalue_apply,
    Matrix.poissonTridiagEigenvalue_apply, Matrix.poissonTridiagEigenvalue_apply,
    ← modeCos_eq_div, ← modeCos_eq_div, laplacian2DEig_apply]
  ring

/-- **Lemma 2.1 (`d = 3`, `mass_CG.tex:144-149`)**: the DST-I eigenvalue of `laplacian3D n` equals
`(2 / h²) ∑_{j=1}^3 (1 - cos(π h (k_j + 1)))`. -/
theorem laplacian3DRawEig_eq (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    laplacian3DRawEig n k = laplacian3DEig n k := by
  rw [laplacian3DRawEig_def, Matrix.poissonTridiagEigenvalue_apply,
    Matrix.poissonTridiagEigenvalue_apply, Matrix.poissonTridiagEigenvalue_apply,
    ← modeCos_eq_div, ← modeCos_eq_div, ← modeCos_eq_div, laplacian3DEig_apply]
  ring

/-- Strict positivity of every eigenvalue of `laplacian1D n`. -/
theorem laplacian1DEig_pos (n : ℕ) (k : Fin n) : 0 < laplacian1DEig n k := by
  rw [laplacian1DEig_apply]
  have hh := meshStep_pos n
  have hc : 0 < 1 - modeCos n k := sub_pos.mpr (modeCos_lt_one n k)
  positivity

/-- Strict positivity of every eigenvalue of `laplacian2D n`. -/
theorem laplacian2DEig_pos (n : ℕ) (k : Fin n × Fin n) : 0 < laplacian2DEig n k := by
  rw [laplacian2DEig_apply]
  have hh := meshStep_pos n
  have hc1 : 0 < 1 - modeCos n k.1 := sub_pos.mpr (modeCos_lt_one n k.1)
  have hc2 : 0 < 1 - modeCos n k.2 := sub_pos.mpr (modeCos_lt_one n k.2)
  positivity

/-- Strict positivity of every eigenvalue of `laplacian3D n`. -/
theorem laplacian3DEig_pos (n : ℕ) (k : (Fin n × Fin n) × Fin n) : 0 < laplacian3DEig n k := by
  rw [laplacian3DEig_apply]
  have hh := meshStep_pos n
  have hc1 : 0 < 1 - modeCos n k.1.1 := sub_pos.mpr (modeCos_lt_one n k.1.1)
  have hc2 : 0 < 1 - modeCos n k.1.2 := sub_pos.mpr (modeCos_lt_one n k.1.2)
  have hc3 : 0 < 1 - modeCos n k.2 := sub_pos.mpr (modeCos_lt_one n k.2)
  positivity

end LaplacianEigenvalues

/-! ### Lemma 2.2: Eigenvalues of `M_d` (`d = 1, 2, 3`) -/

section MassEigenvalues

/-- Closed-form 1D scaled mass eigenvalue `(h² / 3) (2 + cos(π h k))`
(`mass_CG.tex:155`, `d = 1`). -/
noncomputable def scaledMass1DEig (n : ℕ) (k : Fin n) : ℝ :=
  (meshStep n ^ 2 / 3) * (2 + modeCos n k)

/-- Definitional unfolding of `scaledMass1DEig`. -/
theorem scaledMass1DEig_def (n : ℕ) (k : Fin n) :
    scaledMass1DEig n k = (meshStep n ^ 2 / 3) * (2 + modeCos n k) := by
  unfold scaledMass1DEig; rfl

/-- Evaluation lemma for `scaledMass1DEig`. -/
@[simp, grind =]
theorem scaledMass1DEig_apply (n : ℕ) (k : Fin n) :
    scaledMass1DEig n k = (meshStep n ^ 2 / 3) * (2 + modeCos n k) := by
  unfold scaledMass1DEig; rfl

/-- Closed-form 2D scaled mass eigenvalue `(h² / 9) ∏_{j=1}^2 (2 + cos(π h k_j))`
(`mass_CG.tex:155`, `d = 2`). -/
noncomputable def scaledMass2DEig (n : ℕ) (k : Fin n × Fin n) : ℝ :=
  (meshStep n ^ 2 / 9) * ((2 + modeCos n k.1) * (2 + modeCos n k.2))

/-- Definitional unfolding of `scaledMass2DEig`. -/
theorem scaledMass2DEig_def (n : ℕ) (k : Fin n × Fin n) :
    scaledMass2DEig n k = (meshStep n ^ 2 / 9) * ((2 + modeCos n k.1) * (2 + modeCos n k.2)) := by
  unfold scaledMass2DEig; rfl

/-- Evaluation lemma for `scaledMass2DEig`. -/
@[simp, grind =]
theorem scaledMass2DEig_apply (n : ℕ) (k : Fin n × Fin n) :
    scaledMass2DEig n k = (meshStep n ^ 2 / 9) * ((2 + modeCos n k.1) * (2 + modeCos n k.2)) := by
  unfold scaledMass2DEig; rfl

/-- Closed-form 3D scaled mass eigenvalue `(h² / 27) ∏_{j=1}^3 (2 + cos(π h k_j))`
(`mass_CG.tex:155`, `d = 3`). -/
noncomputable def scaledMass3DEig (n : ℕ) (k : (Fin n × Fin n) × Fin n) : ℝ :=
  (meshStep n ^ 2 / 27) *
    ((2 + modeCos n k.1.1) * (2 + modeCos n k.1.2) * (2 + modeCos n k.2))

/-- Definitional unfolding of `scaledMass3DEig`. -/
theorem scaledMass3DEig_def (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    scaledMass3DEig n k =
      (meshStep n ^ 2 / 27) *
        ((2 + modeCos n k.1.1) * (2 + modeCos n k.1.2) * (2 + modeCos n k.2)) := by
  unfold scaledMass3DEig; rfl

/-- Evaluation lemma for `scaledMass3DEig`. -/
@[simp, grind =]
theorem scaledMass3DEig_apply (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    scaledMass3DEig n k =
      (meshStep n ^ 2 / 27) *
        ((2 + modeCos n k.1.1) * (2 + modeCos n k.1.2) * (2 + modeCos n k.2)) := by
  unfold scaledMass3DEig; rfl

/-- **Lemma 2.2 (`d = 1`, `mass_CG.tex:152-157`)**: the DST-I eigenvalue of `scaledMass1D n` equals
`(h² / 3) (2 + cos(π h (k + 1)))`. -/
theorem scaledMass1DRawEig_eq (n : ℕ) (k : Fin n) :
    scaledMass1DRawEig n k = scaledMass1DEig n k := by
  rw [scaledMass1DRawEig_def, Matrix.massTridiagEigenvalue_apply, ← modeCos_eq_div,
    scaledMass1DEig_apply]
  ring

/-- **Lemma 2.2 (`d = 2`, `mass_CG.tex:152-157`)**: the DST-I eigenvalue of `scaledMass2D n` equals
`(h² / 9) ∏_{j=1}^2 (2 + cos(π h (k_j + 1)))`. -/
theorem scaledMass2DRawEig_eq (n : ℕ) (k : Fin n × Fin n) :
    scaledMass2DRawEig n k = scaledMass2DEig n k := by
  rw [scaledMass2DRawEig_def, Matrix.q1Mass2DEigenvalue_apply, Matrix.massTridiagEigenvalue_apply,
    Matrix.massTridiagEigenvalue_apply, ← modeCos_eq_div, ← modeCos_eq_div,
    scaledMass2DEig_apply]
  ring

/-- **Lemma 2.2 (`d = 3`, `mass_CG.tex:152-157`)**: the DST-I eigenvalue of `scaledMass3D n` equals
`(h² / 27) ∏_{j=1}^3 (2 + cos(π h (k_j + 1)))`. -/
theorem scaledMass3DRawEig_eq (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    scaledMass3DRawEig n k = scaledMass3DEig n k := by
  have hh := meshStep_ne_zero n
  rw [scaledMass3DRawEig_def, Matrix.massTridiagEigenvalue_apply,
    Matrix.massTridiagEigenvalue_apply, Matrix.massTridiagEigenvalue_apply,
    ← modeCos_eq_div, ← modeCos_eq_div, ← modeCos_eq_div, scaledMass3DEig_apply]
  field_simp [hh]; ring

/-- Strict positivity of every eigenvalue of `scaledMass1D n`. -/
theorem scaledMass1DEig_pos (n : ℕ) (k : Fin n) : 0 < scaledMass1DEig n k := by
  rw [scaledMass1DEig_apply]
  have hh := meshStep_pos n
  have hc : 0 < 2 + modeCos n k := by linarith [neg_one_lt_modeCos n k]
  positivity

/-- Strict positivity of every eigenvalue of `scaledMass2D n`. -/
theorem scaledMass2DEig_pos (n : ℕ) (k : Fin n × Fin n) : 0 < scaledMass2DEig n k := by
  rw [scaledMass2DEig_apply]
  have hh := meshStep_pos n
  have hc1 : 0 < 2 + modeCos n k.1 := by linarith [neg_one_lt_modeCos n k.1]
  have hc2 : 0 < 2 + modeCos n k.2 := by linarith [neg_one_lt_modeCos n k.2]
  positivity

/-- Strict positivity of every eigenvalue of `scaledMass3D n`. -/
theorem scaledMass3DEig_pos (n : ℕ) (k : (Fin n × Fin n) × Fin n) : 0 < scaledMass3DEig n k := by
  rw [scaledMass3DEig_apply]
  have hh := meshStep_pos n
  have hc1 : 0 < 2 + modeCos n k.1.1 := by linarith [neg_one_lt_modeCos n k.1.1]
  have hc2 : 0 < 2 + modeCos n k.1.2 := by linarith [neg_one_lt_modeCos n k.1.2]
  have hc3 : 0 < 2 + modeCos n k.2 := by linarith [neg_one_lt_modeCos n k.2]
  positivity

end MassEigenvalues

/-! ### Lemma 2.3: Condition Number of `A_d` -/

section LaplacianConditionNumber

private lemma iSup_eq_of_isGreatest {I : Type*} [Nonempty I] {f : I → ℝ} {upper : ℝ}
    (hmax : ∀ i, f i ≤ upper) (hatt : ∃ i, f i = upper) : (⨆ i, f i) = upper := by
  refine le_antisymm (ciSup_le hmax) ?_
  rcases hatt with ⟨i, hi⟩
  rw [← hi]
  exact le_ciSup ⟨upper, Set.forall_mem_range.mpr hmax⟩ i

private lemma iInf_eq_of_isLeast {I : Type*} [Nonempty I] {f : I → ℝ} {lower : ℝ}
    (hmin : ∀ i, lower ≤ f i) (hatt : ∃ i, f i = lower) : (⨅ i, f i) = lower := by
  refine le_antisymm ?_ (le_ciInf hmin)
  rcases hatt with ⟨i, hi⟩
  rw [← hi]
  exact ciInf_le ⟨lower, Set.forall_mem_range.mpr hmin⟩ i

private lemma modeCos_first_eq {n : ℕ} (hn : 1 ≤ n) :
    modeCos n ⟨0, hn⟩ = Real.cos (Real.pi * meshStep n) := by
  rw [modeCos_def]; simp

private lemma modeCos_last_eq {n : ℕ} (hn : 1 ≤ n) :
    modeCos n ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      Real.cos (Real.pi * meshStep n * (n : ℝ)) := by
  rw [modeCos_def]
  have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
    have : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    exact_mod_cast this
  simp [hcast]

/-- **Lemma 2.3 (`d = 1`, `mass_CG.tex:159-164`)**:
for every `1 ≤ n`, `κ₂(A₁) = (1 - cos(π h n)) / (1 - cos(π h))`. -/
theorem l2CondNumber_laplacian1D {n : ℕ} (hn : 1 ≤ n) :
    (laplacian1D n).PosDef ∧
      (laplacian1D n).l2CondNumber =
        (1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) /
          (1 - Real.cos (Real.pi * meshStep n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdiag : Matrix.dstMatrix n * laplacian1D n * Matrix.dstMatrix n =
      Matrix.diagonal (laplacian1DEig n) := by
    rw [dstMatrix_mul_laplacian1D_mul_dstMatrix]
    congr 1; exact funext (laplacian1DRawEig_eq n)
  obtain ⟨hpd, hcond⟩ := l2CondNumber_of_orthog_diag (Matrix.isSymm_dstMatrix n)
    (Matrix.dstMatrix_mul_self n) hdiag (laplacian1DEig_pos n)
  have hh_pos : 0 < 2 / meshStep n ^ 2 := by have := meshStep_pos n; positivity
  have hsup : (⨆ k, laplacian1DEig n k) =
      (2 / meshStep n ^ 2) * (1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) := by
    refine iSup_eq_of_isGreatest
      (fun k ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (last_le_modeCos k) 1) hh_pos.le)
      ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, by rw [laplacian1DEig_apply, modeCos_last_eq hn]⟩
  have hinf : (⨅ k, laplacian1DEig n k) =
      (2 / meshStep n ^ 2) * (1 - Real.cos (Real.pi * meshStep n)) := by
    refine iInf_eq_of_isLeast
      (fun k ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (modeCos_le_first k) 1) hh_pos.le)
      ⟨⟨0, hn⟩, by rw [laplacian1DEig_apply, modeCos_first_eq hn]⟩
  exact ⟨hpd, by rw [hcond, hsup, hinf, mul_div_mul_left _ _ hh_pos.ne']⟩

/-- **Lemma 2.3 (`d = 2`, `mass_CG.tex:159-164`)**:
for every `1 ≤ n`, `κ₂(A₂) = (1 - cos(π h n)) / (1 - cos(π h))`. -/
theorem l2CondNumber_laplacian2D {n : ℕ} (hn : 1 ≤ n) :
    (laplacian2D n).PosDef ∧
      (laplacian2D n).l2CondNumber =
        (1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) /
          (1 - Real.cos (Real.pi * meshStep n)) := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  have hdiag : Matrix.dstMatrix2D n * laplacian2D n * Matrix.dstMatrix2D n =
      Matrix.diagonal (laplacian2DEig n) := by
    rw [dstMatrix2D_mul_laplacian2D_mul_dstMatrix2D]
    congr 1; exact funext (laplacian2DRawEig_eq n)
  obtain ⟨hpd, hcond⟩ := l2CondNumber_of_orthog_diag (Matrix.isSymm_dstMatrix2D n)
    (Matrix.dstMatrix2D_mul_self n) hdiag (laplacian2DEig_pos n)
  have hh_pos : 0 < 2 / meshStep n ^ 2 := by have := meshStep_pos n; positivity
  let k0 : Fin n := ⟨0, hn⟩
  let klast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hsup : (⨆ k, laplacian2DEig n k) =
      (2 / meshStep n ^ 2) * (2 * (1 - Real.cos (Real.pi * meshStep n * (n : ℝ)))) := by
    refine iSup_eq_of_isGreatest (fun k ↦ ?_) ⟨(klast, klast), by
      rw [laplacian2DEig_apply, modeCos_last_eq hn]; ring⟩
    rw [laplacian2DEig_apply]
    have h1 := last_le_modeCos k.1; have h2 := last_le_modeCos k.2
    exact mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
  have hinf : (⨅ k, laplacian2DEig n k) =
      (2 / meshStep n ^ 2) * (2 * (1 - Real.cos (Real.pi * meshStep n))) := by
    refine iInf_eq_of_isLeast (fun k ↦ ?_) ⟨(k0, k0), by
      rw [laplacian2DEig_apply, modeCos_first_eq hn]; ring⟩
    rw [laplacian2DEig_apply]
    have h1 := modeCos_le_first k.1; have h2 := modeCos_le_first k.2
    exact mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
  exact ⟨hpd, by
    rw [hcond, hsup, hinf, mul_div_mul_left _ _ hh_pos.ne', mul_div_mul_left _ _ two_ne_zero]⟩

/-- **Lemma 2.3 (`d = 3`, `mass_CG.tex:159-164`)**:
for every `1 ≤ n`, `κ₂(A₃) = (1 - cos(π h n)) / (1 - cos(π h))`. -/
theorem l2CondNumber_laplacian3D {n : ℕ} (hn : 1 ≤ n) :
    (laplacian3D n).PosDef ∧
      (laplacian3D n).l2CondNumber =
        (1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) /
          (1 - Real.cos (Real.pi * meshStep n)) := by
  have : Nonempty ((Fin n × Fin n) × Fin n) := ⟨((⟨0, hn⟩, ⟨0, hn⟩), ⟨0, hn⟩)⟩
  have hdiag : dstMatrix3D n * laplacian3D n * dstMatrix3D n =
      Matrix.diagonal (laplacian3DEig n) := by
    rw [dstMatrix3D_mul_laplacian3D_mul_dstMatrix3D]
    congr 1; exact funext (laplacian3DRawEig_eq n)
  obtain ⟨hpd, hcond⟩ := l2CondNumber_of_orthog_diag (isSymm_dstMatrix3D n)
    (dstMatrix3D_mul_self n) hdiag (laplacian3DEig_pos n)
  have hh_pos : 0 < 2 / meshStep n ^ 2 := by have := meshStep_pos n; positivity
  let k0 : Fin n := ⟨0, hn⟩
  let klast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hsup : (⨆ k, laplacian3DEig n k) =
      (2 / meshStep n ^ 2) * (3 * (1 - Real.cos (Real.pi * meshStep n * (n : ℝ)))) := by
    refine iSup_eq_of_isGreatest (fun k ↦ ?_) ⟨((klast, klast), klast), by
      rw [laplacian3DEig_apply, modeCos_last_eq hn]; ring⟩
    rw [laplacian3DEig_apply]
    have h1 := last_le_modeCos k.1.1; have h2 := last_le_modeCos k.1.2
    have h3 := last_le_modeCos k.2
    exact mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
  have hinf : (⨅ k, laplacian3DEig n k) =
      (2 / meshStep n ^ 2) * (3 * (1 - Real.cos (Real.pi * meshStep n))) := by
    refine iInf_eq_of_isLeast (fun k ↦ ?_) ⟨((k0, k0), k0), by
      rw [laplacian3DEig_apply, modeCos_first_eq hn]; ring⟩
    rw [laplacian3DEig_apply]
    have h1 := modeCos_le_first k.1.1; have h2 := modeCos_le_first k.1.2
    have h3 := modeCos_le_first k.2
    exact mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
  exact ⟨hpd, by
    rw [hcond, hsup, hinf, mul_div_mul_left _ _ hh_pos.ne', mul_div_mul_left _ _ (by norm_num)]⟩

/-- Divergence of the unpreconditioned Laplacian condition number (`mass_CG.tex:165`):
as `n → ∞` (`h → 0`), `κ₂(A₁) → +∞` (and identically for `A₂, A₃`). -/
theorem tendsto_l2CondNumber_laplacian1D :
    Tendsto (fun n ↦ (laplacian1D n).l2CondNumber) atTop atTop := by
  have hev : ∀ᶠ n in atTop, (laplacian1D n).l2CondNumber =
      (1 + Real.cos (Real.pi * meshStep n)) / (1 - Real.cos (Real.pi * meshStep n)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [(l2CondNumber_laplacian1D hn).2, cos_pi_mul_meshStep_mul_nat]
    ring
  rw [tendsto_congr' hev]
  have htheta : Tendsto (fun n ↦ Real.pi * meshStep n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := Real.pi)).mul tendsto_meshStep
  have hcos : Tendsto (fun n ↦ Real.cos (Real.pi * meshStep n)) atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using
      (Real.continuous_cos.tendsto 0).comp htheta
  have hnum : Tendsto (fun n ↦ 1 + Real.cos (Real.pi * meshStep n)) atTop (nhds 2) := by
    simpa only [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hcos
  have hden0 : Tendsto (fun n ↦ 1 - Real.cos (Real.pi * meshStep n)) atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcos
  have hden_pos : ∀ᶠ n in atTop, 0 < 1 - Real.cos (Real.pi * meshStep n) :=
    Eventually.of_forall one_sub_cos_pi_mul_meshStep_pos
  have hden_nhds :
      Tendsto (fun n ↦ 1 - Real.cos (Real.pi * meshStep n)) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0 hden_pos
  have hinv : Tendsto (fun n ↦ (1 - Real.cos (Real.pi * meshStep n))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_nhds
  have hprod := Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hnum hinv
  simpa only [div_eq_mul_inv] using hprod

end LaplacianConditionNumber

/-! ### Theorem 2.1 (Part 1): Eigenvalues of `T_d = M_d A_d` -/

section PreconditionedEigenvalues

/-- Closed-form 1D preconditioned eigenvalue `(2 / 3) (2 + cos(π h k)) (1 - cos(π h k))`
(`\label{eq:T_d-eigs}`, `mass_CG.tex:172`, `d = 1`). -/
noncomputable def precondLaplacian1DEig (n : ℕ) (k : Fin n) : ℝ :=
  (2 / 3) * ((2 + modeCos n k) * (1 - modeCos n k))

/-- Definitional unfolding of `precondLaplacian1DEig`. -/
theorem precondLaplacian1DEig_def (n : ℕ) (k : Fin n) :
    precondLaplacian1DEig n k = (2 / 3) * ((2 + modeCos n k) * (1 - modeCos n k)) := by
  unfold precondLaplacian1DEig; rfl

/-- Evaluation lemma for `precondLaplacian1DEig`. -/
@[simp, grind =]
theorem precondLaplacian1DEig_apply (n : ℕ) (k : Fin n) :
    precondLaplacian1DEig n k = (2 / 3) * ((2 + modeCos n k) * (1 - modeCos n k)) := by
  unfold precondLaplacian1DEig; rfl

/-- Closed-form 2D preconditioned eigenvalue
`(2 / 9) (∏_{j=1}^2 (2 + cos(π h k_j))) (∑_{j=1}^2 (1 - cos(π h k_j)))`
(`\label{eq:T_d-eigs}`, `mass_CG.tex:172`, `d = 2`). -/
noncomputable def precondLaplacian2DEig (n : ℕ) (k : Fin n × Fin n) : ℝ :=
  (2 / 9) * (((2 + modeCos n k.1) * (2 + modeCos n k.2)) *
    ((1 - modeCos n k.1) + (1 - modeCos n k.2)))

/-- Definitional unfolding of `precondLaplacian2DEig`. -/
theorem precondLaplacian2DEig_def (n : ℕ) (k : Fin n × Fin n) :
    precondLaplacian2DEig n k =
      (2 / 9) * (((2 + modeCos n k.1) * (2 + modeCos n k.2)) *
        ((1 - modeCos n k.1) + (1 - modeCos n k.2))) := by
  unfold precondLaplacian2DEig; rfl

/-- Evaluation lemma for `precondLaplacian2DEig`. -/
@[simp, grind =]
theorem precondLaplacian2DEig_apply (n : ℕ) (k : Fin n × Fin n) :
    precondLaplacian2DEig n k =
      (2 / 9) * (((2 + modeCos n k.1) * (2 + modeCos n k.2)) *
        ((1 - modeCos n k.1) + (1 - modeCos n k.2))) := by
  unfold precondLaplacian2DEig; rfl

/-- Closed-form 3D preconditioned eigenvalue
`(2 / 27) (∏_{j=1}^3 (2 + cos(π h k_j))) (∑_{j=1}^3 (1 - cos(π h k_j)))`
(`\label{eq:T_d-eigs}`, `mass_CG.tex:172`, `d = 3`). -/
noncomputable def precondLaplacian3DEig (n : ℕ) (k : (Fin n × Fin n) × Fin n) : ℝ :=
  (2 / 27) *
    (((2 + modeCos n k.1.1) * (2 + modeCos n k.1.2) * (2 + modeCos n k.2)) *
     ((1 - modeCos n k.1.1) + (1 - modeCos n k.1.2) + (1 - modeCos n k.2)))

/-- Definitional unfolding of `precondLaplacian3DEig`. -/
theorem precondLaplacian3DEig_def (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    precondLaplacian3DEig n k =
      (2 / 27) *
        (((2 + modeCos n k.1.1) * (2 + modeCos n k.1.2) * (2 + modeCos n k.2)) *
         ((1 - modeCos n k.1.1) + (1 - modeCos n k.1.2) + (1 - modeCos n k.2))) := by
  unfold precondLaplacian3DEig; rfl

/-- Evaluation lemma for `precondLaplacian3DEig`. -/
@[simp, grind =]
theorem precondLaplacian3DEig_apply (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    precondLaplacian3DEig n k =
      (2 / 27) *
        (((2 + modeCos n k.1.1) * (2 + modeCos n k.1.2) * (2 + modeCos n k.2)) *
         ((1 - modeCos n k.1.1) + (1 - modeCos n k.1.2) + (1 - modeCos n k.2))) := by
  unfold precondLaplacian3DEig; rfl

/-- **Theorem 2.1 (`\label{eq:T_d-eigs}`, `d = 1`, `mass_CG.tex:172`)**: the DST-I eigenvalue of
`T₁ = M₁ A₁` equals `(2 / 3) (2 + cos(π h (k + 1))) (1 - cos(π h (k + 1)))`. -/
theorem precondLaplacian1DRawEig_eq (n : ℕ) (k : Fin n) :
    precondLaplacian1DRawEig n k = precondLaplacian1DEig n k := by
  have hh := meshStep_ne_zero n
  rw [precondLaplacian1DRawEig_def, scaledMass1DRawEig_eq, laplacian1DRawEig_eq,
    scaledMass1DEig_apply, laplacian1DEig_apply, precondLaplacian1DEig_apply]
  field_simp [hh]

/-- **Theorem 2.1 (`\label{eq:T_d-eigs}`, `d = 2`, `mass_CG.tex:172`)**: the DST-I eigenvalue of
`T₂ = M₂ A₂` equals
`(2 / 9) (∏_{j=1}^2 (2 + cos(π h (k_j + 1)))) (∑_{j=1}^2 (1 - cos(π h (k_j + 1))))`. -/
theorem precondLaplacian2DRawEig_eq (n : ℕ) (k : Fin n × Fin n) :
    precondLaplacian2DRawEig n k = precondLaplacian2DEig n k := by
  have hh := meshStep_ne_zero n
  rw [precondLaplacian2DRawEig_def, scaledMass2DRawEig_eq, laplacian2DRawEig_eq,
    scaledMass2DEig_apply, laplacian2DEig_apply, precondLaplacian2DEig_apply]
  field_simp [hh]

/-- **Theorem 2.1 (`\label{eq:T_d-eigs}`, `d = 3`, `mass_CG.tex:172`)**: the DST-I eigenvalue of
`T₃ = M₃ A₃` equals
`(2 / 27) (∏_{j=1}^3 (2 + cos(π h (k_j + 1)))) (∑_{j=1}^3 (1 - cos(π h (k_j + 1))))`. -/
theorem precondLaplacian3DRawEig_eq (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    precondLaplacian3DRawEig n k = precondLaplacian3DEig n k := by
  have hh := meshStep_ne_zero n
  rw [precondLaplacian3DRawEig_def, scaledMass3DRawEig_eq, laplacian3DRawEig_eq,
    scaledMass3DEig_apply, laplacian3DEig_apply, precondLaplacian3DEig_apply]
  field_simp [hh]

/-- Strict positivity of every eigenvalue of `precondLaplacian1D n`. -/
theorem precondLaplacian1DEig_pos (n : ℕ) (k : Fin n) : 0 < precondLaplacian1DEig n k := by
  rw [← precondLaplacian1DRawEig_eq, precondLaplacian1DRawEig_def, scaledMass1DRawEig_eq,
    laplacian1DRawEig_eq]
  exact mul_pos (scaledMass1DEig_pos n k) (laplacian1DEig_pos n k)

/-- Strict positivity of every eigenvalue of `precondLaplacian2D n`. -/
theorem precondLaplacian2DEig_pos (n : ℕ) (k : Fin n × Fin n) : 0 < precondLaplacian2DEig n k := by
  rw [← precondLaplacian2DRawEig_eq, precondLaplacian2DRawEig_def, scaledMass2DRawEig_eq,
    laplacian2DRawEig_eq]
  exact mul_pos (scaledMass2DEig_pos n k) (laplacian2DEig_pos n k)

/-- Strict positivity of every eigenvalue of `precondLaplacian3D n`. -/
theorem precondLaplacian3DEig_pos (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    0 < precondLaplacian3DEig n k := by
  rw [← precondLaplacian3DRawEig_eq, precondLaplacian3DRawEig_def, scaledMass3DRawEig_eq,
    laplacian3DRawEig_eq]
  exact mul_pos (scaledMass3DEig_pos n k) (laplacian3DEig_pos n k)

/-- Positive definiteness and exact spectral ratio formula for `κ₂(T₁)` (`1 ≤ n`). -/
theorem l2CondNumber_precondLaplacian1D_eq_ratio {n : ℕ} (hn : 1 ≤ n) :
    (precondLaplacian1D n).PosDef ∧
      (precondLaplacian1D n).l2CondNumber =
        (⨆ k, precondLaplacian1DEig n k) / (⨅ k, precondLaplacian1DEig n k) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdiag : Matrix.dstMatrix n * precondLaplacian1D n * Matrix.dstMatrix n =
      Matrix.diagonal (precondLaplacian1DEig n) := by
    rw [dstMatrix_mul_precondLaplacian1D_mul_dstMatrix]
    congr 1; exact funext (precondLaplacian1DRawEig_eq n)
  exact l2CondNumber_of_orthog_diag (Matrix.isSymm_dstMatrix n)
    (Matrix.dstMatrix_mul_self n) hdiag (precondLaplacian1DEig_pos n)

/-- Positive definiteness and exact spectral ratio formula for `κ₂(T₂)` (`1 ≤ n`). -/
theorem l2CondNumber_precondLaplacian2D_eq_ratio {n : ℕ} (hn : 1 ≤ n) :
    (precondLaplacian2D n).PosDef ∧
      (precondLaplacian2D n).l2CondNumber =
        (⨆ k, precondLaplacian2DEig n k) / (⨅ k, precondLaplacian2DEig n k) := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  have hdiag : Matrix.dstMatrix2D n * precondLaplacian2D n * Matrix.dstMatrix2D n =
      Matrix.diagonal (precondLaplacian2DEig n) := by
    rw [dstMatrix2D_mul_precondLaplacian2D_mul_dstMatrix2D]
    congr 1; exact funext (precondLaplacian2DRawEig_eq n)
  exact l2CondNumber_of_orthog_diag (Matrix.isSymm_dstMatrix2D n)
    (Matrix.dstMatrix2D_mul_self n) hdiag (precondLaplacian2DEig_pos n)

/-- Positive definiteness and exact spectral ratio formula for `κ₂(T₃)` (`1 ≤ n`). -/
theorem l2CondNumber_precondLaplacian3D_eq_ratio {n : ℕ} (hn : 1 ≤ n) :
    (precondLaplacian3D n).PosDef ∧
      (precondLaplacian3D n).l2CondNumber =
        (⨆ k, precondLaplacian3DEig n k) / (⨅ k, precondLaplacian3DEig n k) := by
  have : Nonempty ((Fin n × Fin n) × Fin n) := ⟨((⟨0, hn⟩, ⟨0, hn⟩), ⟨0, hn⟩)⟩
  have hdiag : dstMatrix3D n * precondLaplacian3D n * dstMatrix3D n =
      Matrix.diagonal (precondLaplacian3DEig n) := by
    rw [dstMatrix3D_mul_precondLaplacian3D_mul_dstMatrix3D]
    congr 1; exact funext (precondLaplacian3DRawEig_eq n)
  exact l2CondNumber_of_orthog_diag (isSymm_dstMatrix3D n)
    (dstMatrix3D_mul_self n) hdiag (precondLaplacian3DEig_pos n)

end PreconditionedEigenvalues

end Papers.arxiv_2111_03191
