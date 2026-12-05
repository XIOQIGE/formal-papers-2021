module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14272.DoubleMatrix
public import Papers.arxiv_2112_14272.LowRankReductions
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Double Matrix Functionals and `U(d₁) × U(d₂)` Center-Gauge Counterexamples

Formalization of the Section 2.2 functionals, matrix calculus helpers, and literal
`U(d₁) × U(d₂)` center-gauge counterexamples to Propositions 2.3 and 2.4 from Seung-Yeal Ha,
Dohyun Kim, and Hansol Park, *An algebraic approach for the weak coupling of multiple Lohe tensor
models* (`arXiv:2112.14272v1`, `main.tex` lines 295–349).

## Main declarations

- **Functionals & threshold**: `matDiam`, `matGap`, `matLyap`, `matFreqInfDiam`, `prop23Threshold`,
  `matRealDiam`, `matRealGap`, `matRealLyap`, `matRealFreqDiam`.
- **Matrix calculus & `SO(d)` helpers**: `hasDerivAt_mat_entry`, `hasDerivAt_mat_of_entries`,
  `hasDerivAt_real_transpose`, `hasDerivAt_real_mul`, `so_orth`, `orth_mul_transpose`,
  `orth_norm`, `isClosed_specialOrthogonalGroup`.
- **Unitary counterexamples**: `prop23_unitary_counterexample`,
  `prop24_stateLocking_unitary_counterexample`, `prop24_orbitalStability_unitary_counterexample`.

## Source correspondence & discrepancy notes

- `main.tex` lines 316–349 (`arXiv:2112.14272v1`): functionals (316–324), Proposition 2.3
  (`\label{P2.3}`, 325–335), Proposition 2.4 (`\label{P2.4}`, 337–349).
- On `U(d₁) × U(d₂)`, Propositions 2.3–2.4 fail along the `U(1)` center gauge
  `(e^{iα_j(t)} I, e^{-iα_j(t)} I)`.
- `main.tex` line 321 repeats `H_i - H_j` for `G_i - G_j`; line 339 writes `\kappa_1` for `\kappa`.
-/

@[expose] public section

open Filter Metric Set Topology
open Complex (I)
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Section 2.2 Functionals and Aggregation Threshold -/

section Functionals

/-- Pairwise Frobenius diameter `max_{i,j} ‖U_i - U_j‖_F` of an ensemble of matrices. -/
def matDiam {N d₁ d₂ : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ ‖U p.1 - U p.2‖

theorem matDiam_def {N d₁ d₂ : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) :
    matDiam hN U = (Finset.univ : Finset (Fin N × Fin N)).sup'
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ ‖U p.1 - U p.2‖ := rfl

private lemma matDiam_nonneg {N d₁ d₂ : ℕ} (hN : 0 < N)
    (U : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) : 0 ≤ matDiam hN U :=
  (norm_nonneg _).trans (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖U p.1 - U p.2‖)
    (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))

private lemma norm_sub_le_matDiam {N d₁ d₂ : ℕ} (hN : 0 < N)
    (U : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) (i j : Fin N) : ‖U i - U j‖ ≤ matDiam hN U :=
  Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖U p.1 - U p.2‖) (Finset.mem_univ (i, j))

private lemma matDiam_const {N d₁ d₂ : ℕ} (hN : 0 < N) (M : Matrix (Fin d₁) (Fin d₂) ℂ) :
    matDiam hN (fun _ : Fin N ↦ M) = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) (matDiam_nonneg hN _)

/-- Frobenius inner-product gap `max_{i,j} |d - ⟪U_i, U_j⟫_F|` for `d × d` complex matrices. -/
def matGap {N d : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ ‖((d : ℝ) : ℂ) - ⟪U p.1, U p.2⟫_ℂ‖

theorem matGap_def {N d : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    matGap hN U = (Finset.univ : Finset (Fin N × Fin N)).sup'
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
      fun p ↦ ‖((d : ℝ) : ℂ) - ⟪U p.1, U p.2⟫_ℂ‖ := rfl

private lemma matGap_nonneg {N d : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ matGap hN U :=
  (norm_nonneg _).trans (Finset.le_sup'
    (f := fun p : Fin N × Fin N ↦ ‖((d : ℝ) : ℂ) - ⟪U p.1, U p.2⟫_ℂ‖)
    (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))

private lemma matGap_one {N d : ℕ} (hN : 0 < N) :
    matGap hN (fun _ : Fin N ↦ (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by
    have hi : ⟪(1 : Matrix (Fin d) (Fin d) ℂ), 1⟫_ℂ = ((d : ℝ) : ℂ) := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
      norm_cast
    rw [hi, sub_self, norm_zero]) (matGap_nonneg hN _)

/-- Combined diameter-and-gap Lyapunov functional `D(U) + D(V) + S(U) + S(V)`. -/
def matLyap {N d₁ d₂ : ℕ} (hN : 0 < N)
    (U : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (V : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ) : ℝ :=
  matDiam hN U + matDiam hN V + matGap hN U + matGap hN V

theorem matLyap_def {N d₁ d₂ : ℕ} (hN : 0 < N)
    (U : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (V : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ) :
    matLyap hN U V = matDiam hN U + matDiam hN V + matGap hN U + matGap hN V := rfl

/-- Entrywise `ℓ^∞` diameter `max_{i,j} max_{a,b} |H_i(a,b) - H_j(a,b)|`. -/
def matFreqInfDiam {N d : ℕ} (hN : 0 < N) (H : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (((Finset.univ : Finset (Fin N × Fin N)).sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦
      (Finset.univ : Finset (Fin d × Fin d)).sup fun q ↦
        ‖H p.1 q.1 q.2 - H p.2 q.1 q.2‖₊ : ℝ≥0) : ℝ)

theorem matFreqInfDiam_def {N d : ℕ} (hN : 0 < N) (H : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    matFreqInfDiam hN H = (((Finset.univ : Finset (Fin N × Fin N)).sup'
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦
        (Finset.univ : Finset (Fin d × Fin d)).sup fun q ↦
          ‖H p.1 q.1 q.2 - H p.2 q.1 q.2‖₊ : ℝ≥0) : ℝ) := rfl

/-- Initial-data threshold controlling homogeneous matrix aggregation. -/
def prop23Threshold (d₁ d₂ : ℕ) : ℝ :=
  (-(12 * (d₁ : ℝ) + 27) +
    Real.sqrt ((12 * (d₁ : ℝ) + 27) ^ 2 +
      48 * ((d₂ : ℝ) - 4 * Real.sqrt (d₁ : ℝ)) * (3 * (d₁ : ℝ) + 4))) /
  (4 * (3 * (d₁ : ℝ) + 4))

theorem prop23Threshold_def (d₁ d₂ : ℕ) :
    prop23Threshold d₁ d₂ =
      (-(12 * (d₁ : ℝ) + 27) +
        Real.sqrt ((12 * (d₁ : ℝ) + 27) ^ 2 +
          48 * ((d₂ : ℝ) - 4 * Real.sqrt (d₁ : ℝ)) * (3 * (d₁ : ℝ) + 4))) /
      (4 * (3 * (d₁ : ℝ) + 4)) := rfl

/-- When `d₂ ≤ d₁` and `4 √d₁ < d₂`, the Proposition 2.3 threshold is strictly less than `1 / 2`.
-/
lemma prop23Threshold_lt_half {d₁ d₂ : ℕ} (hle : d₂ ≤ d₁)
    (hgt : 4 * Real.sqrt (d₁ : ℝ) < (d₂ : ℝ)) : prop23Threshold d₁ d₂ < 1 / 2 := by
  rw [prop23Threshold_def, div_lt_div_iff₀ (by positivity) two_pos]
  have hd12 : (d₂ : ℝ) ≤ d₁ := by exact_mod_cast hle
  have h1 : (d₂ : ℝ) - 4 * Real.sqrt (d₁ : ℝ) < (d₁ : ℝ) := by
    have : 0 ≤ 4 * Real.sqrt (d₁ : ℝ) := by positivity
    linarith [show (0 : ℝ) < 4 * Real.sqrt (d₁ : ℝ) from by
      have : (0 : ℝ) < d₁ := by linarith
      positivity]
  have hsqrt : Real.sqrt ((12 * (d₁ : ℝ) + 27) ^ 2 +
      48 * ((d₂ : ℝ) - 4 * Real.sqrt (d₁ : ℝ)) * (3 * (d₁ : ℝ) + 4)) <
      12 * (d₁ : ℝ) + 27 + 2 * (3 * (d₁ : ℝ) + 4) := by
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    have h2 : 48 * ((d₂ : ℝ) - 4 * Real.sqrt (d₁ : ℝ)) * (3 * (d₁ : ℝ) + 4) <
        48 * (d₁ : ℝ) * (3 * (d₁ : ℝ) + 4) := by gcongr
    nlinarith
  linarith

private lemma one_div_110_lt_prop23Threshold_17 : 1 / 110 < prop23Threshold 17 17 := by
  rw [prop23Threshold_def, lt_div_iff₀ (by norm_num)]
  simp only [Nat.cast_ofNat]
  have hsqrt17 : 4 * Real.sqrt 17 < (33 / 2 : ℝ) := (sq_lt_sq₀ (by positivity) (by positivity)).1
    (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hlt : (233 : ℝ) < Real.sqrt ((12 * 17 + 27) ^ 2 +
      48 * (17 - 4 * Real.sqrt 17) * (3 * 17 + 4)) :=
    (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
  norm_num at hlt ⊢; linarith

/-- Pairwise Frobenius diameter of a finite family of real matrices. -/
def matRealDiam {N d₁ d₂ : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ ‖U p.1 - U p.2‖

theorem matRealDiam_def {N d₁ d₂ : ℕ} (hN : 0 < N)
    (U : Fin N → Matrix (Fin d₁) (Fin d₂) ℝ) :
    matRealDiam hN U = (Finset.univ : Finset (Fin N × Fin N)).sup'
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ ‖U p.1 - U p.2‖ := rfl

/-- Pairwise Frobenius diameter is nonnegative. -/
lemma matRealDiam_nonneg {N d₁ d₂ : ℕ} (hN : 0 < N)
    (U : Fin N → Matrix (Fin d₁) (Fin d₂) ℝ) : 0 ≤ matRealDiam hN U :=
  (norm_nonneg _).trans (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖U p.1 - U p.2‖)
    (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))

/-- Every pairwise difference norm is bounded by `matRealDiam`. -/
lemma norm_sub_le_matRealDiam {N d₁ d₂ : ℕ} (hN : 0 < N)
    (U : Fin N → Matrix (Fin d₁) (Fin d₂) ℝ) (i j : Fin N) : ‖U i - U j‖ ≤ matRealDiam hN U :=
  Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖U p.1 - U p.2‖) (Finset.mem_univ (i, j))

/-- A constant matrix family has zero `matRealDiam`. -/
lemma matRealDiam_const {N d₁ d₂ : ℕ} (hN : 0 < N) (M : Matrix (Fin d₁) (Fin d₂) ℝ) :
    matRealDiam hN (fun _ : Fin N ↦ M) = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) (matRealDiam_nonneg hN _)

/-- Frobenius inner-product gap `max_{i,j} |d - ⟪U_i, U_j⟫_ℝ|` for `d × d` real matrices. -/
def matRealGap {N d : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ |(d : ℝ) - ⟪U p.1, U p.2⟫_ℝ|

theorem matRealGap_def {N d : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    matRealGap hN U = (Finset.univ : Finset (Fin N × Fin N)).sup'
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ |(d : ℝ) - ⟪U p.1, U p.2⟫_ℝ| := rfl

/-- Real Frobenius inner-product gap is nonnegative. -/
lemma matRealGap_nonneg {N d : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ matRealGap hN U :=
  (abs_nonneg _).trans (Finset.le_sup'
    (f := fun p : Fin N × Fin N ↦ |(d : ℝ) - ⟪U p.1, U p.2⟫_ℝ|)
    (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))

/-- Real Frobenius inner-product gap of the constant identity ensemble equals zero. -/
lemma matRealGap_one {N d : ℕ} (hN : 0 < N) :
    matRealGap hN (fun _ : Fin N ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by
    have hi : ⟪(1 : Matrix (Fin d) (Fin d) ℝ), 1⟫_ℝ = (d : ℝ) := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
    rw [hi, sub_self, abs_zero]) (matRealGap_nonneg hN _)

/-- Real orthogonal-matrix Lyapunov functional `D(U) + D(V) + S(U) + S(V)`. -/
def matRealLyap {N d₁ d₂ : ℕ} (hN : 0 < N)
    (U : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (V : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ) : ℝ :=
  matRealDiam hN U + matRealDiam hN V + matRealGap hN U + matRealGap hN V

theorem matRealLyap_def {N d₁ d₂ : ℕ} (hN : 0 < N)
    (U : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (V : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ) :
    matRealLyap hN U V =
      matRealDiam hN U + matRealDiam hN V + matRealGap hN U + matRealGap hN V := rfl

/-- Pairwise Frobenius diameter `max_{i,j} ‖A_i - A_j‖_F` of real natural-frequency matrices. -/
def matRealFreqDiam {N d₁ d₂ : ℕ} (hN : 0 < N) (A : Fin N → Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  matRealDiam hN A

theorem matRealFreqDiam_def {N d₁ d₂ : ℕ} (hN : 0 < N)
    (A : Fin N → Matrix (Fin d₁) (Fin d₂) ℝ) :
    matRealFreqDiam hN A = matRealDiam hN A := rfl

end Functionals

/-! ### 2. Matrix Calculus Helpers and Literal Counterexamples -/

section RealMatHelpers

/-- Entrywise derivative of a matrix-valued curve. -/
lemma hasDerivAt_mat_entry {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n 𝕜} {f' : Matrix m n 𝕜} {t : ℝ} (hf : HasDerivAt f f' t)
    (i : m) (j : n) : HasDerivAt (fun s ↦ f s i j) (f' i j) t :=
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  ((LinearMap.mkContinuous
    { toFun := fun M : Matrix m n 𝕜 ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by dsimp; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j) :
      Matrix m n 𝕜 →L[ℝ] 𝕜)).hasFDerivAt.comp_hasDerivAt t hf

/-- Matrix derivative from entrywise derivatives. -/
lemma hasDerivAt_mat_of_entries {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n 𝕜} {f' : Matrix m n 𝕜} {t : ℝ}
    (hf : ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t) : HasDerivAt f f' t :=
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  ((LinearMap.mkContinuous
    { toFun := (Matrix.of : (m → n → 𝕜) → Matrix m n 𝕜)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Fintype.card m * Fintype.card n : ℕ)
    (fun M ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 <| by
      have hsq' : ‖Matrix.of M‖ ^ 2 = ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 := by
        rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
          ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        norm_num
      have hle : ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 ≤
          ((Fintype.card m * Fintype.card n : ℕ) : ℝ) * ‖M‖ ^ 2 := by
        calc ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2
            ≤ ∑ _i : m, ∑ _j : n, ‖M‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                gcongr; exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
          _ = ((Fintype.card m * Fintype.card n : ℕ) : ℝ) * ‖M‖ ^ 2 := by
              simp [mul_assoc]
      have hbd : ‖Matrix.of M‖ ^ 2 ≤
          (((Fintype.card m * Fintype.card n : ℕ) : ℝ) * ‖M‖) ^ 2 := by
        rw [hsq', mul_pow]
        exact hle.trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _) (sq_nonneg _))
      exact hbd) :
      (m → n → 𝕜) →L[ℝ] Matrix m n 𝕜)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ hf i j)

/-- Derivative of the transpose of a real matrix-valued curve. -/
lemma hasDerivAt_real_transpose {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᵀ) f'ᵀ t :=
  hasDerivAt_mat_of_entries fun i j ↦ hasDerivAt_mat_entry hf j i

/-- Product rule for real matrix-valued curves. -/
lemma hasDerivAt_real_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m n ℝ} {f' : Matrix l m ℝ} {g' : Matrix m n ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t :=
  hasDerivAt_mat_of_entries fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_mat_entry hf i k).mul (hasDerivAt_mat_entry hg k j)

private lemma norm_one_complex (d : ℕ) : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ = Real.sqrt (d : ℝ) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; congr 1; simp [Matrix.one_apply, apply_ite]

private lemma norm_one_real (d : ℕ) : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = Real.sqrt (d : ℝ) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; congr 1; simp [Matrix.one_apply, apply_ite]

private lemma norm_smul_one_complex (d : ℕ) (z : ℂ) :
    ‖z • (1 : Matrix (Fin d) (Fin d) ℂ)‖ = ‖z‖ * Real.sqrt (d : ℝ) := by
  rw [norm_smul, norm_one_complex]

private lemma norm_exp_I_mul_ofReal_sub_one_le (x : ℝ) :
    ‖Complex.exp (I * (x : ℂ)) - 1‖ ≤ |x| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_two] at hsin; linarith

/-- Every matrix in `SO(d)` satisfies `U * Uᵀ = 1`. -/
lemma so_orth {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ) : U * Uᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hU).1

/-- Product `U * Vᵀ` of orthogonal matrices is orthogonal. -/
lemma orth_mul_transpose {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1) : (U * Vᵀ) * (U * Vᵀ)ᵀ = 1 := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᵀ V Uᵀ, mul_eq_one_comm.1 hV, Matrix.one_mul, hU]

/-- Frobenius norm of an orthogonal `d × d` real matrix is `√d`. -/
lemma orth_norm {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1) :
    ‖U‖ = Real.sqrt (d : ℝ) := by
  calc ‖U‖ = ‖(1 : Matrix (Fin d) (Fin d) ℝ) * U‖ := by rw [Matrix.one_mul]
    _ = ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ := frobenius_norm_mul_orthogonal_right _ hU
    _ = Real.sqrt (d : ℝ) := norm_one_real d

/-- The special orthogonal group `SO(d)` is closed in `Matrix (Fin d) (Fin d) ℝ`. -/
lemma isClosed_specialOrthogonalGroup (d : ℕ) :
    IsClosed (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) := by
  have heq : (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) =
      {M | M * Mᵀ = 1} ∩ {M | M.det = 1} := by
    ext M
    simp [SetLike.mem_coe, Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  rw [heq]
  have hcontT : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Mᵀ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      ((continuous_apply i).comp
        (continuous_apply j : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j))
  exact (isClosed_eq (continuous_id.mul hcontT) continuous_const).inter
    (isClosed_eq continuous_id.matrix_det continuous_const)

end RealMatHelpers

section Counterexamples

private lemma centerGauge_isDoubleMatrixSol {N d₁ d₂ : ℕ} (κ : ℝ) (ω θ : Fin N → ℝ) :
    let H : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ := fun j ↦ (ω j : ℂ) • 1
    let G : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ := fun j ↦ ((-(ω j) : ℝ) : ℂ) • 1
    let U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ := fun j ↦ Complex.exp (I * (θ j : ℂ)) • 1
    let V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ :=
      fun j ↦ Complex.exp (I * ((-(θ j) : ℝ) : ℂ)) • 1
    let U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℂ :=
      fun t j ↦ Complex.exp (I * ((θ j - ω j * t : ℝ) : ℂ)) • 1
    let V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℂ :=
      fun t j ↦ Complex.exp (I * ((-(θ j - ω j * t) : ℝ) : ℂ)) • 1
    (∀ j, (H j).IsHermitian) ∧ (∀ j, (G j).IsHermitian) ∧
      IsDoubleMatrixSol κ H G U₀ V₀ U V := by
  intro H G U₀ V₀ U V
  have hstar : ∀ r : ℝ, star (Complex.exp (I * (r : ℂ))) = Complex.exp (I * (-r : ℂ)) := fun r ↦ by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring_nf
  have hexp_inv : ∀ r : ℝ, Complex.exp (I * (r : ℂ)) * Complex.exp (I * (-r : ℂ)) = 1 := fun r ↦ by
    rw [← Complex.exp_add]; ring_nf; simp
  have hunit : ∀ (d : ℕ) (a : ℝ),
      Complex.exp (I * (a : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    fun d a ↦ by
      rw [Matrix.mem_unitaryGroup_iff']
      change (Complex.exp (I * (a : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ *
          (Complex.exp (I * (a : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) = 1
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, hstar, mul_comm (Complex.exp (I * (-a : ℂ))), hexp_inv,
        one_smul]
  have hinner_smul : ∀ (d : ℕ) (z w : ℂ),
      ⟪z • (1 : Matrix (Fin d) (Fin d) ℂ), w • (1 : Matrix (Fin d) (Fin d) ℂ)⟫_ℂ =
        (d : ℂ) * star z * w := fun d z w ↦ by
    simp only [Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, starRingEnd_apply]
    ring
  have hcoup_zero : ∀ (da db : ℕ) (u v : Fin N → ℝ) (j k : Fin N), (∀ i, v i = -u i) →
      ⟪Complex.exp (I * (v j : ℂ)) • (1 : Matrix (Fin db) (Fin db) ℂ),
        Complex.exp (I * (v k : ℂ)) • 1⟫_ℂ •
        ((Complex.exp (I * (u k : ℂ)) • (1 : Matrix (Fin da) (Fin da) ℂ)) *
          (Complex.exp (I * (u j : ℂ)) • 1)ᴴ * (Complex.exp (I * (u j : ℂ)) • 1)) -
      ⟪Complex.exp (I * (v k : ℂ)) • (1 : Matrix (Fin db) (Fin db) ℂ),
        Complex.exp (I * (v j : ℂ)) • 1⟫_ℂ •
        ((Complex.exp (I * (u j : ℂ)) • (1 : Matrix (Fin da) (Fin da) ℂ)) *
          (Complex.exp (I * (u k : ℂ)) • 1)ᴴ * (Complex.exp (I * (u j : ℂ)) • 1)) = 0 := by
    intro da db u v j k hvu
    rw [hinner_smul, hinner_smul]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, hvu, hstar, ← Complex.ofReal_neg, neg_neg,
      ← sub_smul]
    rw [show ∀ a b c d e : ℂ,
        (db : ℂ) * a * b * (c * (d * e)) = (db : ℂ) * (a * (b * (c * (d * e)))) from
        fun _ _ _ _ _ ↦ by ring]
    simp only [← Complex.exp_add]
    have hexp_eq : Complex.exp (I * (u j : ℂ) +
        (I * ((-u k : ℝ) : ℂ) + (I * (u j : ℂ) + (I * ((-u j : ℝ) : ℂ) + I * (u k : ℂ))))) =
        Complex.exp (I * (u k : ℂ) + I * ((-u j : ℝ) : ℂ) +
          (I * (u j : ℂ) + (I * ((-u k : ℝ) : ℂ) + I * (u j : ℂ)))) := by
      congr 1; push_cast; ring
    rw [mul_assoc (db : ℂ), mul_assoc (db : ℂ), ← Complex.exp_add, ← Complex.exp_add,
      hexp_eq, sub_self, zero_smul]
  have hderiv_gauge : ∀ (d : ℕ) (a b : ℝ) (p : ℝ → ℝ) (t : ℝ), (∀ s, p s = a - b * s) →
      HasDerivAt (fun s ↦ Complex.exp (I * (p s : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))
        (-I • (((b : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
          (Complex.exp (I * (p t : ℂ)) • 1))) t := fun d a b p t hp ↦ by
    have hlin : HasDerivAt p (-b) t := by
      rw [show p = fun s ↦ a - b * s from funext hp]
      exact ((hasDerivAt_const t a).sub ((hasDerivAt_id t).const_mul b)).congr_deriv (by ring)
    refine (((hlin.ofReal_comp).const_mul I).cexp.smul_const
      (1 : Matrix (Fin d) (Fin d) ℂ)).congr_deriv ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.ofReal_neg]
    congr 1; ring
  refine ⟨fun j ↦ by simp [H, Matrix.IsHermitian, Matrix.conjTranspose_smul],
    fun j ↦ by simp [G, Matrix.IsHermitian, Matrix.conjTranspose_smul], ?_⟩
  rw [isDoubleMatrixSol_iff]
  refine ⟨fun j ↦ by simp [U, U₀], fun j ↦ by simp [V, V₀],
    fun j ↦ hunit d₁ (θ j), fun j ↦ hunit d₂ (-θ j), fun t j ↦ ?_, fun t j ↦ ?_⟩
  · rw [Finset.sum_eq_zero fun k _ ↦ by
      simpa only [U, V] using hcoup_zero d₁ d₂ (fun i ↦ θ i - ω i * t)
        (fun i ↦ -(θ i - ω i * t)) j k (fun _ ↦ rfl), smul_zero, add_zero]
    exact hderiv_gauge d₁ (θ j) (ω j) _ t (fun _ ↦ rfl)
  · rw [Finset.sum_eq_zero fun k _ ↦ by
      simpa only [U, V] using hcoup_zero d₂ d₁ (fun i ↦ -(θ i - ω i * t))
        (fun i ↦ θ i - ω i * t) j k (fun _ ↦ by ring), smul_zero, add_zero]
    exact hderiv_gauge d₂ (-θ j) (-ω j) _ t (fun s ↦ by ring)

private lemma unitary_center_diam_le {N d : ℕ} (hN : 0 < N) {δ : ℝ}
    (s : Fin N → ℝ) (hs : ∀ i j, |s i - s j| ≤ δ) :
    matDiam hN (fun j ↦ Complex.exp (I * (s j : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) ≤
      δ * Real.sqrt (d : ℝ) := by
  rw [matDiam_def]; refine Finset.sup'_le _ _ fun p _ ↦ ?_
  have hf : Complex.exp (I * (s p.1 : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      Complex.exp (I * (s p.2 : ℂ)) • 1 =
      (Complex.exp (I * (s p.2 : ℂ)) * (Complex.exp (I * ((s p.1 - s p.2 : ℝ) : ℂ)) - 1)) • 1 := by
    rw [← sub_smul]; congr 1; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; push_cast; ring_nf
  rw [hf, norm_smul_one_complex, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact (mul_le_mul_of_nonneg_right (norm_exp_I_mul_ofReal_sub_one_le _) (Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hs p.1 p.2) (Real.sqrt_nonneg _))

private lemma unitary_center_gap_le {N d : ℕ} (hN : 0 < N) {δ : ℝ}
    (s : Fin N → ℝ) (hs : ∀ i j, |s i - s j| ≤ δ) :
    matGap hN (fun j ↦ Complex.exp (I * (s j : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) ≤
      (d : ℝ) * δ := by
  rw [matGap_def]; refine Finset.sup'_le _ _ fun p _ ↦ ?_
  have hi : ⟪Complex.exp (I * (s p.1 : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ),
      Complex.exp (I * (s p.2 : ℂ)) • 1⟫_ℂ =
      ((d : ℝ) : ℂ) * Complex.exp (I * ((s p.2 - s p.1 : ℝ) : ℂ)) := by
    simp only [Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, map_mul, ← Complex.exp_conj,
      Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [hi, show ((d : ℝ) : ℂ) - ((d : ℝ) : ℂ) * Complex.exp (I * ((s p.2 - s p.1 : ℝ) : ℂ)) =
      ((d : ℝ) : ℂ) * (1 - Complex.exp (I * ((s p.2 - s p.1 : ℝ) : ℂ))) by ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg d), norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left (norm_exp_I_mul_ofReal_sub_one_le _) (Nat.cast_nonneg d)).trans
    (mul_le_mul_of_nonneg_left (hs p.2 p.1) (Nat.cast_nonneg d))

private lemma unitary_center_lyap_zero {N d₁ d₂ : ℕ} (hN : 0 < N) :
    matLyap hN (fun _ : Fin N ↦ Complex.exp (I * ((0 : ℝ) : ℂ)) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ))
      (fun _ : Fin N ↦ Complex.exp (I * ((-(0 : ℝ) : ℝ) : ℂ)) •
        (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) = 0 := by
  have h1 : (fun _ : Fin N ↦ Complex.exp (I * ((0 : ℝ) : ℂ)) •
      (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) = fun _ ↦ 1 := funext fun _ ↦ by simp
  have h2 : (fun _ : Fin N ↦ Complex.exp (I * ((-(0 : ℝ) : ℝ) : ℂ)) •
      (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) = fun _ ↦ 1 := funext fun _ ↦ by simp
  rw [matLyap_def, h1, h2, matDiam_const, matDiam_const, matGap_one, matGap_one]; norm_num

/-- Literal counterexample in `U(17) × U(17)` refuting convergence of `matLyap` when the
ensemble evolves on the `U(1)` center. -/
theorem prop23_unitary_counterexample :
    ∃ (H : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ) (G : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ)
      (U₀ : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ) (V₀ : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ)
      (U : ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ)
      (V : ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
      (∀ i j, H i = H j) ∧ (∀ i j, G i = G j) ∧
      (∀ j, (H j).IsHermitian) ∧ (∀ j, (G j).IsHermitian) ∧
      4 * Real.sqrt 17 < (17 : ℝ) ∧
      0 < matLyap (by decide : 0 < 2) U₀ V₀ ∧
      matLyap (by decide : 0 < 2) U₀ V₀ < prop23Threshold 17 17 ∧
      IsDoubleMatrixSol 1 H G U₀ V₀ U V ∧
      ¬ Tendsto (fun t ↦ matLyap (by decide : 0 < 2) (U t) (V t)) atTop (𝓝 0) := by
  let θ : Fin 2 → ℝ := ![0, 1 / 10000]
  let U₀ : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ :=
    fun j ↦ Complex.exp (I * (θ j : ℂ)) • 1
  let V₀ : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ :=
    fun j ↦ Complex.exp (I * ((-(θ j) : ℝ) : ℂ)) • 1
  obtain ⟨hH, hG, hsol⟩ :=
    centerGauge_isDoubleMatrixSol (N := 2) (d₁ := 17) (d₂ := 17) 1 (fun _ ↦ 0) θ
  have hsqrt17 : 4 * Real.sqrt 17 < (17 : ℝ) := (sq_lt_sq₀ (by positivity) (by positivity)).1
    (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hnorm_pos : 0 < ‖U₀ 1 - U₀ 0‖ := by
    rw [show U₀ 1 - U₀ 0 = (Complex.exp (I * ((1 / 10000 : ℝ) : ℂ)) - 1) • 1 by
        simp [U₀, θ, sub_smul], norm_smul_one_complex]
    have hsin : 0 < Real.sin ((1 / 10000 : ℝ) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    refine mul_pos (norm_pos_iff.2 fun h0 ↦ ?_) (Real.sqrt_pos.2 (by norm_num))
    have hn : ‖Complex.exp (I * ((1 / 10000 : ℝ) : ℂ)) - 1‖ = 0 := by rw [h0, norm_zero]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
      abs_of_pos hsin] at hn; linarith
  have hlyap_pos : 0 < matLyap (by decide : 0 < 2) U₀ V₀ := by
    rw [matLyap_def]
    have hd := lt_of_lt_of_le hnorm_pos (norm_sub_le_matDiam (by decide : 0 < 2) U₀ 1 0)
    linarith [matDiam_nonneg (by decide : 0 < 2) V₀,
      matGap_nonneg (by decide : 0 < 2) U₀, matGap_nonneg (by decide : 0 < 2) V₀]
  have hθ_diff : ∀ i j : Fin 2, |θ i - θ j| ≤ 1 / 10000 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [θ]
  have hsqrt17_le5 : Real.sqrt 17 ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hlyap_lt : matLyap (by decide : 0 < 2) U₀ V₀ < prop23Threshold 17 17 := by
    rw [matLyap_def]
    have hd1 := unitary_center_diam_le (d := 17) (by decide : 0 < 2) θ hθ_diff
    have hd2 := unitary_center_diam_le (d := 17) (by decide : 0 < 2) (fun j ↦ -θ j)
      fun i j ↦ by simpa only [neg_sub_neg, abs_sub_comm] using hθ_diff i j
    have hg1 := unitary_center_gap_le (d := 17) (by decide : 0 < 2) θ hθ_diff
    have hg2 := unitary_center_gap_le (d := 17) (by decide : 0 < 2) (fun j ↦ -θ j)
      fun i j ↦ by simpa only [neg_sub_neg, abs_sub_comm] using hθ_diff i j
    have h44 : matDiam (by decide : 0 < 2) U₀ + matDiam (by decide : 0 < 2) V₀ +
        matGap (by decide : 0 < 2) U₀ + matGap (by decide : 0 < 2) V₀ ≤ 44 / 10000 := by nlinarith
    exact h44.trans_lt
      ((by norm_num : (44 / 10000 : ℝ) < 1 / 110).trans one_div_110_lt_prop23Threshold_17)
  refine ⟨_, _, U₀, V₀, _, _, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hH, hG, hsqrt17, hlyap_pos,
    hlyap_lt, hsol, fun htend ↦ ?_⟩
  simp only [zero_mul, sub_zero] at htend
  exact hlyap_pos.ne' (tendsto_const_nhds_iff.1 htend)

private lemma unitary_gauge_diverges (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      Tendsto (fun t ↦ ‖Complex.exp (I * ((-(ε * t) : ℝ) : ℂ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) - M‖) atTop (𝓝 0) := by
  rintro ⟨M, hM⟩
  let a : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) * Real.pi / ε
  let b : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 1) * Real.pi / ε
  have ha_top : Tendsto a atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2)).atTop_mul_const
      Real.pi_pos).atTop_div_const hε
  have hb_top : Tendsto b atTop atTop :=
    (((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds).atTop_mul_const Real.pi_pos).atTop_div_const hε
  have ha_val : ∀ n : ℕ, Complex.exp (I * ((-(ε * a n) : ℝ) : ℂ)) = 1 := fun n ↦ by
    rw [show -(ε * a n) = -((n : ℝ) * (2 * Real.pi)) by dsimp [a]; field_simp,
      show I * ((-((n : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) =
        ((-n : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-n)
  have hb_val : ∀ n : ℕ, Complex.exp (I * ((-(ε * b n) : ℝ) : ℂ)) = -1 := fun n ↦ by
    rw [show -(ε * b n) = -Real.pi - (n : ℝ) * (2 * Real.pi) by dsimp [b]; field_simp; ring]
    push_cast
    rw [mul_sub, Complex.exp_sub, show I * ((n : ℂ) * (2 * Real.pi)) =
        ((n : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, div_one, show I * -(Real.pi : ℂ) = -(Real.pi * I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hle : ∀ n : ℕ, ‖(2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
      ‖Complex.exp (I * ((-(ε * a n) : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M‖ +
      ‖Complex.exp (I * ((-(ε * b n) : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M‖ := fun n ↦ by
    rw [ha_val n, hb_val n, one_smul, neg_one_smul]
    calc ‖(2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖
        = ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) - M) - ((-1 : Matrix (Fin 2) (Fin 2) ℂ) - M)‖ := by
          congr 1; rw [sub_sub_sub_cancel_right, sub_neg_eq_add, ← two_smul ℂ]
      _ ≤ _ := norm_sub_le _ _
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (hM.comp ha_top).add (hM.comp hb_top)) (Eventually.of_forall hle)
  rw [norm_smul_one_complex] at hlim
  simp only [Complex.norm_ofNat, Nat.cast_ofNat] at hlim
  have hpos : 0 < 2 * Real.sqrt 2 := mul_pos two_pos (Real.sqrt_pos.2 (by norm_num))
  linarith

/-- Literal counterexample in `U(2) × U(2)` refuting both constant-target and relative
state-locking along the `U(1)` center gauge for fixed `(H, G, U₀, V₀)` across all `κ > 0`. -/
theorem prop24_stateLocking_unitary_counterexample :
    ∃ (H G U₀ V₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j, (H j).IsHermitian) ∧ (∀ j, (G j).IsHermitian) ∧
      0 < matFreqInfDiam (by decide : 0 < 2) G ∧
      matFreqInfDiam (by decide : 0 < 2) G ≤ matFreqInfDiam (by decide : 0 < 2) H ∧
      matLyap (by decide : 0 < 2) U₀ V₀ = 0 ∧
      ∀ κ : ℝ, 0 < κ →
        ∃ (U V : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
          IsDoubleMatrixSol κ H G U₀ V₀ U V ∧
          (¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ, Tendsto (fun t ↦ ‖U t 1 - M‖) atTop (𝓝 0)) ∧
          (¬ ∃ R : Matrix (Fin 2) (Fin 2) ℂ,
            Tendsto (fun t ↦ ‖U t 1 * (U t 0)ᴴ - R‖) atTop (𝓝 0)) := by
  let ω : Fin 2 → ℝ := ![0, 1]
  obtain ⟨hH, hG, -⟩ :=
    centerGauge_isDoubleMatrixSol (N := 2) (d₁ := 2) (d₂ := 2) (1 : ℝ) ω (fun _ ↦ 0)
  have hinf_eq : ∀ s : Fin 2 → ℝ, (∀ i j, |s i - s j| ≤ 1) → |s 1 - s 0| = 1 →
      matFreqInfDiam (by decide : 0 < 2)
        (fun j ↦ (s j : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := fun s hs h10 ↦ by
    rw [matFreqInfDiam_def]; refine le_antisymm ?_ ?_
    · have hnn : (Finset.univ.sup' ⟨((0 : Fin 2), (0 : Fin 2)), Finset.mem_univ _⟩
          fun p : Fin 2 × Fin 2 ↦ (Finset.univ : Finset (Fin 2 × Fin 2)).sup fun q ↦
            ‖((s p.1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2 -
              ((s p.2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2‖₊) ≤
          (⟨1, zero_le_one⟩ : ℝ≥0) := by
        refine Finset.sup'_le _ _ fun p _ ↦ Finset.sup_le fun q _ ↦ ?_
        change ‖((s p.1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2 -
            ((s p.2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2‖ ≤ 1
        by_cases hq : q.1 = q.2
        · simp [hq, ← Complex.ofReal_sub, hs p.1 p.2]
        · simp [hq]
      exact hnn
    · have hle := (Finset.le_sup (f := fun q : Fin 2 × Fin 2 ↦
          ‖((s 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2 -
            ((s 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2‖₊)
          (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))).trans
        (Finset.le_sup' (f := fun p : Fin 2 × Fin 2 ↦
          (Finset.univ : Finset (Fin 2 × Fin 2)).sup fun q ↦
            ‖((s p.1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2 -
              ((s p.2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2‖₊)
          (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2))))
      have hreal : (1 : ℝ) ≤ ((‖((s 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 -
          ((s 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0‖₊ : ℝ≥0) : ℝ) := by
        simp [← Complex.ofReal_sub, h10]
      exact hreal.trans (by exact_mod_cast hle)
  have hfreqH := hinf_eq ω
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ω])
    (by simp [ω])
  have hfreqG := hinf_eq (fun j ↦ -ω j)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ω])
    (by simp [ω])
  refine ⟨_, _, _, _, hH, hG, hfreqG ▸ zero_lt_one, by rw [hfreqG, hfreqH],
    unitary_center_lyap_zero (by decide : 0 < 2), fun κ _ ↦ ?_⟩
  obtain ⟨-, -, hsol⟩ :=
    centerGauge_isDoubleMatrixSol (N := 2) (d₁ := 2) (d₂ := 2) κ ω (fun _ ↦ 0)
  refine ⟨_, _, hsol, ?_, ?_⟩ <;> simpa [ω] using unitary_gauge_diverges 1 one_pos

/-- Literal counterexample in `U(2) × U(2)` refuting orbital stability for fixed `(H, G)`
uniformly across arbitrarily small initial separation `δ ∈ (0, π)` and all `κ > 0`. -/
theorem prop24_orbitalStability_unitary_counterexample :
    ∃ (H G : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j, (H j).IsHermitian) ∧ (∀ j, (G j).IsHermitian) ∧
      0 < matFreqInfDiam (by decide : 0 < 2) G ∧
      matFreqInfDiam (by decide : 0 < 2) G ≤ matFreqInfDiam (by decide : 0 < 2) H ∧
      ∀ {δ : ℝ}, 0 < δ → δ < Real.pi →
        ∃ (U₀ V₀ Utilde₀ Vtilde₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
          matLyap (by decide : 0 < 2) U₀ V₀ = 0 ∧
          matLyap (by decide : 0 < 2) Utilde₀ Vtilde₀ < 8 * δ ∧
          ∀ κ : ℝ, 0 < κ →
            ∃ (U V Utilde Vtilde : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
              IsDoubleMatrixSol κ H G U₀ V₀ U V ∧
              IsDoubleMatrixSol κ H G Utilde₀ Vtilde₀ Utilde Vtilde ∧
              ¬ ∃ X_inf ∈ Matrix.unitaryGroup (Fin 2) ℂ,
                ∀ i : Fin 2, Tendsto (fun t ↦ ‖Utilde t i - U t i * X_inf‖) atTop (𝓝 0) := by
  let ω : Fin 2 → ℝ := ![0, 1]
  obtain ⟨hH, hG, -⟩ :=
    centerGauge_isDoubleMatrixSol (N := 2) (d₁ := 2) (d₂ := 2) (1 : ℝ) ω (fun _ ↦ 0)
  have hinf_eq : ∀ s : Fin 2 → ℝ, (∀ i j, |s i - s j| ≤ 1) → |s 1 - s 0| = 1 →
      matFreqInfDiam (by decide : 0 < 2)
        (fun j ↦ (s j : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := fun s hs h10 ↦ by
    rw [matFreqInfDiam_def]; refine le_antisymm ?_ ?_
    · have hnn : (Finset.univ.sup' ⟨((0 : Fin 2), (0 : Fin 2)), Finset.mem_univ _⟩
          fun p : Fin 2 × Fin 2 ↦ (Finset.univ : Finset (Fin 2 × Fin 2)).sup fun q ↦
            ‖((s p.1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2 -
              ((s p.2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2‖₊) ≤
          (⟨1, zero_le_one⟩ : ℝ≥0) := by
        refine Finset.sup'_le _ _ fun p _ ↦ Finset.sup_le fun q _ ↦ ?_
        change ‖((s p.1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2 -
            ((s p.2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2‖ ≤ 1
        by_cases hq : q.1 = q.2
        · simp [hq, ← Complex.ofReal_sub, hs p.1 p.2]
        · simp [hq]
      exact hnn
    · have hle := (Finset.le_sup (f := fun q : Fin 2 × Fin 2 ↦
          ‖((s 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2 -
            ((s 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2‖₊)
          (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))).trans
        (Finset.le_sup' (f := fun p : Fin 2 × Fin 2 ↦
          (Finset.univ : Finset (Fin 2 × Fin 2)).sup fun q ↦
            ‖((s p.1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2 -
              ((s p.2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) q.1 q.2‖₊)
          (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2))))
      have hreal : (1 : ℝ) ≤ ((‖((s 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 -
          ((s 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0‖₊ : ℝ≥0) : ℝ) := by
        simp [← Complex.ofReal_sub, h10]
      exact hreal.trans (by exact_mod_cast hle)
  have hfreqH := hinf_eq ω
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ω])
    (by simp [ω])
  have hfreqG := hinf_eq (fun j ↦ -ω j)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ω])
    (by simp [ω])
  refine ⟨_, _, hH, hG, hfreqG ▸ zero_lt_one, by rw [hfreqG, hfreqH], ?_⟩
  intro δ hδ0 hδpi
  let θ' : Fin 2 → ℝ := ![0, δ]
  have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hθ'_diff : ∀ i j : Fin 2, |θ' i - θ' j| ≤ δ := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [θ', hδ0.le, abs_of_pos hδ0]
  have hlyap_lt : matLyap (by decide : 0 < 2)
      (fun j ↦ Complex.exp (I * (θ' j : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (fun j ↦ Complex.exp (I * ((-(θ' j) : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) <
      8 * δ := by
    rw [matLyap_def]
    have hd1 := unitary_center_diam_le (d := 2) (by decide : 0 < 2) θ' hθ'_diff
    have hd2 := unitary_center_diam_le (d := 2) (by decide : 0 < 2) (fun j ↦ -θ' j) fun i j ↦ by
      simpa only [neg_sub_neg, abs_sub_comm] using hθ'_diff i j
    have hg1 := unitary_center_gap_le (d := 2) (by decide : 0 < 2) θ' hθ'_diff
    have hg2 := unitary_center_gap_le (d := 2) (by decide : 0 < 2) (fun j ↦ -θ' j) fun i j ↦ by
      simpa only [neg_sub_neg, abs_sub_comm] using hθ'_diff i j
    simp only [Nat.cast_ofNat] at hd1 hd2 hg1 hg2
    nlinarith
  refine ⟨_, _, _, _, unitary_center_lyap_zero (d₁ := 2) (d₂ := 2) (by decide : 0 < 2),
    hlyap_lt, fun κ _ ↦ ?_⟩
  obtain ⟨-, -, hsol1⟩ :=
    centerGauge_isDoubleMatrixSol (N := 2) (d₁ := 2) (d₂ := 2) κ ω (fun _ ↦ 0)
  obtain ⟨-, -, hsol2⟩ := centerGauge_isDoubleMatrixSol (N := 2) (d₁ := 2) (d₂ := 2) κ ω θ'
  refine ⟨_, _, _, _, hsol1, hsol2, ?_⟩
  rintro ⟨X_inf, -, hlim⟩
  have hX : X_inf = 1 := by
    have h0 : (1 : Matrix (Fin 2) (Fin 2) ℂ) - X_inf = 0 := by simpa [ω, θ'] using hlim 0
    exact (sub_eq_zero.1 h0).symm
  have h1_const : ∀ t : ℝ, ‖Complex.exp (I * ((θ' 1 - ω 1 * t : ℝ) : ℂ)) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      Complex.exp (I * ((0 - ω 1 * t : ℝ) : ℂ)) • 1 * X_inf‖ =
      ‖Complex.exp (I * (δ : ℂ)) - 1‖ * Real.sqrt 2 := fun t ↦ by
    rw [hX, Matrix.mul_one]
    have hdiff : Complex.exp (I * ((θ' 1 - ω 1 * t : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Complex.exp (I * ((0 - ω 1 * t : ℝ) : ℂ)) • 1 =
        (Complex.exp (I * ((-(1 * t) : ℝ) : ℂ)) * (Complex.exp (I * (δ : ℂ)) - 1)) • 1 := by
      simp only [ω, θ', Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub, ← sub_smul]
      congr 1; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; push_cast; ring_nf
    rw [hdiff, norm_smul_one_complex, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    simp only [Nat.cast_ofNat]
  have h1_tend := hlim 1
  simp_rw [h1_const] at h1_tend
  have hval0 := tendsto_const_nhds_iff.1 h1_tend
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith)
  have hpos : 0 < ‖Complex.exp (I * (δ : ℂ)) - 1‖ * Real.sqrt 2 := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
      abs_of_pos hsin_pos]
    exact mul_pos (by linarith) (Real.sqrt_pos.2 (by norm_num))
  linarith

end Counterexamples

end Papers.arxiv_2112_14272

end

end
