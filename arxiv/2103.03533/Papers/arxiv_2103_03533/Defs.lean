module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Existence and congruence of
   global attractors for damped and forced integrable and nonintegrable discrete nonlinear
   Schrödinger equations", arXiv:2103.03533, https://arxiv.org/abs/2103.03533, DOI:
   https://doi.org/10.1007/s10884-021-10104-3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2103.03533/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Lattice Operators, Nonlinear Vector Fields, and Local Lipschitz Estimates

Foundational definitions on the complex sequence Hilbert space `ℓ²(ℤ; ℂ)` for the damped and
forced Ablowitz–Ladik (dfAL) and discrete nonlinear Schrödinger (dfDNLS) lattice systems.

## Main declarations

- `Papers.«arxiv-2103.03533».LatticeL2`: canonical sequence Hilbert space `lp (fun _ : ℤ ↦ ℂ) 2`.
- `Papers.«arxiv-2103.03533».shiftLeft`, `Papers.«arxiv-2103.03533».shiftRight`,
  `Papers.«arxiv-2103.03533».discreteLaplacian`, `Papers.«arxiv-2103.03533».forwardDiff`,
  `Papers.«arxiv-2103.03533».backwardDiff`, `Papers.«arxiv-2103.03533».neighborSum`: bounded
  linear lattice operators and their adjoint/norm identities.
- `Papers.«arxiv-2103.03533».combinedField`, `Papers.«arxiv-2103.03533».alField`,
  `Papers.«arxiv-2103.03533».dnlsField`: autonomous vector fields on `ℓ²(ℤ; ℂ)`.
- `Papers.«arxiv-2103.03533».lipschitzOnWith_combinedField_closedBall`: local Lipschitz continuity
  of the combined vector field on bounded balls.
- `Papers.«arxiv-2103.03533».alLyapunov`,
  `Papers.«arxiv-2103.03533».summable_norm_sq_of_summable_log_one_add`: logarithmic conserved-type
  functional and `ℓ²`-summability criterion.

## Source correspondence

- `main.tex` (`arXiv:2103.03533`), Section 1 (equations (1)–(6)),
  Section 2 (`\label{Lemma:Lipschitz}`, `\label{Lemma:Pmu}`).

## Formalization notes

- In `main.tex` Section 1 (display after line 130), `(Aφ, φ)_{l²} = -‖Bφ‖_{l²}` omits the square
  on `‖Bφ‖_{l²}²`; in `(4)` (`\label{eq:boundDelta}`), `‖Δφ‖_{l²} ≤ 2` omits `‖φ‖_{l²}`.
  `inner_discreteLaplacian_self` and `norm_neighborSum_le` state the exact identities.
-/

namespace Papers.arxiv_2103_03533

open scoped ENNReal NNReal

public section

/-- The complex sequence Hilbert space `ℓ²(ℤ; ℂ)` realized via `lp (fun _ : ℤ ↦ ℂ) 2`. -/
abbrev LatticeL2 : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- Norm squared of `φ : LatticeL2` as the infinite sum of squared coordinate norms. -/
theorem norm_sq_eq_tsum (φ : LatticeL2) : ‖φ‖ ^ 2 = ∑' n : ℤ, ‖φ n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) φ
  simpa using h

/-- Summability of coordinate norm squares for every `φ : LatticeL2`. -/
theorem summable_norm_sq (φ : LatticeL2) : Summable (fun n : ℤ ↦ ‖φ n‖ ^ 2) := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp φ)
  simpa using h

/-- Coordinatewise bound `‖φ n‖ ≤ ‖φ‖` for `φ : LatticeL2`. -/
theorem norm_apply_le (φ : LatticeL2) (n : ℤ) : ‖φ n‖ ≤ ‖φ‖ :=
  lp.norm_apply_le_norm (by norm_num) φ n

/-- Complex inner product on `LatticeL2` expanded as an infinite series. -/
theorem inner_eq_tsum (φ θ : LatticeL2) :
    inner ℂ φ θ = ∑' n : ℤ, inner ℂ (φ n) (θ n) :=
  lp.inner_eq_tsum φ θ

/-- Construct an element of `LatticeL2` from a square-summable sequence `ℤ → ℂ`. -/
@[expose] noncomputable def ofSummable (f : ℤ → ℂ)
    (hf : Summable (fun n : ℤ ↦ ‖f n‖ ^ 2)) : LatticeL2 :=
  ⟨f, memℓp_gen (by simpa using hf)⟩

@[simp]
theorem ofSummable_apply (f : ℤ → ℂ) (hf : Summable (fun n : ℤ ↦ ‖f n‖ ^ 2)) (n : ℤ) :
    ofSummable f hf n = f n :=
  rfl

/-- Left lattice shift `(shiftLeft φ) n = φ (n + 1)` on `LatticeL2`. -/
@[expose] noncomputable def shiftLeft (φ : LatticeL2) : LatticeL2 :=
  ofSummable (fun n : ℤ ↦ φ (n + 1))
    (((Equiv.addRight (1 : ℤ)).summable_iff (f := fun n : ℤ ↦ ‖φ n‖ ^ 2)).mpr (summable_norm_sq φ))

@[simp]
theorem shiftLeft_apply (φ : LatticeL2) (n : ℤ) : shiftLeft φ n = φ (n + 1) :=
  rfl

/-- Right lattice shift `(shiftRight φ) n = φ (n - 1)` on `LatticeL2`. -/
@[expose] noncomputable def shiftRight (φ : LatticeL2) : LatticeL2 :=
  ofSummable (fun n : ℤ ↦ φ (n - 1))
    (((Equiv.subRight (1 : ℤ)).summable_iff (f := fun n : ℤ ↦ ‖φ n‖ ^ 2)).mpr (summable_norm_sq φ))

@[simp]
theorem shiftRight_apply (φ : LatticeL2) (n : ℤ) : shiftRight φ n = φ (n - 1) :=
  rfl

/-- `shiftLeft` preserves the `ℓ²` norm. -/
@[simp]
theorem norm_shiftLeft (φ : LatticeL2) : ‖shiftLeft φ‖ = ‖φ‖ := by
  have hsq : ‖shiftLeft φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ ‖φ n‖ ^ 2)
  nlinarith [norm_nonneg (shiftLeft φ), norm_nonneg φ]

/-- `shiftRight` preserves the `ℓ²` norm. -/
@[simp]
theorem norm_shiftRight (φ : LatticeL2) : ‖shiftRight φ‖ = ‖φ‖ := by
  have hsq : ‖shiftRight φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact (Equiv.subRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ ‖φ n‖ ^ 2)
  nlinarith [norm_nonneg (shiftRight φ), norm_nonneg φ]

/-- Forward discrete difference operator `(forwardDiff φ) n = φ (n + 1) - φ n`. -/
@[expose] noncomputable def forwardDiff (φ : LatticeL2) : LatticeL2 :=
  shiftLeft φ - φ

@[simp]
theorem forwardDiff_apply (φ : LatticeL2) (n : ℤ) : forwardDiff φ n = φ (n + 1) - φ n :=
  rfl

/-- Backward discrete difference operator `(backwardDiff φ) n = φ (n - 1) - φ n`. -/
@[expose] noncomputable def backwardDiff (φ : LatticeL2) : LatticeL2 :=
  shiftRight φ - φ

@[simp]
theorem backwardDiff_apply (φ : LatticeL2) (n : ℤ) : backwardDiff φ n = φ (n - 1) - φ n :=
  rfl

/-- Nearest-neighbor sum operator `(neighborSum φ) n = φ (n + 1) + φ (n - 1)` (`Δ`). -/
@[expose] noncomputable def neighborSum (φ : LatticeL2) : LatticeL2 :=
  shiftLeft φ + shiftRight φ

@[simp]
theorem neighborSum_apply (φ : LatticeL2) (n : ℤ) : neighborSum φ n = φ (n + 1) + φ (n - 1) :=
  rfl

/-- Discrete one-dimensional Laplacian `(discreteLaplacian φ) n = φ (n + 1) - 2 φ n + φ (n - 1)`. -/
@[expose] noncomputable def discreteLaplacian (φ : LatticeL2) : LatticeL2 :=
  shiftLeft φ - (2 : ℂ) • φ + shiftRight φ

@[simp]
theorem discreteLaplacian_apply (φ : LatticeL2) (n : ℤ) :
    discreteLaplacian φ n = φ (n + 1) - 2 * φ n + φ (n - 1) := by
  simp only [discreteLaplacian, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, shiftLeft_apply, shiftRight_apply, smul_eq_mul]

/-- Factorization `-A = B^* B` on `LatticeL2`. -/
theorem neg_discreteLaplacian_eq_backwardDiff_forwardDiff (φ : LatticeL2) :
    -discreteLaplacian φ = backwardDiff (forwardDiff φ) := by
  ext n
  simp only [lp.coeFn_neg, Pi.neg_apply, discreteLaplacian_apply, backwardDiff_apply,
    forwardDiff_apply]
  ring

/-- Factorization `-A = B B^*` on `LatticeL2`. -/
theorem neg_discreteLaplacian_eq_forwardDiff_backwardDiff (φ : LatticeL2) :
    -discreteLaplacian φ = forwardDiff (backwardDiff φ) := by
  ext n
  simp only [lp.coeFn_neg, Pi.neg_apply, discreteLaplacian_apply, backwardDiff_apply,
    forwardDiff_apply]
  ring

/-- Adjoint identity `⟪B φ, θ⟫_ℂ = ⟪φ, B^* θ⟫_ℂ` on `LatticeL2`. -/
theorem inner_forwardDiff_eq (φ θ : LatticeL2) :
    inner ℂ (forwardDiff φ) θ = inner ℂ φ (backwardDiff θ) := by
  have h1 : inner ℂ (shiftLeft φ) θ = inner ℂ φ (shiftRight θ) := by
    rw [inner_eq_tsum, inner_eq_tsum]
    have heq := (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ inner ℂ (φ n) (θ (n - 1)))
    simpa [shiftLeft_apply, shiftRight_apply] using heq
  calc
    inner ℂ (forwardDiff φ) θ = inner ℂ (shiftLeft φ - φ) θ := rfl
    _ = inner ℂ (shiftLeft φ) θ - inner ℂ φ θ := inner_sub_left _ _ _
    _ = inner ℂ φ (shiftRight θ) - inner ℂ φ θ := by rw [h1]
    _ = inner ℂ φ (shiftRight θ - θ) := (inner_sub_right _ _ _).symm
    _ = inner ℂ φ (backwardDiff θ) := rfl

/-- Dissipative identity `⟪A φ, φ⟫_ℂ = -(‖B φ‖ ^ 2 : ℂ)` (`main.tex` equation (3)). -/
theorem inner_discreteLaplacian_self (φ : LatticeL2) :
    inner ℂ (discreteLaplacian φ) φ = -((‖forwardDiff φ‖ ^ 2 : ℝ) : ℂ) := by
  have hneg : discreteLaplacian φ = -backwardDiff (forwardDiff φ) := by
    rw [← neg_discreteLaplacian_eq_backwardDiff_forwardDiff, neg_neg]
  have hadj :
      inner ℂ (backwardDiff (forwardDiff φ)) φ = inner ℂ (forwardDiff φ) (forwardDiff φ) := by
    rw [← inner_conj_symm, ← inner_forwardDiff_eq, inner_conj_symm]
  calc
    inner ℂ (discreteLaplacian φ) φ
        = inner ℂ (-backwardDiff (forwardDiff φ)) φ := by rw [hneg]
    _ = -inner ℂ (backwardDiff (forwardDiff φ)) φ := inner_neg_left _ _
    _ = -inner ℂ (forwardDiff φ) (forwardDiff φ) := by rw [hadj]
    _ = -((‖forwardDiff φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast

/-- Operator norm bound `‖A φ‖ ≤ 4 * ‖φ‖` (`main.tex` Section 1). -/
theorem norm_discreteLaplacian_le (φ : LatticeL2) :
    ‖discreteLaplacian φ‖ ≤ 4 * ‖φ‖ := by
  calc
    ‖discreteLaplacian φ‖ = ‖shiftLeft φ - (2 : ℂ) • φ + shiftRight φ‖ := rfl
    _ ≤ ‖shiftLeft φ - (2 : ℂ) • φ‖ + ‖shiftRight φ‖ := norm_add_le _ _
    _ ≤ (‖shiftLeft φ‖ + ‖(2 : ℂ) • φ‖) + ‖shiftRight φ‖ := by
        gcongr
        exact norm_sub_le _ _
    _ = ‖φ‖ + 2 * ‖φ‖ + ‖φ‖ := by
        rw [norm_shiftLeft, norm_shiftRight, norm_smul]
        norm_num
    _ = 4 * ‖φ‖ := by ring

/-- Operator norm bound `‖Δ φ‖ ≤ 2 * ‖φ‖` (`main.tex` equation (4)). -/
theorem norm_neighborSum_le (φ : LatticeL2) :
    ‖neighborSum φ‖ ≤ 2 * ‖φ‖ := by
  calc
    ‖neighborSum φ‖ = ‖shiftLeft φ + shiftRight φ‖ := rfl
    _ ≤ ‖shiftLeft φ‖ + ‖shiftRight φ‖ := norm_add_le _ _
    _ = ‖φ‖ + ‖φ‖ := by rw [norm_shiftLeft, norm_shiftRight]
    _ = 2 * ‖φ‖ := by ring

/-- Symmetry of `Δ`: `⟪Δ φ, φ⟫_ℂ` is real, so `Re ⟪-i Δ φ, φ⟫_ℂ = 0`. -/
theorem re_inner_neg_I_neighborSum_self (φ : LatticeL2) :
    RCLike.re (inner ℂ (-Complex.I • neighborSum φ) φ) = 0 := by
  have hshift : inner ℂ (shiftLeft φ) φ = starRingEnd ℂ (inner ℂ (shiftRight φ) φ) := by
    rw [inner_conj_symm, inner_eq_tsum, inner_eq_tsum]
    have heq := (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ inner ℂ (φ n) (φ (n - 1)))
    simpa [shiftLeft_apply, shiftRight_apply] using heq
  have hreal : (inner ℂ (neighborSum φ) φ).im = 0 := by
    have hsum :
        inner ℂ (neighborSum φ) φ =
          inner ℂ (shiftLeft φ) φ + inner ℂ (shiftRight φ) φ :=
      inner_add_left _ _ _
    rw [hsum, hshift, Complex.add_im, Complex.conj_im]
    ring
  rw [inner_smul_left]
  simp [hreal]

/-- Combined nonlinear term `N(θ)_n = -i μ |θ_n|² (θ_{n+1} + θ_{n-1}) - i γ |θ_n|² θ_n`. -/
@[expose] noncomputable def combinedNonlin (μ γ : ℝ) (θ : LatticeL2) : LatticeL2 :=
  ofSummable
    (fun n : ℤ ↦
      -Complex.I * ((μ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) +
        (γ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n))
    (by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        ((summable_norm_sq θ).mul_left (2 * (4 * μ ^ 2 + γ ^ 2) * ‖θ‖ ^ 4))
      have h1 : ‖θ (n + 1) + θ (n - 1)‖ ≤ 2 * ‖θ‖ := by
        calc
          ‖θ (n + 1) + θ (n - 1)‖ ≤ ‖θ (n + 1)‖ + ‖θ (n - 1)‖ := norm_add_le _ _
          _ ≤ ‖θ‖ + ‖θ‖ := add_le_add (norm_apply_le θ _) (norm_apply_le θ _)
          _ = 2 * ‖θ‖ := by ring
      have hterm :
          ‖-Complex.I * ((μ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) +
              (γ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n)‖ ^ 2 ≤
            2 * (4 * μ ^ 2 + γ ^ 2) * ‖θ‖ ^ 4 * ‖θ n‖ ^ 2 := by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        have hab :
            ‖(μ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) +
                (γ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n‖ ≤
              |μ| * ‖θ‖ ^ 2 * (2 * ‖θ n‖) + |γ| * ‖θ‖ ^ 2 * ‖θ n‖ := by
          calc
            ‖(μ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) +
                (γ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n‖
              ≤ ‖(μ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1))‖ +
                  ‖(γ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n‖ := norm_add_le _ _
            _ = |μ| * ‖θ n‖ ^ 2 * ‖θ (n + 1) + θ (n - 1)‖ + |γ| * ‖θ n‖ ^ 2 * ‖θ n‖ := by
                rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (sq_nonneg ‖θ n‖)]
            _ ≤ |μ| * ‖θ‖ ^ 2 * (2 * ‖θ n‖) + |γ| * ‖θ‖ ^ 2 * ‖θ n‖ := by
                have hA : |μ| * ‖θ n‖ ^ 2 * ‖θ (n + 1) + θ (n - 1)‖ ≤
                    |μ| * ‖θ‖ ^ 2 * (2 * ‖θ n‖) := by
                  have hθn : ‖θ n‖ ≤ ‖θ‖ := norm_apply_le θ n
                  calc
                    |μ| * ‖θ n‖ ^ 2 * ‖θ (n + 1) + θ (n - 1)‖
                      ≤ |μ| * ‖θ n‖ ^ 2 * (2 * ‖θ‖) := by gcongr
                    _ = |μ| * (‖θ n‖ * ‖θ‖) * (2 * ‖θ n‖) := by ring
                    _ ≤ |μ| * (‖θ‖ * ‖θ‖) * (2 * ‖θ n‖) := by gcongr
                    _ = |μ| * ‖θ‖ ^ 2 * (2 * ‖θ n‖) := by ring
                have hB : |γ| * ‖θ n‖ ^ 2 * ‖θ n‖ ≤ |γ| * ‖θ‖ ^ 2 * ‖θ n‖ := by
                  have hθn : ‖θ n‖ ≤ ‖θ‖ := norm_apply_le θ n
                  have hsq : ‖θ n‖ ^ 2 ≤ ‖θ‖ ^ 2 := by nlinarith [norm_nonneg (θ n)]
                  gcongr
                linarith
        have hnonneg :
            0 ≤ ‖(μ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) +
              (γ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n‖ := norm_nonneg _
        have hsq_ab :
            (|μ| * ‖θ‖ ^ 2 * (2 * ‖θ n‖) + |γ| * ‖θ‖ ^ 2 * ‖θ n‖) ^ 2 ≤
              2 * ((|μ| * ‖θ‖ ^ 2 * (2 * ‖θ n‖)) ^ 2 + (|γ| * ‖θ‖ ^ 2 * ‖θ n‖) ^ 2) := by
          nlinarith [sq_nonneg (|μ| * ‖θ‖ ^ 2 * (2 * ‖θ n‖) - |γ| * ‖θ‖ ^ 2 * ‖θ n‖)]
        have hid_rhs :
            2 * ((|μ| * ‖θ‖ ^ 2 * (2 * ‖θ n‖)) ^ 2 + (|γ| * ‖θ‖ ^ 2 * ‖θ n‖) ^ 2) =
              2 * (4 * μ ^ 2 + γ ^ 2) * ‖θ‖ ^ 4 * ‖θ n‖ ^ 2 := by
          have hmu2 : |μ| ^ 2 = μ ^ 2 := sq_abs μ
          have hga2 : |γ| ^ 2 = γ ^ 2 := sq_abs γ
          calc
            2 * ((|μ| * ‖θ‖ ^ 2 * (2 * ‖θ n‖)) ^ 2 + (|γ| * ‖θ‖ ^ 2 * ‖θ n‖) ^ 2)
              = 2 * (4 * |μ| ^ 2 + |γ| ^ 2) * ‖θ‖ ^ 4 * ‖θ n‖ ^ 2 := by ring
            _ = 2 * (4 * μ ^ 2 + γ ^ 2) * ‖θ‖ ^ 4 * ‖θ n‖ ^ 2 := by rw [hmu2, hga2]
        nlinarith
      exact hterm)

@[simp]
theorem combinedNonlin_apply (μ γ : ℝ) (θ : LatticeL2) (n : ℤ) :
    combinedNonlin μ γ θ n =
      -Complex.I * ((μ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) +
        (γ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n) :=
  rfl

/-- Combined damped and forced vector field `F(θ)` on `LatticeL2` (`main.tex` equation (7)). -/
@[expose] noncomputable def combinedField (μ γ δ : ℝ) (g : LatticeL2) (θ : LatticeL2) :
    LatticeL2 :=
  -Complex.I • neighborSum θ + combinedNonlin μ γ θ - (δ : ℂ) • θ - Complex.I • g

@[simp]
theorem combinedField_apply (μ γ δ : ℝ) (g θ : LatticeL2) (n : ℤ) :
    combinedField μ γ δ g θ n =
      -Complex.I * (θ (n + 1) + θ (n - 1)) +
        (-Complex.I * ((μ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) +
          (γ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n)) -
        (δ : ℂ) * θ n - Complex.I * g n := by
  simp only [combinedField, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, neighborSum_apply, combinedNonlin_apply]

/-- Damped and forced Ablowitz–Ladik (dfAL) vector field (`γ = 0`). -/
@[expose] noncomputable def alField (μ δ : ℝ) (g : LatticeL2) (θ : LatticeL2) : LatticeL2 :=
  combinedField μ 0 δ g θ

@[simp]
theorem alField_apply (μ δ : ℝ) (g θ : LatticeL2) (n : ℤ) :
    alField μ δ g θ n =
      -Complex.I * (θ (n + 1) + θ (n - 1)) +
        (-Complex.I * ((μ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)))) -
        (δ : ℂ) * θ n - Complex.I * g n := by
  simp only [alField, combinedField_apply, Complex.ofReal_zero, zero_mul, add_zero]

/-- Damped and forced discrete nonlinear Schrödinger (dfDNLS) vector field (`μ = 0`). -/
@[expose] noncomputable def dnlsField (γ δ : ℝ) (g : LatticeL2) (θ : LatticeL2) : LatticeL2 :=
  combinedField 0 γ δ g θ

@[simp]
theorem dnlsField_apply (γ δ : ℝ) (g θ : LatticeL2) (n : ℤ) :
    dnlsField γ δ g θ n =
      -Complex.I * (θ (n + 1) + θ (n - 1)) +
        (-Complex.I * ((γ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n)) -
        (δ : ℂ) * θ n - Complex.I * g n := by
  simp only [dnlsField, combinedField_apply, Complex.ofReal_zero, zero_mul, zero_add]

private lemma norm_sq_sub_norm_sq_le (z w : ℂ) :
    |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ (‖z‖ + ‖w‖) * ‖z - w‖ := by
  have h1 : ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ + ‖w‖) * (‖z‖ - ‖w‖) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w)
    (add_nonneg (norm_nonneg z) (norm_nonneg w))

private lemma norm_combinedNonlin_sub_le {μ γ R : ℝ} (hR : 0 ≤ R)
    {θ φ : LatticeL2} (hθ : ‖θ‖ ≤ R) (hφ : ‖φ‖ ≤ R) :
    ‖combinedNonlin μ γ θ - combinedNonlin μ γ φ‖ ≤
      (11 * |μ| + 8 * |γ|) * R ^ 2 * ‖θ - φ‖ := by
  have hcoord : ∀ n : ℤ,
      ‖combinedNonlin μ γ θ n - combinedNonlin μ γ φ n‖ ^ 2 ≤
        2 * (18 * μ ^ 2 + 9 * γ ^ 2) * R ^ 4 *
          (‖θ (n + 1) - φ (n + 1)‖ ^ 2 + ‖θ (n - 1) - φ (n - 1)‖ ^ 2 + ‖θ n - φ n‖ ^ 2) := by
    intro n
    have hθn : ‖θ n‖ ≤ R := (norm_apply_le θ n).trans hθ
    have hφn : ‖φ n‖ ≤ R := (norm_apply_le φ n).trans hφ
    have hφp : ‖φ (n + 1)‖ ≤ R := (norm_apply_le φ (n + 1)).trans hφ
    have hφm : ‖φ (n - 1)‖ ≤ R := (norm_apply_le φ (n - 1)).trans hφ
    let d_p := ‖θ (n + 1) - φ (n + 1)‖
    let d_m := ‖θ (n - 1) - φ (n - 1)‖
    let d_0 := ‖θ n - φ n‖
    have hdiff_mu :
        ‖((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) -
            ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n + 1) + φ (n - 1))‖ ≤
          R ^ 2 * (d_p + d_m + 4 * d_0) := by
      have hid :
          ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) -
              ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n + 1) + φ (n - 1)) =
            ((‖θ n‖ ^ 2 : ℝ) : ℂ) * ((θ (n + 1) - φ (n + 1)) + (θ (n - 1) - φ (n - 1))) +
              (((‖θ n‖ ^ 2 - ‖φ n‖ ^ 2 : ℝ) : ℂ)) * (φ (n + 1) + φ (n - 1)) := by
        push_cast
        ring
      rw [hid]
      calc
        ‖((‖θ n‖ ^ 2 : ℝ) : ℂ) * ((θ (n + 1) - φ (n + 1)) + (θ (n - 1) - φ (n - 1))) +
            (((‖θ n‖ ^ 2 - ‖φ n‖ ^ 2 : ℝ) : ℂ)) * (φ (n + 1) + φ (n - 1))‖
          ≤ ‖((‖θ n‖ ^ 2 : ℝ) : ℂ) * ((θ (n + 1) - φ (n + 1)) + (θ (n - 1) - φ (n - 1)))‖ +
              ‖(((‖θ n‖ ^ 2 - ‖φ n‖ ^ 2 : ℝ) : ℂ)) * (φ (n + 1) + φ (n - 1))‖ :=
            norm_add_le _ _
        _ = ‖θ n‖ ^ 2 * ‖(θ (n + 1) - φ (n + 1)) + (θ (n - 1) - φ (n - 1))‖ +
              |‖θ n‖ ^ 2 - ‖φ n‖ ^ 2| * ‖φ (n + 1) + φ (n - 1)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        _ ≤ R ^ 2 * (d_p + d_m) + (2 * R * d_0) * (2 * R) := by
            have h1 : ‖(θ (n + 1) - φ (n + 1)) + (θ (n - 1) - φ (n - 1))‖ ≤ d_p + d_m :=
              norm_add_le _ _
            have h2 : |‖θ n‖ ^ 2 - ‖φ n‖ ^ 2| ≤ 2 * R * d_0 := by
              calc
                |‖θ n‖ ^ 2 - ‖φ n‖ ^ 2| ≤ (‖θ n‖ + ‖φ n‖) * d_0 :=
                  norm_sq_sub_norm_sq_le _ _
                _ ≤ (R + R) * d_0 := by gcongr
                _ = 2 * R * d_0 := by ring
            have h3 : ‖φ (n + 1) + φ (n - 1)‖ ≤ 2 * R := by
              calc
                ‖φ (n + 1) + φ (n - 1)‖ ≤ ‖φ (n + 1)‖ + ‖φ (n - 1)‖ := norm_add_le _ _
                _ ≤ R + R := add_le_add hφp hφm
                _ = 2 * R := by ring
            have hsq : ‖θ n‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (θ n)]
            have htermA : ‖θ n‖ ^ 2 * ‖(θ (n + 1) - φ (n + 1)) + (θ (n - 1) - φ (n - 1))‖ ≤
                R ^ 2 * (d_p + d_m) := by
              calc
                ‖θ n‖ ^ 2 * ‖(θ (n + 1) - φ (n + 1)) + (θ (n - 1) - φ (n - 1))‖
                  ≤ R ^ 2 * ‖(θ (n + 1) - φ (n + 1)) + (θ (n - 1) - φ (n - 1))‖ :=
                    mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
                _ ≤ R ^ 2 * (d_p + d_m) :=
                    mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
            have htermB : |‖θ n‖ ^ 2 - ‖φ n‖ ^ 2| * ‖φ (n + 1) + φ (n - 1)‖ ≤
                (2 * R * d_0) * (2 * R) := by
              calc
                |‖θ n‖ ^ 2 - ‖φ n‖ ^ 2| * ‖φ (n + 1) + φ (n - 1)‖
                  ≤ (2 * R * d_0) * ‖φ (n + 1) + φ (n - 1)‖ :=
                    mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
                _ ≤ (2 * R * d_0) * (2 * R) :=
                    mul_le_mul_of_nonneg_left h3 (by positivity)
            linarith
        _ = R ^ 2 * (d_p + d_m + 4 * d_0) := by ring
    have hdiff_gamma :
        ‖((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n - ((‖φ n‖ ^ 2 : ℝ) : ℂ) * φ n‖ ≤
          3 * R ^ 2 * d_0 := by
      have hid :
          ((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n - ((‖φ n‖ ^ 2 : ℝ) : ℂ) * φ n =
            ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ n - φ n) +
              (((‖θ n‖ ^ 2 - ‖φ n‖ ^ 2 : ℝ) : ℂ)) * φ n := by
        push_cast
        ring
      rw [hid]
      calc
        ‖((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ n - φ n) +
            (((‖θ n‖ ^ 2 - ‖φ n‖ ^ 2 : ℝ) : ℂ)) * φ n‖
          ≤ ‖((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ n - φ n)‖ +
              ‖(((‖θ n‖ ^ 2 - ‖φ n‖ ^ 2 : ℝ) : ℂ)) * φ n‖ := norm_add_le _ _
        _ = ‖θ n‖ ^ 2 * d_0 + |‖θ n‖ ^ 2 - ‖φ n‖ ^ 2| * ‖φ n‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        _ ≤ R ^ 2 * d_0 + (2 * R * d_0) * R := by
            have h2 : |‖θ n‖ ^ 2 - ‖φ n‖ ^ 2| ≤ 2 * R * d_0 := by
              calc
                |‖θ n‖ ^ 2 - ‖φ n‖ ^ 2| ≤ (‖θ n‖ + ‖φ n‖) * d_0 :=
                  norm_sq_sub_norm_sq_le _ _
                _ ≤ (R + R) * d_0 := by gcongr
                _ = 2 * R * d_0 := by ring
            have hsq : ‖θ n‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (θ n)]
            have hd0_nonneg : 0 ≤ d_0 := norm_nonneg _
            have htermA : ‖θ n‖ ^ 2 * d_0 ≤ R ^ 2 * d_0 :=
              mul_le_mul_of_nonneg_right hsq hd0_nonneg
            have htermB : |‖θ n‖ ^ 2 - ‖φ n‖ ^ 2| * ‖φ n‖ ≤ (2 * R * d_0) * R := by
              calc
                |‖θ n‖ ^ 2 - ‖φ n‖ ^ 2| * ‖φ n‖ ≤ (2 * R * d_0) * ‖φ n‖ :=
                  mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
                _ ≤ (2 * R * d_0) * R :=
                  mul_le_mul_of_nonneg_left hφn (by positivity)
            linarith
        _ = 3 * R ^ 2 * d_0 := by ring
    have htotal :
        ‖combinedNonlin μ γ θ n - combinedNonlin μ γ φ n‖ ≤
          |μ| * R ^ 2 * (d_p + d_m + 4 * d_0) + 3 * |γ| * R ^ 2 * d_0 := by
      have hid :
          combinedNonlin μ γ θ n - combinedNonlin μ γ φ n =
            -Complex.I * ((μ : ℂ) * (((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) -
                ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n + 1) + φ (n - 1))) +
              (γ : ℂ) * (((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n - ((‖φ n‖ ^ 2 : ℝ) : ℂ) * φ n)) := by
        simp only [combinedNonlin_apply]
        ring
      rw [hid, norm_mul, norm_neg, Complex.norm_I, one_mul]
      calc
        ‖(μ : ℂ) * (((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) -
              ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n + 1) + φ (n - 1))) +
            (γ : ℂ) * (((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n - ((‖φ n‖ ^ 2 : ℝ) : ℂ) * φ n)‖
          ≤ ‖(μ : ℂ) * (((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) -
              ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n + 1) + φ (n - 1)))‖ +
              ‖(γ : ℂ) * (((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n - ((‖φ n‖ ^ 2 : ℝ) : ℂ) * φ n)‖ :=
            norm_add_le _ _
        _ = |μ| * ‖((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) -
              ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n + 1) + φ (n - 1))‖ +
              |γ| * ‖((‖θ n‖ ^ 2 : ℝ) : ℂ) * θ n - ((‖φ n‖ ^ 2 : ℝ) : ℂ) * φ n‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |μ| * (R ^ 2 * (d_p + d_m + 4 * d_0)) + |γ| * (3 * R ^ 2 * d_0) := by
            gcongr
        _ = |μ| * R ^ 2 * (d_p + d_m + 4 * d_0) + 3 * |γ| * R ^ 2 * d_0 := by ring
    have hsq1 : (d_p + d_m + 4 * d_0) ^ 2 ≤ 18 * (d_p ^ 2 + d_m ^ 2 + d_0 ^ 2) := by
      nlinarith [sq_nonneg (d_p - d_m), sq_nonneg (4 * d_p - d_0), sq_nonneg (4 * d_m - d_0)]
    have hsq2 : d_0 ^ 2 ≤ d_p ^ 2 + d_m ^ 2 + d_0 ^ 2 := by
      nlinarith [sq_nonneg d_p, sq_nonneg d_m]
    have hnonneg_lhs : 0 ≤ ‖combinedNonlin μ γ θ n - combinedNonlin μ γ φ n‖ := norm_nonneg _
    have hnonneg_rhs : 0 ≤ |μ| * R ^ 2 * (d_p + d_m + 4 * d_0) + 3 * |γ| * R ^ 2 * d_0 := by
      positivity
    calc
      ‖combinedNonlin μ γ θ n - combinedNonlin μ γ φ n‖ ^ 2
        ≤ (|μ| * R ^ 2 * (d_p + d_m + 4 * d_0) + 3 * |γ| * R ^ 2 * d_0) ^ 2 := by
          nlinarith
      _ ≤ 2 * ((|μ| * R ^ 2 * (d_p + d_m + 4 * d_0)) ^ 2 + (3 * |γ| * R ^ 2 * d_0) ^ 2) := by
          nlinarith [sq_nonneg (|μ| * R ^ 2 * (d_p + d_m + 4 * d_0) - 3 * |γ| * R ^ 2 * d_0)]
      _ = 2 * (|μ| ^ 2 * R ^ 4 * (d_p + d_m + 4 * d_0) ^ 2 + 9 * |γ| ^ 2 * R ^ 4 * d_0 ^ 2) := by
          ring
      _ = 2 * (μ ^ 2 * R ^ 4 * (d_p + d_m + 4 * d_0) ^ 2 + 9 * γ ^ 2 * R ^ 4 * d_0 ^ 2) := by
          rw [sq_abs, sq_abs]
      _ ≤ 2 * (μ ^ 2 * R ^ 4 * (18 * (d_p ^ 2 + d_m ^ 2 + d_0 ^ 2)) +
            9 * γ ^ 2 * R ^ 4 * (d_p ^ 2 + d_m ^ 2 + d_0 ^ 2)) := by
          gcongr
      _ = 2 * (18 * μ ^ 2 + 9 * γ ^ 2) * R ^ 4 * (d_p ^ 2 + d_m ^ 2 + d_0 ^ 2) := by ring
  let d := θ - φ
  have hsum_d : Summable (fun n : ℤ ↦ ‖d n‖ ^ 2) := summable_norm_sq d
  have hsum_dp : Summable (fun n : ℤ ↦ ‖d (n + 1)‖ ^ 2) :=
    ((Equiv.addRight (1 : ℤ)).summable_iff (f := fun n : ℤ ↦ ‖d n‖ ^ 2)).mpr hsum_d
  have hsum_dm : Summable (fun n : ℤ ↦ ‖d (n - 1)‖ ^ 2) :=
    ((Equiv.subRight (1 : ℤ)).summable_iff (f := fun n : ℤ ↦ ‖d n‖ ^ 2)).mpr hsum_d
  have hsum_tot :
      Summable (fun n : ℤ ↦
        2 * (18 * μ ^ 2 + 9 * γ ^ 2) * R ^ 4 *
          (‖d (n + 1)‖ ^ 2 + ‖d (n - 1)‖ ^ 2 + ‖d n‖ ^ 2)) :=
    ((hsum_dp.add hsum_dm).add hsum_d).mul_left _
  have htsum_le :
      ‖combinedNonlin μ γ θ - combinedNonlin μ γ φ‖ ^ 2 ≤
        6 * (18 * μ ^ 2 + 9 * γ ^ 2) * R ^ 4 * ‖d‖ ^ 2 := by
    rw [norm_sq_eq_tsum]
    have hle := (summable_norm_sq (combinedNonlin μ γ θ - combinedNonlin μ γ φ)).tsum_le_tsum
      (fun n ↦ hcoord n) hsum_tot
    have htsum_eq :
        (∑' n : ℤ, 2 * (18 * μ ^ 2 + 9 * γ ^ 2) * R ^ 4 *
            (‖d (n + 1)‖ ^ 2 + ‖d (n - 1)‖ ^ 2 + ‖d n‖ ^ 2)) =
          6 * (18 * μ ^ 2 + 9 * γ ^ 2) * R ^ 4 * ‖d‖ ^ 2 := by
      have hp_eq : (∑' n : ℤ, ‖d (n + 1)‖ ^ 2) = ∑' n : ℤ, ‖d n‖ ^ 2 :=
        (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ ‖d n‖ ^ 2)
      have hm_eq : (∑' n : ℤ, ‖d (n - 1)‖ ^ 2) = ∑' n : ℤ, ‖d n‖ ^ 2 :=
        (Equiv.subRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ ‖d n‖ ^ 2)
      rw [tsum_mul_left, Summable.tsum_add (hsum_dp.add hsum_dm) hsum_d,
        Summable.tsum_add hsum_dp hsum_dm, hp_eq, hm_eq, ← norm_sq_eq_tsum]
      ring
    exact hle.trans_eq htsum_eq
  have htight : 6 * (18 * μ ^ 2 + 9 * γ ^ 2) ≤ (11 * |μ| + 8 * |γ|) ^ 2 := by
    rw [show (11 * |μ| + 8 * |γ|) ^ 2 = 121 * |μ| ^ 2 + 176 * |μ| * |γ| + 64 * |γ| ^ 2 by ring,
      sq_abs, sq_abs]
    nlinarith [abs_nonneg μ, abs_nonneg γ]
  have hsq_final :
      ‖combinedNonlin μ γ θ - combinedNonlin μ γ φ‖ ^ 2 ≤
        ((11 * |μ| + 8 * |γ|) * R ^ 2 * ‖d‖) ^ 2 := by
    have hnonneg : 0 ≤ R ^ 4 * ‖d‖ ^ 2 := by positivity
    calc
      ‖combinedNonlin μ γ θ - combinedNonlin μ γ φ‖ ^ 2
        ≤ 6 * (18 * μ ^ 2 + 9 * γ ^ 2) * R ^ 4 * ‖d‖ ^ 2 := htsum_le
      _ = (6 * (18 * μ ^ 2 + 9 * γ ^ 2)) * (R ^ 4 * ‖d‖ ^ 2) := by ring
      _ ≤ (11 * |μ| + 8 * |γ|) ^ 2 * (R ^ 4 * ‖d‖ ^ 2) :=
          mul_le_mul_of_nonneg_right htight hnonneg
      _ = ((11 * |μ| + 8 * |γ|) * R ^ 2 * ‖d‖) ^ 2 := by ring
  nlinarith [norm_nonneg (combinedNonlin μ γ θ - combinedNonlin μ γ φ),
    show 0 ≤ (11 * |μ| + 8 * |γ|) * R ^ 2 * ‖d‖ by positivity]

/-- **Lemma 2.1 (`\label{Lemma:Lipschitz}`)**: The combined vector field `combinedField μ γ δ g`
is Lipschitz continuous on every closed ball `Metric.closedBall 0 R` of `LatticeL2`. -/
theorem lipschitzOnWith_combinedField_closedBall (μ γ δ : ℝ) (g : LatticeL2) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, LipschitzOnWith L (combinedField μ γ δ g) (Metric.closedBall 0 R) := by
  let L0 : ℝ := 2 + |δ| + (11 * |μ| + 8 * |γ|) * R ^ 2
  have hL0 : 0 ≤ L0 := by positivity
  refine ⟨⟨L0, hL0⟩, LipschitzOnWith.of_dist_le_mul fun θ hθ φ hφ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  simp only [Metric.mem_closedBall, dist_zero_right] at hθ hφ
  have hsub :
      combinedField μ γ δ g θ - combinedField μ γ δ g φ =
        -Complex.I • neighborSum (θ - φ) +
          (combinedNonlin μ γ θ - combinedNonlin μ γ φ) -
          (δ : ℂ) • (θ - φ) := by
    ext n
    simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, combinedField_apply,
      combinedNonlin_apply, neighborSum_apply]
    ring
  rw [hsub]
  calc
    ‖-Complex.I • neighborSum (θ - φ) +
        (combinedNonlin μ γ θ - combinedNonlin μ γ φ) -
        (δ : ℂ) • (θ - φ)‖
      ≤ ‖-Complex.I • neighborSum (θ - φ) +
          (combinedNonlin μ γ θ - combinedNonlin μ γ φ)‖ +
          ‖(δ : ℂ) • (θ - φ)‖ := norm_sub_le _ _
    _ ≤ (‖-Complex.I • neighborSum (θ - φ)‖ +
          ‖combinedNonlin μ γ θ - combinedNonlin μ γ φ‖) +
          ‖(δ : ℂ) • (θ - φ)‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ (2 * ‖θ - φ‖ + (11 * |μ| + 8 * |γ|) * R ^ 2 * ‖θ - φ‖) + |δ| * ‖θ - φ‖ := by
        have h1 : ‖-Complex.I • neighborSum (θ - φ)‖ ≤ 2 * ‖θ - φ‖ := by
          rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
          exact norm_neighborSum_le (θ - φ)
        have h2 : ‖combinedNonlin μ γ θ - combinedNonlin μ γ φ‖ ≤
            (11 * |μ| + 8 * |γ|) * R ^ 2 * ‖θ - φ‖ :=
          norm_combinedNonlin_sub_le hR hθ hφ
        have h3 : ‖(δ : ℂ) • (θ - φ)‖ = |δ| * ‖θ - φ‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        linarith
    _ = L0 * ‖θ - φ‖ := by
        dsimp [L0]
        ring

/-- Corollary of Lemma 2.1: `combinedField μ γ δ g` is Lipschitz on every bounded subset of
`LatticeL2`. -/
theorem lipschitzOnWith_combinedField_of_isBounded (μ γ δ : ℝ) (g : LatticeL2) {B : Set LatticeL2}
    (hB : Bornology.IsBounded B) :
    ∃ L : ℝ≥0, LipschitzOnWith L (combinedField μ γ δ g) B := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  have hR_nonneg : 0 ≤ max R 0 := le_max_right R 0
  obtain ⟨L, hL⟩ := lipschitzOnWith_combinedField_closedBall μ γ δ g hR_nonneg
  refine ⟨L, hL.mono (hR.trans ?_)⟩
  exact Metric.closedBall_subset_closedBall (le_max_left R 0)

/-- Logarithmic conserved-type functional `P_μ(ψ) = ∑' n, log (1 + μ ‖ψ n‖²)` (`main.tex` §2). -/
@[expose] noncomputable def alLyapunov (μ : ℝ) (ψ : LatticeL2) : ℝ :=
  ∑' n : ℤ, Real.log (1 + μ * ‖ψ n‖ ^ 2)

/-- Summability of `log (1 + μ ‖ψ n‖²)` for every `ψ : LatticeL2` when `0 ≤ μ`. -/
theorem summable_log_one_add_mul {μ : ℝ} (hμ : 0 ≤ μ) (ψ : LatticeL2) :
    Summable (fun n : ℤ ↦ Real.log (1 + μ * ‖ψ n‖ ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ Real.log_nonneg (by nlinarith [sq_nonneg ‖ψ n‖]))
    (fun n ↦ ?_) ((summable_norm_sq ψ).mul_left μ)
  have hpos : 0 < 1 + μ * ‖ψ n‖ ^ 2 := by nlinarith [sq_nonneg ‖ψ n‖]
  exact (Real.log_le_sub_one_of_pos hpos).trans_eq (by ring)

/-- Quantitative upper bound `alLyapunov μ ψ ≤ μ * ‖ψ‖ ^ 2` for `0 ≤ μ`. -/
theorem alLyapunov_le_mul_norm_sq {μ : ℝ} (hμ : 0 ≤ μ) (ψ : LatticeL2) :
    alLyapunov μ ψ ≤ μ * ‖ψ‖ ^ 2 := by
  rw [alLyapunov, norm_sq_eq_tsum, ← tsum_mul_left]
  refine (summable_log_one_add_mul hμ ψ).tsum_le_tsum (fun n ↦ ?_)
    ((summable_norm_sq ψ).mul_left μ)
  have hpos : 0 < 1 + μ * ‖ψ n‖ ^ 2 := by nlinarith [sq_nonneg ‖ψ n‖]
  exact (Real.log_le_sub_one_of_pos hpos).trans_eq (by ring)

/-- **Lemma 2.2 (`\label{Lemma:Pmu}`)**: If `∑' n, log (1 + ‖ψ n‖²) < ∞` (i.e. the series is
summable), then `∑' n, ‖ψ n‖² < ∞` (i.e. `ψ` is square-summable). -/
theorem summable_norm_sq_of_summable_log_one_add (ψ : ℤ → ℂ)
    (hP : Summable (fun n : ℤ ↦ Real.log (1 + ‖ψ n‖ ^ 2))) :
    Summable (fun n : ℤ ↦ ‖ψ n‖ ^ 2) := by
  have hten := hP.tendsto_cofinite_zero
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hev : ∀ᶠ n : ℤ in Filter.cofinite, ‖ψ n‖ ^ 2 ≤ 2 * Real.log (1 + ‖ψ n‖ ^ 2) := by
    filter_upwards [hten.eventually (gt_mem_nhds hlog2)] with n hn
    have hpos : 0 < 1 + ‖ψ n‖ ^ 2 := by positivity
    have hlt2 : 1 + ‖ψ n‖ ^ 2 < 2 := by
      have hexp := Real.exp_lt_exp.mpr hn
      rwa [Real.exp_log hpos, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    have hx_le : ‖ψ n‖ ^ 2 ≤ 1 := by linarith
    have hlog : ‖ψ n‖ ^ 2 / 2 ≤ Real.log (1 + ‖ψ n‖ ^ 2) := by
      rw [Real.le_log_iff_exp_le hpos]
      have hexp_neg : -(‖ψ n‖ ^ 2 / 2) + 1 ≤ Real.exp (-(‖ψ n‖ ^ 2 / 2)) :=
        Real.add_one_le_exp (-(‖ψ n‖ ^ 2 / 2))
      have hpos_half : 0 < 1 - ‖ψ n‖ ^ 2 / 2 := by linarith
      have hexp_inv : Real.exp (‖ψ n‖ ^ 2 / 2) ≤ (1 - ‖ψ n‖ ^ 2 / 2)⁻¹ := by
        rw [← inv_inv (Real.exp (‖ψ n‖ ^ 2 / 2)), ← Real.exp_neg]
        exact inv_anti₀ hpos_half (by linarith)
      have hrat : (1 - ‖ψ n‖ ^ 2 / 2)⁻¹ ≤ 1 + ‖ψ n‖ ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ hpos_half]
        nlinarith [sq_nonneg ‖ψ n‖]
      exact hexp_inv.trans hrat
    linarith
  exact Summable.of_norm_bounded_eventually (hP.mul_left 2) (by
    filter_upwards [hev] with n hn
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hn)

end

end Papers.arxiv_2103_03533
