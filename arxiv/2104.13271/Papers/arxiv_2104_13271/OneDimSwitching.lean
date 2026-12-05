module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Walker, Katherine Newhall,
   "Numerical computation of effective thermal equilibrium in Stochastically Switching Langevin
   Systems", arXiv:2104.13271 (v1), https://arxiv.org/abs/2104.13271, DOI:
   https://doi.org/10.1103/PhysRevE.105.064113. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13271.WKBHamiltonian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# One-Dimensional Stochastically Switching Langevin Benchmark

Formalizes the one-dimensional two-state switching model of Section III (`sec:1d`) of
`arXiv:2104.13271v1`, consisting of a single particle subject to an excluded-volume repulsion
force and an on-off switching linear attraction force toward the origin, together with its
position-dependent CTMC rate matrix, stationary state distribution, deterministic averaged drift,
exact `2 × 2` WKB matrix-pencil determinant factorization, and the analytical barrier comparison
showing that the quasipotential momentum `p_W` lies strictly below the deterministic drift
momentum `p_det`.

## Main declarations

* `oneDimDriftOff`, `oneDimDriftOn`, `oneDimDrift`: off-state (`v¹(x)`) and on-state (`v²(x)`)
  drifts and their embedding into the `Fin 1 → Fin 2 → (Fin 1 → ℝ) → ℝ` framework.
* `oneDimRateMatrix`, `oneDimRateMatrix1D`, `oneDimRateMatrix_transpose_isMarkovGenerator`:
  two-state switching rate matrix `S(x)` and verification of the Markov generator conditions.
* `affinityExp`, `affinityLogistic2`, `affinityLogistic4`: the three binding affinity profiles
  `a₁(x)`, `a₂(x)`, `a₃(x)` and their strict positivity.
* `oneDimStationaryDist`, `oneDimDeterministicDrift`, `oneDimDeterministicDrift_eq`,
  `oneDimDeterministicDrift_zero`: quasistatic switching distribution, averaged deterministic
  drift, and fixed-point property at `x = 0`.
* `det_oneDimPencilMatrix_eq`, `oneDim_quasipotentialMomentum_lt_deterministicMomentum`:
  exact `2 × 2` determinant factorization of `M(x, p)` and proof that `0 < p_W < p_det` in the
  strong-attraction barrier regime.
* `benchmarkRateMatrix1D_isMarkovGenerator`,
  `benchmark_quasipotentialMomentum_lt_deterministicMomentum_half`: instantiation on the paper's
  benchmark parameters `k = 5`, `a_ev = 3`, `c_ev = 1/2`, `c = 1/2` with `affinityLogistic2`.

## Source correspondence

`main.tex` (`arXiv:2104.13271v1`), Section III:
* Unnumbered display (`v¹(x)`, `v²(x)`): `oneDimDriftOff`, `oneDimDriftOn`, `oneDimDrift`.
* Eq. (`\ref{eqn:1d_S}`): `oneDimRateMatrix`, `oneDimRateMatrix1D`,
  `oneDimRateMatrix_transpose_isMarkovGenerator`.
* Eqs. (17)–(`\ref{eq:affinity}`): `affinityExp`, `affinityLogistic2`, `affinityLogistic4`.
* Section II.B Eq. (`\ref{eq:deterministic}`) & Section III: `oneDimStationaryDist`,
  `oneDimDeterministicDrift`, `oneDimDeterministicDrift_eq`, `oneDimDeterministicDrift_zero`.
* Section III barrier comparison: `det_oneDimPencilMatrix_eq`,
  `oneDim_quasipotentialMomentum_lt_deterministicMomentum`,
  `benchmark_quasipotentialMomentum_lt_deterministicMomentum_half`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2104_13271

/-! ### 1. One-Dimensional Switching Drifts and Rate Matrix -/

/-- Off-state drift `v¹(x) = a_ev * x * exp(-x² / c_ev)` (excluded-volume repulsion only). -/
noncomputable def oneDimDriftOff (a_ev c_ev x : ℝ) : ℝ :=
  a_ev * x * Real.exp (-(x ^ 2) / c_ev)

/-- Definitional expansion of `oneDimDriftOff`. -/
theorem oneDimDriftOff_def (a_ev c_ev x : ℝ) :
    oneDimDriftOff a_ev c_ev x = a_ev * x * Real.exp (-(x ^ 2) / c_ev) :=
  rfl

/-- The off-state drift vanishes at the origin `x = 0`. -/
@[simp]
theorem oneDimDriftOff_zero (a_ev c_ev : ℝ) : oneDimDriftOff a_ev c_ev 0 = 0 := by
  simp [oneDimDriftOff]

/-- On-state drift `v²(x) = v¹(x) - k * x` (excluded-volume repulsion plus linear attraction). -/
noncomputable def oneDimDriftOn (a_ev c_ev k x : ℝ) : ℝ :=
  oneDimDriftOff a_ev c_ev x - k * x

/-- Definitional expansion of `oneDimDriftOn`. -/
theorem oneDimDriftOn_def (a_ev c_ev k x : ℝ) :
    oneDimDriftOn a_ev c_ev k x = oneDimDriftOff a_ev c_ev x - k * x :=
  rfl

/-- The on-state drift vanishes at the origin `x = 0`. -/
@[simp]
theorem oneDimDriftOn_zero (a_ev c_ev k : ℝ) : oneDimDriftOn a_ev c_ev k 0 = 0 := by
  simp [oneDimDriftOn]

/-- Embedding of the one-dimensional two-state drifts `v¹(x)` (state `0`) and `v²(x)` (state `1`)
into the general multi-dimensional drift signature `Fin 1 → Fin 2 → (Fin 1 → ℝ) → ℝ`. -/
noncomputable def oneDimDrift (a_ev c_ev k : ℝ) : Fin 1 → Fin 2 → (Fin 1 → ℝ) → ℝ :=
  fun _ s x ↦ ![oneDimDriftOff a_ev c_ev (x 0), oneDimDriftOn a_ev c_ev k (x 0)] s

/-- Definitional expansion of `oneDimDrift`. -/
theorem oneDimDrift_def (a_ev c_ev k : ℝ) :
    oneDimDrift a_ev c_ev k =
      fun _ s x ↦ ![oneDimDriftOff a_ev c_ev (x 0), oneDimDriftOn a_ev c_ev k (x 0)] s :=
  rfl

/-- Evaluation of `oneDimDrift` in switching state `0` (attractive force off). -/
@[simp]
theorem oneDimDrift_apply_zero (a_ev c_ev k : ℝ) (i : Fin 1) (x : Fin 1 → ℝ) :
    oneDimDrift a_ev c_ev k i 0 x = oneDimDriftOff a_ev c_ev (x 0) :=
  rfl

/-- Evaluation of `oneDimDrift` in switching state `1` (attractive force on). -/
@[simp]
theorem oneDimDrift_apply_one (a_ev c_ev k : ℝ) (i : Fin 1) (x : Fin 1 → ℝ) :
    oneDimDrift a_ev c_ev k i 1 x = oneDimDriftOn a_ev c_ev k (x 0) :=
  rfl

/-- Two-state CTMC rate matrix `S(x) = [[-a(x), c], [a(x), -c]]` (Section III, Eq. (16)), where
`S_{jk}` is the transition rate into state `j` from state `k`. -/
def oneDimRateMatrix (a : ℝ → ℝ) (c x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-a x, c; a x, -c]

/-- Definitional expansion of `oneDimRateMatrix`. -/
theorem oneDimRateMatrix_def (a : ℝ → ℝ) (c x : ℝ) :
    oneDimRateMatrix a c x = !![-a x, c; a x, -c] :=
  rfl

/-- One-dimensional vector-argument wrapper `S(x 0)` for `oneDimRateMatrix`. -/
def oneDimRateMatrix1D (a : ℝ → ℝ) (c : ℝ) (x : Fin 1 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  oneDimRateMatrix a c (x 0)

/-- Definitional expansion of `oneDimRateMatrix1D`. -/
theorem oneDimRateMatrix1D_def (a : ℝ → ℝ) (c : ℝ) (x : Fin 1 → ℝ) :
    oneDimRateMatrix1D a c x = oneDimRateMatrix a c (x 0) :=
  rfl

/-- Evaluation of `oneDimRateMatrix1D`. -/
@[simp]
theorem oneDimRateMatrix1D_apply (a : ℝ → ℝ) (c : ℝ) (x : Fin 1 → ℝ) :
    oneDimRateMatrix1D a c x = !![-a (x 0), c; a (x 0), -c] :=
  rfl

/-- For nonnegative rates `0 ≤ a x` and `0 ≤ c`, the transpose of `oneDimRateMatrix a c x` is a
conservative Markov generator (`Matrix.IsMarkovGenerator`). -/
theorem oneDimRateMatrix_transpose_isMarkovGenerator (a : ℝ → ℝ) (c x : ℝ)
    (ha : 0 ≤ a x) (hc : 0 ≤ c) :
    (oneDimRateMatrix a c x).transpose.IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [oneDimRateMatrix] using ha
    · simpa [oneDimRateMatrix] using hc
    · exact absurd rfl hij
  · intro i
    fin_cases i <;> simp [oneDimRateMatrix, Fin.sum_univ_two]

/-- For nonnegative rates `0 ≤ a (x 0)` and `0 ≤ c`, `(oneDimRateMatrix1D a c x).transpose` is a
conservative Markov generator. -/
theorem oneDimRateMatrix1D_transpose_isMarkovGenerator (a : ℝ → ℝ) (c : ℝ) (x : Fin 1 → ℝ)
    (ha : 0 ≤ a (x 0)) (hc : 0 ≤ c) :
    (oneDimRateMatrix1D a c x).transpose.IsMarkovGenerator :=
  oneDimRateMatrix_transpose_isMarkovGenerator a c (x 0) ha hc

/-! ### 2. Binding Affinity Profiles -/

/-- Gaussian binding affinity profile `a₁(x) = 2 * exp(-3 * |x|²)` (Section III, Eq. (17)). -/
noncomputable def affinityExp (x : ℝ) : ℝ :=
  2 * Real.exp (-3 * |x| ^ 2)

/-- Definitional expansion of `affinityExp`. -/
theorem affinityExp_def (x : ℝ) : affinityExp x = 2 * Real.exp (-3 * |x| ^ 2) :=
  rfl

/-- The Gaussian affinity profile `affinityExp` is strictly positive everywhere. -/
theorem affinityExp_pos (x : ℝ) : 0 < affinityExp x := by
  rw [affinityExp_def]
  positivity

/-- First logistic binding affinity profile `a₂(x) = 2 / (1 + exp(20 * (|x| - 3/4)))`
(Section III, Eq. (18)). -/
noncomputable def affinityLogistic2 (x : ℝ) : ℝ :=
  2 / (1 + Real.exp (20 * (|x| - 3 / 4)))

/-- Definitional expansion of `affinityLogistic2`. -/
theorem affinityLogistic2_def (x : ℝ) :
    affinityLogistic2 x = 2 / (1 + Real.exp (20 * (|x| - 3 / 4))) :=
  rfl

/-- The logistic affinity profile `affinityLogistic2` is strictly positive everywhere. -/
theorem affinityLogistic2_pos (x : ℝ) : 0 < affinityLogistic2 x := by
  rw [affinityLogistic2_def]
  positivity

/-- Second logistic binding affinity profile `a₃(x) = 4 / (1 + exp(20 * (|x| - 3/4)))`
(Section III, Eq. (19)). -/
noncomputable def affinityLogistic4 (x : ℝ) : ℝ :=
  4 / (1 + Real.exp (20 * (|x| - 3 / 4)))

/-- Definitional expansion of `affinityLogistic4`. -/
theorem affinityLogistic4_def (x : ℝ) :
    affinityLogistic4 x = 4 / (1 + Real.exp (20 * (|x| - 3 / 4))) :=
  rfl

/-- The logistic affinity profile `affinityLogistic4` is strictly positive everywhere. -/
theorem affinityLogistic4_pos (x : ℝ) : 0 < affinityLogistic4 x := by
  rw [affinityLogistic4_def]
  positivity

/-! ### 3. Stationary State Distribution and Deterministic Averaged Drift -/

/-- Quasistatic stationary distribution `r(x) = (c / (a(x) + c), a(x) / (a(x) + c))` of the
two-state CTMC at fixed position `x`. -/
noncomputable def oneDimStationaryDist (a : ℝ → ℝ) (c x : ℝ) : Fin 2 → ℝ :=
  ![c / (a x + c), a x / (a x + c)]

/-- Definitional expansion of `oneDimStationaryDist`. -/
theorem oneDimStationaryDist_def (a : ℝ → ℝ) (c x : ℝ) :
    oneDimStationaryDist a c x = ![c / (a x + c), a x / (a x + c)] :=
  rfl

/-- Each entry of `oneDimStationaryDist a c x` is nonnegative when `0 ≤ a x` and `0 ≤ c`. -/
theorem oneDimStationaryDist_nonneg (a : ℝ → ℝ) (c x : ℝ) (ha : 0 ≤ a x) (hc : 0 ≤ c)
    (s : Fin 2) : 0 ≤ oneDimStationaryDist a c x s := by
  have hsum : 0 ≤ a x + c := add_nonneg ha hc
  fin_cases s
  · simpa [oneDimStationaryDist] using div_nonneg hc hsum
  · simpa [oneDimStationaryDist] using div_nonneg ha hsum

/-- The entries of `oneDimStationaryDist a c x` sum to `1` whenever `0 < a x + c`. -/
theorem sum_oneDimStationaryDist (a : ℝ → ℝ) (c x : ℝ) (hac : 0 < a x + c) :
    ∑ s : Fin 2, oneDimStationaryDist a c x s = 1 := by
  have hne : a x + c ≠ 0 := hac.ne'
  simp only [oneDimStationaryDist, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hne]
  ring

/-- `oneDimStationaryDist a c x` spans the right nullspace of `oneDimRateMatrix a c x`. -/
theorem oneDimRateMatrix_mulVec_oneDimStationaryDist (a : ℝ → ℝ) (c x : ℝ)
    (hac : 0 < a x + c) :
    oneDimRateMatrix a c x *ᵥ oneDimStationaryDist a c x = 0 := by
  have hne : a x + c ≠ 0 := hac.ne'
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.zero_apply, oneDimRateMatrix,
      oneDimStationaryDist, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    (field_simp [hne]; ring)

/-- Averaged deterministic drift `v_det(x) = ∑ s, v^s(x) r_s(x)` obtained by taking the fast
switching limit at fixed position `x` (Section II.B, Eq. (12)). -/
noncomputable def oneDimDeterministicDrift (a_ev c_ev k : ℝ) (a : ℝ → ℝ) (c x : ℝ) : ℝ :=
  ∑ s : Fin 2, oneDimDrift a_ev c_ev k 0 s (fun _ ↦ x) * oneDimStationaryDist a c x s

/-- Definitional expansion of `oneDimDeterministicDrift`. -/
theorem oneDimDeterministicDrift_def (a_ev c_ev k : ℝ) (a : ℝ → ℝ) (c x : ℝ) :
    oneDimDeterministicDrift a_ev c_ev k a c x =
      ∑ s : Fin 2, oneDimDrift a_ev c_ev k 0 s (fun _ ↦ x) * oneDimStationaryDist a c x s :=
  rfl

/-- Closed-form expression `v_det(x) = v¹(x) - (k * a(x) / (a(x) + c)) * x` for the averaged
deterministic drift whenever `a x + c ≠ 0`. -/
theorem oneDimDeterministicDrift_eq (a_ev c_ev k : ℝ) (a : ℝ → ℝ) (c x : ℝ)
    (hac : a x + c ≠ 0) :
    oneDimDeterministicDrift a_ev c_ev k a c x =
      oneDimDriftOff a_ev c_ev x - (k * a x / (a x + c)) * x := by
  simp only [oneDimDeterministicDrift, oneDimDrift, oneDimDriftOn, oneDimStationaryDist,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hac]
  ring

/-- The origin `x = 0` is always a fixed point of the deterministic averaged dynamics. -/
@[simp]
theorem oneDimDeterministicDrift_zero (a_ev c_ev k : ℝ) (a : ℝ → ℝ) (c : ℝ) :
    oneDimDeterministicDrift a_ev c_ev k a c 0 = 0 := by
  simp [oneDimDeterministicDrift, oneDimDrift]

/-! ### 4. Pencil Determinant and Quasipotential Barrier Inequality -/

/-- Exact `2 × 2` determinant factorization of the one-dimensional WKB matrix pencil `M(x, p)`:
`det M(x, p) = p * (p * (p + v¹(x))(p + v²(x)) - a(x)(p + v²(x)) - c(p + v¹(x)))`. -/
theorem det_oneDimPencilMatrix_eq (a_ev c_ev k : ℝ) (a : ℝ → ℝ) (c x p : ℝ) :
    (pencilMatrix (oneDimDrift a_ev c_ev k) (oneDimRateMatrix1D a c)
      (fun _ ↦ x) (fun _ ↦ p)).det =
      p * (p * (p + oneDimDriftOff a_ev c_ev x) * (p + oneDimDriftOn a_ev c_ev k x) -
        a x * (p + oneDimDriftOn a_ev c_ev k x) -
        c * (p + oneDimDriftOff a_ev c_ev x)) := by
  rw [Matrix.det_fin_two]
  simp only [pencilMatrix_apply, oneDimDrift_apply_zero, oneDimDrift_apply_one,
    oneDimRateMatrix1D_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.sum_univ_one, ↓reduceIte, zero_ne_one, one_ne_zero]
  ring

private lemma trace_le_zero_of_isWeaklyDominantEigenvalue_zero
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hdom : M.IsWeaklyDominantEigenvalue 0)
    (hdet : M.det = 0) :
    M 0 0 + M 1 1 ≤ 0 := by
  let Mc : Matrix (Fin 2) (Fin 2) ℂ := M.map Complex.ofReal
  let tr : ℂ := ((M 0 0 + M 1 1 : ℝ) : ℂ)
  have htr_eq : Mc.trace = tr := by
    simp [Mc, tr, Matrix.trace_fin_two]
  have hdet_eq : Mc.det = 0 := by
    have h0 : ((M.det : ℝ) : ℂ) = 0 := by rw [hdet, Complex.ofReal_zero]
    simpa [Mc, Matrix.det_fin_two] using h0
  have hroot : Mc.charpoly.IsRoot tr := by
    rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, htr_eq, hdet_eq]
    simp
    ring
  have hmem : tr ∈ spectrum ℂ Mc := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
  simpa [Mc, tr] using hdom.2 tr hmem

/-- **Analytical Barrier Comparison** (Section III):
In the strong-attraction barrier regime (`0 < p_det` and `0 < p_det² + v¹(x) p_det - a(x)`),
any positive momentum `p_W > 0` solving the Hamilton-Jacobi equation `H(x, p_W) = 0` satisfies
`0 < p_W < p_det`, showing that the quasipotential slope is strictly smaller than the
time-averaged deterministic force. -/
theorem oneDim_quasipotentialMomentum_lt_deterministicMomentum
    (a_ev c_ev k : ℝ) (a : ℝ → ℝ) (c x p_W : ℝ)
    (ha : 0 < a x) (hc : 0 < c)
    (hp_det_pos : 0 < -oneDimDeterministicDrift a_ev c_ev k a c x)
    (hregime : 0 < (-oneDimDeterministicDrift a_ev c_ev k a c x) ^ 2 +
      oneDimDriftOff a_ev c_ev x * (-oneDimDeterministicDrift a_ev c_ev k a c x) - a x)
    (hpW_pos : 0 < p_W)
    (hH : switchingHamiltonian (oneDimDrift a_ev c_ev k) (oneDimRateMatrix1D a c)
      (fun _ ↦ x) (fun _ ↦ p_W) = 0) :
    0 < p_W ∧ p_W < -oneDimDeterministicDrift a_ev c_ev k a c x := by
  refine ⟨hpW_pos, ?_⟩
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    pencilMatrix (oneDimDrift a_ev c_ev k) (oneDimRateMatrix1D a c) (fun _ ↦ x) (fun _ ↦ p_W)
  have hS : (oneDimRateMatrix1D a c (fun _ ↦ x)).transpose.IsMarkovGenerator :=
    oneDimRateMatrix1D_transpose_isMarkovGenerator a c (fun _ ↦ x) ha.le hc.le
  obtain ⟨hdom, _⟩ :=
    switchingHamiltonian_isDominantEigenvalue (oneDimDrift a_ev c_ev k)
      (oneDimRateMatrix1D a c) hS (fun _ ↦ p_W)
  rw [hH] at hdom
  obtain ⟨hdet, _⟩ :=
    det_pencilMatrix_eq_zero_of_switchingHamiltonian_eq_zero (oneDimDrift a_ev c_ev k)
      (oneDimRateMatrix1D a c) hS hH
  have htr : M 0 0 + M 1 1 ≤ 0 :=
    trace_le_zero_of_isWeaklyDominantEigenvalue_zero M hdom hdet
  have hM00 : M 0 0 = p_W ^ 2 + oneDimDriftOff a_ev c_ev x * p_W - a x := by
    simp [M, pencilMatrix_apply, oneDimDrift_apply_zero, oneDimRateMatrix1D_apply]
    ring
  have hM11 : M 1 1 = p_W ^ 2 + oneDimDriftOn a_ev c_ev k x * p_W - c := by
    simp [M, pencilMatrix_apply, oneDimDrift_apply_one, oneDimRateMatrix1D_apply]
    ring
  have hM01 : M 0 1 = c := by
    simp [M, pencilMatrix_apply, oneDimRateMatrix1D_apply]
  have hM10 : M 1 0 = a x := by
    simp [M, pencilMatrix_apply, oneDimRateMatrix1D_apply]
  have hprod : M 0 0 * M 1 1 = a x * c := by
    have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
      rw [← Matrix.det_fin_two M]
      exact hdet
    rw [hM01, hM10] at hdet2
    linarith
  have hac : 0 < a x * c := mul_pos ha hc
  have hd1_neg : M 0 0 < 0 := by
    by_contra hge
    push Not at hge
    have hd2_le : M 1 1 ≤ 0 := by linarith
    have hnonpos : M 0 0 * M 1 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hge hd2_le
    linarith
  rw [hM00] at hd1_neg
  set p_det : ℝ := -oneDimDeterministicDrift a_ev c_ev k a c x
  set v₁ : ℝ := oneDimDriftOff a_ev c_ev x
  by_contra hle
  push Not at hle
  have hv1_bound : 0 < p_det + v₁ := by
    have hmul : 0 < p_det * (p_det + v₁) := by nlinarith
    exact pos_of_mul_pos_right hmul hp_det_pos.le
  have hdiff : 0 ≤ (p_W - p_det) * (p_W + p_det + v₁) :=
    mul_nonneg (sub_nonneg.mpr hle) (by linarith)
  nlinarith

/-! ### 5. Concrete Instantiation on the Section III Benchmark -/

/-- For the Section III benchmark parameters `c = 1/2` and logistic affinity `affinityLogistic2`,
the transposed rate matrix `(oneDimRateMatrix1D affinityLogistic2 (1 / 2) x).transpose` is a
conservative Markov generator for every position `x`. -/
theorem benchmarkRateMatrix1D_isMarkovGenerator (x : Fin 1 → ℝ) :
    (oneDimRateMatrix1D affinityLogistic2 (1 / 2) x).transpose.IsMarkovGenerator :=
  oneDimRateMatrix1D_transpose_isMarkovGenerator affinityLogistic2 (1 / 2) x
    (affinityLogistic2_pos (x 0)).le (by norm_num)

/-- At the origin `x = 0`, the benchmark deterministic drift vanishes. -/
theorem benchmarkDeterministicDrift_zero :
    oneDimDeterministicDrift 3 (1 / 2) 5 affinityLogistic2 (1 / 2) 0 = 0 :=
  oneDimDeterministicDrift_zero 3 (1 / 2) 5 affinityLogistic2 (1 / 2)

private lemma benchmark_exp_neg_half_bounds :
    (20 : ℝ) / 33 < Real.exp (-(1 / 2 : ℝ)) ∧ Real.exp (-(1 / 2 : ℝ)) ≤ 48 / 79 := by
  constructor
  · have hexp1 : Real.exp (1 : ℝ) < 1089 / 400 := by
      have h := Real.exp_one_lt_d9; norm_num at h ⊢; linarith
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < (33 / 20 : ℝ) * (33 / 20) := by
      rw [← Real.exp_add]; norm_num; exact hexp1
    have hhalf_lt : Real.exp (1 / 2 : ℝ) < 33 / 20 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hinv := inv_strictAnti₀ (Real.exp_pos (1 / 2 : ℝ)) hhalf_lt
    rw [← Real.exp_neg] at hinv; norm_num at hinv; exact hinv
  · have htaylor := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at htaylor
    norm_num at htaylor
    have hinv := inv_anti₀ (by norm_num) htaylor
    rw [← Real.exp_neg] at hinv; norm_num at hinv; exact hinv

private lemma benchmark_affinityLogistic2_half_bounds :
    (39 : ℝ) / 20 < affinityLogistic2 (1 / 2) ∧ affinityLogistic2 (1 / 2) < 2 := by
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have harg : 20 * (|(1 / 2 : ℝ)| - 3 / 4) = -5 := by rw [habs]; norm_num
  constructor
  · have htaylor := Real.sum_le_exp_of_nonneg (x := (5 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at htaylor
    norm_num at htaylor
    have hinv := inv_anti₀ (by norm_num) htaylor
    rw [← Real.exp_neg] at hinv
    rw [affinityLogistic2_def, harg, lt_div_iff₀ (by positivity)]
    norm_num at hinv ⊢; linarith
  · rw [affinityLogistic2_def, harg, div_lt_iff₀ (by linarith [Real.exp_pos (-5)])]
    linarith [Real.exp_pos (-5)]

/-- At the interior barrier point `x = 1/2` of the Section III benchmark (`k = 5`, `a_ev = 3`,
`c_ev = 1/2`, `c = 1/2`, `affinityLogistic2`), the deterministic momentum `p_det` is strictly
positive and lies in the strong-attraction barrier regime. -/
theorem benchmarkDeterministicMomentum_half_regime :
    0 < -oneDimDeterministicDrift 3 (1 / 2) 5 affinityLogistic2 (1 / 2) (1 / 2) ∧
      0 < (-oneDimDeterministicDrift 3 (1 / 2) 5 affinityLogistic2 (1 / 2) (1 / 2)) ^ 2 +
        oneDimDriftOff 3 (1 / 2) (1 / 2) *
          (-oneDimDeterministicDrift 3 (1 / 2) 5 affinityLogistic2 (1 / 2) (1 / 2)) -
        affinityLogistic2 (1 / 2) := by
  obtain ⟨hexp_lo, hexp_hi⟩ := benchmark_exp_neg_half_bounds
  obtain ⟨ha_lo, ha_hi⟩ := benchmark_affinityLogistic2_half_bounds
  have hv1_eq : oneDimDriftOff 3 (1 / 2) (1 / 2) = (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
    norm_num [oneDimDriftOff_def]
  have hv1_lo : (10 : ℝ) / 11 < oneDimDriftOff 3 (1 / 2) (1 / 2) := by rw [hv1_eq]; linarith
  have hv1_hi : oneDimDriftOff 3 (1 / 2) (1 / 2) ≤ 72 / 79 := by rw [hv1_eq]; linarith
  have hac_pos : 0 < affinityLogistic2 (1 / 2) + 1 / 2 := by linarith
  have hdet_eq :
      -oneDimDeterministicDrift 3 (1 / 2) 5 affinityLogistic2 (1 / 2) (1 / 2) =
        (5 / 2 : ℝ) * (affinityLogistic2 (1 / 2) / (affinityLogistic2 (1 / 2) + 1 / 2)) -
          oneDimDriftOff 3 (1 / 2) (1 / 2) := by
    rw [oneDimDeterministicDrift_eq 3 (1 / 2) 5 affinityLogistic2 (1 / 2) (1 / 2) hac_pos.ne']
    ring
  have hratio_lo :
      (39 : ℝ) / 49 < affinityLogistic2 (1 / 2) / (affinityLogistic2 (1 / 2) + 1 / 2) := by
    rw [div_lt_div_iff₀ (by norm_num) hac_pos]; linarith
  have hpdet_lo : (107 : ℝ) / 100 <
      -oneDimDeterministicDrift 3 (1 / 2) 5 affinityLogistic2 (1 / 2) (1 / 2) := by
    rw [hdet_eq]; linarith
  refine ⟨by linarith, ?_⟩
  set p_det : ℝ := -oneDimDeterministicDrift 3 (1 / 2) 5 affinityLogistic2 (1 / 2) (1 / 2)
  set v₁ : ℝ := oneDimDriftOff 3 (1 / 2) (1 / 2)
  nlinarith

/-- Concrete benchmark instantiation at `x = 1/2` (`k = 5`, `a_ev = 3`, `c_ev = 1/2`, `c = 1/2`,
`affinityLogistic2`): any positive quasipotential momentum `p_W > 0` solving `H(1/2, p_W) = 0`
satisfies `0 < p_W < p_det`. -/
theorem benchmark_quasipotentialMomentum_lt_deterministicMomentum_half (p_W : ℝ)
    (hpW_pos : 0 < p_W)
    (hH : switchingHamiltonian (oneDimDrift 3 (1 / 2) 5)
      (oneDimRateMatrix1D affinityLogistic2 (1 / 2))
      (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ p_W) = 0) :
    0 < p_W ∧ p_W < -oneDimDeterministicDrift 3 (1 / 2) 5 affinityLogistic2 (1 / 2) (1 / 2) :=
  oneDim_quasipotentialMomentum_lt_deterministicMomentum 3 (1 / 2) 5 affinityLogistic2
    (1 / 2) (1 / 2) p_W (affinityLogistic2_pos (1 / 2)) (by norm_num)
    benchmarkDeterministicMomentum_half_regime.1
    benchmarkDeterministicMomentum_half_regime.2 hpW_pos hH

end Papers.arxiv_2104_13271
