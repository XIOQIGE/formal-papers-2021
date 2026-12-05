module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12366.HomogeneousMatrix
public import Papers.arxiv_2110_12366.OrbitalStability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Heterogeneous Discrete Lohe Matrix Model C (Strang Splitting): Aux Variables & Prop 6.8

Formalizes the Strang-splitting auxiliary variables `(D-16-0)`–`(D-16-2)`, diameter evolution
estimates `(D-16-3)`, `(D-16-3-1)`, `(D-16-5)`, and `(D-16-7)` (with `(D-16-4)` bypassed and
`(D-16-6)`/`(D-16-8)` proved inline), and Proposition 6.8 on invariant-ball
persistence for Discrete Lohe Matrix Model C (`(D-16)`) from Section 6.2 of
`arXiv:2110.12366v3`, proved under standard Lean axioms.

## Main declarations

- Strang splitting auxiliary variables `(D-16-0)`–`(D-16-2)`: `strangMid`, `strangMidFlow`,
  `strangPred`, `strangMid_mem_unitaryGroup`, `strangMid_neg_step`, `strangMid_dlmCStep_eq`,
  `strangMidFlow_succ_apply`, `frobNorm_le_ensembleDiam_of_sum_eq_zero`,
  `frobNorm_strangMid_sub_le`, `abs_ensembleDiam_strangMid_sub_le`, `relPosDist_strangMid`.
- Diameter evolution and Proposition 6.8: `frobNorm_strangPred_sub_sq_eq`,
  `frobNorm_strangMid_dlmCStep_sub_le`, `abs_homogTermA_strangMid_sub_couplingTermA_le`,
  `frobNorm_strangPred_sub_sq_le`, `exists_betaStar_dlmCFlow_strangMid_invariant_ball`.

## Source correspondence

Corresponds to Section 6.2 of `main.tex` (`arXiv:2110.12366v3`,
lines 1423–1563):
- Auxiliary variables `\mathcal{V}(n)` and `W_i(n+1)`, `(D-16-0)`–`(D-16-2)` (lines 1433–1474).
- Diameter estimates `(D-16-3)`, `(D-16-3-1)`, `(D-16-5)`, `(D-16-7)` (with `(D-16-4)` bypassed
  via `frobNorm_exp_skew_mul_sub_sq_le` and `(D-16-6)`/`(D-16-8)` proved inline inside
  `frobNorm_strangPred_sub_sq_le` and `exists_betaStar_dlmCFlow_strangMid_invariant_ball`) and
  Proposition 6.8 (`\label{P6.2}`, lines 1476–1563).

## Formalization notes

None in the statements formalized in this module (see `Papers/arxiv_2110_12366/README.md` under
`## Formalization Notes` for Theorem 6.9(ii) and `(D-17-5)`).
-/

public section

namespace Papers.arxiv_2110_12366

open scoped Matrix

/-! ### Section 6.2: Strang Splitting Auxiliary Variables (`(D-16-0)`–`(D-16-2)`) -/

section StrangAuxiliary

variable {N d : ℕ}

private theorem conjTranspose_mem_unitary_c {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : Uᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr
    (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hU.1)

/-- Strang splitting auxiliary variable `V_i := \exp(-\mathrm{i} h H_i / 2) U_i`
(`main.tex:1440`). -/
noncomputable def strangMid (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (h : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) : Matrix (Fin d) (Fin d) ℂ :=
  NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) * U i

theorem strangMid_def (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (h : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    strangMid H h U i =
      NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) * U i := by rfl

/-- `strangMid` preserves membership in `\mathbf{U}(d)` when `H_i` is Hermitian. -/
theorem strangMid_mem_unitaryGroup {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (h : ℝ) {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) :
    strangMid H h U i ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [strangMid_def]
  exact Submonoid.mul_mem _ (exp_neg_I_smul_mem_unitaryGroup (hH i) (h / 2)) (hU i)

/-- Inverting the half-step time argument recovers `U` from `strangMid H h U`. -/
theorem strangMid_neg_step (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (h : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    strangMid H (-h) (strangMid H h U) i = U i := by
  rw [strangMid_def, strangMid_def, ← Matrix.mul_assoc]
  have hcomm : Commute (-(Complex.I * ((-h / 2 : ℝ) : ℂ)) • H i)
      (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) := (Commute.refl (H i)).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm]
  have hzero : -(Complex.I * ((-h / 2 : ℝ) : ℂ)) • H i +
      -(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i = 0 := by
    rw [← add_smul]
    have hc : -(Complex.I * ((-h / 2 : ℝ) : ℂ)) + -(Complex.I * ((h / 2 : ℝ) : ℂ)) = 0 := by
      push_cast; ring
    rw [hc, zero_smul]
  rw [hzero, NormedSpace.exp_zero, Matrix.one_mul]

/-- One-step Strang-midpoint recurrence `(D-16-0)` across `dlmCStep`:
`V_i(n+1) = \exp(-\mathrm{i} H_i h) \exp(\kappa h \Delta_i(\mathcal{U})) V_i(n)`. -/
theorem strangMid_dlmCStep_eq (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    strangMid H h (dlmCStep H κ h U) i =
      NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) *
        NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling U i) * strangMid H h U i := by
  rw [strangMid_def, dlmCStep_def, strangMid_def]
  have hcomm : Commute (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i)
      (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) := Commute.refl _
  have hsum : -(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i +
      -(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i = -(Complex.I * (h : ℂ)) • H i := by
    rw [← add_smul]
    have hc : -(Complex.I * ((h / 2 : ℝ) : ℂ)) + -(Complex.I * ((h / 2 : ℝ) : ℂ)) =
        -(Complex.I * (h : ℂ)) := by push_cast; ring
    rw [hc]
  calc NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) *
          (NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) *
            NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling U i) *
            NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) * U i)
      = (NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) *
            NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i)) *
          NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling U i) *
          (NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) * U i) := by
          simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) *
          NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling U i) *
          (NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) * U i) := by
          rw [← Matrix.exp_add_of_commute _ _ hcomm, hsum]

/-- Trajectory `\mathcal{V}(n) := (V_1(n), \dots, V_N(n))` of the Strang splitting auxiliary
variable (`main.tex:1440`). -/
noncomputable def strangMidFlow (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : Fin N → Matrix (Fin d) (Fin d) ℂ :=
  strangMid H h (dlmCFlow H κ h U₀ n)

theorem strangMidFlow_def (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    strangMidFlow H κ h U₀ n = strangMid H h (dlmCFlow H κ h U₀ n) := by rfl

@[simp]
theorem strangMidFlow_zero (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    strangMidFlow H κ h U₀ 0 = strangMid H h U₀ := by
  rw [strangMidFlow_def, dlmCFlow_zero]

/-- Trajectory-level recurrence `(D-16-0)` for `strangMidFlow`. -/
theorem strangMidFlow_succ_apply (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (i : Fin N) :
    strangMidFlow H κ h U₀ (n + 1) i =
      NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) *
        NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling (dlmCFlow H κ h U₀ n) i) *
        strangMidFlow H κ h U₀ n i := by
  rw [strangMidFlow_def, dlmCFlow_succ, strangMid_dlmCStep_eq, ← strangMidFlow_def]

/-- `strangMidFlow` preserves membership in `\mathbf{U}(d)` at all time steps. -/
theorem strangMidFlow_mem_unitaryGroup {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (κ h : ℝ) {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) (i : Fin N) :
    strangMidFlow H κ h U₀ n i ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  strangMid_mem_unitaryGroup hH h (dlmCFlow_mem_unitaryGroup hH hU₀ n) i

/-- Intermediate state `W_i := \exp(\kappa h \Delta_i(\mathcal{U})) V_i` from
`(D-16-3)` (`main.tex:1474`). -/
noncomputable def strangPred (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) : Matrix (Fin d) (Fin d) ℂ :=
  NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling U i) * strangMid H h U i

theorem strangPred_def (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    strangPred H κ h U i =
      NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling U i) * strangMid H h U i := by rfl

/-- `strangPred` preserves membership in `\mathbf{U}(d)`. -/
theorem strangPred_mem_unitaryGroup {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (κ h : ℝ) {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) :
    strangPred H κ h U i ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [strangPred_def]
  refine Submonoid.mul_mem _ (exp_mem_unitaryGroup_of_skewHermitian ?_)
    (strangMid_mem_unitaryGroup hH h hU i)
  rw [Matrix.conjTranspose_smul, conjTranspose_skewCoupling, Complex.star_def,
    Complex.conj_ofReal, smul_neg]

/-- Factorization `V_i(n+1) = \exp(-\mathrm{i} H_i h) W_i(n+1)` (`main.tex:1472`). -/
theorem strangMid_dlmCStep_eq_exp_mul_strangPred (H : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (κ h : ℝ) (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    strangMid H h (dlmCStep H κ h U) i =
      NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) * strangPred H κ h U i := by
  rw [strangMid_dlmCStep_eq, strangPred_def, Matrix.mul_assoc]

/-- Under zero-sum Hamiltonians `\sum_{k=1}^N H_k = 0`, every `H_i` satisfies
`‖H_i‖_F \le \mathcal{D}(\mathcal{H})` (`main.tex:1436`). -/
theorem frobNorm_le_ensembleDiam_of_sum_eq_zero [NeZero N]
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hsum : ∑ k : Fin N, H k = 0) (i : Fin N) :
    frobNorm (H i) ≤ ensembleDiam H := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hrepr : ((N : ℝ) : ℂ) • H i = ∑ k : Fin N, (H i - H k) := by
    rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul]
  have hbound : (N : ℝ) * frobNorm (H i) ≤ (N : ℝ) * ensembleDiam H := by
    calc (N : ℝ) * frobNorm (H i)
        = ‖((N : ℝ) : ℂ)‖ * frobNorm (H i) := by
          rw [Complex.norm_real, Real.norm_of_nonneg hN.le]
      _ = frobNorm (((N : ℝ) : ℂ) • H i) := (frobNorm_smul _ _).symm
      _ = frobNorm (∑ k : Fin N, (H i - H k)) := by rw [hrepr]
      _ ≤ ∑ k : Fin N, frobNorm (H i - H k) := frobNorm_sum_le _ _
      _ ≤ ∑ _k : Fin N, ensembleDiam H :=
          Finset.sum_le_sum fun k _ ↦ frobNorm_sub_le_ensembleDiam H i k
      _ = (N : ℝ) * ensembleDiam H := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hbound hN

/-- Half-step perturbation bound `(D-16-1-1)`:
`‖V_i - U_i‖_F \le \frac{|h|}{2} \mathcal{D}(\mathcal{H})`. -/
theorem frobNorm_strangMid_sub_le [NeZero N] {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (hsum : ∑ k : Fin N, H k = 0) (h : ℝ)
    {U : Fin N → Matrix (Fin d) (Fin d) ℂ} (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (i : Fin N) :
    frobNorm (strangMid H h U i - U i) ≤ (|h| / 2) * ensembleDiam H := by
  have h0 : (0 : Matrix (Fin d) (Fin d) ℂ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_zero]
  have hdiff : strangMid H h U i - U i =
      (NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) -
        NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • (0 : Matrix (Fin d) (Fin d) ℂ))) *
        U i := by
    rw [strangMid_def, smul_zero, NormedSpace.exp_zero, Matrix.sub_mul, Matrix.one_mul]
  rw [hdiff, frobNorm_mul_unitary (hU i)]
  calc frobNorm (NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) -
          NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • (0 : Matrix (Fin d) (Fin d) ℂ)))
      ≤ |h / 2| * frobNorm (H i - 0) :=
        frobNorm_exp_neg_I_smul_sub_le (hH i) h0 (h / 2)
    _ = (|h| / 2) * frobNorm (H i) := by
        rw [sub_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (|h| / 2) * ensembleDiam H :=
        mul_le_mul_of_nonneg_left (frobNorm_le_ensembleDiam_of_sum_eq_zero hsum i) (by positivity)

/-- Upper diameter bound `\mathcal{D}(\mathcal{V}) \le \mathcal{D}(\mathcal{U}) +
\frac{|h|}{2} \mathcal{D}(\mathcal{H})` (`main.tex:1454`). -/
theorem ensembleDiam_strangMid_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (h : ℝ) {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ensembleDiam (strangMid H h U) ≤ ensembleDiam U + (|h| / 2) * ensembleDiam H := by
  cases N with
  | zero => simp [ensembleDiam_def]
  | succ m =>
    rw [ensembleDiam_le_iff]
    intro i j
    let E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℂ :=
      fun k ↦ NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H k)
    have hE : ∀ k, E k ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      fun k ↦ exp_neg_I_smul_mem_unitaryGroup (hH k) (h / 2)
    have hsplit : strangMid H h U i - strangMid H h U j =
        E i * (U i - U j) + (E i - E j) * U j := by
      simp only [strangMid_def, E, Matrix.mul_sub, Matrix.sub_mul]; abel
    have h1 : frobNorm (E i * (U i - U j)) ≤ ensembleDiam U := by
      rw [frobNorm_unitary_mul (hE i)]
      exact frobNorm_sub_le_ensembleDiam U i j
    have h2 : frobNorm ((E i - E j) * U j) ≤ (|h| / 2) * ensembleDiam H := by
      rw [frobNorm_mul_unitary (hU j)]
      calc frobNorm (E i - E j)
          ≤ |h / 2| * frobNorm (H i - H j) :=
            frobNorm_exp_neg_I_smul_sub_le (hH i) (hH j) (h / 2)
        _ = (|h| / 2) * frobNorm (H i - H j) := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (|h| / 2) * ensembleDiam H :=
            mul_le_mul_of_nonneg_left (frobNorm_sub_le_ensembleDiam H i j) (by positivity)
    rw [hsplit]
    exact (frobNorm_add_le _ _).trans (add_le_add h1 h2)

/-- Lower diameter bound `\mathcal{D}(\mathcal{U}) \le \mathcal{D}(\mathcal{V}) +
\frac{|h|}{2} \mathcal{D}(\mathcal{H})` (`main.tex:1456`). -/
theorem ensembleDiam_le_ensembleDiam_strangMid_add {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (h : ℝ) {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ensembleDiam U ≤ ensembleDiam (strangMid H h U) + (|h| / 2) * ensembleDiam H := by
  have hinv : U = strangMid H (-h) (strangMid H h U) :=
    funext fun i ↦ (strangMid_neg_step H h U i).symm
  conv_lhs => rw [hinv]
  simpa only [abs_neg] using
    ensembleDiam_strangMid_le hH (-h) (strangMid_mem_unitaryGroup hH h hU)

/-- Symmetric diameter comparison `(D-16-1)`:
`|\mathcal{D}(\mathcal{V}) - \mathcal{D}(\mathcal{U})| \le (|h|/2)\mathcal{D}(\mathcal{H})`. -/
theorem abs_ensembleDiam_strangMid_sub_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (h : ℝ) {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    |ensembleDiam (strangMid H h U) - ensembleDiam U| ≤ (|h| / 2) * ensembleDiam H := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (ensembleDiam_strangMid_le hH h hU),
    sub_le_iff_le_add'.mpr (ensembleDiam_le_ensembleDiam_strangMid_add hH h hU)⟩

/-- Pairwise relative-position invariance under the Strang half-step (`main.tex:1462-1465`). -/
theorem frobNorm_relPos_strangMid {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (h : ℝ) (U W : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin N) :
    frobNorm (strangMid H h U i * (strangMid H h U j)ᴴ -
        strangMid H h W i * (strangMid H h W j)ᴴ) =
      frobNorm (U i * (U j)ᴴ - W i * (W j)ᴴ) :=
  frobNorm_relPos_unitary_mul (fun k ↦ exp_neg_I_smul_mem_unitaryGroup (hH k) (h / 2)) U W i j

/-- Ensemble relative-position invariance `(D-16-2)`:
`d(\mathcal{V}, \tilde{\mathcal{V}}) = d(\mathcal{U}, \tilde{\mathcal{U}})`. -/
theorem relPosDist_strangMid {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (h : ℝ) (U W : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    relPosDist (strangMid H h U) (strangMid H h W) = relPosDist U W :=
  relPosDist_unitary_mul (fun k ↦ exp_neg_I_smul_mem_unitaryGroup (hH k) (h / 2)) U W

end StrangAuxiliary

/-! ### Section 6.2: Diameter (`(D-16-3)`, `(D-16-5)`, `(D-16-7)`) & Prop 6.8

`(D-16-4)` is bypassed via `frobNorm_exp_skew_mul_sub_sq_le`; `(D-16-6)` and `(D-16-8)` are proved
inline in `frobNorm_strangPred_sub_sq_le` and `exists_betaStar_dlmCFlow_strangMid_invariant_ball`.
-/

section DiameterAndProp62

variable {N d : ℕ}

/-- Pairwise squared Frobenius expansion `(D-16-3)` for the Strang intermediate state
`strangPred`. -/
theorem frobNorm_strangPred_sub_sq_eq {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (κ h : ℝ)
    {U : Fin N → Matrix (Fin d) (Fin d) ℂ} (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (i j : Fin N) :
    frobNorm (strangPred H κ h U i - strangPred H κ h U j) ^ 2 =
      frobNorm (strangMid H h U i - strangMid H h U j) ^ 2 -
        ∑' m : ℕ, ((κ * h) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          couplingTermA (skewCoupling U) (strangMid H h U) i j (m + 1) := by
  simp_rw [strangPred_def]
  exact frobNorm_exp_skew_mul_sub_sq (conjTranspose_skewCoupling U)
    (strangMid_mem_unitaryGroup hH h hU) (κ * h) i j

/-- Free-flow step perturbation `(D-16-3-1)`:
`‖V_i(n+1) - V_j(n+1)‖_F \le ‖W_i(n+1) - W_j(n+1)‖_F + |h| \mathcal{D}(\mathcal{H})`. -/
theorem frobNorm_strangMid_dlmCStep_sub_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (κ h : ℝ)
    {U : Fin N → Matrix (Fin d) (Fin d) ℂ} (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (i j : Fin N) :
    frobNorm (strangMid H h (dlmCStep H κ h U) i - strangMid H h (dlmCStep H κ h U) j) ≤
      frobNorm (strangPred H κ h U i - strangPred H κ h U j) + |h| * ensembleDiam H := by
  rw [strangMid_dlmCStep_eq_exp_mul_strangPred, strangMid_dlmCStep_eq_exp_mul_strangPred]
  let E : Fin N → Matrix (Fin d) (Fin d) ℂ :=
    fun k ↦ NormedSpace.exp (-(Complex.I * (h : ℂ)) • H k)
  let W : Fin N → Matrix (Fin d) (Fin d) ℂ := strangPred H κ h U
  have hE : ∀ k, E k ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    fun k ↦ exp_neg_I_smul_mem_unitaryGroup (hH k) h
  have hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    strangPred_mem_unitaryGroup hH κ h hU
  have hsplit : E i * W i - E j * W j = E i * (W i - W j) + (E i - E j) * W j := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have h1 : frobNorm (E i * (W i - W j)) = frobNorm (W i - W j) :=
    frobNorm_unitary_mul (hE i) _
  have h2 : frobNorm ((E i - E j) * W j) ≤ |h| * ensembleDiam H := by
    rw [frobNorm_mul_unitary (hW j)]
    exact (frobNorm_exp_neg_I_smul_sub_le (hH i) (hH j) h).trans
      (mul_le_mul_of_nonneg_left (frobNorm_sub_le_ensembleDiam H i j) (abs_nonneg h))
  change frobNorm (E i * W i - E j * W j) ≤ frobNorm (W i - W j) + |h| * ensembleDiam H
  rw [hsplit]
  exact (frobNorm_add_le _ _).trans (by linarith)

/-- First-order coupling discrepancy `(D-16-5)`:
`|\mathcal{A}_1^{\mathcal{V}} - \widehat{\mathcal{A}}_1| \le
  4 |h| \mathcal{D}(\mathcal{H}) \mathcal{D}(\mathcal{V})`. -/
theorem abs_homogTermA_strangMid_sub_couplingTermA_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (hsum : ∑ k : Fin N, H k = 0) (h : ℝ)
    {U : Fin N → Matrix (Fin d) (Fin d) ℂ} (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (i j : Fin N) :
    |homogTermA (strangMid H h U) i j 1 -
        couplingTermA (skewCoupling U) (strangMid H h U) i j 1| ≤
      4 * |h| * ensembleDiam H * ensembleDiam (strangMid H h U) := by
  have : NeZero N := ⟨i.pos.ne'⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  let V : Fin N → Matrix (Fin d) (Fin d) ℂ := strangMid H h U
  have hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ := strangMid_mem_unitaryGroup hH h hU
  have hpair : ∀ a b : Fin N, frobNorm (V a * (V b)ᴴ - U a * (U b)ᴴ) ≤ |h| * ensembleDiam H :=
    fun a b ↦ by
      have hid : V a * (V b)ᴴ - U a * (U b)ᴴ = (V a - U a) * (V b)ᴴ + U a * (V b - U b)ᴴ := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub]; abel
      rw [hid]
      have h1 : frobNorm ((V a - U a) * (V b)ᴴ) ≤ (|h| / 2) * ensembleDiam H := by
        rw [frobNorm_mul_unitary (conjTranspose_mem_unitary_c (hV b))]
        exact frobNorm_strangMid_sub_le hH hsum h hU a
      have h2 : frobNorm (U a * (V b - U b)ᴴ) ≤ (|h| / 2) * ensembleDiam H := by
        rw [frobNorm_unitary_mul (hU a), frobNorm_conjTranspose]
        exact frobNorm_strangMid_sub_le hH hsum h hU b
      linarith [frobNorm_add_le ((V a - U a) * (V b)ᴴ) (U a * (V b - U b)ᴴ)]
  have hΔ : ∀ k : Fin N, frobNorm (skewCoupling V k - skewCoupling U k) ≤ |h| * ensembleDiam H :=
    fun k ↦ by
      rw [skewCoupling_eq_sum, skewCoupling_eq_sum, ← smul_sub, ← Finset.sum_sub_distrib,
        frobNorm_smul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      have hterm : ∀ r : Fin N,
          frobNorm ((V r * (V k)ᴴ - V k * (V r)ᴴ) - (U r * (U k)ᴴ - U k * (U r)ᴴ)) ≤
            2 * (|h| * ensembleDiam H) := fun r ↦ by
        have hrew : (V r * (V k)ᴴ - V k * (V r)ᴴ) - (U r * (U k)ᴴ - U k * (U r)ᴴ) =
            (V r * (V k)ᴴ - U r * (U k)ᴴ) + -(V k * (V r)ᴴ - U k * (U r)ᴴ) := by abel
        rw [hrew]
        have hadd := frobNorm_add_le (V r * (V k)ᴴ - U r * (U k)ᴴ)
          (-(V k * (V r)ᴴ - U k * (U r)ᴴ))
        rw [frobNorm_neg] at hadd
        linarith [hpair r k, hpair k r]
      calc (2 * (N : ℝ))⁻¹ *
            frobNorm (∑ r : Fin N, ((V r * (V k)ᴴ - V k * (V r)ᴴ) - (U r * (U k)ᴴ - U k * (U r)ᴴ)))
          ≤ (2 * (N : ℝ))⁻¹ * ∑ _r : Fin N, 2 * (|h| * ensembleDiam H) :=
            mul_le_mul_of_nonneg_left ((frobNorm_sum_le _ _).trans
              (Finset.sum_le_sum fun r _ ↦ hterm r)) (by positivity)
        _ = |h| * ensembleDiam H := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN.ne']
  rw [homogTermA_def, couplingTermA_one_eq, couplingTermA_one_eq, ← Complex.sub_re]
  have hrew :
      ((skewCoupling V i - skewCoupling V j) * (V i * (V j)ᴴ - V j * (V i)ᴴ)).trace -
        ((skewCoupling U i - skewCoupling U j) * (V i * (V j)ᴴ - V j * (V i)ᴴ)).trace =
      (((skewCoupling V i - skewCoupling U i) - (skewCoupling V j - skewCoupling U j)) *
        (V i * (V j)ᴴ - V j * (V i)ᴴ)).trace := by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul]
    congr 2; abel
  rw [hrew]
  have hleft : frobNorm ((skewCoupling V i - skewCoupling U i) -
      (skewCoupling V j - skewCoupling U j)) ≤ 2 * (|h| * ensembleDiam H) := by
    rw [sub_eq_add_neg]
    have hadd := frobNorm_add_le (skewCoupling V i - skewCoupling U i)
      (-(skewCoupling V j - skewCoupling U j))
    rw [frobNorm_neg] at hadd
    linarith [hΔ i, hΔ j]
  have hright : frobNorm (V i * (V j)ᴴ - V j * (V i)ᴴ) ≤ 2 * ensembleDiam V :=
    (frobNorm_unitary_comm_sub_le hV i j).trans
      (mul_le_mul_of_nonneg_left (frobNorm_sub_le_ensembleDiam V i j) zero_le_two)
  calc |((((skewCoupling V i - skewCoupling U i) - (skewCoupling V j - skewCoupling U j)) *
          (V i * (V j)ᴴ - V j * (V i)ᴴ)).trace).re|
      ≤ ‖(((skewCoupling V i - skewCoupling U i) - (skewCoupling V j - skewCoupling U j)) *
          (V i * (V j)ᴴ - V j * (V i)ᴴ)).trace‖ := Complex.abs_re_le_norm _
    _ ≤ frobNorm ((skewCoupling V i - skewCoupling U i) - (skewCoupling V j - skewCoupling U j)) *
          frobNorm (V i * (V j)ᴴ - V j * (V i)ᴴ) := norm_trace_mul_le_frobNorm _ _
    _ ≤ (2 * (|h| * ensembleDiam H)) * (2 * ensembleDiam V) :=
        mul_le_mul hleft hright (frobNorm_nonneg _)
          (mul_nonneg zero_le_two (mul_nonneg (abs_nonneg h) (ensembleDiam_nonneg H)))
    _ = 4 * |h| * ensembleDiam H * ensembleDiam V := by ring

/-- One-step squared Frobenius estimate `(D-16-7)` for `strangPred` (bypassing `(D-16-4)` via
`frobNorm_exp_skew_mul_sub_sq_le` and proving `(D-16-6)` inline). -/
theorem frobNorm_strangPred_sub_sq_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (hsum : ∑ k : Fin N, H k = 0) {κ h : ℝ} (hβ : 0 ≤ κ * h)
    {U : Fin N → Matrix (Fin d) (Fin d) ℂ} (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (i j : Fin N) :
    frobNorm (strangPred H κ h U i - strangPred H κ h U j) ^ 2 ≤
      (1 - 2 * (κ * h)) * frobNorm (strangMid H h U i - strangMid H h U j) ^ 2 +
        (κ * h) * ensembleDiam (strangMid H h U) ^ 4 +
        4 * (κ * h) * |h| * ensembleDiam H * ensembleDiam (strangMid H h U) +
        (κ * h) * (2 - lambdaFn (κ * h)) *
          (ensembleDiam U ^ 2 + ensembleDiam U * ensembleDiam (strangMid H h U)) := by
  let V : Fin N → Matrix (Fin d) (Fin d) ℂ := strangMid H h U
  have hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ := strangMid_mem_unitaryGroup hH h hU
  have hbase := frobNorm_exp_skew_mul_sub_sq_le (conjTranspose_skewCoupling U)
    (opNorm_skewCoupling_le_one hU) hV hβ i j
  change frobNorm (strangPred H κ h U i - strangPred H κ h U j) ^ 2 ≤
    frobNorm (V i - V j) ^ 2 - (κ * h) * couplingTermA (skewCoupling U) V i j 1 +
      (κ * h) * (2 - lambdaFn (κ * h)) *
        (frobNorm (skewCoupling U i - skewCoupling U j) ^ 2 +
          frobNorm (skewCoupling U i - skewCoupling U j) * frobNorm (V i - V j)) at hbase
  have hA1_hom := homogTermA_one_ge_ensembleDiam hV i j
  have hA1_diff := (abs_le.mp (abs_homogTermA_strangMid_sub_couplingTermA_le hH hsum h hU i j)).2
  have hA1_ge : (2 - ensembleDiam V ^ 2) * frobNorm (V i - V j) ^ 2 -
      4 * |h| * ensembleDiam H * ensembleDiam V ≤
      couplingTermA (skewCoupling U) V i j 1 := by
    change (2 - ensembleDiam V ^ 2) * frobNorm (V i - V j) ^ 2 ≤ homogTermA V i j 1 at hA1_hom
    change homogTermA V i j 1 - couplingTermA (skewCoupling U) V i j 1 ≤
      4 * |h| * ensembleDiam H * ensembleDiam V at hA1_diff
    linarith
  have hV4 : frobNorm (V i - V j) ^ 2 * ensembleDiam V ^ 2 ≤ ensembleDiam V ^ 4 := by
    have hv := pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_sub_le_ensembleDiam V i j) 2
    calc frobNorm (V i - V j) ^ 2 * ensembleDiam V ^ 2
        ≤ ensembleDiam V ^ 2 * ensembleDiam V ^ 2 :=
          mul_le_mul_of_nonneg_right hv (sq_nonneg _)
      _ = ensembleDiam V ^ 4 := by ring
  have hterm1 : -(κ * h) * couplingTermA (skewCoupling U) V i j 1 ≤
      -2 * (κ * h) * frobNorm (V i - V j) ^ 2 + (κ * h) * ensembleDiam V ^ 4 +
        4 * (κ * h) * |h| * ensembleDiam H * ensembleDiam V := by
    have hm := mul_le_mul_of_nonneg_left hA1_ge hβ
    have hm4 := mul_le_mul_of_nonneg_left hV4 hβ
    linarith [show -((κ * h) * ((2 - ensembleDiam V ^ 2) * frobNorm (V i - V j) ^ 2 -
        4 * |h| * ensembleDiam H * ensembleDiam V)) =
      -2 * (κ * h) * frobNorm (V i - V j) ^ 2 +
        (κ * h) * (frobNorm (V i - V j) ^ 2 * ensembleDiam V ^ 2) +
        4 * (κ * h) * |h| * ensembleDiam H * ensembleDiam V by ring]
  have hlam_nonneg : 0 ≤ 2 - lambdaFn (κ * h) := by
    have hle : lambdaFn (κ * h) ≤ 2 := by
      simpa only [lambdaFn_zero] using
        strictAntiOn_lambdaFn.antitoneOn (Set.mem_Ici.mpr le_rfl) hβ hβ
    linarith
  have hΔ_le : frobNorm (skewCoupling U i - skewCoupling U j) ≤ ensembleDiam U :=
    (frobNorm_skewCoupling_sub_le hU i j).trans (frobNorm_sub_le_ensembleDiam U i j)
  have hV_le : frobNorm (V i - V j) ≤ ensembleDiam V := frobNorm_sub_le_ensembleDiam V i j
  have hquad : frobNorm (skewCoupling U i - skewCoupling U j) ^ 2 +
      frobNorm (skewCoupling U i - skewCoupling U j) * frobNorm (V i - V j) ≤
      ensembleDiam U ^ 2 + ensembleDiam U * ensembleDiam V :=
    add_le_add (pow_le_pow_left₀ (frobNorm_nonneg _) hΔ_le 2)
      (mul_le_mul hΔ_le hV_le (frobNorm_nonneg _) (ensembleDiam_nonneg U))
  have hterm2 : (κ * h) * (2 - lambdaFn (κ * h)) *
      (frobNorm (skewCoupling U i - skewCoupling U j) ^ 2 +
        frobNorm (skewCoupling U i - skewCoupling U j) * frobNorm (V i - V j)) ≤
      (κ * h) * (2 - lambdaFn (κ * h)) * (ensembleDiam U ^ 2 + ensembleDiam U * ensembleDiam V) :=
    mul_le_mul_of_nonneg_left hquad (mul_nonneg hβ hlam_nonneg)
  change frobNorm (strangPred H κ h U i - strangPred H κ h U j) ^ 2 ≤
    (1 - 2 * (κ * h)) * frobNorm (V i - V j) ^ 2 + (κ * h) * ensembleDiam V ^ 4 +
      4 * (κ * h) * |h| * ensembleDiam H * ensembleDiam V +
      (κ * h) * (2 - lambdaFn (κ * h)) * (ensembleDiam U ^ 2 + ensembleDiam U * ensembleDiam V)
  linarith

private theorem two_sub_lambdaFn_le_six_mul {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) :
    2 - lambdaFn β ≤ 6 * β := by
  rcases eq_or_lt_of_le hβ₀ with rfl | hβ_pos
  · simp
  · have hx_nonneg : 0 ≤ 2 * β := by linarith
    have hx_le_one : 2 * β ≤ 1 := by linarith
    have hexp_b := Real.exp_bound (x := 2 * β) (by rw [abs_of_nonneg hx_nonneg]; exact hx_le_one)
      (n := 2) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_one, abs_of_nonneg hx_nonneg] at hexp_b
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one] at hexp_b
    have hexp_le : Real.exp (2 * β) ≤ 1 + 2 * β + 4 * β ^ 2 := by
      have habs := (abs_le.mp hexp_b).2
      nlinarith
    have hdiv : (Real.exp (2 * β) - 1) / (2 * β) ≤ 1 + 2 * β := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [lambdaFn_of_ne_zero hβ_pos.ne']
    nlinarith [sq_nonneg β]

/-- **Proposition 6.8** (`\label{P6.2}`, `main.tex:1532-1536`, with `(D-16-8)` proved inline):
for any `C > 0` and `ε > 0`, there exists `βStar > 0` (independent of `N, d, H, κ, h, U₀`) such
that whenever `0 < κ`, `0 < h`, `κ * h < βStar`, `\sum_k H_k = 0`,
`\mathcal{D}(\mathcal{H})/\kappa \le C (\kappa h)^{1+\epsilon}`, and
`\mathcal{V}^0 \in \mathcal{B}((\kappa h)^{\epsilon/2})`, the auxiliary Strang trajectory
`\mathcal{V}(n)` remains in `\mathcal{B}((\kappa h)^{\epsilon/2})` for all `n \ge 0`. -/
theorem exists_betaStar_dlmCFlow_strangMid_invariant_ball {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ βStar > 0,
      ∀ {N d : ℕ} [NeZero N] (H : Fin N → Matrix (Fin d) (Fin d) ℂ),
        (∀ k, (H k).IsHermitian) → ∑ k : Fin N, H k = 0 →
        ∀ {κ h : ℝ}, 0 < κ → 0 < h → κ * h < βStar →
          ensembleDiam H / κ ≤ C * (κ * h) ^ (1 + ε) →
          ∀ U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ,
            (∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ) →
            strangMid H h U₀ ∈ ensembleBall ((κ * h) ^ (ε / 2)) →
            ∀ n : ℕ, strangMid H h (dlmCFlow H κ h U₀ n) ∈ ensembleBall ((κ * h) ^ (ε / 2)) := by
  let βStar : ℝ := min (1 / 4) (min (1 / (24 + 4 * C)) ((1 / 2 : ℝ) ^ (1 / ε)))
  have hβStar_pos : 0 < βStar := by
    refine lt_min (by norm_num) (lt_min ?_ (Real.rpow_pos_of_pos (by norm_num) _))
    positivity
  refine ⟨βStar, hβStar_pos, ?_⟩
  intro N d _ H hH hsum κ h hκ hh hβ_lt hH_bound U₀ hU₀ hV₀ n
  let β : ℝ := κ * h
  let α : ℝ := β ^ (ε / 2)
  have hβ_pos : 0 < β := mul_pos hκ hh
  have hβ_lt_quarter : β < 1 / 4 := hβ_lt.trans_le (min_le_left _ _)
  have hβ_lt_C : β < 1 / (24 + 4 * C) :=
    hβ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_lt_half_rpow : β < (1 / 2 : ℝ) ^ (1 / ε) :=
    hβ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hβ_pos (ε / 2)
  have hα_lt_one : α < 1 :=
    Real.rpow_lt_one hβ_pos.le (by linarith) (half_pos hε)
  have hα_sq_eq : α ^ 2 = β ^ ε := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
    congr 1; push_cast; ring
  have hα_sq_lt_half : α ^ 2 < 1 / 2 := by
    rw [hα_sq_eq]
    have hlt := Real.rpow_lt_rpow hβ_pos.le hβ_lt_half_rpow hε
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div_mul_cancel hε.ne',
      Real.rpow_one] at hlt
  have hCβ : (24 + 4 * C) * β < 1 := (lt_div_iff₀' (by positivity)).mp hβ_lt_C
  have hH_mul : h * ensembleDiam H ≤ C * β ^ 2 * α ^ 2 := by
    have h1 : h * ensembleDiam H = β * (ensembleDiam H / κ) := by
      dsimp only [β]; field_simp [hκ.ne']
    have hpow : β ^ (1 + ε) = β * α ^ 2 := by
      rw [Real.rpow_add hβ_pos, Real.rpow_one, hα_sq_eq]
    rw [h1]
    calc β * (ensembleDiam H / κ)
        ≤ β * (C * β ^ (1 + ε)) := mul_le_mul_of_nonneg_left hH_bound hβ_pos.le
      _ = C * β ^ 2 * α ^ 2 := by rw [hpow]; ring
  have hCβ_quarter : C * β < 1 / 4 := by nlinarith
  have hCβ2_half : C * β ^ 2 < 1 / 2 := by nlinarith [sq_nonneg β]
  have hH_lt_half_α : h * ensembleDiam H < (1 / 2) * α := by
    have hα_sq_le_α : α ^ 2 ≤ α := by nlinarith
    have hH_nonneg : 0 ≤ h * ensembleDiam H := mul_nonneg hh.le (ensembleDiam_nonneg H)
    nlinarith [sq_pos_of_pos hα_pos]
  have hα_sub_pos : 0 < α - h * ensembleDiam H := by linarith
  induction n with
  | zero => rwa [dlmCFlow_zero]
  | succ k ih =>
    rw [mem_ensembleBall_iff] at ih ⊢
    let Uk : Fin N → Matrix (Fin d) (Fin d) ℂ := dlmCFlow H κ h U₀ k
    let Vk : Fin N → Matrix (Fin d) (Fin d) ℂ := strangMid H h Uk
    have hUk : ∀ r, Uk r ∈ Matrix.unitaryGroup (Fin d) ℂ := dlmCFlow_mem_unitaryGroup hH hU₀ k
    have hDV_lt : ensembleDiam Vk < α := ih
    have hDV_nonneg : 0 ≤ ensembleDiam Vk := ensembleDiam_nonneg Vk
    have hDU_nonneg : 0 ≤ ensembleDiam Uk := ensembleDiam_nonneg Uk
    have hDU_le : ensembleDiam Uk ≤ 2 * α := by
      have h1 := ensembleDiam_le_ensembleDiam_strangMid_add hH h hUk
      rw [abs_of_pos hh] at h1
      change ensembleDiam Uk ≤ ensembleDiam Vk + (h / 2) * ensembleDiam H at h1
      linarith
    have h2_sub_lam : 2 - lambdaFn β ≤ 6 * β :=
      two_sub_lambdaFn_le_six_mul hβ_pos.le (by linarith)
    rw [ensembleDiam_lt_iff]
    intro i j
    have hstep_tri := frobNorm_strangMid_dlmCStep_sub_le hH κ h hUk i j
    rw [abs_of_pos hh] at hstep_tri
    have hW_sq := frobNorm_strangPred_sub_sq_le hH hsum hβ_pos.le hUk i j
    rw [abs_of_pos hh] at hW_sq
    have ht1 : (1 - 2 * β) * frobNorm (Vk i - Vk j) ^ 2 ≤ (1 - 2 * β) * α ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (frobNorm_nonneg _)
          ((frobNorm_sub_le_ensembleDiam Vk i j).trans hDV_lt.le) 2)
        (by linarith)
    have ht2 : β * ensembleDiam Vk ^ 4 ≤ (1 / 2) * β * α ^ 2 := by
      have h4 : ensembleDiam Vk ^ 4 ≤ α ^ 4 := pow_le_pow_left₀ hDV_nonneg hDV_lt.le 4
      have hα4 : α ^ 4 ≤ (1 / 2) * α ^ 2 := by
        calc α ^ 4 = α ^ 2 * α ^ 2 := by ring
          _ ≤ (1 / 2) * α ^ 2 := mul_le_mul_of_nonneg_right hα_sq_lt_half.le (sq_nonneg α)
      calc β * ensembleDiam Vk ^ 4 ≤ β * α ^ 4 := mul_le_mul_of_nonneg_left h4 hβ_pos.le
        _ ≤ β * ((1 / 2) * α ^ 2) := mul_le_mul_of_nonneg_left hα4 hβ_pos.le
        _ = (1 / 2) * β * α ^ 2 := by ring
    have ht3 : 4 * β * h * ensembleDiam H * ensembleDiam Vk ≤ 4 * C * β ^ 3 * α ^ 2 := by
      calc 4 * β * h * ensembleDiam H * ensembleDiam Vk
          = 4 * β * (h * ensembleDiam H) * ensembleDiam Vk := by ring
        _ ≤ 4 * β * (C * β ^ 2 * α ^ 2) * α :=
            mul_le_mul (mul_le_mul_of_nonneg_left hH_mul (by positivity)) hDV_lt.le
              hDV_nonneg (by positivity)
        _ ≤ 4 * β * (C * β ^ 2 * α ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hα_lt_one.le (by positivity)
        _ = 4 * C * β ^ 3 * α ^ 2 := by ring
    have ht4 : β * (2 - lambdaFn β) * (ensembleDiam Uk ^ 2 + ensembleDiam Uk * ensembleDiam Vk) ≤
        36 * β ^ 2 * α ^ 2 := by
      have hq1 : ensembleDiam Uk ^ 2 ≤ 4 * α ^ 2 := by
        calc ensembleDiam Uk ^ 2 ≤ (2 * α) ^ 2 := pow_le_pow_left₀ hDU_nonneg hDU_le 2
          _ = 4 * α ^ 2 := by ring
      have hq2 : ensembleDiam Uk * ensembleDiam Vk ≤ 2 * α ^ 2 := by
        calc ensembleDiam Uk * ensembleDiam Vk ≤ (2 * α) * α :=
              mul_le_mul hDU_le hDV_lt.le hDV_nonneg (by positivity)
          _ = 2 * α ^ 2 := by ring
      have hq : ensembleDiam Uk ^ 2 + ensembleDiam Uk * ensembleDiam Vk ≤ 6 * α ^ 2 := by
        linarith
      calc β * (2 - lambdaFn β) * (ensembleDiam Uk ^ 2 + ensembleDiam Uk * ensembleDiam Vk)
          ≤ β * (6 * β) * (6 * α ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2_sub_lam hβ_pos.le) hq (by positivity)
              (by positivity)
        _ = 36 * β ^ 2 * α ^ 2 := by ring
    have hrhs_ge : (1 - 2 * C * β ^ 2) * α ^ 2 ≤ (α - h * ensembleDiam H) ^ 2 := by
      have hα3 : α ^ 3 ≤ α ^ 2 := by
        calc α ^ 3 = α ^ 2 * α := by ring
          _ ≤ α ^ 2 * 1 := mul_le_mul_of_nonneg_left hα_lt_one.le (sq_nonneg α)
          _ = α ^ 2 := mul_one _
      have h2α : 2 * α * (h * ensembleDiam H) ≤ 2 * C * β ^ 2 * α ^ 2 := by
        calc 2 * α * (h * ensembleDiam H)
            ≤ 2 * α * (C * β ^ 2 * α ^ 2) := mul_le_mul_of_nonneg_left hH_mul (by positivity)
          _ = 2 * C * β ^ 2 * α ^ 3 := by ring
          _ ≤ 2 * C * β ^ 2 * α ^ 2 := mul_le_mul_of_nonneg_left hα3 (by positivity)
      have hsq_eq : (α - h * ensembleDiam H) ^ 2 =
          α ^ 2 - 2 * α * (h * ensembleDiam H) + (h * ensembleDiam H) ^ 2 := sub_sq _ _
      have hsq_nn : 0 ≤ (h * ensembleDiam H) ^ 2 := sq_nonneg _
      have hlin : (1 - 2 * C * β ^ 2) * α ^ 2 = α ^ 2 - 2 * C * β ^ 2 * α ^ 2 := by ring
      linarith
    have hcoeff_lt : (36 + 2 * C) * β ^ 2 + 4 * C * β ^ 3 < (3 / 2) * β := by
      have hβ3 : β ^ 3 ≤ β ^ 2 := by
        calc β ^ 3 = β ^ 2 * β := by ring
          _ ≤ β ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β)
          _ = β ^ 2 := mul_one _
      have h36 : (36 + 6 * C) * β < 3 / 2 := by linarith
      calc (36 + 2 * C) * β ^ 2 + 4 * C * β ^ 3
          ≤ (36 + 2 * C) * β ^ 2 + 4 * C * β ^ 2 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hβ3 (by positivity))
        _ = β * ((36 + 6 * C) * β) := by ring
        _ < β * (3 / 2) := mul_lt_mul_of_pos_left h36 hβ_pos
        _ = (3 / 2) * β := by ring
    have hW_lt_sq : frobNorm (strangPred H κ h Uk i - strangPred H κ h Uk j) ^ 2 <
        (α - h * ensembleDiam H) ^ 2 := by
      have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
      have hW_le : frobNorm (strangPred H κ h Uk i - strangPred H κ h Uk j) ^ 2 ≤
          (1 - 2 * β + (1 / 2) * β + 4 * C * β ^ 3 + 36 * β ^ 2) * α ^ 2 := by
        change frobNorm (strangPred H κ h Uk i - strangPred H κ h Uk j) ^ 2 ≤
          (1 - 2 * β) * frobNorm (Vk i - Vk j) ^ 2 + β * ensembleDiam Vk ^ 4 +
            4 * β * h * ensembleDiam H * ensembleDiam Vk +
            β * (2 - lambdaFn β) *
              (ensembleDiam Uk ^ 2 + ensembleDiam Uk * ensembleDiam Vk) at hW_sq
        linarith
      have hstrict : (1 - 2 * β + (1 / 2) * β + 4 * C * β ^ 3 + 36 * β ^ 2) * α ^ 2 <
          (1 - 2 * C * β ^ 2) * α ^ 2 :=
        mul_lt_mul_of_pos_right (by linarith) hα2_pos
      exact hW_le.trans_lt (hstrict.trans_le hrhs_ge)
    have hW_lt : frobNorm (strangPred H κ h Uk i - strangPred H κ h Uk j) <
        α - h * ensembleDiam H :=
      (sq_lt_sq₀ (frobNorm_nonneg _) hα_sub_pos.le).mp hW_lt_sq
    rw [dlmCFlow_succ]
    change frobNorm (strangMid H h (dlmCStep H κ h Uk) i -
      strangMid H h (dlmCStep H κ h Uk) j) < α
    linarith

end DiameterAndProp62

end Papers.arxiv_2110_12366
