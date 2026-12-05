module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aravind Gollakota, Daniel Liang, "On the
   Hardness of PAC-learning Stabilizer States with Noise", arXiv:2102.05174,
   https://arxiv.org/abs/2102.05174, DOI: https://doi.org/10.22331/q-2022-02-02-640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05174.Defs
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import TauCeti.RepresentationTheory.SU2.Adjoint
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-qubit Bloch sphere and Haar-random measurements

This module formalizes the single-qubit geometry and Haar-integration backbone of Section 5 of
Gollakota–Liang (`arXiv:2102.05174`):

* Single-qubit Bloch sphere representation (`SingleQubitState`, `blochVec`, `ofBlochVec`,
  `isDensityMatrix_ofBlochVec_iff`, `bloch_inner_eq_dotProduct`, `bloch_norm_sq_eq_dotProduct`).
* Definition 5.2 (`traceDistance_eq_half_sum_abs_eigenvalues`) and Proposition 5.3 (`prop:trace`,
  `traceDistance_singleQubit_eq_half_norm_blochVec`): single-qubit trace distance equals half the
  Euclidean distance between Bloch vectors.
* Normalized Haar probability measure on `U(2)` (`haarUnitary2Prob`), random rank-1 projective
  measurements (`unitaryProj`, `unitaryBlochVec`, `unitaryPOVM`), and the exact pushforward
  identity `map_unitaryBlochVec_haarUnitary2Prob` onto
  `uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))`.
* Lemma 5.1 (`lemma:haar_random_single`, `haar_random_single_expect` and
  `haar_random_single_pureState_expect`), plus the sphere moment identities
  `integral_abs_inner_uniformSphere` and `integral_sq_inner_uniformSphere`.
-/

public section

namespace Papers.arxiv_2102_05174

open Matrix Complex MeasureTheory Metric Set Finset
open Cslib Cslib.Quantum
open TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace ComplexOrder MatrixOrder

/-! ### Single-qubit states and the Bloch sphere -/

/-- A single-qubit quantum state (density matrix on `Fin 2`). -/
abbrev SingleQubitState : Type := { ρ : Matrix (Fin 2) (Fin 2) ℂ // IsDensityMatrix ρ }

/-- The Bloch vector of a `2 × 2` matrix `ρ`: the Pauli coordinates of `2 ρ - I` viewed in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def blochVec (ρ : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (TauCeti.pauliCoord (2 • ρ - 1))

/-- Reconstruct a `2 × 2` matrix `(I + r · σ) / 2` from a vector `r ∈ ℝ³`. -/
noncomputable def ofBlochVec (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli r.ofLp)

theorem blochVec_eq (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVec ρ = WithLp.toLp 2 (TauCeti.pauliCoord (2 • ρ - 1)) := by
  rfl

theorem ofBlochVec_eq (r : EuclideanSpace ℝ (Fin 3)) :
    ofBlochVec r = ((1 / 2 : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli r.ofLp) := by
  rfl

theorem bloch_inner_eq_dotProduct (r s : EuclideanSpace ℝ (Fin 3)) :
    ⟪r, s⟫_ℝ = r.ofLp ⬝ᵥ s.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem bloch_norm_sq_eq_dotProduct (r : EuclideanSpace ℝ (Fin 3)) :
    ‖r‖ ^ 2 = r.ofLp ⬝ᵥ r.ofLp := by
  rw [← real_inner_self_eq_norm_sq, bloch_inner_eq_dotProduct]

theorem isHermitian_ofBlochVec (r : EuclideanSpace ℝ (Fin 3)) : (ofBlochVec r).IsHermitian := by
  rw [ofBlochVec_eq]
  have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli r.ofLp).IsHermitian :=
    isHermitian_one.add (TauCeti.isHermitian_pauli r.ofLp)
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  change (((1 / 2 : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli r.ofLp))ᴴ = _
  rw [conjTranspose_smul, hhalf, h1.eq]

@[simp] theorem trace_ofBlochVec (r : EuclideanSpace ℝ (Fin 3)) : (ofBlochVec r).trace = 1 := by
  rw [ofBlochVec_eq, trace_smul, trace_add, trace_one, TauCeti.trace_pauli]
  simp

theorem blochVec_ofBlochVec (r : EuclideanSpace ℝ (Fin 3)) : blochVec (ofBlochVec r) = r := by
  rw [blochVec_eq, ofBlochVec_eq]
  have h : (2 : ℕ) • (((1 / 2 : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli r.ofLp)) - 1 =
      TauCeti.pauli r.ofLp := by
    rw [two_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h, TauCeti.pauliCoord_pauli]

theorem ofBlochVec_blochVec {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hH : ρ.IsHermitian)
    (htr : ρ.trace = 1) : ofBlochVec (blochVec ρ) = ρ := by
  rw [ofBlochVec_eq, blochVec_eq]
  have h2H : ((2 : ℕ) • ρ - 1).IsHermitian := by
    have h2 : ((2 : ℕ) • ρ).IsHermitian := by
      change ((2 : ℕ) • ρ)ᴴ = (2 : ℕ) • ρ
      rw [conjTranspose_nsmul, hH.eq]
    exact h2.sub isHermitian_one
  have h2tr : ((2 : ℕ) • ρ - 1).trace = 0 := by
    rw [trace_sub, two_smul, trace_add, htr, trace_one]
    norm_num
  have hp : TauCeti.pauli (WithLp.toLp 2 (TauCeti.pauliCoord ((2 : ℕ) • ρ - 1))).ofLp =
      (2 : ℕ) • ρ - 1 :=
    TauCeti.pauli_pauliCoord h2H h2tr
  rw [hp, two_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem trace_pauli_mul_ofBlochVec (p r : EuclideanSpace ℝ (Fin 3)) :
    (TauCeti.pauli p.ofLp * ofBlochVec r).trace = (⟪p, r⟫_ℝ : ℂ) := by
  rw [ofBlochVec_eq, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, trace_smul, trace_add,
    TauCeti.trace_pauli, zero_add, TauCeti.trace_pauli_mul_pauli, bloch_inner_eq_dotProduct]
  simp [smul_eq_mul]

theorem trace_ofBlochVec_mul_ofBlochVec (r s : EuclideanSpace ℝ (Fin 3)) :
    (ofBlochVec r * ofBlochVec s).trace = ((1 + ⟪r, s⟫_ℝ) / 2 : ℂ) := by
  rw [ofBlochVec_eq, ofBlochVec_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    trace_smul, trace_add, trace_add, trace_add, trace_one, TauCeti.trace_pauli,
    TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli, bloch_inner_eq_dotProduct]
  simp only [Fintype.card_fin, Nat.cast_ofNat, add_zero, zero_add, smul_eq_mul]
  ring

private theorem pauli_scale_unit {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    TauCeti.pauli r.ofLp = ((‖r‖ : ℝ) : ℂ) • TauCeti.pauli (‖r‖⁻¹ • r).ofLp := by
  have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hvec : r.ofLp = ‖r‖ • (‖r‖⁻¹ • r).ofLp := by
    ext i
    change r.ofLp i = ‖r‖ * (‖r‖⁻¹ * r.ofLp i)
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [hvec, map_smul]
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

/-- A `2 × 2` matrix `(I + r · σ) / 2` is a density matrix iff `‖r‖ ≤ 1`. -/
theorem isDensityMatrix_ofBlochVec_iff (r : EuclideanSpace ℝ (Fin 3)) :
    IsDensityMatrix (ofBlochVec r) ↔ ‖r‖ ≤ 1 := by
  constructor
  · intro hdm
    by_cases hr : r = 0
    · simp [hr]
    · have hnorm_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
      let u : EuclideanSpace ℝ (Fin 3) := ‖r‖⁻¹ • r
      have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
        rw [← bloch_norm_sq_eq_dotProduct, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne', one_pow]
      let Pm : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ)) • (1 - TauCeti.pauli u.ofLp)
      have hPmH : Pmᴴ = Pm := by
        dsimp only [Pm]
        rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
          (TauCeti.isHermitian_pauli u.ofLp).eq]
        simp
      have hPm_sq : Pm * Pm = Pm := by
        dsimp only [Pm]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_sub, Matrix.mul_one, TauCeti.pauli_mul_self, hu_dot]
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.ofReal_one]
        ring
      have hr_eq : TauCeti.pauli r.ofLp = ((‖r‖ : ℝ) : ℂ) • TauCeti.pauli u.ofLp :=
        pauli_scale_unit hr
      have h1 : Pm * TauCeti.pauli u.ofLp = -Pm := by
        dsimp only [Pm]
        rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, TauCeti.pauli_mul_self, hu_dot]
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul,
          Complex.ofReal_one]
        ring
      have hleft : Pm * ofBlochVec r = (((1 - ‖r‖) / 2 : ℝ) : ℂ) • Pm := by
        rw [ofBlochVec_eq, hr_eq, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
          Matrix.mul_smul, h1]
        ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
        push_cast; ring
      have hprod : Pm * ofBlochVec r * Pmᴴ = (((1 - ‖r‖) / 2 : ℝ) : ℂ) • Pm := by
        rw [hleft, hPmH, Matrix.smul_mul, hPm_sq]
      have hpsd : (Pm * ofBlochVec r * Pmᴴ).PosSemidef :=
        hdm.posSemidef.mul_mul_conjTranspose_same Pm
      have htr_nonneg : 0 ≤ (Pm * ofBlochVec r * Pmᴴ).trace.re :=
        (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
      have hPm_tr : Pm.trace = 1 := by
        dsimp only [Pm]
        rw [trace_smul, trace_sub, trace_one, TauCeti.trace_pauli]
        simp
      rw [hprod, trace_smul, hPm_tr, smul_eq_mul, mul_one, Complex.ofReal_re] at htr_nonneg
      linarith
  · intro hr
    refine ⟨?_, trace_ofBlochVec r⟩
    by_cases hr0 : r = 0
    · rw [hr0, ofBlochVec_eq]
      have hp0 : TauCeti.pauli (0 : EuclideanSpace ℝ (Fin 3)).ofLp = 0 := TauCeti.pauli.map_zero
      rw [hp0, add_zero]
      have h1 : ((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; simp [Matrix.smul_apply, Complex.real_smul]
      rw [h1]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    · have hnorm_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
      let u : EuclideanSpace ℝ (Fin 3) := ‖r‖⁻¹ • r
      have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
        rw [← bloch_norm_sq_eq_dotProduct, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne', one_pow]
      let Pp : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ)) • (1 + TauCeti.pauli u.ofLp)
      let Pm : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ)) • (1 - TauCeti.pauli u.ofLp)
      have hPp_psd : Pp.PosSemidef := by
        have hPpH : Ppᴴ = Pp := by
          dsimp only [Pp]
          rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one,
            (TauCeti.isHermitian_pauli u.ofLp).eq]; simp
        have hPp_sq : Ppᴴ * Pp = Pp := by
          rw [hPpH]
          dsimp only [Pp]
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.one_mul,
            Matrix.mul_add, Matrix.mul_one, TauCeti.pauli_mul_self, hu_dot]
          ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_one]
          ring
        rw [← hPp_sq]
        exact posSemidef_conjTranspose_mul_self Pp
      have hPm_psd : Pm.PosSemidef := by
        have hPmH : Pmᴴ = Pm := by
          dsimp only [Pm]
          rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
            (TauCeti.isHermitian_pauli u.ofLp).eq]; simp
        have hPm_sq : Pmᴴ * Pm = Pm := by
          rw [hPmH]
          dsimp only [Pm]
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.one_mul,
            Matrix.mul_sub, Matrix.mul_one, TauCeti.pauli_mul_self, hu_dot]
          ext i j
          simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.ofReal_one]
          ring
        rw [← hPm_sq]
        exact posSemidef_conjTranspose_mul_self Pm
      have hdecomp : ofBlochVec r = ((1 + ‖r‖) / 2 : ℝ) • Pp + ((1 - ‖r‖) / 2 : ℝ) • Pm := by
        rw [ofBlochVec_eq, pauli_scale_unit hr0]
        ext i j
        simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Complex.real_smul, smul_eq_mul]
        push_cast; ring
      rw [hdecomp]
      exact (hPp_psd.smul (by linarith)).add (hPm_psd.smul (by linarith))

/-- Every single-qubit density matrix has Bloch vector in the closed unit ball `‖r‖ ≤ 1`. -/
theorem norm_blochVec_le_one (ρ : SingleQubitState) : ‖blochVec ρ.val‖ ≤ 1 := by
  rw [← isDensityMatrix_ofBlochVec_iff,
    ofBlochVec_blochVec ρ.prop.posSemidef.isHermitian ρ.prop.trace_eq_one]
  exact ρ.prop

/-! ### Definition 5.2 and Proposition 5.3 (`prop:trace`): Trace distance on the Bloch sphere -/

/-- **Definition 5.2 (Trace distance via eigenvalues)**:
for any two density matrices `ρ` and `σ`, `‖ρ - σ‖_tr = (1 / 2) ∑_i |λ_i|` where `{λ_i}` are the
eigenvalues of the Hermitian matrix `ρ - σ`. -/
theorem traceDistance_eq_half_sum_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    traceDistance ρ σ =
      (1 / 2 : ℝ) *
        ∑ i : ι, |(hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian).eigenvalues i| := by
  rw [traceDistance,
    (hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian).traceNorm_eq_sum_abs_eigenvalues]
  ring

/-- The trace norm of a Pauli combination `pauli v` is `2 ‖v‖`. -/
theorem traceNorm_pauli (v : EuclideanSpace ℝ (Fin 3)) :
    (TauCeti.pauli v.ofLp).traceNorm = 2 * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    have hp0 : TauCeti.pauli (0 : EuclideanSpace ℝ (Fin 3)).ofLp = 0 := TauCeti.pauli.map_zero
    rw [hp0]; simp
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin 3) := ‖v‖⁻¹ • v
    have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      rw [← bloch_norm_sq_eq_dotProduct, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne', one_pow]
    have hV : (TauCeti.pauli u.ofLp)ᴴ * TauCeti.pauli u.ofLp = 1 := by
      rw [(TauCeti.isHermitian_pauli u.ofLp).eq, TauCeti.pauli_mul_self, hu_dot]
      simp
    have h1_tn : (1 : Matrix (Fin 2) (Fin 2) ℂ).traceNorm = 2 := by
      unfold Matrix.traceNorm
      rw [conjTranspose_one, Matrix.one_mul, CFC.sqrt_one, trace_one]
      simp
    have hU_tn : (TauCeti.pauli u.ofLp).traceNorm = 2 := by
      have h := Matrix.traceNorm_isometry_mul hV (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [Matrix.mul_one, h1_tn] at h
      exact h
    rw [pauli_scale_unit hv, Matrix.traceNorm_smul, hU_tn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos, mul_comm]

/-- **Proposition 5.3 (`prop:trace`)**:
for any two single-qubit states `ρ` and `σ`, the trace distance `‖ρ - σ‖_tr` equals half the
Euclidean distance between their Bloch vectors. -/
theorem traceDistance_singleQubit_eq_half_norm_blochVec (ρ σ : SingleQubitState) :
    traceDistance ρ.val σ.val = ‖blochVec ρ.val - blochVec σ.val‖ / 2 := by
  have hdiff : ρ.val - σ.val =
      ((1 / 2 : ℂ)) • TauCeti.pauli (blochVec ρ.val - blochVec σ.val).ofLp := by
    have hρ := ofBlochVec_blochVec ρ.prop.posSemidef.isHermitian ρ.prop.trace_eq_one
    have hσ := ofBlochVec_blochVec σ.prop.posSemidef.isHermitian σ.prop.trace_eq_one
    have hsub : TauCeti.pauli (blochVec ρ.val - blochVec σ.val).ofLp =
        TauCeti.pauli (blochVec ρ.val).ofLp - TauCeti.pauli (blochVec σ.val).ofLp :=
      TauCeti.pauli.map_sub _ _
    rw [hsub]
    conv_lhs => rw [← hρ, ← hσ, ofBlochVec_eq, ofBlochVec_eq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [traceDistance, hdiff, Matrix.traceNorm_smul, traceNorm_pauli]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  ring

/-! ### Haar-random single-qubit projective measurements (`D'`) -/

/-- Normalized Haar probability measure on the compact unitary group `U(2)`. -/
noncomputable def haarUnitary2Prob : Measure (Matrix.unitaryGroup (Fin 2) ℂ) :=
  let _ : CompactSpace (Matrix.unitaryGroup (Fin 2) ℂ) :=
    isCompact_iff_compactSpace.mp TauCeti.Matrix.isCompact_unitaryGroup
  ((Measure.haar : Measure (Matrix.unitaryGroup (Fin 2) ℂ)) Set.univ)⁻¹ • Measure.haar

private theorem isProbabilityMeasure_haarUnitary2Prob_aux :
    IsProbabilityMeasure haarUnitary2Prob := by
  let _ : CompactSpace (Matrix.unitaryGroup (Fin 2) ℂ) :=
    isCompact_iff_compactSpace.mp TauCeti.Matrix.isCompact_unitaryGroup
  refine ⟨?_⟩
  rw [haarUnitary2Prob, _root_.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (isOpen_univ.measure_ne_zero _ Set.univ_nonempty)
    (measure_ne_top _ _)

instance isProbabilityMeasure_haarUnitary2Prob : IsProbabilityMeasure haarUnitary2Prob :=
  isProbabilityMeasure_haarUnitary2Prob_aux

/-- The north pole `|0⟩⟨0| = (I + Z) / 2` in `2 × 2` matrices. -/
noncomputable def ket0Proj : Matrix (Fin 2) (Fin 2) ℂ :=
  ofBlochVec (WithLp.toLp 2 (Pi.single 2 1))

/-- The Haar-random rank-1 projection `U |0⟩⟨0| U†` attached to `U ∈ U(2)`. -/
noncomputable def unitaryProj (U : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (U : Matrix (Fin 2) (Fin 2) ℂ) * ket0Proj * star (U : Matrix (Fin 2) (Fin 2) ℂ)

/-- The unit Bloch vector `pauliRotation U *ᵥ e₂ ∈ S²` of the pure state `U |0⟩⟨0| U†`. -/
noncomputable def unitaryBlochVec (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 (TauCeti.pauliRotation U *ᵥ Pi.single 2 1), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (TauCeti.pauliRotation U *ᵥ Pi.single 2 1)‖ ^ 2 = 1 := by
      rw [bloch_norm_sq_eq_dotProduct, TauCeti.dotProduct_pauliRotation_mulVec]
      simp [dotProduct, Fin.sum_univ_three]
    nlinarith [norm_nonneg (WithLp.toLp 2 (TauCeti.pauliRotation U *ᵥ Pi.single 2 1))]⟩

theorem unitaryProj_eq_ofBlochVec (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    unitaryProj U = ofBlochVec (unitaryBlochVec U : EuclideanSpace ℝ (Fin 3)) := by
  rw [unitaryProj, ket0Proj, ofBlochVec_eq, ofBlochVec_eq, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.mem_unitaryGroup_iff.mp U.2, ← TauCeti.pauli_pauliRotation_mulVec]
  rfl

/-- The two-outcome projective POVM `{U |0⟩⟨0| U†, I - U |0⟩⟨0| U†}` on one qubit. -/
noncomputable def unitaryPOVM (U : Matrix.unitaryGroup (Fin 2) ℂ) : POVM Bool (Fin 2) where
  effect b := if b then 1 - unitaryProj U else unitaryProj U
  posSemidef b := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, unitaryProj_eq_ofBlochVec]
      have hnorm : ‖(unitaryBlochVec U : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
        simp
      exact (isDensityMatrix_ofBlochVec_iff _).mpr hnorm.le |>.posSemidef
    · simp only [↓reduceIte, unitaryProj_eq_ofBlochVec]
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          ofBlochVec (unitaryBlochVec U : EuclideanSpace ℝ (Fin 3)) =
          ofBlochVec (-(unitaryBlochVec U : EuclideanSpace ℝ (Fin 3))) := by
        rw [ofBlochVec_eq, ofBlochVec_eq]
        have hneg : TauCeti.pauli (-(unitaryBlochVec U : EuclideanSpace ℝ (Fin 3))).ofLp =
            -TauCeti.pauli (unitaryBlochVec U : EuclideanSpace ℝ (Fin 3)).ofLp :=
          TauCeti.pauli.map_neg _
        rw [hneg]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
          smul_eq_mul]
        ring
      rw [h1]
      have hnorm : ‖-(unitaryBlochVec U : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
        rw [norm_neg]; simp
      exact (isDensityMatrix_ofBlochVec_iff _).mpr hnorm.le |>.posSemidef
  sum_effect := by
    simp

theorem unitaryPOVM_effect_false (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (unitaryPOVM U).effect false = unitaryProj U := by
  rfl

private noncomputable def pauliRotIso (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 (TauCeti.pauliRotation U *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [mulVec_add]
  map_smul' c x := by ext i; simp [mulVec_smul]
  invFun x := WithLp.toLp 2 (TauCeti.pauliRotation U⁻¹ *ᵥ x.ofLp)
  left_inv x := by ext i; simp [mulVec_mulVec, ← TauCeti.pauliRotation_mul]
  right_inv x := by ext i; simp [mulVec_mulVec, ← TauCeti.pauliRotation_mul]
  norm_map' x := by
    change ‖WithLp.toLp 2 (TauCeti.pauliRotation U *ᵥ x.ofLp)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (TauCeti.pauliRotation U *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [bloch_norm_sq_eq_dotProduct, bloch_norm_sq_eq_dotProduct,
        TauCeti.dotProduct_pauliRotation_mulVec]
    nlinarith [norm_nonneg (WithLp.toLp 2 (TauCeti.pauliRotation U *ᵥ x.ofLp)), norm_nonneg x]

private noncomputable def rotSphere (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Subtype.map (pauliRotIso U) (fun x hx => by simpa using hx)

private theorem rotSphere_mul (U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    rotSphere (U * V) w = rotSphere U (rotSphere V w) := by
  apply Subtype.ext
  ext i
  change (TauCeti.pauliRotation (U * V) *ᵥ (w : EuclideanSpace ℝ (Fin 3)).ofLp) i =
    (TauCeti.pauliRotation U *ᵥ (TauCeti.pauliRotation V *ᵥ (w : EuclideanSpace ℝ (Fin 3)).ofLp)) i
  rw [TauCeti.pauliRotation_mul, mulVec_mulVec]

private theorem rotSphere_north (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    rotSphere U ⟨WithLp.toLp 2 (Pi.single 2 1), by
      rw [Metric.mem_sphere, dist_zero_right]
      have h : ‖(WithLp.toLp 2 (Pi.single 2 1) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [bloch_norm_sq_eq_dotProduct]; simp [dotProduct, Fin.sum_univ_three]
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single 2 1) : EuclideanSpace ℝ (Fin 3))]⟩ =
    unitaryBlochVec U := by
  apply Subtype.ext
  ext i
  rfl

private theorem continuous_pauliRotation :
    Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ => TauCeti.pauliRotation U) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h : (fun U : Matrix.unitaryGroup (Fin 2) ℂ => TauCeti.pauliRotation U i j) =
      fun U : Matrix.unitaryGroup (Fin 2) ℂ =>
        (TauCeti.pauliCoord ((U : Matrix (Fin 2) (Fin 2) ℂ) *
          TauCeti.pauli (Pi.single j 1) * star (U : Matrix (Fin 2) (Fin 2) ℂ))) i := by
    funext U
    have hmul := congrFun (TauCeti.pauliRotation_mulVec U (Pi.single j 1)) i
    simpa [mulVec, dotProduct, Pi.single_apply] using hmul
  rw [h]
  have hmat : Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ =>
      (U : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli (Pi.single j 1) *
        star (U : Matrix (Fin 2) (Fin 2) ℂ)) :=
    (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star
  simp only [TauCeti.pauliCoord_apply]
  fin_cases i
  · exact Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 1).comp hmat))
  · exact Complex.continuous_im.comp ((continuous_apply 0).comp ((continuous_apply 1).comp hmat))
  · exact Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp hmat))

private theorem continuous_rotSphere_uncurry :
    Continuous (fun p : Matrix.unitaryGroup (Fin 2) ℂ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => rotSphere p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  refine continuous_pi fun i => ?_
  have hterm (j : Fin 3) : Continuous (fun p : Matrix.unitaryGroup (Fin 2) ℂ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      TauCeti.pauliRotation p.1 i j * (p.2 : EuclideanSpace ℝ (Fin 3)).ofLp j) :=
    ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_pauliRotation.comp continuous_fst))).mul
      ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_subtype_val.comp continuous_snd)))
  change Continuous (fun p : Matrix.unitaryGroup (Fin 2) ℂ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    ∑ j : Fin 3, TauCeti.pauliRotation p.1 i j * (p.2 : EuclideanSpace ℝ (Fin 3)).ofLp j)
  simp_rw [Fin.sum_univ_three]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

theorem continuous_unitaryBlochVec : Continuous unitaryBlochVec := by
  have h : unitaryBlochVec = fun U => rotSphere U ⟨WithLp.toLp 2 (Pi.single 2 1), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 (Pi.single 2 1) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [bloch_norm_sq_eq_dotProduct]; simp [dotProduct, Fin.sum_univ_three]
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single 2 1) : EuclideanSpace ℝ (Fin 3))]⟩ :=
    funext fun U => (rotSphere_north U).symm
  rw [h]
  exact continuous_rotSphere_uncurry.comp (continuous_id.prodMk continuous_const)

private theorem exists_unitary_rotSphere_north
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, unitaryBlochVec U = w := by
  let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single 2 1)
  have he2_norm : ‖e2‖ = 1 := by
    have hsq : ‖e2‖ ^ 2 = 1 := by
      rw [bloch_norm_sq_eq_dotProduct]; simp [e2, dotProduct, Fin.sum_univ_three]
    nlinarith [norm_nonneg e2]
  have hw_norm : ‖(w : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hso3 : ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e2.ofLp = (w : EuclideanSpace ℝ (Fin 3)).ofLp := by
    by_cases hneg : (w : EuclideanSpace ℝ (Fin 3)) = -e2
    · let R : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
      have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
        refine ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three]
        · simp [R, Matrix.det_fin_three]
      refine ⟨⟨R, hR⟩, ?_⟩
      ext i
      rw [hneg]
      fin_cases i <;> simp [R, e2, mulVec, dotProduct, Fin.sum_univ_three]
    · let u : EuclideanSpace ℝ (Fin 3) := (w : EuclideanSpace ℝ (Fin 3)) + e2
      have hu_ne : u ≠ 0 := fun h => hneg (eq_neg_of_add_eq_zero_left h)
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let v : EuclideanSpace ℝ (Fin 3) := ‖u‖⁻¹ • u
      have hv_sum : ∑ k : Fin 3, v.ofLp k ^ 2 = 1 := by
        have h1 : ‖v‖ ^ 2 = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
            inv_mul_cancel₀ hu_pos.ne', one_pow]
        rw [bloch_norm_sq_eq_dotProduct] at h1
        simpa [dotProduct, sq] using h1
      have hv_sq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 = 1 := by
        simpa [Fin.sum_univ_three] using hv_sum
      let R : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun i j => 2 * v.ofLp i * v.ofLp j - (if i = j then 1 else 0)
      have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
        refine ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
        · ext i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply,
            Matrix.one_apply]
          have hexpand : ∑ k : Fin 3,
              (2 * v.ofLp k * v.ofLp i - if k = i then 1 else 0) *
                (2 * v.ofLp k * v.ofLp j - if k = j then 1 else 0) =
              4 * v.ofLp i * v.ofLp j * (∑ k : Fin 3, v.ofLp k ^ 2) -
                2 * v.ofLp i * v.ofLp j - 2 * v.ofLp i * v.ofLp j +
                (if i = j then 1 else 0) := by
            have h1 : ∑ k : Fin 3, (2 * v.ofLp k * v.ofLp i) * (if k = j then (1 : ℝ) else 0) =
                2 * v.ofLp j * v.ofLp i := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hkj; simp [hkj]
              · intro h; exact absurd (Finset.mem_univ j) h
            have h2 : ∑ k : Fin 3, (if k = i then (1 : ℝ) else 0) * (2 * v.ofLp k * v.ofLp j) =
                2 * v.ofLp i * v.ofLp j := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hki; simp [hki]
              · intro h; exact absurd (Finset.mem_univ i) h
            have h3 : ∑ k : Fin 3, (if k = i then (1 : ℝ) else 0) * (if k = j then 1 else 0) =
                if i = j then 1 else 0 := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hki; simp [hki]
              · intro h; exact absurd (Finset.mem_univ i) h
            have h4 : ∑ k : Fin 3, (2 * v.ofLp k * v.ofLp i) * (2 * v.ofLp k * v.ofLp j) =
                4 * v.ofLp i * v.ofLp j * (∑ k : Fin 3, v.ofLp k ^ 2) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
            have hsplit : (fun k : Fin 3 =>
                (2 * v.ofLp k * v.ofLp i - if k = i then 1 else 0) *
                  (2 * v.ofLp k * v.ofLp j - if k = j then 1 else 0)) =
                fun k =>
                  ((2 * v.ofLp k * v.ofLp i) * (2 * v.ofLp k * v.ofLp j) -
                    (2 * v.ofLp k * v.ofLp i) * (if k = j then 1 else 0)) -
                  (if k = i then 1 else 0) * (2 * v.ofLp k * v.ofLp j) +
                  (if k = i then 1 else 0) * (if k = j then 1 else 0) := by
              funext k; ring
            rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
              h4, h1, h2, h3]
            ring
          rw [hexpand, hv_sum]; ring
        · change R.det = 1
          rw [Matrix.det_fin_three]
          have h00 : R 0 0 = 2 * v.ofLp 0 * v.ofLp 0 - 1 := by simp [R]
          have h01 : R 0 1 = 2 * v.ofLp 0 * v.ofLp 1 := by simp [R]
          have h02 : R 0 2 = 2 * v.ofLp 0 * v.ofLp 2 := by simp [R]
          have h10 : R 1 0 = 2 * v.ofLp 1 * v.ofLp 0 := by simp [R]
          have h11 : R 1 1 = 2 * v.ofLp 1 * v.ofLp 1 - 1 := by simp [R]
          have h12 : R 1 2 = 2 * v.ofLp 1 * v.ofLp 2 := by simp [R]
          have h20 : R 2 0 = 2 * v.ofLp 2 * v.ofLp 0 := by simp [R]
          have h21 : R 2 1 = 2 * v.ofLp 2 * v.ofLp 1 := by simp [R]
          have h22 : R 2 2 = 2 * v.ofLp 2 * v.ofLp 2 - 1 := by simp [R]
          rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
          linear_combination 2 * hv_sq
      refine ⟨⟨R, hR⟩, ?_⟩
      have hu_sq : ‖u‖ ^ 2 = 2 * (1 + (w : EuclideanSpace ℝ (Fin 3)).ofLp 2) := by
        have h1 : ‖u‖ ^ 2 = ‖(w : EuclideanSpace ℝ (Fin 3))‖ ^ 2 +
            2 * ⟪(w : EuclideanSpace ℝ (Fin 3)), e2⟫_ℝ + ‖e2‖ ^ 2 := by
          dsimp only [u]; rw [norm_add_sq_real]
        have h2 : ⟪(w : EuclideanSpace ℝ (Fin 3)), e2⟫_ℝ =
            (w : EuclideanSpace ℝ (Fin 3)).ofLp 2 := by
          rw [bloch_inner_eq_dotProduct]; simp [e2, dotProduct, Fin.sum_univ_three]
        rw [h1, hw_norm, he2_norm, h2]; ring
      have hv_e2 : 2 * v.ofLp 2 * ‖u‖⁻¹ = 1 := by
        have hv2 : v.ofLp 2 = ‖u‖⁻¹ * ((w : EuclideanSpace ℝ (Fin 3)).ofLp 2 + 1) := by
          simp [v, u, e2]; ring
        rw [hv2]
        field_simp [hu_pos.ne']
        linarith
      ext i
      have hmul : (R *ᵥ e2.ofLp) i = R i 2 := by
        simp [mulVec, dotProduct, e2, Fin.sum_univ_three]
      rw [hmul]
      by_cases hi : i = 2
      · subst hi
        have h2 : R 2 2 = 2 * v.ofLp 2 * v.ofLp 2 - 1 := by simp [R]
        have hv2 : v.ofLp 2 = ‖u‖⁻¹ * ((w : EuclideanSpace ℝ (Fin 3)).ofLp 2 + 1) := by
          simp [v, u, e2]; ring
        rw [h2]
        calc 2 * v.ofLp 2 * v.ofLp 2 - 1
            = 2 * (‖u‖⁻¹ * ((w : EuclideanSpace ℝ (Fin 3)).ofLp 2 + 1)) * v.ofLp 2 - 1 := by
                rw [← hv2]
          _ = (2 * v.ofLp 2 * ‖u‖⁻¹) * ((w : EuclideanSpace ℝ (Fin 3)).ofLp 2 + 1) - 1 := by ring
          _ = (w : EuclideanSpace ℝ (Fin 3)).ofLp 2 := by rw [hv_e2]; ring
      · have hri : R i 2 = 2 * v.ofLp i * v.ofLp 2 := by simp [R, hi]
        have hvi : v.ofLp i = ‖u‖⁻¹ * (w : EuclideanSpace ℝ (Fin 3)).ofLp i := by
          simp [v, u, e2, hi]
        rw [hri, hvi]
        calc 2 * (‖u‖⁻¹ * (w : EuclideanSpace ℝ (Fin 3)).ofLp i) * v.ofLp 2
            = (2 * v.ofLp 2 * ‖u‖⁻¹) * (w : EuclideanSpace ℝ (Fin 3)).ofLp i := by ring
          _ = (w : EuclideanSpace ℝ (Fin 3)).ofLp i := by rw [hv_e2, one_mul]
  obtain ⟨R, hR⟩ := hso3
  obtain ⟨g, hg⟩ := TauCeti.SU2.toSO3_surjective R
  let U : Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.inclusion (fun _ (hA : _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) => hA.1) g
  refine ⟨U, Subtype.ext ?_⟩
  have hrot : TauCeti.pauliRotation U = (R : Matrix (Fin 3) (Fin 3) ℝ) := by
    have := congrArg Subtype.val hg
    simpa [TauCeti.SU2.coe_toSO3, U] using this
  ext i
  change (TauCeti.pauliRotation U *ᵥ Pi.single 2 1) i = (w : EuclideanSpace ℝ (Fin 3)).ofLp i
  rw [hrot]
  exact congrFun hR i

/-- **Haar pushforward onto the Bloch sphere**:
the Bloch vector of `U |0⟩⟨0| U†` for Haar-random `U ∈ U(2)` has the uniform distribution on the
unit sphere `S² ⊂ ℝ³`. -/
theorem map_unitaryBlochVec_haarUnitary2Prob :
    haarUnitary2Prob.map unitaryBlochVec =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  let _ : CompactSpace (Matrix.unitaryGroup (Fin 2) ℂ) :=
    isCompact_iff_compactSpace.mp TauCeti.Matrix.isCompact_unitaryGroup
  let μ := haarUnitary2Prob
  let ν := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have _ : (Measure.haar : Measure (Matrix.unitaryGroup (Fin 2) ℂ)).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure _
  have _ : μ.IsMulRightInvariant := by
    dsimp only [μ, haarUnitary2Prob]
    infer_instance
  ext s hs
  rw [Measure.map_apply continuous_unitaryBlochVec.measurable hs]
  let f : Matrix.unitaryGroup (Fin 2) ℂ →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ≥0∞ :=
    fun U w => s.indicator (fun _ => (1 : ℝ≥0∞)) (rotSphere U w)
  have hf_meas : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hs).comp continuous_rotSphere_uncurry.measurable
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := ν) hf_meas.aemeasurable
  have hlhs : ∫⁻ U, ∫⁻ w, f U w ∂ν ∂μ = ν s := by
    have hinner (U : Matrix.unitaryGroup (Fin 2) ℂ) : ∫⁻ w, f U w ∂ν = ν s := by
      have hmap : ν.map (rotSphere U) = ν := (pauliRotIso U).map_uniformSphereMeasure
      have hcont : Continuous (rotSphere U) :=
        continuous_rotSphere_uncurry.comp (continuous_const.prodMk continuous_id)
      calc ∫⁻ w, s.indicator (fun _ => (1 : ℝ≥0∞)) (rotSphere U w) ∂ν
          = ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) z ∂(ν.map (rotSphere U)) :=
            (MeasureTheory.lintegral_map (measurable_const.indicator hs) hcont.measurable).symm
        _ = ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν := by rw [hmap]
        _ = ν s := by simp [hs]
    simp_rw [hinner]
    simp [μ]
  have hrhs : ∫⁻ w, ∫⁻ U, f U w ∂μ ∂ν = μ (unitaryBlochVec ⁻¹' s) := by
    have hinner (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        ∫⁻ U, f U w ∂μ = μ (unitaryBlochVec ⁻¹' s) := by
      obtain ⟨Uw, hUw⟩ := exists_unitary_rotSphere_north w
      have hrew (U : Matrix.unitaryGroup (Fin 2) ℂ) :
          rotSphere U w = unitaryBlochVec (U * Uw) := by
        rw [← hUw, ← rotSphere_north Uw, ← rotSphere_mul, rotSphere_north]
      simp_rw [f, hrew]
      have hinv := MeasureTheory.lintegral_mul_right_eq_self (μ := μ)
        (fun U => s.indicator (fun _ => (1 : ℝ≥0∞)) (unitaryBlochVec U)) Uw
      rw [hinv]
      have hind : (fun U => s.indicator (fun _ => (1 : ℝ≥0∞)) (unitaryBlochVec U)) =
          (unitaryBlochVec ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext U; by_cases h : unitaryBlochVec U ∈ s <;> simp [h]
      rw [hind, MeasureTheory.lintegral_indicator (continuous_unitaryBlochVec.measurable hs)]
      simp
    simp_rw [hinner]
    simp [ν]
  rw [← hrhs, ← hswap, hlhs]

/-! ### Sphere moments and Lemma 5.1 (`lemma:haar_random_single`) -/

theorem measurable_real_sign : Measurable Real.sign := by
  have h : Real.sign = fun r : ℝ => if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    funext r
    rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · rw [Real.sign_of_neg hlt, ite_eq_left hlt]
    · simp
    · rw [Real.sign_of_pos hgt, ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt]
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

theorem abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt]; norm_num
  · simp
  · rw [Real.sign_of_pos hgt]; norm_num

private theorem real_sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private theorem real_sign_mul_pos {c : ℝ} (hc : 0 < c) (r : ℝ) :
    Real.sign (c * r) = Real.sign r := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hlt), Real.sign_of_neg hlt]
  · simp
  · rw [Real.sign_of_pos (mul_pos hc hgt), Real.sign_of_pos hgt]

/-- First absolute moment of a unit projection on the 2-sphere: `E_{u ∼ S²}[|⟨p, u⟩|] = 1 / 2`. -/
theorem integral_abs_inner_uniformSphere (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      |⟪(p : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 2 := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hfin : Module.finrank ℝ E = 3 := by simp [E]
  have hd : 2 ≤ Module.finrank ℝ E := by omega
  have hp_norm : ‖(p : E)‖ = 1 := by simp
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure hd (p : E)
  rw [hfin, hp_norm] at hmap
  have h31 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [h31, TauCeti.Probability.betaMeasure_one_one] at hmap
  have hmeas_in : Measurable (fun u : Metric.sphere (0 : E) 1 => ⟪(p : E), (u : E)⟫_ℝ) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have h1 : ∫ u : Metric.sphere (0 : E) 1, |⟪(p : E), (u : E)⟫_ℝ|
      ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ y : ℝ, |y| ∂((TauCeti.Probability.uniformSphereMeasure E).map
        (fun u : Metric.sphere (0 : E) 1 => ⟪(p : E), (u : E)⟫_ℝ)) :=
    (MeasureTheory.integral_map hmeas_in.aemeasurable continuous_abs.aestronglyMeasurable).symm
  rw [h1, hmap, MeasureTheory.integral_map (by fun_prop) continuous_abs.aestronglyMeasurable]
  simp only [one_mul]
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [sub_zero, inv_one, one_smul]
  have hcont_abs : Continuous (fun x : ℝ => |-1 + 2 * x|) :=
    continuous_abs.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hint1 : IntervalIntegrable (fun x : ℝ => |-1 + 2 * x|) volume 0 (1 / 2) :=
    hcont_abs.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ => |-1 + 2 * x|) volume (1 / 2) 1 :=
    hcont_abs.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ x in (0 : ℝ)..(1 / 2), |-1 + 2 * x| = 1 / 4 := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / 2), |-1 + 2 * x| = ∫ x in (0 : ℝ)..(1 / 2), (1 - 2 * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      rw [abs_of_nonpos (by linarith [hx.2])]; ring
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * x) x := fun x _ => by
      have h := (hasDerivAt_id x).sub (hasDerivAt_pow 2 x)
      convert h using 1
      · funext t; simp
      · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    norm_num
  have hright : ∫ x in (1 / 2 : ℝ)..1, |-1 + 2 * x| = 1 / 4 := by
    have hcongr : ∫ x in (1 / 2 : ℝ)..1, |-1 + 2 * x| = ∫ x in (1 / 2 : ℝ)..1, (2 * x - 1) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
      rw [abs_of_nonneg (by linarith [hx.1])]; ring
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t ^ 2 - t) (2 * x - 1) x := fun x _ => by
      have h := (hasDerivAt_pow 2 x).sub (hasDerivAt_id x)
      convert h using 1
      · funext t; simp
      · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.mul continuous_id).sub continuous_const).intervalIntegrable _ _)]
    norm_num
  rw [hleft, hright]; norm_num

/-- Second moment of a linear projection on the 2-sphere: `E_{u ∼ S²}[⟨v, u⟩²] = ‖v‖² / 3`. -/
theorem integral_sq_inner_uniformSphere (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = ‖v‖ ^ 2 / 3 := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hfin : Module.finrank ℝ E = 3 := by simp [E]
  have hd : 2 ≤ Module.finrank ℝ E := by omega
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure hd v
  rw [hfin] at hmap
  have h31 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [h31, TauCeti.Probability.betaMeasure_one_one] at hmap
  have hmeas_in : Measurable (fun u : Metric.sphere (0 : E) 1 => ⟪v, (u : E)⟫_ℝ) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have hsq_cont : Continuous (fun y : ℝ => y ^ 2) := continuous_pow 2
  have h1 : ∫ u : Metric.sphere (0 : E) 1, ⟪v, (u : E)⟫_ℝ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ y : ℝ, y ^ 2 ∂((TauCeti.Probability.uniformSphereMeasure E).map
        (fun u : Metric.sphere (0 : E) 1 => ⟪v, (u : E)⟫_ℝ)) :=
    (MeasureTheory.integral_map hmeas_in.aemeasurable hsq_cont.aestronglyMeasurable).symm
  rw [h1, hmap, MeasureTheory.integral_map (by fun_prop) hsq_cont.aestronglyMeasurable]
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [sub_zero, inv_one, one_smul]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => ‖v‖ ^ 2 * (t - 2 * t ^ 2 + (4 / 3 : ℝ) * t ^ 3))
        ((‖v‖ * (-1 + 2 * x)) ^ 2) x := fun x _ => by
    have h1 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul 2)).add
      ((hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ))
    convert h1.const_mul (‖v‖ ^ 2) using 1
    · funext t; simp
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hsq_cont.comp (continuous_const.mul (continuous_const.add
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _)]
  ring

private theorem integral_sign_inner_mul_inner_uniformSphere
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : EuclideanSpace ℝ (Fin 3)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Real.sign ⟪(p : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ *
        ⟪r, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      (1 / 2) * ⟪(p : EuclideanSpace ℝ (Fin 3)), r⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin 3)
  let ν := TauCeti.Probability.uniformSphereMeasure E
  have hp_norm : ‖(p : E)‖ = 1 := by simp
  let c : ℝ := ⟪(p : E), r⟫_ℝ
  let w : E := r - c • (p : E)
  have hpw : ⟪(p : E), w⟫_ℝ = 0 := by
    simp [w, inner_sub_right, inner_smul_right, c]
  have hr_eq : r = c • (p : E) + w := by simp [w]
  have hint (v : E) : Integrable (fun u : Metric.sphere (0 : E) 1 =>
      Real.sign ⟪(p : E), (u : E)⟫_ℝ * ⟪v, (u : E)⟫_ℝ) ν := by
    refine Integrable.of_bound ?_ ‖v‖ (Filter.Eventually.of_forall fun u => ?_)
    · exact ((measurable_real_sign.comp
        (continuous_const.inner continuous_subtype_val).measurable).mul
        (continuous_const.inner continuous_subtype_val).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have hu : ‖(u : E)‖ = 1 := by simp
      have h1 : |Real.sign ⟪(p : E), (u : E)⟫_ℝ| ≤ 1 := abs_real_sign_le_one _
      have h2 : |⟪v, (u : E)⟫_ℝ| ≤ ‖v‖ := by
        simpa [hu] using abs_real_inner_le_norm v (u : E)
      nlinarith [abs_nonneg (Real.sign ⟪(p : E), (u : E)⟫_ℝ), abs_nonneg ⟪v, (u : E)⟫_ℝ]
  have hsplit : (fun u : Metric.sphere (0 : E) 1 =>
      Real.sign ⟪(p : E), (u : E)⟫_ℝ * ⟪r, (u : E)⟫_ℝ) =
      fun u : Metric.sphere (0 : E) 1 =>
        c * (Real.sign ⟪(p : E), (u : E)⟫_ℝ * ⟪(p : E), (u : E)⟫_ℝ) +
          Real.sign ⟪(p : E), (u : E)⟫_ℝ * ⟪w, (u : E)⟫_ℝ := by
    funext u
    conv_lhs => rw [hr_eq]
    rw [inner_add_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    ring
  rw [hsplit, integral_add ((hint (p : E)).const_mul c) (hint w), integral_const_mul]
  have hmain : ∫ u : Metric.sphere (0 : E) 1,
      Real.sign ⟪(p : E), (u : E)⟫_ℝ * ⟪(p : E), (u : E)⟫_ℝ ∂ν = 1 / 2 := by
    simp_rw [real_sign_mul_self]
    exact integral_abs_inner_uniformSphere p
  have horth : ∫ u : Metric.sphere (0 : E) 1,
      Real.sign ⟪(p : E), (u : E)⟫_ℝ * ⟪w, (u : E)⟫_ℝ ∂ν = 0 := by
    by_cases hw : w = 0
    · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let e : E := ‖w‖⁻¹ • w
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
          inv_mul_cancel₀ hw_pos.ne']
      have he_inner : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
      have hpe : ⟪(p : E), e⟫_ℝ = 0 := by simp [e, inner_smul_right, hpw]
      let reflIso : E ≃ₗᵢ[ℝ] E :=
        { toFun := fun x => x - (2 * ⟪e, x⟫_ℝ) • e
          map_add' := fun x y => by simp [inner_add_right, mul_add, add_smul]; abel
          map_smul' := fun a x => by
            simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; ring_nf
          invFun := fun x => x - (2 * ⟪e, x⟫_ℝ) • e
          left_inv := fun x => by
            simp [inner_sub_right, inner_smul_right, he_norm]; module
          right_inv := fun x => by
            simp [inner_sub_right, inner_smul_right, he_norm]; module
          norm_map' := fun x => by
            change ‖x - (2 * ⟪e, x⟫_ℝ) • e‖ = ‖x‖
            have hsq : ‖x - (2 * ⟪e, x⟫_ℝ) • e‖ ^ 2 = ‖x‖ ^ 2 := by
              rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he_norm, mul_one,
                inner_smul_right, real_inner_comm x e, sq_abs]
              ring
            nlinarith [norm_nonneg (x - (2 * ⟪e, x⟫_ℝ) • e), norm_nonneg x] }
      let fs : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
        Subtype.map reflIso (fun x hx => by simpa using hx)
      have hmap : ν.map fs = ν := reflIso.map_uniformSphereMeasure
      have hfs_meas : Measurable fs := reflIso.continuous.measurable.subtype_map _
      have hg_meas : AEStronglyMeasurable (fun u : Metric.sphere (0 : E) 1 =>
          Real.sign ⟪(p : E), (u : E)⟫_ℝ * ⟪w, (u : E)⟫_ℝ) ν :=
        (hint w).aestronglyMeasurable
      have heq : ∫ u, Real.sign ⟪(p : E), (u : E)⟫_ℝ * ⟪w, (u : E)⟫_ℝ ∂ν =
          ∫ u, Real.sign ⟪(p : E), (fs u : E)⟫_ℝ * ⟪w, (fs u : E)⟫_ℝ ∂ν := by
        conv_lhs => rw [← hmap]
        exact MeasureTheory.integral_map hfs_meas.aemeasurable (hmap.symm ▸ hg_meas)
      have hpt (u : Metric.sphere (0 : E) 1) :
          Real.sign ⟪(p : E), (fs u : E)⟫_ℝ * ⟪w, (fs u : E)⟫_ℝ =
            -(Real.sign ⟪(p : E), (u : E)⟫_ℝ * ⟪w, (u : E)⟫_ℝ) := by
        have hp_fix : ⟪(p : E), (fs u : E)⟫_ℝ = ⟪(p : E), (u : E)⟫_ℝ := by
          change ⟪(p : E), (u : E) - (2 * ⟪e, (u : E)⟫_ℝ) • e⟫_ℝ = _
          rw [inner_sub_right, inner_smul_right, hpe, mul_zero, sub_zero]
        have hw_neg : ⟪w, (fs u : E)⟫_ℝ = -⟪w, (u : E)⟫_ℝ := by
          have hw_eq : w = ‖w‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hw_pos.ne']
          have hwe : ⟪w, e⟫_ℝ = ‖w‖ := by
            conv_lhs => rw [hw_eq]
            rw [inner_smul_left, he_inner]; simp
          have heu : ⟪e, (u : E)⟫_ℝ = ‖w‖⁻¹ * ⟪w, (u : E)⟫_ℝ := by
            simp [e, inner_smul_left]
          change ⟪w, (u : E) - (2 * ⟪e, (u : E)⟫_ℝ) • e⟫_ℝ = _
          rw [inner_sub_right, inner_smul_right, hwe, heu]
          field_simp [hw_pos.ne']
          ring
        rw [hp_fix, hw_neg, mul_neg]
      simp_rw [hpt, integral_neg] at heq
      linarith
  rw [hmain, horth, add_zero]
  ring

/-- **Lemma 5.1 (`lemma:haar_random_single`)**:
for any single-qubit pure state `|ψ⟩⟨ψ| = (I + P) / 2` (parameterized by unit Bloch vector
`p ∈ S²` with `P = pauli p`) and any single-qubit density matrix `ρ`,
`E_{U ∼ Haar(U(2))} [sgn(Tr(E |ψ⟩⟨ψ|) - 1/2) (Tr(E ρ) - 1/2)] = (1/4) Tr(P ρ)`. -/
theorem haar_random_single_expect (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (ρ : SingleQubitState) :
    ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
      Real.sign ((unitaryProj U * ofBlochVec (p : EuclideanSpace ℝ (Fin 3))).trace.re - 1 / 2) *
        ((unitaryProj U * ρ.val).trace.re - 1 / 2) ∂haarUnitary2Prob =
      (1 / 4) * (TauCeti.pauli (p : EuclideanSpace ℝ (Fin 3)).ofLp * ρ.val).trace.re := by
  have hρ_eq : ρ.val = ofBlochVec (blochVec ρ.val) :=
    (ofBlochVec_blochVec ρ.prop.posSemidef.isHermitian ρ.prop.trace_eq_one).symm
  have htr_p (U : Matrix.unitaryGroup (Fin 2) ℂ) :
      (unitaryProj U * ofBlochVec (p : EuclideanSpace ℝ (Fin 3))).trace.re - 1 / 2 =
        (1 / 2) * ⟪(p : EuclideanSpace ℝ (Fin 3)),
          (unitaryBlochVec U : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    rw [unitaryProj_eq_ofBlochVec, trace_ofBlochVec_mul_ofBlochVec, real_inner_comm]
    norm_cast; ring
  have htr_ρ (U : Matrix.unitaryGroup (Fin 2) ℂ) :
      (unitaryProj U * ρ.val).trace.re - 1 / 2 =
        (1 / 2) * ⟪blochVec ρ.val, (unitaryBlochVec U : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    conv_lhs => rw [hρ_eq, unitaryProj_eq_ofBlochVec, trace_ofBlochVec_mul_ofBlochVec]
    rw [real_inner_comm]
    norm_cast; ring
  have hrhs : (TauCeti.pauli (p : EuclideanSpace ℝ (Fin 3)).ofLp * ρ.val).trace.re =
      ⟪(p : EuclideanSpace ℝ (Fin 3)), blochVec ρ.val⟫_ℝ := by
    conv_lhs => rw [hρ_eq, trace_pauli_mul_ofBlochVec, Complex.ofReal_re]
  simp_rw [htr_p, htr_ρ, real_sign_mul_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [hrhs]
  have hfun : (fun U : Matrix.unitaryGroup (Fin 2) ℂ =>
      Real.sign ⟪(p : EuclideanSpace ℝ (Fin 3)),
          (unitaryBlochVec U : EuclideanSpace ℝ (Fin 3))⟫_ℝ *
        ((1 / 2) * ⟪blochVec ρ.val, (unitaryBlochVec U : EuclideanSpace ℝ (Fin 3))⟫_ℝ)) =
      fun U => (1 / 2) * (Real.sign ⟪(p : EuclideanSpace ℝ (Fin 3)),
        (unitaryBlochVec U : EuclideanSpace ℝ (Fin 3))⟫_ℝ *
        ⟪blochVec ρ.val, (unitaryBlochVec U : EuclideanSpace ℝ (Fin 3))⟫_ℝ) := by
    funext U; ring
  rw [hfun, integral_const_mul]
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun u => Real.sign ⟪(p : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ *
      ⟪blochVec ρ.val, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ
  have hg_meas : AEStronglyMeasurable g (haarUnitary2Prob.map unitaryBlochVec) :=
    (((measurable_real_sign.comp
      (continuous_const.inner continuous_subtype_val).measurable).mul
      (continuous_const.inner continuous_subtype_val).measurable)).aestronglyMeasurable
  have hpush : ∫ U, g (unitaryBlochVec U) ∂haarUnitary2Prob =
      ∫ u, g u ∂(haarUnitary2Prob.map unitaryBlochVec) :=
    (MeasureTheory.integral_map continuous_unitaryBlochVec.measurable.aemeasurable hg_meas).symm
  change (1 / 2) * ∫ U, g (unitaryBlochVec U) ∂haarUnitary2Prob = _
  rw [hpush, map_unitaryBlochVec_haarUnitary2Prob, integral_sign_inner_mul_inner_uniformSphere]
  ring

/-- **Lemma 5.1 (`lemma:haar_random_single`, ket-bra form)**:
stated directly for any unit state vector `ψ : EuclideanSpace ℂ (Fin 2)` with `‖ψ‖ = 1` and
`P = 2 |ψ⟩⟨ψ| - I`. -/
theorem haar_random_single_pureState_expect (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1)
    (ρ : SingleQubitState) :
    ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
      Real.sign ((unitaryProj U * pureState ψ).trace.re - 1 / 2) *
        ((unitaryProj U * ρ.val).trace.re - 1 / 2) ∂haarUnitary2Prob =
      (1 / 4) * ((2 • pureState ψ - 1) * ρ.val).trace.re := by
  have hdm : IsDensityMatrix (pureState ψ) := isDensityMatrix_pureState hψ
  have hpure_sq : pureState ψ * pureState ψ = pureState ψ := by
    ext a b
    simp only [Matrix.mul_apply, pureState_apply]
    have hnorm : ∑ k : Fin 2, star (ψ.ofLp k) * ψ.ofLp k = 1 := by
      have h1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
      have h2 : (∑ k : Fin 2, star (ψ.ofLp k) * ψ.ofLp k) = (‖ψ‖ ^ 2 : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      rw [h2, h1]; simp
    calc ∑ k : Fin 2, ψ.ofLp a * star (ψ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp b))
        = ψ.ofLp a * (∑ k : Fin 2, star (ψ.ofLp k) * ψ.ofLp k) * star (ψ.ofLp b) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ψ.ofLp a * star (ψ.ofLp b) := by rw [hnorm, mul_one]
  let r := blochVec (pureState ψ)
  have hof : ofBlochVec r = pureState ψ :=
    ofBlochVec_blochVec hdm.posSemidef.isHermitian hdm.trace_eq_one
  have hr_norm : ‖r‖ = 1 := by
    have htr : (pureState ψ * pureState ψ).trace = 1 := by rw [hpure_sq, hdm.trace_eq_one]
    rw [← hof, trace_ofBlochVec_mul_ofBlochVec, real_inner_self_eq_norm_sq] at htr
    have hre := congrArg Complex.re htr
    norm_cast at hre
    nlinarith [norm_nonneg r]
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨r, by rw [Metric.mem_sphere, dist_zero_right]; exact hr_norm⟩
  have hP : TauCeti.pauli (p : EuclideanSpace ℝ (Fin 3)).ofLp = 2 • pureState ψ - 1 := by
    have h2H : ((2 : ℕ) • pureState ψ - 1).IsHermitian := by
      have h2 : ((2 : ℕ) • pureState ψ).IsHermitian := by
        change ((2 : ℕ) • pureState ψ)ᴴ = (2 : ℕ) • pureState ψ
        rw [conjTranspose_nsmul, hdm.posSemidef.isHermitian.eq]
      exact h2.sub isHermitian_one
    have h2tr : ((2 : ℕ) • pureState ψ - 1).trace = 0 := by
      rw [trace_sub, two_smul, trace_add, hdm.trace_eq_one, trace_one]
      norm_num
    exact TauCeti.pauli_pauliCoord h2H h2tr
  have h := haar_random_single_expect p ρ
  have hp_eq : ofBlochVec (p : EuclideanSpace ℝ (Fin 3)) = pureState ψ := hof
  rw [hp_eq, hP] at h
  exact h

end Papers.arxiv_2102_05174
