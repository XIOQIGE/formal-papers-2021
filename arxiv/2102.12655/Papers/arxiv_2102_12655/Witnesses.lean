module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, Elizabeth Crosson, "Spectral
   Analysis of Product Formulas for Quantum Simulation", arXiv:2102.12655,
   https://arxiv.org/abs/2102.12655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12655.PhaseEstimation
public import Papers.arxiv_2102_12655.DigitalAdiabatic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses

This module constructs explicit non-commuting `2 × 2` Pauli Hamiltonian witnesses on `Fin 2`
demonstrating that all main theorem hypotheses in `Papers.«arxiv-2102.12655»` are jointly
inhabited by non-trivial quantum systems (never vacuously satisfied by commuting, zero, or
`Subsingleton` matrices), together with the public counterexample for Formalization Note 2
(`main.tex:623, 636`).

## Main results

* `witness_two_layer_pauli_spectral`: non-commuting two-layer decomposition `H₀ = (Z + X)/2`,
  `H₁ = (Z - X)/2` with `H₀ + H₁ = Z`, `[H₁, H₀] = i Y ≠ 0`, orthogonal unit eigenstates
  `|0⟩, |1⟩` of `Z`, and pure-state density matrix `|0⟩⟨0|`, jointly inhabiting Lemma 2
  (`magnus_effectiveHamiltonian_bounds`), Corollary 1 (`eigenstate_trotter_bounds`), Theorem 1
  (`leakage_rate_bound`), Lemma 3 (`special_perturbation_energy_bound`), Corollary 2
  (`qpe_trotter_scaling`), and Appendix G (`rpe_trotter_prob_bounds`,
  `rpe_trotter_phase_diff_bound`).
* `witness_adiabatic_pauli_path`: `C²`-smooth non-commuting adiabatic path
  `H(s) = (1 - s)(-X) + s(-Z)` and explicit smooth ground-state spectral projector `P(s)` with
  uniform spectral gap `√2 > 0`, jointly inhabiting Lemma 4 (`adiabatic_theorem`) and
  Proposition 1 (`das_trotter_error_adiabatic_bound`).
* `witness_das_pauli_path`: non-commuting adiabatic pair `H_i = -X`, `H_f = -Z` with
  `[H_i, H_f] = -2i Y ≠ 0` jointly inhabiting Proposition 1
  (`dasEffectiveHamiltonian_props_and_derivs`, `das_adiabaticBound_explicit`), the Corollary 3
  disproof (`coro_aqc_optimalTime_violates_step_bound`), and the repaired valid-regime scaling
  (`coro_aqc_valid_regime_optimal`).
* `appendixE_expectation_diff_exceeds_norm`: explicit Hermitian witness (`H = Z`, `ψ₀ = |1⟩`,
  `ψ_perp = |0⟩`) showing `Re ⟨ψ_perp | H | ψ_perp⟩ - Re ⟨ψ₀ | H | ψ₀⟩ = 2 ‖H‖ > ‖H‖`
  (Formalization Note 2, `main.tex:623, 636`).
-/

public section

namespace Papers.arxiv_2102_12655

open scoped Matrix Matrix.Norms.L2Operator ContDiff

section PauliWitnesses

/-- Pauli `X` matrix on `Fin 2` used in concrete non-commuting witness constructions. -/
@[expose] def witnessPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Y` matrix on `Fin 2` used in concrete non-commuting witness constructions. -/
@[expose] def witnessPauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `Z` matrix on `Fin 2` used in concrete non-commuting witness constructions. -/
@[expose] def witnessPauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private lemma isHermitian_pauliX : witnessPauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessPauliX]

private lemma isHermitian_pauliY : witnessPauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessPauliY]

private lemma isHermitian_pauliZ : witnessPauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessPauliZ]

private lemma pauliX_unitary : witnessPauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessPauliX, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliY_unitary : witnessPauliY ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessPauliY, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZ_unitary : witnessPauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessPauliZ, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]

private lemma norm_pauliX : ‖witnessPauliX‖ = 1 := by
  have h1 : ‖witnessPauliX * (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ =
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
    norm_unitary_mul pauliX_unitary 1
  rw [Matrix.mul_one] at h1
  have h1_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have h1_ge : 1 ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
    have hmul := Matrix.l2_opNorm_mulVec (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (EuclideanSpace.single 0 (1 : ℂ))
    have hnorm : ‖(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 := by simp
    have hact : (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin (EuclideanSpace.single 0 1) =
        EuclideanSpace.single 0 1 := by
      ext i
      change ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j *
        (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) j = _
      fin_cases i <;> simp [EuclideanSpace.single, Matrix.one_apply]
    have heq : (EuclideanSpace.equiv (Fin 2) ℂ).symm
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ EuclideanSpace.single 0 (1 : ℂ)) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin (EuclideanSpace.single 0 (1 : ℂ)) := rfl
    rw [heq, hact, hnorm, mul_one] at hmul
    exact hmul
  linarith

private lemma norm_pauliY : ‖witnessPauliY‖ = 1 := by
  have h1 : ‖witnessPauliY * (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ =
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
    norm_unitary_mul pauliY_unitary 1
  have h2 : ‖witnessPauliX * (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ =
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
    norm_unitary_mul pauliX_unitary 1
  rw [Matrix.mul_one] at h1 h2
  linarith [norm_pauliX]

private lemma norm_pauliZ : ‖witnessPauliZ‖ = 1 := by
  have h1 : ‖witnessPauliZ * (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ =
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
    norm_unitary_mul pauliZ_unitary 1
  have h2 : ‖witnessPauliX * (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ =
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
    norm_unitary_mul pauliX_unitary 1
  rw [Matrix.mul_one] at h1 h2
  linarith [norm_pauliX]

private lemma comm_pauliZ_pauliX :
    comm witnessPauliZ witnessPauliX = (2 * Complex.I) • witnessPauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm_eq, witnessPauliZ, witnessPauliX, witnessPauliY] <;>
    ring_nf <;> simp [Complex.I_sq]

private lemma pauliZ_e0 :
    witnessPauliZ.toEuclideanLin (EuclideanSpace.single 0 1) =
      (1 : ℂ) • EuclideanSpace.single 0 1 := by
  ext i
  change ∑ j : Fin 2, witnessPauliZ i j *
    (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) j = _
  fin_cases i <;> simp [witnessPauliZ, EuclideanSpace.single]

private lemma pauliZ_e1 :
    witnessPauliZ.toEuclideanLin (EuclideanSpace.single 1 1) =
      (-1 : ℂ) • EuclideanSpace.single 1 1 := by
  ext i
  change ∑ j : Fin 2, witnessPauliZ i j *
    (EuclideanSpace.single 1 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) j = _
  fin_cases i <;> simp [witnessPauliZ, EuclideanSpace.single]

private lemma hasSpectralGap_pauliZ_e0 :
    HasSpectralGap witnessPauliZ (Cslib.Quantum.pureState (EuclideanSpace.single 0 1)) 2 := by
  refine ⟨by norm_num, ?_⟩
  intro u v E₁ E₂ hu hv hPu hPv hHu hHv
  have hu0 : u = inner ℂ (EuclideanSpace.single 0 (1 : ℂ)) u • EuclideanSpace.single 0 1 := by
    rw [← pureState_toEuclideanLin_apply, hPu]
  have hE1 : E₁ = 1 := by
    have h1 : witnessPauliZ.toEuclideanLin u = (1 : ℂ) • u := by
      conv_lhs => rw [hu0]
      rw [map_smul, pauliZ_e0, smul_comm, ← hu0]
    have h2 : ((E₁ - 1 : ℝ) : ℂ) • u = 0 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, ← hHu, ← h1, sub_self]
    rcases smul_eq_zero.mp h2 with hsc | hvec
    · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc)
    · exact absurd hvec hu
  have hv0 : v 0 = 0 := by
    have h1 : inner ℂ (EuclideanSpace.single 0 (1 : ℂ)) v = 0 := by
      rw [pureState_toEuclideanLin_apply] at hPv
      rcases smul_eq_zero.mp hPv with hsc | hvec
      · exact hsc
      · exfalso
        have h1 : ‖(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 := by simp
        simp [hvec] at h1
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.single, Pi.single_apply] using h1
  have hv1 : v 1 ≠ 0 := by
    intro hv1z
    apply hv
    ext i
    fin_cases i
    · exact hv0
    · exact hv1z
  have hE2 : E₂ = -1 := by
    have hi := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) hHv
    have hi' : (witnessPauliZ *ᵥ v.ofLp) 1 = (E₂ : ℂ) * v 1 := by
      simpa [PiLp.smul_apply, smul_eq_mul] using hi
    simp only [witnessPauliZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, neg_mul,
      one_mul] at hi'
    have hmul : ((E₂ + 1 : ℝ) : ℂ) * v 1 = 0 := by
      push_cast; linear_combination -hi'
    rcases mul_eq_zero.mp hmul with hsc | hvec
    · linarith [Complex.ofReal_eq_zero.mp hsc]
    · exact absurd hvec hv1
  rw [hE1, hE2]
  norm_num

/-- Non-degenerate joint witness on `Fin 2` for Lemma 2 (`magnus_effectiveHamiltonian_bounds`),
Corollary 1 (`eigenstate_trotter_bounds`), Theorem 1 (`leakage_rate_bound`), Lemma 3
(`special_perturbation_energy_bound`), Corollary 2 (`qpe_trotter_scaling`), and Appendix G
(`rpe_trotter_prob_bounds`, `rpe_trotter_phase_diff_bound`): the two-layer decomposition
`H₀ = (Z + X) / 2`, `H₁ = (Z - X) / 2` satisfies `H₀ + H₁ = Z`, `[H₁, H₀] = i Y ≠ 0`,
`⟨0 | V | 0⟩ = 0`, spectral gap `2`, pure density matrix `|0⟩⟨0|`, orthogonal unit eigenstates
`|0⟩` and `|1⟩`, and the small-step condition at `δt = 1 / 100`. -/
theorem witness_two_layer_pauli_spectral :
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![((1 / 2 : ℝ) : ℂ) • (witnessPauliZ + witnessPauliX),
        ((1 / 2 : ℝ) : ℂ) • (witnessPauliZ - witnessPauliX)]
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let ψ₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let δt : ℝ := 1 / 100
    (∀ j, (H j).IsHermitian) ∧
    hamiltonianSum H = witnessPauliZ ∧
    comm (H 1) (H 0) ≠ 0 ∧
    ‖ψ₀‖ = 1 ∧
    ‖ψ₁‖ = 1 ∧
    inner ℂ ψ₀ ψ₁ = 0 ∧
    (hamiltonianSum H).toEuclideanLin ψ₀ = (1 : ℂ) • ψ₀ ∧
    (hamiltonianSum H).toEuclideanLin ψ₁ = (-1 : ℂ) • ψ₁ ∧
    HasSpectralGap (hamiltonianSum H) (Cslib.Quantum.pureState ψ₀) 2 ∧
    Cslib.Quantum.IsDensityMatrix (Cslib.Quantum.pureState ψ₀) ∧
    inner ℂ ψ₀ ((firstOrderPerturb H).toEuclideanLin ψ₀) = 0 ∧
    δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤ 1 / 32 := by
  intro H ψ₀ ψ₁ δt
  have hH0 : (H 0).IsHermitian := by
    change (((1 / 2 : ℝ) : ℂ) • (witnessPauliZ + witnessPauliX)).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      isHermitian_pauliZ.eq, isHermitian_pauliX.eq]
    simp
  have hH1 : (H 1).IsHermitian := by
    change (((1 / 2 : ℝ) : ℂ) • (witnessPauliZ - witnessPauliX)).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      isHermitian_pauliZ.eq, isHermitian_pauliX.eq]
    simp
  have hH_herm : ∀ j : Fin 2, (H j).IsHermitian := fun j => by
    fin_cases j
    · exact hH0
    · exact hH1
  have hsum : hamiltonianSum H = witnessPauliZ := by
    rw [hamiltonianSum_eq, Fin.sum_univ_two]
    change ((1 / 2 : ℝ) : ℂ) • (witnessPauliZ + witnessPauliX) +
      ((1 / 2 : ℝ) : ℂ) • (witnessPauliZ - witnessPauliX) = witnessPauliZ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessPauliZ, witnessPauliX] <;> ring
  have hcomm_eq : comm (H 1) (H 0) = Complex.I • witnessPauliY := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, comm_eq, witnessPauliZ, witnessPauliX, witnessPauliY] <;> ring_nf
  have hcomm_ne : comm (H 1) (H 0) ≠ 0 := by
    rw [hcomm_eq]
    intro h0
    have := congrFun (congrFun h0 0) 1
    simp [witnessPauliY] at this
  have hψ₀_norm : ‖ψ₀‖ = 1 := by simp [ψ₀]
  have hψ₁_norm : ‖ψ₁‖ = 1 := by simp [ψ₁]
  have horth : inner ℂ ψ₀ ψ₁ = 0 := by
    simp [ψ₀, ψ₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single]
  have hψ₀_eig : (hamiltonianSum H).toEuclideanLin ψ₀ = (1 : ℂ) • ψ₀ := by
    rw [hsum]; exact pauliZ_e0
  have hψ₁_eig : (hamiltonianSum H).toEuclideanLin ψ₁ = (-1 : ℂ) • ψ₁ := by
    rw [hsum]; exact pauliZ_e1
  have hgap : HasSpectralGap (hamiltonianSum H) (Cslib.Quantum.pureState ψ₀) 2 := by
    rw [hsum]; exact hasSpectralGap_pauliZ_e0
  have hdm : Cslib.Quantum.IsDensityMatrix (Cslib.Quantum.pureState ψ₀) :=
    Cslib.Quantum.isDensityMatrix_pureState hψ₀_norm
  have hoff : inner ℂ ψ₀ ((firstOrderPerturb H).toEuclideanLin ψ₀) = 0 :=
    inner_firstOrderPerturb_eq_zero_two_layers hH_herm hψ₀_eig
  have hα : alphaParam H = 1 := by
    rw [alphaParam_eq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, lt_self_iff_false, ↓reduceIte, Fin.zero_lt_one,
      not_lt_of_ge (Fin.zero_le 1), add_zero, zero_add, hcomm_eq, norm_smul,
      Complex.norm_I, one_mul, norm_pauliY]
  have hβ_le : betaParam H ≤ 2 := by
    rw [betaParam_eq]
    have hH1_norm : ‖H 1‖ ≤ 1 := by
      change ‖((1 / 2 : ℝ) : ℂ) • (witnessPauliZ - witnessPauliX)‖ ≤ 1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have h1 : ‖witnessPauliZ - witnessPauliX‖ ≤ ‖witnessPauliZ‖ + ‖witnessPauliX‖ :=
        norm_sub_le _ _
      rw [norm_pauliZ, norm_pauliX] at h1
      linarith
    have hcomm_norm : ‖comm (H 1) (H 0)‖ = 1 := by
      rw [hcomm_eq, norm_smul, Complex.norm_I, one_mul, norm_pauliY]
    have hterm_le : ‖comm (H 1) (comm (H 1) (H 0))‖ ≤ 2 := by
      have h1 := norm_comm_le (H 1) (comm (H 1) (H 0))
      rw [hcomm_norm, mul_one] at h1
      linarith
    have hnot10 : ¬((1 : Fin 2) ≤ (0 : Fin 2)) := by decide
    simp only [Fin.sum_univ_two, lt_self_iff_false, Fin.zero_lt_one,
      not_lt_of_ge (Fin.zero_le 1), le_refl, hnot10, Fin.zero_le, false_and, true_and,
      and_true, ↓reduceIte, add_zero, zero_add]
    exact hterm_le
  have hsmall : δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤ 1 / 32 := by
    rw [hsum, norm_pauliZ, hα]
    dsimp only [δt]
    nlinarith [hβ_le]
  exact ⟨hH_herm, hsum, hcomm_ne, hψ₀_norm, hψ₁_norm, horth, hψ₀_eig, hψ₁_eig, hgap, hdm,
    hoff, hsmall⟩

/-- Non-degenerate `C²`-smooth adiabatic path witness on `Fin 2` for Lemma 4 (`adiabatic_theorem`)
and Proposition 1 (`das_trotter_error_adiabatic_bound`): the non-commuting linear interpolation
`H(s) = (1 - s)(-X) + s(-Z)` has explicit `C²`-smooth ground spectral projector
`P(s) = (1 / 2)(I - r(s)⁻¹ H(s))` with `r(s) = √((1 - s)² + s²)` and uniform spectral gap
`√2 > 0` across all `s ∈ ℝ`. -/
theorem witness_adiabatic_pauli_path :
    let H : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      linearAdiabaticPath (-witnessPauliX) (-witnessPauliZ)
    let r : ℝ → ℝ := fun s => Real.sqrt ((1 - s) ^ 2 + s ^ 2)
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s => ((1 / 2 : ℝ) : ℂ) • (1 - (((r s)⁻¹ : ℝ) : ℂ) • H s)
    ContDiff ℝ 2 H ∧
    ContDiff ℝ 2 P ∧
    (∀ s, (H s).IsHermitian) ∧
    (∀ s, IsSpectralProj (H s) (P s)) ∧
    (∀ s, HasSpectralGap (H s) (P s) (Real.sqrt 2)) := by
  intro H r P
  have hr_sq_pos : ∀ s : ℝ, 1 / 2 ≤ (1 - s) ^ 2 + s ^ 2 := fun s => by
    nlinarith [sq_nonneg (s - 1 / 2)]
  have hr_pos : ∀ s : ℝ, 0 < r s := fun s => Real.sqrt_pos.mpr (by linarith [hr_sq_pos s])
  have hr_ge : ∀ s : ℝ, 1 / Real.sqrt 2 ≤ r s := fun s => by
    have h1 : Real.sqrt (1 / 2) ≤ r s := Real.sqrt_le_sqrt (hr_sq_pos s)
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at h1
    exact h1
  have hH_cd : ContDiff ℝ 2 H := by
    have hc1 : ContDiff ℝ 2 (fun s : ℝ => (((1 - s : ℝ) : ℂ) • (-witnessPauliX))) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
    have hc2 : ContDiff ℝ 2 (fun s : ℝ => ((s : ℂ) • (-witnessPauliZ))) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_id).smul contDiff_const
    have heq : H = fun s : ℝ =>
        (((1 - s : ℝ) : ℂ) • (-witnessPauliX)) + ((s : ℂ) • (-witnessPauliZ)) := by
      ext s i j
      exact congrFun (congrFun (linearAdiabaticPath_eq (-witnessPauliX) (-witnessPauliZ) s) i) j
    rw [heq]
    exact hc1.add hc2
  have hr_cd : ContDiff ℝ 2 r := by
    have hpoly : ContDiff ℝ 2 (fun s : ℝ => (1 - s) ^ 2 + s ^ 2) :=
      ((contDiff_const.sub contDiff_id).pow 2).add (contDiff_id.pow 2)
    exact hpoly.sqrt (fun s => by linarith [hr_sq_pos s])
  have hP_cd : ContDiff ℝ 2 P := by
    have hinv : ContDiff ℝ 2 (fun s : ℝ => (r s)⁻¹) := hr_cd.inv (fun s => (hr_pos s).ne')
    have hinvC : ContDiff ℝ 2 (fun s : ℝ => (((r s)⁻¹ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hinv
    have hc : ContDiff ℝ 2 (fun _ : ℝ => ((1 / 2 : ℝ) : ℂ)) := contDiff_const
    exact hc.smul (contDiff_const.sub (hinvC.smul hH_cd))
  have hH_herm : ∀ s : ℝ, (H s).IsHermitian := fun s => by
    have h1 : (-witnessPauliX).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, isHermitian_pauliX.eq]
    have h2 : (-witnessPauliZ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, isHermitian_pauliZ.eq]
    exact isHermitian_linearAdiabaticPath h1 h2 s
  have hH_sq : ∀ s : ℝ, H s * H s = (((r s) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro s
    have hrsq : (r s) ^ 2 = (1 - s) ^ 2 + s ^ 2 := Real.sq_sqrt (by linarith [hr_sq_pos s])
    rw [hrsq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, linearAdiabaticPath_eq, witnessPauliX, witnessPauliZ, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  have hHP : ∀ s : ℝ, H s * P s = ((-(r s) : ℝ) : ℂ) • P s := by
    intro s
    have hne : ((r s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos s).ne'
    dsimp only [P]
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hH_sq s]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hne]
    ring
  have hHQ : ∀ s : ℝ, H s * (1 - P s) = ((r s : ℝ) : ℂ) • (1 - P s) := by
    intro s
    have hne : ((r s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos s).ne'
    dsimp only [P]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, hH_sq s]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    field_simp [hne]
    ring
  have hP_proj : ∀ s : ℝ, IsSpectralProj (H s) (P s) := by
    intro s
    have hne : ((r s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos s).ne'
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp only [P]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, Matrix.conjTranspose_smul, (hH_herm s).eq]
      simp
    · dsimp only [P]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hH_sq s]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
        Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      field_simp [hne]
      ring
    · dsimp only [P]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hgap : ∀ s : ℝ, HasSpectralGap (H s) (P s) (Real.sqrt 2) := by
    intro s
    refine ⟨Real.sqrt_pos.mpr (by norm_num), ?_⟩
    intro u v E₁ E₂ hu hv hPu hPv hHu hHv
    have hE1 : E₁ = -r s := by
      have h1 : (H s).toEuclideanLin u = ((-(r s) : ℝ) : ℂ) • u := by
        calc
          (H s).toEuclideanLin u = (H s).toEuclideanLin ((P s).toEuclideanLin u) := by rw [hPu]
          _ = (H s * P s).toEuclideanLin u := by rw [toEuclideanLin_mul]
          _ = ((-(r s) : ℝ) : ℂ) • (P s).toEuclideanLin u := by rw [hHP s, map_smul]; rfl
          _ = ((-(r s) : ℝ) : ℂ) • u := by rw [hPu]
      have h2 : ((E₁ - (-r s) : ℝ) : ℂ) • u = 0 := by
        rw [Complex.ofReal_sub, sub_smul, ← hHu, ← h1, sub_self]
      rcases smul_eq_zero.mp h2 with hsc | hvec
      · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc)
      · exact absurd hvec hu
    have hE2 : E₂ = r s := by
      have h1v : (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin v = v := by
        ext i
        change ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j * v j = v i
        fin_cases i <;> simp [Matrix.one_apply]
      have hQv : (1 - P s).toEuclideanLin v = v := by
        rw [map_sub, LinearMap.sub_apply, h1v, hPv, sub_zero]
      have h1 : (H s).toEuclideanLin v = ((r s : ℝ) : ℂ) • v := by
        calc
          (H s).toEuclideanLin v = (H s).toEuclideanLin ((1 - P s).toEuclideanLin v) := by
            rw [hQv]
          _ = (H s * (1 - P s)).toEuclideanLin v := by rw [toEuclideanLin_mul]
          _ = ((r s : ℝ) : ℂ) • (1 - P s).toEuclideanLin v := by rw [hHQ s, map_smul]; rfl
          _ = ((r s : ℝ) : ℂ) • v := by rw [hQv]
      have h2 : ((E₂ - r s : ℝ) : ℂ) • v = 0 := by
        rw [Complex.ofReal_sub, sub_smul, ← hHv, ← h1, sub_self]
      rcases smul_eq_zero.mp h2 with hsc | hvec
      · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc)
      · exact absurd hvec hv
    rw [hE1, hE2]
    have habs : |-r s - r s| = 2 * r s := by
      rw [show -r s - r s = -(2 * r s) by ring, abs_neg, abs_of_pos (by linarith [hr_pos s])]
    rw [habs]
    have h2 : Real.sqrt 2 = 2 * (1 / Real.sqrt 2) := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]; linarith
    linarith [hr_ge s]
  exact ⟨hH_cd, hP_cd, hH_herm, hP_proj, hgap⟩

/-- Non-degenerate joint witness on `Fin 2` for Proposition 1
(`dasEffectiveHamiltonian_props_and_derivs`, `das_adiabaticBound_explicit`), the Corollary 3
disproof (`coro_aqc_optimalTime_violates_step_bound`), and the repaired Corollary 3
(`coro_aqc_valid_regime_optimal`): `H_i = -X`, `H_f = -Z`, `M = 100`, `T = 1`, `lam = 1`. -/
theorem witness_das_pauli_path :
    let H_i : Matrix (Fin 2) (Fin 2) ℂ := -witnessPauliX
    let H_f : Matrix (Fin 2) (Fin 2) ℂ := -witnessPauliZ
    let M : ℕ := 100
    let T : ℝ := 1
    let lam : ℝ := 1
    H_i.IsHermitian ∧
    H_f.IsHermitian ∧
    comm H_i H_f ≠ 0 ∧
    lam ≤ ‖H_i - H_f‖ ∧
    (‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * T < (M : ℝ) / 4 ∧
    ¬((‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) *
        (2 * (M : ℝ) * ‖H_i - H_f‖ / (3 * ‖comm H_i H_f‖)) < (M : ℝ) / 4) := by
  intro H_i H_f M T lam
  have hHi : H_i.IsHermitian := by
    change (-witnessPauliX).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, isHermitian_pauliX.eq]
  have hHf : H_f.IsHermitian := by
    change (-witnessPauliZ).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, isHermitian_pauliZ.eq]
  have hcomm_ne : comm H_i H_f ≠ 0 := by
    have heq : comm H_i H_f = (-2 * Complex.I) • witnessPauliY := by
      have h1 : comm (-witnessPauliX) (-witnessPauliZ) = comm witnessPauliX witnessPauliZ := by
        simp [comm_eq]
      change comm (-witnessPauliX) (-witnessPauliZ) = (-2 * Complex.I) • witnessPauliY
      rw [h1, comm_antisymm, comm_pauliZ_pauliX]
      simp [neg_smul, neg_mul]
    rw [heq]
    intro h0
    have := congrFun (congrFun h0 0) 1
    simp [witnessPauliY] at this
  have hD_ge1 : 1 ≤ ‖H_i - H_f‖ := by
    have hmul := Matrix.l2_opNorm_mulVec (H_i - H_f) (EuclideanSpace.single 0 (1 : ℂ))
    have hnorm0 : ‖(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 := by simp
    have hvec_ge : 1 ≤ ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm
        ((H_i - H_f) *ᵥ EuclideanSpace.single 0 (1 : ℂ))‖ := by
      have hsq : 1 ^ 2 ≤ ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm
          ((H_i - H_f) *ᵥ EuclideanSpace.single 0 (1 : ℂ))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [H_i, H_f, witnessPauliX, witnessPauliZ, Fin.sum_univ_two, EuclideanSpace.single]
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℂ).symm
        ((H_i - H_f) *ᵥ EuclideanSpace.single 0 (1 : ℂ)))]
    rw [hnorm0, mul_one] at hmul
    exact hvec_ge.trans hmul
  have hD_le2 : ‖H_i - H_f‖ ≤ 2 := by
    have h1 : ‖H_i - H_f‖ ≤ ‖H_i‖ + ‖H_f‖ := norm_sub_le _ _
    have hn1 : ‖H_i‖ = 1 := by change ‖-witnessPauliX‖ = 1; rw [norm_neg, norm_pauliX]
    have hn2 : ‖H_f‖ = 1 := by change ‖-witnessPauliZ‖ = 1; rw [norm_neg, norm_pauliZ]
    linarith
  have hsmall : (‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * T < (M : ℝ) / 4 := by
    have hn1 : ‖H_i‖ = 1 := by change ‖-witnessPauliX‖ = 1; rw [norm_neg, norm_pauliX]
    rw [hn1]
    dsimp only [M, T]
    norm_num
    linarith
  have hviol :=
    (coro_aqc_optimalTime_violates_step_bound H_i H_f (M := M) (by norm_num) hcomm_ne).2
  exact ⟨hHi, hHf, hcomm_ne, hD_ge1, hsmall, hviol⟩

/-- Counterexample witness for Formalization Note 2 (`main.tex:623, 636`): for the Hermitian
matrix `H = Z` (`‖H‖ = 1`) and orthogonal unit vectors `ψ₀ = |1⟩` and `ψ_perp = |0⟩`,
`Re ⟨ψ_perp | H | ψ_perp⟩ - Re ⟨ψ₀ | H | ψ₀⟩ = 2 = 2 ‖H‖ > ‖H‖`, showing that the intermediate
step bounding this expectation difference by `‖H‖` on `main.tex:623` requires a factor of `2`
(bypassed by our Hellmann–Feynman proof in `linear_perturbation_eigenvalue_second_order`). -/
theorem appendixE_expectation_diff_exceeds_norm :
    let H : Matrix (Fin 2) (Fin 2) ℂ := witnessPauliZ
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let ψ_perp : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    H.IsHermitian ∧
    ‖ψ₀‖ = 1 ∧
    ‖ψ_perp‖ = 1 ∧
    inner ℂ ψ₀ ψ_perp = 0 ∧
    H.toEuclideanLin ψ₀ = (-1 : ℂ) • ψ₀ ∧
    Complex.re (inner ℂ ψ_perp (H.toEuclideanLin ψ_perp)) -
      Complex.re (inner ℂ ψ₀ (H.toEuclideanLin ψ₀)) = 2 * ‖H‖ ∧
    ‖H‖ < Complex.re (inner ℂ ψ_perp (H.toEuclideanLin ψ_perp)) -
      Complex.re (inner ℂ ψ₀ (H.toEuclideanLin ψ₀)) := by
  intro H ψ₀ ψ_perp
  have hnorm0 : ‖ψ₀‖ = 1 := by simp [ψ₀]
  have hnormp : ‖ψ_perp‖ = 1 := by simp [ψ_perp]
  have horth : inner ℂ ψ₀ ψ_perp = 0 := by
    simp [ψ₀, ψ_perp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single]
  have heig0 : H.toEuclideanLin ψ₀ = (-1 : ℂ) • ψ₀ := pauliZ_e1
  have heigp : H.toEuclideanLin ψ_perp = (1 : ℂ) • ψ_perp := pauliZ_e0
  have hre0 : Complex.re (inner ℂ ψ₀ (H.toEuclideanLin ψ₀)) = -1 := by
    rw [heig0, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm0]
    norm_num
  have hrep : Complex.re (inner ℂ ψ_perp (H.toEuclideanLin ψ_perp)) = 1 := by
    rw [heigp, inner_smul_right, inner_self_eq_norm_sq_to_K, hnormp]
    norm_num
  have hnormH : ‖H‖ = 1 := norm_pauliZ
  refine ⟨isHermitian_pauliZ, hnorm0, hnormp, horth, heig0, ?_, ?_⟩
  · rw [hrep, hre0, hnormH]; norm_num
  · rw [hrep, hre0, hnormH]; norm_num

end PauliWitnesses

end Papers.arxiv_2102_12655

end
