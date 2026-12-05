module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João H. Romeiro, Frederico Brito, "Quantum
   amplitude damping for solving homogeneous linear differential equations: A noninterferometric
   algorithm", arXiv:2111.05646, https://arxiv.org/abs/2111.05646, DOI:
   https://doi.org/10.1103/PhysRevA.107.012431. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05646.Algorithm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Algorithm for Arbitrary Hermitian Matrices

Formalizes Appendix B (`APB`, Eqs. 12–14, lines 409–450) of Romeiro and Brito (`arXiv:2111.05646`):

* `genHamiltonian_isHermitian`, `genHamiltonian_rowSparsity_le`: the shifted-rescaled Hamiltonian
  `((L - 1) / (2 L)) Ā + ((L + 1) / (2 L)) I` is Hermitian and at most `(s + 1)`-sparse when `A`
  is `s`-sparse (line 426).
* `genUnitary_mem_unitaryGroup`, `genUnitary_toEuclideanCLM_eigenvectorBasis`: unitarity of
  `ℳ_{gen}` (Eq. 12) and its eigenphases `φ_i^{gen} = ((L - 1) / (2 L)) (1 - a_i / ‖A‖₂)` lying in
  `[0, (L - 1) / L]` (Fig. 4).
* `genNearestIndex_no_wraparound`: for any nonzero Hermitian matrix `A` and `L ≥ 2`, the nearest
  phase index `⌊((L - 1) / 2)(1 - a_i / ‖A‖₂)⌉` lies in `[0, L - 1]` with zero modular wraparound
  (Eq. 13).
* `gen_exact_phase_algorithm_correct`: exact-phase correctness (`|ψ₃⟩`, `p_S = γ(t)`,
  `|ψ₄⟩ = |0⟩_phase ⊗ |x(t)⟩`, exact reconstruction of `x(t)`) for arbitrary nonzero Hermitian `A`.
* `tendsto_gen_idealized_damping_error_zero`: convergence of the generalized idealized damped state
  as `l → ∞` for arbitrary nonzero Hermitian `A`.
-/

public section

namespace Papers.arxiv_2111_05646

open scoped Kronecker Matrix
open Filter Matrix NormedSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generalized Hamiltonian `((L-1)/(2L)) Ā + ((L+1)/(2L)) I` is Hermitian whenever `A` is. -/
theorem genHamiltonian_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (L : ℕ) :
    (genHamiltonian A L).IsHermitian := by
  rw [genHamiltonian_eq, normalizedMatrix_eq, smul_smul, Matrix.IsHermitian,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hA.eq,
    Matrix.conjTranspose_one]
  congr 1
  · congr 1
    simp
  · congr 1
    simp

/-- **Appendix B sparsity preservation (line 426):** if `A` has row sparsity `s`, then
`genHamiltonian A L` has row sparsity at most `s + 1`. -/
theorem genHamiltonian_rowSparsity_le (A : Matrix ι ι ℂ) (L : ℕ) :
    rowSparsity (genHamiltonian A L) ≤ rowSparsity A + 1 := by
  rw [rowSparsity_le_iff]
  intro i
  have hsub : (Finset.univ.filter fun j : ι ↦ genHamiltonian A L i j ≠ 0) ⊆
      insert i (Finset.univ.filter fun j : ι ↦ A i j ≠ 0) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases hij : j = i
    · left; exact hij
    · right
      refine ⟨Finset.mem_univ j, ?_⟩
      intro hAij
      apply hj.2
      rw [genHamiltonian_eq, normalizedMatrix_eq]
      simp [Matrix.add_apply, Matrix.smul_apply, Ne.symm hij, hAij]
  calc (Finset.univ.filter fun j : ι ↦ genHamiltonian A L i j ≠ 0).card
      ≤ (insert i (Finset.univ.filter fun j : ι ↦ A i j ≠ 0)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun j : ι ↦ A i j ≠ 0).card + 1 := Finset.card_insert_le _ _
    _ ≤ rowSparsity A + 1 := Nat.add_le_add_right (card_row_nonzero_le_rowSparsity A i) 1

/-- **Appendix B Eq. 12:** `genUnitary A L` is unitary for any Hermitian matrix `A`. -/
theorem genUnitary_mem_unitaryGroup {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (L : ℕ) :
    genUnitary A L ∈ Matrix.unitaryGroup ι ℂ := by
  rw [genUnitary_eq]
  have hcoeff : (-2 * (Real.pi : ℂ) * Complex.I) = Complex.I * ((-2 * Real.pi : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcoeff]
  exact exp_I_smul_mem_unitaryGroup (genHamiltonian_isHermitian hA L) (-2 * Real.pi)

/-- **Appendix B eigenphase equation:** `ℳ_{gen} v_i = exp(2πi φ_i^{gen}) v_i` with
`φ_i^{gen} = ((L - 1) / (2 L)) (1 - a_i / ‖A‖₂)`. -/
theorem genUnitary_toEuclideanCLM_eigenvectorBasis {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {L : ℕ} (hL : 1 ≤ L) (i : ι) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (genUnitary A L) (hA.eigenvectorBasis i) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (genPhase hA L i : ℂ)) •
        hA.eigenvectorBasis i := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [genUnitary_eq, genHamiltonian_eq, normalizedMatrix_eq, smul_add, smul_smul, smul_smul,
    smul_smul]
  set α : ℂ := (-2 * (Real.pi : ℂ) * Complex.I) *
    (((((L : ℝ) - 1) / (2 * (L : ℝ)) : ℝ) : ℂ) * ((spectralOpNorm A : ℂ)⁻¹))
  set β : ℂ := (-2 * (Real.pi : ℂ) * Complex.I) *
    ((((L : ℝ) + 1) / (2 * (L : ℝ)) : ℝ) : ℂ)
  have hcomm : Commute (α • A) (β • (1 : Matrix ι ι ℂ)) := by
    change (α • A) * (β • (1 : Matrix ι ι ℂ)) = (β • (1 : Matrix ι ι ℂ)) * (α • A)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, smul_comm]
  have hrew :
      (-2 * (Real.pi : ℂ) * Complex.I *
          ((((L : ℝ) - 1) / (2 * (L : ℝ)) : ℝ) : ℂ) * ((spectralOpNorm A : ℂ)⁻¹)) • A +
        ((-2 * (Real.pi : ℂ) * Complex.I) *
          ((((L : ℝ) + 1) / (2 * (L : ℝ)) : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) =
      α • A + β • (1 : Matrix ι ι ℂ) := by
    simp [α, β, mul_assoc]
  rw [hrew, Matrix.exp_add_of_commute _ _ hcomm, map_mul]
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (exp (α • A))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (exp (β • (1 : Matrix ι ι ℂ))) (hA.eigenvectorBasis i)) = _
  have hexp1 : exp (β • (1 : Matrix ι ι ℂ)) = Complex.exp β • (1 : Matrix ι ι ℂ) := by
    have hdiag : β • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι ↦ β) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hdiag, Matrix.exp_diagonal]
    ext a b
    by_cases hab : a = b <;> simp [hab, Complex.exp_eq_exp_ℂ]
  rw [hexp1, map_smul, map_one, smul_apply, one_apply_eq_self,
    map_smul, exp_smul_toEuclideanCLM_eigenvectorBasis hA α i, smul_smul, ← Complex.exp_add]
  congr 1
  rw [genPhase_eq]
  have harg : β + α * (hA.eigenvalues i : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I *
        ((((L : ℝ) - 1) / (2 * (L : ℝ)) * (1 - hA.eigenvalues i / spectralOpNorm A) : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I := by
    by_cases hAn : spectralOpNorm A = 0
    · simp only [α, β, hAn, Complex.ofReal_zero, _root_.inv_zero, mul_zero, div_zero,
        sub_zero, mul_one]
      push_cast
      field_simp [hLc]
      ring
    · have hAnc : (spectralOpNorm A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAn
      simp only [α, β]
      push_cast
      field_simp [hLc, hAnc]
      ring
  rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- **Appendix B phase range (Fig. 4):** for any nonzero Hermitian matrix `A` and `L ≥ 1`,
`φ_i^{gen} ∈ [0, (L - 1) / L]`. -/
theorem genPhase_mem_Icc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAne : A ≠ 0)
    {L : ℕ} (hL : 1 ≤ L) (i : ι) :
    genPhase hA L i ∈ Set.Icc (0 : ℝ) (((L : ℝ) - 1) / (L : ℝ)) := by
  have hAnorm_pos : 0 < spectralOpNorm A := spectralOpNorm_pos_of_ne_zero hAne
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hfac_nn : 0 ≤ ((L : ℝ) - 1) / (2 * (L : ℝ)) := by positivity
  have hratio_le : hA.eigenvalues i / spectralOpNorm A ≤ 1 :=
    (div_le_one hAnorm_pos).mpr (eigenvalue_le_spectralOpNorm hA i)
  have hratio_ge : -1 ≤ hA.eigenvalues i / spectralOpNorm A := by
    rw [le_div_iff₀ hAnorm_pos]
    linarith [neg_spectralOpNorm_le_eigenvalue hA i]
  rw [genPhase_eq]
  constructor
  · exact mul_nonneg hfac_nn (by linarith)
  · calc ((L : ℝ) - 1) / (2 * (L : ℝ)) * (1 - hA.eigenvalues i / spectralOpNorm A)
        ≤ ((L : ℝ) - 1) / (2 * (L : ℝ)) * 2 := by
          exact mul_le_mul_of_nonneg_left (by linarith) hfac_nn
      _ = ((L : ℝ) - 1) / (L : ℝ) := by field_simp [hLpos.ne']

/-- **Appendix B Eq. 13 (`eq:QPEformgeneralized`, line 428):** for any nonzero Hermitian matrix `A`
and `L ≥ 2`, the nearest-integer phase index drops modular wraparound automatically:
`0 ≤ round (((L - 1) / 2) (1 - a_i / ‖A‖₂)) ≤ L - 1` and
`((nearestPhaseIndex L (genPhase hA L i)).val : ℝ) = round (((L - 1) / 2) (1 - a_i / ‖A‖₂))`. -/
theorem genNearestIndex_no_wraparound {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAne : A ≠ 0)
    {L : ℕ} (hL : 2 ≤ L) (i : ι) :
    have : NeZero L := ⟨by omega⟩
    (0 : ℤ) ≤ round (((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A)) ∧
    round (((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A)) ≤ (L : ℤ) - 1 ∧
    ((nearestPhaseIndex L (genPhase hA L i)).val : ℝ) =
      (round (((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A)) : ℝ) := by
  have : NeZero L := ⟨by omega⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmem := genPhase_mem_Icc hA hAne (by omega : 1 ≤ L) i
  have hprod_eq : (L : ℝ) * genPhase hA L i =
      ((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A) := by
    rw [genPhase_eq]
    field_simp [hLpos.ne']
  have hupper : (L : ℝ) * genPhase hA L i ≤ (L : ℝ) - 1 := by
    have h1 := mul_le_mul_of_nonneg_left hmem.2 hLpos.le
    have h2 : (L : ℝ) * (((L : ℝ) - 1) / (L : ℝ)) = (L : ℝ) - 1 := by
      field_simp [hLpos.ne']
    linarith
  have hlt : (L : ℝ) * genPhase hA L i < (L : ℝ) - 1 / 2 := by linarith
  have hval := nearestPhaseIndex_val_eq_round hmem.1 hlt
  rw [hprod_eq] at hval hupper
  have hnn : (0 : ℤ) ≤ round (((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A)) := by
    by_contra hlt0
    push Not at hlt0
    have hle1 :
        (round (((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A)) : ℝ) ≤ -1 := by
      exact_mod_cast Int.le_sub_one_of_lt hlt0
    have hmul_nn : 0 ≤ ((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A) := by
      rw [← hprod_eq]
      exact mul_nonneg hLpos.le hmem.1
    linarith [(abs_le.mp (abs_sub_round
      (((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A)))).2]
  have hle_Lsub1 :
      round (((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A)) ≤ (L : ℤ) - 1 := by
    by_contra hgt
    push Not at hgt
    have hgeL : (L : ℝ) ≤
        (round (((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A)) : ℝ) := by
      have hgeL' : (L : ℤ) ≤
          round (((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A)) := by omega
      exact_mod_cast hgeL'
    linarith [(abs_le.mp (abs_sub_round
      (((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A)))).1]
  exact ⟨hnn, hle_Lsub1, hval⟩

/-- **Appendix B exact-phase correctness (lines 443–449):**
for an arbitrary nonzero Hermitian matrix `A` and `l ≥ 1`, if every generalized eigenphase
`φ_i^{gen}` is represented exactly by an `l`-bit integer `d i`, then the generalized full circuit
produces `|ψ₃⟩`, `p_S = γ(t)`, `|ψ₄⟩ = |0⟩_phase ⊗ |x(t)⟩`, and reconstructs `x(t)` exactly. -/
theorem gen_exact_phase_algorithm_correct {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAne : A ≠ 0)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) {t : ℝ} (ht : 0 ≤ t) {l : ℕ} (hl : 1 ≤ l)
    (d : ι → ZMod (2 ^ l))
    (hd : ∀ i : ι, ((2 ^ l : ℕ) : ℝ) * genPhase hA (2 ^ l) i = ((d i).val : ℝ)) :
    let U : Matrix.unitaryGroup ι ℂ :=
      ⟨genUnitary A (2 ^ l), genUnitary_mem_unitaryGroup hA (2 ^ l)⟩
    let θ : Fin l → ℝ := fun k ↦ genADAngle (spectralOpNorm A) t l k.val
    let init : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × ι)) :=
      Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (normalizedState x₀))
    let out : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × ι)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ : Matrix _ _ ℂ) init
    dampedPhaseWork U (genDampingOp (spectralOpNorm A) t l) (normalizedState x₀) =
      ∑ i : ι, ((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) •
        (normalizedCoeff hA x₀ i •
          Cslib.Quantum.prodState (Cslib.Quantum.ket (d i)) (hA.eigenvectorBasis i)) ∧
    ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false) out‖ ^ 2 = normFactor hA x₀ t ∧
    Cslib.Quantum.postMeasure (fun _ : Fin l ↦ false) out =
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (targetState hA x₀ t) ∧
    exactSolution A x₀ t =
      ((Real.sqrt (‖Cslib.Quantum.condState (fun _ : Fin l ↦ false) out‖ ^ 2) *
        ‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) • targetState hA x₀ t := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  have hLge2 : 2 ≤ 2 ^ l :=
    le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hl)
  have hLpos : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) := by positivity
  have hLm1_pos : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast hLge2
    linarith
  have hAnorm_pos : 0 < spectralOpNorm A := spectralOpNorm_pos_of_ne_zero hAne
  set U : Matrix.unitaryGroup ι ℂ := ⟨genUnitary A (2 ^ l), genUnitary_mem_unitaryGroup hA (2 ^ l)⟩
  set θ : Fin l → ℝ := fun k ↦ genADAngle (spectralOpNorm A) t l k.val
  set init := Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
    (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (normalizedState x₀))
  set out := Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ : Matrix _ _ ℂ) init
  have hG : ∀ x y : Fin l → Bool,
      tensorKrausE0 θ x y =
        genDampingOp (spectralOpNorm A) t l (bitsEquivZMod l x) (bitsEquivZMod l y) :=
    fun x y ↦ tensorKrausE0_eq_genDampingOp hAnorm_pos.le ht hl x y
  have hU_eig : ∀ i : ι,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix ι ι ℂ) (hA.eigenvectorBasis i) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (genPhase hA (2 ^ l) i : ℂ)) •
          hA.eigenvectorBasis i :=
    fun i ↦ genUnitary_toEuclideanCLM_eigenvectorBasis hA (by omega) i
  have hphase_exact : ∀ i : ι,
      qpePhaseState (2 ^ l) (genPhase hA (2 ^ l) i) = Cslib.Quantum.ket (d i) := fun i ↦
    qpePhaseState_exact ⟨0, by simpa using hd i⟩
  have hexp_eq : ∀ i : ι,
      -2 * spectralOpNorm A * ((d i).val : ℝ) * t / (((2 ^ l : ℕ) : ℝ) - 1) =
        -(spectralOpNorm A - hA.eigenvalues i) * t := by
    intro i
    have hdi := hd i
    rw [genPhase_eq] at hdi
    rw [← hdi]
    field_simp [hLpos.ne', hLm1_pos.ne', hAnorm_pos.ne']
  have hqpe_gen :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (qpeUnitary U l : Matrix _ _ ℂ)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (normalizedState x₀)) =
      ∑ i : ι, normalizedCoeff hA x₀ i •
        Cslib.Quantum.prodState (qpePhaseState (2 ^ l) (genPhase hA (2 ^ l) i))
          (hA.eigenvectorBasis i) := by
    rw [normalizedState_eq_sum_eigenbasis hA x₀, prodState_sum_right, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    exact congrArg (normalizedCoeff hA x₀ i • ·) (qpeUnitary_apply_eigenstate U l (hU_eig i))
  -- Part 1
  have h1 : dampedPhaseWork U (genDampingOp (spectralOpNorm A) t l) (normalizedState x₀) =
      ∑ i : ι, ((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) •
        (normalizedCoeff hA x₀ i •
          Cslib.Quantum.prodState (Cslib.Quantum.ket (d i)) (hA.eigenvectorBasis i)) := by
    rw [dampedPhaseWork_eq, hqpe_gen, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hphase_exact i, genDampingOp_eq_diagonal, diagonal_kronecker_one_prodState]
    have hdiag_ket : (WithLp.toLp 2 fun j : ZMod (2 ^ l) ↦
        (Real.exp (-2 * spectralOpNorm A * (j.val : ℝ) * t / (((2 ^ l : ℕ) : ℝ) - 1)) : ℂ) *
          (Cslib.Quantum.ket (d i)).ofLp j) =
        ((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) •
          Cslib.Quantum.ket (d i) := by
      apply PiLp.ext
      intro j
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
      by_cases hjd : j = d i
      · subst hjd
        simp only [↓reduceIte, mul_one]
        rw [hexp_eq i]
      · simp [hjd]
    rw [hdiag_ket, Cslib.Quantum.prodState_smul_left, smul_comm]
  -- Part 2
  have h2 : ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false) out‖ ^ 2 = normFactor hA x₀ t := by
    have hprob := fullCircuitUnitary_successProb_eq U θ (genDampingOp (spectralOpNorm A) t l) hG
      (normalizedState x₀)
    change ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false) out‖ ^ 2 = normFactor hA x₀ t
    rw [hprob, genDampingOp_eq_diagonal,
      norm_sq_dampedPhaseWork_eq_sum hA U (genPhase hA (2 ^ l)) hU_eig l _ (normalizedState x₀),
      normFactor_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hamp : ∀ j : ZMod (2 ^ l),
        qpeAmp (2 ^ l) (genPhase hA (2 ^ l) i) j = if j = d i then 1 else 0 := by
      intro j
      have h := congrArg (fun v : EuclideanSpace ℂ (ZMod (2 ^ l)) ↦ v.ofLp j) (hphase_exact i)
      simpa [Cslib.Quantum.ket_apply] using h
    rw [Finset.sum_eq_single (d i)]
    · simp only [hamp (d i), ↓reduceIte, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      rw [eigenCoeff_normalizedState, hexp_eq i]
      congr 2
      ring
    · intro j _ hj; simp [hamp j, hj]
    · intro h; exact absurd (Finset.mem_univ (d i)) h
  -- Part 3
  have h3 : Cslib.Quantum.postMeasure (fun _ : Fin l ↦ false) out =
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (targetState hA x₀ t) := by
    rw [Cslib.Quantum.postMeasure_def]
    have hcond : Cslib.Quantum.condState (fun _ : Fin l ↦ false) out =
        unnormalizedCircuitOutput U (genDampingOp (spectralOpNorm A) t l) (normalizedState x₀) :=
      fullCircuitUnitary_condState_zero U θ (genDampingOp (spectralOpNorm A) t l) hG
        (normalizedState x₀)
    have hnorm_cond : ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false) out‖ =
        Real.sqrt (normFactor hA x₀ t) := by
      rw [← Real.sqrt_sq (norm_nonneg _), h2]
    rw [hnorm_cond, hcond, unnormalizedCircuitOutput_eq, h1, map_sum, targetState_eq,
      prodState_smul_right, prodState_sum_right, Complex.ofReal_inv]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, prodState_smul_right]
    have hqpe_inv :
        Matrix.toEuclideanCLM (𝕜 := ℂ) (star (qpeUnitary U l) : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (d i)) (hA.eigenvectorBasis i)) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (hA.eigenvectorBasis i) := by
      have hfwd := qpeUnitary_apply_eigenstate U l (hU_eig i)
      rw [hphase_exact i] at hfwd
      rw [← hfwd, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        Unitary.coe_star_mul_self, map_one]
      rfl
    rw [hqpe_inv]
  -- Part 4
  have h4 : exactSolution A x₀ t =
      ((Real.sqrt (‖Cslib.Quantum.condState (fun _ : Fin l ↦ false) out‖ ^ 2) *
        ‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) • targetState hA x₀ t := by
    rw [h2]
    exact exactSolution_eq_scale_targetState hA hx₀ t
  exact ⟨h1, h2, h3, h4⟩

/-- Idealized QPE state for the generalized Hermitian formulation (Appendix B, Eq. 13). -/
noncomputable def genIdealizedQPEState {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (l : ℕ) : EuclideanSpace ℂ (ZMod (2 ^ l) × ι) :=
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  ∑ i : ι, normalizedCoeff hA x₀ i •
    Cslib.Quantum.prodState
      (Cslib.Quantum.ket (nearestPhaseIndex (2 ^ l) (genPhase hA (2 ^ l) i)))
      (hA.eigenvectorBasis i)

/-- **Appendix B convergence:** for any nonzero Hermitian matrix `A`, the discrepancy between
`(G₀^{gen} ⊗ I) |ψ₂^{gen,id}⟩` and the exact-exponent state tends to `0` as `l → ∞`. -/
theorem tendsto_gen_idealized_damping_error_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hAne : A ≠ 0) (x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    Tendsto (fun l : ℕ ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (genDampingOp (spectralOpNorm A) t l ⊗ₖ (1 : Matrix ι ι ℂ))
          (genIdealizedQPEState hA x₀ l) -
        ∑ i : ι,
          (((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) *
            normalizedCoeff hA x₀ i) •
            Cslib.Quantum.prodState
              (Cslib.Quantum.ket (nearestPhaseIndex (2 ^ l) (genPhase hA (2 ^ l) i)))
              (hA.eigenvectorBasis i)‖) atTop (𝓝 0) := by
  have hAnorm_pos : 0 < spectralOpNorm A := spectralOpNorm_pos_of_ne_zero hAne
  let modeErr : ι → ℕ → ℝ := fun i l ↦
    |Real.exp (-2 * spectralOpNorm A *
        ((nearestPhaseIndex (2 ^ l) (genPhase hA (2 ^ l) i)).val : ℝ) * t /
          (((2 ^ l : ℕ) : ℝ) - 1)) -
      Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t)| * ‖normalizedCoeff hA x₀ i‖
  have hbound : ∀ l : ℕ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (genDampingOp (spectralOpNorm A) t l ⊗ₖ (1 : Matrix ι ι ℂ))
          (genIdealizedQPEState hA x₀ l) -
        ∑ i : ι,
          (((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) *
            normalizedCoeff hA x₀ i) •
            Cslib.Quantum.prodState
              (Cslib.Quantum.ket (nearestPhaseIndex (2 ^ l) (genPhase hA (2 ^ l) i)))
              (hA.eigenvectorBasis i)‖ ≤
        ∑ i : ι, modeErr i l := by
    intro l
    have : NeZero (2 ^ l) := ⟨by positivity⟩
    have hact :
        Matrix.toEuclideanCLM (𝕜 := ℂ) (genDampingOp (spectralOpNorm A) t l ⊗ₖ (1 : Matrix ι ι ℂ))
          (genIdealizedQPEState hA x₀ l) =
        ∑ i : ι,
          (((Real.exp (-2 * spectralOpNorm A *
              ((nearestPhaseIndex (2 ^ l) (genPhase hA (2 ^ l) i)).val : ℝ) * t /
                (((2 ^ l : ℕ) : ℝ) - 1)) : ℝ) : ℂ) * normalizedCoeff hA x₀ i) •
            Cslib.Quantum.prodState
              (Cslib.Quantum.ket (nearestPhaseIndex (2 ^ l) (genPhase hA (2 ^ l) i)))
              (hA.eigenvectorBasis i) := by
      rw [genIdealizedQPEState, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, genDampingOp_eq_diagonal, diagonal_kronecker_one_prodState]
      set di := nearestPhaseIndex (2 ^ l) (genPhase hA (2 ^ l) i)
      have hket : (WithLp.toLp 2 fun j : ZMod (2 ^ l) ↦
          (Real.exp (-2 * spectralOpNorm A * (j.val : ℝ) * t / (((2 ^ l : ℕ) : ℝ) - 1)) : ℂ) *
            (Cslib.Quantum.ket di).ofLp j) =
          ((Real.exp (-2 * spectralOpNorm A * (di.val : ℝ) * t /
              (((2 ^ l : ℕ) : ℝ) - 1)) : ℝ) : ℂ) • Cslib.Quantum.ket di := by
        apply PiLp.ext
        intro j
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
        by_cases hjd : j = di
        · subst hjd; simp
        · simp [hjd]
      rw [hket, Cslib.Quantum.prodState_smul_left, smul_smul, mul_comm]
    rw [hact, ← Finset.sum_sub_distrib]
    calc ‖∑ i : ι, _‖
        ≤ ∑ i : ι, ‖_‖ := norm_sum_le _ _
      _ = ∑ i : ι, modeErr i l := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← sub_smul, ← sub_mul, norm_smul, Cslib.Quantum.norm_prodState,
            Cslib.Quantum.norm_ket, hA.eigenvectorBasis.orthonormal.1 i, mul_one, mul_one,
            norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hmode_tendsto : ∀ i : ι, Tendsto (modeErr i) atTop (𝓝 0) := by
    intro i
    have hratio : Tendsto (fun l : ℕ ↦
        2 * ((nearestPhaseIndex (2 ^ l) (genPhase hA (2 ^ l) i)).val : ℝ) /
          (((2 ^ l : ℕ) : ℝ) - 1)) atTop (𝓝 (1 - hA.eigenvalues i / spectralOpNorm A)) := by
      have hinv : Tendsto (fun l : ℕ ↦ (1 : ℝ) / (((2 ^ l : ℕ) : ℝ) - 1)) atTop (𝓝 0) := by
        have hpow : Tendsto (fun l : ℕ ↦ ((2 ^ l : ℕ) : ℝ)) atTop atTop := by
          simpa using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
        have hsub : Tendsto (fun l : ℕ ↦ ((2 ^ l : ℕ) : ℝ) - 1) atTop atTop :=
          hpow.atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hsub
      rw [Metric.tendsto_atTop] at hinv ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hinv ε hε
      refine ⟨max N 1, fun l hl ↦ ?_⟩
      have hl1 : 1 ≤ l := le_trans (le_max_right _ _) hl
      have hLge2 : 2 ≤ 2 ^ l :=
        le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hl1)
      have hLm1_pos : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast hLge2
        linarith
      have hnw := (genNearestIndex_no_wraparound hA hAne hLge2 i).2.2
      rw [Real.dist_eq, hnw]
      set target : ℝ := 1 - hA.eigenvalues i / spectralOpNorm A
      have hround_err : |(round ((((2 ^ l : ℕ) : ℝ) - 1) / 2 * target) : ℝ) -
          (((2 ^ l : ℕ) : ℝ) - 1) / 2 * target| ≤ 1 / 2 := by
        rw [abs_sub_comm]
        exact abs_sub_round _
      have hrew : 2 * (round ((((2 ^ l : ℕ) : ℝ) - 1) / 2 * target) : ℝ) /
            (((2 ^ l : ℕ) : ℝ) - 1) - target =
          2 * ((round ((((2 ^ l : ℕ) : ℝ) - 1) / 2 * target) : ℝ) -
            (((2 ^ l : ℕ) : ℝ) - 1) / 2 * target) / (((2 ^ l : ℕ) : ℝ) - 1) := by
        field_simp [hLm1_pos.ne']
      rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hLm1_pos]
      have hbd : 2 * |(round ((((2 ^ l : ℕ) : ℝ) - 1) / 2 * target) : ℝ) -
            (((2 ^ l : ℕ) : ℝ) - 1) / 2 * target| / (((2 ^ l : ℕ) : ℝ) - 1) ≤
          1 / (((2 ^ l : ℕ) : ℝ) - 1) := by
        rw [div_le_div_iff_of_pos_right hLm1_pos]
        linarith
      have hε' := hN l (le_trans (le_max_left _ _) hl)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hε'
      exact lt_of_le_of_lt hbd hε'
    have hexp_lim : Tendsto (fun l : ℕ ↦
        Real.exp (-2 * spectralOpNorm A *
          ((nearestPhaseIndex (2 ^ l) (genPhase hA (2 ^ l) i)).val : ℝ) * t /
            (((2 ^ l : ℕ) : ℝ) - 1)))
        atTop (𝓝 (Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t))) := by
      have hmul := hratio.const_mul (-spectralOpNorm A * t)
      have htarget : -spectralOpNorm A * t * (1 - hA.eigenvalues i / spectralOpNorm A) =
          -(spectralOpNorm A - hA.eigenvalues i) * t := by
        field_simp [hAnorm_pos.ne']
      rw [htarget] at hmul
      refine (Real.continuous_exp.continuousAt.tendsto.comp hmul).congr fun l ↦ ?_
      simp only [Function.comp_apply]
      congr 1
      ring
    have hdiff : Tendsto (fun l : ℕ ↦
        |Real.exp (-2 * spectralOpNorm A *
            ((nearestPhaseIndex (2 ^ l) (genPhase hA (2 ^ l) i)).val : ℝ) * t /
              (((2 ^ l : ℕ) : ℝ) - 1)) -
          Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t)|) atTop (𝓝 0) := by
      have h :=
        (hexp_lim.sub_const (Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t))).abs
      simpa using h
    simpa [modeErr] using hdiff.mul_const ‖normalizedCoeff hA x₀ i‖
  have hsum_tendsto : ∀ s : Finset ι, Tendsto (fun l : ℕ ↦ ∑ i ∈ s, modeErr i l) atTop (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hadd := (hmode_tendsto a).add ih
      simp only [add_zero] at hadd
      refine hadd.congr fun l ↦ (Finset.sum_insert ha).symm
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (hsum_tendsto Finset.univ)

end Papers.arxiv_2111_05646

end
