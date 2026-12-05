module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Jiang, Xin Wang, "Lower bound for
   the T count via unitary stabilizer nullity", arXiv:2103.09999 (v2),
   https://arxiv.org/abs/2103.09999, DOI: https://doi.org/10.1103/PhysRevApplied.19.034052.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.GateSynthesis
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.GroupTheory.Index

/-!
# State and Unitary Pauli Functions and Stabilizer Nullity

Formalization of Sections 2.2, 2.3, and 3.1 of Jiaqing Jiang and Xin Wang,
"Lower bound for the T count via unitary stabilizer nullity", `arXiv:2103.09999v2`:

1. **State Pauli function** (`statePauliFun`): real-valued Pauli expectation values
   $P_{|\psi\rangle}(\mathbf{u}) = \mathrm{Tr}(|\psi\rangle\langle\psi|\,\sigma_{\mathbf{u}})$,
   inner-product identification, and uniform bound $|P_{|\psi\rangle}(\mathbf{u})| \le 1$ on
   normalized pure states.
2. **Unitary Pauli function** (`unitaryPauliFun`): Pauli transfer matrix entries
   $P_U(\mathbf{u}|\mathbf{v}) = \mathrm{Tr}(\sigma_{\mathbf{u}} U \sigma_{\mathbf{v}}
   U^\dagger) / 2^n$, real-valuedness, Hilbert--Schmidt Pauli expansion
   $U \sigma_{\mathbf{v}} U^\dagger = \sum_{\mathbf{u}} P_U(\mathbf{u}|\mathbf{v})\,
   \sigma_{\mathbf{u}}$, adjoint symmetry $P_{U^\dagger}(\mathbf{v}|\mathbf{u}) =
   P_U(\mathbf{u}|\mathbf{v})$, and column Parseval identity for unitaries.
3. **Subgroup associated with a unitary** (`unitaryPauliSubgroup`): the projective Pauli
   subgroup $\mathcal{P}_U = \pi(U)\mathcal{P}_n\pi(U)^{-1} \cap \mathcal{P}_n \le
   \mathcal{P}_n$.
4. **State and unitary stabilizer nullity** (`statePauliOneCount`, `stateStabilizerNullity`,
   `unitaryPauliOneCount`, `unitaryStabilizerNullity`): $v_s(|\psi\rangle) = n - \log_2
   s(|\psi\rangle)$ and $v(U) = 2n - \log_2 s(U)$.
5. **Basic properties of the unitary Pauli function and integrality of unitary stabilizer
   nullity**:
   - Clifford row and column uniqueness (`clifford_unitaryPauliFun_row_unique`,
     `clifford_unitaryPauliFun_col_unique`);
   - Unitary $\pm 1$ rigidity (`eq_pm_pauliStringMat_of_unitaryPauliFun_eq_pm_one`);
   - Cardinality identity $|\mathcal{P}_U| = |\mathcal{P}_{U^\dagger}| = s(U)$
     (`natCard_unitaryPauliSubgroup_eq_adj`,
     `natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount`);
   - Integrality $v(U) \in \{0, 1, \dots, 2n\}$ (`exists_nat_unitaryStabilizerNullity`) and
     vanishing on Clifford unitaries (`unitaryStabilizerNullity_eq_zero_of_mem_cliffordGroup`).

## Main declarations

- `Papers.arxiv_2103_09999.statePauliFun`,
  `Papers.arxiv_2103_09999.statePauliFun_ofReal_eq_trace`,
  `Papers.arxiv_2103_09999.statePauliFun_eq_re_inner`,
  `Papers.arxiv_2103_09999.abs_statePauliFun_le_one`: state Pauli function and range bound.
- `Papers.arxiv_2103_09999.unitaryPauliFun`,
  `Papers.arxiv_2103_09999.unitaryPauliFun_ofReal_eq`,
  `Papers.arxiv_2103_09999.conj_pauliStringMat_eq_sum_unitaryPauliFun`,
  `Papers.arxiv_2103_09999.unitaryPauliFun_conjTranspose`: unitary Pauli function and expansion.
- `Papers.arxiv_2103_09999.unitaryPauliSubgroup`,
  `Papers.arxiv_2103_09999.mem_unitaryPauliSubgroup_iff`,
  `Papers.arxiv_2103_09999.mem_unitaryPauliSubgroup_iff_conj_mem`: projective Pauli subgroup
  associated with a unitary.
- `Papers.arxiv_2103_09999.statePauliOneCount`,
  `Papers.arxiv_2103_09999.stateStabilizerNullity`,
  `Papers.arxiv_2103_09999.unitaryPauliOneCount`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity`: state and unitary stabilizer nullities.
- `Papers.arxiv_2103_09999.clifford_unitaryPauliFun_row_unique`,
  `Papers.arxiv_2103_09999.clifford_unitaryPauliFun_col_unique`,
  `Papers.arxiv_2103_09999.eq_pm_pauliStringMat_of_unitaryPauliFun_eq_pm_one`,
  `Papers.arxiv_2103_09999.natCard_unitaryPauliSubgroup_eq_adj`,
  `Papers.arxiv_2103_09999.natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount`,
  `Papers.arxiv_2103_09999.exists_nat_unitaryStabilizerNullity`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_eq_zero_of_mem_cliffordGroup`: Section 3.1
  rigidity, subgroup cardinality, and nullity integrality theorems.

## Source correspondence

- `final-version-0202.tex`
  (`arXiv:2103.09999v2`, Sections 2.2, 2.3, 3.1):
  - Section 2.2 (State Pauli function): `statePauliFun`, `statePauliFun_ofReal_eq_trace`,
    `statePauliFun_eq_re_inner`, `abs_statePauliFun_le_one`.
  - Section 2.2 (Unitary Pauli function): `unitaryPauliFun`, `unitaryPauliFun_ofReal_eq`,
    `conj_pauliStringMat_eq_sum_unitaryPauliFun`, `unitaryPauliFun_conjTranspose`.
  - Section 2.2 (Subgroup associated with $U$): `unitaryPauliSubgroup`,
    `mem_unitaryPauliSubgroup_iff`, `mem_unitaryPauliSubgroup_iff_conj_mem`.
  - Section 2.3, ``: `statePauliOneCount`, `stateStabilizerNullity`.
  - Section 2.3, ``: `unitaryPauliOneCount`, `unitaryStabilizerNullity`.
  - Section 3.1, ``: `clifford_unitaryPauliFun_row_unique`,
    `clifford_unitaryPauliFun_col_unique`.
  - Section 3.1, ``: `eq_pm_pauliStringMat_of_unitaryPauliFun_eq_pm_one`.
  - Section 3.1, ``: `natCard_unitaryPauliSubgroup_eq_adj`,
    `natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount`.
  - Section 3.1, ``: `exists_nat_unitaryStabilizerNullity`.

-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix
open PaperLib PaperLib.QuantumInformation

namespace Papers.arxiv_2103_09999

section StatePauliFunction

/-- State Pauli function $P_{|\psi\rangle}(\mathbf{u}) =
\mathrm{Tr}(|\psi\rangle\langle\psi|\,\sigma_{\mathbf{u}})$ for an $n$-qubit pure state `ψ`
and Pauli string index `u : Fin n → Fin 4`. -/
noncomputable def statePauliFun {n : ℕ} (ψ : QubitSpace n) (u : Fin n → Fin 4) : ℝ :=
  ((ketProj ψ * pauliStringMat u).trace).re

/-- Definitional expansion of `statePauliFun`. -/
lemma statePauliFun_def {n : ℕ} (ψ : QubitSpace n) (u : Fin n → Fin 4) :
    statePauliFun ψ u = ((ketProj ψ * pauliStringMat u).trace).re := by rfl

private lemma complex_ofReal_re_eq_of_star_eq {z : ℂ} (hz : star z = z) :
    (z.re : ℂ) = z := by
  have him : z.im = 0 := by
    have h1 := congrArg Complex.im hz
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  exact Complex.ext rfl him.symm

/-- Casting `statePauliFun ψ u` to `ℂ` recovers the full complex trace
`(ketProj ψ * pauliStringMat u).trace`. -/
theorem statePauliFun_ofReal_eq_trace {n : ℕ} (ψ : QubitSpace n) (u : Fin n → Fin 4) :
    (statePauliFun ψ u : ℂ) = (ketProj ψ * pauliStringMat u).trace := by
  rw [statePauliFun_def]
  refine complex_ofReal_re_eq_of_star_eq ?_
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliStringMat_conjTranspose,
    (ketProj_isHermitian ψ).eq, Matrix.trace_mul_comm]

/-- Inner-product expression `statePauliFun ψ u = Re ⟪ψ, σ_u ψ⟫`. -/
theorem statePauliFun_eq_re_inner {n : ℕ} (ψ : QubitSpace n) (u : Fin n → Fin 4) :
    statePauliFun ψ u = (⟪ψ, matAction (pauliStringMat u) ψ⟫_ℂ).re := by
  rw [statePauliFun_def, trace_ketProj_mul]

/-- The state Pauli function at the all-zero Pauli string equals `‖ψ‖ ^ 2`. -/
lemma statePauliFun_zero {n : ℕ} (ψ : QubitSpace n) :
    statePauliFun ψ 0 = ‖ψ‖ ^ 2 := by
  rw [statePauliFun_def, pauliStringMat_zero, Matrix.mul_one, trace_ketProj,
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- For any normalized pure state `ψ`, `statePauliFun ψ 0 = 1`. -/
lemma statePauliFun_zero_of_isNormalizedState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) : statePauliFun ψ 0 = 1 := by
  rw [isNormalizedState_iff] at hψ
  rw [statePauliFun_zero, hψ, one_pow]

/-- Every state Pauli function value of a normalized pure state lies in `[-1, 1]`. -/
theorem abs_statePauliFun_le_one {n : ℕ} {ψ : QubitSpace n} (hψ : IsNormalizedState ψ)
    (u : Fin n → Fin 4) : |statePauliFun ψ u| ≤ 1 := by
  rw [statePauliFun_eq_re_inner]
  have hnorm1 : ‖ψ‖ = 1 := by rwa [isNormalizedState_iff] at hψ
  have hnorm2 : ‖matAction (pauliStringMat u) ψ‖ = 1 := by
    rw [norm_matAction_of_mem_unitaryGroup (pauliStringMat_mem_unitaryGroup u), hnorm1]
  calc
    |(⟪ψ, matAction (pauliStringMat u) ψ⟫_ℂ).re|
        ≤ ‖⟪ψ, matAction (pauliStringMat u) ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ * ‖matAction (pauliStringMat u) ψ‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [hnorm1, hnorm2, mul_one]

end StatePauliFunction

section UnitaryPauliFunction

/-- Unitary Pauli function (Pauli transfer matrix entry)
$P_U(\mathbf{u}|\mathbf{v}) = \mathrm{Tr}(\sigma_{\mathbf{u}} U \sigma_{\mathbf{v}}
U^\dagger) / 2^n$ for an $n$-qubit matrix `U` and Pauli string indices
`u v : Fin n → Fin 4`. -/
noncomputable def unitaryPauliFun {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (u v : Fin n → Fin 4) : ℝ :=
  (((pauliStringMat u * U * pauliStringMat v * Uᴴ).trace) / ((2 : ℂ) ^ n)).re

/-- Definitional expansion of `unitaryPauliFun`. -/
lemma unitaryPauliFun_def {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (u v : Fin n → Fin 4) :
    unitaryPauliFun U u v =
      (((pauliStringMat u * U * pauliStringMat v * Uᴴ).trace) / ((2 : ℂ) ^ n)).re := by rfl

private lemma trace_pauliStringMat_mul_conj_pauli_star_eq {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (u v : Fin n → Fin 4) :
    star (pauliStringMat u * U * pauliStringMat v * Uᴴ).trace =
      (pauliStringMat u * U * pauliStringMat v * Uᴴ).trace := by
  have hM : (U * pauliStringMat v * Uᴴ)ᴴ = U * pauliStringMat v * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      pauliStringMat_conjTranspose, mul_assoc]
  have hprod : pauliStringMat u * U * pauliStringMat v * Uᴴ =
      pauliStringMat u * (U * pauliStringMat v * Uᴴ) := by
    simp only [mul_assoc]
  rw [hprod, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliStringMat_conjTranspose,
    hM, Matrix.trace_mul_comm]

/-- Casting `unitaryPauliFun U u v` to `ℂ` recovers the full complex normalized trace
`(pauliStringMat u * U * pauliStringMat v * Uᴴ).trace / (2 : ℂ) ^ n`. -/
theorem unitaryPauliFun_ofReal_eq {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (u v : Fin n → Fin 4) :
    (unitaryPauliFun U u v : ℂ) =
      (pauliStringMat u * U * pauliStringMat v * Uᴴ).trace / ((2 : ℂ) ^ n) := by
  rw [unitaryPauliFun_def]
  refine complex_ofReal_re_eq_of_star_eq ?_
  rw [star_div₀, star_pow, star_ofNat, trace_pauliStringMat_mul_conj_pauli_star_eq]

/-- Hilbert--Schmidt Pauli expansion of $U \sigma_{\mathbf{v}} U^\dagger$:
`U * pauliStringMat v * Uᴴ = ∑ u, (unitaryPauliFun U u v : ℂ) • pauliStringMat u`. -/
theorem conj_pauliStringMat_eq_sum_unitaryPauliFun {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (v : Fin n → Fin 4) :
    U * pauliStringMat v * Uᴴ =
      ∑ u : Fin n → Fin 4, (unitaryPauliFun U u v : ℂ) • pauliStringMat u := by
  conv_lhs => rw [pauli_hs_expansion (U * pauliStringMat v * Uᴴ)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [smul_smul, unitaryPauliFun_ofReal_eq]
  congr 1
  simp only [inv_pow, div_eq_inv_mul, mul_assoc]

/-- Adjoint transposition identity $P_{U^\dagger}(\mathbf{v}|\mathbf{u}) =
P_U(\mathbf{u}|\mathbf{v})$. -/
theorem unitaryPauliFun_conjTranspose {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (u v : Fin n → Fin 4) :
    unitaryPauliFun Uᴴ v u = unitaryPauliFun U u v := by
  rw [unitaryPauliFun_def, unitaryPauliFun_def, Matrix.conjTranspose_conjTranspose]
  congr 2
  have hcyc : ((pauliStringMat v * Uᴴ) * (pauliStringMat u * U)).trace =
      ((pauliStringMat u * U) * (pauliStringMat v * Uᴴ)).trace :=
    Matrix.trace_mul_comm _ _
  simpa only [mul_assoc] using hcyc

private lemma conj_pauliStringMat_unitary_mul_self {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (v : Fin n → Fin 4) :
    (U.1 * pauliStringMat v * U.1ᴴ) * (U.1 * pauliStringMat v * U.1ᴴ) = 1 := by
  have hu : U.1ᴴ * U.1 = 1 := by
    have h := U.2
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
    exact h
  calc
    (U.1 * pauliStringMat v * U.1ᴴ) * (U.1 * pauliStringMat v * U.1ᴴ)
        = U.1 * (pauliStringMat v * ((U.1ᴴ * U.1) * pauliStringMat v)) * U.1ᴴ := by
          simp only [mul_assoc]
    _ = U.1 * (pauliStringMat v * pauliStringMat v) * U.1ᴴ := by rw [hu, one_mul]
    _ = U.1 * U.1ᴴ := by rw [pauliStringMat_mul_self, mul_one]
    _ = 1 := by
          have h := U.2
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h
          exact h

/-- Column Parseval identity for the unitary Pauli function: for every unitary $U$ and Pauli
string $\mathbf{v}$, $\sum_{\mathbf{u}} P_U(\mathbf{u}|\mathbf{v})^2 = 1$. -/
theorem sum_sq_unitaryPauliFun_col {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (v : Fin n → Fin 4) :
    ∑ u : Fin n → Fin 4, unitaryPauliFun U.1 u v ^ 2 = 1 := by
  have htr : ((U.1 * pauliStringMat v * U.1ᴴ) * (U.1 * pauliStringMat v * U.1ᴴ)).trace =
      (2 : ℂ) ^ n := by
    rw [conj_pauliStringMat_unitary_mul_self, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [conj_pauliStringMat_eq_sum_unitaryPauliFun] at htr
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, trace_pauliStringMat_mul] at htr
  have hsum_c : (∑ u : Fin n → Fin 4,
      (unitaryPauliFun U.1 u v : ℂ) ^ 2) * (2 : ℂ) ^ n = (2 : ℂ) ^ n := by
    rw [Finset.sum_mul]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans htr
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte, sq, mul_assoc]
    · intro w _ hwu
      simp [hwu]
    · intro hmem
      exact absurd (Finset.mem_univ u) hmem
  have h2pow : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hsum_one : (∑ u : Fin n → Fin 4, (unitaryPauliFun U.1 u v : ℂ) ^ 2) = 1 :=
    mul_right_cancel₀ h2pow (hsum_c.trans (one_mul _).symm)
  have hre := congrArg Complex.re hsum_one
  rw [Complex.re_sum] at hre
  simpa [sq] using hre

/-- Every unitary Pauli function value of a unitary operator lies in `[-1, 1]`. -/
theorem abs_unitaryPauliFun_le_one {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (u v : Fin n → Fin 4) :
    |unitaryPauliFun U.1 u v| ≤ 1 := by
  have hle : (fun w ↦ unitaryPauliFun U.1 w v ^ 2) u ≤
      ∑ w : Fin n → Fin 4, unitaryPauliFun U.1 w v ^ 2 :=
    Finset.single_le_sum (f := fun w ↦ unitaryPauliFun U.1 w v ^ 2)
      (fun w _ ↦ sq_nonneg _) (Finset.mem_univ u)
  dsimp only at hle
  rw [sum_sq_unitaryPauliFun_col U v] at hle
  generalize unitaryPauliFun U.1 u v = x at hle ⊢
  nlinarith [abs_nonneg x, sq_abs x]

end UnitaryPauliFunction

section UnitaryPauliSubgroup

/-- Projective Pauli subgroup $\mathcal{P}_U = \pi(U)\mathcal{P}_n\pi(U)^{-1} \cap \mathcal{P}_n
\le \mathcal{P}_n$ associated with an $n$-qubit unitary `U`. -/
@[expose]
noncomputable def unitaryPauliSubgroup {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Subgroup (quotientPauliGroup n) where
  carrier := {q : quotientPauliGroup n | ∃ r : quotientPauliGroup n,
    projectiveUnitaryMk n U * r.1 * (projectiveUnitaryMk n U)⁻¹ = q.1}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro q₁ q₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
    refine ⟨r₁ * r₂, ?_⟩
    change projectiveUnitaryMk n U * (r₁.1 * r₂.1) * (projectiveUnitaryMk n U)⁻¹ = q₁.1 * q₂.1
    rw [← hr₁, ← hr₂]
    group
  inv_mem' := by
    rintro q ⟨r, hr⟩
    refine ⟨r⁻¹, ?_⟩
    change projectiveUnitaryMk n U * r.1⁻¹ * (projectiveUnitaryMk n U)⁻¹ = q.1⁻¹
    rw [← hr]
    group

/-- Membership characterization for `unitaryPauliSubgroup U`. -/
theorem mem_unitaryPauliSubgroup_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (q : quotientPauliGroup n) :
    q ∈ unitaryPauliSubgroup U ↔
      ∃ r : quotientPauliGroup n,
        projectiveUnitaryMk n U * r.1 * (projectiveUnitaryMk n U)⁻¹ = q.1 := by
  rfl

/-- Inverse-conjugation membership characterization for `unitaryPauliSubgroup U`:
`q ∈ unitaryPauliSubgroup U` if and only if $\pi(U)^{-1} q \pi(U) \in \mathcal{P}_n$. -/
theorem mem_unitaryPauliSubgroup_iff_conj_mem {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (q : quotientPauliGroup n) :
    q ∈ unitaryPauliSubgroup U ↔
      (projectiveUnitaryMk n U)⁻¹ * q.1 * projectiveUnitaryMk n U ∈ quotientPauliGroup n := by
  rw [mem_unitaryPauliSubgroup_iff]
  constructor
  · rintro ⟨r, hr⟩
    have hconj : (projectiveUnitaryMk n U)⁻¹ * q.1 * projectiveUnitaryMk n U = r.1 := by
      rw [← hr]
      group
    rw [hconj]
    exact r.2
  · intro hmem
    refine ⟨⟨(projectiveUnitaryMk n U)⁻¹ * q.1 * projectiveUnitaryMk n U, hmem⟩, ?_⟩
    dsimp only
    group

end UnitaryPauliSubgroup

section StabilizerNullity

/-- Number $s(|\psi\rangle) = |\{\mathbf{u} \in \{0,1,2,3\}^n :
P_{|\psi\rangle}(\mathbf{u}) = \pm 1\}|$ of $\pm 1$ entries in the state Pauli function
of `ψ`. -/
noncomputable def statePauliOneCount {n : ℕ} (ψ : QubitSpace n) : ℕ :=
  (Finset.univ.filter fun u : Fin n → Fin 4 ↦
    statePauliFun ψ u = 1 ∨ statePauliFun ψ u = -1).card

/-- Definitional expansion of `statePauliOneCount`. -/
lemma statePauliOneCount_def {n : ℕ} (ψ : QubitSpace n) :
    statePauliOneCount ψ =
      (Finset.univ.filter fun u : Fin n → Fin 4 ↦
        statePauliFun ψ u = 1 ∨ statePauliFun ψ u = -1).card := by rfl

/-- State stabilizer nullity $v_s(|\psi\rangle) = n - \log_2 s(|\psi\rangle)$ of an $n$-qubit
pure state `ψ`. -/
noncomputable def stateStabilizerNullity {n : ℕ} (ψ : QubitSpace n) : ℝ :=
  (n : ℝ) - Real.logb 2 (statePauliOneCount ψ : ℝ)

/-- Definitional expansion of `stateStabilizerNullity`. -/
lemma stateStabilizerNullity_def {n : ℕ} (ψ : QubitSpace n) :
    stateStabilizerNullity ψ = (n : ℝ) - Real.logb 2 (statePauliOneCount ψ : ℝ) := by rfl

/-- Number $s(U) = |\{(\mathbf{u}, \mathbf{v}) \in (\{0,1,2,3\}^n)^2 :
P_U(\mathbf{u}|\mathbf{v}) = \pm 1\}|$ of $\pm 1$ entries in the unitary Pauli function
of `U`. -/
noncomputable def unitaryPauliOneCount {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℕ :=
  (Finset.univ.filter fun p : (Fin n → Fin 4) × (Fin n → Fin 4) ↦
    unitaryPauliFun U p.1 p.2 = 1 ∨ unitaryPauliFun U p.1 p.2 = -1).card

/-- Definitional expansion of `unitaryPauliOneCount`. -/
lemma unitaryPauliOneCount_def {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    unitaryPauliOneCount U =
      (Finset.univ.filter fun p : (Fin n → Fin 4) × (Fin n → Fin 4) ↦
        unitaryPauliFun U p.1 p.2 = 1 ∨ unitaryPauliFun U p.1 p.2 = -1).card := by rfl

/-- Unitary stabilizer nullity $v(U) = 2n - \log_2 s(U)$ of an $n$-qubit matrix `U`. -/
noncomputable def unitaryStabilizerNullity {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  ((2 * n : ℕ) : ℝ) - Real.logb 2 (unitaryPauliOneCount U : ℝ)

/-- Definitional expansion of `unitaryStabilizerNullity`. -/
lemma unitaryStabilizerNullity_def {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    unitaryStabilizerNullity U = ((2 * n : ℕ) : ℝ) - Real.logb 2 (unitaryPauliOneCount U : ℝ) := by
      rfl

end StabilizerNullity

section BasicProperties

private lemma phase_eq_pm_one_of_conj_pauliStringMat {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) {c : ℂ}
    (hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ))
    {u v : Fin n → Fin 4}
    (hconj : U.1 * pauliStringMat v * U.1ᴴ = c • pauliStringMat u) :
    c = 1 ∨ c = -1 := by
  have hH : (U.1 * pauliStringMat v * U.1ᴴ)ᴴ = U.1 * pauliStringMat v * U.1ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      pauliStringMat_conjTranspose, mul_assoc]
  have hstar_mat : star c • pauliStringMat u = c • pauliStringMat u := by
    calc
      star c • pauliStringMat u = (c • pauliStringMat u)ᴴ := by
        rw [Matrix.conjTranspose_smul, pauliStringMat_conjTranspose]
      _ = (U.1 * pauliStringMat v * U.1ᴴ)ᴴ := by rw [hconj]
      _ = U.1 * pauliStringMat v * U.1ᴴ := hH
      _ = c • pauliStringMat u := hconj
  have htr := congrArg (fun M ↦ (pauliStringMat u * M).trace) hstar_mat
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringMat_mul, ↓reduceIte,
    smul_eq_mul] at htr
  have h2pow : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hsc : star c = c := mul_right_cancel₀ h2pow htr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    have him := congrArg Complex.im hsc
    simp only [Complex.star_def, Complex.conj_im, Complex.I_im] at him
    linarith
  · exfalso
    have him := congrArg Complex.im hsc
    simp only [Complex.star_def, Complex.conj_im, Complex.neg_im, Complex.I_im] at him
    linarith

/-- Column uniqueness for the unitary Pauli function of a Clifford unitary: for every
`v : Fin n → Fin 4`, there is a unique `u : Fin n → Fin 4` with
`unitaryPauliFun U.1 u v = ± 1`, and `unitaryPauliFun U.1 u' v = 0` for all `u' ≠ u`. -/
theorem clifford_unitaryPauliFun_col_unique {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ cliffordGroup n)
    (v : Fin n → Fin 4) :
    ∃! u : Fin n → Fin 4,
      (unitaryPauliFun U.1 u v = 1 ∨ unitaryPauliFun U.1 u v = -1) ∧
        ∀ u' : Fin n → Fin 4, u' ≠ u → unitaryPauliFun U.1 u' v = 0 := by
  obtain ⟨c, u, hc, hconj_u⟩ :=
    conj_mem_pauliGroup_of_mem_cliffordGroup hU (pauliStringUnitary_mem_pauliGroup v)
  have hinv : (U⁻¹).1 = U.1ᴴ := by
    change star U.1 = U.1ᴴ
    rw [Matrix.star_eq_conjTranspose]
  have hconj : U.1 * pauliStringMat v * U.1ᴴ = c • pauliStringMat u := by
    have h1 : (U * pauliStringUnitary v * U⁻¹).1 = c • pauliStringMat u := hconj_u
    change U.1 * (pauliStringUnitary v).1 * (U⁻¹).1 = c • pauliStringMat u at h1
    rwa [coe_pauliStringUnitary, hinv] at h1
  have hc_pm : c = 1 ∨ c = -1 := phase_eq_pm_one_of_conj_pauliStringMat U hc hconj
  have heval (u' : Fin n → Fin 4) :
      unitaryPauliFun U.1 u' v = if u' = u then c.re else 0 := by
    have hassoc : pauliStringMat u' * U.1 * pauliStringMat v * U.1ᴴ =
        pauliStringMat u' * (U.1 * pauliStringMat v * U.1ᴴ) := by simp only [mul_assoc]
    rw [unitaryPauliFun_def, hassoc, hconj,
      Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringMat_mul, smul_eq_mul]
    by_cases hu' : u' = u
    · subst hu'
      have h2pow : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      simp [mul_div_cancel_right₀ _ h2pow]
    · simp [hu']
  refine ⟨u, ⟨?_, fun u' hu' ↦ by rw [heval u', ite_eq_right_iff.mpr fun h ↦ absurd h hu']⟩, ?_⟩
  · rw [heval u, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rcases hc_pm with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · rintro u' ⟨hpm, _⟩
    by_contra hu'
    rw [heval u', ite_eq_right_iff.mpr fun h ↦ absurd h hu'] at hpm
    rcases hpm with h1 | h1 <;> norm_num at h1

/-- Row uniqueness for the unitary Pauli function of a Clifford unitary: for every
`u : Fin n → Fin 4`, there is a unique `v : Fin n → Fin 4` with
`unitaryPauliFun U.1 u v = ± 1`, and `unitaryPauliFun U.1 u v' = 0` for all `v' ≠ v`. -/
theorem clifford_unitaryPauliFun_row_unique {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ cliffordGroup n)
    (u : Fin n → Fin 4) :
    ∃! v : Fin n → Fin 4,
      (unitaryPauliFun U.1 u v = 1 ∨ unitaryPauliFun U.1 u v = -1) ∧
        ∀ v' : Fin n → Fin 4, v' ≠ v → unitaryPauliFun U.1 u v' = 0 := by
  have hUinv : U⁻¹ ∈ cliffordGroup n := (cliffordGroup n).inv_mem hU
  have hinv_val : (U⁻¹).1 = U.1ᴴ := by
    change star U.1 = U.1ᴴ
    rw [Matrix.star_eq_conjTranspose]
  have hrel (v : Fin n → Fin 4) : unitaryPauliFun (U⁻¹).1 v u = unitaryPauliFun U.1 u v := by
    rw [hinv_val, unitaryPauliFun_conjTranspose]
  simpa only [hrel] using clifford_unitaryPauliFun_col_unique hUinv u

/-- Rigidity of $\pm 1$ entries in the unitary Pauli function: for any unitary $U$, if
$P_U(\mathbf{u}|\mathbf{v}) = \pm 1$, then $U \sigma_{\mathbf{v}} U^\dagger = \pm
\sigma_{\mathbf{u}}$ and $P_U(\mathbf{u}'|\mathbf{v}) = 0$ for all $\mathbf{u}' \ne
\mathbf{u}$. -/
theorem eq_pm_pauliStringMat_of_unitaryPauliFun_eq_pm_one {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) {u v : Fin n → Fin 4}
    (huv : unitaryPauliFun U.1 u v = 1 ∨ unitaryPauliFun U.1 u v = -1) :
    (U.1 * pauliStringMat v * U.1ᴴ = pauliStringMat u ∨
        U.1 * pauliStringMat v * U.1ᴴ = -pauliStringMat u) ∧
      ∀ u' : Fin n → Fin 4, u' ≠ u → unitaryPauliFun U.1 u' v = 0 := by
  have hsq_u : unitaryPauliFun U.1 u v ^ 2 = 1 := by
    rcases huv with h1 | h1 <;> rw [h1] <;> norm_num
  have hsum := sum_sq_unitaryPauliFun_col U v
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), hsq_u] at hsum
  have herase_zero :
      ∑ w ∈ Finset.univ.erase u, unitaryPauliFun U.1 w v ^ 2 = 0 := by linarith
  have hzero : ∀ w : Fin n → Fin 4, w ≠ u → unitaryPauliFun U.1 w v = 0 := by
    intro w hw
    have hmem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
    have hsq0 : unitaryPauliFun U.1 w v ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg _).mp herase_zero w hmem
    exact sq_eq_zero_iff.mp hsq0
  refine ⟨?_, hzero⟩
  rw [conj_pauliStringMat_eq_sum_unitaryPauliFun, Finset.sum_eq_single u]
  · rcases huv with h1 | h1
    · left
      rw [h1, Complex.ofReal_one, one_smul]
    · right
      rw [h1, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  · intro w _ hw
    rw [hzero w hw, Complex.ofReal_zero, zero_smul]
  · intro hmem
    exact absurd (Finset.mem_univ u) hmem

/-- The projective Pauli subgroup $\mathcal{P}_U$ has the same cardinality as
$\mathcal{P}_{U^\dagger}$. -/
theorem natCard_unitaryPauliSubgroup_eq_adj {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Nat.card (unitaryPauliSubgroup U) = Nat.card (unitaryPauliSubgroup U⁻¹) := by
  let g := projectiveUnitaryMk n U
  have hginv : projectiveUnitaryMk n U⁻¹ = g⁻¹ := map_inv (projectiveUnitaryMk n) U
  let e : unitaryPauliSubgroup U ≃ unitaryPauliSubgroup U⁻¹ :=
    { toFun := fun q ↦
        ⟨⟨g⁻¹ * q.1.1 * g, (mem_unitaryPauliSubgroup_iff_conj_mem U q.1).mp q.2⟩,
          (mem_unitaryPauliSubgroup_iff U⁻¹ _).mpr ⟨q.1, by
            change projectiveUnitaryMk n U⁻¹ * q.1.1 * (projectiveUnitaryMk n U⁻¹)⁻¹ =
              g⁻¹ * q.1.1 * g
            rw [hginv, inv_inv]⟩⟩
      invFun := fun r ↦
        ⟨⟨g * r.1.1 * g⁻¹, by
            have hr := (mem_unitaryPauliSubgroup_iff_conj_mem U⁻¹ r.1).mp r.2
            rwa [hginv, inv_inv] at hr⟩,
          (mem_unitaryPauliSubgroup_iff U _).mpr ⟨r.1, rfl⟩⟩
      left_inv := fun q ↦ Subtype.ext (Subtype.ext (by group))
      right_inv := fun r ↦ Subtype.ext (Subtype.ext (by group)) }
  exact Nat.card_congr e

private lemma projectiveUnitaryMk_conj_pauliStringUnitary_eq_iff {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (u v : Fin n → Fin 4) :
    projectiveUnitaryMk n U * (quotientPauliEquiv n v).1 * (projectiveUnitaryMk n U)⁻¹ =
        (quotientPauliEquiv n u).1 ↔
      unitaryPauliFun U.1 u v = 1 ∨ unitaryPauliFun U.1 u v = -1 := by
  constructor
  · intro hmk
    have hmk' : projectiveUnitaryMk n (U * pauliStringUnitary v * U⁻¹) =
        projectiveUnitaryMk n (pauliStringUnitary u) := by
      rw [map_mul, map_mul, map_inv]
      exact hmk
    rw [projectiveUnitaryMk_def, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq] at hmk'
    obtain ⟨ζ, hζ_norm, hζ_eq⟩ := (mem_center_unitaryGroup_iff_norm _).mp hmk'
    have hH : (U.1 * pauliStringMat v * U.1ᴴ)ᴴ = U.1 * pauliStringMat v * U.1ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        pauliStringMat_conjTranspose, mul_assoc]
    have hinv_conj : ((U * pauliStringUnitary v * U⁻¹)⁻¹).1 =
        U.1 * pauliStringMat v * U.1ᴴ := by
      have hinv_U : (U⁻¹).1 = U.1ᴴ := by
        change star U.1 = U.1ᴴ
        rw [Matrix.star_eq_conjTranspose]
      change star (U.1 * (pauliStringUnitary v).1 * (U⁻¹).1) = _
      rw [Matrix.star_eq_conjTranspose, coe_pauliStringUnitary, hinv_U, hH]
    have hmul : (U.1 * pauliStringMat v * U.1ᴴ) * pauliStringMat u = ζ • 1 := by
      calc
        (U.1 * pauliStringMat v * U.1ᴴ) * pauliStringMat u
            = ((U * pauliStringUnitary v * U⁻¹)⁻¹ * pauliStringUnitary u).1 := by
              rw [← hinv_conj]
              rfl
        _ = ζ • 1 := hζ_eq
    have hconj : U.1 * pauliStringMat v * U.1ᴴ = ζ • pauliStringMat u := by
      calc
        U.1 * pauliStringMat v * U.1ᴴ
            = (U.1 * pauliStringMat v * U.1ᴴ) * (pauliStringMat u * pauliStringMat u) := by
              rw [pauliStringMat_mul_self, mul_one]
        _ = ((U.1 * pauliStringMat v * U.1ᴴ) * pauliStringMat u) * pauliStringMat u := by
              simp only [mul_assoc]
        _ = ζ • pauliStringMat u := by rw [hmul, Matrix.smul_mul, Matrix.one_mul]
    have hstar_mat : star ζ • pauliStringMat u = ζ • pauliStringMat u := by
      calc
        star ζ • pauliStringMat u = (ζ • pauliStringMat u)ᴴ := by
          rw [Matrix.conjTranspose_smul, pauliStringMat_conjTranspose]
        _ = (U.1 * pauliStringMat v * U.1ᴴ)ᴴ := by rw [hconj]
        _ = U.1 * pauliStringMat v * U.1ᴴ := hH
        _ = ζ • pauliStringMat u := hconj
    have htr := congrArg (fun M ↦ (pauliStringMat u * M).trace) hstar_mat
    simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringMat_mul, ↓reduceIte,
      smul_eq_mul] at htr
    have h2pow : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have hsc : star ζ = ζ := mul_right_cancel₀ h2pow htr
    have him : ζ.im = 0 := by
      have h1 := congrArg Complex.im hsc
      simp only [Complex.star_def, Complex.conj_im] at h1
      linarith
    have hre_sq : ζ.re ^ 2 = 1 := by
      have hnsq := congrArg (· ^ 2) hζ_norm
      rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him, mul_zero, add_zero,
        ← sq] at hnsq
      exact hnsq
    have hre_pm : ζ.re = 1 ∨ ζ.re = -1 := by
      have hfac : (ζ.re - 1) * (ζ.re + 1) = 0 := by linear_combination hre_sq
      rcases mul_eq_zero.mp hfac with h1 | h1
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    have hfun_eq : unitaryPauliFun U.1 u v = ζ.re := by
      have hassoc : pauliStringMat u * U.1 * pauliStringMat v * U.1ᴴ =
          pauliStringMat u * (U.1 * pauliStringMat v * U.1ᴴ) := by simp only [mul_assoc]
      rw [unitaryPauliFun_def, hassoc, hconj,
        Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringMat_mul,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul, mul_div_cancel_right₀ _ h2pow]
    rw [hfun_eq]
    exact hre_pm
  · intro huv
    have hconj := (eq_pm_pauliStringMat_of_unitaryPauliFun_eq_pm_one U huv).1
    have hinv_U : (U⁻¹).1 = U.1ᴴ := by
      change star U.1 = U.1ᴴ
      rw [Matrix.star_eq_conjTranspose]
    have hmk' : projectiveUnitaryMk n (U * pauliStringUnitary v * U⁻¹) =
        projectiveUnitaryMk n (pauliStringUnitary u) := by
      rcases hconj with hpos | hneg
      · congr 1
        ext x y
        change (U.1 * (pauliStringUnitary v).1 * (U⁻¹).1) x y = pauliStringMat u x y
        rw [coe_pauliStringUnitary, hinv_U, hpos]
      · rw [projectiveUnitaryMk_def, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq, mem_center_unitaryGroup_iff_norm]
        refine ⟨-1, by norm_num, ?_⟩
        ext x y
        have hinv_elem : ((U * pauliStringUnitary v * U⁻¹)⁻¹).1 =
            (U.1 * pauliStringMat v * U.1ᴴ)ᴴ := by
          change star (U.1 * (pauliStringUnitary v).1 * (U⁻¹).1) = _
          rw [Matrix.star_eq_conjTranspose, coe_pauliStringUnitary, hinv_U]
        change (((U * pauliStringUnitary v * U⁻¹)⁻¹).1 * (pauliStringUnitary u).1) x y =
          ((-1 : ℂ) • (1 : Matrix _ _ ℂ)) x y
        rw [hinv_elem, hneg, Matrix.conjTranspose_neg, pauliStringMat_conjTranspose,
          coe_pauliStringUnitary, neg_mul, pauliStringMat_mul_self, neg_one_smul]
    simpa only [map_mul, map_inv, quotientPauliEquiv_apply] using hmk'

/-- The cardinality of the projective Pauli subgroup $\mathcal{P}_U$ equals $s(U)$, the number
of $\pm 1$ entries in the unitary Pauli function of `U`. -/
theorem natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Nat.card (unitaryPauliSubgroup U) = unitaryPauliOneCount U.1 := by
  let S := Finset.univ.filter fun p : (Fin n → Fin 4) × (Fin n → Fin 4) ↦
    unitaryPauliFun U.1 p.1 p.2 = 1 ∨ unitaryPauliFun U.1 p.1 p.2 = -1
  let e : S ≃ unitaryPauliSubgroup U :=
    { toFun := fun p ↦
        ⟨quotientPauliEquiv n p.1.1,
          (mem_unitaryPauliSubgroup_iff U _).mpr ⟨quotientPauliEquiv n p.1.2,
            (projectiveUnitaryMk_conj_pauliStringUnitary_eq_iff U p.1.1 p.1.2).mpr
              (Finset.mem_filter.mp p.2).2⟩⟩
      invFun := fun q ↦
        let u := (quotientPauliEquiv n).symm q.1
        let r : quotientPauliGroup n :=
          ⟨(projectiveUnitaryMk n U)⁻¹ * q.1.1 * projectiveUnitaryMk n U,
            (mem_unitaryPauliSubgroup_iff_conj_mem U q.1).mp q.2⟩
        let v := (quotientPauliEquiv n).symm r
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (projectiveUnitaryMk_conj_pauliStringUnitary_eq_iff U u v).mp <| by
            have hu : (quotientPauliEquiv n u).1 = q.1.1 :=
              congrArg Subtype.val ((quotientPauliEquiv n).apply_symm_apply q.1)
            have hv : (quotientPauliEquiv n v).1 = r.1 :=
              congrArg Subtype.val ((quotientPauliEquiv n).apply_symm_apply r)
            rw [hu, hv]
            change projectiveUnitaryMk n U *
                ((projectiveUnitaryMk n U)⁻¹ * q.1.1 * projectiveUnitaryMk n U) *
                (projectiveUnitaryMk n U)⁻¹ = q.1.1
            group⟩⟩
      left_inv := fun p ↦ by
        rcases p with ⟨⟨u, v⟩, hp⟩
        have huv : unitaryPauliFun U.1 u v = 1 ∨ unitaryPauliFun U.1 u v = -1 :=
          (Finset.mem_filter.mp hp).2
        have hu : (quotientPauliEquiv n).symm (quotientPauliEquiv n u) = u :=
          (quotientPauliEquiv n).symm_apply_apply u
        set r : quotientPauliGroup n :=
          ⟨(projectiveUnitaryMk n U)⁻¹ * (quotientPauliEquiv n u).1 * projectiveUnitaryMk n U,
            (mem_unitaryPauliSubgroup_iff_conj_mem U (quotientPauliEquiv n u)).mp
              ((mem_unitaryPauliSubgroup_iff U _).mpr ⟨quotientPauliEquiv n v,
                (projectiveUnitaryMk_conj_pauliStringUnitary_eq_iff U u v).mpr huv⟩)⟩
        set v' := (quotientPauliEquiv n).symm r
        have huv' : unitaryPauliFun U.1 u v' = 1 ∨ unitaryPauliFun U.1 u v' = -1 :=
          (projectiveUnitaryMk_conj_pauliStringUnitary_eq_iff U u v').mp <| by
            have hv' : (quotientPauliEquiv n v').1 = r.1 :=
              congrArg Subtype.val ((quotientPauliEquiv n).apply_symm_apply r)
            rw [hv']
            change projectiveUnitaryMk n U *
                ((projectiveUnitaryMk n U)⁻¹ * (quotientPauliEquiv n u).1 *
                  projectiveUnitaryMk n U) *
                (projectiveUnitaryMk n U)⁻¹ = (quotientPauliEquiv n u).1
            group
        have hv_eq : v' = v := by
          have h1 := (eq_pm_pauliStringMat_of_unitaryPauliFun_eq_pm_one U huv).1
          have h2 := (eq_pm_pauliStringMat_of_unitaryPauliFun_eq_pm_one U huv').1
          have hu_inv : U.1ᴴ * U.1 = 1 := by
            have h := U.2
            rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
            exact h
          have hpv : pauliStringMat v = U.1ᴴ * pauliStringMat u * U.1 ∨
              pauliStringMat v = -(U.1ᴴ * pauliStringMat u * U.1) := by
            rcases h1 with hpos | hneg
            · left
              calc
                pauliStringMat v = (U.1ᴴ * U.1) * pauliStringMat v * (U.1ᴴ * U.1) := by
                  rw [hu_inv, one_mul, mul_one]
                _ = U.1ᴴ * (U.1 * pauliStringMat v * U.1ᴴ) * U.1 := by simp only [mul_assoc]
                _ = U.1ᴴ * pauliStringMat u * U.1 := by rw [hpos]
            · right
              calc
                pauliStringMat v = (U.1ᴴ * U.1) * pauliStringMat v * (U.1ᴴ * U.1) := by
                  rw [hu_inv, one_mul, mul_one]
                _ = U.1ᴴ * (U.1 * pauliStringMat v * U.1ᴴ) * U.1 := by simp only [mul_assoc]
                _ = U.1ᴴ * (-pauliStringMat u) * U.1 := by rw [hneg]
                _ = -(U.1ᴴ * pauliStringMat u * U.1) := by simp
          have hpv' : pauliStringMat v' = U.1ᴴ * pauliStringMat u * U.1 ∨
              pauliStringMat v' = -(U.1ᴴ * pauliStringMat u * U.1) := by
            rcases h2 with hpos | hneg
            · left
              calc
                pauliStringMat v' = (U.1ᴴ * U.1) * pauliStringMat v' * (U.1ᴴ * U.1) := by
                  rw [hu_inv, one_mul, mul_one]
                _ = U.1ᴴ * (U.1 * pauliStringMat v' * U.1ᴴ) * U.1 := by simp only [mul_assoc]
                _ = U.1ᴴ * pauliStringMat u * U.1 := by rw [hpos]
            · right
              calc
                pauliStringMat v' = (U.1ᴴ * U.1) * pauliStringMat v' * (U.1ᴴ * U.1) := by
                  rw [hu_inv, one_mul, mul_one]
                _ = U.1ᴴ * (U.1 * pauliStringMat v' * U.1ᴴ) * U.1 := by simp only [mul_assoc]
                _ = U.1ᴴ * (-pauliStringMat u) * U.1 := by rw [hneg]
                _ = -(U.1ᴴ * pauliStringMat u * U.1) := by simp
          have hrel : pauliStringMat v * pauliStringMat v' = 1 ∨
              pauliStringMat v * pauliStringMat v' = -1 := by
            rcases hpv with hA | hA <;> rcases hpv' with hB | hB
            · left
              rw [hB, ← hA, pauliStringMat_mul_self]
            · right
              rw [hB, mul_neg, ← hA, pauliStringMat_mul_self]
            · right
              rw [hA, ← hB, neg_mul, pauliStringMat_mul_self]
            · left
              rw [hB, mul_neg, neg_eq_iff_eq_neg.mp hA.symm, mul_neg, neg_neg,
                pauliStringMat_mul_self]
          by_contra hne
          have htr0 : (pauliStringMat v * pauliStringMat v').trace = 0 := by
            rw [trace_pauliStringMat_mul, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
          have h2pow : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
          rcases hrel with h1 | h1
          · rw [h1, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              Nat.cast_pow, Nat.cast_ofNat] at htr0
            exact h2pow htr0
          · rw [h1, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, neg_eq_zero] at htr0
            exact h2pow htr0
        exact Subtype.ext (Prod.ext hu hv_eq)
      right_inv := fun q ↦ Subtype.ext ((quotientPauliEquiv n).apply_symm_apply q.1) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, unitaryPauliOneCount_def]

/-- Integrality of unitary stabilizer nullity: for every $n$-qubit unitary $U$, there exists
$k \in \{0, 1, \dots, 2n\}$ such that $s(U) = 2^{2n - k}$ and $v(U) = k$. -/
theorem exists_nat_unitaryStabilizerNullity {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ∃ k : ℕ, k ≤ 2 * n ∧ unitaryPauliOneCount U.1 = 2 ^ (2 * n - k) ∧
      unitaryStabilizerNullity U.1 = (k : ℝ) := by
  have hdvd : unitaryPauliOneCount U.1 ∣ 2 ^ (2 * n) := by
    rw [← natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount]
    have hlag := Subgroup.card_subgroup_dvd_card (unitaryPauliSubgroup U)
    rwa [natCard_quotientPauliGroup, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at hlag
  obtain ⟨m, hm, hcount⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  refine ⟨2 * n - m, Nat.sub_le _ _, ?_, ?_⟩
  · rw [Nat.sub_sub_self hm, hcount]
  · rw [unitaryStabilizerNullity_def, hcount, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_sub hm]

/-- Every Clifford unitary $U \in \mathcal{C}_n$ has $s(U) = 4^n$ and vanishing stabilizer
nullity $v(U) = 0$. -/
theorem unitaryStabilizerNullity_eq_zero_of_mem_cliffordGroup {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ cliffordGroup n) :
    unitaryPauliOneCount U.1 = 4 ^ n ∧ unitaryStabilizerNullity U.1 = 0 := by
  have htop : unitaryPauliSubgroup U = ⊤ := by
    rw [eq_top_iff]
    intro q _
    rw [mem_unitaryPauliSubgroup_iff_conj_mem]
    have hUinv : U⁻¹ ∈ cliffordGroup n := (cliffordGroup n).inv_mem hU
    have hconj := (mem_cliffordGroup_iff_projective_conj_mem U⁻¹).mp hUinv q.1 q.2
    simpa [map_inv] using hconj
  have hcount : unitaryPauliOneCount U.1 = 4 ^ n := by
    rw [← natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount, htop,
      Subgroup.card_top, natCard_quotientPauliGroup]
  refine ⟨hcount, ?_⟩
  rw [unitaryStabilizerNullity_def, hcount, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
    Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, sub_self]

end BasicProperties

end Papers.arxiv_2103_09999
