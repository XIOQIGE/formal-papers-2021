module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Miguel Arrazola, Olivia Di Matteo,
   Nicolás Quesada, Soran Jahangiri, Alain Delgado, Nathan Killoran, "Universal quantum circuits
   for quantum chemistry", arXiv:2106.13839, https://arxiv.org/abs/2106.13839, DOI:
   https://doi.org/10.22331/q-2022-06-20-742. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Clifford
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Particle-conserving unitaries, ladder operators, and fixed-particle subspaces

This module formalizes Section 2.1 ("Particle-conserving unitaries") and the spin-conservation
remark of Section 2.2 of Arrazola et al., *Universal quantum circuits for quantum chemistry*
(`arXiv:2106.13839`).

## Main definitions

* `Papers.arxiv_2106_13839.hammingWeight`: the Hamming weight (particle number) of an `n`-qubit
  computational basis string `x : Fin n → Bool`.
* `Papers.arxiv_2106_13839.refState`: the reference basis state `|1^k 0^{n-k}⟩`.
* `Papers.arxiv_2106_13839.sigmaDag`, `Papers.arxiv_2106_13839.sigma`: qubit creation and
  annihilation operators `(X - iY)/2 = |1⟩⟨0|` and `(X + iY)/2 = |0⟩⟨1|`.
* `Papers.arxiv_2106_13839.sigmaDagLiteral`, `Papers.arxiv_2106_13839.sigmaLiteral`: the
  literal sign-reversed expressions `(X + iY)/2` and `(X - iY)/2` from `main.tex:107`, retained
  to state the compiling Formalization Note counterexample.
* `Papers.arxiv_2106_13839.numberOp`: the total particle-number operator
  `N = ∑ i, σᵢ† σᵢ` on `n` qubits.
* `Papers.arxiv_2106_13839.particleSubspace`: the `k`-particle subspace `ℋ_k ⊆ Qubits n`.
* `Papers.arxiv_2106_13839.IsParticleConserving`: the commutation condition `[U, N] = 0` for
  an `n`-qubit unitary `U : Gate n`.
* `Papers.arxiv_2106_13839.restrictSector`: the restriction of a particle-conserving unitary to
  the `k`-particle sector `U(ℋ_k)`.
* `Papers.arxiv_2106_13839.IsSpinConserving`: conservation of spin-up and spin-down particle
  numbers separately for a spin assignment `spin : Fin n → Bool`.

## Main results

* `Papers.arxiv_2106_13839.numberOp_mulVec_ket`: `N |x⟩ = w(x) |x⟩`.
* `Papers.arxiv_2106_13839.numberOpLiteral_counterexample`: for `n = 1` and `x = |1⟩`, the
  literal operator from `main.tex:107` gives eigenvalue `0 ≠ 1`, while defining the exact same
  commutant (`commute_numberOpLiteral_iff`).
* `Papers.arxiv_2106_13839.even_hammingDist_of_hammingWeight_eq`: equal-weight bit strings have
  even Hamming distance.
* `Papers.arxiv_2106_13839.finrank_particleSubspace`: `dim ℋ_k = n.choose k`.
* `Papers.arxiv_2106_13839.isParticleConserving_iff_entries`: `[U, N] = 0` iff `U` vanishes
  between basis states of distinct Hamming weight.
* `Papers.arxiv_2106_13839.isParticleConserving_iff_mapsTo_particleSubspace`: `[U, N] = 0` iff
  `U` maps every `ℋ_k` into itself.
* `Papers.arxiv_2106_13839.isParticleConserving_circuit`: any circuit of particle-conserving
  gates is particle-conserving.
-/

public section

namespace Papers.arxiv_2106_13839

open Matrix Finset Cslib.Quantum

/-! ### Hamming weight, excitations, and reference states -/

/-- The **Hamming weight** (number of particles) of an `n`-qubit computational basis string
`x : Fin n → Bool`, defined as its Hamming distance to the all-zero string. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  hammingDist x (fun _ ↦ false)

/-- Explicit card characterization of `hammingWeight`. -/
theorem hammingWeight_eq_card {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = #{i : Fin n | x i = true} := by
  simp [hammingWeight, hammingDist]

/-- The all-zero bit string has Hamming weight `0`. -/
@[simp] theorem hammingWeight_allFalse (n : ℕ) :
    hammingWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [hammingWeight]

/-- The all-one bit string has Hamming weight `n`. -/
@[simp] theorem hammingWeight_allTrue (n : ℕ) :
    hammingWeight (fun _ : Fin n ↦ true) = n := by
  simp [hammingWeight_eq_card]

/-- Hamming weight is at most the number of qubits `n`. -/
theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  rw [hammingWeight_eq_card]
  exact (card_filter_le _ _).trans (by simp)

/-- A bit string has Hamming weight `0` iff all bits are `false`. -/
theorem hammingWeight_eq_zero_iff {n : ℕ} {x : Fin n → Bool} :
    hammingWeight x = 0 ↔ x = fun _ ↦ false :=
  hammingDist_eq_zero

/-- A bit string has Hamming weight `n` iff all bits are `true`. -/
theorem hammingWeight_eq_full_iff {n : ℕ} {x : Fin n → Bool} :
    hammingWeight x = n ↔ x = fun _ ↦ true := by
  rw [hammingWeight_eq_card]
  have hcard : #{i : Fin n | x i = true} = n ↔
      #{i : Fin n | x i = true} = #(univ : Finset (Fin n)) := by
    simp
  rw [hcard, Finset.card_filter_eq_iff]
  simp [funext_iff]

/-- The number of indices where `x` is `1` and `y` is `0`, plus the indices where both are `1`,
equals `hammingWeight x`. -/
theorem card_true_false_add_true_true {n : ℕ} (x y : Fin n → Bool) :
    #{i : Fin n | x i = true ∧ y i = false} + #{i : Fin n | x i = true ∧ y i = true} =
      hammingWeight x := by
  rw [hammingWeight_eq_card, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    cases y i <;> simp
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h1.2] at h2

/-- For two bit strings `x` and `y` of equal Hamming weight, the number of positions where
`(x i, y i) = (true, false)` equals the number of positions where `(x i, y i) = (false, true)`. -/
theorem card_true_false_eq_false_true {n : ℕ} {x y : Fin n → Bool}
    (h : hammingWeight x = hammingWeight y) :
    #{i : Fin n | x i = true ∧ y i = false} = #{i : Fin n | x i = false ∧ y i = true} := by
  have hx := card_true_false_add_true_true x y
  have hy := card_true_false_add_true_true y x
  have hsym : #{i : Fin n | y i = true ∧ x i = true} = #{i : Fin n | x i = true ∧ y i = true} := by
    congr 1; ext i; simp [and_comm]
  have hswap : #{i : Fin n | y i = true ∧ x i = false} =
      #{i : Fin n | x i = false ∧ y i = true} := by
    congr 1; ext i; simp [and_comm]
  omega

/-- The Hamming distance between two bit strings equals the sum of the two kinds of differing
coordinates. -/
theorem hammingDist_eq_card_true_false_add_false_true {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y =
      #{i : Fin n | x i = true ∧ y i = false} + #{i : Fin n | x i = false ∧ y i = true} := by
  rw [hammingDist, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    cases x i <;> cases y i <;> simp
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h1.1] at h2

/-- **Parity of Hamming distance** (Section 2.1, `main.tex:125-127`): two computational basis states
with the same number of particles have even Hamming distance, equal to twice the excitation
order `#{i | x i = true ∧ y i = false}`. -/
theorem hammingDist_eq_two_mul_card_true_false {n : ℕ} {x y : Fin n → Bool}
    (h : hammingWeight x = hammingWeight y) :
    hammingDist x y = 2 * #{i : Fin n | x i = true ∧ y i = false} := by
  rw [hammingDist_eq_card_true_false_add_false_true, ← card_true_false_eq_false_true h, two_mul]

/-- Two states with an equal number of particles have even Hamming distance. -/
theorem even_hammingDist_of_hammingWeight_eq {n : ℕ} {x y : Fin n → Bool}
    (h : hammingWeight x = hammingWeight y) : Even (hammingDist x y) := by
  rw [hammingDist_eq_two_mul_card_true_false h, two_mul]
  exact ⟨_, rfl⟩

/-- Two basis states `x` and `y` **differ by an excitation of order `ℓ`** if they have equal
Hamming weight and Hamming distance `2 * ℓ` (Section 2.1, `main.tex:132`). -/
def DiffersByExcitation {n : ℕ} (ℓ : ℕ) (x y : Fin n → Bool) : Prop :=
  hammingWeight x = hammingWeight y ∧ hammingDist x y = 2 * ℓ

/-- Any two basis states of equal Hamming weight differ by an excitation of order
`ℓ = #{i | x i = true ∧ y i = false}`. -/
theorem exists_differsByExcitation {n : ℕ} {x y : Fin n → Bool}
    (h : hammingWeight x = hammingWeight y) :
    ∃ ℓ : ℕ, DiffersByExcitation ℓ x y :=
  ⟨#{i : Fin n | x i = true ∧ y i = false}, h, hammingDist_eq_two_mul_card_true_false h⟩

/-- The **reference basis state** `|1^k 0^{n-k}⟩` with particles occupying the first `k` qubits
(Section 2.1, `main.tex:121-123`). -/
def refState (n k : ℕ) : Fin n → Bool :=
  fun i ↦ decide (i.val < k)

/-- For `k ≤ n`, the reference state `refState n k` has Hamming weight `k`. -/
theorem hammingWeight_refState {n k : ℕ} (hk : k ≤ n) :
    hammingWeight (refState n k) = k := by
  rw [hammingWeight_eq_card]
  have hbij : #{i : Fin n | refState n k i = true} = (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, by
      have := (mem_filter.mp hi).2
      simpa [refState] using this⟩) ?_ ?_ ?_
    · intro i _; exact mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, ?_, Fin.ext rfl⟩
      simp [refState, j.isLt]
  simpa using hbij

/-- The number of `n`-bit strings with Hamming weight `k` is `n.choose k`. -/
theorem card_hammingWeight_eq (n k : ℕ) :
    Fintype.card {x : Fin n → Bool // hammingWeight x = k} = n.choose k := by
  let e : {x : Fin n → Bool // hammingWeight x = k} ≃
      ↥((univ : Finset (Fin n)).powersetCard k) :=
    { toFun := fun x ↦ ⟨univ.filter (fun i ↦ x.1 i = true), by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by simpa [hammingWeight_eq_card] using x.2⟩⟩
      invFun := fun s ↦ ⟨fun i ↦ decide (i ∈ s.1), by
        rw [hammingWeight_eq_card]
        have h : univ.filter (fun i : Fin n ↦ decide (i ∈ s.1) = true) = s.1 := by
          ext i; simp
        rw [h, (Finset.mem_powersetCard.mp s.2).2]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun i ↦ by
        simp [mem_filter]
      right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| by
        ext i; simp }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-! ### Qubit ladder operators and total number operator -/

/-- The **qubit creation operator** `σ† = (X - iY)/2 = |1⟩⟨0|` mapping `|0⟩ ↦ |1⟩` and
`|1⟩ ↦ 0` in the standard Jordan–Wigner occupation convention (`|0⟩` unoccupied, `|1⟩` occupied).
See `numberOpLiteral_counterexample` regarding the opposite sign in `main.tex:107`. -/
noncomputable def sigmaDag : Matrix Bool Bool ℂ :=
  ((1 : ℂ) / 2) • (pauliX - Complex.I • pauliY)

/-- The **qubit annihilation operator** `σ = (X + iY)/2 = |0⟩⟨1|` mapping `|1⟩ ↦ |0⟩` and
`|0⟩ ↦ 0`. -/
noncomputable def sigma : Matrix Bool Bool ℂ :=
  ((1 : ℂ) / 2) • (pauliX + Complex.I • pauliY)

/-- `sigmaDag` is the conjugate transpose of `sigma`. -/
theorem sigma_conjTranspose : sigmaᴴ = sigmaDag := by
  ext b c
  cases b <;> cases c <;>
    simp [sigma, sigmaDag, Matrix.conjTranspose_apply, pauliX_apply, pauliY_apply]
  ring

/-- Entries of `sigmaDag`: `|1⟩⟨0|`. -/
theorem sigmaDag_apply (b c : Bool) :
    sigmaDag b c = if b = true ∧ c = false then 1 else 0 := by
  cases b <;> cases c <;>
    simp [sigmaDag, pauliX_apply, pauliY_apply]
  ring

/-- Entries of `sigma`: `|0⟩⟨1|`. -/
theorem sigma_apply (b c : Bool) :
    sigma b c = if b = false ∧ c = true then 1 else 0 := by
  cases b <;> cases c <;>
    simp [sigma, pauliX_apply, pauliY_apply]
  ring

/-- The single-qubit occupation projector `σ† σ = |1⟩⟨1| = diag(0, 1)`. -/
theorem sigmaDag_mul_sigma :
    sigmaDag * sigma = Matrix.diagonal (fun b : Bool ↦ if b then (1 : ℂ) else 0) := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, sigmaDag_apply, sigma_apply]

/-- The single-qubit operator `M` acting on qubit `i` of an `n`-qubit register (tensored with the
identity on all other qubits). -/
noncomputable def singleQubitOp {n : ℕ} (i : Fin n) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ if ∀ j, j ≠ i → y j = x j then M (y i) (x i) else 0

/-- Entries of `singleQubitOp i M`. -/
theorem singleQubitOp_apply {n : ℕ} (i : Fin n) (M : Matrix Bool Bool ℂ) (y x : Fin n → Bool) :
    singleQubitOp i M y x = if ∀ j, j ≠ i → y j = x j then M (y i) (x i) else 0 := by
  rfl

/-- `singleQubitOp i` is multiplicative on the same qubit `i`. -/
theorem singleQubitOp_mul {n : ℕ} (i : Fin n) (M N : Matrix Bool Bool ℂ) :
    singleQubitOp i M * singleQubitOp i N = singleQubitOp i (M * N) := by
  classical
  ext y x
  rw [Matrix.mul_apply, singleQubitOp_apply]
  by_cases h : ∀ j, j ≠ i → y j = x j
  · rw [ite_eq_left h, Matrix.mul_apply]
    let f : Bool → (Fin n → Bool) := fun b ↦ Function.update x i b
    have hsum : ∑ z : Fin n → Bool, singleQubitOp i M y z * singleQubitOp i N z x =
        ∑ b : Bool, singleQubitOp i M y (f b) * singleQubitOp i N (f b) x := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
      · rw [Finset.sum_image]
        intro b₁ _ b₂ _ hb
        simpa [f] using congrFun hb i
      · intro z _ hz
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hz
        have hne : ¬ (∀ j, j ≠ i → z j = x j) := by
          intro hall
          apply hz (z i)
          funext j
          by_cases hji : j = i
          · subst hji; simp [f]
          · simp [f, hji, hall j hji]
        simp [singleQubitOp_apply, hne]
    rw [hsum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 : ∀ j, j ≠ i → y j = f b j := fun j hj ↦ by simp [f, hj, h j hj]
    have h2 : ∀ j, j ≠ i → f b j = x j := fun j hj ↦ by simp [f, hj]
    rw [singleQubitOp_apply, singleQubitOp_apply, ite_eq_left h1, ite_eq_left h2]
    simp [f]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases h1 : ∀ j, j ≠ i → y j = z j
    · have h2 : ¬ ∀ j, j ≠ i → z j = x j := fun h2 ↦ h fun j hj ↦ (h1 j hj).trans (h2 j hj)
      simp [singleQubitOp_apply, h2]
    · simp [singleQubitOp_apply, h1]

/-- The **total particle-number operator** `N = ∑ i, σᵢ† σᵢ` (Section 2.1, `main.tex:109`). -/
noncomputable def numberOp (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n, singleQubitOp i sigmaDag * singleQubitOp i sigma

/-- `numberOp n` is diagonal in the computational basis with diagonal entry `hammingWeight x`. -/
theorem numberOp_eq_diagonal (n : ℕ) :
    numberOp n = Matrix.diagonal (fun x : Fin n → Bool ↦ (hammingWeight x : ℂ)) := by
  classical
  ext y x
  simp only [numberOp, Matrix.sum_apply, singleQubitOp_mul, sigmaDag_mul_sigma,
    singleQubitOp_apply, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, implies_true, hammingWeight_eq_card]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases y i <;> simp
  · simp only [hyx, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h : ∀ j, j ≠ i → y j = x j
    · have hne : y i ≠ x i := by
        intro heq
        apply hyx
        funext j
        by_cases hji : j = i
        · subst hji; exact heq
        · exact h j hji
      simp [hne]
    · simp [h]

/-- **Eigenvalue equation for the number operator** (Section 2.1, `main.tex:111`):
`N |x⟩ = w(x) |x⟩` for every computational basis state `|x⟩`. -/
theorem numberOp_mulVec_ket {n : ℕ} (x : Fin n → Bool) :
    numberOp n *ᵥ (ket x).ofLp = (hammingWeight x : ℂ) • (ket x).ofLp := by
  ext y
  rw [numberOp_eq_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx]

/-- The literal expression `(X + iY)/2` written for `σ†` in `main.tex:107` (which equals `|0⟩⟨1|`,
the annihilation operator in the standard `|0⟩, |1⟩` basis). -/
noncomputable def sigmaDagLiteral : Matrix Bool Bool ℂ :=
  ((1 : ℂ) / 2) • (pauliX + Complex.I • pauliY)

/-- The literal expression `(X - iY)/2` written for `σ` in `main.tex:107` (which equals
`|1⟩⟨0|`). -/
noncomputable def sigmaLiteral : Matrix Bool Bool ℂ :=
  ((1 : ℂ) / 2) • (pauliX - Complex.I • pauliY)

/-- The literal total number operator `N_lit = ∑ i, sigmaDagLiteralᵢ * sigmaLiteralᵢ` formed from
the literal formulas in `main.tex:107`. -/
noncomputable def numberOpLiteral (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n, singleQubitOp i sigmaDagLiteral * singleQubitOp i sigmaLiteral

/-- The literal operator `numberOpLiteral n` is diagonal with eigenvalue `n - w(x)` (the number
of `0`-bits) rather than `w(x)`. -/
theorem numberOpLiteral_eq_diagonal (n : ℕ) :
    numberOpLiteral n =
      Matrix.diagonal (fun x : Fin n → Bool ↦ ((n - hammingWeight x : ℕ) : ℂ)) := by
  classical
  have hprod : sigmaDagLiteral * sigmaLiteral =
      Matrix.diagonal (fun b : Bool ↦ if b then (0 : ℂ) else 1) := by
    ext b c
    cases b <;> cases c <;>
      simp [Matrix.mul_apply, sigmaDagLiteral, sigmaLiteral, pauliX_apply, pauliY_apply]
    ring
  ext y x
  simp only [numberOpLiteral, Matrix.sum_apply, singleQubitOp_mul, hprod,
    singleQubitOp_apply, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, implies_true]
    have hcomp : n - hammingWeight y = #{i : Fin n | y i = false} := by
      rw [hammingWeight_eq_card]
      have htot : #{i : Fin n | y i = true} + #{i : Fin n | y i = false} = n := by
        rw [← card_union_of_disjoint]
        · have huniv : univ.filter (fun i : Fin n ↦ y i = true) ∪
              univ.filter (fun i : Fin n ↦ y i = false) = univ := by
            ext i; cases y i <;> simp
          rw [huniv, card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_filter]
          intro i _ h1 h2; simp [h1] at h2
      omega
    rw [hcomp, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases y i <;> simp
  · simp only [hyx, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h : ∀ j, j ≠ i → y j = x j
    · have hne : y i ≠ x i := by
        intro heq; apply hyx; funext j
        by_cases hji : j = i
        · subst hji; exact heq
        · exact h j hji
      simp [hne]
    · simp [h]

/-- **Formalization Note counterexample (`main.tex:107-111`)**: with standard Pauli matrices `X, Y`
and computational basis `|0⟩, |1⟩`, the literal formula `σ† = (X + iY)/2`, `σ = (X - iY)/2` gives
`N_lit |1⟩ = 0 ≠ 1 · |1⟩` on a single qubit (`n = 1`). -/
theorem numberOpLiteral_counterexample :
    numberOpLiteral 1 *ᵥ (ket (fun _ : Fin 1 ↦ true)).ofLp ≠
      (hammingWeight (fun _ : Fin 1 ↦ true) : ℂ) • (ket (fun _ : Fin 1 ↦ true)).ofLp := by
  intro h
  have h0 := congrFun h (fun _ : Fin 1 ↦ true)
  rw [numberOpLiteral_eq_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    ket_apply, hammingWeight_allTrue] at h0
  simp at h0

/-- The literal operator `numberOpLiteral n` equals `n • 1 - numberOp n`, so it commutes with the
exact same unitaries as `numberOp n`. -/
theorem numberOpLiteral_eq_sub (n : ℕ) :
    numberOpLiteral n = (n : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - numberOp n := by
  ext y x
  rw [numberOpLiteral_eq_diagonal, numberOp_eq_diagonal, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx
    simp [Nat.cast_sub (hammingWeight_le y)]
  · simp [hyx]

/-- Commutation with `numberOpLiteral n` is equivalent to commutation with `numberOp n`. -/
theorem commute_numberOpLiteral_iff {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Commute M (numberOpLiteral n) ↔ Commute M (numberOp n) := by
  rw [numberOpLiteral_eq_sub]
  simp only [Commute, SemiconjBy, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_right_inj]

/-! ### Fixed-particle subspace `ℋ_k` -/

/-- The **fixed-particle subspace** `ℋ_k ⊆ Qubits n` spanned by all `n`-qubit computational basis
states of Hamming weight `k` (Section 2.1, `main.tex:118-120`). -/
noncomputable def particleSubspace (n k : ℕ) : Submodule ℂ (Qubits n) :=
  Submodule.span ℂ (Set.range fun x : {x : Fin n → Bool // hammingWeight x = k} ↦ ket x.1)

/-- Membership in `particleSubspace n k` is equivalent to having zero amplitude on every basis
string of Hamming weight `≠ k`. -/
theorem mem_particleSubspace_iff {n k : ℕ} {ψ : Qubits n} :
    ψ ∈ particleSubspace n k ↔ ∀ x : Fin n → Bool, hammingWeight x ≠ k → ψ.ofLp x = 0 := by
  constructor
  · intro hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨⟨y, hy⟩, rfl⟩ x hx
      rw [ket_apply, ite_eq_right]
      rintro rfl
      exact hx hy
    · intro x _; simp
    · intro u v _ _ hu hv x hx
      simp [hu x hx, hv x hx]
    · intro c u _ hu x hx
      simp [hu x hx]
  · intro hψ
    rw [← sum_smul_ket ψ]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    by_cases hx : hammingWeight x = k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
    · rw [hψ x hx, zero_smul]
      exact Submodule.zero_mem _

/-- Every computational basis state `|x⟩` of Hamming weight `k` lies in `particleSubspace n k`. -/
theorem ket_mem_particleSubspace {n k : ℕ} {x : Fin n → Bool} (hx : hammingWeight x = k) :
    ket x ∈ particleSubspace n k :=
  Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩

/-- **Dimension of the `k`-particle subspace** (Section 2.1, `main.tex:141`; Section 4,
`main.tex:382`): `dim ℋ_k = n.choose k`. -/
theorem finrank_particleSubspace (n k : ℕ) :
    Module.finrank ℂ (particleSubspace n k) = n.choose k := by
  have horth : Orthonormal ℂ
      (fun x : {x : Fin n → Bool // hammingWeight x = k} ↦ ket x.1) := by
    rw [orthonormal_iff_ite]
    intro x y
    rw [PiLp.inner_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, Finset.sum_eq_single x.1]
      · simp [ket_apply]
      · intro z _ hzx; simp [ket_apply, hzx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hxy]
      have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hzx : z = x.1
      · subst hzx; simp [ket_apply, hne]
      · simp [ket_apply, hzx]
  have hli := horth.linearIndependent
  rw [particleSubspace, finrank_span_eq_card hli, card_hammingWeight_eq]

/-! ### Particle-conserving unitaries -/

/-- An `n`-qubit unitary `U : Gate n` is **particle-conserving** if it commutes with the total
number operator: `[U, N] = 0`, i.e., `U * N = N * U` (Section 2.1, Eq. at `main.tex:113`). -/
def IsParticleConserving {n : ℕ} (U : Gate n) : Prop :=
  Commute (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (numberOp n)

/-- **Block-diagonal entry characterization** of particle-conserving unitaries:
`[U, N] = 0` iff `⟨y| U |x⟩ = 0` whenever `w(y) ≠ w(x)`. -/
theorem isParticleConserving_iff_entries {n : ℕ} (U : Gate n) :
    IsParticleConserving U ↔
      ∀ y x : Fin n → Bool, hammingWeight y ≠ hammingWeight x →
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x = 0 := by
  rw [IsParticleConserving, Commute, SemiconjBy, numberOp_eq_diagonal]
  constructor
  · intro h y x hne
    have hyx := congrFun (congrFun h y) x
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hyx
    have hsub : ((hammingWeight x : ℂ) - (hammingWeight y : ℂ)) *
        U.1 y x = 0 := by
      linear_combination hyx
    have hdiff : (hammingWeight x : ℂ) - (hammingWeight y : ℂ) ≠ 0 := by
      intro hd
      have heq : (hammingWeight x : ℂ) = (hammingWeight y : ℂ) := sub_eq_zero.mp hd
      exact hne (Nat.cast_injective heq).symm
    exact (mul_eq_zero.mp hsub).resolve_left hdiff
  · intro h
    ext y x
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases heq : hammingWeight y = hammingWeight x
    · rw [heq, mul_comm]
    · rw [h y x heq, zero_mul, mul_zero]

/-- **Subspace preservation characterization** (Section 2.1, `main.tex:115-116`): a unitary `U` is
particle-conserving iff it maps every fixed-particle subspace `ℋ_k` into itself. -/
theorem isParticleConserving_iff_mapsTo_particleSubspace {n : ℕ} (U : Gate n) :
    IsParticleConserving U ↔
      ∀ k : ℕ, ∀ ψ ∈ particleSubspace n k, unitaryEquiv U ψ ∈ particleSubspace n k := by
  rw [isParticleConserving_iff_entries]
  constructor
  · intro hU k ψ hψ
    rw [mem_particleSubspace_iff] at hψ ⊢
    intro y hy
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : hammingWeight x = k
    · rw [hU y x (hx.symm ▸ hy), zero_mul]
    · rw [hψ x hx, mul_zero]
  · intro h y x hne
    have hx := h (hammingWeight x) (ket x) (ket_mem_particleSubspace rfl)
    rw [mem_particleSubspace_iff] at hx
    have hy := hx y hne
    simpa [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply] using hy

/-- The identity gate is particle-conserving. -/
@[simp] theorem isParticleConserving_one (n : ℕ) : IsParticleConserving (1 : Gate n) := by
  rw [IsParticleConserving, OneMemClass.coe_one]
  exact Commute.one_left _

/-- Any product of particle-conserving unitaries is particle-conserving (`main.tex:116`). -/
theorem isParticleConserving_mul {n : ℕ} {U V : Gate n}
    (hU : IsParticleConserving U) (hV : IsParticleConserving V) :
    IsParticleConserving (U * V) := by
  rw [IsParticleConserving, Submonoid.coe_mul]
  exact hU.mul_left hV

/-- The inverse (adjoint) of a particle-conserving unitary is particle-conserving. -/
theorem isParticleConserving_inv {n : ℕ} {U : Gate n} (hU : IsParticleConserving U) :
    IsParticleConserving U⁻¹ := by
  rw [isParticleConserving_iff_entries] at hU ⊢
  intro y x hne
  change (star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) y x = 0
  rw [Matrix.star_apply, hU x y hne.symm, star_zero]

/-- Placing a particle-conserving `k`-qubit gate on any wires `A : Fin k ↪ Fin n` yields a
particle-conserving `n`-qubit unitary. -/
theorem isParticleConserving_place {k n : ℕ} (A : Fin k ↪ Fin n) {U : Gate k}
    (hU : IsParticleConserving U) :
    IsParticleConserving (place A U) := by
  classical
  rw [isParticleConserving_iff_entries] at hU ⊢
  intro y x hne
  rw [place_apply]
  split_ifs with hoff
  · refine hU (y ∘ A) (x ∘ A) ?_
    intro hcomp
    apply hne
    have hsplit (z : Fin n → Bool) :
        hammingWeight z = hammingWeight (z ∘ A) +
          #{j : Fin n | (¬∃ i, A i = j) ∧ z j = true} := by
      rw [hammingWeight_eq_card, hammingWeight_eq_card]
      have hunion : univ.filter (fun j : Fin n ↦ z j = true) =
          (univ.filter (fun i : Fin k ↦ z (A i) = true)).image A ∪
            univ.filter (fun j : Fin n ↦ (¬∃ i, A i = j) ∧ z j = true) := by
        ext j
        simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
        by_cases hj : ∃ i, A i = j
        · obtain ⟨i, rfl⟩ := hj
          constructor
          · intro hz; left; exact ⟨i, hz, rfl⟩
          · rintro (⟨i', hi', hEq⟩ | ⟨hno, _⟩)
            · rwa [← A.injective hEq]
            · exact absurd ⟨i, rfl⟩ hno
        · constructor
          · intro hz; right; exact ⟨hj, hz⟩
          · rintro (⟨i, _, hAi⟩ | ⟨_, hz⟩)
            · exact absurd ⟨i, hAi⟩ hj
            · exact hz
      rw [hunion, card_union_of_disjoint, card_image_of_injective _ A.injective]
      · rfl
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        obtain ⟨i, _, rfl⟩ := mem_image.mp hj1
        exact (mem_filter.mp hj2).2.1 ⟨i, rfl⟩
    rw [hsplit y, hsplit x, hcomp]
    congr 1
    refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
    constructor
    · rintro ⟨hno, hy⟩; exact ⟨hno, (hoff j hno).symm.trans hy⟩
    · rintro ⟨hno, hx⟩; exact ⟨hno, (hoff j hno).trans hx⟩
  · rfl

/-- Any quantum circuit composed exclusively of particle-conserving gates implements a
particle-conserving unitary (`main.tex:116`). -/
theorem isParticleConserving_circuit {n : ℕ} (C : Circuit n)
    (hC : ∀ g ∈ C, IsParticleConserving g.gate) :
    IsParticleConserving (Circuit.matrix C) := by
  induction C with
  | nil =>
    simp
  | cons g C ih =>
    rw [Circuit.matrix_cons]
    exact isParticleConserving_mul
      (ih fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg'))
      (isParticleConserving_place g.wires (hC g (List.mem_cons_self ..)))

/-- The **sector restriction** of a particle-conserving unitary `U` to the `k`-particle subspace
`ℋ_k`, as a unitary matrix in `U(d)` with `d = n.choose k` (Section 2.1, `main.tex:141-142`). -/
noncomputable def restrictSector {n : ℕ} (U : Gate n) (hU : IsParticleConserving U) (k : ℕ) :
    unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ :=
  ⟨Matrix.of fun y x ↦ U.1 y.1 x.1, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU' := Matrix.mem_unitaryGroup_iff.mp U.2
    have hent := (isParticleConserving_iff_entries U).mp hU
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have htot := congrFun (congrFun hU' y.1) x.1
    rw [Matrix.mul_apply, Matrix.one_apply] at htot
    have hsum :
        (∑ z : {z : Fin n → Bool // hammingWeight z = k},
          U.1 y.1 z.1 * star (U.1 x.1 z.1)) =
        ∑ z : Fin n → Bool, U.1 y.1 z * star (U.1 x.1 z) := by
      have h1 : (∑ z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun z ↦ hammingWeight z = k),
            U.1 y.1 z * star (U.1 x.1 z)) =
          ∑ z : Fin n → Bool, U.1 y.1 z * star (U.1 x.1 z) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
        have hzk : hammingWeight z ≠ k := by simpa using hz
        rw [hent y.1 z (by rw [y.2]; exact hzk.symm), zero_mul]
      rw [← h1]
      refine Finset.sum_bij (fun z _ ↦ z.1) ?_ ?_ ?_ ?_
      · intro z _; simp [z.2]
      · intro z₁ _ z₂ _ h; exact Subtype.ext h
      · intro z hz; exact ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    simpa [Matrix.star_apply, Subtype.ext_iff] using hsum.trans htot⟩

/-- Matrix entries of `restrictSector U hU k`. -/
theorem restrictSector_apply {n : ℕ} (U : Gate n) (hU : IsParticleConserving U) (k : ℕ)
    (y x : {x : Fin n → Bool // hammingWeight x = k}) :
    (restrictSector U hU k : Matrix _ _ ℂ) y x =
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y.1 x.1 := by
  rfl

/-- `restrictSector` preserves matrix multiplication. -/
theorem restrictSector_mul {n : ℕ} {U V : Gate n}
    (hU : IsParticleConserving U) (hV : IsParticleConserving V) (k : ℕ) :
    restrictSector (U * V) (isParticleConserving_mul hU hV) k =
      restrictSector U hU k * restrictSector V hV k := by
  have hent := (isParticleConserving_iff_entries U).mp hU
  apply Subtype.ext
  ext y x
  simp only [restrictSector_apply, Submonoid.coe_mul, Matrix.mul_apply]
  have h1 : (∑ z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun z ↦ hammingWeight z = k),
        U.1 y.1 z * V.1 z x.1) =
      ∑ z : Fin n → Bool, U.1 y.1 z * V.1 z x.1 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
    have hzk : hammingWeight z ≠ k := by simpa using hz
    rw [hent y.1 z (by rw [y.2]; exact hzk.symm), zero_mul]
  rw [← h1]
  symm
  refine Finset.sum_bij (fun z _ ↦ z.1) ?_ ?_ ?_ ?_
  · intro z _; simp [z.2]
  · intro z₁ _ z₂ _ h; exact Subtype.ext h
  · intro z hz; exact ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- `restrictSector` maps the identity gate to `1`. -/
@[simp] theorem restrictSector_one (n k : ℕ) :
    restrictSector (1 : Gate n) (isParticleConserving_one n) k = 1 := by
  apply Subtype.ext
  ext y x
  simp [restrictSector_apply, Matrix.one_apply, Subtype.ext_iff]

/-- Lifting a unitary `V ∈ U(ℋ_k)` on the `k`-particle sector to a particle-conserving unitary on
all `n` qubits (acting as `V` on `ℋ_k` and as the identity on all other sectors `ℋ_{k'}`). -/
noncomputable def liftSector {n k : ℕ}
    (V : unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ) : Gate n :=
  ⟨Matrix.of fun y x ↦
      if hy : hammingWeight y = k then
        if hx : hammingWeight x = k then V.1 ⟨y, hy⟩ ⟨x, hx⟩ else 0
      else if y = x then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hV := Matrix.mem_unitaryGroup_iff.mp V.2
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    by_cases hy : hammingWeight y = k
    · by_cases hx : hammingWeight x = k
      · have htot := congrFun (congrFun hV ⟨y, hy⟩) ⟨x, hx⟩
        rw [Matrix.mul_apply, Matrix.one_apply] at htot
        have hsum : (∑ z : Fin n → Bool,
            (if hz : hammingWeight z = k then V.1 ⟨y, hy⟩ ⟨z, hz⟩ else 0) *
              star (if hz : hammingWeight z = k then V.1 ⟨x, hx⟩ ⟨z, hz⟩ else 0)) =
            ∑ z : {z : Fin n → Bool // hammingWeight z = k},
              V.1 ⟨y, hy⟩ z * star (V.1 ⟨x, hx⟩ z) := by
          rw [← Finset.sum_subset (Finset.subset_univ
              (Finset.univ.filter (fun z : Fin n → Bool ↦ hammingWeight z = k)))]
          · refine Finset.sum_bij (fun z hz ↦ ⟨z, (Finset.mem_filter.mp hz).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro z _; exact ⟨z.1, by simp [z.2], Subtype.ext rfl⟩
            · intro z hz; simp [(Finset.mem_filter.mp hz).2]
          · intro z _ hz
            have hzk : hammingWeight z ≠ k := by simpa using hz
            simp [hzk]
        simpa [hy, hx, Matrix.star_apply, Subtype.ext_iff] using hsum.trans htot
      · have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
        simp only [hy, hx, ↓reduceDIte, hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hz : hammingWeight z = k
        · have hxz : x ≠ z := fun h ↦ hx (h ▸ hz)
          simp [hz, hxz]
        · simp [hz]
    · by_cases hx : hammingWeight x = k
      · have hne : y ≠ x := fun h ↦ hy (h ▸ hx)
        simp only [hy, hx, ↓reduceDIte, hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hz : hammingWeight z = k
        · have hyz : y ≠ z := fun h ↦ hy (h ▸ hz)
          simp [hz, hyz]
        · simp [hz]
      · simp only [hy, hx, ↓reduceDIte]
        rw [Finset.sum_eq_single y]
        · by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy, Ne.symm hxy]
        · intro z _ hzy
          simp [Ne.symm hzy]
        · intro h; exact absurd (Finset.mem_univ y) h⟩

/-- Matrix entries of `liftSector V`. -/
theorem liftSector_apply {n k : ℕ}
    (V : unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ) (y x : Fin n → Bool) :
    (liftSector V : Matrix _ _ ℂ) y x =
      if hy : hammingWeight y = k then
        if hx : hammingWeight x = k then V.1 ⟨y, hy⟩ ⟨x, hx⟩ else 0
      else if y = x then 1 else 0 := by
  rfl

/-- `liftSector V` is particle-conserving. -/
theorem isParticleConserving_liftSector {n k : ℕ}
    (V : unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ) :
    IsParticleConserving (liftSector V) := by
  rw [isParticleConserving_iff_entries]
  intro y x hne
  rw [liftSector_apply]
  split_ifs with hy hx hyx
  · exact absurd (hy.trans hx.symm) hne
  · rfl
  · exact absurd (congrArg hammingWeight hyx) hne
  · rfl

/-- Restricting `liftSector V` back to sector `k` recovers `V`. -/
@[simp] theorem restrictSector_liftSector {n k : ℕ}
    (V : unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ) :
    restrictSector (liftSector V) (isParticleConserving_liftSector V) k = V := by
  apply Subtype.ext
  ext y x
  simp [restrictSector_apply, liftSector_apply, y.2, x.2]

/-- **Block-diagonal decomposition of any particle-conserving unitary** (`main.tex:141-142`):
every particle-conserving unitary `U` equals the product over all particle sectors `k = 0, ..., n`
of the lifted sector unitaries `liftSector (restrictSector U hU k)`. -/
theorem eq_prod_liftSector_restrictSector {n : ℕ} (U : Gate n) (hU : IsParticleConserving U) :
    U = (List.finRange (n + 1)).foldl
      (fun (acc : Gate n) k ↦ acc * liftSector (restrictSector U hU k.val)) (1 : Gate n) := by
  have hent := (isParticleConserving_iff_entries U).mp hU
  let step : List (Fin (n + 1)) → Gate n :=
    List.foldl (fun (acc : Gate n) k ↦ acc * liftSector (restrictSector U hU k.val)) (1 : Gate n)
  suffices hstep : ∀ (m : ℕ) (hm : m ≤ n + 1),
      ∀ y x : Fin n → Bool,
        (step ((List.finRange (n + 1)).take m)).1 y x =
          if hammingWeight y < m then U.1 y x
          else if y = x then 1 else 0 by
    apply Subtype.ext
    ext y x
    have hfull := hstep (n + 1) le_rfl y x
    rw [List.take_of_length_le (by simp)] at hfull
    exact (hfull.trans (ite_eq_left (Nat.lt_succ_of_le (hammingWeight_le y)))).symm
  intro m hm
  induction m with
  | zero =>
    intro y x
    simp [step, Matrix.one_apply]
  | succ m ih =>
    have hmlt : m < n + 1 := Nat.lt_of_succ_le hm
    have htake : (List.finRange (n + 1)).take (m + 1) =
        (List.finRange (n + 1)).take m ++ [⟨m, hmlt⟩] := by
      have hlen : m < (List.finRange (n + 1)).length := by simp [hmlt]
      rw [List.take_succ_eq_append_getElem hlen]
      simp
    intro y x
    have hfold : step ((List.finRange (n + 1)).take (m + 1)) =
        step ((List.finRange (n + 1)).take m) * liftSector (restrictSector U hU m) := by
      simp [step, htake]
    rw [hfold, Submonoid.coe_mul, Matrix.mul_apply]
    simp only [ih (Nat.le_of_succ_le hm), liftSector_apply, restrictSector_apply]
    by_cases hym : hammingWeight y < m
    · rw [ite_eq_left (Nat.lt_succ_of_lt hym)]
      rw [Finset.sum_eq_single x]
      · by_cases hxm : hammingWeight x = m
        · simp [hym, hxm, hent y x (by omega)]
        · simp [hym, hxm]
      · intro z _ hzx
        by_cases hzm : hammingWeight z = m
        · simp [hym, hzm, hent y z (by omega)]
        · simp [hym, hzm, hzx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · by_cases hymeq : hammingWeight y = m
      · rw [ite_eq_left (by omega)]
        rw [Finset.sum_eq_single y]
        · by_cases hxm : hammingWeight x = m
          · simp [hymeq, hxm]
          · simp [hymeq, hxm, hent y x (by omega)]
        · intro z _ hzy
          simp [hym, Ne.symm hzy]
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · have hnotlt : ¬ hammingWeight y < m + 1 := by omega
        rw [ite_eq_right hnotlt]
        rw [Finset.sum_eq_single y]
        · simp [hym, hymeq]
        · intro z _ hzy
          simp [hym, Ne.symm hzy]
        · intro hy; exact absurd (Finset.mem_univ y) hy

/-! ### Spin conservation (Section 2.2, `main.tex:223-226`) -/

/-- The **spin-projected particle number** for qubits with spin value `s : Bool` under a spin
assignment `spin : Fin n → Bool`. -/
def spinWeight {n : ℕ} (spin : Fin n → Bool) (s : Bool) (x : Fin n → Bool) : ℕ :=
  #{i : Fin n | spin i = s ∧ x i = true}

/-- Total Hamming weight equals the sum of spin-up and spin-down particle numbers. -/
theorem spinWeight_add_spinWeight {n : ℕ} (spin : Fin n → Bool) (x : Fin n → Bool) :
    spinWeight spin false x + spinWeight spin true x = hammingWeight x := by
  rw [spinWeight, spinWeight, hammingWeight_eq_card, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    cases spin i <;> simp
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h1.1] at h2

/-- A unitary `U : Gate n` is **spin-conserving** (for a spin assignment `spin : Fin n → Bool`)
if it preserves both spin-up and spin-down particle numbers separately. -/
def IsSpinConserving {n : ℕ} (spin : Fin n → Bool) (U : Gate n) : Prop :=
  ∀ y x : Fin n → Bool,
    (spinWeight spin false y ≠ spinWeight spin false x ∨
      spinWeight spin true y ≠ spinWeight spin true x) →
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x = 0

/-- Every spin-conserving unitary is particle-conserving. -/
theorem IsSpinConserving.isParticleConserving {n : ℕ} {spin : Fin n → Bool} {U : Gate n}
    (hU : IsSpinConserving spin U) : IsParticleConserving U := by
  rw [isParticleConserving_iff_entries]
  intro y x hne
  apply hU y x
  by_contra h
  push Not at h
  apply hne
  rw [← spinWeight_add_spinWeight spin y, ← spinWeight_add_spinWeight spin x, h.1, h.2]

/-- Placing a particle-conserving gate on wires that all carry the same spin preserves spin
(Section 2.2, `main.tex:224-226`). -/
theorem isSpinConserving_place_of_same_spin {k n : ℕ} {spin : Fin n → Bool}
    (A : Fin k ↪ Fin n) {U : Gate k} (hU : IsParticleConserving U)
    (hspin : ∀ i j : Fin k, spin (A i) = spin (A j)) :
    IsSpinConserving spin (place A U) := by
  classical
  intro y x hne
  rw [place_apply]
  split_ifs with hoff
  · by_cases hk : k = 0
    · subst hk
      have hyx : y = x := funext fun j ↦ hoff j (fun ⟨i, _⟩ ↦ Fin.elim0 i)
      subst hyx
      simp at hne
    · have hne' : hammingWeight (y ∘ A) ≠ hammingWeight (x ∘ A) := by
        intro hcomp
        have hs0 : ∀ s : Bool, spinWeight spin s y = spinWeight spin s x := by
          intro s
          have hpart (z : Fin n → Bool) :
              spinWeight spin s z =
                #{i : Fin k | spin (A i) = s ∧ z (A i) = true} +
                  #{j : Fin n | (¬∃ i, A i = j) ∧ spin j = s ∧ z j = true} := by
            rw [spinWeight]
            have hunion : univ.filter (fun j : Fin n ↦ spin j = s ∧ z j = true) =
                (univ.filter (fun i : Fin k ↦ spin (A i) = s ∧ z (A i) = true)).image A ∪
                  univ.filter (fun j : Fin n ↦ (¬∃ i, A i = j) ∧ spin j = s ∧ z j = true) := by
              ext j
              simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
              by_cases hj : ∃ i, A i = j
              · obtain ⟨i, rfl⟩ := hj
                constructor
                · intro hz; left; exact ⟨i, hz, rfl⟩
                · rintro (⟨i', hi', hEq⟩ | ⟨hno, _⟩)
                  · rwa [← A.injective hEq]
                  · exact absurd ⟨i, rfl⟩ hno
              · constructor
                · intro hz; right; exact ⟨hj, hz⟩
                · rintro (⟨i, _, hAi⟩ | ⟨_, hz⟩)
                  · exact absurd ⟨i, hAi⟩ hj
                  · exact hz
            rw [hunion, card_union_of_disjoint, card_image_of_injective _ A.injective]
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            obtain ⟨i, _, rfl⟩ := mem_image.mp hj1
            exact (mem_filter.mp hj2).2.1 ⟨i, rfl⟩
          rw [hpart y, hpart x]
          congr 1
          · let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
            by_cases hs : spin (A i0) = s
            · have hall (i : Fin k) : spin (A i) = s := (hspin i i0).trans hs
              simp only [hall, true_and]
              simpa [hammingWeight_eq_card] using hcomp
            · have hnone (i : Fin k) : spin (A i) ≠ s := fun hi ↦ hs ((hspin i0 i).trans hi)
              simp [hnone]
          · refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
            constructor
            · rintro ⟨hno, hsj, hy⟩; exact ⟨hno, hsj, (hoff j hno).symm.trans hy⟩
            · rintro ⟨hno, hsj, hx⟩; exact ⟨hno, hsj, (hoff j hno).trans hx⟩
        rcases hne with h | h
        · exact h (hs0 false)
        · exact h (hs0 true)
      exact (isParticleConserving_iff_entries U).mp hU (y ∘ A) (x ∘ A) hne'
  · rfl

end Papers.arxiv_2106_13839
