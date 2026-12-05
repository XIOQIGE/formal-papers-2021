module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Chao Yang, "Low Rank
   Approximation in Simulations of Quantum Algorithms", arXiv:2104.11396 (v1),
   https://arxiv.org/abs/2104.11396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit CP Tensor Representations, Circuit Evolution, and State Fidelity

This module formalizes the foundational multi-qubit CP tensor representation and low-rank circuit
simulation definitions of `arXiv:2104.11396v1` (Sections 2.1, 3, 4.1, and 4.3) on the canonical
multi-qubit Hilbert space `QuantumInformation.QubitSpace n` and the canonical polyadic tensor rank
`PiTensorProduct.tensorRank`:

1. The linear equivalence `qubitTensorEquiv` between `QubitSpace n` and the $n$-fold tensor
   product `⨂[ℂ] _ : Fin n, (Bool → ℂ)`, pure rank-1 product states `pureQubitState`, factor-matrix
   CP representations `CPFactorData n R` and their evaluation `cpEval`, and the induced CP rank
   `cpRank` on `QubitSpace n` together with rank subadditivity and scalar invariance.
2. Multi-layer circuit evolution `circuitEvolution`, rank-truncated simulation `simEvolution`
   (Algorithm 1), state fidelity `stateFidelity`, unitary fidelity invariance, and per-layer
   local fidelity `localFidelity` (Section 4.3).

All declarations live in `namespace Papers.arxiv_2104_11396` and rely only on standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2104_11396.qubitTensorEquiv`, `Papers.arxiv_2104_11396.pureQubitState`,
  `Papers.arxiv_2104_11396.CPFactorData`, `Papers.arxiv_2104_11396.cpEval`,
  `Papers.arxiv_2104_11396.cpRank`, `Papers.arxiv_2104_11396.HasCPRankAtMost`: canonical
  multi-qubit tensor-product identification, CP factor matrices, and CP tensor rank.
- `Papers.arxiv_2104_11396.circuitEvolution`, `Papers.arxiv_2104_11396.simEvolution`,
  `Papers.arxiv_2104_11396.stateFidelity`, `Papers.arxiv_2104_11396.localFidelity`: exact and
  rank-truncated circuit trajectories and quantum state fidelity.

## Source correspondence

- `circuit.tex` (Section 2): `qubitTensorEquiv`,
  `qubitBasisVec`, `ket_eq_pureQubitState`.
- `qsimulate.tex` (Section 3): `pureQubitState`, `CPFactorData`, `cpEval`, `cpRank`,
  `HasCPRankAtMost`,
  `cpRank_add_le`, `cpRank_sum_smul_ket_le`.
- `low-rank.tex` (Section 4.1, Algorithm 1; Section 4.3): `circuitEvolution`, `simEvolution`,
  `cpRank_simEvolution_le`, `simEvolution_eq_circuitEvolution_of_cpRank_le`, `stateFidelity`,
  `localFidelity`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for downstream formula notes).
-/

public section

namespace Papers.arxiv_2104_11396

open QuantumInformation
open scoped InnerProductSpace Matrix TensorProduct

/-! ### 1. Multi-qubit CP tensor representation and CP rank -/

/-- Canonical $\mathbb{C}$-linear equivalence identifying an $n$-qubit state in `QubitSpace n`
with an order-$n$ tensor in `⨂[ℂ] _ : Fin n, (Bool → ℂ)` via `WithLp.linearEquiv` and
`PiTensorProduct.piFunEquiv`. -/
noncomputable def qubitTensorEquiv (n : ℕ) :
    QubitSpace n ≃ₗ[ℂ] (⨂[ℂ] _ : Fin n, (Bool → ℂ)) :=
  (WithLp.linearEquiv 2 ℂ ((Fin n → Bool) → ℂ) : QubitSpace n ≃ₗ[ℂ] ((Fin n → Bool) → ℂ)).trans
    (PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin n ↦ Bool)).symm

/-- Definitional expansion of `qubitTensorEquiv`. -/
theorem qubitTensorEquiv_def (n : ℕ) :
    qubitTensorEquiv n =
      (WithLp.linearEquiv 2 ℂ ((Fin n → Bool) → ℂ)).trans
        (PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin n ↦ Bool)).symm := by
  rw [qubitTensorEquiv]

/-- Pure rank-$1$ product state $a^{(1)} \otimes \cdots \otimes a^{(n)}$ in `QubitSpace n`
associated with factor vectors $a : \mathrm{Fin}\,n \to \mathrm{Bool} \to \mathbb{C}$. -/
noncomputable def pureQubitState {n : ℕ} (a : Fin n → Bool → ℂ) : QubitSpace n :=
  WithLp.toLp 2 (Matrix.outerProd a)

/-- Unapplied definitional form of `pureQubitState`. -/
theorem pureQubitState_def {n : ℕ} (a : Fin n → Bool → ℂ) :
    pureQubitState a = WithLp.toLp 2 (Matrix.outerProd a) := by
  rw [pureQubitState]

/-- Coordinate amplitude of `pureQubitState a` at a computational basis bitstring $x$. -/
@[simp, grind =]
theorem pureQubitState_apply {n : ℕ} (a : Fin n → Bool → ℂ) (x : Fin n → Bool) :
    (pureQubitState a).ofLp x = ∏ i : Fin n, a i (x i) := by
  rw [pureQubitState, WithLp.ofLp_toLp, Matrix.outerProd_apply]

/-- Under `qubitTensorEquiv`, `pureQubitState a` corresponds to the pure tensor `⨂ₜ[ℂ] i, a i`. -/
@[simp]
theorem qubitTensorEquiv_pureQubitState {n : ℕ} (a : Fin n → Bool → ℂ) :
    qubitTensorEquiv n (pureQubitState a) = ⨂ₜ[ℂ] i, a i := by
  have heq : Matrix.outerProd a = PiTensorProduct.coordSegreMap ℂ (fun _ : Fin n ↦ Bool) a := by
    ext x
    rw [Matrix.outerProd_apply, PiTensorProduct.coordSegreMap_apply]
  rw [qubitTensorEquiv_def, pureQubitState_def, LinearEquiv.trans_apply]
  change (PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin n ↦ Bool)).symm
    (Matrix.outerProd a) = ⨂ₜ[ℂ] i, a i
  rw [heq]
  exact PiTensorProduct.piFunEquiv_symm_coordSegreMap a

/-- Inverse image of a pure tensor `⨂ₜ[ℂ] i, a i` under `qubitTensorEquiv`. -/
@[simp]
theorem qubitTensorEquiv_symm_tprod {n : ℕ} (a : Fin n → Bool → ℂ) :
    (qubitTensorEquiv n).symm (⨂ₜ[ℂ] i, a i) = pureQubitState a :=
  (qubitTensorEquiv n).symm_apply_eq.mpr (qubitTensorEquiv_pureQubitState a).symm

/-- Single-qubit computational basis vector $|b\rangle \in \mathrm{Bool} \to \mathbb{C}$. -/
def qubitBasisVec (b : Bool) : Bool → ℂ :=
  fun x ↦ if x = b then 1 else 0

/-- Unapplied definitional expansion of `qubitBasisVec`. -/
theorem qubitBasisVec_def (b : Bool) :
    qubitBasisVec b = fun x ↦ if x = b then 1 else 0 := by
  ext x
  delta qubitBasisVec
  rfl

/-- Coordinate evaluation of `qubitBasisVec`. -/
@[simp, grind =]
theorem qubitBasisVec_apply (b x : Bool) :
    qubitBasisVec b x = if x = b then 1 else 0 := by
  delta qubitBasisVec
  rfl

/-- Every computational basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$ equals the pure product
state $\bigotimes_{i=1}^n |x_i\rangle$. -/
theorem ket_eq_pureQubitState {n : ℕ} (x : Fin n → Bool) :
    ket x = pureQubitState (fun i ↦ qubitBasisVec (x i)) := by
  ext y
  rw [ket_apply, pureQubitState_apply]
  by_cases h : y = x
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-- Inner product of two pure product states in `QubitSpace n` factors across the $n$ qubits:
$\langle \psi_p | \psi_q \rangle = \prod_{i=1}^n \langle a_p^{(i)}, a_q^{(i)} \rangle$. -/
theorem inner_pureQubitState {n : ℕ} (a b : Fin n → Bool → ℂ) :
    ⟪pureQubitState a, pureQubitState b⟫_ℂ =
      ∏ i : Fin n, ∑ x : Bool, starRingEnd ℂ (a i x) * b i x := by
  rw [PiLp.inner_apply]
  have hterm : ∀ x : Fin n → Bool,
      ⟪(pureQubitState a).ofLp x, (pureQubitState b).ofLp x⟫_ℂ =
        Matrix.outerProd (fun i s ↦ starRingEnd ℂ (a i s) * b i s) x := fun x ↦ by
    simp only [RCLike.inner_apply, pureQubitState_apply, Matrix.outerProd_apply, map_prod,
      Finset.prod_mul_distrib, mul_comm]
  simp_rw [hterm]
  exact Matrix.sum_outerProd (fun i s ↦ starRingEnd ℂ (a i s) * b i s)

/-- Norm of a pure product state in `QubitSpace n` factors as the product of the Euclidean norms of
its single-qubit factors. -/
theorem norm_pureQubitState {n : ℕ} (a : Fin n → Bool → ℂ) :
    ‖pureQubitState a‖ =
      ∏ i : Fin n, Real.sqrt (∑ x : Bool, ‖a i x‖ ^ 2) := by
  have hsq_factor : ∀ i : Fin n,
      0 ≤ ∑ x : Bool, ‖a i x‖ ^ 2 := fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖pureQubitState a‖ ^ 2 =
      (∏ i : Fin n, Real.sqrt (∑ x : Bool, ‖a i x‖ ^ 2)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.prod_pow]
    have hprod : (∏ i : Fin n, Real.sqrt (∑ x : Bool, ‖a i x‖ ^ 2) ^ 2) =
        ∏ i : Fin n, ∑ x : Bool, ‖a i x‖ ^ 2 :=
      Finset.prod_congr rfl fun i _ ↦ Real.sq_sqrt (hsq_factor i)
    rw [hprod, ← Matrix.sum_outerProd (fun i x ↦ ‖a i x‖ ^ 2)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [pureQubitState_apply, Matrix.outerProd_apply, norm_prod, Finset.prod_pow]
  have hrhs_nn : 0 ≤ ∏ i : Fin n, Real.sqrt (∑ x : Bool, ‖a i x‖ ^ 2) :=
    Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _
  exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq

/-- Factor-matrix CP representation $\{A^{(1)}, \dots, A^{(n)}\}$ of rank $R$ for an $n$-qubit
tensor, where each $A^{(i)} \in \mathbb{C}^{\mathrm{Bool} \times \mathrm{Fin}\,R}$ has $2$ rows and
$R$ columns. -/
abbrev CPFactorData (n R : ℕ) : Type :=
  Fin n → Matrix Bool (Fin R) ℂ

/-- Evaluates a rank-$R$ CP factor-matrix tuple $A = \{A^{(1)}, \dots, A^{(n)}\}$ to the $n$-qubit
state $\sum_{r=1}^R a_r^{(1)} \otimes \cdots \otimes a_r^{(n)} \in \mathrm{QubitSpace}(n)$. -/
noncomputable def cpEval {n R : ℕ} (A : CPFactorData n R) : QubitSpace n :=
  ∑ r : Fin R, pureQubitState (fun i b ↦ A i b r)

/-- Unapplied definitional expansion of `cpEval`. -/
theorem cpEval_def {n R : ℕ} (A : CPFactorData n R) :
    cpEval A = ∑ r : Fin R, pureQubitState (fun i b ↦ A i b r) := by
  rw [cpEval]

/-- Coordinate amplitude of `cpEval A` at bitstring $x$:
$\sum_{r=1}^R \prod_{i=1}^n A^{(i)}_{x_i, r}$ (`eq:cp`). -/
@[simp, grind =]
theorem cpEval_apply {n R : ℕ} (A : CPFactorData n R) (x : Fin n → Bool) :
    (cpEval A).ofLp x = ∑ r : Fin R, ∏ i : Fin n, A i (x i) r := by
  simp [cpEval_def]

/-- Evaluating a rank-$0$ CP factor-matrix representation yields the zero vector. -/
@[simp]
theorem cpEval_zero_rank {n : ℕ} (A : CPFactorData n 0) :
    cpEval A = 0 := by
  simp [cpEval_def]

/-- Canonical polyadic (CP) rank of an $n$-qubit state $\psi \in \mathrm{QubitSpace}(n)$, defined
via `PiTensorProduct.tensorRank` along `qubitTensorEquiv n`. -/
noncomputable def cpRank {n : ℕ} (ψ : QubitSpace n) : ℕ :=
  PiTensorProduct.tensorRank ℂ (fun _ : Fin n ↦ Bool → ℂ) (qubitTensorEquiv n ψ)

/-- Definitional expansion of `cpRank`. -/
theorem cpRank_def {n : ℕ} (ψ : QubitSpace n) :
    cpRank ψ = PiTensorProduct.tensorRank ℂ (fun _ : Fin n ↦ Bool → ℂ) (qubitTensorEquiv n ψ) := by
  rw [cpRank]

/-- Predicate asserting that $\psi \in \mathrm{QubitSpace}(n)$ admits a CP decomposition with at
most $R$ rank-$1$ terms. -/
def HasCPRankAtMost {n : ℕ} (R : ℕ) (ψ : QubitSpace n) : Prop :=
  ∃ A : CPFactorData n R, cpEval A = ψ

/-- Unfolding characterization of `HasCPRankAtMost`. -/
@[simp, grind =]
theorem hasCPRankAtMost_iff {n R : ℕ} {ψ : QubitSpace n} :
    HasCPRankAtMost R ψ ↔ ∃ A : CPFactorData n R, cpEval A = ψ := by
  rw [HasCPRankAtMost]

/-- Equivalence between `HasCPRankAtMost R ψ` and `PiTensorProduct.HasTensorRankAtMost` under
`qubitTensorEquiv n`. -/
theorem hasCPRankAtMost_iff_hasTensorRankAtMost {n R : ℕ} {ψ : QubitSpace n} :
    HasCPRankAtMost R ψ ↔
      PiTensorProduct.HasTensorRankAtMost ℂ (fun _ : Fin n ↦ Bool → ℂ) R
        (qubitTensorEquiv n ψ) := by
  rw [hasCPRankAtMost_iff, PiTensorProduct.hasTensorRankAtMost_iff]
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨fun r i b ↦ A i b r, ?_⟩
    simp [cpEval_def, map_sum]
  · rintro ⟨f, hf⟩
    refine ⟨fun i ↦ Matrix.of (fun b r ↦ f r i b), ?_⟩
    apply (qubitTensorEquiv n).injective
    simpa [cpEval_def, map_sum] using hf

/-- For $n \ge 1$, `cpRank ψ ≤ R` holds if and only if `HasCPRankAtMost R ψ`. -/
theorem cpRank_le_iff {n R : ℕ} [NeZero n] {ψ : QubitSpace n} :
    cpRank ψ ≤ R ↔ HasCPRankAtMost R ψ := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [cpRank_def, PiTensorProduct.tensorRank_le_iff, hasCPRankAtMost_iff_hasTensorRankAtMost]

/-- Every state of the form `cpEval A` for $A : \mathrm{CPFactorData}\,n\,R$ has `cpRank ≤ R` when
$n \ge 1$. -/
theorem cpRank_cpEval_le {n R : ℕ} [NeZero n] (A : CPFactorData n R) :
    cpRank (cpEval A) ≤ R :=
  cpRank_le_iff.mpr ⟨A, rfl⟩

/-- For $n \ge 1$, `cpRank ψ = 0` holds if and only if $\psi = 0$. -/
@[simp]
theorem cpRank_eq_zero_iff {n : ℕ} [NeZero n] {ψ : QubitSpace n} :
    cpRank ψ = 0 ↔ ψ = 0 := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [cpRank_def, PiTensorProduct.tensorRank_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

/-- Every pure product state has `cpRank ≤ 1` for $n \ge 1$. -/
theorem cpRank_pureQubitState_le_one {n : ℕ} [NeZero n] (a : Fin n → Bool → ℂ) :
    cpRank (pureQubitState a) ≤ 1 := by
  rw [cpRank_le_iff]
  exact ⟨fun i ↦ Matrix.of (fun b _ ↦ a i b), by simp [cpEval_def]⟩

/-- For $n \ge 1$, a nonzero pure product state has `cpRank = 1`. -/
theorem cpRank_pureQubitState_eq_one {n : ℕ} [NeZero n] {a : Fin n → Bool → ℂ}
    (ha : ∀ i, a i ≠ 0) :
    cpRank (pureQubitState a) = 1 := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [cpRank_def, PiTensorProduct.tensorRank_eq_one_iff]
  exact ⟨a, ha, (qubitTensorEquiv_pureQubitState a).symm⟩

/-- Every computational basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$ has `cpRank = 1` for
$n \ge 1$. -/
@[simp]
theorem cpRank_ket {n : ℕ} [NeZero n] (x : Fin n → Bool) :
    cpRank (ket x) = 1 := by
  rw [ket_eq_pureQubitState]
  refine cpRank_pureQubitState_eq_one fun i h0 ↦ ?_
  have := congr_fun h0 (x i)
  simp at this

/-- Subadditivity of `cpRank`: for $n \ge 1$, `cpRank (ψ + φ) ≤ cpRank ψ + cpRank φ`. -/
theorem cpRank_add_le {n : ℕ} [NeZero n] (ψ φ : QubitSpace n) :
    cpRank (ψ + φ) ≤ cpRank ψ + cpRank φ := by
  obtain ⟨A, hA⟩ := cpRank_le_iff.mp (le_refl (cpRank ψ))
  obtain ⟨B, hB⟩ := cpRank_le_iff.mp (le_refl (cpRank φ))
  rw [cpRank_le_iff]
  refine ⟨fun i ↦ Matrix.of (fun b r ↦
      Fin.addCases (fun r₁ ↦ A i b r₁) (fun r₂ ↦ B i b r₂) r), ?_⟩
  have hcalc :
      cpEval (fun i ↦ Matrix.of (fun b r ↦
          Fin.addCases (fun r₁ ↦ A i b r₁) (fun r₂ ↦ B i b r₂) r)) =
        cpEval A + cpEval B := by
    ext x
    simp [cpEval_apply, Fin.sum_univ_add]
  rw [hcalc, hA, hB]

/-- Scalar multiplication bound for `cpRank`: for $n \ge 1$, `cpRank (c • ψ) ≤ cpRank ψ`. -/
theorem cpRank_smul_le {n : ℕ} [NeZero n] (c : ℂ) (ψ : QubitSpace n) :
    cpRank (c • ψ) ≤ cpRank ψ := by
  obtain ⟨A, hA⟩ := cpRank_le_iff.mp (le_refl (cpRank ψ))
  rw [cpRank_le_iff]
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  refine ⟨fun i ↦ Matrix.of (fun b r ↦ if i = i₀ then c * A i b r else A i b r), ?_⟩
  have hcalc :
      cpEval (fun i ↦ Matrix.of (fun b r ↦ if i = i₀ then c * A i b r else A i b r)) =
        c • cpEval A := by
    ext x
    simp only [cpEval_apply, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [hcalc, hA]

/-- Nonzero scalar multiplication preserves `cpRank` for $n \ge 1$. -/
@[simp]
theorem cpRank_smul_of_ne_zero {n : ℕ} [NeZero n] {c : ℂ} (hc : c ≠ 0) (ψ : QubitSpace n) :
    cpRank (c • ψ) = cpRank ψ := by
  apply le_antisymm (cpRank_smul_le c ψ)
  calc cpRank ψ = cpRank (c⁻¹ • (c • ψ)) := by rw [inv_smul_smul₀ hc]
    _ ≤ cpRank (c • ψ) := cpRank_smul_le c⁻¹ (c • ψ)

/-- Finite-sum subadditivity of `cpRank`: a linear combination of $l$ states of rank at most $r_k$
has `cpRank` at most $\sum_k r_k$. -/
theorem cpRank_sum_le {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι) (f : ι → QubitSpace n) :
    cpRank (∑ k ∈ s, f k) ≤ ∑ k ∈ s, cpRank (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (cpRank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- A linear combination of at most $l$ computational basis states in `QubitSpace n` ($n \ge 1$) has
`cpRank` at most $l$. -/
theorem cpRank_sum_smul_ket_le {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (x : ι → Fin n → Bool) :
    cpRank (∑ k ∈ s, c k • ket (x k)) ≤ s.card := by
  calc cpRank (∑ k ∈ s, c k • ket (x k))
      ≤ ∑ k ∈ s, cpRank (c k • ket (x k)) := cpRank_sum_le s _
    _ ≤ ∑ _k ∈ s, 1 := Finset.sum_le_sum fun k _ ↦ (cpRank_smul_le _ _).trans (by simp)
    _ = s.card := by simp


/-! ### 2. Quantum circuit evolution, low-rank simulation, and state fidelity (§4.1 & §4.3) -/

/-- Exact quantum state fidelity $\mathcal{F}(|\psi_P\rangle, |\psi_T\rangle) =
|\langle \psi_P | \psi_T \rangle|^2$ (`low-rank.tex` eq. 4.10). -/
@[expose] noncomputable def stateFidelity {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψP ψT : H) : ℝ :=
  ‖⟪ψP, ψT⟫_ℂ‖ ^ 2

/-- Unapplied definitional expansion of `stateFidelity`. -/
theorem stateFidelity_def {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψP ψT : H) :
    stateFidelity ψP ψT = ‖⟪ψP, ψT⟫_ℂ‖ ^ 2 :=
  rfl

/-- Nonnegativity of `stateFidelity`. -/
theorem stateFidelity_nonneg {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψP ψT : H) :
    0 ≤ stateFidelity ψP ψT :=
  sq_nonneg _

/-- Symmetry $\mathcal{F}(\psi_P, \psi_T) = \mathcal{F}(\psi_T, \psi_P)$ of `stateFidelity`. -/
theorem stateFidelity_comm {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψP ψT : H) :
    stateFidelity ψP ψT = stateFidelity ψT ψP := by
  rw [stateFidelity_def, stateFidelity_def, ← inner_conj_symm, RCLike.norm_conj]

/-- On normalized states, `stateFidelity ψP ψT ≤ 1` by Cauchy–Schwarz. -/
theorem stateFidelity_le_one {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψP ψT : H} (hP : IsNormalizedState ψP) (hT : IsNormalizedState ψT) :
    stateFidelity ψP ψT ≤ 1 := by
  rw [stateFidelity_def]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) ψP ψT
  rw [hP.norm_eq_one, hT.norm_eq_one, mul_one] at hcs
  nlinarith [norm_nonneg ⟪ψP, ψT⟫_ℂ]

/-- Self-fidelity of a unit-norm vector equals $1$. -/
@[simp]
theorem stateFidelity_self_of_norm_eq_one {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ψ : H} (hψ : ‖ψ‖ = 1) :
    stateFidelity ψ ψ = 1 := by
  rw [stateFidelity_def, inner_self_eq_norm_sq_to_K, hψ]
  simp

/-- Self-fidelity of a normalized state equals $1$. -/
theorem stateFidelity_self_of_normalized {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ψ : H} (hψ : IsNormalizedState ψ) :
    stateFidelity ψ ψ = 1 :=
  stateFidelity_self_of_norm_eq_one hψ.norm_eq_one

/-- Unitary invariance of `stateFidelity`: applying a linear isometry equivalence $U$ to both states
leaves their fidelity unchanged (`appendix.tex` eq. A.6). -/
@[simp]
theorem stateFidelity_map_unitary {H H' : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SeminormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (ψP ψT : H) :
    stateFidelity (U ψP) (U ψT) = stateFidelity ψP ψT := by
  rw [stateFidelity_def, stateFidelity_def, U.inner_map_map]

/-- Exact $k$-layer intermediate state $|\psi_P(k)\rangle = U^{(k)} \cdots U^{(1)} |\psi_0\rangle$
of a depth-$D$ circuit $U^{(1)}, \dots, U^{(D)}$. -/
@[expose] def circuitEvolution {H : Type*} (D : ℕ) (U : Fin D → H → H) (ψ₀ : H) :
    ∀ k : ℕ, k ≤ D → H
  | 0, _ => ψ₀
  | k + 1, hk => U ⟨k, hk⟩ (circuitEvolution D U ψ₀ k (Nat.le_of_succ_le hk))

/-- Base step $k = 0$ of `circuitEvolution`. -/
@[simp]
theorem circuitEvolution_zero {H : Type*} (D : ℕ) (U : Fin D → H → H) (ψ₀ : H) (h0 : 0 ≤ D) :
    circuitEvolution D U ψ₀ 0 h0 = ψ₀ :=
  rfl

/-- Inductive layer step of `circuitEvolution`. -/
@[simp]
theorem circuitEvolution_succ {H : Type*} (D : ℕ) (U : Fin D → H → H) (ψ₀ : H)
    (k : ℕ) (hk : k + 1 ≤ D) :
    circuitEvolution D U ψ₀ (k + 1) hk =
      U ⟨k, hk⟩ (circuitEvolution D U ψ₀ k (Nat.le_of_succ_le hk)) :=
  rfl

/-- Rank-truncated simulation trajectory $|\psi_T(k)\rangle$ of Algorithm 1 (`alg:qsimlowrank`):
at each layer $k$, applies $U^{(k)}$ and invokes `reduce` only if `cpRank` exceeds `rMax`. -/
@[expose] noncomputable def simEvolution {n : ℕ} (D : ℕ)
    (U : Fin D → QubitSpace n → QubitSpace n)
    (rMax : ℕ) (reduce : QubitSpace n → QubitSpace n) (ψ₀ : QubitSpace n) :
    ∀ k : ℕ, k ≤ D → QubitSpace n
  | 0, _ => ψ₀
  | k + 1, hk =>
      let φ := U ⟨k, hk⟩ (simEvolution D U rMax reduce ψ₀ k (Nat.le_of_succ_le hk))
      if cpRank φ ≤ rMax then φ else reduce φ

/-- Base step $k = 0$ of `simEvolution`. -/
@[simp]
theorem simEvolution_zero {n : ℕ} (D : ℕ) (U : Fin D → QubitSpace n → QubitSpace n)
    (rMax : ℕ) (reduce : QubitSpace n → QubitSpace n) (ψ₀ : QubitSpace n) (h0 : 0 ≤ D) :
    simEvolution D U rMax reduce ψ₀ 0 h0 = ψ₀ :=
  rfl

/-- Inductive step of `simEvolution`. -/
theorem simEvolution_succ {n : ℕ} (D : ℕ) (U : Fin D → QubitSpace n → QubitSpace n)
    (rMax : ℕ) (reduce : QubitSpace n → QubitSpace n) (ψ₀ : QubitSpace n)
    (k : ℕ) (hk : k + 1 ≤ D) :
    simEvolution D U rMax reduce ψ₀ (k + 1) hk =
      let φ := U ⟨k, hk⟩ (simEvolution D U rMax reduce ψ₀ k (Nat.le_of_succ_le hk))
      if cpRank φ ≤ rMax then φ else reduce φ :=
  rfl

/-- When `reduce` enforces `cpRank (reduce φ) ≤ rMax` and the input satisfies `cpRank ψ₀ ≤ rMax`,
every intermediate state of `simEvolution` has `cpRank ≤ rMax` (`alg:qsimlowrank` invariant). -/
theorem cpRank_simEvolution_le {n : ℕ} (D : ℕ) (U : Fin D → QubitSpace n → QubitSpace n)
    (rMax : ℕ) (reduce : QubitSpace n → QubitSpace n)
    (hred : ∀ φ, cpRank (reduce φ) ≤ rMax) {ψ₀ : QubitSpace n} (h0 : cpRank ψ₀ ≤ rMax)
    (k : ℕ) (hk : k ≤ D) :
    cpRank (simEvolution D U rMax reduce ψ₀ k hk) ≤ rMax := by
  cases k with
  | zero => exact h0
  | succ k =>
    rw [simEvolution_succ]
    dsimp only
    split_ifs with hφ
    · exact hφ
    · exact hred _

/-- When every exact intermediate state of `circuitEvolution` already has `cpRank ≤ rMax`,
`simEvolution` coincides identically with `circuitEvolution` (zero truncation error). -/
theorem simEvolution_eq_circuitEvolution_of_cpRank_le {n : ℕ} (D : ℕ)
    (U : Fin D → QubitSpace n → QubitSpace n) (rMax : ℕ)
    (reduce : QubitSpace n → QubitSpace n) (ψ₀ : QubitSpace n)
    (hrank : ∀ (k : ℕ) (hk : k ≤ D), cpRank (circuitEvolution D U ψ₀ k hk) ≤ rMax)
    (k : ℕ) (hk : k ≤ D) :
    simEvolution D U rMax reduce ψ₀ k hk = circuitEvolution D U ψ₀ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [simEvolution_succ, ih (Nat.le_of_succ_le hk)]
    have hle : cpRank (U ⟨k, hk⟩ (circuitEvolution D U ψ₀ k (Nat.le_of_succ_le hk))) ≤ rMax :=
      hrank (k + 1) hk
    simp [hle]

/-- Per-layer local fidelity $f_i = |\langle \psi_T(i) | U^{(i)} | \psi_T(i-1) \rangle|^2$
(`low-rank.tex` eq. 4.11). -/
@[expose] noncomputable def localFidelity {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (D : ℕ) (U : Fin D → H → H) (ψT : ∀ k : ℕ, k ≤ D → H) (i : Fin D) :
    ℝ :=
  stateFidelity (ψT (i.1 + 1) i.2) (U i (ψT i.1 i.2.le))

/-- Unfolding formula for `localFidelity`. -/
@[simp]
theorem localFidelity_apply {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : ℕ) (U : Fin D → H → H) (ψT : ∀ k : ℕ, k ≤ D → H) (i : Fin D) :
    localFidelity D U ψT i =
      ‖⟪ψT (i.1 + 1) i.2, U i (ψT i.1 i.2.le)⟫_ℂ‖ ^ 2 :=
  rfl


end Papers.arxiv_2104_11396
