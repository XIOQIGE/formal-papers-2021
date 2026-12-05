module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Takeuchi, Yasuhiro Takahashi, Tomoyuki
   Morimae, Seiichiro Tani, "Divide-and-conquer verification method for noisy intermediate-scale
   quantum computation", arXiv:2109.14928, https://arxiv.org/abs/2109.14928, DOI:
   https://doi.org/10.22331/q-2022-07-07-758. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14928.SampleComplexity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section IV: Two-Qubit Linear Graph State, Gate-Error Analysis, and Non-Vacuity Witness

Formalizes the mathematical statements of Section IV (`\label{addIV}`, `main.tex:484-540`) of
Takeuchi, Takahashi, Morimae, and Tani, *Divide-and-conquer verification method for noisy
intermediate-scale quantum computation* (`arXiv:2109.14928`), together with a depolarizing CPTP
noise model and an unconditional non-degenerate joint-hypothesis non-vacuity witness for Theorem 1.

## Main definitions

* `controlledHadamard`, `twoQubitCZ`: the controlled-Hadamard gate
  `CH = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ H` and two-qubit `CZ` gate on `Bool × Bool`.
* `twoQubitGraphCircuit`, `twoQubitPartition`, `twoQubitGraphDecomp`: the 2-qubit circuit
  preparing `|ψ_t⟩ = CZ |+⟩^{⊗ 2}`, the bipartition `A = {0}`, and its explicit `D = 1`
  bipartite `CZ` decomposition.
* `depolarizingChannel`: the depolarizing CPTP channel
  `X ↦ (1 - p) U X U† + (p / d) Tr(X) I`.

## Main results

* `linear_graph_gate_count`, `linear_graph_elementary_gate_bound`: for `n ≥ 2`, composing
  `21 n - 25 = (13 n - 15) + (8 n - 10)` noisy CPTP elementary gates each within diamond distance
  `1 / (640 (21 n - 25))` yields total diamond-norm error at most `1 / 640 = (1/10) / 4^(1 + 2)`
  (`main.tex:488-491`).
* `fig5_cz_identity`, `fig5_ch_identity`: the Fig. 5 circuit-simplification identities
  `(I ⊗ X) CZ (Z ⊗ X) = CZ` and `CH (X ⊗ I) CH (X ⊗ I) = I ⊗ H` (`main.tex:498`).
* `twoQubitGraphState_cross_reduction`: the cross-term reduction identity relating
  `Q_{i,j}† (Z₁^{k₁} ⊗ Z₂^{k₂}) Q_{i',j'}` to `(-1)^{i' k₁ + j' k₂}` times
  `Q_{i⊕i', j⊕j'}† (Z₁^{k₁} ⊗ Z₂^{k₂}) Q_{0,0}` (`main.tex:515-517`).
* `twoQubitGraphState_fidelity_eq`: Eq. `(\ref{ex1})` (`main.tex:510`), expressing
  `⟨ψ_t|ρ|ψ_t⟩` for `|ψ_t⟩ = CZ |+⟩^{⊗ 2}` as a 4-term sum over `i, j ∈ {0, 1}`.
* `twoQubitGraphState_stabilizers`: the four stabilizer operators `I ⊗ I`, `Z ⊗ X`, `X ⊗ Z`, and
  `Y ⊗ Y` of `CZ |+⟩^{⊗ 2}` (`main.tex:535`).
* `isCPTP_depolarizingChannel`, `diamondNorm_unitaryChannel_sub_depolarizingChannel_le`,
  `depolarizingChannel_ne_unitaryChannel`: CPTP property, `≤ 2 p` diamond-distance bound, and
  strict non-unitarity of the depolarizing noise model.
* `theorem_divide_and_conquer_verification_nonvacuous`: unconditional non-degenerate witness for
  Theorem 1 (`theorem_divide_and_conquer_verification`) on `|ψ_t⟩ = CZ |+⟩^{⊗ 2}` with strictly
  noisy depolarizing subcircuits and a mixed state of fidelity `17 / 20 ∈ (0, 1)`.
-/

namespace Papers.arxiv_2109_14928

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

public section

/-! ### Section IV: Linear-graph elementary gate error analysis (`main.tex:488-491`) -/

/-- Total elementary gate count `(13 n - 15) + (8 n - 10) = 21 n - 25` for `n ≥ 2`
(`main.tex:490-491`). -/
theorem linear_graph_gate_count (n : ℕ) (hn : 2 ≤ n) :
    (13 * n - 15) + (8 * n - 10) = 21 * n - 25 := by
  omega

private theorem list_sum_zipWith_le {α : Type*} (f : α → α → ℝ) (B : ℝ)
    (l₁ l₂ : List α) (hlen : l₁.length = l₂.length)
    (h : ∀ (k : ℕ) (h₁ : k < l₁.length) (h₂ : k < l₂.length), f l₁[k] l₂[k] ≤ B) :
    (List.zipWith f l₁ l₂).sum ≤ (l₁.length : ℝ) * B := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a r₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b r₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      have hhead : f a b ≤ B := h 0 (by simp) (by simp)
      have htail : (List.zipWith f r₁ r₂).sum ≤ (r₁.length : ℝ) * B :=
        ih r₂ hlen fun k hk₁ hk₂ ↦ h (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂)
      linarith

/-- Linear-graph elementary-gate threshold (`main.tex:488-491`): when `n ≥ 2` and a divided
subcircuit is composed of `21 n - 25` CPTP elementary gates each within diamond distance
`1 / (640 (21 n - 25))` of its ideal gate, the full subcircuit lies within diamond distance
`1 / 640 = (1/10) / 4^(1 + 2)` (the `ε = 0.1, D = 1` threshold of Theorem 1). -/
theorem linear_graph_elementary_gate_bound {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (hn : 2 ≤ n)
    (Ds Es : List (Superoperator ι ι))
    (hlenD : Ds.length = 21 * n - 25) (hlenE : Es.length = 21 * n - 25)
    (hD : ∀ Φ ∈ Ds, IsCPTP Φ) (hE : ∀ Ψ ∈ Es, IsCPTP Ψ)
    (hgate : ∀ (k : ℕ) (hkD : k < Ds.length) (hkE : k < Es.length),
      diamondNorm (Ds[k] - Es[k]) ≤ 1 / (640 * ((21 * n - 25 : ℕ) : ℝ))) :
    diamondNorm (composeChannels Ds - composeChannels Es) ≤
      (1 / 10 : ℝ) / (4 : ℝ) ^ (1 + 2) := by
  have hlen : Ds.length = Es.length := hlenD.trans hlenE.symm
  have hpos : (0 : ℝ) < ((21 * n - 25 : ℕ) : ℝ) := by
    have : 0 < 21 * n - 25 := by omega
    exact Nat.cast_pos.mpr this
  have hcomp := diamondNorm_composeChannels_sub_le Ds Es hlen hD hE
  have hsum := list_sum_zipWith_le (fun D E ↦ diamondNorm (D - E))
    (1 / (640 * ((21 * n - 25 : ℕ) : ℝ))) Ds Es hlen hgate
  rw [hlenD] at hsum
  have heq : ((21 * n - 25 : ℕ) : ℝ) * (1 / (640 * ((21 * n - 25 : ℕ) : ℝ))) =
      (1 / 10 : ℝ) / (4 : ℝ) ^ (1 + 2) := by
    have hne : ((21 * n - 25 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
    field_simp [hne]
    norm_num
  linarith

/-! ### Fig. 5 caption gate identities (`main.tex:498`) -/

/-- Two-qubit controlled-`Z` matrix on `Bool × Bool`. -/
def twoQubitCZ : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.diagonal fun p ↦ if p.1 && p.2 then (-1 : ℂ) else 1

/-- Controlled-Hadamard gate `CH = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ H` (`main.tex:498`). -/
noncomputable def controlledHadamard : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  ketZeroProj ⊗ₖ (1 : Matrix Bool Bool ℂ) + (1 - ketZeroProj) ⊗ₖ Gate.hadamardMatrix

/-- First Fig. 5 simplification identity (`main.tex:498`): `(I ⊗ X) CZ (Z ⊗ X) = CZ`. -/
theorem fig5_cz_identity :
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliX) * twoQubitCZ * (pauliZ ⊗ₖ pauliX) = twoQubitCZ := by
  ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, twoQubitCZ,
    Matrix.diagonal_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, pauliX_apply, pauliZ_apply]
  cases y₁ <;> cases y₂ <;> cases x₁ <;> cases x₂ <;> simp

/-- Second Fig. 5 simplification identity (`main.tex:498`):
`CH (X ⊗ I) CH (X ⊗ I) = I ⊗ H`. -/
theorem fig5_ch_identity :
    controlledHadamard * (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        controlledHadamard * (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      (1 : Matrix Bool Bool ℂ) ⊗ₖ Gate.hadamardMatrix := by
  have hXket0 : pauliX * ketZeroProj * pauliX = 1 - ketZeroProj := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, pauliX_apply, ketZeroProj_apply]
  have hXket1 : pauliX * (1 - ketZeroProj) * pauliX = ketZeroProj := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, pauliX_apply, ketZeroProj_apply]
  have hconj :
      (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlledHadamard *
          (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
        (1 - ketZeroProj) ⊗ₖ (1 : Matrix Bool Bool ℂ) + ketZeroProj ⊗ₖ Gate.hadamardMatrix := by
    unfold controlledHadamard
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hXket0, hXket1]
  have h01 : ketZeroProj * (1 - ketZeroProj) = 0 := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.mul_apply, ketZeroProj_apply]
  have h10 : (1 - ketZeroProj) * ketZeroProj = 0 := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.mul_apply, ketZeroProj_apply]
  have h00 : ketZeroProj * ketZeroProj = ketZeroProj := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.mul_apply, ketZeroProj_apply]
  have h11 : (1 - ketZeroProj) * (1 - ketZeroProj) = 1 - ketZeroProj := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.mul_apply, ketZeroProj_apply]
  calc controlledHadamard * (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
          controlledHadamard * (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ))
      = controlledHadamard *
          ((pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlledHadamard *
            (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = (ketZeroProj ⊗ₖ (1 : Matrix Bool Bool ℂ) + (1 - ketZeroProj) ⊗ₖ Gate.hadamardMatrix) *
          ((1 - ketZeroProj) ⊗ₖ (1 : Matrix Bool Bool ℂ) +
            ketZeroProj ⊗ₖ Gate.hadamardMatrix) := by
        rw [hconj, controlledHadamard]
    _ = (ketZeroProj * (1 - ketZeroProj)) ⊗ₖ ((1 : Matrix Bool Bool ℂ) * 1) +
        (ketZeroProj * ketZeroProj) ⊗ₖ ((1 : Matrix Bool Bool ℂ) * Gate.hadamardMatrix) +
        ((1 - ketZeroProj) * (1 - ketZeroProj)) ⊗ₖ (Gate.hadamardMatrix * 1) +
        ((1 - ketZeroProj) * ketZeroProj) ⊗ₖ (Gate.hadamardMatrix * Gate.hadamardMatrix) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        abel
    _ = ketZeroProj ⊗ₖ Gate.hadamardMatrix + (1 - ketZeroProj) ⊗ₖ Gate.hadamardMatrix := by
        rw [h01, h00, h11, h10, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.zero_kronecker, Matrix.zero_kronecker, zero_add, add_zero]
    _ = (ketZeroProj + (1 - ketZeroProj)) ⊗ₖ Gate.hadamardMatrix := by
        rw [Matrix.add_kronecker]
    _ = (1 : Matrix Bool Bool ℂ) ⊗ₖ Gate.hadamardMatrix := by
        rw [add_sub_cancel]

/-! ### Section IV: The 2-qubit linear graph state `|ψ_t⟩ = CZ |+⟩^{⊗ 2}` (`main.tex:506-536`) -/

/-- The 2-qubit circuit preparing `|ψ_t⟩ = CZ |+⟩^{⊗ 2}`: Hadamard on qubit 0, Hadamard on
qubit 1, followed by `CZ` on `(0, 1)`. -/
noncomputable def twoQubitGraphCircuit : Circuit 2 :=
  [ ⟨1, Gate.hadamard, ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩⟩,
    ⟨1, Gate.hadamard, ⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩⟩,
    ⟨2, czGate, Function.Embedding.refl (Fin 2)⟩ ]

/-- Every gate in `twoQubitGraphCircuit` belongs to `{single-qubit gates, CZ}`. -/
theorem twoQubitGraphCircuit_isOver :
    twoQubitGraphCircuit.IsOver singleQubitAndCZGateSet := by
  intro g hg
  simp only [twoQubitGraphCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact (mem_singleQubitAndCZGateSet_iff _).mpr (Or.inl rfl)
  · exact (mem_singleQubitAndCZGateSet_iff _).mpr (Or.inl rfl)
  · exact (mem_singleQubitAndCZGateSet_iff _).mpr (Or.inr rfl)

/-- The canonical 1+1 qubit bipartition `A = {0}` of `Fin 2`. -/
def twoQubitPartition : Finset (Fin 2) := {0}

theorem twoQubitPartition_card : twoQubitPartition.card = 1 := by
  decide

theorem twoQubitPartition_compl_card : twoQubitPartitionᶜ.card = 1 := by
  decide

/-- The `CZ`-cut count of `twoQubitGraphCircuit` across `A = {0}` is `D = 1`. -/
theorem czCutCount_twoQubitGraphCircuit :
    czCutCount twoQubitGraphCircuit twoQubitPartition = 1 := by
  have h0 : ¬ isCrossCZ twoQubitPartition
      ⟨1, Gate.hadamard, ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩⟩ := by
    intro h
    have h' := (isCrossCZ_iff _ _).mp h
    have harity : (1 : ℕ) = 2 := congrArg Sigma.fst h'.1
    omega
  have h1 : ¬ isCrossCZ twoQubitPartition
      ⟨1, Gate.hadamard, ⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩⟩ := by
    intro h
    have h' := (isCrossCZ_iff _ _).mp h
    have harity : (1 : ℕ) = 2 := congrArg Sigma.fst h'.1
    omega
  have h2 : isCrossCZ twoQubitPartition ⟨2, czGate, Function.Embedding.refl (Fin 2)⟩ := by
    rw [isCrossCZ_iff]
    refine ⟨rfl, 0, 1, ?_, ?_⟩
    · decide
    · decide
  rw [twoQubitGraphCircuit, czCutCount_cons, czCutCount_cons, czCutCount_cons, czCutCount_nil]
  simp [h0, h1, h2]

/-- Explicit `D = 1` bipartite `CZ` decomposition of `|ψ_t⟩ = CZ |+⟩^{⊗ 2}`:
`v^{(1)} = H`, `v^{(2)} = I`, `w^{(1)} = H`, `w^{(2)} = I`, and one cross-`CZ` at `(0, 0)`. -/
noncomputable def twoQubitGraphDecomp : BipartiteCZDecomp 1 1 1 where
  v := ![Gate.hadamard, 1]
  w := ![Gate.hadamard, 1]
  c := ![0]
  t := ![0]

/-- Equivalence between `Fin 2 → Bool` and `Bool × Bool`. -/
def twoBitEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

/-- Equivalence between `(Fin 1 → Bool) × (Fin 1 → Bool)` and `Bool × Bool`. -/
def oneOneBitEquiv : (Fin 1 → Bool) × (Fin 1 → Bool) ≃ Bool × Bool where
  toFun p := (p.1 0, p.2 0)
  invFun q := (fun _ ↦ q.1, fun _ ↦ q.2)
  left_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext ?_ ?_
    · funext i; exact congrArg a (Subsingleton.elim (0 : Fin 1) i)
    · funext i; exact congrArg b (Subsingleton.elim (0 : Fin 1) i)
  right_inv q := by
    rcases q with ⟨a, b⟩
    rfl

private theorem gate_hadamard_apply (y x : Fin 1 → Bool) :
    (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      Gate.hadamardMatrix (y 0) (x 0) := by
  simp [Gate.hadamard]

private theorem twoQubitGraphCircuit_matrix_apply (y x : Fin 2 → Bool) :
    (Circuit.matrix twoQubitGraphCircuit : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      (if y 0 && y 1 then (-1 : ℂ) else 1) *
        Gate.hadamardMatrix (y 0) (x 0) * Gate.hadamardMatrix (y 1) (x 1) := by
  have hmul : (Circuit.matrix twoQubitGraphCircuit : Matrix _ _ ℂ) =
      (⟨2, czGate, Function.Embedding.refl (Fin 2)⟩ : PlacedGate 2).matrix.val *
        ((⟨1, Gate.hadamard, ⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩⟩ :
            PlacedGate 2).matrix.val *
          (⟨1, Gate.hadamard, ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩⟩ :
            PlacedGate 2).matrix.val) := by
    simp [twoQubitGraphCircuit, Circuit.matrix_cons, Circuit.matrix_nil, Matrix.mul_assoc]
  rw [hmul, Matrix.mul_apply]
  have hcz : ∀ z : Fin 2 → Bool,
      ((⟨2, czGate, Function.Embedding.refl (Fin 2)⟩ : PlacedGate 2).matrix : Matrix _ _ ℂ) y z =
        if y = z then (if y 0 && y 1 then -1 else 1) else 0 := by
    intro z
    rw [PlacedGate.matrix_apply]
    have hcover : ∀ q : Fin 2, (¬ ∃ i : Fin 2, Function.Embedding.refl (Fin 2) i = q) →
        y q = z q := fun q hq ↦ absurd ⟨q, rfl⟩ hq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcover h), czGate_apply]
    have hcomp : ∀ f : Fin 2 → Bool, f ∘ ⇑(Function.Embedding.refl (Fin 2)) = f := fun _ ↦ rfl
    rw [hcomp y, hcomp z]
    by_cases h : y = z
    · subst h; simp
    · simp [h]
  simp_rw [hcz]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte, Matrix.mul_apply]
    let mid : Fin 2 → Bool := ![y 0, x 1]
    rw [Finset.sum_eq_single mid]
    · have hg1 :
          ((⟨1, Gate.hadamard, ⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩⟩ :
              PlacedGate 2).matrix : Matrix _ _ ℂ) y mid =
            Gate.hadamardMatrix (y 1) (x 1) := by
        rw [PlacedGate.matrix_apply]
        have hoff : ∀ q : Fin 2,
            (¬ ∃ i : Fin 1, (⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩ :
              Fin 1 ↪ Fin 2) i = q) → y q = mid q := by
          intro q hq
          fin_cases q
          · rfl
          · exact absurd ⟨0, rfl⟩ hq
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hoff h), gate_hadamard_apply]
        rfl
      have hg0 :
          ((⟨1, Gate.hadamard, ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩⟩ :
              PlacedGate 2).matrix : Matrix _ _ ℂ) mid x =
            Gate.hadamardMatrix (y 0) (x 0) := by
        rw [PlacedGate.matrix_apply]
        have hoff : ∀ q : Fin 2,
            (¬ ∃ i : Fin 1, (⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩ :
              Fin 1 ↪ Fin 2) i = q) → mid q = x q := by
          intro q hq
          fin_cases q
          · exact absurd ⟨0, rfl⟩ hq
          · rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hoff h), gate_hadamard_apply]
        rfl
      rw [hg1, hg0]
      ring
    · intro z _ hz
      by_cases hz0 : y 0 = z 0
      · have hz1 : z 1 ≠ x 1 := by
          intro h1
          apply hz
          funext i
          fin_cases i
          · exact hz0.symm
          · exact h1
        have hzero :
            ((⟨1, Gate.hadamard, ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩⟩ :
                PlacedGate 2).matrix : Matrix _ _ ℂ) z x = 0 := by
          rw [PlacedGate.matrix_apply]
          have hne : ¬ ∀ q : Fin 2,
              (¬ ∃ i : Fin 1, (⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩ :
                Fin 1 ↪ Fin 2) i = q) → z q = x q := by
            intro hall
            exact hz1 (hall 1 (by
              rintro ⟨i, hi⟩
              have hi' : (0 : Fin 2) = 1 := hi
              exact absurd hi' (by decide)))
          simp only [hne, ↓reduceIte]
        rw [hzero, mul_zero]
      · have hzero :
            ((⟨1, Gate.hadamard, ⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩⟩ :
                PlacedGate 2).matrix : Matrix _ _ ℂ) y z = 0 := by
          rw [PlacedGate.matrix_apply]
          have hne : ¬ ∀ q : Fin 2,
              (¬ ∃ i : Fin 1, (⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩ :
                Fin 1 ↪ Fin 2) i = q) → y q = z q := by
            intro hall
            exact hz0 (hall 0 (by
              rintro ⟨i, hi⟩
              have hi' : (1 : Fin 2) = 0 := hi
              exact absurd hi' (by decide)))
          simp only [hne, ↓reduceIte]
        rw [hzero, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  · intro z _ hz
    simp [hz.symm]
  · intro h; exact absurd (mem_univ _) h

/-- `twoQubitGraphDecomp.unitary` matches `Circuit.matrix twoQubitGraphCircuit` under
`twoBitEquiv` / `oneOneBitEquiv`. -/
theorem twoQubitGraphDecomp_unitary_eq_reindexed :
    reindexedUnitary (twoBitEquiv.trans oneOneBitEquiv.symm)
        (Circuit.matrix twoQubitGraphCircuit) =
      twoQubitGraphDecomp.unitary := by
  apply Subtype.ext
  ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  rw [reindexedUnitary_val, reindexedMatrix_apply, twoQubitGraphCircuit_matrix_apply]
  have hdec : (twoQubitGraphDecomp.unitary : Matrix _ _ ℂ) =
      (crossCZ (0 : Fin 1) (0 : Fin 1)).val *
        ((Gate.hadamard : Matrix _ _ ℂ) ⊗ₖ (Gate.hadamard : Matrix _ _ ℂ)) := by
    rw [BipartiteCZDecomp.unitary_succ, BipartiteCZDecomp.unitary_zero]
    have hv1 : twoQubitGraphDecomp.v (Fin.last 1) = 1 := rfl
    have hw1 : twoQubitGraphDecomp.w (Fin.last 1) = 1 := rfl
    have hv0 : twoQubitGraphDecomp.init.v 0 = Gate.hadamard := rfl
    have hw0 : twoQubitGraphDecomp.init.w 0 = Gate.hadamard := rfl
    have hc0 : twoQubitGraphDecomp.c (Fin.last 0) = 0 := rfl
    have ht0 : twoQubitGraphDecomp.t (Fin.last 0) = 0 := rfl
    rw [hv1, hw1, hv0, hw0, hc0, ht0]
    simp
  rw [hdec, Matrix.mul_apply]
  simp_rw [crossCZ_apply]
  rw [Finset.sum_eq_single (y₁, y₂)]
  · simp only [↓reduceIte, Matrix.kroneckerMap_apply, gate_hadamard_apply]
    change (if y₁ 0 && y₂ 0 then (-1 : ℂ) else 1) *
        Gate.hadamardMatrix (y₁ 0) (x₁ 0) * Gate.hadamardMatrix (y₂ 0) (x₂ 0) =
      (if y₁ 0 && y₂ 0 then (-1 : ℂ) else 1) *
        (Gate.hadamardMatrix (y₁ 0) (x₁ 0) * Gate.hadamardMatrix (y₂ 0) (x₂ 0))
    ring
  · intro z _ hz
    simp [hz.symm]
  · intro h; exact absurd (mem_univ _) h

private theorem singleQubit_hadamard_pauliZ_hadamard (a b : Bool) :
    (Gate.hadamardMatrix * pauliZ * Gate.hadamardMatrix) a b = pauliX a b := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Gate.hadamardMatrix, pauliZ_apply, pauliX_apply,
      Bool.false_eq_true, Bool.true_eq_false, Bool.and_false, Bool.and_true, Bool.not_false,
      Bool.not_true, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one, one_mul, neg_mul,
      mul_neg]
  · ring
  · linear_combination 2 * h2
  · linear_combination 2 * h2
  · ring

private theorem singleQubit_decompV_conj (i i' k : Bool) :
    (twoQubitGraphDecomp.decompV (fun _ ↦ i)).val * (pauliZProd (fun _ ↦ k)).val *
        (twoQubitGraphDecomp.decompV (fun _ ↦ i')).valᴴ =
      (if i' && k then (-1 : ℂ) else 1) •
        ((twoQubitGraphDecomp.decompV (fun _ ↦ xor i i')).val *
          (pauliZProd (fun _ ↦ k)).val *
          (twoQubitGraphDecomp.decompV (fun _ ↦ false)).valᴴ) := by
  have hv : ∀ b : Bool, (twoQubitGraphDecomp.decompV (fun _ ↦ b)).val =
      (sigmaZOn (0 : Fin 1) b).val * (Gate.hadamard : Matrix _ _ ℂ) := by
    intro b
    rw [BipartiteCZDecomp.decompV_succ, BipartiteCZDecomp.decompV_zero]
    have hv1 : twoQubitGraphDecomp.v (Fin.last 1) = 1 := rfl
    have hv0 : twoQubitGraphDecomp.init.v 0 = Gate.hadamard := rfl
    have hc0 : twoQubitGraphDecomp.c (Fin.last 0) = 0 := rfl
    rw [hv1, hv0, hc0, one_mul]
    rfl
  have hsf : sigmaZOn (0 : Fin 1) false = 1 := rfl
  have hst : sigmaZOn (0 : Fin 1) true = pauliZOn (0 : Fin 1) := rfl
  have hH_herm : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ =
      (Gate.hadamard : Matrix _ _ ℂ) := by
    ext y x
    simp only [Matrix.conjTranspose_apply, gate_hadamard_apply, Gate.hadamardMatrix]
    cases y 0 <;> cases x 0 <;> simp
  have hZ_herm : ∀ b : Bool, (sigmaZOn (0 : Fin 1) b).valᴴ = (sigmaZOn (0 : Fin 1) b).val := by
    intro b
    cases b
    · rw [hsf]; simp [Matrix.conjTranspose_one]
    · ext y x
      rw [hst]
      simp only [Matrix.conjTranspose_apply, pauliZOn_apply]
      by_cases h : x = y
      · subst h; cases x 0 <;> simp
      · simp [h, Ne.symm h]
  have hHZH : ∀ c : Bool,
      (Gate.hadamard : Matrix _ _ ℂ) * (pauliZProd (fun _ ↦ c)).val *
          (Gate.hadamard : Matrix _ _ ℂ) =
        if c then Matrix.of fun y x : Fin 1 → Bool ↦ pauliX (y 0) (x 0) else 1 := by
    intro c
    ext y x
    cases c
    · have h1 : (pauliZProd (fun _ : Fin 1 ↦ false)).val = 1 := by
        ext a b
        simp [pauliZProd_apply, bitDotSign_eq_prod, Matrix.one_apply]
      have hH2 : Gate.hadamard.val * Gate.hadamard.val = 1 := by
        calc Gate.hadamard.val * Gate.hadamard.val
            = Gate.hadamard.val * Gate.hadamard.valᴴ := by rw [hH_herm]
          _ = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff.mp Gate.hadamard.prop
      rw [h1, Matrix.mul_one, hH2]
      rfl
    · simp only [↓reduceIte, Matrix.of_apply, Matrix.mul_apply]
      rw [← singleQubit_hadamard_pauliZ_hadamard (y 0) (x 0)]
      let he : (Fin 1 → Bool) ≃ Bool :=
        { toFun := fun f ↦ f 0
          invFun := fun b _ ↦ b
          left_inv := fun f ↦ by funext q; exact congrArg f (Subsingleton.elim _ _)
          right_inv := fun _ ↦ rfl }
      rw [← he.symm.sum_comp]
      simp_rw [Matrix.mul_apply, ← he.symm.sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hright : Gate.hadamard.val (he.symm b) x = Gate.hadamardMatrix b (x 0) := by
        rw [gate_hadamard_apply]
        rfl
      rw [hright]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hz : (pauliZProd (fun _ : Fin 1 ↦ true)).val (fun _ ↦ a) (fun _ ↦ b) =
          pauliZ a b := by
        rw [pauliZProd_apply, pauliZ_apply]
        have heq : ((fun _ : Fin 1 ↦ a) = (fun _ ↦ b)) ↔ a = b :=
          ⟨fun h ↦ congrFun h 0, fun h ↦ by subst h; rfl⟩
        by_cases h : a = b
        · subst h
          have hdot : bitDotSign (fun _ : Fin 1 ↦ true) (fun _ ↦ a) = if a then -1 else 1 := by
            rw [bitDotSign_eq_prod]
            simp
          cases a <;> simp [hdot]
        · have hne : (fun _ : Fin 1 ↦ a) ≠ (fun _ ↦ b) := fun h' ↦ h (heq.mp h')
          simp [h, hne]
      have hleft : Gate.hadamard.val y (he.symm a) = Gate.hadamardMatrix (y 0) a := by
        rw [gate_hadamard_apply]
        rfl
      rw [hleft]
      change Gate.hadamardMatrix (y 0) a *
          (pauliZProd (fun _ : Fin 1 ↦ true)).val (fun _ ↦ a) (fun _ ↦ b) =
        Gate.hadamardMatrix (y 0) a * pauliZ a b
      rw [hz]
  rw [hv i, hv i', hv (xor i i'), hv false]
  simp only [Matrix.conjTranspose_mul, hH_herm, hZ_herm]
  have hLHS :
      (sigmaZOn (0 : Fin 1) i).val * (Gate.hadamard : Matrix _ _ ℂ) *
          (pauliZProd (fun _ ↦ k)).val *
          ((Gate.hadamard : Matrix _ _ ℂ) * (sigmaZOn (0 : Fin 1) i').val) =
        (sigmaZOn (0 : Fin 1) i).val *
          ((Gate.hadamard : Matrix _ _ ℂ) * (pauliZProd (fun _ ↦ k)).val *
            (Gate.hadamard : Matrix _ _ ℂ)) *
          (sigmaZOn (0 : Fin 1) i').val := by
    simp only [Matrix.mul_assoc]
  have hRHS :
      (sigmaZOn (0 : Fin 1) (xor i i')).val * (Gate.hadamard : Matrix _ _ ℂ) *
          (pauliZProd (fun _ ↦ k)).val *
          ((Gate.hadamard : Matrix _ _ ℂ) * (sigmaZOn (0 : Fin 1) false).val) =
        (sigmaZOn (0 : Fin 1) (xor i i')).val *
          ((Gate.hadamard : Matrix _ _ ℂ) * (pauliZProd (fun _ ↦ k)).val *
            (Gate.hadamard : Matrix _ _ ℂ)) := by
    have h0 : (sigmaZOn (0 : Fin 1) false).val = 1 := rfl
    rw [h0, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [hLHS, hRHS, hHZH k]
  ext y x
  let he : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f ↦ f 0
      invFun := fun b _ ↦ b
      left_inv := fun f ↦ by funext q; exact congrArg f (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }
  have hy : y = fun _ ↦ y 0 := by funext q; exact congrArg y (Subsingleton.elim _ _)
  have hx : x = fun _ ↦ x 0 := by funext q; exact congrArg x (Subsingleton.elim _ _)
  have htf : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦
    Bool.noConfusion (congrFun h 0)
  rw [hy, hx]
  cases i <;> cases i' <;> cases k <;> cases y 0 <;> cases x 0 <;>
    simp [Matrix.mul_apply, Matrix.one_apply, ← he.symm.sum_comp, hsf, hst, pauliZOn_apply,
      pauliX_apply, he, htf, htf.symm]

/-- Cross-term reduction identity (`main.tex:515-517`) for `|ψ_t⟩ = CZ |+⟩^{⊗ 2}`:
`Q_{i,j}† (Z₁^{k₁} ⊗ Z₂^{k₂}) Q_{i',j'}` equals `(-1)^{i' k₁ + j' k₂}` times
`Q_{i⊕i', j⊕j'}† (Z₁^{k₁} ⊗ Z₂^{k₂}) Q_{0,0}`. -/
theorem twoQubitGraphState_cross_reduction (i j i' j' k₁ k₂ : Bool) :
    (twoQubitGraphDecomp.decompQ (fun _ ↦ i) (fun _ ↦ j)).valᴴ *
        ((pauliZProd (fun _ ↦ k₁)).val ⊗ₖ (pauliZProd (fun _ ↦ k₂)).val) *
        (twoQubitGraphDecomp.decompQ (fun _ ↦ i') (fun _ ↦ j')).val =
      (if xor (i' && k₁) (j' && k₂) then (-1 : ℂ) else 1) •
        ((twoQubitGraphDecomp.decompQ (fun _ ↦ xor i i') (fun _ ↦ xor j j')).valᴴ *
          ((pauliZProd (fun _ ↦ k₁)).val ⊗ₖ (pauliZProd (fun _ ↦ k₂)).val) *
          (twoQubitGraphDecomp.decompQ (fun _ ↦ false) (fun _ ↦ false)).val) := by
  have hQ : ∀ a b : Bool,
      (twoQubitGraphDecomp.decompQ (fun _ ↦ a) (fun _ ↦ b)).val =
        (twoQubitGraphDecomp.decompV (fun _ ↦ a)).valᴴ ⊗ₖ
          (twoQubitGraphDecomp.decompW (fun _ ↦ b)).valᴴ := by
    intro a b
    have hdef : twoQubitGraphDecomp.decompQ (fun _ ↦ a) (fun _ ↦ b) =
        kronUnitary (star (twoQubitGraphDecomp.decompV (fun _ ↦ a)))
          (star (twoQubitGraphDecomp.decompW (fun _ ↦ b))) := rfl
    rw [hdef, kronUnitary_val, Unitary.coe_star, Unitary.coe_star, star_eq_conjTranspose,
      star_eq_conjTranspose]
  have hW_eq_V : ∀ b : Bool,
      twoQubitGraphDecomp.decompW (fun _ ↦ b) = twoQubitGraphDecomp.decompV (fun _ ↦ b) := by
    intro b
    rw [BipartiteCZDecomp.decompW_succ, BipartiteCZDecomp.decompW_zero,
      BipartiteCZDecomp.decompV_succ, BipartiteCZDecomp.decompV_zero]
    rfl
  rw [BipartiteCZDecomp.decompQ_conjTranspose, BipartiteCZDecomp.decompQ_conjTranspose,
    hQ i' j', hQ false false, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hW_eq_V j, hW_eq_V j', hW_eq_V (xor j j'), hW_eq_V false,
    singleQubit_decompV_conj i i' k₁, singleQubit_decompV_conj j j' k₂,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1
  cases i' <;> cases j' <;> cases k₁ <;> cases k₂ <;> simp

/-- Eq. `(\ref{ex1})` (`main.tex:510`): for `|ψ_t⟩ = CZ |+⟩^{⊗ 2}` and any 2-qubit density matrix
`ρ` (represented on `(Fin 1 → Bool) × (Fin 1 → Bool)`),
`⟨ψ_t|ρ|ψ_t⟩ = (1/4) ∑_{i, j ∈ {0, 1}} (-1)^{i j} Re[Tr(ρ Q_{i,j}† (Z₁^j ⊗ Z₂^i) Q_{0,0})]`. -/
theorem twoQubitGraphState_fidelity_eq
    (ρ : Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ) :
    decompFidelity twoQubitGraphDecomp ρ =
      (1 / 4 : ℝ) * ∑ i : Bool, ∑ j : Bool,
        (if i && j then (-1 : ℝ) else 1) *
          (ρ * ((twoQubitGraphDecomp.decompQ (fun _ ↦ i) (fun _ ↦ j)).valᴴ *
            ((pauliZProd (fun _ ↦ j)).val ⊗ₖ (pauliZProd (fun _ ↦ i)).val) *
            (twoQubitGraphDecomp.decompQ (fun _ ↦ false) (fun _ ↦ false)).val)).trace.re := by
  let e1 : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f ↦ f 0
      invFun := fun b _ ↦ b
      left_inv := fun f ↦ by funext q; exact congrArg f (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }
  have hfid : decompFidelity twoQubitGraphDecomp ρ =
      (1 / 4 : ℝ) * ∑ k₁ : Bool, ∑ k₂ : Bool,
        (ρ * (twoQubitGraphDecomp.unitary.val *
          ((pauliZProd (fun _ ↦ k₁)).val ⊗ₖ (pauliZProd (fun _ ↦ k₂)).val) *
          twoQubitGraphDecomp.unitary.valᴴ)).trace.re := by
    rw [decompFidelity_eq_avg]
    have hcard : (Fintype.card (BitPair 1 1) : ℝ) = 4 := by
      change (Fintype.card ((Fin 1 → Bool) × (Fin 1 → Bool)) : ℝ) = 4
      norm_num
    rw [hcard, Fintype.sum_prod_type, ← e1.symm.sum_comp]
    simp_rw [← e1.symm.sum_comp]
    ring_nf
    rfl
  rw [hfid]
  congr 1
  let T : Bool → Bool → Bool → Bool → ℝ := fun a b k₁ k₂ ↦
    (ρ * ((twoQubitGraphDecomp.decompQ (fun _ ↦ a) (fun _ ↦ b)).valᴴ *
      ((pauliZProd (fun _ ↦ k₁)).val ⊗ₖ (pauliZProd (fun _ ↦ k₂)).val) *
      (twoQubitGraphDecomp.decompQ (fun _ ↦ false) (fun _ ↦ false)).val)).trace.re
  have hstab : ∀ k₁ k₂ : Bool,
      (ρ * (twoQubitGraphDecomp.unitary.val *
        ((pauliZProd (fun _ ↦ k₁)).val ⊗ₖ (pauliZProd (fun _ ↦ k₂)).val) *
        twoQubitGraphDecomp.unitary.valᴴ)).trace.re =
      (1 / 4 : ℝ) * ∑ i : Bool, ∑ j : Bool, ∑ i' : Bool, ∑ j' : Bool,
        (if xor (i && j) (i' && j') then (-1 : ℝ) else 1) *
          ((if xor (i' && k₁) (j' && k₂) then (-1 : ℝ) else 1) *
            T (xor i i') (xor j j') k₁ k₂) := by
    intro k₁ k₂
    rw [twoQubitGraphDecomp.stabilizer_eq_sum_cross (fun _ ↦ k₁) (fun _ ↦ k₂)]
    simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      pow_one]
    have h4 : ((4 : ℂ)⁻¹) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    rw [h4, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    simp only [Complex.re_sum]
    rw [← e1.symm.sum_comp]
    simp_rw [← e1.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    have hsign : (bitDotSign (fun _ : Fin 1 ↦ i) (fun _ ↦ j) *
        bitDotSign (fun _ : Fin 1 ↦ i') (fun _ ↦ j') : ℝ) =
        if xor (i && j) (i' && j') then (-1 : ℝ) else 1 := by
      rw [bitDotSign_eq_prod, bitDotSign_eq_prod]
      cases i <;> cases j <;> cases i' <;> cases j' <;> simp
    have hmul_re : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z ↦ by
      simp [Complex.mul_re]
    change (((bitDotSign (fun _ : Fin 1 ↦ i) (fun _ ↦ j) *
        bitDotSign (fun _ : Fin 1 ↦ i') (fun _ ↦ j') : ℝ) : ℂ) *
        (ρ * ((twoQubitGraphDecomp.decompQ (fun _ ↦ i) (fun _ ↦ j)).valᴴ *
          ((pauliZProd (fun _ ↦ k₁)).val ⊗ₖ (pauliZProd (fun _ ↦ k₂)).val) *
          (twoQubitGraphDecomp.decompQ (fun _ ↦ i') (fun _ ↦ j')).val)).trace).re = _
    rw [hmul_re, hsign, twoQubitGraphState_cross_reduction i j i' j' k₁ k₂,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    cases xor (i' && k₁) (j' && k₂) <;> simp [T]
  simp_rw [hstab]
  simp only [Fintype.sum_bool, Bool.xor_false, Bool.xor_true, Bool.and_false, Bool.and_true,
    Bool.false_and, Bool.true_and, Bool.false_xor, Bool.not_true, Bool.not_false, ↓reduceIte,
    Bool.false_eq_true, one_mul, neg_mul]
  change _ =
    (-T true true true true + T true false false true) +
      (T false true true false + T false false false false)
  ring

/-- The four stabilizer operators of `|ψ_t⟩ = CZ |+⟩^{⊗ 2}` (`main.tex:535`):
`s_{00} = I ⊗ I`, `s_{01} = Z ⊗ X`, `s_{10} = X ⊗ Z`, and `s_{11} = Y ⊗ Y`. -/
theorem twoQubitGraphState_stabilizers :
    reindexedMatrix twoBitEquiv
        (genStabilizerProd (Circuit.matrix twoQubitGraphCircuit) ![false, false] : Matrix _ _ ℂ) =
      (1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ) ∧
    reindexedMatrix twoBitEquiv
        (genStabilizerProd (Circuit.matrix twoQubitGraphCircuit) ![false, true] : Matrix _ _ ℂ) =
      pauliZ ⊗ₖ pauliX ∧
    reindexedMatrix twoBitEquiv
        (genStabilizerProd (Circuit.matrix twoQubitGraphCircuit) ![true, false] : Matrix _ _ ℂ) =
      pauliX ⊗ₖ pauliZ ∧
    reindexedMatrix twoBitEquiv
        (genStabilizerProd (Circuit.matrix twoQubitGraphCircuit) ![true, true] : Matrix _ _ ℂ) =
      pauliY ⊗ₖ pauliY := by
  have hU : reindexedMatrix twoBitEquiv
      (Circuit.matrix twoQubitGraphCircuit : Matrix _ _ ℂ) =
      twoQubitCZ * (Gate.hadamardMatrix ⊗ₖ Gate.hadamardMatrix) := by
    ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
    rw [reindexedMatrix_apply, twoQubitGraphCircuit_matrix_apply, Matrix.mul_apply]
    simp_rw [twoQubitCZ, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (y₁, y₂)]
    · simp only [↓reduceIte, Matrix.kroneckerMap_apply]
      change (if y₁ && y₂ then (-1 : ℂ) else 1) *
          Gate.hadamardMatrix y₁ x₁ * Gate.hadamardMatrix y₂ x₂ =
        (if y₁ && y₂ then (-1 : ℂ) else 1) *
          (Gate.hadamardMatrix y₁ x₁ * Gate.hadamardMatrix y₂ x₂)
      ring
    · intro z _ hz; simp [hz.symm]
    · intro h; exact absurd (mem_univ _) h
  have hH_herm : Gate.hadamardMatrixᴴ = Gate.hadamardMatrix := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.conjTranspose_apply, Gate.hadamardMatrix]
  have hCZ_herm : twoQubitCZᴴ = twoQubitCZ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      simp [Matrix.conjTranspose_apply, twoQubitCZ]
  have hHH : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
      rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext a b
    cases a <;> cases b <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, Gate.hadamardMatrix, Matrix.one_apply,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.and_false, Bool.and_true,
        mul_neg, neg_mul]
    · linear_combination 2 * h2
    · ring
    · ring
    · linear_combination 2 * h2
  have hHZH : Gate.hadamardMatrix * pauliZ * Gate.hadamardMatrix = pauliX := by
    ext a b; exact singleQubit_hadamard_pauliZ_hadamard a b
  have hconj : ∀ k₁ k₂ : Bool,
      reindexedMatrix twoBitEquiv
        (genStabilizerProd (Circuit.matrix twoQubitGraphCircuit) ![k₁, k₂] : Matrix _ _ ℂ) =
      twoQubitCZ *
        ((if k₁ then pauliX else 1) ⊗ₖ (if k₂ then pauliX else 1)) * twoQubitCZ := by
    intro k₁ k₂
    have hZ : reindexedMatrix twoBitEquiv
        (pauliZProd ![k₁, k₂] : Matrix _ _ ℂ) =
        (if k₁ then pauliZ else 1) ⊗ₖ (if k₂ then pauliZ else 1) := by
      ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
      rw [reindexedMatrix_apply, pauliZProd_apply, Matrix.kroneckerMap_apply]
      cases k₁ <;> cases k₂ <;> cases y₁ <;> cases y₂ <;> cases x₁ <;> cases x₂ <;>
        simp [bitDotSign_eq_prod, Fin.prod_univ_two, twoBitEquiv, pauliZ_apply]
    rw [genStabilizerProd_val, reindexedMatrix_mul, reindexedMatrix_mul,
      reindexedMatrix_conjTranspose, hU, hZ, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, hH_herm, hCZ_herm]
    calc twoQubitCZ * (Gate.hadamardMatrix ⊗ₖ Gate.hadamardMatrix) *
            ((if k₁ then pauliZ else 1) ⊗ₖ (if k₂ then pauliZ else 1)) *
            ((Gate.hadamardMatrix ⊗ₖ Gate.hadamardMatrix) * twoQubitCZ)
        = twoQubitCZ *
            (((Gate.hadamardMatrix * (if k₁ then pauliZ else 1)) * Gate.hadamardMatrix) ⊗ₖ
              ((Gate.hadamardMatrix * (if k₂ then pauliZ else 1)) * Gate.hadamardMatrix)) *
            twoQubitCZ := by
          simp only [Matrix.mul_assoc]
          congr 1
          rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc,
            ← Matrix.mul_kronecker_mul]
          simp only [Matrix.mul_assoc]
      _ = twoQubitCZ *
            ((if k₁ then pauliX else 1) ⊗ₖ (if k₂ then pauliX else 1)) * twoQubitCZ := by
          cases k₁ <;> cases k₂ <;> simp [hHH, hHZH]
  rw [hconj false false, hconj false true, hconj true false, hconj true true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
     cases y₁ <;> cases y₂ <;> cases x₁ <;> cases x₂ <;>
       simp [Matrix.mul_apply, Fintype.sum_prod_type, twoQubitCZ,
         pauliX_apply, pauliY_apply, pauliZ_apply])

/-! ### Depolarizing CPTP noise channel and Theorem 1 non-vacuity witness -/

/-- Depolarizing noisy implementation of a unitary `U` with error rate `p`:
`ℰ_{U,p}(X) = (1 - p) U X U† + (p / d) Tr(X) I`, where `d = |ι|`. -/
noncomputable def depolarizingChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (p : ℝ) : Superoperator ι ι where
  toFun X :=
    ((1 - p : ℝ) : ℂ) • (U.val * X * U.valᴴ) +
      ((p / (Fintype.card ι : ℝ) : ℝ) : ℂ) • (X.trace • (1 : Matrix ι ι ℂ))
  map_add' X Y := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, add_smul, smul_add, smul_add]
    abel
  map_smul' c X := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      RingHom.id_apply, smul_add, smul_comm c, smul_comm c, mul_smul]

theorem depolarizingChannel_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (p : ℝ) (X : Matrix ι ι ℂ) :
    depolarizingChannel U p X =
      ((1 - p : ℝ) : ℂ) • (U.val * X * U.valᴴ) +
        ((p / (Fintype.card ι : ℝ) : ℝ) : ℂ) • (X.trace • (1 : Matrix ι ι ℂ)) := by
  unfold depolarizingChannel
  rfl

/-- For `0 ≤ p ≤ 1` and nonempty finite `ι`, `depolarizingChannel U p` is a CPTP channel. -/
theorem isCPTP_depolarizingChannel {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U : unitaryGroup ι ℂ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsCPTP (depolarizingChannel U p) := by
  let d : ℝ := Fintype.card ι
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hd_pos)
  have hUU : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop
  let K : Option (ι × ι) → Matrix ι ι ℂ
    | none => ((Real.sqrt (1 - p) : ℝ) : ℂ) • U.val
    | some (a, b) => ((Real.sqrt (p / d) : ℝ) : ℂ) • Matrix.single a b (1 : ℂ)
  have hsq1 : (((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ)) =
      ((1 - p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hsq2 : (((Real.sqrt (p / d) : ℝ) : ℂ) * ((Real.sqrt (p / d) : ℝ) : ℂ)) =
      ((p / d : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hp0 (le_of_lt hd_pos))]
  have hsingle_hmul : ∀ a b : ι,
      (Matrix.single a b (1 : ℂ))ᴴ * Matrix.single a b (1 : ℂ) = Matrix.single b b (1 : ℂ) := by
    intro a b
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply, apply_ite star,
        star_one, star_zero]
      by_cases hi : b = i <;> by_cases hj : b = j <;> simp [hi, hj]
    · intro r _ hr
      simp [Matrix.single, hr.symm]
    · intro h; exact absurd (mem_univ _) h
  have hsingle_conj : ∀ (a b : ι) (X : Matrix ι ι ℂ),
      Matrix.single a b (1 : ℂ) * X * (Matrix.single a b (1 : ℂ))ᴴ =
        X b b • Matrix.single a a (1 : ℂ) := by
    intro a b X
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply, Matrix.smul_apply,
          smul_eq_mul, apply_ite star, star_one, star_zero]
        by_cases hi : a = i <;> by_cases hj : a = j <;> simp [hi, hj]
      · intro r _ hr
        simp [Matrix.single, hr.symm]
      · intro h; exact absurd (mem_univ _) h
    · intro r _ hr
      simp [Matrix.conjTranspose_apply, Matrix.single, hr.symm]
    · intro h; exact absurd (mem_univ _) h
  have hsum_single_diag : ∑ a : ι, Matrix.single a a (1 : ℂ) = (1 : Matrix ι ι ℂ) := by
    ext i j
    rw [Matrix.sum_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      rw [Finset.sum_eq_single i]
      · simp [Matrix.single]
      · intro a _ ha; simp [Matrix.single, ha]
      · intro h; exact absurd (mem_univ _) h
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha : a = i
      · subst ha; simp [Matrix.single, h]
      · simp [Matrix.single, ha]
  refine isCPTP_of_kraus (depolarizingChannel U p) Finset.univ K ?_ ?_
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    have hnone : (K none)ᴴ * K none = ((1 - p : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq1, hUU]
    have hsome : ∑ a : ι, ∑ b : ι, (K (some (a, b)))ᴴ * K (some (a, b)) =
        (p : ℂ) • (1 : Matrix ι ι ℂ) := by
      have hterm : ∀ a b : ι, (K (some (a, b)))ᴴ * K (some (a, b)) =
          ((p / d : ℝ) : ℂ) • Matrix.single b b (1 : ℂ) := by
        intro a b
        simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2, hsingle_hmul]
      simp_rw [hterm, ← Finset.smul_sum, hsum_single_diag, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have hcoeff : (Fintype.card ι : ℂ) * ((p / d : ℝ) : ℂ) = (p : ℂ) := by
        have hcast : ((p / d : ℝ) : ℂ) = (p : ℂ) / (Fintype.card ι : ℂ) := by
          rw [Complex.ofReal_div]
          rfl
        rw [hcast]
        have hcard_ne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
        field_simp [hcard_ne]
      rw [mul_comm, hcoeff]
    rw [hnone, hsome, ← add_smul]
    have h1 : ((1 - p : ℝ) : ℂ) + (p : ℂ) = 1 := by
      push_cast
      ring
    rw [h1, one_smul]
  · intro X
    rw [Fintype.sum_option, Fintype.sum_prod_type, depolarizingChannel_apply]
    congr 1
    · simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq1]
    · have hterm : ∀ a b : ι, K (some (a, b)) * X * (K (some (a, b)))ᴴ =
          ((p / d : ℝ) : ℂ) • (X b b • Matrix.single a a (1 : ℂ)) := by
        intro a b
        simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, hsingle_conj, smul_smul]
        rw [← mul_assoc, hsq2]
      simp_rw [hterm, ← Finset.smul_sum]
      congr 1
      have hinner : ∀ a : ι, ∑ b : ι, X b b • Matrix.single a a (1 : ℂ) =
          X.trace • Matrix.single a a (1 : ℂ) := by
        intro a
        rw [← Finset.sum_smul]
        rfl
      simp_rw [hinner, ← Finset.smul_sum, hsum_single_diag]

/-- Diamond-norm error bound for depolarizing noise:
`‖𝒰_U - ℰ_{U,p}‖_⋄ ≤ 2 p` for all `0 ≤ p`. -/
theorem diamondNorm_unitaryChannel_sub_depolarizingChannel_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U : unitaryGroup ι ℂ) {p : ℝ} (hp0 : 0 ≤ p) :
    diamondNorm (unitaryChannel U - depolarizingChannel U p) ≤ 2 * p := by
  let Ψ : Superoperator ι ι := depolarizingChannel U 1
  have hΨ : IsCPTP Ψ := isCPTP_depolarizingChannel U (by norm_num) le_rfl
  have hU : IsCPTP (unitaryChannel U) := isCPTP_unitaryChannel U
  have hdiff : unitaryChannel U - depolarizingChannel U p =
      (p : ℂ) • (unitaryChannel U - Ψ) := by
    ext X i j
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, unitaryChannel_apply,
      depolarizingChannel_apply, Ψ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, sub_self, Complex.ofReal_zero, zero_mul, zero_add]
    push_cast
    ring
  rw [hdiff, diamondNorm_le_iff]
  intro k X hX
  have hact : tensorId ((p : ℂ) • (unitaryChannel U - Ψ)) (Fin k) X =
      (p : ℂ) • (tensorId (unitaryChannel U) (Fin k) X - tensorId Ψ (Fin k) X) := by
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    simp only [tensorId_apply, LinearMap.smul_apply, LinearMap.sub_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul]
  rw [hact]
  obtain ⟨V, hV, hVeq, _⟩ := Matrix.traceNorm_eq_max_re_trace
    ((p : ℂ) • (tensorId (unitaryChannel U) (Fin k) X - tensorId Ψ (Fin k) X))
  have hnegV : -V ∈ unitaryGroup (ι × Fin k) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa using Matrix.mem_unitaryGroup_iff.mp hV
  have h1 : (Vᴴ * tensorId (unitaryChannel U) (Fin k) X).trace.re ≤
      (tensorId (unitaryChannel U) (Fin k) X).traceNorm :=
    Matrix.re_trace_conjTranspose_mul_le_traceNorm _ V hV
  have h2 : ((-V)ᴴ * tensorId Ψ (Fin k) X).trace.re ≤
      (tensorId Ψ (Fin k) X).traceNorm :=
    Matrix.re_trace_conjTranspose_mul_le_traceNorm _ (-V) hnegV
  have hsplit :
      (Vᴴ * ((p : ℂ) • (tensorId (unitaryChannel U) (Fin k) X -
        tensorId Ψ (Fin k) X))).trace.re =
      p * ((Vᴴ * tensorId (unitaryChannel U) (Fin k) X).trace.re +
        ((-V)ᴴ * tensorId Ψ (Fin k) X).trace.re) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
      Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
    ring
  rw [← hVeq, hsplit]
  have hc1 : (tensorId (unitaryChannel U) (Fin k) X).traceNorm ≤ 1 :=
    (hU.traceNorm_tensorId_le X).trans hX
  have hc2 : (tensorId Ψ (Fin k) X).traceNorm ≤ 1 :=
    (hΨ.traceNorm_tensorId_le X).trans hX
  nlinarith

/-- For `0 < p` and dimension `|ι| ≥ 2`, `depolarizingChannel U p` is strictly distinct from the
ideal unitary channel `unitaryChannel U`. -/
theorem depolarizingChannel_ne_unitaryChannel {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U : unitaryGroup ι ℂ) {p : ℝ} (hp0 : 0 < p) (hcard : 2 ≤ Fintype.card ι) :
    depolarizingChannel U p ≠ unitaryChannel U := by
  intro heq
  let i₀ : ι := Classical.arbitrary ι
  let X : Matrix ι ι ℂ := Matrix.single i₀ i₀ (1 : ℂ)
  let P : Matrix ι ι ℂ := U.val * X * U.valᴴ
  have hUU : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop
  have hXtr : X.trace = 1 := by
    rw [Matrix.trace, Finset.sum_eq_single i₀]
    · simp [X, Matrix.single]
    · intro r _ hr; simp [X, Matrix.single, hr.symm]
    · intro h; exact absurd (mem_univ _) h
  have hXX : X * X = X := by
    ext r s
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
    · simp only [X, Matrix.single, Matrix.of_apply]
      by_cases hr : i₀ = r <;> by_cases hs : i₀ = s <;> simp [hr, hs]
    · intro k _ hk; simp [X, Matrix.single, hk.symm]
    · intro h; exact absurd (mem_univ _) h
  have hPtr : P.trace = 1 := by
    calc P.trace = (U.valᴴ * (U.val * X)).trace := by
          rw [show P = (U.val * X) * U.valᴴ from rfl, Matrix.trace_mul_comm]
      _ = ((U.valᴴ * U.val) * X).trace := by rw [Matrix.mul_assoc]
      _ = X.trace := by rw [hUU, Matrix.one_mul]
      _ = 1 := hXtr
  have hPP : P * P = P := by
    calc P * P = U.val * X * (U.valᴴ * U.val) * X * U.valᴴ := by
          simp only [P, Matrix.mul_assoc]
      _ = U.val * (X * X) * U.valᴴ := by
          rw [hUU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = P := by rw [hXX]
  have hval : depolarizingChannel U p X = unitaryChannel U X :=
    congrArg (fun Φ : Superoperator ι ι ↦ Φ X) heq
  have htr_eq : (depolarizingChannel U p X * P).trace = (unitaryChannel U X * P).trace :=
    congrArg (fun M ↦ (M * P).trace) hval
  have hlhs : (depolarizingChannel U p X * P).trace =
      ((1 - p + p / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
    rw [depolarizingChannel_apply, hXtr, one_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    change ((1 - p : ℝ) : ℂ) * (P * P).trace + _ = _
    rw [hPP, hPtr, mul_one, mul_one]
    push_cast
    ring
  have hrhs : (unitaryChannel U X * P).trace = 1 := by
    rw [unitaryChannel_apply]
    change (P * P).trace = 1
    rw [hPP, hPtr]
  rw [hlhs, hrhs] at htr_eq
  have hreal : 1 - p + p / (Fintype.card ι : ℝ) = 1 := by
    exact_mod_cast htr_eq
  have hd_ge : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hlt : p / (Fintype.card ι : ℝ) < p := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Unconditional non-degenerate non-vacuity witness for Theorem 1**
(`theorem_divide_and_conquer_verification`):
instantiates Theorem 1 on the 2-qubit linear graph state circuit `|ψ_t⟩ = CZ |+⟩^{⊗ 2}` with
bipartition `A = {0}` (`D = 1`), accuracy `ε = 1/10`, failure probability `δ = 1/10`, strictly
noisy depolarizing CPTP subcircuits `E₁, E₂` (`p = 1/1280`, so `E₁ ≠ unitaryChannel`,
`E₂ ≠ unitaryChannel`, and diamond distance `≤ 1/640 = ε / 4^(D+2)`), and a genuinely mixed
2-qubit density matrix `ρ_out = (4/5) |ψ_t⟩⟨ψ_t| + (1/20) I` of fidelity `17/20 ∈ (0, 1)`. -/
theorem theorem_divide_and_conquer_verification_nonvacuous :
    ∃ (d : BipartiteCZDecomp twoQubitPartition.card twoQubitPartitionᶜ.card
          (czCutCount twoQubitGraphCircuit twoQubitPartition))
      (E₁ : (Fin (czCutCount twoQubitGraphCircuit twoQubitPartition) → Bool) →
            (Fin (czCutCount twoQubitGraphCircuit twoQubitPartition) → Bool) →
            (Fin 3 → Bool) →
            Superoperator (LeftReg twoQubitPartition.card) (LeftReg twoQubitPartition.card))
      (E₂ : (Fin (czCutCount twoQubitGraphCircuit twoQubitPartition) → Bool) →
            (Fin (czCutCount twoQubitGraphCircuit twoQubitPartition) → Bool) →
            (Fin 3 → Bool) →
            Superoperator (RightReg twoQubitPartitionᶜ.card) (RightReg twoQubitPartitionᶜ.card))
      (hE₁ : ∀ i i' l, IsCPTP (E₁ i i' l))
      (hE₂ : ∀ j j' l, IsCPTP (E₂ j j' l))
      (ρ_out : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (hρ : IsDensityMatrix ρ_out),
      (∀ i i' l, E₁ i i' l ≠
        unitaryChannel (dividedGate1 (d.decompV i) (d.decompV i') l)) ∧
      (∀ j j' l, E₂ j j' l ≠
        unitaryChannel (dividedGate2 (d.decompW j) (d.decompW j') l)) ∧
      pureStateFidelity (targetState (Circuit.matrix twoQubitGraphCircuit)) ρ_out = 17 / 20 ∧
      let T := sampleCount (czCutCount twoQubitGraphCircuit twoQubitPartition) (1 / 10) (1 / 10)
      let ρ_part := reindexedMatrix (partitionBasisEquiv twoQubitPartition) ρ_out
      let hρ_part := isDensityMatrix_reindexedMatrix (partitionBasisEquiv twoQubitPartition) hρ
      Fintype.card (Fin T × Fin T × (Fin 3 → Bool) × Fin T) = 8 * T ^ 3 ∧
      (9 / 10 : ℝ) ≤
        ((algorithm1PMF T T T E₁ E₂ hE₁ hE₂ ρ_part hρ_part).toOuterMeasure
          {ω | |algorithm1Estimate ω - (17 / 20 : ℝ)| ≤ 1 / 10}).toReal := by
  have hA : 2 ≤ 2 * twoQubitPartition.card := by
    rw [twoQubitPartition_card]
  obtain ⟨d, _, _, hthm⟩ := theorem_divide_and_conquer_verification
    twoQubitGraphCircuit twoQubitGraphCircuit_isOver twoQubitPartition hA
  let E₁ := fun i i' l ↦
    depolarizingChannel (dividedGate1 (d.decompV i) (d.decompV i') l) (1 / 1280)
  let E₂ := fun j j' l ↦
    depolarizingChannel (dividedGate2 (d.decompW j) (d.decompW j') l) (1 / 1280)
  have hE₁ : ∀ i i' l, IsCPTP (E₁ i i' l) := fun i i' l ↦
    isCPTP_depolarizingChannel _ (by norm_num) (by norm_num)
  have hE₂ : ∀ j j' l, IsCPTP (E₂ j j' l) := fun j j' l ↦
    isCPTP_depolarizingChannel _ (by norm_num) (by norm_num)
  have hthresh :
      (1 / 10 : ℝ) / (4 : ℝ) ^ (czCutCount twoQubitGraphCircuit twoQubitPartition + 2) =
        2 * (1 / 1280 : ℝ) := by
    rw [czCutCount_twoQubitGraphCircuit]
    norm_num
  have hε₁ : ∀ i i' l,
      diamondNorm (unitaryChannel (dividedGate1 (d.decompV i) (d.decompV i') l) - E₁ i i' l) ≤
        (1 / 10 : ℝ) / (4 : ℝ) ^ (czCutCount twoQubitGraphCircuit twoQubitPartition + 2) := by
    intro i i' l
    rw [hthresh]
    exact diamondNorm_unitaryChannel_sub_depolarizingChannel_le _ (by norm_num)
  have hε₂ : ∀ j j' l,
      diamondNorm (unitaryChannel (dividedGate2 (d.decompW j) (d.decompW j') l) - E₂ j j' l) ≤
        (1 / 10 : ℝ) / (4 : ℝ) ^ (czCutCount twoQubitGraphCircuit twoQubitPartition + 2) := by
    intro j j' l
    rw [hthresh]
    exact diamondNorm_unitaryChannel_sub_depolarizingChannel_le _ (by norm_num)
  let ψ := targetState (Circuit.matrix twoQubitGraphCircuit)
  let ρ_out : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
    ((4 / 5 : ℝ) : ℂ) • pureState ψ + ((1 / 20 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)
  have htr_pure : (pureState ψ).trace = 1 := by
    rw [trace_pureState, norm_targetState]
    norm_num
  have hρ_psd : ρ_out.PosSemidef := by
    have h1 : (((4 / 5 : ℝ) : ℂ) • pureState ψ).PosSemidef :=
      (posSemidef_pureState ψ).smul (by rw [Complex.le_def]; norm_num)
    have h2 : (((1 / 20 : ℝ) : ℂ) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by rw [Complex.le_def]; norm_num)
    exact h1.add h2
  have hρ_tr : ρ_out.trace = 1 := by
    have htr_one : (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).trace = 4 := by
      rw [Matrix.trace_one]
      norm_num
    simp only [ρ_out, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr_pure, htr_one]
    norm_num
  have hρ : IsDensityMatrix ρ_out := ⟨hρ_psd, hρ_tr⟩
  have hfid : pureStateFidelity ψ ρ_out = 17 / 20 := by
    have hpure_pure : (pureState ψ * pureState ψ).trace = 1 := by
      have hmul : pureState ψ * pureState ψ = pureState ψ := by
        ext y x
        simp only [Matrix.mul_apply, pureState_apply]
        calc ∑ z : Fin 2 → Bool, ψ y * star (ψ z) * (ψ z * star (ψ x))
            = (∑ z : Fin 2 → Bool, star (ψ z) * ψ z) * (ψ y * star (ψ x)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun z _ ↦ by ring
          _ = 1 * (ψ y * star (ψ x)) := by
                congr 1
                simpa [Matrix.trace, Matrix.diag_apply, pureState_apply, mul_comm] using htr_pure
          _ = ψ y * star (ψ x) := one_mul _
      rw [hmul, htr_pure]
    have hpure_one : (pureState ψ * (1 : Matrix _ _ ℂ)).trace = 1 := by
      rw [Matrix.mul_one, htr_pure]
    have htr : (ρ_out * pureState ψ).trace = ((17 / 20 : ℝ) : ℂ) := by
      rw [Matrix.trace_mul_comm]
      simp only [ρ_out, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, hpure_pure, hpure_one]
      norm_num
    have hofReal : (pureStateFidelity ψ ρ_out : ℂ) = ((17 / 20 : ℝ) : ℂ) := by
      rw [ofReal_pureStateFidelity ψ hρ.posSemidef.isHermitian,
        ← trace_mul_pureState_eq_dotProduct, htr]
    exact Complex.ofReal_injective hofReal
  have hcard1 : 2 ≤ Fintype.card (LeftReg twoQubitPartition.card) := by
    change 2 ≤ Fintype.card (Bool × (Fin twoQubitPartition.card → Bool))
    simp [twoQubitPartition_card]
  have hcard2 : 2 ≤ Fintype.card (RightReg twoQubitPartitionᶜ.card) := by
    change 2 ≤ Fintype.card ((Fin twoQubitPartitionᶜ.card → Bool) × Bool)
    simp [twoQubitPartition_compl_card]
  have hne1 : ∀ i i' l,
      E₁ i i' l ≠ unitaryChannel (dividedGate1 (d.decompV i) (d.decompV i') l) :=
    fun i i' l ↦ depolarizingChannel_ne_unitaryChannel _ (by norm_num) hcard1
  have hne2 : ∀ j j' l,
      E₂ j j' l ≠ unitaryChannel (dividedGate2 (d.decompW j) (d.decompW j') l) :=
    fun j j' l ↦ depolarizingChannel_ne_unitaryChannel _ (by norm_num) hcard2
  obtain ⟨hcards, hprob⟩ :=
    hthm (ε := 1 / 10) (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      E₁ E₂ hE₁ hE₂ hε₁ hε₂ hρ
  refine ⟨d, E₁, E₂, hE₁, hE₂, ρ_out, hρ, hne1, hne2, hfid, hcards, ?_⟩
  have h910 : (9 / 10 : ℝ) = 1 - (1 / 10 : ℝ) := by norm_num
  have hfid' : pureStateFidelity (targetState (Circuit.matrix twoQubitGraphCircuit)) ρ_out =
      17 / 20 := hfid
  rw [h910]
  rw [hfid'] at hprob
  exact hprob

end

end Papers.arxiv_2109_14928
