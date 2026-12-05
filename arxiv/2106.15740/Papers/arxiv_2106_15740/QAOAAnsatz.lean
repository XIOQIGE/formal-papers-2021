module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danylo Lykov, Yuri Alexeev, "Importance of
   Diagonal Gates in Tensor Network Simulations", arXiv:2106.15740,
   https://arxiv.org/abs/2106.15740. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15740.QAOAGates
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# QAOA MaxCut Ansatz, Factorization, and Lightcone Cancellation

Formalizes the MaxCut QAOA ansatz (`eq:qaoa1`), commuting-product factorization (Eq. `(2)`),
and causal lightcone cancellation for local observables from Section 2 of `arXiv:2106.15740`
(*Importance of Diagonal Gates in Tensor Network Simulations*, Lykov & Alexeev, 2021).

## Main definitions

* `Papers.arxiv_2106_15740.pauliXOn`, `pauliZOn`, `pauliZZOn`, `pauliZZEdge`, `edgeCutTerm`:
  single- and two-qubit Pauli operators on an `n`-qubit register.
* `Papers.arxiv_2106_15740.maxCutHamiltonian`, `cutSize`:
  the MaxCut cost operator `C = (1 / 2) ∑_{e ∈ E(G)} (I - Z_u Z_v)` and cut cardinality.
* `Papers.arxiv_2106_15740.qaoaMixer`, `qaoaCost`, `ketPlus`, `qaoaAnsatz`:
  QAOA mixer, phase-separator unitary, uniform superposition state, and `p`-layer ansatz.
* `Papers.arxiv_2106_15740.SupportsOn`, `lightconeStep`, `lightconeCircuit`:
  local observable support and backward causal lightcone pruning on `Circuit n`.

## Main results

* `Papers.arxiv_2106_15740.maxCutHamiltonian_ket`: basis state `|x⟩` has eigenvalue `cutSize G x`.
* `Papers.arxiv_2106_15740.eval_hadamardCodes_eq_ketPlus`: Hadamard layer prepares `|+⟩`.
* `Papers.arxiv_2106_15740.qaoaMixer_eq_prod`, `qaoaCost_eq_phase_prod`,
  `qaoaAnsatz_eq_phase_prod`: commuting-product factorization of Eq. `(1)` into Eq. `(2)` form.
* `Papers.arxiv_2106_15740.eq2_unrescaled_counterexample`,
  `zz_mixer_noncommuting_witness`: witnesses for the Eq. `(2)` half-angle and ordering notes.
* `Papers.arxiv_2106_15740.expectation_maxCut_eq_sum`,
  `expectation_lightconeCircuit_eq`: energy decomposition and causal lightcone cancellation.
-/

public section

namespace Papers.arxiv_2106_15740

open Matrix NormedSpace Finset Cslib.Quantum
open scoped Kronecker

/-! ### Multi-qubit Pauli operators and MaxCut Hamiltonian -/

/-- Pauli-X operator acting on qubit `j` of an `n`-qubit register. -/
noncomputable def pauliXOn {n : ℕ} (j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliXPow (Pi.single j true)

/-- Pauli-Z operator acting on qubit `j` of an `n`-qubit register. -/
noncomputable def pauliZOn {n : ℕ} (j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZPow (Pi.single j true)

/-- Two-qubit Pauli operator `Z_i Z_j` on an `n`-qubit register. -/
noncomputable def pauliZZOn {n : ℕ} (i j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZOn i * pauliZOn j

theorem pauliXOn_isHermitian {n : ℕ} (j : Fin n) : (pauliXOn j).IsHermitian :=
  pauliXPow_isHermitian _

theorem pauliZOn_isHermitian {n : ℕ} (j : Fin n) : (pauliZOn j).IsHermitian :=
  pauliZPow_isHermitian _

theorem pauliXOn_commute {n : ℕ} (i j : Fin n) : Commute (pauliXOn i) (pauliXOn j) := by
  dsimp [pauliXOn]
  rw [Commute, SemiconjBy, pauliXPow_mul, pauliXPow_mul, add_comm]

theorem pauliZOn_commute {n : ℕ} (i j : Fin n) : Commute (pauliZOn i) (pauliZOn j) := by
  dsimp [pauliZOn]
  rw [Commute, SemiconjBy, pauliZPow_mul, pauliZPow_mul, add_comm]

theorem pauliZZOn_symm {n : ℕ} (i j : Fin n) : pauliZZOn i j = pauliZZOn j i :=
  pauliZOn_commute i j

theorem pauliZZOn_commute {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n) :
    Commute (pauliZZOn i₁ j₁) (pauliZZOn i₂ j₂) := by
  dsimp [pauliZZOn]
  exact ((pauliZOn_commute i₁ i₂).mul_right (pauliZOn_commute i₁ j₂)).mul_left
    ((pauliZOn_commute j₁ i₂).mul_right (pauliZOn_commute j₁ j₂))

theorem pauliZZOn_isHermitian {n : ℕ} (i j : Fin n) : (pauliZZOn i j).IsHermitian := by
  dsimp [pauliZZOn]
  rw [Matrix.IsHermitian, conjTranspose_mul, (pauliZOn_isHermitian j).eq,
    (pauliZOn_isHermitian i).eq, pauliZOn_commute j i]

/-- Two-qubit operator `(1 / 2) * (I - Z_u Z_v)` for an unordered vertex pair `e : Sym2 (Fin n)`. -/
noncomputable def edgeCutTerm {n : ℕ} (e : Sym2 (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Sym2.lift ⟨fun i j => ((1 / 2 : ℂ) • ((1 : Matrix _ _ ℂ) - pauliZZOn i j)),
    fun i j => by simp only [pauliZZOn_symm]⟩ e

/-- Two-qubit operator `Z_u Z_v` lifted to an unordered edge `e : Sym2 (Fin n)`. -/
noncomputable def pauliZZEdge {n : ℕ} (e : Sym2 (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Sym2.lift ⟨fun i j => pauliZZOn i j, fun i j => pauliZZOn_symm i j⟩ e

theorem edgeCutTerm_mk {n : ℕ} (i j : Fin n) :
    edgeCutTerm s(i, j) = (1 / 2 : ℂ) • ((1 : Matrix _ _ ℂ) - pauliZZOn i j) := by
  rw [edgeCutTerm, Sym2.lift_mk]

theorem pauliZZEdge_mk {n : ℕ} (i j : Fin n) :
    pauliZZEdge s(i, j) = pauliZZOn i j := by
  rw [pauliZZEdge, Sym2.lift_mk]

theorem edgeCutTerm_eq {n : ℕ} (e : Sym2 (Fin n)) :
    edgeCutTerm e = (1 / 2 : ℂ) • ((1 : Matrix _ _ ℂ) - pauliZZEdge e) := by
  induction e using Sym2.ind with
  | _ i j => rw [edgeCutTerm_mk, pauliZZEdge_mk]

theorem pauliZZEdge_commute {n : ℕ} (e₁ e₂ : Sym2 (Fin n)) :
    Commute (pauliZZEdge e₁) (pauliZZEdge e₂) := by
  induction e₁ using Sym2.ind with
  | _ i₁ j₁ =>
    induction e₂ using Sym2.ind with
    | _ i₂ j₂ =>
      exact pauliZZOn_commute i₁ j₁ i₂ j₂

theorem pauliZZEdge_isHermitian {n : ℕ} (e : Sym2 (Fin n)) : (pauliZZEdge e).IsHermitian := by
  induction e using Sym2.ind with
  | _ i j => exact pauliZZOn_isHermitian i j

theorem edgeCutTerm_commute {n : ℕ} (e₁ e₂ : Sym2 (Fin n)) :
    Commute (edgeCutTerm e₁) (edgeCutTerm e₂) := by
  rw [edgeCutTerm_eq, edgeCutTerm_eq]
  have h1 : Commute (1 - pauliZZEdge e₁) (1 - pauliZZEdge e₂) :=
    ((Commute.one_left _).sub_right (Commute.one_left _)).sub_left
      ((Commute.one_right _).sub_right (pauliZZEdge_commute e₁ e₂))
  exact (h1.smul_left _).smul_right _

theorem edgeCutTerm_isHermitian {n : ℕ} (e : Sym2 (Fin n)) : (edgeCutTerm e).IsHermitian := by
  rw [edgeCutTerm_eq, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_one, (pauliZZEdge_isHermitian e).eq]
  norm_num

/-- **MaxCut cost Hamiltonian** `C = (1 / 2) ∑_{e ∈ E(G)} (I - Z_{e₁} Z_{e₂})` (`main.tex:153`). -/
noncomputable def maxCutHamiltonian {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ e ∈ G.edgeFinset, edgeCutTerm e

theorem maxCutHamiltonian_isHermitian {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] : (maxCutHamiltonian G).IsHermitian := by
  rw [maxCutHamiltonian, Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun e _ => (edgeCutTerm_isHermitian e).eq

/-- Number of edges of `G` cut by the vertex bipartition `x : Fin n → Bool`. -/
def cutSize {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (x : Fin n → Bool) : ℕ :=
  (G.edgeFinset.filter fun e => Sym2.lift ⟨fun i j => decide (x i ≠ x j),
    fun _ _ => by simp [ne_comm]⟩ e).card

theorem cutSize_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (x : Fin n → Bool) :
    cutSize G x = (G.edgeFinset.filter fun e => Sym2.lift ⟨fun i j => decide (x i ≠ x j),
      fun _ _ => by simp [ne_comm]⟩ e).card := by
  rw [cutSize]

private theorem pauliZOn_apply {n : ℕ} (j : Fin n) (y z : Fin n → Bool) :
    pauliZOn j y z = if y = z then (if z j then -1 else 1) else 0 := by
  have hdot : Pi.single j true ⬝ᵥ z = z j := by
    rw [dotProduct, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]
      cases z j <;> rfl
    · intro i _ hi
      simp [hi]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [pauliZOn, pauliZPow_apply]
  by_cases hyz : y = z
  · subst hyz
    simp only [↓reduceIte, hdot]
    cases y j <;> simp [Cslib.BitString.signVal_true, Cslib.BitString.signVal_false]
  · simp [hyz]

private theorem pauliZZOn_apply {n : ℕ} (i j : Fin n) (y z : Fin n → Bool) :
    pauliZZOn i j y z = if y = z then (if z i = z j then 1 else -1) else 0 := by
  rw [pauliZZOn, Matrix.mul_apply,
    Finset.sum_eq_single y (fun w _ hw => by simp [pauliZOn_apply, hw.symm]) (by simp)]
  rw [pauliZOn_apply, pauliZOn_apply]
  rcases eq_or_ne y z with rfl | hyz
  · simp only [↓reduceIte]
    cases y i <;> cases y j <;> simp
  · simp [hyz]

/-- Computational basis state `|x⟩` is an eigenstate of `maxCutHamiltonian G` with
eigenvalue `cutSize G x`. -/
theorem maxCutHamiltonian_ket {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (x : Fin n → Bool) :
    toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (maxCutHamiltonian G) (ket x) =
      (cutSize G x : ℂ) • ket x := by
  ext y
  rw [toEuclideanCLM_ket]
  change ((maxCutHamiltonian G) y x) = (cutSize G x : ℂ) * (ket x).ofLp y
  rw [ket_apply, maxCutHamiltonian, Matrix.sum_apply]
  have hterm (e : Sym2 (Fin n)) :
      edgeCutTerm e y x = if y = x then
        (if Sym2.lift ⟨fun i j => decide (x i ≠ x j),
          fun _ _ => by simp [ne_comm]⟩ e then (1 : ℂ) else 0)
      else 0 := by
    induction e using Sym2.ind with
    | _ i j =>
      rw [edgeCutTerm_mk, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        pauliZZOn_apply, Sym2.lift_mk]
      rcases eq_or_ne y x with rfl | hyx
      · simp only [↓reduceIte]
        by_cases hne : y i = y j
        · simp [hne]
        · simp only [hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          norm_num
      · simp [hyx]
  simp only [hterm]
  split_ifs with hyx
  · simp [cutSize, Finset.sum_boole]
  · simp

/-! ### QAOA ansatz (Eq. 1) and commuting factorization (Eq. 2) -/

/-- **QAOA mixer unitary** `U_B(β) = exp(-i β ∑_j X_j)` (`main.tex:167`). -/
noncomputable def qaoaMixer (n : ℕ) (β : ℝ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨exp ((-Complex.I * (β : ℂ)) • ∑ j : Fin n, pauliXOn j), by
    refine exp_neg_imaginary_isHermitian_mem_unitaryGroup _ ?_ β
    rw [Matrix.IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (pauliXOn_isHermitian j).eq⟩

/-- **QAOA cost unitary** `U_C(γ) = exp(-i (γ / 2) ∑_e (I - Z_i Z_j))` (`main.tex:168`). -/
noncomputable def qaoaCost {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (γ : ℝ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨exp ((-Complex.I * (γ : ℂ)) • maxCutHamiltonian G),
    exp_neg_imaginary_isHermitian_mem_unitaryGroup _ (maxCutHamiltonian_isHermitian G) γ⟩

/-- Uniform superposition state `|+⟩ = 2^{-n/2} ∑_x |x⟩` on `n` qubits. -/
noncomputable def ketPlus (n : ℕ) : Qubits n :=
  WithLp.toLp 2 fun _ : Fin n → Bool => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n

theorem ketPlus_apply (n : ℕ) (x : Fin n → Bool) :
    (ketPlus n).ofLp x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  rw [ketPlus, WithLp.ofLp_toLp]

/-- Applying the Hadamard layer `hadamardCodes 0 n` to `|0...0⟩` prepares `ketPlus n`. -/
theorem eval_hadamardCodes_eq_ketPlus (n : ℕ) :
    Circuit.eval (Circuit.ofCodes n (hadamardCodes 0 n)) (ket fun _ => false) = ketPlus n := by
  have hn : 0 + n ≤ n := by omega
  have h := eval_hadamardCodes_ket (N := n) (o := 0) (p := n) hn (fun _ => false)
    (fun _ => rfl)
  rw [h]
  ext x
  rw [ketPlus_apply, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  have hglue (r : Fin n → Bool) :
      (glue (blockEmb 0 hn) r fun _ => false) = r := by
    funext i
    rw [glue_blockEmb_apply, dite_eq_left (by simp)]
    rfl
  simp only [hglue]
  rw [Finset.sum_eq_single x (fun r _ hr => by simp [hr.symm]) (by simp)]
  simp

/-- **QAOA ansatz state** `|γ, β⟩_p = ∏_{k=1}^p U_C(γ_k) U_B(β_k) |+⟩` (`eq:qaoa1`). -/
noncomputable def qaoaAnsatz {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (p : ℕ)
    (γ β : Fin p → ℝ) : Qubits n :=
  Fin.foldl p (fun ψ k =>
    unitaryEquiv (qaoaCost G (γ k)) (unitaryEquiv (qaoaMixer n (β k)) ψ)) (ketPlus n)

private theorem noncommProd_smul_matrix {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (c : ℂ) (f : α → Matrix ι ι ℂ)
    (hf : (s : Set α).Pairwise (Function.onFun Commute f)) :
    s.noncommProd (fun a => c • f a)
        (fun _ hx _ hy hne => ((hf hx hy hne).smul_left c).smul_right c) =
      c ^ s.card • s.noncommProd f hf := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_smul]
    exact Finset.noncommProd_empty _ _
  | @insert a s ha ih =>
    have hf' : (s : Set α).Pairwise (Function.onFun Commute f) :=
      hf.mono (Finset.subset_insert a s)
    have hL := Finset.noncommProd_insert_of_notMem s a (fun a => c • f a)
      (fun x hx y hy hne => ((hf hx hy hne).smul_left c).smul_right c) ha
    have hR := Finset.noncommProd_insert_of_notMem s a f hf ha
    rw [hL, hR, ih hf', Finset.card_insert_of_notMem ha, smul_mul_smul_comm, ← pow_succ']

/-- Commuting-product factorization of the mixer unitary:
`U_B(β) = ∏_{j} exp(-i β X_j)`. -/
theorem qaoaMixer_eq_prod (n : ℕ) (β : ℝ) :
    (qaoaMixer n β : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      Finset.univ.noncommProd (fun j : Fin n => exp ((-Complex.I * (β : ℂ)) • pauliXOn j))
        (fun i _ j _ _ => ((pauliXOn_commute i j).smul_left _).smul_right _ |>.exp) := by
  dsimp [qaoaMixer]
  rw [Finset.smul_sum]
  exact Matrix.exp_sum_of_commute Finset.univ _
    (fun i _ j _ _ => ((pauliXOn_commute i j).smul_left _).smul_right _)

/-- Commuting-product factorization of the MaxCut cost unitary (Eq. `(2)`, retaining the exact
`γ / 2` exponent and global phase factor `exp(-i (γ / 2) |E(G)|)`):
`U_C(γ) = exp(-i (γ / 2) |E(G)|) • ∏_{e ∈ E(G)} exp(i (γ / 2) Z_{e₁} Z_{e₂})`. -/
theorem qaoaCost_eq_phase_prod {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (γ : ℝ) :
    (qaoaCost G γ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      Complex.exp (-Complex.I * ((γ : ℂ) / 2) * (G.edgeFinset.card : ℂ)) •
        G.edgeFinset.noncommProd
          (fun e => exp ((Complex.I * ((γ : ℂ) / 2)) • pauliZZEdge e))
          (fun e₁ _ e₂ _ _ => ((pauliZZEdge_commute e₁ e₂).smul_left _).smul_right _ |>.exp) := by
  have heq (e : Sym2 (Fin n)) :
      exp ((-Complex.I * (γ : ℂ)) • edgeCutTerm e) =
        Complex.exp (-Complex.I * ((γ : ℂ) / 2)) •
          exp ((Complex.I * ((γ : ℂ) / 2)) • pauliZZEdge e) := by
    rw [edgeCutTerm_eq, smul_smul, smul_sub]
    have hsplit : (-Complex.I * (γ : ℂ) * (1 / 2)) • (1 : Matrix (Fin n → Bool) _ ℂ) -
        (-Complex.I * (γ : ℂ) * (1 / 2)) • pauliZZEdge e =
        (-Complex.I * ((γ : ℂ) / 2)) • (1 : Matrix (Fin n → Bool) _ ℂ) +
        (Complex.I * ((γ : ℂ) / 2)) • pauliZZEdge e := by
      ext y z; simp; ring
    rw [hsplit, Matrix.exp_add_of_commute _ _
      (((Commute.one_left _).smul_left _).smul_right _)]
    have hexp1 : exp ((-Complex.I * ((γ : ℂ) / 2)) •
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
        Complex.exp (-Complex.I * ((γ : ℂ) / 2)) •
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      have hdiag : (-Complex.I * ((γ : ℂ) / 2)) •
            (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
          Matrix.diagonal fun _ => -Complex.I * ((γ : ℂ) / 2) := by
        ext y z; simp [Matrix.one_apply, Matrix.diagonal_apply]
      rw [hdiag, Matrix.exp_diagonal]
      ext y z; simp [Matrix.diagonal_apply, Matrix.one_apply, Complex.exp_eq_exp_ℂ]
    rw [hexp1, smul_mul_assoc, one_mul]
  dsimp [qaoaCost, maxCutHamiltonian]
  rw [Finset.smul_sum, Matrix.exp_sum_of_commute G.edgeFinset _
    (fun e₁ _ e₂ _ _ => ((edgeCutTerm_commute e₁ e₂).smul_left _).smul_right _)]
  have hprod :
      G.edgeFinset.noncommProd (fun e => exp ((-Complex.I * (γ : ℂ)) • edgeCutTerm e))
        (fun e₁ _ e₂ _ _ => ((edgeCutTerm_commute e₁ e₂).smul_left _).smul_right _ |>.exp) =
      G.edgeFinset.noncommProd
        (fun e => Complex.exp (-Complex.I * ((γ : ℂ) / 2)) •
          exp ((Complex.I * ((γ : ℂ) / 2)) • pauliZZEdge e))
        (fun e₁ _ e₂ _ _ =>
          (((pauliZZEdge_commute e₁ e₂).smul_left _).smul_right _ |>.exp).smul_left _
            |>.smul_right _) := by
    refine Finset.noncommProd_congr rfl (fun e _ => heq e) _
  rw [hprod, noncommProd_smul_matrix G.edgeFinset (Complex.exp (-Complex.I * ((γ : ℂ) / 2)))
    (fun e => exp ((Complex.I * ((γ : ℂ) / 2)) • pauliZZEdge e))
    (fun e₁ _ e₂ _ _ => ((pauliZZEdge_commute e₁ e₂).smul_left _).smul_right _ |>.exp),
    ← Complex.exp_nat_mul]
  congr 2
  ring

/-- **Eq. (2) multi-layer QAOA ansatz factorization**: each layer `(γ k, β k)` factors into the
scalar phase `exp(-i (γ k / 2) |E(G)|)` times the commuting edge-gate product times the commuting
mixer-gate product. -/
theorem qaoaAnsatz_eq_phase_prod {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (p : ℕ)
    (γ β : Fin p → ℝ) :
    qaoaAnsatz G p γ β =
      Fin.foldl p (fun ψ k =>
        (Complex.exp (-Complex.I * ((γ k : ℂ) / 2) * (G.edgeFinset.card : ℂ)) •
          toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
            (G.edgeFinset.noncommProd
              (fun e => exp ((Complex.I * ((γ k : ℂ) / 2)) • pauliZZEdge e))
              (fun e₁ _ e₂ _ _ =>
                ((pauliZZEdge_commute e₁ e₂).smul_left _).smul_right _ |>.exp))
            (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
              (Finset.univ.noncommProd
                (fun j : Fin n => exp ((-Complex.I * (β k : ℂ)) • pauliXOn j))
                (fun i _ j _ _ =>
                  ((pauliXOn_commute i j).smul_left _).smul_right _ |>.exp)) ψ)))
        (ketPlus n) := by
  dsimp [qaoaAnsatz]
  congr 1
  funext ψ k
  ext x
  simp only [unitaryEquiv_apply, qaoaCost_eq_phase_prod, qaoaMixer_eq_prod,
    PiLp.smul_apply, smul_eq_mul, Matrix.ofLp_toEuclideanCLM, Matrix.smul_mulVec]
  rfl

/-! ### Formalization Note witnesses for Eq. (2) (`main.tex:175`) -/

/-- Counterexample witness for Eq. `(2)` (`main.tex:175`): using `exp(i γ Z_0 Z_1)` instead of
`exp(i (γ/2) Z_0 Z_1)` in `qaoaCost (⊤ : SimpleGraph (Fin 2)) (π / 2)` disagrees with
`U_C(π / 2)` even up to any global phase `c : ℂ`. -/
theorem eq2_unrescaled_counterexample :
    ¬∃ c : ℂ,
      (qaoaCost (⊤ : SimpleGraph (Fin 2)) (Real.pi / 2) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      c • exp ((Complex.I * (Real.pi / 2 : ℂ)) • pauliZZOn 0 1) := by
  rintro ⟨c, hc⟩
  have hL : (qaoaCost (⊤ : SimpleGraph (Fin 2)) (Real.pi / 2) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      Matrix.diagonal fun x =>
        if x 0 = x 1 then 1 else Complex.exp (-Complex.I * (Real.pi / 2 : ℂ)) := by
    have he : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        fin_cases a <;> fin_cases b <;> simp
    have hdiag : (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) •
          maxCutHamiltonian (⊤ : SimpleGraph (Fin 2)) =
        Matrix.diagonal fun x : Fin 2 → Bool =>
          if x 0 = x 1 then 0 else -Complex.I * (Real.pi / 2 : ℂ) := by
      rw [maxCutHamiltonian, he, Finset.sum_singleton, edgeCutTerm_mk]
      ext y z
      rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        pauliZZOn_apply, Matrix.diagonal_apply]
      rcases eq_or_ne y z with rfl | hyz
      · cases y 0 <;> cases y 1 <;> simp <;> ring
      · simp [hyz]
    dsimp [qaoaCost]
    rw [hdiag, Matrix.exp_diagonal]
    ext y z
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
    rcases eq_or_ne y z with rfl | hyz
    · by_cases heq : y 0 = y 1 <;> simp [heq, Complex.exp_eq_exp_ℂ]
    · simp [hyz]
  have hR : exp ((Complex.I * (Real.pi / 2 : ℂ)) • pauliZZOn 0 1) =
      Matrix.diagonal fun x : Fin 2 → Bool =>
        if x 0 = x 1 then Complex.exp (Complex.I * (Real.pi / 2 : ℂ))
        else Complex.exp (-Complex.I * (Real.pi / 2 : ℂ)) := by
    have hdiag : (Complex.I * (Real.pi / 2 : ℂ)) • pauliZZOn 0 1 =
        Matrix.diagonal fun x : Fin 2 → Bool =>
          if x 0 = x 1 then Complex.I * (Real.pi / 2 : ℂ)
          else -Complex.I * (Real.pi / 2 : ℂ) := by
      ext y z
      rw [Matrix.smul_apply, pauliZZOn_apply, Matrix.diagonal_apply]
      rcases eq_or_ne y z with rfl | hyz
      · cases y 0 <;> cases y 1 <;> simp
      · simp [hyz]
    rw [hdiag, Matrix.exp_diagonal]
    ext y z
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
    rcases eq_or_ne y z with rfl | hyz
    · by_cases heq : y 0 = y 1 <;> simp [heq, Complex.exp_eq_exp_ℂ]
    · simp [hyz]
  rw [hL, hR] at hc
  have h00 := congr_fun (congr_fun hc (fun _ => false)) (fun _ => false)
  have h01 := congr_fun (congr_fun hc (fun k => decide (k = 1))) (fun k => decide (k = 1))
  rw [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply] at h00 h01
  simp only [↓reduceIte, smul_eq_mul] at h00 h01
  split_ifs at h01 with hf
  · exact absurd hf (by decide)
  have hpi : Complex.exp (Complex.I * (Real.pi / 2 : ℂ)) = Complex.I := by
    have := Complex.exp_pi_div_two_mul_I
    rwa [mul_comm] at this
  have hmpi : Complex.exp (-Complex.I * (Real.pi / 2 : ℂ)) = -Complex.I := by
    have h1 : -Complex.I * (Real.pi / 2 : ℂ) = -(Complex.I * (Real.pi / 2 : ℂ)) := by ring
    rw [h1, Complex.exp_neg, hpi]
    simp
  rw [hpi] at h00
  rw [hmpi] at h01
  have hc1 : c = -Complex.I := by
    have := congr_arg (· * (-Complex.I)) h00
    simp only [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one, one_mul] at this
    exact this.symm
  rw [hc1] at h01
  have h01' : -Complex.I = -1 := by
    calc -Complex.I = -Complex.I * -Complex.I := h01
      _ = -1 := by simp [Complex.I_mul_I]
  have h_im : (-Complex.I).im = (-1 : ℂ).im := congrArg Complex.im h01'
  simp at h_im

/-- Non-commutativity witness for Eq. `(2)`: the two-qubit gate `exp(i (π/4) Z₀ Z₁)` and the
single-qubit mixer `exp(-i (π/4) X₀)` do not commute, so `∏_{ij, k}` cannot be interleaved
arbitrarily. -/
theorem zz_mixer_noncommuting_witness :
    ¬Commute (exp ((Complex.I * (Real.pi / 4 : ℂ)) • pauliZZOn (0 : Fin 2) 1))
      (exp ((-Complex.I * (Real.pi / 4 : ℂ)) • pauliXOn (0 : Fin 2))) := by
  intro hcomm
  have hZ : exp ((Complex.I * (Real.pi / 4 : ℂ)) • pauliZZOn (0 : Fin 2) 1) =
      Matrix.diagonal fun x : Fin 2 → Bool =>
        if x 0 = x 1 then Complex.exp (Complex.I * (Real.pi / 4 : ℂ))
        else Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) := by
    have hd : (Complex.I * (Real.pi / 4 : ℂ)) • pauliZZOn (0 : Fin 2) 1 =
        Matrix.diagonal fun x : Fin 2 → Bool =>
          if x 0 = x 1 then Complex.I * (Real.pi / 4 : ℂ) else -Complex.I * (Real.pi / 4 : ℂ) := by
      ext y z
      rw [Matrix.smul_apply, pauliZZOn_apply, Matrix.diagonal_apply]
      rcases eq_or_ne y z with rfl | hyz
      · cases y 0 <;> cases y 1 <;> simp
      · simp [hyz]
    rw [hd, Matrix.exp_diagonal]
    ext y z
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
    rcases eq_or_ne y z with rfl | hyz
    · by_cases heq : y 0 = y 1 <;> simp [heq, Complex.exp_eq_exp_ℂ]
    · simp [hyz]
  have hX_mat : pauliXOn (0 : Fin 2) =
      (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
    ext y z
    rw [pauliXOn, pauliXPow_apply, submatrix_apply, kroneckerMap_apply,
      finTwoArrowEquiv_apply, piFinTwoEquiv, pauliX_apply, Matrix.one_apply]
    have hiff : z = y + Pi.single (0 : Fin 2) true ↔ (y 0 = !z 0 ∧ y 1 = z 1) := by
      simp only [funext_iff, Fin.forall_fin_two, Pi.add_apply, Pi.single_apply,
        Fin.isValue, Fin.one_eq_zero_iff, ↓reduceIte]
      cases y 0 <;> cases z 0 <;> cases y 1 <;> cases z 1 <;> decide
    simp only [hiff]
    by_cases h1 : y 0 = !z 0 <;> by_cases h2 : y 1 = z 1 <;> simp [h1, h2]
  have hX_exp : exp ((-Complex.I * (Real.pi / 4 : ℂ)) • pauliXOn (0 : Fin 2)) =
      ((Gate.hadamardMatrix * exp ((-Complex.I * (Real.pi / 4 : ℂ)) • pauliZ) *
        Gate.hadamardMatrix) ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
    have h11 : ((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
        (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
      ext ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp
    have hconj : ((Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool)) *
        ((Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
          (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool)) = 1 := by
      rw [submatrix_mul_equiv, ← mul_kronecker_mul, hadamardMatrix_mul_self, one_mul,
        h11, submatrix_one_equiv]
    have hZ0 : exp ((-Complex.I * (Real.pi / 4 : ℂ)) • pauliZOn (0 : Fin 2)) =
        (exp ((-Complex.I * (Real.pi / 4 : ℂ)) • pauliZ) ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
          (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
      have hpz : (-Complex.I * (Real.pi / 4 : ℂ)) • pauliZ =
          Matrix.diagonal fun b => if b then Complex.I * (Real.pi / 4 : ℂ)
            else -Complex.I * (Real.pi / 4 : ℂ) := by
        ext b c; cases b <;> cases c <;> simp [pauliZ_apply]
      have hpz0 : (-Complex.I * (Real.pi / 4 : ℂ)) • pauliZOn (0 : Fin 2) =
          Matrix.diagonal fun x : Fin 2 → Bool =>
            if x 0 then Complex.I * (Real.pi / 4 : ℂ) else -Complex.I * (Real.pi / 4 : ℂ) := by
        ext y z
        rw [Matrix.smul_apply, pauliZOn_apply, Matrix.diagonal_apply]
        rcases eq_or_ne y z with rfl | hyz
        · by_cases hy0 : y 0 = true <;> simp [hy0]
        · simp [hyz]
      rw [hpz, hpz0, Matrix.exp_diagonal, Matrix.exp_diagonal]
      ext y z
      rw [submatrix_apply, kroneckerMap_apply, Matrix.diagonal_apply, Matrix.diagonal_apply,
        Matrix.one_apply, finTwoArrowEquiv_apply, piFinTwoEquiv]
      rcases eq_or_ne y z with rfl | hyz
      · by_cases hy0 : y 0 = true <;> simp [hy0]
      · by_cases hne0 : y 0 ≠ z 0
        · simp [hyz, hne0]
        · have hne1 : y 1 ≠ z 1 := by
            intro h1
            apply hyz
            funext k
            fin_cases k
            · exact not_not.mp hne0
            · exact h1
          simp [hyz, hne1]
    have hXZ0 : ((Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
          (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool)) *
        ((-Complex.I * (Real.pi / 4 : ℂ)) • pauliZOn (0 : Fin 2)) *
        ((Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
          (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool)) =
        (-Complex.I * (Real.pi / 4 : ℂ)) • pauliXOn (0 : Fin 2) := by
      have hZ0_mat : pauliZOn (0 : Fin 2) =
          (pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
            (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
        ext y z
        rw [pauliZOn_apply, submatrix_apply, kroneckerMap_apply, pauliZ_apply, Matrix.one_apply,
          finTwoArrowEquiv_apply, piFinTwoEquiv]
        rcases eq_or_ne y z with rfl | hyz
        · by_cases hy0 : y 0 = true <;> simp [hy0]
        · by_cases hne0 : y 0 ≠ z 0
          · simp [hyz, hne0]
          · have hne1 : y 1 ≠ z 1 := by
              intro h1
              apply hyz
              funext k
              fin_cases k
              · exact not_not.mp hne0
              · exact h1
            simp [hyz, hne1]
      rw [hZ0_mat, hX_mat, Matrix.mul_smul, Matrix.smul_mul, submatrix_mul_equiv,
        submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul,
        hadamardMatrix_mul_pauliZ_mul_hadamardMatrix, one_mul, mul_one]
    rw [← hXZ0, ← exp_conj_involutive _ _ hconj, hZ0, submatrix_mul_equiv, submatrix_mul_equiv,
      ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]
  set w : ℂ := Complex.exp (Complex.I * (Real.pi / 4 : ℂ))
  have hw_inv : Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) = w⁻¹ := by
    have h1 : -Complex.I * (Real.pi / 4 : ℂ) = -(Complex.I * (Real.pi / 4 : ℂ)) := by ring
    rw [h1, Complex.exp_neg]
  have hw2 : w ^ 2 = Complex.I := by
    rw [sq, ← Complex.exp_add]
    have h1 : Complex.I * (Real.pi / 4 : ℂ) + Complex.I * (Real.pi / 4 : ℂ) =
        (Real.pi / 2 : ℂ) * Complex.I := by ring
    rw [h1, Complex.exp_pi_div_two_mul_I]
  have hw_ne : w ≠ w⁻¹ := by
    intro heq
    have hsq : w ^ 2 = 1 := by
      calc w ^ 2 = w * w := sq w
        _ = w * w⁻¹ := by rw [← heq]
        _ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    rw [hw2] at hsq
    have him := congrArg Complex.im hsq
    simp at him
  have hexpZ : exp ((-Complex.I * (Real.pi / 4 : ℂ)) • pauliZ) =
      Matrix.diagonal fun b => if b then w else w⁻¹ := by
    have hd : (-Complex.I * (Real.pi / 4 : ℂ)) • pauliZ =
        Matrix.diagonal fun b => if b then Complex.I * (Real.pi / 4 : ℂ)
          else -Complex.I * (Real.pi / 4 : ℂ) := by
      ext b c; cases b <;> cases c <;> simp [pauliZ_apply]
    have hw' : exp (Complex.I * (Real.pi / 4 : ℂ)) = w := by
      rw [← Complex.exp_eq_exp_ℂ]
    have hmw : exp (-(Complex.I * (Real.pi / 4 : ℂ))) = w⁻¹ := by
      rw [← neg_mul, ← Complex.exp_eq_exp_ℂ, hw_inv]
    rw [hd, Matrix.exp_diagonal]
    ext b c; cases b <;> cases c <;> simp [hw', hmw]
  have hM01 : (exp ((-Complex.I * (Real.pi / 4 : ℂ)) • pauliXOn (0 : Fin 2)))
      (fun _ => false) (fun k => decide (k = 0)) = (w⁻¹ - w) / 2 := by
    rw [hX_exp, hexpZ, submatrix_apply, kroneckerMap_apply, finTwoArrowEquiv_apply, piFinTwoEquiv]
    have h2 : (((Real.sqrt 2 : ℂ) ^ 2)⁻¹ : ℂ) = 1 / 2 := by
      have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [hsq]; norm_num
    simp [Matrix.mul_apply, Gate.hadamardMatrix, Matrix.one_apply]
    ring_nf
    simp [h2]
    ring
  have hent := congr_fun (congr_fun hcomm.eq (fun _ => false)) (fun k => decide (k = 0))
  rw [Matrix.mul_apply, Matrix.mul_apply, hZ] at hent
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hent
  have h10_cond : ¬(decide True = decide ((1 : Fin 2) = 0)) := by decide
  simp only [h10_cond, ↓reduceIte, hM01, hw_inv] at hent
  change w * ((w⁻¹ - w) / 2) = ((w⁻¹ - w) / 2) * w⁻¹ at hent
  have hdiff : (w⁻¹ - w) / 2 ≠ 0 := by
    intro h0
    apply hw_ne
    have : w⁻¹ - w = 0 := by linear_combination 2 * h0
    exact (sub_eq_zero.mp this).symm
  have hmul : w = w⁻¹ := mul_left_cancel₀ hdiff (by
    calc ((w⁻¹ - w) / 2) * w = w * ((w⁻¹ - w) / 2) := mul_comm _ _
      _ = ((w⁻¹ - w) / 2) * w⁻¹ := hent)
  exact hw_ne hmul

/-! ### Expectation value decomposition and causal lightcone cancellation -/

/-- Quantum expectation value `⟨ψ | O | ψ⟩` of an operator `O` in state `ψ`. -/
noncomputable def expectation {n : ℕ} (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ψ : Qubits n) : ℂ :=
  inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) O ψ)

private theorem expectation_unitaryEquiv {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ)
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ψ : Qubits n) :
    expectation O (unitaryEquiv U ψ) =
      expectation ((U : Matrix _ _ ℂ)ᴴ * O * (U : Matrix _ _ ℂ)) ψ := by
  dsimp [expectation]
  simp only [PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, unitaryEquiv_apply,
    RCLike.inner_apply, starRingEnd_apply]
  have hL : (∑ i : Fin n → Bool,
      ((O *ᵥ ((U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp)) i) *
        star (((U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp) i)) =
      ∑ i : Fin n → Bool, ∑ l : Fin n → Bool, ∑ k : Fin n → Bool, ∑ m : Fin n → Bool,
        star (ψ.ofLp l) * star ((U : Matrix _ _ ℂ) i l) * O i k * (U : Matrix _ _ ℂ) k m *
          ψ.ofLp m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hR : (∑ l : Fin n → Bool,
      ((((U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * O *
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ ψ.ofLp) l) *
        star (ψ.ofLp l)) =
      ∑ l : Fin n → Bool, ∑ m : Fin n → Bool, ∑ k : Fin n → Bool, ∑ i : Fin n → Bool,
        star (ψ.ofLp l) * star ((U : Matrix _ _ ℂ) i l) * O i k * (U : Matrix _ _ ℂ) k m *
          ψ.ofLp m := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  calc
    (∑ i, ∑ k, ∑ m,
        star (ψ.ofLp l) * star ((U : Matrix _ _ ℂ) i l) * O i k * (U : Matrix _ _ ℂ) k m *
          ψ.ofLp m)
      = ∑ i, ∑ m, ∑ k,
          star (ψ.ofLp l) * star ((U : Matrix _ _ ℂ) i l) * O i k * (U : Matrix _ _ ℂ) k m *
            ψ.ofLp m := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ m, ∑ i, ∑ k,
          star (ψ.ofLp l) * star ((U : Matrix _ _ ℂ) i l) * O i k * (U : Matrix _ _ ℂ) k m *
            ψ.ofLp m := Finset.sum_comm
    _ = ∑ m, ∑ k, ∑ i,
          star (ψ.ofLp l) * star ((U : Matrix _ _ ℂ) i l) * O i k * (U : Matrix _ _ ℂ) k m *
            ψ.ofLp m := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_comm

/-- **Expectation decomposition (`main.tex:186`)**: the MaxCut energy expectation splits as the
sum of local two-qubit edge expectations. -/
theorem expectation_maxCut_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (ψ : Qubits n) :
    expectation (maxCutHamiltonian G) ψ =
      ∑ e ∈ G.edgeFinset, expectation (edgeCutTerm e) ψ := by
  simp only [expectation, maxCutHamiltonian, map_sum, FunLike.coe_sum,
    Finset.sum_apply, inner_sum]

/-- Single unitary cancellation: if `U` commutes with `O`, then `U† O U = O` and `⟨Uψ|O|Uψ⟩ =
⟨ψ|O|ψ⟩`. -/
theorem expectation_conj_eq_of_commute {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ)
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hcomm : Commute (U : Matrix _ _ ℂ) O) (ψ : Qubits n) :
    expectation O (unitaryEquiv U ψ) = expectation O ψ := by
  rw [expectation_unitaryEquiv]
  have hU_mem : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
    have h : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∈ unitaryGroup (Fin n → Bool) ℂ := U.2
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at h
    exact h
  have hUU : (U : Matrix _ _ ℂ)ᴴ * O * (U : Matrix _ _ ℂ) = O := by
    rw [mul_assoc, ← hcomm.eq, ← mul_assoc, hU_mem, one_mul]
  rw [hUU]

/-- Predicate asserting that observable `O` acts nontrivially only on qubits in `S`, i.e., `O` is
diagonal off `S` and its matrix entries on `S` depend only on `(y|_S, x|_S)`. -/
def SupportsOn {n : ℕ} (S : Finset (Fin n))
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  (∀ y x, (∃ j ∉ S, y j ≠ x j) → O y x = 0) ∧
  (∀ y₁ x₁ y₂ x₂,
    (∀ j ∈ S, y₁ j = y₂ j ∧ x₁ j = x₂ j) →
    (∀ j ∉ S, y₁ j = x₁ j ∧ y₂ j = x₂ j) →
    O y₁ x₁ = O y₂ x₂)

/-- A placed gate whose wires are disjoint from `S` commutes with any observable supported
on `S`. -/
theorem commute_placedGate_of_supportsOn {n : ℕ} {S : Finset (Fin n)}
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hO : SupportsOn S O)
    (g : PlacedGate n) (hdisj : ∀ i, g.wires i ∉ S) :
    Commute (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) O := by
  ext y x
  simp only [Matrix.mul_apply]
  classical
  let zL : Fin n → Bool := fun j => if j ∈ S then y j else x j
  let wR : Fin n → Bool := fun j => if j ∈ S then x j else y j
  have hL : (∑ z, (g.matrix : Matrix _ _ ℂ) y z * O z x) =
      (g.matrix : Matrix _ _ ℂ) y zL * O zL x := by
    refine Finset.sum_eq_single zL (fun z _ hz => ?_) (fun h => absurd (Finset.mem_univ zL) h)
    by_cases hA : ∀ j, (¬∃ i, g.wires i = j) → y j = z j
    · have hneq : ∃ j ∉ S, z j ≠ x j := by
        by_contra hall
        push Not at hall
        apply hz
        funext j
        by_cases hj : j ∈ S
        · simp only [zL, hj, ↓reduceIte]
          exact (hA j fun ⟨i, hi⟩ => hdisj i (hi ▸ hj)).symm
        · simp only [zL, hj, ↓reduceIte]
          exact hall j hj
      rw [hO.1 z x hneq, mul_zero]
    · rw [PlacedGate.matrix_apply, ite_eq_right (fun h => absurd h hA), zero_mul]
  have hR : (∑ w, O y w * (g.matrix : Matrix _ _ ℂ) w x) =
      O y wR * (g.matrix : Matrix _ _ ℂ) wR x := by
    refine Finset.sum_eq_single wR (fun w _ hw => ?_) (fun h => absurd (Finset.mem_univ wR) h)
    by_cases hA : ∀ j, (¬∃ i, g.wires i = j) → w j = x j
    · have hneq : ∃ j ∉ S, y j ≠ w j := by
        by_contra hall
        push Not at hall
        apply hw
        funext j
        by_cases hj : j ∈ S
        · simp only [wR, hj, ↓reduceIte]
          exact hA j fun ⟨i, hi⟩ => hdisj i (hi ▸ hj)
        · simp only [wR, hj, ↓reduceIte]
          exact (hall j hj).symm
      rw [hO.1 y w hneq, zero_mul]
    · rw [PlacedGate.matrix_apply, ite_eq_right (fun h => absurd h hA), mul_zero]
  rw [hL, hR, mul_comm ((g.matrix : Matrix _ _ ℂ) y zL)]
  by_cases hoff : ∀ j, j ∉ S → (¬∃ i, g.wires i = j) → y j = x j
  · have hg1 : (g.matrix : Matrix _ _ ℂ) y zL = (g.matrix : Matrix _ _ ℂ) wR x := by
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      have hc1 : ∀ j, (¬∃ i, g.wires i = j) → y j = zL j := by
        intro j hj
        by_cases hjS : j ∈ S
        · simp [zL, hjS]
        · simp [zL, hjS, hoff j hjS hj]
      have hc2 : ∀ j, (¬∃ i, g.wires i = j) → wR j = x j := by
        intro j hj
        by_cases hjS : j ∈ S
        · simp [wR, hjS]
        · simp [wR, hjS, hoff j hjS hj]
      have hif1 :
          (if ∀ j, (¬∃ i, g.wires i = j) → y j = zL j then
              (g.gate : Matrix _ _ ℂ) (y ∘ g.wires) (zL ∘ g.wires) else 0) =
            (g.gate : Matrix _ _ ℂ) (y ∘ g.wires) (zL ∘ g.wires) := by
        simp only [eq_true hc1, ↓reduceIte]
      have hif2 :
          (if ∀ j, (¬∃ i, g.wires i = j) → wR j = x j then
              (g.gate : Matrix _ _ ℂ) (wR ∘ g.wires) (x ∘ g.wires) else 0) =
            (g.gate : Matrix _ _ ℂ) (wR ∘ g.wires) (x ∘ g.wires) := by
        simp only [eq_true hc2, ↓reduceIte]
      rw [hif1, hif2]
      have hcomp1 : zL ∘ g.wires = x ∘ g.wires := by
        funext i; simp [zL, hdisj i]
      have hcomp2 : wR ∘ g.wires = y ∘ g.wires := by
        funext i; simp [wR, hdisj i]
      rw [hcomp1, hcomp2]
    have hO1 : O zL x = O y wR := by
      refine hO.2 zL x y wR ?_ ?_
      · intro j hj; simp [zL, wR, hj]
      · intro j hj; simp [zL, wR, hj]
    rw [hg1, hO1]
  · push Not at hoff
    obtain ⟨j, hjS, hjW, hjne⟩ := hoff
    have hnot : ¬∃ i, g.wires i = j := fun ⟨i, hi⟩ => hjW i hi
    have hg1 : (g.matrix : Matrix _ _ ℂ) y zL = 0 := by
      rw [PlacedGate.matrix_apply, ite_eq_right]
      intro h; apply hjne
      have := h j hnot
      simpa [zL, hjS] using this
    have hg2 : (g.matrix : Matrix _ _ ℂ) wR x = 0 := by
      rw [PlacedGate.matrix_apply, ite_eq_right]
      intro h; apply hjne
      have := h j hnot
      simpa [wR, hjS] using this
    rw [hg1, hg2]
    simp

private theorem supportsOn_conj_placedGate {n : ℕ} {S : Finset (Fin n)}
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hO : SupportsOn S O) (g : PlacedGate n) :
    SupportsOn (S ∪ Finset.univ.image g.wires)
      ((g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * O *
        (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  classical
  set S' := S ∪ Finset.univ.image g.wires
  set G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  have hmem_G : ∀ {j}, j ∉ S' → ¬∃ i, g.wires i = j := by
    intro j hj ⟨i, hi⟩
    apply hj
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
  constructor
  · intro y x ⟨j, hjS', hjne⟩
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases huv : u j = v j
    · by_cases hvy : v j = x j
      · by_cases huy : u j = y j
        · exact absurd (huy.symm.trans (huv.trans hvy)) hjne
        · have hg0 : G u y = 0 := by
            dsimp only [G]
            rw [PlacedGate.matrix_apply, ite_eq_right]
            exact fun h => huy (h j (hmem_G hjS'))
          simp [conjTranspose_apply, hg0]
      · have hg0 : G v x = 0 := by
          dsimp only [G]
          rw [PlacedGate.matrix_apply, ite_eq_right]
          exact fun h => hvy (h j (hmem_G hjS'))
        simp [hg0]
    · have hO0 : O u v = 0 := hO.1 u v ⟨j, fun h => hjS' (Finset.mem_union_left _ h), huv⟩
      simp [hO0]
  · intro y₁ x₁ y₂ x₂ hS' hoff
    have hsum_eq (y x : Fin n → Bool) (hyx : ∀ j ∉ S', y j = x j) :
        (Gᴴ * O * G) y x =
          ∑ b : {j : Fin n // j ∈ S'} → Bool, ∑ a : {j : Fin n // j ∈ S'} → Bool,
            let mk : ({j : Fin n // j ∈ S'} → Bool) → (Fin n → Bool) :=
              fun c j => if hj : j ∈ S' then c ⟨j, hj⟩ else y j
            star (G (mk a) y) * O (mk a) (mk b) * G (mk b) x := by
      let mk : ({j : Fin n // j ∈ S'} → Bool) → (Fin n → Bool) :=
        fun c j => if hj : j ∈ S' then c ⟨j, hj⟩ else y j
      let e : ({j : Fin n // j ∈ S'} → Bool) ≃ {u : Fin n → Bool // ∀ j ∉ S', u j = y j} :=
        ⟨fun c => ⟨mk c, fun j hj => by simp [mk, hj]⟩,
         fun u c => u.1 c.1,
         fun c => by funext ⟨j, hj⟩; simp [mk, hj],
         fun u => Subtype.ext (by
           funext j
           by_cases hj : j ∈ S' <;> simp [mk, hj, u.2])⟩
      have hterm (v : Fin n → Bool) : (Gᴴ * O) y v * G v x =
          if ∀ j ∉ S', v j = y j then
            ∑ a : {j : Fin n // j ∈ S'} → Bool, star (G (mk a) y) * O (mk a) v * G v x
          else 0 := by
        split_ifs with hv
        · rw [Matrix.mul_apply, Finset.sum_mul]
          have hsub : (∑ u : Fin n → Bool, Gᴴ y u * O u v * G v x) =
              ∑ u : Fin n → Bool, if ∀ j ∉ S', u j = y j then
                star (G u y) * O u v * G v x else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            split_ifs with hu
            · simp [conjTranspose_apply]
            · push Not at hu
              obtain ⟨j, hjS', hjne⟩ := hu
              have hg0 : G u y = 0 := by
                dsimp only [G]
                rw [PlacedGate.matrix_apply, ite_eq_right]
                exact fun h => hjne (h j (hmem_G hjS'))
              simp [conjTranspose_apply, hg0]
          rw [hsub, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,
            show (Finset.univ : Finset (Fin n → Bool)).subtype (fun a => ∀ j ∉ S', a j = y j) =
              Finset.univ by ext; simp]
          exact Fintype.sum_equiv e.symm
            (fun u : {u : Fin n → Bool // ∀ j ∉ S', u j = y j} =>
              star (G u.1 y) * O u.1 v * G v x)
            (fun a : {j : Fin n // j ∈ S'} → Bool =>
              star (G (mk a) y) * O (mk a) v * G v x)
            (fun u => by
              have hu : (u : Fin n → Bool) = mk (e.symm u) :=
                (congrArg Subtype.val (e.apply_symm_apply u)).symm
              rw [← hu])
        · push Not at hv
          obtain ⟨j, hjS', hjne⟩ := hv
          have hvx : v j ≠ x j := fun h => hjne (h.trans (hyx j hjS').symm)
          have hg0 : G v x = 0 := by
            dsimp only [G]
            rw [PlacedGate.matrix_apply, ite_eq_right]
            exact fun h => hvx (h j (hmem_G hjS'))
          simp [hg0]
      rw [Matrix.mul_apply]
      have hv_sum : (∑ v : Fin n → Bool, (Gᴴ * O) y v * G v x) =
          ∑ v : Fin n → Bool, if ∀ j ∉ S', v j = y j then
            ∑ a : {j : Fin n // j ∈ S'} → Bool, star (G (mk a) y) * O (mk a) v * G v x
          else 0 := Finset.sum_congr rfl fun v _ => hterm v
      rw [hv_sum, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,
        show (Finset.univ : Finset (Fin n → Bool)).subtype (fun a => ∀ j ∉ S', a j = y j) =
          Finset.univ by ext; simp]
      exact Fintype.sum_equiv e.symm
        (fun v : {v : Fin n → Bool // ∀ j ∉ S', v j = y j} =>
          ∑ a : {j : Fin n // j ∈ S'} → Bool, star (G (mk a) y) * O (mk a) v.1 * G v.1 x)
        (fun b : {j : Fin n // j ∈ S'} → Bool =>
          ∑ a : {j : Fin n // j ∈ S'} → Bool,
            star (G (mk a) y) * O (mk a) (mk b) * G (mk b) x)
        (fun v => by
          have hv' : (v : Fin n → Bool) = mk (e.symm v) :=
            (congrArg Subtype.val (e.apply_symm_apply v)).symm
          rw [← hv'])
    rw [hsum_eq y₁ x₁ (fun j hj => (hoff j hj).1), hsum_eq y₂ x₂ (fun j hj => (hoff j hj).2)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    let mk1 : ({j : Fin n // j ∈ S'} → Bool) → (Fin n → Bool) :=
      fun c j => if hj : j ∈ S' then c ⟨j, hj⟩ else y₁ j
    let mk2 : ({j : Fin n // j ∈ S'} → Bool) → (Fin n → Bool) :=
      fun c j => if hj : j ∈ S' then c ⟨j, hj⟩ else y₂ j
    have hg_eq (c : {j : Fin n // j ∈ S'} → Bool) (z₁ z₂ : Fin n → Bool)
        (hzS' : ∀ j ∈ S', z₁ j = z₂ j) (hzoff₁ : ∀ j ∉ S', z₁ j = y₁ j)
        (hzoff₂ : ∀ j ∉ S', z₂ j = y₂ j) : G (mk1 c) z₁ = G (mk2 c) z₂ := by
      simp only [G]
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      have hiff : (∀ j, (¬∃ i, g.wires i = j) → mk1 c j = z₁ j) ↔
          (∀ j, (¬∃ i, g.wires i = j) → mk2 c j = z₂ j) := by
        constructor <;> intro h j hj
        · by_cases hjS' : j ∈ S'
          · simpa [mk1, mk2, hjS', hzS' j hjS'] using h j hj
          · simp [mk2, hjS', hzoff₂ j hjS']
        · by_cases hjS' : j ∈ S'
          · simpa [mk1, mk2, hjS', hzS' j hjS'] using h j hj
          · simp [mk1, hjS', hzoff₁ j hjS']
      have hcomp1 : mk1 c ∘ g.wires = mk2 c ∘ g.wires := by
        funext i
        have hiS' : g.wires i ∈ S' :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        simp [mk1, mk2, hiS']
      have hcomp2 : z₁ ∘ g.wires = z₂ ∘ g.wires := by
        funext i
        have hiS' : g.wires i ∈ S' :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        exact hzS' _ hiS'
      by_cases h1 : ∀ j, (¬∃ i, g.wires i = j) → mk1 c j = z₁ j
      · have h2 := hiff.mp h1
        simp only [eq_true h1, eq_true h2, ↓reduceIte, hcomp1, hcomp2]
      · have h2 : ¬∀ j, (¬∃ i, g.wires i = j) → mk2 c j = z₂ j :=
          fun h => h1 (hiff.mpr h)
        simp only [eq_false h1, eq_false h2, ↓reduceIte]
    have hGa := hg_eq a y₁ y₂ (fun j hj => (hS' j hj).1) (fun _ _ => rfl) (fun _ _ => rfl)
    have hGb := hg_eq b x₁ x₂ (fun j hj => (hS' j hj).2)
      (fun j hj => (hoff j hj).1.symm) (fun j hj => (hoff j hj).2.symm)
    have hOab : O (mk1 a) (mk1 b) = O (mk2 a) (mk2 b) := by
      by_cases hdiff : ∃ j, ∃ hj : j ∈ S', j ∉ S ∧ a ⟨j, hj⟩ ≠ b ⟨j, hj⟩
      · obtain ⟨j, hjS', hjS, hne⟩ := hdiff
        have h1 : O (mk1 a) (mk1 b) = 0 := hO.1 (mk1 a) (mk1 b) ⟨j, hjS, by simp [mk1, hjS', hne]⟩
        have h2 : O (mk2 a) (mk2 b) = 0 := hO.1 (mk2 a) (mk2 b) ⟨j, hjS, by simp [mk2, hjS', hne]⟩
        rw [h1, h2]
      · push Not at hdiff
        refine hO.2 (mk1 a) (mk1 b) (mk2 a) (mk2 b) ?_ ?_
        · intro j hj
          have hjS' : j ∈ S' := Finset.mem_union_left _ hj
          simp [mk1, mk2, hjS']
        · intro j hj
          by_cases hjS' : j ∈ S'
          · simp [mk1, mk2, hjS', hdiff j hjS' hj]
          · simp [mk1, mk2, hjS']
    change star (G (mk1 a) y₁) * O (mk1 a) (mk1 b) * G (mk1 b) x₁ =
      star (G (mk2 a) y₂) * O (mk2 a) (mk2 b) * G (mk2 b) x₂
    rw [hGa, hGb, hOab]

/-- Backward causal lightcone filter on a circuit `C : Circuit n` (applied front-to-back, i.e.,
`g :: rest` applies `g` first and `rest` after): a gate `g` affects `S` iff its wires intersect the
backward lightcone support of `rest` starting from `S`. -/
def lightconeStep {n : ℕ} (S : Finset (Fin n)) : Circuit n → Circuit n × Finset (Fin n)
  | [] => ([], S)
  | g :: C =>
    let (C', S') := lightconeStep S C
    if ∃ i, g.wires i ∈ S' then
      (g :: C', S' ∪ Finset.univ.image g.wires)
    else
      (C', S')

/-- The causal lightcone subcircuit for observable support `S`. -/
def lightconeCircuit {n : ℕ} (S : Finset (Fin n)) (C : Circuit n) : Circuit n :=
  (lightconeStep S C).1

private theorem lightconeStep_spec {n : ℕ} (S : Finset (Fin n))
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hO : SupportsOn S O) (C : Circuit n) :
    let res := lightconeStep S C
    SupportsOn res.2 ((Circuit.matrix C : Matrix _ _ ℂ)ᴴ * O * (Circuit.matrix C : Matrix _ _ ℂ)) ∧
      ((Circuit.matrix C : Matrix _ _ ℂ)ᴴ * O * (Circuit.matrix C : Matrix _ _ ℂ) =
        (Circuit.matrix res.1 : Matrix _ _ ℂ)ᴴ * O * (Circuit.matrix res.1 : Matrix _ _ ℂ)) := by
  induction C with
  | nil =>
    simp [lightconeStep, Circuit.matrix_nil, hO]
  | cons g C ih =>
    obtain ⟨hsup, heq⟩ := ih
    dsimp only [lightconeStep]
    split_ifs with hhit
    · constructor
      · have hconj :
            ((Circuit.matrix (g :: C) : Matrix _ _ ℂ)ᴴ * O *
              (Circuit.matrix (g :: C) : Matrix _ _ ℂ)) =
            (g.matrix : Matrix _ _ ℂ)ᴴ *
              ((Circuit.matrix C : Matrix _ _ ℂ)ᴴ * O * (Circuit.matrix C : Matrix _ _ ℂ)) *
              (g.matrix : Matrix _ _ ℂ) := by
          simp only [Circuit.matrix_cons, Submonoid.coe_mul, conjTranspose_mul, mul_assoc]
        rw [hconj]
        exact supportsOn_conj_placedGate hsup g
      · calc
          ((Circuit.matrix (g :: C) : Matrix _ _ ℂ)ᴴ * O *
              (Circuit.matrix (g :: C) : Matrix _ _ ℂ))
            = (g.matrix : Matrix _ _ ℂ)ᴴ *
                ((Circuit.matrix C : Matrix _ _ ℂ)ᴴ * O * (Circuit.matrix C : Matrix _ _ ℂ)) *
                (g.matrix : Matrix _ _ ℂ) := by
              simp only [Circuit.matrix_cons, Submonoid.coe_mul, conjTranspose_mul, mul_assoc]
          _ = (g.matrix : Matrix _ _ ℂ)ᴴ *
                ((Circuit.matrix (lightconeStep S C).1 : Matrix _ _ ℂ)ᴴ * O *
                  (Circuit.matrix (lightconeStep S C).1 : Matrix _ _ ℂ)) *
                (g.matrix : Matrix _ _ ℂ) := by
              rw [heq]
          _ = (Circuit.matrix (g :: (lightconeStep S C).1) : Matrix _ _ ℂ)ᴴ * O *
                (Circuit.matrix (g :: (lightconeStep S C).1) : Matrix _ _ ℂ) := by
              simp only [Circuit.matrix_cons, Submonoid.coe_mul, conjTranspose_mul, mul_assoc]
    · push Not at hhit
      have hcomm := commute_placedGate_of_supportsOn hsup g hhit
      have hU : (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
          (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
        have h : (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∈
            unitaryGroup (Fin n → Bool) ℂ := g.matrix.2
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at h
        exact h
      have hcancel :
          ((Circuit.matrix (g :: C) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * O *
            (Circuit.matrix (g :: C) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
          (Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * O *
            (Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
        set G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
          (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        set U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
          (Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        calc
          ((Circuit.matrix (g :: C) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * O *
              (Circuit.matrix (g :: C) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
            = Gᴴ * (Uᴴ * O * U) * G := by
              simp only [G, U, Circuit.matrix_cons, Submonoid.coe_mul, conjTranspose_mul, mul_assoc]
          _ = Gᴴ * (G * (Uᴴ * O * U)) := by
              rw [mul_assoc Gᴴ (Uᴴ * O * U) G, ← hcomm.eq]
          _ = Uᴴ * O * U := by
              rw [← mul_assoc Gᴴ G (Uᴴ * O * U), hU, one_mul]
      exact ⟨hcancel ▸ hsup, hcancel.trans heq⟩

/-- **Lightcone cancellation (`main.tex:188–190`)**: pruning gates outside the causal lightcone of
an observable `O` supported on `S` preserves the expectation value `⟨C ψ | O | C ψ⟩` identically. -/
theorem expectation_lightconeCircuit_eq {n : ℕ} (S : Finset (Fin n))
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hO : SupportsOn S O)
    (C : Circuit n) (ψ : Qubits n) :
    expectation O (C.eval ψ) = expectation O ((lightconeCircuit S C).eval ψ) := by
  have hspec := (lightconeStep_spec S O hO C).2
  rw [show C.eval ψ = unitaryEquiv (Circuit.matrix C) ψ from rfl,
    show (lightconeCircuit S C).eval ψ = unitaryEquiv (Circuit.matrix (lightconeCircuit S C)) ψ
      from rfl,
    expectation_unitaryEquiv, expectation_unitaryEquiv]
  dsimp [lightconeCircuit]
  rw [hspec]

/-- Pruning a singleton gate disjoint from `S` produces the empty circuit. -/
theorem lightconeCircuit_singleton_of_disjoint {n : ℕ} (S : Finset (Fin n)) (g : PlacedGate n)
    (h : ∀ i, g.wires i ∉ S) : lightconeCircuit S [g] = [] := by
  simp [lightconeCircuit, lightconeStep, h]

/-- Every edge cut operator `edgeCutTerm s(i, j)` is supported on `{i, j}`. -/
theorem supportsOn_edgeCutTerm {n : ℕ} (i j : Fin n) :
    SupportsOn {i, j} (edgeCutTerm s(i, j)) := by
  constructor
  · intro y x ⟨k, hk, hne⟩
    rw [edgeCutTerm_mk, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, pauliZZOn_apply]
    have hyx : y ≠ x := fun h => hne (congr_fun h k)
    simp [hyx]
  · intro y₁ x₁ y₂ x₂ hS hoff
    rw [edgeCutTerm_mk, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      pauliZZOn_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, pauliZZOn_apply]
    have hdiag : y₁ = x₁ ↔ y₂ = x₂ := by
      constructor <;> intro heq <;> funext k <;> by_cases hk : k ∈ ({i, j} : Finset (Fin n))
      · rw [← (hS k hk).1, ← (hS k hk).2, heq]
      · exact (hoff k hk).2
      · rw [(hS k hk).1, (hS k hk).2, heq]
      · exact (hoff k hk).1
    have hi := hS i (by simp)
    have hj := hS j (by simp)
    rcases eq_or_ne y₁ x₁ with hy1 | hy1
    · have hy2 : y₂ = x₂ := hdiag.mp hy1
      subst hy1 hy2
      simp [hi.2, hj.2]
    · have hy2 : y₂ ≠ x₂ := fun h => hy1 (hdiag.mpr h)
      simp [hy1, hy2]

end Papers.arxiv_2106_15740
