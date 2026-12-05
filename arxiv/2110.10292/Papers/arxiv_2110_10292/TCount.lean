module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Gheorghiu, Michele Mosca, Priyanka
   Mukhopadhyay, "T-count and T-depth of any multi-qubit unitary", arXiv:2110.10292,
   https://arxiv.org/abs/2110.10292, DOI: https://doi.org/10.1038/s41534-022-00651-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2110_10292.Clifford
public import Papers.arxiv_2110_10292.Distance
public import Papers.arxiv_2110_10292.Pauli

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clifford+T Circuits, T-Count, Theorem 2.1, and Benchmark Gates

This module formalizes Section 2.2 (`main.tex` L369–412) and Appendix B (`main.tex` L981–1000) of
Gheorghiu, Mosca, and Mukhopadhyay, *"T-count and T-depth of any multi-qubit unitary"*
(`arXiv:2110.10292`):

* The Clifford+T gate set $\{H, S, \mathrm{CNOT}, T\}$, circuit T-count, exact and
  $\epsilon$-approximate implementability, T-count $\mathcal{T}(U)$, and $\epsilon$-T-count
  $\mathcal{T}^\epsilon(W)$.
* The Pauli rotation unitaries $R(P) = \frac{1 + e^{i\pi/4}}{2} \mathbb{I} +
  \frac{1 - e^{i\pi/4}}{2} P$ and their Clifford conjugation and squaring identities.
* **Theorem 2.1** (`\label{thm:decompose}`, Proposition 1 in [GKMR14]): every exactly implementable
  $U \in \mathcal{J}_n$ admits a T-count-optimal decomposition
  $U = e^{i\phi} \left(\prod_{i = \mathcal{T}(U)}^{1} R(P_i)\right) C_0$ with $\phi \in [0, 2\pi)$,
  $C_0 \in \mathcal{C}_n$, non-identity $P_i \in \mathcal{P}_n \setminus \{\mathbb{I}\}$, no
  adjacent duplicates $P_i \neq P_{i+1}$, and explicit Clifford conjugators $C_i \in \mathcal{C}_n$
  satisfying $P_i = C_i Z_{(q_i)} C_i^\dagger$ and $R(P_i) = C_i T_{(q_i)} C_i^\dagger$.
* Appendix B benchmark unitaries: the two-qubit controlled-$R_z(\theta)$ gate
  (`eqn:cRz`) and the two-qubit Givens rotation $G(\theta)$ (`eqn:givens`).

## Main definitions

* `Papers.arxiv_2110_10292.placedT`, `Papers.arxiv_2110_10292.cliffordTCircuitGateSet`,
  `Papers.arxiv_2110_10292.cliffordTGroup`: placed $T$-gate, Clifford+T circuit gate set, and
  Clifford+T subgroup $\mathcal{J}_n'$.
* `Papers.arxiv_2110_10292.circuitTCount`, `Papers.arxiv_2110_10292.IsExactlyImplementable`,
  `Papers.arxiv_2110_10292.tCount`, `Papers.arxiv_2110_10292.IsEpsApproxImplementable`,
  `Papers.arxiv_2110_10292.epsTCount`: T-count and $\epsilon$-T-count definitions.
* `Papers.arxiv_2110_10292.pauliRot`: T-count-1 unitary $R(P)$.
* `Papers.arxiv_2110_10292.cRzGate`, `Papers.arxiv_2110_10292.givensGate`: Appendix B
  two-qubit gates.

## Main results

* `Papers.arxiv_2110_10292.thm_decompose`: Theorem 2.1.
* `Papers.arxiv_2110_10292.epsTCount_zero_eq_tCount`: specialization at $\epsilon = 0$.
-/

public section

namespace Papers.arxiv_2110_10292

open Matrix Finset Cslib.Quantum

/-! ### Phase gate algebra -/

theorem phaseGate_zero (n : ℕ) : phaseGate (n := n) 0 = 1 := by
  apply Subtype.ext; simp

theorem phaseGate_add {n : ℕ} (φ ψ : ℝ) :
    phaseGate (n := n) (φ + ψ) = phaseGate φ * phaseGate ψ := by
  apply Subtype.ext
  simp only [coe_phaseGate, Submonoid.coe_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul, Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]

theorem phaseGate_mul_comm {n : ℕ} (φ : ℝ) (U : Gate n) :
    phaseGate φ * U = U * phaseGate φ := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, coe_phaseGate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

/-- Every real phase `φ` has a representative `φ' ∈ [0, 2π)` giving the exact same `phaseGate`. -/
theorem exists_phaseGate_Ico (n : ℕ) (φ : ℝ) :
    ∃ φ' ∈ Set.Ico (0 : ℝ) (2 * Real.pi), phaseGate (n := n) φ' = phaseGate φ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊φ / (2 * Real.pi)⌋
  let φ' : ℝ := φ - (k : ℝ) * (2 * Real.pi)
  refine ⟨φ', ?_, ?_⟩
  · constructor
    · have hk : (k : ℝ) ≤ φ / (2 * Real.pi) := Int.floor_le _
      have hmul : (k : ℝ) * (2 * Real.pi) ≤ φ := (le_div_iff₀ h2pi).mp hk
      linarith
    · have hk : φ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul : φ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hk
      linarith
  · apply Subtype.ext
    simp only [coe_phaseGate]
    congr 1
    have hdiff : Complex.I * (φ' : ℂ) =
        Complex.I * (φ : ℂ) + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [φ']; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Clifford+T circuits, exact implementability, T-count, and $\epsilon$-T-count -/

/-- The single-qubit $T$ gate placed on qubit `q`. -/
noncomputable def placedT {n : ℕ} (q : Fin n) : Gate n := place (wire1 q) Gate.phaseT

theorem placedT_eq_place {n : ℕ} (q : Fin n) :
    placedT q = place (wire1 q) Gate.phaseT := by rfl

theorem placedT_mul_self {n : ℕ} (q : Fin n) : placedT q * placedT q = placedS q := by
  have hTT : Gate.phaseT * Gate.phaseT = phaseS := by
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply, phaseS_apply]
    simp_rw [Gate.phaseT_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    refine (Fintype.sum_equiv eqv1 _ (fun b : Bool ↦
      (if y 0 = b then if b then Complex.exp (Complex.I * (Real.pi / 4)) else 1 else 0) *
      (if b = x 0 then if x 0 then Complex.exp (Complex.I * (Real.pi / 4)) else 1 else 0))
      (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_bool]
    have hsq : Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
        Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) = Complex.I := by
      rw [← Complex.exp_add]
      have harg : Complex.I * ((Real.pi : ℂ) / 4) + Complex.I * ((Real.pi : ℂ) / 4) =
          (Real.pi : ℂ) / 2 * Complex.I := by ring
      rw [harg, Complex.exp_pi_div_two_mul_I]
    cases y 0 <;> cases x 0 <;> simp [hsq]
  rw [placedT, placedS_eq_place, ← map_mul, hTT]

/-- The Clifford+T elementary circuit gate set $\{H, S, \mathrm{CNOT}, T\}$. -/
noncomputable def cliffordTCircuitGateSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, phaseS⟩, ⟨2, Gate.cnot⟩, ⟨1, Gate.phaseT⟩}

theorem mem_cliffordTCircuitGateSet_iff (g : Σ k, Gate k) :
    g ∈ cliffordTCircuitGateSet ↔
      g = ⟨1, Gate.hadamard⟩ ∨ g = ⟨1, phaseS⟩ ∨ g = ⟨2, Gate.cnot⟩ ∨ g = ⟨1, Gate.phaseT⟩ := by
  simp [cliffordTCircuitGateSet]

theorem cliffordCircuitGateSet_subset_cliffordT :
    cliffordCircuitGateSet ⊆ cliffordTCircuitGateSet := by
  intro g hg
  rw [mem_cliffordCircuitGateSet_iff] at hg
  rw [mem_cliffordTCircuitGateSet_iff]
  rcases hg with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- The $n$-qubit Clifford+T group $\langle \mathcal{C}_n, T_{(q)} \rangle \le \mathcal{U}_n$. -/
def cliffordTGroup (n : ℕ) : Subgroup (Gate n) :=
  cliffordGroup n ⊔ Subgroup.closure {U | ∃ q : Fin n, U = placedT q}

theorem cliffordGroup_le_cliffordTGroup (n : ℕ) : cliffordGroup n ≤ cliffordTGroup n :=
  le_sup_left

theorem placedT_mem_cliffordTGroup {n : ℕ} (q : Fin n) : placedT q ∈ cliffordTGroup n :=
  Subgroup.mem_sup_right (Subgroup.subset_closure ⟨q, rfl⟩)

/-- Distinctness of the single-qubit gates `H`, `S`, and `T`. -/
theorem hadamard_ne_phaseT : Gate.hadamard ≠ Gate.phaseT := by
  intro h
  have hent := congrFun₂ (congrArg Subtype.val h) (fun _ ↦ false) (fun _ ↦ true)
  rw [Gate.hadamard_apply, Gate.phaseT_apply] at hent
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, one_mul] at hent
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have hne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  exact hne hent

theorem phaseS_ne_phaseT : phaseS ≠ Gate.phaseT := by
  intro h
  have hent := congrFun₂ (congrArg Subtype.val h) (fun _ ↦ true) (fun _ ↦ true)
  rw [phaseS_apply, Gate.phaseT_apply] at hent
  simp only [↓reduceIte] at hent
  have hre := congrArg Complex.re hent
  rw [Complex.I_re, show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four] at hre
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

/-- T-count of a circuit (`main.tex` L388): the number of $T$-gates in `C`. -/
noncomputable def circuitTCount {n : ℕ} (C : Circuit n) : ℕ := by
  classical
  exact C.countP fun g ↦ decide ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.phaseT⟩)

@[simp] theorem circuitTCount_nil (n : ℕ) : circuitTCount ([] : Circuit n) = 0 := by
  classical
  simp [circuitTCount]

theorem circuitTCount_append {n : ℕ} (C₁ C₂ : Circuit n) :
    circuitTCount (C₁ ++ C₂) = circuitTCount C₁ + circuitTCount C₂ := by
  classical
  simp [circuitTCount, List.countP_append]

theorem circuitTCount_eq_zero_of_isOver_clifford {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordCircuitGateSet C) : circuitTCount C = 0 := by
  classical
  rw [circuitTCount, List.countP_eq_zero]
  intro g hg
  have hmem := hC g hg
  rw [mem_cliffordCircuitGateSet_iff] at hmem
  simp only [decide_eq_true_eq]
  intro heq
  rcases hmem with h1 | h2 | h3
  · rw [h1] at heq
    have hgt : Gate.hadamard = Gate.phaseT := by
      have := (Sigma.mk.inj_iff.mp heq).2
      exact eq_of_heq this
    exact hadamard_ne_phaseT hgt
  · rw [h2] at heq
    have hgt : phaseS = Gate.phaseT := by
      have := (Sigma.mk.inj_iff.mp heq).2
      exact eq_of_heq this
    exact phaseS_ne_phaseT hgt
  · rw [h3] at heq
    have h12 : (2 : ℕ) = 1 := (Sigma.mk.inj_iff.mp heq).1
    omega

/-- A unitary $U \in \mathcal{U}_n$ is **exactly implementable** ($U \in \mathcal{J}_n$,
`main.tex` L369) if there exists a Clifford+T circuit implementing $U$ up to a global phase. -/
def IsExactlyImplementable {n : ℕ} (U : Gate n) : Prop :=
  ∃ (φ : ℝ) (C : Circuit n),
    Circuit.IsOver cliffordTCircuitGateSet C ∧ U = phaseGate φ * Circuit.matrix C

theorem isExactlyImplementable_iff {n : ℕ} {U : Gate n} :
    IsExactlyImplementable U ↔
      ∃ (φ : ℝ) (C : Circuit n),
        Circuit.IsOver cliffordTCircuitGateSet C ∧ U = phaseGate φ * Circuit.matrix C := by
  rfl

/-- The **T-count** $\mathcal{T}(U)$ of an exactly implementable unitary $U \in \mathcal{J}_n$
(`main.tex` L392): minimum number of $T$-gates in a Clifford+T circuit implementing $U$ up to
global phase. -/
noncomputable def tCount {n : ℕ} (U : Gate n) : ℕ :=
  sInf {m : ℕ | ∃ (φ : ℝ) (C : Circuit n),
    Circuit.IsOver cliffordTCircuitGateSet C ∧ circuitTCount C = m ∧
      U = phaseGate φ * Circuit.matrix C}

theorem tCount_le_of_circuit {n : ℕ} {U : Gate n} {φ : ℝ} {C : Circuit n}
    (hOver : Circuit.IsOver cliffordTCircuitGateSet C) (hEq : U = phaseGate φ * Circuit.matrix C) :
    tCount U ≤ circuitTCount C :=
  Nat.sInf_le ⟨φ, C, hOver, rfl, hEq⟩

theorem exists_circuit_tCount {n : ℕ} {U : Gate n} (hU : IsExactlyImplementable U) :
    ∃ (φ : ℝ) (C : Circuit n),
      Circuit.IsOver cliffordTCircuitGateSet C ∧ circuitTCount C = tCount U ∧
        U = phaseGate φ * Circuit.matrix C := by
  obtain ⟨φ, C, hOver, hEq⟩ := hU
  have hne : {m : ℕ | ∃ (φ' : ℝ) (C' : Circuit n),
      Circuit.IsOver cliffordTCircuitGateSet C' ∧ circuitTCount C' = m ∧
        U = phaseGate φ' * Circuit.matrix C'}.Nonempty :=
    ⟨circuitTCount C, φ, C, hOver, rfl, hEq⟩
  exact Nat.sInf_mem hne

theorem isExactlyImplementable_phase_mul {n : ℕ} (φ : ℝ) {U : Gate n}
    (hU : IsExactlyImplementable U) : IsExactlyImplementable (phaseGate φ * U) := by
  obtain ⟨ψ, C, hOver, hEq⟩ := hU
  exact ⟨φ + ψ, C, hOver, by rw [hEq, ← mul_assoc, ← phaseGate_add]⟩

theorem tCount_phase_mul {n : ℕ} (φ : ℝ) (U : Gate n) :
    tCount (phaseGate φ * U) = tCount U := by
  rw [tCount, tCount]
  congr 1
  ext m
  constructor
  · rintro ⟨ψ, C, hOver, hcnt, hEq⟩
    refine ⟨ψ - φ, C, hOver, hcnt, ?_⟩
    have hinv : phaseGate (n := n) (-φ) * phaseGate φ = 1 := by
      rw [← phaseGate_add, neg_add_cancel, phaseGate_zero]
    calc U = (phaseGate (-φ) * phaseGate φ) * U := by rw [hinv, one_mul]
      _ = phaseGate (-φ) * (phaseGate φ * U) := by rw [mul_assoc]
      _ = phaseGate (-φ) * (phaseGate ψ * Circuit.matrix C) := by rw [hEq]
      _ = (phaseGate (-φ) * phaseGate ψ) * Circuit.matrix C := by rw [mul_assoc]
      _ = phaseGate (ψ - φ) * Circuit.matrix C := by rw [← phaseGate_add, neg_add_eq_sub]
  · rintro ⟨ψ, C, hOver, hcnt, hEq⟩
    exact ⟨φ + ψ, C, hOver, hcnt, by rw [hEq, ← mul_assoc, ← phaseGate_add]⟩

theorem isExactlyImplementable_of_mem_cliffordGroup {n : ℕ} {C : Gate n}
    (hC : C ∈ cliffordGroup n) : IsExactlyImplementable C := by
  obtain ⟨circ, hOver, hMat⟩ := exists_circuit_of_mem_cliffordGroup hC
  exact ⟨0, circ, fun g hg ↦ cliffordCircuitGateSet_subset_cliffordT (hOver g hg), by
    rw [phaseGate_zero, one_mul, hMat]⟩

theorem tCount_eq_zero_of_mem_cliffordGroup {n : ℕ} {C : Gate n}
    (hC : C ∈ cliffordGroup n) : tCount C = 0 := by
  obtain ⟨circ, hOver, hMat⟩ := exists_circuit_of_mem_cliffordGroup hC
  have hle : tCount C ≤ circuitTCount circ :=
    tCount_le_of_circuit (fun g hg ↦ cliffordCircuitGateSet_subset_cliffordT (hOver g hg))
      (by rw [phaseGate_zero, one_mul, hMat])
  rw [circuitTCount_eq_zero_of_isOver_clifford hOver] at hle
  omega

/-- A unitary $W \in \mathcal{U}_n$ is **$\epsilon$-approximately implementable** (`main.tex` L369)
if there exists $U \in \mathcal{J}_n$ with $d(U, W) \le \epsilon$. -/
def IsEpsApproxImplementable {n : ℕ} (ε : ℝ) (W : Gate n) : Prop :=
  ∃ U : Gate n, IsExactlyImplementable U ∧ globalPhaseDist U W ≤ ε

/-- The **$\epsilon$-T-count** $\mathcal{T}^\epsilon(W)$ (`main.tex` L408): minimum T-count among
all $U \in \mathcal{J}_n$ satisfying $d(U, W) \le \epsilon$. -/
noncomputable def epsTCount {n : ℕ} (ε : ℝ) (W : Gate n) : ℕ :=
  sInf {m : ℕ | ∃ U : Gate n, IsExactlyImplementable U ∧ globalPhaseDist U W ≤ ε ∧ tCount U = m}

theorem epsTCount_spec {n : ℕ} {ε : ℝ} {W : Gate n} (hW : IsEpsApproxImplementable ε W) :
    ∃ U : Gate n, IsExactlyImplementable U ∧ globalPhaseDist U W ≤ ε ∧
      tCount U = epsTCount ε W ∧
      ∀ U' : Gate n, IsExactlyImplementable U' → globalPhaseDist U' W ≤ ε →
        epsTCount ε W ≤ tCount U' := by
  obtain ⟨U₀, hU₀, hd₀⟩ := hW
  have hne : {m : ℕ | ∃ U : Gate n, IsExactlyImplementable U ∧ globalPhaseDist U W ≤ ε ∧
      tCount U = m}.Nonempty := ⟨tCount U₀, U₀, hU₀, hd₀, rfl⟩
  obtain ⟨U, hU, hd, ht⟩ := Nat.sInf_mem hne
  exact ⟨U, hU, hd, ht, fun U' hU' hd' ↦ Nat.sInf_le ⟨U', hU', hd', rfl⟩⟩

/-- Specialization at $\epsilon = 0$ (`main.tex` L411): for every $U \in \mathcal{J}_n$,
$\mathcal{T}^0(U) = \mathcal{T}(U)$. -/
theorem epsTCount_zero_eq_tCount {n : ℕ} {U : Gate n} (hU : IsExactlyImplementable U) :
    epsTCount 0 U = tCount U := by
  have hW : IsEpsApproxImplementable 0 U := ⟨U, hU, by simp⟩
  obtain ⟨U₀, hU₀, hd₀, ht₀, hmin⟩ := epsTCount_spec hW
  have hle : epsTCount 0 U ≤ tCount U := hmin U hU (by simp)
  have hd0 : globalPhaseDist U₀ U = 0 := le_antisymm hd₀ (globalPhaseDist_nonneg _ _)
  obtain ⟨φ, hφ⟩ := (globalPhaseDist_eq_zero_iff U₀ U).mp hd0
  have hEq : U₀ = phaseGate φ * U := Subtype.ext (by simp [hφ])
  have hge : tCount U ≤ epsTCount 0 U := by
    rw [← ht₀, hEq, tCount_phase_mul]
  omega

/-! ### Pauli rotations $R(P)$ and Theorem 2.1 -/

/-- The eighth root of unity $e^{i\pi/4}$. -/
noncomputable def tPhase : ℂ := Complex.exp (Complex.I * (Real.pi / 4))

theorem tPhase_eq : tPhase = Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) := by rfl

theorem tPhase_mul_star : tPhase * star tPhase = 1 := by
  rw [tPhase, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h0 : Complex.I * ((Real.pi : ℂ) / 4) +
      (starRingEnd ℂ) (Complex.I * ((Real.pi : ℂ) / 4)) = 0 := by
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
  rw [h0, Complex.exp_zero]

theorem tPhase_sq : tPhase * tPhase = Complex.I := by
  rw [tPhase, ← Complex.exp_add]
  have harg : Complex.I * ((Real.pi : ℂ) / 4) + Complex.I * ((Real.pi : ℂ) / 4) =
      (Real.pi : ℂ) / 2 * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

/-- Matrix of the Pauli rotation $R(P) = \frac{1 + e^{i\pi/4}}{2}\mathbb{I} +
\frac{1 - e^{i\pi/4}}{2} P$ (`main.tex` L400). -/
noncomputable def pauliRotMat {n : ℕ} (P : PauliLabel n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((1 + tPhase) / 2) • (1 : Matrix _ _ ℂ) + ((1 - tPhase) / 2) • pauliMat P

theorem pauliRotMat_mem_unitaryGroup {n : ℕ} (P : PauliLabel n) :
    pauliRotMat P ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp only [pauliRotMat, star_eq_conjTranspose, conjTranspose_add, conjTranspose_smul,
    conjTranspose_one, conjTranspose_pauliMat]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, pauliMat_mul_self,
    smul_smul]
  have hstar_add : star ((1 + tPhase) / 2) = (1 + star tPhase) / 2 := by simp
  have hstar_sub : star ((1 - tPhase) / 2) = (1 - star tPhase) / 2 := by simp
  rw [hstar_add, hstar_sub]
  ext y x
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  linear_combination (1 / 2 : ℂ) * (if y = x then (1 : ℂ) else 0) * tPhase_mul_star -
    (1 / 2 : ℂ) * pauliMat P y x * tPhase_mul_star

/-- The T-count-1 unitary $R(P) = \frac{1 + e^{i\pi/4}}{2}\mathbb{I} +
\frac{1 - e^{i\pi/4}}{2} P \in \mathcal{U}_n$ (`main.tex` Theorem 2.1, L400). -/
noncomputable def pauliRot {n : ℕ} (P : PauliLabel n) : Gate n :=
  ⟨pauliRotMat P, pauliRotMat_mem_unitaryGroup P⟩

theorem coe_pauliRot {n : ℕ} (P : PauliLabel n) :
    (pauliRot P).val =
      ((1 + Complex.exp (Complex.I * (Real.pi / 4))) / 2) • (1 : Matrix _ _ ℂ) +
      ((1 - Complex.exp (Complex.I * (Real.pi / 4))) / 2) • pauliMat P := by rfl

theorem pauliRot_singleZ {n : ℕ} (q : Fin n) : pauliRot (singleZ q) = placedT q := by
  apply Subtype.ext; ext y x
  rw [coe_pauliRot, placedT, place_apply, Gate.phaseT_apply, ← place_pauliZ_eq_pauliMat]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [place_apply, Gate.pauliZ_apply]
  have hiff : ((∀ j : Fin n, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j) ∧
      (y ∘ wire1 q) 0 = (x ∘ wire1 q) 0) ↔ y = x := by
    constructor
    · rintro ⟨hoff, h0⟩
      funext j
      by_cases hj : j = q
      · subst hj; simpa using h0
      · exact hoff j (fun ⟨_, hi⟩ ↦ hj (by simpa using hi.symm))
    · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
  by_cases h : y = x
  · subst h
    simp only [↓reduceIte, mul_one, Function.comp_apply, wire1_apply]
    cases y q <;> simp <;> ring
  · simp only [h, ↓reduceIte, mul_zero, zero_add]
    by_cases h1 : ∀ j : Fin n, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j
    · by_cases h2 : (y ∘ wire1 q) 0 = (x ∘ wire1 q) 0
      · exact (h (hiff.mp ⟨h1, h2⟩)).elim
      · simp only [h2, ↓reduceIte, ite_self, mul_zero]
    · simp only [h1, ↓reduceIte, mul_zero]

theorem pauliRot_injective {n : ℕ} : Function.Injective (pauliRot (n := n)) := by
  intro P Q h
  have hcoe := congrArg Subtype.val h
  simp only [coe_pauliRot] at hcoe
  have hsub : ((1 - Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) / 2) • pauliMat P =
      ((1 - Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) / 2) • pauliMat Q :=
    add_left_cancel hcoe
  have hne : (1 - Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) / 2 ≠ 0 := by
    intro h0
    have hexp : Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) = 1 := by
      have h1 : 1 - Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) = 0 := by
        linear_combination 2 * h0
      exact (sub_eq_zero.mp h1).symm
    have him := congrArg Complex.im hexp
    rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four, Complex.one_im] at him
    have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    linarith
  have hmat : pauliMat P = pauliMat Q := by
    have := congrArg (fun M ↦ ((1 - Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) / 2)⁻¹ • M) hsub
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    exact this
  exact pauliMat_injective hmat

/-- Conjugating $R(P)$ by a unitary sending $P \mapsto +P'$ yields $R(P')$. -/
theorem conj_pauliRot_pos {n : ℕ} {C : Gate n} {P P' : PauliLabel n}
    (hconj : C.val * pauliMat P * C.valᴴ = pauliMat P') :
    C * pauliRot P * C⁻¹ = pauliRot P' := by
  apply Subtype.ext
  have hCC : C.val * C.valᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp C.2
  have hinv : (C⁻¹).val = C.valᴴ := by simp [star_eq_conjTranspose]
  simp only [Submonoid.coe_mul, hinv, coe_pauliRot]
  rw [Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hCC, hconj]

/-- Conjugating $T_{(q)}$ by a unitary sending $Z_{(q)} \mapsto -P$ yields
$e^{-i\pi/4} R(P) (C S_{(q)} C^{-1})$. -/
theorem conj_placedT_neg {n : ℕ} {C : Gate n} {q : Fin n} {P : PauliLabel n}
    (hconj : C.val * pauliMat (singleZ q) * C.valᴴ = (-1 : ℂ) • pauliMat P) :
    C * placedT q * C⁻¹ =
      phaseGate (-(Real.pi / 4)) * pauliRot P * (C * placedS q * C⁻¹) := by
  have hSmat : (placedS q).val =
      ((1 + Complex.I) / 2) • (1 : Matrix _ _ ℂ) +
      ((1 - Complex.I) / 2) • pauliMat (singleZ q) := by
    ext y x
    rw [placedS_eq_place, place_apply, phaseS_apply, ← place_pauliZ_eq_pauliMat]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [place_apply, Gate.pauliZ_apply]
    have hiff : ((∀ j : Fin n, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j) ∧
        (y ∘ wire1 q) 0 = (x ∘ wire1 q) 0) ↔ y = x := by
      constructor
      · rintro ⟨hoff, h0⟩
        funext j
        by_cases hj : j = q
        · subst hj; simpa using h0
        · exact hoff j (fun ⟨_, hi⟩ ↦ hj (by simpa using hi.symm))
      · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
    by_cases h : y = x
    · subst h
      simp only [↓reduceIte, mul_one, Function.comp_apply, wire1_apply]
      cases y q <;> simp <;> ring
    · simp only [h, ↓reduceIte, mul_zero, zero_add]
      by_cases h1 : ∀ j : Fin n, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j
      · by_cases h2 : (y ∘ wire1 q) 0 = (x ∘ wire1 q) 0
        · exact (h (hiff.mp ⟨h1, h2⟩)).elim
        · simp only [h2, ↓reduceIte, ite_self, mul_zero]
      · simp only [h1, ↓reduceIte, mul_zero]
  apply Subtype.ext
  have hCC : C.val * C.valᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp C.2
  have hinv : (C⁻¹).val = C.valᴴ := by simp [star_eq_conjTranspose]
  have hL : (C * placedT q * C⁻¹).val =
      ((1 + tPhase) / 2) • (1 : Matrix _ _ ℂ) + (-(1 - tPhase) / 2) • pauliMat P := by
    rw [← pauliRot_singleZ q]
    simp only [Submonoid.coe_mul, hinv, coe_pauliRot]
    rw [Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hCC, hconj, smul_smul]
    congr 2; dsimp only [tPhase]; ring
  have hCS : (C * placedS q * C⁻¹).val =
      ((1 + Complex.I) / 2) • (1 : Matrix _ _ ℂ) + (-(1 - Complex.I) / 2) • pauliMat P := by
    simp only [Submonoid.coe_mul, hinv, hSmat]
    rw [Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hCC, hconj, smul_smul]
    congr 2; ring
  have hph : Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) = star tPhase := by
    rw [tPhase, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [hL]
  simp only [Submonoid.coe_mul, coe_phaseGate, hph, Matrix.smul_mul, Matrix.one_mul, hCS]
  rw [show (pauliRot P).val = ((1 + tPhase) / 2) • (1 : Matrix _ _ ℂ) +
      ((1 - tPhase) / 2) • pauliMat P from rfl]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, pauliMat_mul_self,
    smul_smul, smul_add]
  have hstI : star tPhase * Complex.I = tPhase := by
    calc star tPhase * Complex.I = star tPhase * (tPhase * tPhase) := by rw [tPhase_sq]
      _ = (tPhase * star tPhase) * tPhase := by ring
      _ = tPhase := by rw [tPhase_mul_star, one_mul]
  ext y x
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  linear_combination -(1 / 2 : ℂ) * (if y = x then (1 : ℂ) else 0) * hstI -
    (1 / 2 : ℂ) * (if y = x then (1 : ℂ) else 0) * tPhase_mul_star -
    (1 / 2 : ℂ) * pauliMat P y x * hstI +
    (1 / 2 : ℂ) * pauliMat P y x * tPhase_mul_star

/-- For any $P \neq \mathbb{I}$, there exist $q \in \mathrm{Fin}\, n$ and $C \in \mathcal{C}_n$
such that $C Z_{(q)} C^\dagger = P$ and $R(P) = C T_{(q)} C^\dagger$. -/
theorem exists_clifford_conj_pauliRot {n : ℕ} {P : PauliLabel n} (hP : P ≠ pauliId n) :
    ∃ (q : Fin n) (C : Gate n), C ∈ cliffordGroup n ∧
      C.val * pauliMat (singleZ q) * C.valᴴ = pauliMat P ∧
      pauliRot P = C * placedT q * C⁻¹ := by
  have hex : ∃ q : Fin n, P q ≠ SinglePauli.I := by
    by_contra hall; push Not at hall
    exact hP (funext fun k ↦ by rw [pauliId_apply]; exact hall k)
  obtain ⟨q, _⟩ := hex
  obtain ⟨C, hCmem, hCconj⟩ := fact_cliffConj (singleZ_ne_pauliId q) hP
  refine ⟨q, C, hCmem, hCconj, ?_⟩
  rw [← pauliRot_singleZ q, conj_pauliRot_pos hCconj]

/-- Every $R(P)$ ($P \neq \mathbb{I}$) is realized by an explicit Clifford+T circuit of T-count 1.
-/
theorem exists_circuit_pauliRot {n : ℕ} {P : PauliLabel n} (hP : P ≠ pauliId n) :
    ∃ C : Circuit n, Circuit.IsOver cliffordTCircuitGateSet C ∧ circuitTCount C = 1 ∧
      Circuit.matrix C = pauliRot P := by
  obtain ⟨q, C₀, hC₀mem, _, hrot⟩ := exists_clifford_conj_pauliRot hP
  obtain ⟨cC, hcCo, hcCm⟩ := exists_circuit_of_mem_cliffordGroup hC₀mem
  obtain ⟨cCinv, hcCinvo, hcCinvm⟩ :=
    exists_circuit_of_mem_cliffordGroup ((cliffordGroup n).inv_mem hC₀mem)
  let gT : PlacedGate n := ⟨1, Gate.phaseT, wire1 q⟩
  refine ⟨cCinv ++ [gT] ++ cC, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact cliffordCircuitGateSet_subset_cliffordT (hcCinvo g h1a)
      · simp only [List.mem_singleton] at h1b; subst h1b
        simp [cliffordTCircuitGateSet, gT]
    · exact cliffordCircuitGateSet_subset_cliffordT (hcCo g h2)
  · rw [circuitTCount_append, circuitTCount_append,
      circuitTCount_eq_zero_of_isOver_clifford hcCinvo,
      circuitTCount_eq_zero_of_isOver_clifford hcCo]
    classical
    simp [circuitTCount, gT]
  · simp only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      PlacedGate.matrix, gT, hcCm, hcCinvm]
    rw [← placedT_eq_place, hrot, mul_assoc]

/-- The square of any $R(P)$ ($P \neq \mathbb{I}$) is a Clifford operator. -/
theorem pauliRot_mul_self_mem_cliffordGroup {n : ℕ} {P : PauliLabel n} (hP : P ≠ pauliId n) :
    pauliRot P * pauliRot P ∈ cliffordGroup n := by
  obtain ⟨q, C, hCmem, _, hrot⟩ := exists_clifford_conj_pauliRot hP
  have hsq : pauliRot P * pauliRot P = C * placedS q * C⁻¹ := by
    rw [hrot, ← placedT_mul_self q]
    simp [mul_assoc]
  rw [hsq]
  exact (cliffordGroup n).mul_mem
    ((cliffordGroup n).mul_mem hCmem (placedS_mem_cliffordGroup q))
    ((cliffordGroup n).inv_mem hCmem)

/-- Conjugation of $R(P)$ by a Clifford $C \in \mathcal{C}_n$ yields $e^{i\phi} R(P') D$ for
some $P' \neq \mathbb{I}$ and $D \in \mathcal{C}_n$. -/
private lemma clifford_mul_pauliRot {n : ℕ} {C : Gate n} (hC : C ∈ cliffordGroup n)
    {P : PauliLabel n} (hP : P ≠ pauliId n) :
    ∃ (φ : ℝ) (P' : PauliLabel n) (D : Gate n),
      P' ≠ pauliId n ∧ D ∈ cliffordGroup n ∧
        C * pauliRot P = phaseGate φ * pauliRot P' * D := by
  obtain ⟨q, K, hKmem, _, hrot⟩ := exists_clifford_conj_pauliRot hP
  let M : Gate n := C * K
  have hMmem : M ∈ cliffordGroup n := (cliffordGroup n).mul_mem hC hKmem
  obtain ⟨b, P', hP'⟩ := clifford_conj_pauli hMmem (singleZ q)
  have hP'ne : P' ≠ pauliId n := by
    intro h
    rw [h, pauliMat_id] at hP'
    have htr := congrArg Matrix.trace hP'
    have hM1 : M.valᴴ * M.val = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp M.2
    have htrL : (M.val * pauliMat (singleZ q) * M.valᴴ).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hM1, Matrix.one_mul, trace_pauliMat]
      simp [singleZ_ne_pauliId q]
    rw [htrL, trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at htr
    have hnz : (if b then (-1 : ℂ) else 1) * ((2 ^ n : ℕ) : ℂ) ≠ 0 :=
      mul_ne_zero (by cases b <;> norm_num) (Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num)))
    exact hnz htr.symm
  have hconj_eq : C * pauliRot P = (M * placedT q * M⁻¹) * C := by
    rw [hrot]; simp [M, mul_assoc]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul] at hP'
    refine ⟨0, P', C, hP'ne, hC, ?_⟩
    rw [hconj_eq, ← pauliRot_singleZ q, conj_pauliRot_pos hP', phaseGate_zero, one_mul]
  · simp only [↓reduceIte] at hP'
    refine ⟨-(Real.pi / 4), P', (M * placedS q * M⁻¹) * C, hP'ne,
      (cliffordGroup n).mul_mem
        ((cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem hMmem (placedS_mem_cliffordGroup q))
          ((cliffordGroup n).inv_mem hMmem)) hC, ?_⟩
    rw [hconj_eq, conj_placedT_neg hP', mul_assoc]

/-- Pushing a Clifford $C$ rightward across a product of Pauli rotations preserves the length. -/
private lemma clifford_mul_pauliRot_list {n : ℕ} (Ps : List (PauliLabel n))
    (hPs : ∀ P ∈ Ps, P ≠ pauliId n) {C : Gate n} (hC : C ∈ cliffordGroup n) :
    ∃ (φ : ℝ) (Ps' : List (PauliLabel n)) (D : Gate n),
      Ps'.length = Ps.length ∧ (∀ P ∈ Ps', P ≠ pauliId n) ∧ D ∈ cliffordGroup n ∧
        C * (Ps.map pauliRot).prod = phaseGate φ * (Ps'.map pauliRot).prod * D := by
  induction Ps generalizing C with
  | nil =>
    exact ⟨0, [], C, rfl, (fun _ h ↦ nomatch h), hC, by simp [phaseGate_zero]⟩
  | cons P rest ih =>
    have hP : P ≠ pauliId n := hPs P (List.mem_cons_self ..)
    have hrest : ∀ Q ∈ rest, Q ≠ pauliId n := fun Q hQ ↦ hPs Q (List.mem_cons_of_mem P hQ)
    obtain ⟨φ₁, P', D₁, hP'ne, hD₁mem, hstep⟩ := clifford_mul_pauliRot hC hP
    obtain ⟨φ₂, rest', D₂, hlen, hrest', hD₂mem, hih⟩ := ih hrest hD₁mem
    refine ⟨φ₁ + φ₂, P' :: rest', D₂, by simp [hlen], ?_, hD₂mem, ?_⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact hP'ne
      · exact hrest' Q hQ'
    · rw [List.map_cons, List.prod_cons, ← mul_assoc, hstep, mul_assoc, hih]
      calc phaseGate φ₁ * pauliRot P' * (phaseGate φ₂ * (rest'.map pauliRot).prod * D₂)
          = phaseGate φ₁ * (pauliRot P' * phaseGate φ₂) * (rest'.map pauliRot).prod * D₂ := by
              simp only [mul_assoc]
        _ = phaseGate φ₁ * (phaseGate φ₂ * pauliRot P') * (rest'.map pauliRot).prod * D₂ := by
              rw [← phaseGate_mul_comm]
        _ = phaseGate (φ₁ + φ₂) * (pauliRot P' * (rest'.map pauliRot).prod) * D₂ := by
              rw [phaseGate_add]; simp only [mul_assoc]
        _ = phaseGate (φ₁ + φ₂) * ((P' :: rest').map pauliRot).prod * D₂ := by
              rw [List.map_cons, List.prod_cons]

/-- Eliminating adjacent duplicates $R(P) R(P) \in \mathcal{C}_n$ in a Pauli rotation list. -/
private lemma reduce_pauliRot_list {n : ℕ} : ∀ (k : ℕ) (Ps : List (PauliLabel n)),
    Ps.length ≤ k → (∀ P ∈ Ps, P ≠ pauliId n) →
    ∃ (φ : ℝ) (Ps' : List (PauliLabel n)) (C₀ : Gate n),
      Ps'.length ≤ Ps.length ∧ (∀ P ∈ Ps', P ≠ pauliId n) ∧ Ps'.IsChain (· ≠ ·) ∧
        C₀ ∈ cliffordGroup n ∧
        (Ps.map pauliRot).prod = phaseGate φ * (Ps'.map pauliRot).prod * C₀ := by
  intro k
  induction k with
  | zero =>
    intro Ps hlen _
    have hnil : Ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨0, [], 1, le_rfl, (fun _ h ↦ nomatch h), List.IsChain.nil, (cliffordGroup n).one_mem,
      by simp [phaseGate_zero]⟩
  | succ k ih =>
    intro Ps hlen hPs
    match Ps with
    | [] =>
      exact ⟨0, [], 1, le_rfl, (fun _ h ↦ nomatch h), List.IsChain.nil, (cliffordGroup n).one_mem,
        by simp [phaseGate_zero]⟩
    | [P] =>
      exact ⟨0, [P], 1, le_rfl, hPs, List.IsChain.singleton P, (cliffordGroup n).one_mem,
        by simp [phaseGate_zero]⟩
    | P :: Q :: rest =>
      have hP : P ≠ pauliId n := hPs P (List.mem_cons_self ..)
      have hQr : ∀ R ∈ Q :: rest, R ≠ pauliId n := fun R hR ↦ hPs R (List.mem_cons_of_mem P hR)
      obtain ⟨φ₁, tail', C₁, htail_len, htail_ne, htail_ch, hC₁mem, htail_eq⟩ :=
        ih (Q :: rest) (by simp only [List.length_cons] at hlen ⊢; omega) hQr
      match tail' with
      | [] =>
        refine ⟨φ₁, [P], C₁, by simp, ?_, List.IsChain.singleton P, hC₁mem, ?_⟩
        · intro R hR; simp only [List.mem_singleton] at hR; subst hR; exact hP
        · rw [List.map_cons, List.prod_cons, htail_eq]
          simp only [List.map_nil, List.prod_nil, List.map_singleton, List.prod_singleton, mul_one]
          rw [← mul_assoc, ← phaseGate_mul_comm φ₁ (pauliRot P), mul_assoc]
      | R :: rs =>
        by_cases hPR : P = R
        · subst hPR
          have hsq_mem : pauliRot P * pauliRot P ∈ cliffordGroup n :=
            pauliRot_mul_self_mem_cliffordGroup hP
          have hrs_ne : ∀ S ∈ rs, S ≠ pauliId n := fun S hS ↦
            htail_ne S (List.mem_cons_of_mem P hS)
          obtain ⟨φ₂, rs', D, hrs'_len, hrs'_ne, hDmem, hpush⟩ :=
            clifford_mul_pauliRot_list rs hrs_ne hsq_mem
          have hlen_rs' : rs'.length ≤ k := by
            simp only [List.length_cons] at hlen htail_len; omega
          obtain ⟨φ₃, final, C₃, hfin_len, hfin_ne, hfin_ch, hC₃mem, hfin_eq⟩ :=
            ih rs' hlen_rs' hrs'_ne
          refine ⟨φ₁ + φ₂ + φ₃, final, C₃ * (D * C₁), ?_, hfin_ne, hfin_ch,
            (cliffordGroup n).mul_mem hC₃mem ((cliffordGroup n).mul_mem hDmem hC₁mem), ?_⟩
          · simp only [List.length_cons] at htail_len ⊢; omega
          · rw [List.map_cons, List.prod_cons, htail_eq, List.map_cons, List.prod_cons]
            calc pauliRot P * (phaseGate φ₁ * (pauliRot P * (rs.map pauliRot).prod) * C₁)
                = (pauliRot P * phaseGate φ₁) * (pauliRot P * (rs.map pauliRot).prod) * C₁ := by
                    simp only [mul_assoc]
              _ = phaseGate φ₁ * ((pauliRot P * pauliRot P) * (rs.map pauliRot).prod) * C₁ := by
                    rw [← phaseGate_mul_comm]; simp only [mul_assoc]
              _ = phaseGate φ₁ * (phaseGate φ₂ * (rs'.map pauliRot).prod * D) * C₁ := by
                    rw [hpush]
              _ = phaseGate (φ₁ + φ₂) * (rs'.map pauliRot).prod * (D * C₁) := by
                    rw [phaseGate_add]; simp only [mul_assoc]
              _ = phaseGate (φ₁ + φ₂) * (phaseGate φ₃ * (final.map pauliRot).prod * C₃) *
                    (D * C₁) := by rw [hfin_eq]
              _ = phaseGate (φ₁ + φ₂ + φ₃) * (final.map pauliRot).prod * (C₃ * (D * C₁)) := by
                    rw [phaseGate_add (φ₁ + φ₂) φ₃]; simp only [mul_assoc]
        · refine ⟨φ₁, P :: R :: rs, C₁, ?_, ?_, List.IsChain.cons_cons hPR htail_ch, hC₁mem, ?_⟩
          · simp only [List.length_cons] at htail_len ⊢; omega
          · intro S hS
            rcases List.mem_cons.mp hS with rfl | hS'
            · exact hP
            · exact htail_ne S hS'
          · rw [List.map_cons, List.prod_cons, htail_eq, List.map_cons, List.prod_cons]
            calc pauliRot P * (phaseGate φ₁ * (pauliRot R * (rs.map pauliRot).prod) * C₁)
                = (pauliRot P * phaseGate φ₁) * (pauliRot R * (rs.map pauliRot).prod) * C₁ := by
                    simp only [mul_assoc]
              _ = phaseGate φ₁ * ((P :: R :: rs).map pauliRot).prod * C₁ := by
                    rw [← phaseGate_mul_comm, List.map_cons, List.prod_cons, List.map_cons,
                      List.prod_cons]
                    simp only [mul_assoc]

/-- Converting any Clifford+T circuit into $e^{i\phi} (\prod R(P_i)) C_0$ with at most
`circuitTCount C` factors. -/
private lemma circuit_decompose_pauliRot {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordTCircuitGateSet C) :
    ∃ (φ : ℝ) (Ps : List (PauliLabel n)) (C₀ : Gate n),
      Ps.length ≤ circuitTCount C ∧ (∀ P ∈ Ps, P ≠ pauliId n) ∧ C₀ ∈ cliffordGroup n ∧
        Circuit.matrix C = phaseGate φ * (Ps.map pauliRot).prod * C₀ := by
  induction C with
  | nil =>
    exact ⟨0, [], 1, by simp, (fun _ h ↦ nomatch h), (cliffordGroup n).one_mem,
      by simp [phaseGate_zero]⟩
  | cons g rest ih =>
    have hrest : Circuit.IsOver cliffordTCircuitGateSet rest :=
      fun g' hg' ↦ hC g' (List.mem_cons_of_mem g hg')
    obtain ⟨φ, Ps, C₀, hlen, hPs, hC₀mem, hmat⟩ := ih hrest
    have hg := hC g (List.mem_cons_self ..)
    rw [mem_cliffordTCircuitGateSet_iff] at hg
    rcases g with ⟨arity, gate, wires⟩
    rcases hg with h1 | h2 | h3 | h4
    · obtain ⟨rfl, rfl⟩ : arity = 1 ∧ HEq gate Gate.hadamard := by simpa using h1
      let q : Fin n := wires 0
      have hw : wires = wire1 q := by ext i; rw [Fin.eq_zero i]; simp [q]
      have hgm : (⟨1, Gate.hadamard, wires⟩ : PlacedGate n).matrix = placedH q := by
        rw [PlacedGate.matrix]; dsimp only; rw [hw, placedH_eq_place]
      have hcnt : circuitTCount (⟨1, Gate.hadamard, wires⟩ :: rest) = circuitTCount rest := by
        classical
        simp only [circuitTCount, List.countP_cons, decide_eq_true_eq]
        have hne : (⟨1, Gate.hadamard⟩ : Σ k, Gate k) ≠ ⟨1, Gate.phaseT⟩ := fun h ↦
          hadamard_ne_phaseT (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        simp [hne]
      refine ⟨φ, Ps, C₀ * placedH q, by omega, hPs,
        (cliffordGroup n).mul_mem hC₀mem (placedH_mem_cliffordGroup _), ?_⟩
      rw [Circuit.matrix_cons, hmat, hgm, mul_assoc]
    · obtain ⟨rfl, rfl⟩ : arity = 1 ∧ HEq gate phaseS := by simpa using h2
      let q : Fin n := wires 0
      have hw : wires = wire1 q := by ext i; rw [Fin.eq_zero i]; simp [q]
      have hgm : (⟨1, phaseS, wires⟩ : PlacedGate n).matrix = placedS q := by
        rw [PlacedGate.matrix]; dsimp only; rw [hw, placedS_eq_place]
      have hcnt : circuitTCount (⟨1, phaseS, wires⟩ :: rest) = circuitTCount rest := by
        classical
        simp only [circuitTCount, List.countP_cons, decide_eq_true_eq]
        have hne : (⟨1, phaseS⟩ : Σ k, Gate k) ≠ ⟨1, Gate.phaseT⟩ := fun h ↦
          phaseS_ne_phaseT (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        simp [hne]
      refine ⟨φ, Ps, C₀ * placedS q, by omega, hPs,
        (cliffordGroup n).mul_mem hC₀mem (placedS_mem_cliffordGroup _), ?_⟩
      rw [Circuit.matrix_cons, hmat, hgm, mul_assoc]
    · obtain ⟨rfl, rfl⟩ : arity = 2 ∧ HEq gate Gate.cnot := by simpa using h3
      let c : Fin n := wires 0
      let t : Fin n := wires 1
      have hne01 : c ≠ t := fun h ↦ by
        have := wires.injective h; exact absurd this (by decide)
      have hw : wires = wire2 c t hne01 := by
        ext i; fin_cases i <;> simp [c, t]
      have hgm : (⟨2, Gate.cnot, wires⟩ : PlacedGate n).matrix = placedCNOT c t hne01 := by
        rw [PlacedGate.matrix]; dsimp only; rw [hw, placedCNOT_eq_place]
      have hcnt : circuitTCount (⟨2, Gate.cnot, wires⟩ :: rest) = circuitTCount rest := by
        classical
        simp only [circuitTCount, List.countP_cons, decide_eq_true_eq]
        have hne : (⟨2, Gate.cnot⟩ : Σ k, Gate k) ≠ ⟨1, Gate.phaseT⟩ := fun h ↦ by
          have := (Sigma.mk.inj_iff.mp h).1; omega
        simp [hne]
      refine ⟨φ, Ps, C₀ * placedCNOT c t hne01, by omega, hPs,
        (cliffordGroup n).mul_mem hC₀mem (placedCNOT_mem_cliffordGroup _ _ _), ?_⟩
      rw [Circuit.matrix_cons, hmat, hgm, mul_assoc]
    · obtain ⟨rfl, rfl⟩ : arity = 1 ∧ HEq gate Gate.phaseT := by simpa using h4
      let q : Fin n := wires 0
      have hw : wires = wire1 q := by ext i; rw [Fin.eq_zero i]; simp [q]
      have hgm : (⟨1, Gate.phaseT, wires⟩ : PlacedGate n).matrix = placedT q := by
        rw [PlacedGate.matrix]; dsimp only; rw [hw, placedT_eq_place]
      have hcnt : circuitTCount (⟨1, Gate.phaseT, wires⟩ :: rest) = circuitTCount rest + 1 := by
        classical
        simp [circuitTCount]
      obtain ⟨φ', P', D, hP'ne, hDmem, hpush⟩ :=
        clifford_mul_pauliRot hC₀mem (singleZ_ne_pauliId q)
      rw [pauliRot_singleZ] at hpush
      refine ⟨φ + φ', Ps ++ [P'], D, by simp [hcnt]; omega, ?_, hDmem, ?_⟩
      · intro Q hQ
        rcases List.mem_append.mp hQ with hQ' | hQ'
        · exact hPs Q hQ'
        · simp only [List.mem_singleton] at hQ'; subst hQ'; exact hP'ne
      · rw [Circuit.matrix_cons, hmat, hgm, mul_assoc, hpush, List.map_append, List.prod_append,
          List.map_singleton, List.prod_singleton]
        calc phaseGate φ * (Ps.map pauliRot).prod * (phaseGate φ' * pauliRot P' * D)
            = phaseGate φ * ((Ps.map pauliRot).prod * phaseGate φ') * pauliRot P' * D := by
                simp only [mul_assoc]
          _ = phaseGate φ * (phaseGate φ' * (Ps.map pauliRot).prod) * pauliRot P' * D := by
                rw [← phaseGate_mul_comm]
          _ = phaseGate (φ + φ') * ((Ps.map pauliRot).prod * pauliRot P') * D := by
                rw [phaseGate_add]; simp only [mul_assoc]

/-- Converse to Theorem 2.1: any product $e^{i\phi} (\prod_{i=1}^{m} R(P_i)) C_0$ with
$P_i \neq \mathbb{I}$ and $C_0 \in \mathcal{C}_n$ is exactly implementable with T-count $\le m$. -/
theorem isExactlyImplementable_of_pauliRot_prod {n : ℕ} (φ : ℝ)
    (Ps : List (PauliLabel n)) (hPs : ∀ P ∈ Ps, P ≠ pauliId n)
    {C₀ : Gate n} (hC₀ : C₀ ∈ cliffordGroup n) :
    IsExactlyImplementable (phaseGate φ * (Ps.map pauliRot).prod * C₀) ∧
      tCount (phaseGate φ * (Ps.map pauliRot).prod * C₀) ≤ Ps.length := by
  have hprod_circ : ∀ L : List (PauliLabel n), (∀ P ∈ L, P ≠ pauliId n) →
      ∃ C : Circuit n, Circuit.IsOver cliffordTCircuitGateSet C ∧
        circuitTCount C = L.length ∧ Circuit.matrix C = (L.map pauliRot).prod := by
    intro L hL
    induction L with
    | nil => exact ⟨[], (fun _ h ↦ nomatch h), by simp, by simp⟩
    | cons P rest ih =>
      obtain ⟨cP, hcPo, hcPt, hcPm⟩ := exists_circuit_pauliRot (hL P (List.mem_cons_self ..))
      obtain ⟨cR, hcRo, hcRt, hcRm⟩ := ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem P hQ)
      refine ⟨cR ++ cP, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with h | h
        · exact hcRo g h
        · exact hcPo g h
      · rw [circuitTCount_append, hcRt, hcPt, List.length_cons]
      · rw [Circuit.matrix_append, hcPm, hcRm, List.map_cons, List.prod_cons]
  obtain ⟨cP, hcPo, hcPt, hcPm⟩ := hprod_circ Ps hPs
  obtain ⟨cC, hcCo, hcCm⟩ := exists_circuit_of_mem_cliffordGroup hC₀
  let circ : Circuit n := cC ++ cP
  have hOver : Circuit.IsOver cliffordTCircuitGateSet circ := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact cliffordCircuitGateSet_subset_cliffordT (hcCo g h)
    · exact hcPo g h
  have hcnt : circuitTCount circ = Ps.length := by
    rw [circuitTCount_append, circuitTCount_eq_zero_of_isOver_clifford hcCo, zero_add, hcPt]
  have hEq : phaseGate φ * (Ps.map pauliRot).prod * C₀ = phaseGate φ * Circuit.matrix circ := by
    rw [Circuit.matrix_append, hcPm, hcCm, mul_assoc]
  refine ⟨⟨φ, circ, hOver, hEq⟩, ?_⟩
  rw [← hcnt]
  exact tCount_le_of_circuit hOver hEq

/-- **Theorem 2.1** (`\label{thm:decompose}`, Proposition 1 in [GKMR14], `main.tex` L395–402):
every exactly implementable unitary $U \in \mathcal{J}_n$ admits a T-count-optimal decomposition
$U = e^{i\phi} \left(\prod_{i = 1}^{\mathcal{T}(U)} R(P_i)\right) C_0$ with $\phi \in [0, 2\pi)$,
$C_0 \in \mathcal{C}_n$, non-identity $P_i \in \mathcal{P}_n \setminus \{\mathbb{I}\}$, no adjacent
duplicates $P_i \neq P_{i+1}$, and explicit Clifford conjugators $C_i \in \mathcal{C}_n$ with
$P_i = C_i Z_{(q_i)} C_i^\dagger$ and $R(P_i) = C_i T_{(q_i)} C_i^\dagger$. -/
theorem thm_decompose {n : ℕ} {U : Gate n} (hU : IsExactlyImplementable U) :
    ∃ (φ : ℝ) (C₀ : Gate n) (Ps : List (PauliLabel n)),
      φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      C₀ ∈ cliffordGroup n ∧
      Ps.length = tCount U ∧
      (∀ P ∈ Ps, P ≠ pauliId n) ∧
      Ps.IsChain (· ≠ ·) ∧
      (∀ P ∈ Ps, ∃ (q : Fin n) (C : Gate n), C ∈ cliffordGroup n ∧
        C.val * pauliMat (singleZ q) * C.valᴴ = pauliMat P ∧
        pauliRot P = C * placedT q * C⁻¹) ∧
      U = phaseGate φ * (Ps.map pauliRot).prod * C₀ := by
  obtain ⟨φ₁, circ, hOver, hcnt, hEq⟩ := exists_circuit_tCount hU
  obtain ⟨φ₂, Ps₁, C₁, hlen₁, hPs₁, hC₁mem, hdec₁⟩ := circuit_decompose_pauliRot hOver
  obtain ⟨φ₃, Ps, C₂, hlen₂, hPs, hch, hC₂mem, hred⟩ :=
    reduce_pauliRot_list Ps₁.length Ps₁ le_rfl hPs₁
  have hU_eq : U = phaseGate (φ₁ + φ₂ + φ₃) * (Ps.map pauliRot).prod * (C₂ * C₁) := by
    rw [hEq, hdec₁, hred]
    calc phaseGate φ₁ * (phaseGate φ₂ * (phaseGate φ₃ * (Ps.map pauliRot).prod * C₂) * C₁)
        = (phaseGate φ₁ * phaseGate φ₂ * phaseGate φ₃) * (Ps.map pauliRot).prod * (C₂ * C₁) := by
            simp only [mul_assoc]
      _ = phaseGate (φ₁ + φ₂ + φ₃) * (Ps.map pauliRot).prod * (C₂ * C₁) := by
            rw [← phaseGate_add, ← phaseGate_add]
  obtain ⟨φ, hφ_Ico, hφ_eq⟩ := exists_phaseGate_Ico n (φ₁ + φ₂ + φ₃)
  have hC₀mem : C₂ * C₁ ∈ cliffordGroup n := (cliffordGroup n).mul_mem hC₂mem hC₁mem
  have hU_eq' : U = phaseGate φ * (Ps.map pauliRot).prod * (C₂ * C₁) := by
    rw [hφ_eq, ← hU_eq]
  have ht_le : tCount U ≤ Ps.length := by
    rw [hU_eq']
    exact (isExactlyImplementable_of_pauliRot_prod φ Ps hPs hC₀mem).2
  have hlen_eq : Ps.length = tCount U := by omega
  refine ⟨φ, C₂ * C₁, Ps, hφ_Ico, hC₀mem, hlen_eq, hPs, hch,
    fun P hP ↦ exists_clifford_conj_pauliRot (hPs P hP), hU_eq'⟩

/-! ### Appendix B: Two-qubit benchmark gates (`eqn:cRz` and `eqn:givens`) -/

/-- Single-qubit $Z$-rotation $R_z(\theta) = \mathrm{diag}(e^{-i\theta/2}, e^{i\theta/2})$. -/
noncomputable def rzGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * (θ / 2)) else Complex.exp (-(Complex.I * (θ / 2)))
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [star_eq_conjTranspose, conjTranspose_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    refine (Fintype.sum_equiv eqv1 _ (fun b : Bool ↦
      (if y 0 = b then
        if b then Complex.exp (Complex.I * (θ / 2)) else Complex.exp (-(Complex.I * (θ / 2)))
      else 0) *
      star (if x 0 = b then
        if b then Complex.exp (Complex.I * (θ / 2)) else Complex.exp (-(Complex.I * (θ / 2)))
      else 0)) (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_bool]
    have hiff : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hiff rfl rfl]
    have hpos : Complex.exp (Complex.I * ((θ : ℂ) / 2)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * ((θ : ℂ) / 2))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * ((θ : ℂ) / 2) +
          (starRingEnd ℂ) (Complex.I * ((θ : ℂ) / 2)) = 0 := by
        simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
      rw [h0, Complex.exp_zero]
    have hneg : Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) *
        (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : -(Complex.I * ((θ : ℂ) / 2)) +
          (starRingEnd ℂ) (-(Complex.I * ((θ : ℂ) / 2))) = 0 := by
        simp only [map_neg, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
        ring
      rw [h0, Complex.exp_zero]
    cases y 0 <;> cases x 0 <;> simp [hpos, hneg]⟩

/-- Equation (`\label{eqn:cRz}`, `main.tex` L983–990): the two-qubit controlled $Z$-rotation
$cR_z(\theta) = \mathrm{diag}(1, 1, e^{-i\theta/2}, e^{i\theta/2})$. -/
noncomputable def cRzGate (θ : ℝ) : Gate 2 := Gate.controlled (rzGate θ)

theorem cRzGate_apply (θ : ℝ) (y x : Fin 2 → Bool) :
    (cRzGate θ).val y x =
      if y = x then
        if x 0 then
          if x 1 then Complex.exp (Complex.I * (θ / 2)) else Complex.exp (-(Complex.I * (θ / 2)))
        else 1
      else 0 := by
  rw [cRzGate, Gate.controlled_apply]
  have hrz : ∀ a b : Bool, (rzGate θ).val (fun _ ↦ a) (fun _ ↦ b) =
      if a = b then
        if b then Complex.exp (Complex.I * (θ / 2)) else Complex.exp (-(Complex.I * (θ / 2)))
      else 0 := fun _ _ ↦ rfl
  rw [hrz]
  have hiff : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) :=
    ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ funext fun i ↦ by
      fin_cases i <;> assumption⟩
  rw [if_congr hiff rfl rfl]
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp

/-- Equation (`\label{eqn:givens}`, `main.tex` L993–1000): the two-qubit Givens rotation
$G(\theta)$ acting as $\begin{pmatrix}\cos\theta & -\sin\theta \\ \sin\theta & \cos\theta
\end{pmatrix}$ on $\mathrm{span}\{|01\rangle, |10\rangle\}$ and identity on
$\{|00\rangle, |11\rangle\}$. -/
noncomputable def givensGate (θ : ℝ) : Gate 2 :=
  ⟨Matrix.of fun y x ↦
      match y 0, y 1, x 0, x 1 with
      | false, false, false, false => 1
      | true, true, true, true => 1
      | false, true, false, true => (Real.cos θ : ℂ)
      | false, true, true, false => -(Real.sin θ : ℂ)
      | true, false, false, true => (Real.sin θ : ℂ)
      | true, false, true, false => (Real.cos θ : ℂ)
      | _, _, _, _ => 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [star_eq_conjTranspose, conjTranspose_apply, Matrix.of_apply]
    let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun z ↦ (z 0, z 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun z ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun p ↦ Prod.ext rfl rfl }
    refine (Fintype.sum_equiv eqv _ (fun p : Bool × Bool ↦
      (match y 0, y 1, p.1, p.2 with
        | false, false, false, false => (1 : ℂ)
        | true, true, true, true => 1
        | false, true, false, true => (Real.cos θ : ℂ)
        | false, true, true, false => -(Real.sin θ : ℂ)
        | true, false, false, true => (Real.sin θ : ℂ)
        | true, false, true, false => (Real.cos θ : ℂ)
        | _, _, _, _ => 0) *
      star (match x 0, x 1, p.1, p.2 with
        | false, false, false, false => (1 : ℂ)
        | true, true, true, true => 1
        | false, true, false, true => (Real.cos θ : ℂ)
        | false, true, true, false => -(Real.sin θ : ℂ)
        | true, false, false, true => (Real.sin θ : ℂ)
        | true, false, true, false => (Real.cos θ : ℂ)
        | _, _, _, _ => 0)) (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hiff : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) :=
      ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ funext fun i ↦ by
        fin_cases i <;> assumption⟩
    rw [if_congr hiff rfl rfl]
    have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;>
      simp only [Complex.star_def, map_zero, map_one, map_neg, Complex.conj_ofReal,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, and_true,
        Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, ↓reduceIte] <;>
      ring_nf <;> linear_combination hcs⟩

theorem givensGate_apply (θ : ℝ) (y x : Fin 2 → Bool) :
    (givensGate θ).val y x =
      match y 0, y 1, x 0, x 1 with
      | false, false, false, false => 1
      | true, true, true, true => 1
      | false, true, false, true => (Real.cos θ : ℂ)
      | false, true, true, false => -(Real.sin θ : ℂ)
      | true, false, false, true => (Real.sin θ : ℂ)
      | true, false, true, false => (Real.cos θ : ℂ)
      | _, _, _, _ => 0 := by rfl

end Papers.arxiv_2110_10292
