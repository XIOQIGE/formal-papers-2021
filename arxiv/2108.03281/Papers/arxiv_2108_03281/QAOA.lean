module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Lorna Treffert, James
   Ostrowski, Phillip C. Lotshaw, Travis S. Humble, George Siopsis, "Globally optimizing QAOA
   circuit depth for constrained optimization problems", arXiv:2108.03281,
   https://arxiv.org/abs/2108.03281. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2108_03281.Vizing

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# QAOA Layered Circuits, Derived Hypergraphs, and Theorem 1

Formalizes Section 2.1–2.2 (`main.tex:111-138`) of `arXiv:2108.03281` on `Cslib.Quantum`
(`CslibFrontier.Computability.Circuit.Quantum.Basic`) and Mathlib's `Hypergraph`:

- The uniform superposition state `|s⟩`, diagonal cost-Hamiltonian phase separator `U(C, γ)`,
  single-qubit Pauli-X mixer layer `U(B, β)`, and one-iteration QAOA state `|γ, β⟩`.
- Parallel quantum circuit layers (`ParallelLayer`), layered circuits (`LayeredCircuit`), and
  valid `k`-layer PUBO schedules (`PUBOSchedule`) on a derived hypergraph `H`.
- **Theorem 1** (`\cite{herrman2021lower}`, `main.tex:135-137`): every proper `k`-edge-coloring of
  the derived hypergraph `H` corresponds bijectively to a valid `k`-layer PUBO schedule and yields
  a valid layered QAOA circuit of depth `k + 1` implementing `U(B, β) U(C, γ) |s⟩`; the minimum
  QAOA circuit depth is `χ'(H) + 1`, which for a QUBO derived simple graph `G` is `Δ(G) + 1` or
  `Δ(G) + 2` by Vizing's theorem.
-/

public section

namespace Papers.arxiv_2108_03281

open Finset Matrix Cslib.Quantum
open scoped Hypergraph

section QAOAOperators

variable {n : ℕ}

/-- A Polynomial Unconstrained Binary Optimization (PUBO) instance on `n` binary variables, given
by a finite set of monomial hyperedges and local real-valued cost terms depending only on the
qubits in each hyperedge. -/
@[ext]
structure PUBOInstance (n : ℕ) where
  /-- The hyperedges (variable subsets) appearing in the PUBO objective. -/
  monomials : Finset (Finset (Fin n))
  /-- Local cost term `C_e` associated with hyperedge `e`. -/
  term : Finset (Fin n) → (Fin n → Bool) → ℝ
  /-- Each local term `C_e` depends only on the variables belonging to `e`. -/
  term_depends : ∀ e ∈ monomials, ∀ x y : Fin n → Bool,
    (∀ v ∈ e, x v = y v) → term e x = term e y

/-- The total cost function `C(z) = ∑_{e ∈ P.monomials} C_e(z)` of a PUBO instance. -/
def PUBOInstance.cost (P : PUBOInstance n) (z : Fin n → Bool) : ℝ :=
  ∑ e ∈ P.monomials, P.term e z

/-- The hypergraph `H` derived from a PUBO instance: vertices are `Fin n` and hyperedges are the
variable subsets in `P.monomials` (`main.tex:130`). -/
def PUBOInstance.derivedHypergraph (P : PUBOInstance n) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {s : Set (Fin n) | ∃ e ∈ P.monomials, (e : Set (Fin n)) = s}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The uniform superposition state `|s⟩ = (1 / √(2^n)) ∑_z |z⟩` on `n` qubits (`main.tex:113`). -/
noncomputable def uniformSuperposition (n : ℕ) : Qubits n :=
  WithLp.toLp 2 (fun _ : Fin n → Bool ↦ (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ))

/-- The uniform superposition state equals `(1 / √(2^n)) • ∑_z |z⟩`. -/
theorem uniformSuperposition_eq_sum_ket (n : ℕ) :
    uniformSuperposition n =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) • ∑ z : Fin n → Bool, ket z := by
  ext y
  simp [uniformSuperposition, Finset.sum_apply, ket_apply]

/-- The uniform superposition state has unit Euclidean norm. -/
theorem norm_uniformSuperposition (n : ℕ) : ‖uniformSuperposition n‖ = 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq : ‖uniformSuperposition n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformSuperposition, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt h2pos.le]
    have hne : ((2 : ℝ) ^ n) ≠ 0 := h2pos.ne'
    push_cast
    exact mul_inv_cancel₀ hne
  nlinarith [norm_nonneg (uniformSuperposition n)]

/-- Diagonal unitary matrix `U(f, γ) = diag(e^{-i f(z) γ})` on an arbitrary finite basis `ι`. -/
noncomputable def diagPhaseMatrix {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (γ : ℝ) :
    Matrix ι ι ℂ :=
  Matrix.diagonal (fun z ↦ Complex.exp (-Complex.I * ((f z * γ : ℝ) : ℂ)))

private theorem diagPhaseMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (γ : ℝ) : diagPhaseMatrix f γ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  simp only [diagPhaseMatrix, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hxy
  · simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, neg_neg, ← Complex.exp_add]
    have hzero : Complex.I * ↑(f x * γ) + -Complex.I * ↑(f x * γ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  · rfl

/-- The diagonal phase-separator unitary `U(f, γ) = e^{-i f γ}` in `unitaryGroup (Fin n → Bool) ℂ`.
-/
noncomputable def phaseUnitary (f : (Fin n → Bool) → ℝ) (γ : ℝ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨diagPhaseMatrix f γ, diagPhaseMatrix_mem_unitaryGroup f γ⟩

/-- Matrix entries of `phaseUnitary f γ`. -/
theorem phaseUnitary_apply (f : (Fin n → Bool) → ℝ) (γ : ℝ) (y x : Fin n → Bool) :
    (phaseUnitary f γ : Matrix _ _ ℂ) y x =
      if y = x then Complex.exp (-Complex.I * ((f x * γ : ℝ) : ℂ)) else 0 := by
  by_cases h : y = x <;> simp [phaseUnitary, diagPhaseMatrix, h]

/-- Zero cost gives the identity phase unitary. -/
@[simp]
theorem phaseUnitary_zero (γ : ℝ) :
    phaseUnitary (fun _ : Fin n → Bool ↦ (0 : ℝ)) γ = 1 := by
  apply Subtype.ext
  ext y x
  simp [phaseUnitary_apply, Matrix.one_apply]

/-- Phase unitaries multiply by adding their cost functions. -/
theorem phaseUnitary_mul (f g : (Fin n → Bool) → ℝ) (γ : ℝ) :
    phaseUnitary f γ * phaseUnitary g γ = phaseUnitary (fun z ↦ f z + g z) γ := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, phaseUnitary, diagPhaseMatrix, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply]
  split_ifs with hxy
  · rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rfl

/-- Phase unitaries commute pairwise. -/
theorem phaseUnitary_comm (f g : (Fin n → Bool) → ℝ) (γ : ℝ) :
    phaseUnitary f γ * phaseUnitary g γ = phaseUnitary g γ * phaseUnitary f γ := by
  rw [phaseUnitary_mul, phaseUnitary_mul]
  congr 1
  funext z
  ring

/-- Canonical ordered wire embedding `Fin e.card ↪ Fin n` of a hyperedge `e : Finset (Fin n)`. -/
def wiresOfFinset (e : Finset (Fin n)) : Fin e.card ↪ Fin n :=
  (e.orderEmbOfFin rfl).toEmbedding

/-- The range of `wiresOfFinset e` is precisely the underlying set `(e : Set (Fin n))`. -/
theorem range_wiresOfFinset (e : Finset (Fin n)) :
    Set.range (wiresOfFinset e) = (e : Set (Fin n)) := by
  simp [wiresOfFinset]

/-- Extend a local bit assignment on `e` to all `n` qubits by padding with `false` outside `e`. -/
def extendLocalBits (e : Finset (Fin n)) (b : Fin e.card → Bool) (v : Fin n) : Bool :=
  if h : v ∈ e then b ((e.orderIsoOfFin rfl).symm ⟨v, h⟩) else false

/-- The `e.card`-qubit diagonal phase gate implementing `e^{-i f γ}` on the qubits of `e`. -/
noncomputable def localPhaseGate (e : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) (γ : ℝ) :
    Gate e.card :=
  ⟨diagPhaseMatrix (fun b ↦ f (extendLocalBits e b)) γ,
    diagPhaseMatrix_mem_unitaryGroup (fun b ↦ f (extendLocalBits e b)) γ⟩

/-- The placed phase gate on `n` qubits corresponding to a monomial hyperedge `e`. -/
noncomputable def monomialGate (e : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) (γ : ℝ) :
    PlacedGate n where
  arity := e.card
  gate := localPhaseGate e f γ
  wires := wiresOfFinset e

/-- Placing `monomialGate e f γ` produces the exact register unitary `phaseUnitary f γ` whenever
`f` depends only on the qubits in `e`. -/
theorem monomialGate_matrix (e : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) (γ : ℝ)
    (hdep : ∀ x y : Fin n → Bool, (∀ v ∈ e, x v = y v) → f x = f y) :
    (monomialGate e f γ).matrix = phaseUnitary f γ := by
  apply Subtype.ext
  ext y x
  rw [PlacedGate.matrix_apply, phaseUnitary_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [implies_true, ↓reduceIte, monomialGate, localPhaseGate,
      diagPhaseMatrix, Matrix.diagonal_apply_eq]
    have hagree : ∀ v ∈ e, extendLocalBits e (y ∘ wiresOfFinset e) v = y v := by
      intro v hv
      simp only [extendLocalBits, hv, ↓reduceDIte, Function.comp_apply, wiresOfFinset]
      change y (e.orderEmbOfFin rfl ((e.orderIsoOfFin rfl).symm ⟨v, hv⟩)) = y v
      have hcoe : (e.orderEmbOfFin rfl ((e.orderIsoOfFin rfl).symm ⟨v, hv⟩) : Fin n) = v := by
        simp [Finset.orderEmbOfFin]
      rw [hcoe]
    have hfeq : f (extendLocalBits e (y ∘ wiresOfFinset e)) = f y := hdep _ _ hagree
    congr 1
    exact congrArg (fun r : ℝ ↦ -Complex.I * ((r * γ : ℝ) : ℂ)) hfeq
  · simp only [hyx, ↓reduceIte]
    split_ifs with hoff
    · have hne_comp : y ∘ wiresOfFinset e ≠ x ∘ wiresOfFinset e := by
        intro hcomp
        apply hyx
        funext v
        by_cases hv : ∃ i, (monomialGate e f γ).wires i = v
        · obtain ⟨i, rfl⟩ := hv
          exact congrFun hcomp i
        · exact hoff v hv
      exact Matrix.diagonal_apply_ne _ hne_comp
    · rfl

/-- Single-qubit Pauli-X rotation matrix `e^{-i β σ_x} = cos(β) I - i sin(β) σ_x`. -/
noncomputable def rxMatrix (β : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  fun y x ↦ if y = x then (Real.cos β : ℂ) else -Complex.I * (Real.sin β : ℂ)

private theorem rxMatrix_mem_unitaryGroup (β : ℝ) :
    rxMatrix β ∈ unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y x
  have hcard : ∀ f : (Fin 1 → Bool) → ℂ,
      ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    let e1 : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ ↦ b
        invFun := fun g ↦ g 0
        left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ funext fun i ↦ by fin_cases i; rfl }
    rw [← Fintype.sum_equiv e1 (fun b ↦ f (e1 b)) f (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
    rfl
  have hy_cases : y = (fun _ ↦ false) ∨ y = (fun _ ↦ true) := by
    cases h : y 0
    · exact Or.inl (funext fun i ↦ by fin_cases i; exact h)
    · exact Or.inr (funext fun i ↦ by fin_cases i; exact h)
  have hx_cases : x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := by
    cases h : x 0
    · exact Or.inl (funext fun i ↦ by fin_cases i; exact h)
    · exact Or.inr (funext fun i ↦ by fin_cases i; exact h)
  have hft : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
    intro h; exact Bool.false_ne_true (congrFun h 0)
  have hcs : ((Real.cos β : ℂ) * (Real.cos β : ℂ)) +
      (Complex.I * (Real.sin β : ℂ)) * (-Complex.I * (Real.sin β : ℂ)) = 1 := by
    have h1 : (Complex.I * (Real.sin β : ℂ)) * (-Complex.I * (Real.sin β : ℂ)) =
        (Real.sin β : ℂ) ^ 2 := by
      calc (Complex.I * (Real.sin β : ℂ)) * (-Complex.I * (Real.sin β : ℂ))
          = -(Complex.I * Complex.I) * (Real.sin β : ℂ) ^ 2 := by ring
        _ = (Real.sin β : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
    rw [h1, ← sq]
    norm_cast
    exact Real.cos_sq_add_sin_sq β
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply, hcard]
  rcases hy_cases with rfl | rfl <;> rcases hx_cases with rfl | rfl
  · simp only [rxMatrix, hft.symm, ↓reduceIte, Complex.star_def, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, neg_neg]
    exact hcs
  · simp only [rxMatrix, hft, hft.symm, ↓reduceIte, Complex.star_def, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, neg_neg]
    ring
  · simp only [rxMatrix, hft, hft.symm, ↓reduceIte, Complex.star_def, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, neg_neg]
    ring
  · simp only [rxMatrix, hft, ↓reduceIte, Complex.star_def, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, neg_neg]
    rw [add_comm]
    exact hcs

/-- Single-qubit Pauli-X rotation gate `e^{-i β σ_x}`. -/
noncomputable def rxGate (β : ℝ) : Gate 1 :=
  ⟨rxMatrix β, rxMatrix_mem_unitaryGroup β⟩

/-- The Pauli-X mixer gate placed on qubit `v : Fin n`. -/
noncomputable def mixerGate (n : ℕ) (v : Fin n) (β : ℝ) : PlacedGate n where
  arity := 1
  gate := rxGate β
  wires := ⟨fun _ ↦ v, fun i j _ ↦ Subsingleton.elim i j⟩

/-- The range of wires of `mixerGate n v β` is the singleton `{v}`. -/
theorem range_mixerGate_wires (n : ℕ) (v : Fin n) (β : ℝ) :
    Set.range (mixerGate n v β).wires = {v} := by
  ext w
  simp only [Set.mem_range, Set.mem_singleton_iff, mixerGate]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩

end QAOAOperators

section LayeredCircuits

variable {n : ℕ}

/-- A parallel quantum circuit layer on `n` qubits: a list of placed gates acting on pairwise
disjoint sets of qubits. -/
structure ParallelLayer (n : ℕ) where
  /-- The placed gates executed in parallel during this time slice. -/
  gates : List (PlacedGate n)
  /-- Distinct gates in the same layer act on disjoint sets of qubits. -/
  disjoint_wires : gates.Pairwise fun g₁ g₂ ↦
    Disjoint (Set.range g₁.wires) (Set.range g₂.wires)

/-- A layered quantum circuit of depth `L.length` is a sequence of parallel layers. -/
abbrev LayeredCircuit (n : ℕ) := List (ParallelLayer n)

/-- The depth of a layered quantum circuit is its number of parallel layers. -/
def LayeredCircuit.depth (L : LayeredCircuit n) : ℕ := L.length

/-- Flatten a layered circuit into a sequential `Cslib.Quantum.Circuit n`. -/
def LayeredCircuit.toCircuit (L : LayeredCircuit n) : Circuit n :=
  L.flatMap ParallelLayer.gates

/-- The single-layer parallel Pauli-X mixer `U(B, β) = ∏_v e^{-i β σ_v^x}` on `n` qubits
(`main.tex:118`). -/
noncomputable def mixerLayer (n : ℕ) (β : ℝ) : ParallelLayer n where
  gates := (List.finRange n).map fun v ↦ mixerGate n v β
  disjoint_wires := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange n).imp ?_
    intro u v huv
    rw [range_mixerGate_wires, range_mixerGate_wires]
    exact Set.disjoint_singleton.2 huv

/-- The one-iteration QAOA output state `|γ, β⟩ = U(B, β) U(C, γ) |s⟩` (`main.tex:116`). -/
noncomputable def qaoaState (P : PUBOInstance n) (γ β : ℝ) : Qubits n :=
  Circuit.eval (mixerLayer n β).gates
    (unitaryEquiv (phaseUnitary P.cost γ) (uniformSuperposition n))

/-- A valid `k`-layer PUBO schedule for a derived hypergraph `H` assigns each hyperedge to one of
`k` time slots so that overlapping hyperedges receive distinct time slots (`main.tex:132-137`). -/
structure PUBOSchedule (H : Hypergraph (Fin n)) (k : ℕ) where
  /-- Time slot assigned to each hyperedge. -/
  slot : E(H) → Fin k
  /-- Distinct hyperedges sharing a qubit cannot be scheduled in the same time slot. -/
  valid : ∀ ⦃e₁ e₂ : E(H)⦄, e₁ ≠ e₂ → ((e₁ : Set (Fin n)) ∩ (e₂ : Set (Fin n))).Nonempty →
    slot e₁ ≠ slot e₂

/-- **Theorem 1, correspondence** (`\cite{herrman2021lower}`, `main.tex:135-137`): valid `k`-layer
PUBO schedules on `H` are in canonical bijection with proper `k`-edge-colorings of `H`
(`H.lineGraph.Coloring (Fin k)`). -/
def puboScheduleEquivColoring (H : Hypergraph (Fin n)) (k : ℕ) :
    PUBOSchedule H k ≃ H.lineGraph.Coloring (Fin k) where
  toFun s := SimpleGraph.Coloring.mk s.slot fun h ↦ s.valid h.1 h.2
  invFun c := ⟨c, fun _ _ hne hinter ↦ c.valid ⟨hne, hinter⟩⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl

private theorem mem_derivedHypergraph_edgeSet {P : PUBOInstance n} {e : Finset (Fin n)}
    (he : e ∈ P.monomials) : (e : Set (Fin n)) ∈ E(P.derivedHypergraph) :=
  ⟨e, he, rfl⟩

/-- The `t`-th parallel phase-separator layer constructed from a proper `k`-edge-coloring `c` of
`P.derivedHypergraph`. -/
noncomputable def phaseLayerOfColoring (P : PUBOInstance n) {k : ℕ}
    (c : P.derivedHypergraph.lineGraph.Coloring (Fin k)) (γ : ℝ) (t : Fin k) :
    ParallelLayer n := by
  classical
  let slotSet : Finset (Finset (Fin n)) :=
    P.monomials.filter fun e ↦
      ∃ he : e ∈ P.monomials, c ⟨(e : Set (Fin n)), mem_derivedHypergraph_edgeSet he⟩ = t
  refine ⟨slotSet.toList.map fun e ↦ monomialGate e (P.term e) γ, ?_⟩
  rw [List.pairwise_map]
  refine (Finset.nodup_toList slotSet).imp_of_mem ?_
  intro e₁ e₂ he₁ he₂ hne
  have hm₁ := (Finset.mem_filter.1 (Finset.mem_toList.1 he₁))
  have hm₂ := (Finset.mem_filter.1 (Finset.mem_toList.1 he₂))
  obtain ⟨_, hc₁⟩ := hm₁.2
  obtain ⟨_, hc₂⟩ := hm₂.2
  change Disjoint (Set.range (wiresOfFinset e₁)) (Set.range (wiresOfFinset e₂))
  rw [range_wiresOfFinset, range_wiresOfFinset, Set.disjoint_iff_inter_eq_empty]
  by_contra hne_inter
  have hinter : ((e₁ : Set (Fin n)) ∩ (e₂ : Set (Fin n))).Nonempty :=
    Set.nonempty_iff_ne_empty.2 hne_inter
  have hne_sub : (⟨(e₁ : Set (Fin n)), mem_derivedHypergraph_edgeSet hm₁.1⟩ :
      E(P.derivedHypergraph)) ≠ ⟨(e₂ : Set (Fin n)), mem_derivedHypergraph_edgeSet hm₂.1⟩ := by
    intro hEq
    exact hne (Finset.coe_injective (congrArg Subtype.val hEq))
  exact c.valid ⟨hne_sub, hinter⟩ (hc₁.trans hc₂.symm)

/-- The layered one-iteration QAOA circuit constructed from a proper `k`-edge-coloring `c` of
`P.derivedHypergraph`, consisting of `k` parallel phase layers followed by the single parallel
Pauli-X mixer layer (`main.tex:135-137`). -/
noncomputable def qaoaCircuitOfColoring (P : PUBOInstance n) {k : ℕ}
    (c : P.derivedHypergraph.lineGraph.Coloring (Fin k)) (γ β : ℝ) :
    LayeredCircuit n :=
  (List.finRange k).map (phaseLayerOfColoring P c γ) ++ [mixerLayer n β]

/-- The layered QAOA circuit built from a proper `k`-edge-coloring has exact depth `k + 1`. -/
theorem qaoaCircuitOfColoring_depth (P : PUBOInstance n) {k : ℕ}
    (c : P.derivedHypergraph.lineGraph.Coloring (Fin k)) (γ β : ℝ) :
    (qaoaCircuitOfColoring P c γ β).depth = k + 1 := by
  simp [LayeredCircuit.depth, qaoaCircuitOfColoring]

private theorem circuit_matrix_map_monomialGate (P : PUBOInstance n) (γ : ℝ) :
    ∀ (l : List (Finset (Fin n))), (∀ e ∈ l, e ∈ P.monomials) →
      Circuit.matrix (l.map fun e ↦ monomialGate e (P.term e) γ) =
        phaseUnitary (fun z ↦ (l.map fun e ↦ P.term e z).sum) γ
  | [], _ => by simp
  | e :: l, hl => by
    have he : e ∈ P.monomials := hl e (List.mem_cons_self ..)
    have hl' : ∀ e' ∈ l, e' ∈ P.monomials := fun e' he' ↦ hl e' (List.mem_cons_of_mem e he')
    rw [List.map_cons, Circuit.matrix_cons, circuit_matrix_map_monomialGate P γ l hl',
      monomialGate_matrix e (P.term e) γ (P.term_depends e he), phaseUnitary_mul]
    congr 1
    funext z
    simp [add_comm]

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- **Theorem 1, circuit realization** (`\cite{herrman2021lower}`, `main.tex:135-137`): the layered
QAOA circuit of depth `k + 1` built from any proper `k`-edge-coloring `c` of `P.derivedHypergraph`
implements the exact QAOA state `|γ, β⟩ = U(B, β) U(C, γ) |s⟩`. -/
theorem qaoaCircuitOfColoring_eval (P : PUBOInstance n) {k : ℕ}
    (c : P.derivedHypergraph.lineGraph.Coloring (Fin k)) (γ β : ℝ) :
    Circuit.eval (qaoaCircuitOfColoring P c γ β).toCircuit (uniformSuperposition n) =
      qaoaState P γ β := by
  classical
  let slotSet : Fin k → Finset (Finset (Fin n)) := fun t ↦
    P.monomials.filter fun e ↦
      ∃ he : e ∈ P.monomials, c ⟨(e : Set (Fin n)), mem_derivedHypergraph_edgeSet he⟩ = t
  let phaseLayers : List (ParallelLayer n) := (List.finRange k).map (phaseLayerOfColoring P c γ)
  have hflat : (qaoaCircuitOfColoring P c γ β).toCircuit =
      phaseLayers.flatMap ParallelLayer.gates ++ (mixerLayer n β).gates := by
    simp [LayeredCircuit.toCircuit, qaoaCircuitOfColoring, phaseLayers]
  rw [hflat, Circuit.eval_append, qaoaState]
  congr 1
  have hphase_eq : Circuit.matrix (phaseLayers.flatMap ParallelLayer.gates) =
      phaseUnitary P.cost γ := by
    let allMonomials : List (Finset (Fin n)) :=
      (List.finRange k).flatMap fun t ↦ (slotSet t).toList
    have hgates : phaseLayers.flatMap ParallelLayer.gates =
        allMonomials.map fun e ↦ monomialGate e (P.term e) γ := by
      simp [phaseLayers, allMonomials, phaseLayerOfColoring, slotSet,
        List.flatMap_map, List.map_flatMap]
    rw [hgates, circuit_matrix_map_monomialGate P γ allMonomials]
    · congr 1
      funext z
      rw [PUBOInstance.cost]
      have hlist_sum : (allMonomials.map fun e ↦ P.term e z).sum =
          ∑ t : Fin k, ∑ e ∈ slotSet t, P.term e z := by
        simp only [allMonomials, List.map_flatMap, list_sum_flatMap]
        rw [← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [hlist_sum]
      have hbiUnion : (Finset.univ : Finset (Fin k)).biUnion slotSet = P.monomials := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, slotSet, Finset.mem_filter]
        constructor
        · rintro ⟨_, he, _⟩; exact he
        · intro he
          exact ⟨c ⟨(e : Set (Fin n)), mem_derivedHypergraph_edgeSet he⟩, he, he, rfl⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) slotSet := by
        intro t₁ _ t₂ _ hne
        change Disjoint (slotSet t₁) (slotSet t₂)
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        obtain ⟨_, _, hc₁⟩ := Finset.mem_filter.1 he₁
        obtain ⟨_, _, hc₂⟩ := Finset.mem_filter.1 he₂
        exact hne (hc₁.symm.trans hc₂)
      rw [← Finset.sum_biUnion hdisj, hbiUnion]
    · intro e he
      rw [List.mem_flatMap] at he
      obtain ⟨t, _, het⟩ := he
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 het)).1
  rw [Circuit.eval, hphase_eq]

/-- The minimum QAOA circuit depth over all valid layered schedules on hypergraph `H` (counting the
cost-schedule layers plus the single parallel Pauli-X mixer layer). -/
noncomputable def minQAOADepth (H : Hypergraph (Fin n)) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ k : ℕ, d = (k + 1 : ℕ) ∧ Nonempty (PUBOSchedule H k)}

/-- **Theorem 1, minimum circuit depth** (`\cite{herrman2021lower}`, `main.tex:135-137`): the depth
of the shallowest layered QAOA circuit for a derived hypergraph `H` is `χ'(H) + 1`. -/
theorem minQAOADepth_eq_chromaticIndex_add_one (H : Hypergraph (Fin n)) :
    minQAOADepth H = hypergraphChromaticIndex H + 1 := by
  classical
  have hfin_edge : Finite E(H) := Subtype.finite
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  have hcol_card : H.lineGraph.Colorable (Fintype.card E(H)) := by
    refine ⟨SimpleGraph.Coloring.mk (Fintype.equivFin E(H)) ?_⟩
    intro e₁ e₂ hadj
    exact (Fintype.equivFin E(H)).injective.ne hadj.1
  have hchi_le : hypergraphChromaticIndex H ≤ (Fintype.card E(H) : ℕ) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.2 hcol_card
  have hchi_ne_top : hypergraphChromaticIndex H ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hchi_le
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hchi_ne_top
  rw [← hm]
  apply le_antisymm
  · refine csInf_le (OrderBot.bddBelow _) ?_
    refine ⟨m, by norm_cast, ?_⟩
    have hcol_m : H.lineGraph.Colorable m :=
      SimpleGraph.chromaticNumber_le_iff_colorable.1
        (by change hypergraphChromaticIndex H ≤ m; rw [← hm])
    obtain ⟨c⟩ := hcol_m
    exact ⟨(puboScheduleEquivColoring H m).symm c⟩
  · refine le_csInf ?_ ?_
    · refine ⟨(Fintype.card E(H) + 1 : ℕ), Fintype.card E(H), rfl, ?_⟩
      obtain ⟨c⟩ := hcol_card
      exact ⟨(puboScheduleEquivColoring H _).symm c⟩
    · rintro d ⟨k, rfl, ⟨s⟩⟩
      have hcol_k : H.lineGraph.Colorable k := ⟨puboScheduleEquivColoring H k s⟩
      have hle : (m : ℕ∞) ≤ k := by
        rw [hm]
        exact SimpleGraph.chromaticNumber_le_iff_colorable.2 hcol_k
      norm_cast at hle ⊢
      omega

/-- **QUBO circuit-depth dichotomy** (`arXiv:2108.03281`, `main.tex:97, 180`): for any simple graph
`G` derived from a QUBO, the minimum one-iteration QAOA circuit depth is either `Δ(G) + 1` or
`Δ(G) + 2`. -/
theorem minQAOADepth_toHypergraph_eq_maxDegree_add (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    minQAOADepth G.toHypergraph = (G.maxDegree + 1 : ℕ) ∨
      minQAOADepth G.toHypergraph = (G.maxDegree + 2 : ℕ) := by
  rw [minQAOADepth_eq_chromaticIndex_add_one]
  rcases toHypergraph_chromaticIndex_eq_maxDegree_or_succ G with h | h
  · left; rw [h]; norm_cast
  · right; rw [h]; norm_cast

/-- Non-degenerate witness for Theorem 1: a 3-qubit triangle QUBO instance has `Δ = 2`,
`χ'(K₃) = 3`, and minimum QAOA circuit depth `4`. -/
theorem theorem1_nondegenerate_witness :
    ∃ (P : PUBOInstance 3),
      P.monomials.card = 3 ∧
      minQAOADepth P.derivedHypergraph = 4 := by
  let e01 : Finset (Fin 3) := {0, 1}
  let e12 : Finset (Fin 3) := {1, 2}
  let e02 : Finset (Fin 3) := {0, 2}
  let P : PUBOInstance 3 :=
    { monomials := {e01, e12, e02}
      term := fun e x ↦ if ∀ v ∈ e, x v = true then 1 else 0
      term_depends := fun e _ x y h ↦ by
        congr 1
        exact propext
          ⟨fun hx v hv ↦ (h v hv) ▸ hx v hv, fun hy v hv ↦ (h v hv).symm ▸ hy v hv⟩ }
  refine ⟨P, by decide, ?_⟩
  rw [minQAOADepth_eq_chromaticIndex_add_one]
  have hchi : hypergraphChromaticIndex P.derivedHypergraph = 3 := by
    apply le_antisymm
    · change P.derivedHypergraph.lineGraph.chromaticNumber ≤ (3 : ℕ)
      rw [SimpleGraph.chromaticNumber_le_iff_colorable]
      refine ⟨SimpleGraph.Coloring.mk
        (fun e ↦ if (e.1 : Set (Fin 3)) = (e01 : Set (Fin 3)) then 0
          else if (e.1 : Set (Fin 3)) = (e12 : Set (Fin 3)) then 1 else 2) ?_⟩
      intro a b hadj
      obtain ⟨ea, hea, haEq⟩ := a.2
      obtain ⟨eb, heb, hbEq⟩ := b.2
      have hne : ea ≠ eb := fun h ↦ hadj.1 (Subtype.ext (haEq.symm.trans (by rw [h, hbEq])))
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hea heb
      have h01_12 : (e01 : Set (Fin 3)) ≠ (e12 : Set (Fin 3)) := by
        intro h; have := Finset.coe_injective h; revert this; decide
      have h01_02 : (e01 : Set (Fin 3)) ≠ (e02 : Set (Fin 3)) := by
        intro h; have := Finset.coe_injective h; revert this; decide
      have h12_02 : (e12 : Set (Fin 3)) ≠ (e02 : Set (Fin 3)) := by
        intro h; have := Finset.coe_injective h; revert this; decide
      rcases hea with rfl | rfl | rfl <;> rcases heb with rfl | rfl | rfl
      · exact (hne rfl).elim
      · simp [← haEq, ← hbEq, h01_12.symm]
      · simp [← haEq, ← hbEq, h01_02.symm, h12_02.symm]
      · simp [← haEq, ← hbEq, h01_12.symm]
      · exact (hne rfl).elim
      · simp [← haEq, ← hbEq, h01_12.symm, h01_02.symm, h12_02.symm]
      · simp [← haEq, ← hbEq, h01_02.symm, h12_02.symm]
      · simp [← haEq, ← hbEq, h01_12.symm, h01_02.symm, h12_02.symm]
      · exact (hne rfl).elim
    · by_contra hlt
      push Not at hlt
      have hntop : hypergraphChromaticIndex P.derivedHypergraph ≠ ⊤ :=
        ne_top_of_lt (lt_of_lt_of_le hlt le_rfl)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hntop
      have hm_lt : m < 3 := by
        rw [← hm] at hlt
        exact_mod_cast hlt
      have hle2 : P.derivedHypergraph.lineGraph.chromaticNumber ≤ (2 : ℕ) := by
        change hypergraphChromaticIndex P.derivedHypergraph ≤ (2 : ℕ)
        rw [← hm]
        exact_mod_cast Nat.le_of_lt_succ hm_lt
      obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.1 hle2
      let a : E(P.derivedHypergraph) := ⟨(e01 : Set (Fin 3)), ⟨e01, by simp [P], rfl⟩⟩
      let b : E(P.derivedHypergraph) := ⟨(e12 : Set (Fin 3)), ⟨e12, by simp [P], rfl⟩⟩
      let d : E(P.derivedHypergraph) := ⟨(e02 : Set (Fin 3)), ⟨e02, by simp [P], rfl⟩⟩
      have hab : P.derivedHypergraph.lineGraph.Adj a b := by
        refine ⟨fun h ↦ ?_, ⟨1, by simp [a, b, e01, e12]⟩⟩
        have := Finset.coe_injective (congrArg Subtype.val h); revert this; decide
      have hbd : P.derivedHypergraph.lineGraph.Adj b d := by
        refine ⟨fun h ↦ ?_, ⟨2, by simp [b, d, e12, e02]⟩⟩
        have := Finset.coe_injective (congrArg Subtype.val h); revert this; decide
      have had : P.derivedHypergraph.lineGraph.Adj a d := by
        refine ⟨fun h ↦ ?_, ⟨0, by simp [a, d, e01, e02]⟩⟩
        have := Finset.coe_injective (congrArg Subtype.val h); revert this; decide
      have h1 := c.valid hab
      have h2 := c.valid hbd
      have h3 := c.valid had
      omega
  rw [hchi]
  norm_num

end LayeredCircuits

end Papers.arxiv_2108_03281
