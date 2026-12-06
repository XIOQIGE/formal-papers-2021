module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán M. Gilligan-Lee, "Computation in a
   general physical setting", arXiv:2108.11454, https://arxiv.org/abs/2108.11454, DOI:
   https://doi.org/10.1088/1751-8121/ac2007. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Contraction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalised Probabilistic Theories and Operational Principles

This module formalizes the circuit framework for finite-dimensional generalised probabilistic
theories (GPTs) and the central physical principles of Section 2 (`main.tex:70-108`) and
Section 4 (`main.tex:272`) of Ciarán M. Gilligan-Lee, *"Computation in a general physical
setting"* (`arXiv:2108.11454`).

## Main definitions

* `Papers.arxiv_2108_11454.ClosedCircuit`: a closed layered circuit of device matrices
  starting and ending on the trivial system `[]`, together with its outcome probability
  function `ClosedCircuit.prob`.
* `Papers.arxiv_2108_11454.GPT`: a finite-dimensional (in general non-free) generalised
  probabilistic theory specifying system types, composite state-space dimensions, states,
  effects, measurements, transformations, instruments, parallel composition, subsystem
  permutations, and allowed closed circuits.
* `Papers.arxiv_2108_11454.FreeGPT`: a free GPT whose devices are closed under sequential
  and parallel composition so that every well-typed closed circuit is allowed (`main.tex:272`).
* `Papers.arxiv_2108_11454.GPT.IsCausal`: causality (Definition 1, `main.tex:88-90`).
* `Papers.arxiv_2108_11454.GPT.SatisfiesStateTomographicLocality`: tomographic locality for
  states (Definition 2, `main.tex:92-94`).
* `Papers.arxiv_2108_11454.GPT.SatisfiesTransfTomographicLocality`: tomographic locality
  for transformations (Definition 3, `main.tex:96-98`).
* `Papers.arxiv_2108_11454.GPT.SatisfiesNLocalTomography`: `n`-local tomography for states
  (Definition 4, `main.tex:104-106`).

## Main results

* `Papers.arxiv_2108_11454.transfSpace_tensorEquiv`: the canonical tensor-product
  decomposition `V_{CD}^{AB} ≃ₗ[ℝ] V^A ⊗ V^B ⊗ V_C ⊗ V_D` (`main.tex:100-102`).
* `Papers.arxiv_2108_11454.nLocal_measurement_count_le`: polynomial scaling
  `k * Nat.choose N n ≤ k * N ^ n` of Eq. (3.1) (`main.tex:191-193`).
* `Papers.arxiv_2108_11454.euclideanNorm_sq_le_one_of_probVec`: Euclidean `2`-norm bound
  for fiducial probability state representations (`main.tex:264`, Footnote 15).
-/

public section

namespace Papers.arxiv_2108_11454

open scoped TensorProduct Matrix BigOperators

/-! ### Vector-space tensor-product decompositions (`main.tex:100-103`) -/

/-- The canonical real linear equivalence `((VA ⊗ VB) →ₗ[ℝ] (VC ⊗ VD)) ≃ₗ[ℝ]
`Module.Dual ℝ VA ⊗ Module.Dual ℝ VB ⊗ VC ⊗ VD` capturing the transformation-space
decomposition `V_{CD}^{AB} ≅ V^A ⊗ V^B ⊗ V_C ⊗ V_D` under tomographic locality
(`main.tex:100-102`). -/
noncomputable def transfSpace_tensorEquiv
    (VA VB VC VD : Type*)
    [AddCommGroup VA] [Module ℝ VA] [Module.Finite ℝ VA]
    [AddCommGroup VB] [Module ℝ VB] [Module.Finite ℝ VB]
    [AddCommGroup VC] [Module ℝ VC]
    [AddCommGroup VD] [Module ℝ VD] :
    ((VA ⊗[ℝ] VB) →ₗ[ℝ] (VC ⊗[ℝ] VD)) ≃ₗ[ℝ]
      (((Module.Dual ℝ VA ⊗[ℝ] Module.Dual ℝ VB) ⊗[ℝ] VC) ⊗[ℝ] VD) :=
  ((dualTensorHomEquiv ℝ (VA ⊗[ℝ] VB) (VC ⊗[ℝ] VD)).symm.trans
    (TensorProduct.congr (TensorProduct.dualDistribEquiv ℝ VA VB).symm
      (LinearEquiv.refl ℝ (VC ⊗[ℝ] VD)))).trans
    (TensorProduct.assoc ℝ (Module.Dual ℝ VA ⊗[ℝ] Module.Dual ℝ VB) VC VD).symm

/-- For finite-dimensional real vector spaces `VA` and `VC`, the bilinear pairing identifies
linear maps `VA →ₗ[ℝ] VC` with `Module.Dual ℝ VA ⊗[ℝ] VC`, reflecting that under tomographic
locality a transformation is completely determined by its linear action on states
(`main.tex:103`). -/
noncomputable def singleTransfSpace_tensorEquiv
    (VA VC : Type*)
    [AddCommGroup VA] [Module ℝ VA] [Module.Finite ℝ VA]
    [AddCommGroup VC] [Module ℝ VC] :
    (VA →ₗ[ℝ] VC) ≃ₗ[ℝ] (Module.Dual ℝ VA ⊗[ℝ] VC) :=
  (dualTensorHomEquiv ℝ VA VC).symm

/-! ### Matrix contraction helpers for layered closed circuits -/

/-- Interpret a state vector `s : Fin d → ℝ` as a column matrix `Fin d × Fin d0 → ℝ`. -/
def stateToMatrix {d d0 : ℕ} (s : Fin d → ℝ) : Matrix (Fin d) (Fin d0) ℝ :=
  Matrix.of fun i _ => s i

/-- Interpret an effect covector `e : Fin d → ℝ` as a row matrix `Fin d0 × Fin d → ℝ`. -/
def effectToMatrix {d d0 : ℕ} (e : Fin d → ℝ) : Matrix (Fin d0) (Fin d) ℝ :=
  Matrix.of fun _ j => e j

@[simp]
theorem stateToMatrix_apply {d d0 : ℕ} (s : Fin d → ℝ) (i : Fin d) (j : Fin d0) :
    stateToMatrix s i j = s i := by
  simp [stateToMatrix]

@[simp]
theorem effectToMatrix_apply {d d0 : ℕ} (e : Fin d → ℝ) (i : Fin d0) (j : Fin d) :
    effectToMatrix e i j = e j := by
  simp [effectToMatrix]

/-- Contracting a row effect matrix with a column state matrix recovers `dotProduct e s`. -/
theorem effectToMatrix_mul_stateToMatrix {d d0 : ℕ} (e s : Fin d → ℝ) (i j : Fin d0) :
    (effectToMatrix (d0 := d0) e * stateToMatrix (d0 := d0) s) i j = dotProduct e s := by
  simp [Matrix.mul_apply, dotProduct]

/-- Contracting `effectToMatrix e * T * stateToMatrix s` yields `e (T s)` (`main.tex:82`). -/
theorem effectToMatrix_mul_transf_mul_stateToMatrix {dA dB d0 : ℕ}
    (e : Fin dB → ℝ) (T : Matrix (Fin dB) (Fin dA) ℝ) (s : Fin dA → ℝ) (i j : Fin d0) :
    (effectToMatrix (d0 := d0) e * (T * stateToMatrix (d0 := d0) s)) i j =
      dotProduct e (T.mulVec s) := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-! ### Closed circuits -/

/-- A layered closed circuit over system types `Sys` with composite state-space dimension
function `dim : List Sys → ℕ`. Layer `t` transforms composite system `wires t.castSucc`
to `wires t.succ` with `outcomes t` classical pointer positions (`main.tex:74-83`). -/
structure ClosedCircuit {Sys : Type*} (dim : List Sys → ℕ) where
  /-- Number of sequential layers in the foliated circuit. -/
  len : ℕ
  /-- Composite system type between consecutive layers (`wires 0 = []` and `wires len = []`). -/
  wires : Fin (len + 1) → List Sys
  /-- The circuit begins on the trivial system (no open input ports). -/
  wires_start : wires 0 = []
  /-- The circuit ends on the trivial system (no open output ports). -/
  wires_end : wires (Fin.last len) = []
  /-- Number of classical pointer outcomes of each layer device. -/
  outcomes : Fin len → ℕ
  /-- Matrix representation of each pointer outcome at each layer. -/
  layerMat : (t : Fin len) → Fin (outcomes t) →
    Matrix (Fin (dim (wires t.succ))) (Fin (dim (wires t.castSucc))) ℝ

namespace ClosedCircuit

variable {Sys : Type*} {dim : List Sys → ℕ}

/-- Outcome strings `z` of a closed circuit assign one pointer position to each layer. -/
abbrev Outcome (C : ClosedCircuit dim) : Type :=
  (t : Fin C.len) → Fin (C.outcomes t)

/-- Propagate a state vector through the first `k` layers of a closed circuit `C`
on outcome string `z`. -/
def evalPrefix (C : ClosedCircuit dim) (z : C.Outcome) :
    (k : ℕ) → (hk : k ≤ C.len) → (Fin (dim (C.wires 0)) → ℝ) →
      (Fin (dim (C.wires ⟨k, Nat.lt_succ_of_le hk⟩)) → ℝ)
  | 0, _, v => v
  | k + 1, hk, v =>
    (C.layerMat ⟨k, hk⟩ (z ⟨k, hk⟩)).mulVec (C.evalPrefix z k (Nat.le_of_lt hk) v)

@[simp]
theorem evalPrefix_zero (C : ClosedCircuit dim) (z : C.Outcome)
    (v : Fin (dim (C.wires 0)) → ℝ) :
    C.evalPrefix z 0 (Nat.zero_le C.len) v = v := by
  simp [evalPrefix]

@[simp]
theorem evalPrefix_succ (C : ClosedCircuit dim) (z : C.Outcome) (k : ℕ) (hk : k + 1 ≤ C.len)
    (v : Fin (dim (C.wires 0)) → ℝ) :
    C.evalPrefix z (k + 1) hk v =
      (C.layerMat ⟨k, hk⟩ (z ⟨k, hk⟩)).mulVec (C.evalPrefix z k (Nat.le_of_lt hk) v) := by
  simp [evalPrefix]

/-- The scalar probability `P(z)` assigned to outcome string `z` of a closed circuit `C`
with `dim [] = 1` (`main.tex:82-83`). -/
def prob (hdim : dim [] = 1) (C : ClosedCircuit dim) (z : C.Outcome) : ℝ :=
  C.evalPrefix z C.len le_rfl (fun _ => 1)
    ⟨0, by rw [show (⟨C.len, Nat.lt_succ_self C.len⟩ : Fin (C.len + 1)) = Fin.last C.len from rfl,
      C.wires_end, hdim]; exact Nat.zero_lt_one⟩

/-- Evaluating `C.prob hdim z` returns the final coordinate of `evalPrefix` at depth `C.len`. -/
theorem prob_eq_evalPrefix (hdim : dim [] = 1) (C : ClosedCircuit dim) (z : C.Outcome) :
    C.prob hdim z = C.evalPrefix z C.len le_rfl (fun _ => 1)
      ⟨0, by rw [show (⟨C.len, Nat.lt_succ_self C.len⟩ : Fin (C.len + 1)) = Fin.last C.len from rfl,
        C.wires_end, hdim]; exact Nat.zero_lt_one⟩ := by
  simp [prob]

/-- Construct a 2-layer closed circuit pairing a state `s` on `As` with an `m`-outcome
measurement `meas` on `As`. -/
@[expose] def ofStateMeas (As : List Sys) (s : Fin (dim As) → ℝ)
    {m : ℕ} (meas : Fin m → Fin (dim As) → ℝ) : ClosedCircuit dim where
  len := 2
  wires
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => As
    | ⟨2, _⟩ => []
  wires_start := rfl
  wires_end := rfl
  outcomes
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => m
  layerMat
    | ⟨0, _⟩ => fun _ => stateToMatrix s
    | ⟨1, _⟩ => fun r => effectToMatrix (meas r)

/-- The 2-layer state-measurement circuit has length `2`. -/
theorem ofStateMeas_len (As : List Sys) (s : Fin (dim As) → ℝ)
    {m : ℕ} (meas : Fin m → Fin (dim As) → ℝ) :
    (ofStateMeas (dim := dim) As s meas).len = 2 := rfl

/-- The first layer of `ofStateMeas` has `1` outcome (deterministic state preparation). -/
theorem ofStateMeas_outcomes_zero (As : List Sys) (s : Fin (dim As) → ℝ)
    {m : ℕ} (meas : Fin m → Fin (dim As) → ℝ) :
    (ofStateMeas (dim := dim) As s meas).outcomes ⟨0, Nat.zero_lt_two⟩ = 1 := rfl

/-- The second layer of `ofStateMeas` has `m` outcomes. -/
theorem ofStateMeas_outcomes_one (As : List Sys) (s : Fin (dim As) → ℝ)
    {m : ℕ} (meas : Fin m → Fin (dim As) → ℝ) :
    (ofStateMeas (dim := dim) As s meas).outcomes ⟨1, Nat.one_lt_two⟩ = m := rfl

/-- On the 2-layer state-measurement circuit, outcome `(0, r)` has probability `e^r · s`. -/
theorem prob_ofStateMeas (hdim : dim [] = 1) (As : List Sys) (s : Fin (dim As) → ℝ)
    {m : ℕ} (meas : Fin m → Fin (dim As) → ℝ) (z : (ofStateMeas (dim := dim) As s meas).Outcome) :
    (ofStateMeas (dim := dim) As s meas).prob hdim z =
      dotProduct (meas (z ⟨1, Nat.one_lt_two⟩)) s := by
  dsimp only [prob, evalPrefix, ofStateMeas]
  simp only [Matrix.mulVec, dotProduct, effectToMatrix_apply, stateToMatrix_apply]
  refine Finset.sum_congr rfl fun x _ => congrArg (meas (z ⟨1, Nat.one_lt_two⟩) x * ·) ?_
  simp [Finset.sum_const, hdim]

/-- Construct a 3-layer closed circuit preparing state `s` on `As`, applying transformation `T`
from `As` to `Bs`, and measuring with `m`-outcome measurement `meas` on `Bs` (`main.tex:82`). -/
@[expose] def ofStateTransfMeas (As Bs : List Sys) (s : Fin (dim As) → ℝ)
    (T : Matrix (Fin (dim Bs)) (Fin (dim As)) ℝ)
    {m : ℕ} (meas : Fin m → Fin (dim Bs) → ℝ) : ClosedCircuit dim where
  len := 3
  wires
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => As
    | ⟨2, _⟩ => Bs
    | ⟨3, _⟩ => []
  wires_start := rfl
  wires_end := rfl
  outcomes
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => m
  layerMat
    | ⟨0, _⟩ => fun _ => stateToMatrix s
    | ⟨1, _⟩ => fun _ => T
    | ⟨2, _⟩ => fun r => effectToMatrix (meas r)

/-- On the 3-layer state-transformation-measurement circuit, outcome `(0, 0, r)` has
probability `e^r (T s)` (`main.tex:82`). -/
theorem prob_ofStateTransfMeas (hdim : dim [] = 1) (As Bs : List Sys) (s : Fin (dim As) → ℝ)
    (T : Matrix (Fin (dim Bs)) (Fin (dim As)) ℝ)
    {m : ℕ} (meas : Fin m → Fin (dim Bs) → ℝ)
    (z : (ofStateTransfMeas (dim := dim) As Bs s T meas).Outcome) :
    (ofStateTransfMeas (dim := dim) As Bs s T meas).prob hdim z =
      dotProduct (meas (z ⟨2, Nat.lt_succ_self 2⟩)) (T.mulVec s) := by
  dsimp only [prob, evalPrefix, ofStateTransfMeas]
  simp only [Matrix.mulVec, dotProduct, effectToMatrix_apply, stateToMatrix_apply]
  refine Finset.sum_congr rfl fun y _ => congrArg (meas (z ⟨2, Nat.lt_succ_self 2⟩) y * ·) ?_
  refine Finset.sum_congr rfl fun x _ => congrArg (T y x * ·) ?_
  simp [Finset.sum_const, hdim]

end ClosedCircuit

/-! ### Generalised probabilistic theories (free and non-free) -/

/-- A finite-dimensional generalised probabilistic theory (GPT), possibly non-free
(`main.tex:74-108, 272`). Each composite system `As : List Sys` carries a finite-dimensional
real state space `Fin (dim As) → ℝ`, sets of operational states, effects, measurements,
transformations, and instruments, parallel composition operations, subsystem permutations,
and a predicate `AllowedCircuit` identifying the operationally implementable closed circuits. -/
structure GPT where
  /-- Primitive system types `A, B, C, ...`. -/
  Sys : Type
  /-- Dimension of the finite-dimensional real vector space `V_As` of composite `As`. -/
  dim : List Sys → ℕ
  /-- The trivial system `[]` is one-dimensional (scalars). -/
  dim_nil : dim [] = 1
  /-- Allowed single-outcome states `St(As) ⊆ V_As`. -/
  States : (As : List Sys) → Set (Fin (dim As) → ℝ)
  /-- Allowed effects `Eff(As) ⊆ V^As`. -/
  Effects : (As : List Sys) → Set (Fin (dim As) → ℝ)
  /-- Allowed `m`-outcome measurements on `As`. -/
  Measurements : (As : List Sys) → (m : ℕ) → Set (Fin m → Fin (dim As) → ℝ)
  /-- Every outcome of a measurement is a valid effect. -/
  meas_mem_effects : ∀ {As m meas}, meas ∈ Measurements As m → ∀ r, meas r ∈ Effects As
  /-- Allowed transformations `Transf(As, Bs) ⊆ V_Bs^As`. -/
  Transfs : (As Bs : List Sys) → Set (Matrix (Fin (dim Bs)) (Fin (dim As)) ℝ)
  /-- Allowed `m`-outcome instruments from `As` to `Bs`. -/
  Instruments : (As Bs : List Sys) → (m : ℕ) →
    Set (Fin m → Matrix (Fin (dim Bs)) (Fin (dim As)) ℝ)
  /-- The coarse-grained sum of an instrument's outcomes is a deterministic transformation. -/
  inst_sum_mem_transfs : ∀ {As Bs m inst}, inst ∈ Instruments As Bs m →
    (∑ r : Fin m, inst r) ∈ Transfs As Bs
  /-- Parallel composition of states on composite systems `As` and `Bs`. -/
  parState : ∀ {As Bs : List Sys},
    (Fin (dim As) → ℝ) → (Fin (dim Bs) → ℝ) → (Fin (dim (As ++ Bs)) → ℝ)
  /-- Parallel composition of effects on composite systems `As` and `Bs`. -/
  parEff : ∀ {As Bs : List Sys},
    (Fin (dim As) → ℝ) → (Fin (dim Bs) → ℝ) → (Fin (dim (As ++ Bs)) → ℝ)
  /-- Parallel composition of transformations. -/
  parTransf : ∀ {As Bs Cs Ds : List Sys},
    Matrix (Fin (dim Cs)) (Fin (dim As)) ℝ → Matrix (Fin (dim Ds)) (Fin (dim Bs)) ℝ →
    Matrix (Fin (dim (Cs ++ Ds))) (Fin (dim (As ++ Bs))) ℝ
  /-- Disconnected circuits factorize (`main.tex:76`). -/
  par_factorize : ∀ {As Bs : List Sys} (e₁ : Fin (dim As) → ℝ) (e₂ : Fin (dim Bs) → ℝ)
    (s₁ : Fin (dim As) → ℝ) (s₂ : Fin (dim Bs) → ℝ),
    dotProduct (parEff e₁ e₂) (parState s₁ s₂) = dotProduct e₁ s₁ * dotProduct e₂ s₂
  /-- Subsystem wire permutation action on effects (reordering subsystems of `As`). -/
  permEff : ∀ {As : List Sys} (σ : Equiv.Perm (Fin As.length)),
    (Fin (dim (List.ofFn fun i => As[σ i])) → ℝ) → (Fin (dim As) → ℝ)
  /-- Set of allowed closed circuits in the theory (`main.tex:272`). -/
  AllowedCircuits : Set (ClosedCircuit dim)
  /-- Every outcome of an allowed closed circuit has nonnegative probability. -/
  allowed_prob_nonneg : ∀ {C : ClosedCircuit dim}, C ∈ AllowedCircuits →
    ∀ z, 0 ≤ C.prob dim_nil z
  /-- Outcome probabilities of an allowed closed circuit sum to `1`. -/
  allowed_prob_sum_one : ∀ {C : ClosedCircuit dim}, C ∈ AllowedCircuits →
    ∑ z : C.Outcome, C.prob dim_nil z = 1

namespace GPT

/-- Predicate shorthand for membership in `G.AllowedCircuits`. -/
@[expose] def AllowedCircuit (G : GPT) (C : ClosedCircuit G.dim) : Prop :=
  C ∈ G.AllowedCircuits

/-- Every outcome probability of an allowed closed circuit lies in `[0, 1]`. -/
theorem allowed_prob_le_one (G : GPT) {C : ClosedCircuit G.dim} (hC : G.AllowedCircuit C)
    (z : C.Outcome) : C.prob G.dim_nil z ≤ 1 := by
  have hsum := G.allowed_prob_sum_one hC
  have hle : C.prob G.dim_nil z ≤ ∑ w : C.Outcome, C.prob G.dim_nil w :=
    Finset.single_le_sum (fun w _ => G.allowed_prob_nonneg hC w) (Finset.mem_univ z)
  linarith

/-! #### Definition 1: Causality (`main.tex:88-90`) -/

/-- A deterministic effect on `As` is a single-outcome measurement device on `As`
(`main.tex:89`). -/
@[expose] def IsDeterministicEffect (G : GPT) (As : List G.Sys) (u : Fin (G.dim As) → ℝ) : Prop :=
  (fun (_ : Fin 1) => u) ∈ G.Measurements As 1

/-- **Definition 1 (Causality, `main.tex:88-90`)**: a theory is causal if there exists a unique
deterministic effect for every composite system type. -/
@[expose] def IsCausal (G : GPT) : Prop :=
  ∀ As : List G.Sys, ∃! u : Fin (G.dim As) → ℝ, G.IsDeterministicEffect As u

/-! #### Local product states, effects, and measurements -/

/-- Parallel product of single-system states along a composite `As`. -/
@[expose] def localProductState (G : GPT) :
    (As : List G.Sys) → ((i : Fin As.length) → Fin (G.dim [As.get i]) → ℝ) →
      (Fin (G.dim As) → ℝ)
  | [], _ => fun _ => 1
  | A :: As, ss =>
    G.parState (As := [A]) (Bs := As) (ss ⟨0, Nat.zero_lt_succ _⟩)
      (G.localProductState As fun i => ss i.succ)

/-- Local product state on the empty composite system is the constant `1` vector. -/
theorem localProductState_nil (G : GPT)
    (ss : (i : Fin ([] : List G.Sys).length) → Fin (G.dim [([].get i)]) → ℝ)
    (x : Fin (G.dim [])) :
    G.localProductState [] ss x = 1 := rfl

/-- Parallel product of single-system effects along a composite `As`. -/
@[expose] def localProductEff (G : GPT) :
    (As : List G.Sys) → ((i : Fin As.length) → Fin (G.dim [As.get i]) → ℝ) →
      (Fin (G.dim As) → ℝ)
  | [], _ => fun _ => 1
  | A :: As, es =>
    G.parEff (As := [A]) (Bs := As) (es ⟨0, Nat.zero_lt_succ _⟩)
      (G.localProductEff As fun i => es i.succ)

/-- Number of joint outcomes of a product of local measurements along `As`. -/
@[expose] def localProductCard (G : GPT) : (As : List G.Sys) → (Fin As.length → ℕ) → ℕ
  | [], _ => 1
  | _ :: As, ms => ms ⟨0, Nat.zero_lt_succ _⟩ * G.localProductCard As (fun i => ms i.succ)

/-- Local product outcome cardinality on the empty composite system is `1`. -/
theorem localProductCard_nil (G : GPT) (ms : Fin ([] : List G.Sys).length → ℕ) :
    G.localProductCard [] ms = 1 := rfl

/-- Parallel product of local single-system measurements along `As`, canonically indexed by
`Fin (G.localProductCard As ms)` via `finProdFinEquiv`. -/
@[expose] def localProductMeas (G : GPT) :
    (As : List G.Sys) → (ms : Fin As.length → ℕ) →
    ((i : Fin As.length) → Fin (ms i) → Fin (G.dim [As.get i]) → ℝ) →
    Fin (G.localProductCard As ms) → Fin (G.dim As) → ℝ
  | [], _, _, _ => fun _ => 1
  | A :: As, ms, es, r =>
    let p := finProdFinEquiv.symm r
    G.parEff (As := [A]) (Bs := As)
      (es ⟨0, Nat.zero_lt_succ _⟩ p.1)
      (G.localProductMeas As (fun i => ms i.succ) (fun i => es i.succ) p.2)

/-- Local product measurement on the empty composite system is constantly `1`. -/
theorem localProductMeas_nil (G : GPT) (ms : Fin ([] : List G.Sys).length → ℕ)
    (es : (i : Fin ([] : List G.Sys).length) → Fin (ms i) → Fin (G.dim [([].get i)]) → ℝ)
    (r : Fin (G.localProductCard [] ms)) (x : Fin (G.dim [])) :
    G.localProductMeas [] ms es r x = 1 := rfl

/-- **Definition 2 (Tomographic locality for states, `main.tex:92-94`)**: the state of every
composite system is uniquely specified by the statistics of local measurements performed on
each component system (forming allowed closed circuits). -/
@[expose] def SatisfiesStateTomographicLocality (G : GPT) : Prop :=
  ∀ (As : List G.Sys) (s₁ s₂ : Fin (G.dim As) → ℝ),
    s₁ ∈ G.States As → s₂ ∈ G.States As →
    (∀ (ms : Fin As.length → ℕ)
      (es : (i : Fin As.length) → Fin (ms i) → Fin (G.dim [As.get i]) → ℝ),
      (∀ (i : Fin As.length), es i ∈ G.Measurements [As.get i] (ms i)) →
      let M := G.localProductMeas As ms es
      G.AllowedCircuit (ClosedCircuit.ofStateMeas As s₁ M) →
      G.AllowedCircuit (ClosedCircuit.ofStateMeas As s₂ M) →
      ∀ r, dotProduct (M r) s₁ = dotProduct (M r) s₂) →
    s₁ = s₂

/-- **Definition 3 (Tomographic locality for transformations, `main.tex:96-98`)**: every
transformation is uniquely characterised by local process tomography, i.e. by inputting
local states and performing local measurements on each component system. -/
@[expose] def SatisfiesTransfTomographicLocality (G : GPT) : Prop :=
  ∀ (As Bs : List G.Sys) (T₁ T₂ : Matrix (Fin (G.dim Bs)) (Fin (G.dim As)) ℝ),
    T₁ ∈ G.Transfs As Bs → T₂ ∈ G.Transfs As Bs →
    (∀ (ss : (i : Fin As.length) → Fin (G.dim [As.get i]) → ℝ)
      (ms : Fin Bs.length → ℕ)
      (es : (j : Fin Bs.length) → Fin (ms j) → Fin (G.dim [Bs.get j]) → ℝ),
      (∀ (i : Fin As.length), ss i ∈ G.States [As.get i]) →
      (∀ (j : Fin Bs.length), es j ∈ G.Measurements [Bs.get j] (ms j)) →
      let s := G.localProductState As ss
      let M := G.localProductMeas Bs ms es
      G.AllowedCircuit (ClosedCircuit.ofStateTransfMeas As Bs s T₁ M) →
      G.AllowedCircuit (ClosedCircuit.ofStateTransfMeas As Bs s T₂ M) →
      ∀ r, dotProduct (M r) (T₁.mulVec s) = dotProduct (M r) (T₂.mulVec s)) →
    T₁ = T₂

/-! #### Definition 4: `n`-local tomography (`main.tex:104-106`) -/

/-- A partition of a list of systems into blocks each of size at most `n`. -/
@[expose] def IsNLocalBlocks (G : GPT) (n : ℕ) (blocks : List (List G.Sys)) : Prop :=
  ∀ B ∈ blocks, B.length ≤ n

/-- Parallel product of block effects along a list of subsystem blocks. -/
@[expose] def blockProductEff (G : GPT) :
    (blocks : List (List G.Sys)) →
    ((i : Fin blocks.length) → Fin (G.dim (blocks.get i)) → ℝ) →
    (Fin (G.dim blocks.flatten) → ℝ)
  | [], _ => fun _ => 1
  | B :: Bs, es =>
    G.parEff (As := B) (Bs := Bs.flatten) (es ⟨0, Nat.zero_lt_succ _⟩)
      (G.blockProductEff Bs fun i => es i.succ)

/-- Number of joint outcomes of a product of block measurements along `blocks`. -/
@[expose] def blockProductCard (G : GPT) :
    (blocks : List (List G.Sys)) → (Fin blocks.length → ℕ) → ℕ
  | [], _ => 1
  | _ :: Bs, ms => ms ⟨0, Nat.zero_lt_succ _⟩ * G.blockProductCard Bs (fun i => ms i.succ)

/-- Parallel product of block measurements along a list of subsystem blocks, canonically
indexed by `Fin (G.blockProductCard blocks ms)` via `finProdFinEquiv`. -/
@[expose] def blockProductMeas (G : GPT) :
    (blocks : List (List G.Sys)) → (ms : Fin blocks.length → ℕ) →
    ((i : Fin blocks.length) → Fin (ms i) → Fin (G.dim (blocks.get i)) → ℝ) →
    Fin (G.blockProductCard blocks ms) → Fin (G.dim blocks.flatten) → ℝ
  | [], _, _, _ => fun _ => 1
  | B :: Bs, ms, es, r =>
    let p := finProdFinEquiv.symm r
    G.parEff (As := B) (Bs := Bs.flatten)
      (es ⟨0, Nat.zero_lt_succ _⟩ p.1)
      (G.blockProductMeas Bs (fun i => ms i.succ) (fun i => es i.succ) p.2)

/-- Block product measurement on the empty block list is constantly `1`. -/
theorem blockProductMeas_nil (G : GPT) (ms : Fin ([] : List (List G.Sys)).length → ℕ)
    (es : (i : Fin ([] : List (List G.Sys)).length) →
      Fin (ms i) → Fin (G.dim (([] : List (List G.Sys)).get i)) → ℝ)
    (r : Fin (G.blockProductCard [] ms)) (x : Fin (G.dim [])) :
    G.blockProductMeas [] ms es r x = 1 := rfl

/-- Recursive decomposition of `blockProductMeas` on a non-empty block list `B :: Bs`. -/
theorem blockProductMeas_cons (G : GPT) (B : List G.Sys) (Bs : List (List G.Sys))
    (ms : Fin (B :: Bs).length → ℕ)
    (es : (i : Fin (B :: Bs).length) → Fin (ms i) → Fin (G.dim ((B :: Bs).get i)) → ℝ)
    (r : Fin (G.blockProductCard (B :: Bs) ms)) :
    G.blockProductMeas (B :: Bs) ms es r =
      G.parEff (As := B) (Bs := Bs.flatten)
        (es ⟨0, Nat.zero_lt_succ _⟩ (finProdFinEquiv.symm r).1)
        (G.blockProductMeas Bs (fun i => ms i.succ) (fun i => es i.succ)
          (finProdFinEquiv.symm r).2) := rfl

/-- **Definition 4 (`n`-local tomography for states, `main.tex:104-106`)**: a theory is
`n`-locally tomographic if every composite state is uniquely specified by the statistics of
measurements formed by partitioning the subsystems into blocks of size at most `n`
(after an arbitrary subsystem permutation) and performing allowed measurements on each
block (`hardy2012limited`). -/
@[expose] def SatisfiesNLocalTomography (G : GPT) (n : ℕ) : Prop :=
  ∀ (As : List G.Sys) (s₁ s₂ : Fin (G.dim As) → ℝ),
    s₁ ∈ G.States As → s₂ ∈ G.States As →
    (∀ (σ : Equiv.Perm (Fin As.length))
      (blocks : List (List G.Sys))
      (hflat : blocks.flatten = List.ofFn fun i => As.get (σ i)),
      G.IsNLocalBlocks n blocks →
      ∀ (ms : Fin blocks.length → ℕ)
      (es : (i : Fin blocks.length) → Fin (ms i) → Fin (G.dim (blocks.get i)) → ℝ),
      (∀ (i : Fin blocks.length), es i ∈ G.Measurements (blocks.get i) (ms i)) →
      let M : Fin (G.blockProductCard blocks ms) → Fin (G.dim As) → ℝ :=
        fun r => G.permEff σ (hflat ▸ G.blockProductMeas blocks ms es r)
      G.AllowedCircuit (ClosedCircuit.ofStateMeas As s₁ M) →
      G.AllowedCircuit (ClosedCircuit.ofStateMeas As s₂ M) →
      ∀ r, dotProduct (M r) s₁ = dotProduct (M r) s₂) →
    s₁ = s₂

/-- Monotonicity of `n`-local tomography: any `m`-locally tomographic theory is `n`-locally
tomographic for all `m ≤ n`. -/
theorem SatisfiesNLocalTomography.mono {G : GPT} {m n : ℕ} (hmn : m ≤ n)
    (hm : G.SatisfiesNLocalTomography m) : G.SatisfiesNLocalTomography n := by
  intro As s₁ s₂ hs₁ hs₂ hstats
  refine hm As s₁ s₂ hs₁ hs₂ fun σ blocks hflat hblocks ms es hes hA₁ hA₂ r => ?_
  exact hstats σ blocks hflat (fun B hB => (hblocks B hB).trans hmn) ms es hes hA₁ hA₂ r

/-- Flattening singleton blocks recovers the original list. -/
theorem flatten_map_singleton {α : Type*} : ∀ l : List α, (l.map fun a => [a]).flatten = l
  | [] => rfl
  | a :: l => by simp [flatten_map_singleton l]

private theorem blockProductCard_map_singleton (G : GPT) (As : List G.Sys)
    (ms : Fin As.length → ℕ) :
    G.blockProductCard (As.map fun A => [A])
      (fun i => ms (i.cast (List.length_map _))) = G.localProductCard As ms := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    change ms ⟨0, Nat.zero_lt_succ _⟩ *
        G.blockProductCard (As.map fun x => [x])
          (fun i => ms (i.cast (List.length_map _)).succ) =
      ms ⟨0, Nat.zero_lt_succ _⟩ * G.localProductCard As (fun i => ms i.succ)
    exact congrArg _ (ih (fun i => ms i.succ))

private theorem eqRec_parEff_right (G : GPT) (A : G.Sys) {Bs Bs' : List G.Sys} (h : Bs = Bs')
    (e₁ : Fin (G.dim [A]) → ℝ) (e₂ : Fin (G.dim Bs) → ℝ) :
    (congrArg (fun l => [A] ++ l) h) ▸ G.parEff (As := [A]) (Bs := Bs) e₁ e₂ =
      G.parEff (As := [A]) (Bs := Bs') e₁ (h ▸ e₂) := by
  subst h
  rfl

private theorem eqRec_fin_apply {α : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (f : Fin n₁ → α) (k : Fin n₂) :
    (h ▸ f) k = f (k.cast h.symm) := by
  subst h
  rfl

private theorem finProdFinEquiv_symm_cast_right {m n₁ n₂ : ℕ} (h : n₁ = n₂)
    (r : Fin (m * n₁)) :
    finProdFinEquiv.symm (r.cast (congrArg (m * ·) h)) =
      ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm r).2.cast h) := by
  subst h
  rfl

private theorem eqRec_mem_measurements (G : GPT) {As Bs : List G.Sys} (h : As = Bs) {m : ℕ}
    {e : Fin m → Fin (G.dim As) → ℝ} (he : e ∈ G.Measurements As m) :
    (fun q => h ▸ e q) ∈ G.Measurements Bs m := by
  subst h
  exact he

private theorem allowedCircuit_ofStateMeas_eqRec (G : GPT) (As : List G.Sys)
    (s : Fin (G.dim As) → ℝ) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (M : Fin m₁ → Fin (G.dim As) → ℝ)
    (hA : G.AllowedCircuit (ClosedCircuit.ofStateMeas As s M)) :
    G.AllowedCircuit (ClosedCircuit.ofStateMeas As s (h ▸ M)) := by
  subst h
  exact hA

private theorem blockProductMeas_map_singleton (G : GPT) (As : List G.Sys)
    (ms : Fin As.length → ℕ)
    (es : (i : Fin As.length) → Fin (ms i) → Fin (G.dim [As.get i]) → ℝ) :
    ∀ r : Fin (G.localProductCard As ms),
      (flatten_map_singleton As) ▸
        G.blockProductMeas (As.map fun A => [A])
          (fun i => ms (i.cast (List.length_map _)))
          (fun i q => (show [As.get (i.cast (List.length_map _))] =
              (As.map fun A => [A]).get i by simp) ▸ es (i.cast (List.length_map _)) q)
          (r.cast (G.blockProductCard_map_singleton As ms).symm) =
      G.localProductMeas As ms es r := by
  induction As with
  | nil =>
    intro r
    rfl
  | cons A As ih =>
    intro r
    have hflat_tail : (As.map fun x => [x]).flatten = As := flatten_map_singleton As
    have hcard_tail := G.blockProductCard_map_singleton As (fun i => ms i.succ)
    have hp := finProdFinEquiv_symm_cast_right (m := ms ⟨0, Nat.zero_lt_succ _⟩)
      hcard_tail.symm r
    have hih := ih (fun i => ms i.succ) (fun i => es i.succ) (finProdFinEquiv.symm r).2
    have hpar := G.eqRec_parEff_right A hflat_tail
      (es ⟨0, Nat.zero_lt_succ _⟩ (finProdFinEquiv.symm r).1)
      (G.blockProductMeas (As.map fun x => [x])
        (fun i => ms (i.cast (List.length_map _)).succ)
        (fun i q => (show [As.get (i.cast (List.length_map _))] =
            (As.map fun x => [x]).get i by simp) ▸ es (i.cast (List.length_map _)).succ q)
        ((finProdFinEquiv.symm r).2.cast hcard_tail.symm))
    rw [hih] at hpar
    have hcongr : flatten_map_singleton (A :: As) = congrArg (fun l => [A] ++ l) hflat_tail :=
      Subsingleton.elim _ _
    rw [hcongr]
    change (congrArg (fun l => [A] ++ l) hflat_tail) ▸
        G.parEff (As := [A]) (Bs := (As.map fun x => [x]).flatten)
          (es ⟨0, Nat.zero_lt_succ _⟩
            (finProdFinEquiv.symm
              (r.cast (congrArg (ms ⟨0, Nat.zero_lt_succ _⟩ * ·) hcard_tail.symm))).1)
          (G.blockProductMeas (As.map fun x => [x])
            (fun i => ms (i.cast (List.length_map _)).succ)
            (fun i q => (show [As.get (i.cast (List.length_map _))] =
                (As.map fun x => [x]).get i by simp) ▸ es (i.cast (List.length_map _)).succ q)
            (finProdFinEquiv.symm
              (r.cast (congrArg (ms ⟨0, Nat.zero_lt_succ _⟩ * ·) hcard_tail.symm))).2) =
      G.parEff (As := [A]) (Bs := As)
        (es ⟨0, Nat.zero_lt_succ _⟩ (finProdFinEquiv.symm r).1)
        (G.localProductMeas As (fun i => ms i.succ) (fun i => es i.succ)
          (finProdFinEquiv.symm r).2)
    rw [hp]
    exact hpar

/-- A theory satisfying tomographic locality for states (`Definition 2`) automatically satisfies
`1`-local tomography (`Definition 4`) whenever the identity permutation acts trivially on
effects. -/
theorem satisfiesNLocalTomography_one_of_stateTomographicLocality
    (G : GPT)
    (hperm_id : ∀ (As : List G.Sys)
      (h : (As.map fun A => [A]).flatten = List.ofFn fun i => As.get ((Equiv.refl _) i))
      (e : Fin (G.dim (As.map fun A => [A]).flatten) → ℝ),
      G.permEff (Equiv.refl (Fin As.length)) (h ▸ e) =
        (flatten_map_singleton As) ▸ e)
    (hloc : G.SatisfiesStateTomographicLocality) :
    G.SatisfiesNLocalTomography 1 := by
  intro As s₁ s₂ hs₁ hs₂ hstats
  refine hloc As s₁ s₂ hs₁ hs₂ fun ms es hes hA₁ hA₂ r => ?_
  let blocks : List (List G.Sys) := As.map fun A => [A]
  have hlen : blocks.length = As.length := List.length_map _
  have hflat : blocks.flatten = List.ofFn fun i => As.get ((Equiv.refl (Fin As.length)) i) := by
    simp [blocks, flatten_map_singleton]
  have hblocks : G.IsNLocalBlocks 1 blocks := by
    intro B hB
    rcases List.mem_map.mp hB with ⟨A, _, rfl⟩
    simp
  let ms' : Fin blocks.length → ℕ := fun i => ms (i.cast hlen)
  let es' : (i : Fin blocks.length) → Fin (ms' i) → Fin (G.dim (blocks.get i)) → ℝ := fun i q =>
    (show [As.get (i.cast hlen)] = blocks.get i by simp [blocks]) ▸ es (i.cast hlen) q
  have hes' : ∀ i, es' i ∈ G.Measurements (blocks.get i) (ms' i) := fun i =>
    G.eqRec_mem_measurements (show [As.get (i.cast hlen)] = blocks.get i by simp [blocks])
      (hes (i.cast hlen))
  have hcard : G.blockProductCard blocks ms' = G.localProductCard As ms :=
    G.blockProductCard_map_singleton As ms
  have hMeq : ∀ k : Fin (G.localProductCard As ms),
      G.permEff (Equiv.refl (Fin As.length))
        (hflat ▸ G.blockProductMeas blocks ms' es' (k.cast hcard.symm)) =
      G.localProductMeas As ms es k := fun k => by
    rw [hperm_id As hflat]
    exact G.blockProductMeas_map_singleton As ms es k
  have hMfun : (fun k : Fin (G.blockProductCard blocks ms') =>
      G.permEff (Equiv.refl (Fin As.length)) (hflat ▸ G.blockProductMeas blocks ms' es' k)) =
      hcard.symm ▸ G.localProductMeas As ms es := by
    funext k
    have hk : k = (k.cast hcard).cast hcard.symm := rfl
    rw [hk, hMeq (k.cast hcard), eqRec_fin_apply]
    rfl
  have hA₁' : G.AllowedCircuit (ClosedCircuit.ofStateMeas As s₁
      (fun k => G.permEff (Equiv.refl (Fin As.length))
        (hflat ▸ G.blockProductMeas blocks ms' es' k))) := by
    rw [hMfun]
    exact G.allowedCircuit_ofStateMeas_eqRec As s₁ hcard.symm _ hA₁
  have hA₂' : G.AllowedCircuit (ClosedCircuit.ofStateMeas As s₂
      (fun k => G.permEff (Equiv.refl (Fin As.length))
        (hflat ▸ G.blockProductMeas blocks ms' es' k))) := by
    rw [hMfun]
    exact G.allowedCircuit_ofStateMeas_eqRec As s₂ hcard.symm _ hA₂
  have hres := hstats (Equiv.refl (Fin As.length)) blocks hflat hblocks ms' es' hes'
    hA₁' hA₂' (r.cast hcard.symm)
  dsimp only at hres
  rwa [hMeq r] at hres

end GPT

/-! ### Free GPTs (`main.tex:272`) -/

/-- A **free** generalised probabilistic theory (`main.tex:272`): devices are closed under
sequential and parallel composition and every closed circuit built from instruments in the
theory is operationally allowed. -/
structure FreeGPT extends GPT where
  /-- Every well-typed closed circuit whose layers are instruments of the theory is allowed. -/
  all_circuits_allowed : ∀ (C : ClosedCircuit dim),
    (∀ t : Fin C.len, C.layerMat t ∈ Instruments (C.wires t.castSucc) (C.wires t.succ)
      (C.outcomes t)) →
    C ∈ AllowedCircuits

/-! ### Combinatorial scaling for `n`-local tomography (Eq. 3.1, `main.tex:191-193`) -/

/-- Sharp factorial form of Eq. (`\ref{increasing measurement statistics}`, `main.tex:191-193`):
`n! * (k * Nat.choose N n) ≤ k * N ^ n`. -/
theorem factorial_mul_nLocal_measurement_count_le (k N n : ℕ) :
    Nat.factorial n * (k * Nat.choose N n) ≤ k * N ^ n := by
  have h : Nat.factorial n * Nat.choose N n ≤ N ^ n := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N n
  calc
    Nat.factorial n * (k * Nat.choose N n)
      = k * (Nat.factorial n * Nat.choose N n) := by ring
    _ ≤ k * N ^ n := Nat.mul_le_mul_left k h

/-- **Equation (`\ref{increasing measurement statistics}`, `main.tex:191-193`)**:
For a fixed constant `n`, the number `k * Nat.choose N n` of `n`-local fiducial
measurements on an `N`-system composite grows at most polynomially as `k * N ^ n`. -/
theorem nLocal_measurement_count_le (k N n : ℕ) :
    k * Nat.choose N n ≤ k * N ^ n := by
  have hpos : 1 ≤ Nat.factorial n := Nat.factorial_pos n
  have h1 : k * Nat.choose N n ≤ Nat.factorial n * (k * Nat.choose N n) :=
    Nat.le_mul_of_pos_left _ hpos
  exact h1.trans (factorial_mul_nLocal_measurement_count_le k N n)

/-! ### Euclidean `2`-norm bound for fiducial probability vectors (`main.tex:264`, Footnote 15) -/

/-- **Euclidean `2`-norm bound (`main.tex:264`, Footnote 15)**: every finite probability vector
(nonnegative entries summing to at most `1`, such as the fiducial-measurement representation
of a state in a GPT) has squared Euclidean norm at most `1`, bounded by the deterministic
corner state `(1, 0, ..., 0)` which majorizes all probability vectors. -/
theorem euclideanNorm_sq_le_one_of_probVec {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hnonneg : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i ≤ 1) :
    ∑ i, (p i) ^ 2 ≤ 1 := by
  have hle : ∀ i, p i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)).trans hsum
  calc
    ∑ i, (p i) ^ 2 ≤ ∑ i, p i := by
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [hnonneg i, hle i]
    _ ≤ 1 := hsum

/-- Square-root form of the Euclidean `2`-norm bound (`main.tex:264`). -/
theorem euclideanNorm_le_one_of_probVec {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hnonneg : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i ≤ 1) :
    Real.sqrt (∑ i, (p i) ^ 2) ≤ 1 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (euclideanNorm_sq_le_one_of_probVec p hnonneg hsum)

end Papers.arxiv_2108_11454
