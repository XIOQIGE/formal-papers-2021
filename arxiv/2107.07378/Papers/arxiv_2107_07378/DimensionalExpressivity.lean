module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Funcke, Tobias Hartung, Karl Jansen,
   Stefan Kühn, Manuel Schneider, Paolo Stornati, "Best-approximation error for parametric
   quantum circuits", arXiv:2107.07378, https://arxiv.org/abs/2107.07378, DOI:
   https://doi.org/10.1109/ICWS53863.2021.00096. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import Papers.arxiv_2107_07378.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Dimensional Expressivity Analysis (Section 2)

Formalization of Section 2 (``) of `arXiv:2107.07378`
(`main.tex`, lines 135–164).

## Main results

- `deaGramMatrix_isUnit_iff_linearIndependent`, `deaGramMatrix_snoc_isUnit_iff`: invertibility
  of the real Gram matrix `S_{k+1}` (Eq. (1)) iff real linear independence / non-redundancy.
- `RotationCircuit.hasDerivAt_coord`, `RotationCircuit.deaGramMatrix_deriv_eq`: partial
  derivative `∂_{θ_n} C(θ) = -(i/2) γ_n` and `Re ⟨∂_m C, ∂_n C⟩ = (1/4) Re ⟨γ_m, γ_n⟩` (Eq. (2)).
- `hadamardTestState_eq`, `hadamardTest_ancilla_zero_prob`: Hadamard-test ancilla circuit state
  (Eq. (3)) and measurement probability `(1 + Re ⟨γ_m, γ_n⟩) / 2` (Eq. (4)).
-/

public section

namespace Papers.arxiv_2107_07378

open scoped ComplexConjugate Matrix RealInnerProductSpace
open Cslib.Quantum Matrix

/-! ### Section 2: Real Gram Matrix Invertibility Criterion (Eq. (1)) -/

section DeaGram

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Section 2, Eq. (1): the real Gram matrix `S_{m,n} = Re ⟨v_m, v_n⟩` has nonzero determinant
iff the vectors `v` are `ℝ`-linearly independent. -/
theorem deaGramMatrix_det_ne_zero_iff_linearIndependent (v : ι → H) :
    (deaGramMatrix v).det ≠ 0 ↔ LinearIndependent ℝ v := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  rw [deaGramMatrix_eq_gram]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent

/-- Section 2, Eq. (1): the real Gram matrix `S_{m,n} = Re ⟨v_m, v_n⟩` is invertible iff the
vectors `v` are `ℝ`-linearly independent. -/
theorem deaGramMatrix_isUnit_iff_linearIndependent (v : ι → H) :
    IsUnit (deaGramMatrix v) ↔ LinearIndependent ℝ v := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    deaGramMatrix_det_ne_zero_iff_linearIndependent]

/-- Section 2, inductive redundancy check (lines 140–144): given `ℝ`-linearly independent tangent
vectors `v_1, …, v_k`, the extended `(k+1) × (k+1)` Gram matrix `S_{k+1}` is invertible iff the
new tangent vector `w` is not an `ℝ`-linear combination of `v_1, …, v_k`. -/
theorem deaGramMatrix_snoc_isUnit_iff {k : ℕ} {v : Fin k → H} (hv : LinearIndependent ℝ v)
    (w : H) :
    IsUnit (deaGramMatrix (Fin.snoc (α := fun _ ↦ H) v w)) ↔
      w ∉ Submodule.span ℝ (Set.range v) := by
  rw [deaGramMatrix_isUnit_iff_linearIndependent]
  constructor
  · intro hli hw
    rw [Fintype.linearIndependent_iff] at hli
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨c, hc⟩
    let g : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) c (-1)
    have hsum : ∑ i : Fin (k + 1), g i • Fin.snoc (α := fun _ ↦ H) v w i = 0 := by
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin k,
          g i.castSucc • Fin.snoc (α := fun _ ↦ H) v w i.castSucc = c i • v i := fun i ↦ by
        simp [g]
      simp_rw [hcast]
      have hlast : g (Fin.last k) • Fin.snoc (α := fun _ ↦ H) v w (Fin.last k) = -w := by
        simp [g]
      rw [hlast, hc, add_neg_cancel]
    have hzero := hli g hsum (Fin.last k)
    simp [g] at hzero
  · intro hw
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast_zero : g (Fin.last k) = 0 := by
      by_contra hne
      have hmem : w ∈ Submodule.span ℝ (Set.range v) := by
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun i ↦ -(g (Fin.last k))⁻¹ * g i.castSucc, ?_⟩
        have h1 : g (Fin.last k) • w = -(∑ i : Fin k, g i.castSucc • v i) := by
          have h2 : (∑ i : Fin k, g i.castSucc • v i) + g (Fin.last k) • w = 0 := by
            simpa using hsum
          exact eq_neg_of_add_eq_zero_right h2
        calc ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) • v i
            = (-(g (Fin.last k))⁻¹) • ∑ i : Fin k, g i.castSucc • v i := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [smul_smul]
          _ = (g (Fin.last k))⁻¹ • (-(∑ i : Fin k, g i.castSucc • v i)) := by
              rw [neg_smul, smul_neg]
          _ = (g (Fin.last k))⁻¹ • (g (Fin.last k) • w) := by rw [h1]
          _ = w := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      exact hw hmem
    intro i
    refine Fin.lastCases hlast_zero (fun j ↦ ?_) i
    rw [Fintype.linearIndependent_iff] at hv
    have hsum' : ∑ j : Fin k, g j.castSucc • v j = 0 := by
      simpa [hlast_zero] using hsum
    exact hv (fun j ↦ g j.castSucc) hsum' j

end DeaGram

/-! ### Section 2: Rotation-Gate Circuits, Derivatives (Eq. (2)), and Hadamard Test -/

/-- A parametric quantum circuit on `Q` qubits with `N` rotation gates
`R_{G_n}(θ_n) = exp(-i (θ_n / 2) G_n)` applied sequentially to an initial state `init`
(Section 2, lines 146–150). -/
structure RotationCircuit (Q N : ℕ) where
  /-- Hermitian generator matrix `G_n` for the `n`-th rotation gate. -/
  gen : Fin N → Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ
  /-- Each generator is Hermitian, ensuring `R_{G_n}(θ_n)` is unitary. -/
  isHermitian_gen : ∀ n, (gen n).IsHermitian
  /-- Initial `Q`-qubit state `|init⟩`. -/
  init : Qubits Q

namespace RotationCircuit

/-- Apply rotation gates `R_{G_0}(θ_0), …, R_{G_{k-1}}(θ_{k-1})` in order (`0` applied first,
`k-1` applied last) to an initial state `ψ`. -/
noncomputable def evalPrefix {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ) :
    ∀ k : ℕ, k ≤ N → Qubits Q
  | 0, _ => c.init
  | k + 1, hk =>
    unitaryEquiv (rotGate (c.isHermitian_gen ⟨k, hk⟩) (θ ⟨k, hk⟩))
      (c.evalPrefix θ k (Nat.le_of_succ_le hk))

/-- Evaluate the parametric circuit `C(θ) = R_{G_{N-1}}(θ_{N-1}) ⋯ R_{G_0}(θ_0) |init⟩`. -/
noncomputable def eval {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ) : Qubits Q :=
  c.evalPrefix θ N le_rfl

/-- Suffix unitary operator applying gates `m, m+1, …, k-1` (from index `m` up to `k-1`). -/
noncomputable def suffixUnitary {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ)
    (m : ℕ) : ∀ k : ℕ, k ≤ N → unitaryGroup (Fin Q → Bool) ℂ
  | 0, _ => 1
  | k + 1, hk =>
    if m ≤ k then
      rotGate (c.isHermitian_gen ⟨k, hk⟩) (θ ⟨k, hk⟩) *
        c.suffixUnitary θ m k (Nat.le_of_succ_le hk)
    else
      1

/-- State `γ_n(θ)` obtained by inserting the generator gate `G_n` immediately after
`R_{G_n}(θ_n)` in the circuit (Section 2, line 146). -/
noncomputable def insertedGateState {Q N : ℕ} (c : RotationCircuit Q N)
    (θ : Fin N → ℝ) (n : Fin N) : Qubits Q :=
  unitaryEquiv (c.suffixUnitary θ (n.1 + 1) N le_rfl)
    (matToCLM (c.gen n)
      (unitaryEquiv (rotGate (c.isHermitian_gen n) (θ n))
        (c.evalPrefix θ n.1 (Nat.le_of_lt n.2))))

@[simp]
theorem evalPrefix_zero {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ) (h : 0 ≤ N) :
    c.evalPrefix θ 0 h = c.init := by
  rfl

@[simp]
theorem evalPrefix_succ {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ) (k : ℕ)
    (hk : k + 1 ≤ N) :
    c.evalPrefix θ (k + 1) hk =
      unitaryEquiv (rotGate (c.isHermitian_gen ⟨k, hk⟩) (θ ⟨k, hk⟩))
        (c.evalPrefix θ k (Nat.le_of_succ_le hk)) := by
  rfl

@[simp]
theorem suffixUnitary_zero {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ) (m : ℕ)
    (h : 0 ≤ N) :
    c.suffixUnitary θ m 0 h = 1 := by
  rfl

@[simp]
theorem suffixUnitary_succ {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ) (m k : ℕ)
    (hk : k + 1 ≤ N) :
    c.suffixUnitary θ m (k + 1) hk =
      if m ≤ k then
        rotGate (c.isHermitian_gen ⟨k, hk⟩) (θ ⟨k, hk⟩) *
          c.suffixUnitary θ m k (Nat.le_of_succ_le hk)
      else 1 := by
  rfl

theorem insertedGateState_eq {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ) (n : Fin N) :
    c.insertedGateState θ n =
      unitaryEquiv (c.suffixUnitary θ (n.1 + 1) N le_rfl)
        (matToCLM (c.gen n)
          (unitaryEquiv (rotGate (c.isHermitian_gen n) (θ n))
            (c.evalPrefix θ n.1 (Nat.le_of_lt n.2)))) := by
  rfl

private theorem evalPrefix_eq_suffix {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ)
    (m : ℕ) (k : ℕ) (hmk : m ≤ k) (hk : k ≤ N) :
    c.evalPrefix θ k hk =
      unitaryEquiv (c.suffixUnitary θ m k hk) (c.evalPrefix θ m (le_trans hmk hk)) := by
  induction k with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmk
    subst hm0
    simp [suffixUnitary]
  | succ j ih =>
    by_cases hmj : m ≤ j
    · simp only [evalPrefix, suffixUnitary, hmj, ↓reduceIte, unitaryEquiv_mul]
      rw [ih hmj (Nat.le_of_succ_le hk)]
    · have hm : m = j + 1 := by omega
      subst hm
      have hnot : ¬ j + 1 ≤ j := by omega
      simp [suffixUnitary, hnot]

private theorem evalPrefix_update_of_le {Q N : ℕ} (c : RotationCircuit Q N)
    (θ : Fin N → ℝ) (n : Fin N) (t : ℝ) (k : ℕ) (hkn : k ≤ n.1) (hk : k ≤ N) :
    c.evalPrefix (Function.update θ n t) k hk = c.evalPrefix θ k hk := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have hjne : (⟨j, hk⟩ : Fin N) ≠ n := by
      intro h
      have : j = n.1 := congrArg Fin.val h
      omega
    simp only [evalPrefix, Function.update_of_ne hjne]
    rw [ih (by omega) (Nat.le_of_succ_le hk)]

private theorem suffixUnitary_update_of_gt {Q N : ℕ} (c : RotationCircuit Q N)
    (θ : Fin N → ℝ) (n : Fin N) (t : ℝ) (k : ℕ) (hk : k ≤ N) :
    c.suffixUnitary (Function.update θ n t) (n.1 + 1) k hk =
      c.suffixUnitary θ (n.1 + 1) k hk := by
  induction k with
  | zero => rfl
  | succ j ih =>
    by_cases hnj : n.1 + 1 ≤ j
    · have hjne : (⟨j, hk⟩ : Fin N) ≠ n := by
        intro h
        have : j = n.1 := congrArg Fin.val h
        omega
      simp only [suffixUnitary, hnj, ↓reduceIte, Function.update_of_ne hjne]
      rw [ih (Nat.le_of_succ_le hk)]
    · simp [suffixUnitary, hnj]

/-- Circuit evaluation preserves the norm of the initial state. -/
theorem norm_eval {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ) :
    ‖c.eval θ‖ = ‖c.init‖ := by
  have haux : ∀ k (hk : k ≤ N), ‖c.evalPrefix θ k hk‖ = ‖c.init‖ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ j ih =>
      intro hk
      simp only [evalPrefix, LinearIsometryEquiv.norm_map]
      exact ih (Nat.le_of_succ_le hk)
  exact haux N le_rfl

/-- If the `n`-th generator satisfies `G_n^2 = I`, then `‖γ_n(θ)‖ = ‖init‖`. -/
theorem norm_insertedGateState {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ) (n : Fin N)
    (hsq : c.gen n * c.gen n = 1) :
    ‖c.insertedGateState θ n‖ = ‖c.init‖ := by
  have hunit : c.gen n ∈ unitaryGroup (Fin Q → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change c.gen n * (c.gen n)ᴴ = 1
    rw [(c.isHermitian_gen n).eq, hsq]
  have hmat : ∀ ψ : Qubits Q, matToCLM (c.gen n) ψ = unitaryEquiv ⟨c.gen n, hunit⟩ ψ :=
    fun ψ ↦ matToCLM_eq_unitaryEquiv ⟨c.gen n, hunit⟩ ψ
  unfold insertedGateState
  rw [LinearIsometryEquiv.norm_map, hmat, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  have haux : ∀ k (hk : k ≤ N), ‖c.evalPrefix θ k hk‖ = ‖c.init‖ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ j ih =>
      intro hk
      simp only [evalPrefix, LinearIsometryEquiv.norm_map]
      exact ih (Nat.le_of_succ_le hk)
  exact haux n.1 (Nat.le_of_lt n.2)

/-- Section 2, line 146: the partial derivative of a rotation-gate circuit with respect to `θ_n`
is `∂_{θ_n} C(θ) = -(i/2) γ_n(θ)`. -/
theorem hasDerivAt_coord {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ) (n : Fin N) :
    HasDerivAt (fun t : ℝ ↦ c.eval (Function.update θ n t))
      ((-(Complex.I / 2)) • c.insertedGateState θ n) (θ n) := by
  let ψ_pre : Qubits Q := c.evalPrefix θ n.1 (Nat.le_of_lt n.2)
  let U_post : Qubits Q →L[ℝ] Qubits Q :=
    (unitaryEquiv (c.suffixUnitary θ (n.1 + 1) N le_rfl)).toContinuousLinearEquiv
      |>.toContinuousLinearMap.restrictScalars ℝ
  have hfun : (fun t : ℝ ↦ c.eval (Function.update θ n t)) =
      fun t : ℝ ↦ U_post (matToCLM (rotGateMat (c.gen n) t) ψ_pre) := by
    funext t
    unfold eval
    rw [evalPrefix_eq_suffix c (Function.update θ n t) (n.1 + 1) N (Nat.succ_le_of_lt n.2) le_rfl]
    rw [suffixUnitary_update_of_gt]
    simp only [evalPrefix]
    have hfin : (⟨n.1, Nat.succ_le_of_lt n.2⟩ : Fin N) = n := Fin.ext rfl
    rw [evalPrefix_update_of_le c θ n t n.1 le_rfl (Nat.le_of_lt n.2)]
    have hrot : unitaryEquiv (rotGate (c.isHermitian_gen ⟨n.1, Nat.succ_le_of_lt n.2⟩)
        (Function.update θ n t ⟨n.1, Nat.succ_le_of_lt n.2⟩)) ψ_pre =
        matToCLM (rotGateMat (c.gen n) t) ψ_pre := by
      rw [hfin, Function.update_self, ← matToCLM_eq_unitaryEquiv, coe_rotGate]
    rw [hrot]
    rfl
  rw [hfun]
  have hrot_deriv := hasDerivAt_rotGateMat_apply (c.gen n) ψ_pre (θ n)
  have hcomp := U_post.hasFDerivAt.comp_hasDerivAt (θ n) hrot_deriv
  have hder : U_post ((-(Complex.I / 2)) •
        matToCLM (c.gen n) (matToCLM (rotGateMat (c.gen n) (θ n)) ψ_pre)) =
      (-(Complex.I / 2)) • c.insertedGateState θ n := by
    unfold insertedGateState U_post
    have heq : matToCLM (rotGateMat (c.gen n) (θ n)) ψ_pre =
        unitaryEquiv (rotGate (c.isHermitian_gen n) (θ n)) ψ_pre := by
      rw [← matToCLM_eq_unitaryEquiv, coe_rotGate]
    rw [heq]
    exact map_smul (unitaryEquiv (c.suffixUnitary θ (n.1 + 1) N le_rfl))
      (-(Complex.I / 2)) _
  rw [hder] at hcomp
  exact hcomp

/-- Section 2, Eq. (2) (line 148):
`Re ⟨∂_{θ_m} C(θ), ∂_{θ_n} C(θ)⟩ = (1/4) Re ⟨γ_m(θ), γ_n(θ)⟩`. -/
theorem deaGramMatrix_deriv_eq {Q N : ℕ} (c : RotationCircuit Q N) (θ : Fin N → ℝ)
    (m n : Fin N) :
    deaGramMatrix (fun j ↦ (-(Complex.I / 2)) • c.insertedGateState θ j) m n =
      (1 / 4 : ℝ) * (inner ℂ (c.insertedGateState θ m) (c.insertedGateState θ n)).re := by
  rw [deaGramMatrix_apply, inner_smul_left, inner_smul_right]
  have hcoef : conj (-(Complex.I / 2)) * (-(Complex.I / 2)) = ((1 / 4 : ℝ) : ℂ) := by
    simp only [map_neg, map_div₀, Complex.conj_I, map_ofNat]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [neg_div, neg_neg, mul_neg, div_mul_div_comm, hI2]
    norm_num
  rw [← mul_assoc, hcoef, Complex.re_ofReal_mul]

end RotationCircuit

/-! ### Section 2: Ancilla Hadamard-Test Circuit (Eqs. (3)–(4), lines 152–163) -/

/-- Hadamard gate acting on the ancilla qubit of `Bool × (Fin Q → Bool)`. -/
noncomputable def ancillaHadamard (Q : ℕ) :
    EuclideanSpace ℂ (Bool × (Fin Q → Bool)) →ₗ[ℂ]
      EuclideanSpace ℂ (Bool × (Fin Q → Bool)) where
  toFun Ψ := WithLp.toLp 2 fun p ↦
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (Ψ.ofLp (false, p.2) + (if p.1 then -1 else 1) * Ψ.ofLp (true, p.2))
  map_add' Ψ Φ := by
    ext ⟨b, x⟩
    cases b <;> simp <;> ring
  map_smul' c Ψ := by
    ext ⟨b, x⟩
    cases b <;> simp <;> ring

/-- Pauli-`X` gate acting on the ancilla qubit of `Bool × (Fin Q → Bool)`. -/
noncomputable def ancillaX (Q : ℕ) :
    EuclideanSpace ℂ (Bool × (Fin Q → Bool)) →ₗ[ℂ]
      EuclideanSpace ℂ (Bool × (Fin Q → Bool)) where
  toFun Ψ := WithLp.toLp 2 fun p ↦ Ψ.ofLp (!p.1, p.2)
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl

/-- Controlled unitary `CU` conditioned on the ancilla qubit being `|1⟩`. -/
noncomputable def ancillaCtrlOne {Q : ℕ} (U : unitaryGroup (Fin Q → Bool) ℂ) :
    EuclideanSpace ℂ (Bool × (Fin Q → Bool)) →ₗ[ℂ]
      EuclideanSpace ℂ (Bool × (Fin Q → Bool)) where
  toFun Ψ := WithLp.toLp 2 fun p ↦
    if p.1 then
      (unitaryEquiv U (WithLp.toLp 2 fun x ↦ Ψ.ofLp (true, x))).ofLp p.2
    else
      Ψ.ofLp (false, p.2)
  map_add' Ψ Φ := by
    ext ⟨b, x⟩
    cases b
    · simp
    · simp only [↓reduceIte, PiLp.add_apply]
      have h : (WithLp.toLp 2 fun y ↦ Ψ.ofLp (true, y) + Φ.ofLp (true, y)) =
          (WithLp.toLp 2 fun y ↦ Ψ.ofLp (true, y)) + (WithLp.toLp 2 fun y ↦ Φ.ofLp (true, y)) := by
        ext y; rfl
      rw [h, map_add]
      rfl
  map_smul' c Ψ := by
    ext ⟨b, x⟩
    cases b
    · simp
    · simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      have h : (WithLp.toLp 2 fun y ↦ c * Ψ.ofLp (true, y)) =
          c • (WithLp.toLp 2 fun y ↦ Ψ.ofLp (true, y)) := by
        ext y; rfl
      rw [h, map_smul]
      rfl

/-- Controlled unitary `X_anc CU X_anc` conditioned on the ancilla qubit being `|0⟩`
(Section 2, line 152). -/
noncomputable def ancillaCtrlZero {Q : ℕ} (U : unitaryGroup (Fin Q → Bool) ℂ) :
    EuclideanSpace ℂ (Bool × (Fin Q → Bool)) →ₗ[ℂ]
      EuclideanSpace ℂ (Bool × (Fin Q → Bool)) :=
  (ancillaX Q).comp ((ancillaCtrlOne U).comp (ancillaX Q))

/-- Full Hadamard-test circuit state for measuring `Re ⟨U₀ ψ, U₁ ψ⟩`: initialize ancilla in `|0⟩`,
apply `H_anc`, then `X_anc C(U₀) X_anc`, then `C(U₁)`, then `H_anc` (Section 2, lines 152–163). -/
noncomputable def hadamardTestState {Q : ℕ} (U₀ U₁ : unitaryGroup (Fin Q → Bool) ℂ)
    (init : Qubits Q) : EuclideanSpace ℂ (Bool × (Fin Q → Bool)) :=
  ancillaHadamard Q
    (ancillaCtrlOne U₁
      (ancillaCtrlZero U₀
        (ancillaHadamard Q (prodState (ket false) init))))

/-- Section 2, Eq. (3) (line 154) and line 163: the Hadamard-test circuit produces
`(1/2) (|0⟩ ⊗ (|γ₀⟩ + |γ₁⟩) + |1⟩ ⊗ (|γ₀⟩ - |γ₁⟩))` where `|γ_j⟩ = U_j |init⟩`. -/
theorem hadamardTestState_eq {Q : ℕ} (U₀ U₁ : unitaryGroup (Fin Q → Bool) ℂ) (init : Qubits Q) :
    hadamardTestState U₀ U₁ init =
      (1 / 2 : ℂ) •
        (prodState (ket false) (unitaryEquiv U₀ init + unitaryEquiv U₁ init) +
          prodState (ket true) (unitaryEquiv U₀ init - unitaryEquiv U₁ init)) := by
  have hsqrt : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  have hstep1 : ancillaHadamard Q (prodState (ket false) init) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (prodState (ket false) init + prodState (ket true) init) := by
    ext ⟨b, x⟩
    cases b <;> simp [ancillaHadamard, prodState_apply, ket_apply]
  have hstep2 : ancillaCtrlZero U₀
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (prodState (ket false) init + prodState (ket true) init)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (prodState (ket false) (unitaryEquiv U₀ init) + prodState (ket true) init) := by
    ext ⟨b, x⟩
    cases b
    · have hinner : (WithLp.toLp 2 fun y ↦
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((prodState (ket false) init).ofLp (false, y) +
            (prodState (ket true) init).ofLp (false, y))) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • init := by
        ext y
        simp [prodState_apply, ket_apply]
      change (unitaryEquiv U₀ _).ofLp x = _
      have harg : (WithLp.toLp 2 fun y ↦
          (ancillaX Q ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (prodState (ket false) init + prodState (ket true) init))).ofLp (true, y)) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • init := by
        ext y
        simp [ancillaX, prodState_apply, ket_apply]
      rw [harg, map_smul]
      simp [prodState_apply, ket_apply]
    · simp [ancillaCtrlZero, ancillaX, ancillaCtrlOne, prodState_apply, ket_apply]
  have hstep3 : ancillaCtrlOne U₁
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (prodState (ket false) (unitaryEquiv U₀ init) + prodState (ket true) init)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (prodState (ket false) (unitaryEquiv U₀ init) +
          prodState (ket true) (unitaryEquiv U₁ init)) := by
    ext ⟨b, x⟩
    cases b
    · simp [ancillaCtrlOne, prodState_apply, ket_apply]
    · change (unitaryEquiv U₁ _).ofLp x = _
      have harg : (WithLp.toLp 2 fun y ↦
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (prodState (ket false) (unitaryEquiv U₀ init) +
              prodState (ket true) init)).ofLp (true, y)) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • init := by
        ext y
        simp [prodState_apply, ket_apply]
      rw [harg, map_smul]
      simp [prodState_apply, ket_apply]
  unfold hadamardTestState
  rw [hstep1, hstep2, hstep3]
  ext ⟨b, x⟩
  cases b
  · simp only [ancillaHadamard, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, PiLp.add_apply,
      prodState_apply, ket_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, one_mul,
      zero_mul, add_zero, zero_add, smul_eq_mul]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv U₀ init).ofLp x +
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv U₁ init).ofLp x)
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            ((unitaryEquiv U₀ init).ofLp x + (unitaryEquiv U₁ init).ofLp x) := by ring
      _ = (1 / 2 : ℂ) * ((unitaryEquiv U₀ init).ofLp x + (unitaryEquiv U₁ init).ofLp x) := by
          rw [hsqrt]
  · simp only [ancillaHadamard, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, PiLp.add_apply,
      PiLp.sub_apply, prodState_apply, ket_apply, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, one_mul, zero_mul, add_zero, zero_add, smul_eq_mul]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv U₀ init).ofLp x +
              -1 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv U₁ init).ofLp x))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            ((unitaryEquiv U₀ init).ofLp x - (unitaryEquiv U₁ init).ofLp x) := by ring
      _ = (1 / 2 : ℂ) * ((unitaryEquiv U₀ init).ofLp x - (unitaryEquiv U₁ init).ofLp x) := by
          rw [hsqrt]

/-- Section 2, Eq. (4) (line 158) and line 163: measuring the ancilla qubit in `|0⟩` succeeds
with probability `(1 + Re ⟨U₀ init, U₁ init⟩) / 2` whenever `‖init‖ = 1`. -/
theorem hadamardTest_ancilla_zero_prob {Q : ℕ} (U₀ U₁ : unitaryGroup (Fin Q → Bool) ℂ)
    {init : Qubits Q} (hinit : ‖init‖ = 1) :
    measureProb (hadamardTestState U₀ U₁ init)
        (Finset.univ.filter fun p : Bool × (Fin Q → Bool) ↦ p.1 = false) =
      (1 + (inner ℂ (unitaryEquiv U₀ init) (unitaryEquiv U₁ init)).re) / 2 := by
  set γ₀ := unitaryEquiv U₀ init
  set γ₁ := unitaryEquiv U₁ init
  have hγ₀ : ‖γ₀‖ = 1 := by simp [γ₀, hinit]
  have hγ₁ : ‖γ₁‖ = 1 := by simp [γ₁, hinit]
  rw [hadamardTestState_eq, measureProb]
  have hsum :
      ∑ p ∈ Finset.univ.filter (fun p : Bool × (Fin Q → Bool) ↦ p.1 = false),
          ‖((1 / 2 : ℂ) • (prodState (ket false) (γ₀ + γ₁) +
            prodState (ket true) (γ₀ - γ₁))).ofLp p‖ ^ 2 =
        ‖(1 / 2 : ℂ) • (γ₀ + γ₁)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      have hb₁ : p₁.1 = false := by simpa using hp₁
      have hb₂ : p₂.1 = false := by simpa using hp₂
      exact Prod.ext (hb₁.trans hb₂.symm) h
    · intro x _
      exact ⟨(false, x), by simp, rfl⟩
    · intro p hp
      have hb : p.1 = false := by simpa using hp
      rcases p with ⟨b, x⟩
      subst hb
      have hval : ((1 / 2 : ℂ) • (prodState (ket false) (γ₀ + γ₁) +
            prodState (ket true) (γ₀ - γ₁))).ofLp (false, x) =
          ((1 / 2 : ℂ) • (γ₀ + γ₁)).ofLp x := by
        simp [prodState_apply, ket_apply]
        ring
      rw [hval]
  rw [hsum, norm_smul, mul_pow]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, norm_add_sq (𝕜 := ℂ), hγ₀, hγ₁]
  change (1 / 2 : ℝ) ^ 2 * (1 ^ 2 + 2 * (inner ℂ γ₀ γ₁).re + 1 ^ 2) =
    (1 + (inner ℂ γ₀ γ₁).re) / 2
  ring


end Papers.arxiv_2107_07378
