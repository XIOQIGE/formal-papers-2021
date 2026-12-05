module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbin Wang, Zhimin Wang, Runhong He,
   Guolong Cui, Shangshang Shi, Ruimin Shang, Jiayun Li, Yanan Li, Wendong Li, Zhiqiang Wei,
   Yongjian Gu, "Black-Box Quantum State Preparation with Inverse Coefficients",
   arXiv:2112.05937, https://arxiv.org/abs/2112.05937, DOI:
   https://doi.org/10.1088/1367-2630/ac93a8. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Primitives and Amplitude Amplification for `arXiv:2112.05937`

Reusable quantum circuit primitives, unitary register operations, single-qubit `R_y` rotations,
fixed-point threshold counting, and standard amplitude amplification (Brassard–Høyer–Mosca–Tapp)
supporting the formalization of Wang et al., *Black-Box Quantum State Preparation with Inverse
Coefficients* (`arXiv:2112.05937`).

All Hilbert spaces, computational basis states, measurements, circuits, and gates reuse the
canonical `Cslib.Quantum` and `Cslib.BitString` carriers (`CslibFrontier`).

## Main definitions

* `hadamardCircuit`: `m` parallel `Cslib.Quantum.Gate.hadamard` gates on `m` qubits.
* `hadamardUnitary`: the unitary `H^{\otimes m}` on `EuclideanSpace ℂ (Fin (2 ^ m))` obtained by
  conjugating `Circuit.eval (hadamardCircuit m)` with `Cslib.BitString.equivFin m`.
* `permUnitary`, `ctrlUnitary`, `tensorLeft`, `tensorRight`, `flagMarkUnitary`,
  `addEvalUnitary`: unitary register combinators built as `LinearIsometryEquiv`s on
  `EuclideanSpace ℂ`.
* `ryMatrix`, `ryUnitary`: single-qubit `Y`-rotation gate `R_y(θ)`.
* `reflectState`, `phaseFlip`, `ampAmpStep`: standard amplitude amplification operator
  `Q = -A S_0 A† S_χ = (2 |ψ⟩⟨ψ| - I) S_χ`.

## Main results

* `hadamardUnitary_ket_zero`: `H^{\otimes m} |0⟩ = 2^{-m/2} ∑_j |j⟩`.
* `hadamardUnitary_ket_apply_zero`: `⟨0| H^{\otimes m} |j⟩ = 2^{-m/2}` for all `j`.
* `card_filter_lt_mul_two_pow`: exact fixed-point counting `|{j < 2^m | j / 2^m < x}| = ⌈2^m x⌉`
  and `2^{-m}` approximation error bound.
* `ampAmpStep_iterate_eq`, `ampAmpStep_decomp`, `ampAmpStep_exact_half`,
  `ampAmp_rounds_bound`: exact closed-form amplitude amplification evolution and round bound.
-/

public section

namespace Papers.arxiv_2112_05937

open Cslib Cslib.Quantum Finset

/-! ### Parallel Hadamard Circuit `H^{\otimes m}` -/

/-- A single-wire embedding `Fin 1 ↪ Fin m` selecting qubit `i`. -/
def singleWireEmb {m : ℕ} (i : Fin m) : Fin 1 ↪ Fin m where
  toFun _ := i
  inj' a b _ := Subsingleton.elim a b

/-- The `m`-qubit circuit consisting of `m` parallel `Cslib.Quantum.Gate.hadamard` gates. -/
noncomputable def hadamardCircuit (m : ℕ) : Circuit m :=
  ((List.finRange m).map singleWireEmb).flatMap
    (Circuit.mapWires · [PlacedGate.mk 1 Gate.hadamard (Function.Embedding.refl _)])

private theorem hadamardCircuit_pairwise (m : ℕ) :
    ((List.finRange m).map singleWireEmb).Pairwise
      (fun e e' => ∀ a b, e a ≠ e' b) := by
  rw [List.pairwise_map]
  refine (List.nodup_finRange m).imp ?_
  intro i j hij _ _
  exact hij

/-- Matrix entry of `hadamardCircuit m`: `(y, x)` entry equals
`∏ i, (if y i && x i then -1 else 1) * (√2)⁻¹`. -/
theorem hadamardCircuit_matrix_apply (m : ℕ) (y x : Fin m → Bool) :
    (Circuit.matrix (hadamardCircuit m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) y x =
      ∏ i : Fin m, ((if y i && x i then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)) := by
  have hpw := hadamardCircuit_pairwise m
  rw [hadamardCircuit, Circuit.matrix_flatMap_mapWires _ _ hpw]
  have hcov : ∀ j : Fin m, (∀ e ∈ (List.finRange m).map singleWireEmb, ∀ a, e a ≠ j) →
      y j = x j := by
    intro j hj
    exact absurd rfl (hj (singleWireEmb j) (List.mem_map_of_mem (List.mem_finRange j)) 0)
  rw [ite_eq_left hcov, List.map_map]
  have hC : ∀ (i : Fin m),
      (Circuit.matrix [PlacedGate.mk 1 Gate.hadamard (Function.Embedding.refl _)] :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (y ∘ singleWireEmb i) (x ∘ singleWireEmb i) =
      (if y i && x i then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
    intro i
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply,
      Function.Embedding.refl_apply]
    have hvac : ∀ j : Fin 1, (¬∃ a : Fin 1, a = j) →
        (y ∘ singleWireEmb i) j = (x ∘ singleWireEmb i) j :=
      fun j hj => absurd ⟨j, rfl⟩ hj
    rw [ite_eq_left hvac]
    exact Gate.hadamard_apply (y ∘ singleWireEmb i) (x ∘ singleWireEmb i)
  have hlist :
      ((List.finRange m).map
        ((fun e : Fin 1 ↪ Fin m =>
          (Circuit.matrix [PlacedGate.mk 1 Gate.hadamard (Function.Embedding.refl _)] :
            Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ e) (x ∘ e)) ∘ singleWireEmb)).prod =
      ((List.finRange m).map
        (fun i : Fin m =>
          (if y i && x i then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ))).prod := by
    congr 1
    exact List.map_congr_left fun i _ => hC i
  rw [hlist, ← List.ofFn_eq_map]
  exact Fin.prod_ofFn (fun i : Fin m =>
    (if y i && x i then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ))

private theorem inv_sqrt_two_pow (m : ℕ) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m = (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  norm_cast
  rw [inv_pow]
  congr 1
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt (by positivity)]
  norm_cast

/-- Applying `hadamardCircuit m` to `|0⟩^{\otimes m}` gives the uniform superposition
`2^{-m/2} ∑_y |y⟩`. -/
theorem hadamardCircuit_eval_ket_zero_apply (m : ℕ) (y : Fin m → Bool) :
    (Circuit.eval (hadamardCircuit m) (ket (fun _ : Fin m => false))).ofLp y =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [Circuit.eval_ket_apply, hadamardCircuit_matrix_apply]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul, prod_const, card_univ,
    Fintype.card_fin]
  exact inv_sqrt_two_pow m

/-- The `|0⟩^{\otimes m}` amplitude of `H^{\otimes m} |x⟩` equals `2^{-m/2}` for every basis
bitstring `x`. -/
theorem hadamardCircuit_eval_ket_apply_zero (m : ℕ) (x : Fin m → Bool) :
    (Circuit.eval (hadamardCircuit m) (ket x)).ofLp (fun _ : Fin m => false) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [Circuit.eval_ket_apply, hadamardCircuit_matrix_apply]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, prod_const, card_univ,
    Fintype.card_fin]
  exact inv_sqrt_two_pow m

/-! ### Unitary Register Combinators -/

/-- The unitary operator on `EuclideanSpace ℂ ι` induced by a bijection `e : ι ≃ ι'`. -/
noncomputable def equivUnitary {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι' :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e

@[simp]
theorem equivUnitary_apply {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (ψ : EuclideanSpace ℂ ι) (y : ι') :
    (equivUnitary e ψ).ofLp y = ψ.ofLp (e.symm y) := by
  rfl

@[simp]
theorem equivUnitary_ket {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') (x : ι) :
    equivUnitary e (ket x) = ket (e x) := by
  ext y
  simp [equivUnitary_apply, ket_apply, e.symm_apply_eq]

@[simp]
theorem equivUnitary_symm {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') :
    (equivUnitary e).symm = equivUnitary e.symm := by
  ext ψ x
  have h : equivUnitary e (equivUnitary e.symm ψ) = ψ := by
    ext y
    simp [equivUnitary_apply]
  exact congrArg (fun v : EuclideanSpace ℂ ι => v.ofLp x)
    ((LinearIsometryEquiv.symm_apply_eq _).mpr h.symm)

/-- The permutation unitary `|x⟩ ↦ |σ x⟩` on `EuclideanSpace ℂ ι`. -/
noncomputable def permUnitary {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  equivUnitary σ

@[simp]
theorem permUnitary_apply {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (permUnitary σ ψ).ofLp y = ψ.ofLp (σ.symm y) := by
  rfl

@[simp]
theorem permUnitary_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (x : ι) :
    permUnitary σ (ket x) = ket (σ x) :=
  equivUnitary_ket σ x

@[simp]
theorem permUnitary_symm {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) :
    (permUnitary σ).symm = permUnitary σ.symm := by
  ext ψ y
  have h : permUnitary σ (permUnitary σ.symm ψ) = ψ := by
    ext x
    simp [permUnitary_apply]
  exact congrArg (fun v : EuclideanSpace ℂ ι => v.ofLp y)
    ((LinearIsometryEquiv.symm_apply_eq _).mpr h.symm)

/-- The `m`-qubit parallel Hadamard unitary `H^{\otimes m}` indexed by `Fin (2 ^ m)` via
`Cslib.BitString.equivFin m`. -/
noncomputable def hadamardUnitary (m : ℕ) :
    EuclideanSpace ℂ (Fin (2 ^ m)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ m)) :=
  (equivUnitary (BitString.equivFin m)).symm.trans
    ((Circuit.eval (hadamardCircuit m)).trans (equivUnitary (BitString.equivFin m)))

private theorem equivFin_false_eq_zero (m : ℕ) :
    BitString.equivFin m (fun _ : Fin m => false) = (0 : Fin (2 ^ m)) := by
  apply Fin.ext
  exact BitString.val_equivFin_false m

private theorem equivFin_symm_zero (m : ℕ) :
    (BitString.equivFin m).symm (0 : Fin (2 ^ m)) = (fun _ : Fin m => false) := by
  rw [Equiv.symm_apply_eq]
  exact (equivFin_false_eq_zero m).symm

/-- `H^{\otimes m} |0⟩` has uniform amplitude `2^{-m/2}` on every computational basis state
`j ∈ Fin (2 ^ m)`. -/
theorem hadamardUnitary_ket_zero_apply (m : ℕ) (j : Fin (2 ^ m)) :
    (hadamardUnitary m (ket (0 : Fin (2 ^ m)))).ofLp j =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  change (Circuit.eval (hadamardCircuit m)
    ((equivUnitary (BitString.equivFin m)).symm (ket 0))).ofLp
      ((BitString.equivFin m).symm j) = _
  have h0 : (equivUnitary (BitString.equivFin m)).symm (ket (0 : Fin (2 ^ m))) =
      ket (fun _ : Fin m => false) := by
    rw [← equivFin_false_eq_zero m, ← equivUnitary_ket, LinearIsometryEquiv.symm_apply_apply]
  rw [h0]
  exact hadamardCircuit_eval_ket_zero_apply m ((BitString.equivFin m).symm j)

/-- `H^{\otimes m} |0⟩ = 2^{-m/2} ∑_{j : Fin (2^m)} |j⟩`. -/
theorem hadamardUnitary_ket_zero (m : ℕ) :
    hadamardUnitary m (ket (0 : Fin (2 ^ m))) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • ∑ j : Fin (2 ^ m), ket j := by
  ext j
  rw [hadamardUnitary_ket_zero_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp [ket_apply]

/-- For every basis state `j ∈ Fin (2 ^ m)`, the `|0⟩` amplitude of `H^{\otimes m} |j⟩` is
`2^{-m/2}`. -/
theorem hadamardUnitary_ket_apply_zero (m : ℕ) (j : Fin (2 ^ m)) :
    (hadamardUnitary m (ket j)).ofLp (0 : Fin (2 ^ m)) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  change (Circuit.eval (hadamardCircuit m)
    ((equivUnitary (BitString.equivFin m)).symm (ket j))).ofLp
      ((BitString.equivFin m).symm 0) = _
  have hj : (equivUnitary (BitString.equivFin m)).symm (ket j) =
      ket ((BitString.equivFin m).symm j) := by
    have h1 :
        equivUnitary (BitString.equivFin m) (ket ((BitString.equivFin m).symm j)) = ket j := by
      rw [equivUnitary_ket, Equiv.apply_symm_apply]
    exact (LinearIsometryEquiv.symm_apply_eq _).mpr h1.symm
  rw [hj, equivFin_symm_zero m]
  exact hadamardCircuit_eval_ket_apply_zero m ((BitString.equivFin m).symm j)

/-- The `|0⟩` amplitude of `H^{\otimes m} ψ` is `2^{-m/2} ∑_j ψ_j`. -/
theorem hadamardUnitary_apply_zero (m : ℕ) (ψ : EuclideanSpace ℂ (Fin (2 ^ m))) :
    (hadamardUnitary m ψ).ofLp (0 : Fin (2 ^ m)) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * ∑ j : Fin (2 ^ m), ψ.ofLp j := by
  conv_lhs => rw [← sum_smul_ket ψ]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [map_smul, PiLp.smul_apply, smul_eq_mul, hadamardUnitary_ket_apply_zero]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Controlled unitary operator on `EuclideanSpace ℂ (ι × κ)` applying `U i` on the second
register conditioned on the first register being `|i⟩`. -/
noncomputable def ctrlUnitary {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ (ι × κ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ => WithLp.toLp 2 (fun p => (U p.1 (condState p.1 ψ)).ofLp p.2)
      map_add' := fun ψ φ => by
        ext p
        simp [map_add]
      map_smul' := fun c ψ => by
        ext p
        simp [map_smul]
      invFun := fun ψ => WithLp.toLp 2 (fun p => ((U p.1).symm (condState p.1 ψ)).ofLp p.2)
      left_inv := fun ψ => by
        ext ⟨i, k⟩
        have hcond : condState i
            (WithLp.toLp 2 (fun p : ι × κ => (U p.1 (condState p.1 ψ)).ofLp p.2)) =
            U i (condState i ψ) := by
          ext k'
          simp [condState_apply]
        simp [hcond, condState_apply]
      right_inv := fun ψ => by
        ext ⟨i, k⟩
        have hcond : condState i
            (WithLp.toLp 2 (fun p : ι × κ => ((U p.1).symm (condState p.1 ψ)).ofLp p.2)) =
            (U i).symm (condState i ψ) := by
          ext k'
          simp [condState_apply]
        simp [hcond, condState_apply] }
    (fun ψ => by
      have hsq : ‖WithLp.toLp 2 (fun p : ι × κ => (U p.1 (condState p.1 ψ)).ofLp p.2)‖ ^ 2 =
          ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        have h1 : ∑ k : κ, ‖(U i (condState i ψ)).ofLp k‖ ^ 2 = ‖U i (condState i ψ)‖ ^ 2 :=
          (EuclideanSpace.norm_sq_eq _).symm
        have h2 : ∑ k : κ, ‖ψ.ofLp (i, k)‖ ^ 2 = ‖condState i ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [condState_apply]
        rw [h1, h2, LinearIsometryEquiv.norm_map]
      have hle : ‖WithLp.toLp 2 (fun p : ι × κ => (U p.1 (condState p.1 ψ)).ofLp p.2)‖ ≤
          ‖ψ‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2
          (fun p : ι × κ => (U p.1 (condState p.1 ψ)).ofLp p.2)), norm_nonneg ψ]
      simpa using hle)
    (fun ψ => by
      have hsq : ‖WithLp.toLp 2 (fun p : ι × κ => ((U p.1).symm (condState p.1 ψ)).ofLp p.2)‖ ^ 2 =
          ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        have h1 : ∑ k : κ, ‖((U i).symm (condState i ψ)).ofLp k‖ ^ 2 =
            ‖(U i).symm (condState i ψ)‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
        have h2 : ∑ k : κ, ‖ψ.ofLp (i, k)‖ ^ 2 = ‖condState i ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [condState_apply]
        rw [h1, h2, LinearIsometryEquiv.norm_map]
      have hle : ‖WithLp.toLp 2 (fun p : ι × κ => ((U p.1).symm (condState p.1 ψ)).ofLp p.2)‖ ≤
          ‖ψ‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2
          (fun p : ι × κ => ((U p.1).symm (condState p.1 ψ)).ofLp p.2)), norm_nonneg ψ]
      simpa using hle)

@[simp]
theorem ctrlUnitary_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (ψ : EuclideanSpace ℂ (ι × κ)) (i : ι) (k : κ) :
    (ctrlUnitary U ψ).ofLp (i, k) = (U i (condState i ψ)).ofLp k := by
  rfl

@[simp]
theorem ctrlUnitary_symm_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (ψ : EuclideanSpace ℂ (ι × κ)) (i : ι) (k : κ) :
    ((ctrlUnitary U).symm ψ).ofLp (i, k) = ((U i).symm (condState i ψ)).ofLp k := by
  rfl

/-- Action of `ctrlUnitary U` on a basis-controlled product state `|i⟩ ⊗ φ`. -/
theorem ctrlUnitary_prodState_ket {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (U : ι → EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (i : ι) (φ : EuclideanSpace ℂ κ) :
    ctrlUnitary U (prodState (ket i) φ) = prodState (ket i) (U i φ) := by
  ext ⟨i', k⟩
  rw [ctrlUnitary_apply, condState_prodState, prodState_apply, ket_apply]
  split_ifs with h
  · subst h
    simp
  · simp

/-- Unitary `I_ι ⊗ U` acting on the second factor of `EuclideanSpace ℂ (ι × κ)`. -/
noncomputable def tensorRight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ (ι × κ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ) :=
  ctrlUnitary (fun _ => U)

@[simp]
theorem tensorRight_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (ψ : EuclideanSpace ℂ (ι × κ)) (i : ι) (k : κ) :
    (tensorRight U ψ).ofLp (i, k) = (U (condState i ψ)).ofLp k := by
  rfl

/-- Action of `I_ι ⊗ U` on a product state `ψ ⊗ φ`. -/
theorem tensorRight_prodState {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    tensorRight U (prodState ψ φ) = prodState ψ (U φ) := by
  ext ⟨i, k⟩
  simp [tensorRight, ctrlUnitary_apply, condState_prodState, prodState_apply]

/-- Unitary `U ⊗ I_κ` acting on the first factor of `EuclideanSpace ℂ (ι × κ)`. -/
noncomputable def tensorLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (ι × κ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ) :=
  (equivUnitary (Equiv.prodComm ι κ)).trans
    ((tensorRight U).trans (equivUnitary (Equiv.prodComm κ ι)))

/-- Action of `U ⊗ I_κ` on a product state `ψ ⊗ φ`. -/
theorem tensorLeft_prodState {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    tensorLeft U (prodState ψ φ) = prodState (U ψ) φ := by
  have hswap : ∀ (a : EuclideanSpace ℂ ι) (b : EuclideanSpace ℂ κ),
      equivUnitary (Equiv.prodComm ι κ) (prodState a b) = prodState b a := by
    intro a b
    ext ⟨k, i⟩
    simp [equivUnitary_apply, prodState_apply, mul_comm]
  have hswap' : ∀ (b : EuclideanSpace ℂ κ) (a : EuclideanSpace ℂ ι),
      equivUnitary (Equiv.prodComm κ ι) (prodState b a) = prodState a b := by
    intro b a
    ext ⟨i, k⟩
    simp [equivUnitary_apply, prodState_apply, mul_comm]
  change equivUnitary (Equiv.prodComm κ ι)
    (tensorRight U (equivUnitary (Equiv.prodComm ι κ) (prodState ψ φ))) = _
  rw [hswap, tensorRight_prodState, hswap']

/-- Reversible flag-marking unitary `|x, f⟩ ↦ |x, f ⊕ P x⟩` recording a Boolean predicate `P`
into a flag qubit. -/
noncomputable def flagMarkUnitary {ι : Type*} [Fintype ι] (P : ι → Bool) :
    EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool) :=
  permUnitary
    { toFun := fun p => (p.1, xor p.2 (P p.1))
      invFun := fun p => (p.1, xor p.2 (P p.1))
      left_inv := fun ⟨x, f⟩ => by dsimp; cases f <;> cases P x <;> rfl
      right_inv := fun ⟨x, f⟩ => by dsimp; cases f <;> cases P x <;> rfl }

/-- `flagMarkUnitary P` maps `|x, false⟩` to `|x, P x⟩`. -/
theorem flagMarkUnitary_ket_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Bool) (x : ι) :
    flagMarkUnitary P (ket (x, false)) = ket (x, P x) := by
  rw [flagMarkUnitary, permUnitary_ket]
  simp

/-- `flagMarkUnitary P` maps `|x, f⟩` to `|x, f ⊕ P x⟩`. -/
theorem flagMarkUnitary_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Bool) (x : ι) (f : Bool) :
    flagMarkUnitary P (ket (x, f)) = ket (x, xor f (P x)) :=
  permUnitary_ket _ _

/-- Reversible modular-addition unitary `|x, y⟩ ↦ |x, y + g x (mod N)⟩` for out-of-place
evaluation of any function `g : ι → Fin N`. -/
noncomputable def addEvalUnitary {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N] (g : ι → Fin N) :
    EuclideanSpace ℂ (ι × Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Fin N) :=
  permUnitary
    { toFun := fun p => (p.1, p.2 + g p.1)
      invFun := fun p => (p.1, p.2 - g p.1)
      left_inv := fun ⟨x, y⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by simp }

/-- `addEvalUnitary g` maps `|x, 0⟩` to `|x, g x⟩`. -/
theorem addEvalUnitary_ket_zero {ι : Type*} [Fintype ι] {N : ℕ} [DecidableEq ι] [NeZero N]
    (g : ι → Fin N) (x : ι) :
    addEvalUnitary g (ket (x, (0 : Fin N))) = ket (x, g x) := by
  rw [addEvalUnitary, permUnitary_ket]
  simp

/-- Uncomputing `addEvalUnitary g` maps `|x, g x⟩` back to `|x, 0⟩`. -/
theorem addEvalUnitary_symm_ket {ι : Type*} [Fintype ι] {N : ℕ} [DecidableEq ι] [NeZero N]
    (g : ι → Fin N) (x : ι) :
    (addEvalUnitary g).symm (ket (x, g x)) = ket (x, (0 : Fin N)) := by
  rw [← addEvalUnitary_ket_zero g x, LinearIsometryEquiv.symm_apply_apply]

/-! ### Single-Qubit `R_y(θ)` Rotation Gate -/

/-- The single-qubit `Y`-rotation matrix
`R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def ryMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun r c =>
    match r, c with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -(Real.sin (θ / 2) : ℂ)
    | true,  false => (Real.sin (θ / 2) : ℂ)
    | true,  true  => (Real.cos (θ / 2) : ℂ)

/-- `ryMatrix θ` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem ryMatrix_mem_unitaryGroup (θ : ℝ) : ryMatrix θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]
  cases r <;> cases c <;>
    simp only [ryMatrix, Matrix.of_apply, Matrix.star_apply, Complex.star_def, Complex.conj_ofReal,
      map_neg, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · norm_cast
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  · ring
  · ring
  · norm_cast
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- The single-qubit `Y`-rotation unitary `R_y(θ)` on `EuclideanSpace ℂ Bool`. -/
noncomputable def ryUnitary (θ : ℝ) :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  unitaryEquiv ⟨ryMatrix θ, ryMatrix_mem_unitaryGroup θ⟩

/-- `R_y(θ) |0⟩ = cos(θ/2) |0⟩ + sin(θ/2) |1⟩`. -/
theorem ryUnitary_ket_false (θ : ℝ) :
    ryUnitary θ (ket false) =
      (Real.cos (θ / 2) : ℂ) • ket false + (Real.sin (θ / 2) : ℂ) • ket true := by
  ext b
  rw [ryUnitary, unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_bool]
  cases b <;> simp [ryMatrix, ket_apply]

/-! ### Fixed-Point Threshold Counting (`2^{-m}` Precision) -/

/-- Exact count of `m`-bit fixed-point grid points `j / 2^m < x` for `x ≤ 1`. -/
theorem card_filter_lt_mul_two_pow (m : ℕ) {x : ℝ} (hx1 : x ≤ 1) :
    (univ.filter (fun j : Fin (2 ^ m) => (j : ℝ) / (2 ^ m : ℝ) < x)).card =
      Nat.ceil ((2 ^ m : ℝ) * x) := by
  have hpow : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  set K : ℕ := Nat.ceil ((2 ^ m : ℝ) * x)
  have hK_le : K ≤ 2 ^ m := by
    refine Nat.ceil_le.mpr ?_
    have : (2 ^ m : ℝ) * x ≤ (2 ^ m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hx1 (le_of_lt hpow)
    simpa using this
  have hfilt : univ.filter (fun j : Fin (2 ^ m) => (j : ℝ) / (2 ^ m : ℝ) < x) =
      univ.filter (fun j : Fin (2 ^ m) => (j : ℕ) < K) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    rw [div_lt_iff₀ hpow, mul_comm x]
    exact (Nat.lt_ceil).symm
  rw [hfilt]
  have hcard : (univ.filter (fun j : Fin (2 ^ m) => (j : ℕ) < K)).card = (range K).card := by
    refine Finset.card_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      exact mem_range.mpr (mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      have hk' : k < K := mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hk' hK_le⟩, mem_filter.mpr ⟨mem_univ _, hk'⟩, rfl⟩
  rw [hcard, card_range]

/-- The `m`-bit threshold fraction `⌈2^m x⌉ / 2^m` approximates `x ≥ 0` from above with
error strictly less than `2^{-m}`. -/
theorem ceil_div_two_pow_bounds (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) :
    x ≤ (Nat.ceil ((2 ^ m : ℝ) * x) : ℝ) / (2 ^ m : ℝ) ∧
      (Nat.ceil ((2 ^ m : ℝ) * x) : ℝ) / (2 ^ m : ℝ) < x + (2 ^ m : ℝ)⁻¹ := by
  have hpow : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hmul_nonneg : 0 ≤ (2 ^ m : ℝ) * x := mul_nonneg (le_of_lt hpow) hx0
  constructor
  · rw [le_div_iff₀ hpow, mul_comm]
    exact Nat.le_ceil _
  · rw [div_lt_iff₀ hpow, add_mul, inv_mul_cancel₀ (ne_of_gt hpow), mul_comm x]
    exact Nat.ceil_lt_add_one hmul_nonneg

/-- When `2^m * x` is an integer `k`, the `m`-bit threshold fraction equals `x` identically. -/
theorem ceil_div_two_pow_eq_of_exact (m : ℕ) {x : ℝ} {k : ℕ} (hk : (2 ^ m : ℝ) * x = k) :
    (Nat.ceil ((2 ^ m : ℝ) * x) : ℝ) / (2 ^ m : ℝ) = x := by
  have hpow : (2 ^ m : ℝ) ≠ 0 := by positivity
  rw [hk, Nat.ceil_natCast, ← hk, mul_div_cancel_left₀ _ hpow]

/-! ### Standard Amplitude Amplification (Brassard–Høyer–Mosca–Tapp) -/

/-- Phase-flip unitary `S_P` negating basis states satisfying `P` and fixing all others. -/
noncomputable def phaseFlip {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ => WithLp.toLp 2 (fun x => if P x then -ψ.ofLp x else ψ.ofLp x)
      map_add' := fun ψ φ => by
        ext x
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c ψ => by
        ext x
        simp only [PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp
      invFun := fun ψ => WithLp.toLp 2 (fun x => if P x then -ψ.ofLp x else ψ.ofLp x)
      left_inv := fun ψ => by
        ext x
        dsimp only
        split_ifs <;> simp
      right_inv := fun ψ => by
        ext x
        dsimp only
        split_ifs <;> simp }
    (fun ψ => by
      have hsq : ‖WithLp.toLp 2 (fun x : ι => if P x then -ψ.ofLp x else ψ.ofLp x)‖ ^ 2 =
          ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun x _ => ?_
        dsimp only
        split_ifs <;> simp
      have hle : ‖WithLp.toLp 2 (fun x : ι => if P x then -ψ.ofLp x else ψ.ofLp x)‖ ≤ ‖ψ‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun x : ι => if P x then -ψ.ofLp x else ψ.ofLp x)),
          norm_nonneg ψ]
      simpa using hle)
    (fun ψ => by
      have hsq : ‖WithLp.toLp 2 (fun x : ι => if P x then -ψ.ofLp x else ψ.ofLp x)‖ ^ 2 =
          ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun x _ => ?_
        dsimp only
        split_ifs <;> simp
      have hle : ‖WithLp.toLp 2 (fun x : ι => if P x then -ψ.ofLp x else ψ.ofLp x)‖ ≤ ‖ψ‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun x : ι => if P x then -ψ.ofLp x else ψ.ofLp x)),
          norm_nonneg ψ]
      simpa using hle)

@[simp]
theorem phaseFlip_apply {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (phaseFlip P ψ).ofLp x = if P x then -ψ.ofLp x else ψ.ofLp x := by
  rfl

private theorem norm_reflectState_vec {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (v : EuclideanSpace ℂ ι) :
    ‖((2 : ℂ) * inner ℂ ψ v) • ψ - v‖ = ‖v‖ := by
  have hψψ : inner ℂ ψ ψ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    simp
  have hsq : ‖((2 : ℂ) * inner ℂ ψ v) • ψ - v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : inner ℂ (((2 : ℂ) * inner ℂ ψ v) • ψ - v) (((2 : ℂ) * inner ℂ ψ v) • ψ - v) =
        (((‖((2 : ℂ) * inner ℂ ψ v) • ψ - v‖ : ℝ) : ℂ) ^ 2) :=
      inner_self_eq_norm_sq_to_K _
    have h2 : inner ℂ v v = (((‖v‖ : ℝ) : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K v
    have hc : (((‖((2 : ℂ) * inner ℂ ψ v) • ψ - v‖ : ℝ) : ℂ) ^ 2) = (((‖v‖ : ℝ) : ℂ) ^ 2) := by
      rw [← h1, ← h2, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hψψ,
        ← inner_conj_symm v ψ]
      simp only [map_mul, map_ofNat]
      ring
    exact_mod_cast hc
  nlinarith [norm_nonneg (((2 : ℂ) * inner ℂ ψ v) • ψ - v), norm_nonneg v]

/-- Householder reflection `2 |ψ⟩⟨ψ| - I` about a unit vector `ψ`. -/
noncomputable def reflectState {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun v => ((2 : ℂ) * inner ℂ ψ v) • ψ - v
      map_add' := fun u v => by
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun c v => by
        rw [inner_smul_right, mul_left_comm, mul_smul, smul_sub]
        simp only [RingHom.id_apply]
      invFun := fun v => ((2 : ℂ) * inner ℂ ψ v) • ψ - v
      left_inv := fun v => by
        have hψψ : inner ℂ ψ ψ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hψ]
          simp
        dsimp only
        rw [inner_sub_right, inner_smul_right, hψψ, mul_one]
        module
      right_inv := fun v => by
        have hψψ : inner ℂ ψ ψ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hψ]
          simp
        dsimp only
        rw [inner_sub_right, inner_smul_right, hψψ, mul_one]
        module }
    (fun v => by simpa using le_of_eq (norm_reflectState_vec ψ hψ v))
    (fun v => by simpa using le_of_eq (norm_reflectState_vec ψ hψ v))

@[simp]
theorem reflectState_apply {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (v : EuclideanSpace ℂ ι) :
    reflectState ψ hψ v = ((2 : ℂ) * inner ℂ ψ v) • ψ - v := by
  rfl

/-- `reflectState (A |0⟩)` agrees identically with the standard circuit reflection
`-A S_0 A†` where `S_0 = phaseFlip (· = x₀)`. -/
theorem reflectState_eq_conj_phaseFlip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x₀ : ι)
    (v : EuclideanSpace ℂ ι) :
    reflectState (A (ket x₀)) (by rw [LinearIsometryEquiv.norm_map, norm_ket]) v =
      -(A (phaseFlip (· = x₀) (A.symm v))) := by
  have hinner : inner ℂ (A (ket x₀)) v = (A.symm v).ofLp x₀ := by
    have h1 : inner ℂ (A (ket x₀)) v = inner ℂ (ket x₀) (A.symm v) := by
      have := A.inner_map_map (ket x₀) (A.symm v)
      simpa using this
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [sum_eq_single x₀]
    · simp [ket_apply]
    · intro x _ hx
      simp [ket_apply, hx]
    · intro hx
      exact absurd (mem_univ x₀) hx
  have hS0 : -(phaseFlip (· = x₀) (A.symm v)) =
      ((2 : ℂ) * (A.symm v).ofLp x₀) • ket x₀ - A.symm v := by
    ext x
    rw [PiLp.neg_apply, phaseFlip_apply, PiLp.sub_apply, PiLp.smul_apply, ket_apply]
    split_ifs with hx
    · subst hx
      ring
    · ring
  rw [reflectState_apply, hinner, ← map_neg, hS0, map_sub, map_smul,
    LinearIsometryEquiv.apply_symm_apply]

/-- One round of standard amplitude amplification `Q = (2 |ψ⟩⟨ψ| - I) ∘ S_P` (equivalently
`-A S_0 A† S_P` when `ψ = A |0⟩`). -/
noncomputable def ampAmpStep {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (P : ι → Prop) [DecidablePred P] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  (phaseFlip P).trans (reflectState ψ hψ)

/-- One round of amplitude amplification on `ψ = a |good⟩ + b |bad⟩` (with `a, b ∈ ℝ`,
`a² + b² = 1`, `|good⟩` supported on `P` and `|bad⟩` supported on `¬P`) produces
`(3a - 4a³) |good⟩ + (1 - 4a²) b |bad⟩`. -/
theorem ampAmpStep_decomp {ι : Type*} [Fintype ι]
    {P : ι → Prop} [DecidablePred P]
    {ψ ψGood ψBad : EuclideanSpace ℂ ι} {a b : ℝ}
    (hψ : ‖ψ‖ = 1) (hdecomp : ψ = (a : ℂ) • ψGood + (b : ℂ) • ψBad)
    (hG_norm : ‖ψGood‖ = 1) (hB_norm : ‖ψBad‖ = 1)
    (hG_supp : ∀ x, ¬P x → ψGood.ofLp x = 0)
    (hB_supp : ∀ x, P x → ψBad.ofLp x = 0)
    (hab : a ^ 2 + b ^ 2 = 1) :
    ampAmpStep ψ hψ P ψ =
      (((3 * a - 4 * a ^ 3 : ℝ) : ℂ) • ψGood) +
      ((((1 - 4 * a ^ 2) * b : ℝ) : ℂ) • ψBad) := by
  have hG_flip : phaseFlip P ψGood = -ψGood := by
    ext x
    rw [phaseFlip_apply, PiLp.neg_apply]
    by_cases hP : P x
    · simp [hP]
    · simp [hP, hG_supp x hP]
  have hB_flip : phaseFlip P ψBad = ψBad := by
    ext x
    rw [phaseFlip_apply]
    by_cases hP : P x
    · simp [hP, hB_supp x hP]
    · simp [hP]
  have horth : inner ℂ ψGood ψBad = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine sum_eq_zero fun x _ => ?_
    by_cases hP : P x
    · simp [hB_supp x hP]
    · simp [hG_supp x hP]
  have horth' : inner ℂ ψBad ψGood = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hGG : inner ℂ ψGood ψGood = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hG_norm]
    simp
  have hBB : inner ℂ ψBad ψBad = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hB_norm]
    simp
  have hS : phaseFlip P ψ = (-(a : ℂ)) • ψGood + (b : ℂ) • ψBad := by
    rw [hdecomp, map_add, map_smul, map_smul, hG_flip, hB_flip, smul_neg, neg_smul]
  have hinner : inner ℂ ψ (phaseFlip P ψ) = ((b ^ 2 - a ^ 2 : ℝ) : ℂ) := by
    rw [hS, hdecomp, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hGG, hBB, horth, horth']
    simp only [Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
    push_cast
    ring
  have happly : ampAmpStep ψ hψ P ψ = reflectState ψ hψ (phaseFlip P ψ) := rfl
  rw [happly, reflectState_apply, hinner, hS, hdecomp]
  have hc1 : (2 : ℂ) * ((b ^ 2 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) + (a : ℂ) =
      ((3 * a - 4 * a ^ 3 : ℝ) : ℂ) := by
    have hb2 : b ^ 2 = 1 - a ^ 2 := by linarith
    rw [hb2]
    push_cast
    ring
  have hc2 : (2 : ℂ) * ((b ^ 2 - a ^ 2 : ℝ) : ℂ) * (b : ℂ) - (b : ℂ) =
      (((1 - 4 * a ^ 2) * b : ℝ) : ℂ) := by
    have hb2 : b ^ 2 = 1 - a ^ 2 := by linarith
    rw [hb2]
    push_cast
    ring
  calc
    ((2 : ℂ) * ((b ^ 2 - a ^ 2 : ℝ) : ℂ)) • ((a : ℂ) • ψGood + (b : ℂ) • ψBad) -
        ((-(a : ℂ)) • ψGood + (b : ℂ) • ψBad)
      = ((2 : ℂ) * ((b ^ 2 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) + (a : ℂ)) • ψGood +
          ((2 : ℂ) * ((b ^ 2 - a ^ 2 : ℝ) : ℂ) * (b : ℂ) - (b : ℂ)) • ψBad := by
        module
    _ = (((3 * a - 4 * a ^ 3 : ℝ) : ℂ) • ψGood) +
          ((((1 - 4 * a ^ 2) * b : ℝ) : ℂ) • ψBad) := by
        rw [hc1, hc2]

/-- Exact one-round amplitude amplification: when the initial good-state amplitude is `1/2`
(probability `1/4`), one round of amplitude amplification produces `|good⟩` with certainty. -/
theorem ampAmpStep_exact_half {ι : Type*} [Fintype ι]
    {P : ι → Prop} [DecidablePred P]
    {ψ ψGood ψBad : EuclideanSpace ℂ ι} {b : ℝ}
    (hψ : ‖ψ‖ = 1) (hdecomp : ψ = ((1 / 2 : ℝ) : ℂ) • ψGood + (b : ℂ) • ψBad)
    (hG_norm : ‖ψGood‖ = 1) (hB_norm : ‖ψBad‖ = 1)
    (hG_supp : ∀ x, ¬P x → ψGood.ofLp x = 0)
    (hB_supp : ∀ x, P x → ψBad.ofLp x = 0)
    (hb : (1 / 2 : ℝ) ^ 2 + b ^ 2 = 1) :
    ampAmpStep ψ hψ P ψ = ψGood := by
  rw [ampAmpStep_decomp hψ hdecomp hG_norm hB_norm hG_supp hB_supp hb]
  norm_num

/-- `k` rounds of standard amplitude amplification rotate the state in the
`span {|good⟩, |bad⟩}` plane by `2 k φ`, yielding
`Q^k ψ = sin((2k+1) φ) |good⟩ + cos((2k+1) φ) |bad⟩`. -/
theorem ampAmpStep_iterate_eq {ι : Type*} [Fintype ι]
    {P : ι → Prop} [DecidablePred P]
    {ψ ψGood ψBad : EuclideanSpace ℂ ι} (φ : ℝ)
    (hψ : ‖ψ‖ = 1) (hdecomp : ψ = (Real.sin φ : ℂ) • ψGood + (Real.cos φ : ℂ) • ψBad)
    (hG_norm : ‖ψGood‖ = 1) (hB_norm : ‖ψBad‖ = 1)
    (hG_supp : ∀ x, ¬P x → ψGood.ofLp x = 0)
    (hB_supp : ∀ x, P x → ψBad.ofLp x = 0) (k : ℕ) :
    (ampAmpStep ψ hψ P)^[k] ψ =
      (Real.sin ((2 * k + 1 : ℝ) * φ) : ℂ) • ψGood +
      (Real.cos ((2 * k + 1 : ℝ) * φ) : ℂ) • ψBad := by
  have hG_flip : phaseFlip P ψGood = -ψGood := by
    ext x
    rw [phaseFlip_apply, PiLp.neg_apply]
    by_cases hP : P x
    · simp [hP]
    · simp [hP, hG_supp x hP]
  have hB_flip : phaseFlip P ψBad = ψBad := by
    ext x
    rw [phaseFlip_apply]
    by_cases hP : P x
    · simp [hP, hB_supp x hP]
    · simp [hP]
  have horth : inner ℂ ψGood ψBad = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine sum_eq_zero fun x _ => ?_
    by_cases hP : P x
    · simp [hB_supp x hP]
    · simp [hG_supp x hP]
  have horth' : inner ℂ ψBad ψGood = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hGG : inner ℂ ψGood ψGood = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hG_norm]
    simp
  have hBB : inner ℂ ψBad ψBad = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hB_norm]
    simp
  have hstep : ∀ α : ℝ,
      ampAmpStep ψ hψ P ((Real.sin α : ℂ) • ψGood + (Real.cos α : ℂ) • ψBad) =
        (Real.sin (α + 2 * φ) : ℂ) • ψGood + (Real.cos (α + 2 * φ) : ℂ) • ψBad := by
    intro α
    have hS : phaseFlip P ((Real.sin α : ℂ) • ψGood + (Real.cos α : ℂ) • ψBad) =
        (-(Real.sin α : ℂ)) • ψGood + (Real.cos α : ℂ) • ψBad := by
      rw [map_add, map_smul, map_smul, hG_flip, hB_flip, smul_neg, neg_smul]
    have hinner : inner ℂ ψ
        (phaseFlip P ((Real.sin α : ℂ) • ψGood + (Real.cos α : ℂ) • ψBad)) =
        (Real.cos (α + φ) : ℂ) := by
      rw [hS, hdecomp, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        hGG, hBB, horth, horth', Real.cos_add]
      simp only [Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
      push_cast
      ring
    have happly : ampAmpStep ψ hψ P ((Real.sin α : ℂ) • ψGood + (Real.cos α : ℂ) • ψBad) =
        reflectState ψ hψ (phaseFlip P ((Real.sin α : ℂ) • ψGood + (Real.cos α : ℂ) • ψBad)) := rfl
    rw [happly, reflectState_apply, hinner, hS, hdecomp]
    have hc1 : (2 : ℂ) * (Real.cos (α + φ) : ℂ) * (Real.sin φ : ℂ) + (Real.sin α : ℂ) =
        (Real.sin (α + 2 * φ) : ℂ) := by
      norm_cast
      have h1 : Real.sin (α + 2 * φ) = Real.sin ((α + φ) + φ) := by ring_nf
      have h2 : Real.sin α = Real.sin ((α + φ) - φ) := by ring_nf
      rw [h1, h2, Real.sin_add (α + φ) φ, Real.sin_sub (α + φ) φ]
      ring
    have hc2 : (2 : ℂ) * (Real.cos (α + φ) : ℂ) * (Real.cos φ : ℂ) - (Real.cos α : ℂ) =
        (Real.cos (α + 2 * φ) : ℂ) := by
      norm_cast
      have h1 : Real.cos (α + 2 * φ) = Real.cos ((α + φ) + φ) := by ring_nf
      have h2 : Real.cos α = Real.cos ((α + φ) - φ) := by ring_nf
      rw [h1, h2, Real.cos_add (α + φ) φ, Real.cos_sub (α + φ) φ]
      ring
    calc
      ((2 : ℂ) * (Real.cos (α + φ) : ℂ)) • ((Real.sin φ : ℂ) • ψGood + (Real.cos φ : ℂ) • ψBad) -
          ((-(Real.sin α : ℂ)) • ψGood + (Real.cos α : ℂ) • ψBad)
        = ((2 : ℂ) * (Real.cos (α + φ) : ℂ) * (Real.sin φ : ℂ) + (Real.sin α : ℂ)) • ψGood +
            ((2 : ℂ) * (Real.cos (α + φ) : ℂ) * (Real.cos φ : ℂ) - (Real.cos α : ℂ)) • ψBad := by
          module
      _ = (Real.sin (α + 2 * φ) : ℂ) • ψGood + (Real.cos (α + 2 * φ) : ℂ) • ψBad := by
          rw [hc1, hc2]
  induction k with
  | zero =>
    simpa using hdecomp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hstep]
    have heq : (2 * (k : ℝ) + 1) * φ + 2 * φ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * φ := by
      push_cast
      ring
    rw [heq]

/-- Measurement probability of the good set `P` after `k` rounds of amplitude amplification is
`sin²((2k+1) φ)`. -/
theorem measureProb_ampAmpStep_iterate {ι : Type*} [Fintype ι]
    {P : ι → Prop} [DecidablePred P]
    {ψ ψGood ψBad : EuclideanSpace ℂ ι} (φ : ℝ)
    (hψ : ‖ψ‖ = 1) (hdecomp : ψ = (Real.sin φ : ℂ) • ψGood + (Real.cos φ : ℂ) • ψBad)
    (hG_norm : ‖ψGood‖ = 1) (hB_norm : ‖ψBad‖ = 1)
    (hG_supp : ∀ x, ¬P x → ψGood.ofLp x = 0)
    (hB_supp : ∀ x, P x → ψBad.ofLp x = 0) (k : ℕ) :
    measureProb ((ampAmpStep ψ hψ P)^[k] ψ) (univ.filter P) =
      Real.sin ((2 * k + 1 : ℝ) * φ) ^ 2 := by
  rw [ampAmpStep_iterate_eq φ hψ hdecomp hG_norm hB_norm hG_supp hB_supp k, measureProb]
  have hsum : ∑ y ∈ univ.filter P,
      ‖((Real.sin ((2 * k + 1 : ℝ) * φ) : ℂ) • ψGood +
          (Real.cos ((2 * k + 1 : ℝ) * φ) : ℂ) • ψBad).ofLp y‖ ^ 2 =
      Real.sin ((2 * k + 1 : ℝ) * φ) ^ 2 * ∑ y : ι, ‖ψGood.ofLp y‖ ^ 2 := by
    rw [← sum_filter_add_sum_filter_not univ P (fun y => ‖ψGood.ofLp y‖ ^ 2)]
    have hzero : ∑ y ∈ univ.filter (fun y => ¬P y), ‖ψGood.ofLp y‖ ^ 2 = 0 :=
      sum_eq_zero fun y hy => by simp [hG_supp y (mem_filter.mp hy).2]
    rw [hzero, add_zero, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    have hP : P y := (mem_filter.mp hy).2
    simp only [PiLp.add_apply, PiLp.smul_apply, hB_supp y hP, smul_zero, add_zero,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum, ← EuclideanSpace.norm_sq_eq, hG_norm, one_pow, mul_one]

/-- Standard BHMT round-complexity bound: for initial good amplitude `a ∈ (0, 1]` and
`φ = arcsin a`, taking `k = ⌊π / (4 φ)⌋₊` rounds of amplitude amplification yields success
probability at least `1 - a²` in at most `π / (4 a)` rounds. -/
theorem ampAmp_rounds_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    let φ := Real.arcsin a
    let k := Nat.floor (Real.pi / (4 * φ))
    1 - a ^ 2 ≤ Real.sin ((2 * k + 1 : ℝ) * φ) ^ 2 ∧
      (k : ℝ) ≤ Real.pi / (4 * a) := by
  intro φ k
  have hφ_pos : 0 < φ := by
    simpa [φ] using (Real.arcsin_pos.mpr ha0)
  have hφ_le : φ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two a
  have ha_le_φ : a ≤ φ := by
    have h1 : Real.sin φ = a := Real.sin_arcsin (by linarith) ha1
    rw [← h1]
    exact Real.sin_le (le_of_lt hφ_pos)
  have hk_le : (k : ℝ) ≤ Real.pi / (4 * φ) :=
    Nat.floor_le (by positivity)
  have hk_gt : Real.pi / (4 * φ) - 1 < (k : ℝ) :=
    Nat.sub_one_lt_floor _
  constructor
  · have hangle_upper : (2 * (k : ℝ) + 1) * φ ≤ Real.pi / 2 + φ := by
      have : 2 * (k : ℝ) * φ ≤ Real.pi / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hk_le (le_of_lt hφ_pos)
        have hdiv : Real.pi / (4 * φ) * φ = Real.pi / 4 := by field_simp
        linarith
      linarith
    have hangle_lower : Real.pi / 2 - φ ≤ (2 * (k : ℝ) + 1) * φ := by
      have : Real.pi / 2 - 2 * φ < 2 * (k : ℝ) * φ := by
        have hmul := mul_lt_mul_of_pos_right hk_gt hφ_pos
        have hdiv : (Real.pi / (4 * φ) - 1) * φ = Real.pi / 4 - φ := by field_simp
        linarith
      linarith
    have habs : |(2 * (k : ℝ) + 1) * φ - Real.pi / 2| ≤ φ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hcos_ge : Real.cos φ ≤ Real.sin ((2 * (k : ℝ) + 1) * φ) := by
      have hshift : Real.sin ((2 * (k : ℝ) + 1) * φ) =
          Real.cos ((2 * (k : ℝ) + 1) * φ - Real.pi / 2) := by
        rw [Real.cos_sub_pi_div_two]
      rw [hshift, ← Real.cos_abs ((2 * (k : ℝ) + 1) * φ - Real.pi / 2)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, le_trans habs (le_trans hφ_le (by linarith [Real.pi_pos]))⟩
        ⟨le_of_lt hφ_pos, le_trans hφ_le (by linarith [Real.pi_pos])⟩
        habs
    have hcos_nonneg : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ_le⟩
    have hcos_sq : Real.cos φ ^ 2 = 1 - a ^ 2 := by
      have hsin : Real.sin φ = a := Real.sin_arcsin (by linarith) ha1
      linarith [Real.sin_sq_add_cos_sq φ, congrArg (· ^ 2) hsin]
    rw [← hcos_sq]
    nlinarith
  · exact le_trans hk_le (div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity)
      (by linarith))

end Papers.arxiv_2112_05937
