module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Papers.arxiv_2110_09733.PhaseCircuit
public import Papers.arxiv_2110_09733.SimpleFQM
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Indistinguishability `h0 ↔ h1` for Simple FQM (Lemma `thm:hybrid_indist`)

Coherent distinguishing-game verifier primitives (`verDistCore`, `isPhaseCircuit_equivConj`,
`isPhaseCircuit_liftRight_runValue`, `expected_simpleSetupPMF_eq_avg_applyMatrix`) and the
multi-banknote counterfeiting reduction **Lemma `thm:hybrid_indist`**
(`lemma_hybrid_indist`, `main.tex:430-434, 727-735`).
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto
open scoped BigOperators NNReal ENNReal

/-! ### Coherent 2-query distinguishing-game verifier on `DistVerSpace` -/

/-- Workspace for a single coherent 2-query verification in the distinguishing game. -/
abbrev DistVerSpace (N C n : ℕ) (R : Type*) :=
  ValueState (DistQuery N C n) Bool (Vec n × Fin (N - C) × Bool × (Bool × Bool) × R)

/-- Unitary operator induced by a bijection `e : α ≃ β` on basis labels. -/
noncomputable def equivUnitary {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toFun ψ := WithLp.toLp 2 fun b => ψ.ofLp (e.symm b)
  invFun φ := WithLp.toLp 2 fun a => φ.ofLp (e a)
  left_inv ψ := by ext a; simp
  right_inv φ := by ext b; simp
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e.symm (fun b => ‖ψ.ofLp (e.symm b)‖ ^ 2)
      (fun a => ‖ψ.ofLp a‖ ^ 2) (fun _ => rfl)

theorem equivUnitary_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (ψ : EuclideanSpace ℂ α) (b : β) :
    (equivUnitary e ψ).ofLp b = ψ.ofLp (e.symm b) := by rfl

theorem equivUnitary_symm_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (φ : EuclideanSpace ℂ β) (a : α) :
    ((equivUnitary e).symm φ).ofLp a = φ.ofLp (e a) := by rfl

private noncomputable def hadamardDistV {N C n : ℕ} {R : Type*} [Fintype R] :
    DistVerSpace N C n R ≃ₗᵢ[ℂ] DistVerSpace N C n R where
  toFun ψ := WithLp.toLp 2 fun p =>
    (hadamardBit (WithLp.toLp 2 fun v' : Bool => ψ.ofLp (p.1, v', p.2.2))).ofLp p.2.1
  invFun ψ := WithLp.toLp 2 fun p =>
    (hadamardBit.symm (WithLp.toLp 2 fun v' : Bool => ψ.ofLp (p.1, v', p.2.2))).ofLp p.2.1
  left_inv ψ := by
    ext ⟨q, v, r⟩
    change (hadamardBit.symm (WithLp.toLp 2 fun v' : Bool =>
      (hadamardBit (WithLp.toLp 2 fun v'' : Bool => ψ.ofLp (q, v'', r))).ofLp v')).ofLp v = _
    have h : (WithLp.toLp 2 fun v' : Bool =>
        (hadamardBit (WithLp.toLp 2 fun v'' : Bool => ψ.ofLp (q, v'', r))).ofLp v') =
        hadamardBit (WithLp.toLp 2 fun v'' : Bool => ψ.ofLp (q, v'', r)) := by ext _; rfl
    rw [h, hadamardBit.symm_apply_apply]
  right_inv ψ := by
    ext ⟨q, v, r⟩
    change (hadamardBit (WithLp.toLp 2 fun v' : Bool =>
      (hadamardBit.symm (WithLp.toLp 2 fun v'' : Bool => ψ.ofLp (q, v'', r))).ofLp v')).ofLp v = _
    have h : (WithLp.toLp 2 fun v' : Bool =>
        (hadamardBit.symm (WithLp.toLp 2 fun v'' : Bool => ψ.ofLp (q, v'', r))).ofLp v') =
        hadamardBit.symm (WithLp.toLp 2 fun v'' : Bool => ψ.ofLp (q, v'', r)) := by ext _; rfl
    rw [h, hadamardBit.apply_symm_apply]
  map_add' ψ₁ ψ₂ := by
    ext ⟨q, v, r⟩
    change (hadamardBit (WithLp.toLp 2 fun v' : Bool => (ψ₁ + ψ₂).ofLp (q, v', r))).ofLp v = _
    have h : (WithLp.toLp 2 fun v' : Bool => (ψ₁ + ψ₂).ofLp (q, v', r)) =
        (WithLp.toLp 2 fun v' : Bool => ψ₁.ofLp (q, v', r)) +
        (WithLp.toLp 2 fun v' : Bool => ψ₂.ofLp (q, v', r)) := by ext _; rfl
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨q, v, r⟩
    change (hadamardBit (WithLp.toLp 2 fun v' : Bool => (c • ψ).ofLp (q, v', r))).ofLp v = _
    have h : (WithLp.toLp 2 fun v' : Bool => (c • ψ).ofLp (q, v', r)) =
        c • (WithLp.toLp 2 fun v' : Bool => ψ.ofLp (q, v', r)) := by ext _; rfl
    rw [h, map_smul]; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    conv_lhs => rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ => ?_
    have h := congrArg (fun t : ℝ => t ^ 2)
      (hadamardBit.norm_map (WithLp.toLp 2 fun v : Bool => ψ.ofLp (q, v, r)))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    exact h

private noncomputable def qftDistX {N C n : ℕ} {R : Type*} [Fintype R] :
    DistVerSpace N C n R ≃ₗᵢ[ℂ] DistVerSpace N C n R where
  toFun ψ := WithLp.toLp 2 fun p =>
    (qftZ2 n (WithLp.toLp 2 fun x : Vec n => ψ.ofLp (p.1, p.2.1, x, p.2.2.2))).ofLp p.2.2.1
  invFun ψ := WithLp.toLp 2 fun p =>
    (qftZ2 n (WithLp.toLp 2 fun x : Vec n => ψ.ofLp (p.1, p.2.1, x, p.2.2.2))).ofLp p.2.2.1
  left_inv ψ := by
    ext ⟨q, v, x, r⟩
    change (qftZ2 n (WithLp.toLp 2 fun y : Vec n =>
      (qftZ2 n (WithLp.toLp 2 fun z : Vec n => ψ.ofLp (q, v, z, r))).ofLp y)).ofLp x = _
    have h : (WithLp.toLp 2 fun y : Vec n =>
        (qftZ2 n (WithLp.toLp 2 fun z : Vec n => ψ.ofLp (q, v, z, r))).ofLp y) =
        qftZ2 n (WithLp.toLp 2 fun z : Vec n => ψ.ofLp (q, v, z, r)) := by ext _; rfl
    rw [h, qftZ2_involutive]
  right_inv ψ := by
    ext ⟨q, v, x, r⟩
    change (qftZ2 n (WithLp.toLp 2 fun y : Vec n =>
      (qftZ2 n (WithLp.toLp 2 fun z : Vec n => ψ.ofLp (q, v, z, r))).ofLp y)).ofLp x = _
    have h : (WithLp.toLp 2 fun y : Vec n =>
        (qftZ2 n (WithLp.toLp 2 fun z : Vec n => ψ.ofLp (q, v, z, r))).ofLp y) =
        qftZ2 n (WithLp.toLp 2 fun z : Vec n => ψ.ofLp (q, v, z, r)) := by ext _; rfl
    rw [h, qftZ2_involutive]
  map_add' ψ₁ ψ₂ := by
    ext ⟨q, v, x, r⟩
    change (qftZ2 n (WithLp.toLp 2 fun y : Vec n => (ψ₁ + ψ₂).ofLp (q, v, y, r))).ofLp x = _
    have h : (WithLp.toLp 2 fun y : Vec n => (ψ₁ + ψ₂).ofLp (q, v, y, r)) =
        (WithLp.toLp 2 fun y : Vec n => ψ₁.ofLp (q, v, y, r)) +
        (WithLp.toLp 2 fun y : Vec n => ψ₂.ofLp (q, v, y, r)) := by ext _; rfl
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨q, v, x, r⟩
    change (qftZ2 n (WithLp.toLp 2 fun y : Vec n => (c • ψ).ofLp (q, v, y, r))).ofLp x = _
    have h : (WithLp.toLp 2 fun y : Vec n => (c • ψ).ofLp (q, v, y, r)) =
        c • (WithLp.toLp 2 fun y : Vec n => ψ.ofLp (q, v, y, r)) := by ext _; rfl
    rw [h, map_smul]; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    conv_lhs => rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ => ?_
    have h := congrArg (fun t : ℝ => t ^ 2)
      ((qftZ2 n).norm_map (WithLp.toLp 2 fun x : Vec n => ψ.ofLp (q, v, x, r)))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    exact h

private def swapDistQEquiv (N C n : ℕ) (R : Type*) (flag : Bool) :
    (DistQuery N C n × Bool × Vec n × Fin (N - C) × Bool × (Bool × Bool) × R) ≃
    (DistQuery N C n × Bool × Vec n × Fin (N - C) × Bool × (Bool × Bool) × R) where
  toFun p :=
    ((p.2.2.2.1, xor p.2.2.2.2.1 flag, p.2.2.1), p.2.2.2.2.2.1.1, p.1.2.2,
      p.1.1, xor p.1.2.1 flag, (p.2.1, p.2.2.2.2.2.1.2), p.2.2.2.2.2.2)
  invFun p :=
    ((p.2.2.2.1, xor p.2.2.2.2.1 flag, p.2.2.1), p.2.2.2.2.2.1.1, p.1.2.2,
      p.1.1, xor p.1.2.1 flag, (p.2.1, p.2.2.2.2.2.1.2), p.2.2.2.2.2.2)
  left_inv p := by
    rcases p with ⟨⟨qid, qs, qx⟩, v, x, idt, c, ⟨a₁, a₂⟩, r⟩
    cases qs <;> cases c <;> cases flag <;> rfl
  right_inv p := by
    rcases p with ⟨⟨qid, qs, qx⟩, v, x, idt, c, ⟨a₁, a₂⟩, r⟩
    cases qs <;> cases c <;> cases flag <;> rfl

private def swapDistA12Equiv (N C n : ℕ) (R : Type*) :
    (DistQuery N C n × Bool × Vec n × Fin (N - C) × Bool × (Bool × Bool) × R) ≃
    (DistQuery N C n × Bool × Vec n × Fin (N - C) × Bool × (Bool × Bool) × R) where
  toFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
    (p.2.2.2.2.2.1.2, p.2.2.2.2.2.1.1), p.2.2.2.2.2.2)
  invFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
    (p.2.2.2.2.2.1.2, p.2.2.2.2.2.1.1), p.2.2.2.2.2.2)
  left_inv p := by rcases p with ⟨_, _, _, _, _, ⟨_, _⟩, _⟩; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, ⟨_, _⟩, _⟩; rfl

private noncomputable def xorDistQuery {N C n : ℕ} {R : Type*} [Fintype R] (flag : Bool)
    (O : DistQuery N C n → Bool) : DistVerSpace N C n R ≃ₗᵢ[ℂ] DistVerSpace N C n R :=
  ((((permUnitary (swapDistQEquiv N C n R flag)).trans hadamardDistV).trans
    (valueOracle phaseStep O)).trans hadamardDistV).trans
      (permUnitary (swapDistQEquiv N C n R flag))

private theorem isPhaseCircuit_xorDistQuery {N C n : ℕ} {R : Type*} [Fintype R] (flag : Bool) :
    IsPhaseCircuit 1 (xorDistQuery (N := N) (C := C) (n := n) (R := R) flag) :=
  isPhaseCircuit_trans
    (isPhaseCircuit_trans
      (isPhaseCircuit_trans
        (isPhaseCircuit_trans (isPhaseCircuit_const _) (isPhaseCircuit_const _))
        isPhaseCircuit_oracle)
      (isPhaseCircuit_const _))
    (isPhaseCircuit_const _)

private theorem xorDistQuery_apply {N C n : ℕ} {R : Type*} [Fintype R] (flag : Bool)
    (O : DistQuery N C n → Bool) (ψ : DistVerSpace N C n R)
    (q : DistQuery N C n) (v : Bool) (x : Vec n) (idt : Fin (N - C)) (c a₁ a₂ : Bool) (r : R) :
    (xorDistQuery flag O ψ).ofLp (q, v, x, idt, c, (a₁, a₂), r) =
      ψ.ofLp (q, v, x, idt, c, (xor a₁ (O (idt, xor c flag, x)), a₂), r) := by
  simp only [xorDistQuery, LinearIsometryEquiv.trans_apply, permUnitary_apply]
  change (hadamardBit (WithLp.toLp 2 fun v' : Bool =>
    (valueOracle phaseStep O (hadamardDistV (permUnitary (swapDistQEquiv N C n R flag) ψ))).ofLp
      ((idt, xor c flag, x), v', q.2.2, q.1, xor q.2.1 flag, (v, a₂), r))).ofLp a₁ = _
  have hmid : (WithLp.toLp 2 fun v' : Bool =>
      (valueOracle phaseStep O (hadamardDistV (permUnitary (swapDistQEquiv N C n R flag) ψ))).ofLp
        ((idt, xor c flag, x), v', q.2.2, q.1, xor q.2.1 flag, (v, a₂), r)) =
      phaseStep (O (idt, xor c flag, x)) (hadamardBit (WithLp.toLp 2 fun v'' : Bool =>
        ψ.ofLp (q, v, x, idt, c, (v'', a₂), r))) := by
    ext v'
    rw [valueOracle_apply]
    have hinner : (WithLp.toLp 2 fun v'' : Bool =>
        (hadamardDistV (permUnitary (swapDistQEquiv N C n R flag) ψ)).ofLp
          ((idt, xor c flag, x), v'', q.2.2, q.1, xor q.2.1 flag, (v, a₂), r)) =
        hadamardBit (WithLp.toLp 2 fun v''' : Bool =>
          ψ.ofLp (q, v, x, idt, c, (v''', a₂), r)) := by
      ext v''
      change (hadamardBit (WithLp.toLp 2 fun v''' : Bool =>
        (permUnitary (swapDistQEquiv N C n R flag) ψ).ofLp
          ((idt, xor c flag, x), v''', q.2.2, q.1, xor q.2.1 flag, (v, a₂), r))).ofLp v'' = _
      have hsub : (WithLp.toLp 2 fun v''' : Bool =>
          (permUnitary (swapDistQEquiv N C n R flag) ψ).ofLp
            ((idt, xor c flag, x), v''', q.2.2, q.1, xor q.2.1 flag, (v, a₂), r)) =
          (WithLp.toLp 2 fun v''' : Bool => ψ.ofLp (q, v, x, idt, c, (v''', a₂), r)) := by
        ext v'''
        rw [permUnitary_apply]
        have hback : (swapDistQEquiv N C n R flag).symm
            ((idt, xor c flag, x), v''', q.2.2, q.1, xor q.2.1 flag, (v, a₂), r) =
            (q, v, x, idt, c, (v''', a₂), r) := by
          rcases q with ⟨qid, qs, qx⟩
          cases qs <;> cases c <;> cases flag <;> rfl
        rw [hback]
      rw [hsub]
    rw [hinner]
  rw [hmid, hadamardBit_phaseStep_hadamardBit]

/-- 2-query coherent verifier on `DistVerSpace`. -/
noncomputable def verDistCore {N C n : ℕ} {R : Type*} [Fintype R]
    (O : DistQuery N C n → Bool) : DistVerSpace N C n R ≃ₗᵢ[ℂ] DistVerSpace N C n R :=
  (((((xorDistQuery false O).trans qftDistX).trans (permUnitary (swapDistA12Equiv N C n R))).trans
    (xorDistQuery true O)).trans (permUnitary (swapDistA12Equiv N C n R))).trans qftDistX

theorem isPhaseCircuit_verDistCore {N C n : ℕ} {R : Type*} [Fintype R] :
    IsPhaseCircuit 2 (verDistCore (N := N) (C := C) (n := n) (R := R)) :=
  isPhaseCircuit_trans
    (isPhaseCircuit_trans
      (isPhaseCircuit_trans
        (isPhaseCircuit_trans
          (isPhaseCircuit_trans (isPhaseCircuit_xorDistQuery false) (isPhaseCircuit_const _))
          (isPhaseCircuit_const _))
        (isPhaseCircuit_xorDistQuery true))
      (isPhaseCircuit_const _))
    (isPhaseCircuit_const _)

theorem verDistCore_apply_of_subspace {N C n : ℕ} {R : Type*} [Fintype R]
    (O : DistQuery N C n → Bool) (idt : Fin (N - C)) (V W : SubspaceZ2 n)
    (hO0 : ∀ x : Vec n, O (idt, false, x) = true ↔ x ∈ orthComplement W)
    (hO1 : ∀ x : Vec n, O (idt, true, x) = true ↔ x ∈ orthComplement V)
    (ψ : DistVerSpace N C n R)
    (hψ : ∀ q v x c a₁₂ r, ¬ (c = false ∧ a₁₂ = (false, false)) →
      ψ.ofLp (q, v, x, idt, c, a₁₂, r) = 0)
    (q : DistQuery N C n) (v : Bool) (x : Vec n) (b₁ b₂ : Bool) (r : R) :
    (verDistCore O ψ).ofLp (q, v, x, idt, false, (b₁, b₂), r) =
      (verBranch V W b₁ b₂
        (WithLp.toLp 2 fun y : Vec n =>
          ψ.ofLp (q, v, y, idt, false, (false, false), r))).ofLp x := by
  classical
  set φ : EuclideanSpace ℂ (Vec n) :=
    WithLp.toLp 2 fun y : Vec n => ψ.ofLp (q, v, y, idt, false, (false, false), r)
  have h1 : ∀ y b₁' b₂',
      (xorDistQuery false O ψ).ofLp (q, v, y, idt, false, (b₁', b₂'), r) =
        if b₂' = false then
          (if b₁' then subspaceProj (orthComplement W) φ
           else subspaceProjCompl (orthComplement W) φ).ofLp y
        else 0 := by
    intro y b₁' b₂'
    rw [xorDistQuery_apply]
    cases b₂'
    · simp only [↓reduceIte, Bool.xor_false]
      by_cases hy : y ∈ orthComplement W
      · have ht : O (idt, false, y) = true := (hO0 y).mpr hy
        rw [ht]
        cases b₁'
        · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, subspaceProjCompl_apply, hy]
          exact hψ _ _ _ _ _ _ (by simp)
        · simp only [Bool.true_xor, Bool.not_true, ↓reduceIte, subspaceProj_apply, hy]; rfl
      · have hf : O (idt, false, y) = false := by
          cases hval : O (idt, false, y)
          · rfl
          · exact absurd ((hO0 y).mp hval) hy
        rw [hf]
        cases b₁'
        · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, subspaceProjCompl_apply, hy]
          rfl
        · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, subspaceProj_apply, hy]
          exact hψ _ _ _ _ _ _ (by simp)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      exact hψ _ _ _ _ _ _ (by simp)
  have h2 : ∀ y b₁' b₂',
      (qftDistX (xorDistQuery false O ψ)).ofLp (q, v, y, idt, false, (b₁', b₂'), r) =
        if b₂' = false then
          (qftZ2 n (if b₁' then subspaceProj (orthComplement W) φ
            else subspaceProjCompl (orthComplement W) φ)).ofLp y
        else 0 := by
    intro y b₁' b₂'
    change (qftZ2 n (WithLp.toLp 2 fun z : Vec n =>
      (xorDistQuery false O ψ).ofLp (q, v, z, idt, false, (b₁', b₂'), r))).ofLp y = _
    cases b₂'
    · simp only [↓reduceIte]
      have heq : (WithLp.toLp 2 fun z : Vec n =>
          (xorDistQuery false O ψ).ofLp (q, v, z, idt, false, (b₁', false), r)) =
          (if b₁' then subspaceProj (orthComplement W) φ
            else subspaceProjCompl (orthComplement W) φ) := by
        ext z; exact h1 z b₁' false
      rw [heq]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hz : (WithLp.toLp 2 fun z : Vec n =>
          (xorDistQuery false O ψ).ofLp (q, v, z, idt, false, (b₁', true), r)) = 0 := by
        ext z; exact h1 z b₁' true
      rw [hz, map_zero]; rfl
  have h3 : ∀ y,
      ((permUnitary (swapDistA12Equiv N C n R))
        (xorDistQuery true O
          ((permUnitary (swapDistA12Equiv N C n R))
            (qftDistX (xorDistQuery false O ψ))))).ofLp (q, v, y, idt, false, (b₁, b₂), r) =
        (if b₂ then subspaceProj (orthComplement V)
          (qftZ2 n (if b₁ then subspaceProj (orthComplement W) φ
            else subspaceProjCompl (orthComplement W) φ))
        else subspaceProjCompl (orthComplement V)
          (qftZ2 n (if b₁ then subspaceProj (orthComplement W) φ
            else subspaceProjCompl (orthComplement W) φ))).ofLp y := by
    intro y
    rw [permUnitary_apply]
    change (xorDistQuery true O _).ofLp (q, v, y, idt, false, (b₂, b₁), r) = _
    rw [xorDistQuery_apply, permUnitary_apply]
    change (qftDistX (xorDistQuery false O ψ)).ofLp
      (q, v, y, idt, false, (b₁, xor b₂ (O (idt, xor false true, y))), r) = _
    rw [h2, Bool.false_xor]
    by_cases hy : y ∈ orthComplement V
    · have ht : O (idt, true, y) = true := (hO1 y).mpr hy
      rw [ht]
      cases b₂ <;> simp [subspaceProj_apply, subspaceProjCompl_apply, hy]
    · have hf : O (idt, true, y) = false := by
        cases hval : O (idt, true, y)
        · rfl
        · exact absurd ((hO1 y).mp hval) hy
      rw [hf]
      cases b₂ <;> simp [subspaceProj_apply, subspaceProjCompl_apply, hy]
  simp only [verDistCore, LinearIsometryEquiv.trans_apply]
  change (qftZ2 n (WithLp.toLp 2 fun y : Vec n =>
    ((permUnitary (swapDistA12Equiv N C n R))
      (xorDistQuery true O
        ((permUnitary (swapDistA12Equiv N C n R))
          (qftDistX (xorDistQuery false O ψ))))).ofLp
      (q, v, y, idt, false, (b₁, b₂), r))).ofLp x = _
  have hvec : (WithLp.toLp 2 fun y : Vec n =>
      ((permUnitary (swapDistA12Equiv N C n R))
        (xorDistQuery true O
          ((permUnitary (swapDistA12Equiv N C n R))
            (qftDistX (xorDistQuery false O ψ))))).ofLp (q, v, y, idt, false, (b₁, b₂), r)) =
      (if b₂ then subspaceProj (orthComplement V)
        (qftZ2 n (if b₁ then subspaceProj (orthComplement W) φ
          else subspaceProjCompl (orthComplement W) φ))
      else subspaceProjCompl (orthComplement V)
        (qftZ2 n (if b₁ then subspaceProj (orthComplement W) φ
          else subspaceProjCompl (orthComplement W) φ))) := by
    ext y; exact h3 y
  rw [hvec, verBranch_apply]
  cases b₁ <;> cases b₂ <;> simp

theorem verDistCore_eq_zero_of_idt_ne {N C n : ℕ} {R : Type*} [Fintype R]
    (O : DistQuery N C n → Bool) (ψ : DistVerSpace N C n R)
    (idt : Fin (N - C)) (c : Bool)
    (hψ : ∀ q v x a₁₂ r, ψ.ofLp (q, v, x, idt, c, a₁₂, r) = 0)
    (q : DistQuery N C n) (v : Bool) (x : Vec n) (a₁₂ : Bool × Bool) (r : R) :
    (verDistCore O ψ).ofLp (q, v, x, idt, c, a₁₂, r) = 0 := by
  have h1 : ∀ y b₁ b₂, (xorDistQuery false O ψ).ofLp (q, v, y, idt, c, (b₁, b₂), r) = 0 := by
    intro y b₁ b₂; rw [xorDistQuery_apply]; exact hψ _ _ _ _ _
  have h2 : ∀ y b₁ b₂,
      (qftDistX (xorDistQuery false O ψ)).ofLp (q, v, y, idt, c, (b₁, b₂), r) = 0 := by
    intro y b₁ b₂
    change (qftZ2 n (WithLp.toLp 2 fun z : Vec n =>
      (xorDistQuery false O ψ).ofLp (q, v, z, idt, c, (b₁, b₂), r))).ofLp y = 0
    have hz : (WithLp.toLp 2 fun z : Vec n =>
        (xorDistQuery false O ψ).ofLp (q, v, z, idt, c, (b₁, b₂), r)) = 0 := by
      ext z; exact h1 z b₁ b₂
    rw [hz, map_zero]; rfl
  simp only [verDistCore, LinearIsometryEquiv.trans_apply]
  change (qftZ2 n (WithLp.toLp 2 fun y : Vec n =>
    ((permUnitary (swapDistA12Equiv N C n R))
      (xorDistQuery true O
        ((permUnitary (swapDistA12Equiv N C n R))
          (qftDistX (xorDistQuery false O ψ))))).ofLp (q, v, y, idt, c, a₁₂, r))).ofLp x = 0
  have hz : (WithLp.toLp 2 fun y : Vec n =>
      ((permUnitary (swapDistA12Equiv N C n R))
        (xorDistQuery true O
          ((permUnitary (swapDistA12Equiv N C n R))
            (qftDistX (xorDistQuery false O ψ))))).ofLp (q, v, y, idt, c, a₁₂, r)) = 0 := by
    ext y
    rw [permUnitary_apply]
    change (xorDistQuery true O _).ofLp (q, v, y, idt, c, (a₁₂.2, a₁₂.1), r) = 0
    rw [xorDistQuery_apply, permUnitary_apply]
    exact h2 y a₁₂.1 _
  rw [hz, map_zero]; rfl

/-! ### Phase-circuit conjugation, right-ancilla lifting, and stabilizer averaging -/

theorem isPhaseCircuit_equivConj {ι W₁ W₂ : Type*} [Fintype ι] [Fintype W₁] [Fintype W₂]
    (eW : W₁ ≃ W₂) {T : ℕ}
    {F : (ι → Bool) → ValueState ι Bool W₂ ≃ₗᵢ[ℂ] ValueState ι Bool W₂}
    (hF : IsPhaseCircuit T F) :
    IsPhaseCircuit T (fun x =>
      ((equivUnitary (Equiv.prodCongr (Equiv.refl ι) (Equiv.prodCongr (Equiv.refl Bool) eW))).trans
        (F x)).trans
        (equivUnitary (Equiv.prodCongr (Equiv.refl ι)
          (Equiv.prodCongr (Equiv.refl Bool) eW))).symm) := by
  let E : ValueState ι Bool W₁ ≃ₗᵢ[ℂ] ValueState ι Bool W₂ :=
    equivUnitary (Equiv.prodCongr (Equiv.refl ι) (Equiv.prodCongr (Equiv.refl Bool) eW))
  have hE_oracle : ∀ x, (E.trans (valueOracle phaseStep x)).trans E.symm =
      valueOracle phaseStep x := by
    intro x
    apply LinearIsometryEquiv.ext; intro ψ; ext ⟨q, v, w₁⟩
    simp only [LinearIsometryEquiv.trans_apply]
    change (valueOracle phaseStep x (E ψ)).ofLp (q, v, eW w₁) = _
    rw [valueOracle_apply, valueOracle_apply]
    have harg : (WithLp.toLp 2 fun v' : Bool => (E ψ).ofLp (q, v', eW w₁)) =
        (WithLp.toLp 2 fun v' : Bool => ψ.ofLp (q, v', w₁)) := by
      ext v'
      change ψ.ofLp (q, v', eW.symm (eW w₁)) = ψ.ofLp (q, v', w₁)
      rw [eW.symm_apply_apply]
    rw [harg]
  obtain ⟨U, hU⟩ := isPhaseCircuit_exists_runValue hF
  let Ueq : ℕ → ValueState ι Bool W₁ ≃ₗᵢ[ℂ] ValueState ι Bool W₁ := fun t =>
    (E.trans (linearIsometryToEquiv (U t))).trans E.symm
  refine isPhaseCircuit_mk Ueq fun x => ?_
  apply LinearIsometryEquiv.ext; intro ψ
  change E.symm (F x (E ψ)) = runCircuit Ueq x T ψ
  rw [hU x (E ψ), runCircuit_eq_runValue]
  have hstep : ∀ k, E.symm (runValue phaseStep U (E ψ) x k) =
      runValue phaseStep (fun t => (Ueq t).toLinearIsometry) ψ x k := by
    intro k
    induction k with
    | zero =>
      simp [runValue, Ueq]
    | succ k ih =>
      simp only [runValue, LinearIsometryEquiv.coe_toLinearIsometry, Ueq,
        LinearIsometryEquiv.trans_apply, linearIsometryToEquiv_apply]
      rw [← ih]
      congr 2
      have h := LinearIsometryEquiv.congr_fun (hE_oracle x)
        (E.symm (runValue phaseStep U (E ψ) x k))
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] at h
      have h' := congrArg E h
      rw [LinearIsometryEquiv.apply_symm_apply] at h'
      exact h'
  exact hstep T

private def flatRightEquiv (ι W₁ Aux : Type*) :
    (ι × Bool × W₁ × Aux) ≃ ((ι × Bool × W₁) × Aux) where
  toFun p := ((p.1, p.2.1, p.2.2.1), p.2.2.2)
  invFun q := (q.1.1, q.1.2.1, q.1.2.2, q.2)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl

private noncomputable def liftRightVal {ι W₁ Aux : Type*} [Fintype ι] [Fintype W₁] [Fintype Aux]
    (V : ValueState ι Bool W₁ ≃ₗᵢ[ℂ] ValueState ι Bool W₁) :
    ValueState ι Bool (W₁ × Aux) ≃ₗᵢ[ℂ] ValueState ι Bool (W₁ × Aux) :=
  ((equivUnitary (flatRightEquiv ι W₁ Aux)).trans (liftLeftUnitary V)).trans
    (equivUnitary (flatRightEquiv ι W₁ Aux)).symm

private theorem liftRightVal_apply {ι W₁ Aux : Type*} [Fintype ι] [Fintype W₁] [Fintype Aux]
    (V : ValueState ι Bool W₁ ≃ₗᵢ[ℂ] ValueState ι Bool W₁)
    (ψ : ValueState ι Bool (W₁ × Aux)) (q : ι) (v : Bool) (w₁ : W₁) (aux : Aux) :
    (liftRightVal V ψ).ofLp (q, v, w₁, aux) =
      (V (WithLp.toLp 2 fun p : ι × Bool × W₁ => ψ.ofLp (p.1, p.2.1, p.2.2, aux))).ofLp
        (q, v, w₁) := by
  simp only [liftRightVal, LinearIsometryEquiv.trans_apply]
  change (liftLeftUnitary V (equivUnitary (flatRightEquiv ι W₁ Aux) ψ)).ofLp ((q, v, w₁), aux) = _
  rw [liftLeftUnitary_apply]
  rfl

theorem isPhaseCircuit_liftRight_runValue {ι W₁ Aux : Type*} [Fintype ι] [Fintype W₁]
    [Fintype Aux] [DecidableEq Aux]
    (U : ℕ → ValueState ι Bool W₁ →ₗᵢ[ℂ] ValueState ι Bool W₁) (T : ℕ) :
    ∃ F : (ι → Bool) → ValueState ι Bool (W₁ × Aux) ≃ₗᵢ[ℂ] ValueState ι Bool (W₁ × Aux),
      IsPhaseCircuit T F ∧
      ∀ (x : ι → Bool) (ψ : ValueState ι Bool W₁) (aux₀ : Aux)
        (q : ι) (v : Bool) (w₁ : W₁) (aux : Aux),
        (F x (WithLp.toLp 2 fun p =>
          if p.2.2.2 = aux₀ then ψ.ofLp (p.1, p.2.1, p.2.2.1) else 0)).ofLp (q, v, w₁, aux) =
          if aux = aux₀ then (runValue phaseStep U ψ x T).ofLp (q, v, w₁) else 0 := by
  let Ueq : ℕ → ValueState ι Bool (W₁ × Aux) ≃ₗᵢ[ℂ] ValueState ι Bool (W₁ × Aux) :=
    fun t => liftRightVal (linearIsometryToEquiv (U t))
  refine ⟨fun x => runCircuit Ueq x T, isPhaseCircuit_mk Ueq (fun _ => rfl), ?_⟩
  intro x ψ aux₀
  set init : ValueState ι Bool (W₁ × Aux) :=
    WithLp.toLp 2 fun p => if p.2.2.2 = aux₀ then ψ.ofLp (p.1, p.2.1, p.2.2.1) else 0
  have hstep : ∀ k q v w₁ aux,
      (runCircuit Ueq x k init).ofLp (q, v, w₁, aux) =
        if aux = aux₀ then (runValue phaseStep U ψ x k).ofLp (q, v, w₁) else 0 := by
    intro k
    induction k with
    | zero =>
      intro q v w₁ aux
      rw [runCircuit_eq_runValue, runValue, runValue]
      simp only [LinearIsometryEquiv.coe_toLinearIsometry, Ueq, liftRightVal_apply,
        linearIsometryToEquiv_apply]
      by_cases haux : aux = aux₀
      · subst haux
        simp only [init, ↓reduceIte]
      · simp only [init, haux, ↓reduceIte]
        have hz : (WithLp.toLp 2 fun _ : ι × Bool × W₁ => (0 : ℂ)) = 0 := rfl
        rw [hz, map_zero]; rfl
    | succ k ih =>
      intro q v w₁ aux
      rw [runCircuit_eq_runValue, runValue, ← runCircuit_eq_runValue]
      simp only [LinearIsometryEquiv.coe_toLinearIsometry, Ueq, liftRightVal_apply,
        linearIsometryToEquiv_apply]
      by_cases haux : aux = aux₀
      · subst haux
        simp only [↓reduceIte, runValue]
        apply congrArg (fun φ => (U (k + 1) φ).ofLp (q, v, w₁))
        ext ⟨q', v', w₁'⟩
        change (valueOracle phaseStep x (runCircuit Ueq x k init)).ofLp (q', v', w₁', aux) = _
        rw [valueOracle_apply, valueOracle_apply]
        apply congrArg (fun φ => (phaseStep (x q') φ).ofLp v')
        ext v''
        simpa using ih q' v'' w₁' aux
      · simp only [haux, ↓reduceIte]
        have hz : (WithLp.toLp 2 fun p : ι × Bool × W₁ =>
            (valueOracle phaseStep x (runCircuit Ueq x k init)).ofLp
              (p.1, p.2.1, p.2.2, aux)) = 0 := by
          ext ⟨q', v', w₁'⟩
          change (valueOracle phaseStep x (runCircuit Ueq x k init)).ofLp (q', v', w₁', aux) = 0
          rw [valueOracle_apply]
          have hvz : (WithLp.toLp 2 fun v'' : Bool =>
              (runCircuit Ueq x k init).ofLp (q', v'', w₁', aux)) = 0 := by
            ext v''; simpa [haux] using ih q' v'' w₁' aux
          rw [hvz, map_zero]; rfl
        rw [hz, map_zero]; rfl
  exact hstep T

theorem expected_simpleSetupPMF_eq_avg_applyMatrix {N n t C : ℕ} (hn : 0 < n / 2)
    (g : SimpleMSK N n t → ℝ) :
    ∑' msk : SimpleMSK N n t, (simpleSetupPMF N n t hn msk).toReal * g msk =
      ∑' msk : SimpleMSK N n t, (simpleSetupPMF N n t hn msk).toReal *
        let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
        ∑ M : stabilizerGroup msk.A,
          (uniformStabilizerPMF msk.A M).toReal * g (applyMatrix C msk M) := by
  classical
  have : Finite (SimpleMSK N n t) := finite_simpleMSK N n t
  let : Fintype (SimpleMSK N n t) := Fintype.ofFinite _
  set p := simpleSetupPMF N n t hn
  have hdist := simpleSetupPMF_bind_applyMatrix N n t C hn
  rw [tsum_fintype, tsum_fintype]
  have hpt : ∀ msk' : SimpleMSK N n t,
      (p msk').toReal =
        ∑ msk : SimpleMSK N n t,
          (p msk).toReal *
            (let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
             ∑ M : stabilizerGroup msk.A,
               if msk' = applyMatrix C msk M then
                 (uniformStabilizerPMF msk.A M).toReal
               else 0) := by
    intro msk'
    have heq := congrArg (fun q : PMF (SimpleMSK N n t) => (q msk').toReal) hdist.symm
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun msk _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))] at heq
    rw [heq]
    refine sum_congr rfl fun msk _ => ?_
    rw [ENNReal.toReal_mul, PMF.map_apply]
    congr 1
    let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
    rw [tsum_fintype, ENNReal.toReal_sum (fun M _ => by
      split_ifs <;> simp [PMF.apply_ne_top])]
    refine sum_congr rfl fun M _ => ?_
    split_ifs <;> simp
  calc ∑ msk' : SimpleMSK N n t, (p msk').toReal * g msk'
      = ∑ msk' : SimpleMSK N n t,
          (∑ msk : SimpleMSK N n t, (p msk).toReal *
            (let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
             ∑ M : stabilizerGroup msk.A,
               if msk' = applyMatrix C msk M then
                 (uniformStabilizerPMF msk.A M).toReal
               else 0)) *
          g msk' := sum_congr rfl fun msk' _ => by rw [hpt msk']
    _ = ∑ msk : SimpleMSK N n t, (p msk).toReal *
          (let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
           ∑ M : stabilizerGroup msk.A,
             ∑ msk' : SimpleMSK N n t,
               (if msk' = applyMatrix C msk M then
                 (uniformStabilizerPMF msk.A M).toReal
                else 0) * g msk') := by
          simp_rw [sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun msk _ => ?_
          simp_rw [mul_assoc, ← mul_sum]
          congr 1
          let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
          simp_rw [sum_mul]
          exact sum_comm
    _ = _ := by
          refine sum_congr rfl fun msk _ => ?_
          congr 1
          let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
          refine sum_congr rfl fun M _ => ?_
          rw [sum_eq_single (applyMatrix C msk M) (fun msk' _ hne => by simp [hne])
            (fun h => absurd (mem_univ _) h)]
          simp

/-! ### Multi-slot coherent verifier & `lemma_hybrid_indist` (Counterfeiting) -/

private abbrev MultiVerW (N C m u : ℕ) (W₀ : Type*) :=
  (Fin u → Vec (2 * m)) × W₀ × Fin (N - C) × Bool × (Fin u → Bool × Bool)

private def focusSlotEquiv {N C m u : ℕ} {W₀ : Type*} (k : Fin u) :
    (DistQuery N C (2 * m) × Bool × MultiVerW N C m u W₀) ≃
    (DistQuery N C (2 * m) × Bool × Vec (2 * m) × Fin (N - C) × Bool × (Bool × Bool) ×
      (((j : {j : Fin u // j ≠ k}) → Vec (2 * m)) ×
        ((j : {j : Fin u // j ≠ k}) → Bool × Bool) × W₀)) where
  toFun p :=
    (p.1, p.2.1, p.2.2.1 k, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2 k,
      (fun j => p.2.2.1 j.1), (fun j => p.2.2.2.2.2.2 j.1), p.2.2.2.1)
  invFun q :=
    (q.1, q.2.1,
      (fun i => if h : i = k then q.2.2.1 else q.2.2.2.2.2.2.1 ⟨i, h⟩),
      q.2.2.2.2.2.2.2.2, q.2.2.2.1, q.2.2.2.2.1,
      (fun i => if h : i = k then q.2.2.2.2.2.1 else q.2.2.2.2.2.2.2.1 ⟨i, h⟩))
  left_inv p := by
    rcases p with ⟨q, v, f, w, idt, c, ω⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))))
    · funext i; by_cases h : i = k <;> simp [h]
    · funext i; by_cases h : i = k <;> simp [h]
  right_inv q := by
    rcases q with ⟨q0, v, x, idt, c, b, frest, ωrest, w⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (Prod.ext rfl (Prod.ext rfl
      (Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ rfl)))))))
    · funext ⟨j, hj⟩; simp [hj]
    · funext ⟨j, hj⟩; simp [hj]

private def swapIdTmpEquiv {N C m u : ℕ} {W₀ : Type*} (id₀ id : Fin (N - C)) :
    (DistQuery N C (2 * m) × Bool × MultiVerW N C m u W₀) ≃
    (DistQuery N C (2 * m) × Bool × MultiVerW N C m u W₀) where
  toFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2.1, Equiv.swap id₀ id p.2.2.2.2.1, p.2.2.2.2.2)
  invFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2.1, Equiv.swap id₀ id p.2.2.2.2.1, p.2.2.2.2.2)
  left_inv p := by simp
  right_inv p := by simp

private noncomputable def verMultiSlot {N C m u : ℕ} {W₀ : Type*} [Fintype W₀]
    (id₀ id : Fin (N - C)) (k : Fin u) (O : DistQuery N C (2 * m) → Bool) :
    ValueState (DistQuery N C (2 * m)) Bool (MultiVerW N C m u W₀) ≃ₗᵢ[ℂ]
      ValueState (DistQuery N C (2 * m)) Bool (MultiVerW N C m u W₀) :=
  ((permUnitary (swapIdTmpEquiv id₀ id)).trans
    (((equivUnitary (focusSlotEquiv k)).trans (verDistCore O)).trans
      (equivUnitary (focusSlotEquiv k)).symm)).trans
    (permUnitary (swapIdTmpEquiv id₀ id))

private theorem isPhaseCircuit_verMultiSlot {N C m u : ℕ} {W₀ : Type*} [Fintype W₀]
    (id₀ id : Fin (N - C)) (k : Fin u) :
    IsPhaseCircuit 2 (verMultiSlot (N := N) (C := C) (m := m) (u := u) (W₀ := W₀) id₀ id k) := by
  let eW : MultiVerW N C m u W₀ ≃
      (Vec (2 * m) × Fin (N - C) × Bool × (Bool × Bool) ×
        (((j : {j : Fin u // j ≠ k}) → Vec (2 * m)) ×
          ((j : {j : Fin u // j ≠ k}) → Bool × Bool) × W₀)) :=
    { toFun := fun p =>
        (p.1 k, p.2.2.1, p.2.2.2.1, p.2.2.2.2 k,
          (fun j => p.1 j.1), (fun j => p.2.2.2.2 j.1), p.2.1)
      invFun := fun q =>
        ((fun i => if h : i = k then q.1 else q.2.2.2.2.1 ⟨i, h⟩),
          q.2.2.2.2.2.2, q.2.1, q.2.2.1,
          (fun i => if h : i = k then q.2.2.2.1 else q.2.2.2.2.2.1 ⟨i, h⟩))
      left_inv := fun ⟨f, w, idt, c, ω⟩ => by
        refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
        · funext i; by_cases h : i = k <;> simp [h]
        · funext i; by_cases h : i = k <;> simp [h]
      right_inv := fun ⟨x, idt, c, b, fr, ωr, w⟩ => by
        refine Prod.ext (by simp) (Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp)
          (Prod.ext ?_ (Prod.ext ?_ rfl)))))
        · funext ⟨j, hj⟩; simp [hj]
        · funext ⟨j, hj⟩; simp [hj] }
  have hmid := isPhaseCircuit_equivConj eW isPhaseCircuit_verDistCore
  have heq : (fun O =>
      ((equivUnitary (Equiv.prodCongr (Equiv.refl (DistQuery N C (2 * m)))
        (Equiv.prodCongr (Equiv.refl Bool) eW))).trans (verDistCore O)).trans
        (equivUnitary (Equiv.prodCongr (Equiv.refl (DistQuery N C (2 * m)))
          (Equiv.prodCongr (Equiv.refl Bool) eW))).symm) =
      (fun O =>
        ((equivUnitary (focusSlotEquiv (N := N) (C := C) (m := m) (u := u) (W₀ := W₀) k)).trans
          (verDistCore O)).trans
          (equivUnitary (focusSlotEquiv k)).symm) := by
    funext O; apply LinearIsometryEquiv.ext; intro ψ; ext ⟨q, v, f, w, idt, c, ω⟩; rfl
  rw [heq] at hmid
  exact isPhaseCircuit_trans (isPhaseCircuit_trans (isPhaseCircuit_const _) hmid)
    (isPhaseCircuit_const _)

private noncomputable def verMultiCircuit {N C m u : ℕ} {W₀ : Type*} [Fintype W₀]
    (id₀ : Fin (N - C)) (ids : Fin u → Fin (N - C)) :
    ∀ k : ℕ, k ≤ u → (DistQuery N C (2 * m) → Bool) →
      ValueState (DistQuery N C (2 * m)) Bool (MultiVerW N C m u W₀) ≃ₗᵢ[ℂ]
        ValueState (DistQuery N C (2 * m)) Bool (MultiVerW N C m u W₀)
  | 0, _, _ => LinearIsometryEquiv.refl ℂ _
  | k + 1, hk, O =>
    (verMultiCircuit id₀ ids k (Nat.le_of_succ_le hk) O).trans
      (verMultiSlot id₀ (ids ⟨k, hk⟩) ⟨k, hk⟩ O)

private theorem isPhaseCircuit_verMultiCircuit {N C m u : ℕ} {W₀ : Type*} [Fintype W₀]
    (id₀ : Fin (N - C)) (ids : Fin u → Fin (N - C)) (k : ℕ) (hk : k ≤ u) :
    IsPhaseCircuit (2 * k)
      (verMultiCircuit (N := N) (C := C) (m := m) (u := u) (W₀ := W₀) id₀ ids k hk) := by
  induction k with
  | zero => exact isPhaseCircuit_const _
  | succ k ih =>
    have h := isPhaseCircuit_trans (ih (Nat.le_of_succ_le hk))
      (isPhaseCircuit_verMultiSlot (m := m) (W₀ := W₀) id₀ (ids ⟨k, hk⟩) ⟨k, hk⟩)
    rwa [show 2 * k + 2 = 2 * (k + 1) by omega] at h

private theorem branchMultiOpAux_congr_ω {N C m u : ℕ} {W₀ : Type*}
    (ids : Fin u → Fin (N - C)) (V W : Fin (N - C) → SubspaceZ2 (2 * m))
    (ω₁ ω₂ : Fin u → Bool × Bool) (k : ℕ) (hk : k ≤ u)
    (hagree : ∀ r : Fin u, r.1 < k → ω₁ r = ω₂ r) :
    branchMultiOpAux (W₀ := W₀) ids V W ω₁ k hk =
      branchMultiOpAux (W₀ := W₀) ids V W ω₂ k hk := by
  induction k with
  | zero => rw [branchMultiOpAux_zero, branchMultiOpAux_zero]
  | succ k ih =>
    have h1 := ih (Nat.le_of_succ_le hk) (fun r hr => hagree r (Nat.lt_succ_of_lt hr))
    have h2 := hagree ⟨k, hk⟩ (Nat.lt_succ_self k)
    rw [branchMultiOpAux_succ, branchMultiOpAux_succ, h1, h2]

private theorem verMultiCircuit_apply {N C m u : ℕ} {W₀ : Type*} [Fintype W₀]
    (id₀ : Fin (N - C)) (ids : Fin u → Fin (N - C))
    (O : DistQuery N C (2 * m) → Bool)
    (V W : Fin (N - C) → SubspaceZ2 (2 * m))
    (hO0 : ∀ id x, O (id, false, x) = true ↔ x ∈ orthComplement (W id))
    (hO1 : ∀ id x, O (id, true, x) = true ↔ x ∈ orthComplement (V id))
    (Φ : SimpleCounterfeitState N C m u W₀) :
    let init : ValueState (DistQuery N C (2 * m)) Bool (MultiVerW N C m u W₀) :=
      WithLp.toLp 2 fun p =>
        if p.2.2.2.2.1 = id₀ ∧ p.2.2.2.2.2.1 = false ∧
            p.2.2.2.2.2.2 = (fun _ => (false, false)) then
          Φ.ofLp (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
        else 0
    ∀ (k : ℕ) (hk : k ≤ u) (q : DistQuery N C (2 * m)) (v : Bool) (f : Fin u → Vec (2 * m))
      (w : W₀) (idt : Fin (N - C)) (c : Bool) (ω : Fin u → Bool × Bool),
      (verMultiCircuit id₀ ids k hk O init).ofLp (q, v, f, w, idt, c, ω) =
        if idt = id₀ ∧ c = false ∧ ∀ j : Fin u, k ≤ j.1 → ω j = (false, false) then
          (branchMultiOpAux ids V W ω k hk (reassocMultiState Φ)).ofLp (f, q, v, w)
        else 0 := by
  intro init k hk
  induction k with
  | zero =>
    intro q v f w idt c ω
    change init.ofLp (q, v, f, w, idt, c, ω) = _
    dsimp only [init]
    have hiff : (ω = fun _ => (false, false)) ↔ ∀ j : Fin u, 0 ≤ j.1 → ω j = (false, false) :=
      ⟨fun h j _ => congrFun h j, fun h => funext fun j => h j (Nat.zero_le _)⟩
    rw [branchMultiOpAux_zero]
    simp only [hiff, reassocMultiState_apply, LinearMap.id_apply]
  | succ k ih =>
    intro q v f w idt c ω
    set ψk := verMultiCircuit id₀ ids k (Nat.le_of_succ_le hk) O init
    set kFin : Fin u := ⟨k, hk⟩
    set id_k : Fin (N - C) := ids kFin
    change (verMultiSlot id₀ id_k kFin O ψk).ofLp (q, v, f, w, idt, c, ω) = _
    simp only [verMultiSlot, LinearIsometryEquiv.trans_apply, permUnitary_apply]
    change (verDistCore O (equivUnitary (focusSlotEquiv kFin)
      (permUnitary (swapIdTmpEquiv id₀ id_k) ψk))).ofLp
        (q, v, f kFin, Equiv.swap id₀ id_k idt, c, ω kFin,
          (fun j : {j : Fin u // j ≠ kFin} => f j.1),
          (fun j : {j : Fin u // j ≠ kFin} => ω j.1), w) = _
    by_cases hbase2 : idt = id₀ ∧ c = false
    · rcases hbase2 with ⟨hidt, hc⟩
      subst idt; subst c
      simp only [Equiv.swap_apply_left]
      have hψ_vanish : ∀ q' v' x' c' a₁₂' r', ¬ (c' = false ∧ a₁₂' = (false, false)) →
          (equivUnitary (focusSlotEquiv kFin)
            (permUnitary (swapIdTmpEquiv id₀ id_k) ψk)).ofLp (q', v', x', id_k, c', a₁₂', r') =
            0 := by
        intro q' v' x' c' a₁₂' r' hnot
        change (permUnitary (swapIdTmpEquiv id₀ id_k) ψk).ofLp
          (q', v', (fun i => if h : i = kFin then x' else r'.1 ⟨i, h⟩), r'.2.2, id_k, c',
            (fun i => if h : i = kFin then a₁₂' else r'.2.1 ⟨i, h⟩)) = 0
        rw [permUnitary_apply]
        change ψk.ofLp (q', v', _, r'.2.2, Equiv.swap id₀ id_k id_k, c', _) = 0
        rw [Equiv.swap_apply_right, ih]
        split_ifs with hcond
        · exfalso; apply hnot
          refine ⟨hcond.2.1, ?_⟩
          have hkk := hcond.2.2 kFin le_rfl
          simpa using hkk
        · rfl
      rw [verDistCore_apply_of_subspace O id_k (V id_k) (W id_k) (hO0 id_k) (hO1 id_k)
        _ hψ_vanish]
      by_cases hω_tail : ∀ j : Fin u, k + 1 ≤ j.1 → ω j = (false, false)
      · split_ifs with hcond
        · rw [branchMultiOpAux_succ, LinearMap.comp_apply, FQMScheme.liftSlotLin_apply]
          apply congrArg (fun φ => (verBranch (V id_k) (W id_k) (ω kFin).1 (ω kFin).2 φ).ofLp
            (f kFin))
          ext y
          change (permUnitary (swapIdTmpEquiv id₀ id_k) ψk).ofLp
            (q, v, (fun i => if h : i = kFin then y else f i), w, id_k, false,
              (fun i => if h : i = kFin then (false, false) else ω i)) = _
          rw [permUnitary_apply]
          change ψk.ofLp (q, v, (fun i => if h : i = kFin then y else f i), w,
            Equiv.swap id₀ id_k id_k, false,
            (fun i => if h : i = kFin then (false, false) else ω i)) = _
          rw [Equiv.swap_apply_right, ih]
          have htail' : ∀ j : Fin u, k ≤ j.1 →
              (if h : j = kFin then (false, false) else ω j) = (false, false) := by
            intro j hj
            by_cases heq : j = kFin
            · simp [heq]
            · simp only [heq, ↓reduceDIte]
              apply hω_tail j
              have hne : j.1 ≠ k := fun h => heq (Fin.ext h)
              omega
          have hupd : (fun i => if h : i = kFin then y else f i) = Function.update f kFin y := by
            funext i; by_cases h : i = kFin <;> simp [Function.update, h]
          split_ifs with ht
          · rw [hupd, branchMultiOpAux_congr_ω ids V W
              (fun i => if _ : i = kFin then (false, false) else ω i) ω k (Nat.le_of_succ_le hk)
              (fun r hr => by
                have hne : r ≠ kFin := fun h => by subst h; simp only [kFin] at hr; omega
                simp [hne])]
          · exact absurd ⟨rfl, rfl, htail'⟩ ht
        · exact absurd ⟨trivial, trivial, hω_tail⟩ hcond
      · split_ifs with hcond
        · exact absurd hcond.2.2 hω_tail
        · have hzero : (WithLp.toLp 2 fun y : Vec (2 * m) =>
              (equivUnitary (focusSlotEquiv kFin)
                (permUnitary (swapIdTmpEquiv id₀ id_k) ψk)).ofLp
                (q, v, y, id_k, false, (false, false),
                  (fun j : {j : Fin u // j ≠ kFin} => f j.1),
                  (fun j : {j : Fin u // j ≠ kFin} => ω j.1), w)) = 0 := by
            ext y
            change (permUnitary (swapIdTmpEquiv id₀ id_k) ψk).ofLp
              (q, v, (fun i => if h : i = kFin then y else f i), w, id_k, false,
                (fun i => if h : i = kFin then (false, false) else ω i)) = 0
            rw [permUnitary_apply]
            change ψk.ofLp (q, v, _, w, Equiv.swap id₀ id_k id_k, false,
              (fun i => if h : i = kFin then (false, false) else ω i)) = 0
            rw [Equiv.swap_apply_right, ih]
            split_ifs with hc
            · exfalso; apply hω_tail; intro j hj
              have hne : j ≠ kFin := fun h => by subst h; simp only [kFin] at hj; omega
              have hkj := hc.2.2 j (by omega)
              simpa [hne] using hkj
            · rfl
          rw [hzero, map_zero]; rfl
    · have hnot : ¬ (idt = id₀ ∧ c = false ∧
          ∀ j : Fin u, k + 1 ≤ j.1 → ω j = (false, false)) := fun h => hbase2 ⟨h.1, h.2.1⟩
      simp only [hnot, ↓reduceIte]
      refine verDistCore_eq_zero_of_idt_ne O _ (Equiv.swap id₀ id_k idt) c
        (fun q' v' x' a₁₂' r' => ?_) q v (f kFin) (ω kFin)
        ((fun j : {j : Fin u // j ≠ kFin} => f j.1),
          (fun j : {j : Fin u // j ≠ kFin} => ω j.1), w)
      change (permUnitary (swapIdTmpEquiv id₀ id_k) ψk).ofLp
        (q', v', _, r'.2.2, Equiv.swap id₀ id_k idt, c, _) = 0
      rw [permUnitary_apply]
      change ψk.ofLp (q', v', _, r'.2.2, Equiv.swap id₀ id_k (Equiv.swap id₀ id_k idt), c, _) = 0
      rw [Equiv.swap_apply_self, ih]
      split_ifs with hc
      · exfalso; exact hbase2 ⟨hc.1, hc.2.1⟩
      · rfl

/-- **Lemma `thm:hybrid_indist` (Counterfeiting, `main.tex:430-434, 727-735`)**:
for any polynomial-query counterfeiting adversary `A` against `simpleFQM P`, the difference
`|Pr[h0] - Pr[h1]|` between franchised and full verifiers is negligible in `λ`. -/
theorem lemma_hybrid_indist {P : SimpleParams} (A : SimpleCounterfeitAdv P) :
    Negligible (fun lam =>
      Real.toNNReal |simpleH0ExpectedWin A lam - simpleH1ExpectedWin A lam|) := by
  classical
  let id₀ : ∀ lam, Fin (P.N lam - P.C lam) := fun lam =>
    ⟨0, Nat.sub_pos_of_lt (P.C_lt_N lam)⟩
  let Wsim : ℕ → Type := fun lam => MultiVerW (P.N lam) (P.C lam) (P.m lam) (A.u lam) (A.W₀ lam)
  let eMW : ∀ lam, MultiVerW (P.N lam) (P.C lam) (P.m lam) (A.u lam) (A.W₀ lam) ≃
      (((Fin (A.u lam) → Vec (2 * P.m lam)) × A.W₀ lam) ×
        (Fin (P.N lam - P.C lam) × Bool × (Fin (A.u lam) → Bool × Bool))) := fun lam =>
    { toFun := fun p => ((p.1, p.2.1), (p.2.2.1, p.2.2.2.1, p.2.2.2.2))
      invFun := fun q => (q.1.1, q.1.2, q.2.1, q.2.2.1, q.2.2.2)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl }
  have hcirc : ∀ lam (keys : Fin (P.C lam) → SimpleSVK (2 * P.m lam)),
      ∃ U : ℕ → ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool (Wsim lam) →ₗᵢ[ℂ]
          ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool (Wsim lam),
        ∀ (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool)
          (ψA : EuclideanSpace ℂ (Vec (2 * P.m lam))),
          let ψ₀ : ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool (Wsim lam) :=
            WithLp.toLp 2 fun p =>
              if p.2.2.2.2.1 = id₀ lam ∧ p.2.2.2.2.2.1 = false ∧
                  p.2.2.2.2.2.2 = (fun _ => (false, false)) then
                (A.E lam keys ψA).ofLp (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
              else 0
          runValue phaseStep U ψ₀ O (A.T lam + 2 * A.u lam) =
            verMultiCircuit (id₀ lam) (A.ids lam keys) (A.u lam) le_rfl O
              (WithLp.toLp 2 fun p =>
                if p.2.2.2.2.1 = id₀ lam ∧ p.2.2.2.2.2.1 = false ∧
                    p.2.2.2.2.2.2 = (fun _ => (false, false)) then
                  (runValue phaseStep (A.U lam keys) (A.E lam keys ψA) O (A.T lam)).ofLp
                    (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
                else 0) := by
    intro lam keys
    obtain ⟨F1, hF1_circ, hF1_apply⟩ := isPhaseCircuit_liftRight_runValue
      (Aux := Fin (P.N lam - P.C lam) × Bool × (Fin (A.u lam) → Bool × Bool))
      (A.U lam keys) (A.T lam)
    have hF1_conj := isPhaseCircuit_equivConj (eMW lam) hF1_circ
    have hF2 := isPhaseCircuit_verMultiCircuit (m := P.m lam) (W₀ := A.W₀ lam)
      (id₀ lam) (A.ids lam keys) (A.u lam) le_rfl
    have htot := isPhaseCircuit_trans hF1_conj hF2
    obtain ⟨U, hU⟩ := isPhaseCircuit_exists_runValue htot
    refine ⟨U, fun O ψA => ?_⟩
    dsimp only
    rw [← hU]
    simp only [LinearIsometryEquiv.trans_apply]
    congr 1
    ext ⟨q, v, f, w, idt, c, ω⟩
    change (F1 O (equivUnitary _ _)).ofLp (q, v, (f, w), (idt, c, ω)) = _
    have harg : equivUnitary (Equiv.prodCongr (Equiv.refl _)
        (Equiv.prodCongr (Equiv.refl Bool) (eMW lam)))
        (WithLp.toLp 2 fun p =>
          if p.2.2.2.2.1 = id₀ lam ∧ p.2.2.2.2.2.1 = false ∧
              p.2.2.2.2.2.2 = (fun _ => (false, false)) then
            (A.E lam keys ψA).ofLp (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
          else 0) =
        WithLp.toLp 2 fun p =>
          if p.2.2.2 = (id₀ lam, false, fun _ => (false, false)) then
            (A.E lam keys ψA).ofLp (p.1, p.2.1, p.2.2.1)
          else 0 := by
      ext ⟨q', v', ⟨f', w'⟩, ⟨idt', c', ω'⟩⟩
      change (if idt' = id₀ lam ∧ c' = false ∧ ω' = (fun _ => (false, false)) then
        (A.E lam keys ψA).ofLp (q', v', f', w') else 0) = _
      simp [Prod.mk.injEq]
    rw [harg, hF1_apply O (A.E lam keys ψA) (id₀ lam, false, fun _ => (false, false))]
    simp [Prod.mk.injEq]
  let Ukey := fun lam keys => (hcirc lam keys).choose
  let hUkey := fun lam keys => (hcirc lam keys).choose_spec
  let Usim : ∀ lam, SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam) → ℕ →
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool (Wsim lam) →ₗᵢ[ℂ]
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool (Wsim lam) :=
    fun lam msk => Ukey lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk)
  let ψsim : ∀ lam, SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam) →
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool (Wsim lam) :=
    fun lam msk =>
      let keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
      WithLp.toLp 2 fun p =>
        if p.2.2.2.2.1 = id₀ lam ∧ p.2.2.2.2.2.1 = false ∧
            p.2.2.2.2.2.2 = (fun _ => (false, false)) then
          (A.E lam keys (subspaceState msk.A)).ofLp (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
        else 0
  let outSim : ∀ lam, SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam) →
      DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × Wsim lam → Bool :=
    fun lam _ p =>
      decide (2 ≤ #(Finset.univ.filter fun k : Fin (A.u lam) =>
        ((p.2.2.2.2.2.2 k).1 && (p.2.2.2.2.2.2 k).2) = true))
  have hψ_norm : ∀ lam msk, ‖ψsim lam msk‖ = 1 := by
    intro lam msk
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    have heq : ∑ p : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × Wsim lam,
        ‖(ψsim lam msk).ofLp p‖ ^ 2 =
        ‖A.E lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk) (subspaceState msk.A)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      let eP : (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × Wsim lam) ≃
          ((DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
            (Fin (A.u lam) → Vec (2 * P.m lam)) × A.W₀ lam) ×
            (Fin (P.N lam - P.C lam) × Bool × (Fin (A.u lam) → Bool × Bool))) :=
        { toFun := fun p => ((p.1, p.2.1, p.2.2.1, p.2.2.2.1), (p.2.2.2.2.1, p.2.2.2.2.2))
          invFun := fun q => (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2.1, q.2.2)
          left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩⟩ => rfl }
      rw [← Fintype.sum_equiv eP.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine sum_congr rfl fun p₁ _ => ?_
      rw [sum_eq_single (id₀ lam, false, fun _ => (false, false))
        (fun a _ hne => by
          have hnot : ¬ (a.1 = id₀ lam ∧ a.2.1 = false ∧ a.2.2 = fun _ => (false, false)) := by
            rintro ⟨h1, h2, h3⟩; exact hne (Prod.ext h1 (Prod.ext h2 h3))
          change ‖if a.1 = id₀ lam ∧ a.2.1 = false ∧ a.2.2 = fun _ => (false, false) then _
            else 0‖ ^ 2 = 0
          simp [hnot])
        (fun h => absurd (mem_univ _) h)]
      change ‖if id₀ lam = id₀ lam ∧ false = false ∧
          (fun _ : Fin (A.u lam) => (false, false)) = fun _ => (false, false) then
            (A.E lam _ (subspaceState msk.A)).ofLp p₁ else 0‖ ^ 2 = _
      simp
    rw [heq, (A.E lam _).norm_map, norm_subspaceState, one_pow]
  have hprob_eq : ∀ lam msk (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool)
      (V W : Fin (P.N lam - P.C lam) → SubspaceZ2 (2 * P.m lam)),
      (∀ id x, O (id, false, x) = true ↔ x ∈ orthComplement (W id)) →
      (∀ id x, O (id, true, x) = true ↔ x ∈ orthComplement (V id)) →
      algAcceptProb phaseStep (Usim lam msk) (ψsim lam msk) (outSim lam msk) O
          (A.T lam + 2 * A.u lam) =
        ∑ ω : Fin (A.u lam) → Bool × Bool with
            2 ≤ #(Finset.univ.filter fun k : Fin (A.u lam) => ((ω k).1 && (ω k).2) = true),
          ‖branchMultiOpAux (A.ids lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk))
            V W ω (A.u lam) le_rfl
            (reassocMultiState (runValue phaseStep
              (A.U lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk))
              (A.E lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk) (subspaceState msk.A))
              O (A.T lam)))‖ ^ 2 := by
    intro lam msk O V W hO0 hO1
    set keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
    set Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A)) O (A.T lam)
    rw [algAcceptProb_eq, hUkey lam keys O (subspaceState msk.A)]
    let eOut : (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × Wsim lam) ≃
        ((Fin (A.u lam) → Bool × Bool) ×
          ((Fin (A.u lam) → Vec (2 * P.m lam)) ×
            (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × A.W₀ lam)) ×
          (Fin (P.N lam - P.C lam) × Bool)) :=
      { toFun := fun p => (p.2.2.2.2.2.2, ((p.2.2.1, p.1, p.2.1, p.2.2.2.1),
          (p.2.2.2.2.1, p.2.2.2.2.2.1)))
        invFun := fun q => (q.2.1.2.1, q.2.1.2.2.1, q.2.1.1, q.2.1.2.2.2, q.2.2.1, q.2.2.2, q.1)
        left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩⟩ => rfl }
    rw [sum_filter, ← Fintype.sum_equiv eOut.symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
      sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hwin : 2 ≤ #(Finset.univ.filter fun k : Fin (A.u lam) =>
        ((ω k).1 && (ω k).2) = true)
    · simp only [hwin, ↓reduceIte]
      rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun ⟨f, q, v, w⟩ _ => ?_
      rw [sum_eq_single (id₀ lam, false)
        (fun a _ hne => by
          have hout : outSim lam msk (eOut.symm (ω, (f, q, v, w), a)) = true := by
            dsimp only [outSim, eOut]; exact decide_eq_true hwin
          split_ifs
          change ‖(verMultiCircuit (id₀ lam) (A.ids lam keys) (A.u lam) le_rfl O _).ofLp
            (q, v, f, w, a.1, a.2, ω)‖ ^ 2 = 0
          rw [verMultiCircuit_apply (id₀ lam) (A.ids lam keys) O V W hO0 hO1 Φ (A.u lam) le_rfl]
          split_ifs with hc
          · exact absurd (Prod.ext hc.1 hc.2.1) hne
          · simp)
        (fun h => absurd (mem_univ _) h)]
      have hout : outSim lam msk (eOut.symm (ω, (f, q, v, w), id₀ lam, false)) = true := by
        dsimp only [outSim, eOut]; exact decide_eq_true hwin
      split_ifs
      change ‖(verMultiCircuit (id₀ lam) (A.ids lam keys) (A.u lam) le_rfl O _).ofLp
        (q, v, f, w, id₀ lam, false, ω)‖ ^ 2 = _
      rw [verMultiCircuit_apply (id₀ lam) (A.ids lam keys) O V W hO0 hO1 Φ (A.u lam) le_rfl]
      split_ifs with hc
      · rfl
      · exact absurd ⟨rfl, rfl, fun j hj => absurd hj (not_le_of_gt j.isLt)⟩ hc
    · simp only [hwin, ↓reduceIte]
      refine sum_eq_zero fun x _ => ?_
      have hout : outSim lam msk (eOut.symm (ω, x)) ≠ true := by
        dsimp only [outSim, eOut]
        intro hd
        exact hwin (of_decide_eq_true hd)
      split_ifs with ho
      · exact absurd ho hout
      · rfl
  have hfull_eq : ∀ lam msk,
      distProbFull phaseStep (Usim lam msk) (ψsim lam msk) (outSim lam msk) msk.A
        (A.T lam + 2 * A.u lam) = simpleH1WinProb A lam msk := by
    intro lam msk
    rw [distProbFull_eq, simpleH1WinProb_eq, fullMultiAcceptProb_eq]
    rw [hprob_eq lam msk (oFull msk.A) (fun _ => msk.A) (fun _ => orthComplement msk.A)
      (fun id x => by rw [oFull_false_eq_true_iff, orthComplement_orthComplement])
      (fun id x => oFull_true_eq_true_iff msk.A id x)]
    refine sum_congr rfl fun ω _ => ?_
    have hop : ∀ k (hk : k ≤ A.u lam),
        branchMultiOpAux (W₀ := A.W₀ lam)
          (A.ids lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk))
          (fun _ => msk.A) (fun _ => orthComplement msk.A) ω k hk =
        fullVerMultiOpAux msk.A ω k hk := by
      intro k hk
      induction k with
      | zero => rw [branchMultiOpAux_zero, fullVerMultiOpAux_zero]
      | succ k ih =>
        rw [branchMultiOpAux_succ, fullVerMultiOpAux_succ, ih (Nat.le_of_succ_le hk)]
    rw [fullVerMultiOp_eq, hop (A.u lam) le_rfl]
  have hfran_eq : ∀ lam msk (M : stabilizerGroup msk.A),
      algAcceptProb phaseStep (Usim lam msk) (ψsim lam msk) (outSim lam msk)
        (oFran (P.C lam) (applyMatrix (P.C lam) msk M)) (A.T lam + 2 * A.u lam) =
        simpleH0WinProb A lam (applyMatrix (P.C lam) msk M) := by
    intro lam msk M
    set msk' := applyMatrix (P.C lam) msk M
    have hkeys : advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk' =
        advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk :=
      advKeys_applyMatrix (le_of_lt (P.C_lt_N lam)) msk M
    have hA : msk'.A = msk.A := applyMatrix_A (P.C lam) msk M
    have hUeq : Usim lam msk = Usim lam msk' := by simp [Usim, hkeys]
    have hψeq : ψsim lam msk = ψsim lam msk' := by simp [ψsim, hkeys, hA]
    have houtEq : outSim lam msk = outSim lam msk' := rfl
    rw [hUeq, hψeq, houtEq, simpleH0WinProb_eq]
    exact hprob_eq lam msk' (oFran (P.C lam) msk')
      (fun id => userSubspaceV msk' ⟨id.1, by have := id.isLt; omega⟩)
      (fun id => userSubspaceW msk' ⟨id.1, by have := id.isLt; omega⟩)
      (fun id x => oFran_false_eq_true_iff (C := P.C lam) msk' id x)
      (fun id x => oFran_true_eq_true_iff (C := P.C lam) msk' id x)
  have hT_poly : Cslib.PolynomiallyBounded (fun lam => A.T lam + 2 * A.u lam) :=
    Cslib.PolynomiallyBounded.add A.T_poly
      (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 2) A.u_poly)
  have hdist := thm_dist_adv P (fun _ => Bool) Wsim (fun _ => phaseStep) Usim ψsim hψ_norm outSim
    (fun lam => A.T lam + 2 * A.u lam) hT_poly
  refine negligible_of_le hdist fun lam => ?_
  rw [Real.toNNReal_le_iff_le_coe]
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  have : Finite (SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) :=
    finite_simpleMSK (P.N lam) (2 * P.m lam) (P.t lam)
  let : Fintype (SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) := Fintype.ofFinite _
  set p := simpleSetupPMF (P.N lam) (2 * P.m lam) (P.t lam) (by have := P.m_pos lam; omega)
  have h0_eq : simpleH0ExpectedWin A lam =
      ∑ msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam),
        (p msk).toReal * distProbFran (P.C lam) phaseStep (Usim lam msk) (ψsim lam msk)
          (outSim lam msk) msk (A.T lam + 2 * A.u lam) := by
    rw [simpleH0ExpectedWin_eq, expected_simpleSetupPMF_eq_avg_applyMatrix (C := P.C lam),
      tsum_fintype]
    refine sum_congr rfl fun msk _ => ?_
    congr 1
    rw [distProbFran_eq]
    let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
    refine sum_congr rfl fun M _ => ?_
    rw [hfran_eq lam msk M]
  have h1_eq : simpleH1ExpectedWin A lam =
      ∑ msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam),
        (p msk).toReal * distProbFull phaseStep (Usim lam msk) (ψsim lam msk)
          (outSim lam msk) msk.A (A.T lam + 2 * A.u lam) := by
    rw [simpleH1ExpectedWin_eq, tsum_fintype]
    refine sum_congr rfl fun msk _ => ?_
    rw [hfull_eq lam msk]
  rw [h0_eq, h1_eq, tsum_fintype, ← sum_sub_distrib]
  calc |∑ msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam),
          ((p msk).toReal * distProbFran (P.C lam) phaseStep (Usim lam msk) (ψsim lam msk)
            (outSim lam msk) msk (A.T lam + 2 * A.u lam) -
           (p msk).toReal * distProbFull phaseStep (Usim lam msk) (ψsim lam msk)
            (outSim lam msk) msk.A (A.T lam + 2 * A.u lam))|
      ≤ ∑ msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam),
          |(p msk).toReal * distProbFran (P.C lam) phaseStep (Usim lam msk) (ψsim lam msk)
            (outSim lam msk) msk (A.T lam + 2 * A.u lam) -
           (p msk).toReal * distProbFull phaseStep (Usim lam msk) (ψsim lam msk)
            (outSim lam msk) msk.A (A.T lam + 2 * A.u lam)| := abs_sum_le_sum_abs _ _
    _ = ∑ msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam),
          (p msk).toReal * distAdv (P.C lam) phaseStep (Usim lam msk) (ψsim lam msk)
            (outSim lam msk) msk (A.T lam + 2 * A.u lam) := by
        refine sum_congr rfl fun msk _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, distAdv_eq, abs_sub_comm]

end Papers.arxiv_2110_09733
