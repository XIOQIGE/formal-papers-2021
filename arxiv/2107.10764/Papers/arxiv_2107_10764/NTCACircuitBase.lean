module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naixu Guo, Kosuke Mitarai, Keisuke Fujii,
   "Nonlinear transformation of complex amplitudes via quantum singular value transformation",
   arXiv:2107.10764, https://arxiv.org/abs/2107.10764. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10764.UniformSuperpos
public import Papers.arxiv_2107_10764.QSVTLemma
public import Papers.arxiv_2107_10764.BlockEncodingAmplitudes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NTCA Circuit Primitives: Shared `W`/`W'` and Controlled QSVT Loops

This module provides the shared building blocks for the complex (`5`-ancilla) and real
(`3`-ancilla) NTCA preparation circuits of Fig. 3 (`main.tex:290-357`):

1. Eigenvalue polynomial action (`aeval_mulVec_of_eigenvec`) and clean-ancilla circuit embedding
   (`implementsWithAncillas_embed_oracle`, `implementsWithAncillas_embed_zero`).
2. Shared `0-ctrl-W + 1-ctrl-W'` unitary and `1`-`ctrl-U` circuit (`ntcaSharedWCircuit`,
   `matrix_ntcaSharedWCircuit`).
3. Wire embeddings on `5 + (2 * n + 1)` qubits (`ntcaInner4Emb`, `ntcaSplitPQ`, `ntcaWEmb`,
   `ntcaG1Emb`, `ntcaG2Emb`, `ntcaAdEmb`), the `4 m`-call controlled QSVT loop
   (`ntcaQsvtLoopCircuit`), and the block-diagonal `0-ctrl-𝒫 + 1-ctrl-𝒬` factorization
   (`ntca_ctrlPQ_action`).
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator

/-! ### Eigenvalue Polynomial Action and Clean-Ancilla Circuit Embedding -/

/-- If `v` is an eigenvector of `A` with eigenvalue `lam`, then `v` is an eigenvector of `P(A)`
with eigenvalue `P.eval lam`. -/
theorem aeval_mulVec_of_eigenvec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) (lam : ℂ) (hv : A *ᵥ v = lam • v) (P : ℂ[X]) :
    Polynomial.aeval A P *ᵥ v = P.eval lam • v := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, ihp, ihq]
  | monomial n c =>
    have hpow : ∀ k : ℕ, A ^ k *ᵥ v = lam ^ k • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, mul_comm,
          ← pow_succ']
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow, smul_smul]

/-- Embedding of `k + r` wires into `M + s` wires (`r ≤ s`) mapping the `k` main wires along
`e : Fin k ↪ Fin M` and the `r` work ancillas to the first `r` of the `s` work ancillas. -/
def embedWithAnc {k M r s : ℕ} (hr : r ≤ s) (e : Fin k ↪ Fin M) :
    Fin (k + r) ↪ Fin (M + s) :=
  (liftWorkAncEmb (s := r) e).trans (Fin.castLEEmb (Nat.add_le_add_left hr M))

private theorem circuit_mapWires_comp {w₁ w₂ w₃ : ℕ} (e₁ : Fin w₁ ↪ Fin w₂)
    (e₂ : Fin w₂ ↪ Fin w₃) (C : Circuit w₁) :
    Circuit.mapWires e₂ (Circuit.mapWires e₁ C) = Circuit.mapWires (e₁.trans e₂) C := by
  induction C with
  | nil => rfl
  | cons g gs ih =>
    simp only [Circuit.mapWires, List.map_cons, PlacedGate.mapWires] at ih ⊢
    refine congrArg₂ List.cons ?_ ih
    cases g; rfl

/-- Lift any circuit cleanly implementing `G : Gate k` with `r` work ancillas into `M + s` wires
(`r ≤ s`) along `e : Fin k ↪ Fin M`, cleanly implementing `place e G : Gate M`. -/
theorem implementsWithAncillas_embed {k M r s : ℕ} (hr : r ≤ s) (e : Fin k ↪ Fin M)
    {C : Circuit (k + r)} {G : Gate k} (hC : ImplementsWithAncillas C G) :
    ImplementsWithAncillas (Circuit.mapWires (embedWithAnc hr e) C) (place e G) := by
  rw [embedWithAnc, ← circuit_mapWires_comp]
  exact (hC.placeLift e).padAncillas hr

/-- Lift an `OracleCircuit` implementing `G : Gate k` with `r` work ancillas into `M + s` wires
(`r ≤ s`) along `e : Fin k ↪ Fin M`. -/
theorem implementsWithAncillas_embed_oracle {m k M r s : ℕ} (hr : r ≤ s) (e : Fin k ↪ Fin M)
    (U : Gate m) {C : OracleCircuit m (k + r)} {G : Gate k}
    (hC : ImplementsWithAncillas (OracleCircuit.toCircuit U C) G) :
    ImplementsWithAncillas
      (OracleCircuit.toCircuit U (OracleCircuit.mapWires (embedWithAnc hr e) C)) (place e G) := by
  rw [OracleCircuit.toCircuit_mapWires]
  exact implementsWithAncillas_embed hr e hC

/-- Lift a `0`-ancilla `OracleCircuit` whose matrix equals `G : Gate k` into `M + s` wires along
`e : Fin k ↪ Fin M`. -/
theorem implementsWithAncillas_embed_zero {m k M s : ℕ} (e : Fin k ↪ Fin M)
    (U : Gate m) {C : OracleCircuit m k} {G : Gate k}
    (hC : (OracleCircuit.toCircuit U C).matrix = G) :
    ImplementsWithAncillas
      (OracleCircuit.toCircuit U (OracleCircuit.mapWires (e.trans (Fin.castAddEmb s)) C))
      (place e G) := by
  have h0 : ImplementsWithAncillas (s := 0) (OracleCircuit.toCircuit U C) G :=
    implementsWithAncillas_zero hC
  have h1 := implementsWithAncillas_embed_oracle (Nat.zero_le s) e U h0
  have hemb : embedWithAnc (Nat.zero_le s) e = e.trans (Fin.castAddEmb s) := by
    ext i
    have hi : i = Fin.castAdd 0 i := rfl
    rw [hi, embedWithAnc, Function.Embedding.trans_apply, liftWorkAncEmb_castAdd]
    rfl
  rwa [hemb] at h1

/-- Placing a gate along the identity embedding leaves it unchanged. -/
theorem place_refl_eq {m : ℕ} (G : Gate m) :
    place (Function.Embedding.refl (Fin m)) G = G := by
  apply Subtype.ext; ext y x
  have hall : ∀ j, (¬∃ i, Function.Embedding.refl (Fin m) i = j) → y j = x j :=
    fun j hj ↦ absurd ⟨j, rfl⟩ hj
  simp only [place_apply, eq_true hall, ↓reduceIte]; rfl

/-! ### Shared `0-ctrl-W + 1-ctrl-W'` Circuit (`1` `ctrl-U` call, `O(n)` elementary gates) -/

/-- Two-qubit controlled-`S` gate `diag(1, 1, 1, i)` on `2` qubits. -/
noncomputable def ctrlSGate : Gate 2 :=
  diagGate (fun z : Fin 2 → Bool ↦ if z 0 && z 1 then Complex.I else 1)
    (fun z ↦ by cases z 0 <;> cases z 1 <;> simp)

private theorem ctrlSGate_apply (y x : Fin 2 → Bool) :
    (ctrlSGate : Matrix _ _ ℂ) y x =
      if y = x then (if x 0 && x 1 then Complex.I else 1) else 0 := by
  by_cases h : y = x
  · subst h; simp [ctrlSGate, diagGate_apply]
  · simp [ctrlSGate, diagGate_apply, h]

/-- Shared `0-ctrl-W + 1-ctrl-W'` unitary on `1 + (2 * n + 1)` qubits: applies `bcaWGate n U false`
(`W`) when wire `0` is `false` and `bcaWGate n U true` (`W'`) when wire `0` is `true`. -/
noncomputable def ntcaSharedWGate (n : ℕ) (U : Gate n) : Gate (1 + (2 * n + 1)) :=
  let m := 2 * n + 1
  let M : Matrix (Fin (1 + m) → Bool) (Fin (1 + m) → Bool) ℂ :=
    Matrix.of fun y x ↦
      if (splitBitsEquiv 1 m y).1 = (splitBitsEquiv 1 m x).1 then
        (bcaWGate n U (x 0) : Matrix _ _ ℂ) (splitBitsEquiv 1 m y).2 (splitBitsEquiv 1 m x).2
      else 0
  ⟨M, by
    change M ∈ Matrix.unitaryGroup (Fin (1 + m) → Bool) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [M, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [← (splitBitsEquiv 1 m).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    by_cases hp : (splitBitsEquiv 1 m y).1 = (splitBitsEquiv 1 m x).1
    · rw [Finset.sum_eq_single (splitBitsEquiv 1 m x).1]
      · simp only [hp, ↓reduceIte]
        have h0_eq : ∀ r, ((splitBitsEquiv 1 m).symm ((splitBitsEquiv 1 m x).1, r)) 0 = x 0 :=
          fun r ↦ congrFun (congrArg Prod.fst ((splitBitsEquiv 1 m).apply_symm_apply
            ((splitBitsEquiv 1 m x).1, r))) 0
        simp_rw [h0_eq]
        have hW := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp
          (bcaWGate n U (x 0)).2) (splitBitsEquiv 1 m y).2) (splitBitsEquiv 1 m x).2
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] at hW
        rw [hW]
        refine if_congr ⟨fun h2 ↦ (splitBitsEquiv 1 m).injective (Prod.ext hp h2),
          fun h ↦ by rw [h]⟩ rfl rfl
      · intro p _ hpx; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [Ne.symm hpx]
      · simp
    · have hyx : y ≠ x := fun h ↦ hp (by rw [h])
      simp only [hyx, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : (splitBitsEquiv 1 m y).1 = p
      · have h2 : (splitBitsEquiv 1 m x).1 ≠ p := fun h ↦ hp (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]⟩

/-- Matrix entries of `ntcaSharedWGate`. -/
theorem ntcaSharedWGate_apply (n : ℕ) (U : Gate n) (y x : Fin (1 + (2 * n + 1)) → Bool) :
    (ntcaSharedWGate n U : Matrix _ _ ℂ) y x =
      if (splitBitsEquiv 1 (2 * n + 1) y).1 = (splitBitsEquiv 1 (2 * n + 1) x).1 then
        (bcaWGate n U (x 0) : Matrix _ _ ℂ)
          (splitBitsEquiv 1 (2 * n + 1) y).2 (splitBitsEquiv 1 (2 * n + 1) x).2
      else 0 := by
  rfl

/-- Explicit `OracleCircuit` implementing `ntcaSharedWGate n U` on `1 + (2 * n + 1)` qubits using
exact `0` direct oracle calls, `1` `ctrl-U` call, `0` work ancillas, and `≤ 15 * n + 5` elementary
1- and 2-qubit gates. -/
noncomputable def ntcaSharedWCircuit (n : ℕ) : OracleCircuit n (1 + (2 * n + 1)) :=
  let pref : OracleCircuit n (2 * n + 1) :=
    [elemGate1 Gate.hadamard (bWire n),
     elemGate1 Gate.not (bWire n),
     .ctrlOracle false (bcaCtrlUWires n),
     elemGate1 Gate.not (bWire n)] ++ bcaToffoliCopyCircuit n
  let hne : (0 : Fin (1 + (2 * n + 1))) ≠ Fin.natAdd 1 (bWire n) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  OracleCircuit.mapWires (Fin.natAddEmb 1) pref ++
  [elemGate2 ctrlSGate 0 (Fin.natAdd 1 (bWire n)) hne] ++
  [elemGate1 Gate.hadamard (Fin.natAdd 1 (bWire n))]

/-- `ntcaSharedWCircuit` uses zero direct oracle calls. -/
@[simp] theorem oracleCount_ntcaSharedWCircuit (n : ℕ) :
    OracleCircuit.oracleCount (ntcaSharedWCircuit n) = 0 := by
  simp [ntcaSharedWCircuit]

/-- `ntcaSharedWCircuit` uses exact `1` controlled oracle call. -/
@[simp] theorem ctrlOracleCount_ntcaSharedWCircuit (n : ℕ) :
    OracleCircuit.ctrlOracleCount (ntcaSharedWCircuit n) = 1 := by
  simp [ntcaSharedWCircuit]

/-- `ntcaSharedWCircuit` uses at most `15 * n + 5` elementary gates. -/
theorem elemCount_ntcaSharedWCircuit (n : ℕ) :
    OracleCircuit.elemCount (ntcaSharedWCircuit n) ≤ 15 * n + 5 := by
  simp only [ntcaSharedWCircuit, OracleCircuit.elemCount_append, OracleCircuit.elemCount_mapWires,
    elemCount_cons_elemGate1, elemCount_cons_elemGate2, OracleCircuit.elemCount_cons_ctrlOracle,
    OracleCircuit.elemCount_nil, elemCount_bcaToffoliCopyCircuit]
  omega

/-- Exact matrix correctness of `ntcaSharedWCircuit`. -/
theorem matrix_ntcaSharedWCircuit (n : ℕ) (U : Gate n) :
    (OracleCircuit.toCircuit U (ntcaSharedWCircuit n)).matrix = ntcaSharedWGate n U := by
  let pref : OracleCircuit n (2 * n + 1) :=
    [elemGate1 Gate.hadamard (bWire n),
     elemGate1 Gate.not (bWire n),
     .ctrlOracle false (bcaCtrlUWires n),
     elemGate1 Gate.not (bWire n)] ++ bcaToffoliCopyCircuit n
  let P : Gate (2 * n + 1) := (OracleCircuit.toCircuit U pref).matrix
  let H : Gate (2 * n + 1) := place (wire1 (bWire n)) Gate.hadamard
  let S : Gate (2 * n + 1) := place (wire1 (bWire n)) gateS
  have hW_eq : ∀ b : Bool, bcaWGate n U b = H * (if b then S else 1) * P :=
    fun b ↦ bcaWGate_decomp n U b
  have hnat_lift : ∀ (G : Gate (2 * n + 1)) (y x : Fin (1 + (2 * n + 1)) → Bool),
      (place (Fin.natAddEmb 1) G : Matrix _ _ ℂ) y x =
        if (splitBitsEquiv 1 (2 * n + 1) y).1 = (splitBitsEquiv 1 (2 * n + 1) x).1 then
          (G : Matrix _ _ ℂ) (splitBitsEquiv 1 (2 * n + 1) y).2 (splitBitsEquiv 1 (2 * n + 1) x).2
        else 0 := fun G y x ↦ by
    rw [place_apply]
    have hiff : (∀ j : Fin (1 + (2 * n + 1)), (¬∃ i, Fin.natAddEmb 1 i = j) → y j = x j) ↔
        (splitBitsEquiv 1 (2 * n + 1) y).1 = (splitBitsEquiv 1 (2 * n + 1) x).1 := by
      constructor
      · intro h; ext i; rw [Subsingleton.elim i 0]
        exact h 0 (by rintro ⟨r, hr⟩; have := congrArg Fin.val hr; simp at this)
      · intro hp j hj
        by_cases hj0 : j.1 = 0
        · have : j = 0 := Fin.ext hj0; rw [this]; exact congrFun hp 0
        · exact absurd ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩ hj
    by_cases hp : (splitBitsEquiv 1 (2 * n + 1) y).1 = (splitBitsEquiv 1 (2 * n + 1) x).1
    · simp only [eq_true (hiff.mpr hp), hp, ↓reduceIte]; rfl
    · simp only [eq_false (hiff.not.mpr hp), hp, ↓reduceIte]
  have hCS_mat : ∀ (hne : (0 : Fin (1 + (2 * n + 1))) ≠ Fin.natAdd 1 (bWire n))
      (y x : Fin (1 + (2 * n + 1)) → Bool),
      (place (wire2 0 (Fin.natAdd 1 (bWire n)) hne) ctrlSGate : Matrix _ _ ℂ) y x =
        if (splitBitsEquiv 1 (2 * n + 1) y).1 = (splitBitsEquiv 1 (2 * n + 1) x).1 then
          ((if x 0 then S else 1 : Gate (2 * n + 1)) : Matrix _ _ ℂ)
            (splitBitsEquiv 1 (2 * n + 1) y).2 (splitBitsEquiv 1 (2 * n + 1) x).2
        else 0 := fun hne y x ↦ by
    rw [place_apply, ctrlSGate_apply]
    have hS_ent : ∀ u v : Fin (2 * n + 1) → Bool,
        (S : Matrix _ _ ℂ) u v = if u = v then (if v (bWire n) then Complex.I else 1) else 0 :=
      fun u v ↦ by
        have h := congrFun (congrArg WithLp.ofLp (eval_place_gateS_ket (bWire n) v)) u
        simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
        rw [h]
        cases v (bWire n) <;> simp [ket_apply]
    by_cases hyx : y = x
    · subst hyx
      have h0 : (y ∘ wire2 0 (Fin.natAdd 1 (bWire n)) hne) 0 = y 0 := by
        simp [wire2_zero]
      have hb : (y ∘ wire2 0 (Fin.natAdd 1 (bWire n)) hne) 1 = y (Fin.natAdd 1 (bWire n)) := by
        simp [wire2_one]
      simp only [↓reduceIte, h0, hb]
      cases hy0 : y 0
      · simp [OneMemClass.coe_one]
      · simp [hS_ent]
    · have hnot : ¬((∀ j, (¬∃ i, wire2 0 (Fin.natAdd 1 (bWire n)) hne i = j) → y j = x j) ∧
          y ∘ wire2 0 (Fin.natAdd 1 (bWire n)) hne = x ∘ wire2 0 (Fin.natAdd 1 (bWire n)) hne) := by
        rintro ⟨hoff, hon⟩
        apply hyx; ext j
        by_cases hj : ∃ i, wire2 0 (Fin.natAdd 1 (bWire n)) hne i = j
        · obtain ⟨i, rfl⟩ := hj; exact congrFun hon i
        · exact hoff j hj
      have hLHS : (if ∀ j, (¬∃ i, wire2 0 (Fin.natAdd 1 (bWire n)) hne i = j) → y j = x j then
          if y ∘ wire2 0 (Fin.natAdd 1 (bWire n)) hne =
              x ∘ wire2 0 (Fin.natAdd 1 (bWire n)) hne then
            if (x ∘ wire2 0 (Fin.natAdd 1 (bWire n)) hne) 0 &&
                (x ∘ wire2 0 (Fin.natAdd 1 (bWire n)) hne) 1 then Complex.I else 1
          else 0 else 0) = 0 := by
        by_cases h1 : ∀ j, (¬∃ i, wire2 0 (Fin.natAdd 1 (bWire n)) hne i = j) → y j = x j
        · have h2 : y ∘ wire2 0 (Fin.natAdd 1 (bWire n)) hne ≠
              x ∘ wire2 0 (Fin.natAdd 1 (bWire n)) hne := fun h ↦ hnot ⟨h1, h⟩
          simp only [eq_true h1, h2, ↓reduceIte]
        · simp only [eq_false h1, ↓reduceIte]
      rw [hLHS]; symm
      by_cases hp : (splitBitsEquiv 1 (2 * n + 1) y).1 = (splitBitsEquiv 1 (2 * n + 1) x).1
      · have hne2 : (splitBitsEquiv 1 (2 * n + 1) y).2 ≠ (splitBitsEquiv 1 (2 * n + 1) x).2 :=
          fun h2 ↦ hyx ((splitBitsEquiv 1 (2 * n + 1)).injective (Prod.ext hp h2))
        simp only [hp, ↓reduceIte]
        cases x 0 <;> simp [hS_ent, hne2, OneMemClass.coe_one]
      · simp only [hp, ↓reduceIte]
  have hmul_block : ∀ (A B : Gate (1 + (2 * n + 1))) (F G : Bool → Gate (2 * n + 1)),
      (∀ y x, (A : Matrix _ _ ℂ) y x =
        if (splitBitsEquiv 1 (2 * n + 1) y).1 = (splitBitsEquiv 1 (2 * n + 1) x).1 then
          (F (x 0) : Matrix _ _ ℂ)
            (splitBitsEquiv 1 (2 * n + 1) y).2 (splitBitsEquiv 1 (2 * n + 1) x).2 else 0) →
      (∀ y x, (B : Matrix _ _ ℂ) y x =
        if (splitBitsEquiv 1 (2 * n + 1) y).1 = (splitBitsEquiv 1 (2 * n + 1) x).1 then
          (G (x 0) : Matrix _ _ ℂ)
            (splitBitsEquiv 1 (2 * n + 1) y).2 (splitBitsEquiv 1 (2 * n + 1) x).2 else 0) →
      ∀ y x, ((A * B : Gate (1 + (2 * n + 1))) : Matrix _ _ ℂ) y x =
        if (splitBitsEquiv 1 (2 * n + 1) y).1 = (splitBitsEquiv 1 (2 * n + 1) x).1 then
          ((F (x 0) * G (x 0) : Gate (2 * n + 1)) : Matrix _ _ ℂ)
            (splitBitsEquiv 1 (2 * n + 1) y).2 (splitBitsEquiv 1 (2 * n + 1) x).2 else 0 := by
    intro A B F G hA hB y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, hA, hB]
    rw [← (splitBitsEquiv 1 (2 * n + 1)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    by_cases hp : (splitBitsEquiv 1 (2 * n + 1) y).1 = (splitBitsEquiv 1 (2 * n + 1) x).1
    · simp only [hp, ↓reduceIte]
      rw [Finset.sum_eq_single (splitBitsEquiv 1 (2 * n + 1) x).1]
      · simp only [↓reduceIte]
        have h0_eq : ∀ r, ((splitBitsEquiv 1 (2 * n + 1)).symm
            ((splitBitsEquiv 1 (2 * n + 1) x).1, r)) 0 = x 0 :=
          fun r ↦ congrFun (congrArg Prod.fst ((splitBitsEquiv 1 (2 * n + 1)).apply_symm_apply
            ((splitBitsEquiv 1 (2 * n + 1) x).1, r))) 0
        simp_rw [h0_eq]
      · intro p _ hpx; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [hpx]
      · simp
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : (splitBitsEquiv 1 (2 * n + 1) y).1 = p
      · have h2 : p ≠ (splitBitsEquiv 1 (2 * n + 1) x).1 := fun h ↦ hp (h1.trans h)
        simp [h1, h2]
      · simp [h1]
  have hH_pl : place (wire1 (Fin.natAdd 1 (bWire n))) Gate.hadamard =
      place (Fin.natAddEmb 1) H := by
    have hcomp : wire1 (Fin.natAdd 1 (bWire n)) = (wire1 (bWire n)).trans (Fin.natAddEmb 1) := by
      ext i; simp [wire1_apply]
    rw [hcomp]
    apply Subtype.ext; ext y x
    simp only [place_apply, H]
    have hiff : (∀ j, (¬∃ i, ((wire1 (bWire n)).trans (Fin.natAddEmb 1)) i = j) → y j = x j) ↔
        (∀ j, (¬∃ i, Fin.natAddEmb 1 i = j) → y j = x j) ∧
        (∀ j, (¬∃ i, wire1 (bWire n) i = j) →
          (y ∘ Fin.natAddEmb 1) j = (x ∘ Fin.natAddEmb 1) j) := by
      constructor
      · intro h
        refine ⟨fun j hj ↦ h j (fun ⟨i, hi⟩ ↦ hj ⟨wire1 (bWire n) i, hi⟩),
          fun j hj ↦ h (Fin.natAdd 1 j) (fun ⟨i, hi⟩ ↦ hj ⟨i, Fin.natAdd_injective _ _ hi⟩)⟩
      · rintro ⟨h1, h2⟩ j hj
        by_cases hj0 : j.1 = 0
        · exact h1 j (by rintro ⟨r, hr⟩; have := congrArg Fin.val hr; simp at this; omega)
        · have hjeq : j = Fin.natAdd 1 ⟨j.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hjeq]
          exact h2 ⟨j.1 - 1, by omega⟩ (fun ⟨i, hi⟩ ↦ hj ⟨i, by
            rw [hjeq, Function.Embedding.trans_apply, hi]; rfl⟩)
    by_cases h1 : ∀ j, (¬∃ i, Fin.natAddEmb 1 i = j) → y j = x j
    · by_cases h2 : ∀ j, (¬∃ i, wire1 (bWire n) i = j) →
          (y ∘ Fin.natAddEmb 1) j = (x ∘ Fin.natAddEmb 1) j
      · simp only [eq_true (hiff.mpr ⟨h1, h2⟩), eq_true h1, eq_true h2, ↓reduceIte]; rfl
      · have hnot : ¬∀ j, (¬∃ i, ((wire1 (bWire n)).trans (Fin.natAddEmb 1)) i = j) → y j = x j :=
          fun h ↦ h2 (hiff.mp h).2
        simp only [eq_false hnot, eq_true h1, eq_false h2, ↓reduceIte]
    · have hnot : ¬∀ j, (¬∃ i, ((wire1 (bWire n)).trans (Fin.natAddEmb 1)) i = j) → y j = x j :=
        fun h ↦ h1 (hiff.mp h).1
      simp only [eq_false hnot, eq_false h1, ↓reduceIte]
  have hpref_mat :
      (OracleCircuit.toCircuit U (OracleCircuit.mapWires (Fin.natAddEmb 1) pref)).matrix =
        place (Fin.natAddEmb 1) P := by
    rw [OracleCircuit.toCircuit_mapWires]
    apply Subtype.ext; ext y x
    rw [Circuit.matrix_mapWires, place_apply]
    have hiff : AgreeOff (Fin.natAddEmb 1) y x ↔
        ∀ j, (¬∃ i, Fin.natAddEmb 1 i = j) → y j = x j := by
      simp [AgreeOff]
    by_cases h : AgreeOff (Fin.natAddEmb 1) y x
    · simp only [h, eq_true (hiff.mp h), ↓reduceIte]; rfl
    · simp only [h, eq_false (hiff.not.mp h), ↓reduceIte]
  have hne : (0 : Fin (1 + (2 * n + 1))) ≠ Fin.natAdd 1 (bWire n) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  apply Subtype.ext; ext y x
  change ((OracleCircuit.toCircuit U (OracleCircuit.mapWires (Fin.natAddEmb 1) pref ++
    [elemGate2 ctrlSGate 0 (Fin.natAdd 1 (bWire n)) hne] ++
    [elemGate1 Gate.hadamard (Fin.natAdd 1 (bWire n))])).matrix : Matrix _ _ ℂ) y x = _
  simp only [OracleCircuit.toCircuit_append, Circuit.matrix_append, OracleCircuit.toCircuit_cons,
    OracleCircuit.toCircuit_nil, toPlacedGate_elemGate1, toPlacedGate_elemGate2,
    Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, hpref_mat, hH_pl]
  have h12 := hmul_block (place (Fin.natAddEmb 1) H)
    (place (wire2 0 (Fin.natAdd 1 (bWire n)) hne) ctrlSGate)
    (fun _ ↦ H) (fun b ↦ if b then S else 1) (hnat_lift H) (hCS_mat hne)
  have h123 := hmul_block _ (place (Fin.natAddEmb 1) P)
    (fun b ↦ H * (if b then S else 1)) (fun _ ↦ P) h12 (hnat_lift P)
  rw [← mul_assoc, h123 y x, ntcaSharedWGate_apply, hW_eq]

/-! ### Wire Embeddings on `5 + (2 * n + 1)` Qubits (`1 + 4 + (2 * n + 1)`) -/

/-- Embedding of the `4 + (2 * n + 1)` non-`b_PQ` wires `{A, p_0, p_1, p_2, BCA}` into
`5 + (2 * n + 1) = 1 + 4 + (2 * n + 1)` qubits (skipping wire `1 = b_PQ`). -/
def ntcaInner4Emb (n : ℕ) : Fin (1 + 3 + (2 * n + 1)) ↪ Fin (5 + (2 * n + 1)) where
  toFun j := if h : j.1 = 0 then ⟨0, by omega⟩ else ⟨j.1 + 1, by omega⟩
  inj' i j h := by
    ext; have hv := congrArg Fin.val h
    by_cases h1 : i.1 = 0 <;> by_cases h2 : j.1 = 0 <;>
      simp only [h1, h2, ↓reduceDIte] at hv <;> omega

/-- Value formula for `ntcaInner4Emb`. -/
@[simp] theorem ntcaInner4Emb_val (n : ℕ) (j : Fin (1 + 3 + (2 * n + 1))) :
    (ntcaInner4Emb n j).1 = if j.1 = 0 then 0 else j.1 + 1 := by
  change (if h : j.1 = 0 then (⟨0, by omega⟩ : Fin (5 + (2 * n + 1))) else ⟨j.1 + 1, by omega⟩).1 =
    _
  split_ifs <;> rfl

/-- Splitting a `(5 + (2 * n + 1))`-qubit bitstring into its `b_PQ` bit (wire `1`) and its
remaining `4 + (2 * n + 1)` bits (`ntcaInner4Emb n`). -/
def ntcaSplitPQ (n : ℕ) :
    (Fin (5 + (2 * n + 1)) → Bool) ≃ Bool × (Fin (1 + 3 + (2 * n + 1)) → Bool) where
  toFun z := (z ⟨1, by omega⟩, fun j ↦ z (ntcaInner4Emb n j))
  invFun p r :=
    if h0 : r.1 = 0 then p.2 ⟨0, by omega⟩
    else if h1 : r.1 = 1 then p.1
    else p.2 ⟨r.1 - 1, by omega⟩
  left_inv z := by
    ext r; dsimp only; split_ifs with h0 h1
    · congr 1; exact Fin.ext (by simp [h0])
    · congr 1; exact Fin.ext h1.symm
    · congr 1; apply Fin.ext
      have hne : r.1 - 1 ≠ 0 := by omega
      simp only [ntcaInner4Emb_val, hne, ↓reduceIte]; omega
  right_inv p := by
    ext
    · simp
    · rename_i j
      by_cases hj : j.1 = 0
      · have h0 : (ntcaInner4Emb n j).1 = 0 := by simp [hj]
        simp only [h0, ↓reduceDIte]
        exact congrArg p.2 (Fin.ext hj.symm)
      · have hv : (ntcaInner4Emb n j).1 = j.1 + 1 := by simp [hj]
        have h0 : (ntcaInner4Emb n j).1 ≠ 0 := by omega
        have h1 : (ntcaInner4Emb n j).1 ≠ 1 := by omega
        simp only [h0, h1, ↓reduceDIte]
        exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- First component of `ntcaSplitPQ` reads wire `1` (`b_PQ`). -/
@[simp] theorem ntcaSplitPQ_fst (n : ℕ) (z : Fin (5 + (2 * n + 1)) → Bool) :
    (ntcaSplitPQ n z).1 = z ⟨1, by omega⟩ := by rfl

/-- Second component of `ntcaSplitPQ` reads `ntcaInner4Emb`. -/
@[simp] theorem ntcaSplitPQ_snd (n : ℕ) (z : Fin (5 + (2 * n + 1)) → Bool)
    (j : Fin (1 + 3 + (2 * n + 1))) :
    (ntcaSplitPQ n z).2 j = z (ntcaInner4Emb n j) := by rfl

/-- Embedding of `{b_PQ} ∪ BCA` (`1 + (2 * n + 1)` wires) into `5 + (2 * n + 1)` qubits. -/
def ntcaWEmb (n : ℕ) : Fin (1 + (2 * n + 1)) ↪ Fin (5 + (2 * n + 1)) where
  toFun := Fin.addCases (fun _ ↦ ⟨1, by omega⟩) (fun r ↦ Fin.natAdd 5 r)
  inj' x y h := by
    revert h
    refine Fin.addCases (fun i₁ ↦ ?_) (fun r₁ ↦ ?_) x
    · refine Fin.addCases (fun i₂ _ ↦ ?_) (fun r₂ h ↦ ?_) y
      · exact congrArg (Fin.castAdd _) (Subsingleton.elim i₁ i₂)
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        have := congrArg Fin.val h; simp at this; omega
    · refine Fin.addCases (fun i₂ h ↦ ?_) (fun r₂ h ↦ ?_) y
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        have := congrArg Fin.val h; simp at this; omega
      · simp only [Fin.addCases_right] at h
        exact congrArg (Fin.natAdd 1) (Fin.natAdd_injective _ _ h)

/-- Evaluation of `ntcaWEmb` on the control wire `0`. -/
@[simp] theorem ntcaWEmb_castAdd (n : ℕ) (i : Fin 1) :
    ntcaWEmb n (Fin.castAdd (2 * n + 1) i) = ⟨1, by omega⟩ := by
  change Fin.addCases (motive := fun _ ↦ Fin (5 + (2 * n + 1)))
    (fun _ ↦ ⟨1, by omega⟩) (fun r ↦ Fin.natAdd 5 r) (Fin.castAdd (2 * n + 1) i) = _
  exact Fin.addCases_left i

/-- Evaluation of `ntcaWEmb` on the BCA system wires. -/
@[simp] theorem ntcaWEmb_natAdd (n : ℕ) (r : Fin (2 * n + 1)) :
    ntcaWEmb n (Fin.natAdd 1 r) = Fin.natAdd 5 r := by
  change Fin.addCases (motive := fun _ ↦ Fin (5 + (2 * n + 1)))
    (fun _ ↦ ⟨1, by omega⟩) (fun t ↦ Fin.natAdd 5 t) (Fin.natAdd 1 r) = _
  exact Fin.addCases_right r

/-- Embedding of `{b_PQ, A, BCA}` (`1 + (1 + (2 * n + 1))` wires) into `5 + (2 * n + 1)` qubits. -/
def ntcaG1Emb (n : ℕ) : Fin (1 + (1 + (2 * n + 1))) ↪ Fin (5 + (2 * n + 1)) where
  toFun := Fin.addCases (fun _ ↦ lcuWire 1 4 (2 * n + 1) 0) (innerWire 1 4 (2 * n + 1))
  inj' x y h := by
    revert h
    refine Fin.addCases (fun i₁ ↦ ?_) (fun r₁ ↦ ?_) x
    · refine Fin.addCases (fun i₂ _ ↦ ?_) (fun r₂ h ↦ ?_) y
      · exact congrArg (Fin.castAdd _) (Subsingleton.elim i₁ i₂)
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (innerWire_ne_lcuWire 1 4 (2 * n + 1) r₂ 0)
    · refine Fin.addCases (fun i₂ h ↦ ?_) (fun r₂ h ↦ ?_) y
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (innerWire_ne_lcuWire 1 4 (2 * n + 1) r₁ 0)
      · simp only [Fin.addCases_right] at h
        exact congrArg (Fin.natAdd 1) ((innerWire 1 4 (2 * n + 1)).injective h)

/-- Evaluation of `ntcaG1Emb` on control wire `0`. -/
@[simp] theorem ntcaG1Emb_castAdd (n : ℕ) (i : Fin 1) :
    ntcaG1Emb n (Fin.castAdd (1 + (2 * n + 1)) i) = lcuWire 1 4 (2 * n + 1) 0 := by
  change Fin.addCases (motive := fun _ ↦ Fin (5 + (2 * n + 1)))
    (fun _ ↦ lcuWire 1 4 (2 * n + 1) 0) (innerWire 1 4 (2 * n + 1))
    (Fin.castAdd (1 + (2 * n + 1)) i) = _
  exact Fin.addCases_left i

/-- Evaluation of `ntcaG1Emb` on inner wires. -/
@[simp] theorem ntcaG1Emb_natAdd (n : ℕ) (r : Fin (1 + (2 * n + 1))) :
    ntcaG1Emb n (Fin.natAdd 1 r) = innerWire 1 4 (2 * n + 1) r := by
  change Fin.addCases (motive := fun _ ↦ Fin (5 + (2 * n + 1)))
    (fun _ ↦ lcuWire 1 4 (2 * n + 1) 0) (innerWire 1 4 (2 * n + 1)) (Fin.natAdd 1 r) = _
  exact Fin.addCases_right r

/-- Embedding of `{b_PQ, p_1, A, BCA}` (`2 + (1 + (2 * n + 1))` wires) into `5 + (2 * n + 1)`. -/
def ntcaG2Emb (n : ℕ) : Fin (2 + (1 + (2 * n + 1))) ↪ Fin (5 + (2 * n + 1)) where
  toFun := Fin.addCases
    (fun i : Fin 2 ↦ match i with
      | ⟨0, _⟩ => lcuWire 1 4 (2 * n + 1) 0
      | ⟨1, _⟩ => lcuWire 1 4 (2 * n + 1) 2)
    (innerWire 1 4 (2 * n + 1))
  inj' x y h := by
    revert h
    refine Fin.addCases (fun i₁ ↦ ?_) (fun r₁ ↦ ?_) x
    · refine Fin.addCases (fun i₂ h ↦ ?_) (fun r₂ h ↦ ?_) y
      · simp only [Fin.addCases_left] at h
        fin_cases i₁ <;> fin_cases i₂
        · rfl
        · have hv := congrArg Fin.val h; simp at hv
        · have hv := congrArg Fin.val h; simp at hv
        · rfl
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        fin_cases i₁
        · exact absurd h.symm (innerWire_ne_lcuWire 1 4 (2 * n + 1) r₂ 0)
        · exact absurd h.symm (innerWire_ne_lcuWire 1 4 (2 * n + 1) r₂ 2)
    · refine Fin.addCases (fun i₂ h ↦ ?_) (fun r₂ h ↦ ?_) y
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        fin_cases i₂
        · exact absurd h (innerWire_ne_lcuWire 1 4 (2 * n + 1) r₁ 0)
        · exact absurd h (innerWire_ne_lcuWire 1 4 (2 * n + 1) r₁ 2)
      · simp only [Fin.addCases_right] at h
        exact congrArg (Fin.natAdd 2) ((innerWire 1 4 (2 * n + 1)).injective h)

/-- Evaluation of `ntcaG2Emb` on control wire `0`. -/
@[simp] theorem ntcaG2Emb_castAdd_zero (n : ℕ) :
    ntcaG2Emb n (Fin.castAdd (1 + (2 * n + 1)) 0) = lcuWire 1 4 (2 * n + 1) 0 := by
  change Fin.addCases (motive := fun _ ↦ Fin (5 + (2 * n + 1)))
    (fun i : Fin 2 ↦ match i with
      | ⟨0, _⟩ => lcuWire 1 4 (2 * n + 1) 0
      | ⟨1, _⟩ => lcuWire 1 4 (2 * n + 1) 2)
    (innerWire 1 4 (2 * n + 1)) (Fin.castAdd (1 + (2 * n + 1)) 0) = _
  exact Fin.addCases_left (0 : Fin 2)

/-- Evaluation of `ntcaG2Emb` on control wire `1`. -/
@[simp] theorem ntcaG2Emb_castAdd_one (n : ℕ) :
    ntcaG2Emb n (Fin.castAdd (1 + (2 * n + 1)) 1) = lcuWire 1 4 (2 * n + 1) 2 := by
  change Fin.addCases (motive := fun _ ↦ Fin (5 + (2 * n + 1)))
    (fun i : Fin 2 ↦ match i with
      | ⟨0, _⟩ => lcuWire 1 4 (2 * n + 1) 0
      | ⟨1, _⟩ => lcuWire 1 4 (2 * n + 1) 2)
    (innerWire 1 4 (2 * n + 1)) (Fin.castAdd (1 + (2 * n + 1)) 1) = _
  exact Fin.addCases_left (1 : Fin 2)

/-- Evaluation of `ntcaG2Emb` on inner wires. -/
@[simp] theorem ntcaG2Emb_natAdd (n : ℕ) (r : Fin (1 + (2 * n + 1))) :
    ntcaG2Emb n (Fin.natAdd 2 r) = innerWire 1 4 (2 * n + 1) r := by
  change Fin.addCases (motive := fun _ ↦ Fin (5 + (2 * n + 1)))
    (fun i : Fin 2 ↦ match i with
      | ⟨0, _⟩ => lcuWire 1 4 (2 * n + 1) 0
      | ⟨1, _⟩ => lcuWire 1 4 (2 * n + 1) 2)
    (innerWire 1 4 (2 * n + 1)) (Fin.natAdd 2 r) = _
  exact Fin.addCases_right r

/-- Embedding of the `n` address wires `ad` inside `5 + (2 * n + 1)` qubits. -/
def ntcaAdEmb (n : ℕ) : Fin n ↪ Fin (5 + (2 * n + 1)) where
  toFun r := Fin.natAdd 5 (adWire n r)
  inj' i j h := by
    have hv := congrArg Fin.val (Fin.natAdd_injective _ _ h)
    simp only [adWire_val] at hv
    exact Fin.ext hv

/-- Evaluation of `ntcaAdEmb`. -/
@[simp] theorem ntcaAdEmb_apply (n : ℕ) (r : Fin n) :
    ntcaAdEmb n r = Fin.natAdd 5 (adWire n r) := by rfl

/-- Placing `multiCtrlBcaGtildeGate 1` (or its star) on `ntcaG1Emb` equals `selectGate 1 4`. -/
theorem place_ntcaG1Emb_eq_selectGate (n : ℕ) (U : Gate n) (b withS inv : Bool) :
    place (ntcaG1Emb n) (if inv then star (multiCtrlBcaGtildeGate 1 n (fun _ ↦ b) U withS)
      else multiCtrlBcaGtildeGate 1 n (fun _ ↦ b) U withS) =
      selectGate 1 4 (2 * n + 1) (fun q ↦ if q 0 = b then
        (if inv then star (bcaGtildeGate n U withS) else bcaGtildeGate n U withS) else 1) := by
  have hstar_mc : ∀ y x : Fin (1 + (1 + (2 * n + 1))) → Bool,
      ((star (multiCtrlBcaGtildeGate 1 n (fun _ ↦ b) U withS) : Gate _) : Matrix _ _ ℂ) y x =
        if (splitBitsEquiv 1 (1 + (2 * n + 1)) y).1 = (splitBitsEquiv 1 (1 + (2 * n + 1)) x).1 then
          if (splitBitsEquiv 1 (1 + (2 * n + 1)) x).1 = (fun _ ↦ b) then
            ((star (bcaGtildeGate n U withS) : Gate _) : Matrix _ _ ℂ)
              (splitBitsEquiv 1 (1 + (2 * n + 1)) y).2 (splitBitsEquiv 1 (1 + (2 * n + 1)) x).2
          else if (splitBitsEquiv 1 (1 + (2 * n + 1)) y).2 =
              (splitBitsEquiv 1 (1 + (2 * n + 1)) x).2 then 1 else 0
        else 0 := fun y x ↦ by
    rw [Unitary.coe_star, Unitary.coe_star]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      multiCtrlBcaGtildeGate_apply]
    by_cases hp : (splitBitsEquiv 1 (1 + (2 * n + 1)) y).1 =
        (splitBitsEquiv 1 (1 + (2 * n + 1)) x).1
    · simp only [eq_true hp.symm, eq_true hp, ↓reduceIte]
      rw [hp]
      by_cases hpat : (splitBitsEquiv 1 (1 + (2 * n + 1)) x).1 = (fun _ ↦ b)
      · simp [hpat]
      · simp only [hpat, ↓reduceIte]
        by_cases h2 : (splitBitsEquiv 1 (1 + (2 * n + 1)) y).2 =
            (splitBitsEquiv 1 (1 + (2 * n + 1)) x).2 <;> simp [h2, eq_comm]
    · simp [hp, Ne.symm hp]
  apply Subtype.ext; ext y x
  simp only [place_apply, selectGate_apply]
  have hcomp0 : ∀ z : Fin (5 + (2 * n + 1)) → Bool,
      (splitBitsEquiv 1 (1 + (2 * n + 1)) (z ∘ ntcaG1Emb n)).1 0 =
        (lcuSplitEquiv 1 4 (2 * n + 1) z).1 0 := fun z ↦ by
    simp only [splitBitsEquiv_fst, Function.comp_apply, ntcaG1Emb_castAdd]
    rw [lcuSplitEquiv_fst]
  have hiff : (∀ j : Fin (5 + (2 * n + 1)), (¬∃ i, ntcaG1Emb n i = j) → y j = x j) ∧
      (splitBitsEquiv 1 (1 + (2 * n + 1)) (y ∘ ntcaG1Emb n)).1 =
        (splitBitsEquiv 1 (1 + (2 * n + 1)) (x ∘ ntcaG1Emb n)).1 ↔
      (lcuSplitEquiv 1 4 (2 * n + 1) y).1 = (lcuSplitEquiv 1 4 (2 * n + 1) x).1 := by
    constructor
    · rintro ⟨hoff, h0⟩; ext i
      fin_cases i
      · have h := congrFun h0 0; rwa [hcomp0 y, hcomp0 x] at h
      · rw [lcuSplitEquiv_fst, lcuSplitEquiv_fst]
        exact hoff (lcuWire 1 4 (2 * n + 1) 1) (by
          rintro ⟨r, hr⟩; revert hr
          refine Fin.addCases (fun t h ↦ ?_) (fun t h ↦ ?_) r
          · rw [ntcaG1Emb_castAdd] at h; have := congrArg Fin.val h; simp at this
          · rw [ntcaG1Emb_natAdd] at h; exact innerWire_ne_lcuWire 1 4 (2 * n + 1) t 1 h)
      · rw [lcuSplitEquiv_fst, lcuSplitEquiv_fst]
        exact hoff (lcuWire 1 4 (2 * n + 1) 2) (by
          rintro ⟨r, hr⟩; revert hr
          refine Fin.addCases (fun t h ↦ ?_) (fun t h ↦ ?_) r
          · rw [ntcaG1Emb_castAdd] at h; have := congrArg Fin.val h; simp at this
          · rw [ntcaG1Emb_natAdd] at h; exact innerWire_ne_lcuWire 1 4 (2 * n + 1) t 2 h)
      · rw [lcuSplitEquiv_fst, lcuSplitEquiv_fst]
        exact hoff (lcuWire 1 4 (2 * n + 1) 3) (by
          rintro ⟨r, hr⟩; revert hr
          refine Fin.addCases (fun t h ↦ ?_) (fun t h ↦ ?_) r
          · rw [ntcaG1Emb_castAdd] at h; have := congrArg Fin.val h; simp at this
          · rw [ntcaG1Emb_natAdd] at h; exact innerWire_ne_lcuWire 1 4 (2 * n + 1) t 3 h)
    · intro hp
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ by
        rw [Subsingleton.elim i 0, hcomp0 y, hcomp0 x]; exact congrFun hp 0⟩
      have h1 : ¬(j.1 < 1) := fun h ↦ hj ⟨Fin.natAdd 1 ⟨0, by omega⟩, by
        rw [ntcaG1Emb_natAdd]; apply Fin.ext
        have hv := innerWire_val 1 4 (2 * n + 1) ⟨0, by omega⟩
        change (innerWire 1 4 (2 * n + 1) ⟨0, by omega⟩).1 = j.1
        rw [hv]; simp; omega⟩
      have h2 : j.1 < 5 := by
        by_contra hge
        exact hj ⟨Fin.natAdd 1 ⟨j.1 - 4, by omega⟩, by
          rw [ntcaG1Emb_natAdd]; apply Fin.ext
          have hv := innerWire_val 1 4 (2 * n + 1) ⟨j.1 - 4, by omega⟩
          change (innerWire 1 4 (2 * n + 1) ⟨j.1 - 4, by omega⟩).1 = j.1
          rw [hv]
          have hnot : ¬(j.1 - 4 < 1) := by omega
          simp only [hnot, ↓reduceIte]; omega⟩
      have hjeq : j = lcuWire 1 4 (2 * n + 1) ⟨j.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hjeq, ← lcuSplitEquiv_fst 1 4 (2 * n + 1) y, ← lcuSplitEquiv_fst 1 4 (2 * n + 1) x]
      exact congrFun hp ⟨j.1 - 1, by omega⟩
  have hcomp2 : ∀ z : Fin (5 + (2 * n + 1)) → Bool,
      (splitBitsEquiv 1 (1 + (2 * n + 1)) (z ∘ ntcaG1Emb n)).2 =
        (lcuSplitEquiv 1 4 (2 * n + 1) z).2 := fun z ↦ by
    ext j
    simp only [splitBitsEquiv_snd, Function.comp_apply, ntcaG1Emb_natAdd]
    rw [lcuSplitEquiv_snd]
  have hpat_iff : (splitBitsEquiv 1 (1 + (2 * n + 1)) (x ∘ ntcaG1Emb n)).1 = (fun _ ↦ b) ↔
      (lcuSplitEquiv 1 4 (2 * n + 1) x).1 0 = b :=
    ⟨fun h ↦ by have h0 := congrFun h 0; rwa [hcomp0 x] at h0,
     fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, hcomp0 x]; exact h⟩
  by_cases hp : (lcuSplitEquiv 1 4 (2 * n + 1) y).1 = (lcuSplitEquiv 1 4 (2 * n + 1) x).1
  · obtain ⟨hoff, h0⟩ := hiff.mpr hp
    cases inv
    · simp only [Bool.false_eq_true, ↓reduceIte, multiCtrlBcaGtildeGate_apply, eq_true hoff, h0,
        hp, hcomp2, hpat_iff]
      by_cases hb : (lcuSplitEquiv 1 4 (2 * n + 1) x).1 0 = b <;>
        simp [hb, OneMemClass.coe_one, Matrix.one_apply]
    · simp only [↓reduceIte, eq_true hoff, hp]
      rw [hstar_mc]
      simp only [h0, ↓reduceIte, hcomp2, hpat_iff]
      by_cases hb : (lcuSplitEquiv 1 4 (2 * n + 1) x).1 0 = b <;>
        simp [hb, OneMemClass.coe_one, Matrix.one_apply]
  · simp only [hp, ↓reduceIte]
    have hnot := hiff.not.mpr hp
    by_cases hoff : ∀ j : Fin (5 + (2 * n + 1)), (¬∃ i, ntcaG1Emb n i = j) → y j = x j
    · have h0ne : (splitBitsEquiv 1 (1 + (2 * n + 1)) (y ∘ ntcaG1Emb n)).1 ≠
          (splitBitsEquiv 1 (1 + (2 * n + 1)) (x ∘ ntcaG1Emb n)).1 := fun h ↦ hnot ⟨hoff, h⟩
      cases inv
      · simp only [Bool.false_eq_true, ↓reduceIte, eq_true hoff, multiCtrlBcaGtildeGate_apply, h0ne]
      · simp only [↓reduceIte, eq_true hoff]
        rw [hstar_mc]
        simp only [h0ne, ↓reduceIte]
    · simp only [eq_false hoff, ↓reduceIte]

/-- Placing `multiCtrlBcaGtildeGate 2` on `ntcaG2Emb` equals `selectGate 1 4`. -/
theorem place_ntcaG2Emb_eq_selectGate (n : ℕ) (U : Gate n) (b₀ b₂ withS : Bool) :
    place (ntcaG2Emb n)
      (multiCtrlBcaGtildeGate 2 n (fun i ↦ match i with | ⟨0, _⟩ => b₀ | ⟨1, _⟩ => b₂) U withS) =
      selectGate 1 4 (2 * n + 1) (fun q ↦
        if q 0 = b₀ ∧ q 2 = b₂ then bcaGtildeGate n U withS else 1) := by
  apply Subtype.ext; ext y x
  simp only [place_apply, selectGate_apply, multiCtrlBcaGtildeGate_apply]
  have hcomp0 : ∀ z : Fin (5 + (2 * n + 1)) → Bool,
      (splitBitsEquiv 2 (1 + (2 * n + 1)) (z ∘ ntcaG2Emb n)).1 0 =
        (lcuSplitEquiv 1 4 (2 * n + 1) z).1 0 := fun z ↦ by
    simp only [splitBitsEquiv_fst, Function.comp_apply, ntcaG2Emb_castAdd_zero]
    rw [lcuSplitEquiv_fst]
  have hcomp1 : ∀ z : Fin (5 + (2 * n + 1)) → Bool,
      (splitBitsEquiv 2 (1 + (2 * n + 1)) (z ∘ ntcaG2Emb n)).1 1 =
        (lcuSplitEquiv 1 4 (2 * n + 1) z).1 2 := fun z ↦ by
    simp only [splitBitsEquiv_fst, Function.comp_apply, ntcaG2Emb_castAdd_one]
    rw [lcuSplitEquiv_fst]
  have hiff : (∀ j : Fin (5 + (2 * n + 1)), (¬∃ i, ntcaG2Emb n i = j) → y j = x j) ∧
      (splitBitsEquiv 2 (1 + (2 * n + 1)) (y ∘ ntcaG2Emb n)).1 =
        (splitBitsEquiv 2 (1 + (2 * n + 1)) (x ∘ ntcaG2Emb n)).1 ↔
      (lcuSplitEquiv 1 4 (2 * n + 1) y).1 = (lcuSplitEquiv 1 4 (2 * n + 1) x).1 := by
    constructor
    · rintro ⟨hoff, h02⟩; ext i
      fin_cases i
      · have h := congrFun h02 0; rwa [hcomp0 y, hcomp0 x] at h
      · rw [lcuSplitEquiv_fst, lcuSplitEquiv_fst]
        exact hoff (lcuWire 1 4 (2 * n + 1) 1) (by
          rintro ⟨r, hr⟩; revert hr
          refine Fin.addCases (fun t h ↦ ?_) (fun t h ↦ ?_) r
          · fin_cases t
            · dsimp only at h; change ntcaG2Emb n (Fin.castAdd (1 + (2 * n + 1)) 0) = _ at h
              rw [ntcaG2Emb_castAdd_zero] at h; have := congrArg Fin.val h; simp at this
            · dsimp only at h; change ntcaG2Emb n (Fin.castAdd (1 + (2 * n + 1)) 1) = _ at h
              rw [ntcaG2Emb_castAdd_one] at h; have := congrArg Fin.val h; simp at this
          · rw [ntcaG2Emb_natAdd] at h; exact innerWire_ne_lcuWire 1 4 (2 * n + 1) t 1 h)
      · have h := congrFun h02 1; rwa [hcomp1 y, hcomp1 x] at h
      · rw [lcuSplitEquiv_fst, lcuSplitEquiv_fst]
        exact hoff (lcuWire 1 4 (2 * n + 1) 3) (by
          rintro ⟨r, hr⟩; revert hr
          refine Fin.addCases (fun t h ↦ ?_) (fun t h ↦ ?_) r
          · fin_cases t
            · dsimp only at h; change ntcaG2Emb n (Fin.castAdd (1 + (2 * n + 1)) 0) = _ at h
              rw [ntcaG2Emb_castAdd_zero] at h; have := congrArg Fin.val h; simp at this
            · dsimp only at h; change ntcaG2Emb n (Fin.castAdd (1 + (2 * n + 1)) 1) = _ at h
              rw [ntcaG2Emb_castAdd_one] at h; have := congrArg Fin.val h; simp at this
          · rw [ntcaG2Emb_natAdd] at h; exact innerWire_ne_lcuWire 1 4 (2 * n + 1) t 3 h)
    · intro hp
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
      · have h1 : ¬(j.1 < 1) := fun h ↦ hj ⟨Fin.natAdd 2 ⟨0, by omega⟩, by
          rw [ntcaG2Emb_natAdd]; apply Fin.ext
          have hv := innerWire_val 1 4 (2 * n + 1) ⟨0, by omega⟩
          change (innerWire 1 4 (2 * n + 1) ⟨0, by omega⟩).1 = j.1
          rw [hv]; simp; omega⟩
        have h2 : j.1 < 5 := by
          by_contra hge
          exact hj ⟨Fin.natAdd 2 ⟨j.1 - 4, by omega⟩, by
            rw [ntcaG2Emb_natAdd]; apply Fin.ext
            have hv := innerWire_val 1 4 (2 * n + 1) ⟨j.1 - 4, by omega⟩
            change (innerWire 1 4 (2 * n + 1) ⟨j.1 - 4, by omega⟩).1 = j.1
            rw [hv]
            have hnot : ¬(j.1 - 4 < 1) := by omega
            simp only [hnot, ↓reduceIte]; omega⟩
        have hjeq : j = lcuWire 1 4 (2 * n + 1) ⟨j.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hjeq, ← lcuSplitEquiv_fst 1 4 (2 * n + 1) y, ← lcuSplitEquiv_fst 1 4 (2 * n + 1) x]
        exact congrFun hp ⟨j.1 - 1, by omega⟩
      · fin_cases i
        · change (splitBitsEquiv 2 (1 + (2 * n + 1)) (y ∘ ntcaG2Emb n)).1 0 =
              (splitBitsEquiv 2 (1 + (2 * n + 1)) (x ∘ ntcaG2Emb n)).1 0
          rw [hcomp0 y, hcomp0 x]; exact congrFun hp 0
        · change (splitBitsEquiv 2 (1 + (2 * n + 1)) (y ∘ ntcaG2Emb n)).1 1 =
              (splitBitsEquiv 2 (1 + (2 * n + 1)) (x ∘ ntcaG2Emb n)).1 1
          rw [hcomp1 y, hcomp1 x]; exact congrFun hp 2
  have hcomp2 : ∀ z : Fin (5 + (2 * n + 1)) → Bool,
      (splitBitsEquiv 2 (1 + (2 * n + 1)) (z ∘ ntcaG2Emb n)).2 =
        (lcuSplitEquiv 1 4 (2 * n + 1) z).2 := fun z ↦ by
    ext j
    simp only [splitBitsEquiv_snd, Function.comp_apply, ntcaG2Emb_natAdd]
    rw [lcuSplitEquiv_snd]
  have hpat_iff : (splitBitsEquiv 2 (1 + (2 * n + 1)) (x ∘ ntcaG2Emb n)).1 =
        (fun i ↦ match i with | ⟨0, _⟩ => b₀ | ⟨1, _⟩ => b₂) ↔
      (lcuSplitEquiv 1 4 (2 * n + 1) x).1 0 = b₀ ∧ (lcuSplitEquiv 1 4 (2 * n + 1) x).1 2 = b₂ := by
    constructor
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1
      rw [hcomp0 x] at h0; rw [hcomp1 x] at h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h2⟩; ext i
      fin_cases i
      · change (splitBitsEquiv 2 (1 + (2 * n + 1)) (x ∘ ntcaG2Emb n)).1 0 = b₀
        rw [hcomp0 x]; exact h0
      · change (splitBitsEquiv 2 (1 + (2 * n + 1)) (x ∘ ntcaG2Emb n)).1 1 = b₂
        rw [hcomp1 x]; exact h2
  by_cases hp : (lcuSplitEquiv 1 4 (2 * n + 1) y).1 = (lcuSplitEquiv 1 4 (2 * n + 1) x).1
  · obtain ⟨hoff, h02⟩ := hiff.mpr hp
    simp only [eq_true hoff, h02, hp, hcomp2, ↓reduceIte]
    by_cases hcond : (lcuSplitEquiv 1 4 (2 * n + 1) x).1 0 = b₀ ∧
        (lcuSplitEquiv 1 4 (2 * n + 1) x).1 2 = b₂
    · simp only [hcond, and_self, ↓reduceIte]
      split_ifs with hL <;> first | rfl | exact absurd (hpat_iff.mpr hcond) hL
    · simp only [hcond, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply]
      split_ifs with hL <;> first | rfl | exact absurd hL (hpat_iff.not.mpr hcond)
  · simp only [hp, ↓reduceIte]
    have hnot := hiff.not.mpr hp
    by_cases hoff : ∀ j : Fin (5 + (2 * n + 1)), (¬∃ i, ntcaG2Emb n i = j) → y j = x j
    · have hne : (splitBitsEquiv 2 (1 + (2 * n + 1)) (y ∘ ntcaG2Emb n)).1 ≠
          (splitBitsEquiv 2 (1 + (2 * n + 1)) (x ∘ ntcaG2Emb n)).1 := fun h ↦ hnot ⟨hoff, h⟩
      simp only [eq_true hoff, hne, ↓reduceIte]
    · simp only [eq_false hoff, ↓reduceIte]

/-! ### Controlled QSVT Loop over `Gtilde`/`Gtilde'` (`4 * m` `ctrl-U` calls) -/

/-- Recursive QSVT loop circuit implementing `selectGate 1 4 (2 * n + 1) (fun q ↦
qsvtDefParityGate 1 (2 * n + 1) (star (bcaGtildeGate n U (q 0))) (Ψ q))` on `(5 + (2 * n + 1)) +
(n + 6)` qubits with `0` direct `U` calls and `4 * m` `ctrl-U`/`ctrl-U†` calls. -/
noncomputable def ntcaQsvtLoopCircuit (n : ℕ) :
    (m : ℕ) → ((Fin 4 → Bool) → Fin (m + 1) → ℝ) →
      OracleCircuit n ((5 + (2 * n + 1)) + (n + 6))
  | 0, Ψ =>
      OracleCircuit.mapWires (embedWithAnc (by omega : 4 + 1 + 1 ≤ n + 6)
        (Function.Embedding.refl (Fin (5 + (2 * n + 1)))))
        (selectProjPhaseCircuit (k := n) 1 4 (2 * n + 1) (fun q ↦ Ψ q 0))
  | m + 1, Ψ =>
      let inv : Bool := decide (m % 2 = 0)
      let cP := multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ false) false
      let cQ := multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ true) true
      let stepP := OracleCircuit.mapWires
        (embedWithAnc (by omega : 1 + n + 3 ≤ n + 6) (ntcaG1Emb n))
        (if inv then OracleCircuit.adjoint cP else cP)
      let stepQ := OracleCircuit.mapWires
        (embedWithAnc (by omega : 1 + n + 3 ≤ n + 6) (ntcaG1Emb n))
        (if inv then OracleCircuit.adjoint cQ else cQ)
      let ph0 := OracleCircuit.mapWires (embedWithAnc (by omega : 4 + 1 + 1 ≤ n + 6)
        (Function.Embedding.refl (Fin (5 + (2 * n + 1)))))
        (selectProjPhaseCircuit (k := n) 1 4 (2 * n + 1) (fun q ↦ Ψ q 0))
      ntcaQsvtLoopCircuit n m (fun q i ↦ Ψ q i.succ) ++ stepP ++ stepQ ++ ph0

/-- `ntcaQsvtLoopCircuit` uses zero direct oracle calls. -/
theorem oracleCount_ntcaQsvtLoopCircuit (n : ℕ) :
    ∀ (m : ℕ) (Ψ : (Fin 4 → Bool) → Fin (m + 1) → ℝ),
      OracleCircuit.oracleCount (ntcaQsvtLoopCircuit n m Ψ) = 0
  | 0, Ψ => by simp [ntcaQsvtLoopCircuit, oracleCount_selectProjPhaseCircuit]
  | m + 1, Ψ => by
    have ih := oracleCount_ntcaQsvtLoopCircuit n m (fun q i ↦ Ψ q i.succ)
    simp only [ntcaQsvtLoopCircuit, OracleCircuit.oracleCount_append,
      OracleCircuit.oracleCount_mapWires, oracleCount_selectProjPhaseCircuit, ih]
    cases decide (m % 2 = 0) <;> simp

/-- `ntcaQsvtLoopCircuit` uses exact `4 * m` controlled oracle calls. -/
theorem ctrlOracleCount_ntcaQsvtLoopCircuit (n : ℕ) :
    ∀ (m : ℕ) (Ψ : (Fin 4 → Bool) → Fin (m + 1) → ℝ),
      OracleCircuit.ctrlOracleCount (ntcaQsvtLoopCircuit n m Ψ) = 4 * m
  | 0, Ψ => by simp [ntcaQsvtLoopCircuit, ctrlOracleCount_selectProjPhaseCircuit]
  | m + 1, Ψ => by
    have ih := ctrlOracleCount_ntcaQsvtLoopCircuit n m (fun q i ↦ Ψ q i.succ)
    simp only [ntcaQsvtLoopCircuit, OracleCircuit.ctrlOracleCount_append,
      OracleCircuit.ctrlOracleCount_mapWires, ctrlOracleCount_selectProjPhaseCircuit, ih]
    cases decide (m % 2 = 0) <;> simp <;> omega

/-- `ntcaQsvtLoopCircuit` uses at most `(m + 1) * (128 * n + 5900)` elementary gates. -/
theorem elemCount_ntcaQsvtLoopCircuit (n : ℕ) :
    ∀ (m : ℕ) (Ψ : (Fin 4 → Bool) → Fin (m + 1) → ℝ),
      OracleCircuit.elemCount (ntcaQsvtLoopCircuit n m Ψ) ≤ (m + 1) * (128 * n + 5900)
  | 0, Ψ => by
    simp only [ntcaQsvtLoopCircuit, OracleCircuit.elemCount_mapWires]
    have h4992 : OracleCircuit.elemCount
        (selectProjPhaseCircuit (k := n) 1 4 (2 * n + 1) (fun q ↦ Ψ q 0)) ≤ 4992 := by
      simpa using elemCount_selectProjPhaseCircuit (k := n) 1 4 (2 * n + 1) (fun q ↦ Ψ q 0)
    exact h4992.trans (by omega)
  | m + 1, Ψ => by
    have ih := elemCount_ntcaQsvtLoopCircuit n m (fun q i ↦ Ψ q i.succ)
    simp only [ntcaQsvtLoopCircuit, OracleCircuit.elemCount_append,
      OracleCircuit.elemCount_mapWires]
    have hph : OracleCircuit.elemCount
        (selectProjPhaseCircuit (k := n) 1 4 (2 * n + 1) (fun q ↦ Ψ q 0)) ≤ 4992 := by
      simpa using elemCount_selectProjPhaseCircuit (k := n) 1 4 (2 * n + 1) (fun q ↦ Ψ q 0)
    have hP := elemCount_multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ false) false
    have hQ := elemCount_multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ true) true
    have hstep : (m + 1 + 1) * (128 * n + 5900) =
        (m + 1) * (128 * n + 5900) + (128 * n + 5900) := by ring
    cases decide (m % 2 = 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, OracleCircuit.elemCount_adjoint]; omega

/-- Correctness of `ntcaQsvtLoopCircuit`. -/
theorem implements_ntcaQsvtLoopCircuit (n : ℕ) (U : Gate n) :
    ∀ (m : ℕ) (Ψ : (Fin 4 → Bool) → Fin (m + 1) → ℝ),
      ImplementsWithAncillas (OracleCircuit.toCircuit U (ntcaQsvtLoopCircuit n m Ψ))
        (selectGate 1 4 (2 * n + 1) (fun q ↦
          qsvtDefParityGate 1 (2 * n + 1) (star (bcaGtildeGate n U (q 0))) (Ψ q)))
  | 0, Ψ => by
    have h := implementsWithAncillas_embed_oracle (by omega : 4 + 1 + 1 ≤ n + 6)
      (Function.Embedding.refl (Fin (5 + (2 * n + 1)))) U
      (implements_selectProjPhaseCircuit U 1 4 (2 * n + 1) (fun q ↦ Ψ q 0))
    rw [place_refl_eq] at h
    simpa [ntcaQsvtLoopCircuit, qsvtDefParityGate_zero] using h
  | m + 1, Ψ => by
    have ih := implements_ntcaQsvtLoopCircuit n U m (fun q i ↦ Ψ q i.succ)
    let inv : Bool := decide (m % 2 = 0)
    have hph := implementsWithAncillas_embed_oracle (by omega : 4 + 1 + 1 ≤ n + 6)
      (Function.Embedding.refl (Fin (5 + (2 * n + 1)))) U
      (implements_selectProjPhaseCircuit U 1 4 (2 * n + 1) (fun q ↦ Ψ q 0))
    rw [place_refl_eq] at hph
    have hstepP : ImplementsWithAncillas
        (OracleCircuit.toCircuit U (OracleCircuit.mapWires
          (embedWithAnc (by omega : 1 + n + 3 ≤ n + 6) (ntcaG1Emb n))
          (if inv then OracleCircuit.adjoint (multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ false) false)
            else multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ false) false)))
        (selectGate 1 4 (2 * n + 1) (fun q ↦ if q 0 = false then
          (if inv then star (bcaGtildeGate n U false) else bcaGtildeGate n U false) else 1)) := by
      rw [← place_ntcaG1Emb_eq_selectGate n U false false inv]
      cases inv
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact implementsWithAncillas_embed_oracle (by omega : 1 + n + 3 ≤ n + 6) (ntcaG1Emb n) U
          (implements_multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ false) U false)
      · simp only [↓reduceIte]
        exact implementsWithAncillas_embed_oracle (by omega : 1 + n + 3 ≤ n + 6) (ntcaG1Emb n) U
          (implements_multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ false) U false).adjoint
    have hstepQ : ImplementsWithAncillas
        (OracleCircuit.toCircuit U (OracleCircuit.mapWires
          (embedWithAnc (by omega : 1 + n + 3 ≤ n + 6) (ntcaG1Emb n))
          (if inv then OracleCircuit.adjoint (multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ true) true)
            else multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ true) true)))
        (selectGate 1 4 (2 * n + 1) (fun q ↦ if q 0 = true then
          (if inv then star (bcaGtildeGate n U true) else bcaGtildeGate n U true) else 1)) := by
      rw [← place_ntcaG1Emb_eq_selectGate n U true true inv]
      cases inv
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact implementsWithAncillas_embed_oracle (by omega : 1 + n + 3 ≤ n + 6) (ntcaG1Emb n) U
          (implements_multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ true) U true)
      · simp only [↓reduceIte]
        exact implementsWithAncillas_embed_oracle (by omega : 1 + n + 3 ≤ n + 6) (ntcaG1Emb n) U
          (implements_multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ true) U true).adjoint
    have hcomb := ((ih.append hstepP).append hstepQ).append hph
    have hprod :
        selectGate 1 4 (2 * n + 1) (fun q ↦ projPhaseGate 1 (2 * n + 1) (Ψ q 0)) *
        (selectGate 1 4 (2 * n + 1) (fun q ↦ if q 0 = true then
          (if inv then star (bcaGtildeGate n U true) else bcaGtildeGate n U true) else 1) *
        (selectGate 1 4 (2 * n + 1) (fun q ↦ if q 0 = false then
          (if inv then star (bcaGtildeGate n U false) else bcaGtildeGate n U false) else 1) *
        selectGate 1 4 (2 * n + 1) (fun q ↦
          qsvtDefParityGate 1 (2 * n + 1) (star (bcaGtildeGate n U (q 0)))
            (fun i ↦ Ψ q i.succ)))) =
        selectGate 1 4 (2 * n + 1) (fun q ↦
          qsvtDefParityGate 1 (2 * n + 1) (star (bcaGtildeGate n U (q 0))) (Ψ q)) := by
      rw [selectGate_mul, selectGate_mul, selectGate_mul]
      congr 1; funext q
      rw [qsvtDefParityGate_succ]
      have hmid : (if q 0 = true then
          (if inv then star (bcaGtildeGate n U true) else bcaGtildeGate n U true) else 1) *
        (if q 0 = false then
          (if inv then star (bcaGtildeGate n U false) else bcaGtildeGate n U false) else 1) =
        if m % 2 = 0 then star (bcaGtildeGate n U (q 0))
        else star (star (bcaGtildeGate n U (q 0))) := by
        cases q 0 <;> by_cases hm : m % 2 = 0 <;> simp [inv, hm]
      simp only [← mul_assoc, hmid]
    simpa only [ntcaQsvtLoopCircuit, OracleCircuit.toCircuit_append, hprod] using hcomb

/-- Block-diagonal action of the combined `0-ctrl-𝒫 + 1-ctrl-𝒬` unitary `M_PQ` along
`ntcaSplitPQ n`. -/
theorem ntca_ctrlPQ_action (n : ℕ) (U_P U_Q : Gate (1 + 3 + (2 * n + 1)))
    (V_P V_Q : (Fin 3 → Bool) → Gate (1 + (2 * n + 1)))
    (w3 : (Fin 3 → Bool) → ℂ) (hw3 : ∀ p, ‖w3 p‖ = 1)
    (hUP : U_P = lcuHadamardGate 1 3 (2 * n + 1) * selectGate 1 3 (2 * n + 1) V_P *
      lcuWeightGate 1 3 (2 * n + 1) w3 hw3 * lcuHadamardGate 1 3 (2 * n + 1))
    (hUQ : U_Q = lcuHadamardGate 1 3 (2 * n + 1) * selectGate 1 3 (2 * n + 1) V_Q *
      lcuWeightGate 1 3 (2 * n + 1) w3 hw3 * lcuHadamardGate 1 3 (2 * n + 1)) :
    let V_PQ : (Fin 4 → Bool) → Gate (1 + (2 * n + 1)) :=
      fun q ↦ if q 0 then V_Q (fun i ↦ q i.succ) else V_P (fun i ↦ q i.succ)
    let M_PQ : Gate (5 + (2 * n + 1)) :=
      place (ntcaInner4Emb n) (lcuHadamardGate 1 3 (2 * n + 1)) *
      selectGate 1 4 (2 * n + 1) V_PQ *
      place (ntcaInner4Emb n) (lcuWeightGate 1 3 (2 * n + 1) w3 hw3) *
      place (ntcaInner4Emb n) (lcuHadamardGate 1 3 (2 * n + 1))
    ∀ y x : Fin (5 + (2 * n + 1)) → Bool,
      (M_PQ : Matrix _ _ ℂ) y x =
        if (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1 then
          ((if (ntcaSplitPQ n x).1 then U_Q else U_P : Gate (1 + 3 + (2 * n + 1))) :
            Matrix _ _ ℂ) (ntcaSplitPQ n y).2 (ntcaSplitPQ n x).2
        else 0 := by
  intro V_PQ M_PQ
  have hpl_block : ∀ (G : Gate (1 + 3 + (2 * n + 1))) (y x : Fin (5 + (2 * n + 1)) → Bool),
      (place (ntcaInner4Emb n) G : Matrix _ _ ℂ) y x =
        if (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1 then
          (G : Matrix _ _ ℂ) (ntcaSplitPQ n y).2 (ntcaSplitPQ n x).2
        else 0 := fun G y x ↦ by
    rw [place_apply]
    have hiff : (∀ j : Fin (5 + (2 * n + 1)), (¬∃ i, ntcaInner4Emb n i = j) → y j = x j) ↔
        (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1 := by
      constructor
      · intro h
        exact h ⟨1, by omega⟩ (by
          rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi
          simp only [ntcaInner4Emb_val] at hv
          split_ifs at hv; omega)
      · intro hp j hj
        by_cases hj1 : j.1 = 1
        · have : j = ⟨1, by omega⟩ := Fin.ext hj1; rwa [this]
        · by_cases hj0 : j.1 = 0
          · exact absurd ⟨⟨0, by omega⟩, Fin.ext (by simp [hj0])⟩ hj
          · exact absurd ⟨⟨j.1 - 1, by omega⟩, by
              have hne : j.1 - 1 ≠ 0 := by omega
              exact Fin.ext (by simp [hne]; omega)⟩ hj
    by_cases hp : (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1
    · simp only [eq_true (hiff.mpr hp), hp, ↓reduceIte]; rfl
    · simp only [eq_false (hiff.not.mpr hp), hp, ↓reduceIte]
  have hsel_block : ∀ (y x : Fin (5 + (2 * n + 1)) → Bool),
      (selectGate 1 4 (2 * n + 1) V_PQ : Matrix _ _ ℂ) y x =
        if (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1 then
          ((if (ntcaSplitPQ n x).1 then selectGate 1 3 (2 * n + 1) V_Q
            else selectGate 1 3 (2 * n + 1) V_P : Gate (1 + 3 + (2 * n + 1))) : Matrix _ _ ℂ)
            (ntcaSplitPQ n y).2 (ntcaSplitPQ n x).2
        else 0 := fun y x ↦ by
    simp only [selectGate_apply]
    have hlcu0 : ∀ z : Fin (5 + (2 * n + 1)) → Bool,
        (lcuSplitEquiv 1 4 (2 * n + 1) z).1 0 = (ntcaSplitPQ n z).1 := fun z ↦ by
      rw [lcuSplitEquiv_fst, ntcaSplitPQ_fst]
      congr 1; exact Fin.ext (by simp)
    have hlcu_succ : ∀ (z : Fin (5 + (2 * n + 1)) → Bool) (i : Fin 3),
        (lcuSplitEquiv 1 4 (2 * n + 1) z).1 i.succ =
          (lcuSplitEquiv 1 3 (2 * n + 1) (ntcaSplitPQ n z).2).1 i := fun z i ↦ by
      rw [lcuSplitEquiv_fst, lcuSplitEquiv_fst, ntcaSplitPQ_snd]
      congr 1; apply Fin.ext
      simp; omega
    have h1_iff : (lcuSplitEquiv 1 4 (2 * n + 1) y).1 = (lcuSplitEquiv 1 4 (2 * n + 1) x).1 ↔
        (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1 ∧
        (lcuSplitEquiv 1 3 (2 * n + 1) (ntcaSplitPQ n y).2).1 =
          (lcuSplitEquiv 1 3 (2 * n + 1) (ntcaSplitPQ n x).2).1 := by
      constructor
      · intro h
        refine ⟨by rw [← hlcu0 y, ← hlcu0 x]; exact congrFun h 0,
          funext fun i ↦ by rw [← hlcu_succ y i, ← hlcu_succ x i]; exact congrFun h i.succ⟩
      · rintro ⟨h0, h3⟩; ext i
        refine Fin.cases (by rw [hlcu0 y, hlcu0 x]; exact h0)
          (fun r ↦ by rw [hlcu_succ y r, hlcu_succ x r]; exact congrFun h3 r) i
    have h2_eq : ∀ z : Fin (5 + (2 * n + 1)) → Bool,
        (lcuSplitEquiv 1 3 (2 * n + 1) (ntcaSplitPQ n z).2).2 =
          (lcuSplitEquiv 1 4 (2 * n + 1) z).2 := fun z ↦ by
      ext j
      rw [lcuSplitEquiv_snd, lcuSplitEquiv_snd, ntcaSplitPQ_snd]
      congr 1; apply Fin.ext
      have hv3 := innerWire_val 1 3 (2 * n + 1) j
      have hv4 := innerWire_val 1 4 (2 * n + 1) j
      change (ntcaInner4Emb n (innerWire 1 3 (2 * n + 1) j)).1 = (innerWire 1 4 (2 * n + 1) j).1
      rw [ntcaInner4Emb_val, hv3, hv4]
      by_cases hj : j.1 < 1
      · have hj0 : j.1 = 0 := by omega
        simp [hj0]
      · have hne : ¬(j.1 + 3 = 0) := by omega
        simp only [hj, hne, ↓reduceIte]
    have h3_eq : (fun i : Fin 3 ↦ (lcuSplitEquiv 1 4 (2 * n + 1) x).1 i.succ) =
        (lcuSplitEquiv 1 3 (2 * n + 1) (ntcaSplitPQ n x).2).1 := funext (hlcu_succ x)
    by_cases h0 : (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1
    · by_cases h3 : (lcuSplitEquiv 1 3 (2 * n + 1) (ntcaSplitPQ n y).2).1 =
          (lcuSplitEquiv 1 3 (2 * n + 1) (ntcaSplitPQ n x).2).1
      · simp only [h1_iff.mpr ⟨h0, h3⟩, h0, ↓reduceIte]
        cases hb : (ntcaSplitPQ n x).1 <;>
          simp [hb, hlcu0 x, h3, h3_eq, h2_eq, V_PQ, selectGate_apply]
      · have hnot : (lcuSplitEquiv 1 4 (2 * n + 1) y).1 ≠ (lcuSplitEquiv 1 4 (2 * n + 1) x).1 :=
          fun h ↦ h3 (h1_iff.mp h).2
        simp only [hnot, h0, ↓reduceIte]
        cases hb : (ntcaSplitPQ n x).1 <;> simp [h3, selectGate_apply]
    · have hnot : (lcuSplitEquiv 1 4 (2 * n + 1) y).1 ≠ (lcuSplitEquiv 1 4 (2 * n + 1) x).1 :=
        fun h ↦ h0 (h1_iff.mp h).1
      simp only [hnot, h0, ↓reduceIte]
  have hmul : ∀ (A B : Gate (5 + (2 * n + 1))) (F G : Bool → Gate (1 + 3 + (2 * n + 1))),
      (∀ y x, (A : Matrix _ _ ℂ) y x =
        if (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1 then
          (F (ntcaSplitPQ n x).1 : Matrix _ _ ℂ) (ntcaSplitPQ n y).2 (ntcaSplitPQ n x).2 else 0) →
      (∀ y x, (B : Matrix _ _ ℂ) y x =
        if (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1 then
          (G (ntcaSplitPQ n x).1 : Matrix _ _ ℂ) (ntcaSplitPQ n y).2 (ntcaSplitPQ n x).2 else 0) →
      ∀ y x, ((A * B : Gate (5 + (2 * n + 1))) : Matrix _ _ ℂ) y x =
        if (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1 then
          ((F (ntcaSplitPQ n x).1 * G (ntcaSplitPQ n x).1 : Gate (1 + 3 + (2 * n + 1))) :
            Matrix _ _ ℂ) (ntcaSplitPQ n y).2 (ntcaSplitPQ n x).2 else 0 := by
    intro A B F G hA hB y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, hA, hB]
    rw [← (ntcaSplitPQ n).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    by_cases hp : (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1
    · simp only [hp, ↓reduceIte]
      rw [Finset.sum_eq_single (ntcaSplitPQ n x).1]
      · simp
      · intro b _ hbx
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp only [hbx, ↓reduceIte, mul_zero]
      · simp
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : (ntcaSplitPQ n y).1 = b
      · have h2 : b ≠ (ntcaSplitPQ n x).1 := fun h ↦ hp (h1.trans h)
        simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  let F1 : Bool → Gate (1 + 3 + (2 * n + 1)) := fun b ↦
    lcuHadamardGate 1 3 (2 * n + 1) *
      (if b then selectGate 1 3 (2 * n + 1) V_Q else selectGate 1 3 (2 * n + 1) V_P)
  have h1 := hmul _ _ (fun _ ↦ lcuHadamardGate 1 3 (2 * n + 1))
    (fun b ↦ if b then selectGate 1 3 (2 * n + 1) V_Q else selectGate 1 3 (2 * n + 1) V_P)
    (hpl_block _) hsel_block
  have h2 := hmul _ _ F1 (fun _ ↦ lcuWeightGate 1 3 (2 * n + 1) w3 hw3) h1 (hpl_block _)
  have h3 := hmul _ _ (fun b ↦ F1 b * lcuWeightGate 1 3 (2 * n + 1) w3 hw3)
    (fun _ ↦ lcuHadamardGate 1 3 (2 * n + 1)) h2 (hpl_block _)
  intro y x
  rw [h3 y x]
  cases (ntcaSplitPQ n x).1 <;> simp [F1, hUP, hUQ]

end Papers.arxiv_2107_10764
