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
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2110_09733.FullFQM
public import Papers.arxiv_2110_09733.SimpleFQMHybrid
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2110_09733.SubspaceCounting

/-!
# Full FQM Security Game Model and Multi-Slot Block-Diagonal Verifiers

This module defines the quantum counterfeiting and sabotage adversary models for the Full FQM
construction (`main.tex:626-669`) and establishes the block-diagonal multi-slot verification
operators and perturbation bounds shared across hybrids `h0`–`h4`:

* `FullVerQuery`, `FullAdvView`, `FullCounterfeitAdv`, `FullSabotageAdv`.
* `BanknoteVectors`, `banknoteVectorsPMF`, `multiSubspaceState`, `isAdvEncIdx`, `findNoteIdx`,
  `mkCorruptedSVKs`, `mkHonestSVKs`.
* `abs_povm_prob_sub_le`, `genFullVerOp`, `blockVerOp`, `liftSlotVecLin`, `genFullVerMultiOp`,
  `blockMultiOp`, `genFullCounterfeitProb`, and `abs_genFullCounterfeitProb_pred_diff_le`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.Game Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Full FQM adversary query register, classical view, and banknote subspace data -/

/-- Query register for Full FQM honest verification oracles: `(id, isV, x, c, σ)` testing
subspace membership of `x` in the `V`- or `W`-subspace decoded by honest user `id` on `(c, σ)`
(gated by signature validity). -/
abbrev FullVerQuery (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (lam : ℕ) : Type :=
  Fin (P.N lam - P.C lam) × Bool × Vec (2 * P.m lam) ×
    (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam

/-- Classical information received by a Full FQM adversary before making oracle queries:
`C(λ)` corrupted verification keys and `(c_r, σ_r)` for all `m_notes(λ)` valid banknotes. -/
abbrev FullAdvView (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (m_notes : ℕ → ℕ) (lam : ℕ) : Type :=
  (Fin (P.C lam) → FullSVK P Enc Sig lam) ×
    (Fin (m_notes lam) → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam)

/-- Quantum register of a Full FQM counterfeiting adversary outputting `u` purported banknotes. -/
abbrev FullCounterfeitState (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (u : ℕ) (W₀ : Type) (lam : ℕ) : Type :=
  ValueState (FullVerQuery P Enc Sig lam) Bool
    ((Fin u → FullNoteBasis P Enc Sig lam) × W₀)

/-- Quantum register of a Full FQM sabotage adversary outputting one purported banknote. -/
abbrev FullSabotageState (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (W₀ : Type) (lam : ℕ) : Type :=
  ValueState (FullVerQuery P Enc Sig lam) Bool (FullNoteBasis P Enc Sig lam × W₀)

/-- Polynomial-query quantum counterfeiting adversary against `fullFQM P Enc Sig`
(`main.tex:631-636`): receives `C(λ)` corrupted keys and `m_notes(λ)` valid banknotes, makes
`T(λ)` verification-oracle queries, and outputs `u(λ)` purported banknotes for chosen honest
users `ids`. -/
structure FullCounterfeitAdv (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)) where
  /-- Number of valid banknotes requested from the challenger (`poly(λ)`, positive). -/
  m_notes : ℕ → ℕ
  /-- Polynomial bound on `m_notes`. -/
  m_notes_poly : Cslib.PolynomiallyBounded m_notes
  /-- At least one valid banknote is requested. -/
  m_notes_pos : ∀ lam, 0 < m_notes lam
  /-- Number of purported banknotes output (`poly(λ)`). -/
  u : ℕ → ℕ
  /-- Polynomial bound on `u`. -/
  u_poly : Cslib.PolynomiallyBounded u
  /-- Number of oracle queries (`poly(λ)`). -/
  T : ℕ → ℕ
  /-- Polynomial bound on `T`. -/
  T_poly : Cslib.PolynomiallyBounded T
  /-- Finite ancilla workspace. -/
  W₀ : ℕ → Type
  /-- Finiteness of the ancilla workspace. -/
  [instFintypeW₀ : ∀ lam, Fintype (W₀ lam)]
  /-- Quantum circuit unitaries between oracle calls, depending on the classical view. -/
  U : ∀ lam, FullAdvView P Enc Sig m_notes lam → ℕ →
    FullCounterfeitState P Enc Sig (u lam) (W₀ lam) lam →ₗᵢ[ℂ]
      FullCounterfeitState P Enc Sig (u lam) (W₀ lam) lam
  /-- Input isometry embedding `⨂_{r} |A_r⟩` into the initial algorithm register. -/
  E : ∀ lam, FullAdvView P Enc Sig m_notes lam →
    EuclideanSpace ℂ (Fin (m_notes lam) → Vec (2 * P.m lam)) →ₗᵢ[ℂ]
      FullCounterfeitState P Enc Sig (u lam) (W₀ lam) lam
  /-- Honest user indices to verify each output banknote. -/
  ids : ∀ lam, FullAdvView P Enc Sig m_notes lam → Fin (u lam) → Fin (P.N lam - P.C lam)

instance {P : SimpleParams} {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) : Fintype (A.W₀ lam) :=
  A.instFintypeW₀ lam

/-- Polynomial-query quantum sabotage adversary against `fullFQM P Enc Sig`
(`main.tex:626-669`): receives `C(λ)` corrupted keys and `m_notes(λ)` valid banknotes, makes
`T(λ)` verification-oracle queries, and outputs one purported banknote for two honest users
`id₁, id₂`. -/
structure FullSabotageAdv (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)) where
  /-- Number of valid banknotes requested from the challenger (`poly(λ)`, positive). -/
  m_notes : ℕ → ℕ
  /-- Polynomial bound on `m_notes`. -/
  m_notes_poly : Cslib.PolynomiallyBounded m_notes
  /-- At least one valid banknote is requested. -/
  m_notes_pos : ∀ lam, 0 < m_notes lam
  /-- Number of oracle queries (`poly(λ)`). -/
  T : ℕ → ℕ
  /-- Polynomial bound on `T`. -/
  T_poly : Cslib.PolynomiallyBounded T
  /-- Finite ancilla workspace. -/
  W₀ : ℕ → Type
  /-- Finiteness of the ancilla workspace. -/
  [instFintypeW₀ : ∀ lam, Fintype (W₀ lam)]
  /-- Quantum circuit unitaries between oracle calls. -/
  U : ∀ lam, FullAdvView P Enc Sig m_notes lam → ℕ →
    FullSabotageState P Enc Sig (W₀ lam) lam →ₗᵢ[ℂ]
      FullSabotageState P Enc Sig (W₀ lam) lam
  /-- Input isometry embedding `⨂_{r} |A_r⟩` into the initial algorithm register. -/
  E : ∀ lam, FullAdvView P Enc Sig m_notes lam →
    EuclideanSpace ℂ (Fin (m_notes lam) → Vec (2 * P.m lam)) →ₗᵢ[ℂ]
      FullSabotageState P Enc Sig (W₀ lam) lam
  /-- First honest verifier index. -/
  id₁ : ∀ lam, FullAdvView P Enc Sig m_notes lam → Fin (P.N lam - P.C lam)
  /-- Second honest verifier index. -/
  id₂ : ∀ lam, FullAdvView P Enc Sig m_notes lam → Fin (P.N lam - P.C lam)

instance {P : SimpleParams} {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) : Fintype (A.W₀ lam) :=
  A.instFintypeW₀ lam

/-- Reassociate `FullCounterfeitState` to `((Fin u → FullNoteBasis) × (Query × Bool × W₀))`. -/
noncomputable def reassocFullCounterfeit {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {u lam : ℕ} {W₀ : Type} [Fintype W₀] :
    FullCounterfeitState P Enc Sig u W₀ lam ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) ×
        (FullVerQuery P Enc Sig lam × Bool × W₀)) where
  toFun ψ := WithLp.toLp 2 fun p => ψ.ofLp (p.2.1, p.2.2.1, p.1, p.2.2.2)
  invFun φ := WithLp.toLp 2 fun q => φ.ofLp (q.2.2.1, q.1, q.2.1, q.2.2.2)
  left_inv _ := by ext ⟨_, _, _, _⟩; rfl
  right_inv _ := by ext ⟨_, _, _, _⟩; rfl
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : ((Fin u → FullNoteBasis P Enc Sig lam) ×
        (FullVerQuery P Enc Sig lam × Bool × W₀)) ≃
        (FullVerQuery P Enc Sig lam × Bool ×
          ((Fin u → FullNoteBasis P Enc Sig lam) × W₀)) :=
      { toFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
        invFun := fun q => (q.2.2.1, q.1, q.2.1, q.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem reassocFullCounterfeit_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {u lam : ℕ} {W₀ : Type} [Fintype W₀]
    (ψ : FullCounterfeitState P Enc Sig u W₀ lam)
    (f : Fin u → FullNoteBasis P Enc Sig lam)
    (q : FullVerQuery P Enc Sig lam) (v : Bool) (w : W₀) :
    (reassocFullCounterfeit ψ).ofLp (f, q, v, w) = ψ.ofLp (q, v, f, w) := by rfl

/-- Reassociate `FullSabotageState` to `(FullNoteBasis × (Query × Bool × W₀))`. -/
noncomputable def reassocFullSab {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W₀ : Type} [Fintype W₀] :
    FullSabotageState P Enc Sig W₀ lam ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam ×
        (FullVerQuery P Enc Sig lam × Bool × W₀)) where
  toFun ψ := WithLp.toLp 2 fun p => ψ.ofLp (p.2.1, p.2.2.1, p.1, p.2.2.2)
  invFun φ := WithLp.toLp 2 fun q => φ.ofLp (q.2.2.1, q.1, q.2.1, q.2.2.2)
  left_inv _ := by ext ⟨_, _, _, _⟩; rfl
  right_inv _ := by ext ⟨_, _, _, _⟩; rfl
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : (FullNoteBasis P Enc Sig lam × (FullVerQuery P Enc Sig lam × Bool × W₀)) ≃
        (FullVerQuery P Enc Sig lam × Bool × (FullNoteBasis P Enc Sig lam × W₀)) :=
      { toFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
        invFun := fun q => (q.2.2.1, q.1, q.2.1, q.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem reassocFullSab_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W₀ : Type} [Fintype W₀]
    (ψ : FullSabotageState P Enc Sig W₀ lam)
    (b : FullNoteBasis P Enc Sig lam)
    (q : FullVerQuery P Enc Sig lam) (v : Bool) (w : W₀) :
    (reassocFullSab ψ).ofLp (b, q, v, w) = ψ.ofLp (q, v, b, w) := by rfl

/-! ### Banknote subspace/vector tuple data, tensor state, and ciphertext lookup -/

/-- Underlying subspace `A ≤ ℤ₂^{2m}` and sampled plaintext vectors `v ∈ A^m, w ∈ (A⊥)^m` for a
single Full FQM banknote (`main.tex:577-583`). -/
@[ext]
structure BanknoteVectors (m : ℕ) where
  /-- Secret `m`-dimensional subspace `A ≤ ℤ₂^{2m}`. -/
  A : SubspaceZ2 (2 * m)
  /-- Dimension constraint `dim A = m`. -/
  hA : Module.finrank (ZMod 2) A = m
  /-- Plaintext vectors `v_0, …, v_{m-1} ∈ A`. -/
  v : Fin m → Vec (2 * m)
  /-- Membership `v_i ∈ A`. -/
  hv : ∀ i, v i ∈ A
  /-- Plaintext vectors `w_0, …, w_{m-1} ∈ A⊥`. -/
  w : Fin m → Vec (2 * m)
  /-- Membership `w_j ∈ A⊥`. -/
  hw : ∀ j, w j ∈ orthComplement A

instance instFiniteBanknoteVectors (m : ℕ) : Finite (BanknoteVectors m) := by
  let f : BanknoteVectors m →
      SubspaceZ2 (2 * m) × (Fin m → Vec (2 * m)) × (Fin m → Vec (2 * m)) :=
    fun b => (b.A, b.v, b.w)
  have hf : Function.Injective f := fun b₁ b₂ h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    have h3 := congrArg (fun p => p.2.2) h
    exact BanknoteVectors.ext h1 h2 h3
  exact Finite.of_injective f hf

/-- Plaintext vector at combined index `idx : Fin (2 * m)` (`v_i` for `i < m`, `w_{i-m}` else). -/
def BanknoteVectors.realVec {m : ℕ} (bv : BanknoteVectors m) (idx : Fin (2 * m)) : Vec (2 * m) :=
  if h : idx.1 < m then bv.v ⟨idx.1, h⟩ else bv.w ⟨idx.1 - m, by omega⟩

theorem BanknoteVectors.realVec_lt {m : ℕ} (bv : BanknoteVectors m) (idx : Fin (2 * m))
    (h : idx.1 < m) : bv.realVec idx = bv.v ⟨idx.1, h⟩ := by
  simp [BanknoteVectors.realVec, h]

theorem BanknoteVectors.realVec_ge {m : ℕ} (bv : BanknoteVectors m) (idx : Fin (2 * m))
    (h : ¬ idx.1 < m) : bv.realVec idx = bv.w ⟨idx.1 - m, by omega⟩ := by
  simp [BanknoteVectors.realVec, h]

/-- Combine a single banknote's subspace/vectors with global user index pools `(I_all, J_all)`
into a `SimpleMSK N (2 * m) t`. -/
def BanknoteVectors.toSimpleMSK {N m t : ℕ} (bv : BanknoteVectors m)
    (I_all J_all : Fin N → Fin t → Fin m) : SimpleMSK N (2 * m) t where
  A := bv.A
  hA := by rw [Nat.mul_div_right _ (by norm_num)]; exact bv.hA
  v := fun i => bv.v ⟨i.1, by omega⟩
  hv := fun i => bv.hv _
  w := fun j => bv.w ⟨j.1, by omega⟩
  hw := fun j => bv.hw _
  I := fun id l => ⟨(I_all id l).1, by omega⟩
  J := fun id l => ⟨(J_all id l).1, by omega⟩

theorem BanknoteVectors.toSimpleMSK_A {N m t : ℕ} (bv : BanknoteVectors m)
    (I_all J_all : Fin N → Fin t → Fin m) : (bv.toSimpleMSK I_all J_all).A = bv.A := by rfl

theorem BanknoteVectors.toSimpleMSK_v {N m t : ℕ} (bv : BanknoteVectors m)
    (I_all J_all : Fin N → Fin t → Fin m) (i : Fin ((2 * m) / 2)) :
    (bv.toSimpleMSK I_all J_all).v i = bv.v ⟨i.1, by omega⟩ := by rfl

theorem BanknoteVectors.toSimpleMSK_w {N m t : ℕ} (bv : BanknoteVectors m)
    (I_all J_all : Fin N → Fin t → Fin m) (j : Fin ((2 * m) / 2)) :
    (bv.toSimpleMSK I_all J_all).w j = bv.w ⟨j.1, by omega⟩ := by rfl

theorem BanknoteVectors.toSimpleMSK_I {N m t : ℕ} (bv : BanknoteVectors m)
    (I_all J_all : Fin N → Fin t → Fin m) (id : Fin N) (l : Fin t) :
    ((bv.toSimpleMSK I_all J_all).I id l).1 = (I_all id l).1 := by rfl

theorem BanknoteVectors.toSimpleMSK_J {N m t : ℕ} (bv : BanknoteVectors m)
    (I_all J_all : Fin N → Fin t → Fin m) (id : Fin N) (l : Fin t) :
    ((bv.toSimpleMSK I_all J_all).J id l).1 = (J_all id l).1 := by rfl

/-- Uniform PMF over `BanknoteVectors m` (`A ← uniformSubspacePMF`, `v ← A^m`, `w ← (A⊥)^m`). -/
noncomputable def banknoteVectorsPMF (m : ℕ) : PMF (BanknoteVectors m) := by
  classical
  exact (uniformSubspacePMF (2 * m) m (by omega)).bind fun A =>
    (uniformVecTupleInSubspacePMF A m).bind fun v =>
      (uniformVecTupleInSubspacePMF (orthComplement A) m).bind fun w =>
        if hA : Module.finrank (ZMod 2) A = m then
          if hv : ∀ i, v i ∈ A then
            if hw : ∀ j, w j ∈ orthComplement A then
              PMF.pure ⟨A, hA, v, hv, w, hw⟩
            else
              PMF.pure ⟨stdCoordSubspace (2 * m) m, finrank_stdCoordSubspace (by omega),
                fun _ => 0, fun _ => Submodule.zero_mem _, fun _ => 0,
                fun _ => Submodule.zero_mem _⟩
          else
            PMF.pure ⟨stdCoordSubspace (2 * m) m, finrank_stdCoordSubspace (by omega),
              fun _ => 0, fun _ => Submodule.zero_mem _, fun _ => 0,
              fun _ => Submodule.zero_mem _⟩
        else
          PMF.pure ⟨stdCoordSubspace (2 * m) m, finrank_stdCoordSubspace (by omega),
            fun _ => 0, fun _ => Submodule.zero_mem _, fun _ => 0,
            fun _ => Submodule.zero_mem _⟩

theorem banknoteVectorsPMF_apply {m : ℕ} (bv : BanknoteVectors m) :
    banknoteVectorsPMF m bv =
      uniformSubspacePMF (2 * m) m (by omega) bv.A *
        uniformVecTupleInSubspacePMF bv.A m bv.v *
        uniformVecTupleInSubspacePMF (orthComplement bv.A) m bv.w := by
  classical
  unfold banknoteVectorsPMF
  rw [PMF.bind_apply, tsum_eq_single bv.A]
  · rw [PMF.bind_apply, tsum_eq_single bv.v]
    · rw [PMF.bind_apply, tsum_eq_single bv.w]
      · split_ifs with h1 h2 h3
        · rw [PMF.pure_apply_self, mul_one, mul_assoc]
        · exact absurd bv.hw h3
        · exact absurd bv.hv h2
        · exact absurd bv.hA h1
      · intro w hw_ne
        by_cases hwin : ∀ j, w j ∈ orthComplement bv.A
        · split_ifs
          · rw [PMF.pure_apply]
            split_ifs with h
            · exact absurd (congrArg BanknoteVectors.w h).symm hw_ne
            · rw [mul_zero]
          · exact absurd bv.hv ‹_›
          · exact absurd bv.hA ‹_›
        · push Not at hwin; rcases hwin with ⟨j, hj⟩
          have hz : uniformVecTupleInSubspacePMF (orthComplement bv.A) m w = 0 := by
            rw [uniformVecTupleInSubspacePMF_apply]
            exact Finset.prod_eq_zero (mem_univ j) (by rw [uniformInSubspacePMF_apply]; simp [hj])
          rw [hz, zero_mul]
    · intro v hv_ne
      by_cases hvin : ∀ i, v i ∈ bv.A
      · rw [PMF.bind_apply, mul_eq_zero]; right
        rw [tsum_eq_zero_iff]; intro w
        by_cases hwin : ∀ j, w j ∈ orthComplement bv.A
        · split_ifs
          · rw [PMF.pure_apply]
            split_ifs with h
            · exact absurd (congrArg BanknoteVectors.v h).symm hv_ne
            · rw [mul_zero]
          · exact absurd bv.hA ‹_›
        · push Not at hwin; rcases hwin with ⟨j, hj⟩
          have hz : uniformVecTupleInSubspacePMF (orthComplement bv.A) m w = 0 := by
            rw [uniformVecTupleInSubspacePMF_apply]
            exact Finset.prod_eq_zero (mem_univ j) (by rw [uniformInSubspacePMF_apply]; simp [hj])
          rw [hz, zero_mul]
      · push Not at hvin; rcases hvin with ⟨i, hi⟩
        have hz : uniformVecTupleInSubspacePMF bv.A m v = 0 := by
          rw [uniformVecTupleInSubspacePMF_apply]
          exact Finset.prod_eq_zero (mem_univ i) (by rw [uniformInSubspacePMF_apply]; simp [hi])
        rw [hz, zero_mul]
  · intro A hA_ne
    by_cases hAd : Module.finrank (ZMod 2) A = m
    · rw [PMF.bind_apply, mul_eq_zero]; right
      rw [tsum_eq_zero_iff]; intro v
      by_cases hvin : ∀ i, v i ∈ A
      · rw [PMF.bind_apply, mul_eq_zero]; right
        rw [tsum_eq_zero_iff]; intro w
        by_cases hwin : ∀ j, w j ∈ orthComplement A
        · split_ifs
          · rw [PMF.pure_apply]
            split_ifs with h
            · exact absurd (congrArg BanknoteVectors.A h).symm hA_ne
            · rw [mul_zero]
          · exact absurd hAd ‹_›
        · push Not at hwin; rcases hwin with ⟨j, hj⟩
          have hz : uniformVecTupleInSubspacePMF (orthComplement A) m w = 0 := by
            rw [uniformVecTupleInSubspacePMF_apply]
            exact Finset.prod_eq_zero (mem_univ j) (by rw [uniformInSubspacePMF_apply]; simp [hj])
          rw [hz, zero_mul]
      · push Not at hvin; rcases hvin with ⟨i, hi⟩
        have hz : uniformVecTupleInSubspacePMF A m v = 0 := by
          rw [uniformVecTupleInSubspacePMF_apply]
          exact Finset.prod_eq_zero (mem_univ i) (by rw [uniformInSubspacePMF_apply]; simp [hi])
        rw [hz, zero_mul]
    · have hz : uniformSubspacePMF (2 * m) m (by omega) A = 0 := by
        rw [uniformSubspacePMF_apply]
        have hnm : A ∉ subspacesOfDim (2 * m) m := fun h => hAd (mem_subspacesOfDim.mp h)
        simp [hnm]
      rw [hz, zero_mul]

theorem banknoteVectorsPMF_map_v {m : ℕ} (i₀ : Fin m) :
    (banknoteVectorsPMF m).map (fun b => b.v i₀) =
      (uniformSubspacePMF (2 * m) m (by omega)).bind fun A => uniformInSubspacePMF A := by
  classical
  unfold banknoteVectorsPMF
  rw [PMF.map_bind]
  refine bind_congr_on_support _ _ _ fun A hA => ?_
  have hAdim : Module.finrank (ZMod 2) A = m := by rwa [mem_support_uniformSubspacePMF] at hA
  rw [PMF.map_bind]
  have hred : ((uniformVecTupleInSubspacePMF A m).bind fun v =>
      ((uniformVecTupleInSubspacePMF (orthComplement A) m).bind fun w =>
        if hA' : Module.finrank (ZMod 2) A = m then
          if hv : ∀ i, v i ∈ A then
            if hw : ∀ j, w j ∈ orthComplement A then
              PMF.pure (BanknoteVectors.mk A hA' v hv w hw)
            else
              PMF.pure (BanknoteVectors.mk (stdCoordSubspace (2 * m) m)
                (finrank_stdCoordSubspace (by omega))
                (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ => 0)
                (fun _ => Submodule.zero_mem _))
          else
            PMF.pure (BanknoteVectors.mk (stdCoordSubspace (2 * m) m)
              (finrank_stdCoordSubspace (by omega))
              (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ => 0)
              (fun _ => Submodule.zero_mem _))
        else
          PMF.pure (BanknoteVectors.mk (stdCoordSubspace (2 * m) m)
            (finrank_stdCoordSubspace (by omega))
            (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ => 0)
            (fun _ => Submodule.zero_mem _))).map (fun b => b.v i₀)) =
      (uniformVecTupleInSubspacePMF A m).bind fun v => PMF.pure (v i₀) := by
    refine bind_congr_on_support _ _ _ fun v hv => ?_
    have hv_mem : ∀ i, v i ∈ A := fun i => by
      rw [PMF.mem_support_iff, uniformVecTupleInSubspacePMF_apply] at hv
      have hne : uniformInSubspacePMF A (v i) ≠ 0 := fun h0 =>
        hv (Finset.prod_eq_zero (mem_univ i) h0)
      exact mem_support_uniformInSubspacePMF.mp (by rwa [PMF.mem_support_iff])
    rw [PMF.map_bind]
    refine (bind_congr_on_support _ _ _ fun w hw => ?_).trans (PMF.bind_const _ _)
    have hw_mem : ∀ j, w j ∈ orthComplement A := fun j => by
      rw [PMF.mem_support_iff, uniformVecTupleInSubspacePMF_apply] at hw
      have hne : uniformInSubspacePMF (orthComplement A) (w j) ≠ 0 := fun h0 =>
        hw (Finset.prod_eq_zero (mem_univ j) h0)
      exact mem_support_uniformInSubspacePMF.mp (by rwa [PMF.mem_support_iff])
    simp [hAdim, hv_mem, hw_mem]
  rw [hred]
  ext x
  rw [PMF.bind_apply, tsum_fintype]
  let e : (Fin m → Vec (2 * m)) ≃ (Vec (2 * m) × ({i : Fin m // i ≠ i₀} → Vec (2 * m))) :=
    { toFun := fun v => (v i₀, fun i => v i.1)
      invFun := fun p i => if hi : i = i₀ then p.1 else p.2 ⟨i, hi⟩
      left_inv := fun v => funext fun i => by by_cases hi : i = i₀ <;> simp [hi]
      right_inv := fun ⟨x', rest⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi]) }
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [sum_eq_single x
    (fun y _ hy => sum_eq_zero fun rest _ => by
      have hne : x ≠ y := hy.symm
      simp [e, PMF.pure_apply, hne])
    (fun h => absurd (mem_univ _) h)]
  have hprod : ∀ rest : {i : Fin m // i ≠ i₀} → Vec (2 * m),
      uniformVecTupleInSubspacePMF A m (e.symm (x, rest)) * PMF.pure (e.symm (x, rest) i₀) x =
        uniformInSubspacePMF A x *
          ∏ i : {i : Fin m // i ≠ i₀}, uniformInSubspacePMF A (rest i) := fun rest => by
    have hev : e.symm (x, rest) i₀ = x := by simp [e]
    rw [hev, PMF.pure_apply_self, mul_one, uniformVecTupleInSubspacePMF_apply]
    rw [← Finset.mul_prod_erase _ _ (mem_univ i₀), hev]
    congr 1
    refine Finset.prod_bij (fun i hi => ⟨i, (mem_erase.mp hi).1⟩)
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨i, hi⟩ _ => ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩, rfl⟩)
      (fun i hi => by
        have hne : i ≠ i₀ := (mem_erase.mp hi).1
        simp [e, hne])
  simp_rw [hprod, ← mul_sum]
  have hsum1 : ∑ rest : {i : Fin m // i ≠ i₀} → Vec (2 * m),
      ∏ i : {i : Fin m // i ≠ i₀}, uniformInSubspacePMF A (rest i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {i : Fin m // i ≠ i₀}) (y : Vec (2 * m)) =>
      uniformInSubspacePMF A y)]
    refine Finset.prod_eq_one fun _ _ => ?_
    simpa [tsum_fintype] using PMF.tsum_coe (uniformInSubspacePMF A)
  rw [hsum1, mul_one]

/-- Tensor product of `m_notes` subspace states `⨂_{r} |A_r⟩`. -/
noncomputable def multiSubspaceState {m_notes n : ℕ} (A : Fin m_notes → SubspaceZ2 n) :
    EuclideanSpace ℂ (Fin m_notes → Vec n) :=
  WithLp.toLp 2 fun f => ∏ r : Fin m_notes, (subspaceState (A r)).ofLp (f r)

theorem multiSubspaceState_apply {m_notes n : ℕ} (A : Fin m_notes → SubspaceZ2 n)
    (f : Fin m_notes → Vec n) :
    (multiSubspaceState A).ofLp f = ∏ r : Fin m_notes, (subspaceState (A r)).ofLp (f r) := by
  rfl

@[simp] theorem norm_multiSubspaceState {m_notes n : ℕ} (A : Fin m_notes → SubspaceZ2 n) :
    ‖multiSubspaceState A‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ f : Fin m_notes → Vec n,
      ‖(multiSubspaceState A).ofLp f‖ ^ 2 =
        ∏ r : Fin m_notes, ‖(subspaceState (A r)).ofLp (f r)‖ ^ 2 := fun f => by
    rw [multiSubspaceState_apply, norm_prod, Finset.prod_pow]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun r x => ‖(subspaceState (A r)).ofLp x‖ ^ 2)]
  refine Finset.prod_eq_one fun r _ => ?_
  rw [← EuclideanSpace.norm_sq_eq, norm_subspaceState, one_pow]

/-- Indicator of whether encryption key index `idx : Fin (2 * m)` is revealed to at least one of
the `C` corrupted users (indices `N - C, …, N - 1`). -/
def isAdvEncIdx {N C m t : ℕ} (hCN : C ≤ N)
    (I_all J_all : Fin N → Fin t → Fin m) (idx : Fin (2 * m)) : Bool :=
  if h : idx.1 < m then
    decide (∃ (k : Fin C) (l : Fin t), I_all ⟨N - C + k.1, by omega⟩ l = ⟨idx.1, h⟩)
  else
    decide (∃ (k : Fin C) (l : Fin t), J_all ⟨N - C + k.1, by omega⟩ l = ⟨idx.1 - m, by omega⟩)

theorem isAdvEncIdx_eq {N C m t : ℕ} (hCN : C ≤ N)
    (I_all J_all : Fin N → Fin t → Fin m) (idx : Fin (2 * m)) :
    isAdvEncIdx hCN I_all J_all idx =
      if h : idx.1 < m then
        decide (∃ (k : Fin C) (l : Fin t), I_all ⟨N - C + k.1, by omega⟩ l = ⟨idx.1, h⟩)
      else
        decide (∃ (k : Fin C) (l : Fin t),
          J_all ⟨N - C + k.1, by omega⟩ l = ⟨idx.1 - m, by omega⟩) := by rfl

/-- Look up the first valid banknote index `r : Fin m_notes` matching ciphertext tuple `c`. -/
def findNoteIdx {m_notes : ℕ} {α : Type*} [DecidableEq α]
    (validCs : Fin m_notes → α) (c : α) : Option (Fin m_notes) :=
  (List.finRange m_notes).find? (fun r => decide (validCs r = c))

theorem findNoteIdx_spec {m_notes : ℕ} {α : Type*} [DecidableEq α]
    {validCs : Fin m_notes → α} {c : α} {r : Fin m_notes}
    (h : findNoteIdx validCs c = some r) : validCs r = c := by
  unfold findNoteIdx at h
  exact of_decide_eq_true (List.find?_some (p := fun r => decide (validCs r = c)) h)

theorem findNoteIdx_isSome_iff {m_notes : ℕ} {α : Type*} [DecidableEq α]
    (validCs : Fin m_notes → α) (c : α) :
    (findNoteIdx validCs c).isSome = true ↔ ∃ r : Fin m_notes, validCs r = c := by
  unfold findNoteIdx
  rw [List.find?_isSome]
  constructor
  · rintro ⟨r, _, hr⟩; exact ⟨r, of_decide_eq_true hr⟩
  · rintro ⟨r, hr⟩; exact ⟨r, List.mem_finRange r, decide_eq_true hr⟩

theorem findNoteIdx_eq_some_of_injective {m_notes : ℕ} {α : Type*} [DecidableEq α]
    {validCs : Fin m_notes → α} (hinj : Function.Injective validCs) (r : Fin m_notes) :
    findNoteIdx validCs (validCs r) = some r := by
  have hsome : (findNoteIdx validCs (validCs r)).isSome = true :=
    (findNoteIdx_isSome_iff validCs (validCs r)).mpr ⟨r, rfl⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨r', hr'⟩
  have heq : validCs r' = validCs r := findNoteIdx_spec hr'
  rw [hinj heq] at hr'
  exact hr'

/-- Construct the `C` corrupted `FullSVK`s from `(pk, encKeys, I_all, J_all)`. -/
def mkCorruptedSVKs {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (pk : Sig.PK lam) (sk : Sig.SK lam)
    (encKeys : Fin (2 * P.m lam) → Enc.Key lam)
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) :
    Fin (P.C lam) → FullSVK P Enc Sig lam :=
  fun k =>
    let idx : Fin (P.N lam) := ⟨P.N lam - P.C lam + k.1, by have := P.C_lt_N lam; omega⟩
    mkFullSVK ⟨pk, sk, encKeys⟩ (I_all idx) (J_all idx)

theorem mkCorruptedSVKs_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (pk : Sig.PK lam) (sk : Sig.SK lam)
    (encKeys : Fin (2 * P.m lam) → Enc.Key lam)
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) (k : Fin (P.C lam)) :
    mkCorruptedSVKs (P := P) (Enc := Enc) (Sig := Sig) pk sk encKeys I_all J_all k =
      mkFullSVK ⟨pk, sk, encKeys⟩
        (I_all ⟨P.N lam - P.C lam + k.1, by have := P.C_lt_N lam; omega⟩)
        (J_all ⟨P.N lam - P.C lam + k.1, by have := P.C_lt_N lam; omega⟩) := by rfl

/-- Construct the `N - C` honest `FullSVK`s from `(pk, encKeys, I_all, J_all)`. -/
def mkHonestSVKs {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (pk : Sig.PK lam) (sk : Sig.SK lam)
    (encKeys : Fin (2 * P.m lam) → Enc.Key lam)
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) :
    Fin (P.N lam - P.C lam) → FullSVK P Enc Sig lam :=
  fun id =>
    let idx : Fin (P.N lam) := ⟨id.1, by omega⟩
    mkFullSVK ⟨pk, sk, encKeys⟩ (I_all idx) (J_all idx)

theorem mkHonestSVKs_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (pk : Sig.PK lam) (sk : Sig.SK lam)
    (encKeys : Fin (2 * P.m lam) → Enc.Key lam)
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (id : Fin (P.N lam - P.C lam)) :
    mkHonestSVKs (P := P) (Enc := Enc) (Sig := Sig) pk sk encKeys I_all J_all id =
      mkFullSVK ⟨pk, sk, encKeys⟩ (I_all ⟨id.1, by omega⟩) (J_all ⟨id.1, by omega⟩) := by rfl

theorem mkHonestSVKs_pk {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (pk : Sig.PK lam) (sk : Sig.SK lam)
    (encKeys : Fin (2 * P.m lam) → Enc.Key lam)
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (id : Fin (P.N lam - P.C lam)) :
    (mkHonestSVKs (P := P) (Enc := Enc) (Sig := Sig) pk sk encKeys I_all J_all id).pk = pk := by
  rw [mkHonestSVKs_apply, mkFullSVK_pk]

/-- Corrupted `FullSVK`s depend only on `encKeys idx` for indices with `isAdvEncIdx = true`. -/
theorem mkCorruptedSVKs_congr_keys {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (pk : Sig.PK lam) (sk₁ sk₂ : Sig.SK lam)
    (encKeys₁ encKeys₂ : Fin (2 * P.m lam) → Enc.Key lam)
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (hkeys : ∀ idx, isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all idx = true →
      encKeys₁ idx = encKeys₂ idx) :
    mkCorruptedSVKs (P := P) (Enc := Enc) (Sig := Sig) pk sk₁ encKeys₁ I_all J_all =
      mkCorruptedSVKs (P := P) (Enc := Enc) (Sig := Sig) pk sk₂ encKeys₂ I_all J_all := by
  funext k
  refine FullSVK.ext ?_ ?_ ?_ (funext fun i => ?_) (funext fun j => ?_)
  · simp only [mkCorruptedSVKs, mkFullSVK_pk]
  · simp only [mkCorruptedSVKs, mkFullSVK_I]
  · simp only [mkCorruptedSVKs, mkFullSVK_J]
  · simp only [mkCorruptedSVKs, mkFullSVK_vKeys]
    split_ifs with hi
    · congr 1
      apply hkeys ⟨i.1, by omega⟩
      simp only [isAdvEncIdx, i.isLt, ↓reduceDIte, decide_eq_true_eq]
      rcases Finset.mem_image.mp hi with ⟨l, _, hl⟩
      exact ⟨k, l, hl⟩
    · rfl
  · simp only [mkCorruptedSVKs, mkFullSVK_wKeys]
    split_ifs with hj
    · congr 1
      apply hkeys ⟨P.m lam + j.1, by omega⟩
      have hnot : ¬ (P.m lam + j.1 < P.m lam) := by omega
      simp only [isAdvEncIdx, hnot, ↓reduceDIte, decide_eq_true_eq]
      rcases Finset.mem_image.mp hj with ⟨l, _, hl⟩
      refine ⟨k, l, ?_⟩
      convert hl using 1
      exact Fin.ext (by dsimp; omega)
    · rfl

/-! ### Generic block-diagonal verifier operators, slicing, and POVM perturbation bounds -/

/-- General POVM probability perturbation bound: for any complete linear measurement family `M`
and any event `S`, the event probabilities on unit states `Φ₁, Φ₂` differ by at most
`2 * ‖Φ₁ - Φ₂‖`. -/
theorem abs_povm_prob_sub_le {Ω B : Type*} [Fintype Ω] [Fintype B]
    (M : Ω → EuclideanSpace ℂ B →ₗ[ℂ] EuclideanSpace ℂ B)
    (hM : ∀ ψ, ∑ ω : Ω, ‖M ω ψ‖ ^ 2 = ‖ψ‖ ^ 2)
    (S : Finset Ω) {Φ₁ Φ₂ : EuclideanSpace ℂ B} (hΦ₁ : ‖Φ₁‖ = 1) (hΦ₂ : ‖Φ₂‖ = 1) :
    |(∑ ω ∈ S, ‖M ω Φ₁‖ ^ 2) - (∑ ω ∈ S, ‖M ω Φ₂‖ ^ 2)| ≤ 2 * ‖Φ₁ - Φ₂‖ := by
  classical
  let V : EuclideanSpace ℂ B → EuclideanSpace ℂ (Ω × B) := fun ψ =>
    WithLp.toLp 2 fun p => if p.1 ∈ S then (M p.1 ψ).ofLp p.2 else 0
  have hV_sq : ∀ ψ, ‖V ψ‖ ^ 2 = ∑ ω ∈ S, ‖M ω ψ‖ ^ 2 := fun ψ => by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hpt : ∀ ω : Ω,
        ∑ b : B, ‖(V ψ).ofLp (ω, b)‖ ^ 2 = if ω ∈ S then ‖M ω ψ‖ ^ 2 else 0 := fun ω => by
      by_cases hω : ω ∈ S
      · simp only [hω, ↓reduceIte, EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun b _ => by simp [V, hω]
      · simp only [hω, ↓reduceIte]
        exact sum_eq_zero fun b _ => by simp [V, hω]
    simp_rw [hpt, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hV_sub : V (Φ₁ - Φ₂) = V Φ₁ - V Φ₂ := by
    ext ⟨ω, b⟩
    simp only [V, PiLp.sub_apply]
    split_ifs <;> simp [map_sub]
  have hV_le : ∀ ψ, ‖V ψ‖ ≤ ‖ψ‖ := fun ψ => by
    have hsq : ‖V ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      rw [hV_sq, ← hM ψ]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [← hV_sq Φ₁, ← hV_sq Φ₂]
  have hfact : ‖V Φ₁‖ ^ 2 - ‖V Φ₂‖ ^ 2 = (‖V Φ₁‖ - ‖V Φ₂‖) * (‖V Φ₁‖ + ‖V Φ₂‖) := by ring
  rw [hfact, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hdiff : |‖V Φ₁‖ - ‖V Φ₂‖| ≤ ‖Φ₁ - Φ₂‖ := by
    calc |‖V Φ₁‖ - ‖V Φ₂‖| ≤ ‖V Φ₁ - V Φ₂‖ := abs_norm_sub_norm_le _ _
      _ = ‖V (Φ₁ - Φ₂)‖ := by rw [← hV_sub]
      _ ≤ ‖Φ₁ - Φ₂‖ := hV_le _
  have hsum : ‖V Φ₁‖ + ‖V Φ₂‖ ≤ 2 := by
    linarith [hV_le Φ₁, hV_le Φ₂, hΦ₁, hΦ₂]
  nlinarith [abs_nonneg (‖V Φ₁‖ - ‖V Φ₂‖), norm_nonneg (V Φ₁), norm_nonneg (V Φ₂)]

/-- Parameterized single-banknote Full FQM verification branch operator: checks `validPred c σ`,
then applies `verBranch (Vfn c) (Wfn c) b.2.1 b.2.2` on the quantum `Vec (2 * m)` register. -/
noncomputable def genFullVerOp {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ}
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (b : Bool × Bool × Bool) :
    EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam) →ₗ[ℂ]
      EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam) where
  toFun ψ := WithLp.toLp 2 fun ⟨x, c, σ⟩ =>
    if validPred c σ = true then
      if b.1 = true then
        (verBranch (Vfn c) (Wfn c) b.2.1 b.2.2
          (WithLp.toLp 2 fun x' => ψ.ofLp (x', c, σ))).ofLp x
      else 0
    else
      if b = (false, false, false) then ψ.ofLp (x, c, σ) else 0
  map_add' ψ₁ ψ₂ := by
    ext ⟨x, c, σ⟩
    simp only [PiLp.add_apply]
    change (if validPred c σ = true then
        if b.1 = true then
          (verBranch (Vfn c) (Wfn c) b.2.1 b.2.2
            (WithLp.toLp 2 fun x' => ψ₁.ofLp (x', c, σ) + ψ₂.ofLp (x', c, σ))).ofLp x
        else 0
      else if b = (false, false, false) then ψ₁.ofLp (x, c, σ) + ψ₂.ofLp (x, c, σ) else 0) = _
    have hsplit : (WithLp.toLp 2 fun x' : Vec (2 * P.m lam) =>
        ψ₁.ofLp (x', c, σ) + ψ₂.ofLp (x', c, σ)) =
        (WithLp.toLp 2 fun x' => ψ₁.ofLp (x', c, σ)) +
        (WithLp.toLp 2 fun x' => ψ₂.ofLp (x', c, σ)) := rfl
    split_ifs <;> simp [hsplit, map_add]
  map_smul' α ψ := by
    ext ⟨x, c, σ⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (if validPred c σ = true then
        if b.1 = true then
          (verBranch (Vfn c) (Wfn c) b.2.1 b.2.2
            (WithLp.toLp 2 fun x' => α * ψ.ofLp (x', c, σ))).ofLp x
        else 0
      else if b = (false, false, false) then α * ψ.ofLp (x, c, σ) else 0) = _
    have hsplit : (WithLp.toLp 2 fun x' : Vec (2 * P.m lam) => α * ψ.ofLp (x', c, σ)) =
        α • (WithLp.toLp 2 fun x' => ψ.ofLp (x', c, σ)) := rfl
    split_ifs <;> simp [hsplit, map_smul]

theorem genFullVerOp_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ}
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (b : Bool × Bool × Bool) (ψ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam))
    (x : Vec (2 * P.m lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam) :
    (genFullVerOp validPred Vfn Wfn b ψ).ofLp (x, c, σ) =
      if validPred c σ = true then
        if b.1 = true then
          (verBranch (Vfn c) (Wfn c) b.2.1 b.2.2
            (WithLp.toLp 2 fun x' => ψ.ofLp (x', c, σ))).ofLp x
        else 0
      else
        if b = (false, false, false) then ψ.ofLp (x, c, σ) else 0 := by rfl

/-- Single-block (`Vec (2 * m)`-only) linear action of `genFullVerOp` for a fixed `(c, σ)`. -/
noncomputable def blockVerOp {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ}
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam) (b : Bool × Bool × Bool) :
    EuclideanSpace ℂ (Vec (2 * P.m lam)) →ₗ[ℂ] EuclideanSpace ℂ (Vec (2 * P.m lam)) :=
  if validPred c σ = true then
    if b.1 = true then verBranch (Vfn c) (Wfn c) b.2.1 b.2.2 else 0
  else
    if b = (false, false, false) then LinearMap.id else 0

theorem blockVerOp_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ}
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam) (b : Bool × Bool × Bool) :
    blockVerOp validPred Vfn Wfn c σ b =
      if validPred c σ = true then
        if b.1 = true then verBranch (Vfn c) (Wfn c) b.2.1 b.2.2 else 0
      else
        if b = (false, false, false) then LinearMap.id else 0 := by rfl

theorem blockVerOp_complete {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ}
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam)
    (φ : EuclideanSpace ℂ (Vec (2 * P.m lam))) :
    ∑ b : Bool × Bool × Bool, ‖blockVerOp validPred Vfn Wfn c σ b φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  by_cases hp : validPred c σ = true
  · rw [Fintype.sum_prod_type]
    rw [sum_eq_single true
      (fun b₁ _ hb₁ => sum_eq_zero fun b₂ _ => by simp [blockVerOp, hp, hb₁])
      (fun h => absurd (mem_univ _) h)]
    have hpt : ∀ b₂ : Bool × Bool,
        ‖blockVerOp validPred Vfn Wfn c σ (true, b₂) φ‖ ^ 2 =
          ‖verBranch (Vfn c) (Wfn c) b₂.1 b₂.2 φ‖ ^ 2 := fun b₂ => by
      simp [blockVerOp, hp]
    simp_rw [hpt]
    exact sum_norm_sq_verBranch (Vfn c) (Wfn c) φ
  · rw [sum_eq_single (false, false, false)
      (fun b _ hb => by simp [blockVerOp, hp, hb])
      (fun h => absurd (mem_univ _) h)]
    simp [blockVerOp, hp]

theorem genFullVerOp_eq_fullVerOp {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (svk : FullSVK P Enc Sig lam) (b : Bool × Bool × Bool) :
    genFullVerOp (Sig.verify lam svk.pk) (fullVerSubspaceV svk) (fullVerSubspaceW svk) b =
      fullVerOp svk b := by
  ext ψ ⟨x, c, σ⟩
  rw [genFullVerOp_apply, fullVerOp_apply]

/-- Lift a single-slot linear map `L` onto coordinate `k` of `Fin u → Vec n`. -/
noncomputable def liftSlotVecLin {n u : ℕ} (k : Fin u)
    (L : EuclideanSpace ℂ (Vec n) →ₗ[ℂ] EuclideanSpace ℂ (Vec n)) :
    EuclideanSpace ℂ (Fin u → Vec n) →ₗ[ℂ] EuclideanSpace ℂ (Fin u → Vec n) where
  toFun φ := WithLp.toLp 2 fun xs =>
    (L (WithLp.toLp 2 fun x => φ.ofLp (Function.update xs k x))).ofLp (xs k)
  map_add' φ₁ φ₂ := by
    ext xs
    have h : (WithLp.toLp 2 fun x : Vec n => (φ₁ + φ₂).ofLp (Function.update xs k x)) =
        (WithLp.toLp 2 fun x => φ₁.ofLp (Function.update xs k x)) +
        (WithLp.toLp 2 fun x => φ₂.ofLp (Function.update xs k x)) := rfl
    change (L (WithLp.toLp 2 fun x : Vec n => (φ₁ + φ₂).ofLp (Function.update xs k x))).ofLp
      (xs k) = _
    rw [h, map_add]; rfl
  map_smul' α φ := by
    ext xs
    have h : (WithLp.toLp 2 fun x : Vec n => (α • φ).ofLp (Function.update xs k x)) =
        α • (WithLp.toLp 2 fun x => φ.ofLp (Function.update xs k x)) := rfl
    change (L (WithLp.toLp 2 fun x : Vec n => (α • φ).ofLp (Function.update xs k x))).ofLp
      (xs k) = _
    rw [h, map_smul]; rfl

theorem liftSlotVecLin_apply {n u : ℕ} (k : Fin u)
    (L : EuclideanSpace ℂ (Vec n) →ₗ[ℂ] EuclideanSpace ℂ (Vec n))
    (φ : EuclideanSpace ℂ (Fin u → Vec n)) (xs : Fin u → Vec n) :
    (liftSlotVecLin k L φ).ofLp xs =
      (L (WithLp.toLp 2 fun x => φ.ofLp (Function.update xs k x))).ofLp (xs k) := by rfl

/-- Parameterized `u`-slot verification operator on `(Fin u → FullNoteBasis) × W`. -/
noncomputable def genFullVerMultiOpAux {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (ω : Fin u → Bool × Bool × Bool) :
    ∀ k : ℕ, k ≤ u →
      EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W) →ₗ[ℂ]
        EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)
  | 0, _ => LinearMap.id
  | k + 1, hk =>
    FQMScheme.liftSlotLin ⟨k, hk⟩
      (genFullVerOp (validPred ⟨k, hk⟩) (Vfn ⟨k, hk⟩) (Wfn ⟨k, hk⟩) (ω ⟨k, hk⟩)) ∘ₗ
      genFullVerMultiOpAux validPred Vfn Wfn ω k (Nat.le_of_succ_le hk)

/-- Full `u`-slot parameterized verification operator. -/
noncomputable def genFullVerMultiOp {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (ω : Fin u → Bool × Bool × Bool) :
    EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W) →ₗ[ℂ]
      EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W) :=
  genFullVerMultiOpAux validPred Vfn Wfn ω u le_rfl

theorem genFullVerMultiOp_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (ω : Fin u → Bool × Bool × Bool) :
    genFullVerMultiOp (W := W) validPred Vfn Wfn ω =
      genFullVerMultiOpAux (W := W) validPred Vfn Wfn ω u le_rfl := by rfl

theorem genFullVerMultiOpAux_zero {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (ω : Fin u → Bool × Bool × Bool) :
    genFullVerMultiOpAux (W := W) validPred Vfn Wfn ω 0 (Nat.zero_le u) = LinearMap.id := by rfl

theorem genFullVerMultiOpAux_succ {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (ω : Fin u → Bool × Bool × Bool) (k : ℕ) (hk : k + 1 ≤ u) :
    genFullVerMultiOpAux (W := W) validPred Vfn Wfn ω (k + 1) hk =
      FQMScheme.liftSlotLin ⟨k, hk⟩
        (genFullVerOp (validPred ⟨k, hk⟩) (Vfn ⟨k, hk⟩) (Wfn ⟨k, hk⟩) (ω ⟨k, hk⟩)) ∘ₗ
        genFullVerMultiOpAux validPred Vfn Wfn ω k (Nat.le_of_succ_le hk) := by rfl

/-- Block-level `u`-slot verification operator on `Fin u → Vec (2 * m)` for fixed classical
`(c, σ)` tuple `cs`. -/
noncomputable def blockMultiOpAux {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam)
    (ω : Fin u → Bool × Bool × Bool) :
    ∀ k : ℕ, k ≤ u →
      EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam)) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam))
  | 0, _ => LinearMap.id
  | k + 1, hk =>
    liftSlotVecLin ⟨k, hk⟩
      (blockVerOp (validPred ⟨k, hk⟩) (Vfn ⟨k, hk⟩) (Wfn ⟨k, hk⟩)
        (cs ⟨k, hk⟩).1 (cs ⟨k, hk⟩).2 (ω ⟨k, hk⟩)) ∘ₗ
      blockMultiOpAux validPred Vfn Wfn cs ω k (Nat.le_of_succ_le hk)

/-- Full `u`-slot block-level verification operator for fixed classical tuple `cs`. -/
noncomputable def blockMultiOp {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam)
    (ω : Fin u → Bool × Bool × Bool) :
    EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam)) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam)) :=
  blockMultiOpAux validPred Vfn Wfn cs ω u le_rfl

theorem blockMultiOp_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam)
    (ω : Fin u → Bool × Bool × Bool) :
    blockMultiOp validPred Vfn Wfn cs ω = blockMultiOpAux validPred Vfn Wfn cs ω u le_rfl := by
  rfl

theorem blockMultiOpAux_zero {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam)
    (ω : Fin u → Bool × Bool × Bool) :
    blockMultiOpAux validPred Vfn Wfn cs ω 0 (Nat.zero_le u) = LinearMap.id := by rfl

theorem blockMultiOpAux_succ {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam)
    (ω : Fin u → Bool × Bool × Bool) (k : ℕ) (hk : k + 1 ≤ u) :
    blockMultiOpAux validPred Vfn Wfn cs ω (k + 1) hk =
      liftSlotVecLin ⟨k, hk⟩
        (blockVerOp (validPred ⟨k, hk⟩) (Vfn ⟨k, hk⟩) (Wfn ⟨k, hk⟩)
          (cs ⟨k, hk⟩).1 (cs ⟨k, hk⟩).2 (ω ⟨k, hk⟩)) ∘ₗ
        blockMultiOpAux validPred Vfn Wfn cs ω k (Nat.le_of_succ_le hk) := by rfl

/-- Classical-block slice of `Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis) × W)` at `(cs, w)`. -/
noncomputable def fullNoteSlice {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*}
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam) (w : W) :
    EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam)) :=
  WithLp.toLp 2 fun xs => Φ.ofLp (fun k => (xs k, (cs k).1, (cs k).2), w)

theorem fullNoteSlice_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*}
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam) (w : W)
    (xs : Fin u → Vec (2 * P.m lam)) :
    (fullNoteSlice Φ cs w).ofLp xs = Φ.ofLp (fun k => (xs k, (cs k).1, (cs k).2), w) := by rfl

/-- Block-diagonality of `genFullVerMultiOpAux`: on classical block `(cs, w)`, it reduces to
`blockMultiOpAux` acting on `fullNoteSlice Φ cs w`. -/
theorem genFullVerMultiOpAux_slice {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (ω : Fin u → Bool × Bool × Bool)
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam) (w : W) :
    ∀ (k : ℕ) (hk : k ≤ u),
      fullNoteSlice (genFullVerMultiOpAux validPred Vfn Wfn ω k hk Φ) cs w =
        blockMultiOpAux validPred Vfn Wfn cs ω k hk (fullNoteSlice Φ cs w) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    ext xs
    simp only [fullNoteSlice, genFullVerMultiOpAux, blockMultiOpAux, LinearMap.comp_apply,
      FQMScheme.liftSlotLin_apply, genFullVerOp_apply, liftSlotVecLin_apply]
    set j : Fin u := ⟨k, hk⟩
    have hupd : ∀ x' : Vec (2 * P.m lam),
        Function.update (fun i : Fin u => (xs i, (cs i).1, (cs i).2)) j (x', (cs j).1, (cs j).2) =
        (fun i : Fin u => (Function.update xs j x' i, (cs i).1, (cs i).2)) := fun x' => by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    have hih := ih (Nat.le_of_succ_le hk)
    have hslice_eq : (WithLp.toLp 2 fun x' : Vec (2 * P.m lam) =>
        (genFullVerMultiOpAux validPred Vfn Wfn ω k (Nat.le_of_succ_le hk) Φ).ofLp
          (Function.update (fun i => (xs i, (cs i).1, (cs i).2)) j (x', (cs j).1, (cs j).2), w)) =
        (WithLp.toLp 2 fun x' : Vec (2 * P.m lam) =>
          (blockMultiOpAux validPred Vfn Wfn cs ω k (Nat.le_of_succ_le hk)
            (fullNoteSlice Φ cs w)).ofLp (Function.update xs j x')) := by
      ext x'
      change (genFullVerMultiOpAux validPred Vfn Wfn ω k (Nat.le_of_succ_le hk) Φ).ofLp
          (Function.update (fun i => (xs i, (cs i).1, (cs i).2)) j (x', (cs j).1, (cs j).2), w) =
        (blockMultiOpAux validPred Vfn Wfn cs ω k (Nat.le_of_succ_le hk)
          (fullNoteSlice Φ cs w)).ofLp (Function.update xs j x')
      rw [hupd x']
      exact congrArg (fun v : EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam)) =>
        v.ofLp (Function.update xs j x')) hih
    have hpt0 : (genFullVerMultiOpAux validPred Vfn Wfn ω k (Nat.le_of_succ_le hk) Φ).ofLp
        (fun i => (xs i, (cs i).1, (cs i).2), w) =
        (blockMultiOpAux validPred Vfn Wfn cs ω k (Nat.le_of_succ_le hk)
          (fullNoteSlice Φ cs w)).ofLp xs :=
      congrArg (fun v : EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam)) => v.ofLp xs) hih
    have hupd_self : Function.update (fun i : Fin u => (xs i, (cs i).1, (cs i).2)) j
        (xs j, (cs j).1, (cs j).2) = fun i => (xs i, (cs i).1, (cs i).2) := by
      funext i; by_cases hi : i = j <;> simp [hi]
    dsimp only [blockVerOp]
    split_ifs with hp hb hbf
    · rw [hslice_eq]; rfl
    · simp
    · rw [hupd_self, hpt0]
      change _ = (WithLp.toLp 2 fun x : Vec (2 * P.m lam) =>
        (blockMultiOpAux validPred Vfn Wfn cs ω k (Nat.le_of_succ_le hk)
          (fullNoteSlice Φ cs w)).ofLp (Function.update xs j x)).ofLp (xs j)
      simp
    · simp

/-- Decomposition of `‖Φ‖ ^ 2` across classical blocks `(cs, w)`. -/
theorem norm_sq_eq_sum_fullNoteSlice {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*} [Fintype W]
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)) :
    ‖Φ‖ ^ 2 =
      ∑ cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
        ∑ w : W, ‖fullNoteSlice Φ cs w‖ ^ 2 := by
  let e : ((Fin u → FullNoteBasis P Enc Sig lam) × W) ≃
      ((Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam) × W ×
        (Fin u → Vec (2 * P.m lam))) :=
    { toFun := fun p => (fun k => (p.1 k).2, p.2, fun k => (p.1 k).1)
      invFun := fun q => (fun k => (q.2.2 k, (q.1 k).1, (q.1 k).2), q.2.1)
      left_inv := fun ⟨f, w⟩ => by ext k <;> rfl
      right_inv := fun ⟨cs, w, xs⟩ => by
        refine Prod.ext (funext fun k => Prod.ext rfl rfl) (Prod.ext rfl (funext fun k => rfl)) }
  rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun cs _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- Completeness of `blockMultiOpAux` summed over all outcome profiles `ω` (with `k` active
slots). -/
theorem blockMultiOpAux_complete {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam)
    (φ : EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam))) :
    ∀ (k : ℕ) (hk : k ≤ u),
      ∑ ω : Fin k → Bool × Bool × Bool,
        ‖blockMultiOpAux validPred Vfn Wfn cs
          (fun i : Fin u => if h : i.1 < k then ω ⟨i.1, h⟩ else (false, false, false)) k hk φ‖ ^ 2 =
        ‖φ‖ ^ 2 := by
  intro k hk
  induction k with
  | zero =>
    rw [Finset.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)
      (fun ω _ hne => absurd (funext fun i => Fin.elim0 i) hne)
      (fun h => absurd (mem_univ _) h)]
    rfl
  | succ k ih =>
    let eFin : (Fin (k + 1) → Bool × Bool × Bool) ≃
        ((Fin k → Bool × Bool × Bool) × (Bool × Bool × Bool)) :=
      { toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last k))
        invFun := fun p => Fin.snoc (α := fun _ => Bool × Bool × Bool) p.1 p.2
        left_inv := fun ω => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun ⟨ω', b⟩ => Prod.ext (funext fun j => by simp) (by simp) }
    rw [← Fintype.sum_equiv eFin.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ ω' : Fin k → Bool × Bool × Bool,
        ∑ b : Bool × Bool × Bool,
          ‖blockMultiOpAux validPred Vfn Wfn cs
            (fun i : Fin u => if h : i.1 < k + 1 then
              Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨i.1, h⟩
              else (false, false, false)) (k + 1) hk φ‖ ^ 2 =
          ‖blockMultiOpAux validPred Vfn Wfn cs
            (fun i : Fin u => if h : i.1 < k then ω' ⟨i.1, h⟩ else (false, false, false))
            k (Nat.le_of_succ_le hk) φ‖ ^ 2 := by
      intro ω'
      set j : Fin u := ⟨k, hk⟩
      have hprefix : ∀ (b : Bool × Bool × Bool) (m : ℕ) (hm : m ≤ k),
          blockMultiOpAux validPred Vfn Wfn cs
            (fun i : Fin u => if h : i.1 < k + 1 then
              Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨i.1, h⟩
              else (false, false, false)) m (hm.trans (Nat.le_of_succ_le hk)) φ =
          blockMultiOpAux validPred Vfn Wfn cs
            (fun i : Fin u => if h : i.1 < k then ω' ⟨i.1, h⟩ else (false, false, false))
            m (hm.trans (Nat.le_of_succ_le hk)) φ := by
        intro b m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [blockMultiOpAux, LinearMap.comp_apply, ihm (Nat.le_of_succ_le hm)]
          have hlt : m < k := hm
          have hlt1 : m < k + 1 := Nat.lt_succ_of_lt hlt
          have hsn : Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨m, hlt1⟩ = ω' ⟨m, hlt⟩ := by
            simp [Fin.snoc, hlt]
          simp [hlt, hlt1, hsn]
      set ψ := blockMultiOpAux validPred Vfn Wfn cs
        (fun i : Fin u => if h : i.1 < k then ω' ⟨i.1, h⟩ else (false, false, false))
        k (Nat.le_of_succ_le hk) φ
      have hstep : ∀ b : Bool × Bool × Bool,
          ‖blockMultiOpAux validPred Vfn Wfn cs
            (fun i : Fin u => if h : i.1 < k + 1 then
              Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨i.1, h⟩
              else (false, false, false)) (k + 1) hk φ‖ ^ 2 =
            ∑ rest : {i : Fin u // i ≠ j} → Vec (2 * P.m lam),
              ‖blockVerOp (validPred j) (Vfn j) (Wfn j) (cs j).1 (cs j).2 b
                (WithLp.toLp 2 fun x : Vec (2 * P.m lam) =>
                  ψ.ofLp (fun i => if hi : i = j then x else rest ⟨i, hi⟩))‖ ^ 2 := by
        intro b
        have hsn_last : (if h : j.1 < k + 1 then
            Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨j.1, h⟩
            else (false, false, false)) = b := by
          have hj1 : j.1 < k + 1 := Nat.lt_succ_self k
          simp only [hj1, ↓reduceDIte]
          change Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b (Fin.last k) = b
          simp
        have hcomp : blockMultiOpAux validPred Vfn Wfn cs
            (fun i : Fin u => if h : i.1 < k + 1 then
              Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨i.1, h⟩
              else (false, false, false)) (k + 1) hk φ =
            WithLp.toLp 2 fun xs =>
              (blockVerOp (validPred j) (Vfn j) (Wfn j) (cs j).1 (cs j).2 b
                (WithLp.toLp 2 fun x => ψ.ofLp (Function.update xs j x))).ofLp (xs j) := by
          ext xs
          simp only [blockMultiOpAux, LinearMap.comp_apply, liftSlotVecLin_apply,
            hprefix b k le_rfl]
          rw [hsn_last]
        rw [hcomp, EuclideanSpace.norm_sq_eq]
        let eSplit : (Fin u → Vec (2 * P.m lam)) ≃
            (({i : Fin u // i ≠ j} → Vec (2 * P.m lam)) × Vec (2 * P.m lam)) :=
          { toFun := fun xs => (fun i => xs i.1, xs j)
            invFun := fun p i => if hi : i = j then p.2 else p.1 ⟨i, hi⟩
            left_inv := fun xs => funext fun i => by by_cases hi : i = j <;> simp [hi]
            right_inv := fun ⟨rest, x⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (by simp) }
        rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine sum_congr rfl fun rest _ => ?_
        rw [EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun x _ => ?_
        have hupd : Function.update (eSplit.symm (rest, x)) j =
            fun x' i => if hi : i = j then x' else rest ⟨i, hi⟩ := by
          funext x' i
          by_cases hi : i = j
          · subst hi; simp [eSplit]
          · simp [eSplit, hi]
        have hjval : eSplit.symm (rest, x) j = x := by simp [eSplit]
        change ‖(blockVerOp (validPred j) (Vfn j) (Wfn j) (cs j).1 (cs j).2 b
          (WithLp.toLp 2 fun x' => ψ.ofLp (Function.update (eSplit.symm (rest, x)) j x'))).ofLp
            (eSplit.symm (rest, x) j)‖ ^ 2 = _
        rw [hupd, hjval]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      simp_rw [blockVerOp_complete]
      let eSplit : (Fin u → Vec (2 * P.m lam)) ≃
          (({i : Fin u // i ≠ j} → Vec (2 * P.m lam)) × Vec (2 * P.m lam)) :=
        { toFun := fun xs => (fun i => xs i.1, xs j)
          invFun := fun p i => if hi : i = j then p.2 else p.1 ⟨i, hi⟩
          left_inv := fun xs => funext fun i => by by_cases hi : i = j <;> simp [hi]
          right_inv := fun ⟨rest, x⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (by simp) }
      rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl),
        Fintype.sum_prod_type]
      refine sum_congr rfl fun rest _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    exact (sum_congr rfl fun ω' _ => hinner ω').trans (ih (Nat.le_of_succ_le hk))

/-- Completeness of `blockMultiOp`. -/
theorem blockMultiOp_complete {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam)
    (φ : EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam))) :
    ∑ ω : Fin u → Bool × Bool × Bool, ‖blockMultiOp validPred Vfn Wfn cs ω φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  have h := blockMultiOpAux_complete validPred Vfn Wfn cs φ u le_rfl
  refine (sum_congr rfl fun ω _ => ?_).trans h
  have heq : (fun i : Fin u => if h : i.1 < u then ω ⟨i.1, h⟩ else (false, false, false)) = ω := by
    funext i; simp [i.isLt]
  rw [heq]; rfl

/-- Completeness of `genFullVerMultiOp`. -/
theorem genFullVerMultiOp_complete {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*} [Fintype W]
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)) :
    ∑ ω : Fin u → Bool × Bool × Bool,
      ‖genFullVerMultiOp validPred Vfn Wfn ω Φ‖ ^ 2 = ‖Φ‖ ^ 2 := by
  simp_rw [norm_sq_eq_sum_fullNoteSlice]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun cs _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => ?_
  have hpt : ∀ ω, ‖fullNoteSlice (genFullVerMultiOp validPred Vfn Wfn ω Φ) cs w‖ ^ 2 =
      ‖blockMultiOp validPred Vfn Wfn cs ω (fullNoteSlice Φ cs w)‖ ^ 2 := fun ω => by
    rw [genFullVerMultiOp, genFullVerMultiOpAux_slice]; rfl
  simp_rw [hpt]
  exact blockMultiOp_complete validPred Vfn Wfn cs (fullNoteSlice Φ cs w)

/-- Parameterized counterfeiting acceptance probability (`≥ m_notes + 1` accepting slots). -/
noncomputable def genFullCounterfeitProb {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam m_notes u : ℕ} {W : Type*} [Fintype W]
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)) : ℝ :=
  ∑ ω : Fin u → Bool × Bool × Bool with
      m_notes + 1 ≤ #(Finset.univ.filter fun k : Fin u =>
        ((ω k).1 && (ω k).2.1 && (ω k).2.2) = true),
    ‖genFullVerMultiOp validPred Vfn Wfn ω Φ‖ ^ 2

theorem genFullCounterfeitProb_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam m_notes u : ℕ} {W : Type*} [Fintype W]
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)) :
    genFullCounterfeitProb (m_notes := m_notes) validPred Vfn Wfn Φ =
      ∑ ω : Fin u → Bool × Bool × Bool with
          m_notes + 1 ≤ #(Finset.univ.filter fun k : Fin u =>
            ((ω k).1 && (ω k).2.1 && (ω k).2.2) = true),
        ‖genFullVerMultiOp validPred Vfn Wfn ω Φ‖ ^ 2 := by rfl

theorem genFullCounterfeitProb_nonneg {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam m_notes u : ℕ} {W : Type*} [Fintype W]
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)) :
    0 ≤ genFullCounterfeitProb (m_notes := m_notes) validPred Vfn Wfn Φ :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem genFullCounterfeitProb_le_norm_sq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam m_notes u : ℕ} {W : Type*} [Fintype W]
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)) :
    genFullCounterfeitProb (m_notes := m_notes) validPred Vfn Wfn Φ ≤ ‖Φ‖ ^ 2 := by
  rw [← genFullVerMultiOp_complete validPred Vfn Wfn Φ]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

theorem abs_genFullCounterfeitProb_sub_le {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam m_notes u : ℕ} {W : Type*} [Fintype W]
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    {Φ₁ Φ₂ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)}
    (hΦ₁ : ‖Φ₁‖ = 1) (hΦ₂ : ‖Φ₂‖ = 1) :
    |genFullCounterfeitProb (m_notes := m_notes) validPred Vfn Wfn Φ₁ -
      genFullCounterfeitProb (m_notes := m_notes) validPred Vfn Wfn Φ₂| ≤ 2 * ‖Φ₁ - Φ₂‖ :=
  abs_povm_prob_sub_le (genFullVerMultiOp validPred Vfn Wfn)
    (genFullVerMultiOp_complete validPred Vfn Wfn) _ hΦ₁ hΦ₂

/-- If two parameterized multi-slot verifiers agree on every `(c, σ)` with `badCS c σ = false`,
their counterfeiting probabilities on any state `Φ` differ by at most the sum over all `u` slots
of the probability that slot `k` has `badCS = true`. -/
theorem abs_genFullCounterfeitProb_pred_diff_le {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam m_notes u : ℕ} {W : Type*} [Fintype W]
    (badCS : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (validPred₁ validPred₂ : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn₁ Wfn₁ Vfn₂ Wfn₂ : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (hagree : ∀ k c σ, badCS c σ = false →
      validPred₁ k c σ = validPred₂ k c σ ∧
      (validPred₁ k c σ = true → Vfn₁ k c = Vfn₂ k c ∧ Wfn₁ k c = Wfn₂ k c))
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)) :
    |genFullCounterfeitProb (m_notes := m_notes) validPred₁ Vfn₁ Wfn₁ Φ -
      genFullCounterfeitProb (m_notes := m_notes) validPred₂ Vfn₂ Wfn₂ Φ| ≤
      ∑ k : Fin u, ∑ p : (Fin u → FullNoteBasis P Enc Sig lam) × W with
          badCS (p.1 k).2.1 (p.1 k).2.2 = true, ‖Φ.ofLp p‖ ^ 2 := by
  set Win := Finset.univ.filter fun ω : Fin u → Bool × Bool × Bool =>
    m_notes + 1 ≤ #(Finset.univ.filter fun k : Fin u =>
      ((ω k).1 && (ω k).2.1 && (ω k).2.2) = true)
  have hexpand : ∀ (vp : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
      (Vf Wf : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam)),
      genFullCounterfeitProb (m_notes := m_notes) vp Vf Wf Φ =
        ∑ cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
          ∑ w : W, ∑ ω ∈ Win, ‖blockMultiOp vp Vf Wf cs ω (fullNoteSlice Φ cs w)‖ ^ 2 := by
    intro vp Vf Wf
    unfold genFullCounterfeitProb
    simp_rw [norm_sq_eq_sum_fullNoteSlice]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun cs _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun ω _ => ?_
    rw [genFullVerMultiOp, genFullVerMultiOpAux_slice]; rfl
  rw [hexpand validPred₁ Vfn₁ Wfn₁, hexpand validPred₂ Vfn₂ Wfn₂, ← sum_sub_distrib]
  have htri : |∑ cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
        ((∑ w : W, ∑ ω ∈ Win, ‖blockMultiOp validPred₁ Vfn₁ Wfn₁ cs ω (fullNoteSlice Φ cs w)‖ ^ 2) -
         (∑ w : W, ∑ ω ∈ Win,
           ‖blockMultiOp validPred₂ Vfn₂ Wfn₂ cs ω (fullNoteSlice Φ cs w)‖ ^ 2))| ≤
      ∑ cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
        if ∃ k : Fin u, badCS (cs k).1 (cs k).2 = true then
          ∑ w : W, ‖fullNoteSlice Φ cs w‖ ^ 2
        else 0 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun cs _ => ?_)
    by_cases hbad : ∃ k : Fin u, badCS (cs k).1 (cs k).2 = true
    · simp only [hbad, ↓reduceIte]
      have h1_nn : 0 ≤ ∑ w : W, ∑ ω ∈ Win,
          ‖blockMultiOp validPred₁ Vfn₁ Wfn₁ cs ω (fullNoteSlice Φ cs w)‖ ^ 2 :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      have h2_nn : 0 ≤ ∑ w : W, ∑ ω ∈ Win,
          ‖blockMultiOp validPred₂ Vfn₂ Wfn₂ cs ω (fullNoteSlice Φ cs w)‖ ^ 2 :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      have h1_le : ∑ w : W, ∑ ω ∈ Win,
            ‖blockMultiOp validPred₁ Vfn₁ Wfn₁ cs ω (fullNoteSlice Φ cs w)‖ ^ 2 ≤
          ∑ w : W, ‖fullNoteSlice Φ cs w‖ ^ 2 :=
        sum_le_sum fun w _ => by
          rw [← blockMultiOp_complete validPred₁ Vfn₁ Wfn₁ cs (fullNoteSlice Φ cs w)]
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      have h2_le : ∑ w : W, ∑ ω ∈ Win,
            ‖blockMultiOp validPred₂ Vfn₂ Wfn₂ cs ω (fullNoteSlice Φ cs w)‖ ^ 2 ≤
          ∑ w : W, ‖fullNoteSlice Φ cs w‖ ^ 2 :=
        sum_le_sum fun w _ => by
          rw [← blockMultiOp_complete validPred₂ Vfn₂ Wfn₂ cs (fullNoteSlice Φ cs w)]
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      rw [abs_le]; constructor <;> linarith
    · simp only [hbad, ↓reduceIte]
      have hnobad : ∀ k : Fin u, badCS (cs k).1 (cs k).2 = false := fun k => by
        cases h : badCS (cs k).1 (cs k).2 with
        | false => rfl
        | true => exact absurd ⟨k, h⟩ hbad
      have hbe : ∀ ω k (hk : k ≤ u),
          blockMultiOpAux validPred₁ Vfn₁ Wfn₁ cs ω k hk =
            blockMultiOpAux validPred₂ Vfn₂ Wfn₂ cs ω k hk := by
        intro ω k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [blockMultiOpAux, ih (Nat.le_of_succ_le hk)]
          congr 2
          ext φ x
          have ha := hagree ⟨k, hk⟩ (cs ⟨k, hk⟩).1 (cs ⟨k, hk⟩).2 (hnobad ⟨k, hk⟩)
          simp only [blockVerOp]
          rw [ha.1]
          split_ifs with hp _ _
          · have hvw := ha.2 (ha.1.trans hp)
            rw [hvw.1, hvw.2]
          · rfl
          · rfl
          · rfl
      have heq_s : (∑ w : W, ∑ ω ∈ Win,
            ‖blockMultiOp validPred₁ Vfn₁ Wfn₁ cs ω (fullNoteSlice Φ cs w)‖ ^ 2) =
          ∑ w : W, ∑ ω ∈ Win,
            ‖blockMultiOp validPred₂ Vfn₂ Wfn₂ cs ω (fullNoteSlice Φ cs w)‖ ^ 2 := by
        refine sum_congr rfl fun w _ => sum_congr rfl fun ω _ => ?_
        rw [blockMultiOp, blockMultiOp, hbe ω u le_rfl]
      rw [heq_s, sub_self, abs_zero]
  refine htri.trans ?_
  have hunion : (∑ cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
        if ∃ k : Fin u, badCS (cs k).1 (cs k).2 = true then
          ∑ w : W, ‖fullNoteSlice Φ cs w‖ ^ 2
        else 0) ≤
      ∑ cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
        ∑ k : Fin u, if badCS (cs k).1 (cs k).2 = true then
          ∑ w : W, ‖fullNoteSlice Φ cs w‖ ^ 2
        else 0 := by
    refine sum_le_sum fun cs _ => ?_
    by_cases hbad : ∃ k : Fin u, badCS (cs k).1 (cs k).2 = true
    · rcases hbad with ⟨k₀, hk₀⟩
      simp only [show ∃ k : Fin u, badCS (cs k).1 (cs k).2 = true from ⟨k₀, hk₀⟩, ↓reduceIte]
      have hle := Finset.single_le_sum
        (f := fun k : Fin u => if badCS (cs k).1 (cs k).2 = true then
          ∑ w : W, ‖fullNoteSlice Φ cs w‖ ^ 2 else 0)
        (fun k _ => by split_ifs <;> positivity) (mem_univ k₀)
      simpa [hk₀] using hle
    · simp only [hbad, ↓reduceIte]
      exact sum_nonneg fun k _ => by split_ifs <;> positivity
  refine hunion.trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  let e : ((Fin u → FullNoteBasis P Enc Sig lam) × W) ≃
      ((Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam) × W ×
        (Fin u → Vec (2 * P.m lam))) :=
    { toFun := fun p => (fun i => (p.1 i).2, p.2, fun i => (p.1 i).1)
      invFun := fun q => (fun i => (q.2.2 i, (q.1 i).1, (q.1 i).2), q.2.1)
      left_inv := fun ⟨f, w⟩ => by ext i <;> rfl
      right_inv := fun ⟨cs, w, xs⟩ => by
        refine Prod.ext (funext fun i => Prod.ext rfl rfl) (Prod.ext rfl (funext fun i => rfl)) }
  rw [sum_filter, ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine sum_congr rfl fun cs _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hk : badCS (cs k).1 (cs k).2 = true
  · simp only [hk, ↓reduceIte]
    refine sum_congr rfl fun w _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun xs _ => ?_
    simp [e, hk, fullNoteSlice]
  · simp only [hk]
    symm
    refine sum_eq_zero fun w _ => sum_eq_zero fun xs _ => ?_
    simp [e, hk]

end Papers.arxiv_2110_09733
