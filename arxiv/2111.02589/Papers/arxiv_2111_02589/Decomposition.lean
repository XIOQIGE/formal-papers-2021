module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, Joseph T. Lee, J. K. Freericks,
   "Decomposition of high-rank factorized unitary coupled-cluster operators using ancilla and
   multi-qubit controlled low-rank counterparts", arXiv:2111.02589,
   https://arxiv.org/abs/2111.02589, DOI: https://doi.org/10.1103/PhysRevA.105.012406. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02589.FermionUCC

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ancilla-Assisted High-Rank Factorized UCC Operator Decompositions

This module formalizes Section III.A and Section III.B (`main.tex:362-620`) of `arXiv:2111.02589`:
* Multi-qubit controlled operator `controlledMatrix` and mixed-polarity `controlledZeroOneMatrix`.
* The exact fermionic sign identity (`excitation_chain_mul`): for any `(p, q)`-split with
  `ctrl2.length + 1 = occ2.length`, the three-step excitation product satisfies
  `A_{η₁ η₂}^{x z} · A_{occ2}^{ctrl2, η₂} · A_{occ1}^{ctrl1, η₁} =
    + A_{occ1, occ2}^{ctrl1, x, ctrl2, z} (1 - n_{η₁}) (1 - n_{η₂})`
  with exact sign `+1`.
* Master 5-step high-rank decomposition theorem (`decomposedUccOp_mulVec_ket_eq`) on all
  ancilla-zero basis states satisfying `(∀ o ∈ O, x o = true) → (∀ i ∈ I, x i = false)` —
  including the entire `(p + q)`-electron Fock sector (`decomposedUccOp_eq_on_particleSector`)
  and all superpositions of such states (`decomposedUccOp_mulVec_eq_on_subspace`).
* Exact 1-to-1 specializations for all five decomposition tables in the paper:
  quadruples (`\ref{quaddecomp}` + step-by-step Eqs. `\ref{eq:init}`–`\ref{eq:final}`),
  triples (`\ref{tripledecomp}`), quintuples (`\ref{quintdecomp}`), 2-4 sextuples
  (`\ref{24sextdecomp}`), and 3-3 sextuples (`\ref{33sextdecomp}`).
* Full-Fock-space repair (`repairedDecomposedUccOp_mulVec_ket_eq`): adding 0-controls on
  `occ1 ++ occ2` to Step 3 makes the 5-step decomposition exact on EVERY ancilla-zero state of
  arbitrary particle number (resolving the `> (p + q)`-electron discrepancy proved in
  `DecompositionTables.lean`).

## Main definitions

* `Papers.arxiv_2111_02589.controlledMatrix`: multi-qubit 1-controlled matrix operator.
* `Papers.arxiv_2111_02589.controlledZeroOneMatrix`: mixed 1- and 0-controlled matrix operator.
* `Papers.arxiv_2111_02589.decomposedUccOp`: the 5-step `(p, q)`-split UCC decomposition.
* `Papers.arxiv_2111_02589.repairedDecomposedUccOp`: full-Fock-space repaired 5-step operator.

## Main results

* `Papers.arxiv_2111_02589.excitation_chain_mul`: exact `+1` fermionic sign law for all `(p, q)`.
* `Papers.arxiv_2111_02589.decomposedUccOp_mulVec_ket_eq`,
  `Papers.arxiv_2111_02589.decomposedUccOp_mulVec_eq_on_subspace`,
  `Papers.arxiv_2111_02589.decomposedUccOp_eq_on_particleSector`: master decomposition theorems.
* `Papers.arxiv_2111_02589.repairedDecomposedUccOp_mulVec_ket_eq`: full-Fock-space repair.
-/

public section

namespace Papers.arxiv_2111_02589

open Matrix Finset Complex Cslib.Quantum
open scoped BigOperators

/-! ### Multi-qubit controlled matrix operators -/

/-- Multi-qubit 1-controlled operator `C_{ctrls}(U)` on `N` qubits: applies `U` on the subspace
where every qubit in `ctrls` is `|1⟩`, and acts as the identity on its orthogonal complement. -/
noncomputable def controlledMatrix {N : ℕ} (ctrls : List (Fin N))
    (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  occProj ctrls * U * occProj ctrls + (1 - occProj ctrls)

/-- Multi-qubit mixed-polarity controlled operator: applies `U` on the subspace where every qubit
in `ones` is `|1⟩` and every qubit in `zeros` is `|0⟩`, and acts as the identity otherwise. -/
noncomputable def controlledZeroOneMatrix {N : ℕ} (ones zeros : List (Fin N))
    (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  occProj ones * emptyProj zeros * U * (occProj ones * emptyProj zeros) +
    (1 - occProj ones * emptyProj zeros)

/-- Action of `occProj ls` on a computational basis state `|x⟩`. -/
theorem occProj_mulVec_ket {N : ℕ} (ls : List (Fin N)) (x : Fin N → Bool) :
    occProj ls *ᵥ (ket x).ofLp =
      if ∀ a ∈ ls, x a = true then (ket x).ofLp else 0 := by
  ext y
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · rw [occProj_apply, ket_apply]
    split_ifs with h1 h2 h3 <;> simp_all
  · intro z _ hz; simp [ket_apply, hz]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Action of `emptyProj ls` on a computational basis state `|x⟩`. -/
theorem emptyProj_mulVec_ket {N : ℕ} (ls : List (Fin N)) (x : Fin N → Bool) :
    emptyProj ls *ᵥ (ket x).ofLp =
      if ∀ a ∈ ls, x a = false then (ket x).ofLp else 0 := by
  ext y
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · rw [emptyProj_apply, ket_apply]
    split_ifs with h1 h2 h3 <;> simp_all
  · intro z _ hz; simp [ket_apply, hz]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- When `U` commutes with `occProj ctrls`, `controlledMatrix ctrls U` acts as `U` when all
controls are `true` and as the identity otherwise. -/
theorem controlledMatrix_mulVec_ket {N : ℕ} {ctrls : List (Fin N)}
    {U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hcomm : Commute (occProj ctrls) U) (x : Fin N → Bool) :
    controlledMatrix ctrls U *ᵥ (ket x).ofLp =
      if ∀ c ∈ ctrls, x c = true then U *ᵥ (ket x).ofLp else (ket x).ofLp := by
  rw [controlledMatrix, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  have h1 : occProj ctrls * U * occProj ctrls = U * occProj ctrls := by
    rw [Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc, occProj_mul_self, hcomm.eq]
  rw [h1, ← Matrix.mulVec_mulVec, occProj_mulVec_ket]
  split_ifs with hc
  · simp
  · simp

/-- When `U` commutes with both `occProj ones` and `emptyProj zeros`, `controlledZeroOneMatrix`
acts as `U` when all `ones` are `true` and all `zeros` are `false`, and as the identity
otherwise. -/
theorem controlledZeroOneMatrix_mulVec_ket {N : ℕ} {ones zeros : List (Fin N)}
    {U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hc1 : Commute (occProj ones) U) (hc0 : Commute (emptyProj zeros) U) (x : Fin N → Bool) :
    controlledZeroOneMatrix ones zeros U *ᵥ (ket x).ofLp =
      if (∀ c ∈ ones, x c = true) ∧ (∀ z ∈ zeros, x z = false) then U *ᵥ (ket x).ofLp
      else (ket x).ofLp := by
  let P := occProj ones * emptyProj zeros
  have hP2 : P * P = P := by
    dsimp only [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (emptyProj zeros),
      (occProj_commute_emptyProj ones zeros).eq.symm, Matrix.mul_assoc, emptyProj_mul_self,
      ← Matrix.mul_assoc, occProj_mul_self]
  have hPU : Commute P U := hc1.mul_left hc0
  have hPket : P *ᵥ (ket x).ofLp =
      if (∀ c ∈ ones, x c = true) ∧ (∀ z ∈ zeros, x z = false) then (ket x).ofLp else 0 := by
    dsimp only [P]
    rw [← Matrix.mulVec_mulVec, emptyProj_mulVec_ket]
    by_cases h0 : ∀ z ∈ zeros, x z = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), occProj_mulVec_ket]
      by_cases h1 : ∀ c ∈ ones, x c = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h0⟩)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h1 h.1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), Matrix.mulVec_zero,
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h0 h.2)]
  change (P * U * P + (1 - P)) *ᵥ (ket x).ofLp = _
  have h1 : P * U * P = U * P := by
    rw [Matrix.mul_assoc, ← hPU.eq, ← Matrix.mul_assoc, hP2, hPU.eq]
  rw [h1, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hPket]
  split_ifs <;> simp

private lemma proj_controlled_mem_unitaryGroup {N : ℕ}
    {P U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hP_herm : Pᴴ = P) (hP2 : P * P = P)
    (hU : U ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ) (hcomm : Commute P U) :
    P * U * P + (1 - P) ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hcomm' : Commute P Uᴴ := by
    have h := congrArg Matrix.conjTranspose hcomm.eq
    simp only [Matrix.conjTranspose_mul, hP_herm] at h
    exact h.symm
  have hctrl : P * U * P + (1 - P) = U * P + (1 - P) := by
    rw [Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc, hP2, hcomm.eq]
  rw [hctrl, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, hP_herm, mul_add, add_mul, add_mul]
  have t1 : P * Uᴴ * (U * P) = P := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU', one_mul, hP2]
  have t2 : P * Uᴴ * (1 - P) = 0 := by
    rw [mul_sub, mul_one, Matrix.mul_assoc, ← hcomm'.eq, ← Matrix.mul_assoc, hP2, sub_self]
  have t3 : (1 - P) * (U * P) = 0 := by
    rw [sub_mul, one_mul, ← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc, hP2, sub_self]
  have t4 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hP2]; abel
  rw [t1, t2, t3, t4, add_zero, zero_add]
  abel

/-- If `U` is unitary and commutes with `occProj ctrls`, then `controlledMatrix ctrls U` is
unitary. -/
theorem controlledMatrix_mem_unitaryGroup {N : ℕ} {ctrls : List (Fin N)}
    {U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ)
    (hcomm : Commute (occProj ctrls) U) :
    controlledMatrix ctrls U ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ :=
  proj_controlled_mem_unitaryGroup (occProj_conjTranspose ctrls) (occProj_mul_self ctrls) hU hcomm

/-- If `U` is unitary and commutes with both `occProj ones` and `emptyProj zeros`, then
`controlledZeroOneMatrix ones zeros U` is unitary. -/
theorem controlledZeroOneMatrix_mem_unitaryGroup {N : ℕ} {ones zeros : List (Fin N)}
    {U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ)
    (hc1 : Commute (occProj ones) U) (hc0 : Commute (emptyProj zeros) U) :
    controlledZeroOneMatrix ones zeros U ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  refine proj_controlled_mem_unitaryGroup ?_ ?_ hU (hc1.mul_left hc0)
  · rw [Matrix.conjTranspose_mul, emptyProj_conjTranspose, occProj_conjTranspose,
      (occProj_commute_emptyProj ones zeros).eq]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (emptyProj zeros),
      (occProj_commute_emptyProj ones zeros).eq.symm, Matrix.mul_assoc, emptyProj_mul_self,
      ← Matrix.mul_assoc, occProj_mul_self]

/-! ### Basis-state action of `uccExcitation` (occupation-bit tracking) -/

/-- Matrix-vector action of `jwAnnihilate N i` on a computational basis state `|x⟩`. -/
theorem jwAnnihilate_mulVec_ket (N : ℕ) (i : Fin N) (x : Fin N → Bool) :
    jwAnnihilate N i *ᵥ (ket x).ofLp =
      if x i = true then jwSign N i x • (ket (Function.update x i false)).ofLp else 0 := by
  ext y
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · rw [jwAnnihilate_apply, ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
    by_cases hxi : x i = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxi)]
      simp only [hxi, true_and, Pi.smul_apply, smul_eq_mul, ket_apply]
      by_cases hy : y = Function.update x i false <;> simp [hy]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxi),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hxi h.1)]
      rfl
  · intro z _ hz; simp [ket_apply, hz]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Matrix-vector action of `jwCreate N a` on a computational basis state `|x⟩`. -/
theorem jwCreate_mulVec_ket (N : ℕ) (a : Fin N) (x : Fin N → Bool) :
    jwCreate N a *ᵥ (ket x).ofLp =
      if x a = false then jwSign N a x • (ket (Function.update x a true)).ofLp else 0 := by
  ext y
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · rw [jwCreate_apply, ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
    by_cases hxa : x a = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxa)]
      simp only [hxa, true_and, Pi.smul_apply, smul_eq_mul, ket_apply]
      by_cases hy : y = Function.update x a true <;> simp [hy]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxa),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hxa h.1)]
      rfl
  · intro z _ hz; simp [ket_apply, hz]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Bit-update map produced by applying `uccExcitation virts occs` to computational basis state
`x`: sets every orbital in `virts` to `true`, every orbital in `occs` to `false`, and leaves all
other orbitals unchanged. -/
@[expose] def flipBits {N : ℕ} (virts occs : List (Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  fun m ↦ if m ∈ virts then true else if m ∈ occs then false else x m

theorem flipBits_of_mem_left {N : ℕ} {virts occs : List (Fin N)} {x : Fin N → Bool} {m : Fin N}
    (hm : m ∈ virts) : flipBits virts occs x m = true := by
  simp [flipBits, hm]

theorem flipBits_of_mem_right {N : ℕ} {virts occs : List (Fin N)} {x : Fin N → Bool} {m : Fin N}
    (hv : m ∉ virts) (ho : m ∈ occs) : flipBits virts occs x m = false := by
  simp [flipBits, hv, ho]

theorem flipBits_of_not_mem {N : ℕ} {virts occs : List (Fin N)} {x : Fin N → Bool} {m : Fin N}
    (hv : m ∉ virts) (ho : m ∉ occs) : flipBits virts occs x m = x m := by
  simp [flipBits, hv, ho]

private lemma annihilateProd_mulVec_ket_exists_smul {N : ℕ} (occs : List (Fin N))
    (x : Fin N → Bool) :
    ∃ c : ℂ, annihilateProd occs *ᵥ (ket x).ofLp =
      c • (ket (fun m ↦ if m ∈ occs then false else x m)).ofLp := by
  induction occs generalizing x with
  | nil =>
    exact ⟨1, by simp [annihilateProd_nil]⟩
  | cons i tl ih =>
    rw [annihilateProd_cons, ← Matrix.mulVec_mulVec, jwAnnihilate_mulVec_ket]
    split_ifs with hxi
    · rw [Matrix.mulVec_smul]
      obtain ⟨c, hc⟩ := ih (Function.update x i false)
      refine ⟨jwSign N i x * c, ?_⟩
      rw [hc, smul_smul]
      have hf : (fun m ↦ if m ∈ tl then false else Function.update x i false m) =
          (fun m ↦ if m ∈ i :: tl then false else x m) := by
        funext m
        by_cases hmi : m = i
        · subst hmi; simp
        · simp [hmi]
      rw [hf]
    · refine ⟨0, ?_⟩
      simp

private lemma createProd_mulVec_ket_exists_smul {N : ℕ} (virts : List (Fin N))
    (x : Fin N → Bool) :
    ∃ c : ℂ, createProd virts *ᵥ (ket x).ofLp =
      c • (ket (fun m ↦ if m ∈ virts then true else x m)).ofLp := by
  induction virts generalizing x with
  | nil =>
    exact ⟨1, by simp [createProd_nil]⟩
  | cons a tl ih =>
    rw [createProd_cons, ← Matrix.mulVec_mulVec]
    obtain ⟨c, hc⟩ := ih x
    rw [hc, Matrix.mulVec_smul, jwCreate_mulVec_ket]
    by_cases hxa : (if a ∈ tl then true else x a) = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxa)]
      refine ⟨c * jwSign N a (fun m ↦ if m ∈ tl then true else x m), ?_⟩
      rw [smul_smul]
      have hf : Function.update (fun m ↦ if m ∈ tl then true else x m) a true =
          (fun m ↦ if m ∈ a :: tl then true else x m) := by
        funext m
        by_cases hma : m = a
        · subst hma; simp
        · simp [hma]
      rw [hf]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxa)]
      exact ⟨0, by simp⟩

/-- Applying `uccExcitation virts occs` to any computational basis state `|x⟩` produces a scalar
multiple of `|flipBits virts occs x⟩`. -/
theorem uccExcitation_mulVec_ket_exists_smul {N : ℕ} (virts occs : List (Fin N))
    (x : Fin N → Bool) :
    ∃ c : ℂ, uccExcitation virts occs *ᵥ (ket x).ofLp =
      c • (ket (flipBits virts occs x)).ofLp := by
  rw [uccExcitation_eq_createProd_mul_annihilateProd, ← Matrix.mulVec_mulVec]
  obtain ⟨c₁, hc₁⟩ := annihilateProd_mulVec_ket_exists_smul occs x
  rw [hc₁, Matrix.mulVec_smul]
  obtain ⟨c₂, hc₂⟩ := createProd_mulVec_ket_exists_smul virts
    (fun m ↦ if m ∈ occs then false else x m)
  refine ⟨c₁ * c₂, ?_⟩
  rw [hc₂, smul_smul]
  rfl

/-! ### Exact fermionic sign identity for arbitrary `(p, q)`-splits -/

private lemma jwAnnihilate_mul_createProd_sign {N : ℕ} (a : Fin N) (ls : List (Fin N))
    (ha : a ∉ ls) :
    jwAnnihilate N a * createProd ls =
      ((-1 : ℂ) ^ ls.length) • (createProd ls * jwAnnihilate N a) := by
  simpa only [annihilateProd_cons, annihilateProd_nil, one_mul, List.length_singleton, one_mul]
    using annihilateProd_mul_createProd_sign [a] ls (by simp [ha])

private lemma jwAnnihilate_mul_annihilateProd_sign {N : ℕ} (a : Fin N) (ls : List (Fin N)) :
    jwAnnihilate N a * annihilateProd ls =
      ((-1 : ℂ) ^ ls.length) • (annihilateProd ls * jwAnnihilate N a) := by
  simpa only [annihilateProd_cons, annihilateProd_nil, one_mul, List.length_singleton, one_mul]
    using annihilateProd_mul_annihilateProd_sign [a] ls

private lemma jwAnnihilate_mul_jwAnnihilate_swap {N : ℕ} (a b : Fin N) :
    jwAnnihilate N a * jwAnnihilate N b = -(jwAnnihilate N b * jwAnnihilate N a) :=
  eq_neg_of_add_eq_zero_left (jwAnnihilate_anticomm N a b)

private lemma jwAnnihilate_mul_jwCreate_swap {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    jwAnnihilate N a * jwCreate N b = -(jwCreate N b * jwAnnihilate N a) := by
  have h := jwAnnihilate_jwCreate_anticomm N a b
  simp only [hab, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma even_sign_exp (o2 c2 c1 : ℕ) (heven : Even (o2 + c2 + 1)) :
    ((-1 : ℂ) ^ ((c2 + 1 + o2 + c1) + c2 + (o2 * c1 + c2 * c1 + c2))) = 1 := by
  obtain ⟨k, hk⟩ := heven
  have hexp : (c2 + 1 + o2 + c1) + c2 + (o2 * c1 + c2 * c1 + c2) =
      2 * (k * (c1 + 1) + c2) := by
    have hk2 : o2 + c2 + 1 = 2 * k := by omega
    calc (c2 + 1 + o2 + c1) + c2 + (o2 * c1 + c2 * c1 + c2)
        = (o2 + c2 + 1) * (c1 + 1) + 2 * c2 := by ring
      _ = 2 * k * (c1 + 1) + 2 * c2 := by rw [hk2]
      _ = 2 * (k * (c1 + 1) + c2) := by ring
  rw [hexp, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]

private lemma excitation_chain_step1 {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {η₁ η₂ : Fin N} (hη₁_not_c2 : η₁ ∉ ctrl2) (hη₁_not_c1 : η₁ ∉ ctrl1)
    (hη₁_not_o1 : η₁ ∉ occ1) (hη₁_ne_η₂ : η₁ ≠ η₂) :
    jwAnnihilate N η₁ *
      (createProd ctrl2 * jwCreate N η₂ * annihilateProd occ2) *
      (createProd ctrl1 * jwCreate N η₁ * annihilateProd occ1) =
    ((-1 : ℂ) ^ (ctrl2.length + 1 + occ2.length + ctrl1.length)) •
      (createProd ctrl2 * jwCreate N η₂ * annihilateProd occ2 * createProd ctrl1 *
        annihilateProd occ1 * (1 - jwNumber N η₁)) := by
  have hcomm1_o1 : Commute (1 - jwNumber N η₁) (annihilateProd occ1) := by
    simpa [emptyProj_cons, emptyProj_nil] using
      emptyProj_commute_annihilateProd_of_disjoint (ls₁ := [η₁]) (ls₂ := occ1)
        (by simp [hη₁_not_o1])
  calc jwAnnihilate N η₁ * (createProd ctrl2 * jwCreate N η₂ * annihilateProd occ2) *
        (createProd ctrl1 * jwCreate N η₁ * annihilateProd occ1)
      = (jwAnnihilate N η₁ * createProd ctrl2) * jwCreate N η₂ * annihilateProd occ2 *
          createProd ctrl1 * jwCreate N η₁ * annihilateProd occ1 := by simp only [Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ ctrl2.length) • (createProd ctrl2 * (jwAnnihilate N η₁ * jwCreate N η₂) *
          annihilateProd occ2 * createProd ctrl1 * jwCreate N η₁ * annihilateProd occ1) := by
          rw [jwAnnihilate_mul_createProd_sign η₁ ctrl2 hη₁_not_c2]
          simp only [smul_mul_assoc, Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ (ctrl2.length + 1)) • (createProd ctrl2 * jwCreate N η₂ *
          (jwAnnihilate N η₁ * annihilateProd occ2) * createProd ctrl1 * jwCreate N η₁ *
          annihilateProd occ1) := by
          rw [jwAnnihilate_mul_jwCreate_swap hη₁_ne_η₂, pow_succ]
          simp only [mul_neg, mul_one, neg_mul, smul_neg, ← neg_smul, Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ (ctrl2.length + 1 + occ2.length)) • (createProd ctrl2 * jwCreate N η₂ *
          annihilateProd occ2 * (jwAnnihilate N η₁ * createProd ctrl1) * jwCreate N η₁ *
          annihilateProd occ1) := by
          rw [jwAnnihilate_mul_annihilateProd_sign η₁ occ2]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add, Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ (ctrl2.length + 1 + occ2.length + ctrl1.length)) •
          (createProd ctrl2 * jwCreate N η₂ * annihilateProd occ2 * createProd ctrl1 *
            (jwAnnihilate N η₁ * jwCreate N η₁) * annihilateProd occ1) := by
          rw [jwAnnihilate_mul_createProd_sign η₁ ctrl1 hη₁_not_c1]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add, Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ (ctrl2.length + 1 + occ2.length + ctrl1.length)) •
          (createProd ctrl2 * jwCreate N η₂ * annihilateProd occ2 * createProd ctrl1 *
            annihilateProd occ1 * (1 - jwNumber N η₁)) := by
          rw [jwAnnihilate_mul_jwCreate_self]; congr 1
          simp only [Matrix.mul_assoc]; rw [hcomm1_o1.eq]

private lemma excitation_chain_step2 {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {η₁ η₂ : Fin N} (hη₂_not_c2 : η₂ ∉ ctrl2) (hη₂_not_o2 : η₂ ∉ occ2)
    (hη₂_not_c1 : η₂ ∉ ctrl1) (hη₂_not_o1 : η₂ ∉ occ1) :
    jwAnnihilate N η₂ *
      (createProd ctrl2 * jwCreate N η₂ * annihilateProd occ2 * createProd ctrl1 *
        annihilateProd occ1 * (1 - jwNumber N η₁)) =
    ((-1 : ℂ) ^ ctrl2.length) •
      (createProd ctrl2 * annihilateProd occ2 * createProd ctrl1 * annihilateProd occ1 *
        emptyProj [η₁, η₂]) := by
  have hPη : emptyProj [η₁, η₂] = (1 - jwNumber N η₁) * (1 - jwNumber N η₂) := by
    rw [emptyProj_cons, emptyProj_cons, emptyProj_nil, mul_one]
  have hcomm2_o2 : Commute (1 - jwNumber N η₂) (annihilateProd occ2) := by
    simpa [emptyProj_cons, emptyProj_nil] using
      emptyProj_commute_annihilateProd_of_disjoint (ls₁ := [η₂]) (ls₂ := occ2)
        (by simp [hη₂_not_o2])
  have hcomm2_c1 : Commute (1 - jwNumber N η₂) (createProd ctrl1) := by
    simpa [emptyProj_cons, emptyProj_nil] using
      emptyProj_commute_createProd_of_disjoint (ls₁ := [η₂]) (ls₂ := ctrl1) (by simp [hη₂_not_c1])
  have hcomm2_o1 : Commute (1 - jwNumber N η₂) (annihilateProd occ1) := by
    simpa [emptyProj_cons, emptyProj_nil] using
      emptyProj_commute_annihilateProd_of_disjoint (ls₁ := [η₂]) (ls₂ := occ1)
        (by simp [hη₂_not_o1])
  have hcomm12' : Commute (1 - jwNumber N η₂) (1 - jwNumber N η₁) :=
    ((Commute.one_left _).sub_left (Commute.one_right _)).sub_right
      ((Commute.one_left _).sub_left (jwNumber_commute N η₂ η₁))
  calc jwAnnihilate N η₂ * (createProd ctrl2 * jwCreate N η₂ * annihilateProd occ2 *
        createProd ctrl1 * annihilateProd occ1 * (1 - jwNumber N η₁))
      = (jwAnnihilate N η₂ * createProd ctrl2) * jwCreate N η₂ * annihilateProd occ2 *
          createProd ctrl1 * annihilateProd occ1 * (1 - jwNumber N η₁) := by
          simp only [Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ ctrl2.length) • (createProd ctrl2 * (jwAnnihilate N η₂ * jwCreate N η₂) *
          annihilateProd occ2 * createProd ctrl1 * annihilateProd occ1 * (1 - jwNumber N η₁)) := by
          rw [jwAnnihilate_mul_createProd_sign η₂ ctrl2 hη₂_not_c2]
          simp only [smul_mul_assoc, Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ ctrl2.length) • (createProd ctrl2 * annihilateProd occ2 * createProd ctrl1 *
          annihilateProd occ1 * emptyProj [η₁, η₂]) := by
          rw [jwAnnihilate_mul_jwCreate_self, hPη]; congr 1
          calc createProd ctrl2 * (1 - jwNumber N η₂) * annihilateProd occ2 * createProd ctrl1 *
                annihilateProd occ1 * (1 - jwNumber N η₁)
              = createProd ctrl2 * ((1 - jwNumber N η₂) * annihilateProd occ2) * createProd ctrl1 *
                  annihilateProd occ1 * (1 - jwNumber N η₁) := by simp only [Matrix.mul_assoc]
            _ = createProd ctrl2 * annihilateProd occ2 * ((1 - jwNumber N η₂) * createProd ctrl1) *
                  annihilateProd occ1 * (1 - jwNumber N η₁) := by
                  rw [hcomm2_o2.eq]; simp only [Matrix.mul_assoc]
            _ = createProd ctrl2 * annihilateProd occ2 * createProd ctrl1 *
                  ((1 - jwNumber N η₂) * annihilateProd occ1) * (1 - jwNumber N η₁) := by
                  rw [hcomm2_c1.eq]; simp only [Matrix.mul_assoc]
            _ = createProd ctrl2 * annihilateProd occ2 * createProd ctrl1 * annihilateProd occ1 *
                  ((1 - jwNumber N η₂) * (1 - jwNumber N η₁)) := by
                  rw [hcomm2_o1.eq]; simp only [Matrix.mul_assoc]
            _ = createProd ctrl2 * annihilateProd occ2 * createProd ctrl1 * annihilateProd occ1 *
                  ((1 - jwNumber N η₁) * (1 - jwNumber N η₂)) := by rw [hcomm12'.eq]

private lemma excitation_chain_step3 {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {xOrb zOrb : Fin N} (hdisj_c1_o2 : List.Disjoint ctrl1 occ2) :
    jwCreate N xOrb * jwCreate N zOrb *
      (createProd ctrl2 * annihilateProd occ2 * createProd ctrl1 * annihilateProd occ1) =
    ((-1 : ℂ) ^ (occ2.length * ctrl1.length + ctrl2.length * ctrl1.length + ctrl2.length)) •
      (createProd ctrl1 * jwCreate N xOrb * createProd ctrl2 * jwCreate N zOrb *
        annihilateProd occ2 * annihilateProd occ1) := by
  have h2x : (jwCreate N xOrb * jwCreate N zOrb) * createProd ctrl1 =
      createProd ctrl1 * (jwCreate N xOrb * jwCreate N zOrb) := by
    calc jwCreate N xOrb * jwCreate N zOrb * createProd ctrl1
        = jwCreate N xOrb * (jwCreate N zOrb * createProd ctrl1) := Matrix.mul_assoc ..
      _ = ((-1 : ℂ) ^ ctrl1.length) • ((jwCreate N xOrb * createProd ctrl1) * jwCreate N zOrb) := by
            rw [jwCreate_mul_createProd_sign zOrb ctrl1]
            simp only [mul_smul_comm, Matrix.mul_assoc]
      _ = ((-1 : ℂ) ^ (ctrl1.length + ctrl1.length)) •
            (createProd ctrl1 * (jwCreate N xOrb * jwCreate N zOrb)) := by
            rw [jwCreate_mul_createProd_sign xOrb ctrl1, pow_add]
            simp only [smul_mul_assoc, smul_smul, Matrix.mul_assoc]
      _ = createProd ctrl1 * (jwCreate N xOrb * jwCreate N zOrb) := by
            rw [show ctrl1.length + ctrl1.length = 2 * ctrl1.length by ring, pow_mul,
              show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_smul]
  calc jwCreate N xOrb * jwCreate N zOrb *
        (createProd ctrl2 * annihilateProd occ2 * createProd ctrl1 * annihilateProd occ1)
      = jwCreate N xOrb * jwCreate N zOrb * createProd ctrl2 *
          (annihilateProd occ2 * createProd ctrl1) * annihilateProd occ1 := by
          simp only [Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ (occ2.length * ctrl1.length)) •
          (jwCreate N xOrb * jwCreate N zOrb * (createProd ctrl2 * createProd ctrl1) *
            annihilateProd occ2 * annihilateProd occ1) := by
          rw [annihilateProd_mul_createProd_sign occ2 ctrl1 hdisj_c1_o2]
          simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ (occ2.length * ctrl1.length + ctrl2.length * ctrl1.length)) •
          (((jwCreate N xOrb * jwCreate N zOrb) * createProd ctrl1) * createProd ctrl2 *
            annihilateProd occ2 * annihilateProd occ1) := by
          rw [createProd_mul_createProd_sign ctrl2 ctrl1]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add, Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ (occ2.length * ctrl1.length + ctrl2.length * ctrl1.length)) •
          (createProd ctrl1 * jwCreate N xOrb * (jwCreate N zOrb * createProd ctrl2) *
            annihilateProd occ2 * annihilateProd occ1) := by
          rw [h2x]; simp only [Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ (occ2.length * ctrl1.length + ctrl2.length * ctrl1.length + ctrl2.length)) •
          (createProd ctrl1 * jwCreate N xOrb * createProd ctrl2 * jwCreate N zOrb *
            annihilateProd occ2 * annihilateProd occ1) := by
          rw [jwCreate_mul_createProd_sign zOrb ctrl2]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add, Matrix.mul_assoc]

/-- **Exact Fermionic Sign Identity for all `(p, q)`-split decompositions**:
Whenever all orbitals in `occ1, occ2, ctrl1, ctrl2, xOrb, zOrb, η₁, η₂` are pairwise distinct
and `Even (occ2.length + ctrl2.length + 1)` (in particular when `ctrl2.length + 1 = occ2.length`,
as in every `(p, q)`-split of Section III.A–B), the three-step fermionic excitation product equals
the target `(p + q)`-rank excitation operator with exact sign `+1` on the ancilla-empty subspace:
`A_{η₁ η₂}^{x z} · A_{occ2}^{ctrl2, η₂} · A_{occ1}^{ctrl1, η₁} =
  A_{occ1, occ2}^{ctrl1, x, ctrl2, z} · (1 - n_{η₁}) (1 - n_{η₂})`. -/
theorem excitation_chain_mul {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {xOrb zOrb η₁ η₂ : Fin N}
    (hnd : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2 ++ [xOrb, zOrb, η₁, η₂]).Nodup)
    (heven : Even (occ2.length + ctrl2.length + 1)) :
    uccExcitation [xOrb, zOrb] [η₁, η₂] *
      uccExcitation (ctrl2 ++ [η₂]) occ2 *
      uccExcitation (ctrl1 ++ [η₁]) occ1 =
    uccExcitation (ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb]) (occ1 ++ occ2) *
      emptyProj [η₁, η₂] := by
  have hnd1 : List.Disjoint (occ1 ++ occ2 ++ ctrl1 ++ ctrl2) [xOrb, zOrb, η₁, η₂] :=
    List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd).2.2
  have hnd2 : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2).Nodup := (List.nodup_append.mp hnd).1
  have hnd_tail : ([xOrb, zOrb, η₁, η₂] : List (Fin N)).Nodup := (List.nodup_append.mp hnd).2.1
  have hη₁_ne_η₂ : η₁ ≠ η₂ := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd_tail; exact hnd_tail.2.2.1.1
  have hdisj_c1_o2 : List.Disjoint ctrl1 occ2 := fun a ha1 ha2 ↦
    (List.disjoint_iff_ne.mpr (List.nodup_append.mp (List.nodup_append.mp hnd2).1).2.2)
      (by simp [ha2]) ha1
  have hE3 : uccExcitation [xOrb, zOrb] [η₁, η₂] =
      jwCreate N xOrb * jwCreate N zOrb * jwAnnihilate N η₂ * jwAnnihilate N η₁ := by
    rw [uccExcitation_cons_left, uccExcitation_cons_left, uccExcitation_cons_right,
      uccExcitation_cons_right, uccExcitation_nil_nil, one_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have hE2 : uccExcitation (ctrl2 ++ [η₂]) occ2 =
      createProd ctrl2 * jwCreate N η₂ * annihilateProd occ2 := by
    rw [uccExcitation_eq_createProd_mul_annihilateProd, createProd_append, createProd_cons,
      createProd_nil, mul_one]
  have hE1 : uccExcitation (ctrl1 ++ [η₁]) occ1 =
      createProd ctrl1 * jwCreate N η₁ * annihilateProd occ1 := by
    rw [uccExcitation_eq_createProd_mul_annihilateProd, createProd_append, createProd_cons,
      createProd_nil, mul_one]
  have hEtgt : uccExcitation (ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb]) (occ1 ++ occ2) =
      createProd ctrl1 * jwCreate N xOrb * createProd ctrl2 * jwCreate N zOrb *
        annihilateProd occ2 * annihilateProd occ1 := by
    simp only [uccExcitation_eq_createProd_mul_annihilateProd, createProd_append, createProd_cons,
      createProd_nil, mul_one, annihilateProd_append, Matrix.mul_assoc]
  have hstep1 := excitation_chain_step1 (occ1 := occ1) (occ2 := occ2) (ctrl1 := ctrl1)
    (ctrl2 := ctrl2) (fun h ↦ @hnd1 η₁ (by simp [h]) (by simp))
    (fun h ↦ @hnd1 η₁ (by simp [h]) (by simp))
    (fun h ↦ @hnd1 η₁ (by simp [h]) (by simp)) hη₁_ne_η₂
  have hstep2 := excitation_chain_step2 (occ1 := occ1) (occ2 := occ2) (ctrl1 := ctrl1)
    (ctrl2 := ctrl2) (η₁ := η₁) (η₂ := η₂) (fun h ↦ @hnd1 η₂ (by simp [h]) (by simp))
    (fun h ↦ @hnd1 η₂ (by simp [h]) (by simp))
    (fun h ↦ @hnd1 η₂ (by simp [h]) (by simp))
    (fun h ↦ @hnd1 η₂ (by simp [h]) (by simp))
  have hstep3 := excitation_chain_step3 (occ1 := occ1) (occ2 := occ2) (ctrl1 := ctrl1)
    (ctrl2 := ctrl2) (xOrb := xOrb) (zOrb := zOrb) hdisj_c1_o2
  rw [hE3, hE2, hE1, hEtgt]
  calc jwCreate N xOrb * jwCreate N zOrb * jwAnnihilate N η₂ * jwAnnihilate N η₁ *
        (createProd ctrl2 * jwCreate N η₂ * annihilateProd occ2) *
        (createProd ctrl1 * jwCreate N η₁ * annihilateProd occ1)
      = jwCreate N xOrb * jwCreate N zOrb * jwAnnihilate N η₂ *
          (jwAnnihilate N η₁ * (createProd ctrl2 * jwCreate N η₂ * annihilateProd occ2) *
            (createProd ctrl1 * jwCreate N η₁ * annihilateProd occ1)) := by
          simp only [Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ (ctrl2.length + 1 + occ2.length + ctrl1.length)) •
          (jwCreate N xOrb * jwCreate N zOrb *
            (jwAnnihilate N η₂ *
              (createProd ctrl2 * jwCreate N η₂ * annihilateProd occ2 * createProd ctrl1 *
                annihilateProd occ1 * (1 - jwNumber N η₁)))) := by
          rw [hstep1, mul_smul_comm, Matrix.mul_assoc (jwCreate N xOrb * jwCreate N zOrb)]
    _ = ((-1 : ℂ) ^ ((ctrl2.length + 1 + occ2.length + ctrl1.length) + ctrl2.length)) •
          ((jwCreate N xOrb * jwCreate N zOrb *
            (createProd ctrl2 * annihilateProd occ2 * createProd ctrl1 * annihilateProd occ1)) *
            emptyProj [η₁, η₂]) := by
          rw [hstep2, mul_smul_comm, smul_smul, ← pow_add]; congr 1; simp only [Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ ((ctrl2.length + 1 + occ2.length + ctrl1.length) + ctrl2.length +
          (occ2.length * ctrl1.length + ctrl2.length * ctrl1.length + ctrl2.length))) •
          (createProd ctrl1 * jwCreate N xOrb * createProd ctrl2 * jwCreate N zOrb *
            annihilateProd occ2 * annihilateProd occ1 * emptyProj [η₁, η₂]) := by
          rw [hstep3, smul_mul_assoc, smul_smul, ← pow_add]
    _ = createProd ctrl1 * jwCreate N xOrb * createProd ctrl2 * jwCreate N zOrb *
          annihilateProd occ2 * annihilateProd occ1 * emptyProj [η₁, η₂] := by
          rw [even_sign_exp occ2.length ctrl2.length ctrl1.length heven, one_smul]

/-! ### Five-step `(p, q)`-split decomposition operator and master theorem -/

/-- The 5-step ancilla-assisted `(p, q)`-split high-rank UCC decomposition operator
(Section III.A–B, Tables `\ref{quaddecomp}`–`\ref{33sextdecomp}`, `main.tex:400-620`):
1. `U₁ = exp ((π/2) (A_{occ1}^{ctrl1, η₁} - h.c.))`
2. `U₂ = exp ((π/2) (A_{occ2}^{ctrl2, η₂} - h.c.))`
3. `U₃ = C_{ctrl1, ctrl2}(exp (θ (A_{η₁ η₂}^{x z} - h.c.)))`
4. `U₄ = exp ((π/2) (A_{ctrl2, η₂}^{occ2} - h.c.)) = U₂†`
5. `U₅ = exp ((π/2) (A_{ctrl1, η₁}^{occ1} - h.c.)) = U₁†` -/
noncomputable def decomposedUccOp {N : ℕ} (occ1 occ2 ctrl1 ctrl2 : List (Fin N))
    (xOrb zOrb η₁ η₂ : Fin N) (θ : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  uccFactor (Real.pi / 2) occ1 (ctrl1 ++ [η₁]) *
  uccFactor (Real.pi / 2) occ2 (ctrl2 ++ [η₂]) *
  controlledMatrix (ctrl1 ++ ctrl2) (uccFactor θ [xOrb, zOrb] [η₁, η₂]) *
  uccFactor (Real.pi / 2) (ctrl2 ++ [η₂]) occ2 *
  uccFactor (Real.pi / 2) (ctrl1 ++ [η₁]) occ1

/-- Step-by-step action of `decomposedUccOp` on a state vector `v`. -/
theorem decomposedUccOp_mulVec {N : ℕ} (occ1 occ2 ctrl1 ctrl2 : List (Fin N))
    (xOrb zOrb η₁ η₂ : Fin N) (θ : ℝ) (v : (Fin N → Bool) → ℂ) :
    decomposedUccOp occ1 occ2 ctrl1 ctrl2 xOrb zOrb η₁ η₂ θ *ᵥ v =
      uccFactor (Real.pi / 2) occ1 (ctrl1 ++ [η₁]) *ᵥ
        (uccFactor (Real.pi / 2) occ2 (ctrl2 ++ [η₂]) *ᵥ
          (controlledMatrix (ctrl1 ++ ctrl2) (uccFactor θ [xOrb, zOrb] [η₁, η₂]) *ᵥ
            (uccFactor (Real.pi / 2) (ctrl2 ++ [η₂]) occ2 *ᵥ
              (uccFactor (Real.pi / 2) (ctrl1 ++ [η₁]) occ1 *ᵥ v)))) := by
  simp only [decomposedUccOp, ← Matrix.mulVec_mulVec]

/-- Full-Fock-space repaired 5-step decomposition operator: identical to `decomposedUccOp` except
that Step 3 also carries 0-controls on `occ1 ++ occ2` so that higher-electron states with all
target virtuals occupied AND some occupied orbital also occupied remain invariant. -/
noncomputable def repairedDecomposedUccOp {N : ℕ} (occ1 occ2 ctrl1 ctrl2 : List (Fin N))
    (xOrb zOrb η₁ η₂ : Fin N) (θ : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  uccFactor (Real.pi / 2) occ1 (ctrl1 ++ [η₁]) *
  uccFactor (Real.pi / 2) occ2 (ctrl2 ++ [η₂]) *
  controlledZeroOneMatrix (ctrl1 ++ ctrl2) (occ1 ++ occ2) (uccFactor θ [xOrb, zOrb] [η₁, η₂]) *
  uccFactor (Real.pi / 2) (ctrl2 ++ [η₂]) occ2 *
  uccFactor (Real.pi / 2) (ctrl1 ++ [η₁]) occ1

private lemma nodup_extract_disj {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {xOrb zOrb η₁ η₂ : Fin N}
    (hnd : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2 ++ [xOrb, zOrb, η₁, η₂]).Nodup) :
    List.Disjoint (ctrl1 ++ ctrl2) [xOrb, zOrb] ∧
    List.Disjoint (ctrl1 ++ ctrl2) [η₁, η₂] ∧
    List.Disjoint (occ1 ++ occ2) [xOrb, zOrb] ∧
    List.Disjoint (occ1 ++ occ2) [η₁, η₂] := by
  have hdisj : List.Disjoint (occ1 ++ occ2 ++ ctrl1 ++ ctrl2) [xOrb, zOrb, η₁, η₂] :=
    List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha hb
    simp only [List.mem_append] at ha
    exact @hdisj a (by rcases ha with h | h <;> simp [h])
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; tauto)
  · intro a ha hb
    simp only [List.mem_append] at ha
    exact @hdisj a (by rcases ha with h | h <;> simp [h])
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; tauto)
  · intro a ha hb
    exact @hdisj a (List.mem_append_left _ (List.mem_append_left _ ha))
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; tauto)
  · intro a ha hb
    exact @hdisj a (List.mem_append_left _ (List.mem_append_left _ ha))
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; tauto)

/-- `decomposedUccOp` is unitary whenever all involved orbitals are pairwise distinct. -/
theorem decomposedUccOp_mem_unitaryGroup {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {xOrb zOrb η₁ η₂ : Fin N}
    (hnd : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2 ++ [xOrb, zOrb, η₁, η₂]).Nodup) (θ : ℝ) :
    decomposedUccOp occ1 occ2 ctrl1 ctrl2 xOrb zOrb η₁ η₂ θ ∈
      Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  obtain ⟨hd1, hd2, _, _⟩ := nodup_extract_disj hnd
  have h1 := uccFactor_mem_unitaryGroup (Real.pi / 2) occ1 (ctrl1 ++ [η₁])
  have h2 := uccFactor_mem_unitaryGroup (Real.pi / 2) occ2 (ctrl2 ++ [η₂])
  have h3 := controlledMatrix_mem_unitaryGroup
    (uccFactor_mem_unitaryGroup θ [xOrb, zOrb] [η₁, η₂])
    (occProj_commute_uccFactor_of_disjoint hd1 hd2 θ)
  have h4 := uccFactor_mem_unitaryGroup (Real.pi / 2) (ctrl2 ++ [η₂]) occ2
  have h5 := uccFactor_mem_unitaryGroup (Real.pi / 2) (ctrl1 ++ [η₁]) occ1
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (Submonoid.mul_mem _ h1 h2) h3) h4) h5

/-- `repairedDecomposedUccOp` is unitary whenever all involved orbitals are pairwise distinct. -/
theorem repairedDecomposedUccOp_mem_unitaryGroup {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {xOrb zOrb η₁ η₂ : Fin N}
    (hnd : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2 ++ [xOrb, zOrb, η₁, η₂]).Nodup) (θ : ℝ) :
    repairedDecomposedUccOp occ1 occ2 ctrl1 ctrl2 xOrb zOrb η₁ η₂ θ ∈
      Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := nodup_extract_disj hnd
  have h1 := uccFactor_mem_unitaryGroup (Real.pi / 2) occ1 (ctrl1 ++ [η₁])
  have h2 := uccFactor_mem_unitaryGroup (Real.pi / 2) occ2 (ctrl2 ++ [η₂])
  have h3 := controlledZeroOneMatrix_mem_unitaryGroup
    (uccFactor_mem_unitaryGroup θ [xOrb, zOrb] [η₁, η₂])
    (occProj_commute_uccFactor_of_disjoint hd1 hd2 θ)
    (emptyProj_commute_uccFactor_of_disjoint hd3 hd4 θ)
  have h4 := uccFactor_mem_unitaryGroup (Real.pi / 2) (ctrl2 ++ [η₂]) occ2
  have h5 := uccFactor_mem_unitaryGroup (Real.pi / 2) (ctrl1 ++ [η₁]) occ1
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (Submonoid.mul_mem _ h1 h2) h3) h4) h5

private lemma nodup_target_virts_and_disj {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {xOrb zOrb η₁ η₂ : Fin N}
    (hnd : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2 ++ [xOrb, zOrb, η₁, η₂]).Nodup) :
    (ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb]).Nodup ∧
      List.Disjoint (ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb]) (occ1 ++ occ2) := by
  have hnd_o12c12 : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2).Nodup := (List.nodup_append.mp hnd).1
  have hnd_tail : ([xOrb, zOrb, η₁, η₂] : List (Fin N)).Nodup := (List.nodup_append.mp hnd).2.1
  have hdisj_tail : List.Disjoint (occ1 ++ occ2 ++ ctrl1 ++ ctrl2) [xOrb, zOrb, η₁, η₂] :=
    List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd).2.2
  have hnd_o12c1 : (occ1 ++ occ2 ++ ctrl1).Nodup := (List.nodup_append.mp hnd_o12c12).1
  have hnd_c2 : ctrl2.Nodup := (List.nodup_append.mp hnd_o12c12).2.1
  have hdisj_c2 : List.Disjoint (occ1 ++ occ2 ++ ctrl1) ctrl2 :=
    List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd_o12c12).2.2
  have hnd_c1 : ctrl1.Nodup := (List.nodup_append.mp hnd_o12c1).2.1
  have hdisj_c1 : List.Disjoint (occ1 ++ occ2) ctrl1 :=
    List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd_o12c1).2.2
  refine ⟨?_, ?_⟩
  · have hx_not_c1 : xOrb ∉ ctrl1 := fun h ↦ @hdisj_tail xOrb (by simp [h]) (by simp)
    have hx_not_c2 : xOrb ∉ ctrl2 := fun h ↦ @hdisj_tail xOrb (by simp [h]) (by simp)
    have hz_not_rest : zOrb ∉ ctrl1 ++ [xOrb] ++ ctrl2 := by
      intro h; simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h | rfl) | h
      · exact @hdisj_tail zOrb (by simp [h]) (by simp)
      · exact (List.nodup_cons.mp hnd_tail).1 (by simp)
      · exact @hdisj_tail zOrb (by simp [h]) (by simp)
    have h1 : (ctrl1 ++ [xOrb]).Nodup := List.nodup_append.mpr
      ⟨hnd_c1, List.nodup_singleton _, List.disjoint_iff_ne.mp fun a ha hb ↦ by
        rw [List.mem_singleton.mp hb] at ha; exact hx_not_c1 ha⟩
    have h2 : (ctrl1 ++ [xOrb] ++ ctrl2).Nodup := List.nodup_append.mpr
      ⟨h1, hnd_c2, List.disjoint_iff_ne.mp fun a ha hb ↦ by
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with h | rfl
        · exact @hdisj_c2 a (by simp [h]) hb
        · exact hx_not_c2 hb⟩
    exact List.nodup_append.mpr ⟨h2, List.nodup_singleton _,
      List.disjoint_iff_ne.mp fun a ha hb ↦ by
        rw [List.mem_singleton.mp hb] at ha; exact hz_not_rest ha⟩
  · intro a ha hb
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ((hc1 | rfl) | hc2) | rfl
    · exact @hdisj_c1 a hb hc1
    · exact @hdisj_tail a (List.mem_append_left _ (List.mem_append_left _ hb)) (by simp)
    · exact @hdisj_c2 a (List.mem_append_left _ hb) hc2
    · exact @hdisj_tail a (List.mem_append_left _ (List.mem_append_left _ hb)) (by simp)

/-- Core engine proving exactness of BOTH `decomposedUccOp` (when `M = controlledMatrix ...`)
and `repairedDecomposedUccOp` (when `M = controlledZeroOneMatrix ...`) on any ancilla-zero basis
state `|x⟩`. -/
private theorem fiveStep_mulVec_ket_core {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {xOrb zOrb η₁ η₂ : Fin N}
    (hnd : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2 ++ [xOrb, zOrb, η₁, η₂]).Nodup)
    (hocc1 : occ1 ≠ []) (hocc2 : occ2 ≠ [])
    (heven : Even (occ2.length + ctrl2.length + 1)) (θ : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hM_on : ∀ z : Fin N → Bool, (∀ c ∈ ctrl1 ++ ctrl2, z c = true) →
      (∀ i ∈ occ1 ++ occ2, z i = false) →
      M *ᵥ (ket z).ofLp = uccFactor θ [xOrb, zOrb] [η₁, η₂] *ᵥ (ket z).ofLp)
    (hM_fix : ∀ z : Fin N → Bool,
      (¬ (∀ c ∈ ctrl1 ++ ctrl2, z c = true) ∨
        (uccFactor θ [xOrb, zOrb] [η₁, η₂] *ᵥ (ket z).ofLp = (ket z).ofLp)) →
      M *ᵥ (ket z).ofLp = (ket z).ofLp)
    (x : Fin N → Bool) (hη₁ : x η₁ = false) (hη₂ : x η₂ = false)
    (hM_high : (∀ o ∈ ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb], x o = true) →
      ¬ (∀ i ∈ occ1 ++ occ2, x i = false) → M *ᵥ (ket x).ofLp = (ket x).ofLp) :
    (uccFactor (Real.pi / 2) occ1 (ctrl1 ++ [η₁]) *
     uccFactor (Real.pi / 2) occ2 (ctrl2 ++ [η₂]) *
     M *
     uccFactor (Real.pi / 2) (ctrl2 ++ [η₂]) occ2 *
     uccFactor (Real.pi / 2) (ctrl1 ++ [η₁]) occ1) *ᵥ (ket x).ofLp =
      uccFactor θ (ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb]) (occ1 ++ occ2) *ᵥ (ket x).ofLp := by
  -- Extract Nodup and pairwise Disjoint facts from `hnd`.
  have hnd_o12c12 : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2).Nodup := (List.nodup_append.mp hnd).1
  have hnd_tail : ([xOrb, zOrb, η₁, η₂] : List (Fin N)).Nodup := (List.nodup_append.mp hnd).2.1
  have hdisj_tail : List.Disjoint (occ1 ++ occ2 ++ ctrl1 ++ ctrl2) [xOrb, zOrb, η₁, η₂] :=
    List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd).2.2
  have hnd_o12c1 : (occ1 ++ occ2 ++ ctrl1).Nodup := (List.nodup_append.mp hnd_o12c12).1
  have hnd_c2 : ctrl2.Nodup := (List.nodup_append.mp hnd_o12c12).2.1
  have hdisj_c2 : List.Disjoint (occ1 ++ occ2 ++ ctrl1) ctrl2 :=
    List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd_o12c12).2.2
  have hnd_o12 : (occ1 ++ occ2).Nodup := (List.nodup_append.mp hnd_o12c1).1
  have hnd_c1 : ctrl1.Nodup := (List.nodup_append.mp hnd_o12c1).2.1
  have hdisj_c1 : List.Disjoint (occ1 ++ occ2) ctrl1 :=
    List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd_o12c1).2.2
  have hnd_o1 : occ1.Nodup := (List.nodup_append.mp hnd_o12).1
  have hnd_o2 : occ2.Nodup := (List.nodup_append.mp hnd_o12).2.1
  have hdisj_o12 : List.Disjoint occ1 occ2 :=
    List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd_o12).2.2
  have hnd_v1 : (ctrl1 ++ [η₁]).Nodup := List.nodup_append.mpr
    ⟨hnd_c1, List.nodup_singleton _, List.disjoint_iff_ne.mp fun a ha hb ↦
      @hdisj_tail a (by simp [ha]) (by simp [List.mem_singleton.mp hb])⟩
  have hnd_v2 : (ctrl2 ++ [η₂]).Nodup := List.nodup_append.mpr
    ⟨hnd_c2, List.nodup_singleton _, List.disjoint_iff_ne.mp fun a ha hb ↦
      @hdisj_tail a (by simp [ha]) (by simp [List.mem_singleton.mp hb])⟩
  have hdisj_v1_o1 : List.Disjoint (ctrl1 ++ [η₁]) occ1 := by
    intro a ha hb
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with hc | rfl
    · exact @hdisj_c1 a (by simp [hb]) hc
    · exact @hdisj_tail a (by simp [hb]) (by simp)
  have hdisj_v2_o2 : List.Disjoint (ctrl2 ++ [η₂]) occ2 := by
    intro a ha hb
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with hc | rfl
    · exact @hdisj_c2 a (by simp [hb]) hc
    · exact @hdisj_tail a (by simp [hb]) (by simp)
  have hnd_xz : ([xOrb, zOrb] : List (Fin N)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_tail ⊢
    exact ⟨hnd_tail.1.1, by simp⟩
  have hnd_η : ([η₁, η₂] : List (Fin N)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_tail ⊢
    exact ⟨hnd_tail.2.2.1, by simp⟩
  have hdisj_xz_η : List.Disjoint [xOrb, zOrb] [η₁, η₂] := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_tail
    intro a ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp_all
  let O := ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb]
  let I := occ1 ++ occ2
  obtain ⟨hnd_O, hdisj_O_I⟩ := nodup_target_virts_and_disj hnd
  have hne_OI : O ≠ [] ∨ I ≠ [] := Or.inl (by simp [O])
  have hne_v1 : ctrl1 ++ [η₁] ≠ [] ∨ occ1 ≠ [] := Or.inr hocc1
  have hne_v2 : ctrl2 ++ [η₂] ≠ [] ∨ occ2 ≠ [] := Or.inr hocc2
  have hne_xz : ([xOrb, zOrb] : List (Fin N)) ≠ [] ∨ ([η₁, η₂] : List (Fin N)) ≠ [] :=
    Or.inl (by simp)
  -- Shorthands for the 4 outer unitary factors: `U₅ = U₁ᴴ`, `U₄ = U₂ᴴ`.
  let U1 := uccFactor (Real.pi / 2) (ctrl1 ++ [η₁]) occ1
  let U2 := uccFactor (Real.pi / 2) (ctrl2 ++ [η₂]) occ2
  let U4 := uccFactor (Real.pi / 2) occ2 (ctrl2 ++ [η₂])
  let U5 := uccFactor (Real.pi / 2) occ1 (ctrl1 ++ [η₁])
  have hU4_eq : U4 = U2ᴴ := uccFactor_swap (Real.pi / 2) (ctrl2 ++ [η₂]) occ2
  have hU5_eq : U5 = U1ᴴ := uccFactor_swap (Real.pi / 2) (ctrl1 ++ [η₁]) occ1
  have hU12_inv : U5 * U4 * (U2 * U1) = 1 := by
    have h1 : U1ᴴ * U1 = 1 := Matrix.mem_unitaryGroup_iff'.mp
      (uccFactor_mem_unitaryGroup (Real.pi / 2) (ctrl1 ++ [η₁]) occ1)
    have h2 : U2ᴴ * U2 = 1 := Matrix.mem_unitaryGroup_iff'.mp
      (uccFactor_mem_unitaryGroup (Real.pi / 2) (ctrl2 ++ [η₂]) occ2)
    rw [hU5_eq, hU4_eq, Matrix.mul_assoc, ← Matrix.mul_assoc U2ᴴ, h2, one_mul, h1]
  have hU54_cancel : ∀ v, U5 *ᵥ (U4 *ᵥ (U2 *ᵥ (U1 *ᵥ v))) = v := fun v ↦ by
    calc U5 *ᵥ (U4 *ᵥ (U2 *ᵥ (U1 *ᵥ v)))
        = (U5 * U4 * (U2 * U1)) *ᵥ v := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = v := by rw [hU12_inv, Matrix.one_mulVec]
  -- Useful non-membership helpers for `flipBits`.
  have hη₁_not_v2 : η₁ ∉ ctrl2 ++ [η₂] := by
    intro h; simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact @hdisj_tail η₁ (by simp [h]) (by simp)
    · exact (List.nodup_cons.mp hnd_η).1 (by simp [h])
  have hη₂_not_v1 : η₂ ∉ ctrl1 ++ [η₁] := by
    intro h; simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact @hdisj_tail η₂ (by simp [h]) (by simp)
    · exact (List.nodup_cons.mp hnd_η).1 (by simp [h.symm])
  have hη₁_not_o2 : η₁ ∉ occ2 := fun h ↦ @hdisj_tail η₁ (by simp [h]) (by simp)
  have hη₂_not_o1 : η₂ ∉ occ1 := fun h ↦ @hdisj_tail η₂ (by simp [h]) (by simp)
  have hη₁_not_o1 : η₁ ∉ occ1 := fun h ↦ @hdisj_tail η₁ (by simp [h]) (by simp)
  have hη₂_not_o2 : η₂ ∉ occ2 := fun h ↦ @hdisj_tail η₂ (by simp [h]) (by simp)
  -- Now split cleanly on the 4 cases of `(E1, E2)` where
  -- `E1 := (∀ i ∈ occ1, x i = true) ∧ (∀ c ∈ ctrl1, x c = false)`
  -- `E2 := (∀ i ∈ occ2, x i = true) ∧ (∀ c ∈ ctrl2, x c = false)`.
  change (U5 * U4 * M * U2 * U1) *ᵥ (ket x).ofLp = uccFactor θ O I *ᵥ (ket x).ofLp
  simp only [← Matrix.mulVec_mulVec]
  by_cases hE1 : (∀ i ∈ occ1, x i = true) ∧ (∀ c ∈ ctrl1, x c = false)
  · -- U₁ excites `|x⟩` to `A₁ |x⟩`.
    have hv1x : ∀ a ∈ ctrl1 ++ [η₁], x a = false := by
      intro a ha; simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with hc | rfl
      · exact hE1.2 a hc
      · exact hη₁
    have hU1x : U1 *ᵥ (ket x).ofLp =
        uccExcitation (ctrl1 ++ [η₁]) occ1 *ᵥ (ket x).ofLp := by
      dsimp only [U1]
      rw [uccFactor_mulVec_ket_excite hnd_v1 hnd_o1 hdisj_v1_o1 hne_v1 (Real.pi / 2) x hE1.1 hv1x,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    obtain ⟨c1, hc1⟩ := uccExcitation_mulVec_ket_exists_smul (ctrl1 ++ [η₁]) occ1 x
    let x1 := flipBits (ctrl1 ++ [η₁]) occ1 x
    have hx1_η₁ : x1 η₁ = true := by simp [x1, flipBits]
    have hx1_η₂ : x1 η₂ = false := by simp [x1, flipBits, hη₂_not_v1, hη₂_not_o1, hη₂]
    have hx1_o2 : ∀ i ∈ occ2, x1 i = x i := fun i hi ↦ by
      have h1 : i ∉ ctrl1 ++ [η₁] := by
        intro h; simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact hdisj_c1 (by simp [hi]) h
        · exact hη₁_not_o2 hi
      have h2 : i ∉ occ1 := fun h ↦ hdisj_o12 h hi
      simp [x1, flipBits, h1, h2]
    have hx1_c2 : ∀ c ∈ ctrl2, x1 c = x c := fun c hc ↦ by
      have h1 : c ∉ ctrl1 ++ [η₁] := by
        intro h; simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact @hdisj_c2 c (by simp [h]) hc
        · exact @hdisj_tail c (by simp [hc]) (by simp)
      have h2 : c ∉ occ1 := fun h ↦ @hdisj_c2 c (by simp [h]) hc
      simp [x1, flipBits, h1, h2]
    by_cases hE2 : (∀ i ∈ occ2, x i = true) ∧ (∀ c ∈ ctrl2, x c = false)
    · -- Case 1: Both `E1` and `E2` hold!
      have hv2x1 : ∀ a ∈ ctrl2 ++ [η₂], x1 a = false := by
        intro a ha; simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with hc | rfl
        · rw [hx1_c2 a hc]; exact hE2.2 a hc
        · exact hx1_η₂
      have ho2x1 : ∀ i ∈ occ2, x1 i = true := fun i hi ↦ by rw [hx1_o2 i hi]; exact hE2.1 i hi
      have hU2x1 : U2 *ᵥ (U1 *ᵥ (ket x).ofLp) =
          uccExcitation (ctrl2 ++ [η₂]) occ2 *ᵥ
            (uccExcitation (ctrl1 ++ [η₁]) occ1 *ᵥ (ket x).ofLp) := by
        rw [hU1x, hc1, Matrix.mulVec_smul, Matrix.mulVec_smul]
        congr 1
        dsimp only [U2]
        rw [uccFactor_mulVec_ket_excite hnd_v2 hnd_o2 hdisj_v2_o2 hne_v2 (Real.pi / 2) x1
          ho2x1 hv2x1, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp [x1]
      obtain ⟨c2, hc2⟩ := uccExcitation_mulVec_ket_exists_smul (ctrl2 ++ [η₂]) occ2 x1
      let x2 := flipBits (ctrl2 ++ [η₂]) occ2 x1
      have hU21_ket : U2 *ᵥ (U1 *ᵥ (ket x).ofLp) = (c1 * c2) • (ket x2).ofLp := by
        rw [hU2x1, hc1, Matrix.mulVec_smul, hc2, smul_smul]
      have hx2_η₁ : x2 η₁ = true := by simp [x2, flipBits, hη₁_not_v2, hη₁_not_o2, hx1_η₁]
      have hx2_η₂ : x2 η₂ = true := by simp [x2, flipBits]
      have hx2_c1 : ∀ c ∈ ctrl1, x2 c = true := fun c hc ↦ by
        have h1 : c ∉ ctrl2 ++ [η₂] := by
          intro h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl
          · exact @hdisj_c2 c (by simp [hc]) h
          · exact @hdisj_tail c (by simp [hc]) (by simp)
        have h2 : c ∉ occ2 := fun h ↦ @hdisj_c1 c (by simp [h]) hc
        simp [x2, flipBits, h1, h2, x1, hc]
      have hx2_c2 : ∀ c ∈ ctrl2, x2 c = true := fun c hc ↦ by simp [x2, flipBits, hc]
      have hx2_o1 : ∀ i ∈ occ1, x2 i = false := fun i hi ↦ by
        have h1 : i ∉ ctrl2 ++ [η₂] := by
          intro h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl
          · exact @hdisj_c2 i (by simp [hi]) h
          · exact hη₂_not_o1 hi
        have h2 : i ∉ occ2 := fun h ↦ hdisj_o12 hi h
        have h3 : i ∉ ctrl1 ++ [η₁] := fun h ↦ hdisj_v1_o1 h hi
        simp [x2, flipBits, h1, h2, x1, h3, hi]
      have hx2_o2 : ∀ i ∈ occ2, x2 i = false := fun i hi ↦ by
        have h1 : i ∉ ctrl2 ++ [η₂] := fun h ↦ hdisj_v2_o2 h hi
        simp [x2, flipBits, h1, hi]
      have hx2_x : x2 xOrb = x xOrb := by
        have h1 : xOrb ∉ ctrl2 ++ [η₂] := by
          intro h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact @hdisj_tail xOrb (by simp [h]) (by simp)
          · exact @hdisj_xz_η xOrb (by simp) (by simp [h])
        have h2 : xOrb ∉ occ2 := fun h ↦ @hdisj_tail xOrb (by simp [h]) (by simp)
        have h3 : xOrb ∉ ctrl1 ++ [η₁] := by
          intro h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact @hdisj_tail xOrb (by simp [h]) (by simp)
          · exact @hdisj_xz_η xOrb (by simp) (by simp [h])
        have h4 : xOrb ∉ occ1 := fun h ↦ @hdisj_tail xOrb (by simp [h]) (by simp)
        simp [x2, flipBits, h1, h2, x1, h3, h4]
      have hx2_z : x2 zOrb = x zOrb := by
        have h1 : zOrb ∉ ctrl2 ++ [η₂] := by
          intro h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact @hdisj_tail zOrb (by simp [h]) (by simp)
          · exact @hdisj_xz_η zOrb (by simp) (by simp [h])
        have h2 : zOrb ∉ occ2 := fun h ↦ @hdisj_tail zOrb (by simp [h]) (by simp)
        have h3 : zOrb ∉ ctrl1 ++ [η₁] := by
          intro h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact @hdisj_tail zOrb (by simp [h]) (by simp)
          · exact @hdisj_xz_η zOrb (by simp) (by simp [h])
        have h4 : zOrb ∉ occ1 := fun h ↦ @hdisj_tail zOrb (by simp [h]) (by simp)
        simp [x2, flipBits, h1, h2, x1, h3, h4]
      by_cases hxz : x xOrb = false ∧ x zOrb = false
      · -- Subcase 1a: `x` is the target excitation state!
        have hM_x2 : M *ᵥ (ket x2).ofLp =
            (Real.cos θ : ℂ) • (ket x2).ofLp +
              (Real.sin θ : ℂ) • (uccExcitation [xOrb, zOrb] [η₁, η₂] *ᵥ (ket x2).ofLp) := by
          rw [hM_on x2 (fun c hc ↦ by
            simp only [List.mem_append] at hc
            rcases hc with h | h
            · exact hx2_c1 c h
            · exact hx2_c2 c h)
            (fun i hi ↦ by
              simp only [List.mem_append] at hi
              rcases hi with h | h
              · exact hx2_o1 i h
              · exact hx2_o2 i h)]
          exact uccFactor_mulVec_ket_excite hnd_xz hnd_η hdisj_xz_η hne_xz θ x2
            (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl <;> assumption)
            (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl <;> simp [hx2_x, hx2_z, hxz])
        -- `A₃ |x2⟩` has `η₁, η₂, occ1, occ2` empty, so `U₄` and `U₅` fix it.
        obtain ⟨c3, hc3⟩ := uccExcitation_mulVec_ket_exists_smul [xOrb, zOrb] [η₁, η₂] x2
        let x3 := flipBits [xOrb, zOrb] [η₁, η₂] x2
        have hx3_η₁ : x3 η₁ = false := by
          have h : η₁ ∉ [xOrb, zOrb] := fun hm ↦ hdisj_xz_η hm (by simp)
          simp [x3, flipBits, h]
        have hx3_η₂ : x3 η₂ = false := by
          have h : η₂ ∉ [xOrb, zOrb] := fun hm ↦ hdisj_xz_η hm (by simp)
          simp [x3, flipBits, h]
        have hx3_o1 : ∀ i ∈ occ1, x3 i = false := fun i hi ↦ by
          have h1 : i ∉ [xOrb, zOrb] := fun hm ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> exact @hdisj_tail i (by simp [hi]) (by simp)
          have h2 : i ∉ [η₁, η₂] := fun hm ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> exact @hdisj_tail i (by simp [hi]) (by simp)
          simp [x3, flipBits, h1, h2, hx2_o1 i hi]
        have hx3_o2 : ∀ i ∈ occ2, x3 i = false := fun i hi ↦ by
          have h1 : i ∉ [xOrb, zOrb] := fun hm ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> exact @hdisj_tail i (by simp [hi]) (by simp)
          have h2 : i ∉ [η₁, η₂] := fun hm ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> exact @hdisj_tail i (by simp [hi]) (by simp)
          simp [x3, flipBits, h1, h2, hx2_o2 i hi]
        have hU4_x3 : U4 *ᵥ (ket x3).ofLp = (ket x3).ofLp := by
          dsimp only [U4]
          refine uccFactor_mulVec_ket_fix hnd_o2 hnd_v2 hdisj_v2_o2.symm hne_v2.symm
            (Real.pi / 2) x3 ?_ ?_
          · intro h; have := h.1 η₂ (by simp); simp [hx3_η₂] at this
          · intro h
            obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil occ2 hocc2
            have := h.1 i hi; simp [hx3_o2 i hi] at this
        have hU5_x3 : U5 *ᵥ (ket x3).ofLp = (ket x3).ofLp := by
          dsimp only [U5]
          refine uccFactor_mulVec_ket_fix hnd_o1 hnd_v1 hdisj_v1_o1.symm hne_v1.symm
            (Real.pi / 2) x3 ?_ ?_
          · intro h; have := h.1 η₁ (by simp); simp [hx3_η₁] at this
          · intro h
            obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil occ1 hocc1
            have := h.1 i hi; simp [hx3_o1 i hi] at this
        have hA3_chain : (c1 * c2) • (uccExcitation [xOrb, zOrb] [η₁, η₂] *ᵥ (ket x2).ofLp) =
            uccExcitation O I *ᵥ (ket x).ofLp := by
          calc (c1 * c2) • (uccExcitation [xOrb, zOrb] [η₁, η₂] *ᵥ (ket x2).ofLp)
              = uccExcitation [xOrb, zOrb] [η₁, η₂] *ᵥ ((c1 * c2) • (ket x2).ofLp) :=
                  (Matrix.mulVec_smul ..).symm
            _ = uccExcitation [xOrb, zOrb] [η₁, η₂] *ᵥ (U2 *ᵥ (U1 *ᵥ (ket x).ofLp)) := by
                  rw [hU21_ket]
            _ = (uccExcitation [xOrb, zOrb] [η₁, η₂] *
                  uccExcitation (ctrl2 ++ [η₂]) occ2 *
                  uccExcitation (ctrl1 ++ [η₁]) occ1) *ᵥ (ket x).ofLp := by
                  rw [hU2x1]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = (uccExcitation O I * emptyProj [η₁, η₂]) *ᵥ (ket x).ofLp := by
                  rw [excitation_chain_mul hnd heven]
            _ = uccExcitation O I *ᵥ (emptyProj [η₁, η₂] *ᵥ (ket x).ofLp) :=
                  (Matrix.mulVec_mulVec ..).symm
            _ = uccExcitation O I *ᵥ (ket x).ofLp := by
                  rw [emptyProj_mulVec_ket]
                  have hη : ∀ a ∈ [η₁, η₂], x a = false := by
                    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                    rcases ha with rfl | rfl <;> assumption
                  simp [hη]
        have hU54_A3 : U5 *ᵥ (U4 *ᵥ (uccExcitation [xOrb, zOrb] [η₁, η₂] *ᵥ (ket x2).ofLp)) =
            uccExcitation [xOrb, zOrb] [η₁, η₂] *ᵥ (ket x2).ofLp := by
          rw [hc3, Matrix.mulVec_smul, hU4_x3, Matrix.mulVec_smul, hU5_x3]
        -- Assemble LHS and RHS!
        have hLHS : U5 *ᵥ (U4 *ᵥ (M *ᵥ (U2 *ᵥ (U1 *ᵥ (ket x).ofLp)))) =
            (Real.cos θ : ℂ) • (ket x).ofLp +
              (Real.sin θ : ℂ) • (uccExcitation O I *ᵥ (ket x).ofLp) := by
          rw [hU21_ket, Matrix.mulVec_smul, hM_x2, smul_add, Matrix.mulVec_add, Matrix.mulVec_add,
            Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
            hU54_A3]
          have hfirst : (c1 * c2) • ((Real.cos θ : ℂ) • (U5 *ᵥ (U4 *ᵥ (ket x2).ofLp))) =
              (Real.cos θ : ℂ) • (ket x).ofLp := by
            calc (c1 * c2) • ((Real.cos θ : ℂ) • (U5 *ᵥ (U4 *ᵥ (ket x2).ofLp)))
                = (Real.cos θ : ℂ) • (U5 *ᵥ (U4 *ᵥ ((c1 * c2) • (ket x2).ofLp))) := by
                    rw [smul_comm, Matrix.mulVec_smul, Matrix.mulVec_smul]
              _ = (Real.cos θ : ℂ) • (U5 *ᵥ (U4 *ᵥ (U2 *ᵥ (U1 *ᵥ (ket x).ofLp)))) := by
                    rw [← hU21_ket]
              _ = (Real.cos θ : ℂ) • (ket x).ofLp := by rw [hU54_cancel]
          rw [hfirst, smul_comm (c1 * c2) (Real.sin θ : ℂ), hA3_chain]
        have hRHS : uccFactor θ O I *ᵥ (ket x).ofLp =
            (Real.cos θ : ℂ) • (ket x).ofLp +
              (Real.sin θ : ℂ) • (uccExcitation O I *ᵥ (ket x).ofLp) := by
          refine uccFactor_mulVec_ket_excite hnd_O hnd_o12 hdisj_O_I hne_OI θ x ?_ ?_
          · intro i hi; simp only [List.mem_append] at hi
            rcases hi with h | h
            · exact hE1.1 i h
            · exact hE2.1 i h
          · intro o ho; simp only [List.mem_append, List.mem_singleton] at ho
            rcases ho with ((h | rfl) | h) | rfl
            · exact hE1.2 o h
            · exact hxz.1
            · exact hE2.2 o h
            · exact hxz.2
        rw [hLHS, hRHS]
      · -- Subcase 1b: at least one of `xOrb, zOrb` is already `true`; both sides fix `|x⟩`!
        have hU3_fix : uccFactor θ [xOrb, zOrb] [η₁, η₂] *ᵥ (ket x2).ofLp = (ket x2).ofLp := by
          refine uccFactor_mulVec_ket_fix hnd_xz hnd_η hdisj_xz_η hne_xz θ x2 ?_ ?_
          · intro h; exact hxz ⟨by rw [← hx2_x]; exact h.2 xOrb (by simp),
              by rw [← hx2_z]; exact h.2 zOrb (by simp)⟩
          · intro h; have := h.2 η₁ (by simp); simp [hx2_η₁] at this
        have hLHS : U5 *ᵥ (U4 *ᵥ (M *ᵥ (U2 *ᵥ (U1 *ᵥ (ket x).ofLp)))) = (ket x).ofLp := by
          calc U5 *ᵥ (U4 *ᵥ (M *ᵥ (U2 *ᵥ (U1 *ᵥ (ket x).ofLp))))
              = U5 *ᵥ (U4 *ᵥ ((c1 * c2) • (M *ᵥ (ket x2).ofLp))) := by
                  rw [hU21_ket, Matrix.mulVec_smul]
            _ = U5 *ᵥ (U4 *ᵥ ((c1 * c2) • (ket x2).ofLp)) := by
                  rw [hM_fix x2 (Or.inr hU3_fix)]
            _ = U5 *ᵥ (U4 *ᵥ (U2 *ᵥ (U1 *ᵥ (ket x).ofLp))) := by rw [← hU21_ket]
            _ = (ket x).ofLp := hU54_cancel _
        have hRHS : uccFactor θ O I *ᵥ (ket x).ofLp = (ket x).ofLp := by
          refine uccFactor_mulVec_ket_fix hnd_O hnd_o12 hdisj_O_I hne_OI θ x ?_ ?_
          · intro h; exact hxz ⟨h.2 xOrb (by simp), h.2 zOrb (by simp)⟩
          · intro h
            obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil occ1 hocc1
            have := h.2 i (by simp [hi]); simp [hE1.1 i hi] at this
        rw [hLHS, hRHS]
    · -- Case 2: `E1` holds, `E2` fails; `U₂` fixes `A₁ |x⟩`, `η₁=1, η₂=0`, so `U₃` fixes it.
      have hU2_fix : U2 *ᵥ (ket x1).ofLp = (ket x1).ofLp := by
        dsimp only [U2]
        refine uccFactor_mulVec_ket_fix hnd_v2 hnd_o2 hdisj_v2_o2 hne_v2 (Real.pi / 2) x1 ?_ ?_
        · intro h; exact hE2 ⟨fun i hi ↦ by rw [← hx1_o2 i hi]; exact h.1 i hi,
            fun c hc ↦ by rw [← hx1_c2 c hc]; exact h.2 c (by simp [hc])⟩
        · intro h; have := h.1 η₂ (by simp); simp [hx1_η₂] at this
      have hU21_ket : U2 *ᵥ (U1 *ᵥ (ket x).ofLp) = c1 • (ket x1).ofLp := by
        rw [hU1x, hc1, Matrix.mulVec_smul, hU2_fix]
      have hU3_fix : uccFactor θ [xOrb, zOrb] [η₁, η₂] *ᵥ (ket x1).ofLp = (ket x1).ofLp := by
        refine uccFactor_mulVec_ket_fix hnd_xz hnd_η hdisj_xz_η hne_xz θ x1 ?_ ?_
        · intro h; have := h.1 η₂ (by simp); simp [hx1_η₂] at this
        · intro h; have := h.2 η₁ (by simp); simp [hx1_η₁] at this
      have hLHS : U5 *ᵥ (U4 *ᵥ (M *ᵥ (U2 *ᵥ (U1 *ᵥ (ket x).ofLp)))) = (ket x).ofLp := by
        calc U5 *ᵥ (U4 *ᵥ (M *ᵥ (U2 *ᵥ (U1 *ᵥ (ket x).ofLp))))
            = U5 *ᵥ (U4 *ᵥ (c1 • (M *ᵥ (ket x1).ofLp))) := by rw [hU21_ket, Matrix.mulVec_smul]
          _ = U5 *ᵥ (U4 *ᵥ (c1 • (ket x1).ofLp)) := by rw [hM_fix x1 (Or.inr hU3_fix)]
          _ = U5 *ᵥ (U4 *ᵥ (U2 *ᵥ (U1 *ᵥ (ket x).ofLp))) := by rw [← hU21_ket]
          _ = (ket x).ofLp := hU54_cancel _
      have hRHS : uccFactor θ O I *ᵥ (ket x).ofLp = (ket x).ofLp := by
        refine uccFactor_mulVec_ket_fix hnd_O hnd_o12 hdisj_O_I hne_OI θ x ?_ ?_
        · intro h; exact hE2 ⟨fun i hi ↦ h.1 i (by simp [hi]),
            fun c hc ↦ h.2 c (by simp [hc])⟩
        · intro h
          obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil occ1 hocc1
          have := h.2 i (by simp [hi]); simp [hE1.1 i hi] at this
      rw [hLHS, hRHS]
  · -- `E1` fails, so `U₁` fixes `|x⟩`.
    have hU1_fix : U1 *ᵥ (ket x).ofLp = (ket x).ofLp := by
      dsimp only [U1]
      refine uccFactor_mulVec_ket_fix hnd_v1 hnd_o1 hdisj_v1_o1 hne_v1 (Real.pi / 2) x ?_ ?_
      · intro h; exact hE1 ⟨h.1, fun c hc ↦ h.2 c (by simp [hc])⟩
      · intro h; have := h.1 η₁ (by simp); simp [hη₁] at this
    by_cases hE2 : (∀ i ∈ occ2, x i = true) ∧ (∀ c ∈ ctrl2, x c = false)
    · -- Case 3: `E1` fails, `E2` holds. `U₂` excites `|x⟩` to `A₂ |x⟩` (`η₁ = false, η₂ = true`).
      have hv2x : ∀ a ∈ ctrl2 ++ [η₂], x a = false := by
        intro a ha; simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with hc | rfl
        · exact hE2.2 a hc
        · exact hη₂
      have hU2x : U2 *ᵥ (U1 *ᵥ (ket x).ofLp) =
          uccExcitation (ctrl2 ++ [η₂]) occ2 *ᵥ (ket x).ofLp := by
        rw [hU1_fix]
        dsimp only [U2]
        rw [uccFactor_mulVec_ket_excite hnd_v2 hnd_o2 hdisj_v2_o2 hne_v2 (Real.pi / 2) x
          hE2.1 hv2x, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      obtain ⟨c2, hc2⟩ := uccExcitation_mulVec_ket_exists_smul (ctrl2 ++ [η₂]) occ2 x
      let x2 := flipBits (ctrl2 ++ [η₂]) occ2 x
      have hx2_η₁ : x2 η₁ = false := by simp [x2, flipBits, hη₁_not_v2, hη₁_not_o2, hη₁]
      have hx2_η₂ : x2 η₂ = true := by simp [x2, flipBits]
      have hU3_fix : uccFactor θ [xOrb, zOrb] [η₁, η₂] *ᵥ (ket x2).ofLp = (ket x2).ofLp := by
        refine uccFactor_mulVec_ket_fix hnd_xz hnd_η hdisj_xz_η hne_xz θ x2 ?_ ?_
        · intro h; have := h.1 η₁ (by simp); simp [hx2_η₁] at this
        · intro h; have := h.2 η₂ (by simp); simp [hx2_η₂] at this
      have hLHS : U5 *ᵥ (U4 *ᵥ (M *ᵥ (U2 *ᵥ (U1 *ᵥ (ket x).ofLp)))) = (ket x).ofLp := by
        calc U5 *ᵥ (U4 *ᵥ (M *ᵥ (U2 *ᵥ (U1 *ᵥ (ket x).ofLp))))
            = U5 *ᵥ (U4 *ᵥ (c2 • (M *ᵥ (ket x2).ofLp))) := by
                rw [hU2x, hc2, Matrix.mulVec_smul]
          _ = U5 *ᵥ (U4 *ᵥ (c2 • (ket x2).ofLp)) := by rw [hM_fix x2 (Or.inr hU3_fix)]
          _ = U5 *ᵥ (U4 *ᵥ (U2 *ᵥ (U1 *ᵥ (ket x).ofLp))) := by rw [← hc2, ← hU2x]
          _ = (ket x).ofLp := hU54_cancel _
      have hRHS : uccFactor θ O I *ᵥ (ket x).ofLp = (ket x).ofLp := by
        refine uccFactor_mulVec_ket_fix hnd_O hnd_o12 hdisj_O_I hne_OI θ x ?_ ?_
        · intro h; exact hE1 ⟨fun i hi ↦ h.1 i (by simp [hi]),
            fun c hc ↦ h.2 c (by simp [hc])⟩
        · intro h
          obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil occ2 hocc2
          have := h.2 i (by simp [hi]); simp [hE2.1 i hi] at this
      rw [hLHS, hRHS]
    · -- Case 4: Both `E1` and `E2` fail. Both `U₁` and `U₂` fix `|x⟩`.
      have hU2_fix : U2 *ᵥ (ket x).ofLp = (ket x).ofLp := by
        dsimp only [U2]
        refine uccFactor_mulVec_ket_fix hnd_v2 hnd_o2 hdisj_v2_o2 hne_v2 (Real.pi / 2) x ?_ ?_
        · intro h; exact hE2 ⟨h.1, fun c hc ↦ h.2 c (by simp [hc])⟩
        · intro h; have := h.1 η₂ (by simp); simp [hη₂] at this
      rw [hU1_fix, hU2_fix]
      by_cases hOall : ∀ o ∈ O, x o = true
      · by_cases hInone : ∀ i ∈ I, x i = false
        · -- Subcase 4b-i: Target de-excitation state (`O = true`, `I = false`)!
          have hM_x : M *ᵥ (ket x).ofLp =
              (Real.cos θ : ℂ) • (ket x).ofLp -
                (Real.sin θ : ℂ) • ((uccExcitation [xOrb, zOrb] [η₁, η₂])ᴴ *ᵥ (ket x).ofLp) := by
            rw [hM_on x (fun c hc ↦ by
              simp only [List.mem_append] at hc
              rcases hc with h | h
              · exact hOall c (by simp [O, h])
              · exact hOall c (by simp [O, h]))
              hInone]
            exact uccFactor_mulVec_ket_deexcite hnd_xz hnd_η hdisj_xz_η hne_xz θ x
              (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  rcases ha with rfl | rfl
                  · exact hOall a (by simp [O])
                  · exact hOall a (by simp [O]))
              (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  rcases ha with rfl | rfl <;> assumption)
          -- `U₄` and `U₅` fix `|x⟩` (since `η₁ = η₂ = false` and `I = false`).
          have hU4_x : U4 *ᵥ (ket x).ofLp = (ket x).ofLp := by
            dsimp only [U4]
            refine uccFactor_mulVec_ket_fix hnd_o2 hnd_v2 hdisj_v2_o2.symm hne_v2.symm
              (Real.pi / 2) x ?_ ?_
            · intro h; have := h.1 η₂ (by simp); simp [hη₂] at this
            · intro h
              obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil occ2 hocc2
              have := h.1 i hi; simp [hInone i (by simp [I, hi])] at this
          have hU5_x : U5 *ᵥ (ket x).ofLp = (ket x).ofLp := by
            dsimp only [U5]
            refine uccFactor_mulVec_ket_fix hnd_o1 hnd_v1 hdisj_v1_o1.symm hne_v1.symm
              (Real.pi / 2) x ?_ ?_
            · intro h; have := h.1 η₁ (by simp); simp [hη₁] at this
            · intro h
              obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil occ1 hocc1
              have := h.1 i hi; simp [hInone i (by simp [I, hi])] at this
          -- On `A₃ᴴ |x⟩`, `U₄` excites `C₂, η₂ → I₂` (applying `A₂ᴴ`), then `U₅` excites
          -- `C₁, η₁ → I₁` (applying `A₁ᴴ`)!
          obtain ⟨d3, hd3⟩ := uccExcitation_mulVec_ket_exists_smul [η₁, η₂] [xOrb, zOrb] x
          let y3 := flipBits [η₁, η₂] [xOrb, zOrb] x
          have hy3_v2 : ∀ a ∈ ctrl2 ++ [η₂], y3 a = true := by
            intro a ha; simp only [List.mem_append, List.mem_singleton] at ha
            rcases ha with hc | rfl
            · have h1 : a ∉ [η₁, η₂] := fun hm ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl <;> exact @hdisj_tail a (by simp [hc]) (by simp)
              have h2 : a ∉ [xOrb, zOrb] := fun hm ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl <;> exact @hdisj_tail a (by simp [hc]) (by simp)
              simp [y3, flipBits, h1, h2, hOall a (by simp [O, hc])]
            · simp [y3, flipBits]
          have hy3_o2 : ∀ i ∈ occ2, y3 i = false := fun i hi ↦ by
            have h1 : i ∉ [η₁, η₂] := fun hm ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> exact @hdisj_tail i (by simp [hi]) (by simp)
            have h2 : i ∉ [xOrb, zOrb] := fun hm ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> exact @hdisj_tail i (by simp [hi]) (by simp)
            simp [y3, flipBits, h1, h2, hInone i (by simp [I, hi])]
          have hU4_y3 : U4 *ᵥ (ket y3).ofLp =
              uccExcitation occ2 (ctrl2 ++ [η₂]) *ᵥ (ket y3).ofLp := by
            dsimp only [U4]
            rw [uccFactor_mulVec_ket_excite hnd_o2 hnd_v2 hdisj_v2_o2.symm hne_v2.symm
              (Real.pi / 2) y3 hy3_v2 hy3_o2, Real.cos_pi_div_two, Real.sin_pi_div_two]
            simp
          obtain ⟨d2, hd2⟩ := uccExcitation_mulVec_ket_exists_smul occ2 (ctrl2 ++ [η₂]) y3
          let y2 := flipBits occ2 (ctrl2 ++ [η₂]) y3
          have hy2_v1 : ∀ a ∈ ctrl1 ++ [η₁], y2 a = true := by
            intro a ha; simp only [List.mem_append, List.mem_singleton] at ha
            rcases ha with hc | rfl
            · have h1 : a ∉ occ2 := fun hm ↦ @hdisj_c1 a (by simp [hm]) hc
              have h2 : a ∉ ctrl2 ++ [η₂] := by
                intro hm; simp only [List.mem_append, List.mem_singleton] at hm
                rcases hm with hm | rfl
                · exact @hdisj_c2 a (by simp [hc]) hm
                · exact @hdisj_tail a (by simp [hc]) (by simp)
              have h3 : a ∉ [η₁, η₂] := fun hm ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl <;> exact @hdisj_tail a (by simp [hc]) (by simp)
              have h4 : a ∉ [xOrb, zOrb] := fun hm ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl <;> exact @hdisj_tail a (by simp [hc]) (by simp)
              simp [y2, flipBits, h1, h2, y3, h3, h4, hOall a (by simp [O, hc])]
            · simp [y2, flipBits, hη₁_not_o2, hη₁_not_v2, y3]
          have hy2_o1 : ∀ i ∈ occ1, y2 i = false := fun i hi ↦ by
            have h1 : i ∉ occ2 := fun hm ↦ hdisj_o12 hi hm
            have h2 : i ∉ ctrl2 ++ [η₂] := by
              intro hm; simp only [List.mem_append, List.mem_singleton] at hm
              rcases hm with hm | rfl
              · exact @hdisj_c2 i (by simp [hi]) hm
              · exact hη₂_not_o1 hi
            have h3 : i ∉ [η₁, η₂] := fun hm ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> exact @hdisj_tail i (by simp [hi]) (by simp)
            have h4 : i ∉ [xOrb, zOrb] := fun hm ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> exact @hdisj_tail i (by simp [hi]) (by simp)
            simp [y2, flipBits, h1, h2, y3, h3, h4, hInone i (by simp [I, hi])]
          have hU5_y2 : U5 *ᵥ (ket y2).ofLp =
              uccExcitation occ1 (ctrl1 ++ [η₁]) *ᵥ (ket y2).ofLp := by
            dsimp only [U5]
            rw [uccFactor_mulVec_ket_excite hnd_o1 hnd_v1 hdisj_v1_o1.symm hne_v1.symm
              (Real.pi / 2) y2 hy2_v1 hy2_o1, Real.cos_pi_div_two, Real.sin_pi_div_two]
            simp
          -- Combine `U₅ * U₄ * A₃ᴴ |x⟩ = (A₃ A₂ A₁)ᴴ |x⟩ = (A_I^O)ᴴ |x⟩`!
          have hU54_A3d : U5 *ᵥ (U4 *ᵥ ((uccExcitation [xOrb, zOrb] [η₁, η₂])ᴴ *ᵥ (ket x).ofLp)) =
              (uccExcitation O I)ᴴ *ᵥ (ket x).ofLp := by
            have h1 : U4 *ᵥ ((uccExcitation [xOrb, zOrb] [η₁, η₂])ᴴ *ᵥ (ket x).ofLp) =
                (uccExcitation (ctrl2 ++ [η₂]) occ2)ᴴ *ᵥ
                  ((uccExcitation [xOrb, zOrb] [η₁, η₂])ᴴ *ᵥ (ket x).ofLp) := by
              rw [uccExcitation_conjTranspose, uccExcitation_conjTranspose, hd3,
                Matrix.mulVec_smul, Matrix.mulVec_smul, hU4_y3]
            have h2 : U5 *ᵥ (U4 *ᵥ ((uccExcitation [xOrb, zOrb] [η₁, η₂])ᴴ *ᵥ (ket x).ofLp)) =
                (uccExcitation (ctrl1 ++ [η₁]) occ1)ᴴ *ᵥ
                  ((uccExcitation (ctrl2 ++ [η₂]) occ2)ᴴ *ᵥ
                    ((uccExcitation [xOrb, zOrb] [η₁, η₂])ᴴ *ᵥ (ket x).ofLp)) := by
              rw [h1, uccExcitation_conjTranspose, uccExcitation_conjTranspose,
                uccExcitation_conjTranspose, hd3, Matrix.mulVec_smul, hd2, smul_smul,
                Matrix.mulVec_smul, Matrix.mulVec_smul, hU5_y2]
            rw [h2]
            have hchain_d : (uccExcitation (ctrl1 ++ [η₁]) occ1)ᴴ *
                (uccExcitation (ctrl2 ++ [η₂]) occ2)ᴴ *
                (uccExcitation [xOrb, zOrb] [η₁, η₂])ᴴ =
                emptyProj [η₁, η₂] * (uccExcitation O I)ᴴ := by
              have h := congrArg Matrix.conjTranspose (excitation_chain_mul hnd heven)
              simp only [Matrix.conjTranspose_mul, emptyProj_conjTranspose] at h
              simpa only [Matrix.mul_assoc] using h
            have hcommP : Commute (emptyProj [η₁, η₂]) (uccExcitation O I)ᴴ := by
              rw [uccExcitation_conjTranspose]
              refine emptyProj_commute_uccExcitation_of_disjoint ?_ ?_
              · intro a ha hb
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl <;>
                  exact @hdisj_tail a (List.mem_append_left _ (List.mem_append_left _ hb)) (by simp)
              · intro a ha hb
                simp only [O, List.mem_append, List.mem_singleton] at hb
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases hb with ((h | rfl) | h) | rfl
                · rcases ha with rfl | rfl <;> exact @hdisj_tail a (by simp [h]) (by simp)
                · rcases ha with rfl | rfl <;> exact @hdisj_xz_η a (by simp) (by simp)
                · rcases ha with rfl | rfl <;> exact @hdisj_tail a (by simp [h]) (by simp)
                · rcases ha with rfl | rfl <;> exact @hdisj_xz_η a (by simp) (by simp)
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hchain_d,
              hcommP.eq, ← Matrix.mulVec_mulVec, emptyProj_mulVec_ket]
            have hη : ∀ a ∈ [η₁, η₂], x a = false := by
              intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl <;> assumption
            simp [hη]
          rw [hM_x, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_smul, Matrix.mulVec_smul, hU4_x, hU5_x, hU54_A3d,
            uccFactor_mulVec_ket_deexcite hnd_O hnd_o12 hdisj_O_I hne_OI θ x hOall hInone]
        · -- Subcase 4b-ii: `O = true`, `∃ i ∈ I, x i = true`. Handled by `hM_high`!
          rw [hM_high hOall hInone]
          have hLHS : U5 *ᵥ (U4 *ᵥ (ket x).ofLp) = (ket x).ofLp := by
            nth_rw 1 [← hU2_fix, ← hU1_fix]; exact hU54_cancel _
          have hRHS : uccFactor θ O I *ᵥ (ket x).ofLp = (ket x).ofLp := by
            refine uccFactor_mulVec_ket_fix hnd_O hnd_o12 hdisj_O_I hne_OI θ x ?_ ?_
            · intro h; exact hE1 ⟨fun i hi ↦ h.1 i (by simp [hi]),
                fun c hc ↦ h.2 c (by simp [hc])⟩
            · intro h; exact hInone h.2
          rw [hLHS, hRHS]
      · -- Subcase 4a: Some `o ∈ O` is `false`. Both `M` and `uccFactor θ O I` fix `|x⟩`!
        have hM_x : M *ᵥ (ket x).ofLp = (ket x).ofLp := by
          by_cases hc : ∀ c ∈ ctrl1 ++ ctrl2, x c = true
          · refine hM_fix x (Or.inr ?_)
            refine uccFactor_mulVec_ket_fix hnd_xz hnd_η hdisj_xz_η hne_xz θ x ?_ ?_
            · intro h; have := h.1 η₁ (by simp); simp [hη₁] at this
            · intro h
              apply hOall
              intro o ho; simp only [O, List.mem_append, List.mem_singleton] at ho
              rcases ho with ((h1 | rfl) | h2) | rfl
              · exact hc o (by simp [h1])
              · exact h.1 o (by simp)
              · exact hc o (by simp [h2])
              · exact h.1 o (by simp)
          · exact hM_fix x (Or.inl hc)
        rw [hM_x]
        have hLHS : U5 *ᵥ (U4 *ᵥ (ket x).ofLp) = (ket x).ofLp := by
          nth_rw 1 [← hU2_fix, ← hU1_fix]; exact hU54_cancel _
        have hRHS : uccFactor θ O I *ᵥ (ket x).ofLp = (ket x).ofLp := by
          refine uccFactor_mulVec_ket_fix hnd_O hnd_o12 hdisj_O_I hne_OI θ x ?_ ?_
          · intro h; exact hE1 ⟨fun i hi ↦ h.1 i (by simp [hi]),
              fun c hc ↦ h.2 c (by simp [hc])⟩
          · intro h; exact hOall h.1
        rw [hLHS, hRHS]

/-- **Master High-Rank UCC Decomposition Theorem (Section III.A–B, `main.tex:381-620`)**:
For any `(p, q)`-split of pairwise distinct orbitals with `occ1 ≠ []`, `occ2 ≠ []`, and
`Even (occ2.length + ctrl2.length + 1)` (in particular `ctrl2.length + 1 = occ2.length`),
the 5-step ancilla-assisted operator `decomposedUccOp` agrees identically with the target
high-rank UCC factor `uccFactor θ (ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb]) (occ1 ++ occ2)` on every
ancilla-zero computational basis state `|x⟩` satisfying
`(∀ o ∈ O, x o = true) → (∀ i ∈ I, x i = false)`. -/
theorem decomposedUccOp_mulVec_ket_eq {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {xOrb zOrb η₁ η₂ : Fin N}
    (hnd : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2 ++ [xOrb, zOrb, η₁, η₂]).Nodup)
    (hocc1 : occ1 ≠ []) (hocc2 : occ2 ≠ [])
    (heven : Even (occ2.length + ctrl2.length + 1)) (θ : ℝ)
    (x : Fin N → Bool) (hη₁ : x η₁ = false) (hη₂ : x η₂ = false)
    (hvalid : (∀ o ∈ ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb], x o = true) →
      ∀ i ∈ occ1 ++ occ2, x i = false) :
    decomposedUccOp occ1 occ2 ctrl1 ctrl2 xOrb zOrb η₁ η₂ θ *ᵥ (ket x).ofLp =
      uccFactor θ (ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb]) (occ1 ++ occ2) *ᵥ (ket x).ofLp := by
  obtain ⟨hd1, hd2, _, _⟩ := nodup_extract_disj hnd
  have hcomm := occProj_commute_uccFactor_of_disjoint hd1 hd2 θ
  refine fiveStep_mulVec_ket_core hnd hocc1 hocc2 heven θ
    (controlledMatrix (ctrl1 ++ ctrl2) (uccFactor θ [xOrb, zOrb] [η₁, η₂]))
    (fun z hc _ ↦ by
      rw [controlledMatrix_mulVec_ket hcomm z, ite_eq_left_of_eq_true _ _ (eq_true hc)])
    (fun z hz ↦ by
      rw [controlledMatrix_mulVec_ket hcomm z]
      rcases hz with hnot | hfix
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      · split_ifs <;> [exact hfix; rfl])
    x hη₁ hη₂ (fun hO hnotI ↦ (hnotI (hvalid hO)).elim)

/-- **Linearity Extension on Arbitrary Superpositions (`main.tex:390, 451`)**:
`decomposedUccOp` equals the target high-rank UCC factor on EVERY quantum state `ψ` supported on
ancilla-zero basis states satisfying the valid-subspace condition. -/
theorem decomposedUccOp_mulVec_eq_on_subspace {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {xOrb zOrb η₁ η₂ : Fin N}
    (hnd : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2 ++ [xOrb, zOrb, η₁, η₂]).Nodup)
    (hocc1 : occ1 ≠ []) (hocc2 : occ2 ≠ [])
    (heven : Even (occ2.length + ctrl2.length + 1)) (θ : ℝ)
    (ψ : (Fin N → Bool) → ℂ)
    (hsupp : ∀ x : Fin N → Bool, ψ x ≠ 0 →
      x η₁ = false ∧ x η₂ = false ∧
      ((∀ o ∈ ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb], x o = true) →
        ∀ i ∈ occ1 ++ occ2, x i = false)) :
    decomposedUccOp occ1 occ2 ctrl1 ctrl2 xOrb zOrb η₁ η₂ θ *ᵥ ψ =
      uccFactor θ (ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb]) (occ1 ++ occ2) *ᵥ ψ := by
  have hdecomp : ψ = ∑ x : Fin N → Bool, ψ x • (ket x).ofLp := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [Ne.symm hxy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : ψ x = 0
  · simp [hx]
  · obtain ⟨h1, h2, h3⟩ := hsupp x hx
    rw [decomposedUccOp_mulVec_ket_eq hnd hocc1 hocc2 heven θ x h1 h2 h3]

/-- **Unconditional Exactness on the `(p + q)`-Electron Fock Sector (`main.tex:384-390`)**:
For any particle-conserving `(p, q)`-split (`ctrl1.length + 1 = occ1.length`,
`ctrl2.length + 1 = occ2.length`), `decomposedUccOp` agrees unconditionally with the target
high-rank UCC factor on EVERY ancilla-zero computational basis state `|x⟩` of particle number
`≤ occ1.length + occ2.length` (in particular every `(p + q)`-electron state). -/
theorem decomposedUccOp_eq_on_particleSector {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {xOrb zOrb η₁ η₂ : Fin N}
    (hnd : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2 ++ [xOrb, zOrb, η₁, η₂]).Nodup)
    (hlen1 : ctrl1.length + 1 = occ1.length) (hlen2 : ctrl2.length + 1 = occ2.length)
    (θ : ℝ) (x : Fin N → Bool) (hη₁ : x η₁ = false) (hη₂ : x η₂ = false)
    (hcard : (Finset.univ.filter fun m : Fin N ↦ x m = true).card ≤
      occ1.length + occ2.length) :
    decomposedUccOp occ1 occ2 ctrl1 ctrl2 xOrb zOrb η₁ η₂ θ *ᵥ (ket x).ofLp =
      uccFactor θ (ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb]) (occ1 ++ occ2) *ᵥ (ket x).ofLp := by
  have hocc1 : occ1 ≠ [] := by intro h; rw [h] at hlen1; simp at hlen1
  have hocc2 : occ2 ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2
  have heven : Even (occ2.length + ctrl2.length + 1) := ⟨occ2.length, by omega⟩
  refine decomposedUccOp_mulVec_ket_eq hnd hocc1 hocc2 heven θ x hη₁ hη₂ ?_
  intro hO i hi
  let O := ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb]
  let S := Finset.univ.filter fun m : Fin N ↦ x m = true
  obtain ⟨hnd_O, hdisj_O_I⟩ := nodup_target_virts_and_disj hnd
  have hsub : O.toFinset ⊆ S := by
    intro o ho
    rw [List.mem_toFinset] at ho
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO o ho⟩
  have hOcard : O.toFinset.card = occ1.length + occ2.length := by
    rw [List.toFinset_card_of_nodup hnd_O]
    simp only [List.length_append, List.length_singleton]
    omega
  have hScard : S.card ≤ O.toFinset.card := by
    rw [hOcard]; exact hcard
  have hSeq : O.toFinset = S := Finset.eq_of_subset_of_card_le hsub hScard
  have hi_not_O : i ∉ O := fun hmem ↦ hdisj_O_I hmem hi
  have hi_not_S : i ∉ S := by
    rw [← hSeq, List.mem_toFinset]
    exact hi_not_O
  cases hxi : x i
  · rfl
  · exact (hi_not_S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩)).elim

/-- **Full-Fock-Space Repaired Decomposition Theorem**:
Adding 0-controls on `occ1 ++ occ2` to Step 3 (`repairedDecomposedUccOp`) makes the 5-step
decomposition exact on EVERY ancilla-zero computational basis state `|x⟩` of ARBITRARY particle
number (no `(∀ o ∈ O, x o = true) → (∀ i ∈ I, x i = false)` hypothesis needed). -/
theorem repairedDecomposedUccOp_mulVec_ket_eq {N : ℕ} {occ1 occ2 ctrl1 ctrl2 : List (Fin N)}
    {xOrb zOrb η₁ η₂ : Fin N}
    (hnd : (occ1 ++ occ2 ++ ctrl1 ++ ctrl2 ++ [xOrb, zOrb, η₁, η₂]).Nodup)
    (hocc1 : occ1 ≠ []) (hocc2 : occ2 ≠ [])
    (heven : Even (occ2.length + ctrl2.length + 1)) (θ : ℝ)
    (x : Fin N → Bool) (hη₁ : x η₁ = false) (hη₂ : x η₂ = false) :
    repairedDecomposedUccOp occ1 occ2 ctrl1 ctrl2 xOrb zOrb η₁ η₂ θ *ᵥ (ket x).ofLp =
      uccFactor θ (ctrl1 ++ [xOrb] ++ ctrl2 ++ [zOrb]) (occ1 ++ occ2) *ᵥ (ket x).ofLp := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := nodup_extract_disj hnd
  have hc1 := occProj_commute_uccFactor_of_disjoint hd1 hd2 θ
  have hc0 := emptyProj_commute_uccFactor_of_disjoint hd3 hd4 θ
  refine fiveStep_mulVec_ket_core hnd hocc1 hocc2 heven θ
    (controlledZeroOneMatrix (ctrl1 ++ ctrl2) (occ1 ++ occ2)
      (uccFactor θ [xOrb, zOrb] [η₁, η₂]))
    (fun z h1 h0 ↦ by
      rw [controlledZeroOneMatrix_mulVec_ket hc1 hc0 z,
        ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h0⟩)])
    (fun z hz ↦ by
      rw [controlledZeroOneMatrix_mulVec_ket hc1 hc0 z]
      rcases hz with hnot | hfix
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hnot h.1)]
      · split_ifs <;> [exact hfix; rfl])
    x hη₁ hη₂ (fun _ hnotI ↦ by
      rw [controlledZeroOneMatrix_mulVec_ket hc1 hc0 x,
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hnotI h.2)])

end Papers.arxiv_2111_02589
