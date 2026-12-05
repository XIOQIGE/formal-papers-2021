module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Takeuchi, Yasuhiro Takahashi, Tomoyuki
   Morimae, Seiichiro Tani, "Divide-and-conquer verification method for noisy intermediate-scale
   quantum computation", arXiv:2109.14928, https://arxiv.org/abs/2109.14928, DOI:
   https://doi.org/10.22331/q-2022-07-07-758. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2109_14928.SparseState
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Division with Respect to Space and Appendix A

Formalizes Section III.B (`\label{IIIB}`, Eqs. `(\ref{Vi})`, `(\ref{Wi})`, `(\ref{decom})`,
`(\ref{stabi})`, and `(\ref{cross})`) and Appendix A (`\label{A}`, Eq. `(\ref{appa1})`) of
Takeuchi, Takahashi, Morimae, and Tani, *Divide-and-conquer verification method for noisy
intermediate-scale quantum computation* (`arXiv:2109.14928`).

## Main definitions

* `partitionWireEquiv`, `partitionBasisEquiv`, `reindexedMatrix`, `reindexedUnitary`:
  bipartite relabeling of an `n`-qubit register along any subset `A : Finset (Fin n)`.
* `kronUnitary`, `crossCZ`, `BipartiteCZDecomp`, `BipartiteCZDecomp.unitary`:
  alternating `m`-qubit / `(n-m)`-qubit / cross-`CZ` decomposition (`main.tex:210-216`).
* `BipartiteCZDecomp.decompV`, `BipartiteCZDecomp.decompW`, `BipartiteCZDecomp.decompQ`:
  Bravyi–Smith–Smolin local unitaries `V_i`, `W_j`, and `Q_{i,j} = V_i† ⊗ W_j†`
  (Eqs. `(\ref{Vi})`, `(\ref{Wi})`).
* `BipartiteCZDecomp.crossTerm`: the cross term `q(i, j, i', j', k)` (Eq. `(\ref{cross})`).
* `controlledUnitary`, `circuitLeftU`, `circuitRightV`, `circuitAB`, `alphaSign`,
  `alphaObservable`: the `(n+1)`-qubit estimation circuit of Fig. 4(a)–(b) and Appendix A/B.

## Main results

* `exists_bipartiteCZDecomp_of_isOver`: every circuit over `{single-qubit gates, CZ}` admits a
  `BipartiteCZDecomp` with `D = CUT(A:Aᶜ)` cross-`CZ` gates.
* `crossCZ_eq_sum_kronecker`: Bravyi–Smith–Smolin decomposition of `CZ` (`main.tex:220`).
* `BipartiteCZDecomp.unitary_eq_sum_kronecker`: Eq. `(\ref{decom})`.
* `BipartiteCZDecomp.stabilizer_eq_sum_cross`: Eq. `(\ref{stabi})`.
* `BipartiteCZDecomp.avg_crossTerm_eq`, `BipartiteCZDecomp.abs_crossTerm_le_one`:
  expectation and `[-1, 1]` bound for `q(i, j, i', j', k)`.
* `expect_alpha_pureState`, `trace_alphaObservable_circuitAB`: Appendix A (Eqs. `(\ref{appa1})`
  and `(\ref{B1})`), proving `E[α | |0⟩⟨0| ⊗ ρ] = q(i, j, i', j', k)`.
-/

public section

namespace Papers.arxiv_2109_14928

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Unitary Kronecker products and basis relabeling -/

/-- Kronecker product of two unitary matrices. -/
noncomputable def kronUnitary {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (U : unitaryGroup ι₁ ℂ) (V : unitaryGroup ι₂ ℂ) : unitaryGroup (ι₁ × ι₂) ℂ :=
  ⟨U.val ⊗ₖ V.val, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : U.val * U.valᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    have hV : V.val * V.valᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
    rw [star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hU, hV, Matrix.one_kronecker_one]⟩

@[simp]
theorem kronUnitary_val {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (U : unitaryGroup ι₁ ℂ) (V : unitaryGroup ι₂ ℂ) :
    (kronUnitary U V).val = U.val ⊗ₖ V.val := by
  unfold kronUnitary
  rfl

theorem kronUnitary_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (U₁ U₂ : unitaryGroup ι₁ ℂ) (V₁ V₂ : unitaryGroup ι₂ ℂ) :
    kronUnitary (U₁ * U₂) (V₁ * V₂) = kronUnitary U₁ V₁ * kronUnitary U₂ V₂ := by
  apply Subtype.ext
  change (U₁.val * U₂.val) ⊗ₖ (V₁.val * V₂.val) = (U₁.val ⊗ₖ V₁.val) * (U₂.val ⊗ₖ V₂.val)
  rw [Matrix.mul_kronecker_mul]

@[simp]
theorem kronUnitary_one {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] :
    kronUnitary (1 : unitaryGroup ι₁ ℂ) (1 : unitaryGroup ι₂ ℂ) = 1 := by
  apply Subtype.ext
  change (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) = 1
  exact Matrix.one_kronecker_one

@[simp]
theorem star_kronUnitary {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (U : unitaryGroup ι₁ ℂ) (V : unitaryGroup ι₂ ℂ) :
    star (kronUnitary U V) = kronUnitary (star U) (star V) := by
  apply Subtype.ext
  change (U.val ⊗ₖ V.val)ᴴ = U.valᴴ ⊗ₖ V.valᴴ
  exact Matrix.conjTranspose_kronecker U.val V.val

/-- Reindexing a square matrix along a bijection `e : ι ≃ κ`. -/
def reindexedMatrix {ι κ : Type*} (e : ι ≃ κ) (M : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  M.submatrix e.symm e.symm

@[simp]
theorem reindexedMatrix_apply {ι κ : Type*} (e : ι ≃ κ) (M : Matrix ι ι ℂ) (a b : κ) :
    reindexedMatrix e M a b = M (e.symm a) (e.symm b) := by
  unfold reindexedMatrix
  rfl

theorem reindexedMatrix_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    reindexedMatrix e (A * B) = reindexedMatrix e A * reindexedMatrix e B := by
  ext a b
  simp only [reindexedMatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp (fun x ↦ A (e.symm a) x * B x (e.symm b))).symm

theorem reindexedMatrix_one {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexedMatrix e (1 : Matrix ι ι ℂ) = 1 := by
  ext a b
  simp [reindexedMatrix_apply, Matrix.one_apply]

theorem reindexedMatrix_conjTranspose {ι κ : Type*} (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    reindexedMatrix e Mᴴ = (reindexedMatrix e M)ᴴ := by
  ext a b
  simp [reindexedMatrix_apply, Matrix.conjTranspose_apply]

theorem trace_reindexedMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    (reindexedMatrix e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, reindexedMatrix_apply]
  exact e.symm.sum_comp (fun x ↦ M x x)

theorem isDensityMatrix_reindexedMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (reindexedMatrix e ρ) := by
  refine ⟨?_, ?_⟩
  · exact hρ.posSemidef.submatrix e.symm
  · rw [trace_reindexedMatrix, hρ.trace_eq_one]

/-- Reindexing a unitary matrix along a bijection `e : ι ≃ κ`. -/
noncomputable def reindexedUnitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (U : unitaryGroup ι ℂ) : unitaryGroup κ ℂ :=
  ⟨reindexedMatrix e U.val, by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [star_eq_conjTranspose, ← reindexedMatrix_conjTranspose, ← reindexedMatrix_mul]
    have hU : U.val * U.valᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    rw [hU, reindexedMatrix_one]⟩

@[simp]
theorem reindexedUnitary_val {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (U : unitaryGroup ι ℂ) :
    (reindexedUnitary e U).val = reindexedMatrix e U.val := by
  unfold reindexedUnitary
  rfl

theorem reindexedUnitary_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (U V : unitaryGroup ι ℂ) :
    reindexedUnitary e (U * V) = reindexedUnitary e U * reindexedUnitary e V := by
  apply Subtype.ext
  exact reindexedMatrix_mul e U.val V.val

@[simp]
theorem reindexedUnitary_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    reindexedUnitary e (1 : unitaryGroup ι ℂ) = 1 := by
  apply Subtype.ext
  exact reindexedMatrix_one e

/-- Bijection `Fin A.card ⊕ Fin Aᶜ.card ≃ Fin n` relabeling the qubits in `A` to `Fin A.card`
and the qubits in `Aᶜ` to `Fin Aᶜ.card`. -/
noncomputable def partitionWireEquiv {n : ℕ} (A : Finset (Fin n)) :
    Fin A.card ⊕ Fin Aᶜ.card ≃ Fin n :=
  ((A.equivFin.symm.sumCongr Aᶜ.equivFin.symm).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ ↦ mem_compl))).trans
    (Equiv.sumCompl (· ∈ A))

theorem partitionWireEquiv_inl_mem {n : ℕ} (A : Finset (Fin n)) (i : Fin A.card) :
    partitionWireEquiv A (.inl i) ∈ A :=
  (A.equivFin.symm i).2

theorem partitionWireEquiv_inr_not_mem {n : ℕ} (A : Finset (Fin n)) (j : Fin Aᶜ.card) :
    partitionWireEquiv A (.inr j) ∉ A :=
  mem_compl.mp (Aᶜ.equivFin.symm j).2

/-- Computational-basis bijection `(Fin n → Bool) ≃ (Fin A.card → Bool) × (Fin Aᶜ.card → Bool)`
induced by `partitionWireEquiv A`. -/
noncomputable def partitionBasisEquiv {n : ℕ} (A : Finset (Fin n)) :
    (Fin n → Bool) ≃ (Fin A.card → Bool) × (Fin Aᶜ.card → Bool) :=
  (Equiv.arrowCongr (partitionWireEquiv A).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin A.card) (Fin Aᶜ.card) Bool)

theorem partitionBasisEquiv_apply_fst {n : ℕ} (A : Finset (Fin n)) (x : Fin n → Bool)
    (i : Fin A.card) :
    (partitionBasisEquiv A x).1 i = x (partitionWireEquiv A (.inl i)) := by
  unfold partitionBasisEquiv
  simp

theorem partitionBasisEquiv_apply_snd {n : ℕ} (A : Finset (Fin n)) (x : Fin n → Bool)
    (j : Fin Aᶜ.card) :
    (partitionBasisEquiv A x).2 j = x (partitionWireEquiv A (.inr j)) := by
  unfold partitionBasisEquiv
  simp

theorem bitDotSign_partitionBasisEquiv {n : ℕ} (A : Finset (Fin n)) (k x : Fin n → Bool) :
    bitDotSign k x =
      bitDotSign (partitionBasisEquiv A k).1 (partitionBasisEquiv A x).1 *
        bitDotSign (partitionBasisEquiv A k).2 (partitionBasisEquiv A x).2 := by
  rw [bitDotSign_eq_prod, bitDotSign_eq_prod, bitDotSign_eq_prod]
  rw [← (partitionWireEquiv A).prod_comp (fun q ↦ if k q && x q then (-1 : ℝ) else 1)]
  rw [Fintype.prod_sum_type]
  congr 1

/-- Under `partitionBasisEquiv A`, the Pauli-`Z` product `∏_i Z_i^{k_i}` factors as a Kronecker
product of Pauli-`Z` products on `A` and `Aᶜ`. -/
theorem reindexedMatrix_pauliZProd {n : ℕ} (A : Finset (Fin n)) (k : Fin n → Bool) :
    reindexedMatrix (partitionBasisEquiv A) (pauliZProd k : Matrix _ _ ℂ) =
      (pauliZProd (partitionBasisEquiv A k).1 : Matrix _ _ ℂ) ⊗ₖ
        (pauliZProd (partitionBasisEquiv A k).2 : Matrix _ _ ℂ) := by
  ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  simp only [reindexedMatrix_apply, pauliZProd_apply, kroneckerMap_apply]
  have heq : (partitionBasisEquiv A).symm (y₁, y₂) = (partitionBasisEquiv A).symm (x₁, x₂) ↔
      y₁ = x₁ ∧ y₂ = x₂ := by
    rw [(partitionBasisEquiv A).symm.injective.eq_iff, Prod.mk.injEq]
  by_cases h : y₁ = x₁ ∧ y₂ = x₂
  · rcases h with ⟨rfl, rfl⟩
    simp only [↓reduceIte]
    have hdot := bitDotSign_partitionBasisEquiv A k ((partitionBasisEquiv A).symm (y₁, y₂))
    rw [Equiv.apply_symm_apply] at hdot
    exact_mod_cast hdot
  · have hne : (partitionBasisEquiv A).symm (y₁, y₂) ≠ (partitionBasisEquiv A).symm (x₁, x₂) :=
      fun hEq ↦ h (heq.mp hEq)
    simp only [hne, ↓reduceIte]
    by_cases h1 : y₁ = x₁
    · have h2 : y₂ ≠ x₂ := fun h2 ↦ h ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-- For a reindexed unitary `U_part = reindexedUnitary (partitionBasisEquiv A) U` and state
`ρ_part = reindexedMatrix (partitionBasisEquiv A) ρ`, the trace `Tr(ρ s_k)` is preserved. -/
theorem trace_mul_genStabilizerProd_eq_reindexed {n : ℕ} (A : Finset (Fin n))
    (U : unitaryGroup (Fin n → Bool) ℂ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (k : Fin n → Bool) :
    (ρ * (genStabilizerProd U k : Matrix _ _ ℂ)).trace =
      (reindexedMatrix (partitionBasisEquiv A) ρ *
        ((reindexedUnitary (partitionBasisEquiv A) U).val *
          ((pauliZProd (partitionBasisEquiv A k).1 : Matrix _ _ ℂ) ⊗ₖ
            (pauliZProd (partitionBasisEquiv A k).2 : Matrix _ _ ℂ)) *
          (reindexedUnitary (partitionBasisEquiv A) U).valᴴ)).trace := by
  rw [← reindexedMatrix_pauliZProd A k]
  rw [← trace_reindexedMatrix (partitionBasisEquiv A)]
  congr 1
  rw [genStabilizerProd_val]
  simp only [reindexedMatrix_mul, reindexedMatrix_conjTranspose, reindexedUnitary_val]

/-! ### Section III.B: Alternating cross-`CZ` decomposition -/

/-- A `CZ` gate acting across qubit `c : Fin m` of the first register and qubit `t : Fin r`
of the second register (`main.tex:216`). -/
noncomputable def crossCZ {m r : ℕ} (c : Fin m) (t : Fin r) :
    unitaryGroup ((Fin m → Bool) × (Fin r → Bool)) ℂ :=
  ⟨Matrix.diagonal (fun x ↦ if x.1 c && x.2 t then (-1 : ℂ) else 1), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h : y = x
    · subst h
      simp only [↓reduceIte, Pi.star_apply]
      cases y.1 c <;> cases y.2 t <;> simp
    · simp [h]⟩

theorem crossCZ_apply {m r : ℕ} (c : Fin m) (t : Fin r)
    (y x : (Fin m → Bool) × (Fin r → Bool)) :
    (crossCZ c t : Matrix _ _ ℂ) y x =
      if y = x then (if x.1 c && x.2 t then -1 else 1) else 0 := by
  simp only [crossCZ, Matrix.diagonal_apply]
  by_cases h : y = x <;> simp [h]

/-- Alternating bipartite decomposition of a circuit with `D` cross-`CZ` gates
(`main.tex:210-216`):
`U = (v^{(D+1)} ⊗ w^{(D+1)}) CZ_{c_D, t_D} (v^{(D)} ⊗ w^{(D)}) ⋯ (v^{(1)} ⊗ w^{(1)})`. -/
structure BipartiteCZDecomp (m r D : ℕ) where
  /-- The `m`-qubit local unitary layers `v^{(1)}, …, v^{(D+1)}`. -/
  v : Fin (D + 1) → unitaryGroup (Fin m → Bool) ℂ
  /-- The `r`-qubit local unitary layers `w^{(1)}, …, w^{(D+1)}`. -/
  w : Fin (D + 1) → unitaryGroup (Fin r → Bool) ℂ
  /-- Control qubit indices `c_1, …, c_D ∈ Fin m` of the cross-`CZ` gates. -/
  c : Fin D → Fin m
  /-- Target qubit indices `t_1, …, t_D ∈ Fin r` of the cross-`CZ` gates. -/
  t : Fin D → Fin r

namespace BipartiteCZDecomp

/-- Drop the final cross-`CZ` gate and final local layer from a `BipartiteCZDecomp m r (D + 1)`. -/
@[expose] def init {m r D : ℕ} (d : BipartiteCZDecomp m r (D + 1)) : BipartiteCZDecomp m r D where
  v k := d.v k.castSucc
  w k := d.w k.castSucc
  c k := d.c k.castSucc
  t k := d.t k.castSucc

/-- The `(m + r)`-qubit unitary represented by a `BipartiteCZDecomp m r D` (`main.tex:210-212`). -/
noncomputable def unitary {m r : ℕ} :
    {D : ℕ} → BipartiteCZDecomp m r D → unitaryGroup ((Fin m → Bool) × (Fin r → Bool)) ℂ
  | 0, d => kronUnitary (d.v 0) (d.w 0)
  | D + 1, d =>
    kronUnitary (d.v (Fin.last (D + 1))) (d.w (Fin.last (D + 1))) *
      crossCZ (d.c (Fin.last D)) (d.t (Fin.last D)) *
      d.init.unitary

theorem unitary_zero {m r : ℕ} (d : BipartiteCZDecomp m r 0) :
    d.unitary = kronUnitary (d.v 0) (d.w 0) := by unfold unitary; rfl

theorem unitary_succ {m r D : ℕ} (d : BipartiteCZDecomp m r (D + 1)) :
    d.unitary = kronUnitary (d.v (Fin.last (D + 1))) (d.w (Fin.last (D + 1))) *
      crossCZ (d.c (Fin.last D)) (d.t (Fin.last D)) * d.init.unitary := by conv_lhs => rw [unitary]

/-- Multiply the last left-register local layer on the left by `U₁`. -/
noncomputable def mulLastLeft {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (U₁ : unitaryGroup (Fin m → Bool) ℂ) : BipartiteCZDecomp m r D where
  v k := if k = Fin.last D then U₁ * d.v k else d.v k
  w := d.w
  c := d.c
  t := d.t

theorem unitary_mulLastLeft {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (U₁ : unitaryGroup (Fin m → Bool) ℂ) :
    (d.mulLastLeft U₁).unitary = kronUnitary U₁ 1 * d.unitary := by
  cases D with
  | zero =>
    rw [unitary, unitary, ← kronUnitary_mul, one_mul]
    simp [mulLastLeft]
  | succ D =>
    have hinit : (d.mulLastLeft U₁).init = d.init := by
      cases d
      simp only [init, mulLastLeft, BipartiteCZDecomp.mk.injEq, and_true]
      funext k
      simp [Fin.castSucc_ne_last]
    rw [unitary, unitary, hinit]
    have hv : (d.mulLastLeft U₁).v (Fin.last (D + 1)) = U₁ * d.v (Fin.last (D + 1)) := by
      simp [mulLastLeft]
    have hw : (d.mulLastLeft U₁).w = d.w := rfl
    have hc : (d.mulLastLeft U₁).c = d.c := rfl
    have ht : (d.mulLastLeft U₁).t = d.t := rfl
    rw [hv, hw, hc, ht, ← mul_assoc, ← mul_assoc, ← kronUnitary_mul, one_mul]

/-- Multiply the last right-register local layer on the left by `U₂`. -/
noncomputable def mulLastRight {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (U₂ : unitaryGroup (Fin r → Bool) ℂ) : BipartiteCZDecomp m r D where
  v := d.v
  w k := if k = Fin.last D then U₂ * d.w k else d.w k
  c := d.c
  t := d.t

theorem unitary_mulLastRight {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (U₂ : unitaryGroup (Fin r → Bool) ℂ) :
    (d.mulLastRight U₂).unitary = kronUnitary 1 U₂ * d.unitary := by
  cases D with
  | zero =>
    rw [unitary, unitary, ← kronUnitary_mul, one_mul]
    simp [mulLastRight]
  | succ D =>
    have hinit : (d.mulLastRight U₂).init = d.init := by
      cases d
      simp only [init, mulLastRight, BipartiteCZDecomp.mk.injEq, true_and, and_true]
      funext k
      simp [Fin.castSucc_ne_last]
    rw [unitary, unitary, hinit]
    have hv : (d.mulLastRight U₂).v = d.v := rfl
    have hw : (d.mulLastRight U₂).w (Fin.last (D + 1)) = U₂ * d.w (Fin.last (D + 1)) := by
      simp [mulLastRight]
    have hc : (d.mulLastRight U₂).c = d.c := rfl
    have ht : (d.mulLastRight U₂).t = d.t := rfl
    rw [hv, hw, hc, ht, ← mul_assoc, ← mul_assoc, ← kronUnitary_mul, one_mul]

/-- Append one cross-`CZ` gate followed by an identity local layer. -/
noncomputable def snocCrossCZ {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (c₀ : Fin m) (t₀ : Fin r) : BipartiteCZDecomp m r (D + 1) where
  v := Fin.snoc d.v 1
  w := Fin.snoc d.w 1
  c := Fin.snoc d.c c₀
  t := Fin.snoc d.t t₀

theorem unitary_snocCrossCZ {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (c₀ : Fin m) (t₀ : Fin r) :
    (d.snocCrossCZ c₀ t₀).unitary = crossCZ c₀ t₀ * d.unitary := by
  have hinit : (d.snocCrossCZ c₀ t₀).init = d := by
    cases d
    simp only [init, snocCrossCZ, BipartiteCZDecomp.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k <;> simp [Fin.snoc_castSucc]
  rw [unitary, hinit]
  simp [snocCrossCZ]

end BipartiteCZDecomp

/-- A placed gate whose wires all lie inside `A` factors as `U₁ ⊗ I` under
`partitionBasisEquiv A`. -/
private theorem reindexed_placedGate_left {n : ℕ} (A : Finset (Fin n)) (g : PlacedGate n)
    (hA : ∀ i : Fin g.arity, g.wires i ∈ A) :
    ∃ U₁ : unitaryGroup (Fin A.card → Bool) ℂ,
      reindexedUnitary (partitionBasisEquiv A) g.matrix = kronUnitary U₁ 1 := by
  let w₁ : Fin g.arity ↪ Fin A.card :=
    ⟨fun i ↦ A.equivFin ⟨g.wires i, hA i⟩, fun i j h ↦
      g.wires.injective (congrArg Subtype.val (A.equivFin.injective h))⟩
  refine ⟨place w₁ g.gate, ?_⟩
  apply Subtype.ext
  ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  simp only [reindexedUnitary_val, reindexedMatrix_apply, PlacedGate.matrix_apply,
    kronUnitary_val, kroneckerMap_apply, place_apply]
  have hw_eq : ∀ i : Fin g.arity, partitionWireEquiv A (.inl (w₁ i)) = g.wires i := by
    intro i
    change (A.equivFin.symm (A.equivFin ⟨g.wires i, hA i⟩)).1 = g.wires i
    simp
  have hcomp_y : ((partitionBasisEquiv A).symm (y₁, y₂)) ∘ g.wires = y₁ ∘ w₁ := by
    funext i
    have h1 := partitionBasisEquiv_apply_fst A ((partitionBasisEquiv A).symm (y₁, y₂)) (w₁ i)
    rw [Equiv.apply_symm_apply] at h1
    simpa [Function.comp_apply, hw_eq i] using h1.symm
  have hcomp_x : ((partitionBasisEquiv A).symm (x₁, x₂)) ∘ g.wires = x₁ ∘ w₁ := by
    funext i
    have h1 := partitionBasisEquiv_apply_fst A ((partitionBasisEquiv A).symm (x₁, x₂)) (w₁ i)
    rw [Equiv.apply_symm_apply] at h1
    simpa [Function.comp_apply, hw_eq i] using h1.symm
  have hcond :
      (∀ j : Fin n, (¬∃ i, g.wires i = j) →
        (partitionBasisEquiv A).symm (y₁, y₂) j = (partitionBasisEquiv A).symm (x₁, x₂) j) ↔
      (∀ q : Fin A.card, (¬∃ i, w₁ i = q) → y₁ q = x₁ q) ∧ y₂ = x₂ := by
    constructor
    · intro hall
      refine ⟨fun q hq ↦ ?_, funext fun q ↦ ?_⟩
      · have hnot : ¬∃ i, g.wires i = partitionWireEquiv A (.inl q) := by
          rintro ⟨i, hi⟩
          apply hq
          refine ⟨i, ?_⟩
          have hsum := (partitionWireEquiv A).injective ((hw_eq i).trans hi)
          exact Sum.inl.inj hsum
        have hEq := hall (partitionWireEquiv A (.inl q)) hnot
        have hy := partitionBasisEquiv_apply_fst A ((partitionBasisEquiv A).symm (y₁, y₂)) q
        have hx := partitionBasisEquiv_apply_fst A ((partitionBasisEquiv A).symm (x₁, x₂)) q
        rw [Equiv.apply_symm_apply] at hy hx
        exact hy.trans (hEq.trans hx.symm)
      · have hnot : ¬∃ i, g.wires i = partitionWireEquiv A (.inr q) := by
          rintro ⟨i, hi⟩
          exact partitionWireEquiv_inr_not_mem A q (hi ▸ hA i)
        have hEq := hall (partitionWireEquiv A (.inr q)) hnot
        have hy := partitionBasisEquiv_apply_snd A ((partitionBasisEquiv A).symm (y₁, y₂)) q
        have hx := partitionBasisEquiv_apply_snd A ((partitionBasisEquiv A).symm (x₁, x₂)) q
        rw [Equiv.apply_symm_apply] at hy hx
        exact hy.trans (hEq.trans hx.symm)
    · rintro ⟨h1, h2⟩ j hj
      obtain ⟨s, rfl⟩ := (partitionWireEquiv A).surjective j
      cases s with
      | inl q =>
        have hnot : ¬∃ i, w₁ i = q := by
          rintro ⟨i, rfl⟩
          exact hj ⟨i, (hw_eq i).symm⟩
        have hy := partitionBasisEquiv_apply_fst A ((partitionBasisEquiv A).symm (y₁, y₂)) q
        have hx := partitionBasisEquiv_apply_fst A ((partitionBasisEquiv A).symm (x₁, x₂)) q
        rw [Equiv.apply_symm_apply] at hy hx
        exact hy.symm.trans ((h1 q hnot).trans hx)
      | inr q =>
        have hy := partitionBasisEquiv_apply_snd A ((partitionBasisEquiv A).symm (y₁, y₂)) q
        have hx := partitionBasisEquiv_apply_snd A ((partitionBasisEquiv A).symm (x₁, x₂)) q
        rw [Equiv.apply_symm_apply] at hy hx
        exact hy.symm.trans ((congrFun h2 q).trans hx)
  change (if ∀ j, (¬∃ i, g.wires i = j) → _ then _ else 0) =
    (if ∀ j, (¬∃ i, w₁ i = j) → y₁ j = x₁ j then _ else 0) * (1 : Matrix _ _ ℂ) y₂ x₂
  rw [Matrix.one_apply]
  by_cases hc :
      ∀ j : Fin n, (¬∃ i, g.wires i = j) →
        (partitionBasisEquiv A).symm (y₁, y₂) j = (partitionBasisEquiv A).symm (x₁, x₂) j
  · rcases hcond.mp hc with ⟨hc1, hc2⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hc1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hc2 h), mul_one, hcomp_y, hcomp_x]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
    by_cases hc1 : ∀ q : Fin A.card, (¬∃ i, w₁ i = q) → y₁ q = x₁ q
    · have hc2 : y₂ ≠ x₂ := fun h2 ↦ hc (hcond.mpr ⟨hc1, h2⟩)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc1), zero_mul]

/-- A placed gate whose wires all lie outside `A` factors as `I ⊗ U₂` under
`partitionBasisEquiv A`. -/
private theorem reindexed_placedGate_right {n : ℕ} (A : Finset (Fin n)) (g : PlacedGate n)
    (hAc : ∀ i : Fin g.arity, g.wires i ∉ A) :
    ∃ U₂ : unitaryGroup (Fin Aᶜ.card → Bool) ℂ,
      reindexedUnitary (partitionBasisEquiv A) g.matrix = kronUnitary 1 U₂ := by
  let w₂ : Fin g.arity ↪ Fin Aᶜ.card :=
    ⟨fun i ↦ Aᶜ.equivFin ⟨g.wires i, mem_compl.mpr (hAc i)⟩, fun i j h ↦
      g.wires.injective (congrArg Subtype.val (Aᶜ.equivFin.injective h))⟩
  refine ⟨place w₂ g.gate, ?_⟩
  apply Subtype.ext
  ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  simp only [reindexedUnitary_val, reindexedMatrix_apply, PlacedGate.matrix_apply,
    kronUnitary_val, kroneckerMap_apply, place_apply]
  have hw_eq : ∀ i : Fin g.arity, partitionWireEquiv A (.inr (w₂ i)) = g.wires i := by
    intro i
    change (Aᶜ.equivFin.symm (Aᶜ.equivFin ⟨g.wires i, mem_compl.mpr (hAc i)⟩)).1 = g.wires i
    simp
  have hcomp_y : ((partitionBasisEquiv A).symm (y₁, y₂)) ∘ g.wires = y₂ ∘ w₂ := by
    funext i
    have h2 := partitionBasisEquiv_apply_snd A ((partitionBasisEquiv A).symm (y₁, y₂)) (w₂ i)
    rw [Equiv.apply_symm_apply] at h2
    simpa [Function.comp_apply, hw_eq i] using h2.symm
  have hcomp_x : ((partitionBasisEquiv A).symm (x₁, x₂)) ∘ g.wires = x₂ ∘ w₂ := by
    funext i
    have h2 := partitionBasisEquiv_apply_snd A ((partitionBasisEquiv A).symm (x₁, x₂)) (w₂ i)
    rw [Equiv.apply_symm_apply] at h2
    simpa [Function.comp_apply, hw_eq i] using h2.symm
  have hcond :
      (∀ j : Fin n, (¬∃ i, g.wires i = j) →
        (partitionBasisEquiv A).symm (y₁, y₂) j = (partitionBasisEquiv A).symm (x₁, x₂) j) ↔
      y₁ = x₁ ∧ (∀ q : Fin Aᶜ.card, (¬∃ i, w₂ i = q) → y₂ q = x₂ q) := by
    constructor
    · intro hall
      refine ⟨funext fun q ↦ ?_, fun q hq ↦ ?_⟩
      · have hnot : ¬∃ i, g.wires i = partitionWireEquiv A (.inl q) := by
          rintro ⟨i, hi⟩
          exact hAc i (hi.symm ▸ partitionWireEquiv_inl_mem A q)
        have hEq := hall (partitionWireEquiv A (.inl q)) hnot
        have hy := partitionBasisEquiv_apply_fst A ((partitionBasisEquiv A).symm (y₁, y₂)) q
        have hx := partitionBasisEquiv_apply_fst A ((partitionBasisEquiv A).symm (x₁, x₂)) q
        rw [Equiv.apply_symm_apply] at hy hx
        exact hy.trans (hEq.trans hx.symm)
      · have hnot : ¬∃ i, g.wires i = partitionWireEquiv A (.inr q) := by
          rintro ⟨i, hi⟩
          apply hq
          refine ⟨i, ?_⟩
          have hsum := (partitionWireEquiv A).injective ((hw_eq i).trans hi)
          exact Sum.inr.inj hsum
        have hEq := hall (partitionWireEquiv A (.inr q)) hnot
        have hy := partitionBasisEquiv_apply_snd A ((partitionBasisEquiv A).symm (y₁, y₂)) q
        have hx := partitionBasisEquiv_apply_snd A ((partitionBasisEquiv A).symm (x₁, x₂)) q
        rw [Equiv.apply_symm_apply] at hy hx
        exact hy.trans (hEq.trans hx.symm)
    · rintro ⟨h1, h2⟩ j hj
      obtain ⟨s, rfl⟩ := (partitionWireEquiv A).surjective j
      cases s with
      | inl q =>
        have hy := partitionBasisEquiv_apply_fst A ((partitionBasisEquiv A).symm (y₁, y₂)) q
        have hx := partitionBasisEquiv_apply_fst A ((partitionBasisEquiv A).symm (x₁, x₂)) q
        rw [Equiv.apply_symm_apply] at hy hx
        exact hy.symm.trans ((congrFun h1 q).trans hx)
      | inr q =>
        have hnot : ¬∃ i, w₂ i = q := by
          rintro ⟨i, rfl⟩
          exact hj ⟨i, (hw_eq i).symm⟩
        have hy := partitionBasisEquiv_apply_snd A ((partitionBasisEquiv A).symm (y₁, y₂)) q
        have hx := partitionBasisEquiv_apply_snd A ((partitionBasisEquiv A).symm (x₁, x₂)) q
        rw [Equiv.apply_symm_apply] at hy hx
        exact hy.symm.trans ((h2 q hnot).trans hx)
  change (if ∀ j, (¬∃ i, g.wires i = j) → _ then _ else 0) =
    (1 : Matrix _ _ ℂ) y₁ x₁ * (if ∀ j, (¬∃ i, w₂ i = j) → y₂ j = x₂ j then _ else 0)
  rw [Matrix.one_apply]
  by_cases hc :
      ∀ j : Fin n, (¬∃ i, g.wires i = j) →
        (partitionBasisEquiv A).symm (y₁, y₂) j = (partitionBasisEquiv A).symm (x₁, x₂) j
  · rcases hcond.mp hc with ⟨hc1, hc2⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hc1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hc2 h), one_mul, hcomp_y, hcomp_x]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
    by_cases hc1 : y₁ = x₁
    · have hc2 : ¬∀ q : Fin Aᶜ.card, (¬∃ i, w₂ i = q) → y₂ q = x₂ q :=
        fun h2 ↦ hc (hcond.mpr ⟨hc1, h2⟩)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc1), zero_mul]

/-- A placed cross-`CZ` gate reindexes to `crossCZ c₀ t₀` under `partitionBasisEquiv A`. -/
private theorem reindexed_placedGate_crossCZ {n : ℕ} (A : Finset (Fin n)) (g : PlacedGate n)
    (hcr : isCrossCZ A g) :
    ∃ (c₀ : Fin A.card) (t₀ : Fin Aᶜ.card),
      reindexedUnitary (partitionBasisEquiv A) g.matrix = crossCZ c₀ t₀ := by
  rw [isCrossCZ_iff] at hcr
  rcases g with ⟨arity, gate, wires⟩
  rcases hcr with ⟨hgate, i, j, hi, hj⟩
  cases hgate
  let c₀ : Fin A.card := A.equivFin ⟨wires i, hi⟩
  let t₀ : Fin Aᶜ.card := Aᶜ.equivFin ⟨wires j, mem_compl.mpr hj⟩
  refine ⟨c₀, t₀, ?_⟩
  have hwi : partitionWireEquiv A (.inl c₀) = wires i := by
    change (A.equivFin.symm (A.equivFin ⟨wires i, hi⟩)).1 = wires i
    simp
  have hwj : partitionWireEquiv A (.inr t₀) = wires j := by
    change (Aᶜ.equivFin.symm (Aᶜ.equivFin ⟨wires j, mem_compl.mpr hj⟩)).1 = wires j
    simp
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  apply Subtype.ext
  ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  simp only [reindexedUnitary_val, reindexedMatrix_apply, PlacedGate.matrix_apply, crossCZ_apply]
  have heq : (partitionBasisEquiv A).symm (y₁, y₂) = (partitionBasisEquiv A).symm (x₁, x₂) ↔
      (y₁, y₂) = (x₁, x₂) :=
    (partitionBasisEquiv A).symm.injective.eq_iff
  by_cases h : (y₁, y₂) = (x₁, x₂)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp only [↓reduceIte, czGate_apply]
    have hx_i : (partitionBasisEquiv A).symm (y₁, y₂) (wires i) = y₁ c₀ := by
      have := partitionBasisEquiv_apply_fst A ((partitionBasisEquiv A).symm (y₁, y₂)) c₀
      rw [Equiv.apply_symm_apply, hwi] at this
      exact this.symm
    have hx_j : (partitionBasisEquiv A).symm (y₁, y₂) (wires j) = y₂ t₀ := by
      have := partitionBasisEquiv_apply_snd A ((partitionBasisEquiv A).symm (y₁, y₂)) t₀
      rw [Equiv.apply_symm_apply, hwj] at this
      exact this.symm
    have hand :
        ((partitionBasisEquiv A).symm (y₁, y₂) (wires 0) &&
          (partitionBasisEquiv A).symm (y₁, y₂) (wires 1)) = (y₁ c₀ && y₂ t₀) := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · dsimp only at hx_i hx_j
        rw [show (0 : Fin 2) = ⟨0, by decide⟩ from rfl,
          show (1 : Fin 2) = ⟨1, by decide⟩ from rfl, hx_i, hx_j]
      · dsimp only at hx_i hx_j
        rw [show (0 : Fin 2) = ⟨0, by decide⟩ from rfl,
          show (1 : Fin 2) = ⟨1, by decide⟩ from rfl, hx_i, hx_j, Bool.and_comm]
      · exact absurd rfl hij
    simp [Function.comp_apply, hand]
  · simp only [h, ↓reduceIte]
    split_ifs with hoff
    · rw [czGate_apply]
      have hne : ((partitionBasisEquiv A).symm (y₁, y₂)) ∘ wires ≠
          ((partitionBasisEquiv A).symm (x₁, x₂)) ∘ wires := by
        intro hcomp
        apply h
        rw [← heq]
        funext q
        by_cases hq : ∃ a : Fin 2, wires a = q
        · rcases hq with ⟨a, rfl⟩
          exact congrFun hcomp a
        · exact hoff q hq
      simp [hne]
    · rfl

/-- Every circuit `C` over `{single-qubit gates, CZ}` decomposes along any qubit bipartition
`(A, Aᶜ)` into an alternating bipartite decomposition with exactly `D = CUT(A:Aᶜ)` cross-`CZ`
gates (`main.tex:208-216`). -/
theorem exists_bipartiteCZDecomp_of_isOver {n : ℕ} (C : Circuit n)
    (hC : Circuit.IsOver singleQubitAndCZGateSet C) (A : Finset (Fin n)) :
    ∃ d : BipartiteCZDecomp A.card Aᶜ.card (czCutCount C A),
      d.unitary = reindexedUnitary (partitionBasisEquiv A) (Circuit.matrix C) := by
  induction C using List.reverseRecOn with
  | nil =>
    rw [czCutCount_nil]
    refine ⟨⟨fun _ ↦ 1, fun _ ↦ 1, Fin.elim0, Fin.elim0⟩, ?_⟩
    simp [BipartiteCZDecomp.unitary]
  | append_singleton C g ih =>
    have hC' : Circuit.IsOver singleQubitAndCZGateSet C :=
      fun x hx ↦ hC x (List.mem_append_left [g] hx)
    obtain ⟨d, hd⟩ := ih hC'
    have hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ singleQubitAndCZGateSet :=
      hC g (List.mem_append_right C (List.mem_singleton_self g))
    rw [mem_singleQubitAndCZGateSet_iff] at hg
    have hmat : reindexedUnitary (partitionBasisEquiv A) (Circuit.matrix (C ++ [g])) =
        reindexedUnitary (partitionBasisEquiv A) g.matrix * d.unitary := by
      rw [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
        reindexedUnitary_mul, hd]
    by_cases hcr : isCrossCZ A g
    · have hcut : czCutCount (C ++ [g]) A = czCutCount C A + 1 := by
        rw [czCutCount_append, czCutCount_cons, czCutCount_nil]
        simp [hcr]
      obtain ⟨c₀, t₀, hre⟩ := reindexed_placedGate_crossCZ A g hcr
      rw [hcut]
      refine ⟨d.snocCrossCZ c₀ t₀, ?_⟩
      rw [BipartiteCZDecomp.unitary_snocCrossCZ, hmat, hre]
    · have hcut : czCutCount (C ++ [g]) A = czCutCount C A := by
        rw [czCutCount_append, czCutCount_cons, czCutCount_nil]
        simp [hcr]
      have hside : (∀ i : Fin g.arity, g.wires i ∈ A) ∨ (∀ i : Fin g.arity, g.wires i ∉ A) := by
        rcases hg with h1 | h2
        · dsimp only at h1
          by_cases h0 : g.wires ⟨0, by omega⟩ ∈ A
          · left
            intro i
            have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
            exact hi ▸ h0
          · right
            intro i
            have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
            exact hi ▸ h0
        · by_contra hboth
          push Not at hboth
          rcases hboth with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
          exact hcr ((isCrossCZ_iff A g).mpr ⟨h2, i, j, hi, hj⟩)
      rw [hcut]
      rcases hside with hleft | hright
      · obtain ⟨U₁, hre⟩ := reindexed_placedGate_left A g hleft
        refine ⟨d.mulLastLeft U₁, ?_⟩
        rw [BipartiteCZDecomp.unitary_mulLastLeft, hmat, hre]
      · obtain ⟨U₂, hre⟩ := reindexed_placedGate_right A g hright
        refine ⟨d.mulLastRight U₂, ?_⟩
        rw [BipartiteCZDecomp.unitary_mulLastRight, hmat, hre]

/-! ### Bravyi–Smith–Smolin decomposition of `CZ` and `U` (Eqs. `(\ref{Vi})`, `(\ref{Wi})`,
`(\ref{decom})`, `(\ref{stabi})`) -/

/-- `σ(0) = I`, `σ(1) = Z` acting on a single qubit (`main.tex:222`). -/
noncomputable def sigmaZ (b : Bool) : Matrix Bool Bool ℂ :=
  if b then pauliZ else 1

/-- Bravyi–Smith–Smolin decomposition of two-qubit `CZ` (`main.tex:220`):
`CZ = (1/2) ∑_{i, j ∈ {0,1}} (-1)^{ij} σ(i) ⊗ σ(j)`. -/
theorem cz_twoQubit_eq_sum :
    Matrix.diagonal (fun p : Bool × Bool ↦ if p.1 && p.2 then (-1 : ℂ) else 1) =
      (2 : ℂ)⁻¹ • ∑ a : Bool, ∑ b : Bool,
        (if a && b then (-1 : ℂ) else 1) • (sigmaZ a ⊗ₖ sigmaZ b) := by
  ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  cases y₁ <;> cases y₂ <;> cases x₁ <;> cases x₂ <;>
    simp [sigmaZ, pauliZ_apply] <;> norm_num

/-- `σ_q(b) = Z_q^b` acting on qubit `q` of a `k`-qubit register (`main.tex:226, 232`). -/
@[expose] noncomputable def sigmaZOn {k : ℕ} (q : Fin k) (b : Bool) :
    unitaryGroup (Fin k → Bool) ℂ :=
  if b then pauliZOn q else 1

/-- Bravyi–Smith–Smolin decomposition of `crossCZ c t` on `(Fin m → Bool) × (Fin r → Bool)`
(`main.tex:220`). -/
theorem crossCZ_eq_sum_kronecker {m r : ℕ} (c : Fin m) (t : Fin r) :
    (crossCZ c t : Matrix _ _ ℂ) =
      (2 : ℂ)⁻¹ • ∑ a : Bool, ∑ b : Bool,
        (if a && b then (-1 : ℂ) else 1) •
          ((sigmaZOn c a).val ⊗ₖ (sigmaZOn t b).val) := by
  ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  simp only [crossCZ_apply, Matrix.smul_apply, Fintype.sum_bool, Matrix.add_apply,
    kroneckerMap_apply, smul_eq_mul, sigmaZOn]
  by_cases h1 : y₁ = x₁
  · subst h1
    by_cases h2 : y₂ = x₂
    · subst h2
      simp only [↓reduceIte, Bool.false_eq_true, pauliZOn_apply, OneMemClass.coe_one,
        Matrix.one_apply]
      by_cases h₁ : y₁ c = true <;> by_cases h₂ : y₂ t = true <;> simp [h₁, h₂] <;> norm_num
    · have hne : (y₁, y₂) ≠ (y₁, x₂) := fun h ↦ h2 (Prod.mk.inj h).2
      simp [hne, h2, pauliZOn_apply]
  · have hne : (y₁, y₂) ≠ (x₁, x₂) := fun h ↦ h1 (Prod.mk.inj h).1
    simp [hne, h1, pauliZOn_apply]

namespace BipartiteCZDecomp

/-- The `m`-qubit local unitary `V_i = v^{(D+1)} ∏_{k=D}^1 σ_{c_k}(i_k) v^{(k)}`
(Eq. `(\ref{Vi})`, `main.tex:226`). -/
noncomputable def decompV {m r : ℕ} :
    {D : ℕ} → BipartiteCZDecomp m r D → (Fin D → Bool) → unitaryGroup (Fin m → Bool) ℂ
  | 0, d, _ => d.v 0
  | D + 1, d, i =>
    d.v (Fin.last (D + 1)) * sigmaZOn (d.c (Fin.last D)) (i (Fin.last D)) *
      d.init.decompV (i ∘ Fin.castSucc)

theorem decompV_zero {m r : ℕ} (d : BipartiteCZDecomp m r 0) (i : Fin 0 → Bool) :
    d.decompV i = d.v 0 := by unfold decompV; rfl

theorem decompV_succ {m r D : ℕ} (d : BipartiteCZDecomp m r (D + 1)) (i : Fin (D + 1) → Bool) :
    d.decompV i = d.v (Fin.last (D + 1)) * sigmaZOn (d.c (Fin.last D)) (i (Fin.last D)) *
      d.init.decompV (i ∘ Fin.castSucc) := by conv_lhs => rw [decompV]

/-- The `r`-qubit local unitary `W_j = w^{(D+1)} ∏_{k=D}^1 σ_{t_k}(j_k) w^{(k)}`
(Eq. `(\ref{Wi})`, `main.tex:232`). -/
noncomputable def decompW {m r : ℕ} :
    {D : ℕ} → BipartiteCZDecomp m r D → (Fin D → Bool) → unitaryGroup (Fin r → Bool) ℂ
  | 0, d, _ => d.w 0
  | D + 1, d, j =>
    d.w (Fin.last (D + 1)) * sigmaZOn (d.t (Fin.last D)) (j (Fin.last D)) *
      d.init.decompW (j ∘ Fin.castSucc)

theorem decompW_zero {m r : ℕ} (d : BipartiteCZDecomp m r 0) (j : Fin 0 → Bool) :
    d.decompW j = d.w 0 := by unfold decompW; rfl

theorem decompW_succ {m r D : ℕ} (d : BipartiteCZDecomp m r (D + 1)) (j : Fin (D + 1) → Bool) :
    d.decompW j = d.w (Fin.last (D + 1)) * sigmaZOn (d.t (Fin.last D)) (j (Fin.last D)) *
      d.init.decompW (j ∘ Fin.castSucc) := by conv_lhs => rw [decompW]

/-- The `n`-qubit product unitary `Q_{i,j} = V_i† ⊗ W_j†` so that `Q_{i,j}† = V_i ⊗ W_j`
(`main.tex:248`). -/
@[expose] noncomputable def decompQ {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (i j : Fin D → Bool) : unitaryGroup ((Fin m → Bool) × (Fin r → Bool)) ℂ :=
  kronUnitary (star (d.decompV i)) (star (d.decompW j))

theorem decompQ_conjTranspose {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (i j : Fin D → Bool) :
    (d.decompQ i j : Matrix _ _ ℂ)ᴴ = (d.decompV i).val ⊗ₖ (d.decompW j).val := by
  simp [decompQ, Matrix.conjTranspose_kronecker, star_eq_conjTranspose]

/-- Eq. `(\ref{decom})` (`main.tex:237`):
`U = (1 / 2^D) ∑_{i, j ∈ {0,1}^D} (-1)^{i · j} V_i ⊗ W_j`. -/
theorem unitary_eq_sum_kronecker {m r D : ℕ} (d : BipartiteCZDecomp m r D) :
    (d.unitary : Matrix _ _ ℂ) =
      ((2 ^ D : ℂ)⁻¹) • ∑ i : Fin D → Bool, ∑ j : Fin D → Bool,
        (bitDotSign i j : ℂ) • ((d.decompV i).val ⊗ₖ (d.decompW j).val) := by
  induction D with
  | zero =>
    simp [unitary, decompV, decompW, bitDotSign_empty]
  | succ D ih =>
    have hstep : (d.unitary : Matrix _ _ ℂ) =
        ((d.v (Fin.last (D + 1))).val ⊗ₖ (d.w (Fin.last (D + 1))).val) *
          (crossCZ (d.c (Fin.last D)) (d.t (Fin.last D))).val *
          (d.init.unitary : Matrix _ _ ℂ) := by
      simp [unitary]
    rw [hstep, crossCZ_eq_sum_kronecker, ih d.init]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_sum, Matrix.sum_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_assoc]
    have hcoeff : ((2 : ℂ)⁻¹ * (2 ^ D : ℂ)⁻¹) = (2 ^ (D + 1) : ℂ)⁻¹ := by
      rw [pow_succ', mul_inv]
    have hlhs :
        (2 ^ D : ℂ)⁻¹ •
          ∑ i' : Fin D → Bool, ∑ j' : Fin D → Bool,
            ((bitDotSign i' j' : ℂ) * (2 : ℂ)⁻¹) •
              ∑ a : Bool, ∑ b : Bool,
                (if a && b then (-1 : ℂ) else 1) •
                  (((d.v (Fin.last (D + 1))).val *
                    ((sigmaZOn (d.c (Fin.last D)) a).val * (d.init.decompV i').val)) ⊗ₖ
                    ((d.w (Fin.last (D + 1))).val *
                      ((sigmaZOn (d.t (Fin.last D)) b).val * (d.init.decompW j').val))) =
        (2 ^ (D + 1) : ℂ)⁻¹ •
          ∑ a : Bool, ∑ b : Bool, ∑ i' : Fin D → Bool, ∑ j' : Fin D → Bool,
            ((if a && b then (-1 : ℂ) else 1) * (bitDotSign i' j' : ℂ)) •
              (((d.v (Fin.last (D + 1))).val *
                ((sigmaZOn (d.c (Fin.last D)) a).val * (d.init.decompV i').val)) ⊗ₖ
                ((d.w (Fin.last (D + 1))).val *
                  ((sigmaZOn (d.t (Fin.last D)) b).val * (d.init.decompW j').val))) := by
      rw [← hcoeff, mul_comm, ← smul_smul]
      congr 1
      have hpull :
          (∑ i' : Fin D → Bool, ∑ j' : Fin D → Bool,
            ((bitDotSign i' j' : ℂ) * (2 : ℂ)⁻¹) •
              ∑ a : Bool, ∑ b : Bool,
                (if a && b then (-1 : ℂ) else 1) •
                  (((d.v (Fin.last (D + 1))).val *
                    ((sigmaZOn (d.c (Fin.last D)) a).val * (d.init.decompV i').val)) ⊗ₖ
                    ((d.w (Fin.last (D + 1))).val *
                      ((sigmaZOn (d.t (Fin.last D)) b).val * (d.init.decompW j').val)))) =
          (2 : ℂ)⁻¹ •
            ∑ i' : Fin D → Bool, ∑ j' : Fin D → Bool, ∑ a : Bool, ∑ b : Bool,
              ((if a && b then (-1 : ℂ) else 1) * (bitDotSign i' j' : ℂ)) •
                (((d.v (Fin.last (D + 1))).val *
                  ((sigmaZOn (d.c (Fin.last D)) a).val * (d.init.decompV i').val)) ⊗ₖ
                  ((d.w (Fin.last (D + 1))).val *
                    ((sigmaZOn (d.t (Fin.last D)) b).val * (d.init.decompW j').val))) := by
        simp only [Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        ring
      rw [hpull]
      congr 1
      conv_lhs =>
        arg 2; ext i'
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_lhs =>
        arg 2; ext i'
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hlhs]
    congr 1
    let e : (Fin (D + 1) → Bool) ≃ Bool × (Fin D → Bool) :=
      (Fin.snocEquiv (fun _ ↦ Bool)).symm
    symm
    rw [← e.symm.sum_comp]
    simp_rw [← e.symm.sum_comp]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    have he_i : e.symm (a, i') = Fin.snoc i' a := rfl
    have he_j : e.symm (b, j') = Fin.snoc j' b := rfl
    rw [he_i, he_j]
    have hdot : (bitDotSign (Fin.snoc i' a) (Fin.snoc j' b) : ℂ) =
        (if a && b then (-1 : ℂ) else 1) * (bitDotSign i' j' : ℂ) := by
      rw [bitDotSign_eq_prod, bitDotSign_eq_prod, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      push_cast
      rw [mul_comm]
      congr 1
      cases a <;> cases b <;> simp
    have hV : (d.decompV (Fin.snoc i' a)).val =
        (d.v (Fin.last (D + 1))).val *
          ((sigmaZOn (d.c (Fin.last D)) a).val * (d.init.decompV i').val) := by
      have hcomp : Fin.snoc i' a ∘ Fin.castSucc = i' := by
        funext k
        simp
      simp [decompV, hcomp, Matrix.mul_assoc]
    have hW : (d.decompW (Fin.snoc j' b)).val =
        (d.w (Fin.last (D + 1))).val *
          ((sigmaZOn (d.t (Fin.last D)) b).val * (d.init.decompW j').val) := by
      have hcomp : Fin.snoc j' b ∘ Fin.castSucc = j' := by
        funext k
        simp
      simp [decompW, hcomp, Matrix.mul_assoc]
    rw [hdot, hV, hW]

/-- Eq. `(\ref{stabi})` (`main.tex:252-254`):
`U (Z_{k_1} ⊗ Z_{k_2}) U† = (1 / 4^D) ∑_{i,j,i',j'} (-1)^{i·j + i'·j'} Q_{i,j}† Z_k Q_{i',j'}`. -/
theorem stabilizer_eq_sum_cross {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) :
    d.unitary.val * ((pauliZProd k₁).val ⊗ₖ (pauliZProd k₂).val) * d.unitary.valᴴ =
      ((4 ^ D : ℂ)⁻¹) •
        ∑ i : Fin D → Bool, ∑ j : Fin D → Bool, ∑ i' : Fin D → Bool, ∑ j' : Fin D → Bool,
          ((bitDotSign i j * bitDotSign i' j' : ℝ) : ℂ) •
            ((d.decompQ i j).valᴴ *
              ((pauliZProd k₁).val ⊗ₖ (pauliZProd k₂).val) *
              (d.decompQ i' j').val) := by
  have hU := d.unitary_eq_sum_kronecker
  have hUdag : d.unitary.valᴴ =
      ((2 ^ D : ℂ)⁻¹) • ∑ i' : Fin D → Bool, ∑ j' : Fin D → Bool,
        (bitDotSign i' j' : ℂ) • (d.decompQ i' j').val := by
    rw [hU, Matrix.conjTranspose_smul, star_inv₀, star_pow, Complex.star_def,
      Complex.conj_ofNat]
    congr 1
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, decompQ, kronUnitary_val, Matrix.conjTranspose_kronecker,
      Unitary.coe_star, star_eq_conjTranspose]
  rw [hUdag, hU]
  have h4 : ((2 ^ D : ℂ)⁻¹ * (2 ^ D : ℂ)⁻¹) = (4 ^ D : ℂ)⁻¹ := by
    rw [← mul_inv, ← mul_pow]
    norm_num
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h4]
  congr 1
  simp only [Matrix.sum_mul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [decompQ_conjTranspose, Complex.ofReal_mul]

/-- The real cross term `q(i, j, i', j', k)` of Eq. `(\ref{cross})` (`main.tex:259, 424`). -/
noncomputable def crossTerm {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (ρ : Matrix ((Fin m → Bool) × (Fin r → Bool)) ((Fin m → Bool) × (Fin r → Bool)) ℂ)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool)
    (i j i' j' : Fin D → Bool) : ℝ :=
  (bitDotSign i j * bitDotSign i' j') *
    (ρ * ((d.decompQ i j).valᴴ *
      ((pauliZProd k₁).val ⊗ₖ (pauliZProd k₂).val) *
      (d.decompQ i' j').val)).trace.re

/-- Every cross term `q(i, j, i', j', k)` lies in `[-1, 1]` for any density matrix `ρ`. -/
theorem abs_crossTerm_le_one {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    {ρ : Matrix ((Fin m → Bool) × (Fin r → Bool)) ((Fin m → Bool) × (Fin r → Bool)) ℂ}
    (hρ : IsDensityMatrix ρ)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (i j i' j' : Fin D → Bool) :
    |d.crossTerm ρ k₁ k₂ i j i' j'| ≤ 1 := by
  rw [crossTerm, abs_mul, abs_mul, abs_bitDotSign, abs_bitDotSign, one_mul, one_mul]
  let W : unitaryGroup ((Fin m → Bool) × (Fin r → Bool)) ℂ :=
    star (d.decompQ i j) * kronUnitary (pauliZProd k₁) (pauliZProd k₂) * d.decompQ i' j'
  have hW : W.val = (d.decompQ i j).valᴴ *
      ((pauliZProd k₁).val ⊗ₖ (pauliZProd k₂).val) * (d.decompQ i' j').val := by
    simp [W, star_eq_conjTranspose]
  rw [← hW]
  exact abs_re_trace_mul_unitary_le_one hρ W.2

/-- A quadruple `(i, j, i', j') ∈ ({0,1}^D)^4`. -/
abbrev Quadruple (D : ℕ) :=
  (Fin D → Bool) × (Fin D → Bool) × (Fin D → Bool) × (Fin D → Bool)

/-- The uniform expectation of `q(i, j, i', j', k)` over `({0,1}^D)^4` equals
`Re[Tr(ρ s_k)] / 4^D` (`main.tex:426-431`). -/
theorem avg_crossTerm_eq {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (ρ : Matrix ((Fin m → Bool) × (Fin r → Bool)) ((Fin m → Bool) × (Fin r → Bool)) ℂ)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) :
    (Fintype.card (Quadruple D) : ℝ)⁻¹ *
      ∑ q : Quadruple D, d.crossTerm ρ k₁ k₂ q.1 q.2.1 q.2.2.1 q.2.2.2 =
      (ρ * (d.unitary.val * ((pauliZProd k₁).val ⊗ₖ (pauliZProd k₂).val) *
        d.unitary.valᴴ)).trace.re / (4 ^ D : ℝ) := by
  have hcard : (Fintype.card (Quadruple D) : ℝ) = (4 ^ D : ℝ) * (4 ^ D : ℝ) := by
    simp only [Quadruple, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, mul_pow]
    ring
  rw [d.stabilizer_eq_sum_cross k₁ k₂, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hinv : ((4 ^ D : ℂ)⁻¹) = (((4 ^ D : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsum :
      (∑ q : Quadruple D, d.crossTerm ρ k₁ k₂ q.1 q.2.1 q.2.2.1 q.2.2.2) =
      (ρ * ∑ i : Fin D → Bool, ∑ j : Fin D → Bool, ∑ i' : Fin D → Bool, ∑ j' : Fin D → Bool,
        ((bitDotSign i j * bitDotSign i' j' : ℝ) : ℂ) •
          ((d.decompQ i j).valᴴ *
            ((pauliZProd k₁).val ⊗ₖ (pauliZProd k₂).val) *
            (d.decompQ i' j').val)).trace.re := by
    simp only [Quadruple, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    simp [crossTerm, Matrix.trace_smul, smul_eq_mul]
  rw [hsum, hcard, div_eq_inv_mul, mul_inv, mul_assoc]

end BipartiteCZDecomp

/-! ### Appendix A: The `(n+1)`-qubit estimation circuit of Fig. 4(a)–(b) -/

/-- The single-qubit Pauli-`X` unitary on `Bool`. -/
noncomputable def pauliXUnitary : unitaryGroup Bool ℂ :=
  ⟨pauliX, pauliX_mem_unitaryGroup⟩

@[simp] theorem pauliXUnitary_val : pauliXUnitary.val = pauliX := by unfold pauliXUnitary; rfl

/-- The single-qubit Hadamard unitary on `Bool`. -/
noncomputable def hadamardUnitary : unitaryGroup Bool ℂ :=
  ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩

@[simp] theorem hadamardUnitary_val : hadamardUnitary.val = Gate.hadamardMatrix := by
  unfold hadamardUnitary; rfl

/-- The single-qubit `|0⟩⟨0|` projector on `Bool`. -/
noncomputable def ketZeroProj : Matrix Bool Bool ℂ :=
  pureState (ket false)

theorem ketZeroProj_apply (a b : Bool) :
    ketZeroProj a b = if a = false ∧ b = false then 1 else 0 := by
  cases a <;> cases b <;> simp [ketZeroProj, pureState_apply, ket_apply]

theorem isDensityMatrix_ketZeroProj : IsDensityMatrix ketZeroProj :=
  isDensityMatrix_pureState (norm_ket false)

/-- Controlled unitary `Λ(Q) = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ Q` (`main.tex:706`). -/
noncomputable def controlledUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) : unitaryGroup (Bool × ι) ℂ :=
  ⟨Matrix.of fun (b₁, y) (b₂, x) ↦
      if b₁ = b₂ then (if b₁ then Q.val y x else if y = x then 1 else 0) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨b₁, y⟩ ⟨b₂, x⟩
    simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    have hQ : Q.val * Q.valᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q.2
    cases b₁ <;> cases b₂
    · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, sum_const_zero, Prod.mk.injEq, true_and]
      by_cases hyx : y = x
      · subst hyx
        simp
      · simp [hyx]
    · simp
    · simp
    · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, sum_const_zero, Prod.mk.injEq, true_and]
      have hEntry := congrFun (congrFun hQ y) x
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hEntry⟩

theorem controlledUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) (b₁ b₂ : Bool) (y x : ι) :
    (controlledUnitary Q).val (b₁, y) (b₂, x) =
      if b₁ = b₂ then (if b₁ then Q.val y x else if y = x then 1 else 0) else 0 := by
  unfold controlledUnitary
  rfl

/-- Helper: entry formula for `Λ(Q₁) (X ⊗ I) Λ(Q₀) (X ⊗ I)`, which applies `Q₀` on control `0`
and `Q₁` on control `1`. -/
private theorem controlledPair_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q₀ Q₁ : unitaryGroup ι ℂ) (b₁ b₂ : Bool) (y x : ι) :
    (controlledUnitary Q₁ * kronUnitary pauliXUnitary 1 *
      controlledUnitary Q₀ * kronUnitary pauliXUnitary 1).val (b₁, y) (b₂, x) =
      if b₁ = b₂ then (if b₁ then Q₁.val y x else Q₀.val y x) else 0 := by
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    controlledUnitary_apply, kronUnitary_val, kroneckerMap_apply, pauliXUnitary, pauliX_apply,
    OneMemClass.coe_one, Matrix.one_apply]
  cases b₁ <;> cases b₂ <;> simp

/-- The `(m+1)`-qubit unitary `U = Λ(V_{i'}†) X Λ(V_i†) X H` from Appendix B (`main.tex:706`). -/
noncomputable def circuitLeftU {m : ℕ}
    (V_i V_i' : unitaryGroup (Fin m → Bool) ℂ) : unitaryGroup (Bool × (Fin m → Bool)) ℂ :=
  controlledUnitary (star V_i') *
    kronUnitary pauliXUnitary 1 *
    controlledUnitary (star V_i) *
    kronUnitary pauliXUnitary 1 *
    kronUnitary hadamardUnitary 1

/-- Explicit entry formula for `circuitLeftU V_i V_i'`:
applies `V_i†` on control `0` and `V_{i'}†` on control `1`, preceded by `H` on the control. -/
theorem circuitLeftU_apply {m : ℕ} (V_i V_i' : unitaryGroup (Fin m → Bool) ℂ)
    (b₁ b₂ : Bool) (y x : Fin m → Bool) :
    (circuitLeftU V_i V_i').val (b₁, y) (b₂, x) =
      (if b₁ then V_i'.valᴴ y x else V_i.valᴴ y x) * Gate.hadamardMatrix b₁ b₂ := by
  rw [circuitLeftU, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [controlledPair_apply]
  simp [kronUnitary_val, kroneckerMap_apply, hadamardUnitary, OneMemClass.coe_one,
    Matrix.one_apply]

/-- The `(r+1)`-qubit unitary `V = H Λ(W_{j'}†) X Λ(W_j†) X` from Appendix B (`main.tex:706`). -/
noncomputable def circuitRightV {r : ℕ}
    (W_j W_j' : unitaryGroup (Fin r → Bool) ℂ) : unitaryGroup (Bool × (Fin r → Bool)) ℂ :=
  kronUnitary hadamardUnitary 1 *
    (controlledUnitary (star W_j') *
      kronUnitary pauliXUnitary 1 *
      controlledUnitary (star W_j) *
      kronUnitary pauliXUnitary 1)

/-- Explicit entry formula for `circuitRightV W_j W_j'`:
applies `W_j†` on control `0` and `W_{j'}†` on control `1`, followed by `H` on the control. -/
theorem circuitRightV_apply {r : ℕ} (W_j W_j' : unitaryGroup (Fin r → Bool) ℂ)
    (b₁ b₂ : Bool) (y x : Fin r → Bool) :
    (circuitRightV W_j W_j').val (b₁, y) (b₂, x) =
      Gate.hadamardMatrix b₁ b₂ * (if b₂ then W_j'.valᴴ y x else W_j.valᴴ y x) := by
  rw [circuitRightV, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [controlledPair_apply]
  simp [kronUnitary_val, kroneckerMap_apply, hadamardUnitary, OneMemClass.coe_one,
    Matrix.one_apply]

/-- Associator `(Bool × ι₁) × ι₂ ≃ Bool × (ι₁ × ι₂)`. -/
@[expose] def assocLeftEquiv (ι₁ ι₂ : Type*) : (Bool × ι₁) × ι₂ ≃ Bool × (ι₁ × ι₂) :=
  Equiv.prodAssoc Bool ι₁ ι₂

/-- Swap-and-associate `ι₁ × (Bool × ι₂) ≃ Bool × (ι₁ × ι₂)`. -/
@[expose] def swapMiddleEquiv (ι₁ ι₂ : Type*) : ι₁ × (Bool × ι₂) ≃ Bool × (ι₁ × ι₂) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `(n+1)`-qubit unitary `V · U` of Fig. 4(a)–(b) acting on
`Bool × ((Fin m → Bool) × (Fin r → Bool))`, where `U` acts on the ancilla and first `m` qubits
and `V` acts on the ancilla and last `r` qubits. -/
noncomputable def circuitAB {m r : ℕ}
    (V_i V_i' : unitaryGroup (Fin m → Bool) ℂ)
    (W_j W_j' : unitaryGroup (Fin r → Bool) ℂ) :
    unitaryGroup (Bool × ((Fin m → Bool) × (Fin r → Bool))) ℂ :=
  reindexedUnitary (swapMiddleEquiv (Fin m → Bool) (Fin r → Bool))
      (kronUnitary (1 : unitaryGroup (Fin m → Bool) ℂ) (circuitRightV W_j W_j')) *
    reindexedUnitary (assocLeftEquiv (Fin m → Bool) (Fin r → Bool))
      (kronUnitary (circuitLeftU V_i V_i') (1 : unitaryGroup (Fin r → Bool) ℂ))

theorem circuitAB_eq_mul {m r : ℕ}
    (V_i V_i' : unitaryGroup (Fin m → Bool) ℂ)
    (W_j W_j' : unitaryGroup (Fin r → Bool) ℂ) :
    circuitAB V_i V_i' W_j W_j' =
      reindexedUnitary (swapMiddleEquiv (Fin m → Bool) (Fin r → Bool))
          (kronUnitary (1 : unitaryGroup (Fin m → Bool) ℂ) (circuitRightV W_j W_j')) *
        reindexedUnitary (assocLeftEquiv (Fin m → Bool) (Fin r → Bool))
          (kronUnitary (circuitLeftU V_i V_i') (1 : unitaryGroup (Fin r → Bool) ℂ)) := by
  unfold circuitAB
  rfl

/-- Explicit entry formula for the `(n+1)`-qubit circuit `circuitAB`:
on input ancilla `b₀ = false`, it sends `|0⟩ ⊗ |ψ⟩` to
`(|+⟩ ⊗ (V_i† ⊗ W_j†)|ψ⟩ + |-⟩ ⊗ (V_{i'}† ⊗ W_{j'}†)|ψ⟩) / √2` (`main.tex:671`). -/
theorem circuitAB_apply {m r : ℕ}
    (V_i V_i' : unitaryGroup (Fin m → Bool) ℂ)
    (W_j W_j' : unitaryGroup (Fin r → Bool) ℂ)
    (b₁ b₂ : Bool) (y₁ x₁ : Fin m → Bool) (y₂ x₂ : Fin r → Bool) :
    (circuitAB V_i V_i' W_j W_j').val (b₁, (y₁, y₂)) (b₂, (x₁, x₂)) =
      Gate.hadamardMatrix b₁ false * Gate.hadamardMatrix false b₂ *
          (V_i.valᴴ y₁ x₁ * W_j.valᴴ y₂ x₂) +
        Gate.hadamardMatrix b₁ true * Gate.hadamardMatrix true b₂ *
          (V_i'.valᴴ y₁ x₁ * W_j'.valᴴ y₂ x₂) := by
  rw [circuitAB, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [reindexedUnitary_val, reindexedMatrix_apply, swapMiddleEquiv, assocLeftEquiv,
    Equiv.coe_fn_symm_mk, Equiv.prodAssoc_symm_apply, kronUnitary_val, kroneckerMap_apply,
    OneMemClass.coe_one, Matrix.one_apply, circuitRightV_apply, circuitLeftU_apply]
  have h1 : ∀ c : Bool,
      ∑ z₁ : Fin m → Bool, ∑ z₂ : Fin r → Bool,
        ((if y₁ = z₁ then (1 : ℂ) else 0) *
            (Gate.hadamardMatrix b₁ c *
              (if c then W_j'.valᴴ y₂ z₂ else W_j.valᴴ y₂ z₂))) *
          (((if c then V_i'.valᴴ z₁ x₁ else V_i.valᴴ z₁ x₁) * Gate.hadamardMatrix c b₂) *
            (if z₂ = x₂ then 1 else 0)) =
        Gate.hadamardMatrix b₁ c * Gate.hadamardMatrix c b₂ *
          ((if c then V_i'.valᴴ y₁ x₁ else V_i.valᴴ y₁ x₁) *
            (if c then W_j'.valᴴ y₂ x₂ else W_j.valᴴ y₂ x₂)) := by
    intro c
    cases c <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univ] <;>
      ring
  rw [Fintype.sum_bool, h1 true, h1 false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- The `±1` random variable `α(i, j, i', j')` of Section III.B (`main.tex:263`):
`α = 1` iff `⊕_r z_r k_r = (i · j) ⊕ (i' · j') ⊕ b`. -/
def alphaSign {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool)
    (b : Bool) (z₁ : Fin m → Bool) (z₂ : Fin r → Bool) : ℝ :=
  bitDotSign i j * bitDotSign i' j' * (if b then -1 else 1) *
    bitDotSign k₁ z₁ * bitDotSign k₂ z₂

theorem abs_alphaSign {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool)
    (b : Bool) (z₁ : Fin m → Bool) (z₂ : Fin r → Bool) :
    |alphaSign i j i' j' k₁ k₂ b z₁ z₂| = 1 := by
  simp only [alphaSign, abs_mul, abs_bitDotSign, one_mul, mul_one]
  cases b <;> norm_num

/-- `α = 1` iff `z · k = (i · j) ⊕ (i' · j') ⊕ b` (`main.tex:263`). -/
theorem alphaSign_eq_one_iff {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool)
    (b : Bool) (z₁ : Fin m → Bool) (z₂ : Fin r → Bool) :
    alphaSign i j i' j' k₁ k₂ b z₁ z₂ = 1 ↔
      xor (bitDot k₁ z₁) (bitDot k₂ z₂) = xor (xor (bitDot i j) (bitDot i' j')) b := by
  simp only [alphaSign, bitDotSign_eq_ite]
  cases bitDot i j <;> cases bitDot i' j' <;> cases b <;>
    cases bitDot k₁ z₁ <;> cases bitDot k₂ z₂ <;> norm_num

/-- The diagonal observable `A = Π_{α=1} - Π_{α=-1}` of Appendix B (`main.tex:709`). -/
def alphaObservable {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) :
    Matrix (Bool × ((Fin m → Bool) × (Fin r → Bool)))
      (Bool × ((Fin m → Bool) × (Fin r → Bool))) ℂ :=
  Matrix.diagonal fun p ↦ (alphaSign i j i' j' k₁ k₂ p.1 p.2.1 p.2.2 : ℂ)

@[simp] theorem alphaObservable_apply {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool)
    (p q : Bool × ((Fin m → Bool) × (Fin r → Bool))) :
    alphaObservable i j i' j' k₁ k₂ p q =
      if p = q then (alphaSign i j i' j' k₁ k₂ p.1 p.2.1 p.2.2 : ℂ) else 0 := by
  unfold alphaObservable
  rw [Matrix.diagonal_apply]

theorem alphaObservable_isHermitian {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) :
    (alphaObservable i j i' j' k₁ k₂).IsHermitian := by
  rw [alphaObservable, Matrix.isHermitian_diagonal_iff]
  intro p
  simp [IsSelfAdjoint]

/-- The Hadamard identity `H Z H = X` in entry form:
`∑_b H_{b, c₁} (-1)^b H_{b, c₂} = 1` if `c₁ ≠ c₂` and `0` if `c₁ = c₂`. -/
private theorem hadamard_pauliZ_hadamard_entry (c₁ c₂ : Bool) :
    ∑ b : Bool, (if b then (-1 : ℂ) else 1) *
        (Gate.hadamardMatrix b c₁ * Gate.hadamardMatrix b c₂) =
      if c₁ = c₂ then 0 else 1 := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases c₁ <;> cases c₂
  · simp [Gate.hadamardMatrix]
  · simp only [Fintype.sum_bool, Gate.hadamardMatrix, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, mul_neg]
    linear_combination 2 * h2
  · simp only [Fintype.sum_bool, Gate.hadamardMatrix, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, neg_mul, one_mul, mul_neg]
    linear_combination 2 * h2
  · simp [Gate.hadamardMatrix]

/-- Abstract trace identity for Appendix A: isolates the matrix algebra from `circuitAB` so
elaboration stays fast and transparent. -/
private theorem trace_alphaObservable_of_col {m r D : ℕ}
    (G : Matrix (Bool × ((Fin m → Bool) × (Fin r → Bool)))
      (Bool × ((Fin m → Bool) × (Fin r → Bool))) ℂ)
    (Q₁ Q₂ ρ : Matrix ((Fin m → Bool) × (Fin r → Bool)) ((Fin m → Bool) × (Fin r → Bool)) ℂ)
    (hρ : ρ.IsHermitian)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (i j i' j' : Fin D → Bool)
    (hGcol : ∀ b : Bool, ∀ y x : (Fin m → Bool) × (Fin r → Bool),
      G (b, y) (false, x) =
        Gate.hadamardMatrix b false * Gate.hadamardMatrix false false * Q₁ y x +
          Gate.hadamardMatrix b true * Gate.hadamardMatrix true false * Q₂ y x) :
    (alphaObservable i j i' j' k₁ k₂ * (G * (ketZeroProj ⊗ₖ ρ) * Gᴴ)).trace.re =
      (bitDotSign i j * bitDotSign i' j') *
        (ρ * (Q₁ᴴ * ((pauliZProd k₁).val ⊗ₖ (pauliZProd k₂).val) * Q₂)).trace.re := by
  let Zk : Matrix ((Fin m → Bool) × (Fin r → Bool)) ((Fin m → Bool) × (Fin r → Bool)) ℂ :=
    (pauliZProd k₁).val ⊗ₖ (pauliZProd k₂).val
  have h00 : Gate.hadamardMatrix false false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [Gate.hadamardMatrix]
  have h10 : Gate.hadamardMatrix true false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [Gate.hadamardMatrix]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstar_had : ∀ b c : Bool, star (Gate.hadamardMatrix b c) = Gate.hadamardMatrix b c := by
    intro b c
    cases b <;> cases c <;> simp [Gate.hadamardMatrix, Complex.conj_ofReal]
  have hstep1 :
      (alphaObservable i j i' j' k₁ k₂ * (G * (ketZeroProj ⊗ₖ ρ) * Gᴴ)).trace =
      ∑ b : Bool, ∑ y : (Fin m → Bool) × (Fin r → Bool),
        (alphaSign i j i' j' k₁ k₂ b y.1 y.2 : ℂ) *
          ∑ x₁ : (Fin m → Bool) × (Fin r → Bool),
            ∑ x₂ : (Fin m → Bool) × (Fin r → Bool),
              G (b, y) (false, x₁) * ρ x₁ x₂ * star (G (b, y) (false, x₂)) := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.diag_apply, alphaObservable, Matrix.diagonal_mul]
    congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner :
        ∑ b' : Bool, ∑ x₂ : (Fin m → Bool) × (Fin r → Bool),
          (G * (ketZeroProj ⊗ₖ ρ)) (b, y) (b', x₂) * Gᴴ (b', x₂) (b, y) =
        ∑ x₁ : (Fin m → Bool) × (Fin r → Bool),
          ∑ x₂ : (Fin m → Bool) × (Fin r → Bool),
            G (b, y) (false, x₁) * ρ x₁ x₂ * star (G (b, y) (false, x₂)) := by
      have hmul : ∀ b' x₂, (G * (ketZeroProj ⊗ₖ ρ)) (b, y) (b', x₂) =
          if b' = false then ∑ x₁, G (b, y) (false, x₁) * ρ x₁ x₂ else 0 := by
        intro b' x₂
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
        cases b' <;> simp [kroneckerMap_apply, ketZeroProj_apply]
      rw [Fintype.sum_bool]
      simp_rw [hmul, Matrix.conjTranspose_apply]
      simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_mul]
    exact hinner
  have hsum_b :
      ∀ y x₁ x₂ : (Fin m → Bool) × (Fin r → Bool),
        ∑ b : Bool, (if b then (-1 : ℂ) else 1) *
          (G (b, y) (false, x₁) * star (G (b, y) (false, x₂))) =
        (2 : ℂ)⁻¹ * (Q₁ y x₁ * star (Q₂ y x₂) + Q₂ y x₁ * star (Q₁ y x₂)) := by
    intro y x₁ x₂
    have hG1 : ∀ b x, G (b, y) (false, x) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Gate.hadamardMatrix b false * Q₁ y x +
          Gate.hadamardMatrix b true * Q₂ y x) := by
      intro b x
      rw [hGcol, h00, h10]
      ring
    have hG2 : ∀ b, star (G (b, y) (false, x₂)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Gate.hadamardMatrix b false * star (Q₁ y x₂) +
          Gate.hadamardMatrix b true * star (Q₂ y x₂)) := by
      intro b
      rw [hG1 b x₂, star_mul', star_add, star_mul', star_mul', hstar_had, hstar_had,
        Complex.star_def, Complex.conj_ofReal]
    simp_rw [hG1 _ x₁, hG2]
    have hexp : ∀ b : Bool,
        (if b then (-1 : ℂ) else 1) *
          ((((Real.sqrt 2)⁻¹ : ℝ) * (Gate.hadamardMatrix b false * Q₁ y x₁ +
              Gate.hadamardMatrix b true * Q₂ y x₁)) *
            (((Real.sqrt 2)⁻¹ : ℝ) * (Gate.hadamardMatrix b false * star (Q₁ y x₂) +
              Gate.hadamardMatrix b true * star (Q₂ y x₂)))) =
        (2 : ℂ)⁻¹ * (
          ((if b then (-1 : ℂ) else 1) *
            (Gate.hadamardMatrix b false * Gate.hadamardMatrix b false)) *
            (Q₁ y x₁ * star (Q₁ y x₂)) +
          ((if b then (-1 : ℂ) else 1) *
            (Gate.hadamardMatrix b false * Gate.hadamardMatrix b true)) *
            (Q₁ y x₁ * star (Q₂ y x₂)) +
          ((if b then (-1 : ℂ) else 1) *
            (Gate.hadamardMatrix b true * Gate.hadamardMatrix b false)) *
            (Q₂ y x₁ * star (Q₁ y x₂)) +
          ((if b then (-1 : ℂ) else 1) *
            (Gate.hadamardMatrix b true * Gate.hadamardMatrix b true)) *
            (Q₂ y x₁ * star (Q₂ y x₂))) := by
      intro b
      linear_combination
        (if b then (-1 : ℂ) else 1) *
          (Gate.hadamardMatrix b false * Q₁ y x₁ +
            Gate.hadamardMatrix b true * Q₂ y x₁) *
          (Gate.hadamardMatrix b false * star (Q₁ y x₂) +
            Gate.hadamardMatrix b true * star (Q₂ y x₂)) * hsq
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hadamard_pauliZ_hadamard_entry false false,
      hadamard_pauliZ_hadamard_entry false true,
      hadamard_pauliZ_hadamard_entry true false,
      hadamard_pauliZ_hadamard_entry true true]
    simp
  have htr_term : ∀ (A B : Matrix ((Fin m → Bool) × (Fin r → Bool))
      ((Fin m → Bool) × (Fin r → Bool)) ℂ),
      (ρ * (Aᴴ * Zk * B)).trace =
        ∑ y, ∑ x₁, ∑ x₂,
          (bitDotSign k₁ y.1 : ℂ) * (bitDotSign k₂ y.2 : ℂ) * ρ x₁ x₂ *
            (B y x₁ * star (A y x₂)) := by
    intro A B
    have hZk_entry : ∀ y z : (Fin m → Bool) × (Fin r → Bool),
        Zk y z = if y = z then (bitDotSign k₁ y.1 : ℂ) * (bitDotSign k₂ y.2 : ℂ) else 0 := by
      intro ⟨y₁, y₂⟩ ⟨z₁, z₂⟩
      simp only [Zk, kroneckerMap_apply, pauliZProd_apply, Prod.mk.injEq]
      by_cases h1 : y₁ = z₁ <;> by_cases h2 : y₂ = z₂ <;> simp [h1, h2]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    calc ∑ x₁, ∑ x₂, ρ x₁ x₂ * ∑ z, (∑ y, star (A y x₂) * Zk y z) * B z x₁
        = ∑ x₁, ∑ x₂, ∑ z, ∑ y, ρ x₁ x₂ * (star (A y x₂) * Zk y z * B z x₁) := by
            refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ x₁, ∑ x₂, ∑ y, ρ x₁ x₂ * (star (A y x₂) *
            ((bitDotSign k₁ y.1 : ℂ) * (bitDotSign k₂ y.2 : ℂ)) * B y x₁) := by
            refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp only [hZk_entry, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
              mem_univ, ↓reduceIte]
      _ = ∑ y, ∑ x₁, ∑ x₂,
            (bitDotSign k₁ y.1 : ℂ) * (bitDotSign k₂ y.2 : ℂ) * ρ x₁ x₂ *
              (B y x₁ * star (A y x₂)) := by
            conv_lhs =>
              arg 2; ext x₁
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x₁ _ ↦
              Finset.sum_congr rfl fun x₂ _ ↦ by ring
  have htrace :
      (alphaObservable i j i' j' k₁ k₂ * (G * (ketZeroProj ⊗ₖ ρ) * Gᴴ)).trace =
        ((bitDotSign i j * bitDotSign i' j' : ℝ) : ℂ) *
          ((2 : ℂ)⁻¹ * ((ρ * (Q₁ᴴ * Zk * Q₂)).trace +
            (ρ * (Q₂ᴴ * Zk * Q₁)).trace)) := by
    rw [hstep1]
    have hrearr :
        (∑ b : Bool, ∑ y : (Fin m → Bool) × (Fin r → Bool),
          (alphaSign i j i' j' k₁ k₂ b y.1 y.2 : ℂ) *
            ∑ x₁ : (Fin m → Bool) × (Fin r → Bool),
              ∑ x₂ : (Fin m → Bool) × (Fin r → Bool),
                G (b, y) (false, x₁) * ρ x₁ x₂ * star (G (b, y) (false, x₂))) =
        ((bitDotSign i j * bitDotSign i' j' : ℝ) : ℂ) *
          ∑ y : (Fin m → Bool) × (Fin r → Bool),
            ∑ x₁ : (Fin m → Bool) × (Fin r → Bool),
              ∑ x₂ : (Fin m → Bool) × (Fin r → Bool),
                (bitDotSign k₁ y.1 : ℂ) * (bitDotSign k₂ y.2 : ℂ) * ρ x₁ x₂ *
                  (∑ b : Bool, (if b then (-1 : ℂ) else 1) *
                    (G (b, y) (false, x₁) * star (G (b, y) (false, x₂)))) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [alphaSign]
      push_cast
      cases b <;> simp <;> ring
    rw [hrearr]
    congr 1
    simp_rw [hsum_b]
    rw [htr_term Q₁ Q₂, htr_term Q₂ Q₁, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    ring
  have hZk_herm : Zk.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      (pauliZProd_isHermitian k₁).eq, (pauliZProd_isHermitian k₂).eq]
  have hconj : (ρ * (Q₂ᴴ * Zk * Q₁)).trace = star (ρ * (Q₁ᴴ * Zk * Q₂)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ.eq, hZk_herm.eq,
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htrace, hconj]
  have hadd : (ρ * (Q₁ᴴ * Zk * Q₂)).trace + star (ρ * (Q₁ᴴ * Zk * Q₂)).trace =
      (2 : ℂ) * ((ρ * (Q₁ᴴ * Zk * Q₂)).trace.re : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
    push_cast
    rfl
  rw [hadd]
  have hsimp :
      ((bitDotSign i j * bitDotSign i' j' : ℝ) : ℂ) *
        ((2 : ℂ)⁻¹ * (2 * ((ρ * (Q₁ᴴ * Zk * Q₂)).trace.re : ℂ))) =
      (((bitDotSign i j * bitDotSign i' j') * (ρ * (Q₁ᴴ * Zk * Q₂)).trace.re : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsimp, Complex.ofReal_re]

/-- Core algebraic identity for Appendix A & Eq. `(\ref{B1})` (`main.tex:700, 714`):
for any Hermitian matrix `ρ` (in particular any density matrix), the expectation of `A` after
applying `circuitAB` to `|0⟩⟨0| ⊗ ρ` equals the cross term `q(i, j, i', j', k)`. -/
theorem trace_alphaObservable_circuitAB {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    {ρ : Matrix ((Fin m → Bool) × (Fin r → Bool)) ((Fin m → Bool) × (Fin r → Bool)) ℂ}
    (hρ : ρ.IsHermitian)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (i j i' j' : Fin D → Bool) :
    let G := circuitAB (d.decompV i) (d.decompV i') (d.decompW j) (d.decompW j')
    (alphaObservable i j i' j' k₁ k₂ * (G.val * (ketZeroProj ⊗ₖ ρ) * G.valᴴ)).trace.re =
      d.crossTerm ρ k₁ k₂ i j i' j' := by
  intro G
  refine trace_alphaObservable_of_col G.val (d.decompQ i j).val (d.decompQ i' j').val
    ρ hρ k₁ k₂ i j i' j' fun b ⟨y₁, y₂⟩ ⟨x₁, x₂⟩ ↦ ?_
  have h := circuitAB_apply (d.decompV i) (d.decompV i') (d.decompW j) (d.decompW j')
    b false y₁ x₁ y₂ x₂
  simpa [G, BipartiteCZDecomp.decompQ, kronUnitary_val, kroneckerMap_apply,
    Unitary.coe_star, star_eq_conjTranspose] using h

/-- Appendix A pure-state corollary (Eq. `(\ref{appa1})`, `main.tex:696`):
for any pure state `|ψ⟩`, the expectation of `α` equals
`(-1)^{i·j + i'·j'} Re[⟨ψ| Q_{i,j}† Z_k Q_{i',j'} |ψ⟩]`. -/
theorem expect_alpha_pureState {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (ψ : EuclideanSpace ℂ ((Fin m → Bool) × (Fin r → Bool)))
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (i j i' j' : Fin D → Bool) :
    let G := circuitAB (d.decompV i) (d.decompV i') (d.decompW j) (d.decompW j')
    (alphaObservable i j i' j' k₁ k₂ *
      (G.val * (ketZeroProj ⊗ₖ pureState ψ) * G.valᴴ)).trace.re =
      (bitDotSign i j * bitDotSign i' j') *
        (star ψ.ofLp ⬝ᵥ
          (((d.decompQ i j).valᴴ *
            ((pauliZProd k₁).val ⊗ₖ (pauliZProd k₂).val) *
            (d.decompQ i' j').val) *ᵥ ψ.ofLp)).re := by
  intro G
  rw [trace_alphaObservable_circuitAB d (posSemidef_pureState ψ).isHermitian]
  rw [BipartiteCZDecomp.crossTerm]
  congr 2
  rw [Matrix.trace_mul_comm, trace_mul_pureState_eq_dotProduct]

end Papers.arxiv_2109_14928
