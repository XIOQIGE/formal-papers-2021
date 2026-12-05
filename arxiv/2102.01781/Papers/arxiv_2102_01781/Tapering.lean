module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. J. P. T. de Keijzer, V. E. Colussi, B.
   Škorić, S. J. J. M. F. Kokkelmans, "Optimization of the Variational Quantum Eigensolver for
   Quantum Chemistry Applications", arXiv:2102.01781, https://arxiv.org/abs/2102.01781, DOI:
   https://doi.org/10.1116/5.0076435. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01781.Clifford

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Tactic.Ring

/-!
# Qubit Tapering, Block Diagonalization, and Concrete 4-Qubit Witness

This module formalizes the qubit-tapering / block-diagonalization step concluding Section 4
(`main.tex`, lines 276 and 478) of de Keijzer, Colussi, Škorić,
and Kokkelmans (`arXiv:2102.01781`), reducing a transformed Hamiltonian `H' = Ũᴴ H Ũ` commuting
with `σ^x_{m - r + 1}, …, σ^x_m` to `2^r` decoupled `(m - r)`-qubit Hamiltonians
`taperedHamiltonian hr H' s` by replacing `σ^x_{m - r + j}` with its `±1` eigenvalues, together
with an unconditional 4-qubit → 2-qubit non-degenerate witness (`S = ⟨Z₀ Z₁, Z₂ Z₃⟩`, matching
`main.tex:528`).

## Main definitions

* `Papers.«arxiv-2102.01781».splitBitVec`, `joinBitVec`, `splitBitVecEquiv`: bitstring splitting
  between the `m - r` kept qubits and the `r` tapered qubits.
* `Papers.«arxiv-2102.01781».xEigenKet`, `tensorVec`: `X`-eigenbasis states `|s⟩_X` and tensor
  product states `|ψ⟩ ⊗ |s⟩_X`.
* `Papers.«arxiv-2102.01781».taperedHamiltonian`: eigenvalue-replaced `(m - r)`-qubit tapered
  Hamiltonian `H'_s` for symmetry sector `s : Fin r → Bool`.

## Main results

* `Papers.«arxiv-2102.01781».commute_pauliWord_sigmaX_iff`: a Pauli word commutes with `σ^x_k`
  iff its `k`-th factor is `I` or `X` (`main.tex:276`).
* `Papers.«arxiv-2102.01781».tapered_action_eq`, `tapered_pauliWord_eq`, `tapered_isHermitian`:
  exact block diagonalization, eigenvalue replacement on Pauli words, and Hermiticity preservation.
* `Papers.«arxiv-2102.01781».z2_qubit_tapering_theorem`: end-to-end constructive `ℤ₂` qubit
  tapering theorem combining `stabilizer_generator_bound`, `theorem_five`, `exists_repairedU_last`,
  and `tapered_action_eq`.
* `Papers.«arxiv-2102.01781».witness_four_qubit_two_symmetries`: concrete 4-qubit → 2-qubit
  non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2102_01781

open Matrix Finset

/-! ### Qubit tapering / block-diagonalization on the last `r` qubits (`main.tex:276, 478`) -/

/-- A phase-free Pauli word `pauliWord w` commutes with `σ^x_k` iff its `k`-th factor is `I` or `X`
(`main.tex:276`). -/
theorem commute_pauliWord_sigmaX_iff {m : ℕ} (w : Fin m → PauliLabel) (k : Fin m) :
    Commute (pauliWord w) (sigmaX k) ↔ w k = .I ∨ w k = .X := by
  have h : Commute (pauliWord w) (sigmaX k) ↔
      Commute (mkPauliElem 0 w) (sigmaElem k .X) := by
    constructor
    · intro hc
      apply pauliMat_injective
      simpa [pauliMat_mul, mkPauliElem_coe, sigmaElem_coe] using hc.eq
    · intro hc
      rw [Commute, SemiconjBy]
      have hm := congrArg pauliMat hc
      simpa [pauliMat_mul, mkPauliElem_coe, sigmaElem_coe] using hm
  rw [h, commute_pauliElem_iff, symplecticProd_apply, pauliToVec_sigmaElem_X,
    dotProduct_zero, zero_add]
  have hdot : (pauliToVec (mkPauliElem 0 w)).2 ⬝ᵥ Pi.single k (1 : ZMod 2) =
      (w k).equivBits.2 := by
    rw [dotProduct, Finset.sum_eq_single k]
    · rw [Pi.single_eq_same, mul_one, pauliToVec_snd, pauliWordOf_mkPauliElem]
    · intro j _ hjk; rw [Pi.single_eq_of_ne hjk, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hdot]
  cases w k <;> simp

/-- Split an `m`-qubit bitstring into its first `m - r` bits and last `r` bits (`r ≤ m`). -/
def splitBitVec {m r : ℕ} (hr : r ≤ m) (u : Fin m → Bool) :
    (Fin (m - r) → Bool) × (Fin r → Bool) :=
  (fun a ↦ u ⟨a.1, by omega⟩, fun b ↦ u ⟨m - r + b.1, by omega⟩)

/-- Join an `(m - r)`-qubit bitstring and an `r`-qubit bitstring into an `m`-qubit bitstring. -/
def joinBitVec {m r : ℕ} (hr : r ≤ m) (a : Fin (m - r) → Bool) (b : Fin r → Bool) :
    Fin m → Bool :=
  fun k ↦ if hk : k.1 < m - r then a ⟨k.1, hk⟩ else b ⟨k.1 - (m - r), by omega⟩

/-- `splitBitVec` and `joinBitVec` form an equivalence `(Fin m → Bool) ≃ ...`. -/
def splitBitVecEquiv {m r : ℕ} (hr : r ≤ m) :
    (Fin m → Bool) ≃ (Fin (m - r) → Bool) × (Fin r → Bool) where
  toFun := splitBitVec hr
  invFun p := joinBitVec hr p.1 p.2
  left_inv u := by
    funext k
    simp only [joinBitVec, splitBitVec]
    split_ifs with hk
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    ext k
    · simp only [splitBitVec, joinBitVec, k.isLt, ↓reduceDIte]
    · simp only [splitBitVec, joinBitVec]
      have hnot : ¬ (m - r + k.1 < m - r) := by omega
      rw [dite_eq_right hnot]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- `joinBitVec` distributes over XOR addition of bitstrings. -/
theorem joinBitVec_add {m r : ℕ} (hr : r ≤ m)
    (a₁ a₂ : Fin (m - r) → Bool) (b₁ b₂ : Fin r → Bool) :
    joinBitVec hr (a₁ + a₂) (b₁ + b₂) = joinBitVec hr a₁ b₁ + joinBitVec hr a₂ b₂ := by
  funext k
  simp only [joinBitVec, Pi.add_apply]
  split_ifs <;> rfl

/-- Unnormalized `X`-eigenbasis state `|s⟩_X` on `r` qubits (`s : Fin r → Bool`), satisfying
`σ^x_j |s⟩_X = (-1)^{s_j} |s⟩_X` for every `j : Fin r`. -/
def xEigenKet {r : ℕ} (s : Fin r → Bool) : (Fin r → Bool) → ℂ :=
  fun y ↦ (Cslib.BitString.signVal (s ⬝ᵥ y) : ℂ)

/-- Tensor product of an `(m - r)`-qubit state `ψ` and an `r`-qubit state `φ`. -/
def tensorVec {m r : ℕ} (hr : r ≤ m) (ψ : (Fin (m - r) → Bool) → ℂ)
    (φ : (Fin r → Bool) → ℂ) : (Fin m → Bool) → ℂ :=
  fun u ↦ ψ (splitBitVec hr u).1 * φ (splitBitVec hr u).2

/-- `tensorVec hr ψ (xEigenKet s)` is a simultaneous eigenvector of `σ^x_{m - r + j}` with
eigenvalue `(-1)^{s_j}`. -/
theorem sigmaX_last_mulVec_tensorVec {m r : ℕ} (hr : r ≤ m)
    (ψ : (Fin (m - r) → Bool) → ℂ) (s : Fin r → Bool) (j : Fin r) :
    sigmaX ⟨m - r + j.1, by omega⟩ *ᵥ tensorVec hr ψ (xEigenKet s) =
      (Cslib.BitString.signVal (s j) : ℂ) • tensorVec hr ψ (xEigenKet s) := by
  ext u
  rw [sigmaX_eq_pauliXPow, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (u + Pi.single ⟨m - r + j.1, by omega⟩ true)]
  · rw [Cslib.Quantum.pauliXPow_apply, ite_eq_left rfl, one_mul, tensorVec, tensorVec]
    have hfst : (splitBitVec hr (u + Pi.single ⟨m - r + j.1, by omega⟩ true)).1 =
        (splitBitVec hr u).1 := by
      funext a
      have hne : (⟨a.1, by omega⟩ : Fin m) ≠ ⟨m - r + j.1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [splitBitVec, Pi.add_apply, Pi.single_eq_of_ne hne]
    have hsnd : (splitBitVec hr (u + Pi.single ⟨m - r + j.1, by omega⟩ true)).2 =
        (splitBitVec hr u).2 + Pi.single j true := by
      funext b
      simp only [splitBitVec, Pi.add_apply]
      by_cases hbj : b = j
      · subst hbj; simp [Pi.single_eq_same]
      · have hne : (⟨m - r + b.1, by omega⟩ : Fin m) ≠ ⟨m - r + j.1, by omega⟩ := by
          intro h; apply hbj; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        simp [Pi.single_eq_of_ne hbj, Pi.single_eq_of_ne hne]
    rw [hfst, hsnd, xEigenKet, xEigenKet, dotProduct_add]
    have hdot : s ⬝ᵥ Pi.single j true = s j := by
      rw [dotProduct, Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]; cases s j <;> rfl
      · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hdot]
    have hxor : (Cslib.BitString.signVal ((s ⬝ᵥ (splitBitVec hr u).2) + s j) : ℂ) =
        Cslib.BitString.signVal (s ⬝ᵥ (splitBitVec hr u).2) * Cslib.BitString.signVal (s j) := by
      exact_mod_cast Cslib.BitString.signVal_xor _ _
    rw [hxor]
    ring
  · intro w _ hw
    rw [Cslib.Quantum.pauliXPow_apply, ite_eq_right hw, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Reduced `(m - r)`-qubit tapered Hamiltonian `H'_s` (`main.tex:478`) corresponding to eigenvalue
sector `s : Fin r → Bool` (`±1` eigenvalues of `σ^x_{m - r + 1}, …, σ^x_m`). -/
def taperedHamiltonian {m r : ℕ} (hr : r ≤ m)
    (H' : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (s : Fin r → Bool) :
    Matrix (Fin (m - r) → Bool) (Fin (m - r) → Bool) ℂ :=
  fun a b ↦ ∑ y : Fin r → Bool,
    (Cslib.BitString.signVal (s ⬝ᵥ y) : ℂ) * H' (joinBitVec hr a 0) (joinBitVec hr b y)

private theorem shift_invariance_of_commute_sigmaX_last {m r : ℕ} (hr : r ≤ m)
    {H' : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hcomm : ∀ j : Fin r, H' * sigmaX ⟨m - r + j.1, by omega⟩ =
      sigmaX ⟨m - r + j.1, by omega⟩ * H')
    (t : Fin r → Bool) (a b : Fin (m - r) → Bool) (x z : Fin r → Bool) :
    H' (joinBitVec hr a (x + t)) (joinBitVec hr b (z + t)) =
      H' (joinBitVec hr a x) (joinBitVec hr b z) := by
  have hsingle : ∀ (j : Fin r) (u v : Fin m → Bool),
      H' (u + Pi.single ⟨m - r + j.1, by omega⟩ true)
        (v + Pi.single ⟨m - r + j.1, by omega⟩ true) = H' u v := by
    intro j u v
    have hc := congrFun (congrFun (hcomm j) u) (v + Pi.single ⟨m - r + j.1, by omega⟩ true)
    rw [sigmaX_eq_pauliXPow, Matrix.mul_apply, Matrix.mul_apply] at hc
    rw [Finset.sum_eq_single v] at hc
    · rw [Finset.sum_eq_single (u + Pi.single ⟨m - r + j.1, by omega⟩ true)] at hc
      · simp only [Cslib.Quantum.pauliXPow_apply, ↓reduceIte, mul_one, one_mul] at hc
        exact hc.symm
      · intro w _ hw
        rw [Cslib.Quantum.pauliXPow_apply, ite_eq_right hw, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hw
      have hne : v + Pi.single ⟨m - r + j.1, by omega⟩ true ≠
          w + Pi.single ⟨m - r + j.1, by omega⟩ true := by
        intro heq
        have h' := congrArg (fun p ↦ p + Pi.single ⟨m - r + j.1, by omega⟩ true) heq
        simp only [Cslib.BitString.add_cancel_right] at h'
        exact hw h'.symm
      rw [Cslib.Quantum.pauliXPow_apply, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  classical
  have hfin : ∀ (S : Finset (Fin r)) (x z : Fin r → Bool),
      H' (joinBitVec hr a (x + ∑ j ∈ S, Pi.single j true))
        (joinBitVec hr b (z + ∑ j ∈ S, Pi.single j true)) =
        H' (joinBitVec hr a x) (joinBitVec hr b z) := by
    intro S
    induction S using Finset.induction with
    | empty => intro x z; simp
    | insert j S hj ih =>
      intro x z
      rw [Finset.sum_insert hj, ← add_assoc, ← add_assoc]
      have hjoin : ∀ (c : Fin (m - r) → Bool) (y : Fin r → Bool),
          joinBitVec hr c (y + Pi.single j true) =
            joinBitVec hr c y + Pi.single ⟨m - r + j.1, by omega⟩ true := by
        intro c y
        funext k
        simp only [joinBitVec, Pi.add_apply]
        split_ifs with hk
        · have hne : k ≠ ⟨m - r + j.1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [Pi.single_eq_of_ne hne]
        · by_cases hkj : (⟨k.1 - (m - r), by omega⟩ : Fin r) = j
          · have hkj_val : k.1 - (m - r) = j.1 := congrArg Fin.val hkj
            have hkeq : k = ⟨m - r + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hkj, hkeq, Pi.single_eq_same, Pi.single_eq_same]
          · have hne : k ≠ ⟨m - r + j.1, by omega⟩ := by
              intro h
              apply hkj
              have hval : k.1 = m - r + j.1 := congrArg Fin.val h
              exact Fin.ext (by dsimp; omega)
            rw [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hne]
      rw [add_right_comm x (Pi.single j true), add_right_comm z (Pi.single j true),
        hjoin, hjoin, hsingle j]
      exact ih x z
  have ht_eq : t = ∑ j ∈ Finset.univ.filter (fun j ↦ t j = true), Pi.single j true := by
    funext k
    rw [Finset.sum_apply]
    by_cases htk : t k = true
    · rw [Finset.sum_eq_single k]
      · rw [Pi.single_eq_same, htk]
      · intro j _ hjk; exact Pi.single_eq_of_ne (Ne.symm hjk) _
      · intro hk; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, htk⟩) hk
    · have htf : t k = false := Bool.eq_false_iff.mpr htk
      rw [htf]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : k ≠ j := fun h ↦ htk (h ▸ (Finset.mem_filter.mp hj).2)
      exact Pi.single_eq_of_ne hne _
  conv_lhs => rw [ht_eq]
  exact hfin _ x z

/-- Block-diagonalization / tapering action theorem (`main.tex:478`): if `H'` commutes with
`σ^x_{m - r + 1}, …, σ^x_m`, then on each simultaneous `X`-eigenspace `|s⟩_X`, `H'` acts as
the `(m - r)`-qubit tapered Hamiltonian `taperedHamiltonian hr H' s`. -/
theorem tapered_action_eq {m r : ℕ} (hr : r ≤ m)
    {H' : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hcomm : ∀ j : Fin r, H' * sigmaX ⟨m - r + j.1, by omega⟩ =
      sigmaX ⟨m - r + j.1, by omega⟩ * H')
    (s : Fin r → Bool) (ψ : (Fin (m - r) → Bool) → ℂ) :
    H' *ᵥ tensorVec hr ψ (xEigenKet s) =
      tensorVec hr (taperedHamiltonian hr H' s *ᵥ ψ) (xEigenKet s) := by
  ext u
  let a := (splitBitVec hr u).1
  let x := (splitBitVec hr u).2
  have hu : u = joinBitVec hr a x := ((splitBitVecEquiv hr).left_inv u).symm
  rw [Matrix.mulVec, dotProduct, tensorVec]
  change (∑ w : Fin m → Bool, H' u w * tensorVec hr ψ (xEigenKet s) w) =
    (taperedHamiltonian hr H' s *ᵥ ψ) a * xEigenKet s x
  rw [Fintype.sum_equiv (splitBitVecEquiv hr) _
      (fun p : (Fin (m - r) → Bool) × (Fin r → Bool) ↦
        H' (joinBitVec hr a x) (joinBitVec hr p.1 p.2) * (ψ p.1 * xEigenKet s p.2))
      (fun w ↦ by
        simp only [splitBitVecEquiv, Equiv.coe_fn_mk, tensorVec, ← hu]
        have hw : joinBitVec hr (splitBitVec hr w).1 (splitBitVec hr w).2 = w :=
          (splitBitVecEquiv hr).left_inv w
        rw [hw])]
  rw [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [taperedHamiltonian, Finset.sum_mul, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight x) _ _ fun z ↦ ?_
  simp only [Equiv.coe_addRight, xEigenKet]
  have hshift := shift_invariance_of_commute_sigmaX_last hr hcomm x a b x z
  rw [Cslib.BitString.add_self] at hshift
  rw [← hshift, dotProduct_add]
  have hxor : (Cslib.BitString.signVal (s ⬝ᵥ z + s ⬝ᵥ x) : ℂ) =
      Cslib.BitString.signVal (s ⬝ᵥ z) * Cslib.BitString.signVal (s ⬝ᵥ x) := by
    exact_mod_cast Cslib.BitString.signVal_xor _ _
  have hsq : (Cslib.BitString.signVal (s ⬝ᵥ x) : ℂ) * Cslib.BitString.signVal (s ⬝ᵥ x) = 1 := by
    exact_mod_cast Cslib.BitString.signVal_mul_self _
  rw [hxor]
  calc H' (joinBitVec hr a 0) (joinBitVec hr b (z + x)) *
          (ψ b * (Cslib.BitString.signVal (s ⬝ᵥ z) : ℂ))
      = H' (joinBitVec hr a 0) (joinBitVec hr b (z + x)) *
          (ψ b * (Cslib.BitString.signVal (s ⬝ᵥ z) : ℂ)) *
          ((Cslib.BitString.signVal (s ⬝ᵥ x) : ℂ) * Cslib.BitString.signVal (s ⬝ᵥ x)) := by
        rw [hsq, mul_one]
    _ = (Cslib.BitString.signVal (s ⬝ᵥ z) : ℂ) * Cslib.BitString.signVal (s ⬝ᵥ x) *
          H' (joinBitVec hr a 0) (joinBitVec hr b (z + x)) * ψ b *
          Cslib.BitString.signVal (s ⬝ᵥ x) := by ring

/-- Eigenvalue replacement on individual Pauli words (`main.tex:276, 478`): if `pauliWord w`
commutes with `σ^x_{m - r + 1}, …, σ^x_m` (so its last `r` factors are `I` or `X`), then
`taperedHamiltonian hr (pauliWord w) s` replaces each `I ↦ 1` and `X ↦ (-1)^{s_j}` on the last
`r` qubits. -/
theorem tapered_pauliWord_eq {m r : ℕ} (hr : r ≤ m) (w : Fin m → PauliLabel)
    (hcomm : ∀ j : Fin r, Commute (pauliWord w) (sigmaX ⟨m - r + j.1, by omega⟩))
    (s : Fin r → Bool) :
    taperedHamiltonian hr (pauliWord w) s =
      (∏ j : Fin r, if w ⟨m - r + j.1, by omega⟩ = .X
          then (Cslib.BitString.signVal (s j) : ℂ) else 1) •
        pauliWord (fun a : Fin (m - r) ↦ w ⟨a.1, by omega⟩) := by
  ext a b
  rw [taperedHamiltonian, Matrix.smul_apply, smul_eq_mul]
  let y₀ : Fin r → Bool := fun j ↦ decide (w ⟨m - r + j.1, by omega⟩ = .X)
  have hentry : ∀ y : Fin r → Bool,
      pauliWord w (joinBitVec hr a 0) (joinBitVec hr b y) =
        if y = y₀ then pauliWord (fun c : Fin (m - r) ↦ w ⟨c.1, by omega⟩) a b else 0 := by
    intro y
    rw [pauliWord_apply, pauliWord_apply]
    let eFin : Fin (m - r) ⊕ Fin r ≃ Fin m :=
      finSumFinEquiv.trans (finCongr (by omega : (m - r) + r = m))
    rw [← Fintype.prod_equiv eFin
        (fun idx : Fin (m - r) ⊕ Fin r ↦
          (w (eFin idx)).toMatrix (joinBitVec hr a 0 (eFin idx)) (joinBitVec hr b y (eFin idx)))
        _ (fun _ ↦ rfl)]
    rw [Fintype.prod_sum_type]
    have hleft :
        (∏ c : Fin (m - r),
          (w (eFin (Sum.inl c))).toMatrix (joinBitVec hr a 0 (eFin (Sum.inl c)))
            (joinBitVec hr b y (eFin (Sum.inl c)))) =
          ∏ c : Fin (m - r), (w ⟨c.1, by omega⟩).toMatrix (a c) (b c) := by
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      have he : eFin (Sum.inl c) = ⟨c.1, by omega⟩ := by
        apply Fin.ext; simp [eFin]
      rw [he, joinBitVec, joinBitVec, dite_eq_left c.isLt, dite_eq_left c.isLt]
    have hright :
        (∏ j : Fin r,
          (w (eFin (Sum.inr j))).toMatrix (joinBitVec hr a 0 (eFin (Sum.inr j)))
            (joinBitVec hr b y (eFin (Sum.inr j)))) =
          if y = y₀ then 1 else 0 := by
      have hfac : ∀ j : Fin r,
          (w (eFin (Sum.inr j))).toMatrix (joinBitVec hr a 0 (eFin (Sum.inr j)))
            (joinBitVec hr b y (eFin (Sum.inr j))) = if y j = y₀ j then 1 else 0 := by
        intro j
        have he : eFin (Sum.inr j) = ⟨m - r + j.1, by omega⟩ := by
          apply Fin.ext; simp [eFin]
        have hnot : ¬ (m - r + j.1 < m - r) := by omega
        have hsub : (⟨(m - r + j.1) - (m - r), by omega⟩ : Fin r) = j := by
          apply Fin.ext; dsimp; omega
        rw [he, joinBitVec, joinBitVec, dite_eq_right hnot, dite_eq_right hnot, hsub]
        have hIX := (commute_pauliWord_sigmaX_iff w ⟨m - r + j.1, by omega⟩).mp (hcomm j)
        have h0 : (0 : Bool) = false := rfl
        rcases hIX with hI | hX
        · rw [hI, PauliLabel.toMatrix_I]
          simp only [y₀, hI, Pi.zero_apply, h0]
          cases y j <;> simp
        · rw [hX, PauliLabel.toMatrix_X]
          simp only [y₀, hX, Pi.zero_apply, h0]
          cases y j <;> simp
      simp only [hfac]
      by_cases hy : y = y₀
      · subst hy; simp
      · rw [ite_eq_right hy]
        have hex : ∃ j : Fin r, y j ≠ y₀ j := by
          by_contra hall; push Not at hall; exact hy (funext hall)
        rcases hex with ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
    rw [hleft, hright]
    split_ifs <;> simp
  simp only [hentry]
  rw [Finset.sum_eq_single y₀]
  · rw [ite_eq_left rfl]
    congr 1
    have hprod : ∀ S : Finset (Fin r),
        (Cslib.BitString.signVal (∑ j ∈ S, s j * y₀ j) : ℂ) =
          ∏ j ∈ S, if w ⟨m - r + j.1, by omega⟩ = .X
            then (Cslib.BitString.signVal (s j) : ℂ) else 1 := by
      intro S
      classical
      induction S using Finset.induction with
      | empty =>
        change (Cslib.BitString.signVal false : ℂ) = 1
        simp [Cslib.BitString.signVal]
      | insert j S hj ih =>
        rw [Finset.sum_insert hj, Finset.prod_insert hj]
        have hxor : (Cslib.BitString.signVal (s j * y₀ j + ∑ i ∈ S, s i * y₀ i) : ℂ) =
            Cslib.BitString.signVal (s j * y₀ j) *
              Cslib.BitString.signVal (∑ i ∈ S, s i * y₀ i) := by
          exact_mod_cast Cslib.BitString.signVal_xor _ _
        rw [hxor, ih]
        congr 1
        by_cases hX : w ⟨m - r + j.1, by omega⟩ = .X
        · have hyj : y₀ j = true := by simp [y₀, hX]
          rw [ite_eq_left hX, hyj]
          have hm : s j * true = s j := by cases s j <;> rfl
          rw [hm]
        · have hyj : y₀ j = false := by simp [y₀, hX]
          rw [ite_eq_right hX, hyj]
          have hm : s j * false = false := by cases s j <;> rfl
          rw [hm, Cslib.BitString.signVal_false, Complex.ofReal_one]
    exact hprod Finset.univ
  · intro y _ hy; rw [ite_eq_right hy, mul_zero]
  · intro h; exact absurd (Finset.mem_univ y₀) h

/-- `taperedHamiltonian hr H' s` preserves Hermiticity whenever `H'` is Hermitian and commutes
with `σ^x_{m - r + 1}, …, σ^x_m`. -/
theorem tapered_isHermitian {m r : ℕ} (hr : r ≤ m)
    {H' : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hH' : H'.IsHermitian)
    (hcomm : ∀ j : Fin r, H' * sigmaX ⟨m - r + j.1, by omega⟩ =
      sigmaX ⟨m - r + j.1, by omega⟩ * H')
    (s : Fin r → Bool) :
    (taperedHamiltonian hr H' s).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, taperedHamiltonian, taperedHamiltonian, star_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsign : star (Cslib.BitString.signVal (s ⬝ᵥ y) : ℂ) =
      (Cslib.BitString.signVal (s ⬝ᵥ y) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hshift := shift_invariance_of_commute_sigmaX_last hr hcomm y a b y 0
  rw [zero_add, Cslib.BitString.add_self] at hshift
  have hherm : star (H' (joinBitVec hr b 0) (joinBitVec hr a y)) =
      H' (joinBitVec hr a y) (joinBitVec hr b 0) := by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun hH'.eq (joinBitVec hr a y)) (joinBitVec hr b 0)
  rw [star_mul', hsign, hherm, ← hshift, mul_comm]

/-- End-to-end constructive `ℤ₂` qubit tapering theorem (`main.tex`, Section 4):
given any `m`-qubit Hamiltonian `H` and any symmetry group `S = ⟨τ₁, …, τ_r⟩ ≤ P_m` commuting
with `H` (with `r` independent generators), there exist a reduction triple `T` (`r ≤ m`), a
Clifford unitary `U ∈ U(2^m)`, and `2^r` reduced `(m - r)`-qubit Hamiltonians `H_s` such that:
1. `U σ^x_{m - r + i} Uᴴ = T.gen i` for all `i : Fin r`,
2. `H' := Uᴴ H U` commutes with `σ^x_{m - r + i}` for all `i : Fin r`,
3. `H'` acts as `H_s` on the `X`-eigenspace `|s⟩_X` of the last `r` qubits, and
4. `U |ψ⟩ ⊗ |s⟩_X` is a simultaneous eigenvector of every `T.gen i` with eigenvalue `(-1)^{s_i}`.
-/
theorem z2_qubit_tapering_theorem {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (τ : Fin r → pauliGroupSubgroup m)
    (hcl : Subgroup.closure (Set.range τ) = S)
    (hind : LinearIndependent (ZMod 2) (fun k ↦ pauliToVec (τ k)))
    (H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hH_comm : ∀ g ∈ S, pauliMat g * H = H * pauliMat g) :
    ∃ (hrm : r ≤ m) (T : ReductionTriple m r r S)
      (U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
      (Hred : (Fin r → Bool) → Matrix (Fin (m - r) → Bool) (Fin (m - r) → Bool) ℂ),
      SatisfiesPi T ∧
      U ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ ∧
      (∀ i : Fin r, U * sigmaX ⟨m - r + i.1, by omega⟩ * Uᴴ = pauliMat (T.gen i)) ∧
      (∀ i : Fin r, (Uᴴ * H * U) * sigmaX ⟨m - r + i.1, by omega⟩ =
        sigmaX ⟨m - r + i.1, by omega⟩ * (Uᴴ * H * U)) ∧
      (∀ (s : Fin r → Bool) (ψ : (Fin (m - r) → Bool) → ℂ),
        (Uᴴ * H * U) *ᵥ tensorVec hrm ψ (xEigenKet s) =
          tensorVec hrm (Hred s *ᵥ ψ) (xEigenKet s)) ∧
      (∀ (s : Fin r → Bool) (ψ : (Fin (m - r) → Bool) → ℂ) (i : Fin r),
        pauliMat (T.gen i) *ᵥ (U *ᵥ tensorVec hrm ψ (xEigenKet s)) =
          (Cslib.BitString.signVal (s i) : ℂ) • (U *ᵥ tensorVec hrm ψ (xEigenKet s))) := by
  have hrm : r ≤ m :=
    stabilizer_generator_bound hS τ (fun k ↦ hcl ▸ Subgroup.subset_closure ⟨k, rfl⟩) hind
  rcases theorem_five hS τ hcl hind r le_rfl with ⟨T, hPi⟩
  rcases exists_repairedU_last hS T hPi hrm with ⟨U, hU, hconj⟩
  have hcomm_H' : ∀ i : Fin r, (Uᴴ * H * U) * sigmaX ⟨m - r + i.1, by omega⟩ =
      sigmaX ⟨m - r + i.1, by omega⟩ * (Uᴴ * H * U) := fun i ↦
    transformed_commute_sigmaX hU (hconj i) (hH_comm (T.gen i) (T.gen_mem i)).symm
  refine ⟨hrm, T, U, fun s ↦ taperedHamiltonian hrm (Uᴴ * H * U) s, hPi, hU, hconj, hcomm_H',
    fun s ψ ↦ tapered_action_eq hrm hcomm_H' s ψ, ?_⟩
  intro s ψ i
  have hU1 : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  calc pauliMat (T.gen i) *ᵥ (U *ᵥ tensorVec hrm ψ (xEigenKet s))
      = (U * sigmaX ⟨m - r + i.1, by omega⟩ * Uᴴ * U) *ᵥ tensorVec hrm ψ (xEigenKet s) := by
        rw [← Matrix.mulVec_mulVec, hconj i]
    _ = U *ᵥ (sigmaX ⟨m - r + i.1, by omega⟩ *ᵥ tensorVec hrm ψ (xEigenKet s)) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hU1, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    _ = (Cslib.BitString.signVal (s i) : ℂ) • (U *ᵥ tensorVec hrm ψ (xEigenKet s)) := by
        rw [sigmaX_last_mulVec_tensorVec, Matrix.mulVec_smul]

/-! ### Non-degenerate 4-qubit → 2-qubit joint-hypothesis witness (`main.tex:528`, H₂ parity) -/

/-- Concrete 4-qubit spin-parity generators `τ₀ = Z₀ Z₁`, `τ₁ = Z₂ Z₃` modeling the 4-qubit →
2-qubit reduction of `H₂` (`main.tex:528`). -/
noncomputable def h2ParityGen : Fin 2 → pauliGroupSubgroup 4 :=
  ![mkPauliElem 0 ![.Z, .Z, .I, .I], mkPauliElem 0 ![.I, .I, .Z, .Z]]

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem_five` and
`z2_qubit_tapering_theorem` on 4 qubits with `r = 2` commuting `ℤ₂` symmetries and a nontrivial
non-diagonal commuting Hamiltonian `H = X₀ X₁ + Z₂ Z₃`. -/
theorem witness_four_qubit_two_symmetries :
    let S := Subgroup.closure (Set.range h2ParityGen)
    let H : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ :=
      pauliWord ![.X, .X, .I, .I] + pauliWord ![.I, .I, .Z, .Z]
    IsSymmetryGroup S ∧
    LinearIndependent (ZMod 2) (fun k ↦ pauliToVec (h2ParityGen k)) ∧
    (∀ g ∈ S, pauliMat g * H = H * pauliMat g) := by
  intro S H
  have hind : LinearIndependent (ZMod 2) (fun k ↦ pauliToVec (h2ParityGen k)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : (∑ i : Fin 2, c i • pauliToVec (h2ParityGen i)).2 0 = 0 := by rw [hc]; rfl
    have h2 : (∑ i : Fin 2, c i • pauliToVec (h2ParityGen i)).2 2 = 0 := by rw [hc]; rfl
    rw [Prod.snd_sum, Finset.sum_apply, Fin.sum_univ_two] at h0 h2
    have hv00 : (pauliToVec (h2ParityGen 0)).2 0 = 1 := by
      rw [pauliToVec_snd]; simp [h2ParityGen, pauliWordOf_mkPauliElem]
    have hv02 : (pauliToVec (h2ParityGen 0)).2 2 = 0 := by
      rw [pauliToVec_snd]; simp [h2ParityGen, pauliWordOf_mkPauliElem]
    have hv10 : (pauliToVec (h2ParityGen 1)).2 0 = 0 := by
      rw [pauliToVec_snd]; simp [h2ParityGen, pauliWordOf_mkPauliElem]
    have hv12 : (pauliToVec (h2ParityGen 1)).2 2 = 1 := by
      rw [pauliToVec_snd]; simp [h2ParityGen, pauliWordOf_mkPauliElem]
    have hc0 : c 0 = 0 := by simpa [Pi.smul_apply, smul_eq_mul, hv00, hv10] using h0
    have hc1 : c 1 = 0 := by simpa [Pi.smul_apply, smul_eq_mul, hv02, hv12] using h2
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  have hS : IsSymmetryGroup S := by
    apply isSymmetryGroup_closure_of_linearIndependent h2ParityGen _ _ hind
    · intro i j
      rw [commute_pauliElem_iff, symplecticProd_apply]
      fin_cases i <;> fin_cases j <;>
        simp [h2ParityGen, dotProduct, Fin.sum_univ_four, pauliToVec_fst, pauliToVec_snd,
          pauliWordOf_mkPauliElem]
    · intro i
      rw [pauliElem_sq]
      have hp : pauliPhase (h2ParityGen i) = 0 := by
        fin_cases i <;> exact pauliPhase_mkPauliElem 0 _
      rw [hp]
      apply pauliMat_injective
      simp [mkPauliElem_coe, pauliWord_const_I]
  refine ⟨hS, hind, ?_⟩
  have hgen_comm : ∀ k : Fin 2, pauliMat (h2ParityGen k) * H = H * pauliMat (h2ParityGen k) := by
    intro k
    have hc1 : pauliMat (h2ParityGen k) * pauliWord ![.X, .X, .I, .I] =
        pauliWord ![.X, .X, .I, .I] * pauliMat (h2ParityGen k) := by
      have h : Commute (h2ParityGen k) (mkPauliElem 0 ![.X, .X, .I, .I]) := by
        rw [commute_pauliElem_iff, symplecticProd_apply]
        fin_cases k <;>
          simp only [h2ParityGen, dotProduct, Fin.sum_univ_four, pauliToVec_fst, pauliToVec_snd,
            pauliWordOf_mkPauliElem, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons,
            PauliLabel.equivBits_I, PauliLabel.equivBits_X, PauliLabel.equivBits_Z] <;>
          decide
      simpa [pauliMat_mul, mkPauliElem_coe] using congrArg pauliMat h.eq
    have hc2 : pauliMat (h2ParityGen k) * pauliWord ![.I, .I, .Z, .Z] =
        pauliWord ![.I, .I, .Z, .Z] * pauliMat (h2ParityGen k) := by
      have h : Commute (h2ParityGen k) (mkPauliElem 0 ![.I, .I, .Z, .Z]) := by
        rw [commute_pauliElem_iff, symplecticProd_apply]
        fin_cases k <;>
          simp [h2ParityGen, dotProduct, Fin.sum_univ_four, pauliToVec_fst, pauliToVec_snd,
            pauliWordOf_mkPauliElem]
      simpa [pauliMat_mul, mkPauliElem_coe] using congrArg pauliMat h.eq
    rw [mul_add, add_mul, hc1, hc2]
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    exact hgen_comm k
  | one => simp
  | mul x y _ _ ihx ihy =>
    rw [pauliMat_mul, Matrix.mul_assoc, ihy, ← Matrix.mul_assoc, ihx, Matrix.mul_assoc]
  | inv x hx ih =>
    rw [hS.inv_eq_self hx]
    exact ih

end Papers.arxiv_2102_01781
