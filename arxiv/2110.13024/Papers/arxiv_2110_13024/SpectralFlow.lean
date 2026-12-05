/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Delplace, "Berry-Chern monopoles and
   spectral flows", arXiv:2110.13024 (v1), https://arxiv.org/abs/2110.13024. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import Papers.arxiv_2110_13024.Defs
public import Papers.arxiv_2110_13024.DegreeAndWeyl
public import Papers.arxiv_2110_13024.FredholmIndex
public import Papers.arxiv_2110_13024.HermiteLadder
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Fock–Spin Sector Decomposition, Weyl Asymptotics, and Spectral Flow Correspondence

This module formalizes Section 3.3.2 and Section 3.4 (`L1436`, `L1543–1703`) of Pierre Delplace,
*Berry-Chern monopoles and spectral flows* (`arXiv:2110.13024v1`, CC BY 4.0) under standard Lean
axioms:

* **Chiral parity symmetry**: `chiralParityMatrix N` squares to `1`, commutes with `spinZ N`,
  anticommutes with `spinPlus N` and `spinMinus N`, and conjugates `ezawaOp N d (-lam)` to
  `-ezawaOp N d lam`.
* **Complete orthogonal Fock–spin sector decomposition**: `fockSpinSectorEquiv N d hd` partitions
  `ℕ × Fin (N + 1)` into bulk sectors `A_0(n₀)` and spectral-flow sectors `A_{N-k}(r)`, with
  `L²`-orthogonality and completeness, tridiagonal Hermitian sector matrices `ezawaSectorMat`,
  exact Schwartz invariance `ezawaOp_sectorState`, and `d` unpaired `k = 0` dispersive modes
  with energy `E = spinVal N * lam`.
* **Lipschitz continuity and Weyl asymptotics**: ascending eigenvalues `eigenvaluesInc` of
  `ezawaSectorMat` via `PaperLib.Analysis.Matrix.AscendingWeyl` satisfy `spinVal N`-Lipschitz
  continuity in `lam` and converge under `|lam| → ∞` to the asymptotic `spinProj` slopes.
* **Main correspondence**: `spectralFlow_eq_index_and_neg_chern` proves that the net spectral flow
  `posSlopeCount N d i - negSlopeCount N d i` equals `(N - 2 * i) * d = 2 * spinProj N i * d`,
  the Fredholm index of `ezawaComplexPow N d (N - 2 * i) i`, and the negative Ezawa Chern number,
  and links to the general Brouwer degree formula `spin_spectralFlow_eq_neg_chern_of_deg`.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory Metric SchwartzMap
open scoped ComplexOrder ContDiff InnerProductSpace Manifold Matrix

namespace Papers.arxiv_2110_13024

/-! ### 1. Chiral parity symmetry of `ezawaOp` -/

/-- Alternating-sign diagonal parity matrix `diag((-1)^0, (-1)^1, ..., (-1)^N)` on `ℂ^{N+1}`. -/
def chiralParityMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal fun i : Fin (N + 1) ↦ (-1 : ℂ) ^ (i : ℕ)

theorem chiralParityMatrix_def (N : ℕ) :
    chiralParityMatrix N = Matrix.diagonal fun i : Fin (N + 1) ↦ (-1 : ℂ) ^ (i : ℕ) := (rfl)

@[simp]
theorem chiralParityMatrix_apply (N : ℕ) (i j : Fin (N + 1)) :
    chiralParityMatrix N i j = if i = j then (-1 : ℂ) ^ (i : ℕ) else 0 := by
  simp [chiralParityMatrix_def, Matrix.diagonal_apply]

theorem chiralParityMatrix_isHermitian (N : ℕ) : (chiralParityMatrix N).IsHermitian := by
  rw [chiralParityMatrix_def, Matrix.isHermitian_diagonal_iff]
  intro i
  simp [IsSelfAdjoint, star_pow]

theorem chiralParityMatrix_mul_self (N : ℕ) :
    chiralParityMatrix N * chiralParityMatrix N = 1 := by
  rw [chiralParityMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, ← mul_pow]
  norm_num

theorem chiralParityMatrix_sq (N : ℕ) : chiralParityMatrix N ^ 2 = 1 := by
  rw [sq, chiralParityMatrix_mul_self]

theorem chiralParityMatrix_mem_unitaryGroup (N : ℕ) :
    chiralParityMatrix N ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, (chiralParityMatrix_isHermitian N).eq,
    chiralParityMatrix_mul_self]

/-- Conjugation by `chiralParityMatrix N` leaves `spinZ N` invariant. -/
theorem chiralParityMatrix_conj_spinZ (N : ℕ) :
    chiralParityMatrix N * spinZ N * chiralParityMatrix N = spinZ N := by
  rw [chiralParityMatrix_def, spinZ_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_comm ((-1 : ℂ) ^ (i : ℕ)), mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Conjugation by `chiralParityMatrix N` negates `spinPlus N`. -/
theorem chiralParityMatrix_conj_spinPlus (N : ℕ) :
    chiralParityMatrix N * spinPlus N * chiralParityMatrix N = -spinPlus N := by
  rw [chiralParityMatrix_def]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, spinPlus_apply]
  split_ifs with h
  · have hi2 : (-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (i : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [← h, pow_succ]
    calc (-1 : ℂ) ^ (i : ℕ) * (spinLadderWeight N i : ℂ) * ((-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ))
        = ((-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (i : ℕ)) * -(spinLadderWeight N i : ℂ) := by ring
      _ = -(spinLadderWeight N i : ℂ) := by rw [hi2, one_mul]
  · simp

/-- Conjugation by `chiralParityMatrix N` negates `spinMinus N`. -/
theorem chiralParityMatrix_conj_spinMinus (N : ℕ) :
    chiralParityMatrix N * spinMinus N * chiralParityMatrix N = -spinMinus N := by
  rw [chiralParityMatrix_def]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, spinMinus_apply]
  split_ifs with h
  · have hj2 : (-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (j : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [← h, pow_succ]
    calc (-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) * (spinLadderWeight N j : ℂ) * (-1 : ℂ) ^ (j : ℕ)
        = ((-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (j : ℕ)) * -(spinLadderWeight N j : ℂ) := by ring
      _ = -(spinLadderWeight N j : ℂ) := by rw [hj2, one_mul]
  · simp

private lemma spinMatrixOp_comp {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (S T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
    spinMatrixOp A S ∘L spinMatrixOp B T = spinMatrixOp (A * B) (S ∘L T) := by
  ext ψ i
  simp only [ContinuousLinearMap.comp_apply, spinMatrixOp_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

private lemma spinMatrixOp_neg {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
    spinMatrixOp (-M) T = -spinMatrixOp M T := by
  ext ψ i
  simp only [neg_apply, Pi.neg_apply, spinMatrixOp_apply, Matrix.neg_apply, neg_smul,
    Finset.sum_neg_distrib]

private lemma spinMatrixOp_one_id (N : ℕ) :
    spinMatrixOp (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
      (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) =
      ContinuousLinearMap.id ℂ (Fin (N + 1) → 𝓢(ℝ, ℂ)) := by
  ext ψ i x
  simp only [spinMatrixOp_apply, Matrix.one_apply, ContinuousLinearMap.id_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Chiral parity conjugation sends `ezawaOp N d (-lam)` to `-ezawaOp N d lam`. -/
theorem chiralParity_conj_ezawaOp (N d : ℕ) (lam : ℝ) :
    spinMatrixOp (chiralParityMatrix N) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) ∘L
        ezawaOp N d (-lam) ∘L
        spinMatrixOp (chiralParityMatrix N) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) =
      -ezawaOp N d lam := by
  rw [ezawaOp_def, ezawaOp_def, ezawaDiffAdjOp_def, ezawaDiffOp_def]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, spinMatrixOp_comp,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, ← Matrix.mul_assoc,
    chiralParityMatrix_conj_spinPlus, chiralParityMatrix_conj_spinMinus,
    chiralParityMatrix_conj_spinZ, spinMatrixOp_neg, Complex.ofReal_neg, neg_add]
  ext ψ i x
  simp

/-- Every `-lam` eigenstate of `ezawaOp` yields a `+lam` eigenstate of opposite energy via
`chiralParityMatrix`. -/
theorem ezawaOp_chiral_neg_eigenvector (N d : ℕ) (lam E : ℝ) {ψ : Fin (N + 1) → 𝓢(ℝ, ℂ)}
    (hψ : ψ ≠ 0) (heig : ezawaOp N d (-lam) ψ = (E : ℂ) • ψ) :
    let φ := spinMatrixOp (chiralParityMatrix N) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) ψ
    φ ≠ 0 ∧ ezawaOp N d lam φ = (-E : ℂ) • φ := by
  intro φ
  have hinv : spinMatrixOp (chiralParityMatrix N) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) φ = ψ := by
    have hid : spinMatrixOp (chiralParityMatrix N) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) ∘L
          spinMatrixOp (chiralParityMatrix N) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) =
        ContinuousLinearMap.id ℂ (Fin (N + 1) → 𝓢(ℝ, ℂ)) := by
      rw [spinMatrixOp_comp, ContinuousLinearMap.id_comp, chiralParityMatrix_mul_self,
        spinMatrixOp_one_id]
    simpa [φ] using congrArg (· ψ) hid
  refine ⟨fun h0 ↦ hψ (by rw [← hinv, h0, map_zero]), ?_⟩
  have hc := congrArg (· φ) (chiralParity_conj_ezawaOp N d lam)
  simp only [ContinuousLinearMap.comp_apply, neg_apply, hinv, heig, map_smul] at hc
  change (E : ℂ) • φ = -ezawaOp N d lam φ at hc
  rw [show ezawaOp N d lam φ = -((E : ℂ) • φ) from neg_eq_iff_eq_neg.mp hc.symm, ← neg_smul]

/-! ### 2. Complete orthogonal Fock–spin bijection and sector decomposition -/

/-- Explicit partition of Fock–spin basis labels `(n, i) : ℕ × Fin (N + 1)` into bulk sectors
`A_0(n₀)` (`N * d ≤ n + i * d`) and spectral-flow sectors `A_{N-k}(r)` (`n + i * d < N * d`). -/
def fockSpinSectorEquiv (N d : ℕ) (hd : 0 < d) :
    (ℕ × Fin (N + 1)) ≃ (ℕ × Fin (N + 1)) ⊕ ((k : Fin N) × (Fin d × Fin (k.1 + 1))) where
  toFun p :=
    let M := p.1 + p.2.1 * d
    if h : N * d ≤ M then Sum.inl (M - N * d, p.2)
    else
      have hlt : M < N * d := lt_of_not_ge h
      have hk : M / d < N := Nat.div_lt_of_lt_mul (by rw [mul_comm d N]; exact hlt)
      have hij : p.2.1 ≤ M / d := (Nat.le_div_iff_mul_le hd).mpr (Nat.le_add_left _ _)
      Sum.inr ⟨⟨M / d, hk⟩, ⟨M % d, Nat.mod_lt M hd⟩, ⟨p.2.1, Nat.lt_succ_of_le hij⟩⟩
  invFun
    | Sum.inl (n₀, i) => (n₀ + (N - i.1) * d, i)
    | Sum.inr ⟨k, r, j⟩ => ((k.1 - j.1) * d + r.1, ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le
        j.isLt k.isLt)⟩)
  left_inv p := by
    rcases p with ⟨n, i⟩
    dsimp only
    split_ifs with h
    · ext
      · dsimp only
        have hi : i.1 ≤ N := Nat.le_of_lt_succ i.isLt
        have hid : i.1 * d ≤ N * d := Nat.mul_le_mul_right d hi
        rw [Nat.sub_mul]
        omega
      · rfl
    · ext
      · dsimp only
        have hid : i.1 * d ≤ n + i.1 * d := Nat.le_add_left _ _
        have hdiv : i.1 ≤ (n + i.1 * d) / d := (Nat.le_div_iff_mul_le hd).mpr hid
        have hdm := Nat.div_add_mod' (n + i.1 * d) d
        have hmul : i.1 * d ≤ (n + i.1 * d) / d * d := Nat.mul_le_mul_right d hdiv
        rw [Nat.sub_mul]
        omega
      · rfl
  right_inv x := by
    rcases x with ⟨n₀, i⟩ | ⟨k, r, j⟩
    · dsimp only
      have hi : i.1 ≤ N := Nat.le_of_lt_succ i.isLt
      have hM : n₀ + (N - i.1) * d + i.1 * d = N * d + n₀ := by
        rw [add_assoc, ← add_mul, Nat.sub_add_cancel hi, add_comm]
      simp only [hM, Nat.le_add_right, ↓reduceDIte, Nat.add_sub_cancel_left]
    · dsimp only
      have hj : j.1 ≤ k.1 := Nat.le_of_lt_succ j.isLt
      have hM : (k.1 - j.1) * d + r.1 + j.1 * d = k.1 * d + r.1 := by
        rw [add_right_comm, ← add_mul, Nat.sub_add_cancel hj]
      have hlt : k.1 * d + r.1 < N * d := by
        have hk1 : k.1 + 1 ≤ N := k.isLt
        have hr : r.1 < d := r.isLt
        calc k.1 * d + r.1 < k.1 * d + d := Nat.add_lt_add_left hr _
          _ = (k.1 + 1) * d := by rw [add_mul, one_mul]
          _ ≤ N * d := Nat.mul_le_mul_right d hk1
      have hnot : ¬(N * d ≤ k.1 * d + r.1) := by omega
      simp only [hM, hnot, ↓reduceDIte]
      have hdiv : ((k.1 - j.1) * d + r.1 + j.1 * d) / d = k.1 := by
        rw [hM, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
      have hmod : (k.1 * d + r.1) % d = r.1 := by
        rw [mul_comm k.1 d, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hpair : ∀ (k' : Fin N), k' = k → ∀ (r' : Fin d), r' = r →
          ∀ (j' : Fin (k'.1 + 1)), j'.1 = j.1 → HEq (r', j') (r, j) := by
        intro k' hk' r' hr' j' hj'
        subst hk'; subst hr'
        exact heq_of_eq (Prod.ext rfl (Fin.ext hj'))
      refine congrArg Sum.inr (Sigma.ext (Fin.ext hdiv) ?_)
      have hr' : (⟨(k.1 * d + r.1) % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext hmod
      exact @hpair ⟨_, _⟩ (Fin.ext hdiv) ⟨_, _⟩ hr' ⟨_, _⟩ rfl

theorem fockSpinSectorEquiv_apply_of_le {N d : ℕ} (hd : 0 < d) {n : ℕ} {i : Fin (N + 1)}
    (h : N * d ≤ n + i.1 * d) :
    fockSpinSectorEquiv N d hd (n, i) = Sum.inl (n + i.1 * d - N * d, i) := by
  simp [fockSpinSectorEquiv, h]

theorem fockSpinSectorEquiv_apply_of_lt {N d : ℕ} (hd : 0 < d) {n : ℕ} {i : Fin (N + 1)}
    (h : n + i.1 * d < N * d) :
    fockSpinSectorEquiv N d hd (n, i) =
      Sum.inr
        ⟨⟨(n + i.1 * d) / d, Nat.div_lt_of_lt_mul (by rw [mul_comm d N]; exact h)⟩,
          ⟨(n + i.1 * d) % d, Nat.mod_lt _ hd⟩,
          ⟨i.1, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr (Nat.le_add_left _ _))⟩⟩ := by
  simp [fockSpinSectorEquiv, not_le.mpr h]

/-- `L²`-orthonormality of the complex Hermite basis states `hermiteLpC n`. -/
theorem inner_hermiteLpC (n₁ n₂ : ℕ) :
    ⟪hermiteLpC n₁, hermiteLpC n₂⟫_ℂ = if n₁ = n₂ then 1 else 0 := by
  rw [hermiteLpC_def, hermiteLpC_def, TauCeti.inner_hermiteFunctionLp]

/-- Embedding of `(N + 1)`-component Schwartz spinors into the `L²` spinor Hilbert space
`PiLp 2 (fun _ : Fin (N + 1) ↦ L²(ℝ, ℂ))`. -/
def spinorToL2 {N : ℕ} (ψ : Fin (N + 1) → 𝓢(ℝ, ℂ)) :
    PiLp 2 (fun _ : Fin (N + 1) ↦ Lp ℂ 2 (volume : Measure ℝ)) :=
  WithLp.toLp 2 fun i ↦ (ψ i).toLp 2 (volume : Measure ℝ)

theorem spinorToL2_def {N : ℕ} (ψ : Fin (N + 1) → 𝓢(ℝ, ℂ)) :
    spinorToL2 ψ = WithLp.toLp 2 fun i ↦ (ψ i).toLp 2 (volume : Measure ℝ) := (rfl)

theorem inner_spinorToL2 {N : ℕ} (ψ φ : Fin (N + 1) → 𝓢(ℝ, ℂ)) :
    ⟪spinorToL2 ψ, spinorToL2 φ⟫_ℂ =
      ∑ i : Fin (N + 1), ⟪(ψ i).toLp 2 (volume : Measure ℝ),
        (φ i).toLp 2 (volume : Measure ℝ)⟫_ℂ := by
  rw [spinorToL2_def, spinorToL2_def, PiLp.inner_apply]

/-- Exact `L²`-orthonormality of distinct `(n, i)` Fock–spin basis states. -/
theorem inner_fockSpinBasis {N : ℕ} (n₁ n₂ : ℕ) (i₁ i₂ : Fin (N + 1)) :
    ⟪spinorToL2 (Pi.single i₁ (hermiteSchwartzC n₁)),
        spinorToL2 (Pi.single i₂ (hermiteSchwartzC n₂))⟫_ℂ =
      if (n₁, i₁) = (n₂, i₂) then 1 else 0 := by
  rw [inner_spinorToL2]
  let ψ₁ : Fin (N + 1) → 𝓢(ℝ, ℂ) := Pi.single i₁ (hermiteSchwartzC n₁)
  let ψ₂ : Fin (N + 1) → 𝓢(ℝ, ℂ) := Pi.single i₂ (hermiteSchwartzC n₂)
  have hterm (j : Fin (N + 1)) :
      ⟪(ψ₁ j).toLp 2 (volume : Measure ℝ), (ψ₂ j).toLp 2 (volume : Measure ℝ)⟫_ℂ =
        if j = i₁ ∧ j = i₂ then (if n₁ = n₂ then (1 : ℂ) else 0) else 0 := by
    by_cases h1 : j = i₁ <;> by_cases h2 : j = i₂
    · subst h1; subst h2
      simp only [ψ₁, ψ₂, Pi.single_eq_same, true_and, ↓reduceIte, toLp_hermiteSchwartzC,
        inner_hermiteLpC]
    · subst h1
      simp only [ψ₁, ψ₂, Pi.single_eq_same, Pi.single_eq_of_ne h2, ← SchwartzMap.toLpCLM_apply
        (𝕜 := ℂ), map_zero, inner_zero_right, h2, and_false, ↓reduceIte]
    · subst h2
      simp only [ψ₁, ψ₂, Pi.single_eq_of_ne h1, Pi.single_eq_same, ← SchwartzMap.toLpCLM_apply
        (𝕜 := ℂ), map_zero, inner_zero_left, h1, false_and, ↓reduceIte]
    · simp only [ψ₁, ψ₂, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_zero, inner_zero_left, h1, false_and, ↓reduceIte]
  change (∑ j : Fin (N + 1),
    ⟪(ψ₁ j).toLp 2 (volume : Measure ℝ), (ψ₂ j).toLp 2 (volume : Measure ℝ)⟫_ℂ) = _
  simp_rw [hterm]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [Finset.sum_eq_single i₁ (fun j _ hj ↦ by simp [hj]) (by simp)]
    by_cases hn : n₁ = n₂ <;> simp [hn]
  · rw [Finset.sum_eq_zero fun j _ ↦ by
      have hn : ¬(j = i₁ ∧ j = i₂) := fun ⟨h1, h2⟩ ↦ hi (h1.symm.trans h2)
      simp [hn]]
    simp [hi]

theorem orthonormal_fockSpinBasis (N : ℕ) :
    Orthonormal ℂ (fun p : ℕ × Fin (N + 1) ↦
      spinorToL2 (Pi.single p.2 (hermiteSchwartzC p.1))) :=
  orthonormal_iff_ite.mpr fun p₁ p₂ ↦ by
    simpa [eq_comm] using inner_fockSpinBasis p₁.1 p₂.1 p₁.2 p₂.2

/-- Sector coupling coefficient
`γ_j = spinLadderWeight N j * √(∏_{s < d} (M - j * d - s))`. -/
def ezawaCoupling (N d M j : ℕ) : ℝ :=
  spinLadderWeight N j * Real.sqrt (∏ s ∈ Finset.range d, ((M - j * d : ℝ) - s))

theorem ezawaCoupling_def (N d M j : ℕ) :
    ezawaCoupling N d M j =
      spinLadderWeight N j * Real.sqrt (∏ s ∈ Finset.range d, ((M - j * d : ℝ) - s)) := (rfl)

/-- Verification of the bulk `A_0(n)` coupling formula (`eq:matrix`, L1603) for `m_S = S - j`
with `j < N` and `M = N * d + n`. -/
theorem ezawaCoupling_bulk_eq {N d n j : ℕ} (hj : j < N) :
    let mS := spinProj N ⟨j, Nat.lt_succ_of_lt hj⟩
    ezawaCoupling N d (N * d + n) j =
      Real.sqrt (spinVal N * (spinVal N + 1) - mS * (mS - 1)) *
        ∏ s ∈ Finset.range d, Real.sqrt ((spinVal N + mS) * (d : ℝ) + (n : ℝ) - (s : ℝ)) := by
  intro mS
  rw [ezawaCoupling_def]
  congr 1
  · have hspin : ((j : ℝ) + 1) * ((N : ℝ) - (j : ℝ)) =
        spinVal N * (spinVal N + 1) - mS * (mS - 1) := by
      dsimp only [mS]
      rw [spinProj_def, spinVal_def]
      ring
    rw [spinLadderWeight_def, hspin]
  · have hsm : spinVal N + mS = (N : ℝ) - (j : ℝ) := by
      dsimp only [mS]; rw [spinVal_def, spinProj_def]; ring
    have hprod_nn : ∀ s ∈ Finset.range d,
        0 ≤ ((spinVal N + mS) * (d : ℝ) + (n : ℝ) - (s : ℝ)) := fun s hs ↦ by
      have hsd : s < d := Finset.mem_range.mp hs
      rw [hsm]
      have h1 : (1 : ℝ) ≤ (N : ℝ) - (j : ℝ) := by
        have hle : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
        push_cast at hle; linarith
      have hs1 : (s : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hsd
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hle (s : ℕ) : ((N * d + n : ℕ) : ℝ) - (j : ℝ) * (d : ℝ) - (s : ℝ) =
        (spinVal N + mS) * (d : ℝ) + (n : ℝ) - (s : ℝ) := by
      rw [hsm]; push_cast; ring
    rw [Real.sqrt_eq_iff_eq_sq
        (Finset.prod_nonneg fun s hs ↦ by rw [hle s]; exact hprod_nn s hs)
        (Finset.prod_nonneg fun s _ ↦ Real.sqrt_nonneg _),
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    rw [Real.sq_sqrt (hprod_nn s hs), hle s]

/-- Diagonal spin projection matrix `diag(S, S - 1, ..., S - m)` on `ℂ^{m+1}`. -/
def diagSpinMat (N m : ℕ) (hm : m ≤ N) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.diagonal fun i : Fin (m + 1) ↦ (spinProj N ⟨i.1, Nat.lt_succ_of_le (le_trans
    (Nat.le_of_lt_succ i.isLt) hm)⟩ : ℂ)

theorem diagSpinMat_def (N m : ℕ) (hm : m ≤ N) :
    diagSpinMat N m hm = Matrix.diagonal fun i : Fin (m + 1) ↦
      (spinProj N ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.isLt) hm)⟩ : ℂ) := (rfl)

@[simp]
theorem diagSpinMat_apply (N m : ℕ) (hm : m ≤ N) (i j : Fin (m + 1)) :
    diagSpinMat N m hm i j =
      if i = j then (spinProj N ⟨i.1, Nat.lt_succ_of_le (le_trans
        (Nat.le_of_lt_succ i.isLt) hm)⟩ : ℂ) else 0 := by
  simp [diagSpinMat_def, Matrix.diagonal_apply]

theorem diagSpinMat_isHermitian (N m : ℕ) (hm : m ≤ N) : (diagSpinMat N m hm).IsHermitian := by
  rw [diagSpinMat_def, Matrix.isHermitian_diagonal_iff]
  intro i
  simp [IsSelfAdjoint]

/-- Symmetric tridiagonal off-diagonal coupling matrix on `ℂ^{m+1}`, independent of `lam`. -/
def ezawaOffDiagMat (N d m M : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j : Fin (m + 1) ↦
    if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (ezawaCoupling N d M (min i.1 j.1) : ℂ) else 0

theorem ezawaOffDiagMat_def (N d m M : ℕ) :
    ezawaOffDiagMat N d m M = Matrix.of fun i j : Fin (m + 1) ↦
      if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (ezawaCoupling N d M (min i.1 j.1) : ℂ) else 0 :=
  (rfl)

@[simp]
theorem ezawaOffDiagMat_apply (N d m M : ℕ) (i j : Fin (m + 1)) :
    ezawaOffDiagMat N d m M i j =
      if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (ezawaCoupling N d M (min i.1 j.1) : ℂ) else 0 :=
  (rfl)

theorem ezawaOffDiagMat_isHermitian (N d m M : ℕ) : (ezawaOffDiagMat N d m M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, ezawaOffDiagMat_apply, or_comm, min_comm]
  split_ifs <;> simp

/-- Tridiagonal Hermitian sector matrix for a `(m + 1)`-component Fock–spin sector with total
invariant `M` (`m * d ≤ M`). -/
def ezawaSectorMat (N d m M : ℕ) (hm : m ≤ N) (_hM : m * d ≤ M) (lam : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j : Fin (m + 1) ↦
    if i = j then (lam * spinProj N ⟨i.1, Nat.lt_succ_of_le (le_trans
      (Nat.le_of_lt_succ i.isLt) hm)⟩ : ℂ)
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (ezawaCoupling N d M (min i.1 j.1) : ℂ) else 0

theorem ezawaSectorMat_def (N d m M : ℕ) (hm : m ≤ N) (hM : m * d ≤ M) (lam : ℝ) :
    ezawaSectorMat N d m M hm hM lam = Matrix.of fun i j : Fin (m + 1) ↦
      if i = j then (lam * spinProj N ⟨i.1, Nat.lt_succ_of_le (le_trans
        (Nat.le_of_lt_succ i.isLt) hm)⟩ : ℂ)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then
        (ezawaCoupling N d M (min i.1 j.1) : ℂ) else 0 := (rfl)

@[simp]
theorem ezawaSectorMat_apply (N d m M : ℕ) (hm : m ≤ N) (hM : m * d ≤ M) (lam : ℝ)
    (i j : Fin (m + 1)) :
    ezawaSectorMat N d m M hm hM lam i j =
      if i = j then (lam * spinProj N ⟨i.1, Nat.lt_succ_of_le (le_trans
        (Nat.le_of_lt_succ i.isLt) hm)⟩ : ℂ)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then
        (ezawaCoupling N d M (min i.1 j.1) : ℂ) else 0 := (rfl)

/-- `ezawaSectorMat` decomposes into `lam • diagSpinMat + ezawaOffDiagMat`. -/
theorem ezawaSectorMat_eq_smul_add (N d m M : ℕ) (hm : m ≤ N) (hM : m * d ≤ M) (lam : ℝ) :
    ezawaSectorMat N d m M hm hM lam =
      (lam : ℂ) • diagSpinMat N m hm + ezawaOffDiagMat N d m M := by
  ext i j
  simp only [ezawaSectorMat_apply, Matrix.add_apply, Matrix.smul_apply, diagSpinMat_apply,
    ezawaOffDiagMat_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

theorem ezawaSectorMat_isHermitian (N d m M : ℕ) (hm : m ≤ N) (hM : m * d ≤ M) (lam : ℝ) :
    (ezawaSectorMat N d m M hm hM lam).IsHermitian := by
  rw [ezawaSectorMat_eq_smul_add]
  exact ((diagSpinMat_isHermitian N m hm).real_smul lam).add (ezawaOffDiagMat_isHermitian N d m M)

/-- Embed a spinor amplitude vector `v : Fin (m + 1) → ℂ` into the `(m, M)` Fock–spin sector
of `Fin (N + 1) → 𝓢(ℝ, ℂ)`. -/
def sectorState (N d m M : ℕ) (_hm : m ≤ N) (_hM : m * d ≤ M) (v : Fin (m + 1) → ℂ) :
    Fin (N + 1) → 𝓢(ℝ, ℂ) :=
  fun i ↦ if hi : i.1 ≤ m then v ⟨i.1, Nat.lt_succ_of_le hi⟩ • hermiteSchwartzC (M - i.1 * d)
    else 0

theorem sectorState_def (N d m M : ℕ) (hm : m ≤ N) (hM : m * d ≤ M) (v : Fin (m + 1) → ℂ)
    (i : Fin (N + 1)) :
    sectorState N d m M hm hM v i =
      if hi : i.1 ≤ m then v ⟨i.1, Nat.lt_succ_of_le hi⟩ • hermiteSchwartzC (M - i.1 * d)
      else 0 := (rfl)

theorem sectorState_apply_le {N d m M : ℕ} (hm : m ≤ N) (hM : m * d ≤ M)
    (v : Fin (m + 1) → ℂ) {i : Fin (N + 1)} (hi : i.1 ≤ m) :
    sectorState N d m M hm hM v i =
      v ⟨i.1, Nat.lt_succ_of_le hi⟩ • hermiteSchwartzC (M - i.1 * d) := by
  simp [sectorState_def, hi]

theorem sectorState_apply_gt {N d m M : ℕ} (hm : m ≤ N) (hM : m * d ≤ M)
    (v : Fin (m + 1) → ℂ) {i : Fin (N + 1)} (hi : m < i.1) :
    sectorState N d m M hm hM v i = 0 := by
  simp [sectorState_def, not_le.mpr hi]

theorem sectorState_injective (N d m M : ℕ) (hm : m ≤ N) (hM : m * d ≤ M) :
    Function.Injective (sectorState N d m M hm hM) := by
  intro v₁ v₂ hv
  ext j
  have hi : (⟨j.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ j.isLt) hm)⟩ :
      Fin (N + 1)).1 ≤ m := Nat.le_of_lt_succ j.isLt
  have hcomp := congrFun hv ⟨j.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ j.isLt) hm)⟩
  rw [sectorState_apply_le hm hM v₁ hi, sectorState_apply_le hm hM v₂ hi] at hcomp
  exact smul_left_injective ℂ (hermiteSchwartzC_ne_zero _) hcomp

theorem sectorState_ne_zero_of_ne_zero {N d m M : ℕ} (hm : m ≤ N) (hM : m * d ≤ M)
    {v : Fin (m + 1) → ℂ} (hv : v ≠ 0) : sectorState N d m M hm hM v ≠ 0 := by
  intro h0
  apply hv
  apply sectorState_injective N d m M hm hM
  rw [h0]
  ext i
  by_cases hi : i.1 ≤ m
  · simp [sectorState_apply_le hm hM 0 hi]
  · simp [sectorState_apply_gt hm hM 0 (lt_of_not_ge hi)]

private lemma toLp_zero_schwartz : (0 : 𝓢(ℝ, ℂ)).toLp 2 (volume : Measure ℝ) = 0 := by
  rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (F := ℂ), map_zero]

/-- `L²`-orthogonality of distinct sectors `M₁ ≠ M₂`. -/
theorem inner_sectorState_ne {N d m₁ m₂ M₁ M₂ : ℕ} (hm₁ : m₁ ≤ N) (hM₁ : m₁ * d ≤ M₁)
    (hm₂ : m₂ ≤ N) (hM₂ : m₂ * d ≤ M₂) (hne : M₁ ≠ M₂)
    (v₁ : Fin (m₁ + 1) → ℂ) (v₂ : Fin (m₂ + 1) → ℂ) :
    ⟪spinorToL2 (sectorState N d m₁ M₁ hm₁ hM₁ v₁),
        spinorToL2 (sectorState N d m₂ M₂ hm₂ hM₂ v₂)⟫_ℂ = 0 := by
  rw [inner_spinorToL2]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h1 : i.1 ≤ m₁ <;> by_cases h2 : i.1 ≤ m₂
  · rw [sectorState_apply_le hm₁ hM₁ v₁ h1, sectorState_apply_le hm₂ hM₂ v₂ h2]
    simp_rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul, SchwartzMap.toLpCLM_apply,
      toLp_hermiteSchwartzC]
    rw [inner_smul_left, inner_smul_right, inner_hermiteLpC]
    have hidx : M₁ - i.1 * d ≠ M₂ - i.1 * d := by
      have hid1 : i.1 * d ≤ M₁ := le_trans (Nat.mul_le_mul_right d h1) hM₁
      have hid2 : i.1 * d ≤ M₂ := le_trans (Nat.mul_le_mul_right d h2) hM₂
      omega
    simp [hidx]
  · rw [sectorState_apply_gt hm₂ hM₂ v₂ (lt_of_not_ge h2), toLp_zero_schwartz, inner_zero_right]
  · rw [sectorState_apply_gt hm₁ hM₁ v₁ (lt_of_not_ge h1), toLp_zero_schwartz, inner_zero_left]
  · rw [sectorState_apply_gt hm₁ hM₁ v₁ (lt_of_not_ge h1), toLp_zero_schwartz, inner_zero_left]

/-- `sectorState` preserves the `ℂ^{m+1}` inner product `dotProduct (star v₁) v₂`. -/
theorem inner_sectorState_self {N d m M : ℕ} (hm : m ≤ N) (hM : m * d ≤ M)
    (v₁ v₂ : Fin (m + 1) → ℂ) :
    ⟪spinorToL2 (sectorState N d m M hm hM v₁),
        spinorToL2 (sectorState N d m M hm hM v₂)⟫_ℂ = dotProduct (star v₁) v₂ := by
  rw [inner_spinorToL2, dotProduct]
  let f : Fin (m + 1) ↪ Fin (N + 1) :=
    ⟨fun j ↦ ⟨j.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ j.isLt) hm)⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (f j).1 ≤ m := Nat.le_of_lt_succ j.isLt
    rw [sectorState_apply_le hm hM v₁ hj, sectorState_apply_le hm hM v₂ hj]
    simp_rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul, SchwartzMap.toLpCLM_apply,
      toLp_hermiteSchwartzC]
    rw [inner_smul_left, inner_smul_right, inner_hermiteLpC]
    have hfj : (⟨(f j).1, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)) = j := Fin.ext rfl
    rw [hfj]
    simp
  · intro i _ hi
    have hgt : m < i.1 := by
      by_contra hle
      exact hi (Finset.mem_map.mpr ⟨⟨i.1, Nat.lt_succ_of_le (not_lt.mp hle)⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
    rw [sectorState_apply_gt hm hM v₁ hgt, toLp_zero_schwartz, inner_zero_left]

private lemma ezawaCoupling_eq_create_prod (N d M j : ℕ) (hjd : (j + 1) * d ≤ M) :
    ezawaCoupling N d M j = spinLadderWeight N j *
      Real.sqrt (∏ r ∈ Finset.range d, (((M - (j + 1) * d : ℕ) : ℝ) + r + 1)) := by
  rw [ezawaCoupling_def]
  congr 2
  rw [← Finset.prod_range_reflect (fun r ↦ ((M - (j + 1) * d : ℕ) : ℝ) + r + 1) d]
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  have hsd : s < d := Finset.mem_range.mp hs
  have hj1 : j * d + d ≤ M := by rwa [add_mul, one_mul] at hjd
  rw [Nat.cast_sub hjd, Nat.cast_sub (by omega : s ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d)]
  push_cast
  ring

private lemma ezawaSectorMat_mulVec_apply {N d m M : ℕ} (hm : m ≤ N) (hM : m * d ≤ M)
    (lam : ℝ) (v : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    (ezawaSectorMat N d m M hm hM lam *ᵥ v) i =
      (if hi1 : i.1 + 1 ≤ m then
        (ezawaCoupling N d M i.1 : ℂ) * v ⟨i.1 + 1, Nat.lt_succ_of_le hi1⟩ else 0) +
      (if hi0 : 0 < i.1 then
        (ezawaCoupling N d M (i.1 - 1) : ℂ) * v ⟨i.1 - 1, by omega⟩ else 0) +
      (lam * spinProj N ⟨i.1, Nat.lt_succ_of_le (le_trans
        (Nat.le_of_lt_succ i.isLt) hm)⟩ : ℂ) * v i := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit (j : Fin (m + 1)) : ezawaSectorMat N d m M hm hM lam i j * v j =
      (if i.1 + 1 = j.1 then (ezawaCoupling N d M i.1 : ℂ) * v j else 0) +
      (if j.1 + 1 = i.1 then (ezawaCoupling N d M j.1 : ℂ) * v j else 0) +
      (if j = i then (lam * spinProj N ⟨i.1, Nat.lt_succ_of_le (le_trans
        (Nat.le_of_lt_succ i.isLt) hm)⟩ : ℂ) * v j else 0) := by
    rw [ezawaSectorMat_apply]
    by_cases hji : j = i
    · subst hji
      simp
    · have hij : i ≠ j := Ne.symm hji
      by_cases ha : i.1 + 1 = j.1
      · have hb : j.1 + 1 ≠ i.1 := by omega
        have hmin : min i.1 j.1 = i.1 := by omega
        simp [hij, hji, ha, hb, hmin]
      · by_cases hb : j.1 + 1 = i.1
        · have hmin : min i.1 j.1 = j.1 := by omega
          simp [hij, hji, ha, hb, hmin]
        · simp [hij, hji, ha, hb]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · by_cases hi1 : i.1 + 1 ≤ m
      · simp only [hi1, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.1 + 1, Nat.lt_succ_of_le hi1⟩]
        · simp
        · intro j _ hj
          have hne : i.1 + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hi1, ↓reduceDIte]
        rw [Finset.sum_eq_zero]
        intro j _
        have hne : i.1 + 1 ≠ j.1 := by have := j.isLt; omega
        simp [hne]
    · by_cases hi0 : 0 < i.1
      · simp only [hi0, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · simp [Nat.sub_add_cancel hi0]
        · intro j _ hj
          have hne : j.1 + 1 ≠ i.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hi0, ↓reduceDIte]
        rw [Finset.sum_eq_zero]
        intro j _
        have hne : j.1 + 1 ≠ i.1 := by omega
        simp [hne]
  · simp

/-- Exact Schwartz-space invariance of `ezawaOp N d lam` on any bulk or spectral-flow sector
(`hEdge : m = N ∨ M < (m + 1) * d`). -/
theorem ezawaOp_sectorState (N d m M : ℕ) (hm : m ≤ N) (hM : m * d ≤ M)
    (hEdge : m = N ∨ M < (m + 1) * d) (lam : ℝ) (v : Fin (m + 1) → ℂ) :
    ezawaOp N d lam (sectorState N d m M hm hM v) =
      sectorState N d m M hm hM (ezawaSectorMat N d m M hm hM lam *ᵥ v) := by
  refine funext fun i ↦ ?_
  rw [ezawaOp_apply]
  have hadj_le (hi : i.1 ≤ m) :
      ezawaDiffAdjOp N d (sectorState N d m M hm hM v) i =
        if hi1 : i.1 + 1 ≤ m then
          ((ezawaCoupling N d M i.1 : ℂ) * v ⟨i.1 + 1, Nat.lt_succ_of_le hi1⟩) •
            hermiteSchwartzC (M - i.1 * d)
        else 0 := by
    rw [ezawaDiffAdjOp_apply]
    by_cases hi1 : i.1 + 1 ≤ m
    · simp only [hi1, ↓reduceDIte]
      let j₀ : Fin (N + 1) := ⟨i.1 + 1, Nat.lt_succ_of_le (le_trans hi1 hm)⟩
      rw [Finset.sum_eq_single j₀]
      · simp only [j₀, spinPlus_apply, ↓reduceIte]
        rw [sectorState_apply_le hm hM v (show j₀.1 ≤ m from hi1), map_smul,
          createOp_pow_hermiteSchwartzC, smul_smul, smul_smul]
        have hjd : (i.1 + 1) * d ≤ M := le_trans (Nat.mul_le_mul_right d hi1) hM
        have hadd : M - (i.1 + 1) * d + d = M - i.1 * d := by
          have : (i.1 + 1) * d = i.1 * d + d := by rw [add_mul, one_mul]
          omega
        dsimp only [j₀]
        rw [hadd, mul_right_comm, ← Complex.ofReal_mul,
          ← ezawaCoupling_eq_create_prod N d M i.1 hjd]
      · intro j _ hj
        have hne : ¬(i.1 + 1 = j.1) := fun h ↦ hj (Fin.ext (by dsimp [j₀]; omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    · simp only [hi1, ↓reduceDIte]
      rw [Finset.sum_eq_zero]
      intro j _
      rw [spinPlus_apply]
      split_ifs with h
      · have hj : m < j.1 := by omega
        rw [sectorState_apply_gt hm hM v hj, map_zero, smul_zero]
      · simp
  have hdiff_le (hi : i.1 ≤ m) :
      ezawaDiffOp N d (sectorState N d m M hm hM v) i =
        if hi0 : 0 < i.1 then
          ((ezawaCoupling N d M (i.1 - 1) : ℂ) * v ⟨i.1 - 1, by omega⟩) •
            hermiteSchwartzC (M - i.1 * d)
        else 0 := by
    rw [ezawaDiffOp_apply]
    by_cases hi0 : 0 < i.1
    · simp only [hi0, ↓reduceDIte]
      let j₀ : Fin (N + 1) := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hj₀ : j₀.1 + 1 = i.1 := Nat.sub_add_cancel hi0
        simp only [spinMinus_apply, hj₀, ↓reduceIte]
        rw [sectorState_apply_le hm hM v (show j₀.1 ≤ m by dsimp [j₀]; omega), map_smul,
          annihilOp_pow_hermiteSchwartzC, smul_smul, smul_smul]
        have hjd : (i.1 - 1) * d ≤ M := le_trans (Nat.mul_le_mul_right d (by omega)) hM
        have hsub : M - (i.1 - 1) * d - d = M - i.1 * d := by
          have : (i.1 - 1) * d + d = i.1 * d := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hi0]
          omega
        have hcast : (∏ r ∈ Finset.range d, (((M - (i.1 - 1) * d : ℕ) : ℝ) - r)) =
            ∏ s ∈ Finset.range d, ((M : ℝ) - ((i.1 - 1 : ℕ) : ℝ) * (d : ℝ) - s) := by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [Nat.cast_sub hjd, Nat.cast_mul]
        dsimp only [j₀]
        rw [hsub, mul_right_comm, hcast, ← Complex.ofReal_mul, ← ezawaCoupling_def]
      · intro j _ hj
        have hne : ¬(j.1 + 1 = i.1) := fun h ↦ hj (Fin.ext (by dsimp [j₀]; omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    · simp only [hi0, ↓reduceDIte]
      rw [Finset.sum_eq_zero]
      intro j _
      have hne : ¬(j.1 + 1 = i.1) := by omega
      simp [spinMinus_apply, hne]
  by_cases hi : i.1 ≤ m
  · have h3 : (lam * spinProj N i : ℂ) • sectorState N d m M hm hM v i =
        ((lam * spinProj N ⟨i.1, Nat.lt_succ_of_le (le_trans hi hm)⟩ : ℂ) *
          v ⟨i.1, Nat.lt_succ_of_le hi⟩) • hermiteSchwartzC (M - i.1 * d) := by
      rw [sectorState_apply_le hm hM v hi, smul_smul]
    rw [hadj_le hi, hdiff_le hi, h3, sectorState_apply_le hm hM _ hi, ezawaSectorMat_mulVec_apply]
    by_cases hi1 : i.1 + 1 ≤ m <;> by_cases hi0 : 0 < i.1
    · simp only [hi1, hi0, ↓reduceDIte, ← add_smul]
    · simp only [hi1, hi0, ↓reduceDIte, add_zero, ← add_smul]
    · simp only [hi1, hi0, ↓reduceDIte, zero_add, ← add_smul]
    · simp only [hi1, hi0, ↓reduceDIte, zero_add]
  · have hgt : m < i.1 := not_le.mp hi
    have hadj_gt : ezawaDiffAdjOp N d (sectorState N d m M hm hM v) i = 0 := by
      rw [ezawaDiffAdjOp_apply, Finset.sum_eq_zero]
      intro j _
      rw [spinPlus_apply]
      split_ifs with h
      · rw [sectorState_apply_gt hm hM v (by omega), map_zero, smul_zero]
      · simp
    have hdiff_gt : ezawaDiffOp N d (sectorState N d m M hm hM v) i = 0 := by
      rw [ezawaDiffOp_apply, Finset.sum_eq_zero]
      intro j _
      rw [spinMinus_apply]
      split_ifs with h
      · by_cases hj : j.1 ≤ m
        · have hjm : j.1 = m := by omega
          have hmN : m < N := by omega
          have hMlt : M < (m + 1) * d := hEdge.resolve_left (ne_of_lt hmN)
          have hmd : M - j.1 * d < d := by rw [hjm]; rw [add_mul, one_mul] at hMlt; omega
          rw [sectorState_apply_le hm hM v hj, map_smul, annihilOp_pow_hermiteSchwartzC]
          have hprod0 : (∏ r ∈ Finset.range d, (((M - j.1 * d : ℕ) : ℝ) - r)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.mpr hmd) (sub_self _)
          simp [hprod0]
        · rw [sectorState_apply_gt hm hM v (not_le.mp hj), map_zero, smul_zero]
      · simp
    have hzero : sectorState N d m M hm hM v i = 0 := sectorState_apply_gt hm hM v hgt
    rw [hadj_gt, hdiff_gt, hzero, smul_zero, zero_add, zero_add,
      sectorState_apply_gt hm hM _ hgt]

/-- Every nonzero eigenvector of `ezawaSectorMat` yields a nonzero Schwartz eigenstate of
`ezawaOp` with the same eigenvalue. -/
theorem ezawaOp_sector_eigenvector {N d m M : ℕ} (hm : m ≤ N) (hM : m * d ≤ M)
    (hEdge : m = N ∨ M < (m + 1) * d) (lam E : ℝ) {v : Fin (m + 1) → ℂ} (hv : v ≠ 0)
    (heig : ezawaSectorMat N d m M hm hM lam *ᵥ v = (E : ℂ) • v) :
    sectorState N d m M hm hM v ≠ 0 ∧
      ezawaOp N d lam (sectorState N d m M hm hM v) = (E : ℂ) • sectorState N d m M hm hM v := by
  refine ⟨sectorState_ne_zero_of_ne_zero hm hM hv, ?_⟩
  rw [ezawaOp_sectorState N d m M hm hM hEdge lam v, heig]
  ext i x
  by_cases hi : i.1 ≤ m
  · simp [sectorState_apply_le hm hM _ hi, smul_eq_mul]; ring
  · simp [sectorState_apply_gt hm hM _ (not_le.mp hi)]

/-- Every ascending eigenvalue of `ezawaSectorMat` is realized by a nonzero Schwartz eigenstate
of `ezawaOp` in that sector. -/
theorem exists_ezawaOp_sector_eigenstate {N d m M : ℕ} (hm : m ≤ N) (hM : m * d ≤ M)
    (hEdge : m = N ∨ M < (m + 1) * d) (lam : ℝ)
    (j : Fin (Fintype.card (Fin (m + 1)))) :
    ∃ ψ : Fin (N + 1) → 𝓢(ℝ, ℂ), ψ ≠ 0 ∧
      ezawaOp N d lam ψ =
        (((ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j : ℝ) : ℂ) • ψ := by
  let hA := ezawaSectorMat_isHermitian N d m M hm hM lam
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
  let v : Fin (m + 1) → ℂ := ⇑(hA.eigenvectorBasis (e j.rev))
  have hv_ne : v ≠ 0 := by
    intro h0
    have hn : ‖hA.eigenvectorBasis (e j.rev)‖ = 1 :=
      hA.eigenvectorBasis.orthonormal.norm_eq_one (e j.rev)
    have h0' : hA.eigenvectorBasis (e j.rev) = 0 := by
      ext k; exact congrFun h0 k
    rw [h0', norm_zero] at hn
    norm_num at hn
  have hv_eig : ezawaSectorMat N d m M hm hM lam *ᵥ v =
      (hA.eigenvaluesInc j : ℂ) • v := by
    have hmul := hA.mulVec_eigenvectorBasis (e j.rev)
    rw [IsHermitian.eigenvalues_apply_equivOfCardEq, ← hA.eigenvaluesInc_rev_eq_eigenvalues₀,
      Fin.rev_rev] at hmul
    exact hmul
  exact ⟨sectorState N d m M hm hM v, ezawaOp_sector_eigenvector hm hM hEdge lam _ hv_ne hv_eig⟩

/-- Every `(n, i)` Fock–spin basis state `Pi.single i (hermiteSchwartzC n)` belongs to its
unique sector image under `fockSpinSectorEquiv`. -/
theorem singleSpinor_mem_sector (N d : ℕ) (hd : 0 < d) (n : ℕ) (i : Fin (N + 1)) :
    match fockSpinSectorEquiv N d hd (n, i) with
    | Sum.inl (n₀, j) =>
        Pi.single i (hermiteSchwartzC n) =
          sectorState N d N (N * d + n₀) le_rfl (Nat.le_add_right _ _) (Pi.single j 1)
    | Sum.inr ⟨k, r, j⟩ =>
        Pi.single i (hermiteSchwartzC n) =
          sectorState N d k.1 (k.1 * d + r.1) (le_of_lt k.isLt) (Nat.le_add_right _ _)
            (Pi.single j 1) := by
  by_cases h : N * d ≤ n + i.1 * d
  · rw [fockSpinSectorEquiv_apply_of_le hd h]
    dsimp only
    ext p x
    have hi : p.1 ≤ N := Nat.le_of_lt_succ p.isLt
    rw [sectorState_apply_le le_rfl (Nat.le_add_right _ _) (Pi.single i (1 : ℂ)) hi]
    by_cases hpi : p = i
    · subst hpi
      have hn : N * d + (n + p.1 * d - N * d) - p.1 * d = n := by
        have hid : p.1 * d ≤ N * d := Nat.mul_le_mul_right d hi
        omega
      rw [Pi.single_eq_same, show (⟨p.1, Nat.lt_succ_of_le hi⟩ : Fin (N + 1)) = p from rfl,
        Pi.single_eq_same, one_smul, hn]
    · simp [Pi.single_eq_of_ne hpi]
  · have hlt : n + i.1 * d < N * d := lt_of_not_ge h
    rw [fockSpinSectorEquiv_apply_of_lt hd hlt]
    dsimp only
    let k : Fin N := ⟨(n + i.1 * d) / d, Nat.div_lt_of_lt_mul (by rw [mul_comm d N]; exact hlt)⟩
    let r : Fin d := ⟨(n + i.1 * d) % d, Nat.mod_lt _ hd⟩
    let j : Fin (k.1 + 1) :=
      ⟨i.1, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr (Nat.le_add_left _ _))⟩
    have hM : k.1 * d + r.1 = n + i.1 * d := Nat.div_add_mod' (n + i.1 * d) d
    ext p x
    by_cases hp : p.1 ≤ k.1
    · rw [sectorState_apply_le (le_of_lt k.isLt) (Nat.le_add_right _ _) (Pi.single j 1) hp]
      by_cases hpi : p = i
      · subst hpi
        have hpe : (⟨p.1, Nat.lt_succ_of_le hp⟩ : Fin (k.1 + 1)) = j := Fin.ext rfl
        have hn : k.1 * d + r.1 - p.1 * d = n := by rw [hM]; omega
        rw [Pi.single_eq_same, hpe, Pi.single_eq_same, one_smul, hn]
      · have hne : (⟨p.1, Nat.lt_succ_of_le hp⟩ : Fin (k.1 + 1)) ≠ j := fun heq ↦
          hpi (Fin.ext (by simpa [j] using congrArg Fin.val heq))
        simp [Pi.single_eq_of_ne hpi, Pi.single_eq_of_ne hne]
    · have hgt : k.1 < p.1 := not_le.mp hp
      rw [sectorState_apply_gt (le_of_lt k.isLt) (Nat.le_add_right _ _) (Pi.single j 1) hgt]
      have hne : p ≠ i := fun heq ↦ by
        have hij : i.1 ≤ k.1 := (Nat.le_div_iff_mul_le hd).mpr (Nat.le_add_left _ _)
        omega
      simp [Pi.single_eq_of_ne hne]

/-- Completeness of the bulk + spectral-flow sector decomposition in `L²(ℝ, ℂ)^{N+1}`. -/
theorem sectorState_complete {N d : ℕ} (hd : 0 < d)
    (Φ : PiLp 2 (fun _ : Fin (N + 1) ↦ Lp ℂ 2 (volume : Measure ℝ)))
    (hbulk : ∀ (n₀ : ℕ) (v : Fin (N + 1) → ℂ),
      ⟪spinorToL2 (sectorState N d N (N * d + n₀) le_rfl (Nat.le_add_right _ _) v), Φ⟫_ℂ = 0)
    (hflow : ∀ (k : Fin N) (r : Fin d) (v : Fin (k.1 + 1) → ℂ),
      ⟪spinorToL2 (sectorState N d k.1 (k.1 * d + r.1) (le_of_lt k.isLt)
        (Nat.le_add_right _ _) v), Φ⟫_ℂ = 0) :
    Φ = 0 := by
  have hbasis (n : ℕ) (i : Fin (N + 1)) :
      ⟪spinorToL2 (Pi.single i (hermiteSchwartzC n)), Φ⟫_ℂ = 0 := by
    have hmem := singleSpinor_mem_sector N d hd n i
    rcases he : fockSpinSectorEquiv N d hd (n, i) with ⟨n₀, j⟩ | ⟨k, r, j⟩
    · rw [he] at hmem
      rw [hmem]
      exact hbulk n₀ (Pi.single j 1)
    · rw [he] at hmem
      rw [hmem]
      exact hflow k r (Pi.single j 1)
  have hcoord (i : Fin (N + 1)) (n : ℕ) : ⟪hermiteLpC n, Φ.ofLp i⟫_ℂ = 0 := by
    have hb := hbasis n i
    rw [spinorToL2_def, PiLp.inner_apply] at hb
    let e : Fin (N + 1) → 𝓢(ℝ, ℂ) := Pi.single i (hermiteSchwartzC n)
    have hsum : (∑ j : Fin (N + 1),
          ⟪(e j).toLp 2 (volume : Measure ℝ), Φ.ofLp j⟫_ℂ) =
        ⟪hermiteLpC n, Φ.ofLp i⟫_ℂ := by
      rw [Finset.sum_eq_single i]
      · simp [e, toLp_hermiteSchwartzC]
      · intro j _ hj
        simp [e, Pi.single_eq_of_ne hj, toLp_zero_schwartz]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    simpa [e, hsum] using hb
  apply PiLp.ext
  intro i
  change Φ.ofLp i = (0 : Lp ℂ 2 (volume : Measure ℝ))
  apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
  ext n
  rw [TauCeti.hermiteHilbertBasis_repr_apply, ← hermiteLpC_def, hcoord i n, map_zero,
    lp.coeFn_zero, Pi.zero_apply]

/-- Unpaired `k = 0` (`2S` zero components, `r : Fin d`) modes: `d` states `|r, +S⟩` with
exact constant dispersive energy `E = spinVal N * lam` (`eq:1688`). -/
theorem ezawaOp_unpairedMode (N d : ℕ) (r : Fin d) (lam : ℝ) :
    let ψ := sectorState N d 0 r.1 (Nat.zero_le N) (by simp) (fun _ ↦ 1)
    ψ = Pi.single 0 (hermiteSchwartzC r.1) ∧
      ψ ≠ 0 ∧
      ezawaOp N d lam ψ = ((spinVal N * lam : ℝ) : ℂ) • ψ := by
  intro ψ
  have hψ_eq : ψ = Pi.single 0 (hermiteSchwartzC r.1) := by
    ext i x
    dsimp only [ψ]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [sectorState_apply_le (Nat.zero_le N) (by simp) (fun _ ↦ 1) le_rfl]
      simp
    · rw [sectorState_apply_gt (Nat.zero_le N) (by simp) (fun _ ↦ 1) (Nat.succ_pos (j : ℕ))]
      simp
  have hEdge : (0 : ℕ) = N ∨ r.1 < (0 + 1) * d := Or.inr (by simp)
  have hmat : ezawaSectorMat N d 0 r.1 (Nat.zero_le N) (by simp) lam *ᵥ (fun _ ↦ (1 : ℂ)) =
      ((spinVal N * lam : ℝ) : ℂ) • (fun _ ↦ (1 : ℂ)) := by
    ext j
    fin_cases j
    simp [Matrix.mulVec, dotProduct, spinProj_zero, Complex.ofReal_mul, mul_comm]
  exact ⟨hψ_eq, ezawaOp_sector_eigenvector (Nat.zero_le N) (by simp) hEdge lam (spinVal N * lam)
    (fun h0 ↦ one_ne_zero (congrFun h0 0)) hmat⟩

/-! ### 3. Ascending eigenvalues, Lipschitz continuity, and Weyl `λ → ±∞` limits -/

/-- Exact ascending eigenvalues of `diagSpinMat N m hm`:
`λ_j = spinProj N (m - j) = spinVal N - (m - j)`. -/
theorem eigenvaluesInc_diagSpinMat (N m : ℕ) (hm : m ≤ N)
    (j : Fin (Fintype.card (Fin (m + 1)))) :
    (diagSpinMat_isHermitian N m hm).eigenvaluesInc j =
      spinProj N ⟨m - j.1, by have := j.isLt; simp only [Fintype.card_fin] at this; omega⟩ ∧
    (diagSpinMat_isHermitian N m hm).eigenvaluesInc j = spinVal N - ((m - j.1 : ℕ) : ℝ) := by
  have hjlt : j.1 < m + 1 := by simpa only [Fintype.card_fin] using j.isLt
  let dVec : Fin (m + 1) → ℝ := fun k ↦ spinVal N - ((m - k.1 : ℕ) : ℝ)
  have hd_mono : Monotone dVec := fun a b hab ↦ by
    dsimp only [dVec]
    have ha : a.1 ≤ m := Nat.le_of_lt_succ a.isLt
    have hb : b.1 ≤ m := Nat.le_of_lt_succ b.isLt
    have hsub : m - b.1 ≤ m - a.1 := Nat.sub_le_sub_left hab m
    have hcast : ((m - b.1 : ℕ) : ℝ) ≤ ((m - a.1 : ℕ) : ℝ) := Nat.cast_le.mpr hsub
    linarith
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.diagonal fun k ↦ (dVec k : ℂ)
  have hD : D.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro k; simp [IsSelfAdjoint]
  have hre : diagSpinMat N m hm = D.reindex Fin.revPerm Fin.revPerm := by
    ext a b
    simp only [diagSpinMat_apply, Matrix.reindex_apply, Matrix.submatrix_apply, D,
      Matrix.diagonal_apply, dVec]
    by_cases hab : a = b
    · subst hab
      have ha : a.1 ≤ m := Nat.le_of_lt_succ a.isLt
      simp [spinProj_def, spinVal_def, Nat.sub_sub_self ha]
    · simp [hab]
  have heig : (diagSpinMat_isHermitian N m hm).eigenvaluesInc j = dVec ⟨j.1, hjlt⟩ := by
    rw [IsHermitian.eigenvaluesInc_congr hre (diagSpinMat_isHermitian N m hm)
      (hD.reindex Fin.revPerm),
      IsHermitian.eigenvaluesInc_reindex hD Fin.revPerm j,
      hD.eigenvaluesInc_diagonal (𝕜 := ℂ) hd_mono]
    rfl
  refine ⟨?_, heig⟩
  dsimp only [dVec] at heig
  rw [heig, spinProj_def, spinVal_def]

/-- Lipschitz continuity of sector eigenvalues in `lam` with sharp constant `spinVal N`. -/
theorem abs_eigenvaluesInc_ezawaSectorMat_sub_le (N d m M : ℕ) (hm : m ≤ N) (hM : m * d ≤ M)
    (lam₁ lam₂ : ℝ) (j : Fin (Fintype.card (Fin (m + 1)))) :
    |(ezawaSectorMat_isHermitian N d m M hm hM lam₁).eigenvaluesInc j -
        (ezawaSectorMat_isHermitian N d m M hm hM lam₂).eigenvaluesInc j| ≤
      spinVal N * |lam₁ - lam₂| := by
  let Δ := lam₁ - lam₂
  let hD := diagSpinMat_isHermitian N m hm
  let h1 := ezawaSectorMat_isHermitian N d m M hm hM lam₁
  let h2 := ezawaSectorMat_isHermitian N d m M hm hM lam₂
  let hΔD := hD.real_smul Δ
  have hsum : ezawaSectorMat N d m M hm hM lam₁ =
      ezawaSectorMat N d m M hm hM lam₂ + (Δ : ℂ) • diagSpinMat N m hm := by
    rw [ezawaSectorMat_eq_smul_add, ezawaSectorMat_eq_smul_add]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Δ]
    push_cast; ring
  have hD_bound : ∀ k : Fin (Fintype.card (Fin (m + 1))), |hD.eigenvaluesInc k| ≤ spinVal N := by
    intro k
    rw [(eigenvaluesInc_diagSpinMat N m hm k).2, abs_le]
    have hk : k.1 < m + 1 := by simpa only [Fintype.card_fin] using k.isLt
    have hmk : (m - k.1 : ℕ) ≤ N := by omega
    have hmkR : ((m - k.1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmk
    have hnn : (0 : ℝ) ≤ ((m - k.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [spinVal_def]
    constructor <;> linarith
  have hΔD_bound : ∀ k : Fin (Fintype.card (Fin (m + 1))),
      |hΔD.eigenvaluesInc k| ≤ spinVal N * |Δ| := by
    intro k
    rcases le_total 0 Δ with hpos | hneg
    · rw [hD.eigenvaluesInc_real_smul_of_nonneg hpos hΔD k, abs_mul, abs_of_nonneg hpos]
      nlinarith [hD_bound k, abs_nonneg Δ]
    · rw [hD.eigenvaluesInc_real_smul_of_nonpos hneg hΔD k, abs_mul, abs_of_nonpos hneg]
      nlinarith [hD_bound k.rev, abs_nonneg Δ]
  have hcard : 0 < Fintype.card (Fin (m + 1)) := by simp
  have hj_lt : j.1 < Fintype.card (Fin (m + 1)) := j.isLt
  have hub := (abs_le.mp (hΔD_bound ⟨Fintype.card (Fin (m + 1)) - 1 - 0, by omega⟩)).2
  have hlb := (abs_le.mp (hΔD_bound ⟨0, hcard⟩)).1
  have h1_eq : h1.eigenvaluesInc j =
      (h2.add hΔD).eigenvaluesInc j := by
    exact congrFun (IsHermitian.eigenvaluesInc_congr hsum h1 (h2.add hΔD)) j
  rw [h1_eq]
  rw [abs_le]
  constructor
  · have hlower' : h2.eigenvaluesInc ⟨j.1 - 0, by omega⟩ + hΔD.eigenvaluesInc ⟨0, hcard⟩ ≤
        (h2.add hΔD).eigenvaluesInc j :=
      h2.le_eigenvaluesInc_add hΔD (h2.add hΔD) j ⟨0, hcard⟩ (Fin.zero_le j)
    have hj0 : (⟨j.1 - 0, by omega⟩ : Fin (Fintype.card (Fin (m + 1)))) = j :=
      Fin.ext (Nat.sub_zero j.1)
    rw [hj0] at hlower'
    linarith
  · have hupper' : (h2.add hΔD).eigenvaluesInc j ≤
        h2.eigenvaluesInc ⟨j.1 + 0, by omega⟩ +
          hΔD.eigenvaluesInc ⟨Fintype.card (Fin (m + 1)) - 1 - 0, by omega⟩ :=
      h2.eigenvaluesInc_add_le hΔD (h2.add hΔD) j (j := 0) (by omega)
    have hj0 : (⟨j.1 + 0, by omega⟩ : Fin (Fintype.card (Fin (m + 1)))) = j :=
      Fin.ext (Nat.add_zero j.1)
    rw [hj0] at hupper'
    linarith

theorem continuous_eigenvaluesInc_ezawaSectorMat (N d m M : ℕ) (hm : m ≤ N) (hM : m * d ≤ M)
    (j : Fin (Fintype.card (Fin (m + 1)))) :
    Continuous fun lam : ℝ ↦
      (ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j := by
  rw [Metric.continuous_iff]
  intro lam₀ ε hε
  have hS : 0 < spinVal N + 1 := by rw [spinVal_def]; positivity
  refine ⟨ε / (spinVal N + 1), div_pos hε hS, fun lam hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |(ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j -
        (ezawaSectorMat_isHermitian N d m M hm hM lam₀).eigenvaluesInc j|
      ≤ spinVal N * |lam - lam₀| :=
          abs_eigenvaluesInc_ezawaSectorMat_sub_le N d m M hm hM lam lam₀ j
    _ ≤ (spinVal N + 1) * |lam - lam₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (spinVal N + 1) * (ε / (spinVal N + 1)) :=
          mul_lt_mul_of_pos_left hdist hS
    _ = ε := mul_div_cancel₀ ε hS.ne'

/-- Uniform off-diagonal spectral bound `max(|λ_0(offDiag)|, |λ_m(offDiag)|)` for Weyl
asymptotics. -/
def ezawaOffDiagBound (N d m M : ℕ) : ℝ :=
  max |(ezawaOffDiagMat_isHermitian N d m M).eigenvaluesInc ⟨0, by simp⟩|
    |(ezawaOffDiagMat_isHermitian N d m M).eigenvaluesInc ⟨m, by simp⟩|

theorem ezawaOffDiagBound_nonneg (N d m M : ℕ) : 0 ≤ ezawaOffDiagBound N d m M :=
  le_trans (abs_nonneg _) (le_max_left _ _)

private theorem abs_eigenvaluesInc_ezawaSectorMat_sub_diag_le (N d m M : ℕ) (hm : m ≤ N)
    (hM : m * d ≤ M) (lam : ℝ) (j : Fin (Fintype.card (Fin (m + 1)))) :
    |(ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j -
        ((diagSpinMat_isHermitian N m hm).real_smul lam).eigenvaluesInc j| ≤
      ezawaOffDiagBound N d m M := by
  let hA := (diagSpinMat_isHermitian N m hm).real_smul lam
  let hB := ezawaOffDiagMat_isHermitian N d m M
  let hS := ezawaSectorMat_isHermitian N d m M hm hM lam
  have heq : ezawaSectorMat N d m M hm hM lam =
      (lam : ℂ) • diagSpinMat N m hm + ezawaOffDiagMat N d m M :=
    ezawaSectorMat_eq_smul_add N d m M hm hM lam
  have hS_eq : hS.eigenvaluesInc j = (hA.add hB).eigenvaluesInc j :=
    congrFun (IsHermitian.eigenvaluesInc_congr heq hS (hA.add hB)) j
  have hj_lt : j.1 < Fintype.card (Fin (m + 1)) := j.isLt
  have hup := hA.eigenvaluesInc_add_le hB (hA.add hB) j (j := 0) (by omega)
  have hlo := hA.le_eigenvaluesInc_add hB (hA.add hB) j ⟨0, by simp⟩ (Fin.zero_le j)
  have hj0a : (⟨j.1 + 0, by omega⟩ : Fin (Fintype.card (Fin (m + 1)))) = j :=
    Fin.ext (Nat.add_zero j.1)
  have hj0b : (⟨j.1 - 0, by omega⟩ : Fin (Fintype.card (Fin (m + 1)))) = j :=
    Fin.ext (Nat.sub_zero j.1)
  have hlast : (⟨Fintype.card (Fin (m + 1)) - 1 - 0, by omega⟩ :
      Fin (Fintype.card (Fin (m + 1)))) = ⟨m, by simp⟩ :=
    Fin.ext (by simp)
  rw [hj0a, hlast] at hup
  rw [hj0b] at hlo
  have h0b : -ezawaOffDiagBound N d m M ≤ hB.eigenvaluesInc ⟨0, by simp⟩ := by
    have := (abs_le.mp (le_max_left
      |(ezawaOffDiagMat_isHermitian N d m M).eigenvaluesInc ⟨0, by simp⟩|
      |(ezawaOffDiagMat_isHermitian N d m M).eigenvaluesInc ⟨m, by simp⟩|)).1
    simpa [ezawaOffDiagBound] using this
  have hmb : hB.eigenvaluesInc ⟨m, by simp⟩ ≤ ezawaOffDiagBound N d m M := by
    have := (abs_le.mp (le_max_right
      |(ezawaOffDiagMat_isHermitian N d m M).eigenvaluesInc ⟨0, by simp⟩|
      |(ezawaOffDiagMat_isHermitian N d m M).eigenvaluesInc ⟨m, by simp⟩|)).2
    simpa [ezawaOffDiagBound] using this
  rw [hS_eq, abs_le]
  constructor <;> linarith

/-- Explicit Weyl `1 / lam` bound for `lam > 0`. -/
theorem abs_eigenvaluesInc_ezawaSectorMat_div_sub_le_pos (N d m M : ℕ) (hm : m ≤ N)
    (hM : m * d ≤ M) {lam : ℝ} (hlam : 0 < lam) (j : Fin (Fintype.card (Fin (m + 1)))) :
    |(ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j / lam -
        (spinVal N - ((m - j.1 : ℕ) : ℝ))| ≤
      ezawaOffDiagBound N d m M / lam := by
  have h1 := abs_eigenvaluesInc_ezawaSectorMat_sub_diag_le N d m M hm hM lam j
  rw [(diagSpinMat_isHermitian N m hm).eigenvaluesInc_real_smul_of_nonneg hlam.le _ j,
    (eigenvaluesInc_diagSpinMat N m hm j).2] at h1
  have hdiv : (ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j / lam -
      (spinVal N - ((m - j.1 : ℕ) : ℝ)) =
      ((ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j -
        lam * (spinVal N - ((m - j.1 : ℕ) : ℝ))) / lam := by
    field_simp [hlam.ne']
  rw [hdiv, abs_div, abs_of_pos hlam]
  exact div_le_div_of_nonneg_right h1 hlam.le

/-- Weyl asymptotic limit at `λ → +∞`: `λ_j(H_sector(λ)) / λ → S - (m - j)`. -/
theorem tendsto_eigenvaluesInc_ezawaSectorMat_div_atTop (N d m M : ℕ) (hm : m ≤ N)
    (hM : m * d ≤ M) (j : Fin (Fintype.card (Fin (m + 1)))) :
    Filter.Tendsto
      (fun lam : ℝ ↦ (ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j / lam)
      Filter.atTop (nhds (spinVal N - ((m - j.1 : ℕ) : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C := ezawaOffDiagBound N d m M
  refine ⟨max 1 (C / ε + 1), fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlam)
  have hCε : C / ε < lam := by
    have := le_trans (le_max_right 1 (C / ε + 1)) hlam
    linarith
  have hdiv : C / lam < ε := by
    rw [div_lt_iff₀ hlam_pos]
    rwa [div_lt_iff₀ hε, mul_comm] at hCε
  rw [Real.dist_eq]
  exact lt_of_le_of_lt
    (abs_eigenvaluesInc_ezawaSectorMat_div_sub_le_pos N d m M hm hM hlam_pos j) hdiv

theorem tendsto_eigenvaluesInc_ezawaSectorMat_div_abs_atTop (N d m M : ℕ) (hm : m ≤ N)
    (hM : m * d ≤ M) (j : Fin (Fintype.card (Fin (m + 1)))) :
    Filter.Tendsto
      (fun lam : ℝ ↦ (ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j / |lam|)
      Filter.atTop (nhds (spinVal N - ((m - j.1 : ℕ) : ℝ))) := by
  refine (tendsto_eigenvaluesInc_ezawaSectorMat_div_atTop N d m M hm hM j).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [abs_of_pos hlam]

/-- Explicit Weyl `1 / (-lam)` bound for `lam < 0`. -/
theorem abs_eigenvaluesInc_ezawaSectorMat_div_sub_le_neg (N d m M : ℕ) (hm : m ≤ N)
    (hM : m * d ≤ M) {lam : ℝ} (hlam : lam < 0) (j : Fin (Fintype.card (Fin (m + 1)))) :
    |(ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j / (-lam) -
        (-(spinVal N - (j.1 : ℝ)))| ≤
      ezawaOffDiagBound N d m M / (-lam) := by
  have h1 := abs_eigenvaluesInc_ezawaSectorMat_sub_diag_le N d m M hm hM lam j
  rw [(diagSpinMat_isHermitian N m hm).eigenvaluesInc_real_smul_of_nonpos hlam.le _ j,
    (eigenvaluesInc_diagSpinMat N m hm j.rev).2] at h1
  have hj_le : j.1 ≤ m := by
    have := j.isLt; simp only [Fintype.card_fin] at this; omega
  have hrev : m - j.rev.1 = j.1 := by
    have hval := Fin.val_rev j
    simp only [Fintype.card_fin] at hval
    omega
  rw [hrev] at h1
  have hneg : 0 < -lam := neg_pos.mpr hlam
  have hdiv : (ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j / (-lam) -
      (-(spinVal N - (j.1 : ℝ))) =
      ((ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j -
        lam * (spinVal N - (j.1 : ℝ))) / (-lam) := by
    have h11 : lam * (spinVal N - (j.1 : ℝ)) / (-lam) = -(spinVal N - (j.1 : ℝ)) := by
      rw [div_neg, mul_div_cancel_left₀ _ hlam.ne]
    rw [sub_div, h11]
  rw [hdiv, abs_div, abs_of_pos hneg]
  exact div_le_div_of_nonneg_right h1 hneg.le

/-- Weyl asymptotic limit at `λ → -∞`: `λ_j(H_sector(λ)) / |λ| → -(S - j)`. -/
theorem tendsto_eigenvaluesInc_ezawaSectorMat_div_abs_atBot (N d m M : ℕ) (hm : m ≤ N)
    (hM : m * d ≤ M) (j : Fin (Fintype.card (Fin (m + 1)))) :
    Filter.Tendsto
      (fun lam : ℝ ↦ (ezawaSectorMat_isHermitian N d m M hm hM lam).eigenvaluesInc j / |lam|)
      Filter.atBot (nhds (-(spinVal N - (j.1 : ℝ)))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atBot]
  let C := ezawaOffDiagBound N d m M
  refine ⟨-max 1 (C / ε + 1), fun lam hlam ↦ ?_⟩
  have hlam_neg : lam < 0 := lt_of_le_of_lt hlam (neg_lt_zero.mpr (lt_of_lt_of_le zero_lt_one
    (le_max_left _ _)))
  have hneg_pos : 0 < -lam := neg_pos.mpr hlam_neg
  have hCε : C / ε < -lam := by
    have hle : max 1 (C / ε + 1) ≤ -lam := by linarith
    have := le_trans (le_max_right 1 (C / ε + 1)) hle
    linarith
  have hdiv : C / (-lam) < ε := by
    rw [div_lt_iff₀ hneg_pos]
    rwa [div_lt_iff₀ hε, mul_comm] at hCε
  rw [Real.dist_eq, abs_of_neg hlam_neg]
  exact lt_of_le_of_lt
    (abs_eigenvaluesInc_ezawaSectorMat_div_sub_le_neg N d m M hm hM hlam_neg j) hdiv

/-! ### 4. Main Theorem: Spectral Flow = Fredholm Index = Negative Chern Number -/

/-- At `λ → +∞`, a size-`(k + 1)` spectral-flow sector has an energy level approaching
`spinProj N i * λ` iff `i ≤ k`. -/
theorem exists_posSlope_eq_spinProj_iff (N : ℕ) (k : Fin N) (i : Fin (N + 1)) :
    (∃ j : Fin (Fintype.card (Fin (k.1 + 1))),
      spinVal N - ((k.1 - j.1 : ℕ) : ℝ) = spinProj N i) ↔ i.1 ≤ k.1 := by
  constructor
  · rintro ⟨j, hj⟩
    rw [spinVal_def, spinProj_def] at hj
    have hcast : ((k.1 - j.1 : ℕ) : ℝ) = (i.1 : ℝ) := by linarith
    have hnat : k.1 - j.1 = i.1 := Nat.cast_injective hcast
    omega
  · intro hik
    have hjlt : k.1 - i.1 < Fintype.card (Fin (k.1 + 1)) := by
      simp only [Fintype.card_fin]; omega
    refine ⟨⟨k.1 - i.1, hjlt⟩, ?_⟩
    have hsub : k.1 - (k.1 - i.1) = i.1 := Nat.sub_sub_self hik
    rw [hsub, spinVal_def, spinProj_def]

/-- At `λ → -∞`, a size-`(k + 1)` spectral-flow sector has an energy level approaching
`spinProj N i * |λ|` iff `N - i ≤ k`. -/
theorem exists_negSlope_eq_spinProj_iff (N : ℕ) (k : Fin N) (i : Fin (N + 1)) :
    (∃ j : Fin (Fintype.card (Fin (k.1 + 1))),
      -(spinVal N - (j.1 : ℝ)) = spinProj N i) ↔ N - i.1 ≤ k.1 := by
  have hiN : i.1 ≤ N := Nat.le_of_lt_succ i.isLt
  constructor
  · rintro ⟨j, hj⟩
    rw [spinVal_def, spinProj_def] at hj
    have hjR : (j.1 : ℝ) = (N : ℝ) - (i.1 : ℝ) := by linarith
    have hcast : (j.1 : ℝ) = ((N - i.1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hiN]; exact hjR
    have hnat : j.1 = N - i.1 := Nat.cast_injective hcast
    have hjlt : j.1 < k.1 + 1 := by simpa only [Fintype.card_fin] using j.isLt
    omega
  · intro hNik
    have hjlt : N - i.1 < Fintype.card (Fin (k.1 + 1)) := by
      simp only [Fintype.card_fin]; omega
    refine ⟨⟨N - i.1, hjlt⟩, ?_⟩
    rw [Nat.cast_sub hiN, spinVal_def, spinProj_def]
    ring

/-- Weyl limit characterization at `λ → +∞` for sector `(k, r)`. -/
theorem exists_tendsto_atTop_eq_spinProj_iff (N d : ℕ) (k : Fin N) (r : Fin d)
    (i : Fin (N + 1)) :
    (∃ j : Fin (Fintype.card (Fin (k.1 + 1))),
      Filter.Tendsto
        (fun lam : ℝ ↦ (ezawaSectorMat_isHermitian N d k.1 (k.1 * d + r.1)
          (le_of_lt k.isLt) (Nat.le_add_right _ _) lam).eigenvaluesInc j / |lam|)
        Filter.atTop (nhds (spinProj N i))) ↔ i.1 ≤ k.1 := by
  rw [← exists_posSlope_eq_spinProj_iff N k i]
  refine exists_congr fun j ↦ ⟨fun ht ↦ ?_, fun heq ↦ ?_⟩
  · exact tendsto_nhds_unique
      (tendsto_eigenvaluesInc_ezawaSectorMat_div_abs_atTop N d k.1 (k.1 * d + r.1)
        (le_of_lt k.isLt) (Nat.le_add_right _ _) j) ht
  · rw [← heq]
    exact tendsto_eigenvaluesInc_ezawaSectorMat_div_abs_atTop N d k.1 (k.1 * d + r.1)
      (le_of_lt k.isLt) (Nat.le_add_right _ _) j

/-- Weyl limit characterization at `λ → -∞` for sector `(k, r)`. -/
theorem exists_tendsto_atBot_eq_spinProj_iff (N d : ℕ) (k : Fin N) (r : Fin d)
    (i : Fin (N + 1)) :
    (∃ j : Fin (Fintype.card (Fin (k.1 + 1))),
      Filter.Tendsto
        (fun lam : ℝ ↦ (ezawaSectorMat_isHermitian N d k.1 (k.1 * d + r.1)
          (le_of_lt k.isLt) (Nat.le_add_right _ _) lam).eigenvaluesInc j / |lam|)
        Filter.atBot (nhds (spinProj N i))) ↔ N - i.1 ≤ k.1 := by
  rw [← exists_negSlope_eq_spinProj_iff N k i]
  refine exists_congr fun j ↦ ⟨fun ht ↦ ?_, fun heq ↦ ?_⟩
  · exact tendsto_nhds_unique
      (tendsto_eigenvaluesInc_ezawaSectorMat_div_abs_atBot N d k.1 (k.1 * d + r.1)
        (le_of_lt k.isLt) (Nat.le_add_right _ _) j) ht
  · rw [← heq]
    exact tendsto_eigenvaluesInc_ezawaSectorMat_div_abs_atBot N d k.1 (k.1 * d + r.1)
      (le_of_lt k.isLt) (Nat.le_add_right _ _) j

/-- Number of spectral-flow sector states joining the `spinProj N i` branch as `λ → +∞`. -/
def posSlopeCount (N d : ℕ) (i : Fin (N + 1)) : ℕ :=
  ((Finset.univ : Finset (Fin N × Fin d)).filter fun p ↦ i.1 ≤ p.1.1).card

theorem posSlopeCount_def (N d : ℕ) (i : Fin (N + 1)) :
    posSlopeCount N d i =
      ((Finset.univ : Finset (Fin N × Fin d)).filter fun p ↦ i.1 ≤ p.1.1).card := (rfl)

/-- Number of spectral-flow sector states joining the `spinProj N i` branch as `λ → -∞`. -/
def negSlopeCount (N d : ℕ) (i : Fin (N + 1)) : ℕ :=
  ((Finset.univ : Finset (Fin N × Fin d)).filter fun p ↦ N - i.1 ≤ p.1.1).card

theorem negSlopeCount_def (N d : ℕ) (i : Fin (N + 1)) :
    negSlopeCount N d i =
      ((Finset.univ : Finset (Fin N × Fin d)).filter fun p ↦ N - i.1 ≤ p.1.1).card := (rfl)

/-- Net spectral flow `Δ𝒩_{m_S} = posSlopeCount - negSlopeCount` gained by the `spinProj N i`
branch as `λ` is swept from `-∞` to `+∞`. -/
def netSpectralFlow (N d : ℕ) (i : Fin (N + 1)) : ℤ :=
  (posSlopeCount N d i : ℤ) - (negSlopeCount N d i : ℤ)

theorem netSpectralFlow_def (N d : ℕ) (i : Fin (N + 1)) :
    netSpectralFlow N d i = (posSlopeCount N d i : ℤ) - (negSlopeCount N d i : ℤ) := (rfl)

private lemma card_filter_le_fin (N m : ℕ) :
    ((Finset.univ : Finset (Fin N)).filter fun k ↦ m ≤ k.1).card = N - m := by
  have hbi : ((Finset.univ : Finset (Fin N)).filter fun k ↦ m ≤ k.1).card =
      (Finset.Ico m N).card := by
    refine Finset.card_bij (fun k _ ↦ k.1)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun n hn ↦ ?_)
    obtain ⟨hmn, hnN⟩ := Finset.mem_Ico.mp hn
    exact ⟨⟨n, hnN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmn⟩, rfl⟩
  rw [hbi, Nat.card_Ico]

theorem posSlopeCount_eq (N d : ℕ) (i : Fin (N + 1)) :
    posSlopeCount N d i = (N - i.1) * d := by
  rw [posSlopeCount_def]
  have hprod : ((Finset.univ : Finset (Fin N × Fin d)).filter fun p ↦ i.1 ≤ p.1.1) =
      ((Finset.univ : Finset (Fin N)).filter fun k ↦ i.1 ≤ k.1) ×ˢ
        (Finset.univ : Finset (Fin d)) := by
    ext ⟨k, r⟩
    simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_filter_le_fin N i.1]

theorem negSlopeCount_eq (N d : ℕ) (i : Fin (N + 1)) :
    negSlopeCount N d i = i.1 * d := by
  rw [negSlopeCount_def]
  have hprod : ((Finset.univ : Finset (Fin N × Fin d)).filter fun p ↦ N - i.1 ≤ p.1.1) =
      ((Finset.univ : Finset (Fin N)).filter fun k ↦ N - i.1 ≤ k.1) ×ˢ
        (Finset.univ : Finset (Fin d)) := by
    ext ⟨k, r⟩
    simp
  have hiN : i.1 ≤ N := Nat.le_of_lt_succ i.isLt
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_filter_le_fin N (N - i.1), Nat.sub_sub_self hiN]

theorem posSlopeCount_eq_card_tendsto (N d : ℕ) (i : Fin (N + 1))
    [DecidablePred fun p : Fin N × Fin d ↦
      ∃ j : Fin (Fintype.card (Fin (p.1.1 + 1))),
        Filter.Tendsto
          (fun lam : ℝ ↦ (ezawaSectorMat_isHermitian N d p.1.1 (p.1.1 * d + p.2.1)
            (le_of_lt p.1.isLt) (Nat.le_add_right _ _) lam).eigenvaluesInc j / |lam|)
          Filter.atTop (nhds (spinProj N i))] :
    posSlopeCount N d i =
      ((Finset.univ : Finset (Fin N × Fin d)).filter fun p : Fin N × Fin d ↦
        ∃ j : Fin (Fintype.card (Fin (p.1.1 + 1))),
          Filter.Tendsto
            (fun lam : ℝ ↦ (ezawaSectorMat_isHermitian N d p.1.1 (p.1.1 * d + p.2.1)
              (le_of_lt p.1.isLt) (Nat.le_add_right _ _) lam).eigenvaluesInc j / |lam|)
            Filter.atTop (nhds (spinProj N i))).card := by
  rw [posSlopeCount_def]
  congr 1
  exact Finset.filter_congr fun p _ ↦ (exists_tendsto_atTop_eq_spinProj_iff N d p.1 p.2 i).symm

theorem negSlopeCount_eq_card_tendsto (N d : ℕ) (i : Fin (N + 1))
    [DecidablePred fun p : Fin N × Fin d ↦
      ∃ j : Fin (Fintype.card (Fin (p.1.1 + 1))),
        Filter.Tendsto
          (fun lam : ℝ ↦ (ezawaSectorMat_isHermitian N d p.1.1 (p.1.1 * d + p.2.1)
            (le_of_lt p.1.isLt) (Nat.le_add_right _ _) lam).eigenvaluesInc j / |lam|)
          Filter.atBot (nhds (spinProj N i))] :
    negSlopeCount N d i =
      ((Finset.univ : Finset (Fin N × Fin d)).filter fun p : Fin N × Fin d ↦
        ∃ j : Fin (Fintype.card (Fin (p.1.1 + 1))),
          Filter.Tendsto
            (fun lam : ℝ ↦ (ezawaSectorMat_isHermitian N d p.1.1 (p.1.1 * d + p.2.1)
              (le_of_lt p.1.isLt) (Nat.le_add_right _ _) lam).eigenvaluesInc j / |lam|)
            Filter.atBot (nhds (spinProj N i))).card := by
  rw [negSlopeCount_def]
  congr 1
  exact Finset.filter_congr fun p _ ↦ (exists_tendsto_atBot_eq_spinProj_iff N d p.1 p.2 i).symm

theorem netSpectralFlow_eq (N d : ℕ) (i : Fin (N + 1)) :
    netSpectralFlow N d i = ((N : ℤ) - 2 * (i.1 : ℤ)) * (d : ℤ) := by
  rw [netSpectralFlow_def, posSlopeCount_eq, negSlopeCount_eq]
  have hiN : (i.1 : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr (Nat.le_of_lt_succ i.isLt)
  push_cast
  rw [Int.ofNat_sub (Nat.le_of_lt_succ i.isLt)]
  ring

theorem coe_netSpectralFlow_eq (N d : ℕ) (i : Fin (N + 1)) :
    (netSpectralFlow N d i : ℝ) = 2 * spinProj N i * (d : ℝ) := by
  rw [netSpectralFlow_eq, spinProj_def]
  push_cast
  ring

theorem netSpectralFlow_eq_index (N d : ℕ) (i : Fin (N + 1)) (hi : 2 * (i : ℕ) ≤ N) :
    netSpectralFlow N d i =
      ContinuousLinearMap.index (ezawaComplexPow N d (N - 2 * (i : ℕ)) i) := by
  rw [netSpectralFlow_eq, index_ezawaComplexPow N d i hi]
  push_cast
  rw [Int.ofNat_sub hi]
  push_cast
  ring

theorem coe_netSpectralFlow_eq_neg_ezawa_chernNumber (N d : ℕ) (hd : 1 ≤ d)
    (i : Fin (N + 1)) :
    (netSpectralFlow N d i : ℝ) =
      -sphereChernNumber
        (TauCeti.SmoothForm.mpullback (ezawaSphereMap d) (contMDiff_ezawaSphereMap d)
          (spinTargetBerryCurv (spinProj N i))) := by
  rw [coe_netSpectralFlow_eq, ezawa_chernNumber_eq (spinProj N i) hd]
  ring

/-- General monopole–spectral-flow identity for any smooth sphere map `f : S² → S²` at a
regular value `y`: `2 m_S deg(f) = -C_{m_S}(f)` (`eq:spectral_flow_simple`,
`eq:chern_berry_mon_gen`). -/
theorem spin_spectralFlow_eq_neg_chern_of_deg (mS : ℝ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hy : TauCeti.IsRegularValue (𝓡 2) (𝓡 2) f y) :
    2 * mS *
        (TauCeti.degreeAtRegularValue stdSphereOrientation stdSphereOrientation f y : ℝ) =
      -sphereChernNumber (TauCeti.SmoothForm.mpullback f hf (spinTargetBerryCurv mS)) := by
  rw [chernNumber_mpullback_eq_neg_two_mul_degree mS hf hy]
  ring

private lemma eXSphere_two_eq_zero : WithLp.ofLp eXSphere.1 2 = 0 := by
  have hpre : ezawaSphereMap 1 (ezawaPreimageX 1 0) = eXSphere :=
    (ezawaSphereMap_preimage_eXSphere_iff le_rfl _).mpr ⟨0, rfl⟩
  have h2 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ WithLp.ofLp v.1 2) hpre
  change WithLp.ofLp (ezawaSphereMap 1 (ezawaPreimageX 1 0) : EuclideanSpace ℝ (Fin 3)) 2 =
    WithLp.ofLp eXSphere.1 2 at h2
  rw [ezawaSphereMap_def, coe_normalizedSphereMap] at h2
  simpa [NormedSpace.normalize, ezawaMap_two, ezawaPreimageX_two] using h2.symm

/-- **Main Theorem: Berry-Chern Monopole–Spectral Flow–Fredholm Index Correspondence**
(`eq:flow_index`–`eq:index_value`, `eq:spectral_flow_simple`, `eq:chern_model`):
for any `1 ≤ d` and `2 * i ≤ N` (`m_S = N / 2 - i ≥ 0`), the net spectral flow equals
`(N - 2 * i) * d`, `2 * m_S * d`, the Fredholm index of `D^{2 m_S}`, the negative Ezawa Chern
number `-C_{m_S}(h_d)`, and `2 * m_S * deg(h_d)` from the general regular sphere-map formula. -/
theorem spectralFlow_eq_index_and_neg_chern (N d : ℕ) (hd : 1 ≤ d) (i : Fin (N + 1))
    (hi : 2 * (i : ℕ) ≤ N) :
    netSpectralFlow N d i = ((N : ℤ) - 2 * (i.1 : ℤ)) * (d : ℤ) ∧
      (netSpectralFlow N d i : ℝ) = 2 * spinProj N i * (d : ℝ) ∧
      netSpectralFlow N d i =
        ContinuousLinearMap.index (ezawaComplexPow N d (N - 2 * (i : ℕ)) i) ∧
      (netSpectralFlow N d i : ℝ) =
        -sphereChernNumber
          (TauCeti.SmoothForm.mpullback (ezawaSphereMap d) (contMDiff_ezawaSphereMap d)
            (spinTargetBerryCurv (spinProj N i))) ∧
      2 * spinProj N i *
          (TauCeti.degreeAtRegularValue stdSphereOrientation stdSphereOrientation
            (ezawaSphereMap d) eXSphere : ℝ) =
        -sphereChernNumber
          (TauCeti.SmoothForm.mpullback (ezawaSphereMap d) (contMDiff_ezawaSphereMap d)
            (spinTargetBerryCurv (spinProj N i))) := by
  refine ⟨netSpectralFlow_eq N d i, coe_netSpectralFlow_eq N d i,
    netSpectralFlow_eq_index N d i hi, coe_netSpectralFlow_eq_neg_ezawa_chernNumber N d hd i, ?_⟩
  exact spin_spectralFlow_eq_neg_chern_of_deg (spinProj N i) (contMDiff_ezawaSphereMap d)
    (ezawaSphereMap_isRegularValue_of_equator hd eXSphere_two_eq_zero)

end Papers.arxiv_2110_13024

end
