module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. Kaicher, "Low-rank decomposition
   for quantum simulations with complex basis functions", arXiv:2109.09404 (v1),
   https://arxiv.org/abs/2109.09404. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09404.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples for Low-Rank Fermionic Decomposition

Explicit counterexamples for three errata in Michael P. Kaicher's *Low-rank decomposition for
quantum simulations with complex basis functions* (`arXiv:2109.09404v1`), proved under standard
Lean axioms on canonical carriers from `Papers.arxiv_2109_09404.Defs`.

## Main declarations

- `Papers.arxiv_2109_09404.sampleTensorTwo`,
  `Papers.arxiv_2109_09404.isEightfoldSymmetric_sampleTensorTwo`,
  `Papers.arxiv_2109_09404.sampleTensorTwo_ne_zero`
- `Papers.arxiv_2109_09404.not_exists_nonneg_orthogonal_diag_of_ne_zero`,
  `Papers.arxiv_2109_09404.sampleTensorTwo_neg_eigenvalue`
- `Papers.arxiv_2109_09404.mixedOrthogonalTwo`,
  `Papers.arxiv_2109_09404.mixedOrthogonalTwo_mem_orthogonalGroup`,
  `Papers.arxiv_2109_09404.flattenTensor_sampleTensorTwo_eq_mixedOrthogonalTwo`,
  `Papers.arxiv_2109_09404.mixedOrthogonalTwo_not_disjoint_sym_skew`
- `Papers.arxiv_2109_09404.literalRotatedAnnihilateSym_fails_car_and_recovery`,
  `Papers.arxiv_2109_09404.literalRotatedAnnihilateSkew_fails_adjoint_car_and_nm10`

## Source correspondence

- `kaicher_JMP_submission_1.tex` (`arXiv:2109.09404v1`):
  - Eq. `\eqref{p1079}`: `not_exists_nonneg_orthogonal_diag_of_ne_zero`,
    `sampleTensorTwo_neg_eigenvalue`.
  - Eqs. `\eqref{p1084}`–`\eqref{p1087}`: `mixedOrthogonalTwo_not_disjoint_sym_skew`.
  - Eqs. `\eqref{p1066}`–`\eqref{p1067}`, `\eqref{nm10}`:
    `literalRotatedAnnihilateSym_fails_car_and_recovery`,
    `literalRotatedAnnihilateSkew_fails_adjoint_car_and_nm10`.

## Formalization Notes

- Refutes non-negativity of $\Sigma^{[h]}$ in Eq. `\eqref{p1079}`
  (`not_exists_nonneg_orthogonal_diag_of_ne_zero`).
- Refutes $L_{\mathcal S} \cap L_{\mathcal A} = \emptyset$ between Eqs. `\eqref{p1086}` and
  `\eqref{p1087}` (`mixedOrthogonalTwo_not_disjoint_sym_skew`).
- Refutes the literal annihilation formulas in Eq. `\eqref{p1067}` and their insertion into
  Eq. `\eqref{nm10}` (`literalRotatedAnnihilateSym_fails_car_and_recovery`,
  `literalRotatedAnnihilateSkew_fails_adjoint_car_and_nm10`).
-/

public section

namespace Papers.arxiv_2109_09404

open scoped BigOperators Matrix

section SampleTensor

/-- Concrete nonzero two-orbital four-index real tensor taking value `1` on `(0, 1, 0, 1)` and
`(1, 0, 1, 0)`, `-1` on `(0, 1, 1, 0)` and `(1, 0, 0, 1)`, and `0` elsewhere. -/
def sampleTensorTwo : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun p q r s ↦ if p = q ∨ r = s then 0 else if p = r then 1 else -1

/-- Definitional expansion of `sampleTensorTwo`. -/
theorem sampleTensorTwo_def :
    sampleTensorTwo =
      fun p q r s ↦ if p = q ∨ r = s then 0 else if p = r then 1 else -1 := by
  rfl

/-- Entrywise evaluation of `sampleTensorTwo`. -/
@[simp, grind =]
theorem sampleTensorTwo_apply (p q r s : Fin 2) :
    sampleTensorTwo p q r s = if p = q ∨ r = s then 0 else if p = r then 1 else -1 := by
  rfl

/-- `sampleTensorTwo` satisfies the eight-fold fermionic interaction symmetry. -/
theorem isEightfoldSymmetric_sampleTensorTwo : IsEightfoldSymmetric sampleTensorTwo := by
  rw [isEightfoldSymmetric_iff]
  refine ⟨?_, ?_, ?_⟩ <;> intro p q r s <;>
    fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> simp

/-- `sampleTensorTwo` is nonzero. -/
theorem sampleTensorTwo_ne_zero : sampleTensorTwo ≠ 0 := by
  intro h; have h0 := congrArg (fun f ↦ f 0 1 0 1) h; simp at h0

end SampleTensor

section IndefiniteSpectrum

/-- For any eight-fold symmetric tensor `h`, every diagonal entry of `flattenTensor h` vanishes,
so `(flattenTensor h).trace = 0`. -/
private lemma flattenTensor_trace_eq_zero {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hsym : IsEightfoldSymmetric h) :
    (flattenTensor h).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun L _ ↦ ?_
  rw [Matrix.diag_apply, flattenTensor_apply]
  have hswap := (isEightfoldSymmetric_iff h).mp hsym |>.1 L.1 L.1 L.2 L.2
  linarith

/-- No nonzero eight-fold symmetric tensor admits an orthogonal diagonalization
`flattenTensor h = O * diagonal σ * Oᵀ` with everywhere non-negative diagonal entries `σ`. -/
theorem not_exists_nonneg_orthogonal_diag_of_ne_zero {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hsym : IsEightfoldSymmetric h) (hne : h ≠ 0) :
    ¬ ∃ (O : Matrix.orthogonalGroup (Fin N × Fin N) ℝ) (σ : Fin N × Fin N → ℝ),
      (∀ L, 0 ≤ σ L) ∧
      flattenTensor h = (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) *
        Matrix.diagonal σ * (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)ᵀ := by
  rintro ⟨O, σ, hnonneg, hdiag⟩
  have hOM : (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)ᵀ *
      (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin N × Fin N) ℝ).mp O.2
  have htr : ∑ L : Fin N × Fin N, σ L = 0 := by
    have h0 := flattenTensor_trace_eq_zero hsym
    rw [hdiag, Matrix.trace_mul_cycle, hOM, Matrix.one_mul, Matrix.trace_diagonal] at h0
    exact h0
  have hσ0 : ∀ L : Fin N × Fin N, σ L = 0 := fun L ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun L' _ ↦ hnonneg L').mp htr L (Finset.mem_univ L)
  have hflat0 : flattenTensor h = 0 := by rw [hdiag, funext hσ0]; simp
  apply hne
  funext p q r s
  simpa using congrArg (fun A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ ↦ A (p, s) (q, r))
    hflat0

/-- The flattened matrix `flattenTensor sampleTensorTwo` has an explicit `-1` eigenvector. -/
theorem sampleTensorTwo_neg_eigenvalue :
    ∃ v : Fin 2 × Fin 2 → ℝ, v ≠ 0 ∧
      flattenTensor sampleTensorTwo *ᵥ v = (-1 : ℝ) • v := by
  let v : Fin 2 × Fin 2 → ℝ := fun L ↦ if L = (0, 0) ∨ L = (1, 1) then 1 else 0
  refine ⟨v, fun hv ↦ by have hv0 := congrFun hv (0, 0); simp [v] at hv0, ?_⟩
  ext ⟨p, s⟩
  fin_cases p <;> fin_cases s <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, v]

end IndefiniteSpectrum

section MixedSliceDecomposition

private lemma sqrt2_c_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma inv_sqrt2_c_sq : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (1 / 2 : ℂ) := by
  rw [sqrt2_c_sq]; norm_num

private lemma inv_sqrt2_c_sq' : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  rw [inv_pow, inv_sqrt2_c_sq]

private lemma inv_sqrt2_c_cube :
    ((Real.sqrt 2 : ℂ) ^ 3)⁻¹ = (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [pow_succ, mul_inv, inv_sqrt2_c_sq]

private lemma inv_sqrt2_c_pow6 : ((Real.sqrt 2 : ℂ) ^ 6)⁻¹ = (1 / 8 : ℂ) := by
  have h6 : (Real.sqrt 2 : ℂ) ^ 6 = 8 := by
    calc
      (Real.sqrt 2 : ℂ) ^ 6 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 3 := by ring
      _ = 2 ^ 3 := by rw [sqrt2_c_sq]
      _ = 8 := by norm_num
  rw [h6]; norm_num

/-- Explicit `(4 × 4)` real orthogonal matrix diagonalizing `flattenTensor sampleTensorTwo` whose
column `(1, 0)` has both nonzero symmetric and nonzero antisymmetric parts. -/
noncomputable def mixedOrthogonalTwo : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun ps L ↦
    if L = (0, 0) then
      if ps = (0, 1) ∨ ps = (1, 0) then (Real.sqrt 2)⁻¹ else 0
    else if L = (0, 1) then
      if ps = (0, 0) then (Real.sqrt 2)⁻¹
      else if ps = (1, 1) then -((Real.sqrt 2)⁻¹)
      else 0
    else if L = (1, 0) then
      if ps = (1, 0) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹
    else
      if ps = (0, 1) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹

/-- Definitional expansion of `mixedOrthogonalTwo`. -/
theorem mixedOrthogonalTwo_def :
    mixedOrthogonalTwo = Matrix.of fun ps L ↦
      if L = (0, 0) then
        if ps = (0, 1) ∨ ps = (1, 0) then (Real.sqrt 2)⁻¹ else 0
      else if L = (0, 1) then
        if ps = (0, 0) then (Real.sqrt 2)⁻¹
        else if ps = (1, 1) then -((Real.sqrt 2)⁻¹)
        else 0
      else if L = (1, 0) then
        if ps = (1, 0) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹
      else
        if ps = (0, 1) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹ := by
  rfl

/-- Entrywise evaluation of `mixedOrthogonalTwo`. -/
@[simp, grind =]
theorem mixedOrthogonalTwo_apply (ps L : Fin 2 × Fin 2) :
    mixedOrthogonalTwo ps L =
      if L = (0, 0) then
        if ps = (0, 1) ∨ ps = (1, 0) then (Real.sqrt 2)⁻¹ else 0
      else if L = (0, 1) then
        if ps = (0, 0) then (Real.sqrt 2)⁻¹
        else if ps = (1, 1) then -((Real.sqrt 2)⁻¹)
        else 0
      else if L = (1, 0) then
        if ps = (1, 0) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹
      else
        if ps = (0, 1) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹ := by
  rfl

/-- `mixedOrthogonalTwo` belongs to the real orthogonal group `O(4)`. -/
theorem mixedOrthogonalTwo_mem_orthogonalGroup :
    mixedOrthogonalTwo ∈ Matrix.orthogonalGroup (Fin 2 × Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num

/-- `mixedOrthogonalTwo` orthogonally diagonalizes `flattenTensor sampleTensorTwo` with
eigenvalues `1, 1, -1, -1` on `(0, 0), (0, 1), (1, 0), (1, 1)`. -/
theorem flattenTensor_sampleTensorTwo_eq_mixedOrthogonalTwo :
    flattenTensor sampleTensorTwo =
      mixedOrthogonalTwo *
        Matrix.diagonal (fun L : Fin 2 × Fin 2 ↦ if L.1 = 0 then (1 : ℝ) else (-1 : ℝ)) *
        mixedOrthogonalTwoᵀ := by
  ext ⟨p, s⟩ ⟨q, r⟩
  fin_cases p <;> fin_cases s <;> fin_cases q <;> fin_cases r <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num

/-- Column `(1, 0)` of `mixedOrthogonalTwo` has both nonzero symmetric part and nonzero
antisymmetric part, refuting disjointness of the symmetric and antisymmetric index sets. -/
theorem mixedOrthogonalTwo_not_disjoint_sym_skew :
    symPart (unflattenSlice mixedOrthogonalTwo (1, 0)) ≠ 0 ∧
      skewPart (unflattenSlice mixedOrthogonalTwo (1, 0)) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro h; have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; simp at h0
  · intro h; have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h; simp at h0

end MixedSliceDecomposition

section LiteralAnnihilationFailures

private lemma car_linear_anticomm {N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {c : Fin N → A} (hc : IsFermionicCAR c) (x y : Fin N → ℂ) :
    (∑ p : Fin N, x p • star (c p)) * (∑ q : Fin N, y q • c q) +
      (∑ q : Fin N, y q • c q) * (∑ p : Fin N, x p • star (c p)) =
      (∑ p : Fin N, x p * y p) • (1 : A) := by
  have h1 : (∑ p : Fin N, x p • star (c p)) * (∑ q : Fin N, y q • c q) =
      ∑ p : Fin N, ∑ q : Fin N, (x p * y q) • (star (c p) * c q) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul]
  have h2 : (∑ q : Fin N, y q • c q) * (∑ p : Fin N, x p • star (c p)) =
      ∑ p : Fin N, ∑ q : Fin N, (y q * x p) • (c q * star (c p)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul]
    exact Finset.sum_comm
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hterm : ∀ p : Fin N,
      ((∑ q : Fin N, (x p * y q) • (star (c p) * c q)) +
        ∑ q : Fin N, (y q * x p) • (c q * star (c p))) =
      (x p * y p) • (1 : A) := by
    intro p
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single p]
    · rw [mul_comm (y p) (x p), ← smul_add, hc.anticomm_cre_ann p p]; simp
    · intro q _ hqp
      rw [mul_comm (y q) (x p), ← smul_add, hc.anticomm_cre_ann p q]
      simp [Ne.symm hqp]
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_smul]

private lemma sum_smul_mul_sum_smul {ι : Type*} [Fintype ι] {A : Type*} [Ring A] [Algebra ℂ A]
    (lam : ι → ℂ) (op : ι → A) :
    (∑ a : ι, ∑ b : ι, (lam a * lam b) • (op a * op b)) =
      (∑ a : ι, lam a • op a) * ∑ b : ι, lam b • op b := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul]

private noncomputable def fockQuad {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : FockOp N :=
  ∑ p : Fin N, ∑ q : Fin N, M p q • (fockCreate N p * fockAnnihilate N q)

private lemma fockQuad_mul_eq (x y : Fin 2 → ℂ) :
    (∑ p : Fin 2, x p • star (fockAnnihilate 2 p)) * (∑ q : Fin 2, y q • fockAnnihilate 2 q) =
      fockQuad (Matrix.of fun p q ↦ x p * y q) := by
  simp_rw [fockQuad, star_fockAnnihilate, Finset.sum_mul, Finset.mul_sum,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Matrix.of_apply]

private lemma fockQuad_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    c • fockQuad M = fockQuad (c • M) := by
  simp only [fockQuad, Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul]

private lemma fockQuad_add (M K : Matrix (Fin 2) (Fin 2) ℂ) :
    fockQuad M + fockQuad K = fockQuad (M + K) := by
  simp only [fockQuad, ← Finset.sum_add_distrib, ← add_smul, Matrix.add_apply]

private noncomputable def ket2 (v : Fin 2 → ℂ) : Finset (Fin 2) → ℂ :=
  v 0 • singleParticleKet 2 0 + v 1 • singleParticleKet 2 1

private lemma fockQuad_mulVec_ket (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    fockQuad M *ᵥ ket2 v = ket2 (M *ᵥ v) := by
  have hsingle : ∀ s : Fin 2, fockQuad M *ᵥ singleParticleKet 2 s =
      ∑ p : Fin 2, M p s • singleParticleKet 2 p := by
    intro s
    simp only [fockQuad, Matrix.sum_mulVec, Matrix.smul_mulVec,
      fockCreate_mul_fockAnnihilate_mulVec_singleParticleKet]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single s]
    · simp
    · intro q _ hqs; simp [hqs]
    · simp
  rw [ket2, ket2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hsingle 0, hsingle 1]
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  module

private lemma fockOp_one_ne_zero : (0 : FockOp 2) ≠ 1 := by
  intro h; have h0 := congrArg (fun M : FockOp 2 ↦ M ∅ ∅) h; simp at h0

private lemma singleParticleKet_two_zero_ne_zero : singleParticleKet 2 0 ≠ 0 := by
  intro h; have h0 := congrFun h {0}; simp [singleParticleKet_def] at h0

/-- In the symmetric branch, the literal transposed formula `literalRotatedAnnihilateSym`
violates both the canonical anticommutation relation and quadratic-sum recovery on `FockOp 2`.
-/
theorem literalRotatedAnnihilateSym_fails_car_and_recovery :
    ∃ (U_S : Matrix (Fin 2) (Fin 2) ℂ) (S : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      U_S ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      S.IsSymm ∧
      S.map Complex.ofReal = U_S * Matrix.diagonal (fun a ↦ (d a : ℂ)) * U_Sᴴ ∧
      rotatedCreate (fockAnnihilate 2) U_S 0 *
        literalRotatedAnnihilateSym (fockAnnihilate 2) U_S 0 +
      literalRotatedAnnihilateSym (fockAnnihilate 2) U_S 0 *
        rotatedCreate (fockAnnihilate 2) U_S 0 ≠ 1 ∧
      (∑ a : Fin 2, (d a : ℂ) •
        (rotatedCreate (fockAnnihilate 2) U_S a *
          literalRotatedAnnihilateSym (fockAnnihilate 2) U_S a)) ≠
        ∑ p : Fin 2, ∑ s : Fin 2,
          (S p s : ℂ) • (fockCreate 2 p * fockAnnihilate 2 s) := by
  let invSqrt2 : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let U_S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -invSqrt2 else invSqrt2
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = j then (3 / 2 : ℝ) else -(1 / 2 : ℝ)
  let d : Fin 2 → ℝ := fun a ↦ if a = 0 then 1 else 2
  refine ⟨U_S, S, d, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_S, invSqrt2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [inv_sqrt2_c_sq]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, U_S, d, invSqrt2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [inv_sqrt2_c_sq] <;> norm_num
  · rw [rotatedCreate_def, literalRotatedAnnihilateSym_def,
      car_linear_anticomm (isFermionicCAR_fockAnnihilate 2)]
    have hcoeff : (∑ p : Fin 2, U_S p 0 * U_Sᴴ p 0) = 0 := by
      simp [U_S, invSqrt2, Fin.sum_univ_two]
    rw [hcoeff, zero_smul]
    exact fockOp_one_ne_zero
  · have hlhs :
        (∑ a : Fin 2, (d a : ℂ) •
          (rotatedCreate (fockAnnihilate 2) U_S a *
            literalRotatedAnnihilateSym (fockAnnihilate 2) U_S a)) =
          fockQuad (Matrix.of fun p s ↦ ∑ a : Fin 2, (d a : ℂ) * (U_S p a * U_Sᴴ s a)) := by
      simp only [rotatedCreate_def, literalRotatedAnnihilateSym_def, fockQuad_mul_eq,
        fockQuad_smul]
      rw [Fin.sum_univ_two, fockQuad_add]
      congr 1; ext p s; simp [Fin.sum_univ_two]
    intro heq
    have hmat := sum_smul_fockCreate_mul_fockAnnihilate_inj 2 (hlhs.symm.trans heq)
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmat
    simp [U_S, S, d, invSqrt2, Fin.sum_univ_two] at h00
    ring_nf at h00
    simp [inv_sqrt2_c_sq] at h00
    norm_num at h00

/-- In the antisymmetric branch, the literal formula `literalRotatedAnnihilateSkew` fails the
adjoint identity, fails CAR anticommutation, and makes the literal pairwise sum disagree with
`normalOrderedTwoBodyOp` on `FockOp 2` when applied to `singleParticleKet 2 0`. -/
theorem literalRotatedAnnihilateSkew_fails_adjoint_car_and_nm10 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (U_A : Matrix (Fin 2) (Fin 2) ℂ) (d_A : Fin 2 → ℂ),
      Aᵀ = -A ∧
      U_A ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      A.map Complex.ofReal = U_A * Matrix.diagonal d_A * U_Aᴴ ∧
      star (literalRotatedAnnihilateSkew (fockAnnihilate 2) U_A 0) ≠
        rotatedCreate (fockAnnihilate 2) U_A 0 ∧
      rotatedCreate (fockAnnihilate 2) U_A 0 *
        literalRotatedAnnihilateSkew (fockAnnihilate 2) U_A 0 +
      literalRotatedAnnihilateSkew (fockAnnihilate 2) U_A 0 *
        rotatedCreate (fockAnnihilate 2) U_A 0 ≠ 1 ∧
      ∃ (O_pure : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
        (σ : Fin 2 × Fin 2 → ℝ)
        (U : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
        (lam : Fin 2 × Fin 2 → Fin 2 → ℂ),
        O_pure ∈ Matrix.orthogonalGroup (Fin 2 × Fin 2) ℝ ∧
        flattenTensor sampleTensorTwo = O_pure * Matrix.diagonal σ * O_pureᵀ ∧
        U (1, 1) = U_A ∧
        (∀ L ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)),
          skewPart (unflattenSlice O_pure L) = 0 ∧
          symPart (unflattenSlice O_pure L) ≠ 0 ∧
          U L ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
          (∀ a, (lam L a).im = 0) ∧
          (symPart (unflattenSlice O_pure L)).map Complex.ofReal =
            U L * Matrix.diagonal (lam L) * (U L)ᴴ) ∧
        (∀ L ∈ ({(1, 1)} : Finset (Fin 2 × Fin 2)),
          symPart (unflattenSlice O_pure L) = 0 ∧
          skewPart (unflattenSlice O_pure L) ≠ 0 ∧
          U L ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
          (∀ a, (lam L a).re = 0) ∧
          (skewPart (unflattenSlice O_pure L)).map Complex.ofReal =
            U L * Matrix.diagonal (lam L) * (U L)ᴴ) ∧
        let litNumSym (L : Fin 2 × Fin 2) (a : Fin 2) : FockOp 2 :=
          rotatedCreate (fockAnnihilate 2) (U L) a *
            literalRotatedAnnihilateSym (fockAnnihilate 2) (U L) a
        let litNumSkew (L : Fin 2 × Fin 2) (a : Fin 2) : FockOp 2 :=
          rotatedCreate (fockAnnihilate 2) (U L) a *
            literalRotatedAnnihilateSkew (fockAnnihilate 2) (U L) a
        let litSum : FockOp 2 :=
          (∑ L ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)),
            (1 / 2 : ℂ) • ((σ L : ℂ) • ∑ a : Fin 2, ∑ b : Fin 2,
              (lam L a * lam L b) • (litNumSym L a * litNumSym L b))) +
          (∑ L ∈ ({(1, 1)} : Finset (Fin 2 × Fin 2)),
            (1 / 2 : ℂ) • ((σ L : ℂ) • ∑ a : Fin 2, ∑ b : Fin 2,
              (lam L a * lam L b) • (litNumSkew L a * litNumSkew L b)))
        litSum *ᵥ singleParticleKet 2 0 = 0 ∧
        normalOrderedTwoBodyOp (fockAnnihilate 2)
          (fun p q r s ↦ (sampleTensorTwo p q r s : ℂ)) *ᵥ singleParticleKet 2 0 =
          (1 / 2 : ℂ) • singleParticleKet 2 0 ∧
        litSum ≠ normalOrderedTwoBodyOp (fockAnnihilate 2)
          (fun p q r s ↦ (sampleTensorTwo p q r s : ℂ)) := by
  let invSqrt2R : ℝ := (Real.sqrt 2)⁻¹
  let invSqrt2 : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let U_A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 then invSqrt2
    else if j = 0 then invSqrt2 * Complex.I
    else -(invSqrt2 * Complex.I)
  let d_A : Fin 2 → ℂ := fun a ↦ if a = 0 then Complex.I else -Complex.I
  have hUA_mem : U_A ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_A, invSqrt2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [inv_sqrt2_c_sq, Complex.I_sq]
  refine ⟨A, U_A, d_A, ?_, hUA_mem, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, U_A, d_A, invSqrt2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [inv_sqrt2_c_sq, Complex.I_sq]
  · intro hadj
    have hmul := congrArg (fun X : FockOp 2 ↦
      (X * fockAnnihilate 2 1) *ᵥ singleParticleKet 2 1) hadj
    have hstar : star (literalRotatedAnnihilateSkew (fockAnnihilate 2) U_A 0) =
        invSqrt2 • fockCreate 2 0 + (-(invSqrt2 * Complex.I)) • fockCreate 2 1 := by
      simp [literalRotatedAnnihilateSkew_def, star_smul, star_fockAnnihilate,
        Fin.sum_univ_two, U_A, invSqrt2]
    have hcre : rotatedCreate (fockAnnihilate 2) U_A 0 =
        invSqrt2 • fockCreate 2 0 + (invSqrt2 * Complex.I) • fockCreate 2 1 := by
      simp [rotatedCreate_def, star_fockAnnihilate, Fin.sum_univ_two, U_A, invSqrt2]
    rw [hstar, hcre] at hmul
    have hev := congrFun hmul {1}
    simp only [add_mul, smul_mul_assoc, Matrix.add_mulVec, Matrix.smul_mulVec,
      fockCreate_mul_fockAnnihilate_mulVec_singleParticleKet] at hev
    have hev' : -(invSqrt2 * Complex.I) = invSqrt2 * Complex.I := by
      simpa [singleParticleKet_def, Pi.single_apply] using hev
    have hsq := congrArg (fun z : ℂ ↦ z * (invSqrt2 * Complex.I)) hev'
    ring_nf at hsq
    simp only [invSqrt2, inv_sqrt2_c_sq', Complex.I_sq] at hsq
    norm_num at hsq
  · rw [rotatedCreate_def, literalRotatedAnnihilateSkew_def,
      car_linear_anticomm (isFermionicCAR_fockAnnihilate 2)]
    have hcoeff : (∑ p : Fin 2, U_A p 0 * U_A p 0) = 0 := by
      simp [Fin.sum_univ_two, U_A]; ring_nf; rw [Complex.I_sq]; ring
    rw [hcoeff, zero_smul]
    exact fockOp_one_ne_zero
  · let O_pure : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Matrix.of fun ps L ↦
      if L = (0, 0) then
        if ps = (0, 1) ∨ ps = (1, 0) then invSqrt2R else 0
      else if L = (0, 1) then
        if ps = (0, 0) then invSqrt2R else if ps = (1, 1) then -invSqrt2R else 0
      else if L = (1, 0) then
        if ps = (0, 0) ∨ ps = (1, 1) then invSqrt2R else 0
      else
        if ps = (0, 1) then invSqrt2R else if ps = (1, 0) then -invSqrt2R else 0
    let σ : Fin 2 × Fin 2 → ℝ := fun L ↦ if L.1 = 0 then 1 else -1
    let U00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if i = 1 ∧ j = 1 then -invSqrt2 else invSqrt2
    let U : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun L ↦
      if L = (0, 0) then U00 else if L = (1, 1) then U_A else 1
    let lam : Fin 2 × Fin 2 → Fin 2 → ℂ := fun L a ↦
      if L = (0, 0) then (if a = 0 then invSqrt2 else -invSqrt2)
      else if L = (0, 1) then (if a = 0 then invSqrt2 else -invSqrt2)
      else if L = (1, 0) then invSqrt2
      else invSqrt2 * d_A a
    have hU00_mem : U00 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U00, invSqrt2, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> simp [inv_sqrt2_c_sq]
    refine ⟨O_pure, σ, U, lam, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff']
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp [O_pure, invSqrt2R, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
        ring_nf <;> norm_num
    · ext ⟨p, s⟩ ⟨q, r⟩
      fin_cases p <;> fin_cases s <;> fin_cases q <;> fin_cases r <;>
        simp [O_pure, invSqrt2R, σ, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
        ring_nf <;> norm_num
    · simp [U]
    · intro L hL
      fin_cases hL
      · refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [O_pure], ?_,
          by simpa [U] using hU00_mem, fun a ↦ by fin_cases a <;> simp [lam, invSqrt2], ?_⟩
        · intro h0
          have h01 := congrArg (fun M : Matrix _ _ ℝ ↦ M 0 1) h0
          simp [O_pure, invSqrt2R] at h01
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [O_pure, invSqrt2R, U, U00, lam, invSqrt2, Matrix.mul_apply,
              Fin.sum_univ_two] <;> ring_nf <;> simp [inv_sqrt2_c_cube] <;> ring
      · refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [O_pure], ?_,
          by simp [U], fun a ↦ by fin_cases a <;> simp [lam, invSqrt2], ?_⟩
        · intro h0
          have h00 := congrArg (fun M : Matrix _ _ ℝ ↦ M 0 0) h0
          simp [O_pure, invSqrt2R] at h00
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [O_pure, invSqrt2R, U, lam, invSqrt2, Matrix.mul_apply,
              Fin.sum_univ_two] <;> ring
      · refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [O_pure], ?_,
          by simp [U], fun a ↦ by fin_cases a <;> simp [lam, invSqrt2], ?_⟩
        · intro h0
          have h00 := congrArg (fun M : Matrix _ _ ℝ ↦ M 0 0) h0
          simp [O_pure, invSqrt2R] at h00
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [O_pure, invSqrt2R, U, lam, invSqrt2, Matrix.mul_apply,
              Fin.sum_univ_two] <;> ring
    · intro L hL
      rw [Finset.mem_singleton] at hL; subst hL
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [O_pure], ?_,
        by simpa [U] using hUA_mem, fun a ↦ by fin_cases a <;> simp [lam, d_A, invSqrt2], ?_⟩
      · intro h0
        have h01 := congrArg (fun M : Matrix _ _ ℝ ↦ M 0 1) h0
        simp [O_pure, invSqrt2R] at h01
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [O_pure, invSqrt2R, U, U_A, lam, d_A, invSqrt2, Matrix.mul_apply,
            Fin.sum_univ_two] <;> ring_nf <;> simp [inv_sqrt2_c_cube, Complex.I_sq] <;> ring
    · dsimp only
      set litNumSym : Fin 2 × Fin 2 → Fin 2 → FockOp 2 := fun L a ↦
        rotatedCreate (fockAnnihilate 2) (U L) a *
          literalRotatedAnnihilateSym (fockAnnihilate 2) (U L) a
      set litNumSkew : Fin 2 × Fin 2 → Fin 2 → FockOp 2 := fun L a ↦
        rotatedCreate (fockAnnihilate 2) (U L) a *
          literalRotatedAnnihilateSkew (fockAnnihilate 2) (U L) a
      have hket0 : singleParticleKet 2 0 = ket2 (fun i ↦ if i = 0 then 1 else 0) := by simp [ket2]
      have hquadSym : ∀ L, (∑ a : Fin 2, lam L a • litNumSym L a) =
          fockQuad (Matrix.of fun p s ↦ ∑ a : Fin 2, lam L a * (U L p a * (U L)ᴴ s a)) := by
        intro L
        simp only [litNumSym, rotatedCreate_def, literalRotatedAnnihilateSym_def, fockQuad_mul_eq,
          fockQuad_smul]
        rw [Fin.sum_univ_two, fockQuad_add]; congr 1; ext p s; simp [Fin.sum_univ_two]
      have hquadSkew : ∀ L, (∑ a : Fin 2, lam L a • litNumSkew L a) =
          fockQuad (Matrix.of fun p s ↦ ∑ a : Fin 2, lam L a * (U L p a * U L s a)) := by
        intro L
        simp only [litNumSkew, rotatedCreate_def, literalRotatedAnnihilateSkew_def,
          fockQuad_mul_eq, fockQuad_smul]
        rw [Fin.sum_univ_two, fockQuad_add]; congr 1; ext p s; simp [Fin.sum_univ_two]
      have hsym_act : ∀ L ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)),
          ((1 / 2 : ℂ) • ((σ L : ℂ) • ∑ a : Fin 2, ∑ b : Fin 2,
            (lam L a * lam L b) • (litNumSym L a * litNumSym L b))) *ᵥ singleParticleKet 2 0 =
          ((1 / 4 : ℂ) * (σ L : ℂ)) • singleParticleKet 2 0 := by
        intro L hL
        rw [smul_smul, Matrix.smul_mulVec, sum_smul_mul_sum_smul (lam L) (litNumSym L),
          hquadSym, ← Matrix.mulVec_mulVec, hket0, fockQuad_mulVec_ket, fockQuad_mulVec_ket]
        have hv : (Matrix.of fun p s ↦ ∑ a : Fin 2, lam L a * (U L p a * (U L)ᴴ s a)) *ᵥ
            ((Matrix.of fun p s ↦ ∑ a : Fin 2, lam L a * (U L p a * (U L)ᴴ s a)) *ᵥ
              fun i ↦ if i = 0 then (1 : ℂ) else 0) =
            fun i ↦ if i = 0 then (1 / 2 : ℂ) else 0 := by
          fin_cases hL <;> ext i <;> fin_cases i <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, U, U00, lam, invSqrt2] <;>
            ring_nf <;> simp [inv_sqrt2_c_sq, inv_sqrt2_c_pow6]; norm_num
        rw [hv]
        simp only [ket2, ite_true, one_ne_zero, ite_false, zero_smul, add_zero, smul_smul]
        congr 1; ring
      have h11 :
          ((1 / 2 : ℂ) • ((σ (1, 1) : ℂ) • ∑ a : Fin 2, ∑ b : Fin 2,
            (lam (1, 1) a * lam (1, 1) b) • (litNumSkew (1, 1) a * litNumSkew (1, 1) b))) *ᵥ
            singleParticleKet 2 0 = -(1 / 4 : ℂ) • singleParticleKet 2 0 := by
        rw [smul_smul, Matrix.smul_mulVec,
          sum_smul_mul_sum_smul (lam (1, 1)) (litNumSkew (1, 1)), hquadSkew,
          ← Matrix.mulVec_mulVec, hket0, fockQuad_mulVec_ket, fockQuad_mulVec_ket]
        have hv : (Matrix.of fun p s ↦
              ∑ a : Fin 2, lam (1, 1) a * (U (1, 1) p a * U (1, 1) s a)) *ᵥ
            ((Matrix.of fun p s ↦
              ∑ a : Fin 2, lam (1, 1) a * (U (1, 1) p a * U (1, 1) s a)) *ᵥ
              fun i ↦ if i = 0 then (1 : ℂ) else 0) =
            fun i ↦ if i = 0 then (1 / 2 : ℂ) else 0 := by
          ext i; fin_cases i <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, U, U_A, lam, d_A, invSqrt2];
            ring_nf; simp [inv_sqrt2_c_pow6]; norm_num
        rw [hv]; simp [ket2, σ, smul_smul]; norm_num
      have hlit :
          ((∑ L ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)),
              (1 / 2 : ℂ) • ((σ L : ℂ) • ∑ a : Fin 2, ∑ b : Fin 2,
                (lam L a * lam L b) • (litNumSym L a * litNumSym L b))) +
            (∑ L ∈ ({(1, 1)} : Finset (Fin 2 × Fin 2)),
              (1 / 2 : ℂ) • ((σ L : ℂ) • ∑ a : Fin 2, ∑ b : Fin 2,
                (lam L a * lam L b) • (litNumSkew L a * litNumSkew L b)))) *ᵥ
            singleParticleKet 2 0 = 0 := by
        rw [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec,
          Finset.sum_congr rfl hsym_act, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton, h11]
        simp [σ]
      have hno : normalOrderedTwoBodyOp (fockAnnihilate 2)
          (fun p q r s ↦ (sampleTensorTwo p q r s : ℂ)) *ᵥ singleParticleKet 2 0 =
          (1 / 2 : ℂ) • singleParticleKet 2 0 := by
        rw [normalOrderedTwoBodyOp_def, Matrix.smul_mulVec]
        simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
        have hact : ∀ p q r s : Fin 2,
            ((star (fockAnnihilate 2 p) * fockAnnihilate 2 s *
              star (fockAnnihilate 2 q) * fockAnnihilate 2 r) *ᵥ singleParticleKet 2 0) =
            if r = 0 ∧ s = q then singleParticleKet 2 p else 0 := by
          intro p q r s
          rw [star_fockAnnihilate, star_fockAnnihilate,
            mul_assoc (fockCreate 2 p * fockAnnihilate 2 s), ← Matrix.mulVec_mulVec,
            fockCreate_mul_fockAnnihilate_mulVec_singleParticleKet]
          by_cases hr : r = 0
          · subst hr; simp [fockCreate_mul_fockAnnihilate_mulVec_singleParticleKet]
          · simp [hr]
        simp [hact, Fin.sum_univ_two, sampleTensorTwo_apply]
      refine ⟨hlit, hno, ?_⟩
      intro heq
      have hmv := congrArg (fun M : FockOp 2 ↦ M *ᵥ singleParticleKet 2 0) heq
      rw [hlit, hno] at hmv
      have hne0 : (1 / 2 : ℂ) • singleParticleKet 2 0 ≠ 0 := fun hz ↦
        (smul_eq_zero.mp hz).elim (by norm_num) singleParticleKet_two_zero_ne_zero
      exact hne0 hmv.symm

end LiteralAnnihilationFailures

end Papers.arxiv_2109_09404
