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
public import Papers.arxiv_2109_09404.SpectralDecomposition
import Papers.arxiv_2109_09404.SymmetryAndNormalOrder
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Rank Decomposition for Complex Fermionic Hamiltonians

This module formalizes the main complex-basis low-rank decomposition theorems for second-quantized
fermionic Hamiltonians from Michael P. Kaicher's *Low-rank decomposition for quantum simulations
with complex basis functions* (`arXiv:2109.09404v1`), together with fixed-mode CAR preservation,
cross-rotation non-commutativity, squared normal-operator factorization, and the positive
semidefinite real-basis specialization. All results are proved using only the standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2109_09404.isFermionicCAR_rotatedAnnihilate`,
  `Papers.arxiv_2109_09404.isSelfAdjoint_rotatedNumberOp`,
  `Papers.arxiv_2109_09404.rotatedNumberOp_mul_self`, and
  `Papers.arxiv_2109_09404.commute_rotatedNumberOp`: fixed-`L` CAR preservation and rotated
  number-operator identities for the repaired adjoint rotation.
- `Papers.arxiv_2109_09404.cross_rotation_car_fails_and_lowRankTerm_not_commute`: concrete
  `FockOp 2` witness showing that cross-`L` anticommutation fails and low-rank terms
  $\hat V^{(L)}$ with distinct unitaries need not commute.
- `Papers.arxiv_2109_09404.sum_quadratic_eq_sum_rotatedNumberOp`: quadratic diagonalization
  identity turning $\sum_{p,s} M_{p,s} \hat c_p^\dagger \hat c_s$ into rotated number operators.
- `Papers.arxiv_2109_09404.normalOrderedTwoBodyOp_eq_lowRankInteractionSum`,
  `Papers.arxiv_2109_09404.exists_complex_lowRank_interaction_decomposition`, and
  `Papers.arxiv_2109_09404.hamiltonian_eq_lowRank`: the main low-rank decomposition theorems.
- `Papers.arxiv_2109_09404.lowRankTerm_eq_sq_isStarNormal`,
  `Papers.arxiv_2109_09404.exists_motta_real_lowRank_of_posSemidef`, and
  `Papers.arxiv_2109_09404.motta_real_lowRank_nonvacuous`: squared normal-operator
  factorization and the non-vacuous positive semidefinite real-basis specialization.

## Source correspondence

- `kaicher_JMP_submission_1.tex` (`arXiv:2109.09404v1`):
  - Repaired Eqs. `\eqref{p1066}`–`\eqref{p1067}`: `isFermionicCAR_rotatedAnnihilate`,
    `isSelfAdjoint_rotatedNumberOp`, `rotatedNumberOp_mul_self`, `commute_rotatedNumberOp`.
  - Lines 125 and 226: `cross_rotation_car_fails_and_lowRankTerm_not_commute`.
  - Eqs. `\eqref{p1089}`–`\eqref{p1090}` and `\eqref{nm10}`:
    `sum_quadratic_eq_sum_rotatedNumberOp`, `normalOrderedTwoBodyOp_eq_lowRankInteractionSum`,
    `exists_complex_lowRank_interaction_decomposition`.
  - Eqs. `\eqref{mn1}`, `\eqref{nm4}`, and `\eqref{nm10}`: `hamiltonian_eq_lowRank`.
  - Section `\ref{sum}` (line 237) and Section `\ref{motta}` (`\eqref{nm4}`):
    `lowRankTerm_eq_sq_isStarNormal`, `exists_motta_real_lowRank_of_posSemidef`,
    `motta_real_lowRank_nonvacuous`.
-/

public section

namespace Papers.arxiv_2109_09404

open scoped BigOperators Matrix

section RotatedCAR

private lemma car_linear_ann_anticomm {N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {c : Fin N → A} (hc : IsFermionicCAR c) (x y : Fin N → ℂ) :
    (∑ p : Fin N, x p • c p) * (∑ q : Fin N, y q • c q) +
      (∑ q : Fin N, y q • c q) * (∑ p : Fin N, x p • c p) = 0 := by
  have h1 : (∑ p : Fin N, x p • c p) * (∑ q : Fin N, y q • c q) =
      ∑ p : Fin N, ∑ q : Fin N, (x p * y q) • (c p * c q) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul]
  have h2 : (∑ q : Fin N, y q • c q) * (∑ p : Fin N, x p • c p) =
      ∑ p : Fin N, ∑ q : Fin N, (x p * y q) • (c q * c p) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_comm (y q) (x p)]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [← smul_add, hc.anticomm_ann p q, smul_zero]

private lemma car_linear_cre_ann_anticomm {N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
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

/-- For a fixed unitary matrix `U`, the repaired rotated annihilation operators
`rotatedAnnihilate c (U : Matrix (Fin N) (Fin N) ℂ)` satisfy the canonical fermionic
anticommutation relations. -/
theorem isFermionicCAR_rotatedAnnihilate {N : ℕ} {A : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] [StarModule ℂ A] {c : Fin N → A} (hc : IsFermionicCAR c)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    IsFermionicCAR (rotatedAnnihilate c (U : Matrix (Fin N) (Fin N) ℂ)) := by
  refine isFermionicCAR_of_ann_cre_ann ?_ ?_
  · intro a b
    simp only [rotatedAnnihilate_def]
    exact car_linear_ann_anticomm hc _ _
  · intro a b
    rw [star_rotatedAnnihilate, rotatedCreate_def, rotatedAnnihilate_def,
      car_linear_cre_ann_anticomm hc]
    have hunit : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp U.2
    have hcoeff :
        (∑ p : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) p a *
          star ((U : Matrix (Fin N) (Fin N) ℂ) p b)) =
        if a = b then (1 : ℂ) else 0 := by
      have hba := congrFun (congrFun hunit b) a
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hba
      calc
        (∑ p : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) p a *
            star ((U : Matrix (Fin N) (Fin N) ℂ) p b))
            = ∑ p : Fin N, star ((U : Matrix (Fin N) (Fin N) ℂ) p b) *
                (U : Matrix (Fin N) (Fin N) ℂ) p a := by
                refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
        _ = if b = a then 1 else 0 := hba
        _ = if a = b then 1 else 0 := by simp only [eq_comm]
    rw [hcoeff]
    split_ifs <;> simp

/-- Every rotated number operator `rotatedNumberOp c U a` is self-adjoint. -/
theorem isSelfAdjoint_rotatedNumberOp {N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (c : Fin N → A) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) :
    IsSelfAdjoint (rotatedNumberOp c U a) := by
  rw [rotatedNumberOp_def]
  exact isSelfAdjoint_numberOp _

/-- For a fixed unitary matrix `U`, every rotated number operator is idempotent. -/
theorem rotatedNumberOp_mul_self {N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {c : Fin N → A} (hc : IsFermionicCAR c)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (a : Fin N) :
    rotatedNumberOp c (U : Matrix (Fin N) (Fin N) ℂ) a *
      rotatedNumberOp c (U : Matrix (Fin N) (Fin N) ℂ) a =
      rotatedNumberOp c (U : Matrix (Fin N) (Fin N) ℂ) a := by
  rw [rotatedNumberOp_def]
  exact (isFermionicCAR_rotatedAnnihilate hc U).numberOp_mul_self a

/-- For a fixed unitary matrix `U`, any two rotated number operators commute. -/
theorem commute_rotatedNumberOp {N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {c : Fin N → A} (hc : IsFermionicCAR c)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (a b : Fin N) :
    Commute (rotatedNumberOp c (U : Matrix (Fin N) (Fin N) ℂ) a)
      (rotatedNumberOp c (U : Matrix (Fin N) (Fin N) ℂ) b) := by
  rw [rotatedNumberOp_def, rotatedNumberOp_def]
  exact (isFermionicCAR_rotatedAnnihilate hc U).commute_numberOp a b

end RotatedCAR

section CrossRotationFailure

private lemma sqrt2_c_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt2_c_sq : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (1 / 2 : ℂ) := by
  rw [sqrt2_c_sq]
  norm_num

private lemma inv_sqrt2_c_sq' : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  rw [inv_pow, inv_sqrt2_c_sq]

/-- On `FockOp 2`, rotated creation and annihilation operators from distinct unitary bases
need not satisfy the mixed CAR anticommutation relation, and the corresponding low-rank terms
need not commute. -/
theorem cross_rotation_car_fails_and_lowRankTerm_not_commute :
    ∃ (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ),
      rotatedCreate (fockAnnihilate 2) (U₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 *
        rotatedAnnihilate (fockAnnihilate 2) (U₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 +
      rotatedAnnihilate (fockAnnihilate 2) (U₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 *
        rotatedCreate (fockAnnihilate 2) (U₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 ≠ 1 ∧
      ¬ Commute
        (lowRankTerm (fockAnnihilate 2) 1 (U₁ : Matrix (Fin 2) (Fin 2) ℂ)
          (fun i ↦ if i = 0 then 1 else 0))
        (lowRankTerm (fockAnnihilate 2) 1 (U₂ : Matrix (Fin 2) (Fin 2) ℂ)
          (fun i ↦ if i = 0 then 1 else 0)) := by
  let invSqrt2 : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let H₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then -invSqrt2 else invSqrt2
  have hH₀ : H₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H₀, invSqrt2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [inv_sqrt2_c_sq]
  let U₁ : Matrix.unitaryGroup (Fin 2) ℂ := 1
  let U₂ : Matrix.unitaryGroup (Fin 2) ℂ := ⟨H₀, hH₀⟩
  refine ⟨U₁, U₂, ?_, ?_⟩
  · have hanticomm :
        rotatedCreate (fockAnnihilate 2) (U₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 *
          rotatedAnnihilate (fockAnnihilate 2) (U₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 +
        rotatedAnnihilate (fockAnnihilate 2) (U₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 *
          rotatedCreate (fockAnnihilate 2) (U₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 =
          invSqrt2 • (1 : FockOp 2) := by
      rw [rotatedCreate_def, rotatedAnnihilate_def,
        car_linear_cre_ann_anticomm (isFermionicCAR_fockAnnihilate 2)]
      congr 1
      simp [U₁, U₂, H₀, invSqrt2, Fin.sum_univ_two]
    intro heq
    rw [hanticomm] at heq
    have h00 := congrArg (fun M : FockOp 2 ↦ M ∅ ∅) heq
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    have hsq := congrArg (fun z : ℂ ↦ z ^ 2) h00
    simp only [invSqrt2, inv_sqrt2_c_sq', one_pow] at hsq
    norm_num at hsq
  · let lam : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
    let V₁ : FockOp 2 := lowRankTerm (fockAnnihilate 2) 1 (U₁ : Matrix (Fin 2) (Fin 2) ℂ) lam
    let V₂ : FockOp 2 := lowRankTerm (fockAnnihilate 2) 1 (U₂ : Matrix (Fin 2) (Fin 2) ℂ) lam
    have hV_simp : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ),
        lowRankTerm (fockAnnihilate 2) 1 (U : Matrix (Fin 2) (Fin 2) ℂ) lam =
          (1 / 2 : ℂ) • rotatedNumberOp (fockAnnihilate 2) (U : Matrix (Fin 2) (Fin 2) ℂ) 0 := by
      intro U
      rw [lowRankTerm_def, Complex.ofReal_one, one_smul]
      simp [lam, rotatedNumberOp_mul_self (isFermionicCAR_fockAnnihilate 2) U]
    have hV₁_eq : V₁ = (1 / 2 : ℂ) • (fockCreate 2 0 * fockAnnihilate 2 0) := by
      rw [show V₁ = (1 / 2 : ℂ) • rotatedNumberOp (fockAnnihilate 2)
        (U₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 from hV_simp U₁]
      rw [rotatedNumberOp_eq_mul, rotatedCreate_def, rotatedAnnihilate_def]
      simp [U₁, Fin.sum_univ_two, star_fockAnnihilate]
    have hV₂_eq : V₂ = (1 / 4 : ℂ) •
        (fockCreate 2 0 * fockAnnihilate 2 0 + fockCreate 2 0 * fockAnnihilate 2 1 +
          fockCreate 2 1 * fockAnnihilate 2 0 + fockCreate 2 1 * fockAnnihilate 2 1) := by
      rw [show V₂ = (1 / 2 : ℂ) • rotatedNumberOp (fockAnnihilate 2)
        (U₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 from hV_simp U₂]
      rw [rotatedNumberOp_eq_mul, rotatedCreate_def, rotatedAnnihilate_def]
      have hcre :
          (∑ p : Fin 2, (U₂ : Matrix (Fin 2) (Fin 2) ℂ) p 0 • star (fockAnnihilate 2 p)) =
            invSqrt2 • (fockCreate 2 0 + fockCreate 2 1) := by
        simp [U₂, H₀, invSqrt2, Fin.sum_univ_two, star_fockAnnihilate, smul_add]
      have hann :
          (∑ p : Fin 2, star ((U₂ : Matrix (Fin 2) (Fin 2) ℂ) p 0) • fockAnnihilate 2 p) =
            invSqrt2 • (fockAnnihilate 2 0 + fockAnnihilate 2 1) := by
        simp [U₂, H₀, invSqrt2, Fin.sum_univ_two, smul_add]
      rw [hcre, hann, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul,
        mul_assoc (1 / 2 : ℂ),
        show invSqrt2 * invSqrt2 = (1 / 2 : ℂ) by
          simpa [sq] using inv_sqrt2_c_sq']
      norm_num
      simp only [add_mul, mul_add, smul_add]
      abel
    have hV₁_0 : V₁ *ᵥ singleParticleKet 2 0 = (1 / 2 : ℂ) • singleParticleKet 2 0 := by
      rw [hV₁_eq, Matrix.smul_mulVec, fockCreate_mul_fockAnnihilate_mulVec_singleParticleKet]
      simp
    have hV₁_1 : V₁ *ᵥ singleParticleKet 2 1 = 0 := by
      rw [hV₁_eq, Matrix.smul_mulVec, fockCreate_mul_fockAnnihilate_mulVec_singleParticleKet]
      simp
    have hV₂_0 : V₂ *ᵥ singleParticleKet 2 0 =
        (1 / 4 : ℂ) • (singleParticleKet 2 0 + singleParticleKet 2 1) := by
      rw [hV₂_eq, Matrix.smul_mulVec]
      simp [Matrix.add_mulVec, fockCreate_mul_fockAnnihilate_mulVec_singleParticleKet]
    have h12 : (V₁ * V₂) *ᵥ singleParticleKet 2 0 = (1 / 8 : ℂ) • singleParticleKet 2 0 := by
      rw [← Matrix.mulVec_mulVec, hV₂_0, Matrix.mulVec_smul, Matrix.mulVec_add, hV₁_0, hV₁_1,
        add_zero, smul_smul]
      norm_num
    have h21 : (V₂ * V₁) *ᵥ singleParticleKet 2 0 =
        (1 / 8 : ℂ) • (singleParticleKet 2 0 + singleParticleKet 2 1) := by
      rw [← Matrix.mulVec_mulVec, hV₁_0, Matrix.mulVec_smul, hV₂_0, smul_smul]
      norm_num
    intro hcomm
    have hmul := hcomm.eq
    have hev := congrArg (fun M : FockOp 2 ↦ (M *ᵥ singleParticleKet 2 0) ({1} : Finset (Fin 2)))
      hmul
    rw [h12, h21] at hev
    simp [singleParticleKet_def] at hev

end CrossRotationFailure

section QuadraticBridge

/-- Quadratic operator diagonalization identity: if `M = U * Matrix.diagonal d * Uᴴ`, then
$\sum_{p,s} M_{p,s} \hat c_p^\dagger \hat c_s = \sum_a d_a \hat n_a^{(U)}$. -/
theorem sum_quadratic_eq_sum_rotatedNumberOp {N : ℕ} {A : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] [StarModule ℂ A] (c : Fin N → A)
    {M U : Matrix (Fin N) (Fin N) ℂ} {d : Fin N → ℂ}
    (hdiag : M = U * Matrix.diagonal d * Uᴴ) :
    (∑ p : Fin N, ∑ s : Fin N, M p s • (star (c p) * c s)) =
      ∑ a : Fin N, d a • rotatedNumberOp c U a := by
  have hM : ∀ p s : Fin N, M p s = ∑ a : Fin N, d a * (U p a * star (U s a)) := by
    intro p s
    have hps := congrFun (congrFun hdiag p) s
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hps
    rw [hps]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hRHS : (∑ a : Fin N, d a • rotatedNumberOp c U a) =
      ∑ a : Fin N, ∑ p : Fin N, ∑ s : Fin N,
        (d a * (U p a * star (U s a))) • (star (c p) * c s) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [rotatedNumberOp_eq_mul, rotatedCreate_def, rotatedAnnihilate_def,
      Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, mul_assoc]
  rw [hRHS]
  calc
    (∑ p : Fin N, ∑ s : Fin N, M p s • (star (c p) * c s))
        = ∑ p : Fin N, ∑ s : Fin N, ∑ a : Fin N,
            (d a * (U p a * star (U s a))) • (star (c p) * c s) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          rw [hM p s, Finset.sum_smul]
    _ = ∑ p : Fin N, ∑ a : Fin N, ∑ s : Fin N,
          (d a * (U p a * star (U s a))) • (star (c p) * c s) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
    _ = ∑ a : Fin N, ∑ p : Fin N, ∑ s : Fin N,
          (d a * (U p a * star (U s a))) • (star (c p) * c s) := Finset.sum_comm

end QuadraticBridge

section MainDecomposition

private lemma sum_smul_mul_sum_smul {ι : Type*} [Fintype ι] {A : Type*} [Ring A] [Algebra ℂ A]
    (lam : ι → ℂ) (op : ι → A) :
    (∑ a : ι, ∑ b : ι, (lam a * lam b) • (op a * op b)) =
      (∑ a : ι, lam a • op a) * ∑ b : ι, lam b • op b := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul]

/-- Given a pure-parity orthogonal diagonalization `(O, σ)` of `flattenTensor h` together with
unitary diagonalizations of the symmetric and antisymmetric slice parts, the normal-ordered
two-body operator splits into symmetric and antisymmetric low-rank interaction sums. -/
theorem normalOrderedTwoBodyOp_eq_lowRankInteractionSum {N : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (c : Fin N → A)
    {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    {O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} {σ : Fin N × Fin N → ℝ}
    {L_S L_A : Finset (Fin N × Fin N)}
    {U_S U_A : Fin N × Fin N → Matrix (Fin N) (Fin N) ℂ}
    {d_S d_A : Fin N × Fin N → Fin N → ℝ}
    (hdiag : flattenTensor h = O * Matrix.diagonal σ * Oᵀ)
    (hS : ∀ L ∈ L_S, skewPart (unflattenSlice O L) = 0)
    (hA : ∀ L ∈ L_A, symPart (unflattenSlice O L) = 0)
    (hdisj : Disjoint L_S L_A)
    (hunion : L_S ∪ L_A = Finset.univ)
    (hdiagS : ∀ L ∈ L_S,
      (symPart (unflattenSlice O L)).map Complex.ofReal =
        U_S L * Matrix.diagonal (fun a ↦ (d_S L a : ℂ)) * (U_S L)ᴴ)
    (hdiagA : ∀ L ∈ L_A,
      (skewPart (unflattenSlice O L)).map Complex.ofReal =
        U_A L * Matrix.diagonal (fun a ↦ -(Complex.I * (d_A L a : ℂ))) * (U_A L)ᴴ) :
    normalOrderedTwoBodyOp c (fun p q r s ↦ (h p q r s : ℂ)) =
      lowRankInteractionSum c σ L_S U_S (fun L a ↦ (d_S L a : ℂ)) +
        lowRankInteractionSum c σ L_A U_A (fun L a ↦ -(Complex.I * (d_A L a : ℂ))) := by
  rw [normalOrderedTwoBodyOp_eq_sym_add_skew c hdiag hS hA hdisj hunion,
    lowRankInteractionSum_def, lowRankInteractionSum_def]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hquad :
        (∑ p : Fin N, ∑ s : Fin N,
          (symPart (unflattenSlice O L) p s : ℂ) • (star (c p) * c s)) =
          ∑ a : Fin N, (d_S L a : ℂ) • rotatedNumberOp c (U_S L) a := by
      simpa only [Matrix.map_apply] using sum_quadratic_eq_sum_rotatedNumberOp c (hdiagS L hL)
    rw [lowRankTerm_def, hquad, ← sum_smul_mul_sum_smul (fun a ↦ (d_S L a : ℂ))]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hquad :
        (∑ p : Fin N, ∑ s : Fin N,
          (skewPart (unflattenSlice O L) p s : ℂ) • (star (c p) * c s)) =
          ∑ a : Fin N, -(Complex.I * (d_A L a : ℂ)) • rotatedNumberOp c (U_A L) a := by
      simpa only [Matrix.map_apply] using sum_quadratic_eq_sum_rotatedNumberOp c (hdiagA L hL)
    rw [lowRankTerm_def, hquad, ← sum_smul_mul_sum_smul (fun a ↦ -(Complex.I * (d_A L a : ℂ)))]

/-- Main complex-basis low-rank interaction decomposition: every eight-fold symmetric real
interaction tensor admits a disjoint partition `L_S`, `L_A` of `Fin N × Fin N`, real weights `σ`,
unitaries `U_S`, `U_A`, and real spectral weights `d_S`, `d_A` decomposing
`normalOrderedTwoBodyOp` into symmetric and antisymmetric low-rank terms. -/
theorem exists_complex_lowRank_interaction_decomposition {N : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (c : Fin N → A) {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : IsEightfoldSymmetric h) :
    ∃ (σ : Fin N × Fin N → ℝ) (L_S L_A : Finset (Fin N × Fin N))
      (U_S U_A : Fin N × Fin N → Matrix.unitaryGroup (Fin N) ℂ)
      (d_S d_A : Fin N × Fin N → Fin N → ℝ),
      Disjoint L_S L_A ∧
      L_S ∪ L_A = Finset.univ ∧
      normalOrderedTwoBodyOp c (fun p q r s ↦ (h p q r s : ℂ)) =
        lowRankInteractionSum c σ L_S
          (fun L ↦ (U_S L : Matrix (Fin N) (Fin N) ℂ)) (fun L a ↦ (d_S L a : ℂ)) +
        lowRankInteractionSum c σ L_A
          (fun L ↦ (U_A L : Matrix (Fin N) (Fin N) ℂ))
          (fun L a ↦ -(Complex.I * (d_A L a : ℂ))) := by
  classical
  obtain ⟨O, σ, hdiag, hpure, hdisj, hunion⟩ := exists_transposeAdapted_orthogonal_diag hh
  let O₀ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ := (O : Matrix _ _ ℝ)
  let L_S : Finset (Fin N × Fin N) :=
    @Finset.filter _ (fun L ↦ symPart (unflattenSlice O₀ L) ≠ 0)
      (Classical.decPred _) Finset.univ
  let L_A : Finset (Fin N × Fin N) :=
    @Finset.filter _ (fun L ↦ skewPart (unflattenSlice O₀ L) ≠ 0)
      (Classical.decPred _) Finset.univ
  have hS : ∀ L ∈ L_S, skewPart (unflattenSlice O₀ L) = 0 := by
    intro L hL
    have hne : symPart (unflattenSlice O₀ L) ≠ 0 :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hL).2
    exact (hpure L).resolve_right hne
  have hA : ∀ L ∈ L_A, symPart (unflattenSlice O₀ L) = 0 := by
    intro L hL
    have hne : skewPart (unflattenSlice O₀ L) ≠ 0 :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hL).2
    exact (hpure L).resolve_left hne
  have hexS : ∀ L : Fin N × Fin N,
      ∃ (UL : Matrix.unitaryGroup (Fin N) ℂ) (dL : Fin N → ℝ),
        (symPart (unflattenSlice O₀ L)).map Complex.ofReal =
          (UL : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun a ↦ (dL a : ℂ)) *
            (UL : Matrix (Fin N) (Fin N) ℂ)ᴴ :=
    fun L ↦ exists_unitary_diag_of_isSymm (symPart_isSymm (unflattenSlice O₀ L))
  have hexA : ∀ L : Fin N × Fin N,
      ∃ (UL : Matrix.unitaryGroup (Fin N) ℂ) (dL : Fin N → ℝ),
        (skewPart (unflattenSlice O₀ L)).map Complex.ofReal =
          (UL : Matrix (Fin N) (Fin N) ℂ) *
            Matrix.diagonal (fun a ↦ -(Complex.I * (dL a : ℂ))) *
            (UL : Matrix (Fin N) (Fin N) ℂ)ᴴ :=
    fun L ↦ exists_unitary_diag_of_skew (skewPart_transpose (unflattenSlice O₀ L))
  choose U_S hU_S using hexS
  choose d_S hdiagS using hU_S
  choose U_A hU_A using hexA
  choose d_A hdiagA using hU_A
  refine ⟨σ, L_S, L_A, U_S, U_A, d_S, d_A, hdisj, hunion, ?_⟩
  exact normalOrderedTwoBodyOp_eq_lowRankInteractionSum c hdiag hS hA hdisj hunion
    (fun L _ ↦ hdiagS L) (fun L _ ↦ hdiagA L)

/-- Full fermionic Hamiltonian low-rank decomposition for complex basis functions: combines normal
ordering of the two-body term with the symmetric/antisymmetric low-rank interaction sum. -/
theorem hamiltonian_eq_lowRank {N : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {c : Fin N → A} (hc : IsFermionicCAR c) (f : Fin N → Fin N → ℂ)
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h) :
    ∃ (σ : Fin N × Fin N → ℝ) (L_S L_A : Finset (Fin N × Fin N))
      (U_S U_A : Fin N × Fin N → Matrix.unitaryGroup (Fin N) ℂ)
      (d_S d_A : Fin N × Fin N → Fin N → ℝ),
      Disjoint L_S L_A ∧
      L_S ∪ L_A = Finset.univ ∧
      hamiltonian c f (fun p q r s ↦ (h p q r s : ℂ)) =
        oneBodyOp c f +
        oneBodyOp c (oneBodyCorrection fun p q r s ↦ (h p q r s : ℂ)) +
        lowRankInteractionSum c σ L_S
          (fun L ↦ (U_S L : Matrix (Fin N) (Fin N) ℂ)) (fun L a ↦ (d_S L a : ℂ)) +
        lowRankInteractionSum c σ L_A
          (fun L ↦ (U_A L : Matrix (Fin N) (Fin N) ℂ))
          (fun L a ↦ -(Complex.I * (d_A L a : ℂ))) := by
  obtain ⟨σ, L_S, L_A, U_S, U_A, d_S, d_A, hdisj, hunion, hno⟩ :=
    exists_complex_lowRank_interaction_decomposition c hh
  refine ⟨σ, L_S, L_A, U_S, U_A, d_S, d_A, hdisj, hunion, ?_⟩
  rw [hamiltonian_def, twoBodyOp_eq_normalOrdered_add_oneBody hc, hno]
  abel

end MainDecomposition

section NormalSquaresAndMottaRealBasis

/-- Every pure-parity low-rank interaction term `lowRankTerm c σL U lam` (with `lam` everywhere
real or everywhere purely imaginary) is the square `N_op * N_op` of a star-normal operator
`N_op : A`. -/
theorem lowRankTerm_eq_sq_isStarNormal {N : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (c : Fin N → A) (σL : ℝ) (U : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (hlam : (∀ a, (lam a).im = 0) ∨ (∀ a, (lam a).re = 0)) :
    ∃ N_op : A, IsStarNormal N_op ∧ lowRankTerm c σL U lam = N_op * N_op := by
  let S : A := ∑ a : Fin N, lam a • rotatedNumberOp c U a
  let α : ℂ := if 0 ≤ σL then (Real.sqrt (σL / 2) : ℂ) else
    Complex.I * (Real.sqrt ((-σL) / 2) : ℂ)
  let N_op : A := α • S
  have hα : α * α = (1 / 2 : ℂ) * (σL : ℂ) := by
    by_cases hnonneg : 0 ≤ σL
    · have hhalf : 0 ≤ σL / 2 := by linarith
      have hsq : Real.sqrt (σL / 2) * Real.sqrt (σL / 2) = σL / 2 :=
        Real.mul_self_sqrt hhalf
      simp only [α, hnonneg, ↓reduceIte]
      rw [← Complex.ofReal_mul, hsq, Complex.ofReal_div]
      norm_num
      ring
    · have hneg : σL < 0 := lt_of_not_ge hnonneg
      have hhalf : 0 ≤ (-σL) / 2 := by linarith
      have hsq : Real.sqrt ((-σL) / 2) * Real.sqrt ((-σL) / 2) = (-σL) / 2 :=
        Real.mul_self_sqrt hhalf
      simp only [α, hnonneg, ↓reduceIte]
      calc
        Complex.I * (Real.sqrt ((-σL) / 2) : ℂ) * (Complex.I * (Real.sqrt ((-σL) / 2) : ℂ))
            = (Complex.I * Complex.I) *
                ((Real.sqrt ((-σL) / 2) * Real.sqrt ((-σL) / 2) : ℝ) : ℂ) := by
                rw [Complex.ofReal_mul]; ring
        _ = (-1 : ℂ) * ((-σL) / 2 : ℂ) := by
              rw [Complex.I_mul_I, hsq, Complex.ofReal_div]
              norm_num
        _ = (1 / 2 : ℂ) * (σL : ℂ) := by ring
  have hstar_comm : Commute (star N_op) N_op := by
    rcases hlam with hre | him
    · have hS : star S = S := by
        simp only [S, star_sum, star_smul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hlam_star : star (lam a) = lam a := by
          apply Complex.ext <;> simp [hre a]
        rw [hlam_star, (isSelfAdjoint_rotatedNumberOp c U a).star_eq]
      rw [Commute, SemiconjBy]
      calc
        star N_op * N_op = (star α • S) * (α • S) := by simp [N_op, star_smul, hS]
        _ = (star α * α) • (S * S) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        _ = (α * star α) • (S * S) := by rw [mul_comm]
        _ = (α • S) * (star α • S) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        _ = N_op * star N_op := by simp [N_op, star_smul, hS]
    · have hS : star S = -S := by
        simp only [S, star_sum, star_smul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hlam_star : star (lam a) = -lam a := by
          apply Complex.ext <;> simp [him a]
        rw [hlam_star, (isSelfAdjoint_rotatedNumberOp c U a).star_eq, neg_smul]
      rw [Commute, SemiconjBy]
      calc
        star N_op * N_op = ((-star α) • S) * (α • S) := by
              simp [N_op, star_smul, hS, smul_neg, neg_smul]
        _ = (-star α * α) • (S * S) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        _ = (α * -star α) • (S * S) := by rw [mul_comm]
        _ = (α • S) * ((-star α) • S) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        _ = N_op * star N_op := by simp [N_op, star_smul, hS, smul_neg, neg_smul]
  refine ⟨N_op, ⟨hstar_comm⟩, ?_⟩
  rw [lowRankTerm_def, sum_smul_mul_sum_smul]
  calc
    (1 / 2 : ℂ) • ((σL : ℂ) • (S * S))
        = ((1 / 2 : ℂ) * (σL : ℂ)) • (S * S) := by rw [smul_smul]
    _ = (α * α) • (S * S) := by rw [hα]
    _ = (α • S) * (α • S) := by
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

/-- Real-basis positive semidefinite specialization: when `flattenTensor M` is positive
semidefinite and `M` satisfies the real-basis orbital symmetry `M p q r s = M s q r p`, every
eigenvalue `σ L` is non-negative, every nonzero-eigenvalue slice `unflattenSlice O L` is
symmetric, and `normalOrderedTwoBodyOp` decomposes purely with real weights `lam L a`. -/
theorem exists_motta_real_lowRank_of_posSemidef {N : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (c : Fin N → A) {M : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hpsd : (flattenTensor M).PosSemidef)
    (hreal : ∀ p q r s : Fin N, M p q r s = M s q r p) :
    ∃ (U : Fin N × Fin N → Matrix.unitaryGroup (Fin N) ℂ)
      (lam : Fin N × Fin N → Fin N → ℝ),
      normalOrderedTwoBodyOp c (fun p q r s ↦ (M p q r s : ℂ)) =
        (1 / 2 : ℂ) • ∑ L : Fin N × Fin N, ∑ a : Fin N, ∑ b : Fin N,
          ((lam L a * lam L b : ℝ) : ℂ) •
            (rotatedNumberOp c (U L : Matrix (Fin N) (Fin N) ℂ) a *
              rotatedNumberOp c (U L : Matrix (Fin N) (Fin N) ℂ) b) := by
  classical
  have hsymm : (flattenTensor M).IsSymm := Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
  obtain ⟨O, σ, hdiag⟩ := exists_orthogonal_diag_of_isSymm hsymm
  let O₀ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ := (O : Matrix _ _ ℝ)
  have hOtO : O₀ᵀ * O₀ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N × Fin N) ℝ).mp O.2
  have hmul : flattenTensor M * O₀ = O₀ * Matrix.diagonal σ := by
    calc
      flattenTensor M * O₀ = (O₀ * Matrix.diagonal σ * O₀ᵀ) * O₀ := by rw [hdiag]
      _ = O₀ * Matrix.diagonal σ * (O₀ᵀ * O₀) := by simp only [Matrix.mul_assoc]
      _ = O₀ * Matrix.diagonal σ := by rw [hOtO, Matrix.mul_one]
  have hσ_nonneg : ∀ L : Fin N × Fin N, 0 ≤ σ L := by
    intro L
    let v : Fin N × Fin N → ℝ := fun ps ↦ O₀ ps L
    have hMv : flattenTensor M *ᵥ v = σ L • v := by
      ext ps
      have hps := congrFun (congrFun hmul ps) L
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hps
      simp only [Matrix.mulVec, dotProduct, v, Pi.smul_apply, smul_eq_mul]
      rw [hps, mul_comm]
    have hdot : star v ⬝ᵥ (flattenTensor M *ᵥ v) = σ L := by
      rw [hMv]
      have hLL := congrFun (congrFun hOtO L) L
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hLL
      simp only [dotProduct, Pi.star_apply, star_trivial, Pi.smul_apply, smul_eq_mul, v]
      calc
        ∑ ps : Fin N × Fin N, O₀ ps L * (σ L * O₀ ps L)
            = σ L * ∑ ps : Fin N × Fin N, O₀ ps L * O₀ ps L := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ps _ ↦ ?_
                ring
        _ = σ L * 1 := by rw [hLL]
        _ = σ L := mul_one _
    have hnonneg := hpsd.dotProduct_mulVec_nonneg v
    rwa [hdot] at hnonneg
  have hslice_symm : ∀ L : Fin N × Fin N, σ L ≠ 0 → (unflattenSlice O₀ L).IsSymm := by
    intro L hσL
    ext s p
    have hps := congrFun (congrFun hmul (p, s)) L
    have hsp := congrFun (congrFun hmul (s, p)) L
    have hrow : (flattenTensor M * O₀) (p, s) L = (flattenTensor M * O₀) (s, p) L := by
      simp only [Matrix.mul_apply, flattenTensor_apply]
      refine Finset.sum_congr rfl fun qr _ ↦ ?_
      rw [hreal p qr.1 qr.2 s]
    have hmul_eq : σ L * O₀ (p, s) L = σ L * O₀ (s, p) L := by
      have h1 : (O₀ * Matrix.diagonal σ) (p, s) L = O₀ (p, s) L * σ L := by
        simp [Matrix.mul_apply, Matrix.diagonal_apply]
      have h2 : (O₀ * Matrix.diagonal σ) (s, p) L = O₀ (s, p) L * σ L := by
        simp [Matrix.mul_apply, Matrix.diagonal_apply]
      linarith [hps, hsp, hrow, h1, h2]
    have hEntry : unflattenSlice O₀ L p s = unflattenSlice O₀ L s p := by
      simpa only [unflattenSlice_apply] using mul_left_cancel₀ hσL hmul_eq
    simpa only [Matrix.transpose_apply] using hEntry
  have hex : ∀ L : Fin N × Fin N,
      ∃ (UL : Matrix.unitaryGroup (Fin N) ℂ) (lamL : Fin N → ℝ),
        (σ L : ℂ) • ((∑ p : Fin N, ∑ s : Fin N,
            (unflattenSlice O₀ L p s : ℂ) • (star (c p) * c s)) *
          (∑ q : Fin N, ∑ r : Fin N,
            (unflattenSlice O₀ L q r : ℂ) • (star (c q) * c r))) =
        ∑ a : Fin N, ∑ b : Fin N,
          ((lamL a * lamL b : ℝ) : ℂ) •
            (rotatedNumberOp c (UL : Matrix (Fin N) (Fin N) ℂ) a *
              rotatedNumberOp c (UL : Matrix (Fin N) (Fin N) ℂ) b) := by
    intro L
    by_cases hσL : σ L = 0
    · refine ⟨1, 0, ?_⟩
      simp [hσL]
    · obtain ⟨UL, dL, hdiagL⟩ := exists_unitary_diag_of_isSymm (hslice_symm L hσL)
      refine ⟨UL, fun a ↦ Real.sqrt (σ L) * dL a, ?_⟩
      have hquad :
          (∑ p : Fin N, ∑ s : Fin N,
            (unflattenSlice O₀ L p s : ℂ) • (star (c p) * c s)) =
            ∑ a : Fin N, (dL a : ℂ) •
              rotatedNumberOp c (UL : Matrix (Fin N) (Fin N) ℂ) a := by
        simpa only [Matrix.map_apply] using sum_quadratic_eq_sum_rotatedNumberOp c hdiagL
      rw [hquad, ← sum_smul_mul_sum_smul (fun a ↦ (dL a : ℂ)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_smul]
      congr 1
      have hsq : Real.sqrt (σ L) * Real.sqrt (σ L) = σ L :=
        Real.mul_self_sqrt (hσ_nonneg L)
      conv_lhs => rw [← hsq]
      push_cast
      ring
  choose U hU using hex
  choose lam hlam using hU
  refine ⟨U, lam, ?_⟩
  rw [normalOrderedTwoBodyOp_eq_sum_unflattenSlice c hdiag]
  congr 1
  exact Finset.sum_congr rfl fun L _ ↦ hlam L

/-- Non-vacuity witness for `exists_motta_real_lowRank_of_posSemidef`: the density-density
real tensor `M p q r s := if p = s ∧ q = r then 1 else 0` is positive semidefinite under
flattening, satisfies `M p q r s = M s q r p`, and is nonzero. -/
theorem motta_real_lowRank_nonvacuous :
    let M : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
      fun p q r s ↦ if p = s ∧ q = r then 1 else 0
    (flattenTensor M).PosSemidef ∧
      (∀ p q r s : Fin 2, M p q r s = M s q r p) ∧
      M ≠ 0 := by
  dsimp only
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · ext ⟨p, s⟩ ⟨q, r⟩
    simp [and_comm]
  · intro x
    have hx : star x ⬝ᵥ
        (flattenTensor (fun p q r s : Fin 2 ↦ if p = s ∧ q = r then (1 : ℝ) else 0) *ᵥ x) =
        (x (0, 0) + x (1, 1)) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    rw [hx]
    exact sq_nonneg _
  · intro p q r s
    simp only [eq_comm]
  · intro h0
    have h00 := congrArg (fun f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ ↦ f 0 0 0 0) h0
    simp at h00

end NormalSquaresAndMottaRealBasis

end Papers.arxiv_2109_09404
