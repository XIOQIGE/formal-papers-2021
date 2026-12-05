module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Tichavsky, "Characterization of
   Decomposition of Matrix Multiplication Tensors", arXiv:2104.05323,
   https://arxiv.org/abs/2104.05323. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05323.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Papers.arxiv_2104_05323.Formulation

/-!
# Signatures, De Groote Invariance, Rank Signatures, Bases, and Symmetries

This module formalizes Sections 4, 4.1, 4.2, 5, 5.1, 5.3, and Appendix C of Petr Tichavsky,
*Characterization of Decomposition of Matrix Multiplication Tensors* (`arXiv:2104.05323`).

## Main results

* `sliceA_deGrooteAct`, `sliceB_deGrooteAct`, `sliceC_deGrooteAct`, `isCPDecomp_deGrooteAct`:
  slice transformation laws (eqs. (325)–(327)), group action properties, and invariance of CP
  decompositions under the De Groote group (eqs. (277)–(285)).
* `signature_eq_trace_H`, `signatureMatH_deGrooteAct`, `proposition2_signature_deGrooteAct`:
  `s_r = tr(H_r)`, similarity `H'_r = X_C H_r X_C⁻¹`, and De Groote invariance of the signature
  (Proposition 2, eqs. (311)–(336), Appendix C).
* `proposition3_signature_eq_inner`: `s_r = ⟨T_{PQS}, T_r⟩` (Proposition 3, eq. (345)).
* `mul_auxG_eq_auxF_of_isCPDecomp`, `proposition4_signature_eq_hadamard`: `C G = F` and
  `s(A, B, C) = 1_Rᵀ (G ⊙ (Cᵀ C))` (Proposition 4, eq. (357)).
* `signature_int_of_int_factors`, `not_fullDeGrooteEquiv_int_of_nonint_signature`: integer-valued
  factors have integer signatures, obstructing De Groote equivalence to integer/ternary
  decompositions (Section 4.1).
* `genSignature_deGrooteAct`, `genSignature_coeff_pred`, `genSignature_int_of_int_factors`:
  De Groote invariance, trace coefficient, and integrality of the generalized signature
  (Section 4.2, eq. (388)).
* `trace_signatureMatH_mul_deGrooteAct`, `mem_traceProdSet_of_fullDeGrooteEquiv`: pairwise trace
  invariant `tr(H_r H_s)` distinguishing non-De-Groote-equivalent decompositions with identical
  matrix and generalized signatures.
* `rankSignatureA_deGrooteAct`, `rankSignatureB_deGrooteAct`, `rankSignatureC_deGrooteAct`:
  De Groote invariance of the rank signatures (Section 5, eq. (434)).
* `hasUpperLowerBasis_deGrooteA`, `hasUpperLowerBasis_deGrooteB`,
  `hasUpperLowerBasis_deGrooteC`: transformation of upper and lower bases under the De Groote
  generators (Section 5.1).
* `isCPDecomp_cyclic_shift`: cyclic invariance of `T_{NNN}` (Section 5.3, eq. (556)).
* `kronDecompA`, `kronDecompB`, `kronDecompC`, `isCPDecomp_kronDecomp`, `signature_kronDecomp`:
  Kronecker product of CP decompositions and multiplicativity of signatures.
-/

public section

namespace Papers.arxiv_2104_05323

open Matrix
open scoped Kronecker

/-! ### De Groote Group Action and Slice Transformation Laws (Section 4) -/

section DeGrooteAction

/-- Slice formula for the left factor under the combined De Groote action:
`A'(:,:,r) = X_A * A(:,:,r) * X_C⁻¹` (eq. (325)). -/
theorem sliceA_deGrooteAct {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    sliceA (deGrooteAct XA XB XC A B C).1 r = XA.val * sliceA A r * XC⁻¹.val := by
  ext q p
  rw [deGrooteAct_eq]
  simp only [sliceA_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun q' _ ↦ by ring

/-- Slice formula for the middle factor under the combined De Groote action:
`B'(:,:,r) = X_B * B(:,:,r) * X_A⁻¹` (eq. (326)). -/
theorem sliceB_deGrooteAct {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    sliceB (deGrooteAct XA XB XC A B C).2.1 r = XB.val * sliceB B r * XA⁻¹.val := by
  ext s q
  rw [deGrooteAct_eq]
  simp only [sliceB_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q' _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Slice formula for the output factor under the combined De Groote action:
`C'(:,:,r) = X_C * C(:,:,r) * X_B⁻¹` (eq. (327)). -/
theorem sliceC_deGrooteAct {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    sliceC (deGrooteAct XA XB XC A B C).2.2 r = XC.val * sliceC C r * XB⁻¹.val := by
  ext p s
  rw [deGrooteAct_eq]
  simp only [sliceC_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun p' _ ↦ by ring

/-- Generator (1) coincides with `deGrooteAct XA 1 1`. -/
theorem deGrooteA_eq_act {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    deGrooteA XA A B C = deGrooteAct XA 1 1 A B C := by
  simp [deGrooteA_eq, deGrooteAct_eq]

/-- Generator (2) coincides with `deGrooteAct 1 XB 1`. -/
theorem deGrooteB_eq_act {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XB : GL (Fin S) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    deGrooteB XB A B C = deGrooteAct 1 XB 1 A B C := by
  simp [deGrooteB_eq, deGrooteAct_eq]

/-- Generator (3) coincides with `deGrooteAct 1 1 XC`. -/
theorem deGrooteC_eq_act {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    deGrooteC XC A B C = deGrooteAct 1 1 XC A B C := by
  simp [deGrooteC_eq, deGrooteAct_eq]

/-- Identity law for `deGrooteAct`. -/
theorem deGrooteAct_one {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    deGrooteAct (1 : GL (Fin Q) K) (1 : GL (Fin S) K) (1 : GL (Fin P) K) A B C = (A, B, C) := by
  simp [deGrooteAct_eq]

/-- Composition law showing `deGrooteAct` is a left group action of
`GL(Q, K) × GL(S, K) × GL(P, K)`. -/
theorem deGrooteAct_mul {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA₁ XA₂ : GL (Fin Q) K) (XB₁ XB₂ : GL (Fin S) K) (XC₁ XC₂ : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    deGrooteAct XA₂ XB₂ XC₂
      (deGrooteAct XA₁ XB₁ XC₁ A B C).1
      (deGrooteAct XA₁ XB₁ XC₁ A B C).2.1
      (deGrooteAct XA₁ XB₁ XC₁ A B C).2.2 =
      deGrooteAct (XA₂ * XA₁) (XB₂ * XB₁) (XC₂ * XC₁) A B C := by
  simp only [deGrooteAct_eq, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, _root_.mul_inv_rev,
    Units.val_mul, Matrix.transpose_mul]

/-- The combined De Groote transformation decomposes as the composition of generators (1), (2),
and (3). -/
theorem deGrooteAct_eq_comp {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    let t₁ := deGrooteA XA A B C
    let t₂ := deGrooteB XB t₁.1 t₁.2.1 t₁.2.2
    deGrooteC XC t₂.1 t₂.2.1 t₂.2.2 = deGrooteAct XA XB XC A B C := by
  dsimp only
  rw [deGrooteA_eq_act, deGrooteB_eq_act, deGrooteC_eq_act, deGrooteAct_mul, deGrooteAct_mul]
  simp

private lemma cpTensor_deGrooteAct_eq {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    (h : IsCPDecomp A B C) :
    IsCPDecomp
      (deGrooteAct XA XB XC A B C).1
      (deGrooteAct XA XB XC A B C).2.1
      (deGrooteAct XA XB XC A B C).2.2 := by
  rw [isCPDecomp_iff] at h ⊢
  intro p p' q q' s s'
  have hA : ∀ r, (deGrooteAct XA XB XC A B C).1 (p, q) r =
      ∑ p₁ : Fin P, ∑ q₁ : Fin Q, XC⁻¹.val p₁ p * XA.val q q₁ * A (p₁, q₁) r := by
    intro r
    have hs := congrFun (congrFun (sliceA_deGrooteAct XA XB XC A B C r) q) p
    simp only [sliceA_apply, Matrix.mul_apply, Finset.sum_mul] at hs
    rw [hs]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ by ring
  have hB : ∀ r, (deGrooteAct XA XB XC A B C).2.1 (q', s) r =
      ∑ q₂ : Fin Q, ∑ s₁ : Fin S, XA⁻¹.val q₂ q' * XB.val s s₁ * B (q₂, s₁) r := by
    intro r
    have hs := congrFun (congrFun (sliceB_deGrooteAct XA XB XC A B C r) s) q'
    simp only [sliceB_apply, Matrix.mul_apply, Finset.sum_mul] at hs
    rw [hs]
    refine Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ by ring
  have hC : ∀ r, (deGrooteAct XA XB XC A B C).2.2 (s', p') r =
      ∑ s₂ : Fin S, ∑ p₂ : Fin P, XB⁻¹.val s₂ s' * XC.val p' p₂ * C (s₂, p₂) r := by
    intro r
    have hs := congrFun (congrFun (sliceC_deGrooteAct XA XB XC A B C r) p') s'
    simp only [sliceC_apply, Matrix.mul_apply, Finset.sum_mul] at hs
    rw [hs]
    refine Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ by ring
  simp_rw [hA, hB, hC]
  have hexpand :
      (∑ r : Fin R,
        (∑ p₁ : Fin P, ∑ q₁ : Fin Q, XC⁻¹.val p₁ p * XA.val q q₁ * A (p₁, q₁) r) *
        (∑ q₂ : Fin Q, ∑ s₁ : Fin S, XA⁻¹.val q₂ q' * XB.val s s₁ * B (q₂, s₁) r) *
        (∑ s₂ : Fin S, ∑ p₂ : Fin P, XB⁻¹.val s₂ s' * XC.val p' p₂ * C (s₂, p₂) r)) =
      ∑ p₁ : Fin P, ∑ q₁ : Fin Q, ∑ q₂ : Fin Q, ∑ s₁ : Fin S, ∑ s₂ : Fin S, ∑ p₂ : Fin P,
        (XC.val p' p₂ * XC⁻¹.val p₁ p) * (XA.val q q₁ * XA⁻¹.val q₂ q') *
          (XB.val s s₁ * XB⁻¹.val s₂ s') *
          (∑ r : Fin R, A (p₁, q₁) r * B (q₂, s₁) r * C (s₂, p₂) r) := by
    trans (∑ r : Fin R,
        ∑ p₁ : Fin P, ∑ q₁ : Fin Q, ∑ q₂ : Fin Q, ∑ s₁ : Fin S, ∑ s₂ : Fin S, ∑ p₂ : Fin P,
          (XC.val p' p₂ * XC⁻¹.val p₁ p) * (XA.val q q₁ * XA⁻¹.val q₂ q') *
            (XB.val s s₁ * XB⁻¹.val s₂ s') *
            (A (p₁, q₁) r * B (q₂, s₁) r * C (s₂, p₂) r))
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      symm
      trans (∑ p₁ : Fin P, ∑ q₁ : Fin Q, ∑ q₂ : Fin Q, ∑ s₁ : Fin S, ∑ s₂ : Fin S, ∑ p₂ : Fin P,
          (XC⁻¹.val p₁ p * XA.val q q₁ * A (p₁, q₁) r) *
          (XA⁻¹.val q₂ q' * XB.val s s₁ * B (q₂, s₁) r) *
          (XB⁻¹.val s₂ s' * XC.val p' p₂ * C (s₂, p₂) r))
      · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [Finset.mul_sum]
  rw [hexpand]
  simp_rw [h]
  have hcol :
      ∀ (p₁ : Fin P) (q₁ : Fin Q) (s₁ : Fin S),
        (∑ q₂ : Fin Q, ∑ s₂ : Fin S, ∑ p₂ : Fin P,
          (XC.val p' p₂ * XC⁻¹.val p₁ p) * (XA.val q q₁ * XA⁻¹.val q₂ q') *
            (XB.val s s₁ * XB⁻¹.val s₂ s') *
            (if p₁ = p₂ ∧ q₁ = q₂ ∧ s₁ = s₂ then (1 : K) else 0)) =
        (XC.val p' p₁ * XC⁻¹.val p₁ p) * (XA.val q q₁ * XA⁻¹.val q₁ q') *
          (XB.val s s₁ * XB⁻¹.val s₁ s') := by
    intro p₁ q₁ s₁
    rw [Finset.sum_eq_single q₁]
    · rw [Finset.sum_eq_single s₁]
      · rw [Finset.sum_eq_single p₁]
        · simp
        · intro p₂ _ hp₂; simp [Ne.symm hp₂]
        · intro hp; exact absurd (Finset.mem_univ p₁) hp
      · intro s₂ _ hs₂; simp [Ne.symm hs₂]
      · intro hs; exact absurd (Finset.mem_univ s₁) hs
    · intro q₂ _ hq₂; simp [Ne.symm hq₂]
    · intro hq; exact absurd (Finset.mem_univ q₁) hq
  have hreord :
      (∑ p₁ : Fin P, ∑ q₁ : Fin Q, ∑ q₂ : Fin Q, ∑ s₁ : Fin S, ∑ s₂ : Fin S, ∑ p₂ : Fin P,
        (XC.val p' p₂ * XC⁻¹.val p₁ p) * (XA.val q q₁ * XA⁻¹.val q₂ q') *
          (XB.val s s₁ * XB⁻¹.val s₂ s') *
          (if p₁ = p₂ ∧ q₁ = q₂ ∧ s₁ = s₂ then (1 : K) else 0)) =
      ∑ p₁ : Fin P, ∑ q₁ : Fin Q, ∑ s₁ : Fin S,
        (XC.val p' p₁ * XC⁻¹.val p₁ p) * (XA.val q q₁ * XA⁻¹.val q₁ q') *
          (XB.val s s₁ * XB⁻¹.val s₁ s') := by
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    exact hcol p₁ q₁ s₁
  rw [hreord]
  have hfactor :
      (∑ p₁ : Fin P, ∑ q₁ : Fin Q, ∑ s₁ : Fin S,
        (XC.val p' p₁ * XC⁻¹.val p₁ p) * (XA.val q q₁ * XA⁻¹.val q₁ q') *
          (XB.val s s₁ * XB⁻¹.val s₁ s')) =
      (XC.val * XC⁻¹.val) p' p * (XA.val * XA⁻¹.val) q q' * (XB.val * XB⁻¹.val) s s' := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfactor, XC.mul_inv, XA.mul_inv, XB.mul_inv]
  simp only [Matrix.one_apply]
  by_cases hp : p = p' <;> by_cases hq : q = q' <;> by_cases hs : s = s' <;>
    simp [hp, hq, hs, eq_comm]

/-- **De Groote invariance of CP decompositions** (eq. (284)): `(A', B', C')` obtained via the
De Groote group is a CP decomposition of `T_{PQS}` if and only if `(A, B, C)` is. -/
theorem isCPDecomp_deGrooteAct_iff {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    IsCPDecomp
      (deGrooteAct XA XB XC A B C).1
      (deGrooteAct XA XB XC A B C).2.1
      (deGrooteAct XA XB XC A B C).2.2 ↔ IsCPDecomp A B C := by
  constructor
  · intro h
    have hinv := cpTensor_deGrooteAct_eq XA⁻¹ XB⁻¹ XC⁻¹ _ _ _ h
    rw [deGrooteAct_mul] at hinv
    simpa [deGrooteAct_one] using hinv
  · exact cpTensor_deGrooteAct_eq XA XB XC A B C

/-- Invariance of CP decompositions under full De Groote equivalence (including column permutation
and unit column scaling `λ_r μ_r ν_r = 1`). -/
theorem isCPDecomp_of_fullDeGrooteEquiv {K : Type*} [CommRing K] {P Q S R : ℕ}
    {A A' : Matrix (Fin P × Fin Q) (Fin R) K}
    {B B' : Matrix (Fin Q × Fin S) (Fin R) K}
    {C C' : Matrix (Fin S × Fin P) (Fin R) K}
    (heq : FullDeGrooteEquiv A B C A' B' C') (h : IsCPDecomp A B C) :
    IsCPDecomp A' B' C' := by
  rw [fullDeGrooteEquiv_iff] at heq
  rcases heq with ⟨XA, XB, XC, π, lam, mu, nu, hprod, hA', hB', hC'⟩
  have hact := (isCPDecomp_deGrooteAct_iff XA XB XC A B C).mpr h
  rw [isCPDecomp_iff] at hact ⊢
  intro p p' q q' s s'
  rw [hA', hB', hC']
  simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq]
  have hstep :
      (∑ r : Fin R,
        (deGrooteAct XA XB XC A B C).1 (p, q) (π r) * lam r *
        ((deGrooteAct XA XB XC A B C).2.1 (q', s) (π r) * mu r) *
        ((deGrooteAct XA XB XC A B C).2.2 (s', p') (π r) * nu r)) =
      ∑ r : Fin R,
        (deGrooteAct XA XB XC A B C).1 (p, q) (π r) *
        (deGrooteAct XA XB XC A B C).2.1 (q', s) (π r) *
        (deGrooteAct XA XB XC A B C).2.2 (s', p') (π r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := hprod r
    calc
      (deGrooteAct XA XB XC A B C).1 (p, q) (π r) * lam r *
          ((deGrooteAct XA XB XC A B C).2.1 (q', s) (π r) * mu r) *
          ((deGrooteAct XA XB XC A B C).2.2 (s', p') (π r) * nu r)
        = (deGrooteAct XA XB XC A B C).1 (p, q) (π r) *
            (deGrooteAct XA XB XC A B C).2.1 (q', s) (π r) *
            (deGrooteAct XA XB XC A B C).2.2 (s', p') (π r) * (lam r * mu r * nu r) := by ring
      _ = _ := by rw [hr, mul_one]
  rw [hstep, Equiv.sum_comp π (fun r ↦ (deGrooteAct XA XB XC A B C).1 (p, q) r *
    (deGrooteAct XA XB XC A B C).2.1 (q', s) r * (deGrooteAct XA XB XC A B C).2.2 (s', p') r)]
  exact hact p p' q q' s s'

end DeGrooteAction

/-! ### Signature Invariance, Propositions 2–4, Generalized Signature & Obstruction (Section 4) -/

section SignatureProps

/-- For any exact CP decomposition of `T_{PQS}`, the sum of the signature entries equals `PQS`
(Section 4, line 302). -/
theorem sum_signature_eq {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    {A : Matrix (Fin P × Fin Q) (Fin R) K}
    {B : Matrix (Fin Q × Fin S) (Fin R) K}
    {C : Matrix (Fin S × Fin P) (Fin R) K}
    (h : IsCPDecomp A B C) :
    (∑ r : Fin R, signature A B C r) = ((P * Q * S : ℕ) : K) := by
  have htr : (∑ r : Fin R, signature A B C r) = Matrix.trace ((auxF A B)ᵀ * C) := by
    simp only [Matrix.trace, Matrix.diag_apply, signature_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
  rw [htr]
  exact (trace_eq_of_isCPDecomp h).1

/-- Slice-product identity for `F(A, B)` (Appendix C, eq. (683)):
`F((s, p), r) = (B(:,:,r) * A(:,:,r))_{s, p}`. -/
theorem auxF_eq_sliceB_mul_sliceA {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (s : Fin S) (p : Fin P) (r : Fin R) :
    auxF A B (s, p) r = (sliceB B r * sliceA A r) s p := by
  simp only [auxF_apply, Matrix.mul_apply, sliceB_apply, sliceA_apply]
  refine Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- Invariance of `F(A, B)` under generator (1) `deGrooteA XA` (Appendix C, eq. (700)). -/
theorem auxF_deGrooteA {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    auxF (deGrooteA XA A B C).1 (deGrooteA XA A B C).2.1 = auxF A B := by
  ext ⟨s, p⟩ r
  rw [auxF_eq_sliceB_mul_sliceA, auxF_eq_sliceB_mul_sliceA, deGrooteA_eq_act,
    sliceA_deGrooteAct, sliceB_deGrooteAct]
  simp [Matrix.mul_assoc]

/-- Trace formula for the signature (eq. (316)):
`s_r = tr(H_r) = tr(C(:,:,r) B(:,:,r) A(:,:,r))`. -/
theorem signature_eq_trace_H {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    signature A B C r = Matrix.trace (signatureMatH A B C r) := by
  rw [signature_apply, signatureMatH_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    sliceC_apply, auxF_eq_sliceB_mul_sliceA]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Similarity law for `H_r` under the De Groote action (eq. (331)):
`H'_r = X_C * H_r * X_C⁻¹`. -/
theorem signatureMatH_deGrooteAct {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    signatureMatH
      (deGrooteAct XA XB XC A B C).1
      (deGrooteAct XA XB XC A B C).2.1
      (deGrooteAct XA XB XC A B C).2.2 r =
      XC.val * signatureMatH A B C r * XC⁻¹.val := by
  rw [signatureMatH_eq, signatureMatH_eq, sliceA_deGrooteAct, sliceB_deGrooteAct,
    sliceC_deGrooteAct]
  calc
    XC.val * sliceC C r * XB⁻¹.val * (XB.val * sliceB B r * XA⁻¹.val) *
        (XA.val * sliceA A r * XC⁻¹.val)
      = XC.val * sliceC C r * (XB⁻¹.val * XB.val) * sliceB B r *
          (XA⁻¹.val * XA.val) * sliceA A r * XC⁻¹.val := by simp [Matrix.mul_assoc]
    _ = XC.val * (sliceC C r * sliceB B r * sliceA A r) * XC⁻¹.val := by
          simp [Matrix.mul_assoc]

/-- Similarity law for `H_r` under full De Groote equivalence (with column permutation `π` and
unit column scaling `λ_r μ_r ν_r = 1`). -/
theorem signatureMatH_fullDeGrooteEquiv {K : Type*} [CommRing K] {P Q S R : ℕ}
    {A A' : Matrix (Fin P × Fin Q) (Fin R) K}
    {B B' : Matrix (Fin Q × Fin S) (Fin R) K}
    {C C' : Matrix (Fin S × Fin P) (Fin R) K}
    (heq : FullDeGrooteEquiv A B C A' B' C') :
    ∃ (XC : GL (Fin P) K) (π : Equiv.Perm (Fin R)),
      ∀ r : Fin R, signatureMatH A' B' C' r = XC.val * signatureMatH A B C (π r) * XC⁻¹.val := by
  rw [fullDeGrooteEquiv_iff] at heq
  rcases heq with ⟨XA, XB, XC, π, lam, mu, nu, hprod, hA', hB', hC'⟩
  refine ⟨XC, π, fun r ↦ ?_⟩
  have hAs : sliceA A' r = lam r • sliceA (deGrooteAct XA XB XC A B C).1 (π r) := by
    ext q p
    rw [hA']
    simp [sliceA_apply, Matrix.mul_diagonal, mul_comm]
  have hBs : sliceB B' r = mu r • sliceB (deGrooteAct XA XB XC A B C).2.1 (π r) := by
    ext s q
    rw [hB']
    simp [sliceB_apply, Matrix.mul_diagonal, mul_comm]
  have hCs : sliceC C' r = nu r • sliceC (deGrooteAct XA XB XC A B C).2.2 (π r) := by
    ext p s
    rw [hC']
    simp [sliceC_apply, Matrix.mul_diagonal, mul_comm]
  rw [signatureMatH_eq, hAs, hBs, hCs]
  have hsc :
      (nu r • sliceC (deGrooteAct XA XB XC A B C).2.2 (π r)) *
        (mu r • sliceB (deGrooteAct XA XB XC A B C).2.1 (π r)) *
        (lam r • sliceA (deGrooteAct XA XB XC A B C).1 (π r)) =
      (lam r * mu r * nu r) •
        signatureMatH (deGrooteAct XA XB XC A B C).1 (deGrooteAct XA XB XC A B C).2.1
          (deGrooteAct XA XB XC A B C).2.2 (π r) := by
    rw [signatureMatH_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  rw [hsc, hprod r, one_smul, signatureMatH_deGrooteAct]

/-- **Proposition 2** (eq. (311), Appendix C): the signature vector `s(A, B, C)` is invariant
under the De Groote group of transformations. -/
theorem proposition2_signature_deGrooteAct {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    signature
      (deGrooteAct XA XB XC A B C).1
      (deGrooteAct XA XB XC A B C).2.1
      (deGrooteAct XA XB XC A B C).2.2 = signature A B C := by
  funext r
  rw [signature_eq_trace_H, signature_eq_trace_H, signatureMatH_deGrooteAct,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, XC.inv_mul, Matrix.one_mul]

/-- Under full De Groote equivalence (including column permutation `π` and unit scaling), the
signature vector is simply permuted by `π`. -/
theorem signature_fullDeGrooteEquiv {K : Type*} [CommRing K] {P Q S R : ℕ}
    {A A' : Matrix (Fin P × Fin Q) (Fin R) K}
    {B B' : Matrix (Fin Q × Fin S) (Fin R) K}
    {C C' : Matrix (Fin S × Fin P) (Fin R) K}
    (heq : FullDeGrooteEquiv A B C A' B' C') :
    ∃ π : Equiv.Perm (Fin R), signature A' B' C' = signature A B C ∘ π := by
  obtain ⟨XC, π, hH⟩ := signatureMatH_fullDeGrooteEquiv heq
  refine ⟨π, ?_⟩
  funext r
  rw [Function.comp_apply, signature_eq_trace_H, signature_eq_trace_H, hH r,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, XC.inv_mul, Matrix.one_mul]

/-- **Proposition 3** (eq. (345)): the `r`-th signature entry equals the Frobenius inner product
`⟨T_{PQS}, T_r⟩` of `T_{PQS}` with the `r`-th rank-one component
`T_r = [[A_{:,r}, B_{:,r}, C_{:,r}]]`. -/
theorem proposition3_signature_eq_inner {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    signature A B C r = tensorInner (mmTensor K P Q S) (rankOneTensor A B C r) := by
  rw [tensorInner_eq, signature_apply]
  simp_rw [mmTensor_apply, rankOneTensor_apply, Fintype.sum_prod_type, auxF_apply, Finset.sum_mul]
  have hcollapse :
      ∀ (p : Fin P) (q : Fin Q),
        ∑ q' : Fin Q, ∑ s : Fin S, ∑ s' : Fin S, ∑ p' : Fin P,
          (if p = p' ∧ q = q' ∧ s = s' then (1 : K) else 0) *
            (A (p, q) r * B (q', s) r * C (s', p') r) =
        ∑ s : Fin S, A (p, q) r * B (q, s) r * C (s, p) r := by
    intro p q
    rw [Finset.sum_eq_single q]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro p' _ hpp'; simp [Ne.symm hpp']
        · intro hp; exact absurd (Finset.mem_univ p) hp
      · intro s' _ hss'; simp [Ne.symm hss']
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · intro q' _ hqq'; simp [Ne.symm hqq']
    · intro hq; exact absurd (Finset.mem_univ q) hq
  simp_rw [hcollapse]
  rw [Finset.sum_comm]
  trans (∑ p : Fin P, ∑ s : Fin S, ∑ q : Fin Q, A (p, q) r * B (q, s) r * C (s, p) r)
  · rfl
  · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm

/-- Exact normal-equation identity `C * G(A, B) = F(A, B)` holding unconditionally for every CP
decomposition `[[A, B, C]] = T_{PQS}` over any commutative semiring (without assuming `G` is
invertible). -/
theorem mul_auxG_eq_auxF_of_isCPDecomp {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    {A : Matrix (Fin P × Fin Q) (Fin R) K}
    {B : Matrix (Fin Q × Fin S) (Fin R) K}
    {C : Matrix (Fin S × Fin P) (Fin R) K}
    (h : IsCPDecomp A B C) :
    C * auxG A B = auxF A B := by
  rw [auxG_eq_transpose_khatriRao_mul, auxF_eq_mmMat3_mul_khatriRao, ← Matrix.mul_assoc]
  have hmat3 : C * (B.khatriRao A)ᵀ = mmMat3 K P Q S := by
    rw [← cpMat3_eq]
    ext γ ⟨β, α⟩
    rw [cpMat3_apply, mmMat3_apply, isCPDecomp_iff_cpTensor_eq] at *
    have hentry := congrFun (congrFun (congrFun h α) β) γ
    rw [cpTensor_apply] at hentry
    rw [← hentry]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hmat3]

/-- **Proposition 4** (eq. (357)): for any CP decomposition `[[A, B, C]] = T_{PQS}`, the
signature satisfies `s(A, B, C) = 1_Rᵀ [(Aᵀ A) ⊙ (Bᵀ B) ⊙ (Cᵀ C)] = 1_Rᵀ [G ⊙ (Cᵀ C)]`. -/
theorem proposition4_signature_eq_hadamard {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    {A : Matrix (Fin P × Fin Q) (Fin R) K}
    {B : Matrix (Fin Q × Fin S) (Fin R) K}
    {C : Matrix (Fin S × Fin P) (Fin R) K}
    (h : IsCPDecomp A B C) (r : Fin R) :
    signature A B C r =
      ∑ r' : Fin R, Matrix.hadamard (auxG A B) (Cᵀ * C) r' r := by
  have hCG : auxF A B = C * auxG A B := (mul_auxG_eq_auxF_of_isCPDecomp h).symm
  rw [signature_apply, hCG]
  simp only [Matrix.mul_apply, Matrix.hadamard_apply, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun sp _ ↦ by ring

/-- Signature of integer-cast factor matrices is the cast of their integer signature
(Section 4.1, lines 373–376). -/
theorem signature_int_of_int_factors {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) ℤ)
    (B : Matrix (Fin Q × Fin S) (Fin R) ℤ)
    (C : Matrix (Fin S × Fin P) (Fin R) ℤ) (r : Fin R) :
    signature (A.map Int.cast) (B.map Int.cast) (C.map Int.cast) r =
      ((signature A B C r : ℤ) : K) := by
  simp only [signature_apply, Fintype.sum_prod_type, auxF_apply, Matrix.map_apply, Int.cast_sum,
    Int.cast_mul]

/-- **Integrality obstruction** (Section 4.1, lines 375–376): if a decomposition `(A, B, C)` has
at least one non-integer signature entry, then it is not equivalent (even up to De Groote basis
change, column permutation, and unit scaling) to any integer-valued decomposition. -/
theorem not_fullDeGrooteEquiv_int_of_nonint_signature {K : Type*} [CommRing K] {P Q S R : ℕ}
    {A : Matrix (Fin P × Fin Q) (Fin R) K}
    {B : Matrix (Fin Q × Fin S) (Fin R) K}
    {C : Matrix (Fin S × Fin P) (Fin R) K}
    (hnonint : ∃ r : Fin R, ∀ k : ℤ, signature A B C r ≠ (k : K)) :
    ¬ ∃ (Aℤ : Matrix (Fin P × Fin Q) (Fin R) ℤ)
        (Bℤ : Matrix (Fin Q × Fin S) (Fin R) ℤ)
        (Cℤ : Matrix (Fin S × Fin P) (Fin R) ℤ),
        FullDeGrooteEquiv A B C (Aℤ.map Int.cast) (Bℤ.map Int.cast) (Cℤ.map Int.cast) := by
  rintro ⟨Aℤ, Bℤ, Cℤ, heq⟩
  obtain ⟨r, hr⟩ := hnonint
  obtain ⟨π, hsig⟩ := signature_fullDeGrooteEquiv heq
  have hval := congrFun hsig (π.symm r)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hval
  rw [signature_int_of_int_factors] at hval
  exact hr (signature Aℤ Bℤ Cℤ (π.symm r)) hval.symm

/-- **De Groote invariance of the generalized signature** (Section 4.2, eq. (388)): the
characteristic polynomial `P_r(t) = det(tI - H_r)` is invariant under De Groote transformations. -/
theorem genSignature_deGrooteAct {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    genSignature
      (deGrooteAct XA XB XC A B C).1
      (deGrooteAct XA XB XC A B C).2.1
      (deGrooteAct XA XB XC A B C).2.2 r = genSignature A B C r := by
  rw [genSignature_eq, genSignature_eq, signatureMatH_deGrooteAct, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, XC.inv_mul, Matrix.one_mul]

/-- The generalized signature is permuted by `π` under full De Groote equivalence. -/
theorem genSignature_fullDeGrooteEquiv {K : Type*} [CommRing K] {P Q S R : ℕ}
    {A A' : Matrix (Fin P × Fin Q) (Fin R) K}
    {B B' : Matrix (Fin Q × Fin S) (Fin R) K}
    {C C' : Matrix (Fin S × Fin P) (Fin R) K}
    (heq : FullDeGrooteEquiv A B C A' B' C') :
    ∃ π : Equiv.Perm (Fin R), ∀ r : Fin R, genSignature A' B' C' r = genSignature A B C (π r) := by
  obtain ⟨XC, π, hH⟩ := signatureMatH_fullDeGrooteEquiv heq
  refine ⟨π, fun r ↦ ?_⟩
  rw [genSignature_eq, genSignature_eq, hH r, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    XC.inv_mul, Matrix.one_mul]

/-- The ordinary signature entry `-s_r` is the coefficient of `t^{P-1}` in the generalized
signature `P_r(t)` (Section 4.2, line 391). -/
theorem genSignature_coeff_pred {K : Type*} [CommRing K] {P Q S R : ℕ}
    (hP : 0 < P)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    (genSignature A B C r).coeff (P - 1) = -signature A B C r := by
  have : Nonempty (Fin P) := ⟨⟨0, hP⟩⟩
  rw [genSignature_eq, signature_eq_trace_H]
  have htr := Matrix.trace_eq_neg_charpoly_coeff (signatureMatH A B C r)
  simp only [Fintype.card_fin] at htr
  rw [htr, neg_neg]

/-- Integer factor matrices yield an integer-coefficient generalized signature (Section 4.2,
line 398). -/
theorem genSignature_int_of_int_factors {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) ℤ)
    (B : Matrix (Fin Q × Fin S) (Fin R) ℤ)
    (C : Matrix (Fin S × Fin P) (Fin R) ℤ) (r : Fin R) :
    genSignature (A.map Int.cast) (B.map Int.cast) (C.map Int.cast) r =
      (genSignature A B C r).map (Int.castRingHom K) := by
  rw [genSignature_eq, genSignature_eq]
  have hH :
      signatureMatH (A.map Int.cast) (B.map Int.cast) (C.map Int.cast) r =
        (signatureMatH A B C r).map (Int.castRingHom K) := by
    ext p₁ p₂
    simp only [signatureMatH_eq, Matrix.mul_apply, sliceA_apply, sliceB_apply, sliceC_apply,
      Matrix.map_apply, eq_intCast, Int.cast_sum, Int.cast_mul]
  rw [hH, Matrix.charpoly_map]

/-- De Groote invariance of the pairwise trace `tr(H_r * H_s)`. -/
theorem trace_signatureMatH_mul_deGrooteAct {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r₁ r₂ : Fin R) :
    Matrix.trace
      (signatureMatH
        (deGrooteAct XA XB XC A B C).1
        (deGrooteAct XA XB XC A B C).2.1
        (deGrooteAct XA XB XC A B C).2.2 r₁ *
       signatureMatH
        (deGrooteAct XA XB XC A B C).1
        (deGrooteAct XA XB XC A B C).2.1
        (deGrooteAct XA XB XC A B C).2.2 r₂) =
      Matrix.trace (signatureMatH A B C r₁ * signatureMatH A B C r₂) := by
  rw [signatureMatH_deGrooteAct, signatureMatH_deGrooteAct]
  calc
    Matrix.trace
      (XC.val * signatureMatH A B C r₁ * XC⁻¹.val * (XC.val * signatureMatH A B C r₂ * XC⁻¹.val))
      = Matrix.trace
          (XC.val * (signatureMatH A B C r₁ * (XC⁻¹.val * XC.val) * signatureMatH A B C r₂) *
            XC⁻¹.val) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (signatureMatH A B C r₁ * signatureMatH A B C r₂) := by
          rw [XC.inv_mul, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
            XC.inv_mul, Matrix.one_mul]

/-- Under full De Groote equivalence, every pairwise trace `tr(H'_r H'_s)` appears as some
pairwise trace `tr(H_{r₀} H_{s₀})` of the original decomposition. -/
theorem exists_trace_H_mul_H_of_fullDeGrooteEquiv {K : Type*} [CommRing K] {P Q S R : ℕ}
    {A A' : Matrix (Fin P × Fin Q) (Fin R) K}
    {B B' : Matrix (Fin Q × Fin S) (Fin R) K}
    {C C' : Matrix (Fin S × Fin P) (Fin R) K}
    (heq : FullDeGrooteEquiv A B C A' B' C') (r₁ r₂ : Fin R) :
    ∃ r₁' r₂' : Fin R,
      Matrix.trace (signatureMatH A' B' C' r₁ * signatureMatH A' B' C' r₂) =
        Matrix.trace (signatureMatH A B C r₁' * signatureMatH A B C r₂') := by
  obtain ⟨XC, π, hH⟩ := signatureMatH_fullDeGrooteEquiv heq
  refine ⟨π r₁, π r₂, ?_⟩
  rw [hH r₁, hH r₂]
  calc
    Matrix.trace
      (XC.val * signatureMatH A B C (π r₁) * XC⁻¹.val *
        (XC.val * signatureMatH A B C (π r₂) * XC⁻¹.val))
      = Matrix.trace
          (XC.val * (signatureMatH A B C (π r₁) * (XC⁻¹.val * XC.val) *
            signatureMatH A B C (π r₂)) * XC⁻¹.val) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (signatureMatH A B C (π r₁) * signatureMatH A B C (π r₂)) := by
          rw [XC.inv_mul, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
            XC.inv_mul, Matrix.one_mul]

end SignatureProps

/-! ### Rank Signatures, Upper/Lower Bases, Cyclic Symmetry, and Kronecker Products (Section 5) -/

section RankBasesAndSymmetry

private lemma rank_mul_gl_left {K : Type*} [Field K] {m n : ℕ}
    (U : GL (Fin m) K) (M : Matrix (Fin m) (Fin n) K) :
    (U.val * M).rank = M.rank := by
  apply le_antisymm
  · exact Matrix.rank_mul_le_right U.val M
  · have h1 : M = U⁻¹.val * (U.val * M) := by
      rw [← Matrix.mul_assoc, U.inv_mul, Matrix.one_mul]
    conv_lhs => rw [h1]
    exact Matrix.rank_mul_le_right U⁻¹.val (U.val * M)

private lemma rank_mul_gl_right {K : Type*} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (V : GL (Fin n) K) :
    (M * V.val).rank = M.rank := by
  apply le_antisymm
  · exact Matrix.rank_mul_le_left M V.val
  · have h1 : M = (M * V.val) * V⁻¹.val := by
      rw [Matrix.mul_assoc, V.mul_inv, Matrix.mul_one]
    conv_lhs => rw [h1]
    exact Matrix.rank_mul_le_left (M * V.val) V⁻¹.val

/-- De Groote invariance of the factor-`A` rank signature `s^A_r = rank(A(:,:,r))` (Section 5,
eq. (434)). -/
theorem rankSignatureA_deGrooteAct {K : Type*} [Field K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    rankSignatureA (deGrooteAct XA XB XC A B C).1 r = rankSignatureA A r := by
  rw [rankSignatureA_eq, rankSignatureA_eq, sliceA_deGrooteAct, rank_mul_gl_right,
    rank_mul_gl_left]

/-- De Groote invariance of the factor-`B` rank signature `s^B_r = rank(B(:,:,r))` (Section 5,
eq. (434)). -/
theorem rankSignatureB_deGrooteAct {K : Type*} [Field K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    rankSignatureB (deGrooteAct XA XB XC A B C).2.1 r = rankSignatureB B r := by
  rw [rankSignatureB_eq, rankSignatureB_eq, sliceB_deGrooteAct, rank_mul_gl_right,
    rank_mul_gl_left]

/-- De Groote invariance of the factor-`C` rank signature `s^C_r = rank(C(:,:,r))` (Section 5,
eq. (434)). -/
theorem rankSignatureC_deGrooteAct {K : Type*} [Field K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    rankSignatureC (deGrooteAct XA XB XC A B C).2.2 r = rankSignatureC C r := by
  rw [rankSignatureC_eq, rankSignatureC_eq, sliceC_deGrooteAct, rank_mul_gl_right,
    rank_mul_gl_left]

/-- Vectorizing a rank-one outer product `l * uᵀ` yields the Kronecker vector product
`(p, q) ↦ u p * l q` (Section 5.1, line 489). -/
theorem vecMat_outerProduct {K : Type*} [Mul K] {m n : ℕ}
    (l : Fin m → K) (u : Fin n → K) :
    vecMat (Matrix.of fun i j ↦ l i * u j) = fun ⟨j, i⟩ ↦ l i * u j := by
  funext ⟨j, i⟩
  rw [vecMat_apply]
  rfl

/-- Transformation of upper and lower bases under De Groote generator (1) (`X_A`):
`L_A ↦ X_A L_A` and `U_B ↦ X_A⁻¹ᵀ U_B`, leaving `U_A`, `L_B`, `L_C`, `U_C`, and all linear
combination coefficient matrices unchanged (Section 5.1, lines 505–508). -/
theorem hasUpperLowerBasis_deGrooteA {K : Type*} [CommRing K] {P Q S R kLA kUA kLB kUB : ℕ}
    (XA : GL (Fin Q) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    {LA : Matrix (Fin Q) (Fin kLA) K} {UA : Matrix (Fin P) (Fin kUA) K}
    {MA : Fin R → Matrix (Fin kLA) (Fin kUA) K}
    {LB : Matrix (Fin S) (Fin kLB) K} {UB : Matrix (Fin Q) (Fin kUB) K}
    {MB : Fin R → Matrix (Fin kLB) (Fin kUB) K}
    (hA : HasUpperLowerBasis (sliceA A) LA UA MA)
    (hB : HasUpperLowerBasis (sliceB B) LB UB MB) :
    HasUpperLowerBasis (sliceA (deGrooteA XA A B C).1) (XA.val * LA) UA MA ∧
      HasUpperLowerBasis (sliceB (deGrooteA XA A B C).2.1) LB ((XA⁻¹.val)ᵀ * UB) MB := by
  simp only [hasUpperLowerBasis_iff] at hA hB ⊢
  constructor
  · intro r
    rw [deGrooteA_eq_act, sliceA_deGrooteAct, hA r]
    simp [Matrix.mul_assoc]
  · intro r
    rw [deGrooteA_eq_act, sliceB_deGrooteAct, hB r]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Transformation of upper and lower bases under De Groote generator (2) (`X_B`):
`L_B ↦ X_B L_B` and `U_C ↦ X_B⁻¹ᵀ U_C`, leaving all coefficient matrices unchanged. -/
theorem hasUpperLowerBasis_deGrooteB {K : Type*} [CommRing K] {P Q S R kLB kUB kLC kUC : ℕ}
    (XB : GL (Fin S) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    {LB : Matrix (Fin S) (Fin kLB) K} {UB : Matrix (Fin Q) (Fin kUB) K}
    {MB : Fin R → Matrix (Fin kLB) (Fin kUB) K}
    {LC : Matrix (Fin P) (Fin kLC) K} {UC : Matrix (Fin S) (Fin kUC) K}
    {MC : Fin R → Matrix (Fin kLC) (Fin kUC) K}
    (hB : HasUpperLowerBasis (sliceB B) LB UB MB)
    (hC : HasUpperLowerBasis (sliceC C) LC UC MC) :
    HasUpperLowerBasis (sliceB (deGrooteB XB A B C).2.1) (XB.val * LB) UB MB ∧
      HasUpperLowerBasis (sliceC (deGrooteB XB A B C).2.2) LC ((XB⁻¹.val)ᵀ * UC) MC := by
  simp only [hasUpperLowerBasis_iff] at hB hC ⊢
  constructor
  · intro r
    rw [deGrooteB_eq_act, sliceB_deGrooteAct, hB r]
    simp [Matrix.mul_assoc]
  · intro r
    rw [deGrooteB_eq_act, sliceC_deGrooteAct, hC r]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Transformation of upper and lower bases under De Groote generator (3) (`X_C`):
`L_C ↦ X_C L_C` and `U_A ↦ X_C⁻¹ᵀ U_A`, leaving all coefficient matrices unchanged. -/
theorem hasUpperLowerBasis_deGrooteC {K : Type*} [CommRing K] {P Q S R kLC kUC kLA kUA : ℕ}
    (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    {LC : Matrix (Fin P) (Fin kLC) K} {UC : Matrix (Fin S) (Fin kUC) K}
    {MC : Fin R → Matrix (Fin kLC) (Fin kUC) K}
    {LA : Matrix (Fin Q) (Fin kLA) K} {UA : Matrix (Fin P) (Fin kUA) K}
    {MA : Fin R → Matrix (Fin kLA) (Fin kUA) K}
    (hC : HasUpperLowerBasis (sliceC C) LC UC MC)
    (hA : HasUpperLowerBasis (sliceA A) LA UA MA) :
    HasUpperLowerBasis (sliceC (deGrooteC XC A B C).2.2) (XC.val * LC) UC MC ∧
      HasUpperLowerBasis (sliceA (deGrooteC XC A B C).1) LA ((XC⁻¹.val)ᵀ * UA) MA := by
  simp only [hasUpperLowerBasis_iff] at hC hA ⊢
  constructor
  · intro r
    rw [deGrooteC_eq_act, sliceC_deGrooteAct, hC r]
    simp [Matrix.mul_assoc]
  · intro r
    rw [deGrooteC_eq_act, sliceA_deGrooteAct, hA r]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Cyclic symmetry of `T_{NNN}`** (Section 5.3, eq. (556)): for square matrix multiplication
`P = Q = S = N`, if `[[A, B, C]] = T_{NNN}`, then `[[B, C, A]] = T_{NNN}` and
`[[C, A, B]] = T_{NNN}`. -/
theorem isCPDecomp_cyclic_shift {K : Type*} [CommSemiring K] {N R : ℕ}
    {A B C : Matrix (Fin N × Fin N) (Fin R) K} (h : IsCPDecomp A B C) :
    IsCPDecomp B C A ∧ IsCPDecomp C A B := by
  simp only [isCPDecomp_iff] at h ⊢
  constructor
  · intro p p' q q' s s'
    have h0 := h s' s p' p q q'
    have hsum :
        (∑ r : Fin R, B (p, q) r * C (q', s) r * A (s', p') r) =
          ∑ r : Fin R, A (s', p') r * B (p, q) r * C (q', s) r :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum, h0]
    by_cases hp : p = p' <;> by_cases hq : q = q' <;> by_cases hs : s = s' <;>
      simp [hp, hq, hs, eq_comm]
  · intro p p' q q' s s'
    have h0 := h q' q s s' p' p
    have hsum :
        (∑ r : Fin R, C (p, q) r * A (q', s) r * B (s', p') r) =
          ∑ r : Fin R, A (q', s) r * B (s', p') r * C (p, q) r :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum, h0]
    by_cases hp : p = p' <;> by_cases hq : q = q' <;> by_cases hs : s = s' <;>
      simp [hp, hq, hs, eq_comm]

/-- Left factor matrix of the Kronecker product of two CP decompositions. -/
def kronDecompA {K : Type*} [Mul K] {P₁ Q₁ R₁ P₂ Q₂ R₂ : ℕ}
    (A₁ : Matrix (Fin P₁ × Fin Q₁) (Fin R₁) K)
    (A₂ : Matrix (Fin P₂ × Fin Q₂) (Fin R₂) K) :
    Matrix (Fin (P₁ * P₂) × Fin (Q₁ * Q₂)) (Fin (R₁ * R₂)) K :=
  Matrix.of fun ⟨p, q⟩ r ↦
    let ⟨p₁, p₂⟩ := finProdFinEquiv.symm p
    let ⟨q₁, q₂⟩ := finProdFinEquiv.symm q
    let ⟨r₁, r₂⟩ := finProdFinEquiv.symm r
    A₁ (p₁, q₁) r₁ * A₂ (p₂, q₂) r₂

@[simp]
theorem kronDecompA_apply {K : Type*} [Mul K] {P₁ Q₁ R₁ P₂ Q₂ R₂ : ℕ}
    (A₁ : Matrix (Fin P₁ × Fin Q₁) (Fin R₁) K)
    (A₂ : Matrix (Fin P₂ × Fin Q₂) (Fin R₂) K)
    (p : Fin (P₁ * P₂)) (q : Fin (Q₁ * Q₂)) (r : Fin (R₁ * R₂)) :
    kronDecompA A₁ A₂ (p, q) r =
      A₁ ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm r).1 *
      A₂ ((finProdFinEquiv.symm p).2, (finProdFinEquiv.symm q).2) (finProdFinEquiv.symm r).2 := by
  rfl

/-- Middle factor matrix of the Kronecker product of two CP decompositions. -/
def kronDecompB {K : Type*} [Mul K] {Q₁ S₁ R₁ Q₂ S₂ R₂ : ℕ}
    (B₁ : Matrix (Fin Q₁ × Fin S₁) (Fin R₁) K)
    (B₂ : Matrix (Fin Q₂ × Fin S₂) (Fin R₂) K) :
    Matrix (Fin (Q₁ * Q₂) × Fin (S₁ * S₂)) (Fin (R₁ * R₂)) K :=
  Matrix.of fun ⟨q, s⟩ r ↦
    let ⟨q₁, q₂⟩ := finProdFinEquiv.symm q
    let ⟨s₁, s₂⟩ := finProdFinEquiv.symm s
    let ⟨r₁, r₂⟩ := finProdFinEquiv.symm r
    B₁ (q₁, s₁) r₁ * B₂ (q₂, s₂) r₂

@[simp]
theorem kronDecompB_apply {K : Type*} [Mul K] {Q₁ S₁ R₁ Q₂ S₂ R₂ : ℕ}
    (B₁ : Matrix (Fin Q₁ × Fin S₁) (Fin R₁) K)
    (B₂ : Matrix (Fin Q₂ × Fin S₂) (Fin R₂) K)
    (q : Fin (Q₁ * Q₂)) (s : Fin (S₁ * S₂)) (r : Fin (R₁ * R₂)) :
    kronDecompB B₁ B₂ (q, s) r =
      B₁ ((finProdFinEquiv.symm q).1, (finProdFinEquiv.symm s).1) (finProdFinEquiv.symm r).1 *
      B₂ ((finProdFinEquiv.symm q).2, (finProdFinEquiv.symm s).2) (finProdFinEquiv.symm r).2 := by
  rfl

/-- Output factor matrix of the Kronecker product of two CP decompositions. -/
def kronDecompC {K : Type*} [Mul K] {S₁ P₁ R₁ S₂ P₂ R₂ : ℕ}
    (C₁ : Matrix (Fin S₁ × Fin P₁) (Fin R₁) K)
    (C₂ : Matrix (Fin S₂ × Fin P₂) (Fin R₂) K) :
    Matrix (Fin (S₁ * S₂) × Fin (P₁ * P₂)) (Fin (R₁ * R₂)) K :=
  Matrix.of fun ⟨s, p⟩ r ↦
    let ⟨s₁, s₂⟩ := finProdFinEquiv.symm s
    let ⟨p₁, p₂⟩ := finProdFinEquiv.symm p
    let ⟨r₁, r₂⟩ := finProdFinEquiv.symm r
    C₁ (s₁, p₁) r₁ * C₂ (s₂, p₂) r₂

@[simp]
theorem kronDecompC_apply {K : Type*} [Mul K] {S₁ P₁ R₁ S₂ P₂ R₂ : ℕ}
    (C₁ : Matrix (Fin S₁ × Fin P₁) (Fin R₁) K)
    (C₂ : Matrix (Fin S₂ × Fin P₂) (Fin R₂) K)
    (s : Fin (S₁ * S₂)) (p : Fin (P₁ * P₂)) (r : Fin (R₁ * R₂)) :
    kronDecompC C₁ C₂ (s, p) r =
      C₁ ((finProdFinEquiv.symm s).1, (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm r).1 *
      C₂ ((finProdFinEquiv.symm s).2, (finProdFinEquiv.symm p).2) (finProdFinEquiv.symm r).2 := by
  rfl

/-- The Kronecker product of two CP decompositions of `T_{P₁Q₁S₁}` and `T_{P₂Q₂S₂}` is an exact
CP decomposition of `T_{(P₁P₂)(Q₁Q₂)(S₁S₂)}` of rank `R₁ * R₂`. -/
theorem isCPDecomp_kronDecomp {K : Type*} [CommSemiring K]
    {P₁ Q₁ S₁ R₁ P₂ Q₂ S₂ R₂ : ℕ}
    {A₁ : Matrix (Fin P₁ × Fin Q₁) (Fin R₁) K}
    {B₁ : Matrix (Fin Q₁ × Fin S₁) (Fin R₁) K}
    {C₁ : Matrix (Fin S₁ × Fin P₁) (Fin R₁) K}
    {A₂ : Matrix (Fin P₂ × Fin Q₂) (Fin R₂) K}
    {B₂ : Matrix (Fin Q₂ × Fin S₂) (Fin R₂) K}
    {C₂ : Matrix (Fin S₂ × Fin P₂) (Fin R₂) K}
    (h₁ : IsCPDecomp A₁ B₁ C₁) (h₂ : IsCPDecomp A₂ B₂ C₂) :
    IsCPDecomp (kronDecompA A₁ A₂) (kronDecompB B₁ B₂) (kronDecompC C₁ C₂) := by
  rw [isCPDecomp_iff] at h₁ h₂ ⊢
  intro p p' q q' s s'
  have hsum :
      (∑ r : Fin (R₁ * R₂),
        kronDecompA A₁ A₂ (p, q) r * kronDecompB B₁ B₂ (q', s) r *
          kronDecompC C₁ C₂ (s', p') r) =
      (∑ r₁ : Fin R₁,
        A₁ ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm q).1) r₁ *
        B₁ ((finProdFinEquiv.symm q').1, (finProdFinEquiv.symm s).1) r₁ *
        C₁ ((finProdFinEquiv.symm s').1, (finProdFinEquiv.symm p').1) r₁) *
      (∑ r₂ : Fin R₂,
        A₂ ((finProdFinEquiv.symm p).2, (finProdFinEquiv.symm q).2) r₂ *
        B₂ ((finProdFinEquiv.symm q').2, (finProdFinEquiv.symm s).2) r₂ *
        C₂ ((finProdFinEquiv.symm s').2, (finProdFinEquiv.symm p').2) r₂) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    simp only [kronDecompA_apply, kronDecompB_apply, kronDecompC_apply, Equiv.symm_apply_apply]
    ring
  rw [hsum, h₁, h₂]
  have hp : p = p' ↔ (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p').1 ∧
      (finProdFinEquiv.symm p).2 = (finProdFinEquiv.symm p').2 := by
    rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
  have hq : q = q' ↔ (finProdFinEquiv.symm q).1 = (finProdFinEquiv.symm q').1 ∧
      (finProdFinEquiv.symm q).2 = (finProdFinEquiv.symm q').2 := by
    rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
  have hs : s = s' ↔ (finProdFinEquiv.symm s).1 = (finProdFinEquiv.symm s').1 ∧
      (finProdFinEquiv.symm s).2 = (finProdFinEquiv.symm s').2 := by
    rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
  by_cases h1 : p = p' ∧ q = q' ∧ s = s'
  · rcases h1 with ⟨rfl, rfl, rfl⟩
    simp
  · simp only [h1, ↓reduceIte]
    by_cases hleft : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p').1 ∧
        (finProdFinEquiv.symm q).1 = (finProdFinEquiv.symm q').1 ∧
        (finProdFinEquiv.symm s).1 = (finProdFinEquiv.symm s').1
    · have hright : ¬ ((finProdFinEquiv.symm p).2 = (finProdFinEquiv.symm p').2 ∧
          (finProdFinEquiv.symm q).2 = (finProdFinEquiv.symm q').2 ∧
          (finProdFinEquiv.symm s).2 = (finProdFinEquiv.symm s').2) := by
        intro hr
        apply h1
        exact ⟨hp.mpr ⟨hleft.1, hr.1⟩, hq.mpr ⟨hleft.2.1, hr.2.1⟩, hs.mpr ⟨hleft.2.2, hr.2.2⟩⟩
      simp only [hleft, hright, ↓reduceIte, mul_zero]
    · simp only [hleft, ↓reduceIte, zero_mul]

/-- Multiplicativity of the signature under Kronecker products of CP decompositions. -/
theorem signature_kronDecomp {K : Type*} [CommSemiring K]
    {P₁ Q₁ S₁ R₁ P₂ Q₂ S₂ R₂ : ℕ}
    (A₁ : Matrix (Fin P₁ × Fin Q₁) (Fin R₁) K)
    (B₁ : Matrix (Fin Q₁ × Fin S₁) (Fin R₁) K)
    (C₁ : Matrix (Fin S₁ × Fin P₁) (Fin R₁) K)
    (A₂ : Matrix (Fin P₂ × Fin Q₂) (Fin R₂) K)
    (B₂ : Matrix (Fin Q₂ × Fin S₂) (Fin R₂) K)
    (C₂ : Matrix (Fin S₂ × Fin P₂) (Fin R₂) K)
    (r₁ : Fin R₁) (r₂ : Fin R₂) :
    signature (kronDecompA A₁ A₂) (kronDecompB B₁ B₂) (kronDecompC C₁ C₂)
        (finProdFinEquiv (r₁, r₂)) =
      signature A₁ B₁ C₁ r₁ * signature A₂ B₂ C₂ r₂ := by
  simp only [signature_apply, auxF_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := S₁) (n := S₂))]
  simp_rw [← Equiv.sum_comp (finProdFinEquiv (m := P₁) (n := P₂)),
    ← Equiv.sum_comp (finProdFinEquiv (m := Q₁) (n := Q₂))]
  simp only [Fintype.sum_prod_type, kronDecompA_apply, kronDecompB_apply, kronDecompC_apply,
    Equiv.symm_apply_apply]
  trans (∑ s₁ : Fin S₁, ∑ p₁ : Fin P₁, ∑ q₁ : Fin Q₁,
      ∑ s₂ : Fin S₂, ∑ p₂ : Fin P₂, ∑ q₂ : Fin Q₂,
        (A₁ (p₁, q₁) r₁ * B₁ (q₁, s₁) r₁ * C₁ (s₁, p₁) r₁) *
        (A₂ (p₂, q₂) r₂ * B₂ (q₂, s₂) r₂ * C₂ (s₂, p₂) r₂))
  · refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    trans (∑ s₂ : Fin S₂, ∑ q₁ : Fin Q₁, ∑ p₂ : Fin P₂, ∑ q₂ : Fin Q₂,
        A₁ (p₁, q₁) r₁ * A₂ (p₂, q₂) r₂ * (B₁ (q₁, s₁) r₁ * B₂ (q₂, s₂) r₂) *
          (C₁ (s₁, p₁) r₁ * C₂ (s₂, p₂) r₂))
    · refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦
        Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ by ring
  · refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun p₁ _ ↦
      Finset.sum_congr rfl fun q₁ _ ↦ ?_
    simp only [Finset.mul_sum]

private lemma exists_eq_mul_rank {K : Type*} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) :
    ∃ (U : Matrix (Fin m) (Fin M.rank) K) (V : Matrix (Fin M.rank) (Fin n) K), M = U * V := by
  let b := Module.finBasis K (LinearMap.range M.mulVecLin)
  let U : Matrix (Fin m) (Fin M.rank) K := Matrix.of fun i k ↦ (b k).1 i
  let V : Matrix (Fin M.rank) (Fin n) K := Matrix.of fun k j ↦
    b.repr ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ k
  refine ⟨U, V, ?_⟩
  ext i j
  have hrep := congrArg (fun v : LinearMap.range M.mulVecLin ↦ v.1 i)
    (b.sum_repr ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩)
  have hcol : M.mulVecLin (Pi.single j 1) i = M i j := by
    simp [Matrix.mulVec_single]
  dsimp only at hrep
  rw [hcol] at hrep
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hrep
  rw [← hrep]
  simp only [Matrix.mul_apply, U, V, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma rank_kronecker_eq {K : Type*} [Field K] {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin n₁) K) (M₂ : Matrix (Fin m₂) (Fin n₂) K) :
    (M₁ ⊗ₖ M₂).rank = M₁.rank * M₂.rank := by
  obtain ⟨r₁, hr₁, U₁, V₁, hM₁⟩ :
      ∃ (r₁ : ℕ), M₁.rank = r₁ ∧
        ∃ (U₁ : Matrix (Fin m₁) (Fin r₁) K) (V₁ : Matrix (Fin r₁) (Fin n₁) K), M₁ = U₁ * V₁ :=
    ⟨M₁.rank, rfl, exists_eq_mul_rank M₁⟩
  obtain ⟨r₂, hr₂, U₂, V₂, hM₂⟩ :
      ∃ (r₂ : ℕ), M₂.rank = r₂ ∧
        ∃ (U₂ : Matrix (Fin m₂) (Fin r₂) K) (V₂ : Matrix (Fin r₂) (Fin n₂) K), M₂ = U₂ * V₂ :=
    ⟨M₂.rank, rfl, exists_eq_mul_rank M₂⟩
  rw [hr₁, hr₂]
  have hEq : M₁ ⊗ₖ M₂ = (U₁ ⊗ₖ U₂) * (V₁ ⊗ₖ V₂) := by
    rw [hM₁, hM₂, Matrix.mul_kronecker_mul]
  apply le_antisymm
  · rw [hEq]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (U₁ ⊗ₖ U₂))
  · have hU₁ : U₁.rank = r₁ := by
      apply le_antisymm (by simpa using Matrix.rank_le_card_width U₁)
      calc
        r₁ = M₁.rank := hr₁.symm
        _ = (U₁ * V₁).rank := congrArg Matrix.rank hM₁
        _ ≤ U₁.rank := Matrix.rank_mul_le_left U₁ V₁
    have hV₁ : V₁.rank = r₁ := by
      apply le_antisymm (by simpa using Matrix.rank_le_card_height V₁)
      calc
        r₁ = M₁.rank := hr₁.symm
        _ = (U₁ * V₁).rank := congrArg Matrix.rank hM₁
        _ ≤ V₁.rank := Matrix.rank_mul_le_right U₁ V₁
    have hU₂ : U₂.rank = r₂ := by
      apply le_antisymm (by simpa using Matrix.rank_le_card_width U₂)
      calc
        r₂ = M₂.rank := hr₂.symm
        _ = (U₂ * V₂).rank := congrArg Matrix.rank hM₂
        _ ≤ U₂.rank := Matrix.rank_mul_le_left U₂ V₂
    have hV₂ : V₂.rank = r₂ := by
      apply le_antisymm (by simpa using Matrix.rank_le_card_height V₂)
      calc
        r₂ = M₂.rank := hr₂.symm
        _ = (U₂ * V₂).rank := congrArg Matrix.rank hM₂
        _ ≤ V₂.rank := Matrix.rank_mul_le_right U₂ V₂
    have hex_left : ∀ {m r : ℕ} (U : Matrix (Fin m) (Fin r) K),
        U.rank = r → ∃ L : Matrix (Fin r) (Fin m) K, L * U = 1 := by
      intro m r U hU
      have hinj : Function.Injective U.mulVecLin := by
        rw [← LinearMap.ker_eq_bot]
        have hrk := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
        rw [← Matrix.rank, hU, Module.finrank_fin_fun] at hrk
        have hker : Module.finrank K (LinearMap.ker U.mulVecLin) = 0 := by omega
        exact Submodule.finrank_eq_zero.mp hker
      obtain ⟨g, hg⟩ := U.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
      refine ⟨LinearMap.toMatrix' g, ?_⟩
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      exact hg
    have hex_right : ∀ {r n : ℕ} (V : Matrix (Fin r) (Fin n) K),
        V.rank = r → ∃ R : Matrix (Fin n) (Fin r) K, V * R = 1 := by
      intro r n V hV
      have hVt : Vᵀ.rank = r := by rwa [Matrix.rank_transpose]
      obtain ⟨L, hL⟩ := hex_left Vᵀ hVt
      refine ⟨Lᵀ, ?_⟩
      have := congrArg Matrix.transpose hL
      simpa [Matrix.transpose_mul] using this
    obtain ⟨L₁, hL₁⟩ := hex_left U₁ hU₁
    obtain ⟨L₂, hL₂⟩ := hex_left U₂ hU₂
    obtain ⟨R₁, hR₁⟩ := hex_right V₁ hV₁
    obtain ⟨R₂, hR₂⟩ := hex_right V₂ hV₂
    have hid : (L₁ ⊗ₖ L₂) * (M₁ ⊗ₖ M₂) * (R₁ ⊗ₖ R₂) =
        (1 : Matrix (Fin r₁ × Fin r₂) (Fin r₁ × Fin r₂) K) := by
      rw [hM₁, hM₂, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_assoc, hL₁, Matrix.one_mul, hR₁,
        ← Matrix.mul_assoc, hL₂, Matrix.one_mul, hR₂, Matrix.one_kronecker_one]
    have hcard :
        (1 : Matrix (Fin r₁ × Fin r₂) (Fin r₁ × Fin r₂) K).rank = r₁ * r₂ := by
      rw [Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc
      r₁ * r₂
        = ((L₁ ⊗ₖ L₂) * (M₁ ⊗ₖ M₂) * (R₁ ⊗ₖ R₂)).rank := by rw [hid, hcard]
      _ ≤ ((L₁ ⊗ₖ L₂) * (M₁ ⊗ₖ M₂)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (M₁ ⊗ₖ M₂).rank := Matrix.rank_mul_le_right _ _

/-- Multiplicativity of factor-`A` rank signatures under Kronecker products. -/
theorem rankSignatureA_kronDecomp {K : Type*} [Field K]
    {P₁ Q₁ R₁ P₂ Q₂ R₂ : ℕ}
    (A₁ : Matrix (Fin P₁ × Fin Q₁) (Fin R₁) K)
    (A₂ : Matrix (Fin P₂ × Fin Q₂) (Fin R₂) K)
    (r₁ : Fin R₁) (r₂ : Fin R₂) :
    rankSignatureA (kronDecompA A₁ A₂) (finProdFinEquiv (r₁, r₂)) =
      rankSignatureA A₁ r₁ * rankSignatureA A₂ r₂ := by
  rw [rankSignatureA_eq, rankSignatureA_eq, rankSignatureA_eq]
  have hsub :
      sliceA (kronDecompA A₁ A₂) (finProdFinEquiv (r₁, r₂)) =
        (sliceA A₁ r₁ ⊗ₖ sliceA A₂ r₂).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext q p
    simp [sliceA_apply, kronDecompA_apply, Matrix.kroneckerMap_apply]
  rw [hsub, Matrix.rank_submatrix, rank_kronecker_eq]

/-- Multiplicativity of factor-`B` rank signatures under Kronecker products. -/
theorem rankSignatureB_kronDecomp {K : Type*} [Field K]
    {Q₁ S₁ R₁ Q₂ S₂ R₂ : ℕ}
    (B₁ : Matrix (Fin Q₁ × Fin S₁) (Fin R₁) K)
    (B₂ : Matrix (Fin Q₂ × Fin S₂) (Fin R₂) K)
    (r₁ : Fin R₁) (r₂ : Fin R₂) :
    rankSignatureB (kronDecompB B₁ B₂) (finProdFinEquiv (r₁, r₂)) =
      rankSignatureB B₁ r₁ * rankSignatureB B₂ r₂ := by
  rw [rankSignatureB_eq, rankSignatureB_eq, rankSignatureB_eq]
  have hsub :
      sliceB (kronDecompB B₁ B₂) (finProdFinEquiv (r₁, r₂)) =
        (sliceB B₁ r₁ ⊗ₖ sliceB B₂ r₂).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext s q
    simp [sliceB_apply, kronDecompB_apply, Matrix.kroneckerMap_apply]
  rw [hsub, Matrix.rank_submatrix, rank_kronecker_eq]

/-- Multiplicativity of factor-`C` rank signatures under Kronecker products. -/
theorem rankSignatureC_kronDecomp {K : Type*} [Field K]
    {S₁ P₁ R₁ S₂ P₂ R₂ : ℕ}
    (C₁ : Matrix (Fin S₁ × Fin P₁) (Fin R₁) K)
    (C₂ : Matrix (Fin S₂ × Fin P₂) (Fin R₂) K)
    (r₁ : Fin R₁) (r₂ : Fin R₂) :
    rankSignatureC (kronDecompC C₁ C₂) (finProdFinEquiv (r₁, r₂)) =
      rankSignatureC C₁ r₁ * rankSignatureC C₂ r₂ := by
  rw [rankSignatureC_eq, rankSignatureC_eq, rankSignatureC_eq]
  have hsub :
      sliceC (kronDecompC C₁ C₂) (finProdFinEquiv (r₁, r₂)) =
        (sliceC C₁ r₁ ⊗ₖ sliceC C₂ r₂).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext p s
    simp [sliceC_apply, kronDecompC_apply, Matrix.kroneckerMap_apply]
  rw [hsub, Matrix.rank_submatrix, rank_kronecker_eq]

/-- Nonzero scalar multiplication preserves matrix rank over a field. -/
theorem rank_smul_of_ne_zero {K : Type*} [Field K] {m n : ℕ} {c : K} (hc : c ≠ 0)
    (M : Matrix (Fin m) (Fin n) K) :
    (c • M).rank = M.rank := by
  have hU : IsUnit (Matrix.diagonal (fun _ : Fin m ↦ c)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    simpa using (isUnit_iff_ne_zero.mpr hc).pow m
  let U : GL (Fin m) K := hU.unit
  have hEq : c • M = U.val * M := by
    ext i j
    simp [U, Matrix.diagonal_mul]
  rw [hEq]
  exact rank_mul_gl_left U M

/-- Lower bound `k ≤ M.rank` from a `k × k` submatrix with nonzero determinant. -/
theorem rank_ge_of_submatrix_det_ne_zero {K : Type*} [Field K] {m n k : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (f : Fin k → Fin m) (g : Fin k → Fin n)
    (hdet : (M.submatrix f g).det ≠ 0) :
    k ≤ M.rank := by
  let P : Matrix (Fin k) (Fin m) K := Matrix.of fun i a ↦ if a = f i then 1 else 0
  let Q : Matrix (Fin n) (Fin k) K := Matrix.of fun b j ↦ if b = g j then 1 else 0
  have hsub : M.submatrix f g = P * M * Q := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, Q, Matrix.of_apply]
    rw [Finset.sum_eq_single (g j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (f i)]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ (f i)) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ (g j)) h
  have hunit : IsUnit (M.submatrix f g).det := isUnit_iff_ne_zero.mpr hdet
  have hrank : (M.submatrix f g).rank = k := by
    have hinv : (M.submatrix f g)⁻¹ * (M.submatrix f g) = 1 := Matrix.nonsing_inv_mul _ hunit
    apply le_antisymm (by simpa using Matrix.rank_le_card_width (M.submatrix f g))
    calc
      k = (1 : Matrix (Fin k) (Fin k) K).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = ((M.submatrix f g)⁻¹ * (M.submatrix f g)).rank := by rw [hinv]
      _ ≤ (M.submatrix f g).rank := Matrix.rank_mul_le_right _ _
  calc
    k = (P * M * Q).rank := by rw [← hsub, hrank]
    _ ≤ (P * M).rank := Matrix.rank_mul_le_left _ _
    _ ≤ M.rank := Matrix.rank_mul_le_right _ _

/-- A matrix with a nonzero pivot `M i₀ j₀ ≠ 0` whose entries satisfy
`M i j * M i₀ j₀ = M i j₀ * M i₀ j` has rank `1`. -/
theorem rank_eq_one_of_proportional {K : Type*} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (i₀ : Fin m) (j₀ : Fin n)
    (hpiv : M i₀ j₀ ≠ 0)
    (hprop : ∀ i j, M i j * M i₀ j₀ = M i j₀ * M i₀ j) :
    M.rank = 1 := by
  apply le_antisymm
  · let u : Matrix (Fin m) (Fin 1) K := Matrix.of fun i _ ↦ M i j₀
    let v : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j ↦ (M i₀ j₀)⁻¹ * M i₀ j
    have hfac : M = u * v := by
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_one, u, v, Matrix.of_apply]
      have h := hprop i j
      calc
        M i j = (M i j * M i₀ j₀) * (M i₀ j₀)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hpiv, mul_one]
        _ = (M i j₀ * M i₀ j) * (M i₀ j₀)⁻¹ := by rw [h]
        _ = M i j₀ * ((M i₀ j₀)⁻¹ * M i₀ j) := by ring
    rw [hfac]
    exact (Matrix.rank_mul_le_left u v).trans (by simpa using Matrix.rank_le_card_width u)
  · exact rank_ge_of_submatrix_det_ne_zero M (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ j₀) (by
      simpa [Matrix.det_fin_one] using hpiv)

/-- A `3 × 3` matrix with zero determinant and a nonsingular `2 × 2` minor has rank `2`. -/
theorem rank_eq_two_of_det_zero_and_minor {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) (hdet0 : M.det = 0)
    (f g : Fin 2 → Fin 3) (hminor : (M.submatrix f g).det ≠ 0) :
    M.rank = 2 := by
  have hge : 2 ≤ M.rank := rank_ge_of_submatrix_det_ne_zero M f g hminor
  have hle : M.rank ≤ 3 := by simpa using Matrix.rank_le_card_width M
  have hne3 : M.rank ≠ 3 := by
    intro h3
    have hinj : Function.Injective M.mulVecLin := by
      rw [← LinearMap.ker_eq_bot]
      have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [← Matrix.rank, h3, Module.finrank_fin_fun] at hrk
      have hker : Module.finrank K (LinearMap.ker M.mulVecLin) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hker
    obtain ⟨gLin, hg⟩ := M.mulVecLin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hinj)
    have hmul : LinearMap.toMatrix' gLin * M = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      exact hg
    have hdet1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hdet0, mul_zero, Matrix.det_one] at hdet1
    exact zero_ne_one hdet1
  omega

/-- An `m × 3` matrix with a nonsingular `3 × 3` submatrix has rank `3`. -/
theorem rank_eq_three_of_minor_cols {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin m) (Fin 3) K) (f : Fin 3 → Fin m) (g : Fin 3 → Fin 3)
    (hminor : (M.submatrix f g).det ≠ 0) :
    M.rank = 3 :=
  le_antisymm (by simpa using Matrix.rank_le_card_width M)
    (rank_ge_of_submatrix_det_ne_zero M f g hminor)

/-- A `3 × n` matrix with a nonsingular `3 × 3` submatrix has rank `3`. -/
theorem rank_eq_three_of_minor_rows {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin 3) (Fin n) K) (f : Fin 3 → Fin 3) (g : Fin 3 → Fin n)
    (hminor : (M.submatrix f g).det ≠ 0) :
    M.rank = 3 :=
  le_antisymm (by simpa using Matrix.rank_le_card_height M)
    (rank_ge_of_submatrix_det_ne_zero M f g hminor)

end RankBasesAndSymmetry

end Papers.arxiv_2104_05323
