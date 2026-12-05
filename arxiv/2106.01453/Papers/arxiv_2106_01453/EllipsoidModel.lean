module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Chen, Jean-Bernard Lasserre, Victor
   Magron, and Edouard Pauwels, "Semialgebraic Representation of Monotone Deep Equilibrium Models
   and Applications to Certification", arXiv:2106.01453 (v1), https://arxiv.org/abs/2106.01453.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01453.MonDEQ
public import Papers.arxiv_2106_01453.POP

import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Ellipsoid Model for Monotone Deep Equilibrium Networks (`EllipMON`)

Formalization of Section 3.3 (`Ellipsoid Model`), the Ellipsoid-model PSD matrix
dimension in Table 1, and Appendix A.3 (`Proof of Lemma \ref{ellipmon}`) of Tong Chen,
Jean-Bernard Lasserre, Victor Magron, and Edouard Pauwels,
*Semialgebraic Representation of Monotone Deep Equilibrium Models and Applications to Certification*
(`arXiv:2106.01453v1`):

1. **Output Ellipsoids and Outer-Approximation Feasibility (`\eqref{ellippop}`)**:
   `outputEllipsoid Q b = {ξ | lpNorm 2 (Q *ᵥ ξ + b) ≤ 1}` and outer-approximation feasibility
   `IsEllipPopFeasible N q x₀ ε Q b` (`N.eval '' lpBall q x₀ ε ⊆ outputEllipsoid Q b`).
2. **Order-1 Putinar SOS Relaxation (`\eqref{ellipsos}`)**:
   polynomial blocks `ellipF1Poly`, `ellipF2PolyL2`, `ellipF2PolyLInfty`, `ellipF3Poly`,
   `ellipF4Poly`, `ellipF5Poly`, certificate predicates `IsEllipSOSCertL2` and
   `IsEllipSOSCertLInfty`, and soundness (`isEllipPopFeasible_of_isEllipSOSCertL2`,
   `isEllipPopFeasible_of_isEllipSOSCertLInfty`).
3. **Gram-Matrix SDP Equivalence (`Lemma \ref{ellipmon}`, `\eqref{ellipsdp}`)**:
   monomial-basis bijection `ellipBasisEquiv`, symmetric `(Fin p₀ ⊕ Fin p) ⊕ Unit` Gram matrices
   `ellipM1`, `ellipM2L2`, `ellipM2LInfty`, `ellipM3`, `ellipM4`, `ellipM5`, exact quadratic-form
   identities, and the degree-1 Gram-matrix SDP equivalence
   `isEllipSOSCertL2_iff_neg_symm_posSemidef` / `isEllipSOSCertLInfty_iff_neg_symm_posSemidef`.
4. **Schur-Complement LMI and ReLU Slope-Restriction Matrix `M₆` (Appendix A.3)**:
   rank-`K` factorization `ellipM1 = Lᵀ * L + diag(0, 0, -1)`, block Schur-complement LMI
   equivalence `ellipSchurLMI_iff_neg_symm_posSemidef`, slope-restriction matrix `ellipM6`,
   nonnegativity on ReLU fixed points (`dotProduct_mulVec_ellipM6_nonneg`), and soundness of
   `0 ≤ -(M + M₆)`.
5. **Certification Criterion, 2D Projection Theorem, Table 1 Dimension & Concrete Witness**:
   `ellipWorstGap`, `isEpsRobust_of_ellipWorstGap_neg_of_posDef`, 2D subspace projection
   characterization `ellipProj_below_line_iff`, Table 1 PSD matrix size `1 + p₀ + p`
   (`card_ellipGramIndex`), and a non-degenerate `MonDEQ 2 2 2` certification witness.

## Main declarations

- `outputEllipsoid`, `IsEllipPopFeasible`, `isClosed_outputEllipsoid`, `convex_outputEllipsoid`,
  `isCompact_outputEllipsoid_of_posDef`.
- `ellipAffinePoly`, `ellipF1Poly`, `ellipF2PolyL2`, `ellipF2PolyLInfty`, `ellipF3Poly`,
  `ellipF4Poly`, `ellipF5Poly`, `IsEllipSOSCertL2`, `IsEllipSOSCertLInfty`,
  `isEllipPopFeasible_of_isEllipSOSCertL2`, `isEllipPopFeasible_of_isEllipSOSCertLInfty`.
- `ellipBasisVec`, `ellipBasisEquiv`, `ellipL`, `ellipM1`, `ellipM2L2`, `ellipM2LInfty`,
  `ellipM3`, `ellipM4`, `ellipM5`, `ellipML2`, `ellipMLInfty`,
  `isEllipSOSCertL2_iff_neg_symm_posSemidef`, `isEllipSOSCertLInfty_iff_neg_symm_posSemidef`.
- `ellipNLinL2`, `ellipNLinLInfty`, `ellipSchurLMI_iff_neg_symm_posSemidef`, `ellipSlopeT`,
  `ellipSlopeCongruence`, `ellipSlopeMiddle`, `ellipM6`, `dotProduct_mulVec_ellipM6_nonneg`,
  `isEllipPopFeasible_of_neg_add_ellipM6_posSemidef_l2`,
  `isEllipPopFeasible_of_neg_add_ellipM6_posSemidef_linfty`.
- `ellipWorstGap`, `ellipWorstGap_lt_zero_iff_of_posDef`, `isEpsRobust_of_ellip_forall_lt`,
  `isEpsRobust_of_ellipWorstGap_neg`, `isEpsRobust_of_ellipWorstGap_neg_of_posDef`,
  `ellipProj2D`, `ellipDiagLine`, `ellipStrictlyBelowLine`, `ellipProj_below_line_iff`,
  `isEpsRobust_of_ellipProj_below_line`, `card_ellipGramIndex`,
  `witnessEllipQ`, `witnessEllipB`, `witnessMonDEQ_isEllipPopFeasible`,
  `witnessMonDEQ_isEpsRobust_of_ellip`.

## Source correspondence

Corresponds to `monDEQ.tex` (`arXiv:2106.01453v1`):
- Section 3.3, `\eqref{ellippop}` (lines 193–196): `outputEllipsoid`, `IsEllipPopFeasible`.
- Section 3.3, `\eqref{ellipsos}` (lines 200–206): `ellipF1Poly`, `ellipF2PolyL2`,
  `ellipF2PolyLInfty`, `ellipF3Poly`, `ellipF4Poly`, `ellipF5Poly`, `IsEllipSOSCertL2`,
  `IsEllipSOSCertLInfty`, `isEllipPopFeasible_of_isEllipSOSCertL2`,
  `isEllipPopFeasible_of_isEllipSOSCertLInfty`.
- Section 3.3, Lemma `\ref{ellipmon}` and `\eqref{ellipsdp}` (lines 207–214) & Appendix A.3
  (`\label{ellipsoid}`, lines 430–493): `ellipM1`, `ellipM2L2`, `ellipM2LInfty`, `ellipM3`,
  `ellipM4`, `ellipM5`, `ellipML2`, `ellipMLInfty`, `isEllipSOSCertL2_iff_neg_symm_posSemidef`,
  `isEllipSOSCertLInfty_iff_neg_symm_posSemidef`, `ellipSchurLMI_iff_neg_symm_posSemidef`,
  `ellipM6`, `dotProduct_mulVec_ellipM6_nonneg`,
  `isEllipPopFeasible_of_neg_add_ellipM6_posSemidef_l2`,
  `isEllipPopFeasible_of_neg_add_ellipM6_posSemidef_linfty`.
- Section 3.3, Certification criterion & 2D projection geometry (lines 215–221):
  `ellipWorstGap`, `isEpsRobust_of_ellipWorstGap_neg`,
  `isEpsRobust_of_ellipWorstGap_neg_of_posDef`, `ellipProj2D`, `ellipDiagLine`,
  `ellipStrictlyBelowLine`, `ellipProj_below_line_iff`, `isEpsRobust_of_ellipProj_below_line`.
- Section 3.4, Table 1 (`\label{table_sum}`, lines 225–237): `card_ellipGramIndex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2106_01453.MonDEQ

open MvPolynomial Set
open scoped Matrix MatrixOrder

/-! ### Output Ellipsoids and Outer-Approximation Feasibility (`\eqref{ellippop}`) -/

section OutputEllipsoid

/-- Output ellipsoid `𝒞 = {ξ ∈ ℝ^K | ‖Q ξ + b‖₂ ≤ 1}` in `\eqref{ellippop}`. -/
def outputEllipsoid {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) : Set (Fin K → ℝ) :=
  {ξ | lpNorm 2 (Q *ᵥ ξ + b) ≤ 1}

theorem outputEllipsoid_def {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) :
    outputEllipsoid Q b = {ξ | lpNorm 2 (Q *ᵥ ξ + b) ≤ 1} := rfl

@[simp, grind =] theorem mem_outputEllipsoid_iff {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    {b ξ : Fin K → ℝ} : ξ ∈ outputEllipsoid Q b ↔ lpNorm 2 (Q *ᵥ ξ + b) ≤ 1 := Iff.rfl

theorem mem_outputEllipsoid_iff_sq {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ} {b ξ : Fin K → ℝ} :
    ξ ∈ outputEllipsoid Q b ↔ lpNorm 2 (Q *ᵥ ξ + b) ^ 2 ≤ 1 := by
  rw [mem_outputEllipsoid_iff]
  exact ⟨fun h ↦ by nlinarith [lpNorm_nonneg 2 (Q *ᵥ ξ + b)],
    fun h ↦ by nlinarith [lpNorm_nonneg 2 (Q *ᵥ ξ + b)]⟩

theorem mem_outputEllipsoid_iff_sum_sq {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ} {b ξ : Fin K → ℝ} :
    ξ ∈ outputEllipsoid Q b ↔ ∑ k : Fin K, (Q *ᵥ ξ + b) k ^ 2 ≤ 1 := by
  rw [mem_outputEllipsoid_iff_sq, lpNorm_two,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

theorem isClosed_outputEllipsoid {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) :
    IsClosed (outputEllipsoid Q b) := by
  have hlin : Continuous (fun ξ : Fin K → ℝ ↦ Q *ᵥ ξ + b) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin Q)).add continuous_const
  exact isClosed_le ((continuous_lpNorm 2).comp hlin) continuous_const

theorem convex_outputEllipsoid {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) :
    Convex ℝ (outputEllipsoid Q b) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ u v hu hv huv
  rw [mem_outputEllipsoid_iff] at hξ₁ hξ₂ ⊢
  have hsplit : Q *ᵥ (u • ξ₁ + v • ξ₂) + b = u • (Q *ᵥ ξ₁ + b) + v • (Q *ᵥ ξ₂ + b) := by
    ext k
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc u * (Q *ᵥ ξ₁) k + v * (Q *ᵥ ξ₂) k + b k
        = u * (Q *ᵥ ξ₁) k + v * (Q *ᵥ ξ₂) k + (u + v) * b k := by rw [huv, one_mul]
      _ = u * ((Q *ᵥ ξ₁) k + b k) + v * ((Q *ᵥ ξ₂) k + b k) := by ring
  rw [hsplit]
  have h2 : (1 : WithTop ℕ) ≤ 2 := by decide
  calc lpNorm 2 (u • (Q *ᵥ ξ₁ + b) + v • (Q *ᵥ ξ₂ + b))
      ≤ lpNorm 2 (u • (Q *ᵥ ξ₁ + b)) + lpNorm 2 (v • (Q *ᵥ ξ₂ + b)) := lpNorm_add_le h2 _ _
    _ = u * lpNorm 2 (Q *ᵥ ξ₁ + b) + v * lpNorm 2 (Q *ᵥ ξ₂ + b) := by
        rw [lpNorm_smul, lpNorm_smul, abs_of_nonneg hu, abs_of_nonneg hv]
    _ ≤ u * 1 + v * 1 := by gcongr
    _ = 1 := by linarith

/-- Outer-approximation feasibility in `\eqref{ellippop}`: `N.eval '' lpBall q x₀ ε ⊆
outputEllipsoid Q b`. -/
def IsEllipPopFeasible {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ)
    (x₀ : Fin p₀ → ℝ) (ε : ℝ) (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) : Prop :=
  N.eval '' lpBall q x₀ ε ⊆ outputEllipsoid Q b

theorem isEllipPopFeasible_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ)
    (x₀ : Fin p₀ → ℝ) (ε : ℝ) (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) :
    IsEllipPopFeasible N q x₀ ε Q b = (N.eval '' lpBall q x₀ ε ⊆ outputEllipsoid Q b) := rfl

@[simp, grind =] theorem isEllipPopFeasible_iff {p₀ p K : ℕ} {N : MonDEQ p₀ p K}
    {q : WithTop ℕ} {x₀ : Fin p₀ → ℝ} {ε : ℝ} {Q : Matrix (Fin K) (Fin K) ℝ} {b : Fin K → ℝ} :
    IsEllipPopFeasible N q x₀ ε Q b ↔ ∀ x ∈ lpBall q x₀ ε, N.eval x ∈ outputEllipsoid Q b :=
  Set.image_subset_iff

end OutputEllipsoid

/-! ### Order-1 Putinar SOS Relaxation (`\eqref{ellipsos}`) -/

section PutinarRelaxation

/-- Affine pre-activation polynomial `(W z + U x + u)_i` on `Fin p₀ ⊕ Fin p`. -/
def ellipAffinePoly {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (i : Fin p) :
    MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  (∑ j : Fin p, MvPolynomial.C (N.W i j) * X (.inr j)) +
    (∑ j : Fin p₀, MvPolynomial.C (N.U i j) * X (.inl j)) + MvPolynomial.C (N.u i)

theorem ellipAffinePoly_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (i : Fin p) :
    ellipAffinePoly N i =
      (∑ j : Fin p, MvPolynomial.C (N.W i j) * X (.inr j)) +
        (∑ j : Fin p₀, MvPolynomial.C (N.U i j) * X (.inl j)) + MvPolynomial.C (N.u i) := rfl

@[simp] theorem eval_ellipAffinePoly {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (i : Fin p)
    (w : Fin p₀ ⊕ Fin p → ℝ) :
    MvPolynomial.eval w (ellipAffinePoly N i) =
      (N.W *ᵥ (w ∘ Sum.inr) + N.U *ᵥ (w ∘ Sum.inl) + N.u) i := by
  simp [ellipAffinePoly_def, Matrix.mulVec, dotProduct]

private lemma ellip_readout_entry {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (z : Fin p → ℝ) (k : Fin K) :
    (∑ j : Fin p, (Q * N.C) k j * z j) + (Q *ᵥ N.c + b) k =
      (Q *ᵥ (N.C *ᵥ z + N.c) + b) k := by
  have h1 : (∑ j : Fin p, (Q * N.C) k j * z j) = ((Q * N.C) *ᵥ z) k := rfl
  rw [h1, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_add, Pi.add_apply]
  ring

/-- Output ellipsoid polynomial `f₁(x, z) = ‖Q (C z + c) + b‖₂² - 1` from Appendix A.3. -/
def ellipF1Poly {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (Q : Matrix (Fin K) (Fin K) ℝ)
    (b : Fin K → ℝ) : MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  ∑ k : Fin K, (∑ j : Fin p, MvPolynomial.C ((Q * N.C) k j) * X (.inr j) +
    MvPolynomial.C ((Q *ᵥ N.c + b) k)) ^ 2 - 1

theorem ellipF1Poly_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (Q : Matrix (Fin K) (Fin K) ℝ)
    (b : Fin K → ℝ) :
    ellipF1Poly N Q b = ∑ k : Fin K, (∑ j : Fin p, MvPolynomial.C ((Q * N.C) k j) * X (.inr j) +
      MvPolynomial.C ((Q *ᵥ N.c + b) k)) ^ 2 - 1 := rfl

@[simp] theorem eval_ellipF1Poly {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (ellipF1Poly N Q b) =
      lpNorm 2 (Q *ᵥ (N.C *ᵥ z + N.c) + b) ^ 2 - 1 := by
  rw [ellipF1Poly_def, lpNorm_two, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [map_sub, map_sum, map_pow, map_add, map_mul, eval_C, eval_X, Sum.elim_inr, map_one]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ellip_readout_entry]

/-- $L_2$ input-ball multiplier polynomial `f₂(x, z) = σ₁ (ε² - ‖x - x₀‖₂²)` from Appendix A.3. -/
def ellipF2PolyL2 (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε σ₁ : ℝ) :
    MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  MvPolynomial.C σ₁ *
    (MvPolynomial.C (ε ^ 2) - ∑ j : Fin p₀, (X (.inl j) - MvPolynomial.C (x₀ j)) ^ 2)

theorem ellipF2PolyL2_def (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε σ₁ : ℝ) :
    ellipF2PolyL2 p₀ p x₀ ε σ₁ =
      MvPolynomial.C σ₁ *
        (MvPolynomial.C (ε ^ 2) - ∑ j : Fin p₀, (X (.inl j) - MvPolynomial.C (x₀ j)) ^ 2) := rfl

@[simp] theorem eval_ellipF2PolyL2 (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε σ₁ : ℝ) (x : Fin p₀ → ℝ)
    (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (ellipF2PolyL2 p₀ p x₀ ε σ₁) =
      σ₁ * (ε ^ 2 - ∑ j : Fin p₀, (x j - x₀ j) ^ 2) := by
  simp [ellipF2PolyL2_def]

/-- $L_\infty$ input-box multiplier polynomial `f₂(x, z) = ∑ j, σ₁ j (ε² - (x j - x₀ j)²)` from
Appendix A.3. -/
def ellipF2PolyLInfty (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (σ₁ : Fin p₀ → ℝ) :
    MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  ∑ j : Fin p₀, MvPolynomial.C (σ₁ j) *
    (MvPolynomial.C (ε ^ 2) - (X (.inl j) - MvPolynomial.C (x₀ j)) ^ 2)

theorem ellipF2PolyLInfty_def (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (σ₁ : Fin p₀ → ℝ) :
    ellipF2PolyLInfty p₀ p x₀ ε σ₁ =
      ∑ j : Fin p₀, MvPolynomial.C (σ₁ j) *
        (MvPolynomial.C (ε ^ 2) - (X (.inl j) - MvPolynomial.C (x₀ j)) ^ 2) := rfl

@[simp] theorem eval_ellipF2PolyLInfty (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (σ₁ : Fin p₀ → ℝ)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (ellipF2PolyLInfty p₀ p x₀ ε σ₁) =
      ∑ j : Fin p₀, σ₁ j * (ε ^ 2 - (x j - x₀ j) ^ 2) := by
  simp [ellipF2PolyLInfty_def]

/-- ReLU complementarity polynomial `f₃(x, z) = τᵀ (z (z - W z - U x - u))` from Appendix A.3. -/
def ellipF3Poly {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (τ : Fin p → ℝ) :
    MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  ∑ i : Fin p, MvPolynomial.C (τ i) * (X (.inr i) * (X (.inr i) - ellipAffinePoly N i))

theorem ellipF3Poly_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (τ : Fin p → ℝ) :
    ellipF3Poly N τ =
      ∑ i : Fin p, MvPolynomial.C (τ i) * (X (.inr i) * (X (.inr i) - ellipAffinePoly N i)) := rfl

@[simp] theorem eval_ellipF3Poly {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (τ : Fin p → ℝ)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (ellipF3Poly N τ) =
      ∑ i : Fin p, τ i * (z i * (z i - (N.W *ᵥ z + N.U *ᵥ x + N.u) i)) := by
  simp [ellipF3Poly_def]

/-- ReLU lower-bound polynomial `f₄(x, z) = σ₂ᵀ (z - W z - U x - u)` from Appendix A.3. -/
def ellipF4Poly {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (σ₂ : Fin p → ℝ) :
    MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  ∑ i : Fin p, MvPolynomial.C (σ₂ i) * (X (.inr i) - ellipAffinePoly N i)

theorem ellipF4Poly_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (σ₂ : Fin p → ℝ) :
    ellipF4Poly N σ₂ =
      ∑ i : Fin p, MvPolynomial.C (σ₂ i) * (X (.inr i) - ellipAffinePoly N i) := rfl

@[simp] theorem eval_ellipF4Poly {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (σ₂ : Fin p → ℝ)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (ellipF4Poly N σ₂) =
      ∑ i : Fin p, σ₂ i * (z i - (N.W *ᵥ z + N.U *ᵥ x + N.u) i) := by
  simp [ellipF4Poly_def]

/-- ReLU nonnegativity polynomial `f₅(x, z) = σ₃ᵀ z` from Appendix A.3. -/
def ellipF5Poly (p₀ : ℕ) {p : ℕ} (σ₃ : Fin p → ℝ) : MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  ∑ i : Fin p, MvPolynomial.C (σ₃ i) * X (.inr i)

theorem ellipF5Poly_def (p₀ : ℕ) {p : ℕ} (σ₃ : Fin p → ℝ) :
    ellipF5Poly p₀ σ₃ = ∑ i : Fin p, MvPolynomial.C (σ₃ i) * X (.inr i) := rfl

@[simp] theorem eval_ellipF5Poly (p₀ : ℕ) {p : ℕ} (σ₃ : Fin p → ℝ) (x : Fin p₀ → ℝ)
    (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (ellipF5Poly p₀ σ₃) = ∑ i : Fin p, σ₃ i * z i := by
  simp [ellipF5Poly_def]

/-- Order-1 Putinar SOS certificate (`\eqref{ellipsos}` with `d = 1`) for the $L_2$ input ball. -/
def IsEllipSOSCertL2 {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) : Prop :=
  ∃ (σ₀ : MvPolynomial (Fin p₀ ⊕ Fin p) ℝ) (σ₁ : ℝ) (σ₂ σ₃ τ : Fin p → ℝ),
    Optimization.SumOfSquares.IsBoundedDegreeSOS 1 σ₀ ∧
      0 ≤ σ₁ ∧ (∀ i, 0 ≤ σ₂ i) ∧ (∀ i, 0 ≤ σ₃ i) ∧
      -(ellipF1Poly N Q b + ellipF2PolyL2 p₀ p x₀ ε σ₁ + ellipF3Poly N τ +
          ellipF4Poly N σ₂ + ellipF5Poly p₀ σ₃) = σ₀

theorem isEllipSOSCertL2_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) :
    IsEllipSOSCertL2 N x₀ ε Q b =
      (∃ (σ₀ : MvPolynomial (Fin p₀ ⊕ Fin p) ℝ) (σ₁ : ℝ) (σ₂ σ₃ τ : Fin p → ℝ),
        Optimization.SumOfSquares.IsBoundedDegreeSOS 1 σ₀ ∧
          0 ≤ σ₁ ∧ (∀ i, 0 ≤ σ₂ i) ∧ (∀ i, 0 ≤ σ₃ i) ∧
          -(ellipF1Poly N Q b + ellipF2PolyL2 p₀ p x₀ ε σ₁ + ellipF3Poly N τ +
              ellipF4Poly N σ₂ + ellipF5Poly p₀ σ₃) = σ₀) := rfl

@[simp, grind =] theorem isEllipSOSCertL2_iff {p₀ p K : ℕ} {N : MonDEQ p₀ p K}
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} {Q : Matrix (Fin K) (Fin K) ℝ} {b : Fin K → ℝ} :
    IsEllipSOSCertL2 N x₀ ε Q b ↔
      ∃ (σ₀ : MvPolynomial (Fin p₀ ⊕ Fin p) ℝ) (σ₁ : ℝ) (σ₂ σ₃ τ : Fin p → ℝ),
        Optimization.SumOfSquares.IsBoundedDegreeSOS 1 σ₀ ∧
          0 ≤ σ₁ ∧ (∀ i, 0 ≤ σ₂ i) ∧ (∀ i, 0 ≤ σ₃ i) ∧
          -(ellipF1Poly N Q b + ellipF2PolyL2 p₀ p x₀ ε σ₁ + ellipF3Poly N τ +
              ellipF4Poly N σ₂ + ellipF5Poly p₀ σ₃) = σ₀ := Iff.rfl

/-- Order-1 Putinar SOS certificate (`\eqref{ellipsos}` with `d = 1`) for the $L_\infty$ input ball.
-/
def IsEllipSOSCertLInfty {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) : Prop :=
  ∃ (σ₀ : MvPolynomial (Fin p₀ ⊕ Fin p) ℝ) (σ₁ : Fin p₀ → ℝ) (σ₂ σ₃ τ : Fin p → ℝ),
    Optimization.SumOfSquares.IsBoundedDegreeSOS 1 σ₀ ∧
      (∀ j, 0 ≤ σ₁ j) ∧ (∀ i, 0 ≤ σ₂ i) ∧ (∀ i, 0 ≤ σ₃ i) ∧
      -(ellipF1Poly N Q b + ellipF2PolyLInfty p₀ p x₀ ε σ₁ + ellipF3Poly N τ +
          ellipF4Poly N σ₂ + ellipF5Poly p₀ σ₃) = σ₀

theorem isEllipSOSCertLInfty_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) :
    IsEllipSOSCertLInfty N x₀ ε Q b =
      (∃ (σ₀ : MvPolynomial (Fin p₀ ⊕ Fin p) ℝ) (σ₁ : Fin p₀ → ℝ) (σ₂ σ₃ τ : Fin p → ℝ),
        Optimization.SumOfSquares.IsBoundedDegreeSOS 1 σ₀ ∧
          (∀ j, 0 ≤ σ₁ j) ∧ (∀ i, 0 ≤ σ₂ i) ∧ (∀ i, 0 ≤ σ₃ i) ∧
          -(ellipF1Poly N Q b + ellipF2PolyLInfty p₀ p x₀ ε σ₁ + ellipF3Poly N τ +
              ellipF4Poly N σ₂ + ellipF5Poly p₀ σ₃) = σ₀) := rfl

@[simp, grind =] theorem isEllipSOSCertLInfty_iff {p₀ p K : ℕ} {N : MonDEQ p₀ p K}
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} {Q : Matrix (Fin K) (Fin K) ℝ} {b : Fin K → ℝ} :
    IsEllipSOSCertLInfty N x₀ ε Q b ↔
      ∃ (σ₀ : MvPolynomial (Fin p₀ ⊕ Fin p) ℝ) (σ₁ : Fin p₀ → ℝ) (σ₂ σ₃ τ : Fin p → ℝ),
        Optimization.SumOfSquares.IsBoundedDegreeSOS 1 σ₀ ∧
          (∀ j, 0 ≤ σ₁ j) ∧ (∀ i, 0 ≤ σ₂ i) ∧ (∀ i, 0 ≤ σ₃ i) ∧
          -(ellipF1Poly N Q b + ellipF2PolyLInfty p₀ p x₀ ε σ₁ + ellipF3Poly N τ +
              ellipF4Poly N σ₂ + ellipF5Poly p₀ σ₃) = σ₀ := Iff.rfl

private lemma eval_ellipF3_F4_F5_of_hidden {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {x : Fin p₀ → ℝ} {z : Fin p → ℝ} (hz : z = N.hidden x) {σ₂ σ₃ τ : Fin p → ℝ}
    (hσ₂ : ∀ i, 0 ≤ σ₂ i) (hσ₃ : ∀ i, 0 ≤ σ₃ i) :
    MvPolynomial.eval (Sum.elim x z) (ellipF3Poly N τ) = 0 ∧
      0 ≤ MvPolynomial.eval (Sum.elim x z) (ellipF4Poly N σ₂) ∧
      0 ≤ MvPolynomial.eval (Sum.elim x z) (ellipF5Poly p₀ σ₃) := by
  obtain ⟨hcomp, hle, hnonneg⟩ := (N.hidden_fixedPoint_iff_poly x z).mp hz
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_ellipF3Poly]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congrFun hcomp i
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply] at hi
    have hsub : z i - (N.W *ᵥ z + N.U *ᵥ x + N.u) i =
        z i - (N.W *ᵥ z) i - (N.U *ᵥ x) i - N.u i := by
      simp only [Pi.add_apply]; ring
    rw [hsub, hi, mul_zero]
  · rw [eval_ellipF4Poly]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ₂ i) (sub_nonneg.mpr (hle i))
  · rw [eval_ellipF5Poly]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ₃ i) (hnonneg i)

/-- **Soundness of `\eqref{ellipsos}` ($L_2$ case)**: an order-1 Putinar SOS certificate implies
outer-approximation feasibility `IsEllipPopFeasible N 2 x₀ ε Q b`. -/
theorem isEllipPopFeasible_of_isEllipSOSCertL2 {p₀ p K : ℕ} {N : MonDEQ p₀ p K}
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {Q : Matrix (Fin K) (Fin K) ℝ} {b : Fin K → ℝ}
    (hcert : IsEllipSOSCertL2 N x₀ ε Q b) : IsEllipPopFeasible N 2 x₀ ε Q b := by
  rw [isEllipPopFeasible_iff]
  intro x hx
  obtain ⟨σ₀, σ₁, σ₂, σ₃, τ, hσ₀, hσ₁, hσ₂, hσ₃, heq⟩ := isEllipSOSCertL2_iff.mp hcert
  set z := N.hidden x
  have hev := congrArg (MvPolynomial.eval (Sum.elim x z)) heq
  simp only [map_neg, map_add, eval_ellipF1Poly, eval_ellipF2PolyL2] at hev
  obtain ⟨hf3, hf4, hf5⟩ := eval_ellipF3_F4_F5_of_hidden N (rfl : z = N.hidden x) hσ₂ hσ₃
  have hf2 : 0 ≤ σ₁ * (ε ^ 2 - ∑ j : Fin p₀, (x j - x₀ j) ^ 2) :=
    mul_nonneg hσ₁ (sub_nonneg.mpr ((lpBall_two_iff hε).mp hx))
  have hσ₀_nonneg := hσ₀.eval_nonneg (Sum.elim x z)
  rw [mem_outputEllipsoid_iff_sq, eval_def]
  change lpNorm 2 (Q *ᵥ (N.C *ᵥ z + N.c) + b) ^ 2 ≤ 1
  linarith

/-- **Soundness of `\eqref{ellipsos}` ($L_\infty$ case)**: an order-1 Putinar SOS certificate
implies outer-approximation feasibility `IsEllipPopFeasible N ⊤ x₀ ε Q b`. -/
theorem isEllipPopFeasible_of_isEllipSOSCertLInfty {p₀ p K : ℕ} {N : MonDEQ p₀ p K}
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {Q : Matrix (Fin K) (Fin K) ℝ} {b : Fin K → ℝ}
    (hcert : IsEllipSOSCertLInfty N x₀ ε Q b) : IsEllipPopFeasible N ⊤ x₀ ε Q b := by
  rw [isEllipPopFeasible_iff]
  intro x hx
  obtain ⟨σ₀, σ₁, σ₂, σ₃, τ, hσ₀, hσ₁, hσ₂, hσ₃, heq⟩ := isEllipSOSCertLInfty_iff.mp hcert
  set z := N.hidden x
  have hev := congrArg (MvPolynomial.eval (Sum.elim x z)) heq
  simp only [map_neg, map_add, eval_ellipF1Poly, eval_ellipF2PolyLInfty] at hev
  obtain ⟨hf3, hf4, hf5⟩ := eval_ellipF3_F4_F5_of_hidden N (rfl : z = N.hidden x) hσ₂ hσ₃
  have hf2 : 0 ≤ ∑ j : Fin p₀, σ₁ j * (ε ^ 2 - (x j - x₀ j) ^ 2) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hσ₁ j) (sub_nonneg.mpr ((lpBall_top_iff hε).mp hx j))
  have hσ₀_nonneg := hσ₀.eval_nonneg (Sum.elim x z)
  rw [mem_outputEllipsoid_iff_sq, eval_def]
  change lpNorm 2 (Q *ᵥ (N.C *ᵥ z + N.c) + b) ^ 2 ≤ 1
  linarith

end PutinarRelaxation

/-! ### Gram-Matrix SDP Equivalence (`Lemma \ref{ellipmon}`, `\eqref{ellipsdp}`) -/

section GramMatrices

/-- Monomial basis vector `[xᵀ, zᵀ, 1]ᵀ` indexed by `(Fin p₀ ⊕ Fin p) ⊕ Unit`. -/
def ellipBasisVec {p₀ p : ℕ} (x : Fin p₀ → ℝ) (z : Fin p → ℝ) : (Fin p₀ ⊕ Fin p) ⊕ Unit → ℝ :=
  Sum.elim (Sum.elim x z) (fun _ ↦ 1)

theorem ellipBasisVec_def {p₀ p : ℕ} (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    ellipBasisVec x z = Sum.elim (Sum.elim x z) (fun _ ↦ 1) := rfl

@[simp, grind =] theorem ellipBasisVec_inl_inl {p₀ p : ℕ} (x : Fin p₀ → ℝ) (z : Fin p → ℝ)
    (i : Fin p₀) : ellipBasisVec x z (.inl (.inl i)) = x i := rfl

@[simp, grind =] theorem ellipBasisVec_inl_inr {p₀ p : ℕ} (x : Fin p₀ → ℝ) (z : Fin p → ℝ)
    (i : Fin p) : ellipBasisVec x z (.inl (.inr i)) = z i := rfl

@[simp, grind =] theorem ellipBasisVec_inr {p₀ p : ℕ} (x : Fin p₀ → ℝ) (z : Fin p → ℝ)
    (u : Unit) : ellipBasisVec x z (.inr u) = 1 := rfl

private lemma degree_le_one_eq_single_of_ne_zero {σ : Type*}
    {α : σ →₀ ℕ} (hdeg : α.degree ≤ 1) {s : σ} (hs : α s ≠ 0) :
    α = Finsupp.single s 1 := by
  classical
  have hs1 : α s = 1 := by
    have hle : α s ≤ α.degree :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hs)
    omega
  ext t
  by_cases ht : t = s
  · subst ht; simp [hs1]
  · by_cases ht0 : α t = 0
    · simp [ht, ht0]
    · have hsub : ({s, t} : Finset σ) ⊆ α.support := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finsupp.mem_support_iff.mpr hs
        · exact Finsupp.mem_support_iff.mpr ht0
      have h1 : α s + α t = ∑ k ∈ ({s, t} : Finset σ), α k := (Finset.sum_pair (Ne.symm ht)).symm
      have h2 : ∑ k ∈ ({s, t} : Finset σ), α k ≤ α.degree := Finset.sum_le_sum_of_subset hsub
      omega

/-- Bijection between `(Fin p₀ ⊕ Fin p) ⊕ Unit` and `BoundedDegreeIndex (Fin p₀ ⊕ Fin p) 1`. -/
def ellipBasisEquiv (p₀ p : ℕ) :
    (Fin p₀ ⊕ Fin p) ⊕ Unit ≃
      Optimization.SumOfSquares.BoundedDegreeIndex (Fin p₀ ⊕ Fin p) 1 where
  toFun
    | .inl s => ⟨Finsupp.single s 1, by simp⟩
    | .inr () => ⟨0, by simp⟩
  invFun α :=
    if h : α.1 = 0 then .inr () else .inl (Finsupp.ne_iff.mp h).choose
  left_inv u := by
    rcases u with s | ⟨⟩
    · have hne : (Finsupp.single s (1 : ℕ)) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      have hspec : (Finsupp.single s (1 : ℕ)) (Finsupp.ne_iff.mp hne).choose ≠ 0 :=
        (Finsupp.ne_iff.mp hne).choose_spec
      by_cases hc : (Finsupp.ne_iff.mp hne).choose = s
      · simp [hne, hc]
      · exact (hspec (Finsupp.single_eq_of_ne hc)).elim
    · simp
  right_inv α := by
    dsimp only
    split_ifs with h0
    · exact Subtype.ext h0.symm
    · exact Subtype.ext
        (degree_le_one_eq_single_of_ne_zero α.2 (Finsupp.ne_iff.mp h0).choose_spec).symm

private lemma monomialVec_one_comp_ellipBasisEquiv {p₀ p : ℕ} (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    Optimization.SumOfSquares.monomialVec 1 (Sum.elim x z) ∘ ellipBasisEquiv p₀ p =
      ellipBasisVec x z := by
  ext (s | ⟨⟩)
  · rcases s with j | i <;>
      simp [ellipBasisEquiv, Optimization.SumOfSquares.monomialVec_apply, Finsupp.single_apply]
  · simp [ellipBasisEquiv, Optimization.SumOfSquares.monomialVec_apply]

private lemma eval_gramPoly_submatrix_ellipBasisEquiv {p₀ p : ℕ}
    (M : Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z)
        (Optimization.SumOfSquares.gramPoly
          (M.submatrix (ellipBasisEquiv p₀ p).symm (ellipBasisEquiv p₀ p).symm)) =
      ellipBasisVec x z ⬝ᵥ M *ᵥ ellipBasisVec x z := by
  rw [Optimization.SumOfSquares.eval_gramPoly]
  have hreindex :
      (Optimization.SumOfSquares.monomialVec 1 (Sum.elim x z) ⬝ᵥ
        (M.submatrix (ellipBasisEquiv p₀ p).symm (ellipBasisEquiv p₀ p).symm) *ᵥ
          Optimization.SumOfSquares.monomialVec 1 (Sum.elim x z)) =
      (Optimization.SumOfSquares.monomialVec 1 (Sum.elim x z) ∘ ellipBasisEquiv p₀ p) ⬝ᵥ
        M *ᵥ (Optimization.SumOfSquares.monomialVec 1 (Sum.elim x z) ∘ ellipBasisEquiv p₀ p) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
    rw [← (ellipBasisEquiv p₀ p).sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← (ellipBasisEquiv p₀ p).sum_comp]
    simp
  rw [hreindex, monomialVec_one_comp_ellipBasisEquiv]

private lemma dotProduct_mulVec_ellipBasisVec {p₀ p : ℕ}
    (M : Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    ellipBasisVec x z ⬝ᵥ M *ᵥ ellipBasisVec x z =
      (∑ i : Fin p₀, ∑ j : Fin p₀, x i * (M (.inl (.inl i)) (.inl (.inl j)) * x j)) +
      (∑ i : Fin p₀, ∑ j : Fin p, x i * (M (.inl (.inl i)) (.inl (.inr j)) * z j)) +
      (∑ i : Fin p₀, x i * M (.inl (.inl i)) (.inr ())) +
      (∑ i : Fin p, ∑ j : Fin p₀, z i * (M (.inl (.inr i)) (.inl (.inl j)) * x j)) +
      (∑ i : Fin p, ∑ j : Fin p, z i * (M (.inl (.inr i)) (.inl (.inr j)) * z j)) +
      (∑ i : Fin p, z i * M (.inl (.inr i)) (.inr ())) +
      (∑ j : Fin p₀, M (.inr ()) (.inl (.inl j)) * x j) +
      (∑ j : Fin p, M (.inr ()) (.inl (.inr j)) * z j) +
      M (.inr ()) (.inr ()) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
    PUnit.default_eq_unit, ellipBasisVec_inl_inl, ellipBasisVec_inl_inr, ellipBasisVec_inr,
    one_mul, mul_one]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- Affine readout matrix `L = [0, Q C, Q c + b]` from Appendix A.3 (`\eqref{ellipsdp}`). -/
def ellipL {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (Q : Matrix (Fin K) (Fin K) ℝ)
    (b : Fin K → ℝ) : Matrix (Fin K) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  Matrix.of fun k u ↦ match u with
    | .inl (.inl _) => 0
    | .inl (.inr j) => (Q * N.C) k j
    | .inr () => (Q *ᵥ N.c + b) k

theorem ellipL_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (Q : Matrix (Fin K) (Fin K) ℝ)
    (b : Fin K → ℝ) :
    ellipL N Q b = Matrix.of fun k u ↦ match u with
      | .inl (.inl _) => 0
      | .inl (.inr j) => (Q * N.C) k j
      | .inr () => (Q *ᵥ N.c + b) k := rfl

private lemma ellipL_mulVec_ellipBasisVec {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    ellipL N Q b *ᵥ ellipBasisVec x z = Q *ᵥ (N.C *ᵥ z + N.c) + b := by
  ext k
  simp only [ellipL_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.of_apply, ellipBasisVec_inl_inl, ellipBasisVec_inl_inr, ellipBasisVec_inr,
    zero_mul, Finset.sum_const_zero, zero_add, mul_one]
  exact ellip_readout_entry N Q b z k

/-- Symmetric Gram matrix `M₁` for `f₁(x, z) = ‖Q (C z + c) + b‖₂² - 1` (Appendix A.3). -/
def ellipM1 {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (Q : Matrix (Fin K) (Fin K) ℝ)
    (b : Fin K → ℝ) : Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  (ellipL N Q b)ᵀ * ellipL N Q b + Matrix.fromBlocks 0 0 0 (-1)

theorem ellipM1_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (Q : Matrix (Fin K) (Fin K) ℝ)
    (b : Fin K → ℝ) :
    ellipM1 N Q b = (ellipL N Q b)ᵀ * ellipL N Q b + Matrix.fromBlocks 0 0 0 (-1) := rfl

/-- Symmetric Gram matrix `M₂` for the $L_2$ input ball `lpBall 2 x₀ ε` (Appendix A.3). -/
def ellipM2L2 (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε σ₁ : ℝ) :
    Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  σ₁ • Matrix.fromBlocks (Matrix.fromBlocks (-1) 0 0 0)
    (Matrix.replicateCol Unit (Sum.elim x₀ 0))
    (Matrix.replicateRow Unit (Sum.elim x₀ 0))
    (Matrix.of fun _ _ ↦ ε ^ 2 - x₀ ⬝ᵥ x₀)

theorem ellipM2L2_def (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε σ₁ : ℝ) :
    ellipM2L2 p₀ p x₀ ε σ₁ =
      σ₁ • Matrix.fromBlocks (Matrix.fromBlocks (-1) 0 0 0)
        (Matrix.replicateCol Unit (Sum.elim x₀ 0))
        (Matrix.replicateRow Unit (Sum.elim x₀ 0))
        (Matrix.of fun _ _ ↦ ε ^ 2 - x₀ ⬝ᵥ x₀) := rfl

/-- Symmetric Gram matrix `M₂` for the $L_\infty$ input ball `lpBall ⊤ x₀ ε` (Appendix A.3). -/
def ellipM2LInfty (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (σ₁ : Fin p₀ → ℝ) :
    Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks (-Matrix.diagonal σ₁) 0 0 0)
    (Matrix.replicateCol Unit (Sum.elim (fun j ↦ σ₁ j * x₀ j) 0))
    (Matrix.replicateRow Unit (Sum.elim (fun j ↦ σ₁ j * x₀ j) 0))
    (Matrix.of fun _ _ ↦ ∑ j : Fin p₀, σ₁ j * (ε ^ 2 - x₀ j ^ 2))

theorem ellipM2LInfty_def (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (σ₁ : Fin p₀ → ℝ) :
    ellipM2LInfty p₀ p x₀ ε σ₁ =
      Matrix.fromBlocks (Matrix.fromBlocks (-Matrix.diagonal σ₁) 0 0 0)
        (Matrix.replicateCol Unit (Sum.elim (fun j ↦ σ₁ j * x₀ j) 0))
        (Matrix.replicateRow Unit (Sum.elim (fun j ↦ σ₁ j * x₀ j) 0))
        (Matrix.of fun _ _ ↦ ∑ j : Fin p₀, σ₁ j * (ε ^ 2 - x₀ j ^ 2)) := rfl

/-- Symmetrized Gram matrix `M₃` for `f₃(x, z) = τᵀ (z (z - W z - U x - u))` (Appendix A.3). -/
def ellipM3 {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (τ : Fin p → ℝ) :
    Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks 0 (-(1 / 2 : ℝ) • (N.Uᵀ * Matrix.diagonal τ))
      (-(1 / 2 : ℝ) • (Matrix.diagonal τ * N.U))
      ((1 / 2 : ℝ) • (Matrix.diagonal τ * (1 - N.W) + (1 - N.W)ᵀ * Matrix.diagonal τ)))
    (-(1 / 2 : ℝ) • Matrix.replicateCol Unit (Sum.elim 0 (Matrix.diagonal τ *ᵥ N.u)))
    (-(1 / 2 : ℝ) • Matrix.replicateRow Unit (Sum.elim 0 (Matrix.diagonal τ *ᵥ N.u))) 0

theorem ellipM3_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (τ : Fin p → ℝ) :
    ellipM3 N τ =
      Matrix.fromBlocks
        (Matrix.fromBlocks 0 (-(1 / 2 : ℝ) • (N.Uᵀ * Matrix.diagonal τ))
          (-(1 / 2 : ℝ) • (Matrix.diagonal τ * N.U))
          ((1 / 2 : ℝ) • (Matrix.diagonal τ * (1 - N.W) + (1 - N.W)ᵀ * Matrix.diagonal τ)))
        (-(1 / 2 : ℝ) • Matrix.replicateCol Unit (Sum.elim 0 (Matrix.diagonal τ *ᵥ N.u)))
        (-(1 / 2 : ℝ) • Matrix.replicateRow Unit (Sum.elim 0 (Matrix.diagonal τ *ᵥ N.u))) 0 := rfl

/-- Symmetric Gram matrix `M₄` for `f₄(x, z) = σ₂ᵀ (z - W z - U x - u)` (Appendix A.3). -/
def ellipM4 {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (σ₂ : Fin p → ℝ) :
    Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  Matrix.fromBlocks 0
    (Matrix.replicateCol Unit
      (Sum.elim (-(1 / 2 : ℝ) • (N.Uᵀ *ᵥ σ₂)) ((1 / 2 : ℝ) • ((1 - N.W)ᵀ *ᵥ σ₂))))
    (Matrix.replicateRow Unit
      (Sum.elim (-(1 / 2 : ℝ) • (N.Uᵀ *ᵥ σ₂)) ((1 / 2 : ℝ) • ((1 - N.W)ᵀ *ᵥ σ₂))))
    (Matrix.of fun _ _ ↦ -(σ₂ ⬝ᵥ N.u))

theorem ellipM4_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (σ₂ : Fin p → ℝ) :
    ellipM4 N σ₂ =
      Matrix.fromBlocks 0
        (Matrix.replicateCol Unit
          (Sum.elim (-(1 / 2 : ℝ) • (N.Uᵀ *ᵥ σ₂)) ((1 / 2 : ℝ) • ((1 - N.W)ᵀ *ᵥ σ₂))))
        (Matrix.replicateRow Unit
          (Sum.elim (-(1 / 2 : ℝ) • (N.Uᵀ *ᵥ σ₂)) ((1 / 2 : ℝ) • ((1 - N.W)ᵀ *ᵥ σ₂))))
        (Matrix.of fun _ _ ↦ -(σ₂ ⬝ᵥ N.u)) := rfl

/-- Symmetric Gram matrix `M₅` for `f₅(x, z) = σ₃ᵀ z` (Appendix A.3). -/
def ellipM5 (p₀ : ℕ) {p : ℕ} (σ₃ : Fin p → ℝ) :
    Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  Matrix.fromBlocks 0 ((1 / 2 : ℝ) • Matrix.replicateCol Unit (Sum.elim 0 σ₃))
    ((1 / 2 : ℝ) • Matrix.replicateRow Unit (Sum.elim 0 σ₃)) 0

theorem ellipM5_def (p₀ : ℕ) {p : ℕ} (σ₃ : Fin p → ℝ) :
    ellipM5 p₀ σ₃ = Matrix.fromBlocks 0 ((1 / 2 : ℝ) • Matrix.replicateCol Unit (Sum.elim 0 σ₃))
      ((1 / 2 : ℝ) • Matrix.replicateRow Unit (Sum.elim 0 σ₃)) 0 := rfl

/-- Total symmetric Gram matrix `M = M₁ + M₂ + M₃ + M₄ + M₅` for the $L_2$ Ellipsoid Model. -/
def ellipML2 {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (σ₁ : ℝ) (σ₂ σ₃ τ : Fin p → ℝ) :
    Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  ellipM1 N Q b + ellipM2L2 p₀ p x₀ ε σ₁ + ellipM3 N τ + ellipM4 N σ₂ + ellipM5 p₀ σ₃

theorem ellipML2_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (σ₁ : ℝ) (σ₂ σ₃ τ : Fin p → ℝ) :
    ellipML2 N x₀ ε Q b σ₁ σ₂ σ₃ τ =
      ellipM1 N Q b + ellipM2L2 p₀ p x₀ ε σ₁ + ellipM3 N τ + ellipM4 N σ₂ + ellipM5 p₀ σ₃ := rfl

/-- Total symmetric Gram matrix `M = M₁ + M₂ + M₃ + M₄ + M₅` for the $L_\infty$ Ellipsoid Model. -/
def ellipMLInfty {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (σ₁ : Fin p₀ → ℝ) (σ₂ σ₃ τ : Fin p → ℝ) :
    Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  ellipM1 N Q b + ellipM2LInfty p₀ p x₀ ε σ₁ + ellipM3 N τ + ellipM4 N σ₂ + ellipM5 p₀ σ₃

theorem ellipMLInfty_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (σ₁ : Fin p₀ → ℝ) (σ₂ σ₃ τ : Fin p → ℝ) :
    ellipMLInfty N x₀ ε Q b σ₁ σ₂ σ₃ τ =
      ellipM1 N Q b + ellipM2LInfty p₀ p x₀ ε σ₁ + ellipM3 N τ + ellipM4 N σ₂ + ellipM5 p₀ σ₃ := rfl

theorem ellipM1_isSymm {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (Q : Matrix (Fin K) (Fin K) ℝ)
    (b : Fin K → ℝ) : (ellipM1 N Q b).IsSymm := by
  ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;> simp [ellipM1_def, Matrix.mul_apply, mul_comm]

theorem ellipM2L2_isSymm (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε σ₁ : ℝ) :
    (ellipM2L2 p₀ p x₀ ε σ₁).IsSymm := by
  ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;> simp [ellipM2L2_def, Matrix.one_apply, eq_comm]

theorem ellipM2LInfty_isSymm (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (σ₁ : Fin p₀ → ℝ) :
    (ellipM2LInfty p₀ p x₀ ε σ₁).IsSymm := by
  ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;>
    simp [ellipM2LInfty_def, Matrix.diagonal_apply, eq_comm]
  split_ifs with hij <;> simp [hij]

theorem ellipM3_isSymm {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (τ : Fin p → ℝ) :
    (ellipM3 N τ).IsSymm := by
  ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;>
    simp [ellipM3_def, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, eq_comm] <;> ring

theorem ellipM4_isSymm {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (σ₂ : Fin p → ℝ) :
    (ellipM4 N σ₂).IsSymm := by
  ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;> simp [ellipM4_def]

theorem ellipM5_isSymm (p₀ : ℕ) {p : ℕ} (σ₃ : Fin p → ℝ) :
    (ellipM5 p₀ σ₃).IsSymm := by
  ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;> simp [ellipM5_def]

theorem ellipML2_isSymm {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (σ₁ : ℝ) (σ₂ σ₃ τ : Fin p → ℝ) :
    (ellipML2 N x₀ ε Q b σ₁ σ₂ σ₃ τ).IsSymm := by
  rw [ellipML2_def]
  exact (((ellipM1_isSymm N Q b).add (ellipM2L2_isSymm p₀ p x₀ ε σ₁)).add
    (ellipM3_isSymm N τ)).add (ellipM4_isSymm N σ₂) |>.add (ellipM5_isSymm p₀ σ₃)

theorem ellipMLInfty_isSymm {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (σ₁ : Fin p₀ → ℝ) (σ₂ σ₃ τ : Fin p → ℝ) :
    (ellipMLInfty N x₀ ε Q b σ₁ σ₂ σ₃ τ).IsSymm := by
  rw [ellipMLInfty_def]
  exact (((ellipM1_isSymm N Q b).add (ellipM2LInfty_isSymm p₀ p x₀ ε σ₁)).add
    (ellipM3_isSymm N τ)).add (ellipM4_isSymm N σ₂) |>.add (ellipM5_isSymm p₀ σ₃)

/-- Exact quadratic-form identity for `ellipM1` and `ellipF1Poly`. -/
theorem dotProduct_mulVec_ellipM1 {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    ellipBasisVec x z ⬝ᵥ ellipM1 N Q b *ᵥ ellipBasisVec x z =
      MvPolynomial.eval (Sum.elim x z) (ellipF1Poly N Q b) := by
  rw [ellipM1_def, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ellipL_mulVec_ellipBasisVec,
    eval_ellipF1Poly, lpNorm_two, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hdiag : ellipBasisVec x z ⬝ᵥ
      (Matrix.fromBlocks 0 0 0 (-1 : Matrix Unit Unit ℝ)) *ᵥ ellipBasisVec x z = -1 := by
    simp [dotProduct_mulVec_ellipBasisVec]
  rw [hdiag, ← sub_eq_add_neg]
  simp [dotProduct, sq]

/-- Exact quadratic-form identity for `ellipM2L2` and `ellipF2PolyL2`. -/
theorem dotProduct_mulVec_ellipM2L2 (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε σ₁ : ℝ)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    ellipBasisVec x z ⬝ᵥ ellipM2L2 p₀ p x₀ ε σ₁ *ᵥ ellipBasisVec x z =
      MvPolynomial.eval (Sum.elim x z) (ellipF2PolyL2 p₀ p x₀ ε σ₁) := by
  rw [ellipM2L2_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_ellipBasisVec, eval_ellipF2PolyL2]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply,
    Matrix.replicateCol_apply, Matrix.replicateRow_apply, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, Matrix.of_apply, mul_neg, neg_mul, mul_zero,
    Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero, dotProduct, sub_eq_add_neg]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [add_zero, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  rw [← add_assoc, add_comm _ (ε ^ 2), add_assoc, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact quadratic-form identity for `ellipM2LInfty` and `ellipF2PolyLInfty`. -/
theorem dotProduct_mulVec_ellipM2LInfty (p₀ p : ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (σ₁ : Fin p₀ → ℝ)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    ellipBasisVec x z ⬝ᵥ ellipM2LInfty p₀ p x₀ ε σ₁ *ᵥ ellipBasisVec x z =
      MvPolynomial.eval (Sum.elim x z) (ellipF2PolyLInfty p₀ p x₀ ε σ₁) := by
  rw [ellipM2LInfty_def, dotProduct_mulVec_ellipBasisVec, eval_ellipF2PolyLInfty]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.zero_apply,
    Matrix.replicateCol_apply, Matrix.replicateRow_apply, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, Matrix.of_apply, mul_neg, neg_mul, mul_zero,
    Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  simp only [add_zero, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact quadratic-form identity for `ellipM3` and `ellipF3Poly`. -/
theorem dotProduct_mulVec_ellipM3 {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (τ : Fin p → ℝ)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    ellipBasisVec x z ⬝ᵥ ellipM3 N τ *ᵥ ellipBasisVec x z =
      MvPolynomial.eval (Sum.elim x z) (ellipF3Poly N τ) := by
  rw [ellipM3_def, dotProduct_mulVec_ellipBasisVec, eval_ellipF3Poly]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, Matrix.mulVec, dotProduct, smul_eq_mul, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, add_zero, zero_add, Pi.add_apply]
  have hxz : (∑ i : Fin p₀, ∑ j : Fin p, x i * (-(1 / 2 : ℝ) * (N.U j i * τ j) * z j)) =
      ∑ i : Fin p, -(1 / 2 : ℝ) * (τ i * z i * ∑ j : Fin p₀, N.U i j * x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hzx : (∑ i : Fin p, ∑ j : Fin p₀, z i * (-(1 / 2 : ℝ) * (τ i * N.U i j) * x j)) =
      ∑ i : Fin p, -(1 / 2 : ℝ) * (τ i * z i * ∑ j : Fin p₀, N.U i j * x j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hzz1 : (∑ i : Fin p, ∑ j : Fin p,
      z i * ((1 / 2 : ℝ) * (τ i * ((if i = j then 1 else 0) - N.W i j)) * z j)) =
      ∑ i : Fin p, (1 / 2 : ℝ) * (τ i * (z i * (z i - ∑ j : Fin p, N.W i j * z j))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_sub, sub_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hzz2 : (∑ i : Fin p, ∑ j : Fin p,
      z i * ((1 / 2 : ℝ) * (((if j = i then 1 else 0) - N.W j i) * τ j) * z j)) =
      ∑ i : Fin p, (1 / 2 : ℝ) * (τ i * (z i * (z i - ∑ j : Fin p, N.W i j * z j))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [hxz, hzx, hzz1, hzz2]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact quadratic-form identity for `ellipM4` and `ellipF4Poly`. -/
theorem dotProduct_mulVec_ellipM4 {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (σ₂ : Fin p → ℝ)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    ellipBasisVec x z ⬝ᵥ ellipM4 N σ₂ *ᵥ ellipBasisVec x z =
      MvPolynomial.eval (Sum.elim x z) (ellipF4Poly N σ₂) := by
  rw [ellipM4_def, dotProduct_mulVec_ellipBasisVec, eval_ellipF4Poly]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.add_apply]
  have hx1 : (∑ i : Fin p₀, x i * (-(1 / 2 : ℝ) * ∑ j : Fin p, N.U j i * σ₂ j)) =
      ∑ i : Fin p, -(1 / 2 : ℝ) * (σ₂ i * ∑ j : Fin p₀, N.U i j * x j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hx2 : (∑ j : Fin p₀, (-(1 / 2 : ℝ) * ∑ i : Fin p, N.U i j * σ₂ i) * x j) =
      ∑ i : Fin p, -(1 / 2 : ℝ) * (σ₂ i * ∑ j : Fin p₀, N.U i j * x j) := by
    convert hx1 using 2
    ring
  have hz1 : (∑ i : Fin p, z i * ((1 / 2 : ℝ) * ∑ j : Fin p,
      ((if j = i then 1 else 0) - N.W j i) * σ₂ j)) =
      ∑ i : Fin p, (1 / 2 : ℝ) * (σ₂ i * (z i - ∑ j : Fin p, N.W i j * z j)) := by
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hz2 : (∑ j : Fin p, ((1 / 2 : ℝ) * ∑ i : Fin p,
      ((if i = j then 1 else 0) - N.W i j) * σ₂ i) * z j) =
      ∑ i : Fin p, (1 / 2 : ℝ) * (σ₂ i * (z i - ∑ j : Fin p, N.W i j * z j)) := by
    convert hz1 using 2
    ring
  rw [hx1, hx2, hz1, hz2]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact quadratic-form identity for `ellipM5` and `ellipF5Poly`. -/
theorem dotProduct_mulVec_ellipM5 (p₀ : ℕ) {p : ℕ} (σ₃ : Fin p → ℝ) (x : Fin p₀ → ℝ)
    (z : Fin p → ℝ) :
    ellipBasisVec x z ⬝ᵥ ellipM5 p₀ σ₃ *ᵥ ellipBasisVec x z =
      MvPolynomial.eval (Sum.elim x z) (ellipF5Poly p₀ σ₃) := by
  rw [ellipM5_def, dotProduct_mulVec_ellipBasisVec, eval_ellipF5Poly]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.zero_apply, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, smul_eq_mul,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact quadratic-form identity for `ellipML2`. -/
theorem dotProduct_mulVec_ellipML2 {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ)
    (ε : ℝ) (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (σ₁ : ℝ) (σ₂ σ₃ τ : Fin p → ℝ)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    ellipBasisVec x z ⬝ᵥ ellipML2 N x₀ ε Q b σ₁ σ₂ σ₃ τ *ᵥ ellipBasisVec x z =
      MvPolynomial.eval (Sum.elim x z)
        (ellipF1Poly N Q b + ellipF2PolyL2 p₀ p x₀ ε σ₁ + ellipF3Poly N τ +
          ellipF4Poly N σ₂ + ellipF5Poly p₀ σ₃) := by
  simp only [ellipML2_def, Matrix.add_mulVec, dotProduct_add, map_add, dotProduct_mulVec_ellipM1,
    dotProduct_mulVec_ellipM2L2, dotProduct_mulVec_ellipM3, dotProduct_mulVec_ellipM4,
    dotProduct_mulVec_ellipM5]

/-- Exact quadratic-form identity for `ellipMLInfty`. -/
theorem dotProduct_mulVec_ellipMLInfty {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ)
    (ε : ℝ) (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (σ₁ : Fin p₀ → ℝ)
    (σ₂ σ₃ τ : Fin p → ℝ) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    ellipBasisVec x z ⬝ᵥ ellipMLInfty N x₀ ε Q b σ₁ σ₂ σ₃ τ *ᵥ ellipBasisVec x z =
      MvPolynomial.eval (Sum.elim x z)
        (ellipF1Poly N Q b + ellipF2PolyLInfty p₀ p x₀ ε σ₁ + ellipF3Poly N τ +
          ellipF4Poly N σ₂ + ellipF5Poly p₀ σ₃) := by
  simp only [ellipMLInfty_def, Matrix.add_mulVec, dotProduct_add, map_add,
    dotProduct_mulVec_ellipM1, dotProduct_mulVec_ellipM2LInfty, dotProduct_mulVec_ellipM3,
    dotProduct_mulVec_ellipM4, dotProduct_mulVec_ellipM5]

private lemma half_smul_add_transpose_of_isSymm {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (1 / 2 : ℝ) • (M + Mᵀ) = M := by
  rw [hM.eq, ← two_smul ℝ M, smul_smul]
  norm_num

private lemma sos_neg_poly_iff_neg_posSemidef {p₀ p : ℕ}
    {M : Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ} (hM : M.IsSymm)
    {f : MvPolynomial (Fin p₀ ⊕ Fin p) ℝ}
    (hf : ∀ x z, ellipBasisVec x z ⬝ᵥ M *ᵥ ellipBasisVec x z = MvPolynomial.eval (Sum.elim x z) f) :
    (∃ σ₀ : MvPolynomial (Fin p₀ ⊕ Fin p) ℝ,
      Optimization.SumOfSquares.IsBoundedDegreeSOS 1 σ₀ ∧ -f = σ₀) ↔
      0 ≤ -((1 / 2 : ℝ) • (M + Mᵀ)) := by
  rw [half_smul_add_transpose_of_isSymm hM, Matrix.le_iff, sub_zero]
  let Mg : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin p₀ ⊕ Fin p) 1)
      (Optimization.SumOfSquares.BoundedDegreeIndex (Fin p₀ ⊕ Fin p) 1) ℝ :=
    (-M).submatrix (ellipBasisEquiv p₀ p).symm (ellipBasisEquiv p₀ p).symm
  have hMg_symm : Mg.IsSymm := by
    ext α β
    simp only [Mg, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.neg_apply, neg_inj]
    exact hM.apply _ _
  have heval_eq : ∀ w : Fin p₀ ⊕ Fin p → ℝ,
      MvPolynomial.eval w (Optimization.SumOfSquares.gramPoly Mg) = MvPolynomial.eval w (-f) := by
    intro w
    have hw : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := Sum.elim_comp_inl_inr w
    rw [← hw, eval_gramPoly_submatrix_ellipBasisEquiv, Matrix.neg_mulVec, dotProduct_neg,
      hf, map_neg]
  have hpoly_eq : Optimization.SumOfSquares.gramPoly Mg = -f := MvPolynomial.funext heval_eq
  refine ⟨?_, ?_⟩
  · rintro ⟨σ₀, hσ₀, rfl⟩
    obtain ⟨G, hG, hG_eq⟩ :=
      Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mp hσ₀
    have hG_symm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
    have hMgG : Mg = G :=
      MonDEQ.gramPoly_one_injective_of_isSymm hMg_symm hG_symm (hpoly_eq.trans hG_eq.symm)
    have hsub := (hMgG ▸ hG).submatrix (ellipBasisEquiv p₀ p)
    convert hsub using 1
    ext u v
    simp [Mg]
  · intro hnegM
    exact ⟨Optimization.SumOfSquares.gramPoly Mg,
      Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef
        (hnegM.submatrix (ellipBasisEquiv p₀ p).symm), hpoly_eq.symm⟩

/-- **Lemma `\ref{ellipmon}` ($L_2$ case)**: order-1 Putinar SOS feasibility `\eqref{ellipsos}` is
equivalent to the SDP matrix inequality `0 ≤ -((1/2) (M + Mᵀ))` from `\eqref{ellipsdp}`. -/
theorem isEllipSOSCertL2_iff_neg_symm_posSemidef {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (x₀ : Fin p₀ → ℝ) (ε : ℝ) (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) :
    IsEllipSOSCertL2 N x₀ ε Q b ↔
      ∃ (σ₁ : ℝ) (σ₂ σ₃ τ : Fin p → ℝ),
        0 ≤ σ₁ ∧ (∀ i, 0 ≤ σ₂ i) ∧ (∀ i, 0 ≤ σ₃ i) ∧
          0 ≤ -((1 / 2 : ℝ) •
            (ellipML2 N x₀ ε Q b σ₁ σ₂ σ₃ τ + (ellipML2 N x₀ ε Q b σ₁ σ₂ σ₃ τ)ᵀ)) := by
  rw [isEllipSOSCertL2_iff]
  refine ⟨fun ⟨σ₀, σ₁, σ₂, σ₃, τ, hσ₀, hσ₁, hσ₂, hσ₃, heq⟩ ↦
      ⟨σ₁, σ₂, σ₃, τ, hσ₁, hσ₂, hσ₃,
        (sos_neg_poly_iff_neg_posSemidef (ellipML2_isSymm N x₀ ε Q b σ₁ σ₂ σ₃ τ)
          (dotProduct_mulVec_ellipML2 N x₀ ε Q b σ₁ σ₂ σ₃ τ)).mp ⟨σ₀, hσ₀, heq⟩⟩,
    fun ⟨σ₁, σ₂, σ₃, τ, hσ₁, hσ₂, hσ₃, hpsd⟩ ↦ ?_⟩
  obtain ⟨σ₀, hσ₀, heq⟩ :=
    (sos_neg_poly_iff_neg_posSemidef (ellipML2_isSymm N x₀ ε Q b σ₁ σ₂ σ₃ τ)
      (dotProduct_mulVec_ellipML2 N x₀ ε Q b σ₁ σ₂ σ₃ τ)).mpr hpsd
  exact ⟨σ₀, σ₁, σ₂, σ₃, τ, hσ₀, hσ₁, hσ₂, hσ₃, heq⟩

/-- **Lemma `\ref{ellipmon}` ($L_\infty$ case)**: order-1 Putinar SOS feasibility `\eqref{ellipsos}`
is equivalent to the SDP matrix inequality `0 ≤ -((1/2) (M + Mᵀ))` from `\eqref{ellipsdp}`. -/
theorem isEllipSOSCertLInfty_iff_neg_symm_posSemidef {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (x₀ : Fin p₀ → ℝ) (ε : ℝ) (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) :
    IsEllipSOSCertLInfty N x₀ ε Q b ↔
      ∃ (σ₁ : Fin p₀ → ℝ) (σ₂ σ₃ τ : Fin p → ℝ),
        (∀ j, 0 ≤ σ₁ j) ∧ (∀ i, 0 ≤ σ₂ i) ∧ (∀ i, 0 ≤ σ₃ i) ∧
          0 ≤ -((1 / 2 : ℝ) •
            (ellipMLInfty N x₀ ε Q b σ₁ σ₂ σ₃ τ + (ellipMLInfty N x₀ ε Q b σ₁ σ₂ σ₃ τ)ᵀ)) := by
  rw [isEllipSOSCertLInfty_iff]
  refine ⟨fun ⟨σ₀, σ₁, σ₂, σ₃, τ, hσ₀, hσ₁, hσ₂, hσ₃, heq⟩ ↦
      ⟨σ₁, σ₂, σ₃, τ, hσ₁, hσ₂, hσ₃,
        (sos_neg_poly_iff_neg_posSemidef (ellipMLInfty_isSymm N x₀ ε Q b σ₁ σ₂ σ₃ τ)
          (dotProduct_mulVec_ellipMLInfty N x₀ ε Q b σ₁ σ₂ σ₃ τ)).mp ⟨σ₀, hσ₀, heq⟩⟩,
    fun ⟨σ₁, σ₂, σ₃, τ, hσ₁, hσ₂, hσ₃, hpsd⟩ ↦ ?_⟩
  obtain ⟨σ₀, hσ₀, heq⟩ :=
    (sos_neg_poly_iff_neg_posSemidef (ellipMLInfty_isSymm N x₀ ε Q b σ₁ σ₂ σ₃ τ)
      (dotProduct_mulVec_ellipMLInfty N x₀ ε Q b σ₁ σ₂ σ₃ τ)).mpr hpsd
  exact ⟨σ₀, σ₁, σ₂, σ₃, τ, hσ₀, hσ₁, hσ₂, hσ₃, heq⟩

end GramMatrices

/-! ### Schur-Complement LMI and ReLU Slope-Restriction Matrix `M₆` (Appendix A.3) -/

section SchurAndSlope

/-- Linear-in-multipliers part `N_lin` of `ellipML2` after splitting off `(ellipL N Q b)ᵀ *
ellipL N Q b`. -/
def ellipNLinL2 {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (σ₁ : ℝ) (σ₂ σ₃ τ : Fin p → ℝ) :
    Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  Matrix.fromBlocks 0 0 0 (-1) + ellipM2L2 p₀ p x₀ ε σ₁ + ellipM3 N τ +
    ellipM4 N σ₂ + ellipM5 p₀ σ₃

theorem ellipNLinL2_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (σ₁ : ℝ) (σ₂ σ₃ τ : Fin p → ℝ) :
    ellipNLinL2 N x₀ ε σ₁ σ₂ σ₃ τ =
      Matrix.fromBlocks 0 0 0 (-1) + ellipM2L2 p₀ p x₀ ε σ₁ + ellipM3 N τ +
        ellipM4 N σ₂ + ellipM5 p₀ σ₃ := rfl

/-- Linear-in-multipliers part `N_lin` of `ellipMLInfty` after splitting off `(ellipL N Q b)ᵀ *
ellipL N Q b`. -/
def ellipNLinLInfty {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (σ₁ : Fin p₀ → ℝ) (σ₂ σ₃ τ : Fin p → ℝ) :
    Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  Matrix.fromBlocks 0 0 0 (-1) + ellipM2LInfty p₀ p x₀ ε σ₁ + ellipM3 N τ +
    ellipM4 N σ₂ + ellipM5 p₀ σ₃

theorem ellipNLinLInfty_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ) (ε : ℝ)
    (σ₁ : Fin p₀ → ℝ) (σ₂ σ₃ τ : Fin p → ℝ) :
    ellipNLinLInfty N x₀ ε σ₁ σ₂ σ₃ τ =
      Matrix.fromBlocks 0 0 0 (-1) + ellipM2LInfty p₀ p x₀ ε σ₁ + ellipM3 N τ +
        ellipM4 N σ₂ + ellipM5 p₀ σ₃ := rfl

theorem ellipML2_eq_transpose_mul_add {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₀ : Fin p₀ → ℝ)
    (ε : ℝ) (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (σ₁ : ℝ) (σ₂ σ₃ τ : Fin p → ℝ) :
    ellipML2 N x₀ ε Q b σ₁ σ₂ σ₃ τ =
      (ellipL N Q b)ᵀ * ellipL N Q b + ellipNLinL2 N x₀ ε σ₁ σ₂ σ₃ τ := by
  rw [ellipML2_def, ellipM1_def, ellipNLinL2_def]
  abel

theorem ellipMLInfty_eq_transpose_mul_add {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (x₀ : Fin p₀ → ℝ) (ε : ℝ) (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ)
    (σ₁ : Fin p₀ → ℝ) (σ₂ σ₃ τ : Fin p → ℝ) :
    ellipMLInfty N x₀ ε Q b σ₁ σ₂ σ₃ τ =
      (ellipL N Q b)ᵀ * ellipL N Q b + ellipNLinLInfty N x₀ ε σ₁ σ₂ σ₃ τ := by
  rw [ellipMLInfty_def, ellipM1_def, ellipNLinLInfty_def]
  abel

/-- **Schur-complement LMI equivalence** (Appendix A.3, line 492): for any symmetric matrix `M`
factoring as `M = Lᵀ * L + N_lin`, `0 ≤ -((1 / 2 : ℝ) • (M + Mᵀ))` is equivalent to the affine
LMI `0 ≤ -(Matrix.fromBlocks N_lin Lᵀ L (-1))`. -/
theorem ellipSchurLMI_iff_neg_symm_posSemidef {n K : ℕ}
    {M N_lin : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (L : Matrix (Fin K) (Fin n) ℝ)
    (hfac : M = Lᵀ * L + N_lin) :
    0 ≤ -((1 / 2 : ℝ) • (M + Mᵀ)) ↔
      0 ≤ -(Matrix.fromBlocks N_lin Lᵀ L (-1 : Matrix (Fin K) (Fin K) ℝ)) := by
  rw [half_smul_add_transpose_of_isSymm hM, Matrix.le_iff, sub_zero, Matrix.le_iff, sub_zero]
  have hschur := Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ N_lin Lᵀ
    (Matrix.PosDef.one (n := Fin K))
  rw [Matrix.le_iff, zero_sub, Matrix.le_iff, zero_sub, Matrix.transpose_transpose L,
    inv_one, Matrix.mul_one, add_comm] at hschur
  rw [hfac]
  exact hschur.symm

/-- Pairwise ReLU slope-restriction coupling matrix `T = ∑ i < j, lam i j (e_i - e_j) (e_i - e_j)ᵀ`
from Appendix A.3 (line 492). -/
def ellipSlopeT {p : ℕ} (lam : Fin p → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin p, ∑ j : Fin p,
    if i < j then
      lam i j • Matrix.vecMulVec (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 - Pi.single j 1)
    else 0

theorem ellipSlopeT_def {p : ℕ} (lam : Fin p → Fin p → ℝ) :
    ellipSlopeT lam =
      ∑ i : Fin p, ∑ j : Fin p,
        if i < j then
          lam i j •
            Matrix.vecMulVec (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 - Pi.single j 1)
        else 0 := rfl

/-- Congruence map `[U, W, u; 0, I, 0; 0, 0, 1]` mapping `[xᵀ, zᵀ, 1]ᵀ` to
`[(W z + U x + u)ᵀ, zᵀ, 1]ᵀ` (Appendix A.3, lines 476–480). -/
def ellipSlopeCongruence {p₀ p K : ℕ} (N : MonDEQ p₀ p K) :
    Matrix ((Fin p ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks N.U N.W 0 1)
    (Matrix.replicateCol Unit (Sum.elim N.u 0)) 0 1

theorem ellipSlopeCongruence_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) :
    ellipSlopeCongruence N =
      Matrix.fromBlocks (Matrix.fromBlocks N.U N.W 0 1)
        (Matrix.replicateCol Unit (Sum.elim N.u 0)) 0 1 := rfl

/-- Middle block matrix `[0, T, 0; T, -2T, 0; 0, 0, 0]` in `M₆` (Appendix A.3, lines 481–485). -/
def ellipSlopeMiddle {p : ℕ} (T : Matrix (Fin p) (Fin p) ℝ) :
    Matrix ((Fin p ⊕ Fin p) ⊕ Unit) ((Fin p ⊕ Fin p) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks 0 T T (-(2 : ℝ) • T)) 0 0 0

theorem ellipSlopeMiddle_def {p : ℕ} (T : Matrix (Fin p) (Fin p) ℝ) :
    ellipSlopeMiddle T = Matrix.fromBlocks (Matrix.fromBlocks 0 T T (-(2 : ℝ) • T)) 0 0 0 := rfl

/-- Symmetric ReLU slope-restriction Gram matrix `M₆` from Appendix A.3 (lines 476–491). -/
def ellipM6 {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (lam : Fin p → Fin p → ℝ) :
    Matrix ((Fin p₀ ⊕ Fin p) ⊕ Unit) ((Fin p₀ ⊕ Fin p) ⊕ Unit) ℝ :=
  (ellipSlopeCongruence N)ᵀ * ellipSlopeMiddle (ellipSlopeT lam) * ellipSlopeCongruence N

theorem ellipM6_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (lam : Fin p → Fin p → ℝ) :
    ellipM6 N lam =
      (ellipSlopeCongruence N)ᵀ * ellipSlopeMiddle (ellipSlopeT lam) *
        ellipSlopeCongruence N := rfl

private lemma ellipSlopeT_isSymm {p : ℕ} (lam : Fin p → Fin p → ℝ) :
    (ellipSlopeT lam).IsSymm := by
  ext r s
  simp only [ellipSlopeT_def, Matrix.transpose_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [Matrix.vecMulVec_apply, mul_comm]

theorem ellipM6_isSymm {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (lam : Fin p → Fin p → ℝ) :
    (ellipM6 N lam).IsSymm := by
  have hT := ellipSlopeT_isSymm lam
  have hmid : (ellipSlopeMiddle (ellipSlopeT lam)).IsSymm := by
    ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;>
      simp [ellipSlopeMiddle_def, hT.apply]
  ext u v
  simp only [ellipM6_def, Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hmid.apply a b]
  ring

private lemma ellipSlopeCongruence_mulVec_ellipBasisVec {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    ellipSlopeCongruence N *ᵥ ellipBasisVec x z =
      ellipBasisVec (N.W *ᵥ z + N.U *ᵥ x + N.u) z := by
  ext ((i | i) | ⟨⟩)
  · simp [ellipSlopeCongruence_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      PUnit.default_eq_unit]
    ring
  · simp [ellipSlopeCongruence_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      PUnit.default_eq_unit, Matrix.one_apply]
  · simp [ellipSlopeCongruence_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      PUnit.default_eq_unit]

/-- Exact quadratic-form identity for the slope-restriction matrix `ellipM6`. -/
theorem dotProduct_mulVec_ellipM6 {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (lam : Fin p → Fin p → ℝ) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    ellipBasisVec x z ⬝ᵥ ellipM6 N lam *ᵥ ellipBasisVec x z =
      let a := N.W *ᵥ z + N.U *ᵥ x + N.u
      2 * ∑ i : Fin p, ∑ j : Fin p,
        if i < j then lam i j * ((z i - z j) * (a i - a j) - (z i - z j) ^ 2) else 0 := by
  dsimp only
  set a := N.W *ᵥ z + N.U *ᵥ x + N.u
  have hquad : ellipBasisVec x z ⬝ᵥ ellipM6 N lam *ᵥ ellipBasisVec x z =
      ellipBasisVec a z ⬝ᵥ ellipSlopeMiddle (ellipSlopeT lam) *ᵥ ellipBasisVec a z := by
    rw [ellipM6_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ellipSlopeCongruence_mulVec_ellipBasisVec, ← Matrix.mulVec_mulVec,
      ellipSlopeCongruence_mulVec_ellipBasisVec]
  rw [hquad, ellipSlopeMiddle_def, dotProduct_mulVec_ellipBasisVec]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have hT_form : ∀ u v : Fin p → ℝ,
      (∑ r : Fin p, ∑ s : Fin p, u r * (ellipSlopeT lam r s * v s)) =
        ∑ i : Fin p, ∑ j : Fin p, if i < j then lam i j * ((u i - u j) * (v i - v j)) else 0 := by
    intro u v
    have hdot : (∑ r : Fin p, ∑ s : Fin p, u r * (ellipSlopeT lam r s * v s)) =
        u ⬝ᵥ (ellipSlopeT lam *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hdot, ellipSlopeT_def, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · simp only [dotProduct, Matrix.mulVec]
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply,
        smul_eq_mul, sub_mul, mul_sub, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · simp
  have hzz : (∑ i : Fin p, ∑ j : Fin p, z i * (-2 * ellipSlopeT lam i j * z j)) =
      -2 * ∑ i : Fin p, ∑ j : Fin p, z i * (ellipSlopeT lam i j * z j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hzz, hT_form a z, hT_form z a, hT_form z z]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Nonnegativity of `v(x, z)ᵀ M₆ v(x, z)` at every ReLU fixed point `z = N.hidden x` whenever
`lam i j ≥ 0` for all `i < j` (via `relu_firmly_nonexpansive`). -/
theorem dotProduct_mulVec_ellipM6_nonneg {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {lam : Fin p → Fin p → ℝ} (hlam : ∀ i j : Fin p, i < j → 0 ≤ lam i j)
    {x : Fin p₀ → ℝ} {z : Fin p → ℝ} (hz : z = N.hidden x) :
    0 ≤ ellipBasisVec x z ⬝ᵥ ellipM6 N lam *ᵥ ellipBasisVec x z := by
  rw [dotProduct_mulVec_ellipM6]
  dsimp only
  set a := N.W *ᵥ z + N.U *ᵥ x + N.u
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs with hij
  · refine mul_nonneg (hlam i j hij) ?_
    have hfirm := relu_firmly_nonexpansive (a i) (a j)
    have hzi : relu (a i) = z i := by
      have := congrFun (hz.trans (N.hidden_eq x)) i
      rw [← hz] at this
      exact this.symm
    have hzj : relu (a j) = z j := by
      have := congrFun (hz.trans (N.hidden_eq x)) j
      rw [← hz] at this
      exact this.symm
    rw [hzi, hzj] at hfirm
    linarith
  · exact le_rfl

/-- **Soundness of slope-restricted Ellipsoid SDP ($L_2$ case)**: `0 ≤ -(M + M₆)` certifies
outer-approximation feasibility `IsEllipPopFeasible N 2 x₀ ε Q b`. -/
theorem isEllipPopFeasible_of_neg_add_ellipM6_posSemidef_l2 {p₀ p K : ℕ}
    {N : MonDEQ p₀ p K} {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {Q : Matrix (Fin K) (Fin K) ℝ} {b : Fin K → ℝ} {σ₁ : ℝ} {σ₂ σ₃ τ : Fin p → ℝ}
    {lam : Fin p → Fin p → ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : ∀ i, 0 ≤ σ₂ i) (hσ₃ : ∀ i, 0 ≤ σ₃ i)
    (hlam : ∀ i j : Fin p, i < j → 0 ≤ lam i j)
    (hpsd : 0 ≤ -(ellipML2 N x₀ ε Q b σ₁ σ₂ σ₃ τ + ellipM6 N lam)) :
    IsEllipPopFeasible N 2 x₀ ε Q b := by
  rw [isEllipPopFeasible_iff]
  intro x hx
  set z := N.hidden x
  have hle0 : ellipML2 N x₀ ε Q b σ₁ σ₂ σ₃ τ + ellipM6 N lam ≤ 0 := by
    rw [← neg_nonneg]; exact hpsd
  have hquad := Matrix.dotProduct_mulVec_nonpos_of_le_zero hle0 (ellipBasisVec x z)
  rw [Matrix.add_mulVec, dotProduct_add, dotProduct_mulVec_ellipML2] at hquad
  simp only [map_add, eval_ellipF1Poly, eval_ellipF2PolyL2] at hquad
  obtain ⟨hf3, hf4, hf5⟩ := eval_ellipF3_F4_F5_of_hidden N (rfl : z = N.hidden x) hσ₂ hσ₃
  have hf2 : 0 ≤ σ₁ * (ε ^ 2 - ∑ j : Fin p₀, (x j - x₀ j) ^ 2) :=
    mul_nonneg hσ₁ (sub_nonneg.mpr ((lpBall_two_iff hε).mp hx))
  have hm6 := dotProduct_mulVec_ellipM6_nonneg N hlam (rfl : z = N.hidden x)
  rw [mem_outputEllipsoid_iff_sq, eval_def]
  change lpNorm 2 (Q *ᵥ (N.C *ᵥ z + N.c) + b) ^ 2 ≤ 1
  linarith

/-- **Soundness of slope-restricted Ellipsoid SDP ($L_\infty$ case)**: `0 ≤ -(M + M₆)` certifies
outer-approximation feasibility `IsEllipPopFeasible N ⊤ x₀ ε Q b`. -/
theorem isEllipPopFeasible_of_neg_add_ellipM6_posSemidef_linfty {p₀ p K : ℕ}
    {N : MonDEQ p₀ p K} {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {Q : Matrix (Fin K) (Fin K) ℝ} {b : Fin K → ℝ} {σ₁ : Fin p₀ → ℝ} {σ₂ σ₃ τ : Fin p → ℝ}
    {lam : Fin p → Fin p → ℝ} (hσ₁ : ∀ j, 0 ≤ σ₁ j) (hσ₂ : ∀ i, 0 ≤ σ₂ i)
    (hσ₃ : ∀ i, 0 ≤ σ₃ i) (hlam : ∀ i j : Fin p, i < j → 0 ≤ lam i j)
    (hpsd : 0 ≤ -(ellipMLInfty N x₀ ε Q b σ₁ σ₂ σ₃ τ + ellipM6 N lam)) :
    IsEllipPopFeasible N ⊤ x₀ ε Q b := by
  rw [isEllipPopFeasible_iff]
  intro x hx
  set z := N.hidden x
  have hle0 : ellipMLInfty N x₀ ε Q b σ₁ σ₂ σ₃ τ + ellipM6 N lam ≤ 0 := by
    rw [← neg_nonneg]; exact hpsd
  have hquad := Matrix.dotProduct_mulVec_nonpos_of_le_zero hle0 (ellipBasisVec x z)
  rw [Matrix.add_mulVec, dotProduct_add, dotProduct_mulVec_ellipMLInfty] at hquad
  simp only [map_add, eval_ellipF1Poly, eval_ellipF2PolyLInfty] at hquad
  obtain ⟨hf3, hf4, hf5⟩ := eval_ellipF3_F4_F5_of_hidden N (rfl : z = N.hidden x) hσ₂ hσ₃
  have hf2 : 0 ≤ ∑ j : Fin p₀, σ₁ j * (ε ^ 2 - (x j - x₀ j) ^ 2) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hσ₁ j) (sub_nonneg.mpr ((lpBall_top_iff hε).mp hx j))
  have hm6 := dotProduct_mulVec_ellipM6_nonneg N hlam (rfl : z = N.hidden x)
  rw [mem_outputEllipsoid_iff_sq, eval_def]
  change lpNorm 2 (Q *ᵥ (N.C *ᵥ z + N.c) + b) ^ 2 ≤ 1
  linarith

end SchurAndSlope

/-! ### Certification Criterion, 2D Projection Theorem, Table 1 Dimension & Witness -/

section CertificationAndProjection

/-- Worst-case label margin `δ_i = sup {ξ_i - ξ_{y₀} | ξ ∈ outputEllipsoid Q b}` over the
outer-approximation ellipsoid (Section 3.3, line 217). -/
def ellipWorstGap {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (y₀ i : Fin K) : ℝ :=
  sSup ((fun ξ : Fin K → ℝ ↦ ξ i - ξ y₀) '' outputEllipsoid Q b)

theorem ellipWorstGap_def {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) (y₀ i : Fin K) :
    ellipWorstGap Q b y₀ i = sSup ((fun ξ : Fin K → ℝ ↦ ξ i - ξ y₀) '' outputEllipsoid Q b) := rfl

theorem isCompact_outputEllipsoid_of_posDef {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.PosDef) (b : Fin K → ℝ) : IsCompact (outputEllipsoid Q b) := by
  let _ : Invertible Q := hQ.isUnit.invertible
  have h2 : (1 : WithTop ℕ) ≤ 2 := by decide
  let R : ℝ := matrixLpOpNorm 2 Q⁻¹ * (1 + lpNorm 2 b)
  have hsub : outputEllipsoid Q b ⊆ Metric.closedBall 0 R := by
    intro ξ hξ
    rw [mem_outputEllipsoid_iff] at hξ
    have hξ_eq : ξ = Q⁻¹ *ᵥ ((Q *ᵥ ξ + b) - b) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.inv_mul_of_invertible, Matrix.one_mulVec, add_sub_cancel_right]
    have htop : lpNorm ⊤ ξ ≤ R := by
      calc lpNorm ⊤ ξ ≤ lpNorm 2 ξ := lpNorm_top_le_lpNorm h2 ξ
        _ = lpNorm 2 (Q⁻¹ *ᵥ ((Q *ᵥ ξ + b) - b)) := by rw [← hξ_eq]
        _ ≤ matrixLpOpNorm 2 Q⁻¹ * lpNorm 2 ((Q *ᵥ ξ + b) - b) := lpNorm_mulVec_le h2 Q⁻¹ _
        _ ≤ matrixLpOpNorm 2 Q⁻¹ * (lpNorm 2 (Q *ᵥ ξ + b) + lpNorm 2 (-b)) := by
            gcongr
            · exact matrixLpOpNorm_nonneg h2 Q⁻¹
            · simpa [sub_eq_add_neg] using lpNorm_add_le h2 (Q *ᵥ ξ + b) (-b)
        _ ≤ matrixLpOpNorm 2 Q⁻¹ * (1 + lpNorm 2 b) := by
            rw [lpNorm_neg]
            gcongr
            exact matrixLpOpNorm_nonneg h2 Q⁻¹
    rw [Metric.mem_closedBall, dist_zero_right, ← lpNorm_top]
    exact htop
  exact (isCompact_closedBall (0 : Fin K → ℝ) R).of_isClosed_subset
    (isClosed_outputEllipsoid Q b) hsub

theorem ellipWorstGap_lt_zero_iff_of_posDef {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.PosDef) {b : Fin K → ℝ} (hne : (outputEllipsoid Q b).Nonempty) (y₀ i : Fin K) :
    ellipWorstGap Q b y₀ i < 0 ↔ ∀ ξ ∈ outputEllipsoid Q b, ξ i - ξ y₀ < 0 := by
  have hcont : Continuous (fun ξ : Fin K → ℝ ↦ ξ i - ξ y₀) :=
    (continuous_apply i).sub (continuous_apply y₀)
  have hcomp : IsCompact ((fun ξ : Fin K → ℝ ↦ ξ i - ξ y₀) '' outputEllipsoid Q b) :=
    (isCompact_outputEllipsoid_of_posDef hQ b).image hcont
  rw [ellipWorstGap_def]
  refine ⟨fun hlt ξ hξ ↦ ?_, fun hlt ↦ ?_⟩
  · have hle : ξ i - ξ y₀ ≤ sSup ((fun ξ : Fin K → ℝ ↦ ξ i - ξ y₀) '' outputEllipsoid Q b) :=
      le_csSup hcomp.bddAbove ⟨ξ, hξ, rfl⟩
    linarith
  · obtain ⟨m, hmS, hmmax⟩ := hcomp.exists_isMaxOn (hne.image _) continuousOn_id
    rcases hmS with ⟨ξ₀, hξ₀, rfl⟩
    have hsup : sSup ((fun ξ : Fin K → ℝ ↦ ξ i - ξ y₀) '' outputEllipsoid Q b) ≤ ξ₀ i - ξ₀ y₀ :=
      csSup_le (hne.image _) fun y hy ↦ hmmax hy
    linarith [hlt ξ₀ hξ₀]

/-- **Ellipsoid Robustness Certification Criterion** (pointwise form, Section 3.3 lines 217–218). -/
theorem isEpsRobust_of_ellip_forall_lt {p₀ p K : ℕ} {N : MonDEQ p₀ p K} {q : WithTop ℕ}
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} {Q : Matrix (Fin K) (Fin K) ℝ} {b : Fin K → ℝ} {y₀ : Fin K}
    (hfeas : IsEllipPopFeasible N q x₀ ε Q b)
    (hlt : ∀ i : Fin K, i ≠ y₀ → ∀ ξ ∈ outputEllipsoid Q b, ξ i - ξ y₀ < 0) :
    IsEpsRobust N q x₀ ε y₀ := by
  rw [isEpsRobust_iff_score_gap]
  intro x hx i hi
  exact hlt i hi (N.eval x) (isEllipPopFeasible_iff.mp hfeas x hx)

/-- **Ellipsoid Robustness Certification Criterion** (`sSup` form, Section 3.3 lines 217–218). -/
theorem isEpsRobust_of_ellipWorstGap_neg {p₀ p K : ℕ} {N : MonDEQ p₀ p K} {q : WithTop ℕ}
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} {Q : Matrix (Fin K) (Fin K) ℝ} {b : Fin K → ℝ} {y₀ : Fin K}
    (hfeas : IsEllipPopFeasible N q x₀ ε Q b)
    (hbdd : ∀ i : Fin K, i ≠ y₀ → BddAbove ((fun ξ ↦ ξ i - ξ y₀) '' outputEllipsoid Q b))
    (hgap : ∀ i : Fin K, i ≠ y₀ → ellipWorstGap Q b y₀ i < 0) :
    IsEpsRobust N q x₀ ε y₀ := by
  refine isEpsRobust_of_ellip_forall_lt hfeas fun i hi ξ hξ ↦ ?_
  have hle : ξ i - ξ y₀ ≤ ellipWorstGap Q b y₀ i := le_csSup (hbdd i hi) ⟨ξ, hξ, rfl⟩
  linarith [hgap i hi]

/-- **Ellipsoid Robustness Certification Criterion** (`Q.PosDef` form, Section 3.3 lines 217–218).
-/
theorem isEpsRobust_of_ellipWorstGap_neg_of_posDef {p₀ p K : ℕ} {N : MonDEQ p₀ p K}
    {q : WithTop ℕ} {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.PosDef) {b : Fin K → ℝ} {y₀ : Fin K} (hfeas : IsEllipPopFeasible N q x₀ ε Q b)
    (hgap : ∀ i : Fin K, i ≠ y₀ → ellipWorstGap Q b y₀ i < 0) :
    IsEpsRobust N q x₀ ε y₀ := by
  have hne : (outputEllipsoid Q b).Nonempty :=
    ⟨N.eval x₀, isEllipPopFeasible_iff.mp hfeas x₀ (mem_lpBall_self q x₀ hε)⟩
  exact isEpsRobust_of_ellip_forall_lt hfeas fun i hi ↦
    (ellipWorstGap_lt_zero_iff_of_posDef hQ hne y₀ i).mp (hgap i hi)

/-- 2D coordinate projection `𝒫_i(ξ) = (ξ_{y₀}, ξ_i)` from `ℝ^K` onto `ℝ_{y₀} × ℝ_i` (line 220).
-/
def ellipProj2D {K : ℕ} (y₀ i : Fin K) (ξ : Fin K → ℝ) : ℝ × ℝ := (ξ y₀, ξ i)

theorem ellipProj2D_def {K : ℕ} (y₀ i : Fin K) (ξ : Fin K → ℝ) :
    ellipProj2D y₀ i ξ = (ξ y₀, ξ i) := rfl

@[simp, grind =] theorem ellipProj2D_apply {K : ℕ} (y₀ i : Fin K) (ξ : Fin K → ℝ) :
    ellipProj2D y₀ i ξ = (ξ y₀, ξ i) := rfl

/-- Threshold diagonal line `ℒ_i = {(u, v) ∈ ℝ × ℝ | u = v}` in `ℝ_{y₀} × ℝ_i` (line 220). -/
def ellipDiagLine : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}

theorem ellipDiagLine_def : ellipDiagLine = {p : ℝ × ℝ | p.1 = p.2} := rfl

@[simp, grind =] theorem mem_ellipDiagLine_iff {p : ℝ × ℝ} :
    p ∈ ellipDiagLine ↔ p.1 = p.2 := Iff.rfl

/-- Strict lying-below predicate relative to `ellipDiagLine`: every `(u, v) ∈ S` has `v < u`. -/
def ellipStrictlyBelowLine (S : Set (ℝ × ℝ)) : Prop := ∀ p ∈ S, p.2 < p.1

theorem ellipStrictlyBelowLine_def (S : Set (ℝ × ℝ)) :
    ellipStrictlyBelowLine S = (∀ p ∈ S, p.2 < p.1) := rfl

@[simp, grind =] theorem ellipStrictlyBelowLine_iff {S : Set (ℝ × ℝ)} :
    ellipStrictlyBelowLine S ↔ ∀ p ∈ S, p.2 < p.1 := Iff.rfl

/-- **2D Projection Equivalence** (Section 3.3, line 220): `ξ i - ξ y₀ < 0` on
`outputEllipsoid Q b` iff `𝒫_i(𝒞)` lies strictly below `ℒ_i`. -/
theorem ellipProj_below_line_iff {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ)
    (y₀ i : Fin K) :
    (∀ ξ ∈ outputEllipsoid Q b, ξ i - ξ y₀ < 0) ↔
      ellipStrictlyBelowLine (ellipProj2D y₀ i '' outputEllipsoid Q b) := by
  simp only [ellipStrictlyBelowLine_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ellipProj2D_apply, sub_neg]

/-- **Geometric 2D Projection Certification Criterion** (Section 3.3, line 220). -/
theorem isEpsRobust_of_ellipProj_below_line {p₀ p K : ℕ} {N : MonDEQ p₀ p K}
    {q : WithTop ℕ} {x₀ : Fin p₀ → ℝ} {ε : ℝ} {Q : Matrix (Fin K) (Fin K) ℝ} {b : Fin K → ℝ}
    {y₀ : Fin K} (hfeas : IsEllipPopFeasible N q x₀ ε Q b)
    (hproj : ∀ i : Fin K, i ≠ y₀ →
      ellipStrictlyBelowLine (ellipProj2D y₀ i '' outputEllipsoid Q b)) :
    IsEpsRobust N q x₀ ε y₀ :=
  isEpsRobust_of_ellip_forall_lt hfeas fun i hi ↦
    (ellipProj_below_line_iff Q b y₀ i).mpr (hproj i hi)

/-- **Table 1 PSD Matrix Dimension** (`\label{table_sum}`, line 234): maximum PSD matrix size
`1 + p₀ + p` for the Ellipsoid Model. -/
theorem card_ellipGramIndex (p₀ p : ℕ) :
    Fintype.card ((Fin p₀ ⊕ Fin p) ⊕ Unit) = 1 + p₀ + p := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Concrete positive-definite ellipsoid shape matrix `Q = I₂` for the `witnessMonDEQ` witness. -/
def witnessEllipQ : Matrix (Fin 2) (Fin 2) ℝ := 1

theorem witnessEllipQ_def : witnessEllipQ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Concrete ellipsoid shift vector `b = ![-6, 0]` centering `witnessEllipQ *ᵥ ξ + witnessEllipB`
at `witnessMonDEQ.eval ![1, 0] = ![6, 0]`. -/
def witnessEllipB : Fin 2 → ℝ := ![-6, 0]

theorem witnessEllipB_def : witnessEllipB = ![-6, 0] := rfl

theorem witnessEllipQ_posDef : witnessEllipQ.PosDef := by
  rw [witnessEllipQ_def]
  exact Matrix.PosDef.one

/-- Concrete non-degenerate `MonDEQ 2 2 2` outer-approximation witness. -/
theorem witnessMonDEQ_isEllipPopFeasible :
    IsEllipPopFeasible witnessMonDEQ ⊤ ![1, 0] (1 / 4) witnessEllipQ witnessEllipB := by
  rw [isEllipPopFeasible_iff]
  intro x hx
  have hU_op : matrixLpOpNorm 2 witnessMonDEQ.U ≤ 1 := by
    rw [matrixLpOpNorm_def]
    refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ fun _ ⟨v, hv, heq⟩ ↦ ?_
    rw [← heq]
    have hUv : witnessMonDEQ.U *ᵥ v = v := Matrix.one_mulVec v
    dsimp only
    rwa [hUv]
  have hC_op : matrixLpOpNorm ⊤ witnessMonDEQ.C ≤ 1 := by
    rw [matrixLpOpNorm_def]
    refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ fun _ ⟨v, hv, heq⟩ ↦ ?_
    rw [← heq]
    have hCv : witnessMonDEQ.C *ᵥ v = v := Matrix.one_mulVec v
    dsimp only
    rwa [hCv]
  have hubF : witnessMonDEQ.ubF ⊤ ≤ Real.sqrt 2 := by
    rw [ubF_def, ubZ_top, ubZInfty_def, ubZTwo_def, show witnessMonDEQ.m = 1 from rfl, div_one]
    calc matrixLpOpNorm ⊤ witnessMonDEQ.C * (Real.sqrt 2 * matrixLpOpNorm 2 witnessMonDEQ.U)
        ≤ 1 * (Real.sqrt 2 * 1) := by
          gcongr
          exact mul_nonneg (Real.sqrt_nonneg _)
            (matrixLpOpNorm_nonneg (by decide : (1 : WithTop ℕ) ≤ 2) _)
      _ = Real.sqrt 2 := by ring
  have htop : lpNorm ⊤ (witnessMonDEQ.eval x - witnessMonDEQ.eval ![1, 0]) ≤
      (1 / 4 : ℝ) * Real.sqrt 2 := by
    calc lpNorm ⊤ (witnessMonDEQ.eval x - witnessMonDEQ.eval ![1, 0])
        ≤ witnessMonDEQ.ubF ⊤ * lpNorm ⊤ (x - ![1, 0]) :=
          witnessMonDEQ.eval_lpNorm_sub_le le_top x ![1, 0]
      _ ≤ Real.sqrt 2 * (1 / 4 : ℝ) :=
          mul_le_mul hubF ((mem_lpBall_iff ⊤).mp hx) (lpNorm_nonneg ⊤ _) (Real.sqrt_nonneg _)
      _ = (1 / 4 : ℝ) * Real.sqrt 2 := by ring
  have hshift : witnessEllipQ *ᵥ witnessMonDEQ.eval x + witnessEllipB =
      witnessMonDEQ.eval x - witnessMonDEQ.eval ![1, 0] := by
    rw [witnessEllipQ_def, witnessEllipB_def, Matrix.one_mulVec, witnessMonDEQ_eval_at_x0]
    ext i
    fin_cases i <;> simp ; ring
  rw [mem_outputEllipsoid_iff, hshift]
  have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc lpNorm 2 (witnessMonDEQ.eval x - witnessMonDEQ.eval ![1, 0])
      ≤ Real.sqrt 2 * lpNorm ⊤ (witnessMonDEQ.eval x - witnessMonDEQ.eval ![1, 0]) := by
        simpa using lpNorm_two_le_sqrt_mul_lpNorm_top
          (witnessMonDEQ.eval x - witnessMonDEQ.eval ![1, 0])
    _ ≤ Real.sqrt 2 * ((1 / 4 : ℝ) * Real.sqrt 2) := by gcongr
    _ = 1 / 2 := by linarith
    _ ≤ 1 := by norm_num

/-- Certification of $L_\infty$-robustness of `witnessMonDEQ` at `![1, 0]` with radius `1 / 4`
via `isEpsRobust_of_ellipWorstGap_neg_of_posDef` and `witnessMonDEQ_isEllipPopFeasible`. -/
theorem witnessMonDEQ_isEpsRobust_of_ellip :
    IsEpsRobust witnessMonDEQ ⊤ ![1, 0] (1 / 4) 0 := by
  refine isEpsRobust_of_ellipWorstGap_neg_of_posDef (by norm_num) witnessEllipQ_posDef
    witnessMonDEQ_isEllipPopFeasible fun i hi ↦ ?_
  fin_cases i
  · exact (hi rfl).elim
  · rw [ellipWorstGap_lt_zero_iff_of_posDef witnessEllipQ_posDef
      ⟨witnessMonDEQ.eval ![1, 0],
        isEllipPopFeasible_iff.mp witnessMonDEQ_isEllipPopFeasible ![1, 0]
          (mem_lpBall_self ⊤ ![1, 0] (by norm_num))⟩]
    intro ξ hξ
    rw [mem_outputEllipsoid_iff_sum_sq, witnessEllipQ_def, witnessEllipB_def,
      Matrix.one_mulVec, Fin.sum_univ_two] at hξ
    simp only [Fin.mk_one, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue] at hξ ⊢
    have h0 : (ξ 0 + -6) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ξ 1 + 0)]
    have h1 : (ξ 1 + 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ξ 0 + -6)]
    nlinarith [sq_nonneg (ξ 0 + -5), sq_nonneg (ξ 1 - 1)]

end CertificationAndProjection

end Papers.arxiv_2106_01453.MonDEQ
