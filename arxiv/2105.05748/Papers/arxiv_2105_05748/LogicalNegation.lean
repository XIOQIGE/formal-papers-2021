module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rodatz, Razin A. Shaikh, Lia Yeh,
   "Conversational Negation using Worldly Context in Compositional Distributional Semantics",
   arXiv:2105.05748 (v1), https://arxiv.org/abs/2105.05748. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05748.Hyponymy
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Logical Negations on Density Matrices

Formalizes Section 3 of Benjamin Rodatz, Razin A. Shaikh, and Lia Yeh, *Conversational Negation
using Worldly Context in Compositional Distributional Semantics* (`arXiv:2105.05748v1`), under
standard Lean axioms:

1. **Unitary non-reversal of Löwner order** (`sections/3-LogicalNegation.tex`, line 18; van de
   Wetering 2018): `exists_not_orderReversing_unitary`.
2. **Subtraction from identity negation** $\neg_{\mathrm{sub}} X := I - X$ (`\label{eq:id_minus}`):
   involution, positivity on normalized density matrices, orthogonal-subspace action on pure
   states, contrapositive crisp Löwner order (`isCrispHyponym_negSub_iff`,
   `\label{equation:contrapositive}`), exact invariance of $\kBA$ (`kBA_negSub`,
   `\label{equation:contrapositivek}`), and unit-trace positive-definite $2 \times 2$
   counterexamples over any `[RCLike 𝕜]` for graded $k$-hyponymy, $\khyp$, and $\kE$
   (`exists_not_isKHyponym_negSub`, `exists_kE_negSub_ne`).
3. **Support inverse, kernel inverse, and matrix inverse negation** (`\label{def:suppinv}`,
   `\label{eq:suppinv}`, `\label{def:kerinv}`): `negSupp`, `suppProj`, `negKer`,
   `negInvWeighted`, `negInv`, Moore–Penrose identification (`isMoorePenroseInverse_negSupp`,
   `negSupp_eq_pinv`), square-root support identities (`sqrt_mul_sqrt_negSupp`,
   `sqrt_negSupp_mul_sqrt`), link to `kHypGeneralized` (`kHypGeneralized_eq_negSupp`),
   spectral-filtering normalization and limit (`maxEigenvalue_add_smul_negKer_inv`,
   `spectralFilterInv_eq_inv_div_maxEigenvalue`, `tendsto_spectralFilterInv_negKer`), and
   positive definiteness of $\neg_{\mathrm{inv}, t}$.
4. **Normalization and eigenvector preservation** (line 75): `cfc_mulVec_of_mulVec_eq` and
   eigenvector preservation for $\neg_{\mathrm{sub}}$, $\neg_{\mathrm{supp}}$,
   $\neg_{\mathrm{ker}}$, $\neg_{\mathrm{inv}, t}$, and $\neg_{\mathrm{inv}}$.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2105_05748

private lemma diagonal_ofReal_sub {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n] (a b : n → ℝ) :
    (Matrix.diagonal fun i ↦ (a i : 𝕜)) - Matrix.diagonal (fun i ↦ (b i : 𝕜)) =
      Matrix.diagonal fun i ↦ ((a i - b i : ℝ) : 𝕜) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma one_sub_diagonal_ofReal {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n] (d : n → ℝ) :
    (1 : Matrix n n 𝕜) - Matrix.diagonal (fun i ↦ (d i : 𝕜)) =
      Matrix.diagonal fun i ↦ ((1 - d i : ℝ) : 𝕜) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma diagonal_ofReal_sub_smul {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (a b : n → ℝ) (k : ℝ) :
    (Matrix.diagonal fun i ↦ (b i : 𝕜)) - k • Matrix.diagonal (fun i ↦ (a i : 𝕜)) =
      Matrix.diagonal fun i ↦ ((b i - k * a i : ℝ) : 𝕜) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, map_sub, map_mul]
  · simp [hij]

/-! ### Unitary Non-Reversal of Löwner Order -/

section UnitaryNonReversal

/-- No unitary conjugation reverses the crisp Löwner order on normalized density matrices
(van de Wetering 2018): for every unitary $U$, there exist normalized density matrices
$A \sqsubseteq B$ such that $U B U^\dagger \not\sqsubseteq U A U^\dagger$. -/
theorem exists_not_orderReversing_unitary {𝕜 : Type*} [RCLike 𝕜] :
    ∀ U : Matrix.unitaryGroup (Fin 2) 𝕜,
      ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜,
        IsNormalizedDensity A ∧ IsNormalizedDensity B ∧ IsCrispHyponym A B ∧
        ¬IsCrispHyponym
          ((U : Matrix (Fin 2) (Fin 2) 𝕜) * B * (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ)
          ((U : Matrix (Fin 2) (Fin 2) 𝕜) * A * (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ) := by
  intro U
  let a : Fin 2 → ℝ := ![1 / 2, 0]
  let b : Fin 2 → ℝ := ![1, 0]
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal fun i ↦ (a i : 𝕜)
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal fun i ↦ (b i : 𝕜)
  refine ⟨A, B, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [posSemidef_diagonal_iff]
    intro i; fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by norm_num [a])
  · rw [one_sub_diagonal_ofReal, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by norm_num [a])
  · rw [posSemidef_diagonal_iff]
    intro i; fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by norm_num [b])
  · rw [one_sub_diagonal_ofReal, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by norm_num [b])
  · rw [isCrispHyponym_iff, diagonal_ofReal_sub, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by norm_num [a, b])
  · rw [isCrispHyponym_iff_isKHyponym_one, isKHyponym_conj_unitary_iff,
      ← isCrispHyponym_iff_isKHyponym_one, isCrispHyponym_iff, diagonal_ofReal_sub]
    intro hpsd
    have h0 : 0 ≤ RCLike.re (((a 0 - b 0 : ℝ) : 𝕜)) := by
      simpa using (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1
    rw [RCLike.ofReal_re] at h0; norm_num [a, b] at h0

end UnitaryNonReversal

/-! ### Subtraction from Identity Negation $\neg_{\mathrm{sub}}$ -/

section SubtractionNegationBasic

variable {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]

/-- **Subtraction from identity logical negation** $\neg_{\mathrm{sub}} X := I - X$. -/
def negSub (X : Matrix n n 𝕜) : Matrix n n 𝕜 := 1 - X

/-- Definitional expansion of `negSub`. -/
theorem negSub_def (X : Matrix n n 𝕜) : negSub X = 1 - X := by rfl

/-- Entrywise evaluation of `negSub`. -/
@[simp, grind =] theorem negSub_apply (X : Matrix n n 𝕜) (i j : n) :
    negSub X i j = (1 : Matrix n n 𝕜) i j - X i j := by rfl

/-- Applying $\neg_{\mathrm{sub}}$ twice is the identity operation. -/
@[simp] theorem negSub_negSub (X : Matrix n n 𝕜) : negSub (negSub X) = X := sub_sub_cancel 1 X

/-- $\neg_{\mathrm{sub}}$ preserves Hermiticity. -/
theorem isHermitian_negSub {X : Matrix n n 𝕜} (hX : X.IsHermitian) : (negSub X).IsHermitian :=
  isHermitian_one.sub hX

/-- $\neg_{\mathrm{sub}} X$ is positive semidefinite if and only if $X \sqsubseteq I$. -/
theorem posSemidef_negSub_iff (X : Matrix n n 𝕜) :
    (negSub X).PosSemidef ↔ IsCrispHyponym X 1 := by rfl

/-- $\neg_{\mathrm{sub}}$ preserves normalized density matrices ($0 \sqsubseteq X \sqsubseteq I$).
-/
@[simp] theorem isNormalizedDensity_negSub_iff (X : Matrix n n 𝕜) :
    IsNormalizedDensity (negSub X) ↔ IsNormalizedDensity X := by
  simp [isNormalizedDensity_iff, negSub_def, and_comm]

/-- Contrapositive equivalence for crisp Löwner order under $\neg_{\mathrm{sub}}$:
$A \sqsubseteq B \iff \neg_{\mathrm{sub}} B \sqsubseteq \neg_{\mathrm{sub}} A$. -/
@[simp] theorem isCrispHyponym_negSub_iff (A B : Matrix n n 𝕜) :
    IsCrispHyponym (negSub B) (negSub A) ↔ IsCrispHyponym A B := by
  have hsub : negSub A - negSub B = B - A := by simp [negSub_def]
  rw [isCrispHyponym_iff, isCrispHyponym_iff, hsub]

end SubtractionNegationBasic

section SubtractionNegationFintype

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- $\neg_{\mathrm{sub}}$ maps a pure basis projector $|u_i\rangle\langle u_i|$ to the sum of the
orthonormal projectors onto the orthogonal complement subspace. -/
theorem negSub_basisProjector_eq_sum_erase (U : Matrix.unitaryGroup n 𝕜) (i : n) :
    negSub (basisProjector U i) = ∑ j ∈ Finset.univ.erase i, basisProjector U j := by
  rw [negSub_def, ← sum_basisProjector U,
    ← Finset.add_sum_erase Finset.univ (basisProjector U) (Finset.mem_univ i), add_sub_cancel_left]

/-- A pure basis projector $|u_i\rangle\langle u_i|$ is orthogonal to
$\neg_{\mathrm{sub}}(|u_i\rangle\langle u_i|)$. -/
@[simp] theorem basisProjector_mul_negSub_self (U : Matrix.unitaryGroup n 𝕜) (i : n) :
    basisProjector U i * negSub (basisProjector U i) = 0 := by
  rw [negSub_def, Matrix.mul_sub, Matrix.mul_one, basisProjector_mul_self, sub_self]

/-- The positive spectral error part of $(\neg_{\mathrm{sub}} B, \neg_{\mathrm{sub}} A)$ coincides
with that of $(A, B)$. -/
@[simp] theorem errorPosPart_negSub (A B : Matrix n n 𝕜) :
    errorPosPart (negSub B) (negSub A) = errorPosPart A B := by
  have hsub : negSub A - negSub B = B - A := by simp [negSub_def]
  rw [errorPosPart_def, errorPosPart_def, hsub]

/-- The negative spectral error part of $(\neg_{\mathrm{sub}} B, \neg_{\mathrm{sub}} A)$ coincides
with that of $(A, B)$. -/
@[simp] theorem errorNegPart_negSub (A B : Matrix n n 𝕜) :
    errorNegPart (negSub B) (negSub A) = errorNegPart A B := by
  have hsub : negSub A - negSub B = B - A := by simp [negSub_def]
  rw [errorNegPart_def, errorNegPart_def, hsub]

/-- $\neg_{\mathrm{sub}}$ preserves $\kBA$ under contraposition:
$\kBA(\neg_{\mathrm{sub}} B, \neg_{\mathrm{sub}} A) = \kBA(A, B)$. -/
@[simp] theorem kBA_negSub (A B : Matrix n n 𝕜) :
    kBA (negSub B) (negSub A) = kBA A B := by simp [kBA_def]

end SubtractionNegationFintype

section SubtractionNegationCounterexamples

/-- When $B \sqsubseteq A$, the positive spectral error part $(B - A)_+$ vanishes. -/
theorem errorPosPart_eq_zero_of_isCrispHyponym_symm {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hBA : IsCrispHyponym B A) :
    errorPosPart A B = 0 := by
  rw [errorPosPart_def]
  refine (cfc_congr fun x hx ↦ max_eq_right ?_).trans (cfc_const_zero ℝ (B - A))
  have hneg : -x ∈ spectrum ℝ (A - B) := by
    rw [spectrum.mem_iff, map_neg]
    intro h
    have h' : IsUnit (algebraMap ℝ (Matrix n n 𝕜) x - (B - A)) := by
      convert h.neg using 1
      abel
    exact (spectrum.mem_iff.mp hx) h'
  linarith [spectrum_nonneg_of_nonneg hBA.nonneg hneg]

/-- When $B \sqsubseteq A$ and $B$ is Hermitian, the negative spectral error part is $A - B$. -/
theorem errorNegPart_eq_sub_of_isCrispHyponym_symm {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hB : B.IsHermitian) (hBA : IsCrispHyponym B A) :
    errorNegPart A B = A - B := by
  have hA : A.IsHermitian := by simpa using hB.add hBA.isHermitian
  have hsub := errorPosPart_sub_errorNegPart hA hB
  rwa [errorPosPart_eq_zero_of_isCrispHyponym_symm hBA, zero_sub, neg_eq_iff_eq_neg,
    neg_sub] at hsub

private lemma cfc_diagonal_ofReal {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f (Matrix.diagonal fun i : n ↦ (d i : 𝕜)) =
      Matrix.diagonal fun i : n ↦ (f (d i) : 𝕜) := by
  have hD : (Matrix.diagonal fun i : n ↦ (d i : 𝕜)).IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro i; exact RCLike.conj_ofReal (d i)
  ext i j; let e : n → 𝕜 := Pi.single j 1
  have hv : (Matrix.diagonal fun k : n ↦ (d k : 𝕜)).toEuclideanLin (WithLp.toLp 2 e) =
      (d j : 𝕜) • WithLp.toLp 2 e := by
    ext k; change ((Matrix.diagonal fun l : n ↦ (d l : 𝕜)) *ᵥ e) k = (d j : 𝕜) * e k
    rw [Matrix.mulVec_diagonal]; by_cases hkj : k = j <;> simp [e, hkj]
  have hi : (cfc f (Matrix.diagonal fun k : n ↦ (d k : 𝕜)) *ᵥ e) i = (f (d j) : 𝕜) * e i :=
    congrArg (fun x : EuclideanSpace 𝕜 n ↦ x.ofLp i)
      (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f hv)
  rw [Matrix.mulVec_single] at hi
  by_cases hij : i = j
  · subst hij; simpa [e] using hi
  · simpa [e, Pi.single_eq_of_ne hij, hij] using hi

private lemma frobenius_norm_sq_diagonal_ofReal {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (d : n → ℝ) :
    ‖(Matrix.diagonal fun i : n ↦ (d i : 𝕜))‖ ^ 2 = ∑ i : n, d i ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma negSub_witness_props {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal fun i ↦ ((![(3 / 4 : ℝ), 1 / 4] i) : 𝕜)
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal fun i ↦ ((![(1 / 2 : ℝ), 1 / 2] i) : 𝕜)
    A.PosDef ∧ B.PosDef ∧ IsNormalizedDensity A ∧ IsNormalizedDensity B ∧
      A.trace = 1 ∧ B.trace = 1 := by
  intro A B
  have hA_pd : A.PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> exact RCLike.ofReal_pos.mpr (by norm_num)
  have hB_pd : B.PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> exact RCLike.ofReal_pos.mpr (by norm_num)
  refine ⟨hA_pd, hB_pd, ⟨hA_pd.posSemidef, ?_⟩, ⟨hB_pd.posSemidef, ?_⟩, ?_, ?_⟩
  · rw [one_sub_diagonal_ofReal, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by norm_num)
  · rw [one_sub_diagonal_ofReal, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by norm_num)
  · simp only [A, trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← map_add]; norm_num
  · simp only [B, trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← map_add]; norm_num

/-- $\neg_{\mathrm{sub}}$ does not satisfy the contrapositive identity with $k = k'$ for graded
$k$-hyponymy or $\khyp$: there exist unit-trace positive-definite normalized density matrices
$A, B \in M_2(\mathbb{K})$ and $k \in [0, 1]$ with $A \sqsubseteq_k B$,
$\neg_{\mathrm{sub}} B \not\sqsubseteq_k \neg_{\mathrm{sub}} A$, and
$\khyp(\neg_{\mathrm{sub}} B, \neg_{\mathrm{sub}} A) \ne \khyp(A, B)$. -/
theorem exists_not_isKHyponym_negSub {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (A B : Matrix (Fin 2) (Fin 2) 𝕜) (k : ℝ),
      A.PosDef ∧ B.PosDef ∧ IsNormalizedDensity A ∧ IsNormalizedDensity B ∧
      A.trace = 1 ∧ B.trace = 1 ∧ k ∈ Set.Icc (0 : ℝ) 1 ∧
      IsKHyponym k A B ∧ ¬IsKHyponym k (negSub B) (negSub A) ∧
      kHyp (negSub B) (negSub A) ≠ kHyp A B := by
  let a : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal fun i ↦ (a i : 𝕜)
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal fun i ↦ (b i : 𝕜)
  obtain ⟨hA_pd, hB_pd, hA_norm, hB_norm, hAtr, hBtr⟩ := negSub_witness_props (𝕜 := 𝕜)
  have hk_mem : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hAB : IsKHyponym (2 / 3) A B := by
    rw [isKHyponym_iff, diagonal_ofReal_sub_smul, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by norm_num [a, b])
  have hnot : ¬IsKHyponym (2 / 3) (negSub B) (negSub A) := by
    rw [isKHyponym_iff, negSub_def, negSub_def, one_sub_diagonal_ofReal, one_sub_diagonal_ofReal,
      diagonal_ofReal_sub_smul]
    intro hpsd
    have h0 : 0 ≤ RCLike.re ((((1 - a 0) - (2 / 3 : ℝ) * (1 - b 0) : ℝ) : 𝕜)) := by
      simpa using (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1
    rw [RCLike.ofReal_re] at h0; norm_num [a, b] at h0
  have hkHyp_ne : kHyp (negSub B) (negSub A) ≠ kHyp A B := by
    intro heq
    have hle : (2 / 3 : ℝ) ≤ kHyp A B := by
      rw [kHyp_def]; exact le_csSup ⟨1, fun _ hk ↦ hk.1.2⟩ ⟨hk_mem, hAB⟩
    rw [← heq] at hle
    have hnegB_psd : (negSub B).PosSemidef := ((isNormalizedDensity_negSub_iff B).mpr hB_norm).1
    have hnegA_psd : (negSub A).PosSemidef := ((isNormalizedDensity_negSub_iff A).mpr hA_norm).1
    exact hnot ((isKHyponym_kHyp hnegB_psd hnegA_psd).mono_left hle hnegB_psd)
  exact ⟨A, B, 2 / 3, hA_pd, hB_pd, hA_norm, hB_norm, hAtr, hBtr, hk_mem, hAB, hnot, hkHyp_ne⟩

/-- $\neg_{\mathrm{sub}}$ does not satisfy the contrapositive identity with $k = k'$ for $\kE$:
there exist unit-trace positive-definite normalized density matrices $A, B \in M_2(\mathbb{K})$
such that $\kE(\neg_{\mathrm{sub}} B, \neg_{\mathrm{sub}} A) \ne \kE(A, B)$. -/
theorem exists_kE_negSub_ne {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜,
      A.PosDef ∧ B.PosDef ∧ IsNormalizedDensity A ∧ IsNormalizedDensity B ∧
      A.trace = 1 ∧ B.trace = 1 ∧
      kE (negSub B) (negSub A) ≠ kE A B := by
  let a : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal fun i ↦ (a i : 𝕜)
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal fun i ↦ (b i : 𝕜)
  obtain ⟨hA_pd, hB_pd, hA_norm, hB_norm, hAtr, hBtr⟩ := negSub_witness_props (𝕜 := 𝕜)
  refine ⟨A, B, hA_pd, hB_pd, hA_norm, hB_norm, hAtr, hBtr, ?_⟩
  rw [kE_def, kE_def, errorNegPart_negSub]
  have hE : errorNegPart A B = Matrix.diagonal fun i ↦ ((max (-(b i - a i)) 0 : ℝ) : 𝕜) := by
    rw [errorNegPart_def, diagonal_ofReal_sub, cfc_diagonal_ofReal]
  have hnegB : negSub B = Matrix.diagonal fun i ↦ ((1 - b i : ℝ) : 𝕜) := by
    rw [negSub_def, one_sub_diagonal_ofReal]
  have hEnorm_sq : ‖errorNegPart A B‖ ^ 2 = 1 / 16 := by
    rw [hE, frobenius_norm_sq_diagonal_ofReal, Fin.sum_univ_two]; norm_num [a, b]
  have hAnorm_sq : ‖A‖ ^ 2 = 5 / 8 := by
    rw [frobenius_norm_sq_diagonal_ofReal, Fin.sum_univ_two]; norm_num [a]
  have hnegBnorm_sq : ‖negSub B‖ ^ 2 = 1 / 2 := by
    rw [hnegB, frobenius_norm_sq_diagonal_ofReal, Fin.sum_univ_two]; norm_num [b]
  have hE_ne : ‖errorNegPart A B‖ ≠ 0 := fun h0 ↦ by rw [h0] at hEnorm_sq; norm_num at hEnorm_sq
  have hA_ne : ‖A‖ ≠ 0 := fun h0 ↦ by rw [h0] at hAnorm_sq; norm_num at hAnorm_sq
  have hnegB_ne : ‖negSub B‖ ≠ 0 := fun h0 ↦ by rw [h0] at hnegBnorm_sq; norm_num at hnegBnorm_sq
  intro heq
  have hdiv : ‖errorNegPart A B‖ / ‖negSub B‖ = ‖errorNegPart A B‖ / ‖A‖ := by linarith
  have hnorm_eq : ‖negSub B‖ = ‖A‖ :=
    (mul_left_cancel₀ hE_ne ((div_eq_div_iff hnegB_ne hA_ne).mp hdiv)).symm
  have hsq := congrArg (· ^ 2) hnorm_eq
  rw [hnegBnorm_sq, hAnorm_sq] at hsq; norm_num at hsq

end SubtractionNegationCounterexamples

/-! ### Support Inverse, Kernel Inverse, and Matrix Inverse Negation -/

section SupportAndKernelInverse

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Support inverse logical negation** $\neg_{\mathrm{supp}} X := \mathrm{cfc}(\cdot^{-1}, X)$.
-/
def negSupp (X : Matrix n n 𝕜) : Matrix n n 𝕜 := cfc (fun x : ℝ ↦ x⁻¹) X

/-- Definitional expansion of `negSupp`. -/
theorem negSupp_def (X : Matrix n n 𝕜) : negSupp X = cfc (fun x : ℝ ↦ x⁻¹) X := by rfl

/-- The **support projector** $\mathbb{I}_{\mathrm{supp}}$ onto the support of a Hermitian matrix.
-/
def suppProj (X : Matrix n n 𝕜) : Matrix n n 𝕜 := cfc (fun x : ℝ ↦ if x = 0 then 0 else 1) X

/-- Definitional expansion of `suppProj`. -/
theorem suppProj_def (X : Matrix n n 𝕜) :
    suppProj X = cfc (fun x : ℝ ↦ if x = 0 then 0 else 1) X := by rfl

/-- **Kernel inverse logical negation** $\neg_{\mathrm{ker}} X := \mathrm{cfc}(1_{\{0\}}, X)$. -/
def negKer (X : Matrix n n 𝕜) : Matrix n n 𝕜 := cfc (fun x : ℝ ↦ if x = 0 then 1 else 0) X

/-- Definitional expansion of `negKer`. -/
theorem negKer_def (X : Matrix n n 𝕜) :
    negKer X = cfc (fun x : ℝ ↦ if x = 0 then 1 else 0) X := by rfl

/-- **Weighted matrix inverse logical negation**
$\neg_{\mathrm{inv}, t} X := t\,\neg_{\mathrm{supp}} X + (1 - t)\,\neg_{\mathrm{ker}} X$. -/
def negInvWeighted (t : ℝ) (X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  t • negSupp X + (1 - t) • negKer X

/-- Definitional expansion of `negInvWeighted`. -/
theorem negInvWeighted_def (t : ℝ) (X : Matrix n n 𝕜) :
    negInvWeighted t X = t • negSupp X + (1 - t) • negKer X := by rfl

/-- **Matrix inverse logical negation**
$\neg_{\mathrm{inv}} X := \frac{1}{2}\neg_{\mathrm{supp}} X + \frac{1}{2}\neg_{\mathrm{ker}} X$.
-/
def negInv (X : Matrix n n 𝕜) : Matrix n n 𝕜 := negInvWeighted (1 / 2) X

/-- Definitional expansion of `negInv`. -/
theorem negInv_def (X : Matrix n n 𝕜) : negInv X = negInvWeighted (1 / 2) X := by rfl

/-- Spectral decomposition of $\neg_{\mathrm{supp}} X$ for positive semidefinite $X$. -/
theorem negSupp_eq_sum_eigenProjector {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    negSupp X = ∑ i : n,
      ((if 0 < hX.1.eigenvalues i then (hX.1.eigenvalues i)⁻¹ else 0 : ℝ) : 𝕜) •
        eigenProjector hX.1 i := by
  rw [negSupp_def, cfc_eq_sum_eigenProjector hX.1 (fun x : ℝ ↦ x⁻¹)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hX.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
  · simp [← h0]
  · simp [hpos]

/-- Spectral decomposition of $\mathrm{suppProj}(X)$ for positive semidefinite $X$. -/
theorem suppProj_eq_sum_eigenProjector {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    suppProj X = ∑ i : n,
      (if 0 < hX.1.eigenvalues i then (1 : 𝕜) else 0) • eigenProjector hX.1 i := by
  rw [suppProj_def, cfc_eq_sum_eigenProjector hX.1 (fun x : ℝ ↦ if x = 0 then 0 else 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hX.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
  · simp [← h0]
  · simp [hpos, hpos.ne']

/-- Spectral decomposition of $\neg_{\mathrm{ker}} X$ for Hermitian $X$. -/
theorem negKer_eq_sum_eigenProjector {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    negKer X = ∑ i : n, (if hX.eigenvalues i = 0 then (1 : 𝕜) else 0) • eigenProjector hX i := by
  rw [negKer_def, cfc_eq_sum_eigenProjector hX (fun x : ℝ ↦ if x = 0 then 1 else 0)]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h0 : hX.eigenvalues i = 0 <;> simp [h0]

/-- `negSupp X` is Hermitian for every matrix `X`. -/
theorem isHermitian_negSupp (X : Matrix n n 𝕜) : (negSupp X).IsHermitian := by
  rw [negSupp_def, isHermitian_iff_isSelfAdjoint]; exact cfc_predicate (fun x : ℝ ↦ x⁻¹) X

/-- `suppProj X` is Hermitian for every matrix `X`. -/
theorem isHermitian_suppProj (X : Matrix n n 𝕜) : (suppProj X).IsHermitian := by
  rw [suppProj_def, isHermitian_iff_isSelfAdjoint]; exact cfc_predicate _ X

/-- `negKer X` is Hermitian for every matrix `X`. -/
theorem isHermitian_negKer (X : Matrix n n 𝕜) : (negKer X).IsHermitian := by
  rw [negKer_def, isHermitian_iff_isSelfAdjoint]; exact cfc_predicate _ X

/-- `negSupp X` is positive semidefinite whenever `X` is positive semidefinite. -/
theorem posSemidef_negSupp {X : Matrix n n 𝕜} (hX : X.PosSemidef) : (negSupp X).PosSemidef := by
  rw [negSupp_def, ← nonneg_iff_posSemidef]
  exact cfc_nonneg fun _ hx ↦ inv_nonneg.mpr (spectrum_nonneg_of_nonneg hX.nonneg hx)

/-- `suppProj X` is positive semidefinite for every matrix `X`. -/
theorem posSemidef_suppProj (X : Matrix n n 𝕜) : (suppProj X).PosSemidef := by
  rw [suppProj_def, ← nonneg_iff_posSemidef]
  exact cfc_nonneg fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]

/-- `negKer X` is positive semidefinite for every matrix `X`. -/
theorem posSemidef_negKer (X : Matrix n n 𝕜) : (negKer X).PosSemidef := by
  rw [negKer_def, ← nonneg_iff_posSemidef]
  exact cfc_nonneg fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]

/-- `negSupp` is an involution on Hermitian matrices. -/
@[simp] theorem negSupp_negSupp {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    negSupp (negSupp X) = X := by
  rw [negSupp_def, negSupp_def,
    ← cfc_comp (fun x : ℝ ↦ x⁻¹) (fun x : ℝ ↦ x⁻¹) X hX.isSelfAdjoint
      ((X.finite_real_spectrum.image _).continuousOn _) (X.finite_real_spectrum.continuousOn _)]
  exact (cfc_congr fun x _ ↦ inv_inv x).trans (cfc_id' ℝ X hX.isSelfAdjoint)

/-- For a Hermitian matrix $X$, $X (\neg_{\mathrm{supp}} X) = \mathrm{suppProj}(X)$. -/
@[simp] theorem mul_negSupp_self {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    X * negSupp X = suppProj X := by
  rw [negSupp_def, suppProj_def, hX.mul_cfc]
  exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]

/-- For a Hermitian matrix $X$, $(\neg_{\mathrm{supp}} X) X = \mathrm{suppProj}(X)$. -/
@[simp] theorem negSupp_mul_self {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    negSupp X * X = suppProj X := by
  rw [negSupp_def, suppProj_def, hX.cfc_mul]
  exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]

/-- `suppProj X` is idempotent ($\mathbb{I}_{\mathrm{supp}}^2 = \mathbb{I}_{\mathrm{supp}}$). -/
@[simp] theorem suppProj_mul_self (X : Matrix n n 𝕜) : suppProj X * suppProj X = suppProj X := by
  rw [suppProj_def]
  by_cases hX : X.IsHermitian
  · rw [← _root_.cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _)
      (X.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]
  · have hSA : ¬IsSelfAdjoint X := by rwa [← isHermitian_iff_isSelfAdjoint]
    simp [cfc_apply_of_not_predicate X hSA]

/-- `negKer X` is idempotent. -/
@[simp] theorem negKer_mul_self (X : Matrix n n 𝕜) : negKer X * negKer X = negKer X := by
  rw [negKer_def]
  by_cases hX : X.IsHermitian
  · rw [← _root_.cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _)
      (X.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]
  · have hSA : ¬IsSelfAdjoint X := by rwa [← isHermitian_iff_isSelfAdjoint]
    simp [cfc_apply_of_not_predicate X hSA]

/-- For a Hermitian matrix $X$, $\mathrm{suppProj}(X) X = X$. -/
@[simp] theorem suppProj_mul_eq_self {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    suppProj X * X = X := by
  rw [suppProj_def, hX.cfc_mul]
  exact (cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]).trans
    (cfc_id' ℝ X hX.isSelfAdjoint)

/-- For a Hermitian matrix $X$, $X\,\mathrm{suppProj}(X) = X$. -/
@[simp] theorem mul_suppProj_eq_self {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    X * suppProj X = X := by
  rw [suppProj_def, hX.mul_cfc]
  exact (cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]).trans
    (cfc_id' ℝ X hX.isSelfAdjoint)

/-- For any matrix $X$, $\mathrm{suppProj}(X) (\neg_{\mathrm{supp}} X) = \neg_{\mathrm{supp}} X$.
-/
@[simp] theorem suppProj_mul_negSupp (X : Matrix n n 𝕜) :
    suppProj X * negSupp X = negSupp X := by
  rw [suppProj_def, negSupp_def, ← _root_.cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _)
    (X.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]

/-- For any matrix $X$, $(\neg_{\mathrm{supp}} X) \mathrm{suppProj}(X) = \neg_{\mathrm{supp}} X$.
-/
@[simp] theorem negSupp_mul_suppProj (X : Matrix n n 𝕜) :
    negSupp X * suppProj X = negSupp X := by
  rw [suppProj_def, negSupp_def, ← _root_.cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _)
    (X.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]

/-- $\neg_{\mathrm{supp}} X$ is the Moore–Penrose pseudoinverse of any Hermitian matrix $X$. -/
theorem isMoorePenroseInverse_negSupp {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    X.IsMoorePenroseInverse (negSupp X) := by
  rw [isMoorePenroseInverse_iff, mul_negSupp_self hX, negSupp_mul_self hX,
    suppProj_mul_eq_self hX, suppProj_mul_negSupp X]
  exact ⟨rfl, rfl, isHermitian_suppProj X, isHermitian_suppProj X⟩

/-- For any Hermitian matrix $X$, $\neg_{\mathrm{supp}} X$ equals `X.pinv`. -/
theorem negSupp_eq_pinv {X : Matrix n n 𝕜} (hX : X.IsHermitian) : negSupp X = X.pinv :=
  (isMoorePenroseInverse_negSupp hX).eq X.isMoorePenroseInverse_pinv

/-- $\neg_{\mathrm{supp}} X$ has the same rank as $X$ for any Hermitian matrix $X$. -/
@[simp] theorem rank_negSupp {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    (negSupp X).rank = X.rank :=
  (isMoorePenroseInverse_negSupp hX).isReflexiveInverse.rank_eq

/-- When a Hermitian matrix $X$ is invertible, $\neg_{\mathrm{supp}} X = X^{-1}$. -/
theorem negSupp_eq_inv_of_isUnit {X : Matrix n n 𝕜} (hX : X.IsHermitian) (hU : IsUnit X) :
    negSupp X = X⁻¹ :=
  (isInnerInverse_iff_eq_inv hU).mp (isMoorePenroseInverse_negSupp hX).isInnerInverse

/-- When $X$ is positive definite, $\neg_{\mathrm{supp}} X = X^{-1}$. -/
theorem negSupp_eq_inv_of_posDef {X : Matrix n n 𝕜} (hX : X.PosDef) : negSupp X = X⁻¹ :=
  negSupp_eq_inv_of_isUnit hX.isHermitian hX.isUnit

/-- For a Hermitian matrix $X$, $\mathrm{suppProj}(X) + \neg_{\mathrm{ker}} X = I$. -/
@[simp] theorem suppProj_add_negKer {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    suppProj X + negKer X = 1 := by
  rw [suppProj_def, negKer_def, ← _root_.cfc_add (a := X)
    (hf := X.finite_real_spectrum.continuousOn _) (hg := X.finite_real_spectrum.continuousOn _)]
  exact (cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]).trans
    (cfc_const_one ℝ X hX.isSelfAdjoint)

/-- $\neg_{\mathrm{ker}} X = I - \mathrm{suppProj}(X)$ for any Hermitian matrix $X$. -/
theorem negKer_eq_one_sub_suppProj {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    negKer X = 1 - suppProj X := eq_sub_of_add_eq' (suppProj_add_negKer hX)

/-- For a Hermitian matrix $X$, $X (\neg_{\mathrm{ker}} X) = 0$. -/
@[simp] theorem mul_negKer_self {X : Matrix n n 𝕜} (hX : X.IsHermitian) : X * negKer X = 0 := by
  rw [negKer_eq_one_sub_suppProj hX, Matrix.mul_sub, Matrix.mul_one, mul_suppProj_eq_self hX,
    sub_self]

/-- For a Hermitian matrix $X$, $(\neg_{\mathrm{ker}} X) X = 0$. -/
@[simp] theorem negKer_mul_eq_zero {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    negKer X * X = 0 := by
  rw [negKer_eq_one_sub_suppProj hX, Matrix.sub_mul, Matrix.one_mul, suppProj_mul_eq_self hX,
    sub_self]

/-- Orthogonality of support inverse and kernel inverse:
$(\neg_{\mathrm{supp}} X)(\neg_{\mathrm{ker}} X) = 0$. -/
@[simp] theorem negSupp_mul_negKer {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    negSupp X * negKer X = 0 := by
  rw [negKer_eq_one_sub_suppProj hX, Matrix.mul_sub, Matrix.mul_one, negSupp_mul_suppProj X,
    sub_self]

/-- Applying the kernel inverse twice yields the support projector $\mathbb{I}_{\mathrm{supp}}$.
-/
@[simp] theorem negKer_negKer_eq_suppProj {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    negKer (negKer X) = suppProj X := by
  rw [negKer_def, negKer_def, suppProj_def,
    ← cfc_comp (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0)
      (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) X hX.isSelfAdjoint
      ((X.finite_real_spectrum.image _).continuousOn _) (X.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]

/-- $\neg_{\mathrm{ker}}$ and $\neg_{\mathrm{sub}}$ act identically on $\ker X$: for every
vector $v$ with $X v = 0$, $(\neg_{\mathrm{ker}} X) v = (\neg_{\mathrm{sub}} X) v = v$. -/
theorem negKer_mulVec_eq_negSub_mulVec_of_mulVec_eq_zero {X : Matrix n n 𝕜}
    (hX : X.IsHermitian) {v : n → 𝕜} (hv : X *ᵥ v = 0) :
    negKer X *ᵥ v = negSub X *ᵥ v ∧ negKer X *ᵥ v = v := by
  have hsupp : suppProj X *ᵥ v = 0 := by
    rw [← negSupp_mul_self hX, ← mulVec_mulVec, hv, mulVec_zero]
  have hker : negKer X *ᵥ v = v := by
    rw [negKer_eq_one_sub_suppProj hX, sub_mulVec, one_mulVec, hsupp, sub_zero]
  have hsub : negSub X *ᵥ v = v := by rw [negSub_def, sub_mulVec, one_mulVec, hv, sub_zero]
  exact ⟨hker.trans hsub.symm, hker⟩

/-- For positive semidefinite $X$, $X^{1/2} (\neg_{\mathrm{supp}} X)^{1/2} =
\mathrm{suppProj}(X)$. -/
theorem sqrt_mul_sqrt_negSupp {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    CFC.sqrt X * CFC.sqrt (negSupp X) = suppProj X := by
  have hsqrt (A : Matrix n n 𝕜) (hA : A.PosSemidef) : CFC.sqrt A = cfc Real.sqrt A := by
    refine (CFC.sqrt_eq_iff _ _ hA.nonneg (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).mpr ?_
    rw [← _root_.cfc_mul (a := A) _ _ (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)]
    exact (cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA.nonneg hx)).trans
      (cfc_id' ℝ A hA.1.isSelfAdjoint)
  have h2 : CFC.sqrt (negSupp X) = cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) X := by
    rw [hsqrt (negSupp X) (posSemidef_negSupp hX), negSupp_def,
      ← cfc_comp Real.sqrt (fun x : ℝ ↦ x⁻¹) X hX.1.isSelfAdjoint
        ((X.finite_real_spectrum.image _).continuousOn _) (X.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ Real.sqrt_inv x
  rw [hsqrt X hX, h2, suppProj_def, ← _root_.cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _)
    (X.finite_real_spectrum.continuousOn _), cfc_eq_sum_eigenProjector hX.1,
    cfc_eq_sum_eigenProjector hX.1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hX.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
  · simp [← h0]
  · simp [hpos.ne', mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

/-- For positive semidefinite $X$, $(\neg_{\mathrm{supp}} X)^{1/2} X^{1/2} =
\mathrm{suppProj}(X)$. -/
theorem sqrt_negSupp_mul_sqrt {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    CFC.sqrt (negSupp X) * CFC.sqrt X = suppProj X := by
  have h := congrArg conjTranspose (sqrt_mul_sqrt_negSupp hX)
  rwa [conjTranspose_mul, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)).1.eq,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (negSupp X))).1.eq,
    (isHermitian_suppProj X).eq] at h

/-- Expresses generalized $k$-hyponymy directly in terms of $\neg_{\mathrm{supp}} B$. -/
theorem kHypGeneralized_eq_negSupp (A B : Matrix n n 𝕜) :
    kHypGeneralized A B =
      (maxEigenvalue (CFC.sqrt (negSupp B) * A * CFC.sqrt (negSupp B)))⁻¹ := by
  rw [kHypGeneralized_def, negSupp_def]

/-- Spectral-filtering regularization of the kernel inverse: setting zero eigenvalues of $X$ to
$\varepsilon > 0$, inverting, and scaling by $\varepsilon$. -/
def spectralFilterInv (ε : ℝ) (X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  cfc (fun x : ℝ ↦ if x = 0 then 1 else ε * x⁻¹) X

/-- Definitional expansion of `spectralFilterInv`. -/
theorem spectralFilterInv_def (ε : ℝ) (X : Matrix n n 𝕜) :
    spectralFilterInv ε X = cfc (fun x : ℝ ↦ if x = 0 then 1 else ε * x⁻¹) X := by rfl

/-- For a Hermitian matrix $X$,
$(X + \varepsilon\,\neg_{\mathrm{ker}} X) \cdot \mathrm{spectralFilterInv}(\varepsilon, X) =
\varepsilon I$. -/
theorem mul_spectralFilterInv (ε : ℝ) {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    (X + ε • negKer X) * spectralFilterInv ε X = ε • 1 := by
  have hreg : X + ε • negKer X = cfc (fun x : ℝ ↦ x + ε * (if x = 0 then 1 else 0)) X := by
    calc X + ε • negKer X
        = cfc (fun x : ℝ ↦ x) X + cfc (fun x : ℝ ↦ ε * (if x = 0 then 1 else 0)) X := by
          rw [cfc_id' ℝ X hX.isSelfAdjoint, negKer_def,
            ← cfc_smul ε _ X (X.finite_real_spectrum.continuousOn _)]; rfl
      _ = cfc (fun x : ℝ ↦ x + ε * (if x = 0 then 1 else 0)) X :=
          (_root_.cfc_add (hf := X.finite_real_spectrum.continuousOn _)
            (hg := X.finite_real_spectrum.continuousOn _)).symm
  rw [hreg, spectralFilterInv_def, ← _root_.cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _)
    (X.finite_real_spectrum.continuousOn _)]
  have hconst :
      cfc (fun x : ℝ ↦ (x + ε * (if x = 0 then 1 else 0)) * (if x = 0 then 1 else ε * x⁻¹)) X =
        cfc (fun _ : ℝ ↦ ε) X :=
    cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx, mul_comm x]
  rw [hconst, cfc_const ε X hX.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

private lemma posSemidef_smul_one_sub_iff {M : Matrix n n 𝕜} (hM : M.IsHermitian) (c : ℝ) :
    (c • (1 : Matrix n n 𝕜) - M).PosSemidef ↔ ∀ j, hM.eigenvalues j ≤ c := by
  have hsub : c • (1 : Matrix n n 𝕜) - M =
      Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hM.eigenvectorUnitary
        (Matrix.diagonal fun j : n ↦ ((c - hM.eigenvalues j : ℝ) : 𝕜)) := by
    calc c • (1 : Matrix n n 𝕜) - M
        = cfc (fun _ : ℝ ↦ c) M - cfc (fun x : ℝ ↦ x) M := by
          rw [cfc_const c M hM.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
            cfc_id' ℝ M hM.isSelfAdjoint]
      _ = cfc (fun x : ℝ ↦ c - x) M :=
          (_root_.cfc_sub (a := M) _ _ (M.finite_real_spectrum.continuousOn _)
            (M.finite_real_spectrum.continuousOn _)).symm
      _ = _ := by rw [hM.cfc_eq]; rfl
  rw [hsub, Unitary.conjStarAlgAut_apply,
    IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe, posSemidef_diagonal_iff]
  exact forall_congr' fun j ↦ by rw [RCLike.ofReal_nonneg, sub_nonneg]

/-- For a singular positive semidefinite matrix $X$ and $\varepsilon > 0$ at most every positive
eigenvalue of $X$, the maximum eigenvalue of $(X + \varepsilon\,\neg_{\mathrm{ker}} X)^{-1}$ is
$\varepsilon^{-1}$. -/
theorem maxEigenvalue_add_smul_negKer_inv {X : Matrix n n 𝕜} (hX : X.PosSemidef)
    (hsing : ∃ i, hX.1.eigenvalues i = 0) {ε : ℝ} (hε : 0 < ε)
    (hε_le : ∀ i, 0 < hX.1.eigenvalues i → ε ≤ hX.1.eigenvalues i) :
    maxEigenvalue (X + ε • negKer X)⁻¹ = ε⁻¹ := by
  let f : ℝ → ℝ := fun x ↦ if x = 0 then ε⁻¹ else x⁻¹
  have hmul : (X + ε • negKer X) * (ε⁻¹ • spectralFilterInv ε X) = 1 := by
    rw [Matrix.mul_smul, mul_spectralFilterInv ε hX.1, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have hinv_cfc : (X + ε • negKer X)⁻¹ = cfc f X := by
    rw [Matrix.inv_eq_right_inv hmul, spectralFilterInv_def,
      ← cfc_smul ε⁻¹ _ X (X.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;>
      simp [f, hx, ← mul_assoc, inv_mul_cancel₀ hε.ne']
  have hH : (X + ε • negKer X)⁻¹.IsHermitian := by
    rw [hinv_cfc, isHermitian_iff_isSelfAdjoint]; exact cfc_predicate f X
  have hupper_psd : (ε⁻¹ • (1 : Matrix n n 𝕜) - (X + ε • negKer X)⁻¹).PosSemidef := by
    have hdiff : ε⁻¹ • (1 : Matrix n n 𝕜) - (X + ε • negKer X)⁻¹ =
        cfc (fun x : ℝ ↦ ε⁻¹ - f x) X := by
      rw [hinv_cfc, ← Algebra.algebraMap_eq_smul_one, ← cfc_const ε⁻¹ X hX.1.isSelfAdjoint,
        ← _root_.cfc_sub (a := X) _ _ (X.finite_real_spectrum.continuousOn _)
          (X.finite_real_spectrum.continuousOn _)]
    rw [hdiff, hX.1.cfc_eq, IsHermitian.cfc]
    change (Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hX.1.eigenvectorUnitary
      (Matrix.diagonal fun i : n ↦ ((ε⁻¹ - f (hX.1.eigenvalues i) : ℝ) : 𝕜))).PosSemidef
    rw [Unitary.conjStarAlgAut_apply,
      IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe, posSemidef_diagonal_iff]
    intro i; refine RCLike.ofReal_nonneg.mpr ?_
    rcases (hX.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
    · simp [f, ← h0]
    · simp only [f, hpos.ne', ↓reduceIte, sub_nonneg]; exact inv_anti₀ hε (hε_le i hpos)
  rcases hsing with ⟨i₀, hi₀⟩
  have hle_eps : maxEigenvalue (X + ε • negKer X)⁻¹ ≤ ε⁻¹ := by
    rw [maxEigenvalue_eq_sSup hH]
    refine csSup_le ⟨hH.eigenvalues i₀, Set.mem_range_self i₀⟩ ?_
    rintro _ ⟨j, rfl⟩; exact (posSemidef_smul_one_sub_iff hH ε⁻¹).mp hupper_psd j
  have heps_le : ε⁻¹ ≤ maxEigenvalue (X + ε • negKer X)⁻¹ := by
    set μ : ℝ := maxEigenvalue (X + ε • negKer X)⁻¹
    have hμ_psd : (μ • (1 : Matrix n n 𝕜) - (X + ε • negKer X)⁻¹).PosSemidef := by
      refine (posSemidef_smul_one_sub_iff hH μ).mpr fun j ↦ ?_
      rw [show μ = sSup (Set.range hH.eigenvalues) from maxEigenvalue_eq_sSup hH]
      exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self j)
    let v : EuclideanSpace 𝕜 n := hX.1.eigenvectorBasis i₀
    have hvX : X.toEuclideanLin v = ((0 : ℝ) : 𝕜) • v := by
      have h := hX.1.toEuclideanLin_eigenvectorBasis i₀; rwa [hi₀] at h
    have hvInv : (X + ε • negKer X)⁻¹ *ᵥ v.ofLp = ((ε⁻¹ : ℝ) : 𝕜) • v.ofLp := by
      have h := hX.1.toEuclideanLin_cfc_apply_of_apply_eq_smul f hvX
      rw [← hinv_cfc] at h
      ext i
      simpa [f, Pi.smul_apply, smul_eq_mul] using
        congrArg (fun x : EuclideanSpace 𝕜 n ↦ x.ofLp i) h
    have hvnorm : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have horth : ⟪v, v⟫_𝕜 = 1 := by simp [v]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
    have hnn := hμ_psd.re_dotProduct_nonneg v.ofLp
    have hval :
        RCLike.re (star v.ofLp ⬝ᵥ ((μ • (1 : Matrix n n 𝕜) - (X + ε • negKer X)⁻¹) *ᵥ v.ofLp)) =
          μ - ε⁻¹ := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hvInv, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, hvnorm, smul_eq_mul, mul_one, map_sub, RCLike.smul_re, RCLike.one_re,
        mul_one, RCLike.ofReal_re]
    linarith
  exact le_antisymm hle_eps heps_le

/-- Spectral-filtering normalization theorem: for a singular positive semidefinite matrix $X$ and
$\varepsilon > 0$ at most every positive eigenvalue of $X$, setting zero eigenvalues to
$\varepsilon$, inverting, and normalizing to highest eigenvalue $1$ produces
`spectralFilterInv ε X`. -/
theorem spectralFilterInv_eq_inv_div_maxEigenvalue {X : Matrix n n 𝕜} (hX : X.PosSemidef)
    (hsing : ∃ i, hX.1.eigenvalues i = 0) {ε : ℝ} (hε : 0 < ε)
    (hε_le : ∀ i, 0 < hX.1.eigenvalues i → ε ≤ hX.1.eigenvalues i) :
    spectralFilterInv ε X =
      (maxEigenvalue (X + ε • negKer X)⁻¹)⁻¹ • (X + ε • negKer X)⁻¹ := by
  rw [maxEigenvalue_add_smul_negKer_inv hX hsing hε hε_le, inv_inv]
  have hmul : (X + ε • negKer X) * (ε⁻¹ • spectralFilterInv ε X) = 1 := by
    rw [Matrix.mul_smul, mul_spectralFilterInv ε hX.1, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  rw [Matrix.inv_eq_right_inv hmul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]

/-- The kernel inverse is the limit of matrix regularization by spectral filtering:
as $\varepsilon \to 0$, $\mathrm{spectralFilterInv}(\varepsilon, X) \to \neg_{\mathrm{ker}} X$. -/
theorem tendsto_spectralFilterInv_negKer (X : Matrix n n 𝕜) :
    Tendsto (fun ε : ℝ ↦ spectralFilterInv ε X) (𝓝 0) (𝓝 (negKer X)) := by
  have hfun (t : ℝ) :
      Tendsto (fun ε : ℝ ↦ if t = 0 then (1 : ℝ) else ε * t⁻¹) (𝓝 0)
        (𝓝 (if t = 0 then (1 : ℝ) else 0)) := by
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ht, ↓reduceIte]
      have hc : Continuous (fun ε : ℝ ↦ ε * t⁻¹) := continuous_id.mul continuous_const
      simpa using hc.tendsto 0
  exact TauCeti.tendsto_matrix_cfc_fun hfun X

/-- Functional-calculus representation of the convex mixture $\neg_{\mathrm{inv}, t} X$. -/
theorem negInvWeighted_eq_cfc (t : ℝ) (X : Matrix n n 𝕜) :
    negInvWeighted t X = cfc (fun x : ℝ ↦ if x = 0 then 1 - t else t * x⁻¹) X := by
  rw [negInvWeighted_def, negSupp_def, negKer_def,
    ← cfc_smul t (fun x : ℝ ↦ x⁻¹) X (X.finite_real_spectrum.continuousOn _),
    ← cfc_smul (1 - t) (fun x : ℝ ↦ if x = 0 then 1 else 0) X
      (X.finite_real_spectrum.continuousOn _),
    ← _root_.cfc_add (hf := X.finite_real_spectrum.continuousOn _)
      (hg := X.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]

/-- For $t \in [0, 1]$ and positive semidefinite $X$, $\neg_{\mathrm{inv}, t} X$ is positive
semidefinite. -/
theorem posSemidef_negInvWeighted {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {X : Matrix n n 𝕜} (hX : X.PosSemidef) : (negInvWeighted t X).PosSemidef :=
  ((posSemidef_negSupp hX).smul ht₀).add ((posSemidef_negKer X).smul (sub_nonneg.mpr ht₁))

/-- For positive semidefinite $X$, $\neg_{\mathrm{inv}} X$ is positive semidefinite. -/
theorem posSemidef_negInv {X : Matrix n n 𝕜} (hX : X.PosSemidef) : (negInv X).PosSemidef :=
  posSemidef_negInvWeighted (by norm_num) (by norm_num) hX

/-- For $t \in (0, 1)$ and positive semidefinite $X$, $\neg_{\mathrm{inv}, t} X$ is positive
definite (spanning both the support and the kernel of $X$). -/
theorem posDef_negInvWeighted {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    {X : Matrix n n 𝕜} (hX : X.PosSemidef) : (negInvWeighted t X).PosDef := by
  rw [(posSemidef_negInvWeighted ht₀.le ht₁.le hX).posDef_iff_isUnit]
  let G : Matrix n n 𝕜 := cfc (fun x : ℝ ↦ if x = 0 then (1 - t)⁻¹ else t⁻¹ * x) X
  have hmul : negInvWeighted t X * G = 1 := by
    rw [negInvWeighted_eq_cfc t X, ← _root_.cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _)
      (X.finite_real_spectrum.continuousOn _)]
    have h1 :
        cfc (fun x : ℝ ↦
            (if x = 0 then 1 - t else t * x⁻¹) *
              (if x = 0 then (1 - t)⁻¹ else t⁻¹ * x)) X = cfc (fun _ : ℝ ↦ (1 : ℝ)) X := by
      refine cfc_congr fun x _ ↦ ?_
      by_cases hx : x = 0
      · simp [hx, mul_inv_cancel₀ (sub_ne_zero.mpr ht₁.ne')]
      · have htne : t ≠ 0 := ht₀.ne'; simp only [hx, ↓reduceIte]; field_simp
    rw [h1, cfc_const_one ℝ X hX.1.isSelfAdjoint]
  exact ⟨⟨negInvWeighted t X, G, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

/-- For positive semidefinite $X$, $\neg_{\mathrm{inv}} X$ is strictly positive definite. -/
theorem posDef_negInv {X : Matrix n n 𝕜} (hX : X.PosSemidef) : (negInv X).PosDef :=
  posDef_negInvWeighted (by norm_num) (by norm_num) hX

/-- If two Hermitian matrices $A$ and $B$ have the same null space, then
$\mathrm{suppProj}(A) = \mathrm{suppProj}(B)$. -/
theorem suppProj_eq_of_ker_eq {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hker : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin) :
    suppProj A = suppProj B := by
  have hzero_mul_negKer {M₁ M₂ : Matrix n n 𝕜} (hM₁ : M₁.IsHermitian)
      (hle : LinearMap.ker M₁.mulVecLin ≤ LinearMap.ker M₂.mulVecLin) :
      M₂ * negKer M₁ = 0 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    simp only [toLin'_apply, ← mulVec_mulVec, zero_mulVec]
    have hv : negKer M₁ *ᵥ v ∈ LinearMap.ker M₁.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, mul_negKer_self hM₁, zero_mulVec]
    exact hle hv
  have hBA_ker : suppProj B * negKer A = 0 := by
    rw [← negSupp_mul_self hB, Matrix.mul_assoc, hzero_mul_negKer hA hker.le, Matrix.mul_zero]
  have hAB_ker : suppProj A * negKer B = 0 := by
    rw [← negSupp_mul_self hA, Matrix.mul_assoc, hzero_mul_negKer hB hker.symm.le, Matrix.mul_zero]
  have hBA : suppProj B = suppProj B * suppProj A := by
    rwa [negKer_eq_one_sub_suppProj hA, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hBA_ker
  have hAB : suppProj A = suppProj A * suppProj B := by
    rwa [negKer_eq_one_sub_suppProj hB, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hAB_ker
  calc suppProj A = suppProj A * suppProj B := hAB
    _ = (suppProj A)ᴴ * (suppProj B)ᴴ := by
        rw [(isHermitian_suppProj A).eq, (isHermitian_suppProj B).eq]
    _ = (suppProj B * suppProj A)ᴴ := (conjTranspose_mul _ _).symm
    _ = (suppProj B)ᴴ := by rw [← hBA]
    _ = suppProj B := (isHermitian_suppProj B).eq

end SupportAndKernelInverse

/-! ### Normalization and Eigenvector Preservation -/

section EigenvectorPreservation

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Functional calculus preserves eigenvectors of a Hermitian matrix: if $X v = \mu v$, then
$\mathrm{cfc}(f, X) v = f(\mu) v$. -/
theorem cfc_mulVec_of_mulVec_eq {X : Matrix n n 𝕜} (hX : X.IsHermitian)
    (f : ℝ → ℝ) {μ : ℝ} {v : n → 𝕜} (hv : X *ᵥ v = (μ : 𝕜) • v) :
    (cfc f X) *ᵥ v = (f μ : 𝕜) • v := by
  have hx : X.toEuclideanLin (WithLp.toLp 2 v) = (μ : 𝕜) • WithLp.toLp 2 v := by
    ext i
    change (X *ᵥ v) i = (μ : 𝕜) * v i
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hv i
  have hcfc := hX.toEuclideanLin_cfc_apply_of_apply_eq_smul f hx
  ext i
  change ((cfc f X) *ᵥ v) i = (f μ : 𝕜) * v i
  exact congrArg (fun x : EuclideanSpace 𝕜 n ↦ x.ofLp i) hcfc

/-- Subtraction negation preserves eigenvectors of any square matrix: if $X v = \mu v$, then
$(\neg_{\mathrm{sub}} X) v = (1 - \mu) v$. -/
theorem negSub_mulVec_of_mulVec_eq {X : Matrix n n 𝕜} {μ : 𝕜} {v : n → 𝕜}
    (hv : X *ᵥ v = μ • v) : negSub X *ᵥ v = (1 - μ) • v := by
  rw [negSub_def, sub_mulVec, one_mulVec, hv, sub_smul, one_smul]

/-- Support inverse preserves eigenvectors of a Hermitian matrix: if $X v = \mu v$, then
$(\neg_{\mathrm{supp}} X) v = \mu^{-1} v$ (with $0^{-1} = 0$). -/
theorem negSupp_mulVec_of_mulVec_eq {X : Matrix n n 𝕜} (hX : X.IsHermitian)
    {μ : ℝ} {v : n → 𝕜} (hv : X *ᵥ v = (μ : 𝕜) • v) :
    negSupp X *ᵥ v = (μ⁻¹ : 𝕜) • v := by
  rw [negSupp_def, ← RCLike.ofReal_inv]
  exact cfc_mulVec_of_mulVec_eq hX (fun x : ℝ ↦ x⁻¹) hv

/-- Kernel inverse preserves eigenvectors of a Hermitian matrix: if $X v = \mu v$, then
$(\neg_{\mathrm{ker}} X) v = 1_{\{0\}}(\mu) v$. -/
theorem negKer_mulVec_of_mulVec_eq {X : Matrix n n 𝕜} (hX : X.IsHermitian)
    {μ : ℝ} {v : n → 𝕜} (hv : X *ᵥ v = (μ : 𝕜) • v) :
    negKer X *ᵥ v = ((if μ = 0 then (1 : ℝ) else 0 : ℝ) : 𝕜) • v := by
  rw [negKer_def]
  exact cfc_mulVec_of_mulVec_eq hX (fun x : ℝ ↦ if x = 0 then 1 else 0) hv

/-- Weighted matrix inverse negation preserves eigenvectors of a Hermitian matrix. -/
theorem negInvWeighted_mulVec_of_mulVec_eq (t : ℝ) {X : Matrix n n 𝕜} (hX : X.IsHermitian)
    {μ : ℝ} {v : n → 𝕜} (hv : X *ᵥ v = (μ : 𝕜) • v) :
    negInvWeighted t X *ᵥ v = ((if μ = 0 then 1 - t else t * μ⁻¹ : ℝ) : 𝕜) • v := by
  rw [negInvWeighted_eq_cfc]
  exact cfc_mulVec_of_mulVec_eq hX (fun x : ℝ ↦ if x = 0 then 1 - t else t * x⁻¹) hv

/-- Equal-weight matrix inverse negation preserves eigenvectors of a Hermitian matrix. -/
theorem negInv_mulVec_of_mulVec_eq {X : Matrix n n 𝕜} (hX : X.IsHermitian)
    {μ : ℝ} {v : n → 𝕜} (hv : X *ᵥ v = (μ : 𝕜) • v) :
    negInv X *ᵥ v = ((if μ = 0 then (1 / 2 : ℝ) else (1 / 2) * μ⁻¹ : ℝ) : 𝕜) • v := by
  rw [negInv_def, negInvWeighted_mulVec_of_mulVec_eq (1 / 2) hX hv]
  congr 2; split_ifs <;> norm_num

end EigenvectorPreservation

end Papers.arxiv_2105_05748
