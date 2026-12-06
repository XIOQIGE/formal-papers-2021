module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaik Basheeruddin Shah, Vijay Kumar
   Chakka, Arikatla Satyanarayana Reddy, "Orthogonal and Non-Orthogonal Signal Representations
   Using New Transformation Matrices Having NPM Structure", arXiv:2107.06173 (v1),
   https://arxiv.org/abs/2107.06173, DOI: https://doi.org/10.1109/TSP.2020.2971936. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2107_06173.Defs
public import Papers.arxiv_2107_06173.PeriodDictionaries
public import Papers.arxiv_2107_06173.PeriodEstimation
public import Papers.arxiv_2107_06173.WeightedMinNormDict

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Papers.arxiv_2107_06173.ConjugatePairSums
import Papers.arxiv_2107_06173.DictBasisEquiv
import Papers.arxiv_2107_06173.NestedPeriodicDFT
import Papers.arxiv_2107_06173.NonOrthogonalNPM
import Papers.arxiv_2107_06173.OrthogonalCCPT
import TauCeti.Data.ZMod.FinEquiv

/-!
# Computational Complexity, Transform Comparison, and Non-Divisor Subspaces

Formalizes Section VIII-B.1, Table III, Table IV, and Section VIII-C of Shah–Chakka–Reddy
(`arXiv:2107.06173v1`):

* **Section VIII-B.1**: Subspace-wise complex conjugate symmetry `fareyConjEquiv` of the Farey
  dictionary, proof that $\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H$ and its inverse have purely real
  entries, conjugate-symmetry characterization of $\hat{\mathbf{b}}$ for real vs. complex signals,
  and a complex-signal symmetry-breaking witness.
* **Table III**: Exact diagonal-scaled Gram matrix multiplication/addition counts versus Table III
  literal formulas, proving exact agreement on multiplications, the asymptotic $75\%$ reduction
  ratio $(N + 1) / (4N + 2)$, and the exact addition discrepancies $N(\hat{N} - 1)$ and
  $2N(\hat{N} - 1)$.
* **Table IV**: Entry types (complex/real/integer), exact RPT power-of-2 orthogonality criterion
  `(rptMatrix N)ᵀ * rptMatrix N` diagonal iff `∃ k, N = 2 ^ k`, and comparison across DFT,
  CCPT$^{(1)}$, CCPT$^{(2)}$, OCCPT, and RPT.
* **Section VIII-C**: Minimum period-estimation data length
  $N_{\min} = \max_{P_i, P_j \in P}(P_i + P_j - \gcd(P_i, P_j))$, non-divisor subspace
  dictionary rank/invertibility across all five bases, and the concrete $P = \{6, 8\}$,
  $N_{\min} = 12$ example showing full rank, invertibility, and non-orthogonality.

## Main declarations

* `Papers.arxiv_2107_06173.fareyConjEquiv`, `fareyPeriodDict_fareyConjEquiv`,
  `fareyGram_im_eq_zero`, `inv_fareyGram_im_eq_zero`,
  `farey_weightedMinNormCoeff_conj_iff_im_eq_zero`,
  `farey_weightedMinNormCoeff_complex_discrepancy`.
* `Papers.arxiv_2107_06173.gramMatMulRealMults`, `gramMatMulRealAdds`,
  `gramMatMulComplexMults`, `gramMatMulComplexAdds`, `tableIIICcptMults`, `tableIIICcptAdds`,
  `tableIIIFareyMults`, `tableIIIFareyAdds`, `tableIII_mults_ratio`,
  `tableIII_adds_discrepancy`, `tableIII_adds_discrepancy_witness_twelve`.
* `Papers.arxiv_2107_06173.rptMatrix_eq_intCast`, `exists_dftNPMMatrix_im_ne_zero`,
  `rptBlock_mul_self_apply`, `isDiag_transpose_rptMatrix_mul_self_iff`,
  `isDiag_conjTranspose_rptMatrix_mul_self_iff`, `tableIV_transform_comparison`.
* `Papers.arxiv_2107_06173.minPeriodLength`, `candidateDivisorUnion`,
  `minPeriodLength_pair`, `periodSumTotient_candidateDivisorUnion_pair`,
  `minPeriodLength_le_periodSumTotient`, `nonDivisorSquareDict`, `isUnit_nonDivisorSquareDict`,
  `example_six_eight_nonDivisor`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2107.06173v1`): Section VIII-B.1,
  Table III, Table IV, and Section VIII-C (lines 1985–2060).

## Formalization Notes

Table III (lines 2006–2007) states the addition counts for computing
$\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H$ as $N^2 \hat{N} + N \hat{N} - N^2 - N$ (CCPT/RPT) and
$4 N^2 \hat{N} + 2 N \hat{N} - 2 N^2 - 2 N$ (Farey), which exceed exact diagonal-scaled matrix
multiplication addition counts by $N(\hat{N} - 1)$ and $2 N(\hat{N} - 1)$ for all $N \ge 1,
\hat{N} \ge 2$ (`tableIII_adds_discrepancy`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_06173

open scoped BigOperators Matrix ComplexConjugate

/-! ### Part 1: Farey subspace-wise conjugate symmetry (Section VIII-B.1) -/

private noncomputable def coprimeSetEquiv (p : ℕ) (hp : 1 ≤ p) :
    Fin p.totient ≃ {k : ℕ // k ∈ coprimeSet p} :=
  Equiv.ofBijective (fun j ↦ ⟨coprimeOrderEmb p hp j, coprimeOrderEmb_mem hp j⟩) (by
    refine ⟨fun j₁ j₂ h ↦ (coprimeOrderEmb p hp).injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨k, hk⟩
    have hr : k ∈ Set.range (coprimeOrderEmb p hp) := by
      rw [coprimeOrderEmb_def, Finset.range_orderEmbOfFin]; exact hk
    rcases hr with ⟨j, rfl⟩
    exact ⟨j, rfl⟩)

private def coprimeSetConjPerm (p : ℕ) : Equiv.Perm {k : ℕ // k ∈ coprimeSet p} where
  toFun x := ⟨if p ≤ 2 then x.1 else p - x.1, by
    rcases mem_coprimeSet_iff.mp x.2 with ⟨⟨hk1, hkp⟩, hcop⟩
    split_ifs with hp2
    · exact x.2
    · have hk_lt : x.1 < p := lt_of_le_of_ne hkp fun h ↦ by
        rw [h, Nat.coprime_self] at hcop; omega
      exact mem_coprimeSet_iff.mpr
        ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left (le_of_lt hk_lt)).mpr hcop⟩⟩
  invFun x := ⟨if p ≤ 2 then x.1 else p - x.1, by
    rcases mem_coprimeSet_iff.mp x.2 with ⟨⟨hk1, hkp⟩, hcop⟩
    split_ifs with hp2
    · exact x.2
    · have hk_lt : x.1 < p := lt_of_le_of_ne hkp fun h ↦ by
        rw [h, Nat.coprime_self] at hcop; omega
      exact mem_coprimeSet_iff.mpr
        ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left (le_of_lt hk_lt)).mpr hcop⟩⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    split_ifs with hp2
    · rfl
    · have := (mem_coprimeSet_iff.mp x.2).1.2; omega
  right_inv x := by
    apply Subtype.ext
    dsimp only
    split_ifs with hp2
    · rfl
    · have := (mem_coprimeSet_iff.mp x.2).1.2; omega

/-- Order-preserving conjugate involution on `Fin p.totient` sending coprime residue $k \in U_p$
to $p - k$ for $p \ge 3$ and fixing $k = 1$ for $p \le 2$. -/
noncomputable def coprimeConjPerm (p : ℕ) (hp : 1 ≤ p) : Equiv.Perm (Fin p.totient) :=
  (coprimeSetEquiv p hp).trans ((coprimeSetConjPerm p).trans (coprimeSetEquiv p hp).symm)

private lemma coprimeConjPerm_self_eq (p : ℕ) (hp : 1 ≤ p) (j : Fin p.totient) :
    coprimeOrderEmb p hp (coprimeConjPerm p hp j) =
      if p ≤ 2 then coprimeOrderEmb p hp j else p - coprimeOrderEmb p hp j :=
  congrArg Subtype.val
    ((coprimeSetEquiv p hp).apply_symm_apply
      (coprimeSetConjPerm p (coprimeSetEquiv p hp j)))

private lemma coprimeConjPerm_involutive (p : ℕ) (hp : 1 ≤ p) (j : Fin p.totient) :
    coprimeConjPerm p hp (coprimeConjPerm p hp j) = j := by
  apply (coprimeOrderEmb p hp).injective
  rw [coprimeConjPerm_self_eq, coprimeConjPerm_self_eq]
  split_ifs with hp2
  · rfl
  · have hm := mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp j)
    have hlt : coprimeOrderEmb p hp j < p :=
      lt_of_le_of_ne hm.1.2 fun h ↦ by rw [h, Nat.coprime_self] at hm; omega
    omega

private lemma star_dftAtom_local (p : ℕ) [NeZero p] (m n : ℤ) :
    star (dftAtom p m n) = dftAtom p ((p : ℤ) - m) n := by
  have hst (x : ZMod p) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    rw [← starRingEnd_apply, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
      AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rw [dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar, hst]
  congr 1; simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub, neg_mul]

/-- Subspace-wise complex-conjugate column involution on `Fin (periodSumTotient S)`. -/
noncomputable def fareyConjEquiv (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    Equiv.Perm (Fin (periodSumTotient S)) :=
  (periodIndexEquiv S).symm.trans
    ((Equiv.sigmaCongrRight fun i ↦
        coprimeConjPerm (periodEmb S i) (periodEmb_pos hS i)).trans
      (periodIndexEquiv S))

theorem fareyConjEquiv_def (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    fareyConjEquiv S hS =
      (periodIndexEquiv S).symm.trans
        ((Equiv.sigmaCongrRight fun i ↦
            coprimeConjPerm (periodEmb S i) (periodEmb_pos hS i)).trans
          (periodIndexEquiv S)) := by rfl

@[simp]
theorem fareyConjEquiv_apply_equiv (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p)
    (i : Fin S.card) (j : Fin (periodEmb S i).totient) :
    fareyConjEquiv S hS (periodIndexEquiv S ⟨i, j⟩) =
      periodIndexEquiv S ⟨i, coprimeConjPerm (periodEmb S i) (periodEmb_pos hS i) j⟩ := by
  rw [fareyConjEquiv_def]; simp

/-- `fareyConjEquiv S hS` is an involution on columns. -/
theorem fareyConjEquiv_involutive (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p)
    (J : Fin (periodSumTotient S)) :
    fareyConjEquiv S hS (fareyConjEquiv S hS J) = J := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (periodIndexEquiv S).surjective J
  rw [fareyConjEquiv_apply_equiv, fareyConjEquiv_apply_equiv, coprimeConjPerm_involutive]

/-- `periodColWeight` is invariant under `fareyConjEquiv`. -/
theorem periodColWeight_fareyConjEquiv (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) (f : ℕ → ℝ)
    (J : Fin (periodSumTotient S)) :
    periodColWeight S f (fareyConjEquiv S hS J) = periodColWeight S f J := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (periodIndexEquiv S).surjective J
  rw [fareyConjEquiv_apply_equiv, periodColWeight_apply_equiv, periodColWeight_apply_equiv]

/-- Columns of the Farey dictionary exhibit subspace-wise complex conjugate symmetry. -/
theorem fareyPeriodDict_fareyConjEquiv (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p)
    (n : Fin N) (J : Fin (periodSumTotient S)) :
    fareyPeriodDict N S n (fareyConjEquiv S hS J) = star (fareyPeriodDict N S n J) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (periodIndexEquiv S).surjective J
  have hp : 1 ≤ periodEmb S i := periodEmb_pos hS i
  have : NeZero (periodEmb S i) := ⟨by omega⟩
  rw [fareyConjEquiv_apply_equiv, fareyPeriodDict_def, assemblePeriodDict_apply_equiv,
    assemblePeriodDict_apply_equiv, fareyGenBlock_apply, fareyGenBlock_apply,
    dite_eq_left hp, dite_eq_left hp, coprimeConjPerm_self_eq (periodEmb S i) hp j]
  split_ifs with hp2
  · rcases mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp j) with ⟨⟨hk1, hkp⟩, hcop⟩
    have hcop1 : coprimeOrderEmb (periodEmb S i) hp j = 1 := by
      rcases (by omega : periodEmb S i = 1 ∨ periodEmb S i = 2) with h1 | h2
      · omega
      · by_contra hne
        have h2j : coprimeOrderEmb (periodEmb S i) hp j = 2 := by omega
        rw [h2j, h2, Nat.coprime_self] at hcop
        omega
    rw [hcop1]
    rcases (by omega : periodEmb S i = 1 ∨ periodEmb S i = 2) with h1 | h2
    · rw [h1, dftAtom_def, Nat.cast_one, Nat.cast_one, Int.cast_one, div_one, mul_one,
        show 2 * ↑Real.pi * Complex.I * (((n : ℕ) : ℤ) : ℂ) =
          ((n : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, star_one]
    · have hreal : dftAtom 2 (1 : ℤ) ((n : ℕ) : ℤ) =
          (((-1 : ℝ) ^ ((n : ℕ) : ℤ) : ℝ) : ℂ) := by
        rw [dftAtom_def, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one,
          show 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (((n : ℕ) : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
            (((n : ℕ) : ℤ) : ℂ) * (↑Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rw [h2, Nat.cast_one, hreal, Complex.star_def, Complex.conj_ofReal]
  · have hlt : coprimeOrderEmb (periodEmb S i) hp j < periodEmb S i := by
      have hm := mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp j)
      exact lt_of_le_of_ne hm.1.2 fun h ↦ by rw [h, Nat.coprime_self] at hm; omega
    rw [star_dftAtom_local (periodEmb S i), Nat.cast_sub (le_of_lt hlt)]

/-- Because `fareyPeriodDict N S` has subspace-wise conjugate symmetry, the weighted Gram matrix
$\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H$ has purely real entries. -/
theorem fareyGram_im_eq_zero {N : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) (f : ℕ → ℝ)
    (n₁ n₂ : Fin N) :
    ((fareyPeriodDict N S * periodWeightInvSqMatrix S f *
      (fareyPeriodDict N S)ᴴ) n₁ n₂).im = 0 := by
  set F := fareyPeriodDict N S
  set TinvSq := periodWeightInvSqMatrix S f
  set G := F * TinvSq * Fᴴ
  have hG_entry : ∀ a b, G a b =
      ∑ J : Fin (periodSumTotient S),
        F a J * ((((periodColWeight S f J) ^ 2)⁻¹ : ℝ) : ℂ) * star (F b J) := fun a b ↦ by
    simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply, TinvSq,
      periodWeightInvSqMatrix_apply]
    have hdiag : ∀ J, (∑ k, F a k * (if k = J then ((((periodColWeight S f k) ^ 2)⁻¹ : ℝ) : ℂ)
        else 0)) = F a J * ((((periodColWeight S f J) ^ 2)⁻¹ : ℝ) : ℂ) := fun J ↦ by
      rw [Finset.sum_eq_single J]
      · simp
      · intro k _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ J) hnot
    refine Finset.sum_congr rfl fun J _ ↦ by rw [hdiag J]
  have hconj : star (G n₁ n₂) = G n₁ n₂ := by
    rw [hG_entry n₁ n₂, star_sum]
    have hsum : (∑ J : Fin (periodSumTotient S),
          star (F n₁ J * ((((periodColWeight S f J) ^ 2)⁻¹ : ℝ) : ℂ) * star (F n₂ J))) =
        ∑ J : Fin (periodSumTotient S),
          F n₁ (fareyConjEquiv S hS J) *
            ((((periodColWeight S f (fareyConjEquiv S hS J)) ^ 2)⁻¹ : ℝ) : ℂ) *
            star (F n₂ (fareyConjEquiv S hS J)) := by
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have h1 : F n₁ (fareyConjEquiv S hS J) = star (F n₁ J) :=
        fareyPeriodDict_fareyConjEquiv N S hS n₁ J
      have h2 : F n₂ (fareyConjEquiv S hS J) = star (F n₂ J) :=
        fareyPeriodDict_fareyConjEquiv N S hS n₂ J
      have hw : periodColWeight S f (fareyConjEquiv S hS J) = periodColWeight S f J :=
        periodColWeight_fareyConjEquiv S hS f J
      rw [h1, h2, hw, star_star, star_mul, star_mul, star_star, Complex.star_def,
        Complex.conj_ofReal, ← Complex.star_def]
      ring
    rw [hsum, Equiv.sum_comp (fareyConjEquiv S hS) (fun J ↦
        F n₁ J * ((((periodColWeight S f J) ^ 2)⁻¹ : ℝ) : ℂ) * star (F n₂ J))]
  rw [Complex.star_def] at hconj
  exact Complex.conj_eq_iff_im.mp hconj

/-- The inverse Gram matrix $(\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H)^{-1}$ for the Farey
dictionary also has purely real entries when $N \le \hat{N}$ and $f > 0$ on $S$. -/
theorem inv_fareyGram_im_eq_zero {N : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p)
    (hle : N ≤ periodSumTotient S) {f : ℕ → ℝ} (hf : ∀ p ∈ S, 0 < f p) (n₁ n₂ : Fin N) :
    ((fareyPeriodDict N S * periodWeightInvSqMatrix S f *
      (fareyPeriodDict N S)ᴴ)⁻¹ n₁ n₂).im = 0 := by
  set G := fareyPeriodDict N S * periodWeightInvSqMatrix S f * (fareyPeriodDict N S)ᴴ
  set GR : Matrix (Fin N) (Fin N) ℝ := G.map Complex.re
  have hG_map : G = GR.map Complex.ofRealHom := by
    ext a b
    apply Complex.ext
    · simp [GR]
    · simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_im]
      dsimp only [G]
      exact fareyGram_im_eq_zero hS f a b
  have hG_unit : IsUnit G :=
    isUnit_mul_periodWeightInvSq_mul_conjTranspose
      (injective_conjTranspose_fareyPeriodDict_mulVec hS hle) hf
  have hG_det : G.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det G).mp hG_unit).ne_zero
  have hGR_det : GR.det ≠ 0 := by
    rw [hG_map] at hG_det
    change (Complex.ofRealHom.mapMatrix GR).det ≠ 0 at hG_det
    rw [← RingHom.map_det Complex.ofRealHom] at hG_det
    exact fun h ↦ hG_det (by simp [h])
  have hG_inv : G⁻¹ = GR⁻¹.map Complex.ofRealHom := by
    have hmul : G * (GR⁻¹.map Complex.ofRealHom) = 1 := by
      rw [hG_map, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hGR_det.isUnit,
        Matrix.map_one Complex.ofRealHom Complex.ofRealHom.map_zero Complex.ofRealHom.map_one]
    exact Matrix.inv_eq_right_inv hmul
  rw [hG_inv]; simp

/-- Subspace-wise complex conjugate symmetry of $\hat{\mathbf{b}}$ holds for the Farey dictionary
if and only if the input signal $x$ is purely real (`lines 2013–2018`). -/
theorem farey_weightedMinNormCoeff_conj_iff_im_eq_zero {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) {f : ℕ → ℝ} (hf : ∀ p ∈ S, 0 < f p)
    (x : Fin N → ℂ) :
    let bHat := weightedMinNormCoeff (fareyPeriodDict N S) (periodWeightInvSqMatrix S f) x
    (∀ J, bHat (fareyConjEquiv S hS J) = star (bHat J)) ↔ ∀ n, (x n).im = 0 := by
  intro bHat
  set F := fareyPeriodDict N S
  set TinvSq := periodWeightInvSqMatrix S f
  set G := F * TinvSq * Fᴴ
  set y := G⁻¹ *ᵥ x
  have hbHat_y : bHat = TinvSq *ᵥ (Fᴴ *ᵥ y) := by
    dsimp only [bHat, y, G]
    rw [weightedMinNormCoeff_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hF_conj : ∀ a b, F a (fareyConjEquiv S hS b) = star (F a b) := fun a b ↦
    fareyPeriodDict_fareyConjEquiv N S hS a b
  have hGinv_star : ∀ a b, star (G⁻¹ a b) = G⁻¹ a b := fun a b ↦ by
    rw [Complex.star_def, Complex.conj_eq_iff_im.mpr (inv_fareyGram_im_eq_zero hS hle hf a b)]
  constructor
  · intro hsym n
    have hx : F *ᵥ bHat = x :=
      mulVec_weightedMinNormCoeff (injective_conjTranspose_fareyPeriodDict_mulVec hS hle) hf x
    have hstar : star (x n) = x n := by
      rw [← congrFun hx n, Matrix.mulVec, dotProduct, star_sum]
      have hsum : (∑ J : Fin (periodSumTotient S), star (F n J * bHat J)) =
          ∑ J : Fin (periodSumTotient S),
            F n (fareyConjEquiv S hS J) * bHat (fareyConjEquiv S hS J) :=
        Finset.sum_congr rfl fun J _ ↦ by
          rw [star_mul, ← hsym J, ← hF_conj n J, mul_comm]
      rw [hsum]
      exact Equiv.sum_comp (fareyConjEquiv S hS) (fun J ↦ F n J * bHat J)
    rw [Complex.star_def] at hstar
    exact Complex.conj_eq_iff_im.mp hstar
  · intro hx_real J
    have hy_real : ∀ n, star (y n) = y n := fun n ↦ by
      simp only [y, Matrix.mulVec, dotProduct, star_sum, star_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hGinv_star n k, Complex.star_def, Complex.conj_eq_iff_im.mpr (hx_real k), mul_comm]
    have hb_apply : ∀ K, bHat K =
        ((((periodColWeight S f K) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ n, star (F n K) * y n := fun K ↦ by
      rw [hbHat_y]
      dsimp only [TinvSq]
      rw [periodWeightInvSqMatrix_def, Matrix.mulVec_diagonal]
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    rw [hb_apply (fareyConjEquiv S hS J), hb_apply J, star_mul, Complex.star_def,
      Complex.conj_ofReal, ← Complex.star_def, star_sum,
      periodColWeight_fareyConjEquiv S hS f J,
      mul_comm (∑ n, star (star (F n J) * y n))]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hF_conj n J, star_star, star_mul, star_star, hy_real n, mul_comm]

/-- For any complex signal (`∃ n, (x n).im ≠ 0`), subspace-wise conjugate symmetry of
$\hat{\mathbf{b}}$ breaks, with an explicit $N = 3, S = \{1, 3\}$ witness (`line 2018`). -/
theorem farey_weightedMinNormCoeff_complex_discrepancy :
    (∀ {N : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) (_hle : N ≤ periodSumTotient S)
        {f : ℕ → ℝ} (_hf : ∀ p ∈ S, 0 < f p) {x : Fin N → ℂ},
        (∃ n, (x n).im ≠ 0) →
        let bHat := weightedMinNormCoeff (fareyPeriodDict N S) (periodWeightInvSqMatrix S f) x
        ∃ J, bHat (fareyConjEquiv S hS J) ≠ star (bHat J)) ∧
    ∃ (hS : ∀ p ∈ ({1, 3} : Finset ℕ), 1 ≤ p),
      3 ≤ periodSumTotient ({1, 3} : Finset ℕ) ∧
      (∀ p ∈ ({1, 3} : Finset ℕ), 0 < (fun q : ℕ ↦ (q : ℝ) ^ 2) p) ∧
      let bHat := weightedMinNormCoeff (fareyPeriodDict 3 ({1, 3} : Finset ℕ))
        (periodWeightInvSqMatrix ({1, 3} : Finset ℕ) (fun q : ℕ ↦ (q : ℝ) ^ 2))
        (fun m : Fin 3 ↦ if m = 0 then Complex.I else 0)
      ∃ J, bHat (fareyConjEquiv ({1, 3} : Finset ℕ) hS J) ≠ star (bHat J) := by
  refine ⟨fun {N S} hS hle {f} hf {x} ⟨n, hn⟩ ↦ ?_, ?_⟩
  · by_contra hsym
    dsimp only at hsym
    push Not at hsym
    exact hn ((farey_weightedMinNormCoeff_conj_iff_im_eq_zero hS hle hf x).mp hsym n)
  · have hS : ∀ p ∈ ({1, 3} : Finset ℕ), 1 ≤ p := by decide
    have hle : 3 ≤ periodSumTotient ({1, 3} : Finset ℕ) := by
      rw [periodSumTotient_def]
      decide
    have hf : ∀ p ∈ ({1, 3} : Finset ℕ), 0 < (fun q : ℕ ↦ (q : ℝ) ^ 2) p := fun p hp ↦ by
      have hp1 := hS p hp
      positivity
    refine ⟨hS, hle, hf, ?_⟩
    by_contra hsym
    dsimp only at hsym
    push Not at hsym
    have h0 := (farey_weightedMinNormCoeff_conj_iff_im_eq_zero hS hle hf
      (fun m : Fin 3 ↦ if m = 0 then Complex.I else 0)).mp hsym 0
    simp at h0

/-! ### Part 2: Table III computational complexity and literal addition discrepancy -/

/-- Exact real multiplications to form $\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H$ for real
$\mathbf{F} \in M_{N, \hat{N}}(\mathbb{R})$ (`N * Nhat` diagonal scales + `N^2 * Nhat`
matrix-multiply products). -/
def gramMatMulRealMults (N Nhat : ℕ) : ℕ := N * Nhat + N ^ 2 * Nhat

/-- Exact real additions to form $\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H$ for real
$\mathbf{F} \in M_{N, \hat{N}}(\mathbb{R})$ (`N^2 * (Nhat - 1)` matrix-multiply sums). -/
def gramMatMulRealAdds (N Nhat : ℕ) : ℕ := N ^ 2 * (Nhat - 1)

/-- Exact real multiplications to form $\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H$ for complex
$\mathbf{F} \in M_{N, \hat{N}}(\mathbb{C})$ (`2 * N * Nhat` real scales + `4 * N^2 * Nhat`
real products in complex matrix multiplication). -/
def gramMatMulComplexMults (N Nhat : ℕ) : ℕ := 2 * N * Nhat + 4 * N ^ 2 * Nhat

/-- Exact real additions to form $\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H$ for complex
$\mathbf{F} \in M_{N, \hat{N}}(\mathbb{C})$ (`N^2 * (4 * Nhat - 2)` real sums in complex
matrix multiplication). -/
def gramMatMulComplexAdds (N Nhat : ℕ) : ℕ := N ^ 2 * (4 * Nhat - 2)

/-- Literal Table III real multiplication count for CCPT / RPT dictionaries
(`bare_jrnl.tex`, line 2006). -/
def tableIIICcptMults (N Nhat : ℕ) : ℕ := N ^ 2 * Nhat + N * Nhat

/-- Literal Table III real addition count for CCPT / RPT dictionaries
(`bare_jrnl.tex`, line 2007). -/
def tableIIICcptAdds (N Nhat : ℕ) : ℕ := N ^ 2 * Nhat + N * Nhat - N ^ 2 - N

/-- Literal Table III real multiplication count for the Farey dictionary
(`bare_jrnl.tex`, line 2006). -/
def tableIIIFareyMults (N Nhat : ℕ) : ℕ := 4 * N ^ 2 * Nhat + 2 * N * Nhat

/-- Literal Table III real addition count for the Farey dictionary
(`bare_jrnl.tex`, line 2007). -/
def tableIIIFareyAdds (N Nhat : ℕ) : ℕ := 4 * N ^ 2 * Nhat + 2 * N * Nhat - 2 * N ^ 2 - 2 * N

theorem tableIIICcptMults_eq (N Nhat : ℕ) :
    tableIIICcptMults N Nhat = gramMatMulRealMults N Nhat := by
  simp only [tableIIICcptMults, gramMatMulRealMults]; ring

theorem tableIIIFareyMults_eq (N Nhat : ℕ) :
    tableIIIFareyMults N Nhat = gramMatMulComplexMults N Nhat := by
  simp only [tableIIIFareyMults, gramMatMulComplexMults]; ring

/-- Asymptotic $75\%$ multiplication savings (`bare_jrnl.tex`, line 2019): exact ratio
$(N + 1) / (4N + 2)$ lies in $(1/4, 1/3]$ with excess $1 / (8N + 4)$ over $1/4$. -/
theorem tableIII_mults_ratio {N Nhat : ℕ} (hN : 1 ≤ N) (hNhat : 1 ≤ Nhat) :
    (tableIIICcptMults N Nhat : ℚ) / (tableIIIFareyMults N Nhat : ℚ) =
        ((N : ℚ) + 1) / (4 * (N : ℚ) + 2) ∧
      (1 / 4 : ℚ) < ((N : ℚ) + 1) / (4 * (N : ℚ) + 2) ∧
      ((N : ℚ) + 1) / (4 * (N : ℚ) + 2) ≤ (1 / 3 : ℚ) ∧
      ((N : ℚ) + 1) / (4 * (N : ℚ) + 2) - (1 / 4 : ℚ) = 1 / (8 * (N : ℚ) + 4) := by
  have hNQ : (1 : ℚ) ≤ N := Nat.one_le_cast.mpr hN
  have hNq : (1 : ℚ) ≤ Nhat := Nat.one_le_cast.mpr hNhat
  have hN0 : (N : ℚ) ≠ 0 := by linarith
  have hNq0 : (Nhat : ℚ) ≠ 0 := by linarith
  have hden : 4 * (N : ℚ) + 2 ≠ 0 := by linarith
  have hnum_fac : (tableIIICcptMults N Nhat : ℚ) = (N : ℚ) * (Nhat : ℚ) * ((N : ℚ) + 1) := by
    simp only [tableIIICcptMults]; push_cast; ring
  have hden_fac : (tableIIIFareyMults N Nhat : ℚ) =
      (N : ℚ) * (Nhat : ℚ) * (4 * (N : ℚ) + 2) := by
    simp only [tableIIIFareyMults]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnum_fac, hden_fac, mul_div_mul_left _ _ (mul_ne_zero hN0 hNq0)]
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith
  · field_simp [hden, show 8 * (N : ℚ) + 4 ≠ 0 by linarith]; ring

/-- Literal Table III addition formulas (`bare_jrnl.tex`, line 2007) exceed exact
diagonal-scaled matrix-multiplication addition counts by $N(\hat{N} - 1)$ (CCPT/RPT) and
$2N(\hat{N} - 1)$ (Farey) whenever $N \ge 1, \hat{N} \ge 2$. -/
theorem tableIII_adds_discrepancy {N Nhat : ℕ} (hN : 1 ≤ N) (hNhat : 2 ≤ Nhat) :
    tableIIICcptAdds N Nhat = gramMatMulRealAdds N Nhat + N * (Nhat - 1) ∧
      gramMatMulRealAdds N Nhat < tableIIICcptAdds N Nhat ∧
      tableIIIFareyAdds N Nhat = gramMatMulComplexAdds N Nhat + 2 * N * (Nhat - 1) ∧
      gramMatMulComplexAdds N Nhat < tableIIIFareyAdds N Nhat := by
  have h1 : N ^ 2 ≤ N ^ 2 * Nhat := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : N ≤ N * Nhat := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : 2 * N ^ 2 ≤ 4 * N ^ 2 * Nhat := by nlinarith
  have h4 : 2 * N ≤ 2 * N * Nhat := Nat.le_mul_of_pos_right _ (by omega)
  have h42 : 2 ≤ 4 * Nhat := by omega
  have hpos1 : 0 < N * (Nhat - 1) := Nat.mul_pos (by omega) (by omega)
  have hpos2 : 0 < 2 * N * (Nhat - 1) := Nat.mul_pos (by omega) (by omega)
  have heq1 : tableIIICcptAdds N Nhat = gramMatMulRealAdds N Nhat + N * (Nhat - 1) := by
    simp only [tableIIICcptAdds, gramMatMulRealAdds]
    have hsubA : N ^ 2 ≤ N ^ 2 * Nhat + N * Nhat := le_trans h1 (Nat.le_add_right _ _)
    have hsubB : N ≤ N ^ 2 * Nhat + N * Nhat - N ^ 2 := by
      rw [Nat.le_sub_iff_add_le hsubA, add_comm (N ^ 2 * Nhat)]
      exact Nat.add_le_add h2 h1
    zify [hsubA, hsubB, (by omega : 1 ≤ Nhat)]
    ring
  have heq2 : tableIIIFareyAdds N Nhat = gramMatMulComplexAdds N Nhat + 2 * N * (Nhat - 1) := by
    simp only [tableIIIFareyAdds, gramMatMulComplexAdds]
    have hsubA : 2 * N ^ 2 ≤ 4 * N ^ 2 * Nhat + 2 * N * Nhat := le_trans h3 (Nat.le_add_right _ _)
    have hsubB : 2 * N ≤ 4 * N ^ 2 * Nhat + 2 * N * Nhat - 2 * N ^ 2 := by
      rw [Nat.le_sub_iff_add_le hsubA, add_comm (4 * N ^ 2 * Nhat)]
      exact Nat.add_le_add h4 h3
    zify [hsubA, hsubB, h42, (by omega : 1 ≤ Nhat)]
    ring
  exact ⟨heq1, by omega, heq2, by omega⟩

/-- Concrete witness at $N = 12, \hat{N} = 12$: literal Table III addition counts exceed exact
diagonal-scaled matrix-multiplication counts by $132$ (CCPT/RPT) and $264$ (Farey). -/
theorem tableIII_adds_discrepancy_witness_twelve :
    tableIIICcptAdds 12 12 = 1716 ∧ gramMatMulRealAdds 12 12 = 1584 ∧
      tableIIIFareyAdds 12 12 = 6888 ∧ gramMatMulComplexAdds 12 12 = 6624 := by
  decide

/-! ### Part 3: Table IV transform comparison and RPT power-of-2 orthogonality -/

/-- Every entry of `rptMatrix N` is an integer cast (`basis type: Integer`, Table IV). -/
theorem rptMatrix_eq_intCast (N : ℕ) (n J : Fin N) :
    ∃ z : ℤ, rptMatrix N n J = (z : ℂ) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (divisorIndexEquiv N).surjective J
  rw [rptMatrix_def, assembleNPM_apply_equiv, rptBlock_apply]
  have : NeZero (divisorOrderEmb N i) := ⟨(divisorOrderEmb_pos i).ne'⟩
  exact ⟨ZMod.intRamanujanSum (divisorOrderEmb N i) ((n : ℤ) - (j : ℤ)),
    ramanujanSeq_eq_intCast (divisorOrderEmb N i) ((n : ℤ) - (j : ℤ))⟩

/-- Every entry of `rptMatrix N` has zero imaginary part. -/
theorem rptMatrix_im_eq_zero (N : ℕ) (n J : Fin N) : (rptMatrix N n J).im = 0 := by
  obtain ⟨z, hz⟩ := rptMatrix_eq_intCast N n J
  rw [hz, Complex.intCast_im]

/-- Every entry of `ccpt1Matrix N`, `ccpt2Matrix N`, and `occptMatrix N` is real (Table IV). -/
theorem ccptMatrices_im_eq_zero (N : ℕ) (n J : Fin N) :
    (ccpt1Matrix N n J).im = 0 ∧ (ccpt2Matrix N n J).im = 0 ∧ (occptMatrix N n J).im = 0 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (divisorIndexEquiv N).surjective J
  refine ⟨?_, ?_, ?_⟩
  · rw [ccpt1Matrix_def, assembleNPM_apply_equiv, ccpt1Block_apply, ccpt1GenBlock_apply]
    split_ifs <;> simp
  · rw [ccpt2Matrix_def, assembleNPM_apply_equiv, ccpt2Block_apply, ccpt2GenBlock_apply]
    split_ifs <;> simp
  · rw [occptMatrix_def, assembleNPM_apply_equiv, occptBlock_apply, occptGenBlock_apply]
    split_ifs <;> simp

/-- For `N ≥ 3`, `dftNPMMatrix N` has a non-real entry (`basis type: Complex`, Table IV). -/
theorem exists_dftNPMMatrix_im_ne_zero {N : ℕ} (hN : 3 ≤ N) :
    ∃ n J : Fin N, (dftNPMMatrix N n J).im ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  have hN_mem : N ∈ Set.range (divisorOrderEmb N) := by
    rw [divisorOrderEmb_def, Finset.range_orderEmbOfFin]
    exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  rcases hN_mem with ⟨i, hi⟩
  have h1_mem : 1 ∈ Set.range (coprimeOrderEmb (divisorOrderEmb N i) (divisorOrderEmb_pos i)) := by
    rw [coprimeOrderEmb_def, Finset.range_orderEmbOfFin, Finset.mem_coe, mem_coprimeSet_iff]
    exact ⟨⟨le_rfl, by omega⟩, Nat.coprime_one_left _⟩
  rcases h1_mem with ⟨j, hj⟩
  refine ⟨⟨1, by omega⟩, divisorIndexEquiv N ⟨i, j⟩, ?_⟩
  rw [dftNPMMatrix_def, assembleNPM_apply_equiv, dftNPMBlock_apply, hj, hi, dftAtom_def]
  simp only [Nat.cast_one, Int.cast_one, mul_one]
  have harg : (2 * ↑Real.pi * Complex.I / (N : ℂ)) = ((0 : ℝ) : ℂ) +
      ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_add_mul_I, Complex.ofReal_zero, Complex.exp_zero, one_mul,
    Complex.add_im, Complex.cos_ofReal_im, zero_add, Complex.mul_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
  have hpos : 0 < 2 * Real.pi / (N : ℝ) :=
    div_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr (by omega))
  have hlt : 2 * Real.pi / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
    have h2N : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'

/-- Exact Gram matrix entries within any single RPT divisor block `i` (`p = divisorOrderEmb N i`):
`((rptBlock N i)ᵀ * rptBlock N i) j₁ j₂ = N * ramanujanSum p (j₂ - j₁)`. -/
theorem rptBlock_mul_self_apply (N : ℕ) (i : Fin N.divisors.card)
    (j₁ j₂ : Fin (divisorOrderEmb N i).totient) :
    ((rptBlock N i)ᵀ * rptBlock N i) j₁ j₂ =
      (N : ℂ) * @ZMod.ramanujanSum (divisorOrderEmb N i) ⟨(divisorOrderEmb_pos i).ne'⟩
        (((j₂ : ℤ) - (j₁ : ℤ) : ℤ) : ZMod (divisorOrderEmb N i)) := by
  let p := divisorOrderEmb N i
  have hp_pos : 0 < p := divisorOrderEmb_pos i
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hdvd : p ∣ N := divisorOrderEmb_dvd i
  let q := N / p
  have hq_mul_p : q * p = N := Nat.div_mul_cancel hdvd
  let e : Fin q × Fin p ≃ Fin N := finProdFinEquiv.trans (finCongr hq_mul_p)
  rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have he_term : ∀ (a : Fin q) (r : Fin p),
      (rptBlock N i)ᵀ j₁ (e (a, r)) * rptBlock N i (e (a, r)) j₂ =
        ZMod.ramanujanSum p ((r : ZMod p) - (j₁ : ZMod p)) *
          ZMod.ramanujanSum p ((r : ZMod p) - (j₂ : ZMod p)) := fun a r ↦ by
    have hval : (e (a, r) : ℕ) = p * (a : ℕ) + (r : ℕ) := by
      simp [e]; ring
    have hmod : ((e (a, r) : ℕ) : ZMod p) = (r : ZMod p) := by
      rw [hval, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    simp only [Matrix.transpose_apply, rptBlock_apply, ramanujanSeq_def, Int.cast_sub,
      Int.cast_natCast, hmod]
    rfl
  trans ∑ a : Fin q, ∑ r : Fin p,
      ZMod.ramanujanSum p ((r : ZMod p) - (j₁ : ZMod p)) *
        ZMod.ramanujanSum p ((r : ZMod p) - (j₂ : ZMod p))
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ he_term a r
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let σ : Equiv.Perm (ZMod p) := Equiv.addRight (-(j₁ : ZMod p))
  have hsum_zmod : (∑ r : Fin p, ZMod.ramanujanSum p ((r : ZMod p) - (j₁ : ZMod p)) *
        ZMod.ramanujanSum p ((r : ZMod p) - (j₂ : ZMod p))) =
      (p : ℂ) * ZMod.ramanujanSum p (((j₂ : ℤ) - (j₁ : ℤ) : ℤ) : ZMod p) := by
    have hfin : (∑ r : Fin p, ZMod.ramanujanSum p ((r : ZMod p) - (j₁ : ZMod p)) *
          ZMod.ramanujanSum p ((r : ZMod p) - (j₂ : ZMod p))) =
        ∑ x : ZMod p, ZMod.ramanujanSum p (x - (j₁ : ZMod p)) *
          ZMod.ramanujanSum p (x - (j₂ : ZMod p)) := by
      rw [← (ZMod.finEquiv p).toEquiv.sum_comp]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ZMod.finEquiv_apply]
    have hrew : (∑ x : ZMod p, ZMod.ramanujanSum p (x - (j₁ : ZMod p)) *
          ZMod.ramanujanSum p (x - (j₂ : ZMod p))) =
        ∑ u : ZMod p, ZMod.ramanujanSum p u *
          ZMod.ramanujanSum p (((((j₂ : ℤ) - (j₁ : ℤ) : ℤ) : ZMod p)) - u) := by
      rw [← Equiv.sum_comp σ.symm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hσ : σ.symm u = u + (j₁ : ZMod p) := by simp [σ]
      rw [hσ, add_sub_cancel_right]
      congr 1
      rw [← ZMod.ramanujanSum_neg]
      congr 1
      push_cast; ring
    rw [hfin, hrew, ZMod.sum_ramanujanSum_mul_sub]
  rw [hsum_zmod, ← mul_assoc]
  have hp_mul : (q : ℂ) * (p : ℂ) = (N : ℂ) := by
    rw [← Nat.cast_mul, hq_mul_p]
  rw [hp_mul]

private lemma exists_odd_prime_dvd_of_not_two_pow :
    ∀ {N : ℕ}, N ≠ 0 → ¬ (∃ k : ℕ, N = 2 ^ k) → ∃ q : ℕ, Nat.Prime q ∧ q ∣ N ∧ q ≠ 2
  | 0, h0, _ => absurd rfl h0
  | 1, _, hnp => absurd ⟨0, rfl⟩ hnp
  | n + 2, _, hnp => by
    by_cases h2 : 2 ∣ n + 2
    · obtain ⟨m, hm⟩ := h2
      have hm0 : m ≠ 0 := by omega
      have hm_np : ¬ (∃ k : ℕ, m = 2 ^ k) := by
        rintro ⟨k, rfl⟩
        exact hnp ⟨k + 1, by rw [hm, pow_succ']⟩
      obtain ⟨q, hqp, hqm, hq2⟩ := exists_odd_prime_dvd_of_not_two_pow hm0 hm_np
      exact ⟨q, hqp, dvd_trans hqm ⟨2, by omega⟩, hq2⟩
    · refine ⟨(n + 2).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _, ?_⟩
      rintro heq
      have hd := Nat.minFac_dvd (n + 2)
      rw [heq] at hd
      exact h2 hd

/-- **Table IV (RPT orthogonality)**: `(rptMatrix N)ᵀ * rptMatrix N` is diagonal if and only if
$N = 2^k$ for some $k \in \mathbb{N}$ (`bare_jrnl.tex`, Table IV, line 2045). -/
theorem isDiag_transpose_rptMatrix_mul_self_iff (N : ℕ) [NeZero N] :
    ((rptMatrix N)ᵀ * rptMatrix N).IsDiag ↔ ∃ k : ℕ, N = 2 ^ k := by
  have hblk : ∀ i₁ j₁ i₂ j₂,
      ((rptMatrix N)ᵀ * rptMatrix N) (divisorIndexEquiv N ⟨i₁, j₁⟩)
          (divisorIndexEquiv N ⟨i₂, j₂⟩) =
        ((rptBlock N i₁)ᵀ * rptBlock N i₂) j₁ j₂ := fun i₁ j₁ i₂ j₂ ↦ by
    simp [Matrix.mul_apply, rptMatrix_def]
  constructor
  · intro hdiag
    by_contra hnp
    obtain ⟨q, hq_prime, hq_dvd, hq_ne2⟩ := exists_odd_prime_dvd_of_not_two_pow (NeZero.ne N) hnp
    have hq3 : 3 ≤ q := by have := hq_prime.two_le; omega
    have hq_mem : q ∈ Set.range (divisorOrderEmb N) := by
      rw [divisorOrderEmb_def, Finset.range_orderEmbOfFin]
      exact Nat.mem_divisors.mpr ⟨hq_dvd, NeZero.ne N⟩
    rcases hq_mem with ⟨i, hi⟩
    have htot : (divisorOrderEmb N i).totient = q - 1 := by
      rw [hi, Nat.totient_prime hq_prime]
    let j₀ : Fin (divisorOrderEmb N i).totient := ⟨0, by rw [htot]; omega⟩
    let j₁ : Fin (divisorOrderEmb N i).totient := ⟨1, by rw [htot]; omega⟩
    have hj_ne : j₀ ≠ j₁ := fun h ↦ by
      have hv := Fin.ext_iff.mp h
      dsimp [j₀, j₁] at hv
      omega
    have hJ_ne : divisorIndexEquiv N ⟨i, j₀⟩ ≠ divisorIndexEquiv N ⟨i, j₁⟩ := fun h ↦ by
      have hs := (divisorIndexEquiv N).injective h
      exact hj_ne (Sigma.mk.inj_iff.mp hs).2.eq
    have hzero : ((rptMatrix N)ᵀ * rptMatrix N)
        (divisorIndexEquiv N ⟨i, j₀⟩) (divisorIndexEquiv N ⟨i, j₁⟩) = 0 := hdiag hJ_ne
    have : NeZero (divisorOrderEmb N i) := ⟨(divisorOrderEmb_pos i).ne'⟩
    rw [hblk, rptBlock_mul_self_apply] at hzero
    have hp_prime : Nat.Prime (divisorOrderEmb N i) := hi ▸ hq_prime
    have hram : @ZMod.ramanujanSum (divisorOrderEmb N i) ⟨(divisorOrderEmb_pos i).ne'⟩
        (((j₁ : ℤ) - (j₀ : ℤ) : ℤ) : ZMod (divisorOrderEmb N i)) = -1 := by
      have harg : (((j₁ : ℤ) - (j₀ : ℤ) : ℤ) : ZMod (divisorOrderEmb N i)) = 1 := by
        dsimp [j₀, j₁]; norm_num
      rw [harg, ZMod.ramanujanSum_one, ArithmeticFunction.moebius_apply_prime hp_prime]
      norm_num
    rw [hram, mul_neg_one, neg_eq_zero] at hzero
    exact Nat.cast_ne_zero.mpr (NeZero.ne N) hzero
  · rintro ⟨k, rfl⟩ J₁ J₂ hJne
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (divisorIndexEquiv (2 ^ k)).surjective J₁
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (divisorIndexEquiv (2 ^ k)).surjective J₂
    rw [hblk]
    by_cases hi : i₁ = i₂
    · subst hi
      have hj_ne : j₁ ≠ j₂ := fun h ↦ hJne (by subst h; rfl)
      have hp_dvd : divisorOrderEmb (2 ^ k) i₁ ∣ 2 ^ k := divisorOrderEmb_dvd i₁
      obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp_dvd
      rcases m with _ | m
      · rw [pow_zero] at hm
        have htot : (divisorOrderEmb (2 ^ k) i₁).totient = 1 := by rw [hm]; decide
        exact absurd (Fin.ext (by omega)) hj_ne
      · have : NeZero (divisorOrderEmb (2 ^ k) i₁) := ⟨(divisorOrderEmb_pos i₁).ne'⟩
        have htot : (divisorOrderEmb (2 ^ k) i₁).totient = 2 ^ m := by
          rw [hm, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos m)]; simp
        rw [rptBlock_mul_self_apply]
        set a : ℤ := (j₂ : ℤ) - (j₁ : ℤ)
        have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr fun h ↦ by
          have hv : (j₂ : ℕ) = (j₁ : ℕ) := by omega
          exact hj_ne (Fin.ext hv).symm
        have ha_lt : a.natAbs < 2 ^ m := by omega
        set g := Int.gcd a ((2 ^ (m + 1) : ℕ) : ℤ)
        have hg_dvd : g ∣ 2 ^ (m + 1) :=
          Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a ((2 ^ (m + 1) : ℕ) : ℤ))
        obtain ⟨r, hr_le, hgr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd
        have hrm : r < m := by
          by_contra hr_ge
          have hpow_dvd : 2 ^ m ∣ a.natAbs := by
            refine dvd_trans (Nat.pow_dvd_pow 2 (by omega : m ≤ r)) ?_
            rw [← hgr]
            exact Int.ofNat_dvd_left.mp (Int.gcd_dvd_left a ((2 ^ (m + 1) : ℕ) : ℤ))
          exact absurd (Nat.le_of_dvd ha_pos hpow_dvd) (not_le_of_gt ha_lt)
        have hquot_nsq : ¬ Squarefree (2 ^ (m + 1) / g) := by
          intro hsq
          have hdiv_eq : 2 ^ (m + 1) / g = 2 ^ (m + 1 - r) := by
            rw [hgr, Nat.pow_div hr_le (by decide)]
          have h4 : 2 * 2 ∣ 2 ^ (m + 1) / g := by
            rw [hdiv_eq, ← pow_two]
            exact Nat.pow_dvd_pow 2 (by omega)
          exact absurd (hsq 2 h4) (by decide)
        rw [ZMod.ramanujanSum_intCast_eq_holder, hm,
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hquot_nsq]
        simp
    · have hreal : (rptBlock (2 ^ k) i₁)ᵀ = (rptBlock (2 ^ k) i₁)ᴴ := by
        ext r c
        rw [Matrix.transpose_apply, Matrix.conjTranspose_apply, rptBlock_apply]
        have : NeZero (divisorOrderEmb (2 ^ k) i₁) := ⟨(divisorOrderEmb_pos i₁).ne'⟩
        rw [Complex.star_def, Complex.conj_eq_iff_im.mpr (by rw [ramanujanSeq_def,
          ZMod.ramanujanSum_im])]
      rw [hreal, conjTranspose_rptBlock_mul_eq_zero (2 ^ k) hi, Matrix.zero_apply]

/-- Conjugate-transpose form of Table IV RPT orthogonality (`rptMatrix` is real). -/
theorem isDiag_conjTranspose_rptMatrix_mul_self_iff (N : ℕ) [NeZero N] :
    ((rptMatrix N)ᴴ * rptMatrix N).IsDiag ↔ ∃ k : ℕ, N = 2 ^ k := by
  have hH : (rptMatrix N)ᴴ = (rptMatrix N)ᵀ := by
    ext r c
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def,
      Complex.conj_eq_iff_im.mpr (rptMatrix_im_eq_zero N c r)]
  rw [hH]
  exact isDiag_transpose_rptMatrix_mul_self_iff N

/-- **Table IV (`bare_jrnl.tex`, lines 2028–2049)**: comparative summary of DFT, CCPT$^{(1)}$,
CCPT$^{(2)}$, OCCPT, and RPT entries, orthogonality conditions, and amplitude/phase recovery. -/
theorem tableIV_transform_comparison (N : ℕ) [NeZero N] :
    ((3 ≤ N → ∃ n J, (dftNPMMatrix N n J).im ≠ 0) ∧
      ((dftNPMMatrix N)ᴴ * dftNPMMatrix N).IsDiag) ∧
    ((∀ n J, (ccpt1Matrix N n J).im = 0) ∧
      (((ccpt1Matrix N)ᵀ * ccpt1Matrix N).IsDiag ↔ N ∣ 4)) ∧
    ((∀ n J, (ccpt2Matrix N n J).im = 0) ∧
      (((ccpt2Matrix N)ᵀ * ccpt2Matrix N).IsDiag ↔ N ∣ 4)) ∧
    ((∀ n J, (occptMatrix N n J).im = 0) ∧
      ((occptMatrix N)ᵀ * occptMatrix N).IsDiag ∧
      ((occptMatrix N)ᴴ * occptMatrix N).IsDiag ∧
      (∀ {p k : ℕ}, p ∣ N → 3 ≤ p → k ∈ strictCoprimeHalfSet p →
          ∀ {A φ : ℝ}, 0 < A → -(Real.pi / 2) < φ → φ < Real.pi / 2 →
          2 * Real.sqrt ((occptCoeff0 N (realCosSignal N p k A φ) p (k : ℤ)).re ^ 2 +
            (occptCoeff1 N (realCosSignal N p k A φ) p (k : ℤ)).re ^ 2) = |A| ∧
          -Real.arctan ((occptCoeff1 N (realCosSignal N p k A φ) p (k : ℤ)).re /
            (occptCoeff0 N (realCosSignal N p k A φ) p (k : ℤ)).re) = φ)) ∧
    ((∀ n J, ∃ z : ℤ, rptMatrix N n J = (z : ℂ)) ∧
      (((rptMatrix N)ᵀ * rptMatrix N).IsDiag ↔ ∃ k : ℕ, N = 2 ^ k)) := by
  refine ⟨⟨fun hN3 ↦ exists_dftNPMMatrix_im_ne_zero hN3, ?_⟩,
    ⟨fun n J ↦ (ccptMatrices_im_eq_zero N n J).1, isDiag_transpose_ccpt1Matrix_mul_self_iff N⟩,
    ⟨fun n J ↦ (ccptMatrices_im_eq_zero N n J).2.1, isDiag_transpose_ccpt2Matrix_mul_self_iff N⟩,
    ⟨fun n J ↦ (ccptMatrices_im_eq_zero N n J).2.2, ?_, ?_,
      fun {p k} hp hp3 hk {A φ} hA hφ₁ hφ₂ ↦
        ⟨two_mul_sqrt_occptCoeff_realCosSignal hp hp3 hk A φ,
          neg_arctan_occptCoeff_realCosSignal hp hp3 hk hA hφ₁ hφ₂⟩⟩,
    ⟨rptMatrix_eq_intCast N, isDiag_transpose_rptMatrix_mul_self_iff N⟩⟩
  · rw [conjTranspose_dftNPMMatrix_mul_self N]
    intro a b hab
    simp [Matrix.smul_apply, hab]
  · rw [transpose_occptMatrix_mul_self N]
    exact Matrix.isDiag_diagonal _
  · rw [conjTranspose_occptMatrix_mul_self N]
    exact Matrix.isDiag_diagonal _

/-! ### Part 4: Non-divisor subspaces and the `{6, 8}` example (Section VIII-C) -/

/-- Minimum data length $N_{\min} = \max_{P_i, P_j \in P}(P_i + P_j - \gcd(P_i, P_j))$
required to identify a periodic signal from candidate periods $P$ (`bare_jrnl.tex`, line 2055). -/
def minPeriodLength (P : Finset ℕ) : ℕ :=
  (P ×ˢ P).sup fun xy ↦ xy.1 + xy.2 - Nat.gcd xy.1 xy.2

theorem minPeriodLength_def (P : Finset ℕ) :
    minPeriodLength P = (P ×ˢ P).sup fun xy ↦ xy.1 + xy.2 - Nat.gcd xy.1 xy.2 := by rfl

/-- Union $S = \bigcup_{p \in P} D_p$ of divisor periods spanned by candidate period set $P$. -/
def candidateDivisorUnion (P : Finset ℕ) : Finset ℕ :=
  P.biUnion Nat.divisors

theorem candidateDivisorUnion_def (P : Finset ℕ) :
    candidateDivisorUnion P = P.biUnion Nat.divisors := by rfl

@[simp]
theorem mem_candidateDivisorUnion_iff {P : Finset ℕ} {d : ℕ} :
    d ∈ candidateDivisorUnion P ↔ ∃ p ∈ P, d ∈ p.divisors := by
  simp [candidateDivisorUnion]

theorem candidateDivisorUnion_pos {P : Finset ℕ}
    {d : ℕ} (hd : d ∈ candidateDivisorUnion P) : 1 ≤ d := by
  rcases mem_candidateDivisorUnion_iff.mp hd with ⟨_, _, hdiv⟩
  exact Nat.pos_of_mem_divisors hdiv

/-- Exact value of `minPeriodLength` for a two-period set `{p₁, p₂}` (`p₁, p₂ ≥ 1`). -/
theorem minPeriodLength_pair {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) :
    minPeriodLength ({p₁, p₂} : Finset ℕ) = p₁ + p₂ - Nat.gcd p₁ p₂ := by
  have hg1 : Nat.gcd p₁ p₂ ≤ p₁ := Nat.gcd_le_left p₂ (by omega)
  have hg2 : Nat.gcd p₁ p₂ ≤ p₂ := Nat.gcd_le_right p₁ (by omega)
  have hcomm : p₂ + p₁ - Nat.gcd p₂ p₁ = p₁ + p₂ - Nat.gcd p₁ p₂ := by
    rw [Nat.gcd_comm, add_comm]
  rw [minPeriodLength_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le ?_
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    rcases hab with ⟨ha, hb⟩
    dsimp only at ha hb
    rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [Nat.gcd_self, hcomm] <;> omega
  · change (fun xy : ℕ × ℕ ↦ xy.1 + xy.2 - Nat.gcd xy.1 xy.2) (p₁, p₂) ≤ _
    exact Finset.le_sup (f := fun xy : ℕ × ℕ ↦ xy.1 + xy.2 - Nat.gcd xy.1 xy.2)
      (Finset.mem_product.mpr ⟨Finset.mem_insert_self p₁ {p₂},
        Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)⟩)

/-- Exact column count of `candidateDivisorUnion {p₁, p₂}` matches `p₁ + p₂ - gcd p₁ p₂`. -/
theorem periodSumTotient_candidateDivisorUnion_pair {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) :
    periodSumTotient (candidateDivisorUnion ({p₁, p₂} : Finset ℕ)) =
      p₁ + p₂ - Nat.gcd p₁ p₂ := by
  have huni : candidateDivisorUnion ({p₁, p₂} : Finset ℕ) = p₁.divisors ∪ p₂.divisors := by
    ext d; simp [Finset.mem_union]
  have hinter : p₁.divisors ∩ p₂.divisors = (Nat.gcd p₁ p₂).divisors := by
    ext d
    simp only [Finset.mem_inter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩
      exact ⟨⟨hd1, hd2⟩, (Nat.gcd_pos_of_pos_left p₂ (by omega)).ne'⟩
    · rintro ⟨⟨hd1, hd2⟩, _⟩
      exact ⟨⟨hd1, by omega⟩, ⟨hd2, by omega⟩⟩
  have hsum := Finset.sum_union_inter (s₁ := p₁.divisors) (s₂ := p₂.divisors) (f := Nat.totient)
  rw [← huni, hinter, Nat.sum_totient, Nat.sum_totient, Nat.sum_totient] at hsum
  have hg : Nat.gcd p₁ p₂ ≤ p₁ := Nat.gcd_le_left p₂ (by omega)
  rw [periodSumTotient_def]
  omega

/-- For any finite set of positive candidate periods $P$, $N_{\min} \le \hat{N}(S)$ where
$S = \bigcup_{p \in P} D_p$. -/
theorem minPeriodLength_le_periodSumTotient {P : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p) :
    minPeriodLength P ≤ periodSumTotient (candidateDivisorUnion P) := by
  rw [minPeriodLength_def]
  refine Finset.sup_le ?_
  rintro ⟨a, b⟩ hab
  rw [Finset.mem_product] at hab
  have ha : 1 ≤ a := hP a hab.1
  have hb : 1 ≤ b := hP b hab.2
  have hsub : candidateDivisorUnion ({a, b} : Finset ℕ) ⊆ candidateDivisorUnion P := by
    intro d hd
    rcases mem_candidateDivisorUnion_iff.mp hd with ⟨p, hp, hdiv⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    refine mem_candidateDivisorUnion_iff.mpr ⟨p, ?_, hdiv⟩
    rcases hp with rfl | rfl <;> tauto
  calc a + b - Nat.gcd a b
      = periodSumTotient (candidateDivisorUnion ({a, b} : Finset ℕ)) :=
        (periodSumTotient_candidateDivisorUnion_pair ha hb).symm
    _ ≤ periodSumTotient (candidateDivisorUnion P) := by
        rw [periodSumTotient_def, periodSumTotient_def]
        exact Finset.sum_le_sum_of_subset hsub

/-- Full row rank and surjectivity of all five period-set dictionaries on `candidateDivisorUnion P`
at length $N_{\min}$ (`bare_jrnl.tex`, lines 2055–2059). -/
theorem rank_candidateDivisorUnion_dict {P : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p)
    {F : Matrix (Fin (minPeriodLength P))
      (Fin (periodSumTotient (candidateDivisorUnion P))) ℂ}
    (hF : F = fareyPeriodDict (minPeriodLength P) (candidateDivisorUnion P) ∨
      F = rptPeriodDict (minPeriodLength P) (candidateDivisorUnion P) ∨
      F = ccpt1PeriodDict (minPeriodLength P) (candidateDivisorUnion P) ∨
      F = ccpt2PeriodDict (minPeriodLength P) (candidateDivisorUnion P) ∨
      F = occptPeriodDict (minPeriodLength P) (candidateDivisorUnion P)) :
    F.rank = minPeriodLength P ∧ Function.Surjective F.mulVec := by
  have hS : ∀ d ∈ candidateDivisorUnion P, 1 ≤ d := fun _ hd ↦ candidateDivisorUnion_pos hd
  have hle := minPeriodLength_le_periodSumTotient hP
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact ⟨rank_fareyPeriodDict hS hle, surjective_fareyPeriodDict_mulVec hS hle⟩
  · exact ⟨rank_rptPeriodDict hS hle, surjective_rptPeriodDict_mulVec hS hle⟩
  · exact ⟨rank_ccpt1PeriodDict hS hle, surjective_ccpt1PeriodDict_mulVec hS hle⟩
  · exact ⟨rank_ccpt2PeriodDict hS hle, surjective_ccpt2PeriodDict_mulVec hS hle⟩
  · exact ⟨rank_occptPeriodDict hS hle, surjective_occptPeriodDict_mulVec hS hle⟩

/-- Square $N_{\min} \times N_{\min}$ matrix $\mathbf{H}$ obtained from a two-period candidate set
$\{p_1, p_2\}$ via the exact column count equality `N_min = ∑_{d ∈ D_{p_1} ∪ D_{p_2}} φ(d)`. -/
def nonDivisorSquareDict {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (F : Matrix (Fin (minPeriodLength ({p₁, p₂} : Finset ℕ)))
      (Fin (periodSumTotient (candidateDivisorUnion ({p₁, p₂} : Finset ℕ)))) ℂ) :
    Matrix (Fin (minPeriodLength ({p₁, p₂} : Finset ℕ)))
      (Fin (minPeriodLength ({p₁, p₂} : Finset ℕ))) ℂ :=
  let hEq : periodSumTotient (candidateDivisorUnion ({p₁, p₂} : Finset ℕ)) =
      minPeriodLength ({p₁, p₂} : Finset ℕ) := by
    rw [periodSumTotient_candidateDivisorUnion_pair hp₁ hp₂, minPeriodLength_pair hp₁ hp₂]
  F.submatrix id (finCongr hEq.symm)

theorem nonDivisorSquareDict_def {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (F : Matrix (Fin (minPeriodLength ({p₁, p₂} : Finset ℕ)))
      (Fin (periodSumTotient (candidateDivisorUnion ({p₁, p₂} : Finset ℕ)))) ℂ) :
    nonDivisorSquareDict hp₁ hp₂ F =
      F.submatrix id (finCongr (by
        rw [periodSumTotient_candidateDivisorUnion_pair hp₁ hp₂,
          minPeriodLength_pair hp₁ hp₂] :
          minPeriodLength ({p₁, p₂} : Finset ℕ) =
            periodSumTotient (candidateDivisorUnion ({p₁, p₂} : Finset ℕ)))) := by rfl

/-- For any two candidate periods $\{p_1, p_2\}$ ($p_1, p_2 \ge 1$), the square matrix
$\mathbf{H} \in M_{N_{\min}}(\mathbb{C})$ built from any of the five bases is invertible, has full
rank $N_{\min}$, and admits the unique linear solution $\mathbf{z} = \mathbf{H}^{-1}\mathbf{x}$
(`bare_jrnl.tex`, lines 2056–2060). -/
theorem isUnit_nonDivisorSquareDict {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    {F : Matrix (Fin (minPeriodLength ({p₁, p₂} : Finset ℕ)))
      (Fin (periodSumTotient (candidateDivisorUnion ({p₁, p₂} : Finset ℕ)))) ℂ}
    (hF : F = fareyPeriodDict _ _ ∨ F = rptPeriodDict _ _ ∨
      F = ccpt1PeriodDict _ _ ∨ F = ccpt2PeriodDict _ _ ∨ F = occptPeriodDict _ _) :
    let H := nonDivisorSquareDict hp₁ hp₂ F
    IsUnit H ∧ H.rank = minPeriodLength ({p₁, p₂} : Finset ℕ) ∧
      ∀ x z : Fin (minPeriodLength ({p₁, p₂} : Finset ℕ)) → ℂ, x = H *ᵥ z ↔ z = H⁻¹ *ᵥ x := by
  intro H
  have hP : ∀ p ∈ ({p₁, p₂} : Finset ℕ), 1 ≤ p := fun p hp ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hsurj : Function.Surjective F.mulVec := (rank_candidateDivisorUnion_dict hP hF).2
  have hEq : periodSumTotient (candidateDivisorUnion ({p₁, p₂} : Finset ℕ)) =
      minPeriodLength ({p₁, p₂} : Finset ℕ) := by
    rw [periodSumTotient_candidateDivisorUnion_pair hp₁ hp₂, minPeriodLength_pair hp₁ hp₂]
  set e : Fin (minPeriodLength ({p₁, p₂} : Finset ℕ)) ≃
      Fin (periodSumTotient (candidateDivisorUnion ({p₁, p₂} : Finset ℕ))) := finCongr hEq.symm
  have hH_surj : Function.Surjective H.mulVec := fun y ↦ by
    obtain ⟨v, hv⟩ := hsurj y
    refine ⟨v ∘ e, ?_⟩
    rw [← hv]
    ext n
    simp only [H, nonDivisorSquareDict_def, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      id_eq, Function.comp_apply]
    exact Equiv.sum_comp e (fun J ↦ F n J * v J)
  have hH_unit : IsUnit H := by
    choose col hcol using fun i ↦ hH_surj (Pi.single i (1 : ℂ))
    let Hinv : Matrix (Fin (minPeriodLength ({p₁, p₂} : Finset ℕ)))
        (Fin (minPeriodLength ({p₁, p₂} : Finset ℕ))) ℂ :=
      Matrix.of fun r c ↦ col c r
    have hmul : H * Hinv = 1 := by
      ext r c
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hrc := congrFun (hcol c) r
      simp only [Hinv, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.single_apply] at hrc ⊢
      rw [hrc, eq_comm]
    have hdet : H.det * Hinv.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det H).mpr
      ⟨⟨H.det, Hinv.det, hdet, mul_comm H.det Hinv.det ▸ hdet⟩, rfl⟩
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_unit
  have hH_rank : H.rank = minPeriodLength ({p₁, p₂} : Finset ℕ) := by
    rw [Matrix.rank_of_isUnit H hH_unit, Fintype.card_fin]
  refine ⟨hH_unit, hH_rank, fun x z ↦ ⟨?_, ?_⟩⟩
  · intro hx; rw [hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH_det, Matrix.one_mulVec]
  · intro hz; rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH_det, Matrix.one_mulVec]

private lemma sum_fin12_eq_four_add_eight (f : ℕ → ℂ) (hf_per8 : ∀ n, f (n + 8) = f n)
    (hf_anti4 : ∀ n, f (n + 4) = -f n) :
    (∑ n : Fin 12, f n) = f 0 + f 1 + f 2 + f 3 := by
  have h12 : (∑ n : Fin 12, f n) = (∑ n : Fin 8, f n) + ∑ n : Fin 4, f (n + 8) := by
    change (∑ n : Fin (8 + 4), f n) = _
    rw [Fin.sum_univ_add]
    congr 1
  have h8 : (∑ n : Fin 8, f n) = 0 := by
    change (∑ n : Fin (4 + 4), f n) = 0
    rw [Fin.sum_univ_add]
    have h4 : (∑ n : Fin 4, f ((Fin.natAdd 4 n : Fin 8) : ℕ)) =
        - ∑ n : Fin 4, f ((Fin.castAdd 4 n : Fin 8) : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [Fin.natAdd, Fin.castAdd, add_comm, hf_anti4]
    rw [h4, add_neg_cancel]
  rw [h12, h8, zero_add]
  simp_rw [hf_per8]
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  change f 0 + f 1 + f 2 + f 3 = _
  ring

private lemma dftAtom_eight_one_per8 (n : ℕ) : dftAtom 8 1 (n + 8) = dftAtom 8 1 n := by
  rw [dftAtom_def, dftAtom_def, show 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) *
        (((n : ℤ) + 8 : ℤ) : ℂ) / ((8 : ℕ) : ℂ) =
      2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((n : ℤ) : ℂ) / ((8 : ℕ) : ℂ) +
      (1 : ℤ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring, Complex.exp_add]
  simp

private lemma dftAtom_eight_one_anti4 (n : ℕ) : dftAtom 8 1 (n + 4) = -dftAtom 8 1 n := by
  rw [dftAtom_def, dftAtom_def, show 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) *
        (((n : ℤ) + 4 : ℤ) : ℂ) / ((8 : ℕ) : ℂ) =
      2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((n : ℤ) : ℂ) / ((8 : ℕ) : ℂ) +
      ↑Real.pi * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma ccps1_eight_one_per8 (n : ℕ) : ccps1 8 1 (n + 8) = ccps1 8 1 n := by
  simpa using ccps1_add_period_right (by decide : 1 ≤ 8) 1 (n : ℤ)

private lemma ccps1_eight_one_anti4 (n : ℕ) : ccps1 8 1 (n + 4) = -ccps1 8 1 n := by
  rw [ccps1_def, ccps1_def, ccpsScale_of_three_le (by decide), mul_one]
  rw [show 2 * Real.pi * ((1 : ℤ) : ℝ) * (((n : ℤ) + 4 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) =
      2 * Real.pi * ((1 : ℤ) : ℝ) * ((n : ℤ) : ℝ) / ((8 : ℕ) : ℝ) + Real.pi by
        push_cast; ring,
    Real.cos_add_pi]
  ring

private lemma ccps2_eight_one_per8 (n : ℕ) : ccps2 8 1 (n + 8) = ccps2 8 1 n := by
  simpa using ccps2_add_period_right (by decide : 1 ≤ 8) 1 (n : ℤ)

private lemma ccps2_eight_one_anti4 (n : ℕ) : ccps2 8 1 (n + 4) = -ccps2 8 1 n := by
  rw [ccps2_of_three_le (by decide), ccps2_of_three_le (by decide)]
  rw [show 2 * Real.pi * ((1 : ℤ) : ℝ) * (((n : ℤ) + 4 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) =
      2 * Real.pi * ((1 : ℤ) : ℝ) * ((n : ℤ) : ℝ) / ((8 : ℕ) : ℝ) + Real.pi by
        push_cast; ring,
    Real.sin_add_pi]
  ring

private lemma nonDivisorSquareDict_not_isDiag_of_pair {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    {F : Matrix (Fin (minPeriodLength ({p₁, p₂} : Finset ℕ)))
      (Fin (periodSumTotient (candidateDivisorUnion ({p₁, p₂} : Finset ℕ)))) ℂ}
    {J₁ J₂ : Fin (periodSumTotient (candidateDivisorUnion ({p₁, p₂} : Finset ℕ)))}
    (hJ : J₁ ≠ J₂)
    (hconj_ne : (Fᴴ * F) J₁ J₂ ≠ 0) (htrans_ne : (Fᵀ * F) J₁ J₂ ≠ 0) :
    let H := nonDivisorSquareDict hp₁ hp₂ F
    ¬ (Hᴴ * H).IsDiag ∧ ¬ (Hᵀ * H).IsDiag := by
  intro H
  have hEq : periodSumTotient (candidateDivisorUnion ({p₁, p₂} : Finset ℕ)) =
      minPeriodLength ({p₁, p₂} : Finset ℕ) := by
    rw [periodSumTotient_candidateDivisorUnion_pair hp₁ hp₂, minPeriodLength_pair hp₁ hp₂]
  set e : Fin (minPeriodLength ({p₁, p₂} : Finset ℕ)) ≃
      Fin (periodSumTotient (candidateDivisorUnion ({p₁, p₂} : Finset ℕ))) := finCongr hEq.symm
  have ha_ne : e.symm J₁ ≠ e.symm J₂ := fun h ↦ hJ (by simpa using congrArg e h)
  have hH_conj : (Hᴴ * H) (e.symm J₁) (e.symm J₂) = (Fᴴ * F) J₁ J₂ := by
    simp only [H, nonDivisorSquareDict_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, e]
    simp
  have hH_trans : (Hᵀ * H) (e.symm J₁) (e.symm J₂) = (Fᵀ * F) J₁ J₂ := by
    simp only [H, nonDivisorSquareDict_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, e]
    simp
  exact ⟨fun hd ↦ hconj_ne (hH_conj ▸ hd ha_ne), fun hd ↦ htrans_ne (hH_trans ▸ hd ha_ne)⟩

private lemma ramanujanSum_eq_one_of_eq_one {p : ℕ} [NeZero p] (hp : p = 1) (a : ZMod p) :
    ZMod.ramanujanSum p a = 1 := by
  subst hp
  exact ZMod.ramanujanSum_modOne a

private lemma ramanujanSeq_eq_of_eq {p q : ℕ} [NeZero p] [NeZero q] (h : p = q) (m : ℤ) :
    ramanujanSeq p m = ramanujanSeq q m := by
  subst h
  rfl

/-- **Section VIII-C Example (`bare_jrnl.tex`, lines 2058–2060)**: For candidate period set
$P = \{6, 8\}$, $N_{\min} = 12$, the divisor union is $S = \{1, 2, 3, 4, 6, 8\}$ where $8 \nmid 12$
($s_8$ is a non-divisor subspace), and across all five bases (Farey, RPT, CCPT$^{(1)}$,
CCPT$^{(2)}$, OCCPT), $\mathbf{H} \in M_{12}(\mathbb{C})$ has full rank $12$, is invertible with
unique solution $\mathbf{z} = \mathbf{H}^{-1}\mathbf{x}$, and is non-orthogonal. -/
theorem example_six_eight_nonDivisor :
    minPeriodLength ({6, 8} : Finset ℕ) = 12 ∧
      candidateDivisorUnion ({6, 8} : Finset ℕ) = {1, 2, 3, 4, 6, 8} ∧
      (8 ∈ candidateDivisorUnion ({6, 8} : Finset ℕ) ∧ ¬ 8 ∣ 12) ∧
      ∀ {F : Matrix (Fin (minPeriodLength ({6, 8} : Finset ℕ)))
        (Fin (periodSumTotient (candidateDivisorUnion ({6, 8} : Finset ℕ)))) ℂ},
        (F = fareyPeriodDict _ _ ∨ F = rptPeriodDict _ _ ∨ F = ccpt1PeriodDict _ _ ∨
          F = ccpt2PeriodDict _ _ ∨ F = occptPeriodDict _ _) →
        let H := nonDivisorSquareDict (by decide : 1 ≤ 6) (by decide : 1 ≤ 8) F
        IsUnit H ∧ H.rank = 12 ∧ ¬ (Hᴴ * H).IsDiag ∧ ¬ (Hᵀ * H).IsDiag ∧
          (∀ x z, x = H *ᵥ z ↔ z = H⁻¹ *ᵥ x) := by
  have hN12 : minPeriodLength ({6, 8} : Finset ℕ) = 12 := by
    rw [minPeriodLength_pair (by decide) (by decide)]; decide
  set S := candidateDivisorUnion ({6, 8} : Finset ℕ)
  have hS_eq : S = {1, 2, 3, 4, 6, 8} := by decide
  have hmain :
      minPeriodLength ({6, 8} : Finset ℕ) = 12 ∧
      S = {1, 2, 3, 4, 6, 8} ∧
      (8 ∈ S ∧ ¬ 8 ∣ 12) ∧
      ∀ {F : Matrix (Fin (minPeriodLength ({6, 8} : Finset ℕ)))
        (Fin (periodSumTotient S)) ℂ},
        (F = fareyPeriodDict _ S ∨ F = rptPeriodDict _ S ∨ F = ccpt1PeriodDict _ S ∨
          F = ccpt2PeriodDict _ S ∨ F = occptPeriodDict _ S) →
        let H := nonDivisorSquareDict (by decide : 1 ≤ 6) (by decide : 1 ≤ 8) F
        IsUnit H ∧ H.rank = 12 ∧ (¬ (Hᴴ * H).IsDiag ∧ ¬ (Hᵀ * H).IsDiag) ∧
          (∀ x z, x = H *ᵥ z ↔ z = H⁻¹ *ᵥ x) := by
    refine ⟨hN12, hS_eq, ⟨by rw [hS_eq]; decide, by decide⟩, ?_⟩
    intro F hF H
    have hinv := isUnit_nonDivisorSquareDict (by decide : 1 ≤ 6) (by decide : 1 ≤ 8) hF
    dsimp only at hinv
    have hrank : H.rank = 12 := hinv.2.1.trans hN12
    refine ⟨hinv.1, hrank, ?_, hinv.2.2⟩
    have h1_mem : 1 ∈ Set.range (periodEmb S) := by
      rw [periodEmb_def, Finset.range_orderEmbOfFin, hS_eq]; decide
    rcases h1_mem with ⟨i₁, hi₁⟩
    have h8_mem : 8 ∈ Set.range (periodEmb S) := by
      rw [periodEmb_def, Finset.range_orderEmbOfFin, hS_eq]; decide
    rcases h8_mem with ⟨i₈, hi₈⟩
    have hi_ne : i₁ ≠ i₈ := fun h ↦ by subst h; omega
    have hj₁_lt : 0 < (periodEmb S i₁).totient := by rw [hi₁]; decide
    let j₁ : Fin (periodEmb S i₁).totient := ⟨0, hj₁_lt⟩
    let J₁ : Fin (periodSumTotient S) := periodIndexEquiv S ⟨i₁, j₁⟩
    have hones_col : ∀ n : Fin (minPeriodLength ({6, 8} : Finset ℕ)),
        (F = fareyPeriodDict _ S → F n J₁ = 1) ∧
        (F = rptPeriodDict _ S → F n J₁ = 1) ∧
        (F = ccpt1PeriodDict _ S → F n J₁ = 1) ∧
        (F = ccpt2PeriodDict _ S → F n J₁ = 1) ∧
        (F = occptPeriodDict _ S → F n J₁ = 1) := fun n ↦ by
      have hp1_pos : 1 ≤ periodEmb S i₁ := by omega
      have hcop1 : coprimeOrderEmb (periodEmb S i₁) hp1_pos j₁ = 1 := by
        have hm := mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp1_pos j₁)
        simp only [hi₁] at hm; omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
      · simp only [J₁, fareyPeriodDict_def, assemblePeriodDict_apply_equiv, fareyGenBlock_apply,
          hi₁, hcop1, Nat.cast_one, Int.cast_one, dftAtom_def, div_one, mul_one]
        split_ifs
        · rw [show 2 * ↑Real.pi * Complex.I * (((n : ℕ) : ℤ) : ℂ) =
              ((n : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_int_mul_two_pi_mul_I]
        · exact absurd le_rfl (by assumption)
      · simp only [J₁, rptPeriodDict_def, assemblePeriodDict_apply_equiv, rptGenBlock_apply,
          dite_eq_left hp1_pos, ramanujanSeq_def]
        have : NeZero (periodEmb S i₁) := ⟨by omega⟩
        exact ramanujanSum_eq_one_of_eq_one hi₁ _
      · simp [J₁, ccpt1PeriodDict_def, hi₁, ccps1_one]
      · simp [J₁, ccpt2PeriodDict_def, hi₁]
      · simp [J₁, occptPeriodDict_def, hi₁, ccps1_one]
    have hstep : ∀ {J₂ : Fin (periodSumTotient S)}, J₁ ≠ J₂ →
        (Fᴴ * F) J₁ J₂ ≠ 0 → (Fᵀ * F) J₁ J₂ ≠ 0 →
        ¬ (Hᴴ * H).IsDiag ∧ ¬ (Hᵀ * H).IsDiag := fun hne hc ht ↦
      nonDivisorSquareDict_not_isDiag_of_pair (by decide) (by decide) hne hc ht
    have hN12_cast : minPeriodLength ({6, 8} : Finset ℕ) = 12 := hN12
    have hccps1_dot : (∑ n : Fin 12, (ccps1 8 (1 : ℤ) (n : ℤ) : ℂ)) ≠ 0 := by
      have hcast : (∑ n : Fin 12, (ccps1 8 (1 : ℤ) (n : ℤ) : ℂ)) =
          ((∑ n : Fin 12, ccps1 8 1 (n : ℤ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
      rw [hcast, ne_eq, Complex.ofReal_eq_zero]
      have hC : (∑ n : Fin 12, (ccps1 8 1 (n : ℤ) : ℂ)) =
          (ccps1 8 1 (0 : ℕ) : ℂ) + (ccps1 8 1 (1 : ℕ) : ℂ) +
            (ccps1 8 1 (2 : ℕ) : ℂ) + (ccps1 8 1 (3 : ℕ) : ℂ) :=
        sum_fin12_eq_four_add_eight (fun n ↦ (ccps1 8 1 (n : ℤ) : ℂ))
          (fun n ↦ by push_cast; rw [ccps1_eight_one_per8])
          (fun n ↦ by push_cast; rw [ccps1_eight_one_anti4]; simp)
      have hR := congrArg Complex.re hC
      rw [← Complex.ofReal_sum] at hR
      simp only [Complex.ofReal_re, Complex.add_re] at hR
      rw [hR]
      simp only [ccps1_def, ccpsScale_of_three_le (by decide : 3 ≤ 8), mul_one,
        Nat.cast_zero, Int.cast_zero, mul_zero, zero_div, Real.cos_zero, Nat.cast_one,
        Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat]
      have h1 : 2 * Real.pi / 8 = Real.pi / 4 := by ring
      have h2 : 2 * Real.pi * 2 / 8 = Real.pi / 2 := by ring
      have h3 : 2 * Real.pi * 3 / 8 = Real.pi - Real.pi / 4 := by ring
      rw [h1, h2, h3, Real.cos_pi_div_two, Real.cos_pi_sub]
      linarith
    rcases hF with rfl | rfl | rfl | rfl | rfl
    · have hc1 : 1 ∈ Set.range
          (coprimeOrderEmb (periodEmb S i₈) (by rw [hi₈]; decide)) := by
        rw [coprimeOrderEmb_def, Finset.range_orderEmbOfFin, Finset.mem_coe,
          mem_coprimeSet_iff, hi₈]
        decide
      rcases hc1 with ⟨j₈, hj₈⟩
      let J₈ := periodIndexEquiv S ⟨i₈, j₈⟩
      have hJ_ne : J₁ ≠ J₈ := fun h ↦
        hi_ne (congrArg Sigma.fst ((periodIndexEquiv S).injective h))
      have hdot : (∑ n : Fin (minPeriodLength ({6, 8} : Finset ℕ)),
          fareyPeriodDict (minPeriodLength ({6, 8} : Finset ℕ)) S n J₈) ≠ 0 := by
        have hrew : (∑ n : Fin (minPeriodLength ({6, 8} : Finset ℕ)),
            fareyPeriodDict (minPeriodLength ({6, 8} : Finset ℕ)) S n J₈) =
            ∑ n : Fin 12, dftAtom 8 1 (n : ℤ) := by
          rw [← Equiv.sum_comp (finCongr hN12_cast).symm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [J₈, fareyPeriodDict_def, assemblePeriodDict_apply_equiv, fareyGenBlock_apply,
            hj₈, hi₈, dite_eq_left (by decide : 1 ≤ 8), Nat.cast_one, finCongr_symm,
            finCongr_apply, Fin.val_cast]
        rw [hrew, sum_fin12_eq_four_add_eight (fun n : ℕ ↦ dftAtom 8 1 (n : ℤ))
          (fun n ↦ by push_cast; exact dftAtom_eight_one_per8 n)
          (fun n ↦ by push_cast; exact dftAtom_eight_one_anti4 n)]
        intro h0
        have hre := congrArg Complex.re h0
        have hre_term : ∀ m : ℕ, (dftAtom 8 1 (m : ℤ)).re = Real.cos (Real.pi * m / 4) := fun m ↦ by
          rw [dftAtom_def]
          have harg : 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((m : ℤ) : ℂ) /
                ((8 : ℕ) : ℂ) =
              ((0 : ℝ) : ℂ) + ((Real.pi * (m : ℝ) / 4 : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.exp_add_mul_I, Complex.ofReal_zero, Complex.exp_zero, one_mul,
            Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
            Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
          ring
        simp only [Complex.add_re, Complex.zero_re] at hre
        rw [hre_term 0, hre_term 1, hre_term 2, hre_term 3] at hre
        simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, Nat.cast_one, mul_one,
          Nat.cast_ofNat] at hre
        have hpi2 : Real.pi * 2 / 4 = Real.pi / 2 := by ring
        have hpi3 : Real.pi * 3 / 4 = Real.pi - Real.pi / 4 := by ring
        rw [hpi2, Real.cos_pi_div_two, hpi3, Real.cos_pi_sub] at hre
        linarith
      refine hstep hJ_ne ?_ ?_
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, (hones_col _).1 rfl, star_one,
          one_mul]; exact hdot
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, (hones_col _).1 rfl, one_mul]
        exact hdot
    · have hj₈_lt : 0 < (periodEmb S i₈).totient := by rw [hi₈]; decide
      let j₈ : Fin (periodEmb S i₈).totient := ⟨0, hj₈_lt⟩
      let J₈ := periodIndexEquiv S ⟨i₈, j₈⟩
      have hJ_ne : J₁ ≠ J₈ := fun h ↦
        hi_ne (congrArg Sigma.fst ((periodIndexEquiv S).injective h))
      have hdot : (∑ n : Fin (minPeriodLength ({6, 8} : Finset ℕ)),
          rptPeriodDict (minPeriodLength ({6, 8} : Finset ℕ)) S n J₈) ≠ 0 := by
        have hrew : (∑ n : Fin (minPeriodLength ({6, 8} : Finset ℕ)),
            rptPeriodDict (minPeriodLength ({6, 8} : Finset ℕ)) S n J₈) =
            (∑ n : Fin 8, ramanujanSeq 8 (n : ℤ)) + ∑ n : Fin 4, ramanujanSeq 8 (n : ℤ) := by
          have hterm : ∀ m : Fin 12,
              rptPeriodDict (minPeriodLength ({6, 8} : Finset ℕ)) S ((finCongr hN12_cast).symm m)
                J₈ = ramanujanSeq 8 (m : ℤ) := fun m ↦ by
            simp only [J₈, rptPeriodDict_def, assemblePeriodDict_apply_equiv, rptGenBlock_apply,
              j₈, Nat.cast_zero, sub_zero, finCongr_symm, finCongr_apply, Fin.val_cast]
            have : NeZero (periodEmb S i₈) := ⟨by rw [hi₈]; decide⟩
            rw [dite_eq_left (by rw [hi₈]; decide)]
            exact ramanujanSeq_eq_of_eq hi₈ (m : ℤ)
          rw [← Equiv.sum_comp (finCongr hN12_cast).symm
            (fun n ↦ rptPeriodDict (minPeriodLength ({6, 8} : Finset ℕ)) S n J₈)]
          simp_rw [hterm]
          change (∑ m : Fin (8 + 4), ramanujanSeq 8 (m : ℤ)) = _
          rw [Fin.sum_univ_add]
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [Fin.natAdd, Fin.val_mk, Nat.cast_add, Nat.cast_ofNat]
          simpa [add_comm] using ramanujanSeq_periodic 8 (n : ℤ)
        have h8 : (∑ n : Fin 8, ramanujanSeq 8 (n : ℤ)) = 0 := by
          simp_rw [ramanujanSeq_def]
          rw [show (∑ n : Fin 8, ZMod.ramanujanSum 8 ((n : ℤ) : ZMod 8)) =
              ∑ a : ZMod 8, ZMod.ramanujanSum 8 a from
            (ZMod.finEquiv 8).toEquiv.sum_comp _]
          rw [ZMod.sum_ramanujanSum]; simp
        have htot8 : Nat.totient 8 = 4 := by decide
        have hram0 : ramanujanSeq 8 0 = 4 := by
          rw [ramanujanSeq_def, Int.cast_zero, ZMod.ramanujanSum_zero, htot8]; norm_num
        have hram1 : ramanujanSeq 8 1 = 0 := by
          rw [ramanujanSeq_def, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
            ZMod.ramanujanSum_intCast_eq_holder]
          have hnsq : ¬ Squarefree (8 / Int.gcd ((1 : ℕ) : ℤ) ((8 : ℕ) : ℤ)) := by
            intro h; exact absurd (h 2 (by decide)) (by decide)
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
        have hram2 : ramanujanSeq 8 2 = 0 := by
          rw [ramanujanSeq_def, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
            ZMod.ramanujanSum_intCast_eq_holder]
          have hnsq : ¬ Squarefree (8 / Int.gcd ((2 : ℕ) : ℤ) ((8 : ℕ) : ℤ)) := by
            intro h; exact absurd (h 2 (by decide)) (by decide)
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
        have hram3 : ramanujanSeq 8 3 = 0 := by
          rw [ramanujanSeq_def, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
            ZMod.ramanujanSum_intCast_eq_holder]
          have hnsq : ¬ Squarefree (8 / Int.gcd ((3 : ℕ) : ℤ) ((8 : ℕ) : ℤ)) := by
            intro h; exact absurd (h 2 (by decide)) (by decide)
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
        rw [hrew, h8, zero_add, Fin.sum_univ_four]
        change ramanujanSeq 8 0 + ramanujanSeq 8 1 + ramanujanSeq 8 2 + ramanujanSeq 8 3 ≠ 0
        rw [hram0, hram1, hram2, hram3]
        norm_num
      refine hstep hJ_ne ?_ ?_
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, (hones_col _).2.1 rfl, star_one,
          one_mul]; exact hdot
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, (hones_col _).2.1 rfl, one_mul]
        exact hdot
    · have hp3 : 3 ≤ periodEmb S i₈ := by rw [hi₈]; decide
      have h1_half : 1 ∈ strictCoprimeHalfSet (periodEmb S i₈) := by
        rw [hi₈, mem_strictCoprimeHalfSet_iff]; decide
      rcases exists_ccsFreqAt_pair hp3 h1_half with ⟨j₈, _, hj₈_even, _, hj₈_k, _⟩
      let J₈ := periodIndexEquiv S ⟨i₈, j₈⟩
      have hJ_ne : J₁ ≠ J₈ := fun h ↦
        hi_ne (congrArg Sigma.fst ((periodIndexEquiv S).injective h))
      have hdot : (∑ n : Fin (minPeriodLength ({6, 8} : Finset ℕ)),
          ccpt1PeriodDict (minPeriodLength ({6, 8} : Finset ℕ)) S n J₈) ≠ 0 := by
        have hrew : (∑ n : Fin (minPeriodLength ({6, 8} : Finset ℕ)),
            ccpt1PeriodDict (minPeriodLength ({6, 8} : Finset ℕ)) S n J₈) =
            ∑ n : Fin 12, (ccps1 8 (1 : ℤ) (n : ℤ) : ℂ) := by
          rw [← Equiv.sum_comp (finCongr hN12_cast).symm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [J₈, ccpt1PeriodDict_def, assemblePeriodDict_apply_equiv, ccpt1GenBlock_apply,
            ite_eq_left hj₈_even, hj₈_k, hi₈, dite_eq_left (by decide : 3 ≤ 8), Nat.cast_one,
            finCongr_symm, finCongr_apply, Fin.val_cast]
        rw [hrew]; exact hccps1_dot
      refine hstep hJ_ne ?_ ?_
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, (hones_col _).2.2.1 rfl,
          star_one, one_mul]; exact hdot
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, (hones_col _).2.2.1 rfl, one_mul]
        exact hdot
    · have hp3 : 3 ≤ periodEmb S i₈ := by rw [hi₈]; decide
      have h1_half : 1 ∈ strictCoprimeHalfSet (periodEmb S i₈) := by
        rw [hi₈, mem_strictCoprimeHalfSet_iff]; decide
      rcases exists_ccsFreqAt_pair hp3 h1_half with ⟨j₈, _, hj₈_even, _, hj₈_k, _⟩
      let J₈ := periodIndexEquiv S ⟨i₈, j₈⟩
      have hJ_ne : J₁ ≠ J₈ := fun h ↦
        hi_ne (congrArg Sigma.fst ((periodIndexEquiv S).injective h))
      have hdot : (∑ n : Fin (minPeriodLength ({6, 8} : Finset ℕ)),
          ccpt2PeriodDict (minPeriodLength ({6, 8} : Finset ℕ)) S n J₈) ≠ 0 := by
        have hrew : (∑ n : Fin (minPeriodLength ({6, 8} : Finset ℕ)),
            ccpt2PeriodDict (minPeriodLength ({6, 8} : Finset ℕ)) S n J₈) =
            ∑ n : Fin 12, (ccps2 8 (1 : ℤ) (n : ℤ) : ℂ) := by
          rw [← Equiv.sum_comp (finCongr hN12_cast).symm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [J₈, ccpt2PeriodDict_def, assemblePeriodDict_apply_equiv, ccpt2GenBlock_apply,
            ite_eq_left hj₈_even, hj₈_k, hi₈, dite_eq_left (by decide : 3 ≤ 8), Nat.cast_one,
            finCongr_symm, finCongr_apply, Fin.val_cast]
        rw [hrew]
        have hC : (∑ n : Fin 12, (ccps2 8 1 (n : ℤ) : ℂ)) =
            (ccps2 8 1 (0 : ℕ) : ℂ) + (ccps2 8 1 (1 : ℕ) : ℂ) +
              (ccps2 8 1 (2 : ℕ) : ℂ) + (ccps2 8 1 (3 : ℕ) : ℂ) :=
          sum_fin12_eq_four_add_eight (fun n ↦ (ccps2 8 1 (n : ℤ) : ℂ))
            (fun n ↦ by push_cast; rw [ccps2_eight_one_per8])
            (fun n ↦ by push_cast; rw [ccps2_eight_one_anti4]; simp)
        have hR := congrArg Complex.re hC
        rw [← Complex.ofReal_sum] at hR
        simp only [Complex.ofReal_re, Complex.add_re] at hR
        rw [← Complex.ofReal_sum, ne_eq, Complex.ofReal_eq_zero, hR]
        simp only [ccps2_of_three_le (by decide : 3 ≤ 8), Nat.cast_zero, Int.cast_zero, mul_zero,
          zero_div, Real.sin_zero, Nat.cast_one, Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat]
        have hs1 : 0 < Real.sin (2 * Real.pi * 1 * 1 / 8) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
        have hs2 : 2 * Real.pi * 1 * 2 / 8 = Real.pi / 2 := by ring
        have hs3 : 0 < Real.sin (2 * Real.pi * 1 * 3 / 8) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
        rw [hs2, Real.sin_pi_div_two]
        linarith
      refine hstep hJ_ne ?_ ?_
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, (hones_col _).2.2.2.1 rfl,
          star_one, one_mul]; exact hdot
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, (hones_col _).2.2.2.1 rfl, one_mul]
        exact hdot
    · have hp3 : 3 ≤ periodEmb S i₈ := by rw [hi₈]; decide
      have h1_half : 1 ∈ strictCoprimeHalfSet (periodEmb S i₈) := by
        rw [hi₈, mem_strictCoprimeHalfSet_iff]; decide
      rcases exists_ccsFreqAt_pair hp3 h1_half with ⟨j₈, _, hj₈_even, _, hj₈_k, _⟩
      let J₈ := periodIndexEquiv S ⟨i₈, j₈⟩
      have hJ_ne : J₁ ≠ J₈ := fun h ↦
        hi_ne (congrArg Sigma.fst ((periodIndexEquiv S).injective h))
      have hdot : (∑ n : Fin (minPeriodLength ({6, 8} : Finset ℕ)),
          occptPeriodDict (minPeriodLength ({6, 8} : Finset ℕ)) S n J₈) ≠ 0 := by
        have hrew : (∑ n : Fin (minPeriodLength ({6, 8} : Finset ℕ)),
            occptPeriodDict (minPeriodLength ({6, 8} : Finset ℕ)) S n J₈) =
            ∑ n : Fin 12, (ccps1 8 (1 : ℤ) (n : ℤ) : ℂ) := by
          rw [← Equiv.sum_comp (finCongr hN12_cast).symm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [J₈, occptPeriodDict_def, assemblePeriodDict_apply_equiv, occptGenBlock_apply,
            ite_eq_left hj₈_even, hj₈_k, hi₈, dite_eq_left (by decide : 3 ≤ 8), Nat.cast_one,
            finCongr_symm, finCongr_apply, Fin.val_cast]
        rw [hrew]; exact hccps1_dot
      refine hstep hJ_ne ?_ ?_
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, (hones_col _).2.2.2.2 rfl,
          star_one, one_mul]; exact hdot
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, (hones_col _).2.2.2.2 rfl, one_mul]
        exact hdot
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, fun hF ↦
    ⟨(hmain.2.2.2 hF).1, (hmain.2.2.2 hF).2.1, (hmain.2.2.2 hF).2.2.1.1,
      (hmain.2.2.2 hF).2.2.1.2, (hmain.2.2.2 hF).2.2.2⟩⟩

end Papers.arxiv_2107_06173
