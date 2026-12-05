module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Du, Deyuan Meng, Mingjun Du,
   "Characterization of Collective Behaviors for Directed Signed Networks", arXiv:2105.02402 (v1),
   https://arxiv.org/abs/2105.02402. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2105_02402.Preliminaries
public import Papers.arxiv_2105_02402.SpectrumAndRightEigenvector
public import TauCeti.LinearAlgebra.Matrix.Minor

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectral Dichotomy, Grounded Laplacians, and Left Null-Vectors

This module develops the spectral theory of signed digraph Laplacians and grounded Laplacians
from Sections II-B, III, and IV of `arXiv:2105.02402v1` under standard Lean axioms:

1. **Weakly diagonally dominant matrices with nonnegative diagonal**:
   every nonzero complex eigenvalue has strictly positive real part, so `-M` is Hurwitz stable
   if and only if `M.det ≠ 0`. Applied via Taussky's theorem to grounded Laplacians
   `G.laplacian + Matrix.diagonal d`, yielding positive determinant and Hurwitz stability of
   `-(L_{nr} + B)`.
2. **Strongly connected spectral dichotomy and left zero-eigenvector**:
   a nonempty strongly connected signed digraph `G` has `-G.laplacian` Hurwitz stable (and
   `0 < G.laplacian.det`) when structurally unbalanced, and has a 1-dimensional zero eigenspace
   spanned by any balancing sign vector `σ`, strictly positive codimension-one principal minors
   `0 < G.laplacian.principalMinor (Finset.univ.erase i)`, a simple zero eigenvalue
   `G.laplacian.charpoly.rootMultiplicity 0 = 1`, and left zero-eigenvector
   `fun i ↦ σ i * G.laplacian.principalMinor (Finset.univ.erase i)` when structurally balanced.
3. **Laplacian eigenvalue dichotomy for quasi-strongly connected signed digraphs (Lemma 1)**:
   `SignedDigraph.SatisfiesR1` (simple zero eigenvalue and positive real parts for all nonzero
   eigenvalues) and `SignedDigraph.SatisfiesR2` (Hurwitz stability of `-G.laplacian`), together
   with `G.SatisfiesR1 ↔ G.SatisfiesC1 ∨ G.SatisfiesC2`, `G.SatisfiesR2 ↔ G.SatisfiesC3`, and
   the determinant criteria `G.SatisfiesR1 ↔ G.laplacian.det = 0` and
   `G.SatisfiesR2 ↔ G.laplacian.det ≠ 0`.

## Main declarations

* `Papers.arxiv_2105_02402.SignedDigraph.isHurwitzStable_neg_laplacian_add_diagonal`:
  Taussky grounded-Laplacian Hurwitz stability and positive determinant.
* `Papers.arxiv_2105_02402.SignedDigraph.isHurwitzStable_neg_laplacianNr_add_inDegreeFromRoots`:
  Hurwitz stability and positive determinant of `L_{nr} + B` under a standard rooted split.
* `Papers.arxiv_2105_02402.SignedDigraph.IsStronglyConnected`:
  `laplacian_mulVec_eq_zero_of_unbalanced`, `isHurwitzStable_neg_laplacian_of_unbalanced`,
  and `laplacian_mulVec_eq_zero_iff` for strongly connected Laplacian kernel and dichotomy.
* `Papers.arxiv_2105_02402.SignedDigraph.IsStronglyConnected.principalMinor_erase_laplacian_pos`,
  `Papers.arxiv_2105_02402.SignedDigraph.IsStronglyConnected.leftZeroVec`,
  `Papers.arxiv_2105_02402.SignedDigraph.IsStronglyConnected.leftZeroVec_spec`,
  and `IsStronglyConnected.rootMultiplicity_zero_charpoly_eq_one`:
  positivity of codimension-one principal minors, left zero-eigenvector, and simple zero root.
* `Papers.arxiv_2105_02402.SignedDigraph.SatisfiesR1`,
  `Papers.arxiv_2105_02402.SignedDigraph.SatisfiesR2`,
  `Papers.arxiv_2105_02402.SignedDigraph.lemma1_dichotomy`,
  `Papers.arxiv_2105_02402.SignedDigraph.lemma1_satisfiesR1_iff`,
  `Papers.arxiv_2105_02402.SignedDigraph.lemma1_satisfiesR2_iff`:
  Lemma 1 spectral characterization for quasi-strongly connected signed digraphs.

## Source correspondence

* Section II-B (`duwen-v11.tex`, lines 210–227, Lemma 1): `SatisfiesR1`, `SatisfiesR2`,
  `lemma1_dichotomy`, `lemma1_satisfiesR1_iff`, `lemma1_satisfiesR2_iff`.
* Section III (`duwen-v11.tex`, lines 298–304) and Section IV (`duwen-v11.tex`, lines 335–366):
  strongly connected `L_r` spectral properties, left zero-eigenvector, and `L_{nr} + B`
  invertibility (`\cite[Lemma 5]{Meng16}`).

## Formalization Notes

* Line 303 (`duwen-v11.tex`) writes the rooted left zero-eigenvector as
  `[\det(L_{11}), \dots, \det(L_{mm})]^\top` without the balancing sign factors `\sigma_i` (which
  appear in eq. (12), line 441); `IsStronglyConnected.leftZeroVec` incorporates `\sigma_i`.
-/

public section

namespace Papers.arxiv_2105_02402

open scoped Matrix Polynomial

namespace SignedDigraph

/-! ### Part 1: Diagonally dominant nonnegative-diagonal spectrum and grounded Laplacians -/

section GroundedSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma norm_ofReal_sub_gt_of_re_le_zero {a : ℝ} (ha : 0 ≤ a) {z : ℂ}
    (hzre : z.re ≤ 0) (hz : z ≠ 0) : a < ‖(a : ℂ) - z‖ := by
  have hsq : a ^ 2 < ((a : ℂ) - z).re ^ 2 + ((a : ℂ) - z).im ^ 2 := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
    have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by
      by_contra hle
      have h0 : z.re ^ 2 + z.im ^ 2 ≤ 0 := not_lt.mp hle
      have hre0 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      have him0 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      exact hz (Complex.ext hre0 him0)
    nlinarith [mul_nonneg ha (neg_nonneg.mpr hzre)]
  have hnorm_sq : ‖(a : ℂ) - z‖ ^ 2 = ((a : ℂ) - z).re ^ 2 + ((a : ℂ) - z).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  nlinarith [norm_nonneg ((a : ℂ) - z)]

/-- For any real weakly row diagonally dominant matrix `M` with nonnegative diagonal entries,
every nonzero complex eigenvalue of `M` has strictly positive real part. -/
theorem re_pos_of_aeval_charpoly_eq_zero_of_isRowDiagDominant {M : Matrix V V ℝ}
    (hdom : M.IsRowDiagDominant) (hdiag : ∀ i, 0 ≤ M i i)
    {z : ℂ} (hroot : Polynomial.aeval z M.charpoly = 0) (hz : z ≠ 0) : 0 < z.re := by
  by_contra hle
  have hzre : z.re ≤ 0 := not_lt.mp hle
  let B : Matrix V V ℂ := M.map (algebraMap ℝ ℂ) - z • (1 : Matrix V V ℂ)
  have hBdet : B.det = 0 := by
    have hneg : Matrix.scalar V z - M.map (algebraMap ℝ ℂ) = -B := by
      ext i j; by_cases hij : i = j <;> simp [B, hij]
    have hchar : Polynomial.aeval z M.charpoly =
        (Matrix.scalar V z - M.map (algebraMap ℝ ℂ)).det := by
      rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
    rw [hchar, hneg, Matrix.det_neg, mul_eq_zero] at hroot
    exact hroot.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hBstrict : B.IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff]
    intro i
    have hoff : B.offDiagRowSum i = M.offDiagRowSum i := by
      rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [B, hij, Complex.norm_real]
    have hdom_i : M.offDiagRowSum i ≤ M i i := by
      simpa [Real.norm_of_nonneg (hdiag i)] using hdom i
    have hdiag_i : M i i < ‖B i i‖ := by
      simpa [B] using norm_ofReal_sub_gt_of_re_le_zero (hdiag i) hzre hz
    exact hoff ▸ hdom_i.trans_lt hdiag_i
  exact hBstrict.det_ne_zero hBdet

/-- For a real weakly row diagonally dominant matrix `M` with nonnegative diagonal entries,
`-M` is Hurwitz stable if and only if `M.det ≠ 0`. -/
theorem isHurwitzStable_neg_iff_det_ne_zero_of_isRowDiagDominant {M : Matrix V V ℝ}
    (hdom : M.IsRowDiagDominant) (hdiag : ∀ i, 0 ≤ M i i) :
    (-M).IsHurwitzStable ↔ M.det ≠ 0 := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  constructor
  · intro hH hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let vC : V → ℂ := fun i ↦ (v i : ℂ)
    have hvC_ne : vC ≠ 0 := fun h0 ↦ hv_ne (funext fun i ↦ by
      have := congrFun h0 i
      simpa [vC] using this)
    have hmv : (-M).map (algebraMap ℝ ℂ) *ᵥ vC = (0 : ℂ) • vC := by
      ext i
      have hi : ∑ j : V, M i j * v j = 0 := congrFun hv0 i
      have hiC : ((∑ j : V, M i j * v j : ℝ) : ℂ) = 0 := by exact_mod_cast hi
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Matrix.neg_apply, zero_smul, Pi.zero_apply, vC]
      calc ∑ x : V, ↑(-M i x) * ↑(v x)
        _ = -((∑ j : V, M i j * v j : ℝ) : ℂ) := by
            push_cast
            simp only [neg_mul, Finset.sum_neg_distrib]
        _ = 0 := neg_eq_zero.mpr hiC
    have hlt := hH 0 vC hvC_ne hmv
    simp at hlt
  · intro hdet z v hv hmv
    have hmv' : M.map (algebraMap ℝ ℂ) *ᵥ v = (-z) • v := by
      have hmap : (-M).map (algebraMap ℝ ℂ) = -(M.map (algebraMap ℝ ℂ)) := by
        ext i j; simp
      rw [hmap, Matrix.neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at hmv
      exact hmv
    have hzne : -z ≠ 0 := by
      intro hz0
      rw [hz0, zero_smul] at hmv'
      have hdetC : (M.map (algebraMap ℝ ℂ)).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hmv'⟩
      have hmap : (M.map (algebraMap ℝ ℂ)).det = (M.det : ℂ) := by
        simpa using (RingHom.map_det (algebraMap ℝ ℂ) M).symm
      rw [hmap, Complex.ofReal_eq_zero] at hdetC
      exact hdet hdetC
    have hroot : Polynomial.aeval (-z) M.charpoly = 0 := by
      have hchar : Polynomial.aeval (-z) M.charpoly =
          (Matrix.scalar V (-z) - M.map (algebraMap ℝ ℂ)).det := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
      rw [hchar, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨v, hv, ?_⟩
      simp only [Complex.coe_algebraMap] at hmv'
      simp [Matrix.sub_mulVec, Matrix.scalar_apply, hmv']
    have hpos := re_pos_of_aeval_charpoly_eq_zero_of_isRowDiagDominant hdom hdiag hroot hzne
    simpa using hpos

/-- Every matrix `G.laplacian + Matrix.diagonal d` with `d ≥ 0` is weakly row diagonally
dominant and has nonnegative diagonal entries. -/
theorem laplacian_add_diagonal_isRowDiagDominant (G : SignedDigraph V) {d : V → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    (G.laplacian + Matrix.diagonal d).IsRowDiagDominant ∧
      ∀ i, 0 ≤ (G.laplacian + Matrix.diagonal d) i i := by
  have hdiag : ∀ i, 0 ≤ (G.laplacian + Matrix.diagonal d) i i := fun i ↦ by
    simp only [Matrix.add_apply, laplacian_diag, Matrix.diagonal_apply_eq]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hd i)
  refine ⟨Matrix.isRowDiagDominant_iff.mpr fun i ↦ ?_, hdiag⟩
  have hdiag_norm : ‖(G.laplacian + Matrix.diagonal d) i i‖ =
      (∑ k : V, |G.adjWeight i k|) + d i := by
    rw [Real.norm_of_nonneg (hdiag i), Matrix.add_apply, laplacian_diag, Matrix.diagonal_apply_eq]
  have hoff : (G.laplacian + Matrix.diagonal d).offDiagRowSum i = ∑ k : V, |G.adjWeight i k| := by
    rw [Matrix.offDiagRowSum_def, ← Finset.add_sum_erase Finset.univ (fun k ↦ |G.adjWeight i k|)
      (Finset.mem_univ i), G.adjWeight_diag i, abs_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp [hij]
  rw [hoff, hdiag_norm]
  linarith [hd i]

/-- **Taussky grounded-Laplacian theorem**: if `d ≥ 0` everywhere and every node `i` is reachable
via directed edges from some node `r` with `0 < d r`, then `-(G.laplacian + Matrix.diagonal d)` is
Hurwitz stable and `0 < (G.laplacian + Matrix.diagonal d).det`. -/
theorem isHurwitzStable_neg_laplacian_add_diagonal (G : SignedDigraph V) {d : V → ℝ}
    (hd : ∀ i, 0 ≤ d i)
    (hreach : ∀ i : V, ∃ r : V, 0 < d r ∧ Relation.ReflTransGen G.HasEdge r i) :
    (-(G.laplacian + Matrix.diagonal d)).IsHurwitzStable ∧
      0 < (G.laplacian + Matrix.diagonal d).det := by
  let M : Matrix V V ℝ := G.laplacian + Matrix.diagonal d
  obtain ⟨hdom, hdiag⟩ := laplacian_add_diagonal_isRowDiagDominant G hd
  have hadj : ∀ {a b : V}, G.HasEdge a b → M.OffDiagAdj b a := fun {a b} hab ↦ by
    refine ⟨hab.ne.symm, ?_⟩
    dsimp only [M]
    rw [Matrix.add_apply, G.laplacian_offDiag hab.ne.symm,
      Matrix.diagonal_apply_ne _ hab.ne.symm, add_zero, neg_ne_zero]
    exact hab
  have hwalk : ∀ {a b : V}, Relation.ReflTransGen G.HasEdge a b →
      Relation.ReflTransGen M.OffDiagAdj b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hadj hbc) ih
  have hreachM : ∀ i : V, ∃ r : V, Relation.ReflTransGen M.OffDiagAdj i r ∧
      M.offDiagRowSum r < ‖M r r‖ := by
    intro i
    obtain ⟨r, hdr, hri⟩ := hreach i
    refine ⟨r, hwalk hri, ?_⟩
    have hdiag_r : ‖M r r‖ = (∑ k : V, |G.adjWeight r k|) + d r := by
      rw [Real.norm_of_nonneg (hdiag r), Matrix.add_apply, laplacian_diag, Matrix.diagonal_apply_eq]
    have hoff_r : M.offDiagRowSum r = ∑ k : V, |G.adjWeight r k| := by
      rw [Matrix.offDiagRowSum_def, ← Finset.add_sum_erase Finset.univ (fun k ↦ |G.adjWeight r k|)
        (Finset.mem_univ r), G.adjWeight_diag r, abs_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [M, hrj]
    linarith
  have hdet_ne : M.det ≠ 0 := Matrix.det_ne_zero_of_isRowDiagDominant_of_reachable hdom hreachM
  have hH : (-M).IsHurwitzStable :=
    (isHurwitzStable_neg_iff_det_ne_zero_of_isRowDiagDominant hdom hdiag).mpr hdet_ne
  have hpos : 0 < M.det := by
    have hmul := hH.neg_one_pow_mul_det_pos
    rw [Matrix.det_neg, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hmul
    exact hmul
  exact ⟨hH, hpos⟩

/-- For a quasi-strongly connected signed digraph under a standard rooted split `m ≤ n`, the
grounded non-rooted block `L_{nr} + B` satisfies `(-(L_{nr} + B)).IsHurwitzStable` and
`0 < (L_{nr} + B).det`. -/
theorem isHurwitzStable_neg_laplacianNr_add_inDegreeFromRoots {n : ℕ}
    {G : SignedDigraph (Fin n)} {m : ℕ} {hm : m ≤ n}
    (hQSC : G.IsQuasiStronglyConnected) (hsplit : G.IsStandardRootedSplit m hm) :
    (-((G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm)).IsHurwitzStable ∧
      0 < ((G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm).det :=
  (G.nonRootedSubgraph m hm).isHurwitzStable_neg_laplacian_add_diagonal
    (G.inDegreeFromRootsVec_nonneg m hm)
    (G.exists_pos_inDegreeFromRootsVec_reflTransGen hQSC hsplit)

end GroundedSpectrum

/-! ### Part 2: Strongly connected spectral dichotomy and left zero-eigenvector -/

section StronglyConnectedSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a strongly connected signed digraph, any nonzero real nullvector `v` of `G.laplacian`
normalizes by its sup norm to a balancing sign vector of `G`. -/
theorem IsStronglyConnected.exists_signVector_of_laplacian_mulVec_eq_zero {G : SignedDigraph V}
    (hSC : G.IsStronglyConnected) {v : V → ℝ} (hv : G.laplacian *ᵥ v = 0) (hne : v ≠ 0) :
    ∃ (M : ℝ) (σ : V → ℝ), 0 < M ∧ IsSignVector σ ∧ v = M • σ ∧
      ∀ i j, σ i * G.adjWeight i j * σ j = |G.adjWeight i j| := by
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hne
  have : Nonempty V := ⟨i₁⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|) Finset.univ_nonempty
  set M : ℝ := |v i₀|
  have hMpos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hi₁) (hmax i₁ (Finset.mem_univ i₁))
  have hle_M : ∀ j : V, |v j| ≤ M := fun j ↦ hmax j (Finset.mem_univ j)
  have hstep : ∀ {j i : V}, G.HasEdge j i → |v i| = M → |v j| = M := fun {j i} hji hi ↦ by
    apply le_antisymm (hle_M j)
    by_contra! hlt
    have hrow : (∑ k : V, |G.adjWeight i k|) * v i =
        ∑ k ∈ Finset.univ.erase i, G.adjWeight i k * v k := by
      have h0 := congrFun hv i
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
        (fun k ↦ G.laplacian i k * v k) (Finset.mem_univ i), laplacian_diag] at h0
      have hoff : ∑ k ∈ Finset.univ.erase i, G.laplacian i k * v k =
          -∑ k ∈ Finset.univ.erase i, G.adjWeight i k * v k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [G.laplacian_offDiag (Finset.ne_of_mem_erase hk).symm, neg_mul]
      linarith
    have hsum_eq : ∑ k ∈ Finset.univ.erase i, |G.adjWeight i k| = ∑ k : V, |G.adjWeight i k| := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |G.adjWeight i k|) (Finset.mem_univ i),
        G.adjWeight_diag i, abs_zero, zero_add]
    have h1 : (∑ k ∈ Finset.univ.erase i, |G.adjWeight i k|) * M =
        |∑ k ∈ Finset.univ.erase i, G.adjWeight i k * v k| := by
      rw [hsum_eq, ← hrow, abs_mul, hi, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    have h2 : |∑ k ∈ Finset.univ.erase i, G.adjWeight i k * v k| ≤
        ∑ k ∈ Finset.univ.erase i, |G.adjWeight i k| * |v k| := by
      simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun k ↦ G.adjWeight i k * v k) (Finset.univ.erase i)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji.ne, Finset.mem_univ j⟩
    have h3 : ∑ k ∈ Finset.univ.erase i, |G.adjWeight i k| * |v k| <
        (∑ k ∈ Finset.univ.erase i, |G.adjWeight i k|) * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hle_M k) (abs_nonneg _))
        ⟨j, hj_mem, mul_lt_mul_of_pos_left hlt (abs_pos.mpr hji)⟩
    linarith
  have hall_abs : ∀ u : V, |v u| = M := fun u ↦ by
    have hrel := (hSC u).reflTransGen i₀
    induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hbc _ ih => exact hstep hbc ih
  let σ : V → ℝ := fun i ↦ v i / M
  have hσ : IsSignVector σ := fun i ↦ by
    rcases (abs_eq hMpos.le).mp (hall_abs i) with hi | hi
    · exact Or.inr (by simp [σ, hi, hMpos.ne'])
    · exact Or.inl (by simp [σ, hi, hMpos.ne'])
  have hv_eq : v = M • σ := by
    ext i
    simp [σ, mul_div_cancel₀ _ hMpos.ne']
  have hLσ : G.laplacian *ᵥ σ = 0 := by
    have h : M • (G.laplacian *ᵥ σ) = 0 := by
      rw [← Matrix.mulVec_smul, ← hv_eq, hv]
    exact (smul_eq_zero.mp h).resolve_left hMpos.ne'
  refine ⟨M, σ, hMpos, hσ, hv_eq, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp
  · have hrow : ∑ k ∈ Finset.univ.erase i, σ i * G.adjWeight i k * σ k =
        ∑ k ∈ Finset.univ.erase i, |G.adjWeight i k| := by
      have hsum_abs : ∑ k : V, |G.adjWeight i k| =
          ∑ k ∈ Finset.univ.erase i, |G.adjWeight i k| := by
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |G.adjWeight i k|) (Finset.mem_univ i),
          G.adjWeight_diag i, abs_zero, zero_add]
      have hoff : ∑ k ∈ Finset.univ.erase i, G.laplacian i k * σ k =
          -∑ k ∈ Finset.univ.erase i, G.adjWeight i k * σ k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [G.laplacian_offDiag (Finset.ne_of_mem_erase hk).symm, neg_mul]
      have hsub0 : σ i * (∑ k ∈ Finset.univ.erase i, |G.adjWeight i k|) * σ i -
          ∑ k ∈ Finset.univ.erase i, σ i * (G.adjWeight i k * σ k) = 0 := by
        have h0 := congrArg (fun x ↦ σ i * x) (congrFun hLσ i)
        rw [Pi.zero_apply, mul_zero, Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
          (fun k ↦ G.laplacian i k * σ k) (Finset.mem_univ i), laplacian_diag, hsum_abs,
          hoff] at h0
        have hterm : ∑ k ∈ Finset.univ.erase i, σ i * (G.adjWeight i k * σ k) =
            σ i * ∑ k ∈ Finset.univ.erase i, G.adjWeight i k * σ k := by
          rw [Finset.mul_sum]
        rw [hterm]
        linear_combination h0
      have hlhs_abs : σ i * (∑ k ∈ Finset.univ.erase i, |G.adjWeight i k|) * σ i =
          ∑ k ∈ Finset.univ.erase i, |G.adjWeight i k| := by
        calc σ i * (∑ k ∈ Finset.univ.erase i, |G.adjWeight i k|) * σ i
          _ = (σ i * σ i) * ∑ k ∈ Finset.univ.erase i, |G.adjWeight i k| := by ring
          _ = ∑ k ∈ Finset.univ.erase i, |G.adjWeight i k| := by rw [hσ.mul_self i, one_mul]
      rw [hlhs_abs, sub_eq_zero] at hsub0
      calc ∑ k ∈ Finset.univ.erase i, σ i * G.adjWeight i k * σ k
        _ = ∑ k ∈ Finset.univ.erase i, σ i * (G.adjWeight i k * σ k) := by
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k ∈ Finset.univ.erase i, |G.adjWeight i k| := hsub0.symm
    have hle_each : ∀ k ∈ Finset.univ.erase i, σ i * G.adjWeight i k * σ k ≤ |G.adjWeight i k| :=
      fun k _ ↦ by
        calc σ i * G.adjWeight i k * σ k ≤ |σ i * G.adjWeight i k * σ k| := le_abs_self _
          _ = |σ i| * |G.adjWeight i k| * |σ k| := by simp only [abs_mul]
          _ = |G.adjWeight i k| := by rw [hσ.abs_eq_one i, hσ.abs_eq_one k, one_mul, mul_one]
    have hdiff0 : ∑ k ∈ Finset.univ.erase i,
        (|G.adjWeight i k| - σ i * G.adjWeight i k * σ k) = 0 := by
      rw [Finset.sum_sub_distrib, hrow, sub_self]
    have hj_term := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ sub_nonneg.mpr (hle_each k hk)).mp
      hdiff0 j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    linarith

/-- If a strongly connected signed digraph `G` is structurally unbalanced, then `G.laplacian` has
trivial right kernel. -/
theorem IsStronglyConnected.laplacian_mulVec_eq_zero_of_unbalanced {G : SignedDigraph V}
    (hSC : G.IsStronglyConnected) (hunbal : G.IsStructurallyUnbalanced) {v : V → ℝ}
    (hv : G.laplacian *ᵥ v = 0) : v = 0 := by
  by_contra hne
  obtain ⟨_, σ, _, hσ, _, hbal⟩ := hSC.exists_signVector_of_laplacian_mulVec_eq_zero hv hne
  exact hunbal ((G.isStructurallyBalanced_iff_exists_signVector).mpr ⟨σ, hσ, hbal⟩)

/-- If a strongly connected signed digraph `G` is structurally unbalanced, then
`G.laplacian.det ≠ 0`, `-G.laplacian` is Hurwitz stable, and `0 < G.laplacian.det`. -/
theorem IsStronglyConnected.isHurwitzStable_neg_laplacian_of_unbalanced {G : SignedDigraph V}
    (hSC : G.IsStronglyConnected) (hunbal : G.IsStructurallyUnbalanced) :
    (-G.laplacian).IsHurwitzStable ∧ 0 < G.laplacian.det := by
  obtain ⟨hdom, hdiag⟩ :=
    laplacian_add_diagonal_isRowDiagDominant G (d := fun _ ↦ 0) (fun _ ↦ le_rfl)
  rw [Matrix.diagonal_zero, add_zero] at hdom hdiag
  have hdet_ne : G.laplacian.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hSC.laplacian_mulVec_eq_zero_of_unbalanced hunbal hv0)
  have hH : (-G.laplacian).IsHurwitzStable :=
    (isHurwitzStable_neg_iff_det_ne_zero_of_isRowDiagDominant hdom hdiag).mpr hdet_ne
  have hpos : 0 < G.laplacian.det := by
    have hmul := hH.neg_one_pow_mul_det_pos
    rw [Matrix.det_neg, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hmul
    exact hmul
  exact ⟨hH, hpos⟩

/-- On a strongly connected structurally balanced signed digraph with balancing sign vector `σ`,
the right nullspace of `G.laplacian` is the 1-dimensional span of `σ`. -/
theorem IsStronglyConnected.laplacian_mulVec_eq_zero_iff {G : SignedDigraph V}
    (hSC : G.IsStronglyConnected) {σ : V → ℝ} (hσ : IsSignVector σ)
    (hbal : ∀ i j, σ i * G.adjWeight i j * σ j = |G.adjWeight i j|) (v : V → ℝ) :
    G.laplacian *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • σ := by
  constructor
  · intro hv
    by_cases hv0 : v = 0
    · exact ⟨0, by simp [hv0]⟩
    · obtain ⟨M, τ, _, hτ, hv_eq, hbal_τ⟩ :=
        hSC.exists_signVector_of_laplacian_mulVec_eq_zero hv hv0
      rcases hSC.signVector_eq_or_eq_neg hσ hτ hbal hbal_τ with hpos | hneg
      · refine ⟨M, ?_⟩
        rw [hv_eq]
        ext i; simp [hpos i]
      · refine ⟨-M, ?_⟩
        rw [hv_eq]
        ext i; simp [hneg i]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, laplacian_mulVec_signVector_eq_zero hσ hbal, smul_zero]

/-- On a strongly connected signed digraph, every codimension-one principal minor of `G.laplacian`
is strictly positive. -/
theorem IsStronglyConnected.principalMinor_erase_laplacian_pos {G : SignedDigraph V}
    (hSC : G.IsStronglyConnected) (i : V) :
    0 < G.laplacian.principalMinor (Finset.univ.erase i) := by
  let S : Set V := {j | j ≠ i}
  let Gs : SignedDigraph S := G.induce S
  let d : S → ℝ := fun j ↦ |G.adjWeight j.1 i|
  have hd : ∀ j : S, 0 ≤ d j := fun _ ↦ abs_nonneg _
  let eS : Unit ⊕ S ≃ V :=
    { toFun := Sum.elim (fun _ ↦ i) Subtype.val
      invFun := fun x ↦ if hx : x = i then Sum.inl () else Sum.inr ⟨x, hx⟩
      left_inv := by
        rintro (⟨⟩ | x)
        · simp
        · have hx : x.1 ≠ i := x.2
          simp [hx]
      right_inv := fun x ↦ by
        by_cases hx : x = i <;> simp [hx] }
  have hsub_eq : G.laplacian.submatrix (Subtype.val : S → V) Subtype.val =
      Gs.laplacian + Matrix.diagonal d := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.submatrix_apply, G.laplacian_diag, Matrix.add_apply, Gs.laplacian_diag,
        Matrix.diagonal_apply_eq]
      rw [← Equiv.sum_comp eS, Fintype.sum_sum_type, Fintype.sum_unique, add_comm]
      rfl
    · have hab' : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
      rw [Matrix.submatrix_apply, G.laplacian_offDiag hab', Matrix.add_apply,
        Gs.laplacian_offDiag hab, Matrix.diagonal_apply_ne _ hab, add_zero]
      rfl
  have hreach : ∀ j : S, ∃ r : S, 0 < d r ∧ Relation.ReflTransGen Gs.HasEdge r j := by
    intro j
    obtain ⟨p, hlen, hhead, hlast, hnodup, hchain⟩ := hSC i j.1 j.2
    match p with
    | [] | [_] => simp at hlen
    | a :: r₀ :: tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a
      rw [List.isChain_cons_cons] at hchain
      rw [List.nodup_cons] at hnodup
      have hr₀_ne : r₀ ≠ i := fun heq ↦ hnodup.1 (heq ▸ by simp)
      let r : S := ⟨r₀, hr₀_ne⟩
      have hdr : 0 < d r := abs_pos.mpr hchain.1
      have hsub_chain : (r₀ :: tl).IsChain G.HasEdge := hchain.2
      have hsub_mem : ∀ x ∈ r₀ :: tl, x ∈ S := fun x hx heq ↦ hnodup.1 (heq ▸ hx)
      have hne_rt : r₀ :: tl ≠ [] := List.cons_ne_nil r₀ tl
      have hhead_rt : (r₀ :: tl).head hne_rt = r₀ := rfl
      have hlast_rt : (r₀ :: tl).getLast hne_rt = j.1 := by
        have hj' : (i :: r₀ :: tl).getLast (List.cons_ne_nil i (r₀ :: tl)) = j.1 := by
          rw [← Option.some_inj, ← List.getLast?_eq_some_getLast, hlast]
        simpa [List.getLast_cons hne_rt] using hj'
      have lift_chain : ∀ (l : List V) (hl : l ≠ []), l.IsChain G.HasEdge →
          ∀ hs : ∀ x ∈ l, x ∈ S,
          Relation.ReflTransGen Gs.HasEdge ⟨l.head hl, hs (l.head hl) (List.head_mem hl)⟩
            ⟨l.getLast hl, hs (l.getLast hl) (List.getLast_mem hl)⟩ := by
        intro l hl hc hs
        induction l with
        | nil => exact absurd rfl hl
        | cons u rest ih =>
          cases rest with
          | nil => exact Relation.ReflTransGen.refl
          | cons w tail =>
            rw [List.isChain_cons_cons] at hc
            have hne' : w :: tail ≠ [] := List.cons_ne_nil w tail
            have ih' := ih hne' hc.2 (fun x hx ↦ hs x (List.mem_cons_of_mem u hx))
            have huw : Gs.HasEdge ⟨u, hs u List.mem_cons_self⟩
                ⟨w, hs w (List.mem_cons_of_mem u List.mem_cons_self)⟩ := hc.1
            simpa [List.getLast_cons hne'] using Relation.ReflTransGen.head huw ih'
      have hpath := lift_chain (r₀ :: tl) hne_rt hsub_chain hsub_mem
      have hstart : (⟨(r₀ :: tl).head hne_rt, hsub_mem _ (List.head_mem hne_rt)⟩ : S) = r :=
        Subtype.ext hhead_rt
      have hend : (⟨(r₀ :: tl).getLast hne_rt, hsub_mem _ (List.getLast_mem hne_rt)⟩ : S) = j :=
        Subtype.ext hlast_rt
      exact ⟨r, hdr, hstart ▸ hend ▸ hpath⟩
  have hpos_det := (Gs.isHurwitzStable_neg_laplacian_add_diagonal hd hreach).2
  rw [← hsub_eq] at hpos_det
  let e : {x // x ∈ Finset.univ.erase i} ≃ S :=
    Equiv.subtypeEquivRight fun x ↦ by simp [S]
  have hminor : G.laplacian.principalMinor (Finset.univ.erase i) =
      (G.laplacian.submatrix (Subtype.val : S → V) Subtype.val).det := by
    rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e]
    rfl
  rwa [hminor]

private lemma principalMinorSum_card_sub_one [Nonempty V] (A : Matrix V V ℝ) :
    A.principalMinorSum (Fintype.card V - 1) = ∑ i : V, A.principalMinor (Finset.univ.erase i) := by
  rw [Matrix.principalMinorSum_def]
  symm
  refine Finset.sum_bij (fun i _ ↦ Finset.univ.erase i)
    (fun i _ ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_erase_of_mem (Finset.mem_univ i)⟩)
    (fun i₁ _ i₂ _ heq ↦ by
      by_contra hne
      have hi₁ : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
      rw [← heq] at hi₁
      exact (Finset.notMem_erase i₁ Finset.univ) hi₁)
    (fun s hs ↦ by
      rcases Finset.mem_powersetCard.mp hs with ⟨_, hcard⟩
      have hcompl : sᶜ.card = 1 := by
        rw [Finset.card_compl, hcard]
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcompl
      refine ⟨i, Finset.mem_univ i, ?_⟩
      have heq : s = (sᶜ)ᶜ := (compl_compl s).symm
      rw [heq, hi]
      ext x
      simp)
    (fun _ _ ↦ rfl)

/-- On a nonempty strongly connected structurally balanced signed digraph with balancing sign vector
`σ`, the `σ`-weighted codimension-one minor vector `leftZeroVec σ` is defined by
`i ↦ σ i * G.laplacian.principalMinor (Finset.univ.erase i)`. -/
@[expose] noncomputable def IsStronglyConnected.leftZeroVec (G : SignedDigraph V) (σ : V → ℝ)
    (i : V) : ℝ :=
  σ i * G.laplacian.principalMinor (Finset.univ.erase i)

/-- Definitional unfolding of `IsStronglyConnected.leftZeroVec`. -/
theorem IsStronglyConnected.leftZeroVec_def (G : SignedDigraph V) (σ : V → ℝ) :
    IsStronglyConnected.leftZeroVec G σ =
      fun i ↦ σ i * G.laplacian.principalMinor (Finset.univ.erase i) := rfl

/-- Coordinate evaluation of `IsStronglyConnected.leftZeroVec`. -/
@[simp, grind =] theorem IsStronglyConnected.leftZeroVec_apply (G : SignedDigraph V) (σ : V → ℝ)
    (i : V) :
    IsStronglyConnected.leftZeroVec G σ i =
      σ i * G.laplacian.principalMinor (Finset.univ.erase i) := rfl

omit [Fintype V] [DecidableEq V] in
private lemma isStronglyConnected_inducedUnsigned_iff (G : SignedDigraph V) :
    G.inducedUnsigned.IsStronglyConnected ↔ G.IsStronglyConnected := by
  have heq : ∀ x y : V, G.inducedUnsigned.HasDirectedPath x y ↔ G.HasDirectedPath x y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ absurd rfl h.ne⟩
    · rw [G.inducedUnsigned.hasDirectedPath_iff_transGen hxy, G.hasDirectedPath_iff_transGen hxy]
      have hrel : G.inducedUnsigned.HasEdge = G.HasEdge := by
        ext u w; exact G.inducedUnsigned_hasEdge_iff u w
      rw [hrel]
  exact forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ heq i j

/-- On a nonempty strongly connected structurally balanced signed digraph with balancing sign vector
`σ`, `IsStronglyConnected.leftZeroVec G σ` is a left zero-eigenvector of `G.laplacian`, satisfies
`0 < (leftZeroVec G σ) ⬝ᵥ σ`, and `G.laplacian.charpoly.rootMultiplicity 0 = 1`. -/
theorem IsStronglyConnected.leftZeroVec_spec [Nonempty V] {G : SignedDigraph V}
    (hSC : G.IsStronglyConnected) {σ : V → ℝ} (hσ : IsSignVector σ)
    (hbal : ∀ i j, σ i * G.adjWeight i j * σ j = |G.adjWeight i j|) :
    IsStronglyConnected.leftZeroVec G σ ᵥ* G.laplacian = 0 ∧
      0 < IsStronglyConnected.leftZeroVec G σ ⬝ᵥ σ ∧
      G.laplacian.charpoly.rootMultiplicity 0 = 1 := by
  let Gbar := G.inducedUnsigned
  have hSC_bar : Gbar.IsStronglyConnected := (isStronglyConnected_inducedUnsigned_iff G).mpr hSC
  have hbar_L : Gbar.laplacian = Matrix.diagonal σ * G.laplacian * Matrix.diagonal σ :=
    (G.inducedUnsigned_laplacian_eq_diagonal_mul_iff hσ).mpr hbal
  have hminor_eq : ∀ s : Finset V, Gbar.laplacian.principalMinor s = G.laplacian.principalMinor s :=
    fun s ↦ by
      refine Matrix.principalMinor_eq_of_diagonal_intertwining s
        (fun i ↦ (hσ.ne_zero i.1).isUnit.isRegular) fun i j ↦ ?_
      have hLD : Gbar.laplacian * Matrix.diagonal σ = Matrix.diagonal σ * G.laplacian := by
        rw [hbar_L, Matrix.mul_assoc, hσ.diagonal_mul_self, Matrix.mul_one]
      have hij := congrFun (congrFun hLD i.1) j.1
      simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using hij
  let etaBar : V → ℝ := fun i ↦ Gbar.laplacian.principalMinor (Finset.univ.erase i)
  have hbar_det : Gbar.laplacian.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary V)),
        G.isNonnegUnsigned_inducedUnsigned.laplacian_mulVec_one⟩
  have hadj_col : ∀ i j : V,
      Gbar.laplacian.adjugate j i = Gbar.laplacian.principalMinor (Finset.univ.erase i) := by
    intro i j
    have hmul : Gbar.laplacian * Gbar.laplacian.adjugate = 0 := by
      rw [Matrix.mul_adjugate, hbar_det, zero_smul]
    have hker : Gbar.laplacian *ᵥ (fun r ↦ Gbar.laplacian.adjugate r i) = 0 := by
      ext r
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hmul r) i
    obtain ⟨c, hc⟩ := (hSC_bar.laplacian_mulVec_eq_zero_iff isSignVector_one
      (fun a b ↦ by simp [Gbar]) _).mp hker
    have hconst : Gbar.laplacian.adjugate j i = Gbar.laplacian.adjugate i i := by
      have hj := congrFun hc j
      have hi := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hj hi
      exact hj.trans hi.symm
    have hdiag_adj : Gbar.laplacian.adjugate i i =
        Gbar.laplacian.principalMinor (Finset.univ.erase i) := by
      rw [Matrix.adjugate_apply, Matrix.principalMinor_def]
      let e : ↥(Finset.univ.erase i) ⊕ Unit ≃ V :=
        { toFun := Sum.elim Subtype.val (fun _ ↦ i)
          invFun := fun x ↦ if hx : x = i then Sum.inr ()
            else Sum.inl ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
          left_inv := by
            rintro (x | ⟨⟩)
            · have hx : x.1 ≠ i := Finset.ne_of_mem_erase x.2
              simp [hx]
            · simp
          right_inv := by
            intro x
            by_cases hx : x = i <;> simp [hx] }
      have hsub : (Gbar.laplacian.updateRow i (Pi.single i 1)).submatrix e e =
          Matrix.fromBlocks (Gbar.laplacian.submatrix Subtype.val Subtype.val)
            (Matrix.of fun (x : ↥(Finset.univ.erase i)) (_ : Unit) ↦ Gbar.laplacian x.1 i)
            (0 : Matrix Unit ↥(Finset.univ.erase i) ℝ) (1 : Matrix Unit Unit ℝ) := by
        ext (a | ⟨⟩) (b | ⟨⟩)
        · have ha : a.1 ≠ i := Finset.ne_of_mem_erase a.2
          rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
          simp [e, Matrix.updateRow_ne ha]
        · have ha : a.1 ≠ i := Finset.ne_of_mem_erase a.2
          rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂]
          simp [e, Matrix.updateRow_ne ha]
        · have hb : b.1 ≠ i := Finset.ne_of_mem_erase b.2
          rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁]
          simp [e, Pi.single_eq_of_ne hb]
        · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
          simp [e]
      rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_one, mul_one]
    exact hconst.trans hdiag_adj
  have hetaBar_vecMul : etaBar ᵥ* Gbar.laplacian = 0 := by
    have hadj_mul : Gbar.laplacian.adjugate * Gbar.laplacian = 0 := by
      rw [Matrix.adjugate_mul, hbar_det, zero_smul]
    let i₀ : V := Classical.arbitrary V
    ext k
    have hk := congrFun (congrFun hadj_mul i₀) k
    rw [Matrix.mul_apply, Matrix.zero_apply] at hk
    simpa [etaBar, Matrix.vecMul, dotProduct, hadj_col _ i₀] using hk
  have heta_vecMul : IsStronglyConnected.leftZeroVec G σ ᵥ* G.laplacian = 0 := by
    have heta_eq : IsStronglyConnected.leftZeroVec G σ = etaBar ᵥ* Matrix.diagonal σ := by
      ext i
      rw [IsStronglyConnected.leftZeroVec_apply, Matrix.vecMul_diagonal, mul_comm]
      simp [etaBar, hminor_eq]
    have hD_inv : Matrix.diagonal σ * Matrix.diagonal σ = 1 := hσ.diagonal_mul_self
    have hDL : Matrix.diagonal σ * G.laplacian = Gbar.laplacian * Matrix.diagonal σ := by
      rw [hbar_L, Matrix.mul_assoc, hD_inv, Matrix.mul_one]
    rw [heta_eq, Matrix.vecMul_vecMul, hDL, ← Matrix.vecMul_vecMul, hetaBar_vecMul,
      Matrix.zero_vecMul]
  have hdot_pos : 0 < IsStronglyConnected.leftZeroVec G σ ⬝ᵥ σ := by
    have hdot_eq : IsStronglyConnected.leftZeroVec G σ ⬝ᵥ σ =
        ∑ i : V, G.laplacian.principalMinor (Finset.univ.erase i) := by
      simp only [dotProduct, IsStronglyConnected.leftZeroVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc σ i * G.laplacian.principalMinor (Finset.univ.erase i) * σ i
        _ = (σ i * σ i) * G.laplacian.principalMinor (Finset.univ.erase i) := by ring
        _ = G.laplacian.principalMinor (Finset.univ.erase i) := by rw [hσ.mul_self i, one_mul]
    rw [hdot_eq]
    exact Finset.sum_pos (fun i _ ↦ hSC.principalMinor_erase_laplacian_pos i) Finset.univ_nonempty
  have hdet0 : G.laplacian.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨σ, fun h0 ↦ hσ.ne_zero (Classical.arbitrary V) (congrFun h0 _),
        laplacian_mulVec_signVector_eq_zero hσ hbal⟩
  have hcoeff0 : G.laplacian.charpoly.coeff 0 = 0 := by
    have hc := G.laplacian.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum
      (k := Fintype.card V) le_rfl
    simpa [Nat.sub_self, hdet0] using hc
  have hcoeff1_ne : G.laplacian.charpoly.coeff 1 ≠ 0 := by
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hc := G.laplacian.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum
      (k := Fintype.card V - 1) (Nat.sub_le _ _)
    have hsub : Fintype.card V - (Fintype.card V - 1) = 1 := by omega
    rw [hsub, principalMinorSum_card_sub_one] at hc
    rw [hc]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    exact (Finset.sum_pos (fun i _ ↦ hSC.principalMinor_erase_laplacian_pos i)
      Finset.univ_nonempty).ne'
  have hp_ne : G.laplacian.charpoly ≠ 0 := fun h0 ↦ hcoeff1_ne (by simp [h0])
  have hroot0 : G.laplacian.charpoly.IsRoot 0 := by
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero]; exact hcoeff0
  have hmult_ge : 1 ≤ G.laplacian.charpoly.rootMultiplicity 0 :=
    (Polynomial.rootMultiplicity_pos hp_ne).mpr hroot0
  have hmult_le : G.laplacian.charpoly.rootMultiplicity 0 ≤ 1 := by
    rw [Polynomial.rootMultiplicity_le_iff hp_ne 0 1, map_zero, sub_zero]
    rintro ⟨q, hq⟩
    have h1 : (0 : ℝ) = G.laplacian.charpoly.coeff 1 := by
      have h1' := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hq
      simpa [Polynomial.coeff_X_pow_mul'] using h1'.symm
    exact hcoeff1_ne h1.symm
  exact ⟨heta_vecMul, hdot_pos, le_antisymm hmult_le hmult_ge⟩

/-- Simple zero eigenvalue for a nonempty strongly connected structurally balanced signed
digraph. -/
theorem IsStronglyConnected.rootMultiplicity_zero_charpoly_eq_one [Nonempty V]
    {G : SignedDigraph V} (hSC : G.IsStronglyConnected) (hbal : G.IsStructurallyBalanced) :
    G.laplacian.charpoly.rootMultiplicity 0 = 1 := by
  obtain ⟨σ, hσ, hsign⟩ := G.isStructurallyBalanced_iff_exists_signVector.mp hbal
  exact (hSC.leftZeroVec_spec hσ hsign).2.2

/-- Every nonzero complex eigenvalue of a strongly connected signed digraph Laplacian has strictly
positive real part. -/
theorem IsStronglyConnected.re_pos_of_aeval_charpoly_eq_zero {G : SignedDigraph V}
    {z : ℂ} (hroot : Polynomial.aeval z G.laplacian.charpoly = 0) (hz : z ≠ 0) : 0 < z.re := by
  obtain ⟨hdom, hdiag⟩ :=
    laplacian_add_diagonal_isRowDiagDominant G (d := fun _ ↦ 0) (fun _ ↦ le_rfl)
  rw [Matrix.diagonal_zero, add_zero] at hdom hdiag
  exact re_pos_of_aeval_charpoly_eq_zero_of_isRowDiagDominant hdom hdiag hroot hz

end StronglyConnectedSpectrum

/-! ### Part 3: Lemma 1 spectral dichotomy for quasi-strongly connected signed digraphs -/

section Lemma1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Result R1 of Lemma 1: `G.laplacian` has a simple zero eigenvalue (algebraic multiplicity `1`)
and every nonzero complex eigenvalue has strictly positive real part. -/
@[expose] def SatisfiesR1 (G : SignedDigraph V) : Prop :=
  G.laplacian.charpoly.rootMultiplicity 0 = 1 ∧
    ∀ z : ℂ, Polynomial.aeval z G.laplacian.charpoly = 0 → z ≠ 0 → 0 < z.re

/-- Definitional unfolding of `SignedDigraph.SatisfiesR1`. -/
theorem satisfiesR1_def (G : SignedDigraph V) :
    G.SatisfiesR1 = (G.laplacian.charpoly.rootMultiplicity 0 = 1 ∧
      ∀ z : ℂ, Polynomial.aeval z G.laplacian.charpoly = 0 → z ≠ 0 → 0 < z.re) := rfl

/-- Characterization of `SignedDigraph.SatisfiesR1`. -/
@[simp, grind =] theorem satisfiesR1_iff (G : SignedDigraph V) :
    G.SatisfiesR1 ↔ G.laplacian.charpoly.rootMultiplicity 0 = 1 ∧
      ∀ z : ℂ, Polynomial.aeval z G.laplacian.charpoly = 0 → z ≠ 0 → 0 < z.re := Iff.rfl

/-- Result R2 of Lemma 1: every complex eigenvalue of `G.laplacian` has strictly positive real
part. -/
@[expose] def SatisfiesR2 (G : SignedDigraph V) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z G.laplacian.charpoly = 0 → 0 < z.re

/-- Definitional unfolding of `SignedDigraph.SatisfiesR2`. -/
theorem satisfiesR2_def (G : SignedDigraph V) :
    G.SatisfiesR2 = (∀ z : ℂ, Polynomial.aeval z G.laplacian.charpoly = 0 → 0 < z.re) := rfl

/-- Characterization of `SignedDigraph.SatisfiesR2`. -/
@[simp, grind =] theorem satisfiesR2_iff (G : SignedDigraph V) :
    G.SatisfiesR2 ↔ ∀ z : ℂ, Polynomial.aeval z G.laplacian.charpoly = 0 → 0 < z.re := Iff.rfl

/-- `G.SatisfiesR2` holds if and only if `-G.laplacian` is Hurwitz stable. -/
theorem satisfiesR2_iff_isHurwitzStable_neg (G : SignedDigraph V) :
    G.SatisfiesR2 ↔ (-G.laplacian).IsHurwitzStable := by
  rw [satisfiesR2_iff, Matrix.isHurwitzStable_iff]
  constructor
  · intro h z hz
    have hneg : Polynomial.aeval (-z) G.laplacian.charpoly = 0 := by
      have hchar1 : Polynomial.aeval z (-G.laplacian).charpoly =
          (Matrix.scalar V z - (-G.laplacian).map (algebraMap ℝ ℂ)).det := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
      have hchar2 : Polynomial.aeval (-z) G.laplacian.charpoly =
          (Matrix.scalar V (-z) - G.laplacian.map (algebraMap ℝ ℂ)).det := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
      have hmat : Matrix.scalar V z - (-G.laplacian).map (algebraMap ℝ ℂ) =
          -(Matrix.scalar V (-z) - G.laplacian.map (algebraMap ℝ ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]; ring
      rw [hchar1, hmat, Matrix.det_neg, mul_eq_zero] at hz
      rw [hchar2]
      exact hz.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hpos := h (-z) hneg
    simpa using hpos
  · intro h z hz
    have hneg : Polynomial.aeval (-z) (-G.laplacian).charpoly = 0 := by
      have hchar1 : Polynomial.aeval z G.laplacian.charpoly =
          (Matrix.scalar V z - G.laplacian.map (algebraMap ℝ ℂ)).det := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
      have hchar2 : Polynomial.aeval (-z) (-G.laplacian).charpoly =
          (Matrix.scalar V (-z) - (-G.laplacian).map (algebraMap ℝ ℂ)).det := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
      have hmat : Matrix.scalar V (-z) - (-G.laplacian).map (algebraMap ℝ ℂ) =
          -(Matrix.scalar V z - G.laplacian.map (algebraMap ℝ ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]; ring
      rw [hchar2, hmat, Matrix.det_neg, hchar1.symm, hz, mul_zero]
    have hlt := h (-z) hneg
    simpa using hlt

/-- Any signed digraph satisfies `0 < z.re` for all nonzero complex eigenvalues of `G.laplacian`. -/
theorem re_pos_of_aeval_charpoly_eq_zero (G : SignedDigraph V) {z : ℂ}
    (hroot : Polynomial.aeval z G.laplacian.charpoly = 0) (hz : z ≠ 0) : 0 < z.re :=
  IsStronglyConnected.re_pos_of_aeval_charpoly_eq_zero hroot hz

/-- `SatisfiesR1` implies `G.laplacian.det = 0`, whereas `SatisfiesR2` implies
`G.laplacian.det ≠ 0`. Hence `SatisfiesR1` and `SatisfiesR2` are mutually exclusive. -/
theorem SatisfiesR1.det_eq_zero {G : SignedDigraph V} (hR1 : G.SatisfiesR1) :
    G.laplacian.det = 0 := by
  have hroot : G.laplacian.charpoly.IsRoot 0 := by
    rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero, hR1.1]
    exact Nat.zero_lt_one
  have hc := G.laplacian.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum
    (k := Fintype.card V) le_rfl
  rw [Nat.sub_self, Matrix.principalMinorSum_card] at hc
  rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, hc, mul_eq_zero] at hroot
  exact hroot.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- `SatisfiesR2` implies `G.laplacian.det ≠ 0` and `0 < G.laplacian.det`. -/
theorem SatisfiesR2.det_pos {G : SignedDigraph V} (hR2 : G.SatisfiesR2) : 0 < G.laplacian.det := by
  have hH := (satisfiesR2_iff_isHurwitzStable_neg G).mp hR2
  have hmul := hH.neg_one_pow_mul_det_pos
  rw [Matrix.det_neg, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hmul
  exact hmul

/-- `SatisfiesR1` and `SatisfiesR2` cannot both hold on the same signed digraph. -/
theorem not_satisfiesR1_and_satisfiesR2 (G : SignedDigraph V) :
    ¬ (G.SatisfiesR1 ∧ G.SatisfiesR2) := fun ⟨h1, h2⟩ ↦ h2.det_pos.ne' h1.det_eq_zero

/-- Under `IsQuasiStronglyConnected`, `C1 ∨ C2` implies `SatisfiesR1`, and `C3` implies
`SatisfiesR2`. -/
theorem lemma1_of_C12_and_C3 {G : SignedDigraph V} (hQSC : G.IsQuasiStronglyConnected) :
    ((G.SatisfiesC1 ∨ G.SatisfiesC2) → G.SatisfiesR1) ∧ (G.SatisfiesC3 → G.SatisfiesR2) := by
  obtain ⟨m, hm, e, hsplit⟩ := exists_reindex_isStandardRootedSplit G
  let G' := G.reindex e
  have hQSC' : G'.IsQuasiStronglyConnected := (G.isQuasiStronglyConnected_reindex_iff e).mpr hQSC
  have h1_le_m : 1 ≤ m := one_le_of_isQuasiStronglyConnected_of_isStandardRootedSplit hQSC' hsplit
  have : Nonempty (Fin m) := ⟨⟨0, h1_le_m⟩⟩
  let Lr := (G'.rootedSubgraph m hm).laplacian
  let LnrB := (G'.nonRootedSubgraph m hm).laplacian + G'.inDegreeFromRootsDiag m hm
  have hchar : G.laplacian.charpoly = Lr.charpoly * LnrB.charpoly := by
    have h1 : G.laplacian.charpoly = G'.laplacian.charpoly := by
      have hre : G'.laplacian = Matrix.reindex e.symm e.symm G.laplacian := by
        rw [G.laplacian_reindex e]; rfl
      rw [hre, Matrix.charpoly_reindex]
    have h2 : (G'.laplacian.submatrix (finSplitEquiv m hm) (finSplitEquiv m hm)).charpoly =
        G'.laplacian.charpoly := by
      have hre : G'.laplacian.submatrix (finSplitEquiv m hm) (finSplitEquiv m hm) =
          Matrix.reindex (finSplitEquiv m hm).symm (finSplitEquiv m hm).symm G'.laplacian := rfl
      rw [hre, Matrix.charpoly_reindex]
    rw [h1, ← h2, laplacian_submatrix_finSplitEquiv hsplit, Matrix.charpoly_fromBlocks_zero₁₂]
  have hLnrB_H : (-LnrB).IsHurwitzStable :=
    (isHurwitzStable_neg_laplacianNr_add_inDegreeFromRoots hQSC' hsplit).1
  have hLnrB_not_root0 : ¬ LnrB.charpoly.IsRoot 0 := by
    intro hroot0
    have haev : Polynomial.aeval (0 : ℂ) LnrB.charpoly = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
      have := hroot0.eq_zero
      simpa [Polynomial.coeff_zero_eq_eval_zero] using congrArg (algebraMap ℝ ℂ) this
    have hneg0 : Polynomial.aeval (0 : ℂ) (-LnrB).charpoly = 0 := by
      have hchar1 : Polynomial.aeval (0 : ℂ) LnrB.charpoly =
          (Matrix.scalar (Fin (Fintype.card V - m)) 0 - LnrB.map (algebraMap ℝ ℂ)).det := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
      have hchar2 : Polynomial.aeval (0 : ℂ) (-LnrB).charpoly =
          (Matrix.scalar (Fin (Fintype.card V - m)) 0 - (-LnrB).map (algebraMap ℝ ℂ)).det := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
      have hmat : Matrix.scalar (Fin (Fintype.card V - m)) (0 : ℂ) -
            (-LnrB).map (algebraMap ℝ ℂ) =
          -(Matrix.scalar (Fin (Fintype.card V - m)) 0 - LnrB.map (algebraMap ℝ ℂ)) := by
        ext i j; simp
      rw [hchar2, hmat, Matrix.det_neg, hchar1.symm, haev, mul_zero]
    have hlt := Matrix.isHurwitzStable_iff.mp hLnrB_H 0 hneg0
    simp at hlt
  have hSC_r : (G'.rootedSubgraph m hm).IsStronglyConnected :=
    isStronglyConnected_rootedSubgraph hsplit
  have hC12_equiv : (G.SatisfiesC1 ∨ G.SatisfiesC2) ↔ (G'.SatisfiesC1 ∨ G'.SatisfiesC2) := by
    rw [satisfiesC1_or_satisfiesC2_iff_induce_rootedSet,
      satisfiesC1_or_satisfiesC2_iff_induce_rootedSet]
    let eR : G'.rootedSet ≃ G.rootedSet :=
      { toFun := fun x ↦ ⟨e x.1, (G.isRootedNode_reindex_iff e x.1).mp x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          rw [mem_rootedSet_iff, G.isRootedNode_reindex_iff e (e.symm y.1)]
          simp only [Equiv.apply_symm_apply]
          exact y.2⟩
        left_inv := fun x ↦ by ext; simp
        right_inv := fun y ↦ by ext; simp }
    have hre : G'.induce G'.rootedSet = (G.induce G.rootedSet).reindex eR := by ext a b; rfl
    rw [hre, isStructurallyBalanced_reindex_iff]
  constructor
  · intro hC12
    have hbal : (G'.rootedSubgraph m hm).IsStructurallyBalanced :=
      (satisfiesC1_or_satisfiesC2_iff_isStructurallyBalanced_rootedSubgraph hsplit).mp
        (hC12_equiv.mp hC12)
    have hmult_r : Lr.charpoly.rootMultiplicity 0 = 1 :=
      hSC_r.rootMultiplicity_zero_charpoly_eq_one hbal
    have hmult_nr : LnrB.charpoly.rootMultiplicity 0 = 0 :=
      Polynomial.rootMultiplicity_eq_zero hLnrB_not_root0
    have hmul_ne : Lr.charpoly * LnrB.charpoly ≠ 0 :=
      mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero
    refine ⟨?_, fun z hz hzne ↦ G.re_pos_of_aeval_charpoly_eq_zero hz hzne⟩
    rw [hchar, Polynomial.rootMultiplicity_mul hmul_ne, hmult_r, hmult_nr, add_zero]
  · intro hC3
    have hunbal : (G'.rootedSubgraph m hm).IsStructurallyUnbalanced := by
      rw [← satisfiesC3_iff_isStructurallyUnbalanced_rootedSubgraph hsplit,
        satisfiesC3_iff_not_satisfiesC1_or_satisfiesC2]
      rw [satisfiesC3_iff_not_satisfiesC1_or_satisfiesC2] at hC3
      exact fun h ↦ hC3 (hC12_equiv.mpr h)
    have hLr_H : (-Lr).IsHurwitzStable :=
      (hSC_r.isHurwitzStable_neg_laplacian_of_unbalanced hunbal).1
    rw [satisfiesR2_iff_isHurwitzStable_neg, Matrix.isHurwitzStable_iff]
    intro z hz
    have hneg_char : (-G.laplacian).charpoly = (-Lr).charpoly * (-LnrB).charpoly := by
      have h1 : (-G.laplacian).charpoly = (-G'.laplacian).charpoly := by
        have hre : -G'.laplacian = Matrix.reindex e.symm e.symm (-G.laplacian) := by
          rw [G.laplacian_reindex e]; ext i j; simp
        rw [hre, Matrix.charpoly_reindex]
      have h2 : ((-G'.laplacian).submatrix (finSplitEquiv m hm)
            (finSplitEquiv m hm)).charpoly = (-G'.laplacian).charpoly := by
        have hre : (-G'.laplacian).submatrix (finSplitEquiv m hm) (finSplitEquiv m hm) =
            Matrix.reindex (finSplitEquiv m hm).symm (finSplitEquiv m hm).symm
              (-G'.laplacian) := rfl
        rw [hre, Matrix.charpoly_reindex]
      have hsub_neg : (-G'.laplacian).submatrix (finSplitEquiv m hm) (finSplitEquiv m hm) =
          Matrix.fromBlocks (-Lr) 0 (-(-G'.adjRnr m hm)) (-LnrB) := by
        have hsplitL : G'.laplacian.submatrix (finSplitEquiv m hm) (finSplitEquiv m hm) =
            Matrix.fromBlocks Lr 0 (-G'.adjRnr m hm) LnrB :=
          laplacian_submatrix_finSplitEquiv hsplit
        have hneg_sub : (-G'.laplacian).submatrix (finSplitEquiv m hm) (finSplitEquiv m hm) =
            -(G'.laplacian.submatrix (finSplitEquiv m hm) (finSplitEquiv m hm)) := rfl
        rw [hneg_sub, hsplitL, Matrix.fromBlocks_neg, neg_zero]
      rw [h1, ← h2, hsub_neg, Matrix.charpoly_fromBlocks_zero₁₂]
    rw [hneg_char, map_mul, mul_eq_zero] at hz
    exact hz.elim (Matrix.isHurwitzStable_iff.mp hLr_H z) (Matrix.isHurwitzStable_iff.mp hLnrB_H z)

/-- **Lemma 1 (dichotomy)**: on a quasi-strongly connected signed digraph, `G.laplacian` satisfies
either `SatisfiesR1` or `SatisfiesR2`, and never both. -/
theorem lemma1_dichotomy {G : SignedDigraph V} (hQSC : G.IsQuasiStronglyConnected) :
    (G.SatisfiesR1 ∨ G.SatisfiesR2) ∧ ¬ (G.SatisfiesR1 ∧ G.SatisfiesR2) := by
  refine ⟨?_, not_satisfiesR1_and_satisfiesR2 G⟩
  rcases G.satisfiesC1_or_satisfiesC2_or_satisfiesC3 with h1 | h2 | h3
  · exact Or.inl ((lemma1_of_C12_and_C3 hQSC).1 (Or.inl h1))
  · exact Or.inl ((lemma1_of_C12_and_C3 hQSC).1 (Or.inr h2))
  · exact Or.inr ((lemma1_of_C12_and_C3 hQSC).2 h3)

/-- **Lemma 1 (`R1` equivalence)**: on a quasi-strongly connected signed digraph, `G.SatisfiesR1`
holds if and only if `G.SatisfiesC1 ∨ G.SatisfiesC2`. -/
theorem lemma1_satisfiesR1_iff {G : SignedDigraph V} (hQSC : G.IsQuasiStronglyConnected) :
    G.SatisfiesR1 ↔ G.SatisfiesC1 ∨ G.SatisfiesC2 := by
  refine ⟨fun hR1 ↦ ?_, (lemma1_of_C12_and_C3 hQSC).1⟩
  by_contra hnot
  have hC3 : G.SatisfiesC3 := G.satisfiesC3_iff_not_satisfiesC1_or_satisfiesC2.mpr hnot
  exact not_satisfiesR1_and_satisfiesR2 G ⟨hR1, (lemma1_of_C12_and_C3 hQSC).2 hC3⟩

/-- **Lemma 1 (`R2` equivalence)**: on a quasi-strongly connected signed digraph, `G.SatisfiesR2`
holds if and only if `G.SatisfiesC3`. -/
theorem lemma1_satisfiesR2_iff {G : SignedDigraph V} (hQSC : G.IsQuasiStronglyConnected) :
    G.SatisfiesR2 ↔ G.SatisfiesC3 := by
  refine ⟨fun hR2 ↦ ?_, (lemma1_of_C12_and_C3 hQSC).2⟩
  by_contra hC3
  have h12 : G.SatisfiesC1 ∨ G.SatisfiesC2 := by
    rwa [G.satisfiesC3_iff_not_satisfiesC1_or_satisfiesC2, not_not] at hC3
  exact not_satisfiesR1_and_satisfiesR2 G ⟨(lemma1_of_C12_and_C3 hQSC).1 h12, hR2⟩

/-- On a quasi-strongly connected signed digraph, `G.SatisfiesR1` (and hence `C1 ∨ C2`) is
equivalent to `G.laplacian.det = 0`. -/
theorem lemma1_satisfiesR1_iff_det_eq_zero {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) :
    G.SatisfiesR1 ↔ G.laplacian.det = 0 := by
  refine ⟨SatisfiesR1.det_eq_zero, fun hdet ↦ ?_⟩
  rcases (lemma1_dichotomy hQSC).1 with hR1 | hR2
  · exact hR1
  · exact absurd hdet hR2.det_pos.ne'

/-- On a quasi-strongly connected signed digraph, `G.SatisfiesR2` (and hence `C3`) is equivalent to
`G.laplacian.det ≠ 0`. -/
theorem lemma1_satisfiesR2_iff_det_ne_zero {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) :
    G.SatisfiesR2 ↔ G.laplacian.det ≠ 0 := by
  refine ⟨fun hR2 ↦ hR2.det_pos.ne', fun hdet ↦ ?_⟩
  rcases (lemma1_dichotomy hQSC).1 with hR1 | hR2
  · exact absurd hR1.det_eq_zero hdet
  · exact hR2

/-- Under quasi-strong connectivity, `C1 ∨ C2 ↔ G.laplacian.det = 0` and
`C3 ↔ G.laplacian.det ≠ 0`. -/
theorem isQuasiStronglyConnected_det_eq_zero_iff {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) :
    ((G.SatisfiesC1 ∨ G.SatisfiesC2) ↔ G.laplacian.det = 0) ∧
      (G.SatisfiesC3 ↔ G.laplacian.det ≠ 0) :=
  ⟨(lemma1_satisfiesR1_iff hQSC).symm.trans (lemma1_satisfiesR1_iff_det_eq_zero hQSC),
   (lemma1_satisfiesR2_iff hQSC).symm.trans (lemma1_satisfiesR2_iff_det_ne_zero hQSC)⟩

end Lemma1

end SignedDigraph

end Papers.arxiv_2105_02402


