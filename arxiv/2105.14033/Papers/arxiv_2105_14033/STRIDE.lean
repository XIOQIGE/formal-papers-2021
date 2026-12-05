module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Yang, Ling Liang, Luca Carlone,
   Kim-Chuan Toh, "An inexact projected gradient method with rounding and lifting by nonlinear
   programming for solving rank-one semidefinite relaxation of polynomial optimization",
   arXiv:2105.14033, https://arxiv.org/abs/2105.14033, DOI:
   https://doi.org/10.1007/s10107-022-01912-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14033.IPGM
public import Papers.arxiv_2105_14033.Initialization
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Spectrum

/-!
# STRIDE: Accelerating Inexact Projected Gradient Method by Nonlinear Programming

This module formalizes the STRIDE algorithm and its global convergence theory from Yang, Liang,
Carlone, and Toh (*STRIDE*, `arXiv:2105.14033`) over `Matrix.SymmFrobenius n` and
`ProperCone.psdCone n`:

1. **Rounding, local search, and rank-one lifting**:
   - Spectral eigenvector ordering `strideLeadingEigenvector` and spectral rounding
     `strideSpectralRound` extracting $r$ hypotheses from the leading eigenvectors of a symmetric
     matrix ordered by nonincreasing eigenvalues.
   - Best-hypothesis selection `strideBestHyp` minimizing a polynomial objective $p$ over $r$
     local-search candidates (`strideBestHyp_mem_range`, `strideBestHyp_le`,
     `strideBestHyp_eq_inf'`).
   - Rank-one lifting `strideLift` and the composed acceleration map `strideAccelCand`, always
     producing a positive-semidefinite matrix of rank at most $1$
     (`strideAccelCand_mem_psdCone`, `rank_toMatrix_strideAccelCand_le_one`).
2. **Safeguarded acceptance policy and STRIDE trajectories**:
   - The acceptance predicate `StrideAccepts` enforcing primal SDP feasibility and strict cost
     decrease by at least $\varepsilon_{\mathrm{tol}}$ below both the projected iterate and all
     previously accepted vertices, together with its exact `min`/`inf'` equivalence
     `strideAccepts_iff_lt_min` for nonempty vertex sets.
   - Initial vertex set `strideInitVerts`, recursive vertex history `strideVerts`, cumulative
     vertex set `strideAllVerts`, acceptance index set `strideAcceptIndices`, and full trajectory
     predicate `IsStrideSeq`.
3. **Global convergence analysis**:
   - Primal feasibility invariant (`strideVerts_subset_primalFeasible`,
     `strideAllVerts_subset_primalFeasible`) and strict cost-descent invariant
     (`strideVerts_strict_descent_of_mem`, `strideVerts_strict_descent_of_init_feasible`).
   - Vertex-set stabilization and finiteness (`strideVerts_eventually_eq`, `strideAllVerts_finite`,
     `strideAcceptIndices_finite`, `strideVerts_card_le_of_init_feasible`) under any primal
     objective lower bound, handling both feasible and infeasible initial iterates.
   - Reduction to a tail iPGM sequence (`exists_tail_isIpgmSeq_of_isStrideSeq`).
   - Global convergence and non-asymptotic rates (`thm_ipgmnlp`, `thm_ipgmnlp_sqrt_stepsize`,
     `thm_ipgmnlp_linear_stepsize_O_inv_k`, `thm_ipgmnlp_sqrt_stepsize_exact_O_inv_k`).
4. **Active `Fin 2` non-vacuity witnesses**:
   - `finTwo_stride_with_acceptance_witness`: feasible suboptimal start with a genuine accepted
     rank-one acceleration step, vertex set of cardinality $2$, and convergence to the optimum.
   - `finTwo_stride_empty_init_witness`: infeasible start (`strideInitVerts = ∅`) with a genuine
     accepted rank-one acceleration step and convergence to the optimum.

All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_14033.strideLeadingEigenvector`,
  `Papers.arxiv_2105_14033.strideSpectralRound`,
  `Papers.arxiv_2105_14033.strideBestHyp`,
  `Papers.arxiv_2105_14033.strideLift`,
  `Papers.arxiv_2105_14033.strideAccelCand`,
  `Papers.arxiv_2105_14033.strideAccelCand_mem_psdCone`,
  `Papers.arxiv_2105_14033.rank_toMatrix_strideAccelCand_le_one`.
- `Papers.arxiv_2105_14033.StrideAccepts`,
  `Papers.arxiv_2105_14033.strideAccepts_iff_lt_min`,
  `Papers.arxiv_2105_14033.strideInitVerts`,
  `Papers.arxiv_2105_14033.strideVerts`,
  `Papers.arxiv_2105_14033.strideAllVerts`,
  `Papers.arxiv_2105_14033.strideAcceptIndices`,
  `Papers.arxiv_2105_14033.IsStrideSeq`.
- `Papers.arxiv_2105_14033.strideVerts_subset_primalFeasible`,
  `Papers.arxiv_2105_14033.strideVerts_strict_descent_of_mem`,
  `Papers.arxiv_2105_14033.strideVerts_strict_descent_of_init_feasible`,
  `Papers.arxiv_2105_14033.strideAllVerts_finite`,
  `Papers.arxiv_2105_14033.strideAcceptIndices_finite`,
  `Papers.arxiv_2105_14033.exists_tail_isIpgmSeq_of_isStrideSeq`.
- `Papers.arxiv_2105_14033.thm_ipgmnlp`,
  `Papers.arxiv_2105_14033.thm_ipgmnlp_sqrt_stepsize`,
  `Papers.arxiv_2105_14033.thm_ipgmnlp_linear_stepsize_O_inv_k`,
  `Papers.arxiv_2105_14033.thm_ipgmnlp_sqrt_stepsize_exact_O_inv_k`.
- `Papers.arxiv_2105_14033.finTwo_stride_with_acceptance_witness`,
  `Papers.arxiv_2105_14033.finTwo_stride_empty_init_witness`.

## Source correspondence

- `nlpacceleration.tex`:
  - `\label{item:rounding}`–`\label{item:lifting}`: `strideLeadingEigenvector`,
    `strideSpectralRound`, `strideBestHyp`, `strideLift`, `strideAccelCand`,
    `strideAccelCand_mem_psdCone`, `rank_toMatrix_strideAccelCand_le_one`.
  - `\label{thm-ipgmnlp}` and its proof: `strideVerts_subset_primalFeasible`,
    `strideVerts_strict_descent_of_init_feasible`, `strideAllVerts_finite`,
    `strideAcceptIndices_finite`, `exists_tail_isIpgmSeq_of_isStrideSeq`, `thm_ipgmnlp`,
    `thm_ipgmnlp_sqrt_stepsize`, `thm_ipgmnlp_linear_stepsize_O_inv_k`,
    `thm_ipgmnlp_sqrt_stepsize_exact_O_inv_k`.
- `alg-stride.tex`:
  - `\label{alg-iPGMnlp}`, `\label{eq:accept-reject}`: `StrideAccepts`,
    `strideAccepts_iff_lt_min`, `strideInitVerts`, `strideVerts`, `strideAllVerts`,
    `strideAcceptIndices`, `IsStrideSeq`.

## Formalization notes

In `nlpacceleration.tex`, the proof invokes `\label{thm-iPGM}` to claim
$O(1 / k)$ convergence for all residuals under $\sigma_k \ge O(\sqrt{k})$. As recorded in
`Papers/arxiv_2105_14033/IPGM.lean`, objective convergence holds unconditionally (`thm_ipgmnlp`),
while under $\sigma_k \ge c \sqrt{k}$ the general inexact dual residual decays at $O(k^{-3/4})$
(`thm_ipgmnlp_sqrt_stepsize`) and the combined $O(1 / k)$ rate holds under linear growth
$\sigma_k \ge c k$ (`thm_ipgmnlp_linear_stepsize_O_inv_k`) or exact projections $\varepsilon_k = 0$
(`thm_ipgmnlp_sqrt_stepsize_exact_O_inv_k`).
-/

public section

namespace Papers.arxiv_2105_14033

open Filter Topology

/-! ### Rounding, local search, and rank-one lifting -/

section SpectralRounding

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Orthonormal eigenvectors of a symmetric matrix `X : Matrix.SymmFrobenius n` indexed in
nonincreasing order of their eigenvalues. -/
noncomputable def strideLeadingEigenvector (X : Matrix.SymmFrobenius n) :
    Fin (Fintype.card n) → EuclideanSpace ℝ n :=
  fun i ↦
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_toMatrix).eigenvectorBasis
      finrank_euclideanSpace i

/-- Orthonormality of `strideLeadingEigenvector X`. -/
theorem strideLeadingEigenvector_orthonormal (X : Matrix.SymmFrobenius n) :
    Orthonormal ℝ (strideLeadingEigenvector X) := by
  exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_toMatrix).eigenvectorBasis
    finrank_euclideanSpace).orthonormal

/-- Spectral decomposition of `X` along `strideLeadingEigenvector X` with nonincreasing eigenvalues
$\lambda_1 \ge \dots \ge \lambda_n$. -/
theorem exists_antitone_eigenvalues_strideLeadingEigenvector (X : Matrix.SymmFrobenius n) :
    ∃ lam : Fin (Fintype.card n) → ℝ,
      Antitone lam ∧
      (∀ i, X.toMatrix.mulVec (strideLeadingEigenvector X i).ofLp =
        lam i • (strideLeadingEigenvector X i).ofLp) ∧
      X = ∑ i, lam i • Matrix.SymmFrobenius.outerSelf (strideLeadingEigenvector X i) := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_toMatrix
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let lam := hT.eigenvalues finrank_euclideanSpace
  have hv : ∀ i, strideLeadingEigenvector X i = b i := fun _ ↦ rfl
  refine ⟨lam, hT.eigenvalues_antitone finrank_euclideanSpace, fun i ↦ ?_, ?_⟩
  · have hmul := hT.apply_eigenvectorBasis finrank_euclideanSpace i
    have hmul' := congrArg WithLp.ofLp hmul
    simpa only [hv, Matrix.toLpLin_apply, RCLike.ofReal_real_eq_id, id_eq,
      WithLp.ofLp_smul] using hmul'
  · refine Matrix.SymmFrobenius.toMatrix_injective ?_
    have hlin : ∀ u : EuclideanSpace ℝ n,
        X.toMatrix.mulVec u.ofLp =
          (∑ i, lam i • Matrix.SymmFrobenius.outerSelf (b i)).toMatrix.mulVec u.ofLp := by
      intro u
      have hu : u = ∑ i, inner ℝ (b i) u • b i := (b.sum_repr' u).symm
      have hX : Matrix.toEuclideanLin X.toMatrix u = ∑ i, (lam i * inner ℝ (b i) u) • b i := by
        conv_lhs => rw [hu]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hT.apply_eigenvectorBasis finrank_euclideanSpace i, smul_smul, mul_comm]
        rfl
      have hsum :
          (∑ i, lam i • Matrix.SymmFrobenius.outerSelf (b i)).toMatrix.mulVec u.ofLp =
            (∑ i, (lam i * inner ℝ (b i) u) • b i).ofLp := by
        rw [map_sum, Matrix.sum_mulVec]
        ext j
        have hrhs : (∑ i, (lam i * inner ℝ (b i) u) • b i).ofLp j =
            ∑ i, lam i * inner ℝ (b i) u * (b i).ofLp j := by
          simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
        rw [hrhs]
        simp only [Finset.sum_apply, map_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
          Matrix.SymmFrobenius.toMatrix_outerSelf, Matrix.mulVec, dotProduct,
          Matrix.vecMulVec_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdot : ∑ k : n, (b i).ofLp j * (b i).ofLp k * u.ofLp k =
            (b i).ofLp j * inner ℝ (b i) u := by
          rw [PiLp.inner_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial]
          ring
        rw [hdot]
        ring
      have hXof : X.toMatrix.mulVec u.ofLp = (∑ i, (lam i * inner ℝ (b i) u) • b i).ofLp := by
        simpa only [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hX
      rw [hXof, hsum]
    ext i j
    have heq := congrFun (hlin (WithLp.toLp 2 (Pi.single j (1 : ℝ)))) i
    simpa only [WithLp.ofLp_toLp, Matrix.mulVec_single_one, Matrix.col_apply, hv] using heq

/-- Spectral rounding extracting `r` hypotheses from the leading `r` eigenvectors of a symmetric
matrix via a vector rounding map `roundVec`. -/
noncomputable def strideSpectralRound {E : Type*} (r : ℕ) (hr : r ≤ Fintype.card n)
    (roundVec : EuclideanSpace ℝ n → E) (X : Matrix.SymmFrobenius n) : Fin r → E :=
  fun i ↦ roundVec (strideLeadingEigenvector X (Fin.castLE hr i))

/-- Definitional equality for `strideSpectralRound`. -/
lemma strideSpectralRound_def {E : Type*} (r : ℕ) (hr : r ≤ Fintype.card n)
    (roundVec : EuclideanSpace ℝ n → E) :
    strideSpectralRound (n := n) r hr roundVec =
      fun X i ↦ roundVec (strideLeadingEigenvector X (Fin.castLE hr i)) := by rfl

/-- Evaluation lemma for `strideSpectralRound`. -/
@[simp] lemma strideSpectralRound_apply {E : Type*} (r : ℕ) (hr : r ≤ Fintype.card n)
    (roundVec : EuclideanSpace ℝ n → E) (X : Matrix.SymmFrobenius n) (i : Fin r) :
    strideSpectralRound r hr roundVec X i =
      roundVec (strideLeadingEigenvector X (Fin.castLE hr i)) := by rfl

end SpectralRounding

section BestHypAndLift

/-- Best-hypothesis selection choosing a minimizer of the objective `p` among `r` candidates. -/
noncomputable def strideBestHyp {E : Type*} (r : ℕ) [NeZero r] (p : E → ℝ) (cand : Fin r → E) :
    E :=
  cand (Finset.exists_min_image Finset.univ (fun i : Fin r ↦ p (cand i))
    Finset.univ_nonempty).choose

/-- Definitional equality for `strideBestHyp`. -/
lemma strideBestHyp_def {E : Type*} (r : ℕ) [NeZero r] (p : E → ℝ) :
    strideBestHyp r p = fun cand ↦
      cand (Finset.exists_min_image Finset.univ (fun i : Fin r ↦ p (cand i))
        Finset.univ_nonempty).choose := by rfl

/-- `strideBestHyp r p cand` is one of the candidate hypotheses `cand i`. -/
theorem strideBestHyp_mem_range {E : Type*} (r : ℕ) [NeZero r] (p : E → ℝ) (cand : Fin r → E) :
    strideBestHyp r p cand ∈ Set.range cand :=
  ⟨_, rfl⟩

/-- `strideBestHyp r p cand` attains the minimum objective value `p` over all `r` candidates. -/
theorem strideBestHyp_le {E : Type*} (r : ℕ) [NeZero r] (p : E → ℝ) (cand : Fin r → E)
    (i : Fin r) :
    p (strideBestHyp r p cand) ≤ p (cand i) :=
  (Finset.exists_min_image Finset.univ (fun j : Fin r ↦ p (cand j))
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- The objective value of `strideBestHyp r p cand` equals the minimum of `p ∘ cand` over
`Finset.univ`. -/
theorem strideBestHyp_eq_inf' {E : Type*} (r : ℕ) [NeZero r] (p : E → ℝ) (cand : Fin r → E) :
    p (strideBestHyp r p cand) =
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin r ↦ p (cand i)) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    exact fun i _ ↦ strideBestHyp_le r p cand i
  · obtain ⟨i, hi⟩ := strideBestHyp_mem_range r p cand
    rw [← hi]
    exact Finset.inf'_le (fun j : Fin r ↦ p (cand j)) (Finset.mem_univ i)

/-- Rank-one lifting of a polynomial-optimization candidate `x` via a monomial lifting map `v`. -/
noncomputable def strideLift {n E : Type*} (v : E → EuclideanSpace ℝ n) (x : E) :
    Matrix.SymmFrobenius n :=
  rankOneLiftInit v x

/-- Definitional equality for `strideLift`. -/
lemma strideLift_def {n E : Type*} (v : E → EuclideanSpace ℝ n) :
    strideLift v = fun x ↦ Matrix.SymmFrobenius.outerSelf (v x) := by
  funext x
  exact rankOneLiftInit_apply v x

/-- Evaluation lemma for `strideLift`. -/
@[simp] lemma strideLift_apply {n E : Type*} (v : E → EuclideanSpace ℝ n) (x : E) :
    strideLift v x = Matrix.SymmFrobenius.outerSelf (v x) :=
  rankOneLiftInit_apply v x

/-- Compatibility of `strideLift` with `rankOneLiftInit`. -/
lemma strideLift_eq_rankOneLiftInit {n E : Type*} (v : E → EuclideanSpace ℝ n) (x : E) :
    strideLift v x = rankOneLiftInit v x := by rfl

/-- Every rank-one lifted matrix `strideLift v x` belongs to `ProperCone.psdCone n`. -/
theorem strideLift_mem_psdCone {n E : Type*} [Fintype n] (v : E → EuclideanSpace ℝ n) (x : E) :
    strideLift v x ∈ ProperCone.psdCone n :=
  rankOneLiftInit_mem_psdCone v x

/-- Every rank-one lifted matrix `strideLift v x` has matrix rank at most `1`. -/
theorem rank_toMatrix_strideLift_le_one {n E : Type*} [Fintype n]
    (v : E → EuclideanSpace ℝ n) (x : E) :
    (strideLift v x).toMatrix.rank ≤ 1 := by
  rw [strideLift_apply, Matrix.SymmFrobenius.toMatrix_outerSelf]
  exact Matrix.rank_vecMulVec_le (v x).ofLp (v x).ofLp

/-- Composed acceleration candidate: round a symmetric matrix to `r` hypotheses, refine each by a
local-search map `nlp`, choose the best hypothesis for `p`, and apply the rank-one lift `v`. -/
noncomputable def strideAccelCand {n E : Type*} (r : ℕ) [NeZero r]
    (round : Matrix.SymmFrobenius n → Fin r → E) (nlp : E → E) (p : E → ℝ)
    (v : E → EuclideanSpace ℝ n) (XBar : Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius n :=
  strideLift v (strideBestHyp r p (fun i ↦ nlp (round XBar i)))

/-- Definitional equality for `strideAccelCand`. -/
lemma strideAccelCand_def {n E : Type*} (r : ℕ) [NeZero r]
    (round : Matrix.SymmFrobenius n → Fin r → E) (nlp : E → E) (p : E → ℝ)
    (v : E → EuclideanSpace ℝ n) :
    strideAccelCand r round nlp p v =
      fun XBar ↦ strideLift v (strideBestHyp r p (fun i ↦ nlp (round XBar i))) := by rfl

/-- Evaluation lemma for `strideAccelCand`. -/
@[simp] lemma strideAccelCand_apply {n E : Type*} (r : ℕ) [NeZero r]
    (round : Matrix.SymmFrobenius n → Fin r → E) (nlp : E → E) (p : E → ℝ)
    (v : E → EuclideanSpace ℝ n) (XBar : Matrix.SymmFrobenius n) :
    strideAccelCand r round nlp p v XBar =
      Matrix.SymmFrobenius.outerSelf (v (strideBestHyp r p (fun i ↦ nlp (round XBar i)))) := by
  rw [strideAccelCand, strideLift_apply]

/-- Every accelerated candidate `strideAccelCand` belongs to `ProperCone.psdCone n`. -/
theorem strideAccelCand_mem_psdCone {n E : Type*} [Fintype n] (r : ℕ) [NeZero r]
    (round : Matrix.SymmFrobenius n → Fin r → E) (nlp : E → E) (p : E → ℝ)
    (v : E → EuclideanSpace ℝ n) (XBar : Matrix.SymmFrobenius n) :
    strideAccelCand r round nlp p v XBar ∈ ProperCone.psdCone n :=
  strideLift_mem_psdCone v _

/-- Every accelerated candidate `strideAccelCand` has matrix rank at most `1`. -/
theorem rank_toMatrix_strideAccelCand_le_one {n E : Type*} [Fintype n] (r : ℕ) [NeZero r]
    (round : Matrix.SymmFrobenius n → Fin r → E) (nlp : E → E) (p : E → ℝ)
    (v : E → EuclideanSpace ℝ n) (XBar : Matrix.SymmFrobenius n) :
    (strideAccelCand r round nlp p v XBar).toMatrix.rank ≤ 1 :=
  rank_toMatrix_strideLift_le_one v _

end BestHypAndLift

/-! ### Safeguarded acceptance policy and vertex-set recursion -/

section StridePolicy

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Safeguarded acceptance policy for a lifted candidate `XHat` against projected iterate `XBar`
and previously accepted vertex set `V` with strict-decrease tolerance `εTol`. -/
def StrideAccepts (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (C : Matrix.SymmFrobenius n)
    (εTol : ℝ) (V : Finset (Matrix.SymmFrobenius n))
    (XBar XHat : Matrix.SymmFrobenius n) : Prop :=
  XHat ∈ (ProperCone.psdCone n).primalFeasible A b ∧
    inner ℝ C XHat < inner ℝ C XBar - εTol ∧
    ∀ VElem ∈ V, inner ℝ C XHat < inner ℝ C VElem - εTol

/-- Definitional equality for `StrideAccepts`. -/
theorem strideAccepts_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (εTol : ℝ) (V : Finset (Matrix.SymmFrobenius n))
    (XBar XHat : Matrix.SymmFrobenius n) :
    StrideAccepts A b C εTol V XBar XHat =
      (XHat ∈ (ProperCone.psdCone n).primalFeasible A b ∧
        inner ℝ C XHat < inner ℝ C XBar - εTol ∧
        ∀ VElem ∈ V, inner ℝ C XHat < inner ℝ C VElem - εTol) := by rfl

/-- Characterization of `StrideAccepts`. -/
lemma strideAccepts_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {εTol : ℝ} {V : Finset (Matrix.SymmFrobenius n)}
    {XBar XHat : Matrix.SymmFrobenius n} :
    StrideAccepts A b C εTol V XBar XHat ↔
      XHat ∈ (ProperCone.psdCone n).primalFeasible A b ∧
        inner ℝ C XHat < inner ℝ C XBar - εTol ∧
        ∀ VElem ∈ V, inner ℝ C XHat < inner ℝ C VElem - εTol := by rfl

/-- Initial vertex set: `{X₀}` when `X₀` is primal feasible, and `∅` otherwise. -/
noncomputable def strideInitVerts (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (X₀ : Matrix.SymmFrobenius n) : Finset (Matrix.SymmFrobenius n) :=
  @ite (Finset (Matrix.SymmFrobenius n)) (X₀ ∈ (ProperCone.psdCone n).primalFeasible A b)
    (Classical.propDecidable _) {X₀} ∅

/-- Definitional equality for `strideInitVerts`. -/
lemma strideInitVerts_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) :
    strideInitVerts A b =
      fun X₀ ↦ @ite (Finset (Matrix.SymmFrobenius n))
        (X₀ ∈ (ProperCone.psdCone n).primalFeasible A b) (Classical.propDecidable _) {X₀} ∅ := by
  rfl

/-- Recursive vertex set history of accepted candidates along a trajectory `(XBar, XHat)`. -/
noncomputable def strideVerts (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (εTol : ℝ) (X₀ : Matrix.SymmFrobenius n)
    (XBar XHat : ℕ → Matrix.SymmFrobenius n) : ℕ → Finset (Matrix.SymmFrobenius n)
  | 0 => strideInitVerts A b X₀
  | k + 1 =>
      @ite (Finset (Matrix.SymmFrobenius n))
        (StrideAccepts A b C εTol (strideVerts A b C εTol X₀ XBar XHat k)
          (XBar (k + 1)) (XHat (k + 1)))
        (Classical.propDecidable _)
        (@insert _ _ (@Finset.instInsert _ (Classical.decEq _))
          (XHat (k + 1)) (strideVerts A b C εTol X₀ XBar XHat k))
        (strideVerts A b C εTol X₀ XBar XHat k)

/-- Cumulative set of all vertices ever inserted into `strideVerts`. -/
noncomputable def strideAllVerts (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (εTol : ℝ) (X₀ : Matrix.SymmFrobenius n)
    (XBar XHat : ℕ → Matrix.SymmFrobenius n) : Set (Matrix.SymmFrobenius n) :=
  ⋃ k : ℕ, (strideVerts A b C εTol X₀ XBar XHat k : Set (Matrix.SymmFrobenius n))

/-- Set of positive iteration indices at which the lifted candidate `XHat k` is accepted. -/
def strideAcceptIndices (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (εTol : ℝ) (X₀ : Matrix.SymmFrobenius n)
    (XBar XHat : ℕ → Matrix.SymmFrobenius n) : Set ℕ :=
  {k : ℕ | 1 ≤ k ∧ StrideAccepts A b C εTol
    (strideVerts A b C εTol X₀ XBar XHat (k - 1)) (XBar k) (XHat k)}

section PolicyLemmas

variable {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C : Matrix.SymmFrobenius n} {εTol : ℝ}
  {V : Finset (Matrix.SymmFrobenius n)} {X₀ XBarPt XHatPt : Matrix.SymmFrobenius n}
  {XBar XHat : ℕ → Matrix.SymmFrobenius n}

/-- When the vertex set `V` is empty, `StrideAccepts` compares `XHatPt` strictly against
`XBarPt`. -/
lemma strideAccepts_empty_iff :
    StrideAccepts A b C εTol ∅ XBarPt XHatPt ↔
      XHatPt ∈ (ProperCone.psdCone n).primalFeasible A b ∧
        inner ℝ C XHatPt < inner ℝ C XBarPt - εTol := by
  simp [strideAccepts_iff]

/-- Equivalence between `StrideAccepts` and strict decrease below the minimum cost over `XBarPt`
and a nonempty finite vertex set `V`. -/
theorem strideAccepts_iff_lt_min (hV : V.Nonempty) :
    StrideAccepts A b C εTol V XBarPt XHatPt ↔
      XHatPt ∈ (ProperCone.psdCone n).primalFeasible A b ∧
        inner ℝ C XHatPt < min (inner ℝ C XBarPt) (V.inf' hV (fun X ↦ inner ℝ C X)) - εTol := by
  rw [strideAccepts_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hBar, hAll⟩
    rw [lt_sub_iff_add_lt, lt_min_iff, Finset.lt_inf'_iff]
    exact ⟨by linarith, fun X hX ↦ by linarith [hAll X hX]⟩
  · intro hlt
    rw [lt_sub_iff_add_lt, lt_min_iff, Finset.lt_inf'_iff] at hlt
    exact ⟨by linarith [hlt.1], fun X hX ↦ by linarith [hlt.2 X hX]⟩

/-- When `0 ≤ εTol`, an accepted candidate `XHatPt` cannot already lie in `V`. -/
theorem StrideAccepts.not_mem (hAcc : StrideAccepts A b C εTol V XBarPt XHatPt) (hε : 0 ≤ εTol) :
    XHatPt ∉ V := fun hmem ↦ by linarith [hAcc.2.2 XHatPt hmem]

/-- Evaluation of `strideInitVerts` when `X₀` is primal feasible. -/
lemma strideInitVerts_of_mem (hX₀ : X₀ ∈ (ProperCone.psdCone n).primalFeasible A b) :
    strideInitVerts A b X₀ = {X₀} := by
  classical
  rw [strideInitVerts]; exact ite_eq_left_iff.mpr fun h ↦ absurd hX₀ h

/-- Evaluation of `strideInitVerts` when `X₀` is not primal feasible. -/
lemma strideInitVerts_of_not_mem (hX₀ : X₀ ∉ (ProperCone.psdCone n).primalFeasible A b) :
    strideInitVerts A b X₀ = ∅ := by
  classical
  rw [strideInitVerts]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hX₀

/-- Membership characterization for `strideInitVerts`. -/
lemma mem_strideInitVerts_iff {X : Matrix.SymmFrobenius n} :
    X ∈ strideInitVerts A b X₀ ↔
      X₀ ∈ (ProperCone.psdCone n).primalFeasible A b ∧ X = X₀ := by
  by_cases hX₀ : X₀ ∈ (ProperCone.psdCone n).primalFeasible A b
  · rw [strideInitVerts_of_mem hX₀]; simp [hX₀]
  · rw [strideInitVerts_of_not_mem hX₀]; simp [hX₀]

/-- Initial value of `strideVerts` at index `0`. -/
@[simp] lemma strideVerts_zero (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (εTol : ℝ) (X₀ : Matrix.SymmFrobenius n)
    (XBar XHat : ℕ → Matrix.SymmFrobenius n) :
    strideVerts A b C εTol X₀ XBar XHat 0 = strideInitVerts A b X₀ := by rfl

/-- Step formula for `strideVerts` at `k + 1`. -/
lemma strideVerts_succ_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (εTol : ℝ) (X₀ : Matrix.SymmFrobenius n)
    (XBar XHat : ℕ → Matrix.SymmFrobenius n) (k : ℕ) :
    strideVerts A b C εTol X₀ XBar XHat (k + 1) =
      @ite (Finset (Matrix.SymmFrobenius n))
        (StrideAccepts A b C εTol (strideVerts A b C εTol X₀ XBar XHat k)
          (XBar (k + 1)) (XHat (k + 1)))
        (Classical.propDecidable _)
        (@insert _ _ (@Finset.instInsert _ (Classical.decEq _))
          (XHat (k + 1)) (strideVerts A b C εTol X₀ XBar XHat k))
        (strideVerts A b C εTol X₀ XBar XHat k) := by rfl

/-- Update of `strideVerts` on an accepted step. -/
lemma strideVerts_succ_of_accepts {k : ℕ}
    (hAcc : StrideAccepts A b C εTol (strideVerts A b C εTol X₀ XBar XHat k)
      (XBar (k + 1)) (XHat (k + 1))) :
    strideVerts A b C εTol X₀ XBar XHat (k + 1) =
      @insert _ _ (@Finset.instInsert _ (Classical.decEq _))
        (XHat (k + 1)) (strideVerts A b C εTol X₀ XBar XHat k) := by
  classical
  rw [strideVerts_succ_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hAcc h

/-- Update of `strideVerts` on a rejected step. -/
lemma strideVerts_succ_of_not_accepts {k : ℕ}
    (hRej : ¬ StrideAccepts A b C εTol (strideVerts A b C εTol X₀ XBar XHat k)
      (XBar (k + 1)) (XHat (k + 1))) :
    strideVerts A b C εTol X₀ XBar XHat (k + 1) =
      strideVerts A b C εTol X₀ XBar XHat k := by
  classical
  rw [strideVerts_succ_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hRej

/-- Monotonicity of `strideVerts` under inclusion. -/
theorem strideVerts_mono (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (εTol : ℝ) (X₀ : Matrix.SymmFrobenius n)
    (XBar XHat : ℕ → Matrix.SymmFrobenius n) :
    Monotone (strideVerts A b C εTol X₀ XBar XHat) := by
  classical
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hAcc : StrideAccepts A b C εTol (strideVerts A b C εTol X₀ XBar XHat k)
      (XBar (k + 1)) (XHat (k + 1))
  · rw [strideVerts_succ_of_accepts hAcc]; exact Finset.subset_insert _ _
  · rw [strideVerts_succ_of_not_accepts hAcc]

/-- Definitional equality for `strideAllVerts`. -/
lemma strideAllVerts_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (εTol : ℝ) (X₀ : Matrix.SymmFrobenius n)
    (XBar XHat : ℕ → Matrix.SymmFrobenius n) :
    strideAllVerts A b C εTol X₀ XBar XHat =
      ⋃ k : ℕ, (strideVerts A b C εTol X₀ XBar XHat k : Set (Matrix.SymmFrobenius n)) := by rfl

/-- Membership characterization for `strideAllVerts`. -/
@[simp] lemma mem_strideAllVerts_iff {X : Matrix.SymmFrobenius n} :
    X ∈ strideAllVerts A b C εTol X₀ XBar XHat ↔
      ∃ k : ℕ, X ∈ strideVerts A b C εTol X₀ XBar XHat k := by
  simp [strideAllVerts]

/-- Definitional equality for `strideAcceptIndices`. -/
lemma strideAcceptIndices_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (εTol : ℝ) (X₀ : Matrix.SymmFrobenius n)
    (XBar XHat : ℕ → Matrix.SymmFrobenius n) :
    strideAcceptIndices A b C εTol X₀ XBar XHat =
      {k : ℕ | 1 ≤ k ∧ StrideAccepts A b C εTol
        (strideVerts A b C εTol X₀ XBar XHat (k - 1)) (XBar k) (XHat k)} := by rfl

/-- Membership characterization for `strideAcceptIndices`. -/
@[simp] lemma mem_strideAcceptIndices_iff {k : ℕ} :
    k ∈ strideAcceptIndices A b C εTol X₀ XBar XHat ↔
      1 ≤ k ∧ StrideAccepts A b C εTol
        (strideVerts A b C εTol X₀ XBar XHat (k - 1)) (XBar k) (XHat k) := by rfl

end PolicyLemmas

end StridePolicy

/-! ### STRIDE trajectory predicate and accessors -/

section StrideSeq

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Full trajectory predicate for the safeguarded NLP-accelerated inexact projected gradient
method. -/
def IsStrideSeq (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (C : Matrix.SymmFrobenius n)
    (σ ε : ℕ → ℝ) (εTol : ℝ) (X XBar XHat : ℕ → Matrix.SymmFrobenius n)
    (y : ℕ → Y) (S : ℕ → Matrix.SymmFrobenius n) : Prop :=
  X 0 ∈ ProperCone.psdCone n ∧ S 0 ∈ ProperCone.psdCone n ∧
    0 < σ 0 ∧ Monotone σ ∧ (∀ k, 0 ≤ ε k) ∧ Summable (fun k : ℕ ↦ (k : ℝ) * ε k) ∧ 0 < εTol ∧
    (∀ k, 1 ≤ k → IsIpgmStep A b C (σ k) (ε k) (X (k - 1)) (XBar k) (y k) (S k)) ∧
    (∀ k, 1 ≤ k →
      (StrideAccepts A b C εTol
          (strideVerts A b C εTol (X 0) XBar XHat (k - 1)) (XBar k) (XHat k) ∧ X k = XHat k) ∨
      (¬ StrideAccepts A b C εTol
          (strideVerts A b C εTol (X 0) XBar XHat (k - 1)) (XBar k) (XHat k) ∧ X k = XBar k))

/-- Definitional equality for `IsStrideSeq`. -/
theorem isStrideSeq_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (C : Matrix.SymmFrobenius n)
    (σ ε : ℕ → ℝ) (εTol : ℝ) (X XBar XHat : ℕ → Matrix.SymmFrobenius n)
    (y : ℕ → Y) (S : ℕ → Matrix.SymmFrobenius n) :
    IsStrideSeq A b C σ ε εTol X XBar XHat y S =
      (X 0 ∈ ProperCone.psdCone n ∧ S 0 ∈ ProperCone.psdCone n ∧
        0 < σ 0 ∧ Monotone σ ∧ (∀ k, 0 ≤ ε k) ∧ Summable (fun k : ℕ ↦ (k : ℝ) * ε k) ∧
        0 < εTol ∧
        (∀ k, 1 ≤ k → IsIpgmStep A b C (σ k) (ε k) (X (k - 1)) (XBar k) (y k) (S k)) ∧
        (∀ k, 1 ≤ k →
          (StrideAccepts A b C εTol
              (strideVerts A b C εTol (X 0) XBar XHat (k - 1)) (XBar k) (XHat k) ∧ X k = XHat k) ∨
          (¬ StrideAccepts A b C εTol
              (strideVerts A b C εTol (X 0) XBar XHat (k - 1)) (XBar k) (XHat k) ∧
            X k = XBar k))) := by rfl

variable {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C : Matrix.SymmFrobenius n}
  {σ ε : ℕ → ℝ} {εTol : ℝ} {X XBar XHat : ℕ → Matrix.SymmFrobenius n}
  {y : ℕ → Y} {S : ℕ → Matrix.SymmFrobenius n}

/-- Characterization of `IsStrideSeq`. -/
lemma isStrideSeq_iff :
    IsStrideSeq A b C σ ε εTol X XBar XHat y S ↔
      X 0 ∈ ProperCone.psdCone n ∧ S 0 ∈ ProperCone.psdCone n ∧
        0 < σ 0 ∧ Monotone σ ∧ (∀ k, 0 ≤ ε k) ∧ Summable (fun k : ℕ ↦ (k : ℝ) * ε k) ∧
        0 < εTol ∧
        (∀ k, 1 ≤ k → IsIpgmStep A b C (σ k) (ε k) (X (k - 1)) (XBar k) (y k) (S k)) ∧
        (∀ k, 1 ≤ k →
          (StrideAccepts A b C εTol
              (strideVerts A b C εTol (X 0) XBar XHat (k - 1)) (XBar k) (XHat k) ∧ X k = XHat k) ∨
          (¬ StrideAccepts A b C εTol
              (strideVerts A b C εTol (X 0) XBar XHat (k - 1)) (XBar k) (XHat k) ∧
            X k = XBar k)) := by rfl

/-- Every step size `σ k` of a STRIDE sequence is strictly positive. -/
theorem IsStrideSeq.sigma_pos (h : IsStrideSeq A b C σ ε εTol X XBar XHat y S) (k : ℕ) :
    0 < σ k :=
  h.2.2.1.trans_le (h.2.2.2.1 (Nat.zero_le k))

/-- The strict-decrease tolerance `εTol` of a STRIDE sequence is strictly positive. -/
theorem IsStrideSeq.epsTol_pos (h : IsStrideSeq A b C σ ε εTol X XBar XHat y S) : 0 < εTol :=
  h.2.2.2.2.2.2.1

/-- Accessor for the inexact projection step of a STRIDE sequence at `k ≥ 1`. -/
theorem IsStrideSeq.step (h : IsStrideSeq A b C σ ε εTol X XBar XHat y S) {k : ℕ} (hk : 1 ≤ k) :
    IsIpgmStep A b C (σ k) (ε k) (X (k - 1)) (XBar k) (y k) (S k) :=
  h.2.2.2.2.2.2.2.1 k hk

/-- On an accepted step `k ≥ 1`, a STRIDE sequence sets `X k = XHat k`. -/
theorem IsStrideSeq.eq_hat_of_accepts (h : IsStrideSeq A b C σ ε εTol X XBar XHat y S)
    {k : ℕ} (hk : 1 ≤ k)
    (hAcc : StrideAccepts A b C εTol
      (strideVerts A b C εTol (X 0) XBar XHat (k - 1)) (XBar k) (XHat k)) :
    X k = XHat k := by
  rcases h.2.2.2.2.2.2.2.2 k hk with ⟨_, hEq⟩ | ⟨hNot, _⟩
  · exact hEq
  · exact absurd hAcc hNot

/-- On a rejected step `k ≥ 1`, a STRIDE sequence sets `X k = XBar k`. -/
theorem IsStrideSeq.eq_bar_of_not_accepts (h : IsStrideSeq A b C σ ε εTol X XBar XHat y S)
    {k : ℕ} (hk : 1 ≤ k)
    (hRej : ¬ StrideAccepts A b C εTol
      (strideVerts A b C εTol (X 0) XBar XHat (k - 1)) (XBar k) (XHat k)) :
    X k = XBar k := by
  rcases h.2.2.2.2.2.2.2.2 k hk with ⟨hAcc, _⟩ | ⟨_, hEq⟩
  · exact absurd hAcc hRej
  · exact hEq

/-- Every primal iterate `X k` of a STRIDE sequence belongs to `ProperCone.psdCone n`. -/
theorem IsStrideSeq.mem_psdCone_primal (h : IsStrideSeq A b C σ ε εTol X XBar XHat y S) :
    ∀ k, X k ∈ ProperCone.psdCone n
  | 0 => h.1
  | k + 1 => by
      rcases h.2.2.2.2.2.2.2.2 (k + 1) (Nat.succ_pos k) with ⟨hAcc, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq]; exact (ProperCone.mem_primalFeasible_iff.mp hAcc.1).1
      · rw [hEq]; exact (h.step (Nat.succ_pos k)).mem_psdCone_primal

/-- Every dual slack iterate `S k` of a STRIDE sequence belongs to `ProperCone.psdCone n`. -/
theorem IsStrideSeq.mem_psdCone_dual (h : IsStrideSeq A b C σ ε εTol X XBar XHat y S) :
    ∀ k, S k ∈ ProperCone.psdCone n
  | 0 => h.2.1
  | k + 1 => (h.step (Nat.succ_pos k)).mem_psdCone_dual

end StrideSeq

/-! ### Vertex-set invariants and finiteness -/

section StrideInvariants

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Primal feasibility invariant: every vertex in `strideVerts ... k` is primal SDP feasible. -/
theorem strideVerts_subset_primalFeasible (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (εTol : ℝ) (X₀ : Matrix.SymmFrobenius n)
    (XBar XHat : ℕ → Matrix.SymmFrobenius n) :
    ∀ k : ℕ, ∀ X ∈ strideVerts A b C εTol X₀ XBar XHat k,
      X ∈ (ProperCone.psdCone n).primalFeasible A b
  | 0, X, hX => by rw [strideVerts_zero, mem_strideInitVerts_iff] at hX; exact hX.2 ▸ hX.1
  | k + 1, X, hX => by
      classical
      by_cases hAcc : StrideAccepts A b C εTol (strideVerts A b C εTol X₀ XBar XHat k)
          (XBar (k + 1)) (XHat (k + 1))
      · rw [strideVerts_succ_of_accepts hAcc, Finset.mem_insert] at hX
        rcases hX with rfl | hmem
        · exact hAcc.1
        · exact strideVerts_subset_primalFeasible A b C εTol X₀ XBar XHat k X hmem
      · rw [strideVerts_succ_of_not_accepts hAcc] at hX
        exact strideVerts_subset_primalFeasible A b C εTol X₀ XBar XHat k X hX

/-- Every vertex in the cumulative set `strideAllVerts` is primal SDP feasible. -/
theorem strideAllVerts_subset_primalFeasible (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (εTol : ℝ) (X₀ : Matrix.SymmFrobenius n)
    (XBar XHat : ℕ → Matrix.SymmFrobenius n) :
    strideAllVerts A b C εTol X₀ XBar XHat ⊆ (ProperCone.psdCone n).primalFeasible A b := by
  intro X hX; obtain ⟨k, hk⟩ := mem_strideAllVerts_iff.mp hX
  exact strideVerts_subset_primalFeasible A b C εTol X₀ XBar XHat k X hk

variable {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C : Matrix.SymmFrobenius n}
  {εTol : ℝ} {X₀ : Matrix.SymmFrobenius n} {XBar XHat : ℕ → Matrix.SymmFrobenius n}

/-- Cardinality of `strideVerts` increases by `1` on every accepted step when `0 ≤ εTol`. -/
theorem strideVerts_card_succ_of_accepts {k : ℕ} (hε : 0 ≤ εTol)
    (hAcc : StrideAccepts A b C εTol (strideVerts A b C εTol X₀ XBar XHat k)
      (XBar (k + 1)) (XHat (k + 1))) :
    (strideVerts A b C εTol X₀ XBar XHat (k + 1)).card =
      (strideVerts A b C εTol X₀ XBar XHat k).card + 1 := by
  classical
  rw [strideVerts_succ_of_accepts hAcc, Finset.card_insert_of_notMem (hAcc.not_mem hε)]

/-- General strict-descent invariant: starting from any vertex `V₀ ∈ V_{k₀}`, every later vertex set
`V_k` (`k ≥ k₀`) contains a vertex whose cost is at most `⟨C, V₀⟩ - (|V_k| - |V_{k₀}|) εTol`. -/
theorem strideVerts_strict_descent_of_mem {k₀ : ℕ} {V₀ : Matrix.SymmFrobenius n}
    (hε : 0 ≤ εTol) (hV₀ : V₀ ∈ strideVerts A b C εTol X₀ XBar XHat k₀) :
    ∀ k : ℕ, k₀ ≤ k →
      ∃ Vmin ∈ strideVerts A b C εTol X₀ XBar XHat k,
        inner ℝ C Vmin ≤ inner ℝ C V₀ -
          (((strideVerts A b C εTol X₀ XBar XHat k).card -
            (strideVerts A b C εTol X₀ XBar XHat k₀).card : ℕ) : ℝ) * εTol := by
  classical
  intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero => refine ⟨V₀, by simpa using hV₀, by simp⟩
  | succ d ih =>
      obtain ⟨Vmin, hVmin, hbound⟩ := ih
      by_cases hAcc : StrideAccepts A b C εTol
          (strideVerts A b C εTol X₀ XBar XHat (k₀ + d))
          (XBar (k₀ + d + 1)) (XHat (k₀ + d + 1))
      · have hcard_le : (strideVerts A b C εTol X₀ XBar XHat k₀).card ≤
            (strideVerts A b C εTol X₀ XBar XHat (k₀ + d)).card :=
          Finset.card_le_card (strideVerts_mono A b C εTol X₀ XBar XHat (Nat.le_add_right k₀ d))
        have hcard_succ := strideVerts_card_succ_of_accepts hε hAcc
        have hsub :
            (strideVerts A b C εTol X₀ XBar XHat (k₀ + d + 1)).card -
              (strideVerts A b C εTol X₀ XBar XHat k₀).card =
            ((strideVerts A b C εTol X₀ XBar XHat (k₀ + d)).card -
              (strideVerts A b C εTol X₀ XBar XHat k₀).card) + 1 := by omega
        refine ⟨XHat (k₀ + d + 1), ?_, ?_⟩
        · rw [show k₀ + (d + 1) = k₀ + d + 1 by omega, strideVerts_succ_of_accepts hAcc]
          exact Finset.mem_insert_self _ _
        · rw [show k₀ + (d + 1) = k₀ + d + 1 by omega, hsub, Nat.cast_add, Nat.cast_one]
          linarith [hAcc.2.2 Vmin hVmin]
      · refine ⟨Vmin, ?_, ?_⟩
        · rw [show k₀ + (d + 1) = k₀ + d + 1 by omega, strideVerts_succ_of_not_accepts hAcc]
          exact hVmin
        · rw [show k₀ + (d + 1) = k₀ + d + 1 by omega, strideVerts_succ_of_not_accepts hAcc]
          exact hbound

/-- Strict-descent bound when `X₀` is primal feasible: the minimum cost over `V_k` is at most
`⟨C, X₀⟩ - (|V_k| - 1) εTol`. -/
theorem strideVerts_strict_descent_of_init_feasible
    (hε : 0 ≤ εTol) (hX₀ : X₀ ∈ (ProperCone.psdCone n).primalFeasible A b) (k : ℕ) :
    ∃ Vmin ∈ strideVerts A b C εTol X₀ XBar XHat k,
      inner ℝ C Vmin ≤
        inner ℝ C X₀ - (((strideVerts A b C εTol X₀ XBar XHat k).card - 1 : ℕ) : ℝ) * εTol := by
  have hV₀ : X₀ ∈ strideVerts A b C εTol X₀ XBar XHat 0 := by
    rw [strideVerts_zero, strideInitVerts_of_mem hX₀]; exact Finset.mem_singleton_self X₀
  have hcard0 : (strideVerts A b C εTol X₀ XBar XHat 0).card = 1 := by
    rw [strideVerts_zero, strideInitVerts_of_mem hX₀, Finset.card_singleton]
  simpa only [hcard0] using
    strideVerts_strict_descent_of_mem (XBar := XBar) (XHat := XHat) hε hV₀ k (Nat.zero_le k)

/-- Explicit cardinality bound on `strideVerts` when `X₀` is primal feasible and the primal
objective is bounded below by `L`. -/
theorem strideVerts_card_le_of_init_feasible {L : ℝ}
    (hε : 0 < εTol) (hX₀ : X₀ ∈ (ProperCone.psdCone n).primalFeasible A b)
    (hL : ∀ X ∈ (ProperCone.psdCone n).primalFeasible A b, L ≤ inner ℝ C X) (k : ℕ) :
    (strideVerts A b C εTol X₀ XBar XHat k).card ≤ 1 + Nat.floor ((inner ℝ C X₀ - L) / εTol) := by
  obtain ⟨Vmin, hVmin, hbound⟩ :=
    strideVerts_strict_descent_of_init_feasible (XBar := XBar) (XHat := XHat) hε.le hX₀ k
  have hmin_ge := hL Vmin (strideVerts_subset_primalFeasible A b C εTol X₀ XBar XHat k Vmin hVmin)
  have hdiv : (((strideVerts A b C εTol X₀ XBar XHat k).card - 1 : ℕ) : ℝ) ≤
      (inner ℝ C X₀ - L) / εTol := by rw [le_div_iff₀ hε]; linarith
  have hnat := Nat.le_floor hdiv
  omega

/-- Uniform cardinality bound on `strideVerts` under any primal objective lower bound, covering both
feasible and infeasible initial iterates `X₀`. -/
theorem exists_card_bound_strideVerts {L : ℝ} (hε : 0 < εTol)
    (hL : ∀ X ∈ (ProperCone.psdCone n).primalFeasible A b, L ≤ inner ℝ C X) :
    ∃ B : ℕ, ∀ k : ℕ, (strideVerts A b C εTol X₀ XBar XHat k).card ≤ B := by
  by_cases hne : ∃ k₀ : ℕ, (strideVerts A b C εTol X₀ XBar XHat k₀).Nonempty
  · obtain ⟨k₀, V₀, hV₀⟩ := hne
    obtain ⟨N, hN⟩ := exists_nat_gt ((inner ℝ C V₀ - L) / εTol)
    refine ⟨(strideVerts A b C εTol X₀ XBar XHat k₀).card + N, fun k ↦ ?_⟩
    by_cases hk : k₀ ≤ k
    · obtain ⟨Vmin, hVmin, hbound⟩ :=
        strideVerts_strict_descent_of_mem (XBar := XBar) (XHat := XHat) hε.le hV₀ k hk
      have hmin_ge :=
        hL Vmin (strideVerts_subset_primalFeasible A b C εTol X₀ XBar XHat k Vmin hVmin)
      have hle : (((strideVerts A b C εTol X₀ XBar XHat k).card -
          (strideVerts A b C εTol X₀ XBar XHat k₀).card : ℕ) : ℝ) ≤
          (inner ℝ C V₀ - L) / εTol := by rw [le_div_iff₀ hε]; linarith
      have hnat : (strideVerts A b C εTol X₀ XBar XHat k).card -
          (strideVerts A b C εTol X₀ XBar XHat k₀).card < N := Nat.cast_lt.mp (hle.trans_lt hN)
      omega
    · have hle : (strideVerts A b C εTol X₀ XBar XHat k).card ≤
          (strideVerts A b C εTol X₀ XBar XHat k₀).card :=
        Finset.card_le_card (strideVerts_mono A b C εTol X₀ XBar XHat (le_of_not_ge hk))
      omega
  · refine ⟨0, fun k ↦ ?_⟩
    have hemp : strideVerts A b C εTol X₀ XBar XHat k = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hne ⟨k, h⟩
    simp [hemp]

/-- Stabilization of `strideVerts`: under a primal objective lower bound and `0 < εTol`, there
exists an index `K` after which `strideVerts` never changes. -/
theorem strideVerts_eventually_eq {L : ℝ} (hε : 0 < εTol)
    (hL : ∀ X ∈ (ProperCone.psdCone n).primalFeasible A b, L ≤ inner ℝ C X) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      strideVerts A b C εTol X₀ XBar XHat k = strideVerts A b C εTol X₀ XBar XHat K := by
  obtain ⟨B, hB⟩ := exists_card_bound_strideVerts (X₀ := X₀) (XBar := XBar) (XHat := XHat) hε hL
  let S : Set ℕ := Set.range (fun k ↦ (strideVerts A b C εTol X₀ XBar XHat k).card)
  have hS_ne : S.Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k⟩
  obtain ⟨K, hK⟩ : ∃ K, (strideVerts A b C εTol X₀ XBar XHat K).card = sSup S :=
    Nat.sSup_mem hS_ne hS_bdd
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsub := strideVerts_mono A b C εTol X₀ XBar XHat hk
  have hcard : (strideVerts A b C εTol X₀ XBar XHat k).card ≤
      (strideVerts A b C εTol X₀ XBar XHat K).card := by
    rw [hK]; exact le_csSup hS_bdd ⟨k, rfl⟩
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- Finiteness of `strideAllVerts` under a primal objective lower bound. -/
theorem strideAllVerts_finite {L : ℝ} (hε : 0 < εTol)
    (hL : ∀ X ∈ (ProperCone.psdCone n).primalFeasible A b, L ≤ inner ℝ C X) :
    (strideAllVerts A b C εTol X₀ XBar XHat).Finite := by
  obtain ⟨K, hK⟩ := strideVerts_eventually_eq (X₀ := X₀) (XBar := XBar) (XHat := XHat) hε hL
  refine (strideVerts A b C εTol X₀ XBar XHat K).finite_toSet.subset fun X hX ↦ ?_
  obtain ⟨k, hk⟩ := mem_strideAllVerts_iff.mp hX
  by_cases hle : K ≤ k
  · rwa [hK k hle] at hk
  · exact strideVerts_mono A b C εTol X₀ XBar XHat (le_of_not_ge hle) hk

/-- Finiteness of the set of accepted iteration indices `strideAcceptIndices` under a primal
objective lower bound. -/
theorem strideAcceptIndices_finite {L : ℝ} (hε : 0 < εTol)
    (hL : ∀ X ∈ (ProperCone.psdCone n).primalFeasible A b, L ≤ inner ℝ C X) :
    (strideAcceptIndices A b C εTol X₀ XBar XHat).Finite := by
  obtain ⟨K, hK⟩ := strideVerts_eventually_eq (X₀ := X₀) (XBar := XBar) (XHat := XHat) hε hL
  refine (Set.finite_Iic K).subset fun k hk ↦ ?_
  by_contra hgt
  have hKlt : K < k := lt_of_not_ge hgt
  obtain ⟨hk1, hAcc⟩ := mem_strideAcceptIndices_iff.mp hk
  have hkm1_eq : k - 1 + 1 = k := by omega
  have hAcc' : StrideAccepts A b C εTol (strideVerts A b C εTol X₀ XBar XHat (k - 1))
      (XBar (k - 1 + 1)) (XHat (k - 1 + 1)) := by simpa only [hkm1_eq] using hAcc
  have hinc := strideVerts_card_succ_of_accepts hε.le hAcc'
  rw [hkm1_eq, hK k (by omega), hK (k - 1) (by omega)] at hinc
  omega

end StrideInvariants

/-! ### Tail reduction to iPGM and global convergence theorems -/

section StrideConvergence

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C XStar : Matrix.SymmFrobenius n}
  {yStar : Y} {SStar : Matrix.SymmFrobenius n} {σ ε : ℕ → ℝ} {εTol : ℝ}
  {X XBar XHat : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y} {S : ℕ → Matrix.SymmFrobenius n}

/-- Reduction of any STRIDE trajectory (under a primal objective lower bound) to a tail iPGM
sequence after the final accepted index `k₀`. -/
theorem exists_tail_isIpgmSeq_of_isStrideSeq {L : ℝ}
    (hseq : IsStrideSeq A b C σ ε εTol X XBar XHat y S)
    (hL : ∀ Z ∈ (ProperCone.psdCone n).primalFeasible A b, L ≤ inner ℝ C Z) :
    ∃ k₀ : ℕ,
      ((k₀ = 0 ∧ strideAcceptIndices A b C εTol (X 0) XBar XHat = ∅) ∨
        (k₀ ∈ strideAcceptIndices A b C εTol (X 0) XBar XHat ∧
          X k₀ = XHat k₀ ∧ X k₀ ∈ strideAllVerts A b C εTol (X 0) XBar XHat)) ∧
      (∀ k : ℕ, k₀ < k →
        ¬ StrideAccepts A b C εTol
          (strideVerts A b C εTol (X 0) XBar XHat (k - 1)) (XBar k) (XHat k)) ∧
      (∀ k : ℕ, k₀ < k → X k = XBar k) ∧
      IsIpgmSeq A b C (fun j ↦ σ (k₀ + j)) (fun j ↦ ε (k₀ + j))
        (fun j ↦ X (k₀ + j)) (fun j ↦ y (k₀ + j)) (fun j ↦ S (k₀ + j)) := by
  have hfin := strideAcceptIndices_finite (X₀ := X 0) (XBar := XBar) (XHat := XHat)
    hseq.epsTol_pos hL
  classical
  have hcore : ∃ k₀ : ℕ,
      ((k₀ = 0 ∧ strideAcceptIndices A b C εTol (X 0) XBar XHat = ∅) ∨
        (k₀ ∈ strideAcceptIndices A b C εTol (X 0) XBar XHat ∧
          X k₀ = XHat k₀ ∧ X k₀ ∈ strideAllVerts A b C εTol (X 0) XBar XHat)) ∧
      (∀ k : ℕ, k₀ < k → ¬ StrideAccepts A b C εTol
        (strideVerts A b C εTol (X 0) XBar XHat (k - 1)) (XBar k) (XHat k)) := by
    by_cases hne : (strideAcceptIndices A b C εTol (X 0) XBar XHat).Nonempty
    · let s := hfin.toFinset
      have hs_ne : s.Nonempty := by obtain ⟨k, hk⟩ := hne; exact ⟨k, hfin.mem_toFinset.mpr hk⟩
      let k₀ := s.max' hs_ne
      have hk₀_mem := hfin.mem_toFinset.mp (Finset.max'_mem s hs_ne)
      obtain ⟨hk₀1, hAcc⟩ := mem_strideAcceptIndices_iff.mp hk₀_mem
      have hXk₀_eq : X k₀ = XHat k₀ := hseq.eq_hat_of_accepts hk₀1 hAcc
      have hXk₀_all : X k₀ ∈ strideAllVerts A b C εTol (X 0) XBar XHat := by
        refine mem_strideAllVerts_iff.mpr ⟨k₀, ?_⟩
        have hkm1 : k₀ - 1 + 1 = k₀ := by omega
        have hAcc' : StrideAccepts A b C εTol (strideVerts A b C εTol (X 0) XBar XHat (k₀ - 1))
            (XBar (k₀ - 1 + 1)) (XHat (k₀ - 1 + 1)) := by simpa only [hkm1] using hAcc
        rw [hXk₀_eq, ← hkm1, strideVerts_succ_of_accepts hAcc']; exact Finset.mem_insert_self _ _
      refine ⟨k₀, Or.inr ⟨hk₀_mem, hXk₀_eq, hXk₀_all⟩, fun k hk hAcck ↦ ?_⟩
      have hle := Finset.le_max' s k (hfin.mem_toFinset.mpr ⟨by omega, hAcck⟩); omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, Or.inl ⟨rfl, hne⟩, fun k hk hAcck ↦ ?_⟩
      have hk_in : k ∈ strideAcceptIndices A b C εTol (X 0) XBar XHat := ⟨by omega, hAcck⟩
      rw [hne] at hk_in; exact hk_in
  obtain ⟨k₀, hcase, hrej⟩ := hcore
  have hXeq : ∀ k : ℕ, k₀ < k → X k = XBar k :=
    fun k hk ↦ hseq.eq_bar_of_not_accepts (by omega) (hrej k hk)
  refine ⟨k₀, hcase, hrej, hXeq, isIpgmSeq_shift_of_steps (hseq.mem_psdCone_primal k₀)
    (hseq.mem_psdCone_dual k₀) hseq.2.2.1 hseq.2.2.2.1 hseq.2.2.2.2.1 hseq.2.2.2.2.2.1
    fun j hj ↦ ?_⟩
  have hstep := hseq.step (k := k₀ + j) (by omega)
  rwa [← hXeq (k₀ + j) (by omega)] at hstep

private lemma lift_tail_O_inv_k {f : ℕ → ℝ} {k₀ : ℕ} {Dtail : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hDtail : 0 ≤ Dtail)
    (htail : ∀ k : ℕ, k₀ < k → f k ≤ Dtail / ((k - k₀ : ℕ) : ℝ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k → f k ≤ D / (k : ℝ) := by
  let Dfin : ℝ := ∑ i ∈ Finset.Icc 1 (2 * k₀), (i : ℝ) * f i
  have hDfin : 0 ≤ Dfin := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg i) (hf i)
  refine ⟨max (2 * Dtail) Dfin, le_max_of_le_right hDfin, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hsmall : k ≤ 2 * k₀
  · have hle : (k : ℝ) * f k ≤ Dfin := Finset.single_le_sum (f := fun i : ℕ ↦ (i : ℝ) * f i)
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg i) (hf i)) (Finset.mem_Icc.mpr ⟨hk, hsmall⟩)
    rw [le_div_iff₀ hk_pos]
    calc f k * (k : ℝ) = (k : ℝ) * f k := mul_comm _ _
      _ ≤ Dfin := hle
      _ ≤ max (2 * Dtail) Dfin := le_max_right _ _
  · have hbig : 2 * k₀ < k := lt_of_not_ge hsmall
    have hsub_pos : (0 : ℝ) < ((k - k₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have htwo : (k : ℝ) ≤ 2 * ((k - k₀ : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ 2 * (k - k₀) by omega)
    calc f k ≤ Dtail / ((k - k₀ : ℕ) : ℝ) := htail k (by omega)
      _ = (2 * Dtail) / (2 * ((k - k₀ : ℕ) : ℝ)) := by field_simp [hsub_pos.ne']
      _ ≤ (2 * Dtail) / (k : ℝ) := div_le_div_of_nonneg_left (by positivity) hk_pos htwo
      _ ≤ max (2 * Dtail) Dfin / (k : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) hk_pos.le

private lemma lift_tail_O_inv_sqrt_mul {f σ : ℕ → ℝ} {k₀ : ℕ} {Dtail : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hσ : ∀ k, 0 < σ k) (hDtail : 0 ≤ Dtail)
    (htail : ∀ k : ℕ, k₀ < k → f k ≤ Dtail / Real.sqrt (((k - k₀ : ℕ) : ℝ) * σ k)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k → f k ≤ D / Real.sqrt ((k : ℝ) * σ k) := by
  let Dfin : ℝ := ∑ i ∈ Finset.Icc 1 (2 * k₀), Real.sqrt ((i : ℝ) * σ i) * f i
  have hDfin : 0 ≤ Dfin := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hf i)
  refine ⟨max (Real.sqrt 2 * Dtail) Dfin, le_max_of_le_right hDfin, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < Real.sqrt ((k : ℝ) * σ k) := Real.sqrt_pos.mpr (mul_pos hk_pos (hσ k))
  by_cases hsmall : k ≤ 2 * k₀
  · have hle : Real.sqrt ((k : ℝ) * σ k) * f k ≤ Dfin :=
      Finset.single_le_sum (f := fun i : ℕ ↦ Real.sqrt ((i : ℝ) * σ i) * f i)
        (fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hf i)) (Finset.mem_Icc.mpr ⟨hk, hsmall⟩)
    rw [le_div_iff₀ hden_pos]
    calc f k * Real.sqrt ((k : ℝ) * σ k) = Real.sqrt ((k : ℝ) * σ k) * f k := mul_comm _ _
      _ ≤ Dfin := hle
      _ ≤ max (Real.sqrt 2 * Dtail) Dfin := le_max_right _ _
  · have hbig : 2 * k₀ < k := lt_of_not_ge hsmall
    have hsub_pos : (0 : ℝ) < ((k - k₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub_den_pos : 0 < Real.sqrt (((k - k₀ : ℕ) : ℝ) * σ k) :=
      Real.sqrt_pos.mpr (mul_pos hsub_pos (hσ k))
    have htwo : (k : ℝ) * σ k ≤ 2 * (((k - k₀ : ℕ) : ℝ) * σ k) := by
      have hcast : (k : ℝ) ≤ 2 * ((k - k₀ : ℕ) : ℝ) := by
        exact_mod_cast (show k ≤ 2 * (k - k₀) by omega)
      nlinarith [hσ k]
    have hsqrt_le : Real.sqrt ((k : ℝ) * σ k) ≤
        Real.sqrt 2 * Real.sqrt (((k - k₀ : ℕ) : ℝ) * σ k) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt htwo
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    calc f k ≤ Dtail / Real.sqrt (((k - k₀ : ℕ) : ℝ) * σ k) := htail k (by omega)
      _ = (Real.sqrt 2 * Dtail) / (Real.sqrt 2 * Real.sqrt (((k - k₀ : ℕ) : ℝ) * σ k)) := by
          field_simp [hsqrt2_pos.ne', hsub_den_pos.ne']
      _ ≤ (Real.sqrt 2 * Dtail) / Real.sqrt ((k : ℝ) * σ k) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hsqrt_le
      _ ≤ max (Real.sqrt 2 * Dtail) Dfin / Real.sqrt ((k : ℝ) * σ k) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le

/-- Global convergence and non-asymptotic bounds for STRIDE without any growth requirement on
`σ`: assuming KKT existence and bounded dual iterates `‖y k‖ ≤ M`, both `⟨C, XBar k⟩` and
`⟨C, X k⟩` converge to the optimal SDP value `⟨C, XStar⟩`, the objective gap and primal residual
decay at rate `O(1 / (k - k₀))` (and `O(1 / k)` globally for `k ≥ 1`), and the dual residual decays
at rate `O(1 / √(k σ k))`. -/
theorem thm_ipgmnlp {M : ℝ}
    (hseq : IsStrideSeq A b C σ ε εTol X XBar XHat y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hM : ∀ k, ‖y k‖ ≤ M) :
    Tendsto (fun k ↦ inner ℝ C (XBar k)) atTop (𝓝 (inner ℝ C XStar)) ∧
      Tendsto (fun k ↦ inner ℝ C (X k)) atTop (𝓝 (inner ℝ C XStar)) ∧
      (∃ D : ℝ, 0 ≤ D ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
        |inner ℝ C (XBar k - XStar)| ≤ D / ((k : ℝ) - (k₀ : ℝ)) ∧
          ‖A (XBar k) - b‖ ≤ D / ((k : ℝ) - (k₀ : ℝ))) ∧
      (∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
        |inner ℝ C (XBar k - XStar)| ≤ D / (k : ℝ) ∧
          ‖A (XBar k) - b‖ ≤ D / (k : ℝ) ∧
          ‖A.adjoint (y k) + S k - C‖ ≤ D / Real.sqrt ((k : ℝ) * σ k)) := by
  obtain ⟨k₀, _, _, hXeq, htail⟩ :=
    exists_tail_isIpgmSeq_of_isStrideSeq hseq hKKT.isPrimalOptimal.2
  have hM' : ∀ j, ‖y (k₀ + j)‖ ≤ M := fun j ↦ hM (k₀ + j)
  have hconv_X : Tendsto (fun k ↦ inner ℝ C (X k)) atTop (𝓝 (inner ℝ C XStar)) := by
    rw [← tendsto_add_atTop_iff_nat k₀]
    simpa only [Nat.add_comm] using ipgm_tendsto_inner_cost htail hKKT hM'
  have hconv_XBar : Tendsto (fun k ↦ inner ℝ C (XBar k)) atTop (𝓝 (inner ℝ C XStar)) := by
    refine hconv_X.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop k₀] with k hk; rw [hXeq k hk]
  let Sε : ℝ := ∑' j : ℕ, (j : ℝ) * ε (k₀ + j)
  let D₁ : ℝ := (1 / (2 * σ (k₀ + 0))) * ‖X (k₀ + 0) - XStar‖ ^ 2 + (2 * M + ‖yStar‖) * Sε
  have hSε_nonneg : 0 ≤ Sε := htail.tsum_mul_eps_nonneg
  have hM_nonneg : 0 ≤ M := (norm_nonneg (y 0)).trans (hM 0)
  have hD₁_nonneg : 0 ≤ D₁ := by
    have hσ0 := htail.sigma_pos 0
    have h1 : 0 ≤ (1 / (2 * σ (k₀ + 0))) * ‖X (k₀ + 0) - XStar‖ ^ 2 := by positivity
    have h2 : 0 ≤ (2 * M + ‖yStar‖) * Sε := mul_nonneg (by linarith [norm_nonneg yStar]) hSε_nonneg
    linarith
  have htail_obj : ∀ k : ℕ, k₀ < k → |inner ℝ C (XBar k - XStar)| ≤ D₁ / ((k - k₀ : ℕ) : ℝ) :=
    fun k hk ↦ by
      have hkj : k₀ + (k - k₀) = k := by omega
      simpa only [hkj, hXeq k hk] using
        ipgm_abs_inner_cost_sub_le htail hKKT hM' (k := k - k₀) (by omega)
  have htail_prim : ∀ k : ℕ, k₀ < k → ‖A (XBar k) - b‖ ≤ Sε / ((k - k₀ : ℕ) : ℝ) := fun k hk ↦ by
    have hkj : k₀ + (k - k₀) = k := by omega
    have hpr := ipgm_primal_residual_le htail (k := k - k₀) (by omega)
    simpa only [hkj, hXeq k hk] using hpr.1.trans hpr.2
  obtain ⟨Ddual_tail, hDdual_nonneg, hDdual⟩ := ipgm_dual_residual_O_inv_sqrt_mul htail hKKT hM'
  have htail_dual : ∀ k : ℕ, k₀ < k →
      ‖A.adjoint (y k) + S k - C‖ ≤ Ddual_tail / Real.sqrt (((k - k₀ : ℕ) : ℝ) * σ k) :=
    fun k hk ↦ by
      have hkj : k₀ + (k - k₀) = k := by omega
      simpa only [hkj] using hDdual (k - k₀) (by omega)
  obtain ⟨Dobj, hDobj_nonneg, hDobj⟩ :=
    lift_tail_O_inv_k (k₀ := k₀) (fun k ↦ abs_nonneg _) hD₁_nonneg htail_obj
  obtain ⟨Dprim, _, hDprim⟩ :=
    lift_tail_O_inv_k (k₀ := k₀) (fun k ↦ norm_nonneg _) hSε_nonneg htail_prim
  obtain ⟨Ddual, _, hDdual_glob⟩ :=
    lift_tail_O_inv_sqrt_mul (k₀ := k₀) (fun k ↦ norm_nonneg _) hseq.sigma_pos
      hDdual_nonneg htail_dual
  let Dshift : ℝ := max D₁ Sε; let Dglob : ℝ := max Dobj (max Dprim Ddual)
  refine ⟨hconv_XBar, hconv_X, ⟨Dshift, le_max_of_le_left hD₁_nonneg, k₀, fun k hk ↦ ?_⟩,
    ⟨Dglob, le_max_of_le_left hDobj_nonneg, fun k hk ↦ ?_⟩⟩
  · have hcast : ((k - k₀ : ℕ) : ℝ) = (k : ℝ) - (k₀ : ℝ) := Nat.cast_sub (by omega)
    have hpos : (0 : ℝ) < (k : ℝ) - (k₀ : ℝ) := by rw [← hcast]; exact Nat.cast_pos.mpr (by omega)
    refine ⟨?_, ?_⟩
    · calc |inner ℝ C (XBar k - XStar)| ≤ D₁ / ((k - k₀ : ℕ) : ℝ) := htail_obj k hk
        _ = D₁ / ((k : ℝ) - (k₀ : ℝ)) := by rw [hcast]
        _ ≤ Dshift / ((k : ℝ) - (k₀ : ℝ)) := div_le_div_of_nonneg_right (le_max_left _ _) hpos.le
    · calc ‖A (XBar k) - b‖ ≤ Sε / ((k - k₀ : ℕ) : ℝ) := htail_prim k hk
        _ = Sε / ((k : ℝ) - (k₀ : ℝ)) := by rw [hcast]
        _ ≤ Dshift / ((k : ℝ) - (k₀ : ℝ)) := div_le_div_of_nonneg_right (le_max_right _ _) hpos.le
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ⟨(hDobj k hk).trans (div_le_div_of_nonneg_right (le_max_left _ _) hk_pos.le),
      (hDprim k hk).trans
        (div_le_div_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hk_pos.le),
      (hDdual_glob k hk).trans
        (div_le_div_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (Real.sqrt_nonneg _))⟩

/-- STRIDE convergence under square-root step-size growth `c * √k ≤ σ k` (`c > 0`): objective
values converge to `⟨C, XStar⟩`, the objective gap and primal residual decay at rate `O(1 / k)`,
and the dual residual decays at rate `O(k^{-3/4})`. -/
theorem thm_ipgmnlp_sqrt_stepsize {M : ℝ}
    (hseq : IsStrideSeq A b C σ ε εTol X XBar XHat y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hM : ∀ k, ‖y k‖ ≤ M)
    (hσ : ∃ c > 0, ∀ k : ℕ, 1 ≤ k → c * Real.sqrt (k : ℝ) ≤ σ k) :
    Tendsto (fun k ↦ inner ℝ C (XBar k)) atTop (𝓝 (inner ℝ C XStar)) ∧
      Tendsto (fun k ↦ inner ℝ C (X k)) atTop (𝓝 (inner ℝ C XStar)) ∧
      (∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
        |inner ℝ C (XBar k - XStar)| ≤ D / (k : ℝ) ∧
          ‖A (XBar k) - b‖ ≤ D / (k : ℝ) ∧
          ‖A.adjoint (y k) + S k - C‖ ≤ D / ((k : ℝ) ^ (3 / 4 : ℝ))) := by
  obtain ⟨c, hc, hσ_ge⟩ := hσ
  obtain ⟨hconv_XBar, hconv_X, _, ⟨D₀, hD₀_nonneg, hD₀⟩⟩ := thm_ipgmnlp hseq hKKT hM
  let D : ℝ := max D₀ (D₀ / Real.sqrt c)
  refine ⟨hconv_XBar, hconv_X, ⟨D, le_max_of_le_left hD₀_nonneg, fun k hk ↦ ?_⟩⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : 0 < (k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  have hrpow_eq : Real.sqrt ((k : ℝ) * Real.sqrt (k : ℝ)) = (k : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hmul : (k : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) ^ (1 + 1 / 2 : ℝ) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one]
    rw [hmul, ← Real.rpow_mul hk_pos.le]; norm_num
  have hsqrt_le : Real.sqrt c * ((k : ℝ) ^ (3 / 4 : ℝ)) ≤ Real.sqrt ((k : ℝ) * σ k) := by
    rw [← hrpow_eq, ← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left (hσ_ge k hk) hk_pos.le])
  obtain ⟨hobj, hprim, hdual⟩ := hD₀ k hk
  refine ⟨hobj.trans (div_le_div_of_nonneg_right (le_max_left _ _) hk_pos.le),
    hprim.trans (div_le_div_of_nonneg_right (le_max_left _ _) hk_pos.le), ?_⟩
  calc ‖A.adjoint (y k) + S k - C‖ ≤ D₀ / Real.sqrt ((k : ℝ) * σ k) := hdual
    _ ≤ D₀ / (Real.sqrt c * ((k : ℝ) ^ (3 / 4 : ℝ))) :=
        div_le_div_of_nonneg_left hD₀_nonneg (mul_pos (Real.sqrt_pos.mpr hc) hrpow_pos) hsqrt_le
    _ = (D₀ / Real.sqrt c) / ((k : ℝ) ^ (3 / 4 : ℝ)) := by rw [div_div]
    _ ≤ D / ((k : ℝ) ^ (3 / 4 : ℝ)) := div_le_div_of_nonneg_right (le_max_right _ _) hrpow_pos.le

/-- STRIDE combined `O(1 / k)` convergence rate under linear step-size growth `c * k ≤ σ k`. -/
theorem thm_ipgmnlp_linear_stepsize_O_inv_k {M : ℝ}
    (hseq : IsStrideSeq A b C σ ε εTol X XBar XHat y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hM : ∀ k, ‖y k‖ ≤ M)
    (hσ : ∃ c > 0, ∀ k : ℕ, 1 ≤ k → c * (k : ℝ) ≤ σ k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
      max |inner ℝ C (XBar k - XStar)|
        (max ‖A (XBar k) - b‖ ‖A.adjoint (y k) + S k - C‖) ≤ D / (k : ℝ) := by
  obtain ⟨c, hc, hσ_ge⟩ := hσ
  obtain ⟨_, _, _, ⟨D₀, hD₀_nonneg, hD₀⟩⟩ := thm_ipgmnlp hseq hKKT hM
  let D : ℝ := max D₀ (D₀ / Real.sqrt c)
  refine ⟨D, le_max_of_le_left hD₀_nonneg, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hobj, hprim, hdual⟩ := hD₀ k hk
  refine max_le (hobj.trans (div_le_div_of_nonneg_right (le_max_left _ _) hk_pos.le))
    (max_le (hprim.trans (div_le_div_of_nonneg_right (le_max_left _ _) hk_pos.le)) ?_)
  have hmul : Real.sqrt c * (k : ℝ) ≤ Real.sqrt ((k : ℝ) * σ k) := by
    have hsq : c * (k : ℝ) ^ 2 ≤ (k : ℝ) * σ k := by
      linarith [mul_le_mul_of_nonneg_left (hσ_ge k hk) hk_pos.le]
    calc Real.sqrt c * (k : ℝ) = Real.sqrt c * Real.sqrt ((k : ℝ) ^ 2) := by
            rw [Real.sqrt_sq hk_pos.le]
      _ = Real.sqrt (c * (k : ℝ) ^ 2) := (Real.sqrt_mul hc.le _).symm
      _ ≤ Real.sqrt ((k : ℝ) * σ k) := Real.sqrt_le_sqrt hsq
  calc ‖A.adjoint (y k) + S k - C‖ ≤ D₀ / Real.sqrt ((k : ℝ) * σ k) := hdual
    _ ≤ D₀ / (Real.sqrt c * (k : ℝ)) :=
        div_le_div_of_nonneg_left hD₀_nonneg (mul_pos (Real.sqrt_pos.mpr hc) hk_pos) hmul
    _ = (D₀ / Real.sqrt c) / (k : ℝ) := by rw [div_div]
    _ ≤ D / (k : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hk_pos.le

/-- STRIDE combined `O(1 / k)` convergence rate under square-root step-size growth
`c * √k ≤ σ k` when the projection subproblems are solved exactly (`∀ k ≥ 1, ε k = 0`). -/
theorem thm_ipgmnlp_sqrt_stepsize_exact_O_inv_k
    (hseq : IsStrideSeq A b C σ ε εTol X XBar XHat y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hσ : ∃ c > 0, ∀ k : ℕ, 1 ≤ k → c * Real.sqrt (k : ℝ) ≤ σ k)
    (hexact : ∀ k : ℕ, 1 ≤ k → ε k = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
      max |inner ℝ C (XBar k - XStar)|
        (max ‖A (XBar k) - b‖ ‖A.adjoint (y k) + S k - C‖) ≤ D / (k : ℝ) := by
  obtain ⟨c, hc, hσ_ge⟩ := hσ
  obtain ⟨k₀, _, _, hXeq, htail⟩ :=
    exists_tail_isIpgmSeq_of_isStrideSeq hseq hKKT.isPrimalOptimal.2
  have hσ_tail : ∃ c' > 0, ∀ j : ℕ, 1 ≤ j → c' * Real.sqrt (j : ℝ) ≤ σ (k₀ + j) := by
    refine ⟨c, hc, fun j hj ↦ ?_⟩
    have hle : Real.sqrt (j : ℝ) ≤ Real.sqrt ((k₀ + j : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_add_left j k₀))
    exact (mul_le_mul_of_nonneg_left hle hc.le).trans (hσ_ge (k₀ + j) (by omega))
  obtain ⟨Dtail, hDtail_nonneg, hDtail⟩ :=
    thm_iPGM_sqrt_stepsize_exact_O_inv_k htail hKKT hσ_tail fun j hj ↦ hexact (k₀ + j) (by omega)
  refine lift_tail_O_inv_k (k₀ := k₀)
    (f := fun k ↦ max |inner ℝ C (XBar k - XStar)|
      (max ‖A (XBar k) - b‖ ‖A.adjoint (y k) + S k - C‖))
    (fun k ↦ le_max_of_le_left (abs_nonneg _)) hDtail_nonneg fun k hk ↦ ?_
  have hkj : k₀ + (k - k₀) = k := by omega
  simpa only [hkj, hXeq k hk] using hDtail (k - k₀) (by omega)

end StrideConvergence

/-! ### Active `Fin 2` non-vacuity witnesses -/

section FinTwoStrideWitnesses

private lemma finTwo_traceOp_diag (a d : ℝ) :
    sdpConstraintOp finTwoTraceFamily
        (a • Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 +
          d • Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1) =
      (!₂[a + d] : EuclideanSpace ℝ (Fin 1)) := by
  ext i; fin_cases i
  simp only [sdpConstraintOp_ofLp_apply, finTwoTraceFamily_apply, inner_add_left, inner_add_right,
    inner_smul_right, Matrix.SymmFrobenius.inner_symmSingle_self_left,
    Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Fin.reduceEq, and_self, or_self, ↓reduceIte,
    mul_one, add_zero, zero_add]
  rfl

private lemma finTwo_adjoint_apply (t : ℝ) :
    (sdpConstraintOp finTwoTraceFamily).adjoint (!₂[t] : EuclideanSpace ℝ (Fin 1)) =
      t • (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 +
        Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1) := by
  rw [adjoint_sdpConstraintOp, Fin.sum_univ_one, finTwoTraceFamily_apply]; rfl

private lemma finTwo_norm_finOne (a : ℝ) : ‖(!₂[a] : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma finTwo_inner_e0_e1 :
    inner ℝ (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0)
      (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1) = 0 := by
  simp only [Matrix.SymmFrobenius.inner_symmSingle_self_left,
    Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; norm_num

private lemma finTwo_inner_C_e0 :
    inner ℝ finTwoDiagCost (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0) = 1 := by
  rw [inner_finTwoDiagCost_left]; simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]

private lemma finTwo_inner_C_e1 :
    inner ℝ finTwoDiagCost (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1) = 2 := by
  rw [inner_finTwoDiagCost_left]; simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]

private lemma finTwo_e0_ne_e1 :
    Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 ≠
      Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1 := fun heq ↦ by
  have h00 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 0 0) heq
  simp only [Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at h00; norm_num at h00

private lemma finTwo_e0_feasible :
    Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 ∈
      (ProperCone.psdCone (Fin 2)).primalFeasible
        (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1)) :=
  ProperCone.mem_primalFeasible_iff.mpr
    ⟨ProperCone.symmSingle_self_mem_psdCone 0, by simpa using finTwo_traceOp_diag 1 0⟩

private lemma finTwo_e1_feasible :
    Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1 ∈
      (ProperCone.psdCone (Fin 2)).primalFeasible
        (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1)) :=
  ProperCone.mem_primalFeasible_iff.mpr
    ⟨ProperCone.symmSingle_self_mem_psdCone 1, by simpa using finTwo_traceOp_diag 0 1⟩

private lemma finTwo_step_const_e0 (σ : ℝ) :
    IsIpgmStep (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1))
      finTwoDiagCost σ 0
      (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0)
      (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0)
      (!₂[1] : EuclideanSpace ℝ (Fin 1))
      (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1) := by
  rw [isIpgmStep_iff]
  refine ⟨ProperCone.symmSingle_self_mem_psdCone 0, ProperCone.symmSingle_self_mem_psdCone 1,
    ?_, ?_, finTwo_inner_e0_e1⟩
  · rw [(ProperCone.mem_primalFeasible_iff.mp finTwo_e0_feasible).2, sub_self, norm_zero]
  · rw [finTwo_adjoint_apply, finTwoDiagCost_def, sub_self, smul_zero, sub_zero]; module

private lemma finTwo_step_diag_interior {a d a₀ d₀ σ μ : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hsum : a + d = 1)
    (h0 : μ - 1 = (1 / σ) * (a - a₀)) (h1 : μ - 2 = (1 / σ) * (d - d₀)) :
    IsIpgmStep (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1))
      finTwoDiagCost σ 0
      (a₀ • Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 +
        d₀ • Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1)
      (a • Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 +
        d • Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1)
      (!₂[μ] : EuclideanSpace ℝ (Fin 1)) 0 := by
  let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  rw [isIpgmStep_iff]
  refine ⟨(ProperCone.psdCone (Fin 2)).add_mem
      ((ProperCone.psdCone (Fin 2)).smul_mem (ProperCone.symmSingle_self_mem_psdCone 0) ha)
      ((ProperCone.psdCone (Fin 2)).smul_mem (ProperCone.symmSingle_self_mem_psdCone 1) hd),
    (ProperCone.psdCone (Fin 2)).zero_mem, ?_, ?_, inner_zero_right _⟩
  · rw [finTwo_traceOp_diag, hsum, sub_self, norm_zero]
  · rw [finTwo_adjoint_apply, finTwoDiagCost_def]
    change μ • (E₀ + E₁) + 0 - (E₀ + (2 : ℝ) • E₁) -
      (1 / σ) • ((a • E₀ + d • E₁) - (a₀ • E₀ + d₀ • E₁)) = 0
    have hEq : μ • (E₀ + E₁) + 0 - (E₀ + (2 : ℝ) • E₁) -
        (1 / σ) • ((a • E₀ + d • E₁) - (a₀ • E₀ + d₀ • E₁)) =
        ((μ - 1) - (1 / σ) * (a - a₀)) • E₀ + ((μ - 2) - (1 / σ) * (d - d₀)) • E₁ := by module
    rw [hEq, h0, h1, sub_self, sub_self, zero_smul, zero_smul, add_zero]

private lemma finTwo_strideAccelCand_e0 (XBar : Matrix.SymmFrobenius (Fin 2)) :
    strideAccelCand 1 (fun _ _ ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) id
        (fun x ↦ inner ℝ finTwoDiagCost (strideLift id x)) id XBar =
      Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 := by
  have hbest : strideBestHyp 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
        inner ℝ finTwoDiagCost (strideLift id x))
      (fun _ : Fin 1 ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) = !₂[1, 0] := by
    obtain ⟨_, hi⟩ := strideBestHyp_mem_range 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ finTwoDiagCost (strideLift id x))
      (fun _ : Fin 1 ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
    exact hi.symm
  rw [strideAccelCand_apply]; dsimp only [id_eq]; rw [hbest]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]

private lemma finTwo_accepts_singleton_one
    {εTol : ℝ} {X₀ : Matrix.SymmFrobenius (Fin 2)}
    {XBar XHat : ℕ → Matrix.SymmFrobenius (Fin 2)}
    (hAcc1 : StrideAccepts (sdpConstraintOp finTwoTraceFamily)
      (!₂[1] : EuclideanSpace ℝ (Fin 1)) finTwoDiagCost εTol
      (strideVerts (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1))
        finTwoDiagCost εTol X₀ XBar XHat 0) (XBar 1) (XHat 1))
    (hRej : ∀ k : ℕ, 2 ≤ k → ¬ StrideAccepts (sdpConstraintOp finTwoTraceFamily)
      (!₂[1] : EuclideanSpace ℝ (Fin 1)) finTwoDiagCost εTol
      (strideVerts (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1))
        finTwoDiagCost εTol X₀ XBar XHat (k - 1)) (XBar k) (XHat k)) :
    strideAcceptIndices (sdpConstraintOp finTwoTraceFamily)
      (!₂[1] : EuclideanSpace ℝ (Fin 1)) finTwoDiagCost εTol X₀ XBar XHat = {1} := by
  ext k; simp only [mem_strideAcceptIndices_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hk1, hAcc⟩ ↦ by by_contra hne1; exact hRej k (by omega) hAcc,
    fun hk ↦ by subst hk; exact ⟨le_rfl, hAcc1⟩⟩

private lemma finTwo_strideVerts_const_of_ge_one
    {εTol : ℝ} {X₀ : Matrix.SymmFrobenius (Fin 2)}
    {XBar XHat : ℕ → Matrix.SymmFrobenius (Fin 2)}
    {V₁ : Finset (Matrix.SymmFrobenius (Fin 2))}
    (hV1 : strideVerts (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1))
      finTwoDiagCost εTol X₀ XBar XHat 1 = V₁)
    (hRej : ∀ k : ℕ, 2 ≤ k → ¬ StrideAccepts (sdpConstraintOp finTwoTraceFamily)
      (!₂[1] : EuclideanSpace ℝ (Fin 1)) finTwoDiagCost εTol
      (strideVerts (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1))
        finTwoDiagCost εTol X₀ XBar XHat (k - 1)) (XBar k) (XHat k)) :
    ∀ k : ℕ, 1 ≤ k →
      strideVerts (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1))
        finTwoDiagCost εTol X₀ XBar XHat k = V₁ := by
  intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero => simpa using hV1
  | succ d ih =>
      have hrej := hRej (1 + d + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hrej
      rw [show 1 + (d + 1) = 1 + d + 1 by omega, strideVerts_succ_of_not_accepts hrej]
      exact ih

/-- Active `Fin 2` STRIDE witness with a feasible suboptimal initialization `X 0 = E₁₁`
(`cost = 2`): at `k = 1`, the projected iterate `XBar 1 = (1 / 2) • (E₀₀ + E₁₁)` has cost `3 / 2`,
the lifted candidate `XHat 1 = E₀₀` (from `strideAccelCand`) is strictly accepted
(`1 ∈ strideAcceptIndices`, `V = {E₀₀, E₁₁}`, `|V| = 2`), and for all `k ≥ 2` no further
acceptance occurs and both `XBar k` and `X k` equal `E₀₀` with objective value `1`. -/
theorem finTwo_stride_with_acceptance_witness :
    let A := sdpConstraintOp finTwoTraceFamily; let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let C := finTwoDiagCost
    let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    ∃ (σ ε : ℕ → ℝ) (εTol : ℝ) (X XBar XHat : ℕ → Matrix.SymmFrobenius (Fin 2))
      (y : ℕ → EuclideanSpace ℝ (Fin 1)) (S : ℕ → Matrix.SymmFrobenius (Fin 2)),
      IsStrideSeq A b C σ ε εTol X XBar XHat y S ∧ (∀ k, ‖y k‖ ≤ 2) ∧ IsSdpKKT A b C E₀ b E₁ ∧
      X 0 = E₁ ∧ inner ℝ C (XBar 1) > 1 ∧
      (∀ k, XHat k = strideAccelCand 1
        (fun _ _ ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) id
        (fun x ↦ inner ℝ C (strideLift id x)) id (XBar k)) ∧
      1 ∈ strideAcceptIndices A b C εTol (X 0) XBar XHat ∧
      strideAcceptIndices A b C εTol (X 0) XBar XHat = {1} ∧
      strideAllVerts A b C εTol (X 0) XBar XHat = {E₀, E₁} ∧
      (∀ k, 1 ≤ k → (strideVerts A b C εTol (X 0) XBar XHat k).card = 2) ∧
      (∀ k, 2 ≤ k → XBar k = E₀ ∧ X k = E₀) ∧
      Tendsto (fun k ↦ inner ℝ C (XBar k)) atTop (𝓝 1) := by
  classical
  let A := sdpConstraintOp finTwoTraceFamily; let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let C := finTwoDiagCost
  let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let σ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ((k : ℝ) + 1)
  let ε : ℕ → ℝ := fun _ ↦ 0; let εTol : ℝ := 1 / 4
  let X : ℕ → Matrix.SymmFrobenius (Fin 2) := fun | 0 => E₁ | _ + 1 => E₀
  let XBar : ℕ → Matrix.SymmFrobenius (Fin 2) :=
    fun | 0 => E₁ | 1 => (1 / 2 : ℝ) • E₀ + (1 / 2 : ℝ) • E₁ | _ + 2 => E₀
  let XHat : ℕ → Matrix.SymmFrobenius (Fin 2) := fun _ ↦ E₀
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun | 0 => b | 1 => !₂[3 / 2] | _ + 2 => b
  let S : ℕ → Matrix.SymmFrobenius (Fin 2) := fun | 0 => E₁ | 1 => 0 | _ + 2 => E₁
  have hCBar1 : inner ℝ C (XBar 1) = 3 / 2 := by
    change inner ℝ finTwoDiagCost ((1 / 2 : ℝ) • E₀ + (1 / 2 : ℝ) • E₁) = 3 / 2
    rw [inner_add_right, inner_smul_right, inner_smul_right, finTwo_inner_C_e0, finTwo_inner_C_e1]
    norm_num
  have hV0 : strideVerts A b C εTol (X 0) XBar XHat 0 = {E₁} :=
    strideInitVerts_of_mem finTwo_e1_feasible
  have hAcc1 : StrideAccepts A b C εTol
      (strideVerts A b C εTol (X 0) XBar XHat 0) (XBar 1) (XHat 1) := by
    rw [hV0, strideAccepts_iff]
    refine ⟨finTwo_e0_feasible, ?_, fun Z hZ ↦ ?_⟩
    · change inner ℝ finTwoDiagCost E₀ < inner ℝ C (XBar 1) - (1 / 4 : ℝ)
      rw [finTwo_inner_C_e0, hCBar1]; norm_num
    · rw [Finset.mem_singleton.mp hZ]
      change inner ℝ finTwoDiagCost E₀ < inner ℝ finTwoDiagCost E₁ - (1 / 4 : ℝ)
      rw [finTwo_inner_C_e0, finTwo_inner_C_e1]; norm_num
  have hV1 : strideVerts A b C εTol (X 0) XBar XHat 1 = {E₀, E₁} := by
    rw [strideVerts_succ_of_accepts hAcc1, hV0]
  have hRej_ge2 : ∀ k : ℕ, 2 ≤ k →
      ¬ StrideAccepts A b C εTol
        (strideVerts A b C εTol (X 0) XBar XHat (k - 1)) (XBar k) (XHat k) := by
    intro k hk hAcc
    have hBar_eq : XBar k = E₀ := by
      cases k with | zero => omega | succ k' => cases k' with | zero => omega | succ _ => rfl
    have hlt := hAcc.2.1; rw [hBar_eq] at hlt
    change inner ℝ C E₀ < inner ℝ C E₀ - (1 / 4 : ℝ) at hlt; linarith
  have hV_ge1 := finTwo_strideVerts_const_of_ge_one hV1 hRej_ge2
  have hseq : IsStrideSeq A b C σ ε εTol X XBar XHat y S := by
    refine ⟨ProperCone.symmSingle_self_mem_psdCone 1, ProperCone.symmSingle_self_mem_psdCone 1,
      by dsimp only [σ]; norm_num,
      fun a c hac ↦ by dsimp only [σ]; linarith [Nat.cast_le (α := ℝ).mpr hac],
      fun _ ↦ le_rfl, by simp [ε], by dsimp only [εTol]; norm_num, ?_, ?_⟩
    · intro k hk
      match k with
      | 0 => omega
      | 1 =>
          have hσ1 : σ 1 = 1 := by dsimp only [σ]; norm_num
          have hstep := finTwo_step_diag_interior (a := 1 / 2) (d := 1 / 2) (a₀ := 0) (d₀ := 1)
            (σ := σ 1) (μ := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
            (by rw [hσ1]; norm_num) (by rw [hσ1]; norm_num)
          rw [zero_smul, one_smul, zero_add] at hstep
          exact hstep
      | m + 2 => exact finTwo_step_const_e0 (σ (m + 2))
    · intro k hk
      match k with
      | 0 => omega | 1 => exact Or.inl ⟨hAcc1, rfl⟩
      | m + 2 => exact Or.inr ⟨hRej_ge2 (m + 2) (by omega), rfl⟩
  have hy_bdd : ∀ k, ‖y k‖ ≤ 2 := fun k ↦ by
    match k with
    | 0 => change ‖(!₂[1] : EuclideanSpace ℝ (Fin 1))‖ ≤ 2; rw [finTwo_norm_finOne]; norm_num
    | 1 => change ‖(!₂[3 / 2] : EuclideanSpace ℝ (Fin 1))‖ ≤ 2; rw [finTwo_norm_finOne]; norm_num
    | _ + 2 => change ‖(!₂[1] : EuclideanSpace ℝ (Fin 1))‖ ≤ 2; rw [finTwo_norm_finOne]; norm_num
  have hAccSet := finTwo_accepts_singleton_one hAcc1 hRej_ge2
  have hAllVerts : strideAllVerts A b C εTol (X 0) XBar XHat = {E₀, E₁} := by
    ext Z; simp only [mem_strideAllVerts_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => rw [hV0, Finset.mem_singleton] at hk; exact Or.inr hk
      | succ k' =>
          rw [hV_ge1 (k' + 1) (Nat.succ_pos k'), Finset.mem_insert, Finset.mem_singleton] at hk
          exact hk
    · intro hZ; refine ⟨1, ?_⟩; rw [hV1, Finset.mem_insert, Finset.mem_singleton]; exact hZ
  have hcard2 : ∀ k, 1 ≤ k → (strideVerts A b C εTol (X 0) XBar XHat k).card = 2 := fun k hk ↦ by
    rw [hV_ge1 k hk, Finset.card_pair finTwo_e0_ne_e1]
  have hconv := (thm_ipgmnlp hseq finTwo_sdp_kkt_and_slater_witness.2.2.2.1 hy_bdd).1
  rw [finTwo_inner_C_e0] at hconv
  refine ⟨σ, ε, εTol, X, XBar, XHat, y, S, hseq, hy_bdd,
    finTwo_sdp_kkt_and_slater_witness.2.2.2.1, rfl, by linarith,
    fun k ↦ (finTwo_strideAccelCand_e0 (XBar k)).symm,
    by rw [hAccSet]; exact Set.mem_singleton 1, hAccSet, hAllVerts, hcard2, ?_, hconv⟩
  intro k hk; match k with | 0 => omega | 1 => omega | _ + 2 => exact ⟨rfl, rfl⟩

/-- Active `Fin 2` STRIDE witness with an infeasible initialization `X 0 = 0`
(`strideInitVerts = ∅`): at `k = 1`, the projected iterate `XBar 1 = (3 / 4) • E₀₀ + (1 / 4) • E₁₁`
has cost `5 / 4`, the lifted candidate `XHat 1 = E₀₀` is accepted into the initially empty vertex
set (`1 ∈ strideAcceptIndices`, `V = {E₀₀}`), and for all `k ≥ 2` no further acceptance occurs and
the sequence converges to the optimal objective value `1`. -/
theorem finTwo_stride_empty_init_witness :
    let A := sdpConstraintOp finTwoTraceFamily; let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let C := finTwoDiagCost
    let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    ∃ (σ ε : ℕ → ℝ) (εTol : ℝ) (X XBar XHat : ℕ → Matrix.SymmFrobenius (Fin 2))
      (y : ℕ → EuclideanSpace ℝ (Fin 1)) (S : ℕ → Matrix.SymmFrobenius (Fin 2)),
      IsStrideSeq A b C σ ε εTol X XBar XHat y S ∧ (∀ k, ‖y k‖ ≤ 3) ∧ IsSdpKKT A b C E₀ b E₁ ∧
      X 0 ∉ (ProperCone.psdCone (Fin 2)).primalFeasible A b ∧
      strideInitVerts A b (X 0) = ∅ ∧
      1 ∈ strideAcceptIndices A b C εTol (X 0) XBar XHat ∧
      strideAcceptIndices A b C εTol (X 0) XBar XHat = {1} ∧
      strideAllVerts A b C εTol (X 0) XBar XHat = {E₀} ∧
      Tendsto (fun k ↦ inner ℝ C (XBar k)) atTop (𝓝 1) := by
  classical
  let A := sdpConstraintOp finTwoTraceFamily; let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let C := finTwoDiagCost
  let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let σ : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * ((k : ℝ) + 1)
  let ε : ℕ → ℝ := fun _ ↦ 0; let εTol : ℝ := 1 / 8
  let X : ℕ → Matrix.SymmFrobenius (Fin 2) := fun | 0 => 0 | _ + 1 => E₀
  let XBar : ℕ → Matrix.SymmFrobenius (Fin 2) :=
    fun | 0 => 0 | 1 => (3 / 4 : ℝ) • E₀ + (1 / 4 : ℝ) • E₁ | _ + 2 => E₀
  let XHat : ℕ → Matrix.SymmFrobenius (Fin 2) := fun _ ↦ E₀
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun | 0 => b | 1 => !₂[5 / 2] | _ + 2 => b
  let S : ℕ → Matrix.SymmFrobenius (Fin 2) := fun | 0 => E₁ | 1 => 0 | _ + 2 => E₁
  have h0_not_feas : (0 : Matrix.SymmFrobenius (Fin 2)) ∉
      (ProperCone.psdCone (Fin 2)).primalFeasible A b := fun hmem ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
      (ProperCone.mem_primalFeasible_iff.mp hmem).2
    rw [map_zero] at h0
    simp only [b, WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero, zero_ne_one] at h0
  have hCBar1 : inner ℝ C (XBar 1) = 5 / 4 := by
    change inner ℝ finTwoDiagCost ((3 / 4 : ℝ) • E₀ + (1 / 4 : ℝ) • E₁) = 5 / 4
    rw [inner_add_right, inner_smul_right, inner_smul_right, finTwo_inner_C_e0, finTwo_inner_C_e1]
    norm_num
  have hInitEmpty : strideInitVerts A b (X 0) = ∅ := strideInitVerts_of_not_mem h0_not_feas
  have hV0 : strideVerts A b C εTol (X 0) XBar XHat 0 = ∅ := hInitEmpty
  have hAcc1 : StrideAccepts A b C εTol
      (strideVerts A b C εTol (X 0) XBar XHat 0) (XBar 1) (XHat 1) := by
    rw [hV0, strideAccepts_empty_iff]
    refine ⟨finTwo_e0_feasible, ?_⟩
    change inner ℝ finTwoDiagCost E₀ < inner ℝ C (XBar 1) - (1 / 8 : ℝ)
    rw [finTwo_inner_C_e0, hCBar1]; norm_num
  have hV1 : strideVerts A b C εTol (X 0) XBar XHat 1 = {E₀} := by
    rw [strideVerts_succ_of_accepts hAcc1, hV0]; simp [XHat]
  have hRej_ge2 : ∀ k : ℕ, 2 ≤ k →
      ¬ StrideAccepts A b C εTol
        (strideVerts A b C εTol (X 0) XBar XHat (k - 1)) (XBar k) (XHat k) := by
    intro k hk hAcc
    have hBar_eq : XBar k = E₀ := by
      cases k with | zero => omega | succ k' => cases k' with | zero => omega | succ _ => rfl
    have hlt := hAcc.2.1; rw [hBar_eq] at hlt
    change inner ℝ C E₀ < inner ℝ C E₀ - (1 / 8 : ℝ) at hlt; linarith
  have hV_ge1 := finTwo_strideVerts_const_of_ge_one hV1 hRej_ge2
  have hseq : IsStrideSeq A b C σ ε εTol X XBar XHat y S := by
    refine ⟨(ProperCone.psdCone (Fin 2)).zero_mem, ProperCone.symmSingle_self_mem_psdCone 1,
      by dsimp only [σ]; norm_num,
      fun a c hac ↦ by dsimp only [σ]; linarith [Nat.cast_le (α := ℝ).mpr hac],
      fun _ ↦ le_rfl, by simp [ε], by dsimp only [εTol]; norm_num, ?_, ?_⟩
    · intro k hk
      match k with
      | 0 => omega
      | 1 =>
          have hσ1 : σ 1 = 1 / 2 := by dsimp only [σ]; norm_num
          have hstep := finTwo_step_diag_interior (a := 3 / 4) (d := 1 / 4) (a₀ := 0) (d₀ := 0)
            (σ := σ 1) (μ := 5 / 2) (by norm_num) (by norm_num) (by norm_num)
            (by rw [hσ1]; norm_num) (by rw [hσ1]; norm_num)
          rw [zero_smul, zero_smul, add_zero] at hstep
          exact hstep
      | m + 2 => exact finTwo_step_const_e0 (σ (m + 2))
    · intro k hk
      match k with
      | 0 => omega | 1 => exact Or.inl ⟨hAcc1, rfl⟩
      | m + 2 => exact Or.inr ⟨hRej_ge2 (m + 2) (by omega), rfl⟩
  have hy_bdd : ∀ k, ‖y k‖ ≤ 3 := fun k ↦ by
    match k with
    | 0 => change ‖(!₂[1] : EuclideanSpace ℝ (Fin 1))‖ ≤ 3; rw [finTwo_norm_finOne]; norm_num
    | 1 => change ‖(!₂[5 / 2] : EuclideanSpace ℝ (Fin 1))‖ ≤ 3; rw [finTwo_norm_finOne]; norm_num
    | _ + 2 => change ‖(!₂[1] : EuclideanSpace ℝ (Fin 1))‖ ≤ 3; rw [finTwo_norm_finOne]; norm_num
  have hAccSet := finTwo_accepts_singleton_one hAcc1 hRej_ge2
  have hAllVerts : strideAllVerts A b C εTol (X 0) XBar XHat = {E₀} := by
    ext Z; simp only [mem_strideAllVerts_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => rw [hV0] at hk; exact absurd hk (Finset.notMem_empty Z)
      | succ k' => rw [hV_ge1 (k' + 1) (Nat.succ_pos k'), Finset.mem_singleton] at hk; exact hk
    · rintro rfl; refine ⟨1, ?_⟩; rw [hV1]; exact Finset.mem_singleton_self E₀
  have hconv := (thm_ipgmnlp hseq finTwo_sdp_kkt_and_slater_witness.2.2.2.1 hy_bdd).1
  rw [finTwo_inner_C_e0] at hconv
  exact ⟨σ, ε, εTol, X, XBar, XHat, y, S, hseq, hy_bdd,
    finTwo_sdp_kkt_and_slater_witness.2.2.2.1, h0_not_feas, hInitEmpty,
    by rw [hAccSet]; exact Set.mem_singleton 1, hAccSet, hAllVerts, hconv⟩

end FinTwoStrideWitnesses

end Papers.arxiv_2105_14033
