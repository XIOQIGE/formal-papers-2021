module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Jian Chen, Yuanwei Liu,
   Qingqing Wu, Bingtao He, Long Yang, "On the Secrecy Design of STAR-RIS assisted Uplink NOMA
   Networks", arXiv:2111.02642 (v1), https://arxiv.org/abs/2111.02642. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2111_02642.BeamformingLift
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# DC Spectral-Norm Rank-One Relaxation and Dinkelbach Convex Subproblem

Formalization of the difference-of-convex (DC) spectral-norm characterization of rank-one positive
semidefinite matrices, the DC penalty relaxation, the Dinkelbach convex rank-relaxed beamforming
subproblem `(21)`–`(24d)`, rank-one extraction back to full-CSI feasibility, and joint convexity
(Remark 2). Appendix A KKT rank analysis and the rank-two counterexample are formalized in
`Papers/arxiv_2111_02642/KktRankAnalysis.lean`.

## Main declarations

- `Papers.arxiv_2111_02642.l2OpNorm_posSemidef_eq_sup_eigenvalues`,
  `Papers.arxiv_2111_02642.l2OpNorm_le_trace_re_of_posSemidef`,
  `Papers.arxiv_2111_02642.posSemidef_rank_one_iff_trace_eq_l2OpNorm`,
  `Papers.arxiv_2111_02642.posSemidef_dcPenalty_nonneg`,
  `Papers.arxiv_2111_02642.posSemidef_rank_one_of_dcPenalty_nonpos`: DC spectral-norm
  rank-one characterization and penalty relaxation.
- `Papers.arxiv_2111_02642.ScaIterationPoint`, `Papers.arxiv_2111_02642.RankRelaxedSolution`,
  `Papers.arxiv_2111_02642.eveGainLiftedI`, `Papers.arxiv_2111_02642.eveGainLiftedO`,
  `Papers.arxiv_2111_02642.eveSnrLiftedI`, `Papers.arxiv_2111_02642.eveSnrLiftedO`,
  `Papers.arxiv_2111_02642.IsRankRelaxedFeasible`,
  `Papers.arxiv_2111_02642.rankRelaxedObjective`,
  `Papers.arxiv_2111_02642.dinkelbach_fractional_ge_of_feasible`,
  `Papers.arxiv_2111_02642.dinkelbach_fractional_gt_of_xi_pos`,
  `Papers.arxiv_2111_02642.dinkelbach_rank_one_feasible_to_fullCsi`,
  `Papers.arxiv_2111_02642.RankRelaxedTuple`,
  `Papers.arxiv_2111_02642.convex_isRankRelaxedFeasible`,
  `Papers.arxiv_2111_02642.concaveOn_rankRelaxedObjective`: Dinkelbach rank-relaxed
  subproblem, fractional optimality properties, rank-one recovery, and Remark 2 convexity.

## Source correspondence

`arXiv:2111.02642v1` (`STAR_NOMA_PLS_arxiv.tex`), Section III-A
(`STAR_NOMA_PLS_arxiv.tex:229-372`, eqs. `(11c)`–`(15)`, `(21)`–`(24d)`, and Remark 2).

## Formalization Notes

1. `STAR_NOMA_PLS_arxiv.tex:322, 351` (eqs. `(21)` and `(24d)`): the printed lower-bound gain
   $\mathfrak{T}_{\mathrm{I},\mathrm{r}}^{\mathrm{lower}}$ carries subscript $\mathrm{r}$ instead
   of $\mathrm{t}$ ($\mathfrak{T}_{\mathrm{I},\mathrm{t}}^{\mathrm{lower}}$), corresponding to
   `sol.tLowI` in `IsRankRelaxedFeasible`.
2. `STAR_NOMA_PLS_arxiv.tex:364-366` (Lemma 2): the claim that any optimal receive beamforming
   matrix $\mathbf{W}^*$ of `(24)` always satisfies $\mathrm{rank}(\mathbf{W}^*) = 1$ fails when
   the top eigenvalue of the dual multiplier matrix $\bm{\Lambda}$ has multiplicity greater than
   $1$; see `KktRankAnalysis.lean`.
-/

public section
noncomputable section

open scoped BigOperators ComplexOrder Matrix InnerProductSpace

namespace Papers.arxiv_2111_02642

/-! ### DC spectral-norm rank-one characterization and penalty relaxation -/

section SpectralRankOne

open scoped Matrix.Norms.L2Operator

private lemma l2OpNorm_unitary_le_one {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ‖(U : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
  have hsq : ‖(U : Matrix (Fin N) (Fin N) ℂ)‖ * ‖(U : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
    have hmul : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := U.2.1
    rw [hmul]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hzero : (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero]; norm_num
    · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      rw [norm_one]
  nlinarith [norm_nonneg (U : Matrix (Fin N) (Fin N) ℂ)]

private lemma l2OpNorm_conjStarAlgAut_unitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) U A‖ = ‖A‖ := by
  have hle : ∀ (V : Matrix.unitaryGroup (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ),
      ‖Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) V B‖ ≤ ‖B‖ := fun V B ↦ by
    rw [Unitary.conjStarAlgAut_apply]
    have hV : ‖(V : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := l2OpNorm_unitary_le_one V
    have hVs : ‖star (V : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
      rwa [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    calc
      ‖(V : Matrix (Fin N) (Fin N) ℂ) * B * star (V : Matrix (Fin N) (Fin N) ℂ)‖
        ≤ ‖(V : Matrix (Fin N) (Fin N) ℂ) * B‖ * ‖star (V : Matrix (Fin N) (Fin N) ℂ)‖ :=
            Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(V : Matrix (Fin N) (Fin N) ℂ)‖ * ‖B‖) * ‖star (V : Matrix (Fin N) (Fin N) ℂ)‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖B‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hV (norm_nonneg B)) hVs (norm_nonneg _)
              (by positivity)
      _ = ‖B‖ := by ring
  refine le_antisymm (hle U A) ?_
  have hinv := hle (star U) (Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) U A)
  rw [← Unitary.conjStarAlgAut_mul_apply] at hinv
  simpa [Unitary.coe_star_mul_self] using hinv

/-- Spectral norm of a positive semidefinite matrix equals the real supremum of its eigenvalues
(zero when $N = 0$). -/
theorem l2OpNorm_posSemidef_eq_sup_eigenvalues {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U.PosSemidef) :
    ‖U‖ = ((Finset.univ.sup fun i : Fin N ↦
      (⟨hU.1.eigenvalues i, hU.eigenvalues_nonneg i⟩ : NNReal) : NNReal) : ℝ) := by
  have hspec := hU.1.spectral_theorem
  conv_lhs => rw [hspec]
  rw [l2OpNorm_conjStarAlgAut_unitary, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  apply Subtype.ext
  change ‖(RCLike.ofReal (hU.1.eigenvalues i) : ℂ)‖ = hU.1.eigenvalues i
  rw [RCLike.norm_ofReal, abs_of_nonneg (hU.eigenvalues_nonneg i)]

private lemma posSemidef_trace_re_eq_sum_eigenvalues {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U.PosSemidef) : U.trace.re = ∑ i : Fin N, hU.1.eigenvalues i := by
  simpa using congrArg Complex.re hU.1.trace_eq_sum_eigenvalues

/-- Spectral norm of a positive semidefinite matrix is bounded above by its real trace. -/
theorem l2OpNorm_le_trace_re_of_posSemidef {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U.PosSemidef) : ‖U‖ ≤ U.trace.re := by
  rw [l2OpNorm_posSemidef_eq_sup_eigenvalues hU, posSemidef_trace_re_eq_sum_eigenvalues hU]
  have hle : (Finset.univ.sup fun i : Fin N ↦
      (⟨hU.1.eigenvalues i, hU.eigenvalues_nonneg i⟩ : NNReal)) ≤
      ⟨∑ j : Fin N, hU.1.eigenvalues j, Finset.sum_nonneg fun j _ ↦ hU.eigenvalues_nonneg j⟩ :=
    Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp
      (Finset.single_le_sum (fun j _ ↦ hU.eigenvalues_nonneg j) (Finset.mem_univ i))
  exact NNReal.coe_le_coe.mpr hle

/-- DC spectral-norm rank-one characterization: a nonzero positive semidefinite matrix
$\mathbf{U} \succeq \mathbf{0}$ satisfies $\mathrm{rank}(\mathbf{U}) = 1$ if and only if
$\mathrm{Re}(\mathrm{Tr}(\mathbf{U})) = \|\mathbf{U}\|_2$. -/
theorem posSemidef_rank_one_iff_trace_eq_l2OpNorm {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U.PosSemidef) (hUne : U ≠ 0) : U.rank = 1 ↔ U.trace.re = ‖U‖ := by
  have hex : ∃ i₀ : Fin N, hU.1.eigenvalues i₀ ≠ 0 := by
    by_contra h0; push Not at h0
    exact hUne (hU.1.eigenvalues_eq_zero_iff.mp (funext h0))
  let evNN : Fin N → NNReal := fun i ↦ ⟨hU.1.eigenvalues i, hU.eigenvalues_nonneg i⟩
  constructor
  · intro hr
    have hcard : Fintype.card {i : Fin N // hU.1.eigenvalues i ≠ 0} = 1 := by
      rwa [← hU.1.rank_eq_card_non_zero_eigs]
    have hsub : Subsingleton {i : Fin N // hU.1.eigenvalues i ≠ 0} :=
      Fintype.card_le_one_iff_subsingleton.mp hcard.le
    rcases hex with ⟨i₀, hi₀⟩
    have hsum : ∑ i : Fin N, hU.1.eigenvalues i = hU.1.eigenvalues i₀ := by
      rw [Finset.sum_eq_single i₀]
      · intro i _ hne; by_contra hnz
        exact hne (congrArg Subtype.val (hsub.elim ⟨i, hnz⟩ ⟨i₀, hi₀⟩))
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    rw [posSemidef_trace_re_eq_sum_eigenvalues hU, hsum,
      l2OpNorm_posSemidef_eq_sup_eigenvalues hU]
    have hsup : Finset.univ.sup evNN = evNN i₀ := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.le_sup (Finset.mem_univ i₀))
      by_cases hi : hU.1.eigenvalues i = 0
      · exact NNReal.coe_le_coe.mp (by
          change hU.1.eigenvalues i ≤ hU.1.eigenvalues i₀
          rw [hi]; exact hU.eigenvalues_nonneg i₀)
      · have heq : i = i₀ := congrArg Subtype.val (hsub.elim ⟨i, hi⟩ ⟨i₀, hi₀⟩)
        subst heq; exact le_rfl
    exact congrArg NNReal.toReal hsup.symm
  · intro heq
    have hneN : Nonempty (Fin N) := ⟨hex.choose⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty evNN
    have hnorm : ‖U‖ = hU.1.eigenvalues i₀ := by
      rw [l2OpNorm_posSemidef_eq_sup_eigenvalues hU]
      exact congrArg NNReal.toReal hi₀
    have hsum_eq : ∑ i : Fin N, hU.1.eigenvalues i = hU.1.eigenvalues i₀ := by
      rw [← posSemidef_trace_re_eq_sum_eigenvalues hU, heq, hnorm]
    have hdiff_zero : ∑ i ∈ Finset.univ.erase i₀, hU.1.eigenvalues i = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ hU.1.eigenvalues (Finset.mem_univ i₀)
      linarith
    have hother : ∀ i : Fin N, i ≠ i₀ → hU.1.eigenvalues i = 0 := fun i hne ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hU.eigenvalues_nonneg j)).mp hdiff_zero i
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
    have hi₀_ne : hU.1.eigenvalues i₀ ≠ 0 := by
      intro h0; rcases hex with ⟨j, hj⟩
      by_cases hji : j = i₀
      · exact hj (hji ▸ h0)
      · exact hj (hother j hji)
    rw [hU.1.rank_eq_card_non_zero_eigs]
    exact Fintype.card_eq_one_iff_nonempty_unique.mpr ⟨⟨⟨i₀, hi₀_ne⟩⟩, fun x ↦ by
      apply Subtype.ext
      change x.1 = i₀
      by_contra hne
      exact x.2 (hother x.1 hne)⟩

private lemma trace_conjTranspose_mul_proj_re {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (u₁ : Fin N → ℂ) :
    (Uᴴ * (1 - Matrix.vecMulVec u₁ (star u₁))).trace.re =
      (Uᴴ).trace.re - (star u₁ ⬝ᵥ (Uᴴ *ᵥ u₁)).re := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    have h : Uᴴ i j * (u₁ j * star (u₁ i)) = star (u₁ i) * (Uᴴ i j * u₁ j) := by ring
    rw [h]

private lemma re_dotProduct_mulVec_le_l2OpNorm {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    {u₁ : Fin N → ℂ} (hu₁ : (∑ n : Fin N, ‖u₁ n‖ ^ 2) = 1) :
    (star u₁ ⬝ᵥ (U *ᵥ u₁)).re ≤ ‖U‖ := by
  let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 u₁
  have hxnorm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [x, hu₁, Real.sqrt_one]
  let T := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin N)) U
  have hquad : star u₁ ⬝ᵥ (U *ᵥ u₁) = ⟪x, T x⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hle : (star u₁ ⬝ᵥ (U *ᵥ u₁)).re ≤ ‖star u₁ ⬝ᵥ (U *ᵥ u₁)‖ := Complex.re_le_norm _
  calc
    (star u₁ ⬝ᵥ (U *ᵥ u₁)).re ≤ ‖⟪x, T x⟫_ℂ‖ := hquad ▸ hle
    _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)
    _ = ‖U‖ := by rw [hxnorm, Matrix.l2_opNorm_toEuclideanCLM]; ring

/-- Nonnegativity of the DC rank-one penalty
$\mathrm{Re}(\mathrm{Tr}(\mathbf{U}^H (\mathbf{I} - \mathbf{u}_1\mathbf{u}_1^H))) \ge 0$
for any positive semidefinite $\mathbf{U}$ and unit vector $\mathbf{u}_1$. -/
theorem posSemidef_dcPenalty_nonneg {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : U.PosSemidef)
    {u₁ : Fin N → ℂ} (hu₁ : (∑ n : Fin N, ‖u₁ n‖ ^ 2) = 1) :
    0 ≤ (Uᴴ * (1 - Matrix.vecMulVec u₁ (star u₁))).trace.re := by
  rw [trace_conjTranspose_mul_proj_re, hU.1.eq]
  have h1 := re_dotProduct_mulVec_le_l2OpNorm U hu₁
  have h2 := l2OpNorm_le_trace_re_of_posSemidef hU
  linarith

private lemma re_dotProduct_unit_vecMulVec_eq_one_imp {N : ℕ} {u v : Fin N → ℂ}
    (hu : (∑ n : Fin N, ‖u n‖ ^ 2) = 1) (hv : (∑ n : Fin N, ‖v n‖ ^ 2) = 1)
    (hnorm : ‖star u ⬝ᵥ v‖ ^ 2 = 1) :
    Matrix.vecMulVec v (star v) = Matrix.vecMulVec u (star u) := by
  let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 u
  let y : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  have hx1 : ‖x‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x, hu]
  have hy1 : ‖y‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [y, hv]
  have hxy_in : ⟪x, y⟫_ℂ = star u ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  let c : ℂ := ⟪x, y⟫_ℂ
  have hc_norm : ‖c‖ ^ 2 = 1 := by dsimp [c]; rw [hxy_in, hnorm]
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]; simp
  have hcstar : star c * c = 1 := by rw [mul_comm, hcc]
  have hinner : ⟪c • x - y, c • x - y⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_left, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, hx1, hy1]
    have hxy : ⟪x, y⟫_ℂ = c := rfl
    have hyx : ⟪y, x⟫_ℂ = star c := by simp [c, inner_conj_symm]
    have hsr : (starRingEnd ℂ) c = star c := rfl
    have h1c : (RCLike.ofReal (1 : ℝ) : ℂ) = 1 := by simp
    rw [hxy, hyx, hsr, h1c, one_pow, mul_one, hcstar, hcc]
    ring
  have hnorm_sq : ‖c • x - y‖ ^ 2 = 0 := by
    have h0 : (‖c • x - y‖ ^ 2 : ℂ) = ⟪c • x - y, c • x - y⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have hre := congrArg Complex.re h0
    rw [hinner, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at hre
    exact hre
  have hdiff0 : c • x - y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (c • x - y)])
  have hy_eq : v = fun n ↦ c * u n := by
    ext n
    have hn := congrFun (congrArg WithLp.ofLp (sub_eq_zero.mp hdiff0)) n
    simpa [x, y] using hn.symm
  ext m₁ m₂
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, hy_eq, star_mul']
  calc
    (c * u m₁) * (star c * star (u m₂)) = (c * star c) * (u m₁ * star (u m₂)) := by ring
    _ = u m₁ * star (u m₂) := by rw [hcc, one_mul]

/-- Vanishing DC penalty extracts a rank-one outer product along $\mathbf{u}_1$: if
$\mathrm{Re}(\mathrm{Tr}(\mathbf{U}^H (\mathbf{I} - \mathbf{u}_1\mathbf{u}_1^H))) \le 0$ for
nonzero $\mathbf{U} \succeq \mathbf{0}$ and unit vector $\mathbf{u}_1$, then
$\mathrm{rank}(\mathbf{U}) = 1$ and $\mathbf{U} = \mathrm{Tr}(\mathbf{U})\,\mathbf{u}_1
\mathbf{u}_1^H$. -/
theorem posSemidef_rank_one_of_dcPenalty_nonpos {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U.PosSemidef) (hUne : U ≠ 0) {u₁ : Fin N → ℂ}
    (hu₁ : (∑ n : Fin N, ‖u₁ n‖ ^ 2) = 1)
    (hpen : (Uᴴ * (1 - Matrix.vecMulVec u₁ (star u₁))).trace.re ≤ 0) :
    U.rank = 1 ∧ U = U.trace • Matrix.vecMulVec u₁ (star u₁) := by
  have hre : (star u₁ ⬝ᵥ (U *ᵥ u₁)).re = U.trace.re := by
    rw [trace_conjTranspose_mul_proj_re, hU.1.eq] at hpen
    have h1 := re_dotProduct_mulVec_le_l2OpNorm U hu₁
    have h2 := l2OpNorm_le_trace_re_of_posSemidef hU
    linarith
  have hnorm_eq : U.trace.re = ‖U‖ := by
    have h1 := re_dotProduct_mulVec_le_l2OpNorm U hu₁
    have h2 := l2OpNorm_le_trace_re_of_posSemidef hU
    linarith
  have hrank : U.rank = 1 := (posSemidef_rank_one_iff_trace_eq_l2OpNorm hU hUne).mpr hnorm_eq
  refine ⟨hrank, ?_⟩
  have hcard : Fintype.card {i : Fin N // hU.1.eigenvalues i ≠ 0} = 1 := by
    rwa [← hU.1.rank_eq_card_non_zero_eigs]
  have hsub : Subsingleton {i : Fin N // hU.1.eigenvalues i ≠ 0} :=
    Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hex : ∃ i₀ : Fin N, hU.1.eigenvalues i₀ ≠ 0 := by
    by_contra h0; push Not at h0
    exact hUne (hU.1.eigenvalues_eq_zero_iff.mp (funext h0))
  rcases hex with ⟨i₀, hi₀⟩
  let U_eig : Matrix (Fin N) (Fin N) ℂ := hU.1.eigenvectorUnitary
  let v₀ : Fin N → ℂ := fun n ↦ U_eig n i₀
  have htr_re : U.trace.re = hU.1.eigenvalues i₀ := by
    rw [posSemidef_trace_re_eq_sum_eigenvalues hU, Finset.sum_eq_single i₀]
    · intro i _ hne; by_contra hnz
      exact hne (congrArg Subtype.val (hsub.elim ⟨i, hnz⟩ ⟨i₀, hi₀⟩))
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  have htr_eq : U.trace = (hU.1.eigenvalues i₀ : ℂ) := by
    apply Complex.ext
    · simpa using htr_re
    · have htr := hU.1.trace_eq_sum_eigenvalues
      simp [htr]
  have hU_eq : U = (hU.1.eigenvalues i₀ : ℂ) • Matrix.vecMulVec v₀ (star v₀) := by
    have hspec := hU.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    conv_lhs => rw [hspec]
    ext m₁ m₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, v₀, U_eig]
    rw [Finset.sum_eq_single i₀]
    · simp [RCLike.ofReal_alg]; ring
    · intro i _ hne
      have heig0 : hU.1.eigenvalues i = 0 := by
        by_contra hnz; exact hne (congrArg Subtype.val (hsub.elim ⟨i, hnz⟩ ⟨i₀, hi₀⟩))
      simp [heig0, RCLike.ofReal_alg]
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  have hv₀_norm : (∑ n : Fin N, ‖v₀ n‖ ^ 2) = 1 := by
    have hnorm := hU.1.eigenvectorBasis.orthonormal.1 i₀
    have hsum : (∑ n : Fin N, ‖v₀ n‖ ^ 2) = ‖hU.1.eigenvectorBasis i₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    rw [hsum, hnorm, one_pow]
  have hquad_re : (star u₁ ⬝ᵥ (U *ᵥ u₁)).re =
      hU.1.eigenvalues i₀ * ‖star u₁ ⬝ᵥ v₀‖ ^ 2 := by
    have hmv : Matrix.vecMulVec v₀ (star v₀) *ᵥ u₁ = (star v₀ ⬝ᵥ u₁) • v₀ := by
      ext m; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hst : star u₁ ⬝ᵥ v₀ = star (star v₀ ⬝ᵥ u₁) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hms : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm_st : ‖star v₀ ⬝ᵥ u₁‖ = ‖star u₁ ⬝ᵥ v₀‖ := by rw [hst, norm_star]
    have hinner : (star v₀ ⬝ᵥ u₁) * (star u₁ ⬝ᵥ v₀) = ((‖star u₁ ⬝ᵥ v₀‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hst]
      rw [hms, hnorm_st]
    have hquad : star u₁ ⬝ᵥ (U *ᵥ u₁) =
        (hU.1.eigenvalues i₀ : ℂ) * ((‖star u₁ ⬝ᵥ v₀‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hU_eq]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hmv, dotProduct_smul, smul_eq_mul,
        hinner]
    rw [hquad, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]
    ring
  have hprod_eq : ‖star u₁ ⬝ᵥ v₀‖ ^ 2 = 1 := by
    have heq' : hU.1.eigenvalues i₀ * ‖star u₁ ⬝ᵥ v₀‖ ^ 2 = hU.1.eigenvalues i₀ := by
      linarith [hquad_re, hre, htr_re]
    exact mul_left_cancel₀ hi₀ (by linarith)
  have hvv : Matrix.vecMulVec v₀ (star v₀) = Matrix.vecMulVec u₁ (star u₁) :=
    re_dotProduct_unit_vecMulVec_eq_one_imp hu₁ hv₀_norm hprod_eq
  rw [htr_eq]
  conv_lhs => rw [hU_eq, hvv]

end SpectralRankOne

/-! ### Dinkelbach rank-relaxed subproblem and Remark 2 convexity -/

section DinkelbachSubproblem

open scoped Matrix.Norms.Frobenius

/-- Fixed local expansion point and algorithmic parameters at an iteration of the inner SCA /
Dinkelbach loop solving the rank-relaxed beamforming subproblem `(24)`. -/
@[ext]
structure ScaIterationPoint (M N : ℕ) where
  /-- Local receive-beamforming matrix $\widetilde{\mathbf{W}} \succeq \mathbf{0}$. -/
  Wtilde : Matrix (Fin M) (Fin M) ℂ
  /-- Local STAR-RIS transmission matrix
  $\widetilde{\mathbf{U}}_{\mathrm{t}} \succeq \mathbf{0}$. -/
  UtTilde : Matrix (Fin N) (Fin N) ℂ
  /-- Local STAR-RIS reflection matrix
  $\widetilde{\mathbf{U}}_{\mathrm{r}} \succeq \mathbf{0}$. -/
  UrTilde : Matrix (Fin N) (Fin N) ℂ
  /-- Leading unit eigenvector $\mathbf{u}_{\mathrm{t},1}$ of
  $\widetilde{\mathbf{U}}_{\mathrm{t}}$. -/
  uT1 : Fin N → ℂ
  /-- Leading unit eigenvector $\mathbf{u}_{\mathrm{r},1}$ of
  $\widetilde{\mathbf{U}}_{\mathrm{r}}$. -/
  uR1 : Fin N → ℂ
  /-- Positive Beck surrogate weight $\varpi_{\mathrm{O},\mathrm{r}} > 0$. -/
  varpiOr : ℝ
  /-- Positive Beck surrogate weight $\varpi_{\mathrm{I},\mathrm{t}} > 0$. -/
  varpiIt : ℝ
  /-- Nonnegative Dinkelbach fractional update parameter $\mu \ge 0$. -/
  μ : ℝ
  /-- Positive DC rank-one penalty scaling factor $\tau > 0$. -/
  τ : ℝ
  /-- Positive semidefiniteness of $\widetilde{\mathbf{W}}$. -/
  Wtilde_psd : Wtilde.PosSemidef
  /-- Positive semidefiniteness of $\widetilde{\mathbf{U}}_{\mathrm{t}}$. -/
  UtTilde_psd : UtTilde.PosSemidef
  /-- Positive semidefiniteness of $\widetilde{\mathbf{U}}_{\mathrm{r}}$. -/
  UrTilde_psd : UrTilde.PosSemidef
  /-- Unit-norm condition $\|\mathbf{u}_{\mathrm{t},1}\|^2 = 1$. -/
  uT1_normSq : (∑ n : Fin N, ‖uT1 n‖ ^ 2) = 1
  /-- Unit-norm condition $\|\mathbf{u}_{\mathrm{r},1}\|^2 = 1$. -/
  uR1_normSq : (∑ n : Fin N, ‖uR1 n‖ ^ 2) = 1
  /-- Strict positivity $\varpi_{\mathrm{O},\mathrm{r}} > 0$. -/
  varpiOr_pos : 0 < varpiOr
  /-- Strict positivity $\varpi_{\mathrm{I},\mathrm{t}} > 0$. -/
  varpiIt_pos : 0 < varpiIt
  /-- Nonnegativity $\mu \ge 0$. -/
  μ_nonneg : 0 ≤ μ
  /-- Strict positivity $\tau > 0$. -/
  τ_pos : 0 < τ

/-- Existence of a `ScaIterationPoint M N` forces at least one STAR-RIS element ($0 < N$). -/
theorem ScaIterationPoint.pos_elements {M N : ℕ} (pt : ScaIterationPoint M N) : 0 < N := by
  by_contra h
  have hN : N = 0 := Nat.eq_zero_of_not_pos h
  subst hN
  have hsum := pt.uT1_normSq
  simp at hsum

/-- Decision variables $(\mathbf{U}_{\mathrm{t}}, \mathbf{U}_{\mathrm{r}}, \mathbf{W},
\mathfrak{T}_{\rho,\mathrm{t}/\mathrm{r}}^{\mathrm{lower}},
\mathfrak{T}_{\rho,\mathrm{t}/\mathrm{r}}^{\mathrm{upper}}, \varphi, \varrho_{\mathrm{t}},
\varrho_{\mathrm{r}}, \xi)$ of the convex rank-relaxed Dinkelbach subproblem `(24)`. -/
@[ext]
structure RankRelaxedSolution (M N : ℕ) where
  /-- Lifted STAR-RIS transmission matrix $\mathbf{U}_{\mathrm{t}} \in \mathbb{C}^{N \times N}$.
  -/
  Ut : Matrix (Fin N) (Fin N) ℂ
  /-- Lifted STAR-RIS reflection matrix $\mathbf{U}_{\mathrm{r}} \in \mathbb{C}^{N \times N}$.
  -/
  Ur : Matrix (Fin N) (Fin N) ℂ
  /-- Lifted BS receive beamforming matrix $\mathbf{W} \in \mathbb{C}^{M \times M}$. -/
  W : Matrix (Fin M) (Fin M) ℂ
  /-- Lower-bound slack $\mathfrak{T}_{\mathrm{I},\mathrm{t}}^{\mathrm{lower}}$. -/
  tLowI : ℝ
  /-- Upper-bound slack $\mathfrak{T}_{\mathrm{I},\mathrm{t}}^{\mathrm{upper}}$. -/
  tUpI : ℝ
  /-- Lower-bound slack $\mathfrak{T}_{\mathrm{O},\mathrm{r}}^{\mathrm{lower}}$. -/
  tLowO : ℝ
  /-- Upper-bound slack $\mathfrak{T}_{\mathrm{O},\mathrm{r}}^{\mathrm{upper}}$. -/
  tUpO : ℝ
  /-- Strong-user SINR lower-bound slack $\varphi$. -/
  φ : ℝ
  /-- DC rank-one penalty slack $\varrho_{\mathrm{t}}$ for $\mathbf{U}_{\mathrm{t}}$. -/
  varrhoT : ℝ
  /-- DC rank-one penalty slack $\varrho_{\mathrm{r}}$ for $\mathbf{U}_{\mathrm{r}}$. -/
  varrhoR : ℝ
  /-- Dinkelbach fractional approximation gap slack $\xi$. -/
  ξ : ℝ

/-- Lifted indoor eavesdropper channel gain
$\mathrm{Re}(\mathrm{Tr}(\mathbf{q}_{\mathrm{E},\mathrm{I}}\mathbf{q}_{\mathrm{E},\mathrm{I}}^H
\mathbf{U}_{\mathrm{t}}))$. -/
def eveGainLiftedI {M N : ℕ} (C : StarRisChannel M N) (Ut : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (Matrix.vecMulVec (cascadedEveVecI C) (star (cascadedEveVecI C)) * Ut).trace.re

/-- Definitional unfolding of `eveGainLiftedI`. -/
theorem eveGainLiftedI_def {M N : ℕ} (C : StarRisChannel M N)
    (Ut : Matrix (Fin N) (Fin N) ℂ) :
    eveGainLiftedI C Ut =
      (Matrix.vecMulVec (cascadedEveVecI C) (star (cascadedEveVecI C)) * Ut).trace.re :=
  by rfl

/-- Nonnegativity of `eveGainLiftedI` when $\mathbf{U}_{\mathrm{t}} \succeq \mathbf{0}$. -/
theorem eveGainLiftedI_nonneg {M N : ℕ} (C : StarRisChannel M N) {Ut : Matrix (Fin N) (Fin N) ℂ}
    (hUt : Ut.PosSemidef) : 0 ≤ eveGainLiftedI C Ut := by
  rw [eveGainLiftedI_def]
  exact posSemidef_trace_mul_re_nonneg (Matrix.posSemidef_vecMulVec_self_star _) hUt

/-- Agreement of `eveGainLiftedI` with `eveGainI` on a rank-one lifted surface. -/
@[simp] theorem eveGainLiftedI_surfaceLiftT {M N : ℕ} (C : StarRisChannel M N)
    (S : StarRisSurface N) : eveGainLiftedI C (surfaceLiftT S) = eveGainI C S := by
  rw [eveGainLiftedI_def, trace_re_cascadedEveVecI_surfaceLiftT C S]

/-- Lifted outdoor eavesdropper channel gain
$\mathrm{Re}(\mathrm{Tr}(\mathbf{q}_{\mathrm{E},\mathrm{O}}\mathbf{q}_{\mathrm{E},\mathrm{O}}^H
\mathbf{U}_{\mathrm{r}}))$. -/
def eveGainLiftedO {M N : ℕ} (C : StarRisChannel M N) (Ur : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (Matrix.vecMulVec (cascadedEveVecO C) (star (cascadedEveVecO C)) * Ur).trace.re

/-- Definitional unfolding of `eveGainLiftedO`. -/
theorem eveGainLiftedO_def {M N : ℕ} (C : StarRisChannel M N)
    (Ur : Matrix (Fin N) (Fin N) ℂ) :
    eveGainLiftedO C Ur =
      (Matrix.vecMulVec (cascadedEveVecO C) (star (cascadedEveVecO C)) * Ur).trace.re :=
  by rfl

/-- Nonnegativity of `eveGainLiftedO` when $\mathbf{U}_{\mathrm{r}} \succeq \mathbf{0}$. -/
theorem eveGainLiftedO_nonneg {M N : ℕ} (C : StarRisChannel M N) {Ur : Matrix (Fin N) (Fin N) ℂ}
    (hUr : Ur.PosSemidef) : 0 ≤ eveGainLiftedO C Ur := by
  rw [eveGainLiftedO_def]
  exact posSemidef_trace_mul_re_nonneg (Matrix.posSemidef_vecMulVec_self_star _) hUr

/-- Agreement of `eveGainLiftedO` with `eveGainO` on a rank-one lifted surface. -/
@[simp] theorem eveGainLiftedO_surfaceLiftR {M N : ℕ} (C : StarRisChannel M N)
    (S : StarRisSurface N) : eveGainLiftedO C (surfaceLiftR S) = eveGainO C S := by
  rw [eveGainLiftedO_def, trace_re_cascadedEveVecO_surfaceLiftR C S]

/-- Lifted indoor eavesdropper SNR $\gamma_{\mathrm{E},\mathrm{I}} =
P_{\mathrm{I}} \mathrm{eveGainLiftedI} / \sigma^2$. -/
def eveSnrLiftedI {M N : ℕ} (C : StarRisChannel M N) (Ut : Matrix (Fin N) (Fin N) ℂ)
    (pI : ℝ) : ℝ :=
  pI * eveGainLiftedI C Ut / C.noiseVar

/-- Definitional unfolding of `eveSnrLiftedI`. -/
theorem eveSnrLiftedI_def {M N : ℕ} (C : StarRisChannel M N) (Ut : Matrix (Fin N) (Fin N) ℂ)
    (pI : ℝ) : eveSnrLiftedI C Ut pI = pI * eveGainLiftedI C Ut / C.noiseVar := by rfl

/-- Nonnegativity of `eveSnrLiftedI` for $P_{\mathrm{I}} \ge 0$ and
$\mathbf{U}_{\mathrm{t}} \succeq \mathbf{0}$. -/
theorem eveSnrLiftedI_nonneg {M N : ℕ} (C : StarRisChannel M N) {Ut : Matrix (Fin N) (Fin N) ℂ}
    {pI : ℝ} (hpI : 0 ≤ pI) (hUt : Ut.PosSemidef) : 0 ≤ eveSnrLiftedI C Ut pI := by
  rw [eveSnrLiftedI_def]
  exact div_nonneg (mul_nonneg hpI (eveGainLiftedI_nonneg C hUt)) C.noiseVar_nonneg

/-- Agreement of `eveSnrLiftedI` with `eveSnrI` on a rank-one lifted surface. -/
@[simp] theorem eveSnrLiftedI_surfaceLiftT {M N : ℕ} (C : StarRisChannel M N)
    (S : StarRisSurface N) (pI : ℝ) :
    eveSnrLiftedI C (surfaceLiftT S) pI = eveSnrI C S pI := by
  rw [eveSnrLiftedI_def, eveGainLiftedI_surfaceLiftT C S, eveSnrI_def]

/-- Lifted outdoor eavesdropper SNR $\gamma_{\mathrm{E},\mathrm{O}} =
P_{\mathrm{O}} \mathrm{eveGainLiftedO} / \sigma^2$. -/
def eveSnrLiftedO {M N : ℕ} (C : StarRisChannel M N) (Ur : Matrix (Fin N) (Fin N) ℂ)
    (pO : ℝ) : ℝ :=
  pO * eveGainLiftedO C Ur / C.noiseVar

/-- Definitional unfolding of `eveSnrLiftedO`. -/
theorem eveSnrLiftedO_def {M N : ℕ} (C : StarRisChannel M N) (Ur : Matrix (Fin N) (Fin N) ℂ)
    (pO : ℝ) : eveSnrLiftedO C Ur pO = pO * eveGainLiftedO C Ur / C.noiseVar := by rfl

/-- Nonnegativity of `eveSnrLiftedO` for $P_{\mathrm{O}} \ge 0$ and
$\mathbf{U}_{\mathrm{r}} \succeq \mathbf{0}$. -/
theorem eveSnrLiftedO_nonneg {M N : ℕ} (C : StarRisChannel M N) {Ur : Matrix (Fin N) (Fin N) ℂ}
    {pO : ℝ} (hpO : 0 ≤ pO) (hUr : Ur.PosSemidef) : 0 ≤ eveSnrLiftedO C Ur pO := by
  rw [eveSnrLiftedO_def]
  exact div_nonneg (mul_nonneg hpO (eveGainLiftedO_nonneg C hUr)) C.noiseVar_nonneg

/-- Agreement of `eveSnrLiftedO` with `eveSnrO` on a rank-one lifted surface. -/
@[simp] theorem eveSnrLiftedO_surfaceLiftR {M N : ℕ} (C : StarRisChannel M N)
    (S : StarRisSurface N) (pO : ℝ) :
    eveSnrLiftedO C (surfaceLiftR S) pO = eveSnrO C S pO := by
  rw [eveSnrLiftedO_def, eveGainLiftedO_surfaceLiftR C S, eveSnrO_def]

/-- Feasibility predicate for the Dinkelbach convex rank-relaxed subproblem `(24)`, collecting
constraints `(11c)`–`(11e)`, `(13)`–`(15)`, `(22)`–`(23)`, `(24c)`–`(24d)`, and slack
nonnegativity. Note that `(24d)` uses `sol.tLowI` (correcting the printed $\mathrm{r}$ subscript
on $\mathfrak{T}_{\mathrm{I},\mathrm{r}}^{\mathrm{lower}}$). -/
def IsRankRelaxedFeasible {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder) (pI pO : ℝ)
    (pt : ScaIterationPoint M N) (sol : RankRelaxedSolution M N) : Prop :=
  sol.W.trace = 1 ∧
    (∀ n : Fin N, (sol.Ut n n + sol.Ur n n).re ≤ 1) ∧
    sol.W.PosSemidef ∧ sol.Ut.PosSemidef ∧ sol.Ur.PosSemidef ∧
    4 * sol.tLowI ≤ polarizationLowerRhs
      ((cascadedLegMatrixI prob.channel)ᴴ * sol.W * cascadedLegMatrixI prob.channel)
      sol.Ut
      ((cascadedLegMatrixI prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixI prob.channel)
      pt.UtTilde ∧
    4 * sol.tLowO ≤ polarizationLowerRhs
      ((cascadedLegMatrixO prob.channel)ᴴ * sol.W * cascadedLegMatrixO prob.channel)
      sol.Ur
      ((cascadedLegMatrixO prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixO prob.channel)
      pt.UrTilde ∧
    polarizationUpperRhs
      ((cascadedLegMatrixI prob.channel)ᴴ * sol.W * cascadedLegMatrixI prob.channel)
      sol.Ut
      ((cascadedLegMatrixI prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixI prob.channel)
      pt.UtTilde ≤ 4 * sol.tUpI ∧
    polarizationUpperRhs
      ((cascadedLegMatrixO prob.channel)ᴴ * sol.W * cascadedLegMatrixO prob.channel)
      sol.Ur
      ((cascadedLegMatrixO prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixO prob.channel)
      pt.UrTilde ≤ 4 * sol.tUpO ∧
    IsConservativeSicFeasible order pI pO sol.tLowI sol.tUpI sol.tLowO sol.tUpO ∧
    IsBeckSlackFeasible order pI pO prob.channel.noiseVar
      sol.tLowI sol.tUpI sol.tLowO sol.tUpO sol.φ pt.varpiOr pt.varpiIt ∧
    (sol.Utᴴ * (1 - Matrix.vecMulVec pt.uT1 (star pt.uT1))).trace.re ≤ sol.varrhoT ∧
    (sol.Urᴴ * (1 - Matrix.vecMulVec pt.uR1 (star pt.uR1))).trace.re ≤ sol.varrhoR ∧
    sol.ξ ≤ 1 + sol.φ - pt.μ * (1 + order.uI * eveSnrLiftedI prob.channel sol.Ut pI +
      order.uO * eveSnrLiftedO prob.channel sol.Ur pO) ∧
    sol.ξ ≤ 1 + order.uI * (pO * sol.tLowO / prob.channel.noiseVar) +
      order.uO * (pI * sol.tLowI / prob.channel.noiseVar) -
      pt.μ * (1 + order.uI * eveSnrLiftedO prob.channel sol.Ur pO +
        order.uO * eveSnrLiftedI prob.channel sol.Ut pI) ∧
    0 ≤ sol.φ ∧ 0 ≤ sol.varrhoT ∧ 0 ≤ sol.varrhoR ∧ 0 ≤ sol.ξ

/-- Definitional unfolding of `IsRankRelaxedFeasible`. -/
theorem isRankRelaxedFeasible_def {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder)
    (pI pO : ℝ) (pt : ScaIterationPoint M N) (sol : RankRelaxedSolution M N) :
    IsRankRelaxedFeasible prob order pI pO pt sol =
      (sol.W.trace = 1 ∧
        (∀ n : Fin N, (sol.Ut n n + sol.Ur n n).re ≤ 1) ∧
        sol.W.PosSemidef ∧ sol.Ut.PosSemidef ∧ sol.Ur.PosSemidef ∧
        4 * sol.tLowI ≤ polarizationLowerRhs
          ((cascadedLegMatrixI prob.channel)ᴴ * sol.W * cascadedLegMatrixI prob.channel)
          sol.Ut
          ((cascadedLegMatrixI prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixI prob.channel)
          pt.UtTilde ∧
        4 * sol.tLowO ≤ polarizationLowerRhs
          ((cascadedLegMatrixO prob.channel)ᴴ * sol.W * cascadedLegMatrixO prob.channel)
          sol.Ur
          ((cascadedLegMatrixO prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixO prob.channel)
          pt.UrTilde ∧
        polarizationUpperRhs
          ((cascadedLegMatrixI prob.channel)ᴴ * sol.W * cascadedLegMatrixI prob.channel)
          sol.Ut
          ((cascadedLegMatrixI prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixI prob.channel)
          pt.UtTilde ≤ 4 * sol.tUpI ∧
        polarizationUpperRhs
          ((cascadedLegMatrixO prob.channel)ᴴ * sol.W * cascadedLegMatrixO prob.channel)
          sol.Ur
          ((cascadedLegMatrixO prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixO prob.channel)
          pt.UrTilde ≤ 4 * sol.tUpO ∧
        IsConservativeSicFeasible order pI pO sol.tLowI sol.tUpI sol.tLowO sol.tUpO ∧
        IsBeckSlackFeasible order pI pO prob.channel.noiseVar
          sol.tLowI sol.tUpI sol.tLowO sol.tUpO sol.φ pt.varpiOr pt.varpiIt ∧
        (sol.Utᴴ * (1 - Matrix.vecMulVec pt.uT1 (star pt.uT1))).trace.re ≤ sol.varrhoT ∧
        (sol.Urᴴ * (1 - Matrix.vecMulVec pt.uR1 (star pt.uR1))).trace.re ≤ sol.varrhoR ∧
        sol.ξ ≤ 1 + sol.φ - pt.μ * (1 + order.uI * eveSnrLiftedI prob.channel sol.Ut pI +
          order.uO * eveSnrLiftedO prob.channel sol.Ur pO) ∧
        sol.ξ ≤ 1 + order.uI * (pO * sol.tLowO / prob.channel.noiseVar) +
          order.uO * (pI * sol.tLowI / prob.channel.noiseVar) -
          pt.μ * (1 + order.uI * eveSnrLiftedO prob.channel sol.Ur pO +
            order.uO * eveSnrLiftedI prob.channel sol.Ut pI) ∧
        0 ≤ sol.φ ∧ 0 ≤ sol.varrhoT ∧ 0 ≤ sol.varrhoR ∧ 0 ≤ sol.ξ) := by rfl

/-- Objective function $\xi - \tau (\varrho_{\mathrm{t}} + \varrho_{\mathrm{r}})$ maximized
in subproblem `(24)`. -/
def rankRelaxedObjective {M N : ℕ} (pt : ScaIterationPoint M N)
    (sol : RankRelaxedSolution M N) : ℝ :=
  sol.ξ - pt.τ * (sol.varrhoT + sol.varrhoR)

/-- Definitional unfolding of `rankRelaxedObjective`. -/
theorem rankRelaxedObjective_def {M N : ℕ} (pt : ScaIterationPoint M N)
    (sol : RankRelaxedSolution M N) :
    rankRelaxedObjective pt sol = sol.ξ - pt.τ * (sol.varrhoT + sol.varrhoR) := by rfl

/-- Dinkelbach fractional lower bound `(21)`: any feasible point of `(24)` with nonnegative powers
satisfies $\mu \le \min(\cdot, \cdot)$ for the two fractional secrecy ratio terms (using
$\mathfrak{T}_{\mathrm{I},\mathrm{t}}^{\mathrm{lower}}$ rather than the printed
$\mathfrak{T}_{\mathrm{I},\mathrm{r}}^{\mathrm{lower}}$). -/
theorem dinkelbach_fractional_ge_of_feasible {M N : ℕ} {prob : FullCsiProblem M N}
    {order : SicOrder} {pI pO : ℝ} {pt : ScaIterationPoint M N} {sol : RankRelaxedSolution M N}
    (hfeas : IsRankRelaxedFeasible prob order pI pO pt sol) (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) :
    pt.μ ≤ min
      ((1 + sol.φ) / (1 + order.uI * eveSnrLiftedI prob.channel sol.Ut pI +
        order.uO * eveSnrLiftedO prob.channel sol.Ur pO))
      ((1 + order.uI * (pO * sol.tLowO / prob.channel.noiseVar) +
        order.uO * (pI * sol.tLowI / prob.channel.noiseVar)) /
        (1 + order.uI * eveSnrLiftedO prob.channel sol.Ur pO +
          order.uO * eveSnrLiftedI prob.channel sol.Ut pI)) := by
  rw [isRankRelaxedFeasible_def] at hfeas
  rcases hfeas with ⟨_, _, _, hUt, hUr, _, _, _, _, _, _, _, _, h24c, h24d, _, _, _, hξ0⟩
  have hsnI := eveSnrLiftedI_nonneg prob.channel hpI hUt
  have hsnO := eveSnrLiftedO_nonneg prob.channel hpO hUr
  have hd₁ : 0 < 1 + order.uI * eveSnrLiftedI prob.channel sol.Ut pI +
      order.uO * eveSnrLiftedO prob.channel sol.Ur pO := by
    have h1 : 0 ≤ order.uI * eveSnrLiftedI prob.channel sol.Ut pI :=
      mul_nonneg order.uI_nonneg hsnI
    have h2 : 0 ≤ order.uO * eveSnrLiftedO prob.channel sol.Ur pO :=
      mul_nonneg order.uO_nonneg hsnO
    linarith
  have hd₂ : 0 < 1 + order.uI * eveSnrLiftedO prob.channel sol.Ur pO +
      order.uO * eveSnrLiftedI prob.channel sol.Ut pI := by
    have h1 : 0 ≤ order.uI * eveSnrLiftedO prob.channel sol.Ur pO :=
      mul_nonneg order.uI_nonneg hsnO
    have h2 : 0 ≤ order.uO * eveSnrLiftedI prob.channel sol.Ut pI :=
      mul_nonneg order.uO_nonneg hsnI
    linarith
  refine le_min ?_ ?_
  · rw [le_div_iff₀ hd₁]; linarith
  · rw [le_div_iff₀ hd₂]; linarith

/-- Strict Dinkelbach fractional improvement when the auxiliary gap variable satisfies
$\xi > 0$. -/
theorem dinkelbach_fractional_gt_of_xi_pos {M N : ℕ} {prob : FullCsiProblem M N}
    {order : SicOrder} {pI pO : ℝ} {pt : ScaIterationPoint M N} {sol : RankRelaxedSolution M N}
    (hfeas : IsRankRelaxedFeasible prob order pI pO pt sol) (hpI : 0 ≤ pI) (hpO : 0 ≤ pO)
    (hξ : 0 < sol.ξ) :
    pt.μ < min
      ((1 + sol.φ) / (1 + order.uI * eveSnrLiftedI prob.channel sol.Ut pI +
        order.uO * eveSnrLiftedO prob.channel sol.Ur pO))
      ((1 + order.uI * (pO * sol.tLowO / prob.channel.noiseVar) +
        order.uO * (pI * sol.tLowI / prob.channel.noiseVar)) /
        (1 + order.uI * eveSnrLiftedO prob.channel sol.Ur pO +
          order.uO * eveSnrLiftedI prob.channel sol.Ut pI)) := by
  rw [isRankRelaxedFeasible_def] at hfeas
  rcases hfeas with ⟨_, _, _, hUt, hUr, _, _, _, _, _, _, _, _, h24c, h24d, _⟩
  have hsnI := eveSnrLiftedI_nonneg prob.channel hpI hUt
  have hsnO := eveSnrLiftedO_nonneg prob.channel hpO hUr
  have hd₁ : 0 < 1 + order.uI * eveSnrLiftedI prob.channel sol.Ut pI +
      order.uO * eveSnrLiftedO prob.channel sol.Ur pO := by
    have h1 : 0 ≤ order.uI * eveSnrLiftedI prob.channel sol.Ut pI :=
      mul_nonneg order.uI_nonneg hsnI
    have h2 : 0 ≤ order.uO * eveSnrLiftedO prob.channel sol.Ur pO :=
      mul_nonneg order.uO_nonneg hsnO
    linarith
  have hd₂ : 0 < 1 + order.uI * eveSnrLiftedO prob.channel sol.Ur pO +
      order.uO * eveSnrLiftedI prob.channel sol.Ut pI := by
    have h1 : 0 ≤ order.uI * eveSnrLiftedO prob.channel sol.Ur pO :=
      mul_nonneg order.uI_nonneg hsnO
    have h2 : 0 ≤ order.uO * eveSnrLiftedI prob.channel sol.Ut pI :=
      mul_nonneg order.uO_nonneg hsnI
    linarith
  refine lt_min ?_ ?_
  · rw [lt_div_iff₀ hd₁]; linarith
  · rw [lt_div_iff₀ hd₂]; linarith

/-- Rank-one recovery for subproblem `(24)`: any feasible solution with
$\mathrm{rank}(\mathbf{W}) \le 1$, $\mathrm{rank}(\mathbf{U}_{\mathrm{t}}) \le 1$, and
$\mathrm{rank}(\mathbf{U}_{\mathrm{r}}) \le 1$ yields a genuine STAR-RIS configuration and
receive beamformer that is feasible for `(8)` with minimum secrecy capacity at least
$\max(\log_2 \mu, 0)$. -/
theorem dinkelbach_rank_one_feasible_to_fullCsi {M N : ℕ} {prob : FullCsiProblem M N}
    {order : SicOrder} {pI pO : ℝ} {pt : ScaIterationPoint M N} {sol : RankRelaxedSolution M N}
    (hpI0 : 0 ≤ pI) (hpIMax : pI ≤ prob.pIMax) (hpO0 : 0 ≤ pO) (hpOMax : pO ≤ prob.pOMax)
    (hfeas : IsRankRelaxedFeasible prob order pI pO pt sol)
    (hW : sol.W.rank ≤ 1) (hUt : sol.Ut.rank ≤ 1) (hUr : sol.Ur.rank ≤ 1) :
    ∃ (S : StarRisSurface N) (w : ReceiveBeamformer M),
      sol.Ut = surfaceLiftT S ∧ sol.Ur = surfaceLiftR S ∧ sol.W = beamformerLift w ∧
      IsFullCsiFeasible prob order ⟨pI, pO, S, w⟩ ∧
      max (Real.logb 2 pt.μ) 0 ≤ minSecrecyCapacity prob.channel S w order pI pO := by
  have hfeas' := hfeas
  rw [isRankRelaxedFeasible_def] at hfeas'
  rcases hfeas' with ⟨hWtr, hdiag, hWpsd, hUtpsd, hUrpsd, hLowI, hLowO, hUpI, hUpO,
    hSic, hBeck, _, _, _, _, _⟩
  rcases exists_receiveBeamformer_of_posSemidef_rank_le_one hWpsd hWtr hW with ⟨w, hWeq⟩
  rcases exists_starRisSurface_of_posSemidef_rank_le_one hUtpsd hUrpsd hUt hUr hdiag with
    ⟨S, hUteq, hUreq⟩
  have hQI : ((cascadedLegMatrixI prob.channel)ᴴ * sol.W *
      cascadedLegMatrixI prob.channel).IsHermitian :=
    (hWpsd.conjTranspose_mul_mul_same (cascadedLegMatrixI prob.channel)).1
  have hQO : ((cascadedLegMatrixO prob.channel)ᴴ * sol.W *
      cascadedLegMatrixO prob.channel).IsHermitian :=
    (hWpsd.conjTranspose_mul_mul_same (cascadedLegMatrixO prob.channel)).1
  have htLowI : sol.tLowI ≤ legGainI prob.channel S w := by
    have htr := le_trace_re_of_polarizationLowerRhs hQI hUtpsd.1 hLowI
    rwa [hWeq, hUteq, trace_re_beamformerLift_surfaceLiftT] at htr
  have htUpI : legGainI prob.channel S w ≤ sol.tUpI := by
    have htr := trace_re_le_of_polarizationUpperRhs hQI hUtpsd.1 hUpI
    rwa [hWeq, hUteq, trace_re_beamformerLift_surfaceLiftT] at htr
  have htLowO : sol.tLowO ≤ legGainO prob.channel S w := by
    have htr := le_trace_re_of_polarizationLowerRhs hQO hUrpsd.1 hLowO
    rwa [hWeq, hUreq, trace_re_beamformerLift_surfaceLiftR] at htr
  have htUpO : legGainO prob.channel S w ≤ sol.tUpO := by
    have htr := trace_re_le_of_polarizationUpperRhs hQO hUrpsd.1 hUpO
    rwa [hWeq, hUreq, trace_re_beamformerLift_surfaceLiftR] at htr
  have hFullSic : IsSicFeasible prob.channel S w order pI pO :=
    isSicFeasible_of_conservative prob.channel S w order hpI0 hpO0 htLowI htUpI htLowO htUpO hSic
  have hFullFeas : IsFullCsiFeasible prob order ⟨pI, pO, S, w⟩ := by
    rw [isFullCsiFeasible_def]
    exact ⟨hpI0, hpIMax, hpO0, hpOMax, hFullSic⟩
  refine ⟨S, w, hUteq, hUreq, hWeq, hFullFeas, ?_⟩
  by_cases hμ : 0 < pt.μ
  · have hfrac := dinkelbach_fractional_ge_of_feasible hfeas hpI0 hpO0
    rw [hUteq, hUreq, eveSnrLiftedI_surfaceLiftT, eveSnrLiftedO_surfaceLiftR] at hfrac
    have hStrong := isStrongSinrSlackFeasible_of_beckSlack pt.varpiOr_pos pt.varpiIt_pos hBeck
    have hsinrI_nn := sinrI_nonneg prob.channel S w order hpI0 hpO0
    have hsinrO_nn := sinrO_nonneg prob.channel S w order hpI0 hpO0
    have heveI_nn := eveSnrI_nonneg prob.channel S hpI0
    have heveO_nn := eveSnrO_nonneg prob.channel S hpO0
    have hmin_ge : Real.logb 2 pt.μ ≤ minSecrecyCapacity prob.channel S w order pI pO := by
      rw [minSecrecyCapacity_def, le_min_iff]
      cases order
      · simp only [SicOrder.uI_indoorFirst, SicOrder.uO_indoorFirst, one_mul, zero_mul, add_zero,
          le_min_iff] at hfrac
        have hsinrI_ge :=
          (le_sinrI_of_strongSinrSlackFeasible prob.channel S w hpI0 hpO0 htLowI htUpO hStrong).2
        have hsinrO_ge : pO * sol.tLowO / prob.channel.noiseVar ≤
            sinrO prob.channel S w .indoorFirst pI pO := by
          rw [sinrO_indoorFirst]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left htLowO hpO0) prob.channel.noiseVar_nonneg
        have hrI : pt.μ ≤ (1 + sinrI prob.channel S w .indoorFirst pI pO) /
            (1 + eveSnrI prob.channel S pI) :=
          hfrac.1.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
        have hrO : pt.μ ≤ (1 + sinrO prob.channel S w .indoorFirst pI pO) /
            (1 + eveSnrO prob.channel S pO) :=
          hfrac.2.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
        refine ⟨?_, ?_⟩
        · rw [secrecyCapacityI_def, secrecyCapacity_eq_logb_div hsinrI_nn heveI_nn]
          exact le_max_of_le_left (Real.logb_le_logb_of_le (by norm_num) hμ hrI)
        · rw [secrecyCapacityO_def, secrecyCapacity_eq_logb_div hsinrO_nn heveO_nn]
          exact le_max_of_le_left (Real.logb_le_logb_of_le (by norm_num) hμ hrO)
      · simp only [SicOrder.uI_outdoorFirst, SicOrder.uO_outdoorFirst, one_mul, zero_mul,
          add_zero, le_min_iff] at hfrac
        have hsinrO_ge :=
          (le_sinrO_of_strongSinrSlackFeasible prob.channel S w hpI0 hpO0 htLowO htUpI hStrong).2
        have hsinrI_ge : pI * sol.tLowI / prob.channel.noiseVar ≤
            sinrI prob.channel S w .outdoorFirst pI pO := by
          rw [sinrI_outdoorFirst]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left htLowI hpI0) prob.channel.noiseVar_nonneg
        have hrI : pt.μ ≤ (1 + sinrI prob.channel S w .outdoorFirst pI pO) /
            (1 + eveSnrI prob.channel S pI) :=
          hfrac.2.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
        have hrO : pt.μ ≤ (1 + sinrO prob.channel S w .outdoorFirst pI pO) /
            (1 + eveSnrO prob.channel S pO) :=
          hfrac.1.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
        refine ⟨?_, ?_⟩
        · rw [secrecyCapacityI_def, secrecyCapacity_eq_logb_div hsinrI_nn heveI_nn]
          exact le_max_of_le_left (Real.logb_le_logb_of_le (by norm_num) hμ hrI)
        · rw [secrecyCapacityO_def, secrecyCapacity_eq_logb_div hsinrO_nn heveO_nn]
          exact le_max_of_le_left (Real.logb_le_logb_of_le (by norm_num) hμ hrO)
    exact max_le hmin_ge (minSecrecyCapacity_nonneg prob.channel S w order pI pO)
  · have hμ0 : pt.μ = 0 := le_antisymm (not_lt.mp hμ) pt.μ_nonneg
    rw [hμ0, Real.logb_zero, max_self]
    exact minSecrecyCapacity_nonneg prob.channel S w order pI pO

/-! #### Remark 2: Joint convexity of the rank-relaxed subproblem `(24)` -/

/-- Concrete product-vector representation of `RankRelaxedSolution M N` carrying its natural
real vector-space structure for convexity statements. -/
abbrev RankRelaxedTuple (M N : ℕ) :=
  Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ × Matrix (Fin M) (Fin M) ℂ ×
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

/-- Convert a `RankRelaxedSolution M N` into a `RankRelaxedTuple M N`. -/
def RankRelaxedSolution.toTuple {M N : ℕ} (sol : RankRelaxedSolution M N) :
    RankRelaxedTuple M N :=
  (sol.Ut, sol.Ur, sol.W, sol.tLowI, sol.tUpI, sol.tLowO, sol.tUpO,
    sol.φ, sol.varrhoT, sol.varrhoR, sol.ξ)

/-- Convert a `RankRelaxedTuple M N` into a `RankRelaxedSolution M N`. -/
def RankRelaxedSolution.ofTuple {M N : ℕ} (x : RankRelaxedTuple M N) :
    RankRelaxedSolution M N where
  Ut := x.1
  Ur := x.2.1
  W := x.2.2.1
  tLowI := x.2.2.2.1
  tUpI := x.2.2.2.2.1
  tLowO := x.2.2.2.2.2.1
  tUpO := x.2.2.2.2.2.2.1
  φ := x.2.2.2.2.2.2.2.1
  varrhoT := x.2.2.2.2.2.2.2.2.1
  varrhoR := x.2.2.2.2.2.2.2.2.2.1
  ξ := x.2.2.2.2.2.2.2.2.2.2

/-- Definitional unfolding of `RankRelaxedSolution.toTuple`. -/
theorem RankRelaxedSolution.toTuple_def {M N : ℕ} (sol : RankRelaxedSolution M N) :
    sol.toTuple = (sol.Ut, sol.Ur, sol.W, sol.tLowI, sol.tUpI, sol.tLowO, sol.tUpO,
      sol.φ, sol.varrhoT, sol.varrhoR, sol.ξ) := by rfl

/-- Definitional unfolding of `RankRelaxedSolution.ofTuple`. -/
theorem RankRelaxedSolution.ofTuple_def {M N : ℕ} (x : RankRelaxedTuple M N) :
    RankRelaxedSolution.ofTuple x =
      ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2⟩ := by rfl

@[simp] theorem RankRelaxedSolution.ofTuple_toTuple {M N : ℕ} (sol : RankRelaxedSolution M N) :
    RankRelaxedSolution.ofTuple sol.toTuple = sol := by
  cases sol; rfl

@[simp] theorem RankRelaxedSolution.toTuple_ofTuple {M N : ℕ} (x : RankRelaxedTuple M N) :
    (RankRelaxedSolution.ofTuple x).toTuple = x := by
  rcases x with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rfl

private lemma frobenius_norm_sq_local {P Q : ℕ} (X : Matrix (Fin P) (Fin Q) ℂ) :
    ‖X‖ ^ 2 = ∑ i : Fin P, ∑ j : Fin Q, ‖X i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : (∑ i : Fin P, ∑ j : Fin Q, ‖X i j‖ ^ (2 : ℝ)) =
      ∑ i : Fin P, ∑ j : Fin Q, ‖X i j‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Real.rpow_two ‖X i j‖
  rw [hsum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma frobenius_sq_convex_comb {P Q : ℕ} (X Y : Matrix (Fin P) (Fin Q) ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • X + b • Y‖ ^ 2 ≤ a * ‖X‖ ^ 2 + b * ‖Y‖ ^ 2 := by
  rw [frobenius_norm_sq_local, frobenius_norm_sq_local, frobenius_norm_sq_local,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpt : a * ‖X i j‖ ^ 2 + b * ‖Y i j‖ ^ 2 - ‖(a • X + b • Y) i j‖ ^ 2 =
      a * b * ‖X i j - Y i j‖ ^ 2 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    have hb' : b = 1 - a := by linarith
    subst hb'
    ring
  have hnn : 0 ≤ a * b * ‖X i j - Y i j‖ ^ 2 := by positivity
  linarith

private lemma real_comb_le {x₁ x₂ y₁ y₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) : a * x₁ + b * x₂ ≤ a * y₁ + b * y₂ :=
  add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

private lemma real_comb_le_one {x₁ x₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : x₁ ≤ 1) (h₂ : x₂ ≤ 1) : a * x₁ + b * x₂ ≤ 1 := by
  nlinarith only [ha, hb, hab, h₁, h₂]

private lemma trace_re_smul_add_mul {P : ℕ} (X Y Z : Matrix (Fin P) (Fin P) ℂ) (a b : ℝ) :
    ((a • X + b • Y) * Z).trace.re = a * (X * Z).trace.re + b * (Y * Z).trace.re := by
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma trace_re_mul_smul_add {P : ℕ} (Z X Y : Matrix (Fin P) (Fin P) ℂ) (a b : ℝ) :
    (Z * (a • X + b • Y)).trace.re = a * (Z * X).trace.re + b * (Z * Y).trace.re := by
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma polarizationLowerRhs_convex_comb {N : ℕ}
    (A₁ A₂ B₁ B₂ At Bt : Matrix (Fin N) (Fin N) ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * polarizationLowerRhs A₁ B₁ At Bt + b * polarizationLowerRhs A₂ B₂ At Bt ≤
      polarizationLowerRhs (a • A₁ + b • A₂) (a • B₁ + b • B₂) At Bt := by
  rw [polarizationLowerRhs_def, polarizationLowerRhs_def, polarizationLowerRhs_def]
  have hadd : (a • A₁ + b • A₂) + (a • B₁ + b • B₂) = a • (A₁ + B₁) + b • (A₂ + B₂) := by
    simp only [smul_add]; abel
  have hsub : (a • A₁ + b • A₂) - (a • B₁ + b • B₂) = a • (A₁ - B₁) + b • (A₂ - B₂) := by
    simp only [smul_sub]; abel
  have htr := trace_re_smul_add_mul (A₁ + B₁) (A₂ + B₂) (At + Bt)ᴴ a b
  have hnorm := frobenius_sq_convex_comb (A₁ - B₁) (A₂ - B₂) ha hb hab
  have hconst : a * ‖At + Bt‖ ^ 2 + b * ‖At + Bt‖ ^ 2 = ‖At + Bt‖ ^ 2 := by
    nlinarith only [hab]
  rw [hadd, hsub, htr]
  linarith only [hnorm, hconst]

private lemma polarizationUpperRhs_convex_comb {N : ℕ}
    (A₁ A₂ B₁ B₂ At Bt : Matrix (Fin N) (Fin N) ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    polarizationUpperRhs (a • A₁ + b • A₂) (a • B₁ + b • B₂) At Bt ≤
      a * polarizationUpperRhs A₁ B₁ At Bt + b * polarizationUpperRhs A₂ B₂ At Bt := by
  rw [polarizationUpperRhs_def, polarizationUpperRhs_def, polarizationUpperRhs_def]
  have hadd : (a • A₁ + b • A₂) + (a • B₁ + b • B₂) = a • (A₁ + B₁) + b • (A₂ + B₂) := by
    simp only [smul_add]; abel
  have hsub : (a • A₁ + b • A₂) - (a • B₁ + b • B₂) = a • (A₁ - B₁) + b • (A₂ - B₂) := by
    simp only [smul_sub]; abel
  have htr := trace_re_smul_add_mul (A₁ - B₁) (A₂ - B₂) (At - Bt)ᴴ a b
  have hnorm := frobenius_sq_convex_comb (A₁ + B₁) (A₂ + B₂) ha hb hab
  have hconst : a * ‖At - Bt‖ ^ 2 + b * ‖At - Bt‖ ^ 2 = ‖At - Bt‖ ^ 2 := by
    nlinarith only [hab]
  rw [hadd, hsub, htr]
  linarith only [hnorm, hconst]

private lemma conj_smul_add_mul {M N : ℕ} (L : Matrix (Fin M) (Fin N) ℂ)
    (W₁ W₂ : Matrix (Fin M) (Fin M) ℂ) (a b : ℝ) :
    Lᴴ * (a • W₁ + b • W₂) * L = a • (Lᴴ * W₁ * L) + b • (Lᴴ * W₂ * L) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- Remark 2: for any fixed SIC decoding order and powers, the feasible set of the rank-relaxed
Dinkelbach subproblem `(24)` is convex in `RankRelaxedTuple M N`. -/
theorem convex_isRankRelaxedFeasible {M N : ℕ} (prob : FullCsiProblem M N) (order : SicOrder)
    (pI pO : ℝ) (pt : ScaIterationPoint M N) :
    Convex ℝ {x : RankRelaxedTuple M N |
      IsRankRelaxedFeasible prob order pI pO pt (RankRelaxedSolution.ofTuple x)} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq, isRankRelaxedFeasible_def] at hx hy ⊢
  rcases hx with ⟨hxWtr, hxdiag, hxW, hxUt, hxUr, hxLowI, hxLowO, hxUpI, hxUpO,
    hxSic, hxBeck, hxDcT, hxDcR, hx24c, hx24d, hxφ, hxϱT, hxϱR, hxξ⟩
  rcases hy with ⟨hyWtr, hydiag, hyW, hyUt, hyUr, hyLowI, hyLowO, hyUpI, hyUpO,
    hySic, hyBeck, hyDcT, hyDcR, hy24c, hy24d, hyφ, hyϱT, hyϱR, hyξ⟩
  let sx := RankRelaxedSolution.ofTuple x
  let sy := RankRelaxedSolution.ofTuple y
  let sz := RankRelaxedSolution.ofTuple (a • x + b • y)
  have hUt_eq : sz.Ut = a • sx.Ut + b • sy.Ut := rfl
  have hUr_eq : sz.Ur = a • sx.Ur + b • sy.Ur := rfl
  have hW_eq : sz.W = a • sx.W + b • sy.W := rfl
  have htLowI_eq : sz.tLowI = a * sx.tLowI + b * sy.tLowI := rfl
  have htUpI_eq : sz.tUpI = a * sx.tUpI + b * sy.tUpI := rfl
  have htLowO_eq : sz.tLowO = a * sx.tLowO + b * sy.tLowO := rfl
  have htUpO_eq : sz.tUpO = a * sx.tUpO + b * sy.tUpO := rfl
  have hφ_eq : sz.φ = a * sx.φ + b * sy.φ := rfl
  have hϱT_eq : sz.varrhoT = a * sx.varrhoT + b * sy.varrhoT := rfl
  have hϱR_eq : sz.varrhoR = a * sx.varrhoR + b * sy.varrhoR := rfl
  have hξ_eq : sz.ξ = a * sx.ξ + b * sy.ξ := rfl
  have h1c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have hlinI : eveSnrLiftedI prob.channel sz.Ut pI =
      a * eveSnrLiftedI prob.channel sx.Ut pI + b * eveSnrLiftedI prob.channel sy.Ut pI := by
    rw [eveSnrLiftedI_def, eveSnrLiftedI_def, eveSnrLiftedI_def, eveGainLiftedI_def,
      eveGainLiftedI_def, eveGainLiftedI_def, hUt_eq, trace_re_mul_smul_add]
    ring
  have hlinO : eveSnrLiftedO prob.channel sz.Ur pO =
      a * eveSnrLiftedO prob.channel sx.Ur pO + b * eveSnrLiftedO prob.channel sy.Ur pO := by
    rw [eveSnrLiftedO_def, eveSnrLiftedO_def, eveSnrLiftedO_def, eveGainLiftedO_def,
      eveGainLiftedO_def, eveGainLiftedO_def, hUr_eq, trace_re_mul_smul_add]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hxWtr, hyWtr,
      Complex.real_smul, Complex.real_smul, mul_one, mul_one, h1c]
  · intro n
    rw [hUt_eq, hUr_eq]
    have hxn : (sx.Ut n n + sx.Ur n n).re ≤ 1 := hxdiag n
    have hyn : (sy.Ut n n + sy.Ur n n).re ≤ 1 := hydiag n
    simp only [Complex.add_re] at hxn hyn
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hcomb := real_comb_le_one ha hb hab hxn hyn
    linarith only [hcomb]
  · rw [hW_eq]; exact (hxW.smul ha).add (hyW.smul hb)
  · rw [hUt_eq]; exact (hxUt.smul ha).add (hyUt.smul hb)
  · rw [hUr_eq]; exact (hxUr.smul ha).add (hyUr.smul hb)
  · rw [hW_eq, hUt_eq, htLowI_eq, conj_smul_add_mul]
    have hcomb := polarizationLowerRhs_convex_comb
      ((cascadedLegMatrixI prob.channel)ᴴ * sx.W * cascadedLegMatrixI prob.channel)
      ((cascadedLegMatrixI prob.channel)ᴴ * sy.W * cascadedLegMatrixI prob.channel)
      sx.Ut sy.Ut
      ((cascadedLegMatrixI prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixI prob.channel)
      pt.UtTilde ha hb hab
    have hle := real_comb_le ha hb hxLowI hyLowI
    linarith only [hcomb, hle]
  · rw [hW_eq, hUr_eq, htLowO_eq, conj_smul_add_mul]
    have hcomb := polarizationLowerRhs_convex_comb
      ((cascadedLegMatrixO prob.channel)ᴴ * sx.W * cascadedLegMatrixO prob.channel)
      ((cascadedLegMatrixO prob.channel)ᴴ * sy.W * cascadedLegMatrixO prob.channel)
      sx.Ur sy.Ur
      ((cascadedLegMatrixO prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixO prob.channel)
      pt.UrTilde ha hb hab
    have hle := real_comb_le ha hb hxLowO hyLowO
    linarith only [hcomb, hle]
  · rw [hW_eq, hUt_eq, htUpI_eq, conj_smul_add_mul]
    have hcomb := polarizationUpperRhs_convex_comb
      ((cascadedLegMatrixI prob.channel)ᴴ * sx.W * cascadedLegMatrixI prob.channel)
      ((cascadedLegMatrixI prob.channel)ᴴ * sy.W * cascadedLegMatrixI prob.channel)
      sx.Ut sy.Ut
      ((cascadedLegMatrixI prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixI prob.channel)
      pt.UtTilde ha hb hab
    have hle := real_comb_le ha hb hxUpI hyUpI
    linarith only [hcomb, hle]
  · rw [hW_eq, hUr_eq, htUpO_eq, conj_smul_add_mul]
    have hcomb := polarizationUpperRhs_convex_comb
      ((cascadedLegMatrixO prob.channel)ᴴ * sx.W * cascadedLegMatrixO prob.channel)
      ((cascadedLegMatrixO prob.channel)ᴴ * sy.W * cascadedLegMatrixO prob.channel)
      sx.Ur sy.Ur
      ((cascadedLegMatrixO prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixO prob.channel)
      pt.UrTilde ha hb hab
    have hle := real_comb_le ha hb hxUpO hyUpO
    linarith only [hcomb, hle]
  · cases order <;> rw [isConservativeSicFeasible_def] at hxSic hySic ⊢
    · rw [htUpO_eq, htLowI_eq]
      have hle := real_comb_le ha hb hxSic hySic
      linarith only [hle]
    · rw [htUpI_eq, htLowO_eq]
      have hle := real_comb_le ha hb hxSic hySic
      linarith only [hle]
  · cases order <;> rw [isBeckSlackFeasible_def] at hxBeck hyBeck ⊢
    · have hconv := (convexOn_beckUpperApprox pO prob.channel.noiseVar pt.varpiOr_pos).2
        (Set.mem_univ (sx.tUpO, sx.φ)) (Set.mem_univ (sy.tUpO, sy.φ)) ha hb hab
      simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hconv
      rw [htUpO_eq, hφ_eq, htLowI_eq]
      have hle := real_comb_le ha hb hxBeck hyBeck
      linarith only [hconv, hle]
    · have hconv := (convexOn_beckUpperApprox pI prob.channel.noiseVar pt.varpiIt_pos).2
        (Set.mem_univ (sx.tUpI, sx.φ)) (Set.mem_univ (sy.tUpI, sy.φ)) ha hb hab
      simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hconv
      rw [htUpI_eq, hφ_eq, htLowO_eq]
      have hle := real_comb_le ha hb hxBeck hyBeck
      linarith only [hconv, hle]
  · rw [hUt_eq, hϱT_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_smul, star_trivial, trace_re_smul_add_mul]
    have hle := real_comb_le ha hb hxDcT hyDcT
    linarith only [hle]
  · rw [hUr_eq, hϱR_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_smul, star_trivial, trace_re_smul_add_mul]
    have hle := real_comb_le ha hb hxDcR hyDcR
    linarith only [hle]
  · rw [hξ_eq, hφ_eq, hlinI, hlinO]
    have hle := real_comb_le ha hb hx24c hy24c
    have h1 : (1 : ℝ) = a * 1 + b * 1 := by linarith only [hab]
    have hrhs : 1 + (a * sx.φ + b * sy.φ) - pt.μ * (1 + order.uI * (a *
          eveSnrLiftedI prob.channel sx.Ut pI + b * eveSnrLiftedI prob.channel sy.Ut pI) +
          order.uO * (a * eveSnrLiftedO prob.channel sx.Ur pO +
            b * eveSnrLiftedO prob.channel sy.Ur pO)) =
        a * (1 + sx.φ - pt.μ * (1 + order.uI * eveSnrLiftedI prob.channel sx.Ut pI +
          order.uO * eveSnrLiftedO prob.channel sx.Ur pO)) +
        b * (1 + sy.φ - pt.μ * (1 + order.uI * eveSnrLiftedI prob.channel sy.Ut pI +
          order.uO * eveSnrLiftedO prob.channel sy.Ur pO)) := by
      conv_lhs => arg 1; arg 1; rw [h1]
      conv_lhs => arg 2; arg 2; arg 1; arg 1; rw [h1]
      ring
    rw [hrhs]
    exact hle
  · rw [hξ_eq, htLowO_eq, htLowI_eq, hlinI, hlinO]
    have hle := real_comb_le ha hb hx24d hy24d
    have h1 : (1 : ℝ) = a * 1 + b * 1 := by linarith only [hab]
    have hrhs : 1 + order.uI * (pO * (a * sx.tLowO + b * sy.tLowO) / prob.channel.noiseVar) +
        order.uO * (pI * (a * sx.tLowI + b * sy.tLowI) / prob.channel.noiseVar) -
        pt.μ * (1 + order.uI * (a * eveSnrLiftedO prob.channel sx.Ur pO +
            b * eveSnrLiftedO prob.channel sy.Ur pO) +
          order.uO * (a * eveSnrLiftedI prob.channel sx.Ut pI +
            b * eveSnrLiftedI prob.channel sy.Ut pI)) =
        a * (1 + order.uI * (pO * sx.tLowO / prob.channel.noiseVar) +
          order.uO * (pI * sx.tLowI / prob.channel.noiseVar) -
          pt.μ * (1 + order.uI * eveSnrLiftedO prob.channel sx.Ur pO +
            order.uO * eveSnrLiftedI prob.channel sx.Ut pI)) +
        b * (1 + order.uI * (pO * sy.tLowO / prob.channel.noiseVar) +
          order.uO * (pI * sy.tLowI / prob.channel.noiseVar) -
          pt.μ * (1 + order.uI * eveSnrLiftedO prob.channel sy.Ur pO +
            order.uO * eveSnrLiftedI prob.channel sy.Ut pI)) := by
      conv_lhs => arg 1; arg 1; arg 1; rw [h1]
      conv_lhs => arg 2; arg 2; arg 1; arg 1; rw [h1]
      ring
    rw [hrhs]
    exact hle
  · rw [hφ_eq]; positivity
  · rw [hϱT_eq]; positivity
  · rw [hϱR_eq]; positivity
  · rw [hξ_eq]; positivity

/-- Remark 2: the objective function $\xi - \tau (\varrho_{\mathrm{t}} + \varrho_{\mathrm{r}})$
of subproblem `(24)` is concave (in fact affine) on `RankRelaxedTuple M N`. -/
theorem concaveOn_rankRelaxedObjective {M N : ℕ} (pt : ScaIterationPoint M N) :
    ConcaveOn ℝ Set.univ
      (fun x : RankRelaxedTuple M N ↦
        rankRelaxedObjective pt (RankRelaxedSolution.ofTuple x)) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [rankRelaxedObjective_def, RankRelaxedSolution.ofTuple_def, Prod.smul_snd,
    Prod.smul_fst, Prod.snd_add, Prod.fst_add, smul_eq_mul]
  linarith

end DinkelbachSubproblem

end Papers.arxiv_2111_02642
end
