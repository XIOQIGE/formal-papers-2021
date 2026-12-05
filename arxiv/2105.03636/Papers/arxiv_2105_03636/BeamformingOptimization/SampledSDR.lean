module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2105_03636.BeamformingOptimization.RankOneLifting

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Monte Carlo Sampled SDR Relaxation, Compactness, and Global Attainment

This module formalizes under standard Lean axioms the Monte Carlo sampled semidefinite relaxation
(SDR) formulation, convexity and compactness of the SDR spectrahedron and passive RIS vector
constraint set, concavity and continuity of the sampled worst-case objectives, global maximizer
existence, SDR upper-bound property, and exact zero-gap tightness under rank-one attainment for
`arXiv:2105.03636v1`.

## Main declarations

- `Papers.arxiv_2105_03636.sampledWorstObjVec`, `Papers.arxiv_2105_03636.sampledWorstObjSDR`,
  `Papers.arxiv_2105_03636.sampledWorstObjSDR_liftRISVec`: Monte Carlo sampled worst-case RIS
  and SDR objectives over a nonempty finite target sample $\overline{\mathcal{A}} \subset
  \mathbb{R}^3$.
- `Papers.arxiv_2105_03636.convex_sdrFeasible`,
  `Papers.arxiv_2105_03636.norm_entry_sq_le_diag_re_mul_diag_re`,
  `Papers.arxiv_2105_03636.IsSDRFeasible.norm_entry_le_one`,
  `Papers.arxiv_2105_03636.isClosed_sdrFeasible`,
  `Papers.arxiv_2105_03636.isCompact_sdrFeasible`,
  `Papers.arxiv_2105_03636.isCompact_passiveRISVec`: convexity, off-diagonal Cauchy–Schwarz entry
  bound, closedness, and compactness of `{ΘBar | IsSDRFeasible ΘBar}` and
  `{θ | IsPassiveRISVec θ}`.
- `Papers.arxiv_2105_03636.concaveOn_sampledWorstObjSDR`,
  `Papers.arxiv_2105_03636.exists_isMaxOn_sdrFeasible`,
  `Papers.arxiv_2105_03636.exists_isMaxOn_passiveRISVec`,
  `Papers.arxiv_2105_03636.sampledWorstObjVec_le_sSup_sdr`,
  `Papers.arxiv_2105_03636.sSup_sampledWorstObjVec_le_sSup_sdr`,
  `Papers.arxiv_2105_03636.exists_optimal_passiveRISVec_of_rank_le_one`,
  `Papers.arxiv_2105_03636.sSup_sampledWorstObjVec_eq_sSup_sdr_of_rank_le_one`,
  `Papers.arxiv_2105_03636.exists_optimal_passiveRISVec_of_rank_eq_one`,
  `Papers.arxiv_2105_03636.sSup_sampledWorstObjVec_eq_sSup_sdr_of_rank_eq_one`: concavity and
  global optimizer attainment, SDR upper bound, and exact zero-gap tightness under rank-$\le 1$ and
  rank-$1$ attainment.

## Source correspondence

- Section IV.B (``, lines 465–483, Problem `P_FD_SDR`
  ``, and Algorithm `\ref{alg:FD_Alg}`): Monte Carlo sampled SDR
  relaxation, convexity and compactness of the feasible spectrahedron, concavity and global
  maximizer attainment, and exact tightness when an SDR maximizer has rank at most $1$ (or equal to
  $1$).

## Formalization Notes

None in Section IV.
-/

public section

namespace Papers.arxiv_2105_03636

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Real NNReal ComplexConjugate ComplexOrder

/-! ### 4. Monte Carlo sampled SDR relaxation, convexity, compactness, and global attainment -/

section SampledSDR

/-- Worst-case RIS vector objective evaluated over a nonempty finite Monte Carlo target sample
$\overline{\mathcal{A}} \subset \mathbb{R}^3$. -/
def sampledWorstObjVec {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) (θ : Fin N → ℂ) : ℝ :=
  A_bar.inf' hA (fun w ↦ risObjectiveVec q w (A_tilde w) θ)

/-- Unfolding identity for `sampledWorstObjVec`. -/
theorem sampledWorstObjVec_def {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) (θ : Fin N → ℂ) :
    sampledWorstObjVec q A_bar hA A_tilde θ =
      A_bar.inf' hA (fun w ↦ risObjectiveVec q w (A_tilde w) θ) := by rfl

/-- Worst-case lifted semidefinite relaxation objective evaluated over a nonempty finite Monte Carlo
target sample $\overline{\mathcal{A}} \subset \mathbb{R}^3$. -/
def sampledWorstObjSDR {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  A_bar.inf' hA (fun w ↦ risObjectiveMat q w (A_tilde w) ΘBar)

/-- Unfolding identity for `sampledWorstObjSDR`. -/
theorem sampledWorstObjSDR_def {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Matrix (Fin N) (Fin N) ℂ) :
    sampledWorstObjSDR q A_bar hA A_tilde ΘBar =
      A_bar.inf' hA (fun w ↦ risObjectiveMat q w (A_tilde w) ΘBar) := by rfl

/-- Lifting an RIS vector $\boldsymbol{\theta}$ preserves the Monte Carlo sampled worst-case
objective: `sampledWorstObjSDR ... (liftRISVec θ) = sampledWorstObjVec ... θ`. -/
theorem sampledWorstObjSDR_liftRISVec {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) (θ : Fin N → ℂ) :
    sampledWorstObjSDR q A_bar hA A_tilde (liftRISVec θ) =
      sampledWorstObjVec q A_bar hA A_tilde θ := by
  have hfn : (fun w ↦ risObjectiveMat q w (A_tilde w) (liftRISVec θ)) =
      fun w ↦ risObjectiveVec q w (A_tilde w) θ :=
    funext fun w ↦ risObjectiveMat_liftRISVec q w (A_tilde w) θ
  rw [sampledWorstObjSDR_def, sampledWorstObjVec_def, hfn]

/-- Convexity of the SDR feasible spectrahedron `{ΘBar | IsSDRFeasible ΘBar}` over $\mathbb{R}$. -/
theorem convex_sdrFeasible {N : ℕ} :
    Convex ℝ {ΘBar : Matrix (Fin N) (Fin N) ℂ | IsSDRFeasible ΘBar} := by
  intro Θ₁ h₁ Θ₂ h₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isSDRFeasible_iff] at h₁ h₂ ⊢
  refine ⟨(h₁.1.smul ha).add (h₂.1.smul hb), fun i ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    a * (Θ₁ i i).re + b * (Θ₂ i i).re ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (h₁.2 i) ha) (mul_le_mul_of_nonneg_left (h₂.2 i) hb)
    _ = 1 := by linarith

private lemma star_single_dotProduct_mulVec_single {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (r s : Fin N) :
    star (Pi.single r (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single s (1 : ℂ)) = M r s := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- Cauchy–Schwarz off-diagonal bound for any positive semidefinite complex matrix:
$|[\overline{\boldsymbol{\Theta}}]_{ij}|^2 \le
\mathrm{Re}([\overline{\boldsymbol{\Theta}}]_{ii})
\mathrm{Re}([\overline{\boldsymbol{\Theta}}]_{jj})$. -/
theorem norm_entry_sq_le_diag_re_mul_diag_re {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) (i j : Fin N) :
    ‖ΘBar i j‖ ^ 2 ≤ (ΘBar i i).re * (ΘBar j j).re := by
  have hdiag_eq : ∀ k : Fin N, ΘBar k k = ((ΘBar k k).re : ℂ) := fun k ↦
    (Complex.conj_eq_iff_re.mp (hPSD.isHermitian.apply k k)).symm
  have hdiag_nonneg : ∀ k : Fin N, 0 ≤ (ΘBar k k).re := fun k ↦ by
    simpa [star_single_dotProduct_mulVec_single] using
      hPSD.re_dotProduct_nonneg (Pi.single k (1 : ℂ))
  rcases eq_or_lt_of_le (hdiag_nonneg j) with hdj0 | hdj_pos
  · have hqf : star (Pi.single j (1 : ℂ)) ⬝ᵥ (ΘBar *ᵥ Pi.single j (1 : ℂ)) = 0 := by
      rw [star_single_dotProduct_mulVec_single, hdiag_eq j, ← hdj0, Complex.ofReal_zero]
    have hij0 : ΘBar i j = 0 := by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
        congrFun (hPSD.dotProduct_mulVec_zero_iff.mp hqf) i
    rw [hij0, norm_zero, zero_pow two_ne_zero, ← hdj0, mul_zero]
  · set di : ℝ := (ΘBar i i).re; set dj : ℝ := (ΘBar j j).re
    set a : ℂ := (dj : ℂ); set b : ℂ := -star (ΘBar i j)
    let x : Fin N → ℂ := a • Pi.single i (1 : ℂ) + b • Pi.single j (1 : ℂ)
    have hii : ΘBar i i = (di : ℂ) := hdiag_eq i
    have hjj : ΘBar j j = (dj : ℂ) := hdiag_eq j
    have hji : ΘBar j i = star (ΘBar i j) := (hPSD.isHermitian.apply j i).symm
    have hexp : star x ⬝ᵥ (ΘBar *ᵥ x) =
        star a * a * ΘBar i i + star a * b * ΘBar i j +
          star b * a * ΘBar j i + star b * b * ΘBar j j := by
      simp only [x, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        star_single_dotProduct_mulVec_single]; ring
    have hnorm_sq : star (ΘBar i j) * ΘBar i j = ((‖ΘBar i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    have ha_star : star a = (dj : ℂ) := by simp [a]
    have hb_star : star b = -ΘBar i j := by simp [b]
    have hval : star x ⬝ᵥ (ΘBar *ᵥ x) = (((dj ^ 2 * di - dj * ‖ΘBar i j‖ ^ 2 : ℝ) : ℂ)) := by
      rw [hexp, ha_star, hb_star, hii, hjj, hji]
      trans (dj : ℂ) * (dj : ℂ) * (di : ℂ) - (dj : ℂ) * (star (ΘBar i j) * ΘBar i j)
      · change (dj : ℂ) * (dj : ℂ) * (di : ℂ) + (dj : ℂ) * -star (ΘBar i j) * ΘBar i j +
            -ΘBar i j * (dj : ℂ) * star (ΘBar i j) +
            -ΘBar i j * -star (ΘBar i j) * (dj : ℂ) = _; ring
      · rw [hnorm_sq]; push_cast; ring
    have hnonneg : 0 ≤ dj ^ 2 * di - dj * ‖ΘBar i j‖ ^ 2 := by
      have h := hPSD.re_dotProduct_nonneg x
      rwa [hval, RCLike.re_eq_complex_re, Complex.ofReal_re] at h
    nlinarith

/-- Every entry of an SDR-feasible matrix $\overline{\boldsymbol{\Theta}}$ has modulus at most
$1$. -/
theorem IsSDRFeasible.norm_entry_le_one {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hSDR : IsSDRFeasible ΘBar) (i j : Fin N) :
    ‖ΘBar i j‖ ≤ 1 := by
  rw [isSDRFeasible_iff] at hSDR
  have hdj : 0 ≤ (ΘBar j j).re := by
    simpa [star_single_dotProduct_mulVec_single] using
      hSDR.1.re_dotProduct_nonneg (Pi.single j (1 : ℂ))
  have hsq : ‖ΘBar i j‖ ^ 2 ≤ 1 ^ 2 :=
    (norm_entry_sq_le_diag_re_mul_diag_re hSDR.1 i j).trans
      ((mul_le_mul (hSDR.2 i) (hSDR.2 j) hdj zero_le_one).trans_eq (by ring))
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Closedness of the SDR feasible spectrahedron `{ΘBar | IsSDRFeasible ΘBar}` in the standard
product topology on $N \times N$ complex matrices. -/
theorem isClosed_sdrFeasible {N : ℕ} :
    IsClosed {ΘBar : Matrix (Fin N) (Fin N) ℂ | IsSDRFeasible ΘBar} := by
  have hce : ∀ i j : Fin N, Continuous (fun ΘBar : Matrix (Fin N) (Fin N) ℂ ↦ ΘBar i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hcqf : ∀ x : Fin N → ℂ,
      Continuous (fun ΘBar : Matrix (Fin N) (Fin N) ℂ ↦ star x ⬝ᵥ (ΘBar *ᵥ x)) := fun x ↦ by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hset : {ΘBar : Matrix (Fin N) (Fin N) ℂ | IsSDRFeasible ΘBar} =
      ((⋂ (i : Fin N) (j : Fin N), {ΘBar | star (ΘBar j i) = ΘBar i j}) ∩
        (⋂ x : Fin N → ℂ, {ΘBar | 0 ≤ (star x ⬝ᵥ (ΘBar *ᵥ x)).re} ∩
          {ΘBar | (star x ⬝ᵥ (ΘBar *ᵥ x)).im = 0})) ∩
        ⋂ i : Fin N, {ΘBar | (ΘBar i i).re ≤ 1} := by
    ext ΘBar
    simp [isSDRFeasible_iff, Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian.ext_iff,
      Complex.nonneg_iff, eq_comm]
  rw [hset]
  refine ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (hce j i).star (hce i j)).inter
    (isClosed_iInter fun x ↦
      (isClosed_le continuous_const (Complex.continuous_re.comp (hcqf x))).inter
        (isClosed_eq (Complex.continuous_im.comp (hcqf x)) continuous_const))).inter
    (isClosed_iInter fun i ↦ isClosed_le (Complex.continuous_re.comp (hce i i)) continuous_const)

/-- Compactness of the SDR feasible spectrahedron `{ΘBar | IsSDRFeasible ΘBar}`. -/
theorem isCompact_sdrFeasible {N : ℕ} :
    IsCompact {ΘBar : Matrix (Fin N) (Fin N) ℂ | IsSDRFeasible ΘBar} := by
  refine (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_sdrFeasible
    fun ΘBar hSDR i _ j _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hSDR.norm_entry_le_one i j

/-- Nonemptiness of the passive RIS vector constraint set `{θ | IsPassiveRISVec θ}`. -/
theorem passiveRISVec_nonempty {N : ℕ} :
    {θ : Fin N → ℂ | IsPassiveRISVec θ}.Nonempty :=
  ⟨0, isPassiveRISVec_zero⟩

private lemma passiveRISVec_eq_pi_closedBall {N : ℕ} :
    {θ : Fin N → ℂ | IsPassiveRISVec θ} =
      Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) 1 := by
  ext θ
  simp only [Set.mem_ofPred_eq, isPassiveRISVec_iff, Set.mem_pi, Set.mem_univ, forall_const,
    Metric.mem_closedBall, dist_zero_right]
  refine forall_congr' fun _ ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]

/-- Convexity of the passive RIS vector constraint set `{θ | IsPassiveRISVec θ}`. -/
theorem convex_passiveRISVec {N : ℕ} :
    Convex ℝ {θ : Fin N → ℂ | IsPassiveRISVec θ} := by
  rw [passiveRISVec_eq_pi_closedBall]
  exact convex_pi fun _ _ ↦ convex_closedBall (0 : ℂ) 1

/-- Closedness of `{θ | IsPassiveRISVec θ}`. -/
theorem isClosed_passiveRISVec {N : ℕ} :
    IsClosed {θ : Fin N → ℂ | IsPassiveRISVec θ} := by
  rw [passiveRISVec_eq_pi_closedBall]
  exact isClosed_set_pi fun _ _ ↦ Metric.isClosed_closedBall

/-- Compactness of the passive RIS vector constraint set `{θ | IsPassiveRISVec θ}`. -/
theorem isCompact_passiveRISVec {N : ℕ} :
    IsCompact {θ : Fin N → ℂ | IsPassiveRISVec θ} := by
  rw [passiveRISVec_eq_pi_closedBall]
  exact isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp only [Finset.inf'_singleton]
    exact hf i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    have hEq : (fun x ↦ (Finset.cons i t hit).inf' (Finset.cons_nonempty hit) (fun j ↦ f j x)) =
        fun x ↦ min (f i x) (t.inf' hne (fun j ↦ f j x)) :=
      funext fun _ ↦ Finset.inf'_cons hne _
    rw [hEq]
    exact (hf i (Finset.mem_cons_self i t)).min
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Continuity of `risObjectiveMat` with respect to the lifted RIS matrix `ΘBar`. -/
theorem continuous_risObjectiveMat {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    (A_tilde : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (risObjectiveMat q w A_tilde) := by
  have hcont_entry : ∀ i j : Fin N,
      Continuous (fun ΘBar : Matrix (Fin N) (Fin N) ℂ ↦ ΘBar i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hcont_tr : Continuous (fun ΘBar : Matrix (Fin N) (Fin N) ℂ ↦
      Matrix.trace (A_tilde.map star * ΘBar)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
  have hEq : risObjectiveMat q w A_tilde =
      fun ΘBar ↦ (Matrix.trace (A_tilde.map star * ΘBar)).re / ‖q - w‖ ^ 2 :=
    funext (risObjectiveMat_def q w A_tilde)
  rw [hEq]
  exact (Complex.continuous_re.comp hcont_tr).div_const _

/-- Continuity of the Monte Carlo sampled SDR objective `sampledWorstObjSDR`. -/
theorem continuous_sampledWorstObjSDR {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
    Continuous (sampledWorstObjSDR q A_bar hA A_tilde) :=
  continuous_finset_inf' hA fun w _ ↦ continuous_risObjectiveMat q w (A_tilde w)

/-- Continuity of `risObjectiveVec` with respect to the RIS vector `θ`. -/
theorem continuous_risObjectiveVec {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    (A_tilde : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (risObjectiveVec q w A_tilde) := by
  have hcont_qf : Continuous (fun θ : Fin N → ℂ ↦ dotProduct θ (A_tilde *ᵥ star θ)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]; fun_prop
  have hEq : risObjectiveVec q w A_tilde =
      fun θ ↦ (dotProduct θ (A_tilde *ᵥ star θ)).re / ‖q - w‖ ^ 2 :=
    funext (risObjectiveVec_def q w A_tilde)
  rw [hEq]
  exact (Complex.continuous_re.comp hcont_qf).div_const _

/-- Continuity of the Monte Carlo sampled RIS vector objective `sampledWorstObjVec`. -/
theorem continuous_sampledWorstObjVec {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
    Continuous (sampledWorstObjVec q A_bar hA A_tilde) :=
  continuous_finset_inf' hA fun w _ ↦ continuous_risObjectiveVec q w (A_tilde w)

/-- Concavity of the Monte Carlo sampled SDR objective `sampledWorstObjSDR` over the convex SDR
feasible spectrahedron `{ΘBar | IsSDRFeasible ΘBar}`. -/
theorem concaveOn_sampledWorstObjSDR {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
    ConcaveOn ℝ {ΘBar : Matrix (Fin N) (Fin N) ℂ | IsSDRFeasible ΘBar}
      (sampledWorstObjSDR q A_bar hA A_tilde) := by
  refine ⟨convex_sdrFeasible, fun Θ₁ _ Θ₂ _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, sampledWorstObjSDR_def]
  refine Finset.le_inf' hA _ fun w hw ↦ ?_
  rw [risObjectiveMat_add, risObjectiveMat_smul, risObjectiveMat_smul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun w' ↦ risObjectiveMat q w' (A_tilde w') Θ₁) hw) ha)
    (mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun w' ↦ risObjectiveMat q w' (A_tilde w') Θ₂) hw) hb)

/-- Existence of a global maximizer for the convex Monte Carlo semidefinite relaxation over
`{ΘBar | IsSDRFeasible ΘBar}`. -/
theorem exists_isMaxOn_sdrFeasible {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
    ∃ ΘBar ∈ {ΘBar : Matrix (Fin N) (Fin N) ℂ | IsSDRFeasible ΘBar},
      IsMaxOn (sampledWorstObjSDR q A_bar hA A_tilde) {ΘBar | IsSDRFeasible ΘBar} ΘBar :=
  isCompact_sdrFeasible.exists_isMaxOn sdrFeasible_nonempty
    (continuous_sampledWorstObjSDR q A_bar hA A_tilde).continuousOn

/-- Existence of a global maximizer for the Monte Carlo sampled RIS problem over the compact
passive RIS constraint set `{θ | IsPassiveRISVec θ}`. -/
theorem exists_isMaxOn_passiveRISVec {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
    ∃ θ ∈ {θ : Fin N → ℂ | IsPassiveRISVec θ},
      IsMaxOn (sampledWorstObjVec q A_bar hA A_tilde) {θ | IsPassiveRISVec θ} θ :=
  isCompact_passiveRISVec.exists_isMaxOn passiveRISVec_nonempty
    (continuous_sampledWorstObjVec q A_bar hA A_tilde).continuousOn

/-- Boundedness above of `sampledWorstObjSDR` on the compact SDR spectrahedron. -/
theorem bddAbove_sampledWorstObjSDR {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
    BddAbove (sampledWorstObjSDR q A_bar hA A_tilde ''
      {ΘBar : Matrix (Fin N) (Fin N) ℂ | IsSDRFeasible ΘBar}) :=
  (isCompact_sdrFeasible.image (continuous_sampledWorstObjSDR q A_bar hA A_tilde)).bddAbove

/-- Semidefinite relaxation upper-bound property: for every passive RIS vector
$\boldsymbol{\theta}$, the SDR optimum dominates the sampled RIS objective. -/
theorem sampledWorstObjVec_le_sSup_sdr {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    {θ : Fin N → ℂ} (hθ : IsPassiveRISVec θ) :
    sampledWorstObjVec q A_bar hA A_tilde θ ≤
      sSup (sampledWorstObjSDR q A_bar hA A_tilde '' {ΘBar | IsSDRFeasible ΘBar}) := by
  rw [← sampledWorstObjSDR_liftRISVec]
  exact le_csSup (bddAbove_sampledWorstObjSDR q A_bar hA A_tilde)
    ⟨liftRISVec θ, isSDRFeasible_liftRISVec hθ, rfl⟩

/-- Optimal-value SDR relaxation inequality: the global supremum of the sampled passive RIS problem
is bounded above by the global supremum of its semidefinite relaxation. -/
theorem sSup_sampledWorstObjVec_le_sSup_sdr {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
    sSup (sampledWorstObjVec q A_bar hA A_tilde '' {θ | IsPassiveRISVec θ}) ≤
      sSup (sampledWorstObjSDR q A_bar hA A_tilde '' {ΘBar | IsSDRFeasible ΘBar}) :=
  csSup_le (passiveRISVec_nonempty.image _) <|
    Set.forall_mem_image.mpr fun _ hθ ↦ sampledWorstObjVec_le_sSup_sdr q A_bar hA A_tilde hθ

/-- Exact SDR tightness under rank-$\le 1$ attainment: whenever a global maximizer
$\overline{\boldsymbol{\Theta}}$ of the semidefinite relaxation has rank at most $1$, its spectral
factor $\boldsymbol{\theta}$ is a global maximizer of the sampled RIS problem with zero relaxation
gap. -/
theorem exists_optimal_passiveRISVec_of_rank_le_one {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hSDR : IsSDRFeasible ΘBar)
    (hMax : IsMaxOn (sampledWorstObjSDR q A_bar hA A_tilde) {ΘBar' | IsSDRFeasible ΘBar'} ΘBar)
    (hrank : ΘBar.rank ≤ 1) :
    ∃ θ : Fin N → ℂ, IsPassiveRISVec θ ∧ ΘBar = liftRISVec θ ∧
      IsMaxOn (sampledWorstObjVec q A_bar hA A_tilde) {θ' | IsPassiveRISVec θ'} θ ∧
      sampledWorstObjVec q A_bar hA A_tilde θ =
        sSup (sampledWorstObjSDR q A_bar hA A_tilde '' {ΘBar' | IsSDRFeasible ΘBar'}) := by
  obtain ⟨θ, hθ, rfl⟩ := exists_eq_liftRISVec_of_isSDRFeasible_of_rank_le_one hSDR hrank
  refine ⟨θ, hθ, rfl, fun θ' hθ' ↦ ?_, ?_⟩
  · change sampledWorstObjVec q A_bar hA A_tilde θ' ≤ sampledWorstObjVec q A_bar hA A_tilde θ
    rw [← sampledWorstObjSDR_liftRISVec, ← sampledWorstObjSDR_liftRISVec]
    exact hMax (isSDRFeasible_liftRISVec hθ')
  · refine le_antisymm (sampledWorstObjVec_le_sSup_sdr q A_bar hA A_tilde hθ) ?_
    rw [← sampledWorstObjSDR_liftRISVec]
    exact csSup_le (sdrFeasible_nonempty.image _) <|
      Set.forall_mem_image.mpr fun _ hSDR' ↦ hMax hSDR'

/-- Under the hypotheses of `exists_optimal_passiveRISVec_of_rank_le_one`, the global suprema of
the sampled RIS problem and its SDR relaxation coincide identically. -/
theorem sSup_sampledWorstObjVec_eq_sSup_sdr_of_rank_le_one {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hSDR : IsSDRFeasible ΘBar)
    (hMax : IsMaxOn (sampledWorstObjSDR q A_bar hA A_tilde) {ΘBar' | IsSDRFeasible ΘBar'} ΘBar)
    (hrank : ΘBar.rank ≤ 1) :
    sSup (sampledWorstObjVec q A_bar hA A_tilde '' {θ | IsPassiveRISVec θ}) =
      sSup (sampledWorstObjSDR q A_bar hA A_tilde '' {ΘBar' | IsSDRFeasible ΘBar'}) := by
  obtain ⟨θ, hθ, -, -, hval⟩ :=
    exists_optimal_passiveRISVec_of_rank_le_one q A_bar hA A_tilde hSDR hMax hrank
  have hbdd_vec : BddAbove (sampledWorstObjVec q A_bar hA A_tilde '' {θ' | IsPassiveRISVec θ'}) :=
    (isCompact_passiveRISVec.image (continuous_sampledWorstObjVec q A_bar hA A_tilde)).bddAbove
  refine le_antisymm (sSup_sampledWorstObjVec_le_sSup_sdr q A_bar hA A_tilde) ?_
  rw [← hval]
  exact le_csSup hbdd_vec ⟨θ, hθ, rfl⟩

/-- Exact SDR tightness under rank-$1$ attainment: specialization of
`exists_optimal_passiveRISVec_of_rank_le_one` when $\mathrm{rank}(\overline{\boldsymbol{\Theta}})
= 1$. -/
theorem exists_optimal_passiveRISVec_of_rank_eq_one {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hSDR : IsSDRFeasible ΘBar)
    (hMax : IsMaxOn (sampledWorstObjSDR q A_bar hA A_tilde) {ΘBar' | IsSDRFeasible ΘBar'} ΘBar)
    (hrank : ΘBar.rank = 1) :
    ∃ θ : Fin N → ℂ, IsPassiveRISVec θ ∧ ΘBar = liftRISVec θ ∧
      IsMaxOn (sampledWorstObjVec q A_bar hA A_tilde) {θ' | IsPassiveRISVec θ'} θ ∧
      sampledWorstObjVec q A_bar hA A_tilde θ =
        sSup (sampledWorstObjSDR q A_bar hA A_tilde '' {ΘBar' | IsSDRFeasible ΘBar'}) :=
  exists_optimal_passiveRISVec_of_rank_le_one q A_bar hA A_tilde hSDR hMax hrank.le

/-- Under rank-$1$ attainment, the global suprema of the sampled RIS problem and its SDR
relaxation coincide identically. -/
theorem sSup_sampledWorstObjVec_eq_sSup_sdr_of_rank_eq_one {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hSDR : IsSDRFeasible ΘBar)
    (hMax : IsMaxOn (sampledWorstObjSDR q A_bar hA A_tilde) {ΘBar' | IsSDRFeasible ΘBar'} ΘBar)
    (hrank : ΘBar.rank = 1) :
    sSup (sampledWorstObjVec q A_bar hA A_tilde '' {θ | IsPassiveRISVec θ}) =
      sSup (sampledWorstObjSDR q A_bar hA A_tilde '' {ΘBar' | IsSDRFeasible ΘBar'}) :=
  sSup_sampledWorstObjVec_eq_sSup_sdr_of_rank_le_one q A_bar hA A_tilde hSDR hMax hrank.le

end SampledSDR

end

end Papers.arxiv_2105_03636
