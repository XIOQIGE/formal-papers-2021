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

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2105_03636.BeamformingOptimization
public import Papers.arxiv_2105_03636.FairRiFe

/-!
# SDR Objective Realness, Epigraph Bisection SDP, and Conic-Duality Bridges

This module formalizes under standard Lean axioms the realness and nonnegativity of the lifted
semidefinite relaxation (SDR) trace objective, finite-sample discretization bounds, the epigraph /
bisection SDP reformulation with convexity, compactness, and global attainment, and canonical
conic-duality bridges into `Matrix.HermFrobenius` and `ProperCone.hermPsdCone` for
`arXiv:2105.03636v1`.

## Main declarations

- `Papers.arxiv_2105_03636.im_trace_map_star_mul_eq_zero`,
  `Papers.arxiv_2105_03636.risObjectiveMat_ofReal_eq_trace_div`,
  `Papers.arxiv_2105_03636.trace_map_star_mul_re_nonneg`,
  `Papers.arxiv_2105_03636.risObjectiveMat_nonneg`,
  `Papers.arxiv_2105_03636.sampledWorstObjSDR_nonneg`: lossless realness and nonnegativity of
  the lifted SDR trace objective `risObjectiveMat` and `sampledWorstObjSDR` for Hermitian and
  positive semidefinite matrices.
- `Papers.arxiv_2105_03636.isSDRFeasible_iff_complexOrder`,
  `Papers.arxiv_2105_03636.worstCaseRISObjVec_coe_finset_eq`,
  `Papers.arxiv_2105_03636.worstCaseRISObjMat_coe_finset_eq`,
  `Papers.arxiv_2105_03636.worstCaseRISObjVec_le_sampledWorstObjVec`,
  `Papers.arxiv_2105_03636.worstCaseRISObjMat_le_sampledWorstObjSDR`,
  `Papers.arxiv_2105_03636.IsSDREpigraphFeasible`,
  `Papers.arxiv_2105_03636.isSDREpigraphFeasible_iff`,
  `Papers.arxiv_2105_03636.isSDREpigraphFeasible_iff_le_sampledWorstObjSDR`,
  `Papers.arxiv_2105_03636.sdrEpigraphFeasible_anti`,
  `Papers.arxiv_2105_03636.convex_sdrEpigraphFeasible`,
  `Papers.arxiv_2105_03636.isCompact_sdrEpigraphFeasible`,
  `Papers.arxiv_2105_03636.sSup_sdrEpigraph_eq_sSup_sampledWorstObjSDR`,
  `Papers.arxiv_2105_03636.exists_isSDREpigraphFeasible_sSup`: complex partial-order
  characterization, Monte Carlo discretization inequalities, and the epigraph / bisection SDP
  reformulation with convexity, compactness, supremum equivalence, and attainment.
- `Papers.arxiv_2105_03636.isSDRFeasible_iff_hermFrobenius`,
  `Papers.arxiv_2105_03636.risObjectiveMat_eq_hermFrobenius_inner_div`: canonical conic-duality
  bridges connecting `IsSDRFeasible` and `risObjectiveMat` to `Matrix.HermFrobenius` and
  `ProperCone.hermPsdCone` from `PaperLib.Optimization.Conic.HermitianSemidefinite`.

## Source correspondence

- Section IV.B (``, `\eqref{eq:P_optim_Thetab_1}`, Problem `P_FD_SDR`
  ``, and the bisection SDP reformulation on `main.tex:471`): lossless
  realness of the trace objective, finite-sample discretization bounds, epigraph SDP feasibility
  and optimal-value attainment, and Hermitian Frobenius cone equivalence.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_03636

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

/-! ### 1. Lossless realness and nonnegativity of the lifted SDR objective -/

section ObjectiveRealness

/-- For Hermitian matrices `A_tilde` and `ΘBar`, `Matrix.trace (A_tilde.map star * ΘBar)` has
zero imaginary part. -/
theorem im_trace_map_star_mul_eq_zero {N : ℕ} {A_tilde ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hA : A_tilde.IsHermitian) (hΘ : ΘBar.IsHermitian) :
    (Matrix.trace (A_tilde.map star * ΘBar)).im = 0 := by
  have hB : (A_tilde.map star).IsHermitian := hA.map star (fun _ ↦ rfl)
  have hstar : star (Matrix.trace (A_tilde.map star * ΘBar)) =
      Matrix.trace (A_tilde.map star * ΘBar) := by
    calc
      star (Matrix.trace (A_tilde.map star * ΘBar))
        = Matrix.trace ((A_tilde.map star * ΘBar)ᴴ) := (Matrix.trace_conjTranspose _).symm
      _ = Matrix.trace (ΘBarᴴ * (A_tilde.map star)ᴴ) := by rw [Matrix.conjTranspose_mul]
      _ = Matrix.trace (ΘBar * A_tilde.map star) := by rw [hΘ.eq, hB.eq]
      _ = Matrix.trace (A_tilde.map star * ΘBar) := Matrix.trace_mul_comm _ _
  exact Complex.conj_eq_iff_im.mp hstar

private theorem trace_map_star_mul_eq_ofReal_re {N : ℕ} {A_tilde ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hA : A_tilde.IsHermitian) (hΘ : ΘBar.IsHermitian) :
    Matrix.trace (A_tilde.map star * ΘBar) =
      ((Matrix.trace (A_tilde.map star * ΘBar)).re : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im, im_trace_map_star_mul_eq_zero hA hΘ])

/-- For Hermitian `A_tilde` and `ΘBar`, taking the real part in `risObjectiveMat` is lossless. -/
theorem risObjectiveMat_ofReal_eq_trace_div {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    {A_tilde ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hA : A_tilde.IsHermitian) (hΘ : ΘBar.IsHermitian) :
    (risObjectiveMat q w A_tilde ΘBar : ℂ) =
      Matrix.trace (A_tilde.map star * ΘBar) / ((‖q - w‖ ^ 2 : ℝ) : ℂ) := by
  rw [risObjectiveMat_def, Complex.ofReal_div, ← trace_map_star_mul_eq_ofReal_re hA hΘ]

/-- For positive semidefinite `A_tilde` and `ΘBar`, the real part of
`Matrix.trace (A_tilde.map star * ΘBar)` is nonnegative. -/
theorem trace_map_star_mul_re_nonneg {N : ℕ} {A_tilde ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hA : A_tilde.PosSemidef) (hΘ : ΘBar.PosSemidef) :
    0 ≤ (Matrix.trace (A_tilde.map star * ΘBar)).re := by
  have hmap : A_tilde.map star = A_tilde.transpose := by
    ext i j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congr_fun (congr_fun hA.isHermitian.eq j) i
  have hB : (A_tilde.map star).PosSemidef := by rw [hmap]; exact hA.transpose
  let L : Matrix (Fin N) (Fin N) ℂ := posSemidefSqrt hΘ
  have htr : Matrix.trace (A_tilde.map star * ΘBar) =
      Matrix.trace (Lᴴ * A_tilde.map star * L) := by
    calc
      Matrix.trace (A_tilde.map star * ΘBar)
        = Matrix.trace ((A_tilde.map star * L) * Lᴴ) := by
            rw [← posSemidefSqrt_mul_conjTranspose hΘ, Matrix.mul_assoc]
      _ = Matrix.trace (Lᴴ * (A_tilde.map star * L)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Lᴴ * A_tilde.map star * L) := by rw [Matrix.mul_assoc]
  have hC : (Lᴴ * A_tilde.map star * L).PosSemidef := hB.conjTranspose_mul_mul_same L
  rw [htr, Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (Complex.le_def.mp (hC.diag_nonneg (i := i))).1

/-- For positive semidefinite `A_tilde` and `ΘBar`, `risObjectiveMat q w A_tilde ΘBar` is
nonnegative. -/
theorem risObjectiveMat_nonneg {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    {A_tilde ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hA : A_tilde.PosSemidef) (hΘ : ΘBar.PosSemidef) :
    0 ≤ risObjectiveMat q w A_tilde ΘBar := by
  rw [risObjectiveMat_def]
  exact div_nonneg (trace_map_star_mul_re_nonneg hA hΘ) (sq_nonneg _)

/-- For positive semidefinite correlation matrices on `A_bar` and positive semidefinite `ΘBar`,
the sampled worst-case SDR objective is nonnegative. -/
theorem sampledWorstObjSDR_nonneg {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    {A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ∀ w ∈ A_bar, (A_tilde w).PosSemidef)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hΘ : ΘBar.PosSemidef) :
    0 ≤ sampledWorstObjSDR q A_bar hA A_tilde ΘBar := by
  rw [sampledWorstObjSDR_def, Finset.le_inf'_iff]
  exact fun w hw ↦ risObjectiveMat_nonneg q w (hPSD w hw) hΘ

end ObjectiveRealness

/-! ### 2. Complex order, sample discretization, and epigraph SDP reformulation -/

section EpigraphSDP

/-- Equivalence between `IsSDRFeasible ΘBar` and the complex partial-order diagonal bound
`ΘBar i i ≤ 1` (since positive semidefiniteness forces real diagonal entries). -/
theorem isSDRFeasible_iff_complexOrder {N : ℕ} (ΘBar : Matrix (Fin N) (Fin N) ℂ) :
    IsSDRFeasible ΘBar ↔ ΘBar.PosSemidef ∧ ∀ i : Fin N, ΘBar i i ≤ 1 := by
  rw [isSDRFeasible_iff]
  refine ⟨fun ⟨hPSD, hdiag⟩ ↦ ⟨hPSD, fun i ↦ ?_⟩, fun ⟨hPSD, hdiag⟩ ↦ ⟨hPSD, fun i ↦ ?_⟩⟩
  · have him : (ΘBar i i).im = 0 := Complex.conj_eq_iff_im.mp (hPSD.isHermitian.apply i i)
    exact Complex.le_def.mpr ⟨hdiag i, by simpa using him⟩
  · exact (Complex.le_def.mp (hdiag i)).1

/-- On any nonempty finite sample set `A_bar`, `worstCaseRISObjVec` over `(A_bar : Set _)`
agrees identically with `sampledWorstObjVec`. -/
theorem worstCaseRISObjVec_coe_finset_eq {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) (θ : Fin N → ℂ) :
    worstCaseRISObjVec q (A_bar : Set (EuclideanSpace ℝ (Fin 3))) A_tilde θ =
      sampledWorstObjVec q A_bar hA A_tilde θ := by
  rw [worstCaseRISObjVec_def, sampledWorstObjVec_def, Finset.inf'_eq_csInf_image]

/-- On any nonempty finite sample set `A_bar`, `worstCaseRISObjMat` over `(A_bar : Set _)`
agrees identically with `sampledWorstObjSDR`. -/
theorem worstCaseRISObjMat_coe_finset_eq {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Matrix (Fin N) (Fin N) ℂ) :
    worstCaseRISObjMat q (A_bar : Set (EuclideanSpace ℝ (Fin 3))) A_tilde ΘBar =
      sampledWorstObjSDR q A_bar hA A_tilde ΘBar := by
  rw [worstCaseRISObjMat_def, sampledWorstObjSDR_def, Finset.inf'_eq_csInf_image]

/-- Monte Carlo discretization upper bound for `worstCaseRISObjVec`: whenever a nonempty finite
sample set `A_bar` lies inside `A` and `A_tilde` is positive semidefinite on `A`, the continuous
worst-case objective is bounded above by the finite-sample worst-case objective. -/
theorem worstCaseRISObjVec_le_sampledWorstObjVec {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    {A : Set (EuclideanSpace ℝ (Fin 3))} {A_bar : Finset (EuclideanSpace ℝ (Fin 3))}
    (hA : A_bar.Nonempty) (hsub : (A_bar : Set (EuclideanSpace ℝ (Fin 3))) ⊆ A)
    {A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ∀ w ∈ A, (A_tilde w).PosSemidef) (θ : Fin N → ℂ) :
    worstCaseRISObjVec q A A_tilde θ ≤ sampledWorstObjVec q A_bar hA A_tilde θ := by
  rw [← worstCaseRISObjVec_coe_finset_eq q A_bar hA, worstCaseRISObjVec_def,
    worstCaseRISObjVec_def]
  exact csInf_le_csInf (bddBelow_risObjectiveVec_image q hPSD θ)
    ((Finset.coe_nonempty.mpr hA).image _) (Set.image_mono hsub)

/-- Monte Carlo discretization upper bound for `worstCaseRISObjMat`: whenever a nonempty finite
sample set `A_bar` lies inside `A`, `A_tilde` is positive semidefinite on `A`, and `ΘBar` is
positive semidefinite, the continuous worst-case SDR objective is bounded above by the
finite-sample SDR objective. -/
theorem worstCaseRISObjMat_le_sampledWorstObjSDR {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    {A : Set (EuclideanSpace ℝ (Fin 3))} {A_bar : Finset (EuclideanSpace ℝ (Fin 3))}
    (hA : A_bar.Nonempty) (hsub : (A_bar : Set (EuclideanSpace ℝ (Fin 3))) ⊆ A)
    {A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ∀ w ∈ A, (A_tilde w).PosSemidef)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hΘ : ΘBar.PosSemidef) :
    worstCaseRISObjMat q A A_tilde ΘBar ≤ sampledWorstObjSDR q A_bar hA A_tilde ΘBar := by
  have hbdd : BddBelow ((fun w ↦ risObjectiveMat q w (A_tilde w) ΘBar) '' A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact risObjectiveMat_nonneg q w (hPSD w hw) hΘ
  rw [← worstCaseRISObjMat_coe_finset_eq q A_bar hA, worstCaseRISObjMat_def,
    worstCaseRISObjMat_def]
  exact csInf_le_csInf hbdd ((Finset.coe_nonempty.mpr hA).image _) (Set.image_mono hsub)

/-- Epigraph feasibility predicate for the bisection SDP reformulation of the sampled SDR problem:
`ΘBar` is SDR-feasible and achieves lifted objective at least `t` at every sample `w ∈ A_bar`. -/
def IsSDREpigraphFeasible {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3)))
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : Prop :=
  IsSDRFeasible ΘBar ∧ ∀ w ∈ A_bar, t ≤ risObjectiveMat q w (A_tilde w) ΘBar

/-- Unfolding equivalence for `IsSDREpigraphFeasible`. -/
theorem isSDREpigraphFeasible_iff {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3)))
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    IsSDREpigraphFeasible q A_bar A_tilde ΘBar t ↔
      IsSDRFeasible ΘBar ∧ ∀ w ∈ A_bar, t ≤ risObjectiveMat q w (A_tilde w) ΘBar := by
  rfl

/-- Epigraph feasibility at level `t` is equivalent to SDR feasibility together with
`t ≤ sampledWorstObjSDR q A_bar hA A_tilde ΘBar`. -/
theorem isSDREpigraphFeasible_iff_le_sampledWorstObjSDR {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    IsSDREpigraphFeasible q A_bar A_tilde ΘBar t ↔
      IsSDRFeasible ΘBar ∧ t ≤ sampledWorstObjSDR q A_bar hA A_tilde ΘBar := by
  rw [isSDREpigraphFeasible_iff, sampledWorstObjSDR_def, Finset.le_inf'_iff]

/-- Antitonicity of epigraph feasibility in the threshold parameter `t`. -/
theorem sdrEpigraphFeasible_anti {N : ℕ} {q : EuclideanSpace ℝ (Fin 3)}
    {A_bar : Finset (EuclideanSpace ℝ (Fin 3))}
    {A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ}
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (h : IsSDREpigraphFeasible q A_bar A_tilde ΘBar t₂) :
    IsSDREpigraphFeasible q A_bar A_tilde ΘBar t₁ :=
  ⟨h.1, fun w hw ↦ ht.trans (h.2 w hw)⟩

/-- Convexity of `{ΘBar | IsSDREpigraphFeasible q A_bar A_tilde ΘBar t}` over `ℝ`. -/
theorem convex_sdrEpigraphFeasible {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3)))
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    Convex ℝ {ΘBar | IsSDREpigraphFeasible q A_bar A_tilde ΘBar t} := by
  intro Θ₁ h₁ Θ₂ h₂ a b ha hb hab
  refine ⟨convex_sdrFeasible h₁.1 h₂.1 ha hb hab, fun w hw ↦ ?_⟩
  rw [risObjectiveMat_add, risObjectiveMat_smul, risObjectiveMat_smul]
  calc
    t = a * t + b * t := by rw [← add_mul, hab, one_mul]
    _ ≤ a * risObjectiveMat q w (A_tilde w) Θ₁ + b * risObjectiveMat q w (A_tilde w) Θ₂ :=
      add_le_add (mul_le_mul_of_nonneg_left (h₁.2 w hw) ha)
        (mul_le_mul_of_nonneg_left (h₂.2 w hw) hb)

/-- Compactness of `{ΘBar | IsSDREpigraphFeasible q A_bar A_tilde ΘBar t}`. -/
theorem isCompact_sdrEpigraphFeasible {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3)))
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    IsCompact {ΘBar | IsSDREpigraphFeasible q A_bar A_tilde ΘBar t} := by
  have heq : {ΘBar | IsSDREpigraphFeasible q A_bar A_tilde ΘBar t} =
      {ΘBar | IsSDRFeasible ΘBar} ∩
        ⋂ w ∈ A_bar, {ΘBar | t ≤ risObjectiveMat q w (A_tilde w) ΘBar} := by
    ext ΘBar
    simp [isSDREpigraphFeasible_iff]
  rw [heq]
  exact isCompact_sdrFeasible.inter_right (isClosed_biInter fun w _ ↦
    isClosed_le continuous_const (continuous_risObjectiveMat q w (A_tilde w)))

/-- Equivalence between the epigraph supremum and the optimal value of the sampled SDR problem. -/
theorem sSup_sdrEpigraph_eq_sSup_sampledWorstObjSDR {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
    sSup {t : ℝ | ∃ ΘBar, IsSDREpigraphFeasible q A_bar A_tilde ΘBar t} =
      sSup (sampledWorstObjSDR q A_bar hA A_tilde '' {ΘBar | IsSDRFeasible ΘBar}) := by
  set S : Set ℝ := {t : ℝ | ∃ ΘBar, IsSDREpigraphFeasible q A_bar A_tilde ΘBar t}
  set T : Set ℝ := sampledWorstObjSDR q A_bar hA A_tilde '' {ΘBar | IsSDRFeasible ΘBar}
  have hT_ne : T.Nonempty := ⟨_, ⟨0, isSDRFeasible_zero, rfl⟩⟩
  have hT_bdd : BddAbove T := bddAbove_sampledWorstObjSDR q A_bar hA A_tilde
  have hS_ne : S.Nonempty :=
    ⟨sampledWorstObjSDR q A_bar hA A_tilde 0, 0,
      (isSDREpigraphFeasible_iff_le_sampledWorstObjSDR q A_bar hA A_tilde 0 _).mpr
        ⟨isSDRFeasible_zero, le_rfl⟩⟩
  have hS_bdd : BddAbove S := by
    rcases hT_bdd with ⟨M, hM⟩
    refine ⟨M, fun t ⟨ΘBar, hΘ⟩ ↦ ?_⟩
    rw [isSDREpigraphFeasible_iff_le_sampledWorstObjSDR q A_bar hA A_tilde] at hΘ
    exact hΘ.2.trans (hM ⟨ΘBar, hΘ.1, rfl⟩)
  apply le_antisymm
  · refine csSup_le hS_ne fun t ⟨ΘBar, hΘ⟩ ↦ ?_
    rw [isSDREpigraphFeasible_iff_le_sampledWorstObjSDR q A_bar hA A_tilde] at hΘ
    exact hΘ.2.trans (le_csSup hT_bdd ⟨ΘBar, hΘ.1, rfl⟩)
  · refine csSup_le hT_ne fun y ⟨ΘBar, hΘ, hy⟩ ↦ hy ▸ le_csSup hS_bdd ⟨ΘBar, ?_⟩
    exact (isSDREpigraphFeasible_iff_le_sampledWorstObjSDR q A_bar hA A_tilde ΘBar _).mpr
      ⟨hΘ, le_rfl⟩

/-- Attainment of the epigraph supremum: there exists an SDR-feasible matrix `ΘBar` achieving
epigraph feasibility at the supremum level
`sSup {t : ℝ | ∃ ΘBar', IsSDREpigraphFeasible q A_bar A_tilde ΘBar' t}`. -/
theorem exists_isSDREpigraphFeasible_sSup {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
    ∃ ΘBar : Matrix (Fin N) (Fin N) ℂ,
      IsSDREpigraphFeasible q A_bar A_tilde ΘBar
        (sSup {t : ℝ | ∃ ΘBar', IsSDREpigraphFeasible q A_bar A_tilde ΘBar' t}) := by
  obtain ⟨ΘBar, hSDR, hMax⟩ := exists_isMaxOn_sdrFeasible q A_bar hA A_tilde
  refine ⟨ΘBar, (isSDREpigraphFeasible_iff_le_sampledWorstObjSDR q A_bar hA A_tilde ΘBar _).mpr
    ⟨hSDR, ?_⟩⟩
  rw [sSup_sdrEpigraph_eq_sSup_sampledWorstObjSDR q A_bar hA A_tilde]
  exact csSup_le (sdrFeasible_nonempty.image _) <|
    Set.forall_mem_image.mpr fun _ hSDR' ↦ hMax hSDR'

end EpigraphSDP

/-! ### 3. Canonical conic-duality bridges -/

section ConicDualityBridges

/-- Canonical cone characterization of `IsSDRFeasible` in the Hermitian Frobenius Hilbert space
`Matrix.HermFrobenius (Fin N)` via `ProperCone.hermPsdCone (Fin N)`. -/
theorem isSDRFeasible_iff_hermFrobenius {N : ℕ} (ΘBar : Matrix (Fin N) (Fin N) ℂ) :
    IsSDRFeasible ΘBar ↔
      ∃ hH : ΘBar.IsHermitian,
        (⟨ΘBar, hH⟩ : Matrix.HermFrobenius (Fin N)) ∈ ProperCone.hermPsdCone (Fin N) ∧
          ∀ i : Fin N, (ΘBar i i).re ≤ 1 := by
  rw [isSDRFeasible_iff]
  refine ⟨fun ⟨hPSD, hdiag⟩ ↦ ⟨hPSD.isHermitian, ?_, hdiag⟩, fun ⟨_, hmem, hdiag⟩ ↦ ⟨?_, hdiag⟩⟩
  · exact (ProperCone.mem_hermPsdCone_iff (X := ⟨ΘBar, hPSD.isHermitian⟩)).mpr hPSD
  · exact (ProperCone.mem_hermPsdCone_iff).mp hmem

/-- Bridge identifying `risObjectiveMat` for Hermitian matrices `A_tilde` and `ΘBar` with the
real inner product on `Matrix.HermFrobenius (Fin N)` divided by
$\|\boldsymbol{q} - \boldsymbol{w}\|^2$. -/
theorem risObjectiveMat_eq_hermFrobenius_inner_div {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    {A_tilde ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hA : A_tilde.IsHermitian) (hΘ : ΘBar.IsHermitian) :
    risObjectiveMat q w A_tilde ΘBar =
      inner ℝ (⟨A_tilde.map star, hA.map star (fun _ ↦ rfl)⟩ : Matrix.HermFrobenius (Fin N))
        ⟨ΘBar, hΘ⟩ / ‖q - w‖ ^ 2 := by
  rw [risObjectiveMat_def, Matrix.HermFrobenius.inner_eq_re_trace_mul]
  rfl

end ConicDualityBridges

end

end Papers.arxiv_2105_03636
