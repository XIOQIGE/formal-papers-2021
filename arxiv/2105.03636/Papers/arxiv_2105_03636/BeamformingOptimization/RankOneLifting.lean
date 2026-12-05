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

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2105_03636.BeamformingOptimization.MRTReduction

/-!
# RIS-Only Reduction, Rank-One Semidefinite Lifting, and Spectral Equivalence

This module formalizes under standard Lean axioms the RIS-only worst-case objective reduction,
rank-one outer-product semidefinite lifting, spectral rank-one equivalence, and canonical bridges
to `Matrix.hermTraceInner` and RIS-relative spherical geometry for `arXiv:2105.03636v1`.

## Main declarations

- `Papers.arxiv_2105_03636.risObjectiveVec`,
  `Papers.arxiv_2105_03636.worstCaseRISObjVec`,
  `Papers.arxiv_2105_03636.worstCaseExpectedSNR_diagonal_mrtPrecoder_eq`,
  `Papers.arxiv_2105_03636.sup_p1_eq_const_mul_sup_pFD`,
  `Papers.arxiv_2105_03636.sup_p1_eq_const_mul_sup_pFD_geom`: reduced RIS-only quadratic
  objective, worst-case objective across target region $\mathcal{A}$, MRT precoding factorization,
  exact optimal-value reduction from Problem $P_1$ to Problem $P_{\mathrm{FD}}$, and direct
  specialization to canonical RIS-relative spherical angles `relElevation q` and `relAzimuth q`.
- `Papers.arxiv_2105_03636.risObjectiveMat`,
  `Papers.arxiv_2105_03636.risObjectiveMat_eq_hermTraceInner_div`,
  `Papers.arxiv_2105_03636.liftRISVec`, `Papers.arxiv_2105_03636.IsSDRFeasible`,
  `Papers.arxiv_2105_03636.risObjectiveMat_liftRISVec`,
  `Papers.arxiv_2105_03636.exists_eq_liftRISVec_of_posSemidef_of_rank_le_one`,
  `Papers.arxiv_2105_03636.sdrFeasible_inter_rank_le_one_eq_image_liftRISVec`,
  `Papers.arxiv_2105_03636.sdrFeasible_inter_rank_eq_one_eq_image_liftRISVec`,
  `Papers.arxiv_2105_03636.worstCaseRISObjMat`,
  `Papers.arxiv_2105_03636.sup_pFD_eq_sup_rankLeOneLifting`,
  `Papers.arxiv_2105_03636.sup_pFD_eq_sup_rankOneLifting`: lifted matrix trace objective,
  canonical `Matrix.hermTraceInner` bridge, outer-product lifting
  $\overline{\boldsymbol{\Theta}} = \boldsymbol{\theta} \boldsymbol{\theta}^{\mathrm{H}}$,
  spectral rank-one decomposition of positive semidefinite matrices, exact image characterization,
  and exact optimal-value agreement at $\mathrm{rank}(\overline{\boldsymbol{\Theta}}) = 1$.

## Source correspondence

- Section III (`main.tex:207`): canonical RIS-relative spherical elevation and azimuth maps
  `relElevation q` and `relAzimuth q` (`sup_p1_eq_const_mul_sup_pFD_geom`).
- Section IV.B (``, lines 445–464, `\eqref{eq:MRT}`, Problem
  `P_FD` ``, and `\eqref{eq:P_optim_Thetab_1}`): RIS-only reduction from
  Problem `P_1`, semidefinite lifting $\overline{\boldsymbol{\Theta}} =
  \boldsymbol{\theta}\boldsymbol{\theta}^{\mathrm{H}}$ (noting that at the passive origin
  $\boldsymbol{\theta} = \boldsymbol{0}$ one has $\mathrm{rank}(\overline{\boldsymbol{\Theta}})
  = 0$, whereas for $N \ge 1$ and positive semidefinite $\widetilde{\boldsymbol{A}}$ the
  $\mathrm{rank} = 1$ locus attains the exact same supremum as $|\theta_i|^2 \le 1$), and spectral
  rank-one equivalence.

## Formalization Notes

None in Section IV.
-/

public section

namespace Papers.arxiv_2105_03636

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Real NNReal ComplexConjugate ComplexOrder

/-! ### 3. RIS-only problem, rank-one semidefinite lifting, and spectral equivalence -/

section RankOneLifting

/-- Reduced RIS-only quadratic objective
$\mathrm{Re}(\boldsymbol{\theta}^{\mathrm{T}} \widetilde{\boldsymbol{A}} \boldsymbol{\theta}^*) /
\|\boldsymbol{q} - \boldsymbol{w}\|^2$ at target location $\boldsymbol{w}$ for RIS diagonal vector
$\boldsymbol{\theta} \in \mathbb{C}^N$. -/
def risObjectiveVec {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    (A_tilde : Matrix (Fin N) (Fin N) ℂ) (θ : Fin N → ℂ) : ℝ :=
  (dotProduct θ (A_tilde *ᵥ star θ)).re / ‖q - w‖ ^ 2

/-- Unfolding identity for `risObjectiveVec`. -/
theorem risObjectiveVec_def {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    (A_tilde : Matrix (Fin N) (Fin N) ℂ) (θ : Fin N → ℂ) :
    risObjectiveVec q w A_tilde θ = (dotProduct θ (A_tilde *ᵥ star θ)).re / ‖q - w‖ ^ 2 := by rfl

@[simp]
theorem risObjectiveVec_zero_right {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    (A_tilde : Matrix (Fin N) (Fin N) ℂ) :
    risObjectiveVec q w A_tilde 0 = 0 := by simp [risObjectiveVec]

/-- When the correlation matrix `A_tilde` is positive semidefinite, `risObjectiveVec` is
nonnegative for all RIS vectors $\boldsymbol{\theta}$. -/
theorem risObjectiveVec_nonneg {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    {A_tilde : Matrix (Fin N) (Fin N) ℂ} (hPSD : A_tilde.PosSemidef) (θ : Fin N → ℂ) :
    0 ≤ risObjectiveVec q w A_tilde θ := by
  rw [risObjectiveVec_def]
  refine div_nonneg ?_ (sq_nonneg _)
  have hstar : dotProduct θ (A_tilde *ᵥ star θ) = star (star θ) ⬝ᵥ (A_tilde *ᵥ star θ) := by
    rw [star_star]
  rw [hstar]
  exact hPSD.re_dotProduct_nonneg (star θ)

/-- Worst-case RIS vector objective $\inf_{\boldsymbol{w} \in \mathcal{A}}
\mathrm{Re}(\boldsymbol{\theta}^{\mathrm{T}} \widetilde{\boldsymbol{A}}(\boldsymbol{w})
\boldsymbol{\theta}^*) / \|\boldsymbol{q} - \boldsymbol{w}\|^2$ over a target region
$\mathcal{A}$. -/
def worstCaseRISObjVec {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 3)))
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) (θ : Fin N → ℂ) : ℝ :=
  sInf ((fun w ↦ risObjectiveVec q w (A_tilde w) θ) '' A)

/-- Unfolding identity for `worstCaseRISObjVec`. -/
theorem worstCaseRISObjVec_def {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 3)))
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) (θ : Fin N → ℂ) :
    worstCaseRISObjVec q A A_tilde θ =
      sInf ((fun w ↦ risObjectiveVec q w (A_tilde w) θ) '' A) := by rfl

@[simp]
theorem worstCaseRISObjVec_zero_right {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 3)))
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
    worstCaseRISObjVec q A A_tilde 0 = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [worstCaseRISObjVec]
  · have himg : (fun w ↦ risObjectiveVec q w (A_tilde w) 0) '' A = {0} := by
      ext y; simp only [Set.mem_image, risObjectiveVec_zero_right, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hA.some, hA.some_mem, hy.symm⟩⟩
    rw [worstCaseRISObjVec_def, himg, csInf_singleton]

theorem bddBelow_risObjectiveVec_image {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    {A : Set (EuclideanSpace ℝ (Fin 3))}
    {A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ∀ w ∈ A, (A_tilde w).PosSemidef) (θ : Fin N → ℂ) :
    BddBelow ((fun w ↦ risObjectiveVec q w (A_tilde w) θ) '' A) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact risObjectiveVec_nonneg q w (hPSD w hw) θ

theorem worstCaseRISObjVec_nonneg {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    {A : Set (EuclideanSpace ℝ (Fin 3))}
    {A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ∀ w ∈ A, (A_tilde w).PosSemidef) (θ : Fin N → ℂ) :
    0 ≤ worstCaseRISObjVec q A A_tilde θ := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [worstCaseRISObjVec]
  · refine le_csInf (hA.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact risObjectiveVec_nonneg q w (hPSD w hw) θ

private lemma sInf_image_const_mul {α : Type*} {s : Set α} (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) {f : α → ℝ} (hf : BddBelow (f '' s)) :
    sInf ((fun x ↦ c * f x) '' s) = c * sInf (f '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have himg : (fun x : α ↦ (0 : ℝ) * f x) '' s = {0} := by
      ext y; simp only [zero_mul, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hs.some, hs.some_mem, hy.symm⟩⟩
    rw [himg, csInf_singleton, zero_mul]
  · have ⟨b, hb⟩ := hf
    have hbdd : BddBelow ((fun x ↦ c * f x) '' s) :=
      ⟨c * b, Set.forall_mem_image.mpr fun x hx ↦
        mul_le_mul_of_nonneg_left (hb ⟨x, hx, rfl⟩) hc_pos.le⟩
    refine le_antisymm ?_ (le_csInf (hs.image _) <| Set.forall_mem_image.mpr fun x hx ↦
      mul_le_mul_of_nonneg_left (csInf_le hf ⟨x, hx, rfl⟩) hc_pos.le)
    rw [← div_le_iff₀' hc_pos]
    refine le_csInf (hs.image f) <| Set.forall_mem_image.mpr fun x hx ↦ ?_
    rw [div_le_iff₀' hc_pos]; exact csInf_le hbdd ⟨x, hx, rfl⟩

private lemma sSup_image_const_mul {α : Type*} {s : Set α} (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) {f : α → ℝ} (hf : BddAbove (f '' s)) :
    sSup ((fun x ↦ c * f x) '' s) = c * sSup (f '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have himg : (fun x : α ↦ (0 : ℝ) * f x) '' s = {0} := by
      ext y; simp only [zero_mul, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hs.some, hs.some_mem, hy.symm⟩⟩
    rw [himg, csSup_singleton, zero_mul]
  · have ⟨b, hb⟩ := hf
    have hbdd : BddAbove ((fun x ↦ c * f x) '' s) :=
      ⟨c * b, Set.forall_mem_image.mpr fun x hx ↦
        mul_le_mul_of_nonneg_left (hb ⟨x, hx, rfl⟩) hc_pos.le⟩
    refine le_antisymm (csSup_le (hs.image _) <| Set.forall_mem_image.mpr fun x hx ↦
      mul_le_mul_of_nonneg_left (le_csSup hf ⟨x, hx, rfl⟩) hc_pos.le) ?_
    rw [← le_div_iff₀' hc_pos]
    refine csSup_le (hs.image f) <| Set.forall_mem_image.mpr fun x hx ↦ ?_
    rw [le_div_iff₀' hc_pos]; exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Under MRT precoding and a diagonal RIS configuration $\mathrm{diag}(\boldsymbol{\theta})$,
`worstCaseExpectedSNR` factors into the constant $(\beta_0^2 P M) / (\|\boldsymbol{q}\|^2
\sigma_n^2)$ times the RIS-only worst-case objective `worstCaseRISObjVec`. -/
theorem worstCaseExpectedSNR_diagonal_mrtPrecoder_eq {N M : ℕ} {P β₀ σnSq : ℝ}
    (hP : 0 ≤ P) (hM : 0 < M) (hβ₀ : 0 ≤ β₀) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ 0)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : A.Nonempty) (hqw : ∀ w ∈ A, q ≠ w)
    (hσ : 0 < σnSq) {aBS : Fin M → ℂ} (haBS : ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ))
    (lam θR φR : ℝ) (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (θ : Fin N → ℂ) :
    worstCaseExpectedSNR β₀ lam θR φR θT φT σnSq q A σSq cBar aBS
        (Matrix.diagonal θ) (mrtPrecoder P aBS) =
      ((β₀ ^ 2 * P * (M : ℝ)) / (‖q‖ ^ 2 * σnSq)) *
        worstCaseRISObjVec q A (fun w ↦ tildeAMatrix lam θR φR (θT w) (φT w) σSq cBar) θ := by
  let c : ℝ := (β₀ ^ 2 * P * (M : ℝ)) / (‖q‖ ^ 2 * σnSq)
  have hc : 0 ≤ c := by positivity
  have himg :
      (fun w ↦ expectedSNR β₀ lam θR φR (θT w) (φT w) σnSq q w σSq cBar aBS
          (Matrix.diagonal θ) (mrtPrecoder P aBS)) '' A =
        (fun w ↦ c * risObjectiveVec q w
          (tildeAMatrix lam θR φR (θT w) (φT w) σSq cBar) θ) '' A := by
    refine Set.image_congr fun w hw ↦ ?_
    rw [expectedSNR_diagonal_eq_const_mul_reducedObj hβ₀ hq (hqw w hw) hσ,
      norm_bsBeamformingGain_mrtPrecoder_sq hP hM haBS, risObjectiveVec_def]
    dsimp only [c]; ring
  have hbdd := bddBelow_risObjectiveVec_image (A := A) q
    (fun w _ ↦ posSemidef_tildeAMatrix lam θR φR (θT w) (φT w) σSq cBar) θ
  rw [worstCaseExpectedSNR_def, himg, sInf_image_const_mul hA hc hbdd, ← worstCaseRISObjVec_def]

/-- Whenever $\widetilde{\boldsymbol{A}}(\boldsymbol{w})$ is positive semidefinite for all
$\boldsymbol{w} \in \mathcal{A}$, `worstCaseRISObjVec` is bounded above across all passive RIS
vectors $\boldsymbol{\theta}$. -/
theorem bddAbove_worstCaseRISObjVec {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    {A : Set (EuclideanSpace ℝ (Fin 3))}
    {A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ∀ w ∈ A, (A_tilde w).PosSemidef) :
    BddAbove (worstCaseRISObjVec q A A_tilde '' {θ : Fin N → ℂ | IsPassiveRISVec θ}) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨0, Set.forall_mem_image.mpr fun _ _ ↦ by simp [worstCaseRISObjVec]⟩
  · refine ⟨(∑ i : Fin N, ∑ j : Fin N, ‖A_tilde w₀ i j‖) / ‖q - w₀‖ ^ 2,
      Set.forall_mem_image.mpr fun θ hθ ↦ ?_⟩
    refine (csInf_le (bddBelow_risObjectiveVec_image q hPSD θ) ⟨w₀, hw₀, rfl⟩).trans ?_
    dsimp only; rw [risObjectiveVec_def]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    calc
      (dotProduct θ (A_tilde w₀ *ᵥ star θ)).re
        ≤ ‖dotProduct θ (A_tilde w₀ *ᵥ star θ)‖ := Complex.re_le_norm _
      _ = ‖∑ i : Fin N, ∑ j : Fin N, θ i * (A_tilde w₀ i j * star (θ j))‖ := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A_tilde w₀ i j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul, norm_mul, norm_star]
        have hi := hθ.norm_le_one i; have hj := hθ.norm_le_one j
        calc ‖θ i‖ * (‖A_tilde w₀ i j‖ * ‖θ j‖) ≤ 1 * (‖A_tilde w₀ i j‖ * 1) := by gcongr
          _ = ‖A_tilde w₀ i j‖ := by ring

/-- Exact optimal-value reduction of the joint BS-RIS max-min expected SNR problem to the RIS-only
max-min optimization problem under MRT precoding. -/
theorem sup_p1_eq_const_mul_sup_pFD {N M : ℕ} {P β₀ σnSq : ℝ}
    (hP : 0 ≤ P) (hM : 0 < M) (hβ₀ : 0 ≤ β₀) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ 0)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : A.Nonempty) (hqw : ∀ w ∈ A, q ≠ w)
    (hσ : 0 < σnSq) {aBS : Fin M → ℂ} (haBS : ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ))
    (lam θR φR : ℝ) (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) :
    sSup ((fun p : Matrix (Fin N) (Fin N) ℂ × (Fin M → ℂ) ↦
        worstCaseExpectedSNR β₀ lam θR φR θT φT σnSq q A σSq cBar aBS p.1 p.2) ''
        {p | IsPassiveRISMatrix p.1 ∧ IsFeasiblePrecoder P p.2}) =
      ((β₀ ^ 2 * P * (M : ℝ)) / (‖q‖ ^ 2 * σnSq)) *
        sSup (worstCaseRISObjVec q A
          (fun w ↦ tildeAMatrix lam θR φR (θT w) (φT w) σSq cBar) ''
          {θ | IsPassiveRISVec θ}) := by
  let c : ℝ := (β₀ ^ 2 * P * (M : ℝ)) / (‖q‖ ^ 2 * σnSq)
  have hc : 0 ≤ c := by positivity
  let A_tilde := fun w ↦ tildeAMatrix lam θR φR (θT w) (φT w) σSq cBar
  have hbdd_ris : BddAbove (worstCaseRISObjVec q A A_tilde '' {θ | IsPassiveRISVec θ}) :=
    bddAbove_worstCaseRISObjVec q fun w _ ↦ posSemidef_tildeAMatrix lam θR φR (θT w) (φT w) σSq cBar
  have hne_ris : ({θ : Fin N → ℂ | IsPassiveRISVec θ}).Nonempty := ⟨0, isPassiveRISVec_zero⟩
  have hne_p1 : ({p : Matrix (Fin N) (Fin N) ℂ × (Fin M → ℂ) |
      IsPassiveRISMatrix p.1 ∧ IsFeasiblePrecoder P p.2}).Nonempty :=
    ⟨(0, 0), isPassiveRISMatrix_zero, isFeasiblePrecoder_zero hP⟩
  have hle_c_sup : ∀ p : Matrix (Fin N) (Fin N) ℂ × (Fin M → ℂ),
      IsPassiveRISMatrix p.1 → IsFeasiblePrecoder P p.2 →
        worstCaseExpectedSNR β₀ lam θR φR θT φT σnSq q A σSq cBar aBS p.1 p.2 ≤
          c * sSup (worstCaseRISObjVec q A A_tilde '' {θ | IsPassiveRISVec θ}) := by
    intro p hpΘ hpv
    rcases hpΘ.exists_eq_diagonal with ⟨θ, hθ, hdiag⟩
    refine (worstCaseExpectedSNR_le_mrtPrecoder hP hM hσ.le haBS β₀ lam θR φR θT φT q A
      σSq cBar p.1 hpv).trans ?_
    rw [hdiag, worstCaseExpectedSNR_diagonal_mrtPrecoder_eq hP hM hβ₀ hq hA hqw hσ haBS
      lam θR φR θT φT σSq cBar θ]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd_ris ⟨θ, hθ, rfl⟩) hc
  have hbdd_p1 : BddAbove ((fun p : Matrix (Fin N) (Fin N) ℂ × (Fin M → ℂ) ↦
      worstCaseExpectedSNR β₀ lam θR φR θT φT σnSq q A σSq cBar aBS p.1 p.2) ''
      {p | IsPassiveRISMatrix p.1 ∧ IsFeasiblePrecoder P p.2}) :=
    ⟨c * sSup (worstCaseRISObjVec q A A_tilde '' {θ | IsPassiveRISVec θ}),
      Set.forall_mem_image.mpr fun p hp ↦ hle_c_sup p hp.1 hp.2⟩
  refine le_antisymm (csSup_le (hne_p1.image _) <|
    Set.forall_mem_image.mpr fun p hp ↦ hle_c_sup p hp.1 hp.2) ?_
  rw [← sSup_image_const_mul hne_ris hc hbdd_ris]
  refine csSup_le (hne_ris.image _) <| Set.forall_mem_image.mpr fun θ hθ ↦ ?_
  rw [← worstCaseExpectedSNR_diagonal_mrtPrecoder_eq hP hM hβ₀ hq hA hqw hσ haBS
    lam θR φR θT φT σSq cBar θ]
  exact le_csSup hbdd_p1 ⟨(Matrix.diagonal θ, mrtPrecoder P aBS),
    ⟨(isPassiveRISMatrix_diagonal_iff θ).mpr hθ, isFeasiblePrecoder_mrtPrecoder hP hM haBS⟩, rfl⟩

/-- Lifted matrix trace objective
$\mathrm{Re}(\mathrm{tr}(\widetilde{\boldsymbol{A}}^* \overline{\boldsymbol{\Theta}})) /
\|\boldsymbol{q} - \boldsymbol{w}\|^2$ at target location $\boldsymbol{w}$ for a lifted RIS
covariance matrix $\overline{\boldsymbol{\Theta}} \in \mathbb{C}^{N \times N}$. -/
def risObjectiveMat {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    (A_tilde : Matrix (Fin N) (Fin N) ℂ) (ΘBar : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (Matrix.trace (A_tilde.map star * ΘBar)).re / ‖q - w‖ ^ 2

/-- Unfolding identity for `risObjectiveMat`. -/
theorem risObjectiveMat_def {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    (A_tilde : Matrix (Fin N) (Fin N) ℂ) (ΘBar : Matrix (Fin N) (Fin N) ℂ) :
    risObjectiveMat q w A_tilde ΘBar =
      (Matrix.trace (A_tilde.map star * ΘBar)).re / ‖q - w‖ ^ 2 := by rfl

@[simp]
theorem risObjectiveMat_zero_right {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    (A_tilde : Matrix (Fin N) (Fin N) ℂ) :
    risObjectiveMat q w A_tilde 0 = 0 := by simp [risObjectiveMat]

theorem risObjectiveMat_add {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    (A_tilde Θ₁ Θ₂ : Matrix (Fin N) (Fin N) ℂ) :
    risObjectiveMat q w A_tilde (Θ₁ + Θ₂) =
      risObjectiveMat q w A_tilde Θ₁ + risObjectiveMat q w A_tilde Θ₂ := by
  rw [risObjectiveMat_def, risObjectiveMat_def, risObjectiveMat_def, mul_add, Matrix.trace_add,
    Complex.add_re, add_div]

theorem risObjectiveMat_smul {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    (A_tilde : Matrix (Fin N) (Fin N) ℂ) (c : ℝ) (ΘBar : Matrix (Fin N) (Fin N) ℂ) :
    risObjectiveMat q w A_tilde (c • ΘBar) = c * risObjectiveMat q w A_tilde ΘBar := by
  rw [risObjectiveMat_def, risObjectiveMat_def, mul_smul_comm, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul, mul_div_assoc]

/-- Rank-one semidefinite outer-product lifting
$\overline{\boldsymbol{\Theta}} = \boldsymbol{\theta} \boldsymbol{\theta}^{\mathrm{H}}$ mapping an
RIS reflection vector $\boldsymbol{\theta} \in \mathbb{C}^N$ to an $N \times N$ Hermitian positive
semidefinite matrix. -/
def liftRISVec {N : ℕ} (θ : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec θ (star θ)

/-- Unfolding identity for `liftRISVec`. -/
theorem liftRISVec_def {N : ℕ} (θ : Fin N → ℂ) :
    liftRISVec θ = Matrix.vecMulVec θ (star θ) := by rfl

@[simp]
theorem liftRISVec_apply {N : ℕ} (θ : Fin N → ℂ) (i j : Fin N) :
    liftRISVec θ i j = θ i * star (θ j) := by simp [liftRISVec, Matrix.vecMulVec_apply]

@[simp]
theorem liftRISVec_zero {N : ℕ} :
    liftRISVec (0 : Fin N → ℂ) = 0 := by ext; simp

/-- Every lifted outer-product matrix `liftRISVec θ` is positive semidefinite. -/
theorem posSemidef_liftRISVec {N : ℕ} (θ : Fin N → ℂ) :
    (liftRISVec θ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star θ

theorem isHermitian_liftRISVec {N : ℕ} (θ : Fin N → ℂ) :
    (liftRISVec θ).IsHermitian :=
  (posSemidef_liftRISVec θ).isHermitian

/-- Diagonal entries of `liftRISVec θ` equal the squared element magnitudes $|\theta_i|^2$. -/
theorem diag_liftRISVec {N : ℕ} (θ : Fin N → ℂ) (i : Fin N) :
    Matrix.diag (liftRISVec θ) i = ((‖θ i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.diag_apply, liftRISVec_apply, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow]

/-- Real part of the $i$-th diagonal entry of `liftRISVec θ` equals $|\theta_i|^2$. -/
theorem liftRISVec_diag_re {N : ℕ} (θ : Fin N → ℂ) (i : Fin N) :
    (liftRISVec θ i i).re = ‖θ i‖ ^ 2 := by
  have h := diag_liftRISVec θ i
  rw [Matrix.diag_apply] at h
  rw [h, Complex.ofReal_re]

/-- The diagonal bound $\mathrm{Re}([\overline{\boldsymbol{\Theta}}]_{ii}) \le 1$ on
$\overline{\boldsymbol{\Theta}} = \boldsymbol{\theta}\boldsymbol{\theta}^{\mathrm{H}}$ is
equivalent to the passive RIS constraint `IsPassiveRISVec θ`. -/
theorem re_diag_liftRISVec_le_one_iff {N : ℕ} (θ : Fin N → ℂ) :
    (∀ i : Fin N, (Matrix.diag (liftRISVec θ) i).re ≤ 1) ↔ IsPassiveRISVec θ := by
  simp_rw [Matrix.diag_apply, liftRISVec_diag_re, isPassiveRISVec_iff]

/-- `liftRISVec θ` vanishes if and only if `θ = 0`. -/
@[simp]
theorem liftRISVec_eq_zero_iff {N : ℕ} (θ : Fin N → ℂ) :
    liftRISVec θ = 0 ↔ θ = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hre : (liftRISVec θ i i).re = 0 := by rw [h]; simp
  rwa [liftRISVec_diag_re, sq_eq_zero_iff, norm_eq_zero] at hre

/-- Every lifted outer-product matrix `liftRISVec θ` has rank at most $1$. -/
theorem rank_liftRISVec_le_one {N : ℕ} (θ : Fin N → ℂ) :
    (liftRISVec θ).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le θ (star θ)

/-- `liftRISVec θ` has rank $0$ if and only if `θ = 0`. -/
theorem rank_liftRISVec_eq_zero_iff {N : ℕ} (θ : Fin N → ℂ) :
    (liftRISVec θ).rank = 0 ↔ θ = 0 := by
  have hH := isHermitian_liftRISVec θ
  rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heig : hH.eigenvalues = 0 := funext fun i ↦ by
      by_contra hne; exact h.false ⟨i, hne⟩
    exact (liftRISVec_eq_zero_iff θ).mp (hH.eigenvalues_eq_zero_iff.mp heig)
  · refine ⟨fun ⟨i, hi⟩ ↦ hi ?_⟩
    exact congrFun (hH.eigenvalues_eq_zero_iff.mpr (by simp [h])) i

/-- `liftRISVec θ` has rank exactly $1$ if and only if $\boldsymbol{\theta} \neq \boldsymbol{0}$. -/
theorem rank_liftRISVec_eq_one_iff {N : ℕ} (θ : Fin N → ℂ) :
    (liftRISVec θ).rank = 1 ↔ θ ≠ 0 := by
  have hle := rank_liftRISVec_le_one θ
  rw [← not_iff_not, not_ne_iff, ← rank_liftRISVec_eq_zero_iff θ]
  omega

/-- Conjugate trace-quadratic-form identity
$\mathrm{tr}(\widetilde{\boldsymbol{A}}^* \, \boldsymbol{\theta}\boldsymbol{\theta}^{\mathrm{H}}) =
(\boldsymbol{\theta}^{\mathrm{T}} \widetilde{\boldsymbol{A}} \boldsymbol{\theta}^*)^*$ valid for
every matrix $\widetilde{\boldsymbol{A}} \in \mathbb{C}^{N \times N}$. -/
theorem trace_map_star_mul_liftRISVec {N : ℕ} (A_tilde : Matrix (Fin N) (Fin N) ℂ)
    (θ : Fin N → ℂ) :
    Matrix.trace (A_tilde.map star * liftRISVec θ) =
      star (dotProduct θ (A_tilde *ᵥ star θ)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, liftRISVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- Exact objective agreement between the lifted trace objective `risObjectiveMat` on
`liftRISVec θ` and the vector quadratic objective `risObjectiveVec` for any matrix `A_tilde`. -/
theorem risObjectiveMat_liftRISVec {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    (A_tilde : Matrix (Fin N) (Fin N) ℂ) (θ : Fin N → ℂ) :
    risObjectiveMat q w A_tilde (liftRISVec θ) = risObjectiveVec q w A_tilde θ := by
  rw [risObjectiveMat_def, risObjectiveVec_def, trace_map_star_mul_liftRISVec, Complex.star_def,
    Complex.conj_re]

/-- Feasible spectrahedron predicate for the RIS semidefinite relaxation:
$\overline{\boldsymbol{\Theta}} \succeq \boldsymbol{0}$ and
$\mathrm{Re}([\overline{\boldsymbol{\Theta}}]_{ii}) \le 1$ for all $i \in \{1, \ldots, N\}$. -/
def IsSDRFeasible {N : ℕ} (ΘBar : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ΘBar.PosSemidef ∧ ∀ i : Fin N, (ΘBar i i).re ≤ 1

/-- Unfolding equivalence for `IsSDRFeasible`. -/
theorem isSDRFeasible_iff {N : ℕ} (ΘBar : Matrix (Fin N) (Fin N) ℂ) :
    IsSDRFeasible ΘBar ↔ ΘBar.PosSemidef ∧ ∀ i : Fin N, (ΘBar i i).re ≤ 1 := by rfl

theorem isSDRFeasible_zero {N : ℕ} :
    IsSDRFeasible (0 : Matrix (Fin N) (Fin N) ℂ) :=
  ⟨Matrix.PosSemidef.zero, fun _ ↦ by simp⟩

theorem isSDRFeasible_one {N : ℕ} :
    IsSDRFeasible (1 : Matrix (Fin N) (Fin N) ℂ) :=
  ⟨Matrix.PosSemidef.one, fun _ ↦ by simp⟩

/-- The SDR feasible spectrahedron `{ΘBar | IsSDRFeasible ΘBar}` is nonempty. -/
theorem sdrFeasible_nonempty {N : ℕ} :
    {ΘBar : Matrix (Fin N) (Fin N) ℂ | IsSDRFeasible ΘBar}.Nonempty :=
  ⟨0, isSDRFeasible_zero⟩

/-- Lifting any passive RIS vector $\boldsymbol{\theta}$ produces an SDR-feasible matrix
$\overline{\boldsymbol{\Theta}} = \boldsymbol{\theta}\boldsymbol{\theta}^{\mathrm{H}}$. -/
theorem isSDRFeasible_liftRISVec {N : ℕ} {θ : Fin N → ℂ} (hθ : IsPassiveRISVec θ) :
    IsSDRFeasible (liftRISVec θ) := by
  refine ⟨posSemidef_liftRISVec θ, fun i ↦ ?_⟩
  rw [liftRISVec_diag_re]; exact (isPassiveRISVec_iff θ).mp hθ i

/-- Spectral rank-one decomposition of positive semidefinite matrices: every positive semidefinite
matrix $\overline{\boldsymbol{\Theta}} \in \mathbb{C}^{N \times N}$ of rank at most $1$ is of the
form $\overline{\boldsymbol{\Theta}} = \boldsymbol{\theta}\boldsymbol{\theta}^{\mathrm{H}}$ for
some vector $\boldsymbol{\theta} \in \mathbb{C}^N$. -/
theorem exists_eq_liftRISVec_of_posSemidef_of_rank_le_one {N : ℕ}
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hPSD : ΘBar.PosSemidef) (hrank : ΘBar.rank ≤ 1) :
    ∃ θ : Fin N → ℂ, ΘBar = liftRISVec θ := by
  let hH : ΘBar.IsHermitian := hPSD.isHermitian
  have hcard : Fintype.card {i : Fin N // hH.eigenvalues i ≠ 0} ≤ 1 := by
    rwa [← hH.rank_eq_card_non_zero_eigs]
  by_cases hall : ∀ i : Fin N, hH.eigenvalues i = 0
  · exact ⟨0, by simp [hH.eigenvalues_eq_zero_iff.mp (funext hall)]⟩
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hother : ∀ j : Fin N, j ≠ i₀ → hH.eigenvalues j = 0 := fun j hj ↦ by
      by_contra hne
      have hsub : (⟨j, hne⟩ : {i : Fin N // hH.eigenvalues i ≠ 0}) = ⟨i₀, hi₀⟩ :=
        Fintype.card_le_one_iff.mp hcard _ _
      exact hj (Subtype.ext_iff.mp hsub)
    set U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    set d : Fin N → ℂ := Complex.ofReal ∘ hH.eigenvalues
    let θ : Fin N → ℂ := fun r ↦ (Real.sqrt (hH.eigenvalues i₀) : ℂ) * U r i₀
    refine ⟨θ, ?_⟩
    have hspec : ΘBar = U * Matrix.diagonal d * Uᴴ := by
      simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    have hlam_sq : ((hH.eigenvalues i₀ : ℝ) : ℂ) =
        (Real.sqrt (hH.eigenvalues i₀) : ℂ) * (Real.sqrt (hH.eigenvalues i₀) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hPSD.eigenvalues_nonneg i₀)]
    ext r s
    rw [hspec, Matrix.mul_apply, Finset.sum_eq_single i₀]
    · rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, liftRISVec_apply]
      change U r i₀ * (hH.eigenvalues i₀ : ℂ) * star (U s i₀) =
        ((Real.sqrt (hH.eigenvalues i₀) : ℂ) * U r i₀) *
          star ((Real.sqrt (hH.eigenvalues i₀) : ℂ) * U s i₀)
      rw [hlam_sq, star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    · intro j _ hj; rw [Matrix.mul_diagonal]
      change U r j * (hH.eigenvalues j : ℂ) * Uᴴ j s = 0
      rw [hother j hj, Complex.ofReal_zero, mul_zero, zero_mul]
    · intro hi₀_mem; exact absurd (Finset.mem_univ i₀) hi₀_mem

/-- Every SDR-feasible matrix $\overline{\boldsymbol{\Theta}}$ of rank at most $1$ factors as
$\overline{\boldsymbol{\Theta}} = \boldsymbol{\theta}\boldsymbol{\theta}^{\mathrm{H}}$ for a
passive RIS vector $\boldsymbol{\theta}$. -/
theorem exists_eq_liftRISVec_of_isSDRFeasible_of_rank_le_one {N : ℕ}
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hSDR : IsSDRFeasible ΘBar) (hrank : ΘBar.rank ≤ 1) :
    ∃ θ : Fin N → ℂ, IsPassiveRISVec θ ∧ ΘBar = liftRISVec θ := by
  obtain ⟨θ, rfl⟩ := exists_eq_liftRISVec_of_posSemidef_of_rank_le_one hSDR.1 hrank
  refine ⟨θ, ?_, rfl⟩
  rw [isPassiveRISVec_iff]; intro i; rw [← liftRISVec_diag_re]; exact hSDR.2 i

/-- Exact image characterization: the rank-$\le 1$ slice of the SDR spectrahedron coincides with
the image of all passive RIS vectors under `liftRISVec`. -/
theorem sdrFeasible_inter_rank_le_one_eq_image_liftRISVec {N : ℕ} :
    {ΘBar : Matrix (Fin N) (Fin N) ℂ | IsSDRFeasible ΘBar ∧ ΘBar.rank ≤ 1} =
      liftRISVec '' {θ : Fin N → ℂ | IsPassiveRISVec θ} := by
  ext ΘBar
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨hSDR, hrank⟩ ↦ ?_, ?_⟩
  · obtain ⟨θ, hθ, rfl⟩ := exists_eq_liftRISVec_of_isSDRFeasible_of_rank_le_one hSDR hrank
    exact ⟨θ, hθ, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨isSDRFeasible_liftRISVec hθ, rank_liftRISVec_le_one θ⟩

/-- Exact rank-$1$ slice characterization: the strictly rank-$1$ SDR-feasible matrices are
precisely `liftRISVec θ` for nonzero passive RIS vectors
$\boldsymbol{\theta} \neq \boldsymbol{0}$. -/
theorem sdrFeasible_inter_rank_eq_one_eq_image_liftRISVec {N : ℕ} :
    {ΘBar : Matrix (Fin N) (Fin N) ℂ | IsSDRFeasible ΘBar ∧ ΘBar.rank = 1} =
      liftRISVec '' {θ : Fin N → ℂ | IsPassiveRISVec θ ∧ θ ≠ 0} := by
  ext ΘBar
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨hSDR, hrank⟩ ↦ ?_, ?_⟩
  · obtain ⟨θ, hθ, rfl⟩ := exists_eq_liftRISVec_of_isSDRFeasible_of_rank_le_one hSDR hrank.le
    exact ⟨θ, ⟨hθ, (rank_liftRISVec_eq_one_iff θ).mp hrank⟩, rfl⟩
  · rintro ⟨θ, ⟨hθ, hne⟩, rfl⟩
    exact ⟨isSDRFeasible_liftRISVec hθ, (rank_liftRISVec_eq_one_iff θ).mpr hne⟩

/-- Worst-case lifted matrix RIS objective
$\inf_{\boldsymbol{w} \in \mathcal{A}} \mathrm{Re}(\mathrm{tr}(\widetilde{\boldsymbol{A}}^*
(\boldsymbol{w}) \overline{\boldsymbol{\Theta}})) / \|\boldsymbol{q} - \boldsymbol{w}\|^2$ across
a target region $\mathcal{A}$. -/
def worstCaseRISObjMat {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 3)))
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  sInf ((fun w ↦ risObjectiveMat q w (A_tilde w) ΘBar) '' A)

/-- Unfolding identity for `worstCaseRISObjMat`. -/
theorem worstCaseRISObjMat_def {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 3)))
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Matrix (Fin N) (Fin N) ℂ) :
    worstCaseRISObjMat q A A_tilde ΘBar =
      sInf ((fun w ↦ risObjectiveMat q w (A_tilde w) ΘBar) '' A) := by rfl

/-- Lifting an RIS vector preserves the worst-case RIS objective across any target region `A`. -/
theorem worstCaseRISObjMat_liftRISVec {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 3)))
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) (θ : Fin N → ℂ) :
    worstCaseRISObjMat q A A_tilde (liftRISVec θ) = worstCaseRISObjVec q A A_tilde θ := by
  simp_rw [worstCaseRISObjMat_def, worstCaseRISObjVec_def, risObjectiveMat_liftRISVec]

/-- Unconditional optimal-value equivalence between the RIS-only problem and its rank-$\le 1$
semidefinite lifting. -/
theorem sup_pFD_eq_sup_rankLeOneLifting {N : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 3)))
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
    sSup (worstCaseRISObjVec q A A_tilde '' {θ | IsPassiveRISVec θ}) =
      sSup (worstCaseRISObjMat q A A_tilde '' {ΘBar | IsSDRFeasible ΘBar ∧ ΘBar.rank ≤ 1}) := by
  have hcomp : worstCaseRISObjMat q A A_tilde ∘ liftRISVec = worstCaseRISObjVec q A A_tilde :=
    funext (worstCaseRISObjMat_liftRISVec q A A_tilde)
  rw [sdrFeasible_inter_rank_le_one_eq_image_liftRISVec, ← Set.image_comp, hcomp]

/-- When $N > 0$ and every spatial correlation matrix $\widetilde{\boldsymbol{A}}(\boldsymbol{w})$
is positive semidefinite on $\mathcal{A}$, the strictly rank-$1$ lifted problem attains the exact
same supremum as the passive RIS vector problem. -/
theorem sup_pFD_eq_sup_rankOneLifting {N : ℕ} (hN : 0 < N)
    (q : EuclideanSpace ℝ (Fin 3)) (A : Set (EuclideanSpace ℝ (Fin 3)))
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    (hPSD : ∀ w ∈ A, (A_tilde w).PosSemidef) :
    sSup (worstCaseRISObjVec q A A_tilde '' {θ | IsPassiveRISVec θ}) =
      sSup (worstCaseRISObjMat q A A_tilde '' {ΘBar | IsSDRFeasible ΘBar ∧ ΘBar.rank = 1}) := by
  have hbdd_vec : BddAbove (worstCaseRISObjVec q A A_tilde '' {θ | IsPassiveRISVec θ}) :=
    bddAbove_worstCaseRISObjVec q hPSD
  let θ₁ : Fin N → ℂ := fun _ ↦ 1
  have hθ₁_pass : IsPassiveRISVec θ₁ := by rw [isPassiveRISVec_iff]; intro _; simp [θ₁]
  have hθ₁_ne : θ₁ ≠ 0 := fun h0 ↦ by have h := congrFun h0 ⟨0, hN⟩; norm_num [θ₁] at h
  have hΘ₁_mem : liftRISVec θ₁ ∈ {ΘBar | IsSDRFeasible ΘBar ∧ ΘBar.rank = 1} :=
    ⟨isSDRFeasible_liftRISVec hθ₁_pass, (rank_liftRISVec_eq_one_iff θ₁).mpr hθ₁_ne⟩
  have hne_rk1 : ({ΘBar | IsSDRFeasible ΘBar ∧ ΘBar.rank = 1}).Nonempty := ⟨liftRISVec θ₁, hΘ₁_mem⟩
  have hsub_img :
      worstCaseRISObjMat q A A_tilde '' {ΘBar | IsSDRFeasible ΘBar ∧ ΘBar.rank = 1} ⊆
        worstCaseRISObjVec q A A_tilde '' {θ | IsPassiveRISVec θ} := by
    rintro _ ⟨ΘBar, ⟨hSDR, hrank⟩, rfl⟩
    obtain ⟨θ, hθ, rfl⟩ := exists_eq_liftRISVec_of_isSDRFeasible_of_rank_le_one hSDR hrank.le
    exact ⟨θ, hθ, (worstCaseRISObjMat_liftRISVec q A A_tilde θ).symm⟩
  have hbdd_rk1 :
      BddAbove (worstCaseRISObjMat q A A_tilde '' {ΘBar | IsSDRFeasible ΘBar ∧ ΘBar.rank = 1}) :=
    hbdd_vec.mono hsub_img
  refine le_antisymm ?_ (csSup_le_csSup hbdd_vec (hne_rk1.image _) hsub_img)
  refine csSup_le (Set.Nonempty.image _ ⟨0, isPassiveRISVec_zero⟩)
    (Set.forall_mem_image.mpr fun θ hθ ↦ ?_)
  by_cases hθ0 : θ = 0
  · subst hθ0; rw [worstCaseRISObjVec_zero_right]
    refine (worstCaseRISObjVec_nonneg q hPSD θ₁).trans ?_
    rw [← worstCaseRISObjMat_liftRISVec q A A_tilde θ₁]
    exact le_csSup hbdd_rk1 ⟨liftRISVec θ₁, hΘ₁_mem, rfl⟩
  · rw [← worstCaseRISObjMat_liftRISVec q A A_tilde θ]
    exact le_csSup hbdd_rk1
      ⟨liftRISVec θ, ⟨isSDRFeasible_liftRISVec hθ, (rank_liftRISVec_eq_one_iff θ).mpr hθ0⟩, rfl⟩

end RankOneLifting

/-! ### Canonical conic-duality and geometric specialization bridges -/

section CanonicalBridges

/-- Bridge identifying `risObjectiveMat` with the canonical Hermitian Frobenius trace inner
product `Matrix.hermTraceInner` from `PaperLib.Optimization.Conic.HermitianSemidefinite`,
divided by $\|\boldsymbol{q} - \boldsymbol{w}\|^2$. -/
theorem risObjectiveMat_eq_hermTraceInner_div {N : ℕ} (q w : EuclideanSpace ℝ (Fin 3))
    (A_tilde ΘBar : Matrix (Fin N) (Fin N) ℂ) :
    risObjectiveMat q w A_tilde ΘBar =
      Matrix.hermTraceInner (A_tilde.map star) ΘBar / ‖q - w‖ ^ 2 := by
  rw [risObjectiveMat_def, Matrix.hermTraceInner_def]

/-- Geometric specialization of `sup_p1_eq_const_mul_sup_pFD` directly to the canonical
RIS-relative spherical elevation and azimuth maps `relElevation q` and `relAzimuth q`
(`main.tex:207, 450–455`). -/
theorem sup_p1_eq_const_mul_sup_pFD_geom {N M : ℕ} {P β₀ σnSq : ℝ}
    (hP : 0 ≤ P) (hM : 0 < M) (hβ₀ : 0 ≤ β₀) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ 0)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : A.Nonempty) (hqw : ∀ w ∈ A, q ≠ w)
    (hσ : 0 < σnSq) {aBS : Fin M → ℂ} (haBS : ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ))
    (lam θR φR : ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) :
    sSup ((fun p : Matrix (Fin N) (Fin N) ℂ × (Fin M → ℂ) ↦
        worstCaseExpectedSNR β₀ lam θR φR (relElevation q) (relAzimuth q)
          σnSq q A σSq cBar aBS p.1 p.2) ''
        {p | IsPassiveRISMatrix p.1 ∧ IsFeasiblePrecoder P p.2}) =
      ((β₀ ^ 2 * P * (M : ℝ)) / (‖q‖ ^ 2 * σnSq)) *
        sSup (worstCaseRISObjVec q A
          (fun w ↦ tildeAMatrix lam θR φR (relElevation q w) (relAzimuth q w) σSq cBar) ''
          {θ | IsPassiveRISVec θ}) :=
  sup_p1_eq_const_mul_sup_pFD hP hM hβ₀ hq hA hqw hσ haBS lam θR φR
    (relElevation q) (relAzimuth q) σSq cBar

end CanonicalBridges

end

end Papers.arxiv_2105_03636
