module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Pang, Menglong Xue, Na Xu, "A New
   Sequential Optimality Condition of Cardinality-Constrained Optimization Problems and
   Application", arXiv:2110.01220, https://arxiv.org/abs/2110.01220. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01220.AugmentedLagrangian
public import Papers.arxiv_2110_01220.ConstraintQualification

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Main Convergence Theorems for the Safeguarded Augmented Lagrangian Method (SALM)

Main global convergence results of Section 5 of `arXiv:2110.01220v1` for the Safeguarded Augmented
Lagrangian Method (`SALMTrace`, `CardinalityProgram.IsSALMRun`) applied to the continuous
relaxation of a cardinality-constrained optimization problem (`CardinalityProgram`):

1. **Convergence to CC-PAM-stationarity (Theorem 5.1)**: every relaxed-feasible accumulation
   point `(xStar, yStar)` of a SALM run on a smooth cardinality-constrained program with
   semialgebraic constraints yields a CC-PAM-stationary point `xStar`
   (`CardinalityProgram.IsSALMRun.isCCPAMStationary_of_isAccumulationPoint`). The proof splits
   according to whether the penalty sequence `tr.rho` stays bounded (extracting a convergent
   multiplier subsequence and applying `pamCone_zero_subset_pamUpperLimit`) or diverges to `+∞`
   (applying the Kurdyka–Łojasiewicz inequality of `pureRelaxPenalty` to control the Hadamard
   complementarity multipliers and splitting on boundedness of the multiplier sup-norm `π_k`).
2. **Convergence to CC-M-stationarity and CC-S-stationarity under CC-PAM-regularity (Theorem 5.2)**:
   when `xStar` additionally satisfies `CardinalityProgram.IsCCPAMRegular xStar`, `(xStar, yStar)`
   is relaxed CC-M-stationary and there exists `zStar : EuclideanSpace ℝ (Fin n)` such that
   `(xStar, zStar)` is CC-S-stationary
   (`CardinalityProgram.IsSALMRun.isRelaxCCMStationary_and_exists_isCCSStationary`).
3. **Intended-domain joint non-vacuity benchmark**: concrete verification on `exam1Program`
   (`n = 3`, `m = 1`, `p = 0`, `sparsityBound = 2`) that all hypotheses of Theorems 5.1 and 5.2
   are jointly inhabited (`salm_convergence_nonvacuous_on_exam1`).

## Main declarations

- `CardinalityProgram.IsSALMRun.isCCPAMStationary_of_isAccumulationPoint`
- `CardinalityProgram.IsSALMRun.isRelaxCCMStationary_and_exists_isCCSStationary`
- `exam1OptAux`, `exam1OptTrace`, `salm_convergence_nonvacuous_on_exam1`

## Source correspondence

Anchored to `arXiv:2110.01220v1`, Section 5 (lines 579–777):
- Lines 579–769, Theorem 5.1 (``):
  `CardinalityProgram.IsSALMRun.isCCPAMStationary_of_isAccumulationPoint`.
- Lines 775–777, Theorem 5.2:
  `CardinalityProgram.IsSALMRun.isRelaxCCMStationary_and_exists_isCCSStationary`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2110_01220

open Optimization

section PrivateConvergenceHelpers

private lemma continuous_gradient_of_contDiff1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (∇ φ) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

private lemma tendsto_sum_finset_vec {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_gradCombo_seq {n m p : ℕ} {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muSeq : ℕ → EuclideanSpace ℝ (Fin p)} {muStar : EuclideanSpace ℝ (Fin p)}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) (hlam : Tendsto lamSeq atTop (𝓝 lamStar))
    (hmu : Tendsto muSeq atTop (𝓝 muStar)) :
    Tendsto (fun r ↦ P.gradCombo (xSeq r) (lamSeq r) (muSeq r)) atTop
      (𝓝 (P.gradCombo xStar lamStar muStar)) := by
  have heq : (fun r ↦ P.gradCombo (xSeq r) (lamSeq r) (muSeq r)) = fun r ↦
      (∑ i, lamSeq r i • ∇ (P.ineqCon i) (xSeq r)) +
        ∑ j, muSeq r j • ∇ (P.eqCon j) (xSeq r) :=
    funext fun r ↦ P.gradCombo_def (xSeq r) (lamSeq r) (muSeq r)
  rw [heq, P.gradCombo_def]
  refine (tendsto_sum_finset_vec Finset.univ fun i _ ↦ ?_).add
    (tendsto_sum_finset_vec Finset.univ fun j _ ↦ ?_)
  · exact (((EuclideanSpace.proj i).continuous.tendsto lamStar).comp hlam).smul
      (((continuous_gradient_of_contDiff1 (hP.contDiff_ineqCon i)).tendsto xStar).comp hx)
  · exact (((EuclideanSpace.proj j).continuous.tendsto muStar).comp hmu).smul
      (((continuous_gradient_of_contDiff1 (hP.contDiff_eqCon j)).tendsto xStar).comp hx)

private lemma tendsto_hadamardProd {n : ℕ} {uSeq vSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {uStar vStar : EuclideanSpace ℝ (Fin n)} (hu : Tendsto uSeq atTop (𝓝 uStar))
    (hv : Tendsto vSeq atTop (𝓝 vStar)) :
    Tendsto (fun r ↦ hadamardProd (uSeq r) (vSeq r)) atTop (𝓝 (hadamardProd uStar vStar)) :=
  (continuous_hadamardProd.tendsto (uStar, vStar)).comp (hu.prodMk_nhds hv)

private lemma tendsto_ineqVec {n m p : ℕ} {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) :
    Tendsto (fun r ↦ P.ineqVec (xSeq r)) atTop (𝓝 (P.ineqVec xStar)) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).tendsto _).comp
    (tendsto_pi_nhds.2 fun i ↦ ((hP.continuous_ineqCon i).tendsto xStar).comp hx)

private lemma tendsto_eqVec {n m p : ℕ} {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) :
    Tendsto (fun r ↦ P.eqVec (xSeq r)) atTop (𝓝 (P.eqVec xStar)) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).tendsto _).comp
    (tendsto_pi_nhds.2 fun j ↦ ((hP.continuous_eqCon j).tendsto xStar).comp hx)

private lemma isBounded_range_of_norm_le {E : Type*} [SeminormedAddCommGroup E] (f : ℕ → E)
    {C : ℝ} (hC : ∀ r, ‖f r‖ ≤ C) : Bornology.IsBounded (Set.range f) := by
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := max C 0)).subset ?_
  rintro _ ⟨r, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hC r).trans (le_max_left C 0)

private lemma exists_triple_subseq_tendsto {E₁ E₂ E₃ : Type*} [PseudoMetricSpace E₁]
    [ProperSpace E₁] [PseudoMetricSpace E₂] [ProperSpace E₂] [PseudoMetricSpace E₃]
    [ProperSpace E₃] {f₁ : ℕ → E₁} {f₂ : ℕ → E₂} {f₃ : ℕ → E₃}
    (hb₁ : Bornology.IsBounded (Set.range f₁)) (hb₂ : Bornology.IsBounded (Set.range f₂))
    (hb₃ : Bornology.IsBounded (Set.range f₃)) :
    ∃ (x₁ : E₁) (x₂ : E₂) (x₃ : E₃) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (f₁ ∘ φ) atTop (𝓝 x₁) ∧ Tendsto (f₂ ∘ φ) atTop (𝓝 x₂) ∧
      Tendsto (f₃ ∘ φ) atTop (𝓝 x₃) := by
  have hprod_bdd : Bornology.IsBounded (Set.range fun r ↦ (f₁ r, (f₂ r, f₃ r))) :=
    (hb₁.prod (hb₂.prod hb₃)).subset (by rintro _ ⟨r, rfl⟩; exact ⟨⟨r, rfl⟩, ⟨r, rfl⟩, ⟨r, rfl⟩⟩)
  obtain ⟨⟨x₁, x₂, x₃⟩, _, φ, hφ, hlim⟩ :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hprod_bdd.closure).tendsto_subseq
      fun r ↦ subset_closure (Set.mem_range_self r)
  exact ⟨x₁, x₂, x₃, φ, hφ, (continuous_fst.tendsto (x₁, (x₂, x₃))).comp hlim,
    ((continuous_fst.comp continuous_snd).tendsto (x₁, (x₂, x₃))).comp hlim,
    ((continuous_snd.comp continuous_snd).tendsto (x₁, (x₂, x₃))).comp hlim⟩

private lemma norm_le_sqrt_mul_coord_bound {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ i, |v i| ≤ M) : ‖v‖ ≤ Real.sqrt d * M := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hM)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact (Finset.sum_le_sum fun i _ ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2).trans_eq (by simp)

private lemma norm_vecPosPart_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖vecPosPart v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : 0 ≤ vecPosPart v i := vecPosPart_nonneg v i
  have h2 : vecPosPart v i ≤ |v i| := max_le (le_abs_self _) (abs_nonneg _)
  simpa [sq_abs] using pow_le_pow_left₀ h1 h2 2

private lemma exists_subseq_tendsto_atTop_of_unbounded {s : ℕ → ℝ} (hs_nn : ∀ r, 0 ≤ s r)
    (hunbdd : ¬ Bornology.IsBounded (Set.range s)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop atTop := by
  have hfreq : ∀ (N : ℕ) (m : ℕ), ∃ r > m, (N : ℝ) + 1 < s r := by
    intro N m
    by_contra hno
    push Not at hno
    let S₀ : Finset ℝ := (Finset.range (m + 1)).image s
    let B : ℝ := max ((N : ℝ) + 1) (S₀.sup' ⟨s 0, Finset.mem_image.2
      ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ m), rfl⟩⟩ id)
    refine hunbdd (isBounded_range_of_norm_le s (C := B) fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hs_nn r)]
    rcases le_or_gt r m with hle | hgt
    · have hmem : s r ∈ S₀ :=
        Finset.mem_image.2 ⟨r, Finset.mem_range.2 (Nat.lt_succ_of_le hle), rfl⟩
      exact (Finset.le_sup' id hmem).trans (le_max_right _ _)
    · exact (hno r hgt).trans (le_max_left _ _)
  have hstep : ∀ p : ℕ × ℕ, ∃ r : ℕ, p.2 < r ∧ (p.1 : ℝ) + 1 < s r := fun p ↦ hfreq p.1 p.2
  choose nxt hnxt_gt hnxt_val using hstep
  let go : ℕ → ℕ := Nat.rec (nxt (0, 0)) (fun k ih ↦ nxt (k + 1, ih))
  have hgo_succ : ∀ k, go (k + 1) = nxt (k + 1, go k) := fun _ ↦ rfl
  have hmono : StrictMono go := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hgo_succ]; exact hnxt_gt (k + 1, go k)
  have htend : Tendsto (s ∘ go) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt B
    refine eventually_atTop.2 ⟨N + 1, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hgt := hnxt_val (m + 1, go m)
    have hcast : (N : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_le.2 (by omega)
    dsimp only [Function.comp_apply]
    rw [hgo_succ]
    linarith
  exact ⟨go, hmono, htend⟩

private lemma exists_subseq_tendsto_approxMult_of_bounded_rho {n m p : ℕ}
    {P : CardinalityProgram n m p} (hP : P.IsSmooth) {tr : SALMTrace n m p}
    (hrun : P.IsSALMRun tr) {ψ : ℕ → ℕ}
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto (fun r ↦ tr.xSeq (ψ r + 1)) atTop (𝓝 xStar))
    (hy : Tendsto (fun r ↦ tr.ySeq (ψ r + 1)) atTop (𝓝 yStar))
    {K : ℕ} (hK : ∀ k ≥ K, tr.rho k = tr.rho K) :
    ∃ (φ : ℕ → ℕ) (lamStar : EuclideanSpace ℝ (Fin m))
      (muStar : EuclideanSpace ℝ (Fin p)) (gamStar : EuclideanSpace ℝ (Fin n)),
      StrictMono φ ∧
      Tendsto (fun r ↦ (tr.approxMult P (ψ (φ r))).lam) atTop (𝓝 lamStar) ∧
      Tendsto (fun r ↦ (tr.approxMult P (ψ (φ r))).mu) atTop (𝓝 muStar) ∧
      Tendsto (fun r ↦ (tr.approxMult P (ψ (φ r))).gam) atTop (𝓝 gamStar) := by
  let B := tr.bounds
  let ρK := tr.rho K
  have hρK_nn : 0 ≤ ρK := (hrun.rho_pos K).le
  have hρ_le : ∀ r, tr.rho (ψ r) ≤ ρK := fun r ↦ by
    rcases le_or_gt K (ψ r) with hge | hlt
    · exact (hK (ψ r) hge).le
    · exact hrun.monotone_rho hlt.le
  obtain ⟨Rg, hRg⟩ :=
    (Metric.isBounded_range_of_tendsto _ (tendsto_ineqVec hP hx)).subset_closedBall 0
  obtain ⟨Rh, hRh⟩ :=
    (Metric.isBounded_range_of_tendsto _ (tendsto_eqVec hP hx)).subset_closedBall 0
  obtain ⟨Rxy, hRxy⟩ :=
    (Metric.isBounded_range_of_tendsto _ (tendsto_hadamardProd hx hy)).subset_closedBall 0
  have hlam_bdd : Bornology.IsBounded
      (Set.range fun r ↦ (tr.approxMult P (ψ r)).lam) := by
    refine isBounded_range_of_norm_le _
      (C := ρK * max Rg 0 + Real.sqrt m * max B.lamMax 0) fun r ↦ ?_
    rw [SALMTrace.approxMult_def, CardinalityProgram.salmNextMultipliers_lam]
    refine (norm_vecPosPart_le _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_smul, Real.norm_of_nonneg (hrun.rho_pos (ψ r)).le]
      have hg : ‖P.ineqVec (tr.xSeq (ψ r + 1))‖ ≤ max Rg 0 := by
        have hm := hRg ⟨r, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hm
        exact hm.trans (le_max_left Rg 0)
      exact mul_le_mul (hρ_le r) hg (norm_nonneg _) hρK_nn
    · exact norm_le_sqrt_mul_coord_bound _ (le_max_right _ _)
        (hrun.2.2.2.2.2.2.2.1 (ψ r)).abs_lam_le
  have hmu_bdd : Bornology.IsBounded
      (Set.range fun r ↦ (tr.approxMult P (ψ r)).mu) := by
    refine isBounded_range_of_norm_le _
      (C := ρK * max Rh 0 + Real.sqrt p * max |B.muMin| |B.muMax|) fun r ↦ ?_
    rw [SALMTrace.approxMult_def, CardinalityProgram.salmNextMultipliers_mu]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hrun.rho_pos (ψ r)).le]
      have hh : ‖P.eqVec (tr.xSeq (ψ r + 1))‖ ≤ max Rh 0 := by
        have hm := hRh ⟨r, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hm
        exact hm.trans (le_max_left Rh 0)
      exact mul_le_mul (hρ_le r) hh (norm_nonneg _) hρK_nn
    · exact norm_le_sqrt_mul_coord_bound _ (le_trans (abs_nonneg _) (le_max_left _ _))
        (hrun.2.2.2.2.2.2.2.1 (ψ r)).abs_mu_le
  have hgam_bdd : Bornology.IsBounded
      (Set.range fun r ↦ (tr.approxMult P (ψ r)).gam) := by
    refine isBounded_range_of_norm_le _
      (C := ρK * max Rxy 0 + Real.sqrt n * max |B.gamMin| |B.gamMax|) fun r ↦ ?_
    rw [SALMTrace.approxMult_def, CardinalityProgram.salmNextMultipliers_gam]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hrun.rho_pos (ψ r)).le]
      have hxy : ‖hadamardProd (tr.xSeq (ψ r + 1)) (tr.ySeq (ψ r + 1))‖ ≤ max Rxy 0 := by
        have hm := hRxy ⟨r, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hm
        exact hm.trans (le_max_left Rxy 0)
      exact mul_le_mul (hρ_le r) hxy (norm_nonneg _) hρK_nn
    · exact (hrun.2.2.2.2.2.2.2.1 (ψ r)).norm_gam_le
  obtain ⟨lamStar, muStar, gamStar, φ, hφ, hlim_lam, hlim_mu, hlim_gam⟩ :=
    exists_triple_subseq_tendsto hlam_bdd hmu_bdd hgam_bdd
  exact ⟨φ, lamStar, muStar, gamStar, hφ, hlim_lam, hlim_mu, hlim_gam⟩

private lemma isCCPAMStationary_of_bounded_rho {n m p : ℕ} {P : CardinalityProgram n m p}
    (hP : P.IsSmooth) {tr : SALMTrace n m p} (hrun : P.IsSALMRun tr)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto (fun r ↦ tr.xSeq (ψ r + 1)) atTop (𝓝 xStar))
    (hy : Tendsto (fun r ↦ tr.ySeq (ψ r + 1)) atTop (𝓝 yStar))
    (hfeas : P.IsRelaxFeasible xStar yStar)
    {K : ℕ} (hK : ∀ k ≥ K, tr.rho k = tr.rho K) :
    P.IsCCPAMStationary xStar := by
  obtain ⟨φ, lamStar, muStar, gamStar, hφ, hlim_lam, hlim_mu, hlim_gam⟩ :=
    exists_subseq_tendsto_approxMult_of_bounded_rho hP hrun hx hy hK
  let ψ' : ℕ → ℕ := ψ ∘ φ
  have hψ' : StrictMono ψ' := hψ.comp hφ
  have hx' : Tendsto (fun r ↦ tr.xSeq (ψ' r + 1)) atTop (𝓝 xStar) :=
    hx.comp hφ.tendsto_atTop
  have hy' : Tendsto (fun r ↦ tr.ySeq (ψ' r + 1)) atTop (𝓝 yStar) :=
    hy.comp hφ.tendsto_atTop
  have hlam_nn : ∀ i, 0 ≤ lamStar i := fun i ↦
    ge_of_tendsto (((EuclideanSpace.proj i).continuous.tendsto lamStar).comp hlim_lam)
      (Eventually.of_forall fun r ↦ (tr.approxMult_isNonneg P (ψ' r)).1 i)
  have hinact : ∀ i, i ∉ P.activeIneq xStar → lamStar i = 0 := fun i hi ↦ by
    have hev := hrun.eventually_approxMult_lam_eq_zero hP hψ' hx' hfeas hi
    exact tendsto_nhds_unique
      (((EuclideanSpace.proj i).continuous.tendsto lamStar).comp hlim_lam)
      (tendsto_const_nhds.congr' (hev.mono fun _ hr ↦ hr.symm))
  have hgam_supp : ∀ l ∈ nonzeroSupport xStar, hadamardProd gamStar yStar l = 0 := fun l hl ↦ by
    simp [hfeas.eq_zero_of_mem_nonzeroSupport hl]
  have hgrad_lim : Tendsto (fun r ↦ ∇ P.obj (tr.xSeq (ψ' r + 1)) +
      P.gradCombo (tr.xSeq (ψ' r + 1)) (tr.approxMult P (ψ' r)).lam
        (tr.approxMult P (ψ' r)).mu +
      hadamardProd (tr.approxMult P (ψ' r)).gam (tr.ySeq (ψ' r + 1))) atTop
      (𝓝 (∇ P.obj xStar + P.gradCombo xStar lamStar muStar + hadamardProd gamStar yStar)) :=
    (((continuous_gradient_of_contDiff1 hP.contDiff_obj).tendsto xStar).comp hx').add
      (tendsto_gradCombo_seq hP hx' hlim_lam hlim_mu) |>.add
      (tendsto_hadamardProd hlim_gam hy')
  have hgrad_zero : ∇ P.obj xStar + (P.gradCombo xStar lamStar muStar +
      hadamardProd gamStar yStar) = 0 := by
    rw [← add_assoc]
    exact tendsto_nhds_unique hgrad_lim
      ((hrun.tendsto_primalGradResidual_zero hP).comp hψ'.tendsto_atTop)
  have hmem_cone : -∇ P.obj xStar ∈ P.pamCone xStar xStar 0 0 := by
    rw [CardinalityProgram.mem_pamCone_iff]
    refine ⟨lamStar, muStar, hadamardProd gamStar yStar, hlam_nn, hinact, hgam_supp,
      fun i _ ↦ by
        by_cases hi : i ∈ P.activeIneq xStar
        · simp [P.mem_activeIneq_iff.1 hi]
        · simp [hinact i hi],
      fun j _ ↦ by simp [hfeas.isFeasible.2.1 j],
      fun l hl ↦ by
        have hx0 : xStar l = 0 := by
          by_contra hne
          have h0 := hgam_supp l (mem_nonzeroSupport_iff.2 hne)
          rw [h0, abs_zero, zero_mul] at hl
          exact absurd hl (lt_irrefl 0)
        simp [hx0],
      eq_neg_of_add_eq_zero_right hgrad_zero⟩
  exact (P.isCCPAMStationary_iff_neg_gradient_mem_pamUpperLimit hP.contDiff_obj hfeas.isFeasible).2
    (P.pamCone_zero_subset_pamUpperLimit hP.contDiff_ineqCon hP.contDiff_eqCon hfeas.isFeasible
      hmem_cone)

private lemma pos_mul_of_abs_lt_abs_add {u b : ℝ} (h : |b| < |u + b|) : 0 < (u + b) * u := by
  have hsq : b ^ 2 < (u + b) ^ 2 := by
    simpa [sq_abs] using pow_lt_pow_left₀ h (abs_nonneg b) two_ne_zero
  nlinarith

private lemma isCCPAMStationary_of_unbounded_rho {n m p : ℕ} {P : CardinalityProgram n m p}
    (hP : P.IsSmooth) (hsa : P.HasSemialgebraicConstraints)
    {tr : SALMTrace n m p} (hrun : P.IsSALMRun tr)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto (fun r ↦ tr.xSeq (ψ r + 1)) atTop (𝓝 xStar))
    (hy : Tendsto (fun r ↦ tr.ySeq (ψ r + 1)) atTop (𝓝 yStar))
    (hfeas : P.IsRelaxFeasible xStar yStar)
    (_hrho_top : Tendsto tr.rho atTop atTop) :
    P.IsCCPAMStationary xStar := by
  classical
  obtain ⟨ε_kl, hε_kl, C_kl, hC_kl, θ_kl, hθ_kl, hkl⟩ :=
    exists_gradient_lojasiewicz_of_isSemialgebraicJointFun hP.contDiff_pureRelaxPenalty
      (hsa.isSemialgebraicJointFun_pureRelaxPenalty) (WithLp.toLp 2 (xStar, yStar))
  obtain ⟨_, hgam_y_tend⟩ := hrun.tendsto_rho_mul_sq_hadamard_zero_of_kl hP hψ hx hy hfeas
    ⟨ε_kl, hε_kl, C_kl, hC_kl, θ_kl, hθ_kl, hkl⟩
  let xHat : ℕ → EuclideanSpace ℝ (Fin n) := fun r ↦ tr.xSeq (ψ r + 1)
  let yHat : ℕ → EuclideanSpace ℝ (Fin n) := fun r ↦ tr.ySeq (ψ r + 1)
  let lamHat : ℕ → EuclideanSpace ℝ (Fin m) := fun r ↦ (tr.approxMult P (ψ r)).lam
  let muHat : ℕ → EuclideanSpace ℝ (Fin p) := fun r ↦ (tr.approxMult P (ψ r)).mu
  let gamHat : ℕ → EuclideanSpace ℝ (Fin n) := fun r ↦ WithLp.toLp 2 fun l : Fin n ↦
    if l ∈ nonzeroSupport xStar then 0 else (tr.approxMult P (ψ r)).gam l * yHat r l
  let remVec : ℕ → EuclideanSpace ℝ (Fin n) := fun r ↦ WithLp.toLp 2 fun l : Fin n ↦
    if l ∈ nonzeroSupport xStar then (tr.approxMult P (ψ r)).gam l * yHat r l else 0
  have hrem_tend : Tendsto remVec atTop (𝓝 0) := by
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).tendsto _).comp
      (tendsto_pi_nhds.2 fun l ↦ ?_)
    by_cases hl : l ∈ nonzeroSupport xStar
    · simpa [remVec, hl] using hgam_y_tend l hl
    · simp [hl]
  have hgrad_hat : Tendsto (fun r ↦ ∇ P.obj (xHat r) +
      P.gradCombo (xHat r) (lamHat r) (muHat r) + gamHat r) atTop (𝓝 0) := by
    have heq : (fun r ↦ ∇ P.obj (xHat r) + P.gradCombo (xHat r) (lamHat r) (muHat r) + gamHat r) =
        fun r ↦ (∇ P.obj (xHat r) + P.gradCombo (xHat r) (lamHat r) (muHat r) +
          hadamardProd (tr.approxMult P (ψ r)).gam (yHat r)) - remVec r := by
      funext r; ext l
      simp only [PiLp.sub_apply, PiLp.add_apply, hadamardProd_apply, xHat, yHat, lamHat, muHat,
        gamHat, remVec]
      split_ifs <;> ring
    rw [heq]
    simpa only [Function.comp_def, sub_zero, xHat, yHat, lamHat, muHat] using
      ((hrun.tendsto_primalGradResidual_zero hP).comp hψ.tendsto_atTop).sub hrem_tend
  have hlam_nn : ∀ r i, 0 ≤ lamHat r i := fun r i ↦ (tr.approxMult_isNonneg P (ψ r)).1 i
  have hinact : ∀ᶠ r in atTop, ∀ i, i ∉ P.activeIneq xStar → lamHat r i = 0 :=
    eventually_all.2 fun i ↦ if hi : i ∉ P.activeIneq xStar then
      (hrun.eventually_approxMult_lam_eq_zero hP hψ hx hfeas hi).mono fun _ hr _ ↦ hr
    else Eventually.of_forall fun _ hnot ↦ absurd hnot hi
  have hgam_supp : ∀ r, ∀ l ∈ nonzeroSupport xStar, gamHat r l = 0 := fun r l hl ↦ by
    simp [gamHat, hl]
  let piSeq : ℕ → ℝ := fun r ↦ multiplierSupNorm (lamHat r) (muHat r) (gamHat r)
  by_cases hpi_bdd : Bornology.IsBounded (Set.range piSeq)
  · obtain ⟨Rπ, hRπ⟩ := hpi_bdd.subset_closedBall 0
    let Mπ : ℝ := max Rπ 0
    have hpi_le : ∀ r, piSeq r ≤ Mπ := fun r ↦ by
      have hm := hRπ ⟨r, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
      exact ((le_abs_self _).trans hm).trans (le_max_left Rπ 0)
    have hlam_bdd : Bornology.IsBounded (Set.range lamHat) :=
      isBounded_range_of_norm_le lamHat (C := Real.sqrt m * Mπ) fun r ↦
        norm_le_sqrt_mul_coord_bound (lamHat r) (by positivity) fun i ↦
          (abs_lam_le_multiplierSupNorm (lamHat r) (muHat r) (gamHat r) i).trans (hpi_le r)
    have hmu_bdd : Bornology.IsBounded (Set.range muHat) :=
      isBounded_range_of_norm_le muHat (C := Real.sqrt p * Mπ) fun r ↦
        norm_le_sqrt_mul_coord_bound (muHat r) (by positivity) fun j ↦
          (abs_mu_le_multiplierSupNorm (lamHat r) (muHat r) (gamHat r) j).trans (hpi_le r)
    have hgam_bdd : Bornology.IsBounded (Set.range gamHat) :=
      isBounded_range_of_norm_le gamHat (C := Real.sqrt n * Mπ) fun r ↦
        norm_le_sqrt_mul_coord_bound (gamHat r) (by positivity) fun l ↦
          (abs_gam_le_multiplierSupNorm (lamHat r) (muHat r) (gamHat r) l).trans (hpi_le r)
    obtain ⟨lamStar, muStar, gamStar, φ, hφ, hlim_lam, hlim_mu, hlim_gam⟩ :=
      exists_triple_subseq_tendsto hlam_bdd hmu_bdd hgam_bdd
    have hx_sub : Tendsto (xHat ∘ φ) atTop (𝓝 xStar) := hx.comp hφ.tendsto_atTop
    have hlamStar_nn : ∀ i, 0 ≤ lamStar i := fun i ↦
      ge_of_tendsto (((EuclideanSpace.proj i).continuous.tendsto lamStar).comp hlim_lam)
        (Eventually.of_forall fun r ↦ hlam_nn (φ r) i)
    have hinactStar : ∀ i, i ∉ P.activeIneq xStar → lamStar i = 0 := fun i hi ↦ by
      have hev := hφ.tendsto_atTop.eventually hinact
      exact tendsto_nhds_unique
        (((EuclideanSpace.proj i).continuous.tendsto lamStar).comp hlim_lam)
        (tendsto_const_nhds.congr' (hev.mono fun r hr ↦ (hr i hi).symm))
    have hgamStar_supp : ∀ l ∈ nonzeroSupport xStar, gamStar l = 0 := fun l hl ↦
      tendsto_nhds_unique
        (((EuclideanSpace.proj l).continuous.tendsto gamStar).comp hlim_gam)
        ((tendsto_const_nhds (x := (0 : ℝ))).congr fun r ↦ (hgam_supp (φ r) l hl).symm)
    have hgrad_lim : Tendsto (fun r ↦ ∇ P.obj ((xHat ∘ φ) r) +
        P.gradCombo ((xHat ∘ φ) r) ((lamHat ∘ φ) r) ((muHat ∘ φ) r) + (gamHat ∘ φ) r) atTop
        (𝓝 (∇ P.obj xStar + P.gradCombo xStar lamStar muStar + gamStar)) :=
      (((continuous_gradient_of_contDiff1 hP.contDiff_obj).tendsto xStar).comp hx_sub).add
        (tendsto_gradCombo_seq hP hx_sub hlim_lam hlim_mu) |>.add hlim_gam
    have hgrad_zero : ∇ P.obj xStar + (P.gradCombo xStar lamStar muStar + gamStar) = 0 := by
      rw [← add_assoc]
      exact tendsto_nhds_unique hgrad_lim (hgrad_hat.comp hφ.tendsto_atTop)
    have hmem_cone : -∇ P.obj xStar ∈ P.pamCone xStar xStar 0 0 := by
      rw [CardinalityProgram.mem_pamCone_iff]
      refine ⟨lamStar, muStar, gamStar, hlamStar_nn, hinactStar, hgamStar_supp,
        fun i _ ↦ by
          by_cases hi : i ∈ P.activeIneq xStar
          · simp [P.mem_activeIneq_iff.1 hi]
          · simp [hinactStar i hi],
        fun j _ ↦ by simp [hfeas.isFeasible.2.1 j],
        fun l hl ↦ by
          have hx0 : xStar l = 0 := by
            by_contra hne
            have h0 := hgamStar_supp l (mem_nonzeroSupport_iff.2 hne)
            simp [h0] at hl
          simp [hx0],
        eq_neg_of_add_eq_zero_right hgrad_zero⟩
    exact (P.isCCPAMStationary_iff_neg_gradient_mem_pamUpperLimit
      hP.contDiff_obj hfeas.isFeasible).2
      (P.pamCone_zero_subset_pamUpperLimit hP.contDiff_ineqCon hP.contDiff_eqCon hfeas.isFeasible
        hmem_cone)
  · obtain ⟨φ, hφ, hpi_top⟩ := exists_subseq_tendsto_atTop_of_unbounded
      (fun r ↦ (multiplierSupNorm_pos (lamHat r) (muHat r) (gamHat r)).le) hpi_bdd
    let ψ' : ℕ → ℕ := ψ ∘ φ
    have hψ' : StrictMono ψ' := hψ.comp hφ
    refine P.isCCPAMStationary_of_eventually hfeas.isFeasible
      (hx.comp hφ.tendsto_atTop) (hgrad_hat.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun r i ↦ hlam_nn (φ r) i)
      (hφ.tendsto_atTop.eventually hinact)
      (Eventually.of_forall fun r l hl ↦ hgam_supp (φ r) l hl) fun ε hε ↦ ?_
    have heps_pi : Tendsto (fun r ↦ ε * (piSeq ∘ φ) r) atTop atTop :=
      hpi_top.const_mul_atTop hε
    let B := tr.bounds
    have hI : ∀ᶠ r in atTop, ∀ i,
        ε < (lamHat ∘ φ) r i / multiplierSupNorm ((lamHat ∘ φ) r) ((muHat ∘ φ) r)
          ((gamHat ∘ φ) r) →
          0 < (lamHat ∘ φ) r i * P.ineqCon i ((xHat ∘ φ) r) :=
      eventually_all.2 fun i ↦ by
        filter_upwards [(tendsto_atTop.1 heps_pi) (max B.lamMax 0)] with r hbig hgt
        have hpi_pos := multiplierSupNorm_pos (lamHat (φ r)) (muHat (φ r)) (gamHat (φ r))
        have hlam_big : max B.lamMax 0 < lamHat (φ r) i :=
          hbig.trans_lt ((lt_div_iff₀ hpi_pos).1 hgt)
        have hlam_pos : 0 < lamHat (φ r) i := (le_max_right B.lamMax 0).trans_lt hlam_big
        have hbar_le : (tr.barMult (ψ' r)).lam i ≤ max B.lamMax 0 := by
          have hb := (hrun.2.2.2.2.2.2.2.1 (ψ' r)).abs_lam_le i
          rw [abs_of_nonneg ((hrun.2.2.2.2.2.2.2.1 (ψ' r)).1 i).1] at hb
          exact hb
        have hlam_eq : lamHat (φ r) i =
            tr.rho (ψ' r) * P.ineqCon i (xHat (φ r)) + (tr.barMult (ψ' r)).lam i := by
          have hmax : max (tr.rho (ψ' r) * P.ineqCon i (xHat (φ r)) +
              (tr.barMult (ψ' r)).lam i) 0 = lamHat (φ r) i := rfl
          rcases max_cases (tr.rho (ψ' r) * P.ineqCon i (xHat (φ r)) +
              (tr.barMult (ψ' r)).lam i) 0 with ⟨heq, _⟩ | ⟨heq, _⟩
          · exact hmax.symm.trans heq
          · linarith [hmax.symm.trans heq]
        have hg_pos : 0 < P.ineqCon i (xHat (φ r)) :=
          (mul_pos_iff_of_pos_left (hrun.rho_pos (ψ' r))).1 (by linarith)
        exact mul_pos hlam_pos hg_pos
    have hJ : ∀ᶠ r in atTop, ∀ j,
        ε < |(muHat ∘ φ) r j| / multiplierSupNorm ((lamHat ∘ φ) r) ((muHat ∘ φ) r)
          ((gamHat ∘ φ) r) →
          0 < (muHat ∘ φ) r j * P.eqCon j ((xHat ∘ φ) r) :=
      eventually_all.2 fun j ↦ by
        filter_upwards [(tendsto_atTop.1 heps_pi) (max |B.muMin| |B.muMax|)] with r hbig hgt
        have hpi_pos := multiplierSupNorm_pos (lamHat (φ r)) (muHat (φ r)) (gamHat (φ r))
        have hmu_big : max |B.muMin| |B.muMax| < |muHat (φ r) j| :=
          hbig.trans_lt ((lt_div_iff₀ hpi_pos).1 hgt)
        have hbar_le : |(tr.barMult (ψ' r)).mu j| ≤ max |B.muMin| |B.muMax| :=
          (hrun.2.2.2.2.2.2.2.1 (ψ' r)).abs_mu_le j
        have hmu_eq : muHat (φ r) j =
            tr.rho (ψ' r) * P.eqCon j (xHat (φ r)) + (tr.barMult (ψ' r)).mu j := rfl
        have hsign : 0 < muHat (φ r) j * (tr.rho (ψ' r) * P.eqCon j (xHat (φ r))) := by
          rw [hmu_eq]
          exact pos_mul_of_abs_lt_abs_add (by rw [← hmu_eq]; exact hbar_le.trans_lt hmu_big)
        have hrew : muHat (φ r) j * (tr.rho (ψ' r) * P.eqCon j (xHat (φ r))) =
            tr.rho (ψ' r) * (muHat (φ r) j * P.eqCon j (xHat (φ r))) := by ring
        rw [hrew] at hsign
        exact (mul_pos_iff_of_pos_left (hrun.rho_pos (ψ' r))).1 hsign
    have hK : ∀ᶠ r in atTop, ∀ l,
        ε < |(gamHat ∘ φ) r l| / multiplierSupNorm ((lamHat ∘ φ) r) ((muHat ∘ φ) r)
          ((gamHat ∘ φ) r) →
          0 < (gamHat ∘ φ) r l * (xHat ∘ φ) r l :=
      eventually_all.2 fun l ↦ by
        by_cases hl : l ∈ nonzeroSupport xStar
        · refine Eventually.of_forall fun r hgt ↦ ?_
          have h0 : (gamHat ∘ φ) r l = 0 := hgam_supp (φ r) l hl
          simp only [h0, abs_zero, zero_div] at hgt
          linarith
        · let Mγ : ℝ := max |B.gamMin| |B.gamMax| * (‖yStar‖ + 1)
          have hy_ball : ∀ᶠ r in atTop, ‖yHat (φ r)‖ ≤ ‖yStar‖ + 1 := by
            have hd := ((tendsto_iff_norm_sub_tendsto_zero.1
              (hy.comp hφ.tendsto_atTop)).eventually (Iio_mem_nhds zero_lt_one))
            refine hd.mono fun r hr ↦ ?_
            dsimp only [Function.comp_apply] at hr
            have htri := norm_sub_norm_le (yHat (φ r)) yStar
            linarith
          filter_upwards [(tendsto_atTop.1 heps_pi) Mγ, hy_ball] with r hbig hyr hgt
          have hpi_pos := multiplierSupNorm_pos (lamHat (φ r)) (muHat (φ r)) (gamHat (φ r))
          have hgam_big : Mγ < |gamHat (φ r) l| := hbig.trans_lt ((lt_div_iff₀ hpi_pos).1 hgt)
          have hyl_le : |yHat (φ r) l| ≤ ‖yStar‖ + 1 :=
            (by simpa using PiLp.norm_apply_le (yHat (φ r)) l :
              |yHat (φ r) l| ≤ ‖yHat (φ r)‖).trans hyr
          have hbar_le : |(tr.barMult (ψ' r)).gam l * yHat (φ r) l| ≤ Mγ := by
            rw [abs_mul]
            exact mul_le_mul ((hrun.2.2.2.2.2.2.2.1 (ψ' r)).abs_gam_le l) hyl_le
              (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
          have hgam_eq : gamHat (φ r) l =
              tr.rho (ψ' r) * xHat (φ r) l * (yHat (φ r) l) ^ 2 +
                (tr.barMult (ψ' r)).gam l * yHat (φ r) l := by
            simp only [gamHat, hl, ↓reduceIte, SALMTrace.approxMult_def,
              CardinalityProgram.salmNextMultipliers_gam, PiLp.add_apply, PiLp.smul_apply,
              hadamardProd_apply, smul_eq_mul, xHat, yHat, ψ', Function.comp_apply]
            ring
          have hsign : 0 < gamHat (φ r) l *
              (tr.rho (ψ' r) * xHat (φ r) l * (yHat (φ r) l) ^ 2) := by
            rw [hgam_eq]
            exact pos_mul_of_abs_lt_abs_add (by rw [← hgam_eq]; exact hbar_le.trans_lt hgam_big)
          have hpos_coeff : 0 < tr.rho (ψ' r) * (yHat (φ r) l) ^ 2 := by
            refine mul_pos (hrun.rho_pos (ψ' r)) (sq_pos_of_ne_zero fun hy0 ↦ ?_)
            simp [hy0] at hsign
          have hrew : gamHat (φ r) l * (tr.rho (ψ' r) * xHat (φ r) l * (yHat (φ r) l) ^ 2) =
              (tr.rho (ψ' r) * (yHat (φ r) l) ^ 2) * (gamHat (φ r) l * xHat (φ r) l) := by ring
          rw [hrew] at hsign
          exact (mul_pos_iff_of_pos_left hpos_coeff).1 hsign
    exact hI.and (hJ.and hK)

end PrivateConvergenceHelpers

/-! ### Main Convergence Theorems for SALM (Section 5) -/

namespace CardinalityProgram

section SALMMainTheorems
variable {n m p : ℕ}

/-- **Theorem 5.1 (Global convergence of SALM to CC-PAM-stationarity)**:
Let `(xStar, yStar)` be a relaxed-feasible accumulation point of a SALM run `tr` on a smooth
cardinality-constrained program `P` with semialgebraic constraints. Then `xStar` is a
CC-PAM-stationary point of `P`. -/
theorem IsSALMRun.isCCPAMStationary_of_isAccumulationPoint
    {P : CardinalityProgram n m p} (hP : P.IsSmooth) (hsa : P.HasSemialgebraicConstraints)
    {tr : SALMTrace n m p} (hrun : P.IsSALMRun tr)
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hacc : tr.IsAccumulationPoint xStar yStar)
    (hfeas : P.IsRelaxFeasible xStar yStar) :
    P.IsCCPAMStationary xStar := by
  obtain ⟨ψ, hψ, hx, hy⟩ := SALMTrace.isAccumulationPoint_iff_exists_step_subseq.1 hacc
  rcases hrun.eventually_rho_eq_or_tendsto_atTop with ⟨K, hK⟩ | hrho_top
  · exact isCCPAMStationary_of_bounded_rho hP hrun hψ hx hy hfeas hK
  · exact isCCPAMStationary_of_unbounded_rho hP hsa hrun hψ hx hy hfeas hrho_top

/-- **Theorem 5.2 (Convergence of SALM to CC-M-stationarity and CC-S-stationarity)**:
Under the hypotheses of Theorem 5.1, if `xStar` additionally satisfies the CC-PAM-regularity
constraint qualification `P.IsCCPAMRegular xStar`, then `(xStar, yStar)` is a relaxed
CC-M-stationary point (`P.IsRelaxCCMStationary xStar yStar`) and there exists an auxiliary
vector `zStar : EuclideanSpace ℝ (Fin n)` such that `(xStar, zStar)` is a CC-S-stationary point
(`P.IsCCSStationary xStar zStar`). -/
theorem IsSALMRun.isRelaxCCMStationary_and_exists_isCCSStationary
    {P : CardinalityProgram n m p} (hP : P.IsSmooth) (hsa : P.HasSemialgebraicConstraints)
    {tr : SALMTrace n m p} (hrun : P.IsSALMRun tr)
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hacc : tr.IsAccumulationPoint xStar yStar)
    (hfeas : P.IsRelaxFeasible xStar yStar)
    (hreg : P.IsCCPAMRegular xStar) :
    P.IsRelaxCCMStationary xStar yStar ∧ P.IsCCMStationary xStar ∧
      ∃ zStar : EuclideanSpace ℝ (Fin n), P.IsCCSStationary xStar zStar := by
  have hccpam : P.IsCCPAMStationary xStar :=
    hrun.isCCPAMStationary_of_isAccumulationPoint hP hsa hacc hfeas
  have hccm : P.IsCCMStationary xStar := hccpam.isCCMStationary hP.contDiff_obj hreg
  exact ⟨⟨hfeas, hccm⟩, hccm, exists_isCCSStationary_of_isCCMStationary hccm⟩

end SALMMainTheorems

end CardinalityProgram

/-! ### Intended-Domain Joint Non-Vacuity Benchmark -/

section JointNonVacuityBenchmark

/-- Auxiliary relaxation vector `y* = (0, 0, 1)` paired with the unique global minimizer
`exam1OptPoint = (1, 1, 0)` of `exam1Program`. -/
noncomputable def exam1OptAux : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

theorem exam1OptAux_def : exam1OptAux = WithLp.toLp 2 ![0, 0, 1] := rfl
@[simp, grind =] theorem exam1OptAux_zero : exam1OptAux 0 = 0 := rfl
@[simp, grind =] theorem exam1OptAux_one : exam1OptAux 1 = 0 := rfl
@[simp, grind =] theorem exam1OptAux_two : exam1OptAux 2 = 1 := rfl

private lemma exam1Program_hasSemialgebraicConstraints :
    exam1Program.HasSemialgebraicConstraints :=
  (CardinalityProgram.hasSemialgebraicConstraints_iff_forall).2
    ⟨fun _ ↦ (isSemialgebraicFun_coord 0).mul (isSemialgebraicFun_coord 2),
     fun j ↦ Fin.elim0 j⟩

private lemma exam1Program_isRelaxFeasible_opt :
    exam1Program.IsRelaxFeasible exam1OptPoint exam1OptAux := by
  rw [CardinalityProgram.isRelaxFeasible_iff]
  refine ⟨fun _ ↦ by simp, fun j ↦ Fin.elim0 j, ?_, ?_, vecLe_iff.2 fun l ↦ ?_⟩
  · ext l; fin_cases l <;> simp
  · simp only [inner_onesVec_left, Fin.sum_univ_three, exam1Program_sparsityBound,
      exam1OptAux_zero, exam1OptAux_one, exam1OptAux_two]
    norm_num
  · fin_cases l <;> simp

private lemma gradient_exam1_obj_opt : ∇ exam1Program.obj exam1OptPoint = 0 := by
  have hg : HasGradientAt exam1Program.obj
      ((exam1OptPoint 0 - 1) • basisVec 0 + (exam1OptPoint 1 - 1) • basisVec 1)
      exam1OptPoint := by
    have h0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2)
        ((exam1OptPoint 0 - 1) • basisVec 0) exam1OptPoint := by
      refine hasGradientAt_half_sq (hasGradientAt_iff_hasFDerivAt.2 ?_)
      refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.sub_const 1).congr_fderiv ?_
      ext v; simp
    have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * (y 1 - 1) ^ 2)
        ((exam1OptPoint 1 - 1) • basisVec 1) exam1OptPoint := by
      refine hasGradientAt_half_sq (hasGradientAt_iff_hasFDerivAt.2 ?_)
      refine ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.sub_const 1).congr_fderiv ?_
      ext v; simp
    have hsum : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2 : ℝ) * (y 0 - 1) ^ 2 + (1 / 2 : ℝ) * (y 1 - 1) ^ 2)
        ((exam1OptPoint 0 - 1) • basisVec 0 + (exam1OptPoint 1 - 1) • basisVec 1)
        exam1OptPoint := by
      rw [hasGradientAt_iff_hasFDerivAt] at h0 h1 ⊢; rw [map_add]; exact h0.add h1
    have heq : exam1Program.obj = fun y : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2 : ℝ) * (y 0 - 1) ^ 2 + (1 / 2 : ℝ) * (y 1 - 1) ^ 2 := by
      funext y; simp [exam1Program_obj]; ring
    rw [heq]; exact hsum
  rw [hg.gradient]; simp

/-- Stationary SALM execution trace initialized at the relaxed optimal pair
`(exam1OptPoint, exam1OptAux)` of `exam1Program`. -/
noncomputable def exam1OptTrace : SALMTrace 3 1 0 where
  bounds := ⟨1, -1, 1, -1, 1, 1, 1⟩
  tau := 2
  sigma := 2
  eps := fun _ ↦ 0
  xSeq := fun _ ↦ exam1OptPoint
  ySeq := fun _ ↦ exam1OptAux
  barMult := fun _ ↦ 0
  rho := fun _ ↦ 1

private lemma exam1OptTrace_stepResidual :
    exam1Program.salmStepResidual exam1OptPoint exam1OptAux 0 1 = 0 := by
  rw [CardinalityProgram.salmStepResidual_def]
  have hU : exam1Program.salmU exam1OptPoint 0 1 = 0 := by ext i; fin_cases i; simp
  have hh : exam1Program.eqVec exam1OptPoint = 0 := by ext j; exact Fin.elim0 j
  have hxy : hadamardProd exam1OptPoint exam1OptAux = 0 := by ext l; fin_cases l <;> simp
  have hV : exam1Program.salmV exam1OptAux 0 1 = 0 := by
    simp only [CardinalityProgram.salmV_def, inner_onesVec_left, Fin.sum_univ_three,
      exam1Program_sparsityBound, exam1OptAux_zero, exam1OptAux_one, exam1OptAux_two,
      AugmentedMultipliers.zero_delta]
    norm_num
  have hR : salmR exam1OptAux (0 : AugmentedMultipliers 3 1 0) 1 = 0 := by
    ext l; fin_cases l <;> simp
  simp [hU, hh, hxy, hV, hR]

private lemma exam1OptTrace_isSALMRun : exam1Program.IsSALMRun exam1OptTrace := by
  rw [CardinalityProgram.isSALMRun_iff]
  refine ⟨by norm_num [SafeguardBounds.isAdmissible_iff, exam1OptTrace],
    by norm_num [exam1OptTrace], by norm_num [exam1OptTrace], by norm_num [exam1OptTrace],
    fun _ ↦ le_rfl, antitone_const, tendsto_const_nhds, fun _ ↦ ?_, fun _ ↦ ?_, rfl,
    fun _ ↦ ?_⟩
  · simp [AugmentedMultipliers.memSafeguardBox_iff, exam1OptTrace]
  · change ‖∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        exam1Program.augLagrangian z.ofLp.1 z.ofLp.2 0 1)
        (WithLp.toLp 2 (exam1OptPoint, exam1OptAux))‖ ≤ 0
    rw [exam1Program.gradient_augLagrangian exam1Program_isSmooth exam1OptPoint exam1OptAux 0
      zero_lt_one]
    have hnext : exam1Program.salmNextMultipliers exam1OptPoint exam1OptAux 0 1 = 0 := by
      ext
      · rename_i i; fin_cases i; simp
      · rename_i j; exact Fin.elim0 j
      · rename_i l; fin_cases l <;> simp
      · simp only [CardinalityProgram.salmNextMultipliers_delta, inner_onesVec_left,
          Fin.sum_univ_three, exam1Program_sparsityBound, exam1OptAux_zero, exam1OptAux_one,
          exam1OptAux_two, AugmentedMultipliers.zero_delta]
        norm_num
      · rename_i l; fin_cases l <;> simp
    have hgrad0 : (WithLp.toLp 2 (∇ exam1Program.obj exam1OptPoint +
        exam1Program.gradCombo exam1OptPoint
          (exam1Program.salmNextMultipliers exam1OptPoint exam1OptAux 0 1).lam
          (exam1Program.salmNextMultipliers exam1OptPoint exam1OptAux 0 1).mu +
        hadamardProd (exam1Program.salmNextMultipliers exam1OptPoint exam1OptAux 0 1).gam
          exam1OptAux,
        hadamardProd (exam1Program.salmNextMultipliers exam1OptPoint exam1OptAux 0 1).gam
          exam1OptPoint -
        (exam1Program.salmNextMultipliers exam1OptPoint exam1OptAux 0 1).delta • onesVec 3 +
        (exam1Program.salmNextMultipliers exam1OptPoint exam1OptAux 0 1).eta) :
        WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) = 0 := by
      rw [hnext, gradient_exam1_obj_opt]
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_ <;> ext l <;> fin_cases l <;> simp [CardinalityProgram.gradCombo_def]
    rw [hgrad0, norm_zero]
  · simp [exam1OptTrace, exam1OptTrace_stepResidual]

private lemma exam1OptTrace_isAccumulationPoint :
    exam1OptTrace.IsAccumulationPoint exam1OptPoint exam1OptAux :=
  (SALMTrace.isAccumulationPoint_iff_exists_subseq).2
    ⟨id, strictMono_id, tendsto_const_nhds, tendsto_const_nhds⟩

/-- **Joint Non-Vacuity Benchmark for Theorems 5.1 and 5.2**: on the non-degenerate 3-variable
cardinality-constrained program `exam1Program` (`n = 3`, `m = 1`, `p = 0`, `sparsityBound = 2`),
all hypotheses of Theorems 5.1 and 5.2 (`IsSmooth`, `HasSemialgebraicConstraints`, `IsSALMRun`,
`IsAccumulationPoint`, `IsRelaxFeasible`, and `IsCCPAMRegular`) hold simultaneously at
`(exam1OptPoint, exam1OptAux)` and yield CC-PAM-, CC-M-, and CC-S-stationarity. -/
theorem salm_convergence_nonvacuous_on_exam1 :
    exam1Program.IsSmooth ∧
      exam1Program.HasSemialgebraicConstraints ∧
      exam1Program.IsSALMRun exam1OptTrace ∧
      exam1OptTrace.IsAccumulationPoint exam1OptPoint exam1OptAux ∧
      exam1Program.IsRelaxFeasible exam1OptPoint exam1OptAux ∧
      exam1Program.IsCCPAMRegular exam1OptPoint ∧
      exam1Program.IsCCPAMStationary exam1OptPoint ∧
      exam1Program.IsRelaxCCMStationary exam1OptPoint exam1OptAux ∧
      exam1Program.IsCCMStationary exam1OptPoint ∧
      ∃ zStar : EuclideanSpace ℝ (Fin 3), exam1Program.IsCCSStationary exam1OptPoint zStar :=
  ⟨exam1Program_isSmooth, exam1Program_hasSemialgebraicConstraints, exam1OptTrace_isSALMRun,
    exam1OptTrace_isAccumulationPoint, exam1Program_isRelaxFeasible_opt,
    exam1Program_isCCPAMRegular_optPoint,
    exam1OptTrace_isSALMRun.isCCPAMStationary_of_isAccumulationPoint exam1Program_isSmooth
      exam1Program_hasSemialgebraicConstraints exam1OptTrace_isAccumulationPoint
      exam1Program_isRelaxFeasible_opt,
    exam1OptTrace_isSALMRun.isRelaxCCMStationary_and_exists_isCCSStationary exam1Program_isSmooth
      exam1Program_hasSemialgebraicConstraints exam1OptTrace_isAccumulationPoint
      exam1Program_isRelaxFeasible_opt exam1Program_isCCPAMRegular_optPoint⟩

end JointNonVacuityBenchmark

end Papers.arxiv_2110_01220
