module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacov Satin, Rostislav Razumchik, Alexander
   Zeifman, Ivan Kovalev, "Upper bound on the rate of convergence and truncation bound for
   nonhomogeneous birth and death processes on $\mathbb{Z}$", arXiv:2110.02191,
   https://arxiv.org/abs/2110.02191. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02191.WeightedTransform

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Two-Sided Truncated Process and Finite-State Exponent $\beta^*(t)$

Formalizes the two-sided truncated birth-and-death process $X^*(t)$ on $[N_1, N_2]$, its support
invariance, the finite-state damping exponents $\beta^*_k(t)$ and $\beta^*(t)$, and the
coordinatewise boundary bounds for $p^*_k(t)$ from Section 3 of Satin, Razumchik, Zeifman, and
Kovalev, *Upper bound on the rate of convergence and truncation bound for non-homogeneous birth
and death processes on $\mathbb{Z}$* (`srzk_2021_10_15.tex:1037-1133`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_02191.truncBDP`,
  `Papers.arxiv_2110_02191.bdpProb_truncBDP_eq_zero_of_not_mem`: two-sided truncated process
  $X^*(t)$ on `[N₁, N₂]` and support invariance.
* `Papers.arxiv_2110_02191.TruncIndex`, `Papers.arxiv_2110_02191.betaStarTerm`,
  `Papers.arxiv_2110_02191.betaStar`, `Papers.arxiv_2110_02191.betaStar_le`,
  `Papers.arxiv_2110_02191.le_betaStar`, `Papers.arxiv_2110_02191.trunc_coord_le`,
  `Papers.arxiv_2110_02191.trunc_boundary_neg_le`,
  `Papers.arxiv_2110_02191.trunc_boundary_pos_le`: finite-state truncated exponents
  $\beta^*_k(t)$, infimum $\beta^*(t)$, and coordinatewise tail bounds for $p^*_k(t)$.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_02191

/-! ### Section 1: Two-sided truncated BDP `truncBDP` and support preservation -/

section TruncatedBDP

/-- Two-sided truncation $X^*(t)$ of `P` to `[N₁, N₂]` (`srzk_2021_10_15.tex:1037-1040`), keeping
`lam t k` for `N₁ ≤ k < N₂` and `mu t k` for `N₁ < k ≤ N₂`. -/
def truncBDP (P : BilateralBDP) (N₁ N₂ : ℤ) : BilateralBDP where
  lam t k := if N₁ ≤ k ∧ k < N₂ then P.lam t k else 0
  mu t k := if N₁ < k ∧ k ≤ N₂ then P.mu t k else 0
  lamBar k := if N₁ ≤ k ∧ k < N₂ then P.lamBar k else 0
  muBar k := if N₁ < k ∧ k ≤ N₂ then P.muBar k else 0
  delta := P.delta
  nonneg_lam t ht i := by split_ifs; exacts [P.nonneg_lam t ht i, le_rfl]
  nonneg_mu t ht i := by split_ifs; exacts [P.nonneg_mu t ht i, le_rfl]
  lam_le_bar t ht i := by split_ifs; exacts [P.lam_le_bar t ht i, le_rfl]
  mu_le_bar t ht i := by split_ifs; exacts [P.mu_le_bar t ht i, le_rfl]
  lamBar_le_delta i := by split_ifs; exacts [P.lamBar_le_delta i, P.delta_nonneg]
  muBar_le_delta i := by split_ifs; exacts [P.muBar_le_delta i, P.delta_nonneg]
  delta_nonneg := P.delta_nonneg
  aestronglyMeasurable_lam i := by
    by_cases hi : N₁ ≤ i ∧ i < N₂
    · simpa only [ite_eq_left hi] using P.aestronglyMeasurable_lam i
    · simpa only [ite_eq_right hi] using aestronglyMeasurable_const
  aestronglyMeasurable_mu i := by
    by_cases hi : N₁ < i ∧ i ≤ N₂
    · simpa only [ite_eq_left hi] using P.aestronglyMeasurable_mu i
    · simpa only [ite_eq_right hi] using aestronglyMeasurable_const

/-- Evaluation of `(truncBDP P N₁ N₂).lam`. -/
@[simp, grind =]
theorem truncBDP_lam (P : BilateralBDP) (N₁ N₂ : ℤ) (t : ℝ) (k : ℤ) :
    (truncBDP P N₁ N₂).lam t k = if N₁ ≤ k ∧ k < N₂ then P.lam t k else 0 := by rfl

/-- Evaluation of `(truncBDP P N₁ N₂).mu`. -/
@[simp, grind =]
theorem truncBDP_mu (P : BilateralBDP) (N₁ N₂ : ℤ) (t : ℝ) (k : ℤ) :
    (truncBDP P N₁ N₂).mu t k = if N₁ < k ∧ k ≤ N₂ then P.mu t k else 0 := by rfl

/-- Evaluation of `(truncBDP P N₁ N₂).lamBar`. -/
@[simp, grind =]
theorem truncBDP_lamBar (P : BilateralBDP) (N₁ N₂ : ℤ) (k : ℤ) :
    (truncBDP P N₁ N₂).lamBar k = if N₁ ≤ k ∧ k < N₂ then P.lamBar k else 0 := by rfl

/-- Evaluation of `(truncBDP P N₁ N₂).muBar`. -/
@[simp, grind =]
theorem truncBDP_muBar (P : BilateralBDP) (N₁ N₂ : ℤ) (k : ℤ) :
    (truncBDP P N₁ N₂).muBar k = if N₁ < k ∧ k ≤ N₂ then P.muBar k else 0 := by rfl

/-- Evaluation of `(truncBDP P N₁ N₂).delta`. -/
@[simp, grind =]
theorem truncBDP_delta (P : BilateralBDP) (N₁ N₂ : ℤ) :
    (truncBDP P N₁ N₂).delta = P.delta := by rfl

/-- `(truncBDP P N₁ N₂).lam t 0 = P.lam t 0` when `N₁ < 0 < N₂`. -/
theorem truncBDP_lam_zero (P : BilateralBDP) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂)
    (t : ℝ) : (truncBDP P N₁ N₂).lam t 0 = P.lam t 0 := by
  rw [truncBDP_lam, ite_eq_left ⟨hN₁.le, hN₂⟩]

/-- `(truncBDP P N₁ N₂).mu t 0 = P.mu t 0` when `N₁ < 0 < N₂`. -/
theorem truncBDP_mu_zero (P : BilateralBDP) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂)
    (t : ℝ) : (truncBDP P N₁ N₂).mu t 0 = P.mu t 0 := by
  rw [truncBDP_mu, ite_eq_left ⟨hN₁, hN₂.le⟩]

private lemma lpOne_summable_abs {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    Summable fun i : ι ↦ |x i| := by
  simpa [Real.norm_eq_abs] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 x.2

private lemma lpOne_norm_eq_tsum {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    ‖x‖ = ∑' i : ι, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

private lemma truncProjZ_memℓp (N₁ N₂ : ℤ) (x : lp (fun _ : ℤ ↦ ℝ) 1) :
    Memℓp (fun i : ℤ ↦ if i ∈ Finset.Icc N₁ N₂ then x i else 0) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  refine (lpOne_summable_abs x).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun i ↦ ?_
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

private noncomputable def truncProjZ (N₁ N₂ : ℤ) :
    lp (fun _ : ℤ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ if i ∈ Finset.Icc N₁ N₂ then x i else 0, truncProjZ_memℓp N₁ N₂ x⟩
      map_add' := fun x y ↦ by
        ext i; simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
    1 fun x ↦ by
      rw [one_mul, lpOne_norm_eq_tsum, lpOne_norm_eq_tsum]
      refine Summable.tsum_le_tsum (fun i ↦ ?_) ?_ (lpOne_summable_abs x)
      · change |if i ∈ Finset.Icc N₁ N₂ then x i else 0| ≤ |x i|
        split_ifs <;> simp
      · exact lpOne_summable_abs
          ⟨fun i ↦ if i ∈ Finset.Icc N₁ N₂ then x i else 0, truncProjZ_memℓp N₁ N₂ x⟩

private lemma truncProjZ_apply (N₁ N₂ : ℤ) (x : lp (fun _ : ℤ ↦ ℝ) 1) (i : ℤ) :
    truncProjZ N₁ N₂ x i = if i ∈ Finset.Icc N₁ N₂ then x i else 0 := by rfl

private lemma truncProjZ_comp_generatorOp (P : BilateralBDP) (N₁ N₂ : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    truncProjZ N₁ N₂ ∘L generatorOp (truncBDP P N₁ N₂) t =
      generatorOp (truncBDP P N₁ N₂) t ∘L truncProjZ N₁ N₂ := by
  ext x i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, truncProjZ_apply,
    generatorOp_apply_of_nonneg _ ht, generatorOp_apply_of_nonneg _ ht]
  by_cases hi : i ∈ Finset.Icc N₁ N₂
  · rw [Finset.mem_Icc] at hi
    rw [ite_eq_left (Finset.mem_Icc.mpr hi), truncProjZ_apply, truncProjZ_apply, truncProjZ_apply,
      ite_eq_left (Finset.mem_Icc.mpr hi)]
    have h1 : (truncBDP P N₁ N₂).lam t (i - 1) *
          (if i - 1 ∈ Finset.Icc N₁ N₂ then x (i - 1) else 0) =
        (truncBDP P N₁ N₂).lam t (i - 1) * x (i - 1) := by
      by_cases hi1 : i - 1 ∈ Finset.Icc N₁ N₂
      · rw [ite_eq_left hi1]
      · rw [Finset.mem_Icc] at hi1
        rw [ite_eq_right (Finset.mem_Icc.not.mpr hi1), truncBDP_lam,
          ite_eq_right (by omega : ¬ (N₁ ≤ i - 1 ∧ i - 1 < N₂)), zero_mul, zero_mul]
    have h2 : (truncBDP P N₁ N₂).mu t (i + 1) *
          (if i + 1 ∈ Finset.Icc N₁ N₂ then x (i + 1) else 0) =
        (truncBDP P N₁ N₂).mu t (i + 1) * x (i + 1) := by
      by_cases hi2 : i + 1 ∈ Finset.Icc N₁ N₂
      · rw [ite_eq_left hi2]
      · rw [Finset.mem_Icc] at hi2
        rw [ite_eq_right (Finset.mem_Icc.not.mpr hi2), truncBDP_mu,
          ite_eq_right (by omega : ¬ (N₁ < i + 1 ∧ i + 1 ≤ N₂)), zero_mul, zero_mul]
    rw [h1, h2]
  · rw [ite_eq_right hi, truncProjZ_apply, truncProjZ_apply, truncProjZ_apply, ite_eq_right hi]
    rw [Finset.mem_Icc, not_and_or, not_le] at hi
    rcases hi with hi_lt | hi_gt
    · have h1 : i - 1 ∉ Finset.Icc N₁ N₂ := by rw [Finset.mem_Icc]; omega
      have hlam1 : ¬ (N₁ ≤ i - 1 ∧ i - 1 < N₂) := by omega
      have hlam0 : ¬ (N₁ ≤ i ∧ i < N₂) := by omega
      have hmu0 : ¬ (N₁ < i ∧ i ≤ N₂) := by omega
      have hmu1 : ¬ (N₁ < i + 1 ∧ i + 1 ≤ N₂) := by omega
      rw [ite_eq_right h1, truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
        ite_eq_right hlam1, ite_eq_right hlam0, ite_eq_right hmu0, ite_eq_right hmu1]
      ring
    · have hlam1 : ¬ (N₁ ≤ i - 1 ∧ i - 1 < N₂) := by omega
      have hlam0 : ¬ (N₁ ≤ i ∧ i < N₂) := by omega
      have hmu0 : ¬ (N₁ < i ∧ i ≤ N₂) := by omega
      have hmu1 : ¬ (N₁ < i + 1 ∧ i + 1 ≤ N₂) := by omega
      have h2 : i + 1 ∉ Finset.Icc N₁ N₂ := by rw [Finset.mem_Icc]; omega
      rw [ite_eq_right h2, truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
        ite_eq_right hlam1, ite_eq_right hlam0, ite_eq_right hmu0, ite_eq_right hmu1]
      ring

/-- **Support preservation under `truncBDP`**: if `p₀` vanishes outside `[N₁, N₂]`, then for all
`t ≥ 0`, `bdpProb (truncBDP P N₁ N₂) p₀ t` vanishes outside `[N₁, N₂]`. -/
theorem bdpProb_truncBDP_eq_zero_of_not_mem (P : BilateralBDP) {N₁ N₂ : ℤ}
    {p₀ : lp (fun _ : ℤ ↦ ℝ) 1} (hp₀ : ∀ i ∉ Set.Icc N₁ N₂, p₀ i = 0)
    {t : ℝ} (ht : 0 ≤ t) {i : ℤ} (hi : i ∉ Set.Icc N₁ N₂) :
    bdpProb (truncBDP P N₁ N₂) p₀ t i = 0 := by
  let PStar := truncBDP P N₁ N₂
  let q : ℝ → lp (fun _ : ℤ ↦ ℝ) 1 := fun r ↦ truncProjZ N₁ N₂ (bdpProb PStar p₀ r)
  have hp₀_proj : truncProjZ N₁ N₂ p₀ = p₀ := by
    ext j
    rw [truncProjZ_apply]
    by_cases hj : j ∈ Finset.Icc N₁ N₂
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, hp₀ j (by simpa [Finset.mem_Icc] using hj)]
  have hq0 : q 0 = p₀ := by simp only [q, bdpProb_zero, hp₀_proj]
  have hq_cont : ContinuousOn q (Icc 0 t) :=
    (truncProjZ N₁ N₂).continuous.comp_continuousOn
      ((continuousOn_bdpProb PStar p₀).mono fun _ hr ↦ hr.1)
  have hq_int : ∀ r ∈ Icc 0 t, q r = q 0 + ∫ τ in (0 : ℝ)..r, generatorOp PStar τ (q τ) := by
    intro r hr
    have hint :=
      (isStronglyIntegrableLinearOn_generatorOp PStar le_rfl ht).isCaratheodoryLipschitzOn
        |>.integrableOn_comp ((continuousOn_bdpProb PStar p₀).mono fun _ h ↦ h.1)
    have hiv : IntervalIntegrable (fun τ ↦ generatorOp PStar τ (bdpProb PStar p₀ τ))
        volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hint.mono_set (Icc_subset_Icc_right hr.2))
    dsimp only [q]
    rw [bdpProb_eq_add_intervalIntegral PStar hr.1 p₀, bdpProb_zero, map_add, hp₀_proj,
      ← (truncProjZ N₁ N₂).intervalIntegral_comp_comm hiv]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le hr.1] at hτ
    have hcomp := congrArg (fun T : _ →L[ℝ] _ ↦ T (bdpProb PStar p₀ τ))
      (truncProjZ_comp_generatorOp P N₁ N₂ hτ.1.le)
    simpa only [ContinuousLinearMap.comp_apply] using hcomp
  have huniq := eq_bdpProb_of_eq_add_intervalIntegral PStar hq_cont hq_int t ⟨ht, le_rfl⟩
  rw [hq0] at huniq
  have hval := congrArg (fun x : lp (fun _ : ℤ ↦ ℝ) 1 ↦ x i) huniq
  dsimp only [q] at hval
  rw [truncProjZ_apply, ite_eq_right (by simpa [Finset.mem_Icc] using hi)] at hval
  exact hval.symm

end TruncatedBDP

/-! ### Section 2: Finite-state truncated weights `betaStar` and `trunc_coord_le` -/

section FiniteStateTrunc

/-- Finite excised state space `[N₁, N₂] \ {0}` for the truncated process. -/
abbrev TruncIndex (N₁ N₂ : ℤ) := {k : IntNonzero // k.1 ∈ Set.Icc N₁ N₂}

private lemma truncIndex_finite (N₁ N₂ : ℤ) : Finite (TruncIndex N₁ N₂) :=
  Finite.of_equiv ((Finset.Icc N₁ N₂).subtype (· ≠ 0))
    { toFun := fun x ↦ ⟨x.1, Finset.mem_Icc.mp (Finset.mem_subtype.mp x.2)⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_subtype.mpr (Finset.mem_Icc.mpr x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma truncIndex_nonempty {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) :
    Nonempty (TruncIndex N₁ N₂) :=
  ⟨⟨posOne, by rw [posOne_val]; exact ⟨by omega, by omega⟩⟩⟩

/-- Statewise weighted damping exponent $\beta^*_k(t)$ (`srzk_2021_10_15.tex:1114-1133`) for the
truncated process `truncBDP P N₁ N₂`. -/
noncomputable def betaStarTerm (P : BilateralBDP) (dStar : IntNonzero → ℝ) (N₁ N₂ : ℤ)
    (t : ℝ) (k : IntNonzero) : ℝ :=
  betaStarStarTerm (truncBDP P N₁ N₂) dStar t k

/-- Definitional unfolding of `betaStarTerm`. -/
theorem betaStarTerm_def (P : BilateralBDP) (dStar : IntNonzero → ℝ) (N₁ N₂ : ℤ) (t : ℝ) :
    betaStarTerm P dStar N₁ N₂ t = fun k : IntNonzero ↦
      betaStarStarTerm (truncBDP P N₁ N₂) dStar t k := by rfl

/-- Coordinate evaluation of `betaStarTerm`. -/
@[simp, grind =]
theorem betaStarTerm_apply (P : BilateralBDP) (dStar : IntNonzero → ℝ) (N₁ N₂ : ℤ) (t : ℝ)
    (k : IntNonzero) :
    betaStarTerm P dStar N₁ N₂ t k = betaStarStarTerm (truncBDP P N₁ N₂) dStar t k := by rfl

/-- Finite-state infimum exponent
$\beta^*(t) = \min_{k \in [N_1, N_2] \setminus \{0\}} \beta^*_k(t)$ for the truncated process
`truncBDP P N₁ N₂`. -/
noncomputable def betaStar (P : BilateralBDP) (dStar : IntNonzero → ℝ) (N₁ N₂ : ℤ) (t : ℝ) :
    ℝ :=
  ⨅ k : TruncIndex N₁ N₂, betaStarTerm P dStar N₁ N₂ t k.1

/-- Definitional unfolding of `betaStar`. -/
theorem betaStar_def (P : BilateralBDP) (dStar : IntNonzero → ℝ) (N₁ N₂ : ℤ) (t : ℝ) :
    betaStar P dStar N₁ N₂ t = ⨅ k : TruncIndex N₁ N₂, betaStarTerm P dStar N₁ N₂ t k.1 := by
  rfl

/-- `betaStar P dStar N₁ N₂ t ≤ betaStarTerm P dStar N₁ N₂ t k.1` for every `k : TruncIndex`. -/
theorem betaStar_le (P : BilateralBDP) (dStar : IntNonzero → ℝ) (N₁ N₂ : ℤ) (t : ℝ)
    (k : TruncIndex N₁ N₂) :
    betaStar P dStar N₁ N₂ t ≤ betaStarTerm P dStar N₁ N₂ t k.1 := by
  have : Finite (TruncIndex N₁ N₂) := truncIndex_finite N₁ N₂
  exact ciInf_le (Set.finite_range _).bddBelow k

/-- Lower bound on `betaStar P dStar N₁ N₂ t` from a uniform lower bound on `TruncIndex N₁ N₂`. -/
theorem le_betaStar (P : BilateralBDP) (dStar : IntNonzero → ℝ) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0)
    (hN₂ : 0 < N₂) (t : ℝ) {c : ℝ}
    (hc : ∀ k : TruncIndex N₁ N₂, c ≤ betaStarTerm P dStar N₁ N₂ t k.1) :
    c ≤ betaStar P dStar N₁ N₂ t := by
  have : Nonempty (TruncIndex N₁ N₂) := truncIndex_nonempty hN₁ hN₂
  exact le_ciInf hc

private lemma betaStarTerm_aestronglyMeasurable (P : BilateralBDP) (dStar : IntNonzero → ℝ)
    (N₁ N₂ : ℤ) (k : IntNonzero) {a b : ℝ} (ha : 0 ≤ a) :
    AEStronglyMeasurable (fun τ ↦ betaStarTerm P dStar N₁ N₂ τ k)
      (volume.restrict (Icc a b)) := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
  let PStar := truncBDP P N₁ N₂
  have hlam : ∀ i : ℤ, AEStronglyMeasurable (fun τ ↦ PStar.lam τ i)
      (volume.restrict (Icc a b)) := fun i ↦ (PStar.aestronglyMeasurable_lam i).mono_set hsub
  have hmu : ∀ i : ℤ, AEStronglyMeasurable (fun τ ↦ PStar.mu τ i)
      (volume.restrict (Icc a b)) := fun i ↦ (PStar.aestronglyMeasurable_mu i).mono_set hsub
  by_cases hk : k.1 < 0
  · refine (((((hlam k.1).add (hmu (k.1 + 1))).sub
        ((hlam (k.1 + 1)).const_mul (dStar (nextUp k) / dStar k))).sub
        ((hmu k.1).const_mul (dStar (nextDown k) / dStar k)))).congr ?_
    filter_upwards with τ
    simp only [Pi.sub_apply, Pi.add_apply, betaStarTerm_apply, betaStarStarTerm_apply,
      ite_eq_left hk, PStar]
  · refine (((((hlam (k.1 - 1)).add (hmu k.1)).sub
        ((hlam k.1).const_mul (dStar (nextUp k) / dStar k))).sub
        ((hmu (k.1 - 1)).const_mul (dStar (nextDown k) / dStar k)))).congr ?_
    filter_upwards with τ
    simp only [Pi.sub_apply, Pi.add_apply, betaStarTerm_apply, betaStarStarTerm_apply,
      ite_eq_right hk, PStar]

private lemma intervalIntegrable_betaStar (P : BilateralBDP) (dStar : IntNonzero → ℝ)
    {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (hdStar_pos : ∀ k, 0 < dStar k)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (betaStar P dStar N₁ N₂) volume a b := by
  let S : Finset IntNonzero := (Finset.Icc N₁ N₂).subtype (· ≠ 0)
  have hS : S.Nonempty := ⟨posOne, Finset.mem_subtype.mpr
    (Finset.mem_Icc.mpr (by rw [posOne_val]; omega))⟩
  have hbeta_eq : ∀ τ : ℝ, betaStar P dStar N₁ N₂ τ =
      S.inf' hS (fun k ↦ betaStarTerm P dStar N₁ N₂ τ k) := fun τ ↦ by
    refine le_antisymm ?_ (le_betaStar P dStar hN₁ hN₂ τ fun k ↦
      Finset.inf'_le _ (Finset.mem_subtype.mpr (Finset.mem_Icc.mpr k.2)))
    refine Finset.le_inf' hS _ fun k hk ↦ ?_
    have hk_mem := Finset.mem_Icc.mp (Finset.mem_subtype.mp hk)
    exact betaStar_le P dStar N₁ N₂ τ ⟨k, hk_mem⟩
  have hmeas_inf : ∀ (T : Finset IntNonzero) (hT : T.Nonempty),
      AEStronglyMeasurable (fun τ ↦ T.inf' hT (fun k ↦ betaStarTerm P dStar N₁ N₂ τ k))
        (volume.restrict (Icc a b)) := by
    intro T hT
    refine Finset.Nonempty.cons_induction (fun k ↦ ?_) (fun k T hkT hT ih ↦ ?_) hT
    · simpa only [Finset.inf'_singleton] using
        betaStarTerm_aestronglyMeasurable P dStar N₁ N₂ k ha
    · have heq : (fun τ ↦ (Finset.cons k T hkT).inf' ⟨k, Finset.mem_cons_self _ _⟩
          (fun j ↦ betaStarTerm P dStar N₁ N₂ τ j)) =
          (fun τ ↦ betaStarTerm P dStar N₁ N₂ τ k) ⊓
            (fun τ ↦ T.inf' hT (fun j ↦ betaStarTerm P dStar N₁ N₂ τ j)) := by
        funext τ; exact Finset.inf'_cons hT (fun j ↦ betaStarTerm P dStar N₁ N₂ τ j)
      rw [heq]
      exact (betaStarTerm_aestronglyMeasurable P dStar N₁ N₂ k ha).inf ih
  have hmeas : AEStronglyMeasurable (betaStar P dStar N₁ N₂) (volume.restrict (Icc a b)) :=
    (hmeas_inf S hS).congr (Eventually.of_forall fun τ ↦ (hbeta_eq τ).symm)
  have hfin : Finite (TruncIndex N₁ N₂) := truncIndex_finite N₁ N₂
  have hne : Nonempty (TruncIndex N₁ N₂) := truncIndex_nonempty hN₁ hN₂
  let r : TruncIndex N₁ N₂ → ℝ := fun k ↦
    (dStar (nextUp k.1) / dStar k.1 + dStar (nextDown k.1) / dStar k.1)
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max r
  let C : ℝ := 2 * P.delta + r k₀ * P.delta
  have hC_nn : 0 ≤ C := by
    have hr0 : 0 ≤ r k₀ := by
      dsimp only [r]
      exact add_nonneg (div_nonneg (hdStar_pos _).le (hdStar_pos _).le)
        (div_nonneg (hdStar_pos _).le (hdStar_pos _).le)
    exact add_nonneg (mul_nonneg (by norm_num) P.delta_nonneg) (mul_nonneg hr0 P.delta_nonneg)
  have hbd : ∀ τ ∈ Icc a b, ‖betaStar P dStar N₁ N₂ τ‖ ≤ C := fun τ hτ ↦ by
    have hτ0 : 0 ≤ τ := ha.trans hτ.1
    have hup : betaStar P dStar N₁ N₂ τ ≤ 2 * P.delta := by
      let p1 : TruncIndex N₁ N₂ :=
        ⟨posOne, by rw [posOne_val]; exact ⟨by omega, by omega⟩⟩
      refine (betaStar_le P dStar N₁ N₂ τ p1).trans ?_
      rw [betaStarTerm_apply, betaStarStarTerm_posOne]
      have h1 : 0 ≤ (dStar ⟨2, by decide⟩ / dStar posOne) * (truncBDP P N₁ N₂).lam τ 1 :=
        mul_nonneg (div_nonneg (hdStar_pos _).le (hdStar_pos _).le)
          ((truncBDP P N₁ N₂).lam_nonneg hτ0 1)
      have h2 : 0 ≤ (dStar negOne / dStar posOne) * (truncBDP P N₁ N₂).mu τ 0 :=
        mul_nonneg (div_nonneg (hdStar_pos _).le (hdStar_pos _).le)
          ((truncBDP P N₁ N₂).mu_nonneg hτ0 0)
      have hd0 := (truncBDP P N₁ N₂).lam_le_delta hτ0 0
      have hd1 := (truncBDP P N₁ N₂).mu_le_delta hτ0 1
      rw [truncBDP_delta] at hd0 hd1
      linarith
    have hlo : -C ≤ betaStar P dStar N₁ N₂ τ := by
      refine le_betaStar P dStar hN₁ hN₂ τ fun k ↦ ?_
      rw [betaStarTerm_apply, betaStarStarTerm_apply]
      have hrk : r k ≤ r k₀ := hk₀ k
      have hru : 0 ≤ dStar (nextUp k.1) / dStar k.1 :=
        div_nonneg (hdStar_pos _).le (hdStar_pos _).le
      have hrd : 0 ≤ dStar (nextDown k.1) / dStar k.1 :=
        div_nonneg (hdStar_pos _).le (hdStar_pos _).le
      by_cases hkneg : k.1.1 < 0
      · rw [ite_eq_left hkneg]
        have hl1 := (truncBDP P N₁ N₂).lam_nonneg hτ0 k.1.1
        have hm1 := (truncBDP P N₁ N₂).mu_nonneg hτ0 (k.1.1 + 1)
        have hl2 :=
          mul_le_mul_of_nonneg_left ((truncBDP P N₁ N₂).lam_le_delta hτ0 (k.1.1 + 1)) hru
        have hm2 := mul_le_mul_of_nonneg_left ((truncBDP P N₁ N₂).mu_le_delta hτ0 k.1.1) hrd
        rw [truncBDP_delta] at hl2 hm2
        have hsum : (dStar (nextUp k.1) / dStar k.1) * P.delta +
            (dStar (nextDown k.1) / dStar k.1) * P.delta ≤ r k₀ * P.delta := by
          simpa [r, add_mul] using mul_le_mul_of_nonneg_right hrk P.delta_nonneg
        linarith [P.delta_nonneg]
      · rw [ite_eq_right hkneg]
        have hl1 := (truncBDP P N₁ N₂).lam_nonneg hτ0 (k.1.1 - 1)
        have hm1 := (truncBDP P N₁ N₂).mu_nonneg hτ0 k.1.1
        have hl2 := mul_le_mul_of_nonneg_left ((truncBDP P N₁ N₂).lam_le_delta hτ0 k.1.1) hru
        have hm2 :=
          mul_le_mul_of_nonneg_left ((truncBDP P N₁ N₂).mu_le_delta hτ0 (k.1.1 - 1)) hrd
        rw [truncBDP_delta] at hl2 hm2
        have hsum : (dStar (nextUp k.1) / dStar k.1) * P.delta +
            (dStar (nextDown k.1) / dStar k.1) * P.delta ≤ r k₀ * P.delta := by
          simpa [r, add_mul] using mul_le_mul_of_nonneg_right hrk P.delta_nonneg
        linarith [P.delta_nonneg]
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨hlo, hup.trans ?_⟩
    have hr0 : 0 ≤ r k₀ := by
      dsimp only [r]
      exact add_nonneg (div_nonneg (hdStar_pos _).le (hdStar_pos _).le)
        (div_nonneg (hdStar_pos _).le (hdStar_pos _).le)
    linarith [mul_nonneg hr0 P.delta_nonneg]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact hbd τ hτ

private lemma truncLiftFun_memℓp (N₁ N₂ : ℤ) (x : lp (fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1) :
    Memℓp (fun j : IntNonzero ↦ if hj : j.1 ∈ Set.Icc N₁ N₂ then x ⟨j, hj⟩ else 0) 1 := by
  classical
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  let S : Finset IntNonzero := (Finset.Icc N₁ N₂).subtype (· ≠ 0)
  refine summable_of_ne_finset_zero (s := S) fun j hj ↦ ?_
  have hjnot : j.1 ∉ Set.Icc N₁ N₂ := fun hmem ↦
    hj (Finset.mem_subtype.mpr (Finset.mem_Icc.mpr hmem))
  rw [dite_eq_right hjnot, abs_zero]

private noncomputable def truncLiftCLM (N₁ N₂ : ℤ) :
    lp (fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1 →L[ℝ] lp (fun _ : IntNonzero ↦ ℝ) 1 := by
  classical
  exact LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun j ↦ if hj : j.1 ∈ Set.Icc N₁ N₂ then x ⟨j, hj⟩ else 0,
        truncLiftFun_memℓp N₁ N₂ x⟩
      map_add' := fun x y ↦ by
        ext j; simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext j; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
    1 fun x ↦ by
      rw [one_mul, lpOne_norm_eq_tsum, lpOne_norm_eq_tsum]
      have hsupp : Function.support
          (fun j : IntNonzero ↦ |if hj : j.1 ∈ Set.Icc N₁ N₂ then x ⟨j, hj⟩ else 0|) ⊆
          Set.range (Subtype.val : TruncIndex N₁ N₂ → IntNonzero) := by
        intro j hj
        by_contra hnot
        apply hj
        have hjnot : j.1 ∉ Set.Icc N₁ N₂ := fun hmem ↦ hnot ⟨⟨j, hmem⟩, rfl⟩
        dsimp only
        rw [dite_eq_right hjnot, abs_zero]
      have heq := Subtype.val_injective.tsum_eq hsupp
      refine (heq.symm.trans ?_).le
      exact tsum_congr fun k ↦ by dsimp; rw [dite_eq_left k.2]

private lemma truncLiftCLM_apply (N₁ N₂ : ℤ) (x : lp (fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1)
    (j : IntNonzero) :
    truncLiftCLM N₁ N₂ x j = if hj : j.1 ∈ Set.Icc N₁ N₂ then x ⟨j, hj⟩ else 0 := by rfl

private lemma truncLiftCLM_single (N₁ N₂ : ℤ) (k : TruncIndex N₁ N₂) (c : ℝ) :
    truncLiftCLM N₁ N₂ (lp.single 1 k c) = lp.single 1 k.1 c := by
  ext j
  by_cases hj : j.1 ∈ Set.Icc N₁ N₂
  · rw [truncLiftCLM_apply, dite_eq_left hj, lp.single_apply, lp.single_apply,
      Pi.single_apply, Pi.single_apply]
    simp [Subtype.ext_iff]
  · rw [truncLiftCLM_apply, dite_eq_right hj, lp.single_apply, Pi.single_apply,
      ite_eq_right (fun (h : j = k.1) ↦ hj (h.symm ▸ k.2))]

private noncomputable def truncDiagInvOp (dStar : IntNonzero → ℝ) (N₁ N₂ : ℤ) :
    lp (fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1 →L[ℝ] lp (fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1 :=
  have : Finite (TruncIndex N₁ N₂) := truncIndex_finite N₁ N₂
  SequenceSpace.lpOneMatrixCLM
    (fun i j : TruncIndex N₁ N₂ ↦ if i = j then (dStar j.1)⁻¹ else 0)
    (fun _ ↦ Summable.of_finite)
    (by
      by_cases hne : Nonempty (TruncIndex N₁ N₂)
      · obtain ⟨j₀, hj₀⟩ := Finite.exists_max
          (fun j : TruncIndex N₁ N₂ ↦ ∑' i : TruncIndex N₁ N₂,
            |if i = j then (dStar j.1)⁻¹ else 0|)
        exact ⟨∑' i : TruncIndex N₁ N₂, |if i = j₀ then (dStar j₀.1)⁻¹ else 0|,
          tsum_nonneg fun _ ↦ abs_nonneg _, hj₀⟩
      · exact ⟨0, le_rfl, fun j ↦ False.elim (hne ⟨j⟩)⟩)

private lemma truncDiagInvOp_single (dStar : IntNonzero → ℝ) (N₁ N₂ : ℤ) (k : TruncIndex N₁ N₂)
    (c : ℝ) :
    truncDiagInvOp dStar N₁ N₂ (lp.single 1 k c) = lp.single 1 k ((dStar k.1)⁻¹ * c) := by
  ext i
  change SequenceSpace.lpOneMatrixCLM _ _ _ (lp.single 1 k c) i = _
  rw [SequenceSpace.lpOneMatrixCLM_single, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h; rw [mul_comm]
  · rw [mul_zero]

private lemma truncDiagInvOp_apply (dStar : IntNonzero → ℝ) (N₁ N₂ : ℤ)
    (u : lp (fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1) (i : TruncIndex N₁ N₂) :
    truncDiagInvOp dStar N₁ N₂ u i = (dStar i.1)⁻¹ * u i := by
  have : Finite (TruncIndex N₁ N₂) := truncIndex_finite N₁ N₂
  change SequenceSpace.lpOneMatrixCLM _ _ _ u i = _
  rw [SequenceSpace.lpOneMatrixCLM_apply, tsum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j hji; rw [ite_eq_right hji.symm, zero_mul]

private noncomputable def truncWeightedEntry (P : BilateralBDP) (dStar : IntNonzero → ℝ)
    (N₁ N₂ : ℤ) (t : ℝ) (i j : TruncIndex N₁ N₂) : ℝ :=
  weightedEntry (truncBDP P N₁ N₂) dStar t i.1 j.1

private lemma weightedEntry_truncBDP_eq_zero_of_not_mem (P : BilateralBDP)
    (dStar : IntNonzero → ℝ) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (t : ℝ)
    {j : TruncIndex N₁ N₂} {i : IntNonzero} (hi : i.1 ∉ Set.Icc N₁ N₂) :
    weightedEntry (truncBDP P N₁ N₂) dStar t i j.1 = 0 := by
  rw [weightedEntry_apply, transformedEntry_apply]
  have hij : i ≠ j.1 := fun h ↦ hi (h ▸ j.2)
  have hjmem := j.2
  rw [Set.mem_Icc] at hjmem hi
  by_cases hj : j.1.1 < 0
  · rw [ite_eq_left hj, ite_eq_right hij]
    by_cases hid : i = nextDown j.1
    · rw [ite_eq_left hid, truncBDP_mu]
      have hnd : i.1 = j.1.1 - 1 := by rw [hid]; exact nextDown_val_of_neg hj
      rw [ite_eq_right (by omega : ¬ (N₁ < j.1.1 ∧ j.1.1 ≤ N₂)), mul_zero]
    · rw [ite_eq_right hid]
      by_cases hiu : i = nextUp j.1
      · have hnu : i.1 = if j.1.1 = -1 then 1 else j.1.1 + 1 := by
          rw [hiu]; exact nextUp_val j.1
        split_ifs at hnu <;> exfalso <;> omega
      · rw [ite_eq_right hiu, mul_zero]
  · rw [ite_eq_right hj, ite_eq_right hij]
    have hjpos : 0 < j.1.1 := by have := j.1.2; omega
    by_cases hid : i = nextDown j.1
    · have hnd : i.1 = if j.1.1 = 1 then -1 else j.1.1 - 1 := by
        rw [hid]; exact nextDown_val j.1
      split_ifs at hnd <;> exfalso <;> omega
    · rw [ite_eq_right hid]
      by_cases hiu : i = nextUp j.1
      · rw [ite_eq_left hiu, truncBDP_lam]
        have hnu : i.1 = j.1.1 + 1 := by rw [hiu]; exact nextUp_val_of_pos hjpos
        rw [ite_eq_right (by omega : ¬ (N₁ ≤ j.1.1 ∧ j.1.1 < N₂)), mul_zero]
      · rw [ite_eq_right hiu, mul_zero]

private noncomputable def truncWeightedOp (P : BilateralBDP) (dStar : IntNonzero → ℝ)
    (N₁ N₂ : ℤ) (t : ℝ) :
    lp (fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1 →L[ℝ] lp (fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1 := by
  classical
  have : Finite (TruncIndex N₁ N₂) := truncIndex_finite N₁ N₂
  exact if h : 0 ≤ t ∧ (∀ k, 0 < dStar k) ∧ Nonempty (TruncIndex N₁ N₂) then
    SequenceSpace.lpOneMatrixCLM (truncWeightedEntry P dStar N₁ N₂ t)
      (fun _ ↦ Summable.of_finite)
      (by
        have := h.2.2
        obtain ⟨j₀, hj₀⟩ := Finite.exists_max
          (fun j : TruncIndex N₁ N₂ ↦ ∑' i : TruncIndex N₁ N₂,
            |truncWeightedEntry P dStar N₁ N₂ t i j|)
        exact ⟨∑' i : TruncIndex N₁ N₂, |truncWeightedEntry P dStar N₁ N₂ t i j₀|,
          tsum_nonneg fun _ ↦ abs_nonneg _, hj₀⟩)
  else 0

private lemma truncWeightedOp_single (P : BilateralBDP) (dStar : IntNonzero → ℝ)
    {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (hdStar_pos : ∀ k, 0 < dStar k)
    {t : ℝ} (ht : 0 ≤ t) (j : TruncIndex N₁ N₂) (c : ℝ) (i : TruncIndex N₁ N₂) :
    truncWeightedOp P dStar N₁ N₂ t (lp.single 1 j c) i =
      c * truncWeightedEntry P dStar N₁ N₂ t i j := by
  classical
  have hne := truncIndex_nonempty hN₁ hN₂
  dsimp only [truncWeightedOp]
  rw [dite_eq_left ⟨ht, hdStar_pos, hne⟩]
  exact SequenceSpace.lpOneMatrixCLM_single _ _ _ j c i

private lemma truncWeightedOp_single_one_eq (P : BilateralBDP) (dStar : IntNonzero → ℝ)
    {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (hdStar_pos : ∀ k, 0 < dStar k)
    {t : ℝ} (ht : 0 ≤ t) (j : TruncIndex N₁ N₂) :
    truncWeightedOp P dStar N₁ N₂ t (lp.single 1 j 1) =
      ∑ i ∈ (Finset.Icc N₁ N₂).subtype (· ≠ 0),
        if hi : i.1 ∈ Set.Icc N₁ N₂ then
          (truncWeightedEntry P dStar N₁ N₂ t ⟨i, hi⟩ j) • lp.single 1 ⟨i, hi⟩ 1
        else 0 := by
  ext i₀
  rw [truncWeightedOp_single P dStar hN₁ hN₂ hdStar_pos ht j 1 i₀, one_mul,
    lp.coeFn_sum, Finset.sum_apply]
  have hi₀_mem : i₀.1 ∈ (Finset.Icc N₁ N₂).subtype (· ≠ 0) :=
    Finset.mem_subtype.mpr (Finset.mem_Icc.mpr i₀.2)
  rw [Finset.sum_eq_single i₀.1]
  · rw [dite_eq_left i₀.2, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self,
      mul_one]
  · intro b _ hbi
    split_ifs with hb
    · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.single_apply_ne (E := fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1 ⟨b, hb⟩ 1
          (fun h ↦ hbi (congrArg (fun x : TruncIndex N₁ N₂ ↦ x.1) h).symm),
        mul_zero]
    · simp
  · intro hnot; exact absurd hi₀_mem hnot

private lemma logNorm_truncWeightedOp_le (P : BilateralBDP) (dStar : IntNonzero → ℝ)
    {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (hdStar_pos : ∀ k, 0 < dStar k)
    {t : ℝ} (ht : 0 ≤ t) :
    (truncWeightedOp P dStar N₁ N₂ t).logNorm ≤ -betaStar P dStar N₁ N₂ t := by
  classical
  have hne := truncIndex_nonempty hN₁ hN₂
  have hfin : Finite (TruncIndex N₁ N₂) := truncIndex_finite N₁ N₂
  dsimp only [truncWeightedOp]
  rw [dite_eq_left ⟨ht, hdStar_pos, hne⟩]
  refine SequenceSpace.lpOneMatrixCLM_logNorm_le_of_nonneg_offDiag _ _ _ (fun i j hij ↦ ?_)
    fun j ↦ ?_
  · exact weightedEntry_nonneg_of_ne (truncBDP P N₁ N₂) dStar ht hdStar_pos
      (fun h ↦ hij (Subtype.ext h))
  · have hcol : (∑' i : TruncIndex N₁ N₂, truncWeightedEntry P dStar N₁ N₂ t i j) =
        ∑' i : IntNonzero, weightedEntry (truncBDP P N₁ N₂) dStar t i j.1 := by
      have hsupp : Function.support (fun i : IntNonzero ↦
          weightedEntry (truncBDP P N₁ N₂) dStar t i j.1) ⊆
          Set.range (Subtype.val : TruncIndex N₁ N₂ → IntNonzero) := by
        intro i hi
        by_contra hnot
        apply hi
        have hinot : i.1 ∉ Set.Icc N₁ N₂ := fun hmem ↦ hnot ⟨⟨i, hmem⟩, rfl⟩
        exact weightedEntry_truncBDP_eq_zero_of_not_mem P dStar hN₁ hN₂ t hinot
      exact Subtype.val_injective.tsum_eq hsupp
    rw [hcol, tsum_weightedEntry_col (truncBDP P N₁ N₂) dStar t hdStar_pos j.1]
    exact neg_le_neg (betaStar_le P dStar N₁ N₂ t j)

private lemma isStronglyIntegrableLinearOn_truncWeightedOp (P : BilateralBDP)
    (dStar : IntNonzero → ℝ) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂)
    (hdStar_pos : ∀ k, 0 < dStar k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ C : ℝ,
      ODE.IsStronglyIntegrableLinearOn (truncWeightedOp P dStar N₁ N₂) a b (fun _ ↦ C) := by
  have hne := truncIndex_nonempty hN₁ hN₂
  have hfin : Finite (TruncIndex N₁ N₂) := truncIndex_finite N₁ N₂
  let M_d : TruncIndex N₁ N₂ → ℝ := fun j ↦
    ∑' i : TruncIndex N₁ N₂, (dStar i.1 / dStar j.1) * (4 * P.delta)
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max M_d
  have hC0 : 0 ≤ M_d j₀ := tsum_nonneg fun i ↦
    mul_nonneg (div_nonneg (hdStar_pos _).le (hdStar_pos _).le)
      (mul_nonneg (by norm_num) P.delta_nonneg)
  refine ⟨M_d j₀, isStronglyIntegrableLinearOn_of_single_aestronglyMeasurable hab
    (integrableOn_const (C := M_d j₀) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hC0) ?_ fun j ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht0 : 0 ≤ t := ha.trans ht.1
    refine (truncWeightedOp P dStar N₁ N₂ t).lpOne_opNorm_le hC0 fun j ↦ ?_
    rw [lpOne_norm_eq_tsum]
    refine (Summable.tsum_le_tsum (fun i ↦ ?_) Summable.of_finite Summable.of_finite).trans
      (hj₀ j)
    rw [truncWeightedOp_single P dStar hN₁ hN₂ hdStar_pos ht0 j 1 i, one_mul,
      truncWeightedEntry, weightedEntry_apply, abs_mul,
      abs_of_nonneg (div_nonneg (hdStar_pos _).le (hdStar_pos _).le)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hdStar_pos _).le (hdStar_pos _).le)
    have hlam_bd : ∀ m : ℤ, |(truncBDP P N₁ N₂).lam t m| ≤ P.delta := fun m ↦ by
      rw [abs_of_nonneg ((truncBDP P N₁ N₂).lam_nonneg ht0 m)]
      exact ((truncBDP P N₁ N₂).lam_le_delta ht0 m).trans_eq (truncBDP_delta P N₁ N₂)
    have hmu_bd : ∀ m : ℤ, |(truncBDP P N₁ N₂).mu t m| ≤ P.delta := fun m ↦ by
      rw [abs_of_nonneg ((truncBDP P N₁ N₂).mu_nonneg ht0 m)]
      exact ((truncBDP P N₁ N₂).mu_le_delta ht0 m).trans_eq (truncBDP_delta P N₁ N₂)
    rw [transformedEntry_apply]
    split_ifs
    · rw [abs_neg]
      exact (abs_add_le _ _).trans
        (by linarith [hlam_bd j.1.1, hmu_bd (j.1.1 + 1), P.delta_nonneg])
    · exact (hmu_bd j.1.1).trans (by linarith [P.delta_nonneg])
    · exact (hlam_bd (j.1.1 + 1)).trans (by linarith [P.delta_nonneg])
    · rw [abs_zero]; linarith [P.delta_nonneg]
    · rw [abs_neg]
      exact (abs_add_le _ _).trans
        (by linarith [hlam_bd (j.1.1 - 1), hmu_bd j.1.1, P.delta_nonneg])
    · exact (hmu_bd (j.1.1 - 1)).trans (by linarith [P.delta_nonneg])
    · exact (hlam_bd j.1.1).trans (by linarith [P.delta_nonneg])
    · rw [abs_zero]; linarith [P.delta_nonneg]
  · have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
    let S : Finset IntNonzero := (Finset.Icc N₁ N₂).subtype (· ≠ 0)
    have hterm : ∀ i : IntNonzero, AEStronglyMeasurable (fun t ↦
        if hi : i.1 ∈ Set.Icc N₁ N₂ then
          (truncWeightedEntry P dStar N₁ N₂ t ⟨i, hi⟩ j) •
            lp.single (E := fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1 ⟨i, hi⟩ 1
        else 0) (volume.restrict (Icc a b)) := fun i ↦ by
      by_cases hi : i.1 ∈ Set.Icc N₁ N₂
      · simp only [dite_eq_left hi, truncWeightedEntry, weightedEntry_apply]
        have htrans : AEStronglyMeasurable
            (fun t ↦ transformedEntry (truncBDP P N₁ N₂) t i j.1)
            (volume.restrict (Icc a b)) := by
          let PStar := truncBDP P N₁ N₂
          have hlam : ∀ m : ℤ, AEStronglyMeasurable (fun t ↦ PStar.lam t m)
              (volume.restrict (Icc a b)) := fun m ↦
            (PStar.aestronglyMeasurable_lam m).mono_set hsub
          have hmu : ∀ m : ℤ, AEStronglyMeasurable (fun t ↦ PStar.mu t m)
              (volume.restrict (Icc a b)) := fun m ↦
            (PStar.aestronglyMeasurable_mu m).mono_set hsub
          by_cases hj : j.1.1 < 0 <;>
            simp only [transformedEntry_def, hj, ↓reduceIte]
          · split_ifs
            · exact ((hlam j.1.1).add (hmu (j.1.1 + 1))).neg
            · exact hmu j.1.1
            · exact hlam (j.1.1 + 1)
            · exact aestronglyMeasurable_const
          · split_ifs
            · exact ((hlam (j.1.1 - 1)).add (hmu j.1.1)).neg
            · exact hmu (j.1.1 - 1)
            · exact hlam j.1.1
            · exact aestronglyMeasurable_const
        exact (htrans.const_mul (dStar i / dStar j.1)).smul_const _
      · simp only [dite_eq_right hi]; exact aestronglyMeasurable_const
    refine (Finset.aestronglyMeasurable_fun_sum S fun i _ ↦ hterm i).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (truncWeightedOp_single_one_eq P dStar hN₁ hN₂ hdStar_pos (ha.trans ht.1) j).symm

private lemma truncToFullInv_comp_truncWeightedOp (P : BilateralBDP) (dStar : IntNonzero → ℝ)
    {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (hdStar_pos : ∀ k, 0 < dStar k)
    {t : ℝ} (ht : 0 ≤ t) :
    let L := semicirculantInvOp ∘L truncLiftCLM N₁ N₂ ∘L truncDiagInvOp dStar N₁ N₂
    L ∘L truncWeightedOp P dStar N₁ N₂ t = reducedOp (truncBDP P N₁ N₂) t ∘L L := by
  intro L
  have hmid : (truncLiftCLM N₁ N₂ ∘L truncDiagInvOp dStar N₁ N₂) ∘L
      truncWeightedOp P dStar N₁ N₂ t =
      transformedOp (truncBDP P N₁ N₂) t ∘L
        (truncLiftCLM N₁ N₂ ∘L truncDiagInvOp dStar N₁ N₂) := by
    refine lpOne_clm_ext_single fun j ↦ ?_
    ext i
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      truncLiftCLM_apply, truncDiagInvOp_single, mul_one, truncLiftCLM_single,
      transformedOp_single (truncBDP P N₁ N₂) ht j.1 (dStar j.1)⁻¹ i]
    by_cases hi : i.1 ∈ Set.Icc N₁ N₂
    · rw [dite_eq_left hi, truncDiagInvOp_apply,
        truncWeightedOp_single P dStar hN₁ hN₂ hdStar_pos ht j 1 ⟨i, hi⟩,
        one_mul, truncWeightedEntry, weightedEntry_apply]
      field_simp [(hdStar_pos i).ne', (hdStar_pos j.1).ne']
    · rw [dite_eq_right hi]
      have hzero := weightedEntry_truncBDP_eq_zero_of_not_mem P dStar hN₁ hN₂ t hi (j := j)
      rw [weightedEntry_apply, mul_eq_zero] at hzero
      rcases hzero with hdiv | htr
      · exfalso; exact div_ne_zero (hdStar_pos i).ne' (hdStar_pos j.1).ne' hdiv
      · rw [htr, mul_zero]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  dsimp only [L]
  have h1 := congrArg (fun T : _ →L[ℝ] _ ↦ T x) hmid
  have h2 := congrArg (fun T : _ →L[ℝ] _ ↦
    T (truncLiftCLM N₁ N₂ (truncDiagInvOp dStar N₁ N₂ x)))
    (semicirculantInvOp_comp_transformedOp (truncBDP P N₁ N₂) ht)
  simpa only [ContinuousLinearMap.comp_apply] using (congrArg semicirculantInvOp h1).trans h2

private noncomputable def truncWeightedForcingVec (P : BilateralBDP) (dStar : IntNonzero → ℝ)
    (N₁ N₂ : ℤ) (t : ℝ) : lp (fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1 :=
  if h : 0 ≤ t ∧ N₁ < 0 ∧ 0 < N₂ then
    (-(dStar negOne * P.mu t 0)) •
        lp.single 1 ⟨negOne, by rw [negOne_val]; exact ⟨by omega, by omega⟩⟩ 1 +
      (dStar posOne * P.lam t 0) •
        lp.single 1 ⟨posOne, by rw [posOne_val]; exact ⟨by omega, by omega⟩⟩ 1
  else 0

private lemma norm_truncWeightedForcingVec_le (P : BilateralBDP) (dStar : IntNonzero → ℝ)
    {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (hdStar_pos : ∀ k, 0 < dStar k)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖truncWeightedForcingVec P dStar N₁ N₂ t‖ ≤
      dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0 := by
  dsimp only [truncWeightedForcingVec]
  rw [dite_eq_left ⟨ht, hN₁, hN₂⟩]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg (hdStar_pos _).le (P.mu_nonneg ht 0)),
    abs_of_nonneg (mul_nonneg (hdStar_pos _).le (P.lam_nonneg ht 0)),
    lp.norm_single zero_lt_one, lp.norm_single zero_lt_one, norm_one, mul_one, mul_one]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (P.mu_le_bar t ht 0) (hdStar_pos _).le)
    (mul_le_mul_of_nonneg_left (P.lam_le_bar t ht 0) (hdStar_pos _).le)

private lemma truncToFullInv_truncWeightedForcingVec (P : BilateralBDP) (dStar : IntNonzero → ℝ)
    {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (hdStar_pos : ∀ k, 0 < dStar k) (t : ℝ) :
    semicirculantInvOp (truncLiftCLM N₁ N₂ (truncDiagInvOp dStar N₁ N₂
      (truncWeightedForcingVec P dStar N₁ N₂ t))) = forcingVec (truncBDP P N₁ N₂) t := by
  by_cases ht : 0 ≤ t
  · dsimp only [truncWeightedForcingVec]
    rw [dite_eq_left ⟨ht, hN₁, hN₂⟩, ← lp.single_smul, ← lp.single_smul,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, map_add, map_add, map_add,
      truncDiagInvOp_single, truncDiagInvOp_single,
      truncLiftCLM_single, truncLiftCLM_single,
      show (dStar negOne)⁻¹ * -(dStar negOne * P.mu t 0) = -P.mu t 0 by
        field_simp [(hdStar_pos negOne).ne'],
      show (dStar posOne)⁻¹ * (dStar posOne * P.lam t 0) = P.lam t 0 by
        field_simp [(hdStar_pos posOne).ne'],
      ← mul_one (-P.mu t 0), ← mul_one (P.lam t 0),
      ← smul_eq_mul (a := -P.mu t 0) (b := 1), ← smul_eq_mul (a := P.lam t 0) (b := 1),
      lp.single_smul, lp.single_smul, ← map_add,
      show (-P.mu t 0) • lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 negOne 1 +
        P.lam t 0 • lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 posOne 1 =
        transformedForcingVec (truncBDP P N₁ N₂) t from by
        rw [transformedForcingVec_of_nonneg _ ht, truncBDP_mu_zero P hN₁ hN₂ t,
          truncBDP_lam_zero P hN₁ hN₂ t],
      semicirculantInvOp_transformedForcingVec]
  · have hlt : t < 0 := not_le.mp ht
    dsimp only [truncWeightedForcingVec]
    rw [dite_eq_right (fun h ↦ ht h.1), map_zero, map_zero, map_zero, forcingVec_of_neg _ hlt]

private lemma integrableOn_truncWeightedForcingVec (P : BilateralBDP) (dStar : IntNonzero → ℝ)
    {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (hdStar_pos : ∀ k, 0 < dStar k)
    {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (truncWeightedForcingVec P dStar N₁ N₂) (Icc a b) := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
  have hmeas : AEStronglyMeasurable (truncWeightedForcingVec P dStar N₁ N₂)
      (volume.restrict (Icc a b)) :=
    (((((P.aestronglyMeasurable_mu 0).mono_set hsub).const_mul (dStar negOne)).neg.smul_const
        (lp.single (E := fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1
          ⟨negOne, by rw [negOne_val]; exact ⟨by omega, by omega⟩⟩ 1)).add
      ((((P.aestronglyMeasurable_lam 0).mono_set hsub).const_mul (dStar posOne)).smul_const
        (lp.single (E := fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1
          ⟨posOne, by rw [posOne_val]; exact ⟨by omega, by omega⟩⟩ 1))).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      dsimp only [truncWeightedForcingVec, Pi.add_apply, Pi.neg_apply]
      rw [dite_eq_left ⟨ha.trans ht.1, hN₁, hN₂⟩])
  refine (integrableOn_const (C := dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0)
    (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact norm_truncWeightedForcingVec_le P dStar hN₁ hN₂ hdStar_pos (ha.trans ht.1)

private lemma intervalIntegral_exp_neg_le {β t : ℝ} (hβ : 0 < β) :
    ∫ τ in (0 : ℝ)..t, Real.exp (-β * (t - τ)) ≤ 1 / β := by
  let F : ℝ → ℝ := fun τ ↦ β⁻¹ * Real.exp (-β * (t - τ))
  have hF : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt F (Real.exp (-β * (t - τ))) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun x ↦ -β * (t - x)) β τ := by
      have := ((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).const_mul (-β)
      simpa using this
    have hexp := hlin.exp
    have := hexp.const_mul β⁻¹
    simpa [F, mul_comm, inv_mul_cancel_left₀ hβ.ne'] using this
  have hcont : IntervalIntegrable (fun τ ↦ Real.exp (-β * (t - τ))) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
  dsimp only [F]
  rw [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero, one_div]
  linarith [mul_pos (inv_pos.mpr hβ) (Real.exp_pos (-β * t))]

/-- **Truncated coordinate upper bound**: for the truncated process `truncBDP P N₁ N₂` started at
`0`, every coordinate `k : TruncIndex N₁ N₂` satisfies
`p*_k(t) ≤ M* (d*_{-1} μ̄_0 + d*_1 λ̄_0) / (β* ∑_{j=min(1,k)}^{max(-1,k)} d*_j)`. -/
theorem trunc_coord_le (P : BilateralBDP) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂)
    (dStar : IntNonzero → ℝ) (hdStar_pos : ∀ k, 0 < dStar k)
    {MStar βStar : ℝ} (hMStar : 0 < MStar) (hβStar : 0 < βStar)
    (hExpStar : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStar P dStar N₁ N₂ τ) ≤ MStar * Real.exp (-βStar * (t - s)))
    {t : ℝ} (ht : 0 ≤ t) (k : TruncIndex N₁ N₂) :
    bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) t k.1.1 ≤
      (MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0)) /
        (βStar * weightPrefixSum dStar k.1) := by
  let PStar := truncBDP P N₁ N₂
  let p₀ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 0 1
  let pStar : ℝ → lp (fun _ : ℤ ↦ ℝ) 1 := bdpProb PStar p₀
  let L : lp (fun _ : TruncIndex N₁ N₂ ↦ ℝ) 1 →L[ℝ] lp (fun _ : IntNonzero ↦ ℝ) 1 :=
    semicirculantInvOp ∘L truncLiftCLM N₁ N₂ ∘L truncDiagInvOp dStar N₁ N₂
  obtain ⟨C, hW⟩ :=
    isStronglyIntegrableLinearOn_truncWeightedOp P dStar hN₁ hN₂ hdStar_pos le_rfl ht
  have hg :=
    integrableOn_truncWeightedForcingVec P dStar hN₁ hN₂ hdStar_pos (a := 0) (b := t) le_rfl
  have hfW := hW.isCaratheodoryLipschitzOn_apply hg
  let u := hfW.forwardSol 0
  have hu_0 : u 0 = 0 := hfW.forwardSol_initial 0
  have hu_cont : ContinuousOn u (Icc 0 t) := hfW.continuousOn_forwardSol 0
  have hu_int : ∀ r ∈ Icc 0 t,
      u r = u 0 + ∫ τ in (0 : ℝ)..r,
        (truncWeightedOp P dStar N₁ N₂ τ (u τ) + truncWeightedForcingVec P dStar N₁ N₂ τ) := by
    intro r hr; rw [hu_0]; exact hfW.forwardSol_eq_add_intervalIntegral 0 r hr
  have hbeta := intervalIntegrable_betaStar P dStar hN₁ hN₂ hdStar_pos le_rfl ht
  have hlog : ∀ᵐ τ ∂volume.restrict (Icc 0 t),
      (truncWeightedOp P dStar N₁ N₂ τ).logNorm ≤ -betaStar P dStar N₁ N₂ τ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact logNorm_truncWeightedOp_le P dStar hN₁ hN₂ hdStar_pos hτ.1
  have hu_bd := ODE.norm_strongLinearPropagator_duhamel_le hW hg hbeta.neg hlog hu_cont hu_int
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  rw [hu_0, norm_zero, zero_mul, zero_add] at hu_bd
  have hQ_cont : ContinuousOn (fun τ ↦ Real.exp (-∫ ξ in τ..t, betaStar P dStar N₁ N₂ ξ))
      (Icc 0 t) := by
    have hp := intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le ht ▸ (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hbeta)
    rw [uIcc_of_le ht] at hp
    refine Real.continuous_exp.comp_continuousOn
      (((continuousOn_const (c := ∫ ξ in (0 : ℝ)..t, betaStar P dStar N₁ N₂ ξ)).sub hp).neg.congr
        fun τ hτ ↦ ?_)
    dsimp only [Pi.neg_apply, Pi.sub_apply]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hbeta.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le ht ▸ hτ)))
      (hbeta.mono_set (uIcc_subset_uIcc (uIcc_of_le ht ▸ hτ) right_mem_uIcc))
    linarith
  have h_iv1 : IntervalIntegrable
      (fun τ ↦ Real.exp (∫ ξ in τ..t, (-betaStar P dStar N₁ N₂) ξ) *
        ‖truncWeightedForcingVec P dStar N₁ N₂ τ‖) volume 0 t := by
    have heq : (fun τ ↦ Real.exp (∫ ξ in τ..t, (-betaStar P dStar N₁ N₂) ξ) *
          ‖truncWeightedForcingVec P dStar N₁ N₂ τ‖) =
        (fun τ ↦ Real.exp (-∫ ξ in τ..t, betaStar P dStar N₁ N₂ ξ) *
          ‖truncWeightedForcingVec P dStar N₁ N₂ τ‖) := by
      funext τ; simp only [Pi.neg_apply, intervalIntegral.integral_neg]
    rw [heq, intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    obtain ⟨M_Q, hMQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ_cont
    refine (hg.norm.const_mul (max M_Q 0)).mono'
      ((hQ_cont.aestronglyMeasurable measurableSet_Icc).mul hg.norm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_mul, norm_norm]
    exact mul_le_mul_of_nonneg_right ((hMQ τ hτ).trans (le_max_left M_Q 0)) (norm_nonneg _)
  let B₀ : ℝ := dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0
  have hB₀_nn : 0 ≤ B₀ := add_nonneg
    (mul_nonneg (hdStar_pos _).le ((P.mu_nonneg le_rfl 0).trans (P.mu_le_bar 0 le_rfl 0)))
    (mul_nonneg (hdStar_pos _).le ((P.lam_nonneg le_rfl 0).trans (P.lam_le_bar 0 le_rfl 0)))
  have h_iv2 : IntervalIntegrable (fun τ ↦ (MStar * B₀) * Real.exp (-βStar * (t - τ)))
      volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t).const_mul _
  have hu_norm : ‖u t‖ ≤ (MStar * B₀) / βStar := by
    refine hu_bd.trans ?_
    have hmono := intervalIntegral.integral_mono_on ht h_iv1 h_iv2 fun τ hτ ↦ by
      simp only [Pi.neg_apply, intervalIntegral.integral_neg]
      have h1 := hExpStar τ t hτ.1 hτ.2
      have h2 := norm_truncWeightedForcingVec_le P dStar hN₁ hN₂ hdStar_pos hτ.1
      calc Real.exp (-∫ ξ in τ..t, betaStar P dStar N₁ N₂ ξ) *
              ‖truncWeightedForcingVec P dStar N₁ N₂ τ‖
          ≤ (MStar * Real.exp (-βStar * (t - τ))) * B₀ :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hMStar.le (Real.exp_nonneg _))
        _ = (MStar * B₀) * Real.exp (-βStar * (t - τ)) := by ring
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    calc (MStar * B₀) * ∫ τ in (0 : ℝ)..t, Real.exp (-βStar * (t - τ))
        ≤ (MStar * B₀) * (1 / βStar) :=
          mul_le_mul_of_nonneg_left (intervalIntegral_exp_neg_le hβStar)
            (mul_nonneg hMStar.le hB₀_nn)
      _ = (MStar * B₀) / βStar := by ring
  let y : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1 := fun r ↦ L (u r)
  have hy_cont : ContinuousOn y (Icc 0 t) := L.continuous.comp_continuousOn hu_cont
  have hu_rhs_int : IntegrableOn
      (fun τ ↦ truncWeightedOp P dStar N₁ N₂ τ (u τ) + truncWeightedForcingVec P dStar N₁ N₂ τ)
      (Icc 0 t) :=
    hfW.integrableOn_comp hu_cont
  have hy_int : ∀ r ∈ Icc 0 t,
      y r = 0 + ∫ τ in (0 : ℝ)..r, (reducedOp PStar τ (y τ) + forcingVec PStar τ) := by
    intro r hr
    have hiv : IntervalIntegrable
        (fun τ ↦ truncWeightedOp P dStar N₁ N₂ τ (u τ) + truncWeightedForcingVec P dStar N₁ N₂ τ)
        volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hu_rhs_int.mono_set (Icc_subset_Icc_right hr.2))
    dsimp only [y, L]
    rw [zero_add, hu_int r hr, hu_0, zero_add, ← L.intervalIntegral_comp_comm hiv]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le hr.1] at hτ
    have hcomp := congrArg (fun T : _ →L[ℝ] _ ↦ T (u τ))
      (truncToFullInv_comp_truncWeightedOp P dStar hN₁ hN₂ hdStar_pos hτ.1.le)
    have hforc := truncToFullInv_truncWeightedForcingVec P dStar hN₁ hN₂ hdStar_pos τ
    simp only [L, ContinuousLinearMap.comp_apply, map_add] at hcomp ⊢
    rw [hcomp, hforc]
  let zStar : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1 := fun r ↦ reducedVecCLM (pStar r)
  have hz_cont : ContinuousOn zStar (Icc 0 t) :=
    reducedVecCLM.continuous.comp_continuousOn
      ((continuousOn_bdpProb PStar p₀).mono fun _ hr ↦ hr.1)
  have hz_int : ∀ r ∈ Icc 0 t,
      zStar r = 0 + ∫ τ in (0 : ℝ)..r, (reducedOp PStar τ (zStar τ) + forcingVec PStar τ) := by
    intro r hr
    have hp_int : ∀ s ∈ Icc 0 t,
        pStar s = pStar 0 + ∫ τ in (0 : ℝ)..s, generatorOp PStar τ (pStar τ) :=
      fun s hs ↦ by
        dsimp only [pStar]
        rw [bdpProb_zero]
        exact bdpProb_eq_add_intervalIntegral PStar hs.1 p₀
    have hsum0 : ∑' i : ℤ, pStar 0 i = 1 := by
      dsimp only [pStar]; rw [bdpProb_zero]; exact (isProbVec_single (0 : ℤ)).tsum_eq_one
    have hz0 : zStar 0 = 0 := by
      dsimp only [zStar, pStar]; rw [bdpProb_zero]; exact reducedVecCLM_single_zero 1
    simpa only [hz0, zStar, pStar] using reducedVec_eq_add_intervalIntegral PStar le_rfl ht
      (left_mem_Icc.mpr ht) ((continuousOn_bdpProb PStar p₀).mono fun _ h ↦ h.1)
      hp_int hsum0 r hr
  have hR :=
    (isStronglyIntegrableLinearOn_reducedOp PStar le_rfl ht).isCaratheodoryLipschitzOn_apply
      (integrableOn_forcingVec PStar le_rfl ht)
  have hz_eq_y : zStar t = y t :=
    (hR.eqOn_forwardSol_of_eq_add_intervalIntegral hz_cont hz_int ⟨ht, le_rfl⟩).trans
      (hR.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont hy_int ⟨ht, le_rfl⟩).symm
  have hp_prob : IsProbVec (pStar t) := isProbVec_bdpProb PStar ht (isProbVec_single 0)
  have hu_tail : ∀ m : TruncIndex N₁ N₂, dStar m.1 * tailSumEntry (zStar t) m.1 = u t m := by
    intro m
    rw [hz_eq_y]
    change dStar m.1 * tailSumEntry (semicirculantInvOp
      (truncLiftCLM N₁ N₂ (truncDiagInvOp dStar N₁ N₂ (u t)))) m.1 = u t m
    rw [tailSumEntry_semicirculantInvOp, truncLiftCLM_apply, dite_eq_left m.2,
      truncDiagInvOp_apply, mul_inv_cancel_left₀ (hdStar_pos m.1).ne']
  have hprefix_pos : 0 < weightPrefixSum dStar k.1 := by
    have hk_ne := k.1.2
    rcases lt_or_gt_of_ne hk_ne with hneg | hpos
    · exact (hdStar_pos k.1).trans_le
        (le_weightPrefixSum_of_le_neg (fun j ↦ (hdStar_pos j).le) hneg le_rfl)
    · exact (hdStar_pos k.1).trans_le
        (le_weightPrefixSum_of_pos_le (fun j ↦ (hdStar_pos j).le) hpos le_rfl)
  have hkey : weightPrefixSum dStar k.1 * pStar t k.1.1 ≤ ‖u t‖ := by
    have : Finite (TruncIndex N₁ N₂) := truncIndex_finite N₁ N₂
    let S_int : Finset ℤ := Finset.Icc (min 1 k.1.1) (max (-1) k.1.1)
    have hpt_le : ∀ j : ℤ, j ∈ S_int →
        (if hj : j = 0 then 0 else dStar ⟨j, hj⟩) * pStar t k.1.1 ≤
          if hmem : ∃ hj : j ≠ 0, j ∈ Set.Icc N₁ N₂ then
            |u t ⟨⟨j, hmem.1⟩, hmem.2⟩| else 0 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj0 : j ≠ 0 := by
        rcases lt_or_gt_of_ne k.1.2 with hkneg | hkpos
        · rw [max_eq_left (by omega)] at hj; omega
        · rw [min_eq_left (by omega)] at hj; omega
      have hj_icc : j ∈ Set.Icc N₁ N₂ := by
        have hk2 := k.2
        rw [Set.mem_Icc] at hk2 ⊢
        rcases lt_or_gt_of_ne k.1.2 with hkneg | hkpos
        · rw [min_eq_right (by omega), max_eq_left (by omega)] at hj; omega
        · rw [min_eq_left (by omega), max_eq_right (by omega)] at hj; omega
      rw [dite_eq_right hj0, dite_eq_left ⟨hj0, hj_icc⟩]
      let m : TruncIndex N₁ N₂ := ⟨⟨j, hj0⟩, hj_icc⟩
      rw [← hu_tail m, abs_mul, abs_of_pos (hdStar_pos m.1)]
      refine mul_le_mul_of_nonneg_left ?_ (hdStar_pos m.1).le
      have hz_nn : ∀ r : IntNonzero, 0 ≤ zStar t r := fun r ↦ by
        dsimp only [zStar]; rw [reducedVecCLM_apply]; exact hp_prob.nonneg r.1
      have hz_sum : Summable fun r : IntNonzero ↦ zStar t r :=
        (hp_prob.summable.comp_injective Subtype.val_injective).congr fun r ↦ by
          dsimp only [zStar]; rw [reducedVecCLM_apply]; rfl
      rcases lt_or_gt_of_ne k.1.2 with hkneg | hkpos
      · rw [min_eq_right (by omega), max_eq_left (by omega)] at hj
        have hmneg : m.1.1 < 0 := by dsimp [m]; omega
        rw [tailSumEntry_of_neg _ hmneg, abs_neg,
          abs_of_nonneg (tsum_nonneg fun n : ℕ ↦ hz_nn ⟨m.1.1 - ↑n, by dsimp [m]; omega⟩)]
        let n0 : ℕ := (m.1.1 - k.1.1).toNat
        have hn0 : (⟨m.1.1 - n0, by dsimp [m]; omega⟩ : IntNonzero) = k.1 :=
          Subtype.ext (by dsimp [m, n0]; omega)
        have hsum_n : Summable fun n : ℕ ↦ zStar t ⟨m.1.1 - n, by dsimp [m]; omega⟩ :=
          hz_sum.comp_injective (fun a b h ↦ by
            have hv := congrArg Subtype.val h; dsimp at hv; omega)
        have hle := hsum_n.le_tsum n0 fun n _ ↦ hz_nn _
        dsimp only [zStar] at hle
        rw [hn0, reducedVecCLM_apply] at hle
        exact hle
      · rw [min_eq_left (by omega), max_eq_right (by omega)] at hj
        have hmpos : 1 ≤ m.1.1 := by dsimp [m]; omega
        rw [tailSumEntry_of_pos _ hmpos,
          abs_of_nonneg (tsum_nonneg fun n : ℕ ↦ hz_nn ⟨m.1.1 + ↑n, by dsimp [m]; omega⟩)]
        let n0 : ℕ := (k.1.1 - m.1.1).toNat
        have hn0 : (⟨m.1.1 + n0, by dsimp [m]; omega⟩ : IntNonzero) = k.1 :=
          Subtype.ext (by dsimp [m, n0]; omega)
        have hsum_n : Summable fun n : ℕ ↦ zStar t ⟨m.1.1 + n, by dsimp [m]; omega⟩ :=
          hz_sum.comp_injective (fun a b h ↦ by
            have hv := congrArg Subtype.val h; dsimp at hv; omega)
        have hle := hsum_n.le_tsum n0 fun n _ ↦ hz_nn _
        dsimp only [zStar] at hle
        rw [hn0, reducedVecCLM_apply] at hle
        exact hle
    have hsum1 := Finset.sum_le_sum hpt_le
    rw [← Finset.sum_mul, ← weightPrefixSum_def] at hsum1
    refine hsum1.trans ?_
    rw [lpOne_norm_eq_tsum]
    have hinj : Function.Injective (fun m : TruncIndex N₁ N₂ ↦ m.1.1) := fun a b h ↦
      Subtype.ext (Subtype.ext h)
    let g : ℤ → ℝ := fun j ↦
      if hmem : ∃ hj : j ≠ 0, j ∈ Set.Icc N₁ N₂ then |u t ⟨⟨j, hmem.1⟩, hmem.2⟩| else 0
    have hg_sum : Summable g := by
      refine summable_of_ne_finset_zero (s := Finset.Icc N₁ N₂) fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      dsimp only [g]
      exact dite_eq_right fun hmem ↦ hj hmem.2
    have hsupp : Function.support g ⊆ Set.range (fun m : TruncIndex N₁ N₂ ↦ m.1.1) := by
      intro j hj
      by_contra hnot
      apply hj
      dsimp only [g]
      exact dite_eq_right fun hmem ↦ hnot ⟨⟨⟨j, hmem.1⟩, hmem.2⟩, rfl⟩
    have heq : (∑' m : TruncIndex N₁ N₂, |u t m|) = ∑' j : ℤ, g j := by
      rw [← hinj.tsum_eq hsupp]
      exact tsum_congr fun m ↦ by dsimp only [g]; rw [dite_eq_left ⟨m.1.2, m.2⟩]
    rw [heq]
    exact hg_sum.sum_le_tsum S_int fun _ _ ↦ by
      dsimp only [g]; split_ifs <;> positivity
  calc pStar t k.1.1
      ≤ ‖u t‖ / weightPrefixSum dStar k.1 := by
        rw [le_div_iff₀ hprefix_pos, mul_comm]; exact hkey
    _ ≤ ((MStar * B₀) / βStar) / weightPrefixSum dStar k.1 :=
        div_le_div_of_nonneg_right hu_norm hprefix_pos.le
    _ = (MStar * B₀) / (βStar * weightPrefixSum dStar k.1) := div_div _ _ _

/-- Negative-boundary specialization of `trunc_coord_le` at `k = N₁`. -/
theorem trunc_boundary_neg_le (P : BilateralBDP) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂)
    (dStar : IntNonzero → ℝ) (hdStar_pos : ∀ k, 0 < dStar k)
    {MStar βStar : ℝ} (hMStar : 0 < MStar) (hβStar : 0 < βStar)
    (hExpStar : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStar P dStar N₁ N₂ τ) ≤ MStar * Real.exp (-βStar * (t - s)))
    {t : ℝ} (ht : 0 ≤ t) :
    bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) t N₁ ≤
      (MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0)) /
        (βStar * ∑ j ∈ Finset.Icc N₁ (-1), if hj : j = 0 then 0 else dStar ⟨j, hj⟩) := by
  let k : TruncIndex N₁ N₂ := ⟨⟨N₁, hN₁.ne⟩, ⟨le_rfl, (hN₁.trans hN₂).le⟩⟩
  have hk := trunc_coord_le P hN₁ hN₂ dStar hdStar_pos hMStar hβStar hExpStar ht k
  dsimp only [k] at hk
  rwa [weightPrefixSum_neg dStar (k := ⟨N₁, hN₁.ne⟩) hN₁] at hk

/-- Positive-boundary specialization of `trunc_coord_le` at `k = N₂`. -/
theorem trunc_boundary_pos_le (P : BilateralBDP) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂)
    (dStar : IntNonzero → ℝ) (hdStar_pos : ∀ k, 0 < dStar k)
    {MStar βStar : ℝ} (hMStar : 0 < MStar) (hβStar : 0 < βStar)
    (hExpStar : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStar P dStar N₁ N₂ τ) ≤ MStar * Real.exp (-βStar * (t - s)))
    {t : ℝ} (ht : 0 ≤ t) :
    bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) t N₂ ≤
      (MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0)) /
        (βStar * ∑ j ∈ Finset.Icc 1 N₂, if hj : j = 0 then 0 else dStar ⟨j, hj⟩) := by
  let k : TruncIndex N₁ N₂ := ⟨⟨N₂, hN₂.ne'⟩, ⟨(hN₁.trans hN₂).le, le_rfl⟩⟩
  have hk := trunc_coord_le P hN₁ hN₂ dStar hdStar_pos hMStar hβStar hExpStar ht k
  dsimp only [k] at hk
  rwa [weightPrefixSum_pos dStar (k := ⟨N₂, hN₂.ne'⟩) (by dsimp; omega)] at hk

end FiniteStateTrunc

end Papers.arxiv_2110_02191
