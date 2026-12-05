module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Infinite Compositions
   and Complex Dynamics; Generalizing Schr\"{o}der and Abel Functions", arXiv:2108.13519,
   https://arxiv.org/abs/2108.13519. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13519.AsymptoticAbel
public import Papers.arxiv_2108_13519.InfiniteComposition
public import Papers.arxiv_2108_13519.ModifiedAbel
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The Almost-Schröder Function and the Good Asymptotics Theorem

This module formalizes the almost-Schröder function $P_\lambda$ and the Good Asymptotics Theorem
from Section 3 of Nixon (`arXiv:2108.13519`).

Passing to the multiplicative coordinate $w = e^{\beta s}$ with $\lambda = e^{-\beta}$
($0 < |\lambda| < 1$), we construct the holomorphic almost-Schröder function
$$P_\lambda(w) = \Omega_{j=1}^\infty \frac{w f(z)}{\lambda^{-j} + w} \bullet 0$$
away from the poles $w = -\lambda^{-j}$, prove the functional equation
$P_\lambda(w / \lambda) = \frac{w}{w + 1} f(P_\lambda(w))$ and the change-of-variables bridge
$P_{e^{-\beta}}(e^{\beta s}) = F_\beta(s)$, and establish the Good Asymptotics Theorem
$f^{-1}(P_\lambda(w / \lambda)) - P_\lambda(w) = O(w^{-1})$ in preimage and left-inverse forms
under standard Lean axioms.

## Main declarations

* `almostSchroderTerm`, `almostSchroderDomain`, `almostSchroder`, `isOpen_almostSchroderDomain`,
  `almostSchroder_tendstoLocallyUniformlyOn_and_differentiableOn`: the almost-Schröder infinite
  right-composition, holomorphy, and functional equation
  $P_\lambda(w / \lambda) = \frac{w}{w + 1} f(P_\lambda(w))$.
* `almostSchroder_exp_eq_logisticAbel`, `almostSchroder_eq_logisticAbel_log_div`:
  change-of-variables identities relating $P_\lambda$ and $F_\beta$.
* `almostSchroder_good_asymptotics_preimage_isBigO`, `almostSchroder_good_asymptotics_inv_isBigO`,
  `almostSchroder_exists_radius_good_asymptotics_inv_isBigO`: the Good Asymptotics Theorem
  $f^{-1}(P_\lambda(w / \lambda)) - P_\lambda(w) = O(w^{-1})$.

## Source correspondence

* `main.tex`, Section 3, lines 306–352: almost-Schröder
  construction and change of variables (lines 306–322) and Theorem 3.3 (`\label{thmGA}`, Good
  Asymptotics Theorem, lines 326–334).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Metric Set Topology

namespace Papers.arxiv_2108_13519

/-! ### The Almost-Schröder Function and the Good Asymptotics Theorem -/

/-- Step map $H_j(w, z) = \frac{w}{\lambda^{-(j+1)} + w} f(z)$ of the almost-Schröder infinite
right-composition. -/
noncomputable def almostSchroderTerm (lam : ℂ) (f : ℂ → ℂ) (j : ℕ) (w z : ℂ) : ℂ :=
  (w / (lam ^ (-(j + 1 : ℤ)) + w)) * f z

theorem almostSchroderTerm_def (lam : ℂ) (f : ℂ → ℂ) :
    almostSchroderTerm lam f = fun (j : ℕ) w z ↦ (w / (lam ^ (-(j + 1 : ℤ)) + w)) * f z := by
  unfold almostSchroderTerm; rfl

@[simp]
theorem almostSchroderTerm_apply (lam : ℂ) (f : ℂ → ℂ) (j : ℕ) (w z : ℂ) :
    almostSchroderTerm lam f j w z = (w / (lam ^ (-(j + 1 : ℤ)) + w)) * f z := by
  unfold almostSchroderTerm; rfl

/-- Domain of holomorphy of the almost-Schröder function, consisting of all `w : ℂ` avoiding the
negative reciprocal powers `-lam ^ (-(j + 1 : ℤ))`. -/
def almostSchroderDomain (lam : ℂ) : Set ℂ :=
  {w : ℂ | ∀ j : ℕ, lam ^ (-(j + 1 : ℤ)) + w ≠ 0}

theorem almostSchroderDomain_def (lam : ℂ) :
    almostSchroderDomain lam = {w : ℂ | ∀ j : ℕ, lam ^ (-(j + 1 : ℤ)) + w ≠ 0} := by
  unfold almostSchroderDomain; rfl

@[simp]
theorem mem_almostSchroderDomain_iff {lam w : ℂ} :
    w ∈ almostSchroderDomain lam ↔ ∀ j : ℕ, lam ^ (-(j + 1 : ℤ)) + w ≠ 0 := by
  rw [almostSchroderDomain_def]; rfl

/-- Infinite right-composition limit
$P_\lambda(w) = \Omega_{j=1}^\infty \frac{w f(z)}{\lambda^{-j} + w} \bullet 0$ solving the
almost-Schröder equation. -/
noncomputable def almostSchroder (lam : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  omegaCompLimit (almostSchroderTerm lam f) w 0

theorem almostSchroder_def (lam : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    almostSchroder lam f w = omegaCompLimit (almostSchroderTerm lam f) w 0 := by
  unfold almostSchroder; rfl

/-- Value of `almostSchroder lam f` at the origin `w = 0`. -/
@[simp]
theorem almostSchroder_zero (lam : ℂ) (f : ℂ → ℂ) :
    almostSchroder lam f 0 = 0 := by
  rw [almostSchroder_def, omegaCompLimit_def]
  have hseq : (fun n ↦ omegaCompParam (almostSchroderTerm lam f) n 0 0) = fun _ ↦ (0 : ℂ) := by
    ext n; cases n <;> simp
  rw [hseq]
  exact tendsto_const_nhds.limUnder_eq

private lemma norm_zpow_neg_succ (lam : ℂ) (j : ℕ) :
    ‖lam ^ (-(j + 1 : ℤ))‖ = (‖lam‖⁻¹) ^ (j + 1) := by
  have hexp : (-(j + 1 : ℤ)) = -(((j + 1 : ℕ) : ℤ)) := by push_cast; ring
  rw [hexp, zpow_neg, zpow_natCast, norm_inv, norm_pow, inv_pow]

/-- Closed disk around the origin contained in `almostSchroderDomain lam` when `0 < ‖lam‖ < 1`. -/
theorem closedBall_subset_almostSchroderDomain
    {lam : ℂ} (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) :
    closedBall (0 : ℂ) ((1 + ‖lam‖⁻¹) / 2) ⊆ almostSchroderDomain lam := by
  have hone_lt : 1 < ‖lam‖⁻¹ := (one_lt_inv₀ hlam0).mpr hlam1
  intro w hw
  rw [mem_closedBall, dist_zero_right] at hw
  rw [mem_almostSchroderDomain_iff]
  intro j hzero
  have hnorm_eq : ‖lam ^ (-(j + 1 : ℤ))‖ = ‖w‖ := by
    rw [eq_neg_of_add_eq_zero_left hzero, norm_neg]
  have hpow_ge : ‖lam‖⁻¹ ≤ (‖lam‖⁻¹) ^ (j + 1) :=
    le_self_pow₀ hone_lt.le (Nat.succ_ne_zero j)
  rw [norm_zpow_neg_succ] at hnorm_eq
  linarith

/-- For `0 < ‖lam‖ < 1`, the origin belongs to `almostSchroderDomain lam`. -/
theorem zero_mem_almostSchroderDomain
    {lam : ℂ} (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) :
    (0 : ℂ) ∈ almostSchroderDomain lam := by
  have hone_lt : 1 < ‖lam‖⁻¹ := (one_lt_inv₀ hlam0).mpr hlam1
  exact closedBall_subset_almostSchroderDomain hlam0 hlam1 (mem_closedBall_self (by linarith))

/-- For `0 < ‖lam‖ < 1`, `almostSchroderDomain lam` is an open subset of `ℂ`. -/
theorem isOpen_almostSchroderDomain
    {lam : ℂ} (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) :
    IsOpen (almostSchroderDomain lam) := by
  have hone_lt : 1 < ‖lam‖⁻¹ := (one_lt_inv₀ hlam0).mpr hlam1
  rw [isOpen_iff_mem_nhds]
  intro w₀ hw₀
  have hpow_top : Tendsto (fun j : ℕ ↦ (‖lam‖⁻¹) ^ (j + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hone_lt).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow_top.eventually_gt_atTop (‖w₀‖ + 1))
  let U : Set ℂ := ball w₀ 1 ∩
    ⋂ j ∈ Finset.range N, (fun w : ℂ ↦ lam ^ (-(j + 1 : ℤ)) + w) ⁻¹' {0}ᶜ
  have hU_open : IsOpen U :=
    isOpen_ball.inter (isOpen_biInter_finset fun _ _ ↦
      isOpen_compl_singleton.preimage (continuous_const.add continuous_id))
  have hw₀_mem : w₀ ∈ U :=
    ⟨mem_ball_self zero_lt_one,
      mem_iInter₂.mpr fun j _ ↦ (mem_almostSchroderDomain_iff.mp hw₀) j⟩
  refine mem_of_superset (hU_open.mem_nhds hw₀_mem) fun w hw ↦ ?_
  rw [mem_almostSchroderDomain_iff]
  intro j
  by_cases hj : j < N
  · exact mem_iInter₂.mp hw.2 j (Finset.mem_range.mpr hj)
  · intro hzero
    have hgt : ‖w₀‖ + 1 < (‖lam‖⁻¹) ^ (j + 1) := hN j (not_lt.mp hj)
    have hdist : ‖w - w₀‖ < 1 := by simpa [dist_eq_norm] using hw.1
    have htri := norm_le_norm_add_norm_sub' w w₀
    have heq : (‖lam‖⁻¹) ^ (j + 1) = ‖w‖ := by
      rw [← norm_zpow_neg_succ, eq_neg_of_add_eq_zero_left hzero, norm_neg]
    linarith

private lemma almostSchroderTerm_div_zero
    {lam : ℂ} (hlam : lam ≠ 0) (f : ℂ → ℂ) (w z : ℂ) :
    almostSchroderTerm lam f 0 (w / lam) z = (w / (w + 1)) * f z := by
  simp only [almostSchroderTerm_apply]
  congr 1
  have hzpow : lam ^ (-((0 : ℕ) + 1 : ℤ)) = lam⁻¹ := by simp
  rw [hzpow]
  have hnum : (w / lam) * lam = w := div_mul_cancel₀ w hlam
  have hden : (lam⁻¹ + w / lam) * lam = w + 1 := by
    rw [add_mul, inv_mul_cancel₀ hlam, div_mul_cancel₀ w hlam, add_comm]
  calc (w / lam) / (lam⁻¹ + w / lam)
    _ = ((w / lam) * lam) / ((lam⁻¹ + w / lam) * lam) := (mul_div_mul_right _ _ hlam).symm
    _ = w / (w + 1) := by rw [hnum, hden]

private lemma almostSchroderTerm_div_succ
    {lam : ℂ} (hlam : lam ≠ 0) (f : ℂ → ℂ) (j : ℕ) (w z : ℂ) :
    almostSchroderTerm lam f (j + 1) (w / lam) z = almostSchroderTerm lam f j w z := by
  simp only [almostSchroderTerm_apply]
  congr 1
  have hzpow : lam ^ (-((j + 1 : ℕ) + 1 : ℤ)) * lam = lam ^ (-(j + 1 : ℤ)) := by
    have h1 : (-((j + 1 : ℕ) + 1 : ℤ)) = (-(j + 1 : ℤ)) - 1 := by push_cast; ring
    rw [h1, zpow_sub_one₀ hlam, inv_mul_cancel_right₀ hlam]
  have hnum : (w / lam) * lam = w := div_mul_cancel₀ w hlam
  have hden : (lam ^ (-((j + 1 : ℕ) + 1 : ℤ)) + w / lam) * lam =
      lam ^ (-(j + 1 : ℤ)) + w := by
    rw [add_mul, hzpow, div_mul_cancel₀ w hlam]
  calc (w / lam) / (lam ^ (-((j + 1 : ℕ) + 1 : ℤ)) + w / lam)
    _ = ((w / lam) * lam) / ((lam ^ (-((j + 1 : ℕ) + 1 : ℤ)) + w / lam) * lam) :=
      (mul_div_mul_right _ _ hlam).symm
    _ = w / (lam ^ (-(j + 1 : ℤ)) + w) := by rw [hnum, hden]

/-- If `w / lam ∈ almostSchroderDomain lam` and `lam ≠ 0`, then `w ∈ almostSchroderDomain lam`
and `w + 1 ≠ 0`. -/
theorem mem_almostSchroderDomain_and_add_one_ne_zero_of_div_mem
    {lam w : ℂ} (hlam : lam ≠ 0) (hw : w / lam ∈ almostSchroderDomain lam) :
    w ∈ almostSchroderDomain lam ∧ w + 1 ≠ 0 := by
  rw [mem_almostSchroderDomain_iff] at hw ⊢
  refine ⟨fun j hzero ↦ hw (j + 1) ?_, fun hzero ↦ hw 0 ?_⟩
  · have hden : (lam ^ (-((j + 1 : ℕ) + 1 : ℤ)) + w / lam) * lam =
        lam ^ (-(j + 1 : ℤ)) + w := by
      have h1 : (-((j + 1 : ℕ) + 1 : ℤ)) = (-(j + 1 : ℤ)) - 1 := by push_cast; ring
      rw [add_mul, h1, zpow_sub_one₀ hlam, inv_mul_cancel_right₀ hlam, div_mul_cancel₀ _ hlam]
    exact (mul_eq_zero.mp (hden.trans hzero)).resolve_right hlam
  · have hden : (lam ^ (-((0 : ℕ) + 1 : ℤ)) + w / lam) * lam = w + 1 := by
      have hzpow : lam ^ (-((0 : ℕ) + 1 : ℤ)) = lam⁻¹ := by simp
      rw [hzpow, add_mul, inv_mul_cancel₀ hlam, div_mul_cancel₀ w hlam, add_comm]
    exact (mul_eq_zero.mp (hden.trans hzero)).resolve_right hlam

private lemma almostSchroderWeight_summable_on_compact
    {lam : ℂ} (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1)
    {S : Set ℂ} (hS_sub : S ⊆ almostSchroderDomain lam) (hS_comp : IsCompact S) :
    ∃ M : ℕ → ℝ, Summable M ∧
      ∀ (j : ℕ), ∀ w ∈ S, ‖w / (lam ^ (-(j + 1 : ℤ)) + w)‖ ≤ M j := by
  have hone_lt : 1 < ‖lam‖⁻¹ := (one_lt_inv₀ hlam0).mpr hlam1
  obtain ⟨B, hB⟩ := hS_comp.exists_bound_of_continuousOn continuous_id.continuousOn
  let B' : ℝ := max B 0
  have hpow_top : Tendsto (fun j : ℕ ↦ (‖lam‖⁻¹) ^ (j + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hone_lt).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow_top.eventually_ge_atTop (2 * (B' + 1)))
  have hcont_j : ∀ j : ℕ, ContinuousOn (fun w : ℂ ↦ w / (lam ^ (-(j + 1 : ℤ)) + w)) S :=
    fun j ↦ continuousOn_id.div (continuousOn_const.add continuousOn_id)
      fun _ hw ↦ (mem_almostSchroderDomain_iff.mp (hS_sub hw)) j
  choose C hC using fun j ↦ hS_comp.exists_bound_of_continuousOn (hcont_j j)
  let M : ℕ → ℝ := fun j ↦
    (if j < N then max (C j) 0 else 0) + 2 * B' * ‖lam‖ ^ (j + 1)
  have hM_fin : Summable (fun j : ℕ ↦ if j < N then max (C j) 0 else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
    have hj' : ¬ j < N := by simpa [Finset.mem_range] using hj
    simp [hj']
  have hM_tail : Summable (fun j : ℕ ↦ 2 * B' * ‖lam‖ ^ (j + 1)) := by
    have hrew : (fun j : ℕ ↦ 2 * B' * ‖lam‖ ^ (j + 1)) =
        fun j : ℕ ↦ (2 * B' * ‖lam‖) * ‖lam‖ ^ j := by ext j; ring
    rw [hrew]
    exact (summable_geometric_of_lt_one hlam0.le hlam1).mul_left _
  refine ⟨M, hM_fin.add hM_tail, fun j w hw ↦ ?_⟩
  have htail_nn : 0 ≤ 2 * B' * ‖lam‖ ^ (j + 1) := by positivity
  by_cases hj : j < N
  · have hCj : ‖w / (lam ^ (-(j + 1 : ℤ)) + w)‖ ≤ max (C j) 0 :=
      (hC j w hw).trans (le_max_left _ _)
    have hhead : (if j < N then max (C j) 0 else 0) = max (C j) 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hj h
    simpa only [M, hhead] using hCj.trans (le_add_of_nonneg_right htail_nn)
  · have hhead_zero : (if j < N then max (C j) 0 else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hj
    have hw_le : ‖w‖ ≤ B' := (hB w hw).trans (le_max_left B 0)
    have hpow_ge : 2 * (B' + 1) ≤ (‖lam‖⁻¹) ^ (j + 1) := hN j (not_lt.mp hj)
    have hden_lower : (1 / 2) * (‖lam‖⁻¹) ^ (j + 1) ≤ ‖lam ^ (-(j + 1 : ℤ)) + w‖ := by
      have htri : ‖lam ^ (-(j + 1 : ℤ))‖ ≤ ‖lam ^ (-(j + 1 : ℤ)) + w‖ + ‖w‖ := by
        simpa using norm_sub_le (lam ^ (-(j + 1 : ℤ)) + w) w
      rw [norm_zpow_neg_succ] at htri
      linarith
    have hhalf_pos : 0 < (1 / 2) * (‖lam‖⁻¹) ^ (j + 1) := by positivity
    have hbound_j : ‖w / (lam ^ (-(j + 1 : ℤ)) + w)‖ ≤ 2 * B' * ‖lam‖ ^ (j + 1) := by
      rw [norm_div]
      calc ‖w‖ / ‖lam ^ (-(j + 1 : ℤ)) + w‖
        _ ≤ B' / ‖lam ^ (-(j + 1 : ℤ)) + w‖ :=
          div_le_div_of_nonneg_right hw_le (norm_nonneg _)
        _ ≤ B' / ((1 / 2) * (‖lam‖⁻¹) ^ (j + 1)) :=
          div_le_div_of_nonneg_left (le_max_right B 0) hhalf_pos hden_lower
        _ = 2 * B' * ‖lam‖ ^ (j + 1) := by
          rw [inv_pow]
          field_simp [hlam0.ne']
    simpa only [M, hhead_zero, zero_add] using hbound_j

/-- Locally uniform convergence, holomorphy on `almostSchroderDomain lam`, and the almost-Schröder
functional equation `P_lam(w / lam) = (w / (w + 1)) * f(P_lam(w))` for `0 < ‖lam‖ < 1` and entire
`f`. -/
theorem almostSchroder_tendstoLocallyUniformlyOn_and_differentiableOn
    {lam : ℂ} {f : ℂ → ℂ} (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1)
    (hf : Differentiable ℂ f) :
    TendstoLocallyUniformlyOn
      (fun n (p : ℂ × ℂ) ↦ omegaCompParam (almostSchroderTerm lam f) n p.1 p.2)
      (fun p ↦ almostSchroder lam f p.1) atTop (almostSchroderDomain lam ×ˢ Set.univ) ∧
    DifferentiableOn ℂ (almostSchroder lam f) (almostSchroderDomain lam) ∧
    (∀ {w : ℂ}, w / lam ∈ almostSchroderDomain lam →
      almostSchroder lam f (w / lam) = (w / (w + 1)) * f (almostSchroder lam f w)) := by
  let D : Set ℂ := almostSchroderDomain lam
  have hD_open : IsOpen D := isOpen_almostSchroderDomain hlam0 hlam1
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hlam0
  have hH_diff_D : ∀ j, DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ almostSchroderTerm lam f j p.1 p.2) (D ×ˢ Set.univ) := by
    intro j
    simp_rw [almostSchroderTerm_apply]
    have hw_quot : DifferentiableOn ℂ (fun w : ℂ ↦ w / (lam ^ (-(j + 1 : ℤ)) + w)) D :=
      fun w hw ↦ (differentiableAt_id.div
        (differentiableAt_id.const_add (lam ^ (-(j + 1 : ℤ))))
        ((mem_almostSchroderDomain_iff.mp hw) j)).differentiableWithinAt
    exact (hw_quot.comp (differentiableOn_fst (s := D ×ˢ Set.univ))
      fun _ hp ↦ (mem_prod.mp hp).1).mul (hf.comp differentiable_snd).differentiableOn
  have hlocal : ∀ w₀ ∈ D, ∃ r > 0, ball w₀ r ⊆ D ∧
      TendstoLocallyUniformlyOn
        (fun n (p : ℂ × ℂ) ↦ omegaCompParam (almostSchroderTerm lam f) n p.1 p.2)
        (fun p ↦ almostSchroder lam f p.1) atTop (ball w₀ r ×ˢ Set.univ) ∧
      DifferentiableOn ℂ (almostSchroder lam f) (ball w₀ r) ∧
      (∀ w' ∈ ball w₀ r, almostSchroder lam f w' =
        almostSchroderTerm lam f 0 w'
          (omegaCompLimit (fun j ↦ almostSchroderTerm lam f (j + 1)) w' 0)) := by
    intro w₀ hw₀
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hD_open w₀ hw₀
    let r : ℝ := δ / 2
    have hr_pos : 0 < r := half_pos hδ_pos
    have hCB_sub : closedBall w₀ r ⊆ D :=
      (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
    have hB_sub : ball w₀ r ⊆ D := ball_subset_closedBall.trans hCB_sub
    have hsum_B : ∀ N ⊆ (Set.univ : Set ℂ), IsCompact N →
        ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ w ∈ ball w₀ r, ∀ z ∈ N,
          ‖almostSchroderTerm lam f j w z - 0‖ ≤ M j := by
      intro N _ hN_comp
      obtain ⟨Mw, hMw_sum, hMw⟩ := almostSchroderWeight_summable_on_compact hlam0 hlam1
        hCB_sub (isCompact_closedBall w₀ r)
      obtain ⟨Cf, hCf⟩ := hN_comp.exists_bound_of_continuousOn hf.continuous.continuousOn
      let Cf' : ℝ := max Cf 0
      refine ⟨fun j ↦ Mw j * Cf', hMw_sum.mul_right Cf', fun j w hw z hz ↦ ?_⟩
      have hw_cb : w ∈ closedBall w₀ r := ball_subset_closedBall hw
      have hMw_nn : 0 ≤ Mw j := (norm_nonneg _).trans (hMw j w hw_cb)
      rw [sub_zero, almostSchroderTerm_apply, norm_mul]
      exact mul_le_mul (hMw j w hw_cb) ((hCf z hz).trans (le_max_left Cf 0))
        (norm_nonneg _) hMw_nn
    obtain ⟨hloc, _, hdiff, hshift⟩ :=
      infiniteComposition_tendstoLocallyUniformlyOn_and_differentiableOn
        (S := ball w₀ r) (G := Set.univ) (A := (0 : ℂ)) (H := almostSchroderTerm lam f)
        isOpen_ball isOpen_univ (mem_univ 0)
        (fun j ↦ (hH_diff_D j).mono (prod_mono_left hB_sub))
        (fun _ ↦ mapsTo_univ _ _) hsum_B
    refine ⟨r, hr_pos, hB_sub, ?_, ?_, ?_⟩
    · simpa only [← almostSchroder_def] using hloc
    · simpa only [← almostSchroder_def] using hdiff
    · intro w' hw'
      simpa only [← almostSchroder_def] using hshift w' hw'
  choose r hr_pos hr_sub hloc hdiff hshift using hlocal
  refine ⟨?_, ?_, ?_⟩
  · have hunion_eq :
        (⋃ w₀ ∈ (Set.univ : Set D), ball w₀.1 (r w₀.1 w₀.2) ×ˢ (Set.univ : Set ℂ)) =
          D ×ˢ Set.univ := by
      ext p
      constructor
      · intro hp
        rcases mem_iUnion₂.mp hp with ⟨w₀, _, hp_prod⟩
        exact ⟨hr_sub w₀.1 w₀.2 (mem_prod.mp hp_prod).1, mem_univ _⟩
      · intro hp
        exact mem_iUnion₂.mpr ⟨⟨p.1, (mem_prod.mp hp).1⟩, mem_univ _,
          ⟨mem_ball_self (hr_pos p.1 (mem_prod.mp hp).1), mem_univ _⟩⟩
    rw [← hunion_eq]
    exact tendstoLocallyUniformlyOn_biUnion (fun _ _ ↦ isOpen_ball.prod isOpen_univ)
      (fun w₀ _ ↦ hloc w₀.1 w₀.2)
  · intro w₀ hw₀
    exact ((hdiff w₀ hw₀).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (hr_pos w₀ hw₀)))).differentiableWithinAt
  · intro w hw_div
    have h0 := hshift (w / lam) hw_div (w / lam) (mem_ball_self (hr_pos (w / lam) hw_div))
    have htail_eq : omegaCompLimit (fun j ↦ almostSchroderTerm lam f (j + 1)) (w / lam) 0 =
        almostSchroder lam f w := by
      rw [almostSchroder_def, omegaCompLimit_def, omegaCompLimit_def]
      congr 1; ext n; simp only [omegaCompParam_def]; congr 1; ext j z
      exact almostSchroderTerm_div_succ hlam_ne f j w z
    rw [htail_eq, almostSchroderTerm_div_zero hlam_ne] at h0
    exact h0

/-- Holomorphy of `almostSchroder lam f` on `almostSchroderDomain lam`. -/
theorem almostSchroder_differentiableOn
    {lam : ℂ} {f : ℂ → ℂ} (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1)
    (hf : Differentiable ℂ f) :
    DifferentiableOn ℂ (almostSchroder lam f) (almostSchroderDomain lam) :=
  (almostSchroder_tendstoLocallyUniformlyOn_and_differentiableOn hlam0 hlam1 hf).2.1

/-- Almost-Schröder functional equation `P_lam(w / lam) = (w / (w + 1)) * f(P_lam(w))` whenever
`w / lam ∈ almostSchroderDomain lam`. -/
theorem almostSchroder_functional_eq
    {lam : ℂ} {f : ℂ → ℂ} (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1)
    (hf : Differentiable ℂ f) {w : ℂ} (hw : w / lam ∈ almostSchroderDomain lam) :
    almostSchroder lam f (w / lam) = (w / (w + 1)) * f (almostSchroder lam f w) :=
  (almostSchroder_tendstoLocallyUniformlyOn_and_differentiableOn hlam0 hlam1 hf).2.2 hw

/-- Exact change-of-variables bridge `P_{exp(-beta)}(exp(beta * s)) = F_beta(s)` between the
almost-Schröder function and the logistic modified Abel function. -/
theorem almostSchroder_exp_eq_logisticAbel (beta : ℂ) (f : ℂ → ℂ) (s : ℂ) :
    almostSchroder (Complex.exp (-beta)) f (Complex.exp (beta * s)) =
      logisticAbel beta f s := by
  rw [almostSchroder_def, logisticAbel_apply, modifiedAbel_def, omegaCompLimit_def,
    omegaCompLimit_def]
  congr 1; ext n; simp only [omegaCompParam_def]; congr 1; ext j z
  simp only [almostSchroderTerm_apply, abelTerm_apply, logisticWeight_apply]
  congr 1
  have hzpow : (Complex.exp (-beta)) ^ (-(j + 1 : ℤ)) =
      Complex.exp (((j + 1 : ℕ) : ℂ) * beta) := by
    have hexp : (-(j + 1 : ℤ)) = -(((j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; ring
  have hfac : Complex.exp (((j + 1 : ℕ) : ℂ) * beta) + Complex.exp (beta * s) =
      Complex.exp (beta * s) * (Complex.exp (-beta * (s - (j + 1 : ℕ))) + 1) := by
    rw [mul_add, mul_one, ← Complex.exp_add]
    have hexp_eq : ((j + 1 : ℕ) : ℂ) * beta = beta * s + -beta * (s - (j + 1 : ℕ)) := by ring
    rw [hexp_eq]
  rw [hzpow, hfac]
  have hexp_ne : Complex.exp (beta * s) ≠ 0 := Complex.exp_ne_zero (beta * s)
  calc Complex.exp (beta * s) /
        (Complex.exp (beta * s) * (Complex.exp (-beta * (s - (j + 1 : ℕ))) + 1))
    _ = (Complex.exp (beta * s) * 1) /
        (Complex.exp (beta * s) * (Complex.exp (-beta * (s - (j + 1 : ℕ))) + 1)) := by rw [mul_one]
    _ = 1 / (Complex.exp (-beta * (s - (j + 1 : ℕ))) + 1) :=
      mul_div_mul_left 1 _ hexp_ne

/-- Logarithmic form of the change-of-variables identity `P_{exp(-beta)}(w) = F_beta(log(w) / beta)`
for `beta ≠ 0` and `w ≠ 0`. -/
theorem almostSchroder_eq_logisticAbel_log_div
    {beta w : ℂ} (hbeta : beta ≠ 0) (hw : w ≠ 0) (f : ℂ → ℂ) :
    almostSchroder (Complex.exp (-beta)) f w =
      logisticAbel beta f (Complex.log w / beta) := by
  have hexp : Complex.exp (beta * (Complex.log w / beta)) = w := by
    rw [mul_div_cancel₀ _ hbeta, Complex.exp_log hw]
  simpa only [hexp] using almostSchroder_exp_eq_logisticAbel beta f (Complex.log w / beta)

private lemma eventually_norm_gt_of_tendsto_comp_almostSchroder
    {lam : ℂ} {f : ℂ → ℂ} {l : Filter ℂ}
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) (hf : Differentiable ℂ f)
    (hfP : Tendsto (fun w ↦ ‖f (almostSchroder lam f w)‖) l atTop) :
    ∀ᶠ w in l, (1 + ‖lam‖⁻¹) / 2 < ‖w‖ := by
  let r₀ : ℝ := (1 + ‖lam‖⁻¹) / 2
  have hsub : closedBall (0 : ℂ) r₀ ⊆ almostSchroderDomain lam :=
    closedBall_subset_almostSchroderDomain hlam0 hlam1
  have hcont : ContinuousOn (fun w ↦ f (almostSchroder lam f w)) (closedBall (0 : ℂ) r₀) :=
    hf.continuous.comp_continuousOn
      ((almostSchroder_differentiableOn hlam0 hlam1 hf).continuousOn.mono hsub)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn hcont
  filter_upwards [hfP.eventually_gt_atTop B] with w hw
  by_contra hle
  push Not at hle
  have hmem : w ∈ closedBall (0 : ℂ) r₀ := by simpa [mem_closedBall, dist_zero_right] using hle
  exact (hB w hmem).not_gt hw

private lemma almostSchroder_div_eq_div_one_add_inv
    {lam w : ℂ} {f : ℂ → ℂ}
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) (hf : Differentiable ℂ f)
    (hdw : w / lam ∈ almostSchroderDomain lam) (hw_ne : w ≠ 0) :
    almostSchroder lam f (w / lam) = f (almostSchroder lam f w) / (1 + w⁻¹) := by
  have hw1_ne : w + 1 ≠ 0 :=
    (mem_almostSchroderDomain_and_add_one_ne_zero_of_div_mem (norm_pos_iff.mp hlam0) hdw).2
  rw [almostSchroder_functional_eq hlam0 hlam1 hf hdw]
  have halg : 1 + w⁻¹ = (w + 1) / w := by field_simp [hw_ne]
  rw [halg]
  field_simp [hw_ne, hw1_ne]

/-- Good Asymptotics Theorem in preimage form: for an entire function `f` satisfying
`‖f u‖ ≤ b * ‖deriv f u‖` at large modulus and `0 < ‖lam‖ < 1`, along any filter `l` where
`w / lam ∈ almostSchroderDomain lam` eventually and `‖f (almostSchroder lam f w)‖ → +∞`, we have
`‖almostSchroder lam f (w / lam)‖ → +∞` automatically and there exists a preimage family
`u_inv : ℂ → ℂ` with `f (u_inv w) = almostSchroder lam f (w / lam)` eventually and
`u_inv w - almostSchroder lam f w = O(w⁻¹)`. -/
theorem almostSchroder_good_asymptotics_preimage_isBigO
    {lam : ℂ} {f : ℂ → ℂ} {b R : ℝ} {l : Filter ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ u : ℂ, R ≤ ‖u‖ → ‖f u‖ ≤ b * ‖deriv f u‖)
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1)
    (hdom : ∀ᶠ w in l, w / lam ∈ almostSchroderDomain lam)
    (hfP : Tendsto (fun w ↦ ‖f (almostSchroder lam f w)‖) l atTop) :
    Tendsto (fun w ↦ ‖almostSchroder lam f (w / lam)‖) l atTop ∧
      ∃ u_inv : ℂ → ℂ,
        (∀ᶠ w in l, f (u_inv w) = almostSchroder lam f (w / lam)) ∧
        (fun w ↦ u_inv w - almostSchroder lam f w) =O[l] (fun w ↦ w⁻¹) := by
  have hone_lt : 1 < ‖lam‖⁻¹ := (one_lt_inv₀ hlam0).mpr hlam1
  let r₀ : ℝ := (1 + ‖lam‖⁻¹) / 2
  have hr₀_gt_one : 1 < r₀ := by dsimp [r₀]; linarith
  have hr_inv_lt : r₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr₀_gt_one
  have hw_gt : ∀ᶠ w in l, r₀ < ‖w‖ :=
    eventually_norm_gt_of_tendsto_comp_almostSchroder hlam0 hlam1 hf hfP
  have hP_div_inf : Tendsto (fun w ↦ ‖almostSchroder lam f (w / lam)‖) l atTop := by
    refine tendsto_atTop.mpr fun K ↦ ?_
    filter_upwards [hdom, hw_gt, hfP.eventually_ge_atTop (2 * max K 0)] with w hdw hwn hfn
    rw [almostSchroder_functional_eq hlam0 hlam1 hf hdw, norm_mul, norm_div]
    have hden_le : ‖w + 1‖ ≤ 2 * ‖w‖ := by
      have h1 : ‖w + 1‖ ≤ ‖w‖ + 1 := by simpa using norm_add_le w 1
      linarith
    have hden_pos : 0 < ‖w + 1‖ := by
      have htri : ‖w‖ ≤ ‖w + 1‖ + 1 := by simpa using norm_sub_le (w + 1) 1
      linarith
    have hrat : 1 / 2 ≤ ‖w‖ / ‖w + 1‖ := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith
    calc K
      _ ≤ (1 / 2) * (2 * max K 0) := by linarith [le_max_left K 0]
      _ ≤ (‖w‖ / ‖w + 1‖) * ‖f (almostSchroder lam f w)‖ :=
        mul_le_mul hrat hfn (by positivity) (by positivity)
  obtain ⟨_, _, hgen⟩ := filter_preimage_and_inv_of_norm_le_lt_one hf hb hR hbound hr_inv_lt
  have hy : ∀ᶠ w in l, almostSchroder lam f (w / lam) =
      f (almostSchroder lam f w) / (1 + w⁻¹) := by
    filter_upwards [hdom, hw_gt] with w hdw hwn
    exact almostSchroder_div_eq_div_one_add_inv hlam0 hlam1 hf hdw (norm_pos_iff.mp (by linarith))
  have hδ : ∀ᶠ w in l, ‖w⁻¹‖ ≤ r₀⁻¹ := hw_gt.mono fun w hwn ↦ by
    rw [norm_inv]; exact inv_anti₀ (by linarith) hwn.le
  exact ⟨hP_div_inf, (hgen hy hfP hδ).1⟩

/-- General left-inverse form of the Good Asymptotics Theorem: there exists a radius multiplier
`C_rad > 0` (depending only on `lam`, `b`, and `R`) such that along any filter `l` with
`w / lam ∈ almostSchroderDomain lam` eventually, `‖f (almostSchroder lam f w)‖ → +∞`, and any map
`g` acting as a left-inverse of `f` on `closedBall (almostSchroder lam f w) (C_rad * ‖w⁻¹‖)`, we
have `f (g (almostSchroder lam f (w / lam))) = almostSchroder lam f (w / lam)` eventually and
`g (almostSchroder lam f (w / lam)) - almostSchroder lam f w = O(w⁻¹)`. -/
theorem almostSchroder_exists_radius_good_asymptotics_inv_isBigO
    {lam : ℂ} {f : ℂ → ℂ} {b R : ℝ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ u : ℂ, R ≤ ‖u‖ → ‖f u‖ ≤ b * ‖deriv f u‖)
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) :
    ∃ C_rad > 0, ∀ {g : ℂ → ℂ} {l : Filter ℂ},
      (∀ᶠ w in l, w / lam ∈ almostSchroderDomain lam) →
      Tendsto (fun w ↦ ‖f (almostSchroder lam f w)‖) l atTop →
      (∀ᶠ w in l,
        ∀ z ∈ closedBall (almostSchroder lam f w) (C_rad * ‖w⁻¹‖), g (f z) = z) →
      (∀ᶠ w in l, f (g (almostSchroder lam f (w / lam))) = almostSchroder lam f (w / lam)) ∧
        (fun w ↦ g (almostSchroder lam f (w / lam)) - almostSchroder lam f w) =O[l]
          (fun w ↦ w⁻¹) := by
  have hone_lt : 1 < ‖lam‖⁻¹ := (one_lt_inv₀ hlam0).mpr hlam1
  let r₀ : ℝ := (1 + ‖lam‖⁻¹) / 2
  have hr₀_gt_one : 1 < r₀ := by dsimp [r₀]; linarith
  have hr_inv_lt : r₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr₀_gt_one
  obtain ⟨C, hC_pos, hgen⟩ := filter_preimage_and_inv_of_norm_le_lt_one hf hb hR hbound hr_inv_lt
  refine ⟨C, hC_pos, ?_⟩
  intro g l hdom hfP hg
  have hw_gt : ∀ᶠ w in l, r₀ < ‖w‖ :=
    eventually_norm_gt_of_tendsto_comp_almostSchroder hlam0 hlam1 hf hfP
  have hy : ∀ᶠ w in l, almostSchroder lam f (w / lam) =
      f (almostSchroder lam f w) / (1 + w⁻¹) := by
    filter_upwards [hdom, hw_gt] with w hdw hwn
    exact almostSchroder_div_eq_div_one_add_inv hlam0 hlam1 hf hdw (norm_pos_iff.mp (by linarith))
  have hδ : ∀ᶠ w in l, ‖w⁻¹‖ ≤ r₀⁻¹ := hw_gt.mono fun w hwn ↦ by
    rw [norm_inv]; exact inv_anti₀ (by linarith) hwn.le
  exact (hgen hy hfP hδ).2 hg

/-- Good Asymptotics Theorem in left-inverse branch form with explicit `2 * b` radius when
`‖w‖ → +∞`: if `g` is a left-inverse of `f` on
`closedBall (almostSchroder lam f w) (2 * b * ‖w⁻¹‖)`, then
`f (g (almostSchroder lam f (w / lam))) = almostSchroder lam f (w / lam)` eventually and
`g (almostSchroder lam f (w / lam)) - almostSchroder lam f w = O(w⁻¹)`. -/
theorem almostSchroder_good_asymptotics_inv_isBigO
    {lam : ℂ} {f g : ℂ → ℂ} {b R : ℝ} {l : Filter ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ u : ℂ, R ≤ ‖u‖ → ‖f u‖ ≤ b * ‖deriv f u‖)
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1)
    (hdom : ∀ᶠ w in l, w / lam ∈ almostSchroderDomain lam)
    (hw_inf : Tendsto norm l atTop)
    (hfP : Tendsto (fun w ↦ ‖f (almostSchroder lam f w)‖) l atTop)
    (hg : ∀ᶠ w in l,
      ∀ z ∈ closedBall (almostSchroder lam f w) (2 * b * ‖w⁻¹‖), g (f z) = z) :
    (∀ᶠ w in l, f (g (almostSchroder lam f (w / lam))) = almostSchroder lam f (w / lam)) ∧
      (fun w ↦ g (almostSchroder lam f (w / lam)) - almostSchroder lam f w) =O[l]
        (fun w ↦ w⁻¹) := by
  have hy : ∀ᶠ w in l, almostSchroder lam f (w / lam) =
      f (almostSchroder lam f w) / (1 + w⁻¹) := by
    filter_upwards [hdom, hw_inf.eventually_ge_atTop 16] with w hdw hw16
    exact almostSchroder_div_eq_div_one_add_inv hlam0 hlam1 hf hdw (norm_pos_iff.mp (by linarith))
  have hδ_16 : ∀ᶠ w in l, ‖w⁻¹‖ ≤ 1 / 16 :=
    (hw_inf.eventually_ge_atTop 16).mono fun w hw16 ↦ by
      rw [norm_inv, one_div]; exact inv_anti₀ (by norm_num) hw16
  exact filter_inv_of_norm_le_sixteenth hf hb hR hbound hy hfP hδ_16 hg

end Papers.arxiv_2108_13519
