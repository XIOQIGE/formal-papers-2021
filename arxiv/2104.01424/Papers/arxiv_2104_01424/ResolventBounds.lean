module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Belabbas Madani, Zohra Bendaoud,
   "Exponential stability of c0-semigroup via Lyapunov inequality in Banach space",
   arXiv:2104.01424, https://arxiv.org/abs/2104.01424. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Spectral
public import Papers.arxiv_2104_01424.LyapunovStability

import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries

/-!
# Uniform Resolvent Bounds from Lyapunov Operator Inequalities

This module formalizes Section 3 (`Theorem \label{bound1,bound2}`, equations `(2)` and `(3)`) of
Belabbas Madani and Zohra Bendaoud, *Exponential stability of C0-Semigroup via Lyapunov inequality
in Banach space* (`arXiv:2104.01424`):

1. **Right half-plane uniform resolvent bound (`eq. (2)`)**:
   For any `Q ∈ complexLyapunovSolutionSet S hS` and every `z : ℂ` with `0 ≤ z.re`,
   `z ∈ (S.complexGenerator hS).resolventSet` and
   `‖(S.complexGenerator hS).resolvent z‖ ≤ 2 * ‖Q‖`, hence
   `‖(S.complexGenerator hS).resolvent z‖ ≤ 2 * sInf (norm '' complexLyapunovSolutionSet S hS)`.
2. **Half-plane continuation into `Re λ ≥ -δ₀` (sharp repair of `eq. (3)`)**:
   Using Neumann series continuation from `i Im z` across the imaginary axis, for every
   `Q ∈ complexLyapunovSolutionSet S hS` (on any nontrivial complex Banach space `X`) and any
   `δ > 0` with `2 * δ * ‖Q‖ < 1` (for instance `δ₀ = (4 * ‖Q‖)⁻¹`), every `z : ℂ` with
   `-δ ≤ z.re` belongs to `(S.complexGenerator hS).resolventSet` and satisfies
   `‖(S.complexGenerator hS).resolvent z‖ ≤ 2 * ‖Q‖ / (1 - 2 * δ * ‖Q‖)` (in particular `≤ 4 * ‖Q‖`
   when `δ = (4 * ‖Q‖)⁻¹`). The paper's printed condition `Re λ ≤ -δ₀` in `(3)` is a typo for
   `Re λ ≥ -δ₀` (`-δ₀ ≤ z.re`); see `Errata.lean` for a counterexample to the literal inequality.
3. **Real generator resolvent bounds at `λ = 0`**:
   Corresponding norm bounds for `(S.generator).resolvent 0` and continuation to `|λ| ≤ δ` on
   real Banach spaces.
-/

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

public section

namespace Papers.arxiv_2104_01424

section ComplexResolventBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Every element `Q ∈ complexLyapunovSolutionSet S hS` on a nontrivial complex Banach space has
strictly positive operator norm `0 < ‖Q‖`. -/
theorem norm_pos_of_mem_complexLyapunovSolutionSet [Nontrivial X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {Q : ConjugateDualOp ℂ X} (hQ : Q ∈ complexLyapunovSolutionSet S hS) :
    0 < ‖Q‖ := by
  by_contra! hle
  have hQ0 : Q = 0 := norm_le_zero_iff.mp hle
  obtain ⟨_, hlyap⟩ := (mem_complexLyapunovSolutionSet_iff S hS Q).mp hQ
  have hdom_zero : ∀ x : S.complexDomain hS, (x : X) = 0 := by
    intro x
    have hx' := (satisfiesComplexLyapunovIneq_iff S hS Q).mp hlyap x
    rw [hQ0] at hx'
    simp only [zero_apply, map_zero, add_zero] at hx'
    have hsq : ‖(x : X)‖ ^ 2 ≤ 0 := by linarith
    have hnorm : ‖(x : X)‖ = 0 := by nlinarith [norm_nonneg (x : X)]
    exact norm_eq_zero.mp hnorm
  have huniv_zero : ∀ x : X, x = 0 := by
    intro x
    have hcl : x ∈ closure (S.complexDomain hS : Set X) := S.dense_complexDomain hS x
    rw [Metric.mem_closure_iff] at hcl
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg x))
    obtain ⟨y, hy, hdist⟩ := hcl ε hε
    have hy0 : y = 0 := hdom_zero ⟨y, hy⟩
    rw [hy0, dist_zero_right] at hdist
    linarith
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy ((huniv_zero x).trans (huniv_zero y).symm)

/-- **Theorem `\label{bound1,bound2}`, eq. `(2)` (pointwise in `Q ∈ L_A`)**: for any
`Q ∈ complexLyapunovSolutionSet S hS` and every `z : ℂ` with `0 ≤ z.re`,
`z ∈ (S.complexGenerator hS).resolventSet` and `‖(S.complexGenerator hS).resolvent z‖ ≤ 2 * ‖Q‖`. -/
theorem norm_resolvent_complexGenerator_le_of_re_nonneg
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {Q : ConjugateDualOp ℂ X} (hQ : Q ∈ complexLyapunovSolutionSet S hS)
    {z : ℂ} (hz : 0 ≤ z.re) :
    z ∈ (S.complexGenerator hS).resolventSet ∧
      ‖(S.complexGenerator hS).resolvent z‖ ≤ 2 * ‖Q‖ := by
  have hstab : S.IsUniformlyExponentiallyStable :=
    isUniformlyExponentiallyStable_of_nonempty_complexLyapunovSolutionSet hS ⟨Q, hQ⟩
  have hres : z ∈ (S.complexGenerator hS).resolventSet :=
    hstab.mem_resolventSet_complexGenerator_of_re_nonneg hS hz
  refine ⟨hres, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_⟩
  obtain ⟨hpos, hlyap⟩ := (mem_complexLyapunovSolutionSet_iff S hS Q).mp hQ
  set Rz : X →L[ℂ] X := (S.complexGenerator hS).resolvent z
  have hmem : Rz y ∈ (S.complexGenerator hS).domain :=
    LinearPMap.resolvent_mem_domain hres y
  let x : S.complexDomain hS :=
    ⟨Rz y, by rw [← S.complexGenerator_domain hS]; exact hmem⟩
  have hresolvent_eq : (S.complexGenerator hS) ⟨Rz y, hmem⟩ = z • Rz y - y := by
    calc (S.complexGenerator hS) ⟨Rz y, hmem⟩
        = z • Rz y - (z • Rz y - (S.complexGenerator hS) ⟨Rz y, hmem⟩) := (sub_sub_self _ _).symm
      _ = z • Rz y - y := by rw [LinearPMap.smul_sub_apply_resolvent hres y]
  have hlyap_x :
      RCLike.re (Q (z • Rz y - y) (Rz y) + Q (Rz y) (z • Rz y - y)) ≤ -‖Rz y‖ ^ 2 := by
    have h1 := (satisfiesComplexLyapunovIneq_iff S hS Q).mp hlyap x
    simpa only [x, hresolvent_eq] using h1
  have hexpand :
      Q (z • Rz y - y) (Rz y) + Q (Rz y) (z • Rz y - y) =
        ((2 * z.re : ℝ) : ℂ) * Q (Rz y) (Rz y) - (Q y (Rz y) + Q (Rz y) y) := by
    rw [map_sub, sub_apply, map_smul, smul_apply, map_sub, map_smulₛₗ]
    have hconj : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := Complex.add_conj z
    calc z • Q (Rz y) (Rz y) - Q y (Rz y) +
          (starRingEnd ℂ z • Q (Rz y) (Rz y) - Q (Rz y) y)
        = (z + starRingEnd ℂ z) * Q (Rz y) (Rz y) - (Q y (Rz y) + Q (Rz y) y) := by
            simp only [smul_eq_mul]
            ring
      _ = ((2 * z.re : ℝ) : ℂ) * Q (Rz y) (Rz y) - (Q y (Rz y) + Q (Rz y) y) := by
            rw [hconj]
  rw [hexpand, map_sub] at hlyap_x
  have hre_diag : RCLike.re (((2 * z.re : ℝ) : ℂ) * Q (Rz y) (Rz y)) =
      (2 * z.re) * RCLike.re (Q (Rz y) (Rz y)) := by
    change (((2 * z.re : ℝ) : ℂ) * Q (Rz y) (Rz y)).re = _
    exact Complex.re_ofReal_mul (2 * z.re) _
  have hdiag_nonneg : 0 ≤ RCLike.re (((2 * z.re : ℝ) : ℂ) * Q (Rz y) (Rz y)) := by
    rw [hre_diag]
    exact mul_nonneg (by linarith) (hpos.re_nonneg (Rz y))
  have hcross_le : RCLike.re (Q y (Rz y) + Q (Rz y) y) ≤ 2 * ‖Q‖ * ‖y‖ * ‖Rz y‖ := by
    rw [map_add]
    have h1 : RCLike.re (Q y (Rz y)) ≤ ‖Q‖ * ‖y‖ * ‖Rz y‖ :=
      (RCLike.re_le_norm _).trans (norm_conjugateDualOp_apply_le Q y (Rz y))
    have h2 : RCLike.re (Q (Rz y) y) ≤ ‖Q‖ * ‖Rz y‖ * ‖y‖ :=
      (RCLike.re_le_norm _).trans (norm_conjugateDualOp_apply_le Q (Rz y) y)
    linarith
  have hsq : ‖Rz y‖ ^ 2 ≤ (2 * ‖Q‖ * ‖y‖) * ‖Rz y‖ := by
    linarith
  by_cases hRzy : ‖Rz y‖ = 0
  · rw [hRzy]
    positivity
  · have hpos_norm : 0 < ‖Rz y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hRzy)
    nlinarith

/-- **Theorem `\label{bound1,bound2}`, eq. `(2)` (infimum over `L_A`)**: whenever
`complexLyapunovSolutionSet S hS` is nonempty, for every `z : ℂ` with `0 ≤ z.re`,
`‖(S.complexGenerator hS).resolvent z‖ ≤ 2 * sInf (norm '' complexLyapunovSolutionSet S hS)`. -/
theorem norm_resolvent_complexGenerator_le_two_mul_inf
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (hne : (complexLyapunovSolutionSet S hS).Nonempty)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(S.complexGenerator hS).resolvent z‖ ≤
      2 * sInf (norm '' complexLyapunovSolutionSet S hS) := by
  have hle : ‖(S.complexGenerator hS).resolvent z‖ / 2 ≤
      sInf (norm '' complexLyapunovSolutionSet S hS) := by
    refine le_csInf (hne.image norm) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hbound := (norm_resolvent_complexGenerator_le_of_re_nonneg hS hQ hz).2
    linarith
  linarith

/-- **Theorem `\label{bound1,bound2}`, eq. `(2)` (supremum over `{z : ℂ | 0 ≤ z.re}`)**:
whenever `complexLyapunovSolutionSet S hS` is nonempty,
`sSup (Set.range fun z : {z : ℂ // 0 ≤ z.re} ↦ ‖(S.complexGenerator hS).resolvent z.1‖) ≤`
`2 * sInf (norm '' complexLyapunovSolutionSet S hS)`. -/
theorem sSup_norm_resolvent_complexGenerator_le_two_mul_inf
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (hne : (complexLyapunovSolutionSet S hS).Nonempty) :
    sSup (Set.range fun z : {z : ℂ // 0 ≤ z.re} ↦ ‖(S.complexGenerator hS).resolvent z.1‖) ≤
      2 * sInf (norm '' complexLyapunovSolutionSet S hS) := by
  refine csSup_le ⟨_, ⟨⟨0, le_rfl⟩, rfl⟩⟩ ?_
  rintro _ ⟨z, rfl⟩
  exact norm_resolvent_complexGenerator_le_two_mul_inf hS hne z.2

/-- **Neumann series continuation into `Re λ ≥ -δ`**: if `Q ∈ complexLyapunovSolutionSet S hS`
and `0 < δ` satisfies `2 * δ * ‖Q‖ < 1`, then every `z : ℂ` with `-δ ≤ z.re` lies in
`(S.complexGenerator hS).resolventSet` and satisfies
`‖(S.complexGenerator hS).resolvent z‖ ≤ 2 * ‖Q‖ / (1 - 2 * δ * ‖Q‖)`. -/
theorem mem_resolventSet_and_norm_resolvent_complexGenerator_le_of_re_ge_neg
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {Q : ConjugateDualOp ℂ X} (hQ : Q ∈ complexLyapunovSolutionSet S hS)
    {δ : ℝ} (hδ : 0 < δ) (hδQ : 2 * δ * ‖Q‖ < 1)
    {z : ℂ} (hz : -δ ≤ z.re) :
    z ∈ (S.complexGenerator hS).resolventSet ∧
      ‖(S.complexGenerator hS).resolvent z‖ ≤ 2 * ‖Q‖ / (1 - 2 * δ * ‖Q‖) := by
  have hdenom_pos : 0 < 1 - 2 * δ * ‖Q‖ := sub_pos.mpr hδQ
  by_cases hz0 : 0 ≤ z.re
  · obtain ⟨hres, hbound⟩ := norm_resolvent_complexGenerator_le_of_re_nonneg hS hQ hz0
    refine ⟨hres, hbound.trans ?_⟩
    rw [le_div_iff₀ hdenom_pos]
    have hnonneg : 0 ≤ 2 * ‖Q‖ := by positivity
    have hle1 : 1 - 2 * δ * ‖Q‖ ≤ 1 := by
      have : 0 ≤ 2 * δ * ‖Q‖ := by positivity
      linarith
    nlinarith
  · push Not at hz0
    let A := S.complexGenerator hS
    let z₀ : ℂ := ⟨0, z.im⟩
    have hz₀_re : 0 ≤ z₀.re := le_rfl
    obtain ⟨hres₀, hbound₀⟩ := norm_resolvent_complexGenerator_le_of_re_nonneg hS hQ hz₀_re
    have hdiff : z - z₀ = (z.re : ℂ) := by
      apply Complex.ext <;> simp [z₀]
    have hdist : ‖z - z₀‖ ≤ δ := by
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hz0]
      linarith
    have hsmall : ‖z - z₀‖ * ‖A.resolvent z₀‖ < 1 := by
      calc ‖z - z₀‖ * ‖A.resolvent z₀‖
          ≤ δ * (2 * ‖Q‖) :=
            mul_le_mul hdist hbound₀ (norm_nonneg _) hδ.le
        _ = 2 * δ * ‖Q‖ := by ring
        _ < 1 := hδQ
    refine ⟨TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one hres₀ hsmall, ?_⟩
    have htsum := LinearPMap.resolvent_eq_tsum hres₀ hsmall
    set r : ℝ := ‖z - z₀‖ * ‖A.resolvent z₀‖
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_lt : r < 1 := hsmall
    have hgeom : HasSum (fun n : ℕ ↦ ‖A.resolvent z₀‖ * r ^ n) (‖A.resolvent z₀‖ * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_left ‖A.resolvent z₀‖
    have hterm_le : ∀ n : ℕ,
        ‖(z₀ - z) ^ n • A.resolvent z₀ ^ (n + 1)‖ ≤ ‖A.resolvent z₀‖ * r ^ n := by
      intro n
      rw [norm_smul, norm_pow, norm_sub_rev]
      calc ‖z - z₀‖ ^ n * ‖A.resolvent z₀ ^ (n + 1)‖
          ≤ ‖z - z₀‖ ^ n * ‖A.resolvent z₀‖ ^ (n + 1) :=
            mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos n))
              (pow_nonneg (norm_nonneg _) n)
        _ = ‖A.resolvent z₀‖ * (‖z - z₀‖ * ‖A.resolvent z₀‖) ^ n := by
            rw [pow_succ']
            ring
        _ = ‖A.resolvent z₀‖ * r ^ n := rfl
    have hsummable_norm : Summable (fun n : ℕ ↦ ‖(z₀ - z) ^ n • A.resolvent z₀ ^ (n + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom.summable
    have hnorm_le : ‖A.resolvent z‖ ≤ ‖A.resolvent z₀‖ / (1 - r) := by
      rw [htsum, div_eq_mul_inv, ← hgeom.tsum_eq]
      exact (norm_tsum_le_tsum_norm hsummable_norm).trans
        (Summable.tsum_le_tsum hterm_le hsummable_norm hgeom.summable)
    calc ‖A.resolvent z‖
        ≤ ‖A.resolvent z₀‖ / (1 - r) := hnorm_le
      _ ≤ (2 * ‖Q‖) / (1 - 2 * δ * ‖Q‖) := by
          have hr_le : r ≤ 2 * δ * ‖Q‖ := by
            calc r = ‖z - z₀‖ * ‖A.resolvent z₀‖ := rfl
              _ ≤ δ * (2 * ‖Q‖) := mul_le_mul hdist hbound₀ (norm_nonneg _) hδ.le
              _ = 2 * δ * ‖Q‖ := by ring
          exact div_le_div₀ (by positivity) hbound₀ hdenom_pos (by linarith)

/-- **Theorem `\label{bound1,bound2}`, eq. `(3)` (supremum over `{z : ℂ | -δ ≤ z.re}`)**:
whenever `Q ∈ complexLyapunovSolutionSet S hS` and `0 < δ` satisfies `2 * δ * ‖Q‖ < 1`,
`sSup (Set.range fun z : {z : ℂ // -δ ≤ z.re} ↦ ‖(S.complexGenerator hS).resolvent z.1‖) ≤`
`2 * ‖Q‖ / (1 - 2 * δ * ‖Q‖)`. -/
theorem sSup_norm_resolvent_complexGenerator_le_of_re_ge_neg
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {Q : ConjugateDualOp ℂ X} (hQ : Q ∈ complexLyapunovSolutionSet S hS)
    {δ : ℝ} (hδ : 0 < δ) (hδQ : 2 * δ * ‖Q‖ < 1) :
    sSup (Set.range fun z : {z : ℂ // -δ ≤ z.re} ↦ ‖(S.complexGenerator hS).resolvent z.1‖) ≤
      2 * ‖Q‖ / (1 - 2 * δ * ‖Q‖) := by
  refine csSup_le ⟨_, ⟨⟨0, by simp [hδ.le]⟩, rfl⟩⟩ ?_
  rintro _ ⟨z, rfl⟩
  exact (mem_resolventSet_and_norm_resolvent_complexGenerator_le_of_re_ge_neg hS hQ hδ hδQ z.2).2

/-- **Theorem `\label{bound1,bound2}`, eq. `(3)` (canonical choice `δ₀ = (4 * ‖Q‖)⁻¹`)**: on any
nontrivial complex Banach space `X` with `Q ∈ complexLyapunovSolutionSet S hS`, setting
`δ₀ = (4 * ‖Q‖)⁻¹ > 0` yields `z ∈ (S.complexGenerator hS).resolventSet` and
`‖(S.complexGenerator hS).resolvent z‖ ≤ 4 * ‖Q‖` for every `z : ℂ` with `-δ₀ ≤ z.re`. -/
theorem mem_resolventSet_and_norm_resolvent_complexGenerator_le_four_mul [Nontrivial X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {Q : ConjugateDualOp ℂ X} (hQ : Q ∈ complexLyapunovSolutionSet S hS) :
    let δ₀ : ℝ := (4 * ‖Q‖)⁻¹
    0 < δ₀ ∧ ∀ z : ℂ, -δ₀ ≤ z.re →
      z ∈ (S.complexGenerator hS).resolventSet ∧
        ‖(S.complexGenerator hS).resolvent z‖ ≤ 4 * ‖Q‖ := by
  have hQ_pos : 0 < ‖Q‖ := norm_pos_of_mem_complexLyapunovSolutionSet hS hQ
  intro δ₀
  have hδ₀ : 0 < δ₀ := inv_pos.mpr (by positivity)
  have hδ₀Q : 2 * δ₀ * ‖Q‖ < 1 := by
    dsimp only [δ₀]
    field_simp [hQ_pos.ne']
    norm_num
  refine ⟨hδ₀, fun z hz ↦ ?_⟩
  obtain ⟨hres, hbound⟩ :=
    mem_resolventSet_and_norm_resolvent_complexGenerator_le_of_re_ge_neg hS hQ hδ₀ hδ₀Q hz
  refine ⟨hres, hbound.trans (le_of_eq ?_)⟩
  dsimp only [δ₀]
  field_simp [hQ_pos.ne']
  norm_num

end ComplexResolventBounds

section RealResolventBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Real resolvent bound for `μ ≥ 0`**: if `Q ∈ lyapunovSolutionSet S` on a real Banach space
`X`, then for every `μ ≥ 0`, `μ ∈ S.generator.resolventSet` and
`‖S.generator.resolvent μ‖ ≤ 2 * ‖Q‖`. -/
theorem norm_resolvent_generator_le_of_nonneg
    {S : StronglyContinuousSemigroup X} {Q : ConjugateDualOp ℝ X}
    (hQ : Q ∈ lyapunovSolutionSet S) {μ : ℝ} (hμ : 0 ≤ μ) :
    μ ∈ S.generator.resolventSet ∧ ‖S.generator.resolvent μ‖ ≤ 2 * ‖Q‖ := by
  have hstab : S.IsUniformlyExponentiallyStable :=
    isUniformlyExponentiallyStable_of_nonempty_lyapunovSolutionSet ⟨Q, hQ⟩
  have hres : μ ∈ S.generator.resolventSet :=
    hstab.mem_resolventSet_generator_of_nonneg hμ
  refine ⟨hres, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_⟩
  obtain ⟨hpos, hlyap⟩ := (mem_lyapunovSolutionSet_iff S Q).mp hQ
  set Rμ : X →L[ℝ] X := S.generator.resolvent μ
  have hmem : Rμ y ∈ S.generator.domain :=
    LinearPMap.resolvent_mem_domain hres y
  let x : S.domain := ⟨Rμ y, by rw [← S.generator_domain]; exact hmem⟩
  have hresolvent_eq : S.generator ⟨Rμ y, hmem⟩ = μ • Rμ y - y := by
    calc S.generator ⟨Rμ y, hmem⟩
        = μ • Rμ y - (μ • Rμ y - S.generator ⟨Rμ y, hmem⟩) := (sub_sub_self _ _).symm
      _ = μ • Rμ y - y := by rw [LinearPMap.smul_sub_apply_resolvent hres y]
  have hlyap_x : Q (μ • Rμ y - y) (Rμ y) + Q (Rμ y) (μ • Rμ y - y) ≤ -‖Rμ y‖ ^ 2 := by
    have h1 := (satisfiesLyapunovIneq_iff S Q).mp hlyap x
    simpa only [x, hresolvent_eq] using h1
  have hexpand :
      Q (μ • Rμ y - y) (Rμ y) + Q (Rμ y) (μ • Rμ y - y) =
        (2 * μ) * Q (Rμ y) (Rμ y) - (Q y (Rμ y) + Q (Rμ y) y) := by
    rw [map_sub, sub_apply, map_smul, smul_apply, map_sub, map_smul]
    simp only [smul_eq_mul]
    ring
  rw [hexpand] at hlyap_x
  have hdiag_nonneg : 0 ≤ (2 * μ) * Q (Rμ y) (Rμ y) :=
    mul_nonneg (by linarith) ((isPositiveOp_real_iff Q).mp hpos (Rμ y))
  have h1 : Q y (Rμ y) ≤ ‖Q‖ * ‖y‖ * ‖Rμ y‖ :=
    (le_abs_self _).trans (norm_conjugateDualOp_apply_le Q y (Rμ y))
  have h2 : Q (Rμ y) y ≤ ‖Q‖ * ‖Rμ y‖ * ‖y‖ :=
    (le_abs_self _).trans (norm_conjugateDualOp_apply_le Q (Rμ y) y)
  have hsq : ‖Rμ y‖ ^ 2 ≤ (2 * ‖Q‖ * ‖y‖) * ‖Rμ y‖ := by
    linarith
  by_cases hRμy : ‖Rμ y‖ = 0
  · rw [hRμy]
    positivity
  · have hpos_norm : 0 < ‖Rμ y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hRμy)
    nlinarith

end RealResolventBounds

end Papers.arxiv_2104_01424

end
