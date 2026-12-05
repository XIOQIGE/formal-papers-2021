module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Harrington, Mark A. Lewis, P. van
   den Driessche, "A framework for studying transients in marine metapopulations",
   arXiv:2103.09747 (v1), https://arxiv.org/abs/2103.09747, DOI:
   https://doi.org/10.1137/21M140451X. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09747.AdvectiveSpectral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Transient Peak, Total Transient Duration, and Patch-Count Scaling in Advective Metapopulations

This module formalizes transient peak $x_{\max}$, total transient duration $t_{\mathrm{total}}$,
the pure-advection ($\epsilon = 0$) closed form, strict patch-count monotonicity, and
small-$\epsilon$ amplification bridges from Section 4 (Eq. (11), lines 514–554) of Peter D.
Harrington, Mark A. Lewis, and P. van den Driessche, *A Framework for Studying Transients in Marine
Metapopulations* (`arXiv:2103.09747v1`), verified under standard Lean axioms:

1. **Transient observables (`advectiveTotalPop`, `advectiveMaxPop`,
   `advectiveTotalTransientTime`)**: `l1Norm` identity, Hurwitz `BddAbove`, $1 < x_{\max}$, and
   $0 < t_{\mathrm{total}}$.
2. **Pure-advection ($\epsilon = 0$) closed form and $\ell_1$ envelope**: entrywise Erlang formula
   via ODE uniqueness, $\rho(t) = 1^T x(t)$, and $\rho_{\max} = x_{\max}$.
3. **Strict monotonicity in patch count ($\epsilon = 0$)**: strict increase of $1^T x(t)$ ($t > 0$),
   $x_{\max}$, and $t_{\mathrm{total}}$ for $1 \le n < m$.

-/

@[expose] public section

namespace Papers.arxiv_2103_09747

open Filter Matrix NormedSpace Set
open scoped Matrix Topology

/-- Filter convergence commutes with finite sums of real-valued functions. -/
theorem tendsto_finset_sum_advective {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma pi_single_one_nonneg_fin {n : ℕ} (j k : Fin n) :
    0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
  by_cases hkj : k = j <;> simp [hkj]

/-- Positivity of the first-mode Fourier-sine argument $\sin((k+1)\pi/(n+1))$ for $k < n$. -/
theorem sin_advective_mode_pos {n k : ℕ} (hk : k < n) :
    0 < Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ (by positivity)).mpr ?_)
  have : ((k + 1 : ℕ) : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hk
  nlinarith [Real.pi_pos]

/-! ### 1. Transient observables $1^T x(t)$, $x_{\max}$, $t_{\mathrm{total}}$, and well-posedness -/

section TransientObservables

/-- Total metapopulation size $1^T x(t) = \sum_{i=1}^n x_i(t)$ under `advectiveMatrix n b d b₂ ε`
starting from upstream patch `0` ($x(0) = e_1$, lines 512–521). -/
noncomputable def advectiveTotalPop (n : ℕ) [NeZero n] (b d b₂ ε t : ℝ) : ℝ :=
  ∑ i : Fin n, metapopSolution (advectiveMatrix n b d b₂ ε) (Pi.single 0 1) t i

/-- Definitional expansion of `advectiveTotalPop`. -/
theorem advectiveTotalPop_def (n : ℕ) [NeZero n] (b d b₂ ε t : ℝ) :
    advectiveTotalPop n b d b₂ ε t =
      ∑ i : Fin n, metapopSolution (advectiveMatrix n b d b₂ ε) (Pi.single 0 1) t i := rfl

/-- Peak total population $x_{\max} = \sup_{t \ge 0} 1^T x(t)$ over forward times (line 521). -/
noncomputable def advectiveMaxPop (n : ℕ) [NeZero n] (b d b₂ ε : ℝ) : ℝ :=
  sSup (advectiveTotalPop n b d b₂ ε '' Set.Ici 0)

/-- Definitional expansion of `advectiveMaxPop`. -/
theorem advectiveMaxPop_def (n : ℕ) [NeZero n] (b d b₂ ε : ℝ) :
    advectiveMaxPop n b d b₂ ε = sSup (advectiveTotalPop n b d b₂ ε '' Set.Ici 0) := rfl

/-- Total transient time $t_{\mathrm{total}} = \inf\{t > 0 : 1^T x(t) \le 1\}$ (line 526). -/
noncomputable def advectiveTotalTransientTime (n : ℕ) [NeZero n] (b d b₂ ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ advectiveTotalPop n b d b₂ ε t ≤ 1}

/-- Definitional expansion of `advectiveTotalTransientTime`. -/
theorem advectiveTotalTransientTime_def (n : ℕ) [NeZero n] (b d b₂ ε : ℝ) :
    advectiveTotalTransientTime n b d b₂ ε =
      sInf {t : ℝ | 0 < t ∧ advectiveTotalPop n b d b₂ ε t ≤ 1} := rfl

/-- `advectiveTotalPop` equals the column-`0` sum of $\exp(t A)$. -/
theorem advectiveTotalPop_eq_colSum_zero (n : ℕ) [NeZero n] (b d b₂ ε t : ℝ) :
    advectiveTotalPop n b d b₂ ε t =
      ∑ i : Fin n, NormedSpace.exp (t • advectiveMatrix n b d b₂ ε) i 0 :=
  Finset.sum_congr rfl fun i _ ↦ by rw [metapopSolution_def, Matrix.mulVec_single_one]; rfl

/-- At $t = 0$, the total population equals `1`. -/
@[simp, grind =]
theorem advectiveTotalPop_zero (n : ℕ) [NeZero n] (b d b₂ ε : ℝ) :
    advectiveTotalPop n b d b₂ ε 0 = 1 := by
  rw [advectiveTotalPop_def, metapopSolution_zero, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin n)) h0

/-- On forward times $t \ge 0$ with $b_2, \epsilon \ge 0$, `advectiveTotalPop` coincides with
`l1Norm (metapopSolution (advectiveMatrix n b d b₂ ε) (Pi.single 0 1) t)`. -/
theorem advectiveTotalPop_eq_l1Norm (n : ℕ) [NeZero n] (b d : ℝ) {b₂ ε t : ℝ}
    (hb₂ : 0 ≤ b₂) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    advectiveTotalPop n b d b₂ ε t =
      l1Norm (metapopSolution (advectiveMatrix n b d b₂ ε) (Pi.single 0 1) t) :=
  (l1Norm_of_nonneg (metapopSolution_nonneg_of_isMetzler
    (isMetzler_advectiveMatrix n b d hb₂ hε) ht (pi_single_one_nonneg_fin 0))).symm

/-- On forward times, `advectiveTotalPop` is bounded above by `l1AmplificationEnvelope`. -/
theorem advectiveTotalPop_le_l1AmplificationEnvelope (n : ℕ) [NeZero n] (b d : ℝ)
    {b₂ ε t : ℝ} (hb₂ : 0 ≤ b₂) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    advectiveTotalPop n b d b₂ ε t ≤ l1AmplificationEnvelope (advectiveMatrix n b d b₂ ε) t := by
  have : Nonempty (Fin n) := ⟨0⟩
  rw [advectiveTotalPop_eq_colSum_zero,
    l1AmplificationEnvelope_eq_sup_colSum (isMetzler_advectiveMatrix n b d hb₂ hε) ht]
  exact Finset.le_sup' (fun j : Fin n ↦ ∑ i : Fin n,
    NormedSpace.exp (t • advectiveMatrix n b d b₂ ε) i j) (Finset.mem_univ (0 : Fin n))

private lemma hasDerivAt_advectiveTotalPop (n : ℕ) [NeZero n] (b d b₂ ε t : ℝ) :
    HasDerivAt (advectiveTotalPop n b d b₂ ε)
      (∑ i : Fin n, (advectiveMatrix n b d b₂ ε *ᵥ
        metapopSolution (advectiveMatrix n b d b₂ ε) (Pi.single 0 1) t) i) t :=
  HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    hasDerivAt_metapopSolution_apply (advectiveMatrix n b d b₂ ε) (Pi.single 0 1) t i

/-- Continuity of `advectiveTotalPop` in time `t`. -/
theorem continuous_advectiveTotalPop (n : ℕ) [NeZero n] (b d b₂ ε : ℝ) :
    Continuous (advectiveTotalPop n b d b₂ ε) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_advectiveTotalPop n b d b₂ ε t).continuousAt

/-- For `2 ≤ n`, the initial derivative of `advectiveTotalPop` at $t = 0$ equals $b - d + b_2$. -/
theorem hasDerivAt_advectiveTotalPop_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) (b d b₂ ε : ℝ) :
    HasDerivAt (advectiveTotalPop n b d b₂ ε) (b - d + b₂) 0 := by
  refine (hasDerivAt_advectiveTotalPop n b d b₂ ε 0).congr_deriv ?_
  rw [metapopSolution_zero, sum_mulVec_eq_sum_patchInitialGrowthRate_mul,
    Finset.sum_eq_single (0 : Fin n)]
  · have h0 : (0 : Fin n) = ⟨0, by omega⟩ := Fin.ext (Fin.val_zero n)
    rw [Pi.single_eq_same, mul_one, h0, patchInitialGrowthRate_advectiveMatrix_first hn]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin n)) h0

/-- Under Hurwitz stability, `advectiveTotalPop` decays to `0` as $t \to +\infty$. -/
theorem tendsto_advectiveTotalPop_atTop_zero {n : ℕ} [NeZero n] {b d b₂ ε : ℝ}
    (hstab : (advectiveMatrix n b d b₂ ε).IsHurwitzStable) :
    Tendsto (advectiveTotalPop n b d b₂ ε) atTop (𝓝 0) := by
  have hvec := hstab.tendsto_atTop_zero
    (hasDerivAt_metapopSolution (advectiveMatrix n b d b₂ ε) (Pi.single 0 1))
  change Tendsto (fun t ↦ ∑ i : Fin n,
    metapopSolution (advectiveMatrix n b d b₂ ε) (Pi.single 0 1) t i) atTop (𝓝 0)
  simpa using tendsto_finset_sum_advective Finset.univ fun i _ ↦ tendsto_pi_nhds.mp hvec i

private lemma exists_max_advectiveTotalPop_Ici {n : ℕ} [NeZero n] {b d b₂ ε : ℝ}
    (hstab : (advectiveMatrix n b d b₂ ε).IsHurwitzStable) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ s : ℝ, 0 ≤ s →
      advectiveTotalPop n b d b₂ ε s ≤ advectiveTotalPop n b d b₂ ε t := by
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp <|
    (tendsto_advectiveTotalPop_atTop_zero hstab).eventually (Iio_mem_nhds zero_lt_one)
  let T : ℝ := max 0 T₀
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, le_max_left 0 T₀⟩
  obtain ⟨t, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0T⟩
    (continuous_advectiveTotalPop n b d b₂ ε).continuousOn
  have h1_le : 1 ≤ advectiveTotalPop n b d b₂ ε t := by
    simpa only [advectiveTotalPop_zero] using isMaxOn_iff.mp ht_max 0 h0T
  refine ⟨t, ht_mem.1, fun s hs ↦ ?_⟩
  by_cases hsT : s ≤ T
  · exact isMaxOn_iff.mp ht_max s ⟨hs, hsT⟩
  · exact (hT₀ s ((le_max_right 0 T₀).trans (not_le.mp hsT).le)).le.trans h1_le

/-- Under Hurwitz stability, `advectiveTotalPop '' Set.Ici 0` is bounded above. -/
theorem bddAbove_advectiveTotalPop_image_Ici {n : ℕ} [NeZero n] {b d b₂ ε : ℝ}
    (hstab : (advectiveMatrix n b d b₂ ε).IsHurwitzStable) :
    BddAbove (advectiveTotalPop n b d b₂ ε '' Set.Ici 0) := by
  obtain ⟨t, _, ht⟩ := exists_max_advectiveTotalPop_Ici hstab
  refine ⟨advectiveTotalPop n b d b₂ ε t, ?_⟩
  rintro _ ⟨s, hs, rfl⟩; exact ht s hs

/-- Under Hurwitz stability, `advectiveMaxPop` is attained at some forward time $t^* \ge 0$. -/
theorem exists_advectiveTotalPop_eq_advectiveMaxPop {n : ℕ} [NeZero n] {b d b₂ ε : ℝ}
    (hstab : (advectiveMatrix n b d b₂ ε).IsHurwitzStable) :
    ∃ t : ℝ, 0 ≤ t ∧ advectiveTotalPop n b d b₂ ε t = advectiveMaxPop n b d b₂ ε := by
  obtain ⟨t, ht0, ht⟩ := exists_max_advectiveTotalPop_Ici hstab
  refine ⟨t, ht0, le_antisymm
    (le_csSup (bddAbove_advectiveTotalPop_image_Ici hstab) ⟨t, ht0, rfl⟩)
    (csSup_le ⟨1, 0, le_rfl, advectiveTotalPop_zero n b d b₂ ε⟩ ?_)⟩
  rintro _ ⟨s, hs, rfl⟩; exact ht s hs

private lemma exists_pos_forall_one_lt_advectiveTotalPop {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (b d b₂ ε : ℝ) (hfirst : 0 < b - d + b₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, 1 < advectiveTotalPop n b d b₂ ε t := by
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (advectiveTotalPop n b d b₂ ε t - 1))
      (𝓝[>] 0) (𝓝 (b - d + b₂)) := by
    simpa only [zero_add, advectiveTotalPop_zero] using
      (hasDerivAt_advectiveTotalPop_zero hn b d b₂ ε).tendsto_slope_zero_right
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hlim.eventually (Ioi_mem_nhds hfirst))
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have hpos : 0 < t⁻¹ * (advectiveTotalPop n b d b₂ ε t - 1) := by
    simpa using hδ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2,
      ht.1⟩
  have hmul := mul_pos ht.1 hpos
  rw [mul_inv_cancel_left₀ ht.1.ne'] at hmul; linarith

/-- For `2 ≤ n` in the upstream-growing (`0 < b - d + b₂`) Hurwitz-stable regime,
`1 < advectiveMaxPop`. -/
theorem one_lt_advectiveMaxPop {n : ℕ} [NeZero n] (hn : 2 ≤ n) {b d b₂ ε : ℝ}
    (hfirst : 0 < b - d + b₂) (hstab : (advectiveMatrix n b d b₂ ε).IsHurwitzStable) :
    1 < advectiveMaxPop n b d b₂ ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_one_lt_advectiveTotalPop hn b d b₂ ε hfirst
  exact (hδ (δ / 2) ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩).trans_le
    (le_csSup (bddAbove_advectiveTotalPop_image_Ici hstab) ⟨δ / 2, (half_pos hδ_pos).le, rfl⟩)

/-- Under Hurwitz stability, `{t : ℝ | 0 < t ∧ advectiveTotalPop n b d b₂ ε t ≤ 1}` is nonempty. -/
theorem nonempty_advectiveTransientReturnSet {n : ℕ} [NeZero n] {b d b₂ ε : ℝ}
    (hstab : (advectiveMatrix n b d b₂ ε).IsHurwitzStable) :
    {t : ℝ | 0 < t ∧ advectiveTotalPop n b d b₂ ε t ≤ 1}.Nonempty := by
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp <|
    (tendsto_advectiveTotalPop_atTop_zero hstab).eventually (Iio_mem_nhds zero_lt_one)
  exact ⟨max 1 T₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 T₀),
    (hT₀ (max 1 T₀) (le_max_right 1 T₀)).le⟩

/-- The transient return set `{t : ℝ | 0 < t ∧ advectiveTotalPop n b d b₂ ε t ≤ 1}` is bounded
below by `0`. -/
theorem bddBelow_advectiveTransientReturnSet (n : ℕ) [NeZero n] (b d b₂ ε : ℝ) :
    BddBelow {t : ℝ | 0 < t ∧ advectiveTotalPop n b d b₂ ε t ≤ 1} := ⟨0, fun _ ht ↦ ht.1.le⟩

/-- For `2 ≤ n`, `0 < b - d + b₂`, and Hurwitz stability, `0 < advectiveTotalTransientTime`. -/
theorem advectiveTotalTransientTime_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) {b d b₂ ε : ℝ}
    (hfirst : 0 < b - d + b₂) (hstab : (advectiveMatrix n b d b₂ ε).IsHurwitzStable) :
    0 < advectiveTotalTransientTime n b d b₂ ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_one_lt_advectiveTotalPop hn b d b₂ ε hfirst
  refine hδ_pos.trans_le (le_csInf (nonempty_advectiveTransientReturnSet hstab) fun t ht ↦ ?_)
  by_contra hlt; exact (not_lt_of_ge ht.2) (hδ t ⟨ht.1, not_le.mp hlt⟩)

private lemma advectiveTotalPop_advectiveTotalTransientTime_le_one {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {b d b₂ ε : ℝ} (hfirst : 0 < b - d + b₂)
    (hstab : (advectiveMatrix n b d b₂ ε).IsHurwitzStable) :
    advectiveTotalPop n b d b₂ ε (advectiveTotalTransientTime n b d b₂ ε) ≤ 1 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_one_lt_advectiveTotalPop hn b d b₂ ε hfirst
  let S : Set ℝ := {t : ℝ | 0 < t ∧ advectiveTotalPop n b d b₂ ε t ≤ 1}
  have hS_eq : S = Set.Ici δ ∩ (advectiveTotalPop n b d b₂ ε ⁻¹' Set.Iic 1) := by
    ext t; refine ⟨fun ht ↦ ⟨?_, ht.2⟩, fun ⟨hge, hle⟩ ↦ ⟨hδ_pos.trans_le hge, hle⟩⟩
    by_contra hlt; exact (not_lt_of_ge ht.2) (hδ t ⟨ht.1, not_le.mp hlt⟩)
  have hclosed : IsClosed S := hS_eq ▸ isClosed_Ici.inter
    (isClosed_Iic.preimage (continuous_advectiveTotalPop n b d b₂ ε))
  exact (hclosed.csInf_mem (nonempty_advectiveTransientReturnSet hstab)
    (bddBelow_advectiveTransientReturnSet n b d b₂ ε)).2

end TransientObservables

/-! ### 2. Pure-advection ($\epsilon = 0$) closed form via ODE uniqueness -/

section PureAdvectionClosedForm

private noncomputable def pureAdvectionExpModel (n : ℕ) (b d b₂ t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j.1 ≤ i.1 then
      Real.exp ((b - d) * t) * (b₂ * t) ^ (i.1 - j.1) / ((i.1 - j.1).factorial : ℝ)
    else 0

private lemma pureAdvectionExpModel_zero (n : ℕ) (b d b₂ : ℝ) :
    pureAdvectionExpModel n b d b₂ 0 = 1 := by
  ext i j; simp only [pureAdvectionExpModel, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.one_apply_ne hij]
    by_cases hle : j.1 ≤ i.1
    · simp only [hle, ↓reduceIte, mul_zero,
        zero_pow (show i.1 - j.1 ≠ 0 by have := Fin.val_ne_of_ne hij; omega), zero_div]
    · simp only [hle, ↓reduceIte]

private lemma advectiveMatrix_zero_mul_apply (n : ℕ) (b d b₂ : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (advectiveMatrix n b d b₂ 0 * M) i j =
      (b - d) * M i j + if hi : 0 < i.1 then b₂ * M ⟨i.1 - 1, by omega⟩ j else 0 := by
  rw [Matrix.mul_apply]
  have hsplit : ∀ k : Fin n, advectiveMatrix n b d b₂ 0 i k * M k j =
      (if k = i then (b - d) * M k j else 0) +
        (if k.1 + 1 = i.1 then b₂ * M k j else 0) := fun k ↦ by
    rw [advectiveMatrix_apply]
    by_cases hki : i = k
    · subst hki; simp
    · by_cases hlo : k.1 + 1 = i.1
      · simp [hki, Ne.symm hki, hlo]
      · by_cases hup : i.1 + 1 = k.1 <;> simp [hki, Ne.symm hki, hlo, hup]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsub : (∑ k : Fin n, if k.1 + 1 = i.1 then b₂ * M k j else 0) =
      if hi : 0 < i.1 then b₂ * M ⟨i.1 - 1, by omega⟩ j else 0 := by
    by_cases hi : 0 < i.1
    · let k₀ : Fin n := ⟨i.1 - 1, by omega⟩
      have hpt : ∀ k : Fin n, (if k.1 + 1 = i.1 then b₂ * M k j else 0) =
          if k = k₀ then b₂ * M k₀ j else 0 := fun k ↦ by
        by_cases hk : k = k₀
        · subst hk; simp [k₀, Nat.sub_add_cancel hi]
        · simp [hk, show k.1 + 1 ≠ i.1 from fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))]
      simp_rw [hpt]; simp [hi, k₀]
    · simp only [hi, ↓reduceDIte]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.1 + 1 ≠ i.1 by omega]
  simp [hsub]

private lemma hasDerivAt_pureAdvectionExpModel_apply (n : ℕ) (b d b₂ t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ pureAdvectionExpModel n b d b₂ s i j)
      ((advectiveMatrix n b d b₂ 0 * pureAdvectionExpModel n b d b₂ t) i j) t := by
  rw [advectiveMatrix_zero_mul_apply]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((b - d) * s))
      ((b - d) * Real.exp ((b - d) * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (b - d)).exp
  by_cases hle : j.1 ≤ i.1
  · rcases eq_or_lt_of_le hle with heq | hlt
    · have hfun : (fun s : ℝ ↦ pureAdvectionExpModel n b d b₂ s i j) =
          fun s : ℝ ↦ Real.exp ((b - d) * s) := funext fun s ↦ by
        simp only [pureAdvectionExpModel, Matrix.of_apply, heq, le_refl, ↓reduceIte, Nat.sub_self,
          pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [hfun]; refine hexp.congr_deriv ?_
      simp only [pureAdvectionExpModel, Matrix.of_apply, heq, le_refl, ↓reduceIte, Nat.sub_self,
        pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      by_cases hi : 0 < i.1
      · simp only [hi, ↓reduceDIte, show ¬ i.1 ≤ i.1 - 1 by omega, ↓reduceIte, mul_zero, add_zero]
      · simp only [hi, ↓reduceDIte, add_zero]
    · set p : ℕ := i.1 - j.1 - 1
      have hm : i.1 - j.1 = p + 1 := by omega
      have hi : 0 < i.1 := by omega
      have hfun : (fun s : ℝ ↦ pureAdvectionExpModel n b d b₂ s i j) = fun s ↦
          Real.exp ((b - d) * s) * ((b₂ * s) ^ (p + 1) * (((p + 1).factorial : ℝ)⁻¹)) :=
        funext fun s ↦ by simp only [pureAdvectionExpModel, Matrix.of_apply, hle, ↓reduceIte, hm,
          div_eq_mul_inv, mul_assoc]
      rw [hfun]
      have hpow : HasDerivAt (fun s : ℝ ↦ (b₂ * s) ^ (p + 1))
          ((((p + 1 : ℕ) : ℝ) * (b₂ * t) ^ p) * b₂) t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul b₂).fun_pow (p + 1)
      refine (hexp.mul (hpow.mul_const (((p + 1).factorial : ℝ)⁻¹))).congr_deriv ?_
      have hfac : ((p + 1 : ℕ) : ℝ) * (((p + 1).factorial : ℝ)⁻¹) = (p.factorial : ℝ)⁻¹ := by
        have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp1, one_mul]
      simp only [pureAdvectionExpModel, Matrix.of_apply, hle, ↓reduceIte, hi, ↓reduceDIte,
        show j.1 ≤ i.1 - 1 by omega, hm, show i.1 - 1 - j.1 = p by omega, div_eq_mul_inv]
      linear_combination Real.exp ((b - d) * t) * (b₂ * t) ^ p * b₂ * hfac
  · have hfun : (fun s : ℝ ↦ pureAdvectionExpModel n b d b₂ s i j) = fun _ ↦ 0 :=
      funext fun s ↦ by simp only [pureAdvectionExpModel, Matrix.of_apply, hle, ↓reduceIte]
    rw [hfun]; refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
    simp only [pureAdvectionExpModel, Matrix.of_apply, hle, ↓reduceIte, mul_zero, zero_add]
    by_cases hi : 0 < i.1
    · simp only [hi, ↓reduceDIte, show ¬ j.1 ≤ i.1 - 1 by omega, ↓reduceIte, mul_zero]
    · simp only [hi, ↓reduceDIte]

/-- **Exact pure-advection matrix exponential ($\epsilon = 0$)**: for every `i, j : Fin n`,
`(exp (t • advectiveMatrix n b d b₂ 0)) i j` equals
`e^{(b-d)t} (b₂ t)^{i - j} / (i - j)!` when `j ≤ i` and `0` when `i < j`. -/
theorem exp_smul_advectiveMatrix_zero_apply (n : ℕ) (b d b₂ t : ℝ) (i j : Fin n) :
    NormedSpace.exp (t • advectiveMatrix n b d b₂ 0) i j =
      if j.1 ≤ i.1 then
        Real.exp ((b - d) * t) * (b₂ * t) ^ (i.1 - j.1) / ((i.1 - j.1).factorial : ℝ)
      else 0 := by
  let A₀ := advectiveMatrix n b d b₂ 0
  suffices hmat : NormedSpace.exp (t • A₀) = pureAdvectionExpModel n b d b₂ t by
    simpa only [pureAdvectionExpModel, Matrix.of_apply] using congrFun (congrFun hmat i) j
  let F : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s ↦ NormedSpace.exp (s • (-A₀)) * pureAdvectionExpModel n b d b₂ s
  have hdF : ∀ (a c : Fin n) (s : ℝ), HasDerivAt (fun u ↦ F u a c) 0 s := fun a c s ↦ by
    change HasDerivAt (fun u ↦
      ∑ k : Fin n, NormedSpace.exp (u • (-A₀)) a k * pureAdvectionExpModel n b d b₂ u k c) 0 s
    refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (Matrix.hasDerivAt_exp_smul_const_apply (-A₀) s a k).mul
        (hasDerivAt_pureAdvectionExpModel_apply n b d b₂ s k c)).congr_deriv ?_
    have hassoc : (∑ k : Fin n, (NormedSpace.exp (s • (-A₀)) * (-A₀)) a k *
        pureAdvectionExpModel n b d b₂ s k c) = ∑ k : Fin n, NormedSpace.exp (s • (-A₀)) a k *
          (-((A₀ * pureAdvectionExpModel n b d b₂ s) k c)) := by
      change ((NormedSpace.exp (s • (-A₀)) * (-A₀)) * pureAdvectionExpModel n b d b₂ s) a c =
        (NormedSpace.exp (s • (-A₀)) * (-(A₀ * pureAdvectionExpModel n b d b₂ s))) a c
      rw [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
    rw [Finset.sum_add_distrib, hassoc, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun _ _ ↦ by ring
  have hF_const : F t = F 0 := Matrix.ext fun a c ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hdF a c s).differentiableAt)
      (fun s ↦ (hdF a c s).deriv) t 0
  have hFt : NormedSpace.exp (-(t • A₀)) * pureAdvectionExpModel n b d b₂ t = 1 := by
    simpa only [F, smul_neg, zero_smul, neg_zero, NormedSpace.exp_zero, pureAdvectionExpModel_zero,
      Matrix.one_mul] using hF_const
  rw [← Matrix.mul_one (NormedSpace.exp (t • A₀)), ← hFt, Matrix.exp_mul_exp_neg_mul]

/-- Closed-form column-`j` sum of `exp (t • advectiveMatrix n b d b₂ 0)`. -/
theorem colSum_exp_smul_advectiveMatrix_zero (n : ℕ) (b d b₂ t : ℝ) (j : Fin n) :
    (∑ i : Fin n, NormedSpace.exp (t • advectiveMatrix n b d b₂ 0) i j) =
      Real.exp ((b - d) * t) * ∑ m ∈ Finset.range (n - j.1), (b₂ * t) ^ m / (m.factorial : ℝ) := by
  simp_rw [exp_smul_advectiveMatrix_zero_apply]; rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij' (fun i _ ↦ i.1 - j.1)
    (fun m hm ↦ ⟨j.1 + m, by rw [Finset.mem_range] at hm; omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; omega
  · intro m _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.le_add_right _ m
  · intro i hi; rw [Finset.mem_filter] at hi; exact Fin.ext (by dsimp; omega)
  · intro m _; dsimp; omega
  · intro i _; ring

/-- **Pure-advection total population formula ($\epsilon = 0$)**: for `[NeZero n]`,
$1^T x(t) = e^{(b-d)t} \sum_{m=0}^{n-1} \frac{(b_2 t)^m}{m!}$. -/
theorem advectiveTotalPop_zero_eps (n : ℕ) [NeZero n] (b d b₂ t : ℝ) :
    advectiveTotalPop n b d b₂ 0 t =
      Real.exp ((b - d) * t) * ∑ m ∈ Finset.range n, (b₂ * t) ^ m / (m.factorial : ℝ) := by
  rw [advectiveTotalPop_eq_colSum_zero, colSum_exp_smul_advectiveMatrix_zero]; simp

/-- Pure-advection excess of column `0` over column `j ≠ 0` exceeds the `(n - 1)`-th Erlang term. -/
theorem pureAdvection_colSum_zero_sub_colSum_ge (n : ℕ) [NeZero n] (b d : ℝ) {b₂ t : ℝ}
    (hb₂ : 0 ≤ b₂) (ht : 0 ≤ t) {j : Fin n} (hj : j ≠ 0) :
    Real.exp ((b - d) * t) * ((b₂ * t) ^ (n - 1) / ((n - 1).factorial : ℝ)) ≤
      advectiveTotalPop n b d b₂ 0 t -
        ∑ i : Fin n, NormedSpace.exp (t • advectiveMatrix n b d b₂ 0) i j := by
  have hj_pos : 0 < j.1 := Fin.pos_iff_ne_zero.mpr hj
  have hn_pos : 0 < n := NeZero.pos n
  rw [advectiveTotalPop_zero_eps, colSum_exp_smul_advectiveMatrix_zero, ← mul_sub,
    ← Finset.sum_sdiff_eq_sub (Finset.range_mono (Nat.sub_le n j.1))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact Finset.single_le_sum (fun m _ ↦ div_nonneg (pow_nonneg (mul_nonneg hb₂ ht) m)
    (Nat.cast_nonneg _)) (by rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]; omega)

/-- **Pure-advection amplification envelope ($\epsilon = 0$)**: for `[NeZero n]`, `0 ≤ b₂`, and
`0 ≤ t`, column `0` achieves `l1AmplificationEnvelope (advectiveMatrix n b d b₂ 0) t`. -/
theorem l1AmplificationEnvelope_advectiveMatrix_zero (n : ℕ) [NeZero n] (b d : ℝ) {b₂ t : ℝ}
    (hb₂ : 0 ≤ b₂) (ht : 0 ≤ t) :
    l1AmplificationEnvelope (advectiveMatrix n b d b₂ 0) t = advectiveTotalPop n b d b₂ 0 t ∧
      advectiveTotalPop n b d b₂ 0 t =
        Real.exp ((b - d) * t) * ∑ m ∈ Finset.range n, (b₂ * t) ^ m / (m.factorial : ℝ) := by
  refine ⟨le_antisymm ?_ (advectiveTotalPop_le_l1AmplificationEnvelope n b d hb₂ le_rfl ht),
    advectiveTotalPop_zero_eps n b d b₂ t⟩
  have : Nonempty (Fin n) := ⟨0⟩
  rw [l1AmplificationEnvelope_eq_sup_colSum (isMetzler_advectiveMatrix n b d hb₂ le_rfl) ht]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  by_cases hj : j = 0
  · subst hj; rw [advectiveTotalPop_eq_colSum_zero]
  · linarith [pureAdvection_colSum_zero_sub_colSum_ge n b d hb₂ ht hj, mul_nonneg (Real.exp_pos
      ((b - d) * t)).le (div_nonneg (pow_nonneg (mul_nonneg hb₂ ht) (n - 1))
        (Nat.cast_nonneg (n - 1).factorial))]

/-- **Pure-advection maximum amplification ($\epsilon = 0$)**: for `[NeZero n]` and `0 ≤ b₂`,
`l1MaxAmplification (advectiveMatrix n b d b₂ 0) = advectiveMaxPop n b d b₂ 0`. -/
theorem l1MaxAmplification_advectiveMatrix_zero (n : ℕ) [NeZero n] (b d : ℝ) {b₂ : ℝ}
    (hb₂ : 0 ≤ b₂) :
    l1MaxAmplification (advectiveMatrix n b d b₂ 0) = advectiveMaxPop n b d b₂ 0 := by
  rw [l1MaxAmplification_def, advectiveMaxPop_def]
  exact congrArg sSup (Set.image_congr fun t ht ↦
    (l1AmplificationEnvelope_advectiveMatrix_zero n b d hb₂ ht).1)

end PureAdvectionClosedForm

/-! ### 3. Strict monotonicity in patch number at $\epsilon = 0$ -/

section PatchCountMonotonicity

/-- Pure-advection matrix `advectiveMatrix n b d b₂ 0` is Hurwitz-stable whenever `b - d < 0`. -/
theorem isHurwitzStable_advectiveMatrix_zero_eps (n : ℕ) [NeZero n] {b d b₂ : ℝ}
    (hb₂ : 0 ≤ b₂) (hbd : b - d < 0) :
    (advectiveMatrix n b d b₂ 0).IsHurwitzStable := by
  rw [isHurwitzStable_advectiveMatrix_of_nonneg_iff (NeZero.pos n) b d hb₂ le_rfl]
  simpa using hbd

/-- **Strict patch-count monotonicity of total population ($\epsilon = 0$)**: for `n < m`
(`[NeZero n]`, `[NeZero m]`), `0 < b₂`, and `0 < t`,
`advectiveTotalPop n b d b₂ 0 t < advectiveTotalPop m b d b₂ 0 t`. -/
theorem advectiveTotalPop_zero_eps_strictMono {n m : ℕ} [NeZero n] [NeZero m] (hnm : n < m)
    (b d : ℝ) {b₂ t : ℝ} (hb₂ : 0 < b₂) (ht : 0 < t) :
    advectiveTotalPop n b d b₂ 0 t < advectiveTotalPop m b d b₂ 0 t := by
  rw [advectiveTotalPop_zero_eps, advectiveTotalPop_zero_eps]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  rw [← Finset.sum_sdiff (Finset.range_mono hnm.le)]
  have hpos : 0 < ∑ k ∈ Finset.range m \ Finset.range n, (b₂ * t) ^ k / (k.factorial : ℝ) :=
    (div_pos (pow_pos (mul_pos hb₂ ht) n) (Nat.cast_pos.mpr (Nat.factorial_pos n))).trans_le
      (Finset.single_le_sum (fun k _ ↦ div_nonneg (pow_nonneg (mul_pos hb₂ ht).le k)
        (Nat.cast_nonneg _)) (by rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]; omega))
  linarith

/-- **Strict patch-count monotonicity of peak population $x_{\max}$ ($\epsilon = 0$)**: for
`n < m` (`[NeZero n]`, `[NeZero m]`), `0 < b₂`, `b - d < 0`, and `0 < b - d + b₂`,
`advectiveMaxPop n b d b₂ 0 < advectiveMaxPop m b d b₂ 0`. -/
theorem advectiveMaxPop_zero_eps_strictMono {n m : ℕ} [NeZero n] [NeZero m] (hnm : n < m)
    {b d b₂ : ℝ} (hb₂ : 0 < b₂) (hbd : b - d < 0) (hfirst : 0 < b - d + b₂) :
    advectiveMaxPop n b d b₂ 0 < advectiveMaxPop m b d b₂ 0 := by
  have hm_stab := isHurwitzStable_advectiveMatrix_zero_eps m hb₂.le hbd
  have hm2 : 2 ≤ m := by have := NeZero.pos n; omega
  rcases Nat.eq_or_lt_of_le (NeZero.pos n) with hn1 | hn2
  · have hn_le : advectiveMaxPop n b d b₂ 0 ≤ 1 := by
      rw [advectiveMaxPop_def]
      refine csSup_le ⟨1, 0, le_rfl, advectiveTotalPop_zero n b d b₂ 0⟩ fun _ ⟨t, ht, hr⟩ ↦ ?_
      rw [← hr, advectiveTotalPop_zero_eps, ← hn1]
      simpa using Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hbd.le ht)
    exact hn_le.trans_lt (one_lt_advectiveMaxPop hm2 hfirst hm_stab)
  · have hn_stab := isHurwitzStable_advectiveMatrix_zero_eps n hb₂.le hbd
    obtain ⟨t, ht0, ht_eq⟩ := exists_advectiveTotalPop_eq_advectiveMaxPop hn_stab
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht0 with rfl | hpos
      · have hgt : 1 < advectiveMaxPop n b d b₂ 0 := one_lt_advectiveMaxPop hn2 hfirst hn_stab
        rw [← ht_eq, advectiveTotalPop_zero] at hgt
        exact (lt_irrefl _ hgt).elim
      · exact hpos
    exact ht_eq.symm.trans_lt ((advectiveTotalPop_zero_eps_strictMono hnm b d hb₂ ht_pos).trans_le
      (le_csSup (bddAbove_advectiveTotalPop_image_Ici hm_stab) ⟨t, ht0, rfl⟩))

/-- **Strict patch-count monotonicity of total transient duration $t_{\mathrm{total}}$
($\epsilon = 0$, lines 528–554)**: for `n < m` (`[NeZero n]`, `[NeZero m]`), `0 < b₂`,
`b - d < 0`, and `0 < b - d + b₂`,
`advectiveTotalTransientTime n b d b₂ 0 < advectiveTotalTransientTime m b d b₂ 0`. -/
theorem advectiveTotalTransientTime_zero_eps_strictMono {n m : ℕ} [NeZero n] [NeZero m]
    (hnm : n < m) {b d b₂ : ℝ} (hb₂ : 0 < b₂) (hbd : b - d < 0) (hfirst : 0 < b - d + b₂) :
    advectiveTotalTransientTime n b d b₂ 0 < advectiveTotalTransientTime m b d b₂ 0 := by
  have hm_stab := isHurwitzStable_advectiveMatrix_zero_eps m hb₂.le hbd
  have hm2 : 2 ≤ m := by have := NeZero.pos n; omega
  have htm_pos : 0 < advectiveTotalTransientTime m b d b₂ 0 :=
    advectiveTotalTransientTime_pos hm2 hfirst hm_stab
  rcases Nat.eq_or_lt_of_le (NeZero.pos n) with hn1 | hn2
  · refine (le_of_forall_pos_le_add fun r hr ↦ ?_).trans_lt htm_pos
    rw [zero_add, advectiveTotalTransientTime_def]
    refine csInf_le (bddBelow_advectiveTransientReturnSet n b d b₂ 0) ⟨hr, ?_⟩
    rw [advectiveTotalPop_zero_eps, ← hn1]
    simpa using Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hbd.le hr.le)
  · set tm := advectiveTotalTransientTime m b d b₂ 0
    have hlt_one := (advectiveTotalPop_zero_eps_strictMono hnm b d hb₂ htm_pos).trans_le
      (advectiveTotalPop_advectiveTotalTransientTime_le_one hm2 hfirst hm_stab)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp <|
      ((continuous_advectiveTotalPop n b d b₂ 0).tendsto tm).eventually (Iio_mem_nhds hlt_one)
    let s : ℝ := tm - min (δ / 2) (tm / 2)
    have hmin_pos : 0 < min (δ / 2) (tm / 2) := lt_min (half_pos hδ_pos) (half_pos htm_pos)
    have hs_pos : 0 < s := by have := min_le_right (δ / 2) (tm / 2); dsimp [s]; linarith
    have hs_dist : dist s tm < δ := by
      have := min_le_left (δ / 2) (tm / 2)
      rw [Real.dist_eq, show s - tm = -(min (δ / 2) (tm / 2)) by dsimp [s]; ring, abs_neg,
        abs_of_pos hmin_pos]; linarith
    exact (csInf_le (bddBelow_advectiveTransientReturnSet n b d b₂ 0)
      ⟨hs_pos, (hδ hs_dist).le⟩).trans_lt (by dsimp [s]; linarith)

end PatchCountMonotonicity

end Papers.arxiv_2103_09747
