module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2110_11119.Basic
public import Papers.arxiv_2110_11119.LinearHeatFlow
public import Papers.arxiv_2110_11119.NonlinearHeatDynamics
public import Papers.arxiv_2110_11119.SturmLiouvilleBasis

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2110_11119.SturmLiouvilleEstimates
import Papers.arxiv_2110_11119.SturmLiouvilleGroundState

/-!
# Nonlinear Heat Koopman Observables, Modes, Thresholds, and Series Convergence

Formalization under standard Lean axioms of the spectral observables, Koopman modes, convergence
thresholds, and ordered and unconditional Koopman series for the nonlinear nonlocal heat flow:

1. **Observables `ψ_ν`** (`psiObservable`): continuity on `posH1Set` and `UnitMeanPosH1`, scale
   invariance (`psiObservable_smul`), and evaluation at `m = 0` (`psiObservable_m_zero`).
2. **Modes `b_ν(x)` and mean ratios `p_q`** (`eigenMeanRatio`, `nonlinearHeatMode`): uniform
   supremum bounds (`abs_nonlinearHeatMode_le`) and Bessel identity
   (`hasSum_inner_potentialL2_eigenfuncL2_sq`).
3. **Observable decay bounds**: `abs_psiObservable_le_of_q₀_ne_zero` and
   `abs_psiObservable_le_of_q₀_eq_zero` on `posH1Set`.
4. **Control function `h₂(t)`, thresholds `τ_𝒩`, `τ̃_𝒩`, and neighborhoods `Ω_𝒩`, `Ω̃_𝒩`**:
   `h2Fun`, `nhdOmegaN`, `tauN`, `tauTildeN`, and `nhdOmegaTildeN`.
5. **Ordered and unconditional Koopman series**: `hasSum_ordered_koopmanSeries`,
   `summable_sup_abs_koopmanTerm`, `hasSum_koopmanSeries_of_tauTildeN_lt`, and
   `hasSum_koopmanSeries_of_mem_nhdOmegaTildeN`.

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 4.2.7 `\label{sssSKN}` (`\label{cnsc0}`, `\label{vpKN2}`, `\label{vpKN3}`): Section 1.
* Section 4.2.8 `\label{sssKN}` (`\label{petitdevN}`, `\label{KDN}`, `\label{vicinN}`):
  Sections 2, 4, 5.
* Section 4.2.9 `\label{sssAKN}` (`\label{S(t)}`, `\label{tautilde}`, `\label{KN}`,
  `\label{Omegatilde}`): Sections 4, 5.
* Section 6.3 `\label{proof3}` and Section 6.4 `\label{proof4}` (`\label{bnu}`, `\label{psinu}`):
  Sections 2, 3, 5.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

/-! ### 1. Nonlinear Heat Koopman Observables `ψ_ν` -/

section Observables

/-- Nonlinear heat Koopman observable
$\psi_\nu(v) = \frac{c_{q_0}(v)}{c_0(v)} \prod_{i=1}^m \frac{c_{q_i}(v)}{c_0(v)}$ on $H^1(0, 1)$. -/
def psiObservable (V : ℝ → ℝ) (ν : KoopmanIndex) (v : H1UnitInterval) : ℝ :=
  (fourierCoeff V ν.q₀ v / fourierCoeff V 0 v) *
    ∏ i : Fin ν.m, (fourierCoeff V (ν.tail i : ℕ) v / fourierCoeff V 0 v)

@[simp, grind =]
theorem psiObservable_apply (V : ℝ → ℝ) (ν : KoopmanIndex) (v : H1UnitInterval) :
    psiObservable V ν v = (fourierCoeff V ν.q₀ v / fourierCoeff V 0 v) *
      ∏ i : Fin ν.m, (fourierCoeff V (ν.tail i : ℕ) v / fourierCoeff V 0 v) := by rw [psiObservable]

theorem psiObservable_def (V : ℝ → ℝ) (ν : KoopmanIndex) :
    psiObservable V ν = fun v ↦ (fourierCoeff V ν.q₀ v / fourierCoeff V 0 v) *
      ∏ i : Fin ν.m, (fourierCoeff V (ν.tail i : ℕ) v / fourierCoeff V 0 v) :=
  funext (psiObservable_apply V ν)

/-- Evaluation of `psiObservable` when `ν.m = 0`. -/
theorem psiObservable_m_zero (V : ℝ → ℝ) {ν : KoopmanIndex} (hm : ν.m = 0) (v : H1UnitInterval) :
    psiObservable V ν v = fourierCoeff V ν.q₀ v / fourierCoeff V 0 v := by
  rcases ν with ⟨q₀, m, tail⟩; dsimp only at hm; subst hm; simp [psiObservable_apply]

/-- Scale invariance `psiObservable V ν (c • v) = psiObservable V ν v` for `c ≠ 0`. -/
theorem psiObservable_smul (V : ℝ → ℝ) (ν : KoopmanIndex) {c : ℝ} (hc : c ≠ 0)
    (v : H1UnitInterval) : psiObservable V ν (c • v) = psiObservable V ν v := by
  simp only [psiObservable_apply, map_smul, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma continuousOn_finset_prod_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {S : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    exact ((funext fun x ↦ Finset.prod_insert ha) :
      (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x) ▸
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `psiObservable V ν` on the positive Sobolev cone `posH1Set`. -/
theorem continuousOn_psiObservable {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (ν : KoopmanIndex) : ContinuousOn (psiObservable V ν) posH1Set := by
  have hq : ∀ q : ℕ, ContinuousOn (fun v : H1UnitInterval ↦ fourierCoeff V q v / fourierCoeff V 0 v)
      posH1Set := fun q ↦ (fourierCoeff V q).continuous.continuousOn.div
    (fourierCoeff V 0).continuous.continuousOn fun v hv ↦
      (fourierCoeff_zero_pos_of_mem_posH1Set hV hv).ne'
  exact (hq ν.q₀).mul (continuousOn_finset_prod_real Finset.univ fun i _ ↦ hq (ν.tail i : ℕ))

/-- Continuity of `psiObservable V ν` restricted to `UnitMeanPosH1`. -/
theorem continuous_psiObservable_unitMeanPosH1 {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (ν : KoopmanIndex) : Continuous fun v : UnitMeanPosH1 ↦ psiObservable V ν v.1 :=
  ((continuousOn_psiObservable hV ν).mono unitMeanPosH1Set_subset_posH1Set).comp_continuous
    continuous_subtype_val fun v ↦ v.2

end Observables

/-! ### 2. Koopman Modes `b_ν(x)` and Mean Ratios `p_q` -/

section KoopmanModes

/-- Normalized eigenfunction spatial-mean ratio $p_q = \int_0^1 e_q / \int_0^1 e_0$. -/
def eigenMeanRatio (V : ℝ → ℝ) (q : ℕ) : ℝ :=
  spatialMean (eigenfuncH1 V q) / spatialMean (eigenfuncH1 V 0)

@[simp, grind =]
theorem eigenMeanRatio_apply (V : ℝ → ℝ) (q : ℕ) :
    eigenMeanRatio V q = spatialMean (eigenfuncH1 V q) / spatialMean (eigenfuncH1 V 0) := by
  rw [eigenMeanRatio]

theorem eigenMeanRatio_def (V : ℝ → ℝ) :
    eigenMeanRatio V = fun q ↦ spatialMean (eigenfuncH1 V q) / spatialMean (eigenfuncH1 V 0) :=
  funext (eigenMeanRatio_apply V)

/-- At `q = 0`, `eigenMeanRatio V 0 = 1` for any regular positive potential. -/
theorem eigenMeanRatio_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) : eigenMeanRatio V 0 = 1 :=
  div_self (spatialMean_eigenfuncH1_zero_pos hV).ne'

/-- Nonlinear heat Koopman mode
$b_\nu(x) = (-1)^m \left(\prod_{i=1}^m p_{q_i}\right) \frac{e_{q_0}(x)}{\int_0^1 e_0}$. -/
def nonlinearHeatMode (V : ℝ → ℝ) (ν : KoopmanIndex) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ ν.m * (∏ i : Fin ν.m, eigenMeanRatio V (ν.tail i : ℕ)) *
    (eigenfunc V ν.q₀ x / spatialMean (eigenfuncH1 V 0))

@[simp, grind =]
theorem nonlinearHeatMode_apply (V : ℝ → ℝ) (ν : KoopmanIndex) (x : ℝ) :
    nonlinearHeatMode V ν x = (-1 : ℝ) ^ ν.m * (∏ i : Fin ν.m, eigenMeanRatio V (ν.tail i : ℕ)) *
      (eigenfunc V ν.q₀ x / spatialMean (eigenfuncH1 V 0)) := by rw [nonlinearHeatMode]

theorem nonlinearHeatMode_def (V : ℝ → ℝ) (ν : KoopmanIndex) :
    nonlinearHeatMode V ν = fun x ↦ (-1 : ℝ) ^ ν.m *
      (∏ i : Fin ν.m, eigenMeanRatio V (ν.tail i : ℕ)) *
      (eigenfunc V ν.q₀ x / spatialMean (eigenfuncH1 V 0)) :=
  funext (nonlinearHeatMode_apply V ν)

/-- Formula for `nonlinearHeatMode` when `ν.m = 0`. -/
theorem nonlinearHeatMode_m_zero (V : ℝ → ℝ) {ν : KoopmanIndex} (hm : ν.m = 0) (x : ℝ) :
    nonlinearHeatMode V ν x = eigenfunc V ν.q₀ x / spatialMean (eigenfuncH1 V 0) := by
  rcases ν with ⟨q₀, m, tail⟩; dsimp only at hm; subst hm; simp [nonlinearHeatMode_apply]

/-- Uniform pointwise bound on `|nonlinearHeatMode V ν x|` over `x ∈ [0, 1]`. -/
theorem abs_nonlinearHeatMode_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (ν : KoopmanIndex)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |nonlinearHeatMode V ν x| ≤
      ((1 + Real.sqrt (eigenval V ν.q₀)) / (spatialMean (eigenfuncH1 V 0)) ^ (ν.m + 1)) *
        ∏ i : Fin ν.m, (|⟪potentialL2 V hV.continuousOn, eigenfuncL2 V (ν.tail i : ℕ)⟫_ℝ| /
          eigenval V (ν.tail i : ℕ)) := by
  have hs₀ : 0 < spatialMean (eigenfuncH1 V 0) := spatialMean_eigenfuncH1_zero_pos hV
  have hprod : |∏ i : Fin ν.m, eigenMeanRatio V (ν.tail i : ℕ)| =
      (∏ i : Fin ν.m, (|⟪potentialL2 V hV.continuousOn, eigenfuncL2 V (ν.tail i : ℕ)⟫_ℝ| /
        eigenval V (ν.tail i : ℕ))) / (spatialMean (eigenfuncH1 V 0)) ^ ν.m := by
    rw [Finset.abs_prod]
    have hf : ∀ i : Fin ν.m, |eigenMeanRatio V (ν.tail i : ℕ)| =
        (|⟪potentialL2 V hV.continuousOn, eigenfuncL2 V (ν.tail i : ℕ)⟫_ℝ| /
          eigenval V (ν.tail i : ℕ)) / spatialMean (eigenfuncH1 V 0) := fun i ↦ by
      rw [eigenMeanRatio_apply, spatialMean_eigenfuncH1_eq_div_eigenval hV (ν.tail i : ℕ),
        abs_div, abs_div, abs_of_pos hs₀, abs_of_pos (eigenval_pos hV (ν.tail i : ℕ)),
        fourierCoeffL2_apply, real_inner_comm]
    simp_rw [hf, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [nonlinearHeatMode_apply, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    hprod, abs_div, abs_of_pos hs₀]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (abs_eigenfunc_le hV ν.q₀ hx) hs₀.le)
    (div_nonneg (Finset.prod_nonneg fun i _ ↦ div_nonneg (abs_nonneg _)
      (eigenval_pos hV (ν.tail i : ℕ)).le) (pow_nonneg hs₀.le _))).trans_eq ?_
  rw [pow_succ]; ring

private lemma bddAbove_and_sSup_abs_nonlinearHeatMode_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (ν : KoopmanIndex) :
    BddAbove ((fun x ↦ |nonlinearHeatMode V ν x|) '' Icc 0 1) ∧
      sSup ((fun x ↦ |nonlinearHeatMode V ν x|) '' Icc 0 1) ≤
        ((1 + Real.sqrt (eigenval V ν.q₀)) / (spatialMean (eigenfuncH1 V 0)) ^ (ν.m + 1)) *
          ∏ i : Fin ν.m, (|⟪potentialL2 V hV.continuousOn, eigenfuncL2 V (ν.tail i : ℕ)⟫_ℝ| /
            eigenval V (ν.tail i : ℕ)) :=
  ⟨⟨_, fun _ ⟨_, hx, hxeq⟩ ↦ hxeq.symm.trans_le (abs_nonlinearHeatMode_le hV ν hx)⟩,
   csSup_le ⟨|nonlinearHeatMode V ν 0|, 0, left_mem_Icc.2 zero_le_one, rfl⟩
     fun _ ⟨_, hx, hxeq⟩ ↦ hxeq.symm.trans_le (abs_nonlinearHeatMode_le hV ν hx)⟩

/-- Bessel-Parseval identity `∑_{q=0}^∞ ⟨V, e_q⟩_{L²}² = ‖V‖_{L²}²`. -/
theorem hasSum_inner_potentialL2_eigenfuncL2_sq {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    HasSum (fun q : ℕ ↦ ⟪potentialL2 V hV.continuousOn, eigenfuncL2 V q⟫_ℝ ^ 2)
      (‖potentialL2 V hV.continuousOn‖ ^ 2) :=
  (hasSum_fourierCoeffL2_sq hV (potentialL2 V hV.continuousOn)).congr_fun fun q ↦ by
    rw [fourierCoeffL2_apply, real_inner_comm]

end KoopmanModes

/-! ### 3. Observable Decay Bounds -/

section ObservableBounds

private lemma prod_real_sqrt {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, Real.sqrt (f i) = Real.sqrt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s))]

private lemma prod_tail_fourierRatio_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) (ν : KoopmanIndex) :
    ∏ i : Fin ν.m, |fourierCoeff V (ν.tail i : ℕ) v₀ / fourierCoeff V 0 v₀| ≤
      potConst V ^ ν.m *
        (‖v₀ - fourierCoeff V 0 v₀ • eigenfuncH1 V 0‖ / fourierCoeff V 0 v₀) ^ ν.m /
        Real.sqrt (∏ i : Fin ν.m, eigenval V (ν.tail i : ℕ)) := by
  have hc₀ : 0 < fourierCoeff V 0 v₀ := fourierCoeff_zero_pos_of_mem_posH1Set hV hv₀
  calc ∏ i : Fin ν.m, |fourierCoeff V (ν.tail i : ℕ) v₀ / fourierCoeff V 0 v₀|
      ≤ ∏ i : Fin ν.m, (potConst V *
          (‖v₀ - fourierCoeff V 0 v₀ • eigenfuncH1 V 0‖ / fourierCoeff V 0 v₀)) /
          Real.sqrt (eigenval V (ν.tail i : ℕ)) := by
        gcongr with i
        rw [abs_div, abs_of_pos hc₀]
        exact (div_le_div_of_nonneg_right
          (abs_fourierCoeff_le_centered hV (ν.tail i).ne_zero v₀) hc₀.le).trans_eq (by ring)
    _ = _ := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_pow, prod_real_sqrt Finset.univ fun i _ ↦ (eigenval_pos hV (ν.tail i : ℕ)).le]

/-- Spectral decay bound on `|psiObservable V ν v₀|` when `ν.q₀ ≠ 0`. -/
theorem abs_psiObservable_le_of_q₀_ne_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) {ν : KoopmanIndex} (hq₀ : ν.q₀ ≠ 0) :
    |psiObservable V ν v₀| ≤
      potConst V ^ (ν.m + 1) *
        (‖v₀ - fourierCoeff V 0 v₀ • eigenfuncH1 V 0‖ / fourierCoeff V 0 v₀) ^ (ν.m + 1) /
        Real.sqrt (eigenval V ν.q₀ * ∏ i : Fin ν.m, eigenval V (ν.tail i : ℕ)) := by
  have hc₀ : 0 < fourierCoeff V 0 v₀ := fourierCoeff_zero_pos_of_mem_posH1Set hV hv₀
  have hlead : |fourierCoeff V ν.q₀ v₀ / fourierCoeff V 0 v₀| ≤
      (potConst V * (‖v₀ - fourierCoeff V 0 v₀ • eigenfuncH1 V 0‖ / fourierCoeff V 0 v₀)) /
        Real.sqrt (eigenval V ν.q₀) := by
    rw [abs_div, abs_of_pos hc₀]
    exact (div_le_div_of_nonneg_right (abs_fourierCoeff_le_centered hV hq₀ v₀) hc₀.le).trans_eq
      (by ring)
  rw [psiObservable_apply, abs_mul, Finset.abs_prod]
  refine (mul_le_mul hlead (prod_tail_fourierRatio_le hV hv₀ ν)
    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by have := potConst_pos V; positivity)).trans_eq ?_
  rw [Real.sqrt_mul (eigenval_pos hV ν.q₀).le, pow_succ, pow_succ]; ring

/-- Spectral decay bound on `|psiObservable V ν v₀|` when `ν.q₀ = 0`. -/
theorem abs_psiObservable_le_of_q₀_eq_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) {ν : KoopmanIndex} (hq₀ : ν.q₀ = 0) :
    |psiObservable V ν v₀| ≤
      potConst V ^ ν.m *
        (‖v₀ - fourierCoeff V 0 v₀ • eigenfuncH1 V 0‖ / fourierCoeff V 0 v₀) ^ ν.m /
        Real.sqrt (∏ i : Fin ν.m, eigenval V (ν.tail i : ℕ)) := by
  rw [psiObservable_apply, hq₀, div_self (fourierCoeff_zero_pos_of_mem_posH1Set hV hv₀).ne',
    one_mul, Finset.abs_prod]
  exact prod_tail_fourierRatio_le hV hv₀ ν

end ObservableBounds

/-! ### 4. Function `h₂(t)`, Thresholds `τ_𝒩`, `τ̃_𝒩`, and Neighborhoods `Ω_𝒩`, `Ω̃_𝒩` -/

section ThresholdsAndNeighborhoods

/-- Spectral control function
$h_2(t) = \sqrt{\sum_{q=1}^\infty e^{-2(\mu_q - \mu_0)t} / \mu_q^3}$ for $t \ge 0$ (`0` if $t < 0$).
-/
def h2Fun (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.sqrt (∑' n : ℕ,
    Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) / eigenval V (n + 1) ^ 3) else 0

@[simp, grind =]
theorem h2Fun_apply (V : ℝ → ℝ) (t : ℝ) : h2Fun V t = if 0 ≤ t then Real.sqrt (∑' n : ℕ,
    Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) / eigenval V (n + 1) ^ 3) else 0 := by
  rw [h2Fun]

theorem h2Fun_def (V : ℝ → ℝ) : h2Fun V = fun t ↦ if 0 ≤ t then Real.sqrt (∑' n : ℕ,
    Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) / eigenval V (n + 1) ^ 3) else 0 :=
  funext (h2Fun_apply V)

private lemma h2Term_nonneg {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (t : ℝ) (n : ℕ) :
    0 ≤ Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) / eigenval V (n + 1) ^ 3 :=
  div_nonneg (Real.exp_pos _).le (pow_nonneg (eigenval_pos hV (n + 1)).le 3)

private lemma h2Term_le_dom {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) : Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) / eigenval V (n + 1) ^ 3 ≤
      (infPot V)⁻¹ ^ 2 * (1 / eigenval V (n + 1)) := by
  have hμ := eigenval_pos hV (n + 1)
  have hgap := sub_nonneg.mpr (monotone_eigenval hV (Nat.zero_le (n + 1)))
  have hinv : 1 / eigenval V (n + 1) ≤ (infPot V)⁻¹ := by
    rw [one_div]; exact inv_anti₀ hV.infPot_pos (infPot_le_eigenval hV (n + 1))
  calc Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) / eigenval V (n + 1) ^ 3
      ≤ 1 / eigenval V (n + 1) ^ 3 :=
        div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (pow_nonneg hμ.le 3)
    _ = (1 / eigenval V (n + 1)) ^ 2 * (1 / eigenval V (n + 1)) := by ring
    _ ≤ (infPot V)⁻¹ ^ 2 * (1 / eigenval V (n + 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinv 2) (by positivity)

private lemma summable_h2_dom {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Summable (fun n : ℕ ↦ (infPot V)⁻¹ ^ 2 * (1 / eigenval V (n + 1))) :=
  ((summable_nat_add_iff 1).mpr (summable_one_div_eigenval hV)).mul_left _

/-- Summability of the defining series of `h2Fun V t` for every `t ≥ 0`. -/
theorem summable_h2_terms {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦
      Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) / eigenval V (n + 1) ^ 3) :=
  Summable.of_nonneg_of_le (h2Term_nonneg hV t) (h2Term_le_dom hV ht) (summable_h2_dom hV)

/-- Strict positivity `0 < h2Fun V t` for every `t ≥ 0`. -/
theorem h2Fun_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 ≤ t) :
    0 < h2Fun V t := by
  rw [h2Fun_apply, ite_eq_left ht, Real.sqrt_pos]
  exact (div_pos (Real.exp_pos _) (pow_pos (eigenval_pos hV 1) 3)).trans_le
    ((summable_h2_terms hV ht).le_tsum 0 fun j _ ↦ h2Term_nonneg hV t j)

/-- Continuity of `h2Fun V` on `[0, ∞)`. -/
theorem continuousOn_h2Fun {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    ContinuousOn (h2Fun V) (Ici 0) :=
  (Real.continuous_sqrt.comp_continuousOn (continuousOn_tsum
    (f := fun n (t : ℝ) ↦
      Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) / eigenval V (n + 1) ^ 3)
    (fun n ↦ Continuous.continuousOn (by fun_prop)) (summable_h2_dom hV)
    fun n t ht ↦ by rw [Real.norm_of_nonneg (h2Term_nonneg hV t n)]; exact h2Term_le_dom hV ht n)
  ).congr fun t ht ↦ by simp only [Function.comp_apply, h2Fun_apply, ite_eq_left (mem_Ici.mp ht)]

/-- Strict antitonicity of `h2Fun V` on `[0, ∞)`. -/
theorem strictAntiOn_h2Fun {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    StrictAntiOn (h2Fun V) (Ici 0) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
  rw [h2Fun_apply, ite_eq_left (mem_Ici.mp ht₂), h2Fun_apply, ite_eq_left (mem_Ici.mp ht₁)]
  refine Real.sqrt_lt_sqrt (tsum_nonneg (h2Term_nonneg hV t₂))
    ((summable_h2_terms hV ht₂).tsum_lt_tsum (fun n ↦ div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (by have := sub_nonneg.mpr (monotone_eigenval hV (Nat.zero_le (n + 1)))
                               nlinarith)) (pow_nonneg (eigenval_pos hV (n + 1)).le 3))
    (div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by have := sub_pos.mpr (eigenval_zero_lt_one hV)
                                                      nlinarith)) (pow_pos (eigenval_pos hV 1) 3))
    (summable_h2_terms hV ht₁))

/-- Asymptotic decay `h2Fun V t → 0` as `t → ∞`. -/
theorem tendsto_h2Fun_atTop {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Tendsto (h2Fun V) atTop (𝓝 0) := by
  let S₀ : ℝ := ∑' n : ℕ, 1 / eigenval V (n + 1) ^ 3
  have hS₀ : Summable (fun n : ℕ ↦ 1 / eigenval V (n + 1) ^ 3) := by
    simpa using summable_h2_terms hV le_rfl
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * (eigenval V 1 - eigenval V 0) * t) * S₀)
      atTop (𝓝 0) := by
    have hneg : -2 * (eigenval V 1 - eigenval V 0) < 0 := by linarith [eigenval_zero_lt_one hV]
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)).mul_const S₀
  have hinner : Tendsto (fun t : ℝ ↦
      ∑' n : ℕ, Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) /
        eigenval V (n + 1) ^ 3) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun t ↦ tsum_nonneg (h2Term_nonneg hV t)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine ((summable_h2_terms hV ht).tsum_le_tsum (fun n ↦ ?_) (hS₀.mul_left _)).trans_eq
      tsum_mul_left
    have hmono := monotone_eigenval hV (Nat.succ_le_succ (Nat.zero_le n))
    have hexp' : Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) ≤
        Real.exp (-2 * (eigenval V 1 - eigenval V 0) * t) := Real.exp_le_exp.mpr (by nlinarith)
    exact (div_le_div_of_nonneg_right hexp'
      (pow_nonneg (eigenval_pos hV (n + 1)).le 3)).trans_eq (by ring)
  refine (Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp hinner).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, h2Fun_apply, ite_eq_left ht]

/-- Stationary ground state packaged as an element of `UnitMeanPosH1`. -/
def steadyStateNUnitMean (V : ℝ → ℝ) (hV : IsRegularPosPotential V) : UnitMeanPosH1 :=
  ⟨steadyStateN V, steadyStateN_mem_unitMeanPosH1Set hV⟩

private lemma steadyStateN_sub_proj_eq_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    steadyStateN V - fourierCoeff V 0 (steadyStateN V) • eigenfuncH1 V 0 = 0 := by
  rw [steadyStateN_def, map_smul, smul_eq_mul, fourierCoeff_eigenfuncH1 hV 0 0, ite_eq_left rfl,
    mul_one, sub_self]

private lemma value_steadyStateN_sub_proj_eq_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    TauCeti.W1p.value (steadyStateN V) -
      fourierCoeff V 0 (steadyStateN V) • eigenfuncL2 V 0 = 0 := by
  simpa only [map_sub, map_smul, map_zero, TauCeti.W1p.valueL_apply, eigenfuncL2_def] using
    congrArg TauCeti.W1p.valueL (steadyStateN_sub_proj_eq_zero hV)

/-- Canonical `L²(0, 1)` class of the constant function `1`. -/
def unitOneL2 : L2UnitInterval := l2OfContinuousOn (fun _ ↦ 1) continuousOn_const

theorem unitOneL2_def : unitOneL2 = l2OfContinuousOn (fun _ ↦ 1) continuousOn_const := by
  rw [unitOneL2]

/-- Totalized `L²(0, 1)` norm of `V` on `[0, 1]` (`0` if `V` is not continuous on `[0, 1]`). -/
def potentialL2Norm (V : ℝ → ℝ) : ℝ :=
  @dite _ (ContinuousOn V (Icc (0 : ℝ) 1)) (Classical.propDecidable _)
    (fun hc ↦ ‖potentialL2 V hc‖) (fun _ ↦ 0)

/-- Unfolding identity for `potentialL2Norm` on a regular positive potential. -/
theorem potentialL2Norm_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    potentialL2Norm V = ‖potentialL2 V hV.continuousOn‖ := by
  rw [potentialL2Norm, dite_eq_left hV.continuousOn]

/-- Open neighborhood $\Omega_{\mathcal{N}} \subset \mathcal{P}_1$ of the stationary ground state
on which the ordered Koopman decomposition converges for all $t \ge 0$. -/
def nhdOmegaN (V : ℝ → ℝ) : Set UnitMeanPosH1 :=
  {v₀ : UnitMeanPosH1 |
    ‖TauCeti.W1p.value v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncL2 V 0‖ *
        ‖unitOneL2 - fourierCoeffL2 V 0 unitOneL2 • eigenfuncL2 V 0‖ <
      fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0)}

@[simp, grind =]
theorem mem_nhdOmegaN_iff {V : ℝ → ℝ} {v₀ : UnitMeanPosH1} :
    v₀ ∈ nhdOmegaN V ↔
      ‖TauCeti.W1p.value v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncL2 V 0‖ *
          ‖unitOneL2 - fourierCoeffL2 V 0 unitOneL2 • eigenfuncL2 V 0‖ <
        fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0) := Iff.rfl

/-- Openness of `nhdOmegaN V` in `UnitMeanPosH1`. -/
theorem isOpen_nhdOmegaN (V : ℝ → ℝ) : IsOpen (nhdOmegaN V) := by
  have hval : Continuous fun v₀ : UnitMeanPosH1 ↦ TauCeti.W1p.value v₀.1 :=
    (TauCeti.W1p.valueL.continuous.comp continuous_subtype_val).congr
      fun v₀ ↦ TauCeti.W1p.valueL_apply v₀.1
  have hc0 : Continuous fun v₀ : UnitMeanPosH1 ↦ fourierCoeff V 0 v₀.1 :=
    (fourierCoeff V 0).continuous.comp continuous_subtype_val
  exact isOpen_lt (((hval.sub (hc0.smul continuous_const)).norm).mul continuous_const)
    (hc0.mul continuous_const)

/-- The stationary ground state belongs to `nhdOmegaN V`. -/
theorem steadyState_mem_nhdOmegaN {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    steadyStateNUnitMean V hV ∈ nhdOmegaN V := by
  change ‖TauCeti.W1p.value (steadyStateN V) -
      fourierCoeff V 0 (steadyStateN V) • eigenfuncL2 V 0‖ * _ <
    fourierCoeff V 0 (steadyStateN V) * spatialMean (eigenfuncH1 V 0)
  rw [value_steadyStateN_sub_proj_eq_zero hV, norm_zero, zero_mul]
  exact mul_pos (fourierCoeff_zero_pos_of_mem_posH1Set hV (steadyStateN_mem_unitMeanPosH1Set hV).1)
    (spatialMean_eigenfuncH1_zero_pos hV)

/-- Ordered Koopman convergence threshold
$\tau_{\mathcal{N}}(\tilde{v}_0) \in \mathbb{R} \cup \{-\infty\}$. -/
def tauN (V : ℝ → ℝ) (v₀ : UnitMeanPosH1) : WithBot ℝ :=
  let num := ‖TauCeti.W1p.value v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncL2 V 0‖ *
    ‖unitOneL2 - fourierCoeffL2 V 0 unitOneL2 • eigenfuncL2 V 0‖
  if num = 0 then ⊥
  else ↑((1 / (eigenval V 1 - eigenval V 0)) *
    Real.log (num / (fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0))))

/-- At the stationary ground state, `tauN` equals `⊥`. -/
theorem tauN_steadyState {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    tauN V (steadyStateNUnitMean V hV) = ⊥ := by
  rw [tauN, ite_eq_left]
  change ‖TauCeti.W1p.value (steadyStateN V) -
      fourierCoeff V 0 (steadyStateN V) • eigenfuncL2 V 0‖ * _ = 0
  rw [value_steadyStateN_sub_proj_eq_zero hV, norm_zero, zero_mul]

/-- On `nhdOmegaN V`, the threshold `tauN V v₀` is strictly negative (`< 0`). -/
theorem tauN_lt_zero_of_mem_nhdOmegaN {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : UnitMeanPosH1} (hv₀ : v₀ ∈ nhdOmegaN V) : tauN V v₀ < (0 : ℝ) := by
  dsimp only [tauN]; split_ifs with hnum
  · exact WithBot.bot_lt_coe 0
  · rw [WithBot.coe_lt_coe]
    have hden_pos : 0 < fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0) :=
      mul_pos (fourierCoeff_zero_pos_of_mem_posH1Set hV v₀.2.1)
        (spatialMean_eigenfuncH1_zero_pos hV)
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr (sub_pos.mpr (eigenval_zero_lt_one hV)))
      (Real.log_neg (div_pos (lt_of_le_of_ne (by positivity) (Ne.symm hnum)) hden_pos)
        ((div_lt_one hden_pos).mpr hv₀))

/-- Absolute Koopman convergence threshold $\tilde{\tau}_{\mathcal{N}}(\tilde{v}_0) \ge 0$. -/
def tauTildeN (V : ℝ → ℝ) (v₀ : UnitMeanPosH1) : ℝ :=
  sInf {t : ℝ | 0 < t ∧
    h2Fun V t < (fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0)) /
      (potConst V * potentialL2Norm V * ‖v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncH1 V 0‖)}

/-- Open neighborhood $\tilde{\Omega}_{\mathcal{N}} \subset \Omega_{\mathcal{N}}$ of the
stationary ground state on which the Koopman series converges unconditionally for all $t > 0$. -/
def nhdOmegaTildeN (V : ℝ → ℝ) : Set UnitMeanPosH1 :=
  {v₀ : UnitMeanPosH1 |
    ‖v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncH1 V 0‖ <
      (fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0)) /
        max (potConst V * potentialL2Norm V * h2Fun V 0)
          ‖unitOneL2 - fourierCoeffL2 V 0 unitOneL2 • eigenfuncL2 V 0‖}

@[simp, grind =]
theorem mem_nhdOmegaTildeN_iff {V : ℝ → ℝ} {v₀ : UnitMeanPosH1} :
    v₀ ∈ nhdOmegaTildeN V ↔
      ‖v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncH1 V 0‖ <
        (fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0)) /
          max (potConst V * potentialL2Norm V * h2Fun V 0)
            ‖unitOneL2 - fourierCoeffL2 V 0 unitOneL2 • eigenfuncL2 V 0‖ := Iff.rfl

/-- Openness of `nhdOmegaTildeN V` in `UnitMeanPosH1`. -/
theorem isOpen_nhdOmegaTildeN (V : ℝ → ℝ) : IsOpen (nhdOmegaTildeN V) := by
  have hc0 : Continuous fun v₀ : UnitMeanPosH1 ↦ fourierCoeff V 0 v₀.1 :=
    (fourierCoeff V 0).continuous.comp continuous_subtype_val
  exact isOpen_lt (continuous_subtype_val.sub (hc0.smul continuous_const)).norm
    ((hc0.mul continuous_const).div_const _)

private lemma max_nhdOmegaTildeN_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    0 < max (potConst V * ‖potentialL2 V hV.continuousOn‖ * h2Fun V 0)
      ‖unitOneL2 - fourierCoeffL2 V 0 unitOneL2 • eigenfuncL2 V 0‖ :=
  lt_max_of_lt_left (mul_pos (mul_pos (potConst_pos V) hV.norm_potentialL2_pos)
    (h2Fun_pos hV le_rfl))

/-- The stationary ground state belongs to `nhdOmegaTildeN V`. -/
theorem steadyState_mem_nhdOmegaTildeN {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    steadyStateNUnitMean V hV ∈ nhdOmegaTildeN V := by
  change ‖steadyStateN V - fourierCoeff V 0 (steadyStateN V) • eigenfuncH1 V 0‖ <
    (fourierCoeff V 0 (steadyStateN V) * spatialMean (eigenfuncH1 V 0)) /
      max (potConst V * potentialL2Norm V * h2Fun V 0) _
  rw [steadyStateN_sub_proj_eq_zero hV, norm_zero, potentialL2Norm_eq hV]
  exact div_pos (mul_pos (fourierCoeff_zero_pos_of_mem_posH1Set hV
    (steadyStateN_mem_unitMeanPosH1Set hV).1) (spatialMean_eigenfuncH1_zero_pos hV))
    (max_nhdOmegaTildeN_pos hV)

/-- Inclusion `nhdOmegaTildeN V ⊆ nhdOmegaN V`. -/
theorem nhdOmegaTildeN_subset_nhdOmegaN {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    nhdOmegaTildeN V ⊆ nhdOmegaN V := by
  intro v₀ hv₀; rw [mem_nhdOmegaTildeN_iff, potentialL2Norm_eq hV] at hv₀; rw [mem_nhdOmegaN_iff]
  have heq : TauCeti.W1p.value (v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncH1 V 0) =
      TauCeti.W1p.value v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncL2 V 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_sub, map_smul, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, eigenfuncL2_def]
  exact (mul_le_mul (heq ▸ TauCeti.W1p.norm_value_le _) (le_max_right _ _)
    (norm_nonneg _) (norm_nonneg _)).trans_lt ((lt_div_iff₀ (max_nhdOmegaTildeN_pos hV)).mp hv₀)

/-- Every `v₀ ∈ nhdOmegaTildeN V` has `tauTildeN V v₀ = 0`. -/
theorem tauTildeN_eq_zero_of_mem_nhdOmegaTildeN {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : UnitMeanPosH1} (hv₀ : v₀ ∈ nhdOmegaTildeN V) : tauTildeN V v₀ = 0 := by
  let w₀ := v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncH1 V 0
  let rhs := (fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0)) /
    (potConst V * potentialL2Norm V * ‖w₀‖)
  have hS_nn : ∀ t ∈ {t : ℝ | 0 < t ∧ h2Fun V t < rhs}, (0 : ℝ) ≤ t := fun _ ht ↦ ht.1.le
  by_cases hw₀ : ‖w₀‖ = 0
  · have hemp : {t : ℝ | 0 < t ∧ h2Fun V t < rhs} = ∅ := by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro ht; simp only [rhs, hw₀, mul_zero, div_zero, not_lt]; exact (h2Fun_pos hV ht.le).le
    rw [tauTildeN, hemp, Real.sInf_empty]
  · have hw₀_pos : 0 < ‖w₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw₀)
    have hden_pos : 0 < potConst V * potentialL2Norm V * ‖w₀‖ :=
      potentialL2Norm_eq hV ▸ mul_pos (mul_pos (potConst_pos V) hV.norm_potentialL2_pos) hw₀_pos
    rw [mem_nhdOmegaTildeN_iff, potentialL2Norm_eq hV] at hv₀
    have h0_lt : h2Fun V 0 < rhs := by
      rw [lt_div_iff₀ hden_pos, potentialL2Norm_eq hV]
      calc h2Fun V 0 * (potConst V * ‖potentialL2 V hV.continuousOn‖ * ‖w₀‖)
          = ‖w₀‖ * (potConst V * ‖potentialL2 V hV.continuousOn‖ * h2Fun V 0) := by ring
        _ ≤ ‖w₀‖ * max (potConst V * ‖potentialL2 V hV.continuousOn‖ * h2Fun V 0)
              ‖unitOneL2 - fourierCoeffL2 V 0 unitOneL2 • eigenfuncL2 V 0‖ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hw₀_pos.le
        _ < fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0) :=
            (lt_div_iff₀ (max_nhdOmegaTildeN_pos hV)).mp hv₀
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (continuousOn_h2Fun hV 0 self_mem_Ici).tendsto (rhs - h2Fun V 0) (sub_pos.mpr h0_lt)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (Real.sInf_nonneg hS_nn)
    rw [zero_add]; let t₁ := min (δ / 2) (ε / 2)
    have ht₁ : 0 < t₁ := lt_min (half_pos hδ) (half_pos hε)
    have hdist := hδ_lt ht₁.le (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₁]; exact (min_le_left _ _).trans_lt (by linarith))
    rw [Real.dist_eq] at hdist
    exact (csInf_le ⟨0, hS_nn⟩ ⟨ht₁, by linarith [(abs_lt.mp hdist).2]⟩).trans
      ((min_le_right _ _).trans (by linarith))

end ThresholdsAndNeighborhoods

/-! ### 5. Ordered and Unconditional Koopman Series Expansions -/

section KoopmanSeries

/-- Kernel series
$\tilde{k}(t) = \sum_{q=1}^\infty e^{-(\mu_q - \mu_0) t} \frac{c_q(v_0)}{c_0(v_0)} p_q$. -/
def nonlinearHeatKernel (V : ℝ → ℝ) (v₀ : H1UnitInterval) (t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
    (fourierCoeff V (n + 1) v₀ / fourierCoeff V 0 v₀) * eigenMeanRatio V (n + 1)

@[simp, grind =]
theorem nonlinearHeatKernel_apply (V : ℝ → ℝ) (v₀ : H1UnitInterval) (t : ℝ) :
    nonlinearHeatKernel V v₀ t = ∑' n : ℕ, Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
      (fourierCoeff V (n + 1) v₀ / fourierCoeff V 0 v₀) * eigenMeanRatio V (n + 1) := by
  rw [nonlinearHeatKernel]

theorem nonlinearHeatKernel_def (V : ℝ → ℝ) (v₀ : H1UnitInterval) :
    nonlinearHeatKernel V v₀ = fun t ↦ ∑' n : ℕ,
      Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
        (fourierCoeff V (n + 1) v₀ / fourierCoeff V 0 v₀) * eigenMeanRatio V (n + 1) :=
  funext (nonlinearHeatKernel_apply V v₀)

private lemma koopmanEigenval_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (ν : KoopmanIndex) :
    koopmanEigenval V ν = (eigenval V ν.q₀ - eigenval V 0) +
      ∑ i : Fin ν.m, (eigenval V (ν.tail i : ℕ) - eigenval V 0) := by
  classical
  let S : Finset ℕ := insert ν.q₀ (Finset.univ.image fun i : Fin ν.m ↦ (ν.tail i : ℕ))
  let v : H1UnitInterval := ∑ q ∈ S, eigenfuncH1 V q
  have hfc : ∀ k ∈ S, fourierCoeff V k v = 1 := fun k hk ↦ by
    simp_rw [v, map_sum, fun q ↦ fourierCoeff_eigenfuncH1 hV k q]
    rw [Finset.sum_ite_eq, ite_eq_left hk]
  have hprod : linearHeatProductObs V ν v = 1 := by
    rw [linearHeatProductObs_apply, hfc ν.q₀ (Finset.mem_insert_self _ _), one_mul]
    exact Finset.prod_eq_one fun i _ ↦ hfc _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hev := congrFun (congrArg DFunLike.coe
    (linearHeatKoopmanH1_linearHeatProductObs hV zero_le_one ν)) v
  rw [linearHeatKoopmanH1_apply, ContinuousMap.smul_apply, smul_eq_mul, hprod, mul_one,
    linearHeatProductObs_apply, fourierCoeff_linearHeatFlow hV zero_le_one v,
    hfc ν.q₀ (Finset.mem_insert_self _ _), mul_one] at hev
  rw [Finset.prod_congr rfl (fun i _ ↦ by
      rw [fourierCoeff_linearHeatFlow hV zero_le_one v,
        hfc _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))), mul_one]),
    ← Real.exp_sum, ← Real.exp_add] at hev
  have hinj := Real.exp_injective hev
  simp only [mul_one, Finset.sum_neg_distrib] at hinj
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [linearHeatEigenSum_eq_koopmanEigenval_add V ν]

private lemma summable_mul_and_tsum_le_mul {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsa : HasSum (fun n ↦ a n ^ 2) (A ^ 2)) (hsb : HasSum (fun n ↦ b n ^ 2) (B ^ 2)) :
    Summable (fun n ↦ a n * b n) ∧ ∑' n, a n * b n ≤ A * B := by
  have hsum := Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha n) (hb n))
    (fun n ↦ by nlinarith [sq_nonneg (a n - b n)])
    ((hsa.summable.mul_left (1 / 2 : ℝ)).add (hsb.summable.mul_left (1 / 2 : ℝ)))
  refine ⟨hsum, ?_⟩
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have ha0 : ∀ n, a n = 0 := fun n ↦ sq_eq_zero_iff.mp <| by
      have := (hsa.summable.le_tsum n fun k _ ↦ sq_nonneg (a k)).trans_eq hsa.tsum_eq
      nlinarith [sq_nonneg (a n)]
    simp [ha0]
  · rcases eq_or_lt_of_le hB with rfl | hB_pos
    · have hb0 : ∀ n, b n = 0 := fun n ↦ sq_eq_zero_iff.mp <| by
        have := (hsb.summable.le_tsum n fun k _ ↦ sq_nonneg (b k)).trans_eq hsb.tsum_eq
        nlinarith [sq_nonneg (b n)]
      simp [hb0]
    · set r : ℝ := B / A; have hr : 0 < r := div_pos hB_pos hA_pos
      calc ∑' n, a n * b n ≤ ∑' n, ((r / 2) * a n ^ 2 + (1 / (2 * r)) * b n ^ 2) :=
            hsum.tsum_le_tsum (fun n ↦ by
              have h2 : a n * b n ≤ (r ^ 2 * a n ^ 2 + b n ^ 2) / (2 * r) :=
                (le_div_iff₀ (by positivity)).mpr (by linarith [sq_nonneg (r * a n - b n)])
              exact h2.trans_eq (by field_simp [hr.ne']))
              ((hsa.summable.mul_left _).add (hsb.summable.mul_left _))
        _ = (r / 2) * A ^ 2 + (1 / (2 * r)) * B ^ 2 :=
            ((hsa.mul_left (r / 2)).add (hsb.mul_left (1 / (2 * r)))).tsum_eq
        _ = A * B := by dsimp [r]; field_simp [hA_pos.ne', hB_pos.ne']; norm_num

private lemma shifted_parseval_L2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (w : L2UnitInterval) :
    HasSum (fun n : ℕ ↦ |fourierCoeffL2 V (n + 1) w| ^ 2)
      (‖w - fourierCoeffL2 V 0 w • eigenfuncL2 V 0‖ ^ 2) := by
  let u := w - fourierCoeffL2 V 0 w • eigenfuncL2 V 0
  have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_fourierCoeffL2_sq hV u)
  have h0 : fourierCoeffL2 V 0 u = 0 := by
    simp [u, fourierCoeffL2_apply, inner_sub_right, inner_smul_right, norm_eigenfuncL2 hV 0]
  rw [Finset.sum_range_one, h0, zero_pow two_ne_zero, sub_zero] at hs
  exact hs.congr_fun fun n ↦ by
    simp [u, fourierCoeffL2_apply, inner_sub_right, inner_smul_right,
      inner_eigenfuncL2_eq_zero hV (Nat.succ_ne_zero n), sq_abs]

private lemma shifted_fourierCoeff_parseval {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) :
    HasSum (fun n : ℕ ↦ |fourierCoeff V (n + 1) v₀| ^ 2)
      (‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖ ^ 2) := by
  simpa only [fourierCoeff_apply, fourierCoeffL2_apply] using
    shifted_parseval_L2 hV (TauCeti.W1p.value v₀)

private lemma shifted_spatialMean_parseval {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    HasSum (fun n : ℕ ↦ |spatialMean (eigenfuncH1 V (n + 1))| ^ 2)
      (‖unitOneL2 - fourierCoeffL2 V 0 unitOneL2 • eigenfuncL2 V 0‖ ^ 2) :=
  (shifted_parseval_L2 hV unitOneL2).congr_fun fun n ↦ by
    rw [fourierCoeffL2_apply, spatialMean_apply_eq_spatialMeanL2, spatialMeanL2_def,
      innerSL_apply_apply, unitOneL2_def, eigenfuncL2_def, real_inner_comm]

private lemma norm_kernelTerm_le (V : ℝ → ℝ) (v₀ : H1UnitInterval) {t C : ℝ} (n : ℕ)
    (hexp : Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) ≤ C) :
    ‖Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
      (fourierCoeff V (n + 1) v₀ / fourierCoeff V 0 v₀) * eigenMeanRatio V (n + 1)‖ ≤
    (C * (|fourierCoeff V 0 v₀| * |spatialMean (eigenfuncH1 V 0)|)⁻¹) *
      (|fourierCoeff V (n + 1) v₀| * |spatialMean (eigenfuncH1 V (n + 1))|) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
    eigenMeanRatio_apply, abs_div]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (by positivity))
    (by positivity)).trans_eq (by ring)

/-- Summability of the defining series of `nonlinearHeatKernel V v₀ t` for `t ≥ 0`. -/
theorem summable_nonlinearHeatKernel {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦ Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
      (fourierCoeff V (n + 1) v₀ / fourierCoeff V 0 v₀) * eigenMeanRatio V (n + 1)) := by
  obtain ⟨hcs, _⟩ := summable_mul_and_tsum_le_mul (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (shifted_fourierCoeff_parseval hV v₀)
    (shifted_spatialMean_parseval hV)
  refine Summable.of_norm_bounded
    (hcs.mul_left (1 * (|fourierCoeff V 0 v₀| * |spatialMean (eigenfuncH1 V 0)|)⁻¹)) fun n ↦ ?_
  have hgap := sub_nonneg.mpr (monotone_eigenval hV (Nat.zero_le (n + 1)))
  exact norm_kernelTerm_le V v₀ n (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Spectral-gap decay bound on `|nonlinearHeatKernel V v₀ t|` for `v₀ ∈ posH1Set` and `t ≥ 0`. -/
theorem abs_nonlinearHeatKernel_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) {t : ℝ} (ht : 0 ≤ t) :
    |nonlinearHeatKernel V v₀ t| ≤
      Real.exp (-(eigenval V 1 - eigenval V 0) * t) *
        (‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖ *
          ‖unitOneL2 - fourierCoeffL2 V 0 unitOneL2 • eigenfuncL2 V 0‖) /
        (fourierCoeff V 0 v₀ * spatialMean (eigenfuncH1 V 0)) := by
  have hc₀ : 0 < fourierCoeff V 0 v₀ := fourierCoeff_zero_pos_of_mem_posH1Set hV hv₀
  have hs₀ : 0 < spatialMean (eigenfuncH1 V 0) := spatialMean_eigenfuncH1_zero_pos hV
  obtain ⟨hcs, hcs_le⟩ := summable_mul_and_tsum_le_mul (fun _ ↦ abs_nonneg _)
    (fun _ ↦ abs_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (shifted_fourierCoeff_parseval hV v₀) (shifted_spatialMean_parseval hV)
  rw [nonlinearHeatKernel_apply, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (summable_nonlinearHeatKernel hV v₀ ht).norm).trans
    (((summable_nonlinearHeatKernel hV v₀ ht).norm.tsum_le_tsum (fun n ↦ by
      have hmono := monotone_eigenval hV (Nat.succ_le_succ (Nat.zero_le n))
      exact norm_kernelTerm_le V v₀ n (Real.exp_le_exp.mpr
        (by nlinarith : -(eigenval V (n + 1) - eigenval V 0) * t ≤
          -(eigenval V 1 - eigenval V 0) * t)))
      (hcs.mul_left _)).trans ?_)
  rw [tsum_mul_left, abs_of_pos hc₀, abs_of_pos hs₀]
  exact (mul_le_mul_of_nonneg_left hcs_le (by positivity)).trans_eq (by ring)

/-- For `v₀ : UnitMeanPosH1` and `t ≥ 0` with `t > tauN V v₀`,
`|nonlinearHeatKernel V v₀.1 t| < 1`. -/
theorem abs_nonlinearHeatKernel_lt_one_of_tauN_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : UnitMeanPosH1) {t : ℝ} (ht : 0 ≤ t) (htau : tauN V v₀ < (t : WithBot ℝ)) :
    |nonlinearHeatKernel V v₀.1 t| < 1 := by
  let num := ‖TauCeti.W1p.value v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncL2 V 0‖ *
    ‖unitOneL2 - fourierCoeffL2 V 0 unitOneL2 • eigenfuncL2 V 0‖
  let den := fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0)
  have hden_pos : 0 < den :=
    mul_pos (fourierCoeff_zero_pos_of_mem_posH1Set hV v₀.2.1) (spatialMean_eigenfuncH1_zero_pos hV)
  refine (abs_nonlinearHeatKernel_le hV v₀.2.1 ht).trans_lt ?_
  by_cases hnum : num = 0
  · change Real.exp (-(eigenval V 1 - eigenval V 0) * t) * num / den < 1
    rw [hnum, mul_zero, zero_div]; exact zero_lt_one
  · have htau' : (1 / (eigenval V 1 - eigenval V 0)) * Real.log (num / den) < t := by
      dsimp only [tauN] at htau; rw [ite_eq_right hnum] at htau; exact WithBot.coe_lt_coe.mp htau
    have hlog_lt : Real.log (num / den) < (eigenval V 1 - eigenval V 0) * t := by
      rwa [one_div, inv_mul_lt_iff₀ (sub_pos.mpr (eigenval_zero_lt_one hV))] at htau'
    have hexp_lt : num / den < Real.exp ((eigenval V 1 - eigenval V 0) * t) :=
      (Real.exp_log (div_pos (lt_of_le_of_ne (by positivity) (Ne.symm hnum)) hden_pos)) ▸
        Real.exp_lt_exp.mpr hlog_lt
    change Real.exp (-(eigenval V 1 - eigenval V 0) * t) * num / den < 1
    rw [mul_div_assoc]
    calc Real.exp (-(eigenval V 1 - eigenval V 0) * t) * (num / den)
        < Real.exp (-(eigenval V 1 - eigenval V 0) * t) *
            Real.exp ((eigenval V 1 - eigenval V 0) * t) :=
          mul_lt_mul_of_pos_left hexp_lt (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

private def kernelFactor (V : ℝ → ℝ) (v₀ : H1UnitInterval) (t : ℝ) (q : ℕ+) : ℝ :=
  Real.exp (-(eigenval V (q : ℕ) - eigenval V 0) * t) *
    (fourierCoeff V (q : ℕ) v₀ / fourierCoeff V 0 v₀) * eigenMeanRatio V (q : ℕ)

private lemma summable_norm_kernelFactor {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun q : ℕ+ ↦ ‖kernelFactor V v₀ t q‖) :=
  Equiv.pnatEquivNat.symm.summable_iff.mp (summable_nonlinearHeatKernel hV v₀ ht).norm

private lemma tsum_kernelFactor {V : ℝ → ℝ} (v₀ : H1UnitInterval) (t : ℝ) :
    ∑' q : ℕ+, kernelFactor V v₀ t q = nonlinearHeatKernel V v₀ t :=
  (Equiv.pnatEquivNat.symm.tsum_eq (kernelFactor V v₀ t)).symm

private lemma summable_norm_prod_pnat {f : ℕ+ → ℝ} (hf : Summable fun q ↦ ‖f q‖) (m : ℕ) :
    Summable (fun tail : Fin m → ℕ+ ↦ ‖∏ i : Fin m, f (tail i)‖) := by
  induction m with
  | zero =>
    exact (hasSum_single (f := fun tail : Fin 0 → ℕ+ ↦ ‖∏ i : Fin 0, f (tail i)‖)
      (Fin.elim0 : Fin 0 → ℕ+)
      fun tail hne ↦ absurd (Subsingleton.elim tail Fin.elim0) hne).summable
  | succ m ih => exact ((Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℕ+)).summable_iff.mp
      ((summable_mul_of_summable_norm hf.norm ih.norm).congr fun ⟨q, tail⟩ ↦ by
        simp only [Function.comp_apply, Fin.consEquiv_apply, Real.norm_eq_abs, Fin.prod_univ_succ,
          abs_mul, Finset.abs_prod, Fin.cons_zero, Fin.cons_succ]))

private lemma hasSum_prod_pnat {f : ℕ+ → ℝ} (hf : Summable fun q ↦ ‖f q‖) (m : ℕ) :
    HasSum (fun tail : Fin m → ℕ+ ↦ ∏ i : Fin m, f (tail i)) ((∑' q : ℕ+, f q) ^ m) := by
  induction m with
  | zero =>
    convert hasSum_single (f := fun tail : Fin 0 → ℕ+ ↦ ∏ i : Fin 0, f (tail i))
      (Fin.elim0 : Fin 0 → ℕ+) fun tail hne ↦ absurd (Subsingleton.elim tail Fin.elim0) hne
    simp
  | succ m ih =>
    have hmul := hf.of_norm.hasSum.mul ih
      (summable_mul_of_summable_norm hf (summable_norm_prod_pnat hf m))
    rw [← pow_succ'] at hmul
    exact ((Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℕ+)).hasSum_iff.mp
      (hmul.congr_fun fun ⟨q, tail⟩ ↦ by simp [Fin.prod_univ_succ])).congr_fun fun _ ↦ rfl

/-- Ordered Cauchy-product Koopman expansion of the nonlinear heat kernel factor (`\label{proof3}`,
Eq. `\label{KDN}`). -/
theorem hasSum_ordered_koopmanSeries {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : UnitMeanPosH1) {t : ℝ} (ht : 0 ≤ t) (htau : tauN V v₀ < (t : WithBot ℝ)) (x : ℝ) :
    HasSum (fun q₀ : ℕ ↦ ∑' m : ℕ, ∑' tail : Fin m → ℕ+,
      Real.exp (-koopmanEigenval V ⟨q₀, m, tail⟩ * t) *
        psiObservable V ⟨q₀, m, tail⟩ v₀.1 * nonlinearHeatMode V ⟨q₀, m, tail⟩ x)
      ((spatialMean (eigenfuncH1 V 0))⁻¹ * ∑' q₀ : ℕ,
        (Real.exp (-(eigenval V q₀ - eigenval V 0) * t) /
          (1 + nonlinearHeatKernel V v₀.1 t)) *
        (fourierCoeff V q₀ v₀.1 / fourierCoeff V 0 v₀.1) * eigenfunc V q₀ x) := by
  have hk_lt : |-nonlinearHeatKernel V v₀.1 t| < 1 :=
    (abs_neg _).trans_lt (abs_nonlinearHeatKernel_lt_one_of_tauN_lt hV v₀ ht htau)
  have hgeom : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * (nonlinearHeatKernel V v₀.1 t) ^ m)
      ((1 + nonlinearHeatKernel V v₀.1 t)⁻¹) := by
    have hg := hasSum_geometric_of_abs_lt_one hk_lt
    rw [sub_neg_eq_add] at hg; exact hg.congr_fun fun m ↦ by ring
  have hinner : ∀ q₀ : ℕ, ∑' m : ℕ, ∑' tail : Fin m → ℕ+,
      Real.exp (-koopmanEigenval V ⟨q₀, m, tail⟩ * t) *
        psiObservable V ⟨q₀, m, tail⟩ v₀.1 * nonlinearHeatMode V ⟨q₀, m, tail⟩ x =
      (spatialMean (eigenfuncH1 V 0))⁻¹ * ((Real.exp (-(eigenval V q₀ - eigenval V 0) * t) /
        (1 + nonlinearHeatKernel V v₀.1 t)) *
        (fourierCoeff V q₀ v₀.1 / fourierCoeff V 0 v₀.1) * eigenfunc V q₀ x) := fun q₀ ↦ by
    have htail_tsum : ∀ m : ℕ, ∑' tail : Fin m → ℕ+,
        Real.exp (-koopmanEigenval V ⟨q₀, m, tail⟩ * t) *
          psiObservable V ⟨q₀, m, tail⟩ v₀.1 * nonlinearHeatMode V ⟨q₀, m, tail⟩ x =
        ((spatialMean (eigenfuncH1 V 0))⁻¹ * (Real.exp (-(eigenval V q₀ - eigenval V 0) * t) *
          (fourierCoeff V q₀ v₀.1 / fourierCoeff V 0 v₀.1) * eigenfunc V q₀ x)) *
        ((-1 : ℝ) ^ m * (nonlinearHeatKernel V v₀.1 t) ^ m) := fun m ↦ by
      have hp := (hasSum_prod_pnat (summable_norm_kernelFactor hV v₀.1 ht) m).mul_left
        (((spatialMean (eigenfuncH1 V 0))⁻¹ * (Real.exp (-(eigenval V q₀ - eigenval V 0) * t) *
          (fourierCoeff V q₀ v₀.1 / fourierCoeff V 0 v₀.1) * eigenfunc V q₀ x)) * (-1 : ℝ) ^ m)
      rw [tsum_kernelFactor] at hp
      refine ((hp.congr_fun (g := fun tail : Fin m → ℕ+ ↦
        Real.exp (-koopmanEigenval V ⟨q₀, m, tail⟩ * t) * psiObservable V ⟨q₀, m, tail⟩ v₀.1 *
          nonlinearHeatMode V ⟨q₀, m, tail⟩ x) fun tail ↦ ?_).tsum_eq).trans (mul_assoc _ _ _)
      rw [koopmanEigenval_eq hV, neg_add, add_mul, Real.exp_add]
      simp only [psiObservable_apply, nonlinearHeatMode_apply, kernelFactor,
        Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
    simp_rw [htail_tsum, tsum_mul_left, hgeom.tsum_eq]; ring
  have hrhs : (spatialMean (eigenfuncH1 V 0))⁻¹ * ∑' q₀ : ℕ,
      (Real.exp (-(eigenval V q₀ - eigenval V 0) * t) /
        (1 + nonlinearHeatKernel V v₀.1 t)) *
      (fourierCoeff V q₀ v₀.1 / fourierCoeff V 0 v₀.1) * eigenfunc V q₀ x =
      ((spatialMean (eigenfuncH1 V 0))⁻¹ * (1 + nonlinearHeatKernel V v₀.1 t)⁻¹ *
        Real.exp (eigenval V 0 * t) * (fourierCoeff V 0 v₀.1)⁻¹) *
        linearHeatEval V hV v₀.1 t x := by
    rw [← (hasSum_linearHeatEval hV v₀.1 ht x).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun q₀ ↦ ?_
    rw [neg_mul, sub_mul, neg_sub, Real.exp_sub, neg_mul, Real.exp_neg, div_eq_mul_inv,
      div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [hrhs]
  refine ((hasSum_linearHeatEval hV v₀.1 ht x).mul_left _).congr_fun fun q₀ ↦ ?_
  rw [hinner q₀, neg_mul, sub_mul, neg_sub, Real.exp_sub, neg_mul, Real.exp_neg, div_eq_mul_inv,
    div_eq_mul_inv, div_eq_mul_inv]; ring

private lemma contraction_lt_one_of_tauTildeN_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : UnitMeanPosH1) {t : ℝ} (htau : tauTildeN V v₀ < t) :
    potConst V * ‖potentialL2 V hV.continuousOn‖ * h2Fun V t *
      (‖v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncH1 V 0‖ / fourierCoeff V 0 v₀.1) /
      spatialMean (eigenfuncH1 V 0) < 1 := by
  let w₀ := v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncH1 V 0
  have hc₀ : 0 < fourierCoeff V 0 v₀.1 := fourierCoeff_zero_pos_of_mem_posH1Set hV v₀.2.1
  have hs₀ : 0 < spatialMean (eigenfuncH1 V 0) := spatialMean_eigenfuncH1_zero_pos hV
  by_cases hw₀ : ‖w₀‖ = 0
  · change potConst V * ‖potentialL2 V hV.continuousOn‖ * h2Fun V t * (‖w₀‖ / _) / _ < 1
    rw [hw₀, zero_div, mul_zero, zero_div]; exact zero_lt_one
  · have hw₀_pos : 0 < ‖w₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw₀)
    let rhs := (fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0)) /
      (potConst V * potentialL2Norm V * ‖w₀‖)
    have hden_pos : 0 < potConst V * potentialL2Norm V * ‖w₀‖ :=
      potentialL2Norm_eq hV ▸ mul_pos (mul_pos (potConst_pos V) hV.norm_potentialL2_pos) hw₀_pos
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_h2Fun_atTop hV).eventually
      (Iio_mem_nhds (div_pos (mul_pos hc₀ hs₀) hden_pos)))
    obtain ⟨t₀, ht₀_mem, ht₀_lt⟩ := exists_lt_of_csInf_lt
      (⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hT _ (le_max_left _ _)⟩ :
        {s : ℝ | 0 < s ∧ h2Fun V s < rhs}.Nonempty) htau
    have h2_lt := (strictAntiOn_h2Fun hV ht₀_mem.1.le (ht₀_mem.1.trans ht₀_lt).le ht₀_lt).trans
      ht₀_mem.2
    rw [lt_div_iff₀ hden_pos, potentialL2Norm_eq hV] at h2_lt; rw [div_lt_one hs₀]
    calc potConst V * ‖potentialL2 V hV.continuousOn‖ * h2Fun V t * (‖w₀‖ / fourierCoeff V 0 v₀.1)
        = (h2Fun V t * (potConst V * ‖potentialL2 V hV.continuousOn‖ * ‖w₀‖)) /
            fourierCoeff V 0 v₀.1 := by ring
      _ < (fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0)) / fourierCoeff V 0 v₀.1 :=
          div_lt_div_of_pos_right h2_lt hc₀
      _ = spatialMean (eigenfuncH1 V 0) := mul_div_cancel_left₀ _ hc₀.ne'

private lemma summable_tail_bessel {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 ≤ t) :
    let β : ℕ+ → ℝ := fun q ↦ Real.exp (-(eigenval V (q : ℕ) - eigenval V 0) * t) *
      |⟪potentialL2 V hV.continuousOn, eigenfuncL2 V (q : ℕ)⟫_ℝ| /
      (eigenval V (q : ℕ) * Real.sqrt (eigenval V (q : ℕ)))
    Summable β ∧ ∑' q : ℕ+, β q ≤ ‖potentialL2 V hV.continuousOn‖ * h2Fun V t := by
  intro β
  let a : ℕ → ℝ := fun n ↦ |⟪potentialL2 V hV.continuousOn, eigenfuncL2 V (n + 1)⟫_ℝ|
  let b : ℕ → ℝ := fun n ↦ Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) /
    (eigenval V (n + 1) * Real.sqrt (eigenval V (n + 1)))
  let A : ℝ := Real.sqrt (‖potentialL2 V hV.continuousOn‖ ^ 2 -
    ⟪potentialL2 V hV.continuousOn, eigenfuncL2 V 0⟫_ℝ ^ 2)
  have hA_sq : A ^ 2 = ‖potentialL2 V hV.continuousOn‖ ^ 2 -
      ⟪potentialL2 V hV.continuousOn, eigenfuncL2 V 0⟫_ℝ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr <| by
    rw [← (hasSum_inner_potentialL2_eigenfuncL2_sq hV).tsum_eq]
    simpa only [Finset.sum_range_one] using
      (hasSum_inner_potentialL2_eigenfuncL2_sq hV).summable.sum_le_tsum
        (Finset.range 1) fun _ _ ↦ sq_nonneg _)
  have hsa : HasSum (fun n ↦ a n ^ 2) (A ^ 2) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr (hasSum_inner_potentialL2_eigenfuncL2_sq hV)
    rw [Finset.sum_range_one, ← hA_sq] at h0; exact h0.congr_fun fun n ↦ by dsimp [a]; rw [sq_abs]
  have hsb : HasSum (fun n ↦ b n ^ 2) (h2Fun V t ^ 2) := by
    rw [h2Fun_apply, ite_eq_left ht, Real.sq_sqrt (tsum_nonneg (h2Term_nonneg hV t))]
    refine (summable_h2_terms hV ht).hasSum.congr_fun fun n ↦ ?_
    have hμ := (eigenval_pos hV (n + 1)).le
    dsimp [b]; rw [div_pow, mul_pow, Real.sq_sqrt hμ, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  obtain ⟨hsum, hle⟩ := summable_mul_and_tsum_le_mul (fun _ ↦ abs_nonneg _)
    (fun n ↦ div_nonneg (Real.exp_pos _).le (by have := (eigenval_pos hV (n + 1)).le; positivity))
    (Real.sqrt_nonneg _) (h2Fun_pos hV ht).le hsa hsb
  have hshift : (fun n : ℕ ↦ β (Equiv.pnatEquivNat.symm n)) = fun n : ℕ ↦ a n * b n := by
    funext n; dsimp [β, a, b, Equiv.pnatEquivNat]; ring
  refine ⟨Equiv.pnatEquivNat.symm.summable_iff.mp (hsum.congr fun n ↦ congrFun hshift.symm n), ?_⟩
  rw [← Equiv.pnatEquivNat.symm.tsum_eq, hshift]
  exact hle.trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq (Real.sqrt_sq (norm_nonneg _)))
    (h2Fun_pos hV ht).le)

private lemma summable_koopman_dom {γ : ℕ → ℝ} {β : ℕ+ → ℝ} {r B : ℝ}
    (hγ_nn : ∀ q₀, 0 ≤ γ q₀) (hγ_sum : Summable γ) (hβ_nn : ∀ q, 0 ≤ β q)
    (hβ_sum : Summable β) (hβ_le : ∑' q : ℕ+, β q ≤ B) (hr_nn : 0 ≤ r) (hε_lt : r * B < 1) :
    Summable (fun ν : KoopmanIndex ↦ γ ν.q₀ * r ^ ν.m * ∏ i : Fin ν.m, β (ν.tail i)) := by
  let dom : KoopmanIndex → ℝ := fun ν ↦ γ ν.q₀ * r ^ ν.m * ∏ i : Fin ν.m, β (ν.tail i)
  have hdom_nn : ∀ ν, 0 ≤ dom ν := fun ν ↦
    mul_nonneg (mul_nonneg (hγ_nn _) (pow_nonneg hr_nn _)) (Finset.prod_nonneg fun i _ ↦ hβ_nn _)
  have hβ_norm : Summable fun q ↦ ‖β q‖ :=
    hβ_sum.congr fun q ↦ (Real.norm_of_nonneg (hβ_nn q)).symm
  have hm_sum : ∀ q₀, Summable (fun m : ℕ ↦ ∑' tail : Fin m → ℕ+, dom ⟨q₀, m, tail⟩) ∧
      (∑' m : ℕ, ∑' tail : Fin m → ℕ+, dom ⟨q₀, m, tail⟩) ≤ γ q₀ * (∑' m : ℕ, (r * B) ^ m) := by
    intro q₀
    have hterm_le : ∀ m : ℕ, (∑' tail : Fin m → ℕ+, dom ⟨q₀, m, tail⟩) ≤ γ q₀ * (r * B) ^ m :=
      fun m ↦ by
        dsimp [dom]; rw [tsum_mul_left, (hasSum_prod_pnat hβ_norm m).tsum_eq]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg hβ_nn) hβ_le m)
          (mul_nonneg (hγ_nn q₀) (pow_nonneg hr_nn m))).trans_eq (by rw [mul_assoc, ← mul_pow])
    have hgeom : Summable (fun m : ℕ ↦ γ q₀ * (r * B) ^ m) :=
      (summable_geometric_of_lt_one (mul_nonneg hr_nn ((tsum_nonneg hβ_nn).trans hβ_le))
        hε_lt).mul_left (γ q₀)
    have hs := Summable.of_nonneg_of_le (fun m ↦ tsum_nonneg fun _ ↦ hdom_nn _) hterm_le hgeom
    exact ⟨hs, (hs.tsum_le_tsum hterm_le hgeom).trans_eq tsum_mul_left⟩
  have hfib : ∀ q₀, Summable (fun p : Σ m : ℕ, (Fin m → ℕ+) ↦ dom ⟨q₀, p.1, p.2⟩) := fun q₀ ↦
    (summable_sigma_of_nonneg fun _ ↦ hdom_nn _).mpr
      ⟨fun m ↦ (hasSum_prod_pnat hβ_norm m).summable.mul_left (γ q₀ * r ^ m), (hm_sum q₀).1⟩
  have hsig : Summable (fun s : Σ (q₀ : ℕ) (m : ℕ), (Fin m → ℕ+) ↦ dom ⟨s.1, s.2.1, s.2.2⟩) :=
    (summable_sigma_of_nonneg fun _ ↦ hdom_nn _).mpr
      ⟨hfib, Summable.of_nonneg_of_le (fun q₀ ↦ tsum_nonneg fun _ ↦ hdom_nn _)
        (fun q₀ ↦ ((hfib q₀).tsum_sigma' fun m ↦
          (hasSum_prod_pnat hβ_norm m).summable.mul_left (γ q₀ * r ^ m)) ▸ (hm_sum q₀).2)
        (hγ_sum.mul_right _)⟩
  exact koopmanIndexEquivSigma.symm.summable_iff.mp (hsig.congr fun _ ↦ rfl)

/-- Unconditional `sup`-norm absolute summability of the nonlinear heat Koopman series
(`\label{proof4}`). -/
theorem summable_sup_abs_koopmanTerm {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : UnitMeanPosH1) {t : ℝ} (htau : tauTildeN V v₀ < t) :
    Summable (fun ν : KoopmanIndex ↦
      Real.exp (-koopmanEigenval V ν * t) * |psiObservable V ν v₀.1| *
        sSup ((fun x ↦ |nonlinearHeatMode V ν x|) '' Icc 0 1)) := by
  have ht : 0 < t := lt_of_le_of_lt (Real.sInf_nonneg fun _ (hs : 0 < _ ∧ _) ↦ hs.1.le) htau
  let w₀ := v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncH1 V 0
  let c₀ := fourierCoeff V 0 v₀.1
  let s₀ := spatialMean (eigenfuncH1 V 0)
  have hc₀ : 0 < c₀ := fourierCoeff_zero_pos_of_mem_posH1Set hV v₀.2.1
  have hs₀ : 0 < s₀ := spatialMean_eigenfuncH1_zero_pos hV
  let β : ℕ+ → ℝ := fun q ↦ Real.exp (-(eigenval V (q : ℕ) - eigenval V 0) * t) *
    |⟪potentialL2 V hV.continuousOn, eigenfuncL2 V (q : ℕ)⟫_ℝ| /
    (eigenval V (q : ℕ) * Real.sqrt (eigenval V (q : ℕ)))
  obtain ⟨hβ_sum, hβ_le⟩ := summable_tail_bessel hV ht.le
  let r : ℝ := potConst V * (‖w₀‖ / c₀) / s₀
  have hr_nn : 0 ≤ r := by dsimp [r]; have := potConst_pos V; positivity
  let γ : ℕ → ℝ := fun q₀ ↦ if q₀ = 0 then (1 + Real.sqrt (eigenval V 0)) / s₀
    else Real.exp (-(eigenval V q₀ - eigenval V 0) * t) *
      ((1 + Real.sqrt (eigenval V q₀)) / Real.sqrt (eigenval V q₀)) * r
  have hγ_nn : ∀ q₀, 0 ≤ γ q₀ := fun q₀ ↦ by
    dsimp [γ]; split_ifs <;> have := (eigenval_pos hV q₀).le <;> positivity
  have hγ_sum : Summable γ := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n ↦ hγ_nn (n + 1)) (fun n ↦ ?_)
      (((summable_nat_add_iff 1).mpr (summable_one_div_eigenval hV)).mul_left
        (Real.exp (eigenval V 0 * t) * (1 + (Real.sqrt (infPot V))⁻¹) * r / t))
    have hμ_pos : 0 < eigenval V (n + 1) := eigenval_pos hV (n + 1)
    have hsqrt_le : (1 + Real.sqrt (eigenval V (n + 1))) / Real.sqrt (eigenval V (n + 1)) ≤
        1 + (Real.sqrt (infPot V))⁻¹ := by
      rw [add_div, div_self (Real.sqrt_pos.mpr hμ_pos).ne', add_comm, one_div]
      gcongr; exacts [Real.sqrt_pos.mpr hV.infPot_pos, infPot_le_eigenval hV (n + 1)]
    have hexp_le : Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) ≤
        Real.exp (eigenval V 0 * t) * (t⁻¹ * (1 / eigenval V (n + 1))) := by
      have h2 : Real.exp (-eigenval V (n + 1) * t) ≤ t⁻¹ * (1 / eigenval V (n + 1)) := by
        rw [neg_mul, Real.exp_neg, one_div, ← mul_inv, mul_comm t]
        exact inv_anti₀ (mul_pos hμ_pos ht)
          (by linarith [Real.add_one_le_exp (eigenval V (n + 1) * t)])
      rw [show -(eigenval V (n + 1) - eigenval V 0) * t =
        eigenval V 0 * t + (-eigenval V (n + 1) * t) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    dsimp [γ]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hexp_le hsqrt_le (by positivity)
      (by have := hV.infPot_pos; positivity)) hr_nn).trans_eq (by ring)
  have hdom_sum := summable_koopman_dom hγ_nn hγ_sum
    (fun q ↦ div_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (by have := (eigenval_pos hV (q : ℕ)).le; positivity)) hβ_sum hβ_le hr_nn
    ((by dsimp [r]; ring : r * (‖potentialL2 V hV.continuousOn‖ * h2Fun V t) =
      potConst V * ‖potentialL2 V hV.continuousOn‖ * h2Fun V t * (‖w₀‖ / c₀) / s₀) ▸
      contraction_lt_one_of_tauTildeN_lt hV v₀ htau)
  refine Summable.of_nonneg_of_le
    (fun ν ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      ((abs_nonneg _).trans (le_csSup (bddAbove_and_sSup_abs_nonlinearHeatMode_le hV ν).1
        ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩))) (fun ν ↦ ?_) hdom_sum
  have hprod_nn : 0 ≤ ∏ i : Fin ν.m, (|⟪potentialL2 V hV.continuousOn,
      eigenfuncL2 V (ν.tail i : ℕ)⟫_ℝ| / eigenval V (ν.tail i : ℕ)) :=
    Finset.prod_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (eigenval_pos hV _).le
  have hexp_split : Real.exp (-koopmanEigenval V ν * t) =
      Real.exp (-(eigenval V ν.q₀ - eigenval V 0) * t) *
        ∏ i : Fin ν.m, Real.exp (-(eigenval V (ν.tail i : ℕ) - eigenval V 0) * t) := by
    rw [koopmanEigenval_eq hV, neg_add, add_mul, Real.exp_add]
    simp only [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]
  have hstep1 := mul_le_mul_of_nonneg_left (a := Real.exp (-koopmanEigenval V ν * t) *
      |psiObservable V ν v₀.1|) (bddAbove_and_sSup_abs_nonlinearHeatMode_le hV ν).2
    (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  by_cases hq₀ : ν.q₀ = 0
  · refine hstep1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_psiObservable_le_of_q₀_eq_zero hV v₀.2.1 hq₀) (Real.exp_pos _).le)
      (mul_nonneg (by have := (eigenval_pos hV ν.q₀).le; positivity) hprod_nn)).trans_eq ?_)
    rw [hexp_split, hq₀, sub_self, neg_zero, zero_mul, Real.exp_zero, one_mul,
      ← prod_real_sqrt Finset.univ fun i _ ↦ (eigenval_pos hV (ν.tail i : ℕ)).le]
    dsimp [γ, β, r, w₀, c₀, s₀]
    generalize ‖v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncH1 V 0‖ = NW
    generalize fourierCoeff V 0 v₀.1 = C0; generalize spatialMean (eigenfuncH1 V 0) = S0
    simp_rw [pow_succ, div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]; ring
  · refine hstep1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_psiObservable_le_of_q₀_ne_zero hV v₀.2.1 hq₀) (Real.exp_pos _).le)
      (mul_nonneg (by have := (eigenval_pos hV ν.q₀).le; positivity) hprod_nn)).trans_eq ?_)
    rw [hexp_split, Real.sqrt_mul (eigenval_pos hV ν.q₀).le,
      ← prod_real_sqrt Finset.univ fun i _ ↦ (eigenval_pos hV (ν.tail i : ℕ)).le]
    dsimp [γ, β, r, w₀, c₀, s₀]
    generalize ‖v₀.1 - fourierCoeff V 0 v₀.1 • eigenfuncH1 V 0‖ = NW
    generalize fourierCoeff V 0 v₀.1 = C0; generalize spatialMean (eigenfuncH1 V 0) = S0
    rw [ite_eq_right hq₀]
    simp_rw [pow_succ, div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]; ring

/-- Unconditional convergence of the nonlinear heat Koopman series when `t > tauTildeN V v₀`
and `t > tauN V v₀` (`\label{proof4}`, Eq. `\label{KN}`). -/
theorem hasSum_koopmanSeries_of_tauTildeN_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : UnitMeanPosH1) {t : ℝ} (htau : tauN V v₀ < (t : WithBot ℝ))
    (htauTilde : tauTildeN V v₀ < t) (x : ℝ) :
    HasSum (fun ν : KoopmanIndex ↦
      Real.exp (-koopmanEigenval V ν * t) * psiObservable V ν v₀.1 * nonlinearHeatMode V ν x)
      ((spatialMean (eigenfuncH1 V 0))⁻¹ * ∑' q₀ : ℕ,
        (Real.exp (-(eigenval V q₀ - eigenval V 0) * t) /
          (1 + nonlinearHeatKernel V v₀.1 t)) *
        (fourierCoeff V q₀ v₀.1 / fourierCoeff V 0 v₀.1) * eigenfunc V q₀ x) := by
  have ht : 0 < t := lt_of_le_of_lt (Real.sInf_nonneg fun _ (hs : 0 < _ ∧ _) ↦ hs.1.le) htauTilde
  let F : KoopmanIndex → ℝ := fun ν ↦
    Real.exp (-koopmanEigenval V ν * t) * psiObservable V ν v₀.1 * nonlinearHeatMode V ν x
  have hF_sum : Summable F := by
    refine Summable.of_norm_bounded (summable_sup_abs_koopmanTerm hV v₀ htauTilde) fun ν ↦ ?_
    let y : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
    have hy : y ∈ Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one x).property
    have hmode_eq : nonlinearHeatMode V ν x = nonlinearHeatMode V ν y := by
      simp only [nonlinearHeatMode_apply, eigenfunc_apply, y, Set.projIcc_of_mem zero_le_one hy]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hmode_eq]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_and_sSup_abs_nonlinearHeatMode_le hV ν).1 ⟨y, hy, rfl⟩)
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  have hF_sig : Summable (fun s : Σ (q₀ : ℕ) (m : ℕ), (Fin m → ℕ+) ↦ F ⟨s.1, s.2.1, s.2.2⟩) :=
    (koopmanIndexEquivSigma.symm.summable_iff.mpr hF_sum).congr fun _ ↦ by simp
  have htsum_eq : ∑' ν : KoopmanIndex, F ν = ∑' q₀ : ℕ, ∑' m : ℕ, ∑' tail : Fin m → ℕ+,
      F ⟨q₀, m, tail⟩ := by
    rw [← koopmanIndexEquivSigma.symm.tsum_eq F]
    change ∑' s : Σ (q₀ : ℕ) (m : ℕ), (Fin m → ℕ+), F (koopmanIndexEquivSigma.symm s) = _
    simp_rw [koopmanIndexEquivSigma_symm_apply, hF_sig.tsum_sigma' fun q₀ ↦ hF_sig.sigma_factor q₀]
    exact tsum_congr fun q₀ ↦
      (hF_sig.sigma_factor q₀).tsum_sigma' fun m ↦ (hF_sig.sigma_factor q₀).sigma_factor m
  exact (htsum_eq.trans (hasSum_ordered_koopmanSeries hV v₀ ht.le htau x).tsum_eq) ▸ hF_sum.hasSum

/-- Unconditional convergence of the nonlinear heat Koopman series for all `t > 0` when
`v₀ ∈ nhdOmegaTildeN V`. -/
theorem hasSum_koopmanSeries_of_mem_nhdOmegaTildeN {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : UnitMeanPosH1} (hv₀ : v₀ ∈ nhdOmegaTildeN V) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasSum (fun ν : KoopmanIndex ↦
      Real.exp (-koopmanEigenval V ν * t) * psiObservable V ν v₀.1 * nonlinearHeatMode V ν x)
      ((spatialMean (eigenfuncH1 V 0))⁻¹ * ∑' q₀ : ℕ,
        (Real.exp (-(eigenval V q₀ - eigenval V 0) * t) /
          (1 + nonlinearHeatKernel V v₀.1 t)) *
        (fourierCoeff V q₀ v₀.1 / fourierCoeff V 0 v₀.1) * eigenfunc V q₀ x) :=
  hasSum_koopmanSeries_of_tauTildeN_lt hV v₀
    ((tauN_lt_zero_of_mem_nhdOmegaN hV (nhdOmegaTildeN_subset_nhdOmegaN hV hv₀)).trans
      (WithBot.coe_lt_coe.mpr ht))
    ((tauTildeN_eq_zero_of_mem_nhdOmegaTildeN hV hv₀).symm ▸ ht) x

end KoopmanSeries

end Papers.arxiv_2110_11119

